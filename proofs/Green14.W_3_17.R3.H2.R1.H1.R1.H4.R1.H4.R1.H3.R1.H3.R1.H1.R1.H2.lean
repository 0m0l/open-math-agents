import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2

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

private def cellTable : Nat := 0x10006d8002c9e879e0012f000d2800734003fa001f6789e18000240045200223001093baee1de76cefbb5000f73b2ec400428ebbac781d5800781d474cf1ba4791d13cae81e673e0008f0004839ae64001120007d00041392e41ca71ce5b8d000b08003a400328e1b84711c138ae01ce6fe001530004d37ade4002acddb750002d8000e1b86de0003d00110800099b46ce0003e6c9b1800821b06bcdab5c6d9ad800321ac6ae0006f0003080075c003bcd3b4c6a1a5352d21aa68e00166689a18003e4002c4cfb3c6819d372ce1be66e000b5000d68001b19865e00141000db8007219464ccab2465991332c840015a0017a6398d31ec64002ee000f7000348006f98861cc4b0c62985800614003160014c60981306c01845fcc5afd0007d8004797c5ee0019d00014800071785de00205000fd2eaba1765ce00031000262e2b81725be0005c5b96d2f2b64000ca000765a9698002516859cb5acc5e96580046c00274b1ac5000b780073c00402001ea5795d8008415c56cafab5000b22b2ac40030cabaac581552c2aa16454cbeaa4669518005540031a000985394d29ea6400266000aa52949296a44001d60008d000e38005114450e000505094180017c000d49fa7c5013d28a9e1464ee000d1000bf2729c13a4dca3a6d000b6800609344ce0018e4c9318005f4002b097a5c4c12d8003140034200071001038000592849e000004992580004c0045491a4500113242904000648fa3c4911d8001391c46e00042469198007091845c94a2c4a9152568a4001bc89a244b11126a8840014a000a64390d8006d40039600044429092168440033483a0d000c88002490440c82a0443101800524002e87f9fd000671fa7e1003ee00081000d38001cc00096000250000280008c00430799e5001161e2780f43bc7a9dc3d8ed1ee760f83ac7c9d5000981d2744001e2001a2398e5800388e438c739c50009c8006e4003546f9bc380dd800300dc36e000b10003d1b26c40012c6b9ac368d51c26a0fa34c879a4540d18006c4001086799d000e9800158cc32e001c4328c9800678c831c6698d000a518a624002860009e308c1800518c02fc6197d00057800664002b85d9742f0b9800398b82de000bd000c416a5a400184599642d8b117a58400222001bd000f180082c00020559550010e152540ac29e001e6298a5800100a428e000470001614250400406000182789d8008309c26c4f9342889915a4c0ae25e00193000cb800754000e8499242509112a4809623e00117000508002708c22e000ba2288911a4408e21e001db0002910a4240027841905000d710240400352001ba1f87d0fe3e4001943d8f5000518005e0781de0015e1d8750f23a0861cc578e50006a8007fc00074378dd000f98000340003e002170010f8000286819c348cc1a8650d63206c18c368c5000fc0c2304003c82f8bd000fa8007c05c16e001d9000330b22c05a15c2e8ad0002c8004605414e001b2148510aa2807013e000bf0006909a2604e12e000cd0005b092244002b42388d000458000540004021885000f6082204000c41f87d0002407a1e0440ee000d60e8398004d8380dc2286c12835800744001c8198650003c062184001701785d000b405a1640021e001720a82905614400302000e0098258005c40038011845000540421002407e0016b0003f8001501c06e00087000ee800894000540b82d0001702a0a40041e0001a048118000d81003c0981c0600d8000d4003d005814030090320401a01c0e80c0780504e0203400c3880434001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x10020300400000000000000000000000000000, 0x40469405c04000000000000000000000000000000) ∧
    ClosedState 279 (0x10020300040000000000000000000000000000, 0x469405c04400000000000000000000000000000) :=
⟨(br 174
(br 120
(br 141
(pk 8 31 0x74bd7657d8d3d2cd5d5eb313ed8c75a90cc1ca0cd634a5e6ac53befb9ccb77484e636697762bdcf70320cbfbe770bc2f7c6e5eb5594df884e41bbe6b315d58a73112e98e024d433ed00649d9509fbd36451135ccbbe7376a33ca33f86ced0e6bc10bd8df7fecb1580e0f27841e584efb229fd4aef59ee696f988950d8a4180f2e57c6fbb52906432ddf60a5dc866407f2087ced2650cab104b37c271ffcb14bda48a430dcd429bcb49146294fecb0dcd8320a9c6baf88ba7da5e91beed7bbd657fc8df9b1895ba4939d9ae1bf2ed71f162c517e04b2529278087c50c43edff3a029937a968b88948729a9066301c334177bd)
(br 171
(br 135
(pk 8 27 0x164fee1001399883e0bab65913b2acb018955ad257c0eb70dd5f09d9a52b295c56e945b01bfdf131469e9292380fbe8409e57c7dce91504e7b1fc1baef59672cc58a5dd5f9b0686eba348e80a4b4e3654476924e3db15fc5b6ddae2203b109c255fe6c5d3488f01749bfee31826b863ebc0d90a967fcb26728e0fa6af7299e545b0a9063a7c47f5a7aa49b5dcb70b817cbf20523037ff00082eecca7d2d2f71ec469bdb)
(br 139
(pk 7 27 0x18c9af5ada5301c3adbd97a623b234fec2ab6383c13182d814540059a623dadc53a71993cad0fcf65fd8ca3dd91374c9e2b22ab6226fadcb40cf0af71486b53953f7bbec8326965f15b9680ddf4382ab6f583e1b5942a69119b844f47b7956cc5eb268296f78e8f582d7c746e4dff)
(br 143
(pk 8 29 0x165d997d82592033acdf52d3f2983e62fb4a451162895bc364198ca47070e53575a77467ab69f864891c78a258b9ae146ba5821b316918c634bde22e14d3f786ec641a6c647d0e4a5e86757e2ab4fed4c48ad77adf6595480e5bbd1a4cac53a12aeed85def124679a7e4070d989eef8b14069b319063dab63def3ccee77895b8cc77a193463d377c7d88a1da8860054b3e26f84e21acdb8655231cee1bcd8d39a66b98afe98ea774a7d9f162dbff)
(pk 9 24 0xcabfcbbb03e4f884ef77dbbe595fc34ffaf8343e79473a5eef1b343567e59dec631db8de43029b9fcd08dd1c3911ec98ce9196b2ecba47051be6e0ba7181753ff691ded29f90c47fb65bdcf89cc0c437782e63749e918197eda5deefaf705d96ada6d0fb624df7bf93fab6cd2388c353610fdf2c693265c5c37f2d353787c487e95c87e54996af8df7c59a4311a6dfe336e793d8865d09d9a7c5367b8a3c9f111fb8ba8621ce311c2bfc6f7f98da4ff7932a64e66f8c76e1a0df73e26bb7a6c1b332f19acbab66fe795237ded7c0db2529bc5fdc85db298877d687055eca31a7fcffb5778729a09cde6f80c95668f6c54d9776cf2fdc9e94934cb6370adc2e0521aca7ec534974327cab49bc6f7f591a4ff38fc8dffb66807f70021bedc34d21f10b8d3e6bef72ce280cec8f8aef937c7c469666dfcd705c0c7f1b143f2570cffaea1d6436438cc718bb6a1a7c50cd73d01fb5a910cbdb5da76c0a1b039bad25))))
(br 166
(pk 9 24 0x29c1ce9e86fdd5356e110f814dc0af88619eb4cc68b94888cabd8dcc8f46e9fa9ad37bbc1b9b6b30185c889cd1727ff9e47f32be5bd6431dbe587a65dadb5ec5995a19e542b4b3de5aadce9da76ae9d286145a2b08c2b34950dca6dbac856f898c9b4529a4b1b0df2cd6e91196aeb92ff0e497748532f6cff656c80b2fdf76861bb4cb5332c95e76d816c88f39302658aaec9512b2e3bffcc330364e9db03523b3c76b7c146a70ae62037712d0e33c8a9c1c8c3ca575eec860f94dbc4ab2ab7bd81be76b9d69121dc5080be23e35f2db7169a53f2ee0d59392b9aca997b65bd94ae2b06e2854cb34f48f61108e5adc60e353a71883375925dd6254f8a093c1ea31cb7b3a42a773df25b91d11fe4d7c4df384f89934bbc32b4322a3e2150f857d99fd9539c78d9654b2642a69eea7f34eddd9f91da37bbe6fe57c81bf364b219e59802790d49a0a853f9b93988fa4e107c56a6797388f14b741c6bb5945b2ee033f8ed54e5bae8a70dcde86c539da46f34f4e5d525)
(br 77
(pk 7 27 0x18b5c63546da62d419beb570824ac33011ffb58a095d555d26f98bd7ac26d5520d053adebbb25f24d4c4862b69d6acb69a1c6c53f846eca5a5b66304cee033983daa12692efe4f2e76280e22127a95e777f98b6cc6ce4751)
(br 106
(pk 9 25 0x6b96bb419a8bdcdf0aec0b5c2ad2250e4f18d51bee976b394b85eb3bccaad5bbddc22d0901e6a5533a68b5fcb3051496ffba5da6b8d1fcba94e8d27fb5cb3253aa252e17aeec371fd6ac99de84afce7a247aed4aeb58aaa5dc2a091a3fd13392e586727faec55577b49663222d3bec6e20c86a5915a74bb02605fc3256fb1228d7c5ab32193d171107aa92e14654b5a8dfd66726721535794d31b99cb5757093cd32b3ad8aa2fb7ad461fd45cefc41fae738e85099dc672d35c942bd13f6927ffe92c2ab2795fb91b96869ea91e856125d5d49486fe1b96a639f5d75afa2d93c1486d36956ca31eb6b84e9b01ceb4d7b05671bebb239b86efe29ed74bdd9657c8ea4452e1b69b96d7601cc6a8ac1eef45b6921a1c6e258565d91741dc0b92e0ed23727af6ed2cc4596bb4a794a2aaf492c74df74aeaadaee3edeb0d93dde9dd16cbb9e82b2c5744687d31348dd64cc1)
(pk 8 34 0x1bb15eb1a40fe9b29dcdf1ec9ecd4b889e80e25dbfb56d3634a99fc2281138c35b7822518ba5a4070ccbbee1380b0475f1673fcf88288ea964198ec9e3a7f4bbdd6e25ce8c6d2b3c76efa51f122ce52bb6da6c2a47cb0d1a46e220aef3ca33a579dc0c0fe313adb59670796704832c90ef2c939cc6e1aff4a33b480c7ac61d527948fda18af6b737d8176bd1d327e53d5ab6cb37f868883c12d0e372783b3d2cc14d67f0efd83dde2b114a9b27866237f94af676b18dd0e1b04bdd50edd9e51b512d09))))))
(br 114
(br 112
(pk 9 35 0x6213cbc684c3a0e9785e0234bb6e1d322ef4a6c339a05fbc533f5d91e8867d45f5b388542754057268b98d76ef239bda7ebee27cefd8f474bcc58aff3c5d29b65869c4fe3b05da6bb4a34da72ea7c6e8babeada6ce2f74d68893391755b2b75b2e9062b3ca0329825bc95607ddc91a9c624edf4b28cdfc1a170c9ae2b3f4d6bc1a258c5d0daf83ee57b1bc40a7bc14b82e6fa8080e6b31967df1bc27bc27db96e8ead9313cfe2f96e13f7730cd520ab6b3c14244c34fd78cf1e906977f78a18db89ff8634bbc663ee523d26097314fecb725c4bfaca379582e4eb96050d2df5c170ae451953f2f7d8f5f2bbc25febb09a38276f3e4a8c865060d4ea49c0d4faf8a7be65f4d12dd28cb4197555014aeff32c0c037ba556eaf98c95c4593616afb2d2b906ada2e6312e353c2a3d80bbe3185c32a4cb055d0beef3ca22e72fc7)
(br 105
(br 180
(pk 9 26 0x35fd6e1a57fb459022ebb52efb95c5f967da695f33e38c7df2a96fa955296e7a1718f354ae977a9d13fd990ea5ba07840b97a6a82524a0b3fbbe6585fa48a9717b18bf1c9a57fd4dddd27443af0dd45d03f6e4d205c3447ab1abfeebc65416394252d3a5c445e8e457d8b75ec63703e259cbbee96589cb705c00494ba3b7baea1d2ef4f90689a2c24b4e1f20ed7fdd8ef28bd55ee521383efe8caefad504fd0157a38ea88b3794d7123d708ee39544c2ab25bd7c77e47a12ce037dd3f052280d7817ef9fa731337d2ea029c63b02fa72dfd52bbcad789e4963c4a5e2791c4d5e2f79445aa04b9f1fdbeb92fb167ba93be5eb4e9053a1e5b7a2749c36ece19f1c4e2042c94472c23110ecf85c3b7b84e9fb2d7b11055aba4482c2da88e82e4709b769d8ea5bbbe765d3ddbc8a0d13a6a9f8284f397dba5ce4be5be1fda75ebd8ddae50a5cf52e49e3df53dd8c9474cb95c09c48eabe1763958945beac79b)
(br 170
(pk 8 27 0x1e42d47c8999ce9efaa94c5e1a24dc8eddb5f08ce82c233b8ef1a4b133c461f3d82c4f2c6ffa8123a1df5116f934a63d94bcb4fdc59f212f737d971e37c0c677ae685d553a0a23111954b078ed1e169426aa2a72aa52d668eb1c1ef288099c35d2031d975dadf6992a4ea07e0eed39e212a7faff93a7c61394c527b1e32b897346fe3b2de89e7a854fead93c45fe5d77ceb6858e4ad3b346ebcceaa12cb63)
(br 210
(pk 7 24 0x16889e5255559339eba47d7f42c24172754ae3a4490ea79565159e9bb026318d2ba3dfd92c16671782f64c63a4a79444b7a113d5558c24f294fdcf5553b78894b58f3605cf4c77b15faa7a22f34e0b868998c5b2c13df4b88996568205d04150e0f4a1199ce8f548c6520309512d3f4768e0b7b9ec271755f15cfb8f5286b9fc81a2de53df3536df)
(pk 9 28 0xb79a27914b7debbe709d658f7a4562f6313fe79c670ed10f8565e445e6993f352694c1f442f118b411dac91de84d1e6307d505a505e39c2a135d9c7aa2533a37c2fa7d0994f084ef613eccd72a129bd0e87c528efe825acab511c74a65e166a53688a79cc78f1eb18f488f3ca25e2f7a225637513ca5356d3e5d28e9ac9446af47898be0966513a637a88a4555ce4ac714d9c1ffb96e47f660b3d504e89f8e4d579c2a31e2293d8e8e47d5f701a6c766d77f5a7d32694eca7af4889ae4a6f29a63cf0a2f79319efae533c52e29bc8f3d1e50b4e03120b9ae3c58137c6b82bd4a370b8cf640bad5132c7a17387b4585db74e3179d521156fb95608788ea0cdf2dc0dd2b22b05a5ef82d54efdbbb34ba2fea6b96e4196e06cd7485c7456f7127aa38d317f089d72d38d2ba0a5cf67bfaba45f366766a023a3b0ed284e0bacbf9fd0d66825a0a02ff1d8dcb547c71751bba4a62b3fa79eb55642765a71975df228f657668650ba1ca49aa7ce89e4416b75ed9c677a9f9e17d30dc2e8931bec78fab))))
(br 175
(br 63
(pk 7 26 0xe11a06c7abe794c5785462ee59a69dc4061d26234dcfccefb1d8488d36157688f655b25b45b2cbf85f3fb28b20ea7ff70e958e2d75a41261d57c4dde47e1024dcb75d0bf92be4b6796fb2cf35b29b34ad9ec005fa28bfba55b1fec967a02064f00f2c131725b1fdf64f822f2bfae8e38ff898b34c168e3aef7dfa8671a5d019e55d8e8cfceef131da500cc75163bc7)
(br 98
(pk 7 32 0x5e5e9aadf4c7bd9a6c27275ab59551e97d6da70f3ca6cd0d89edf1794c0fd3674b2cb9b6ab2b0df1ddebb2392e9b595c28a511d3dcac15475dcfc4a445e6b85bdcad36372ad4cf7b7124b93da10aa7e4d896256c2476c725e9178eb16b291d058e22e21c58e0ea3ad3fb)
(br 77
(pk 8 30 0xbab7a59bbc7f4769deabb1d7688c2acd4dbfdd22db22ddb478fe5d432c886bc46ff6d80c23c3aec462c165a9c76e15a84482d28f476a894882cbc0312ed2c8597ad6ecfed31e5476d8fe74715af5fb129e825885c496b77f05d9b443cacd5ae917d50e8dc488c122a05d2874ec3e82e1ca962b25bb178dc0e550b2def04ed8e2bba3df23dfeadaad0166a6ca6bb7b9fc345bdadb5159e700f8e38515feb2ad47b2e12779b9643c441cfd988bbb6d7035655e377fba5f60f76e98033b8e7bd167)
(pk 8 32 0x9f8fe52d299d6e476f84fb91d52bb6dfe075bebbce9b0fe2e884adf7791c993a9ee7be99e2ef88c362f4509c44ef970f3dcfc21519dc212139e2f713b2bd45556af7204b42c9e50879ed721b0271b94dd37f4366fa5f846f979d0ffa7d255dd94b9f889ae7ba50bfb7782cbd1c3f4ce868f285ae97135b04b120848febcacb70bcdf0d436d898662e9da89ce1167e106e5c9a7084b72092393d4b4b92adda76509c4a9508cdd6c27a195b374e413ddeb42ef05b13dcad7647110ee98fe25258dfb692ebe9a7653ec748e2b9f8b5df2b6ce129fba4f2914773f66f8ecccf5b51159e5b297d5fe41da79786c2a3acd7f88d365d34d6ac964ba53f131138515f7ea3cafb530036bbfdb9670b23a6dd2b2888ef1c5967553d51278df3a594999aee42e71))))
(br 98
(br 141
(pk 5 17 0x1d2cac09cc6a2fceef9fc7a4c2c44c6ff671b8751cbd363b)
(br 111
(pk 8 20 0x1a65afb1ebed42b2971d6fbb3caa8a2f69958654d40603b5c6cfb2627ef505f69705cb3631e879760bee907d560f39a9603b5fee1cd7257aa6367155e97ab60b8afbc7a5b8bb8a9aaf627dadc18edd2fee4ea536b82e82f4569e00de96b5c7a136fdb9bceb1eaf117bdf62ddea7e175d87adefe7fd9a25b865b3cfe41817975a8dea621ffaca6a2ccff1c957ddde564fc170a77bae5920cbaff39a84498aefa229b86ff6829f8456f2b3165d38dc1ca2a147)
(pk 9 37 0x39c4455033ceb39f6a64126b29bc452bbe3d17c7a15933b295d856bb74d90ac0cb2aa7e81f9485caed8c8ea25a12288d6b9d641bdc6d649a5378d2b80c86a2218b92dd8aa9c2763a96e538ad9a219be6f5d0df5b7e9c5686e4d2969f7c7f379ec5d093788cfd047a12ce0d4fce78a08adfb6d8246f5ab3d459bfe1b8a96e5be9bed36746734e894935767a9fbedb63a151efbe9a77d8ad9af19c4df1ed67aca45604833180ce63a5aefaa77d654d4569578b71d4d3178cf11135cbcdc8639edcdf0abfea83506219d81f7e8b2e97a5e874e317d1594fe988acde747659639f8ba37ef9de59ad5df3f8e80d6e41bb554df4d84ef186836ad9a242ecfca54b699149ab281fab319bdc2ce437788233f319156526aad36baacf37bbedf6684eb411285816689c7561b373fad3796f446f1c92db6caa4ea76153d874ab563b4a17)))
(br 189
(br 70
(pk 8 27 0x146ea2c2faab6c950a9f7e49444074fd3626623c94459aebc26d61382515d6f928b4d7f2624a9cc945d510d79f74bf0894de95ea86e57d97a1762c0673fb06d6a6c4dc21f1b907cb30b05d1b28d37a4f55512b07b1ca25e2f558c3f62fb25497e19f21ec8be5717fa8ad8e8e5527d6f3905e44d361655fb69d456a1b6380c076b8f579d60f673273272f52c16c2f88de9fc2e4939066f9d6152cb99f627a60f26a595e8e9b08f44681e273b53fa445df6d73586de8f688fb31517ad735a6a22e76386f20118d2cb4eb1e99d7bbe5287ef2a9e9a135af11cdf9f69a969777b6cef62d71acbeac7f7303e5d6b9666e555de97b71205e957608988bf780d3f13aa12c763)
(pk 8 29 0x10dca8a24dcbbe9428705d767a0fdb6150be035166a6dd24a156b7dc363f91449beac826ece63405c4f39b65ffe73914f2d569cef3d73b38bd8c511aaae9257f911fd1eff43bbe75b5cb30782ebb17a3b4e7905fb8931d5df431691489da199c58c5ab2bbe8891d3f562d3de73a6884af5cea275b5deecf3f0f6a87a2c1712bb21947a41f5a8ac87ef2be8e73e298c632df52ca50967c36cec762558bcd68e66d93b7a4abaa5509533cc7955e48c0d5e94aa9f2f5abfc06ce4ff38e6bd96bde88f28faa2337d0b924eb53adfe4773a1d3ea376c7fb))
(pk 8 24 0x203647b9d3cab45a36ef478fa536b974a4527b7695c1e2ecea570fbfcb7eea8df7f421fd569d2b80eb2aca28d717a60d69b3874ced38707575da0f595d93eb79c06fbaedfe2e8965315118a50b9df3fd9da6525eed0b3c87548695bd33ca0b98aacf3fecd5a1e5711c59ec966ec5e450bed31de931459b5c59dffeb205f347b4dd1ba964ef8eb1573e75ae525e0f4aef507fecffe727c2e7fa2d52c988201ff5a9497b38774c55d5592f69c3874bcf5763da6e8f7d))))))
(br 102
(br 135
(br 116
(pk 8 23 0x198bd7452465086d767bbd05c7fcb177bc16e277e6b14521f320b67a821b051bb2ccebb6680e19f6849dee629a082b2c64a5a6293a8b82ed2046e60a1b0bbb5df4152d35629a4ec5a967a96b9977adac501ce2cb794fa86bec9dc2f732efbb58a71658a5bdded234ac905c8cd9a19475aeef38bcb35355dce63b470e93fdf5ed678ca82d72f34c79ae6922049fcc864ec14e2c50d817ef27aec3315)
(br 111
(pk 8 24 0xc88307d1c9e7b91c48834a8bc726585c46238519d59c3603e2495ef1de1b121e197ac7881e775d81e26f4ecc1f4fdeb69eda07cafcf935a7315b4e2f283b267ebeafbf975fe0a648078d5a6378d11993f8c691a467640d5842350f172e2c50a70b9ca95f19300419e9cb2d3bc49f36f274a8d2fe477786d044ca45383f118297464f29bc9569ce278a04b3ca1cbfb1a48e592e8d7faec69079491dfc19aee6f8ce4cca85cf4138247079a4197949e6e14265d2303dc7c852e2c57f8b2ebb49b781278c8d24c6f34b98336dd935cc56f1a0d70966759650aab07dee95cf77178c4dfcb3d900e5967abe1753)
(pk 9 28 0xf896c4e2f27e59be7ba3c238d491c83e0e6f9c7ece0e1f3dc0095feccfd26c54fbff1eb69abefe88914249bf7b622f08955948a29fdd58f5fdb13dc29eba3dfe4569d4b01fa683bbb467ec5352ab2b67074d711843e29cd9f645f6dbe7d91d76bdcb00aeaf5a6ac67c53239177dfb83e23b091498ada541e4fb6c4c45a63a73fb31823ca0fb4e33914744c830e87ce203b4e7f445e535c4cf93bdd8ce3ad39151e0ff68affba68db5d992ed38fd8b2588f79fba8ce121e5d8d9b6ffb68794293eb57f9d095da0a991e324c20067e27c1f3f5944dde50b4dd9989e20f889142e3c456cdf5fb644b1307bb48e82bb0de754f2da42907c71b4b021abb2ebf3dda3bb203d05a4367a4c3b5345b2caee27a0c4a8a8a7fc5d230e866039a5ae5eefbfc34950a3393cbcf284d1c74834afeb04e07b8b7caf8740f27d6ca4440aa6c50d937f84e54693c483130de7c9a7ad75da5b5649eb234123c293f2b64681621d3485c3b72a05c69d0e9d8baff295e1514d92c8ec1abd1c5ed211c4c1e0b93ebe3aed091dcf876ff67320af993a6554b76866f2a93d6b360425175d8333ed3bbebb7689a388e760db89e8f48e143d7bb2b5f2bf5b768d0abff9)))
(br 155
(br 111
(pk 8 24 0x2582d828153b8a64319855d9b9de379a93b9be1bb3c6ba1bd14cc33ed8b7834bb83cc4f139e04f735d4df6c226a17920ddde6138eb9af5b31725da831662196641866b2b7a3e175375ca6b5604672a7ee21ad5657f18b0d51fcadcf96a151c37fbed86253594c2fb6f6d9cce3fe2543334dccde17dc92e9a6fe37dfa0ddfdee4745fc99cb6d4dfed21a63e430bed3acac621bdc9a7ead0fd1f2f143c920581c659ea647275cb193d95810b9ae730ccfe0cc295f21f25952cde318b5ddacb7b8d17b925311b6ff3c39ab7def45f4bd8c7a78dbd5baa2f65a3d93b41b3e5e4d3dde429c95d0c35322e7a173cff8ecd060bacab607b4bdc37b527d501750e599)
(pk 9 21 0x539f8ecdf317f9a69a56ce8dbbeff2cd0f766da0469ed0ecdeef8be37c3ad76723a3d0eb2ed32312c8fd09cec343b3aef6906e274da00b2777c449eef9dc69ed0b99384eff11d504e5d0aca964ca98a1bf29ca139066576dda9b78cdf190dcb3bc4331db607bd760537b26599416cf467547a395b0cc548302ad253399922e153993d76ba82ecb20cceca9e8d1197b7d9a48eb3ffd78073f53e00239a7cc93c9f5335eeddbee339da05c626577d75ee474f9932a655bdee9f57d1ead86f026048ebb691a4357864549f47aeaabf28339dc2e45d3b6f14c68b3e3c760dafe04aa1a644319ebe325763b690dc15da3b6541a651c1b27769d7b202e6554d217d3e15605be040276d53397757c35bc678f2042f85432bcd3fe052cce527876b37641902c094c2ad75a9fdc4b26548617769791f935cd70a672194cba7be588676ca96a0ded4a64d596a95638c9e9f0d1d11f3e8e77c761a220a63219be5ab3b5d1c7c1c64e138dc83c091feefb1d0ca8ed22382e8f319eaf327699a17238f83b2f4f85f5d94c2a47fdcde07ed9dfff0ec6d96d2adb2a8761))
(br 139
(br 105
(pk 8 25 0x134f2905e537fed3fa590d564f61d4ab3cb19e451e555da8bdaeac99c8a447f3cbea0b26b11cffcfb3705d7bb4530f13562cb4794dee0b89a8fef29bc582b9e5e505ed2782e2266abf670226f7d0fe2c2d94b6702e6fa0b665b7d28ced705c9e31220b6bc310bb98f22c37e6a7333ae94c733b6690686f4377fb32a07ef293d9382d9bb910ffea763fe682e45218472c2739bd11aca1cd24d3da7316850e039a4eb5a83c794c41e141f3de7ecb18a28c7d641ab3b7ec0a4612a19fc795060f6f05ce0e5f678b337d94b54d59ce904c556d363)
(pk 9 32 0x2b6cb3e505b669cd8109ce2d39e5229fddf5abd61b34bd43df71e57f32cd709612729fd99ce514bcacb7661bf734cf5d9b4ee4d6dbc5dd7fd67b855a9eb02e5589960f69bd1e5f5415a89b277664f0dbd7ee7ca7b902f59844d2718b3af602fb8999c1f5a86c6ef5d7e6a0f2fbbd62f78f2b49e5f637e4e95cfb9130cd96862c748f3b7edded377c2c8e3794ad996ba53698c5e57ac158af1acf3992aefb372ab51e557dfcc2195a6bb11d74a5db4cc4e64d444363abaef8c51ef2ad4cb0d99cd7ae4a9fc9a933b27e7fb2830eec4d7b17eb9141e61399282ad4fb6243231485979ef769f8dcd22679486cab1837ca85c3bde7ec7603bd7dc4c5453ff02c21fbd6bb5e4a2fcb2ecdcd3307133114ebb025d910def66725262d782257ad9cbb9ffda6a0f2bfaf179e5436b96652eecc42bd4160bde050f32ca61710cfb34ca7cb4e139e29c63caa6ef37d17bf5e31ffd4e4ae8339a9ccf1e282c2b7b34762f1bd0d286e0b810de3c3942c1059db8b96262b932de4ca1710c6e6b01c1e45e8cbef2b776ed079e3f588a6a7af4d567ebd4177bb1d9))
(br 143
(br 160
(pk 8 22 0x630e89c76db2514fd603ac83363eb93c198f92b98b2498347619b1c4f14b2171bc5f7d6ff1647c5e533f1fbeb2fa626fe9caf84e0a7ed6c52fd31c794d7cc5ac6b29990cbdce751118d2a09f4e17c47fdc440091e76280498bc00458a6fe1782cfc2e2ca14a53c7f47eb6d27ac76b539c42727e77d7d005eb1dd9769ae9e3f8bc66be7163adaf777bb51ed23fba74fc9eb6eb93d6a6778a44ebe9651a75d1eb6b4e747f698ecf129a7c172049e592d3ac9a4e24fc85e17fdcf4a445952beedc09eb0aad93c539351a9ae654984e525ee7cf15b7cb6c953d613b18c5e42e3c74f270bf5ca6ab0c9d179b8ec5ffe195acd70a7ae6e4a8ef78fe371dc135c88d3ebfac3a9e3fa7edb6385fb)
(pk 8 29 0x106caff04b1f4d66f228c328ceb01c1c4b1b62916d5b6d705cae40b94eaca47e7abff60389a1d17412856556d35329daab5b319438973f0beff4d4a5b6820f7ae7d36b2372be8252db10d28994c29690f05fb06ebca4a1faf612c471af1636d7b9904bc340e0bd914c32af295a8a664fd47fddfeb2864329a0b56053b27814e815066a55cd8a73fa62f2209a746e0a23f67f4775fbc4f8682e039921b2d957b942f5a1c36d762a2e374105110b590beb18dc9a9f05fbd8877af4d72de42f4dc131294786dbb9345e9fbdca66f7698aac2d67b3581b26e6b04609f292757de53e9e17a6ade9b57ce69f0bedb3a02e7536ed1159194942cc83945d5f28403e9874ec19e13314f0785d5f642bd))
(br 185
(pk 0 0 0x0)
(br 111
(br 175
(pk 7 23 0x8a433123f4b1a9dcfd7acf5d923bfc0e3dd7b1eca5b5ca1721bdfda479486ef3d22a985f4bfb07957f9349ca1b299ef767bfdda8797df6c34bca3b97aefb0eab297498d2170c9e74cd35e477d893bee77d70f7317b3563a783300e17d356bbbcca8cc9ad5c905c8e35d25175c43286db1276f231a56565cb)
(pk 9 31 0x6bad49a64c60390d1d6d2692984198d107953270cd95d31d6ba348dc794c88e0af0657ff9676c692049fd8ca8cfda7ee1594de0ba7d56a41e7de385ff65d2cd3f76b5eec2fa6a13eb64facc6bd70dc5f76ad49a2f1a59d32eaca22e5dd7b4c5f3f3b88feb3853ef2b6cfb349ad8ea5d4f8bcc9bd48f71c1e76ddfb8860f832ffeeb2db5a83ce15234b58f2bac170bfeeac2ebc46617c5d8dca96606bfe26c753079e4fb5e77ef3ecd215bfb239b90c411af5c91a53469ef3be6aff5e14bbd791cf540237ae83cad8be766812cac91bcd3812cc9dc172906bd1189ac8fe1a8eed3483cc8477f17eb83cb35953e9a9e57789fac3223cee717f9a45cf927cb24f22b4eecd957ac86631e51ad707c6bb9b2af5bc641ab6c5379aec27bd2cb68d7f9ee32a1fa3af27d665d4dc11fdbb30cc8e5e7666e5d4fde8babcab694c11785cf707fbcbaddb111c795b469c49a729cc335b1ad74795f6860dbdc9f6a6bc53fe319a85f2cc1e039578e26ef0b98719559c52cd9e2f69438bccacad72842e72c794b27942582e4d5e8dc1ec73dfbcfb729df0e5980e8226ff1b))
(pk 7 22 0xbdf61279c7dde464fe702056f816acf5fd8fb3b38b4981cd0f71cf54ffaf1479f734d7c3df5db3ec9dc139dbefcbfcf2f588f50c0a1731ca86bc6ed18fa90e2e45d6f840249c835f3ddf6e6138f2935afbf8ed4ae874fff71cf73fc0705c71f4caa19ccc5ea4509630813d7dfcba4f3ddf0d66e04ab3109c2e4131d04761557653cea0ac70faa6ff76b4991e989a5900e593)))))))
(br 96
(br 98
(br 143
(pk 8 28 0x1541f3a031d866224f769fdb632c47abc7aa6b28f905ebd33481f9b7f848d226ff26a5c58258de40f1574de82addfd37c36122cbd5ed3817d609f73776314b126a120a32740a59f216325ec5318be6b650bdea0910dda6824a52aa3bfe113d9b07e314bf4cd67593c1214c61c9a8e84d62f5eb1e91794dbfc1e3112091b0529f789a31cb8ba01cb89327c8044dc514f4c637a3197d90534c17d63191fb0a62214624d32f21c98c621f4b85cff4d833c64317adb616ff195530cbc1dc1f9a8f73aa4568b8f42b8252f20b85bfcdf349bc1e7dc94237310e8519972a899109d931c1f0b2f41050780d646ef588fd98c0b86cc5f67a5e15c0bedbdcd7167f9d2689024442efb6294929d6830f3f)
(br 165
(pk 8 23 0x24b76b8ba2b9acdf5938985764975dadc8138852dd3c5bf28cea13b73a159d82f6c4ae75de328c8eca013fb924ea7ca6f2f05854a139b17910efb27dcaf769e65c1b0b8fb96bb25991d2ed737ce26e2fb7106d722322f1c8ed1bbb25343dadc6502317da796417260d9c49e970010a15b925d4bb27163189f2ba7188b4e7115a6d42b4263bc508a5756c566e4adb7bc9fc22b4bc77b78b14c28371682f24ea298adbdef6426b15be22f23eb865cb6a5edc69da62b6f4b84935046fa7942b7ba91f412f7120fdd5)
(pk 9 30 0x2ac26c9d92b2a3e40adca1110d9df598bc6f893886ceb77d0a7f9916b192805e71d94ae4ea6320c94ba712056e2c071343cb74f4da091d8e7792e8eb74d828c6edce4f3be7fae9ff6476d09b6142b9c659599340fa98be3e166ea4d0e56974dcf68bbd50dd38d1c63f71882f7890f9e4f2b2cb1902b7160955d37e97605fa1f9c5eefb87079f7de0d8aeb6b502ffd7897acff52c747cff9b17e995436b563a3e730a9106f55d672528add5323cff934e6ed0b622e9fc2aed70acad306d655d8b04a851c68fa6c945e65f6f598bbd8e14c7027cbbd7a38f376310ba3ec7239d80543f976bddfe2464067323acf3b79de0b472637c55ddff928cbfa5dcbdb64b930982ec4e6ed1bfdc0f8c9bef582fd8f7256f5092eb41336553f6dce904adaf0dc6f1483e4575b61717a563827bc5d87174e8c63a4c325afe77d43cd859e4121729977a6f593c5a744c9fcb8ba4413a702ec4bacd9a66e822ae996988eaf0ee38a63163ef2b08fd91c3bc48b0a8ca695a906759cdeb048aeec635b61c5b1f29279e4e8b6dc64943a4c8e3e531822e82bec1b12efaa1584cebbc8f362e82e3a875cd72ed6e6e476ef31d5c5)))
(br 105
(br 90
(pk 9 28 0x4ab272b2a891d82db1c671d9668e307c830ac242b7b55bc439582b2a5985a5d6825a480a904896a8242955eb1c5ea469d582b7339a51d44ab4fec80b4cb4a4d0085f07ac99c77eb1e930812629639e9df6f5d2aaf31da467125a74f515575782e09a4ce26c7630e6ad8f95df5a6f34ac9952d264f8904f4ce85f80a388baf3cbc29f92719debf1aa0f1949476038f94e6b4676919c673bdf0de5d4091d4b52e599883c59650bc7106a40a5a8e17d519da6c88e823745c1ee729638285aaac99cf498443cbd9af6383cce4b9d1954b6c4acab106a6500b9c451705269ebfa23af1d8908eaa7a33e9af6384b1ce30f578caa4eb706ebcb329b7816de90f8ea27a92dd64893b38b0c414564cbce82c8e24b5438a01123af50eaf5a2555f4b9e54fab6e4b48d0d28e731402b49f5982fd50412830790e1754162f8136a5eadb188f8e24e5aa4119fc16c5bd1ead59c5e5a733a2d1a4e9ea7c0a76731ce2e4c77c985a027f379ec55794f4a43ace5af59a57b2551f45c5e244ce6badf)
(br 45
(pk 9 25 0x3123fac9e4fd1c633ecd176ac443a564a2393e08163e39c4aac2c4c1f7085c5aa47e9cc9f8e189d07a968b88948dd9e5c0937530fd0f88a00ab6b7668d9aac8ebc2719bbf414c434de16b7176ac8e6f99d022e896c1aad56c2d644c8f4776609611626f99d560fc5a677acbc73cfc2e4083ef62d25c4b18372990357a6698ce16fd052381f122f3a26626fe548337bfc4578344b1c6f84d5059ec9e1bece746f0b0af2b5b254c73b2080fd9fbe151183ca41f4e8ec171b94a7d7b1169aa99c2a4c160a654ea38d712153f92aaa096f293389d91fe2c3b55641f7aca4168e2e939f8efcfc7b2e989beb7c8ca8b28dae4a178b1143e99bd2b81faa27d74e841eba9078746ef5b38aadc8511c95ead911d2e0b23113ca6f595533b18817ad8e63078f28507c0f672d55592645b1db2ad38585397fe25082835b91fd9a9a2fefa4af64ecd749f57e3e2f632989fb)
(br 54
(pk 8 23 0x2cbcfcaa27d7449f8969d0ba2eb9bbff8af1faf215be624bd90ac37ce9684acb4e5eea2c9598e0bcbb38f9ef27dcfe27d86adf23aa009fa0a4bb13b2564a125c977a7912d33c4acafe4e2c2b408bd0e6be858e0bb7715966827da7aa9f6cec62eb2e7dd52f132dab296d0966871333a5727829423c425883526a00b4c7462f2ace540de7e56a64b8e92e2b7e4bae71257c56749c65d2f95c3ea9cfc11f9408564f7666e4fc79e550b05dbc2a802b247254fe53f2d38a9c44a5560fc67632aca7a66382e097a7de517e56ca4f87f5d0b1359339cd8b4d9505cc6794a6abe1)
(br 42
(pk 7 27 0x6f3ace38966345da617c2499e9c6037f4d8dfcd2c9238df0bff058d2a9282da3e234d989701174fe17df1beb4fb15130f63d6fe0ba3edf0d4e34db48939bee62e9cc45dfc2c831134b1d493a96ff1ecf10192dab647511b7d361a9aea613e236f8354012993aa718886e1ffb31ab3ecdcbd6955b8cefd)
(pk 9 25 0x5fb6f2ad6c2a2b06a5abc1e6ba927b1c1735ce8c40beb891303ef22f12ce059704c5d4ea3bf6f58dc8ea977fb4e7c62471bbd63b195c9f4c0b1789c9de44cce04af4ea0f30ea152592fd8242e97bd9f6275af95b2b47aac80914d9ec0ad755becdef55314ccf6ecd0390b8dddf0b07ab67399dea3e82c72913d1c0bb18e6f17a825e51d03537d04c393c743f6e458ba7b048beef993ff9495f77d68522d1c57cd922d9a2230dce5aad439b316d09c9d547b6305a51354b2e9d61debb3847eb3f17acefd8fb12aa553a3ec4ad39c742e557a09ca9f7eb04b3b84283b22ee6adb2aff1ec17209115e4e2bf95cd5b932ea11deb5abd56f2f5f3ca366bdb5d04bc4133aab5fec258c973a3d2233851fa5a560bb854b623d616470295f0b890491118ecc5bcb951e51188828e98a7dcff634a3c5f19cec0b88c5d7a3a4aa5d3ebdd50a8f6028b05ffaa8f647174ec2ade45b0b77cf5f5a5df6527a9f23ad32a5d338e91cd217c2a3d93f2df)))))
(br 91
(br 170
(pk 9 26 0xdb5a37f3b1d5353eed0547aa86a4b238dce2d3eada4eef239e55520c7b7ccaf92a95f17f89ebcd7247e22d74f29f47fbfeeb237ffc132b8f2aedc5bc241e15c619b60a46ff115573a093c12758eef35dde1a758c31d27a38afb8ddb4c312c97673f5085abdcec70788bbc7417d62383dda3a0a5d11fd608f3f113cabec816af9fdc823654a6748e0a3b38acaf6d3261e55916e0e50bbc7f176bc1e03b4dae896b49e63be2589aab18ecff72037b98c2cd7f5889359c4d6991cf28719f12036db1ce637e3e40b2a165e3d6de73f71c42dfe2639d5d997994768905f7b5c4c8e26af1c5424663315eb5d91ec8eb597f89aa8ce1e45d1c7954cfc19846dc94d2b855ceb25ec77ac4cce17be8de790b1877659518154c0716a3b1ca44fbca296f5e0f6989f17ae2ff59ee37d56302f381498ef632f670bce35f64020aab136f640a3d9a37cdedc9424ba2b4da105b13b3db134bc8a628fcae77b181647ae18ad534d6ef685af3e5da98937)
(br 90
(pk 8 22 0x19c58c31db1deb067cebb23949939d1bf1e22ed9742bcbbc0755b87e623284c140a34e9d99d98b238a9c34493f2384b72339135c7b2eb1e540a419be3e6994b6c3415ce3b4b91f475a77d95299d69f88b84cad56d94bd626632d794db36c491c2f9bd54ce82c71d8ea3c446ff3bbee63cb9a7ad171b94b1ceb23978ca891def410e91db6d647f5c4147779e51d47bbe14823ca26a8bdde794625d5222f631ebc7239e52646790b0589739689d90df6475ac97b1d04768b96a0086615012ebb49e1bc9)
(br 106
(pk 8 29 0x2bff4def6f86f5b3fb923fa3a7ccaa989a2f95f4f0a8904d932b0042f0beb168804132e520c9087edf32ab41fa7de50499deb769d8df1956f892927f384fcdd1777b7c2e743f2799ce87e242013f5e20f5d7c56df1da7ffd5b04f6898fd73bfa1214fe533a27e7517137693dde0b97e2834e15be5d1bfda795c90a8919e5d0058af58993ccaf391016c8472f07e6483efe8fae732b8a3b09d31ce2982e5e4d12f5e56ec2d9f3f4391ffd65ec73789ac848005d9c5c44eccac12e726dd86a72f9f93f82134f049b8ca8770b9777b02eecc56f5f78a327d684a38bdf6638ddbd6ef2397682c7e7228253c172f7c2140b91deb158eebb1)
(pk 8 27 0x39c9f3d4c66cc9cc49b66cf9cdfa09ab3c55b9762b6cbb19b3e0a050bb5e5c8c0be558e7fc116af47c1205c8eef2befd972ed795fc9cf28b7a1fb4d7b01fa04ce2c1be4fdfb2e8f77897aa0840207eab20476324bd8a8fd511c26b955ef58c58ddf3c5ae5fa0928eadce77849fa14794177382bd4babda6d048e5f3f0c4c96762d927d5f0feb459e53c58eefa09cc6ad0b0aeec9a977ace179437223e7bc504a555de3a1008ed3e6702e12bb69bf412345abb9b32b9a3feed0206acaf399a64b154c4d82edb37da6530b7e93))))
(br 77
(br 139
(pk 9 34 0x23c5f4b06d2aeca60b15d58bbcaff817de9fd94f2171421e51694ce375dbd291d07fd80e0b9c91238d587972b7532737c1ffe285f6fc474174967a5d8b628e35ff21eeab6bbc83fedbe0cc5848dccd8f5d50ea3882fd94753ca7569876ad9955ef275babe1f097270cce63db344adf1be37f28fcae0b59b2807ef784fb534d1eeff2fcab19954ae717d9beb7668ecfb8fbf816df655c9597f8c51e1f1598dfa3bda60b84d931b34331505861890183e4eae115b3501399f6c63b233b446452985f3f4ba7f338efd6d16ddab73ddfd35135ea38d014ae5d16f2157fa04257de55566747d0e49c06cd093effd6511911f6cab7deec53fbbcef153de7097dc09b3e5da1b9bb0dc48b1d8dcfa894e9e5eb4c717ba3a874f784b2fe69b382ee2371497e74e0b4ea0decff8f364f4fe164a0bcacae0efbb4d76ed5b9fcfb169fb4eff8f8b2446f5229e99da77923efb167f0abfd023cafd037ee56790b9ee4a2b05c767a7e9efc2a60ab4c74f4dc8ac3376a3ef566f385)
(br 143
(pk 6 16 0x282e63ce74076ba3e7301ab6fd337dc3a0af5fd9de2c80814eb9cfe198946b6c6ef4ef06c34e2140769df61b8342bd5abd60dd779c75bfdceb5404fec57b9df23f5666cff63)
(pk 9 39 0x6e14c362458256416c40fb8955d94c9cad2efb0e512973cadc8251dc2c70ac512708eb25d599ac6183c4b34eb7f035de6e4735978b9028598516479a8ab1275b9295c2b9ad676c2a32a248c5d23b7d3be3e9b06a506e25060d8ba8bc2cdcb2852982e2bca82d836c677e5c5d7e8df4a81fb712cd207fc0511aac2bb929f5a83d0e5922c6fff8be7b927f58b2bcf72ecf28e97118b0a051a0f6394c040d5e9f0d98c2f83ca58e2cffa0225360726a4057add957241624c4b77d8a7f0d85494df536cd04ff81836ef9d9e48829895d857079ad351623111acba0b98c816691c0603ff9f6764af59d652c7ed06626a93aed2e15f66b3bf6c5d4a6fa0580a2da3c3ce54c6c750b92f37d47b35f63323019da0a1a32b152e03b1d354702d94d8ede80b65585624a615f6234041e758361c7a7b855e24f8e523d05bb17c5b05c12530dbec2bb852e9f3aca516d0e5fde297dad58e9f4717b1836eff58830359163d4acd4d8ef5c47fbdcc0577ffc004fe9b7b9d0482e7f9bad5cb6adb14830b902e9380c074d4eb3d23bbdeac77adae8fbdc34e6f2dbe7)))
(br 70
(br 189
(pk 9 24 0x5911c477e89ee0ef417de3d679727e0ae0eb56b91d36fca0f890f6ef39d40b7b56592673a045abc5e2d7941f954f951edeac8adeb4b88988f42bb4945a4cecea8f79c297662cbc814f25d9c0a5aab760f8f2f78edaac618cf8ca5e1a031eeb86cd6630577aa99ddf5913ee2d08c2d9e88fda873acf5a7f5ca58e2f8209418543d2916345a057a4c655177b540a0bef7bc05124711279e53d84f7bce18891783f4bbd74b11c0feecb212ca8ad9fc87942b4793a9cabb0780e59aad75ecc1f86b4ef582fe8041f92a0f40848d98ab3d3384f66f5a576e4c606b2fa60fc5ca2c2a0a9e7db96db8a3e768f57528c02e25234078e516e70d73cf316da3e3db8a7508157e2fae2eecbbe165a461be4f7a4726118507caabb2cf92c9768660fb9c8347cfedb3b5691ced1a3ca4d12c7a1209bb3c8ccfedb23869657a3e19571f20fad20657129a1268889b8b3bd60b43e896670d053d3d64f4c3d677aa2edb0d47c257655232f63fb)
(pk 8 23 0xba742c475e22bb3162858ad1739fd5f3d7b1775da6788c46d6a63279a74727eecd78bc070f93f21eec88818f5a3dd6512c225adaf99cdf111e2c7f61c32e07569bd1582eec168e47ce9ce5d8b8213459756a24f5b386e7dc2c7a8e22e7c72ca07ed31184adc838ec88f1f116399d78c41ae4e06ab3363385aa968e3aeef3be9c32e62f47afbed925d5f1269bd7a7033971ec73a879e07e8d56a70a8ed655576bca1d133dca7552d7e816fed34b9a764df388f2913925e1577b5fd6bb0ac4b1d77c81df70ae7f2e79467f58f28b1e55e146f283f3df5c445533bfad3bd7b32e89a57d3778f6ed28712a91a25bbc38a258b6989816896ed4735d29eb572119d135e53388fd85))
(pk 8 21 0x263722c47eeb279554245695da759403acaa823f703794f4aa9ed35d8b0065696cf2ab7886617c26aa7947d5db6cba0bac9d8f179124752754af2e20e3977ad6e4ea4754aebb594176b9fad39e55308ef7115f576158946ab29ae56f2b8a6f29ee542253558f3c7094daeb288fdcf2879ef273a85628de57b9e5be5080e0b4713638ec74f2f5f38ca9347c6eff2559670accf545f7b04eb8252e1735c560dbca294decfc1e56e5be3af2b21167fb))))))
(br 72
(br 170
(br 112
(pk 7 24 0x1e51fceb2c2a475dad53b8ec25b603597162db1f4b619658cb977f11b6fdc25b9f5ec46d72c5252606acbcab2a4a9e516694388bbd44a2a4463b0ab6cf52b62d6d263cbfe0dbb32b8a2547a2d28aa7a673456dfc9f976d891bc2f2e964b8899516794463259611a209e7d88951fc2c74069f0935c4e1a641aa4762fa21b35dbbdfe032686c7ca5a0429d8b14a3b6275f)
(br 92
(pk 8 25 0x3dcbe3e149a7ca7c7b32e7180e2542d7938c3d5f17fa91ff79f8655a59a2c99c6f5018982f2cbd1f3b56607d6c9fdf403ab7abef50bf72a8e97b6933b5d3b97a54d3fd76f50ab02c5252e94ecb791186859bd4556f45bde876b8c33d51cbc29de47b65891285a3e3077ab0091cc556811e92a5407e9f0b31559e2fedd88a62a6a7d9a5edc8364d0f23ef5633b53e2694e7883e773705895fe4f07b2c7b673d3ca3b8e4b88a4d1a44fcdec8fa04d727b2f7fd0ea777f5b925fd440bca33b6de7f28f2e69ea1d0382f1c9533d7cc7223fe585)
(br 175
(pk 7 25 0x2ecf2d7c977afe52f0678ced7c7205ae57b69d954d22b5c97d52d6a3b09f6bd5fe794a0309b72155db6cf2849191a88dea7b1789c12f8e6f3a1b22b5db969d44b5764709779e512af7ae68752a08e3cba455a855ae5a1647fadde4abfc34263e22cb)
(br 152
(pk 7 19 0x36b4cb5e875a4f22094a96df59da4637628d39a23e5a375419378226068b33d4ee6f32cb32d79de7bf75ed8a2c279517e9c67179941c9ec67e0e69fd69747c9e0b2312c3e38b43d8b43aafa9556d794f56015ed3f6b96eef5b1)
(br 182
(pk 7 30 0x3788c573763b2e86c75ae4649dfe20fb5453bb9c342a2617ddf1ad7682a5a777786c69c51dbb49a0fca8bbaa94afcafe4ad86dfe79bb2be8f1f2966f77a770da545da5cd05e3874bc5eb5474e2f099d55f5096eae58bc894b67)
(br 242
(pk 8 23 0x2612b4869d255da52d705f6935e3e294a9ef9537d639d45c942c52ce648b9bbfc17dffde668796d2542c74de45cb4ce6f5ed56452553e8fb5c74caf3341286fbc5cf5ed3276c10d97b148be38f725e0e6e0d9936faf44a19638d24debee0d55b64e8f92e6f3fa8854a4f297bbdb7f94696383d1f373dd2a1626ff92db15ae4f64fb34bc2a1b6d86bfc48462f414f9fd28d2788bbb)
(pk 9 23 0xf56914e8f62b6c2a5d9fcf4bd8e3a0f6d8d00b3a539caa16697f2919f1dccd2471da1c34ba5a3bea14b4a7518ed2df40d4bcf2819ea3c7dfb43df55dcc78f14e4e64f56392ff8a53ef50da0b5db61a7fe3b144e9f0d66bd77d0ea2674ee23b486caaf29ea74654d3efda66bd44e7ba556c2e58a1dc7260cb34a4ff558e19671daec8e12a26f2d2544a2d8a737f9ec4d134d7695ec6f97af8d38a4b6ad9458b1e5b434d133c7e9c30c12364d4f8ccfc8f3b0dd1ebdf68ed8f4a193ca8722b1436654dc453f4ba7dce4c4720c545207993d238ec2777c744d54b545da4a655458eedc523195523a327324ced5bea0c38f32a4d2e4a7e547b7995c091f67a2e13510cc764aaa5b5f277293ca22918dc9a12d21a63eec7b56fdc152b64d77f23e54137b6d8e16265e0b25c511cb)))))))
(br 106
(br 210
(br 124
(pk 7 27 0x37ee7a17c07b68ec64b6d12fa05fe8dd7b3d6c467b547d4b45c3a8a0d94a69792fc3f1c44cc42a5ec556cde8e25b19c9a1dcf147c77a70caa4ebdabe9bf59fa5e2345cd3cb9bce33b83b2e527aaa173f1222ea171dbb068e79722b4a3e56d7a6cafb889)
(pk 9 29 0x3d67ac76be0776ee1380e0bf1f9f39c3c13abebc4febc5c31af8d8f562565d57b94504bb6a888259d4b13f5f768c7d73b9ae227ad1c29951925ad88f96655364a76b8abe0a677a066eae4cbabe675dc67383c13ac1ef59053e7436cb3ddae072eac45d1d0d7a7073d167bacc2a16af471edd8b61c44ca9c536ad8ddeb25b0cc7c2c468b65dddacb32de95ff732c5437442ee2cd3554919ed76965505df438642f3b923b0d1a63e9f1d99659704c7da42ebe192308876bade0c3b2b2a9a9b327cb054de41f683a1276e5574f5446c5127c4c3f7d168798a3b4eeafce3061fe27aed5d829783cdc30c1e5e694a69d886c1d8a964d1189291fb3e65d96ea1708f44f17a8c30f56929a7b41b32a49fd6524d1199cb4b2011914976be13a6d8a5dc7b327cb3a150f42a88b055ee161b5ec143c3282b52b112ca694fa2e377ac7aa4cbd711190b15b383d33952d0ef9ea87427394e2e7654f105077d6c08ced2b6a5c0b17738cc1078a51e7739d951ba1c36620a057a22150b93))
(br 218
(pk 9 23 0x169ee6731f6937944bc564f3d1d0970e558a1913aa9c5364a3d74507dc36a27a7ae7c7b4b9d16d5288a8f7053a4555159916a695b99029ebd61511c0fa8f41459556ad77ac36453708af585c701deb69f111ba6c0ad229c56ef67075e80bf749c28dd453627cf9684e8e39d4b69fd6b6a5d7b112ea9756c650b6c1d367ac3ba7d9cb41d9a82a3507a7cee4c31cead4cf950ab5c8da28531ccb5c73aaf6821e7fb9ebef13cb562d147112082ad6a8f4dc3af289eab76358b3fb42ac5348c8fa8d7d6bd9fa33bd72e34911a5bcf2cee0db4efc55b131e191bb14de4ef1e13aee7ad6f964e311488dd1eafadc45ba9974b5ed1f0771751cceefe815dc85cf7011fac9a2bf3dfe82809d5d95f5e0ca8c80cf9ea0d13b55f583865770affacca327286c9f3508a753577aed3b97738854f2a086cd25ea214f5889e52786e3c1b26aceb544537069ee6fad27162bb5df1da4675a5cba2f795053e643666393b70cabeb4673ebbb3bede639bcbdc9bcf11c27a3b4a6b16c377ad3fde278eb794c7f5cee38aee5be58b1ae1bba8932c2b37050bb1)
(br 226
(br 98
(pk 4 9 0xc9e8a097b9ced5a628b116220eecba89)
(pk 9 24 0x753ea5fac9a166742c7ace8cf04699f0dd10eb783beb3bef099c274d9be853147ed1252eaa86c2a166705ef23d782dcef2eb9110144beb9453388fb9ae52d8f1af8667c5273a84e795a77abb09bae4f2a5c49c2453393112eaf28d34b06a1df7254272a09a2adafeb854b5d849e21dc9d5f6b4d9957aedc456f63a6a96feb8554b4d3a288979beaf6126f33aeed4caf2432274f83f2ee278e94452ce51aec391ace8d3c11fbeb975eda43a27bfab6a2e9782141d82f28a489684822d24d5e09d17b9661cabf3e5bbd61dca88e7a5e3b0427e563c00427e557b115984f26123a673cb1c651e72ca8227253217a96f9dc324ee1469528709a79ebbd814f5dee13ca73a8b49e8e135dcbc419dca2bc8a599ec78f2d55d8644995c523d554b5a9d6afa5c348e0a5e165ade6e7249fed2563858b476adf58589a4dc2c71afbc8a370ddeac741476912bca2f27dec7b9d1b97a3cf2aedcede1daa76aabd3d60bc71bc0e7942a5dd6d0a25deb163b93660bfcf43a02efa094914caabeb73a3d139eb5e2257dbca2650ea7cde22373d2284eb4b53daa0dd66f28152990c31e51ae5da7ba8c910776b50caf2ea071362d865770de3c144b1))
(br 98
(pk 5 14 0x5a261b2955417aef4e3595eb18a3826c4a58ab284a6d6e74269417)
(br 54
(pk 6 12 0x4bcd85b4e314f15a320ac44ca2346f297162e7194da3d1fad8c433b789d1707e21c7da1540a4b)
(br 234
(pk 8 22 0x2f76b87e22bd84e16714b952c5626b577b1c2eaf43b8e671588ad4275c89abacb90ef79eb5e39d412222765f70a5f0af7947945d54bcaeb90ecbfa87e933d5bad4e26893caa583f029a31f22935f55ec56c7f70969d1c106f71c6180eb543bd44daa09d8e63bd6b9466f5514dabfce86ff50b3d32a88648ebc4daf298f110fd57d79294b772cdce267a8f794139e51b8c376a5c2a25884dd38244e8ba6c94ce19444004226e230aa6c95754518a7a3d5f18db94a5c2e3d62c76e71d09c7f82889a708877f580e7ace0f313d6522c671397e38bdeb09e88715eb47a5eb2a78670592d8042a409dca89f8a9312685c77d76aeafc42e4bb112128d3f07a2bdeb79677)
(pk 8 29 0x1051f3f53ed838009140eafe9d69727aff177a96bd87dc94f0abe1b7ac7268363a477253e52ae44f711123f764d44fd4c7412b02a8bca123d31cc8de8e510a197d635935eb34ad029edd9018f2ec33da32ab6a2711a5cf8a7a76b7bfc5b47214e89a269aeea240a1d4f510957cad8832f445eaf5828159ca384aef5c170886e4a1705b11d0d2cf1e415d5da9b47a2dbdc2c17a220d8ee231d069faa70cefdf598e0bbbe16b77b88c7eb7929c6be595fd5b5a73ca62710a594e2aa71e53c444293e757519ce29f5ed4b059abd64e77)))))))
(br 98
(br 210
(pk 8 25 0x3d116da71a38c1e635a6177c7b13188a8c8585d351da64e2d953fb34c2f46c1647e8e28f95eb311e914d528161b7b04bb73d944af70cac1158f6adbd694bbbfc67273a19385413ae6afc5651d18e3ed72682ebc2f41c9d1c7a1b057ac176aff3ee5fd16fe511eec9a696687bc55514a885c557a944d4d59cc505c0ba53a3d1ed5220ead02ebcf7b8dcc5fd769fa61f8b3083c649a25bc0e89699b)
(pk 9 23 0x22b141f9e2e763894f78f9d1edbc831a76c7ef788a07e2407ed71d2eacf19292f2a26930242cbd1c7496dc2b23e8eef66b14958e82c6318f583fecdfd69d6d2692dd8bb0a52372685c0c85ddadb411ed1f6283ce28d44ca55b07ec77ac8845766b3fdc6322ddd6d46a4d08e9cab8a13c705c2502e2d04278e37e9cb4ce33b18483f4979504f2a5a3d9358ac9de366ab670f66615b6ddea5cb536d1aaf0b4105cf767114720e58c5f448c7762b0ac8814bc36820bbd18cc36a718cdcfe8ca5d8397a45c23a5dd94238e47d8e8e630e8263e158da0cd4b70adfd1b5949ec51163afeccc511f456f2513416385a96bb05cce129a697fb6ffa267f59ca21dcb567860e610ba96628b2ca560bbb0a9eec647d1c63be51585db41c91059acd2265eac64e1713779843cf411d16af6d8f714add19b081c71faef6402cebb2396eb58a455117b1464592e5b8ca613aa2157f91d76630b2dca32f8a33cd9f956992339eb272398cac7a4a45220b3098d2e4d2352b124dbf2b14ce0a4515b858e1b994c7224d0bb1))
(br 180
(br 92
(pk 5 11 0xb4ade83d985f74f72cab4ec534895792e9f0d53f)
(br 166
(pk 1 0 0x19)
(br 136
(pk 6 29 0xf75a5d43b5d938ca9f995d58adb118586c8a22526ee8e64e35a709cecc14b77b8f7b4b414e92e2cf7c9c984ff72b1eadc7b56ec165ec6ff0a8b7bdeb)
(pk 9 30 0x7b8657de155af6b6887ebb4d4b6a55e376dbb42a13bfc4cc2c5029eece4506a16152fc74b94d82dae7a126725eea972d39e54d4fc16324d4b95d4ba87ac28b3d6cf8e6c925d34f5cfc5ec676b1dbcad8bebbf71df8e2e45d578ce260a5f8e4b959fd761b0b969048a98fa762975ff0ecd8bc4e4d92e2cbd84817e835c259e02f676e0750cbf47ed6cc745ccf2e3ca9a23eec54da7ffd04b8445e5d4b0e874c9699c2a23af779e5e130b1fdc690aff87e529fdeea9b3de7e4bcf720be0ca79e97975aa2f795de349df48bda5e74ed121315f704e2e49d4df4bbbfd8a348d64a658eddcf297cd82eec817e9eee155512e9688dfe5bf7cf7612eedb62b1c2f933e1b858d2ce2ee671aeaaecf71637970cff9ee347ecfc3b3627ee132bc16bad1384c2160824745b8bec5fd6139e54b97666c93092ffd0bd7d1c9ae7a7ad7ad53b849e50a27767370d22b309f29e52f2531a978e15f699263978ea682c5ff702d5f2f70b27192be9e5766a58686a09f4ec50284b4eed51157f82a619b0ccfe3501b0e4c61391e33e38bc598e37eb17910be30c15f5351285cfcb79722f4d135e5f77fb4f95))))
(br 90
(br 226
(pk 8 32 0x1ab77ac586d3e9745c831db9280b6ce63dbf8e82fb4a42fb9c444615516681581558dc079df1d4b0be453d1e3258a70e9a5179f27701d1c7b0eae817bc3b0e0b3c688f42c6c69f513e779c440ace4c7ac9d51794aadd84a74bc8e76bd5d88e3c9dc17eb63099bd765e71724539fa3a3d88deacd5a0b77968c314e7e8f67147dc947b6c461512383cee47e893bad1120852e9349f05a2e9ef42674471de711d8cfc59c1a132e9fce889da833ad04262c9f871ea781638cc620c751f1c9f26890f6aa8b9e8898c471224eb44d3bc7815293b96e7b5e1ea2a96634393fd982d1d2e55e7111eae8b42fa99)
(br 218
(pk 8 34 0xce5b9d1ba3e1b1ed9ceff54b70b92d701cde612389dc8d4edbe395f8f93f230995a5cbbc28751416c77944427444abca2139dd4b30cf877d41605e16551f7aa7d45c42a0fe17b6a82c4d8c47134eef55a2aceda58dcdb456256722855d4bacf978c30981cf56f09979c71c3cf31e77725e89554bc4acea25a61657342f7ce671ec2cab7a0b0a4c5f0fe2ddadb2d11854d2788904b02a23b7ac17cc34f93e095ec56139ec7cb709cb7adaf27cbfd63d6bcca82672b77945f3b82d28bd9c3b20f1dfc639d0eb49ea2c6e0a8227b2b3b93feb110eb1de5065f55a0ba205a0a5c27195ed520879323ef5a5c8f6266955111953b9e91f824b1e239789afaaacb376bd414ee417942f92b1cceaaf5b199015295f7692b6d3b8bbb)
(pk 9 31 0x13e7aa21d8fa2e0a13472038e0ee6b38b45895c4c7b28f4acc722639c45bfa9ee109a547c1745a6819ccd22b05fac6505dab9c4447519f6691f4f8ad698e5bde3e51b02debca02a53cb54321b6700567c739aaa880f2581ddc2fe9c47f82c78f9258d98fc905f0779f2acb33d52794eeb9089e8feeb95a86cf28df1d8c1b0b4f82b1636ecd70b3ca611191ddedb2693e6726279e514e1388b6c29c42a3beb38ce74169e76a973e2295760299cdf259c46866886ccc7112619695120c7aec2b6e0b5b3b8f282d1dc96d9065255e70cad77868898d7637f51273d40e1b186e4bb4ce1388baf054783b1868feb111ea91eb3990be2f70fcf6cd0fe30a9078280e3e872686d9a637a96f3835459ae77944fbd4cd539c5bea75b647d546186c8ce235c754b45c8a2332ef82d684d1614270d82c7493b093ed2220b5211c59e5a243b182d9c9f05b398cf1078ecee3f4d3eb261e5a28f8a8b4144545b6e7388c309dc9551d11856ec7a0b321d550a696b82d143ace0d97c78898c9725e49c1e7105319e59dcab761df5a59f840bfaddc91fd3e5e39c6189c6e451164f1f2e8bd6493cc8fe63ca854ed031185e663ce2cd6d89)))
(br 111
(pk 5 15 0xc24c1dc53af65d366ab3c4b5938f62b3fdc51f0d)
(br 74
(pk 8 32 0x18ed9b0bb3977c83255a4afdb8a74e32e8a23344cee0f0b80d558405e6d6e5d152dd8cfedb18b3b9189de7c8ee73d2d05079327e36186775e4eee20242e02ecfda7948e2b6badb3faf824548ace4c6002d2b714e5e9c65d6d92a2377cdf9380bba553f971aed0b855e276bff2a2d550a985ffea0766e77134393c2f9c42a61c73fd3f30c7c35cb73088d36772d25a4d0b890dd1c0b93078d2a45663554113bb49d02bd13ba2e7a6367c7155863e3a9c6337c9c151b9cc4675aaa0948883d1f23a7c744cc67a4b73f19ad2ef99d35112289a08267c267496cc67a0fcbc1d79a82aa29cc61ad2c9cf15bbca09113d3393446794fe634e3ca99)
(pk 8 39 0x7699c1aab73664e7a9424ed24ac706aee53e5273a53d0d23bbe644bfe4fed8558a0ced2ee496dccd14ffd0cdb4b70a7c736601b1c6180eb68a70a93f6f9398e0d42414e9e59dc05d8e194ac59b1b37adcc9dc8c7b3b536951eb9f1b25b27c4f890c9d19c29ce6d5b0d9341dd8b567f857da456179b2e8d2464d8d86867be4b6ad8f6872546cd6eb4cd4db6e089b05c73db8ff3664f2adb3b92d92a232e8681deae8895c439996db14349555928d9b1d8438b35282e5a155bd504b0e35b6770d8ec2aaa5ac50cfdaa292db615551d968ce4e611ec0719c6ed7c707930b435f516bc51f))))))))
(br 78
(br 112
(pk 9 32 0x17cee4ffd816c49bcfbf508e2fbe09873022711dcc17fec73223bd0d8533de5c649770cd761b1615de553bdeb63b3df9c471fce17156cc632465955b8b27c8826be052389ccae2865f5398d0cbdce9815d8379c2edb01a857f86cc68705cfb4bbd27a53dc54166570217c7652fcf62aedb63ae7779eab62ea57e82a34a3bec9ddc4f5de16d737a00aed3ed20ba7eef859fad37ad6d5b8c91b356d95af827731a4ecbba2d883f710206c50ec78b4a0a67ab63bc2fce1f72ab69c46493e1a85806b69b310ea71f75b8d6dd106c01c7c0490eb1f62ceecaa2d89c2adb6bd1204221abdd3e5d7ab1ce64a1b9a02debf8e9775abbc6fbb5b9faff39d8ccd127397b8832d271139f6971519aff6297b5c7f32cafdd7c23e127a64de037f7aadc649e2bb77d8aef389a42a1963f729aa9b)
(br 105
(br 90
(pk 8 27 0x40b5d33dfc769d53eb3d7648a972508885f41f8894aacdce99a69f5ec459cda8b3fcab63a732be76de03e34b5edc46be3423d7e021fc29a2754b14f5c79e0f3db905111e35655e988759fd9436647d021272d3983e893ca64a298207d7fad8f16c1a6dd02e72294229cbacabbe7886920d031f4fd8e270f609ebf939eb1ff4c8e3d915562213958275dc23e3cf52d6d70a7eaa29cbfd6d31111eca7c069df5b4b1c7b8f0a5026756ca147a7ef49fa7cb5f5a0bfa70bd39deb3d53558578ed3971fc8e5363ad53e3a7ac1ea2654b9efd81df5c1638beb3ac96a7ca65efeadb3b8836bbec654f9e2fe97bd9259257e5d1e242f67417693c0fd51db1f122fb71ecb8ce69c763)
(pk 8 27 0x138c4e3d8d9adabddb813b0216bdaa9d33d6d1e21acbcee594b6174f5ceeafdb8f616aa75b6893b8f3cab07e0a32bcb81f94d7bb75f495e7e5ba04564fd5fc9c63d538f6b72996bf3cf5db417094cf9b1fb5b078db87dea637ad1f4eebc26782e1386a34bf51f53553b274fcc79511d447427ec5331aaaf6ada5c0d59b8147f844de3aee2d02cfdce1623ac7e547b20d5f5e788f5b3c4274b93f9f27d13024faac70d3aece195596dafed11ba91132ad3a3d6e24271a381f3afc47b3948acaada52fea582ab213aff62be7f53afd95f95d1e2b32b650dd481f871903a61fcade8b282ca6772f152da74fb1d7b142fe250ee2983ff5ada5efecee3c4815dcc08ffeb56d1fc20dcad2b8f6af8f11583f2293f534017f495e5d75204b7e10bf9))
(br 175
(pk 9 29 0x164b8569f9c528957d0af342a3c46fb8950238ff9654eef5bf4db7a89c979b095fd03f22b4f9acaa6c2e253be5da747d9ad76558e0b879eff03fe11dca7e1dccb8fecbb6d9a22692e96f08ea7fee9b1ee77d6ff26dfa1382e3d74b1105c274b97f4fecbb42b684cee09dc23b56a6388455528549d4352b9692ffe0cffb18e1ac783bb68acefa57cde69cbadd651dfb9df5a5367ba047b56cbbfb06a7bf83a0efeb1eda777d6ee13a5d5b4b601fd7d3a86543beb7f4d8d768a73242b2ca97afcaefe945eed32855b73adc347d7f4ee56524ef10c7f5d7df613a3eed2c934855eebb2eef5ba6c448ad39bdda151dab673fbac86cbc8d74cf5761daa12fe81fc78d395aee3d114673bee7ba3925aeab63fad110f3da7c22774aefb76bf9eaec5694e12fa534fc569ddf66e4fc5669f2a4b640a6ce1b70bf9)
(br 91
(pk 9 24 0x3c46f0df718f392eb9206ae27be38031aa6419fc171c5024bf08f5cee9ab9c810d93c1e33bbd8d3f1feec5d220b8bcaffb9fc171ed767528f70c7eece9f82e963e02cc6bdc92ea0a7d47dc17fd4cf7082e408eb376c2a1387886a5be54979fbbd1f4ee2ec8fb1abedb70b88c634ab0b80c9dca749615139938a4e33b835277ddcc9fbd005a77082e4eec79a55399a78cfcea74965724a63a849e971921c80d6d4fb6fec9dcc638cfdf681334c68ffad1ffe0a79dc2a8f654f132aa6ad8583efd27703b9647fafadaed3255b7b94fad752776574e1396d9723e7ac3b915f895f0efdaab9cb5da6488a7c19252ea7b296d970909e7e7acf5a9bdc277dccf7f43796daf8a51c52749e6b997254afeb22b4eb7699a7650909de2515d995129f04d7c6b81de24fc6ed73ce29f7117791f4cf250799c74bb1d524f08f5f1d2920cde4bae23f67b94a1d4afe9878cae3ffac949e22ef2cb6e29f769cd457fdd022933bbc753509970f92b93f376b922a7da6974ee171ff45a65aa3848f1139280fd44dd79e4bfb9592e1de76b952c8ab54f86fd65e377794564be77e0e7ad3c7aced505d76220f8481fc780fc1747bbd2ef7338b4ef0f9)
(pk 9 32 0xf5f6792edbde247a1d5a679471e7ee0a7c7b55878f9f531b6cdb05b180ffcca85d8e79b70acc6f533927553989f71adb1c275bb6c2a40fb8fe31ffc7c552abdadb9ccef190ea3dbc9e5756eff4a2dffc78c7c1763974715bb1c271a151c52902f33b857c5640a7e1ff24a648fb4bb1dea7582ed0b4cfd0f9b955a4b654aac62b64e1394d6e7102ef525019fab3ff33c29a20b9eaec8e1af76b9f7558ac709cd2b6ab095b81779259764e3253bcd99a9709c5e7a13f9e112968e8ec2aada3e56c9f8af81dbf2a2cd7fecb3da56e3e973b52856be1a49c330b0be6756cba80bb483738c9514cff715baf92769bc45a811451d649764403f6769d453e4f2d2983bcefe4795b6e23ef1975954a0657ffcb2aa3a4f2f2d2ca3c7b6c9dc9555c2e762acaef344eeb499f466c5ef54bb9c8e9a93cfbff632be57cba8f288e86e4b77c9e1dedf2f18740c3a3266c67db7a91e9bb747cf2b47ff723ea91ffe3ecc94ee0df7167bcb9fef763178699c8345ae3a795a03117a9efe347cc6db257f8b735376d105952f0db1dea4f64e3a73253196b4faeb720dce95dda5533c79ef1f14c0c5ffef119f8703eb)))))
(br 112
(br 94
(pk 1 0 0x69)
(br 69
(pk 4 11 0x9f7a99510d9c415de036d86af31)
(br 103
(pk 8 25 0x2cf2adc076bbd77cd249c17de07e2dcd6f5040703f5a88d14cf0f53c275a86df76d310f7d5e2175e85991e5870f5e57db4d0445eb195abbe690a77b184f5116f53ca1380d3547058cbe532cfe794539fa0def8fcbeb6e2eb9836cf26a560d2d574e20a7f65a044087bbdeb56d3b9d0f28b5ba67b2a55f5c513c8c5b94c14f295bb3c795817a2eea302a29d1c1c56539c87456fd02d9ebdb038c3641a4e029d6903beb0a62ab0d94b2d3587053fe9d7ac9a9ddebae7ae7c45a5a2e6311c7)
(pk 8 33 0x657d106d8d9662f183deac7629773f8ec1a096f20c333d5e5641530ade514da5e34f8dea41a618340e025bc8bf7d811a532ea71bc67f0c853485fb3c59e536fcb0c8c44b2d422398ef634927c50351f49cc66965a0478f2abb808f4813ca4734b2a17c16cde060977878871a9dde3194a4c67953e338e1fcc8537f1a0f3c66498a02c7b71604824cb2d3ed2f183d8af5639fc5447daf479ca26252324faeec73a319fcde0a970be0b69a83d011d3ee56a3189058bbea13f8d96198c5a46f5231f78c91bfbe55381b14322b54327f2683d3e533c7542ae71d8bd0603778ea8b9812031630cc44fc7319e523e8e29d6ef53ecc0bd05ceebb5b98c24c48ec75e730cc2ae7078ec7555c4aa62462b67ca2d058a3bdb))))
(br 152
(pk 9 31 0xb19757bc7dc7c471a0f3cb6a2f7560954dc4a1a9fbd6ce7db103f9c672d7791e7719de957342a779da3d17044a1ee4d90b2285bc391b2396a6e2dc9037961b6e0dad8559a24cd230128e2232a67b85fd59e51af69ddae5d2da560f03d9c768929fb8f92989e53d321bc4b3f1297df5bc5b6ad9ebe4974e2315b8d4e3019ccfe5008f1198375b0b2da812e82fc6724f6b4592cefb6d9c4778ac1f41339adae6977d06e28b039f6949fd5cb2c8ab3462164623974ecf5c692305b2905b9bd64d48eb5df1bd4026714a7eeb20d51a7552854c9fd47ab6cb2e88f54e2b6b86cd675bbc89632412d777a777ade2717070cd5251a59db6e1375e339a41e4f69806f48e325a4c5e5ae4882160e74d355e439cd3576ab6b28e645b760b4bea17745c1a64d6cecb19de8f6038ce3617dda0f238648e9e23439e5c7)
(br 92
(pk 9 27 0x5d0d7091e299e6ca3ffa4094a9169aab112848a6737213a5c8fc2de1ec55b655079e80e4c2b6b564ecaf69f6974d57dd98ad04bfcb115f164183ce6129dc29e0ad45af96276e2836be9e54cf2534084c2f02f10de378b01cbdeb5bb709a0d5aed6f8f84d543ded6f2f1d29a511e52c501b6c3546cf24fb229441eaa12153fd8665a418f6c52294c6f5e37c7c94dc47f9cab92463389e38f554eaf8c71622591b8424743be413d53a3ffa1ef0a04c71d4a08e3cee130b1d09555909c34796dc2a67251757777de263f247896f682c3a4c3a9555fc0bf2b2827947736ec423258f895f6a59e509115aaf154fe44cf21e727d40fb24a63cee4ee071e2e15e798fd6c3fd6d93b92b2b70ea50d1e5fc3509c35cf0bfbe51f1d9646aee0899df647f2ed25af817dac4178e25db3cbc45d236f0a115dafb46a153f99d54f1f3859526730763f541d6f5ec50b1114cfb29c50ad15b14451f315c2ab7d889ecf1067c729d8bd1f69703315fc5a45b6627881653935008de3da39fd3c44e58947686e044c8962a746a78abeb70187ace94f2bcc4ecdf6237685f2698a5c8f8edb01c2ccf)
(br 42
(br 182
(pk 9 26 0x1c2d33729ddf607e1d339466f1fc2bec45767de9a775316b13c925b7e4e5102f854d8ebed7c4eddae5bae8667313b9154e35708540a94b7cb02da8beb1cbd1c8f6f05f2986629b4b85485f54dd834de0a4a51bca3722f8fd31799d8988569a4b0be3249cba229dd6e8f2de896fce2f4ef8e2e88c99a6e182708e8d80ade97cbc4404561b229881f5f6769b9df6233cabb238cf44b4af8b32cde7f312dce447bd937b40df9cb4d0041f8d5e2838cfe1b4cf553addc23664dad98e92c16055d9e54a325a52e77532a9eb64e3cb32fb7c62900e9dd3f794ce22767ae4ae7438c539ae1dd4b4798cf807f5f8727b1cada353a64f32586ccac0b3f0caf0cc2d1619a7e341b76fb77889455f9dc148d5b6be57e3c444654e2bf5b2d738882aec6492ddb80c2a15faa752b34479979252fba6cb23c2397c6a453070d986f09f69428994c1dc3a64fdf6aa736286623960a9d48b1ce4b5d9f9e96de31f0ea7d9acb5d9e5db)
(br 172
(pk 7 22 0x1d986489cecca6366d302f90493cce1b6288da627af93f3735b12a7ef212453c4a6de29c8f89d8e653f0ab35de16ba80c54e4af27913c9c9fd2cf664e6f47cff960f1abb2942d72c9c6e48b3f77a5cbcc963f8871f94b93dbca1d0eb4c8b353ca0aef9bc538ffa84494270a88d9a22933cbb62a9c488a1cd66726af2b1)
(br 212
(pk 8 26 0x9db63d94ab6153936682fcd253dadc1abbd764b64febe795ec97917d07d25aea795d986ad74cf33bdb43dabe538d4130d06a4adcaed3bbc9f3d6e5724b71e3729a2ad0ea9dd8a0fa7d1aab64df198e52d75e4f11285b0760126a0a7d8e07532ab78cab4abb25b1284a690d09eacb332db5a8d983c9ba655c96287ca7799e0f664b415ce1b628889b1c951e8f8d70db6a3592ddf961be6a29eb8dc26528e29f79ae0ea238e4147951acfc537627d58891a89cee2778d59c53125bfb244d549af04e6e7052565e981abd0137904cb5e9de3eecc67c7296142a7b686c1d32a98267f1ef130087b26afa8d4788754c7c3655cf956559d530bcc1e6799391fc8ecf4ebe028bde2add5a67abe96cab2be9a01fb35d889423cf156dc86c392395f53111fc07a60b258a62683f05ef14de5e1)
(br 117
(pk 4 4 0x129ec59964c6ff531)
(br 192
(pk 8 31 0x92cdc82616aa6496c326e0390176a3ed765d132e2db92cd051e55dcd24a7b04e8fcd49a4f284331bb020a821b5d8e9e555b9cce150bb70f796cd2513280493bf83d8b114f9e573a67854468092899bc0c5a342a91f7ca64ce2613b71186569566fcb19d4514f63a9d778f311e6dc464a6965aabbc653ca0bbc6522b388aec8e8b605139bd1f698a63a29e9bbc8e82a42dcb5dce494d04d332949ac36378f10626a2f288a524755b2dd9a2d9d991d775db4c5883479ac3cf0e48a62ecc157bc4324d45f6eb3ebdadaa5a3564e6f13532164a5a473caef5d9e8ceac7b30becfa69ae56e1b113ca038c0cf663cb759a8f3c07e3caa6b6b4dd999c33133483edc8c5a62231eccdc6e44736635c997ad326bcd6c1c9d73d9bd18afa14520a670b11195ae6be9879e62f2795435f)
(pk 8 28 0x14b5efb0013b93786f6a16c70d94d3f3ca525d505c1dae267943653639f73f41bc4175d352795e2a114de6be27ff6ecc1f8a59e503f07747bc63517b2c36c79720a9cf653794b9766795a76d34e678f269d7edaad83bbd928d533d34258fbc9e5aa704ebe1b3e3eea8deb48e138a45fa88ec43ad3f194b0e88c7f7dbca279668ef20e7c76d0754263a9d71fc486b092f8f92bcb1ca71e7aa094c1dc95e58e5e8f1399e15ce9af60ee07e8f134d4a13ca9a0b11c658fbcd5392e46bf59f27d899))))))
(br 172
(br 22
(pk 7 30 0x32f5591e4c85be48ea2aaef3720db3b79cd8aed1ffd6be13819b4fd6feef15ff2b6da324f14012961ddc26c977cdc95ff51ec54ec9c27ca832ff8e190dfa6475d9e84aabb4d3970b52c6e325c2c77f8f8de46091531f3437d54a5923ce98e848c9284ec76909e8ec7288c9d044cbd0ce47f2d2ef261a4332e899648bdb3c89e8e6736484836a14111c27bcf44f13b1)
(br 2
(pk 8 28 0x36c65529962c0be4b56dd53a2587eb2eda79427320bc74b9165fcb480f90d119a6678a6bb99c85a3b957999ef5b2cf2a719332de47b083092ddb693240a32c9c339613bd403bca078ccb9b71ee4531b3b3aa7e12c8449b1064f6cb34a4b6d9e5652f243d8a665c3afe52e4d7f53cccf628dee76906cde959a3d66578def5d2c53263240f7ad5386433af040da85cf6a3389e382de43df53bebc7a2cc86528cf8e03f29fae022b60fcaa7e128479e05a1cc9adde7a1b11338483ea5aedeb6214f5dde7a47370a6897b62509992633f08be558e53f292cf2fe4acd2eeef84fd4271d8273258a345aa212b55539b1cf2c58134f26be0d75a9d2f413d7f3396a2499e34ca963242d0937bff90cf242acd3393fa51e9105e38248d971f)
(pk 8 24 0x7ad4e02825a5e4a233984e33e398e67239e8b321b0f30162d7d54ee4965e219e71a51be04f24b6a196225791febe34f2e716a0225f21a635f3ca28f64f69098f5284c68195f20c06c098f680ed7cd213e54cf29b91fd7ad59aefa4a73b105e39147648188dbc16976010d86ef28d24c734f4fc5e4713ce9e8f488779cc9b0745f53cb1c2cbca64ff35a611f51ec317abb999e194b61921dc77f666e5aeab52d7b33aca4514e077972992de010fd639c9e5df446164a4533b7956d72455ed4b7253f1927964b9721bc58d24f6c260364e2ddb7686ac98e59eb092bec024bc964501fb4fd612fe08eba52be6e2db25d581a2c0c1216d2199f894c900c8cd7cd0b5fc3495df2ebb7c8b42c65db971f)))
(br 70
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 98
(pk 4 13 0x1e35b96a3e6f4965d77b142df6b2db11)
(br 182
(br 12
(pk 9 26 0x644b3bb351e8f91fa25d0e9196ac8625bc7bc7c878f97cf11ef13fac84ebf8ea19595921e51933b4c9857f18655f1679bb03cc3131ca141f09f39d5ec1dc76247d6480e471139e88c73a6467fb0ca900f643ac57d98a0d50e8c4caf3c89b1cfd2e8cb9de37944711ccad16acdd8af99132517010148e225e0499ccb240a9444c0f3816f1b234f688eb4d38f1a63e053bec80e2319c2392ddf01d3e164cb4c7633b9e357f92129d47c3652aa5efb70a89691dceb223cd1ca79a216225eaa5a62e7297943f9d78d0109f69cc3a94475a1daa1d852bec447160527d9f1c0af185a7747c30ecf5d277514049385a96d763a1d4869b740407e3dcd2592761d5c2cd5e724e6cd39354ba25f1b1de532792a86c15a59b7738cbb553ca672be7544bab70ec7cb2d2e70753bbedaf5f5a0b15f7f2ff25d3492da67add8ee70a551d57dce0abb3faca67f69545d5aed25b193ca46339312ebebb40493a3ee488ac83d6a45496167952816feb734e989dc65a6d77883afb78d523a8969353f1e24b57d2818951f592d3fa3f35bc4a3a268fdb)
(pk 9 29 0xca85698258ae6dd29fa5f4ba52a22f101e713629748afb3be53e222fb2298f9885301bb2d11841b1fec5bbc0ea8d7fc9cdde0bc73cac93b48cb4ce63e9f66b928e34d9c4eecfe58e62a3256284d7426fe7e98fe31b99f31f5d9a57c9469897a3e3498bb59ce6742a2fb21d33d53cad0bd9c580fd1698662659e2d1f3f538c3bda9f11e171d1c399d3c48e238bef1fc2c1b5f05a51e3c9bb18bb48f021f7776494bae71a4299dfb63bbd3f1e39cee6994d685eb51d44550de725363964974e69a9680eed25078b677698b057fed4cc77094e0ee8f47fcb9c2a1afe1da94ce9de3cff33dbc3a0684fb4e91f299fa5223da97d26d94af995f647f4f2a47e5c44a2469f250ea89db9509eb8b26771a435038edc1dc74fb1d54b45ca544c75323fda8b61dfb4d4d2d35d2df9251149d6f0e85b9946c9174f828b3533178c3aa42d69ae75b1c390ae8ba966b11050a33b3b9a7f60d297ddab388fa7cc4fe809daa35d89060bd3668894854ca94d14cf2e84754ce699d5e64256913db))
(pk 8 23 0x1a4a591d6a23c1320b521d078f7ae436ef33aecab3d0d99d4444c5041e29cab6e452d7209ebebe91fef3201375dcf81e3a8a20ad576ef2f2281bece6b80565191162e0ceb96e48e22145d727553b92b552db63667f06a29c64af609ebef3a632b1f289ed5f03f3126b80457e7d1cd77899c36ef1b8887c1e99175a5b6be8f528f44e594db4a74373a61b01c3e3d1d8718db7a1e7fa8bef7864b778f9508fc51fa26439279ace9285a2e69bd1654d628723668bbd5786c445dd9c2f6e56adb2ee8f1b39f3c48a06de851a54416ec16b2c38c0bdea612bd04c28a6642cd921b671109c8e199f2915c83bb102dd9e4648fbd45d76fc46522bd42d423714fbc0a530db6cb4f9e9f5d91cf6d397))))))))))))))))
(br 158
(br 120
(br 135
(pk 9 28 0x1ce143fe72d0872e16945cc561946a6fb02a388fa72c914cdc0506d5b783e66b49be2d0d2bff291d3acd68b855955a83edbe103ff605f710c858a6226dfa0ae152cc5df58beb0848c0a3fb6cc4073350da58a29fadee39be20fe91fcce59569709f124b13f911c2e8b9627fbe2230a889e2372dc09f88d3d2b2ceebc2182a9674e72a6fb4bb026e442e159eba8a6a7bc2d39acbedb68bbcaf6858a21314baeaf4e11bc34e139d4d0c56c09fed2348afecc4dc2b1a7a429de0fcb8d2fb07ce8ff7e8a61ff580a21434becabecfd1ed817ac50ff2eb3e42e04ec5e369bfad0aadc25dd6adb748bc6884469710e7ef7ad833604bc2a3a12fb4ecab026e6b5aa98e8d217e91a66a05d88a60b615b756cdb2186ac8d2c4efe79b178e10f694d4c55b5a3118cb908a7ee2318be23490fc81ef72d11fb26cc5f6237b9f1792b1bce6ca855337bb84a6fb3e2f262e98721cfb5e62f7793ed0c9fa986f9fa2ef2f77682e69b4ab69af485bf)
(br 151
(pk 9 30 0x62e91b857f41ecacc1c696e5c1c43519d634c107c15851a4f62194ef21cfd814db4dbc95c964b83ef35b3349726ee625cadd98c35ba35749f19a8c53674791d63750dde5d2519ac15043743dd188dca339b752eb283e312b8726a5f4633f52d04a3595a7114bcee03f1104ec68221d956e9dc740ffea352fa373bafb7483e317c4b2630e9ad58c7ded32dc86f7795b51a83e9a88a5c5195bbda6d3f08c42a70a1b342707d65def7698690837d1de7e9b5bb49b6b5d2b8cf8b85752ee1cdf1dd1a7c92e3e9d0f89bb1374c61c2e03c299a317db37a41769049086e07dd4a310902236058af7590d34acab4fc6e30dc3e6e9d698e59701c0b3570a1d4c92c17042170a92917cd5ba5f65451d2dc2139179a82a99b6e95936c5cadce7a71a4cabf4539aa96ad82b85568609ed46939acad434dee9657dce94fd8c21a9b85355b42769d33f22aeda0390c420f9acc6f3f669c071096df205537db8486c43705df15e1cc0bcbe0b62b37318e7cec9d957b80695d213bca024dbbc564374b842779ad88df6ef854e72f20d35250ad89376e4306f7c9b2312fbb2afb12b19362702fd26720bf969c7)
(pk 9 35 0xdfe525813b1684860fa7e79536966bf3cbbbdc7b01b6c05c86a6622b4d4834387d6b0e48e15c372e9e2154be6fb2a323a9c4e29e9f903e43ef10cf605c8662870af3f10f6d78f227654ba598ebbd2e031ed0edb37e0405d7ac98db9b60ba5da117b1218574db774386966c08eb98790ba773c84ef75ba98172b63da7665f5b00b87db6431143bbeada77315e97c845e7685de89374873b774dd431f10b9baf4ca994fc420d42b139df65df63cb77d6a6c49b2383ca6188df9371bb37b60ae6c216e9dc50290e0bbb9a6546243dd3d07cc6cdf702e386df7414c6b283e2b34e9cf3643a31be2340a0fef1df97cf2c49a95aca15fbb6c1f124cc6910919cd0c95d2fe55654c697f56c21e87e4beea73fea9de36725dc37d32c8d2cf59106d33628c7f7adfa62ce58131cd453349edfe9b535955b1ca6434bb886810e443db4eea5aacc62b69839e131136a7d9c011fa6cc9b191387f4305cc53697d56473d0d45c1aadc561593886cdfb1acef8e829914c85f6efdd6286234060ba7e0a7ebf13750d65362b06e298df114c42f5b35bab3ee1f15232693d738c32c52bb4cc50ba6cef9eb2a7c45d7ea187f4356d8197fcaf5a4a82c7)))
(br 114
(br 180
(br 77
(pk 8 30 0x2ef259372f19142353520d6ee71221819ccefa120d32d38bfec2f827fcd6809ccddc0cf7158dd01358c9766a095098c58e229adfdd847f8b4d0642eeb14b311dbbeedb2ee78acb880d2f84e210d4fbc638cd883b72ddfa2fef9356ee281a85c0bc931934f731885e3320d4fd5a3d68bc433985f1dbb74e9a9a72167226a84b416fe3f8172fefa5fb7169b86e241d43fb0fe15f68e23d90774e8091ddf3befde281a17e7179fe6cb2b73344b2941b859f501358e979d622591b17c39d28f0a5205b120997ddf1c56817e739cf52fbbe01cf7744d5e59522f4beb447753c978dc9b599e837ba6ecae79f33dde6b22c3b73aee26818e2e1195a7388c2a5a331e6eb08e45a2d5ec60b2d2baac7)
(br 112
(pk 6 21 0x7ee42af975ce6f84ec705d6e3a35e678b6c176defd285f05836dc1a24c9cf36e91d859aad7516dbb80e474ae1d1abf79ba43bf65bd520cfbc54d9293)
(br 105
(pk 8 35 0x26ed404063b3982e160382a2f6e9a9785927376abedce809c917cb77bb9d544e0302ee67e9fcc6df591ffa41694ff3a7cb7d2be57f272cadfcbdd74b74f84c242dbe9d42bef2bbd20d5fee4bbe26b99d27680855bbaddee64824b7aae10aa02b2533f46f8b06857a40637d28358de23740bd10b0912a07c958e4f7d3e32415fe530bedd3f9745ded0184e47514e5dc1aa027e8ede456b4139e5fc079c8e613c79cedd0e7eedf06f49096ea2124082e57fa4b7c66ecd8dfc7)
(pk 9 22 0x16bbfe4717f1c4582e59fd25174a3a8e959f2b77e87425420bce43bce7973942377ba0959a774cf961aaada72967a6fcbf4a2ffa487f6345853a182e4083506e8678c0c772f88ba6a7eeaa69f20d9c93453946b335146baa00a6a7a8d416d67db82d2fafdf6b0d42395fae7bcf1f62fdc26e905dbe059b89afb2cd1ebf20c763de70dc8ce379e9c65d7bf98bcf4d23aa7c761a0b64bef5352ff9cfe34022da7e10dd044beb4f5f6efa0bceae25982e05c2d67a40a7eb9efc9af0bc47b8e426310cbf4fa6c2bcedb13684aaf44ea0d43a0a8e0b81706a2c9a3883e3c3a47633cfb88e5623cd8e1bf439cb567f5a2d7f92964af0ea1d3ef774928749a09cf54aaa44d7a552d0a14695d23f930b8f2fe735e050f01569ff42813dc76e96850e55519e35a5ebffbdd))))
(br 141
(pk 6 21 0x375ee6f86dde03884e8330efcf604f7ec1e6ecd432065b9e92b08617b8ab8c99bc6e225ee70b)
(br 135
(pk 9 27 0x293be1d872907bbc760ec3bbc76d08d672e52cf789dfee4bed602fde7b9dfb2cc16b45e11f7c4416f14874702e07aea5377d0cbdc33e1342e29897b9e91f9c5e43969b8f60f4dbf83a9aa10f50c2c9f3ac567335047165f93f73c4161e07cb82e1f7ecfbd0811937f9ee38fd8d17f48b1e72e9993f756856d699eb86f3c4cf84df5fa5edc99bf4dc2e89abca35fa7fed0c85e492d657f1bfed0dda213d4be378e8ec93f492fa986f17e6166860b959fa0b269666faf77796a2e92cf623931ff022f284bafb5b48c60468ddd243a3df8344e4ce6c3a28d4b35b6d1ebda14b89bde7a4fdfb890105f9cab3cfbe8bbdcdf2ff9d3e714cc436e01c92df65f54c171b823c09eaf2df23c9d1168436c9d56fb4fadc2c6e8b9c43ab48e2381c7fb294806c0f79357fa6dd2160b47558348ede7785cff0f3fc8cb5b655b6d74ff2d5fecabffa14e121c1ebc074d5ce22d0a7c1b6a8bbec14b5b28743aff05f216a47fe9084fee91270cb9663c7fda933c82e562dd78bc5a399)
(br 165
(pk 9 22 0x2f16e14ffb9e2734be637683bb9c760d948370bc3a5c1e43684153eb45ff609f0a7c1725053a6ee5eecf74c22af85bae925591bf9c829f32614bb422694fd82d53dcc2dd3857ac825b6ce13746a47f352682cccef6dad2cc366b099d21d4a6676c1766aa05dbb1a8361fc246a6e4ce5c3c56a0e991fe86ea0852f8d7bab504b31dbbcdd0adb1755a4c0a55a69d0efd82cb4de9a86cf7ba9cdf8b74dc5a377b9ac14c8fedd7382b084d1ab35d217c064a3739c21fbb2109d864977320a611842de467dea82c743d4c0f6844d4854ca1308910c210850ce1dd5ae925209644f1427ba62a51920a09eeb7c4abdef54b2b6891ee66f4a5d28996868498cc8958432f73dce2b4031b0cb08983c24a5a383417d7608fe710aeddc71f72d2e85042b4e50be820b2f98cf713257982e63dd173f)
(br 177
(pk 8 28 0x94e949310cf3ba0a0f656a7dcc671054bb02034782e9b6f23d6f9a2926ef1816f38ffad0332d5ef194263291089d913631ba51e4f75056a1b7da020325779d8a1221d6ef381614bdbe16933ad05f6ef2fdb1fe32dd6da5c86b495045be5f889817ec0b1eddcb31176b9cdc5a05f239d0cb53f3fb1edbff0ef43ffb6b02793b296656a4f9d28448258418f7569022d2b5b47fad01ae35974d595699af26674ab038a6999087ba985158902a06f71196528980e73fb0e3fee4b6f8437558e80c2565b73e15b8488f77361bf)
(br 115
(pk 7 25 0x13f19af7ef9cde53fee8723aac176691d5ff85653637aac8e22e2298e4149c7ddfe6a207023f86a6dfe51bf1779d63e872476053545c46572ae5f137ec218f3346b32f2ef4dee842470bbbafb5286559ba21d963cfe6f6982eb68502e23992b1346f22c6177fc21bfdb)
(pk 9 31 0x133208b4f8dd34fb1caff172173df1d478db33bf4e97c99fd9def75dbf4f965bc565b363abbc461991c568b8390727f19cc962e6fc7d63a887650867ce22b37d9a59f64d1f4565936a77f6c7ebbeef0546613a7ce22b2e9bc8f476fa14b702e147f823f86d9e2b239908b86fd99cf8d6e9aa7c5610bf94d902b7845c2d9559ac657f91ecf190cbcf4e022cb656a0ccdff6d34cd562b190382c435f82e7f37db68f0a97c16c0b8bf115949666a320bef1fd740c32bf7304732713c5d2f31623a969bbc95848741631258522378dee50de66c9623d4c9a5dfb5bbdd332cfb6853a4840b917e29f087f6e22bb205cdf9c880217f6f264673ef6a0b697cff00fed8ca432c3547911c2ba4ab87166b778896d2b1194c1705ff8551e10aac7fb29bce27fc388a7cfca5b62ff623c2a39179a93f2bb202909fa22ef159066fdb135165fd591cab8705cd6e50582fdd84b26449ee5f9842d3553184ad6dba864ba0a744a0532636daebba0b0d55e1)))))))
(br 102
(br 141
(pk 7 21 0xb68ea7d4de49394877efee773a9f1ba090c1738a6da123949fda4f421e13dd783f6773bba0f4e933085c386f937db42b6bb41f1f682753fee69111b9914da14dbd6371b0644f5b)
(br 180
(br 170
(pk 8 26 0x3ac7477d4d29996b22e365daa0e796c7a4c6516d1caa892be4d0b878c7ada53371ea0bfd6d5a9d66951509489a8f133fee9ba7a3ac4842bc58eb049ba38651d0e978928429a1cf5461723a08d046af61c754a5ba471f4a6c9d6626bdca11362e47bf01d3f104d69a3b35b5e53466307164e8474b6bbe8fa3076862da5f05c940051abf721bbc4a10c9e9d6aa3bebd513ac9407348e87d6f4d1e89c210723449493f47287cea0fb5476508eee9bbae4d0949e8720e5ac245d1a13ff0de0944e8646e8e592a994b1e3596d4d586ab7eee4508ddba1e2eed0afd058ce1f8c899ee2cf172460e5f80146a78c2e5facc1e532561)
(br 186
(pk 9 22 0x76602e6e791df6659bf82d648e84f7d2e8dc4533321be0432849f4163242d3afdfc16c60e161388451db41707cfcf3ee1756fd3cd451949ea69a71db081477d67baca50e2d26121abe2197cb24a97cce51e1717c6a59372cc074d40d161264aaf4126917c12763ad2f92fceeb8c6e03a3e897e13b097e5f3e25d094c5dbda1195441e3f892c95460fdf51bf111bd487ebfa196d5e2f5191ed08c8bd4664886325e83ff6613e42d874bc4505362f431bb4252329eac91784c5c35391758627798fd431351ea31cde85cf2f59496dbf45c7d3429a2c0bbc9e742610b5facf97dca0a35d051dd50b0dbdd3b8dd7fba0b2f0d9df97778c51a0e04a40f7a2ee861382c84a273599e42e3b92cc34ba3d3735c8510a7fa727769c36520a998496d5871f94605d0825ef7d314395f8fbba048ee728fcee52fb4ef1885ee4a0b97ac34feea2f095fa8b762e58623bdffad4b4ccea71538680a6bc027aab4ee125f6da78c1d4e79fa12ee03a89c8b8fa14db51716afb146fbf3b3f59777725f9097e78eaee93bcfcc1c36616c395)
(br 176
(pk 5 13 0x4e17d718f2eee12cddaf71a57f17e1f82e4a439f87774fd78c699b)
(br 106
(pk 8 24 0x1beda3a26822f0b32bf0c936a8f57e6e057287fb2d22f307134de331e4be24370023ffac1e99974fdb6bddda7a26afe0f266f410e97d514624039b87a37a1342672bceb07a08b0a2beda557a270afd8614246f7e2fdbe171df5785f6db174cc172c38f7098394b05c3b35684f400f661a5330beccd651b424d05c13afc2d3301d750789295087a39586efb96c8ece575078262e5299a6af581f6d284be9618e8c1c8e1252999ebf450a8c2c5fd9197b8485827aa09cbfb685e727aec304858e81666e17a3d8ee435ed0c6a34265718644e1b4382c0e133a0f1fad2059dd7ef7dd)
(pk 8 19 0x5ae9061a0f02e5e1b96d515e3d822f586263a0b854d05a523aa87a1759817741fe68f155ee824084b4efd0a30cc2dd1d3538de1770ac3bfecd3bdb561946508dc5fbf428bd497e4d05ba0012186c151e1e516545e274385c2621dfa3d367445efc640b87a1ca36e91c36527a1d821949ef72136da19c3abb52f8e8c30c26185c7d07892daf59a413df97d7f5a72ee9b04e331e5943aa2fc8f5e508e936176ef98869b4d13be9c84644d137deda377cf2ae126d1e9ee434c68216bf10d8647e4e05d36433cefd6198c9a2ff39b69e6751ee10d6eb3f16618d3bbf4a217193b38f0d3d0b259f90e35)))))
(br 151
(pk 9 29 0x3bd560f5a82e1b2da6906aafbbf84a3c175a83deb5e5b53428e853374179d32cc5954c1f3941ed3108e9343682877ac0e2f22508bc655ee8f5aaf5582898b9a72f8245f3de7cc6165a59578d1ea6072334c99fa98c7a70782ef21342a7f8121817796f1d6ab12bcfec38167c0a2f8bc9ad609ef3fac250fd8a629acafbab74530273929a1aa6f22263b2408753f79f702885e444c28ee83f61cc44b214254d7501ca15953f7ac75ba79ac98c17690f23e7e7770ab6383d2d6a34ff8a3213ff84ca9863fc78422f7f8e62519e9f135c60ab26e173fd660becb48fa13b2a4f3de31a4ebdd0e7d908feb224ca85db1ccfb690915385eb4714cef8ec93f76ce6e510fec21e6a6d56138867e29dd40f77e3cfb8703d42654fdd38a6d306a13cbe1b8860f5efb76bf9b643e10e6f709cb370bb26961d27ebc9a69f996673097794234fdb4e1b1fa4442049cd4e1c142e23d4d36217690d93bdcfd9f6f27da687add1)
(br 186
(br 135
(pk 8 18 0x3f50c7eb7887e68f3cbf9dfdb0c81c0d481794d8d5913383f91953f05684173a0386626a43a0af421e544d337bbecfd45fbc4309da69b389be7c3a0389e28435949ceb5c617205dde258a7135898b0650de616f59fd1702f81131db98764785c7ea191e7e9fe7cf32f80bf78ebc4ef59523c74c7fb68ff364f84c5c759df151d21b34e26dd97b9ac64db0d8b82aa4b3ffd78e2b273359492f9a1fbef628b69)
(pk 9 31 0x4d5919059749461866174c8a9f6469ad502a17be2efb89535692c927db45deeef34acf23cd4e156d9fddf2c995e9a80ee6059dd6a1659599e44b6ed534a3c618547d77da11977bed496415b65188854efad215cf5355aaa891ac2407055981708c2d7a2e8f7b948bfecabbaef9a5de9de0824fe9ab42b20e504c5f6fbda4175ab75566b3d19412947966f18887816790a828f2188c95e8330399b8a731f4d3da1a7dde31f5ba0388948483eab5a82e298f76b42598d9040cbd5ef702ff6ef986a84b74156a26ed9dbe30a83d661c174ca770959e9f77815f6de613ee96bdee72ad403a97688f4cf290b0542ebc89625ef18697da5b6eb048e51d664453b855817d82a960b2178d9a8f5e13a6c945e1282759294d900fda77e29cc695419399a5bafb292eeb3c42bc5b03fe096d9e94b7439359668205dcd8a872ebb45f08c66af26adad0a3dba64d2f76285f5a94bfc35b69dddf079d02eaadb02d93b02954212eb95f50ee2a2e430788c8d5840b6198b389810af4d277d810524e0bcee478d906c93))
(pk 8 23 0xb4d0e855c6734d5a60bab4ee11ed372bd1209b57ac1226bd1d07d121852adeb02b2f583e525abd197f438732efb94c652598f3ec86a8ba2efad9a75b589af597506552a85199e51c1663ef0781687fe193a2a991d7fb99f73b86482d0cfd7abbc198788a3c48e0ea4336d88e3afe59eb24e6212cfd3b14f4de0283c8ff68626e98d36faba2bc1602fb8ca6cf1219f7441f1d0a3f69ab0c35de9dde4883d335ef53d42c9b567e8f344ce45aaa5f31fac2f8ec3bd0b490e4388741ab3f5946a79221a477a1b0275b486f4e9d9f79574211f5967b48f43c0bf70e8275fe4f487447a10d169c0067c09c17796849b4555ba1f0bde7dc36870bcc6f5b6ca5ba5988fbb1494170ca7d75699f8f2f41f8c305aa87c86510f37e1)))))
(br 72
(br 141
(pk 6 27 0x3a777dbedfef2b680d7e5d37bdd89aceb768ad3e74bf4718ee8d6fb3259e3da9778c57e1e310cbecea6b0e31371e6775e5f8d9ee5ddf6f2ab1ecc2437a7b8b)
(br 180
(br 176
(pk 5 19 0xc85f05439ba2d172ebeccbb413b922370dffbbfc4d7d694f7712fa4097721bc8fd9b)
(br 166
(pk 5 11 0x13a777991ad867a7e9345d48787ef1adcddf2798f)
(br 170
(pk 7 21 0x3d2f5b50c1eb3c0741798ac1b371838def7204bd46b0c5e31c1322f8d47a5eff0b46a33ba0a7325dc6ef3fe92ec22690837436e8c81d456475672b3cdebf30ac3d384230bd51793dcacc9)
(br 226
(pk 5 16 0x27e378228d3460eb0d3b92975bf0caf3cc488ff28d5e9757125d8497633cc4edd)
(br 250
(pk 6 18 0x12a2ddd67832862c0b21f7793df3918392f619bbdf9bc796f8d4f713df859a4de0b65f90b77654bde46f791928d3b9483f9c868f4d84c4ed3902f3b7)
(pk 9 27 0x185eb0e56d0da6a4d159497fbb6197afc986b87e5d3fbc6033984edd10e723232482a33c89f71367e79bc89bdd0c1bfdefdbaf35d5ce3212ff4d86cfcb4e7ba1a7e52327b40f1922b5bb4e7bf910b2a32dd292f07aeda152e8b917636e8c9f769c86c515f662c1b3cd7afd9c84f442616bb8051d29970ab87ef184e5e6a72fc98e7197935389b00948acbba192f45bb843691b3cd7e422fd2ff940717a68ca77f585f93f71ef7e1e5e525f95b4ef309b0c4ee0f2f2eef1b87e13b77bf630dc27efba091ef7e1b2692946dd090a522192af0cd117afc56d3b75452f84f9162f796eafdfd07983bf401a6b96cc6e15d4761c966824747710429d398dbb6af134063a9b2f36484f440bbaf43fa7aec30a6b1d7fa6d95094ee3490d1fe6fcecd467bcfda71fa4083c6494632ecc84feb4f44a4b6bcb85eb55b4e87511fb3f3cc78eaf17bd1e45e6a7095adb4c62b28ca4f53f6eb4e436ee5dd445c6a738c82dbbbd7992bc66eef3ba6289cf2979b042f6da79bc92a5e3cafae3125b4877e35848e8d821fb85b77dd35a5d3f098d479bf4ac7ad7521fbbc6ce5fe5dc4221c7a6d7d5))))))
(pk 7 29 0x155456d34a7cdeab7397a35204db3676d29255b80c1efe90ce65d791ec4dda0d9d6ea0a7cd23d05af34912dc977dba4245c89444e3d9707f17d4499846e1a4a8b9bddbce21d05ebd62b1177bca5d3f57dc7f2198d0e0baea1ba6a0bcb84edd30df86577)))
(br 96
(br 141
(pk 4 8 0x62fb37f3becd2746e3b192f)
(br 180
(br 165
(pk 7 24 0xb2cc9be6418bdf62ff3167cc2e9f14de62c843ec59082adae7973cc76aab25a738024befbc9c5d5351e5afd250b424ddae5f65e95fc89772979fbee2d556b91d3997f0a94d56d7ba5c068b63b7240baa9a1b2f0428fca85079ccaa75455607918772151c97e16f319757094de536138f2d5598c3628d7a1f740b8485aa9799)
(br 209
(pk 8 25 0x1f6319ad75708aea8ec0701955a4ab3e73a39e458154c261e1b3caf1554c4de444abf6e14383ec94d4b69c9a50966ddd6df2fb79aa9cfb4737815770b3ce84237d908a6646ee1a23943763c354d936fd3d76d56d7a1c872ff22b1c5e4e91ed09775d56e6b322051dc2635a7998c8138fb89f9ace83d542e5c799e6bc0dee5dd36f3a9686f2f83d3e4feea7d93535284446e6f8f25ff23246542934815a9a51eaa5a229a83da155a7fb3289d3c85c9734958c89)
(pk 9 23 0x26c9b28b9cdc071d0eb2a9a4daf0dc4a35349e71e4da3d02de4fee8353749f136fc1715897756d01cbde5bfec135ee977720f2fcad1705c9b4bfad046c9f26a76e83546a15a11e736d094b74d4ef75b9a197cbce7b69a1409a1a2687edbc690d51a8657c88c94d4efb131d96978358f1ad2e125928d4bbaea528b978df36dd417153271a5f20ce69b7acbbabeb714e5d1d9a9dbd5b06a268d595709084be5dfccf32eaf92f93a009e5022637a8cd89ba110b74d4e5a0d51d404b7a3cd4ed0adc1a8852e537ad36646e9777384f9bfa5a142dd11f3aa738edb4f5c6a4d959e7ee196302c7dcdff997feb3197e572e6ee843ae5d546e220f23ad465452fb4e52ddddcadb9dba79d505ce769414be15e84bc65fdf234b9c24760ba0b74de733f975db119289968c88c79e51f3efd)))
(br 176
(pk 7 24 0x7f4d3f26acd3d0795caa9df8aea0f8b5d3f5ba01f73dd77478f73721c9349af66373dd36e82df7307cd70fc17001e105a8e9cbe94bf229fbc7eaadb4128d2e46e69dd417001054db4e0fa3da12fb0e69d2ffd81a90856f20f86c42bf43b6d93d6dfd0446b9b9f9f72520a5dceb5c6ef57c42d366b42fd)
(br 171
(pk 9 30 0x2ca3dadc9afec781fb742d54ea3102fd0953040a9935175b9fcce9b34e1ab1df6cbd6a216d3f364e2ca813f5f883e59335ea8f0817cc03959c7dc496b6f99efd8f7cd1ff71afca439551d11533d72e99a664b692b9e57fefa6037f2af4e636e872e6b4ef585048c87ccde1f9a6cd0023ce987bcdc9c7bf0acb2a9f9c52b83dde8cf791588b4ef58298e35097cfec07efd6f1554c1364d35a3f67e7b9eeb73433445fb78d559e4dff61a651d12d4fc159a2bcab74c6ab177ec65939c7fc5379bdc5b48fd0552d7538946b26f7f49af222e07e7367ac3df74dad8f58579bec241f3841f5bc6a2d5dcf3ba9648825bc16e17a0f19f9ebcedad326bfdfa9b1f6205fab27aa665455b2112f86410bd3f56e55e425bd3a2698923d024fd7734fcc3d9fa89fc81790b092d4be32657d6712fa0b8e750f3c28f467744b9a6559ad36f05b9569cae5fd70974c75a239488e1ca83f0b51bbd9a6993449e903ae406a34db6824a1ae5496d465dc326f7a3df3090e505f2a6f25b0a1f7759b1fa98ac379cacd45dba8f53ab4db27475)
(pk 9 29 0x12e3afb595b42c640d5fd79c38fac9de497ad832a5bba5c456d2398dde31c1f72dacd0a559562ee595fa5ffbb42154ce12232fb2918c15e8bf51884640e00ab51e0f8fa737da8d3659203a25bbcf466da6e9eb4da10f3dae406ed19050fddb5a3d2ee329a83eed298878556743c348782b4d4b68556fb12ed0878d2b57507c45a65d51a1d361a3d9abc9340f9905c4879b9c2c1edb7f54b3fa8d2e15c28ba6da77e32d097ff6335a7bcf274f2a54cf41718544b2c94be22fc5c2d3291d7783ea76d3beb621a214d507d2e0b86c7f6568b422103c0f1625c2c0f12cdf302fbd104d90ecd495ba3be7f3988e8bdc147f9b256ea6b7e685e63719fb11fe67e849fccfdca89c6e5d369cfedd73a6da4165f854db4ca4eb197ac740e698b5126937f2798a4deaa9b787984c43c297aafb590d99b0e66b797d5b545e8477ef59a71423f74a22ae889f39010b68b885bbe61ebc4c87e7e6acbe700410db56566935fa799a7154de47980fc0ff34049554378f6f06a265a731fad0908df9a084de03b4efce7253beb1475ca5707cbbaeaef2969b843cf03f8021a7e7447d1181fa166b49a134f921c7ddd531a4df8a2999cab27475)))))
(br 90
(br 186
(br 112
(pk 7 18 0x1ba3d1613bf2fc8d5e91a8d0d8dca3c71eaa82bedba69ce47abf556f2353d1219638a8c5f888dde12db5e9f05e982dea41a7da65eef0ab9ae3bf7da1d35779ea5c3677afc2a7cde730ab4c24bc3c69cd)
(br 42
(pk 9 37 0xb50b0ca977aa9de40cc05fd6f5f4b9366aa759e5d1ec1f62855da695947fcd799df3cbfbbd9a34f1b6beca3ce733cc8c108d030b775eabff180f7983ee1738bccaea3afe94210d257902df5d7eda233d78cd984b112cf8a4aafe592199eb690a8dfe67923019ce7f311acd0cdd4e6f1e723f8582f8577154a774d21ac53163bd57e031380ff21e991629370a80ce623738724af5e98bf17b60f4ee38dd8d4b8efde5ea1eaa70ef09e3f3200bc6bb8dd5f909777a92bcb34a9c198d5650d9681e14c93c696c21162d1d26aea6b5ac39e3aa6278e8874235af2bf417dbbcc737386a8f689ec0f59e6ebd4177bedeb384845943de7ae4cd6ecee4d386ea1b9b3c368709d750bc792cdd5b6be3cc16da084ec6a1b01de40fbf385461fdceb288a0b8512d17297dc772353d5a35c879e94c380f89d2d8f4f30f417d81e14e1baacb259eb625fd120d516d8b75fb0c1db68c1c2c6e34d128c78fd84614737a6231baaae729f267aa1d8e4a2e326fb6ea6a5a7325bf2f097971)
(br 192
(pk 6 19 0x8d4f5bca6a322f52aa2676ebfa35f2ee13b3434424a3db9dfc2d8d77504e0fde5acfa1d55677bd)
(br 92
(pk 6 20 0x707122dbc74bce605033cad2caee156d8de467d93655173ecb42412f41417656e3a0d5e23724845f93f18db0a17ba2f4a9f)
(pk 9 33 0xaaa4f37e2299ea2ef1d5bb7b14e62035f04036e64ba5fb4a4b410a96462b5e23123698de06cd3be5fa0a7c84982d05c93921569198b96fe31ca7fed11727b6080bfb78668bd7c6049f8c6f592036d85407df9085b0c8bdfc7528c4b46e9f29672592876d9a525bbcdef21677af0dd542d3ea5935de43ba03c0737a5d3e5274bf1c2c3624dde0f2d06ab25bf94f92b4d33d479c766f10482a55b237a4e12f113cf7f26f902dbe7180ce614b9d817d85434f9e63e5a47636c3fd45926f349274a1b9ec78aeeef981f184f345fd90d77bd50e4eef41b447452bf14d11d1eda434c962a51d3399df5fa50d22d013d0cc832e8e8576c78aee55cd1a5815969aa929cddf26093853c4c5a64fc6896026fcde3a5177affcdb40f8b85494bb8225e543f340be31bde8d3a64608c481ee0eb3efcded3213c83d5447c92c88c2cc5171ecd2149e6adb47b766735f9fc7f0b9cbc64a1a4752b39db2ee0d210976cf55544bae4bd6150d7977dd35e34b9cca919cd64a5ea7a160bce497b4809f6d20339854365e3f8d0b2fd2a1cf4f2e77797949e885bc6f8e13ddf3)))))
(br 180
(pk 9 27 0x3f4e82b5cb84e229c5b932fd8dae5eb268b1597ec25b57902e4954bc00474812cc56643a2b52c2c538ce382632c7971a7f49bba0eafd8de629dae48170b2a715b8b5af8a7709c9b737b776540ae2f19b31597a96dd34a51eb2111b9cfd03c582bb4bb87278485ea764e6961204967c6ecb95b8b7611d6e978aefe350a36c976bcc3af5173ad048e1b2ccf5bac62130aad4b184eb28c0054b29c35c214ee237fe8644834b36ee5ab21476ee24a37dfbb4f56d0a3f4ef9842a3f52cf4bd6d45cc6f3b0deb04dba7125ed190b593d06e25db7d6ddc28dced3d5f9eb0b54130b4d446b25a6938a7ee1f850da0a5c619eb1d460b129a2b2aafc363774fec30a388beed4771b82fdd47af77e12fdfb3fd98c230a7c5f3c41e598c37e137109e38e2943234b44d5dcb3e6ed15fd856f588099ca3511dfdbc7fc09a6be37b93ce136be642aea73878f9e722f84ba3a35afaea7b33c4dfb0d9f6b841342fb79463f8597712b657f92c776902fb03da434dd5e232e18bb7415456b23adf6d1345ca12d3489b7509ecdba32e16b946b954ff9)
(pk 8 28 0x2de42b2d9d589feea977879e4d316bccaa88184fcfc9acd6b977855026e42f86b4c46ca9c5bca21934e7dde1511bfab21af2aaa5953d4ac3e5ff662932f59ebf27ad46230aaf158eca2d259868568e032500f7eef289341a5847790da36a2519bba0b64a1fb66548807ee990d1b864883ef5a0bbd8c5aa2f5bd65c5ec26e8bba8b6d2ed379255866337974349a757eabce318bfd4db9f4103f74943b545e16a2a40f1d0efac6a69f914cbbd)))
(br 186
(br 160
(pk 9 36 0x1ced2fe5ddf9eb518ed9cce278b2a033d6f326d9bf03496cddfb12e8ed9503ecbb927c4e051d039e6164659ef838b147dfbfd9518bf6dcb304690effa7e1ca6a03a0935a14bdd4e76127c6e2234b68ab4c15fb0c2db11b49c469b27eb421a078b69bec48f58b1def05beb46a23095c61ad34b84f7ecabbe16fb41779842e03cfdbf778284e9ab4271654c23e9751eef85bcc77ba05c247eadcd034e22cc213989ff6d0a967be5fe6846b3365d63c74ff1c45a6c175a3fda59bba4be77dc6dcf33cffdfabc31614b84e3a644f8796855f9edb3f43b753721d3596b2aefa3f11fac9f0386e44b8e2e3182d30db0fbf0b8e2bb8586e61fb02f793069642779cd854ef61412ff759a05c9e28d6b0d2eb6bec0f7ddf97e0739e2e4dbac1732a6e079102ecaaf303baef190bc70588c4c0be6799d1904ec20bbd)
(br 58
(pk 8 23 0x1885da6590698e546413a60915ce2198f66af4f99559ef154c9d16d684c395188955798e216d2f851a77413360d26eff9caa7659035dedf4e630bf8b478ec46716db347b4dbd071ff1f47406b7caa7cf464814bec5018b3482d7b4c1702e65f9ec0a5f32b8ad0a3d2e9f1a38e68e2b24634cd9951a4ca6c7b62ee835fd68611b82a3c0652ef090dc3c177986b7554750ffe4bbcc7131654682d90297cc20f161b991efec9bc7)
(pk 9 38 0x1885cdfeb5d4dcb4ecab74fe829f6994bbdfa2d87018e8ec1d0f590a9fd3ef562f385aaa8b6418882d8e8ec2beb232ee31685a72f8c4496ee709c2a230185f3f84a04b8f84d084ef4267cf71046b41f1b6fb9e79b1357eb73ac2536c2555f8d20b9742ba3da6ef29439fec9e8bf9b13f5f3184b4fe37094dbfcf12deb4f829a47b79e34388357e0f05b3e6b72d3f8992fe54583118a696c5dc278bc7648101984e2d382d964684e5b45907ddf5a73b9372127a23b697705d1abf492c6e55ba09dfcff8f5e0fd098d62f39bd3e5eff3b8ecd3341a59b5ff34784e09c8cf39c614f2baad91d8ee79cba38b9ce66e4986cd6837139753f629351f9517ee226e72d97c12e7409e7331ce3b20415549bfc2a1697cab9ac3f67e78f16222db4948586ac9fd7984f5f6e163b34bb99)))
(pk 8 26 0x464ee0aaf69f30de27e6b2b3d3dc9d92b0efcbfc70b04d67cdda346412c23be70fc2e16dd639857fe605cfa5f4ddf58ca697fc24dbcf5c80f190bc6a3d32453adc3cddcdf8133a0f5a8c9018681c3651a7e53eb190cb9c2f1c5dcd3cfd8461139fd5ff0cb98eb2ed186157f868ca6c81479fb3e2ff1c6e0f4e35b72a3493e324261e5edd5ee56d0acfc73c52575dd658ff647934b5361ab5380ed2adb7776607570cf9774b881bf5b9f71a9e2ed1beea4ef8e7d8b0c29f6b911fb366f371))))))))
(br 166
(br 120
(br 135
(br 98
(pk 7 22 0x5d4cc53f234c75ef8e6deba8d3d20f1d90cfd3f8efe906577f4a0e99fb7e82f5b5d9ca4b77d429705cf93cc6886bf211e9db34e9f19d2d3646f819e3164d9db3847c666cabc697cdf25b14ef58ddce7e9fc86030a9a6dcd337974bb9b7757086bc6b74bee781bdb3bd0e7c415bd752eac5ae4f2f1fedc227eacc53f58d274761ba5ddaa43b29bb3846f377a3f4bbadfcad)
(br 175
(pk 7 18 0x37a7e217d9c26e48af88fe6f1f1cd7dbd614edd3e5c6f3e256278886c1eede77ad9397d37d3bafddf2e2111669bda42db71cfeb7f73c4bdb9bd9ad3109cf150f5bd7fb629b342a7f6db5cb457953fcb482767c4f5bcfb45af5b36dc3b73c73d74edc09188669768e93de4feef84781e9)
(pk 9 29 0x19dbfebb7dbcddebf02d8cc97de8ec8cf1134a73cc0cbad7433d62a4bb8444b4d3f5ed8aff99e6fd4ae73672ca887ebb2399be9fac9152fbd6c757dbcd951a219ec2339abe802db2d4beefadd953c4fd0ae29094c1a70cffc36bdce59bed0c2312a12df789ad65992ff7d0cdfff15893ff6c26b5cfc7f893d3d8a7da520d5a4679fe8770a6aec1ac5da0f7da021194d79cefc778dc51d8375e21892939d9046bfd61db6cb564a47b672371379f5c2ade1df21d10b15fc2f2be29ff327b20b6cd0e4bb03effbe7df69dee6862ff19f67c5427f942fb97c7c59b3f2efd6de379753f295dafcf5afc5791d27f49b6531fa463a2b0d70a7ebf0adeb5d848841f9710fa421c57973c14bd6e1bb5b979271c4b778df9dc2a24bf3b2e957cbbfe7f3a4cdb250b4e3ae173bd67f24ecabbfb60f8bce615067bd61b91413efbc53fe74ddb84531fa5c536e7f9dd31bd68ecd4ca11d5db851f9cc459769d6ee79d23ff354c1ed72f1d39abe7f2d3a5cf9f8799e2c9c8a0d7a441dbb852e5a73f4d9ca7e508d05f67fddf654fe4208bf4fefb623841e450daf69dd6e377f5dacf969)))
(br 139
(br 153
(pk 8 30 0x1a702348d242111879a3bf7e0b67fc187e76e378ae5fe297f2b8ec6fb2e7f34deb1eb6f5997315d7c92e725bdcf335e31ed6e5e036288486975d3a4dec5cb0de6eba62ab7fd90b924eb3d0e0af1bcc955f81702b737dba3d8ec83404ff5b8ed8be5f1016c9bcff2b317acb3754380cd22a3f90d967c66cbf0bd0ec80cba1b986558b9135a5c270dd5eb230390bb96bd988adf1b27f1ca14cb788dc7665e690217231a548337c4afadbbae0ef2d3f7ade4c5974d842952ff746c92185257054e3335bef8ad)
(pk 9 31 0x398e7fe5a9b7c47d4678c3dd0848a0239818e7df07c30c6c6f9d8422a7f2fda45a14ffe731d61c39b77fdd23b050aa5ce79a5367f73dec199cec87c58dcfde5f9a4a108850b9018dc8c4d02aefa626bcfac695b906e77ad967f3a768bf21bf74e97cdf35d7fe610e2937e59397e6fb85de147ff6b488353016fc1877e5fa99b8fd4d143e507b3193a7878d2ef8fc5dcf88dfec10ff9d2d274199cc14f379bf2fc549a79f4bbdae7f39e795ae1dd16ffef2c52d10acbbc47eb621d2a65d6226fdb8486cd2ee0abe2098715fed3d9db2e34851f1f234d9177d332768d23e3df4b80dbe1b6baca1d4933110c9e6f890c361bed987282447c786c8ba831a597de3e2b44245d4c53f58873f4d803233a4386c397adc2534fc7447fc3ab2bda7e99a6fc8e14dab267927779f10a624d83773ff39e46a4621cfda61509bfff6117db85de14b3e405ff7c41520c467c41bb4ff994154d9f134907977ebc15b34a15d567a1c6100b020a4f76993b7758a62bcaea3dbe29b0f6df3b6dd2f9bab76050e97c6ff97092ee787c5bf967089b0e86795d6c8ecf74acdd0ab4b77905f3041f97c5961009be172caa1cfe65715810d98ccd8f8a85e3056ef4bd))
(br 151
(br 141
(pk 8 28 0x109a5e63fa9e14d3c4f970570a68868a34fd918e60621e540a69b71a454ba3b66fc9cf1b9be62221562a7e73691b32eef1b34e7af6e143bbeca975f7ce7c4537df4872d8bc2cdb48c5425d655df0df4bb4a2873da5e5c297d0177c952eba5955bb14352046cc4fcd1a7ede33e2434a5d53f204a68770b2a73cbaf18a695e6b71ce079a41becbb885d2257c72c00f2c8b854f1d15bbc455ebdb856e8713645370577af6c40faea73c563ead4bd0ee90dcbd6a53c3a9f170af75639ae8167725e3f137ec4d7d994699f8d32d2e5dcf883c93abe4b86bfcdc46c631bec0de6d2ed217267560423b8dca10a5e2d8d29386922fcfe5b1ce02ef8974aba256b1345f76873e5be76f)
(br 153
(pk 6 17 0x99fdaacd6bc39168513f15916908dc60e40c7c4e80a475c2d87370281ff09ae6186efb6243dd4d731dd00c69fb1b)
(br 171
(pk 8 21 0x398347c569b855f67faebc8b7534a3a50c56e131668b737534d929f1b2378de866509a433f13df61e114dba437f30550c370f39e1bf9089f11b833d6e32a51bd640c73d687c5699ae94a83cb26c1515cd908a5194ca88c7e110f2ca1e58e7fe5a1bd7e2e085cd648f349569d3345da6f34e320c3345b2c9084927085a7df4044a065d11ed9fe7491379f693b6c94b36ecb3ec8cb2a611a29e7360abedfe455ac772c878867c4a697ce51f41e6fbcfbc45621479ff88c99a54b59c9cf793c83f3f34f2c45c3e6dc215cb6559af2efadd1f933db7da2e230dffccdce4fb213167ee15327e9b65b13ec93b35360f0a4d9a79607c0d19e6fbc9892a637da569)
(pk 9 26 0x3798cef731a53f6916918c31d4056e4fd3734fb21196d31c6113778d364cf4df68cbed7c47c5cdbe7da84319bd9128472de5f6733e25328499977214f0dccdadc0a94a147fba0f8d2153e21f1733774bc9fe1f18ec92fc2766a620ca697cb324ca9bc66ad0ac2977fb78c4226ebaea66dc65c66ee9118eb7537b66e8fa0379bc9bee96b929bdb61bd91b7642fe790e3a226587b87e4fdf10ac7c5d26edd6c31f15d484e9307057964083ed24cc441f69c60edd6f3b32843cb5d73713322b74c1dd008add9a98d245f74a60f9ba8a76793a3f8d4e970823d9ff5ce772090f8475c539dc131fa68f88505af8a3f793538f8a192fa991a87dc20fef0dcb0d15ba2fb64eb111b1bc6f5dc43f60884a6865ddbd8424cc21d75866ba2cdbcd5f3cd4269cf39bdd060e6e447eb2fa4fb233c83f7b1f129851f96c36b95a7b1))))
(br 115
(pk 9 34 0xdb143ba05b70dbbc0bf61d0f9336ef902946224fbd9b072d98a33a6b099b654812350d4120add655dfce4f2bab7c4f1330ffac8a13c3e24df60137b757b05e1f9960f8017d815ba437c43a7c5eb6eb2a5632fd6f2a10df2b5dc5dcf8f0853ddef1be699dd889e3e27548213a1d693b777140d59527a6c8a772b56ebec9b2303f6436f59425dcb31177b8427dd61c560f0ae9dd9ad329053706e42db778935aa9c9e1b0faf64abec6cd9c97710e7ecd10e5f3fc2895f26fb85eb079eb52c51bf3b89ac6766fb2cf92ce59f70e3207dca62b2fd67085d314c1ba665a1b15363d8e88663ff3132e7e37fc8de15f15e3fce94b5d646e9f829770dcb996532046fadd16df12eac942768694f84972339e6594e5f2eae12052fb2be41ed16cbac0b7cbca12df84c89737284fd3e2fb0927aea86086f8bb311bedfd4d62b18fe8a1cb0d96ef8a698a5f29b84e96e2fe10a25c2bede4ac87604b79b1367b6d8efb4ed4326c28f8e29cf32dda32e13fb2be413f7baf4b7335fcb7ff39e234d83abb16cf38107dcb0ef7cc308842c5a462b58218721f7cd2d7b221b8442cb314fd78c47af8542146fb75965d31593fa86f2c51bf7532d8df1bb)
(pk 9 32 0x158654bffd0c56634aed73cf7b78df3b9cd9a0b93bd7acf77c61966976da1ce7bc6cd6be59ff6e7fbbe0a42724955b9e725b34e603108d1e46e041acb7a118fd37ff8d70e1bbac75eb93a72df8a772cfb40a3a57854fecaa5fc9fff88574ee0337ce606f69bd3b98c16dc0bae7ab520cc8caaf77aead73d27ad4f63cb16986b924f1129bbe75ad53f057f9d59186ef8663a1a40aeac0bb5c90a909cd953f967cb9c637db7adc5e4af8eae702b7c43bb4bcd842f3db02a5dcf3cfa41924362ed2997b6f2c0ae3e9088b5d54e6b31ba5938ad2e4efdaf2c0829906c1cddaea3a2b6bbb465ceefcd17815dacb29cd86232231d9bc0b352eefa79e60fbbc42977d82a8429af22864f4a5df64ab6c15e6c08c31d5d49ed715bb74da40a0551b4ddf189b9ac2b9661975c0db13d8fdde8739ee89)))))
(br 114
(br 180
(br 161
(pk 8 28 0x61f89d6bfc2c942af18c885a74d990be374b90d99d7e0679c33e4f15ad385170d93c56e92b9aa1d96f364da7ccc6701f30fb267cbea2819b79f4de4e0678b67de96e6faa1169be8ef2c258249b5b8049996a98ce07b5c5b0e2dc99d1359c15465bb0fc4a07ccea39b2abd26ddc8642ac203f362f8e16faa16018fc196b74799518deb4ee4a18fc566174914df5e25b851c7eb6f3c0f9d33e7885f2b946ac0253158dfec670acb7871d5a651fe8f5a670b30ba42afb2537f78decb3fb6c9393dda32a6ddebf3985f247be63efb58112d50a8cbc84e2d6f2df2c566113c7682d71d7930bcdde324a1555059be7)
(br 155
(pk 8 25 0x2c82c59ea2e153f9932ec99c1cd50c9d519dc9e5daaad62eaeb1e7d95796b4087a5af00857c4e65421af2c6ff92b3fefc16b7611d63a9f6baa9977e8b865e66d1e152d11a7937e67f9742c03b2bf4dadd0cb76586e9cfe16b24357d2b9d621a8cb3aefb2287c439f1184354452eb7f3609cafdbf93fc2de49fbf26eaf494475d9f332c348bebbd5b69b1961371960609dd6676b974f46fe49fe8360554972465fcd9ffb62e3375f8599c6bc97fce5f8a91eb4cb3b5efbce923f8bb6c9f3765819e9f611879cb256592326d685)
(br 151
(pk 7 28 0x2232c89693cdc0ead727724d601285e4369b74a7e2b11e9ec313d712c60e5d6668fcb2a2235547ee1d70449f96cebd936145f43770af3c867c223a59764b53ec0a6929e3e7fb1faefb155f27c9ecb13c9b5db744fe1512f9ba536fb61)
(pk 9 26 0x884568b50f98497ed8e67168781e23ce338519d141583eb4ed9fbac2ccedb6c71c8234330addfe32f20b44af8645ac530e599c95ce4446116f384324e7c14228a191c88626db847f67d8e46145197911429977508f9d15183614edde56a5afe8a61f798c245d273a1a69cf360a111c8e6338e309cd286536469e74877e58a0e6dca115bcc861b0510f9ea9962d8a419fc78908ec37f7828d1309cc5194472c51bbedc218eef3445e7f28ce9fb4f9451411af0b641c8c307a2e5985ae37da3ba7c3650a7e3a061d77bcd6e9fae36ba7eea6bae3371153e37255b82d89bf62616409bf5443596dadd01257927eceaa9be708413a291f96f2fb4dad05bf9485de0f1d285cb68bb5d36518eca2390555251173a78de22560b11ac99c2674238e3c5298e7670c0422b42739df67f76f932c425ec70509ccfe30dc9e055510cfdb8b66ccb7d95992dc2c41cf88bbd9665858e6426b3f5d2f332c9e599153e4daf44511651b78bacb779fcde191a9fba49f8b676d96ecb4a2518b446f38c527362dc899d360abd85e89a74d5072742687cbd1dd172d2255509f66e1d2b0ecfaea0d6105bb))))
(br 210
(br 139
(pk 8 32 0x1bb75654dae30f0c912986ccb675374988c2315c6e9b98608af2b17eb8bfff0a5f8a815f6b32ccb97eff37c397ece79afd2a09ba6efda926c7be719abdce0304b133a03c8607e0ee67739e287285b9143969725fcb94da7ab39cf3f6030dacbbe5a7665e2849eae90b12e2b74b35beba8df998872c333e49c162fbc84e37e6c5dfcf0df430b6ebcc424c00cc9649db2d297b0519e71042d773c6c84d6f99656649bacb399079d0e7d8ad685e287d27df6b464728ae1697057227396993a6c39ae06658521c49b85d477658ade644375259166b055ef47d97b2ec89509cba4d3b1790b3423418771e109eccb37b7c4ac63c536153caddd04968bbb)
(br 209
(pk 9 32 0x288eb7faf2cc7741438afec2fbf47722cb5583e4abccfe212cddf575791aff119d18a74237e40b02d70328aacdc39d19f0e8d73a0a0ffd8661dab3ac6ede62b6c1a59a0bd610dc5ef5e232deaad7b77c95ae67298dd44c85ebda08dd0e2b4ba7feccf17178b09a7c2f1c7dd9bb288999c6d0e033c47b79a6c567f219283cea2e09a74722b07d173ac1ff60a19854a3feb56daf6531b9360a237eb259bb0e8df38431184cca7406e70546a62910e87ac92a9b6daf6535d9d8bc26757ec639ceee8db8702832a622eb5101af61b266bd9b8ebfb0aca761af0ae516b55a7ccb598f3ff763990f9c218dd72c9db7432bb3a7a2443895f9797e5e92d0e50abe5d2ff4e4ab358179629bc8af3c3b2e6ed94cba26e88dd81e5f172667091211e848d80fc9d341acd21ac874888428815937bca6c4264edf9f0dfba62908df4cefccdaf92a32f532c3e16f22e8ac7a6e9f431b92696699ff421b3f61cdbe95c228613b1ad)
(br 199
(pk 8 31 0xb592e33e92e12db6bd8577a6eff5df4c60faac6f98d8a7f7f6663dba8766c6f66af59465b1d93ed4c3a0fabe447a6eb49f6b845654b8ae0fa2efe9d6230a94db637404b2ff98414482e08b5563746506fcab2bdbd6286c5d61088525413b02848be7f8eb2ce6c0974c215195925e7178ffcb03ecb358af2b5ae5d0a92985cf7e7387db2dd3b7eca57187fcb5966b149a52f2fb2c888526f74c6b4e737c049410d91682119bc14257986ec26966877a477193a12ce7f8f47aa72cffbf57c4cd34841b375d8b664d7a2c23595e1b8867c3a0cf0d94aec2886b2231bb86f3c4107e4eff43b387ee5892c8ecfe9f11abe96c92fc8e93a3b39b2c4264c50b61a2133c4861510b146e3b2fc7)
(pk 9 28 0xbb7d966d766a8b15df7f8b6c929d6821165a2e72df87ab57e231621deb9945840508c3bd266ba993e871b08aca7c0cb26469efc2ca579961ec721c1e5d37859e2c71f5044c36fb193ddd3ed8c4b6feb9c1f17cccd721fcd1266f1300bceac5bba112f4321d577e5da9899af6327d4b7a245151f325533a16b270ad3981e4d873d4a2fbbf25cb21d560f7a85b08f56f9903eca079591f8d956e79f03ef629dc6513714d9ab8d6a3a227da7efc5679a18910c654864b4c2f5628fab8c2c6ff940dd1184a54b39571a7d1707a1e3f1ede4b30525288b01bc58fd1dcc216ab6714bece6224d55ad029b9ae240f1be1444c52983c39117e2753310cac944ac23ff9288b0dc4fe5028499c7416c265e87464f9a1d43a232165304ff1dadf1d826ca142a4dfab14f56f253b458fe1a230a92afd37e67880aeb26b34b53764789e65bf643761d113385486c5251dacabee70e8c85ae309d5f4d2543b612ecc2245b7e376327c1f4cb388becc66b8eef6370bc797))))
(br 186
(br 170
(pk 8 32 0x37026fcf19180d545f8155d92a9d8860b44b38a5522fcae715f99e6e711bb4fef25a3b130a92a0c33b783c9e82ef5faa849685bfc4dcc0d0a2b117e20523605330de35fe9a1da5049096821f37f464d90293cd0dc3a1251d7cc8ded710d535a96f436ef86ea4eb4111b02c707bfdde26e98bc46c70daec58f499ae2fa1c21eba3b9ed12a85086fc329e60544653a798858a4309c3a14ecb2d71913d21e99456c70533afc2c94b7742b0acb2def178d9a8ff2ce703fbe798b08346adb7fd1748cbc4cbf50a8f52944992e42253b61)
(br 60
(pk 8 21 0x145896147abc833a5cc7aa26445f2ff1302ae57507c24f297372bf375d8395f99c2522c5cb7384e985b961678f6fba5b8a44e60b05caf643d85cb6e97724eaf92af2288437e127294997ba39f387cdde10885b70e99cf65c0a779d4f2bd944bd33313dce4cc299d1759499eef98e74e3091e9be58299664ac70851d9b9191d3d091966419fba5b9b9c0210666a347732839d332d6e07e666f562fc952ee61524ee96e828cbcc423b612ab140bc886c73de3add115ac6b3232efc1ea3e132d643b4464243e1d77d1f50e82ef55251cefdae532e59517382d90673f31de5ff07731db75e615613774e3f)
(br 10
(pk 7 30 0x12db092a99e4f09796e9fb3315ba5e6aa74d9807fa267ccd34419086199a35300bcff536f56697706aaa779a6783b8863f12e96fd4e5be98972784a8b00ccdbae71930296c0fc1dec33be867cf3b912ba191fcb91866c21cae234b969a6db95d495cf670e697706a7a9fce4b26790fc6113899e2110fdba5abaccc1f748ac65a66e3cffae12dc84539770777a9ca9c2a745)
(pk 9 29 0xe177f3839fe9fd4d1862e092112d8c96af6c5dd385fc8eea42ffe84a896af6f539ea78c230d10ee30b74de730be753bd4eb20efe76e2719ef2c378030d4f7965f849478397f0848ed64b74c22d60f7a692ca30774d187fa25b4ea1c2a36992d9ed7b62ee807ea30a4aedd69afc35641dd2592df99fd132d9b10eb1e026f3e678ea02732f77d25b2c1dcb3ea7f19fd07ea92b945844cd664db85d2caa30e5753cf76dc3db583e2b7497706a863fa257feb1e668d4ae4f596d362af64b6324bc876ee94fab095ede6790fcc754dbcc93add33c64cb4db089c9721108496d3dce572cd3f9359611fa9c215266dd8bcf32eeaa9e664374887e2b09cdc0590ccf73b75b96db14217eb0222a243aadfcc4b7c270c7aca29cbb879ccf019341f63a964a6d8abb4f725dc875afa3c432b96fe310fdea76583b91d4a9c0a32a210a693c6e12bb2eecaf539c2a2f36197021f32a745))))
(br 216
(br 170
(pk 8 23 0xa4f117d7000e98cabcd3398be77d395427fb7c0aefb0e7fb782c1f320789a1f5a32d79bd2e5fb388800bbd8c5e0fb0eab4ccee429fe9a745e324f1e6174c75deb54a2b918d7d9d7768fa9711399666b1bd97545edf27a7cb4dc5fd161072614ccc6372d2555e70eb14ec0aa299914749e9f6b9e6a130966ef1209eb8ddd20a673092aff744d0ec299b644a4493b9c1cdf97f45010df87186999d1542c10728222bc4ae7dd30dd8b51b932797b9ccebfc7)
(br 60
(pk 8 29 0x44728a32e888407f08545d6eaae0e21658e96aea6b28ca785171df786884af32d8de71f845c26e1be141e7281e44a3e6fc424e137594c650cb844055d018dce680d10903fe702889486e1d0acb5ee68acc17d37970f82ac5610b33ac507d1728dde824f1d8dc1e22632f13c706ea3619e61565186523e94376709548a5b1f83fba2fc5089cb178541339491575055845e74370f0586f6e6450947c2092dc6e1e45dd10ecf8f562c857083e9777845ae6e4f0dc9e155b94878759c4a8a631d8c6450d27b179c5e5d912296b2ed7120fa74375a07df98427dfd109508a236c65cb1b8923dae4c89e1f5e18cceb9425182971db9c7203d69be73748c9770a9272fa13ba284cee72284f939c2ccf8f33)
(pk 9 30 0x2fb75d41f4b92b9842d8abb2a773a8d7c2580536f1842803e60f8a7793f4951ed6a72898ca225babb178570b9edc03e1333cc36f56401aa72ed811919ddaa2210d0e4e84cb82c32cf8f33360e613e78dde6509341f40187749a6222f26d50ea95ec2c99847a5569f295d41f22d932eecbb5f9b96ec6610646e998c2e65b8b19fbccb8fd7a7d2eed1218c144512d323fb53af2cb72190f9dc9569a61778b25bb98926b86669f04cb966392ed7e122f80f0a6109a69d90e4cd3ccbbf4b83d041c9bee9219568a744f0a22f081f3e1ca1ea5a614b96ec3a5ecf444f9d2ad9f1c132dc597536ed091ada612ce65b6c51baef74190f6eafc0f0a3751592fdba52b5bb288928b0f3e4e4b8998bd0e141edf596690c0ad35ff08df92cf9e70a751772b83bb8395cb341ee1195a9cbea35ab0dcb2dbe326f2283da66e5943b566f8dc0f8d4beee976dd7725d84fe265b846e774cbbbba843b0c64b3937996fd1ed5f4cc950f832d3666df09c0fc86e70963c9ca110ad)))
(br 192
(br 190
(pk 7 25 0x731d338d7496f9609cc928940c2c49627b212dbc7ebf4c4669a89134e2e3b34f9cbf51a660f0c36b1867c671be38bdcb3b4d7e3b0ead1b8577465eeacb9c7d29aa2cd7b947e1c8c31f5042b8a57b0af1752c1ba9508a6352f2ae9c8b99c7d69c8b5c844ce4d195ec231aa7cd637372f3aa968ba8c462dde2139aecbd)
(pk 9 23 0x64b578c66e971d8671c6b73ee837056f8679dba6ee299c9a43b192e74bc4ac52f26c7e1f43622454b8259346ea310f6de83731faeae74bb7c6fc5cf9eb2ba42a3b66aca3f2c0e444c8ce7b44761b0eb08cf8e43f394548ce22f2b2a2e521b2fef3c87946fc50e9968aaf45b0fba3d1e8ca8afd78f4bcb33a5ba50f6af92abb897021edbb7dce63ee997b610b085178d6e75532976d96a894554bdfe82c76b9b8aa6e363168df83750a928879ce07addd288258f6e35a833c1edd116b865423eaa8f4dc3772956c978beca16c3788236e234faa845165ed9c22a7c73540aa1337144209666bd76ca379e6b979e4c149fb8d1725d9d84b205cb5af47ac6089deab967285a3b82acbae43619632d3594af27ca2a414dc47ad5a7778cb54cfba0c9d2f59738721f77833d6cd2eb8cb317c1118e99d3e521b9de8a14ef412dc292a96cb8cbd84290aaa3a5e632292a216b168899678a91950955ceb70d82eebd07d7d168720a6730b75cf7e191e9d04b1b97888e7cf8f33))
(br 170
(pk 8 27 0x6522db4122bf14cc6e66b19bc32652cd10ca2405b21525190325731ad5e089905674b9458445ef0772be6f17aaba428acc64f308edce5a2d32370f02985567c215fbf17689aabc65926974deed7925c098c241264762b233358a9992af3438723774bbc86613392b9c7612df35c6e1b358299c2c9419e0c995bf74e91be6e4ef4f93cb311fc535332044b2584fefbe63a4429aa101f969dc979b81c83fe5b04ccb198ac22cc7499aa634fc5c12432b2a97745de43c55cfbcbccc209e9dd2ca884934bcb4d61b2f72449e250f1849aa11343b92d81fd2de99ac50213e853b3ac729ba4b0b02ad02f382d57742149c0fc047485097e28bb4cc66f9e8cabc1cd130dd8bdba163bc7)
(pk 9 27 0x144096f961af0515a3dd29b32c0b745e633723a700bb45e0a5a5d748ecc8c69adf3e7a4b2ca86d30657bba77259443d34f9b934e5c3c15850496eedd8864cc77225be27f3ac89e14e1ff49619cea2298c860fc205bedc88a1f372c35f8281fa1d76e710e4b67237dd4e4d0ee6109efda39380a9f3d5d494c2e7196f8dd3358650b4d9a37cf1e693536d34aeb53ac346ac73a6fc6fba9c2ca121ccf79a661dc0fcd60024dee925917dd09186eeca329724f9b92ba692bd2c272840ee43d3257b538c31aac31be3edc435a1f8c1c6f8011127879e0ee972f31033346a0bf61942d35f461179910cdc3e327b780356086c69bb0c15e3254277974879edd087e1f2ac1faeaa59353e5088109d004954da4b26aeaa5942dcbcc204c6207a536802dc9d4ef370fe6607761aa71be7aa574967f401592851e436e59a4b90776984e4aedf1bad4e5f51aa7d1f6ef1992196eac9429b2fd84a333f4e21)))))))
(br 102
(br 186
(br 124
(pk 8 26 0xce0cf5f97e448621e58864ec95fd32c8be4f096fda536116cabe998879696dba59254cd1f112782bd6ef9ccd20f865dd6394991e233655d8c44dae7a9b3a34b2c76999e8d98778ec52517c7c3293a6cdd3d1b98cfc9a254090d9b561159ab2e9899da476418c934fe4f2c3434b93c68a9fa66fb7ac93b3495266553fd99c9f5f2bf8a591d27f90ec7e88bcef2fb20a8f8c544f5a6ce31fd676dd18cd93c6677)
(br 164
(pk 8 28 0x643709559ca59a1ec9845eaa654be2ff58fb095e611b89910bfd76516a755af3ed8425fd73c2f98a594d2fc4ebabb4ce3230c4deb9dc3ed36c845cf5d571b5c219dcca9b81fcb30dd84d19221a75b5d56e5b77d477399849e26ef0cace129dcecebc522d727dfa1d05fe328eaca32268cd545d6a30ce507dea55ef0be59bb47626391950e427079cf22fb4ee07c372259bf72efb61811b0d76829ddf66eae48f845ae07edefb4ee11ecfd677b16ea5a88646be6017dff42e87c6e1252fb2fb2195fd7af841bfda3eca93cc2451b339e1a4cafdbd857dd9994b3fd3988fdbf15d432c0130a3e366cb3f443ca83ee14d03ecb04ec2af95c8caf3cab73c9a5d5fafed9409d849a5eff13056fdeb57c6f435939e16279bc64bfa457e91d119c27745f99e779b)
(br 274
(br 62
(pk 5 15 0x1fa6f2121fd8e7ff5eb7b2734f16546cc93abe62e179)
(br 106
(pk 2 1 0x3a9fb3)
(br 26
(pk 7 22 0x116139e30a55952ee7899552d9a42314886d9186be2071eebd7f69b1b35d41f3f441c66e5560fc1ddfd2ef653faba83ebdbd4fd4b96228f84fb3f6667d9fdbf089d594f52b8f428f6c8c3172ca3732f508bf4f33f41df2a39e2cc1e3e9104ff61667620899cc4f16b93cc1e6632b1aa3efb2ce68c9e9ae376216243666fac3a49f77b3)
(pk 9 25 0x4b35367a97273c73ebe1d93630377ebb2c5f883b9e6b2d2cb2b727ad4bfb1cf15f4e377ecf99089ffdcee1d4e4acda77513c55f6ea3e73d9519998271fbeb838c0519be7ebb232139b37080bf65729dc1f3f5ba4f0d80a5e3eaea9fa961b63eb01f8d475389eca5999b85270e798a66e14efeb0cbb39b72d9e8486c272904e621b3711a89fec7ac17f60fb858edd8d484f59d6f235408fb590dbd939a3273ccd138c3563a0ee127f5eb629b1f62649cc424c1e667acd9b8413653d6fd1f78a26a23a6724eb2bd6a5bd499890da6cc7b31e861890786e6b45d78998cee250e5bab262210dc68d9a6d0e7e8c3652058e5e1b29277f5f799461f30f3cae5f8a3b8ebd71a861fea777ad7d23521f9f73f3fa9e0fa6c27f9d9413877167d69729b62309b30d7eb27bf42feac6a7e849bb8533314593ee8f98439ad252d0246b6526e6629c6cd8e7d9852a3e31f5867629fa5cbf107766aca4f254cce57ef6644ca93c4cfcd20464b2a79d539e6c4e7bd92431024229fed0718c28fa7707d3f59553b1c9fff4422704e65c2192afd94278ea2e732f4fdf6fc53347d4bf3f58c0278fd6438d5fa9b23))))
(br 98
(pk 4 9 0x1fa96c15890c4d92c995539ebfa21)
(br 62
(pk 5 22 0x1f630c397ad4b58699e9fb853376aad3b9fed2c5655ea11936ea6cf5a792779)
(br 212
(pk 7 19 0x6548027e983e6933da51f0add08d5934deaf89c051951934ee49f618c3fd21886fede792d84a82face79b957c244f802f13766655375cf9f8293486cd8d5071b75ea75e7abe07ef5bbd3304b1aa6614f1b0935bbe69f92dba9c66f669fa66ab5dc9993fab9b)
(br 200
(pk 5 21 0x3c69b1e854ee125ec70b135125b1939e7adfa0778fb2a7acd983e7ad89e2e179)
(br 234
(br 188
(pk 7 20 0xc464108dc7226bd4cb96c46ba8582b85eb74fb9dc9dfd62f1971c324ef666cb20faea24263088efdda5fd5051cc58476443f6ebd6e7827aa3a655ec13899137278967acc9668fd0a19f236fd7f63a9d770bc89bd9a16c209f85ba4d21846c57acde43950d2f1793147c7a3a6503937b2312307d75268c7d66e413f0beccaa19d9aee3121fd1)
(pk 9 26 0x32ce41e24442c44f45c43e7d98c75caad9a18f66e7845619cfaf844f55c97ef5b7222e2119627a194f07739eab372fea97e30d37ebb195df3b87f62e729fd1f11b2a4d13aeaf19e6420a241386ec49b2e474bc1435e5888a96fe934bb5539b1c651951a3e6e55626cee7ad9cf4ecfbd2e425bca41083cdc99e2728ddf4b9d4b232ae4554de0e3f1372eb786e45004a5a05fb93bc28bda9660ef30e5e30bcdc4e5724d57df8cee5d9f8a6bb3f58d24d21a50f337b0dae5f89cf52c12e68ca40e32b9f32ee3b14e434d195a9ffa62abebda962126bfac4217f4eb72da2eef4b92b97e262a5afbf65a9c863c7642720c761db4a3e3d11b34bc9e22409774b99dc87e64eea59648493dfd7094a2e4a90d9a9726cc1a42d7e67b2af906432ef99024f2113b9b25fd31fb321b311f2c8b11c0b392ee9724d6690fcc65c3950cf97539fd3fa3c4d299fe626bd8c90ec842fec233273cbebd60eed7279abe6f7a9299c2d89f76a71e623d99b30c577d989be37e82704f9a5e73d95312ee3667ebf12fabaaf73bb858405338e85f358c9fabf626e427294ef363fbf67db783b85afc750eef0cac414a53b93c9bf5a96e1dd))
(pk 7 27 0x174c3f7e617c8129cd06a73dbaf58bdeb453f496cbf3d624f3d673c812ee16f193c767ecee136d2ef8590dbbd9893c44ef3664ecdf745c2f239e66f8d9ca6793c4262e13c496c4e8f844866f4cf10b872a3edeb72d82dfb1cc5763b2eea9e3b252327aed133fa134507cc4e85975124f23)))))))))
(br 180
(br 113
(pk 6 19 0x3b7ce7eb286426fb2a10e057540110cd9b273f4277f5f68c31b9da1567c60767e42ba8c30844a771723ef0239e429dcbbf240f5f89c3789ce790debf22a89052f1d10aacc84d843b9b)
(br 104
(pk 6 18 0x798f513da768285cbcdfaaa3f4694af961505b6e8e885b634ff86a180cdfa5fd5b21e59225b9217cdf2f20cc0e4e271243479fd04de3b6bbc659a1c9fe04833d7a92ac990c99e77)
(br 248
(pk 8 22 0x9c6bfb387f3e47f8c51a3f2dde26a78248fcb3eda4939f75f0793cdc7ae59b31c94793c816926bb575655e3ce409ec86d56e126b02ca83d8a430b79aee998f3bf5d8d986d718eabece4e66927b2fd6190df4309deb1d19a25e673bfc6324d46ae5b0d12e1219eaea0d87996a33bd9deb2fb2025fafb791d32ccc37799f6f1be62e5b020abb44e1ef68e4cb409cf1a59627ed2274cde246a3d8f094ee73f922ec741f81e27092eef72516703d463144f812f77b7886cb62bc6f55dcca9a46e432787299bd6fb6592bd4c825173944c8f3a34b39971ddda4a4ef7e39e69606a8693a9dcc86e9ef598644fb339dc8720f1b9f635911ba77bf0b04eff2fda6a8f4caea3bebf47bc6fb72dbbcd61bb259bdc86e653fa9aab123cfc7eb27a849f33abeaa1b0bdd)
(br 185
(pk 8 24 0x10de4bc9e21d56548332a4deac5251f686e6f307ec7a1e595441ae97b157e21b9b022613909bc2436821af3135107e19cb62884ce3a9f80fd34944a9fda03f7b979bca2e8ee5eaf9cf28992eec93d9c837b495a434979467333a19cf4ee5ee4e97b933eb03ec2378c8ede6cb1097f65ea61f191dc277e1ded1a6c9e8c92bd47be42a9dc3c1bafec86bece7a8a083d3b9ea96bb4396517aa2f3e8ff81baa131dc5f9d7647682153486bffb47a4c1dac9a6aa53fc3396ed3a134f35d96f593cc2324af2f50490e54c3)
(pk 8 26 0xef3ac42c0b5df6db3d28c762464bc13b48d213a771ba6864697f17176bf21f59ae5ebf1b22e07fac434d410dd53c65d62979e42438f3cd2842268dc36456ebd673cf50c17f5ce6e483c941bae990644f68326713e33bc8f432ff921bf6a771e995d83cc5672669a5ffaec82473d0cf58784e0932675e3ffb46b437907a3c34e8f2f4ce4cca4784e0a655dbeb0366e4d3c65dd9f58de253f32a138ddba4d37c1efe984bbfd9947ea18864a95d8a3bcb12ccf27278517337acbb5a421c57a8590c6cc16573a90fd86ac020a4d04edf7ac439f82739efd255d5e67c287eca307dd98fb03e7eca8997770935423fa241ebdb841f8d4bc0f9d03c1f4fcfd21bb52fa2ece657ac07d91970b2a97c817ac1a908fd19475ba6970b27799993c13b87f3f5f)))))
(br 192
(pk 9 26 0xbe35d31b98dba3b5e792d97d398f2277a32d9f1cd219eac0f221799aa319bd928c6e1aaf88cd60a1b29318a33a5e9f7b3f0cb13b1a7c1386713a351b305118ecfd3e2122bd7ac45f2cdb0c2aaf17e3bc4f57b3c4b7b25a6cd25579e4b6f28127e793a631100e30c6dc961f0fde86fa6f597d6597766e4e4fcbdde373194277aa965423c5153e237acd6986a34cc9e8b2aca14fd3e09d9c2d8e1f27e110fbf1daf53e49c2da617cd23a0fdd832a183c50cfdeb0510cc8163506d7d0cf9029786c64a4dc30fbcf3da09c2396ef7a699271ba7e6bbb04e1d4fb4c3d7607f68cb97d5f4366885ded344f227e3deb2a1610d11bfc3f77842bbaac7ac75f40890bd508743ecd99830bd051b9792a05bf779e4c9a73767e27546e5b61ebb06f3fa22cabd457d139a7d31e74d76c76ea661f7adcf)
(br 170
(pk 9 27 0x1c9699f6292b4cd687410bbb3d3b5cc0b5413a793e8732d70ca7e1b3d4cc9a16bc2cec94630d3330a7eaa737c1f21f814d230fcc0cf2cb49340cfa23b3d1939b2a6f984832fd3d1f256e87869d429986790eacab4cdeaa76e9bfe40bd374d2fb2a7cf0cf28442dd2566aed0c690939ed3a775da04179939f5f268dc76ed21c4aa8f3547612f57657c6484264a49d54762f32bb09690c8423b6926bbde3255f9e5ed903c0f32bbdd17b5ceb03caabf4d8a4cf6b0d8bcdc5f87f7aec3f137871221c4cfb7994339949e39f7f8e079a744e7872376285bc9e902590a10bfc2ac56693c4c7673594303ed3320b9f1e8902dd97fdac7230539e07eef62b5d8e9ddbcaa39b3991d95f00262f8c07cca8c7c76d1ca8876421bb5bddeaab37e7947cd3810650d29845134a1bbde31d84e7a39f54694a82a1ec0b1cabda07cc91dc159ce805f8b0ccf2a9a58a61264783ba796193fcd12a73c6476c25dde3639e34a794317e9ba7fd0297745c91af450d3bbc637e549e62b0976762f7ac7f30f4cb5d177071ba77055d97b2a2f8f5fb7c09c76d23cd2fa0476b286ca9091)
(pk 9 29 0x2ecdcc6457f4a1269aece6f884c20f22599d626b8c7616870c3aacab5cbb4f890edbe09431cf671c1c8c131cfc07cfb5cc73b8114ee0af50f3fb773f37c86fd1e6248673f7473ef279c1dfd52c9a371450c9fd910f4c4dba9955f4ecd84b0e00a66e493f139be21f34eebc28d79914469122777946fc8a5df66430ccd97ec26548439f457e75966ab77bb461a7f4c2f4f885de67a273c3cf3dd0f83743cfc64bdde4f0b07f1c02a1d8603fcaa1cdf4fd4408312a265789e1e0783f27730d3e077d31381774235937abe6f8df30d7521dd8d3e57d4e64f79e3483b90ea5e99e6fac340121a5b04f8e20d45da7e85a7c2f97711ac9fd950c9febe99e4305eeb9e9982705088cba639fba4a2397c69025be33c7e772bf004332b933fd4eb24d5e790dd9c7f93faed0be3b054f8993dba59126558413b9e3cccfa2166a89f9257a859904eb25086dde231362a889f13857a85827c7309924fd954daac4d3e73d1e32862cf990bd)))))
(br 96
(br 186
(br 180
(pk 7 28 0xf132b1f8deb9d49a07e3bf59eb4eacb4cf14eca90a5779592dd2d843d00abef525747f66a5bcd2fac32286c9a51aa9e8499c156a707ebd97d3ce969f9eb59210f3c46a0fd4b5b8841a9eb235773e69f937b31dcc7e8f1923fcb9b3b3fe8e72d14e39e35f538350dfaca33d09339eb97cddb75d51f8c92d88b2d5c9ba95c45770464a29d7b1157c1ac6bf6297eb2b)
(br 135
(pk 9 26 0x186461bceffdff86786efb93f9eb43a083d8a5ea30d93c232f1d0a0d5ae34ad1a5cf1a498744ffb32099d6708beb4befd3cd3f0d50554e92de60f1f4a37f46ff60ac5b4914197f7f48a5727288c6fe43395abefd3fb96114d27feb161d7c64defe93cf5bf48ae7832f10cb9e124d34b2eca39fc2b70fed232ef09339ae12de4d59437f3438cfdcd970ac2b6f658cb97e17e237a6aeaf4321660fa3abf42ecaf96af8b3375ec6f97d026e19e2cc8ae357dfd2b90df60e3f45aca19446d44aefd973fcdfdac51fa4d7bb0ceccdcac874c96188b6beb2c3973d78045daebbd6619e12cb0e37f5cf3fcf5992d8fcf586e8361bfad7133ff2c95f313c4971b847e916b9628351da3e3255f07c7b4d189641a3e1673d1f8c92a62dbd59fe2b1a7d6c51335f2cb467ec23a8a72d6b903eb04f983523d332ccb16e0be472e572cb4966eb9503a472a64b28754b9273fdbcf29d481102fd196bf2694bb3cacfc22521b1bd5995fb8f)
(pk 9 25 0xfb051d817d6223255675d4caa936da6743a5a690d82bf72ed018c93d579c34c8bd61f4fc328f93d7b33935466b2cfd9567dfafd5de28c9b4d120904b84cac79ad37de82141236bcf323644bcd04a56a30dde26b947d7689e982734d39b06e7e5997feb05738bfecef973709fe5f08dd7b76647857993c3736c28648d8a3c63c9f2e47f7527f3611957372f9e6cd2754aeecc815ec1536ba9bd569af4078cd52aa6c9bcbbcba6903d68f63c37bf2ff6c7ad6c39f7a6698b26c49b677743a7dee9c215983c7e26b74dc6b07c89f651885ea14cd521b1359aba928ddce9bf59faf2cb047863c8fb7566ca053cc151f1a5679fecb42b3cde28f8596b5d6e7ebd72c92dcf049086c0ab2a43e7a3e1784e110eb91d4e1273eca658efae5c2e9145ca5042dba376c33ac2ca3871cf225d53cee330eabc7db4aa8e45f7b39dfa1a79f5c20d1f1115884be1c49eb0937d3bb)))
(br 192
(pk 9 24 0xc564c608bc51f55865f598ed4eb0ca13d0dfd61db797488f6c8789b9ceadd0ba818fc6f6b089598e7e5510244ae48f671d1e91fb7cfcc6d92255d5baef6b92281afaf2710e323eccfdb91b2478a7193a928d9a3e6fcfeca20442b2db81a8df87e512eeaa655799f4c0b6f115ba813186d619a6d929ee444e79f881512857647b64ade3f23d9c634fec87c25492dcf197f5a66c90f1cfc731b9cf4556599745e8941a879463503efcc5c71e82b1cded729371eb1cfc4a9cfbb288296a7ee729128cbd555f8bfbdcb2eee3f975ec3bd7888479c1f7ac9ba6dd658e7b757712b6183b2f3f0d28088dda172f8e1b88b9c004d3728fab0d3f63875426f990d37e3a3eb150177dda3b590c9a5781eb23759aee3c9f83eea2c92a5dd5f405da97cfe73ea99d956e85846b21b5af41a63ceaecf48fcb1b339e234babe1fe5e4ba232a556f593d11c7af6454f8ad8f9)
(br 180
(br 124
(pk 8 33 0x3f41fa45a76e87c0fcfc3b93f9f096e5fe87e4515cfdaf6bcf2ee0ab265bed656e4207f2a4fdbe4bffd12da8404cbe759357b2849e1df60e1bb2c499d952fa49cea71b364e1b2791d5e4814beae49ffdac884b9d40fff58040fee87587df64f11ecd560ad839e5426f92faeef10393969d55c825acaf3d9510bfa1f205f697c1556bd80eecb0fa5f204a33b99fbc914a137e1c61683c1f6eac74dadc9a452eb1ab5bbc9f7ebcf0eb26a8c11512d5d67ed6ab22add79e9b3a9ff58de5e7faca7)
(pk 9 34 0x37f34ea5f49c76e1bc3f965d654855f13acae7afec39d41f7a9c95c509672fcdeb0ee9f03f6eafbb91bc07707c9fec903ba85baca9cf214f9e7f60a077f592abe4597c6592f87d79eaf90f43f64e3fbf6cb00100fd926ccf31f3c4e3d3975ae3f774f5874659644d92bab741f9153f0fa9695c3bf317e45ebb23d6fdf52358fc7ae35fb32c41a5f6f5b833cbacaac91d52ba84847ebfa572c9ebe3664af117645ba4d7ac3e5dc8a5090ba1f887e838c812fa5cea4b67ac9d407c8e59dc927aa72b91778fc7a90abe1aa7d6ebcf5ed1a9d4e366fb64e5387a9fd6538fd69c7a9ec8fd211bf9c64649f9f5f0ce4ebdb156e538ecfcff32f3c350f9eb9f80dd0fe6cf36f9968ee370daeaab01951bce7ff61b5508afcdd568b829a419295d77cb50b27197d9bf4fb4f39d97eb0649e3966f6e82902ba92974d2aa72f7acdf0d46af3d396434765a32ab69cfd366bd9e61f2b136590b1d556f26eeab0d7b2049aa12f6d237ee92b992576f92b9b307d3ef5f9))
(br 170
(pk 8 25 0x6cc5f3f2f778493c36ab2850fdf58cb2ba2843e287c8d2564bd13365f03e4208cfe6f1db9c65be2125e8aca7c28142fa2ba23f309abd3e8f4a129838eb970da1d177e26307dc3f47b4c6188f0f91286ec633be1f1c632096b5c9755bcd50adad1e114d25c9ac6649e50bcd2f885e8421c9140fe99075d2e096fa7cd78b8d66198c4cb273c6193dced719aa51194ba3de814acf37e3de0508d79688aa8ad3e1ec7370df9a55376b8ed0de6bd77bc83e07d4207e984e1d8ef3dd)
(pk 9 35 0x766bcf7b2497e67a4b2de3569c9b975934e37cb81f8edc3f22934baecd776989426d21a4499cc64f228e523cd2ee6c6f3b593d26f7497279156e37177124d55b87f2581fa7938bbbfc9c293c240b767363958c6eb1bdca1a67f6502eb937de664f80492d2dcbadd2f93f34cd80fb0f4cb0d4207e5e4d6ebf45d6c3319cf4be9fafa3489fa650aad8ea273c3e1463e97fccdf319a70e3053724514e5dda763aa4b27e7cf6012bca82495cbaf49ad31e87b74bd95326552f1e04557d36b26e9fa7c649a4ea1f7e9080fadf9cdf57d2586f4ffcc4d5f497446f5dd0719d9ba9ca1192d4be2f73d1ed3885020b0cbb9a674b85b78e756e9b92fa3772733978bc144a5f69cc73f25cce5ea364abd312e43f28d2df8b9d2d86eecdbb95f363a925a05ae4b4651e2136603ba5b1bb365867673c9736669c39d6325dc4db237243f77d4576afe4e19056641efcaf3973ac9a0ff0fc2b838cd35e79a54b0d3f97c4ea7cf2eeafa0e3372379a58e22dd2f9fa5fecc73d4239fa727e3c4bf1e2bcaf9)))))
(br 84
(br 186
(br 124
(pk 7 28 0x3d76efb14bcfe6911ad19e104c276eb5761f0a867343a34b7ff1e8193f41b7493abe0a4d3e797b34cb1a32c534ad3f84eecc469724540818bc4bd696f816d8765d572d8a2334fac3379e5fb17ece16713a96eb44c7b29027ebbf1baa96855e78c7ec538a708d03ed23364bb2d7acec0ce3fae77)
(br 164
(pk 8 25 0x2deb5c62b8ddd9bfabdad5e2f3e97e9e2d5226671d2cc5e0fb96ca505547571dd8bd644976762cf989a6d7197e5945d7cee22cb07cfb1742c0fddcae4eabcf4eeb401cee814d1eb22372cc61bb44cce5dd3b85af6641356579021513195ba5f9deea1b98abaaf73c5a97de678bee1c4de11cf2771757e25f632af1d43b841ef31d898bd9d841d736db11af33bfcb37a83e323b131d1c954fbbb09dd)
(br 234
(pk 9 29 0x5a9c0f953854f951b34b927a008dc00e3110f9df63f57cdd7a2723fbcf7e221fbb332a3bead4e8fc1fb60e5197e8a33818c307776601ed264eb2a26ecdd8aa77d43276c5f886787d619972fc2c351f936b2f5b75df1e22ebe7f0ab347a4cba1e3640fcc3b1904e55df7a899eb14438ccb2b6e33facb71609e5c628118dfb0869f327bf107902233cc5b7595192d1117e44ece3f1952e0bbb16918c53c7e96a5dd992a30d8f37eb11fdd579ae153dd448ea713806ca8ca2320444ba3f1452efb34bb6da476c57ac2a16cd79b0cee799fe059b848c5374d051edebe67fdf9eb33b1576c965cd2b9fcaa2a57c4e2ad94ee4d950985ad18bd4c85d1b978e93ff152cf10be12798b7f4b4653a96193a934c4fece5e692c255f7aa968104a7777d4b5d9eb74dec55f85b0813e616d713193d6396cbfd82712c216bf3b95ec34bf5f43cf438c1dc54e21f839971846129d663f2d1fa8102d8647e1f115b925de9d9adeea052286a0bf7eb107e0eeb0dc21888ae755baedc2160ee81f584f5fb60e183cb947ec4ecc2af60ee767fd37205b0893fb2e7a87508ac2ba83e97a59fd04f4b114f475d9b1cb48a5c1dd61acfd91fbb35ecba7307706aed592d5d54b0b9ddcf)
(pk 9 29 0xecbcfb2fb2875d9bc8a7add654bfc709db94b0d5c231f2b96591399e5b8d0b49e299561024dcc8c245035e1266bb30914b91fbd997ff6b2e79fdf5184761a7cfa0106a22a7e3726ac320c9e262fc531f742f91fdf89feb0c1dfab79dc2282b75eb0d83e8ee6b63ec92c8769dc9a1b037a0dc0c74449a0a79841f985f1daec53b4b749afc5b91887cc27318a77f593b9b363ade663a01265f666ba97b1d0e3401097f443f5b9b94b947ea5dfa77019cd6186ac9750d49d5cf3d662611d06b3835320bf3071df583e73dfc1b3374fc228b8fdb722fac061b2f81f8024d2ddd00ee8f5d99889d68fdcb9b1698f7e7ac286c3a8aef08a914b0dbbc9beb1145c3c9e2777ff9b38c89dc5b34e63273cb475e8453b83d0e73193d798d2ce39bc42d84bb12050d2977bd58a267343b5c757e8ee4f193d639cf2dfb97))))
(br 170
(pk 7 22 0x2683e03503e5f2a9cebeb5ece7c79ad3eb2af84ebdca7b97a8e750fcfc2313057be73d021cf9fb648b37b07e4cef3c0f29c1cf0f01aec742595690b25f1ac22eaee01ed33f0699fd9f314eefb2c871cbe4783c3e408c2f5b2c1f977788e7b2d64bbaf78a13654e7e39eb6e9e24eab27acae1d8d40d5be65f7c2dfd309543cf4bb99)
(br 160
(pk 5 14 0x1c9593f8f7b45187b749e223767f367664f5f467c7f339e0932b7)
(br 98
(pk 8 23 0xefb14d3ddafc830fff6ea6cbdea099d09323c5b258a24022c338e1f3d765fac028fc003c25dc6f01f969e844b4cbf51f8dfc237aee143eb30c4751b2657b27ae6d7d04eecdbe364f99fd17e77bf7d64d0e4e4ee848b5958fb741798a28fb77993c3e70bd764bf451332f2787d0e75a086c8a9ee561a5cbd4df76643f1eac532aee27cd92fbd6a13bd6e1ddd590d99deb70fca18feea2ffd63a03efcdcef891bfd435df80cf4bc25e6327ac1ff522049bc78a3dd0588e385accdfb373f)
(pk 9 33 0x23c4e30de651b5d04364f1d77fda518c8675c351e25de9f3d3707827d72bd977136bf69d64643e8f4d01f3c5a4de73d0216bf5e6ef46a0ff505a8414137ccc25eca30f692eba70e992ee766d3bd5335d497fcdfa309faecd7569e7c8fc5cfc03da46ebf35a7e7fc22f5dbccb20c1d3e0fd2f8fd9f93dae1f0dbf1a5cf2feea3799f58bf3c7cdae5c2326ccbf3084e9f3d661232ee97de634bf840dfa5f0a8ec99762fbe04b09f5a3b379e2613f83dfa3d5be84e64e787ddf2662de7ba2f3c277e5e3aff3fabe3239ed620c4995b259bb7e8fdbd8196b5db75fabcf0d0de1c68132b1f6e358c36ea7c321d35a7cbdde1f13aea78d7ebaa099c14bc75de1adf43b80413d92ee18673eecdd5f8e9bec013d1b379afa39eb38a2fc4e12b25aed2697e7e8684a7d330ce9dd9bbec50b9f834d9bccdf0e8efb37e50a6c9a8f0d1b3f596464b49af59fc353673eea2d3cc767377c065a78ec8a77aff8590273c6cd1e348dbcfe497e7ac1eb77a874c9fce1fcae8fd3ebcf0faea5dc812ddcf628656c99c9edd47e19e9f19160b1a234da5f37dc2d839a707c2e4831957c284df79a5cb4cf729c64dfabb314eb71386a27fba225e45057adde372783e16bfc7)))))
(pk 0 0 0x0))))))
(br 170
(br 180
(br 120
(pk 9 27 0x13f53167a6ffbe887e999688c346495346e14cee386f7639fa16903be6999be329a531b90976f72d39e5de9fd67789a74d21dd75de5851af470df4af4772bfdd3785d7f968edbcf7691a774e79ba562690897d6093732c6fe9323498f1ca71a46ec0bbe2325268df957ac4dc73dc69bb2bbfc139918bd2f88658e42ec90a732d74cbe9379df6ec26f4a848e1956f4d32b96c6318e4bdcada214b993eee509f11b3af9e6cbf73d0748f1c7abb4a2f74994be32efcde5632fdc9608ef82bb51370ac4d7a10be2a614cce42377b92943eb1bc5dcf8f48072b2ddd4306e8e1aff2904f7a1c69bb278ee4e846a9e72e4aed2d35cac237e5920d8d2aa7d5fa1d2e0b64d6388948f886eec94bf5aed77b7830c9a26ddb4dec77b78beaa577392773cf4ba024f4be6f8ea896928ade964a1268dc9e971163a0949e8ac74b4c95f3a4ca4a37f9ee9b073775d9b3f5f9)
(br 114
(br 161
(pk 7 20 0x9338e2b50e03f1f90c13da2d3a19676f1685fb8671bead32b7cff74df8f733543abf26726663fdbcdc3b4a0b19476aac2ffbf5a9e99c2cfe0bf76d98494c0e326399d89d4f761320b26a1d044cc5093abfe925f3f89bc9beb423ba7bd17298dd5c9548ebe7c735509d3dc9667f411d5fa00bd4c215257f89bb5cfe6377bf2b)
(br 189
(pk 7 26 0x1768b86cc22b291f6a85c92701b5ce6db195de1960ba51dc347d01a7cc2f4a45b0e1b3addf07e89559c9f038ce32c6b5176973ac583e2b114f1efa89e6b13c6c8d7d51c1e3bd4c32bad19eb661c9ade4a3a707d54b51e4705bdc8cfca73cf14d87779f3d4460d53b534e57fd50c6b7a8d816eb07a2e57f5ce9aaf32d6015b33590c1fe1f9ea813ca84488ed7c7)
(br 196
(pk 8 33 0x5a034fffd6d86c4c46c6d779faba53e13613fbfe37f386609da32cb338c7eef34a7383e278e38f93a3387858dee4d92a865aeaa2d1ddee3a5a74866bea979fc06c51d9234428f1184e1b37cd7a23b4f8e96bddbccb8274a3a89f6f1910a040f0ce5718ed98865e212d1d168b71208ea00f98dfce2d0cd5f233e382c3327fa8e2f7628655458ed44bc4585e8c2252cfcb2cfa273a187fe7658d3ffa41087d69448ceacdf8bc0f8f35e1b0853effbea080fe5fb8b58cf7c0aa8a6de5932deee2f32ab79558c58420f98e66298debc356a75a0a2e4f5fad9b9d29eeaac2293d3ac33257bf9bb)
(pk 9 34 0xb3dae5a734f726b95ee91e263b249ddac53b25004f5324a6232788abe26824bbfab213448fcbe7d5422617baa9d0493fdf32ccb1289665d9ec50eeb8c2a77e69cf7f5bd8abea9f5127b42e9169d6a28f1185579ebdf3421f1d1105da8742e084f165996a395435965a82a213959908e00dfc5cf88c9fb230b79fe74c62b17e583a12bdb5cf4de7f76b1476df24e9f592c87c46af9e3ea0904fa89c2f3db7eab4c27a2d1976894791c2aaa67106cb262359087159c97ef12be6b3d5bba399d7ece442522317ee25b65b775e78a9cbbabe7a994be95d1e1de9537993ee33f3a459afae91c8ea6f855da412b7bb00f91788b6c463b0abb416cb1af2b3760b7f43bd2e707c1eef59130cb3afccb6132eec619f18555c4e7f3794a1325efc3acf8e5f98c2d2e25592d2b934e2ca7394eb2a8e9920afe008cbd3e385ba76f11bca843b091bcbfbe9692b84bb4e6031dbbe78d92c88e9cefa2b29a08e978f7145ee233a52044297c82f50f8ce7a8f5951160e1f233f0135bb23be943))))
(br 112
(br 72
(pk 7 19 0x321a13f57bb2add0cb782fc6223b0a90210e288de67ae5996c5139fc986ba493abe5d00dbebfc2a3b799eb96ca9ea466f3a717bf5f4f8ec2fbdd939277f8885446109926f08e5478e5bcc3213f496dbb6925)
(br 60
(pk 7 20 0x196976402d73fd25cac45cf3886bcd96138c3c5106f52f19654275b61c650bd6d39ea8157c17d20d7b88b14a15b5d33f3a77419f5079ae4de673ce2cb5e799d6d74842539bda4f55f918db3af5bfc1e165ff4976bc69f50916d82758ac6946376b86fbfef3d5e63b6584e22237bbd16cc74cbbaa61da5)
(br 42
(pk 7 19 0x39cf97e0acf81f83fa533c9ff7021d3801285962277fdca727cc825ba1acb197ba989a29ca14fc64bccff6d5f98c8c1e9fa1cce19da6daaf8c1c21002dd1a689b653a7d7846f72efa4ceaf91dba1cf2365af2be53824c86f3e832be6ccad8e7ee8d5e6cbf525)
(br 105
(pk 7 18 0x19dfe7da593b023663ff4ab68712bb493510cea2bdab6599ea090cb883f189fbdcba5ecabf86cc698ce793fd2c9c581aff56c5ba474276f3dc8c4b8b1beb784f33c09475109c7f6911967df25)
(br 101
(pk 0 0 0x0)
(br 69
(pk 6 22 0x1fe67e70d1157cba17ddf25b37a574cf7fa8855939c5965ffbb4aa9012301abd0d991dcf31bcd962c21f5)
(pk 9 29 0x41dfed80c2a97c4554ce716555f4cf73da58a4fafce23b26b148c711dadacb6d80c2bfe748a62e6880844e8718c95e7a5f2937855a596a2c57bbc6a63404fee37d44b88ba55f5307853dd9f3198af48e4c8fc6b849eb3e429725b1bd95f1a98c956c56d3ef940d5bd951bf2dfe1e14dbde399e39e9d42c90fc9c5b51a89a67a9a5dfe4774a4e018422e6be14e0fc3c7eea64fd017fbd43c6f07e085fede78fa72a8706afd7b14ca798d9d1160499df2af6473d2752fc1e7a4639ebdba12f8990a25b2756c695ece2e7cf8e7885270a643d32ee925b4ae9c67112de057b97aa67b2a20c8c67b698c49c0db61579b2d938b90139325c690d7c33891f58143978eada13a8bbecb0a9a5d2de08dce1a47438548596327149f56c27ee3251ab146fe928533d6df184611f483f0896211db4918f7239e0393a233f9eb5c242aa60f2165a89e6cb1d854fe2378fa4b6e2bd634ee8bf73ea837d47a8788444469f2637b2732aad94eaf865e91bfc610fa996648eb29cf8b30cf710b744d0046978d2e5384214e2f531735f0435f32413bf2325c47ea2ed4c88a2465132a5f14dd0008b90ea9af3e7c46aa6738b95111327697a8a73e971bd1ef607)))))))
(br 102
(br 113
(pk 8 18 0x9410d9065e195d84d551284a226473cd5377ac43de199e2ed07264a14fca49e5e79471de9eaa0f01c9916eec4df598c5864a7dae4739e12268ea9bcdf8de3b229cf4fd5b1ef7e4237684bbe29ed6d77372047a65fb928cf8455f210498c8f6d2ee08e674aabc21bf0efac3abf1327f55bbbf7213f5ce305a50c858dc4c8ebf0dfd71a9044c8ef586c9ebf27f5f2527f544732a143)
(br 185
(pk 7 25 0x2097a8bd2689b7e0fbd67ad9c3ad29ac361877e5fffb6c4d04539f3c92990a73f195340f9bbebb9e780e8a74aa7af5a846737136aafd44d2fe9cf6b3d4121a7cbca32c1da103a8d651a7da10fb96c619db3f278366e5098eecd70f)
(br 95
(pk 9 23 0x6767413ec1238ddac821e0b1b1d95499d6aa534123bd61d494769fd70cc3b2c07349e334bb4a63b2e80e9f99ca41e7326d11963fb4d1299344ce6500929499c680f1868ba8a1deb2c29bb907929ccebd701cd3de64e0583d34071f48635c6d1aa79fd99acbcd700246bfd1786dafa73bd55ae13af66b3b3f2a60dc00834867c6f2397800864e58cf8c4812d777f66874fc0f23e1d4b258a372925410f8ecd34348ef2b688ed25924b7e2ffc62f7786fb31bfac253c44d170dbd1bb2d8a795307bbe52ef21a1c1f7ac075990e7712d7aaa08afb58ed44bb91775a1d057e5fe5a79e5fa849fa3843eb1bbdf84ecb2846e551678bcfc776177ca8862f5d7982c87965fd6cab8a79b4aed334d10f4e78cf179ab61bfe95f139eb80234992fd28df5aeca9e287239b84d19d3c13c60b4d5d9ebddc36c363)
(pk 9 26 0xbb0a70aaf7bea68b17a8b48b25425dfac764bbdeb2ed36fc7ee44ee800827c82143398557ef2218d73cdd553b1e7b300091cd6d7166414e26908b07d177e150d3484fef76ef6b91d3f07bb4bf5d195dd09e7a18b1299b144373c436310c8ef469152fc69babc16ca9cff23b774ecf2794df7073430dbf78c6183d8a99bb5ba6722c6ef2f71dfaca233af3200e07d345cb92ff204f1768982d9505b786ef135e1cb676a0f1a5cf6e8d77ebda19ba7a47413215ca18dfae0f800b3904debf6305b744df3fd1ba87d0a89a11b0cc1284cef189a42409bb7e538f33f03f5c74cebf5e0b2ffc90c67d75f17bd77ac39513d1e3a15b32c92cdfd0786e4be2497f7464bd67ae350eac9338f5675f06eeb2cd06ed4cca3b44ce3e46f8b05f8cbf733cdec4fc506d4c3d0f0d6bb9253183b74ddcc8eb1481212f2fc2c0e2b901d442afeee40a187f35b929a4f3c34213a537b93f4714eec8607e26b780ed201cfe990a9f74dde48e3e4d3f8c1e39f7e0046dbfe88682732731d8e21a87169f228cfefc69f778e3e7c7bb786f3a4f20cc96d376583cf76927cec1dce6fcd0bc7ba2ff75da73078d33e5f9d2797c7a5))))
(br 105
(pk 9 31 0xc72b01daeddc9e5e8f5356dfd5a93504c615fa8ce111acacce3e9d7ac7ab50c5e2543329eb21ee8562718fc62f6e969a4842b6e8b0f7f512a1a0a5d8edd739d27a3c1e32af61f25c223d4367078b33dd8daf54d0ee9ba2c15eb9d6826b34bd6653bef70b15bd637ee844350784e695a18fd4860f2d0b19ccabd87c7b9d6eb424a6909d2bf9af82b43a21335bd67aaaf22b5125078591956c8f5412ee4cf716bd9bc5b6be6b204ded727a3abdaf17d103578dec944ad1c18dbc422d2e3a6b159ee4f00135a5707c816ee7b8acd695c6e0fb5cb779710fa82731bb5ee39a05815139ed21598f4e21a981f159cf29bdc8c8d451881b687d2bb426b6eaf01ccbb4edd284ad1e13b43e449ee1d62bf5123192f3f4cc95e49a743aa421b788dae5dc2747af0e99d54979c5e1e7b928ac885ec7433c7eaf2aa3735bd18e091fba37bd485be04fee000b75a41abfaf73dfd58e164297799f)
(br 96
(br 189
(pk 7 19 0x1762235bd712a958a675eb93e0713e2d3cbb5217729d1ef3fa6f186d7870af2c44b0f9afeb1df558d8e3d269cf186d701c36c77f94d9c670f27c561b7adcfba714d7ab2d9009ac36f2c02f300fa13421f14c07d38a76d47829d352ba5f4fd4240b74afcf89)
(br 161
(pk 7 18 0xd081f8fcef77e84ca7aaa5bf94d083e6f065af8b731bce3ee13438b245a4e79af096c973dcfa1132d29ac33d1b37bab9049dc45626650cf083711c6be422ec78ce5eff5f90294798f13253f287cae67c16aee40b88ad551f92bddbe0b142b43b1feb)
(br 182
(pk 7 22 0x2fcbce61da3df5fb9132d178e9bc2cb0c5cebaef5598d4b6decbd83bb77e1f8a73f211bc2fdc4d5084ca58ecb37bfc23cea31e10a78bffcbde0d0a7213de3c1765a70077e0b61738c749ef52ff1d1ce9cd7b5a9d6ddca128c35fecb738ec1eef47727b5c4d5b4a378debd8c7f9d67)
(pk 9 26 0x56278eb17dc13f75dda105bf9e792377635a225ff885e60f90227911693e1a9a129ebb7764e10db471f201cb8771c77d0fdf97edf1e5758ebd91fccf3f731d8c210f03c5af58e4ea528269238d213939bdae00c4b275d2f1ee29fe01b39d175021d0c6f569799c88ba1f01f5d21cb9f84425d3cbc757e0fe5b422ee63b4eb84d7e5ece43f11a7d7b18c07f7aecf2393d1d1f5aecb2ff707cd7d08b3ff6f13f06a99eaf8a70f90242118423a9c6e24f1dcdf85de2f76342b50207d91dadade378eff942e7438cba26409683556c5de5d8c77b89ebcc233a265a5fee15fd0b8a5773cf70fd6d6c1d93bdde53e631264e12bb6b90a162bee52eb6b5c9758c81cb0fb96f57c6ef5f5dd6d2057b798e2d2df3774b87c0d9b19439556c19a02ad9d92bb93a8e89a571c65c16c9ca15b56a72981d50044ebe0b2107c63c54f90238b7c2118f2d68d2d0f929fbea685d5912471d3fa574beed0d0ba9a9f888ba77fccbdb13596b44d1c72c997e4fc75a5544c8e7a46399e63ad21f5e969df59c4c26ff22e241f4be421dfdca1cf27b9610fddf6ec5e8f38e3c3d07c1f3f73807b3916eaa5719fcdbd6cd651ee74d1e93196df7e0b554f83e7f2e902bda2e2b27dda5))))
(br 84
(pk 9 31 0xdffc03a84df31d69ff7b83704bc4f4392f7f57ea6475ec582f14a127c5303a8b9fb885e2fd49f3cc5afe5f3fc5403acf933dd2f9a47417915a7fc2e0091d5b11aa39688af623f53d455de0ff5833bd53e75e64c2cf5470a8df1c299f94075739f711cf9e79ca5e572c547ef57ac2bba2c8b324b27afacb4e22396146a66f5edeedd0791dcf12ffa81d40fc1eb686f8e7a8b79b7cbd81a24b42c0fddf53fceb0e4342e7c123af1134f79f09a0596fe9e20fce4e29ea26cfbfd2ecb379cf03ada7f9ef7f8e7b8e7cfc013b74e1f392712b94cc6ec55af709204fe3b5ed4c2a0750cae7a5f07d3eaf88bfa37bffd4cb7b97ea678dc4f6c8298bf5db4afbd4f5d94ba7c6e7a4c37eea7dfd0f1bc772f5916ecb922c1f2c89a5ecf4fa576297e5ed083eb69270aa7d0222bd823ebf54d18ae2970b6f86514e7c4087c444db2b6978595bf59653e0fafa7afdc2a7adcf6909bdd96ca93c6ef59bc2a1673cbc471ca7)
(br 176
(pk 5 22 0x37fca532fa9fb74e6263072eee2139be572b3d5f77273c0f8015eceddddea69)
(pk 9 31 0x32738a687b1416f178d2e4beb921529c35004cb409961f2c91bccdf0749ad48ebbf583465a98b0aaf0ea009e93d0e15338dcd2472fc7181f587aefd4da4f5a842d8e6777976c629e583c0f7a0d3776a50ad1e719f825634d285aeddcce8f37c5a16673c72c4a5ec2dae672397d6ee2369f59926582de3f589a7e1d690973cbf0e933d552d59379775f0a716edad86f1926532b960028f799421525401dd03e14ddca3dbb8af9bb889438e29e07d48a7dec72f3ceda262a83ede740f92eea7bf0f19fa38a7aaa69983f6d60100103f186373c58e0f4380e4f77b5c4c76adade742f6d6474fc9e0f39f9cb48aa20ca7b689ac93cd423591c749e0ee563cd3bb88f5bf58758483daef5cfc6e0c1c87bb01c9e47bf11c6c50de7af6836d2ee561355494348eed63978e8adbde954947147a84bf77c80ee589d655425de78b6c8e56ad8562cbbbc64d1bc822ddeecc1f3d6baf665a6b6d9556c263713b186e69f30a81b33a3707e5c1e16941d5faf64d97f207de64bbbea1365c690b11a7eb276a578ce7b1b771bdc54b47e088b6a5d54ead9b24274d39e6492e2a77886f618875f54fd8dbbe5b74a7fd)))))))))
(br 120
(br 186
(pk 9 29 0x34878de07bf3d0eed51f328cb857fc0f4ea7a5f945a4687428a3e79619443dd5a6eb9e1a4435fe63a7a4637afc75b6cb4fc88c9686d780cba599d6821a3a4f0576a6792773bbc32d13387488ca7711faca201e863be6465e97cfe6ead6581ee781e65a13d408debf0527ad4fe49c469734a51ffe61b96bf9935977e47febc71790cd3f59686d545e244321f9e4f8df82ffc7cd7fdf4f333053f72bf0952c14f2f89cf191cfe73b9a6e504cb93bb6fbcb4f2f5afe8bc6dc9eb8720a91b97a4b640f553e278f156adb250d179befcd08d8e5ef17c388c9e0a06d33c3d0e5ff7886f8a5cad49388c48bc88ce1b8cd57a6e8888ce8b29dddedd67f58d75e593f3c6df89fb4cee59f22ff58d21a75fe5f9187429ed1374de0a3a238fd203d54ba976f591111b4cdd125fd10d0488c280d0e0ffe5df689d0f59c752bd63dc72b)
(br 216
(br 152
(pk 7 24 0x1f1f74377d06a55eddc0fc74d69d3377a7e1a6fe5d5634c469abdbb58e9e129a4f8bb4b5a69acb3394a84ddd646cef8719d04c895e91c134e5221b1f53339e4a9fcd6bc1f0f73f4393c654bb77285567407a5196cf05fe1b3d34cc98e447b56b5278688c8e6e191bd0e9dc4632374bb5c3c4904efa8637bb)
(br 102
(pk 8 26 0x524f2be95de43cb245f9a47d55936ca961520c5feba57f9648abe548dfb6348df4c8a6b054d0dda1052ee8ba79e12699947c67e97d9a0d4705b435e2f058717aabd1653cf05b4ae7ace5ee139be1a325e325cb05f03d46ca1c13bc7967b043df2694ee4709218694bc664692a9e90d3416f74693a197f8df7e0b8e3486c51dd9e89ade4ee391fe366ee79e5d8517b5cc99a3a958e44c52ed44e6dec723)
(pk 9 31 0x2190c3cba871d5593cfdcaf17da8cf044352057cc4e73ff6bb14ffc73f9e64b91ca49eb51d33827a2ed6383cb3a6151f8ca0dfcdee9fb39690146f7b69814d29a37b7c3bbb9e74b1e72f3373cf95fc9e666af438ea0ed9e568433797c1ba187b28938d7a1908a77b84243592c7509a86de7be28878e4be048ce799a3663d92a7c50ebb794a59cb13be3991be79b2dbc9774f223256d9cf5921b2de888bd04fe52d76d83c2757d2f8bc3bb62fbb23904bc7253fe87658478a11ad39e79abef76ba775f915057b279a5a60f1a7e6bb4bbb4b4649b91cf3a21bc3f925f7fee846f37a2f7fe386e9464f734fe5da7332e1cbf7c4fe5fa525c443cf3231f1327a12e6e52ce4d3dc73fc6775bff880dda424b6edae729cdde70fcf8a68e8f8af2d51e5706e695ec0ad4a10e4e54bafcb377a65edcf3c87c57a1a5f4e25529a64797c5f0e79250850de7962571baf14ed3b2d3f2573a68448f64a874b990ee3843ee1f)))
(br 204
(pk 9 27 0x2258a4b347cba4461559e087969e5b62310bd19165a628e88a7d672ad48e1a2b27ba5de9dc77cb6c4667192d69091be8e97ad04743ebaefa1af70869a36f4da7111d2791fa44305591ad2c0887960746ffc1b1a97d33c954eef7364b2e4b044b43f59b25a7194ff6fa67a5f5a23b6c34b5813a72d259e38a799ec5da960596b52392af31273e8e522bd905ff4b513a4b6773a5e9967f799d0a845646f918ad2473a447fc7554b443cb1ed8cf2bb096048e3a5a04d2c2b2df11674d54e9123a57df1496d38a565b24df1ec4363322d23974bb23d2c4363291be88eb159c9e9e73bb6c8d781941579ea7767791188aed28a307914adf9a6f7590c6cd44ef97698e9ff767c534e78bccdbdc1035342ea6ffa5f39e4226b6cf88a72852fba4c7811a46922a5800bbe9b74533372b54b8e463ab3dc952e9e3783d9c6927e44652d239f155aece7f072ecac2f43454392ef707868007a53310e5f03e89281bbb6f81e21decac21959799c9ae9039770e37946675ed3b8fa44284422a26f84e97dde8b8fa99ba428e9291c1ed3f37e3fd0579482ad4469713bad6fc143c86870d93dda3a257a47c7)
(br 198
(pk 9 26 0x12a0f3ff1c59079bc6329c06ed10a683d6aef27b1d350444bdfb90014cffc6959d736d6a1efcbf10be203ebcc8e93e2bd8f8a3a76caf99dd17b1dcf3dc4d31e688d2e50e37be24f05113f9cf4a17e31b4f4a6a4b39e39e06cd1a48432bfb74c90847b2592b4e5c5e473ac13fe4cf0a28ffb771b2891778bad73daa2c9bc1288f9f5f111af70357b9e6e97991fe729eaf4bef5bbe50b772cddea598dda475d919fe940ef2e4b9a4ac07d5f62a5f6e885786cdd7c5ee9715ad03c440f1bfdd353f03ce7ba7fae929764f5e2f4706cbdba8a31914654b8ad2583b942dd11d308c3df8073d6e91f1d0cff190dd3334829bee90abcced332b9479cffc70d1cfe6871939e052b74a666fe9c0f90d2b911bcbc34b4141f5fb9d2fa65d8d24d4cdbbcae7a47229af3b85fafa63a57a1cceed7252592a473212a87a71fcac5d8d113d1997b22fdba9737f5d28ddd33a7d4e0f8d99befc5331582db1d4b116739521dae62aff5f9)
(pk 8 28 0x1ba0caf73eb6dbcdd372fec8dea494bf9dc3da7684dd82c524e6843e45120f3e2a20a0949c6fe0e8252d7016776700f8af58291b6f4771b9274382ee82b54949dc8b7ebce737afd0e0b8e0de86c53e25d45daebc95d2c08c8bd6aa8ad05eb2963918e99dd3307d0ef5b19e50e432cd816dad41b4d62a5c9e5be0781da73c9b8c94b424a2b419707b5abf639356792829e72c642554cedd496740d7caa350388da7d0b343607db949634207434773341f95f7c412233708f1c51acf075eed4703e1b107c9bc56d3f072d439e7d63738383e634d34282618974a8ddb91bcfe5a52998acc682cb7c4aa5f997740ddf919652dd8327c55565ee8ee07ebc9a50a962b12f765f7e5fa1cbc9bc1c976f03e364a52d8c6ec70791)))))
(br 114
(br 186
(br 112
(pk 7 19 0x27dea082bcd1f83dfe3a00ccd535efd6adb05957bc95fe737f4157e15d6a5d1d972fc883fbd6ba577f9c0d177669933d4ec01eb84a8b051d738f97365c939482ffc64764b93111929f6dd1)
(br 172
(pk 7 14 0x629297eaa832fc26da195e9bb8e4fb98aa466e3780f4416aa0f7590e4a52d31d1b825a7e0aeb237411366b4e881fba0259dc732050a5d3a0503132d4fd7e870d113d514336dee0b0ac76e87cbeef177d2a8c9371e2e221d9cb)
(pk 9 31 0x5add1352c123cb16eec80dde264be9b1c74b2f4165543639ebc9eeaa4c7646590502dfbc89c59639b90c766517781a225fcb1f9cbb4add39f99bb3e26bdc89447722301df88dcfa3b77b5fdc3b0f405a64059de3113986e1364aa0607f3b1c37590d7a17fba02ff1d80e9a2e80ce6c73f86934e8af8d1d05a3e65ade6ba97960d2689eab16da9649fc062de4e60b7a7fc5dde3d672ac275cef4acd084e8b3fe125d8dbf17849ccb406db3fb5d1777e045ec48ea0a2eb2bb3ad9af2bfa200d9f1c0bc0a0bbd7e224a0566ff8794443220b1d7cacd251ee383c16272cf7087feb495967ca166f136af75c4640bd70cc11de734fc64d6df441b963d6ba9087beff289327ef30e590f0ca79fe1a3219f224165e2f4343bbc463e8f43d8177ea835fe49c9e17c1a437636c48515f16f2cb0be4fc5289d0f7c9d9960b7e2f791dee85d670bc70bc336446efd505638df760f5a9fc7f163adb5fa5e9)))
(br 216
(br 153
(pk 8 22 0x7b2c0956b66f10c5a7c3f90a797e0b6a269d8362451f3ce37954284800a66743f8555b4222b20f82d3568efa2db50a82bc2f6f02d910d7f2e00299e580d87d356a873caf1f4348e4f135682b9d487d03486cd1174850291dc416006be110d84ae954fe1338df8812e2e0fd2c26b2efcde13b6557393e1c94addd05b08446ec63c8dc2d9a9f20cbea86a1d7ec093d963a616ead5b67f73a5)
(br 157
(pk 7 27 0x343e46fae21019cd4b62964b50deabf1198cc31fba4cea30ce659237e20fafc9e5905431781c0a24d7a26bf07086bc72630bdbc46a26538cbf6119458c2a4a13dd9a3ae71dbcdd212150daff744c0b2eed)
(pk 9 31 0xdca10e50415de4b8b1b966db3fba56a240baaff6dee9ba4cd66ec13d58ca5641655b2ff13ef2acf9560bef5943829df04a4abba9f4310117441b1bf9374c6943c7fbdc71b2f189b5cb344ef63250f0e5a66ea692773df89f0cd5090ae6984d9374254257ed5560a1e554fe687d7e528435a1319ad9a4d41299762af61f5278ee65b74769f37893854071c559ee13dea2832e520a9e4fb74d6f180c346b4d5b5a124e97593193c37a689b358a456857b4f82b77bcdd377904e98afeea927cf1eeb35e5960b61a49cc72fad21c88c7977e263996db2ce2e937afc2555da5a9f308898ce8141624baed358c7640b7e09a2529f9648c8723a460538bcd5b2c920df88dc2b872199cca2528b8dce682118b5f904420a4a05bf0dd5c904431f94d90ddef962f62c1bc1a211fb8fabf37b839945faebdc8817774cd625aa05aaf749a29cb7f9c58a1af243018e3b607c8acafcafb1ad0cb0852b46f32e95b5e45bfe730ca53453ec75f9461772c51b0828cc119cde94a20a324665904cd53a2d1cbfe8bacbc60ae062ddb0dd8c4af)))
(br 210
(br 153
(pk 7 18 0xcbedff309bce2151fc682a7b2f1da02aa1ee7b6ea7c64d54a4f886c848b45f3e3f891f5013c47b55162d26984140773a888a90ed8f0b23afd3ea27f1585738bc26c81548788d9fd456a9f4966e1bedaee9656f90648b63)
(br 165
(pk 8 26 0x4f868e877456d3c41e5a47288346cbd4b27cecb41a746b4ea7891c3c4df422f40d6c06afe93215b4de9213a4972cd76592757cbc44463b0dec8e964c9c4e921821365968453e6f2543118ee5f0a305548baf371bce8f7e62d6328ba5ee4094ac8c97925b255be2f559f2192592da047b6e481c627fa56421f71d2bcc84968f75f3a5eef23da3a8d399788e9329d41226af339ae4d57cc52d797c2cb72e92396a1b4e0bfe4ec91edc45a554d510f0bbd3962f0669ac62ca2123a560912af38a0a89f2b2c9d4a5b788b090e5e22e498c6b4d18f2c7361186238cc5a4ded0cb044d193a37acb9237aa2565ac91c98267c124630edfa8643a324f1c520dde2db799d3533158ca325be7179b6c5a175f74b9243932ac1dd)
(pk 8 27 0x7ab5ee86899ba875a55673746ceb2ac12e9856d1afbaff0d9d67ca82b6b9efc7f3a4a3d4dd436f26b1495a7411dcb24e5fbd6c9966121a66b6b1b4213f54243cdc16460db7497bf33ac9346e1ad3a0a7c071d250a55521ba2e4a6eacff965ca3acca6869638aced89aa41bad10265d710c14359c5a68549d19cb214435b6d1d60f6bb149a38f9a2358dc9a26ad631bbee3355041d05a2aa320f0cd648c43c5c9b7ebc43d16b98d38c4cc22b001186fdea4aed22178ddceffdd13f0e0f659480c98ed6d5fa5c462263c702cd0bdcc9a135851ada1a2759ba8a1974db5961192a6e5b6fc15d7ef5615eed1318da111ada74f7051b94a0a5cb87e6c97073346f6d6ee0ee50af64569cc22b03807974e347)))
(br 204
(pk 8 22 0x8a899cd64f555a9684844f2debc74f9b237dd88c720f0d8d65937af1d7a69708d8c87b50dfa115ad51cab7649649cb35f11c111de57663c08de944a2d2916645e444fc7372cd5114be3b73ad546ec4cce5aef6984ba437daa3cf28fa58dcd5338bb45b622912d5e0b69878478e146ee2d84278569c0f5e231087ff73d96b9c0a452e45e7f594383e88159ca26563df9044ba78b03d2ed088c421baa0f8a504e8774c142333816aaf178977a4f163d4772f231da2339e82ea8e97b08a49e0f4960fb020ad313fcfc81a6379bc6efabc8efde261b1ebcd53bd28bc296d917b4c0fd1108bcdd560a0f30b1c88b2bc16fccb11b34fe37d2b6c2a1aff01caa7416c67bdf985ce2fc07f3b21baaf9029d8df5fadbb4d)
(br 96
(pk 8 22 0xd71abc1eddc761e90f782c424b545e237677d265d9ead4127d3cefb7e339a7125519833d71789bdfa63d1ab50d834f61c16555ec656da64c7a2f23471ef396a1b23dd87f15d7d00444df64e92ce64738ad166a210bd2397aadce0f826e128f4b296e245257b9693579d2df114bbbc1f4244f47a595b4d11bb1791d675cbb039a701dae1b01b4c8ebf591195876ad9efa64ab52977e4d77a088879dea23fdde68172e4501fa6158fc4c353e0dbb2c9f50eaf91d452f9fc464b0a3d2f5f9371c1e8b417248e2b5afbb6c2aff27c9f6ba6ad1685b099db1dce4fa5dd)
(br 72
(pk 7 20 0x173e6f6e89b54159a16bd5e0c8dcba0376b4ef528661c4bce0bbb095352e034f93eb6fcaa17de178b4706ba4c2bbc520b74ec4d13cc8cebc8e3b2d5fb18e22fbf120ed748f38f6868e22d2b969ee4fc99baede438d7fb6c63731309a52ac9e133e0a2f2bfaedb25dd12f7896fc0b2e66919ae5e8e0b5fe397e16dd09f312f9f5)
(pk 9 38 0x13d9a56c1fa8a1c6366475204bb83c63c71ae64e4ebf69a0083e9a97c14b9d4954cc96c6fd38af94e3255b4ff8cef89c3253fee3187717849688d641e972be31bd639eebcbf4d2754be0f984f7262fdb12a1dd2e0b33fd4e963bd65700fc566178c9a0efebe61bea829dbc5a0091c242561bf63b881585f53072be2695ff50a84f33da7137c62d716d8fe4de60efba57cc38a2c83331deaded393a8c69579813a691c25a75d82afda764813cc3bbb92bea14be077971199e30752c8a9f3d7c72581584816ed2fba4a12fadb009f3c453e57d344d260ee72961a57130abb41dc977667857a692c4af33d25c79bfc8de0a3a5bc07ebb26d7c4c0b68e57f4fc97e79f94389a89eba457a713cf3073a59a6f17aed28483e92e7c0f55399eb34bc4dae57c9667ee95f749292597bd0771ee698cc9ba325f8e5fb08ed12554a2fb2ff2af91e930cbcad63fad5398a479fd8a1ab3762784db226235f84eb9152e1bcfb4c61bb164f82d787c224f8d78c1f198702cf5343c4d59190bf77988e06e3578b553cf75b63b296b52e3f8933444772ffa84d16f520c44fe0517a6b35bb84ebf1a591533499cc8a9f3cf74664b21)))))))
(br 186
(br 102
(br 113
(pk 8 27 0x10af52c6186c4407779cc9e5f87bb5fe3b5505974481426d4d35fa1821f32e843b776179093c76aaef59277b39526d9ee513dc669f79ed8724a2faa9f8b2ac7c66a04760a866bfac72aadb30883e960bb5176ecb555ef9554bb5bc6f219488755da743b2e9af45e9eb3d218729f9029f01d3bbc8e931ccdba262931d9e8496d6bc7ca58400e77dca30daf60f1b9e9793c6ee83ee0f5ec4414beff1c7e79cf2616b20f1d9e9784aa99)
(br 185
(pk 7 19 0x21ddaffd673778725dc7955e954cb6cbf3d263ae7c717ac28361e4789cee07286ce2fc9e39563e34b4cf4e6ef6383d3bad5b694bf3d1e8c33486dfe4adb2f7289b76972615a949d)
(br 95
(pk 8 21 0xa20f411d97eb8f2def3aa5928f6d8989df5d548235a4f216861dfb6829b7e2fd355528255453e3bb12a960cf79bc90cd21b43b6ca5dc4b04f7aec29e36b97aafac34b2aa29adb5fbcc6f1af5aecbcf186a3f145e865fbc673dd98fa139a5fb93146909dea4f193d30d24c6930d4424c97e52bb6dbcc863b1334e5f07791d964bbea5a3c0f36d7b48be089a7c7a860fbe7d67b90c95798984e7afc9ee99b66489b7e4fb6c28d2dbbb28bbc14361d89cb1bd2886653cf)
(br 176
(pk 8 20 0x3c1fd00e3cbe4e7e43ddc24f469db1feecbc4ffdce78b1cf334c1e008274257e8883687c81aff19feeedb401515a9c87e3c8bee68ca8c7e6c9586a5af6ee4338424fdc6545e63c2603a908c9299d7e21d12675f2f7d00a961382f8cc79e3586af8d21249daebd83ba66afccf2b9f74097e2679ee422737b48ec331f250b27fe5e323d0c6c947c8fd169c2c86811e37722140125d0ba9cdb3f8ce44ffd2561)
(pk 9 25 0x2ee8a3e4a16187bafca5981ddfce5339cdde19e3f1ca2861d51f58db3b6cc25bf39578bd7659b42ef52628c329aa556dbd2890c48257177eda3e433d6994aa8790e69bd66186da1296e8e9b6bcf7c5790d3438e28f7bd1d843691528c7c16f74a251875463fb83c16e2e63d321ed559eb93b868f4aa4df701d769dc12346b89431345cad45894e85413fe73174ce76db23e3b6daec25a4db17c77891d793faab9e1ea4e64671d6ee3821f7849bea7709d1ecd0ab6c6477ae3d5e2f3abba23d24e1b6289b02737ad9aed10a0085e7bbac73759c341a7a7464b6c9429ab76250c9733f9bdbbe98dd16f5bcacdbc939c4369fa1d76e4978ea3e1ab6bbeed5a89f72abbde336da56cd8e09c68e9fd9a01c9b9e166cefcf2ec4843950e9326b773bc3deb9dc178b73c2464884cec204e49c4a61d534bfc3430c4b1d3b97991fe2c3962bd6c71905b48be1a4ea773cff86ee0e67161dbb0e63ad286277d75b32faefb2a13bcceb35bc8e8909991a4dec27b94bb4fe823af226db7a0b5da0b15f9e7a5d0ce3f46be65)))))
(br 96
(br 172
(pk 8 24 0xd09de1e24a4d2339ba2d6cc4f5c461ba79e3db29734c6e0635dd9763d030386eef2cde56adb2e910d81e5a0386c061ca0ac88dde22d35b6fcdb876844a5db6825d25291c45b5dbacd2eefc65549ffa86cce87130a349bda68ee9f86dae328713338d1ceb7d627c5ad376096b66736292aa86d7e6712eeb5c4ca5eb193a4f96b3f3ac6e038161505171774ec51861cddbd63ad3fae05a5b6c3ad74152113ad9c1e5b477bceccd266e8449ed1)
(br 182
(pk 6 20 0x1b6b5479c61a09ca2d528ee4f3146fbb3a2fd72f63735fa8bc583b463c3a7596ad9915ae8f1b0e9312ad39adf8a96b6af6455ff79de1e34fbc360f5b59c6f0c3bbdd)
(br 105
(pk 0 0 0x0)
(br 52
(pk 8 19 0xbb44ff47de448267121792e8b72de92fc38513aee4285da24b89bf3d48d3e8fb2c4bc8986f3f235bf6ee8f110f0f567cd2865b8cba2e05fdc8426e11e692e951e099f12cbeddeec692c97b69376b9629744c6f4ba60d102462697c9474bf8f6986cf349a69b5cd3125e5dce3553bedf97639478ba375147853367e263a7a10725a5f36e43379dbd1f927132ddd1c4d2f2753b34caeea00935259035f)
(br 42
(pk 7 22 0x2305339a5bcbaef096e8686fd34960a9fb759008b65fb89842b5a1738bbd0d7c79fbb74ba26e72d57de83a4680bfc1aa4b3c4230a8f63a8a768478aeb2cb44d5fa22d0e489eb2f8d09283ab4e69c5cf9cf)
(br 92
(pk 8 27 0x19d96223d12bf21257b98b44095febb7a1ca2ff13254f846f4427451123a4f33afd96d70dc35691eb5c75780ea4bddb2d7eef0bf97fa6e5ef7412943928999c757ee79eb0dded76eed721b334d15ec44fa17a68724afe82742261f6899daeef8d4a591aa6bb37f53e9f8dfbb9a43c1dd0b772fdd0dff944daf89a746f5d628de457b34806a6e25e61a670e4374fddb2d0e265d342375ede8befc845d919e93d3ebd8de6fee3dddc26e85bbee92e97f1044b5abc36974393cd922d7a253a5dabed23d053725daf7eab25ef60f25c4b75b92ed9665bd2fdbc37a29f2899c4d3fae14ed210878751f0a13dd8f)
(pk 8 28 0xa22f3ba136d4b7ee6ec6ebc89983a1c6221e09b680d77528fcbdf46eff130d69878fa8fa093d1710836bdf8a3c3989519734c37516f05131188517ef08e5f00fd3395344cab4cf1333a3dde6e97db738ef64a07c38056f3e97dd8550a5ee701d900b5c8cb76414d20fe24f6b99c4cbdc3bbc729f88fef65fba3a1a4ddee4a216e9744f34a237136edba1a9713c52ec8f99ae225226034f88cf2ef1086d0e3aa2234e37689f985a26aa17c9a199bc5cf2ba0f02deebd01fe67a26629e6a82a8b6d1f7f89969b9d92c751108ae92e3b4af7cb)))))))
(br 84
(br 112
(pk 7 27 0xd739eb566bddba3a13bccf5af8351a6bb49c5b6408edcef71d798cefe150fe65ff54e7994e74ea37e287498ce445edb13bf17840b9f7e4be4cf4278a466b852bc68bf6cd732f31349c67092f11f7cd7335cf05438698a4c74ddeecbe7c697f9fc2a32c50c31a87112fd9c074ee3a5d1e9397)
(pk 9 32 0x3fcb9ee460f39b2acb2679cae4f25fbc6e238e79ee9bcc79f2bf556427b6124f967cdb7fe6eb9e5ad31e6b37ef71ba7d96ab7608dbbe6f4125aaadd33afd8abc107557e4c35fe7e224e65ec71d204dcbdfd47ba1d7eef6bb4cb217269553a5ddec5725da9aef88c6f2911a7e1efff31bf1c1af4232634a7563a8a72e8b235fe34ed85f5d91de5c9e263dca93a96ad478fbb1cdc5ec8dcf0cbba4be73d672c49c46810d9cf8b0b2d2e78f3feec25ae7f6d8367c76037b9fd27c287f07a6bbefd7b6d9ae6e4f5943b2c98efa0b7e225d7b8dc461a03293f89b5d689a2365828ddde22bdacb6dffea05cfa8df96f42d6909e3eeb14d0809d71a6b4107bd5ab6cb32e13deb2a0a69263381e27fc9dcbd2f7e870dcfcbee870be4f7fe392eff292d4dc034f3fdd8f13dc40896fcb13ffecbdd16e232595da969dcb67bab513d48378e639868f2770f2ef9cd3ef0461e3ad36e859304c597b5c3b8e5b46c5e5365ceef4ee6523b8e8dc3abc88519357a1df8b35bbad4a54b4cd8febeb))
(br 112
(pk 7 26 0xb3bef136ccb967125525b788b9de3089923b4cf07f4587cb88b74651db14a011d5573b9e05945bc811a52aca81fbd40c6834db6f15068ec3874457806db49cf53232e5d8af56e9304efd5544a31f23092c649c465db73d961a552376044b16357ec57a84e1977d258ebd6bf553aed75bd9578c649cc4dfccd4b9bbd178cbe7cd31185474250ebb2f6ea3e6ff3)
(br 172
(pk 8 23 0x129cfbb796e99206a60e192bb864c9611d4c9caa3e09dc4cd69d7c324761c0eef34471f313413792aa84e69206eda632f5896fc6bd77784899ae1e3f91fa357987bd7bb33c0f4cf02dda90e9bb3e230b4be38378e474355f321b2351666f2ef3377dd0ca8c6fdb35e7e6ea952cddcb7a133776c45e6b223374dcfc4d932e186a4dd090a4bd2c7733f129e6eda6eb2efd6f1059f2da9614ce5489775946d57ef59d1d6ce4bbd16afed65ded874986cf5f79ebd314414ec7707836ef34836fc483acf8f6d)
(br 182
(pk 8 28 0x2c35b41dd96166f0644cec78e5d335c469382ec968f34489fcc78728daaa8b31ed367278284d7e1e51db0de236d526b8e94af1bd6a2786b48d36cc1dde365dd964a49ed72f11d2c6f39e11bc5a6b6692c335f2793b8ca3a4c26feb552c4a3a4417640a1e6b8ec38176cc711526994af1bca5b6552f0ac093c76ed0ea478bc999d4fc8af149673c307f184b5faa708cc917860f1e45760dad9a3f03f183bbcae4cbd35adb4c75d97a908f3432aa89b1d7e234b4082673c1dc96679e25537c7bc6327744cf1a52eda1d2f62bbc9ed72cc7f92d77492f9ce60d8f8745fa6bb2334f6cbf591516d92e3505c0124bf19ae3a6eaf5d93cddaa94235d83de36054555bb9a4cf1a4e846f2a5df9456a675b3d36e93f3)
(pk 9 25 0xbf32a788d17a51ec763a8faa9763abf8f2aafc8c4f6b9ae6e77279b54786e943a44789ce8f0d8494db67e23e7704af7a61ebfbf9fdd80ed747c6e4fea84849ec8b0d177804d92f17f57b973c8e8f699eefb2a8d5b66f698544478bcd9a227e75f893c6e2223c76978c17f763a77e3b4a54383cf5442581cd34d3bb1538d1abb59aa2408ce667b35472a079ec9fbc4992e3a156693c16e7553c4071d79bb512f296971b7a897bc249dc461e2c9f498258fae22143be3f11ef1f2def189ee82a79732f7706af527b2a379799c9ea594afd172c91d3075d824743b9fd7992e044c8f93c29cfc700cb81fa7c6f99e32c4e3b61b2af51e213c6a26dd9022c32eeafb2af56584ede409b377203b84f804f9ed75ec0fc4d954ff390eabebd978a27556ce57b72d8497b7902dc873c051d30763964cbe0102c7ebd9f3dbb954e9a9f8de0fc1dc78c5c1d465eb9e2f3113fa7ca7c660113b9021f6ec2ccf8f032c792b777f667b920ee73d956582778eeb88c919)))))))
(br 102
(br 198
(br 113
(pk 7 24 0x89eb63bf136a8372198581252ee99af5d6a0b32051221ffb1d78ec4ddaef12bb45cbb5058eaaa4a157f8ed34efef9aeaa63b24f0dc95fe3b412f7317bbfd62043b502250c84a2aac23089b3b9335f1c5e64173e1e10bc6d763acf7f8ede69f7689a3831a68b1119410dc1f453e4ac73097bd179641355fe3b253d6c686c0824bed4b3b661bb)
(br 185
(pk 7 26 0xd35e829dd6a8f10d29eb63768d21e3b0d34407ff0974cd38f318e4b535cfca30e0d616d81e4c0a9e219909abf1c5e6e517a1bf78157e7a0fbd687278c3ded707b393baedde1a3b1b9ec7cb68eb594d0fb04d259bb35c299cb2bbbf0846dfe260f77d5)
(br 176
(pk 8 23 0x9e125e22c7c963e771a24ce649b2bb390ce68f31ee21657c9de3d9a432627e4e73cc210d5f8f250b0c9307739e8115b8f2552c27309cf0b97c52f352a2f289032b93fcd13f4373c29d876cddd7edf23db65e0eea58c99cc26f89fb98ebf2ea96091313bdcbc942d93f8c73ce206688483ad539be614b97f40080f4177a2e3b06a389bfed2b2873d76898a589c783e861a5344d5da05de4f7f869cfbf0b2123d7e1baeed9a963085b757e03a0a1d764f7f6690e4c002f5b7a7)
(br 179
(pk 0 0 0x0)
(br 221
(pk 9 27 0x7b8781e29c3442c5d74b97248103dee64e7993902c5a213bcc19f743c4dbf4b93f2e28685c01065371c735e23c0f765faefd663c3904fe512f5f812dfcebd317db579e196b34c8452d02e2cd1ea537792862198db246be99bb7e3fd50cb493f5dc26270bd1d77448f710589f20d1ed51ef5b4a5b43212cabcfc669218b3bf758f1f0baf3768cd7c339539e712ee7ad2a327f597e394cd3f4010d9a66e50a090063eb62b6648997453a1cd2bb2ff715b43d397e270f53cf5da1da70fabd7e83e42ff28f724c6263b3d2be9a345f86aab929a420a71664f7fe3b25a8b2f52d562ae9ebbc61ed387259928bd14d6792f4be59b6d1ef416c6383af87136fcc22f6bfac379dc9dddf8e2dabd1c191bd56dbfde36391ddebfdd0480f7629673795aab69a77ff4f52e48fc5dd3d72296d87339c72ee63bc8cc7a6789a64e871879157e0b637ad0ec7254317dd8953350cbb9fd1f4443af8c0f211e83cd92972872f639cf4cc95ee34d0ebe39e428110d1e47ad9d2c9a7aeecc7a729c4ac73d2a9eaf05ceeca85f37d3cd5b730a97e345ed2193b35e8876a3df1f6f)
(pk 9 37 0x73efd448a7aaab6bbdbe9b738c2f928ec64d31666ee9c9ad90e7a12c5fec90d99a1b079e8cb742d5b256b4fc96d0cf24a6900125b309be718719fc0bcab6d3b854fe3b27536ea9dfd36f34004c287192d9c533cdf56c9464bb94e2183d4238fb86485e347977a70538b555b42fa773d1926790c42bac9cd339f5f001257ba048f1382544bdc1c6192a0383d38c764af709d5f25b78c43e65b41e326eb5dde6180e152abd2d61c763d8f2ee8c7c4fdeb3cc782af5d9421b6684e821770f0a7cd09d1e9a19210a169f9778bdcf1a02f934d34c7a7059ccd75e87417a13cf093d5e0d87a772a828cc0f3b6050e21fc9cdeb1aa2267982279f76192197bdd8c4312a538ebd31bfca1c35777e218c92127e45c0bb6bde40f056f17b6d04649562b026e318deecefa7621510d192d219e1914e26a52bf9389bcfc7640a2567c7))))))
(br 165
(pk 7 21 0x5bbdb66751079150e0cc6c5e74762f1a1ba3899a11bf90c30d2844c8e649e134c8aa66cb6c4d612bec630c7c749f04ef092381e328ede68741aa4a4f179d13cb0a5a6a187d8f0da2e61290798c4c8874039179949793f1c8216b24af212322eaf0dd1d8e6123)
(pk 9 30 0x1e361d4122fcbf63129a5fa189865d32aa9410f628e69393c0f2208dfa50ce9be423a70e61f8e1bc7c1b8ce366b69c8ad094889950ef2820a9ddc1c9e03f7816c3f9fd912038c1d56f58d4e0cf58652b53cf4c694a77c13be3ec70f24ed093c45c1da77957241073c48cbd682cabdc4ebe09b24a41d32081cd3f2524177d50f63a3e3d7deb0ca345d56b54ee038c89a24a5a77074fda16303c8945278fc00ec6aa37510f18c4bcb4e1b19052cfd32fc26d43bdb03d491904bf4d2d52b2c0faa912ab9e2932ff17f65d67b9bd96b539e2319eefa2adc1cbb6445fe5adf81f44e7b6491741379d66c932839f1f3294b6c8326b08ba63510e5564d6286ad444dc0f1b6438cfb2221434cdcf249c2d92c992fd85440567194cf10986be1499d81b24751bbdc0f0b0cf308ca68eb5f915567648939162b7cee134ba253ce3ec25afac6e24e1487a619b34a38aff230d8bf383c7ede0a49c69b257e3c432347c4af14432a2ecb0516ff39e151b24c849a7b210b346e8651525f919e63d7bb44d1ca22776f051fd35e48ec732bfe5fa52fc8c0b54691487c958e6426974e7b78ca1815b636bc4a36499638684c7dda57c99d)))
(br 189
(pk 8 34 0x6f2d517fe9ada8b9773d63922b35f8af085ebde07cf89ad6078d836f53acd602f5f4d792a3eed6335cc76a379ff64253efc57475b5c69de4c1a6b898706555b1d52c9bcb3779ac46ed178da3eaa69b3928986a1e3c7a890dcb8bc9a9f33a5d3cd3220bf04d727849da4f158caaea89ab40b903c770c62e2e47c478a41b6865295b1b2a868caadbc215e1193d44f35e5ba6f435d7919d6152cd2e15c4cce1caaaad44710df7b771586a1c44293e2f4f866ed0327a0a8aada6b662601cb8bd8c356a8e13d1c6554e5d769ccd2cd4783d0e0cf114f978caffc719cefd75581ede0b6b50da1c8e66afdd168df6a2d07e0328c780e7e2249730c6ee146deb6992f6d08d2e217f96d500ec836e516cff13953447c897558c87ddbb)
(br 233
(pk 8 28 0x599d7ea2deddd6d1920a72119126eac91ae9a1dee86d7e6994354ddddcca0905554f3c05230b647c0c943c9e61d5e67adfadadb28c678486ce2bc0f046bc244cd3694d45c560faac9e6b2cc390db774fd8c5f84dae3ac5bfde54b2527a686c3da70e5bbde6eb773757f9a0fbbe7c3fc4a5f379291b4e6b0dbbe5d1333a88be7c0fc3c79b609a2dd1781dde0a4f257fb9c619669389a5e6951438c8adeb6ef64efc703e5c0fa15c43550fae0d7328af5f265839b73e1b77a3cce2f4fd12782c366f2f2d2321c399fa5de82c5beb5118611db4b3558d6645bba7593d8eef6eed32852e35cfd1c158547847eb69ada1869e6ec3a2e7aec837b6439944f6313e5c9f7ac0a368e2b7eb12852393d175e27bdbb)
(br 101
(pk 7 26 0x2376e0e39e7a396e8eb2b1bcc327a2e1511b4eab5d3f3999c1f31a1c3402df32ef131ee398feb34dbab21e23c2bd67c4b063220fb2670dd302b9e551b4fc64bf32a7d9a7a07f741bff38af)
(br 255
(pk 9 31 0xc9eed3e691cf0be0e6681dae28c3c4c668791bfa22151a942b6b4df883e632ec4435444dae1b41f58b5eb4704b39ea509b907deb239934c118dfad8a9f9eb0f9c55b5e3d72f8bdc484cd4bc7c27fafbc6b85bdd16d5e03643f7afad0e53b272ee122b3d65f769f8a121ccad7dd0d998c88bbaa72f2ee6f9c4c69fa7547d3e810d26daf07df9bab59a37894793dae00c2cb976441baa73d91c6889c5d76ed019ccd6b53ac4c1e5a4f557f53f0d84bca3e463d62d9caa6475aacd603b5c9e3222ee9866e845bbeb278698c65fd2eed566132f6d9664f1117856efa87d6ea89cd6d134fd6445eb190798daf040fef19beb2f4fce6d7136e8ca38462b9ff716a7c2c8a1b5588b5d645932deef23a893c836d11a5d1e2179bd23f5f9577424dd63add9a6aae7412ccd6457f4e28b9422b43b77478517db5de6ebd028df773e35d7aadbba3cbbbfc369f77d9156ee5c1275a1e7e557acc35d)
(pk 9 26 0x87c73af838c9090481822bc619c5c1cdf44c7ef2cc08996377bf280de8f56ebd2b4b832af0885556e9fede127a7ad8c5697bb21c4495779baf4433e2f2683e8bbe258ca973982f5c16c481472717ad0e1a69b9e4393339a6161b45c392ee675593cd3f5a1d8c8f8be1cc8d3040f2eef3159c5deddc93a1f74efc70d6151cad88964de379a4070923e9d2cb672e4bc11bd2ed347ce31a89ee0f6a69a846f937771bc56bb8b50fba111691e680a471e34b1dd812aade972ac12f6ebd374db0dfe69a6b1973b922c90b6324136416060ca6a7e67633771cd3f593c3f4c46b66519ad5b66a3ce7bcb5d5434dbe0e03278caf05a381e5e44c726914365e37ee8880c464f7a00c29ecb8a011def2d72074d1e6f99c3c6fcd638365679ee91da4039343669ee84aa94271558ac6db9eda50850af773197708d3c2f0a231e23cb8c70e7b7643f04de957748ebb47978f5cf9ff7))))))))))
(br 182
(br 120
(br 135
(pk 8 24 0x2775327a02233996a6ab8c530a69b3b6c1e033fa1ca45d50c4626ec1ce6ef07c43f2dd3673dee4d96869814f25c3d75338a7391a42995fff223533cc4fd7bb2dac4ea4b3ac083ec51a54bbeef39ac88d5b27887e6f5ec6e875d959c2f25f53f07cc44406db4394e9cd3b53c8ad1c3a32d3569db799046bbe1a72ca5dfe903fe4939c25adbad83467d76f168e9ad361bb782bfa9629620d2869b4cc34ef6f317294ba59aa5ad7fc1ab71a5cf56cfe0a9b15174d7692e3ff5bd90f35f74916e6dee34939fe064d83e627907edaf778d9ad0ad1a5e5d9bc6b7b2394f365eecbef470ebfcffef334fecbdb597952c3c05430dffc8d79c27bbbc1f79b6aeabb21f776d8bd89424d27a5c1e531b)
(br 139
(pk 7 25 0x3fc64654b935a137c7d62854b50e1cf52cd65969bd170a9fd6cd7acaf6d3a96b56b869f5d7bb4145e0a074397d7083d2e2f535d74c6e1d1b158c4f718f91fd7ad669ccf2d232b1473eecf3d229c9c57d8ff841b115036ff96e7dd17d03f74cb32ff4fd2ed3b182fff3aa5b5d6a8766877a42a371a566ecf3a71a4c097bf3c761578c42cd39ffab67f77b5f74c623f3)
(br 143
(pk 9 30 0x3853f6ea577ca4e94d7b279a4360eedb4ca556bc07179ae74c9d974d2ad825b5c59bac532cddf62f8c53e95b312ed94673c5fde50884a480eeb179869af1fcebb5292701fc815ba6eec5bc41988ec892e7f195ecde22a594ad4e786cdf31e73bcc504dcdd377de771cc1f6d8fd629dd2ed3ff00ebabbd718adaec570a966253640f2f8718bc6d83bcd9ace4a12faddd6ad3a5da625e08786d3f4eec662a770a637cb7f1adbeecaa543b4e0f26b116b6fba419e4acb2b15487495783b7f37c845ec51dbb4e678dfdbb9a316e979cccd322143411792b37fc57d2ed3e631768fe947f0377d6a871b9cc9e0f79349aebc0779a08679634b75bc3b2180cd207e1a52eeef18079a21056e86621ff90637b2fcca7bcf19bfa4f252444a624501c9e19a029f8adda7f69d35117983ca505d2ff63c7)
(pk 8 31 0x16d29a1ddac5593497d2849ac41e29cda96528b9bc6eb8da75ab429dc07d9e287beed0db02c5299272dced077da9e1b2de1d57361d8fd9cbc63703dbd895f3782ed8952f61f938cbddccb2166fbbbf74536eaecac07e5b198a531beb7a64d9c926f77ca96374ee78d498c066ea1b4ddeb28e310f993bbe3fceb2d5b077fc456ed2cd7e9bcddef45c43b8c6eb21bbbc6c87057796d4386d88fdecd7b00e9557d1c0f81f53d309553c51bc6e475932f4cdb4356c471b66b14b247ee11d882a02ada6d81271b02d21995b3745c1f11779378a5d11ecb4c5d87c0bde23a6d6ec7ffc9ee6de9b3436ff4fda7635e18a981ea4ded7285a6b8d6a8bcbad))))
(br 180
(br 152
(pk 8 29 0x5be34d2fad7186f505a18de21bfd9c4c652d6c1d7e95cf1cb56cbe8c3b26cc766590dcf1cfaa21e9c9725c2ffbf387ecb87c05fe4fb9ee1f9cb1cf51df75186be8cbb4d2c70d8ac4f436b88621b2cc24fb68bcc8c30db1cd998e4c5fa713f3947086c76b92e0b63f8d37bda75aa7e1b508675d464ea70d946d746ae9434fde3ddc3b6d91dfe809bbf397f6d32d28b4c8648e697fbd53f21af69de67432c2e3523db43aeff19a5a74fca163a91691ca11ee3aaad3c6addd6d37de7e3250db9eecb71ee75346ebb23b5d6aef294fda763cee05b6e59887ec3abb5bbf8cae57f1a9423727aa837dda7b9d1b9ef55bbf8d7e9de3528433dd9bd5a74fc86f3dd)
(br 102
(pk 9 31 0x9fde06443954fd17531b889491c9aef134feb537b4e7ea6ca4219f19d7e074792afa057799c9b4f01c449baef33b82d3b9dace32e677fa86c145763478f8ec90232232932d060dafa3d3e8e239fb363e88934865333af08444fd1fb45e30533aa6a0394bc87aa8cebf3494d7f45c9cb11bb42f8475b20ccb57c43df14f7736c438a33851303efd4fbdc9f0ca9cee1197bb5c9f188665b4bcd5b054ee4f9b3dc67c8ce763382a50d83ffbf92f29aa2ab39f2b0dae673cefde359e1d9fd297ef35f094bcc8877e447ebc9942b9a2295ef1a66ddc94153453259dcf236c53dc872a20c42ef97a6fd4e816732b91956dda78abef1fbb3969dea433f4a14d865379635efcca4df9957cee8f729df9488ebcf19357c1f0754da41d3666707d0c534ef760bdd3df87e508be8693aa611f2509e6c9b7779c9c3f9f0d73add290867d5f3b7154d9385bcaca77dddcf)
(br 96
(br 143
(pk 7 26 0x49d4995b979141e1b7694dba058fc453e80815bb1e198a6eb3746f6eaea025e1a9469ce94c3af9e9f4051e228b9d895bbb61097d1080cf86ceb1ca2bc6e2b5b49e4a45ff25dcf39d2e7f913ad6a370792e5680a2e5f7e3fdad96690843c349fa3de798b59)
(br 157
(pk 8 25 0x2b4f28ce559638cb9dea57259378cbbda779366ddce79f27ea2366a462cf9d1bcb251cfd7b74f219292d7a8eb15df2eb2d3e596544ef16bf738b4cafa1dd7077dc3e1a9d421d2602f76dc16d8e1a4f9964c34de74031d65d117efd5e4e3f33bd44dcaa7bd8fdaf9080ab5aebd8b579ace7bf16f795f28bf4e95f0a75ae7265861dc2d3a5f38c322117d10ddb44b6bcf45114dca59589c7ce3bf3599b31c74a35a8b75bba590a7a25abc5ea40d5e49d67c45378f)
(br 95
(pk 0 0 0x0)
(br 198
(pk 5 22 0x9f36874d4453e236c1d6b1c5abd44bea7ef33befc56c9cd6f75b51e97)
(br 161
(pk 8 29 0x117404360ad71d0ecfe6ce4bc45b9526d271a49e07ccb5f3beff2df2c93867851cdc7e39d6b373e1fb375b14a2daf1fa76508d83ad8f04b6b47fadbbe6d8a5d3c4a36547650876cdad28d8a7f1dab6421a9da942632979a4df57d3664af93ea62cb72719752fa9b9e47aff27016d692740516dfe1576bbe5d654bce78c85f90dddbe640465c9738edb6f3793492fb8642805ffce73c2efc769b6f)
(pk 9 26 0x195119950a32b15e63b5b929fca12a9dcf2dce67ca0a80b1cfe1adb7988c655f2f21087b4c75197f5b2dc46ff25199f0a6324c42f3796bbb4a38f0fd1b3261911d73f8ecd264f54e5eedcb09971b4cd8361351ad7ca3084ed6faf59c697793c9b37e85de7d7043ea10dfb2a5f750ffbb25eea0fb5cba0af211cb2719ce6c077e81f8fd3245530293f3febeb71588bf41a6cd5b28de4235fbc93e5cf269115d4464f2850210ae8bccb5d12c2f367ee0edce0b6efa1ee7be8d3a71b35bbdc473e4f93f7e454b9d92c56b9431eb4cb11bc9464f83eb53948d4e519cf2169ccb5ec9c5fe644b1bbabeb73fbcdfacb28c8a7929c57364b9d9a6a7de64557ef3cff2f57c9a14f368125c77d07f36e1743f2fd5c946f38d49f4bba9cf2f365eb8d75f6d0af9cce56903f659166d4c27b9e5c65961953366192f793cebaf3d96538fa26facb3cc8d93b6d8a6957d2e9f3f88a65b7d9ba21a9dde23e5ae2f518475b288d202e611857b944699773c76299794993b52b79d))))))
(br 90
(br 163
(br 143
(pk 7 16 0x14ebe9e20f17dddc1fb74d5af77afada6912a3c3d8a079286dfadd668f477629a5b693897bca4b7dd5303e8283c36ab278edb4fc5f48081de7ea6406fcfe518143c0a36945d0d3499970caf2fc897e9773c211cf97196b868427594b49b6c2aa10930165cc356586271eef2f9f)
(br 139
(pk 6 18 0x1a7ccf93dde14d2acc33ba3cf3878030afe3b5298673c38f3e757c94995b6ebc60373c0cf35a912e28dd26c24f919e40a946c9f6ea8c5b42af)
(pk 9 32 0x1fc0093359a6aecd3f0e44d0f238379c2816da451fb978eef27a3bb5c11407598b39dc3439087771878e1b31fbc80a79de9df5ca4b0c8a7d4c9710a8c2f930d78f8aaa70caaf898c961d5764f639cf3a9c358a4ab8c9a6fab66914f390d94657c4e7c51f9836a114f5fc8adb5cb0d35de522217c989c6edc75328d3e6f79c7831c2bf94bbd93b2c51bc42f93c9901c5724766553e877247665e6db2dd284d4229bbebe6eedeed09e73ba18ea6f337d5b629a5c2f3aa3f64eafa6a4f7791cc70ee29eea3b889bb9617c879f28c9895ad817331ecf7388edc81285b9d53dc82f99593984e7bcea1a27e58a7719da9a13c514e4052a6a5bb2ac502b0b9d7613cb39e37d280db6f331c8dfa2dafb391bb8478ea6875deb80b8e3640596a31102f94ec3194775b33088c34a377aa9e7fc677cde237906d6d475e1921bdbaa65097d26a7cdf4ef9cb151e378be0beb24c5b71b33f837a99f4fe034380ee611ed3b5bab339fc616696b6739dabb4b8115f75bbd3e6fbc6adbb41f8e01f3b91499093f5b8a6f95da6f2f07e59b678d9527b6c9b08b309e3b6c8c2cfcbbeafab6ab34a3c6fdb37de332a5f72caf932f11ad044eb53339bb12f6968dbf)))
(br 172
(pk 5 19 0xefa8e1b43984658ed7050f3cc3f06a7977ce4a0b26cb5533942dd)
(br 161
(pk 9 26 0x17e46a39906c27f61d4ae554bc5e0a524723f002648d4559632b9c6f9f297a02b6dfc6101b75524e4de6db0a9a53f65e4e16e32e4b6ce61547530b395f5e69fa84deaa700a039786c8339eaf8c1d4cdf0cf0a26526710fd8751baa9ccba4184fbd7d0be936b8b0c9a986385dddc92932a583f1f84cde13e762afcb7611958e13169a9f8a4fe2f41e581e32b92c76294974e65e73c64545b8985291af1fd511c2abc9e132963859f29274fd5f725beae445c66dc2796c3a887ebb0504c33d4cbcf033d4d5c8a77e8e7edbcc84279307b277258ec53392777aa97b6c663c15f530b6e5f4b7ef2f3f5e694470990aadc90782c0e136908f01bf1ba7e6f2dc2cc86f1711c54bf29e725e109bb99aa1db929430d17ef16e80f8c1a8b0dcc15df4a9f9be3e7c0a0524f6e32a771927a1dda5e165a73d5f4ff9)
(pk 8 35 0x27c2027f251f65c2a9fe39cf2281fac84f1cde3e88c657b959348565d95229340e4f85b59d9a5dd60b2c34d5233c770a5193e449f373998e0bde4feb8151fe403ad016feecbf4f9dc21778b25ddfae305f2207cc0673b69e6d45a072dd84065f35f79db52e2c618b6f9c7107bb8f38eb24f9dc87638c39f00a6b16bc2fb7763993c8cc78bf03bbc993fda3c49e01c876ef3eb54a393e63a69bbb582d3ca43c5a5db60f6d1b12e9f37ac95c8ca519d63280ad53501c0729fcd4077f119a416eb47b2a451a5ac69ef065663b4f28c29de6e029339e32b251bbcae443aeee32a6a1e0293e35d722e4422b26542ad35cb5df278dc4517bb9dd6d292f5355))))
(br 98
(pk 8 27 0x7f0ab021abbb75e51732dc6cba9fb1403bbefc2d0182a38b47e77cbbb44d350788934a606ffdc92791ddaa28f3ff6de67f73868fd265feb84dda0a033fbcfd4b8c7f5e647651c516f7ee78a62df562a6c7e935116afd448a3297e9e7e0788e3b799fd365fea9fa8ce8e7bfd9c1fa835e794c78c7820f2b6ededb4fd6979e5e03829f7232b8fd4db16f30a568a31bb5dde65066cab9ee747e5ee4b773cb5957ca4ce7e4c1b85dbb38ec9bc5dd0bedd7eef3cfd4ceed07934a69fd919cef9ccc97427952f7791c2c76c511c7)
(br 82
(pk 6 16 0x3a766d641f7eaa6739fbcbf4709e3976064ee471d4da93fc6bbcc28b8555b11af60f055ddfaa85fa82ab2bcf53b09bf3d00554bcbaef85f56cce1615dd)
(br 66
(br 202
(pk 8 26 0x1e2757e4d8ead16a90f13abfbdc85e7cdeeff8f64b4ad67df9e2dc9b097e19774df72a348deb63497fff44dd7aaabfc9ff38664f5b8be6bc5c227657c8c07a8914fe75fe8baaa666ea99e2fcf09969bd16fbe64322c295a2aeeaf6b6a9b9e3fafc5432a2dd01c2a4f34ed6aa16bcbf0c93217c2aff2797858ef1c26dcfaaff119ac9a0f1cf9f45d6d2f09e38ec2c26b55fef1454877749e19f57797afd6d63bfd1c7f1d6ddd87f5ef577d9)
(pk 9 37 0xa4338eef113996aec9e78cee87078d20005a49aed36226f809f288ce527969d5ecbb9f83b44b50e4f01d1cb71539d3e37279d67f87adac74fd1731c289e8e63a69c9ef09f3b8aacdf98e2916bb4775ece64f07afed40afca5f576c71b076023248b6daeb55d93461b4975df399b62f8d22eb3bcdad36c8a1e2d6f1b833670d2771c5a3ab77ca07c5d5f03c74e784d1d5b7952fc8c6932a4c69c755c6b3cf10bffe0eacd8eb5078dd174f0d25fb9e63cee7517ef0ce4d955b4ecdb13078a88ee229b3f83ce96990d275fe7f5e1349b2a5ea473b4bbea8e78c8b1fc6efdee7934150a30722e159dc73dbcf10be6ef951d8e793e4f9c5e3fb9eefbf3cc873d689ed8b07183b779f8e7a283e933293ece2dc663517ba0580be335df83e77b2a613f133c4f94de5d5b8296f38ed5b27e78b2a64e97acaed170b7f855deddf5))
(pk 8 30 0x1fcb35a99ce60f8088dfe325aca81f176d8b578bcc2a469aa228375b361961dd2a8cfa85b36aa456b99fbc5e651a6c8352eb2db0792fdeb6bfcbc58971b8aa6438c613fa988d55ba5e6e97d2f77a7e6c69a2c559375dea2bf7f978b34fd9bd6ea2776ec0545170d0b59290eafbb2f3c64142c16d8eb50d93c351c587bb83b8d24d8c9d586bb6b9aca31b97e1eb6a3c69ff02d92f2c352aaa64efa731f74193bea077479f827e7737dfada1def2794875793b8b17fce16dbdd28d554c8ee797e278755fbf35b0251b6da45bea349da5c73c743b142d7673d45648e1f))))))))
(br 186
(br 102
(pk 9 35 0x7ba3ce8501e639d1a42bc8ec9a9613c0af65fe2b6c27ae4ff7cee3dcdde7dffbab8cde9a8fa47ee6224302df94b0202e39d1ff15b6ce1d4f093e3db44ee4dcf037ba52bc230e4eeedbb4dac8b3761127a6191273393fddb6ce564e7a1c86c502dd9afa652b6978b13d3e34b08bca9cf204fe5928f77c82d257dcb7e3234e597e869b37a3e9f17c39048893ff8dece7b845bc699dd1f11a6c168fcbecb2fd968fbdd1dc4623952ea939b64339e26e6e12791f5f93d67dfa63991e9b431ded221b2a9b2cdcf6dda77dda4523209920a79fc39df9a4fecb263b0ee3e30bacd79f3a6722f2bf074de317e69df6445369fa660774d36dfc66939dc72c7a7cef8f87803f2c1d1faf77e0967280e32a6c6596226f47f4d3f6a11fc09fdfe223481cdebab2ce5d31075ceb36ec47c6916bbd366a6cef43439369e2221b2a9f3a47e3c24fa76a6191f0ca8f3abb6efe4ef34aed9ae121a6ab683e5e2667a597ecd4d853fdde9b2f3fb6c2a65e293c3320933be7d646e16a4374447851377d5)
(br 90
(br 153
(pk 7 27 0x84e7bf39fa6877696d13f854c2cb0d13fcfb64a34a8ad4422328b2d68de7e6b8b32c074f52ca2e50ea8ccc24fae278e986db9dc43cfd900730fd654b2b6d91144d2cb27e99648416febdb6d9a39e7608e785d51676d795505b6a4f31d0a1d3f2850b1b)
(br 161
(pk 7 26 0x35c9f2647747a77338fa1e4f1bd78f1b286c6051dcbc8a1bc728d7e162f0f2d55278518a2de42a3230c0a4c9df77038bcf38aef6eec732879d5464f77ccdbba7d3f01d8f0e5b9b71e6f1f4368701daece5e630727aff9cc2b70af328d1dc9e5e05327302f9769bd0e32b9d9cb6c2aaabf7090ce796a4e135051eb66436d99cbcb43dae87d3)
(br 191
(pk 3 3 0x1ceef2fc7)
(br 172
(pk 7 34 0x7382ba7e870a8356d869fd7e8bb9eb22677a291ff2778b07c0b704828fbce04f2ce6baf52d6b45962cc2b5ca55f66a3b8ecb4be88c3766b661c9cdda32946695aa2e370d9bac2ce5c3911ad9b776b8ae4bb58761c144d65042c9554c80727c9e38b8c74ce8ee520a096376dcbaaa1c8bdab34956cd4b659791)
(br 163
(pk 9 34 0xe53f935b3471a679a575b733ad99f29fcf3234bb2cc21e1349ce66f3ac3283fbca53e0509677c7cefc507c0a4a14acd336723f176353491a8567215d065c6bb663583ce615c27014cdca4bcfc6963b7a7c27ccc25f382cdca3f87851148cb7cb3aca4de9f0284b47d8a0ff6827cef2863382588d96ca9ca733acd682073bd3b884fecbdb3bc9e0fbf149e44c2b985b7ce9f4ee442647ee70f47c864f04b0ae0f80f0e5fb9c15cf34d7830dcede3b24ec507c4ca5da0964bed8be7c3568c7998e5ecc07197072cc23afa3ec50c34a4fe05049e75afd0edb219cfd711f13e02cd1fc6bc6b3d971e5a23135e7bf01b9216e360a18b4fe320a0391435bc32f22669075dc72fce2378e7c0a1be6778cf3e11c1db23e57fc88f33cebf39c9bcdb66d91b94baa5d6eefb2d1f2cc4682f3196106f72f7af10cb6e721f0bd16c466762927826f39c0d3e0d4f93ec3f5980fc19a812d3cf1eee4d5d7ae4f84c47e58a406dd96193fbbdce5ac565c7c8fb0bc67639cc93d9cb92cd019cf1f2ce376a7cfe1172a4c1866ceddde329bcb5b6192308f14265b9647d84bc1f78d4d1064163c467294a1c076292d5)
(pk 9 36 0x19ed33f829a6071a7453c8a8fc0393c8c0fb207ad1bb8dc9e8b88ceedb9adf9ac25ca30ab2371127ceece4308e5933acd3d7016fcc7671b9cf2d2778b88b5dc2433ad1f9f5197d779a3c8a0d32856776584ec839db21ada0d28fd19dc8a49d6d5941f8e6464ee4573dc24a04f4c4673d964a43d70319e6611d677792056819f7e6b85c7e34ee335ad9a96b31ac2b9128a3b851467730fc3c5a16bf5ec86b2a7f781ce6a03af65ad73f99680a7984dfa68fbca7c4bdf91a22127da6ce9f88fef33cccef373bf3714395de30a782f5c1f45619cf08ab91cb3535c1ece215b30f98750618bef33bc929d70e219b61ca836d9bc5934455a49c6f038de466db0d106572a89101f44e57f28c792af31cbcd641a3c8669c1114393cb4c8229f47fbd04bdeb81ece49c073ac65e4b4949fce5a97d529))))))
(br 84
(pk 9 30 0xc098126756ebdb1c12c2dae67191b8fd6e80efc78f988ac80e02afcfa5ff3854073f8c80cf3374cadfed85a6782fbc6196e9e7f106fcdd1e9a875ce03c70f0b5370d3fcfb397f7b9dc376d8cadfad195901c472c4f39443dd0a82b1c0ff32a9d8c88ac80e0970e1de28b5486e8fddb27adab406afa968f5e7ccc3a521ad7038b6ad70a7cc29991604c5051621a0b5c07bf33bcd6578bf6288cc3955e1a9b977d69c8a5f8e8c362e59fddf43aeaed27b742cb32cf3aa99c224d6ad7798dd3b3be987eb6d043446030b13c3509fce16fcbc44767383ec55a858ca23114b936bc5d4ce7c5d65e99ce4f059dcefb4b5a40127ffc81410d110b05af8b49e1b11370582a916abe23544cc2a086d54a50e5f64b269f3f989dc46fc7f6dbcf9c76523f8b61bb)
(pk 9 29 0x1ce18776ed1902af0b3389844ff32c148acebf57ccaf91183f44695a34dda1c366bb7e7b2dfa29d723e7c2db954fc37fe8f6dbf3de495bccd23f2b8a0daf39c1f8e75a4f895bfdb4cf118dfe4e71b07d8a0daf251373c0dad7389ee8d747add751fb2f44970f6ee6917e681fa7ce799ade73b359d38c94c9d0e786973e89d3c5968f0b08ad47e668559ef061994a282746432a281ecef52789afc62865cadb112d03f25793a196ec194b5754399cc1dc24a81f83d79b6079df50ce1e4c194751dc9ed722b84b44747bc728d28b7f9528bf8ca9950f83c5bde9fa22cb0c07113ac945f6434e611779fe8b8516d676cb2406514086968b6ec7ef697eba4bf1f39fc93da459db47c349446b33bc1f5b3279d682b576878d237f78b16493271858c325738dccb9e51044355d9d6ef5ec8a795a9f691b379858659ca2de87132899c3cf3598070cae3a24a265bcf1f8bb5bbba627e88dc94079b))))
(br 160
(pk 5 11 0x23c15769b696b9ee0f50b4cf3de079313e1ee667)
(br 102
(pk 9 30 0x47e17baa942ce8fdd3ce7e6f90c7d0f4f91e36d70cfa8bedadb2387aa93c076856d11fd4eb4d53e2fe110dc396376b605bf53adfca16d8b08feb7e195f45e2fd387130a70a93181e7b89852931825b5db67ebcd8abf3a658583ebdedad7768bef614ad87b14c6bfc72da27a39b8edf723ac8eb2eec6542a73dc26e578bfdd1e49d0edd10d1e99b854b472fa3b131a71c73ea93ca7bcf50f88f9d7923f2c7fa59e6d40cfcdecef794f935b60f76df88e9f262f2fcf36d4db2d1f4d51f5c9e27d3552c6536ed476d8516a469a8db05ce2af47d340fcf96dd396d87d303c5ec0fe5b799d7912c690e87c12db3f57cab23a7e4f079b88ebdabe9f8ec7c5e3612faf14e824f11927d31bce8dc420d59a9fa6d5fbf3c865ecd5f4fc5e75350d93f5c3b3e860e55ed091f4c150e057793d047d03fd74cd3f2faf2fd0b25c1cb376bcb855b18626750e163e93c6eef52709c34b4fc3672b5eee880f4fd1591a59d546ebdad5ae1ca8fd155479dfb647f2ca28fe29e6cb6d928d3e4655414e9f8afa9fbd4f71b5e28deeec9f97d636391)
(br 96
(br 198
(pk 9 30 0xcc73c9b0a34f20fce6b7590181f05b0c8f668cfbaf04b1593c5d859703eb33190fce26b4436cd2849e8f31a082bd5ce9703a3901266707bb30e52f6d81d2e73eb80787109bc2c641eef2faf31b6297dfee039468f3c8793f170aaf2ceba5c9e49dceed2848e147f8517d6cbe8ca1c61b141f1b80ece266bad63f7e0f2fae71862611ad285b07685a72697e9e9f04b3b30a3cd7b5c6e3957d109fa9f04bef2d566e11d9a79cad0bfcbe9677677cb8568e399683ccebb23b2a2156c56b0c9e5f81daf0f474c69d11690feebb3998c9d51f03fe63dc2aec9d6c8b7d4d37e86da75e05973dc9a083cce442fefc700e8f5b32859a9c626c73cad4b91fee5998dcf3f0bd650ad0b34654d8ca1c7d32a4c4fe6df9e79c5ac6b70bfd30387c2de7211bdcfe62ebbc4c07439359ce7c7dd)
(pk 9 27 0x3bc5f5a755b14d0f91b951b35a6f5017d4c9619a6df1a9a61b6da081ccb631108a8fe991d9bdebc5f5e5df3e56c0bde325a4168546b0d9a217a86d3fecc7baf52699327dde1b115872e7662f44b37b6cf7231469508b18167e37cd44cf72f9f3d5497f2e4aed3a0e8a6b68d48d7bd78dcb373a7e976734da147bd59aefdd32e8861cfce90299e26e725558292a089d3b5a6228bcfaacb49e1d0a5f9ca9a93d64b6e308d4fba35318ca513b3bf3cb38c7ce58614bacfad9a9646aa5342d6a1b23db60d4368f9ce9f5a16f26f33ee89e6e25e882f7bd447d6da1594155a8a6798d7eb68849566bfc5bea9fbbd7879ee2f0544b68444bcb37aca5d440a6f26966034d445ceb25e5aa44f225e996a511ba1e5c97524b85204f75e1b10cfdd8254e858dd56df4128c1e634bbbd3e225e47c7))
(pk 8 33 0x9f3a1d0a67393de521b034b682ad0b4702df85afe950296e98a3a7b6050336c8e74a588f33ef1a7b6448f2399314423acd52bc2544aee94a5ceb5a30c99a39bbb4dd1465bf385af69a234d49e374cd56b222a26eb39bbaeb3e099d031a49fdddb375488f0b9f9f89a363799291d99d6cce80cc273c2a4a3288d3e72abee4a96b52a9fdda5bba1b4fc2e3e373a9d5a1fdb4210ec7df84a27ba8fa9652b39a02e9a3d6544a556b6b357e0dcfd794b1def11f2d119ca50b6c17f9d967495dea585829e48fd36dc1111676a4f194372e1e191486c8d4361e222788a6ad2d5bbce2f9f9334739cdcb739e6741590bab630bc5ec6b53edb4136c2888c674ddf2a24f8286c4504c6328751d6a172e59e419f37aaa9bb)))))))
(br 160
(br 102
(br 206
(pk 9 25 0xf3621dc7908c502b538d9899a65d502fd1dec44e7538646963804226f195df070dc69836a2f0352134ed8bf40928688883693389b1c8b8b0357f0489d848b8dd6d3ad04f48b3f19c071d1789278984ebfdd09845a475bab6a35205a7e4143c5e338b2bb626827cf60109cd536224f0dc15baefa7d36f36285b10ed2881bb11fa31e34d927cc5d0084cfc33cf9784990c89ec52faed95132123d6b8e7d23cdba2163a9a93c763482ff4fed2d951fd30cc9fddd0dc34213be7ae3e79e9b4f9cfc02601753a0e35d41a94502c4a2b216a5b6dbacaf987f39e6769bcefc2d84a2d30b33b1ed42076d6a7f1925593c6f9fa3314e2bf288e8cc7b749b9991f179f8833cefcc773da6dd6daec76ca902423947efe827a5e67348e8699526affa60d3b18b9e4a02c356f3f76cbfcd1b746da8b876a33e515fc78e0f3e11e9930952705918474442dd5da797e6933e8cd1827699b02988b33a8ba8b4dc1c4f7a4a125e642179bca7e3faec68c44d9d7)
(br 14
(pk 8 24 0x325e4a223eba09dfc4ffdc91320d05a3afb75b69c629da4af96d4cf8f46be4f3330b58f89d84324e28fa6621309b38fcf361d600827511319654bab2998d990fc47c1be657fcc7e21fb77364a5f136de98331ff7187569083f779bc9323c657e388a97c8fc992a12a2314088a9e03c394b9699144e6243f27dfdb6f347cf43e9a4f95e6172671b97a3e6f194b94cf1cd9229ce2e633aca5288b)
(br 74
(pk 8 32 0x9737e13117f88c3c3926a6a6fbf09f9052fd797e01c71e0e6c9fb97a8a6018b88fa5a6ce56e413bfcd03c7414f5de5f8e5feb8bf0f4b900e30e5176b97a6f751f1b90b6a29e2b3804038d2e53f8f27f776701550088498cabb099c461aed2fada8d5b900e3597f07fcbe1ed745d8892b918a4fd12f3be3ebbc02b5d30a3a7ae7a5ea5ad58e4fc78fd62cd47d775f0371461ef4abcc263367ebd97d6ee99ea5cfa08c331ab0fa3f8507ae377da6ef3d00eb3f30b34ab9b69cf91aa6d784d3f8e19226dd4f988253f3f25b2ee334c9af829875c238f8d3e6348c9ebbc8ad31db1dba8fc789a8f5c7e63f)
(pk 8 26 0x6e8bdbc1b1e2633cd41bbe7a663a9bdb279bb1f5f6d9c47d36492d8c94dad9a5706af181f9dcaae7ccd9f9ae6e93e6671090a3debe95d9578d6d46a0d696052f4f9a5e68f450c02dcb74c40d56d9fd7c0d4ed2b8dcf8c9fe69a1ca9953665109f38fcaf8351ea3e13164ab26eb38bad24fe3b7227892f313206a47ef3b20df777dda260d6917d220b0b66280e69c71d9229ce824d98234ffb889bd3673c64a0484a9c3b075a49b3b9f9cf3c5a365430d8aef47e22de34a6e0083a5d76b1c45fab240b7a6698bd3f3f1152fc869a234df869a3f26e93408dc84cce5edb516ee22651197778d367106af9e6b8cd694d92ed89b08ee5e32ee68e6d8824865f))))
(br 120
(pk 7 26 0x637e9aadc460d65f1cdcf0a86bdde52eb24d0534936ce0a9f9fd6a9a98a0bf107b4c9f45f9e31516f18908c578c5cfba18cd974e67f7b85415deefed80b99b5e638a6ebd2fd656e4618b4b157e5ef71183daeddc7f32ea4bfba62b2940f37762ef3caf2eab73fbbeb24213bdd2e4d0534ad19)
(br 106
(pk 6 23 0x478e3d9c04240a74b5768f88ad23959dae8ba89de364857ab68e29e3791300cfbf1972da811a7756ed3f719)
(br 90
(br 105
(pk 5 14 0xbacf8f3f6e161f42888f62ed31183c98c578ce2433bacfed74193f451f)
(br 112
(pk 8 21 0x2fd898e07a295c96f3318e1e44dc96f44f499bc5b93160bb932138cf96e2a1cf803b68d7bce26f59e7a3a13efde24ab92220eb3aff1c9f1209cf8a84aa299c9e14fec7e5c160189fa2db1193113796e2a5fa7e5d12d8a6ba05c9254bf4c09ddf27cb73b8ec52049bf8e20309cd719d8a4e18a4e651c7be513125f1d40202771b0c959f0a28a255bbbbd9c76bf628ec971110377d956f27c719777d75379ca5edc81393b723ecaadc4493aecbf4cb70b13127824f69a3ebb05af0945dfc69ba4be3989ef998e5edd399a58adbcd)
(pk 9 28 0x1a41a269a1ca7e9a9149e22a524b0750504d4fc8adb693aef3d052ea62ee41b811258da24964c7ec79753f484163eb5ddf45c46086ea8b8f2e5904f07d7c42d245091fa2c7fb2cadd414ea707cf5916cd25802ee4444ade41fc42157d172e753b99ff6602a58f8d20abf10aec464d07979889a8a47c492591bd8f4d34a168f0aee9a6f18b3a6dcd58349726f1adc2727c45049e0f3bf1abbcf43501972e8ca9aafcce1217c1eca8b14ec56d97b92428f9d995c827358d5b69fdd0a716487535019152e82373d03c2a7e4aca88e3bb49b151f8f17e4c5426a2125ac51e6422dda13d9058bf05263a5a425e4a121562a3e4609dcf06968952f6b9b94055f799fd95339acbbb7714e2c956e14f1edd596f712008999a5b913dba7649cf0d14e327b38d42a8f8b5bd17096688a7d6e31d3322b8854457514e5e153cfb14de8f9a59b1e767a681)))
(br 84
(br 82
(pk 7 24 0x6e81e2931177cc5a64f67620a0f6ebbe7f699c6fce7b3c717887a4dfa3f45f26fb59a150cfce24ffdb3fd74bcde63918c4fd07bb30aaeda6d72ef6cfee71311bbe5dcb9ed90cebb06bd0792f3505315fc22dff8ecbbe71136e93c587133b4867803fefcf092eb6c71ef9fd67b348022f9bc465e150b61)
(br 111
(pk 6 20 0xd57c2f9752e0d5bb7b14df43763b49027377d84e220d680b635e31864085f2d348a727562bf826c8e79b31c46f73f6dfe654e793)
(br 58
(pk 8 28 0xd97d81e71929c65a19abe13a0e33faeda52e730d27505de0a733d2f33bf3cbb88b1dc4666c8ea17ee238b48ccd9774ae812e9facd17634072fb9092ff02324bd38da41e7162fcf1a5e26b2fc5f0cf3da42febb74fd6689f639273792a73036b9eb74d6820f669fdf9e5dd013233895695d6100c9b4191967e282dd85cefc62316bb0a966e4745ff8b14fc65c13ad69192eeed73d1e39fb633d9)
(br 115
(pk 7 16 0x6d33ebd849fdae6f9b6b8fd26c5779bbb42c5a61a4db8cbe34b9c8ea1426463f5e92f97ffe40acf45b77c067f66aeadb2eaf00c1396ffed33711b356471b8c711aaa74e34ccbb2b9b6a5adc5dba9780c15cf19)
(br 95
(pk 5 17 0xb70d392cece52e95ffcfe3b6db492ba3a8e29d5767ad309119cf19)
(br 87
(pk 6 28 0x49da4e64f4da7c99cf66aec2adb25f4db4efc9d4ba83cf79cba891ca2725f6e49aa051efd4b828ff73bb25c44666f7c13c9cbe23b70d19)
(pk 9 29 0xca8402e49bd38cfe157f9eb14788cc2fb757609e39cffefcf7cf18e4cec035e47514e17f36c71d9b9438d0048177c0673f9c2a2eed9c4715f8d21e6eefc4273a5fa7827ef8c714326dda62eacd677a685024c389b8d1c4cebcbf338597c1776393fc4d9871bf233f12f654e7aeacd0ab6c46242fdfa3258a03261566978490217db673d36237331c9a7c2fb75df4de155b92017e7b147469405c90bf3629cfee24daf3fd9512019b31ce4d021fac55ba3d2e5e129bfc5cd54e9c6db271919753395c64348d7386389c15a5ba3ad2d76ea08d214bbabe599177e9cefc76c5df2eb342a2331dba644b96a4bbf71ce93fbb98e815b4a327cdc13f786b89c4023b32b6e3f5777e7b397e655bb6e6ccbf2ff1c8851e3a6daedd824f8c6fe2e4c62d7bb0749a01bbe3945c6bba876ec69ef072158a0a7b4c4f97e8a3b194d49e0a1303766ef6387edffe7b12e36bdec7eb9c46cd0a8ef0209d772357f698788a63b3bd00673115b81a077edd35974e788d5f19e7d8b4d9a155e33819325764547ec0b13fb48c4d3752ee09d1797054d9867321566f7c493669db61)))))))
(pk 0 0 0x0))))))
(br 164
(br 135
(br 112
(pk 8 19 0x3134d76697102f1db4582cc97e64fb9eefd7981dc971754e2dc2c985cb929b57de6323b99e2fd5f40b2a7e9cde69713727140bdb2979a5408f6d2e67f777de6331f86f17ccf1124e53ee107eedb4ae97c27e10340db6e7654dbcb5ba6eda37d7de62ffdc9b489729192b777cf317ee297e8549532f9c15327be55ff1f01705748fb9c65a536b71740cf33b4aeff0d13ab0d992a324bc1aadc651f08fc2db9ddf47fdf855f3f67c3a00e4b5f835f72adc379eef92a7ebcdcee94d8cbfd5f6d8edf1)
(br 105
(pk 7 24 0xff4307adc954d56cc8f30cbaff684978727a7e3eaf91fe935cd773cd79aa5d564da556ece609ee4ce91f10d3448ff0f3713539eab2ce3e3dce98649dce32abe265d5c3046ea4f88d20d122c08c18f3dc8a49d34671d1a7f94ad23f0ea5c66e5dc8f106a5e750ab0eafe0a8c9708eeb8a6be1feddf115af)
(br 98
(pk 9 29 0x4d16652ee92de695c4378b60e102df652af1443692db8ea2f1b911e6867c58ea4b678d94b8037882c1f43596c378c7c66cb0dfa218b6b5dbc45de6fd210c657e29a3256534ada788883ed727e84382ef6b9e9ca8b48652db1d63a8ba7c4d30443d83e8cef35c3ec573c7cd18ef7896630cf889bbecaf489c8f9ccb5643427b45e5f4e537bbce95941f40b5d2ef3708139fb36b577dda77d97ba0914d1cb9dede1607e6eb7bf1afee16d8381fbfad0bf15f82eca82b2972ee262f7eb9e346c5409f13d0a6ad04bc131c72f861e547c5a30f82cb6cbe4cd19fa09df13d95c7a17e6186527327b1452bcd83be23b3d2c93e91c9bfed16c7c30c408b39a3e5dcfd591373e6a1fda3bf5b47c47f430066f6ebc6dcdf781ba34505e6543ca965cf103ee0ee0bfc9e4ddff4873efdaec52cc43731868774a6a096ff03f5862f227c556672fceb42b55d9eb78e790e3e39)
(pk 9 29 0x27c15d355e49c45ce6747d0e090f3d290dc2d6e138169ab226f49cf3e7857dc152f8f96e2e4f74a86ef896fa31799c0cfecff7834b7ef3fe3eed5aa6abb1c834d1a19cf733fe0277e287b8d168fad1d897f7559d3bc2a146bce50ae3ea020315bddcb641ed88cb5719cc039d6baec441cfef5bb85df6be8e5cd38febe6a77c7846d4db87bf25f766d3a3f05906fdca20df98622a8c5f7b2d74237b3aec30c4b5cd7410f1caa4120f112fad79f3cdeed18bd9d3f5610e0914fed083ca4ef2288bd9af2d1303dd3ee7b8b179ecf73b3f34ae41d196e54bf77edd34d1835aebf73cb525add957fa6c4c4e05b2a8697c9f0d4f10e47b254feb77484e2d0973e3e0b17bbc4564acbf186efe94ae5587c1cf16fd654465f0ca951cf2194a3ddfa732af7151066f1a4e37488854ecec33ff98a4e9db3fb2af3139ef1f3dcf7ef69d6843ab6540fdde9f47ca427ff1cf975b896e6c8f86bcc8336138c4bdb3e79cf9d02e71f5055f20c9aecce69b01aea1ab52faff1079d0c95e5c9bf32d3a7beb72d72a7f26d9c0353a30883c0f0bef5b933769))))
(br 153
(pk 9 25 0x2ca192a5f47cfd586fc537544373c56108e4951cf6119754e78ac35e5b623590e4b3da03964babfdccb3b1bbd5f9eeb22101c7d439ffda9f30a3e729e94f39657ef8872b5cf8b9db6877a823ebbe03855fe3a5e69dd36dda7f12ee11348e5b9c2ccfee7b6d5fdd38596f422b3813e223138f5d6a23596052e7288b9fcfb8fe73c694f439350132ca4b30e2b113946e65073eddff567a9b2cf74695fcf9971f102b24be97cb793acb347c5a18877a789ca0fabc72df9d6970389af08ca9722279b90ad26a26ab249c5978726123d288c1f0ad54f93c76ff3ac740777c6e695ff486f166badcbadd379bae54327dfcd7cb0ae39e4fd0888acff8701bee73dd22d840d377f818455628dca9a768ad544f7f8bf31356eeb88de8eb4fd927c476c37159d66f1d75f34f6445a143b6de239f2e395789)
(br 165
(br 139
(pk 8 27 0x1719645c7657a69973559e47e042fcb5d3d5ca62c38dfda62a512f38fd00f2d2ef3164d5e210932545eed1339424b5ced1ee91fb46cb21bbdc2b8c949a6e929a3cb26ba717fa68cbc56642f79e5584e917ee985cf0c213f4bc80c96de62b085a319baa5d1f7b384651f1bdd2212a7190575192a6872dc93cdd8b9c2ea723f355ec57d34803c3d98644e7485b1d4fe30191e4355a0929d26489baba95935106a445de4a431be3c4f2c0e4ae5c2b9f5b9ae46a4dd2e77a86596dec247e5947f6697f3f7)
(pk 9 30 0x1c2b5ae4bc9ab5d0f2a2dfd01d3c3919433cefb1f82e7c1ed084dcf1cf7e86f04cae0426be6cb394c21a2c5b5f0e4453e35fbeaf6d8bc0fee09cbe10af378c98461a87e2b0bcc23963f186e74d03f39e5a15c39ef099d9ee21116d88c95563273d35159356147b75745d0dc6199399bc97f75dadb1dbbd1e13a5c394a80b6b9d7799844def0e44412dda5e9eb668f294b84dca0b039da76822b2ccbbc1c4f36e6a32a6d3e1359bb5ba97117070e4766baaccb1a73d7b6da5cdcbdc649a6b949ba519142cbe6a6b8d5c6974ff089bdef19c24443112b5b0e08c230678ca9f55af412cdba87015fb34f9ab2c5f4815b85780eb58a4ea598582b55c3cd45a95daeb691443f1b93aa69ca4a82f3748cd9168de6125d74a1f9cacb0ae15cd45af89351a309862cd732dd1d9af0eed126b8a5f11b966972b660f0915aea9776ba446791af36d90e13de4f25413974619565a1a3d37053e21f7a3f23c6edec0905efba7ba7d84f72b6842cfdeac4f4f9926a43935f1c12fdb39ddfa304a6a268f972967))
(br 177
(pk 8 26 0x6ee77eea73599cf769d5aad9a09d639ce949cf7ee5719fa5a4a9ce42e9aa970e93e6a1f445ca70ebac99c6eb3aa8c9a5e74655bd86fe7ef2aaf67ba0dde67610b535785675a0bbcdc2c7d87aa7c4618acfe75815ef8ae729db353dc58d2ce0ffee3ed5c0da9eef33fb9ceac97568dfb95ee5c4d7b819eec221ff89bde6845965f466e47ecb601551ca7443ef6ee4dfe86758673cdc3cf68dae5bb8cf1f86f5a8080c7446b37e78b3871d876349b9f1b23385b19f9c2bae5c6bc26db42b92da6a2d65b98ec45feb0c59e54f13649ca2b1d3e22d3b43fba39578d273d84efd18c373ed89)
(pk 9 28 0x75d910ce7e9ce795c9f1790aa6c356e8ff46230e7b96c8e786f6571add75cb36d97e673bf32d9cd3b009fdc28fc65779683ef5411d5d75c1d5aa4526426a2e5967d1d526a2983dc8dc56b22c6dad338b46f5feb85ad983e6bdd4dc1bad22ef88eb943ac32e8dd28f86aeade67416729f9a8166e9f0166eb567a7d05ae4fb282e5f0dcccf47f7579ba5c2e0eaa8733a91c2b5045a861ca2e80a6955070235c9a2ceb4382e3f7071bcb57b9aac8eb670e474d7aa66acb23e23e92762d5bf15f99c8b1e47aca4aec3f558ad2fa3eaa4f1f5fb9251b90e1f1fc5351dc5bde9aa0855ca2d3ac08e7a3df8b022165df911fe2dea73c748bd511610ac0ce1f32c093c6eeccb7efb95368701c9a49dd21c8fa2d16d1d59b245b8af3314cfb63963ddfba7799cf896b421bb2c7d4d86fb65962ee547e01c8c640fcd4b8cca1ba8c07d0c071cf17ba5fb6c1fab439ba2b9de56227589)))))
(br 172
(br 155
(br 120
(pk 7 26 0x27fa14b887ec02ddd259e5956ee6f0a9cd06fca2180cc93e2fcf5b5811e5a7dc0f3ad6d2cdcf9627f4783816f607e68c4c97b8746a07c6b625c69ab839a10a33fe316865cbbd7944de8bbdc142a59bf96a236857189adfe596a1444b377ed8db16af0cac5bd363bba0ef96ea355111bd)
(br 114
(pk 7 16 0x5dcb5aff0d315922bcc37ffa19662e231cebe2c32619f0359ac21659cb2cb363d8bd0efccb34ec47ff73dfbe8c3173dccaf64d5788bbfd7c31d3bc48bea21989ce33eef3f25a9ff767e539b12f6d816d572c9f9bdd)
(pk 9 26 0x972042c2906f3313a9d8139cafeea5c8a6779b2ad2051577dea1c428588c7cf9e9f8e745c8aca9fa8f8197fb63b55399fc6f228b0cf54eefb74be7de6c2019148c4545d9577cff640ae722a2ecab74fe40a3fe478b391b6f1971d9c4bf73c7b1bc4e223797afda4617f7ab751fcb334802dd4facbf9b91bbae6913979e2cb04e8fd89d6f23157ceb1ed44d32e3591016be340aa012beb24cfb8075b5a77665eaa4547e8ee519a745d88c4e3962d742f1067cafcb36b9d6b6cb85de89c5ea5e63ee517ae68ce77425980c6f16ff3d18cd9af25a3e3135c59922e329667a039770ddec31ecc061e5539cf190b03ffcde5dd36bf2ccf6881f8d3ce3b654deb6afc2e8bfd768ee59946f73d1a872d488676951cd18b4ecd6857cd4694f97f9a873d5d82d978be6c44b377eda35334ffbf659d65b76ce78699b3e16f2343fedb5e5fac88c35e460fee5edb61b35bbea6da169d9ab31a59b1f06d9ae704b36d7c9625c3c62bdee87321430735d1f081ecfc96cdfa01ce816c58b66e7dec5a17b62eb9fcc5dcbd08ce0a325ebacd8dcfb81a83fdd43)))
(br 163
(br 120
(pk 7 22 0x4d4396d8679bdd0546ab28c4974a440f45188d4381eb4db7a19f5cb57845bf23374d21a2301b6d48cfe4a7fd8a033faea1c9f17b9cf6d9686b34e62325ddeddd157f445e972d326ed5)
(br 114
(pk 6 14 0xf0964c1b626ec6a3fddb9217ee8ae0dbd11814f2b48812cc5de1b2faa16825fbb758e5e235538a6d14c7257382b089f5a262301a5c45977e7919315fd1)
(pk 9 29 0xb28ca979b5db65b68afc4cc2695539c3ba1c1edaefbbd3f52bb46a7f31c6c23b65e73df8dedc81e62e15d979b9dd13822c46236f36d8def2a575671b6de13e685720ab66dd77b119c5df777766aeaf3ecc2f47de57f6d5d5d99776e8e78ea7ecde454e4a4d565189112b3a1d4ece008ddecdfa71ddcddcc5ac625e671b18f7d7c524623513b5c9774fdd9aeaddde605528a5b4ae535291e260f9c87a4523f52db2bfba6bddaebbb979bbde7733e46ab30736180e73927f222649aa3e0ae75a792679799be7e0ee789c47b3ce28694585964a195130bd32cd3b616678b3b11cec7d49fd50479c8a637e05308cf6d3114cfc468f860e8a9fc71a5445a73d16d85bb97f713e9b5538d98e6f75589b2abbadabf117345af32eb363e47c07d7a2cb0d92e5fbd48b118b42cd5ab5d371a9461c62bc229f24e9b28cb949899f6c2259ac36b98dd8b4bc4a65ae3074bb42db5d88d459a9f7a36dcf3c59555a3504b23e33eecb438cef41e3d4aaa5b49893da88bea659e65d9a8f9c5ea1aa4db1b2daf562315e1439ed0dd9cc1e4a62cb26c99bcce2faa4d4c99beeefdd43)))
(br 165
(pk 9 30 0x52c4546a2704fb643db445ce4b682baf1b115bb9aba935d72da0baa2346af28f8cb746ea4ecce145a2658cbddc4e05b6a3ece4c7cd118dca9c0a9eeaa583572544c1cf513bb3377533e177b32d779de349aa2806a44b1dca2362e919c903b5c160fc31f0d668cb2c4dceefa0b55b683b98db319c896ccce6bd1f2059142e3cbfb84600ccaae8b11bc850173e15c365215de341b010942bcb38bbda731bec9ae4c52b4061a9b2511964914296d80bb5649b269f2ccd64bc120d9a7327d6aacd4b66f72f0aeb2ab2ee6db7e58dddbc1f8ce1b6593ebd172d6b917b31ae51fb77183e59565cf20fc34360f66a8910cf7b31399d998aaea8b4899a06872f6b9917a7d35552d4deea19d997b744373c5a820be4c57907e526eed8876cd44a2344639a50ce3e8cd382955157b0c88e7c450b87028d8dfb6610b515e42c46ab308ca7d175e2dd18458814b320ce68203bbde41634366b06fb3111311cb8322f5c21af3089bcd135d9acb0dbb48652db1940b64d37ba01f1df1)
(pk 8 20 0xf3651f10532555e0509620f9c0a939ce5f765980e738f8b7da82b9e7ca44d7e1b3773e21e133296620cbd2a47d275a06d6bbccebf2fed9b77d1840865ecdbd880b1327e1b7c59a3e21e9e7b6c87d99660399cbc60f350ca9a50c2b2d05de3b2cdceed399f114b73c4a59e8d764fdf1167565e81556551abd4e730b2b947e7c588a35942d8bd573fd99569501f4213313ff467c45dce78bc71cf552f1a429f101c2a3b19ccb6d01132d9bdd))))
(br 180
(br 161
(br 104
(pk 8 23 0x17e27efd06c0e33ce28e53b053393bff64a7199c36373d3893d3e421d2d77bb4ce17d145fa7ccb8fd6b6c7d732fa639a4c8fd4a0973f985ab5724768fc65067365ccc69251fa27a40abcc773c13212f19405961be937fb6c2a4a3b73611bb9663bda716bbbd7e20c756e37279c472ccc711b37a7c8ab413e61db9828b4c877d2612f33be23a4e7fedb106bab4979fce94a8095f5a33a3)
(br 176
(pk 8 27 0xe7dfa6ad701c32ef3eb028ee039284e617eb9bb5560139f57e1f6dbfde497773a1f4ec43711c4e6617797efd01ddbee7a39e32b432fcaf7792eeab3f893dcbf21167b8511e2043feebe96ef7766af97f2f9c51faa9dfe4af277295cc1c5f984c4b4770b6beee20c4bfc9414ddcd38b25321930fa47bba495feaa7121eee7a5f57eef01c159cae42784b5db77e07c9854947d0ff137e59872451941ed7e7309e84261325d4c3562ad84f59cab190a1d85f4be2478596af)
(br 86
(pk 9 28 0x6583a3e99cca9a83535dca5fa70fefd1677d3e91a86a0b6f1caa33fb61afd7b0f85dff71211b37904c9ffd138b466be1f4c1c120cf25130b3f8ca07ce24cc65b51e86796adeab5a5f4ab4cd79a72f32f88f2138d5c7dc300a7afc3ebdcae6544c7c483f71a4ca0e908fa73194bc7e8b1d8fd13a7392ce02c8433efd8432a570ca1f8f015ce0f338edf12ea7eb032f8872b98072c3e2e20ea2c973cd22d4082c6f5d46534ad6559673c8464133273c9397501052fa730b628eb0ea328cebc07935f8584e3b39f5f61033cd273dee13b774d57b2b91202931e3611f3c4e3b45c6541325f4f8bc92a5f2d2b93f486fe195758f04375d0f660832355a1f348555f1921309286f3295ccb5a4d3d92427a45b10bbd85ce73f25f1392bf0b2ea02ef06aca8ece79b303e6199ef21cff1855ce5a78ca337bb40709399a5e4b504c8352c923aaec9486affb8a377afcb5fe3e5195db1581419ec995c2a7f79138263e8599c3e73c21408f8e5a082afc394391861f2fa3ea2fde13bcbdde207e3c16ca80fad430a9a4f4e7bdc363eaad1e0abe3f1e859fe27cc8fcb556d0a6a80a353497d20464656efa3)
(pk 9 26 0x35c9d2ddc3a1f3219d73773e9c47c714bf7306f421c8395e32b75085f11a1433e2190ca539e21657a56a71b326bee3e3e645fbe3f3dcf3d22722e9aba5e6e609cf8b08e51f5df46eddd4b45c0718960096ae23a49e374773a52fbf54b1fba123a8e7e726ee270faa31dcbd0cdd66a3e2c22ee73c6ccbebc62106a95cc2772f703f2b947f9500eba130929cf5ee9d75b30e4744f5a599176101d498dcf4a301d696601772ef13cc227b8eee3b95722f6863f5d63517d87d98558fcae4139f1c029f80fc3e5d696b66601379a9fd5d4c27152f772fa147355eef0cfaf8be3d962d1a76bcd407766e50678b5de0f5a8c3192cc15760cf2955161386c0e5a75e4184aa9cce55196a7d26aef69d9c1919dcab66e5b5dcd40a3969ce63e83e03bbca4beaea1bddc051f7b301efcaae94cccebf8f0c86d54bca30545028625f4bfc59bea57479060f824e82fbc21f481a90aace93c443953a433c7c6d9897dc7f409d31e95cf3e60ab5c30c3cbd462973f79da27aa0c8b6b906c2338cbfca34d58e7285b982554e139299cdb47fb89746d232df155b428f1dbb32042720dda1b68cd2f7795a079a7ef3770b7f1f869eab1e6a4d59c072286ca57eef376f))))
(br 163
(br 175
(pk 7 17 0x2e334a28b309a2f488bf94625b8968b33ad567d96130d6117b793e353ba4de73d483f7cf4ac337a5c5f49f3e82f330d1098dee255e930878272eddd6d2f194ccc24df4b389e53a327c6c1a07b486c12d76b53089)
(br 203
(br 112
(pk 7 24 0x19c673f71c4f19e5c47dcf70fb6a83aeb8f0083c9a69fd5fe63e598e66da5fb03361a6fc67c76f25c4f14353b5dccc57a975aef5560ccb975751f41f55b5e7c6734bd4f407e91ad78b693efe89287a9e4529116291d4de9f1acca88febc8d7dc32f7f53d44be27bd5)
(pk 9 25 0x1049a30c0f1443fcc09218fc8a9f69ddc83b73b585ee2fea2451c90409218ff5c10eb976ec4f9bd05ae7a0f075654fdce3937ea2610bf495e70273d6bbeb393f5ae9f2293ce6aa4a691759c7724cc5138ae6dc1aca5dcb391f5334d5b84e8139fee25d6df33d27b772922b027c5ee1c48494865b4c37baed2fb79fb96ab68c64aa556f0d6216f77d7923aad1334aacddfdd1dc9e0189eba89af7e2ab794abef7252d278985fa74d88abe4af77eafd0cd3810f7d72dcb919571b00929144607ef3bb8652fbe2ab517bcf85aa2aabf47f33d18941e34cf8889f8e6eed6d0a097b387c26f98e2d6452b95dc7afc07204b4469721c8d69a7f53c8ae504ae3297591f5622eb91664d3387c47b4d513c361a457955b02d732f89e7c4b544deb6613ae4bec08f65c3652d181fb5d6e0feee78c42971e89730c33d9226f8a897778dd99cf4b92bcbdd1e40cf88d6dc7c777411af4e64beea0d1958a30fc07604d7e42304328a1b04e599c4f22a50cc797824e7df97626f29980e8267a265a3f12878ca1394a689e095dd71e92b984f435f9f97b34bf3e1136e7e32ff412968dee45799fe9e0951cb19d288309bb181b6af69e9))
(br 217
(pk 8 24 0x897cec7197692adab8c7d3ad6a59b79eea2651bea898c03811f472c15a80e759813287190407d7237afa38eef361d77e5e7a5a32a0ae30d47d86604d6197b57e30c072f1863b8f46197a3f4e17b7d10259bc32f547770d7546b26a2ecec31ac30fb46b5f84b1840c353af4772d1ed15864db69108cf5bb8de651301c7d41bab421dc87cf73d85a4f89ebb49a22b987ac2224d54f344453201eead1cbb5cb51f47e93186ed19695cf3d4687ef3ad00c4bdaf44a462d5532099a9fc84d767bae587453cb0d7530977794fd55bbb425e3630aea39f2eaa712521ba4f5e4bcbaa5dd2651e5fbe25d8c97ad9f)
(br 196
(pk 8 26 0x76893e21dc937a5a097168cbaaaa2377ba84e5dcb603a90de25f952e6fc697ab1d44bd7f6187c5859644138fc1375e916afc4e08adae5512dad0aaae309254cc076f0f8b5752c3265e039ca710943cba82f4bf6fecc5d65c75892513dac353994fa4d984fabab2c4d6eff62a0b6dea71852f384cec3b7a7f8be30991487d955126f46e923f5e0797913b3250ca7a5c80e5e520fa1b3847e7d01d1dd76b5999e9cadb19461a0979d613aac61b6b77d7)
(pk 9 29 0x1b4cde673c6f4ccb34107979084e434b90654374a90ebe92cd144dc7f5452ddc8ce99f1109f211f4b333eeef24a2cc2732409e23431f84e4af8bccdddfad721822d2452b974027c5af2f826661f01f3337765a3c65ea45e611bb19d290da734eee4b30cdd4691b6b049d397d9933266224b94ce3f338d355950f90de68f0d9dcb4e35dd5d986783cb43ec5513d559d6675f92bc81f4327cf4e7f4bb369cb30965b5c75b588be635918ee6ee32ecde7ee7496604fd22165bd5e6433cdfa1f115e9972f88bd9a66b0da7267ae1bb6809e711fba6c62dd50dae4e796b77193e32e10f7710a5dd980cb339e759e2826be84f4f2de68578de94764e3bdcf8b88bf9726d9d6d6b97e243e888d19d78137e73b3a7cd63b35fddd21132cb69068f8cdd10f8e5a555611bb9664a1af25a121f586183ba5e68a4df66230daea21cb87e87c8413afa3)))))
(br 151
(pk 8 27 0x1341f01da722a96fcab66ab27eeb0eb3704f365ece187fe7e9cf0302c0fdc6493c43ecc6797c4db69175c4b06a7339b8c300ffd170ab6cf7117fbf446c24b80e0cf25e3f3cecf5b41f18388ddc89a22c3aa5f27a3f11884c3d233ac86855333adf1ef1247f6186ce9359d6e747e4501d1e976011861b878886c03a5d1fac3114cda76ee8ee6b1f560e4f2cd56e5b45c1f9f5ec03c8c8fdd61f65c61efae725e7d6a25a7586670d93c29819a872d7)
(br 217
(pk 7 25 0x164d16e5b9c95b6749916b7ac8aa0ea441996d113516c21afbe7c4d6ad582c68b7428222872ada3459df53d44e25ef3a9463dde5a14163c8b9a8f8d134ec2f3a8c92bbccba3f3d4888b046510d2b1cef559f2eab41630a8cb8ca8fc445b3e82832627da14b990d7ee564e9a2c747e27a2bbd04a1f889c49a618efa19eecd475c6545a5c4f5aa26159bb7a7583e1b)
(br 165
(br 175
(pk 4 11 0x2cccf35479575c36529f2fa5e6bd12d)
(br 222
(pk 8 29 0x783b825b777e51a9c12d6a5af6efa30d6cc4bb94c3f68d651dd664bb4659d14d3bdbc6b32bb28c736ee8ee30cbd3f59d769cecd2ef369d2facd5098d99632975a52c974d4cd4971c14f91413d357651a0f72b36ee35d1797ab5ca96d3a0955156cc6b6f32eac4d529f0d8d62482bcf18165242f2455bb8aa86d442f6b6f55b4632b48d4b345da70d0fd051fad9b770debcd47311a3b92aca7ca44cef2680ce651b393eb3558f76732b66067cd48a16f977b58b8c4a3b8ca8bbbc231372eb8bb0cf287e8ba3bb1465252faab684e69f2922acbbc686cbb309adde733be7c4dced194645a222c137)
(pk 8 39 0x4b9abcea5729b7793c653990f5de449469718659a7c448a523501192f685da677e51664cb0704c591424bdac790b194d64bde4f4d4e232ab012cef8fc5b1c94bf5c1672dd94627fe52e3199725d66529a6b984a37aad9ae37e5019e328ca66096162eb97d35914a53e9733943f28ceffca2cb30d9b89e121926c73b045da7167293cd6275dde737699f96c5b8b11167351b82fbd368f184332e8ed675c16c4b6298ae6058ccd56e6141bca7c9fbcaf392615d8999c86946845b7d502ca484a1fa7c2f216b0daadcb6a2f26f5a823086761aa5c625fca518ec649992e9b55df5cb69e13d5534ce9a89394261361a21b13d54d627b09cac70da7fae45116093e1b6ba8ad0f)))
(pk 9 28 0x9a23bbae2eba9ca1b8fc8a99a7d7b69d567fe849e4f8fad627e013caf69f1d6a326b420f9a8ab6730fce569cd6bb6f1340fff30aec284d22f355a4188d3e329bc4d0f3088ed8fd1b82f5cd09d3a16efa722a2e6eefa3f4ba6dca379151727afa26843f457593307d1fdb4353adab89635e669b5b80c43f114b9839645922cd2e22a9a9c52eae9c9e0f8de8a32a3f7723481ea2d380edeb8d60e0e50f166db4bf2bbe1c446c4b152963ebac283a49afd6928ebaaf9047a73ad2e4f16efa0cb74b90c2af21bc6a737b27acd8282dc4472c47e691a65dbc469b3ddac6b22a20b7c46fb7611334d266debc1869769cc23402830d3a5958b93c5974374bffe1b833cd6f70d2293d60ed18b7ff7c41445ce3b1366d9c23f3e855517a29aceb01c440bae5838c31951707d75bd8671190902e96b91cf00b96c710f083693385b08e5b375f45d52f719ad14bc1f27cff789))))))
(br 161
(pk 9 26 0x4d92dbc867a567af6afb6de3668b55585abeb438d5ffadd9a1525748989fa5b3220c4d85f12d5be56e96d33c0fc4d618d9abe5dd9cacf183b35b6f1b85020edf18f184093299ebf30f489c06a8f6b9a4a57edb30d5b1c814389bcf388412d993d73afc4cb49f8775edf1386ac819992f984275ba6cecc1f4bedb21968c9bcf04e614cfe913642b2b7766a3c43f766f53b4e26b0c87cefd35c2ccd5a07eabc6050b2e908bfbc375d979492bbc7d4190e27029e931fc0a86e92ed2ca589df82dc22121b9c94f76c3a5a0fbbc15ae30992f9b1d3a1f2e787c5afc292d9c85a0e32ee37273711f1139ce5aad4399d7e167180221d2c4ff34812fa66a94965dd61c7e74f8ccd213a4e20f263e20f73899e9c76c09f843e4011f113b08f42c6167059b357c257ef2ef03e3e4a766e2766b57507cbfe721eee1082c2a8f98e64257ec2af92aecbc78c851d5e48640db80fdce43053d66aa9c6488403c9a3a81ede35af1f577c225db39cb4f5c473bf0cf48147a4d9c0afd8ff7)
(br 163
(pk 9 32 0x99a79fced0f5d441932e80e759cc8a672f69c5bd582588a3b949a199825335bd1203a700deef2096ff1380e5dd503dac6b515e07cba5fddfef2fcab66521b04b01c619684eb52297d3f92d9cf1148b4e6857977d21fdce99e85c2685cf1163d365f52e30e8cfda45984f69219667c5a1e7779d6b5553389888e50e314b321c703bf3456a57da4baf5257f58e57e663f9a58ee79bb99dce451a65deace41f4967c7dc0f1f484a222bc419d6137e537728ebf38780e359155819ee0ea47f7865ca36a4a1f71c52be6a638e4c8424b8097352129207dce95edb5da8bd09faebb6dad4a5540f7f8919ca5e8f498f5ceff39eaa2696c2eec5970d7fbc626af9c5332553f35bbcfd2fa217435f1ab12daac4cd29734ee7cd81a84e7c547a5846925d445afe52ff8fa7edb2adee86749ee68d26dbd73cb2c963df8545f128b85d61a6d989f6a522be868fb73a8f6b73b92559b2e39e8ff44b72b9d30e517c5ea4a64bb1767197f71c864d2e9211ee4ce7acb8e7b96cdeed0c7af069cf348b3a2aab293da755b085)
(pk 9 27 0x5d59a6dcfd7a884ec09f16ee51d707c9b6db0a1c5d50e6aab1910c42a2db279adfc15bb127b8de5d6a8f13639483242ba8fe7b934fc953dd75845a32e12e96623516f793bc61a26e0bdb0cbbd2bc79c237738a3c2fdc981f9eeb6acf72cdc2a44bfbaa80de4b4953e297cfe528f25b7e8f7371799433dc6751268f04e64a7a41064fdc7687095939e9f9692e4232523410a66d3dd5174399cd69747e3b135507e848f8393922327b776011baf7eecd9723fd274a18872e45a2d8fc78b4b32ebb476e75901d2e51e2174dd82f6c6101d8ea48fa025a7c688a6a94410b8c7af0af42f03cd3afdb03f5c99cb9b7353be6c5b5621dd8910c1f7f5a89a3d8e52d21cf2f69c96d0e2561a668b93c1f3f86ed61bd594b10cd445ce1c9b6ef6eec70e5c2144d1ed7bf)))))))))))),
(br 158
(br 112
(br 115
(br 111
(br 172
(pk 6 17 0x36b79c48e5de9697d5f55a1c979b18379471b52fb60eab625252ca4692faade67c3fbc5830b88ee62f631fce6c193)
(pk 9 28 0x1347d6f1b48126f14e4b13182b933e4db824ea54b8e3294a8e2c5c94182e727060df649eef9edd07f1b1c60b9f3c8145d8178937011fc365f306808cdb85f0722f19395f6feb748e7585037dc93b76aadc36061926192f4ba5f01d542f7f1a0d9f17f0c321e1b1bc482ee75b8e3016eb07df1882e2571aef9ac36a4fe26dd18e0f16ac3f995b89a2dd7c40bbec55bb062642405c977cf14be032558a7120d748721d1fd5a96759568e52d2e0b630d811331239b8bc0e17c871bc6d5c8780866a9df5d0838706a1e19629bc954dee8fe6e99238beae0ca59fc438c3108c907b15fd8337a5483b020ddd7df0be5d123f86dfd9e60c16dcefb77b86369bd4b3d5f9402808bc830f09731e21b4fbec6d5949b26cf131acabfdc5e1e3fee8834d9318ca6a8dfdee70951a6f2acbd498c72930c9c09efcf6e395741af7c50bdbad3abc1abe2de2d81afb90845bb71399b5ec555604f9493bedce2107bbcbbc91eb98ccc08deefb4d19e1ca2eb746bee3598bbe38978314b8b921b8d6a4ef866e482e1b7a02d8ceca38a7207df807e95fb11af258833dd1be897f23f9))
(br 106
(pk 8 22 0x5ff659512d78571582da1c4dbabf0294d0e97035369d24bd3f77f1bd1c3d4cc762b7f37a67b86c091c279b0db5f3dd16ce232492c55f9744c27238dac09ef2fb114b0507495f7ef8f753977f20c7baf8b6ef18a3b02bf2e8f76276255247a4b662bcf2724191cb3dbd8ac084e3fe0e6f92188dc5320fdc6bc518df8acbf3d1b9ca198ac4e4fa3bf8c706139a5e68bb816e9279c47efb20cc4dae7050da8e01cacc0cd88e4c6b2f8700f65522fef662c55944acd85cb3c156e525839ee4cf7e4b34bab2d5)
(br 81
(pk 8 24 0xfa09418344d85f9214f27dc6e0331b6c9b7f5e605ee6483276cc4c6b294ee9c377dc4ab5d0ddaaaba0c984385eac83cd0df0df66278925de2559abc5e2757c1a423b389c3c189354fedd2e9acdd271e07b6e8b8684e4193ab04c79c3ef3f3d784c3d6dd59066484e490d01925bf8855f9b0dc49e18ad173f80e7bf797b076523dc487cd303c9730e6359a5d0d40d5de263a8736d7936feb29c59a78e3efc4968b80d5f1d885f9e4aa5cb3dfe6dce713d26cacab1a3acd2e9246d47)
(pk 9 28 0x3063477819ac6e0f1d84b74bc7152c1a3db655260d9d66b7f2a9085f0c4da03991c4ff7fc30689ce48bc3324fee3a474aec1af7b92778c5e4ba0fbe95c2e4c1866bcf8f2ad2a34635f18a6782da3dc3bf17afcfe423170cec3bebc6e0421d533d2b92a977f20ca40cbf732e97e3a7a47559314d7e3689b1834efaf39884068f3197463bf7106ea4c66b4b8ec16dce0f70f270dc7556148aeb291c018d6e52699f565ed8cdfee01afac1876e25ee7257740d3fbbe32533dc25d5e9c8e55d516c8ea584806bd33dc900ea47f9b178d4b9ba16c0b75436872c666dc7f70c76032e9cdcedd0e9c35efcf192bdbdcfe7b9957dbbdf5f98db79a52c6ebf2931b6d5f09c4d832b0c556e731bd4eefa67db8321b2f6299b924ddfbd4ebbabe4da54ba4db9a3f64e9fbecf112a0dd7933de94b3a7f31a6ce1f39c397297bbb4ddf6e2fbf1a212dce1d58845383d4bcd0fabab9d3364e8fd3f7d9e22166b589babdd39cac9217))))
(br 139
(br 140
(pk 8 22 0x1bba52ff15abeb741162638dec92730a8a4da0558a50eb74f747856292a6ef9b84e66ea9bec4a2a8715b36cf14f07586ce4dd177711c714df1be62fb3794cb74a2c9509f9b845d20cde1349628cfb8198b52314bed382cda99e53d2317313469baf3cd7a1ea9f797b0eeeb15c1d6194b39b53dce2dd02dbd49773ca509d6ef359ee9668874afb79290cd2f92a139c63cf3313894adc54b3dcd9c9df0bab82c6bf22f99a4a9cab5604d6035bb742ccaf)
(pk 9 32 0xa4d8b1d05b5b9e8e56e9d638660cf7ca49bfcc270cd2586b3406734d87ac42f9ac6d628ad3ec1b75172ea08f525de5e06be56a2c03b706df82b841dad3fc31e9b5e4c44185d58f4882e1c36822b1ad048b77555ee8ead57e1527eeaf97ec60bff2506eba4a8a739483bed7a6a625925ba2b634fa02038bc878275a6a2c3a06ab4b89a8b0aedd1070ef416d6019bd6e24a0c2a5ece5f6142203c08758be186d5b8ac450e0a24166bf220e631d37d604ba41a1de456fb0a933202166fd9e85d7a92636ea02e1bc80ce294c89c785302fbafce18d190aabe87974f8da04f7e3cdea51d12cd9efe4bfb74160c221af3a9bd0583ff2dcc8ffbfb50e25b922a25439cb56c40e5882ee8371758af64185f0cc62e680908750f6e7e7f797722edf093784e4a99ac55bf9387ba2e988a80a41fb637e0dc087a3a940d830f5285435c32558309c06663c2112eebdcde492559a323ac7ce3020add41f21a1b55b397d9bcc1bcc59789841fba1c004e510b068cf26cc4ded3b5ba59a0b5e5f4f7f33cfc9e4ebd3dc359a062b7fa9))
(br 123
(br 140
(pk 7 33 0x3f9170e5177f59453aad1ebcb2937d86c456a0e451c5f741be31ea48bcfa3ff38ac28922674bdc83b9dfd1f0424c1ef8bce9bbe60b7320bbee24da1dce2acd2ddbb8a20e1fc2b15982c163448b30f17f78eccd0d299ac4c27de43c6a43d9487e955957a63141c5631dd188da2b20c83da83cef15209255f5e1fc98bc7)
(pk 9 28 0x791e474496ef4e65dd258d3c447166304bfb745dc711d241736ef98e3def930ec2bf20a0ba4b3e56e834582e6cd612c3f933791c142a73bd88e262f82cdcbc3456ba8086e3f89215ea0ce245e6c5d24f9b34e62e8a8418d123d5983c7645c4d7cd256e8e699a6bc368be3812fe74c7ef27c8e2b2cc1e7f1d0914eb71dbbce615668187f0a9f1ea0cc41b8b6b518ef57b70bfb5663a84051b70b4d3e03816ad6bf949f138f44772c1158abc70f779e524f27499173d208fe6f7920dc90a8563a8d1dc826eef1d39b3493ba7789910a3625b9b58c7f249be625e17dc91d8c7de7338b34de15ef8b50a9e588efcc2b7f028182f74c63c4fe4c273984c8317d9bf7ee05e8ec58e3a63f71d9be7f04bdf34ef9b13c50c429ad9a0f177bc87ef91cef9d18e04778d604ed16c4273334e78a77ee893ee2ead48e82172efb752582e9b5b8ece7e6e1874d6f730215fc2491ce6c4f2ef3751c1ee1adfcd5f05c58740cc763e7))
(br 111
(br 103
(pk 5 21 0x7bba19eefb942d3806e52e8520c0be605213c55f1960dd2051a637d8a436fe4a73)
(br 155
(pk 7 17 0x5b028ef995ffe7f17f99cf6a1394fd7b770570b4d1c05b62e7870296b7eb8c07970c461a8dfee706f774fa5cae2e3769b7760416ce69718673c391c2bd58bf2f75f0c5e4d42a1c83b7770c070d9b4321e4397bd3fca6e11b43456e9ef)
(br 83
(pk 6 20 0x175569998b394f9bcdf49ac18ac31e0c950aeabff5f8a617d17699be935837a77fcc47030cc320777a5c21e7)
(pk 9 29 0x7b862974775a91dfd4952ff068cdf6018c66a019f5fd5a8bbba9c8dd519adfd5aa3b8faa626ac437a3bfafb404a6a40e1befe216fa2e8ad67a0bfcc8a45711c2b931f7250f4fa05c694c56649ca4836030e29272338114a1cdc35cd401e0a386ca637604da3f879d620e5198c0582c1a1d804838fb3adfed7dd017f89b4183fa8c8eba658a6f0ad29dfff146c641fb6223bfe3b9fe073fc56fb03056154b394074d5fe6e40567bd10649c667d88e66ac82b0d56a41eebac5243615ce50ccd4efb7d4cc47ab3ca0857a580e21e0bd0db010a75238ff866b731b59fd8b923ff937d77d014d856e2b514eab1d68738a392a0318bdc662544afb9c4da23e2882fef7559ac076e28cc4e540561aad9cad63b961a9165a59befca50b75f636b96c1ee145ca5dd5f89ca41cabb5239c2563fb59ba723dd3902deca6b0d3f4cf60114ec18f4a6ac394294997f88593e98f44952c33018ff3615a6e1f98fec18d6922ea0e8098ca49af21a3f86dba6c2e748272fe788860892f4df53eba809eee2c094b92ff629e6de175fedc32067bcd8bebc02a6d270679ca8b6fb06e052e0b6fe6305d5f7241b8a6fa172e97f8340c96fc01bcc282e7a63ef))))
(br 171
(pk 8 35 0x477b9b50e9aa0215d5622c1a2e1569948e80e0aed31a359c91ac6d7f2c91fc691fdc446baf967c78cd36889efd948340e15f21b4c5f283be51ed32c929c3d6b175e31dc7947699390d9b174a483e4449c889614c7c0854f336038be698b939836bd39aad811120e9e283fb58523a3bb14e2c9c3617c6619e1875e38182a7a7312ff778642edd0c4da70c6d3992a6406d377a5f7fa549069b806a3)
(pk 9 31 0x11c4bdec7a8ee9ad6efb75e3298fa7586b169bbc2b8c40e12790ba7e15c20513067ba7785ce69f0f3ce29dfc31dfe1819a68732923b793b62a7c42c1b27438f524df4bbbfc74a8de617738c54c794e43c8705dcc4fa6f9c172e9461b1ccedac1a06738926c963b89cf78e71a73394fec19c59a51f0cef882c52992d426f320bfa480ce6c528fdc4afb73a3b94dc3193fdaf75a67419bce0785449ffbe21d3eef2559afbe74a17c3b7100e13d2799311fdda6e69b793dc2df83be9b3fb131b74a697cd652d37780ce8678680930be0e9ffbac4379c70cf49fb847191ad39628085f5c62108e41d56c7dc6ebd852fcf77ae486c2aff272e70f39c484c570bff73d2724c6e1534c4af6e703db8921b5abfa17c253ebd98a3d5f38b06e4a4814667be284e6f14dd2760915125291e12266f3ff7fc8933f12bdcc9ee32d329db8c5133bc30930539128491d6ee64fb86198acc3f20c8e1b09033681adf29942dd404bac08dfc51b5e64910933179cf3c19bce277c92f2e737a4b62fb9e60be68e7e0e5929abacf706aac8e4ce29b3799053f73a5396049b14be877a67977ccb35cefe3109bd030c525364e44936a57fafceaf63711c7))))))
(br 140
(br 141
(pk 9 40 0xfe18c173177f722d8d3427b25f9b18da882c596c35b1ab0a362563faad805eeb0de6b6e986736a7b749b49a2e75cbacacafb2cd3366b775b4d62b77d1946d6848394c06ba9058905a111875ac5f0e534d9660389834da41de9e4c345c3a21668f603bac444050d64f727de2add659f0e6b4d5171144b5a8bc7ac52e15668ac266d112990709f7ace7241313f3cda41c45de871b10e4120d9e4cbcebbcf4baa580c86d09071129ac9a9c4d77d861d636f69220af620cda365a8da2b2cf15cef8d5650aeacf7b0d1720bd04b20ba5e6ab65b5ec99de87531619341c131b1f5df5937b7701d6a6b158d4e6e57b4d517439cc83b13ecdc9b25222960ceca6ae4aad9ca33d7b59e0398c1778c46c7d20ebeae778624ce8acd63b20e5ee7dd0ea0878f434565b4cb6e113636821474b795bad4de3e8d4b9beb13ac5d6b698a32b1a6b0c98575d4570e5e74f365de3720e8e19ff04d07395c615c06ddc83974f4fd379d6ef43a9037046d69bec335a8dd562b078b)
(br 161
(br 117
(pk 3 3 0xb476ff13)
(br 139
(pk 9 44 0x5d483a987d1d0cc395ec36ff62b576828ed4fc75890767506ca7651ac5e6f564964c0ba101abcb1e10c9940a5e5a6b20ee15957516ef13535b72313073fcddcb6ce5ce8f4d94c358b353acae0ee96689a9083dd4c427046b4177e3d61a66099b94dd2710193486bd8fb652ea9af0883924c42ce29b199c2070984daf425e47850dce5cd0d0db9329a97a385e883db4d0c78ebfdfd5ed6bf891e529513f62432b1e949376bcce2e9724de1525248c825a3b8c35863b6b417f46be10e556bd8ca29ff5a9ee56fb1ad7b798dbbcf30a2ddca1b0b7daf6e1739bc2736b519250592c1b5ec563b0538ad1fe9a8b6257de7f9e1c2376b5ecc5d24cba5aacd718727e256820aef197b3189364cb476b8dde2b78c1f8ba0b26f71dae3798197916d5655b1052f7780c7613b57e78ca7d3ca5471107f23989a51aeda03629e52afc4f392c4a92c9521318f65b)
(pk 8 36 0x520749c5863ce3daea9201c0c5f719066b058a35e37470dc933aef3996e2b01c17e5678071990eb3ffa3f45e33432486e65bff06632dcd80e4c0662d88ad464d8e2c4e886627f9d7306629dfec559ef198bb4e63a277506665b78de79d688e875a3e886d64aa5737c586d8a05ed2cd71b92b3c7b32d80ce632e90a929ce922393778eae874a30b066bcd60ff7383bfcb3dee4fcc16b39252ea8cdee73f58ad5fe762913cd27e530579cba6265b21d471e1fa0afca8ee1630c6ec4071243e0936268f28ccea3b669ca526b1cabde816058217c2a59817dc6e20e62365a4c7a8613fb16dd45a0705958a3b5099b93a738784f34e9209307866152485f2d8f2ebde2d5f57)))
(br 171
(br 117
(pk 5 16 0x478acf4de86ef8d9a5706a41c5d82b3de362bcdeeef)
(br 124
(pk 9 28 0x3360085b71a4a84e20e4a422cf4ad67e9c939a18a33f442cd3d8923ee4df46bbefe759812cf82ef359de922e9b4e6527428c689389df249d62a2481c43198f50f8a79919deab8be1d6349219b1d533cba55a19cc4bf6ce6c814433ace424fd1b946b703092cd5d594fd28c6e369c4c8fea09749a508ebecc57b47706e9b34d33d90ce210772416c0777c1255ac1af315491b94633e479b27312609650d1c7f21cea96ab79a02f2470eac36727a5a8c42907113d1b8eb05b5378ce5015d64ac5d46d30dc77bc3a199b43afface4dcd58d293c99a2118f483909dff3b3c12c1b49c44df01a90818fb21c9ce624bf3007176fba492c84e6c9f3445bb3c070100dd2bda192b9be52fcdde7a73b277d65c529d2ef8cc0a7a730cd8138901b234808a6c82d8f369d654a2332dc978a4a964ba4a77c6db9645f1f64db27eb27669df3d9e6464aadc7885b1adc477ec8bfe4f3ce466a02b2b29c5280c950d325b9c5d2873585f97ea821d155b020a3a341e3ea1cd65d3980eb265b23948cad)
(br 115
(pk 8 28 0x165708acdc2b97cc55629cbb86ee24d01b16969aa1c75fd64e616f362b3c8b4397556c46e8eaa368621ac0a1e2e23f978ddf2e9ccf36792cd06f368e31fc5853a0c19a966223af265f2968e406ad9a01ce81a8e8d430dcba36aa9cdc90d78d9a3a47320d37bcb346564f25d77cb0c58653f916cd0ca6cf6238c58d23bf8335962e0d337ce722adc47bfb0666fc50d4e6e5f61b0d2eac33a77fc63fa1a90e54349)
(br 75
(pk 7 21 0x1288626b1407cd9caac6e7f92cab2f91c4a924a84886ef8859392a4b67116401147350c6ff3093bf542de36736a550b5abbe496727b0ba87750152555df1d0aec09cc3b45ca26fcc5619a0e177cfbc79a50cec82d61a91ab7)
(br 106
(pk 9 32 0x411ea085a5a1c44839d2bdb851dd014d8541e2b0cc0762b103c5700a24e36969b59820cdac1a653944143b5aca3b872b6e3a83cde37d709ad8ea8720e8e590d6c486ba4a86b141e923f814e51ecfd118c8fe8eba591ac525516d6f17134d6190b6b70d80851b9272907078cab69bc19bd7f45b406cf029d994704ac582c5191c650ae22ba7a41bbe3f9ae02243f3d0e333ab149ae04474b0921f1d4590723bcdf66e1654d43641da745dd60f438b248c5ac49f3ba904e53a410e57f748b6284e9b2519595ba6a23822b2fa0526dec8bdb4518781448fb4b11438e94de7a61ac2a8e626f1584b15df1be9b88c9483a67ba8c7464fdb50de35c13ec690c41d05fa373d16a428c690126aba4977c518cc1988ed62d8ac40a6e0df7028ae31038d6e5093e76a23958f41a1444efa53a5b8ea9a22e975204c3f52b75ecb66526e51888a65f20e28a469e682f46f175e9d1e6a5059a3a23ce4523d166b0b6194950b35a1c5247172c8a8d6941a642e8b405652ba4b79d9e2f7df3f6d6a8349aa5912c566fef)
(pk 8 25 0x13696735a9489aeb79d11d254e65a98acf92c2bc0a02798650577cfec5a3b714588d8a329891fc3a94f63ea08cd311bcf625f32decf0a3fae8c6ad5c31abb926f63a8da473ad5f5177d9caad90c608c6a9a3471ec6f8a2ea913524e912fa99886ac026fbdc6d269c4315f6dcf73d8e2839ee3dda8de5b6c35220eac562c5597da58ea88ff6aefa6c941ab4e2b2ac427b1112f992475a9b174dde5128a2e97c38ae8cc3525fc02f649bd7b016af9afb158de0b5606a939f67d1f6efab8d8d3a5f15a7ed378f98ba97ea807551e9def86d5ec56ab7982a49e651816ae24a47a5f496ccf3ddf0f651c718aca4deb75ec5a18d))))))
(br 111
(pk 9 29 0x988606e6b4b1feae8e31b4198e42b9576849a370ae3e95728d016fb04460f75759e4c198350301c2842839ee1189905fc280ed673106af0e748e5f3d2326f253f5366fac885eed39d2836ee41d1ab145b2ee1bf6e97c95f6e13d84c69e50c0754550cd4b3d86c36ea4179398df5f5bb9ac19a0d545b130d886f22695d0e6b399c6ca23970c4cb60ae4c29cc0638976a94e2684d356b08c0e88f471369df6f057a5b15ae414368d9747a368d02bfcd7354772eab47b718de0a5afeb14fdb2ad47ec15863eaac2d471a02e54774d5e561bec4c1bff1f4d650a0ad5ce7f65b2a961ffa08fa330e0f06cad4548a5c241c2626852d1dc81d88e1a3a600e3dd1fb09b0efbb500e5601cf6081a06ff79404d67f135ab2d8f5cd1c20dfe72aaaddd2c4a60d8d03cdd450e5505369e6d4fe7fe99e89)
(br 173
(pk 6 24 0x37f0729bb5718885faa03ad465ce29c396f64fd3f99cc126898a747c8da0f04ea8eacae326b3464fe6b7a03)
(br 115
(pk 4 7 0x1446ccb62b0cc27df36aae7)
(br 135
(pk 6 21 0xcb6ef1ec47e0e366e41e59f013f4a7fd69d7b70a1d6a7f311201edcef23a18cb735379e96494331937bb4fec54397477ce795180ce605368a3cd1d)
(br 106
(pk 9 36 0x2c32cf1f5a1439dff7769fa6f0ae75ce3714c467ff65d64b3e5d64751dd71a6ab0fcc6192e6e51a2e675a59e70114e6662ed7087499ac839fabdb42ff11aa20e551324bed3b3b251a0222d08fa872eb5a6c348eef0cc49438fa370af4f75ed8ad3b84cea3e9881c3a3149b50dcc5debdb4c5633a854306c1b249b95d5c222edaa20ef4abde87698072b1202a99461e70a2e3e8aceb20e186c53518bbd25f891e955a9fd315190e62d3bb37daddd27166a6a221b698fa99b4214d6053147219fa394dcab657b06ecb635dec6183ebb36b0a1392c650d8923165b3a4a862160220c3eb94aac46fc21f41734e13a58b157b252198b1efc4b871f71eef992a86dc23280adecbd10e52dad171f464eb7090c1446aa98f77abdaca5335ad47b0e471e851581c77c970ab2a3b94d6571a2eb535a4a6a03a1dfecd3acdf49386c3b6cc6ebd8cbbc7d5b8ec3e080d1e996da6751dd2449b52cf75a2ecd393c23d039259929917bd96cdaddf1bc17382571d97f208284ae7827f23bdc7b4cf2188bf145d652afd957856d5d46283bd0eda8f40e37208174215c0fdfd7e2b6acae15d40720eb30ed320f786b5d6a9f60724e80a6d25acae1fa1ce2f31f5a67f534d)
(pk 9 28 0x134d8d6318f5edc3f52c4571a7e372e8cb63647c392a778daa43f39d655c291f353faace93163c0726a6d7b76bdc2fb35ce3b22e0a3e898ad65724a6ab1a55ce7647d9d55c8c8f7e84c36d535a3dfd52ca687ef03754ef933bec33ed474b55c2754a64aa3b9daf66b3ecfb6b0d82be9da6698d7a7d89c39d67d991f67b1f9a9a81365b3afe7e57e2585f499d3ac75d51ee6850e874fb1eed3b7be47f78adc2b29ac764aa0355567f0afce3d016abee3c950d4050f641b8ba56dc10da32d9893b50733b8280ad43c034eb8386d54369325596c064d0ee6aeadb3cd890d2af65951e1a30d0e418cb9c36ef0da264d3e828d9bc653669fc950e63c3308c3ec7acbe625d0d4b3fbcda641cc58a5311fb9578443051a190d65b196c7d0d9d52556cce52eec5119ec19edc108f5949837850f053603d5de894743d6ace52466a8da67e88f7a151c4955ff09)))))))))
(br 161
(br 139
(br 165
(pk 8 30 0x106dd7b01dd2e12df42fb4f933984fccc4e26f06ae4a3c130b95b5ad1e37707310b2e91e15c2cba7d5c60a732f4a32d8b263eac79930309b3251e15c9e0c160b6619561dd95360b8357251ee92f054966f388ccab4d9bce7573df343b0636e4c61c11ad06ab6680e031763cbc8f0a6426ab01c143366bc8df63d248f050dcba9417194d893daabf38f3263deac334947701cbd19e03684be96545dd25f5a12cc0615491e130b5b3ab477685f64daadc2138ec867166a3ce60990d024d01d24def2320cc58a7dc26a64784b6b14c2af6295e27c98e49f9c22d8873186535bb59485745d1ddf8a33cbe989c3750bad)
(pk 9 29 0x2d458a4d6f2ba8affd360ae9250a98d1e5585829973a1ad56e5ba0d679cf8378de6737b8faab8c1ff9962833035c1cd9fe2a5d0b50c7d0b19490c9d86e0a94ab5a925364ce48ac77f64963b60ce25a331e0b73a355d44c760b32ff2df20b2f3fc2a5f78c334d8e8d994a5779f4830d568d5fe2b0ace9979a5720f386f7e199b5c615ad156b46c2ec40aab00c824c59e315b83899c5df412ea90a9ee92e4866d45a62e4857edd24a295a96f90f64a1520c4ffc1edadf662d08665d6280de5838f20969d8e9fbfc4728ed8374bbef2b70b70abed0a0afc7d5a83dfd99328f3eefb1910a54ff77b4282c67b988949f98b510a512bfe41f74d98f3b2d84cfb4fad06d8841e6ababedfe55c7991881c6be716bed0cfb1bb84367166859ca7d1077d818c5ce9a312b11effe731b50fa74258f73f7956bc725884d3e1b45d651dd58722b25fb57dfb9e49217ce2f7358ad36ff5a983ed0b1366979cbe7c3))
(br 115
(pk 9 30 0xc6238d8aed0e5678ec92636b23b6c531b136840e25f3a51b109e045eba23dade98a13b746797d3136c722138864e807753b3439fba18350c7dfc8f5240f8f23bbc6b5f0e65b0d61b1320e3732dfb8c4c82e560ac16c2b476d81efcf1b347b2f389cc8757056f215a9f70a0cc6e535b4c58e3522925b5f439065ab62cb629cfd79218e8ac6207149c5dc83a2bb72311591d46313f9f9e86030d40d8e93b3c714cc03d5df82bfe25f898197c68ec6ea24bab268e8357e20a03aea2b21ed92b85e6c1bb98c61cd61b24bcb34a4861c63c862b315e0adbff063fe41ca34fbed6d3d07c382e05d64bb301ad98669a88e39536cb67a0f13306337e2038a6ca296b2570b8502f67937de3fd88e429c8eef13731e8724737867fd8c310a564ccb66fe21d5acf10d563310fdc63736280d1dc43b68fe6341c533638992ac6e8e28d88c4ac6215debc0302d9b9fc26cb6625b275b3359fec60bdf8b2da5b935de0f29018e8666b05c1a8ae6c3df7c03162994927c8ddfe106bd935f6fc4c6ef1b94d6535c385614b6bd17786865b50e620a071362c2b431b80d8bf9465b6d8eb86be83a86e61e98d1e376dbee1d571dcd38516c1723bbcc68f594d6cdbfe7)
(br 104
(pk 7 24 0x24a38e9c4944fc935e616c1a7eab0184d263ef9adcbc1626331580de305e0c0f21fc979d38851b8f5ac1feae160833e70ee8fdc3ab3c4fbc1d3f82e72f9bf0070ace9be85c82e65b0a8568dce767319)
(pk 9 35 0x3fd1d56f1964bcc830e5719ea3c02e35f925255e3e70797894c82dfd24deed5b90e49dda4a84e6f0beb738ba4e56d82e5243ff0a9fe070a3dc43497f504d60b9c5d272bb428cc287e14071b043edff0838519b14fe3585c0b0e637be8c47934867f38b06b7190a7a5d1722fef39efc280ec578dda377d90c7d77cdf4b24830e57196619afc2777807d19ce9436f33f9c4f5ee060b31090c950ae728fab53586603b063d8579c1f7edb3f9c46431328efb3d7bb989221b8615c12df61b39406ab6dbcffc9567231c19bd6e24d9e257680c29daef8241e96382ea0524956fe44a64bcfe710baed3fad40759e5e93ee742f0a17afc5ff80cb35c6d1a08ea3d460784207479d87b15682537f5c2bdbbcc4b6380e157686692737ff380c49f71db865e51b479a346c4a6e11b86d0ee4906b8cb37f5e377c272fa82ab3dce81747ad4869483da2138b340a2a050b0380b850b77ce25d43bfaf18dd562f897a5de733f80eae5f87a0ad885ab8e8c73b0e45ee31b8939ec11fc0e056b20b9bbd83053ce40f7fee0ad05a13594d6a75c31fdc2bdaea07594c665b45b749e8dcc840bd7da493))))
(br 105
(br 141
(pk 6 25 0x177e29f9acf59c82d8ada7792339b06039678ac827b20a90daf40739bf8e7d24c0639ffa6dce742e9d1585c8be1c4dd24968e24bbeb7629aa2d9058c06ff1ab2370b)
(br 111
(pk 9 24 0x189c2071361cffe73ee3b9cc03b580d1cc60e744c69abdda8a6080a8e9265b05ca6e1a6a0f07f0a25c07874d7da7cc6b41770cd38f659fe583aa438d4eaaba31559ca2313f3a95438bfadb661305b31bbe52871a09d582733dc5dc1a490e8ef41b42959df0f46a085b35817fb14e731bd74b6a4892b73d98ea7e7b7d7f2506a9189fc1b5760a96492ee2b59e3739a386234a40c20aee358cc19c237e402c1a2e9b39af662312bea4063723b894eb28de2ee6e561bd8d9e77ca42e06a342395b1ad1cc9520c620b61a9740185b2662b269cd058c9522e32d118b88c7862dbcf339389beac6335aad9c189ac5c0e0a2bee96238ccd6e73ef8e66f06f7c14f60f641b864a8286aadc7ec725c4a15b9662e92da72e8f6c1a6be7fd7850fd565d7daaa6a36b42249fe830a2ee56c447ec47b3ed7ffb84a630da6eb1f45eb52ee19e416dce5a3e9b8eb15c9b052b016d8d50b8bc53377f22e1781ff878fe43d57a34eb71f406fb1bb117ffa5d1c6223af1bda89)
(br 156
(pk 7 18 0x626e9b32dbdca4f4b32f0e8e26ee132d8d635989b579df59936f40575ea4c52e034781d6ad4947a3b04ed3b0d04d9385648b92b101d652caf1efd817121b959e56ee22e81d5d3b2dbd55934174f9071b4a5651588968571b875adf68b93)
(br 107
(pk 5 24 0x20bd1b34f9cdf9e65b1b4652f60483019fc2aed174c9f34f60f404e2625c792aa2f7)
(br 152
(pk 6 19 0xe9075d3892abcc5db540f0d26947448385dd6ff82e43e680c1a4d60c83ae8fa312daa269d6872383ca5ee41c6db25582375e2f7a4b6e2b)
(br 157
(pk 6 18 0x9ff7e4ad00e74f946eff621fcebfe3c41f3f94da9697036af80da837b4369304ca1f85f194d64aa2ee7f3040673)
(br 106
(pk 8 23 0x7b86e00e51b594ebca6b3d6a3dda00ea4e0eb31d8b347e3f81c36cf9465a9da5cb3d8d13be3b1274389ec3dad0da24bbfe1fccb69f0538aca1d52b51ef4ff0904979d3d15948d0a224b3293d15f7c2e17c78da4a3fd7b1036bad7c71acf17c5b07949e9fc0b95bdec83ff0cf996dd22b14e32876cf0d5905c99e9d285a311439ac26932906ab53f850981ced80aca2b7484c460f2549456edfb4cf098d1b8766a7172517820e989076852ebd8da1c94d17f3a88a1d3532d948ef85c9a5332d9bc3535194446e87e0e20d2ad4f5079cc182d8a5ae855ee1a711da1d2e24fda4afdad431d5642bf6bc81595c2171340b63b1eb66d3adc15e8c7fd3523c48be2d8175a3d45c98f71d5d70745b7f9ac655a84f3d5)
(pk 8 30 0xa68aac1aad516d9a152eee90959efa029b60c371a2d733fc0d7b1d5f6106763d041d3f62ad7406bccd4752751750292c21d38f62f69d56cb680aca9f3b5c63d2849cb5429bde70ecb89814cef3db8b5e9883c3abc2a0db226c1885d20746aca3e884a688ecf4d6261c8485b14b260b7058eafb04bd22616c60f9c8366b7c40af02dcfd8ea2e96737eccd05b1d531be7b70d53a66c561767230600ede7b4dad37dd2b51da0967a57f))))))))
(br 175
(br 63
(br 151
(pk 8 25 0x1df1ae768d44b7ed2841b368f1066b65b64a1e44c38acefb9d9d4544a0655198248c45e6ae526a15749c497fc6862e4c2b7fac89b9ce55ac44b9bec1a028b9cbe674c791eb4aa2ca2be8e5c9cefa0c33af2d9cf352562db00397fdd36b2c19365b196cb2ed410cfca89e45a3c1606fe3cb2d8584757ec25f5af27f0a929073616ff410f06e680d62b5a217d05df0ffe6c9170b82bfd92fff85459155ad53dc8c550be69c9310b127f8358e8c0bad1d355fe3dc7af)
(br 106
(pk 9 26 0x8f3a36cbacabd80eb3309914d4a31ac741e8ee518ed571b12bf8580f3ab21702eb40b9b80dac31f52596d49de538702c74da9a14ca7ccd63b1f4e0e74f3165a872682f543ab24ae712d9e36ac35eca339c2e2b6212fb836a5443a170be176a097dcfe8f74bfd9a7eb067446ab8ec4c2d646ebdc1188da315ad115a2ed38742e51933823718d5c0bd95974607275f89fd171b83762e2b2bbdf62b66af73e209b4413693798abf987ff359494be1b4ac83fb968dd223ba48ec6caba0e1fd2483d12d6223f36bde6a55fec707e7307a35951049b5823ea1cc475bbacbee127deda41cb596c4fd5cb304dd1c298efb859071b8acb3c0a8df99e6a60f1465647167b733e79f4836758b342b35988e9b4490e327418630468dfdcfb92d5bc9a857473dc545d23253dcba6f4042759e12371ec9566adc96ae0d1b56e131e255df2e8c6cfd1bbc7f24b46151984ad9ff117b28219855364a5d175f7571ec5617208ba921222ef4782e60ffc5f1eef360d251ed3a66ff3a058da35dea59e62b835283ca6223777c7433119e7fe5b9285e880db2151b56d1eccb671fb33cf4be8b6419756a59efd51891d6af)
(pk 9 32 0x1e3248ec9f264a82e1de922f3641cbab77384cf6179d0a88db617ce2ce53eefa1dda49cd0781713ef3f5e68f60c10b9c4d3e7149ff22e598edee9b130721fd75f6ef9feab59e5839ae1c463abc031b41ea649d1ddda1b5245fee01cd8a33b0da4c8f9f4a4d79ddf442f05cc535672ef924fe36c949451c5e0db2240e8d4daae232985c2fb346d32d80dee97ea9df4be26b452269ac391f4a365b7f94c6eb28da3650a7d04175ad53be871ec831c9871b85f52c951ec06f3afad46ff75e45cb2cb6331c574c18bffe3b8b5f68e0019a842f797caa5af7b70175e8ba6a49d0e80935625219d131d40649dfc21c8f64ba19bfd7a6a17fa44625f5b360d3f88d2eefa516bcc95541ee90be5d1f67f1ab72507d901bbeae2009a19f1ec3dd10192897bc171a0f492cf14ef318d94d8adde494b9f61b749253ec188d2e8e5314cda0f22f54488e5a4c32da3f38b)))
(br 56
(br 162
(pk 9 28 0x7f3bef71b88bc6bd67b271ad18a33f9e8dab777c0d042a467a3fb5010ef3bbc79af1b42aed4168c43f6b247b4e5f536b71ed2f9079c5f6b552968662306946ef885f95049b061f43673beeae199cf04f706d89d14c2aa4522f82ba305f77c99fc9b68d6198bfac1ac975f6ef833e75a597b96bedceb6b83a385df768ddb6a14ffa51b9c6d37e8836aaff6234be3a1ed145c94838dd042a72bf8f3a27fb52d5fe4b72de0a6ab8cf755a98984eae137f18e9cab60deeb47f0996adc6e88f7273dc37de727ec5a7bc140593bed1caf9befb4dbcaf1fc94067be0c8e17c4ed423d9e71631107545901a02fe79d52cb11a3fda9be8345477ea9187d2f5bf2d95406b671dcf231aab3f9c0305443563c3d895785a3e8851bc8fe966a8f0ae1573dc641db2ac2c8e1564e788661a82475594dbec996419bf80c53bca3db6b4b0d2fa3bf)
(br 212
(pk 8 30 0x552f0abf3c551a86593e9ef93bfc1ef19ee6d06d177acf6d8942e0b17ca31e51f260deef11320aadf968ab5a238dbea2520bb0647523afc337929ac88160de25109a4eabf99e6f3678d079e6f766866abbc95746dcf72aeee4a6fe91cb4335fa682c6faf7936bf896dee43251e6c1fb953b1d579ec9d6e7896eb40cf34b92da355eca6802c7564e728daff2adfe789ac2a267f553967e829d42962c8eff6d85578076e0b5355d8eaaa1b43cb446243fa557b6685f5e4c1dbeb7b0cfe9be13c9c64af3d83795b97b799dfab6696adc6d435872b886792d20efe4aab8712e0ad4abcbaff462094d0d83291bf3e29809051dfe4fad1778f05da82e55c3c3689203457edbe7)
(br 232
(pk 8 19 0xf73b442757018dabf091eefef2cd5e411364e6e6686de7aa7bbce720d1d39eae12bfd19a62fa2d1b9c3c8fc9fe4f1e21b9c97d1b39ff1072cd5513f85bb4063a438921c3c8e23f35ef572c93fb0475a36d7f018e97e4d01668ff575521fb887a7208a641dfde203d4c49441e41f9cab7b1e2b28fc7d01bbe3c74c9abd85ca3a12ae0ad51ee3aa31d7cf442fefcc9f84d9a14e8666f9fb96b619618981b6c531b68887fe395fe6b9a5ad167e6ac379dec4fd1f9d6ff36e98e5359e84b9cb5ae4a169a7cdf7f86683878eb98f3c875897a111d4b1ad6a3c36f3b6c4c5f47ec36bc8ffda4a82d35f80d44bbe8e5f)
(br 242
(pk 9 28 0x85da76fba5c62e50be19b46231ec06db6682e8f3bf646d04af1354b1ba5d3ff60dd2848585f11becbc7dff89be4952adbd92ac06f3a33c80d666cb3fdcab8b2beae69feab0e5edb65ed8b4dce978217a54d9fdda09166d8b8abbd1d4befb2612bfcff1aed3f89c5c8bdc60bafd5619a3b9273eda73b442ffe85f5723ce80d46d7cabefadb3f5fe371fd28749b1042bf4c28d7f072adfd4b83bfd9a66015e6d02ed30daae5e87e8dd8a3d9a263ad32fe1d56fca51db4621d8755bed9aef6d89cf8e4a2bf05f91d22f36471fbb346d47b9c3d6e1acd60c33404170a8c6ae25ed7ff39df53238c61c2f83cbc4a2c7895647517e721bf9e55a54aa55b139de2df17878c4a9c6fdb96f9b64068bfcf97c3116152566a3cb225da47d5dfc0d4beefb178c2fbbd36231ce54e38965345b0d58697fc847673e4065ef06aab0c5194cbe7d1ea54bfcd12f8d256ac530f35c86e9fb8250b5e9f8577f4a48f64fcf97cfe3a871ec66b79fc869729f773fd91fb62ae3a0360ca6ef5ffbbec99a73bf171d05d1ef27f24ecd4040bfd81a3ec6819277fa52c1de56e2366837dc1e9b5e4d4f70317c3a0bf3d1f32d)
(pk 7 18 0x3123f77cfec5cb57f28415ddfaa4d4efd50d66dfb4fdc7f250d497d792fe9c15c1eefaad93dfec3a125efb472a8bc49e31e1a8f629f90718afd4c744a31f3576d917371d61760c2eafcfeb7622c808793501c7557fd9afbe7106e70b940480931d08ffc5e9416f72540c279a73c782e0068b6bcfe9d4a4709d3645e6a7f5bb9c6d1)))))
(br 84
(br 120
(pk 4 8 0x31bf65b3f807836680e5a5243)
(br 162
(pk 7 17 0x6ca6337fad17a38b06dabc6725247a2704745e1ece975feef554a2f788b5fe518fa22f19745e34747f3129079ad36276b441d4bce513b164a73dcf7832c935261ed6bfc636e4bf939e6dbfb77c7fe71e2be96608031756fc821de7558f)
(br 242
(pk 8 26 0x80278fbe0d1687239fb6600849749a490d439ea1967063d83c4c0d1be81af1189d112cd8de2f4068a6d0600ea8be17fe7c1106a2765f9285f383406131617cbac1bbe3dfb8068fdb035ee05e8fd9fa73bd6873473df80d445f8bf75c6ab82c4bbdf679a3c05ffc34929f416de4e97c1a24fe0df74daf3dd061dacaae19bccfe26fd3dd939ece73defd361e03cf75ff79a0f61ee7fdd1ef5be0d11ff67fb2ef8999a6f295fd519297c834d92464f450c66d53b1ac485fe914dee1a01931ecb59b6e310681abef3c1ab2743668a728f8c40bf5360cfdc3669b64ef701db8bd05df1b37bbc63b14e7e906f171)
(pk 8 31 0xa63e835365a6b410cc4c0d7127d256d433f49b2cb89d6942f71bf624be836723d8b2128d01be76433789601cf6ee425787b0f2d00cdfe06b2bd048e2355d55dc85f29132d1632476db43fd886620378ced3a5f85c12ced8079c867938fcf77ef3f9c7f0b11855056495679fa3d9063d54170431a820bbfa0bb3cfd4fa669faf07a1fed9c938f9c0b9dbbe0b23e8aa8402c9cb65f3cf6cafe0c07526f10f6a251c9c4d360d1ec333d60c4c5b9dbe7f86ac92fd14ddb825fb298c9ab8eb359a5d5e6f3c4a6ed1d294385c9ed54be55ef86641925837f8987697c2d0c06d5b25949efc168e1d8909db82c744c9249ddfa21d0f06cd91e2ff487f0d5aafc26c46ff7c4b9a7584e8907e6c18c6aa1d3e5a5eb7f7))))
(br 125
(pk 6 17 0x3342c7d3db28ecfedb0aac83d57048b432acd8abbd37c34b555fe1237c3c6d1df24f80e79b147058865d55cc7c91cdf6da3e5f07b0b9596435decb64f95717448bb5)
(br 170
(pk 7 19 0xf25eff3be3b3ad18bd1e75893cbfb6ca56a4734e56090f1df4a3b7794a3e898ea475177d34872f5555e7c748955ed039a22b07aae121708e625f91583dde17cf7a5aa92bfc1729018a688b0da5e0347b6d55fe0b86ad)
(pk 9 37 0x66036f4756a2ea392aef5bfb96659e2a3dba5ca035f7798d0be0b032a9da7caa94ed5aff81ec6a1d11efe548a4ed16b41a4b1e21ed8f11d0186ca49fd90e81c6d12ba302e7e2413da27f66a93f3b1c569546d0a6eb1a1986ebc7b0eb516e8c75b615119e7d22d3b728341a1aad5da3b6d8545388fdc1db073f259f27e72807d1855da9f3b44bdd64b7340b8967e03969029f8f0f721a05a729bfdcab229a947ad4b21714e8c3a764a80e9ff23bd6a522f552faf4c5ca5940e5b9d6d9df45344d1d557bbcad46d01d2f83ceb158f4b7554385c038ad890ee50790f6a0b232c8a944e834494565d18175adb5e288b527965b50f7d6536e49fa95d5f0b968ddf37d0905aea0215392a7bd7d653f52bb46b4271683572475c4f759537c9be68dee7b3cdb82d670659cd26eac80f99a30bacf2c9d96e064dd110d8ea16f215df9e5991c60675ac8ec1644b12b3c072ddeeb416f2a0137d168ad48b5012e9d1a3cfb8b7462d19f6855b60d3d16b475697079ad9a0bad45603592ac483566f31d1d856ae2cf90cc76a252513ae4a6c2adbe901af143798f7f))))))
(br 84
(br 189
(br 115
(pk 7 21 0x196d0e525e999e3f73842e3593bbefb14e70aa91e3332d930cb65e356507196c4d7d02d44980ee76b03362860cd45c4f1e693f14f0b34c5a665b1c7edb60b9df7d8f687fe45cfe5203bc66b29beddf21996f467bb46719b)
(br 235
(pk 8 28 0x7d9dfbf0ae07fe03bbce649e8a6a52225105d880b61a59b6c467fa2ef69bb4e6cd122880ffe7b06befc6198b8e8a6a2262122f945e9337d948efbf03e72cf9b2884fb817196efc9865b1075e637e6fa49c1a247ff73fc0eed067360be8c16a25ed6395332cc9ff3989ec11a3ef35a091de6fb310be03738482e0fab8ff769ae7da1112907996cc50e15dc37393fbf05ce7827dd5ca24e3c73b86ddcb360ce6c0bb42d0ffe3f3e7e6fbd5f988e1d90da1c2c48a4987a4cc66273dafbd5)
(pk 9 27 0xb23952cb226673b251122d33ffcc9cf618b9f39ed7cfe43738490620c351ed9c9757eb067ac714fa33cc7ae6f13ece6e749cbcf9b127f712bdceb23a6c1ec727c1b9c8b17e0ca417de1ec34fe714d9d624f40c0da24185f60d3e0d1263e04a5de6b77cba7aed1cf9def9a01cd65fb13d263591eae39eae038fa1b079adde32ddfb0704515e7ffd94ccb60f293d77b8609e727efc4cff6b39e0aaf1e7f858e782f4332cf784dffc311ef58366ba5817692a17d64a7c677df82e08ffc49c302ebf625f57b3d3c40cb2ff20cba41d04334f8f6e190cf57d52a8b21aeca5aa72bd110cdfe70c48f5fc7ac677f38f7460f02f44e19a365b05cf17ba6c99c78998df97e8e32dbedceffc7599fe17d105ccb6ed29ccc7b4d9274128f385952cf58c6b9d367f1ed0407a328b107f16bfecff28c2f9fda2039fdc3019d39adb08e363cd63db9c47154d8902d784adfdcef02fa318fdc7d01c2c441a24876217c7b01b9c333583eae5105dc37f9ac982f8f77a520c332cff9644b0617c2a9b0b3bc2c0c4c27ef56cf)))
(br 196
(br 90
(pk 7 24 0x628ae3ec57393e35331d49fcaba0c2c3d315370c3514ed492d1c16aa7b18edcf31ee88d60d1dc41d0578d20a3a7cfeb76ee976da1ca5de738e35446f4bf558cf1d8c7462e0b6b4d90e05d131cebd29113190f7ebd8f5de16abb850ea65f8a6750eb2c423aa11bcf864c13f37097835d32fc711626c19029f103c32967b1c4eb774d924e1a8e6b4d685f)
(br 104
(pk 5 11 0x16a897f985b4e7e92c62173596d26aa0de9)
(br 50
(pk 8 33 0x2e8175ae190c957e1c568b335c28b6db388354791ffd0476c70981ab1b06f1b864a7eacf39a2ec728c074fffc8e9f47ba4170a71bf1fdf0d672b5381b55e8ecbf872fc9d962178d316982d88692741138bd18c17794835febc74c625998c4bdccb22fb1c1a9981c62bfe19c349266e1ad0bfb0c55bc27b1eafcbf253a31ace38ffe10de197f1e1670d68c79bce28dbbada599ccf49f6b4b948a71178dde439d34c0e4ff9da14cc1a0d5e248bd2b8bff2dc9983e705a93c66b73bd0e85d8d1)
(pk 9 27 0x128ea3d9a0d114fb4229cd6523a1de777d128a485f01c1a798b4173bbd07037fb3314ce95e1985f248ee381b45e81b64988fbfe18d65e3a47ab84a41d7866ef1d4cf3d7486b8671aa1ff2b925a11120eed3886847fe88e6b1a3dc33d5a7785fd91aed24fdb06db39a1c744c5e4fc2ffa3e9b60729372715d53ed0a1e8933e73edce3a820d3b01ce616876985f1160dff8e17fdf0ce918d7d5708fe82e2ffb1a9f467a1ca45f8175ffd77ec8bc666b21c6cd78bc0c17a29abb58e319c40774df80705ed4e2601dcffc5faf825ff38174917d5ca27f4a3ce3505572494ce2740d73f3cf7a0d5973c78b76ee17fd5a9cfffb05d573d17c3076437fab53a7d7e0b83547bec331309f4a1cb2f476a944feba48eabfd9073d4f8830b817759d9656d5552d04335e1a9579c1a7561a7c177d835e8351d47fe0c1744927a0cc6cae1539d965ce0bf99e64ca2b3d2178d5aba406a2e22c86ae7138538e345e6aae770c178f8fd8883a576ee80bfca718eea2a709ddac1bc6c51324868a76e409fde10c6b22d7e3a1a97f1e5b51f6a76213ab91f3e7d85c1392667b86b6f3c0a7298bef3fcd57ec8143b84275b968beea7b))))
(br 120
(pk 7 17 0x1e90c063165b3f904a35e20f440d74ca4bf23ad1a70996f061221b84958e49768c5a13fc10794cfd3a6b17e359ad0a1d041e4731fbc839ceef60d2ecb6219ed457b027eb063d84e03849283cc5654621e98bd4ff97e82123d97aae7f7ba6ca7)
(br 90
(pk 7 24 0x27de6c707a1cd6825d78c766f87f16bf2491c7b8e4cc7cd18835ef39c266d2e5f2fc2ea85edb9f710f341d3e7be181c8d079e7b4cc1a971ee96cb6297fd20ec679dec2f5184ada3b4b8e9ac41c2c0d66c92b43a4c63324536aa60182c7b3d319067c25562f830996b841a1ae985f)
(pk 9 25 0x5ff3cf8986d17319250483b4dde16c718c397eef69d9238c48393f45e834b6ae20cc603ad5a1439070d94a0a7ce610def38cb77e3b541d62c701b6c76129dbf2383c6345d6386bf35b120eaa0f0b7783ac41e9f9b74acb4c482c256ea270b94d3db504638e4cd3fbfb0c7f41b6d52c751dd8b5c9e6068f23bbda61075aa30ea49df0579ce73acd5318660383b396a98f64063d1b18df866348f59492ce0c5523bcc865009acba3be755d063d161fd65e932ff6c1b4f9e9aca41e32dc797e2e88fe20ee13d238edb51dda6ef358f6bc4311efc2dce0d13e18164dac29f393c76470ca72f2392a926846cc431329c83cbe06df9e97e74bd96d68abf9979ade3068b12f16697e3fd7bc6b49f70da143bbea81e2b955e37a25779d91c92dfe071febce25991c76ab9e81807196d24c662aa74b70d2491c6647eff518925c675af22f3f4445d785ac86d6ae1bc69735a7db62424aa8571d1eda697deafe090465b0d3a1216a2475faf6ef1b92fa37e7ebdcf8c462cb7a10a7e127f379f27)))))
(br 196
(br 135
(pk 8 25 0x11fa70b4f80c6e1b4d48f734706f3836cbb5b62317cd88f9a4fa50e9d90eb312a98739669f3a34c4a3769fdb623592f0b0cc6e3b0d85cb2d628cc4438d3591c2facf1ed56d3bbc44075e11e711dce1b77cf85e8e3bf60b368e5b3a941735ff00eef1d4fb35df3f82e36a6d48e647f0eb6979fce54d4b329238ec36ef76b6c1a6d5911935166b7a3022c7ef7dc91dbb4b71e85c838da038dcb32dce82d1dde01cf8d17cd9fc1a3db7777a7db652cd60fdc3dfdad)
(pk 9 27 0x6ce977113bee370eb5d5da67b9ed353dc0e1ded4d9cd0e0364e17d83293adfe03675d2d9397d0e519e4a3760cd6033effda6bd8e730be2d1eef156f4a6c70606ae2324874734f922c2706db807e33f4539adb5e18d78dbde2856e873f4d674b79f0bdee971def9ec0f76fdf3185c0b337bfa71c7dddab23d8a70cbe364e6bc52dc1a2c17ab93331f2058e229fcadfdce1e688f834aeb2fe1c45fd82ef563dbcb6cfe99b881afbbf105e6d688ef23694cab8b58b6ce8dc0bf79dfc37db1f9c16fdbd3ac2de1525e7c385e0bad1c5e964fae51e912cf79a7b3c99dd477deb7ce1071d390d6e9a8fa75f26ea17bd1c88a1d3658388d8852cd37dca53438a5f641c06620d58379d4a6bde4fb29fdcfb769d05feea5b863a8f114098a8401f273114356fb1c4fa77d0c76570bec858be7b957f6ef70895be9b11bfc7b64ecb20b8c3f29c385f2d35bb46fcd854cdffe702e7a3d7d817ef4d90ec8c61cfb52b73c8b0dc882db06ffe90b077256ee962531945e45a128c5e6e2f871d2cc76e777b1d5))
(br 141
(pk 2 2 0x156870b)
(pk 9 32 0x11cab82e36ff01ca4eb77ad495c30780cb24706bd1168c1ca7e25a9a5f97fbc6221d655a9158b1a15a8c05d59adffc251835795d42e731d66d06cab0ae0bbfcd8a40cbafd98bb6475a2def5efe0ba660f7794d2f98becc659949acba2f3f8bffdc41be6db11bb4558ad3e35dedb2914e6b79fb82fa5642ac6af433fdbe85a2d2706ad4c9d0dcc0d5e5b9a05e3c51a5a251e73ccf2b2eb77c75a0e7317b943ad076ee7a0f21a8479a58e41ab306e0c17f9453a3ca5f783734f7fb0eb1b3631368d1f7f8c476b738171caab4d46d591f4e259ec436b586e96388db652972e8f387e36dad14c1aeb2f70cd60727da305c62436ee2ce6710e62ec964df1b7c92f8be2f1b5b6b405d0c4ebdaf2b3cb4e629e6f3ff893fde403160bb340b12f7049b5ca3129a925188da531b00772d916bfcd6369286fbe8c466f7c2ea1036b46252d6d0b2d8ac122affd368f5b0e2d168e5a5d5abe998ade6467a1b0677255ff80e0d913bf67af14b1297c7bee47ad78c57de293d17c091a975d4c4d65277259ff2ad68a63c8ff2792e96992293dc49191ece557d20e6a7e687290731fde2bfb1eb14153afbe2b1f291778178701787173ce32d97b1d5)))))))))
(br 162
(br 140
(br 136
(br 139
(pk 8 29 0x3d5dadcfeb720337c9213eee3a53c1b6bd389f2e4c5e1f8550107bb347ec43b75083b2c141e9f1777aacbc3d1f5c1dacceafeb845669c5b5b62e909da9d39c8cbba70aac5761836729686b78b33d06d89bcda3bd89bb9b7ec0ecfef90b496824f70b2c2fa6eb66e4656dd38dab0d5f13972541945d586b6ac4ad90a88475eef237d7ccbb706d0e0aafbc855659cff841c6858aca6f446379b41a154df49d3e66e8da4d482aeca83b84368ba66a5ba50e1077afb4f298adf9e16972636ab64a83c15765f7b)
(br 123
(pk 8 33 0xed4389cdf2680acb142a731befe3daf8a59dddc2f6b34b90b2853d65f70f4fe82e507ceb158ae0824edc14924a8085784a67b0c6de661e930d8b89ef741c137a3aba1307f7a4c2cd6734f629bd011ee6cbd8984c29742a808189459b105220552c83e9874f7ec41eac27f4a5474930df32caab3acfed3ba83af4447d15829aeec269b5ed68789d27b1d5f37d0e56ced7b05135584ca7972ac6d0b0a9253641d8e1e79988daafbdd6e4a876f7bcb706cfdd05ca871ede6c55d465079bdc90a9292576ad92aef749cf745327af)
(pk 9 36 0xd56137aafbdc467bab6fe17d360a6391fc81b7b03377971ec658dab0e59b368b3c92342f82dd8352a9e255d09da8b078884f756eef1d87bb5bf17683e36b0c3736ed3a788c984fa4b7033cf6a353a48bbf8463750f6c51dbb6d45bb5ccc04fb7ddd336392494ba4f86022b7d8ca7584e5cedad83c0258dbc2e94f77cb30aead8ed331eb5974060f3adfc953a101117db749eee3daea4aaac6d41052eb2d3520e13490a9d69756c76ef870ab051b53c06262d4b6c7f3a55b4bbb4ebdc06ba92be60b76ff823b4e834b94c1eb57f84ef6ab5d9beab641dde9e4ab6dba22e6036f6cb558faf18f63680ceb3586d360a2dde2339b6de6b75e130d1fc36a96ee59907310da1ce62ec83d1a0339519ee5b1f436599ad0ed3a5c5b782bbfa0f8da1bdd9663b312e8cb7f0a52dbdde709d110d82e1c6ef6bbe6e421768d2e9962c0b76a41d625f67996b7ff00d24e0e6f5ecbc7f165d1d9375b5863213f92b6bb2977cb90ebded9d98dadb4bbbcc50e4d8d9cec86b377e788b6c15010b291b49ad)))
(br 141
(pk 9 37 0x1d21a471b42b2c0641c6615d19e329e8092935267d8991c6537e30f6019328eac2b7106c7202a928d56bd83c95d603323857a5961a94ba7c10dd7413b7ff0fe34c556dd4916249f40ad6ef1dbcd1e0d9e589967f7b93254fc6dc131b6b1ec7f792b3a63cb71172cda559e85116027488af47b255565b9b7be24b36aac955a9d67f404140c1e0d79a7836f23da039c8e2212093ff09adec3293a0d2b725822933a7129c6d2543a7b20c79a79aadca6bdb98ab5d5e0281899cd67d905b7826e9e10146c748fd39b4e9454cc7f47b774cca32cc8b560f925bade65bf78ac83857752dda7799c46eef621d7bfd87a730a9775edbb9fd171b829e7f725aac26fb1da3cc9229c65cb720f4ac8ac83aea6297254de73119d64a479d3dfcc268a7ba49c4a720a2ee92579aac56153f8dc838f63cc415ac7a9706e3c83adcc5568bb4d4cb23af71067f1a47c96479ec1bde41495ba6d783d98978d9d21536443d8783d0ae959efb798aca307c8a377793dd1fc8f23e5d560df30a3b02db936c5de47d9e6738a47f49cc464935bbe9f57)
(br 161
(br 117
(pk 5 15 0xf6cb10bbe3d717b85495e6bd9ee4d0476ecdd2ff)
(br 124
(pk 7 24 0x84fe8707c8a6b279780ce6ef7b8ec2a6f196292a4aadf99be3db7755a5f09c33057140fa927b0e4d6f1ba433cb0f79dc459ec522a557cec8112819d3571ccba65ef540a8e2b75498d7fe12a030d82924e2f197d37d8a7b108edfeeccab3226b0d25ad)
(pk 9 30 0x8702d5169fdd2ab4f4d4b7732cf031ecba1b2f292aa1cf20a2d38ff83e4556d8a31568b26d970ef70aa900fe1dfc7d07f161c828ac52648eb5de15255e6b872397d0cc5665af057910a2dbbdee15257fae8a7a47fd5af99671192f7b92854fe0643b9b783f9ac5957fe92d48e3e4b7afacf2afb855a73992d86628c7ca48aa15f2032e9ca5ea30736f5aaf9d96aff4d8df255d2babb3493b5cc06314f59e796f439ca5e527ff317a0925e9566e6ae050b2543dec4a4739a6a323b20cbab8c3722e8eb5e64dbd79157572d59bedde1cd66323b45d0e03058838e5fd1dad3d2f656497e60dfdbfddf753bd06d99568a1074fb500b6f53d05e6b66d6278b3abad57182ff12affa20ddf15dde6b79058575a8214b3d16c1f7b8dddef2b8d0e455a8874726dfe153cb588ada7bcaae2ae2e0f48c49bb511d6a48365ecdc7b061b5b941f1ae2e55a2b846b55da82eb6e8b9ba0ee17a1754fb71bbfd2592ad9b1406d72972b5533cab70453fb2dfbc4a560dadd8907a44f35817dade83e59872fb10756d28ac41cd7ee7698c118ff8b7bdda8d6ab7dab7d22ea86baa15d493)))
(br 111
(br 171
(pk 8 21 0xa594c9406795ec974c56ab1ec6d0576f5d53306a28e5470391a75a7835073c65bd58f65d06aac8ace47b44b1b548ba476b2cba46d412ed51a756558fb6594ede37c66ce4b7f1b14719b1fc854bc8dfa708a6f678d3a59ac3322decce536c5116cf38c5c3fa9b2b457dc9197bae9147d2093c7b15bc6fb4cc7d45c6a02ba91c0641d543636bd1d2357569ab6bd8a71ed33358acd35d0ac285b696347b35fd814da22a0ea3)
(pk 9 28 0x10b14e67114e0547e6b068db4edcaf8b3eaf4ff8ff53c0229ab069ecaaabae8b71b5b1e3afbca54ab7f9466d06d0e6e442b75d83c6d5959eb457d89bc7b74849626f15f9472a8d55adc396991517535d41f1f4a324a6ab8c1eaba88b4f53c6d1468e067910957d2b711ffcb74e1b4a37900636c337daaf606a55560d2983e06b547188e53bfdd98e2729b55f5ee5c49c2f651dba2e0fa79be907762b20e5d249ac6b0b6aba1c64e6ecceb0780dfc394f5553c01c5d38c12c56aaab11a8dcb68ee55ad5c69a8474557041cbea7a5cad9a96628fc376efb5314b4f0e571a2e5f4b720e1ca3a5d55577b2ae0336853127b725b467a7a025d0bead8ad9611a3a5d5636bbe11d3e2efb698517b6b0cc5c1f56c6e3682aae1cab5ec5bce351becd7fd2dd2bfc3697d525eed499574045219e7aaf4b24bdce232350178c7d20e36ad52e9e621246948d901a2873a4a6a847e9ff3983720ee11f57b35a8bede86c9ab9bcaa8f4a64507d963d1f46d29bcea6b2cc6fd5f4e2b7a741dfe10d50a6217bd2974f55ad4a49c1))
(br 174
(pk 6 26 0x8324a8d6574dcaf61aff404f63c5929c36be47818d38d9d83cf792c3a4c953f8bdfe3949a3d6dfb08345789bfd6ba62f188ddb9deaa2b74a2a53796874eb35abee9410aaca9)
(br 106
(br 171
(pk 7 29 0x531b9a5a662b2384f22bec6af6b0e0b4c14360ce2e497e641c6e4afb8f06cde9c53816d77024a28cbfa54367444de34f1e2a250957f0abcd26d4228d138147f0d825145110af4965c41a3021a5147051a7453afe3f8aa49be5f04ac7d1f702a455956dee3d87d4ac7d52cdb96e3aa2a4d3af6b538aaad)
(pk 9 24 0x7abb0925f6ec450e7283c1f20e6b2dc9901257be896ef9e4d571ad4c51dc1eeb02a4eb25229315a77f48b668f4a84eafa3f5d4be8d7bb8d6c56a47ad4d3b1452cfbd95f97c636e7489506454b8fa4cedff3fd4d51448f1d2ea55fe23388574e24f48950ae9cf5daafb777b9c524c4cea0f0a12a36c8c6dc496747b44adcd855eee922931451c6511439d6bb2284e9a92ab20f5bdecb4a420d4b780a127a7bc74154f8f1476a97c13e5fccb56533adbfc8383d6e1d22b10e93068655d5947743a95eea8d8a5a0d6abb438fe4be92a2228ea7b93d27f9d295ee5354a2e90d137da5ca5e63da6cbb9cbda2f6929507524a444765ee8bac74a4b00949fec8a37bb712f4602037ccadf6a48a58834aa48543adce212a922677edd1e47bf81dfb4f3478ecfe276d1ea29b9389d0b8c9bd28d1efdcad4e2374f16e9e2359228f7cce354711d7e2b5254b72645115fce49ef98f35d24bb59cbe7b47d259e590aeb28aaab7618f4953ad777bd3c13a4d3b92b54b9748a71aa0f37bbeddd7b4049559239699))
(pk 9 37 0x7083f8b3275b395e306c4589076de9d17779c95e0d447048a94a409c1311b8ca0f229ad0e41c3696d437ba87fab97a99de5f544b9d31372e0e3b225a026f5ec3b76c02aaf75d63caab723cd35b946bdada370cd54c4ca2615c83c12ed4dc3f279491c3a760f22d5869d787355779bf4ebb3b4e956bfcc3fafba8c94056e19bc652afacf09eff7b478d4a8fe4cc83bc6b59b5a14dfcf3532f95b11ef9517adaaaf7241dde5e6e5291c9523ead0123f839a7c0247d92ade2596ef8961991d59c8eca2f5ee3f3c4c8476b7bdc11938a5f2d29c7f5dcaa7f51ddcd315b5e2f0a3aaa64e124846bc9d8a455107aaeef3fac9065384229df726f1a6fb820f77d6d38cd36f9c41d084df24af555d3fb5f379e83dde64905a77648df3b8f1fedd283a5e5355078a70da524da94977b627d203515a6151bb6deebdce0faed8aad835e6f720e6b56c6e47e991797189928dec7b11b6cff049747f7837b50112d90cc76262f0f676710ccbb5729278755b4b93120e5f5e34043516cbbabe6e4e9fb6280d6ace4f4331d9bd331ad25a02cb0183d335a9154c7b4b96548993ea96f7cb702a48f60f1377aca025dd54b80d17ff)))))))
(br 161
(br 104
(br 102
(pk 4 13 0x7663ea17219b14bc2cce4aabbbc8ebf)
(br 115
(br 229
(pk 7 16 0x1982b939982aec1f779ac67d4a5a302b1032f42ad417467b6c4d8a5c616eac02d9e924e56b5c61cd59cdb6bd6786abb992be86eac450da92ea4b73517b6b729576a0b60d8833ef02e62140a6b326285a33c62bead49571188e4bea9a705d6f7e05d59e31b5f8dcb347)
(br 240
(pk 8 29 0x20e0e53cb35dd6e7ca2659ef9e05e5c914a611c69e37b73122cae0d4b73d9669aa2e5b8d9d00e981a967d6d07ab098173145ecf031db67b06277eef22e1614bcc1a9394ba95677cae17106a5a33137bdd7b14adf0665cb92ac4fb7ad8c7c8a43500dc44f13f8387b0b7af27297d09ef4723fe0c4fbd82dbc4fabbbc2d8835e332b605bb3cc4e54084aab767ed95617741dee26a41f5b5ae4cea9727294d7e03311a770cbeadd48f4333068e4dc1c036f2ddca2c0ae1ed814a52a69d1453bdf8c375b5938175b92ac02db205ee32881f1a67b8629b69ea77f02e075605c0326db47ee518a176dd6c7fd3156b7d3bc6c43e7902adb4dc301d5836c5e435f5)
(pk 8 26 0x26620eaa3287109fcf1b7d7671ba80bd55c619b066ebf2f05067172adbdce176f4a60a5e8360d485357a302e763582f78a51c60da7ab2e32aeabd37b10f660c33160a05d060aec4b339e0e4978a11f07811835dc98f9512c0ade3113c2e27ccd6d45ecf02f7b02ec1b4654e0a535aa359b8a5073f872bdb42c18170a4aec6ac1ede9ee6fa0c7be41ca2583e137bf071077b1bf1c6ef14b88ec27834f3076a55e991edc8020bcbed7a4ce560cdf4ae6f68da155c55ab62ef1bc283e0547b700d2a0d4abb52dda7bdf8c2b0589ad4152b84f56130b0525b4af6ef201fa9ea1a92bb5d6c20c8ea415780305f0695cdf20dce05f8382df83a80a1ae66f48aef239302a914a54f51b85cb3f465a97b7f2ca172395832bd6dd8b0fc5582e6b56efc712f6c3f0a87db)))
(pk 7 25 0x1eaab05c29da62d08c462158ad0e0c361605fccf7f2535433438f579eece05527465efbcd1df892f7e71a30b92bddeaab019feaedb104e5ab9acced382eb29ade695c947b410b70ca15b6ac826b5315bf714ef6e569cab0b8ab6b2b6848a5c64f6354ab4943841ca659bc956bdeeed377d5d6a6b2d525b624e0cab526769c170a33df93)))
(br 203
(br 86
(pk 8 33 0xf70581af64198de67ad18ec8713f2d5c85b2702db4be9cde85d0bf940cf2deb65156f45702ff48e3fdab839e6c338883ff1bc3e3fe0c7a0a0660efcba94d170ae8fdced386cf57eb56321dfef55d516c764720cc60b4f325aded682fa4cb2adfea4632eb156abdbc8b052ad8ba41bb1bfcc82ebe2d20debcea8b8de56a1ca2e297ad091dfd5a31ffba4a30577bcda35e313422d2896ae01b382d54192e96d579946e9628c9d68cbcd8b16c1916fe2d20dad8e4af45ac7731681b423ceab61c8eef0332d44b290cbddea089f5f798511c4ceea872d4129b84f762e907bd3dc298de7572aa0828d8475b7e55a08fa03709886d0e0a0f3b0c80d8a3b239cd0538de78312703ccb393)
(pk 9 30 0x73a55d21f7c9882a7e97ae0c8fe3caa1619f5eccf188305bdd4b147baa60ebe74f9255e60b033f852635b0ebd8ef16bc63ce3194996e77b819bebb48322aece6b8c768723bd5d36a0b4a556716ed996e9018cc7863e6aede018bf769ec56b55533aae388172d05ee922ee8156cc1fa99667c5ab57d8e1616fb92a1632822116b8b9c40ffa3c7d63a93d6f639d2ac647a5306f57ff4b462985d16e7ff7ab1c9c0f31525f880c1f2296b2cbbb0678a4b1ec3d0525f729d58c89458b44e228a65b55fd70c7b250b5fb99d25b5b3dce6fe57d8b4e4c60d2f932d7257633d6c9866f1b1cba1b3397b926f249a724851602faf68c6d3d53d6fd8a8f9ee01997aafd0554267d766db78c427b0656aa9d8275655f78f2ada7f30b4642eadc40a5e1dfaa52ae8c0ca64defcf68c924b5647dc7fcf7e70282bb5ad9694a3fc8498f39aaeed0b79b9c16b447ccffafdeaf27bdec0afedb3fd298d2a18d7c332f79924331e79d1b14fe6347c33eadb55c164c8e5ddfb1fa527))
(br 212
(br 59
(pk 8 24 0x4c2dfeb6acb7ad9b65613d384ef65f8a92863aaabe93fd2a550baae056ff9ce74cd56260b949f4f53dc0bdb9c456d0b1d6ccfe52c1d5924bae73255948fa375a8b46d1c7fd573bcc103eadc773fcb511d4aec8ae75ae905c391f5a3872d4060799671eb56bc41e13027d019054a3b872b8d7629f703f9cab15384a66673bfa1ca3b96883a8ef616859978de62b7bda80e41fad248fb0e133ced417478d9d2abd095578a525b772d3faaf4614414f4772547d098520f90b53cc8abc18723c7213f302e41052b926330cb884d284fa45bea5c6ce3b0c83d1e2b057095629829913d15337095c85cce2cd484f4209bcedc0fc76972b666f249282a3c7d74db419267174929bd52aaf6dbd)
(br 77
(pk 7 30 0xcdb30b56c54eddc156d2cd331c52abdbcad4177380fe3c0b818e6c3f31bb33270fe8b62eacc6788f6ad9c5e5ee38b9db9719570e7373ad5bbaf6f2599ac170fad0a92ba576d199c419683dfe5260c6c6eef0edfe295a1b0a19afb4255b89e63c0bbca51662a47bc92af7ee7bf9873cbe705bfda757de6e95e2f35b1864b74754f357)
(pk 9 35 0x2c338bc9eb5b7988ee7139e57bf73dc99ee713f8177373a1cecaaabe8ce9ecc1ca15aa395667360c148e5d20d5f1da1d6af2e73215767b9eabbc15f2c186dc2870ba3b89e3b20c8eb5107ff02fe40b8530626aa41bb516d4b9c03715dad11c4739aea64a4b3c0c53e4e251abeb505738549477ee2d2928d6af55c63b16ddbf88bccc156a6b38855d24a73ffbd4762db3cff51a0df81e7b8543afdde1c9fd1dd9cfff319c39f9d5d18b465c97abc9fc896f77792acf5eca30539af01e470d97b9d8338ad410579b475732dd22d325ef75ecd651bcdea8278f46c60b7694bc974833dd57da78bbe558197525b4e95c1762956a4ed53260ac1b4354fe8ee18aa42ca60f0cc66aa3f45c14e62785dc21b2cf7f6850e1cad1eef541268ee1b4394b2e719c48ffa45ac65505cba16948241d0e0b5ad080c1b0b99c1583399c5d357156ab96d0a082eabba496ecf3ce29d1bcc03eea410bb425a53aa1b2a853b107358fabd9ca87339cd575c6e9257abcda128c157bdb7)))
(br 221
(pk 8 29 0x5eb50ec7318faf2671cda302eb4bc2cc66433f62ad6b8bbc5aabee2f4705dabcc795a877f16b11542ef77998ad4ec2a5543bfcf5e58a44b2e33262dda92cda15ed6989e59c5aaa0ba0ab7831698819ad7faf630c99c2fa45a763143bddea0f4128c93974e2f37e1df98ab5e7a0b9891da30b45c3966f3748ed04cefe14bcc67fc56dc2d6848e15d6a5983d04a30b318faedb75524ef779190af39eee9ab90fb6493fd7e4134692b3d5b2e9bd57319ca1754e23deaf3954edb67f2f7ea7fbd4560fbdddf23974fe1652e73143992aebc05eabdaf8efb58e77e5e2d878f)
(br 230
(pk 9 34 0x95c1ad3120d33d67ae333a5f3b4f6aa60f46afb14aa42257c816bfa5763b1c333d5fb8b5cc29ef6192aad43996439928c5bbcce17799558ccbe70f67f76ed9e4540bd5cff4a1cea88aaa649501b868fb15570ca579ba5e63c295a32e90a98cc4a379af6b53fb6c95a1306aabd575dfa8333783e55837ce8345b792fa8cf6280c64391499617ff0a6ad7946028816b68447293262ef0e4b37917ff86655af6b3e2d8bfc6b45df9ce63fdf8b748540bb3a082fb86e72cd1a9cdbdde8b82ad5a99ca3266f55f19cc81ec4fff279f702eba7fc102e63830ce8417d2bdd502e9425e733f98160bf9252dab82d5ebf01cccc4f4fe5d56d05ee176a991cc5495e62de755d8c2d0a2905ea9fe2ae4865c2bdf92ad557a091d572574bcfd43fdcc19e15685df55a62dd3893e0c62c3f77dd9949ca999546c89614da105de75417df7495589560b84829386de8d65a1f169ad7185c912f96c55ad5c606bf2ad1c33a9568e30dfd5c6ef5b0e5529954cbcd9c82aa471f4f70ae979d5c9814ab3423ea0bd057f9685a176f18e0c636a1b37c63a35ec26ab05f3254c7557ee73bb7)
(pk 8 31 0x15652f27a64c545de83e13ab32f259fa73b33d8c6d4de2985ca4c754559e9bca5df01bb3ab5b2a8cc528e1b167a7f39ffde7f98851579c8ea277e057330e7fc77007fe87605967f19d18aa4dd9b4ed377a3bb46ff671bc29d57aba01b9fcc7a62feba5e6d383ebb3182e25e7ab9e578ab26675daae5b41fab8334e18e9c3729bb14bd1ef2c3650aa97662e255f25d988502d887c16cbe7142255bdde5345cf57bf71afb32af4c70edad31b883ff5c2620f9a741bbc0b7aa4149ad))))))
(br 175
(br 143
(br 139
(pk 7 28 0x496f2b52933a83cd61bb75943b8593a66e49bd367a79ab6e14cd938df07d99774b2c0de764e2a607fc42171da353cb22f874a46d109c596e9fb2497ef29b14e53ee595f819ce1b254bac9c492e929079ad88b70b94e0c7fdbbdce29b4d4ba49597db0664b50d925fe36aac67465aaf)
(br 109
(pk 6 18 0x6bcbc4e252ab2502ecb7692f38fc4efd944fef691f9b436af7db1cc9cf35202c40bb589e2f8becb6cab6393068174cd6df217d1f0aecb490dba3)
(br 106
(pk 8 22 0x1375b2ae49d1f37a029bf3bd84edfdc9b37898ccc7253a137885f26d2e56c9d91bfa451b1cc90e8b8572f03f4d93d618f6353a33cd6221718fee09fba79244b9d404f9e5d0cd369a88ad517a2b2aba3e698dd3545d6a22bc3a27cbfd9b413ab613cf71b0eb1ba6b4b5e6d38a5f2bf8358699bfbcca70e9f69736afc47467ba6cd68fc92d1aca91a711f1513dbe1701acbd97b9c496ae3ec6a0c8b6539fd45df1911aa8cb86c456ef728f99d2fa0aea2a41b79cd57eb5e7)
(pk 9 34 0x134b8a747e3a323ff3ba42a3f84cda4a836cb9273897d10b066f115b81ba5a7202a61ee6c7fe7036cd40ca6ce38a33f88ba796e064cc5b6fb3b79dd2d1df86d6b25d5c993e5ed4cc00432beaac7b131a4ab2dd26b77ced3a8cf439bc12dd5c4d5b438d10cd96f830be2be35c920e060da20549a8c5120c6aaedb0ab069b4cc2f80e02638da80d90ca8a55f85c531b52428e96597bd9eef113e78e8cbc68bad42abc36aac78f38dea4e2e98f851c0417157c08cab6b53e25bb49e788596710ec0516cfe312fbe02e7525c7cf1fb8649a894529ef64f7595640c539a9257e378558ebc698f830dad6ba188de3757312d6a3aed77c8343bed7e1728080c55d19e9aad5dfc705c4d1f0b940474b207fd055788fbb40635642e50177cde4f2f7ae4834de7b2cb88c525a0217241a665e0bcda886f1a684172e97a2e06abaddce4bd90a85ca0294c747d378315f4aa29277fa5a3f3))))
(br 164
(br 174
(pk 8 29 0x1ee7a8fc1e4f2cbae96ab7d854b323b065bc5cf63495fd7072cceb7dd2dea47e3949a6a75f92b783821337d83d3bfc55deebc8f1e2024c948f493204e0fb9fc16495b9caf560d79eef5ff6cc3cbd25497dbfb2e47a5c4c0cf2f53b7388f28c4505837fafa24780cbd463e1fd78ac519ea642a6f5d7fbb41e25a22ae5c1f19efb738ec9f6a133c9d24caffb8ff6e09fbc963fb79d67b818bed58f63fcd96dc19ef1fabb2c27cb6b52968f4f2afce13338e7fbd76c45c9abd6d88bfd7bfa471347ad23e57e083c335955dfe4ba3)
(pk 9 30 0xe11be5a37a9833ec37c92e7979b23b5aa8884a5af1af52dad92ffffd02fefa479f34b649793b4605b1eb6492f0a75a254fb6ff9f712b1edbbd9eedb5f4ab9eb3501894a3bf65925804b5a31efe59621254d1c96db7a96af97cc72d6df38349573aae8f298f8538c8ed44a49ef568e08f57f4be7b97d56e968f97b5e41d6aff17c12f6adf9b2ca6dc7b0937b06fefea5a68d5b43bf9e7c3f0876cc7c021a3bddaa96dbd0948ff2e41d7e823dcd8bde46e8f0bec80cf357fb15b492f5b5fe6475a791ff0957f310b06cb20ca5df5bb1cbd7e8f9bc6893f64f0692a5217db6e9b68352f4406f13ee5f3844cde9a9d68f0d28cfb9755de67b107852ebd9d92f97bfb439582dc28fc6eb45e287f074606dabd507289bd2f8f52557e7296d18d1cb94b6c4e0cde9c5980a9609df88182b66cb1947971e39bdfdfe59f32fc0c7f0ec9cd957e76d88f44a44749126d43fc797d7aad5782ff5e1fad306f512a3234f77f1ea0e3070548270689051ff31eeb664c03c73784f5f46bcc1b1f69dd22b87ba4e352427573dd4579dabfff17e06abba4d3af4d8a77a907b2e72fc100bec0cb54714b15d7b9d68bab))
(br 170
(br 113
(pk 6 20 0xf2adafefdded3ba5646d41263b19293ca09d639bc6fd5cf75e0efcc7cadd56d9a75ecf26d6394d1f0786d558a7b6c781dd6fc8da21f5)
(pk 9 26 0x144b54394d76ef167791f4b6850efe83cbdeaabaa0b8f91f5723fb6c73fa5b7e19aabb7fa09ee351ed1d587dbd82c84bf7fa3c4fccf55da53fa34f7f96f75ef772fdc4bf0d9a7f5f22ae82e757c7bad8cb2ce221c7024fa782c7ad9d299578fada5ed5f1ec9387f49dddda0d29bbc36cb06eef458e6ee7f326f1cfe6ae793b2f67165a08c858eea87f1aff55bf092763e4ae14edba76ee8f9f452b492cb5e657ffc7b47c0c475a9424937aaebb411d2963894deabafd551ff3ab6da542572647e0ea147f8e9c6ffaad7c9eb5612be496da7f72c2a77123e3e5ef009b65c972d11eaeecc0b1abdd25d1f4955435a58f78c8f36834ec49ff132da410d5edcf4b07a5de61b46ca60b4cc6ee5b193799d52ebb7f1fefcef265be42defed857c6bcd523a3c4dd23e96a932c5fe5e60378cef53ea0f3f2537acbabeddc6d724e213033fba4de74c7d5c7fe772da025241bfc7b2069fe3ae9f2bff319129d892e52fc98a6bfef23edeb27929a3eddc2f898dae977d5c3bb61d3ccbeef8f3ca9107ca3f1c23fcd5779b6b6d79e5696aff135f96fa97e1f63d2e5ddab1dea675d091))
(br 173
(br 141
(pk 7 28 0x27a5b40638cf7cb77c6a3eb72785f379069bf184f1a566b7a8b7796466f34679a77105f9064588b0fc0d89b067179a5f47d6e49d011169ee33d7aa6c008357452c4d6e06b6bcd8305cdbd483bbc939ac2af280bbf1f964329f05ce8f)
(br 136
(pk 8 27 0xb4065f406db05c64833ad6d588f8b80a09fc5bee153061680974173fa48b5367b00c67fc32254194bad16fea2e827bd5ab57c3072e49cb0b9fc2b6ccb0c1720eef70757c463c796ff6f3fec9fc2a4907511fcc32cfe237a214b8b249305726a9b5af30abdd87ef24d8f49394d353110bfd649260cc8b5a91de6f205c55044dee7d19649bb2226da765975eb83ad4896c1bcdfe15118991c6506dc0c70736f71332743a49e9)
(br 116
(pk 5 11 0x32493fc2dd2bb587cee9248599a255bcfb9472cde3d0302fa3)
(pk 9 24 0x1e834ae4bad388e8d36e15c67f06c1b48047aba41d61ad4746f29d69360660fa44660c54cba2323d111e6f5fe175bad4b4a62d6f2ecac1bd20d4d9d1fe88c8f554b43e88d9388579c5bad738e71b7a323eb10ac36a2aac1fb9d22eaaa6a3eadd19eddce2ffe759378e2b4beada758ca8bdec3165245da2f783e44d9e85c0697dee53260dddc9e00203b71eeb906f0096e835463e61680d3636b8d7d7f9c2d39eebea08faf1bcd2a6eea24937bcde301b9c7d43ae3e0e412b2b683955ef6a1598e721171af45b6d4771bb850e4720e707b54d8033d1b2d56a354de0eacab7bd860de9192acb6bd5534e5a8fdfe9b5728ee877788400c6d5b2ce2a5971e9cab2b13ffd80443bb96ed386f96599743dffbbc42afb7269fc8de7a21f2d6a6c9229d5f52d017997d79999ffd215f15fc62b324cf39057bb988ccba984dadeac1a2793756b54596fca368730fdeba5fd7f91d056a4c65a0ccb5dc5a93a02f357c469b2679c9362f90f64bb7f083b7c8178d04562b941ba47a4d5f79bca035b10f65569208047fb23d92af310a88992596061fedf9c9e15cbcecb0217cfe3da1c5a03b72e96fce234dba5441be4cbff2ad5a5b13dd65916c7e4f73990b8b))))
(br 185
(br 166
(pk 8 31 0x742510a4f9ad58310b275daddda351e24d1018ec64b8ecff44c0aa49071b5831dac80c4f2c3a6b5aaed6a2e45dc236af2785a343928c15e7bf32d7ee727aae49358dc6d0d86d5f5647e5abb28c744c9fea7ac7c338e0ea4aae287fa315736a3b92d913279ac3aa363c10ead4b556b20d73df81dd420f1b40fc6505c22acdabcbfc729959ea8bbb4bc5b6ec716df9247f6cb390ab47e4b2a3169249cd8fead0aebb2c975dee91365937831ec832510fe745da921b4340c4abb0aaaf9c3beb7cef54789a0978f60360eae77b78065f1f2ed96765aaf69e73e38928f99b28abbfc4f3bcee960c4b73655e33cb0d29578f82349518b7d49b2673afcb4be88a16596eb5eb761246a6cc9cf8f33)
(pk 8 30 0x2fd0476b6e1f854b5f774aac4a9ecbbd19a1728bb6e6751d80c0325c4aa4fdae9396ffccbdbfd44426f191d86c0482ab1d74b4e27bdc7b9745c6d248ec64997e60689bdee369ca5f8d658cc7c51aedac1b09d15ff7855dafbfa92e7fb928ba0ba526c8eff2823addc6d55893ea8b9564d1f37d5c19f55a60dfe2def74bb476267b9d5165a2ee747f6cf25f932fd461e0dfce9b749c583abe396a347a170bdca6ab5bd139596368caaeb22cedfa96af34241dbb892266d146ec9224aff279ef17d864977eab178784b5636c04e95da9815492fc76335b37b06f7109c596c9d56952c966af8e20264de03769addec75d85403bf0d1daaf1f8f))
(br 194
(pk 9 23 0x1b5542c6d7e151f42b9ce05de9b817533ac17fd0fbde05cf62e1bfa8170bff1cef71b8e555a9cb7d39ce0ea5bf97e5411f4748f313691eb78f9eeabb0cb3fd4d72b71b51eff4cd7e8fdecd3a6c37b53af63e9e299e6b9369ff042e1e8d0bc74b67f8dabfb6bddc2b55ecc0db8da25bcb68c1723c40305df4aa12cbf12d58b905ced382e8fbfda3133d157026fa262b8da6e39eabacff250d0af78971e33cb704028f415b9042ef58cf63aec84c0859bba9ad504d647df97ec41b6e0b3140abe605fcf7f30db7b14d6e42250bc718f971177ee5c612c760b7a92c7b69c6e47d5cb75a73c7c165fff40c8f9d1f4168f88d96d3aadfe828fc7209b5ea8e05c7b0d69c6e4af50be99b9d7b0b3d51da13fa47ddc17365a1b8ae0d068191f1c598177ae745d057b248dcb42ea99)
(br 212
(pk 8 31 0x6ee095a5ad6f7c2f365879e5aa0e6018f3fc33417ae4e3278fe92c3788e1fa0f330fe952b14c52c1fd6f4ed0829627058304b7f42a8b83f33ad6c8397d01ad58e6d04aae504eb1928edcbebfa8faabd476ff60d9388c1651bf0d8f7d51e4cb764e9535d5b2d4b0962b7aa3520ed3a1ee5c1cf14774cd258a33e9575561bfcb304e8c100fef7ce2b9530a919f817f4a2e7bf28b9dd611a0993f2da98101a4bc70b9d99e56affa3)
(br 113
(pk 6 27 0x2cc4c752aac839c4658324add574cc2bbd778dca6298cba5c9405dea252cda4920ddafea0929c459ee8e798f47d6a55f1c51df8f6ecbf05c2fd4b74782fb319aa5dff9fe4ba3)
(br 104
(pk 8 23 0xa5a5bf36780d7b23a33c94e2aa3b197abdc0b8ff7b5a68d445721755d46415f930d3aacdf998fb4b6ee4cef61b9b5a1377fca52eda5c665e8369e85c57830f42ef21d0a96867d5de39c6eedfdd38f45bbdd3a99bb82e5b5660c6e4a6d025b077e0b7be3b1146c18da68eec5b7b63da8bde84d3d5b46518da60ca651b19a84c69d5cb11586d3d883cd436c1684366a631f30fec46ccbe9076b94164ef75b5a15fb771ef0094477d228c65a3bdb1fb30c6fcbf0dbe54679ce4b441e0c62f57b06df7559254b15cadf5058983674f5297e4752e6a559fc0fc7fd1c1190f44b6b506822b7f44cf9e5a9e9d10a33c642e2b9253c8b5a9ce2a338ea1)
(pk 8 24 0x18bbffa371b42e475d855ee55d2817c747ce7bf41018f2c6a8d3f9f50cdec8241bfb50a68f8d415ecd6b51979f660d5579ff9446d1d0dab56aef4cd7e4c621b5e864ddfd16e0c067f7cd6190739499b1ef6e12976d0677723b1dea82f37f2eed4abc7d420f49f0a2e70d2cbdbe53adbb8d7561b561e9cabf3684ab28d4c797fd18d3dbb065bfab116efeff65b4e16331f306bd83458ce396ab72d54d561476f4b319995b7bc797ec1b840fcd3a3e5f4a133a8daf49547a086df7386c31d73319d4be899ef1fbd8a5e9d0533ab49e6a2fc98418b05946b55f932f7013d4dafc66a92caa1723ecb4b64d4c57718d7c550bd5919e9ab1c6e7128f0ea8f25727))))))))))
(br 189
(br 105
(pk 9 34 0x1f6520b8a4a1b74cce61a5dc4578179b13d71f689e067073e8bd1c8797311ac9ad041af36bb7fcab5b9b444c52e26b519eff0d4d8875beae5b24e3eae339bb40600445fca14ac35ef2455ed6ad37da5c44c6599880dda3e94c3e51b9d1f254107adc699a90d2af4ca35e5991c0e5df58378d815aaf88d3511d662ad1c5beaad8a617159302baf7584c6ad45aa53c1b48e21749cc176f5b96626af88c3574373a85c9337d1f5ea6c654d4e659a1d6a6b2ec121cfff65b9bda74cc6569946af915f6ed39a09665b93ff13c2bcb9f6f752da14383eddc8394a661359b18e1a3b1738b02ba7989466f7388974d78e318ab5f719fc069a9acc4f4b3671fe0fd593df6bdb864505ca3738da82ddc7d76989355987817290d13b22f8f10e72bf159536bd9bc2d4b20e99a568c45791ac2e32acaab47bd0fb2e76817161a65934d4c5e42a7588d3c2d20ef41f1e85d05837e79285435ce75db9c3314bb38f4adfe14d9c17790f5a83d9b28d7b586eccc5f64a9eb2ac854ba6f1956a0f11a5fd4f52eb1d5)
(br 98
(br 115
(br 151
(pk 7 23 0x1f15b77a591cb34f1c1c16ce3567ad86ba94da7239fdded39719388cb9beaea61f9ad25a979c8a5a33c1f58659889c1daecf672c18acb7ff3fca62cb0fbe1701a2ead3577966221983d5483684983dd5c781a17d1b6c03f6f619776202f552e15d651562bd2de347d9e5544b057c192ffe9e47778a5a7aaaf2dfbed092fa300113eec3fddb16e44d9f3c1f68cc5938c65d3c6ce72dc8d9)
(pk 9 30 0x386b702e5370c005f956cca4c5f697166b69dce368732b93961dc347dd8b8ca776b66b69ca99915f6ff118b976f522956a66f59358e40bb0fc521c994875ba66fb5b56ccb30e4a6e1da96185bac2efea8f07c6d5aa66d33adf61c9145c8a5a78d84bf0da33145d3df69a9bd651e172b547079b68fef117421ad718ae41cc3f1b49eecda369c05ec30b0e4839770194bb3edc6d52b691dde19b4e1c94c56d0bb339a1d4b4cde8f419bc60339a7ac98336cd815dac8ee50da7a3ad4e984f0bc5cd3f0c998d9351b5ee8a372d3a2e05f0699da84553f643977221b443b61b63d7842973d47bfa8850602fbe832afb5652ef497032cb72254f601bb42eb50d817c1a9228ab0bf0c29137565d60c5bd0beb0d6aadbeda12286c1ee19302efbef017ab68cda0b7a8f60fab647560c5e7a5d29a0c7a4d678da2849e215c61713f4605f861485c6dceb52cdded0db8bb819a94393df6d09cdc37b7627c7d5))
(pk 8 30 0x45295e26683a30b1ecb32ac8396efe0d0bb6c37cef5bf02e62adafd36b774b6f06209077a0f77949ad0e4c476f39ce714cac2a592418da3d97567966ff2285c3979ec98db607b137b06c72902f766b7a9e9105a5c47ec3ef86e969c9b1c27de52b50d9746d4d47b1cc9eb50347d7e75b9cbd9c779895645d2277efb37b067b1e0593f54ba092bede99d5f89ea874132bbc5bbde1b4e3d549ada71b506ec0db27369cd64afb4daf5f84c3cb2360d23e4be71e96e9aa5c6d07ce547b4e759addea5ce154100efc365992a548fe92668a5fda9652e2f520d4f20c064cc6cae42e2f16ebc5e9e1b20cb30b9cf7efbd1895f6ce1bf46c603e663d7aa9c1835ce0bffd5))
(br 70
(br 115
(pk 8 25 0x133558ae9e76d55907967bd6a0f97beda6f53c6dee75dbb41768d76b50d987f6e10e4ef18f62b0bdfc17f52546517d91fdbdde552de1c7b643eb78bdd67af8caa3631e1bbc4f2b52e705acfd8d1654f55bdc7f04b1330fde37a989aedc0facc0f8d8cab2dbbf3064976ef759738b72fc9ad985eac1e6b22178ae07fdc5efb0e44cda62ef0da8e77f39ef762dc2d9adcf7e20cffea297ad5f2088846bdd38db617cfef21985b147fd32ac6d34e1717daa5c7fb7552667f03f5b87bd180c68f5880bbd5570c9837c65513529e296f17f16c8b646c9f9e0b6629c78317e3d59ec1a7bf889cda30d0d469f865e2fab479b)
(pk 9 29 0x2f6ab7a80d170bee196f54bd1edb386c46577a666b09a90d98c263dbd48ec50cc3427378bc65559ea9e2c1aba118189fda23ef636a4b5589d5c4f7f39fd9e557364d912a9ac1f194df5a9d60f7786cbd9c9b7ae0d7e552ab14bb6cfe735c6c707a0956ed6e2deab1a6a29c195498abfdc391c44826e6fcabe9826c59c17068d6a51e3f9323a6ac0e339a5c47d5f4c44c670d9ded93ec25733fbc8d4f1d606db0dbbcb76305636a835744f9b1cf4efc0bd5c4f7dc12fc170cc06ab7dc79bc411a4f02f558aefbd1cdde8fc702eb7c9cf21e39dd956a44f671745f39541cd3c442e2f4be39a598efcc5ccb30d89f55835d9edb97e063d955bca44f29ef95447c839f3a79bcf4ba53c304fb3efc44063dbcbf11b43653da17bb50eef110b974bf62fc4b32feecf528e555e08d3599c82fe55d1c47a3))
(br 84
(pk 8 28 0x32716aab18d20ce64f70ce2972cf7c7b05f3854f54ac739d9c441ef27bf2f7368f4a9eaf347fb873229988da74d9339c8e15479150555f6f12ff46621fc68ff643dd3eabd09bbcf48e5d4e27885a2e5262e73d0574720e9e20f55a15a2d10752bc0ca347b06d569a6d2f7e527f0196e8c169b18f9d9edc2f2213c6ccddf0aa5cfeed251df0cf17b99913fb86fd044562c708dd9334aef311b14bf59b18462c164c265eb29743a912eb40daa970d9ad05b662650b0be031ad04c433cc62f22554a232ac7bd0b9de0d02ebc3755df5b9e23e85c9ccd62926c72388a1d7e67e9)
(pk 8 31 0x1142e0d5ea0f8db0e62fb6dad45b02f560aea67588dd24747d6ae192bfc22ad69dcc060f1e96e057372efb5675b4e36a906d52efaf43668ca435fe9a9ca8a0caa57b687ec0bedad3edfec67fbbc830194abef347cc6fb223ad4622a3af17e38bce931a6ca4f5337d855efdece55e3d767a988a7a57b107a72ccf503799ef1e3dfed28f7865bac35e0f6cd861725c17998a54b3d0aba49576f325ec9894dc31f53547d582cba7377dfe0f779786caf835f70a9288d1ee922cbe311ee0d9c6705cabfbe717bfd76e763114f364b7791a0dc1933311b3ce3aa6a16617973ccbe2f637388ce9ff3fd9c1ab77f97aaf86792ffbd1d5)))))
(br 105
(br 224
(br 163
(pk 9 28 0x1c31a74dfa8e5e1224ad1a89ebec73c731d884cc6a309ffd07bd6ea1af1f425115925a369cf63e18ed098bca3e494f1a23ce56da33d708ac952eb42fb31d53d42393b7871e497fb2794857248fba725f420f8269c44ceaabc8a60d96d1adca2e6e77b80cb56719c6a6c97c71d88a4cc7ad84dfc9b625119f1d3c9b0d5afb2555ab28899e545a143c139bb4ff33c7da331d8983404767f07bb56eff0331d24835427c3386b47f4a27fa9b41e948adac6d10fdce5193d145b364b6d1a0ab60f2b9067b4eb703538edd6a3b7696836b3aeab8d335871f9462d4cd71b7a3c468f8468fa292d59e56e270e27d7cc60f5286a7bcea7fdc6c715a3f13e089f6a5586d7a99a8a6d48a5bc0f1283b9cb56ce68d33559e96b56c31ac56a299f088aa30e0d177ca3f9cb7132d254cdfd7aaab9d8e5d687e4f3402497f8d6ee7fb99469b1583cd6f5438ede1a719748ab5ce5e7ac106a571ec8310a024560c1ab6896a7656e3c0db7f24cde55f5115b868f119969ef512e518d383c13d3d9ace1a2bfc1e4cb56ee47e67b8cd65bf6b126cf7462ea52217)
(br 171
(pk 8 22 0xa24ae1b1dea23f95b87b116affcf57f16ffe1af23fd7caba2518b2961a39177fc6f1af3ab85a151ab47abef3719fe0b41da14781878aae09453c2e14c128c7e98017e1b0d01685f746092bd42c12d8c2886a904b45c0651ad57b39872d082fff330d7f82da6ce60bbd565c302ba4adc9ef2e5639ea464b053301a1c8824c3a6a7f1763e091deb4628a3837fb915361a4f23d58daa420dbd364f0d0b96e6f22818f553f61b47222e8453a605da16302e451eb422bd5a95695e5ee5be8ce1fd9a163aa146446d20e0f0ae55a945b7bab6d1933515ec6d7bab6c67fe84e50184a8af4fefb67)
(pk 8 42 0x1f35aabedce222b0e4765af5414f18c2cc34e67dc9064c33cf3585c44395c6f1915684cab5b016853c561302f0eb44c6570abe234d5eebda2e2bbb35b8ada10016983936a3f417d889ee5ac7ea5b9ace6ce55a1f96cf53b2dd75643b20e358b378cc3f70779d476586830eca74f5920ee105a288abe96e5b9e24eac2ed096e16c1c1159c3fb1570e3e81f3335b42808ab0bb3956fb5172e859bd65c3ea22996a8aa871ad3110198cfe525a92f4279885ed4ab1e29f209a93177de5f6e5b404069a8896bd507fc25c7ad5a915704996b86e7025b14f20a28b19535595aa38ed7dd570deac0bbe73594056a221694ff23c7c294f7fa3c7622278e5c61a224a7324d1)))
(br 203
(pk 9 35 0x10e758885c69ef5498d6ab483447a0696e9535a25c7eb43482838da49438c5b838b61eac1ac5ad0aef54abe451eb18b5cc5ba309304fe47299bc56d0b4ca35ed5f39914c781169d6444923976c928ba175fc9e22b7c9c347cb48eff7945b598f0f741d8c58634e705a1358a5fc8e3dbc87b8f23cc6f2f723924e71f1592d15e159d282bceb47ac9246d0f1ad065c4f625115b1beb4f782f2808ec8ef436fa84e7ca233983d6a9e4c7a932092bc305dc63289e94f2e1c78d6ab0b47a98aea8526b1da791f1c45045691786b8cc504761a34ec4e0eb7d5fe0daffe4479c1d6f6a795676fa9f4f539e3ea8f357a449630bd49fca36855f5c6829716a798dce8fdb96e0f1ed3328c97dddc22b684e15a9b41bd27aa99687bab3ca29318aac49e95bb029412d9ec42baada6612bdbeeb731319079c7637ad4d9cc344e88e945c73a04edeac6f6b2e9d63f989d6846d186e4b9c446f1b4ba1a16abe4650c5d6bdae30bef720e8b9acfef216d331ac889271cc7b543bfc3d1af2490b5e76a518c5fff1f67)
(br 163
(pk 8 23 0x16ec0ad4ae5a15c62b05cbd5f28c9e26631161d0455e189feaa594d8e76c147e3dde4e28fad4da732d25fb2c30b80b934502e633320a66959718d051f2f257dbbfa338668044f4197b1c966dce1dbb420db93419bdee9b399a01279edddce15d1f251070e5e4402f049889d65ed1918fe3f97185c4d33f24cd8c83f679b539e3cbcb7111fe3e3e02e351f6191c3c85dd24aa0cbd6e734a05c94bdbc5eb5374420d3d2e536855422a9fd8175e3fa567)
(pk 8 31 0x5c9cc592a798a02f547e329bd36b25ef443d9f83169e05d1431f34b057f195bab158ec76a78ecc50f0467329835e6ee95e80bf901e8dce7913fbaa19c43a2e2d2ef3545645d7bd7b957ec7ba32af38de32ac9cddf62340b35b8b2645438ad36f537bed64068097bd7f07614fe44cbd81019664113e1b4e8bd539c7933b51bccefbff1754cc469eb8dbba3d6a0f9075568c95ce62c6d30e6bc891e6227cb61890e8b90ebc65a584eaae31f5ea737a6f7d9ca22cb8f74c26451e1ee858c15d376a1b4c35a7f858c6b55494f31eeb1fec618ffeca6cb4de8f3cc7c462d7335929fe88019fc4f8635f071863e965821e5062d8139b9c2aff1d88fb50e8f4f14b16fb35bfde578df44171f17d969a3867b8c8e6bc7))))
(br 203
(br 106
(pk 0 0 0x0)
(br 84
(pk 9 27 0x5fcba4b7a9337f7b5b378a711ac9248feaff1ea5504497bd13dc2653c967bab69992af54a496adf3dec4cffb79e09e83afdceff97da13ad0474f75e4ceea52f64aca983b973d9882616bd2cd1167589244944ea97b0c4ea7b7b09cb28961acf54a16c7390ceaf66c6b5e249ecaacf5b0f6b617ce4529e9c47f2ed32920e627cf2f08a294c0df55a6c92b6f52a7788586c5ce6e462e12b6a5e8446cbc2364de2f67d394c8a5879389f337bf0c255644adf9279c76163a9fd4753b12c931d4e44a323bfdee5f8e12d6f46289888ea4efcd65304e0bd291e8d97fc3638279369ca4fe1b7a39d13acd62c635e17c82ef2258991d967f4ae6b1294f6416063113c998ea83a637e527f2fd18ba318b405da27cae0b1a78ec82e88d1b1ded058e5e523d97e4ffc262fb3ea1ffb4baaa31872eab5633fd788f44c9dee3dab69b69c58f5ea1eda3ba8188966f711ed905738755448e4ce711bf1e96abd7e47069c7fcffe7bdadb7306137f947276c1cd925197267288d97d4ccff5eaa5397b1d2fb701746097bd3fc5f0f529d8bc7324bfc752a984cab657feac7e9)
(br 115
(pk 8 28 0x1b470d3c839cab5114ccc5a1b70239b5fda173aed2e62236f565137879834506c395609d5907b792c36e7218cf5776ea6290f7c34aaa876476dbfc566db5a5f25483bf34ebcb345f4edf6e72966eb278b76c9e1158f61dfd1bd4d4b422962298787aa78629cb9565e55e9d1435bd158da75ad50f7629f07112d0e41a894d6a4c53de14d5907778dba660efcc19eb18b1a60f8eaaaec5756e107a5dc331089641dbbfae7551fdb726bb60147a781f631122d860b6a7a9aa8b31ab699bbc6252368cf2e82e1c6d5a91c75a358623bb85d21cbd5b4cceb1d24a6dbb869bba5b419813d9db19e0b26b2a45df3902d3c1f5a86c757e0f6209c3e0c5e4f7f1362bbfa0f8181bede557b56a4b35dbbd1707956a637f394bb060d5a75f8a61cc6ea78cdf63f5)
(pk 9 37 0x6e0e9731b4efc4f28c98da3864c58744ce1ae9ac89687492c9885f685fd47f066f13deeed62bc61b47c2d173b5ebbc83a1c92d35a8898d6e19d5e9285932aca70c476af063d6b0b9670e69e49115640ffc451cefd8337898c6cc78f7672ff639d01a3e5fb9a1d1e6f3b7487ae6827f359748397f1714c5c9f2b42454a4c7a747f0ebd03209d641c758c3bb6225da8a6763fe726f39217830eb38ff7613368ce1e1b2923a3e11f4f1160cd77ebb189d2533895bd67fcbf413d08a7fab1b4f4365374a536f060d6f598f05bfc7a16352688c9c4b7e5dc066b238668fbfd83a29b37adcce165f8e99c2dff4b4cc831ef6ebf35906ff33b1c2d3363386922fe8ed9fe8f6db867fccceb23ae34d889254af188e9fe4963f502cf55b97499cc924a78a3c6d74b061b4eda770dead4ceb21b514c61b5fd51c318d7afd364ba0cde524af64bfaa3453a3fa3))))
(br 115
(pk 8 27 0x22318fe73a2d08988a5dde636e3fe7234c457b788f0e0ae36bd1febc6d55450f42baaa3f4bbef86557397a750f68a23b9d402c9d664b09ebc3af86c45ff63db28a6d6115e93229794dfd0ae41ead3347e32becd636adc6cb6d564eb214decb84cb6dbf78bed4b729b18b09b4fe1dd899e9cc41f2f1594d0e637d914b74ab42369d073bf867bfd65b71fcc4a69b15cb8ca4badf27592cfd883e7218b9dfec9d3cfb975a8adde41c4d6459663f0a61f6312a479ed83237e7d8fb97bf6d9895ca3f594fcaf465347a705a0e36ac96e7ac627e0c7adeb511ddc4a8453c2b845e8d755a6632dc3e3f9fe836ef7e45d7983bbf5)
(br 139
(pk 7 18 0x23ca7f6673ac74bdbcc5b299ad5a34dadcbfe777cb300de9bc764a1713c6d1ecdbb5deb6f0c8b76e4bfbac9a35e34c182e2cb77db192fea018ec37fc4f3982e5b4d793915d26fbec0bd95f93)
(br 163
(pk 7 25 0x16f457e733f8da45a28f0199d2817e1a3ec71a5bfb8a24ae1afd8e5e37be4ea0d5b9fcf6519b1d8972f9e51399acce5b9b42e3dbdc45c71ecdafcbaf0cb7d0930d91ead928da3da66d3a6cfe3b28dbf381ee5c2e5e8fb9d7fb60da34bda73f8ec4fec39d6eef8a35e177d9d68fb1dc317fb8d2386c3320d83359fddadb6f02e03f5)
(pk 9 29 0x10e107ce77a6675b9d562628c8b83556bb89b99ef1eed698172b0a9ac8817779c4eb45dda9b74bdd6a6b31b4d83670ddf84d14bf1771bec3582bb39462b8ee3685b96d1ef4635fc106d1c06d1b8eec0685efce51ed16c6f8681ad5051e7a7f0db3caddb914d60b8f67f993c5c9b39039dbbe793725df01a3ef41afe5ba3e3302eff258f721314e41d5b5dc221b1e3dd0d10479ca37d9ac2c59bd1b5336728873514ae2e42e033fe8c3f80cf4e636db82ee1e0c0b1ae776afd1f7639a8adc4ca320d830b5d84decd8031c5cd83ff161fff7b155b3d1cca5819368c27da7f20cd854ce9d4ff3d13314956d47ceb1ee8b7d2ca8e60d366fab65b6dd763c4bef47c92cf671738543495f74f3dda305965042e7147c019ea0f6e0d6f00d2836d5ee0d3d9fd37445b96f442e3692ad3339bd6536517a453f8547b35bdc2dcc4966347dfee1ad46fd993ac817bf8f167ff6c8ebc226206afb3ea2782eb53ad76d38f60192e4cbbdba3f1948eb29b3b))))))))))
(br 166
(br 161
(br 141
(pk 6 20 0x759cd70ae5b19ee30ce982e3b93c19e13329bc8327dc91ed56fb5ec2d6527bfd24f46e2ed5dde0b778cc19bc99ce6f59b2dcecf3a3)
(br 153
(pk 9 30 0x35c7637aa1535b6c74a641a0866bf13e95dfd3122ad4a61b4dd51d109852997fe14f2d370f2b866fc4c57539b0253dd66cbe833b2b06138c72deadf21d7ec25950e0f9cd6f5f2dc7e5b74feac2bec615f859cc1f49c9b2faf59f2ac51e5a044d6da48ab63679969b3a16677c8dfff11fa7c15bf9a0ae16059b2b2ca7ac6b450946ff6b9cd81058dca624fe156db78622b557dbcae35a0ae924b926f1f4363a4a8357087594c517ab135acc6b66998638731120f9665255d52ffec563593556756aae15413282a1ce1d8a653f90e923a82456b86c15571ce6c567f8cade4ba306610d3e875185c9cabad3398eb14655b8dcd6cb0b313da66a0c2a30b2dae156da3b858e8286de6fcd73b087daf2151d65b78766c053b57116d0c495d0ef2ddf59e218b02f68df24ff95f73185aecbcd0e9591fa669f9e94b1ade7)
(br 165
(br 139
(pk 9 30 0x15f37ba5e6d3a0e1bc33e145dbed777d0aeba83b83d564562bec149e7d298329d84b1279c01e58c94c4c8637a35afad0258cbf3ce573bccbbba5572992417460d7659fa083c9e4527f1a94c0d4add2333611aad19e145cce0a1f51ab2722b60e583bedbe708903bdc6ba83d1dc9e29ab9f3466f0973aaef3749ca3eabe530df5a2c7313324a6e025a0a7c1e6751f66626d95d36e02eac959a26f64bcdb896ec35a9c43f108adc2e1f80084e6686499ae442cd5a10eee8d4be96e43f266005e4002fcfb0cb0c4ec192bda9f2769c66caef32cab71367c670a82df7487cf9fe1384df5dc9b2b335425b99226783f4d8af4e378433e4f0ae6ca15bda9c9f3702cd76e002e970a0e0ae54e47c07fe5831392e5e48399c56d727857c5ad8372d6edb2a2e36699b7747702a856a71b8560f328df9f9f8ab195c27ebc8858310fd334fe4e4f89d14329bd18e4a1ba4329fcd254ae41f2f3fbbd9da1be7637d3c99570a6f2ae198b2dce6ab054d85990e737d2132b33b1)
(pk 9 31 0x7326c58b5bcc1dc6e485f1cc730cd0c51a1c280f9c436682db8b7461ec2ce60b5d32e90c459566e0b128f2792437cd5947d7ab172c20c519869ee49cd1f8b3e6dc979c3816c48a58a371876cdfc43054d9271f436031cc49649ff6c9445115ac4f15ce513cc345c7d2cf2ec38b4c9366e4d82ac974928df191b8b066314f598d6124a490b1f5e38fde61069e3ea3f00109315c6e925725e7e7b4184df5a2b9b669eb1fbcd1ef2e92492d5cf26f1c88b966329ced6f50cc3661f82b356997b64a2d491ae3b8834f066b5c3ad0e4b34cc8380c7d16a7937577d84a287f219b79650ad4d8668ee62ab928c8fb1feb82d5782278ef8ccff6ef23dbb486212c9658c8b3beb987b418caf50f66f89ff957b3d5ce6c561bf6ec6b44f8232d3c7b708830a61f82bd5de331b16b6398be4719f4949f39ed92462a799665c262fa96498ab719bc62d2b116ae6ef1fa3de61c8193087db2286736d1bbe5d07770a678b5cc73bd93664139b0db5de61cb159ee48fa4a82761967))
(br 180
(br 104
(pk 7 23 0x18b830a885966f5b83e870183361346fe55d299d7e3b39b6c25bf55806331615984c87361e906477dbea2656c2b5dd1a8e259fa2157cdf177ed1773244f7ca2ef830ee2e15a574334627aef6e284b66a3158e864be52f73bb8bba78c2b3b503e1d2b9f8ab6f836ab6115c95935ea9fdd43af503f2b8586a15bb4fe76b7b068b8dfcad)
(pk 9 23 0x1faa69c955776f38e7d39dbbcaba30cfc98b97eed24a2e0cc0bfe2c33ea7fbcc924a73a1d539dffe48b930c898645d6c25abf63cbfeae8dae3a1b4382dbbec257e5bf3835725b67645d1aa1df6e76bf79ceab0412053265f3c7c7e5f83e82326e23dea7f68ca3736da09ce92266719328177e7fbfb54ff26193b4f235478eaae6774aacb35a94637452352ddae1b45e3f2d79ccb14228f9edeac65f3c784dffde07d3c8ffd48a20c4c6ee739925e5c35456b476f398465b61992455338e99c18673215210652fd8645825fce1205ded70aafc0b542cc1a3c0c4140f939fed0c0aae90c33557e1982be6b673925ff8cad16a08aa12d06ddb6152521bc8c1990cc39411604b0a19fb779310de44dda7ff392826736f83e39c38e6c25ff384b09c13b13c25aefb2b675ea6750e4830cd7eef3ff921d3b41e99f))
(pk 9 27 0x375414160a9be39ccc6b672dc980647e4d465ba7957172de7c2c9ffb19cca33fe78739f373073754151ed366160d24c89b45cdf6510fcb32af0ea61f934650b28eacab6fb84c235a6bb53f5c64f3c067286587166604769f70799a78af9ddfff427ccc654f86cdc45ef6561d996de204ca87fb32cbd9566e537db58951b249ca2ee9e87ff117fe957fc29657a8859a328ad8c2570fcd9d5a554daca87050cfd929242cceabc1154caae49252f625f3365593c2a41df64ad7372f66fdf8bfb77da3f0d9bca4149e3a5a4a4943ffe8c4cc269beae406f55ee6dfefb5a6747d9ae4ed8edb77921bcd045ae6158b2aaf6870bff02a52f62a0577ce64aed3b27c19e6e186f68cf250abc6f341791bd5c9f12cd9d0b75a4bfd76859243796fb14a1cc0850199a742c55d738316d5c6fa5308563f21c74ca27ce98de379855df4101984366fdbe7)))))
(br 175
(br 153
(br 172
(pk 9 29 0xbecfdae55b7275af6efae77d9bd33e5d363dd7296f9647704096fb5d7b9413ad672c114a999d6746ee9f95645bf0e0ee6c889afcedf119af44a137146187f3e6e52026d66615c8a3b93e99beeac47c6bd2ace83de584bbeb96cae533d658752c1f95b1d1b94b2d0e1bdbee7124dfcb12706789da2a44adbd5ec23b21e23cf0f74b0011a0d99e1dc1b97f57edae7c62f72e0e3c706cd0f60fc8759fa6783d83f3c6be7df8d371a851cccd68d4ee4ae4741dc999152c0fca108d9533d8464f56207ed33450688af12e1dcf8d73aca1879fb97396d15df45ea32a9ecb8c456cc49eb969f9ff44454fd65684cffb9725d150e5723482b55c64565a932fc69b03b81fa6790eca22b0aad4c7d94652f2efa896ac846fc8fe59e66d573f1d08a521bc655a2e8c4baca59514c1d687ed721cbc966572772287f11174622eee5311446961bd969c683a308a525b285b6435974e3f288b2e7e4a1dcf2c2594b2a283f369a77fb1)
(br 212
(pk 8 24 0x21d668275b5c946f53f51445bdb4f3f65b773ad4b5ba3b9f96f6823679daa88376197b4d27e5f331e31a86dad97b3c9b48d51533658cbaabceb27f1f5fa8849bd93461fccc8a8f9660ee36a8c8d777099b5af68cf46a0fd57267e682f552c8a43f2fa4436848c03569991971b9790db014bb5ca357a4fd5603ff50d27eb56e6169cdcaae4fea9e97d9f0da5597966d747c9a9981f911ac447d55a292f44362faf51dc8fed4451147cbef62f8d46e67c5988b9ce765ad2f04eb8261c9a19846ac5ddb2f6b59f05c1146f449a33f08aad96788365d54beaf3d334fd87c1c4778746a7296ad79f81f96a87aaddd489b9f964b28af13c8be0999a3e6be5993bd478fff3e72dc2ac21130ad0896d12ab9d1f24b5d485c63cf2299d5b7753)
(br 187
(pk 7 18 0x8a22b72373b6bda2d59e60ea1870ebd20e4a30cf059146d8cf1571f8cc22c678d9d20cd56c33e3cc8cab9f9f88af34f9bb8cc9a373fbb90a3f3fc46179912f6799157e0ee4d0da7cee445bf2e2d0dec837b6597a4bea2affa8cf5230b9cc4bceb7e28f935bba5c3953)
(br 173
(pk 4 14 0x3961d6b4649c334ccf46edc8894cc2e941)
(br 207
(pk 8 30 0x69e7c1bf94fe5d0556b0cd625e7d344d7290eab396961ba8c1bcfcd733658cd92d148741bdc86e1bcb8ae438dd56418267e7a4b7a31aca35e2534f1f9b472d88797224bbad1dffa598d3cfdf77b5864d35cccc4a0cef68a22ad6d98454b5b35e7a5ee089fb53aae8fbed3682e0e7a83f371291f8015ec9aefa3736833417f88c924a45bb27eac325d2d92f5f4ae9bd1fe35445df47651b83ad5a372d8f649c92417da290d1f2ae835c62a915eb708cd8923b8fc7fe722c2f51f7d7e14fece98757a0a96a6e532ae761dff93f0d4b67c95582a2bb6c48229347cc72df92ae4fc1b259435abd51f1d0833b1209cb5c6595e1def93eb22c23bf2b6921ddb9666cabbecbc923a12ff5fbbe5923d1964762f93ef424cf88b2e8f48b5e4349f2dcd1252afc2a1689b761)
(pk 8 26 0x1648fd3aad0e343b53fb5ad50ebd9fad5b6f57fad9a3c2a239981d50fe6b667294ca33d1bba4eb5afe2598dc2a62234dad504b3e3aa16ed1b077e6b3011e5fb571fa519b5718b3f6db0abb42fab611f251b2e7cf6685f56ca3f378c46924cc8a813c8ea3f9d6e06d52a9d5bb9cb22d71875248147cf964355b5e55c2d84555b34fa026176fddf9e60d06d96f2affc16464cdfe76b8c3bab9679217c372e30d88dd3fe41a3fa306966921db08dfcedb122d7ec7735f1bae30dba4466f30d1))))))
(br 155
(br 171
(pk 8 32 0x152cf3cd1f5bc5c8b8190da31a17cb41a0324efe0c8a85f08a4b465ab75d06fd2c2a59245607cbbecb3f4860306d5969dfea5bf8c1a5615cd837a7931779d9092abc04d4e3e50abf3c392c924e5b3efb46033f98560e17486cede3edbc1cd5d568f2d370342a3db85568f3096adc6f17bf1e524ce6f7d960e8f7ab2cfebf2e96a0c4630ed892e90becb018f659c1add3645d69655d22fe62bf17f530965bc462c3be326c1f2c5bed1f478f6eb559ac5a6d3096524ab165addf1f8f62b308da51a2ba5875392442db66b292740465a30be679efcaef1161d45d5008dadb4804b247c8adc548b8430d798b915f6c3a8df22db4cd7f647b6721cdc67392fca89619e5923ff)
(pk 9 26 0x13f23e6755ff3ca5f930fde7526c593620177c3605fe7b2d368a057f3ffc55f865c9f8dcd5d951f89fffa5df8915af0e4fe96b5e0ef1966ade7501845870962d593e93f372d48c8b8258d9e37f9ffe74678c5711fffacf56c067f0aef18b6f845e1daf3f55b9cbd974c3f9eab958a356dce747075a94d2e45709171b8fc5bd5d38cdf5655f386b8ffc9566e11975e3d18b4b716b0b363f119242aaad194e70755a96efad5a73f25d6e7425ed6f6563c6f14fc972b64e1bd59e6a88cb45e04558fc2a28c8be62d59ee5b6b80d170d974a326ea9b85a35848fcda30836396f2a86f848ba3f0d9d9170aacf79798c927be2aa7cce36fc8b88ade9b18569e7845850c5cac59e6b4ccbaaa1b37307eab77915a2e06bbe2e51914b2533749753e80aa9546cdfc979a3d7e2fe2e8ee776427ae3372302d1ff0a66492791fbb93385445b8cb7aa518da3ac6c75a04b737f9971f482d841a19e3a5f919172bff0ae5d61934f57c247e6d77816ebff3f5e31d107f32ff96cb75fc39554606db58fe2e0aeb8346d2be762478da21ff9840620f1fdb))
(br 151
(pk 8 30 0x16897bfdf4a8ff4d1f3fbfc87a29990ff6253d9be9a6ff19b6c46155e2d9716898791724e999660f5ec6e9b03e5ca6231669a1c6e59854560f114deb823fd0a9460f5111bff4628c6c70a1c1e41ca699aac6a747960e15c2af2bcb36db38b67c169e04d7099c7d5951ebffba6b747e234cc4cb245f69f7e5278f6178e7f4ec37c9f5aa2cb68cc250bcc468fcce7297ff588949e2f69e4d43a3dfd2e8ad1fb105e3bbe4fd927dc2b44fad33fff3846a5854b4561cba48bd5846a67f63f0d778ce42b9078b966fdcbf2825ad47d47cba030d2d220691870d8df2dd7b393c68e2ec45e940f3713f9c52c37e711a1da76e49e3e9df56cfd5)
(br 165
(br 143
(pk 8 36 0x554108046494cbb8da7ed5cabdb8c9061b77caba3de6c42e4aa938c706b8d01659553c74b2cd2ee7f5ba3d964f1d0d818ef28d146d5e5c64b1f1560a18f62f279298a02ed74adc873655c45556fa0a02195ef3278ef927e1fc6d3e8d5c9558dcea94a34ccc3f79d4bbd5327452b69e5532637b2ab7925f2d965e160caaadc7b2c5d3bce09e36ae5ec2412caf55490e8f6b3c9807b67927c333e501bb46bbe5d32ca314704e9e60249c498f8a67b115bc51f3897836e250db7b29935cb6e72cb2e8ee99a7c4262454f1157d106dcb63a28eaa3bb6cc5170f)
(br 173
(pk 8 26 0x3be6ba8955af2e4d4cd566b197556e23285a7394dd1f17514924f167e552d3f05a4aac749e708ae36066b456aa1acd47c463a4f7992499a29ca7b05705c7ef24f23f26b711a3ecd394920bb21dc6424f07d1a3b86e519753056b5df278e9251dca7ce73ed8361605cfcde6c7e537f2de49eb4646e4530ba44c938b0d78d19ef368d1dd36d71d0d6d186a2a49f42b299b717191f5d2d18eacb718dfc7)
(br 188
(pk 9 31 0x65644c3324e2b28c9a37e5c35ce174fa1c85719658e86fa22ead178fb64595f57748d6ab962d55d843a1d9733c2592c397267789d85ada71bcda8f9f2b272489b2db9d4284fa6493bce3f2783f3f4a347725cbd4db6f114498eaaea5d5957365582f85b6a246386887578d67d26aae661e32e70ccd1737026037090dce5af297669f3ec33721aec34d10e6cee45dd026104c8e679392e4210953b4f7b17d2356d8fb618ca5d79e64f457b269c3a752c6f8fbbb93ca34770fa6f3e4daae4913512d08cf3d3645ebebf2944c3cb611a1c6e77d3e86d1ddf94beb85712c1b968b8ddca5b95bcbebbd04728d8bb17143337e51ca2d8724bf2b59570b8cf0693183b2646fc772c352da70da67363bec3b7729bf29074ccc379e5919238fc1a01fe9cc2bdc84ec755c721b1471706e3f1269652de4fb3ec46fb2d54bd9fd96323eacbbe70a4a08ad572e55d79c2742b25a22cb7cdeb4f36255fa447a3)
(pk 9 30 0x2ae263dac32685f45924350437241d1fbdd11ec1ddeeae8d51deca0db56a659666d183fb08332b96fad74b06f3107f89655dca821f4ee6c1b49935e61a1fad4efca492d3b92acfa8ee41cceab0d1aaf72e2d2577c2cefe8ea86d55ca324897c858574d9573b4791933cbdcd94c7b210fa97311b44664265ec0d0e57b6d8c93615182cf65982e5b28918837b6eeef27e924aa356d90752eca7e5199b069049f48b5df4ad1dc278b45cd4e77d417786b6c6fc22d6752c968c92770a020d2d1374add4458ed1f871fc1fc5b12eefc536ef4ba3bb35658fdf946e8f93eae2b6e155c5d25866b712f7c2b6f1bf1f30664164ab293567e7d1dc3909c7b394a31bae360d334b86de6ef9bc3376acb7b1b4a66255f84952e5921b4178de62b175841cb79c1fbe55e023596320669e2d1e2fa002369468eefcae5b07aca2b5a5ec576b9577960d5b595e6973cc58c8f6cb4927e8b6f9c1267cabc295c1267d46c272b009f447ea93c72315a70f38a3e90fa5b36f304b1465624ed812c6da307857299a336979d))))
(br 173
(pk 6 28 0x73cb88b06037e50d394c9d61b14cfa63da9ad36ed27a1db6d1aca8bae35924968dddeaad7)
(br 163
(br 192
(pk 8 29 0x1147d5acbb96cc3f0f3ca16b93fae52966f452dc2581f96b564bb39b43956bfd30fc39067b7747704b5c66b22f24a246033e8969ad785fa6b7758a7332dd2e72c3846c436167bb8f6ab4fd335a86c395b335a5d04959f01aa64ff774ccbe88cf0476446f179156d6a4ce088c76497aed91fa8865a32cd44464d3adbbb6cda6b0f06489663b4fa1c221e63546f9ca3949833c46d184cec1e69c110499f48eebdc9c709260f4cd6455c7fd1d78e11aba0adc59cfaac68f77254cd0447e229f9848a8753166863b19e0b358333acb94b369aceb2e39f25ff28443e889f45621be7)
(pk 9 28 0x872293d884ffe9b427da38399492f31d9c636a3084b127cc362ffb6d8defb4fdb9d4cee5b70777d5b37e535ff45199cda29ace5dd27072327ae3186663ad7933b51bd8d10f2f366b2c65beb8e5d3329bb492aba6c9fbcb104b18e39a6bc47a3184599cb6c42ce5ca369ceb3693c46db14687834487f3114dea60dfb0ce386d491d6c743f24668d5c69994df6c743a0b93a33eeae4fbcd2efb29bf1aa2de3f5e197da8899c91bd20193db66f1da3f7ab069f69cc2cb1310d266cfa6d8a61b450eaae70d8ec88cee71dff2263dd105768d1dd71a3528561847b92df51972cd71ff5361265f9c6768c7650985b6eb39c8e98935720f48cf54c43c4f28c21ff47d27f074f914a627b10fbe750b92f0b36f94cbc6bd436db5a1b40968a510f1cb6d1aac8aaa9b4e9986c9e26c6d889f8e057a3f69f2b))
(br 141
(pk 8 35 0xba8764fe4e192d3659e42b70722bbd8d2fb64860861cec1e672675588b1e3b369d22a187e34bafe2ce726706b7f0757798e49c2eb677d8fa1ca3b9df8e31a33a286d22c790cafa52fa0d74d58372c45f322e560667fabe0ec86d17d010da062219ecbce6d788c7b0fbaf8d5b9fd19e8eeefbcd96e5b2af831655fd420317779d62259872369071f41e3715d91dff845ecf1d7fe59ad51dd9cc84dd199d6579a782d84066615ec53c96b3cbe85c83506ab2f6563b3f4199eeae55c54aba506c046596296370cd3f218da72784c2592b33cf04ef9eb5ab957154d928c9ffcbbe55d645876821ef347f382137c92c69280d6e3dd5d0172d8593)
(pk 9 37 0x288b5ad1ff48a4f24aaedb0a928933615cab8ce7cd5ecf244419cd866ac5d17c4680b2cc1f7c55cbbe5d22377d1c6c1aad96920d8f90cabe8c0b32832c9652454b3e647c0cde791fd66ae22f30ab2c066e55c9277ace8d28114dfead5a755966f7f6db0599d42afb7488c24dc6c9df6b57488d6e37f233fe605f6bd9146e1565b06efbfc864a331e019f6351e7b1bd65feab8856ef34dbeddfea4d8ff046e15613fde533c423d983167f5bb4655eac83586d700dbc7f9d6d78b9bd46158db3615c169b7da2ed3833dfe22b7370dcabc5d145d078a319c7e06686b29876d68e126c38ddcb64521c89be866efa4123a2bc8f167842dc876574395a8666d37af27aaed70da0de951dec855792e865919a3e346baf320d4bf98bc57c4a8f47e34bb90d833f9bc2abdaf64b2f95e6b0c7bf21b41b640c1ac21d6e5b30b2726ae38fd61a89668baf68a1e4db666c5eb3f6410f672ae0f248dc9ef37f86d6bc38896f386d41111f51dd71aaeb0c8afb0b4d8dcb5568759260d3b))))))))
(br 112
(br 135
(br 101
(br 151
(pk 8 28 0x1f6b28adc23adb94cc1f3120e219fa7d6e39be55ed7b90d83c4b9730e53c51a7dc2b6650b7769adce53c483bc6998ad7b0d9893c683b3a626b5941f24eb75ee456bd86cf9459a7c7727c4f0f1625c453e064ba6629b17377cdc6227f9e7e220f0d15eb8759d0d8dc1f1ee473aebbfe415c38ea661b20e0f15c7328c65c398dc6bd8dc831da3bb5c73c09f62c37760df27b990770bfe660691ad98bbe39fd90e2b313286fae1087af)
(br 163
(pk 8 27 0x53438e6c4d60f278da03cdba63194c3e1f2ae8ba44d64f07f24cd031be73261893fcf1fcb90dfab45302c751f2b9dd85be4f2e7fc22fcabc1cc51d9f0e3462062b2f079e7fe5a83cbfbe0d319d92725d9c2eb3c10887ccd398edaccd0679ceec0f56c1f268adc2bcf55e991f9b42117437926b4973e3271a56dcc9cfcb52ccf11a75cb83e5a9d3533158cd735321dadae0d4f798f3758a7049e417a37a289f6ad73b10e5366a671ff0835888a6d188574cedc6f3ad6e939ce368186569af1e9464f7935b9c939fad7335e33e785710adc0de6442540f924feec722f310791499a1c6de369fd4f32edc0efa6477312b164885c932fbef32ebc45d69911bc455e368ed3f3e5ff1d637b986a08dad3bb24b2ddcc73217252732dfed326a1)
(pk 8 22 0xb925c45cd3e1747ae6758e7776792a2f56d79880ebee92750872765f8c2f231c6105cd1c6bd968fcc556ce29767cb89215c06b31a1f3d042c2b9096786e584206d7159324e55bc6de0b73f999a01a6531b3cd642c9d780c5fe628e3f6593d654fa5c93ff8cee70d59e2664e2f4f4ba6675aedce6325538dcc062fffb70e659bd07da632c0927797392ae49bc6ecd3acbdae1e13398574fcb0719605df319bda649c1e033b)))
(br 151
(pk 8 28 0x1ce78863cf835d9f297ffa4b56de62120d8a734043b5af249d5f4f8c46bbc78ac9d3e6056a4aab6872edba38c57ce6bddb92ff2f18aedfd4b97bfdce8e3178e4f1018acdccb3986ceb5d978cae48ddff3f3922c68342eff8ac5bcb1431b73b261e53e359bce17f61bb9c39270da660320ef262c510836dc9e5a314f87c87ef14e65f8cbc1bc92cc4be5979072d56f34560f79f7cafa7d6fd2db)
(br 111
(pk 8 34 0x56d6eab10989071b5de3729bed3e1b53cdf42fbd019adce5b98c7b8b963d670ac1cdb85f186fca5f442cb52c486eb77798ad50135ff8b43c3d2ea3b99de36b9cb96ff527581b89ff323d267651d7fe6769914b2b14eb524cc8493bed79961bfaf6e212eabee97d9273adce526b27d0ffe17eecbbf25bf9996306b51faecdf42fbd2544249d3eaf8ac64ba41b9de680b989e41979ccd335bbdf6452947e374f86a5daebaff63a89f01267e46608cb0331b49f5c71f85f275108d9db85b2df0616db9ca73fcf79a38c837a0dd3262ee4a8c355989d6cb09018af819e0ddfc9c6987ebcf724837a53359f2833f2e7290be49de6327349)
(br 105
(pk 7 27 0xef7d5b5edae59e0fc42d395cb5c656982588af634f8531a1c8921cbc2e5c92cd9c3a938ab1a6d18f060d7258335b5d04bac4ab09cd1061e2b66d2e9054c3926af66b43988c30be32ad4831b930e966b6ddf62d706a48a49)
(br 189
(pk 6 22 0x1de7faea0d5946efafe8c3169ceec22c4eb73933ef2cf0e44824bffc69fe5e78d368d31a2b833f36e18ffbf40d199ccba62033183e450794937da7edb)
(br 77
(pk 8 31 0xef5df271098966f8d1897e0139d12c939685e398b60e506f3019fe5a5d725e603c18cf79e55f070f53d59071a62a11df4bd5e699611626d06dd979e03630f4c56a02f33e790e41f345bc906af358c7bd765217f1406914ba1c1ec19d79906ef358edcc368cffe0f296eeef31284d6d72285f176efa445b31b2cbb99c832f471bbe1b12aefad1a0f35bbc335d974a476f374d6c5188359b0625569f28c306f24d7e75dbbca4d6f310bc46b8d29b4c24bddee9799aca577f639ecf2b680836c3e698d5f10b06b66031680f5cadb5c06c4b749d20c365e527cf35bce7e32eddfadb)
(br 66
(pk 6 20 0x1ccb78274970be6d0db5cce524dc91b314ccf33c97451cfecb3d965eb45bdf31735fe5bdd813fe73e779)
(br 107
(pk 6 25 0x67515a1c8af5c9067ce4163558e7963d2efe31a77cf9ce257677966b46fa426bc5293bcb50735e6c9c7a3d04fe406f18d29b2d9384023667ca6759ef30794937f927)
(br 117
(pk 5 15 0x264f2ddf7780cbcb436d72909404bae71d927)
(br 210
(pk 7 31 0x39bd4a966b52751db84c5e59a6b5d9d61b0780ca4bc8310b06e92e8d30196997ae419ade7147382214e3724a4885f1cdce0360dd2211d99c1e525e75f7d9392710e82e67ca49c061b6b99c1e524de6ff)
(br 86
(pk 9 30 0x100f08e5892b015ab1516c76533a56fbe41c4d9f18b5d0e9ff186dbb83b3d10b921d632ee41c044d053da63d7070d9f29065377c48e77ae0fde3d1d5e34938e1312b6760bd4ec9c766f8570c02c52e4f533a5b2cf943aa673f798c7abc1ce98d18da61e2f20bd73e690e40589f2b4cbca625c9730184ccb5ed73ac57e96d33a1d8fc83c90183a350eb56bb9cc3f3ad6560dd215dc93586d96763d63078743a391256f341a4b6a6278be0def36949d260cea7dc22f07da728505961c83ca5cecd01d5927779ce87121d6227fe0935c8842cbd32033ee9739486c93dd843896b8d13e0bbc1e5e52e483e6b04c9e673addf725d2a34b83dfd266a647f5b2f3ac191fe695b3685f5d9273e7bcfc81b46a7de98c7b330ca1f06f783c1abc1de5dd8c61b5660d3b5db983b1a7a6194bcad)
(pk 7 37 0xa12e886095fe7312c6aec32af2683735e6c19afd2e4bce28533a6f8dad7779690673e04ba30d0ee1310db7657d428e31a4d3c642f332f0665bee47320d5fe979c5041b99346bcba442729f3ceb60de6afa02030b69c6e49129314ec2f839b9c6af6fb29906cd973143abec1ba41e7597bcc42523befb2724e1e8f53a86d0ed7c51d394df64e7e7d7c618ec93bccce0f2926ff))))))))))))
(br 125
(br 143
(pk 7 20 0x1d5b9ead49e531aef84933bf439cc1bc31e971b5fbc752824fef33f4d6d779ab98ebf150dfbf16ff4a1a0d4f1bffddf4fde627cda1cd782aba2eddc2cb712153772788800bbe8ee1b018443e0d3ad7bf00d010def623117787b634fbdaedb0f)
(br 123
(pk 7 29 0xe8d6ba098cf42bd9eb57242fa0219b860f01bcc92ef0d99a7f52574e61b8957acd1d93c6d21dccc6e18f71c1e0def35db837765d8ec5b3345db735bf9fa2e8a8f293df1fd7612ef8ff6e6b0797d7db27405de5dbade673248b)
(br 115
(pk 8 25 0xb3eaedf2dc91bee4e0d7e808b1ff863fbc4c1e04bf030a73b1bf9a20d67b99c90b0d84e3b4dbf5df13c2c5bbf8dd2a7e9bec0f91e57eaf9c9bb1bee699e7bfb0659266be7bceab66c09cc778a66a487a4fab6b93c2e5df5fb933aa66c0db9cab66e18da75966278d90e2bd9e345bc38785586c3c71a92cf0dbe42e4eb1b80d765d5f835839b24983e1837027e95b60c584476d766869fcdf960f2ede54959df0bef0c5fdb718f0cfe31736dbbe37ce61b2972476efafcf9f8a2b637349f62dd9fd5d2483c7f0d85c98967e2b03e4e8e0e1d5345d1dd96371b0b45b77948ed764de04ba33)
(pk 9 33 0x1166aad2ec7698c58e9ef215ce8c5fef32539b36350aa4825b6d7b1b90638663fe9b5a9eb5c8b635e67f6db020defbc8559a243b01314f46666b2d6addc6e4184e49d6537a6cfe155b867763b1cc7303e948ea9e3960c6547e60c49fc56c418a788942e61bccc23654b9f2b4f2c36318ee23c9e39d709ca58ae6c2b315d254a5f921d1fa029fe384ac58eff6d8ec2be60d3acd27ecb3179b0665b83b5d8322658a9ca8eecd790da6eec1162f0db6bd9be7f57de43576cd4ffd877bf7e33abfa15d0eb2ad5b6bd8de083ca4f35c6ff72da3b8ecba1b5950ee490e3f2b1bf3d0da7b5c33668cb169283de09735de92c5319eaf61cc453ef30db1d4742760d8ad461b839beb1dc2cdbf1266cde316b9d8dc604898c8a521b37a6eec3bdf0eb357fe45ddfbfa3b96e25b61d3221d964aa3bb5dccf956af2efaed1c63b3186c6d6383ca43315416b))))
(br 115
(br 224
(pk 9 23 0x1d836afb71fd1493abe7a84edde8847f39274e1bd323f8eccf1fd49af6e210da965baf7a63228c63f7d9572ed324e2ce18bc5892dcc4bc505b922131bf2ca971d82e6622fbf259e73491eb8677e7e6b57d7e387c9fb62e68192e6318b5f8acf11d906f57de584e08db927c9144249eec124cc36377098b86562cdf2862f63f279ae47ef65c6f399d639f7c662f521674b13222e37db5c2dbccf3ceb310cc3731cbab24e55a3f13d88c7332af4edcb70b724a47d7d82dd6198f57b864389bb0575f5bdf9569f8adf6520ca8d89966d1c3ef85ca1dbe89a36af0dba6bb5f9d1f6de1be04ea728056569c93b860dc7e5945a5d9639be51a75bb71663a6d2deec7893f51a55876d63a6f6d8e4a7e284220cbb937a27f91e988b09b2f5c419e8d86e6b0dc6d79244f3586245fdbf0dc5c4f45d7b1b4498fcf65c5e1660cf61c4fe189a92b662a785af3d6549631ab25ebe62e0c27306fd307e4922417e0d96ab627f459b)
(br 231
(br 170
(pk 6 20 0x1755edfd1f4683e6b724298d2f6f1ec5ce1a48df16d3135fd77c7e178efd44fcd3e50bcb06cf9967a1e0bbb3925edb52c93a7d5f109fc358b7e1d1be35b64c4a9bc763fa2f9)
(pk 9 26 0x22bd85b86d720e3fb761b50e536bbd70c839fd3be65b5bfab29b41be197d03637d441c58921dfdc9ce1edc7e5951a81fbcb06cd1347f7817d126d7f5c38fe963d18641d7b3946e9e3d0f08af158178afea453e2cf2f325ad574b8f443acd2ee1192b1fdac2bc197ae3120af4b08879765e75b1792cd1ac5e449aa5a5dc93ac1fc3315a6973bfc97087d1b70ceb079798bb6749b327e48ec1d897ff21f443acd17bb2ed757b6d89bbe0f0bb50bbaed96cd56cec7cfc9f1d2ca9e3301a449e669f5ea2e001092b698a39f22bfa0f85fa9d5703f22a963d0ee07756ceaf3c6fccf1670e0920ffa13996f13be3bc31acdceb36af662ed83487c0aae1ba1c58665967cd39586de19749b3a49bb13c3c0f86d651b5171ff4c92594698a8adb5e097a9c135b01936bcdf22a5d1f84e36b153e324d935e79e24917a5cd74f28c683fd6ac1103f3f57b3fd6c079dcfc7ff2a585b6efc17e2cfc0fd754cf7e51e9f5c2708cad3a28263f3acb317ed96e1f07706ff56a2f279baf6176deec5dbd9f39208af096da7cdefc1dcb3fbbe49790e933186cf59a1f33))
(br 210
(pk 8 27 0xfe4920f1525aeceb1d8fb2bfdf45cc649312f143b3645efcfe1f6df8abf5dabe49cd3879389205b9b3146cfec18da270e99b1e422f728d3e798a332e936bf115d9378331b2709df63b6b0648bbc7e2b272610991767a62febf0927fc1cd981198ffdf392649b26fbf260c4dfa068939becbb4d9fd4bbfcb1f73e1eb2d1fb273252efb6f156ff3621cab7aff4b167ebc5b3beab6b2ac3c33048d8c68baf13756a4033dec38beafc91062b725977e4dbe78fe55c669b211838b8bc66e62cfe6ebd989cabb4b84ecb4d8fae483c16d75e116b3027416fd0dd3e41c1e6221ef8feefb0241990e9d8bd7620f2cbba3b8c369a5d171bb6cef9dc38feba1ec3a6c74333f55b108ed2e5d35bbf8a45d2464f364cfb2f4771ba2e3789da724de78449b7a626df5)
(pk 9 26 0x2f09f4fab317daae456ba3f5b34bb77778b7ab47e6d7a75836a911d315652599b4a36ef767e816278ae51bd1ea5c66438db3e11451c3ada926e660b630598ca6ec17f6394b79b2f212df343d9b4914a1c8a2fe188924c1cd9cc761b734cb588721c334f7a0fb4c8afb1ee68ec7f523def336efc9833921a0b68cf39d9ecd3176c9f3b07c4efcda873d4cc42734967e8883e451bd3eaf84eb728c1f113f9af15769b1570ec5313bfc3c09679f29335d0e2e413f158cb914af06d5ddb9144d74b73d64e3fd6d76cd22f91976e0ae9731f9ae4898a8a7ebc83e999771b0bfc86fd8343b9bbf17aff6ce90ed39762b70fecb559e2b6246abc7ab545b2907aee660aceb99bfa369eb8628c56fe8da456b885836252fb4f14612b8d6a43af0788a87623f8b2e8da9777836ec5ead85e5fa916c518daf4660d8c48ad635aee66cd7da5c663c16531f4d6229f01b02fb2ebbe20c6d320bc509c7f24b871a77c5db7398df1697cb3bf172b7836d8eb5237879f6267af76328246551a5c6d7a55c51c393ab37))))
(br 151
(pk 6 25 0x7480625897bcadc3e5d33b6c9b2df2de4585702a0dd3cfeb137f18ac2bba56547182acf5b00c83fcf14b15328ceba66afa52cec4929ae4ce19d7f8d639810f13f92bb)
(br 155
(pk 8 30 0x809577f3be6700ce9747aa1298abbd0b9f95b7a9106cdf0ec08e63d87604ba2e9d2facdc55abfa0b55cadb38761d666ba1c06b72e99c540b62eb0eb15249eaf578d3d48fd3eb28bff13ffc5a5ca31946193cf439be93f5d5a8573d386758106eb96e6d35981150ea4a025be69fc1b36646ee7a32a96fb2f111d55a02731e9b468bc2d251728cd6c0856ec2e8d33702c53f4c4b279e7320ddf35bbcec16323b17db608b76f5b7f80cff973d35cdaf27f798b05f78998b4506f7cab17c1a65110daed366b37)
(pk 9 37 0x1e40dae194c46ac7d438956ec5f6741d5d088e8d37aacd6b75e1b4871ab739a097a78ec5a86d1cd8c16399cfe5275f6635ec98ce019d9b32371c3522d570731b4694edc9596757b4049906199bc1b573e50893d3e5bd5c2ecf157378c88b2c7d3b3e50b7886d55d1a9e6a31f517659acf9473b3c2eb60993d650ae4570737af6346cc7195c1cde8b6418fa809284b2cfc5188368d41ab98f67ae328c947d629f285ae9ae3a92db1b84474d71d398d5e358bce6759c39b393c12c3abc6d55db63799e1742d2f04dee90d866b755c3b1a6762b2f9204f6f93629d2f248599e6c228da9b2615d1eb2a2d974fee4936ce528baf6db24978dd71864e6c51beb8581bd03b8e04f561d756cebc494f1b8ec4cc8845e4557d303684ecb7253d577a8235a498c4536d37db1c3667296d8dcbc3c70d9cc6d34046d2dc98c43c5e061566b2dea4ac724ff9655bbed2e9f3788b061517b3b2c334d80c3d674040613bed0e525d1162bcc2ac1b2d364926ab8be5b8f236d35a906c08fac51b760e581ef))))))
(br 105
(br 224
(br 163
(pk 9 26 0x2f19c0faf0bd1d48a09ac4cefa7d7392785f881b6dd4a088966feb9f4c205e40f8d44756719d7f0d10bd462fd30773596e6d287ea5b86b0f4e19c51af0ce1f44e51f4d7c3333847d17911366b468a11124f7d8d18fa6b21d5ae4547a1d1ab9c67a212c7e17daacf65ca229698884bb44d47848c23aa8924899cf22589ce25e8c10efd1e70f28b792f8e21c884b3d302824f35f0c11e1451561f5b899b4b7621a36a8928c488c487e28e352673f06f0c788687f846b69849e872dc86d7f5df2531afbeca32e605456e2662fb820f1c3e4cfcf1f97aebf3d33287efca1c924d6ed131b41e6e4249e977d98d52dc459706799ca321d3c1e70c1097d8df3f2dea989f4aa492291933113383c12c6d73a5ce709c11b4e19722d121c493c5ff611e8dc3fc6570c74e11a2fb133f8bf2ca473972b1fdaaef9e22ec7899463e28f08aca49e34876052d867e156d7721ce6b4233e84bec83ea25d19467e19d7bd630432badc95c3319b)
(br 155
(pk 8 27 0x78d1f8b593193ffc2fb259f3175ab34207ff865929c3ad7b5d44ac6f1bb58b2ffa0cf2e759329ff2e15bcac910dde9cef31e7fb2cd6f2d78f82a765885d3fe5ef5cbdaeb345e92c09addbea4385461b867ae706d1809ae76114ab22de8722e9262138dfdf3faca972ca6307d6a138addf3adc349d9a15f95a231ae4aeb7d5a3319b056ab739fc2a3e8ca3bd747cbebbea597a8b35fee19b4f1b86b8dc2b25ec59c2d6624dd5bd417f62bf1f870c97a6058cad95d5)
(pk 9 28 0x14b8669aca961a75a1cb3d9c2dab161496e9d94bde985f08fa72ac306ccc2acd5923feffcff19eaa1cb445b2aea16abb8c1a6bb3f490e728f6d72788c2b915d2b2aba33fdfd6b88d1e4a73a269924d3ff7a8582fec7206917a9b9395f6baa3c0ffff8ecadc8370854be90eb4aa8b9fd8316758a524ce0bef9333c62e88f5226d0cb0f800adc869633a96f577c2c931f13359b7d18394ac61bd2bfda2e4927acab76b4daf3fd8a7aad01229712dc26757f47d4679cad75a8dcd7875c69b68dce2262599af1c2ad242224d9748d1763e108b0fcf7343aac83291b6e31945f62ca483a3ffcfb2551cd08f0c46f22967343b1b2d560be9aa69e8ce1629b5eed820b5642d572d7b842751791787a6c1ddc33598a5df6562926297548ae1a5ca46d3724f09b382d361b6dd1ec72562552dd9deafb1194b351e5a8feea749771b4cee1fe256d3fb28ce22376bb9c6d4155e111faee676300c7893d1f5bc39cc7321c6ad29169652d7dd5114dc5b2507b5b35afe0dcd0427317df16c789b829243d901cd97c659ab60dc2ce235ef49b707553b)))
(br 217
(br 155
(pk 8 25 0xd3107374b8faa2efa8f3fd64de9b2cafff1ff64dd1e728fad34bdc60d1477183e65189144f0fa7d1fa5c6573c678be1ee5d613ee330cb24533bbee7516b02fb23776dc6bd8c3ff70d0e9b3591165d6fca7f6044673378c34db9e0215ce73a19ddf5966ab6419fdacda3be7d35ae37a20c6f6a12ef45a2ee1bca3d44d630dce67d70f7b434ec1bbfc37ed5933857725ce5933bd2d61cb563c1a38d0134023d77d06faf8dc5a02732df9e1dfe0b9b8c6f67591a70e3c873b6683717e478c8b66d405f6230ef02e18ac5c994b53a37d811acdc12c6180cc48d5)
(pk 9 38 0xf46e6280bb4b8c9e6b47a3e6f59ee49240b64f359bfb41abd0117230c2b8fa1bd7b3bd0a87bcd23e7643b34ce76c78dd28e68f5984702f354ab6aff1175b36b8dcf42acd2247fec6568c9492e71d966c6167d5872ca4de5015b31b461a5dc3279fdc9118577f86b0304268317f7cab0c1a291c69e6740403217485f25aa37b596e18dbf6bbe80b064cbda498314d3e098331a08dd79da2682378df237cd9ae377f2f682e6f5ceff160c92dca335bcaf186c08bcdc2ae7313066723550e4906c10b977dfe8f13b25b321cdc65378888ce68f9fd1ecd25a206d13fdcc6349793585bac22a26f01acbfc8fb392a3de74c18d9c497a7ff9315e9f117aa3c4d012cdbba5c6ee18ec2cd78e04e7c9e4a8f6393e4ae4f965bbe6f11b131b4c62efb3a8fecda4a5c359323c78935bbd06fa592ea897022ddee0131b4c83f631b57240cf533e9df7581afb66c3bce8cabce21d8906cd186030d6c4464c2bb839116f0eef92bc80d8e235e2f6384b178035ef46d27ad5c3670cd4aadc461b436a5254efc8858360497ed5a889cc36b2df6674048ab8c9e78c33f932f202de083b71340442ed256cf5a912c8ead733b2c900b1d4de3689d))
(br 103
(pk 8 22 0x3c2dbe31e97ab2854a5a60b291de1638a68a6370c1f35cbfa2ccfb868762a59b46227d89d11297f5e4f2c74b98da6451b4b5be3d163876ecba5ac8d06354df3ac75e7ff9cddf0b631cb0796ac9e5fc173170e677ec36e987d4fe38759c3a36f0c7a87167ab182d4cfc73791958ef5707228f65bd5bec52b445e18584b1069eb70d4ba3b8da0b672caaea97d15bd7abfd058efcf70769dec0d52172ff45c8a634fcfefb37c7f6232bbec75ec46b2178116e1ab3c44469f914e9ce884fd50b25c6d4f889fd3caad613ea89caae6f5c311acbfda6a20f37)
(br 210
(br 163
(pk 7 27 0x1c920d01033d460f8ac8a5c1e9faa2ef39dbdf385fce907cda4ae7fc180caae62fe189f3e989788d243bfcfe5054983ff386b4a3a62d447cb9c49e4680f9ee6cc64cc4415fed7197904c5832d01bb53ed324eaf98d7430f025512552316bf8b7be312091493ed2fa8df12de0c23da7f3061f5598cabd2b565b9249019cc429b0d670731b36e106aac0fb3cfa5c5623c7)
(pk 9 29 0x82ba8e33585acf186a59bb4eb56982dd655d7412ca49048d6515a6c23ab1b41a70e09d6ff2d0a9116b12e3176a96bd1e96b5af1ce5d3e3986857ed22e7a8c18b3fbbf3e2d9703c8b9de8c69275828cd6f46d07a5ea9d71f3ef022dd311f7b563d07c1209d3563ccbcd0f6aa52ac47fc7f358adfd07dce369db05fe15607c82cf4d7661c2d47e3288da36b889ea6c9236af52116dace6ff47ecf0b95a92a38ddf249751dcbc0675b5d563ad552e34e7d33fd8ca59c22dc7ced0b6cb399dabbd51198ddf3b1691f059a3e8572cceb35b5de49688aa2cba2e8d30672569fa4dbfc719f3c174b3acabe1ba44442159ed9a3ff9512e35e3c95b58dc7f8f28bc9d92fdf171a3e0320cfd77d96e4aac423d96af22ea25b3c18dc59acf26d0db9a3af9c371135f0c0b3711aa0be90ebfb65b4eb8d3e031b4d65e2170c458ff85916eb0ab02ed186e18357b3711a7c87225d1df3eb7743b98c46fae0d15cd71bbd08b5d666c75e68fed62d3b1747b7185a2e096fe94d815a8dcd3ad51724b131d54bfa8917957a6ff311b9666b413dc7))
(br 85
(pk 6 23 0x27d53fb2c4a553a8a768d5b80c6fc5cb573393df14dd63cb1fb1e912a87a6dc3075e453b7dc35a51d31eb190e652d557fc5a3baec7)
(br 189
(pk 9 27 0x14475adc9e19f058dae4aaac3a9feae4560afeacd68de4d65a550b395051e4f3ee57e180fdbacd5954b5804a1f8575b31b57b29bed561570c062d0aeba9994ac91020115b7b4d7574a1e6c7d88d551235e110c3f49c61f8b559fe1ca419e1f4ed1a9e033c5af1da166a773058836bef8b48aaaba7d914c6236cc4f21eaacc1b04ab6446f4ab21ffcfb0b5c6999156cc44469b45d78fa7da996445447d7970b9c8a9f6b2ad0fae16b8756d1859b42252cd66d1adf687abaa175657b5c5f71aafa9fe36b18e617741d528d1e438d45c593df51c65ef2f448ed550b1fdd2f364170e231d71e2413565993e5bae07fec7912d60b0da22d550b5c669d567cfee721d56ac460da36e5c67aaa55eb88c451707d3c39b5aa9a716234d915f7c33ca515a0b10893dda6b511457b4d3e9731161ec7)
(pk 9 30 0x2f1fd4773160d7570af19a6181616ce6c1b845733a9f3d67956558b70df8aea0f7081e176ccd64ace2efe5e98370ca73b5576a59ec602c577aab6042a328df2cf960cb24bcc6d70ab38c32e95634687e4b8471b3db37a6327c67bd0d79739bc7b186974679acbac08da735a88b06e18556602dbd8f08312706d6165d5a888684fbd29f8e9620fcb030f544385adc438b046f62b90fe5be59786f4fb30cabc20f9fd636056835d605b5b02096febb564928fa3de4ce75b86a4318fa87338d4e52b66bd815edcefb2ccc4d6ab1b7fc1653445155bcbec23aebd1e5992e99333170cb32908ffe3895dc27f4ced4ed296f8c3739e899b7ee37d8edb8cbad3bed886d314a1caa45d7abc668852a481e5ec63b6a80d010fbfe4af21f5745e12cff1f0b43e2137ce6634787d314f9ccbaf235ce4bdf174aa925bf688cbda652efa7fa470ffab6368c308a92e35527bd06d3e83e7c55ff79c47e5f6e5ba7b13026fcb85edf4a79fb4db38e17df9271ae914b70f9e6026f0db833185f8322bed01ff3ff2dd2213a5ccb739a67a5d678c3725693eafb067337b9daee0e5e3688df069092b06291f67d36e9439fcd637f947e39d)))))))
(br 189
(br 70
(br 115
(pk 9 25 0x6998b8670c46fd760f2888af290d86233091b53ce77a0da7d599c369aecf4572c33168c5e253f34f2ca43615ca14cc6f9e41fb71b53eea088d438da5259ed38b73f0ad49f39e7cfe5ea5b7d3366b46625093fd3862df4cf2db927522e625e099f07898bd4f08baa7d7b1bf93b721a5093aa67365b90d6cc6d2cd964436b4c9fcfcb9835b8250c7b10ea89cb2fefd85fa629bb7d93c8b8904b4c9eeb0fd583d0968d7b6e4a40b7f64fbb97e52042baedbe5087d290cbf61f27df69a368f53e3d4fa576dd927ffa120f8dbc2134ae44b3c6e556df204365222430cc173edb131bf37a76b1be32eaf0a7ccb51884bac51ebfb4c60ec8b05add0c4f36966ecbb9720537ea018f4bf41b9c893c3620d773e26c2d8ccbb07acc0f99409c893fcb2aa93722fd32ee7cbbfb3ed6634bb368cb55bed174b922fcaabaf69f8dad7295dcb93e36888a65cdf44eb2b)
(br 155
(pk 9 40 0xef02dd170a2e9770c8d7b5cd56c9d5f24e9fbf3c0632b866757687d368e325c5dfbd468da8cf2ccdf4f4debb0e69f7aa6c6816e2e32bbf5c0b66bfaae9da2a1bce68e321c59f29fd6eefb028bafc6a35517997d91862302d88cdeefa1ee57545ce6152eaacab1942af32adea1b7d98d3331bb20e5bf7d1079b3d67c68e6cdb2590b30ea8bb570445f82ac6dd1f0f8a3372e0f71a5c110ff0dbb82177d3f98dfff4f4de169f1a7a9edf890cb31b53630c8d6aeb2bb11d2c28dba5ecf5db8651afcb75d1bf3e7aa193fd23d96e1f37a6cf5b25d499d94da5c59442f5c4cc6f788c61bacaaed60d6a5ea2759fc8355d7ed62fc4fdfa7eb3e1c6d35c551c63536ab947bcd617ce0b18a8f9b35c35d9eb5c798db2ed068a97ed63cdac2ea82d2e9f590aba5548f91e102dd60ded4db342a7f116ba0cb2463b5acdbe4ab1edb)
(br 135
(pk 7 33 0xefbcce7a6bc563d96ef5e4686639cf83488bab3df4feed0b1f4df493b34360320a79adb61ea58f1862313de59613deeb8acfe4bb182e7ee5b13f0aef5e47b8ee0f933ac1e110b91945ed8364e7e84e45cc938115e359a6b24e03b7069ec2d19e27f92cf970d89e2b9f47739f5c0fa7e1b62790f1071edbbf06894c73f1137d669f3cd6f27ca230d857bb09a9)
(br 173
(pk 6 27 0x166e35ea59ac7d43bb42cfedb1186debfa0f8f6e717b4661f9caf57e51f4363683efea96341ec72d436ed0a8588eec1a8f11bc649c06f3137aaafec2341bbcaa9ed370ceb)
(pk 9 33 0x21c6b1a3d5699bec1f4daec399bd762f1b471d91ecb8f406ddd9227d066bb17cb2fbef3ec54220e7cc566b60de61cb2c186c966c073a323813ece647544a1a3eb390d9647dbb2c88051f05b186e0e172c0854f5ef70f0c0d77fd98f7caa12b5906973fb6c46637a1bed2edd6177f6cb794bd5067add37042faa2370d3c3d8bbee7c23d7d511aad36622555de8f69f7693ceb031df3ec5931711a57a1b65a96873fb6cc64c5f8e5531adc44fe4aab4f8f69b27b1dda1e0c48966e185f07b9bbe3db5cfeaaaea9ee921847b403114b8c34386649c16ce56053f9b06dd86c77daecb1b64b3e445b4a4cfe5574aea7f77cbae13183d769f79131512c797197a1d8e4f311a6e4fd5edaec19bebbeb3c2f9666bd18d182d9177cc617c2e4076e0d97347363d9a3bb0d9fd1e261f6ddf8fb6b86ddec1bd43917bf398b17a08fa8f0780c9b4bbfabb3f85f118da0f2cd0746efd309e39df8546b3415a7e0487fb77cfb5d2fc66708aeae9b5b36b90f64b32fd0ee1ef1e93fc99af2d62780cf46ceb27f048707e3c7a6d02bbd47afd8c2c06a4f5aa3d56f2157786ea9ac2daf3e1cefc9e16fb35a0a3f1c1646dfa0e3a3f4c1ebbe7)))))
(br 98
(br 95
(pk 9 27 0x688dc675b5cfd14b582d0dce37eec1e08af55bb4276987c7a3637fd5680d8e3fcc435768721b6ee77d074789d6dcbb7ac50c56fab5dbd48383e759af5db6151217bd5da5cd65d117f83dc362b1c06cd06a5611314d198ac1c4bedae0af0ef573f78f48f337fc4b181a9a7563305782271a57186cd38634333addf71833bb090785a3b9febc36d70a98db77e69834de25b615cfb968d9afb2290c44f5046d29336edce3022d76d1b34a4d7ae5fb9d110e522c2eede24ba47b990c1ec75d9ad7fd25c6bf262ee178d8b62ef830586a1b6286617fe7bbe7885f482b85776fb93d45619fd870c6cae37fd5678350fbe3069107d58331e8d8e30c545b6fbd77d2bbbc1e15f0c2b1bcd27e0370ca63696bbc360f262853370cdebabbc3907915f71e74adc2c86268f631e84d9bf6c19661b4fddaab820cc54abff1e88f381a46fc55ffb867a730a89aa2eec9c1a54e2d29cabc18b43525b0356262f498ba39b)
(br 185
(pk 8 26 0x3546fc2acd7e2f5158958ce1a89bc2bfe25263683d8e520dbb23d45e8c9c69e8c9ffd6786ddb44482554f45f16e55a50be36d10a9ebfd54a5784c12d11a7ea718f692d7641df9cf54e17a6b1772b00f14bf17c2af128fd8318ad25d56293caa246bb49433915c3e1743e2b60c25b00aed25854f1e6a6cfdbf3e78a735e8db617aaff8362b9ff0e4f1e9313c26acbb7e8836b39443a89aeddcce19589517db9adbe4ae6f84e9c65b81898acfd35df83ddfb8403b737c8afbcd083c9c3db99e217c6f81938c856e95d0cb72572b2cf5d0af061bdab4bc6884df3f538c8a36b14de41966bb4d85f779cd679ac2a12c1bfc4db6f5e9)
(br 104
(pk 7 15 0x18f335861eead6b1453a08b7d42a729c1898b4a4f41aad9b1de3698b46958292b5a2f9a715a5b1a3db142a213784e13622e31584eb5be73fe2f18121ff509e0e5706fdbf8dce1521b14fe95f46e9)
(pk 9 33 0x4ae6b0e8bbcb3471bf3d8e6f4791fce418bdfcfd604f41bae0b927c11ec63c1bbe17c77e8ff8a6fca5098ae373b5c59da4ad185f6be9839a7a2e998f6e71a7f4ae1b7f85f37f3412d652510321c9e41ca121d48da70c5394f4603eab5e5d8af75313e797714c5c53fc453c214cda41da3d35a496bb77929074135fa8b439b4c3e87c335ae90ae7f07346dc3629b19482d3dabb73682b5bf6c51eab57e198ac1e6329ed28a28c7046b69d3f0be8b915f652e75c61b15a0afeecff3edeb1456368b5146f1b412f079daa576bf31d52a96a24c6a25d3ee538c2e8d5129624d6de18edd25dd8b7b4fd7390d8ec541d19545de73fcf5da5345f2824b7e71583ca4bc2f975eaff152885cbfdce945a13b665288b549770e0d9598c7a9ec70258da7fd11beccd56240dc75107aeefcc9c8fd116fd945777e64ef557258bfa2c73d5d94bec2df29fd4cc248a4fd6ac3532ab867a2b1ea79d60f6381f31df8e694a3de336a9683ebf0d50427472e3d2aefc0f057a25227d5b7115a7de69cfcbf31907228da6b41297ca62fb6393))))
(br 77
(br 139
(pk 8 29 0x3eccaae54c2f8f679d19e7b4baf422b7dbb4e3083253e9ac88bee316aee1c0d42b8ce5ee8fbd6e3d06917faedf6150b60ae22779f5c1dda0603555bd05f7857971f62cb2bcd6ed2eae377bfc158705b559afc32d729f62b52d76871b078652ea9b4fdcb6bd0eb707a5d71b5c16c36a4a58357665153ae30d9068b6ef0af860f4678657fad2ccd1c38f65d6e0331ef965fef55b8542cf12ecb7d18d06a972cc530e11ef2c819fe1e4fcda17d8363056c75870db0217c0606b95ccd6b3ddb1f0f6c86d0e0f5d9498e3c872c1d56737947855daff079ca6335f386bb2e7290da1d1e4080dde1507b5e7c76a87e55accefc71865319fe830d48e368df29df61f9742e43e8b2ac5f0c3030685c865ffe72ece6e9b8cb2365d9ae3ce715125bbfc869b25790b23)
(pk 9 31 0x5d95eef43ac83e17de30d3f11a5d3339dcd9a9f317d83ca55649e8b8659bb47d5d96443d1176ac59a1bbc4b9b266cfc351185ddc744e60beb3e91d6bcbb2c8bf3fe10f7767d5b67f0aa6cb8c59b8d0e6faeb2f39b02152caebbc59e2c0dce2ced4ff72971a1ce7446891fe51bbb8c2baae43bac06c73d2983ca63c5e02c6d178d4b68cbbcd33ab02876d80d6a51232f793fa6cbbb2f50a893d72d8ad571b0ff5f4466512ac5601fd9a77ac71ecf34cc57769b2ccfbbdce27eec7b3d2c995e60b92b0ae2f0377d11a7570918eec2a5ddd20b68fad47bf5291bae13f4370d651f791b413ce09ef5affb1c1e527a1997b6dae7f0a92bd4a22d36abb5971a7df65236b860fa2d88afb75829d5bfac957a72eb9d2e9fd7136df4fb587a8a9f7d83ed35bbb47d6b94f934ed4b8d571b0887971ff80b455e9bef0f579ade47b73aae0fcd167fdce3d18d58ebe196e6d1150ebc3634d18c6ae6cb566b58ff0b0d5f6e71ed835a91ae6f91208a2beca4eb7f83d6ad32b2adff1e2f07c566b07a661b7d94889168ad))
(br 120
(pk 8 35 0xed1d65e0d6c8c4df735141ff0c699b9b5d543678d74b505c2b2bcb3295d87e7f8d64beb857aec8989eb4c81b723ab0695c1abcdf634232cf0d29a0db9ecb20cc8d1405b3daa7335afc7b068a96bbf8a7f25737c803e629d6f363d62906edfe1511afc1f2e2ae4f6ba6e660f297d9888bbe6b413f88f1c870357927a2d34b93c458e31f78f60f3d76878d7907439e3a262bb1a39994ff3db5efc469b35a5)
(pk 9 30 0x398d1cd5721addda6f9fe6c467482c6bfc3affc4974e9263d64ec185f628544cbb5719ca28aeaa2652d70b097abc6f369deb065d6383cc5c34bbfe66d30946aabfde3668574cefc63aa2c7816f52efeb1c1eff47a0aa89b184dffdf082bce68f0e4366255de8d6683ca43286d1741099cd1e941e9c662ed0aa7c2f85d53ccbf865512094789fffd855ff5e5d7794adc1ed3310b55d8e7a26476445bb2434d8999c93cfefb5f8d03fde7fa9188cc0cc836fb3579e2dc66e11a434d94de96e0d7f66bd50207cf9e15cbc7b66b86963277b38c4ea7ad9296e6b735bc42637e6f6c7f3d1114d91ecd883620dfb26d7fb72bad054a4eb438c9e6c86cd0d5a8f798b7fd04156304b1434eb2d0cd04b3574785ffb16dfdd89e5f84468589f3e1b2dd46728ca235962c9ddf699fcc60d77fd9de8a823e501d6dc2de9484cdadcc06d70b294bafc5705bfc3c5d7985760cfe456bb3445de4123bcccf483aeb3cb0e96431a27af77e1fedd688d7829e15e7b0c5f682f94b6ec121a15d7eb8dae6b0cc5f042721b34251b1e5fb9905ae4c2eabce764270784afc3e7dad1ecbb239fd1)))))
(br 98
(br 217
(br 120
(pk 8 23 0x5398ac65df356a4f74ab64b68724a3e2a8de900d920a0e17c71a4841d8eb4554e7c09bc6659249471d6cf1e96f47be6b9cd56a9ceff0cf1c7d8e0eb6baecdfe3a29468458e8312ea21b8b6a2254aae360cbb9201c9d36ba84a37c31a7e8463e4de3954ec45b77dcd817384b4dae4186edcd674b2867f09274f1b066fc9c1bef2889399fa4190d8e7f0a834dfdf0cd36b7107b23b0301f62dd55959e6234eb410a927b4110ae41dc35a8bd3c73257c51d531cc83c398edf04979a62a1b278fa875d49702e496eb3df0afb4ef26d3ddf597db1055cf5427a56b8ebb3cbb866b2e4bbf4468ab7d8dbbbf)
(br 125
(pk 8 27 0x302510a651e13a19e283bc27b064b9dba573b66cb3d247b64aa553c170c26ac1ee8c71944feb1d6e1ff181f2509d6eb2c46b6c409b77e0d125119a57248e6877d9b69222626e4653a10e342a8249c5ab1e019cc15aab2763b4c198b983692b2350476db2b08bbd1d6b80ddefb27bd5dc69fcc4fd4d8ff6e8b64320db651492ad92eba63d3db1c11629fa8ad5b77edf03702b2a26f8da82d35524ff883bbcb37e2c49bb)
(br 135
(br 124
(pk 7 24 0x2caf1aef2cbd178cc7b24b253c5e359089087495cce13de4e1cc6d26fd07c31cbacbbf4c5925c56df7cef99c1f1b4fd1edda7f6dac9f3c366b77b78873a24b26f3b0ee3e25e3ffe7f9cc7b1da18efb7bfc926b0beedbbe4bfc2fa2da573d3f9bcd6d71d2576ab641c67659199f3cff29c4c0f6a6d33246d56e5c8c9d8da612bb896ec076e2fbf)
(pk 9 32 0x128fae15c6baa66115ddf6fe9ae3d22a64bbee7e1b5a9754fd886569a0b5c6d871e9ece682efa38d2ec19beb02031d858996bae2f672ee9fb1866ab31186ef2cc5bd9e35ecf3c51c7939af7511ee52f8cb7ef96e7b1477196e9fbec8a15cbde316f44ba6347a3c6f476598f7de19b78dee4887972b644a629f8c56c983e53328c79a9401a57134ad760d14fd3fb6c0d4a4f2294c953d8e65393f09cb9b44a03baa3e43178734ae1019bed31ec9b936e069cd2b06cd725b6e93b069cc6628ce4b12f3982593cd6db29ccce8944406ef85a7e2786d224cd465982dacab9f89e76439472e47eab457a77b79afa7650870190728056ee17698bbe1b278d0b37d4a59df8d309ef4b8330304bac12b32de0b02225f9312a4ff9e3087c55e2176b2782b70f141ffc63758bdfe75a4021077a1b379fa1008d9b4d8363a8037a6f0d9ac58cc760678affcd12498a721efc16863ad05cec90e7a1615d332cc36ff3c7ae490da33358bbc13fec8f612a34ec1a5df342f90cffbfbb))
(pk 9 27 0x5dd9b2369f4c6f5a61b53c1bc35c641c3b1b3f8c5aa6f39a50a677812c93c9b26b720eb8ce60337ceb6986fb4aabbaa8ae10dadcc6ef63b4cdf278dab8c83c3876709f5810186c9e36b8644e18a86d115c61577d25fe1bebd1604b7dae318e08551769b0287019d6ff6bb398a3bb620ddac88b5dde4f33ff57e09917e570c36518da827abb379242c8a4f62557f9fe4430756b67b66a6cfe10645ae75ad5810d98bb463170b0582d9ddf399d662de45d54eb872b6c5fe8877b7611b66ff1a1eb5c6bbceb5a86d8105cc5ddf3799447d517c623e8c35ab142f9667f4392e2efc13a8d31a57ad8e906efbb59a1d7f14ef54785f1bffcd76e2ed06ffdb2a89b1b3d3ac44e857394deef438a76badcd6ff3f907399d8c5febb0bbffc9deacd47ba4a73fe1c1aff41c7a4cffdeaaadf0a706ebb35d67fb6efec891141a5dd54163b6c2b3315754c6539563caace75822f6e318a0e1b2ebfed35f8441b7fdea6f5d8838db25fcd97f5b20c5fbbec5fbcbfdb19de890a605a4033314e07d07559426266b5883afd8e509fa43ff23f4ec88b863dfd928eaf))))
(br 196
(br 109
(pk 7 21 0x5a219b67bc9c8af18b666671b31eda645111b7272eedf27e96ca65db12662d621f0e98aac449eb24b641d6503e41d66fda744e74cc8a4f20ecd587f8853a8b37ec3db3411409071b68a2e17dc31bee1ad699a767842f16870a9efd9a22bb27f1f2cf4a1bffdb76385bf613a66a62d456313d44ec378ebb71d5d8ca49a273e9)
(br 163
(pk 9 30 0xf41b6e0893c51bd1aef8da06b7e5c637090c7b199a6457d9d8b7c9c3e11478358cdf2eec196e76c083c8673e4844c6598edae6f977219f2dd84ace625a9619bbe3b66a5737d8362bb486de534412961911b44a370cbc1e59b1d1f7e12e625e4e7ca537da3e52c71a3dbb57eb7128a3938d260d732283696e1819d223541a0d2e35d495be068f5ba718362d836571d90f9c114b8f6dfa2fb07c03634ae80232ba4e98b6497df70c6836dc971984b1fda25aa47a0c5b8d3b21fb2431738f4ce532273818daef906c729552dcec68900a1a5d2d84ac77da3e214fdc339afc689bf84466ff46a481f9b32711d442adaabbecd01bb4e1c19d2e17a3429b1d9e76cd84aba36a6c861b69bbe4194b06e75f8a74e370c076e27bf9d29c6e106a214ba577688b06767ee8c73478dae4aed3639b39bd7e49db2ecf4bb220f4fcc4db2977d0f8f979c346d036be50f91786ba8e74f0843e6eea4ba3f4dad339ca7b715b0f98aac8a29e15d5a6637db78d1cae36a7e62e1cdad)
(br 199
(pk 8 22 0x2884f3698ab3546fe6956edb659490da5d6a93d9cbbe19458983165537d78c53f408bbcef447b9ddea54784ab7e05d127bfaadaec448397bbd7ec64b81f330b63296bcfc8a4cd5bf5393f4302e6681167cfd6af5386c8aef5d558c7df49729e195b70cda39eb6598da299f9149fd58edc3ba8df0b41c3682d8d2d88f724766f7a9c8a4363531ea7ed76682d8d56535ff089ec568c5b2971edc37385914bb22b8644c7ec3daa5e62c5639747b9ae1afc5263bb2ec8a88e6fe6290cfe5d1dbb5c35120514b3ce1577a6c95d3a3)
(pk 9 33 0x347fd0faa6a23d836b5c2369659728cfcfb6222bada62d5126597865917a8d3f07a1c279ca5c5322287e539ceb6fc59e49debf1cedc5ede9b05d92ccd1a4b86347b1be5b94efcc618edf4662fb70d68b5449933b28f4ce2625bb768c2d364955e9b3c0d55e931969d88b948da450d8a74cd68b7462f0daf6886d4b94c456624e690e4ca307b866235d9ab52e4dacdfd4f1e8457c78a5a7c26be39ae7ace51279d859b396e9e0f7f4bd769be9167e980cb5a263af33b5d1f94643932ee3c87e13461e637e0a747762226031dba4a33386d07e9725995cac352da74cd71942dc9469b3383d1dd0eb5383b8dcdd444bacfc8f895bf2e2d16dd502f4224f2ed683c060eed1aea3ea996529ac328cce4f07aebfd0bd4a3b947c20dbf068f4da5347b84760fe7aafbab))))
(br 95
(br 156
(pk 7 28 0x18aac12838da0f59459f2b83510f0655b1eb644bb6bc6784dfefd25d19f4b17823c20fa2ed77fb3c10cc5ea44ebf60d23c6bada7501aac6dba8346291433fb1c06975d89fa8bde236b92734a97464bf3c76bb316d80cb44cfd2eeff27568d36437a8351e38343a8aa4daf35cda972213599c1e08fd0f04b5845d6fb292b0892b9594b1ccef5cd)
(pk 9 29 0x7715d4b7f8c33ac53bb09911e9d24589aea419c79b6bb8241c7066e4e1bea82a226418f7f909afa33be43bf257c18b24e9e48686a307a35dc4a8191ec18cc43138822f15d55f89a1b9ce6bbad92b9689bfdfa21bbee710eab78b456d0c0cdee4ebf3f443a21366e281aa5be0e6fa62e8c5dd2a59e245a13aa2df5ef98b7c06af33b17839bf1d741e5948b62d63ea1b2f1ad8c5f7e0b3c461b9d652cc47fd44c5319b4bfc73ec99b18cda62d16b34069b6ddf8786b7a7583e60d8d8e22d1a935d560a0e62819d6eac33018d358becf7246cc96cc5ef83554ba214967280e3cc6f41ab067e8b3c6948b1e94958861e06636ec672cabf4c43ff3ecc5769769fa8ec19aaa1cb28875b6305a55f68f17e9ad08a5dfe632ccd78e3eca4331586d0ec9c0673c5517aa3d83cd23c06aa7f4761ea2c71698df6bdfedbbfc751cc07d6df9ea6c622b5953373a5da6fb07a880ccec7167fdd93643ddfa948f5460ce3))
(br 77
(pk 8 29 0x97e73ac72f5d85c72e742cce4a53adb1ec6d2241c23f6ab178dd15943a1e7fa9288be00dce359a0f291ee967fa3ec7629fc2a529b1ecbd9a16d67f958bc66439786df695cba212529638f634867f20cd678894da9b3adb7a0d18a34bd9c2ca519e6b6d85f15eb8ce2b77c512f708acc50e9b1ec8612ce854a6b61e8b5b37f8ac346d55a1dbba5c41d0e7f9b4d624c1d12e89556dcc7416c436e691f9bff66048b4d68062acd9bfaef83e1e89160eb66bc595b9b5acd5dfa8347b4d8dadb73b5d1f21b1d764a76148b4daeccfdad18baacabba66030d8acfb439df1aff0b0bee4acb7621dea0e066b5be0446bd0a956b3c50579cab08cb86cdf368367dddb18f445fece3187b4643a9156a4abf547d8a430a92aed7d5)
(br 104
(pk 7 19 0x19221553d7a9cf66f91d421e4f2b8351320e0d1308ad627616c59ccf4a5542ac706f0d8a0dfa98a920b5fb1476aa490f99c2b6993ad83313a81b92672263b0dadaaf0619256d7e627cf2ae5718bb92969859590c95c346cc867cf6f98a6267699be4d773d554364304fda9c67f29410cdb617d8e17d2628acdf3f4d62a8d3f6fddba3)
(br 185
(br 41
(pk 7 25 0x2d1d479fac183dc959e6b1edb6153ff97e59928ed513296396cddaf45e7aff368b46fab6e61b76a3edb6285496ecaa95413387b54096758e1507aecbb4916b10eedf39ea2fff2963898dabf254f51e676303eb29be41d1dcbc5eba19ceafcf4b8f9c691eeb35b6c269208577fcb688eb35afcce7a41bd5544d83e9)
(br 50
(pk 9 29 0x511a598ec2a8f6d8983b33bf0559e79b6f9e15a3cb79c0015a9983c365267093d316d9251f38c553a865c64ab342a998f61bfe134e317dc7ea15a5dc20f9256509339497aad58aa1e875d9e8e6c486ab73971cbb58f492ff7d9feabced1c114876edce62afd88ec2738cbf0f2675451b4d7bd7f726b9b41aed3d666831f06b34ce172419fa7376a3c763d261d5a679e3d875071416da675a71c71966527e9ac2fbb4f9e732da2e70999d8347aa979aefc2a39d0d47fc73b3849d6822b769ac2fb063b39906aa492d7f9fefdb3cffc087ab5fe01a489fa9ce5589768563eba2fc7385651d97afc36ad2ee3bb6c091de1970eb58bea8c03c28fd2e487525481668d656b2a49ce2ea4976b48fe045f7e670a8b76e570f6a99c925e2f5bf660cb747c303ad7387346d07aed81518d4eaba201ba7fca29263ad860d1b0af4624884ba8f4191ee77aed1acf454e4c3a76f51eb9eaa5)
(pk 9 28 0x3147b3f5eabf60c4cf55a62f682454c0a71ae98ea3d9d9c296c95d2ac72e37696bee4238f1785654e34aedb0a81a4abb9a56f061d63094ef69063c4ccd769550d68b4bbe76b28a3c4cf13155b867dc864f380ecf127d64b4cc25ed06c7187434bd9a921e8da5956253b448f6b04fa9fa156d9da219d39efc0fcd0d20e1dfaad1eb9c1b559c788e52d29aa4c6766ba7fe2d824b5da2ed10eb873b5483c572e159b4bf6b3b4ed4a9d8ada48f15aedc08f4b696512d3c42a3bff144b52abcbf3107949eb1cbc240c5bea1d822b67b2d2662974b5da7cf3f746097a8ed8170cb57eff3f5da1d932ed2a3e37c0cd1afaa16c73df97a1d1f52df6ab2b23e1f23ec643324c4325771eb6fa46dd6c348fa215127a9df3dfe06907ad97eb4bb89bfc6ccf9ef125b018097aa274b52a518245dfe8215254e303de89fa8f51ae49ac2a7aa54bfe97f92b6cec87159757e21ad1b5c31ef098a8299d12b694c1ce30af365d8e1d25510924a0b924a9fa6b0a8fd5ba373)))
(pk 9 20 0x156ca5528f085de8b7d8314ad2add9443eb60cfc3cfc3335025f8e95876661d1695fd944950acdac61d5f8844ce6aa6725505f6f110492f4a22dea152516ff91fe0c7b15a5b21d542a0f06df968adc30aeef4635f636b4ca5fe161d632ca63bbab36d6c1a92a95c7b76b3493ce5ddf98b54b29d94746291d1e8eb1965ab7a8e5822d5fe98b4eb5c6bf0318bf67660c94b746b071742c1dad3323f5cb37fe3aaadc35c6244d0feec3d58384b3ad04ac3e8e29045b34ce5152596acbb0b128f827d45de73eca786410795b1c597865d47d8e6d0a9d5b087ed2874c66b959df5ba3c08a274511af576fc41e8734efc24bf2b2e329aa5509e19ae99aca1b07a8a1d6967a89ae24ec3aaae1e8c533f10ffb23ebf63bd43ae1fec56550f5c6d1b1f073fbfd37c928f7f9c95ae75fdda0b1c9c61e1b78670c27843d87b29b6a463159ac24435ba31cc06ce3355be1595fd2cb25b464347ce14a6bdc6ab00634670b5f94936dbfc1a92adfa2b2727)))))))
(br 84
(br 120
(pk 8 28 0x2187b36758ebf1d88c390a928c64ffb20e532927bb57e52ea8cc2a7452968ea31d940132795cb3cf65cb75d5022252e6c1b2787c22317a18eb60d61ca5f63d5e319294640e6b1ce1fa5e6ce8df2050ea59bcf43b3f5d4f634c9d7537f06044c674f46a963dac88c80354a78464eb25d434db586baacd0cc833fbbec759e3d8ed0056e6f4d854df2529c4ae779de1f1edd4755422affeb1854ec468f618eadd83445028cf35f8c0f1e3b737aca02a2495e51522fd31d60cc435dec618fab50d8c6bca58306a3a9fafcc6ecbb7e8f65a9c5e4ab3fd3eeecbba25d9ec99dd43a8a2f492ed88371dbe1d77afc638b94b4f87fcb28755cbacd37a8874f6ec5e2a233f8ec6fe0cc5e4835067e977df10cf6ed3ec46cdbff3)
(br 135
(pk 8 22 0x225a0fbbc3bbf0b6ef92436ef3d59bcf2df927cf08846f3eed8a5c6b8eb9217cfd14e0dff628f06dd853adfb3edae5a1e21ef3c2cf67daef34ff13c51b18d266447a75b65237d6b0be77dd31ec46bc0351b79ef18a72e8f6c185f725641d4b1edb3a498b5be6b0b733fa0f85a00f081d4a343a768cf6d8749e234b2921dccb41ca96f452deb5c7b5187a3578f18b0f12ffdcd3924192bc63b7994dd83a947b138f3ccbbe95d5c23b2f6698daeb635ca47d4f9d6effb3d69d2e874509e6b9d624933bbcf9e6b5edc215da67f58ca3098391af4a4113a3eae33e54398c63730d9490e9229d70bf760b7f878631a0f279fe447a747ae6db11af1ea665eeed1727)
(pk 9 28 0x69572ec7d35b34f43687079d77dfe4f0f4c488ff7cf37d06a0cf47edf5470e4e7b025aacfa50be49c77b170c8aadaaef31ec7b76ed230989c26fe2ab7cfe80ba66cabbac3d5f89827d34baa9b0b3ac262f267f8d6e268027fe912a7d6e626fe4ee18d1e3e93b2b6bac18c5fd8f1e85247c6c74fceb20e87079f62c8ac622a3f4dbfad3ba9f6bf0f95be10f5750f6efa4a4c69f7083c4abc5f83aa9b0b6b069787abb1bd29b23f4cd830daed88354679ac47e603c5e466720ee186bbc5f8e37c59768bf6ba9f61f43b60e64eb073cc3547b87fec8f4898a7ca5337d93c15c6c1b7e6b06b4b1c34baa5be4e39e0c378b0febca5bd64ee183cb36dd9e35b982dd7643d70d7f67e68c416c686384598e33c6b31b4d3f7509fb7de9ec4ae6f98eaa49a66345015e9619b7c92d721b27bb17527993bd6988b7e6c1f08ac631dda6c5bcae4f07979487ce498d0255f84e122f0c4507eea745bb1aecbb6f868f64510d8306a2cb787267c32cb118f0ffad)))
(br 115
(pk 8 28 0x2b6a5b347b2955390701b2757c6a7c1bcec756721d2eb6fbe6b083b5d5662346d1d9ccba17c33f5da31b8764b3a60b31a288396e2c8adb079adc37f7d957138c7509009d7a22f0d5706e96730b595c634a5aae170e0daa60d9ab2fb5eef6d993d7dda8cf3e78a73f9af14451d0cdce66d7cb3d657f1061f3eed457cec5b17e9bffc8f47a521383514e3b79779ca37275be0f9e515c39b)
(br 139
(pk 8 26 0x5d98a1de7ef347b70b5bc6259f60c456e6b8d3cae847bcef87825454f9dc399af2c183d0eb8fb4b2330e56b16f41caf5a34572d94699960e6711254386ddefca0f5e0dfb35616f1ab60f2cdd8f69b47de56eed118542f8f466c1a91ebc94ac978771eef0785c6781af5f61529479883c4613adc76ed4d858f7068cf0308a1ca4ceb2b842f80c1ffe0bedffd93a7e165d0a928bdae34272197676ada3c393bf0ec1b18fb4a220fbfc1e6308c6ce87436b26286d8152d2f0e3b21cda70ff9adae0f1ef7bb42a63e7)
(pk 9 33 0xd9d1aab1b5a35a876d6738c5ebecbbab5a98f5c23ef9674cfb3e85d3172ac8fab511c720e1d55a5d8e637f47d5a83ec52cda636c383baf1e1d0fab8eb0db35e6c0aad19ee5b74bc966d36baf6db2555c7d5a9ad0e0f672939fbcef55c1a6d0be8cf28cd63abc4359ff1deab8bdde9f290794659bdb28cf35adce62fff2e8b07b3aada6ca5ce030b47f681869f8d2cd1f5db179e1c73c3bd28d3314b22ff5d966c4974fa3ee1b5069d8ba3b06b9a521dd299add4c8ff34620ffd9ced643a284b1fb6114b7d3e966a5707dc26d10cbbffed0350c76fe31233ab2160dbf95834cca68708a6368cc7277da66b3d64b3d47febc360da21f39fce8785d50d143a6d5b30aec5799fdd216a41a2fd3ef00c5a994872afec6d7aef1a2ec7c1e69af3be33cd6236d94ebd1))))))))))
(br 174
(br 140
(br 155
(pk 8 31 0xddae3ca34fabe7e96ec56851ad6dc2917c5378575e534b86fae43accd745cac618ae5e967bc2adb1d05a496b07c74a720d6aefbb414b309275e88db66d9585814ba2a776adcb320d4c328d0aa1843592e94eef854651c6b3cc21a3b01167bdbb8c33d0aed0854d62db1eed35ad48ad0aacde9b186b41f15966cd1d01b6ca6d7f18f43a6b43cfd50ba74b4a6728dddeb3c2a6122e141ca3d7615cd6229f23fbc6e6f20cc27abc0b2e0baa0d57d1ecd35addde3baedb1b3a4467603b38e7cbad357c9e531baf60a86db28517659ca312bff)
(br 153
(br 163
(pk 8 30 0x10dea4b2cc4b287e4a866f73886de83e9a9d6fcf405aec08927250d1e75aead46895fd0e1c56f1e7593d3e62c537d3f56a876120c4ad62317567a5cf4d6f7175c58a235a92b54fb2286c2895551e975ab15bc5e12c196085737acc669979caa76092873ffe23d3e0967a62e711bc4b1dbfc478edfeddcb3684eb3e988ac1f1e78f12dfd81287eb76993dae6b1252a625b985ba5378259cab5439acfe6507d2bbfcc4b25457da27893ceed6853f2546185739414d6d71dad0ec1b18c015a8d56c21994772eed2dc372b9cc7bbf8fab76258fec24a9041b7bae6691877364fadf500e7eda69778970476ed24020e6009fc954ae0a6b6bd1)
(pk 9 30 0x2d43478ba75b945e3376acaea972906e356a4f65a6c0d7f39a6c8617d5ad2aecf2db171590633c588c83645ede29a7f9c278d4920c78bc88954bae2d16af1c8f5522b5982ccb27a1ff8fe7626cb75c1b0439478acd73b7fd107f5e9b7692acb30addb27c55af07dcb6ba8fa6b39bb5658a6221d5c62b544ca625834ff2b865610870479e2f17c5e17b96a9960bb412c4ad6598efa53f92436ae17d9e391ac66249fc34deed43a87ee710cecefa79045f208533657185d282a63f56907fd463c1b7f89214715b6a2d524a8c4abaab51bdac7d17ad068e45a2f8a504924aafbdcf630aac35744f57ffc71293fcb8284f4f9798eaa5feb50c5882ba3b35bfcc3b7f65ed7b352fb9da70aef5359fc2df6baaea2e1c8bab322a5ddf7682cfe8f4ba0abe153e308ed3c4b45644d0d9669fb347d3f9beaf6b2a2970a62c7f2788b2cdf66c11f4e60b5e4912a3920d14deb9afa107227c10a308bd8f8c16addd4410ceaf1e2f0510c6dae94af97857312b4f8d3d48a32a08963df6ef9ad6e76a7886af8c7ec58a647c1970c45cf88766a93535caabc9e9bf54f9fcb373a3c46a26b523fedbd))
(br 109
(pk 7 26 0xc72189adc274464c0819814531d43f1d80e47bf554b40ced8a19beba3226cd09ce62e9c71cc221f48e3815131ede7ceacf18b02a2de0eb7d480f4ae82a24804c2753c4951592d019bc28dd7b10c5b6ca6f5)
(br 165
(br 136
(pk 9 27 0x2cfab9ccd619b14769a9fc0712a57b2ef988343617ca6d305fd7e93a55428cdd737c1a8ecbc14c40c1ab0735cabb1053a188d0c9e9ed35cc5553c1b363a5a619b947d4d8e93c5d6257c6cd63b77d8441b34c84f0ae8b979aeaa907b3f9be8663777f4aeb887041a89f7fe93585f392f70a3dc693c0c1b8a2a93d35d735a93dccbb42bb2731fe6c5855d8b5d0c8c4d20f097b4545caa44ef994e103b4227fdb4c5305278d9361390d6e5d749be32035505cd9175286529b9eb95745b34f54acd0954675d737dd2168080ce69b04b15eea5974829553cfa0ae04b55b6914153ed0ec1c728f7abeb8fa0ae175406d0db313f22d8cae97694c57aa7f45f14aa6b192a48092bd5c4f16e8757417682b43d241d36c47082b775b6f724525780a6df8b60ed71940715aea3ea5ca2db42742e9d2326db)
(br 141
(pk 8 25 0x312f6bacae9404df57b11aca6a9202b098a096567520af0a166c4eb96c5dba83683ae1c85d1b2b1a06617bcb3dac1b0eac1dd2924792f7c462dcc46bbc866bb35703524259482fa82336b8d2ebbe8c30ae0b62304f62970a3daea15c2bd7ab872a784b0d3a2eb8e4310ad6522c067b8385725462e509ce2535935ba41ac23d89e5df7ab957ef8c8259be7624b5c75ccab86102dec675d7ab94fdc64efb7cd745fa5960d84b3a5011ece9d36467504b6994d969b3b384c2c40323398fcfab86ac9be9cda662cb4926046f726e97249d4df5a3399d310aebd8ec9e1d61c5)
(br 111
(pk 9 28 0xe906e08fa1c9782d8d4eba857134414f53135140cfd337d0deb904c301dc721bb5aae37ce1ed0188ce6c9c35ef5f69d2ecb24b12db5b2dbe9e50fc4f03a692f8d6df9b35cca29e99eee9fb0b319b5c95ee77c96ae361ca9eabbbed0beddac55eccb5eeda3e9be88f729ee651623277c8e0862d6833e4c1efdc5329c6fe9c6497cb38579c4c4fd2b01b4f6b5229837d3505652dd3ef9e9ee169d2f94c4d15c988a944f4befb4b94c1a975c91edc2efd7c9514d5b0d229fad392bd249379e3b22b38d535cabd9e35c9efe825f4929b198960229de30ffae5615dd45b8dc51ae0754977da7de3712dcd71a57ea975f6358d93f8255d54c32abc69f0315b117b982b8fb982d722dce501d3e02b6627bc775314fc326b2fad3829880e32974e58b95b7bfd95b9725f452dc8bd19f1be80c6c9aa51be41c8356ca7367b95931ac7e8d76e537492a002d738d552c2007ad98963364e71019da1a27dbbbe033deda73265b906b71c614ebe84f19949280c82bc3504eb6310d4ac2a70bccb5b06855b8a73585f5d196330d159c41ad543)
(br 101
(pk 8 26 0x4ff8ca21e372e8a64d43e9df71b8e9be15dbb90769c9b54ca6752553655dca13ef116eadb6b13e37f18d2a958d7ae6be9944479d3094d17312c959f6d94498d9570a3f9ee9f1162ade3dae249f43626a73629fc95495d06cac9a88ce744492692aef37d74a33c83a8872736b8153515c1bab8d2aa8a3ecb6d791e38ba476b74daae2b620a533587df72ae2b84d579724b90aefb1f6f60d9b8760206eae5311698dc95d7399571d3088c2b9ad7967a025d4fa6a0ae7b2db1782bcd415e3c27ae0a3b17a3da76ba6a74273624a549aed93f0ae3623a2592e965263a530fb3e2fe11599bd26105256ac1)
(pk 9 28 0x9ebaf6ed2aecea3ec13a5c2629f09a48293ea62baa12414561acbaadf6d81504e65f42a6d9a41ce6ef0ae593582bbe0bbf570150ea834ac2cafa335232236daf1df23cf7261a119bc1312f434f06b5c560963e9be41b23589b5726536d9d816cf23c17c609a7ccea7ca80a6dc9739ccfecd0d04b0ae5e0ae1446ab89223d1a18ece8ab8d2b6491db5b0545c2b932ae9f058f0bb04a7018179255cacde13231256e03478be8511af1046a6cec1aa632e097d96da18d82f1d55e09c52f8a713df7548a2497bf1386aeb29fd754d4306a985edf658bc69be3c2646ed290932e8f724fe233894cf812cec5fb6327b0be3dfa59037c98ddc27cae7aa9f9403045e3d835725ce13d83b467e29e7426460673f2fcd45d016d9fcaa261bb253430aeb3de315e285f74c44a5961b278fac206c69cd3e4f20e527f358ed1)))))
(br 171
(pk 9 28 0x418c27f55c46254797d0a41b2255242a24a1ae9a72b0e5755a82d0492ada88377f3985c9bc924a3fd105a0cafe282c0c396ae392ae3f5cab0a127d5571fc2a89cc0a5f60da8a6f52b13f570cca5df514961a8ad8a3835714d24be872731f4adfa948338f327baa6c5686342e8562c951a150cc06c5659cc2f88c64d721a48b71b8105f7cab8714e2dc6d12af67887ea7090c9a9f378a759e497afba6cf6175276c28ed4ba758430cf106e55a97d21c7221852d6be6e22f561999d49fa6b0097d4d6ea5593f378f1462b5a86eeb3291f647aebabe5f5a777d6ede2af5d655d47d521f41564ba2a70198495db5a4788a347b4d42b8ac7d32adca3a60a24da9475c0628eba553647d5d2814076ba180680906255d3f80e43438259fa2355f143fbac06333e019ca328d8b58f22a7ea948358afb5a915354fd9ca6ddf3f569ae4911aafea30868fa5d3ac864dfaa1c361c88ca339aae27ea6a82b78926b4d5571ed07bc1b1ae3692ab410e50e808660383735df3588c148f758ca6a056106b994e39d)
(br 186
(pk 0 0 0x0)
(br 117
(pk 0 0 0x0)
(br 141
(br 111
(pk 5 18 0x10c28d2ae4c262b815d60cc0c0a83817d4b343974e6490281d7507c560f)
(br 83
(pk 5 24 0x4d5583f0eef6848a7580c336b877d42b8ed8166ff4c4cea0f5ec6e22b24f)
(pk 9 35 0x8bdecf50d67502fe25987e5a95bfa0985820503b96c1b1e55866e95d41f0e46e75cd4bda79815ecec72879bec504b2cc9f384a380a3f3e545b478571d886492293c1f254e2871de284f933dfb9961ed25ce1984e4aa6c51db9c476f3a949ff027c4b175ea119edf3c3d992de3f5aabec0929dc91e5ac07dc7678e3dc8cd3dcfccdd0a6dd24f5c1ed3f405a73e5006dfcd26f53de7ce93b257393f4de3349b1536b71dd9e19a708ed2b84b57c27229e27b0f686b711a3f74a6793fee9b267e9bc493fd9e135b90d0ec5378ed16fd7d920096fe7b24a6c94cd03aa2dfb88dd24cfd0df7ba6c9c7eb3c9537b4022e98a353a87cf5b936117441bf90c35be81bf765ad4fe43d1866933d90d6ee9254e23b4793a9858acb37d3f4dfdf1052ffd01c560f279d6ab1d80c12f4c37ffa80967fb8535c22bec8796b74ba4b2911933e527503a912da168d67bd4df5df3f4de9f405888fc70ff41498d9fc3b9f5e78267bf569cd7457d8e1d7d19a3e487a9589b3a90292dc32e62a7506b00e9872f0902717493a89569dd2430b1e4d8f9efe8d74924a33f53ed72756100bc20f9c46bd4c2269f37b103649cd3ac86e96fb573a06f2b8547d9)))
(br 111
(pk 0 0 0x0)
(br 198
(pk 0 0 0x0)
(br 189
(pk 0 0 0x0)
(br 172
(pk 4 13 0x967674ed621545d07d41e4959552551)
(br 225
(pk 7 25 0x6d5133f85f47e1545ed56b7b397493646d321a5c27f62d7e84d467584d575c4452aa1caaceb35bf120e614f34cfe4f4dbbc3928c44eb35bec067311f242f85aed3a2617c64466185517f50b33a922d0a8985255951)
(pk 9 25 0xb521b5c5ae0149627edf5e7956e192c7694c5d24c1a436fa768c3f8f0d1ec92d1f9ae16721f74e23a9ae974d24c0270895c24d1e038cc972e47996c47d613f4f70da3cc56eb5aa03932a5e3c5dd73e5684e29a83e0f70a6e885d7683d01669fc957790d2872a51b5b836ae253162adea8ef923f4aba8d3c49359ec1f37c86d34a47fce2481cfe47c38074406d124b7d35f491e4610c69d8c9a6cd1d9fd849f80e778ec640730fd2f9ec987bb718555c2c41aaa4910c984ecf2cfb707a88cf6cf9ceb426ed5235b4c43f73dda75f3082bb46f9d938c15fcb5056b80ae13d80c074ae25ed1da3f300e99f4ba20e0176f493124209edda7d11ba5c1c07260a2db05fcdeee4431bfaedf46b5a2d5501f24394dee9b74d88cfeaaa41309fb8ec067b57df6d362a6c1a37f6b9213cd7b9afa62324cbe70b7d3842a7e669e3d219476b3c06359aea498c84c92b42603291d96aab8600887de2d3963f06e7e1d8cf48a1f85255be1374bbe6f95434baedefae49bc949255e6d8a9795c7f1294b7d1361fe8de82b3ce96fa13ef720ab3778156936a4e9ce49b4ea76a18b5fa0551b5d8fa9d))))))))))))))
(br 112
(br 170
(br 185
(pk 7 23 0xf70a9cc64760312b86bca5ad0e4bb6b12f7b6cef6301c9f5dd120b5d3ca5976961c09fc931c1fc87849e1a917ff9ae5fa6255e4d6af80e1b3dddf9a876dbfc873b178a898f53c97d4492f7785)
(br 176
(pk 8 31 0x3fa89d2c1cfead550be8b83c067a095e8f6d8f34b62f19ae7f19947bc3aa28e20d5f6dc11c6adfe1fc8f3f47b6eec2beb41f77b927592a09fc37e43237d6aaa3db6743abc2aab16dd91c721c7c8a9c4b9aab8c94d1be4c47a5e909b351e63ee054fed6f778c7aa6cd55bfcdc797f0674e951e2e212ab7fbc669c0c066ffa77faadbe14b4ab77ad934941f558ffeef2735abc6ff5720950f9539c6be3f933fdfa2c05ff7471cc983cb4760386c165eabbfa1c09fdce675dedb57cdb0d6fef14a876945e2a3dcdf508e9e3b1c6aaae69c6bdc35bfe6865fa554a07dce12f715cd5bc8b0c924955b8f6d82727c3)
(br 194
(pk 8 26 0xa7068e69fdb68086cc49275a718955bc32e21d4ab53782d7c833b0a9ffc8de3bf565877dc28d7ce3e42fa2ecb6d9fc2aff521fdfdf2b69885f45c1e0aaaef65ad3fc3e26ab15744595f12a9b19ea0b516f05a8bd7c89b4e5a8e2392a7953d30a61df262b685906c5315bfdc3af71daacb24ae5017fa54fd12a942aaa255ccf2e21398d270a6a5ff5a64524e50872cb07d6d7f9cd56cd37cc448242deecd269d682ef313f92403ab8994b6f860a6d64923f1bf2b523864eb6cad8d04d5bfc4f822dcb1318a75283a956a0f2380e1b2977bbe12139bcf2e2f7a2131c7c85078b894e4a807ee2663699fa3c54c0be458268eff2eb4db66370ca5deaaaf869fa4a2a70ce6fabe5)
(pk 9 34 0x6b968b45a96bb311880fdcf27655b88c6882fa45331cb14ff9afc3148a88e1a3a5a5355b35c3ab82cab9d2ac48b7144d475db86157f11cabf98f05a50eed9577ab1813f7f75cd6a56aae715e622fe4ba45d3fbd49a17c0765a38c79c2a7306d11a77a9fafead437ae6b05a3b18b61cd70f0bc5dd8ec47ff779ae0f98ea967bbe71749d35c62bca624f23a32cb8f145742d284a379d23ea97e69e217dfec5133f9dc557288b293cad3d925d0b0dad4a7cab619ad388dc9ac09e2ab85f37c9505fc2a3f929cd573b00f8d5bea3c94e3b0d398555756deac430cc814ec02feb5573983eada3dfe4d2551d30bfc8e2a22c9a6f398ec49ab82d6a38765a605fcbc6545fe7e89caa1cc953198949276eef1ae86603bfc2e8f48b3c74b42fcb4d6d7f9cd9a5e474789af9ea13b6650693))))
(br 180
(br 155
(pk 8 25 0x5a2f55ba47661d46555a7d2e6b47110d11fbc23af35bbeef4d44461b6c77811c97bbd43f394c3f1f5df404d61524868ed60e779acba3ba23596b6c2a3b2e960eefa236a2d3d1b05e8e2e7e15eb82ea91e6b8ac6cb53274766451caab5d3f5aa6c56971d3cc7f8045e52de51c754235d573eef0ab008b5acdc5a5a95868fa1f7bc2cbc50ff8b4dc9bdbe1836f24706f0eaefa3f4b8e85)
(br 165
(pk 9 28 0x16a6dd272a0874bb45d28665a138bdc41b8326e7e2fcb06a286d0129a23b3fb6c1dcf9317a485f4a75bab68f2024977cdf46ba5ee2d3b1693c8e1a72bf8bd289e5b8ed2fd13944498922f8ac6b136b97c1114b44eaf91e4b51429df168d73fe4c936aa17db65a0a2649031ca107f7749796f94e301d5cd384f9bd3872728c38b8bebe5051a7295f41aab6f7a59461ad7dcb0adb77d3b853e6a9a4d5074fc37c8338a6f91acca6f17b6b1b0a74d97d3dfca282f4fb7ab135531f8aa9e1b97396d354fc4679668e3fb5a8c5c5e0ee73d2c7251ef079fc24ea19778be38c7e7b8cd522e598d91713186dddfa23dd93660ce2e9187c3573e2fad3b1836562ee7cbd5608b02f93a8b130d9744f0258d1d8509b7d114453e2db574f8b80a2cc814d6bc224f1de5e38f713d68dd3f0d0beadcf8bc6ce505378c96e7d01b6c4f63068d00933f9cc16ae0d7ca22088d9793e77a423ba556e4a2db87e6e42fb4e06a65bc9e730189a009fa2c0db74ea2d55c6ed70daaa7e0a728598ebe0b4a55cbc8a9c67e80c7464450ae99bf5)
(pk 9 28 0x290b5e5d5a8fc3697410cd555f8655e71d82cd6972b1374a1d44148fc618992e8fd4b19e189ffef56d9ce944f4b82e392eff4daddee26a5b2d4a091e60d4af11576a5b2d5f24b1dfe4ae95b9942df2dd9abe971c3531fad1db6dfe7374b1c9415bc5a79e737a7e73c7e32807c3412fab9fedb1347e9727d13bedf4bd69284adf5246faba58394baa4fd4a6a306df4faab16c5b306067afbba4a5d11affc24f3adc6fb553f74ab67f55cb5ee7ec78927f28c7dd9572d7f8d9c3db0ffe5ee9aa5f4d9143924939f3a6322e1a20eba41bfc4c2f84e8fc4d45cdeb505a1d6ae177b5c6e9fcf8dcea2c07552dc33ebccb5d0276f569fa932dfa2f2b795a2293dac35bfd3e5c4f193c933a0b09c3339bd51e150189b1596f2922d16f97a9d816bc32ad019ad1f8ed576305a7e038edfe1a7f59e037789bae524faadc35a43ae8e874170ec02e5b394073284d4f3e57947e9f9147465509578263e7306315add25838dd6e3eb96e7cde0306b96f5c5081c74ecc532faf0a57b182f2c5e9f73058bcd6499f65a293e77449b3dc92e480cfd69dd2cb60c974f163a0cf3dd78bd6b9d456a82151c4f2f63960e8774a88c91)))
(br 190
(br 156
(pk 7 28 0x4716cb2f4d458572755a88faef50ec5f29ad3592826b4e9810cafef92ed73956aef914962e2d8f35ea82674078e23bbfce190b8277c4c3c452fbb03dae1520c3945c2c6e24c52f0abfc76ab93c92e763a2e75826ec97f74120c4c2c1e365940972e563144b9d2e44e709db)
(br 117
(pk 5 16 0x17734ea02c1854feef80e17c337f948edeebb0910e26adcdad)
(br 141
(pk 7 24 0x5299be096b7bda7cb8c81702b53ac4787417f47f4911ca687d734eae2cb73b0ec6c1e23b4e7c3f857f79c4f6b914ace11fd25ce5bd5da674b6aaf8a55c0aabe9b9cdc3a32cd35a080e75b15a66f438dd4814891e52476b8e9004caf)
(br 136
(pk 8 24 0xf71755725f5e4ae966adca41962e164a7ba86a86fcbe8a19adbd249363de6cdf25f1a5d39a3f1e2950a49a976e5b515e8107eeefbd56edcc8bcac5292b402cbe33eeb747e45eaeb53a7e528e2f3dc286eb436aa23d98f7dd25acf0be6f055bbd4ec0854bacd74929243678bf88a1d56ec166bd5cd61b0be22e93951faed0eff0aad413d1e6dd2ff77d761b110a4a73290ca5f275628285ba4ef8daa96c5a3d0d933b0293c1ec53f8edfd97)
(pk 9 28 0x1147f63e7ca5910ba75cc03809e295fe3d3b7b8548f325bf7c3aa44f32e3dd9ad128281957c7948d1da4b192092ff91e748a154fc93a60ea3e7c448a3769cb945968b9ca4524aa9306d5c5a2456292784a381b43849426b595ec95aadb3496dc8a2d9f605d2153c4f73249c06c55e973989925fc3d530bdfe4bc2bb11c3b942b6915a60a0149f792c7a4c23a7ca7eeadcd8e1ffbba4e26f5b453a4b5a9424576695dc34b97cd32fa72ad5ceb43f3648bc06a576122f27b5d7612aa78d6cf83f89825f082bd1baed4ce2addb9b072cad35334ed45312a58d329db9b96ee6f8bec7e2fa8eb29e2adc966c90538c95ede5b94dce0af948b9622e0779f9b256a29c83ada8e0274e7cfe37594a122ada29decb8e1f94839a5942b296f7547e4527e5d1d9653fe96e8fd55fe0abdb5cbb3132cb2e50ad4eb394839156d7f46c13307170998341de8a75e786dea721c629f4edc43a8caf3d372b96d41bc60d47afea6d2b9cb5b16fa60a20e6e542b286c4f23cbaa81aa5d5b5a49cb2ddc47bdbdd914294f97aeda76fd29a69958b)))))
(br 90
(br 210
(pk 9 27 0xfe4bfe44425544d160d5af54962f32fe7ab192fe68a6a9eb5706818363db6151e84b86527a9d0a836aec519ab581404baf5392aaaabbd7ccb9ea276f05b89df0b730c6df443a4cb2a483304f0c745796551d516dc12ae006351e7162bbf577919659488b789925c3c71572dd3099d0982d1148edd844ac0bae5b5071fd782c0c27c30351d09d83398b78632151d890062dc392ce1a4b09c64fa9c3db9b34c743a1d413078e5fa7e43663137e449e5a6a669a69c43aec9027cc967f45397e0e311c7326b39d3601f648192a7a779e01dcbed53e7229a5b60d8e78bd9292ce617f14d3bb09c7997dbb9e3004d341dc32b622bb2f5e7a00fa825f4dfc2aa86d8ae19694b6c41d111068924b632a749c050b26249d3d31d48163cbc3a27c31e3ea0add8062441dea2d536328edbe5)
(br 230
(pk 8 26 0x43a894415a6875a8b536e1a39a68a77f7c7b54642739b2c9946ec0612012c0e4c1544eb39857669d02969270b7cd2ca449050cb4d68573fa67504b4961ab686c8e24eb669be74055a33019cd577f107f19453e4dad96759fda6870e452071916f3ad455dfeeca30426bf88f6e759ae75c3945cd6bb7f56af194c293e137bde0182aae364f927248cad4375425c316411d22a884b3406267f39968c8a9c5396f1b4e3db6203058c1b98269afa035a94c2b5c7a363d9f02bac9fef1127f348f32fe8f58ca5c3c76b850791c7d09ce6531d1eb5c4c268eb5451fd8e82d749098a816ec7a3623c5c82f94130b6e3d9f70c4555de111e9d525ba5f25f4dad09c0c5bb65563f5)
(br 240
(pk 8 27 0x54763745cf944a3cb289ee1db9151ce1a848f32b6c4763552dc26ec635009c3520bc266be4a2f36fa63f91cd3266b15b2ca61b19492526370f1c1bde0da8829d1e4491d6e794d779a674e6ab8171c29c0c3fa2f0c5b1e06d8ea90ea44cfb7a2db6f0985b5c275720e1535358c8ff0e03a384e8aec7669ad1fd794c6bb534d486c766767a7e4ebbcf64f0c7f3591ddec1896dcd83fe9b926b2484e5089f6e536dbbe1576ef0db865263f531c21f4e024f5d8992a50faaa86dfd17f0c8a6b73a896e24ecfc91)
(br 260
(pk 8 22 0x872f5a2de711cc62c361d26340354e7e1955b93bc5f3fae188e591e43acdb7766b2fa0f285a663b717cd9bc44e1ef1acac5ef3044fdb9bca1aa0b37f1c5ee2e3072841dd0456e11b296e12e9d1493ed326ef31b6cba271489e4d36db41cc7cb7a135ad04364fda942ef2f76629d307dae4f3773e82228701ceb3c5fd23bbe0fad5765ecba596ec62b1d2de3db74470b5aa91769a3bbc838e80c45e198de36d89)
(pk 9 27 0x1a98cf8419953a1c19d51c34b5e3c8ce3d6a2489aaf8e25c660ea153dd86db61353c8eaa5ea45f41383bd2c7a0770cdbe0fcf9cea56a4bea7a656c92e96c6699111d3e24d30a62c48884e2a7238d3f26337f1cac9f0ac9ab729e1ef0ae458ae6cf5a1ff0c4d1ea9857a6b5766fe91c362211e1a4b0941c19967f951cd1e4289817858a3273334a6b47aa48705d323eec1b0539bb3699a6075e5b8190e0ad723a3c64e649e739ea977c33864be9aa98900e8b6ce81ca0e122b5d8eb87e3069326e994cbc8a6f116ea2f2dc17a6f4168f4b3be1b2281ca5cf99ae613325e7f66ef724a43b549b4907d132de9663aeb9362701bd1ef24650281ce577ad35d7b229b94fda856c12f4dfd77dc92d0a5366a7dde1b0193d54a65c2b55d8e497782806bc88ba5bc308a9f7a2f52599cd9a3a1524a1d6aaa23762aedeb707d0e1566925552e699e8c917f58cc50e93dbf5)))))
(br 210
(pk 9 34 0x6b2903de41bc51337cfd659d0a5e8b39e0828f488b44fd2c580c2557d314b09d6855b652c4b06bc9f629a7572f70f1c69f86266f9e91c74f3a65608cb96fa81b678ac3619aae6d9d131d8a5a1dc935ad5170d934df69cdc9facbce456b4a5e9b1deb753d58ccd2d0baf8561ab55f404939be2fc19c4920d9f0daae4f8cdfd04445ea42f38a3f45b1f41576c1a5d810d5aaaab9be7e9d0ffe63c1ac625471160670dcc2b791505ff856522f3d07d760356c7b5403124eaff160a3a839665bc9d9c36593029ee387912748fd14565279220b63112de8fedf320b130189f4a8357256fa82d5557114291e27a5e2790678337974e62b1d668ee88dba226d7229d651699a7ce75c31057aec36e73194d8e15389bc954040659a1ceb078edc3222f16f5058559a716db5d761b09a28513e74bc2a26bbaa1dff4a2504d5c322b4177c0762a0271550d98c337f86469294a5f169b1d0c936598300e1b0b294d4352eaf86635f7c472a724e32fe266f8744e1d79710504b99364416d32b1fcf44fd4c615e5ad05836741427a40b9b0eb4c36e94aef9c49b13833631fef942f2e8a5b)
(pk 9 27 0x1a60b1feca1d490a8f192c577978bd4888f6a86cd3abb6d76631e6ca1ca960a52f4cd32b5abfa3a0502dfcd6a58edea1fd5de26a96ecc954d4657f4756a528e2269c75651b6da3cf560d8d684f3b3221b1dca0eb475b7c307422bd69349e1f2eca59af04a436e193674453c4dd30929f8e0b70d8f5731d8db7ce14db89ad6d3254655d89ed34a22d725bd2cd3f664134eded463fe9046c47bdf22b179d07ddf44517a4a5a032be4ae20ead0180eabbf8fe41897498c3ae7d44251c2a20f2c312cef7c0aa26482e6252484bfd830a96899491cc7df444de5835a86d3ebb394071ea93f8c7550e0a12e93ac649f6b84a38b3141acb8f3f826ece525110b13238c94f0c97dd23e529de44a761389592d96df3fa04b494f88aaf8e16aec6f0afe9731aa857d487093e42a0339b1c9407e75ec2c3b54ef222396757175df2856526b2cfe9ab1d4b41297393e743a36bb69bd1e91d6ec18558ecb34f9dde8bbfabb0d8531d8cb3c75c335fc63598a746ca5dd9be6312133c80e0a22f19be7ab4abe39cc7bea63253b02da7d4b779e213c1bbe3b251d47b35964b9104c5b9ddf0ccf9415e3f4c9f120b0331d1ad8976e3f))))))
(br 105
(br 157
(br 135
(pk 8 23 0x2bee78263aaf5ab0637dc59c8273a3b5b8742fbf8afc81aba418a759ecd6318dcc8fed248fef27347bc6630e4fd15ad20932dd3e7324a7e7b1feacb757c396e71d9efe16a694e78d48bd071ff4e14f19e306bc7201dacb3e4591a5d659cc73270478e960d82c606d7cd3add8ffc1a31ffa5c076bb02247f2b15f4aa48b1d9f9a97c78b352c9c8fb288197175e5fa59edcadcde59fae797dc98ca13dde6be3dce9ccfe8e331bc783159da31e0d6ffe327c1a48c62d571f)
(br 155
(pk 7 24 0x15f3fd6ed1d2c5dff3feca02c69f175fa3f4ac87f2cd5e7f17596142f7fab3cb59e3ed1ec7f3a7697c78c524389be5afbc78ec7d1b8591ebc83bc98d562b7fc7c3a4f9702e3fae0b03)
(br 115
(pk 7 22 0x133ac9a1fc9bd724ab5255ff8ac5bcb46fb4ba79742e49fb513d3f3513d3eb2b4e0bb77f8f69abceae0e3a2b31b470e0a5345a6a10081c55a9115753f4f806e66368c6e0392475a78570a433c359a4f1b9bea2ff62ecd43af5789aab4d4563a1441d567f9487f168b756e0e5bbac2b9567d177c62ecd4fd2480ebde4f45665)
(pk 9 24 0x531769fa231fd8fd2c19ee9e0df23d5fd8f6e3fcae15f0c6273cb268f95f21d4acf39a2e03af336be20c2bb52fea7ab18bdfcc1c79c97a7a837edce7b3e0d47f0c0d4bfdb06d19e93d0f8e2e83483318725093d1e03a1f060d47f0dda0ac524f5279cdda4a8ca8f9f424aae4b3b24539c4fe6b4d9f67daf1253cc64a9bd37ea976990f3e731da3ddaff3f56ef37b1b85226f2234f3ef5d8ea1f62e4fb1f73562b4ba79335bf92a0d05e4837d27e5b6fa57ec91f6f20b196e0d60d3c0c2601c0dc947cc6e9255dafb2cfb84fc9bc37d413749ea687210096ee9389fc7dfcf63b9dc97300c70f0634e26b76ba4fee492a73491a6ab49c92ba1ad88ca9f13c99cd64de5dff2c8340cbaa58349545c070e7ddf6153b89cd16d6e22b2ffc8b9748a3d9c56fe49f79255eea5add967afdbf983188d7ba7e4527aca2301d8c41cc66e72d88c630e14f2f578b))))
(br 155
(pk 8 21 0x158d05476835b9fcf75c62d7159e316228b93ef42795f92af4c9a9fd0e7288ad46b370aee1af5a5a1b1737855a6ab66a02fca97738ec7ffb0a3c62be19f67ac5e6a82d5d76f90d3d70704b51553a059eeb90740476d3668e9fddf158297818732d33906bd3e3a53ff154375c1a067aef9ae74bdff1f23e76da83d3f7fac9688a6a0a35a3ebcd3f25a9d106f63c2b15453959ec7cff3d1588af63)
(br 156
(pk 8 22 0x83558b839eb8e1615c3a1e4ae4df8ac88bed49ac529e15c63aef20b03b34fe26aa22fb0e5f883d9cd72cca5c1c2b83c4c6501c2c45f6b4137fb398a6a5a824f3702a06a34f503559062acfe0cfe3d548898ad27ce8a415c8a7ffc3e5509736ade504afb596ffe5a3396f7c160b5a235222949d0d62dfdc495c75fe5a454fb60e11b8960ee4ad49ff88bac1aac7af27c41ca5c5ea3b137e2fb47b37dc4908d53463923c8b56efbb4d64f4b859fc52b476262fff739660f63d94314f2b)
(br 165
(br 72
(pk 8 26 0xdf44dae3b05b313998cfe15c46312a986238d969e4c6fa149abf98c0eea4e6134123254587ff51153e4fa78b05c7ce6404feed82e494ac955278386e1bbed3da31754f6220fc8b5cd01296ba8fb356416923bd3805bb72638853fbb51ecd398ec13edd34de139f6692acb5a9faca3fdf0d726b37b7ee4a53ee0e8f669cc778e09d577c7b1f4832e95f1a7070a8f967f96709b5d6ef5708ad6528d352aa28896b4c739f319fca5a763989944a82daca7cce7323d242d29f6233cf7cc5c93faad1e01e5c8f8f91e4a9f452912a484d9d8e75354cf158fe2b86ad5ed8322580c6b733182f5d678c704e516a48c4283735df4f52307f4180d0696d7119ca74498f5906b38e61a5acd4cf2542bb5eaaf)
(pk 9 33 0x311d7118f4b34631e47fd91f65208ebf92a1d6be8c3ab26b52551d1c4b73780d3613b2cb36b82aac839c9711ac516c31e15d2acf618b3a9385fc23fc5651251f8f02edc751e99e675ed38ddbe413adc65119300b29b53aea67af3be9e2697d54d80e17a4adcd6745eaf93c4d33ef63f89b3a71f48144c1726747a67a718f63280c2bd53712557344020b04ab8c38c74255c516d67a6c75067ebbecd04036e438fc9350abd2e8f2ac9acab41150e3d75ed32b1352d56d6788ce64ab3578352407126ca3c56ed2cc4ccec67a89969d9040b3e53268833280ea5af6620ab49507852588d1f39a6de360cf1bd6becd081164ac74918d516fe23b0a6b55f791d4176aa8a9c76497123e4a254094ce23b1194b1ddf8f23ec85abdda41aa82d8e989587554359c4fa088ea778554ce410b7a86a04826529b1c982cbe99c46e4a3c765a2b63f7))
(br 177
(pk 6 29 0x14fc8a5f99f707f251acf69a7fdc41e0d9a76d58a59bfe2927442704e6033351f49083f24a49724e66f018c301d56ce5aaaea8a2feb46f412df53a2233e8c56bd8dc2cc6fb)
(br 152
(pk 6 20 0x3567b06a203a7e7f0aaf492d31d7d3d7fc56ed31ec8eb67250a2b75e34b4598e838ec4cb3)
(br 124
(pk 7 24 0x5d48a9fab637fd8de7cba60d60d2723e4bfdd7c6f29fb96aff0963027d01d8370b4eb57f44a9f544937a93dca48c4c4d425b871ce98ec1b15ec1532dee809c4c52b1d9a524f7dbfd7944883d807e10e4353f3aaa6226cd63cf8e13868974cd255be7137ba426fd989153f54aabce8e3fec711f24137592d)
(br 103
(pk 7 20 0x1ff8e9e3b1bf8ee97f94c405bf561feaf023393efee9a21a37f2cb77f63daa57659f2a8acf11ba5fec437f1dcce81b6eb47b8dce6ba42fb7d7b1b8df675107c9f3586bfdda814aeb2cbfb18847e6a9ea62825632807338b11)
(br 194
(pk 7 26 0x3968a452b5ae799f149669b7080fea794a2520ea96a55599499d88c414a608a7c9754c9e8707d5b4f9e534a11065aada7c2e4a34380fae29825a850a7e734833f1c29f4ffca5b20e0d56727fc34c68835ee491d8fc46bfde5be7113dcf1c30d8e452b3a2e8b)
(pk 9 32 0x9f0d313ec677f7f9355203b9c46822eb06e9254fb7f0d1fd5f255cf011fd693e70fb93edc5d3ff693ffe4163445176cfbbe82d368d0173a513559bbe6bb946b231fd2a0a023f81da38ff9398f33f540647d2424adce65d2296b108ac548c5fcabc1c62070c50612ccd0316f7fd4e86282d35177d6e4d339d3cc7c46b2530efd8c40d656b8dd17110a160b0dd9c927335bd4b53f3fc5d3a80ba53f0d01cabf516f9103f655a7ee215593d5243ba3124889316d48de57fca1c14e6672dffd88a564839746efb339c42a0627c37ca0a6acb7fb46030555adf3479339d8f8373942ba8ad68df66b0519475f24c5ae49a742b9076bb1d5366fa8b649d8101a1df616a5d2821b949bc74c507c8b5cc5d6716b89e60249591263e157f550ba746e02a8aeebbdc5682b2aa95786224aacc4df279141b836718b98353ff8a027516c6f7f59358c4bc47d57b1b8ec2cf50affc7))))))))))
(br 175
(br 63
(br 157
(pk 8 23 0x249f63a414934f4619f93ee963d8925d163f924496f4b118548f5d129b3782458664191f351d5e2fa22bed34d1ed1e3b5aaac53a33cfbf184eb9e4e90adb9bc331bd756ae74b935daa23b62479eec4469a8ecd1a8acd2d2e3da282c5f5f5a47c59f2925a17fe2aed7164969c2fba4174564b48a4c5eb72ddfa3d88df6d1acad5571d4d42492153f8ed9a8f1346818c49e76d5c453fadc4615f23a3d855d2c57ee17d6a4c839a4d5835e3c8939aab854464ea3da57fc7edfe3eeae763ff4fa84ba78b26da641c6eb770aca8b9366a3d3511e0d71f70beada6d8326c9a5759033cac45627b918c786ae595e06d5c9fa3c7)
(br 155
(pk 7 23 0x1833fc5c1b6f0bac79fc854ac6e1be99e7ecaff795f8e318f8cf3df06d582ea9c90ab9dfd69c6e7297b4d571f10678dbc0c20d6b5f7dbbed32f3d846f2f1c788fc7989796aab588f3faf01ad5562f418c4547611c7dae59a5dce53b739d1f3adb)
(pk 9 33 0x16459d3497f80d9a3b158c713791eda747c7d7dba74cd34d31f467160d9b5716a183abd9c77dba477a6f19adfe498f2afce1774e887d5334f5cd313f518e35ebe7f559c6ae41866f18ad44a3df298f67bc7c2a250334d24691e5d12a565f496cd319e3ce17f0bed1d2c833523d14d6a3e5eacd31ffd79a6b4824197d52687e3669ed988a64906e3c0f670fe9f04455ec77a83546dc33c78ec060f5aa9651c7e1166b541f53eae0e4a307b1d367f33ad4c7abb78c568b559946b660f47bfdd2a282e147e4c1b2cc33c496e126ab925831f470c1078fa6e53f229263ced9a81e067bc7ca276ff1374655f9cb4f7f5d3334de1b2d7fbd76ca26752d57fb0689bff0a3e0b0670c7fdda72694cde2ee38df0326d88c53a8df3b12556571895896ecf724b4d66299f48f711be491329b1d57fb347fedb128b54f4d4cf04e18f8ec03713114c5359bf84d3471db7f93f2ba223d2aaedb2e83349555b99d8fce4d9eedff509feab65ce81a20dff4d8e3d895c94d456532cd0688bf065aff0ac993dce710daa988b31db61ab720dc1c06ed66bfcd92a25f51f4bb4e530da098326aa6722ef)))
(br 98
(pk 9 30 0x28875745d134976a2f9380fd3da33f8de084dfe0713c6277be13d2db94b2781b5c1bc1aa252b0e9b793a28e3f62cb1ee77fa885434c5ae7fbb11f45a30bacf6e33bfb6c2abb24bed79ae6728af5573b6c86de47b4c89357f88645f61b1d3120eb4454bf796e5b8ace21531ff56d9af759edb0d248917bfc767f0ab343544b75a8e3dc7fb75aed1dcd8437fbdc12359a10795e3cdebdf609e917a9819bd2b2dc928e7e9ff2e3dd701906a82212537ba1bbeba46e3b6686ddb6c4ec80cd7f095620516ca27f488ae213533dcac256a2f873ac7ba29349ee729ad45776158dc95ff4117fd8977a9216a1d7ac8375a33769d62d41a5d05362641f4c18bd3596bfd143cf7df7809b2b5698d4b93dae434d92e7f01aad68a12682494716338e13abb3d7dba5555b0d8f15834492e2cff43167c786aaf39448e41aedf66fcd68caabb7f90ceca2443a5dd519d6e3427b467153b47b476cb72dc5bfc7c711d7077791c8afb00675f67f262b43974df4b516372cab20b2b2181c2a595e0d1722cbee4818f189db9daecd3f2b9c56fb668ea786367fda311c7)
(br 77
(br 155
(pk 7 21 0x7957d4cbbe72d6f656fb238b57f11af748560da1a97e4bdf637531fecf05919573b2d7a47b29c1b8bab78c1aab9d058568754472cdce229777b5da6218ddb8763cd197687119b97907ff1ce36167fb39e7b4176a9c641d4b239e37f9badcb5be2ae83119077fbbe9a86d763aef57cce3b05f3a3c6ec444b55d67a029b37d76bbecd338e85476aa06db)
(br 180
(pk 7 31 0xc7165fcdca380ceb33c7eaa238d6c1d4556db47bfc2a373360ef947cb853f7c6e4e29471bb03a53f0aad37ea10d7b47d274a7e153f4eb28c6ebb0e4074d8d9448c4311f86f3c7b9e45b6d549785febb3d7a4b545372fa2ad47a9a2b)
(br 164
(pk 8 35 0xa5b5dc97f0aee955d0e234be21f7c5b6e22bac7fb3df6223f8aaf2cdce52d1c269b24be91dfeac218bc1852d6bfd1086f4729bb38340c763fba45622471d88ddaa2171f0cf67a50df172e0dd564beea280966e71d91ed467ff35d578f2ae5e9b748ece9a274e15951e2374836c8259e8351cdf07b96c4419cd47b3dc5ad45a85d5e0c432e8bb1e470b5af906e75b07df412ddf5972d88958abfb929d2c9de38a31fb6238b57b06239aebec92957c71d90e745bb6e9f5)
(pk 9 33 0xab9cb5712aebbe1cbffec7e296888ffb818a61e51e15ba6c070eb8fb3aca7b99d6b353dc038e4fbaaa2b283c6e36153edfc4a2d68b9f376c532b1be1d15fbfa95722b25536dfe757839d1b5cf712a96d3866e74dbcbb4538f23e34076b886bcab9e2fe2ad2c9443b3a34523cce977a8d77ad5c0759e2b3ff91b0ba8a4abb55dd2d3bd47d25cece8349a97b3d123c8c10745e3595df01dd2b2d78fdb7a0eabfe5aeb2b34068f0d4d88add68f2ab2f0ecf71a8aadb46ef85ed16ae8f7ab36c965be5ec2588de836d5f61bfeee72ebac6e238e0371cb2c7eae2f150ec8c5f352ccbad5da7f7fbd4b5456e8e04d4319bd4794c36f56da8bfc47bc1af7018a73f47b47c9a17caba1ceb69d698fce0dbcf29b277daec13569750e237da2aec7b56c95d3ea0f5365a875d71b35ebe3def08df62a701b067279d0cfb2d5b88d374477a1d539ffcefda8b))))
(br 92
(pk 0 0 0x0)
(br 70
(br 155
(pk 7 23 0x367d7f406ef88cb31db9cce5a9b59f706c59e437a706c1be7778371e5991ef622e47a3c7cce5ab212ce70ddd8562a1ac6c8e6e796274ed967a3c5d6b158922b21ad1191f69cecdad678580df623472dc867f150afc62ddb5e778e8e78f95d5)
(br 169
(pk 3 5 0x1be2d1dc297d6511)
(br 164
(pk 9 34 0xdd2eab90719d91277f76d2d2e7bd5d0159e17203dc854686fbfa481555dfc434933cf1575f8e23255d3c8aed4ed4b90527462dc5fe4b320ef10ad642a4a59a192ae923ad49e55f462344b1a359eef8d2492bb62d8ce0cd0de483a306a7a02470ae2d8a74b62ae2324fbadc83da831783457ee127f7199679257455c6e8ebe3a4560db282db9297f6235e4734f6bae0ada37f590aa7e4ad587f1a4a0d2b559ec6717cd52ed3b1c4674c72aeba491fc5855aeede707f5e41d3f37261fb4ef45f5f34e372b24bbefe96f6a72a5cb373bb48e3ab421a4b1c9b167e99c176eb20601c4d5a471d414b90672886cec70be9b74e0cc73b1fc0601d5c7fb70ed2b9c442c46e98f92ec192ab70aa6de4224b641972b1fe962dd6d7cd77722fe9f50acb536e960c46ed1d1da0a3f44709be9b24ad4ce22e57e258ce3711c7136f63871c0d93b4e2488fda5700e572d777ec8335a2b9a23ff48f733a5f1db85449ee91bc12dfca7b959319c92c1b9cb74d4ea89649956a5a5c2a4d372c190eca3faae1ca6a41aac75dac1889252f9fa4347c4fa423793b2d8f)
(pk 9 22 0x3dd6bc21bf068b344ba34d92e13595b9755608ea79b8236e552cb259f78f04b1268a6a258ff904f871c8234b29658f3dd8edf60da335aac838e5e9c2319acbe597a5ae269286c5c5133ac679fabb28c51d2c1679b292ed730482d73ee3950735d2e72a843d82ce35cfef51e41fa5349720f0ff4467f0b4e5a9ada8037a178e20e971df0af67bff47d5d8dcab9da3e084c0dd27be3892b29ff465a8e7f56a55f465ae9623fab5e14da88ceb651b8e5bb3163858551755965d71b4f3fa3a125becd3591c748cfee711ec99c47c783f8906be5d8eb17d23fbd24d7ba843ae9b52ef427f4fe9d1b10dd31ffb3cbf113d2b35830ecd974e1230a89b3a924b85a3b6dd2b3ea10caba39ffec23d088f2fb6c067b9d5b98b069b4d5c27ad196acabcb555a9644129db513f1d6513f4eb2163fc14fdaedb2f2b))))
(br 170
(pk 6 19 0x1c949257cb5ca88b24d1c4ad5aa853b34393adddbe4be8dce59ef08edf4ea66a042f6f8910d27099104e79b2772151ec9528c79fc81bb)
(br 192
(pk 8 29 0x8e343638668f9fd5f09c7b39f064a88eb6e7beee5ba0e33f78d1188aa2d18e73b6e5bb388a62bc198ea546379e6bf796f2ff90ab6c821b0b745c8aefd73eece530e94e3f639314c269eafb6d8e5f9a218980dcffe12a8ac1b344dee836414fee3f3f4613f7297ae14ed75e7b5ca1b9fc92fcae68c350f63cf10c4db90e97ff88eb836de987b04bcce5b8d63860edc4f4d675c9070d9a9b3556acdb2231189ffcaa8bc69ff562f8f966e76ba5cabb506ce9eea6db1208af7dd6a9755fa96e7ba182cf6397c9ef2e698be0d0317e9cf3a366935e720da99b1f3344c2f1cc182ecff8f7b3ea10d7b4eafbfc4c9ab5417395c833c4f23625a935ff1d1205e9d147)
(pk 9 26 0x2ae13e8d44f134d74f3ee7caf55526c988644431303099184f34d1ffb6c9fc789fe998e54ecd0b2f1e74edd2f86899374d551eff5eca3e1f879e3c51424bc47429de477dc86cd5ee3f04d6fefea2fb76228ce7429dae4ae982e8a3e13f52f0ee8c43bb5534e3dfedc8f31fa6d9a67d398e24e9f386e44e0bd4168a41a2e70f3da747c7b56c74f23f13fd7395b969d4576d1ad41dd6efea5c1e4f3dc723669c165e8a3d677fa0bd588f76686ff15bb4663de35f4c89ae4fd0cc47b7b9fc1756b55566bb4751f12df60c8216b527b1c3619b4e335e83b8f73f2beb7d1bbc19c7e138896ef7d336ffcdb12338a9c0cb560d9a22d3e739def761b9cd5b8cd7b3f2f01bbd1f88b4612257fc1eedf4d766691c242de4353fd45a32a7167adcfef155c7b7cd3f8ccd64e7f6dd36f255a392d9b68679bb01848955baf0b287939fcdf2a72ac3dabcd2adbf45de0a9dfc86cdd1caf65))))))))
(br 98
(br 217
(br 95
(pk 8 28 0x6bbd7787a8603115dd5091596f25fe198f469a3ef168aeefa1ec79b8d3ad6f23f6719cde445bf6c506bbf5ceb1f6f608efaf5f7542a3ff07b67f96b6d8a95dd376bc1bbd14f9a3b18d362b31439308a1622e0d9a3b1370a0bd4d037d69b8adf6ba8557ba5259248344ce7eb140048389e98436fbddda21b78545efe034967ba49facd5162866fb4b8c1a3d6ebd35a63b13470562422375e68fbc2a2d1994cbb729d6cd1d898d8e6467af2ccd6162b310d8ec8effc7)
(br 104
(pk 7 21 0x25ce3b438dd767aa23d1eb7dded77e24907d0e2b0d888e936d90c5e3128057a3aec58c4bc6c45a59c39704eb981db0e1b14f1ed3fd3a8883265941f35b5c369a5b9d0562fbce1a98565e4414365158b11097ab45ba66988aac8e6216152fc7)
(br 77
(pk 8 29 0x2b3bdae67537f55b68cc40d165a632514e88361377f60d2d1ed501c8fef5b989d641b6c86ff4386d348fe9887779d66b0da53f84bb48fd53a1d17d1267b50e8efdaaadce4aff1b7d9d659fde16bb1f624dc16e6049d01c2ceb5df6aca3bd6913fd9f86478a8efa2e1bfdae651badd56b2a885711092ddfec64d7bc7f9e8b73604d7d33bcc61d682f151f0a94529aece253a31d521af003ad50e2e3f4d46520d65669f6c69770cdf4d6431da3e1547bb4758ad347034f4e9798889ac8e3bc7)
(br 50
(pk 8 28 0x4f01c9bd1359d1f5aa1d8e155d978737a35feef0db9c62162474b2d511dde0a71b131f82786551ac6b536b98c4d4f47b97ab50dbfd0e15c7ba62b0689a3ce89a62a3de0b470ebfcc492e75122be789efb33b5d9a7f9df0c1d92b8de1a3c48ce33b9fdf1c2b2e38634924a7a24b16391d4487a30864b93fbeb28f9fde4700c5f0c4cf44515a998da118daebcefa2e39db94e39e9ad386aa8f3ac2afb02bd9ebc8687339e94da625a228a52621b18ceed51439ad063e33e3912ecd78fbbc8e69a3f7aa603bfa87113199ceb0cd6a1b0923d10573aff2ad449226ff7cf2ac8e3aef82096255a2f8e053275662824ac77ae77f8b0c69241e8c167ead0071e1201ff9eeb5b633a194588b746e185af0bfbe94f4335)
(pk 8 33 0x3bc6c9e533d3fd7a1dda822f4ac75120dcc3301cf46fbf8f427be091acd6bb1505ce15768987f4f78c25fe13ca70dd8c6341dfec4589b2e2d22311b47ca6c7189457a508b9c6227860b2cf113faeddf42acd2511c5b4ebc825efeb4eb526b1d76ba907d77386c43c5cb373a9647516280c6316b56b90d9a971d8912f89e1c7e47e26a3fad98c1faa2fa27b101b344c94e87b9131c7e12e77f8548fd28ddc3670996e987a4abc44832cc8675a1cd6ed13296d7163d677f47b045b7613621075e2d69a6a39065c5b54a2763d8f88e5bce35d7aedcf6a1b90ddaaa167a4720efe88b5d2e247b8e1b3b30d47e975511e1d59543d1bbdd790ddab51f73b1c2a4a67d1db91ffb)))))
(br 189
(pk 9 32 0x6b89318ac1e52d35d9ea0a3ec7257393c473d5d866ff413addeb518dfff69b04bfe5cb2a48627f385f5e93358ac582488358e824777b117adcf47b20ceb5a934a68fb1c9504c5ce4f8f17e68244fb426ef0583cbec9e9fe2413ce77bad9c5f1e509665360f4c16334fc1b2e6218dba3d8c8a0bfb12e69d66b116d8037a4deb931eb382ffc1e3d520d6ba3eec263606a3d1c482fbc115e03250aeef01d5b7bb5dda7f4139c7e88836eddc8386c9a5f4b33ac8ec577a3ee1ac866ab15b1ca4ffa30e198b4e8b85f7fa3b4da37da7a7efead50e9a8ca1b35947bd64473d4311078166a718625a11ea994819965d18868a59fb0b6b027a5a3865ff35ca5d62b10f654f35da333abbe8cf2fa03a7efb514d564f54b7fb1d74c8f6bf79ee45796e8764e7a8f6853f7d94ac96622329ad4426ed68e1285a7592c883165950dd99cd7a6a268274fd965145ba310c8bd1ee8f7a82c1c7c360d630bd0cac83ce157f817f6256a0cabc44249e820f25f6735d1f7627c30cef50e5e22bb31b352d5)
(br 203
(br 115
(pk 8 26 0x3d11ef6da1ca42556bc2ba8857ae52ffa4f059669a52ea833bb384bd4c5d0b10f271036ef4199ed9ad18ff44e55593c2f8fe245273419676cde75af116b05da94b3597644122b9f280eab0b0cc8a4f290454afe188baf1798f7a8ad49a4f29ff059662fabd30ffb70ac7b568603478dea4072af02bcab4d517689a5da64f6ba389511ede52315ddb9da8a5fc30acbe6c7fd314931669e5b689d)
(pk 9 28 0x1eec1c102fdc756e0baa35e8cfc3238edb6036f4b370c690caae1d92f3c663de339d2ab59dfb60d47123b4680cdf0c63715042f824763c939a0df5eb5c746b026b43b864711c7049f71a6fad3398ac44ba29d9a945e035a934a675966ab0794b4c8e4f1d5547d8e4a49ff62adc3a94649cdc38f6041eef1ebbc0c765576e6893fe3d76b116ec0bb63e241afe76eda1c67b247d4870ce9d635de45114135a1c92731d94e3876ec8e17ce14c8241b73192fa98ac36c727e748bee33ed82e40765e91d6a8770c9800cea51a1ded24ac9a6c620b18b2097b10eb58bf061d2f7f069db6cd345c2cc50be3b4f0eb380eb52d5f28f76d64f19120b186687262f0bff23d1f88b06630cdfe1e4d0fcbd496492730ae758e94dd82c49a6823b0ede83c9e8b6bb291783e13bb483ab659b1444f40cc67f0b08eb9fe263e5b8c6347b629fad74bb4c8aed2489a7e8e47894990707ceb7f8dd1149793cfe473b449ac765bd15941066c6148d8f9832f43e39650ccfa3))
(br 196
(pk 9 25 0xd66b4c718f0a9fc40ed8b7249dff19c5f39ce2a633e38b7676398bb5a6db2494c0c7b764703e4c2cbc6b88f93975f603b4c59a7fe3a56d7b6c92e3c3ae21dbb3854cff8fd10e2aa8f24acbceadb344cbf86708b70b2f551adf14e0f9c476fb28aac7fb852359a1570b1d44bcfe43338ef46389c4eb4eef0f3c0fc077b98ab6fb4fd1f9df57867a14f0eca07d7883e992bf0841d7b7d68408b639790770dce0b5a5be0c538b6571dcd85d2394aedfe9b2577a3e3b4492aad1a7e4556df7d20e97b6cc78631b743a3ebb3d70b4c62cec5256385b56674fda6fb1ec356e435db2718d9e2c470b6f8064aeb454e3edc48fe4f1e2d6f86af3e882c102a116b58a1382eabefdc4301b6d1e70d6d6c06d18fe91487abda6b58e4a67d1b787a867f8b2990711ef71c36ef31cbfecfbf73eeec27c373b468702c94347b6cfd6690721faeae1af0b5a24a3e8d9)
(pk 9 30 0x1c319dae0f6daef271dbdc97121aea95843130e1e8af277f83d29ce2c121615d6c33295958cad93155ebe51e80644a4251f5a8eceb7f80f4452d9f4c671ed19b386531da56161b12b4e1a387f92b7c4ae266f0e5dae37d833894da1c9ce1cbe6995b7707ce92e39b5c759d9ad18930e0f2385bfc778e2ab8634c6db4db34565a19bfc2236ef8f4584689ac74248ebc7a25a26333cf0912d9eff0cc2c8e3bd20cc2b1074ae21d6db621d5af2b7545f42c6d680cb3e3c127610c3e527f6d9fabb699be47823062d1e6f8d23c4307d7579e3b7b84e5f5a73f4578a1ea193035532b61befe34bac52cb1edb1da542d4363209786f48920301f1caa1606bc32cc35bb9072544cc5766347b1ce7fe60d8f9b648f556b8b7da9659a5cc444c62d5359668edb64a558f2ab39faf456b516e991fff2aa19a7319fa4314ffcbc4824b4a47fb2737db46c535bb54406cd31b4d2e8f4723d54e85ab31152c2c1f115d60f04fd9b6ce41c5bae435d9af54d701d4b20e535933889d67f87a5e3c7103e7549ce5efb1995b07eac536510cb3fe5a165605ad15bb4d64347aad2e8fc31ce7a3476470bc76f)))))
(br 77
(br 196
(br 164
(pk 7 20 0x3f9491ca2d740b6c5a43b52933a049406976dd5894cf1e3b11ffc40accd1c3834a25a814bd2c431668151256d88c769b7fa7e74abadd2e59bb4ffa25a6bf92b74b1eb396e76573fc77ec0ffa9ae160b2a75ba960b29c43ff2df464a56e3e5bf923f1e6bfa8435e67fb6f81b5764e0f77cb376a1c75830375e883746ff3fd5716f5e9)
(br 157
(pk 7 19 0x78f8756b544682c663b669ad5f797f841ade74790d8ef511544e197a973bd58e437488cf4e9463e592d669ca9a80e8f88ab747fdc068f56eae5155f463a5aca58d7d26e446bc163907d56ff768b4e8b4359af7a21df5fb)
(pk 9 22 0x154e6c08ba3557e72f6d96eb4ff0f99c1e9fb1f9ca64516d6d572f6d88eea4a38917dcbab85575ba7cf65b9fdc2db3390d57b42df74aecd37cd6d7078fadb33bfd3601eeaab522901b9d3f31129fe1eef2962c786b060d5e5a7f4dd13ec76b711b06ed7955dea9b7243652ff55e93dcb27615bfbabb847d77d3e35de0d80edb55c6e15cba6b673dd9aad9ec6717c5dd1875667bf691f6badddf60d0111579cdde230ba20b521d68d1eab511fd57360b1a450dfd538d5f3348bee22a6d4241c45ab8779c37c6fdad12bc8680ee91d8abc9d14435e47fdc161e55ebb4647ad1ae94f3645ea6d191fe71d366ae6bb13b4583cb46e59bebf677d2be6efca55dd4b323d65f7019e7469a82e3e37d8964c18b6707a9013b9fcd90663aab2847d0b338d34654e3b2d2569cd1f4f0d57a165526e41f553ad7aae1b116ac555ff6972cd8e0f3efbc76e71b6b5ee07d8b4ead9cd55f899cef0c7aab84a3919ad6f495cfa3d8f69d356b914797ab7d185f70eaa8a1c0d9d659fb95472e95d4759864fe9cfed77f89515b675ce7d9ae556b7aff3edd6b570d0edb3bbb)))
(br 115
(pk 7 26 0x21ce506af0797554e6398e22c0dda68f0601e6806abfe70c482baca875a83c248ed3f2b297ca416c575155dfe870dad406b288a7c7b552e0f7784989fe8e0d9baf825e4c79c120e5d3d75e0b9f77c457d94aadadda098706da85ef688f21cafcd1ca875982dd60f14b5eb547148d9650959eab2394dda2b07f0dfc57d5b5fb60d8f)
(pk 9 32 0x347afa6fb5e971edc1d9a8fbddead6ae55d27638faef88b86ef35cd71624d7523421c5ef7df5da3159be85c94bbcabfab1d4442fb351e83178d9ac2ceb8bf1c834bad4d734fec58550e3180ec4f247573fb34b3c16bc49ae131e8e2381af5c31f4c59a13ae31ef2cb7d0be59d1a3c360635f46c770dee16ef733d7b5ce2388ebc8382fbc5fa72dc5705acc731c8a7158342c247b5317e0c16330335f9a9b0d9ad1fa26718cef2380c30f865e4fc588c494527164499dcc47ab1c367758d1b384e99f616b30d7f6522b0ae7591eeffc7bb84567dfa82ca622ab9acce7376d58340d6569deb8625cd3862a4bb9df6ed0b6b90ca42b5310eeec9763687058781635f68cf56ddebc622b2cbd38776edd199a1a5e0f60ddeb3cc51ef5e91497b19c377918fbbbff3fc465d768693f562cf9b3de35b8062316558a829d9f4b669ccc60338b061b7490c37bc4d5)))
(br 157
(pk 7 24 0x3dcb5d99785ad52cb37974879eb59f01ce197b1d1f69d050707c70c582cb57fd8b63cfb0dffbf75aa97258bc7aaf118b9f87096bca78ac5a7eb55941627da7d74d327cb976a590707d6a9f8ade565a70e5906af63157b25980e9b5953531318f6ed43b593f5b854fe232fd18e515a7e734f97bedda6b5974a6a57d3fe59a8f31a3f4431af47d1ee911855e4236b2189)
(br 155
(pk 6 23 0x595ace672b46975a90d36e1bec9b3dab5adb11855d28f82d67b86ef175790c68f2d7549728fb86e168d5f317490cc6efc1835c331b6d6a5fe31ac4f5a36552d8f)
(pk 9 34 0xb0bd34d55f79590d8dccfb4e6b279c3fb5a70e08065b44a2c6cd20c79f755b6bcb32a9176944e555d8327d68b75c1b2225b2f516f0eec20d7a89acb347c45b61b41319580d5aa5af47d05e4070ab34d61b557688f465da7dd2ab946a2a5b85aec1b466315b121daef186cd6fb39a3ea28f256698c56821bce28e9aab394498bd071c41e1968790eaaf57d9ad6505c30bea594b6caa4c4662671dcc7954f6f22f7dad0b51ef1570ff651f24efbd71a6b0d957ef2af9a0306c8b6c8fb1806a431aec782d079c5f3eed17b996e3ff93efbd9c82a29e05a969a41c654d4329e45c145da1158e6d615cfc73c50d80eef90c4f20fbb3947bc836417d6483da7e80dd2c9da719357263c8b35c0317bfd91aed2927fa834626383a302da77d93d5747af0b92e8d62bbb4ed1a3e9170e689350aeb2fb55d664ff79657084e5d2dd78baabd9d705b98bf34a2730b36ba7b7df959a4cfb2f68dde974793c6c437a9cd9a26e74bbc86cad68346b4a826fb0613895ccf733db9f892faa572dd3ab4e0b5e6fa0b17dd2496161a26e976aec45c6859668221dda505f6bb20694a6bcf3895ea7321becf62fd18aeabd)))))))))
(br 178
(br 102
(br 135
(pk 8 27 0x2fc0676ffe0b6c5798ec73419fc68be0835e8b21237c8a3249664f35b2cfe941a7f76accd9fe4a9f2ccd60f0dbbc46db76ac8ed9a8f117db786bdbbfcfebc94c8f436621482a426ff799295b1910b0629d71b5c9e672962addde9f823fbd1866c1fa62f35c7f1a2324bbc8e1989bd293184a28fe256ac539bbca5044c7361ad8fe8e0d6f1afec612a7307fe234d9df37db96ec609dbab65b9fe7c469b2107f26f20a6becd56ef2969c353414f6e9b1bffcc396064bfdbcc4b3ad3dcc7e4f798a73f59623816c48bd8edcb77f1fc9827c84e7c469b24d9e1799ffda6525bd59fc4ce6829b35990b7617abf2dc48bd8cf11956c423d7f04f932fec21418be0851d3ed309559bdde733594bcec8b1cc148f1f)
(br 120
(pk 7 23 0x72b237cddad31bdcc45b52dd7efb76b18f4ec1b8320e35bd59ad059a676e83431bf69b1d6ae7fe7f99374152449523114d65e8f63e35996045ec605bf06d5bfd6a1e77ee6c0bc9e3ed77ab695c79b3bbd2b8ef06d72dcc81e927952cd47d8a797bbb54416314d524e58f3abb063b55b2c6495ba6b4133925fcb79b)
(br 105
(pk 9 33 0x5ec4fe0f23948c6e60cf28d332983c8969aaca8b66718c632e35db769ca6fb3ac1516c4a7ffdaeab3f8b4d8316f30bcaca234dbb51f4f9fc5b5c8e83374eb66a3ef29f479fca6ef8883c073982d9e6ee38ec56c5acf2fa5307a1df6231120ddf7931ae30e499bbea0933e988e29ff4f19dea31a3daefb4fb35e44d9179758eb2a7c45df2983dda87596ec102a0a48ed5584c12276e162e9cebe1bc3ce64807fc95cdcc1f258957652acca13672bebcaf8509c795f9b7deeac80e224f43d51bc5597ad77416a88d653e5d2af1d3603815888a0b582c8235906bf558b34d7b25557fb4ed3b279e412ba4f4fb758eefc791e4f4db4d3eef8518a388c12e630b39ae5ea4cb26791c6efbb55e43e98bbed655e98894dba7d64167dcb3b1c49c281ba7b4c446531b71c8b731aacb59f52613cb749c8a24fea4c8e77e0acb929b3d4157a3d9a123b7f0ba8fc7a4bd)
(pk 9 34 0xa29c7b158141aa2ea6af57f80e424f6b91fcb3f86d3e4730afd7bbcce736b91d96bf7db15da9b57c539fa3d5ae5ede76a4e2fab3b7c9a7b2becf35f166b2a91873f56332e3e9f0077db10abbe50b83a7e470da3e9f3fa1c14eced66aae7f08cec3d1eff123d0ff5b57d3eb6a3e5f48335b35eaff5b9cc8a246f6347ee9ea77f9492fed5b618aae9f0db73fafc464705262f6f416274cbabecabeba6aef31b2dbac5c7291e51e5f5369aadd1c8a2ade63448ed9a824d3f5b6f535ea89888bdfa8140b3533b5efcde9f8372cfe091b32c14d6fb77843e68215555e7d8d6677dafc92aa0fa6c17bd34aa1edb3c89a8f1e77936223cf8628ef5527abbc441ef2d747898724d414f94a99288f8e4121c141e53c7d306e316faaf191d5614cbdbc62fe9f091ab7410c93f8ec8463a695fb7054fbc866ab135bf1e3ed9c1e873f95757248482e680b097f17a9bec6b345305aab724a3f5c62e6552b6349833aaf1a7e8bc4aabd4c52673cb12cdb6ded9))))
(br 94
(br 165
(br 139
(pk 8 22 0x192e322165aea728bac3c32ad34df5eca605dd20f92728bdb924ddefa7ec52752dc9cf91bf5615a99754538644332e3cdd67cb75d5c343e5916cbabbe034fa72944e5c32dc570186617d965dc65e6c933748abc11d743bc829255b76c7c55c7d3e6b33ac91f8cf2dc99c3e4dd2b3084292a42112916d652f984808d2d768cb7fb9ef04b396b7384b7cb37929c46f97c206ddc2ce564df75385857b19192f74cf4b8dedfab3b5e7524b2c7b5914e6f93aa3e47fcce299937ec25388f63737db9d4061bc27e8c95b9ef6d5d44abc45c5197c2c522a4b4fd345e4919bcd398f)
(pk 9 28 0x33868fa3b239ba9f0a2382a7b1497a21223af3776c37f66970a7f21ab46709ad731663c9755f8623439dfe4f3728ab29d489233386e60d670d6bf5ce10519398d6b4984c30b385238153c7d11d25c2c52f296b9cf1db60723ebabdd3eb284d2b7403f0cdb5a0d5d549cbe31b6244e75cbd44a4ac5345966755c8ff29723bbc0a35bc4c9fd9586387766655899112ff0c45bbf65b5ba2623e613230beac676b4d11ffb82933c0fead572799e7cddc5fc2a212f0b74a76291c353f25f4e4d4e46b79a66234fb6c4d1f12a73e3179ef571becb2d8a26dd02a722734466136e9597547e1397c8fdb65f5ea778c43f2a72915b2da753450953924884fe273573146ed751b22f69caee516109a3d4c61512722f93530ed89cab6baac906b72eee1b6f2ce1bca8aca4f1184ff29c92a6a272c2adb6d6ebc8f92bc9d8bdbc99eafba1199823cc046442ef8cee64044a92140a075b87ddd76a3e030c8912fe4a6ab5a33816c9cdaf8e1092984075728a0a3f3853c310a1c15da55e3e1ad4f923f44a302e39e77413d4a5d6991fe099c464ba3))
(br 156
(pk 8 29 0xa645252799d65cb4f92447562deac8a6497fdcbab6c9866f316ff86e348fb25535c489958aa64b40e6dcb8db137e551b9112e244db7de5f93c9219bbd577f95f26b28f79a384548fe2b1bfcc4425ee95dde0dcade6332e53a30c8e7bb04191beee2d1c4483deeb52f23aae308dc8e5f56de2ad84e2f949f82ff1bd4b6c4c8fdd4e389feb6bc7bbd7c37b2225d63e3dca7f32aaca7e267bee8c9ae6e52db412b0dc5646229e7ae79d9133933e1ba384d3c32db232ff1cd391fc44bb6dc52bac333b927896b240b46f74dfb)
(br 161
(pk 8 31 0x47ad6b3080c25e754abff5edf67f16eb8c91e143b6deade5df359f4f3f716ed8664a02bec7d47dad241f6a9943212ce050cd5bec98a68f9da24ac31d568e084eae1f5c24906f60e99bdc99cfcd7bd9af04564aab84a721574603b77f55b3953f053e53fb6df626f7bf064374515ca30545c948bb6c2ba48927bbfa91391509ca5ab8b6bdcd6b724a5f3127cea2d2b12415648de3932c228da4a386655c9f49ef2a8d6b437fe3dd6faed1b42f25f55f3fa3ddeef94b6c25572487251866ff67096aab6ab9a3ff01b6cd1b3bdc8ee6bc410f739392d6584edc0fc0f634fb4f0e3bc77ee6705c7)
(pk 8 33 0x2cd5d6d6588d1ff65aff4b9f6c6ed130071840ebdc219bfefd8d04b347b6d57137df788e23af1b1a31ad6b77118dd8c15da269e319588e8a3b16879e41e922697d1bd531d9cc7e71fe4aba91f46ad984d6e7284392cce767158dcc7fb5b5569fa7c161cd1912dcc9058e3e9cdda7eb7715b156e372d43a72066fb2d78ce6ab01bcd7e6317c7c4c569747a21c2bc6bca7ed725df7ee8f00fb6118f8bc280f1be717a29e6a97b7fadadb4b915e557bc51cf891b6bc466f06dba7c15def232a601cb7a2fb798acd6efbb4144cceaa9f1b94c1e8fa9))))
(br 86
(br 222
(br 161
(br 140
(pk 8 24 0x5262aab6af27d5b770943ad18574315a3bf5797b9ac5b5f1ad289454121b3585763b92b527a1ffc5d38f98598722ddf30b024183e872eb92152579bd5ee2d12fe7f8cb5a87738f3fcc7ab47866f71979855ce8e2def16bb6ae02bb5b42628fd8a358574f7a44b4f8aa9eb28b2bd5b584397f91d577b00135d6bcd6a318770bf28b2b5a2e59aacf3d77f91d6aa33d43e1b05e393)
(br 155
(pk 7 20 0xaf855eef27f0f79bd4b7dc322de6157f9bb8d88ff921f2af9ce25839b07d38c6151945c353c7e8ec4ff3df9261278c854feab3dfd61c06ffd6c79fed60b4c4c2e6ffcb6280cce7f7a9719979bcaac2abc166b85ad47bd21c2a0b2d3febb4cceed4f8ccd88f57)
(pk 9 29 0x4f479be2d76b4603ab7faf6e11b9ae7d13dca5d2f1bd5504be9bec570c6b9c6ad5567bbcbaada71bbe06afbc8b798b51f5739d2805af55d6bccba1547a0d5bf979adf951f946e7ab78d5f20c7d70ce65d797a8ed05dad1aa99319ae7ab7ddf4beb55ede6e11b86d259fd57262f1379aae1c86d3527b4d048f0e14997fb38d71d93ead5773e3afc5c6e730fde63eb5dbba0a3949460f0d9bbcd450d57abc850d5a1eae55cbfffe48ceaaba51460f94d3547e523b26306b57e477f21d25a0b9252efbf3c1e6416194e65183d3577ce253143556af099fd2fa8fc397fad2a9d960ee4a1da38b63beaaff55cbd6d38d5b92ce07dceab1ec40cdae9e8fd0e6b07227d5a2e0f079ed67a9fb4599afbeb0dae43c7eb4f70b55dccabb95e6d18a3620e7f2b9cf2abc109eb4b2433629280cc5e716dc904d6c786b26ce01b9d571da3c9b5a2f6d678bb369ca14f8f6376852f93ea6b69eac46bfc4c541190f66f8cc593050eee4cba7101f682661e5bcc136b79b9cc465285a2ff3ea8f777df9ef2cb33ad57a9fce2172c18cbcdce27b5c65df23f6b5ae4a923f554d906b3cfe14e5f7d718fa87395e5574792bd5e66728d7bd)))
(br 165
(pk 9 27 0x26794e0aee9fee4cf7af907c8ff1f01b1c79832e63860e41e1b0c065b5b073c306613c7241e126e1cf8c2d6418fcd755f50824d5958fc2974f551944049a5eda8fbd497e186fb845ac8ca038fae1b9cde8fcf83eac78a8b4fcc24f8e27f9f72684335202d6ef0b9595126031feae13fcd5105290535c755d551f799c67972837cce2ce0b194b92b92faecde4e19f69dae8fc9fd30424dc29f5303353394bea7da70313f578ef51bcc3e62b69fc307e0cc14e70a9b4e2dde3b638a744f1cfbcd3da669faa72412d2993912e9e8c61193f858dc331f659ea9ca7c9703125e1ee4e4d6fe9e2722723602328335920f067258df5b4d60f29f8de6516f17aa89bcce26fb5d574107ac99eac212db572e4f9be4e63f069e5e6bc4624973c7eef539c4b4bd964a12c241d38f0b5ad388c8e0f6ba8a1c9b5e19bcc95e4b07601133bf1ca12fa25aa3705a6842618269d57d4f54e5884e4c20f467b06cb4d885a74fb46f354d67f118c85370ada2dae99eb28cf7909e2dadc3260ba2e705a5f2fa535582dfddf25d3d3e37f92c81cb0713f9d684e5addacb7970dc28f8fae49fcbad71911acfaa9)
(br 190
(pk 6 23 0x23da644b4f5aafd0e8b8dc253e1b134b8ffa6ddca373a3b465fa98a5a637328bd57c770c12d60f)
(br 169
(pk 8 31 0x2f637a839ad131e067a789b7733b1c1acb47bcc36c317b7ab61b2cc76260b0f55410aee76360ccb673873e52b288c5e9e65bfd1c31e5e3cd4a631c966ac19bca6f2e1aae8c32c471a6755c2aaa263b11a092acb101da326a8bfab19486c9e534fb869a68f4c35e59482f4e88bf1a2c8979934363db4c4ffc13bfa24db3a0a1d575503fc827d4b51e9f0e7a333e3831ff4d6f312bc13ce51526e47e31e493c6eb0de6ff410ae3187906ca56d2db068f3fd1c2d630e6efeec72f3ce88254cc7d3611785f1ef54f83e249539)
(pk 8 44 0x32d88c6f11ca8fc60d808657453e0e3c6cf46791e6e315f4b6a5b0abc9847b1231fbab67fadbea1d61b1237d096d7f288cde623c4a785a8b6a24f11bccfef2151edc1c3ed629988c51c4671084ada8ce50b5b49f352692bcbccc27fbf5ab5c32a2e1b6b88dc1d3527a9058397985727943f0ccc4b6b948d4e419853899b18c10b472b69424fe1af550634797d3f85536617912aa82f75ece0cdfe615a96949424d135f9c34f13e33dbbb42aa296b1d7ea4791cddae18d1cdf55d1f7a93cff1c84ae35f8d88f048fc243c0722464a579adee63416729a1c0e23cb87889297bb8682bf9f2cc789ef7e9f2527219bd51f2cd57193381e63125fa78a6a74d8e238bacfce21d013fa3e520dc7d335989e59c1e12aba3)))))
(br 198
(br 165
(br 124
(pk 6 20 0x133b21aede160de379aac94a692c616245c2f934466b133dd8484213717a2edf098c59daf8e4f97a5cc5a61477f1dbc8bbccde370526b9d2e27304425e136d17b941b1f)
(pk 9 30 0x4b448354063b27979040e122abbdc282ed55d2825ff9ce14ffe2051848a2e5e12536eccc97551bd939d542c64d697728c4619701d3eabb74766f8c84aa97cd89724c9799d943b1082bc672bcd54a6128f97934266e27991a698332388d884a7d651893d653f84ec747cbc2505ac13e0ccc6113b7747e5c5f49a9f2f47d54a6b206792090974769b092f5547ca70d7577688c956464938ed4554072f57c34249e9f3b9f1fb8cec76ee8c260df75ce03a5cb4e0f1f58ed65e0505b11c91c4f03590d1860b4d3efc4253905ad04f596abcc1e7f28dca77207f2446b25efc425c203bbd04b7d40b35ac9544bb41433339691d8b889a50a2e534b935d584cd68ae0e5e433798b684d65e8b616d822dc2712560d8ef579b463b20a396a780af3709c50e4756da3118aec3f09bd49bd516ce63e8664bba13ab14e2e7179b460a5e872ac3bdd6baa68504d0b5c7e19551a05735bd7742679d7d495012ea1c8085311d91d84c1af68cab1779b843519ee516aa8c91f9c171f13d04328bed1a3e1c91591392f1b82a3f45ca7449b37566a94c4825560713d71cb8b6faa5f586b53b42508ca6f987ed38c9eb1fa33d1fd3d7))
(pk 9 34 0x1a33719594135aa88c2ca6497fe7fa3b9cef0f1d92b18a6b301a257d102e89ef17b89dcb85ce97793fa8cd48e1b62233d83636856d7abffcc26a4bee431e11cc5ce1cb1b08b4c5421ee8e77e8d5b0be1525196327aca8f7694d342d129c88f45c8ebdce509e72e11c2b88d1faca1befbf05bf935ea4a8fb1c9ea2140d46aff1f51ec762374ba6de51f594a60a6f51221bda88f7faf9f23eac9b590d192fa5306e8c0fa2ab03e3dfe29a73a6309886c1e13ae779a74556320ce9e39176299939267b8715b56cd83eaa09fb8a399993d6d4394d7eeab6863f2ad865875b35cd69c8dfd1837ce55c102e98d6c625f32ca25c9347fe3b79cb5aeb69574a7f0a895c9f739cc96bea824d57194daeb6d58ff0a18ffc3dded7392e20020b19a080eb5625f33ccc626a85a6ee0aa333bbd54a6c2d091accdea125b7ce6c5f8791ff7b775b43ec49e1e3475a0fbd4e25357de40cdfcdce6126755c4715251fdac32c623b46b55c615c9eb29adc92e92ff957cd78b50ad720ccee49c42a4777ae3797f9ac9ef52f28dcef331b463bc7dd))
(br 214
(br 161
(br 156
(pk 7 24 0xd70986ec7d4ca121b35b0356e138917079f40ff68545d4a558f49a3e73725de47162d1c8e535eadc251bfab0d6a129e6b93dfc13ab57de47b60cfe1cb842a0fc785a2bbfa6755abb4242a4a71f18394bbd5615861b2cd2bbfa0f9c4c42a3311c4c71d73dab8c437ce2d522a8c85949fc955701bf2942c2fc4bae107c3967064499c4ffda3)
(pk 9 27 0x38b5d71aae8ff723fe7e17e20f9fd599dc9c26e47d867ba9b4229d941b82f0f661bff9ee96c3d7fb5f1bac355d6c537aaca24fe9f4c626a521241ff80cceabb5c5a333f898e1fed595671f717778c833faae4abf1d899c2336f9cf1e7fd532caf99628ecfe0cd5262eeb557166e617712aba38134e41d46613d71be263917b9cb3dccaaef9e4a557f9544afc3955c54f7f2c20a407ea637ffb5637dfd1c87d0f11fcb0a67361c4491d7e4b6abb5c13964a32adb18ff0a8929aa94afcaaced70f9aeaa43893925aa32c1d562dfeaffd589c27bb131e8cecc476baacfe0f1941f4cda16255d94630ed1bf170db44d53e99aca8b85067c2056b628dc7d2aeab4f1ad9c7635895b4b2917b6a6630c1e6f989173ebcb46d08d7f89c45399d6a8f355c247e1ca9eb8c4b6ebbb4bbabe7f2947e8770b93ea791a7d76100fead4c1e3b1f4d76b36496db0d1a942d09c5a333a8aef43d77fb8cb9cab9cfaeb533a3df957185239ac9e27ffb463bc7))
(pk 9 25 0x70c4a68f06556f1370713d497e6f27e584d9c1bf0afa0e54c35cd43d47bc6b3270d42358558670ca67cef4e50e292784f19a7d39139b69c28e0be1807ef1109072b451f1eb8e5ada5d6189e52b6ccce1d18336229a5c395c326a29e7143a3c53ab974b424e1a8c5b498c93f1c4f28cce1470e3f47cf95714ad70c979c9f39d8f7b58a604d878659f5b3deda69d8a66d194b58a7032c3c37e2b6b4603298cf389bf5452708d38fb6d615955f46a5dcd76fa1c9ab6e4a3f2da2453c328cc4469ff57a70c7eac3125a16266f62633393d0e1b292986fc370705747de0c44f78538664529ca7d57fc1945c03f4f01df954c0d61529989ee1a2e9992f089fea3dd4e3b4600f6d6f8896570cf86f2ef452a114c396bbb307942290a039286d8852a69f7fa3d6ac086cdf47dc5fd272bfab))
(br 190
(br 164
(pk 7 20 0x3d411eb5e094c4c17d48ca7299ecaf35f84db460fe68f26a570a5eb09051cbf1c80fe2e3d6fad5f953e8fd111e396c92094ce55a9eaf51e7d1baf460eecca17e53951e974f92bd453c78d40044d8fcc72904b14e8a2e9f038a7a3)
(br 161
(pk 9 30 0x65a6dcec50cb8ad278bd1c8f127316d5c76675fa0898718f9c68b6137f7b4827129bfa269d45dc8028f68cd928d56b7c673d70cbd7eab84b9c772b96529ff3fb2f9c3b514b11771b98a6a31e718b5d466589c78262eb505b3ada738cc132c4efc2ccc8ed7e67417cf13eae1355d28033ee49eb5785784bf13f319627651d825a357f414bd3616d1848c85dd1eadbb6ca38f0ca68b91e27ae56a5f09f993ffe2858ad6a8f4b476e12aa960dfe2730451b15f849065f5afa887130f70cc426c73ddeb064739d5c1db160dbe4cd390dfcb122afee2a2d0aebce243979cc0f261723e91c06126264b54db3957e489b5bce55e092bfc47e098be0c273315751af726b533f283f1fffa2cc65f28d7fe8ae526ba786226e539f0c7cf31666470cdfe6fb066260c4df2db4279faeff7e555cfea95e1335d6bfed4e74df98b26c26e184cdcde13cb5a29e779bfc942f534e40f09eb990de2e28ca126a3e82bfdced78fc949cadad3b11680d3a82a7165a3c4d561)
(pk 9 41 0x393d8179800bf29cd35315947ed1b838571f57a8bbef547ad5570daa99ca35f9ac8fc4a66220491d7cfa1d8e090f2989a5c5e147f6397a2e8f35caaa72c52ce298a6a4c9040382f1d48ed1edf0b54e8c29cb97c0ab24d1aaa6d960f118cb78a63535f863854b89ae5243e583c7d46a4497246aa49f3e01d1e972a2714f978912e51fbb3586ab83c6180e6b4d460e3ef0d1f4ae8d53e6c90537e5c518715238890757ab1058532fb285f317191fd70529b28c1cd920f439be038fa5ea28d412c6b62da5b578c937c1ea403f0a8aae05a9c7398bd9d1f82d890177c34ceaa73e770ce19f9588928cc7291839b25549e13ec35956de1a672e13f3288fa5e6304e195499104e559984fa9c2039f25d54ce62944fd555c2f80c76a2339493d3e7a9d064ce297cc7998bd2c7b0bd0cf3e4789178d89ea113d34130e37f2ca6090ac707a66222697fe8476388db539)))
(br 156
(pk 7 20 0x1ce12d61f551a341b11dac928a468391983439f188120dba4c19bd32e3c2940fa9bbf89ae476ea3c0ff39dc9aea4f65f1db546f1a12557af51d89965b3e63118f3839dd253d0d01ac92db8852b435544c06f57e26423ff848725a33b5ada7580e97279fe453e530ca91897bd048a7ce32f5396d86f561)
(br 180
(pk 8 33 0xe6a2234daaef25ab2163fc485819bca64bde772c77aa0899fc9a11d34466176854d6373f95bb24a7e898ca8b18bdde9aa917a84129c86c03a8c5198536039dc86c2845043920d12f2a892384c8de8367301ca33bc28dc444d2e4d63a0aa94c79dea231c107c651e095e2226942837e1b29056714da8d6f5d7168b48f7247d290fbb5e42a6750dffaae4a26139b7a9ea099c152fd28996a2da3e4b017fcd1e7a136770fca61b92dde9b6b9c41faa68c765afe16ac673ff2556d96f29b03ea49b0345b3f957267a01a722f19a08bdd)
(pk 8 24 0xb2f541778998eaba72516734eb620aae330e4f7386dba8e5163552d1106829ad55bba3346536edf8a62455f766619f1d495413fd47e9b01c120f92b1e661393fbc5368e326ee8c8baaeb9a31980baea609ad89aacf8ffa7f0ab741be66b12c198496c1b5b2511e880eaa4d2fac631c13fab6a904dfaf147cd6537c97276f99ea066bb7d392da619655dc42273ae4d799d948ccdf9461ad4e1380ec19dcbd4e21610073bed509512dd73e95740407e3280e6bd77abf99d4aa6f84b2aaf025c7e0fb6d6ba6d64426f86acab0d19ef5521f4a48e59b4267504b2f6c920cb91f63b74ce5eaa526b1fd6977d19aee2adbd)))))))
(br 190
(br 54
(br 161
(pk 9 31 0x1687b2eaa8b7fbd4c82d6b5e7f854d49eaa82e7527fc0116ed8e76f55d563c7ca139be7f11d54ca486739aaef46498c2c1bfd3a8f538996d8651edb496aa7b0ca49ebda8020b39931163f56c7b0437c589b09ffa331f9cc18a8c233990b095f8ecb41ec4f1f893ce1329c266354ae51e3d2485b89557925b986609fd4ce4276ff749c1ea4aaeb527b5d7e1509738ed1e5f3e24ee24ea5a6f97ce1a7d7bfb39cdef71849f98c4aa1e164756cc297c337fa3f7d84e3b22bb460e1ec55a37ab1c4d3916b024f43855da3b77cd7aa168530354e60300c496bc369981518b4c343855bc47c51bf9c629270f6c5b1e67131271d057e92f2cb58b6cbc629d51aa6613a1dda3d9c39f83dad78c830cf0670d6ccac2dc19841e4e5334d0598a9817c399e25f267d09c11eb9db641855da138f69f852ae4f438dcbd1c2bbd8164bef1e5b0b92e71927513ad6c2760ce6edfe9eebd98bfa613b5fb460b314fdbe1efcc604f6c1985c476b2d5b4397b06f333b123848ecabcebf11fb14fdfd39939768f6e19a7b2ab613ad16bb55737c2a7333a575fbcd837168f1456dee2b08a8756396ce443ae0d33ccb6fb4671798f7759b)
(br 156
(pk 8 24 0x33d95b074befe83dc26eff5d48a821b12e8962f4517a6a9b4b915fd1162890ae59b6377588b81387770997b85e6feb028f4f0defc4bbd9f13d2eb2ab98bfd6abf0da7d1c5a38dd7ec5a6b8b35aae65ad4d61b29a0ccb7a27b12c1e124d588448e12633f79996eb13d7b6cac123f8c37998857133de6c074cf6db5c4f5eabbd27f1c4bbd73a383c5e4f4f9b0797135ab5c1e8a1322092f7581e361ee5e8967b8b1124b6c0699eabbd05890ab5ceb7fb3b096a599d6824711a5dbb9460f4fc446ee5)
(pk 8 32 0x18e0abd8612962e155248d66251a6af637a98be94d7b998a4b4e63b62b5e2e29673d4a7a68269d3c444670cf9968239e3cbb6c678f3b32af8ed38aceccdddf4be7bb0b152e19222324ac9c3964c4962cc3e603f1922914fab16da5d7b4fcdb46f46f9a7624fbd6382ef655f4663f09ae976586d5768ce52294a7bfa8e7082878e994da37f5c275c383cc6fcd613b4eb2c1a885492a5365379af6d193933b1cc5fd413956adb478c76b457fafc0b9b4f0daf27c9afefd8f565e6cb3105ec5650d15a5f521b2288ad4fd7b27d4c5ec5a5cc5547b83299358adb80227c5ff8ed1e31612720dc383df6e21f43fbd0f4c41ea68316316b16e0cf51b169ec7675bfc8e6bdfbcc325ba65e0dff414e57d8b76d3e974789)))
(br 62
(br 112
(pk 8 28 0x4fee9397d83c76a25e70c9389116d8bd489fdd079304fdc2f38cfa8aeab6a96bb6de60b7ca62f44fb7d7b8ec270a93aa6a17d1c23815efb939c73cd2812a6520a5edd2385f6f1c7fcdd181f53d74ede302625fa99c0c1a838a272f958e29226e936da3c12161baf47b9c7615248459d044c9e3ddbc6e4f2499d2e51e82263b6dbd38f0c3d229453258e1b7a3e581287275f51ea980ed3a0927272273453fa624bad85425b6b6988c91f3d697a9bcea2252f516c5cdd0a2b01864e5864f6620d1d5b2d739f73d65718a7206fabdc4e0ab2c5c9efe66f9c405f6597a2e8099203f73894dc937cdf52b9390b4660337d2b84bf8a7e6193d9ab62c2df51dac30a8689ab695c8a3253fa61daaa8a59b)
(pk 9 36 0xdc593dc347d8e8e12db479281601ad37db687cb1be8ad3a0b1d1727924c70a9f2538bd1c447e5a728770cdb6f139ed4133aae8fb1c5d16708581d49d41505fc5a9387b4abf0aee996240769d3345de83c36dd3ad6a874155279ba9c828354afd57248f67c2a4adbf5114f7dd5faae4e42adb3b38554c57e6776b1c2cbd44953e47ff1757a27d177a4a8f6585417749865f0d44bc6f6b550fa9e659b942bddd4cb1bfb93e4ca51e999c30d6402ed5f9285492ff13b692705fb0f4f6ff47a6781faf6c729bb347fa63d38bfc9caea462204d54fabd4f9c6eafe9bee7090ab1499fa63d869fdbf2b695c31d9e31152594da6aa50a7dc3f7251ed3370fda709cdf56f740779775f184ead86b4cdf1ed39059b1ce9b37dd4348f857da8ab62f4e44e48c47cc3727ea5f61b70b86b53877e0f5ec8e5ea23d622f18cd8f68faa88891acfe132d73cdaff7447dbbee6e9379d47b49c29f0d36c7513751c24f4a67cfb3dc6f988c6fff3cd96e2090ae096bd94c1a2cbde65b3264f18a3a1d445f8e9f1169bed392b))
(br 112
(pk 8 22 0x24b34e3775f2ca4f50fea4ddaa5db6266ea5377cd8ef5ba27fbbcea65cd87b371726c5f32f84cb39b6cb4ac8bf99eae504bac9b322ae5a2ebc17d27e19fd01c4be69b0a17fbbcdea719270a7299a68efacac5e1b6d75295edfd5105097a81784dd4b3e739684a882a3865a96e82a7c6495bc3ddf2bd2515cb93924e7a9bacbe182a7c949ccd89a09cb5efec92fcc593e77c4c8355c5abf8665e38de6544dd0a1bdea6c03dd134179bb32f159371712f25cf8bc18dfd3)
(pk 9 27 0x7a349ca6629c5e7aaa4f8df69c7b7abdafc98972d7261bd98344f8424e195774eeca13b5098272c9cb11ae29e15ede95775b7ea65bfa3b3f5e1376fcfecdb8637f4eb45a1a7f35bd70c8eaa676ee518bc6c3faddd1bef94166fa0c52a13876c9e3c539cb1bb9676672cb709311fff53e3b14f3670fcc81ba97b289d9bd9fe984c13187c3b2b4e8f8657509272cbaabf4cdea95dfd4f8291fd3970f56fff44c1ebf2845bba7ad32049cb87f67392ef56a1b0dc8b6d7b3798949ae622417e75387a304eecf4c038dcc51ca20963a704d7e7bad753a3ed193668ea89dda3a9c58b79f741ad7132c39729287ecd3bd539059b7c320d543d81948ed1f131be4496cb2cb8ffa33b3147eac4dd4e44fc00e9cf59bcb3867a03a1c9ed70be52bab6cbd4424ded337de752ae8cc57b1d939f32b))))
(br 198
(br 62
(br 140
(pk 8 20 0xf54fbd417db74e4bca2db9d575d14f4cab9d81454f2463eee84ae30d80c7bae9f2f4d85d537568f4153cf26b8dc737417fc73b89fe6c7d39bdc2bba31aa8082fff88b1d450436d41651052784f92d698bcac4fc70ae7c7179ff4703355d5504e7ba6b1b8893d3e7e229bdde506dafb3113f84f59f7a3d13f74acc025309c1f7fad5ba0ba63dc2e3931eab76cf2491328fbbb415a7093f5fef19bed3496218f)
(pk 9 33 0x6b9ebae6b7388a1e2da0b9229a7a886c1ccf9a7deff2127da7f63ec876c7a561baf0863d8eb51a6126e3b2d08ff854467bc7e71630c66e47cfb4d6ac79f8b42f126e63e9df89ac5c9f1190a3c37d37fb1c6547e8e76ad446470ab4ef226d347cf26313252d21f94ce28ff5384ff73dc4ccc23af257a94d4413ae298e36cdeafc440fd334f1c07e9da8511c8f9ca1b2f5f91d3e23f9a6c5f6b5b028916ed8beda4dc9647d8d1e714b67a928717fa6dea25c2a24ac75f88c288ad48e2b7db13dd1f97ff650bfa298b7bd8cd39fb844f2eb451ebf7f56b3e63afd1e1435d3de9d603a1cd394c162e8fc7bea71eb3bfa6f86df66dcf93fc20f5f8adff3320aa9299c1e9f942b50d82afdeac47a559f5e0ad6a8bdcafdf84f1cfb627ebfd1d84f547c25ce13f224b8824fee64bcce7e4896dc40bf78b62671f989f2b6ce2f48fc4e0afa7266e4f0fcb66248f353c8a8944a2a5a636d885bc79e73d6b65a91c56d37a9e787fee79f325169d8628e245bb62a8dd0e16b42b932ab5decd80b38aaaaeed2df23993328bc25fc97ec35ad738498d8e9e1f6d76a79273e2dffdd))
(br 170
(pk 8 25 0x5bbbfa8ac31fa886be729eafd3d4427eb0d7d3e9711ac9fabf094ae6f98e662502fae7230e9cf57b928dc3935af268af967dd69022b5f88c2ace5047a94a7095ba761be625192f37d0beefbfaaa74ae3247ee7223248575f268a7f539ea614fa750a726a7de6fea897a5706a755f92c965f89c3ac69784e0a676eaff1cbf1cbba82c54f8ad8e4c6f8c22b2757a309349d4a17e29f92cfe138144afc1f17ff492f744cff34ccf462567283e4cf615f8c776be37c57a607cdf327c8f2f41e5eef2698c633b5fad4147b9bf9b75b71f)
(br 161
(pk 7 19 0x184f2ffa73cb9d362726cecf3ed0ac76064d58c6109fdcc98c24c4fd77d8af50ce9caa767f2ad5c8e69c5a7d7f830ef6c19bd4f72b2e88476730ad24f5323d6b2d76cf5ed04e1e635a41395e30a9c5b6c41475ab11e9ad360fad40087a27238ccabe38270f799549eab9593)
(pk 9 24 0xd1a3ec747d79b8cb5d6aed1a7786a489a944a763123b0812b4c21e31b1c9867c88e9c8475e4d2563a3e03b9d55ead713308893c2a7c3b165d722308dd1f05f328a7a7c47eab04d779a7a2e72b1c989f4a8fed882f51139565284332a74cc9ef3f77a06c4e1262f180db66337c13e6560c3e76a2672acf0ccbf2519132d6304ed7092791d7e9f1bfb8ac79c3a3f44729a7d747c42d1bdd323f0846e0bde04b1512f1bbbcfe4d057a63a39ae9eb54fb6c4f31b0964d3fa85ad53edb24ad0484468a93e8fc44a2c64cf569d6a262b31d8f4cf569d9c93d2e48e47c4e3089a8afc2da34d36da79f35c2428f58ff4f87f8309ce9da613a7de318c11135aa92bd419d7698ac9a9f09cc5e8c53e1b7a97f7904c5aece4fed82712090f9b06e7a850f13338423494458e615a93c8e8fa897e6723aaed70e4b42442a247feba679b1c2642e130c38569c85664471b93e0825ac879f1ace120872df19fca031be6bc720b168c9f09328dfd38a3515969d6555da376b9c0713944ac6fb46e679418f89e30c16984f984a619f213c93ea8059f1b8b4d8488e0c375a72bd97))))
(br 156
(pk 8 26 0x5eb5e680846fccb3b2e95bb4f3150ed28b6c884624c6132cac4fc655ddc01cacbd3c614d193466e3fbc62d26aa9f26d2d81f9716edac812cac6ed5f32ae5abf6d9d9653f122ff6c4d55fd298fcb50cb0b10b72f46d62d2fd8b463db9d1c1962d6aab5bb49387736f3312a8aac8568e40b468f8cc15b091d363c47b5a0baa11ed3c69f210cc27e636f9d2cbe1cc6283cb109de6e3ebfa9f3ac12bc9a5232342d62fb1099c7631127a78cc9e315c2f5a622c614965aa7e9f2b07c9b1982c265f3c65a42064fcf626cc5684b58ed1a3b13f325ccebf4fc2456dde719d7fb6390fa8fc12c4eb191b9e8f49fae1bd94abba4fc0fdfd63aae6f5d5f8acb6a2d52b2dbf5)
(pk 9 24 0x17f8e126355148bb9fde6293959c4759472f4d728dbe3d1ad6aaaf0dd8c5d5e86e5f19e9f4381c7af31e9b8395e12c8fc635e13a339ed67e6994e1eb775c4da64f5fad49f91f1dde9731c126d7e8227b60db6b31d9e183d37d9484e4de4c3e619a3ed1cfe89bbe3025eaa80ed3f50d7039b8f634cdfc85510d98c9efca227293193bfc6cb30905a31858d7b6c05f9af698904b58bd48bf7554dd2398d69f7ebfd065af0969b7da3299f9e5394cf17e395867778d069ee0c761b2fdc939354f4bc2d45ae1b1209510af99ea16db26a8aab5c6e039244436b44a4c5e248923392a22212fe80e3daa0f9e77e1bf27acd8db1214557a9b3380e0fa95a9570533afc64b464a7e4dd51866a794fca3d838e624ef07dbc2b2722c0bf36596a397ac5bdd146779de4d6a50b776852e1b375463b1c936b3e63081c9bd70f352dd9bf2658e6395f8c2155768c76c18cc1ce382c12d760d7e353bfa0f9069ee46539f998c9a9b291a195f8dd5760d36192b6e94c121dea3b1)))))))
(br 102
(br 140
(br 153
(pk 9 22 0xab869b6bc9217c45a214f3ead95475055f55c4655c6b6c49ff06f05ff47f3c0a5d24bf9fe23799cc2f925bbda869f92a2aa1868f372a2946be22cae0dad88b6a6ee4d9f8abfed7bbd9fe61a1dc9cc9f355655dec73559d9f8850efb4635b0ecbcbde6a08e6f156d8120aeb5955e657fb4213a0b570294cd7ff1e4a8bc920afe41db4a209bba9a7ccd56d7a51dbfc95296d9fd57612ad907d497fac966ed0fe9214831d8697f7f92ba039bbe6c520c271d836466f1c533c3695da1a74a2d63c452e3ca68279b1fcf3f3ffce200ffeb2b3c6f1509dac71edaa1954b2cfb2490ebfa67a3cc2a28a5d52a1d9f28697b936a55412add54f91feab0414f27f472960b682a4f296d567905b3c2cc150efe3fd9e4aaaff25584adda8c28106ceb1b9665572906ae794f513be15fe346fa5d2542fad564b210d6d7aaec5249cd3f59e613e8b)
(br 161
(pk 7 20 0x8e2d7bbc1f38bcd044d5705aaf8e1520aae4a9ac2c268ee62cf5f9a39277fccb052c96d906ef7fbcc742a26cd61066d70f1d8abb1ed2aef41e2bc7b67af63b1758a523d25fe310f1cf5d8118bffb4ab323d56c6e13b2c98c463f9eed2f13c51eaae95290e3e45d5)
(br 157
(pk 8 30 0x192b6e2b50df917a1b2c8234deddc1f108b2cc0dad98464b24e207149313434461566d5bcc3f93eb60fad492f347b3435cc7b8eff68c2f8ec3db680e7267e0d9e60984dee4b11968c7674712ebf437d1649399142fb02c71de285ec21a95c366f88427119fa151d8f72c92ff47b35e6731db3c1626bdaad6bda14e132498c104b47192a7f10c5d713cbf94b1a2c16a46ff31fecf5582d84f2fd3c99127fc1343413b445e178d3f85f0da7d1c63b4e314e7caab82c7219ad67924fd724e764bd985560b1a2481c76235927852ffabf5c1ddfe1529768985)
(br 175
(pk 6 23 0x9e1d5eeaedb6b92544a23a490efe3f9e170556156d9847922e2d8e348bc147bfb341ebcb6d50da7cd62f451562c7545543b87746ddca4a6ef)
(pk 9 32 0x3cf5d7543924823be34e63ea1c6fad3493592a7e8c67c1f76a52cc7631ff08f21b14fa0f96603c1aa23f3476d73fb09d06d92093209144f1c414faa86b4277bc0f954fa4ab5da6450cbde24da8c40e9f188d769b245559bbc955add43fa511a1ce34428eaeee24e3acf9147cd3f07dfe8f79372aef61f9f450e7f7955e0aea1c8edfe26a6209d554f1557a9208784365af3c9ca52ab9844c6aeaa20f9660f7f8b41379272f34241a2ba711068b58c8be1f5c82a34aeefb35da0de0a79ae072cc173de413b13504e83c46d18f05e398fe605aebbd9addd757989a48ad98a79240709b358aa274bc1ee62ea7504e600217c9099cec81612c76769d778a72cc1299ac17df79b9276b99fa0fab84c9e223e9bdb632e486d44bc8279d71aef1db35e63ac239905e6359a0d413a0be49ac3be41d8f496d88357ef4a45c1da5796686f7c1e4f01c647d0352bcd92afda1f61ca44c29d5b167997ab78a52fbc1c82dae33c437969c16004626e5eab88a94c304490b798ec16cc25e798d198efb5bb44c070669a76abd)))))
(br 95
(pk 8 26 0x18ca4640c9afb5c9555f5ca49f37b155ad94cc62c96d2bb345dbf0a6b6d777c28d7319929f4aeab054af31ae634a1945acf6eeab0cd3eefc0105e5dfc6d71664685e94a715724e3930ada519aa16fd25743068584abdde15b3cab8cc1ec71bde856c58cc7686055224f44a2b3dac1a290a3b8255f9232260294f4c64d682376703d24290a762d60798f98a7ae1a322682efaa2e94befb7fe4299b8ed7e635582b6c4863c72298aedae78c59be7e98ee6133b6d8c67ac70537d2ba1924272c0b92ec102eb842d7ab8f56655bac5d6b290790c33315cc82a3de5d43e10eae8e399310d248739df8a64d4cf0ca51ba7e0d0020f6304af54c4d6f55bcab6520f65b02002320fb4e0a1b5fd5068c8342898f)
(br 135
(pk 9 24 0x1e91c74d6bc93bb48a12cd12b98c88e12ef29d763b3fa4d1d6147c01d4d76ff4be7f098f3fc94532f6f238ed1e29e5bb4e6261db3584178a38f911cf46b4275974a44dfe2d1dd05e41e9a28c6a083e19bcd8476ed09ce27f14f2c4c86744d490c884afb99847693830a99d559148ef0e37293f86cafa185b2c24937637aee3e651764d085883d2898c3fedbbf17bca1d566b13338e7de0f07dfe1ba7924071289534e84a7434c8754c1a4fc5891cc3a9b7e05a3a1c29fd109cc9507d75314fc4f1d611b88ac3f0b0902a4ddcf8bce6cb1b89a39cfc9e6b79b6c939967a3b1e0a45f5c6e946bd35da5319d79b9b5c9e038f475142f84e5fe592777bfc4d84bf4118d4dae9f6d94a540be4cb8f8e6644d492fc3c880b371d5d975df250be3b62908923a14f2bca66f091923)
(pk 9 29 0x3c9ba7cd6deed3f58abf27e3e47dcdbacb3ca3d25b655230a6abb4d292a139fce626f28fa7c29d50be03f7c94d67a26d2c6c4d211867c9506bfb4cf3237f8f7b44d476dbbdbcabc389a1e251cc9ac4d7871cd4230ac912e044d53389fc950ef0711977541f7e10c34abacd0e10b0244c2ef9f46f1c855fe8b8351d7e7f77b6daed3130a21ce98d8a7a0f5f9cf1c0a9f7f86db67a62329cd8a215f893fc4c27741a2523dbdfeb683d7f55da7f0ab6cc25f936384e59d805314f8d6f10985963dab161cdfef24f0976bc66b67377093d2c5383e12c2f22eb5bfdda3fd580bfee24f2b64c71cb175cc58bc359a3b6598dbac77693e080fcfbca09d20a50ea0c7c2644164614c3a4581058f57c23f9e769949506783c461210842c4590e3a5e0add090b11c7c669d6313aa0bad3229f0b977dda4180e0f9883c8f1e9264f2791a7e827fcdded1d33835cd042afe6cd77c69df1ca092a6b3fbb41e4f1d098f873aa64106f2de59bbc7506ae338e1d0ac5035bd28feaaf19cc1f2e88a48bb2f6f192523376fc2397a3))))
(br 94
(br 222
(br 140
(pk 9 30 0xff439251eb690e8629f29752cdd32ad5a169d3eb226c52563aae1aaa47dd62854864a808662339a8894d6ba9f16e84a33ad64a2354b07b476853ec71cd6d5ed4b6397b75a8cf723438dc8a92a4956aebc7687a1d64ba1a4ba36ee6ef78bd3c1dc4322aa88687137fbb7cb4e308c7f5658c31dc38a545963b01d688dfe68468beaeed007c726abfd27cdfddcab25712d9a2da8866f7553733f07715b9da33a0d7b89f5406c53994a5d8e262b76ac84eae597eb420d251bb43a72966b6ee583bbc75c1c423291c46d094857c9f50e8235e8b442ea4aa92af19c5e652327f404067376ac884df55f9ca3a304d1e72967556d2943b425fba3468ac72f52da13d85980e5ef537cc20f5945c6f3f2f6562f4727bbe7de8b3178be1c5eb5a124b52a2abcbe2f79c52db9c8fe6b37b7556c2f18bdc429c8fdd239d659a5dbe21d7915ba75ac8dc35fe947f16a1cba7f6848e1a1b492f7548740bc66138aca3e7c43cf9491de61b68544bcf61bba1d7c94a5d54e7103f1ed2e53f3f1294958f2f53dece54fd9ca5c7b38bccdf2547948771fd964ba3bb)
(br 161
(pk 8 35 0x358ca3c86152501bd4390cc76e4bfdce3ded1ad42bb55c52509fd69edb54d729acc3aaaa30e6b49464331dbff8609638ed8176aef428f8715af22e8ed97d6aa9cee20f49342ce1c6a993cadac270d4bcead18ec86ed6b7e2ddd1e59955e8d7aee0e731789739db760f639ff0e04f69f45de49559dbc49ab9943737f79ff7e1fedebd1c4737c99eef18c89a7ebd99da12393cf1d823d474ababae3b1ead769af0e0beaf5cdc3b2dd097b827e3c91c4920f5586641611d9689c78251c0f1347a3bdfbbe7cf747b6c552f60424332eb9da123bbcfedb8fcabfede27e6358e91ab937e7a5ab7b466df0c8ec70ae1b2b)
(br 189
(pk 8 28 0xe7aa6f2cf5d8d0a997da17c463fd91ee8c82ab85706793c47ae43992a819e44826d5b647d486baa8275af1e9575e8e09ff0a682e7bb30b427aff5a91d8c9735c19e7586c07018d7f9bc8f89291191e893eaa430ac46b57f4a6b64cf2bb7fad04cafd5415590e2486f4d79f4b9548dfd5afa8b2aaf4b346a15c06ddcde972945b2ad59ad6aa2633adaeff6711f5714ea99cabce118ae5a55fcada7ac3b466323bfbde55779686d64331325410f1651d567f07948cb9d0e4fc7)
(pk 8 26 0x37a7e7f52f1f496508f62b37cbc556ff509e38f426c8a2c6129fb4e50aacbc8fbb23b437f54bce240ad44a926745b55967d423fe8f5423d4f291eb189fa4a38bd6863f5122927d661d056a561fce884de63a21d1ed53393df9ec082594b1c7d7f425454c533b7d43cc944bd8f2f84b848199c65297114992f56c45db00db6d1cbe2d29bb0aec9fd234ff0de6790686517daa3ca7e40dabfa83c7a8ff9cf5035db78fef9715f8bdcdb65fffb2cbb03f9d24db197a93c060f70d7e5e3b4a0e43ea486555299de5ee33bfbd47f6f8a6fec38f4ff5f1afc3bf6dcf80d2dc514ff4678699eaf81edf23ef6db1bfdc3304aaeff52fc251c5f9f61c6fb6d29fd6336cecb96d2da94423ca9677fac523fd3aecde37a9d161))))
(br 198
(br 153
(pk 9 34 0x7f55c7d5935906a8ba36f1a5714c80f93e9adfd1d906b506bf9bcaba50ad4d0c792b95d648237e7fb31ff460df32969722f189e29634ade5fe490951118f905f946c82f2b5470a174fa7337bfc8e8fa7ef35945d787d510d866ab0d2512b7de359c50ad6a1b56c8e46a394fb0eaab7925cffbb9ace655d6630fcde8fcb92adb3593cad1fc49b8b55779555902f9a68356a11b665d2f1f6fc29852eaacbc9a6b11967fcab7e472d7956cfe228b939729e4c54e4f2dee279873434ab279df8928e9f0945ced4e4bcdf2d211e6d49a1c8fac5359fa226f5555ce6a2bf611fcb517554130bf10295ee82437d0d6444c24d5bb637cf74a6f3fb15a7399244a496109609d94c451210b889cd591c331573bf30bee713c214913dcd566b27523b1424f94df4499e2130848673e5a2f51136a96df8f2412324a72535f89244de55e7cadcae5a273568679955be3f1e2485521398ec2bc14a8f9bcff8721c728083476c208d35a321a1d7916d6647092d63)
(br 165
(pk 9 23 0x1a0d4ba7cdc4c2f416f88e6bbf95f496104967992cd5cab918ba929f8f1055769d3fd72b68c15b7a18d008c93f2210babc9297738edefe6209bb19559c34df50ea242f3547d0db5d9383689057b08d7012a9d86e52ea930c354375f1719c0649323991871d71d9beab078aeae07354063eb5c4626d5c36a2de31e8d28944abc21224123085c52ed83a7eada66ddc64c2a1164689929cc8156cfe137cc8a6e6bb08c2561866446191259636dfa8671c69c573951e5e419f77c3909b59fa416b9da57308bbe58a24856952b9842f8ff230e9c29c571f88ac95e752cc9a57d845707a7d07d4a59853ea897fc929e4ac0744f26baf472aee713c7085e30cde5c53918d2b8076f094deac7c4510d699d6d28c26c5b55984e267358d656ed07d509eda7d05c9dd)
(pk 8 29 0x47f2ff21bb4951f03ea9d68249338988a17d5dd339d6826505a8eb24aff3380eaabdb73e1923106af8e5a8dfae030d7382b1d64462f79c7b6cdc0a9e11aca7c16fc0ae0aab8795bbc473086b15fe2f21c125639de6e1b9586ea10dc721ba7a3e326f630861e052789bbce28f2e3098e88b46baf6d8bd9dbd8ea58cf6aed1355cb59f4793d7e9711aca8a980fdd37aae5e454faa86a8acc38bcff297e5bec55fa3e05711bfcc567baa91886427ff381e37e3f6bee892e623bbd562b0394b78d5603bcc69e5ae647699631bd7e2b62a3f4448477a92aae23d71ee1abed4ff875b49e8f1c689ba5621d2c472782e389a5cddddc1dd3911)))
(br 214
(br 156
(pk 7 16 0x6655372ab88e29e57dbb5745b264f5dad54b296daae1bb5959b671672ae2b230d65626521a6722990de8f1a32f22d7949389299c5afe33a96db087361253f88efcd7296d8665595d9)
(br 186
(pk 8 24 0x36d442b2d1f1319553394bbc1ef1afdba6bb75e8a5a18ca2eef5aa5c1e031325fdd29ff7aaacfe91f99edd3a0ecebdd657f8e3e79762ad2be796b7874c9fb9871f3fbc1e3e7892eefc0999555f3f7452190add452a8140be6ec1ec75f887ba6ea29c67e228f61be8f2cac4cfa20a7300f8edd229dffd5fa6892d706d1296e9fdb635b5d4444f3bab4f357339e5ba1e57fbc2b12ff1efa9e7fa5ddf894572ec223f765180e212930968999c51d55fbd4241ec763)
(pk 9 28 0x358280a9c96b6c4d5721cca67dd06fbc9e07b144814e91c875952c45965655018ac86db77848e99cdbdd13bf2fc392fd84248e3b44e72aef43e9dc70de7d6a6b65b424d254ae613437e52dfc6152f1dd83dae7114b421843dbc65dd63aadde0438726b7dbabf6e5b6ab685aecb190189a8889491c073bfd0e0ea5a1d6199dde7a36d7138ffefff14fad49a0f0978d563a2b0ee63b18c607b881f5492f7098f846afa5c449cac8693c748e03fa93e1666b6f8ac9c9c7740f8f02c38890ea43e918259c8f3a0d844613eb58ddea2b06dea2b15da135c366752cdba6513edf0ae7415987d444a51e0eed0adb1a84e4e918d7ab83c3927ea80e1fd5f395a10786db955fd41b95cce234d0eb776cdd03bc7b8826771de90e37b50767df89847bea30d5ca5fd5ab74151c870487c7c125aff47c8f446127f75558e47bf1be00e14adb6659fefc9f611fd574a35888fa52456853e073e696b547e3cbf27f751e21113b773f)))
(br 230
(br 156
(pk 7 18 0x5901b92ab6dbfcd72319d4a7f746b4569cf12c1dca152d572f8b4a51e8ead1bdd5b094a4febcc92e9f3f8c1c247b408df6d168cbc53bf570356c65042178fdcfe07b3993a7d1f7e3cc792dd8b76ca5851f)
(br 186
(pk 8 27 0x17946ec5dcbad525b6c6483bada264312f760764b493e87db5593389f986f2556aab58647fe27d33b94a429571d3eaa9796a7db77603131eca5ea43211bf5c26b9d6df3c73f137bbeb422f099d03bb38e4a4b5556d7a638b37bde092758f33cc8f5195eaa0386d815fa1d453f171343c07856daadead7123ffcc7637f93fa3caa94d7d1aacb44c653fba23c4a5d72485c565bb9615f3e8737667254a52eef8774406db79bc65124b2bf6d3a1d0a6f018cbbccedd4a4bd5391e3d97450ce94845b6eefc208e5f8aad17a2d755d54a377b74fffd0867c52bf0f2fc49b7eac224b0e629e897692598ece899788d643e9799daf54b6cf723f9e9928c7d296948b3d972ed088efca28fbb245e86268789b8ef50963)
(br 210
(pk 8 32 0x3fa431ae1d6abb1c486bf23bb9d08e26f83bcf8df4d31c66f50bc9ce840ea3da71bddceaa6b28d2e4d0ec1c94d0a69c577e60016e8794225cd60eb4b06a7fc5177071d35a965199c8126db4054309eea293efc7a1f8f539d545842aeea694b5eaa5d2499ddf4365a3aaba69ba64bd4be7594b872848a375352ffd165552e96ec6f85d8774d7e32f3e13f05e9eda107bf3c735c7b711ea1d842f146f534bbb689a1e509153edd2c932196d4fcbed08df4790cfe9f0015a9394be50b434b63f90bd356d685ae0f4f985bb7e219ba439f121bfd0fc8a2f218f613e697f53cd2e9f5fab6323d9fd7122985a12ff1deadd476e41bb67b46431edb938b5fcc072f07bf1113d0362273bb3d438720f76bfdbaa2decb0956d3f1f)
(br 116
(pk 6 22 0x28bedaaabf1da350777780b4554e65b6aee7bb68dee5d79a2ab8de760d95ddeaabf01b9da33beb1a68f35fae2f2680c778e0f091bf7431b7b2deab69f)
(br 204
(pk 9 30 0xdcaf7b92afc075abbc951b937dd848c2f487321f5dcb2c42f182f475faada177ff40ea617e3e6114fa1f5ac076dad5a155ee8bfdd090f2091ddf44cab41616383d3401eae5348a876e444467649dc8c94be8103c1b4155a3f74873ae0e415a86c6e774ce21f90dde15964e48f77257d85010ae12476f9bb2e43ee9c3cd34c2dcb2c64860ad0888dcc3bbc3fadca73ba43e380e3721e30cb90969cf62e19c29ec4d167908c30ae475aac319118899cec94b969d97058ca109924fec0a6792bfcdedb1ecabd2cfeb1c2815ba4237818cf9622550dcc7a5c867d2efc886de03898cad4bba2c733bbcab7a05473c878491e4e4fe4a3a4755eeb7c0f11fc89ce9c454215ca6a045eab8edde8b8f61363d2e4e9a012c9604b557f74242347137fc1e6f09cbb97f5df57ccef851d90add21902f2b0c44212333df9e447a7376c9c6fe2afc4abf226d8795f67157dd6f3ccb848f51d84bb3d6852e87707639767a28a561639791d962368c87043a6132c6538dc837305e8157f7679a72372de9af24ea10fe5f65a5c877)
(pk 8 25 0x17e2093977daf9358acb6e95ff31fe53bca50fa4d4678eaae718dd826b1d55942cb3b926ae8fefc6ae218877e8f76d77ad864e5ae9ff5797f3adf453ffcca72ef4e239156ad7772509e7a156cf27fa1a8bcd5b1d4ea14e42cb149908adf7fbdc94cfba02f9df8d64d28da75f8ed51489c94e4a9f557155af3c80751b5da755a7c4b2eaaefbd5844d094a544c2974d0a34d30c14394ec611eec392724d4faadea1dc51b747d4fbfc233b93a0abf3394ad4e4cbac89aacc78e293727721d89916eaebafd0461a1df88bd153e1e20df96984ce4337b1c45a70e48edd1def))))))
(br 206
(br 156
(pk 7 17 0x5183bdd80ef95964d6e9967b0bd691de8c22d2b15c6ebe5fe8d676159908e8c55ad3398456bb6f0e236c8c21226d9f32fc648c97c8603a987cd561916e594e4be8156c8f27ccc468f8c25626497644f158e25a66329c99f11b8d5)
(br 186
(pk 7 28 0x1c5572d5fb4611a2525e67586ef09067a6632a2e63a5cdcefdd3d52c3a99b74e7efa82bb5f8e41a2dcb05d736cdb267c7b880c4cbb12d706ee38e1bbd9f0dd76bf55b2d1f6465dd8980c862e8939eae5deeb4641a2b2c72b31c2eef18503a8ac7b45eed2fb46462d0d29478fe244deaaa64372addbd58ebf1d6325f1cf44763295df4cd4b14f93f84bd5ba9f61)
(br 210
(pk 8 18 0x10ee5f3f13886e0044cd797ca5e916f6cb24929fe849475506f98ba999d115913abd0cd7afcb3c1abc75ea2412e73d1e8e83b9349533822381e898eb24389114bbd40ee97d33685ed6c68d79e84c7c7a115ec263b75056a79a2d195889394fc78b7fc7587523d3e393ca384e63d6d117289cbf8fe26affcc24b51ef21c8ecb9fd3fb6d1f4be54e7fda91e1aff1dd3f1bf1bfe52e68e3e0ea47b08e2dd524fbc9e77e8fb425fe8dba612bbb)
(br 70
(pk 5 18 0xfc43bc147eed557ef1bd5ae52ef1d6397aadbad097733)
(pk 9 25 0xb3767e25ddf90a3e40b7924498200299b1581593f11777ed83aad35de94fe23aff1de51f090e5fc5d9bbc1dca56a8bb1c74ce145fddc395463c7320ea4bf9632e0afc3978d0e630db1cac3f49d406cb4bb6ca4ceef1b9ebc9137b0821f33181c5ebbdd0b673dc9efe2c57945cd723bdca17cbcddbbfc65f31e5c9578c4ac225b53ad5392ecbc5e45a1379e86c6e8f939796e86f0499f8e37de631e678a7001796f08ed72dfb208b1a54bf11d7733c2465e4c32e7997f764623eede53912edff53fe2269c9254c6c76726f29de51f78c4abf7937b083f0a737529e7e3255e54210c4db62724619bfc391131fe25d98cfc6094e3f1f30023186f043b9bace47b5c98d6a52f1a844e584fc4ae5f2a710c5b5794e13c7685ea556c1dbbe620d5cce7e3544c715a2913f2f5016eefd77096ed842fca7bba26852ea2ab5b58e0388ce805f33893e1b4e7f151658c80c4db652b56b8e8770bff107743b432f864c2509bdeac623836edfe4967538c64bc6715fa5c24dd94e2ed0fc8f3aa94f337bcd125d8411124fad0a08eaa9c6ed461cbf6b90d8dea2f0d1dc7016ecb5471b8772a718c2f5ff99c7f18f976dd65aac158f333748fdffd)))))
(pk 8 34 0xecd2e40ee4d2b91aaa0f412f1e86788ffe55bb095f9244c3d8749b25cb84754d23017dbe4b436e447cc5e8104992db9636e5d761ae5307bbe5f548e5a4f33899b935048adcf0c37218c83baee9f03528f18f622de9f257f88d65b7c32aa3ccb424cf3073871f713cc470aa1074ac2b9f79915a12856ddd03770cf9fe6c02d70db1da37ab78ca7d961466e560aa5bb301c626a7221c39075139475078dc142421a722659857dd6591d7edf7f42cfbb1db5cf49ec9d3e675507976871d81f94f7528491c11fefaa5c4a8931e4af19fc4be647e4fc31eb2e5324b37c89394fc6ac237b6c70e5de36137cf1932927532d77114960d8f82bb32849a4e54b03aa3c866e564475b))))))
(br 190
(br 54
(pk 9 27 0x13923550b880d258feb8a721be9c8114e572fec84e4dff3f81637b8a7d1f63c6a95c814bed3b4c3d89c68fea72d34ae9981f834283baa9e8353e325fdbd84e4d4910eb67f41e536e930e2341a0d98d3c5c42a1b4f8ed8efeb789a5f6efb9750b2753fb4c8e3076ebfdfd2eab640b1c4cc8ad8d4a8533221bfa9c90238ded2584ead87b4a87b6efb88966fc64a5d69fe372f3acd6dd23b78ec67ff414f83a9d4e7cf49697c464956d1e4a89f0c5a1af192aff3d1bfa86e78c3c5c4a10754bacf63b15bc6cc96cfcf223c6dffd1e31e12ae393b4c03f510d3956c4d672caa4e5bba306e4fa3d97ba2d47638bd5557594789a72bf0be3573a0bb55434e27544f5760ee4f83add54b139d305267a6b46df1bccbdb3c7ae70d7e166f8f6bdad499486f2e9f04f2c875b3864f5ecec9f5527f87ba6e876ed3932dbba31396ef98cb19d7135a86d449e12bf1d10eec6fbd889c39f291a5ab5cbb9f2968c452e14a12b)
(br 62
(pk 9 31 0x14d1f8d6878fc4e5865f516fe20f1417cea256eae1e39606c716eebc6629ec52dfc74ceabaab1d74cb7328aae760d8f14f6bfcff068b6ea023b43184cea2f5db32db6abaa8ddba945147a1cd66778d8e3d98425ce5985f6d91c76657f89777ccb694cb4c2cb47853dc24542d7f86a964ac963752494aa73dc3c99ba766f7e510ffc47415f8e83e37fa6d8509c587756e461f52ea1dc811581bee4913bd8a6ff0754783f8d4782f93612c34a0d6f0c3eeabafd8eed0a9bc4edb1ee26c2ed6d9b81d45a16bf404761a13baa1f0cadbfba703e7b9f1c3096e48c1cdf03f07729af6aa3dbfc0ea8f21b881ba1948d2dd186e1bb2d2bfca6db6989894bd93f53faa134cf61ba18f44c3c5621a9346ce5a89b96c3945dae0f7a8503eb69d638560b7e44f310e3c4cf5c32337555572eb4cc5612d9868a7fab694c075dd10cfa2316ed85443ab8a6aaf79954ecdd8f02ffa1c41886b43eaf0d55d2b92a61296523d835c458b3f3374b6cb94f985a78f78eec55eec884f946865d30ddada825d579d1aebc1e871b88dbaff4785e398e3a4d39)
(br 113
(pk 4 12 0x2afdae0393919554cc1f4f81e4dea2b)
(br 78
(pk 8 28 0x4b9fc56113762ac86f0facf1d05958c9f28a765ea47fe32f6df4f8d25c28f47444fead5b548ce6b6dc8cb7f1d1178c96d5407258bdb88ad4203e07fe0b5bcacdcaabfd2bac9d834a6d1adaf54e4a5d9412753a9ca156d2e2cd07fa972251d5daae9c89ccf7234e222d38ac254e5fd2cc2e008a770c1f2b60a5e824e476a894ec97bf1be3fe647c0face5bd76c52cb27d96b41d7115a72f3dd0173e4f86e35ff863a6c93860fcbb99e524e51a8ff7b37c4a176dddfdc3388b7fbc695c946897745e7d0295539f52ec1f8eff43d032205bfbfa475107848bf863a49dba4a223e9947f256b895786b878a00cfe4e45bfc938c8ec2a1d4a2fe188db45bb6386340f32fddf9ea2065222c5056d8eb4d1aa1e5c38b8659a56daae55150cc8e378b1d893bafff361)
(pk 9 27 0x13e5a72b4c2a492547e13bd41333c96dae271b7e4b7f478df7ca4fed82c9bc624b136dbd4f5baa3c56df09ec83e222cc9627e64e40a37d396e9e2588d57cf86e563b089327e3e5d4df47a7c272049d456dd6f4307f0552d0e2f122c9576c246a7b1d84e4ea0dbf0c397b6185e20ee2229c76b213affcc131f0e931ee8e4e5ba5f87f1cdd3f85f3e92efaca3ecb06eddd74f87c1144b2dbd8ed5a1e133b0483ede86658c2fe07930d79a3e6fcae04b086afd6476476388a57f5fe8972b3745616a5a18c8970e4bd043e1b9637a7d7eab9d837d4322b0d8fa7abf6293db68272931d9cfc7e130b5bc35049e279775179ac88aa6e266f09c9d476495d427cc161adb1cc98359647971db770ec4c549d4dbc9c9382f99012ff9633ea33aa9bd9649c76abbd44e132277cfe924bf99ce9584cb0d190ae63fdc8e4f339792b774d01e1f2d2b906af03fb632a59ca3b03e4d757aa4bb3c3)))))
(br 198
(br 62
(br 140
(pk 9 28 0xf3a7ea8f52df8b77315138aa9ba56f1869ca73d71d866627124a3ddf0da8bb5b64f11bf2bd14b057293c0ae73ad551263949eb302ff81b2ea9ef445cedb55c1e153f2a48fa871eaf1cab41456ff6b2ea795e8f0d966c56386db4f50b0d02db5c34d755119f4fe1f53d6be47f118dcbc36b68b8f4ad8e0d27ad44d1f571243dfe0b042fadbcbac6b24a3ce5178814901bc61b44f20735c430b09cfe035b345c2a8ee1abf009667ad2da60d371af771b9c700ffc6256058d7960416c5751eeb8ed1eff158ff16d69e058d7fb77108ed1e490a8993c29e48b9ca0a37a2f5ed3fd8056a395721d05887c1d8ad0c3bff27fdc1abca65d15b1ac22f2383e2b09c920b24cfb14c2b52b92a12567a88d629bdda3b2e88c7d47836a88f820a4a9bc7672ad48905ac71ff2d48e22238d412087c7595966c407e5e3e88adf25a9ace5dd1a717e302aa989062a41dbbb)
(br 161
(pk 7 22 0x93e73fce2456f359e17cdec4bcd6aad73940af9ad80dea2495776b7aa9cc07ee5f80d3e7618f38ed288e0cc58edfcf1a7cde4712dff8fe636ccf78b624a049f4327c0d689239ffed8729acbf2fcedfeaae66506784e17d5b019293)
(br 112
(pk 8 23 0x621b3f712f633e4fad23fc8975cf2df1fa064a9476c7e92f989554b4358c1ba63889cf2211a6bd2b6dbc3bdaeb487d45a1baf23ad2532833d1f82d8ec732d620f08ebde8f6ae3d5bd8c2f88e063d677f0a6422d3985f714961393e8325406f33fbd5a6922d1fcb6be17d5b09c064c3132aec549f17faa8bfae723c8e7f25b4cff2bf3891ef959380c2af331b6c273989927dc7a3d37bbfd5768f39efd45fe7e814bfa2aadb1379855297e4aab9d895e5ae620f12bd710857e9d42df2e731b4dfef71391)
(pk 8 30 0x1051e6516d268f7a4f1ecf8f64b20e04aa2411dd9eb78f5668b9fe6f250d6d99cb44d0e1f099bd3293d6a733af5c7a5656c26abf90b4702ffc3c2d5e5d875dd99d46ff8cfa2e457bf91f53e80bc68b86675bfc453b68c8cb52b1ca9e5d93f4b038f79f2f825a8ac1b4b78c06a61cb7773e72c39ffb6d73dc23aa5a1e3ac47444c28166f8e3dc2c494c9e82aa038adaec71bb6c344c950e62633d04994e7ea3f946b68a76cc9e67578ce55a80c4daec70790e26fc5a853ad8a05433598c4c531cbd4c58e0f6b83e440a7a0f8ecb51e09ad9bc0be4328e47b0e29c7e2d1da0b6ce64a4f3df503e7c8e05c75f98f7837ebaecf3a2226514fbc9e8f3bf1c004b3238a2d1a3cb5ee19af3cfd40ead38552c5a56bfd3))))
(br 70
(br 106
(pk 9 33 0x1fd3a8726f01cb556edde0f33afc241bdd0df5c437a1baf0de7e7f5ae2195a972b9750ee14b4e43ee52d5ae9a21aecce07cbb31d1d541ed376acff52b88e12bc477589af4dd331d6560ee21ee8be97e62724c4307bd53aec53ff7cddc93925b04f9cbf11aec707b94453e99b75f8887f96679ea7512f1124ece554e139394f92be79fd21a8a1c93a57272b25e9f7f64e0a7d352d9ca6620dd95bac4cf75877130a5d459e77bb92aa99f9c78729fdfca2c849ea3b9c29e895f8b6ee4eb1d69393c7a440943596f07705565daab1e4bdd5bbe69f2732592bb4c4ea75bf16b800bd4e567f542a588614a5b95330a9d35a77b99202d1dbd67868ad055464b92233ac9ea221a728f6227515aa99d0e26d321c1fb74f41dc2b62ed322be4ea325ebaafc3555da8f99e2565779c7c553c7a3a8bb2ea3c2a2e672eefc375e12ef1e6151cc769eb814243ced4790de86eb417cf3ce4eced23ec92b79e64a34b2232d24a7d6a764e6f05b02ccf2b3ddda9f0d379650d8e5b75327623790f74b26f255a61a673235f1cc4f5ba4dbe3d133de89376fe8f11089bfcd3e9712689c979a8b14de229f13897bc7a4c73bfdf83c99fba4afa637b7c14fee6fa892b161)
(br 96
(pk 8 36 0xb56aa596675ac857551109cbacb6ec7d2e904f63c1b0ed709cb7c925abc7b3f4ae512725a7ab242119d86ee51ec7c4094b2b6f168de237a476b1789af48e3bf335c474fc71343cce23885014383cd61ba7d758fef20967cefc2f2d5f92446b23cff18f3cc5dda572fcb4ec2ffc5e7a70b4937744fc61c8f29c5efd6b99d8e0f7785035792fe61be3817bcc7475f83329c1a76052f7bc7e980b8e164c8fd3e7b91846d616aa24bb1bd7836aebf2eea9244612b23b358d6b58c4aaa0dab9e7ae8707afc1429d789227d4492729f13dd)
(br 90
(pk 9 25 0x29c9c81bc91d9742ddf0bef3f53b245b9c8196f5d88939416295389ca497b74e6155fb08644e798336f5fa89246425ba6b8f812bf6fc7864a3c19adb23fb9cf8c31079eb4c9e0a0cf3f2a7256133b23b633242b0d590967aff46011a0b1f0dca69091f0f8663cf519837a1f89a4f404e68f5538892415bbe75f399460a5df54130bbe31dd7f48fe2afc4955f1c0d555d51f49197f45933d773d424a72df0c95d59e30ff58a8f9ad7efedb3d4c69432f5af862349a80aaaa9ce6dd4e378d5ff31eabf1af333928a8fedb31272f3510a8b6be49398c85d992c0a4e58e6221593d14e3212f1918673bc3d44d6e511c5865889cbd3fbba2b62930b4763e7a4b192c4f59747c46b525cadbe2daa709c29f3941c60190b6de31bbb110b395fbfa976db0abe0ac59307d1e7402819f)
(pk 9 28 0xa23d6be6e358a23055f9253f3d5cedf5538a72fcf507bbe97798e667554a0cbb95e0d4937d2adb0b139161b3d5b324e6731a557ee71d83d8a272949a32977f31611be37cc99f19c76bf2398924b5dbba056e933744e2eaec1e9961aaa21245a5cfd41272035dbf8b7b4330ab147613551180e8707849796df82ec84ac2b51fdbe8226341a69ce48d254b9393f5fcf9e0df18d6ba19837146baaed128aac8fe5adf4ae3b0ca0ee9925139efcb4d3d9191186626c6046fc2711ac9f3d8a5edd29fcc39ad55c24814aeaaef5f8665d04b4dde370e6c67f7a3449876d8aabc544657cc6b24f4a59f311fb17244a35fd0a9d880ad0ff5210de34bc6e31278e09e5fa6ddbbd2965ca2ed29cd789442fe0a72a7364acb5c83bb7720d331b30cc1f3244ae701c1f2723265c89714079d695752384accf84e73e3876644e3c231f))))
(br 106
(pk 8 25 0x3f9446b0a7d65a323f22bfa5932e41815beedded325d1cf4d3c71ae12fc429bcdcd19bd7824ca0552544bb0a44553ff739f318faebb5935c8eb3e61f2bed72d594aed195a2d8d4773a1d8ee493cc76e7cc566163a9649e84e73b78bab58a799da7c92fb5be16a23761424f63e4ccd3d71582da7d6ddd2d2382b156d3d07eb663e9788a02278ac7d2ec28d25512be761576ac85ac32b8660bc9ef535a1d85fcb41dddab325857a3554e4165aaa092b339ae1ea24f3c443bc747c7f617f99)
(pk 8 23 0xc2ec93f4b3fe25513d11cc97ebc3b38ad0cc715d16d95db1da300c95764bf7afd8e6fb7415b7fe53a3f8042f5dbfddac6dd47ef73f867d4b53e10ed8c65aff491e321b2c73763e1f0fed3afc453f0563aca574f9b301f61f54964e52e345d8a5c6a22977ac24712cf8631b7e145294eb3c2abb3f974334fbc6fd235ff0f57694df1995c4e77473db1c4631b8a24bb0db632bf25f70486995c1c449e537f4ba3d21d71d83eb52ab1b6d7e157fb77d51f1c71f7714cfd3984777ace30d124aaeb25e7385551bfdd289447b21bf38a725fdc93aa8531ade4bb7c0b9219f892d2bdd84fd162aa8a53b1bebf1de28473785c70148f67d4ff8f8c26fddf3))))
(br 206
(br 78
(br 106
(pk 8 31 0x619f1256ad711d7afcce56c4b9c92e88bd2778835bd6d297f17e381a9ca50a2febb252b7f58f2e3e8ffda2216b1cdeed5133bf8fa23a31fc540b6451972ec2c445d2727f591a59154cc5b4a6caa88a5f371250629592f12cf7c55dcef1272e4b78a3f894539ce4491dc84e64b4052fa4a4b5d5933afc242dfc93814896a392c9bbc447592e79e56ff12cf7cbba6733cb2a2763acac7f3d61768a29c9852f9f29bd64bbaa4f725289c8d9294f629ddf30acc8942a6f4cf4faa8cc7c7891d2ebf77b4c445e7b1d0833f9cbfdbb0df1c870ee3fbce3edd0f87732efc5ea6b7f96b46b689444a4de145659323b4fb74c2df)
(br 136
(pk 5 14 0x1f58a525d5c3239b92fcf847f39fa72223a0aed4fafde76a6061c561bb19770adbedb)
(br 115
(pk 7 18 0x1c7748e7a975db87961ed24562f3a29ff139616583e5271162cf610cdbcd7f1bfc746803323a9389d48b88ac74334be4b6d723b76bc6ba8688ab6bb8a445bb8a6593ec25f7e5aaff6cf1d9)
(pk 9 32 0x7f13956cf95a3496f649bf963f90acf0f6a5e30dd8d750a2944a3464b2d3e2112dda985429a7275ada49d2e3b190a92bf9770ebaa7e296062be193edf00f7416a4bfdb18d967f2e869bf8a78ca4366566fb6c4b7e78e7d2e253ac50cf5c8a62994ebc29e701d04eb24e633f9be3727eec76a24e44b0e006db51cf9d615d54a4c682beb6c21472eb764109753da56046e1216abbf139ab605473dc733848dc6b9b8b1392f1285a2272176d279489478af2e8ded64b2c8bde9131cacada0b1a666105d612c94055733a50b2385f59710c294ff7e40149c4e5fa0ab99c7424695741b9c1ae622c578834666faf1c96d1884e2e4b79de8091ca7165280edb76848c37e76128dceb5953416b8498ca5c90baa309391504b2ec3c309ca5dd47fcce1976530dd7a7ebf47d0ec66f8cea20aebdbaa4031b33d863715dc47e8975c3553992406c776878be54a49da31d954543725b2ddf320acaef6cf1cfff8e23f8e49f117780e3a824f6106dd98c13b6d19cfe62f30d106e3ac83b832468493c1dd2e0dc770cdc124bf0ea8c2a21c9d9c35aee8c2cb1125e7cbbaa729d6328f83bb1dbb0e1f))))
(br 156
(pk 8 21 0x2aafc974f2381b96aa243355cb479fc332555cec8104987cc3737a68de61248584a4e35d572cb3c8a3efc49a49c812f298fce7dd23cce1664292b3d81a2486d76e80e524732efd57f5196bf7991261bc6fed10c78efcbd25bb54026f2922725ff2c93902b4758fe6e52daee6249ccb48b39256e8f9e54e72978c22264372d97c84612577a5f5f8c23e80fceed073ba4be6e9f8644e59e7b1d86498bc664052f9df614fc1dd68acdf3e09a35ea9fbfaabe679a3b2c3256bad9)
(br 180
(pk 9 28 0x29d4424d6150b11b1dfdba5d1daed55da1ab22052978649b87c340305be194d02ccac9e8485f5dbf47a3a273ba121b2f26e59964d0cdba3a40ad13e1f6edf87425767e51b01c9ca0a7edd2b20afc269576c617a722fdd33aae5fad3f9bd4554ec924e9f084bd2894ec3f72c98248b392fe4a9f3249f7dcb0094bbe344f868b32c278d1e4b88c36fdba4e39f1913821baad49e40bbe1127f96c21cf2d8be3068a8c2f106b1aa88c634a65d92a80edd399bcec3b318caac10689fd45d9137c832f638542cfeed6e848cc964e474f50e523442039adc959478df82671ed52a858aeec07e085b94bb5a15a840cf5caf2ef2c16242b9f91e82bb7aee8274d0888d2fb1c2476b563431f94de92dea29cf10b09d9c8ae5f3b4861ab2df1e2155e4d129258476ee8dd7e4ace4c292c66af903694272942a37abb6c4e4437ab0c0692552659f8e0caa292267ca0324e3791551a4bb3836fc511af2bf33a3cdf64f2a2bf13167a88c48bb7728f319465f312c762b47f3f139550bdd2abd40727b1cef8d339f96884afc2dcc2a7175f2218d0aac9353909cf94709c1f6ea6612bf4fcc6bc0a92a4a88ec4c270b61f3)
(pk 9 24 0xe69ca7cdeabac86b2c6e0b45dae14a57e632ae8e41110b0da2e32ef6998ce547ca46f453e153307db65215c6b5abf1d0e9ece63794e58df321bb184b3e0fb082c8c47825f9106fe62121835e62135dd4e6156592aae03b6cdf2d308a74e55578b49cb424fa1bccf3c7dd036868fafcbda1028de7d330ea0dd4a41e29cbf177223b94372f41ba86e7286c757e9f0f8df258f96a872f0955d7e8bd2c0aa7c89f434bafca4430ab4820a1ce5997ba12bf9485afd3ec224b7564976c372f63bb16be679842f37a00596b0c5e0ee9a26da9c2259773fd134f61340833af6d89a3f432f8dec223c663a479f3cc86db47d54b4810deeacb1bec263970dc74f481192bab74f3474be8f7a8ed96338e3d5053ef2f4df6e8cad4acf3f2bf0b255a851d9e69a79dd3088ff9958c923c84158925739ec8fcb12869845754492f5224ed9e442b48fb1dd813e63d8c8e98d1f0b7a9e9550cb53b133cf1c56461760a75cbb5c973a7a414d23fe2ba81df4c4397d7e09d7887a13cd026330814acf25f1fa33f))))
(pk 9 28 0x3d5dafc1ed7068c8194229948850e0fc70c79754037e93f8fb8637ccb33ea018cfba7c7a6f9c41e6b2398c751f252ed7cbf7abf94eae0af556d1f576fe9ad0e1b3382e893c7a8e090f13f1c038f96aff2b9e1856979f2edea44dc97197e3635dbddc34f9fcdf57cec513ab6bbcdf1dafcfe8712afd5fbb556b8483c28f565884aff8d2ead98f2b82dc46a1d6d4e48f9bd65ebb6347ffba32de82ca453ea7f11054fc5b7249efead4f73a65d12393eddbb16a2b37e181ee1ff8a6b52d775c4ddc52977e1fae219b46b3d6195b2b4aeb6605bf628e88cb8bb07b7493aca7eff6c29e1b2cf525686b0f869e83ceb1d0599cb4533a7589f0b66ebf1391afe590d0ab681f7281f70cfa3869d56d25b7ad2c6f0f624d7dfc95812d6da255932f92fc960cd10fa1ef568c8edf110f5bd767f0d19ecb868f9247b448e6e9d53e4aa166b856a655296b14db53ef46bb535c3e79758259ca37eff056d8b59f03f16adf6d72465dd1e9ae2d6d7f42af2bf724a5bbde7f47abf29115307d8c4f21c35fd3307d557e051b1d73e1cbfc4ac67eb6eec9f795fa392e27bfada729fab5389ade464945607ffcb678af18fe6753c361)))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2.result
