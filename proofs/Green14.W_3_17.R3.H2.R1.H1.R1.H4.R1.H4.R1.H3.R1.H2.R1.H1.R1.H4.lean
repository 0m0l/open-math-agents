import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4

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

private def cellTable : Nat := 0x1000978006e1e879e000eb000188001040003e0022a789e1800891e077e0021b0000b3baee1de76e001f2769d93c6ec1e475e001e0759d53caea1e674e000e6749d180037400294e7b9d0006d39ae61d072e0014f000bf392e4400176001d10007038ae21c670ce3b8500068800701c06fe000b300037800209bc6ee001cc6e9b937adc1be6dce0b6c729b58003dc001f0d9b65000bd800581b06bcd8b5d000df800814000660000c6a9a98007d9a869cd5b4d0010834ad24003d0d1b446b1a18001f9a067e001766799d8002bc001620008066999336cc19c65cd6b2c6d19580043c0008a001ec64991800794003ce0003c6398d31ec619062e000cc62989326c440023e000fa6198530ec24002b200085000ec800121805fcc0afc6097d8003c17c5ee000c1000742f2bc17a5dcc1aed000bc800694000d0b9ae45d1718001b4000e4b7add000d92dab64003ba0004c5a9698000840000e00022599658008740002a0000f000052c2b016257cb1abd001092baae16456cb3ab50000e2b2ac40036cabaac5a1558006495454cb5aa45c15180028c00284a7a9d000b98006614c52e001645294929aa415051cbaa8c651458002b4002d4a1a85000ba8001c4003a89fa7d0004a27a9e1404eca0a75000c580060c003189ba6c4e1358002ac0030099a644d1312729840029200055000fe25a964000c6001e3001038007f92849e0022c499258000b92448c94a444a9212569012e47e001104791d8004cc001848da344711980034c0034e001bc4591580024c000f889a244511122e8811843c97a1d000ca8004d90c42e000a0429098005c4000ee001f5000e320a8210640e0019e4090120e801083fe00157000be8005b8fc3ec7e9f43f8f980038c000f2000963d8f580014c000a20003f000131e278400414779dc3c8ed1e676400276001de3a8e91d674400334739cc3d0e51ee7240013e00196388e18005b400072002190010b1ba6e4000046d9b5001101b26c4000746b9ac378d5800758d434e001b0348d1800714003a46799d000f7800108cc32e001ba328c919a640d031c6f98c380c51c6620f830c86984510c18002dc00192000b82f8bd17e5e400322000862e8b9800588b82de000650002e16a5a4000c059965000ce80044c00412001fa2b8ad800728ac2ae000342a8a915e540b029c5894d0005f14a520b628c5d945000c28006d0a027e000a62789d8003509c26e001670003d80015c0042a000462589512e4a09824c4c92500091122484001dc4791c2688d1424640013a001ab000d41124408a21e0015d0004710a4208620e000c700048800224002b43f8fc2007d1023e0821ee001470008c0f23c4002bc3b8ed0006c8004fc00134398e41d0710ea3807a1bc458dd000e480019c000be00001000158000686819c348cd001070ca3240001200024188610c6304004182f8bc1a85d0d62e4003b600036168598001d05815c2d8ac1b0558002d05414e000c4148518003940030e000a81384d09e2605012e00117000e18006884811c2488d0006508a224002a6001a10002d80006400022000040f83d8008083c0ec1f875000258008a0380de001ea0d8350721a0400ce001f9000f8062180320bc2085d0004505a160420ac2185412829800294000d6001ce098258006b82408c1384500067042104003120018e0781d8003c81c06c0f8350004c8002f01805e00059000168000a40009c09824050118008001003c0a81d000d601a06400118058140580980046c002d00380c020050320202800c3680430001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x400020040500000000000000000000000000000000, 0x47559420a00210000000000000000000000000000) ∧
    ClosedState 279 (0x20040500000000000000000000000000000000, 0x445559400a00000000000000000000000000000000) :=
⟨(br 167
(br 102
(br 119
(br 164
(br 125
(pk 7 17 0xabe24d47954f6cc8c0a858861ee93792a8d1e5d77a98081c5d2f21e4f917ad29a79df57e80f2d3cce6c4de878ce43e7d73b8b3e55730bd898ed39564d60674c7917060cfa78e5643d564821859c98ba6586755885a24e66278c933349051cf6c992d8595698adf42f8f15725d703b9d0607a3ce776bea16214591)
(br 98
(pk 8 24 0x5d95bbd0a139d0a693cc71b7394e4a9918ebaab10946d1bbc3b259d8ab9977a93efd410e388914a1ff4190661f5461e39cc2b859563d3342b69c42d1bbcba31de61215b7731d9fda131d353215faee222ca6c495d2f57d08968cdec34f924aed1e85825d74281978d576885a3226da4be8841285b0c1e2afce8878cf24338e1e753487e4fdb9cd3b12e575c44c307cb31d0a42b1d5e44677ec038603d74c352db2f)
(pk 9 25 0x9908da325c5a4a3d6900da30d8647fcb4c0e4885c5a7a3c0ed3620dc3c2b06d17545dc94f931f8b98b7e976992664b949ea6fa8f429101e22fed75815981b9ace266007f65da7a1edc5d0bebcc45808060df62648beb0308b1394423c7047ecb5d76384e84746ed1d72b05d92ab5342a2c878aea98e9f272c7879e3b03730ad7591e552b768c705fa16c7a491058c4dc49eb4dd369bc568f1efd5d767c32c72c22469c158061e5c5f71c969e69fce88fc70788063ae713fd42b6382b190b220e86ba3d5e47a1fa30382b6f0e815a10bb332e3874b446a8a6ede844033cdce050ebd5d092d894e9963189953354dfa24578330a5db34c96ace4a1fee703b990b1b649e60775cd39a3206b485911953c87d5258d95ea629c092d3d54360728577ce2688a1602ddb3259a3ad8972a14baaf27cdc0c36e7f7b6346b492e7737d5543ca4e112a42b47857ee09e9b717424d43c7698d26649e4427e326b95489fea03fe9768f7d0d7c70b4172f0cdc5892f)))
(br 171
(pk 8 24 0x42ca6cd559519a07498caab06f174efa078e6fcf5c4fabbf744faeb216ed1e89fb2cf9663675c36de159ce815a24a333f558c0954f57310f81e6203dcc13f63d13f0c3dd7ad2a8f1aad1fff0b31ce85ce5c2b312d09c14affa39abd48571e5a58eab999d3acd2e3d03d328f5dfe45b56303267ff278335e2788eaa86cf64483559690e916fe72cd544208d8a1ee92affe7fe7a551b39fa707a45560798b78de4f8dfebb649958f6e77fe1b7991f9f722165a56b17d6d8def61beac678f21e655a4cf0ee38441c5aba55e2c3daea17d27d798453c7daa5aeb9bd0b2b37)
(br 199
(pk 8 21 0x63831c089e4b16fa5d85924661bd79da0de36730b4b9681e5e79b183cecb922f285d757867b330cf5c98eb4978cefe854824eaf1b7ffb657b9d1c2eed90bfa139b443e71100a7b9442f9c6f322eb6c4cc9ee52f14f78bb8c5d473ce3c8f0db991159ceb3b4b8ddf6c76d8336d1ca19e2e6016ee33d0192cdb8c73a95183342d698c1e39bcc51fd0995af109f9ce7eb975dd0dc080577b66dc3c3629199b66183cdb8c1b2664caec95caf38fab)
(pk 8 26 0x1beac658eda13d93dd299aef5530c426f674213d0f542e59f0f50313f8917b1bba633963b0ccf9e9cc568f3dbdc2baf3c6a87bf45fce37ad13ee7eb82bcf8d1e7c3d3d17c7b7aafd3ee760abc473c7bc4ce158f49ec4bd49a632ccfe32affe7a805571e85285258d5488859eae5bd9dbc0d8b285247affdceaaf1ccc19c090f6f10b3b6258fa70059e86e2f8f5d82a19f9d0afafff3eccc42f5c73468f087fd9b9ed908856df2e1251e43efb57773b7b167b72aaf567d8c5eb2a478f3b97a10b27a7b42c757d888ad8de2938374eb3397309180b933ecbcfbdb6385eb32ee859d9cd8c7366aae9fae364711531204cce4cb7d23346dfd02ba01aa2a815201f7398db0202e4b168e00fba169f0ea3d8500f295437062c9e97838efe765))))
(br 121
(br 113
(pk 8 26 0xfb8f4cbd65209da257b558e42b15d8274780a650a0e014f025a26488065620188586ef19f769b39a511a55b4c9ed7612532b156982c478ca030d4dce71b1cd5a6ab1e1615768f4a8f42349bae6647eb676606e688436024f63b13be48be0c8329b1065771e08467bd0a2d86c6f0439d51b988370437850679a0cf78e827c1906234c9669ba4d510901b6c33ab0320cd99af5885788082a67b7c8caeca16760927d57ab6c196060ccca6c066a9058b3a2b1d0a167f78629b07aabec566f5e13e27fd68a7b75c5b1e8041eaa53ff47)
(br 99
(pk 7 23 0x16dda8232492483c02c734e6f8bd243fe8632689f1c37fe049cd9e3b5482942a7e1a3d669aa16e41939058ac61964687c73deb42d8ecedcfd09b72e66e7ae558e19675ca4d358eac4aac36e849da556467342d0aeb8bc6e059e88f4c81c643d05a157a95789cc56db066824cf25284b46e2feec5)
(br 106
(pk 7 22 0x74f6e7303a65eb4a9bc0a1bbebab3d60b45015329d792d498656090d50b63a5d152a736f942a9b0c9602eccb3090ea558e97159bdc8c1588af05ffc524550f5eb9c331e81e8557bd56f2d1e970ef788f091ffc1b9948d4736756e6e8675bdeb1d0770c029a414a1169935ca6ebbd245e1ae1fe95834b22d782cb7ab15909ff9456e4da581e155eab47)
(pk 9 27 0x11472defb3986655cc92c1e1d59c17a85e7a190b6ed735f466cf2cfb067b37d5b1330ee97db86d5b4f3ea7c05624b17f3405471cacdcd431998bc270cd4436e6a1e097afece6379427b0a0dbec9957b637aaf941f5bc3d50db82a62b38241cc9cc8f05acd1b81c194c866b32b2923c82c4a115adc0e378d807b7e730c9e1d5a4d3fae58b7fa62b350f734cf619baf522d5a4c26ec5a4f5b109d97a9999eabb703cb09f93267d66b59bb47feecc352fb0bc3ac73959fd24cf42f19dcd199cd29f6c4f1794efb3db9adb0cc279b2e2047305a241533c15e219255e9a70166d1573b6c42befae58c4dc31963de5216ace62b7aa4ca6bce506e3d325203ff887c99f599eaf21533f49a2cd89b9bc0cdffca698de378046405cda924edcb7db00bae2f0796e428505f5e02b3943eb1f6050a8307ef0332f566db2e27b0391c77bda4d0c9e065b9192c1601c72525a4d36e6c1259b926823a4b2b7fe9955c9))))
(br 98
(pk 6 27 0xe63ab72ea64cf2ac79e651cdba45647379b80fceda34a81606ce9dbc74846f78aa9e70b0c8f4daffdf58635)
(br 113
(br 182
(pk 8 26 0x9f1b8ffc2864a4e98293558335e7b81478f5bfe9211a4ddd5771d28f7b866ab7fecc050c41e962f9cab18aea3dba0396f79d273a371acb1cd2a64efffc8ee68ff81e20674e01f39dd4fa4d2cd5dfdcf00cc932eed59360b1d205de867b23ca58b3dacf9a3b6bc62fddcce94b8277a394ce723c173487d364ac4630a7b843f7020745293fe7b4ca4c99ab57a14c5ba5cce982471ad8a019d285534cbbd2cdcef1ba14952d1f9f1079fff4f1ff27dce3d1b29bff08c13e27bb5d5344db273d795a18f4c92aacf10cabfdc4d852f5fff78e74c929ec0e08fd6328a850679a3d75e08e9d8966f8b3b493711e6e4fb75aac34c12b186b34d40b5586d5e7b75cdd676a403c1429ef1ea8458562d8e6e809bbdcba559961b3eef2f)
(br 218
(pk 8 29 0x105540b5e8bcbacf9455d7014512314fcd13ff2853a7dc8ab45156c9feb778b4dc5ac4af4322f53ed6eb907d6015d4a33fd27bc722a15de6b990711974a65defb9b3a5eb2ce092bdc35010676d569b067ddd7254cb59ebef016c34dc780cb5d5284a29b75cb49eaf41e6894dd0c350e846567cd2859f1aaac5ee775dac6e2557face95133e4962804e9af212ea14e9c777b3c6274bbcc407ad0e8259f61a3c1d83eb1c46e05a162f734e72dcb08072c42430b7cd0e8acc4d37ac4d7345eeb9cd5dd9bd7ee74bd9ba26b3c059471e4dbd7de30f9d9ff110cbb4d67669d6733cf6db9e85d53dc9b966ea1650a487555de5a2b3552290175cd63594252ebfb93dde8517a3907ff)
(br 86
(pk 8 26 0x74a3802a6c5bff4342bddb6348751e9a61d788f0b6761b3ff2f75cf593ac37865142c0e5d2171e472bcbcc3ffd282723e98e7555e1d6894786613f386a691296d2af142e09750a1b214955e476789feb9b8ba419e7285249e0221a6fac472f6228c4a1d47e76523d3fec359ad0ce73bd66b19749c3621aad1edc6ccffbc4e7017491de2354ebcf8e7151bbae2f0eac8cacab0083cd84fbbd0bdd2eb10ecc1250aec0f01f9cbb216bca13a53d3603eb75cef5133b1b13c874c933ac21c136e1404ba097fc093d4438285048c86cd24742ef4c59e5f3eb2891e6236faf684f5cc88f0a5227f343124ff518a5eb0386d9f2f0240716e17de3d6c4a59f77a01cb)
(pk 9 32 0x37cc783beb639ce949ffba494b50c63c7b10d654212ac65eb2b08583e27b7792ac4b40f16c532ebcc73bd2d86a49a739b92d9f4a86cb4d45d6b7ff363d75eda1252852dffa165b7a0ce5b742bd13dad1cf5a3c0d54a7bff08c563227ae227f710d69a166b39a7353d8e2baf3d614900c64b60793cffd713d635dd7066f4527a7fef78f36e166be708536f1479b8ffd44d68e1a96a0a51ac947abd75c8f9679a9abcd2bac195dd981c05d703d2acecdd33c365d10832d64db9b6c6a15d3042a3531af97c8ba15a7a392989253de9087c652dd391e7b201a4ba14f75c4030791c97dcf78520977ff032a7bd0b0654d0a20b5d79378e4a96c403ecd682c6781a94f9d03bd653f497a0742a68aee05c126b101724dd42c527359595f672f47ae74516c0e9464e7ffea856964bb32f))))
(br 114
(pk 9 27 0x5ac72592c6fe8ce1916a19b5545b1e7354bdcaf012ea4f7882a4a28e5b8b54f743790979763a63dee050433f797473f4f744a5ecff00f5cef293de5fad0a3d66e37fba6c0f778e894a6a83a6d2794aa928ac7a96f77fee6ba48f5ebac370af9d55dee9775ffd30aefdeb705239290f8a76d621bb99ace709f07775f943e586f1e4952c59e61bc11750a072f0050317c8a229e7eb9cc013743c334c968f37c67739e64b6d411b02f47fa3386d5b4da14535ea65d14c79e692428e867bc0500e0ffaceea803cb43d57a4baaf1786d6ea66d62532916c777ae92cec0fe70be536730adffa48ce361929b10d083b3a4d82b43edf461978e7cd604a4b3e4f9638d22b4b26929cc7defb7f5fd874cb29d568562cdf6e2de4cbbc596aad89523bc36ab52924cc19fbd44e777c1044f5c06409bd0f27bbaebb9ca3271e0154baee774b1d0f1596d33bc695bb106c1c2edb9785ed627ca4b5059f26fac7ba931aa75dcc51fad6e4a92cce1e5bb7bc5f64d748ac6720e2c05aa850f467c73f25383c1d9b16f271e02b99541c179e80a4b9ce6077ad9e2d15bec5e7ac750a03d72cf4ce737abd0a1d559cdd7973783)
(pk 9 35 0xe9d4e6d75d068a814fbc8c9332dea40f59a5c13206ea8e43579756fff86b8ce3eb78bb0137c94cb961603e14e9ebd2e1af2cc52a14fd2e8150a070cc5b4aaceaf9b2cd5d802c0cb4c83ab637ae8ff81c5e87ace0d0a970d75babd2b999767d1781e2759a646f5d14db8745b36c78a6a88180f0170b37c0ab4b127b72be9364b6f178e2050e3157289c5274192f90d75502954109e7b961d554ab96bc9b04d6caf4b8520d77d62ed30bcdb149bab07ad8cb3d6a37b9b57a1d49be81e77c139aba02c79cf6eb436a685aaf49358e74e567367ca60507b82ad995cb36625592678ed1081c629e92d64d18a51cef420ccf1af8af5bac13a8faa79989cc94425642d8e0b2bc31728ec192af51501e7a32a68ac0b5a042bac480aee0c94834c5b3b58ecf8963c2babd31405f3afb09f16c1deb961363b0556cfa2a4abd28c5667b7850ad474b8a75990d06e46974d8bc9eadba4baaf55fa6e2ac8e9b5b8619))))))
(br 87
(br 62
(br 106
(br 184
(pk 8 20 0x40cfb206ca3ffaba4ae108b96a2f2abb5cecff20611657acd19d5c8ffee08a06e6cf94dee656f1efa3fa7f72539da33ba4da0505fae07b3e526f1595d04099f0e7eb6f46aa59dccca33a0f3e8bbae0bab9674cf2926aee65775691cb7884db775eea6ed2b81ecfbec08d084fbea978c394b1594a163921224bf702be9895de092dfc38e38a1cd0aeba29174bdc40c694dbc7d8ae9f19155cf70d37710a16ba3fe7c0790b15755b8bc752e936fefae9069fd0bee9372b5c206cb0f83)
(br 113
(pk 7 19 0x6eb3d4533a7f02961a5af360d33b3b0bb1212e26d46fe13994d56f70053b04ba730fd5bdd0c9bc701e6a7ff141afe457be70a7021737ca83d28fbd56853cc8066f5aee9c34953619d34fe63f0e7c19c9f4d567b42b1c2ee17b9ff14f14ffd7)
(br 151
(pk 5 16 0x41238d5694c805495b6f3cdca37cd9fc0f450b994329fe9a291c94ae95222b)
(br 120
(pk 6 16 0x68c673fecf94fae03e2a6c050639ddddf5e6d145d993afce26d3258bb90667252ce5e4ed6a314b1c8d57c81f580ff721ecf89993ed1b3fcf6832e944ff81e8b)
(br 140
(pk 6 14 0x24021b0fbb3f81c6d0283f5804e7b840753159fcc73e3d08bcfb3a7294c8a09ec6abaa64ba857ac1e2efd71496857d416f10deb7753235b7)
(br 217
(pk 8 24 0x359f619881e37aea163908e07bc6ff09cf2f9ebb5e9c1ea7c83887e992d34add58ac19c098ba587c1aced529db80438a3c13465501eaacebd6d1a17ce7af12cff29f4e1d5ec892dde37910f58cd0d753bc7f86f23694f92d60976f6aa19db7abeb88e18fac73c9d8f40e44f5dab3ee137ca803cf40ebb09d04a40a0939b94df53fc88094d8c529bd63a987c0aabae8a0d1227ae45ca110792e4cba489f5a18de45bd92cd42b7994e545ccfad4cfb793504ff90f1c574bb22b70adf42e229910ce275c169846549717ba010f5d213da40f5d4c3f9f2062b11038e629348b6e2eccbae952f1eb37b92386815369528c9a6d3cd046757502add05c28b55f59f853ea59de498bba705f0c8ea50b25159340f2ecbaab109da3d8ac9a050b03c6a14f3f7)
(pk 9 32 0xab2ec3c9db3b1a115989d576aeee77d885048396f759c4b394e5b4cc8d67d056ee93113605fccf9c8acc4cfbfa599c4ffbe8c49ba7d44b3310f1a044281821e43dc8d3afadf6932d7e72ab999f68ed4c5ee68c219b49b9d895aad77f33e2ee4583775f81811d448099c1e19fd18d39d48841b2c0fe109bcf81ef503dd2a80ad4bc72e15ba088ad77d98b0c33b9b3fc1b99aa81fd7154898ca9a3114a93e624de7cf410b9b1581398d3cca76e825d428931ba3314ab7802271bdec23672764ce7c220f0b881fa37d6c3d0d4fad4709eebab575e6d9f03d0c019903a39072bde5a9031cfba4c8b891c890c43e469be759c2f7fc6f4f90605f626a656ba0a6cdf9f4a81a9bcf93117bbc0332e46f727dbad0aeb9225d7b54a9e9559f7f674b57ac8685acee53cdf55472fe8237f491cc629eb08f391c93339e6ee8bdd7253e93bb3a549f1ea047fd9d04a655b159eb5d42ace475b88aad546f959b17)))))))
(br 108
(br 121
(pk 9 29 0x3580f2a9ffeb330cc0a6074d56e737dbad87c0a738bb332939194bb3298650a07108148e4a3b311cf54f436096a99ec723da44785b53286265b534e553578956ac320dd98ff32c653211958e9672567231cb281556b3fbb6550d86699108147f35e51cad4ca5e429945e0510a5ec3ec7591acd777108ac6ae494c319f584221664365eb34232915aed56a76e2ce994c67ff064558320d8d9a592ad45e95239cd04b918a925f29669d8b3a6c72764a2f0d827ff06cf55c73159a7250cc36356da16e529314b397fede5d8a767063d29c0a376da584e0ca59c43620dcfd629dc9eb598e78ec1386d3b0641b0c9818eae57349ebb3b4a29766c61d8367a1ea760ecbcfae52893dcd7227627b3906158c9cb782b7b08ca2070f53c9d84ee565019a23ffc4edeb37995ff94eab454ae76b12078652c1)
(pk 9 32 0x30df4fff3e194bc66b288a7fff1b123536a669aca36968cc6861ebd8f70aad955f5ff901b6d2cacf7472aab9cacd2a8b85e6f291bf0d4d76353b4afd2412bf28527daae46e9c3b0ca148066fb84d78c2eb3599b94e5d247f1064ced28ace7ffd5b0bbccf10673e4cbf2174e285aaeccde2f42ad7e82f0b4271fa836eb39ba4de6d74e1d9668c95419fa2e0671b58d3aac5eaaf32b33e0c95848f676a3adb6c3288bd75625562b19dd76e21db940ec5c87c806c3f0b36cb057b88d5c8f6cf856e442e541abbf8577f05021c62bfa42d8f0f1c42fd4cd08ff41d0b6666d78929f7ff358acbaa6e52cef359a05639cba5347d9642e1db85e3d2ea0c8e7695c1243e6d63acd7fe6b4abc4e6a6b767cde828526949e6c41ef3b823529d334725610d9a37f0803d30b56c9a6383c83a6b531d74ab56853a51d3217b59d235170ab2d89acf4c7c6557f0960b1c866b31799b87f7d399b4ac2bb703d2c3762c71e91c2b4d65))
(br 116
(br 105
(pk 8 30 0x333f557730f8d90e4dcbce9ea9f10bf5050ffebdd311594bc0c2993149deeb2355aeab7735cd51099d4549b08e1f7baac4297c64191ff22e4d2faaf9c7210b79a836024f96a9301139672faadcde50a31db33551fe6c6a5bfb99e528563fd116930783df818d2cfa4c3efe07ab80f57c871013793bdb55837f5efeb0aedb87f08ae2b10b1d56678ceaf97bfd822d3c64197b25314be6750b61f2b8dc4f8d94e31667b72be9758e793b553a94e6f06c09fd1533a078e65f6370bec87a52b978fa0ee537977265da8a64ba13c655ce7ab4289d90f4995c73c42e1b5379546f8781c42cf558dfee36017b8ce8783ce914f6a6f252f0058e33d26d0a15fd776b51badcfe1ee35d41d44e0dc28ec1b2f2d50a03667db19cd5927efd7)
(pk 9 33 0x52c3e293dfb926bae942dca63db87b528e0bb5b15c98886b95ffba52ac7fa012f2555b6cf3428dc13feae759a4c1a72b42e9bcc37118526c0987d0b32e43e9a69a146472941a50df5745d2f0bfdc22020d2b577f1750a1142e302844bcaee93fa6d5b3cc721b85ba70895928ae4a9b748cca6850fe6b0133ca329c9f4cbb8c7ab74d92ba464854763b1076c322d64607bd66e357269dc22cd2202799ed8e7a6ddd407ee2ffce6e510fec0491628588679876932b0d39e66ea7089784c9bb9679560a11192654d495b558aedc17e3f484329d4fb9d70386c5e52cec197f7b99e85e31b76aab4a3930fa942b3b33dee7f632502ba55cb350a879ec95ea42cdb91b84f3029ca9bc70376b0b1a7193efb84549ca04376d80b96ac5209028669942929fd5c192b3af4c6d5))
(br 120
(pk 8 29 0x55634da58ce8ab8473c967a825d428bca76a1e8db1d2a7dacc727a04c3149dcfacc6991873f7e26330fbfa6dddc6770a4ce7f23f813cb4ab1d0526e794a60f0231aba808d5ff8acfec68aa54458d5e2834da54648e7ae083505caa46fa0f08dc6593634f4473ff7e7c220d39f5aea5d4aa14f37491dde097354de2b346affd04e6e11ec3c79e12e4234da54dab5cef5239f157cfacbae699f08c64567306718a759d662f0da6d755a8acba02b5d34220961b1f4630d8c65cab51786d0f393d08a53d61b962e98f2fa4ef5aa3843192392ffe395539b3efec4e683dc730fe1a1445559fe07cb77a5404fe39ae4fe4ec3e58f4ce63103dd2732764a470163bbc37c4b3eee61e370f5c15e3f7)
(br 104
(pk 9 33 0x7a05567dffd66995320d50f62a20b7f81ba7789cfc219e67609753267313671673d7fc1e8d9ac05ffacdce753e948d51570900c5effdcf0620c1c286741473ea148e9a33c256f299c0d77f438199cfa2723aad36999d630eacb1ecaa9a1c5e68a89b0a019b09e9f2b14d00fff4a8c833664327cf312309d0a59d57adc2a666faacc4ca9bd33f47b338670be6529ce0306159bc97ff25b90674ad275594c6c4c632fd2eaada32ce2ae17ac5e8534e6e1eeaf295b178290a27d59f6a9ca0c6765866b34dd74ee9398cd838d5a99ff59ac3e2b1b86dca79a99a0ca69f70b9c19723cfd60526d3e45e4a856b7f009ecc5ffb9f1d6e3f9bc4a80ac8c3daa07a992bc38c6e41238dc4627eb617c5485e3fd59a11c7652c77b43deb3974b94c40a65ef0567adfcdb65fb0ecd63aa2a878ca05261b21465d23d23827b3a4c8cf16e8bbd38e1eb2a659fe199b26c9aaaa437e10647031eb851502977e81b6750f49b783dfb63934c36b31f9d0c9a778b84a48eab6b8fb8e4773a9aaf463d6b5239acdfb66533d5603ca26fd6b343384867fb1ae4c04094fbe8f3d19f5bdc8d)
(pk 8 28 0x1a1bbdcd685b9a69d0f06a3202eb8be6c0a934b7fe01620792eabbc7a474110fcd94dbd9d987e64f5ef085a779d0679aaa0c849d3c3c93dd655950de6bab3506614852f7f1ea087a3fb7aaa0dcd41428bd6a55db955946ff58decf964443c569b5d459c9a8adcc5862196357fee917a0994f34a825df8e24c221a4f94ae8c0a55889b974f5ef4d9370a159784f95fbb0c05014d92acb55fd8e82078f7eb9708452d863741d9ba6c4db1435356c445a13cfea65ff833f6ef70aac37192a4a192eb98527111e9bd8e4c8cd6c3e097d72737344f31c6471abff5bbdc5ee90a3c6e17dab6471141455a31abd5eec75517ba77ad0fef78a9))))))
(br 86
(br 172
(br 48
(pk 8 25 0x166aa533993b08bb4fe1a5a55ce9fdd692d2fa54c557eb1695b64ad9bee73fe2d92aed667f13eb393b16cb3ee9659d592beb3f95e5f2cdda038d4c27276217d59255a1a2b16d5ba417f71b8aefe2bb3c592b2503c231161aac2e290bad3f988b4ff0a02456cf1923044275abaa550aef2cdfd94171b1da027a12fd916c0fbd6b33b4050b8c763f95e5c851dd85738ec04e5764facd7a3fad10d5c23de594a93e437d1c423a65335acbd6b359ca65b167a66beea9c7f0441eb59438929ccb977cbb63bd6a986c9786e9297ad8cae970ee08b253869c8f68ee4e835bbd659c6e14caef2f)
(pk 8 27 0x1648e831ed9e76968128b9a4342ab67fce48b27c2e4ed2fa9c29c099e97dcd392d83a632b0db6cc6ed2916f8402ca1d8e6cc4af0fe57a03deb5998b0dd2f73f8dcde1db121b5e8f577a318c9576095a6f08c9ec3295aee974e70f7876bd823d75a15992aec0506ae9705917facec3a52721a36bd1576d572e9663f731c120e8cf59fd648e3d5ea5ab9a306d33fbbaccc6716cca3d37acade7384e106c5fd61d9bd66fcbbca4ae2b394bb9cbc4a8b9289436f76f3f874a48e1a96b5c6fd19ea7a77de8c0636e4ba8df67ab92ff20da76293fdff625dd276b38691b3fbf29f33fc2273a3651e06f503dc22e3b02ec65c1f))
(br 182
(pk 9 33 0x1a11734cecf8240ef583cc7ef7d0cedea7f86f29e9f3b1bf84e63be9aaf460de918d916e1d313a776bff33ac4917d68dc2e99500e35c2c4bba95f75a370ce651bacce6e137b46fefc84464114281d4dcae92977ad0d3285ddf93137a556bb466b1b8659f3d0d819c099e0199cf9d3b79741935f745b8933f66268d9cc19d9d0cd9036b32f966b424bf892d33a5d4af08e767d2b2f9cede65f2c725f27e998df67eb0c33fee2806992cb79321b372d7a662217537032a3fffe206190dd986fe6ad3ff27cd4638e3796b98fe4d297d6388066a2295f596556028f693ff37fe47385c62d2c72599ff4d55de44ba857badbd0ff9f971be2a19feb019c613843e06354033b436d18f57a6e31d6ccf9c8eb2cf8b9867a7c372a1af29ee7786488694a5b91c38d3297593fa5f39acf9a0147571bc40d673b5cac48d2c72d1e815b8c4b93b956c37eb2ba2a42f08cf814700fe566652f08e2d6f16cabd62fc62d1d39028215a2de9c2ee67acd6ba2a19226337b3ef1618ace619522aacdc2b6599f1b7e4ef5700447d200e7c7afcbbdc26f37154c5f94540ef58652a2b1b91654bc1)
(br 192
(pk 9 31 0x12fd6cff6667b113fec30ec0a02f0374eb32931e7c21e33389f03ee5a34b80972ae63821ebaa443affddd29316665739b3f7a6310a5b0dff8752e52bd2b889e87dc6ada5dff81422a7b68659fc95ca6e4f7cef702bfacfacb1d34c8e062db9c7a8502b1c9a8213af5ee577983dcfac9efeb4beffd2e5e36d6e7368e9995dc2bb67ca5d7a173fac98cdcaeee75b8ddb64ee64c3e375d1fce1e72b96cc6b2173faf46e9f31d5904aead935642ef3259ffdc4f132e51277e4c4e781276375bbdce52eb2ad9342e2b912f4a09f376daad4d32e161bff3d0b86f652e7259f50eaf40ab772a1652635322857b8bdbcc63d319fea8843a529763b94ae22bd31ef15c3933abe43e49fcf81f77535df90ed2e2b82b7237cfa5f38afeae139debb204ef30cf546efa95dc2c37b8b857f585dcc97c9f709cc443a97729a76f384b5dbd64f4a42f4295f18d)
(br 92
(pk 8 27 0x113cc2354ed26a0d323bff039f534aa44376f0bac45dcfaad296ba55ac438c63d2c733e6f618d0deddee0d3791c3282355b8840a22c7ef05e5c3a0bb9e5835ffb12e574bdc429735bba2f114b31521da06f4cfb298c6e38d9d4b1a86833b3affc5c29d9d7fe454be4027fc8e2f67c9da93b9185122b76567f82c8eed3eb39da2f1774aaad9fd19bd32b496c3570038bd4ea6524d63ad1777237aa2ab5cae950c9b42cf13c323b4b804ce137effe2efe4376fb205c4895affdde37bb55b195c4fd92ef3e522129a16de2fe72e82ed617d9c1acb2f88231a1f4eb1127fd108d29556d8e866505c691c6ff716cb06d595c40e14ba8b)
(pk 9 30 0xfb76c0c0c8eeec8d8963a2ae1206cfb714b9cb9a6f16c3bced7be33bd69c8f734d50297cdb2d25828a8ff9ac5cd185c0ec7428b667a0bf297c3b4bacb3f893cc0fb86bb9dec68e31aa9379d661703c7f85d35e8fe7ac5d65a3960379e44ad06b96ac174a81e354b988b256c33784eef1b814c5e6422e2eeae8c4ed21c29efc9cf5ac85ece3d72e099c0ac699d2e527686f9f5ea0aadac5dfadcef773411e77ac7b7f0ce2f4c798d149f1ccff273d5745b04cfb1dac04f77ebb39670ae40bddbc0ced2066f7aa0ac9cb9a5a8a8b7f4072062dab6e693d3e5d81c9f1cf7e4ba854551c1735e25160fe855345974decfbbc5a34ce0d79b1202ca639ce7999f1a674293e6b1e7dd2eb12b3128b9ebfafc8091ca401cf85c567693e7fd890e9482feb42aecb2f5fd59e3454e7e118e8d7a0ff9faa625d295eb29cf07c4459decf8ad8ddd4549405c2bdf101e32052394a5ab8b22cd9d2e4a1ac30ec5d55059f06949699c630a735dcb32f84d97fd60140c5de15983595ce966f2f)))))
(br 38
(br 182
(br 190
(pk 6 19 0x5e80a546aae5cce95c8fe21f24faf5a34573e2ef7726cba82f75e88b183c82de963d14eceebaac048ee73787fad13eb301b7)
(br 141
(pk 7 24 0x78a2a02554c50a5d25f378ae6111d27dde0dc5e8aacf1bbdcb9f257ba78dae29c51b84f2e775cc9536858adf4a251b465d74ecfb84056bbdbc7b624a2f3aef0df18d8b72207aa93eeba16e5288750af0368cc4215aef7267c1bc6a4212ce296cb33e6f3bc13b78274e6b43645471a8de6e37b93d0dc272ea98461b1bcf56bf486245c297666ef1eb3e52c62b57)
(pk 9 35 0x2cf2e3ff3b3303e214bfc207b1239f75caf139428ff67f83fef4cfa85152cb7733eca5d0b73e7f5955f594dbc85b3b48e75a7f0b5fd556e62f1f580ff725f6f74b3e370b4fe4702add2c6f69b3143879dcabd3784365152ebd673b959da6448e659cdf6654078dcff92acc9a85b3e4762401feb8a109ee2387d4c9f1cf67cb1cf64d6244d1395b21bcf7352ef75d5225898510dff33eba84eca09d77671cb56ef7358eb384e235a39a557bddb485dd03117c48eb5cdff9101b3e3601a37910893fee1bb55973d4cd676377da4ddd0ad1ad7e554ba085bc75451b67c22ca7a2d5929cba591d70a8a975a55c27ad3e1ade966a7cd1e8b73e2cfeb7e52ee15eb3eeeae9151c59c4251278464f8adce7fc234fd65d6243697294b1eacdcab812e923a29fc8a45cd7b9e2ffd8eb5d157ac9f23e308568ffcaf657a22b71a9c969e9bc0804039f4b618ac42f119c44fe3f26f147febb4665103e12b8bab4fa1a22b5c42572df587f10b3feb4572229b9c968b409bbb78f13739b32f)))
(br 98
(br 172
(pk 8 25 0x559774c42b4a63aad78a5433554f8a6de2729dabf9577a5ba91e86c4f86c498ff16d5de98eaab172ed26950dad52fdcf04fd22cdfd715d42cc1e971ead0d4a87b556a1b23f7bd639c48eeca76a1b1580a4d5cb55301fab8a27c5b00fd9c5b1d4de37bb0dc28a285555a84698cfeb4d842de1db125df3806cc5b25ed49b857f298979baa5bb88377fba86e6fb77492ae9550ce0f5ab1c348fde111b073eacab4c9a29e1404ffacc3ab7ba48e4b14b57ad6703eae2deacf5ef2baea85638ace637bd0096807d355250ecde448e2b26ba5f436b71b85c7f85624529b17295c34b4a377ba4949a9b42994f76c452ceb48a4c229f16d5a162b5a94ba48e37820b67f22370b715d2521a4ae693b9d26ef2f)
(br 192
(pk 8 23 0x1764c270a7d3b659d6c9eaee4cf3bd6827b05d29b90fd54b15b33499170cc496de41fabd0e907ff18967569a1488e9ccd055c93259178a91d3a9f718f54de4affdd2823521f028d21d2bbcc935ab95d2f1292b8e79786f9f126de72cd83b2b74e1b88b7c8afd586b349352cecf30ad5cc397788243c5646f0361e3b685334f31dacd4290deb2b9293ecef3e730f59ffa34dc4cf889ef)
(pk 9 31 0x14e5f0ff2da093e0150bf3cec4ace9542975a336d6715eccf30be52beb0a4f662db9c9481b6d89bb1759f40c89033f891489e68e7ea5dda94c1f2d1eb2ab53fa2b9d664a17c8681d8b96beb3fe1a4a82ef73cbe5ebd05fe2e76512effee6f4b2d4ca4f7feab5db9c2354b5e939d3e79915686f4ca5ee288d16f78455ce755884ba91273cba14ca50b78224293a7ed282f537a54f6508bd6a57027a264f5564f91c94f61fecf9fd66bd7bbbd2d05765d133089179a352b73280c98c70ec04ceda10cf7a40d9fe2d4997473ca163b46f5e76f13c73e2daa0b8762f9703b1133c505e05564219c5a44c554ca8af1730bdcecfaac33ada7f96e7f4523c290a032a0132b1295554527ca12ef9ddee93d1152cbd757aed47b3d6456f67c0b9a5dda8063ac9b1fe5ae9cbff87f5d512aeea2e82f2fa443110ba5b1069e83d67c6a68deab6e08568b7d5e2aa974ab3fde26dfe176c55f54b9cd2a62e6bc40f8bd0ab52e94b3ee98275)))
(br 230
(br 140
(pk 6 18 0x75451e916587521709ccf322c10afae52bb0d7a837ad34c88ea96aa8a853fbd6e9d32b4538a85f11fc357496eba2a650a5d3178ad6f47fef)
(pk 9 33 0x678bc8a4dc2d1a6dd25d6eb379eb8c5c56521f2f77781b175d94e8555bddcf646f8a0da84ebacbbdc2f53783c319138addd25d70bbdee993afdd3770f7d526836a05d8d0c45eed18aca505267ab7a7c82aa977bb858f6b843ebbf967d60b9e61f2ef3137de80ab2c659cf42e7f5a0218a7b6a93114762dcf6d5c25ebb1176d2fa0a4cde3663b5c37fa81e8a9305f75de96aae5b86dee57b203f3b3f80e5d7aad2f5145feb042eee2e0ee2a095ce1627d65a0efa755bd57607af6ce590395cb5f949bd67bad6f53f2c1d96a1dba5eeef59c6ca7555aeb2f53349cbcb3eb952c8c717d66382ccc5e03df933a3b1cd4a4c9f4bf882e9924d041d9f506a87cbff0e83b973d5ae4b62e9c6d8baacf341314537de8d86f8b2a74e1df8907ae75d692ec86eba1ba0f4926c7ee2afaefe5545229756ac6e4704b7d60ed2e5e941d2d6187cba75ae212065a4e6f6e2b2d18dc56cb8ac87c5a0a29b95676256876b2e62d0eadf260f6c9b8b565fc5a114dac968b96938dd860cd3faa8ae5957c4f52d17a91d75ab38cf13aeb7d65978b1a58f55c6897ce9359c9e73979ec0e68d6741633fe40d2a574b81e8a19ec942eedd83b5d47))
(br 242
(pk 9 31 0x70817799356eef3f8880fd3d4379fcab2dce78cda1b97e8ce4577a9fe798ce4207805deb45bdddb33feb3842e5e3d5176ce1ab2a6035aa6d2fbf21b3feeea15eef5eb8fef59cca45b6e5542add64bceb8bfdc9a0baad664d5bb712d2b16b105fa48a1dacc88a46cf5c325f708e11767cbd2275960adfde63faa8ad7ac34b18bcd14dece077bac52b2221ba1fd75ddecf086965a44a5e2ef67d6b04276b32f4a8258637286285c67708fb15d7111331a40f228bfadd388bf467158dec9f5bbd9ce6b52eb5ae6f33e33ff62ac9cd0dea5a4b67cfb64fa425ae11cc3b4aee2f53845ccfda9d467d66dc46ab54b7afd0b9d75ae14fe30855c2adaeeb3167d225672b8846302f55d1ebaa449f3ccaa7f01ab75dee2f319bc4608056a50a2b45db2a6b4809e6572cdd75aec065080ad5150efac6e0ba2a1d05dffc45a0e78964ea97520cec4957d76433d91ad761b46e1378d8e78c33cb38457708d202c3f1630f95aed19cf2e6f04e9496a2b9f1a0b6ba5931e7ca1778685cf152bd2d1496fa810f6baa27745eb3af4bae6b130a2bb6d7541637ab3e5beebb52545e970747)
(br 106
(pk 6 15 0x1eb4be8f75942b30d6f42e215967ce723928cbdd55bae2f3d17675990cf97a76bb5d3ae70cb99cae75c5b85)
(br 100
(pk 1 0 0x17)
(br 78
(pk 4 8 0x18996339943a9b3f81e2b)
(br 105
(pk 7 29 0x674f46f1bb0c561d037b73d221a59aaee8096a5e7aaa6eb5126f618ace746699c8597dc2b21b6d0867b390eb1716efa7b04fe4d988a3f46ac3269ff196a1bb316b2ffac3388edc46e7495adf1d4ff593798fe9ff3e16b15862b227f0d650f4367f6eb0bc98ec20ba5bc44761a9b7bb1d543deee213fdae57)
(br 74
(pk 9 30 0x1881be333bdd70b9c75250dd3d23f56ee97bbbcc6fe638a59da37092908b3f52e39ee71581cde8a1d5a978148aeeb9c7577ad56704378dbd6b317bc47573b84fed18ceb745cf99f1a32e8b87b9ffa056eb9305ef03cf8562e49b988b18d0bd6a02e7284c60e9341471559f1a40a029b42bf9e617c537a0b2ac9bc71734ea97c0295bac6a67cade222ebaccfe1d0886cb84bdd17135de4f5aec77fee14aa4c3444de1d4bb3c1aaa1d53779fd8d677983f8aeade69b49f381b9f3f8288459febae0559ad5ce59de693620b9e714cfbc494ddfd60ae2989ce6f7ac8a7581566935a8eaef097ee7e080e28edb9d268e12e3d23b61d15b84a64d23e7c23265d1ffbdd73cc3d1a67dbd950eb017049fd365d430f71fd410e9ce5606c89cf9f58d9f1e3ce633abcd056ecf0b27bf444b32e0a18cb90932498175d2932b58a015a91529781a5e2203f7bdd5677f39e07265bc1471fc6e3d7791c8a45d737b2aeb)
(pk 7 25 0x2c988b8335b88dd8dd39fc87c6a5207a4cf37b868bacd9d9fc87c6a2bfa29f10e964af150f52966a915624ffacdcf9f33eb3566e72bbae62071aac8d861d113f94a5ed768c67fc7d62b99f970bf0965f435eb709fc14f10d65))))))))))
(br 54
(br 182
(br 100
(pk 5 25 0x5bb92ea149a6573b3ee15ad1b0d2dd2f77e4362b454327378988dc5b54f778c5)
(br 106
(pk 8 26 0x378ebb942acc51bc3746e6a9809361d7358e5426b180cab86641ab77341e4a93ed18bfff1428a8e75fba2ec9a55e33db46ef1323a668e0a4d75949c079ce6b9ce7e16d0bbb9f2555a12386885b42a7fb3b01b5c11c3eef02207eb42b1dee1acfb94987c8e746e13d76e01470277aeee8215d7ce70dae52722d3fcce19d26207cd77a5f126e4eac48bd2249f6e207dc27aedd648eeec3c21b3137cd1165)
(pk 9 29 0xe973f0b186e043af74a98baf65861b8e4733f8d0f75ccacccda1d68cc4a42f8ac30be9feb77bf8bff10f73e7cc4cad1f781a521d14b16762b27d8687bfff17696bbc5fc4f314994c46eb815ca377fee9284cab359ac315a1e7f731fc4f86a4deeef5ae1d15b0ff8b0d2d0f5b9cdbad15428c9267f4291dd768c7f9b7ba540f317794a2b9012e45e4f91cca19293abe43e5150287435267377a588f8c88509142bba51749ba2b3168d2dff93eb33287cb1865268ab8467cb975d0a653127d6bb1d3adc2cec3227c6ec742b0deb739cd2b8d75749151c3be267fbca50f820890a3596e50f56dde1a5d15b46cfbff297b90464fe8aa543e5c2c6de22915ac071a16079350a3731f888adcb2c5ca592f0a17feb37bc5721b88844bdeeebb781d8a19e97794c69661e7f21)))
(br 98
(br 172
(pk 8 29 0x7a9fc7f01f767fd6ac30d531fe4d6bc5f90ec5a214f84fd5ba55b1b9884e366b1bfd616ced8506dfdbd757891c3ac7676da4e1a849356ee91b82f0aef311dfeab4a6515bba5e7a4d2c6e654d85c1e2cc885dff1fdaf6c59d2e6e29ce73c50d03eef3293e59a498b9699409352963b3a01e5a125296ef78e765a9d6a844bc5bb793e2d62f578916abbdceb52910957a60914b390b4cb79682c06c49ac7549917485dce27cf793fcd3d6c7167090d83344fadf91876447fe924d9403df2a06b55fd1442b349a2b37967ab599a332c9aea855e91c378252c773)
(br 141
(pk 7 26 0xde457aeab0d56f5676d18ac3a09453aa545ade5100ffe447bef0ea961b9306f9637254bea64436c45a0f39dac0c91048dcf3316181f7a04a922a573e3d86ca24f0166467987432e774b75b7c8eacec9f63a4ca4c5de3d61b8a27f10465f73)
(br 106
(pk 7 21 0x12a1a858adcd4b068b9bc428a7f32a6dce33e34ea62353f8365817a99fd1af4ca8ae73786f739d45d0a671570f77adcffac8d9d807468aaa5d8db3b58927f93ad409eb7797ac8e55860bc9bd57a19dbcca4410f38bcb4a54df0eaa8ad76856eb8a6749302b753f70f5d7727d56441e043ce75599bccb4ff)
(pk 9 28 0x87a54b53781b559c3d146ab3b3b68cab2a752f16a96b728995eb3794917b86cd96a6d72a5f37bff0e86bce9084464e683d7a0bb102e952f03d7bea0cec522c77b8bd5a127fc4012b52e979d46adf3e2eb9d76a66fe9778e68252a6f8b66522fe731ad66852845b5d8ed5dacfeb7391dde5dffef5158867ac7fb508f377592f0f8a4f6700ae9cdcf82267093d69fe2deadbc8a19378b8abcff88270cd94968e55acd2da367d361a9f1fcb60d857fe089ef3a8443484485c112626e0574936a9e26a2b6e2ef67e549b048d434a9a5adcc52a789159d532bd5de737ff8fb6189fc246a52777bff379cde62e9762665d39c08bcea1d654206057acf8895a833f3d309f1759db8206456ab763974eaca0d6cdcc2e0632991b84498f9f291785c0f93e13a9b5c9812931564d0c0bc9a7c22675bcdb7305fdc172b69f357fe7a8f72d4927672a89f934a0d06b94ff9ad0f78a545c19da978e996f724c8de88522733792b1019ad556a6994cd1a3568d2fbd68533a549f5e9bf3e394a2bd35edacf14172ad677f2539bff63ba5eef31b))))
(br 50
(pk 8 32 0x12a3700ee58dacd63d5292d3cd8c5c1b77704ad7676675c3e064aa389751221f43f460da57d4964b1b0158ad71a9b4a58c8e1dd3fcb3157395dd2b9f21ee600adbd094c40ab5deb27f0efae63239fc3b31778471723e22b4b28d86b34458e43e052d3694bde1ee110ad7239c3ea9b33aebb181e0be8c2ff11c3b8e7d151e6e634255a1acfbb429cfa54f110874a72977a09348e9b03c34a4f8cc6aa441dc3c93f561a5ad75e8c83443c8ad65)
(pk 9 31 0x2231fc4fe5512b72383244eaaee6f7099f9575dda1f2730dbd42eb202e47413390be2cccc7362299cceac8dc2cec14f3385a31b2f965e2e616a0f8ea2e7fda3599679e4c1b6f06c74c619c058ad44a1eb2397ccf0d73bc0d9db95150c7933aabbacda34895d66f0cfc26eeb5f3e78a1e35a3ca88b8d2d66e712e7c3447e177895bc95b50bcb67cd6b5d8ee17899f551a5d31c106908156e0de97b8052a55de6f33978b56772c45ffa09031ab1da30ea2ae733ac7ea25c539c68051d2af543dda0d2fe22f74b0e9e29497548eef33e34f1dc497e1e219fc352e4d6b9bdea323b56ecf9752cf349ad763b850f77869c2fe730e9bdeaca01bb722b2359c17ba4dde7f630d447ff3ccf5b598ed7228e8684205b234f0f7ad3fc2f709cd8637779fc44ca59ecdeb3845c2f62824be606c37ad2d57ceb529a14b25eb54131598d8364197dbc1903eced8e5b9ee4ee15aac8de2ddc5c496e7abea78c98e5823bbac19e8523814888e599182b314639da2ab5dc22f5363ba5ee117f1cc68832dbc6d0d517228e9664ccaf5eb8ec7abb6f43ae5d21f32874054ff0d33acf84e813b0f6e2b5c039da5417bae13a95daf50bb75ad))))
(br 70
(br 98
(br 106
(pk 7 22 0x2cc5ea5f23a85e2808b6ab2bbc0de749f7a8ebbff4ff63994cefd6735a8443b69c1aac830259c2807956a1d435fc83574be1d4450d27ca5a2f9c6fab1bfdc8385116ae2b97a9cb31d50a6745c45a68a64594b537fac048d7ad6a079356e83d733833b79b52c971a8a2f0b9e885067f581e045eb23618f489df8e2b7bba43accc9f7fe9795)
(pk 9 29 0x9b6f26eacb3f3a35fac7f02789a957d77491deaffccf63a581e1bdcd963f8104f6e3fc28dcf30fef3a66d0a75bce92b956a2b788756eccc4a343b03eac5c67a9069fc96ce8365ced22c0ff70d4dfde37e8dddc3b206b37ac6f675e25e87be9cc12973c4121a4fd5b1ddea65207989130cff808a7d62b4b0b805d777824b57f1392ca468677305fdd5cd12f1650af2d4dde017f55c192c44059fe40c22aeffdf4b5378d08fabbc0b97fbaacf3399acf44b29dde19a6dff995ea85734de443a2b7d4b94b1cbaa61daae0837c11799deb0cf060bdfc7fe968fae378de3637b2333beee1b87445f4041e06c05caffdd7821bbf9f4d5d22ff11ffbe8048ed875d2a61b59d0766086feffc561d74cda98b897eded455942857234cd201bea991591bae19fa4f472bfab845496a967d7f15a5c3a079bfdc851fe9b1c9a82e91ebdde7146d83dd76764fb1de74c36663d7feaef53cc8279fd74875de05c25f52e65735eafef795))
(br 182
(pk 9 32 0x2cdcd3758efa0cd4afb9898dfdcacccab7fe02ccc8e9b266148ba4a60cd1a3107bbc4796592bf08aeef26caef102a5a911350ff15e23a78865ceed3c4bc522f3fcb92edcc622e97bbbc340a4fadd2e52de19c674572e59d5814ce6eeb3ad7b48ea91239b1acc579d0a456e6b7cff2cd5c2bb9e7645078dfb42a7fb46206b3f09c21a96ef55fac37d9bb4a64bc29031d4ed4cbbab768caee97bbbcdf2a4a8699d68c8ee6bba769bd2eba599bc45946f2f11c0ad13e7359bd6b30f2c92e6314dce70c95d15224ddca14b23994963572b9ca5de1a6247748142adc6eb386c5eab3d0d4622196db8b44e9b066a58d4891c2f11852147442b952c8d5b84626e635d08b18d92fa408fd73f13195914e76f1b91d151abbb8665c732ea5c8ea4970d80865ebef1cd0a523515b9a96c615f4ab83d5787c1)
(br 50
(pk 8 24 0x3f867dc5e178d72aad0ab77481e1d8ddb67d0d28ec4fe1d31a51a70cac8c34aeced8607a6cce8cf2c5c63a6f311e09eb7680eee8bdffb9c527974b0159ad0aea52aef3fb19ce73f08ea5d17ad0e988b7d6454c58c7602f50362ee177c3c0bf75c3e58a435c61d6eb252b8759633647f65214cf0d4db44aad2a1d7b8b59640d6bb3fd2a5e79a092f194203d6994170139d5d0a2f35ad7284274c6525a657377862961d17bd5862e0786ad767f903284dcc65aed3d)
(pk 9 37 0xa4ae0c863152dd77b8bca1228109d74b46ef2b9e8146e1d15869fc8b2e04e996cc455bb1b46351b9e9e69717833661777786ed0b85ea53ffc44b3d87917d6ed0563206da7117d3fc3c96ddcdeced334e663629b3181b67f48dd8cc658bbdce640d4ff19c6ac326a6c443e5153cdffb84d6ef3d19e02f1359fddea62b55b84f363e8c9637815363bddde6d39a1e40cf318e3079f73fc196743a13e58cb98e087aed2086d4de22b16f0482c5563a91d0a30fdb8dcd393c274caad0b2c8219a22f3b025b483e2412b37ccd912599dc1eb8c71dc21b9a85390d87d673ded87a059d87c824af9c70c90fbff359da0dc1369cde24a3553e9630add3ee311bd933b6f26cc44b8dfc4a653f8e839e956aa65a92ed8451c3d3a897a46af7973dd8cab4af38a3b06797009eb7585ce6aeee15a0dcf58c5e7f2ba1e631d95))))
(br 106
(pk 8 35 0x2bd3fcbad5b1c338d5d4a6fec31cea8a4e2e75d5d16c4808275980ace40c44853fcce4594aee6f508022253e2f18eaeabf580ff767fb959f50f93afe743ddc81f53fd6eab3f9eee6c755f5630bbce87c9eb6bac9d59f065d199c3fe7d6a04440fa9fe17592bc3cb51d58d9f25a06b26778433966ed68c6de143cca6f0f99703ab7e763394a16c71598a5b0d55dddeb1bc69fd8c6745cebab8252ed1ad5659f2bbbae45acbbbad59f6337dae1f3b428a41239f7bcce8adee7adb58c3a01e43e47d41773ff4bc0c7fe11dbb42c311f3e75c1f455937ca8e13b45b7745e02aee7fdce17239d796dc43566459957be742742079f4b116666383d9fe9706d977449d9f7039e769a545ab193b4b5d6b21a1759fae530219db723b29bc6a8a7a83)
(br 78
(br 82
(pk 5 23 0x43ef767468455d6b8d52afec3778ddc287af5058e9d68ab3324d49b58d640f)
(br 98
(pk 8 34 0x9b9b9b966779d33c1bcedbac5c3235829cda321f06fcec0a2e1968dc8e164b5728c7305cdecd2cd95591934b346b9b05c670c867cec652f7f2a9ff0ccecb345e4cb34aa67730bda372355b232d654ae442adbaf72b9940ae97f352d51c5dffcc3e962257c70feb239306b98fede376195dff95885aad5974ab2b723255da67bff5ba149a559b174bdd2f73685958ff46da55262e5732b46ffc1e0b986671586548b77bb75b94f6b30c81e6b59affdf64c56db2ac8de80efaefe59d9ac32bb337fe74a5a906f877a0ce2e0f01eca1d4641b5096b2a6ba7f837297d5bb46e97b92634a3284ccd56599fe322e76986ae7a7d0ba6c5e050d530c957558ebd32a65ff95c9ae97bbccb50ed54a11b94aea510c9466f7ac3b0421f59a45ff8679bef)
(pk 8 33 0x4b1646caa672f87bdc87c9cb10f964473dce79b1c764dca99d03c5dc2c6d190f9b51575c171d21a36b773baf2c440bfd0b577755a4d6e2f2caa81c3c761bf098fde31e1ef36182e32b35ff819aa111de310eb473d01ed525f483e477bacd1517bd4102f2c8e8a9b566b9a357fe82ef3fb1888655c2285a14f32bba4fe4d7fe82c703dd745536c6195e8e83b5e95994bd1e9fcaa45da1e90a0c8bbd6f7533cddeb73f875ffa5476de0d7d31c3dc63b57759ccf113ce8e8151568c324732a09bcaebd730748699ea6ffd2f9427b07c5e025d558355c322e3987033db28276f9d32a9)))
(br 74
(pk 9 33 0x6382eeb958bd36ef0106c890f95368c730f91177bbbd2e4a69d0b7fe43e7b55c2564f72a15d2139745e43effdeeef26b1c459e0bceb3ea1f9d8f38ab461bb798e0a0baa92b1137646aef1e88a387472928d9664d153faac17db53fc8e5940c446f67566eb9ddc37ce73e8d8f2c29ec90cde9b3cfd602e1b85c87eaaac6fdc7e91cf53adeb159fd150e86a5b3bc6110d2691ccf0102b1d2cbaca31a16de39f1a536b956ee90ea6d157ada3676b38148e654cd7fee115aabc5df0477d355bb4026f04a9ff565ca4d7fe6b3d7098e9fe0cd4bb4678aad54f1f034bbf98cc4cf02ceb7483d6f728bdc2b37387ad673f89378e34fa7d3465b1b3506b3d37fde69f6dc389bdd240334e0943dca05416398bffef31b4682c796206d1809df6e8e68c0db7f81b715ba5d6b91e542ad2affa30eadf9d9546ecb9f0dc99a945610589126a6c750eba49b1708c2c6ac770b9b2c37b2112f2ae314c8ffe23fb9d717b95b69b22c75218dd2af17f06e56ffcba850ea592afeca41254b8bd8dbc411b79c5)
(br 124
(pk 1 0 0x37)
(br 100
(pk 4 12 0x577e7c3a057fe2b11573cdee8a170f9)
(pk 9 27 0x3c0f3e18c6fe38fe74688b85a329068bb3b028f52c1d437e75bad2e2262e168ca40a960cf65a34b8f93ff3d4ac3ccf9659d0100a1e2b1f2eba541a878acc4ff2e2243c5c53a367619d4fbf2ccdd770b75c57eace06fe74cee7d94024b03cf49f112b928c67a1e99dc213a0db375c4f9d5c2346e058c5f643fdf906e8ccf8669295c3aacced7e4cf21bbae6b9d161d6bb90f1b149a967ae43e5487cb83697cecb20be74cf92f899f0373eed6512ecbd6d186dc2eba55e29b4132dbdae28b3e9575d6e17329ac7a16eb227f39e9ad2a10fcfa5ed73385cb5d161ead7aeb34eb9599ff1f3a655d6074719e03feadd36e95684aef7117236666d4b94b46478a2286b3fc9ff123a1e96e11e834fefaffd0419f1ca8ad8959199d26f9c830f31bc46bc24af81887df4da8a94bc0cfe6315a3229fdc2406e749b28ff2c2f01eee78a298cddde933c5953ad9d8148e87a59e25e788d1f20145570685e6e7dc665739ee7c6325f879d6bb95f925fae574545745408b4cd8a326a6ffcae7a4291caee04bccf8bc2f1b70c3ceb974cef1c5b2551794a141f32d366276942b5d6682236e0d167c7186f15056e2233d5c67c097444ae525e78c540e2d759378793feb83)))))))))))
(br 97
(br 135
(br 119
(pk 7 29 0xffce76b127fc0a43f593e3fc981d0f742a66b454a4f55775d2e4b56d65d74bcd92e1949be8eaf3067c40ed4ec9e8577f04a4cf5e38f40eb34a5f4f3059cede6e2574b5a3594baeb236e22bad1e975cc7aac876fb7f4b2daa149fc8b57596e26bc61018b673d2199ecdd6336a64ff9bc7a5a59525747)
(pk 9 36 0x1491dce126facd61f1a99e56d749e7b36907778c47924a054b8a4b36946d19cd3ad6ea6b4dd1cfe819c6977a63084a612d6b768c761a7d4e7937db1c4f29264991b299f7f4832f579a39374a924d759a307cf4eb909460d667c453c8c02eb81d4d686ad61a9d28e217d99c17f086a1c7c413a6d3d8a0f6dc42f58ce0713cd476950c8670765eebbc52bea22b6ade48a4a335aadb89b44ce6c45e72c8c45f422db0f88b52994711632239e8d38c96077acd6a6056ed9114b485e67d878c613e6577869d609591a8a3053d9b549d2c9d8e30d499c80c04a94706d2ab8570c9ed243a358ac77d3cd26f142cd6fb0edc878884d48e6d5986548a5565d59825866e8666df629739781cd60cd6e2b7493cdea730ecb65c4ca2adc860cd579293e51bd433fac0a7dad35a6d2a87d902de2972bd520d24952ef3a5bcb75dceaf3eb4e0bcd7d40b1171274eaf6b72358c90c9f1f61e1959a27e5e4c59b14fbe143cfb2d2e93aa175fb155e878d2e631297fb3efaeb527d55669cfc28a9359ab83226caee4e6f59a409fb15e1eb23178432e112faa42120e2e37f))
(br 105
(br 115
(pk 9 25 0x44a235ce7402e9fec1db78f5bdab8afeae1593a757a4e7c6c53ffece5b47b190772e6d86d1625f204946354543b40916b50b8edc285a5e2817fb43c32229b0130f9740ed4649241f2b8dd58f63d8f62e67aa5522e7c2ff403ee4ed774b322cfbeb9cca4f865664cf5c48e7409cf8f66a67c094687b852f8ea1a99dfa932bc767df4e4955859f7ea7db69bc7de1f24f7c9b58b5349c6a0edcea160251b85c8091901f0f87649c934e6e8f73621b0fbcffb55b846a559ca2aeebedcea160cfd1f635cbc5c2bd1632210db3e92858bc6a7d6d8a0b0e61e28836ae02ea83b458b869c0ae5bc57932a978e7d4059cf09561a8acb9f5b4ab3559064ae513919c36978bbac9913e37d5ebd155b819fd9a95fc285be851fb1d526fa8ae1ab3ed5f2e5d830e41dfd9ecdf5daeafa6542f6c45aa85bd65e69cfbf5228bdb455eda0ec8ce889662ebb5abd55cb32761449ed757d37ca35a8ea8a2fc582e2f6f13f26217ce8a85d265186c37fec764fad4de35709b56e8b2fd7)
(br 139
(pk 8 27 0x2f8a92519ead2bab6d8b6e2bd028858767a8aaf486c3fa878645c3d93124f41c8a0bb1369be6c289eaf526fac33705fec7d29cbeddea03b5d5a4da4320edd6a7acf865665bcd80ba75d9da075d5271cc745f59eb5980a5d157ab40b6db1729d66cf9a785b9ced21ad201926da483a6cb4c7934b9ce91dd71a0b83bebd5166721967e29349da5df69357166298e8786486bd02c3d0f58e664de1aa833150e8145c4517723d62ede5a8430b970436f89fc58bbd506475089dbaff620d8ad11cdf9f0d326164bc3d028eb36eb02c3a6d5575d061b0771643b739c3649bb1e8b602af217b65a97238d199c231709b9b48e020ddd9c2de432286cdff5ea2a9b82df6b57ac8aae7d93c2321ad58928b91cde999ad49c1)
(pk 9 36 0x25aa077aca72eac8756e9962ca330c8a4c8336db70e91043b722fbe9deae143c82323d2d67d64b2a322ef9189462e6e83acc93fd6c5825448b54ed1d45e05a0815a327d6a0bb8db6f2e8a8f4b5ea7207757d63689f570cabbe4889fe7914245add28c4f1d62d67ae1106e17cceab3ec591d764da3119824baf631076da197ab847a0921946b2cfaab165d9302e37208382476e1418f4f5ad7ab6d26ba8127eb8ec22363aa0c7a430baa96b3e092edb96f863cfab8bbd0893d5e0ec3315bcbd4987432456d572680a8be6417534a775dba0f937b68dd1731d9f0b8289a87f0999b2705cbc4ca6fd9d74c9126f120cc19b6bd83270b0f9ba87ad45db637327abeb00933998eaf3d2ee5c53c9973a47498d09ecf33345aa5a55f3cccebc357b6646ba8cf5162c3a4d37977e802b7d8b368d96989573e01c93bd99f0b8e99f04fda5c8e35415bbe9468b0b)))
(br 141
(br 120
(pk 6 18 0x6b14dd1ebff28c9f028f16319621d5e84f62e44f61e66314b899aeae90119d7af5da8e18b9f3a51c1d525a23d9)
(br 98
(pk 5 13 0x4df4f48eb86350485b993790c7363b6be97bff864f329)
(br 161
(pk 6 23 0xda8ac367c019445a1313728d266f1afe824dd6661ee3a1ebd3ead0b6e608fd48a323197291a532b7)
(br 101
(pk 4 9 0x1905fd33cdd3693ef53a4d4a331)
(pk 9 30 0x76cf39aea85880d0b2168a94e79322a18eb64dd10c53917149eccc4392bad529ceb14ca6cf21f4fd3a70c74b3d558986aaca3ed4c4a28a8d67fb64b22cda5ed755aa9a66a9648451656198db86718c50a78a95e6076e9ea875d23ade8fa83579cdea80d3aca34b828db9eb273fedf257829ed8661bccc3cfaf4c4cade1c4ebd9aabbb81f42dc2db36874a11eacc5fae84058c917d670c19f441f8c5592c8ec33ce29d1413fea9b8333ac7db219fb3c497d43506bf5867d4a73d9180b830167b15eb229b946f57d98908da1ba1754aa7af57fe38b6cffdf6321b9bb6686e4ac33512ceb0cf1a9479f626703205c5316f1f6cc21f59bc329379d06476629d651bd5f6e610bfbea33ba734e0978954c3ed6349b47affc9f67833d09eafb1aa2ab346774e69c12f1730ea75dee300a5bbda16c66e6ebe955e6519170dd2768dffa759b4c6c4692ddf5ff90ba569552a8a8162114c67b69bd8e19944136e193d989cf5e1684c49394c99c33894f6c6d4330cdcc33530f98a2a43e678146fbe461f3d86c6ae9ddddcc65370f47cbae6b2dab14731e928e757ea1e2dc76053746afb7a53f51cfec373ec506506d60927c7a6f2d3110e30e91)))))
(br 153
(br 121
(pk 8 40 0xfa17aa8798c2e87becdabd4eb4ded91c0a7222ce5646bd02c9293786d8a67db8f4553d1931e19171cb7395a25d0f7f25d6bc4cf68c326f3961944a58c6834ebd577404cf0dbc4d62143d8652fa3d3929e30cfa8b4a57a191bbe3638148e87adce4df2672fe83099921f37d260abae024f53374b57a8787f8e571371e9ca4b3fb454aa6a4ca7619e75906224ab2a10e8c9f5a928e7d52ec7029b432c31e99eae1d)
(pk 9 32 0x79966a9cce7e8b7fa1dc559a4ffd5d5d0a2a6f0168cba33a1e931aa65677c9646a315567f50f4cbc4a368cba022e62e6cab8d247d0943ce66d4dacd1a937f622df476425543c43ea5273accbabb6d9163cebd2676b3e879b536b2f5291e7f6932e16472b667598d2eb30645565eb175ce878bbd4a357a984584a9708e72e932567d555dfc6faa94dce2dab6709e2f37aa1efb7fb23f8fe9929d27b724b38c516da0d68975168d25e2a67d885fc7537a1e1db987fdb37944ae9711253593d1ea3fcbacb1f9d48ae42cce5a9e8eafa92299755077ae11755761d78bebf8b81db98a3ce94399bec6df2f553aa0f6aa7d8e4bbc58ea480c57cfb6cde362abf8fe2e923d00d33ee33d6b5a333ca252475a163d3ffa9bc162ba38458485d8ecfbae3d1fd7172341e67328d661d85c9305eaa9bd65ca4e417b34ebc537ce3fa599d65712abc3b36a2a994652733fe176339217f0291ccf638f53c798f471379cf2e4739398345cb2a57a6b4eb453f8c816cb91d0b516306548dc3))
(br 171
(br 98
(pk 4 6 0x1adfc6e79eaef515ca5466f)
(br 99
(pk 9 29 0x1f5fc320b11c63543d9990f9b40b8c9e6c5a4c76fb229e83bbd2ef3e6f9370646ecfbee5c6337201fa969b8abec9bad06f3cb4dd1b8459bae10ec7b8ebe41dd91ffff42de4ff3166a6f9c336a5fa408dfc150dcd5ffa5c7ae936b0c14fb0d22ec31e9687697116208ddbff42cdaf3d9f5d565d2620ee5f1c357fe6e3f41542dd2c6125e85c21acf1634b0de7913a34e237fe006c77ab333d82ae9fa5a574b832c4129a1755a6cfdb705c3b7d9edb89a7089bad6abdbbfa9757b3e6ebe91abcf7a96916c9d2da26b142c12b702a9c22733ec0cd9711011a8dcc4320525d77150f7f61844f4a711593ad5b93594c683450882c7adc46ab2e966605ebd146ac5bd49a3d370df3e1e75ec40a0b81633914dd9f0decbff18ebfa599999ab95e0b6908b2a167db76798b0ecbb79b85ea0524d0c440bbcce62305fe93c09027f84a1bff2782a69df4432b9a7b35fc799eb87d9e31c5e162d7dac83b87865f4d3a1687cffc231ec87d8b69690566422dc4233739c04b2670c8f5d7399655f18d)
(pk 9 35 0x1d3d1ac0d10edd06df27af58754cd9988532fbb26e59ffd860ea90c9da6222bd0459982a0cd7fe51e3ac84643e38b3ee95d532f3d7a4d57064c3ea4ed62cdefa9367d65fc0557579e6d7fe62955bd9598881b6921f1c5321d74bcf5e9352aae6f5a419fcb70e98884f586539a819d99bd545ffbcf2d599cd0b619b4c4372d386c82ff476abbff42cdb2ef59371d7a7f79845d285aeaf3c6a79add7a373790b7f69c7dc774c505cf12be2bfa4dd71e82f65eabd33c629ab3421354eb228d44037f26b3ebd7a9cc7a62d6798426e5afb8c0b8f436f3b23df38d6eb0f484f11e8cbae6dcabcf379cca57a8a6e83488591bcebd59a52db11fa3f86b4e0d1ebed680d97453d7d9a733df4dd3fc18e7972967d2a6f74efbc31fc7a3a1adfc164bf49462bc3274a8c7a1d3a70c22e65a16d4907ffc57d9ce341ac718e70ab3e5d08c0b0f45d2eeffc3d5238bcf6daea85ba4c53371c35d97db1df4de52769ccb57a0588fa8f36d827fa1a5ca72d618f58e6a4d22db8484bbfbcd8ebd229125d6946fb02c9ab706816326798e8a6ef565)))
(br 108
(pk 9 37 0xba05cd6e17fe3517ae9a5366d591989051cd945b0aeba36e9dd751b717f0b7bacfa3d74d91759e9700aba1d618b6e125371a7222eb0babacd61f2ccd86571b85d2ea3117427318fe92f91f582e02fe86a44cf2baf5d2971bd98baa116ec9c8337b20e26961954dc45b679f4e6fbb174d3bae33ebb8c6e65114bda8fe2eb2bae6f7088acb758ec2cd5d17a6c19add6dc4352efd7f1e9358679ba4cf3ffc61d1270931a39483d590ec19bd38e3f82e320cd6f959127749bdb8b7591d88d6aa0280af5c73c00cf66283049f6cd4db842dffe6b0f9aa0cc54788cab9d0d97f2acb809f15ea6d66a5cbb43e1d910b38ea9bc12517fe1d31679482f973ccd39bdb6c673128ba6400c9e12b7fa4fe225505874dc2f3cca4c43705e38f3c5b399ba2a6271c12b34da8587c875ff9fca27b293cd948f5e0f66eb21d368f4a4d39bc12c75e55657491d696e359aa6c04092f3703591b712d1e99e6f0ebcf7d2972077e285b850695591781587ca731b591d2e5ac733c7a6363bd6431468e723f8498db60487c97a47f621d3d8ca9a731ffeb712921)
(br 99
(br 189
(pk 9 32 0x1d7970fe3b174186ff653bc4ffb3e02bd2d25c2476b574e0efc40b43c7feec57f5a6443f658e5a04a1f9f369d7f51ff840468597f22eb70b39cbb176d8dcda53a16c715dcde2f52d2b405c2975e828fafecfac868fedbeb92a0427d99fd6395cb564c4e2835e9a47f37284da3481f6393eb30f97dcbbd4c506cfbd657015e82e447dbf88b1743c0b2bacdc285b3e837ac0468fead9c26e4b646c61f42c8061190c15475b9d5b7f4191676b3e3fb12b9694ebd05fd7751f73e577aaf41b0bc6089f45fd6377fe97678cf3ff05e912ee9110d7743dddd9a1e8b0ed2a021f5fecd06e7dd64cee2f55e8c8327d17c31f63532975d4a342c0a737a80a4b8d0bbf99e06cb9b82ffb2a06cb916f58dfc40edfdda4bc1ba417c60485ef417c303b78a5dc24f1a34b0c057adb39d3e67e7c730b8cb59ea996d8d62ebaa0d9f02d0b0c98fa564ae7a13e13fe207687d66f5cc3f072efe05881ad618f57ac765)
(pk 8 28 0x193e888246a4adc415637f35a5c764595deb7a8162b9eb6cdac65acf8d3bd5eb191abd39d34266a70b70b08b7f388fa864a6e25b7128a11b93d5b2d22d66ee8bc151d45bfb753e836bd7a94e4378889fd26b3069d4b5ebdd6195b832072d8105b02731eadc73976559c359ff9c49c6e57832c85d2e2d95c320532b3e266ccc4324c756539d2a0dfcb4e70b803b6170d90d99a490653d6c4ff3866cb49c4cc683dfa022d994806926b33c4434dc6662675b32889aced4195b538d232dd40a907752e29a3faea6fc91ce36945d50cfe717fedbb490625625fd0b3586919b7bb))
(pk 7 24 0x2d1bb76c815574d8d6c43adc55b077e8ae1d2d731a0e9a463ff89b0b2928f1d322896b2683708b6f1086ca1645a5cd6657d7f032ae5a1d398dd06fa47c67d3992e6931084658e65392c95fff1463a4d04ca835246a5274e306cb90d32cf2bc050b394a9cd7a526f4c98b19e863c190ec9f40b3e4a2d0994e57a6269d327fb7))))))))
(br 82
(br 113
(br 108
(pk 9 32 0x59a1918616c6e0c0e1fffd8e7b57ba56690f8c3591b03d3274d790fae21953825193447e8f5986db9e337685be82217fffcd638cfe742c058cc1033076cb2a32ed346f54112582b3562af493487d87d04f325664692e84d3aeaab67ca3368481a7ffe0fd531b8250b5d3e9dd2849e449b0a7fe30dff8bd66fd2eb201b2742c87d565d639da05805a0aeb6d08e7acbd657190f42483853683e1a260f4a151c5d55cd841b37ac3295065e642d908c1b91934a62bd4d87059fd3f459bf5eb6d42ca3187ca33da1693d2ba7d9b742009cf59b9d06c4929b48e9bffdd3900c221241ab2114c6439ad3c1fae8419af0d506b35ce2682c13542eab23a6cba6d522cd21ffa28d740bfd2eadcf2192a6cda4037f043e3386509cdd3a6cda07bd6355d8a6c9fd550ae1066fb8c9dd2043f7a5327988a17048e9241ffce9191e756097b9f432a4fee85d383541b1d669fc33f5d3ba1abbacf733d4c45bad04ab86c726e15ff9fcda3b08b1d543b2cdcebb6180a150632dd65720b27bd)
(br 120
(pk 6 21 0x1d204d5f5f3b0cce1d7db0db619ecd29b270d9a8e211e68c3e76dd78fbb5c68c4160f5fdc9aae67498705f6ef1119d4419ffc398d0c88bd5f6bd253d3ecf58d7f1fc5c4247)
(br 116
(pk 5 27 0x27d981f1963a16c34d8b6eb8bc1901af7ad87c3abb70fba90ff0da54cf137ea14957afb)
(br 135
(pk 5 14 0x3d7548e2159a3d61a1b9a4af58b6aa2123b847a32952a8d9fc0b)
(br 115
(pk 6 23 0x1df54d6026751534ec3312d75d3bd4627c848bdc21b2ec683356fb7ac1b0a77ca93294da9b)
(pk 9 29 0x1eb1ac65063d7d85dc6d29ab1df66b4c9ce8f59daa3586c7b6ba6d3aca241a93a7470f447418a3fa1a7b5217a95d08f4672cd02dc2e9c4a9ecf0464f83008c9d2a4bafff0436a804e713ed652db1baec36a9df8e08d4499f5d7a6f3e74e1fee6778a40abff27e7deb0e8f4653ace1208cbd7f4038667c23735d70121a8c7ff05eb0126cc8a46d32a833b44d528c64a2e10dc6d6b8a31a9ed87c9a62b5d4a6c8e8063e9cdeb114f29490d128cd5924dbffd74b30dfd650bbc4f9d4a2858f4e6eb8691e14533711acd43b75cc5a0fd61a85816cfaa42c34f4af731ad467ddae9d647290ca6c240923b3b0ecc9c4be42eed44b3fdd70d9d3ad767aacba85411b9ccd64bf91053e20dccf3beb358e79ce8e2e6b3ca56b926a37429d679d21f2919238f7758f586a32ffeaa75a6d8e53ea0dfd68593e5163a6dcd7428a91c332a3d69202e68d5ce1dfb266f42ef3686b1b1a252a795ebb16d8917dd433d31249ecf02468ff13deb9506cea19c6b8375c0807f3be84938f545d559ce6d1536c6e733d06773521e87a051c52737819ac0ffa4121641a902e17da2a63ff866c8e64133b1dd0948246e6d77aad1521))))))
(br 115
(br 121
(pk 9 30 0x3bdd76eb32b3b39b0fa2a85a4c940a35369df2ab5c8bf435861d00973b60db0c420937ccb252a391dcbbec978788692af2529170d58825de6425d705506b343374e41867bd2a1b4265c09bb03e6f8329f61b90e8339da1e21f62390525571785a5ca2ab81cf3333ae6b9575b81d6af9028766c3b7786c2862334cab1d7ab0655d2604d37d729515c2fd38ceb7c1985214bd0ff539c77464393b5b63baf5339e2f5ae39b305f2f2a15fceee9cc76b35349178d628322f59995153b0332e734aa7c1da841c99c332efa950252aca35f52cd146cf5327850e53eb3bb03b652555a15f52abb19ca45dc1d80985724fb3b295ae1a0b01366ae2cdb6e4326b0d8b36b92089933ae65e8409570eb80cb3520d93ee675f3b0d777a70cebbdcb0fa0dce0ed6690f0c8a6e6ea160ce03067d4bb1a1aa95ae09774088a27dbe4c405249943ac24a4e5b9e04f3b3b2ccb32edbeae9285730241619064ea45fae7d60677d6e500ddec35ae1d86be82495650265fec0c95c1607c659787d5)
(br 108
(pk 8 30 0x9204d5abe4abc3e733da15c2b5cca166b4e7bb5814863710a2b5b493918e566af91bd51ce7d24ebc1864703456acbb021cccacb46051d819722e0bb6e1442d6d94c4fff364b9b5ee51a48bc9306c334e4a0555329a9889237b75d4156dcf5aec3e49ab146806734549b43e49f73dc146585315d3a1af179b28cba43e0541b0fb94937dff82fc2b97c8d5bad66994c56b8e5d09959f556eb0ee5c1d8bb95465867feda4b0b1c8855c0b53)
(br 125
(pk 7 33 0x6b09ab06cda15d71a83a51aed5ec30e7e86ad9f2af85b422f724a359710b467db145413b285b052ad4d0f887c9b4997ef2ad5eadfac4bb2c3c147d797ab0ead706e7d2a852acea55811a957eb4cd7292fbacf60557d510b468aa1e6521f77b4e0ebbd4cc6162cd25cfa8efcfae8090280bd756c94cb5ea9c336650d7bc3af568d15fa24f9d7a92b3fc6a9b0d7a117)
(br 85
(pk 8 26 0x22ea876e14540b5ae1d108b5ea90b2e65455a319d192bd4635858b30b39ef7d9018f34c8e5964873ae4ab6473dc5f642cb67ac6461124064bacc9e461565ebd6e996d92eb21925d949d9665b3687452a37fe3585bed24d243e2486d90c8abeb73ee0cca8677bc0955f64c80c95708573ee4985be90d2a1d311710b7d4bc290aca04bfe57f390b1d65781203491ebc58c615cd77462ca4f8b64942bfe42d279c044e8a8055c0943f9f25cca4b85dc2af0d8be49ac5b1d4362f70f49c04ae2bfac0fb9454f5a5fedf4974ec3a15f44c2835420b8ec97b23ee5deb5901cf99f95386d75d06e8ccb8ba3ff2e850d869926e3c255eb833eb7255027aaad9346338d40432ae0c95c5c4bb95921066d7ab)
(pk 8 26 0x3d692e5329737def5b33fdd39a2713e92f5b4924277d5a486f50257f49cf5eeb1c80b3e5b25faf54361a6988692559772b75e558332759c0f99f3ea19a1f562ad9d4caeac48b63d77636e6bff73accca977241994dfcfd520d330f0cec2ccb4c492acffb9aacfa9bff32a1e2c7af39941a499add9871cfaddcd73a49c2365d810093f4ea81972e175fde4c653dc650f8ca837755e05b9a2d8936bacf9da37b96bd30da2aeb9240f78b377b92ce5d74ef3af2e5e157ebaa42f3ff63d60222f9ea90c7157757b9a43e5d7d20e4bd4832f7d866c8ab7bcb95725f405eb17)))))
(br 119
(pk 8 32 0x3390f0cf8f5586858d393cea39ee7252cd350f7fe42e4a6b99405335413877bcabf73e5da88d799887827ffca22127ba5865d9e8df1cd394f4cb5c05d5178e6bd0f33f2ea6a4a66b5d21756f51c875555c5742d256b86b17ad733cda43e63ee30a59eed5643e162a9cc2aac165df380e7d3234ff4aba64952dd6d19677daebd7d601993ef52ab7a99e3775d0a8e61f14d3333f5bec3b708ddf4d6858b8632e9b049ebaf28a9a64d3a16ab7306db6852650ad6af14a79755667d5dfd62eaadf49ef5a03193a7c42ffc4fa687842327f59b8c4a637abf642d0aaf0cc237d3104926ad0f7fe21289754dcc2f2b9e6f534e99491bb9dc23d42aac5cab77a151ec8b22e4fa98160ba987683933b4f32b92a490190f73ee0f5ffa98061f5524d3a6d32f55591)
(br 135
(pk 7 35 0x21fa5390d4d0b28dd0ba4daef73423498428e74f4e02d5006ca68432eb34aa9f22d9b0d0f167263d4beb4bd632a4350b9de8efb8e017ac5e4f45720436433d2ab3682f26aa3a41a857a4a769e65749)
(br 101
(pk 7 39 0xcee1f03eee816735db75aadd70d9279ea924e243e36cdbd657978dfa6fa0510954f48f15ca45b75e988758b49bd4a36397505d27380bd5ff85e7a07c6389d3c11c9a9937552433640917)
(br 83
(pk 8 37 0x9551c8e79a095ae73b3c0f00d7772198e60ad76f9e9c6a2b82cc41cc1aab37693872f58b683aa50b9c9a270a1ab76133ab30fed8862beb323779167c0aba9441769773141267a0a4d7a217da1e057d1ebbc8d314d5602b343b723fa13b162f4eb49a65257a4d55b70ab8a4d59bf50f91c62113170accd382480c6926aebff944d611b3556f5b6e7a66b0df687a4a75b3b238856f0b3cc3af528d0ae920d9)
(br 121
(pk 9 34 0x1eb414b85c7aae02c44685557dad739a3adcaf3cb89163d16c05ffa5ca2470daba68e695f487dea689ef10aa6bd577fec355c3e99299b94edd0b35aad360e9dda09eed4c9a7689c3372b65e34f0b20a14b49d0b279a9b73f33735411989c326989053cb37946a72cc9ebbb53455943dd185c87c42ea8f40b30321a65cd0f73372b991c3d0539c320921f33d66f5b1dcd532121427418b6b490f84619a9b9b6ebd00f8d404bd4d564eca1398942318815cd12716854d32419430a4204b0cc45a133c21851aa5fcf1660f4f558217209e90467e987c120086dcd82e5558d484afb3533b630f8e46ea9569ffe03d87c73ff85c7367abc8e3b65db6af942a2a43e0530f9badc6a016090af47b361a8cf0be1824099b218e52bbabd59a8a90f93b238147a21570e5062d8175532554abb10995ff8156e4793142bb11d)
(pk 9 32 0x53119364d59a42b2d51ab85065589aab6d88d32d626d32ac950aa643e9f14618467b313284f560974329560c5375eb22d5944ba5551a1602bce4924753ac939d86753fb779b8055525374bc3c37469c63064b3e556528d3ac87cab4d5685957361359614ba4b8ebd5de6e1869b8a6f8f6e39f1c869b0955f54af1d09d8e9d66ec3e97fe5326e2873cf4955605bd6879086e87bec87bcd0ae4643eac05e9269a74da5ce605bd41be3bd64d359a75bba4cb544262b3587f445255d42d2556f563ac8b88a5781f7086c76e274058343df6f3aced263d7ab3eef37bd19f417da4d25769927cba87af4a155bd58eb26eb74700ba56602c157013e7c0509d8d319214e74232ee493db8b944dad9cb5619f97339d4d1304c339d737ac0b8a6287d570b3b2e839dc3415b81754b7ccdd3bd4cf374a318c98850f49c71abff23af487df61d7d0b3a72e2e85b9))))))))
(br 86
(br 120
(pk 4 12 0xdd4761a586c32db1088b711a85d0f)
(br 114
(pk 8 27 0x5bfd4962d3619e3309d2d0d52dc46a3736874e7c4ac8cc60f008b8a4bc4da2a07a16b427c08bc1cb7624340e8540c332c9616c1f385f27383a6d2b2f8a120601d03837a9bd676252bc24cd11dbd36dc42e351b81ec4fe433968b62f774dae91bb1874dee142c5a052bd706be8d5ee371b09e8203ad0296459cf364dcbe1929c180536c4b952a92197ff35c338d8527912835ae072f01fc39f26e5ce71ce0e0f4be2f7e54be5d70bb8564652b7aa0b92250b3700db9b4eef4bdc03de7998bccc1b603276e1244e2481a6b8b65e63a0e988302b4df0f)
(pk 9 30 0x31c0a04fd242c890f1b62e04a142aecca832e89d97db9d223ea36c196428858d8669128596bb57aac42fc875a327c6862356f4c1b55c60d08ee95bc2d7a35557d96d1a573e21439e07aa1a05e343ce5c728a6c1b85807968553220d97bae4b654abd56e21b5cb749774ba1aa676b1633b0cf342b1d8d0433dae6519074370d0c92488ce82c5372e317d67f8169ae39ecfa5ea99ee682746ab74eb0ea14348eeb8bc9517108ec0f68d8e07c8b8c97536d62dc07fd5ea5d0f4a946f563874322ec33b4f35aea6c7ee633182c1b2d0f75dc21d5e98bdc456ea4a6b77d7aaf4458c9752de08db8e7b3fd0a825d578dd5662e9635a25b1c6e6317ad85875a37a836e7b5cb5ea8b58bae9b3ea0ca75ee54d92476473175ccb7a4903c88075b9994dd717bd4058db792cd496ebbf25d32a0c121b5501284de936e1bd7a879940aa79f346b405d55bb8445eaccd48fb9f42d6e9632238dd9f97ef)))
(br 62
(br 123
(pk 8 31 0x49eea5f481a15b602deba944132c03d0a1eccdffa08d46f3dca32c35d68fab71d4c97ea0195318c8ca72fa2f4d83c0deffa8d6babc52323487c6a2f4aa9a0a1ec403cb224baa26ca34547fe590f8338e3fe4cce7ccdeab5d4cdd5222e9048fff28327b27dca97c9fdd75d751793636aae143d5c33c04e5bd4c34a34aa08d58eaa3b148073bbdaf8d4d2ad180fd2d06b94db9ff71cb5d2e1e2943d89f46496ca4957cf85eb568975dee6f4a99efc9943602f5048761955b7)
(br 124
(pk 6 20 0x1b9756b853d35e6d7d06f1b6d049452fa17072095ff5a250f80f0a72d580435c28555ad1b4c40e465adce6a695)
(br 120
(pk 7 27 0x5c670dd2796ab2e8d23386c536aa60df5cb88d5ae7819abff429e682e9179b46351ba4198239ca8bc6a96c4f731625ffac8c42ba86dd7368bd05d2e4177bba5ff86d53dd54ed17ad7368d5ffa0de06474167d2e2863d355a0a5a2bafce314c8d8bc896ba9f0802a40f8bc44e70f)
(br 78
(pk 6 24 0x3a6d61e4b5222e9494b428bdcf6a5adbaeb54e44bfbd73ff39e61fc31878929c6519550fe129fb8645c87a89da6b)
(br 108
(pk 8 22 0x1550ac692833296ae463ca318581db196fa06eb6d437c331e93d92cd4b56b7fe18b1c7704c36d3a4077b428d4c4641925f4a92a8e7aa839f26b02507e887d0597ca9996a9d94c6d0a0d97a2a277d72d5f4facab7c7033ced19cd8e33acd0d87685bae5a924eeac434291c426d417ff8c624645ee57fe62a403b16eb5b93d1575d0a19c42924f57a2a85192178e5b2c88a49a43e4a3536a0ced3cce5252c52b55427ce3190efdc03987f0cdbbb4ca99464ca69750bf43b1aadcc4cb9f)
(pk 9 29 0x1ce4c9c8db0fdaa152245e4485c633ac62f75d48e51b7e50aeba7c6741e63026780761f398b5d946a4645cc6bb2533cc73ee90eb8ce8793eb3586e1251b489742078bc045ce4dc52f774a0c6a879866e7dcfdd4c76b98e1939b718c94f6d12193127bfffab5c6efcb334970a1e735b81dd7820d65aa5d1766da32d18f6a491b7d3feba9443b06f6a5a8424eb87c2ca34d93b19c9b5dbeb3a625ab91b21ff92d41e06ccf85a7c5c7b868b9b5074482e2ee0de3156373e43c2edd6fa4d1141632d521f7180739e2e82230b27968d71d2a5046a6d557b8a48a14c4ca3206f3eeb8d4da830ed3622f7310cdae0c805eeab1132fd454a3412acdc216783baa088bca74d9c9037e4cb6ad1c3dc22d6d2aa158b3f6f2c67f9b889440ed190fb850401cfad71b44836e64710ad7329acda9b2d95))))))
(br 38
(br 104
(pk 7 18 0x17f74349ff4dd863677b28cb19a01c5e35cd41e7076956f0ab0604371b20f9c976f06b2d34d9365ae5d7f52f2c5aa7d0967359940a8e41a911edc25c34d935d247297d4b8a31570c7ffa0cb56be2497c6c9b339e7548bad4cd6b9ffa854cddd80c9dace0d839cf20e2d9)
(br 74
(pk 9 32 0x5ab918d357adcca03d9f5469eea9d647229080eb796455bae92eacaf5bb3337554ca071d45e39fb0a037fb2c899ec5a4d66a4a9b0faad865d85863866b535a9ba51a1655fd8257b0de657a9ffe105e6a6937ab7c9bb335537586fa0a112afdbd05c232d3acf333c0a470dd2fee38e6724b0be148b789357844738402baf55e9cbae1bb856a431b19c5d4d399ad2a1992e2966974e66b4ba2e38df5e351704f860bd34102f4844b77d70a545e6c62faf52eaa80f054cdd2de1604a6ba536e15e8e8994b03be815248b852e399b33cffb0c3a624b1c914da6bc292fd71cdbc18ee5ce629236db6e24a471b8765810c6ad31beac1b5108598a5c86518de59cc0f8da99ad7485651a3e868353d8eb34af6f7a86b7a99a6e94645aa2e79b0dd7399ad4fdc9b25b780f0b5ef78eea981dd71d5ff92c5ef4453612c1d86715799d7777aacd4dbff0ea57e955865199e25fd1739a66bff0ee39f52cbc4a96c4028ef730e2a75868478ae9317d70909ff91fbc0dcb12c6e166d8175d5695536fc625bff57a9839f6a04f03e7fa7ff2f95406ce7d1d75c77fd634f06e5d4ff55ba4e9233a28db42e5bff535bbddde9b23b7d9)
(br 98
(pk 8 32 0x2d4b51b2e6b0281e57457fe95551a812440db11548b9c0f42ed5d2b74d995ccb35fffa8a1398143319d5f150ababd50b5b93e5355ffba4c4429b0dc32d586618da625da85eac2cd85bc0d876a9539e3936f5e13a6f401e2e95aa17c55ebfffa18be912bc106a4a7b6246cffaea054abd4a339a99ad2efac303d5492c38bee25ca3e174b0cc504446e051486c344616748d77586a6ea67d4ca31ebbe86f6e72b980af40f6f068210494602d18d9682c77fe22aaf574250bea540f5bf78531aef19d96b76f08c563ad)
(br 140
(pk 5 14 0xb5012767d5a9103b84349f5322fc8b65d014aadd0ade10a95e92ea98fdef5)
(br 230
(pk 9 26 0x3580bcb0390aea0bd37082ed66ebc312c5edd045297d22599da34a875366322497ef6a06cbf5cb5ef4b7d61acd28d99a75b461d7b948bace0541bae1f2637a5e81ce97cd57437a956382a25629bb57ba75a0c352f192c1e0ffdd0e3a6dddce6af29bb0d7535593be74bb3fd686b08a5c6d0a2e515bb187c92a0d6703bbd6b96978234d7aef7b897cea56e6ee912f50b817af3127c8633e492a0d0aab03adce682a63605c6c75eb90b5bbae5217fc92d560bd7e34ab78424d27b18cedd61f20dd88b96bff63bdc6255e34b299b18ebc2182a68359a9b02b9d76ab2963b7598e194d32c6e518ffe9b639496f56dd6964450d58a4d9488a2b1c3a96bab846aaabd5701cfa1a7d972cfa339ad34776627f242ce6de2eaad14679b0bd224fcc1aeed75a92f8e639d56dba475318d73addde374ba939647145aedf2c1aaa6e99c293cde8c6c1b951bfd473cb4aa2bc0d35dbacdeb38e796b8907d9)
(pk 8 35 0x16a5a3194a8d8e05b273cb25239ff2d48443296f08564ea28979424b9422db2bd2cb786eeee0788b12b5776ecabd7b7081b7c99ce210be586e1638b697c3e45e535a0e6b13e70aed6bb1da34be974aaadf959e99aaa29140f0213ad57a558e6ebea167328c0e5d429046ca5d2f72d7ef70804681ae11bc58b7bb86f55425520813dedd154c11c90e7d9c0e26c7cbceaaa48dd9136626c88f8e054cc9586737088718deddce8435ac33aaa858eaba92f99d4ecbf2c35ae2173a999759bd893fee1eb875c93d9632d5aefc9ff62436e15332f1455d2706f5))))))
(br 70
(br 105
(pk 8 31 0x1aee46fdaabd241f048b9ba4327b161d04e8d5f50506367d26897b70d227d9b67f8ce115bb1374a31d85e020f25c65c243c22de9b268d432fa82a4b7ba82555fd0c8ba0ced03d24196f734da6efb9f4736e4ec81a5c323ffb60d6f1cbdcdf998dd5e43ee167f92ec5a941e908845456fde26d4e338435dd7017bba46eef0d8a7181f6b82e0089cbac6c5a0a146eef0d17aeb46681f05d2838040eb487ab857b155911793b75c36518df2447629f1a6c1ae22e419853a474c3efbee18a8cdc76abc5)
(pk 8 29 0x83a03e2da6dea5f2cff2842ffb2eeee09d29ab8a1e84ed0c8a6ef251ae84050482cf49392e86db42a6799be43eebf7a15360574836e6ae6d0e50b21f97374a92e77b93b506175a03e492eb936c892a0bbc0413a193b5bd88324bb95b9ac361d369da8377fb83275c9a2f70a6cff9b52a5142ad739a0c62f6ae0db7e30c650e1a93b4450f1b9bddfea25569ccd6830b83c170248a1e02f74d8d5f43a85b44adcd682e1558ec284dc06c893b4b058cd394623daa64823a10a3a3bab0c50a1d75ca307fd1b8b15d4a30ea146401ec4f6c64d375d26c6dc6fa99bd204e9be586518d4baffc05d71d8741de37490b074c2e5f2c4764a2e0c942a407a15c804e1a6f18b61494b572351cfd02a5fdce73b45e1b75c9d9cabc5))
(br 106
(pk 7 24 0x11630da6bb5d62da58eab396e4bade5dee370e98b188846ed5e7fc6da663af4157592f9d0b5d7588e8c67ab053f3abafc0c6b9ee769495694ffa061bce0709d9f65db426f971f3a0720653abc95672f06e35944f8145)
(br 78
(pk 9 44 0x149cab63b188a16a6851767f9ecaf3e8bdb35ddd33f5ac452a675ffb0c6c2f8798d9e42e98ce0de939dd6db75a4b1bd8b8d422c70a33e08d6323b17a85da9ac9aeea0ad7110d055ddd9feccd3e1b98ef56b9cd8ee10d31e1fd08878d9ff8361e3bb202f6a630ca9ad7411dacbff667f6ea27c90a3b0505c251759c7643f6e0df7aa6d014350f7d5bac8e9ff9ff8edd0815ca3549110cf7944de473286f9571cc77a21ecffa4f0546dc8c7dfc8956e6e8bbdc750d1cf73baee46b38956eb3b918e7deb1d8dde21f6f328ecab471bcd45b8df7aaf55723638d49e923b2243c15625d7739bd7bc2199613234b08b5b512051a90fb3330d00ea9c36694c64f37feb235d5d25105d258b5581487d0a6e8d5bd057ab77bbbcda73725706a58ceef37867779b4dec30ebce86ad75ba99135b84af2e25fd4b8f3a44054cbaab68d2df5c85f0f412abea9b1a080f49ef7a5a9ca4bff11571cf782ee7b2a47dc617b6f2d2effc344cdd0a5586aa454caeed)
(br 74
(br 218
(pk 5 9 0x638d6b5b8cf118af7115af1917ae42fbcc66bbd)
(pk 9 23 0x1cf4a0e951d52e6f21f217f90d5ff0d675c486a0480c8e7fe478a18c52386b2965158d9f3fe021a351b9e4074c1a17e11282f266541624051525c36e117fe821d4da166f7bac90a0eef67c6bc64dc52f02ec66f1b45ab06c6de7c95c2ab238d7ba5d2c2e59dac4403154d6e97c171ec0e28528a182286bc6c8a8e03b2807db25020d90fa5ffc8ccc2e23225694133f8cb2397d4d148aca5b2ca5b958d149f561437a6bb38371b5b9ff25129735c9f741ab222e10bb3eb383714c0ca74bea6b720b5a7687589e3af5c0ba9a08dc7522ccfb79e06a6363346f508dd78f8c3338cd63f035b9034d80af4a1779883922556cf9bddeaf530d05d54c4aa0e11a6cfbbc4ef1c66a939bac0f6b9f94b8271aaf6b045bad8a6e292c359f278df24558bdb8df4d365b0de99a97f0301e44b3e928a9bb21ff4ec8b93e720aacba020050c1d0b54b71d05d8bdc97de7dcf8913cf8c23144a40f93804d68a752dc2ed1a54056ba6d8e977bb19ad14bc2f01d565d77cb45632dd8845ad1c3fe9f5e5a90f70b580e5e51558d1ffd781d8919f779afebff7b95635150c03c9e988a4435947274f499c34c6fb7ebaeb))
(pk 8 26 0x2dec894bc93dd6eb994ffaeb05938fd70a540b9fa67d9731003e773ee71d5c22f75c692ed61b0d79fe84146a4ec58e298943dd77753719a3879df919c05d742d363e40e55124b837cfd54d8bce471487cb1ab9ab77ba089f26f9d6e96014724c694f165b81cbc74db81d2eaf558e780b9d36a66e1bc538467f713faf64e137122a381cfa364f8dd4c2fffec98e38331c76cb77de92e03e2910a5c25512527633843613a07a1e07b26d148e8d46e975e99434c4452acfb78b36ec61a1f25ba903da802de8bdd7b5c45bad0f666b5455707ca1e07b846717))))))))))))
(br 172
(br 97
(br 139
(br 114
(br 182
(pk 7 18 0xa75ff73c6957ca255d33cf3fe9f29b3c4745abc5fb0eab36ebe6c33bf8177a667e2429d5c941ff26db4d89ebfe73edb6f11dcceb9eec5fbc493af0137d87627f273aed0c5f92a9a3cdc4a15)
(br 74
(pk 8 23 0x3a1210292ff486ce9a3c21f8c8c4770ee223fb98d88c39a4e1dc5a23439df17271124145980e4c2f9ae0f91f6168a43228bb3a339703709e95e774b6c385b93016257584dc7f081554e13d13e0be9be027501773d68f751e23c510a6ba4ed42ff50dc2faf16c9e471ab46af90d8937c07ec1ea8c4a47824355b0e579874ada6ebe9e2fb54a71e11cfd7e55829e23a1efb95589b8a5d8c7a45a3c5d726379c8a1b22f0a3df5f72c1a9733dee559a80a98cfaab525e4d149b374b7f)
(pk 9 27 0x2bb1df4a4da4faaa4d047ac4a6b8ee9a47be304b61f25d010b697ee86ce74eeb7713bf3a0265cd67f478b6774ce8b6a27cff8844fe8c55890f52e7742ecebf28a476245b68809bb95ecf5dd9387a316e73d19df5ddd6465764e8af110e8c15d9399d11cf6bbbbbca9ce3d312688946d894fd7716d35db8f09e3d39ce1ab9d93a3cd67f2a8906691fd42d82e57b6ca48f051e0dd9d16c9dae95fee2882abf625cee1aeec3a4cbcf3a3271a9b11593a3ba709d22a3d73a939ce3ff1568cee2eb961a9448e7fca580db631627ed89f045ec0622d5c156743ffba775be017af3fe97251a8dd9dee97e21a39f95168a3ca4b623d77127099d2513bab624ffa0b01ace9f0d11fc853b25f338716b2d8a25fabd1616c436dd7a6b0e4b9372f95fba3d0df1eaba5da3c483fc8b4f85fa2c78abd7bf23d7ff9c8f3fa095d8eec4f81fb1ce29359ffcecbbd4e73b9cfe21dd49c0afd45175beb396a05765de1d2c13a75)))
(br 124
(pk 7 25 0xd4b23dc87aa43daf8ee0d68c5e9b6512ba80a54e63d7dfaaf4978a7de34b1d866c6df239c7077a342deb313988a3b01578661f2968e8379d077d3a2a0d82cc7f4971efb1e814a5ea3bc1)
(br 164
(pk 7 25 0x2b85eacff9dafab48d4a4c576aa7f28abe3b8ddee6f82ac64a822f259f6298e8f7226d7c940cd889f2c7eae2bde88f8c57f71dc376382ba557d7da3d8e63172b88f172b9fbd4fa7705c14c6a4836263f73915ce5fc570bb6c6d3)
(br 102
(pk 5 11 0xe7dde9fabec038c69677a63829520be9cb6cbf8a96639b55)
(br 174
(pk 8 26 0x14be5542e2d874a46a9b1ac57450a705cb17091e3914af3602cafc211d5c7c949174627c13d0f46f150dff2e9cc3faacc3f7a89b29fa97e51e2c9586353147f9d4123d5d268aab2e084694914dceee37301f63bd29a99eeddb97407e162e4bb5b4670c79542533473ac43a62c8eee90c3e5e7c50f66b92d753a97a63367d7357dee2523e37a81774b4cd313d42ce69ae8f0ea6d8c751a63823b1b6359b47ce6e9d26f55502d8ca40afe1c2171ea3c695e592c6d695d55f15e2acd530c66d2aa66fbcea3dfc8a6e2bb98fe6a0bacce6f54fbe89a459f94a0b9)
(pk 9 25 0x31657c1499bbb0e9b1572c68245e7f2bfea057ba3cc5f5f6619894c635e414aab3d1f8d239ff55abd04e7260a87f877d8c5cebdc7d3d960f939fa92de2fe254fcbe5c96057d41aa2161448ea729d72c1b3f35a29464573146fe62e992d8eaf4a9ace67f34ea6124b22e3cd85f1e1fb44fe47cb57a564c054b2beac7547a4caf0939d51731c08e60dc1104dd75f64b624b8cce75f8086ed6c7135c3d1b962e3f92828fe4bd7d325aaa0de8aa6e2ecbfa4bab1742a1b8e705b62f4d7473d7dc4b3d57dce49d587ae9f6c4aa67f69c975e025f87fee17bd63d36353b1044ed1d751a430e0f086ad637c5caf3490aac57d88f7afaf50dc63b25c2ecb97a4dea4bab1aa0c8a4d97b46e44b72620cc9f2e43c70bc2a6f86b4c2ffa22d4956057daa3ef8949cf192d8ef4f17d94db65fa0cde0a3c7eb3aecba8f98a16c753d18978ee5ea3973550bc86eeaab6cfe8f8d5d3a0cce39e857ac64b821b1cd8f15ddd5c2f25ce6ae8f297d0429baf8a535de33ed525c432c057a15d4d672102c058fec146cf145b5dbebedd0b924d3e1b17b3))))))
(br 143
(br 119
(pk 9 30 0xa659aadeb5a4bc894d71cdfc7acbfb977e255fd9f61d92e7fab02dd394fd4bbf778fe5a33d599a9bd6fb4d78a8ed6f2e8de68fd5eb4b0ede31eaf8def59eba65d3b86751f5439eb3975aa2a212cee67f0cd2cbaafbc45ca6c392f566fbdc6c6f7230fcbcb9bd6756c15049ba25d29eeaa0eaca6ab198a72fea1fb771bfdc1fdabec3605dd83bd1955894d54da51af92dc948b5975a15fa78b29d5ab62df7550565f2ad4cb4e4a4c491974f44b5d36949fc360acd808ee9ddd3b8495a32ad1eb4fb0907636024bd516b13f81d9a7775eb5980d5170d38b816e9d8ee11dc97f573a1ddc8653b8df7f4552e6217af897aa61ead5f3d17658ba9a9bdb135b67f5a86fbfb4e3f28a2a6d2d569c8ee1eb7915a6c3295f8b5c2028304a59ccc5664d71fe7f0d8761b52cfc9e5d3f88835c9fe1292d5316c79ccc5caa87aaa0aacdce1f28ab843fd1e5a2e7ab9fc4f774eab19cef262e89ef6266c58ba5b2f)
(br 121
(pk 7 26 0x186e6f5742e9c7a8aa556ab3a6b48e53971dc3b828a6b4153de399e17228ec4ec73c9f1dd665af5b0edb05659b6a61209f2ead17e81a629edf43329e983e5e27746d3c150152e49c4f619a83b2d49ab6510546a1bbd0e94fd409626e96951914ee2cd3d6941aedeb27e589f6b0424e5e7d8f893ab7f)
(pk 9 27 0x2ccaf93d209054df4826916cdf64e416d12b7711c5c0a7d30f1eaf9bef6de0ee55fab46050bb7acc3a8f1a64c456f2764faea3b90d2624e7a91c49cff90c77499a4091e97b507a5397fa3ad53ecb17893963a9c92ec72768ade3ba3e554b0556ca26d5f83d53c5a4c3a624329ad375f7e86d06ada4c05763993b8a625aad17e9ae730dab7675496a30fdec5fd7cbd4b8f1ed66266725182393b86d4a53aafa5a2f28a59bfeb2ccb53c1a5b63b5d065a6da021d619ba432e9468f4b8d45abf7d8bdf5263d6f2ec25fed5599be9a3c53c98c4b5743d2122b90bf49a1bd6b486c2327cb1be6c5e2e6e419c994424d0552c8e5f87466378ee6d1bccb1ef552148f7ea3c3a9333c334d8bcc4e7519ba0579e6df70141efe8bb75d59944259f88669b68c6bfaf17d93b1b8d24faedd0accdfaa8310a2866632e1a8f3df4056639e33fda2d528a2a69c42af9b5ea4f9605c76ba7d9dbee4db786e5d2f3ec123502658663f2597916e42f17e2ef75593297f)))
(br 135
(br 153
(pk 8 24 0x2dc5a8ad2932b948db8cfe59618ff8d16c0a963d211ff6e9cec58156729c056ab49bb5dc67a4c0b554f954fc1a6a73e88f5bdaac186a92d37566b1caf27c93913a8eb79e53899aa8158b1c57e1ec6d6c7f7ad741fdf6a55c3b5ea3cb514dec6aa11c7c2151880ce75147fe9650649f396885eb0f5da7f13f8c8a835757915cd3c4bacbf9686ab2347a1f9fd5c1db9b1a518b7b29076b29737a58e21a24629faa2638aad81de3518dd0547)
(br 181
(pk 7 21 0xa26e93d693b5eb389f6fe39e306d772d5287e3b086c9dd55fa57b7c7fe0caf3fa0c7527acd7836ccdf1f95e5b298dbdc0ce1d776a664f4595e4b90d9194c5b5dbb49421a2db88ec41907b8d93de71fc1af3d92895eb659f4df7ad066d1cdf90ec36f5e74539cb69b029fdbc39ff35e60330196c33775eb1b72713ece832f0f5d7b7c866f479ba5d2935b0ebb0147)
(pk 9 30 0x56c86aac485a8e67814c39083e18707d5fd5f52d6463d91d94c1b1a9f2cb19d4b3eb3d6f4371b209af25c74c1ab8bebd44b87d2c1a96de19f4eeca7874994d8c352cd423068ccf58d9ea0a2992ea6c989dac6211bc767a9b04ed643fd8721028ee07a21a4b4c23570a73f15d2a2af4a78c230ced4fb5b2ea63774d587069c4eeb1636963a8661190d36ada79e4ff26aeac3a6c23451f819a8d7ab60d4f3186a525d648fc6c41a2b9267b643b0531abc4f4bacd865152a306b7afc56d0c5b774956a219343b12728b46da3feee9a97657af886bf316ed4b31634c5fd16b79664c1ac5815ba8e45479da3baf58e732d2bb19aeaf3894bf129a2bfb25e067e8886c8bddddd0ba737ad566551df38e22bb450180cd297ff66f59876e84323089f3cdc658a3360ec1668c992e9f25dccba45c6f17f)))
(br 119
(br 171
(br 153
(pk 7 22 0xf4c5d93d4ee6f390e2a4973f30f867c5ad16d98aafe44aa28ad43e1f846a713b30eb70cc3e00bfd51ebf2cccde052dfa0ec74db08d7e0ee768b64fe2c6f5387fa2a5d085ea7f1dd64edee809bb8e7c5cbe8347a513fcf2e3b9ccd3886b566bb2cae8744b0625c384628fab6c44b3547ad97f13e064c3b877730768ab6ec8f4df8c059f7642dd9bd6725d6357)
(pk 9 27 0x1dd16d8915ddddb5775f4bac9e5b1dbed89db25d7535c97599beed16c7a0deb392164ed56c9065a68443553b8e4b434a18efea25c97b5c496aec6f86d0c68506f583e0ccc4cf0f6be7f47b78697e4043b1e9bc0fe312f6afb392ec1f7e4ed4193b5725d8b0ff015dacd5e459cbf26541bd6c4886db6305c7a2d9a174e02ceeed2ce2db6dbc6ee3d6359577b04ec763d9774ef599efa3f3ed92e8d087ade72216b4e677479b85a4668ec0b0b9c93ed403f6a73c04ae4ec7725dda776cc768ff18aea0cde2ebb3263d5f526177971dc095a9122d1fe370e9fc97368c5cbb157c77aa7a8771fcb94abcb896afc6f1be5c77329ff2feec3baa9699d8f012e63f57ce4771b24c38a9d4ccbf25c776478d54986274875442f5975da3cbf68c1db99a70767e72316f1558b29224ee144d576435a0ec367ab792f64f76caa5a73378f718b31ea765ae10f47c816e9c0fa0ce5f97acb37349ad4d1bb57e7))
(pk 8 23 0x85bec3b2e82a33011ecb7d39a5cdc46675589cb1968ee4f9d09ece78d39bbf8f404ba5a17b21cf2efac3f8d7511fc06ec174bb7b0caada55e9c69cda7dd52eaee5d79765d4b899be98ce5fe3c597f13334eb5269babf24c39b711abfcb86c04aa770d5c8858c73593d1cd687fe75aabd58c6637f39b6c7bf5d7a3c1b024ab336ed447c39496a37d9eee90cb52d95f3d1fd5c5a930249fd009b9eb358b6432b96948c4046eb2ff5e6661d03e6b4b61d5f317acd1b516c8f373d7e8eddc71cb25afb8cb5adae8f6777af5a9a761d5b4786fddaa2cb1b599e79ec619bf94587297acb88b61573897b31e9685a9bd16f108f9c6e63e190c1516e4cb5639f764babb5724e2a29023fe3578a3b6bf4f))
(br 95
(pk 6 24 0x45a6c5a3e6f7f7dac948bc7a5a4d1dc3d5196609ea45360a9647eae3f829942ffac74b)
(br 171
(pk 8 35 0x3d643fe7bed6a519b4a24fb0ce6b4b6cab264ed289710b1c12bb174105418cf5711e2f8cc6de029dc1a52b6dceaf5a9bcda8f2bd92a8cec74794e9d609027195cdeb2b439dcc775a3d5559a5de2afad43b1ab28b4e6577212e73fed5605b7142dddd76baa53b5141d9a11e7a51749d5454973f29369cca20bed9562eb2e69de245a0c1af64b302c52cddd70b7ea987d47e92e2468590fa4d668302db67361f5daea436e35e4bceb1f764b3b605acd1e734994fa9f5eade253c516e43cffb399152e671cfc6ab12d4fbfa47967f62b7c9f6bcb3833eaeba14eb18849f5bdeb8c0ed5f15f56afb74e625272b2972125ce1e77426d02db633ad52652fcacd14e622173924cfd5cf5019ae68f7d8d48fcff1cfa17777d1cc249f4555f28a759bc426d9729657f)
(pk 8 26 0x6afa02ba4f9bdf639f51746eb55da0c052647fed91ea5e57599657caeb202bb47c50bafb15d08bdeabb37e312dc824a34ba54e68fbc58c88df0bace07c5e76b446e09fecf47c67faa5835fee5dd392f14bac9f7acae0dd9e1bfd4bb35e2cdadd8fea8435112727c67e37aabc07ed5ce578ddcf54e75739c891f33ce672d38ae37478e799eb537a2a76bf3eccf57c432bbe83b1713ef110fa94716228f25ddab5369cc6d59932cc50768fc6594b6f08b9ab)))))))
(br 87
(br 139
(br 124
(pk 7 22 0xb5f92978ba55d3b46730f95ae0792ec8ab97dd530f93d5ae1d9cce472f959db0bfd5157789b723702a3ecff455334d3a987565fc933525fec9302ce5652d1f06a95a4c4ee7dde894e6283b25b10ea552eee9067729186a5cc1)
(br 115
(pk 7 24 0x76a57345d2f22cae350ebc4345c1f8ee5d6b815ea8317ec3b9aa655858bdc8e4eecba57ec8ab5c0a737a98a0ce5f7a303baa2f4da595dea1d02a0df7c22ceabba9f11f57ef30ddfeb25c5e17c58a8342f830d52a5a2d9)
(br 187
(pk 8 21 0x1f89b4564db601ee89ff13d8b88a9fb6ddd9701e9b3b96aa497ef739dc52e664e35b3c3f977a88b1da3355dc7362fb0699efbf12ac84376417390db33ba7766cc3ac8b2923c52aaacba1b0df582e4bf6a31f5ac87c87e6a73f79dee4e64bfcd1cf6ab32625f776c77fad1c96b210f750676836ccfbf59ccc73fd5c8a96575aa0ce60539774a49f823b5de8aacdeb774e58652aae72f)
(pk 9 32 0x6e2505da703714736aab53094dd3bc3f3c934f96b7a8330fd661a68ee1dec98697ee189bd9a05fcf3da0fd1070e2a1d24c01f3d5c771a06f9efca5c7753328a3ad15646a7b415552590e54ca2b5de2bd41acabbd6c7bc7e25ce7842c4052c03e431556473d0dcce2fdb4182ff6f59166da689db123abecc386ddd2fb21ff7967d4a44a5333d501d6cabe4379d9770bbd06f58871d69bdb02deafc94d9a1a7294b8baabbc1da76ed3d62fc300fa5df90f941bbcf5664c39b862ee469d86970294bd433822987e1b735c36515875dc0b7adea23b122cb419da735c8b2539ffdab8c357778275061777d8ba5fa9b9a4a83339c8e4ddf9014ba2de8972b8bcfdeb0ffed8672b252347365ddeaa1ebeec9879b397e436f5a09da9f05d5564c53672ef5a8364d07a7d10db0e70d5e5acd174dc1b56aa2efba9f9e186c46afaaabd2973de3fb3))))
(br 120
(br 114
(pk 7 16 0x216ef531fa143a62b5fb78ad52e1d3177719d2f9f6b7dc09e511cc56a33c948e97f772a59ca35a2f5384f7ce95dd2e7784b852c091a4f2d66c5e147860dcbe781a9a62e5348977b4d874cf0d4b7f07ab53f3fb94c5eb6d)
(br 209
(pk 7 18 0xc3b577409ed405a764ac6096239ee718d9a4ceeaa81213e1a4cdf2cce7916e57f2aa90e4b6d5ce3fa6c6054dabe5fa5acca586471fb110a696a7f1d1ff8472da9fca239d33944e22decba36d994f1954244a5b394e7808d39ce5ca4770c1)
(br 223
(pk 7 29 0x1675a9b436f58b642aeb0e5fb858e4d738089b4ca485c677bd652a6eeb7c7f4f2d53b25c2ee14a77a38f57e5fe598f330fee4124a96f5297d80e18b35af783c9b4b2504a1609ebe5394b55fa15e251048aa4d0dc29bef65aa52e9dd2d85b07808d18bbd549e250512e1895fc059b14ced4696723bd8bced3d7f6fca0d2e17fceb5b3f7)
(br 230
(pk 8 27 0x4721345cda89e437b2d73fdca5a8d07af523926e6d4b57b0273fd671c85c69234b2d57031ec6463d52a73b55e91d2ce495f5d331ea346d04926e7459fe0d07a5ace3c7dc9e8e738876a327eeb956739e1e8dbeab5d2ce5767fdeba66a4e73bb4e7833d7f91b7ec64e77b9049dae559cc72c523506fb679efebc3afd0a5c5ca2daaaf944fef12a849ff1a2d6253054a81a4f3fdabc4c5ec27a3b94ff1447fc9f904981aebf62ea7b2c3383ce75383036a6adb964dc82c2104cb80f1096bf29778ad74d816fbe126c1a4f1153bd6b3bf29533c8e3fc503d2e533fb941f77)
(br 237
(pk 8 25 0x1061c9eb80d89b527604c18e7761b3df381bb541f7439251eb0cf6e6f383497c8bb5ee9f9835d6277f639d29cdef3efdd0a112d139ebb87fdfdda73cc064be9db0e513feeebeced3d8e486618d7daf567b32160d9d0da5ecb1b46b0eccb54a47688056aa64ad127f773fc97215c92f9eb6842ee83eee734bc213b57a41f14aaed6b8ffea268fd7bf63b5ceb55a09ecec32d747d65a887844eb5599be7fd861f21b5d55dda25af74a24a41e2483e68bc11a65a9edf90da6d2c8e4589ca63e41239dda0f39893bb6a684ba9daf5394a99feb5ddc0f01931ce35067f7de31dae723bbba6d863d689ce9bb52df703495a247e74ecb5e1058a7e5)
(br 244
(pk 6 15 0xfe76b9b662f618ada597d26533ba979dde59bc5147a0db57db9bee7ba394caef6a9db84277cd16ced70bbbe89dde5)
(br 234
(pk 6 20 0x69ff688b6ba9fcc5dec3e050c0d2aeb289dafb4b12fadcd30ef5a38b5538494d05de2d84e511be7)
(br 251
(pk 7 21 0x2fcba39b539b0a82e516bd641bfb9ac63d68b97bcaa23dabdc355b23e949e3f72b4eed3feb38840589499cd06fb1a3837354d876d90c69fd7663dc568abb8f4b5734f61b251cd33bd88d39ea0f382caefc21eb3fef39c682461ed5eb7dfbb85caa4739ee9a2967ee56da3cd04a5929a30ae172a6894001fba50174dc3ce76b94050a83c339deb2f)
(br 254
(pk 6 18 0x10c8ef624e72c34185377eb77a4c7ff9c8528c75a5f61f39ce7f580b1a430892ced71eb0e9b8431776d79a77794f725fee8646a662d9da02fca5)
(br 76
(pk 1 0 0x5b)
(br 62
(pk 7 23 0xc7bb3ee0cb4459eb0ea725727393c9b6cf64f5d8092ba2ad9879b0ff1178921d6f5603b52ce5e080e0ded2cc7f6e6b94c52fb0c83f127d984745b01973c0f3b506f5bc4e6fd9eb2d5dbdf3812b5219be2f41973dcd0f62753b3145cde72d70ca6a5ca8204a980a5586e52e78f5cdef49b9)
(pk 9 29 0x1a27f68d3623cbef5d773b566aa7a83d2a57733dccb37ae296b2e29dab1dca1aef017ba6c5e5c0cb59ff5ddddced7ac852abd8cd2cc671e9b6d7166dbe239a7fb529d98ffddc1a0f16d50270c22a45a4bf6a95ef3d70477f3ae7b92cdcd04fd8e47a76966f5812cf4b0d3bafe9be72f47b0659fd9cebd7de8d6844320decf77ac3636d32d5282dd331ef773ec5bd11b53f9c16f9dda08b2fda8149eaaf15ae95aee837d81fdd1a4e06d9ad5ddc76faa547a59ad5ca95f3a7356a731ea55ea5a9a12d64dc8fe736cfece73d5ca29ce7a1f29520f8813f673e8d6845a9b4277b1fd67cea6f51cd73a236fd90a4af588dca59a78d27e463b4f12de73d6b9ec31167aeee5edae9708bf119dddd672d3b442c1bdb0ecc3f9176a423f9ebef55278fe94b5851fe590b05ca7a9938d39d73dcf73ce71dedaf70d41b96cd87c2336172cd3c7a16debb52d476b9ded6b91c9413a833274abed68736ba23da14046467bacc3db27723d0d13c5df673ad4ed28a55f6b54e5dad65d9d))))))))))))
(br 125
(br 143
(pk 7 24 0x14cb5a67e7d971dce44ed2603cee34fb2d5f3d0f7b769735150a2992d5a14b51fbef46a99fe1755623447f54427b0cd08a4e6c8a39a6934d03d177d9cfd735e24d79e4327b857a538af5ae8ba379779a1b252f07b26555dc2e19547ea64064594e2f315f873488f629375f7d9872ebd47d66874230aaa6d0452d3d88e699466ea16fb043f1bebf53ef)
(br 159
(pk 8 23 0x2e84e4befe964f59aac1cb9a8b1dcb38a3daae14bbb459cd90d4c55bfd51103ce782322a9a0c837f23f7469c890ca3690fc9bdb350e6a8ed5d974df28c8f14bba69a59553fe1b2ccc0dcd39e4d2f39a34efe34f4c8645b79b67769889fd0192c7f2f0d8a80af1156287637fd665728f837f6af85f2e731ead4debdc319e7b454a71719f86bb4a33ff255355aee157d663b8c477961fd934535366508e391f19665fb6c949f7ac73d66b9ab52033750b379067ac73c80cf651534a052acb2269d150ec1)
(pk 8 29 0x38469d561f96a1dc0f3deec992c33564fe34e57a8a21d3ee8fd2eec779e8f94e6d56c4577473d5b7092bfd594ded2c4a3fa2d7e61d62ac6edd52c8773780ac99d0ba54e6f15ec9c547f05ead87ce43e4774537af5c296afa2a5d24cd4428581e3a79e3b44fcd1ddf3cf66fabe8f90197e5d56d1528da4af894443b14cb8c99a257f59acd203108f49dbd6636f47c11a76a3199e05ee94494de550b9bc1e85a3e406c394e3d397c91d761fd66b5eeaeabe5fa5b113b5a944422fe2815066527d66f59bd5f0d5e81e978645630eacbbbb6d5f61884ba9a318bae51436bb55bfcd94cfeb37ac0d27cba66816e9deb03cfced1345d3f42deb3b867c710b0cd162557aef48e36eab91c86aacd813cf4fec91f1f78c4e49e3b9657e8a4a961a5e37a2c1)))
(br 153
(br 141
(pk 7 39 0x7752a7b12b49eca321f42c6904b1d3625b3bcf3ead5a24cc753032d39dcc0a16e589e330e967076e5bfac8ae4272889eb33da0ce65bcb2d3908facda388e63b0a8f9f6be27e31ca71392d47d6ee7aa5d25b94de21392e2f3c80cba5142ed94f0e5247)
(br 113
(pk 7 23 0xce10a8a14bad125fa53a6e293efb33cf58d14d6bcf279dca4857392a293cf4dbaa29553ba776da6ce22d8f83f37f747a7762bd6212d34edb291705c3658c796003516889ef627a536877aa1f8df713d1c20cffdc27289b4f6db5342d9)
(br 197
(pk 7 22 0x215ca5c38e897127b3fc64eeed57dbf814a72892f6e43238ee77446e50efdd224761c97bb2eaccfb0a72f9e11199eca2435babe34aa7f961dc33bca7f1ea5c6c54e55355bd1376e99a512d77472834b59bfa3e34ede68c2c53e868f40a5a3fa2aab4e8fa5d9)
(pk 9 27 0x7d8561c3353084fca2af8fe3a2db9c83f723814c3114a07fad11f5806cdeed169d2a9716bd7ddc23d389fee8352e3b11622eec50e21b86afa3e0b8768f914add9b4e554316f770d52bba39e9c5ad1e1abefe2d453ba2e471dcfca5c6b0d7b9fe3f80bb922830cc5b2ec2815cef7014fc6a4767fbbb36ed1ca338fc3a238127b856af43697455aa9086f7768149efaa6de1f9482da788e4f61cbf2ead50cb4d32d2951f57c3a0d06f39c8ed47374a6da7b63913289aa1da7e83f75a0bf76dc7f1eea50a61dbc7fc339469cabf2e8b5286745c5beebb6586f4328cda357d27696d19ec3a85115323aaa294c448ee5b4a0ddd30c767a10fddcaa765150da389fa592ea40a732c9dc8adb8de59739cd3ca336aaad4c0c3aad9e813b7a39ae8ff4cb52f52f9c3b788eeb341944bf4baa9116706b2fa9611eef2822352d4dbf8ea831eaf477295bb904fa7914707e39cbb3fd68774b80bd187e3b3d7aaa87e3672d9047f4d14b59ee965fcb20434ae8ffa38d93))))
(br 124
(br 188
(pk 7 17 0x7baec69d2895fc271ed3cdf734e4cab30ed9d1dd9fe779e8a65d646dfd42c8b61948d06fe47bf724dfc1e8d0baca0cff8c7316c3b396dc51ec43e94cac357ca421c61a5dd5d7e8760d3)
(pk 9 28 0x5bef5807ba13a28b6833ba24e2dc28479a7f0d8960b1d449dcd278b66d21adc4427cdad22da5deb0d9be53997bd07b642945cdf736c2dd9e985a6cf0a1efbbbcb886b019947f0916cdb4a834bab65e0fece6d147bcb3653bb063b79aa6f3cef2d89ee6bbf18e65c112a14fe968a16e9a0c5ba57ba6dd316ceea9817ad6805eb5352458a8fe22ef3b719670d80b52ef214b6ad9796e1dbdd852e80a9bcf3bcb621fc6638a8e65c14f9244dd80d9b4670abb127292efbcef3fd3016a7ee4307c3fbbdcd278bd2f673ed34d73efe5663fcb0d2eb2cc366fb93694c33832b7761d45e5b2190a02257f419481235157346f93dcd41a5fbcfc80a5d14dbeeedeee112d3de4309c02b4ba96637f0d1cdb7f70949986c277b84cf9aef56cbcef0fd3d4de78b6c69707919044f0da5c34956e3d3772ff3dcd1cf16db677b6d9cbac8511236cd706c1f16a2d060dd320eec048602df4da4361c04df7348b16903668376b3a7d4197132aed87318137c95cd3bb4ca6863f94fbd74ee9de040b0b9be1b0fe14852f2947cbb6e1792a590cfee6fbe1f))
(br 174
(br 141
(pk 6 25 0x2527abe8fa154ee46ee9dfa2c3631cf34cf5992b3677f28b7e9948e3956a90da5d5dc650894cb9691d8cfc3d1d844e587278e4162170cb)
(br 197
(pk 8 25 0x622d7d3bb2eb332b8486f50173696fe3d29a0307e5ba2214be0cd03c3b79e4f2e97eab6e3277db21f80fa5d6b856469c92eabf9748ed137c7aad836dc2daa94724be472bfd90ea232792eb78a87efa7d5d06cb406e9d7a128e2ff148a39457f3dab639a5df6dc4062326d3c88b464f2e1d9c3643ac54e54069122dd1a58fee57b0ad385afeb3329018f43d1b8c3f2d35aeac3af4c5cd451545b011a5d5e98a29565dbb1a68215a39f516d9689fd157088e7f396d09c35dcda52710cb8e5958c1eadbdef)
(pk 9 28 0x7b5372716c0a1b59f744a05c3f7258b63d92dba3e050e96f54c4fd7a97729c869dc8b62a559fe732eb0e091adee92a5cf6657f16d907b863b0970ebb872d1ad1fa986cd61a20bc653acabb877158e7d3d72a5c8e655bcbe23be85e2a0234bb49ecc9d7beea45ae69ad5b3d91c3357cbf1332908c625bee1d029952d7a975bb94e5343448e7f8b0abaa592b122d93b735ce9b26dfc04ba97f54f6c39a3eb1ed8713acceeee6bbb4c4a0584eda5693d2e451d910f5caf75bb468aaf4cf2787611314543a4d5b93e28e52dfcca976d06c68ce8465d6eaf9743af714e61cb8881e6d3f18e306d3e1ea387e3e4a44d014a62e4dbf82c4ec68cea9383fc0acc4ee5c05928b652d103e675a0fc5c3433bff4e327650f5a31163359fd150ec372c07f86d4e2ec667876e54d9fcdab332993fa8d14b56de7a3e093157cbf2eaa80dbbdef408d37f1cf117ca4708f3433cb2031cd49a31fd7e96aa971a0890db729868d85b5d16e3535c89e1d93f664c0168e68dc83d16c3fcdb2635dd489676d13d6f5a8913be1017ad6a2a2d975ae2106d9577ef)))
(br 141
(pk 7 20 0x2edce1b451a34baabbc056a28f67e77c75844bf2eab68eb4b1f9a6cc7b1c698fd761b42b0df469b303ef3c463bfd65fcbe3df0917449e254ec8b5acff5db448ee694cfccf1ea6c272fc3604f4e7296974f8a7ce2161b8476e5)
(br 181
(pk 9 29 0x73b9a657d0dc63d17adc63833b47147c3b37dfdef14535b2e08d379e8eb538ed3ffe56e3b5ce5b25d0cca552d1a3baf75a040d852b7cd4197161f21cd82882dcd85960ed31a6d19bbadcdf7352eb58fbc090d5bbbd87d7459ce5fc850ba294fe7876c2ad1ffdcb88338306db9beef2f0dd9839e28a6cbacca1afafb7f4b8f4e4764d12709d669beef73441d9c285b5bb62abff090b76625dd1444ddb60357737df956c376936eec5b0142906db289d4e6a9cd73bdee1ada3f84653a0c34a4fbef56cbc31369a6bb21b27024ce90bc253f722c7625dc21aa669ae7fc36c074c3b178b6f3f9ec85e2daec865d7ba79ce1a26f7a5b0e9b552d2231b6cc05a2c73eddb94fdd5b37c9e3a8b48608edc8b3fe53e71d4436da7a584e635bfb833addd9672f319292ab4ef512448d06e8cc714ef431ffdc1aba9b56c5e08edc247f6d83698bc6c2da6591cfaaf3d8cc7ee2d3937dfc7f45955b69f0beb)
(pk 9 25 0x13e8b1dd2936caf4e462c6da3ffa82eb9e01e67666bd7d393fad01eca27d65f444fe67c9812e11d8458ecc09088d279b56ef70ec2daf98bf8fd7ba3025a3cff024f6985cf63674f7ef4703baa5a0ef19ddb30764b87734a6e48e53b74d93b4b8a2760d68d93dc9dc513bb708f64fe96b70d61f4e596891c8667994e57bde0b9d3f081e6522c1feb9e3d4f88b453b4cb7620d8e44d994d7a3b96b85ee8abbd1afc79e70bbc9dad2cdfce11dfd40bb8690d6fac5a7ad10ee9a591d645a7f5524cb5888feeb7168d595f9eb05dde3171fe43f8095a44a45a9a3d1fd3238b445bf8fcb32239dd8d3edadc7abf09adbde70cdcb9146d551d90dde33a9f68c8ac607f08b40ec25fca5eae17b93e3badc1d8d7781dc527c5c17e9c174ecf5d1914f6980f7e6ec06b847f4d69fc2e318a474b4dbdfd61fcda3dd185e4c161ffdcdf05eddde5e2ca784528c47f2d22369f8371dee114d33ff1957a7a64507965be22b6db83486224f4722cb1fcbae89164332adc0f5984ef1b333b47690cfedb1daccca734cf70d4767427c9a6c4ed68bc8fa30b436cfbc97eecd1e696cdb1a42727cb89c90d76b777ab64f4da5b0e2f1b)))))))))
(br 115
(pk 0 0 0x0)
(br 92
(br 124
(br 139
(pk 8 22 0x1881a36975202db0693cdd7b97569735b6634c1b828f9873725d65cc1dba9df2a295925e9869a733c97ab2e86f2a8fb1dea022e77e312673bdaadb65d1b2fc943dc2d566d77e1fd58e6d02a6c9e472fc94ab01c3ba4e624f94b8d037ea0782e426242fe8379993b2e97f35d6957c872c558d9da07c05b64a954b98dae530ef56db2e21dc6b9da67866b497ef55d405de8f8745e95b705df629afbe814e477bd)
(br 123
(pk 7 23 0x91a9876f9074d762d94f6c0a6ddb16d5e24ebb1137722d69391d4df419da2f8506ed71ccb9878f8051cc3f34b3bba827d1b16d4d7628b92e80b8fabe02d48b489d221fde87fcd4bdb8da0dabc33219f92d8ea76a5d06eebd95e97470242ae68a6c57e36a7629bdb3bcee5)
(pk 9 34 0x19e960df70127974e61fd329b17b6c70b73ffa6d63b4e8a81296a47d4b090147ca47ec71707edb5f149caf4b49ef517e39089dcf6c5d37b8164bad1a5af2cf73f7379cfb64527b27893c398603fcec391c2df771661b93b5f72e7a86e558e0d9dd26ad0976738d9dab38b607ad749a559d06c16036e8a9861afaa4a6f75d30f0b22ada7e39e98b5f6dc8987b27d42e59dd0d929c8ea349cd652c461423b7563e95f12d5843ce4bfa894e506e697e41bba72f677639f477c301b7454fd2c3a731ec24a56609874991cc3edad739a0a3eb3ca312cd3c61157c4bd357c7e1a058597497298eeab69d865faf4c4970917a4c97af867bb412e94fba8adb85d1aa604e727b943f31a6bb4aa1422535c1fcba15766758e9f03e9317a0842e98daf83416bd1b189f4fed705c45cb5c88d93c965822b5c87c0a858d4f6c3ad33dcd06fd4da3e6d0babeab5ea540b63b9b18db85d937)))
(br 114
(br 185
(pk 7 19 0x1723a3edb1bb9a5141729fabe06fe3063a3388fde1cb54dc8e8fabe6d7a8ee52ef6783b3614f88dd6ae70bb85eaa6fb1a27cb14a9abe3f559f996778ea08dbee4bf39ef6a8ab41bd9a59a35ca675eae1217f6963b)
(pk 9 26 0x1f8cefa177ba0b85ca9777868677d7bbbcbacffaeb54ab8c3dcfc34cea0f45e27bb9d0b0dab3e966e886b9cdc377b199a294e176686f492bde55457b8a31199c3f41be9ba674bad2e1aa21d3a2358af777bce86cdb2707ec6319baaf451577ba4369a6ca3f60bb8ce8b2c7486945ce23fd9d2670de89d2ab79d68ed4f6e172a93eaaca34172ad5de6d0e83629e9a5447fc928743b19f441b1faea8f876c67b57cd1f10ec2cb573bbc3aab43ac33cb1d27e6d3da8fa9f4a4368a53d1eee3270254b987e1ac682c72939bf29b288086cee33d3652fa7499e9325f708fd26e551a3dc37eda9f497555d6af86cda8bddc0dabea4d8686d6bca4d936a4ee749f6acda37967be2dcf56f037355f5ae246512ba4ce9a66d17a15b6429bb9467c1266a39072cfca67ba9e1148a7a499a9be1238dcdbde9e13d4fe9be4a6eabe51875e06029700eeb4eb1a40a31d329178d413e93c8fde533f36f95c24292efa4a4bf2b84cea54da1b4c05f66e3ea0ddd0e9be4d5345599b9a4a518146ec9c37e54b36c55aad))
(br 174
(br 62
(br 140
(pk 1 0 0x3f)
(br 230
(pk 8 24 0xd86c76c47fb65cf10b858652f77d30f46399505cd1aa96399593157ee341778ef529622ae45110d18ab987ee118f92695c20bfd412ae3779230c437218a1aef49ad1688b1d52add6c64fb138b41fc822857b8bb16963f68d2a5a5255fc92c2ecff774ce8d08c13ea5e31c8ce1b10a99b1a0bbadbef3ba22ae3126bddd263211cabb946e2b8fdf9631a06b1af92a5585a51cc106f78c5deb422e12796cb5aea7259ddfa1a4fb5f2306dcac37b93c0db9b720b9bf268ad086556b9ae6c6b31fd258d3a4e93bb8bd11ba2327867689764c345c73c527bdd2633b84a4365f258ffbc5333f09a358a28a4852cc3cd9d09ab855cc382cf)
(pk 8 29 0x15c2b909146fcf550ed8caebabbcd38661b8662c5c73c8addfba2ba1d631786e4215df19b864cc06b0d16c4c669758891cdd98704badb25f3993010ce5306697dd2eb6e294d3b1bbcaadd6ba6c04224b8186c8a875e894cc2ba4c4cd0517dd27623173c1105c7ec31153c50d77a08a75706dba2bcdf741bc0622dc87eba79e9d80d770688b5761db6930ba784f5bbcf08d8e96246ba8b82f8749b8453a922914110b15ef8c73a3008d00f792c2f367525436371145310895a43ac17276258ff23bdf9e73f267414a844809ce73a2db3770eb262e7cd84526823a8cef71cf37763a99b1a6c9435dfdd3bd2d16ed687efa0d33c5c956ee8fb1cb42ee373f2454cc29c6cb52a3747cc4918372f94ed23929e0b6c33d4e317599e732c5a7336386ab9ad73d442d69f)))
(br 38
(pk 9 24 0x453186e8ee69298917e8ba4ac5011705fd4c6a431a6b7735ea4407c3693017e57ae1297a8ea670362e3407fdf44a6220974a1515cd3fa6c30d93efa6ef5049bb0d5f47cba9b31b7299117e3a8d17f266d82f4e166185d4e89a3c233cb8b742f0da361c3e56bf788a8e8fb84a4757d4beaf94946c4b9a091d49d96e365cee87eaf07c7529538a2d80e898617c619f6ea7def7213bc1bc6c38cf04e55506c2a28bbee0d5c4fcc11cf7f9e3bda2f762ee87ca5514621b8d8e3f70875557a2203e22339cd870e9caf7d55f9436e77e49f7d29a176da35da4c22e4aa3172348b8e0df521405622129c332fc2ef50d2cddb3f00de83548620fbba1d572295fdca61fa9e14118bdf18a4121fdafde2306a9897a56e9b57a1485ad989870dae9579a73ba6acfcde82fee4eb34ec75ae1def111954f180fb0e025d6f7032e7844a1445762d98b3ac50b64f8eac3844809af6cc704d10892562d5e225cf5561c5b574f)
(br 26
(pk 6 25 0x1143aabf166eb6d1f0eb0c5c7e1a02d1a54a45352ae738fc6ee4c70473de424b4f9140433f7ad375fe48a6dda15ae65)
(br 140
(pk 4 7 0x33fd2a021a1a42ef03ea6733997)
(br 224
(pk 8 26 0x10abf2fb6aaef4ed7a7e52d1bf217c81ac5fa92c5dc88980d6e1ce9d8174ef0edb5b83e43afcec99b673366d8893d5ccefb5c96af87cba1293844ad777bdda3016218921f9d5a65ddd08968c057587e39ef74a335365d63731821771de1bb1d56f7b73be9aea17c9f9e4627634e673e742e5202b4bd3bd9e5b8c0847eaa82ef1170cba97cb46bd39f3a17c8448e467f98f9d977e40a9b111b0f95ae0b8bb81f5dc118365b1d66a08898bdd76c3554a975bf217749b46d6075210bcbabe85b0d766d7ba4d058eaa22c6bd2dda1)
(br 106
(pk 6 19 0x6b0d3ad0a0da69533a85875fcb466ebc70d1a5d87debada2c75f3992f750cee404fb1433ed080f88929)
(pk 9 31 0x3ba06edf0c45b642c5f20f82f8705c1bc323a935a669cc1b3385383e3f7d62658c6ef4cd5b8dccf1f83e078744b8c6dd8735b183e34964b6208cfcee99c07f0c57f71718b9779e51a5f4aabe9aec6f7779dd7394b0eef2d34c7397d3348eaf19a02424be9e7a9dee7c393da2313ba2e82e777b0e377d1b1ea832f4c970d41b701f632bdea2cef39e5d89fc8b63455dc2f9319719d8c057ad19d42233dae33d56149e5c5d058e6c1719c5dc311b875f4d6420dc46b5cfd8eaf88aab1bcf1cd4a6b99d4a94c5d769368c0475037cfb77e57a73a7aeb03f9b66607809082586f749a092c355c578596bf788b19b57aaac7da139cd1626ea68f8fc97cff79e1187e9b1d455a3017090b1c6217af868c5214d7b8426bc60efa8213128d5ea6fb8b70b1c9ae97be198ef44f2dc9beb54177037a22f35c4f062e1629b90ad726af58eaaf7637abe9d4a66b70b1d3635a164eda373bdc3a7eaafc80b18ea34aa4f224b85d2ddd312e9ea9dc982ee5bfac11d98709c04b1115e8b709963639d88d7299f9d23f8a3122edfd26b95c6e5d6db2e796c33f345ba28b78b013a9f514a44498b0daa088dc1044c33f07caee793034ae5242afb9b9)))))))
(br 120
(pk 0 0 0x0)
(br 44
(pk 7 16 0xc4ddd2e10481699aaf8ce821b873ea8cef51c912e7b845ee9170fef44efdcbdc621037173c8bbf465185d8d54170d1dca7deb731dd810ee3779e77615eee96377ad7954f8ce731768319d35c42f3c5e1ae716d73dac1e7b)
(br 119
(pk 8 31 0x7f87498edca2fb779e9b0e9c98a16ef0772cbac9e0b9a36e1d7bbcf4b579c92e164bb3ac377f4b18ee5a4f8558e7b12af8eaf777a0d76937a9fdba164f92d69767702f4626d3eef7aaecba4b4ec360496e97baac9e02c342bbcbada3632d1dd2e670372e13bd11da9e5cf49975b474d0b39632d1dddcf7793ebbe702361aa93d8bd5a32eb7777bb1dc2ab632d1dc9f730c39739f174d0a73014b630ee373fe27dcdd22d020f39c6c4ecbc1d99c399dd2c5eafa5f557ab4435c364ee17f92143f49cb9ca593ec6d64b5510b68dd7b29)
(pk 9 32 0x2fcbaab429864034baa9b729272a02727e518ce6e7318f8ebe19ce705ee1de5fabc838509c67d3372d7e95d96be331e669f16b983c55c611adcba2daec94486b86c9d9572ee542bdcdad65221442b121f128870e5c05b3405b5ce93518d31af1b1c634a8e5bd58c6d7362deab912fc1e525e58a66ec708c1b8502d0485ab729f813ee3b297d2d36c522bd81b25d1534e6f7455cb5e8665ff9e4f34eaf9a20ddbd5137dc621cf25bdd890bd52ab351f57d7aab12d5af0edb71182162f555b85f44d3f0dc46734c74a6a4c08374d777a59fe675c233aacd3a3ec74abd566abebd55f3c1b1180ae79eef657c632f182fe5edc2ffa4ba02aae693e2a55bace4866b25535d617e6f8610f28af62c323b85f5ee1b17c28ec02bb4f96948b914824b4ecc34f17a4d776e3b976a6090bb1a7c7354a6b44f2381412967e56b462d846d10da2a5cbac9db9a2f8513d87295519d6686dea3ba5d1413ca5bb69f9ef3d91)))))))
(br 139
(pk 8 26 0x372637b37acb382e852df630dda1a7c334a3efb2eb1cf66f3ae84b6bd41e30ed83d38e68aa5c95e2d1bd436e86c8fc0783c34750db6c8eb745bb029cb4601f8d261a6e635d2bd3b290c71cb01fde972ce6cb3e9c311af3abe1d08927cb73ce7c60cff6732967429675cf3620c1f7720cea1bb2359b6e7b3415901f263a86fd4bb73bd52a8a388eac3aac37eb4f068971af59320bed7a626ec3bd69b36cc628c7dd1f20cb20bed4b7867a51f80a6e527227f7bed5)
(br 153
(pk 9 28 0x5541c291e29293b27ccf20c21c2bba3b62d50548edb2272cb3d6ee93e67a59471636b7b9c27697867db1ddd3f25127533772e8660cc848e058263a180b79cd1f1f569b8b5462d1d0fea9176edc33c7245e2afa9866831b946ab6e8f8ce6b4bacce64b1d930859b551aa3eafaea9362c86972561d0b531fbe8ce6e67a5b9ec8472e9ecbfb73699e977aacd556549eb10b0cf63f2dc639cb27e969e634a85813bf4fab40542ca5bcb35b1baf66d0ed52b302c531bed5f70752e06ca64fea2a737898f54abf642c84b72cd48ce4a3dcb113eea9cc7b0aa4d2e6d8ead1276e7d524a59a44fb866d1b4dd61a4e59cc1cc883cda521baa7daf8ba420b01efb016666d16e4ecffad33dda3790bc55f044b91be5cfb59abe73870d98697eb3f148a623429f6b4a5b64718d)
(br 125
(pk 9 27 0x9f54677acba8a91d5f49957eb1d0b19db352ee73d642357a7d8204a14ca474b10b1d5f47f198ce7834c6237ac73d057bde14fc51f63a15150dd9a42fec671cf10d90bcf3b646ac7ddcc74b8d49aadaec2716c367b218091cbae6b0eef1eb21018598adcd6233603d4c9e3113ea81766313966c8e414a41aeb276c68fd9aeeee71cf20ede288510a2a9e97257293b2dfe88572a7d9a7afbc93554292acd4f8f5a7a5a3e7beee27f38e7956c89e34fc29c2a2b648f91738163f25d4c691f4dd5333fa086986be94642e5fbc5df73d670698abe0b1760b8a9a3b3555e80b731cd6e792a076551f02da38503c37bb88fe8f9fd618d35559068ceafa583d36fa39e31f82ed342af5cd1fd9a6f33298cfd396653b29659a2c7ebb26f13ca42fbfec079694293bf59df4c8b4b97e2ddb89d90b6642db9674c8642a3a2b156883141d4d97e022db1d6abe111a3f21683f52efb1c91f221aafb9c365f8fc06dc7dad0116ddd4b81e354aad21b391fa2abf4c11257c552a9793074fb85d96f)
(pk 9 23 0x477dadc463a81beb63555780bb47ad8c470653e6835c8238fa28736231429c91c62959d06f7716fd08c529f788b0bcd5b84823ad830116c5e2dfb1b5ac3633beb1d467b20dbd60d76a080a78ceacd2d3907b6c6975e7ace96b4b121b13cbc636642b9a63fac944f11d4e6d774ceb0ea6c4df5a3114adb344f77c1188e63718089fee118a0b0ffacff933a28979be2d8baecc046576ae06778ed1a8a049b41a96dbb359850110ffb8a7b71d4e782d849ad6696d181e73294147cef369f93c26ecb6808b6ce86d2e42c50258e52c386d2d5f631a0ddb834dae484f75513d8659a61b10abc5e34537b4bb0c12faaf9ebaa29e9dee04d95a5bc15e96f1459b69f822f3fd75fcb51291204b3a9632c101ebf59258da2e3299162d9492ca4b7460ff4764a76e1f9a6ed2769b634141fac676ecb727bdc7f84235c532e1befe70fc05cda3eafa58892b9a8a1dbeb457343b4fedd065e01c39eea54c7bfe42727b6c750ff2bddab37740587008890e7d32de290aa6b7227d96d1f5a3177a9a3e18d6cee9a41202c8a3e052edbaca5c10834c8b766fbdcfb5bf93ec7f96e4233abf5e86c36b997e76f))))))))
(br 177
(br 97
(br 139
(br 119
(br 136
(pk 7 19 0x10f9b3502498bbec4b1ae7fcf48363c924bbbf924a0ecce6f7ee884fe96b503eb20a9cdf6b329ed8df932e6da5d9f26c65c34e967d48f4b7206724058ef7f58dc51e015fa5d92bdfd5f1facc592ce69f3c154bcf9c9891d7d60139f77a8f4bcaf864cf86c0e3)
(br 145
(pk 7 21 0x1be170d8ae0658252e5b9a92d6b0e3a7358f0bebc1717124d9e1de4dbb7c8df19907362e286666b41af06bb92095a8bc9dacc05e786fd617e1c2f8f03385825b8900d26430555c93af0091d6df5783e383b95c19c2f1cd38ae12ee9711782e1baf1be5b4be2c31c72b93e4bf2d73216b7218d49532db39fd10b92191bf64ae2f1e8f5b9965a3ff7)
(pk 9 35 0xf6c8d42e193a78f6f96302d4c3d5af722ac9c5aae6668f17a6c332e03e45dff8cbf80b5347993b90652ee6013b8c77d8c96efb41bbac398f4d8924e5e7c4f7f1c95f5be7fff1cb7857962e7aeeb7b8fecfade5c977dba4ea7fac8dc2c48bec8f5fd9271ceee74e1638e78bb3e6746768dc261d64061987c9dd0d6de4cfe92c5abc9356a764e1af807d4ab67c8e3ff9eae53458c565ea4de38c964b23663cb95c5f97abd361d3d14f3feb384c5c94dcc2390ecaafdc49c77da5cee3ecd4f5a3e3f136c77638d5eb4b80838e48e6798e21e89dcf8140eb77a87aa13eebeaf90d94f2c993507cd30d5f71e21ff11ca5abe356230f9f1d49405326790f9a77affef70d47a97c3273a1edb87bf61abc784e1689d4d157d30bf16073ecd135db1b8adf1c6ec9eb19da337ba15aa4dc269dfcc73b86fd33f81d8b255bb6deb4cc918e360db272cf8b46768365e6278c99ccb34c6a2bc798ef129da71fc646fc9173ec8f8e1667d6e17c799fa66f2dcee073f3eb2be2faf00ed3a3c6e433b5eb21fccce44cd5ad1cadc7759bd62f0a91ee6c7f40b9e808ee1ee7c73eab31785feb095ef0b570ea0e666b419c637dee7d81109cbf8406cf373f)))
(br 125
(pk 9 24 0x19f93178fb109acd4b55e2647f718147a721d0bc5c499fa9b3e3bbcf5d55f579692cb86a8f578755f21e391ede0f59edc5eb23eeaafcb1bc77731cd4d6a4d3967deb4135969bd1eafb11bc2e25976302bf92cd3bd55f2d47d06cf8ef6e1ddd10d94ef9e2d83789a6963a85b8f3451e8e47ed8478a978a36f81b077893506af37d0cfa2f0d5ceb289479269e9924e992694d163ad12f894e96a189b244d5383b711e5e978724dfec82f8f256dcf62c2f60b1d9e6adc435c19c9ea4b7c82f356faea39b723e5c39c71d13568cf479cc3e5245ccf03a899390d762034adf2c3b330f716725185d7537ce65a8e1ddc728c74df5d52edf2db35bc48e4357c7a4b5e1ecb1ca0c95fcaf8d6a34b875b897ec3acd147be51ed16da4a59693589a2518a3055e28dfc7e3d2d0845cbd1d2bfbe71c5)
(br 115
(pk 8 21 0x8ae4f598fd95f0ce331becae8fe143cde559293d5d4635025c89ef19b0055d7e57978963cd38725ecf028b8e75150bcf80bef951963c4bc73bb764570ce323aa551f257acba483657d9b45eeaf8327541809bceee7c8fcb8052f2e4cf74b8845725175925e4c5e054b393f18b62f73993db68f5b801a49beb29726ebcf5fa9258b4353248bd1e437aac814d4430b3458448be2b3ef567e36b)
(br 113
(pk 8 19 0x1d1b7f76843278abc5cc4190928c825a1aebc5d5f218cf3540320c2c34fb877067dca38f9f6173ebba53a5a59e364897696ca741b17d13ec1a5074a38a453d2baf45c170cb13c7ff06784eeb59ee865a5e9a82bd09142ee8494b5f60bed0befac01c5d287e17190b6d67bfac752182a9e1abec7af56d84cca2451d57d99190733101fac51e2c8bfffd7b87b1f3ed5cbcf17d41af526c49aca33dc65ccf58f5ccb58d628d8977eb6d9bfd0956af927f8a385805eb4a1ab45ebda17fe35867dcae78abe5e17abff457cd4df2521864e1d9af8a3e3d5a9bc3217fd0faa367e7c35ffc4ff5c53a17347)
(pk 9 36 0x532d42d1e0dfb70771cc439d0edb828af97b0e8e0cd0f5f7ec51b59f6191467a671f7ee3ecacc8582c1df593ac322cb3cfa936e108e989e842a124d9887b4fd385e358bcf7ecaf98f0f64c8f19d5c4d22d1e1d7df588b009eacd68bcb0b3175aa4cd60cd7bbd4b65cb8afe2028fb9604ee7bbec7b7a16bea9d39d35816e1016192c81f024167a2e0bfac17b305fa72d65e5a557a3bbc628558eee251bd6b30cf3d2d2549bc40aab8b88fd091e572557c163b8ae358290fdcfc66651b6d1e7ef553af5a28756ebd1be0f92dc996f8bb85f6e46c721a2a7ac588b4753a1e83b0e69c69fd6318a7ae6cfadd0f4fc85fb96fea8f064765a08ec1d0d397a2a33b1edcae5bb58ee929702c7f9f032b7269ac62121d628868e4a6ebec3af570968fe5a9813eb10bc7f757d1efa3bb92c8c70762e6229e4c2d9f1dce57af596a3d14bd9b23fd65addbc7bbed5c7ab71dcdf1f0338eaf7d968f5cc392d455bad2e0207170ebdd46cccfcd392a1640321817c517678b6ac4bbe5eadb4105e3c05833df1d7a29df76668f573efac07453b5dd1d58917bd68fa6d7a728e0957c3f3bb3e7335)))))
(br 135
(br 153
(pk 7 19 0xca64a53ac978a4bc798c84518e98d9e0ed2e3ba3e6a10c651ec71a9be7129d398d146c393d6836dc1a5710b5751b9169463d5a8766f63a5ca4c6868a87815be51c41d3a8f8f58eb7b230e8f35875eb6ecb0a432dc515ea49f758e9647b2011a1b399ad66f5fd0e516312ae01f523547c7d6fa2b230d96409ad8c832568a5e49eb5b90ddd966f31c57d7f)
(br 181
(pk 9 25 0x15d161b1fc155dc751e9ba7ac33066f494996ac8fcdf1fd2565268337db88ee774df16d06dd3ed65eb61f16d063dc65ab31bf5b1a089374bc028f486d6972d7dcb043631a6f02d15fd4cc42faf31ee22d070d7dd1916d3c1b4a624b45ead81ca250af4327359885ad7ab8436b21957aec7ade59f592a0c87f41acee574bb7494e125b2c700ad4556ca55e626f218d22cd5c36026f00f7526972da63cf6ecb0bcae7329708ea6b0eb2e0d5ae29bdfcf51beb48359bd63f56cd48b4b33d8e73fb4e90621696fe4d4bb97b1d247f4f1e9f4324f06525fd363d1f8d2d2cd0c1a27a1ab8f58ddc41eccd6c41a1a4db8a558e4f1d4774b1e969acdec41a4186abd3721b8fac0eeea6d672d4bc68b2fe3bc1a5dcf5d3598fede5317a0d48fe9775994e9b63a3d71315ea285eb494876e478657a1dfd616854a2a581cc6d6624347)
(br 209
(pk 8 26 0x418766ee9d6af10814de29d67fd2b9687ec6977858af63a7433496892ccd0f449a75f49489d02e998d3cd6c38bde78d06b1a0c94aee60fd5d8cdf753ead29349b7145896e86179be8a19490eca15abd65731720d78a758146a43457fe8ee468a69c7a2104bff17bc54bd50f35af52e3b8e56be8c59e1d852a3643f5d4d47353b8cb4dba8c1d418f516592629572786b16434d99e7ae490b3f631eb57731c2d673141ac5fa456f3ebee594ea490b6b7fe524f2194ec9d90bf72c4808e64c5e92950ecd68f4b45596268cb8d65993b77f)
(pk 9 27 0x1f716a7433519fd2cb489d3979e4d375262f7acaee5f845e8d6d262f2b6711fedcc55e3ee2d35be923f86c5eaf7acf5b5bea792c97d6a522a035961cdf12cbb9be4141c719ac681637e4d2416f1f9e3d2da6968f88586bf634fb7347cd6a647a9acc77834eb3ed9effd7a1f828365c32592d96dd3cf067196a5ccd1654a58eebd0a52da28b6494f43279f067690b5ab32cfac85ccd02ce7f4a7453a5e35d0abc94328302caec68f86673ad8b50f39b857a95531dc80c3f1929788cf4f048768f8ae80699a8aadb90955d0c7d97a5ce69b216b54c7a02cb3ed93ea1b79f60cd252d0c9bd7a1d2e2ad9451493536e56ddd7ad152e4f92ca3e373c217207d10710333462fcf2504eba1418168fb7cffd5b4cd459f61a4a6fbff9208922dac7235259641cd80b3956de74df9306d26f3c7d8a1c6ca5d065e35a2d9e56c1b25cc6b1f7eb57c616d5b430bc459a97137eddfe644b2d37da202af947d7a571aadcdeb28a5332f12198b5198bff47))))
(br 143
(br 101
(pk 6 19 0x14d6a6b278d0327fab92012f1664e3c3a53fa02a8c0193533485e8f9b30fbead0fefa3556a62e55933699e89e6fad25a2f12edd3897eab1a449f1c973fb14541)
(br 119
(pk 8 30 0x15f1dc9b96395129d5b3dbff67d2e4f97893e6564035f2f3333cf0394efb1ba9a979956c963c934de385e17d94d89edd333b49335b0b695a731fd42f26627ced8a24d2fd0c70cb2fc32c75d9da6f39311336db3e59433d2b64f0cc95697fe1a9b90c939a3639bab461fdb2dab12e4d06f11e8eefb0dcbc9f25c44cd696d824bf55ccd18e5a19cf9bac24e7a26adb272639dc87cd38b64a63c7887c96afe8f5b44ca0293558ee373cbf6e8bdff9719212c996b1c9e7d769265a69cde1939c3e63b6eac63ad170d73e1bb3e4b247db25a7a6d9ecb526669278713cb5eb3261f4cd1bb136d27ffa622d65ff95f5f9269b96455dd2f15f24ff4fb6f3bafb55e7c922f4b977f)
(pk 9 29 0x106a3b27a4a737d9665d1f24ceecccd381d90c67a894e4a007f514778276a6c512f23f248b321ff51b3ecabd042a35a37b90229ae673305c269d8e25a6928f33eb47469c94eefd3ec132a78866381cc48b6a310d3526922fb24031359e1d1674486075e9acf69e4a2d08a39905169f76c53a2978df928f4ccb13d2c0f71c06ca9abeeeef5ad566134a2afeda2ac71dfd3e908b6f4e9d4e48b629a74c84f358f4d915c8cf47a525964a7fa4abd45391d1702e960a8299a3b96a0d9f47ce5889a41279ec6a2d9a2b49477598bccf812cd3fa13545260c533fa67b0e3b8e96664ca72bd316e9f493179a89f2d667ec8d564585f2c4ca6d01fd9f5bc9b012e6290d15114d4872df4945c45171edaca355a58c9f4951eeaebeeeba733cfb2d154da4dfffa81cfa28cb2523eca191aeadea079700a0cd3b448b70a5d5f0ea515f9948337c5b7ad28d3c9927ffc97f)))
(br 145
(pk 5 19 0x79e3412db61c86734a049ecc5ba6b4519e05a65fad43a8f28c5e523f)
(br 119
(br 151
(pk 7 18 0x634c3fb3d4cc67f1a7723bd7c2da98668bf23e5133217637f56c15312d0febf521cbfef961cafb9c987f09cf8cfd7d26a705ccf85c7a1fc6bd931af9643361657d3c2db74533f81ebe4f939b194968f469fa11da3998e7b12adabe731dcc5be4ddc7)
(br 171
(br 153
(pk 7 20 0x145261b02ca7393782ba23f3771bbd985ca75065390c7762d6724713d70e68ac85d29dd0fc5ced455b692833d24acb1dec24e53af67da8b1cb47a2eb72173ba7124a76775bd66395389918e2df61c0924191d3a8359b125953b45672d3a1c62d8f61cafeb)
(pk 9 30 0x2d349dd8b43cd6dc5267324dc86907c3b8c9f67a57c5c399ecb8b4af929a8336c8690ee3daffa87a499ab0fbd4b5a719f2a2c59ac4ec04510e9a5eb97732f926589d0052a4c7ac39ad0190f6cc66dcc82a5a9f23ecf4b4d6c51d63e8964cde7d3b81c93e9c87ebe89d1ac264e38ebe4a93314f0c732a2636b4b9c85c2d9ead299ac387587cc61262cf0e2f50f94758249489d399bd8b10a1e9336ec949665c2e62fe037647f5f04be5447ac592e374eae19f1ee33781f2182af59cc6a7161c02ae01a74e42e632bb16b4c76920e4cc54e67c325743d06e135994e672970b95f013b58e4c17459bc3ff8fd613e3d2e459bcf5b5fa81af87cde7a377592d2042ec3e72f5b3c07637d7e5267f1dce45b5999f3553af53b486636524cdb510263f58495f4b95f3d1ddf6c462458f50b635af6333c3eb20cd3b45134293312cfd478ee2d1d2be385147c987ab23bba734efcd7cb3ea57c1c3d430f5bd66f5987d69b8d15141a4c833729cafbd95f6b1c4cab314ec7eb0ec9))
(pk 9 28 0x2be57f773339a0c3315d8deadb04fad87174c8d21d66643e09708d4e74f53f788ae9f21d87f2526fac6fe0cb742db85d0b0fb0ef58666eb4e78ba78f01ca2c3807d68e7da3d6a5c53b26574921b18e2e852e4b807bafe5a7306f0f8051c43c3816ac67c6bb281702bf0bca40ef586cfb020e2df17a4c80c0648696678c1c813aad1263316d5c8f3c5f6c6cfb581ce631726c6fe5253b4e7740e76fd22c7a2b88b7f03b18f4d394e02f5f02e66d60d7fa7df52d29af3a749499cc6aaf94be9dc0735becb97e3f8978b2f259fd15926f1af3e498c8ff2e1ecbebc6b99a7ad1cdd3efd4770bcee96e3c5acb3d3ba0e1ff8718d1c602bf26cbf0c8d2e2f62c7a92af52cf33e5a9cbd5ac28b581dec3ba5facb438c902abf100e6c3bb9874fa6e348871e01deb678d765e233c0e6903ac938f7d25e1f3c5da7324c15dc4771870ab4e5a921fa018d6074dd7c511d56cbf2b6af9be663d9443aaf82a8f788d23f57c74f)))
(br 120
(pk 7 25 0x7fe19ffd0657ca294e451733ff69c22ca55f2b232839300afd87c3a352cb7c1978e7d1f04cc6a1b9ea314671264080fd7ffe83219487424193f29bd8fb194189484e6c3e0949916e129ab05e5842a619977f2bba56d4d11fbff254be4329ce453267323a5af48b4f3d64be0bf8af47edc4647f9d61b12c19f63a636245812e425f32652474b63c78a33d)
(br 151
(pk 8 29 0xc93364c63c5f45ce4fab32f9943d2e28dd48fd92eac48df9757ace7c518e6664bf81ed97abc7186474771bf2a4261f8afe22752ef7508fbfcaa0fcf23e3475a6d9994687893a5c4c810762e6fa1ee9c8e972f7a8cf723b85e67d92d8f0e226619b168f47d4e5d434d91ff3e97390b82a39a9ca34961f31ac817e8ffe78f4b587a612a5ccf57ba757cb369cafb9532bc094ef75fc7739968f64c17b199f93029cabd5f7f623f988652e8a57b9a3d1f392385d4806f49ec7)
(pk 9 39 0x84cf2cc656ae9de79443b70b3304bd68f894d4150ccdf06ccf010a3dd19fd0e893b5a834a8d9869201fac151eb4aad9ec1bb53fedf07e16fe9cc131e6a5368abc6fa89ed9990d3c5c5aa5627d840317058ea52de7d830d10a34cdf4f8a8b60a99ff46b40362c4038305ba7b678c7dd094e7c67e3d5f657f41064ee1cf5f9f76587d7b8c39147652aac55d9351cc79b6d6526793fd4350d46dfdd125f22d2e6f0280b191713b4f95796b5f21fea36f46c9480fb5accee854a7870116744a4e4f9378655f2fe0caf067dd3db16c3809a5fcb304751dd64726dc4faf596450fc03a0d442f956d76371075f1b5aaad292f9c4ff87e0438a2c970dcb05d89d10decaf9332eca3d694ca9e37cf18356c713d8b603264ba91d497b335bfb1d0648211ba28ea837d32af71967d4fb78f0967169252518eec74b31c11d05d14f5365a2f))))))))
(br 115
(pk 0 0 0x0)
(br 92
(br 176
(br 139
(pk 9 26 0xb3a4e1662c4d4784e73326f94e37ebfcf2786947dae371f84f9123b4660dffcdf347dc6fa6a4c176f395a989489fc8755a4c0c275ae349be539da47596e7d5e5b0eab39bda299279bf9989a9667cb623a9d1f4a85cb5ee935a7cf168eac4b166267c66f77e5ff9be0c3f59f1037cf7fe3787080c4f37a3e1c2e8fbe8746a0db7cb3ffb1abf8ff5dd00cc88fe7a998c3abf3e5b2bf2e59570b7d087ec747d2e3b390ae2de7cce3947fff1093cb49ff9ff8f394d703e0f13b591723d1559775bc188b8fcb23f09e3d6bd777746cd12d1695f0e8f8761b2162e9713b33989c91e9effff223caf9f7352af710ba157a0df939a3b239c85c176f769b78d440b9f8545a63cb25da8761705fdce4b5211ff7b18f8967e86e218a84233cb5f712727e4b016c5da278543f1be0ead3dfd78a4ad4079091dffbdf192d34f74b578a24e7cc50f0b82f6a0ab123f396b05bcf862515977a8d2cfa347c07cbc75a86c3bf3f8eccc12dd68fb3fdddc4296b57a9d4c38e8b7f2788c9df6968f1b875eb8f646f788851f0ebff2386df54e831eb8ee42d9671c5c7dbb4de217899ffa1b1d5062762e0496c4cfabe021b47d06721d9eb66549603fbafac7454f6f13926c5b7)
(br 125
(pk 7 24 0x16a61f9a022dab69903f99b1eba92ab48f62f133e630fef09eb5598577a8c67c35899c45cfb5e7c347716c9a27f342e72969706ed46fb3c87dd4c58b6dcf59a212d57877ea490ade12e4f5bf45b31e6d24426533c2dcc9679a721710737152ceebeb1b7)
(br 104
(pk 8 32 0x388a47fe51fa99a6292678a36e8660cdeedc28d8f6e6a570976e62af82aa5c2576e2ad9dd354f11f160dc2852db6ee1c4faf16b9d5acb72d8d31c7cc7cd3ff0280b1d5b3b4754185a545b59c13ac68f7d29d3ac1a42829af9edc4631f007ff67a58fd248f4f0df8f7b19eaf63da8b51a8e147f48fcd004af32eeb45061b59c0f9f63e2d9456a7b3e9f8a30ead53c03cd02a58064a901bff8e26f4986c754ecfaa2b393cc38cca706b3c5a4db53d8b603f2464f1f4bb7ef)
(pk 8 32 0xee013f01bfb6732b12931bcfb573b5ffe1316c44f5d6127079de73c9a827bbbedcf70935a283276f0ec7fc2318b83417295af6435cff874b4e5ea0d97259aa0f85cd1ed1c1bb7f706c7f873efb8bbd97a874a357c2e96c66f92ff973505a24ffedcb71afc205a4936d216ede1ae7fc2ec6478ef843fc39f9ffc6679eb3a320d5c2cf08749db9ac3a9af1ee5404bfeb7288100adc1e0edad166477936dcb52aaf0f6536496e4b7dc5a0d8b909a2ae598a26df42e5a51a4fb84a08b7198f9a0b636ad9ad753f0256ec43f0b95ddd5b99589058b73163afbb1b9ba25c5871c4e4ef6539a3155e6503cd69f6a037165a8df6fdef6d11de5b6a9a7b9a5cd7fe3fe9e3109312a385))))
(br 140
(pk 8 26 0x9b7d6380f9f1ec6f4d246660e199f86f873baa4e634850149293a8db1aa653c21ba6b9a821a39f2eb578389de1cfb529b4947ce4cf8cf4794b7c3f470ea3ede2f63c9e878846757a4a6cdc73c67c3379fa3cd429f41a6e934cb5d9f19c67bc53fa51254b2bd0ac70ef4f1b0eccc8e72732941348372d2557c9a0780b7866afa9bc486fb25f44a49e017dd5a27b4e68f9e67e7d2c0324cff089b323506dc4d9b96a1699290c8fe28f3d8c3a5cf16cc9df1e1968d224ef0d02bbcf8ee7d8a2dffe344680e4fef06db973ed4073994864a3735264aa6ffd6e3cf4ced9ed8b33d2667d93bd55e1683b450f6646217082cef62d322d8847fb896e0f0f78f4cb72d5357d1ef53729398ee35045a963777885ea523b9e2338c1d8b89)
(br 180
(br 182
(pk 7 26 0x4736cdd648ee6867e92a1ba6d7c3a8faf4e53696734df3f66653de67e4819cfb75b11be0add14ae531f9ddb73486e990ce3536477ff8c0db767d5e9bab3efb96eef1b6936f0cc78df2d870890dbc57ab5dd094f180b8a109f95c92c49424bb71babe63f105dcfd0f2d73475b23794287a4a999eab30eed0d46f143577e396bad1425abae24ef777ff3128f9fe9)
(br 218
(pk 8 27 0x19f77449d5ee6a999227ff253930ec4695d57a9647bbaffc5f6ca41b563bede49d3046f3e8e2ab47c973e348dcb9e1bdd56b181ab37a442878a7ff56cf3d3d75037a424958dee27d5ab823ae78d2cfa9775ecfa24d4bbc89d454b889190ca157bfec629bab6d873b98d892d7740f7fe49627dda2575bc521e5a4f2eb2e79beee94bcf218e6c894d1a4f6994933fff9dd4a734caf4795c0a72624640f26a599f620c93b7df73d8dc9435de3ba5cf1902ee95d1cf86e3437ab3da499f4f39a6538799fbd03589265bbaffc1b9f27a1ebd284a506dc7d0bed93b2e7a098194e965ac63f7ab7874fff8949278ead10d2920f0c942ffd77)
(br 98
(pk 5 18 0x210d4f78ab6b34425cf491b8fd1576824d6250f0596bff)
(br 169
(pk 4 10 0x2648653973d04b46857a8cd4529)
(br 212
(pk 8 25 0x4711c1c86ab1b8434ce27a5dd2e2e6ed98c918cebac4ec89d8cd1a111e4c1a15d69e509ffc133f645d6072762eb5dd973526dd62141284a42f0f5e805f78dc9ef74134e475ae28a920a1add8773449ed89d96e2251c42bac1adb7fe6df4bf3dd6f22bff0b9ffd924cfc424d290fd3250acbcea591c6fde1d016efb77b84e82e4f7356e4d1a1297786a09ddc0b6f33f646f935eb270de8ec3bbab410dbeab56d6e24e19a66d23a5de05fa42258d0c690702fd2cfb1279fff8d5580b99db7b80e9e13dbdff8dd32f73fec4973d156b9a0c96c435081ff1b1e539a76f29457badc9e64e41342bdb3acd77)
(pk 9 30 0x14cf7f65ae6f04079652b77b8a4274534cc342e8a31c14505889d28b9ad15bed81b6db78e4fd2b70730316dcd6888907f0450da4d201feca19aeffcc7324174b193eac1cfdb68942ffc50c137816a668abb64e5a4826ee95d619f6277edb68cd03e240725203578939454c48d1f4d71c4247b652b5d891bad33e43adbb850ace2143fed655c284a252070b9018e21b912b76daad3234816bbf3a3186e4495c693772eb5dfe468aea107463fa464f15ea375ba85b60cea21b20bbc349bdb0ec1f2de2ee06d42f16db12e1d6adb443bc667c8b69e568484db5a4266a77b14f4cc68edfa95ece43d6e1fb7bdeac3733a96d157c3263090bb6cfb35c3b5eb3e8a21070343d2c4b46ce048c876737f492869355b39e5d5892943c49d69ef10d897b1beac6fb77b975bff4c82c1bba515ef675322756e1b20bd9368b5e24e993772ebfcd77298de0594e4f2900fd23750b3e19aee0395ded38c9bc4a2975bf26ee77))))))
(br 196
(br 139
(br 182
(pk 7 22 0x7da292fedb1f74ffad749b0e5fe7c8b99a1ebd22b0eae59f73dc33509568a4d778758d7a62f75347d6e50fe405b781ba6f3e0b4b2848b65eeab1b199d34b21942ab5ba2bdd68b49ae41ba4d9379169964dfee571ccbedb02d9f36ead26c9c0e7e7c0e0b7bb771426f21)
(br 218
(pk 8 23 0x531b2eb7478755f08072e966e1f82d2a0d42eb7973fe32089721fb0f83b2142df56471497d1535c8602c641d9a10162256bf770fc2e1af70894bf420767e4d57a5bdc1db1315dd773ce4dddf95080d7211d87e3205adfbc1dde9689533ae6bbb1e11202cce0d19559df5e61c5b2a0bba018b6ded73be1655cb19f173e16469d8e7b84427e195baf41db921e6747fa85a1a62fc82ddef57d94ebf8c3ff0580b29399d7a73c225ddcddc2ee050b9ff7a942ae4b2d3030b96ff41132663d7d7a2d97c1b9f636f)
(pk 9 24 0xc9d4eaf058cf5dcc9fe67cc4d305410e1fbacbe1b8286feddb81dc5508a29f675ae16bf2bad9e3c64eddcff919b872cede430abaeeb34d6e0fc5df9a5591ea3f647a7b199f572d205ad70edb787017140590a2c1fdd4e6e32ba08157a5a87bcea3d89b523364c990733e33f151cde6da3d5f5906d368f6dcb378743fef3bf9a37814df4b37199cb98866c6db1a6d8632e299c7605e281d8763bceac916d48ff516c64319322adb73186cdfee62d6722ad4b4db9dfb626a28ec8a3270b7b7cc63f7b8679a6d9cd3f4becccde170d4c9156c78df49632d378b6510722b169f5dc96ef0378b172d5e8fdc9d4c3aac9e1b16f877de24c5ace55f74367524c01989af86f5e352ded4c3ad2af5b839f9276713a3669144342e2d33fdd5a504fc6a4d4be1b5ba4bea656a8613b435a5895bad5254267c2e1fbec5229ba1e32703b0eb57a4be8b4c0bda46c07924905f170b2befc92c6c6ec48651f3145b716f99bf32661d655dbe7b81d8de1c868f534bee45a3f391c8d30fe30a964df62ccf9ef0d19c07510cd56c64bb16fb9b22f9e4bab8f3c360e48cc4e1c8a5122d355bcf0cedc072561e998c3caa2a18efaffff6c1f)))
(br 125
(pk 8 27 0x692cb9474c3fc3ad52af53758e42c7804a8d8a3c0b4cd23c54106c991ee57a7893526fa1a2e1bed7991c234de87bece536957e58e355aa3e6eabeb46292df249c7becb0b5630a92513e8bab697cd1891d2ca60f8c0d4f20f9aba98e86ada649525f5424789b0aa6937347f6400a478b0a4a20c5a6728f49b15aa5af58d1f59135ba67318bd8fc756c0e723b6bcc3c295f224c39cf09dcaf352426fd0ceb58d06921f8d017f22139a606d87b5c425ab264e72fb2d91e47a776bde00eb4cf0e88fe7fbfea4a4c3677b957de21725d89f658c525e3145b7a28cc38ea3e8f4db9a993933ff5063ed94af791e34b2cf4db7)
(pk 9 24 0x1cd3f7e56ef72d5902d35c2ec6953dd246cae7740b1be36475d5b60dc2b9a4a26a493c9514b6dc937747606f741d3236fc93c570a84e57e2c86112c498f0aeea543315c2f149b31ccead13c5cfb64124a628a95b707ed4aee97c0b769872d2a21b5781d4d6ede7e4171b4afd8f76f47874aeb72decab64d377734337ff061c3cd993fe5a432fc0ec3865dd23b6d14124a3498a3d6f042dcde8f2e05b185b6effc7f2243fdb06834df8e4bf4b76dd907fb63606e175e571bc7f4d152a8fb9a267ff823cf47866991a51a689516c3b6f3cf0761ce6d7b1c499926d318ab9324767fbc4673271176b94b1e0c9907c478eb2146c1dbe7adb705dc4d57c7dcdb52bc0dd787647475aea7d319756cffcea23c198919926de26afd6be78fd254f6fbf3e0d86662e7e5767d669896dd0a1fc7b6d1f63068e836b624b0e473746a9454d93c27fd0d41929ba1938bc798785a144f3556c327172d8a0897261c6c8b6a56edc4f924b47f741ab)))
(br 218
(pk 0 0 0x0)
(br 192
(br 182
(pk 7 25 0x45e9266999f14428f6da4a4df50a6e80eb34cdce95701affe7ed21bbf2941a74d973127a49a52cff7777e5d0ad31f33ea6135ffaf4910f79d08cfe326c6a3ad26adedbf3ff99f2bde95e8ae4453742bff3a8ae92b3ee06e774b29b36e1bb3e02c6eefc63b815d0b3339ac94a3ebd0f7b63720342ca4fd2dee7b9ee963b8f78e371a73727b94a6dc27ba1f657b6edeab)
(br 230
(pk 8 26 0x276193f4c52be5d8d7a6e1094c1c5d8e1cb332196e122a681d8b0450c28e9829e878ec4a53391ddbbff22fb8b5f19ca5f4bef14da247e7b6343c48cb9e4f4be5099ef7638eca5f91a2553b1b8ffd32e78e7c92bdf91d4a70552c7e991ba1e4f931ff93db75e3f4cab9b692eea0d5956ef57a98df3894cd43f621d42addffb0e244bfe0759d2f96f6949558d2531a5bec50e7ab892db7fc9dad24ab3a4c9b3aa0a282e7c74a19b694775290d1d6f3d8729c5cf3e14c7ef7e5ee4cc993c4f97d0443142857b9cf27ab98e4b26d41ff9133667a0a48ae9ab23251ff7e7e8a797deac4b850f25abf939998373e3533f6e8f0e94fdb75925de7e6eb193f81ca92fb1252cfb85e7a094367149e29ffa4b850f1fbefbd9)
(br 200
(br 86
(pk 6 21 0x42cdcfd361fa786e86b4837eabd2c316fc64d410dd8ddcf1cf27a5f415336ce2b390fbc977a5687f262c7ec62e47a0b19ec246d8d990de346f56ffc6ff73ff57)
(pk 9 30 0xdcc5ad21a71b7bf28affc2eb55b99f5788f6da3ad8b59affed24f16d4cc5c53a10513ebc05c1f037a9ea05eeb2d4a164e781a50a13aa29ff213a42e3b6af058a109d32707507c5a5f7b95e5b017042d8169402fc0f3ede3eabe0b16db217d08a42752f8c45de24d455e873d426b4d7b3d772d7788fd15668854ca759c862daacf62853d5c0a96efff93c98cfed9ccce8fc2e64eb57aacf643793d6e7aac639f33aa6659c5274a1770de1effcb39420e5a49386f5b1beaf163172cea7fc7b8b6a159d1eb71a59d2f92f9cf2e2bd45559ffdb0df675baca2bff1d4ffc10e792fe321d60b0dd56b5f514cd19a559f8c62bff39eb5210e7fe4db63466ad4b3d58141779716dee5ec7d64420d59c756dbf24f5ea09f9576e35c50ddb6b797c9c7fdde850d7badc07c5ad50c5a5bdff99d5aa2c9ae1ba0bff8cd7e43755bffe4e45d78cf07e43b4e390f950fe9af5564bfb887de62e2873c6fa86bc57fd826ebb2b3a881ca13fe97d5b2790dbe58b31f3325579f6167d828f9cd6e781daef757d669b72e0dffc4ab38b82ef7ab2df5dc8cd07e4affe335b7c9d6b263b))
(pk 7 16 0x3b190bde9928d9df9e9413a54e50a4b1677e3edadd19a5136e6524cf498d259b60bd58d3123ac49ca2f3ece852d2711335dd67b76f8df4f171ffc0b8d10d34a72033167159c1dc9fb83421278ef0e34e393a9cd6538b25f7a0a498b1c5b65c58759dbe0fead6ae90a96b145afbbd471054a750b9))))
(pk 7 16 0xdc0e299ba786e2e4d22ed8393c8b57f495f041a17b77b8e98a0d058246ff536ada167b374a437c4cfb1c67481ffc8cfe35bd5817e95791697c9505cd7badc35f9b508b19935e82f0f)))))))
(br 125
(pk 9 30 0x29adce74a23f35af5e2e6c57aa1e8a905cd2ec7375f68fb198c8ab474b701d51b9b15070a4a7b39b1f219ba9acf96e9364c68b64631964599084625b06935ead24316ddd33cf5b588e9302418f37b3e87a3e0531d157aa990d7a5f928d71e7e319619f14a72790c9dad22d80d992ccf0e814de39ad47fda5c1b0fcb4e796f9fb2312cd2c0a3a67acd79363f73d22df6c9747df705a331d6b16b3179accabd454c7e84205391d5f52c3e8ea3ccf03a1e3559ba259fecc8c8b5ea4a6c7e728f8ce56f33f59f78c5b04eee5b107ebb73edf73e970fd97bc23cbc5b6f6dbbac49ff1d4fa36621a456fbaaf6f0bddd61d66af536669e508162cb792479899c0da9faa49881e8b29d073983797a9aac7ff7d674a4cb1f65e8e7d7ac657aedc4f925780b131d9d3464217a5fd96e9a7d3f3ecc556933299cad98934423a7adcd687efa5ab317934e68acb8d)
(br 108
(pk 6 22 0x675afdd8e63a390d5e1cfafa3f9f2503d7a1d0496a8c1db2319ea4e57c17d242e3cab538c5e03bd23fc70482abfa02c28b589eee49a29b7)
(br 140
(pk 7 27 0xcfa4acc97eb313b6cf9646cff9e7d1fe1905884d392de79a9268b169be6f66621499916f773e96bc59d39a5c6893355277cd9892f15f1b8c8f1affe31addea5a434cb0e2f398d3486ffaccca33745e69dffb184893df04f11d)
(br 139
(pk 9 30 0x1d61c8ebb497a91e6740e8d151a81e6f22d262df9d1bfba3abff3d6b743feabc02adb34b86fbc324b31d25e2878d5ff999ad024bd18ce3ba091d19773c96d620c6c6ace9ddccea5cfd15b20f5ad054b7354d6effca6b7faaf4b867bdda7784e83fe4ec3fd89db5a4e78b7d676b16ee7a0805ac02deb3fb0de015692edd4efad8b0c8d526928245ac8ddd5786fbc167ac063e491fe7c977a730437329d44059f064f16235418ead6108d95f4cda1859062deea533e1d2d02e5878f749ed65139a38ccd4d7a83578d2062a201abe966793df65a59d8ad2e84db2894ed9d068e45529064a3a53b1f18f06072d742fb27aec34cb7ffd78ce47dacd9dc962c1561d1e12347beed8372e471b604d4d191f8eb4b300d7cb757e5a5d1f1500f02473f11e040e87e240119d6f7492e63c7ec023b8c02ded8eb4fca6bdcd39458762c19a4cee2c4884332c3a63f8b19b89a9a38f57c459f89a2244f43d1caf98b90e47fed8b58bfa638d81d939ff58d)
(br 100
(pk 4 11 0x1da3f41a140a85abe82a6fa1dab)
(br 69
(pk 6 22 0x87e9b337b3755f631a606c5b0e5fa64a3344b1a51ec9b2c3a179350ab343b9f4da4a0869ffdcd)
(br 153
(pk 7 23 0xf5a49eb4f250fd2448c0b1b74e5f60568d152596293991d2fddc4f932d43cf596b784add85819a776cfdf76d84fc63a638567d4ca62161ddd62c3672509dd00b7fe864032429a2c9953252df7d6537323806dc51ed838c9c61fc289204b528d41)
(pk 9 29 0x1bee5eb2d29c1abcdd239cfdc6a8fb3e37a505abef69651b9a4d0eaddffac817fb90cb4fc9b16fb808b64da199e14cdb957b791d1f284058c9b81ac8d8d2e4d136c835b2926f4d9f5262f08bf5b3ec3865c9370637a3a09fa5c93ff8deb76e2b664f700e7cfb5ac3ade589e92857feafb3ef0a67eaff7219cc8edb252d28c3affd32b7593484cc2ccf49b1c328f4cd33342cd1867bcdd24a947bd8a58e99a8556da71f7245ef7638f90ed92eeb12ad8d5b7ea217773f12fd6836d8655f0a5bb9f878493f994d01d1c929434ffe9737121e349497a5c327afd4a17fe2103fd0083b247e6781e7df5f88b37ae4b12ccafe7c670b70b7fe1b3fff17ace78c59a1feb258ff59192db8b79666901fba7af127322d68d1f6c8fa5e4d0c8f7252e217899d0be3c4d627d69c6ff54b23f18d13fdc624d21f63acc969e9b00a5297b836dce68fad1be0f23116066cfbd6731163da7b33c734e1d9222fc52efa34c0c02f59a89ecf9a4db49279bfd53649017deaf10a58d24a1d31c637c5e7d6ff72c92c11368f03c37bcc734a0abec4acd8d2c8b39a3eb7cf)))))))))))
(br 174
(pk 0 0 0x0)
(br 74
(pk 0 0 0x0)
(br 182
(br 102
(br 119
(br 164
(br 106
(pk 8 26 0x2581f2fc9ccda65fb3f22f8a96e7884e953ad512046e1feb3347ddce78e776626bda355c3ce939aa14f62e7cbe1fe1aef0321ed199c68fecdafb671d2abd1a7c9d2deaa1abec1e25c3ca321f5547ee27dea24d1e7f83fdcd66159f6f6b35de59d5267e8e71e0cf1515b1c0aaae85b403e5aac9589551163c3cab97c626d2a77cf3be486a96c5f484f02aad8f0f37fc8fb32857420794a448ceb34b2ceb367f9ce3cdac721058b4b988e01a7f6fa6f57a49ec979cc72ddf4cff87876980835dbca6564f9dea11ec1e62f9c1ae6d1580d529d3976d664fab63f73949a74961eac7b0d73722a8f2130c2b4b27ca74092db88158fb71543d1e43ea9a86edc4058727dcf5e1b664424f34e67fc79778e15e1986332644e0d7b23dad269ca36dd791f892bd35cd03)
(br 113
(pk 7 16 0x18888acaa22852653c95cc1aa7f483251b69d209c7855349789e3564fba47ec327b03176562158646ad1ee9dc4c73ee3d0b2957e7c3525f730ff0d80aec0f29d58e724c34a257bb16e977abe8f27ee221fcff3876a5f4f03deeab6251c15c79edde1b0e8250a212f3ecc32f3dcb)
(pk 9 29 0x293bbd1755ec55a79f023b71b3bfa5e7827377382b527992ecbb5271588929fb8e539daaef59a676cfb19649a99f024a293ee1e3cedde3cb14de07768f4b03934123774bbdca5503bbd8a653e48786aff846aa9961dcb56779de8b10f67a9d96c5a38dd3a4e9fc9eea725eddd94c24f18f1b92d4d6761c8ee504b468fab4c83c7b5359a2b28c87d690104e9eadaac97e89a67d4dde2b2eeae480a942bc4b948e03c33f44f33392e556c941215ccbb467c67fb6f11e5b4e29a64e75453aac742c0a0929cdf03884e68abd86ca64f90ae658937a1e40607454dc0d67b696441127d52ae3b4662eca3c72917d69cc78a9018bb93ee4a3a64814b3dd1c9a0777ee27799f332371a72272a90aca59f7d03e2a5e17b944453b949e021910946afa2a4fb46ed0dfbcab87738371161de7abee75993e6a93f6c8eab01f2cc5fbd798e43d35672506f3e369bb712cd221b9cf0641c4f9936d5e4ac39ff37d32f7551d58927bf20d78786c35d19790fab851769e5179eb3b165bda436ab2adbead8070e4ae50461390e9a3c96127dcc915fa22afc3)))
(br 140
(pk 8 21 0x10fa3ce55fabdde818567ff8d8e3d4919267a124968f43f5f8bc75d184c8ca07ddc92532c4cb1d377bd8991953853efa73a4f2e1eb13f9318ff05652671ebea1e04c7762bd0368c6a514921e045aab4ebe812a433ae78c5b2e3d5087a29de58f3947b4d86fa5373ae7288e751d7264b9263cb893729aa9149a76e24f56df67b26a5ca2c31bd78a75a2465b685abc7a1f205e3cf805de0cdec565bafd8b29d935db3fc37af4936cb46eb31587fd0e4d2415a61a8ad48c496b58e012b10bff2930f3e5b8ca499c971a719e76f)
(br 80
(pk 8 29 0xa64cd5aab6d2e9231a1abd55b66750b0ff08bdabe31e18acd524538b2ec8bd1bc44f9450b78a4fd8d1f8d924cf6b46d048dc565b2e23e9b1a99abdee1198d7edb4903d983519066ec7b1cec9cbbf38e0383231b34cbf2cdb9669d0656412ab079648b47e7c807a9d893ff7649a7d03e718baf2fdd3bb9eaabb6258d8edb00f3d40d2ee858709d670ff4554211852a843b6fb29618acf792c64b8d778a4c75598d897e9a99adf9d87742af893a5db68b7b8c6335621a066eeb387f966a10d8330a42e2d760f79c8186d269f2ac33d3897b35a530c9babb42aac95891e9b5d27591b950f26d901715064ebdd)
(br 180
(br 52
(pk 7 18 0x126962f634b4ce7dce2fcadd2a4878bcf3ce799fabf60bd546fca63e90794fff312ac5644cfade496894e529dc396b9ca5da3d490d956dc92a2a102554b56fd08938f21e3db729278a43724ffe9b3ec3987db2d35ee5b24b49872a46e2332622b23fecffd4ca5445c71d25bc52af8dcc3e7d6554aaaf9d2a5661e7219108a46fe22d1ca9ffcc7861bb1ef)
(pk 9 24 0x5553ffcdf21edb18deb45e4f49849d4435c37ccc3de8455923b70f5f51e2b67ec9a35268fa713fe22be4cc987f252dbd5ee524ece67cbde243fa713e3db20f64f121ed5631b08e4f83e2a43dd2ab47be8939be9957b958937a843257856227d9363a6217570e592f30ea78e42ca7921758c80f6f749c23d0a2bf930e37d35a217d249e715acffe47a84db5349b1a4aac7e1be9b95dde3f3e4b3915acaec76f3a64e75aaf33f55ca749f18f43ac3a2a2f52123619449e2249fc8bf937d7fe57740d324c978df0f39d32ef63a5aadf76eddff22a49e7d5a172b1287abce555de36c73cd499ffcffd3ec39ddd8f3e1d1922be2631ae47978a48a865865c52df66aa67a31daa1132368ccff7c930e2076e8f73bea4de06aae854ca5ddd8ec9bad0f0277ed69329321fde7797abc93eec733a03e592c65be9d))
(br 124
(pk 8 27 0x2fd2efa85869d0bc59e96739e986c2646d0f61c3a9745699ec9845ad117260f17ec3ab7de1a7729124ab732891b39caf958dcfc0f42e48673feed11624cfff3a64934cd0b72708927d673774890f5ce39e1129128a81e6eeb38398eef113b8729f954ed359ed86d8dcd38d9ebdd5f2790f8ad66a75a30f6649907d78a4e57488a9d61acd2e2b27d7cb08b9486fcb0c6ae4652afa174d8e0ab16ef33dee4a473d049d5e3727c15a6a7435dd3a5c326ee8a993fe4c5b662997dd0fd2c441b091a4c7c387e6ea743d076668f25ed27681f0a2de4c43923d28a9d62df9774c71b3a86d455f607b959f6dd9c1baf2bcdc8191ebf17e56026bd497842cf5f43207f3b938361506fba3a7e4eee79758d0ace3abba6063737757e7fab6432ddda8f2999a31b61ced21abf6cc7e5bb)
(br 200
(pk 7 23 0x19f0d47ca4c42509ebf2ffba166652b753a470d709cb6d23f6db16f10ff27ca10d9e2c5e7c532e6ddb8fcd3930671214ce98cd9956934c94f6c81abc9f62c3fc1e01f4d6ea75329362c73d4cc3fdf927d66b40fce1567aff8338cb61459852f07b66ec29d19206bb49bfeab8a83675)
(br 178
(pk 6 16 0x1677b9ee9a64bf492d17f1e7703a64af70acc69e5fe6667e5c5bd0894bfaa252fe4f38a63607f2932db8a8369985244b128cd773d5dcbc4fb770ff)
(br 176
(pk 3 4 0x36edc6f0a4739)
(br 68
(pk 4 9 0xd5568572abc87d876da65f9)
(br 113
(pk 7 18 0x45bfe53ef4794e15b6991ce887f331ced3af124d4eace9ac86699f287c9f25e3ab42115133f0b0e8c999dd91eaaa6e92527ca2ab568435d8b8eb1df9f24fd7f38449646c25c98fd324a1aebb5919424fbc437cff9)
(pk 9 24 0x19f3d2488184e9949e762d76a4358f0a275878e73dc4957b61e93303c4b8f50b47a65f93b5264adb33b3ef0335028892404bb64d322b1962436a664faef9e987b8706198abefb288ad2e6a6774e4907942c486d8b5d93fcf6e3ec69cf586af7421fe4faeca79d690378867190df3a15d2743c3f1bba127b0f3ea74238774e7d0dd912c3af3a7aa46de7c19e727df953b8939cea5dbb43d9359823364c7f942ef22d57ce6743629f39ce9376c3db38ed59e938374ccb34f9e77161e8de141e83eecd41b1eedb49f3d31d45f8cced21ef037493de20e83eee4bfe1bb6c44892bf25df6fa6eb936d96e3fc1394c90ad273fc5f8ac932fe98e47bbac69fc4ce49e2cf03316a1bb2ed3fcec3a1450a4bc5cafa8f23f3edb49acc6c1ea9af2dcfa3d0cdb6af15a3c5947bfeb56462933b3e4f86f9d6672f10f61f0b1422241b24d9f2c5f3b0e1ec79686bd3a14eba3088a473ead8e0ec2bbd6eaf8ad7673a7c36090f50f5087b643d788ea879b95f53a78f38dc9a53b870d4af3e67c44d5)))))))))))
(br 121
(br 125
(pk 8 27 0x5317c293d1e1fef3d761b206e70122a556c28f4750d97ee75e8ddc602bb12a283363ca6851eb78df2e78a3cfc85473911f4d2ecf6242d5895851786dce033234e72351f887c2a50c5cf298cbc8bdd39408947469d68df3d73d50143a2b4c825f630e0f3d47b9d7b2c23ccf8b66519bc8f253f2cdad2ca605ce865311f05cb1532678049f966e8ac67c7c8f179bcfedca64ca98129f3f344bb757a9aafd)
(br 153
(pk 8 24 0x4789e3d9610874964fb70679cf5a988d0f0779566c122a53d602b306a0f8f5a522d258c8666f9ed7a02db2b00f217e93e6e9476e12429c9da5a3d290e93ee7aa429eb3d6e42328c3325774360679ce599b94367b04b4a40a7e27a334084eaf7e58979e19844929cddd35aeb1cf04a9acd2e82aa5b2629f3bd60243048df67af4a316cb921eb19a743a9b5e96884195ee663d23e3)
(pk 9 29 0x5a6f1156f188856facb35bbcf43c23fa43fbc19cda4c6f2f229d4685247fc5edb49206ee838f43f6b209281c19aef689e703d47c14943d36de93214bc6c458577d7893eb22adbb3bc3326b7c855d9dfeb33b1b4cb9a4a528abe8f5cf2cef42e33bd14a251aa99e737ff3bb4e9ff313dbbac7e735bd6023da9f792f8d9ffc99bad462f8f3bebcaa310737abddf0a2d7fe7fe857371cc90a47ffe72d38210f1ffe3f186ce554cfe76e831e7a62dffca7248e1b391abc51f17a1414ef10dde3c6294423250386fffe77376c179daef416da4da2588b52aaf28de0734ec3fa6395f0b2c5372b9b14a361ca213b0cc362f3c62695d419a2f0be15de9349013753234207b7090e8195f8dd6381e33c7ff2fc8f9318b5b1cc6b369d87a647cc8bfaf066596ea12de3e53aa0c71ceb74226624eaf5528436f14f91f7a371a63a456f0a1ffd6eb4f5fd2b)))
(br 113
(br 165
(pk 7 17 0x20c18f039cd148fff9ac19f710d4c9536af1b53e53cff3896ac84cf0cbff67c8ebb4b32af4dba69e479670664f7329791fcd1573f0a03c8b0a026e23d34a4c336d1e5ab3a7ffaea2f79c1c8f9b009f8ddee85ef)
(br 99
(pk 8 35 0x29a14d3b3ee92cd4d03bff013d66f82ae6acd24d5691a49a058f5f6df28f218a3cfd31c0cf5a489c624d7b33f5e076ce14f5b9d668f3da4d58bbe97fe048f3ee17dcfb41ef191e304f1ffd251f6d8e06373dc50a33bb9a805b182ef42bc586920a90f8c8dcfcf59427fe317f6ccfbcfb8533bdd632429b9d2123dbd0dc40308c0ec31e8c424bdfb2ed3cf1b3d21c0e3c7ddeb33591867c3ef1b4fd9e1ac6487ce657fb90546353d66e0247a7d64604b75de83314ac02d94499e32b34ffd3487deececf6e68fc1207c8cf79e2c3859baa477b6819a6851eb3e05a5517ff1b83285622b6503b4d2404a16dad2af86d651e852173e74d59ec87dee37c7)
(br 33
(pk 8 28 0x10dde82ffa6414ef7764ced87b04538540557756563d89c510cebfa45e74812081fff329ee3db17fe19fbd570a0139fd619310d83b0a4fbff1ba0a518bff4ca3b9ac349b7cbbddd39ac8a397c154962c5fee1ec94154528a67deed66db23865cd30db59f1eebc03ff9ef0a7ff04f5b13bcdc1ad48f59dcb6d9763ab34e6351b83b324a4bf72ed686a5207a7c19398f77c8d764f58321d3ff7667c50a65d7dde35d78ffffe73c12ad336607e94f)
(pk 9 26 0x1d38de093eb23d5e91f66568409ecb38557e992d9e953bfd67ae6c29a60e4dd78c7336386e3a8a6b2bc33ee1f8bd3f3557a6c5647ad253de2856a419adb239b5054eaca61ef783b2c6bdb1ad424aab3dd321aa8846db0e92cdc9557eb1ebefb31ac7fc0d794c1c3d7bc52ad325df8abeef5e9eb5affc23dde3eeb265ff9298a58dd77043d148ac64ad0fd8672126c6b9ce0e01af4a927157e6cf49ff5929d991ff97d8b2ae4bbfdd660a9cc55a03055337677d7805fb9be1d493999433a6db2395695cd2ae14539f3bcdc37623dc12f7ff3d614a5fac647e5eeeb038d6e64de7c2b0178bbc0e3f67d154ad91aebcab1fbf3663ff1bbfe7b5d92a2a3aa54a6c609043317a7cbe4c5945247a6b1a4df0d9ff3bdec3a0a9ee958e67cf70a079de6e77c145215947b27b110bebb32f))))
(br 114
(br 125
(pk 8 25 0x1d61e4f4d99d03acd0f96eb0099c1f29f7425aa744d93733d2ef15a4c9bfa5bd3bce0576e029374236af239cf568ffc833fdbc536ccce68f1d566884948f870951b550e8fcf4e6071093cb7944a99d5e3aaad8943e5ca61cf020133b3329bc0f9c7539abd57a317e02a74b497a6fa4d016a91f378e2fcb7028f53a5e16810d8370405aa7d4b9ff8f0cf5e075592699012d41a6039d7ba3ec172a4a3dce29d491b10874a2e561dd093e99a726409d32c1daf20978a75fb787a2f27928fc6739a3c751369aaad30a553eaa91f9533a7dd188b43cd4aa9a07016390f177b70e83ae66784f855537a1f36251099d1e2dd6a6d0a3533c6747f78b54e49de855797873c33cbfe3eb)
(br 176
(pk 7 21 0x3a4e0e52fb2d1f8d4f43d471b73311d1f33c36a4e112dc564667e3fbc0199253581e87bcf497fefaf7b70f7ee51a1e1d7d964cafc473490ac41f8127b16aaee7874f667447af317fe9743d9f2b214ef3d5798a5c1)
(br 135
(pk 7 23 0x62fead1e8a19274a69f46d0a159abc485a3fde74a5cc819937392656f1521ebc4b7121e8dfd3dd3c4b3c9da4960f2992408b7a5ce7e15a4ce76d10339e19fbac39d22fd49ea151567437ba46d3de7278ea8529c97b052c9fe19f9e4d258739d59244f4961c73c0e7ec5abde2730e9894b5895053e9ed514d76af4d959772c8e1ae36d5a65defa53eb)
(pk 9 25 0x3940173abed669df4034be52e8f78aabec0f00b1cf421b237818db1501eb6dfee09a8d73621788051f0f26e48d1cb478d9f63faf937d08b797f44a62a66fba11aa4d6e8f2b0e9cc021d10a4a3d492c0e731aba147ad21e210e8d70650f1473662ab0d884ce103db49c543dabd2857fe21ff91b6b70292e691fa47521e7fe049ead91e648f01591968d08ea39e1927b13dd10fe7f80481a548b3d86bd3a67453a04023ab17f73e415349073a59f97c1a1473133cf6674ce494d81dc5f498b212d1e8055e0109d19b49fe7ef2644125a7ce054d8fbd2c399d578054b94f60712af692e70cc6c990153a0757b3cbb24c0e6661e3cc3abe1d7298ba50f0860bed3ef073dcf0b5f90614c7012b1b8c798b0e1d0d92a3e3542cb6f1364f4156d2587ef33c691592a58da23f79bead93d5f4299ec716d5a5a492d2809476e530921e35cb72de09cd0f29c6733ca367f945b1e67c742b625ba699f1b81c3c9f5b928d2ab15b9ce6f1abeb))))
(br 84
(pk 7 28 0x1eb1ee49bc92048f9613fa6ab0ce949f733f0b03b1c05bd70a5be8945491ef79dee782fae6946e914b3c11e24920e418a534a2560b13be59e76a9df7a41c772966998524a6b69ce857ba9d416893a6dd2ec71a5157e492b359fabc12ab)
(br 153
(pk 5 21 0x1b65a3fe57db33399ba118cf550b56c4f510fedc831e42a543d267ae4926be965bfd)
(br 123
(pk 9 23 0x1efd74c601bd6f661d2b324031efa102b79eb67d95d27779c9242e4d9e59b9dd207e9c5e39e9afc17fd9b87b54e91be9fb99f1eb29cfb0ede1ea4b4e73cdba4a1557818dc11e2408de0ce16b355586f726fec280cd0cdff53af581c36f753bd095cf9eb9c429b68d050a67e9ba14557af72f6ce5cfca5cda9a3dcd8dd870ff544833e4696619870b5e533386b83b55cfeb142ce843c14dbeb2955eee1b50ff59eb4ab9ac3a7c4243e3c673d715290222bd3f74e73d0fb02013d6d3d9f79fe8a86bb46970f7eb953d76e1edb7dc42c852699ce9772f74a7614bf6f0056ffb4547e028cd0a1aef75539b0f4bd992a30feb72a4d2cbd927fc088fee0ce0aabba1fafd5eb339c1c976e7ae98fc809a3e5f581dee7ae9884059529b91e243a5fabc7aeea6f48da7b7b8666752e3d1faa8da856f0ff2065f97ad)
(br 125
(pk 8 25 0x2f42ba5a34aaf576a63edbad494d85982997ec0b4a99efa287a1aa5536bc5f58e5bc2a3d2fd62ad37ad2d3685723ecbf6f01f2cc7e84a70a47d529b59e80cd34e515b86ad6af03a852456a63f2cd038570536858251f8e2540b03c15692a051eb626542c73d646e6bd35e7641e9217ca8f57d64673ae69b5eb1cd62f26dcfe2923f15ba6cc49508ac735a3f74a3c5fc7ce97294768bd259e410741e0ee393d9997e03d8f5f33c62a32be1d35075a718c790648acb76b056e6415137d6e679461d1b5ac7e728f63f4908a65a69db42d538e99e722de523e3e0ee38162b1faf5bc411f203c84f4f59eb85728f51e282be923a163f0ea0abe4dc283af1159ba8f68cdee5f4e9fb43d2e979f)
(pk 8 30 0x1788456c3a3e85ba756dca0734eb35e9be67ccb1cbafb9762f0adbf36e8a85c137c6ccf290bfdc7d1b33cc51f2963814d4654f1f68f988bd3704a58e17fbface553b37b0ad46534920607a6c7ae53163aec090b1596e2f03ccf49a6c7a3edcabd4ddba9d1b47d66f642b29ee806368280c791ebf3dc3ed374f06ddbac0f60db94676900c0b1e7bb94980af40f2ff9c05973f0fc12b04df61d8e8f49968f57a656d0dbeb8abdc5e21f8547c040f3f2fedcc6be7b88f6d85961d267ff67cfbd209)))))))))
(br 171
(br 114
(pk 9 25 0x19f04b85ce8b0127b0e1990308ddd216d874358a857f70500b8628e7dc4f47bf3db8047a7fdc3261d3b5c995a13ed28f71a084b8fa4e75ba69893d8fc0e5a43f706b9cc5dbb6d05165c73a9c685eec402ad0ffe74f9e39d5cb3c9b6c42ff1d624e3acdc371c6e84fe806923d193ecc67b93507ee9d2d6d08f405b702485d098e97372dc644164e68437e9db6939503a0ddc49ab4a2bcf1ed498ba11ef39b8edbff36ea94ebf98cd083b04c66e93af255f61a0d3d6323d6f55ff949fc35f749fd25edcf43dd180a2a6b0760abe4c5dc0fcf5045dfea543d8a73ab80327d3917cf107c5f47af3a6d4a8df1926c7ff87ae753a935a5bc3c32632d27d2effc1262c695c84c6356255fbccc1efb87a6d7d0dcfa7e092fc33fb3cea8dd36e8f065ee3a478df6c67bf988fbd38c8ac9915b4233f4e6d0ad6f)
(br 124
(pk 8 23 0xe71eee80b7c9a7619b47a8ab1c7e1883d974547e09af93363deff6346affd8250fe9c9773a34fb1efd03568fdc2fa8794662e43a4b925c8243afa7347888c8c52e52678759f74e1907a7ee609f7a45a63b3ee91b98d7d2f26398c432bdfbc661ebe3f010f967cbf4552725d38894a66a65f4d39468f631cfbbf8191a3a75a7e37749fce50f62d0445247a0b043e0b37c05d237066486efae422e651dba16bd0e944fe17eff8c3682d88b352026219f74bc5)
(br 164
(pk 8 34 0xd26988fca30e884875a2a342737b9768f1a1109a728d1539abefe599a76193599ef92947fd9cc0b5d5d08ce43acc4e46841fc7b9cc4a34a9f633eeae7beeb2af098c2433f1a65754552a7379ef76b03588ae7f8e15fcf8792a7f28874e63504a2add621295d5eff43851ea484f705a9d0eb6df554aafe093139498a26576fabac50e868ae9972fb227b9ad9f6da1e730f97d478891ff77a0d7a4443423473575a7baadb81a74ded53f8447f14dc6e27e5a0ff1943c76c918dd55f27bdeb3e7bc522c3e47f095bbeb6c6fa30d21998824f63f2502dd09cb0f8150f2d2a9131fd5bc1)
(br 104
(pk 8 33 0x2ab3e4df40a1ae1968d15013695d0f7f0f1aa577f5e80b0d93ba70e9f5ff98c79ac8f724b9fabec7291e969f4ffdf6a9778e49e8c358f39292d4914ab9e223d27c436af599964ca4fe709a9e29918fc326b1cefd68d15971a1ea49fcae5a55375df48fa04ba9b82a626b1ffa432ab57d8e523d492df3c1da05aac87dfca4e4ae3df3e293440355478026b8a4fb6d3ac6b1a518d63247a9f13a556bcf1708f532b35b61927ca9ffd7cb33711f57e91eae5b8c3d3ceba7c4ae629d6c757d2e31192d579aca43a2b9f887c6ed1b0f8741263140a73047f7fe62c3e638f6d8d39b8fe04c6948eb1a49095eb460d3d31ceb2d06805fd5c1abb68c366282515ebff4ad795414c68f61ffa3f319ac6f5f1dacac70f4329526a4bff9739fb)
(pk 9 35 0x31868fa7f029edd39ad8e52f71b4e93f93c1643e1d3981587cdf63f38bfdc4e628692ebc6c70161b4587df40ae9cdf35b71398a3d226ddb906498a4c6b4f87a343f3fcb837ec017f7d88934f66b1f9be624f868d0a4d6f550f1248aabeef464bb1b2f433a0821fb11311ebc4e55f2a75a363a0af79d2e5791ee52e99f712e9f9339c81a0aece7447235d6973fb98c86d5c229374a1e52ba973ce47e0ce8c35764997e84bd5a37194aa39ab8f17d7f35813ef8cc496e2c7fe126a3f0321257e98a2bfd8ae9f5b9147357720dc915e1e637bb75adce47e9257bd2a9b8e7452dba8243639e657d0dd197a7fcae5a2d65930e7215a1fc543f19081f3ab91e6eaab386c57bd1f48628a45234dafe1fc67ee5c2eaa55dfdc24d5c65fc63ba8498dbeccc22c65f4898fff25dce341b54af6b31bedf554b46a373c57d1af515499f836dcaa3f633799195a28ac6991f8faa2ffda25f8466234293e90eaddf687c1b3)))))
(br 135
(br 165
(pk 8 20 0xfb2eb3c6cc7a0cbfa9708f435c872afd083568a6f4572d8a2286cbd7ace7da2af47ad647873dfc0924ae9b68aaace2bacc255e1bd38df68bff56c865d64f4be76b166b3fdd87e73bf9692629273642cf5bc74fcebb23eccae4f8f57a47c6206379a4bc37cfc0389290fedce768ad0655e218583718869a3c69d61fa48e2b80a048e6f74eaf3770ff4a8648b932ea19e2ce749b584a695d47e2147d6e6f97d9)
(br 184
(pk 6 14 0x2ea7fa762b9cb4191ac639633ebdcc84f8a8f1fa5aab1facab1b15f45ff98ef4976f49)
(br 153
(pk 7 22 0x1992492871a5b1c45fdbeaa88f7a31f4e95451cf5a3fcb8e4f4024f8ffb452a9319dcaf5e23d025ebfb639a2c4af4f6f12e2b358efb194bab8f6995561c513db1294f59fda2ae61fba2d97c97e3ac7b9b0094a78dc5ceaf5e4701513da493eaf22c81801a3d5b0cc75624b4e9f9d8735bba194ac9d9)
(br 180
(pk 7 20 0xbc73ec85ede516249f29c675ea50c9f63f8cbd6475714e9e0ed575510fd96964bd1718ad97b5b1cc7ff8de473fb195e4cb25755207871fcda2e2d6510ff1d546dc3171e93a51c51ffc5a9b2492aafa7f49832ae5b9e9f71c196f300ebcad90dce93279cb59d2a452b42f2d29c38d)
(br 192
(pk 8 29 0xb728aea4a538df2eade2d864d1e9ce1a46fe79207c6d7b4dab7643dd9394afd748f650cc96450a6449dec37cd211aea19ab7257b548673d79d3acab9cf5dc25dfd328f452bdd89bcf24d3ab7768f4dfd993884a3b26b1b71c86e92cfd24adc957a99e9cbb529680c069fd5b9257bb005b38b3f86755d2434c94e1ce77e536fac72194a67d65dacaf51f25c65dffe3dd3a5a52fa59cf1ced1492939bb7fe70fac73cd6bd12b7bebcf3ffe92bf89d1466d2fb1a7d262f)
(pk 9 29 0x1cf625494e4dc5a5f0e9ad5f11e2868e659dae9c47c67f103aa7e6d3ce6ee034a53fec7a252c72b91d44b25762cfec6aa4399189dad8b729c3362f44233fee9c4924ea6f9ec5a2adbb86cb3fd8c675ea3c19f87a7248be45564e73b146f0d7322b91455c601d97f35817ce1ffe72bb124f899aad7dda4c0dfc9fced742c495ce5d39be072f003ccba554bc86c4965fca137cae735e93f5f6724abd3c1da40c4cd754ce8aa948666f95d5b626ece94a5d4bc864f3f9ef0e630f6a55c9e769bcddd6761d263210b19d376554fe05a3ff63db93988e578a594f0a24d5d64a29244649e9206af144ae5bf3bd90cb33376592b8fc4c97987f19ad8efa8ee915d0d6e351bf56ce26dfd15bc5711f1de87dbd93e97d5566abbea758c8d38c55c867f27aae1c97d64923af4e5265a2397867ff))))))
(br 139
(br 165
(pk 8 22 0x4163a3c8b17b167ec70ccd687806a8f5b4c3e381d368b2c378f67c8ffbb245b3228c9be424b37325b7abcb2fb2d78a4d89148f93412e24a091a9cd5ca4c38d76e526dd59cf2453261a9f8c659268eb8f2b92bf8a576b3ff89bcf8a15a7097abc8f024dc3c1ae735f1c96c9259eaec0193558d52f8850f7d865a24d10c9e458ddcf257601af2ac9302fff6c935b64c761d9449ceabcfeae1ccb2d3f1ceb78d)
(pk 9 28 0x59c49452626ebdad76fa6f9f56bd679eaf2c1ae70914e63abdd4a4af9fbc46bc617db8d47f4985402943f8546c02578f550f7ff10f068e6d7f6fa57d684cd463b784f3cd40212babff06a4e3c965ac776258db71da6f9456e7e8eaa433f86c2f1b864ae6f0d63171aa733f81c6f9dbeb0919ebdb191976333d63629c01b84246a27d93216aa7f49ffe946b288746ad11fa556e1b61c80d142a533212d263694e60da2b786451d79895e9e1bb94784b8d5cafc71454805685c4f5ac86cbd29f86e51348695790c9e52057ac366bbb15ea21502bff803a512a7f1a3cc46957a5d58215d877ac366fcb39917c4340e09293fb18b2fb6dcb79e3d5eacdce144949cc12376337dae484599218543337c23b6e6576af4986ae628c1d8a7e6f8425a72fb63bc70c9470a8e8a78ae36fa25a5aa5585a1ee843ff276e23b0cd6b71d4e6936de1c19aece5f436e856e878dfabeb2663c0a38b8d3d6e87b0ec747a915d652cddcafaadb4986b24a5877f24caedb2d7d37d3273aaf6194acc36f59cde78293293738eab32d168558e14a387f9712d02014a49c931c6df45b1e6dddb18dab))
(br 143
(br 165
(pk 8 23 0x25962cd626602da8f24c52cb273444bb38b017fe6baa689a2db50cc91594b3a64bc2061a6dc8937b3db21bff4939af4d6020daa2664f8939945eb34562c665559191ac6b2aa18d6207f65861959d56d828999499498a3cdd04c110cb4a556d25334ad9bb162f5989980893a16b2de4506beea875926dd9012900e1f1acbc0239ed14c9a10ea192ad4aabecfcb3730bc6bb3264bb7bf8b2d3aa9896b1cb28b03b0ca4de82bd29c9aa3)
(pk 9 31 0x18b176753f0db028e932d00c9116642b2c960491ba8fb026e4ca180ea7e1bbdb0db66fdd824d625342ffde7af665252619aa39596da7c1e8fcca3739af43355bab300866474542d36bd618bc150d6f1324546fa0f66e9314a2430e9bafafb43c3ffcbefe8149f63ab61bb4e8a9e27d709f8152afb638d9f474fa4364c3e210e8cc328f0fc4a7b6d727d23e7e0961a3c3339becdeb34936cb87e995a3ebeeccb07bfa998a933748932253f43c99b28f4b0259518d639029e45ffcb20259199ca38330ac1005b54832b20947bff62d5f55379ecdf23b0e491ac40f72e24e538b3b5ffbe9bc685669c9be4f5d6ed24934afe47a4c31e4c09f56b9c92a4932d8916fad548bb23d635da9b30c65dd2aed936925ae47bb31fc6c92133658675775661b3f3cfdb63c501d9399552890df5f69782412ec6d7d194cc579e7ddb0d25c9948dac35a4499bdab))
(br 151
(pk 8 25 0x16aed32fa47a4c09337ae72ec2a93549739dd393366448a324fa4cf149a65fc730b155fecafca22bd44a7498e5031fec80b1df58659d52c9a964f57a5b5f24dc2fe8a2f5f99d492bec8086c4b3253beaf4a24cd7c7fbb2a9eb1cb73e17f32c380864e4a2c74d069fd76bd23d68f4a24d6386df5499f0108c527be90191c154923d3e67cf467d7fbe48aa57a4cd910c8b32b245af69d2ab1376008cc6ca38cc662fc50b7d590462cc98924eb31a45fc98a71a4c4ea78a742c2aaf2894a4c1)
(pk 9 27 0x15d8deb37a2912af129737d8b14ee88e5664dcebf265565fdd865cfbec0aeed50398ce43602054b559f85e8aaad0f6249f5d40a72c5869c0c9fd2adec3f944ddc81936645ff3ace2f1be7f239ca5a4c4d624e748e9343cdff3cd1fd11022fcaeab762162204abfa11d11b1697ede553d2ecbf7306f0e47583955942f347f486050ca1e6f888938fd8926facadacd4805adb6bf0196b294756e646b499270d602bf5385f8bfb2d7d388b7f3988e526d329cd6653d78d7763bb5e1506622dfc5e5abb77565c23d62d320354eea51ac1caf379cd8d365ac73faa916bbf58bf1bb6c5e931a4970e4555eabf407054f5bb4ca3aacda2db61d1ee7011a54435d992efe3778b4602b2056ec80d8b920b43eb2ecf3dfe59cd55872973a3c757b4f1a579f4fe2294a3451d41)))))))
(br 62
(br 121
(pk 7 23 0x15e997b05524954eb9d8735ace39dec9f21f747fe876635afce739fd60aa49293eb3ab3d67b2cf666f857d3137d8728b7b95d09ff1d4fab70f79dd09237fef57786ba7713aaa4fbd6360ca15ffbbf18a6369972a54e65d6079ad763aa08369d97e63d5837deffd547b535790c6515932141eb7d793b08f0b6e7d77cc92b0cf5d5159ebb373bff2f)
(br 119
(br 164
(pk 8 28 0x9633a2a047eb4a3531599e3da9e394d16cfabef718bbea82ee941500bbc320e6d8dba740d794e5f00b3e35b301e14afc302bbb7b4cb0e4a62745bd22d3f61acf164b534be07599463df4aaa9316ef10cbb9909c036609d8b56c860af3fd8f6db56c878e7db1f0c2b5563a9bd586adacc3f13a90eda6f761c3309ca740968eaa324cf9ed0f72b1c6c0719e9934e43f7656e492ba5cef3)
(pk 8 28 0x394ed1ff4cb6d8e96323d3f61a758d1d995a596b1d55d394c1e1ed7c13a187aef40c1987e689efa647e3aae7ca62b23f3e96de4c84ff79c0782a3fc6f53b39ce73aef4b21b947eca054cb7606699945cf396ef3e1ab79cca60e961390c97ba2953af0539f24e01abeb73f49aabba652cf95f4ea0274581d675dabf4d5e3abd8dba70a2bd24f5ce4967c4cb7c981dcb4dd387f0a1ed5630f71ebb798a5269242839d4e6b31b0938f044dd89cb7470f664aa56ad8622b93960aeae1c76d98d3abe8ab0dca47c9adcf6af292becfd4f511d87489521fdbaee48562992a65c5b6b37755eaaf530fbcefffcc4ce7d4cabd6e0e00ede7693b77ab6e58f5d8d3bbbea3428a9b70f57acc7b56d48a64ad128b33f20361bfeffc3fdb579881cb527188637f38d81))
(br 135
(pk 7 21 0x12c190117e8197102df245abddebb30c6a8f03e5a180fafe368ce45ef5853fb2adc9f856a4c45ede0151e4f9ff3f4b19cd6b3676bb57bbd0f398da145da59e6b390d8c525e7eb232d579cc6743cd6f6637feaf42c51684a0aab65a7aa3f9c0ea696de6b59bd67e4297aafd)
(br 113
(pk 7 28 0x4ec19e74503a0f4a65ad7699055670381e2b1f9450554973e1f8968640dad154573a655fb33d8bc96365f8550a81fa4c49405b6e68bebc9b37129acd483ff84a97063c1915acca23f1b9ec8f634c5581e625fb3e045e8f472cc330a4290544f69b6526c7e4742b0c3f8f0d81e65ef)
(pk 9 37 0x1feb01e559571ede37dba3ccf4996b0fbcfb651a556e69298812efa4bf3f007969cfad865fa15d3f7cb579868f30fde4aaf32d325e646532b3ee667d99cab8a57dd30f3e8f70a2b3ccbf57e39ad662cd693ee5375eafac767d3647959d225f58cb0a8ae53ebccc495ef3d6b3429eb4ecb475f53f43c8547adc0f3cc67fb006acfb622f3291d0a5a87a6dd2af15a5b79bbff39cef16e37f4eea5239950f2fc2770a5e3ccacfbb36f57c0ae9578ca6f3721659ae08e45bdecfd504ec81b95cd5da9a6407eb9cf3619f45e02e74a627d679065843ff52fbc03815da38059554533ce3dde726782a6567fa7c5580b9d5f4cbbccfcbb7552de99cba17fcefe93f450fdacf4b37313621c111fbcf31bd95d27ec742aa8c6cdeb67d2d0f19d999cdff9ac64723992ad8a6abb7218bc219f817349b4f97ede2dd1ebb3f4710fd57fe1ff48ceaf1ee5a1e6b59a9)))))
(br 104
(br 119
(pk 8 22 0x7c9f874c7c363179e6aff5acaa92d4cac127d12dd4990fffc87f2857e278cb88ff421fa653aa963a8f155ee9ca4ce5ef618130e94028e63b0f2e5531e4d7e2fecc2ff594c6f020e537db9deb59a5f5d8d85651928f5b88671856c6f38f124d449f9d59f14b0eabefa79d9723ddeadc3cffdf50faa1ffd53515a2a96af87ec30f9158ce30d4f4aeebb472494c05678fecc75e21e8e5e0552157ec78fcfaf3637ff0a77a48aca52e01c7008cca76647ff1602b4db6996f31d95eb004fd872cbb01ee87db7f78ad8e8f248da5f38cb0a63b0d2456ffdf52e56c66e72fb7)
(pk 9 32 0x8e6f0203a241e95055662f67f9fa5c37dec715a6c3506cfe087a376da4946c382a47ab0a567de823224c08bd321901f9deb20cb28d29562949027692fde82c37acdfd23bba1e2b8f33c334d9bd86b3255f8de4ae77ad25d34c678473f025390db65fa554d569b63f2abc2f15bfa17f7db92ace14379fbd6339b58667abde63cc454fe086fd2c32957bc47b14775bc6ee697eb2319d2fb0ca41559b9c04ef0161acc7a9763c9250ff94e79353159e687abd94ef0f4dd363a23ffe5792bde290532d502a0ca327effd87dee6b716390614c33d454cf39fec65799ffa3abcf59eb014753e9114fc1e239b8658294bb1aacc0e0a8bdcd491f9ba0790f8dd4c7a4ad61f777d33630fed156db711b9ec7a3547a165e3093de85127d62f014b61a09eb651b8ea8b6e79814fd8e9766461d5519c65f135a3c3287b9))
(br 48
(br 139
(pk 8 26 0xbf03af54dff57d991c946f965a579be2a4c7a0acfcdb5a7b285998364966a554734f6474b5ebb71843193d91ca157b75b1d87067ba92d6175b58de4caef1453a341aed456f026301498fc6c197dd91663556934b3d9bdc9ff6d8dca75bc0a5f22ce5bacef933be4827798e6cf415531e2b1acb1604e6e2fc6b1bdcf77b412d8344f8100f8b4633300cc6948ec3cc9058d64346c27f18fcc0602db3c7b9e5116c1d769bcf11b1a0d7ba6632ca52906658ed213c4320a2cd3a0f59a28a5bce6af9c371967a9ec6e34aa6c0e0d0a8e2c3814fb4a5d8081d2fb168e8f26cc67e8f0df79dee40dfb4d8878e63a39c8d6a436ab92176878ea94cdcde631bc52ede7eb)
(br 153
(pk 8 27 0x115055ee275f6bd4b0a8dccf63a59ff28b0e0dbd901b6d24d7ce1bf74e637a9552ae30ebd62ed32912aee76becfc0acc3da935a5c42fb78aa874567983252b33ccfcb40a25fa24c092accb5bc3573a64715b9cd67d639d78f35bb9084e6bb7daa8f52c6c19397d774fb3317dcf5c28fa7eee9dabd456da49cdf643eb3555865a05598ac043a52c6f5d310a6fca12683ce0ccb39bedd39c9264323a4b792436aee726f901beddd45024553db23fd60d8edbacc8b54b43b69c2b191)
(br 125
(pk 9 31 0xf0b69d98752c24d37890ecd2f81e347a61c0542428a4f76f11afac7ac091ef36f06b98db02f5beedc4f83a4c8f7adcd3cce64a65c667609d2cfedacf5accbc364dd91554ecca163a5c3fd6e9629381149fa101fddc25de9ff4e26d49fd65377add6805bca704efc6b27986f9c6f2bfd673d339d94e7b729dd8f14edc9ca15786cb408055f2653276070da5f2d81baee5e62c922f1a59cb9e69b3125407e836bd05543fcff01eb3ef2d3d63dc65bb7bb4aa4b029f9cdac015b8f3e73f57a99556b3b4b9ccb31a950d733fcf58d64e9c6c5ff7e74215b8747a957896ecb141ffac363df3a4a4c1fe5e15c10cec42b73cb1427a1f8572c091ef5f78a78ecae429a155eeff516607e9ce804762a8a0f2d37a14c773a656766b68d05de6253fa8aaa246f0e9e662faefbd3463e536eee6772a011f8dac71a1b09d23f199dd5157ea6d2caf228563a0995c8df2e0d733d764ef3290d2cb383ce2bd4285498b69521a2ac80afc47d363aa8ced129539abc6abd1cc523d88471915ad2eef01f04f5d9f12997ebd0d75d5be4d3a652a19fbd8e53e52cc100d79caa1399ace779806dca70a2c8d02996a94c91204f317a158b57a55154efee9d)
(pk 9 27 0xb51dcfde1b5379e4aaf428d223d6ff6343fdf278b9ec9e6590506e39adca4cfd4d989ce63a61b594dbeabc8e0517c11f67ebd4d94beb9a36c0dbabd0a591d935b1a08bfc79616e5f9ff7abce6339a747b1cc52c6f826b721cc1631eabc0a1d29558a0bcdefa35261fd33efa9cca56447ef34e5d8de056836cd7896f7a0c9bcce799de03365ed53e98af5375e0d87f6608371452920cc14de320b5bd853ee3ce089588c409cca78c399bcb5f7debc31f3acd5eb3ee995f87f8e3efdd8e5afb54c6b765238532582022f59c6435791df56fff88e0507464defa37c530deb01b7221f85e45c9998d504bf2d96251031a4334cf6b2537320194ebc02bf4b83247e8c3a730d9edf79c5fa5deb3d71eca5980d918dd31e9abc8f5fb78f7541f812fd6633bdd5e6e8036ee7658d2b))))
(br 216
(br 139
(pk 9 27 0x520497eb1cf6486976b59807bc97371ff5f8d74ce72efd6b4ef536f57804686b5f9b6043acc87479a8b939668b16cf6ee8d62dd357d7714f1abcd65528a4bdc3a389e6c3a993e4beb1e753e6e218094867e74babd2f8d16c10c6435759ec6fdd06e861aaf29948846ab6cc0157bd802364dbdda3da4d2d768781e526b59a0aad5ee42af9fce8fcde0231d580fad42535b9ac5b61c016b37f74625bcb4d8ad7a532fc7a7e1d0b7643fab0ddac3d291ee9e3e701c054d5eff8f60ceedee4a0da66f619160725f5d664d64c92c09e638b0ea60539abf5fd8eebd9ce928086bb89d4be3f5e964f526361da5beb16ca759cbf318127650988dcd61fb1d9b7584aed82072eebc6b1b005bfbb1406d3e711c4e0756b1acbbd544c5432ffca47e5102019b10ea88a05ffa98d48e73db3ccab82072996cbd45398d48e4a4327dddc32bf00d7807ba5e8d80f93149c33b9a2b5886618d558079cf361ca12599fcd2ad1c02e4eb3b6d05ec029447991e60e57c865b1eebce71da07bbf63d62f97277b81bba2d9ff27cb4de50ac97a1937bbb1510eccfb1aec32cdcd2f81903261b1ee1e00d959b584e966c34b0d6d9ad26e69d)
(br 125
(br 98
(pk 6 15 0x96de7b219cc67478a310866abd66d32fd662f1a537ad0f029500f7844f4ca4123de71421f1b5f)
(pk 9 31 0x49537390c8e4a967aebcdb778116c407260d836863dd7a5b6c5b39d94751957e16f9a470f45b240d772cd65eb2f1b4b7c723c35ef2fc68a6355e4ab482ab5311223869a47acf66f578d551243ea8de0f0bf35225503c5b17b9c0549c027b57b0e5fcb06add0cf59bd668f73aaa540f2fd7b5f015ac798dac6295f451d23c3a962defc62ddbcf5da2986dbd674890fdf6ccb30523a5957655e8a8340da7b6e6abc36048f3cff253e53fe533cef48f2f2f5cca66f65631ca6757b1a586fbcef0d89f6f3fe27c09ceed59c02ca077346f2f5ddb89f5eb5fd81beb2bded652e1b4d8fb5ea69b0bb88aa9ce1e3a966ca43c09ade060ede8d3a2ade115bed0b1966c4158d39b9d05fd78d4b0bc1c2205dd1bdce8df65de952beb77d578a3a6d1253e5219e647f7994d12f67adce2a7ac22020fa7f9ac5b7a31c6aa244ab7310f923c501efa432852e7efa5e2dbba76a5f59a48fcc4868f499e6aa3a94259b2b9c8ab7a086d15361f9ceca88f8c8ade90565ccd613a53774a15794dbc0e49ef3cc4064594e2d81edc7fd66e72f11e671b01e509669f37de9cae647b29afee9d))
(br 153
(pk 7 25 0x8216c86822dcb6de5f84fce7d8d886b2055e720fd29ed2f9468ac5a38867bdb36fd6378a7dc05b68b872dcf5b7c92ce1c9fa5a60964d4d16dd247566219f60bcc391a53d9867ae6e58acf3f757875b6475312c1c619b71e90c36af8ac425bcaa5cb3a0d92d29454e620b7c519d2cb2d649f5a1eb30eb69ee0cacc0436db53c754b21de5)
(pk 9 23 0xd988158e369836beaa50bea0882ee7b95f54ebd663026aca49bb59c9903b1944b7bd35b958e2d814c51c5db787e323398b90fd9994bea09ad1e0db70e84a05f505ceb4c58e58028e7fc350f35d91c91ebcef4316465f59f98a5c329b1dff5040b6e7e10fdbb111ec999cb5792d875210c7b79cc62a6ef339de478dc65963a992d8b9a63db9bca5061e33d6ec64162fb7a59188daa6379905adec03bed1e51c60543ca5365e9fa596b94e739a84d6bf036c74e885ff9db149623fefdca41b8225a6769158a5bb10fd7e7d0ca9910647555ff895e67acf65f9424face6b59e32dd4d94c75e5b80664bf471ee324a1b0291d6e8ae622917bb931d86fb3d676bec9f73995ce9c893a71eaa39d733d47bf728a3cd38c9cf2f94dee998796e19479c9490ffd1cee757e7d3ed317a4d98f5bfe6f73994e46fccc5f8c9f874493397e6f0fe3ce4c71943e58d2b))))
(br 188
(br 153
(pk 7 23 0x96f772325916406b37db6d5f62d465bc53dd25488f4a43c62dd29ace6221fa194b744a6f6dc65136c0adc368f3b5eb1868f02a48b06f1636e1c4b15660a9bfa4012505516dc53c8cb32ce4645f62d2b1bdb4363dc159b6fe96407cb258c8e847a511159161bc7544a256382f314e79ba5c9dd7d25e2c8b23809b86e61abe97638158b0da29bfa5f444f64594d3)
(br 139
(pk 8 26 0x7b869ac152ca53dc1c076f31cdced11defdeaa03c50a63ac49c24eef768b4fd5495144fe314e2e785f2ed284a3eb3d6aee3ab5880de74f7033fff7b61d41c5bdd2492f6c94c7ee5faa8f5bb568f43644811bcc694346c0a92b9a7b37bd6e4438c3276aab3b4959afb2d68d1e9722c2762d8763814a5de623712725f607968fc92f636fc70e3b58bef00867186c0781587379ca3ca2af949d3a4ba51a37c53ec958e22d7161c9f359becd3)
(pk 9 32 0x778048401ef0d59a97f3b358cef106cbb46731bc6492a41a4f867ff0fecc3f9b2dd883fb33135af536bf06c3fa7045b540cde90cf3ae6213d9428f7aca5e25a3f0ce4a5283f60d46599afc1a369b299e9af1847ef4b789cc3aaa5f86b1d931c531bccc7495d5ffa581c2cc93392866769716d8bcb5757fe2ff181ddd1f811497ede1ebfb7fe73291a3f59a5e65f402d6aa7bdea28348f028a07255e836656e5ea85f4d67b7ac89f6363290ce56f0457c5ad39e2e6933d8d6398addf5750ce94d66f5e8b3f549cb8458e0832b341650d252823f63b34c2d8cb04332579958df58137be8ad5b238f4a1218634cc3ac8f5f14fecd7d3aea20347afc76f75cd2be941a44471597f640d3d776dc1ae0354020e2532e2c591a073291c86c5aea6934486f2b31552d77bd63122b27ba68b18b25a6362decc120e32ddeb16f79c88402bf4bcb0cb4e286dd3598d393290ca6bf038f403543a2f5d5043647634da2e387efaf337)))
(pk 9 30 0x37dd7ad8c964bf65d6af399dadb23b9a2eb0da9bda29eb4b238b73feaf7d7ffc8c89eb8b762ad146d5e1d2fd1e9615915572091bf22b4fd9c1ffaa59681ef5d3a27c2bf5838f35db6c2b97d8b03d6727c691e87bdd1a0c9eba77bc829515aaa9977de8aca1e9db26578ad14428dfaca77f237b29f67a6b2158ced117b9a40f2f06d5e37d3742038f311638dfacfb179e95e4ad576896ac0f0fc0f6b07e3607b1a5ef41b25ff5c51bcf34d846aa2a5567109acca3d03d26e4dc21feb4a864cb7633532fc2309d0ac5bf2af1a4df2390cf6453df758725735da7e699850ddf27179eb1946ed193e13ab374a997f4e853374553a35146add09cecc69748fcd63d4ec0e79d930de425fa33456ab7aa54d64f96632b2bb03a4ce650d9c1902792a62ff3a1129127b32a9d72759ce63d4981c5f23cc5e4faab1682b273af034aa28fd26b3358d86e6f08ace7e7ad14c0d54ffd3a41117b979894dee521b0cd54684464197af0c6f74f79b72c2fa7f8a746e4c6f3d0fd95cf77)))))))))))),
(br 164
(br 137
(br 135
(br 94
(pk 8 39 0x3dd7a2a69c0f22c3aafb0c32136301354f269d8d6402e2d8ebcda9b19f66a2a217f666f6c342c73ab864ac433f3115ef69e18ddcbe5dda47ddd9758c5d7bd129d1ca9d61c425f9749ea64faea51e2cc55f1dda2bfd2fad3665eb3e51a16c34dbc4773159454debfc3be3768f6193113522ce994dca68f7b63fc91ee5804aa9e5365d59055fd1eccdecf36d84d86bd635d47b964f92d34de3b809d94da2ac6c5b6c773cd99a3c56f64d4b3f4a8e64a29a92c8748c188ce34be0533afb28c0b2bea9bc7ebfc1c12e9d5d867720536826ddd6a5505bdbc50b6198d35d752a4657e4a29bcc77f81e39f531bccbff6f845226ab9e6a46c692db3eeff3139c70fc144ab84cdeb2735feeba5128fd7509d56ef82a85479740e96c5a91b3e628a798ab52f7f51f)
(br 116
(br 176
(pk 5 15 0x7e7cc374ecc89a077996b3492931451096af9ace53b2a4af67df175ddf)
(br 174
(pk 8 28 0x13cf53f1a8ca97b1cf450f9a1d57383c3b398fe52f22b82abe175a2fe9b723dc2c1621e24b20390c72527ff347d8e7357f7580332363d8fce67f3393e3dd79f35784f0c05acaff285897a9cc428fa1e79579fc7f721b951ecfec694078960e9539d7b45dd12957bd86c958d8895b63fa677c9e21b0f8944bcc434bc721ecbe55ef63fda495eaa7f43761e8f9bbabc3fd15a49b07b12db42c4faf8f79992c7e53f47f95016958a21a544cafbce919eae139dd80aaf2eb0ef52290e9eef92f189fbb53250987e9bb3d7)
(pk 9 27 0xfdecfe790ce04808db0d2f837d7963cd7c3fd50993cf34b723fd2331fb0676252c57ca6e59e6fb09027e9575e3db4ff78a2cf25557b1ca97aabd77bf51ec7ba75e2c393d761b688391c5eead4e8f69e3fd232691f5d1ed7928586867998fd886eee044e25bdbae3d8baaefe75eff4504d48a69180f7c3e7d743c32b25d4594ecb26a2949880853b763e74e97637a2af75c0f7a8e55fec427d557abccaf268145297b058aa218a110c0fcc3f7988776efbdfa9cea5f27cddc36d175ecc1cfd97eafe8c915d7f91fbd6302d5f7d1fa298a52f48f7b04d4bbe8b4c086a64580fcd2fb1253fef4c4d5d3a2127d676eb2beefd5a21b75f9c72f64f9bb81f7e6ec0b0c81e7690e8a73af11ec6c5d9ce84e9d0dcbe5d8e46e49f3a463e63c99381609d1b33e9feab727666b233a1e40de75e3a2dd61e49354f664f4eaaddf459525faee7d90bafc225826db1a865f4b3d545b8462dd47ca15fe97caaf24ae318a593eb392a3e50a5f3f29d3398fbeaf8797df9de8877cfaff68a52e7070671b77d567921928841b5597d5dd14c4a7a7)))
(br 101
(pk 9 30 0x1c277d5609619bda27dbf8fd872ec19d738a64a245967ddeb3e4b072d542419dc31831a898778f89b4e97fb92afd59802c333635a74c55e14ec19ae33c955368ae7c3879cbaeba2a0cd4382a1e78989553dcc53b64aa0b39db2090157ba727a1cf2ef944a143d8ccf9f343f3bf8f205da84dbfa1d5ee73898cd13543df626631dd0609479fc84e7bd0fb2b05a16bd43c193f099ce9ee9c050ca1ee61231c5ed28419ae84ed09881f3908a7566858c9cc12bd43c71350ae3cb393707555c7cf17f443d9d94ea0c6777d6aae41f4e6d2ab4e55357f0666d1e10cb2a9fb1cc4263bb93edbdec727cc6548c3ba9dc4ac8ca14bee159b0d0f2ccb25de80b393f23fd77d1fefff501957a1e97d5e9d0163516416f15d9ceaff619bc19cf98ef5344ffb0ff8ca651561dc2f104bf8f3d0827bfe8ab5d5dcc5759b48aed3c192f832c339ababecfa16246879fc876a7399e57eb986bb53a7b38932ba916f6abdd75d9fd0f78d98af7b75fd473bbe9eda1742af3b8a236bd8991e4d72fb4c993d808eeb35dabc0e5f8844d5d32f90e866c391f5378ad436264f77dd72f)
(pk 8 28 0x5fe68bf9a3642649f6857f4ae4d63578dbf6a5fb708f306c1b494af684c4b673176457431ece427a23fd7819da10e86ce63f709fd64806cfe32bd7e25f73763cfefd8e4fb7f0551426c6af95feccc4cc3a3fb1bd52a787e36c90e8ad5e8a7b10f1a6b9e9d24e3accfbd707f6d1dd9f1feff1fc14deb261b19bc778f2ffaf8f67e00bfa1894f78905dc74c6265ef5c479f8ee3746b8ccf2b7dfb73ace0c1d3ba2aff61bae4f57b450f33383106bfe2bc97fc7c12ef8747995fd5500b8a7de7dfc095fcf65d33a4f3c874568f837dfd57d250f5567f84cfab8ff6483c641a3e427dc72f06d5fe8f2787785f6efad731831f74e81f0ebcabe0a87687bd47796179eed4a1))))
(br 115
(br 171
(br 174
(pk 7 22 0x72b92bb44dbaacf8942f8c99d13696d95e819d7f6807128ad161c4ff38ce72d52782ab44add18d3f7627b9d1657d903bd73953c277b5a2fc9954eb1245825df2d4ca90eba7c544f3be66e981916bb2274157293c8839f1e4caec36ebb1245acb44edabda2f620c01978950dbe6948b77d86f3)
(br 182
(pk 8 24 0xf99691095cba2db3e796959c6675f6ce52f23f1b458b0b63ca5549947b0ff37b075ceeb916bb220e9edce5dfa0e917860eb6cf6e709d8b6897456092188be89fd7ca245fc92cef9874a59f278b51ee49f5fe3c95d7f9ff6d916cff28b6cb44b2ca02c9fa74e52f33f25cea2490d08bcf22b2eaacaec6e7516d93c270210885e473e3ca353ae13da1ecf94e9325e40c45a3f33ecfc8a5659a3dc88f2157097c25d762404849f28c56571e4a339becaee1158254e93f1b3e3fc3c9cc7b3ebf19f1ff8604bec646309ca2457bfc35b29294b38e76473f30f6436673afc9f2780a645fdf)
(pk 9 27 0xbb75c7b39ecec6056bfe65da7ceba7876ddc93ef29945e12b320a925dfbb0ebbb41ed1b458b0d9cc9f1464a3c79b7bc5b60afcdc8578d0f0727d77eafcd5ef647faa4967bfc52f23ce2aace234bdab3b0e7b24a19f5e55e512ea3d14cbd71cf5476d9c8893f3210275f332bededc60e8a31e63fb57edb088f29550558dcedbf9e7c02fda48f3191a996ca2c2efcdce9447842f3f330d3c9f2af28b95dc389d7258bf332ad0658b27c2572bb4c9a44b8639922b18686e54ca92ad9c3dd9d818aec3af2ab28a47e19b222c7b7913f1647ae23c9a479e5297e4bf3776182a0e9447326ec4f250dfb4d1279787bd160622d22574689a92a3dcadc6c8bbc3b31293e9775feaa0a90ebfec5ac612b68aca5e45a2f7a86aa6c8f6ae5faff2eea8093ca5528e8325a6eebb59ce5a2345a73c866f6252f0794a430cfcf84ca8cd2037dc79cb860db953e12aed987b3cc9e996da2c3fded73ac874ca5c49f578bd8181a9cc9ebfc64e47e2f3d87586a2bb0d814331ed33ca2d7da592c20d20dabbdb945e5a7ac93fe3904ef26f2afd279a7f98e5f332a65819f72a069d)))
(br 155
(pk 7 32 0x10f563dd98c486b31a7e61dab27eeded15669dced88fabe70ced5d6c2e27fdec84bb2abda78215ad5b3c513177c64efda409d0c939565add8ccbb051ed940bd59894515d15918acb7cb84870494442fa61af2ad6b872ec1caf2f52349250962aacca10f174ba2138bde7abc3362c9e92ba0c45c5e0eaf5f956ff)
(br 163
(pk 9 22 0x3a52835387689fbe2d6ed1659d3ae47cd3377672c923267cf23e615abcf7b185876201609cd3f7eed25b6438872bb6ed51f19838cc9272d401efdd9df7b31301ba16dd9c6038f2247c7c8f83430bb4f8a7029262e5df21ace77c07e8d83a5e09c5ec367c3330b2814ab8ccc6ed6a3da1cbb53a5e5ded9325247fd14a3ac6908fbe03e466757b1294927066f20cddf1ae02c5c9d806918f612ebad13f764f93d870390eb36dfcdd702e34240c0f93ff375ce27aa2c9b1b0332efbfea8fa9312d4150399442b397c6219979df0bded32ebd9c614c942a2279615c1397dabd457054b489c49c0438da9890ef553ae17d29d2f59bb2ecefcc99d21d64da8ffd85e7201a75e4b505f6a4a476c9921c90bc13f7d24da87ac9e51f19dfe7a8b4c79445c426130e613d9e442b35a8f6768cd6923c5c7bf3d68ad849dabfcf2cfac884329659d4f7c77e0c8b53a2179e198e2b597c10c791e2fb62d1d1ecdaaa8f825643ac34b57ab)
(br 176
(pk 6 21 0x2557a9db38f015ac062b77c7578baebf29d4f14ed7fd3eabeff301b45d7490cc6c02f9a4bc4c47e8a2e5213aaaecbab5)
(pk 9 33 0x23624a3df2d4288998a2b2866064bdf2eff2e4e21e25e7a9182e15b4857bb12fbf8ca65f61cbbd720677dec5fd3a09d5e4bb81f0a6aa2dc9c332276ec363af2efed01252ef0189506a12bc07e601befb9373cc060f9f9f9bda024f8f6a147d8d0c4a4586d7faacbf0140c2dafa462fcba1ba744ba745d87768c4cbdb18abcf98cc81b0d7f97e87059dce7fcc6a994a2ab4189c33bb31ae8464aa7461af61d7645ea1181f3cb3eab054a224e5d2d79e40c33624876db0eaf2854eafca3523c5857139da1fec7df2d63ca25dd5f5d64696d827c582a40c49c3328457b9c2fdf0ff7b21d4eb0e02255d303523ad8b4331692c06ed8b12ebe0fbe519776908dfeab2aafc27b31ec860abcf1ef1297d5b3fe41d9b1aad7f97e9b552909e6416dd876b22fd6a51059762e55fb3c92f7c9642020baea0c8753a7b5feaf6d8380a6af5c2f760250a9192838d57bef99e24e1ffaf5186630ad6ac7b831db7f809d7e7b73b19e4a2d1f7c890edb19ebfe9d2ea795eeb8335797e8a40c265e52d5c0eaf0871b9ed45c6dc7911760c5a96c499bfd674429bfd4eb44b449c835fc9)))))
(br 155
(br 117
(pk 9 26 0x3c928e5b5774c8fb51a34c68f39b5df59a1e072856957a530faa9357ab317136eac7fa2f69d284235509d76b5f5095343a3f4f3eaf42605369843ab38a773ca01ddf2897ed18b96a8067913574b5b2e736942c431fa7d4a5093e48b09aadce77074c22cda811dab0a29e4775ebc41b51629900e2373bbe13a9aec3f514cfd3ec776521ee487fa8653b8c0c0e51a750b6f2bc6928b9eccf99e799489d5999e694c974b8b9c0aefa2c5aa50cc877cd5613a64ba6246d4ff78913a515096b6a1199e45d78fcb5a631c39ff01d7100edb663c81e3c710cc4a5e3484e255155a654e10d66f7cb54c839bc7fc4c4a5fca01fbf54ef9df396d46ddaa5628f9a74540761ebc073f3be5094f546207653384ac23f390ba2af4a74cacde251d1823c93d66075d9423b8bdceefc9)
(br 113
(br 140
(pk 6 20 0x1e4ee252d5ec9aa46925f93d4c5beae6b5d55c21cd854d566f5e875762b3696bd7ed3af3a795a8acbf70ad77d7cc8355ea1dd6b9b3e8a81f3b45e80ca6425a8eded)
(pk 9 27 0x822bff6b529deacccdd63b1dcfb7d1dc3bd9a9184bf7693c79f6ad3a8a9f494faa7482a6854a9b43e73ceb414afa922f713aaeec7327f512f9d20f4e0ce7c31dc4e7fb6a8a8669f44285e94325faad54274e8ce951dcfba68aee26e23cb9d29cff4dc6d609b9e1e5f60cd54559dc47752349678f16e3f4c43bad0ec848263d7ad456e0944264f42abc275da9aaee20ad7a8bb8968ea31b510a57ea03061fb4e96ad4828f3b877aa2a9dd6be750c20d3a5a951dc42ccd5dcc7711b894d684ebb4e71390d3e11e3b3fe5f8ae0b0c5eaa215d90c7767c9f2d5a4e1d128211dcff8d245b018ead4c305c24faec5e73d5e847b5ea2894ee43877e770b1c272cda853a75b559b9d4df6479dd683bd30dabbbc5f7e645bb2c984671dd9e3dd501c3c8addf5db17d9558ef64d3bad5bac9eb5df329dfa1d8cb98f9fd5a98e4a9f905882754c3571058629f35accc428aee3a20efc7884ad5f70aacb57bf67929daa2ae3cb4c58eaa8bf59db33085cdd38233d92b0cc495795232d12fced4731093524cf19e95157bbac77d8f88ce7d1084eaa625af9af566b3aec5d99d8ffb7397613fa94e8669f6758c43bcecbb5ab991e6774ea117))
(br 95
(pk 6 30 0xde6f3f03d56c72d4556770a1e1910367814b5af5ea3cf2cf8de3795c559c122fd2cb9877e71bc4e3ed298699074405530cab8cb543fbb39)
(br 124
(pk 7 27 0x2c4207739ce2b12541ee54a3828f43ccf625fa153272ab3b825c21f95957f6010d7c57b5eb95ceef9cce5f6c51617e7c6202c5e40d88eef61993d24bae104a1532aba744241e728c4a3f33c1c0772bed1672f27b20a3af04b855b73ace08bd7a2b276b4a65a247d59c866cffcc8a7d9b63c9b4c7cd8e2103fd8b8f62563d2fa8e62179)
(pk 9 30 0x4319132ebd942f100b7b13bece687d903c2742d5b21fcae9d55e201d2fbe6ef8ac11dad9af2ad9832fb78b1e3e0af43ed9d9841764059557715abef3d68324a5a85bc566e72857aaa9d8c704ebbb542d547de2e715b906506296a7b4793b789cb9f4443df75e3e420d786ccf2068f457b56c654f28ba778a49d40babca3a75c9ddf0f95aaaa294e9d5a25e12c297405c547d8ee753fde2557bfa16bda1ef117e7cf21f58754aeaf9f71eb5d1534959ca15ae33b9d3b00b197cf3b3e67dfb4a7d5af125435fd47bab1736af59f3cf0506c2e8a4592988f90c52d9157f6ca55268649ec325454978b45c22b5d916e4653a83ab2beb082748cfcb5cb52a13a1e612765f8c3151e34588957cd8eaf628f82787a91da9da5a0978ace2eaf8b42e5e4550946c3395330c0e2f7cc8f63f5ea79291ab9098eaa1b45e05bbec4622b33a1e4b051ea677)))))
(br 159
(br 103
(pk 8 23 0x105b71c1f9b333ae9f02b713743551b95547e02f3e096bd8756ca2aa6ec1b21de3e7333e5a6f269ceec56c8643f947ec3836a06ac3ab7f36664337944dd2d47ce63f0179f83f604d05cc23ef895c67321aec0b20f7c23185b4771f89b6a8ffd3904e19ef29f1d759c1c502966b4794a45d117861b53758eaa5ac572accff8f29a63b397f4e95b09c7c4f4519cdd22d50caf4fa773bff60581411d9b3a1e4c2bd028851f7cc0f731e56d780b37b922aa9c9f9133b3992b0d8df5ddc05b6dba5d17987f0e8f807119f69eb32856726a28bfbe728cd5ef117)
(br 99
(pk 8 26 0xe52690f573caf58e594ee19041c13b3ce6cf8b62864e44dfa0baf96d45e97d6757b44c74dbb1c5058b179ff2fda2af2682af3d67eb8f2122d53fbe5dd981509acc0ed150aad2a2e3b8fb0bb3ed14d59c3a996e2dba68582e05ed414abfb7cc2db5571370f92caeda29d055ec19a34c0162ed126daa0c64751dc0767907189aca75d56e4f5309bbf4fc993d45d063bac815f32d4ce8780a175a75dc824c5d59cafb5767c50f7d1fad83270ccd33bc33ae2e61ab8ce878cf0947c0b10733629d7723e8385cfc75fbeb403c519c2e5bca0ea5f8dd4d1c2b42744d8f9367ee4f993c8679e57d135f61e618c8193f4507345f5078ed419453b91)
(pk 9 27 0x12c5d87f06cd589f8ca362c2583322f378732d4e7071a5b686d4daadca5752347d6848353ffb3186d531792b4ee359a95be5f651815e28f9baa465772bc89b5bdf67cc63f4abc483e857acfa3fc23c9ff2dc89b8e0aeb5280b8ed15798f1f3933ca333a19299f9106e641533d7a73394aa292ebe3ee9d2f788b96a5b4df341bbe6129ff4e8d8b82a07184bdb6f2dd60bda95f3f1e55b8a17af70f90c1ac59505d48fbe13c4f952eab6a46eb94ec191e0f7957b1d691e61f5ae60ba67c71829aee556e3394b1d1e514c4ebaefb5e9713fe34915692f95df02d66878151f39824c9e24561c6dc4f20543c353bbe30ed0fbd0ffecdd47c2e3cbed0e53ab577df6832f00eb30fd28be290e1d80f1f5aa1e1759df66e9a74d82c3a449677cf2b50ba91acd32b6cb49b155f7a87424532d17865df52369c42c733d2d140af102c456f4a9f8d3da8c23a728fb69d72d45ceba7d595f2c6a6633f7db289091b035d43f43369cbbe38968751fcffd199a51081d66675d0abc5edb32a6c4d6d523c638a3efa3a721782c22db3972ddb3e3f0bdb6f52d09866af63ac9e5bd569677)))
(br 196
(pk 0 0 0x0)
(br 163
(br 95
(pk 8 23 0x25b16dd95567ce54c298f3f1763f63a9ad57299cd584d727977d6a0cd7422f02a592dfe11f96f3c77b2b5259f87f5661e7dc209479e43524c7d5c3faa4b72369492d07c2792d70cdb9f56056512ad969390f724cc91c81589d0aad7a7cc5efb53b6759d9a59bdfbfe081b822d5c966ad8e41f7cb5077cdeaaa05482cfbbbfcc7c597f89cb4b5652bb985fe96de077cd06fb10ad46943e096a5e5acf80ef25fe77259aa6fe9680ad7b5b5bfc0529f3657d21e3619825ff76315ab3c82a320f09dfbd248efbacbfc5a3ba0e0d34d8bd7270b286d2a674e6194dc78b587015d8e24face075e9d7650999f54a48f553514c956ab91f1a80be8ceda97fb92b9f91)
(br 103
(pk 8 28 0x3162705c42fb59c175a4a51a0c0483b22d45ca28fa0cc32c4a834b3b817fb1b058b2ef8992a5b696a8f36a59f87b4b5a2d8aba94497761b7cc7b17c3e3462d41c789bc8c208b6a3e597b391f8985ca379d496f00ad417abf405d0f6a36ad4bc33252af7c83130becd3ee38464dfe115daff3d85c86fa5917a6fbea44a20ecb690e3f7cd033163329d5d69772ce0e36dd9c8b36f388e6dd5eaabd9f302251edb4b46909c894b0c732d09cb271378231359bda02bd148716f011787714e7be252580c579176f98018bfbe4b13876f694ea7403255b6ddfe04e6ea840b53a2e68914e87cb0da3eb261727219cce4eca831100abfdcd28273421c405064a727e2761c6ff1f25fe87fd1c889d6d6088ac3e052d8209c3e4a33d8cb6b64c2739f)
(pk 9 27 0x35b21bb6a2f0ed7670ebe113354a1e72b5610174e9c3ea33e579b277f6bd16a7139c306b95cfc523f8b2c5aca41d30e2fb47c64e661da949e481b160da849eb31a1276c3850fcc0871a7429c4ef677c4cefd5cb79e2f57c9cd4c5c30cf53d40bc3117f7df6dcb57c8f74e8ef91687a9d5989db6ad81e3ce6f3c5e09df11f2d2ef6aa6ab23fcf47ce7e8ee30cee6109dc22f6f95930f2d7a9947db8b6ca71e17fd29b905749bb419b42e42352b2dc50f5ef7c2189df4df2532c26ef8bc5ca6efa595b0570d0642e65260dfe0117177c275a94e4341016048dd13a98e0652676dae43e4fb8fc7b335a1901ce6ff27873efd7c8e4ee22f7c6507416664509808ce731ecf0b513acebb1c89ad411dc32679a8caf9a648724720399cb524773d90db67e5a9cd7a43d4e2e03b711aa296a2edb9e4f47fe91)))
(br 167
(br 176
(pk 0 0 0x0)
(br 103
(pk 8 25 0x2fc4e6319089d763c1864c752e70114e3bb3198eaacb3c23f4aa332a97f5e5784d8eea7d5d1ecbf6f04d4643c6f611de596a137275c0e09e308a7dfe2ea517465bfc43388465392c92ff129d7119edcc5fe40c332fc777351013efe610e0cc0df3b306e4bda00abca27d24f061312fb4036b8db762ef17d730e6b8a37f935d251614e81da89701f3d7b9cfface6f2fca2025d09916831dc3bc95d8bfaa08ded8b23dba5596cfb90bafdddbe6f6984944abab50109906c0c1cebbe93e44e801aea5384e02b506d2946920759974a26b0475da2659a26bc425d3928832dd1ce23b531a696a94c5fd4917)
(pk 9 35 0x7c85d353358913718ee17fabbe6b3558ee02246b505f1a6dce9ec4abd482713166835aa7a063185d3d663be2c1871ad224f760a8665fb12e75aa8452fb5e96838172d4fb287857fb6332abc0b41bc4777a9589fe78b327ac8c25638994e58ecfa289e2e21c3d344f3bad4b69a162688c09c33630bdd92c64bb72fa1b08c5b5e067f350808eea6f61859f1dcca737626dab335943c56ab09a6cb4f75b2ff32c912c270153579b5ecfa56858eec35aa6609cdb416c74dc19bb9496bc2e4ee9c0f9422b0f922cb5611cd9d6b8761ca7e54f2f143da2439b08c8cf20c64ee23d6b757a206ca13e1973c1984617241c9328cb35c539340faf477039ecebdaad8a385c994a75e9f3246458ee3d8c8b6090d80c0b1ba9e38fd9761c847d78332d78834f6035ab0cc0704717d824773943fe89eeb877bb412b60e937f8e50483f6fa9926a48b91)))
(pk 0 0 0x0))))))))
(br 117
(br 174
(br 136
(br 114
(pk 7 18 0x52375c8702a6b837193cf715b18fd4c07d850c6162831bf2b039f34f4190e1da3ec9c438227a6bf282ee10cee75415fba5a0c3a62ab0f069354d328fa5833eeaa2b1361e64eeb9a98dd702c67af92a42dc29568a1f540b3ae568a864aa7e627acb297f1a2c23fb977e472f)
(br 110
(pk 7 20 0x20cbc52fea460736c4a8fbfd512a7a6795754d72e8bca333d8683af08783509caeb89867d54b0bbe5aa074381686d10746d618ffd433a84a714efda469541814fe79e5e27a681fdc7f3dfed7cdb0acdd7f26928960c274cd12537cc9ca757df375c0edb47095df736e2371351d0b4b09874472b5356c7341fd523c620cc354ba9d6131fa1ea6d115c1)
(pk 9 43 0xaeebb04b1d4edea58fca4da8f47c8ff322c34561d97548c2655ebb46d2a64f1cc7cdceabae5d6e703e8f3dbd391c3b4179d21d1f432a9057a861a526d455ca0747f68436c13a07a0874ba62aeff361190db4327ad38c5ef3ae9c87f713c340e5d52321c94c6be0d06e302a3e82a100b2b0f1d71b4ff0f913ad5dc95cb4e82bdd6d16764f6d08c6951791d2c35d48d84979d8fd93949c8753275f9d097449e2f523f7f99e761e1da9feebfa9f37b99c820b00f133f2d1eb94221ca86abe2f21de47beda540b291f8ad5b039880b821a57cbc26aa6d832c55f0d17b1aaaf4670bb97a97a4e72a8410d3fe60982c13c315876a7f9429f2e9cbd57dee2b1f876621ac9cf9d233ebd7ae2e07f8949eeb98c9e3f676458d41dd62f09a9fe0d537ba758fc5e224f95310a74f50a91b0a1e7a99cb482c87375f2cbe02cf9ca948fc444b04bd3387441634caa8726a918265233a168f94eaf853eaa477a4df74be4ae330fae2f3507364f54867d3547a3eafa1f067f)))
(br 145
(pk 8 30 0xc600fdcc75ddf91ca1cc0c05750c25e3a3455e9e62698d5e663aa27e19f3bb176d211ab60dab7df3bfae2ca1ec74cba6fbbec4ebf39151a27ed82f834d73cc9eeb93e96afe55230381b79a52847b832734c73a05b3be55729e30d4f98e236fc994a1ef86adf984efbddc978ae613117d7c1793fdfb4a9299ee9aedb61cbf77d06e51a978662962b48fa5e3465174e745e650e384195fdc57a62fd114cdf5db89d5330a2480cc4c0c71d1f9a1ec3b6c9d7ca37cf9f2a842f43c4cd0619a64c6a1ada9181cd11bfe1c66d532b98a5472d2ef929ba52a617cd7036c5caae438e7bc15f973b5dad773bbe4737da2a10c8aa12995377de887f7c957a473515e2969df91)
(br 157
(pk 8 28 0x23285e63cd4e21f7c0ec33dc4c7e272975d2cda03dd7ef4be0f329cae2e271e6dd15a5b3328cda536913e79a1c37467f7dc35133c8e7a1e5399eaf799f4743f571c87613bd171e62361ac94bae966d1e7bf44a760cf694ea78262e7990f940995d86992787744dd28d2dcab26d77d289903c79ef1168619d42689f81d5b2b898d21a9157dca8e3ebcc6a6136b0ddf6fc3b8cd17f)
(br 163
(br 115
(pk 6 18 0x571c8c6f80fd5397ad22584e5e7115d3e43559574c8f8e2ae2f1938115d696115e294b7e62246a777c29e65df8320c152c889973adb03e62138475e15c8a3e94f3)
(br 49
(pk 8 27 0x14211c157894aee1879484e20a53882720d6c87edacd57ddbcf0dd82bd020e2c53c13ccd4c9a747c014f1d1048aac62874c13905289826689d4d156dab8fc26351f5e814df06b90cabc9507d4017cc0b62bb57a66b0d8975d1f79e69d32f54705c3450b1fa74e09d0c8ea63138a669066b805c3d4cdd47cdf23a54c827e7bd41e14e4be7179ff30d41871ef906cd75c9fde3e64f08c97c71c06835383411a9d33c9c1bdcf06a392b893cfc032f1861a078fcbdd72b9424a0d27c32732192bcf1f8169557a29c90f575ebae2e3391d06d23c8c3f515de1d3142d5e3f20c7c13e384c138d069782695e612ed9058ef377d152c3a0e8993dd7290d07)
(br 38
(pk 8 21 0xf25513e3c8a5a3e11c7101a1c960eef7a862e5e6050d1ea11ed9b8bcc049453b27fabcaa994be119e6afbb2acb5ae83fa57a642eeb9289966a381b75c5f0c6f83aaa11074a1fb90c3afb49d5df18658477ec33c9a71fbdaeba501e59c84fe989df6198694bd96365584e220152c27aab2620e1b4323cdfacd7a9cce76ab1c26c3338a147096cd2bc19bf3901ef8205f0d8e70a788bb9ec034d72d3065e2ab0eac9e4709d3)
(pk 9 28 0xa4434188c832c11ab90405f0e0bbc341a72a4c247de70f05d1f5701b76c3e79d543e3cccea7310f37d172668a6eeac2c573cf1c79a09f8c42eef0dad8c321c5cc35719d8e19a5f2ec947eaf79da437d4e56d2bbd5e833e8ddb21e828f9be77d2abd2c670e61eae02444aaf23d167d63dae22d5e9e25c33be6f92fb10cc82951f961bf55864f2ba920f79dec33be2e7998dd97b06efb77f9b6855b823f10faa611f82caada416208b079cce5b6e11d6099c620b98839117be746cfa77eafa80b4382eaf571ca846f8463a9b4272ace29e20d55ea6482aea4bb09c97ae3d50f861183430f30fd546c5c6f49c2656c964bfd2704d27ad8522343e024bf1f04ef35395bc718e238313dd277cc8978ae387e9783886d5578b867622b93f6682e04942fdb09a3e278fde607f54c4956b88cabf587c5e053e60b8d8170c56d8c1c117b66989106c5e9aeaf413ccbdc3ef02238d509c7537cf9dea3ec74357bbc341733a5f75c50bcc260e9f206a0f6c53c1578bc1189c27a9c897a04c3990992d310dde995a43375c5e878a15747))))
(br 176
(pk 0 0 0x0)
(br 172
(pk 8 28 0xec634c2b0d5399515f93efb8ea11b6e9acbdd2ccf32a2b7e5d0397f8c11a96188b0f237447537c4c1a0ec94c45d0e0b8a7dc527962ae55b49ee7da67e2ed5c0ed5c5df5eafc9947d11e35a71c21c46c39df32a91c56913835b64afc93e654bec490e1368d6cfbde2a9976c94f2f3d5b4530ad239577f0f7c6954cc47e072ba394df3578918e427b92b996981f08c57709952fbeb5c2e8f92fa3f7b54557da611aad5b47c6ba2470aebb37d2ce38714e576ee3f8ae96f9aeb5528950e7788bef8986f9fd775489d2394f696fc8811d509c6e7a5dd06bb038389df3c6cf235634c07b491cba08f0eef56cef3f09c1)
(pk 9 30 0x89f45d5b3292c6275946b7a07846bcadc12ec2f8c0bc11d4271195fd11f564bab5d0b17309e46843a7b6d4e414abe60a9f98733ca12fddf5793cc64f77d2f8ea53974dffa85814caf309ef30d076bd3f57742c73d896894e97c756315fb8db798f31b0d618ba9bad749ee761de6091eaa71ab6f183b19fdfc0653ac0cd10ff01bd1cf0b5762532554b2bb1234db3e6af799658d3069f9690dc31e4d1f9a1ca64373ab63f3e60e07bbf224d113172ca9b0dea216e7df298d1f84cce603384ac2b3273ca5dfee379e38836f3f6c6a5090c7cc1e3c03c2dbe18195abfbe15f384de630e1835626542e196195ce40a8798e16058cebd62475b193b9606de7871c981827893137ac3989d29caf73b7c2b7d1d3123637cc7be995d56c798f3fa373d9d9c87436aac33f8220661d669c187e28f1a994f6d8903a0d2f84fdc822163643ef47e21f07e8a37d6f90dceb3be9e4150b115eefc11d209aa652d1f21c26452856c31ce0d99264355f1c57529d891275d02a9a50d58fd2f46643187ee62051a50ff9834fcf9c120ab88827de458ea8e0db6d14c20782a8eb79e4f21f4b559758709d5b5a4872b8aa14eae8747b1295df779babb22c3e3f7f)))))))
(br 182
(br 141
(pk 9 28 0x1b4a023d1a6632994d8d756df98dc331874cad2d872d747103d1345748729d134a08687d33bb58c4f7d871b0465150b104be7fc3b4c3643a8899aa9ceda138dadf1944d8714d76e7f1eb942c64823991fab61773ba2a7377d328783766095aec3e1933d2dc243c72772561faa571bd4a287502c77253f077737da5a1e8f84067737b469d6f2196a8902cae4733f0c47c748a796f559712cdef8e5561e4f94eb68c1ddbdaa2587d8e8a67a840bfa558f1031b0cc00ded21c04dd5da984ff475abca76dab62311c3285b6cc0c0fbf2057d3feadabd2d0f372cdb386f867cecc6d77d28e405becdf4ebcb1299b3e47e7cc7205894ed9d324bfa8f9bd0f94aa6f452192988c44c1c578ebbe858dc56d19ca9f3bf125df97c878eea136b9cb4a4b79cb66877c31e744119957aa839691436701350ee925262e756d671ab0ed1725324b14301ddf73e2499369f976b4b0fd7ef)
(br 136
(br 114
(pk 8 22 0x2d257e252a46af1fcc84d9903abfe615a9d54354357d0f0adf605b91bae4ae53c4ddaa094b1a72a99cc45abdca13bdf6cc9cdf82c0a197f1fc3649f6e1789ef324f0999f34eb68435058e6c9c77e739526acaa357ba91b95bf179ffbe4cba11d3be510ae49efce739ccc9c2be9c68f1f76e89b0b52304d29df878fd5f39dfc4cf7eacaa497f29d2f23f2b3c26a481d48d0b0ea972aab7e3f2abf83fcbddf1dc5dc4aa64f39fdc2ee537f72bbeafb1)
(pk 9 28 0x7da7abea615f8a3e4331f73dd464c98a50d7ea3d56aa37048ea94548c6e7d928dd5e55c732627d27975a34897bd996727be2ae49290d1e53992aedbbe33d24952c8e8a9489813f5a3e50e649377ba3edb2ef1b9d3ecd4bb64e62508331e3a39b9c094c8644d3ad240490fe26ef11121cc474a4c38f86fb64701e1dfa6eb0481ea748ece8abe2da3bfe2c37da3efa6d2fe53953243a181215cce32ed322f7d599a83b2cba7290f4623aa9665edb4c9f474ba9213a6af8da2b1789456631913fdf666a46c3baeb3d184b8e3e15a3f7647e481f38ddf02aedb6fa61c9e72e8327e15cb03fdcee159f6a66a375582463df03cf7fa87b94167f17e5d2384ff752357c8f3287a3e4c8ee942b8f1ee0f1d1fe49ee0a6dd329d5559567f1ffe948eebd479cc861feac266d74355a302c8fca175fd4d7a6e39bdfbfbf0d))
(br 121
(br 123
(pk 8 26 0x24efbcbeb78dea2b5da26eb122f75c4d766a858e6d3805cca558e8f74ebde11326a928717e03a49cd1e1d625ca03f7c4d0b1926437afe4bbfce3bf27330f2df8603c7c523993f0e45f323ca6926f51f878fa99ab37ece1528f0f91bafedd66e23277ed747c92e1e72f4d4b35b73ce7a742cf0309b0f9347f2a77d241677c858c9cceec3016134d4ee1d70ba747e1f5452926f145fd86858fdb4491fb4fbf)
(pk 9 31 0x1dcef95faef3ca21d5a436ad94eccef9e232f7eee492f8477caeadd58f04696651324e8a3e723472a81f4e81362534dfa1cf1a43645eda91881839664f9911f4d1f00323b84df6897e1d6dad2993beae9492137be4ac48ef9bcf6240eadaea99176c44cf1db47cbc872f50f02caaa47e09310bd55b4f143ead14bb4b2190e9947c63b6773e64a021329d324747d5643eaab954c9c1c2f0bd77546c97d1f5e9be133cacd569727941d00a9daac381c6a512ac7dce5f84e5da692e91acc7dd3a944bb68a00dd9bec38468a5f9284f24fb5723b45421f7941673738e7528921de51e6aa59168f688d2eb94d297e01439279c47a51b795324f3965fda91b90e40b9cd44a8f21c04bf57a91c3c47d5e9c725679f56394bc734ce69265ef8f2951f739ba522b77e648b21d0f56ca2f10490f2f2b66dbb12f5c0a04d98132cefc9688f3d2d3a138069186ae72edd0a9d6884ea461ae73a2b73b967ab93201e557b9c8b5d85fdf74edefe179ca5fa4a9864b8aac8b1df07ddbf80f130d90d1fbf))
(br 161
(pk 9 22 0x1a22f1ffa7494b22bfb278944c370483c579449e13ee78deec2b572eb94e9d422464dfae4dcee9918d126a7ee72cc90eee6b5cc49952091e24d75de75323252b077294c8f184c9cdb53235729dab3e94bc8940794f28dd9296eb92494c9d8e073f0f237992fca157a68a55cfb64b36b8da3762374c47775d56afe3177134927768b952ca77089a1ab6aac5699a7e7d87926c8563be3344ab80f6bf231a6389a571f94a9b0c68e6b629f23454a556c3eb893964c4a145fa2683a918a795bf8f01e5755893b9dd7688ac6ac615d34bf1a5cebd75c0e1355a7abe04e364bea9192b3c8f0d310ccaf8bc3fe6a13c939e3cc45dc4d1357662af3fec397e9fc8c4f679244d4f7d6897e5d508ba0e2789813e7a4621e7234df290fc4e642be91898bdd7b48d3f2f78562c95857e26f099e28a1ddbc19bd591b4264857874c2b07384ebde84fbc53a9aa4afbbcdac4f177b3c098d3d34afc944a775fe9269198d7a2284ca2f1a6657e5f5a4c6a129d28770789aae03caf48c18d81a6e884dde19a9004bca76f99f7)
(br 171
(br 101
(pk 7 27 0x18c5f869bd6412ef3caaf91b9cbf53a9d618f2ca3999a0d69c3abd925ebae1d77c5f80bf8eec6193ae35eeb39a924ba29c655c77caefe1d4786d53918bfe8929e7f3b515eefac38bcbd40c3657479756728d9a6414ec5cb7e3b95d658d86492ba3d76321d1cd9499fa4f13c6b546d2bd7d349939955334e926ac2f1b1caed5f94920211bbe2b7bb0ec37d625d713)
(br 86
(pk 9 24 0x634f83cc9381b858efeb2fa3f6fd0b63b69035519d9e7dd342f992492e3a743cbf8fd5c9949e51249e1a7f72fa5657f0eef89e927ccef3f556d7090f3cb912a4b1137121a48186f44923c83cc7bd7095f9ce7253c95dfc73ca42c2f0fdbcae9adb63991bcf249090bd57e8f35f43c6f257f1ff97711c86beb12d13ea893d8c6b56773fbe2ee299c909b198732c72f5f4acaeefb98049dc097f34eaa6f5e86ce61a50c34f9e5779101cc868ffca30e81a4aea5d179bb97511acff315c0993563931ef925df3f868ee2061a95f9e7b31762f2ec5eb3fccd195cce9e4979c5dc56ef9bb8aee7d70bcc43259bae8f7226f383ba51a0e5bcbfbcd10d6e2af8d496a955ccef8fd5c118c52ed95794572abbd361e0d3aec432df8fc8b557286a726f6fe3caf81687b97bd3cc3956adca2bc2dbf1c95975fce5133115b957ddedf9fd5564515e8c87f2b3f1cf1e414511a1a745ca28f5c0c9fca32e92b9315e8eeb27968f38feaa123fd5863f31589a6a2ef9fdcbb5f836c928f22b315513fc76b45f322fae73934f20a5509051356a73bcda99a09b393c8c39b46afbc9bc6ab2df869fc7fab1fe65df65)
(pk 7 22 0x21e95df3b8f3ee1dd893e1d5eaca69cc4de70bc6c37c72bfbf128fc9fb62aa6f29d7ab0fd0c1ce97f5c3a3f72bf8772559788650f26b6d1e8adf9cd7a1a56391f2bae267bae8e74c4dff7e3)))
(pk 8 24 0x13fca7dab1a4c38d166c9ef8e4e5efab9cb1f24bbe265598be86a03068e7be5675ca728847ce14fd727e304ce7ef7d77cd4e763f70369d77b2856fbf56644f15b0efa6d1f6aebd1ddce27b3c50b93964f7c3a653197f4e89e21f7fdcba9a72bbeadb0c3a8f9beb48dbc21ac3802c3f2cc91f5f834ac8ffb8eba3e5626369441dca96261b9fdf154ee6e027694be50278b18fddf00b94a1dd8eebd9453ecf13bb1385871f0eea66620b0eb89da4bbe5ef31b47bf094c4da42728b1c4dd75dbe626f7fdc34fca25d9e64e5f3c0e13bfacfe8bf29ca2991bd78fbeeefae894f72b0cc9e6d26b451f63b84275981d76af61cbf779df26be728969404233bea2c7637d8eff55e5d4967c95d871b2f))))))
(br 110
(br 206
(br 125
(pk 7 27 0x14d06bde78e28f84e995597e5d13c4d7642c5c3328c55fa96554bca03e38074a2f8f05339fd4a3a84613a64ba558f6dbcd8e19b1a6a4827a46471f51c8f4d11c274d0b31d23027cb046fb3d27bc27abc954fea91a591d4411fef7ace2b3ea6a3c0348ca24b86174bd1f55a91b0cf37f1b7545d27d284d8ea46476b)
(pk 9 30 0x221f2929be72c123bdda279906bc4d3dd1cef7f68abcef4309a8f8d5504fad14179d32ec0554aff7329fda2798388e7d4d03a0b951e41aa2af2a911fdc69df349098fc0f27b1aaa53de91948c95f6b3b44bf2489b5924d189abc5eb3a3e43534cd47929124a99be3aa5f2fcd61b5790e4f6dbd5fc2f7282e720e91630bd1cd72a21afc957aae8171b4f8c6a630c99510d2a366bbb05da2f5e9382e0e32a54ea293bfd554943f7f39308c38cf3338677e71521e13ff7d4a471f24d304d2845fc6ef151e0bfd548df3ff29a2426c27cc9236130bb6cddea836bb433d62a0bbdcc2652ce652f23a4889ad939245e0f1553548de60be1991752ad2679455e7cca7b7ee8f80b185e260afd4b0bda28ebb3e8e81ae945cafaa7cc772fc7ccbfdd2c752e8384d7993e0737cdba6bb0bd4e03a1b19952c8e9ead8071d7b415017ad231f7ee132e86c24ecf4b21aa99648012ffa5d83bf9eec6a40980ace5390c75206df24d4a86647f52fdf356d48d8c1504e48263aaad6220981c2382560ff2486a653aa59d9c43d170794cac65f97469de6ad82a47ab))
(br 178
(pk 9 29 0x8299114943358daef509df6568abc82cf3bf0ca275ddf1d149af190e727634f39528ca262512c968befb84f9d6ef978aaa14b68abcdcf7252b248bc272512afcba13cbebc058c8572afe7d6899392817faf70e9b4867faf2bd94838e36fd85f2da12ecee7d2f20ca82e265fbcc77c1358dc824fa5542d1892d7ee368e8a109b44baefbcc287e84c5c27fdaf8f32b1adfcdb7db29ca41ef228b3dc2e79875f695359672aa1bbd7a613f9e7df6e24b2b07992f95b9419aaaf09c5df329c163a9847ce65a23aa9984cbcd6ebfd0faf32572a4497e40c8b6d08b8ea3bbae6b4f95525cc924afaaf0e85c88bb2f4b578544b8c953bf56096722dd8bc165d63742078ceda17dad704a4499e4efe63b9163a87f90352375e3e77d045eaee53b455e96af93d48c9683f302b681757c07f7b467f6399e68e082c770eed67deb82e67193bbe59b83ac12923e5eca0f86fc92e92544bf278e27d2f579f44c6fb29f34a82e547)
(br 194
(pk 9 26 0x94bc6ef04e1a632e894d1601fb2bbd99ace50d683cb1f0992a6d61be84fbcef0cd24bcc4a93ee72719880d16254d2ea9193c22eec6e3f36eea461b1ddccc8da4135b776033cc8b7b95fa2bbe84727f2fd66b1e49b9e09d7735bebdc05f638974e14a79901b45422977864fe4a6b5795ddb46df9ab6d12fcbaeb83e111adf4a487630d77dbd6657679a08e2e67cc75fe92b937ce6136355103bb742258fa91a48d3911d7fbf69604fea4b582704ac3ef08d8b8264f37c5138795cabdd7268874c7f2f04e91844a14b2ce0564bf2ea52081bbb72b3e845a4fff5ee67942510eb58bd4942c6df34a9cce432d1a1e53f721948e3c445653ffe8dbfa822b197cd5dd65990f1caf01f1df5c5fbe2af5d668795649fd8677d26992489df3fb582e266db2a3ec64179d581bef8643ae5f54dadb3bf69284ebbf8ee8abd4e513fa69d8d48d24e52577c10a72fd106c0dfd1dd2aed9f21372a4a91bcc2f395e650b1ab6a46838e2aa559d6909942d14b6b37)
(br 202
(pk 9 30 0x430d9be45d543d56508cae5bb4eb43cbda3284867355bec432517396bfbe55916af43843efc963877c5ce6b490e8f9a715dd90ccaaf5255496d24912e89aaf889450f5793c95269b442bd2b587a95fda6c31ac5619aa2afd32b0c335657a9aecba4fe11160f955018e486adb455eb4975667355a9101913ae27abdacba19175294f7d48c2f089174c28b2dda9184ed19237c53b45f487bb50bf91c9277c59fbe3aaf2561e528af2b453ada315c130c6f8c7291cbce6b30ffcabd56cba833874c870e5b46cdb099236c78e42a72d79b6ba2848e04b38feca59f6fbe6d98792c6f3da243abc9ae52ef5c77f948e8202b321cadf5ce22bc3bc31f30c028e4192ebb455e27d33fbbe6ea47de4c9b643268912a7ebfa85f893459e3772842e9901fc8d1f54f0864a19f52953b35232ecafd32e9fc36b377c4d77c5e49df0a8db470aebcba2ea50d892334c1563bbf8fdc06da29adba62f43ccaba85defc108c4dc384e511754b5e626642f4f29bf89794728bd34cad153bb558aae556bb9223d87d1a46f3)
(pk 9 28 0x9977d4c926b24d317ea7663589a06019a3e739923a0727bc7def37248546b49ad9ee23f7f5cb4847ca4972bae3759942459dfadbf8ba4f2eb2566f314967207df36cefc97f56c7fb33bea1395e647ab2679648bddf0bece1921abc8efa43b19cb8724b77395dfdb0eabac92aa2b2185e9e9a0574492f3394e6db0c90cf37d238bc4c7f5d0a11b4afb8cb4c956b1fc439df7faa348463fe9e131bbd33bfde953bcced13291c8ae47ffdfafc272ace24da5ff184f3338fc6e98fdf8677eb61dd759df0781b6d7d72b470f11c731be121e77c96ee269e7a2492af2d99df292388a1f5659d661193e539747af2ed93c8b67c8d26521c8190d56d1396985e6e79bf859a1b4426f33f9585e9279fb986051a28b21d5b09fd72a0b93b582c7f07ffa7fcbc3aab77ca1e5048c5c4c27ace7f56cbca127dd721c14e9e5ea6ebd5ef0d7f5ccaa86f72ae886ea78caf8221b95e672a64ba0aaae3e728c85332aa951ddd722cda47eace6372032e9fd4cf377ddf24553cd1eab0e9fdf65213285d738b295b7293d1c1f)))))
(br 102
(br 206
(br 135
(pk 8 25 0x67c9e4028e3f42e64bf579743617fcc991a8fe98c36b1ae57f7588e798a82fc3f53d584793feb32798436f98145ff493668f9fd8bced2186c26fab3bb13c36b5c9e71e4a2437393f1c5233526be6a4256d1a50b3fe0a88e4b4d66130d97e5d2794af719f49f29df336a640e5d149a9f5354ce434fb0d29b6c90f9ddc914204a5895790df5ce132e97e8e23f15399f68ee70dbe64f985292487a3d232b24b9c26bb27acc0ef3)
(br 123
(pk 8 25 0xf3255e2f66638866ad989749226734717edf28b19b43a734d1b51c267db11fba4e134fdf4e61d28cc89f89a6dd67de50bd558485bea9006982ff9a3926ecba1b0673ca79840e28979cd3453ca03e255b05924fadbce267952566651c4f35d86c7f0417f29e6820aa49049aa252728dab613738485e27d3196497e5d36c5e0e6e1b9f53e918a460f0367fded21ab6e5535781cdf0ecc89902ed01fce7d94a1c964737c1503abd48fe6454bdb62680faae68591f22a3ac27ce0bc91)
(pk 9 29 0x319288b2036db1e08118d93caf33d2c92417202c7e626cc831cf911b0ece7cecd24a65050c6b143f34a7cd5e2bcde0eeb24bee2a30e08bc071331368612f43d872c4da7f47cde79be13057ea1e50b0d24b88f2878fca6331e095925f64ac3279a879fb158e60928dd8e691e7a5218ea4380e3733c9a3a8662f36c81abe3a86643b3af4c8695d8d80e8b2cd76606bac92fc51158989a9ef314e1e6f279a705436070101e652cbf098d21a64b0c563522279ca901ea6b390e5fab67ceedb68e0864ac5890cdf49f4f9c091fd278616306984ca4d6474b5d299868619b18044cab04932c6a226527cbf23ab60a976ac1b2ebe82bdc46e5ee736ca7d7a4f86cec39d059f8e73230d9f6c3352ede63773862a71bd9a19ec88be5926e063ef944c2fc497509a56e25525738d4da3f2784c5ff402fd8bd74627972b0db8b12091be3d3056a5b6e707249b756faad89eab7cdddc00d6737555f4adce29c73cc6e438ea0760617b714d136585e2640abdb7f33997ebb308673efd5325615e33e62f15e2435878561227fd01d481e03c2eefa6f96163b1bc89e03e4f380eba1371c78a4a7899b90fab471a0ed23)))
(br 186
(br 230
(pk 8 24 0x1b5decac71954c97d14a689a34a71f846f73cc92f9d314835b444e69e2781c6b924bc75db63e1f3922fa6074c9f34f1d76d26f7be93304265d11473be4f7b9dfaf4b6b3be4d17a494e6547c8f5b037180e5e7bf5dceef9acc554473aeed73a5f054274c4f798a304441baa53cf9fb9eee72684e98a474a35eaaa5a0bbe2237dacf3923e8d41239aeb632c7cac55434b13e5ddd4df41234fb1f1c794ef8a10d4b8acd2fc0b9211ab67fc6924fcaa9e72c147c448e6b3ceacef18c9550d08cfb5b0d53cfaf333b5309f292ddf6b068bd347d2f679f4371c6737)
(br 238
(pk 9 26 0x5e6e29178d2e887de27fb82a17b6fbe799260aeb05038569eef21af43a0aab6aa03fd14f7c1277e0905e61c44783ca298ffd89a7fc6a7cc561d344874e611949be3899468de4ace1b2182aefd3127ecef959136c7ce9b9446491cffd5827ce5fc8e74acef8dfd90e21b7c05f71ba2fcd19a7fc9fd701e24912aa901e0926987153eb870375eacef8bc0be547c2b534ca38ffbc4f7339e6196dfb397bb8dd0eb299e3ca72f7ca6865d3942a3e7243b5677d4255837bef5259aa090efaa4ab26a39cb5b09aef98197f24ff93c8745eb80e9558f2c1639e66e24f7c3a4d049105f243a2282621919d5b05514ac7dc9f77212d75bbef7f3a0759d32d677dd71a4a1114be37f68bab0cbf56ca3326da062f59c8708ca66924d5a6b90de220636c39ac04ba3feb3f7ca132baeed)
(pk 9 25 0x15493ce7b86e8d52aa3758be89e8e239110e0958e751ef3ddac2314baedb4135888465393eac8aeff29df0af9c1c653dd4e1aaf21b9c0d1b31e513d1ca7f435071f547ae59dadb4a64749358a7eb81cdc392ad493c4fb2a5b1c8e40724eb8548611fbed27783811e4fdb69482aeff28735347d6923fde3299cb248809a65d03fd0addf0548607046df2481ddfe5396ae0924a7927368d6963a5f7a8acdee55f1a869349e53db635981cdcd7f31246beb1dce2b2fc9a33836f969fcc0f7d098ddcec4152e81ca7df249dfe52204dc9806355eff8efc91598486fa0755739b5481a36a3c9f71b40e43269759daaf8dc35dca1bef2093d25ac164118bbfcae465d1ddeac69569e8fb6ce536f786a0e49268255b2fdf4265d03a39248e83ce29137be562f5cab3846fa5d29d5b8207371240f3b5cebd3129012184cbafa8fee7b5b676a5b9d240ed6025ca510ea4aafbe454224a2dceefaac494595a1e287949ef3)))
(br 178
(pk 7 19 0x27dff732e527be6db6b5788b5395f8cf304cf30e9031a8eaebbbf046b41e4e7797e1377cbcaf08bbfde1536c095f1a37cfb7793c4d5dc0f814bf3cc9435422fc92a77d4109a384f3dc4dac150ebbcf3415d04d0404ba7d6b729052abce740b3cc5ef70d0d60b450157d77b3)
(br 202
(pk 9 29 0x22b30351635598dc4ffa59b776d9b60492afc331b03a62bdbe13f7caee41191b6c874b4a250150a919544a72365386634981b0c9a19377c3accb34f86a4afca7957ae0ad31a104692af1a137702cefa556d1f30d67ca2579c11d70038280c72871936653eb92654950aa91b93966685a3106cc648720aeab659a7aeb09f1b2036d906ad421df38b6e9810ddcf24d159b69bbe4065090e39ef1147d8deea7eca64a02b31a1e71ce0ad30d4a64bcf051f3cc1f043fec0a09257b9eb8ead8ea38c93ecac40f6c69117d024581f1bb9cc6baab4d7471cbf52420324f7a2bc9c9a534a4f298d56f71112909b32407864c8e7b6d6775c3328b0e620cfbcc394fb84e68e0ab68e012ce361bdf393ace1b34834942a75c376f91c34f3651d7a607bc9ee4f1964ab6475d035eee527f272e866ebcb59978233939dff74161c62c3a6961d4a73a2cef9582a0d60d9ab6a4636eaabc8b36c75df23f29ce02a4687acdb74cc7274b2f8eb97acd74625377ebd3cf7509df0d76cc3c1ab6b)
(pk 8 23 0x13c1f7384f2f897124bebad5b1cf598ea6eedb15850a44c137d4fbe03e9a77d23013fe55a4b9382a5d73880dcb4cb3394889ca69a6dfd394e5eea4c7536f844e22ea6d82684efa462983e6ff5feca66eedb06681bbe433292f94e6eeb490e79b6ccf32a66bc32a062677d242a495d06a4d40d5e434f39691a2caf37134360db904a486656d742b7ba906e09e44f5d66ee21fddf6cc49cf1881f0dfbc6733c5d1a0dc77d97ef76182a53d7007d07aead94fe5b6878e7b0dca993129a93df09ead82a923391f52e5e4e7d6568d04f2ff807fbe45665e56cdb4f4901f77d2b94ab666ebaf9c8d04955f21c5ee4ee52ccce678084d8880c2a55abd4e20b0a843559d5ee73ddb49412493755cb6b)))))
(br 94
(br 206
(br 202
(br 171
(pk 8 24 0x9272e4da8b631bb134e6d8e93e9945493861c74445c78e793d5e1b6ab18db0482859b8ac832422d3b8483e7a2a15fdb95287b4d35e45a651e2f599e58ebb798ba73b93c93cc0d66371c40afaafef18b95b673a51793d5ed14ca388b6890d8e7f578a28fee2abb4c3c657ab8bdce47264dae106d2c914b78dc5623889dafa8f15bdcde8a5717b912a7a6893e273e331a8b0f8abe20ac2db629639d629431a357e925ead39ea7e491f83c52797d178ddeeaf3030bd2d993ad5cb292f31a3c926f4c6a515647efa0daa620d5710dfc927da57988fa35f)
(pk 8 28 0x7284d4f551a7f36d4e2394f5b5981cbd2f856155231c86a2a590c79624a01aa1d0dc9004bc012f1ad61464fb88e0724f2b7da2128111af0225e9eb3248492abc4ffa36fbbed5b73895caad8665086abf544f578d927f2e12a84e1a3f238ad2d5b73b588f48c8b68bb4731fc86f123e07941a364997caae53cf7abce71d317bad2a46a4f56886dce768acef2697aebbcda2b0d4778b1c5da3abced5a4d6a51e77fd68acc15b5ae87423148546d35a51aeaa281a9e79953dcdac4aa03d8a5b44bc36a478c2f11572ede63cc94471781d5e23a55979eaa0032840e4347cf30cb69f65f29ca59be272d7b44f3793bc2a3cd74192b820ffca4392e756da21a5d2382a6bab))
(br 192
(pk 8 28 0x39c3e9b98ad779a3c81bec7e22c33fa54b0ff4e64378eb4cbed694a1309d2580d2eeb39e64f0554c5fca57a5889b47159fbce734823ca8fb19f4144aa640d0f68bbcba029963a4a3e5ef25d5cac74927ab63f3fad77d88d9844fba65672a9874717d59d8956cbad141578ac0aa4e52959a5ace79618151ed1633d7ed5927dc492963b714b97d5eb5d86c3ee57d3c9df80de789744a156d66ab1b8d015e53954e437dbb0ddce9929a7ad2db72ab6921a4bca6babb33c232c62a452344952569a2bd23)
(pk 9 27 0x23c769ce4759aefc43f630215b0d0312fa380a84b26e05a58d09a5e76f790c4a22a6fe1d7dc0d2fe5319ad4c44fee5458474d5712c57764c813100a91ade46911189d6339cacde73b179f4c9926abb91ca12180f7b947f35b9fdc57c690ce54725f792bb1c45a2751acde48c3149ff3250816b3245ee51b8d0ffbc0e96af25142bb62789a48629f8fb8d6a605bdd031312dfd2eeaf82af6b9d8d2f9250da35612d7bcc627f068b340dac26f12ec6970b1e99592bde257985705ca39beb12133e978441d7a23a68934fdcf11e6548ed68257833767894227ca13cbc266f9d46d1e5ac09e732634a3abcf08d5b0cc274c84c5ea7049e5f80935deaf9ad24aa34a13f9b8232405661335d5ed835c39f5f12ba1e92f68094879925e7bb59f6673da4d3a94cd692fb59c8b0163ca8f3bb038940e8e1cdac925f98ad2b3808d207c6bb17928c7f6534c197992a4d1d47443e52fe563cc43ef820d347bc47071754a4d17a4bccd67f372994e4f3cead7436fb86b15fa81e6d479ea958c6ef11312d79ea3a5715dfdca79d23)))
(br 230
(br 194
(pk 8 26 0x8fbbe3fcca982a68b75fcc4953ef93d5ddf372b0eb3abd48c7e3881e76b5a0cab45b4239eeb73a031bba90a7fe760ad329d677271ceecdf24c7d055dd48c6c39f7c9e0cd36b947115b847303be7fcba1a6aee7395c8a3e6f8af734d768be6ab82676e76891f956beb895ca2b2f10ccecf5197db9819a6ebe33b4a62262260de137ce7114a1196d106445a3b8881d7747cf31799c6744cfd0cb7586a5675ba4e45be6e858064b20954bfe86b27255acfa978e0ef449929d146b1d86d26be33a95509fc6737)
(br 186
(pk 8 25 0x15cf3098bdca43e1a2b6311cbaaf2afaf1fbd03dc2dc45e570ca555b278ce391c975cc51d5623f281279c1fb11c32da26f7cfa13e99caadc10547cdc474b267eb1cfbfc8dbca388a3df158bdd08c6092d54c4fe4f2686927f2fa19370cea47bf5c34fe79b95df2955b3d49cf7410bdcff54ca4e4f0a9f315f9d5504262b55bbe77d349e44ebbe6956b057f30cb94fb4f39d49c196d77c6e8a0e0ae8e08e09b4d61ac4fb35a0bbc3aab8c3631fa70f777a907758aefe0dde8e9c6d4862aedd62b0d86ac94a93865cc2f03a4fccff8bdf5671488cf98380f519659d5cef89ab64f394ae8609e880f5e03bcc730dd301552510e3ca078fc6e798d3bc34536947144a75d11ca7dcaa3bdf7325e571593ef7369cd2434621a8e3ccdd34621ad60b)
(pk 8 28 0x14df905480c0ff309a48ba47c87ab7ca259267916fcbec0ff382128d92cb39035d55b61c9e19a9a50986abcbc1b33867d10ece2394e5a645a49343a6d03901abd56fcfcc891f299340eaff991f82a44f1debbf317a3826c748c953272082dac1d435c6ef04fe9507209a101e6b8759207bd580d9d86f4cae6b730d62d3f977d5b45823e9b8691c8b3fcab44a65e19df637f30bd7e570ddf97684d57d726b81c40ece6b509f61a2576be9f7c297c9ef5688d0d313d1d690cee36b59c92fc8ddd0abb8d0b01bcc1192c9c154513da222a4696aff30ec3fc8188ebf2853213e7)))
(br 176
(pk 0 0 0x0)
(br 155
(pk 6 21 0x29e49fd892fddf27d6bb1da208ece679df5084c13f293d48c7dbb07175245d4bc9c9215e88dcf2b3be81dca41efa9193c265f99e3203823b37297eef9fc9ea475e158d)
(br 214
(pk 8 29 0x2088645abb814d67bae8ba34753dd4e3952c381fda41964a29d1c7b6540906cdcef1248aa87cb056761d5b59928dc0805bb93cefb7c03f5c277d74f6b5bdc35ce3ec0b6d5607471cb9c8e92e137dea8a73abf88b37395db69905494ddeceb5c81d771addbf31be4a475f8d6f997e7f2541d1015f6928df2512f7c00c693bf0193e0a84d5b61e0ad768975ee1a3636d34a72acab296da9c0aa18e556aaf681259b80567672bf29244c2b0712a04a3dc977bd1c13d11ba514a97e0a84cbac30dbbe2b218fcfe1193d66fa239b5df4df706c2b95368dc95f10ff8413fa55d981ded1a13c1b25ca0abe72af16bbb)
(br 186
(pk 9 24 0x56238ae4836da4f39cfef1190add71bd72786c237b4867f579a449e72b9100ffb4abc4155c0c73837b74c9e3a9f7eee5f42bb3126991db64f0d59a6827ca03d1492430d40eac1b21c12cc9f15c689f92b3f7cddc96aa228268b6ce54b77bbf2435c9251c53bbedb689449e6f03df70f8feaa562aa99f68f2534eb8e572e7026493c349bdf571488ff7ee577db90c94b3b2390315a2a7357c360921a75b955abe1b73abe4566f39bdcce7df8956b73cebaeb3efaa938a5ceab75cae838fe629ddf15acc8eaf9fc9e5d73873ca135a55f689fcbae7faeb9b88e222395a4a09fc1c76b581528a3ca72197ec3bbc26a61a106fcaa79249db29e89253c3478f7d5e6d1b904adcee60be5323708da22b1bbc93a927dc4f2968a084fe924c51e678cff73df45f504865fa38fea6ba2eb3691c6ee7054d3acd3ac3f928a31450788f5f0706b8c41e82d60b)
(pk 8 27 0x7db01b454f0ed1739449ab48d84e991a10ce499e96faaf37777cf3c40c09fb111c5ea97258dee3b7ead2db2bfbe57c1b339ce5b30a893ce82ba1b9cdf90552a09d73b75b940b6b5231da39411a10d219441b920a80faf47fecddc1bd130e832a495d105cb7c77dcfa8edc649f71dad668c504e82d173abf5c511cb018e4e3648dce70d846fbb74caf4f06d741529c1c69acf665329c9d11c888e2576f94c4c397eda2b39ae49431bc10ebd991b4881bed55f56757a282b5f2a93d256622372ea682748c218321bf314ec71835a726bf29ee6d3147d7ca6efd52ce0b5fb409ff25d71c4ebb454eb48169931aea0aac93ca8e6310c4cef94cc4e088ebf3be13aa09f286abe7f07)))))))
(br 108
(pk 0 0 0x0)
(br 86
(br 206
(br 202
(br 62
(pk 8 26 0x2ac79ccb9a68f6182e56473f78bbcef7f1fc8835c57f473566b381845542e1a3995abe8fb0c8e6be93955254867255cc3cbb149df435dcaaa5a1eef2ebdd88c4f3159ac940eef82291bbd2ad1bf86ae742e7d1a68d4b0c381fb8da2b32b3e413af5878492cdaa460928c0f39e38f50ce56e1116fe22821757b93106d587f48c0e8794b78ab921734e96238694032b47cc76b7d293c5f608f3417a829053e70887cacfe0aa4b94956d559c2a6a9eee5253cc0e657797d92986a08bca6f377c5452093f8fcda22299622ead48d055c92824f87295a2af42d9f2077f292bb1c1b1552301fca1c83c56d17d03b0dce80f4d00f57aa1c0e58dd3cce6191e6562e6b79)
(pk 9 30 0x1bcf77a977543f596316939b7646e9512563c8574cccf620bd7c9c20a7031553cf3ab3fca9c242cae1e2502e34e0679bbdca477b8703725296123c9c29f5583cb31e49f381de9f4f72be938579c0ef79c592ca7ce740f43c32cecfe1fb9956d0f2bd1b7391cca73a6767926b90c8f7d1d961a1e1facb681f8e43c6d159caae541d82b34b3d6f41252a4622ae2c994ad0f2bc547997a563465764e13cea81efc80a0812aec31cacb6965864d4123e31693a91e61380f1ac4cf92bab6bb598888b72fe55316b5232493cda1ae3856ae055233cfdc591d5413cd1f0e8fd6b98af586c7523e50fee554381a956c151ca7b0d1532be91eafc499298cadd0ca0a5808f35d0d958e76b420d8bb86a19e4668f6849356e52cd7cad703c61f286195121513d27a6ef1192827293c23ab359ca1552336c1c07da4e3dca89024b2ad91f91cb8ad711af9cf91fc7f2b2663de98e077a2efa4eab0dabda2e704766656d2752329bcc944a05b4d1fb9ba85a6abc0e6b78b0ce6bd1a548c2e62518d195bcc6d69c2d270d9755e57cee55ae22377bc0f630ae0e3847e16d2703d2cfeab35a0a1622c304ec51f2ac5d7a0a0e06dae147d861c0cad7b0f08e6b41116195b840f179b62a67))
(br 192
(pk 8 26 0x532785c46490542020aabc09f0f2b124ce88e6cc39927f0dab1c9242b1753889359d8450d7a3489b6711d6a72557a215d783f92ca328155b554b72d92488b0cc5ee5d631a4564d5215b955b1a4c5ee13fa0997499ada55325630bab627faad7a96b382a02006137e4332908a8576afe7394da7998acc5672a58270309e7f0159ead8d0b2692ac8878bb44d12ad3089d27e5921cf0acbe05d37190f325549011cf28580c8747c45a27343d8cf24d5208ccde94c93de13559a4ab778ae080d3f0934e072f80bde649972f49c92dac682da1713a43acfc53e2ce2eb2c0673a726d0debdd0b78ab63497ba2c4b971c7d7982a4f86b8a109fe96799fe4bd58d5b29a463ccf71716656171a15f8aacab3f14b69572d0444523f7f52357)
(br 222
(pk 9 30 0xa60bd59a67f4b21ca67ff53cc453c7f526b2ba0c957a9188ae8aedce3fb58695cdb7d315da6ae826152b03ac0724a4261a82471105436dca3ca5860a90c9f114b7f4f6242f56098f359a7f29ed0e53e4b9d5f2a7fabce7bb0aca5ce43d97b9e66da6a09ad48db4d15233e83cd6f24a8fa792b73815e64a91c6bbcfee5265b45cf0ff36b9dbcb2818f3a463c83d7a43838288ace074d3d664381244a6de071bde4515d42e480ea494480f050f1e62e17e6d839c0cba9a208a664f799be13218b839ff69384f92db068d26d799a761a1e39791103d04de3cf79cfef8e59843e882e0eb34f4f9240ae8acc662ed4d06658607be88a1eb38a8f309bdc7f5d5739d056673e89e4dad636c19e759410cc87921a839b6f3358250314d54ae8f7f6186d58520e23ace6b60362487abe505cae07889b5ca7bc904fbcf3a460b)
(br 157
(pk 5 15 0x3459f2c7788ce92493ccaebd04cffdc5def3c948e7136b7b44405ca7f)
(pk 9 28 0x7d0d315ebdca4176b008bd057764e772e500796ac09caaa99d3cb95eec662e74b0fcdb1ccace065d7bb94f25a7ebc4381b12182c4b57d56645653accc53e3cc2479b96acaa2b3965856fe73135caa4e7b350b06435ccffa264615a7b68e75887f7ddb7384826e710184ca54d3d5e4c93cba957668d35cbe236e64329129f4a79a49b5ed5d81dc2c615a6856dd10fc2d1f206e50e07f41d7b9f98ca805927d3cd3eac1aee568c320ac1d4d567f72956ecd1523be4f3a179f257d741fcad66a16f105ed270d196cec544f4540b2a1c0d885a73e4e064a7ff699ec84f68abcb89ff02864dbce2f110e964d21a655de7972e387f2b19e1e49314b3031a4df7b5a2e71329fde49b30fe6324a5ce27f79c0cf169cef951cf016e57d790bf6938f52b4ae3abc4f530493354f1e73cd342b3bca45e006aba66995d03332db08d670553e1793d0419b37b4877394e5d299a6abc334ae46d13cf339a1623aea75864ad0f3f8fef242dc85d1b5682392206a7cb09a354ab8d1af5d84c598a8994ef45766889a79322bf6869c7103b310363f38d1a54e06912fcbda7e62abb59ae8e6ac91295e56f056f30298b944a6b6db9666f65f)))))
(br 222
(br 202
(br 153
(pk 6 20 0x1c65bae77c5caa4cc49e4bae2b77c695e836ce98538e2e5fcebd9c72d5c39d76da4a19242a49e73eb581b2574e54f24bcc926b3cf441aeb9e6ca47)
(pk 9 34 0x7f26ed0a0abc45a2c696075233591c2e7b8d31b94798c34d1b7288d33591cabb675e08b36f45dcc72a61838ebd30ba088b78f365154539a56ba649e0511a675f448761a594d74a63295391a39964807824df4c32faa46439e6525d03a59adfde50f01cdf64bdf119c6b0d26e8335ea9d6472788063586990ebe9ae99641c937a47924f9818998939e643bda6b59d2d5e430dbe89f324927e88d60e6794fb94df43427bcf44a6ed21cd6471724989ae1e175e748c7ffae03a4d524accd65d33d2df49eaabb21d48c0e52fe5e91412b073ee514c90d153c948c47235eeeba54cf2902b7a5996490e398218c977b0df4450487470c0787a69e28d784913bae1d72fbca49314b2957cbe88abdb61b634d391b5925caf3a0793d5467075230c64a2a6799532fa406db5235d81dca4f79b69ee9275d2dca2e82ae15b1bbd0412a66b490a9d7134232f9d7c6e72cd3c194a83967b60d5a49adb39bdcdeb27fe49750540eb2cb76523047ca4f4c93366f7329dadbaf06bcc07495d3ae7683718337ad626944d64f0d6d9e643a7df))
(br 178
(pk 8 30 0xef8f3170ae0881f9d5da1607a2ae51a84ddf09c4fafa3c0f028bbf52deee51742cbac103235ee7e72c905955054833f7f0cfe02e918676084c87eb8339035d97fdf064adee6b21ef433bdf158ef898b9100b1ae63d1b78340b8781b6463df68a3e078755f04a1e02a5754fe57dbd24efc1028899654e5315520f3a3e5579af482ba7f05fdde41720615d94736c9f553cd5e73c1111951c676d)
(pk 9 25 0x14e61f9415579b69e0dd231334c8725a2496894eaf24ae99e961305548ddf117d2b046b359d5f042b10e997a17c704857873be0f369e4876b02649b3381be82a5dab1b505ce2b523493594ecaad660ca9c0ee988e8a1e7b988bbe827a4e106bfbe4f7285cc6fa32337d666eeb489e87688df7f3bf246fb954ef7166734c6f5c194177ca4bf36836988be9e482df151662705c365fb7c265d3cdee72c15712594a12e91c354df4c353bdcf3928fee3424f3af8c7fc1f3dc9eaefaaa827d22396f1038794ef4f32b258a6a775dc81f24debea09e647ab2acf375c4615aac5ce70e27bed9be991d320abc41983e5d39fae17d10de6592497fca108da2594f1a3923677c1f45432879d77ba2aaeda37812206372fb93b019ff24f8957d712ae45dceb8b879d5bbe677e415e50aa79b94a731406194b921aaf1c42e4f8672bb329927be04a9837dfeb9dfb31b7bc93b677c2ef31d7e7495d347ca73914d01355cbee4e7fd8724c468456fad12fc798f914848daaa79a09ccc5b76639199242a738b96678a915989cc529e27d97d3fedb04c5cf315e09569b9fbe11c563f93ee4977c693df4566ba0bbb)))
(pk 9 30 0x12c4c8761f95a2820bbd4122e3952656d95dceab05c4ed106bcc22da0be3bb0462677d74f202e367bb908cb19eec96725d8b9e5be5f85d8d171a48733a6d3cb9ca53c175d219965f12f95de4373b0f06480df7f942ed1b38ba139120da64697b84c332199456e756cba4f59c929a04539f6ec05225671dfbb11779e69a79b30df1b618d2136897efa8aa506c2613d23248bbe28e2ce9f67c91d04ba0e0d6b2f41b05d8a59b412e1249f915f12abc4c6f795a23c6cde672bf9251ceffb904c3b946cdf21da2943ca55e2c71f988ba0ae8932ae101edabd73f780576e700bc928f3d1329765dfa78849b4957ba3a692c06918ba6d1fb84041c415d016b344721be257039e5eea4e53cc3479d5956ba36f79bcbb0701d28c5de1af735b19da042ee394cc34e4ad57df454cff3)))
(br 172
(pk 0 0 0x0)
(br 206
(br 116
(pk 8 26 0x4d0fc05393994eac3a26d52ad91773202ab527394e38d3e652323cd4dce2ff0d65e2789f94c14e58c13a2bd920fe994557f51e0d9bc6e5916a633a5453d5814b8bc5c2362664594eb345356a6293979c8fc68e63209f1baa438145e1dfa03604dc1521ebc3729c131f9be0a80a98dd668d13ff41fd5ab57a7899928f5a42629cbf6caf0d3ecb55dd64913ff36da0a19f343ce57b8e1fa65e7ca39c684d4d742e8fde748c67437d4e497ec75232ef09a2af59cbc974ff22ded19c044f25bc9252fe6bd21d8f9c40dcf663995f70f3ee291aae25447eaa3d48d4cf32ea49346d0b57cfae58c4fde8cef1372bc5c5e522507e60d20bf70df531b688bce5f9abbcc9a27ee725aba5)
(pk 9 32 0x85c90ad35cbbd8652324a91bbd5b09bdf768eb5d6601137e7f437e53be3cf26d8dde9770f02b4d63b977a1ec65e70a4beaf4153de9a1e1b4ab792d7a1a9452e57b8a4bc746f1248f7bca96c704ef099297a9679e5aa1b7bdca2f6d9165d81f689163897407e6822b291fd20a7cfa943b47c0ac34790475542ff711c6447ab454ae7e0959f257491ad317b95237f25a491cbae722de2053c98e6e4ad6534933e4563227c4fa3b9c56adb44474de9399f348c94fa47df2729bf693856c68f8d70f9e20a709794ff878760a4e5e9e4f9e2040aada91aac0ae8b9cba4ad668c323777c120fb4925231353fc95ed17975bb9540b7313e655aee7238bd0587da34b1fb271adeeef015fded37b455f4c8ddc2960d64f1514fc5ce73c7b20dfcc3650846bab451d6b5d6926836b35e34a53fb95ce4384e995584d76599797e5d27b3e45784ee56d93d34ba3497e1363c72b8eaa4692f3))
(pk 8 30 0x49098e60b19e66577a55a227a2c727545496ab729df020ba92782ebbf3c31fb019033286bbd8c123445ce4ceb3b5123a8e7c4e552327b5d4ff36d98bde56f159fc01efa68e1f7a467ccbdc72927d6b9754ff457e840c0a38d1bd77dac52723f5e91d5c3955928aa3ef76343c4c8de4aad2a4972559fb6cf30491623d2a341373df63171cb298c1509fd2fc0d17023be87f2827f4f3158dd65821484c6e6d92ef2fd2a8e3cdde7f2393d05740defb781be75acf73fb94daaf760d725413295ce48e6d159fcd6b5df5cc06fda72c314ff77c4e4fb4643250213411721f9d99567708e4340a65454ae7f952f4763abc48e6b79))))))))))
(br 157
(br 136
(br 113
(pk 6 21 0xdf13c09d2a20ce4b845d7b30db41525745d71760caf8e837cee83e93741a9d6d9cc156fcc2f13b8771975da22b0e89ac8c75d8f255abbe22af)
(br 189
(pk 5 15 0x263b9ed6a95146564f77c0f6d92b94f357d0a61cb)
(br 155
(pk 5 22 0x5dc7029b4274c865d3b3e5ac3206679bbdcf7433ef7d8749250e9e55f)
(pk 9 37 0xb57ce58d2768d4a1344ce8fa5f59ca2db74efb56dce5de91e42ef4bec78292abe2de587252fa11a5f4282e6c27ee478e9f3950f3b65ab39da7ce9d09813dc26f5eb82603e22d44c19e5baeb574ef14a94f4abe566dace0243df43db6ed4066c297d2b788996a4df38d20543ced257cd461f984e6051dc053fdc4b5f0fd36afb3e3a4aa6d1f57c3aeb8eecfc29a2495321d36adb20992fa4e9eb874f9c28ea599512a265943fb832b2a4c27b9dc97da21b45ed29d7512708d5b61c8184e995a9ecf7026eb3e8fa3d0f0ffe9ee9adb26cba0afdc4c9a51a1f2c3a4f37d5f25830b769ed426522b02bb50e29513f7b21fad1dc5bed1669d5a9425a9561812583d07bf133ee83369ee41e2ca14c90d9f3f923a72d2d4b6dcbb2c125ba8c32678fa72dfd3af68330163b4ecf81e5ead3c93e1d75c8e831317a51baee9cf224e722b8f0e96b7f3623de5281db5098ea53ace6fb0eeb97494cf8504c9b3b4fe55e220d74b4f51fa5db89a950a790e9dc1df7f24dce90bac94e4af9a17be026478117e978a550ab3ca3e8fcc20e83af22b3bb450a458770abae7b258ae491f6a2ded52404a159ded0e8ce2ef10ef2a3defc19ef8991))))
(br 161
(br 139
(pk 8 35 0x3da3d68d7bc7b3f33d8611b7e57c19b0d32db59fe63a9f3b572986714b5a02ab9b72bde1d63e1ffd020edf9ace8fad6de1cbd2d1ff3bd3c73c49ca74bebabe6c4b94236fda31ee13dbeb0e0cfbd71cf4ead20e7dcd883971461f7b7bc4572b25b7c4da2c04ed2849e67a5f2bbaeb381cdf170e472cdf5a6e29d2790c236db45e2eb9ec678ca22663ca31b8563be34b33d36087f38f5abaec4b18cc4c9e52d07defa8f8ad14df01b7005695d3c59c0e8343dbf8b265a2a2218fdde3733dbf62f0eba1b85d2a8333de2b7922d5b62e8a9578b3e7daface072ea0ca26f8d4565737fb85a3f1a8289e8330fca4d3da5f4d8ee3567c7e8adfbaf1e6f37c19e3497894443f715a9)
(br 143
(pk 8 32 0x3f0f31e7b590b936a4124d8392a573785f1c174ce18958f51b3e264cd7cba739ec0da052a7edfacb16add3a287d44cf21fb3ee74b575aee1067a2016fdf37aae8c3ef60e098bbce834bbad19f3bc939fafde3c906135a0213acb7e1fab932f6116e826330f732538d2c5acbe61984ea55f347d413c756ce73da65067cc08332762840898f6cfef15c266d9b2c88946cfbe69b56c2ec7951f3995db50b226c37cc1251b3e792eb1e9d4975d07e20272d2a442e595af524d7cde529b2e958b536b0ca33160733ef662ed4a4289fa00bf94d4ccb5a022cb01a93caceeba0ce52c3ce66b57aae7aefce10c9e4127b4a9b488f6268fa6de35ecf94494042343d5dd77cd067970b0d1f6daf4e514dafaf509b7e6f1dc359629173752af12ca59ba5628c9f7)
(br 82
(pk 4 11 0x14ea0d8963b3e50a3c7775d5f79d45)
(br 72
(pk 7 30 0x41cc8f9817d727625ea5d9903c0fb93bea3cff97419fcc9b4e919b5b1c53d2fb1629d1fcc8764ec3343c447b4f29d87a243081e7c05871a4cfda438a1abef9b166794e0e2660c2723fe69774be61c1d8b0cf9411683a744da29774be3dd9c69103f990c7be557f6c59c4ebc0207be68581c450f3cabf24affbf7bae5137c56b525)
(br 97
(pk 5 16 0x4ff8d2c72695d6a1342d4a3ec8d4de92dfb6cdd)
(br 91
(pk 6 19 0x5b1e3f1b82764cf578155f30dee6d93d6e382eef25d5933e3c13d136fae7109e771f96baee55a8de586a44df450b944958c059b)
(pk 9 32 0x210f6d30d961ce57bee6f6db7e92af84d5a9e72898054f72b85d763a6d6b861de285c2789e325ad4dc058f8309a810c2bd3957e9d62486adb6d8759c8181df66fc4ceed175d067adab84fc3d89b9df361f6fd8ccf1fb84dab52221f6a352d21da25ce8326bf2b3b95f31f31d44e63da4cedcba24084ec4caeba7e2d4d4da440248ad03dc2e7689032eb3eb2f5e9c29026d666c72eb3ef2278ccc4dc2d1997cf187ecf04d0dd77bf786d5ab3a0dd703b449dba7206c3635a412177099e8a435ad7d360fcae9edfab6b5637ba5f21846c489ac49ec23455a5875af39dfa28fb3e38a16c3fdec6c35a58909c86adb0e1770b456a67a2d7cf7db4d8dc7b2b76ac4898bb673dfae334b8f22a3d44056f8269436e9d61df98f1edf326b0e0eecf81368cc03069e1d94eaf915d9e27e180e86f72cfa227828168b7e71e279d5d0b0fa1e041322294b57dd3848cf790d5bcfbc30d415ee97fbcc4f3b842eb3b4664ef09c91ceb50692879b88f0999e2d099c5efdeb3827bf04e0ca323fe609a1a6c67e323cdc2ebaeb85a2619b16066a5bf2064d33d87ca197a987c72e9ef2d1f4d80718dc86af85ed4a26f82eb54add)))))))
(br 121
(br 159
(pk 9 25 0xb487e8192add1b8e93b62c12c721b0dbe4a303b4e9dceff7b7e77ebc3f8a63a0c4b4398e976eeb82a77e8bcb7e3cb985c4b2560cf6bd05074ee6e6f98a63946ef3f132e47071f0846e944aa9de1722069501de49d96f863c854efeb96ea31e63e8a4bb9e514729e8f846c3da9282c8f946ccda2e13945303077bc958709baefc9eebc338d5064c8dc8ce4a213095a3cbbc1d3b8858e28e3e40617129b8a3779e74486ef9ef187ee68f638465ab1f19a22e73143abd43dbf2cf2c61af01edd0ffbc124a9dc96091c83d8b1dde403c4ce5a23c9ab16af4ab4e11f2ee8a26b48d2f9abd0e05fa4791e7e41c5f11d79653a0ab164a07b443b3181e4a8fa9de5bf3933c3247b9495be4a36899e090cc561f094e40b1e1933dec37c49dedd7d3e7e2fe1cbd93da2193945c17678fd2c3a5ee1f0496f998cf6e88b1f2d23d29ba0ab0c0ab94758c8b2dfc054cb19eebc3f0756a5f788b1fe210984f3ced0555ff3630e2f7df57)
(br 113
(pk 5 16 0x12bd75e9dca759cb3abf47bd8e09a1826dd04febbe2b78994df25)
(br 123
(pk 8 26 0xf690675c14f657a65f3ef82ab403e55ba0ea58e664d420ebd6a1cc3081af56abd8bc7b533c81b0c14fe6133c42cff33a1aed10751ed133b32fa190150e5123dba0eca80a6a72bd79012b404bb506db0ed8ec4f7c8761c9e67587cf2e63d5e4182883efd9c32fa3ccb0afefa9c877b0253a360127bae6eb0e3fad50b7b005fc716d9ba995af7c7fe52884c02025ca0c0f0140b338054b3361ad454321d0dc7af452053f570145089f4ecb055d72dded2a039ec1527ce559df55e72c48139a544c77cb40b4e018f1f86dbf3b9ce96d11fc9)
(pk 9 25 0x3be8310dcb6a4aaf47c56957880e1326a26c77961f62c697ccc7377393adb4dfa5159c20729cfe6536a0dbfef83b80a0f952a34be672dab75b1651b9c7fe11b8ad68e92fe8038060de2260a92bae0bf7c3609ab92f16349edf368d17945b5edf37131c3277e3c6916dabc4ae47ca8ae36371f8b46ada8ac5f29ec960407fd25e8ce509db25e8a485afa2bb541968da7e1f8eb0c56c3eeb83f4fbd267ec8aa443e710fd5cbd2d32b74118dd43e610ca292b0fa650ca749e49c35fa0e7ed6add19ff4a11c99c3b172577f1e1ba4b1e2b57824a77eb7e0a9dcb5181cca9d51898b41d13b1285baeb3af40f1272196aa336803dcb693209db5695cd151bae09d0d99c791edf1030dd46cccee4784e6f95ca2c5877941dce21c4168ebfa75dfc571cda8d82792495eb333fbe95cbb7))))
(br 116
(br 181
(pk 9 33 0x2599fee05fa86c32f3a0cd7cc0a00af3d2fb36fb258664f597d639bed39f4d4138f92d5c13ef9efbf42c78ae940aa680b6e2f5a209fd29e3c950a6e3a65c51363f130d80be66fb16095b9ea7db53b405bf09fb9bfefa912e3d6eb40996c7f2847a975fddca8547c6e8a57f111ee4f24a5af31364339b57da1edfa3e573cca8256e9b72fdde268bcc0a52093c934ba5b5f09b8f37433206352d2559cdcae0926a595abc4d748d4a52c578c96f68fddf6db1bc42bcb0baafee8503b1856967edb175e7f6373eddf028a527cd680233ebd6ef71fabb6c1b2bc2857732a4bc65b95987c798f798f9fa9035a2ea91bd3a6d8370a79efc4b8f087b61b36df327a64154380fa3ee7bd7c5739d4aaf66647abc09ee57d5e54398f10d2add6873d7852155f578f202af5a5254489718ae5657bcc8537b57f)
(br 191
(pk 8 19 0x1fc7e1fc2a3c2565f22ded739ffbfdb93cba4b713109ed4f61caf8543293ea1ba2a5318aebc7afb9f7a4571b17615df491b95fed050f73daf2bae109bbe93eb5dc57fd51e1903c8f374295cf2e9f10dcf5e92d21c0b625df159ff37703bec0bae0677f1f8afec7babdfca7d5d71fc2a57a68bb6ee53d5f643e977ca74dc431fa582af76d9a3242775ddf72e3fcc8f6d9ef24f779808954927650f0a158e3777c041c5de916f5c5d7b9e7f31febfbf)
(br 196
(pk 9 23 0x39d75ff9db679a4d3a1b0e4fc0be93dc4c8f59c1305abd24159678e33eba52dcec3929fc3240cdded1747e87ac9f35b2beae9cfaf10da54b5864d634c8fe956e27c97ee7b9f95e563fe3244899eef99bbace43a44b182bd34efd89a1a532574aaf56c1561c99132066ee218510e0e25d3bc9dd72591e7d960a93657f728bda53a960713e9594504826a55f3eebce9c63e74e8ac0e57bdded6d9e607278744f3ffb39d3efe850ba8d816b296e70cb1a545673a8aba0761cdd1629d0d89ba77cc95ee399531e494814fe5aaf86f0aafdf92cb73dd3d7542b12adcc8b41c3fe76d8ba955e0288f82fd1752b9cae6fdba73a2b0ff0fb12fe01cfc5d5b2a57a14565d7bbef5c8f1d7389e457d2f70ac965487ab96898af257f11819393f1596af4124a1fd7c2757bcc952dd7565ce8a42a79f34a6dcb26c1485ad12f5cfe6e2e805f75775c237484c565aa47b4f314563fad1fdba52c708d0b75c26e95ee3b5)
(pk 8 22 0xdb072ebae4cab76aafbf9441b4f49066f32680b9442a19e6dc85ef88f1fb9e91ef1e191fd5dcaef825bf493755f52392d3ccdc4aa29faf4a405d71329d738ddd759fc4f73fba479ad3ca15df5efd9df037329e42e1d677d96721416ba53a017f3b5073a4cf0d80fee671ee855c49a1d7d5aee9055673ffd70ce059ff4bef9bed67055d7571d21d7babea7055875b93c9f6d810a70324faeb94405ed2843ae542bbe1f99c4cf986d1d611a5f75d86074d9d2b58b49df91e1a89a14de59eeefad52a2ddfebec7729e69613af))))
(br 106
(br 97
(pk 5 19 0x5bbe9f9b4260a9956475c26fa6f6edf2ded4371d6fca4e9c64a2dcfebe0947bbeaf)
(br 191
(pk 8 22 0x3f8fe6ec6df9d306977618f2c775c77038cb2426dfa54967f6e28cfe07637d4f1e5d2ba90e8ac3a643a818c6ba1329c9ec0665390203c3ba594f49ec5d352670ccafacf9b6be09f7cb78f18c055dd2ee4ed80dd767dbf7f36903268ee3777d754a1dc3f13e53e84ce91d09cae7f2062ec7bcc3bd921df475d09cd5f254d5863f3901507140b374998f1346e965d039e6dc1b8e8cdbf2555c36e65ecba2b76708d32728b2ac39068701fbe02d2a15174f633067d70df1bfc2869c079291f2ebd92693b6baec38290b9f637f1dcb7dfbbe131fde6c7af)
(br 87
(pk 7 22 0x2b8331cc1b4e0b792e2e721fcc85b202a0f950f6fc36c2a7871e90f36a75265ca3ca5022eca8e52c8619b9fbefe13214276e3fbcc734b4d290660676f692190363b0e79ace0c3f66c773cc4c9b1dcda4d61d0f7cc9e995a81ef)
(pk 9 31 0x2debf2ac3b3b4eb852c93d33f5d25142d8e4d3cc4d9694d215b44d38b7166603adcb0e79ca96eccd9f2d095f9918f69351f573c7573b95a21fe389032790cf321d327eb5ef47c3552025b8225c8ccaf3bc81a28664d85ef9f4da3b80ad51f370dd9477c29d09de9e6f355996175fc6e945795e8f81d75f36a5b3e09e7666f034b1e415333afc280f73afa4b6d67cf99d5944d7c9b62edbca96e9e47c79b77d6512cfaccd8da6efe01d6af94a824757fe51e5f4d457a50237cbe9ba351dcdb0a7e5be386e5a117549344cdbf48adbfac8ee52e9016ffbe7987f01cffe2ebc3fd0672316fcd7d9db6538244db48448b4296c396e963f9c46adb29ce4dd1bb870e276844e895e62eb6d179e43b1db6397d1c7f22bd73ded0ff206ed1f573c714b3909ced68b6fae19d9e14af2bd350c19f483341b0fca61d4e9355b27b9c867215066af36a592ee224818fdf6644dbb4d3a54150ff63f7cef83553cb0279f78296e368da69c33b3b1ce55fde8f98e953f25f4b01b4479393abaeb514c52bb7e263e8981afd9547e14dd39c668a25f7815786d7f4a57de67dc732e3))))
(pk 8 24 0x68ad2cf9ca1c0227de0efb59b8f40c19791338ebcb3add1f3c864c2af1df1c124d57c03d21dc6a8f9cad770af4df26b451f2cb221709c3065bdaabe02a3fec6d9659cfb45bf04d4279392cb0af7dc4d8980ba56e8f57fc48f87883579351f2ebed977cf26e8246a565bc522b1bbc0ade00b19455d77dadc5d7343cf274ee50e7bb33168487d87ccf198d51f3752dd2e504abe6fbbefe1ff7c99e688f7af61ef1957c12ba2eb7dd3bf9ea7e2bfbf1c7f035d75eacfb1edeca287fef67829441914eb9d6715fba3e6f9fc78067dc14ce9be67bfb1d1f015de5127b0ec71b72037dfe9d5eb3f5e0a50a29447e8f02016dd0640cdf016e8872c2b77b7c9ba8fef91f8dca1357))))))
(br 102
(br 182
(br 136
(br 121
(pk 7 22 0x3dd32acab7b49279892986fb4c96a65f6eebd5af58b79e87a64a100c956c0e09159cc5090d255bdf92b944c370cb0d1f57a554d7a3a0de09a7494da651e03d2b6ec35ef7c73086e6db47c646accc954e91ca3c61b8afc4599e24cb16923227dda0a17dfc6a75b6e51df67bec24ef959e2fb0ea4a9d6d90e3572dea1e8f9cbed5)
(br 163
(pk 5 20 0x219a758855e7da67db49ce966bdaac978e6e433ee7d1ec37d874a57bbf)
(br 113
(br 135
(pk 8 26 0x164d5bacdb2130f9c03e259732ca8cab3de66c70677c8268718a55993267ec86baf4da369a44f2bf27467b67677d2a0189e27de9ed5f42c429b0d2db2ccf9e26aef9b4bd1f249451c34b334c91ddf3dd78997b5993e624d03bae4a8f90e478f1e26a201b989fdf19f9d9b45ecf8cf8fb9db634dd9d234a640e024a96b30cae8192b74af5be5a3064cf3dba42324ff37739c0ace5d0beec2fcf89e94da47a63d964cf2b23f761d57d1e7db68091f39849dd29947d19f6ce88e215274b7c83c1590eeb30fbe23f879f30d2847c396109fb1c8f9d39f71f678fd99deefc2b1f8db249aebbbe33d76af39a78d227d59a32ed9887999674ca7419cf93dce02bb20615f7cce0fd0e6d7e3c51e13cd4fd86b347d258e32b255a7dcebd5dd5)
(pk 8 33 0x730ad7ebd09d765d67650a99891b10110ccf03ab6b252c736944465bdf18f3a48fc119680a54d90b990c5358b1f945ce938626a4928019452fb9c874f0cf254da67be3a77c4c63bf0676d4ea3e474b1087304c94655a1dd650bed2adf2623f12c1064ac0e1bb5f127fb3b5eb3e53127fb3e1d29191ba211ae39f31472fec2157d0e0e83caff88632f7c851ccaec321d63ca81b8cb7c8267e2b0adcc9775b9cc57b553c733d8332c6a0137239347b9913c74abdf04fae071544d2a0182ab9d40d99b474eccefa652e6c09284867b6dbbe9d69b0e81356ba9f72d0473bb20c7cfb47252f525df0209a9df83243a54df09ab67b2503aef49f3135042676f7d361d8f1df59b12f))
(pk 9 32 0x2ecbf2eabeab3f219584d64bf4cd2694669deedfdbb680e19579358e51832272c17fba90ddbf7b9ed2925c9e0651fd8246ee7c293ddb4e7566b1dbe43dfbe660504b7e42fb39676957d9b04c1e17a6def1e4d8fc12fa4f621ecfda246a24e994b2eba728dbf4790ca55e7d9b3155c126c04fa95dff49d73974a3eb36fc13d9a4f19389832940eaf264bf57a69d3050b3a7ebdcdf8647cbedcecf94d526cb782b4aaca2af1489acc37991883c9e4379d251a805dfb3b0cd5730f75553934a33f14ff4e54ccaac44f3d9cccacc0f7484cd3abc95397da3f7e1594eb3821bb9b3f4c09937669b9345e352955878564f4955f12a8d52412b350f57d2d5ef17dbd2c8ad2c758614c33014d942ab33ca35a42699550af1cdc86cfb0c3bbf3b4ab257a68cd49f73867be1f8aadae904abf2ab3534b03c6747df6af61a3d7a879cca43aef98ad))))
(br 106
(br 119
(br 140
(pk 8 25 0x14c532d1ff4a4da1d455d0aaadc216275d345659eb63f3d7bb0df2fecf6659cce0eb259361e4b4f29a51be5197757246a369cdec72d5bae55dda49ca263c9781af778e2584c6679438d1f5d7e0d743df45ee9ea93292047bb3214262fdbe95ba3ed58098f4c4bd18fc949a6e72935664a7292cca84abf995e5bd5a98dd6739bd94d2c26aa5fa243caaff296ef9d0bd9f92b3ae3fd7640c43c574d650ae63e94c3c08e61fe673a70d734e3f0586efac63f029a7159bda896d21477bb8efee24bf4c24f5b147247e85098f686b35d)
(br 41
(pk 8 25 0x1f4ffec44c442af4f908829b8e39f6a429997d1308d577c4f90127dbe532af2b13e6e36f1e55b71291489a1663bee2a8f05accd1f39564cd953717e57974bf455d09b58fb882241e5bd590cfb0a131ef9de402fd84d49c3f63297422b47e180979257423397e6d63087cfc9a231524d598826a4fbaa1bbd8ac43f1e85a74626e20a1b9ed0f957ec6e914551e63b686eab0b275a9879a24dd1ba0a52223506baadd2efe190f3746a673aea33ec4d87b69a32130c0f3f22ac7618156e56108ac7ec363c7cb)
(br 52
(pk 8 23 0x2a959f640f1dddcd1f4955b5d772949c272e2e6d44a16cff4284480b1d64243f42c8ed1bbbb9ddf02c6e093129ef0ad745d078e6092104c1af4f9fe024768cd125e3d8d7103211d4d1244c76e9482658aa1269dcaeb97e4d1fb4480aca58bb8e07bbf711deda2252e94b6e2eee09518dadc4433dabc8f2c267300bf26a376a92e14371ae3ee5e8e1e1359fe0f797c9ca634f9d1809a24448e68e68ca61e7488aacdd777159b658deb3369cdb603d0321024bc40f718f)
(br 195
(pk 9 31 0x6f1f94fe55481b19b44262d4cdc9e518d51e96ada14a756aee5d63fc81aee6819da114f9f962f9cab37cbf57ed9d22729944f65d555797d986d6f95181f818956f03d8ca408e77668db8aab0c4a04dc4d4e64b6d1574caf7b25b31ba818a5752b0f1dfe51034a260424f7fdec07a68fdf5de342e54292a5f368ff10fd5125fb0e8501f672e9ec5e0e43897d29ec4d0dd0f344fdcb06e0bf47e2bd1894f7ee062d2979c7483ce7a893188948f29f2058fcaf962b1f99756bb8a9de853da3c68dec9b2c793dd9b0c2668eadff01e87d510c77ea2496962a39e3f3fe4f25bd8d5031e4d1bdaa83bd23fc3ef46230f3a5ff2eb9c35c3aaa430225a2a87bc816e96327c835c747e2b7d3ee3c97d27369548f4f9733947e27a06275a1134359607aab463cb4e3d958ffa110ed4484eb387fa14370797e5d73acc1aedf0718c1efb68c1ddc451c547fd448a95974dc40b0f13c4fc0caa051fbbeab368ae5447cb2168f223f3690b950e80f373cea923cadbd323)
(pk 8 22 0x793eee252639589f23a77fd9b8a513e4e94d5f9b8a56a83a63b9c79d22072494e9e5132ab1c138f0ebeeeb0c9cc773a818a17818d777722bb88e78910f758c0c35dec606136f742a4e257bd4c230992e2c07729ed2494dc53445541aea61e559ce8772e183c9bb1d3e50f21c0e5f81d652779e191974daab852b42fb10b079bcc9c35de479eee0f91aa3c81b69152b0e8f7ce379642a5122f3db9d4e9712b6b9e19b449693d88d5d9d0f2170e12fe5758e7dd52988c61d67d1c7812818f6c39f95d5543c35d8d87de48975d7e2bdde5d173df985b3928465fcbb3)))))
(br 123
(br 99
(pk 5 13 0x10b61d0f9350b73050109a657add66d19c530f)
(br 105
(pk 7 15 0x24c550f0273d79d2273a484e9d860b3e8169b6f11264bc85b97be73ba424af39dbdece542c3afaaf3708fca9b13d3442049110bcae7369030eb7835e58a9a31be6df9eb853372447e92148e5d7b7922ae93f)
(pk 9 22 0x27904915e961ca372a961b6ceb9bdb42bf6e40c05b506546d1f86b90e626e578bb2ae64d8e8bf2e89fa6e855f66049e43a445f9cb2f8af9be5f4d75c52f63f1358757cbfd190a5fcd87fce26b9d0e676e5454089ae54c9d3361a8e8dee540ce58a95f0debcdaf674b9548d1d7a1c95479f94e81b390b1fa75b743cb7bbee71f912be42d8948fd74157a1a3859ba0a4788f05d12621d36a680aa46e8d71b51e52021377dd249fe298aaf499618f69b0f1867b534d74885dfb7024dae556cd3b4486b84c87c99ef80a1f647b74f383ab7369b8b3ac82c0426375d174854d2dfa5153ffaa7d274ca94f465d28433813a4d4e97b314296e8574ed188884c4faf67d0ccc6be01056f254db6473749b95f291efeb7131631ee3d7a5973d5121309b3222628fc31b41333a54f612048ce0159cbf61c4224652136f61975335e00ccabd0e6e222c6f2255ecbb374ca0b9cbf0256979491be04051fb00d32fa5f9efa47b5d1350a62823711af2489f2347)))
(br 121
(pk 8 28 0xb757a7cb1946523f0c5eca3058ac134c624ca3d3e47f0a21f10ef91f62b628fccc53b34ca3dba0c50e987f90e02bb18c280a6e2b1f949a4b7e4613e6dcd43c8294caf0ca6852901ef80a7915b1c8fa6022244163b890abf3944226391b153729163cf68e20603df687a991d1ec4ce14794264a1397e35014ca14dd295e8ac09879e658998f61d599d86af204de4954c3ca6470ae777ed222af2057a2cf950b5639ca884563a4c96f868f1f97e96020972cd89e47d31facd28d326f8d473dc50b2163e1d412fc05ce01efd5)
(pk 9 33 0xcedb58e438840a9b2eb9da303d861f84c94a373a98acbbf57a2edce07b46059fd7c3f8f857d39046ea6e761b4643a14a35e9740f2be0b14b35e2fd491557d5db82457d2a6fd2ef8b73f74cb3a5cce9790954281ebd599e4128f9bbcae94b7d372cdb9d22712acd3034f2c2ab6925d4b375f4bc85534d3a50afca9d22caaf5f68a995bc07af51532d7c8a56523a024ca8fb44b7c929427b3757d6e74abc0934a141da67fd6eafa16437d374a382c7618218a07a9d42aedf96f3be852eca8de73531cc1eaf8df6e029563beb0c146726bed882f58e5fa6eddbcfe3c4034126442013d84662efa99344dc308f337a23a51fa782402ba5dc10a29e26100d8e6d6fa0988a1025d69843869b5d9a7a4ca311353d56a70a53049b5155a4058eafa6514bc8275de48ea75368f93d7e215363f1873014cedcd5f0109cd9d765374c804ceb312de9141e2562c3293cd500bf4da970f))))
(br 176
(br 121
(pk 8 24 0x354104c72bfe5243c1d668a2bb4cc9246901bcf62c8709d8756cdf29f2aeed3f323dd7531be5acd16141a2b19ea885f9b1264798acefc47903af24391ed2fcabc8180aec79a66936cdd5515c7c279b883a1e3495f2c87db9f5bd872be2c28346465ba0637a56d8adec3c9a98a9a1409df8ffbc08c2756d5f6e87bc5f67d78a15de00c3adf8e5ece50ff4b713aad8ad257634992796ff5e7a54858adfab66239ef01f4d458fbe15834570f1b23d54aa7e43e1aee858b493db331a83c727eaa2b028d22c7c9904a0fd1e235151f6203cdee85159da3ef25310f899ba7b42a3c0b0f1bcb78aa4e31348abe28ac74da3e47c64a90b0fdf93acf6851a9ba5faec3fdf90d80cb37)
(br 114
(pk 8 21 0x8efada40d32071b936fb0f1f61e8a8fd8f3b34635dd088afdb3a43cfa6ede47cba3f634daa8dcac1ae8fbb8160d267dd2536093466e8ab19083f3680e7b2bf75372aa93234c612457bd4835370d31634975c0e9bef835c1ae5d553ae344fef4286e4207fac6fb1ec694cbbd8cc59ba481c42ff9f609ddc4c4f88439dca94d5e43c659207ef63a148abbcfc921d15add8cffb1299951f61f560877d5f4b87c2d36c62b3ec6bdcc9d1e4571ca5e39f)
(br 141
(pk 7 23 0x450fded9f049e5df0e97ebb09b00cdd87789758e7b57bbe1b77b10fde35462938607f6ede2167df4ad0f30e923f31df8560767d48de3f77dbf67d550f7d0fdee143f9677c0dfaecec36a758d377e3)
(br 99
(pk 6 20 0x1b9b84ddf57ca4126d67db8a16374ade231338d3e81e92c34d98bc7dd1f1fa2b3b0d4a71ba1)
(br 108
(pk 5 13 0x1efd700a559874c4f65d12c2bbe5bf2a4b7e23e3)
(br 101
(pk 7 22 0x11cd41edd8756cba7eeba49f693de21f941287967289ba0669f6268669e26a8a93d1c00cdfcf9746809f28ad246bddd77902b1ba372395246cb1f456e58a91cba0943cf26fa59a4779fcd9ee1a7b9fbd83dfd4df7efccf87fdf1f2dfbe1d)
(br 85
(pk 5 17 0x175ec9adf9fa558696921d3dd338dca632b04a1eef9e4b737)
(pk 9 29 0xd0fd8661cca155f312063469476e2056d0a3dec333ae423e3dfa1e0581e3bcfc67986606c6340a8e4ebdf8a24af702a6a1e0d2b08e3794476385cf856d44848d138dca05793dd0f0e98e764c95f8dec6e8ddef28816093cbc50f03d9d9eedc8786ae98dee798f994991f8ce5d1c8ba340b206a7fa161ae7786933be576850db94ba67a6878a3cec1207856f27b478151f310eb7bbe1466e15fb8c586a518acdc05690db9698132a1ae8a986eba3d763768959ad2ad86cf607af8ebd7ebcdd2646ec5576ebbbe513d81fee34f7ced1f069eef6a6ef8dd745d1d3ae79069b81c37cecf68798bbfde2eabe3f42cc4cf5357993fc26c31a43a8f8379a84c0a4f33d5e7942cc43aefdbb336d850f18af49d0f3cbed0b06a34ac1ae6e1d6890ac4d1fcf9f610e89dffd079b4a170df4c40b3e9fb3b01f8c0d1ab1a39be928ae7ddf15884de37967bbebc586953cbf287825caef8dc2b497cc67057158f77cf62694efd8511f18f6ba34fac67289ba24f64f428374ce8efad123756d8cf71e09ae8d77c11e265d1a8efa92cfcf8457e8d1b8d58cbb66144bad123474c6428acbf09bbe3588dae55b9cbf90ebdc691bb1bbe1b59cb0bbf594c7bfc7))))))))
(br 186
(br 141
(pk 8 26 0x194113688cfdeca3b737c378530eaca43f472e86ebf0e84c190e846078ce053fe8a94b0fa41890d69428cbde367ce942cb19423df86f0f06f475a2b6e45a1ec3bae96f61d3163b21bfae65ef9df14dbdefbc378cb66dd0f18afd3ac26cfb7ec32ddbf223770e5309adcc39b936bf7387ee447bc53d21ba386e0a5bcb22f7e482b1cb79f8ddf4450a96c6e99907ede510994629ca2134bfa3dabd88751437eba3c31dff4b0cb3de4c9108b7fdfe5)
(br 121
(pk 8 22 0x4c8a1aa287be8fa3ad6737b9c13eb8df861da2759d1f5a5b6ab73afc1306a7946dfa5874a2995ba6cac31a661d475956bf2651f18e71a55a9899cea755325090356c36231ed56e75bbbeb390e27bbfca6ff99cb8754afc53aceb84ca28659cd41b8c36851703ad88c47cef690e9b09ca2ad86d0a0f9426db7a1e5584d3dde40df34ccbe3fe438110e0d286abaea6c30a121f7f1954466397cde9a06f8834fca233af473a1227f7c55a8f285fa79a94c9186c678af0e559b19d08ddf72a3e97edce7ef3dc9)
(br 125
(pk 5 16 0x10f67c32bdab4ca67e97f4e68aad94269d248763)
(br 161
(pk 7 21 0xf9945d72847ce48cd7a6f9de9aad9ec0f1ed369e850cfec6775c6af14798bdd5b6fd7a6f9447fd2992b67cfae4f4d971788f6ad9dab4a5f2e89b4cdfaeb27ed0a1a3b71cebafdcf8c43d6f249364a55b428373e7b3afcec32eb2c19bb4f9a6ed250a6515bc74c95ba29e74a4694c1e4956db6b39ecd51eaf4caaf94e9fa4913)
(br 135
(pk 8 25 0xa78d6e4d3dfd84d320d1495ba50b1269b9a3e633f67965898f3b3ae0a9649728adf98c733542ca1ef31bbcf6ccca342c3e4e740b748fd14e5f7367ccebbda1c2499cdaef98b3b59fb26ba4ed02a5a2b78134ffa0aedd8c0a25ffb206378108d3c6709a676c7319d16a99dbeb7139098cf33815df04f1c694c98d8849bafdfcc929ac3951dae76d8d5147e05bd2497b8d1eef98a2b7e0f)
(pk 9 32 0x92de42c5130352e731dcef72493b67ce5fa655b7497db5d2714e18a3ad90cd12496321d8eab57abea43ac3b6c2b734af5d32343ffa0d43e580c0fc4f6c3ab6b3865d71affa5f47d9da919c7f557a8adf8a45236c5f94a7e7d1f0d9f9cccfc3c52f643fbe36dec92afdef02b7b7fd9f6fd2f92ff7a2a5b0df48fb3f0f37a841a8bb246bbd89f614fa55a4a92b7de10f1b550a6f5eb6dec3f628f87b1b2cab6e1271d874c8d6d1cf7f947b08d87029babd43d32f9875558cc5df04bea2b7e0f0e6b772b0e97e49df4f08d866f43d8e8aab67c56f19b2dc75fbf54c74c7b6277e5a14c7deadb9402f7a64f68557875bf21cc52d8e1ae56d397ea6db69a0c8a525bac31193d9de52ffa7955be71cb3f5c4f40347f19c942879bceb8d12534ca605f93db0e67934bb24119371804f732343752f8d43ccf21db6995e81e6f053be6c1bf487cb31a1eeb9de9296ef8143a2b61baea40f04d9efbbf45e9))))))
(br 86
(br 216
(pk 9 28 0x1ee4f15825ca4a09ab64f1ab721f65d23cef79890e87af40f1a8245601c757e4aac779878cb2c4d3c909868df93fbcfd6709e87c9ceccee64937a0798e3c1f898db65289459c79f2c39958f891ff29090357e078ad324aefa3c351d02a1e62dfd987e1bcb4ddef731a0343d6672a756773af4b2dee90d24bb69a648e078244f8f3a6ac877b3bcc5a684d9f478e06dfb0ead81c956e6f856c5ca778f6c38c9f81ec743c72937448d21def54e723874bf098f76e633631ba435567b21f64e90d77f38245677dea3cb2995fde1aa984eefba44d56028afd12ef50b24b102794b3fd24db9cb563147915fa924d1a318d7b23dde1ac343ea86e8d47cacc693bf2a91f56c67e2aedc35ef1f8758e6c88efefc1359a49ecfc3f4a1fd90dbdf6e2cdef9b0ce0ef7a6dd3ca03fd1e556092843a0f33f863a4fcac22a7eceedc3f7b03ddf049e59f2fc3a057486bb79d2cfc3ce996129fabc0e97c3a5f84ce57955b1824c7df2ad4cdd6369c00c07ef2cfbf47c8c1)
(br 206
(br 141
(pk 7 17 0x1de1fc9096a97f8c4ac72ac73a41c992669b7856444a7edfd31a4ff9958ead84ec7f34b3a5e4b35e7484796ac03956233f0fd8194da74d92b7e1aecfba4a78caf53ef4b7b144446d6f596fc12cfaad0f85)
(pk 9 30 0xc4566ea14baef29a14c5340e4381a5ebc97b0a7bc6623c82c1a564443c6d58ab23ca63135cac31b9f298ad57bf00489281dce260889db8c33143d8e052972adcde2b318d2e9a25a70683c12dfd321c7b2324248d1a856bd13de3a304ace1a5dc609b7d30ff21fa48f1598b0d0b26ba5658e58bd3c9498b89d0d72891ebf269ed6e0509f8ecd3550d5bc7bdf81c874bf73bf1b9433d947a156737703cc7548574a539e7586cde778d187dee4ba05a655914b14cbf479743fd6797c22940f55ba532ad942074b136fc57fa5ca4aadb9c0e9274e2c3819595764a78e5d4b1b61789d16e22ef72d3689047d215a1f1bf3e079ece97cc5635bf03acd2f6c7b43994fc534a025d37d5b597481c56521ec6b0d663f5ea55d2f703ea80f2dbffa591fb94daab0e9bf091ee14f2cf988a3c6e99b0352b950a286641207578b9ef24d39ec807e6ab3da6cbd069ee4fb887e96fc6f9bf97c3337e95e274b14784cbd269444bd2927b4dbc7dcab850bfef74bb4cf83c4f713ae73cbe544ba3718efdfacab64f63abe055bbe8acdee5319e256ab748d293da1e7cc26a72536d38122b7781d5e9b42935ca7b29d59147))
(pk 9 30 0x922dfbc26df99e995e867be6e61b8e990e0747d362b49f991633ece3f4c8568703ced1a932bf099ef36072494468cf49676350986a6ecd1a40a8e3be9a64340eb3db156f60da63542a64962669e1e630392a6c2b5f87f240a87c11dea6ab5984c064b2966fc9f920bf24d28c359fa6f74926409f82635dbc6198ef59f1f8ac36981c8747cebb181e2b8287bdea86f820767c0aaae97ba5af50f1ec6fd0f2c3c6f032a82c04a6aa5f9580f7a630780f960381f041af3628f7e1586c3ce51ecaeacab01419247b795685619f912081ca4936e471da9f3ce91e1e257127fdf936b79d3cbf64c590ee710a34c4560d4ae56e2efbbdbf1e4efefa3cdd39c246a4cd592e33bd560b4b0ce8528b3b77a5b9222035d39c3fc4c2237c4e498e3e14c955251a97e8509db83f92e5025b9deaf39c68bf31f739dba779121424f72b01d75562ef4e30112a5f2fd56022606a1f94c38e5f9a79166f9464a383fcfc98e1465d74943d3accab76fc0a47e596e7e1ffd08f29323f720d71b691caaaf3cb18ffbc5de908b7c13421b)))
(br 206
(br 46
(pk 9 26 0x3478c147a392e91a01f1cc8c0decc612a5b6850a3924553cdfde5bfd099f7c6b703a5f31f7a2b12bd379de26c742b6e668ba4743835f5d20f3184deeef6213fe9b8efa68f9cdd23761af4873c71d501e63477790e95df8ef53362507fc57cdf921cddaa457b85310d90301129e4c4274c3388cc621eaa151578945668d29868e86ade1bdb83f9bef22e184b540fce7894c95ed7a9b2fcac1363ab16605a63df7b95561b24896e159f9148a14119bc7e19b0f94ba3e88b3fc4b93981a655525ec62e533895cb661590b141c657fc0a22915f8bf0ca6495157cdf586e840a7ffa45faa814dac3cf925490e12b0cdd55a66a84e43abcba470cca2ad84cbf0e900d0a2e83e316691d5f3fe5fb1b14294823222b45440d323f292e86edc3a133633690cdf0da6d3251290eaac7fd243efc6f1edbf61caabc3f227325fc6793e6330e98f7c1)
(br 36
(pk 7 23 0xc64c8d2f61306c2d0f7d4b5243b6c0f0751a267944c4da7e32dd67e8bf8a63df8c5d26e7d2fc6fde8e269d2a536c315a2b18dc87d9aa312fecdd6dcba7dc72deb603ecc8bd24742ce99b01dec07ef11e482369cdca437963128c36b35670a42e321542374a7c33e989ed152de594958f2726e946c30d94a2a9577b7c1)
(pk 9 26 0x3b19b4f6e94b16e0ec4a3a54c6c4c107e6e79630dd1f22f207638830b8c79024d621fcc9279c85ab17e4f55e91e472465885a602963a19c7e92e955038458db87ff41ef7004ffbc22a4630f013f47e5395317def72558874032ca5e2de0e9bda89cf83777795532943ce64d634955d90798572add252d365bf39257e63ef2272a93684524a4d3a6cfc136363b9c92a536db36d8e07dba388feeab14f1f481142d32fc0e6e6d739e56ef774bbd250f08a9aa0293c52bf550ea5928dd0fcf86aa677e32562556c8bf3e6450737a5a50c5b4fc5ff4844b4b19b86ddeab67d36f11fd9c57b78fd5764fa07116399088fd556662e95797e74e37cc4677964661f065f1884718f3546325568a9b59f08b18e9f58fa4248287488cf6ef708addeea408c0bd28aa1411e256ee54b4da2bec111d046e22de0fd248acd0275bc3f1772926ba59f7bb92dcc61e08c927949e5d2727da3624977a850262a4dc3cdefbde3bbc1066492f89aac07d508f81bddd253cf94d249b1323b3e82ef3708bc8f70f0584a137274b314bf044f11904ce72a93c6a9553455cbe08f1725153c61e177b2ed)))
(br 56
(pk 8 31 0xe914e4a7f79ecc40e9524a0a3c05560709d511e3e7e793a71c0a77d9250bfc7df0e8ef21f19454a30e9e5e0673b70f67fee1fcb08e34e32560cd88e9a02aa9cd661d6d9887f056e97ca4dacd07e80cd5820f31de86d82c7115b702bdcbf3d9f86a3abd1b5ca6c7b079065ba5bca67b02a4a6c19aa7d4704b957b14830f00aaab743dde07534b7497e7d6f824706cf6fca6c6acf961cde92021323a5a1e4f77b15e96e7e6e4b310d8097e5bc7c2462653992cdcca4e53be9ebd3981d1f22b143ea8ef8271ec7189e4aa6b7921baf958f5442c687d5924269b0da9aaaf474b3026ed47be84a3e058fc35c96de87a5fef14dcc9e1302a65de9b10a1e6e98d4863163e4b1d25fd3beabc91)
(pk 8 25 0x1223f7b7e295557c690e29f7c901f1c8063ed31f81e3555bbb90ef69b09a934ddf56c0e4a15bd81e9b31c622bbd4c7c3f637d3186bbe99ecef6f1bd8e294f7e598ed00692951cea5372ff7708f8c0f0d1b9ecdedd3bc271fdf22506d363abc0ee34d6d89e00c8e63ef001bda3eab5bb94fa4cf2898c64835be554873f3be927b9b2229efcac367fd4d56134c817a58e33e3235029cb7f54999b2923ff43a37ea6232201c8db96edfcbe5b8971ba55fc337ee9ad847371fc92487f9f0641c92f6fbde24c51ff296e31cacf67e1d74b3e056f8231d1d247e399158d36b715aa87465f4361f263c540a0c9f91bd))))))))
(br 167
(br 186
(br 238
(pk 9 25 0x13d6507e9c9bc364f8bcefaf0dca4de83d701dac72072957f29f46e6b379c8bc9f9f4910f0cefd34b3969c8ad9f496393e6f29e91edd734e6f038e53cb885f5e924faa9137f8604401f5ca1038de4f91a97e34b0d32860501f676765d5ea49e65790d884569d752e98a1cd4fb807431cd33054ca5b89ff1b93f185a5ee5309493e07bd6e0768933d56c775d04e49a853944cf7812fd8e8557bae34f04ebd593324889f3ef1a6c32cfbf252eb86d6e726f7d33fa42f495b9358efb08c157bae1b36d0dd2c7bf31baf65ef2c9639ab2ac8901bdc7cd490c73c5ab6e515d559c37486b4a7f19740e1ff72f64cd3267e8e7d4878440f3293b67984f03fd392f0e60e924f14e735092e2a0ab94f685742e46b49296051c917ab79f359ce52f24cb2652c35d5685b9568d085e0e3da2d4c15d9fae5599f8e6e34961a371ab1c9aad856a45228fd0d90cf679a7b0c82de0d50af4cff3fe33add057a1aeb4f9c565)
(br 222
(pk 8 26 0xe575c05a690194459ea9740ef6a24f739ff63b713b40fc634c72d36df8e2b71554ba40f7294e515e8371a1663de8a456f04cdc96fb0e815bf16735552cf69fa75c6913a55a9cbf06e33cebfe1c41e0d7992898d340d4f09bb4768f627ca4415e3af15437a6f6554d27dd27d0731dcb2d5fb626434ed3035ea449b57540c330cb44974969a14b9c6d54a8227fc6b324cae2bd0db3eb2eb8ddbf36b1eacf68af79262c13720595e3276a1ef767cf7b207496b10df68aaf2cc6acbcc24a7c6aa4ebdb8e2bd1bb6d14a2ca4b266bcdf964aece7d838453e01cf6450ceb9f41c22de7994c501c1559b16f14567ca5864f90cc6ea4b9277927aeca77916cfd274b68561129c1f1c1)
(br 230
(pk 8 27 0x55bde484d96f68a77b28cb5b10d5b2220643e52161bf292535d20eb7a9800c332890deca443e71a1d45ec32693f671f65aff967e716ff35d206adad2c327c1517d798c731bd7acee72d533496b17a879bc2fd0322ab7bcb10f22b38dc36955e8177e8a733284cad373281e489e71a6b5080f39b2ad738d45ffab949a0dfa38addd29b16f7abc4d888299480d86b72f3d4cbbf10e99ad21182f71cccfc617e35bc4d9220fd96bd456cedbf5bbbc6e6f96016bcb39b97ee97bb1c5eb8458e1bb9c5e34527fab39ad7a0784de39cd0367fad1646435879ac5e9959c0f05b46593ae365473a9f71aca5d717b46f730a5e306453bdcd6ebdbb4673631ba577e0cc507)
(pk 8 34 0x24a58890f3c4db748acda4070f21e6e0996bc45235dcdce347fcc75b8dcff8ad872c529a67bc4abfa7699d8a8f3b0f951daef3fe9b62598a50b1b8cc777b1934e6b7078122dc6f126b0c5695556399e3733840e5de8b52a0276a6ce5bc33836cfdcb4a72e2432782a4fb9c0e513d9b8812ac2d0a4d1a0d5f9ca9b31055ebbc489e5010637a9f9277cd8cf69cbf091d9ce50736e162d4d96375cf8c0d5589aafd220bd9b4329c8b1efd9f05bb791618ac3a79a4a55d2f77205676c7143feb46eef651c96922968ac322b7bc0ca59d92fa5de7d4f8a7922d653bdb58c0f054237eb381ed190de261676f5509da17c93ef72d636b197ae11190debcebd9))))
(br 178
(pk 8 24 0x17e6282ba9bd65d26f974f6b709dee287bcf7852914226284df4f8aabf5bba413ef42bdcf7520f9de8b00a15ee52192fc14ef1ef1becfbc4ba50f05566e526840c8fd04fdc7307c6426458e27974b3eb7285ce05815bf116b0a72ea49bc0b041e634a04c453e6b6f904ba1309dd205779ed6a1894819ac042242709816ef2cfbf1329489ecb397a148b3709a370f6287da040b03fde68e156e5fad3a71645b4499e04f246f93cf626db3ec297e4413847ef1c206f2e574c1129d77959d9f6d979a34550f6f3ed8fbf00d91cea7de58aa7b44c8945c9c1feba2d6f8819788bfa3ae269f2d222b394400c1285b1d1efa1967db6137d810bf23ce3984d48d)
(br 194
(br 136
(pk 7 23 0x1093c43c21fa22e4dc56b3bf7d8d4078ea49bf4a432936bdcc313ebf1d3555780b949e923e7b694a4352ea3cdc43256784cc7362ed774282a38addf4e56632635a09a990cb58e52f7e9)
(pk 9 29 0xe279a2d756243328479acc4c1a2189cc93499b38260f822a11b1ed3cb35f98c44081150b7ef3c56c382947ba675c6936984ec34db95d207c22c6f3a48d4de537238addde63df837e94ec8fadb0472a12520b6e583409c74ca6ddefa099a731d302c5aa9298f04839998a487b40d3c88f609916ffd834445d530df27203631c514968bbf31227fe6bc015399c3de25d79b06a91037ccd422afb707d119b8ce3883e13181b13e780fefd86e5b38b3f9624bf4a2572806486d0ab3abe6439e6742356c53a693d32e53781f5ba498cd5ff1c9fe67fd15bf0a86e93665e1ec539c65b6cddce6e70992d5b27914bf121ec0aafe66333892ba13013d8ba80dce3403f36860989c9b4c975152b04992ebae949501457385566009673773b6d750cd576601990ff2fc539030989c53a5073b373a066fa54f65d0287fbebbe0a14210137f1c4b224a256f9ef1611630137a0cd88294df8a5b855420ddcc4cd83ef61393c7b4a728986e7fcf32065e3dbaedf1ff0a9f302dbaf1ee9ad))
(pk 9 25 0xc63be0b180f8d2f636139bb8e4f89db3ed4c1520f5c0fb7c57fdd6d249af3275eac7b4f25ae9f76656dc9c9e992e84ebac8259911cf1ba532534d08f29bc9e3d8e24d329be4340c32d99beddc41b37995fb6111bfaf56208dc906aea2cab12e09b59f7baea19975bf5b8454fd84e4aa10d09031cb1813c9456330340c50b7722bbf2ebd812bc9e5d39adcbac1503eada08b3c1b33aedf15bb3c28044e27d35a59dd2929b3db75b16139de59e984e5d492792246849623492796bdfda2904f35e9bc9f1b26ba84342042b73bce1265f272eacd14ca8207c9ead9d759c6cb3e37b84f97d117bb1c5abbc9c36b3993b0ca5f634b3a61746b958e3dc559d5b59a4bae75e09bf65720d624df6db3edfbee64a336aea6279b1893f272d7d7b8666307c6962d2978e45639916194b1ba4023261a500c3c03eee729a79f54225cf968e7c687d96b))))
(br 177
(br 206
(br 105
(pk 8 37 0x9e26a1634956e1beafef015880b858f23a51a3d3643fe89f8c568f8248782bed6729d1d651159716357c275ea3e9b7d026251a3cbfe904d3df4b9dea43e091a8ac1528c6e858c5ba371c0d7b4927b1cc9a24439a97807a1634fcc557a0dd1b1cc4079ba3ede0cd692e24f3293b5d8872f1301c6e31d694d59da3e94c8bc576e17e34de62bd27934a35bbe8669427bd9bb64027df7b164d7d098c3d28f9fad37e1ac63f678b462af0cc95ee14749beb5f6ba93d99b7eb2858ddf56e85ab1f5672f01f1fb98cf22163fe907578b44a7ec5a7989130fe6c4a73ca45a7933d9f1b8ad1e4af774826858d6fcc4ed9ef363a53f1bd80e5fadc994f25513f2f72f47127a59f1598c1e6134e3f2d7d2557a156e7d879485efaccc9e0928ec8569a796b)
(br 183
(pk 7 23 0x3bdded7fdecb8a1e8a97ca2b39de2adec68664ed14b8a499568f63281d4e2419b3250c465f5de25726555a4848ddf6f053cbf43cb5bf1a5e7ab692e73da3cb8a156e4a59cdc437bf49c9e5ac32c12563779421af7278d87b8ffb3b8759289450d8e7a5f2e2c49783413a789f0af73dd4673a18f77662fbd322f47)
(br 209
(pk 8 23 0x2c85633de68a959f3df186f3635c92cba7ec79b91d3f71c25f76f0f7ee5e3cc6163046b7db1cf6fa835e2d17851f4bdd8ebb17a0e31d2bd480edb1bf045e52f747165e64aab67c4b8e14ca1b848d3304b48e8598ba6dc23a79dab3f536679cdeef6038e88eb3d362c3272df8f74f79e5e798e6084f9b5221767513a6cc823f6518aceaf790749f9f1461d4da09e5d25a85c963ef)
(pk 9 35 0x7d8f62c4acf37e3cf1be8a38ac7621fbeb78d662f7e2ff73a5058cc695ee6a23c28fa6e6b4d20a9d9318e8f36518acba51f6dbec8e34f06dc27a6dec0e925a1d1cf492b1f0de473cc6af6936447013711d9e23fb9e58fbc0dd6adc5edfb9d328523f7a3e6b2cfb92a296e12cf8a3058eab3dcac638c2f1d56ebc18c924f73c5f94694b4e3896bc4d259ae5bd591d69d08fd245e123c76646473136ef77b128f312adfa4d498788e4a74810d0c942b1679acd420dc0988acb4a1c87ce6db6362d2eeaf255e6cfa15ee19070876fa5f4cb9d66c49ce94cfdf48e0701f1649bb18bef7b31ebde279a159f0fcf2721d67cbdee9e3d8d8d31239b3039ce97cbf4711d3c596b417d77a9d79f634c606cac6a0a9087fd6b4d37e1a29a7245353af5f5b6853cd891b91c7e82ca346a7a3c275bbcf73a64df42bbd7a515959c8629a977fab1210d4bd81d5e53c60eed8320f3136fe83cc979e4d7782bcc3f63296b167db4d9e61fe1b21c87d27d37451bcb2c63883a39647bc67db71fc152714d32f6c5acc3a5c4562dcddac37e920f7b18b3bd8add2a687be6994be5fa38f32651d3cc6798d1f4e5ad3483247ce4b2ee28b))))
(br 186
(br 222
(pk 8 27 0x124f99daf6866ba9c56e62358759d5e4306817dc93b74d0a63534716f247ce494ec58d34d2d56435797e474f04337a9599952a07311a278afddde267bbbd8e6c2b49090e426b7fbe93190dd2d62bdad3692ef5b9b86789accef9b3594e377493cca4d53fa630384c6a8f2e2e91f80e865087515de650d4979862f6130dcdfd2076d20e3cd4ebcefb7054371fd9871921bb2c1)
(br 230
(pk 8 22 0xe4faf1d56ea6ab4be3b40e03efcd20dd5e77a79a7ae1fb59674d0693cdec7ec704aad4d0c278ccb3d3559e7d2749375eb7530897238a1ae6c799a45fee1bba46977bdf187bb21a7bcf3650d39d364be0e3706b3c6701d1cff9d765133bc34b8addcf243ccdc65ef28a15ee77f48267b7b9e657b299e343d959d75b4c530d5ae93ccbf4f0955a6e5e631bb59f5de6501e35d21126b7b9f343df68f97a681d1aef93b881ad38d75e472bc1c6bf731e4819ad4d1eeac4d2f0d8b5ee2dfa4d52146347e075a41233b3b26b7ebd7bbbdd237ebcb)
(pk 9 28 0x49169671dbd2050ab73cc032c538cd6a334157d33c2259f2d22635bf4a9c9d3054222a52346eebd5a2964358fdc5e4b3a5c93d0ab77b90ca565ac37a60b38897b175be67561cf9813a65f50967eba38567323acd0e90ca5de23c3f7588e34a58c96e3dc3d94ad8566f5e10e82fa0e5a4d29cd635d9c15329c9bc3fdf927a48dffcd651524e7ae632e07ed170350965da3d8b819b90eb2c6af0cbfe6fc8a6f6e29d92fcc4f9a39de7ec3a2aea0aaad0a3dfb9e629fa4768a2df671ed0cfad629c60bd3ebc6fcddee7d7fd158c32509ac1cd21a1f3029e850b9eb5ec76d7934e407db5580fee6b01c9fd70c86cf7522db713cbc76add566b7bc996596355ab6372d01dad046b79bbc6bcf8f3450dd3d4d0af73bf6c878d6319df692dadec798745bde856fce434cebdc372f25b5a69f3359da725bfda2b3ef72d30648c68ef6934f65fb0e23ad4511e6cf301e099e0a9ad57d3b8f27)))
(br 178
(pk 8 22 0x63471f8749a238d7798f9db6926fa6b9e663823cc471a1d7782ab3790684935fa4c7f5062b1d655e855b835d5fde45138b49289991a42ba435de1a654268e0ff169e9016f6f69e407c7f84e55bb8cd271ff2c7963a1c23ca81d37418a4ccbb9ec5cf0d2386f2fd7f2707fbdaf984e825099c7b251ed5cf439bedb09d2408df5b90d0a4395fc9c2ab35a632977efc7b4b578141afbb9c053c9bfaada49680b3ccdb1363832cf4a989f80b47048fbee9449023df7f6725e90dd343174e3598231cb219be37d884d0f27815f5873cd420986ec7dfdb96f0a796b)
(br 202
(pk 9 23 0xa627f792baeb33de48eba3f48ddd25bcaf77bccef4d24db8b3ef0eba49450efc2bc687c111d8e583fe928b03de26f317b74acdf535cf35329ed8d1e4ef1e7da83d723d79dee9e72e06c759ce73ae4a3777bd19baf1d73cb3879efdc6541f16e698a19e98996eeeb9e4ca8707b057bd8cb719d29b8d6cc6ef3f3da7bb20f8ed4f6060ef0541573d1473c673fe4f43c1f5d6021c3adec9e1b5e8a25e91ec2477d7cb24d59f99536e9839ec4bd86f4caee9e07938253484addd0fed12cd73938d4b20a858b09c8eb3cbe6761a8a4ed5dd0f297793c06cd68de09fe8b20f5c9a9636010a702654a8371df6f722c1dc4f701f376d9a47b1befca62d7bb38373e21c9d8093435bb96e1a5af7249bcb3bdeeb4b16539444f07ddcf1a50aa6f3d75276b39bb887db61d1c4ccb01f8c1526ab6653feef7959979d23de37babcc7bf43d5b7d3a5e6634f3ae8662c5b8dd7598e7a515f4d326e946ad929695e9e27fdb2793a4e4c55e0ade7bf7b90d34c6a42f6328d36625b2c1bbce1459dbb76b)
(pk 9 27 0xca493fdc9a279e6356d8d37fd253138c60835c9ee1bf52c79ef1f673c6fbbc8536852095e247e3df483e03eff8944c4a25b4a58662e0605424ca29280a88f61a12624275679e3fe3abd96f05de878d0bc80f83497e6712020ad30fc63dc529947b1a4377aad0a13056b603f7514de4872769e03e1703fca6cca39e4ec8745342025cf5392033d18ff4be635cf4a90e8277cda3e8a779f84cd8cd20af5c3da5f3fe50aea1990d25d707c9aec0c1521c694b1eff203ce3d87103661711feb3acc870cd14cae75375d2f89d687e39eaf21ec40a8f284730cb931cb1ec324a57d5d90dd5ef7fa7486e8f79a4bdc869a63520dde70a4da08e7b9c566f9e9219694db9e5ac7b9e52c6a2a0b1b6cdedf8254dde215ec7277b79a4bae0d49a69601f05194751515633916cb6fcd632bca79b8d6633580fa683fe5f276725d6198d29e3b64b7e6ee1b04cc8c483e26b32f)))))
(br 172
(br 230
(br 186
(br 105
(pk 6 16 0xd181e9b417ad583377bd88fca2d6d2af3b08efcabc67d2f5b7dcfa19aaca4266b41e93d434b5bc1a5637)
(br 119
(pk 8 27 0x35c8f22c71f4166178ba55f0a9490f87556adeac6afba56e4f87547314790efb749ccff07be6f12ad6b99d0a54244fbc4732d957b874ac0d721fb761c1355490a258b7bb0f5623f492a9f67674e32915f231bccf6d01e03e5f3f2de5a5cf0df3839d581eceba413438ac1aecec0b159ce54956064ab91adf0318fa47e05a145615d329b1099b68453233ed1cfcc7abefa06626b423e3af043c756e73d8fd0a43b16f75793ca302dd26d57d9e2fd183533cf035b2a6d0e9ccdc632ff467691f9d824da6746e2daaf14a87e263d7ede2aaced49ed2f65)
(pk 8 32 0x546f2911457b3d82ab5864363aacd611949a700b0a44a22faf2fd874900a7baf17a79c8dbe2dc998dc11a78987b85639aca41342b1c15fae755e76054ac221b84cfe98150b4dddedc6bd25866fe507eeffa7d55916782b29d5ff7dc7315aac7ef709a4addebbf1673fe919d8c370debdf973b1cc6f9d330ed2df86e5e17fd0955ada236e31d31b8fcac29b7ab2df94a70421e3e92dc230cdd243c91f76e6fc8823c6efa661476e526d72ba5bf379f32f1ba0c508846ac56df8dd8dcb360adbe5f814f638b0e3a9da357d17a6dce8a6ff747248dccf68c232963abd4c1239e378aac3ed2a2f639fdbbda621d04abd4dbc955357b75bbb816bd2b3bf7ef565)))
(br 178
(pk 7 20 0x3becec39a36f91cf62baf25125f92a7eb423fdbdd5718b4afc6d635aab3a4dc54903ad9e15de6ea3d877293c56f6ab67fdf32f39c9e3fdd212356c2faf3fe4f9bea6626256bd2f8bc263715ba5ce5f8d)
(br 183
(pk 0 0 0x0)
(br 202
(pk 8 23 0x4d3d9111dbe76fe4ffa29170e61e0996bd68de36045bc6cbc2188aac28b5bee77baac2f1b1d5d38c6f3126323f9e5e7e56d30de36af556373805475af73ae793ec3a28bd6b7e23ad8c36bd15ce8e3cf1b4d727cc0dcf4ece2bf0cf6c3a2c7b214f64733c45badbbb0efc86d0e02adf61d56e70dd330448a9aeb58def5e2da61121b0346cdac6ad91cbc3f055eeb4a5b7e473df1a2c7e6bd2a2d1a127735c22556faa64586cdc24687119058cb7239792ebc8a684a6b4f743958872990f8d2c63119117956143f5ad611cbdce43c9)
(pk 8 26 0x3bd8b2792e6c8582437b893b95257510f5b0ccdf12a6e358726cdd1f8577b0e35f2949145eb4b0e4b04e5fb2196742bcf036dd8b119164321dee08dadec37178cc6b2f5ed3c6fc09fb22f520363179a4575e14ef68aba8953cd643a09a8579b9be5ebf16ef65bd597e2b37c2a217466377aac12963b7e957d651ec7b8f8d292c397e4f37f3b2ce0dd6901addee35efd16bc97c68acf70dab0dd946fafdcc3da14119bc88d26310c14961948acbce6ab1b7489ae62d2a2dbbdc9e923425ff385e214f634cea6b8d2bd37a5595ce1b77a0916df85ff66b07e5e92734163e46248bff24a857d1f8566ecf0de2d3)))))
(br 106
(pk 0 0 0x0)
(br 222
(br 136
(pk 7 15 0x10a4759439ee2609f4bd407c15515fed3de997eaa1374e33e605dd879f68ff01e3f63533991d65559d2c8df11472ce0ebb09a4ca8236e620dcfeabd43f82e708527a5c8446ef723a0abc5943a0ba6580fdffd)
(br 186
(br 62
(pk 8 25 0x2afd9d5cdf4a46ee8c3e4957390bd181fe067d94e54d452fbad08c3d0892ed7cd678a8d5a4a7ee03888a64f78a556c99db9c46bc3983fd4233609efcca77844fe0853916fe29ceb2738d20b9b4649372d244cadf9262a6c864f471f91a492cf6e6245ee33bdef522b64ab1b6fe580f49559f635ceb73686c5611d1837a46dcece747638f62b74c101ee7423bf29451bb9)
(pk 9 29 0xab046c74dca10f16f6a664714ce21182a34aa834fc12ab5a52d65158c6e23b0e44ff996486ec39950a3f59637781e089f2ea8b045311ba40f3d9449f3031470ff92eb0390dbc19d2e486c925f84e430cd8cff9cdbac123759d5ececda2a2492b3a38c5c81b4c8e0afba306ef42b4bf14821fe8a5f86dbc6d21ba41f9c06e48d1125f3925ed5e29c464b49370dd946f11fa071c826c635369665579587173ace8e590dc6837a47e2ff18dd0cfbc853109fd33e43f2b2973ba6a81d6938a24f08c7131b294dde19a14d208d1c0e117fc2181c91997e64db1f48ef83ed02301ecf36f64909a5b94ed32d98561526618c909e3555d2b4ace437d57a929f78dd2d361bc1393ec886f14228e0a036af0c0e4f291162eac33309ed36964f920d6f2691c3f82ef0cb6eb32690dcaaada62677141ae7b249278478caa23fd3d8e21de939e23f61b1be81d5514dfd23efceacbd434c2e8435ce6a693b759584505f4330db9c3e4df39bda33984dc921115a6c3af6bbd9dbef3adcc2c731c550a6377acc11b915f3a117d0d7b56e8667636aa0d78aa4e68cda7359748dcd19cd9dbea9a4eda11add66109daf967475))
(pk 7 17 0x856191378fd6456f79b7383428547c6e9071222b2393eac851b0fc230a1fcb6374c1089079d7e7e43f08c444fe36fc836ff32bd1cca4fa63e61fe82076eeab279948ee721c37247b13)))
(br 188
(pk 0 0 0x0)
(br 90
(pk 0 0 0x0)
(br 178
(pk 6 18 0x21d1fe685bb1a877bac949acfbc38ea21ecef63ed1fa41fe85820d5f843d79ba290a6b05e426e730dd7e2fe48dbf67bf4aa98e5fa14ffbda3acaeff9384e13)
(br 183
(pk 3 3 0x3e82ce695)
(br 238
(br 186
(pk 9 26 0xa49b20a9e4bec4d92399a27d9a218dcd26d843a9e4bd83fd7032ac2a3daad959d7e5bf3d5362f37f6687fced7b1bc91cc6e76d91ce5f369959d9262a248de910ca6f6b35697bba4a44f4d1ef0e653f08a0c5058ca0d27c390e1fefa1a435ea5f1b0a5d28227d3674d6fc88fb453ef42aa90d56b77b98fa59fe288d72e7a6b9691b08f776fc4ff68a75c0c7fff26731904bfcf92ace2df96e4443a286cca6e7b0e34e1872bb4348bd23b7d43497b3afb7e5bc92e917e344f2fcdcc3d586cdfdcf0a3dcf06f045eaac6ef6740b7b837a497e9990e637fcf7672dd258dee3724f49758e2df926b6430544761c861a0aa15942b6936e62f6dbd8eac5d6f7f30d7b579bfba8666fab662d0c9e5fa0987ab31cdc4311233a1ae4c0c479b11dcc777a6692091d8c473735f49ee1ae9fa20db8544a888167b7cc7e8e74c555476db99ca6733e72a8262dfb1b296ee90d965563bd2b)
(pk 7 24 0x5bbdebdde17f2836de4192e90cf39e6fa606e0b28346f0a29cd7c6fb0cc8652bd61c6c1556d5e34279e871672f6ee1ae6b11a6aa921b113dfd51e82b7251a121c5e35a486dcd2d7a8a5609d97d32ac6c151156d5f9d8c3fdf488e92ef429b96717abc713034510a14d643bdfcc2f5f8af2f534f))
(pk 6 13 0x8ecf32ba4f9a38dd6e56189590987de22961cf2521cdf178566f2f8448eb321bec73e49b880a4f99648470d55ea0b)))))))))
(br 206
(br 121
(pk 9 29 0x264a73e90eefaf0d90eef08cef02cb4ca141a517d4290e0e1b7b216cc4d97cef0a800c0aa6a7c0324c36b1684d151e856da481c5e38f28053201af359ca26b88b48f4b28ce7449d0a69d751a0abda2f1c43605535cadd0939ec151c54e21e5aaf2e2045e438462063424fabe64efa5f216c3fc0c96de61b5807c1e1403d7a8a3bc92ee62fe696133596abeec13630d1e5ed24dd23aee98711ff25bbc11a383cdef297d895982a1b00a9d3207e71ac5e5a7b1ed998d5506d329c1b5e565d473a5621bbd2c8fce3f624d6bf2a9680f23decb893eb3551342b1697c150e3254d8cbfab0854d04c07c2e7655df25fa5bc9885fb03f10ad4e3f624436b21c79479e3bac0efb358ff9d280c9aaabca98f277d5c6dfb1d999ba2dde62a7d3137aaf291e0a730ede835168eb7e3f312fc0e9d69b2a8c99db985739ac69c3b6e513758eab28c51b330daf4bf375572c4aa6abfa29d55ec4b24578e8fcb88d5f45eaa131c7940ea88018bfc77d4791e0cddd52eae56e9767b4595eab0a28d32a85f2c26c756cb892ebd4c96075f800c5e7e6154cf6c0c97d66a68b2aa5c9cecc584c51927be71a09b9479854521699a779ead80b258d36ab4737)
(br 136
(pk 8 39 0x4b6e96c554cf638755f2937586138d576cec9afa1582cc67e09cb1ee64b3ce15d9881afc5fa7cb882a923ed5e3f979f179e209d334a4b02d2a732192aaeffdc4ada7901c0524f653aad5479b12fc3a6e3cd9f725b8dd68da4b0980985bace63d9ee86ab3cc6443c70d4958651d514cce325efc430a814bf39e918c090e92076fcbf2aedc0226af472dd567bbd957f586790deac280f55e5)
(br 161
(pk 9 28 0xf992437efe556c86254dba73224eed0e28723e2899938c6397c46139f33dd58a1535e9893e263a5de96ab99e73bebc769ee147bc48262ddd694a6bf2ecc4df21cc0d1ee537118dda62af1599dae2e557e59b63fcf992dcf25423b6eccfe180f438d31c56fc1b64affd248b4922663475961a8c8c61dc5f403f13b64b678f6df1c45ac4925a873ed158f0eafa76e1f797a1a359613abe72f176976875925a563abdbf453a57e49a6ab37d1e74e337177dec4876fcd73cdf256fde28a77a651ef15d9b90e6912cbd7cfbe4aca2beb136e3a58b6cbf57beb949a379b09f4a558ff2060be427fa9add9f24a524f93bc48655b5dd144c08534d01729847543ca586965bde51638bb77e7de25aaf94b16346fb2af06be9b803de260126a6c26c7c672b125f1b9584d1a9422a6a761fefcac8dcc42643c283894664944bb9e13fd2adc46979e977266dcc4cce158e13454890cc3fc877b2b6f25e1df5e1689b1613fc37ef79e5c469c42736a44a15b657e34bb881a3cb44606b1b3327d7a6281afcaff9928b5f315ef6cf91a4a44d3609db97ecf8117fce6396abcace710e81f48b4260998c0ba4bf428bb99ec5973c5109a1ccecbdce3efbef46336f23174c507)
(br 106
(pk 9 34 0x3d84eada4b951e1d3ea489b0de78d2b337c7b592f0be16bdbe49d1ecf903e69c87d8d6eadaea13833432694586f3c1542a9c435c4029f13699ca93325ff79e626a15281ae34d650740ea16cb2be9ba5e9f97e4aaf955e603d88c43b2c621d7d21f56cbf099a71f8ce26b9a49b7bc4a638cdc925f84d4f9c26b2be94d297eaac679958657b4beb36361a14371d3ceaca68f4cb1d565fabe050ff2190e49bb7780376272891ef7d21efbd8e00bd89ab6850dc2756c273236e304cac92ad8ac27f9826d1a14a37cd32ef26d7b9caadf04cdc542c4afc2857e1360182a4f9293b0cfa47b09c0437631ecaf711ef1ca74be85a65d84e928625413509bbe6c0327677d305437b314204a48f63958dabb430aebcafd194de4a7ce43d1e09d778e201f783ff1954ad4cceff98ffd37b298dcfba31bdecdc63c92a31b6ecaf527098ac8fc72f1ec33074bd4c9426c6639959ab70ac0c7b1a8e4ef63d80321811ecddce1276f9282a3d92240899d2bf22a198da9ae747b16563d8f7cef681d66994bec593e4a0a84de47cc51e4ef65e2fd3b1e59dc28c4e57b15d7cb19fe6a4313e9d8994de90ad42af73e18d)
(br 108
(pk 5 14 0x9fb97ab61fa6b1d8d7a92e5556fcf37490e37)
(br 101
(pk 9 30 0xaa3fdd555f6fdde9624609fd3ed5856fbe064d04fa41c48bc4b93a4487f86650bf2e7c58a7375ceff9eb76f697ce91f946cc1357aad2cc0df4673b789d1ff5d846ba9a773bda1b1a55b6fd5e9b4b0552f93f6e2e231c6d5e52fc7b1664067bbb1a96b2790107176b37a86d32514bee71a1d369e49daad55bf3c0ec967de288d56e3d408d0d9717392e5f59b0cce7aa1c93a5ca74d584e1b03b12e7016f8ca15946c61304e53f498f939d297ded02816c58e21d4c981e242b1918e9c786fa1ff29cb546826ab5f4c2698ea2f6c30547b07368acf2f7578f7ed4c97e1b73a1c3531ded5f7b97eaf537d2495b0cdaab06a49ec0a53b0fa4691ee59a74dc3c1aef479341503809da433bded5f02beaac1bee0d96af6f07ec3742aa131a727b3187f6eda532b1e7dc735edf9de0b2f)
(pk 9 29 0x186af1aef0055e35341b5f19f028daa2ad784ea72bcac1b8b1ed5e9961aac2805534946abfdc68c6b94ca4b648ab1cf342bdc94d242b1cdac4b26f29d0f9663bdf7e63c78cd51e8502cf2e53daa9f75f1a6e245b784cc6ef7d429a40dfbb20daf0280cff6b339fa8d1784d7aaf2f58d334c529f4f754acfb749c8bf7e7b97e8a98fa40afa9913834dd56029bdf4f21454ee4c7d217addd293bf1ba686767e30306e1e35ebefd98f9cc6f20524b95584dfbaf1bae2496374af47edd6df28f4295ef64d6fc1337c70749a2b1792a48f67d2b1a0d6269dbf6365a61f359ba59dbc5f589fb09c046acabcb34a36c289a7cd280a658ee91b55894dd3e0ad8c1a8b3c896ea31a5b20def42befd9f755bf2dd89db06828dd5601651cf271dbe43)))))))
(br 186
(br 238
(pk 9 28 0x1b8561ff7cc8465f98b9555b59f1b8dab437ab29c2bdd4e16f79bfa4231564f313f8c5a40db62279bdc3fc9f316003db21cad9231365dc372f001855323751679bfe01e954cbfecf9da4f8bdbc92361bd0322aceba52a73214644d87838c9cf924445e0f10e1597c223da6b3e2f7bab7f468151596ead9da2f1a50314cc881adf3e67f9b94fea296f561b651ec819e65f93e0d97d0ca61a4dc5cf7b0bde6db72b3e52ad90d565f82b5e023a69650cbe28cca15de438a6ef92c6438cc693d90c99ab21594e95fa3881a33486bd19575b89d2e78d084493e990236c379234690672c4fe3a287102057e92d713124f4ab601472189a035e3dba6ac97fdc43a48d20a9eca4471a1438aad0aaa9905467c1e3487ca05440cce879950a5e3d8da1b6e74dd58d5e0aaae986e2f79fcc319680b6ee2ca230be61a5e0f8aa34b73f26957a4f674bfe00327c08f60afb8f6567d26d1c5ec70ca15eedd1b6f647ec9b631bb1c99b742a288e0f15917a58b7baaefc3723885fb5b7a7cc5ef307)
(br 222
(pk 8 21 0x1ec85c6470681f6c7bb72aa9f28a2a75636cf61ba6e555a6fd47b4be0e35681bda1b43081bd981a652f9ff67d8c8ea10e2075b91dcae95335a93176603875c6db74bd556bf14ee94d957bcd6e57ba5901add561509b1234309db66dcc83881d58664be3a855ed0d8d7663dd336dff1318cf6a6ba41aa73daac69a61c41f2cc4cdb474da590dda5365f993e6509871b73691cf99b794c499099599f5f833e94555bdc1a2997dca6faacf6f992fbe76e1b0afda3499f13e62c343fbc566f13363995bf7228be68f4c6ebd056348e4469d8607a9aaba58dae495ec6f3)
(pk 9 26 0x79845342e271158932fcc8f75e35565bf495e1531628f49e64384c69206ab114f853c92942b3e4067b965b88b58f697d24338ea39c95a29dad9d86c8724a7c1b8e27c4d366e3b4875316ef637af7284cf327fe92448c4b92cf927e64274297eaf08cb51cf16eb4c9030dcd1d798ce53756d753589b5ef6e76069bdb8cebfe21794514757eeb2644c1597c4d34914af23eeb3584dee565e2d33fc870c8ea9b67d2c7eef05a54f35e8bdbf650a437a50ca6e50d55394da2b1a54cbd757b9ef2c93565d7a465268540ad78b8aad5e477b0bde6111bb581562d0fe6098474309ca75f8462069a0ab953223fcd14af852bdff06b1653a5f26ba5ca079ad7b541c5ba99b72bc35e63588627ee7da448ead1be68a952f071deb772b1d69e6852fc0e4c96bd8ccf34287ebf4beb3259581c0f1a0d727797ecf035d6996a92a551bf41bee0d0cc2a633ed6ba4085b6ee9ab31c52df7e1b8a772d63da482a206268ae537c8aea8a76228ae25f836157aef22087ca31a96f17d2197eab7ba9066a6c0f556e2dfb1b6c6e799ca2e7c9956c67a1c80c4f813bc19bb795f925f40d8e77a199f395da271eead0adb10e260704d7e8ea1)))
(br 178
(pk 8 27 0x4e3a4e9678cf134729d36aa8183664115b8e2f6bbc3237ba644dcef623c2826865107c952fab6f9a149d95e2761d7504ebf30f320aacdcef6ad11c1fe818111cf69777ba280abd5dc5239d472fc5fabc880a060c8fda3daf7320aa1cf713687af15eb481b95d263ef472bea82a21e641ffede4e2394213db2bde6189af15debd0ea27fc27f801ab66265f10e8f1fa15f6c6f36d83707ca2db08507d14a35ddb733ed5988ff325dcf740c4e12898ff0f300304f2fa643fc1f7b4f2f9acf3b2f1eef302a3707c375faa86a44aacec3a0f0dd425a020c9ee37af6d84e472852c07185ef204f192f4b590adf)
(br 180
(pk 8 25 0x60611ea65b1f7b1d5f47555baadeea6f61496a07d22d10c33a934249aa29652032ccd8878c4f932ed8892ac89284b40d5f7da390d757b88a9a68f62b67d8933ccf91d0f4916adc1e27cd311992be92de0d4a25f74d978431c64b9d56aa3a86d6676a842d40de43a9b68f5e23adcc5555e2b55b1cab22370e92bdc47e911e9efc06a396b19286653e97babd57c9c2b22e7c3194287bd6bed5f07e626be96bd63ef61b3e5ce406628e4a7df76388aacf21d6bc23f7abdeea7bfdc440c4e21dac9269)
(br 214
(pk 5 19 0x542613cb1c48b321b7e475625ce144b939f6a77b932d61984ef65f9290e47)
(pk 9 32 0x14932b8bcf0a25c9db68b1a55e2765edfb124a094fc0f7b415e4ebd1172934f222cd0881d7fcc40f3f4c266989d9b94e3abf2af3fe5e13ace145340eacfb7b7a45308b7fd6f5e3ab13ed0bc711b3cc3fdec40c62c6961c237e42891bb6dc9d1622856fe99ed289081aac86c3ba524ed7fcbf2506eaeeb76340dc9e99e6c4c668792dfe7ed05445247b4309cbf1d5896b194f6260bcafa06a67f34d94e654b0543327c863aba5567b0afd3f9fe4ff97e1feb456e5f3f2b9f2bf9453b43540de2ee7978965f02d9fc487f8f9d361c9449be96537d8539a99b1279a3346c97df3e9558ca1a529cd8b57bedd29b13097e66993b5f92f85453fc87f903925320697cf309abc0debc27ed492f103657fc537497e22ab57fda963297edf29d5e05a90ca81a2c861789c7e4f3677ed29c992148922cc615495590c272fdac2d10a6e5e43399578b1ff4594e486ef302a676ca27ed1947f8ed1b7b27c7507c255166698ea34b1d3624e13a59e4ca19a39f9081bdb1b0edb5a04dec8840decdcf98894e1b4b30f6fce40bc4fa9784e0cd1c8579ba42f21bc42ee17c891a9994ec4b59dea237e5f0d95e151ee497e8707fc6d3599338b128cdf34b37c9f2390c5a273f245a65ac364388b13e7))))))))))
(br 97
(br 167
(br 174
(pk 9 26 0x2ec165d6f68465589f99f9b59c9d74f306ef7fb7a3e60e04f6903a616b5f38f74f13c68894267174ea56cbafa5fb01a994ebde91165790d3c2e79af5ed7cd5b2ea6456daf163ae24f7859bf592d266a9e514457a9b2bc19c86c6b5d9ed1a07397aad28a573cc1ab4cfae86d34fb042091279ffeb125d4d95cc4ad7aaf4670d269d34ff0d9d306af7bcb08b28b3052cf35a5bf0495c33e08d2e94ce301767e3e12a8d3f9cebd2ba54bf60318e24898c41c3172f4880984ae794505ebd87c7085e0acb9d2eab6dc433268dbdd28238ca4c6b2dfaf58b1a9c928ba5886831d44c1d4ceb4578bac845c9c32cb6095594dfac8356877ea57cd956e94b3e7ddc01a5f376dc3a1167ac989dc0d54235e56e0c6e9a12dfe8e5659437bd2cfa93421afc69f3c67d2ffdeec08fe6389cfed6beb841b5b018ea1b4f137e653e95a4121997e35fba0a5abcca79a165d2f)
(br 182
(br 143
(pk 6 21 0x22fd2783adddc7d23bf28c796e8665275eacf1aa0cbd97e1691a637ae8b4f1aa1db245112aad6253bd359367bf725f48b2d6025d3db7eab00c9117f)
(br 125
(pk 7 24 0xcfd542e0f5dd24d5193d32bd18f8a1e342556fe3caad601fa417b04e99d2f2748e954f2fbe7883d2de311913d54899f1d7791cea9ed9f5af3c796f1a78f25c91a39eaa6d06c844d662fe451e609ac9e0cc79ba11bd4eb22909156ace3)
(pk 9 25 0x7906b749a5326ae94fa556519f6fe313f916baa0b1d57bbc44d1970a1e8a5dbdef4bb412b94406d5b4935d282c69650ba75a192ee1e59fc49925b750f7b9fd4dddc84f17bd90d4aae76f4c6b25a62375486a59d74922fca6cb304cffb4f964fe05a09758e190d67c4f5574e520557974c4bf55b1c3ae967d1528c0505656b5863ebdd903014c9ce81c947b92550d4d1898fedf60844fede533da0bea335e2d1a284dd77931de8a507a4bd368843a62e92bac869be584a7b5309a0619a3cba822126af5d21fe45319659c19dd9beb4aad5efab34ca2a0e8c1aae4927815a1eeec234c81c95669b065fce67915c85f4684269692abee30f8d6363bc44be5d3bce9ffedc39f1671a499f83a31e3a30202c6b88b73a68d6922484e6bd116be7178d19afc57a64a5193453d242da71fdbd562be395725754c8d3fd3ee7c79e131d2a62d631130aefee98a478138f3d8bb4d5e63e1aad9f1ae128cde8ab4eb842b45af6fb42def2c12ab8258c108deb92291ee9394962d7ac77baaa0367d2d645fbf)))
(br 110
(pk 9 26 0x3a86b75ecc8f4d3d9baead9c828a2205211eaf6ebd78fe7b414316aabd4ce522d57b13e9d3d708bda49356f2c59febecc4863aa594a0a49aec86e226ee799fc992f0b974b4bf4a579ed8e09113ae731e3105016aca9d77d17b1c0a625a20c7a1ead93d8b2e8bd952c6592bd3cc9a1796a0a3d4ca40afbd245cf8fe5b5ef50ffd7015d5247f6265269b5d0add7a835429eba2a6143d3679bed24fad764eb96989acf596099cbd889e62ea6a64fe4f490bbf6b65d4d08ebd9c155e6f763faa86c942679a4b1c7f2f7d91ea7dc3afa1980b95333d8e47db9352c965bd22ea5025f608470cf367dea7d6dd91febc3ccc26ebfb3336ba15b9352abd33d06a94c21c4823ba808f75e116e9b3f3cb73fd91d7afb2361a64aa8ab2c3312d4d36d3d2457d9195f2ab1e5bcb11619cd295f5b3708a0bec82964d5edd974f359551fcbca594b27d2f63a4abc94cf4bf7f98e63992ab6924f3f9ec5eb34d6cf9b6a8e63b308252a048f38af5214eb7b9f6cba1c64c87b33e266e5b91b3862450c85afd8cfe5d10cf3c722f5c97ee112ceba9443fe6048aa592a64424a24bf098ea1fe02e9d8e8aa1088be545bc16507)
(br 94
(pk 9 24 0x4797641af225537590e8c58dce4379934236e12e3e91c2734dfd8ab768f2efaeb43dd50c9741c22cf3cf15c81b988a1667bf2f175c378e33c4588bc680e1b65088c434ea11b70ebd27484bee58f634263a80ad7da099e8a4565392ec6c3a9324658b3c5f11ec2437e9036df9f1ed04bb41238d4217beca602d54b559ca48669959dd92c1dea5d28d64e75fc34b0c9a4ff71ed1931b6c6ee72556ac8d1697acc04e59f6b07f924d04946c707c7cd5f9395e45d203e2bf5dc9d67ee3d8e20e8209d2cdb8d4ca72a4f68860e4113d5d32a64d497a9e6aa49357484719546b3ef759bb108a647d52e9bf9c8f5163b3eb25786b6ce5e682416efd83759833eeb2f50ef1bae627af899ee71a8146773e72796b18fdc133d976af2fdd709a649feeab572ae4966ddd23f9135881bca0a93a44caadfc9e821355232cb2a6ca8b)
(br 176
(pk 0 0 0x0)
(br 214
(pk 7 24 0x2aca244d652311a3767d8c0dfb00d508cb5586bb3e39122e528a9c9c8fd91ede769e07e74c79f081fdad21e024265a7f8e58d54962ff9f981ae7234eae9c2ee3099caec8f1aab28d8e0d63aa63cf84408b4de54aa1a4a72373cf88066e7d2c4237dc96aa7dd5976bf2ecf696de8abdd9f291cf4efe2ccf6227689f92bd05d29941782f77afdb3e47a91b45)
(pk 9 29 0x5355aaa2ac72fc9f0540e5d7a95d6e1375d249a53e9311e66b01ea97e6f9548aac69e98afea59e7c68f6a4b5fb95f7a7b4b209feebd5fa5f8de34130d07c637c33de640d8937d8dec3375d329b2b88aa97e3dd7aac7b41d3226359ed134f3e63655c9431edf303bddd251963feb30f3631147a3ad5e59e99bdfcc9f788baae2cff31b175be2ceaf172b97e13eb9d7e92653d24b20e3d85125d4c97eb77481def2c190394e81f381aae2bb915c16a419552b86caab26f2bbdbae92053e60767d0b7aaccb5b9cc120b2834f5c2e3ded9e64de7c8fb326af40bd9291ae35581aa71c7f073a60834e588f6b3abc9a0be37aa0af56ee97bd51d73d9caf4a3998d0a16af55bd565ee7f9665491f55eb31703a08649e0dc6556ea652a4b5105e1e92652f5c8bf4b5731b791bb)))))))
(br 177
(br 135
(br 136
(pk 9 29 0x3a4e6590e0bf1a7d465fd4c611fc651607c93064b2f10d468781df405a3c3b10c64c2ba9f76e21e383226099f93d4df4832f2493c333acfbab0be1e21a8f3e309a2fe8375ca30ec329547ce6217ada9be588b57f520c8c3578cc6519cbeefc67e3c0583a486babd568794662dfbccd13ebe9fb93885e2dfbcde7a3e860ce35798d44a4525e4713e58f36273c18717f1fe6c79ed86a43cdbfb7f254bc751ff7e6127932261781dce04ff1af56e21937516dfbcc1d5e78c1a7ff11892f59b060286ba6cfec467a90350df36da3acdd5a91d0652638ef648959c53ddbc52f808bd074cf68e11b320207116b77e5563abfacd1ffc71feede2a63f9ff8320f7e73a8ce779c92656e85a5acef1579498bea990db69a36cffbf06c930b18bc9e30a4bf21da6c6ae751bc7af64927dbfbd5e4f5bd)
(br 105
(pk 5 27 0x9921f419bebaadd2ee5edb7230efd6390d5f2625393d664d0392b7ca4a6cde1ae9)
(br 161
(pk 6 12 0x69ce9546a78c995714663e9074515f1c7cfaea41af61afd62ecb1d5f25728cb2c6356e26662a6e92f)
(br 101
(pk 8 24 0x33adc9e599b47c4f91a8ae727fc19d5c24a74def23195d6eb543d1632fe53a2bd9ec8c0cb1bf88907f8cc0dbfa653bc218dfd362464f309dab77fdbfd1181817b0af76a315c32833970bed15bf0d33cde9a142aeaee6321d3a534d5b93cc7eadfd98607064f53ac6baa5dd1f1469aa65e5721b3ec5bda1609178f7651e51137659e538a032ae67bd9f9bdbf1cf187cd5c5e344eaddc7fc3e8f7b278e78ca2026f8d1065f661d9919eb26064585b91bceacd7528a3ef51ffaff43de3316b2519be3f7f070fe6f80718c5a2862f0ea9e26d9f768a42f1cc71e37febd946b74c9a40716e357afd30319d669b63b195c32627d1af68313)
(pk 8 33 0x11e8ba74029e42ce247bcc2018ddb0175e68a5319a5f457051671ee20692c7a481440361090694ea7fa899a344fc6092b874643f72201b9af46e26ed947b1184e70f08b1b6e0d3941b7fd88ffb5b9cf7e518aef25a58d252f834e342d4e2ba49f98198d443b6495eec67a789fe7b1222fae2b9cf8c86c392b12f3dd7d139ccfb341afda3cc3c24933dd730b1fa98f6c38b16fd66fe8a53a1ee5dc0faea135b94483b2f55d93fe83535d71ff7e623ce32b97830ffdaeae767c864f3eeddd2dc46af4c43b59935bfa679c7284721c5fed40e9b)))))
(br 139
(br 105
(pk 7 22 0x616b4db5a4baee412b53a8c20479df223d7c8738e02b598bd51e1d009fad0160942d766fa1e45bae6139fb1a268f95e875df976deab37f1437fa2768a45b0e6fcd68a1334e858fc09d19a3fa64e0b346095d9a774e2d1f26716da9f77594ebe65e4da48d8353ac36db239befa93d7378b8f56b1798b3abf88e5591c244d09874ea2f5a419b4e37c09f7152557)
(br 125
(pk 7 22 0xc69aaf8ccfa077e5a41ca8c415e247b091fea414a57d0fbd0a347a1e62e1dfb93787441b596a9bd48e34af8c91e837f0fc8f6128c3a735e864df8e5e8b96a2175dea6116ab50699aa7fa54361d78bae53a64cf1a7f478fee57af23937e8e4a61208e82ec48217179a9054278af5c2a61d0161d6e2f491faee0c21075c928d56c5)
(pk 9 30 0xae4a1d95ffb7a84c33276197d6fecc959e73df985f60dfa84a73af8b4217211449efbe79e22faf912b74b39291cc2fb7ab6e79060505be0bebe73c4fab22ad203364c928988bf5e619e8e33146321a91df6af8c0ce37d6fdea6fc5c756e128b865f63cb53452becdf5babe41b58d66a2f7f043f61967c6afb8e3585d1ec43f55a081d6efa1d0501c3a455e91e0935d720a51fc5d3ac2ffab74798b1cb40a5eda9ade4399be095da0c35c58a34afe15fcf39d3099f6df8e8f27541239685ff58e628f26b9105f6cf0bfe968169d605390bb1d1ede7d53309f4cfd3fb26d4267c4c7242b5559d747049e402e9d5a85f0613f714762cdf00e0bbb12af2cff74ecfa9d41e8873af2ed10647c71ae02af34cfb5647b0ad1b6d679bcebc4420ce3ce66f049beab533ca2cd1805e39f9e4612d33c132a73379f4b5da1b55a1fea24e7df46425dd859f6b4d864df5da4966b4c719a9b115f5337cbf6b0155ad4de617f14eb1c36f242ed5d722c32f1312be4fc5c2018795aa38e02d34332cce7a1e1b17647c77d87ce7c47ab78a165df5cfe29d5aef92d56a3cc45c5f9e6bea6ae3e9791cd623d586f18d)))
(br 119
(br 174
(pk 8 22 0x9557cf35795fc762d7505487694bb8b4f3071e69d82e7e31edc712d7cd8caec38fd8b198f6264ccb3e9ffae5a57e5eafaf21bd94ec67984da2679941429b8e21b5b184c2a2d9906473347ccbebe148cd2ee6529d8903a6dc9d8d3267abebf1f42ac48fcf6eb9e62e578bc741795c267985ef78e1735c783aa182a657e47b570389384da21b635334bb87f97e4b4797efa9b769e63a646baf84c5a5ace7eb7c8a594b77bad847ad2fcfe3f7d0d7b4b9393b57b18f6126523a504cc3ef3ab)
(br 182
(pk 6 17 0x79e468ebb358bc3311e43b77b59826cf15c092e48dd2fc6e021d62d874b23e3aac0735bf8958abc791edff479cac8df6e5bfd3e829a2ae878be99f494dd4d)
(br 206
(pk 9 30 0x264f1ade685875bac36f143ce44d8f16b4e5984916479ed2bf43247e30667e47bf8fba35f1e436f122d8cfe1ae878649bb2faa4b2cf0646c6b35e27be8116eb5e272c63f43cfe3cf0fd5804f6b747249695f4f1f95c8f4cd12d2b8e7ea518e1943ce5ac134742c949a1b964791ef34c9fd9f6f904be86d4c951afc46b23e64ae6ee63a6aceb31e41c172d4a25f9cbe31bcebcb4a48d95fa7a234f563cc3152f14557e797d55899f35b91e38ad279893b7cd91a64df253e657636258f4cf9d7c02f21315ca6b4aaf458b5d8fc2636197b1ec4f25991ee668abcc8dfe587e0cc9e079b34ef57d01e5dd664ec9635afe4967198ebc535627653b4567a62963aad5ca6ca4c8154f4d2bc04e39ccc47ed60a26ec634cf2c6ab79a2fecc627d96d9664ad267436b32bf4ca6ae02ab18bcfb715d340e592bafcb3b8929563dab8983678e3bc8f2af95ce1a68e5771be5a2f3248981d4cdf8e63fcc4fdd62b8ff015a374f32af8403caaad6a999f33adf1e2d1780b7a9e4043219c0b62d694cb74ea1b2555bee58a4940e794b57dd09a77f61)
(pk 9 28 0x43ad0b8b44ffb70abbab6b30b84e3caef567cedc5a94bb5f92a0e0b9e4d381ebe67e9ac8249ed1039958759c17438f6265f8e6ec138f7d09f4f19f4f69975d1c536309bd866ab79e79492fc9ef32ecfe79ab8f30556967cf262b74dfb4591e67c133da7b1fbcd24e6c65f84fc7cfa2cebd379d2dd0ff5013c9b687ace4eb50899b90ceb7ec7376d63f93db6570991dc26f9ed760574593bccd57f67f7275967dc23e494de3a9ba5dad965d82e9aaee3aa2a4723d49ac427903f4e3277092bed0dbc4d6276c6fa4d31b59e64cac8c5a2e9fe053da9e294de71ad763cded67059ed96790d14efe6090f97d0ce7e6f86567531714a5f5a2bf5ca6e639d3d1c4cbdace260647f30da50f305ed2794967d16731e67939a55ac8ec65aeb83fd83e5d809e4c7010f32ab63c479d4e6ae75c0b47b1602b37ceac50838dd27809e56ea40737d7e34664dd2ba385979b19cc04c5acdf7d9281d6f5f3f835c63cd166db594b1cb698437ccea072b81f142575a4afb3fcb612dd763715d4c8ebb0dd7c976752f))))
(br 145
(pk 6 26 0x11e4ab2f1289bcc219494d8d43a8a3f1bd3deabaa8df47e02435792b712de9b7eeb97e0947ad419e45ac463bcc5df657294b)
(br 115
(pk 9 31 0x6b16ae59f309785e6b59b65b659af62bf37f64a3cfdb74557b182d7165fe367ca55d8a66cc7d72be8b6eb6f934e7d871b50912efc5ec38b8951db19e4e69b29ed49ebb47df669dbe474f5f6eb19788fc422eb219985ea10acb7c864f2d6350ebcc26c2f6ef64f6f9290d4a4cad141a65be6482e45f5d8b37f14171d7d63ab1bad9f2b54a997cb0faac3379b0e8a96a5ef51ae6c22bcc1d15017a8c994c28375e3cb506d5dcbf4a4f23dbef1559465175d762f7a98506ae6fc67884afe3288d5660cd1679fb34e1ffa81dfb4f37e59f5129e7ec0a254f22adf0ebdac3ff43f7a9859f28dbf2aec995164838c7abc0a1d3137d649f760ccdf4924edb1b598cdffd8860c7dc92f1f7e7a3c151a134e51aad5c1d1ca88d4835737dbf7d527d8bc3a524598d84dfd93e724df8ba295faf4c7db5b6c2eebad5be55ec5a6cc27b2bcb)
(pk 8 30 0xb2170f36335e8da9324540eeb93fe80efc79b118d7994f1454a7d31ed7161ad885f6e651cd69e698b532a679a3d840735c19b8c58d1c49b775d2c37fadfb18e95df6308f3dfb3e090cad506c77dbd5e64a3ce28660737c49d0b559458b3157bd853626eb4fa6202ab5aa0d5e510cc323ad9063a0ecc90cb7519ea1d317db79f44b6e83689455b1271684b7992390cdf28c335798d91ec0e830c91c86af596b00e8ab23484b1ef63723ec4211707465e62f358091ebf4c94718f30643a51c629dba1eaee94e4b717375f4f9de9ade421e3064dcdf3912b3d8e198d56e47b59ba5182579fd35864c2fb5a867641b129f8e98ec5065123b16263131a55714d8c93185caefab20709bd56a3febc118a9))))))
(br 155
(pk 0 0 0x0)
(br 182
(br 139
(br 141
(pk 7 24 0x426956645a663cf816521a5681ce5d08150f01f7e6fdccdfd5046b3014c9d4b3625fa491e23e514a03af1884f192adc54b1d4dfb580eb47fae495a45073861e451abc895d772c701fe9b85768abb816197425a940edf9c97eeb9ff3a3e9685bae475da4a992d7e33a2a953a1731cb1290bd273e5a7fc0a87bedddcdd6f)
(pk 9 25 0x66aa572f43c3279455e8bf4f04d89763f52afb7e09b7c2fc617ec65fee2dab16c91dddceaf9bd68c4bc193c8e77ee3109ba63454794efcdf9bfc6793104b1ea9ddcdd5563bdc6f24c6bd2d397898b1c34f28ffb3dd8d5e99c2708d7b80aad24327943d7a9b0db3eaafb2bb7f2c6ebaf869c24d42dbf7d960912c6bc5e44d621926cb4a7924bfb06e38512ff706a91f8da21015afb2b7f449cc30930eea4586d7ca4870cb684bd01f70bde56b8c5f8fce60945432f143d36968a627dcf85feedfa3ebd8f30dd7ab2f5f6794c969355f4914424951ea6736331fdcc55d1c7dabeaa8a8f78d377714dda3efe0cf8fbdc67c51e0d7dfe7da30662a709fa5455d5fb3991c471bbf75f11fbffa57c2457f181232b3028d47efa528fbd31825f6fab47be323cdc324237eff0f0d556c384d7692e58e4d9a75555b1d7a5afb7bcb1c92c73f79b4a8d48192485e27bcc936056aa61fd7c7fce1cff396769c47b77ec134b530d74556b18d6b))
(br 135
(br 136
(pk 9 26 0x395304a5b906546fed1be874a67f353129096e649f99f2f19f05b2712cfeda179d17e7c33f6346dd6f9c60393d32ab75d7670bd85f4d6aeef1e3fc547f47ca9ccc60cbfbef88122f2108e53091fe34902a5beb1c2663fb39df98c8e39931f1fc0519f7e130c86d50ddfb23e0b7425133a0c83ac35c3578b1ccd0a2fe3dcc91ce85b66c6eac8ea9150ceeb3164d5790c8e8af9d5a92a377eccfe9c07c677d5aba10d74540b21d93867b1b740b5b8d3c7c8efa13219f7577e6323ec79b238dd35156dd9249f1d189b7f19daa33adaa668dbafab38779c11f7f8c86b773b6854e81633a49938d47f95eee0079fec0b56855e2f0dd26f3cd80b3edba5157d3a66467f478ce0eb0a20eb473a7b38fbbafbbad405bbbefc67bec7c33f88dd8a82692056eb7775a91c64f0319c35ca302d1564f9fb20caa9cc028e403bd)
(pk 9 29 0x7b0aef62be8f39ddd4472ddc21b3821ded5d156567a742bf77bb164576f9eee6d5dbda3d158eb328de2025fcd9ddfae0e5fcc46a6f36b3e0947ac8e4856ef6b3acd8728c1d619c4c21f9c1dbf0cf4031357e1d27842d38ff0b09918669f8fe0a2b9a9644d6e62733c8aee462de2edfc2679523984f7e67e6fec79fa0fd9f3ffd296fcdfd904b0c263ffa6e9bc670d5bf7759857dfc35bf0994acfebedc87f2472a247cd9f6ae29f1255e4fb14eeec4a7719782c8997fd3f94e4d55b0e73393ca3df6192bb1a4c7c216f2c7a6afa6ca378a2beb759ca3ca6de9264edfde8dd9670811a8dd7257de2cf642c69e2573eec9cc2f8a7234e67a3d3272a44ce34d04c8ecbd82ce10cf9f2973a59c717552de632bb16d31aee49d70bf1884ae3ca89cec42faf9ba2baf7ede2c7a63863cc7646efdbae4d3af4d24cfa8cc6c55f63efc454da4b69be4a13017ecf2bd9614e6a7bfa8e6fc4f075d5))
(br 143
(br 119
(pk 7 19 0x169add72ce4a92bf0daf6c7ab4d826a209b3cab7f048646baf9f66f3f24b1026eee1b5a9e5565f9d49ec77dcb16d31d3c7b1c81ac9fc05e267abe961904a49bf9e492b16133d8bdf4360234f5609533ee1e7f7888779314b0cd5)
(pk 9 37 0x47d2417e2e18fa649eb2a6052fd568f0ead5678a34e426b23eb39458e448f47c7519d9fee9ca237e8d677d34eb447d9fb2cb84e5ba19e8f3f27b0cd3be9c3154c3ff3c67d5944fbc7390d7951866f8f4abc4e4a26b7db98b4cf2fd277e10beb46c739da72cb74a2075986cf22b9075ce91fd38477e55b9a93ea99ba1201d6ab8aa343c369f97dfd3f619465fa3ce4a50f19014a32c81d6e9c33e7961f608ca3cc9ce745a445e7247dcd0feee24cb255157e19bf826927f279b4997323d48dfd59cc818667b47cd0bcf374de5fcd92a7d1ba956ffb3f8db86f174e1903ac3f8a879677e1ae091ee6c7f960539d7c8a510d84c1240d32f1010391ef67f29a38b4bcb31900e388245cb46af97e3fcb791ec8fa647efd8e969774dabe1997eb2c4df9bca61113492fe2abe39dd1a5de8052d1bbf764c52a8fa09b4f21939af6a9f485afcf6a6eee6e9c99ef143cfbbf2ab10c9cef2224dc79ce06d543221c5bd92ad55b2a8f7e21956d86e75acc944a31bf7b5d51e24e51fa792644c4a048b6656cf192bf0df17ae14ebdd91ceb7bae8b4c1307824d96de832aad67d1bfaab4fcfe7397e029903acebd1e52cb37))
(br 100
(pk 0 0 0x0)
(br 89
(pk 2 2 0x2122b5)
(br 141
(pk 5 7 0x57630dc1dc6f24515250bc308b59d7af29)
(br 119
(pk 9 25 0x8f04d8dd7639ac3b6492e5f4c787c0a967d94fc4943e40b0cd2ea9c2f29b064880b7330f80b844775df4e7f9559eca7761fe14a7a1c7370c7a592dbd6976fb6f94b5575d8e555ae8412ae3a73926654050f13f3f1e73bc8bf090bdfc4ffa738c826b354555aae67dce95b73d789f5f04a2732927b62c867f5dabc35d7d3cdf512b64f0453df55e47e7493d966be09c717e75c4cfe7b35cb3af560eb01c9e992fd76b5559d4afa98279f29c904dc85ec9c7f792bee6530984809e10f90c9e444f64aaf6dcb11e2fb25fe304dbc0482cda4f9454f296b44ca6d656a1e7222190b53c267222f2731e5fc26afd4826123d8d6b59f43c329263b34c67dacf2735fe9c0d73c9cdc86536c61311291096b9d23d765ac6094b571f412c4a5dc267d5aebd324cbee70280b0e1129d7e09d9d5b16d991eafbb8dac333d7e52573c8da9ab517a79ecfe17f2dac17afea8756919e96aa520721ad26f9917e1233e9ee137b75900c125ab4b7c99eb2927bc623a888be86c4f5d874bf5a47e47111cec9379c9f5e43f5704812514a11cea225a6f250de7281c996739b4f28f17a6423624449f3635da83423aa19bdf5e78bfae2653b56dd)
(pk 7 28 0x13251590d8667b5a91e5a2f1a95c6eb7d256611458e5ac5a332ef464a049e43239e31564628dfe3fbfb495d8d0abe87a16ebabd2af13ca29cdf6a91eaa92cfab88f7917b7932bb52fe16b9a28ae4a684df75248dce7aa6f57b1ca42f572396b1d9a637e69e9b3ef139452b8aea4873f0398c4752aa732ba1e7957c655a053963a682325d759131ee58f60eb))))))))
(br 174
(pk 9 28 0x3e8b96457bb10a3ce7824739f1817390d72bf3a53cf3f2afda607594fbb96554ae6bf53e88bbb9e4e505946ead07f8476795c940b12e2d84e4e65a33d0e3096cb18b5a2daa731d4ce33c452fd58e48f5ab2689d76c61651a4b2fc7bf59b07113644a67550c3ae1cafaeead928d0ec1b8c7e4b37417d0ead226bd251fa298884e412518b93cd652350dd690488cf4308cd8264b2c228e65258b44c139b1a37d5b1274d90c37bd36c6afcab2b6bf7f04cbf1fe5b7ebd41f517e9b6e3faaabc271f10d5b21c944a360ea79be39dd86896ae37477a94f1867a5868b89907f2530dd2b186fd05f8ba3ebd7a86d69d15d8dd8c268336534d3cf23a9bd4479bc39bf3845d8c9ae76b3184c6753d237e1851d9e4f4d8d5ceb4e31844c61c71fcce4d8295e1af684c8763aa5dbd55cc65747b98a79635bc9bf11d495e28674a09aafd2c9c38c7614e3bdf7)
(br 110
(pk 8 23 0x3d93ec97e497d1cead33edb94d1ca447dfc5c5dd32f3e97e2f370dd5407e5ad0e6ae6cbb534b289be1d7d3f97e2f22156f62ff7111b86ded3f874caab8c7cdac8e62fa7ba79f6288ea47f34b1d2c6e171117a6cb6bdbe7b28aeaad8fd87554927b1d2c150b8d25fa6cb4446e0e5b8bd4d36b347bcf31113e9babce44caa5325fd371cbf95f4b924b69c69d1deaf77d976faab09e33ea9e92be3f88d30cc2e472d5b97ee94b09a5)
(br 222
(pk 9 29 0x1b767ccb747dad2d17da5275770d812e40fb9c4b1f81f1bdd967625df48692ad67f0d0b782caf358ede27b7d46740b5b9e0d5205f32a6718c44a4f2131ae61efd28e7ba93cbc5f30d7a88ab9d208b776329bb7b80b1307165eafa1713b0502e34c3547f6e80beebd32d34b749ee872be6c151ed56e91bad6e74f1ecd61759a982fcef7b703ff50bacaeb4c38f3b7c263daaabee73faf5ee0e5363473a54d6e7347ce40e34abcdf7aacd677b949ac17476309afc749fb1c12bcc3afc7b4f59c448e13574111639bac6aaf9caa3d662c82e5f79d16472a2e1f22399cb3152082e0f8ce73454b73c7f86eb0fe4b2ce994932c02b559d6357d65055ef123d058dccaac2f77e4dfce25c17204e994aab1a5865a6cea081f7387cfa96447c66574add2c3e4e6396f47be88e8c14488e73f7099ca088ab8ae22c77b77f63eedd4d8759d36c61a5715787e94b3ed7e238394d569e23d788fbed93e6ae79688ce8bf386efd898a5041d6418af521)
(pk 7 21 0x59cf9dd4451e3a8cf0d23a2e33a46e22364129328156e125d51f5670fb9ee1b5e7bcb3a52a0e0d4b13634dcaac8dd399d0258936a4130a9f6053387e39e36b31c11cdee636e0d372a911f61b2b1e4ab78b628445543e1d1ab72922ade12291d04ce82a221357ca6c360937becaf2eec33eec44f29647a58eb54330fbd1a7ee29ab17e0ef57f))))))))
(br 206
(pk 0 0 0x0)
(br 167
(br 116
(br 189
(pk 2 1 0x3959)
(br 87
(br 174
(pk 8 32 0x7389f6c2337ccf01120227db19c139cbf80a14818d43bb72ca56e39373af2aa71caaf9230439e55eaeac74157208a742c9e7f0389fa423e79d2127301fdc638cba42899e6313b69972942f68a1bb0d89eae13fb699f989e818084675dbe3fbcc2d22a4978c458982361f828621b195c7f138dc275b10dcef69161b3cd046ec613a67d2f319f3195e9684dac6389d56b4b0c261784dd722f704cae047f75dce1959859d75dbde585e990135b1250b9d68a55be92e9ed5f9caf304ca4b4dbeb974c9dce79838d03602c0adf9cfce0bae419634ab637d744f2efd2fc3325fba5)
(pk 9 23 0xbb2ea984c4e950d875e79cc12f137bea649953598862610ab97e1a447cd772dfc4ff73cc9608eae301cc62302de2b3426c76198fcf31a88c5e639824b41e925abd9c4dad15f38e57cad4a99d87ce64bf706f8987dfd8cc70dfa4ba7f85235f427411b20a52581f7880a0abbacec64a9f027bb014a9671b01c4de23ffb90546177e92d3f199f2118294c65abd4b2ed5fd87f7b3cca2c493ef12790cb58d2c960ee9d5b14f5dd141a3697e15422ce017f77595f39f24f61f56c13d2299eeb61f176b6f6aac979f24f37016e629999f22756fa50c13a91f3139cc121926fe874886e4bb37294222362fc05280796dbf705e4505b42039be38f64336e5abbace5a2f56cfa7f3997c7bf785208124556c727b94e72bbf007b3fd7daf580dea5a119ff390d8fb227f79eab3793c6e9b2af189181d4c63f4b3137ba2cc611df9bf4109cb3efdcdf96829f66c1f14e341182132d6db18bd8903a6d157e4bd7))
(pk 4 7 0x97c694814e4328b45)))
(br 82
(br 70
(pk 7 30 0x1641fd0ae422a43715652acecd6fb0d2f08c12ce323c74b28b5ae3dd8c3a458dce764d09661e297926c641a122b34c849ba8781ee92eb46a6cedb73dc9161b27ce6b5d64358cf2e757831be6b942f5603)
(br 78
(pk 5 14 0x61ab048b17b1df719486b490da85c8e7ce9bd0f1c356c95c0b)
(br 182
(pk 9 34 0xbdaa167c328432b772910e93403f68798f3e551a26d92286d0f0c9ed3265015902b3b1daa58cdecfba59919b5fcc68a110324b272a6cf9fd6e93ef762cd4975cbf3fefbbb74acc942343c3a52b2015de3827920862ab029b41669c3a8ae9c75dfc9a7b2508d25ce916d74669e467e32eef59d917bacc355c04d81b937d2405890d9b40aa68559c8ba4ba29f70d3b902d752e8d4de2ad74a8531546166e48a3f1c8ac4526eb3b3feb3aabc8750f1e718f6e526ba46e7b1cc5eeb345cf89304fe2efdb239d1a19dd51cbf86d1e02e1e1d3751522e93c95415659f0d635715d1ee90d5d50b2e946c77d67cde8252b2c7f65e74e065ce84f3e55fb175cf8e019267ec9ce1bf4ec37dbdc6ab739b3a59fa3df3e3a4922820b3493733f3e535435366d7ba2afa4f9cc3b8cc72a738c6673fab6afcfb1cba134d8e648cdae844f3fbe975caccaa45880cb9dc77a4be0d7693e7f4a87fbce8bc0f4174adc32f759ac339d1ba1fa36b)
(pk 9 32 0xeb9fd6e52f749010ff55255edb3cc9a029531bb748b3f44fb980e307fd1607a54f68f63ddb28dc6551ee12ec24cf34ed184d8e446b1187845bd7a0135efeae125761db26f4a8d4cae95b9fdd7114595c1f25179547dbb4c67697b9d83e3b66c7be2747b798de5e5364e3634261b5807c6ff24ab91ac1e5d6508684088b5994975aceb2e4e39058c82fa7143da548bfb0dca0563a164d09d5135f40a510ca6cff2f89e7bdb748446af59f7b84ffb0caca2e31dade55635226bcc4ca992116d974261a64e7f14c919382ba4b3809751ef65277bb3ea11c8320b6b178551b8c6e3b4950cd9c5e7fcbf2893d3217f2ba4f336a4bf835652589f7dd7a7d3f8dc32c7141fbb07d9ed164d72a7599e1913532a6029f7631bd18e76924a9ae445ec6e97b86ab876c2635e96614219c694bb61c531abb9584285847d8a45bc37b095c1de373a06dcac3d38cfb0aec16455d81f92523e66f61b287c1))))
(br 182
(br 143
(pk 7 24 0x778dffdaa1326b0cf75772929885e7b4b45e91b82382285ad66b55e98d43a961b017d43cfa139ec96290f2d72451922cd9142556ef13c4c1196b745bbf10cf988c270384e08ae190f681a656b179c5a7b098b4262735de97a4bf4c26021d1e7edde6eb791)
(br 125
(pk 7 25 0x1cd518aaa78d43a51ba54d8ebd5ae74f9f06fd01736ef073c7969d549b4f39aac16b4b85fc349c74ed7750365e7f454a9cc32d1942853defc56d34a11aa29fc5392af5add7b51ad552c32350e888f39f45c66fc2f6fda34a9cdde1ac77209c55ae42361381dd73034bb84cdf5a4b5d894404ba6b63aad4c21c6748ead4df8bc88df7685143df042f0392d9)
(br 110
(pk 6 32 0x35a2885aa24fe61fd0ff36ebab6c755a6436e50159929acce84a6d047f878840b781a2be9363245c8b4f66b4117a90e81372b5c5e059df06a873694d26c5fc1e97bb3e35d94b)
(br 98
(pk 9 33 0x2d08ab8fb72b274ca6d0f599e06a44216bbecef61ed6d3090bd2873574d01f7a191675ab333a1b3caac04bf4cb948b1c3a3dcd8492b7126ac8c27d385f862067b250bb99d2699edd6796f29b1cae11929350be9358166a7c848dd07b3359199c579b3a74dcca1652b36e287b0d699d3c92a22dd67968c0f7d43d76e9ca5cc2ee04be8bc2645fd864684ab122026fb693be9ac9e1119cce95da30d93d32ad974a4ebf780979df8e2d130c75bdfca4d977331ff0cfbd24a2d4d01ed1b1df5867f34e858b66c68ae320b26cc74dad676e73c8d4fe570cbecc73e110897e5d7d5a854c92864e6137494c5069ffdc733c80b024bc26c359a87874da2b99cbb1a452bace9b33b9543c9eb44584f9c8834fed604e7cfbd221e0b74ee961e38fafe33fd8fe0a35fb90f523119aa08c29cef9b2573b710955b0d6a29bc5a3a5d1170b217eb3e52e935c1068bdee6768a33ba4f68281805899dbdceabd67da306c3ce51131739edf375eec217f5aaa8658e577dcb)
(br 176
(pk 0 0 0x0)
(br 188
(pk 8 23 0x7f26d3fb7d9fed27690374e68f330a7ed8dbc0365699f31fcdd21d313fb58c7d3aa93e6c33ed6ed6661d4b5da6c05adb5c459de675f953293786c8b7bda5cc63cf948c84d03bae627f5a76aab8536206f6f239b19e432cced4735a4f277e66f9a590802733da9acc6710ad2201d7644df533dbe66f5967c3af774c51695b7a1566d32b566f7630eb0d2f8d1ad1abdcf2a5652cfbcf85af29b7ce2844f6324bbd0176aae16e66fc9de96debb1ee6c4a3ac316a05ade931b5c1023226b13)
(pk 9 24 0x5dad5316b17292ba5ee2d7f0c857a6f215d6d918d8b780b09c7ffb14a6fa4d05016221ae937975ee1963459b068b71b58c7a75e89599ceca54d66b43fd505ad74550f3850ffa02c4cb22ee0eb2718d681ee9708b5bde4d62dfb2ade8139348bed5c5701e6f187f91ad2575cc57bf606ac9fc96d2620dab82cc6d1af5acfbfc8cf2be38ae8aad97e1b2694f19ad7b66269def74bbda57aa60a08b85a3059696b28949c36f7378643a8a5287af58e6cc6aa8bd3b9a7c11852e846a61b2698bdcd6bd2d38dd3bd8de3692915ab95c287a160542a6c02adef74e1d09487c36e9d8dcea98d4a5b3f0407acbddde7f0cad72b86abb9e43a87a583df7ca9fc638d566d1cdba257efdb46027920934da79e901469f6599d8ead2c874f25bc22686df634250a912a9f6b21)))))))
(br 174
(pk 9 27 0x19d94f6e3521f546272b6985fd150db9d8ecbdb5c29d68e8bd05e11b6cb3efadf85ebbc60ee38212205a901c05f2946266fb0422eb9bbdc57e92657604645d726795043a72b1193ab949e62d35394a1ef14f490b2d9f0bcab72b9c8a5ba4f50240cba798ddfd4ef7726b1367f4b5b9c43af76a7206117b7d70393c36579b389133c3b3aff93ae22d652c61300188ce5020888dbe3ffb8d6e5e91b7ca11bd52ee132eb9c36c6e9827cce76241cdf359755b0d84c759920bcc5709b1d3433ae9b00bcfb58899fc6e931aa9cc1c6bf5395e6631d2b9e06206c06c4fb4059c8ce4cb9977e600319fae4d815d75718e22e4093622ab5337c97dca99db04faec602dcf463afe06db30b3e020e7b4e65305f089a627afceb43d7956baec77481c6ec6f79635b949a10e32ba9b3e2f523403e2b7e4cde9cac4a17a9746dcbcecdfdd96ea4bb1330ce4a427d767c2103f78685f649b11375fcf353653da1759b78e08d272097d14fed32aea2d1199175cfe663ad93c1ae5f955fa448f3ce1032bc12f7846cdfb1836f32bb9d6434fe16c133d9d94f2f9f36b279355b1a7019f32a8df5c3331fba5)
(br 110
(pk 9 25 0x45deb7024a5ae6e19a5f14614f337c116b9920f2bdc7b13934db4f56dc25bb018dce46c73c637cb5b7d73cf08bcf7ba50cc7103e298df5c4f7b393f2ab65e3777ccef41720eae481913e6df53fdd720a5088449aebb1cdf6184d8d36b654361109cdfe11ec6b75dbb93c826b4a137a9b87be13909e58d6822297f62cff443b3a675ce4f7950d9789eeb967f41bfb4b45873fb2519f686e1aecdc81230a55e75c913bc6fd2f7630ce117f7b9484d8c7f1b7b25421fef3fa6deae92eb09ccefa39b73bd2a0b635a56d8ee52963c31f70c45ca9a5a4725e133e9bbedf5cc3112d961f488dd4259137b8bc9aebb1b3ce5395fc64135994ef73dded4d8c045e79a79693d824ebbfaca593596ec17a082c05c2976b897405e746705e0b4a3be0b1dee7b2076e7deba5433bf4466c9520ed8e27b2919176b7db7b9fc81a184c9bab6436d9480fc15e975a55f66bb3881db942264117809752f98e97df6ab6eca1b92a0bcc25a7fa58d667c65bbbd6882868cd1a14d7206f73cdf3637d969288b33942957307)
(br 175
(pk 6 17 0xdcbaf6411752ac2f5820580cf6888da841bba8ae5d2d3da05f5756f8371b6c237065f00cc8f6a857e2fd2cbc0760337c162fcf7d77b9ed6b)
(br 94
(br 222
(pk 8 27 0xc63edd846fe173c76bfdd8db730a21f3b126031b7b4c87b82df2ec4cc7415d1fd8d866fb3abdb39f62814c632db2ba08469af66633fa7c5522fb2adfca25d4cbdcb3c72cbb40cfb114b1a08c34bb961d865e7dae5d9ec1b4d3279a7809d4e40cdf59cf6a6456b9bcf308e367d65ee1a5d4d20a5f48149eec121322ab74b91ffe832356b966824d08c9e99374f30982db8add679463aa8a92fbebae3a99db7b1a1f2d8ebd5967dee9520b9cbb14b383cf307069878d650f10b598904ff365)
(pk 8 28 0x7715de4b7f2b8b3aec26f686d6f2c883a32099ed0cda7d03e306e6396b20ee92684e7f624369f0dc441b84d5bcecc7c205b39f50c33fd916dcafd72ec26193d81f9c9b257189913b1a1ee90ebee59155c5733ad3ae5d6b2ec6f371d40b267e6e5039ad64680a0b93b4f30981cf2b5dc24fbeb6d6ee71ba5f7db180d7bfe9fcdc46ad1bca96e8aaf4e4016359fcd6e2d3a99c352fb9c885a3435c6d6166e7630991017d3e74ff9126f9289603708f99140d9f57718b3ed6ce84b33914be5d7d35fe435045ec0ecf874432ae97b98a5adc6e1db9d671459eec768d37cb3013df13af51b508957f269b5d2879d71d98d895c3a8abd3dae7192d4c93e984b17fcc884c35b672cfac80fbe672ebad5365))
(pk 8 25 0xa429fa9af509b9f31c603bf95c3a227d113faccb412080f9f6f1d76195425f4677f7b9bd0b0994831eabd5eee942cba2752796cf9e64b82e42ce0713cbbd0dc45ed10b5846598b3e02e5058cf5043a367c12e41c7ed2f93e63134dcaad75a7b61e04fede4facf94838b3be72b5dc722d95379d4f9bbef43715a52b74137fccfb950d1d4979f287a2a375ed3fc727f67d7a368aa10888572c77d70ad71037908debf29516e7d1527fe60ceb4ea31911b4564e258379ffb5e8755aaee214503f4e3fa08840e7b4d9e687b3ea6525dd9007e6b5146e2f65))))))))
(br 174
(br 140
(pk 7 20 0x10587842237c6476a25154b3167f81e675a32936dccf24298a9de92a261fc1ee46fc276918699748e6279293bef4944ac97ace92ae59fe1fa768a867a2156457a1991cfca6c41770d79186581ef3abb2939bd73b)
(br 217
(br 141
(pk 6 20 0x1de470ea6cba965fb94df96736da5dc4cc49c424741be98bcf857485af2617d455d2174a0b9b8a3c65311c381cc035a4bf113ec29ca59566e23)
(br 197
(pk 8 21 0x454e61ad64894a98e9b098867aa8abd3903556231722abb5f8351c3dfb936bf070e7ab869d4dfcab03928d5a0d0394c2339e4a6f913893b13b13a15ca4a0bb7c23f41747155d3bff08f6b431aeed64be05d335ae2fce538b7705c44d63b1ec5a960c6222b34b69bc817f72fc0e4fc38731a797b88f8cae3704e4f221b4d088720b2baaad1cfd5eb7e02f9188f64fbee2ba8ce54d0db185f919bef)
(pk 9 24 0x1ed5b1d586432fcf6b7ce54d23b9d871be944a5d0ccf6e555b70167f5f8cd14b886c5ff48bfaa42a6ac8f2555f8d154e32ee3da148eb4bea0d5b09c4fbb2ed588513aad755a4332e2832fc8e2381eec460cc8fde1123e1c0e3769fca0f7ed2787672f2950e4b3e89fb4205cdabe4d2547d8723fb957363dfba3e6b23abe1b3cab6228a4dda5871c29ec39eea96ee94d08dca8737d49a34c23c53c866610e9ad64baab08c1f93f7fee9639a93dc794a2e621752a9ad12ac2344f9b77e304654ce1a2612523e76951ac568cfe7320eec8a42f519c64e3448e76e90d4b72b239bd045cf49c3c84ea1c83215fc43a55b91d2caa791a3cf7af459ef34e52670ffd4f99caece6e7a6b4397f5b8dd181bf8466eec342dd235ca7bd7d8737d4c34ec39beff691cc7ce5472f4fc438148b181dc5963da51757)))
(br 239
(pk 9 23 0x36cbf385281f5a423097ebf8b5c8b59ddae21c9ebb73b3fdac09d18b60dbb0c230a350e9ba1fe985c2afbf8ffd2b2dfbbbbdcd6f52298e3344aef7471cc11a217fa0e2ba0908eccff4a9c8d5e879d16b99aff34bed19e7866baaacea7cd29f361c2308c294935ee4774da43a96839f38312ab4d6375d4df2eb0383e1c5dee91b99d2761c41f08da303b0e831329bbe081a7f5a4f4be83f91c884c2b2df9fc9a8b0868be7208e42eaeb5dc2b2f52915c6b7e366710a785127b217eb9c7f38971291b90c85f70dfa4bbef25fab215deba113f88c224f08cc5dee94eb6341899d38704cfe2ec5d3cf608b1d55d3c09b75ecfe3306626d5b716b58264ec890ee914fb8c38c68e9f75b88a155b0d0e3f51cef833627a16046ae458eab074b29e61d6144ad2260245edcba533710e9a1ba3837a42957f70691308abbd5ce1b2eba5ee944fef14d35ee37c9e34a54d84dde1186e31fc6e0991268aef629b5c174a47c3845dee982cf)
(br 183
(pk 6 21 0xc48913f74505066b375ae38a51d94b95d2829b35884abbf6325ab8a623832d08e1d65de1ed68da662ed3c0ed13a8aea6667)
(br 228
(pk 8 25 0xe177869e40f3ce8c343377929ce1adf033ef2af95ce8e377cec0f1e6556bdc4386ea8d449c81e799b67a2a293385a7f1ed3d0f6421cff0ab77bba4946f1413fa3555943b58fec21d8b4fa7d23c2887efdf9e435ce35d923e4fb0e330cb59d9e40a1a5a584e467a634c2721d59316fd14b892eddd2f71b9ee4d119fc9b35bcb938672241f784f35bca18449d96897ed3134f23b13536c6ef7387639e8e1ad3c617f8aed906e51c50a3ca50da5ba5151bb19cc1)
(pk 9 27 0x11c27c8eb40e717b89e5a791701696e45d7f13cba7f3770d95d5b45586868309deddaec627866f75f89e43c392f91ed225ba7bd10f156a89555dbc0d8d2f82f14b7440f905bc0da3455d2710e0f709d3d3b1c6a73238f242c4be8f295c6631b9fec9b7bf31dae1cc0f176760035a1c6adce97c97d5644db24490d062670a8e09d57ca27e1c312b4aebac0fa763cab66df2846f72e86ce5433dd7ee7177a587b4cd88e8b6469515fdd564f2e97ec3a6dd3b7e2e07b468a9bf45a66fcf28a8368d4a5f06feaa1d89d4488a8763be6abd11ba3663d1916c8df82d1575ce07a5784e139817d2707905aee5fced9e1e47f366a25551577bdda3df82eae9677adbda661693b03e97d80c8b37c9eaac68a876e1a66210e6aa9b79d2d6d885150ee99a555bdfb444dcff299bcbd5ce613459d7b5ac1993b4be475aee10b9ac2309d6968876391b26f7e68b3c73953091667395d27357c5ecbaa52ef2579ec6fa83345cbd4a667e612156c1))))))
(br 182
(br 62
(br 98
(pk 8 25 0x225eef2295dfc672394868ff2dbf7786b4599a3ec303d2c84dab3115dbf2d44b7595c7bfb5a2d953e846ab7d86809628fa6dfc2f96df8ef0dd198a588866aa6d03dbac7f8a952bad1bdf4dddc0c956b33b3ebf9490a5fad1fcaec5363f8cc7fe93ed592bbf4b0b4244c956b1448122d3bd0e45ab619bf95c260cc6f9e5d8de852893cbcbb5a2d4392a262bcd9a3338b7a4e199acea3f812b4340f19cdeab21c63d268f7e3733a963fc50dc22fafead93c233126b7e3dad4b2f1690ed627)
(pk 8 25 0xc38222793c58be95548856453fb85e3774898f366117f77868ce650bde245a559db7ad7298fd2a4757d2d6ec3749fda3113159a0fd96622fa054aaad5f1a109aed54e66519c347ee107845a3639894d491d04bf09b0c1ffdacd679cfbe9104bf369cd8bc8e6674b5735843bd97eadb0edb098bdca8523869fd6ee91b9bd04455f4b1fcd847ef1ba155f7d177de13559acab37d44a9a285efe559119c8a42cff4aefc0fd3473b3854177b9c955f84c1227b9427c23dcbb8a566b3561da36981e1717f8a1feac9e59c4614e6825bf792956bf2ac4c9be708d98dc4681d6e4d2939b7e825777e8c5fb7f231ce6b5de8d656b95cce4509d561febb09ad721c429570b69a3559a3f998b7eb2b5c7e2170b2ad))
(br 110
(pk 7 18 0x14cc4fd868fe31b86f556e7235b9af69b6f79cd868f87f543361f3292bc2bd5a97cbb77be6e52543844fe3df7cd91f4d8a6af498c372f5f84c118513edce46e472af2ba42d7f27875d2b7a60496a3eb2e9dbab)
(pk 9 27 0xe110e1b56cff12abadb404c698e8cfea6ef2fde4a4e11f1c5228ce343ce239b90a131a59d99d4527c6ee76f11568dd1f19d15b22d3116ace2b987b3c979bfc45aab6b1ad145d6b5c8b45af28a52132fc5bceae1fe29cce7571aeca2c63e8c42a9bf85fb1c696293ad13eb6997e8fb6d552d7a72458becc57e77915d9d16dd97a5bab9ad04ced68b51c62e5156d1690fc225569c99c957e4870495ec94d949d63cb78fd76afaf4f711ebeae18d3528f97b54a6b71182eb33ade13eb912bc2732ba3e43d91a35a5703c12a90a7f5a5729d923bbdeebd5b948483316d3657b1958c670d1310e29d199d3ecb14cca33ad7f06e34a956c9658fdc115b06afecaa4d57d1f238bd6e22823df7845a2fb557786bc8f647251eedc68475293884ab651ec6846a34851aead6b84fcf149c47ef5b9a4ef2fd76de09bec379d69a345257386ac9be594c5bc52247359b87fd1a5514ce9886f2c3797b44c4feaa43bcb92c9b54cfefb55aafb9ca5b9bd1f3984e5faec6e8577874c48def4e379c874ddca52cf6342bb5529abbdc8639ef3eef457531a6b1adfc7fabe9)))
(br 110
(pk 9 24 0xaa29d5fc974fcfa8ba426d9a785317297b0dde5222a72cf661ee15f66cfb7d3ef0e33bd4d68b386c0fa56d3a50ce996534b255f98d8669d15ab1adc8abe1651a3de21acd7b29c17c3299bacc670dd5b2f1d26e7b77898d16ef8c4f6d0453ce1c6c3b6c2366d58b7ef535a3dbeb1b0dca59eacda21f48bdfc1327b283428702d8c5e6908cfa9b29c6e9510df719a3964cd1b96f0845362623b694cf71729cffd237d2c6e6705c39a1cea3737d4c8e43ac685ee0a0284cbcab4ab283e02dcdd8bd4577a2bf5a321c673472cfe210294e23f778cca47773d163d88b2ce5f0a1380abf2dd742626fa659c9ddf2ee6d04d0ad38f78cef3fba7466331c2944272fc8e459bfee4aad255941cef19fa21bc28ba1b8df9e29f0c850734487bb29aefa4bb4521f6cb49fff217b280ebb5bcd8a737d8ca2437292a59eefb0a3da15b4ef5d9b5687f851bd506c2e3721bf2733db8cf74c7b6507cfae92890dcac3532e9caa566c3d58871ee6c5bca9510fa4df7b8874c95c3acef68b3c67e8c53d121cb55b55f9e10ecf663f8b747f936d95bb90af75355937ea7f0baddcac3ba517f3)
(br 54
(pk 5 17 0x8b1f23aac6e1d552fc9488055bde13033ad951a3f8d8ab5bf93dacabd19d96f7)
(br 222
(pk 9 29 0x3f8d12354da357a94496697297e1ede53d873479ca4ba08cb8241619bdca4f5529e90bd438886bc436b373a094b0ea97e19b94a2c3976ac6d55e3214df41729749e0be3fa13da2f9aeab3b9ca2c3975ca6f8b8f38da3071f342e3414703f634a8bacbb4a4e68a9e4defcaf4958268a3b474c67a58982676b28b891b9d692894a9adc5799a29d0aa61d7284a5f4103b0dea3de8d155e8a7454feda6f1654f8c7b7db315ff204868982e730a24def73fb199c3f7bb1a54fac6515eb956696123137cd045d65f9ab2540ba7ab84ca504de7fe90edb2cb762eded3ee5f598760f6887f1529deacbf2111ed375de303cab47953181eb5ce52d7afb3529b194eee29548fea552791e6c68c291cef117cd693fb0eede786b18c7dd5cb5c1c376301d940a77db8f6e4856f3ecb0277a413bbc12ae08f9608a78c475731fd379fc11cbe41aa2d2df5598e997e43739070ee5222ba7e031d3043565542468a8de55ac59a6eed6684658470e821187e1a6cdce6bb3884b333876651361)
(pk 8 25 0x1f88e37c69b29b1fd413b5ed3f55618ce7955caaf41dcb0167519d09255bc078dd8e2842bf9110489fd8aadce410ec94dc3a254fd07bc7d91961af511c7e781b14b0d77e312b8cce45bd071951fcdd66b0c097d8a5dfe467aa4290a824f1b03a9af52d973b0dc4494f2fc86d4cfe097d8fff4fb048a3a1a19c3734efeb7aa7df513e3f239946e06e8e7e11b273cb0c0e8a7e4778c8b7a1bb191cca3a8cf2f844d6310b0d2cc5acfb3ee3108ce631a5bb2a589877b71050596e6f92aaa14fe6f4109aac1ae13f97e136327de5ede461d25c7cdae73da6703ccab4475337af40e8afbee255686c26a60963168d13cf65137c69474157)))))))))))))
(br 172
(br 157
(br 136
(br 139
(pk 9 27 0x3cf4b84dbf6760922b1e3bbec7a733615fe52e51cb0ed1f1ea2eb351f0efe8973664efa2b610b7e226e584f0c9b1862f2e29375f16a7a29cc349fa8ef2c04ba1e898762f93609e183c19f0c1bf777cdf3dc1d8be6113789ef5f2e92d4673245385f47cc20780ac9664b7ec30ed2ef123e6c746aa6098ce098f447cf6d55f394b9083beee1eae9a3bf174260f3440a1da619fe65bc98213096a7a33e8fa87a2ea9817441ddfb848f17cb55213397d347ec5c474b1cc992cf4154d73dd6f5f0ba5cac62c4d5d3d01228987672054ee47cd8699319df66128d2e6a4196a4189e881e3b8f4f52b57d4c6b2f9f8c224efa1311fe637fdab2b51c525064d976582b477890d6af3c2f8cddf0e9eb860986a8e15fd77d8e9217cbae196476981db215fd31f0cfc9ddb6185757ae19443adb36d0fd7ebf18519f83f138f1471f1741405db0c32e3bc987227bf11c5c6d9f90e7293013c82e57f4831d0fc1e0991f182433c97213f3086b875f49f2d12c774e790103e58a30269c91be4b2bc337)
(br 113
(pk 0 0 0x0)
(br 135
(pk 8 28 0xfa9b29738addf789cc7742c8ea412c3eef987c77fa7af8a54fa6792db52a562928e3e2919e3c0fb21d8a451ad611b40b15815e52e136da2f9ce8ce0574ef9a5c5609968f54984f18f8763bc53e9492c5f3087697df8f3c95bf0282b2ddfc3087ce7b056be5ac91f77edd26d64742eabc943ac3ab611daa5f4979eef8e7bf7d8767b175305f345bf0ecdfc3e3395f308ee974b924187717c6f9ea5dbf2b0ba7adfb334d90edb09f9e07cfad14503fe610ad02685012e9be0aacbda1d9ff61f6ffe91e45e73b56737deda6fb1720c2fbd9f813b3c238cfeb2641908cfa664990e07d65ed451d94e09189e887e3b491bec775337e50608c1ef6a3c67826423ba1c8fef8871d8c3267a0987a2474ca7f3c418beb50cd870109bbe1d4df24e9724f9856ff)
(pk 8 30 0x258271439a5b4d9bad461a3cfcfb14d11d8de99a6c732eda450df9a773ea5ad344375af3614f626344565b6a39b2c4c6631d2dcd3f049e733044eedd08a48157da3c3b13499c91c7751893141337036e4b06a13966e47c7f2a2d518ade2429dc72b78f18b238e11023a08fd3e9f8ddf33b567397a916f13ddbbec4cb71b12c4d28092d6a8503e45bed8e4702a3e2b25198b88fb5451366e15911dde7898d242bd86f2402977e452d40b2dbf47c567baf0568f21a144d2404b55e5ba8fbe4be0982b8b1331273db6d365a6d1383ab5a66fc137d4b6666e85cf692932b12762d4d7403ab6d5c9d6722c7778a0c1dc34d84eaf8a0e8bb7e8fe557cdfbc433c4c477f8444bf54b844f58e617b525365b6eaf975490ae55a8be10d9))))
(br 161
(br 139
(pk 9 30 0x4b1df181f22dbfaf318be68c998c1cc589c7b00ed1af7ad9630cc15cb5187f971db4b80f1725b74971e3f1b8d429c85a3de0775eb34d1ef7bab8e7d134744aea21ae32cb7cd1373fe37ecd0f38c84d1e1d64353347580bba5c4b61bfa3f323fcf23ce5871235ebd47749b7e96c7de03eb3b9ddd61ddeb49714d838af6e77fbae83b308d46e013d476538ceefe34de18ba30fa259fb3dc0acd03adc938f9b7783d2197347f224f47d497c0e4f9230e45c8bc325c97073b986a74388b291ba585c7a02de294b92028778adf9c8acc63ba29cb7e9209370b62f9dea435970f63c2e498ee8a176ffdcb245b7fea15ab80e37c0e0ce3e4d8b288afe7927ea5903b16db1c438a8bbf19fd305f1492c5ff76fd7a92b70f59e70f7cd1c3301b473b37f35c8f0c3a1d0d26eecb5780a98ba5496fa10f2e6d2b144961ddd43534eb57cac7b77cb986ef2e9edf5366e393523d5f3dbbd2eb2b352a2b1abdd5c5715f6d4cf6066f6577a6dfe89a207c58a7a3264785df66c19959e7ae9f95f1a8339602ee90e4bef290b9771da8a768a6cb35e014392dbcf13725fbbb9e68d49a26acecd121f84b7347ded4d17b83)
(br 143
(pk 8 33 0x2bc7723d4602dfa3e3f4abc4f6c757dee3cb1c791d6be57b68c23319d7af116c78ee19d48b7be091aa48afdaab8b488099e014ce5acb99e61490196039f87c06d4d10599e9233618eef14aad22d308eef14eb294ab9db4ffbc6d57c51b4acf7317dede1273ebbcca6f6881c693da3e535e2f987625df688b79c3f45807e64face2d99fde07b6bde874baf4ed28c23289be335d4effa3b8769b47ca4566f6e861fbdf4fa0f4b37c94a27b5a1da3edfa282456ba7b94b16af0cc563f171a3afe5)
(br 123
(pk 9 25 0x5b110fcbaf5309e56b87b872ead85b5febaad237ee97fa7ceefd85b76987c088712736becbae7aee0ce077e16e1cad81038b6b896b061864c7124f44236d81c1231c79ba49f30239c669f01ec8237384586218cd5f09dcd25f939bfee8cf099336c0da8ae303199a40d5689b1e57e708c04b4efc7a39e3d86372da4f9e0cd6a38ae25a846e9e0e987e63c422466786b86bfd8921cb88476a0cf5b02f3d06c3f29ef9de7186b8dca6a58e13aff7d33c17caf9d8a7ad867dadae2dfb0a75b2a03ad5f6a67c8c5aad8324ca679efa7db68176dcd295399e04d3302967d37ec32e08d2e03f916bd9bfbe39a33d49231ca5fe9df9615c0fefb45f7f273a5d7c6f7baf2d40bff91bf4353bc4de614a80d7cafc2c770b55b5fe72eac926df90eb549bfc3b82927be57e5c68d7c6659216b5e26f1aaff3b5f4875216887c3fca480cb2ca4d2a02439e52efa92cf2d58b4b97405ecb230d377cf2439ba9578af40f57f7)
(pk 8 30 0x1684397f57a538f5b477478acef8acb7ea4cc23ba552e27d0e07a19a35d1b5a338549e9f6531e36974df25c87af9d6290262d93d926c877a8f4070c1eb3e992c43b6d276af517087b3e20edf40f350a6d6be16a9dabe66113e2fbf2cc90b69b0fb78e11b4806fab487b2df9665c6aafa8c2d546935ea1a16f3c6accd5f0b90e5aae158e12b3d0f7443d97730310a999bc0e5af9e24e345f67a539bcffb7e07533f996a9337d0e62cbac981e6f79eba29da876ae3fe38915b56a67a3e9643866adb0f2443a995c0dfe0f658a443d7a0c4b6a21c0d90766a1e96b7887b60bfbf148b95deca6df876439745b24ed4aedb1ea6d2eef9ecb4dedd))))
(br 171
(br 139
(pk 8 25 0x7ab5970283b930b8d21a76f44377dbd0fcee4befcde1f83d1410bbcfcf26f7da4d7a3b869174557d9e7785ebc937f0f7d17782a2ab8ff243bcfde795d255e0a7ffc8af87acf2d79578fd1dc2f8cc7633ca29b62e525ef79fc175749378ef4cc4d0fd5d6515bf57c3f22e18ce3be31f4f51ea47dc3933e633ed9eade02b1bfa4a9c5d0164b6d0b09b1cefd11e9346e2b187ec0f0fc568ffa159dd14de4980f37171febcb557720aed5262ee314efcc303f7a491efe3b8be2ea7a6f293ec784d26570dde49bc3a022934229d9f64670dffbed83)
(br 135
(pk 9 29 0xb5457dd941b46028af3cba2dbf221742137d8eecccf4b2ae9705fda0a751a1b0968b21d814a305bd525868f1a8ee126c3a2db0ec955c837b47127df97d5a00f679e5c058b83d5ee885f159ed06925ac5bdadb23ff2130ac776a7e09b683b24c42e1da8b81d2e7d5a2d093c9b524575f36c6779e134b87eb4c2921defc2ea93c9b51e136dabeb5d5e4a176f1bd642f8fc5657faa49b4b5f5b88679f8ee5a17cd5bf6d9c22ee1d8e848cba1391efa6d39bcf539f656c70f54a99893e469d7f924f3b0919299c4aae7ce4dfe0e2b50ec1dd9572ca5cc2e6dc515bf27c2f86bf449c9d1715debb633da71b7eada07974ba9b52f24523da52fb2dbd56b9dfdfad5650617e4ead3462b0164a1405577237e4cf2939e5ebefe5a8d43f6161bc55f5fe1d39beaf4773fb7ef68a7db0fc6b2e4b898777904efa3f676937b58e3dc194a5d687ebfc8b1dcdeb2f69f64ddd39c16ba689f4b4177db5394b1c931fb3ce733d7adfa4cb575ed2d453b778310764936137ad47133fcc5a575fe136d98f2fdf39196ab4ba7d7b639cde7bbe1317cfb5ac9ef)
(br 123
(br 96
(pk 7 24 0x23feecbc53ad999b949fdbf16f084cae92f506e0ac237fb8d78b2b5f5ccfa7d61f6177d06926a1fa0c8337e847f1bb918e37269f80ae50602efd7a5243eaf57c233fa482ef643b6a0dd6b68213d593b3b57a48467fb5639ceaf5e2fb2d415bf7422d611df0c6d6f30c610579)
(pk 9 25 0x1c76d267b1a5670ffc9816fb3796a937db90ffc9a88efce1cee64c5b6adff7cfbc9c39d85df089577010390cde7b5a3f2d80549a9ded495eaff6fd8c07db3edfc2f84c7fef98cdd6bf2300f77d6bb0ca3f4b5f51fece723051dcb45b16c995f6f2bf74b4b9d16e4e5708ddd6fd6703e768388bbbbab25b26463bae726bed8bbfcd260ea89ec45b7e933196df95aac84e3ffa95fbe73e1a9c275ec71687f1fad61b7e7316d7c14775e80f8276a47bec5a45863b9bf9c22d14284c9ae6bdb9169b87dbf88f7f5ae57fa4d0b63ef8e69999c1bcfc73091b9fc0ab5c8d6b8b78473d64d1867b3f64fbda37b770be5a8eff437a4a4c93fce88bb9ed5a8ee572dc31c899f63b0623ecbba479f906de4f9847b0cd127691326b8e56b03106677f18dfcefe1faf16b1efc88ded1ffe875498c9363fa1fa91b8461d0498cae52fe77dbc571ebc98ef4f6bd7ec8314fd77c7faf7b6c98cee0e96be317c951dc2f9dab34cc73a91c9192cf))
(br 115
(br 113
(pk 8 19 0x22f23fa57c7633a2daff63c389f8d55ef50e8ad843ec7875a283619e54eb42d16ce6e846ac353b918be3d87b8f5a2b1bb28118fe108ad78ad185f679bf37efaafabccf0d7613cbd506f6fd91efb6f23d5c6152044b7ead70be7fced59c2326f6c7948ce6f579745c1a7ebec3dfddfbbe6f9145f3ea8dea57c74f25a8b8675a266d7c791d0ba2d7915f7e205f1d57cb60c5aca5785)
(br 159
(pk 6 17 0x15fdaba67a0c6e7901bd9b6dae69be2d7977c6e1756bd6758b56af68b6d17d2245f139af6bbe3779e6dc585f)
(pk 9 29 0x30cdf9234e159a92feb267a948e883e75a9264df33d92d7cb5c1457e0c4a0a22d86e7ec39f557fe80492becde1d93adb57c6ee456f27a8e46fa95909cf3b5f02476492beb3cf524bbe121d3bfbf220496548be3efd4e46e17c6a93110796493ea21f0933b49292e2e55aefb237f8125d52f25df257d916293512ccd79ee53d59e2e4bb3b0245e280bead19ed35d80cdab34c243ee4debfc13ab5dc249d0957c2f8dd2efb1b4fc972b45598f1be9305f02edf9362c33e737e951e430d4dcf6f3d74eee5d41b9ae12d474948f04e5d8bce24f3b7d8619cfddf065053db6ded16cda2ee1b47e0a0267564ce3285aa4e3fbea722d33495e7b956419c1e45617d10b6dcd39ad722df68aba16d39c75ea1230e1c9d1daf22d4dffb5255f039ede78846d4a36d920f9424e75d084fe5c25afa8c1d28d86a45d49370fbe741b856a0759be860523f946e47bcb71229cdc20704a2a6ebd5991a5453997be77d16fb168586791ed09970eb694915a110c244e62d0cfb52235721d1f8adf639978f578e549ce2b29479dd13d7c49b4414e57429e777c3b4ba3ec856af8894a4856a37e60c0ed8446ff57)))
(pk 8 31 0x1dc2f9da3275a1703f5a3a69c593d0ece40edef56fc2eaf8cff985f3e98bf9967d13b44b2fbec33ed8763b9f90ecdc2e1bb7e32166109850de4c3759130ee42daa291046ae7d32a5c0b3740a3d5a8dce4c67708bc47b141d85c5f2ba162b333744211becdec3e679c844f4da352ba4c2e1daf42ff2bc8ed1f853911b8b5d125289743f833e8be6536e3853955cb5930889c7a489737f3cb4a998a7837b5f91b9941d970dc1448c391d7689ada2d8f31fa98dbe59aaedbef8df98b3f23d6a5a110b8463deabd2d97d8b3685f19cca3be3851f393a9747d7cc6ae134949e1948f68eeff04dc60e76b6dedce2b)))))
(br 181
(br 106
(br 135
(pk 8 27 0x1e9f9fb44df5909c5b09390f9fd274a3b7f48511242ceb1d0ad75aa28fe1566583feb74a9cfbe14e23fa18b57f4a20fbdbc83572d4958fdf8acb752185bf294b16c971e3fcdf1dcdf9d8d1ef6fceebfa5ae9ed37c5d1f9bedf8aedcae2d484ff064ab9e2596d6a4bef0200ffd57759cf52e1e96c4cdef733bfec5677b69bcaedf899ed0b63f2b89f387ae145093e66972bb7e93a4bb68acde7359af2be522114ff45c77b9f9183fc87c6ae104cd8e2723df85ce64da937e48c1520cb538ae78a51ec59bc0599ba7123ee936561274a369e5bf173c5dce639a9055fc5f)
(br 143
(pk 7 28 0x11f7969c87c5a110816174177ca6c694ad7cafb74affd4b92a7e6d61dfc6a523d098ee371583f372babe5219abd0b8e22117363c6d57b780b1fcafca93584771ced8774384d6a30c78fe44af4783c72c71a50b3f1df3cb0b448c38e458867e16ed55ff41fd6c9aaf831fcde2f98f87ef)
(br 183
(pk 5 16 0x7d2d7fad1952d889bc2d986585b4380b7e16c06d4b20a9cb7e2ff79df5e4a65)
(br 123
(pk 8 25 0x6e5b03e45a0d87b48fcde9b2895f3b677cb42970ff5335921975f962c875a9ed1ccabf2f9be95ddf22c0e43813dd05beebdae69dd5c4e40efcda4f6b1c5bd106fed7fc5c4399b5ebec7a61964dfd533187ba7d974d2d2b3bba6eeafa5833c721c770beb5388a7688353b985dd5acb0d7ebc9dd0b76739639674a9e59d8f2272cf8e1cd9fa7299a8f23254ce6772e0896f0b76ad1831f79b5f0a3ba5b7363c7cc1f7b5062d9cdce7215)
(pk 8 37 0x6fcafc782db6c26be5998d26f9edc5ac91f6923f196747bc8b3fb7c9fe16e286fd7c9957476d79690b71eb9e3b5dd31da4b42017baf5479be97438ee8163edfa5d651e19a54439976c2eff8ee96c87666951684691121e47f8449ff7e5dd688a78a026ce8a19da487578b42b2711b60fb01be62d80fcd7397b506fcacdac290d870a7369663e1448c6932b0e1856bed5d1da43b7c5cfdf853aeca85daf94ad78872e630aa50c2f54b67665393752e0a9ff85efbf82e79cebb5f1b5cd7acb1b448cb89be112ee8e2439c294871e30f7c029ccb63491638ad25db2fe3cf216b62d9b45dc63ab0efe43b5048660eb1f323c8b8d75fca2afbbe6a0ff00eb72e76d96cdb198448459c587f99068723f6a0cd746a43138acefa904e852216d6a19b6c270212d7c9d04e6ec7)))))
(br 116
(pk 8 26 0xf0115f852ced8eaee95d0fdcad8d8444c963fc2871f7b48fba210fee876e7b827dd62d2f9996e4bf76e81efb7e9ca6bcbb87a1363981be6c06b2c586d5b428cce957d6fcd3debc130210dfcf7b73ba269419e1ed47b413ee87104f442fc2abceefbb0f6a21fe676a2c8509d9c0c0ed615ee8f37e040e9676bbefe24ec5b1cdf49d1e8f7b55ba18dd8d6567f3c571e944df77c9b132b378074390a9557c7f8c3374eb22b2510f6e4bf726dbdb63d1166f1301fb)
(br 121
(pk 7 26 0x96e680866af4b928ce6f77cae4304cd4b6e69b659e9e52e4581e43ad4cf0af0a0a03b7472b5bd789f63cb52bc1f780f14e6a59e514daa4af96724a0293a95451a9baae1da0cde077b4976a977890b1f36bebf8ef6f375f4ee04fd5eddf813ef6fc309e45bb48dce65147d2ee1995cdeaf1362c2af477c609abd6a3d2b)
(pk 9 26 0x3bef3ebc19a01c3ea660a90b16356881c4b0aacabc4ce6da87e6fc4edfbc87c56c39df7342725d7bfabe779fd747f6f934032741fe8a0d5e57808da27642f936978c035f009beb777d4e2460985f594503854b77fe90c233ed5dd1dce2df8b676bda7dc182f9b4ff6e592b8c35e16dbd063f8d81dede71fc59ec9018e2df2afd7a3c7ebd28b33749b5f4de9617c776fc0ef6cd70b60215f71cd309b54ba56e72db49d47c6afa7d3710eb510e429530928d1efdb1a24268daa4e8ee2625198ef386b68facc29be5d09a4e92f9e74c5174264afbf7379f80b7dec73f7dba1048767a795792bbef736a4e9be5964acf13be54baaf7f1c92a5ae3bdd6737cfd5e137dfa8339fe3c7749d1a2139b954515a59755ef7df82120d0bc27e617d876724aef96afe092c85b3fe92be4e91f669e42d8ba7fee0b673f76da3e96b52b5797))))
(br 121
(br 191
(pk 8 20 0xd172b9b2cdc13430de0c5b9bb29061dba89381da5dca8513fa4b0b64385ef92d0a272dd2c378f6d30ddf7d3e6da217e6275e77d28af392b90e8328e157533cda2d3749bf9f5f35d526f687495df6395872bf86c94ae139624ee69462b21c081c6bde4e5b64f846b74199526c3929b4560237348efabdc26e9cd1f7fbfc2b34609a1b9aba9fc8f6fb71fc6c0e935fe13bbe1de7)
(br 125
(pk 6 26 0x10a9679450d808663d8a9709fe09789950b36929e4048be684fa219f6e053ca2a8cfe5befc1a89c981e737192f0e0192ef8eee5)
(br 196
(pk 9 27 0xacb16bcd054b88095eff057efafe7015effa4bba97fa4f3e4271ce153790e264a8f65c935a99e09f7848eef79f396db0ba3e51874af3cbda779c4131d2bc660922c86830ecefb5e707c5d6299e62750b5eb7e5a19bda29f19f3794b2196bde7f22f881521be86c16144be72b07921fbc67328986c05ed36b7ee9c3b1debfccf13b515e384bfd3945134b877f5264ab395f9ae70ccb55a098e9cd7f16bdfb65a8d82604136d32814bab9a3d42c80c3a139610dfeff3bc4e09e1cbfcae3c63830384e2d82a1b6da4b0e93348f031351185be432702c267ce3d849f04fec0ee879c45fb4136ee0b9587643b93ba741808ffbf0b636932bcd285300c430cd8065b6961b1616fbd35c363163392051b44396944999e0226dd15e4b2dfc24eef850661e898b6ef25d792fe6024bcdb5b7)
(pk 8 20 0xcc19bc8e84d2586092ce72a9cb884ccf0486c49c860299e3daf63f7cbff9c5aa286b504bda95029e40a9fc0af68269fefbf21e7bea70d93e09291ef7c26c7618ce0592ff6bcefa5d44092d3c93eaf09ad479fb7d021e84cb47e92c3807f7df996da61a4b3fbcbfc132b96b6dce973176a43f79ce138cd8305b419df7e6bfbcbfd0dce6905bfa39b502a3e517cc1dcf7da5af283daf349deef987f60c130550e77fa9df5702a5733a2bf7dfc0a8dc286a4b0748b8fe565))))
(br 123
(pk 0 0 0x0)
(br 117
(pk 4 8 0x5a8e92beb44e549a9c6919c3b)
(br 116
(br 191
(pk 7 23 0x3da48c4c94de5c49f594b19ca71df1a64c865c495654cca71fe0ff099712cc992fcc4394eb9e2eab9ed1b72704f7e8a7b927d23779e3484c42fb025b928090c276febe25bda8baf3bedfc28059315b9ae71bbe92884368aaf9715e974598d646d1493026f07)
(pk 9 25 0x13e7bdae5d17c7a3f7384c5ae1d5c41b6dc78ebd20bf2a47b75f42e3df3d7955b2eabe8505259df09fba164e8efd79750a1372377c390a69214ded453bb4f9d9cff96a3950aaf43866db27d6761c05fdce92511b9eeaf6dace7fc6e85efba7da3f92ddd7387a9f05af4138f9ee0a74ea564031e5104f9405fa1a4755f4bbd47f5d174dd6b2677cba4d099f526f6944861325b77dc6e26c4d2aaf3e8bfd3bf12cfedf84e6e26c4c09cb033b75d09caeaf3cac82a9711f2c154befe4cfe01d17f649e3e92dd64a28a132bf38871bedd2758cfe03f312fa5f33f9d3bf039cd131d2debe1ba515cf5df9eb26af9fdc2524a3fba79fdc02a2e14428133db3742747cb4fc4d5e5bae92e566d9b8d3f49619b9c127957974a49b0e9bf34ad9ebcd36e5bdcadd79cd16a5af95b13a4c539ee86c4bcf5d436a6667876972b90e4bdb9894aba2ec97f096d71a58e13c65b9dd47a589abce7b29d609a90d9fc130cc3643fb8bb264b0dbdf7ef69261c79e4826ad9756edb25c99f77eafe68878c1a4e1981e9b5d1))
(pk 8 28 0x1cd12b9bf3f685f5d4bbbef268fd817ebe975e4f90eb225c2b1b68dbbf41a4c7efe57a96384c3bff5c2348ca3a978572975343fdb9cd05b68e2c8b1d729fc0a593fa5945160c870a09f7df427253710bcd0e84e4ae577c2727422a7644e8d2e685fb72cc78fd8c3a3b81c16df6c6fe1d592ba5c7749daf419bc2709b1f9ce50ccba13022e958fe3fabf9195e6d523699c3a30958567e57cba99b7eef87d521daf2464392e2609854fa41bf8fe142d81f7)))))))))
(br 159
(br 137
(br 153
(pk 7 18 0xb3156bb1651390b6b56fe58b84c3a0ec1619f45f07616731f7ba17a6415714f452cb599a0c3f8ab24f3998496af544b0fe9ad3f5b6173ec58af50dbec15229682ae661735bf0ba51cdcd39ab4ff84e51906d29639ddb6db437e5a87f5cd09e3cfa8f7766c3f45aa61aa9c417f7c65339d3773b4a2217d8b68f23f65f4de73308827f066d37e83f797)
(br 167
(pk 8 25 0xb217dcc4f1b13e9ae68c4bc5bbf2a811fd07479f534f22e5705e5c27c11865c5e6fd6a2eeeebd8a05e2aecdf41915048b766d37c5e9e01d069e9f39b1e579ff0d93ec737cae7363c8f820a88c4d61962d37d047420d34b535dcddd4789e3a39a4f5ae53fd21a7c2eafa6279660d8b20c5f02ff41280deadf97659ddd4fc67689e5e17b69854caea2454b0beb26eaa95c2309a5d8e4b17388fb4dbd564f22e05d0e3d0b0498c752e512bd6c9b317d0bee439fb2a9be3d27d36038b846517a93358886de974539fa21da8078a26fd831cdc663bf2a8e9142eaf15868a9cc2e791ead5f6dfa0d7acccdd288d55b3fe070558d36391d5a44c586d969a573b45c4bd0b47a5cc26faeaad85f062da6aff7)
(br 174
(pk 8 27 0x1189659e46df0be5d607c8753928ce83599c8df574db97950e0ef3db6d1167335cb5b049e44cd7557cfa0a3ed6d7621c3b11b101d3caaae598992cc5c87a438be0be5d88cbf73043a1a5fd0be5f98e33bae6a5171155d8c0f9b5f4e67217d06b31d05e5c39e6981aeae5278714339ab44f052fc03fdee8f6ad0b8fd8ddd5710c4c95064417dcd27aec6db1613842fa5c6ce6720fc870db45eaf697e389cd56d8b8632cf2731e31fa572d297736a3c3a96f5c639b5b0993cdf226034a83822aad6185c0edf88339aa4a7eaf9e781c2e1c74486573cf6885c5b4b8c116f8fe09a26530337ded7cc5b4179ebaf344bee25db1cc34a53037b9c84e576da7d3)
(pk 8 27 0x2cb5071af58e628f842e47a2283ee6a3ef69cb09366364b355ea775164be520c0b2d17c83570e7064b5ac33687451179be0721888953ca31879a111b186f7ebc536224f3981c3882d064f90ef68f43b8b8c2ff725f4e23c87f18bd1f02a5b6dd39cd513e38be6459c9cae69b4835efd22c3b8a2f9cd12ed93e5567ba77b5c8c611d9c81c58507a2c062f6d8f43b2d7b62bde99ed01f1bf508abbc9165c5a0f9a9d686ca333d361de31ccb422a2f3db6ccd1f0ed8abee9de4e47e32d520d6784c6ae094b86dc7ee20e35997f63eeaa5deae9c428accd2c5dbf))))
(br 112
(br 174
(br 136
(pk 8 26 0x775ed3cacb0cc48e3dab5569b23d7c7926d6a68e7691ce3ce16d2bf151cd36e68e9cd8a3dadae68bac16585f9752c9b3613a2e95ff5374abc2b4efc1ad12ea2875ea3b23df5555f3526c095a56955b5157095f06cdb992e29f554e7bf13474cece6cb623cbeab62692c17919cc97bf5913588746f8bb9ea79ee88e34f521ecf6c797098b7e8aba2abd66c73624dc51dfb9f586b4abe0ea683588b4731a0df5aa0d0eaa9c4968f8e29ad3da64e3c82df42ee4bc70ed1feec33dcdd2ed7c0031a3a63d5077ea4b2d10da4f4170164b4322b270ecf5cd0d6a875ed0f46b7e776ac3d6d3f18a59eb559dc107953b843b2a9e52e6c398275e568b45dc79776cdfc3bb6607d56e6bfb1d65c8d87ccf1ab0cda68e3c3b4bf51b6875f9347b1f2a800d89743b4b13)
(br 141
(pk 6 22 0x6c748e8a8168f8b64f7d13d4cf48f9b0d6d229875dfaa7ac7e32b64f73299097e05b1b8f1184de1f23f850b3f2fce695073bb85c0e210ecb386c9c894f6f220e9ad)
(pk 9 30 0xd17f599c4949a634f3131c463fda5ee167f9775fc8b60327602eea7d1774949ec49bf53db4f81185ddfdc862775be05bf83e02c6f8bb84ea64f16d8c1c23ee688ddd7f63b197ef531fdfda77455a3c2427db04ea0c7a72c6fa35676373cef7d1aad2717bcd915c8cba72834b4d5a636d9f80eb336c9f41bba635a3fa634e4601f6f84e3893eeebfbd4a74d88b07439ee36a68076d62432556c63177ef39b80c1b75419066fd33dd4f6d1c7213fb7a27af0bba351e8d85d609eb62d558f80fca0754ec55f3ba43b6d75fc23eafbcbfcb0771c6a0435d799b23dcc68870d4706dbe25aa81f396d9be350df7f1b0d43a55b424b07af476d1455b8a5dceebd8ea057b4df3db5b72bf869cd7a33ab429eaca9375f72363fa92c23cbb37668ab1fe46f57d23fb8b944a84643cdd58877acb10e4fb7dfc638f690ababcd2e929ed1f63bbe6fb3c4b2d9b3d05ba27b39b1c363d9b0ec2ee8cb552390c37cb5df6dabe27cdb6fbeb16ab57c3bdd7f1ea9cbf2787b7f4a4dde88f84af58e308fa9da354e46b49e1aaf98e118d9291eea01b439bba5569f76fe3cfc53929ec9ebd7b46a6e9cb940a3d3dd887a34233dcfcafada63f9753aa9d98b8731713)))
(br 182
(pk 9 33 0x1cf384827b9284ff320e1a3c1e4d43a546ffe442634f63842f993d868e7d5d65e3dad7d10f47cc0b438f51f795aedf885e2735ee7f84703bdd0e73e842f63f4e39b041efba3869fce764074f86559d1ab080dcd6edb18d47445f4cb7108fdbf537e5b672c71dc9f6621df945250fe4d53774bfe64582f9b39cdbca64f269bdcd3eb923f7c51095e7331337e5edb3a2a951cecbf98c2a35117cd3f3a223f67723945bdb1e477591ea54ab1cbce46b3ba87b3f891a3f67070f6f2f768db98c68f64a9b471d3b19bd668f90e133db478daa231b70541fe95ecc6471a28e8f74bf167f9a6806dbd9ded8da296c73757539a0e47ef0e4e6e687f93edbb3b448e8aba934bf13826fe5664fbfe72ced1f2fdbe5bb289447e5b1c7a6752ac6b5cabeef663d13de28970cdf2fccae5269867fb71ec69e7846ee4a25656e4727d668a6f9949bdf00b7f0d57df323936987fd444cd1494e4b3f35a2652ce9aea32db98c693ee50991eacfaa62ce9a52cc9eefc50397f0568db511685c4bc3fddd56c0e13bfd9cb2e60d8cd1ccd09b7a259c9401bbe4d27cef93ea704859352cc496ff6e31d3ab5e8071a8e69)
(br 198
(br 110
(pk 8 26 0x9358870d7ab0876bf3da3635337c3610e6babc21dbf91caa9a1d2af7c23e0f9754d1e477d09b1b9b10d65a1d16b10ec9bed9531e38b658b757d66f6c347c952f0da9f78873bc131f33d87cab36fe35b98fec4daa6fa4737c5a9ad11cf1c9e7778f7b0ec4defb91ac96ab179be3dfbf09f89401ed2538d0bba138e276aeab721c1504497a9ad02ad61761fb5565bcb2ac7647348517b87681f7b57cdf1c5fcb5f45150380e754386cc7211cf7d2bf30fd5677)
(pk 9 31 0x30cc439bc83de3ee0916abe3459e331fbd33ced58c43407c68e7d72559f8aaf21d37536fa7304f126de4129682d623ef662674345d1d1b4f69b5e752a74ed18f99d1dc7af63fdb9944a35863da686f74ef68faccd9ed59e15a167ed7952700791f36fb42ef2f139bf9343a1fd68d6b26c1a17792d0a89170939a29bef613709b47a35618b5890c9e3da6a9874777218e5bd86b0d4cc5bade2731d9ee1a4b635336d47cca8e1ad35ee9bc708f3349de4df53f6ad0efe743b0768e631e5fe298cf496362d59e13918c9fed05dbc3b5998e9acb1dddc77be0d5ba3e3b8da8e45727e39a03d66daefa558eb5ddc861deca598f84b3a63276f0e697d7767f90eb53713ae103e6d4b77703c753b5e4b73f293fcc0e2f34e098b076723d1dca2303b725f35ec3b89c59ad63a734fd86d11ac273891c347691d28b698feca1f9ac96ffdd26f1c1a2647c3b06ac8432892fb703b449cd99ad73fba76384205537ed625b6f3ab339b0f9c967849b7f084df6d2ca39674c6dfcad1e52a36d1ef))
(pk 9 29 0xa721a8f8fd1533536aaad84e7b57c97e64dc7aea34b184ff78a8fad16848b35b4c328dff997f271f7df1cef4b0d1fb1a38b43491f27cdeb41f19e347ea60e7d0c4ccd5a724bf33daf6e7402a5a6dea4f1ffbb596e3a4ff4ef5ac6e84359d83e4f86c59d683a987ed6b2b30b4df3347e07603391a5160b12fbd14e67be33dd358e721a17d335f7c2df70eb183636ac2f7771fdadee4a11bba1390c1510d58db8ce468e62c716a69ea2d6d56d4edc262deac8ea67e2d10fc213ef393ba1d12cc0e7f2f6db5b9aad82af777426ef3e9798b452abd1dc8e96c736c4cc69054ffb44f7055adcd4d7328bd4d2aeead1f81defe61d7a736fbe688ecb30b5bbb93f7c8b1b40a1d3957d1f72727b1d9db7da23f859d37bb9a12af77cb9e438db6eb42f1b095aa72ffc2d12983a5bd9c27e08fa6eabdd4decbafe3b9366925b689a7ed7eddf803fed10aad36e12bfea7b70fbfb1d2c9a039f8166ee4facddf170bd8cd6070ec1))))
(br 102
(br 125
(br 106
(br 222
(pk 8 29 0x6a283e1129b1d5f47d8d6941453581d0f99c1acec5dca22be0b665981fe51f33e7ddb308c0e4dc4d9c451f635a49a1197eef8e234974266fb9a435b9ac48df3a661be48ddf4eb2a918eb1ac76d986dd9df41d58eed31bf6e28fbd9d81cd68ae69457a8faa9f9f95b9baa6672d59e4d72c76867779aff28e186bd2a5d8d145be7b23897de41c953f01f54224773035c67af2dea9e557067b4a36628cba38a3e7b26b947edf247eac50dac5ad4e029650fbbc07bb2dc89775621d1cd63f9b01b4cc26fb15e9ba55f2ac945365d4a27e55824765)
(br 230
(pk 8 29 0x7977e4f640326bed561bac6dd8e3f25ccd5e96ea28fa16c6af8f24d4ba555f25cffbcd602c50f6afa165126b1111fd33186a533b778e94c6d8d519ba11b708f4eafaad158e1e9f87361ef47cce7740e53aed152e6760909a5d2d89ba26f793e0521db40d2699c7e1327d4cc8747d14398d4547c9f21c0a48d7b549601ece13579be24659dba3483ceccee29ad76ef533e52ed0655ef416307489ac05479b0e6345b47dd0ba70df4f3b3c8841b2243fd1af4a2219f961c6539765)
(pk 8 20 0xada3791bbcf566677daf99bafce8d21e8691ea51f909de0e8d9709e42221d066bc0d55224699b3918d24ab335a3e514dfd8611d2891f59b1555b8fd940e87ff6ca2244bb0995f62e7a5cfbf3a8b669b1da074530a6d2eeee674c9dbf3b2dd5e0e92add55dd8a0728899e75f6453086f2336a6cca8e7e41bed3da67fb98fd95c8cee97e1febb1120894f853dba1cef1fcd83aa76411221c7b363491c7e1a0e21ded2fe28214a4505779b554bf32868feccbd3287f90e533b719d23cd843b9946ec07bb4439e8875987537148a32ace9bbcff8cb6ebd26fe4b706b99d6665089777e615f376707527195144c39e1cfb763abebd42cc4424a535b9b5a34daf59d03cbc18da03a8d06e69c8fbc6399b94b7339072eb32535cb)))
(br 124
(pk 7 28 0x4763814e49a06707961339d603676952dd852ea6f122368c797b73f147f6af92e97308847ae50387a2183454bc3383c974325c7b8e17a0cc76c0bb3845be117b147e74615d08a3845ce92ff64b984d41dd4486752e6d257297884c4c26f96ea66a4323be645e76219b46a5ba7aad99accba4a616db746914ced5e62fb4b9743a6edbcd9364197d9)
(br 187
(pk 8 31 0x17407a5cfde2ef3993ebd16e7e7a538624d578d6145134c710b978abdac276344c538269a0dab6639a7e2109d5f47a0db61dab0fcd72c5d85e9ac75785ec273f6891b164f90e515eb3b07c4fd68421eecc20b08799a5bfc9541a7eab3cb7ca29552814355bc79cb2cbd43a9c3a2296c1b06439457a976612316c4c8f5eacc3a62eef2e4462315ed5df94c26ca30a298cd834956103c1a4fd360335a2a38262f5516ec8fb4733b238c25b0b11478df6eeef118deb1d5f3698ea957ca6518cda5d649b6ec1)
(pk 9 39 0x1cd3f2fb1a43231eabc48ccb4ca21ec521d3696b259a8edb098d48f084213d3f299a83f21b263cb119725f7e14e0f529f94536af11a5b7e476b1df5321975dd3cfaf1a74a9608f95be58e191997dac591c368f5e74bab4b7e515efb4c65c6a1c88cc4ba4727736137799c4d0d3177f27077c88d5b9448735843158e9b5796cca33a5b7eb229d9d1f219842727c955e967defd2f8d7b651fc87fddc42bd01f9b39d2cd6eec5ab427933a7e71c8711997dae4e3599a184bb1a77b1793b27c8707c07c4c3390ef6aeb1871c1b660d2ceceddc6b9b5785f2cca1ea3884fbb2236fc6ae4ff36302db11128dca3388d2dc9d8e089725c8421d9b9ad65b29fdb7e21d1c6b6f9679380fdd8cf4cc2afb50514b3a64f9855eef6fcca41b20533b1a4721c42234596e2f25e9c1964df86a3cdaef7297af4233633ea8225f35d9d85f4c47a3e30689906478272908a79617bbb9375e639e8860f906b34cf6b0a0cb9bf450eaa8c66cb73f6b07))))
(br 153
(pk 8 22 0x98d2dca29b7bbba7e0fd6a55d43663a5ab6ba9451f12ede4b37ddb9a47593f39e2cb739a0c953cf75d49eb7db12d69b49ed61d0356d50356e30fc8e96130d875554dedc311ddd1c55b029c90f92aeded57a58fb1efdb2830ec11b611dd93f94639faabec56fc02a573416f9a729e473fe7325db91e710e9df130d7cc5bf7566bb452083dea79aab316c0a1d3172c34ddfda3d84c2a0d732388cc339734c23891ce612fdbf609b93980f3d0db713c741db340d11b0cc356ce22a50e86acddd044cb7dc19664fdf95580d878cb7055752de0dcd13b4a47391a6c1525554ba7ca61a35b311e283aa2b4fb3eb902abc94518d4b2d23b791)
(br 167
(pk 9 31 0x6db9af774e07b3327e6cc554866f32814df638b417f35ee4f83cb3931a380f04f78f09f8def750a3c6fca5c0a389bd54f611bde99ed0b69d974e36b0aaacdf9329c8158efa9737a692e3656c56febddb801c9fc6b44fa7677a8019ba1b7d4b92e4b91d8bcf3d54c153d9bab403f6d6607fb8e23cb391a6b3de29652e03fdd67bf1691d2c4d67846adb1cd69732814e56efaab8603c7a6f398d5ea132be58e7cd08ee6b15a315f9f66c9673de03c6a9b259ea99858b22d2a736030e468fa323c6ad727418366686f1ae43d67714056b790238a3902877ec10bcb516a87930bbc71735cc6a4da3e305b4ce6165dc782a3380f67398df6e378d93696c24bfc88f8c737e60cd6239c9bc0ac7140ddd9bbd982c966f259ebece41feeeace6b7d83c13b305f4c692c7a0e830277627c503a7cfb13ee6a86296fb53b1d9d9cc1511c6a5d36aab3455a0d23bbf1b3a3e91683b3df91)
(br 181
(br 62
(pk 8 25 0xa6d57c87d1eb45e625d82b8f6e8f92a21fdc6eec24f08d54ef21f55bb253f186592b048323fde4b6eb9afa1aaa447313d8718bb5b4c2e7bcfa6828fb9a47178eb64439cc8b4b6368d65f9c06014de4f22c65dfb9762844eeede1a8cd6379eb217fd8d8eea7aab1c4cd9dacd59d4c3639e6eef9a0f272d25914e80c9e2666f1a5ddd4cece11880ddd4b7fc458891c41fa1c369545413bb910de4e7d379d4ba77707c8f0ffcecb38deb426af593ba34ffb123ab9a73a45b0887bb0739a7438de786c1ade2fb311dea117a8850e339bbefcb2f981c876b)
(pk 8 22 0x1640eef1fb6c4ccff8c7ef4c629a1b1862a3ec7390c3de779fdb86763df89a8fa59ca3e5c53efaa4b6b1bd8c3f9704aaa66e98e6929c8e19b3e48067d3d71c80d4d0baf31fdc4dc6af92a58d14e9b2547cc52d8c03e761a0daa8f81e7776f252222fb815ef3bedc0aaa77fd2512fbcc2a21c5f58e4adb1ab42d1aca2888d988ab4c259fd9be98b58d2e09ade719b5ed07ef63becefe9cc7bf1cc68341e636139b2e1691197186d316bcf77d983445c8e5bcaaa65ab4ed9f4c7b662a20d77b6d1cafb1c451f7347a627daa6108cddb9064afab76d974db14b3556b2a8958c109))
(br 96
(pk 0 0 0x0)
(br 110
(pk 3 4 0x7dbe9ac4203d9)
(br 202
(pk 9 24 0x110bc37edc69286c17b086ca26f911d4b63783865fbed25c1185e7e33ec768dd31ee13b146564e730211ab328a2b3b4ab0de797b9068885ede0b24484a342aaf390d99e7d37c610721abc9f392209f9e2da6617b299db91c119f4c099786e6c22535b1413478347245be955325f77666615ea0a2b783e0c46fda592c4f94eaf6f80e353645a6b4ca16914aa28466f82728b11d64435ee6fb18f69103c1d4ce40717bba82ccd5b6f4513e960cfa39a838f53853ad4b43e1a67835c994a6945e8e1cc56b06f4709cfc2663da55f0ea3e3480d5a94caaa7fc36c7c66331f731bdf0c11c467e0e29c372c72474bef29929c91c0e31fdec8d26537a895edb3084ddf3611cfd2ededcf237c69cd8e8f5505b09ad266551fed90ded09cbb18716473909ded21d78deaaf716ded09eeae69286c3cb7d34511584ca1b533c637d9a6834b72f59a9bcf619ca6dcd47d150794f76b6d)
(pk 7 18 0x3ec685f2c881c684a24757d4e11c626b280e2f6d9958e6f8b9f4d68b45aa75553b72dd4f0198c17b0f7cd9ca1c4bc26512eab64a73778549eca3882a9b02c87038d56e473972be9bc02913282b2e09f5ac7261fd21dddcc26d57c3adb0540a6f2ec5))))))))
(br 87
(br 174
(br 141
(pk 7 24 0x5e9f96af5c22dcb4d9e5750e7d3b59cdb7311ae545c3fa63139a0922c75a4f2732fd4cb5c82295363381cc46f2e1b928b7ba6d2fd552edb051cb083f1d2102e3cd561b9a43a5c6393125630d81f4b572aa987e42c70663470f41d99eaa7903acc9f8d06d1a5ce4c4dd08d7a73fa0baa597de74c67af533ba2e93b852d6ee508d76729765)
(br 197
(pk 9 26 0x5c6be559974e5062e92737cc2b44dd11a0d346b68e3456e35ec2669409c692a1b9a0d77507d6e9e2691e288fbf13c3557198ca306d293ddfa6636227894df26128d772e9aa6c65f9b81739a6e5faadf9d179e5bd6c8e65255d486e559aa7693e84fe3f29eda2dfaf4951f4523ec47e2772c625adfa29ca692eca0dab8ea47118fa7108d146ff74272513decc2c6475304ef9ab65d64f4d86df95d97ec4fbdf0356a6897f44f846b2eebda7e7977c36ad06d6d349b0bb16bf713c794b9c86bddec17fa4ec79ba85aef2970d7cdec79fa4def96b1f37922b591f1193b5d49f0cd13e7b8a935dc9c4e00359afc7296fcaeadf37f761cf01fc64fd33194e0bcbef9150d1bbc57a827564c203ebaab6b43396917b5c8acb80fabb9bead8d2f9e880f9f34bbfee86fbbac69b7b449cbae693c5cb35fbcf05f44235d9d439e454b7ba1d16c53bb1f12f0aee0c1cfc69b657f)
(br 140
(pk 4 13 0x2a9fc0a9b0e98af51f395ba58fc6e47)
(br 183
(pk 6 24 0x19f267ce7ccbe6981e89cd1f0a257539a6e2d88ce475b2e8bb6e2e9331a4267ca4f1f36b11ef9a2e4ef88b6b27aea13a184f4fdd800cba26607c5b4a319330883addecb71183)
(br 120
(pk 8 24 0x111365f1d40a45065fbba4aa7108c59e5d8b906a6b8182306c07661fdc99e21594196895865c1d55b5397ee4eee95bd1534bb85dbe5bb12f619e471895dd09cdf431be251335ba1fdc7f2585edc3d3f4baea4ecc2a634f710f6e8e1e5694eec273d89dd6dcae6a9cb79b222d1d0a7537354bb351ff8402b997175221723a5344df21b3c8f908267895dbcf21cb3be277ddb311c7b17f70145b6e960bbf91f972ed282fee5ba39f8a70647c7691be774dfd129a51cdcd1338305fdc236e555b8d1896f061aafa68c494356ebb534313dc9ceed6cdf5d7be4185f180fa9a3923)
(br 204
(pk 9 29 0x8e5d14fcd56c00694eea1bcf10d3c8a6b7f688448e173d68d1502b843d7e7e9a703c6af5058848b6e05d1dc24d64e7f07964e2e6b11971acffbf1764480c8b10b7e4d5b82e6ee53e395dc0c715d4ab6e3a89e86f3cfe4707c1b88aed29bf96079d39a95535f4e439bffa86f6e21f681390a59e4e4177f1a1d6cc4711833843896e3754f2c0a472b71f1e4840e2462ef986bf20bd98371d07ee0ba588adc6eb58febab35d8d207c34ab4fab63dab69a1ec27964fab697ee8ba8e001d6d0c03a9f949e7b5bf3f889ac0b5f8444d7b839b08400317074bedf8ad83a388fe79e7cbb88e4cce6bbabb37cf6fe0d251e9e53c3d23be86ae87beb8c5c0d7656cbb3c838273eb988fb4f696c17d13a76880191ddd16c4493d4e16dc89e0f80e3f8893d579a72348b6bb03e48c3bad6a72381f7b0feee82ded11f181f8a3da7b53fa301717f208dbe203344a6af4267dd258307a42728b2e359cd9ad)
(pk 9 28 0xadbfb94e2a712353339a04edf11b958e34aec53d6c969b35f7c234d3e77cdf9ae02afc7b4714ef6a50dae553a689a7bafe0c39d31c8f0dfc8eb3f9129bf661cbf87c8d564949bfa4736cb8444da67b2ea0c97cd4bdb8716ffd27c8bdb4d36ef90d1f3139b2cba7b52816eea9af9866437b989769427473e76609c26e8975676916c919edf3cba84ebb21853fd7e5e792acce35b1694ef64b18425f220f1555769777e5665d21fd3a8f6a54f25f2984e6f985a296dc536aefed04ef98b63af35df7f638943fbe9c65bbe11477b45c475f85adf96600e994e298fee9b11d7f078c22f74bbaf5f312311f7e5d62dbda02bf8275300347f18ff2e1fb198c9190c848fbdd6badc457b2c97660695b9fd4d6803adb4916fce699d4e6787645b34557ad448918ff2f2f8b4a38998b699ed2e68c7d7b0659a514e37ba29b7c8ffb5dd7346c4a4737)))))))
(br 182
(br 54
(pk 7 18 0x628fad768aabecb4f2b57a25ab0494eabc5145b1f07654e644515b91fbe0e9bc5b4c68f64d3992af4a32cf564aa29be47e68b5886ea2e45b910eaaefc2ac6ad53f72a94c8fbf2fb7b5ae654a8f7c2ba9beb443a5889a4226e6f7f23e073edfc4da62f7e58e3709d9)
(br 110
(pk 7 20 0x169c386d1038866fbbaec1d7d3932a2a5e1c28aab6737f69f46457ddf6133ec6ef9a163f3170b75e31ec2737cb45f6bb1c5aa6b74d889a3735e8372f119737c7305d984d97599cadcc5ee9605b1df58df65ee7f996a897cff638a10969ce542f7ba38f63755b1cc4e68a7da6474b1cfdcf7c64d09d9)
(br 62
(pk 8 25 0x476322bf8f2269ec4f6f179971ace99f5c9f67f572ad59ee2cbfb4e28915ffba59c1c9f3bada21e1b46fee698a99be4fb448e05552bbc95b6f01e69167c63997df2fc7bd94d2aacd9568f662abc713c2f13d87d6ad770aecfce88de4cc5a51438a707c6572fcb3eee7304b33c93c4d6f53238d2efaace6dc2de668ceba9fc9f598f612b55f394b16ab9ba47708b6c8f60e4bfa23441623f593bbe8ad75da6c8e6e135f61a7f47de272875503c7f5b98aa87fbf2a65e73035bc0f5a9577c455afb4f8b4ceab16bbe19aac877cde06b3b3fd19a6eef13c8f6de39fb456cd6b95784079ec67bb01e33ab91)
(pk 8 28 0x8aefa5dbc82279fabe65972f666c7369e52c860963372083d1f0fd5ce6b5c97e10dd1c37b255a9befb8dee4725baae5c686f72b28f814daab734e6b5dc257314b637f0da3d7b37ce4b36239573dae63563a5b330fef26d8f8ca9a473dec98f848f8f4e52ec72398b850e59c1134c5bc6d81d64fe334adc095b91cfeb21d708d069fdee7e6347c72a6fe4f90ed159457badc8f56b4391a3fed5511f33bf88949cf2a662466521d6988dc635a2d1a8a915f3c22decdf33d4c45e06aa33b714546eff6625e8dc812d1b9a82faf757c6e1bbbe6d57c6a3d73718e4662fa65953f168e83473e5cfb9d9c8d1c6fedee11b44fe10e9e52e518f59fe5ad15701d4d2e4d18d37be471fc7eda5537299fc6d916875e7b440e6f4b7d5511cdccaf7bdfb))))
(br 110
(br 125
(pk 7 28 0xf65582bda275dbe6b5dc2617dbf9758e99a558f86dd14d14cbebe3ddb8fc5535b96225dc2c79b1cd5f3a391cb5a7c08d8a182f3d89b4d8755285e39b90ec88aad6bd0da3e7fd7528adc7e2211f9898c4fe0e06de13f3ed8d557ca16232c1a76122216f909cdf03b1f19f347)
(pk 9 27 0x1fddd03816fe1d92e2e74e67b3369c3f96d0e4d08c56380b4f024440e4da603d91691fdcb3ea70a5c8e656d23e26f62d38459cc7d1fa5a4547613eb984a12c4478fbd90cfacb8c3ee37b112d61cb16bd42e36e31f569ad1f6385cc4169b268daca434b0991c44fc65391d3dc3fe126feb1c9a22fdc60bcb1a772bd21995875417024dafe6109819b54229a1a774ed15d5eaaafe1363b0cc5c874df3287f09309beba98b1c2fb6179b48bb27d11964327c8e6939a625adb3988b8d1d64adfb89ee43a39aa7cc3a9b553776512ba9be6259c14dab2fe34ef55db189830e347184e2734b85d65b6aa728642d97be09e2664729d4dec0ec31856913efb9952cdb6e1691f1cad69d8626fdbf45b763db29f4d27deebf90d8e066cb5b967186b5c911ee2a2d470277688f7c04b90ec3a05329847b8fb95750035321b1c8eb7db194735a38874e6a547d5486ccc8ec77ba5e311faa9b63b208a7aab6dcd13ab))
(br 70
(br 198
(br 125
(pk 7 28 0x2e399b7f37cdaa64d2acfcc21ec5591cf3136bce8fd1503ac934bc0a4f18b7f448a0f068f7ec1a26b5c6dd33fa506929a8f7c233cf32ca78e0993c9536861c97aaca308c0ec3308ea4384c7212d11ef9a430f53c9b4d29a51a9cdac316f0ec114cfe2e82531dc60bdc956d12c73f6321b2885c105c1e32e377774e2f5947)
(pk 9 26 0x2d1ec5edb21887151cdba6536b1158487599c4fe137e6791e6ea35099838763d1fc6d4cd7cd11c9a69398d17f63994861b8f87933b2df45fe85cd613b1d368f98d94861ad123b85dddd38761fe2b0848793999e1759048d16bfcb82f4a9b434bcbfb9318a75a4f254d85c745a7f5aed119d147af763a5d4c8eb2171fb114c687ff4c52cca72518938d24345734db6e2d3f83356479a60275e62a5cc43cbfb9399ee1a7f6d0f236dc5a7ede239f4de0b8dcec478ab233a23c539a9a574492a7a0d1d7771b5ba4b512b66f8f48e952685dc82fb38d8fe3d9726c47c6c41739317344c4f4306b2adfbe1851400ca27cce2d11f9942e0936e33e68e329a4dd47d6e3c8ea5ce5370461e33f814ca435d494d663610eadc3564275331a6ca2afbdc8735add1f37447d9495fc8f86add0659372e3fe1ad25b9a2d650290e4a7769967d11d4e6a18ff64fa8e631a5b899f83ff4eb4874137a5b9ab))
(pk 8 24 0x7340eb476d91be08871759969599b5cd1b90e731a3c79fe68cce67949da2a61b1b6c82f07da1d9059403dfdc9692881c4c5a72b3571b663a67296637f2783e68b6dcd769943b5986bed4d8a7f32cef64f7b46a8fadcbc2623ab8eea9bdb9a4f09915fcde0b0d2dc87ee4b72453547cfa8e29e983e77c337358e59ca72e92bdb854fda45790fcf683e13ab15c3f8b66655a3c8e45f4d5639db7351f1b114fff41c71d337aac4745ac95f939b63f368151f2b98d891c3f65039c87537048a4703b07e99b88b1166ed64d95c34def79761))
(br 94
(br 198
(br 125
(pk 7 27 0x948299b2cceea814072f3749a1139a6763b28e2e1822977ca52181e3d5aed120065d6dace6e9881e995494fc8268b9b347297f60ed2cd40288d50384e3abdab757ca5f0845567de37f2aa0cd8c355053fcb8abaa47d8954fd2d94d108a1994dd369371c97b21fcbc2635390be587fc21fe3ac8d39a5513bd121a5b9b14348b2e9b299f755cd4d9fb5895c62f47)
(pk 9 27 0x13a45422db8a6d328b46a5c4b551f31b1790d7da3ca2db8f26ff717456d2fb7b88f31f7f228a72eb32fccc754797f7e52e97c2630dfb392791495fc37cd53639ac0a254b2211d1195bd361ff1a5ee23d089a9cdf7134c7cd47099b7041b53178d088da36dc4f2df6cfed1aa1fc7a126f72f636a5abb8e2e6949d1f0e91f6dbf98a6cc9ec8fe5121aa84a59bd1570a28e7e916e24d632cc86559b37aea8a5bcd07fc6131ed9d8e43db1fec8da3d455658cf2e11a977b99d92c0f8c3575374975147258e59d45514de51846954b9b43a0518a3c1228872cdd0291edc7f65ef8da3f88eda8a69c6af73293437f341111b63e47e5c47954d8e2b73f0e52a1ad123bead379cd253ea3a3f8c6756e338f659c25af231cab28ed5d46c6762a23bf3ee12aeafbcd3281f6e28f98d1cfcf6b9ad616bf8facefb84ec8474bfb359f6366fee8da3fc7c7faa3597ab))
(br 222
(pk 8 28 0xed2ace21337fbbf302728ddbbaad86c266f93fbeaeebb5bbb575257ed4c2243677dbec0677dad5dd35dc87eda3b5e43fcb8f8e4693f827f363373be37ddf272c9bc34df59b12118a24ad9d47b97eed3771d51f1233cad25d0989e6eeea1853aeaad893a3e4efba38bf23ae8994590e2c49ffc77627846224ba6f95c4f7b5771db35c246750eba22ef74ca8e16e8f91d4e63339fc47373196cb0d3be269b07c53cd7072084c767d0e69aea3b7bab4a9c736e431dba24f5771d43b32f34078e5cd22fa67b01bd433fd876675151facbdce6e308beddf2ce795b2c4aad9b319f72ecc5aca1cd33acdea1d8d4f28f9108c523e0a45fa68c54da559fbdc3489fdfc60db2e76319147d6e8a92eceec47e29df72453d1f99d6b1ac0982b27f26f9ac665370f4aeb71b9ad8d151bed)
(pk 9 27 0x466506e365aa6d3974a69ab704f44a23fd6d1f6190ce4ed12194edf2291784b4aeb5c0f5e9bde42d64e19fec36414b370dc696ecf0ceca6bee8f68e1232cf5b1270cd7521bbe0bce795cba9643688d83753b6d3b1bcf6cf238a268aeb7c5b937f4918988e1fc1652ce6ffe47d22d60b1b4377b0d9be5d08a68ff2c6d533f8d0646ae65729a729b288461b5e98a28729dbeb1914b6198f7130f44fa72fe3c9cb7c721ad6025c9df31db82369f835c28b6e1dd8aff1f08a99fc3505f696c66e250df731824e5eeafed2f44dd7c9f9896a095c092217fdbbe1ffd971f4888f2c794b0bd1c6874c42f3f068fedc120d634b6f31fb9f6fe3cc1368ff1f3455f229f184d75239b83812c63f867f69be1a6dcaf863fb0fdc347b70fe95b080fdb56e4ff06dc22f6787e5b2e0bcdfc38cd2ae6ce5f99f475279677f0e38c6ef74b869672d470e234bfe359ff5b9457e396fef9df72b68b71ba789eb77b7ccde55ad91c26e54d3be5181fe8e97c166f7d8461c46c1b7fc516f836dad107bb)))
(br 86
(br 198
(pk 9 28 0xf21bde44cd5a676b6fe2d8584c5a7a3fcb8ddfa11b716c11ef1c094d57cc76d08a3bdcf6acc876187667a3e1757c3ae4e5270d88f9de30fadb79396f47ccebdc0a47d691d2e176247d945a0f5e487079862e1dcb16843a57a71cf1e8fe0f7b57cc063a7b5b5f332f08da6e8747ac757d2e36becb31b2b7315533c9e431a7b4945dd1e8c7e84c8b6dee147ee31be08ceece0a0ffedd128a8f5a32d963ffe4c67f4b288759d8ec7f970768e3f9a2536c997be329bc3fbdd93dab22e7d5d1b73b47d66973f051f6da40a349ed4a4377c9e1abb536889191c2cff9f6acc876891ca4e599d38bb9768e5bc4382f8fba47c1a7b2e77d94e6bbe262d4b7d2ae337bba1fc7cb70523996087e735fec8fe3fe32ea3eb34dd42d2fb7560e7dae9d9d19db30eda25c0c1707c3f8a99478d5b2350760790e65594b03e7a3121fe629989fb3b56855f33cfe17029ca0b780b91c3313fbc817aa120cf398bd5e130ce6bf934de3f23e337)
(pk 9 29 0x1640993cedefa09e53e2b9be1327dc9fba39e598aeb79a7ba194c27f3c8a85cd25d9fc35bc77659b8babb3e62657d114dbcae82e482b3438826fa7ddd3bf64def3c87098dcba37d3c1af98918dcba827909b12571cf21ddd348efdda18df29f9a0f0e4effd20f234b59da3765d07cab06db8dd0594bb177df558dec8e7abb81f3c9cbbae6a38ff9dd4b0d2cf22453b9f9b9390e5da393c3886cdf2394473f45ec1fc1e6367b9186d3e4384cf27b19cd109b190ede1a0e67f868f5df1b8a4e87278b86d86c06e460dbb49f04e00c76b7c13ef910ed67f8c6b9a223ccb3681c7744fdf7cc8603ce6efa938274fb019696fad02eedbb001b13a0d6ee3f2b73b0ce83d2a626f9adf33cb3ccff7d1bc15392cdaae3fbbefa3736828ae675c89639eb4f25eb3aaa821b1b95c2e3f85ced73660b95f44073f868dd8d4d15b3ed037aa55ab4b676f034546757c3a62093694ecbf2b3f69ed7d7923994de3b))
(pk 0 0 0x0)))))))
(br 110
(pk 0 0 0x0)
(br 92
(br 174
(br 38
(pk 9 24 0x1f9877adb9ae833123ac90e1195ce5149e06e79fa398e284cae7789ff57a28c12c4a6bd03d5fa4f5a412c7419e4ae5f929a70cf1916d709917b8ae1fb1fe98c897468612bd3b2454aa0ec301ebe3a95d6e7d22093cc1d1255a47161adc7f54aeafa2966b3cd1534711fdcbf08c119332a839b6ab23d916e4434c55f5913303bbe6cfab7651dfaa0729abc1bb22888ef339de42b3565146e8f9f94de79cc6842c54ddf2fd36790ea75ad2440a4d68923abe2129f790e82638668add747296bfd0d2e9f9e41e5c02be8fcd3c7c8ba24ba39ceb6eb3be265d76c69e09baf510895e55f2bef521ddf5502c12133c8d7bb58358cf71ac6d9a1d537334eebbecf19cf2451b908a763c3186443fb73efb9b6f6374dc351c472eafc8a1c6ddc914364389fbb2eb1b9a2db453c0dbbb5dd281bf49e51a6c232abe84cee9f913bac41abf5e974fb1f03bfabd3ca9b0fdd045f8fcdc046e66e21fba52a9f52bcf2fdef8c1f17)
(br 62
(pk 9 27 0xae31418c51c6e53ef2ae39f629154f7c9baa70d37c264a834db1cae4f227bcb3bc00cef26682f641790348876a61b03e33d10dde98ea2cdfa47baa0ce6538a9b0d81e3393ec8448aaa7e793136e9a0a59bae41aea61b2bfa87101f07689ec6fd311d0db623c197e1c6094fdc4f68a51163a88c72cb763dae834f229d141f5da0d56f712cf336afaac7316dc0777e24073ecdca8dbb7d195f3c8678b750ddfbbf32be072dde556118aba9ca1c038a7b77e63345dcd127b6df35d9c89f6e88b837e40fd35a4bb8fcc4bac27b76dd365bae96a58870701da211974ea631bc51ba7333d369f3e81d2c5fa39f46916d7666ba8f74ce6a522899d3301cce5ae739b075d12fcb5690393edc4a727c5a091c7b25d106468a26e51ee98071a96dfee803170dc7e3157c6be6709f91a9b68e592fbb836b10ecdd8e3f8a1472fe92fd45b1f05e09868f84d8a874109869111f226e9b5ee210d616b)
(br 70
(pk 8 25 0x27a59282fa2473728318bd8c34c62dd238dd826ee1189b55c571bc7c73ea4b2b98fb81fb3e5cbf6661c699cdee07846612d298488f3343bde12e7fdeab049467088c11bbfdc9507e9b662ab5a43ababeb28d6e136fb43b790e99e727357c07623598ca92fddd751c2cf36a54fc5a268467327cdfb984474b572deac358b9cc176e82ef6ab42cc297c6cd12634cef25e6fe87df3a354cd3f1d43acccda0942c85b93c994e661f51a16bd93d75391b7ccf0ec368fa9a0bd4ae3ec517114b43be74075d3cbbcc28fdae458332e3)
(pk 8 26 0x35be9fbba353357a5bb334f8251f05e09e554e4e60ecee99cf24fbe82eb714fcd4f220ecaea7ee17e7fde1a3ef6e6b049e444a30fea9cecd3bab34bf3a8230fc19cfc6d3f6894aa448e131337787edd77c3366685bdcf257c3329f4db1b23a3e9617c60ce2368d90341f029356e3aaed2c6e029556b86f458ddf099bbaed1f619139ad603fde77ad7b8db532dd18a344763f65075965a13ab23449e45768a455a708b65e333c07b268cd98bef7b8bb1b5d46975db22a2a6786a5b584f08ff2e68dc0a7263934fcc4dd7b96acbbe99c23771aecbed2abdd154ddd252adc23b1ccdbd4cf0d573ba950383b8a8ec283))))
(br 186
(br 86
(pk 8 23 0x1f18d34947159e4e836187eb262de5bad01c4608920c1fd12c8ff7e5845ec4b4407dbd2e0a90b3278301f37bf2b74b99c837fcd12abdf173c6c2f07b38372d596f77be824273fe96aa1b652a81cde1b4b8dfdf01d4d6824247c237d5b0d3e173cde650b95c1f27ccea0ef467407c5e179577c689b354619603e30caad1953ec31bc954f838c37a04bbfa313eb27b830796e5aede87208e47f52cff9eea26783e2d82a9716c193e27e6617f688e378badd2c0bf5)
(br 96
(pk 0 0 0x0)
(br 204
(pk 5 15 0x4b835577b1af47b570b8bf8a377b423379ac3607)
(br 140
(pk 4 10 0x2d395e846c31fa59bded0dfd)
(br 222
(pk 8 23 0x1b96cdefc99d4deeed0dc3ab9173cdec6f733b441f0a2a73bd8cdfda22b923b680e344739fa7b4efc1689be3da386b3c6fbbe8ad6c214ec22ee2d4583533016473beb506b703c0ec337cd8efb0acbd42a169bfbe3481c234d718573c0f68ba11b58c2efcfb4473a8c2150d4184834b45edaf1862a7b5a7115f961ef8c2c78623b78ea1b86c1d594ca29f0f672ef83e3703bce91cdff3)
(pk 9 30 0xb3586bac0e5af032e7bbeb5ce1954577adc7bafdbf9054fb669f91a2e792316f2a1b59b3627b3c04bdb2d54ce3ed5c32aa5b0e3341fe0e35e887aa57f29bf686d19a05bb47b88eeb8a0f823ed2e786ab91d8470fb4274057da2ee03edef3a2a8dc5cf05be84424e61231ed3cb9eb7ef154decd2bb081e02f0c1fd557d2cae69db4556145ab0629efa8a30ad07c2fdf229af445bd0835dbdca0c729f06ecf7e43a964cd8af98a2b54cc154d8466f7b4360730d929a581e8a0eafca6cff82c5b0df45671842a0783e09d4193e1ff5383b20737b771a2a60fbe6ef9da2f53303c9f01f6f4184b4161268b6224a3707c9b4fa78b306d1472c8bb85c616b0160fc9c708ceaa7d1d4fd7a3de3610b7ee171c81f8a7783cae229347159cd3ba17b87f86cae1bae785c1f23f7c373e96dc2e85f30bbd5ee3f03f0cef83815d109719ed8af7238685c75ab1ed2d6883e5cf59da32bb0c0e476ee4f9160d5f1df6daae0c6e050d466875e74237b4360730d937b27))))))
(br 182
(pk 9 29 0x8a6ef75a1a4722fd47cdd333ef01e1b6e7222b10d1cf0b50e0e68947375ee3f22fd2f01cef9b7b93634daab28d0e21f91a3ec66519c77f9182b156be97582cae169f7de2d93c0c2db20ef119c6e03a898862c6b52af7779bad1213bc0fb72bdae5b81e8f9e58cb4d933af6875f554ae8273c2bd033b047f838371fec6ab7b9e5deb435c595a37952e789f09cd128efad1b446bf257fb0240ec6faaa2dfb7b4e514672203aabdc3556370eb0c3f5a22793919c3f0eaab2701eea078b5eed13292875457af693fddcf716c13dd1dca4d3cadc51ef0d3931111a1552baf5cc33aab44a21ff7757ce5a331618883fc99a35def68893e955a27ef4b247573da5bf945a65341111a43a1f8f38d5f859caf46222bdccca764af963cac9b80fdf12c1d9d19ce602cb71baeaf739843e0edb7775e945752dc2a7353fc95e4216d43acbbe5b97eeeb449b0766603854072dca99467535ade2beb59feab47cae03cb0ae6f2697eb3dbb94cf4a949c677d99d3ee9bda7e3791550feca2ba197)
(br 70
(pk 9 35 0xda058dd6755b3fded03c47c9bf44137cf6a61d91d2e2ad73722fb8d5c272fb1062bdcfc9b0543f47c3a357270481cdc5b4ddf37736f7811d4cdd8ad0ebea0bdd46636f22b580ea66780e8e6ee2f358d6107fe8c6b5ae870deb465a6826b0ede45a6b0ec340783d7c6230fb55cf68ba5c7343a3df7d365d3147ce63f37e325fd98ebe34aacd677cefcb3117390fe5dc2632e67abc86a6474cd6669d6729542d865a5d742078743f96afbe6519b5151f1a5df30db83a36c50766c8e72d128f83b2ca3229149eba45966f25e347cda3f62312ea5bd88a9e85b0ebe1fb74dc239cdedf35d5b672371892d3edcd6a64a3f25ebe39addbc47ef8a3ad8e6d396f564a9c946afc2cabfa37e3308d29834e85a9c155a43e471847ea6c51f16a6d5e4f47f6c263da6d1fc72a29c6d2cf6a3f2e0f76eb40ee177747ce5f5a21d51cdef9b1a1fbcb6779f7da47f5)
(br 90
(pk 6 23 0x42c877b586aa8e96c3029943b55bd55405bd68c368b216c9d2e26d6e665ae2e25b46b5afec6f06b14b99ebd4b02edcae733945)
(br 94
(br 198
(pk 8 27 0x1dff5049e0ff4737711f4566905bd867d08f9af6367fca32c389a5861d31531ec6b1835cc8e39caa3e448ab58f6a6c65147c947b223f41618756b99d5a41518ad869447123f7c947f6423f7cba8fb0cde6209b7384b48e09f712a5108d37649e688e6a9f8372c22eedb88fee4b6b3bbe19eedf5604b18274e40d9f96dae51989ac1bc76d1eddf395b986a66244ba6b8a4d88f75631ca899d18cb02628b5292d943629c1c1d31821fd30fd141272b7b34dec3208ec823faa3bf54345196a669be592d45368f91168db2fca737d0bfcacd73791a6d86c76b37)
(pk 9 30 0xde8fd90eb62cddcb9e07b759cc5a130db168255b32a7d88904ebd52df9452b813afb379f95a6d0b918f89bb8b41ef57681fe68cd3babac9aefc9741568b5abb8763a8b305ee377dbbcf9911be0a67869ee1af2c5a0e595588bbe1dc50e7bee99cd1b01e1a7cc8bec9e730ec156b08ab9f365f68eee8975beceed9df92b8448768cd32abb8ea720b04617747ba68a39addf089279bc76b297596b75a334755770eed700ff46928c12fb01dc33340d70709be8672dee3ed57774bc63da6f14f6b684060e370ec12ab1d8ecd22e18dbc6631a72bd7b867967e5bb8876bf7c31fdaf7ef53116fc816fb156bad18e28fc332e8ce1af722cb0dbd6ac8ad6266868393db6af77cfa8fe3359cc058ddefad7b8248ae17263ab1ca2bbd36c66e7d33d868a1af54a4cd625570b2ca87bef7b9c869cd5c09cb6f2081cb58611ba11aa3e2d0de5b1399c8cb6e1f46c1d156e624a19a3e7359a4de361986e48a0a4b5a441b9f9896a6ccf39875f5ac967ad7cbe8d22fb8a36f1a27e8155e6f3286bbe7babe58245a4152e784d6bbd9455e091ec89be4eca33febaa9ad79e55531783b0c5a721a6e2ae36def0f61b530993b22f7368cfe139bcf30e0abfcc1f))
(pk 8 25 0x5341048e9a0a6c1511074b06c5cf9a1ca6070bbd94dda1d90b0f51d8257a3232da6966df695c7d0da7562e814b3cb7ab589f1ba0e8e03e03fde4fa5db90594b71bd35b81f33a5bf0bdcfcb3566662ec31bb2e220bb125fbe3e9fd506e32de5834ba34be652761969bc5db209db462cf175458d5e474b070fcca36b177c121d83fb354b39987e1b6e7dab4b2c90b4b68eceb4b3967938ce8ec120f19d72743819ece4fa629c1fdba2425ad4bfb5acb7f6727345)))))))
(pk 8 37 0xb62ab09bc2dfd36c57bbbc3a16f3b0b7f60ecde18d54556b96c885b5d6ad9b40a0928ca299a43e9b6db0955e407e2847a70bc164bace8a5127ccaddc223bd54ca99a9b5ae519e584bcddcede4e048dd56426b7f05bd13043fb0ea89f14426fc618e5436970019440ac6388e51e2b0ba1155841e089b327eecbb23a088514ddc9d93e7d310ea6deeb3b5876067aac34128deec3f66f3ca2c7dbf985ba1c83e398a1d4b91d8dd38843b5712e3783e35411139d74ef77096d8cae059e45cc61ba7842ef328764d6219eedee1a6e936309795dfcbb6f0dd28fd9bc2e0bb220d95517bdc73c7f37049671ae84b22f1d115bb0cf27233a2bcbd99bcd122fc8b1df40af7638b063ed88765523e30bde817aab9a1bf32285ad71a9bb9ad058e97193e3f5)))))))
(br 161
(br 139
(br 112
(pk 9 26 0xd47deacedbf5ea2a4cd3824f2159eb5b0fb7e8f814dd735056bd7c4bf4217ab6a49ddc43de7df708588fad78c939ae16d6a7917384211f92ee5615e1b0f98bdc2bfb5f61c3d07a42aef6a4ab90b8dafa99defc5f1e1acac5e82ef31b2368f4c3c7145aa4dbf77f0904b54fb9ced16d649717447af0c7581e45603c66fd264fbd53cd149e7661acd39b3b188ad2da34582df81ee9d2a2dbc5eaddcf521c4f8adf97906b5f980f9ae6fdd389f0d768d1506f0a3ed4af83d143982ec80793e4ec7a8f934f6bfc95f3856bee8f80835ac2e5a60c9e4634437919cd9da2b1a58845e176f038c62772c7af27b39bc564fa7e3d65b9c04bade3868a3123f047e6d212291f96625d0f5f527ce3f7a9f6c853e3eea0da87add3dda25d39cd6a5f8f58e63a2b85f4fcd453b545bd20b9188f75d24e6bad4acf6c6f11f8d0fc9662fca555b82b22f78be8ace9e4ce615fa92f0ce42d8ac687326ad9ec569e0afd4e52a8af731038b61a8b8f31efc76014c4e9c720f1094fa129c1acf2330e5a4b581cde7729)
(br 102
(br 228
(pk 7 22 0x73fb6396f27765c47ac9dd080324d249a76db19cfbb249528227c5188ac14438a3649d8f5e7becfc43ac9e5ce4edf78c03edf35c1a6f499f7665cfb0aeedd0a2a99760f74ecef7e295bb7e8a9b4bb1a6bb01acd49676a65b37e15b7ec32d875438f51473c04c6b3f330c56438fd3e9249d324fa76b)
(br 96
(pk 7 21 0x13e4ced393519c17e34a64dbc42077d8f3b65eefb1ac0ec0ce66c1feda93ac8cedbb16c42070c8d1f297b8dcc564624c1f1081ca4e8f9f9168ab09677e0ad6e8fb9ca46ea7769b1774ecc91bc92c2c4836cefa490716d1f0298a3d3786491846cb2c8a5ee629736c339379e8293f61c96cbbe921f839bd868f3903e963730c1)
(br 217
(pk 8 19 0x23d0bb29ae2116504fc838d2556d64db1fbadc64e4f39d4149788cec20ba6ef72d93e5c56e3497f14348145d41375d49fb893e50b30330e31e967ecc724fbf75b9a98cb231c65347edb59ef277e29ddadfbc722b4d8f777df51f6404851548c21ad8719ca0c33c56fc614edf79d8038c6121daca4e51e5fba77dc31f6c9870522c0fa6ba4d6ede0bb8616f27c9e43dd93412338dd1e7361c7ec65f948d)
(pk 9 27 0x3595e19ed60f01eed0e27d5aea27d3412904223341d5ecf7da1cbf530ae58874f41493724a3e7279479cd7a9beee1fa763383f9d662af8847341fb632931e5814e741c5628b19b6f76215cb77dac838731bbe96b490cd8e71e294a8ddbf4780e7ff4fb2ee6e492cbb4b12727cd9bfc6214abd497564a639f977268f26feb3c67867fb8a87e7b644f91526ddae7299b7ebac7b644f90b0c0f9ccd70673f1e9938ed4b109bba6ba3343233274a81c0fe3209bb08c7bb0959e6d1ae6cddce75065b6fc639b6fcddd254cbf1e9ce984ddf4a6294c9ec3addf4b336159f8a38a03da303e424dac9b94cd78780c5334b1f8f4b38d9fde5d87be3e361417d294b276ef7da99ba7cec92598207d1f2ca3ec5ea3d6da6ba4dde96de2ef1c87126cf21fc52c935f2edec927a9ae5dbec9a3892aeb8c6eec078b296dbe8d))))
(br 97
(br 236
(pk 9 28 0xc292365c5b9e9b64ecebbbb9cbada37274970d9185161fc1136c38c619606b08fc076c2211f82469aa3ec69d6d184e8c5cc0d613d1858fd44bb2c6de06b2a67584c63404e6d1ba7315337e47a529b4bbc8b26b2968d2c7a02912c65b13bf5f3a1fde816c6cb31720ec5359294d81e5d569643479cea4a44b19c809e4b6eeee85f35d9bc5c93015dbd57a17634f86b1bbe8ec80af4e65961385265cb26b01e9c9b624da9087362fbf0c3c2823aaea437b8253ad1f3c81a3d610fc1f64e0cff1615270275163b7d5870fd65a376175e84af7615335777e53645e34b149dc2c7369163d0babba5c2ce1598f399cbceab83d69d9aee1ec6692a0a4ca6ae5d6c38141d81e58c46f8390c954d877b8dc1f01d1e6b3c9ccaee9d4c5d7a49414ba925bcebd51e82bd2bb0e7e15d8a58fdc8d107ce42f76259ea6c5331db1a8203a9d90ddf3a9f25fd439a6aebf0dd277e0f658fcc5fa8354a4af5bfb7085bf624aeba85dc8b689f9e4ebb5e9cc757a94e3b5)
(br 93
(pk 9 29 0x2cbead4ba7fdd09ac0e19b7e6e946450e7b85ea3b41aedf6418cf4a937a8e233cceccc6b642ed90edbf070b6e15dda89edfb984a79352889a3366604ef96fdf66d612bd56618ce6f1965bf374752e946fa87cc37d96184096b7ae34eb21dd386b866fd46bd2297b1df52fee7d8f1b49ecb0cf2737ba3d7e2093f1a5df6de2bacb1259acde0a1a8be09af1aed8ee85e2732d4f506fb02b7e30ad5bf9722b92d6f45ac525f7ec77da1c6ffbb9840ea6516f92e9466e99ebd5f85fc1962f70dc3266fe3c8a7349f4e636f1bfe8e1519c2f3d261eef9029bc058e6a1765feb51228c668fb2411e92ee6c4dd6e5b9bedf219a3cd685a9ba1035e5d86bb02d8bc5f5ee4bb9b189b497bbd65c96ae16f18d6042fce32a63b3421c7398aefb4b4962c23d4a32e87013f6389c2c26b7a871f10ce6bd187537ed43d0ecc2fb9711619a9beca89299ad258b37c87cc2f54dd9a2fdf6c46bc64bfdb24b8972e35cc5a34a85e423f02c1ae7a5347ab987eaf1398ae73fb634f1ddd5c0eb8325bc82dd17f6c5268303adddde2f57d3d65b780d7e196d195d2ab346ac739be9bdc8d)
(pk 9 27 0x7eae8a7be33dc1d6ab4d94b0af41a3b0423b498bba124dbc74f14358e3f2ba3dd0c18425d2ed060b0bd9380b17017c232741a4a095cdc0d8da895db85269f2709163b00a2248bfb3848a8b0b9ac5fce1f416fb5d327419e83322fd6c81fababdeec2c6438bdf53ada3379486e9b3d56724cbaeebe6a65fe2b5084ddc4f2ff4580d19a5272eb613441c059ce80aad80dea339938840e45ad74764c6e62bde9c9a368af453c6de63abbc8de33d0e022e093fde3062f1b6875f9897452c7ee071660d161dbe6b50bade2f73c5f8c23fa6f755bce90e06ec4bb51e075a75b14d95ddcf5daaca5d0845fd8763d5db86c95f2fb109f93e6f21d7be21f8ded455f73fd65dbf4b0f4ae794535a5c97f61d4148f8f91eba72bd12eeba928f370fdba0de4c5c6e9366e3fdf96a932e2fb67cb162daea92611aaac7b86b745478bb0d7679498dcc2b35bf5935bed1f1aa4b10e5bf62925709398ab96389346ff496b25949e66617d2f71dea57559cebc3d21f521aa2b7895878cc3597428fba73a1611ae5576c739a3c3d96bd22ba1577d7a8c41431b2bf0c2af2e631d92cc7ec36b0d7a5d39bd41261c6528f7d3ecb4befc936ff743)))
(br 92
(br 174
(pk 9 27 0x6cb8c3b48966e9b58761936a4c484e47eb2ef430ce6b4eb77b1accd757c6a10a2989cba15b8d4171aafbbd640ac9caef6b882ae1fe2db693624872ebbd754b0ffe8bac4d68ab32ebd30f9e0bbbcbadb57a59ed8749b12bd30f1acf08d70641a98272be3321f38e22ebea2929a9d1e4bb5f39dd99a25ff5e4e7794c7c7b0061faea0d7a13bee8095c874be38a3f16bb91f0032bbb01f395f43acb62fd062fd3486934d71c5c8ae8ac5926e5067b734ea1167b6d9f87f4c1202fbd7521cef833bdcabcba57df4db3f9647d5e96c43f2fecd05e2b0edf4467f77212d87c93ee6a99b6dd0ff9d5f2e438953fb5c97518371cf24bcb1e4160ff52410201c6610853ac6e2ee38a23d93946c34529638f83faee5d7de3774d74bb46c8397a4dadcc32c178a7bb59df862eb9702eae82c452af8142e82ef7268c1c9)
(br 78
(pk 5 17 0x5ebec358ca5642e64e43788eaef296eb6898497724fc98840402873f)
(br 100
(pk 3 2 0x290b96be3)
(br 188
(pk 7 23 0x9e8a9ec5aeb75aad5e7222e2f4586c63b7794975b229832ca7c77744d6af2fc1618b5dfb17839879216df9e8410b84e55c6e45c6529659c73dec7b218be41ae575796593bc4cea4aeb6126df9450d768cdd03fc17d0973d25ddd1f01d7443f313cab7fc2e6b0be4e457612766896c70ab85d9396648c386590768d2f26167ed4a582f26616f)
(pk 9 28 0x3ba9d82f2df5df266f6183548e7e68f8852e06b11f80a545b9ee1575685f30ffbb9ba375aeef359496c832bad7358b78c123f570bb1cf2f77d59a64eef7885b6257cc9d8e73311a5bc96182f8c17523bb8ba0f3fc170786782dbd2e8706eba2f2bb1c2ef1327f973cbac9e52faf99e79f7bb95d0e6e068f85bc3498a229bb0c058c1d8b85b4392ec9c2152620bc7dd087545bbcde1e4045e4c1c2f038082eba15f57a8f775301276aeeb3e8906dec06777f983b45bc52516c84d8bad23557d0659537cc074525e2c31092dbc160bb3d1f3122d2e8a9f08ffa7ee134ef71771c2ef7bdc3524e55ca304805a2ae1d1b21fe30cea4f98be288a6ad607eed4537ddd2794ac96ed70c9f44043b4d75aeee86a5e0e01f115c3fef61a49bc3f3723c681ca5ee51825ba960b622ddadb777445e16d4eef4937bdb08c257010b90e184c47e2b8bedd4cd65b13f9381c3c96c3beeaea4b0ceeb793e8331a9fb)))))
(br 87
(br 187
(pk 8 21 0x1a8b6f51081c17794b9161d9c2e6af4da726282c2410bc5117f6004bac06d128695601aed5f30cdefcbb1a89388505c9df607290bb7e8a5e3080bb725a8876ae499de3561a6778bf28869b95c5b533dc18f35661dfa54f6f103c522e57d0e21398f72ca66e070fc3b8afb26e0c3f53570a4fddec4831a9275f2f25c6d90c2f11765d7a79392cb10ba5c99cd22adca4ff6128f89ac6a525b00fc9bd53e0ecafa324d0e3b45b0216de356184fce4c586bd2917aafed3b)
(pk 9 27 0xc32f2b8fd646a430fdeedba621cb2d975564102c39ecb2574183186ec0ba5d65f3399c8dc86d46326df92fd461b7e977b9cd7a72e6944dfe1de23530a0d5f59a931bf9ebb9b02fb661979ecba355da4d07e8574b7b85df58755f9e83499c9ecf2b23417034c5147f6a43f9eb2a4b51cd5cf6837cc875b8d5f5ea1a7939295da4dbf5e8bfbcfa24cce720b8674310f659ff2c97f79b7d9154aa5d84599b4babe1f8d7749aa7b67b86b4e2d66ef41a61e6f0cb5396224d5f218b66b5aaeabaa6966e309ebbf31ef4f2725aa94b8698f781a5bcb9fa3ef71bbe9ec875e92e4257d360577aadefb67939351890e2d8a6c9840dcb6ba5e838a31d4cbbbaa6d8749a55ea510ec3404ce69cf20bdea282f2d06fb2ea9be15702f2eef36876354561a0cf2053908b318a64eef41ad4dd2e0e886126d04846e7e7083ce64152e9c0b68c04aee877b8623f4bcda336c8f72c2edabc83b01918d243b62e2f8a8305dcd41013d90c8b209afd8e525e9a0c055b3d90cfde7564d3b0cf3de03e4b86f0436d4e6fb084bc0b74e5a8bec89f8325fbe9980128cda2afcbabaa9bbdefbf07))
(pk 6 22 0x20cb876fc81e957aa669e58b2c97acd36b6d8657084e74d9469ec46e8a5dc922fb9df7a1469e6f1e70ca5ee9b4929f7e3))))))
(br 143
(br 135
(pk 8 29 0x52771c8c1e6f16c04ba37f38ac5f01fd094fa77d8da3b1285f31788b89a17ef98415a5ab052776f5187a976a1347bce5aa955bbef15712c5f2b85c174a3524e7d2ba3c3d1dde22b62d885fad857a617c569b47c8756ca219bbe24f24b52937bd5f68336984ae2917c56f6368ee968f78abe52ad926127bb73b16af2ead42e53f4fbbe5259984a99a5617c0f0af1df4121dad42e534caf2aceef6342be2fb15d975ea0bc789199e9763a6cc58ac6a9b16d7fea3edd10eb51233d99e610ecc52e93bf05f49688cee15a95c3bddabc677a8919e5cf5f7d97e5d0bb4dafc795fb539a5c35686d17d1ee1df8b70c17c24c3ec396678460556cdfc7ddf29ef)
(br 123
(pk 9 29 0x1e1e91f6a61184ce96b4976f1854a3e149eaf5e103dc8e485dd29d77419eda8b5b5d09bc21ef4a7a71bfecaf94ba758d435d84b55330b84e435c87378141630af5f604b50d15a5f61f2330137e3984f45b066232e2f67e5e9bcc2e4667bc85216c3dc757d2ce404fca7f43dc3b524c1ee9c6d6f117f6014bb087af2342bedb7ab69e4c2e84bf579745b3d70a5ce47b3783dd3ca8797232fd5e027baf91e5382a3e7233d94f9cc2078b616d0e5f809f8afd32fcba027357b0c5b28c0f47d1e671f96d521f8a45eda079e59e3cabc89c8df4cf308fe58222eeaf95fe4648cf99ed945b2e7707c8335324eed6927653e1179eaf4235ae4f23d847b02e9c0f7d96b2ce4f20a73f03ed5f6615a3dcaab841b693e4ec0f4986f1bc9a05a68f6d30fcc61058b65f9fb0f9e52fe2308ee67848309dd4d6a6f3752a5a9852ecce3caef123df24c2ff918ce7327d68093c127cceeefa54c3bf2986d1fd36f29867c8c6d0732893b7e4387237927a0b0ff35e21cb632bd926047b5d3ef7c5f)
(br 121
(br 153
(pk 8 30 0xac72319cc31eb4d19fa2a5ca55ead90e9b0ac04d4a2017b3035e968ce2d8a785154ab6cc272977dc78ad9edf6ccd7adb8f731683c6e9a91e3abc8e62e49848758a6da4dbd0c4324e4b8254f16619267e606ef89e3b03c4cd6a4ed806b483b24e36e2c615a0957cb23db6341fa6e3d4c9617d123dbfc33c9a723c14dd62d2a974537fd25c27e4c3f4f531bfea5c8a974b6129947b776ee9ac4f0cc5a133cf61ac3af13e04611fe662d499cf15f269d95f8b184b4b61ac19dc2b0ba0ca437c48a4528cd1cbeee5124d16438b543d12bd25b0ce61a24fea36bc8c9df65c3f4b2d98bfb3d4998672d3b8b5ec21d0dba2d14e86170d1f8865a942301a6499f50f062925b0af4c9d3acf27b10e615a6f4b8f7067d8bbc443c54f3d0b69377c7e952d57)
(pk 9 28 0x30a0c9730a29e95e986ed34320c08566a20e4d0e288c34cb629a3fe6d19769f1a8ca043b21eea11ef34c3b0495d2e439cf3e61eb0b7e4f21c5702831ae7c93ac9afa314661c250d8063525f4e4b0228e292d9e04ca812ae5e8bda69774bf2649ceb05cb5bada4e24e4b94d5cb4dad1a6c7c8dd24f0dcc6a0cd8901419cf947504857f4878f56ed4f9a2f887ab0d326cf3d3ba116c6f093e66f0790e770431781e4df449e3c3750d362d8d4cf78b00cc0df4122b37ddb958b1b64a0ca24a4f56fbe5a89726bec24a45e4f5e96915862b4196984a63c15dafa82d8f048ff297e57b264982648c247e893de29252ae2d276458b661499f9ea574967d3b54eb4536b0df5a25be4d399e291f8b4245ab6fb1ec596a1222fec3430641985f69211ad25b01603fd40e76be6b38b683742fb4f91a93c57f13edd8ea6f050b586cccd39713037d9168333d24942328b16fa2dda5e26f13427be22b09e412c58569e30a769b77cefce09a1226603f296edcf2b8466d9684096d0150ddf01c793bbbec368cb31600c65f2a210fbe9ead9a3278cc4f601bbf3ac4b77d15bf3bb3c632b5e7b))
(br 119
(pk 8 22 0x93d5a55f9895b7c8d195e6662c998777b147e215d7c19dd98e04d3abe499b1e558be62ebc3bb74ba0494946af8bc7137c388af9334aba9bfa043cd8777395c6baee4de23c81066f618487144929452cb6ba2e92727c518337baf2be0cbb57b6a7857d77ce85b7b84e71dc5f0bd84f5726d88cbb7a8240e1194667a3fe60f4ac5c3f0fe4eacbb1fad0f56f3f2d03c3b42d80660644e8d487ca30ffee38afa7a90fd1ebb39824f222e4ed43f5aab89e57d8b28c332274a742cae79e71f94b3b2d0ef8e07585f08d88f5c38ee198e27abc87f6a7fc04ae972795f5ab9cd211c9a627807fcc8fb529e9bcfe5)
(pk 8 28 0xbf3ea98665621fe67d456193ef98d4b5675d886acf62595da95f3db10af1c415a8b9ec930ed7ab3a2aecb4fb6b5613c5d1f1aad6596a53fa0b1574d7e533e53d47c9eadb1e2ac9b24e876da4a0bc4ab8a2f62dca955301832adf43e4049f7aa6fec36936a72756b52d0d2bf49df92657deb56830cc7adf2650ed36e77d5e85f45af99d5aed12026789b8ee9db42b058146eafcc4f6de6107a1ed5da82ebf4b4127acefb789f776350ccc5bf2be63dca8330b865c70daaed8e521be4b6a199ba11ab6438f184d15dbd4c2926d2d16c47a6a48b6a762ed4237da0d5f0d7a60f94f3daad5c824998bf98d2e7029c8ccbf4a7be49317acf8641629b17756cf2ec0869315f89dcb936876f3a78f4b1ca3e05127014b33d1e19a2a837741e21cb66f9df9ecc277)))))
(br 135
(br 181
(pk 8 25 0x1c51bb36c235ad5856aeccc2daedda4a246389379db69b514326fbe4a6f8662465392ef6a219376ad62899c079718ed47649c515a81d271605b9b1c5dd29eac0e93cd25a4aecae2f0b85f0b3770e05fdfcdad6dc7a48aed4bd375e4a4c3c57d984b55728a5c4bb6d91ddf5888afb76de0b619b16a2526b37c6841aec5ef3c93a88ab512d8c235df3e8ec43b034962cc40e6fbfe368b6eeb7efa7fc3fe43d925379bebb375870edda246570eb24082b21c57d0667fc2321ad2ee8e2a2ccc51c0367c8c3df1446ad428cdb00c341dcd35d78ef90e020e312dc3b162d6f5ce2d81dbee6abfbc4d944b66e98514c0d1d6308db43290ccb68a606bb7fdbf0b634def51795d8cd6ef5d)
(br 153
(pk 7 24 0x31a3cdd0776451a9cdd594a33ad4b91e2e618d2594616db1871cc63b876dfbd4de17594ba16c76db98c6bae199e6e876973785d650b63ca814ae47c531f892cfa3b02a16c70d17ca4439b3beff8370e5d4bae30aea35935a2a3c53ac8b69763b875971bb2bc93b0e6f0be4d71a78c1a8be8d68b2c2fc3545ba0d3518bbaf7c3d051475b2b)
(br 167
(pk 8 29 0x5d95cb52c5eeeb6d242727611ad4bb074992eff869b60107ef7d2d5ac96e7c598b1f9c6da574996b6d2e1abf1696d0b6066ca55e2bd764cc99afadc4b5c6e1d6a4ff16c34ad754bb819dabf29741aea2db3b0bef1527fb00c371629fbc9526b673a4ca55b57a5f9aa776c32573a29ad6bbe916ee86611ab6138bd5dc4fbfe1db7e4ec5dac927123496196c93266831778d86613274995ca3291a86ab6bfed4632ba5d2c93b74f549b9f163597fa2a6c1f9a14b69acbbbfcdd62d6a478ac1c638a5a974a27e0c4303d6d9980e357e2b83b9863c120394765e249810efcd0ad660cc3bbc659051871c522e17d7f9ea0bf26bd2bb7e3b091e2cc35fe4ed6bf915e5c1d979262f6f0f46731c788656cccc73358e17d86b4bfcbfcafed34d)
(br 174
(br 85
(pk 5 18 0x2d989db5c5b0cd65889ab8f35f4d39baaf6d814075f914c4acae5d0d49)
(pk 9 27 0x7756e35db456b97fb0a162516a7c0e0556d880a2e21186bb97fb6fe80e7523e7a82c0a53dff78b46fe35db0e6b7d1588c5eb7e486b3bd6a2aeb633cbe8acc398ba62b47c9dfe4c3ce346ff18b5c18940e34c72280e7363d4e5dc6050da86560ac0f8ec95ffa31a1abf2cae158d3164b7f817c46246e126ab6ccc2e57734357fe1c53be98d6f782301fbe48bfc4a57c230c557d0b7d04724bb57b0eeeb6c0a43ef0af1cb5dbf490c27aa7592bb116957d88b8231b4f9185ea3ebee690ce14b7f9245c2b1a964bef05c173d35b101f1e88f1eb14b0d4682cefdf95f955a31d0c5b3cf534d56c955cef2bb9a2464b8a350d2cb5c199c8f0232eabf84d65645e6b1c2e0561c520b84652573d15a4b131bf2932c518d0f7bc49735aeff2ff08c1c293d6fd7ffd47b098a3e79590d63a590e24e355ebebbd5e4ac58dd5ebbcd643b1d2c357f8d4f40a68f0e5a4e121572ff3192316df2561c49c871c4232b2ec87314b62d872b9adbf7dafa6b3c451192657fd70c4d757dacac1e9597ffdad8dfb5b097fb9b8736cea61e5851d6dc247ac98a6bea58399d8855c6b146a77f85f923585f1a3b))
(br 188
(br 169
(pk 7 22 0x610b78b61b00cc0cbb8349ad34d2c8317da26b0c2fb7fc0e5c58b4185f1797fad25b138db1273478b5dad34d2d44750b62f7cd45064fbf2ff8a249c1de660577b449317c6a4d0373e4c9f37a0e989d69ba85b3bab662f9a3ed166781dc2930ed2ec595c7512756db651c38a223)
(br 145
(pk 8 22 0xa4df0f437a9d2f2622fec5d764931dd31274ff22ff61af2bc6637ac95c2356db61fe19c1827e4e9a512d85269b1788687c0a576d86668a52bed2977375de538f0be5b2eb3b5672e7b0e2b774b3ccd04a44b126064aaf0256907c5ba68a19a763ecacaeb4bbc2b61374638a2b4b9486a5af5defa19b6e3c0a02fa8bd363d0be49c2bcae9a58683d616d7d1290ed21986fc7f78c20a77f4e7d9f766ff0568bf50b7b630b794e0c5f762bbc181c2f95d262d965ad8717a5867cd)
(pk 9 31 0x15e3f25b1cea2cb88a724e49d6849f1160e9b116de0a892daff3b5f97ad785b499bcaf927f994d8dba294d7fa961985b3fe97c0e577ee9bead866c3e2d4451d9c972eb5927d8756dd39bafadb378beec9706052b601ad20ecc035a50df30387fe9c989d6da5e33d5c2b85889d138861d891d785fb6cd8ae7e64f6c532dbe607c597ffd1ff598320d27dd04f8712eda6fb46afbe891b0edd0cc43167436d87a5b6d10d75cf961d99b00df427374334188c17f765737acbe6768ff276c035a427932eb045aeb0ed0cb63686697f923056dadd37c335162ca75f29fd0dda70628e1cc0d4e5d8eeccc337cd26ba84e83adb1126afada166d27624e198c5bfde1274d1613866b38462df3493352e8c775135c49cb607c89d5fec493e30d44bd670eff91be2d07c185e831276fa627c2a2493a4fe64194466310c3878ce75077625ebbacad716c6f1d9ccbfe297fb5a3ff4a649dfe24f8720e598b5d52d8d14de6b5d2ff68c2f87676bba91237fe4aeb28a977d8e7599be6eea2aceb25b1dd932fd5b606c484619a5a76e6a5)))
(pk 9 26 0x1876d2ed284e6b1ff5b87af29d1e9a51250ee9d9765b2eca364dfb0833058860791927cd0a2e46db24ef1918d66f17f9145dd8506c312584a2771877e3c8be4ecb5dbc2e1dc6a9cd1987dbf1cbb72337f8fd0863006a285d929a6219cd4d37d0b7d62c5ea2a6a9985d640a534c5e511b4c2bfe4abcc59e5336f18b4a3f51f47868662da290e2d625248c438dec5beb9aa2ba735b65d0df5efaa21a8f9b20ce84ee29d14058eaf61338bb5abd0d19f2c439e949e48a327796118514918da36b3ebcaf9b10eba33f09df5b2b6db015d92a0d750cff2a764b324c0cdf927178a38b23c5233effb2620929fd618cf1a219a92329d7d7a6e892056727c3329a4d75291d50619ddbe96414c596c0192db24e03e24e9da9cc5bce98c1f01f6d0d74224e9f7506a66fc8bcce4d71da1896859e5a199818751799ca7513746aba186bc27f97117b1cb2ba1988715240a17d2d5f0d3766c3b8cf2f4501219cc07d85a2057d2e85f5dcb3f6de3cf7fc5ecf92030cc00c0e9361d7516c7122754ccc0ca708d5b493749404ba872b))))))
(br 123
(br 171
(br 140
(pk 6 19 0x908c5b24ed4626ec6189ce2fb924d91dc5e5ee34ba6acd9622f1a4e57a08dbd3c2f927ea3783e2da16b5219bbdf188f45b30a552eef9105fe501e5ee1a5d6931178eeb3bf)
(br 96
(pk 7 22 0x708933fb26e39bbe72e15af51855c3f0db562c3fe51ab2fb23cee1189fe1300d3ce4f5f29742b4bc4c5df3d0c39d9c2eff8ad2bb2d27ac5f39f5b4b2b52d79e487dc79b584771e911ba217db3b4a815e263861e8da776f11eb5e45bbf)
(br 63
(pk 7 22 0x5eac89eda7a30f08dc3dc70f4918c20a47f891fa34a9f9c2722dad778824a7309cdf605c31bd64687fca1eb118f7cf56322631ebc84de768c16e496b067a2259ef8edbd0c7be0f7d9c87af2fcab87e5759a661159028d2e531188d77c8ffa369f9dcb51dcd39881fbf)
(br 52
(pk 8 24 0xf510af427b69dc5b6fdd3814c5647137c48c61de842c444343f57592d6fc538254cc35b6d4b5ef835df5ea0c42df8b667448c0a3d1bfa759fb1a261d7ed784ef86fbfc772b8b6e85d380fe76df100f04bcf498458da96bc273e66595e949cdaf988ee2467e11ef86b0c93e52ca7c7823df15d64e1bfc7e73e32ff52fb674575ebd524a586af977db464e7701f2bb0f814a4c412cff22d262df887ec78e4eb1ebe63b8d715cd55f0b60411cab09169339a091e7a48d7aaf9c83f246b4b30b62c236fd25066d3f36a5ad33186ff13c6b95df3137)
(pk 8 24 0x2d4665727b940ae76335391ddbf0be09088440f411adaa2a3090871c3ee9c3db2319b4f4b20b6fc331dd155e987c3e9a498c3ce1fc1b7e38a5784bd7d0be837dba7395fef27cf94b29f1e3090b791dc35134179d2af16fdf6c4e9cc24d17fbecaef2c461e1318fcc4c2576fc5c6ff57c6d0cd6f84d1879c4243ec3b954e4f8f23c9b6437c1f17fc9c389bdd013445fb5318e7f3dbebfe4636a3c12624798b6df44f606b52e827fa6bb7c62232953804e22d46f9c4865d04b6d4e5aee468f43e5fb175f1370c6fb49a4c397fb164f31e465af11a5ca35303297d1c4231a1bf23e4c8ad4df16d0b5a2eef3c6af1379a271884ee7a789e2f8c6ca9c357fb1ca7be18c937)))))
(br 178
(pk 9 29 0xdf1beba96c276389397100923087373886137b48f64fad376015fabc5a3d0dceedfbec5e922d8224e5fcb85e61dbf2a499759bb8b6ee8e26e055e9129524e5cde1ba1c3dc36da4a1824fb0ee0f80407d752e9e832fde44f2e84e5d6bb2ed1683e71755ff30277cc8741ad16c5e2f8a70038d4e4f09c6e82ad97eb402343d09f5a2fc8a9cf2e75eb129639f59ea6670efd2c8f6fd065c67ab66364026fc5b3bc917e2ff7c6fa5c57b7cee739ed4e0bf865fe2c8cd0f5065ddf0b6b4c75d6b217c79020be03bf0975dcf7161ed790f6a2bdbebb5a8df0201d148977d245e3cca869439a38bbfc29cef81bb2d38709d4cc693ed0e5fe036a5acb96a97d19e48233bcf6186d785fe505d76a5b3454e6f5916f4e16fbe5fec25abcace0585f7da0d2ab48efcd26b87f9c3a37da555e4f179dfbb3096a5d3d01f7db7f2e0be4f4157c7e4d57b16bf1e55fca20fd8165)
(br 187
(pk 6 17 0x442f3defa5cba8f418fce716eca90b776438b3d7809742f8eef611e3d2cf654bfe43a5dc9d93318404dc03862e83ce76f)
(pk 9 28 0x17f97a8f88885893b56741aecde2e789a3309d2240487f9935d1e2309a6ee69dc1a4e37737c40ced4f9c12fd67ad819911df9d69c3801b516d06c5ad2f157915fe315fe6f62eb6cf979e3730d6911b179e119ae30d6cbfebe3c8de161e8d0dcd45b2d784da010d43dafdaabcbf2ee548f632db44de9a5fe02b3e25ac198b313ca96f91e0deec05bf6f97e093bdd4312549302f9b7c34832eaf6133fe837d68335dc9bc49579e2b813d12717a0b9f0e73da4c3afcb5bfc5b6d9f83c9f9bfd2a3b9dacf91e7cf276b486b7dcf876d8b6bac9180ce46b4cb6a5f89b5ee717c2692ee6e6d3788b0cbfde5f921dd4231fa49a421aeca743ace8379e1a57bfef64b578696a5a98ceb6d977692d35e34b46e1187c52eea398f5e42f89af6b1e2d535c057fdd4ffa906fdd584b3ad186b65aed8c24cc5ee6a0d7697cdf807ca16c8b41a4d763085761595aa16df88caf2f6da3ad8c032461bbba85f1845e72dd97ede6d846ad8bd06bb49a6699ff4612202302e9d8e83baabc23d48dd8d256a63b76ea3ba5a165ed7a5cce2eaa46e96bf0be22b4f7df30e627b5d))))
(br 119
(br 163
(pk 7 21 0x156370776f1e5852e7db21f8b877af1f6ff77d88c5ac339dcfab53e29b4b2aed4a2bb5a73578ab5aa5e787ad657e1cc39715a8de994e758a54d1fe279eaebfcff86e5e5fe5ff76c3a9a3d3c02a6f3c0f8dc13daa0e4e0194c691b83834d355ac96948ee9b17c5dc96da3c44a611ab93255772ea6914cdddf2f2ecd4bb1ffaf35cb10926049d6bfc1ca68f1cdfeab57dacd7)
(br 171
(br 93
(pk 9 29 0x39cbb0c56529467252c30be25c6309f81e4bed13d1889f9c055e5b266b4567e60af1a2cd16303c5ec381f7ce0cdb1798e2f29833e68b636f25c7e59f9c51f9808385d79d2e5d0cc04715d959bda27085f396dafd2ee52406144be613947ce739fbe935d29ce1dbc856de38a88aeff84d74aa24f88bd11c71617f2e0eaf9308bf98663481c5b37cc3ea2d1213a0c30ec0eeb265198703244581cfb2b884c2db1e25624617cdab384ec593efcc98eee56e18325c1f9c4fbc8ba9336aedbd253c6231971e92694612f0d5bc3d9501d7e28eb188f67584e85a3c12591bcc26a9d63d63989dc97493c99e21048f58ed38de0f392cfd37128538ce4d676258b12727cde4afcc2d9c427146ecc5e1c044a9783116692912fdab31aca5f1f97122c0e727921f9693b9c3f92c4b0e5cc776521ea4b1b5)
(br 236
(pk 9 27 0x935d58d7e1e9b9464061e51503d7e34bba5d30eb61986ac60609fa8595d44348fdf3630feace239cb6bb49ac98589755ff2404c647b08c2c40f27c936f25ca301eed3b869738be94932d9db2e4599d47825eae9d224c3fcc316322c7e0fabb9db2a37dd877f3a3083c046fee8dff927c76d90c356ef85c1217d652e3b24be67cc09081939acb8fd858cae2273a07877e9dea724b9083b45bf203e45b7927243bfcf9fc47d31e4ec58b8ddda8ffb845e6ee4583b4908d3b39d79d6257659e9df303e4bacda8567703c627cead4429f07a5611a4bd6bb96a11bbbba139d74e2f7cc775d81ee4936fd18934faea5d03e45a5cf54787e5ebfc07b1101a9636105e3b9a27a09516d88b18a3d396c3093b9361c042f119cf3c47739a5cc23d32759afaaee8581ec823178ddce1736a5c6ac70bec62b313c985bc2f3452ef559d448493b5011c9aec0f510ed806859cb0f851b0b110b0eb5571e4539dc092b47b843b99cae31970b92e7e6d8ed935d4a593157c84e69ca71b83b4cdbfc450b632933e4ceb)
(br 247
(pk 7 17 0xbff9191e673f26e976387ecf2ffc58945f11e958b6dd5a4a4d8cee8fe777cf5ab63b08e59e4abc87783244d92c9bd06efcb9067a30eff9249bec9f41810fd5fc4b239ac9dcb4e4f214f653b19c632e373bede418df1231241dd5bd64b27a1fad47fcf4668deae4e07cb89751e1fd58dd6493971d822b4c65f9f98a4966ffb5)
(pk 9 28 0x1b57fb1cdc615197ffd2ff99a1bb3cfb8d0b618c7267e02056c726a23499db172741afc5f848772d6349be8feec246c5a1652c6faa23f03f3b12db37c042255dddd27c2b24eff5d58c1f37772741a9c9362db6c67fc045161f985d4ac9f625dd59df3e7418d2479b84e85be80b6eac2cf2619b1668fde7625dd2cc19cf5dce7592f42d8606727565dac969a493f9a5126a39203c3f610eede15bc9487a930b99c5f928064c2f8ef64c7009e8ec3bbd47a3f3ccb8957f98f9d877a94e2c3793c45f99337244a668ee174bb8f58e17ca448ce47ea66fc8dd2e5e0fc1396d7607f9cc7567939a0ce55cf9b1e48b256d13c85e6e97174f49e5717f8e5ff25887fcc2b3f39ac07cbc1d9cf6693926bad2242f6ee1125c5649745abb92ae701f97d676037e4725e9121126b3777685fc9c4b99e0fddb127a949c2fb0185cddcd6675d3816912a66b3f749f10808d61ecbba717808df76ab83ee7f88634b754bb973c8b1f81d89738f4275db1693b5))))
(br 178
(pk 7 23 0x12dec6ec61dd0e02ee8572628cb69d635499e50eee926c230fd12725a8df64b9dc4ec1f2d0ef8d875d0dc2f9322c5b138870decc182faf21d7124f9ddf168b64c871b9ebb77d7e9eb50bf1124ec5cd7)
(pk 9 26 0xfb5a0c5e5b4a9b4bb80f8bf26bf7ceffd15eadb64396cbb046faa28b0b6690c2da439cfe60befaff85a960c4b6a3ea519daccf1b49b3649cf12bb897af8b574b616ed4b3f921c59bfdac43911ae5a539eb62f419ff57e2cfa96af9ba5c4df2e9adecfaa4bbc382bb24fb1a5d5b10bbe39e4cda678ee6396bfc8759c693c7cf0bf19a5c80d2243231db2ee439711278f1daf3d7544348e7368cde7857e2bfcb8893b12a21a9466e2ffbe33ebc5d266c233c518f146ff2e8ddb6ee90e5b02e8cd86c4bf2b3981bba5213a89a42f0d5765c45e13b0bbae7372515c6ebf0ac6eda4b29790d24ccf3ebebe288af3a9bedb73bba11aecb6f61be5b023feef87abfc9a118ddf4a3af738f69b13316d2d1ee725af9657e02d1830d46f2727ce79eba078c27af56d8cfc6bf27c8724c08ba692e224e7389d2d5b23c274b8752d8939ce2d9eac24065217d8d7e347ce3799af10f7eebe4bacc185b49d7807be03b4ee4d5e57dfe6d590177de380619996c0659baf6d6124660c6c93e6036dfc89dcb95f9c87933d80893ab7874f))))
(br 181
(pk 3 3 0x46bd8cdd)
(br 163
(pk 9 28 0x10eeb263a90e0ec4a0ca6b48fd1b9a533f09d5b254d9dd09da32ff9d704376ff1ea0cb55b212ff5ee184617d1fb5299dc438c2e5651f21f0df61c048613a3eb2a707079bfef51f3d0f70d2ca6611dd696a7e03b3c82ca3688d37f300e5e4d71eda95d365aad1f8d211a3e9a530be6f2b93ccf269e4126a5a96af29baf045f643e0542d1f29923f4ba6ccf0ecc233b1d1eaf4be4ff12d735dadfedf85df63bbc5267d9e8bd64679bc2e8a4f4bbabd64a7bb24a196a2701e1d846b3674b8465807b537bec774185f6fd1564d6977027d889040ac884238f2ff5aab96964c2790ec44056a962135a3cb42319a6c6a6ef7c6b2ec8b4949bf28a7df9d21876c39ac83a6afbfcbfcf52e1dc89d3cd8f23549a5d2d685ca67edf8f2614be519ac45bf1f846d18d5159da6cb52e30cbb537)
(br 171
(br 125
(pk 8 23 0x3910a481f74ebb076fb5ac137a0cfbdf25c88bc979325d692ef161045bcc27705eba7e7892476e46fafb39791147605c762b937e48b6b1e47efc27de4babb1593b1263b4abf23b93e798f5a984df8cb53cbe8f5158935bf33ac6a41211d9e3f6c59250d5f0dff7a310f8ac9b1e25268240f10acd2fd8b5333793d2718df767233eb79dc6f8317dfe7d5fe43ec4ba733da328d7621b91dc624eede47911e56abe9765)
(br 96
(pk 6 15 0x1d9bc24a33d1dc9a11610f66b83bd183bf1368dd7930c78ada379d397423d0ec42835763abe3559)
(br 177
(pk 6 17 0xaeff30913bce6f1dcd1932d02aed2abdcd15d048b03aec5e17a9cd21a857e2c6bb601a78959ec38fdbf)
(br 121
(pk 9 24 0x1840914f1f76baaf404c5e70f5159dda85b5c473c78ecef90d9e5d826ff1df4341ad7276858d27357168f5e48f14edb33cf9c7bc8dd2b0ec6f0d75d969398f5262812cf5fe0ff47cd7e730ad279bc56df2c034d757bf2090462e051dd7ff7ce9cf219181d68a924933867cec07dfe47de83d8fc667da80f30814cf34476bfc9e922b571e4031e5ec55fe2f01eae5a8ee99ceb00f9d630ad2f4f5bf650cf01fc8cca9f2b8b6df84be45af2576766533c3d1599e92fb157a2baeeffb50eedfd27024e9d0ddf1599efb478bac3dfca54e5bf533635fe03d5cb6d40928c0780ff99363d99abd7fb7c9f4029f4527657fc8563de84b5dbc5dc4ed7fa28ee671e56a17dfe6f654f923c61c6650ecc7df229e976afe20253e5ac3e73a51ba1039b4564ec0b0b4eede49f4e6516dbf0f4e433ad6765715c76f9af4cb6ba3)
(br 117
(pk 9 34 0xac8ff3d897d26dd40ec384eaf7343322d8b49b5299e01812822b61184bc097d1ebb5e2af9174615da34aabe05ba9da0219a3c719322d905b268fddd734d632362ca2af22c0f672d5045eda068d7bd3f393f759323cb64f2e26f22ff23cfd8dff33919bcee773e0c07ce476af17d8955e9f27dd80eb5e9763b5dd511ff00602ba8777dd9c2f2daf46b290193f98de61228bb8ce0ef04855f1bfecae49e8f9cafc184fbf252177d8bcb5c5df9cae2d987a70f43cb0c12b9f5f60f41c784210c18dae6617dd90aebd452019c9f917ddd3cf38e51617839ce9bce715b08ec4a35496dabec65762c7cdb634b16c3cd782b36aa70574d3b4055edb27a4cc23b30cfc9e8d4aedb41595d8bf4f28e7583917f9ee69dadb59c76f9a0c0f4cd8b03b44eb783b1375125603bcf22758b5a81d6932ba183b2d76fbd3f366f7c2f24da8b6bb590bcee41fb0b78cb53d65)
(pk 8 25 0x2bac8ee5ab46399e48f82652d56af42f60a4d4e7b690b50bf1e0bf4cd5eefa6e018d4867df886763c86355d97ec2739e4acef98453c13b83b3094ced55ce76f11fce36959673bd905fd3316df3118ef8f8c2765a798f78b442f8ee9a5d494ad6a5da0ab8ff183889c243f15edb0eaf227524864f19185a3bbec5a16f933cdbc727a4aed891f9178c5ae31dc0b21b7ebd8f74e0bede8a57fc8fb15f9c8b03e8a3b41926c2f98ee3c8df77f7157c9df38948b65f8ad4e0778c232d159bd17f21dd945d423c6611dc7129fcf61f510ee8f3482f5f))))))
(pk 8 29 0x11e3309f1e6108b7e6f3ba5c2f95c4fc513e616337a2cb0f4ae2f4daea39e51e66300d3d3b09e618f6d0b58cc3accf22c5daafc1bd7b16f126625bc53c4e47fd5963879519ad642e5731f7ca5d999ba522771e47cb0be63275c7aca6c774bfd450ce08e719abf9a2fc62dac0efae6e34d2ef7c88599984ae1d9b545145e924edf30760eb48666b19ff575411f69e246bb10b9df35d4df5e5db3b0212314677bd0ee2d9d3c9b28cf41830cb5fcd39a56d26eb6a1accb6a7fc0e6178e2eff)))))))))
(br 163
(br 174
(br 137
(pk 9 30 0x53298be9b3281c6a5fe7e4dab87f64576fd642f975cb1669cb92d2f14430045f21b7c5d264388f8b8646272fc262469b5d82fd9073e9eb7f9ce99866725b925b087e9aeca258bc506f8b8bf246103e388b2fbea54f272730bea6b4659710c72710e9dd6577c26445dc52eeff83aa007ab766541cbe430be170d272eeac3513d24cac341a5faa7903c10715da4c262732aeb194e42fa0803133044cb543f830bf4cefb9a24617cdf47d2fa9a0fd1cd7ab3df959aea6f9ca5f47c432255a63933977077fa905f14e4347cca2713305e580589c87369e52fa4b01a5d76dd05eff05f5fe9296362d2289c36a437c5d06c49b4badd92afc4b8f85a3d0717d1e396105f524bb292a0e0b12ff77c941710c765a1d47bea5f2ea4457539944ec86cf05d714b8b65dd25be0032cd2d0e39b2e5f0dcf734db1f14f2e015255932584aff10e44ba90e5a96e6a18df115f853c79be431be2f9b4121d10effdb00b96db21a4c737f886bf7755cca27188c4e24a650be52830e89ddfe49c5df7c952eee977b6932ed495eac6f8eebcf0065d44e2326538d237ca79209e5f27926952ee479f594e486b2bb0bfb6297755c13eb8800eefbbc1d37f)
(br 117
(br 115
(pk 7 16 0x4b5349689dbf5492249a903a2b7624dda4c3b13859dd91438c243dae12d3b202eff4dfa3fc2af598cf5524c52dac39aa6b497906784f6bf77e9480347a9b591f6ee93552cc526722f8231f8a3beb31ca9bb57)
(br 49
(pk 7 21 0x1cbcc120cb4785f775cd6d92b84df98985ac4f898c60c293d4320ab97bea8f83a17d5e4ae461fac9e9e4672187629deb1e2e7b5cd775bf2cc5cd6836d81d22c876b59aed1e93b490d07e8dd3e9843a723f4d7f50f40194e5f17e4f57098d3be77c96af076221c909a0c94889aedf77dcd0d0e287579cd9309bba83ef)
(pk 9 24 0x989f4ab3625263aa482fc1aed2f8eeb5d786fd78382f1e727a89343e29536e95cdb1a2759a119eb247e53bd25b7c0bcbbb30cd6358030baf47f5630ebad84a234b6197600d693d6b6210386fd24a9bd413b5bcf03be8df1c8f498fa186b039be735330987d2fe8145d64b947d0d2f92910491eb276b1103af6d22557538a3849307829dbbc25439b6e4e275a5beada5fee8df5229c88a725a63cf1741e6803b7c2762fba97df3496266b8dfcec43b93b9edbe11b63b107cf53e0305137637ff220b7c6bc584e5222fcaefbe1054e29e9f758b2e06ef8a7db7e4449e07af36c23edf0cea8df4a4f21c144dd8289df8d7cd1579a92270e60f7a9c92db251a25a639adb53911b611a9c9ec4a986613b175fed1e790f7a3ba8762db6272aab9eb80cf56b0d4937d0d666fc9e1186bba62db75453c921d2649f7c6ffe46f853923db07c7e64d24d66f84e863596bd985ebb8d7cd1cd824113823c58a7070692ef55acdfcbe62d5f35c82452621eec6b92cf0a78222ee90c335d42e9776d81c2762d76c300c90df92c584e4197cf2ced4ef7da9f1b)))
(br 112
(pk 8 30 0x47bd4b396fe59cbb84c2e2fe67bda9771ea54f547eac7ad3364d8d26fbe1d7f1b71e1b567abda015d72c4e36c36274b198b49bedb7f558f4a43a07af25b1098b955756e9b6abcec122fc1da6c5b1e2709e380517c58bfb22ac7a5c51ea30e3cb43b8e35145b64dda61b44e5f83b1efaa68a976b8c035bde3be99f934491747c1a3d77eaaf6bea281dc2535397e27f3c8fa5df0ddfd24bbd14c17b4a493ca5067ed181707c035903de94902c5c9e360bb9399e4a668c1bc07c3de395b0410c019bf5400962e18fac88fb27f5aa273dadfd79eaf6cb14afc965fc1bf9dda6ceca78b1fc96bf62d560f83daadd0981d47cb2fd4df493542697700317ea46a1d9881fa41b2ae01801846b48e21d317351f4d169d1c16b)
(br 87
(pk 9 30 0x56c21dd44cd0ef3d2f94b6c9a12c048a9d2e0e313b602349e08d50cc9d81dc9cc32601d262ebf0aa96ffb6c32787faa436193c6846acb8934a6cc7f36c5c6cd4cc64f2e2721c7f19811cb8a00184f75433fb9a9321cb3752e0062161da45a3fafc332660d2725f967e14efe97f4f6a506ab5346dcb390e8fe2e8ab3b7092f0d8e2fe5c9a523f8faf41a2d960e047a265ddbe499843b05c44fc36dc4381fa48f8086a37bc6f86898262d5fbbe0c21eac43b6d6929c4e5d4ba8ce4c27c27229a7b57e4a25a6dfc7f5749b6c7f977d63989493317e0e116d898138bf48df77c26932fccfef0bf7f6dbbdd225224d830bac6653b0c19c50da5ca52aaa006ad81c952252ee1b6f7610dc9d806f3c330eb3b2e26eaf71d6e621325419de9a09fa4c031f85de793dbfab5a4937f29c5d81f5a3d5fe4c36f6896f5f47a49a780fab89f0621b741a0e13234c552d138279b086fff419a52904e3a0b8bff51a2a91a613c8a5d58c21a7a008d4d05edc264b26c5fa5ac4f08db9ace6f49d20e4bb113d84ee94eae016dd6987062ba925fd0a796e483ef821b670a79fbd54c89f6c92ec4e44fdf8a52e341a4277e1844c52dbf397f65)
(br 78
(pk 7 18 0x9e44675bcb42de792fa4ab53308d25774172159a11b0c6781a2e53560ec14b3bb541b4cc174b5d8eae1059b4c20d5bfe4abe90bfa7de7e1f83bfb643bb2c8b59249705e7a16fab34ddc23015377442c365)
(pk 9 24 0x1dd800c7b401dd9a8b499873776e15f860807bb55ceb20d772287e35df4caa97690e71f1b2595ef41a96d6111d8bd96f3c23279aca5765ab2ef003b5c16b9f8deae5cdf06d362d6ef79462d091bf2c178f906ef2dc5c3a737d04968de092c96352ed60038a421cad038b6294b448b9bd53c95d141adddb967a4072ec69cadc89a24abbb599d633ed208f7c240bd57d59290fd5cc608c457b7d18f233a6d15680306b4fbc37eec9f1b2a8ded716a59a262b58b200d942bc117714ae44fab419d922b5c7cfae1066360ddd9055ca686721fdb8696e44f27789f0730a9add68835473f4952c5c176b6e82c0db25ea5ca5d29b33d56c32b86acb1c53de7e62c062086f54019887435bad8e5199e212f528b835ac5c6e419f866774756e41652ed89e48357250353c9b3f475b9069082e558dc324b584628266b41f3cb488c111b92cb8858663ac8d0432e576211792ee28218ad72f8ae553fbd2cb018688397d54ffbf44955147e2ba285d4915ad6e052bc8c7c558d9669985d20709ca4341aae3ea0d5048140e444211791cf787fc2778376594176b6eb27))))))
(br 139
(br 124
(pk 7 20 0x21e0bc4424edea1fe6109c0a8daecbd2ebd1ed971843b7605adcc52dcd47cee0bc74e6620a87657cbd91665d8e6eb5c62411b814eebb47d7a43fb24cdf07fafca355a9a540a2f5da3e82977892d492cdc42b22e47c5)
(pk 9 29 0x18a58bd872945c320e99268b05f2c8d6b24d666717e1b96bd1ebeaa98a99801a3ad6e528aa786ef35c781790f9ea63cc986c0bc860d35e3fda2bc26ab09c674153778fc9dacd22c16b3f34b82fb9d3e605c27f3d663d2a3d31fb0407057519fcf39945875ae9578a5c49f9e2f4170a6c078be49deaaa55e2511735a982ff792e3ad4cc0ab35647fea116af3982a6533706b5948143fef21aca4de2c20994827ab2fcdf57a5dde358369d62ec585e0a0066fa5d0695c311e434cefb34c46fbf013c7f7d2a6ffbc6f7609a6c5d8d0bef698a3acc28a9bc35515fe7acc264a07cc5146eaa5fbed769341c13b86a2f0ee7e02c3aa8a60d1f5a40fec9e8690e79578ee02528ffd014278241960d6b2ca1954133befcfa03e77298dbb2c9ac27014ab84364357a5d76df8ef141791e2796a6af1e52c68b8832c83dea61a45a998840ac1949ac7717c1c2ae9a920daddf5529f78d67a4185f8220d4a5e4c0560a7c834320989b821837b4366121a5dc29617e28d6ef4177cbc358be523bbbc1f20ab9de1dc6bbe575a48696f547d7bf61dcf56b1befc0d72964b17cb894e4b1efb442bb7d8bc9))
(br 153
(br 119
(pk 8 24 0xf6b6c3a963f59a16a1bbe26677c1f4eb6108bfe11833da2d43c3186ff14f89df6da48d8a22324abdb616fb5dcf618ea43bb0e86de217d7fbbe6061189ddd1556b91e1c21ad111092fd0e22d3bedb1390ec3bbb26832bac9272c8f07cbb971b8847efe172ceaa1739dd99e9249fc86c943bf6be634967b3012b90e132ef6ddd14c18b3f6e1c5277c8bffd9b61192e655a2124f0c931b7d91617f1f6622cd25736eff099760f8de7acb85c3d5a39e188b1bc3893f68b516266539bb81f2baff09cbe2ce1cca52b337f88a2db0da4de23490ca7168109c90a45fc7875f32166e724fad23cfc3711aff2efb9e7b49fc3047e3066dacd87378de7717c837cd55672cc985fee9ed499cd876dac9485c6a92571bbfd3)
(br 115
(pk 9 30 0x1843a4a9624726c347d647e5fe22d840fb0ea9552c457ffd9df8323dbf970978fdfa4d64f25da4d8745861499170ad73ca5d2a9d665592e3df10a5bed5e8347d873625c9aebdf0d74521cd39ceb970bbac33c926614db0d6ba59b43bf46e2147c7eb2977d9a8e5072417573e63097559d3eb304e7125133591df22d868facd2ee4d1fd70aca5c78efc7bdadb4befd2493a87bb5788b6508f3b6ed464c654ec5c70e1ca5bbe8b578b91e42b4491cb98675a3502df53677ea9272e1d248cd5f761752499c29717fc990ee6be645cb0eee994cf08c192ac887c42f92e27e4cbbdb0124fba2125df0e4bc1aca2845cb9f9dd555241b6c5f1b92745c49d185cd5fb1ca0db6b2217d61d867b5f329c4fc2cf69c49e1391e69f6c85a1f2ccfe4e9ed171e548dd69b6f52ed84bbc38dc2fe27d1f568e22541c986c3f139cc97ee9ddfb0b927b727433218dcd472bfc955c5ff0726993611617e3c43b7710a0c94bb734cf4190e51775861d25fbbf03e3537e446e5216c7cf2ee99efaf50beef91f5237006a60036dfda581b001f086f761d916b323fd08cea69754427945bfcbb53922ce9b67706bbf16b)
(br 95
(pk 8 28 0x44cf2eecc3b4795401b86ff5790f66bb61824877351f4d885f4d6b52e29dd994d422e49ae2aad224f1ade8c2773d3cb55e11b0d2f2cf135e1c5553bfd86922121d2e3641800eff4ba6df62883bfd4835225d9b9f8e45a9222d95dd21cd64436c394a2abc4e6db9a5322974d8fd1f292ddf94d5c41b58be618ae07cc19fb6e9c9d05f2ff963f4ba6c7aaf1bbc4aa945c60338411d3bfc270b85f1b4be08e0c3f08cb307e21f9877fc983f833929550bf2741b08ded9629d66f6bbf761dc2eb26a223297fb94b25912b85c96833f0297f8bf242a85cae17d276d2b207c7ec9d6c1)
(pk 8 29 0x419b7df4f27cb8b0eaf254d704608c6c53a50bf4c5fe52d677c8a9891a4c2f95c87430889cefda4bb09c7192533beb23f04e99b803249f52c2735801aea6525226a08b584f165a51ed6a7bf419e47a3b94fecbff9a7d138a5babd7aa6c3796c71f81672354b95d170cbb1ed3884dcd62c8abd86ef9ac4a0afab2df95d2c2fad10c06eff1197fdda6d277e5a3511170efddd905c4c4fa6c32b94c5f93a0df0c876dab63294e5c5b6f124ea2971b3a780abc77f6c2756d4c48d5f76832ff0fc46835906c5f0b88a2a9a51269e83537355b79e3f590bacd28d6909c94d4737be13a9c91df2217d6c1))))
(br 125
(br 117
(pk 8 24 0x7d89ac5c21747c874994ec90b9624d67f42e4384cbcbb30e6fa6771f6ef21d866e8d47ca75ae96e149c94514d0fb8494aa171dc420f84dac5d8bd4e579ddde02c709a999f74d260e2994dad2a3d639bc6baf099dc2ffc87b76c342dc8cfae56bb84fb64fcdea2c181dfec7c8b2485ace8357b13ed521f04683314a2d23b8e0bb84e57a666ced6bb124e1622dadd27451bcef2d2fedf5de052beb64b2d0abe405b3bbe67b0cbb8324a5bea1c934ac747e7587759a4898d6c0604318361b1d1f0145594d75e86f467e69c102e07605fbc243e37f0e953939a49758fd51ac2ec333c774b45514429f261b6a16bd4eb68c617da6c7df976020ed3457f)
(br 115
(pk 2 1 0x1de6b)
(br 102
(pk 9 28 0xd31d65769b42d1f2a965b4fcc38e95ea30bf2f8a06ad2435799c0a6f9941f06e8c3c8b8a18bc6cb5af131c6dbf17e0eb085efb0d46651b1caf1d0bc6d24272d36aa156ec6b9954e62819d6d7a5edc887eb2551a43a5c131b41b7e3097846dfe81b2f06dd9541c5a67187a733d0b3475e2d1980b0fde268697e6269c7e7890b49b332be93567bc7d65518f1976f96761d5512342d9d4a994046ad20eaad95ebf26e9371c7b5669239c196e7ab420581fcf97ceec1ff790b638d1bada55b25199c1983414ab657a7d6eb3cb75e98efc098a0d6d87e0afb0c2676d38d972edba02a525d46fa0cf9f207d3c723d4b8fcd3e8c8d309b78d50ec50393b7274b5d81f2fc23ed22b080e5a729b22d9b17d4b92a9717e8709be8852f7ed67d2291516138f8d241a6d8974e5a6ee38d381c69ef2ee496e87cf6b92bc88bb41a9d28ca5af1676722d97931ac677dac84c9366c732a5d1f36b465b2c7b50715244494de960fc1)
(pk 8 27 0x24ca209a088adc3b2888629645dde18cb25db8cf2f25d510ff426118229c1f78aafcd9b5cc389f172d41aec3f0f9a642c248586fe9f5bcef531a0ecb6dfec82aa4dd9117300dcbbb1784c885f2a77d331d2ab46f178489b458bc5a5ffe436e4e8fd9075bb2d82779dff40386644bf09cb17e1263ad0359654aa3b3e9be08b66c1f169c876aa32d302c21846976b52e176b2581b2e0c9728d7e822d21d07bca6c24223e674b109297ec2737343602131cf53624f90eeee10a9f23393449ddc0e3511b3a5a5f21d6ba3f55643a9b4b980c7603d9f14f5bf))))
(br 167
(br 186
(br 143
(pk 5 17 0x7719a0b0912b8b6cc9a92096fc2ef12583b0c8f6f56d7514d5)
(br 116
(pk 6 21 0x3c4f2ca40fa28660b4f886de8227d4eaf251ff7ebfc5e6fec9bff68abed1d4e5f64ff085d67326a664581f4d94ef6becfe9702aceac8e9e28f5fe9ae5d62f03ef68d)
(pk 9 26 0x16497fdb671065be914839661222b613d9cffb986ade20ecf7f9de96bffd4139dafe28b12f9b16bfd5b09cfe1145f2700a4e9fd8b56df322c2753a7c3ed52bb99fd2d0c135fef57795d0634825b5e5a5677e06c4e5a07288998276f801a6b8bc757cc0f90d7fb7e1aaf0ce4cbfc0d918294028a09ecb0cde04f55fcb489cc24f4bbbd3e8253a28664b9275d4de2782b665592f68c20a93ded3790c1f96309e765bec74b28a7f732ce93bfc56e4d291e7f28a6b8bd8607aff03e09257b52f7e7112c0554864ab4fb15bf08a29cc16b211af2a8d41aff369dcef13e9396b26f2192c86fe19848c9fbfc459704d637cb92ecc05bbd2f7e49accd6ba94efb4be6f6febc49cbb94e07d7f8ddb2480a9deaea4ab043a2aa79252b7f8ea45845fe9f0924acd4aa5df68f258beff1a146ff830a40fd58a77875360788a3f7e1e86a4b5b0c2881b93b306d73d1edf84e0660fa7d0670fb4892e4a4eaea74e0abc493b66a52e6b7f20c8f5125aab0a4e92e29dfbf2526a0abc2ce3c25552613578f48869ad69ed248d3b84b261a621399d1dd1e1130cb23cd493134b9275e04aeb04af015a3fc57db7b9)))
(br 176
(pk 6 24 0x3bc440e6fd955b3b41f599bd642f88b6dde363481d656611652aae2727e6a484e24c6c5f2eb37702a2296094e038d41a4e85d6e7f)
(pk 9 33 0x1dd3f9bc614b87fa7d664c42fb28abb8ea49b6c71774ddd25da1fc8fb423bf478271575088b3f31304d49da974be39fb4a2bab7c615a06ded5ba2a3d24b8ace44ee1265113d79ff45591334787faceb75d40184fad24c4e8a3b85f5fe170dace0e1c918317f8151a4ed21c98ff5ebf23abbac4aceee7cb1ffbc4e1325bfe27ce9c5c6c9217f9a2becb88c249fb4dfdf92764111fe00d7500b4fc1adcdf93e0e37ed702498df110741e2c0d135fe7695bc59baf528b6cc21db5ec7f989f22dbe22f018f9a2c4e09c095edbe4e09b938d8bffe60f872276d9458b49f6b5811fcda32cc98275a6ff275add16586596af13e2e217d9713bbf305c5f2502797ed2cd2e7715e2edf03e256b1c9c2e2762cb3f681f2597c4fbc52751e912212e2e4e611dc97d2bbcf5650bf80c603bfc0f8464f77ad234d9c6c070baca294be8eebfc2f9bb82e17ca677f88db611af089481fbc930dc91258b1b8eb00eca2716745ae22657a5cb445df0657844bfe4e8d262750b29c8b3692c4af5d5b653b0321f1c483b492be6aa1edb8030ef830b9ff5fea20b8d82f6e2dfb5ae8a6b039840c1)))
(br 90
(pk 9 24 0x22300d7e0d1b0cfa60e8a6b11599dc5fc101f0867768d07db5ef106e4e91e379dc4c1bf50b9ed0d9da5321f0d9dce4ae2fe3de2778be0dd98b7d4438980f275dd0b4274ece11828b0bf1a0993b5a19987224a05f0edb03d787f8446c291a5e41b793005f6c9d04f262d34feca6332545f12764d0e6d8dbbd5ef135bf8af27ddcf6f9045a6ce07c8b2929cfe3d49d3b4f6b293eb6989f77a0901a1cb3ed94dc94c43a9ed94ff25e24efb47f8352e2f25fdb131cb6c87c5c1bf8e21393b1fd3e9b77abc150da0c395fc9d20e0ace21308273b97103ad717a687ecd6a60430f36612764d9dc3ba0fbc3bb28c29f7a8dffb20c9aff13194611dd80cb609f644861b3fd781b611392679f079383683b31fc3b8ca8f59b7d68ae5b0422e526c061b458438eaeebbbc981c5e2103e7f170ee7dc1021dc5cf2b90eb5dd6d808d492368f4149d17fb47f3cf2184ddd45412bd9bf22cdcc936c4659909265e377a66072dc9f22c2f9cb6c2ea701d2444ee30bda2ee09597cd9ad16b6c9f83a66d8681c2e9b5995eb4e4a62f84c7b4ee4404fed7f3)
(pk 8 27 0x9d261161c17a889c3483024ab7128ceecbfc1d45f064b2751e3b9063a1a5db5848d164bc599422272ffdfacd262604f6909b7cbfcaef11dd5dc26e6b6c9ab70d4d8f47abfaf5bf2d0f6586aa91af0243aaf91dc49bfea81a4e37cd3cf08fe8234a09ad24c0fb62ed5edc29db77fbc56566f3ebc49c181827d4549d4909ce6aef7f807d4e440472ae931fd9e3f23c6a082349fcb085f0fec21bdf8e628edfb4dfd332ecddcf6af63c2fabbbcf17d98df926ecb5269f7b4af067b4c2773e85f1dc46dc4120f6d4e3b8fecd3)))))))
(br 165
(br 139
(br 141
(pk 9 30 0x949b353f4d7288e203f7d2a4bc031b6d2f1b28f9e52ececa6ae0be57c3e6f12828aec3b3c17c17c7738e1817c4c6d96b25177e29cc51a5a6c0a3d170d44a17e6bbb9e1d60c0be7b6925c9a2985e297048ee6f1267f5f15d2d14c2091dcdeafa0cac3f5180bd6ca717df6afa92be24d5e0c166e3df2beda77c14e71e02de31f17ce75867977c3db519c977a9b37a4d2e2b6664bfb29029cc3f3b9848357c3b30b442fa2a5ca4e7642b6d184967aaec4c49433098ce9b33d26b528d2cfd8b1336669273a6e9b52e57479e586ef9848adee435159cbece68fa481c3517313681586efd509e70a884c7717cccd8472a4ab641dc5f0530ea6515eacab8c7bfde7b478b9688d4252b098ed8f31212db0e4eb9303987b51282862e494161464ef4611846b87c9b4dd029bd272c10a54bb25a52cc2bd2e24f94ff60b8877296c3abe8b25a29dc8a53bbe626b599259e133c381c2706ef37)
(br 136
(br 112
(pk 9 30 0x1efd381e00d1e9726091a1f0eb39b62714f4c43e8abba9988535dddc04525b1cf001d9bbe49e7056d4ef733c267959a1d54b68ae749bd5dcf3fe2ed9d2c0b2e2952f2cc5e9d8e2753e0759d2a720d4fc1f31551cf010d71d514ee02a2f78b93aeb0bbb4519a4fb01916b381c055ce45aeb3157717bc4da0bb24b15ef3c1f02b66d1b875a6b84e387d5553e924eddf24d9347cea64b592f6884bf57093b0593f151ec9abbfe477de5ce4599d5980a288473c7672303fd3f2627d24685c3ce61c2247609ebb8270701066db255770031aa1c45876c390eaee027139ecce72dbbf6a59ad5e2551aabc2759aac29f91fb99e3d68800c683a9e9fb1d0e021f87f1f67653146d1e92887b76fca58eb3963992659dc62ce60a39b6b44a6c86e9e87b1f0a86eb7c873ece2d9164f87fa54157f638ee3d1fb907a5be783)
(br 119
(pk 7 17 0x3c4a66a2917418fb1772953157caf90e36d0f6ac37d81e2f035e5b095fa6f1419e92e43988bec93ad2dfc70cb9257c925d350ccbc9e57eda98a44cb61783e731e87e62e9c57d8b095f439eb661a74db0d99325cfbb20e36eec8718666824f2171ea4da936489e75ab1c7a3fb747f0621d6a97013cb0edb3f9855f31eecb8cb2b)
(pk 9 28 0x11f2c21a1c7f23d0c148a81170ac7fb2e7018367604e2e0f8fb0c00d9d99e1709d8e59fb03e548364e5910e8c3f5b84ca28fb0d9d99e41bf9a9bfaf96433a6e3cb32ab36fd76935ab123d65cc79021b3c256c347c7f1768a54c55628fe3b07eaac3433132767fbed2a7a3133d6e730aeab0c043dc74183b3fade28fef23fd7c0295cad78052b39a3e3d9725cf557d1e979303c178a4785d2e07efc1ae17524b8ec43fb23e5419c184c8f3fb11fcfc21fd4f5c8c42b3f4b610af2b392d84e41dd87bcdadd86131e9cccf2b10f66bbb381e1dbd4c22cbfc7f887eafaaac985e296941fe8dea09cb0552a8f4b929ccee3dc1493721e5ca0cc5a185ea32bda705ea84cad8ecec973b8f4cf25ef88fad700c8ba27336a5d24add53ca5b0df62d92c4b8a7a92aa1d92d84950c96056215827aa253befce9c97b51de6b86a29c67964a2e2aa1d78dfd5049b58e625b9fa2b3b1dd1f6902e86bb59a5c3d8a831dc7ee433e0db65134e795785c94121de580fdfbbf3ace7619bfdb178d4948b1e05af8da49723d0ba5c0b253122df6cec0a1df88cf25028575f216e52e92d15a80faf7f37)))
(br 116
(br 82
(pk 7 21 0x4ba99301313c927657a49370e7d57a2729a51497a28849b935b95b0190e57dd84e53ad2435ae8a8f8a656bb073dcc7bf8a65d47cad2897effb96c1a49959cbecfc392bc581a8f9496c7e0793e6f593d1caed6494a56727dea49a1c5e3d5ae7910e0f885141603e438bc5f)
(br 112
(pk 7 22 0x27723f6f2329d177c2eec3a9c93c73db2cd10ff1d827b395b9ae071b76ac39b7df0d73a80e47d2c4e53bf3bef696c139b76ac3d331b726aee9aec72f5e45ba63121d8e52962d83e158e7d4967bce09db6f6a4ecc297f1fb1dee15003d66c06a642aa73c3b73a4d9a4e965b2f)
(br 97
(pk 8 25 0x3902935d25098276e2aedf776394894fc578eb26a20ebbf34843c9e1c6d8a6d4018d1ed931ecbe6fdd3abba6b9bff68842a49ad6f4db33a574bac84dd39bc3e57a1df38c3c9bb4935507fa776701ffb3da7682a7b56f8b09a4cfb21c165203a4495d895e84c67c38feabbf4598e4d8147b656afb39c33278d29d8156f03b164396c1f2091d56a57255c8e64dc262f7e7da3f54c726dcc514de9f6dfb9dd8fe2b8f5ca4c0ab2c3478e4d5541abfa51c9f936b886a3fc737ea4211a62c421dcb2f24c1dacf38a7512d4b6452baedc8e6f4b54588bfb129cefc73da90d3)
(pk 9 25 0x392c7e6881d74b668d50bd4bbba3e7db0c3535d87275c2d6487601bb9e16ed20d6ee735513af4fba6930fc43a90fedc3fe128c93968f8a70d2564deb5ce621f52c9e514535445cb57928bc420b0fc1fe89cd4c68370c04f3a2b16f7627adea3e23ee40ef75ed529a500e13a194b16bd28e5da955ee732b8663757cedcb29b537a5f28ace455c2793bee535ca4b625edefce15a838fe5c56638ac81d5b5594947da1e5fed237b0edb7689c960a2ba553148a4c7dc27378b63730dc94ce5fcf68f3b65761e59b6c9f442196dbf1f8981fe2b9ed032d2aba891a1993a5c8fa5a6d5f202fe4d9eb2eedee5e9f896198c8d6695c3b4aa5ce414734ca6964c721334dbf9be65b1ca47f052f115fc0529533f1e5c9cc79139a96ae7288b676b6c264dbfa54ae70faba704e5acb92a3b7a926a52cb8ba73f5d83bfb1fe98f59b6f25a4cbc53070780f1e8bd5b534b94e18c74b61c050db88bec8d8f))))
(br 171
(pk 9 23 0x393157d64ddee517a8dfad70fdeef87ef75eb0ddf0158866132884e73573debcb3e21f9dcde1fc51cbf87e3d6fc21370af6c777b9653529b609d24c37773bb83959e41df1d89ab0e39c6978a4b3b353fb0e2f69c62479fab8c7be084fcf4922b84cbbdb2b61c5eaf977cfef11efa8fe1dcf5ea92e4621b9e7a15d96776a364d9f5311ba248faa551dcfc370d4a31792a91fa2584d1b74ef1df7e22d447ab7f245ecf0f59235bc738d13068bd25c897b2f12509ca26f5798869e8e6f43f7a89ec339ef5723c7e491f8d419bcaf9d80557a5c95065677c1e350aeac6324aadf929445edbf511e6fa249d79dbf8952e3d04abc16cac0f28abec9bccec687bdeef9647e3d0d62df90fd85f05f37ed38bb778d5baf5bf311ac918f2693ea178ff667e68cf4d182fc78ff24ec8fe1ae0bff9aa0ee738bec59da3493ec3aaabc6aa71a22fbbced17985bffc8e268c856f9fe16c4c0bf6692043d071b2efd1016ec5e620d7357af469dbc2bdf925fc04ce1f964be287e0fc4d566de706f7b1609c9315513c93514784cb35ec39bdf6efd106b904fbe8adf81a56fe57dbcba9)
(pk 8 28 0xc4aa63263f2bf2d856bbece4311fa88ffdf23c4e26628d95502ad74b3c71615856ff5e28c99296c109bac91ee6286fbf014972787085640ab71a84d6643a3e72fb7fc961aada49a7578d426138381a6f5577ba14996dddc8fb2f69ed8a7fd873d1e47f4b72ef479018ff1f1467e1fb08623fb71cbfcbbd4b72de3d2f2623c7f8f4727e17cb8f385796d4433099ff61c0e0def3891e96f78a289ff7e39cd555152c4cc0a7fd875786605becdddbf03b164068309d90b29eb7619bd1f5ea1ddf28b3b0980b26218545b017d9da13abce4a2c39dd1ef68e7363097827ce09f7cc469a273bf05e5625cae4dfcb2d167642dfd861301aa8a1dc3bd9964184e4dda91a20a96558db5)))))
(br 167
(br 115
(br 136
(pk 7 19 0x22ece3cf29772703e074578aff0be4b85fb239e2113e8a257165ab3aa2f3ef1956ff4b80c195eb31668b83df8e717c2ec68a211cf03e72df8ec1fe2f25295fe5ab3805c9d9452e2ba884047559a763cb7e8aba84e5a49c78376c958b0be83b5)
(br 171
(pk 9 25 0x49d1393c690b856aea7499be19bda2911aff62c934f88582ed82b054ba192f5651144dc44369ccf16e86b956166f22521b48b0b842e08d53700f5275a37cb97652dfbdab5c30dc1429ea9561627944279710e3c8f22558e6938f28d2eda6f93a1449313a9ded08d5e5d4cecb8b54faeb6609c53a93542c93a044236ed844bc59c8b123cdc5382849f67aaff2f2ed160bc523d5cac42eaa3cb559abd6a4cdf3108c7337c88dcbbbfde2112f1585b6f1f7553f06e437c8980c09890d6699ddfeba844dc0a5fe6a178152e56b5c8fe1592afd8ec41d9b843b452196e30576adfaff36a4cc71e83595986366aa52b5de2f91e309b402aa6f945c29572dc49e2f221cec31f8c5bee03c44b898554b5e42b55278d2215d5b8cb91ec6ae02deb64c6aac42255c7e185f2aa4d8cc4b49e575278a8c2b372a828d)
(br 176
(pk 8 36 0x1a28910e52ee7edb61a6d3ca2910d71888c2e51a75a16349cf2c977559155f7ceaf5dac86946455530ab71e6d1cf776a25ee567d8a7210d62c237615d7accd92c37189d92ec21db1acca96c96859c89d91727596305b2b216e9edf502c371c95efc2db1ad07fa5a6cf2baacaed9db7e6d02c45544ac3274617b9e4355e13b139be606bb591bfec2313356d8b7776766e985de5b05184e6ff0f2174dbbd54b6722f9ce4b8d5842e78dbb7ec59cf2d7f85b17c6076548c216c2f8f32df637538465c451c49ff739cf670708a3c946915129677aed89bb95ea42e378ff25cb8db12d9db3b03f5066f5478158c692d09c2e343498b4ab36f86f645cf17e4c2b393efda5a56cdcba8030e78ddbcb36f96648cb3225d4d24bd983)
(br 112
(pk 5 13 0xb36342e3cdf4b0df73daa4de45c8f07c8f2b2aaffdf82ea5deb283)
(br 186
(pk 9 29 0x2d174b5a555757bf241816768a1aed1a549f37b945417b5c8fe11a7159850b733682ff6159865c8f371eeae5128d36a4e70b94a57184328b916cc2dfa6b901beded04eb503e6f945656819d4901b9769752d8305f180e51e70c5ceb4b8a593a1c8b603ef680e5b2e2b54aad8f5782ff647cbb7fb609f93ae47280d693795d6a834ab7e1bdccbadc6edb24c567d96d2a2e29b24a2d5c46f85e2bdf162bdfe0bb3b5aee168c9506fb62d2adb4ba2b195fc472289fff69f6f5b323c2e52f696a4ef4e39c502e3ab6ecdd3bd7c449b9bfc7b40ffdb9c751bb068ab5de25b16efcfb5c424e84a5916ccc9f724a931c9ab7ca5d15296fce61a397d9ccae97f11c969b9877fb0957189372974b6f2a89f30cb0713ed4aae137a2a572d15e75b19cc02a5bf5a8e60c0b03f791)
(pk 9 38 0x25814555b1707f8544fb10ec93bce010568c4fca9da9ae6ee6d398dd5efcbbd2f26b28a49bc5843cf031e62bab8564688412dda5b78b12baac93e0562eafd812cb643538b86f392604b8abd655c1724e96cc38cf125c5c3548f696cc23924c08045e3cf6dd46eb2b409f72964cd8d5e0062edb02e48c3235a4a55ef69262d8ea525a77abbda6ee02b4abd4e9774ed2f91edd62ed4db42c2336944a58c1530a5d8b0d0716ae4c36145bfc6d49d108157faeadb03efc730649d13b08d5b49ad58b5d4694a858662b7bac946ef24c934f971250776a49b69856b80ccd4ad1fc23765c975b2c15a193ef69085669cdc961be3c337ba54a3553179369848b116fdde2bc60032d2d79e0c172b88aad78cec04df1efb708b68330a5cdd055ee396d3100a5ad0af1946b23449db32a8ba925c8b74e05b4611f577a0cb8aeab20510f88955e4fad4b8ad741dfedf))))))
(br 103
(br 171
(pk 9 25 0x63b6c27f90184c9e526246d8d11e32ee165feae5fe2e03719a4ad2e5398f5453de635a634eb04fde6a933b426b38d37d5e835aa3ded25c8b406ef0d3642bf3d7613fc274331e2c1c45b59ca2db118ac289028d52ee4e653929c9f0441a4d76f3ced1c5ce0582653957da56e1a82b72ef0486a16a26e47a5c6e5a82686c59b4515e88d049ee4bb7685b4190c73fc472016e4234bb9455e074bec6868b3165382e52e53e37ee45629d6a5f4b81ece2d0f5565c43bb1a25c771ac68a29e3dbf0ef7fa0e8c5fe5a57735ae954b9844f08eaa17de2b813ad204d335ec79bcf2e4358060499e772792e3ba0fc44faf2ceff1bcb7bc03e3c77412babddebff3b9d65d8b6b523e5c11c1b169527bbc435adfedfbc594973785cdabd2bb16dfad66b9104633e5f1581c72b48fbfd15bf2ff09b7ecaba81465b20ff17c722eb74d)
(br 123
(pk 6 18 0x1b65e3514c2c520ab50f6eaf12cdfe292db344242f018a53cbfdbe1be0c125a2972b56fc7778912d4dc1a911086b08bb08c2c1e59642f8146927c1)
(br 187
(pk 8 23 0x3d0ca458cb4d536050d292eeff0f7018cac20dad80a1a4a72d64b170d45f2ed8b5d4ad1e24fb9e6b4515b1a93fd752ea7fe0c3b598272d8d69d856058b97641d27fd6fc403dd85f594bad5bf08d06c5aeaaf3594946291aa701c0709d89b524eec1dce5756d13a03e33caff3b45b60337c937fc5ff7627c1d8c3b12c50141b58351ea40d44e97fb7d8b3745b45b20b60ede59fda4b8dc8b5ea5d784400d450c0710816176fc17fb5a989d631234b8726582a22d7698d646e9c57ae76fc440ebfd844b6103c99154625d158ded62c2f05764ed26af393cb0c5183aff3fe22a437ea42fdd7018e576ba89c9d)
(pk 9 29 0x4adb2896576c66f84b8e0b7e26bcb4abc494880e309274060beba81e281863d2e49d6bec771abcf28d2d057572da4517180c5ebb596dbfc0beda62eff6b26b96ad69622342d43b27c7ac6216d24e64eba984d6050e5b60c341a77209a85f601bc4964be2c44cf013c85f93a62cd695bb7f949e52e36e38897fc780e26354d97fb7b7e17cbb57045beff85c6f9bc233fe5a238c4066351d92ff965febb8a039ad1e271b6c7768a636b47dd422510bc9d14622bfd8ca38b187eff3ca5c2725c8de8bb226f0cca31ff379ae3dbf60337edf15d3426c58d58c2f8df28d931884a37500e465bcf16a52d446dd430a256c69622df28f16a509c26826eb73da329af449b77508a5dff1af01844ac239992ce580c2fbcf6363a4eacaeabfe3cdb118b326c4bda2daedbe0894a1105f596b49d2bb33129065c559a114b5abfc4b959be2c2226b3368900302a6d669ff60315a192e64e232c978ca9d9b7751afc4f18278e2d5e4b8a6f834d6944b22112b79eba9a975308bcdf1193a49caddbd5))))
(br 143
(pk 5 18 0xdd62eec3309abc3295d6dde6e6b4108cae17d4cda9b2902fa905fa6db6395c2eaff7)
(br 135
(pk 8 28 0x5a298b6ad90d3ca600caf1189e17dbe37c1405bb0d3194ec5d5252b12978d62e1380e2a53dff13c1c51b5cd8079b1c7330236b2d6d1aca35363a5d540a2f29c276e83bfd8ee57594bd3368151d65337dff13d0d4b7e5fe80d549d8998e25aa9ad1712f148bb6c94b2e722d2e49a539e0cb44faedcdf622ed4b3efc711e45dacc32d05fc7142ea87762d4a2dad49dbda0d26621bfec58840a8a38a9b083ba18bcd60e9a10185f1ed30543312731a556caddd849cbcdf828e229aa53172acdabe1629ef)
(br 123
(pk 7 27 0x15b1e93e82c6c06aa2f08c9b732c0b3752e03984ee734cd59a07ad20d6eda339ad2fb6f4a8a63cb5571c933530234368c9fbf0bf192a07becdf666e10548f9b30fb08b3a7ea9755601abc309de587a0eb43b8079dcd5555e95636fd1ead9ce6b80f5e97fb7a6d2e57f12217d75)
(br 99
(pk 9 38 0x186eb04d7860521f34e9759a5390d563484ec72d2d64e9ff0d0dfc9d63cb7d8e2733274b90f8ee0e61d6d7fa98866fd7fac96a93631ad6454a652c86a6b9b5bf2b85c2fad3b9f4c33f1c13d64e86fc9d2ec1db68f773c95ea1a9304a6baff17cb2b0345c04717aa08ffb91dce6a413335e36f900329d56b352e5a96adc2c279dc179ad2eb58a955e4522c1f89e28b0d54a4e8f467dfe7b407c52eb0d7133bb0ece6f6a3346845b676c064ed669e45e76f910c2526b57dbd473c55a698e765c8b2b9bae48f4157bed0b5d916354dbda7fc5b49d5ea5f451709e8f00b618a49d52ccd2ee4775a8dd689f07316479ed074f01f0f97fe1899a5c27ca1c52508e5845351bad60c39e0e93a61537aab633d29ccac2d9f96178a0dea4bb54ab28866eb0b80e0276c7acded2769ec06c3e2b7a8466f98064fa63b4df08d8072c5e4a6322dac69118cc6cf6b296fc73655913ce62f8bcf1db148d1647f82f89e37f25ff7a57e71858c2fc9d0cf521a0b23d76e4bbc72ed69647a2f974505e4f62c9f2ef1c9d5fe0cd6dbece52e1a4ec4ce597a725a5387a5aa43ff766b8a5da522cb94d944bb2838f13b8d0f57fcb227d80ee9cdfc57daf5ea85cb5fe158d06b592b185f174d)
(pk 8 29 0x9e666a48b1a3c563494f4dc2b2570ae5cb22e2780337c2731978a58c277520dacc6dd04718eeda66780666652934d0be119bf10387a9dcde39cee4480c7abfc97b257a617d2de79bab519568774d4d964b5f6d61dd4c999262e379ae14b00d354678d6c51358a2442e94149aded6e91666606baaec5b4ca689d096470dcec66e88de78563818dbb696bfca45d69e31b666b331b645ba119b0571ed653349b69ea249b189e27fb7c966e6d8b80ea624e26634aea6b130a7a6bb5a9018d213ab82d910135866bfc96da5a174d06b131ce4ced1333fe9a516da9a3d4627d6cc65fe9a35916d8df6ea543)))))))
(br 153
(br 143
(pk 8 33 0x1a25bcf99866c3b6cac17ab4d806f3d87dbe46e6e8d2a86611b68f249c4a8b5f47caaa4bb96c5a169b124770ee6ff69856a08e4c1b1536a0c6e15e2c938f4d872eea8358b1708635482a7e2bedd295102d8b9f86d6c531aa301437dc3bbdf7e05ca4e423456dd341bdd5c177aa58be45739e58747deab342fa555e4a6e866832d7f096fefb2b4b9b5e28adfa0d5ec3250a7931e84d255b59d548662f6dce4a61f7ca0cb898b419f8be553705dd843d36bdca5bf23eff6a4182a375187e77258de3c8f1c8bec59694ec76d8ac230bd36b)
(br 135
(pk 8 30 0x10c4ec722c7abd291f82a1328acee723c7e424a0b8b635bb04ff647b08ee2b002deadf8b8d54abe6eb0d25b69e4a0a930fe0c3d59c7ead9b44ee75a43317c13c91dc56389263ac4336e0d362bc61fd3ebd35cf50060bea22ea2fac8fd5e8fc984317d99946af78a48e2c609d3c573acad8f4d44f13db66db53b400cb5925126eceb8817c9f65ea976031316a3ec63baa8fd291e47a6cdad117c12610d529b6b8bc73b1fc67c1dd843b50fe2f9476c6abbc5849e7054a33f309cde285b0d1f57cdaaf6d8464a9b056b0fc30f2e56c33fe8624e1f9fd48d)
(br 174
(pk 8 34 0xd149ab6af49d1594ec4a5d757f5d9269e9777b4c0d2b1ca5b61382714cc68fe5749d1e89d279c19e2447bfad26915d252747a00c560cfdabb06697ded4f15d7112e7f735a4e4460e46c7b1d240a1fd8c2fabe3506bb28d892b1aaf50b3749fb625ccc33a2dfd1520359358d2790be2daf8567e57618146ebfd2745a93a6a0df68f58ebd16a3e5ca5b41806c0c48c6acaeded33ca5fd9daf4dd1fb0c9f5698954fcf1d4259aeaf90ebb1272ec46f3c333755b579c415dfcf69018d253ad295c9c975d43392630d833f2045a57c4913a20dfc474ce78a256b24eec6b439896894e3fb00e4d7a6eed8235c468c938bcf57ab64f4302e97163d46801b6c7562c9989f87)
(br 119
(br 185
(pk 1 0 0x51)
(br 220
(pk 7 27 0x1335c9ded922d7f61f30325c97930aeec2647ad3da1da18b700d7f8d219a8823b3bc0c771f98193ec3049f993e7066c4eb93b121fd9a3ac4fcbe02781ddace16c4634a9c8a968ee02c0359c2309a6682fa8ed8b35a23dfd847e523d18719ed2d599dc1df6e6b910ac5e9bcf56cdd)
(pk 9 35 0xf69edbb21cbb1312b982e22493c063f933099c1989c714506339272e23fa76375484e021cba9f9c2e8b597d899971000e4d665384e5c4662cf3b192714e8621c9e71b85c4cc2255dd35c934f989d11648cf68be49307df67686775129c45d4a727e4ece256eec492fc9c1da89d93598018e23f89c2b5fe19981c9727624b616c95c9c0f9a4b301fea72d85bb230a5f59935e33516c62eb8694ca07fc984ec64ed1fa25c468e34959c8925d3ec49f62d9ea3d2d49116776265d67ed0e63c49ad4d778dd4b8a4a5cc299bf93462f98deb7ff3927675124a5d266503e3890c4660180078c45b0ded925fe6945544c68647bfaab938c6c29527760932b975ffceb2ae7e494bac3fcddcb88e2bb7d85c5b0249b93981913a92495d65f624a77d89fbb1da5b3f2724f8decda209c9fe72b82322a96cc1828b12768e222b34759819587128e1901844ea529198d21db262d94889fa0c9393ce1189d3059a44b88663757df62b7f1dce70472673cbaa89764fc54bb1341aff1fec85fa61152ba629de566056ff4c7a794b974cd0beaf688032669fc4e3ee98bbcf56cdddb022fe957615)))
(pk 8 29 0x1ea5feaa93352ab3d8caeb2b5dc24b0ad76e441c7b585679c65feae944bfb6fe5c22e9ad2a968ff6fc89adf673a9b47cf25122c375fe3f47d3673ae4232e68cb14da749945b69661d7765524d295fc461c5e760ad4548577396bd528b823ce5723ccfa6af8965d1f12b923eb4a70c177b6bc5a93203175151245a6d8d99a8981acf3a0cbb4f08c48c1561db6af4b0242da51793a41944187193ef56fd5f2b8dce47f4c2ef162c154a29a57a958e54896ff210338f2d55294ba4eac89c72b388fe73922c0b61dbf23e0d54725a96985c4cc5f07695e0c874a1cd2a5ab614490eaf5ffed3169ee4e1990c9d91673c93db8712d7c9bdb69b1d4275c443344479a89c5b1b96743a68f85c8708cd10aabd5b1d5b65162fcf)))))
(br 125
(br 143
(pk 9 25 0x97a66b56c4cd8b1ae5929b555c2bd0ef5b25c2bd6eacd63a3e36877a6ada3ec74b1b5acc4722d3932929dd2f54fcaa62315aad70a5e283d628a4b9ff88c73f8f228de77823167eef57b1d5b0d4125289babd25d6a5e1896fb3f316c48f21f4a55af9254629e75927c451c2ca2ccc5c92258fdf9fc55bd04597aabb3491fa28a80b8602e5a5168b535d2b6869621e83ad1f14e55c59791f4b6b1778b6e974a337e538ac31f86b166d5d92c5adf328bd4d693bbdd977065ea1c777bb64e25d0f51273a583ac8b1f2efc6a8eeea32e9b4a634c5d5af8badfb746236e2dbf1fa5e8e48396fa0e494e29f6cde6e976080702eaaec4ccf23b9560d3ada32ea3ce5bf329ce36b63caa8365de7abe0be2c6797528d7a37f0fe6a3bb7e3596e2c678bb1c7fcccc363b3362f9187edd41512b)
(br 123
(pk 7 23 0x494fa66d3c8d4c415241adaaaccc0e0da6b34a70b2cd2ef2533928cdf029b55ec6e61869a16e4787d689759ad1325d8d2cf2aa67f08623f93e22cb33a63149298d59099e94e33362538594e6ea3ea2ad85386c930824272893f0e32a5ed71269b9fd8c74e3c728fb184cdf04e0ccf820fd6e194dfcbd029b5bf596355309feff)
(br 119
(pk 9 28 0x2ec3d6b4af69ff61cb8b1de7825435959a45abe6ed56f8da7e5fe21d52ec910c1c1368a88928607518256b61ea8b85611aafe1384361434f9511156dbe4bc359c35b50d7019c9fedb2031ed56db68776101dd93303f3dba89d5e03e01fbb220e47987c5061563da2457fe1c5a1ec7e8c8f01d462e28ebe4790eaf8d4268361f3323c0596bec0e6abb314a85bdb0aebe6662e2e3872be438316b960184e21cc206bcbe46970ec2e3f3d39d876d84e6e9e51fa30c32eff2af8b5856e3eaacbfa7856358acfe1349aac328c0e5e2d1b4fcc4861a59e63d7d5427f89e3f138d3bbb8c030762406313d18b959a49d536c4cd2a17788f4e50c270ccd6e10ad76b42b55228a8cf3f18bcc93465dc947e1c226a264bf873aa7f3b5266f390e79dc3fd152d0acfc80d2862bab1d1d6c384e2664424971dd6687cb0e11726a9cca304a3d5e4a40613d91ce56b347928ef7fd3)
(pk 9 32 0x4f10fb12ec7b2444a2cecaa631f8c1d9157ce6568f81e69cd61acbb6ca604b3c452f54c2fe5a42cf42f0d2c74cd65a3d41210f2df21741bb52e5d4bd5576b51fd7102d7a839da519e31bf8fcae7585534f1e256f89993dfd247e5a3d726318c8f9127ab6825a5d4a2527a3ebd63829595f87676739980b64b34b93d1e3d6d8140e43391f9dc4a2b1ceb91e8240eaf133198c24cee3ce42f48e3aafb02abe976523c1dd019942761c2b0511066435eaeae162de7bc4123d2559c187f4b1e7212b179a6c7596e8051f8f2fe31728f2899dd79958e158f48d3518e4511846b7247fd8e65d8b57d2bf9160a4af47226af1c9dc4b5422ca3d0acfd643c8ad1f3962aa43acabeb43ba5d055415b461f13cb881480d873f8d52588fec696990e172eb1eff1a705f18459e8fa169d621029711a968bd8bc34b))))
(br 174
(br 143
(pk 8 24 0x5500baa8fb7edf28c26b7c71ef0fe5c37d5b4758b82db7d34ef3f1a18935246b58173d0d2e2df9b71c2ab1093a68d00635e2c3cf7935bf316e95451c9269758b6fdee49ef7b4daaf52492524c0ab362492a773989c38ae9a2ba54a9f98716da243ec75504b1235ed6fe99fc7961a3ce68fbd4c23d5eb1cb493a665419b43f6b10cea8f6f974a72953727311f9c9d28d6fead8246b2180b17533fe89b64d56cff76049ac755dd7c686a7341928fe7e8fc516928fd69048157652628bee0162e538b1ac7f17df95877b167aa61f2934a95c94fc5615cb02c1)
(br 135
(pk 9 27 0x17c13c186abded37c867b4474c8713f0ead8a708dde49ddbfaaa6d1f0df21a6670149bf21581f1a26617c45d9844b0ec490e598919d535c3aefca7ed08fdb59d30befca3ad65ed1d58921d1f61e0c49d53dd89daed06d129c80c3791a6d694d668fb18fcd312308ca6868eb27633c5f5994c68e64cd5b55048e99756a3ea43b4de380f8b4379ded53347c3b61c1c5310fea925d17c6742facaec23e76662481cfc694673af66cadd786fa4e875af8be2ecd825cebb1bee723e990fa22bfeb5e57c7dfc1384379316fcba6faedfd4c0709f680aaf8f48713361cd1bb8a2cd1edf1e47f4cbabd314a2e6880faecb4b7c62c1f47d9eaf3cf734f848db65d4bb90eb72746685dc5c6f9c453a03180f91aeb1c8f6eb656db61c50dc273338089f18b4f43e1c4f9874399e0e27da33637c6feda5f0e2354ca75781c7612efc0ee109c051e733c97587735c21d8b2765c5b656c93887458e2f3c4bfa224e389b9edf09ca705f8a094d8081d35ebb823b31f9d15331be95c9d4d369336d3c1253abcb67232181f79e33916d166647d9e4fabd3637eb621dd8b65567061e88b31d0f46a653912591ae0cd7105fd104aecd111aa84e34644b3a36a99fca58d555e830f6edc21dc5e76b)
(br 137
(pk 6 27 0x435722c43f6d347d5edb303475975249e534b9168ebc489984627cdf4991692db08eecf3d0e3a8df13948df11ba98bf9edc381d0471)
(br 171
(br 119
(pk 8 27 0x36deac652c747a48da7e4794e68da7c31cec58184412c6fe31e8c7f3f67617294f07f8e8f633507a7e0a24b1006493fb1c936d90eeebe06725ddd1e348c5cc1249b9c8b123ca4f9c2316c337f0031fb0f8f449f3916196a0d254e3fc758fe6d3160636a786d7fc649852452e09597f2d97c8f393fab9ccf4cd0d2714e54484ff16c75a0cdf16e31a586623109351ddeed2e8f24ecb1dea3f63af9587a5a69c3308d89633086a2dc71e15bf8b45c3d15b922ac67e1e9e58d466329d5f546b4b9a4c7762d570aec84ef9c15287e4cd2b315d84615a539db4f2efbfc3f3ced673e1d06c6f68aaaffa9fd49a2f68b6c07b6634a59ad6245f)
(pk 9 28 0x2e726d0adcc6745e703ac07bd27b6cc75e03c3b4bb74732a440edc825f94ba29e87acab236d26877f8e439a5395fe971c8b9157995bf195069aeaf5eb7f8f3b18564ca8a832d394b9085b8c1dab9e52e8ab3a30d77f9a8047691a608ad24db8c6b4d45592d391e50c5f05c14c6d194946dfaf58e0545390bebfc83bb594b9f80a210162fd7c466c9aed661db849d8b602cbec0645abb89f07cc2c48f2a4442b9719e794bcd7168762953acd2e4227ca4bbbfd1ed14bb913c0ee3f19840a5229ca4acc75e2d7233c88e65c6bbfc975d94aff2d02ab8df027464f38038927c3fd2a5d76ce717d5ebb05f396259b7c5af5633ca2c678566b2e2e4b845c86465217c97172d14908a4146d29bffdafe4b8af9358ad70af43937cf50b61cdb833f03f8f05b2df9047e2f8cfc67b4460fe5d0caf90d487e0532b168335c5c473389d27aa6170a166d16efca49f1c9fabd8cca4417ce55e47b162ca5fc3886ac6ffef))
(br 175
(pk 8 20 0x12668b7c8f1e50c055ebfc0a048be68c7589f4be43b7dac8f73e8c6f96c316bafb1237eecab35c29e3d1e1448471a7e4dbeb31737417052335cde4935a413868a92ef8bba803eb5068a4f876df17d7f9c25fef2171bae627fd4736d2e95f1dacc5d2d9a283499f94f887538b60bf8b118f8f28a5c4b79d2ed65d5269774d757dd90657ede25fc23ed1b6d64384783eaf0af1633d3eb35da5ded08dbe10fed0066dae2c4bf93341)
(pk 9 33 0x1045a4361ca5be37f0ccf2ea2d8458cc704cf4f07f05952263c821fe1c9984cc9d98a5dfd5e184951cd85fcaeb272309e8fe32330f1c791ad84ae72ef57a186b3274b3922179710c2b1718fbaabd1d64ed483305cd6878721bf99e5d21d8e79f8763591f989565ca405b5a66845baef086d6da21b28460c4e0887ff39c8e50e5707f2233971c815795fb7dcf0badf1770e6b1b9e616764cc3273923a305c3a959873d1ae66986be9e10eea300c4e7f033ba8148fe71c5be3fb6c8f6161d3b36c998d1432b048c4e6fb6c7a21e1c5c171e9e456d69e9aeb46a286b2d6fc87727db22d2607c9f32bda38b1a0839546db59fce4aa56ada0da243b12f680f751ae74561eec8261b0edf5dabf1602e00c616f8d776ef68856f2576fd7a729ec5a6bad2221be45fd16ff0d43f813bfacdce2e4cd6b6253c6b2e8660066ea1c05cea727fa3cf5e4eef4f03e889f9d8d1c58b30e4dbca3eceda22dc13f21adfd363f23dba1d7446bc7038d62d0700c1be2ec6406388d7ce833938ebb60eadfc38d5ae3583b1686095a5145f))))))
(br 188
(br 182
(pk 9 25 0x7bbcf4937d5efef72e34c7f1a454f4b5a37c2d924ee49abd349d97b316beedc7fcdf4b9fd5b09eec188cc3fca759c696d8b74c73c271275dc1038aa723b8829e11b6cad7f85fb34574e4ba5127098a6db09e3d75414b4b86d9cb34bdb9a3bb6b2ec923f84682db113fedb66bfc0b1e81fbc8a450895d6d329394896d9754a77c127c5a59d3b703bc86bbb7786973cf2725bc1110ff7771ea4dd0a5f84bd0be720bf04d7a24311d648c0eb4aff55489328bad1e4d1f8ee3d0f4772b7085f475d31fe4eabc7f8a18d316c908d5b098664f2bd15ad999bfee490bead8fcfed1aea4f689be53ccfbc7bf235710c61d649de798a3adde1fe570cc276881e6c130a87b8b6af479cd6b7d142f827f2358d69a941a7f26aa834feada295d2536aa652515ebcb47abb2b3dcfdf91fe4e937de532bbbcb7865caa62c706c85b2e8a525d9fa4eaff594b25cc47ead9875c783bbecac2fb44058b6e537df789b05679a6b65da2058a749b6c49d76d10be55bfc911e56e17d8d2752c7e11c106bdcf13c9a31589a604f4db643b3a782b2d291a96bfd6949d41118eb0d0aec17f4495eeb725e4d36fe09c8b076f)
(br 186
(br 115
(pk 6 16 0x5b22c2909c53a88d70fb81a875e5bcb391bca5be25f11ebef2746bbfdde68b03603601b6c86355e4a12b0c9d3ee9988b05038697fcafb3b12308de5a8b1cdfe37c9d2553d3)
(pk 9 23 0x55ffee2bdb948ceba13781607946bfc527a3433bc657f75b946b245b1ca424a6e41a452d8425f71f83dae6574c0e36a8ca66505568dadd3460b10c7f8d1b6ff3de281a5b59d896d945052c7ead8466e8162d43b73b94cc63ff6a5a085c452757f8344c1bd09ce8431bd39226ca293e09fa68a8cd36aff610bacfbf096e0de53a2c0b4c635f2bb852c43158f4cad12d8d1b5c37f8a636c96ec6218d6e97fc96dabc0ecec7a623f08c6a5d058d5b1103c2b6f02cee5baff14cbc26432ea59f9c663bfcae6e8d4a1a3b25602b6b3b0aeff33b3baf45bd38c5485c52cf17fa5078b25be11269af40e0570a7c3f2d595fe1766662520528dbfdfec2b18587f7249a10f90699e0a8358997186e79d42731211aea6522d2ce4a5be056c245928d7b898158d6159f51888697da1897fb6c4cdf1a30a549d6d0681abadeda60722d65059fe6f973d7f8347f9dc61013435aa69652078246a085b17b7aa329b4df5bbdc6d1a3da7bc2fc8b60d1ae0499d962180fb7c5b410507aa6b2343d0557a5abaffef))
(br 228
(br 230
(pk 8 26 0x2f9309fe14e5f7537971073ca7ed68c99a3d3a28ff10dbe4f89f03dac4eded5d578cc7ffb524b89da8eb276c3bcf56cf69ed198e2a23f88c5196033f6d34f5780993b7087edf7344e5aca7de0cdbe3a86249978d29b97b9be6b4510e592a4edd4f6b4575842df44db4f610bc46ad90ece2dcd1ef9332a5a2975678277b4461187bcde68473ca4e68cbbce868527da68a2c6f9ae1cb0b589d9ad74a704d11d877d3af14ea20038f6d8a38e923a827f88c79ec23ab7c97f71beba6b412f1be4bc925e4df6db2b9a335c5b04615d0e2f3d676d8463cf6149db9be3a93b3bde5ee37d7504bc5d6b64e5b)
(br 210
(pk 8 22 0x7f276ba89db449f4f08d5b13d89ff3b9f871ead76e35a9218d64332759825ed13845a20b05fe9e4df6ef1c40d2521a5b5bbc3fc2fb73bd6fa25b3ee089e0ac883fdb67e9e539bcc4435a341a0a4baeb0167f47b94177c9ba71dbf62d7b83fcfcfe79387bc1af8cb67bc9d5fe499ac5f127ed79e436d8277b56a085f26b27cf683cb32cfa735b196c7a391d9277a3fcb81a96df4647b6e2d3)
(br 218
(pk 8 22 0x1b4373dedba8953c8b344f68cd4e0d118ea279be6b138dfef25c976b67fa7c2b1edb85ebb26fb32abc27b9251ac11910ef444f13b6d04e763fc53fe6516db9ed2dd3b59bbc7fb25d2cc5359796cfb82688d3f3962b75985f2278cc1e8cd275ed3da3fd7fa537c53a6b9af6c2893f452e1cf626b0ff0be44f26fb489069c4692e2af069f69dacc2b7219bda4a0ff9da51fe825b03584711a4334559ba757a7c614bbed96994c09d0b0292fd78bdee5b4b53add0417ca7c5aca4988a54669d382d80cb8aeb)
(pk 9 28 0xc64bb928252fd1218ea4f916c774e74ec75a6b720bfee2792fb4badbc9a3355ddf6af375835c8cece580cfed66036f1cf09d0cfbaf0be37d94224337a2871b74a3ed2e4ad7ee0d1d9c237a8844e78576514fbf715edf44d11c5de4309dd384bda09493b093b14d94986fdfe17d66db7b4a7ef1cc524dac92ba5e5b0c42ff78168a4b041a7b4436121d6c9cc251276342f3c39e48d35c61ee794e0ff30b79af44603f6bb9ebfcde1d9ac12efe9c39e59b97fc30a1d64eded4a0d4fc99b4319a4939fb533344c35dc727fc5f249655787a3cfc066f1454ed1295331fe47a2d5e650d3274fb30dfe32ba70d186ffef14f049731b28ae0ab724a4cb58cae45b460931fd8f5ddc69d3b9412b2d926f103c7ad1410f7d49f5aee137994b89166b577450ec5fa6531d3a1a6bad358ea4f96e1397a593ca6b888780cca0cd28945f25d578f75399d814538d77d3045c7d377975c82796049ad264f252ea5aca1a08b52eca09c5f2daeb))))
(br 190
(br 112
(pk 5 11 0xf4162eceddeb23a767784da595a68a0ac9b66cf73f85477)
(br 120
(pk 7 20 0x7b4c3ed309e82e5a0a02848dabacb79630f881eb2b32e79750512ed4a113f969496cf69da72bda63fc5b135c6ad631c912e836585d64acb330a2c6103b1fe5d68cd2e785e982e2f94d72d591eb4dcc0ed85be86530557a734daccb37fe9c2b5b897d608731e4a25f733d8d0453648b09a5c9d05d4eff)
(pk 9 22 0x5ca7dec64d85dfc77299484d8d2e4e9de6dbfcc4123da64bbfc231444e199be30855361329958ee4437dbe3895ebee03b2474dee97c9f1d4df13e1dab580c0e73b2f680f22111d8ff1b4568b2cb5e8c2dce758e823b8ff2a8617f8f5feb741a630cb12fbb3a1aef07764b659cd7667a8b4241ada0db24107722bd296893505eeef1fb0fd36217186591f7f01ffeb4d36af8151ebd09b1d64c64e9de3f8d39daa291a33b9ed5a967bbf87fa6cf3d6a8c21d96c37f89694877f518489a2df27da37688b6b1a3099e93a7f7bb1186c85d04ae5c250ee70eeb16cf6b9aa85b73a1f23504ac7f93a056e6c23f62ef3a746699ef7778b6bd0b7bac77d192f9d904df5577a4e8b6d1359848b721d6ff1ae2585634956e2f74ebfc772764bc1f68352c94d6d1b8413aed1dbdcf18897eaf739d1a17635fee9c9d8ec0b0e9f464f09ae7916c06139cda2826b0bb9384b9e6f3581eb35b9c93b74e5b79)))
(br 178
(pk 6 15 0x28916138c24bb292f5e3c9118442b23ba2c63df258d5e2f1a1df4617e982249d2f61631dc2309d05a356ece3bd169e68c5)
(br 78
(pk 5 18 0x652d1dd5f4c956e050ee5e0d3d0efde93a13cb93b01f53570b877d1822775cf41)
(br 62
(pk 0 0 0x0)
(br 198
(br 70
(pk 9 26 0x5359255b81e6f49d7885f0d7391dc29391dc2fabec7bab862b3fdde29d188ae55c5293a8a963bcb879513fe6e935deb79b114a34cfcef0f65c7749d0be96c4f749d29fede3cf4ee840f1dd663f9792e7a49d17590beb468ecd14c21ecbb582f99426314a9693b041cf28d80cfe863f834fe9e8598d910d28bd6e1d8fe4f37dd393b17000cbcb4a6ccb21ca88ee6b2dd185ce668d5c7af12c8ec37031a85d45e7965fde24d49d97086a27f35acf7725cb330fb9467bd9579c98c53c6de987f4a4f1dca4b580c8627fba4ad20a8ea53b7f694e09587bbfc505f4dd9579956e639653358d29966d78e0275acca4a432cbdb4ce47ba32ce887668968da3f66896ab98d6f042bf9fde2765729412b4365beda2c8371d33dca74d3de1621829ba8fa6cae5326b6a4e846268b3d0a3e72976293a5d34e5735835baa45363252ca76e288a705e2b46a66451d91f661ae97a61585f4bdf20db1f4c363ad365736eddfc1a49516349d4de388f7f492689c2563041fe1af747c774db3fc26c0611a5935a257ef09)
(br 136
(pk 7 21 0x3dca29ae1368a3c12796d086b968d79d41970ad66fe68b7c7a0aece8c770ac7737dc85f2ccdf3085f411dd29660d761b72bb9db1464e5968ca333d9fed157cf2172acb987ec159fda3226ff1ea28ee308eee4c7042fd3)
(pk 9 28 0xef18197861ef0d05f7f57ac916373c2d7f4f0d6be93aa257f1c3f915b8036032dc5d35c3fabe342f995144e04ea2130be3bfb8b7fb2e8353c44775a4da72db2dc4c2f994661bc4f61d143066177fc77db93e098c2e7f0bebfc9e2bdfc9697379cc771eb093c8ac9750486f74a3ed04f23baff623d57cbafbacadc57fb856fe8a170496adcb32e57a2c9af2504144def1a3ef2beb4f23fd50b9a3bfcd1ab8edf69bc3b452acb8a782e4256063b916af028127a6234877538db25657f83bd7c61637f3513a30ff2f24af8d71fd5c1dcd70d219f19fd26c958c7bc613c4778f3ef464bd9d2497ef3475f791a2506e8d941a973c77975d413abbec1b6439f9dace3ec6d330d0acebac627527daaf04dc986484e9ae4d550b889fcaefb0cd7fbbc39e0a36d92cebad5e37b907792bfd65e7a3d5494443334248cfbc625db32a1954940b2742f17e98f2778330ec8f2465cf4ec796f61411dcefaf345de5282af256d15e99b46096564aefd11fe3a9ff3b5a3452e78ee6db217cb24368adcde61653dc7711779fcf13987634fb791a1709ff4b193fd4cdf67f5cf676732edf)))
(pk 8 19 0xc715a37b88a5cbcba4583eef411fd3c861709c1dc0b2eb34159d5e17c3bb188aff49d21b45944fa5f0ccca17d053cd1a689a49d4f3fa4834caa2346ca9d9f7de249294cba0b683ee145a604e2eb717a092a9ab8fb1918ee7b83f9234a7de575bcba6c152982a2f2b554549d976312a98485f74e3bbbc532597057dc19b8487361cd859449d7baff1e8674c5e4ed8dd3884776d1da2e0f94e08ff)))))))))
(br 141
(pk 6 18 0xadde26653b0f4c330f6e32eb16c525be3f3685ce40a9b56dc205f3f3695cc4a50617b749d4b)
(br 90
(pk 9 27 0x4ac6c3a29852a0d5f49aa8e2b48f6292f14ba6ca6499745d8e4bb129ad2b29989e85b494585b4cee4789ca6431320c87bfc835fe514da929a3d142e934d126867f53309264b7f93e3bb5807dfc3fbed06611dc9f1c529a84ec7299645bd4ac2fa4cc28a146feb52e6d2ea17aa0bf8e9b05e58fe2b62159fd485b389862b399e8c3a67723c4e0bbd4a4a73282a965dbfc73a22eb4d37da3902dacdbfd87e995cbfdffec2f8eee130a591eb4bfeb65ff867a829746226974d8bd1c4ae1327d8c2fd34d1bf27de344e21787bde8a7f62d7f9942fa5975a25b09cff82e8b02c133b808ea8321cd69327c1c2e9a98acd42d864d36abe0430061aa895b6dfd2efb4aace5d6b78948d67a6141bbc159711b1e3bb1c4a7a95d3b714cf5fb1762a59846fa94d988c2b5fc4cd9994d466189c17a56d12e2d547109c9d)
(pk 9 31 0xdaf512f4c35170a896fa5dca7ea1ad2c01db94d85fcf5c32ce262ddffec53049be450ba99aa3dfd86135130d358e6fef4175a47b1cfe09521a99e770035b8bb3bfa90d5e3d2b86b6699ea8b554b4996e5bd553025550c715a5bbf8bbeee2fea6f3f80fa7c3b596256602438712d88b1702dc22d6137030b7a22f2983fd9dcf2196c198ef3c1556d334a686a4a66f8b54d2d841517bec0e8302b596eaa0eb298bdb6327f5128030bab651131a01c5b7b47741acaad306a9268715a0759b66b135e85f1847a9598e20763916f68767a8d7eccaab4c654a531703ad7b7f86dd37f7aabcca963fa5551c58e5a1709af5460e2248d3f94a59ac7ab32d62dbec756c05b65d8394c4d875128d26f6a0c6a4d5501d76ec416e2efb3530bd407dadfc7a5763968bd7fb184d8b5d1295d650649cb98b6d99946afa5b1d86aa5a3881d6bd09c9d)))))))))
(br 169
(br 135
(pk 9 30 0x1fc68566ab061773b9381f5a4c2f61b97734712e93ed109bbe17c7bf980855418865de2b4b1bcf1272792f2c973d7484dedcd0177c5c45f0c223d1084e25b008e27f77cf76a0665b1a9cdcd5eacb7e3d8b8ee8327fec7a9e8118d553f87796df8878319d8ab0ddf9727c06ec30dd86ee2ca2131a16dfc036a5dc50999b56e1a51aaad4261380a3ee6c19761a7fef81af6e68daaa2109975cd28d076e7705caa34fe9f5a09bbf267d8b5171b1c771fcdb7b317be5c2d11fcdab747e2ae6b1cc69f4ba2cb0fec6956395a3e5182ae68ee7e3fb4e1df7e1598e7709cb8e19e4b51720f3b05eaadd66f63bac85b3aaea023f2eb1d549f56c7109b9a16c4ef50d8abcd6dc9906b2e9f443b0676a59347f2b545e72d5cd21c3b2cf6f162f98c2faa90677f136c0d96cb5b259834f5a4d193368084674efc2728c1441a5cb889d76007df6b)
(br 143
(pk 9 31 0xe73f4b1ab1d0506029329328a4683f1af628c0b4510f06053274a9cd8e5736dc8680b79017a252e689fb12fcf4c977a21dba4b30befd4887ede0e96a347e1fd50ff938b94fa4f46b32bfb7e0147b70cff86668c989db0826592dc9129cc38322d9a4b5c49600c22dd1462e7b57c0121b9765df845c8122e0128b41fd984db2c026a6f08c9bf8d3a3e6f618b4261656fcdef98b64382aef84c49d8b0935809c874b526176381548128337b711eaf52e066cb3084c0a652d61946f2110b875bf3ca2d305ea8bd369865874f28329d5f37a294aac120fa42aa1a75b465d0cc1528b0c6a69d69b4cf19e0d5cea9e48062d08fce5fc7f221d659564c055f74819a43f4c7b5d9e7fda98462e34aca65a6f3c46ac59490caa6e5198b5a5d1a378dedaf637a5ca3011162c3a372e82584114f96116190dac0eed094fbf1bef4419128cdaaa538cadf047b60e294fa4ee1fc5b7b73b45be57502cdbf50b72c006000dfd4cb93047669270435a0a1e0c1adedfde47b1a412ebd6983ae8c5169dc5f)
(br 139
(pk 7 24 0x1b6f6b449eaae6be6576fc19bfd3186d62fc9837ec860d0be2e0d219a8210be3ac06430df3c3bbcf2ea3ac56c773b6cb8cb62c2be0b95edab6344f96e688b24c76c593df34b29618be028541a199fd0ce20cc3b04419272c97389cb5aed054c198d1cd9636260c25be68d554ff8d2057b41521da4a60544cfe67b9ab4a0c1a337b)
(br 119
(br 115
(pk 8 29 0x93184b3525757cb21cf9d44e21b1771619acd999b407eed84de438eb2e11ad958270a85b22decc670c9b442783046edba14bd5f341a4cac694b61927a2026ea19645f3445c08d39302c4cca70d90ef9acd8b29dd9ed7b631a4f6a93440b448eaad974dd09d076a07173b1aa981b6e99952cdd0550657f6530be35369ba5d28b449ed67a165195c1c7ec2749d7d64726e3f951ddcd3b9cdd2b36946138dc7ec34b0be232d)
(pk 9 32 0x2a8c57b6b50bec59eda246ec037cf3230cc2b3cb00c2f94ccd0b55f2922ce2b387cd1e19861189c226930f9f92e08eeeccbfc4c3d88e0c0e3ceb387c6eb368bdac035da614f16231b01f2c035fe19ac8775d72738b6e990eadacd061f9b82dd35a8daa94c4ef3d2cc0cc5bda1984e438b6834b79e6068eb7b4310da28314bdb7425cfc458f535ded25f449f7aaef9cf6aee0ec8856230cc360e8eeca2eb9cd2597ab9397575f984cf693f065da0c267fd8185635db1bd33754411830bb4cb666476685bc3e41dab00de794c6b86170d9ba040fe5c5beaaf98628c89dc2b5d08dd98f6422af866964badb7272d4a8ee5b30fb6cbac0328c14f51dd658c6e1d11cc8cb2bb99a15d51477f8b45fa61b79e21b764c28c406babf2c3fed0986c867db2874b50261f8316beac0ccefc42fd3374a24cc0eefb2b112d1a8dc2fd3145ec02974b6d8db682e0149ddf7c07f87db6b2cc8c2f987e668ee7121f70eb4986613a0c3a6d994056a936062d370fc474ca6361ed8ba69754739c4231706b4f0de78293da4c672d38994bafb404607067b4fe99b45a231b9ea3b0b69cbb94c5c874b133512edbb0b))
(pk 8 25 0x4120aed9411bfdc8b683194dd2eb26b04714b2862d27538775a5ffbf10d5c538b8d78c5d46d694b17c2e9585f4db7e298bf5f2bf64235d856067f34b5e75396a3ba6438be0abecb30cfa62b6b27866792d8324dbf7d8acc2797aacc054888cfbb1d4b9f6392b0eca6de0e9147ca7542d8bac984b52e6a20c396b7d9ccde521d9762e972b7369a3ecef0f8c58be837a8f5598be57f46617b69bed2e22bbc32ff0e6ff25cf6b0a0d6b8d2afb7eaa72a58617c835a41b7ee6fdd3651ca285f0b96984f72d2e5faad4b88999b426754856c25ffbf012ffaa78a9c93b28ac7762d893f1433c4cb0639119ac2b210b6f1172d0ba8b8744eb209e0c19c98bfdf7f)))))
(br 141
(pk 8 35 0x158ee33beccf0b8d46e31cadb533566a6d1e6e946570be12c89273e64cc2ec4f878b3166147e310bc58b8ee0bae202af2dc939ca2801a549b6c734cf1534bb9d6a6ec189595640b8dbbaaf418b62fa6c45e93cb118d5276a9152cf1fa6e946570bec0c13353aa93a9b7d1d18d2aff2ba9a4ded0cc2712803e698b158dd1e97394b1a8143a5c4ae174500342d27485dfe19f9e116f10954ab1e328eb00d2753657590be51be84ec6b4601b0e59ba2b0aef4f2970ee2de2c8ac26f088ba99695c2f86ebfc944a5d7daee8d23b82a5db286e273db5e632d82317d2e25171b05f9b06d4e4e97fa28d0867229749d4d8ac61b25d5710be172d41cbaa251dc75329bd7ab29b2b9c85f2ee4d2e8a1704f07e29e7d0be1d5102f557fa9)
(br 136
(br 117
(pk 7 26 0x5aa669b9ff7ef113de42892d7938f44f611dc443be1b1a29542e563f2b345b38eeb8944931d301a4df32887493b3ac8be13d66b23b888ad87553e8333c670693f877f40a9d6b4956cd111dc8349a3cc23399e510cf0c1a5da3a23d3cf46513f7183bad975590cd068f0e88d15288415)
(br 135
(pk 6 23 0x1378b9a15ac8be1742cabbf30b0d8c2319d84f542fda85c121b3b5ed59c0fa0c8b9b28df6792ac7aed1421c69778bf8bbc34a29c7)
(pk 9 33 0xfa2305c45fdb7e519b48f8a1d3ca5d64b3a4c8b7382fa780b7131c19eae4152b2d4b5dfaca0d8eec0ff17d173b7f25c56260bb3c0ec520cac840ce0f8f04ad1f4d2db3ca5dea1b739f3776d58ce745aec4efb1e4e52f26390bedd158d4157f09cd91f8e3f8b88bea47da621297d985068a0796aaa6c22b528d8e5a00edc976fce4b442b56309fb52e259cd99ec717cc251e2c03c2fbd400d8b3924c8fc6792b4b927640771e5ab227117d8d5b6439b23d464b9cb196ddbf9b78e3fa930a88c59361b0ed6b1efb4b9b6f9866835d9584587679b3b6dc976717f13d84bb5aa0cb42fdb897397f05f392b1c9a946e6a0cb64cc58ac8411e3834bfa906c4eb61589b15a5f67622977faa1327add8c235d472b3775e1550f91f87d8d3ad361d227a6fd8c2e5a6eb167d0b9eacadd2914feba8d58cbb1bf8f04a0cdd01e8a7939bf9ce993bedc2e5f4fa2e30cf71d568cfb1ecb956bc723a9d6116798c84b4dc3d4d88526c58bb3522f5592d050e7e6052aa79293b2974e7902dea214b8742f9fc2e59e0d643bf1007b92efe96886289b2366fb3980fd1869dc946fb61884567368fda6d13d4b93875754bbd52633c9f8dbf0beb277)))
(br 171
(br 143
(pk 6 21 0x3d5bf4bbda21da8843d05328b68349812a47716937da59488ee8af3d8b618d393c46859b42e21a928d8ec035a352b85f55)
(br 115
(br 140
(pk 7 19 0x1ca5cd46e3fe9752349264453bf2d45f3d73b1cc15975df36b2e49b7ea46e479125fc4b2376113e042f9671192edfb85334ce816f55de775437f1eb494b1754a217cdaf1b5cb6e6acc0f02c6e51bc50b295fe35379c866b4b7ff65ac19f65a555eae680c9d08db6399323c5f6fcd1c198449d6141aee5ca31bad)
(pk 9 27 0xdf8a7012cc562f541df881dd5bfc1aee14ab4e6373aea0d7b3fe4dfa4e85d1568c1e21949a9bf1d14b796a61a4ed9985154aad1ccb3aeca35aeb35dd0115b46f1c639efe283bb25a88b9397012b4f229d0bab26389bc0f3c9129167ab7f8a8915bd427ecf665a83e2e79cf66db276b53387649cb85396c9f59a5d6b750ce8ad2efb4faff11845cd0cd692edc9c5bb3a4ca33cb16f15d456fc94aff0ec93b2ec0c5ab3212ce47a7b9ab527d0b289b9671b7769f2181166bb4bd52892756b6c9e2b301a5ff3ed726319c59ce46850b5fe378f2abee4ebc456b5dddb31c94f7647c9926aafb9700da843660ce74193ddd3b4dddb6e469aee16fc538b8deb38f7e50b2e25a8ecb232b3d549564c0eeadfe0eec8be05fd4732eb2ae25e4cf99b7755db842b950142ea926de510da08e3d85078cfbb2708be1cc7333917daeabb0cec21d7d28d552eb2c594ad3ece75d96da948b8df2524362cad5c21f89b8d))
(pk 8 29 0xf1b34711a5750e56b018f57f85cb3a79f66b8465c0af123f1aeab22361f3e9a9108c4ccb88e2577342624eb490c8fc6f55d8018d2bab0c571d6047f546478ee3a8585ac9d76b2bfdcd73801aea5df8c18fb6db9d261fe521deec88f5c221fbfd2e21ad16e1f169b92eae7daa2b8b9b764a31a7884606fd3ec536c5dbf2b83402ca2db46511dd806053031e8756887dbc884fbc4ae460c9e3528d4e3188c652d0286be8dd750d9ea9711ac9f7192e6b54a38b168562e2f9f7cf49d)))
(br 186
(br 121
(pk 9 27 0x308b2c770b86d559b7e6d86ab76a59d27691b328080034fb1638b9c2ec4b7e1995bb57b46d28775a4b51145ba1dd8d8186193256f17a5517619ca287a77329bc6ca2df8a2b5cc6780996d72ac2c9627e1af566b1ad253a6cb5cec59bc56606515201b4f4d71334fbda6ebc5662d85b21f0067b79ea944c0dbf7fc1b4f1dd06af0d0bd5475b32361f2d4cd04edd3680b194edb30315be92945691d040726ada7c3ae7297b5bf0ba2a5d68d093cdede657a9864d5e8337724c6beb7e526da0e292e9b0b96cb5123db75496512ab2be971c5954edccc0dfa9944fd537730341bed16ff24c931b13eb47573b93bdadf81f41d9c6f552c8c2276cdcf559985f6832ceaf889570c986ec202fe66eee722c5cf07d8b7b439b3f14b85d144f831ed8f45df956ff7fc4f9bde2833b5b6f6810b58566dc52e3723c69cded4b7d0b80fe2cdef126600c7a2967175aa0c7125293748be25a19e37f0fa578b7b54cdb62663b9262cc1e6893dbdde6d807670e9b52e6ffd453b6c6936bd55b3525dd4461f14f049bc13f1e1d36a7ad2592b162e13e9e510cccf029b412836e92e964f97fb7)
(pk 9 32 0x1267cc05daba899c9d24eb75b627da83fe4c960960600f731eb26549d6c3993a1d39aaa4d28c2ba8d75a0b66193afb6d9ff97067aa02974db6cc0c9ef9acca9cfe27b86973ac93f547fe5cb3c9bc4956adbc5bf8a4f45277638a4ac498feffa909b6c68fe3fa7d2d7a8f098d98b1854b6c4cce69528c3a05b1a1d09b16b7eaf5e2253bb1d5564561bc63f9460ecbb83a7a3e8d564c21ae17f4b42c32bf8e8f456978f0af6d7a06ab5371edb62de2bd158f7183b8e159dd4406ada51614b3db06318753696c2732d60e3c05fd8e522b1e9753fd978814778a00ad7cd99b1c95147f59949863c7756d640a2bdf87f96057aa28ee4a393edcc687f631dd4a2a7b6dbc02b09b9e26f33d2a8f1dc0ac7256fd2c3d37b70e23f8b60f599bd5edb74e7d5957efcc58d37e7f5993e9439256dbf96ff44bc5b6cad5e4b130db52ceff9ed022e13e38a93e9fea929bd16ff))
(pk 8 24 0x1f53d1457279b58c0afa836fcb896b141b0dc322ad046de44f5f737e22dcfdfdad7276da6cf6efc2df889d8d261d9c863e6b516dfb09106fb642011a4be2c3b79ac593db7ea11af1f4c2f3c421d2d8fc61bdd4af017cc36c5b9c9f2746f17c1cad1dd0dc7a2ed8b95b266c5817f6ca423baa5f4baff32da9274a4b4c2ae13d3b0863fc1562ca74fabc34064c29fdb06fe0bbed7ac71ebda9301773dc8c2f86c7b0df52747a3763ad05eff1dcaec59372eba926a449d44baa2d9)))))))))))
(br 137
(br 121
(pk 7 24 0x1373d120039b7d708fe1e84b09be8f04ee1f5106fe97d165c8f02c8f617a8773b3ba078fd51d3d533b8f4bb1187dbe4a93098e60b1ed323d2ebf074c609c252730f37447c752e63b1dff28877973b1aff)
(br 141
(pk 8 33 0x25629b18f298672838be09395e4cfa8c3cf2e399f6d7a80e32319701fe8375f1582a72afcfa3f42c2305555278caa63661e7946cda07bd4684ddd35c7521c9ec069bb2b5d76e101feabe190cec22fcad0f1ea5ce5cc72988df1d07738ad568596597b0c52dfe30e15cb1e42e1c0ad7fb3ec3abef36da0d652a1e4f394b97eefaab9698e662df8ad5b1faacbae73947d48cef947173a9d61f04a3e2b67c3a797a9461957d2e6161cda132553396cc9)
(pk 9 38 0x85839b5e7b0deab21d59a9c1d92479dd975aebb5970a577de6832794d31e6332989c8729979460aa641eb5564c2dfd31ec4e4bda43255023aacd1e4389752e6b6cbc978a9b0bde617c7dfd9fe5012ef93c9af3af6392e26384aa525e13fc3fc934590ed1ac9ec27ca2b68abcf2ab17cbaaf8e52f2aa91e756b326b0cc587039282ad15d9755f3f097292f0693b0a3d64dde5158fdbf054c5876881d772c0777d0f49837bf09c2fbcde7a3e96f555fa435797587735b6b4be6438460e9793c330982ac356c7e62924b7f863cabf08bf54c6d4e8d58e87942b36fd8709ab6bb70c287991ef3c56a701eea96603ab1a8965f09c8749aab9a50813aea83777a6e71590a2161abea76e23537400d2cc2abd17cc4fa4c80c04871c5cee6aff4b55a78a77f6d977e87af6c71f9884f346287b4cbbf5d087e6a16fe642d990a3a199cd622b73a4d8e7f2f09846ad82a925fe3)))
(br 117
(pk 9 36 0x74770acd2661c4df9844f4c51cf9cd770b9c04a72eabe99070cd2692137bad11120643b01aa88e7383c788f9980ee611ba9a326df39b0b04527e6a5664903a78a60c1508ee707eff791e5e4a0118f3946af84d1e43c0fdf0665e11894457a11e8b0cda598310ea8a6cc9f4c3614c16d811c137c6ee7396fd7542dcd3ca52164cc0f1cf09d4eac34698876d92c5f6fdc2e7077aa38e47eefc129d2f01f3342c475209aea0c9eb3208d82bf417695662139591b43c4abd6fc2fa9d5d41c4b5f056976e98eaf99746da9d7cd56631cd58b69329efcaa2f980ed2050adb564a6c46d1f4a3a976084abb4cabcc4271b2095a7837871f82a5fa4bcc3106a2697ae6374d4e8ea8fbe65dfa255094f1c5e0a93d251ef31f88abeef1d0941196528dbbeb31786683a6f990ec6131a93c1561ab692179351c078f488fd57140ac1cdf43d15a272ef5d4150159a3e9624e99fa1380f763a866832ebe64f56d6921d2424f7cf3ab03acc9926a45e3f7f13c945e5f8d)
(br 121
(pk 7 34 0x836e2f4e46dea8a8797b6b97584d07865d068f02c6d0b5ae87980d8514bac52dd310d73d2d7b33f872734f6593b774427f7777a9ba5a585bf2f1dd17c7bd59d9bab7419771c23647db9fe540717a09ba47dba550600ccec3df53f86c0925140f8be523eec3bc1dbfee8bc234956c9556af470a4c794680fce06d2836fe991781cacbb59afc07a7df2f5ed1f)
(br 112
(br 115
(pk 7 22 0x3958ddd53a3549a6438a4532c7ac2c2d5f6361d24934c565e2cca515b6af47f2c7c53566eb9cba72a6fbe4292e8a559735b68522c873771d41509d368fb333035d5f32e93d26e5799cab37390e0957bbd2c151d5f30d97525df07)
(pk 9 35 0x8f618ef62faaa31732843ac32557d5609c37fca3d3f7a9c24270874bd669423687885ab1a9cce45e0529cc4953c29d73390eb8487f942734c783d8f17e8c123c68ac4791ec329c9eb3528be0e306a13abd69a7404360e10bf45b7b73a4c042559a3dc9de61d42e080884f21ab1c6935931e38d91668c18353cc6b20e03f78bc08d3243ff41efd1d4186905890fab1a94fca19d3216279e683a6073771f854ba0388fd3ae69bfdeaf8e22b2553632eab6855f8c385179cd4e89f070554d2642f0e1caa0d87236df79fdef557cf23884d87028ac955677a79764885b0cf6cfb0f8d3d64ce5e84da2b7d396ac7e72bd2eabee747cc54801d9f47c9f043d8f3f5e9ecf287bd795cea75872ecb133472d3ef4dabd8e9e02e1e291a53b341af319c422b3bc2a42bd90ac4c72cba3f492fd874d14eb845ee7206029321f2fca75d4e63da6846adabc33428133dede1c7b9901f9411d329c9ef15b9a4a298dfef42a676c8f93666729d4efc59dfeab242b99cb7557c632d5b01f0e9b15a4c129619b51c09e920465e275ae08f019beeee21efe528566b4aacbac5ab652362b21534684ddd2c8e4aa607ef847852169c5))
(pk 8 36 0x1a0a47ecfa693c86b235ca77fbd7ebd1cd1781d76838f47d2d4eb0eb762cba4d56da29559a4efd14413d159b928e583562ee31cebafe1feddec7f124d17b57722ca30ebbc727a4abd419705566ba5fbe6c63937f04e63aacd1795e61fea9cb3eb373af456968a1a62c63f56c1500e1a02722bef81e8fa1ebd311fb1a29e934f32ea9d68929efe8228db1a7fa2f9b3e4aada5ae89fdec611a6698af46761a1e509ea9d61d66e53fc28bd5f9f5c2021b5e84e3726f7cf682e542d318fdf1741d7697c81808bdc20ec3357e8abbbd4e6612928423ef5d50f394d8acf55b36b0d249a4a953161d4d4e8bb0a03c547)))))))⟩

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4.result
