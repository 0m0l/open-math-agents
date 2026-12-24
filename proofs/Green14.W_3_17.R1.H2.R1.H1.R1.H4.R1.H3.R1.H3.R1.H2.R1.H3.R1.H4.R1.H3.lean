import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3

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

private def cellTable : Nat := 0x40029e001d3000e63f2fc4000f0fbbed000d6800164000d4f9be47d1f13eaf81fa7be000970003e3daf6400332000927a9e93d6f41ee79e00163000543caf2400302000870010880080c0004200218779dd3beee1e076e001ef000ff3b2ec1da75e001cb000f8800101d474ceaba4759d1800761d073cf0b9d00037800709cc72ce6b94789c93c6e41e671e0015f0005d38ae240016e00146709c1386e0400382001b46f9bd8004f40008a001f70001d800091b86de002146d9b5800491b46ccdcb646e9b180078400098d7b5c6c1ad376d61bc6ae000da6a9a9800304001ea000ee699a534ed21a868cdfb44719a180038c0030ccfb3d0006e8006819c66e0012300061332cc19a65cceb2d0007480020c00378c9b25000d5322c819463e000750001b8000a18c62e0020b0010b312c440007cc3b0c629858007e18460cc6b050003b302c040038e000625f97d8006797c5ecbfaf50007f800669785dcbcaec6397532aba400312000ab000422e2b81725be00167000532dab616e5ae001ed000168008116859e0002f000152cab216658cb4ac5000328000f16057cb0abd000892baae40034cadab50005a2b2ac4002d600061000e28001595454caaaa5000c82a2a815653caba9c5a94d2e6a61a052e001a50004a292a44001160007e5194528ea2400146000d450941286a040014a0004b0001927a9e400456002264e939800884000349ba6c4e13580003c0001899a6500109262981344be002084b92d8008012c4ac9da55000e7252944000e493a4d000888007712448e001b64892124a9013e47e001570006223a8e11e46c9fa35000a18002f91845e000d10004c22a8a11644e00141000482228840014087a1d0004d8006c4003ce00116429098001490841e001d0419052168210c40c86a0444901232804001660018a3f8fd800724003447d9f5000868003e8f83dc7c9ec3f0f580067400190799e5000f980009c0000a002230010e1da760ee3ae0022c3a8e91de744003f4739cc3c0e5800140e438e00118388e1800124003746f9bc380dd800220dc36e0009c368d91e26c0f435e000ad000bd1aa6a4001da0017d000bc1a2680d233c6999d000c68001ec0019465994330c9800348c831c6698c358c51fe6214a30e000c7000b9800278c02fc6097d000bb800338bc2ec5e975000c18006bc003645b96c2e0b580023c002dc599642d0b18005c4000be001e5001068008a400030559550000b80086c000245394d0011214a520a828c549442b0a18000c0a027e001da2789d15a4e0ae26e000802689915e4c40015c4b92c2c0951724a40011a000710002d8000e4003f84791c2408d1224640037c45914248898005940032c4390c220858002e4001c2001a9000eb800118801fe001d41f87d1023e0821ec418f421079800364001f2000ea1d8758001b0741cc3b8e5000b40e2384002b6000f21b86d8005706c1ac378d41e0691263440017a00067000f18007d4000460001e188618000706017c318bd000210ba2e06416c328b5000dc0b22c06615e0013b000a40aa2a05614e0010b0008f0a2284003242789d000b009a2605212e0012f000f58007784811e0004f0001a80087c000282188500005800018400fc2087d000048000003c0ec1e87500107800818380dc1c86c1103508a1a0460ce0005c0c831800528300bc2485d0007305a1640029a001740a8290561404a09e0017f0009a8004c02408e000f10002a042104003d00f83c0881d04a0e4002b00d835000b6800614002880b82c060150320a40019a000e5000580220801203e0018f0009b01a064002a600068028098006500801c0580c038050260202600c3380430801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x8020000500200000000000000000000000000000, 0x125d648a08000000000000000000000000000000) ∧
    ClosedState 279 (0x8020000500000000000000000000000000000000, 0x1259648a08200000000000000000000000000000) ∧
    ClosedState 279 (0x200020000501000000000000000000000000000000, 0x9259648a08000000000000000000000000000000) ∧
    ClosedState 279 (0x8000020000501000000000000000000000000000000, 0x209259648a08000000000000000000000000000000) :=
⟨(br 137
(br 103
(br 118
(br 136
(pk 8 29 0xf2e143932a93b1f57854b39e556385d25d572652e329cf7c90a89a39097744ecbe12a978c739964cb48380a57c88d2c537f72673d6a42ac7c41df226b8f0c739f15ae778e2bd3e163c56b930beafaa65af1c6519c736796bcb8fe615532dc6640518828cb9302d9e092f6f9df5f54c378e39c784e721fc1cbbc4afc0b5d5aba2a6398d6a2697ec1c656d9de5f57b6dbae117d7fe5a559a4fd88ce065ab082a3814b5c68fa71874e4b7197e55d0b4f9152ab936fb9989f617dcd4e8f0ab51cc921e18f997472d53d6827e5bc8bc41ce7049bce126b5985cb49fd864c4de352fef9c34fb8c0b1eafd327d855eb885dad7269f1978ba56a0fe63b4b97e5c5c6316fd3a48d45f422eabd3eaea8f1d6ded2bedf2fec5178f28abfc64c54e2fc91764d0b0caa47e5954791333)
(br 121
(pk 8 30 0x5a35778962a9c390396141551b5f32d763d0a72ef1e44247a25d8207d8aed17ba5e20153b0d549a63024e47a6339ea827a4abe33f17c16e117b1582ed66b9ce45ffd996e32988224c7a6104e5fefd8bc0292a731b0d55cf15796c4bda29f2496a4162aeaf79d44c6db1e5c64fae87a058f224afc16ea2693ebfb0d3f16be4933199815cfea12dc6255ea78f1330a8f55b3c2d57c4a66c1638c585712d524c635ab58e2f1c86b5f1cd11123c229999)
(pk 9 31 0x5eb0d86aa1e33b4c64c53e7d94caf390e497421ee257b25c99424d0a6a76ccd9e68bef3db6d9af45320f5e512dc33f2d86db1362aa12b5023324578d44d43e3325eb54aab529f8988e444365c4e5fb86ce6de4bf99774c6df628645e67779ef4ed5cf71f9ef86350d6bf5e6f04d563e2f82e2208a9cb8c7f4872b3c6422273573512d8ecd2d79c73f117f4ce4c338469cc41147a79f61b2e33f0bc654e748884b3472726625a08997186b4bab3fdc362697161a9c2269a1ef9e5f49563cba37d7e3e167f4d6d087257b9353aa8440c391b7398892bc9d1c0b5cd7f8894ebda632996914a86dde726391917f08d3251e624704d09f649b3caff9410c32af74f8cbd43621fcb65a3ebc27f95089a2d0c8895f5e5bc8657481179269b9bd3fb9d6ae5be7c41f892bd1c7a39d9e14f709a13a5abd4324f71ccc979f5be74dc41c5a6ae6b4dfa42763e5f16846b46b5c4ad8f0ddd82f85754db5e738c45a653d08be123970b6d9a8b7d751fc6560e3ca3f045f5fc31f12ee87fce5ac557cbf2d6bce79750515ebf2a1111f5f54639cc2d937df31ae8be7977af4cba067ca16233248ef902a4c49ad52b3f2e333)))
(br 160
(br 102
(pk 9 28 0x44ef416f2271c68231a9dbaab6f1cbfbd47efa4f0d8bf8be4e268a79354ab36929d265efdd3d3ef79e52e65dba9cc735a37f698943cbd0c9cf1916aa4af2627867d7c4a719bc72e25eccc65c65acd95546ebcaa732f3657d7cb94c66b471c6a72975da2ebcb73d6c696ae2685abcf0b96621413d43daff5e3d6f3de31bbd712aa597a41667ccc56d7fd04a498d3331c6cd61c89a120919ef470835ebaaafa1f9712598e2689e65332a8d98f073c49f8a697a28d622debc493779a7331c894cd394cc8a63991179445349c7ef44737ec638c8c7111c86e4822be6fcfdee99902f906252b54e65337d950e36f8e8b258d2fa3f205a6f719356bf6ba0a63c9044161ee512f6c3dbb2bc25dae33962b93177dd6af9550fc365f8cbbc63adce5a70e7e94eef878baa5e5eedb3dd8550a845058f72f7ad84d07c0ffeaeeae43dabd07e90472fd693bc57aff459acaacbbe4ef26af1cc6c2a195d31ce67275ed2e13ab5ca47768aee3252d6bc0d8b4e11d8241603b7d8ab59f97cef73135f23d8d6c69605c64ad277fad5be105f9f165aaf57c634a05dcce95683e39334fd018c9ad5fb5c4de55e2fe4e3f6969cf1aa53e293f63897f66601dfb090513be97e5b)
(br 174
(pk 8 30 0x7baf96ee678ccc364519c059cb3f395a699b575e9adf4aad2fce3966bbd7ab55fbc467d7109f3168786cf1953931149a822fb9c696fbdce512c578dd9ce122ff943741c062206c96d9b7c71e3af1d155db9c65797337d4e4c8119d7c720d90a1e13ed472916cc81195eb2b2429e66be39d15ca82734abdc67088fce5554a86deac42af743dc9789ce2487b934fdda5781a2c0f8ca629f8f7eb14abeecb13f08a2a8979cae76971cab5ee8b698f533496b9921e5f4cc6510a8396e622f7cb949cf91cba6f934c6d33453934aa387b2f94ee4cd99c9916cbfaef15f2eb33397cb8e4c8ef2ec7c7a26bf63ad8cad3738c9ac96217d9fe5b)
(pk 9 29 0x732bce639d6ebba413b29f40b24b1db621027e8d9b28085c4cb0092f8cc774e99ae6532da38aba567e65b9fcd948ae969878e3671ebb2da2a71b2c19f863a48abf44d7f52bcdefa453261abd4e9f848caa3ca30cabbfce6e55f316fa7f05f895fd317c5b13a7e2bb071923bd5040d34d2d7c93863297f24e0ee76cc2d996e915c72a29f872479543c67dc57da95eb566bcba5d7f7aee96296e2f5f61833c4f6f18c7e0d32b6cd94dedbbd7a91c42a237ba7945e9be83ae062f1089f666b8cba45b1bc2dc3c21726226b89653efeb86dfe329fbe71c8f1d04d7aa338c72f310b67d349965aeca47398917f2da8957a44e2bf95ce8a9cb4efdbe9902da0e0e1054e349971e8e75df4345eaea2743eed35b570fc0d44c4cb19f7f90aa941abf5a8cef56292d7c116f66782383924ba2f77a50080e63b28caa2952392ae777a891dfb69b2d8b63190842642588b66916d885cf3f11fd146df333)))
(br 167
(pk 9 36 0x174208af7589293e1731b04d7d9b140bf6996e7f32d92e69cf0d796f0a8844e32281f88e7419b8148af561aa30447dc73c9c13331158e5782a89953a3c16abca7de2147273d82f531d8641510886dc981bb2902e313479b513884c61fb6cb743d44a676e11139ebadf0d882241e6d5be8587e87a8a2a3394c0e05cbfd3883ce621a8af5f89c45294f1e21e226141726608ceed7189dbcb7df434bf94ce4d85754e57c3cb54532c118f0dd51abb1c1731b5c94bf50e5b04e5f50b087e821c541c0f9753cba8aaa5ba6e8f65b6f86bdaa70a6babc22df31cd7f153fb8c396cc85f26f6aa205c45b28f212fdcf98c9befa9ca11824ebe452be6efa1b53996eea51b2d15d53c791ecb6d72dcc9b6c666088abe79f68b5d2d22bae7310d81aa09cb35fb0aa13930452872640d4a32bafa63330469c4faf9aec7cb6479822243f0b9e08928fb66d7ae82241fa3206950468a6ee704666cb76a5a9e7e68c8e4c669c364adb4dcc5cf8783c9)
(br 174
(br 62
(pk 8 29 0x39cbb2e8836a34a2a7d373962a881f5ebc55422229795422c207399287359e5e65ee0bfc69c1199873bd5d2f46a9986c811787ead9f2f6d46c344efd8192c7a9b96e2f5db7ddba639a578a9c0703e35f9d3e40d50e672670e4c9afee0e5c848a221c9970f9208649158a326f94abbd453f611973822e622e986f3402c39921ccdd55454ef77780e32cd2dc48573c439baef514fc02ed7386a7c96cd0908b148ee52fd7b9309c272bdca7264a6fccf77f27ecbb4c7dcccc98e4f1f397752aef8851687b5c15cbccd8faeeb89c95e5c0aa1ecd699c98cc91c9a1f4e16d0864ad4ae54fd0f2b4b5be99e105a4ed75e381561569722ad5dec7de5c9635179ce5b)
(pk 9 29 0x3e84d65b7d4a9c92996e1e49b1473aa558f2f53720892e990bfdd337a89219472f96a59f96ea88487cfc835efa2d267ee5520bdd5e99f9712e111f67abd8576f720a7d152eccdcaa2f54aa5996c4996dce13648d2ed03084b45ec95f51458adcb7de56fd39271964ab7550711f73a8818f51ccb776a14784a4967ccc82f77ab123c470b70a2c3478ec1c654a902735dbe4e46c0b4adaa8b3ec75ba509075d98fabd2d8ad2e355e38b49372d8ba271a57ac2acdcb69bb4bfd7b95b24361f603c9090db34c46972a7ce62d417260cad4c48b5e3ed798b07cb74e27ff465eac51a868b5375d8be32ab679053322bdd6a1bf112487b7d9bdaf1af51116b8d741016bb134815f108450f7973be8554079276f8be48e0bce4c8ad93371cab53962491b7a817afa7d5e134ce3285e4232627a88c90db948f330becf39c5a6b0836a72f1554ccb27430efe71b6156699625d0f7ac91927f789795e228a6970e50499cdc8e07c6901d9a32ef121694a97d54223325c98c425b93aaf972a847277875ba3502afa5a16eb83a94296bb78a7e02bfb25baaf72b5eb4572e0553f1d41f3ec912d25ae479995ee73396e1f))
(pk 8 30 0x51f2e9b2b174995eb05dadf1a56a3132914b3fbd42c277bc4c5be348d528486cd3139d38f9c9b9df5b28ad2509335e250b744af7d45024b48aaf4b3a70a9f4d4e9254dfdce91b39308c88b3ef11a5bea10939a66827d20ab586d949612a2e90dc78aac7dd396caa6aa21b4fb99bebdd710f70bf4584de729f1682fd21683e0de198eb3dbe8ee527ea967c3e62f88ef03eaa8e7350b950f8b44872826cac53304be57dd28b10b8d8ab3d711e5be73284bfb111e7e535566929f364c4761b14a6b3ebc9fa7f945f093912f0e5b12a89a62591317abe434c55eb95b2b7e7d1c9c56ac31ccb4c3fb08e5ec51235a29a74223ccd4e6465bc209bd209629920aaa38b50f97dcaf57260278b7d7a31e9d162d319bc6be92bd14aa065e009a9d3459a22d749)))))
(br 99
(br 160
(br 151
(pk 7 21 0x1cbe4bfab9e9c8bf96c42b5e6ae344261f943d8c391b3e496a9f2adce22b036cb66f7ceae3e58c5eee57fef5c5f088bfb72386d0f7cb38c3e6df9c04d7a1ffdfb8c3f24a253908ad43687d136ef96bd7517d857b65b108ac2ba2f76b0d6646715885864b2fdcecd0da886b143272dba4b9307292a295862b95)
(br 121
(pk 8 24 0x27c718c5a4c7788fc6c244bc7c647a491f8dab4cb8ce7ad837fb79a1f2591ebcc20bf25789e378a0fcaf4f2f0d6c61a106bf8c4121799ec051b2b06d8863e1a22f86d4525c63d257ff38be6b550dbccc665c34471c8fcc738984b56305107f64e2dd41f9ecc4561a2217f9d3339de2a712bd204b89ce94c45b9a44a360db14658397f313295ed318e5b62af44cc6738f55a109ce7139cce31cbc1a65c475c0afdb2d97f698d2dd482629273c230f)
(br 120
(pk 3 3 0x2b45fae39)
(br 73
(pk 6 25 0xdb8bcc708885b65132952f91c45d79e8650589dfe9f1c345fd69845ec3314fd547ae705b68adee05cee9eaea87dab90469)
(pk 9 31 0x1288b413bbc4c761a66735797999c287c0dee5aedcb5d70ce99a386c2dc6d13f23f603eba7ec315b6c82ad0d996bda2c8e32341cb7d7ac36dcc75c5efc70a6a5978f0faf076d7935fc7f75e5ead2788d9c9a89da39e72bf5cb89a7696f245509a5436f9193b4e4ede73dc4b145532f9259786f328b65a1f5e4ab6e40ad4566dcce32a1eadde42d6bf5dce128789a8e2eb932fe1368958850488445a397d8407fed3d6c2e43f5462963b9ec3a8335cbc12624a6373be5ae1adb258bcdfb7af0bcf72d80bebd862bbf7e3ae37c92bcc692c730c3d5a221c85d7b17bc57f3b5bd5d4966b64097c8eaa63885ee061a08c3cc5ce2b0d8de2f7ef5df26bbe50f3d3eb75a309082e659ad9026287b6eaa2723a2db63d7398e2b7cab4e4f2d8d3c663e0a78e5b6135b517eea3e6f94e0ae17af3ba52ecfc43c4d205f385ce632219a265b19b5158ad5fd71aecb774b501fc4347aefe8b17d6a36af596c41f1359ddbc87cfc2f23d8fddd3257b6e1b6583626be547088389c280b89eebc5bebd12c50bee7976bd4cf01607cbda734e7e05c49dfb4067262f5fb0fe87c0d0f1ec2441cdea35e3a889e2952f4f)))))
(br 174
(br 121
(pk 7 21 0x35d853ef3267257d9c4d60fc851e2be6754d7bd996c6405871507134d6f34739e6e2b24a1f2fd3c565b9291d4e9bb566792484419f55788d96a2e9ca7de2cb6038d287cd45a325e3cc83d1668823dbc51ea74cd88aff9b3cd711)
(pk 9 27 0xba196ee97cdca81a7f2660d72ddd0169fd868b7f97fe245b1f0b83d032f110f7e43d5d6dd7b7c82e076792a4a85c7e6f22e5d17da4df386d44d72786dcebd89e571e43ebaff1397e1b1077261c9cdcdc4dc220d2a35e6c9435391ec17553d769e7bc86d456787ee726dc99089e1853ee8a74f6191c5cba1eed43ea113e545f26b9359e27f9713d67a9c182b53b93797fad89b9ef385a9b83fe3e738f47e1cb081dae5b0d81b39d730909ae235a1c818882e02dfb393091e37a9e5eb997ab7313cf397380ff7a0fbdc998392b680faf5af9a13c463d678bb7a9f9c998818bb0f91e66ff5ec9f82f6a10db407f734f1cfda0fe5b21f1c9fbcd87895cb3bd59e5d0bbdc3f61b140f992cf05c39332ff5add2eccd1e12734dbdc22f1773dd5e435b6bb52afd988493307c5acdd9e5a9c9333265bba1cbb55e567a485cbb4478fed453606e0b1d5746abd87ea74582e7a5e0b3667dd7b9be4af647197c868456787e9b410e43f32e0fc84b759e1af9336da4b0be3c2f12ed5a8cb8df99e3220effcb676ad4b71782eba5da67d39253eb54daeb2d98a8b091e6737af))
(br 167
(pk 8 30 0x2d5ae9fc8e63628972dfcf1db37013115c22a139618727501d51f27d8e5d726095a845282239327c85c57bb48a22ce2a109be5852212a2ba03638cf8937517cad4e3a1194fea76dd864bce095a8be5a63a7f2d996c4b44656a726423cf631e519988a0d4e4cc6a0e2256a52dc391b16a2263aeeb98a3c4e53e5b044ad421ce7111666171875707c4187c2722b595e0c28b7c8aafe703efda7f5ab092272cd15cd568f8cb68aafed0858e0396b4e5385ce772661c39bc9)
(br 166
(pk 0 0 0x0)
(br 90
(br 202
(pk 8 27 0x2f2bdc662a716a6f6a3bb1d86998af3b97d9e799713c72bc57e22d66f1443f5e220e66e170bd67a0b0d8ce27bce1ed69c9873da158e596cde2d67163e1b39356b9c8487fb8950bcf7898ce780e328b65b55739c9a4586c7c129cd1951861e39e5b5528b936fbc54ee7488c985bc34561361cfc02c667c5a0de7127ecf2bc47a42f2bc42dd422ce2e7191e989cacf4cd14c259f3edf255aa66cb6726a715dd)
(pk 9 43 0x1ce7264e9ce219a12297709d2258659e6a2559f44b522ba4e69b36a3ce928af88974397cdaeb8e911116eb2dacf47f683fdf35c8f9b87e4de6d96c8a2d621c95f67831f6c1c6c639a442a136a26928c98dba82ee35d2bdeb66b2d61f14e6ec7dce2d0cbd79787256aa1b50a57a4e96384bd29ff89476c78d11aa6e1b6db9c64ccfaf45187a4af3242197afd70967f19130cbf4fc93f286d49fd348be5377384c2bdd259b619374da7f61bb49f09a3887e636d9bd55745a5f547d3739f48caa1671b3c614af71aa2a85a84de9baf536ce2f101cc761bb5ce4dcb42fc51a54f8544576d070bd67c795e63fc6f950b33cb59f2cf9b618d24553e5b771ee11af22ccc04cdb38b0a88b5dbd231c3ca9fa42f2f612215af0db0f92a54d72f0df48c7cb62db500b74d07024953f67150765b61acfe9628d3ceee749e98ae25d167445a120b8d586c56176b93))
(pk 8 27 0x38c2b1ccd914b7191255d3fb6e3c571d714256a71326f2dbb94f9a7489d96c8aaf4a94daecd0d9cdbe333704e74dab5c5a452ae9fce5b7098d2323d6facc0925a169f4a8853f8f436564f57b934fccb6940c80e5b538d2b52ccc7c226e4f9c465bc37b618a1cb6c427999c7679d31e087fa53331d3f9d3da8b6711695b1f6ea19db0ac8453452bc2e21f2b5787e0b8d50f55478b8edd84afd76d8857c810bf6a2757a3d3c36ee32bb506cd257739311))))))
(br 95
(br 151
(pk 9 27 0x3900f6a16744cb6eaa2d73bbd9c52a7ab9442a101cc26f168bc5ff710a84a2192f50d8a9f2ea53de6e54e461fb82f32f77cc7f2584ebc390cf292c4a13af11f69d9e16e3e16895772f0a6b14debd967c3ec7c7a13f347a39678a256b57cacf4abd794228f6de16168d81384d35796f45c983cbe1ad62abd1c5e9b1075e384d551fc9796c6128caa39cbbdb2be5861265883b1f30e848aee1367108a3c36095aa993fdb92b8adf5c52427cc6fd88b157dde3bce51c115c554732399618be923239a10996a0cd1392bd715d0e7bc1cafa05eaaa11f5076197e55270813618caae1f90b8caaab9dfb61a7d678734396c134476e2e2924fd9ea18f2a6adad309a48574fd8a19122dc24ae5b5542dfb05b2b42dbb0dc993677fbe7114c6e8c1cebf7d22575ef0e649ef6a73cdf49639456aef772d4446314d3088be66450d0fdd6f0471f6289473129f978dec5089cc5ea30457db2a3f9710452c1e8bddf850fabfdc561af963ffb67112dca37cb)
(br 121
(pk 8 26 0x699588bfd9c420d6864fde99c91c5a20f790384f3aea3389cfc95d456d799db284ccb197f2aa9e08db4e5ae91c5613635e85e353672de64fcb6494d839c24f2f099891cc715abc93cb20a58b52d3155195b2b2da2dea4dfc8f657a992a4bb48fce3e4e3a34fb3c1eb657aa2cc61a59d9f1e027968572d04e5dfddac517a3c959c48eaf09bc4c74da4868d85eaf0284504651ec1d7a9b7fb0b2dedc08b976aef3bf9070d1297afb4d60e5a969364d79702e6798be442053131bbdce56498f61db9b71b71acf23cccc23b88a2cbe307c3cb6711c985289589cbe727ece3de17946e5dab0edc362515b9d361b4f98ccd71)
(br 136
(pk 9 27 0x77ad35b4f4dcc6b69c998ef1178e4eec456b4f31376792c7f378ae2d0bb71c9e69bf90b4953c8e51d695ee5f298c0ae4ce56dce4d0b27a8c8e399b84f4253132544f37d6a58392f7294c96599bcbdcd8b43927253b84fcb23a8785cc4f10acf48a7f5ab9d431ea8d7117112d46155a2eabd3d1fe3dc6bd91caf3f677ae399e4b03318afccf72677ad6f62e3c6138f8e179685a9337c259e477fb1447c5e3cad5153179e73cc74fc67305c9971951cb56b9f294ea84af32ee54a67a770bc2772c1a55b6e323fe1108f661a330b976e537fb148f5e51a852a47c7cf315a8cba154316bfd36274f39584a695bc7396a98ac7ca6a323987bd4316a84de279ebfd7b4dd698215c5e12c373988b567b94c67268a91dce6e642a85739719519159884c8e1209c4d5d4813edce9bbd795f205498f029252edcf1494b2481d084eede58777cf2ca1afe12cf72cb8bbc5ac733)
(br 160
(pk 7 28 0x27278413daf40c1f9978f49edb71b657ece50f7e7f2bd5a89f5a9502edc4b33093395edf24abd6cac560eaae556e1322676abd5f266f96132ee55a938aa6495b72797d7ae509ef2e21b067954b28692e525fb984f3c11c86fb6bcde1ee71)
(br 90
(pk 8 27 0x167a3dbef169731d82ef9b95e3d09bd442aad94bce4d866f168acc4e5ad39666aea309c9881b651584b17e48fefe1cf1ad435e617be7bdb2b044251ae213da872966ca26c21b6f84e820572ccebc21c3306ec3d6ca572bcef8a1e40c15162b8c98b957a999cc42226cb1e12c33678ae25fdb7ce51361ad6bcafc2aace2efe7ee668f0ddd1efdee4cad39482aa32e37273709dbe6c5c5330db155ace26f16e3eed)
(br 166
(pk 9 28 0x41af1ef3e394b5ec4bb4baba84b392f2eef8737a1ca78e4c4415ccdee5350b093ddfc39bb67157513c44361cb93ff778a25e19614a61b60edb8c896235e6f2ec7aba85f42ce2dfcbe8f6debd825325090893d5d5e632897de2f12c6c7260a06db8f44cde5aaba89733511977acf393a323e859c6164dc2206d76aa11108509671508ac7a8f23d4d852d5d44bef1bf1f5982fa32bc11534b12f059c54cf0186e3c467b38b0af696b312ffcbbad23db7035686cde5625d7523fbc9f3632e7bcd92d426f2868c09a7b6e06b5116710cf12844af16aed3d66ebf2a11255c9851beb5b63febf097b61aa21033cf530be85e64f6713fd3317c784e1c82f5e62c36db9c5f1cdd278738567a859c4c22f27c78e7bb950e415c980ca6434647872142f76ccfbcce5d872a34abde6ec359e1c8adeec7e1659bbc2fed26774e4c228113f464a1b147ee63ef73998e5776cdd9c49e671ef255bcef4a93d849c27089795fe7c61bd044e76f18d)
(pk 9 34 0x4d71270eee53194c45335d2b6c36f8b59f2080e4f5ea7f0d884177ec2816f6178909f09f209275c45a93a516b362105d0b2582bc7358414423d5b50b5a9297b142477f331856176092c364f569059a11392cf59b9c5ab7cc659b05766d8d7802dd3b9c98e0885cb318aa19782ef16692ecf0e44d798c0b6a3bae2e7bb0a33302b982ec5259e60c9424c4bcb883e3dd0d98dce59c7809d7989371f74af110e6bad31ccdaecb3fcc24bb7a95319e96798ccc365086d5a5f158644484af4d936739a478856ab882f444bebe7f19c66f9c99986d472ba634ab8c2f4604375cd5a0b8965625c2563f93de872c4322582df42cc6f137a8c5a51c786e6e1cbef376098ecd18e196e2d09628457b51b9376872d9ec5af2bcaea56c04eec7c2f8f04ec27736dec2152e87caf17851662b75fee1b53c4f6f4de6c5a89e6dce8f32602b958439323dd797147bb45b432bc64afe30dad394ac23c2cd8b5dac57262e2270513de18e60cde6d6af1318f6c55b45a0bbb533ff)))))))
(br 91
(br 174
(br 136
(pk 9 27 0x59f6a21167daf295b1e212df316d7968bc23933d3ce8c0cf4b01c796797ee59b9cef3956bb3575e2fda7f67929058e46ffcb238bfd701d68f9d35691d2b467cc3cd76f09cdeed5980e3c39c276bd5c99f67ca3d2cba87cc42da6d4e35492b4c21fdc981fdeb1e1e8fcf1598ef136f8d5e7ca492f39477133939527dcbd727e43fcb73a7d24a5ce4c6a0c9b89d1ef959e1f9969754555d062fef1cbe1a87d5a4991c967db9cde42e6493e4b3c18e7ce56b933962de2ff3f7af7415f4c8eb3d54fb7c977966ec3057a67d3967cdb140e7cc0b93832f09ffb59e8a646bc90964a8cc5e6007961fb75e504fd4e52b7ec9f43e3c6f7d92dcdf2c24dc61798989a066f730d3ec6aef159e71e4f62b9373edc13333c87c4d437aaf1c4164edd51677a3978fbe4d8bca2fd18f51e2172ce56f0c9e109d28ac3aeb8ef5a9297c17065a87f3113a8c3f15c5eed15a2cdf24fb2580cefe5bf6e715a3d876f33)
(br 166
(pk 8 23 0x96aa823da79288439c217dcc7ed735c699710fca99cbd246d7d4b51044c976e1c992f4720cba325e73b0aecd974723517a861fa6e4b208aeedf7478957a3981cbd39dd1ccae1a4fe4df3a9c751e85b9b84bba724dc5707cd31c993fd7465e369107618e5dfc7513bbc2e2f6ab6fda5e8d41887b789d5a3925aaa5577ddc99cb6b97454c4b7197fb7ce5b992d9af7278c9a7c737efc4063106d2352cc4eff3b4ad1f1d5c16c2a72616c2e450072f87d3627a0889de1a2af7da96e2b914ab377680ddeeda33f6961f8acdbae8d84427f9c65afb78f36e5e7786a6e2b8bdda2b0fc97ef33)
(br 121
(pk 7 19 0x33bbf38d5ae391091c4d4daf6d4bac5e2a70a73af3f2c4282111890be5af1c8e211306bcbb717822a77cd122dca239cb6f840856ea9f4ce0bbd05c393555314f9caa7e741768bfbc32ce58fc8e56d7623899bae1412d76e9b0d1b1dfc6b6aa2cd6cc26ef2dc5e368cbb5b7628904411f58f0976e6333)
(pk 9 31 0x4f67b984ee54a9f68b55256cf6dd7e72cee8fcd0ae4273cf9cae4c0bf9dd69adf0e774ee0bf8b14e51caf3a2721301d2269a5397345ff8a3d54393d796cf0ce4269e290da42e551a0e41cf97bfce5bcde2aa9f61acf4787eff62d689bf28ad86660efca5e220afe2df5e8e5d33eed385fdd0f4ad3919c18ac2bfd9dee8aec56dfdd165d87cbb7a77bdc845fcdca19c98f5679b773323bc05d9ec31b5371a8aec53df951fce39ada32e70bc65de0d37aa7aa863d10af51e734b3cf39c65cd3cba191b9a39d0ff7b50da669880fc6da2b9cc4417dd1b1dc947ab6a16038ac65cefdb1f109768d1e2bb14ef3b97b6e6f610daf53799a9e6c3688464724df3be4b705ca7f10dbee27ca92a3610c7988ef6693cbf4aaa8838ca453e55c033662df39a7f05d4e6deebe4b79bacf4cd6a1141002e53200dd5b4176ddce598d5e21b56aa905bebd77a668f5a85f8a25da769e25e6f7a82625ee3a826ebe4f74100fc46a626f5e849040775eaf932cda1b4a81b63ce398fda085c24f12f2388e64b5952f40ff685e23cb045759b36254e4267b897af7936e5ccc4f8fd7))))
(br 160
(br 102
(pk 9 25 0x5abcdfe6378b7d9aed5d6985bc32504c3db3289c988882c42be2fedc110676b2e39045ca092f55538f339be5b2a9cd6cbc1a55be17a507577c33cda68263124da0b81f45468f85b3b89fb0ed54cff317f72e99cc95b3249c9a78bde39bbe66799cc94d99bc4a4ad54e2dfbc4b7a99be6e9929c5fce4e619dda0dd5920e42b9297bbd7672665e211d324fa91cbe99955ebf287fec5e9e6ee336aef38f75093b5db84cefe50268b35bab8d24430f3f64cd9afda153344d25de673bc6cf3f90651501cb35d71af50f492576b17bd33088ce63aa4fc009d4921b74d770d0fef77f2ae770908977fde20d95d0447493942505da728a496f8a67c587be664771104545bf0f14cf33821dc6d321b25b522fe4ad53d5e93945f2d586039cfbcbab55b492bc7a762bc644064d30ef4f37ecb8fad53d6c855fe6fbbd28c39109491e3a2ad996a0d83b94077f80c26bebc72390a92d682529a09f929d756a5e3b0ea8e4c493fd9b7c3d17b15284d72de97b3f96a1352a4b0d3fb185fc9a0c5bb0fe4256196e6fe01495fd6ae3fd9917cc109cc32e5da6a0ebabf91d15ef0bcbe774babc50a955e764d7adb95495dfd8a0e6616abfbfc4e3baf55a24e4cc9ce5b)
(pk 9 31 0x1fbc3035d458c8b97067bd497243397c18bf78e58da433d3371eca27b8c645cb833d7faad36cc4b6f12c234628cbd7acb8be1145049cba401b9bf663a2c4c4e4b4fc4faa013119cb60ddb0fc65c09c94f952ebbdc632fad847dc5f213f6cb6e97bc3c12f7b78bcc74fc4d7b95b19c6f1102dbbdbcc715c9248a68947e08f49de33da9141eb7e5b04a0a1fb709241aabecb6e9196db6687884de9565996c220c97b14561588af5970d43d1c512b799dfeedb087d7c5fbd4a3e6f5b77779dfbe87f4b9cdfad34ce4c4e8b5ea4414d631330c18271348e5b0644dceb6966ad583a46a8be8a61a086cc944cb49bd7cef16c82e75a8e56d2aac1c64c5229ff5c5f1b3451457fa4a22d8881bbc5f412d7ddcecb600716e7e05494d4898dfeb524d9abd99dbf2832ef532cef5f89d4fee0baf7945f1304f2d914329e6ccd76f4105baa56dfb0491dc60d33f909edee51b))
(br 118
(pk 9 26 0x470723931336f1f765b2ee193db70da3d9aaa45063a7d539310ba5ce393ee49f8e9115f9cb715a544325f21b7b9158a498bd3f315561ccccb63923da8a606b55ea4915b727aad9e7190a89d7af932cad068feb565b4a97edba9d25e69993d86aa647263941079c94572d8ceba7773067805456a2497f2d833c6700ad56d513bb1c5fce4a61965ca726dcc4872821c905be5322ba43929f9b367e1c9e6533293171f91c9c3c5fdea8f788bd45d29f2e2378479af50fa990fad1391547f10a1f516cd3f2f3137a3d54961ca793f2392c33c0cf29c9053773153a6dc6f5b5eaa91c4ec6298a65fbd17ca6174fceee95aedcb506794b97160b3464b6c3fee067a6d6d2e2bd314fc724706611cd4de629ad425259ac522d68732d69d8a5c5854de790702ec4b53926de6926a4d92c729e76b798474b18046d53b69856a61e949bc713c4f87ea84dcfb35dc0ffb85e47f325f49335970bc48e7e796b3f8e4180e667936e3d6de787791e6c36a62217b8e4c6534111)
(br 167
(pk 7 26 0x19a61844364b107335040f87e4dcdc64a745049cc935c723d95c75194dddfd6d4f0d91c95ce125987e7ed15bebb6a5a9ca644faac4efeaa06135b5cecd03e1bc512447b49b7287e323397ec325be5b753adbee1c89bc9ab96c51538aec108c95d61b15856aed1965b3123be5cb33)
(br 166
(pk 0 0 0x0)
(br 90
(br 202
(pk 8 28 0x27c731216dde69c899568c6cf27f9cbe4fffb396198e612576b0dce12627dcfde24deda4dda8fd9931251c98d5a224ddc99ee43d2ab69c8e62213375e3e907703e62b539ad38c44bae6e7789c9f9e2da22ef450ae094f98bddc6f94ada88b679c9b0ce68201993933174a8be482ba9bbbe9c59e72114b0bfcb332d4a6c3510d728d9de29cf929c72a29b798acf4fd3305d86ed5c412726534a971395cd0f25e5b)
(pk 9 35 0x188736a31e50222d98fda6b84544d4e9c3030943193e9af6e9a6314bdeb51a96be2ed26e45f2f486d74f9e3139a6f6d27e5d9f410895ae372a28be97678246cad3f69f8feed258463c0b67348ad5ae1226992fa3f2d873392d5750596f08bbca122b7797cdea21b619981774b7d360912ccfbd7ab896b446d3bcf09114892af41716bd2a7630f711e909357898e53991bf5ce9f926e558a0669944443471992686d6bfbbb49f4b2f0cf795b1e5add0d8175d77b99ef861ca6c53b56286bbd2a05b2f321347d9e778d7321ccccfbbdbfb0c94337a77cdada8f5386c9737065774ddeed1ab1582fd8736a4fa5967a7fcf38c4b0d6d5386f9cf535ed5041107344fde12586c6ae7b577a2864e51161998727304e7d864fccf2d8c72d445e2bb30f0af6133162cfb13af5ae4b04fc86a54f90625730be661b2671e1ce5b5c5dc71937863572bbdd2b37ab0845da1ce5b62b93))
(br 140
(pk 5 19 0xd32df0a7cc4a672e532e77884b15da735547b0dd211)
(pk 9 30 0x1ccd89488667e7d86734e5e726d056aed5388be5032279689ceb8b09956824e7373cf4f0d827bdda9fc1704f3885eaa72731cfda7d043dcbc9cc74fe0bba4c36a3573bb54ec566cfddc7ece66f279cbbcf7e526c4bb59a8786dceb54a199eee4e5faaf13e75c270870ccc128a8f618649b39a9dee87cbc724b31b6518e1fd34af0ff493d7ad76155510958426a52f242a8f6134c196a7aaf897b2a6616c42aa28992d5fb36af4249ce59fc5fd716af5be913f6aaa8aa7e5b92655d3347a7f0b6c26a5e09ccb5dd21714d3645391cbd28f2faa688586dbb09169c944d97928e41756a9ce79a2b48b0fb6e06c24acd62deddc4d9bd3d04397a5eadb81f61505cc727916d51e2f62b094bc90ab7c95e2cded02995bbb4cc761503eb69711cda92b7c2d82e4121537a3d840d662272b1129360669b0c046a251bccf7b342f63ca3b9cbde173944ff29bccbf6c77186654326199f32d8fbf641e71086fd963ddb67833cfb154e4fda98dbe4faae4fc2c6f6230bb9574cc2662cd43e559f2aa66be4dc2c13c309d664b9fbf6194a7cb6d0f42d169fab4be4b6bad44b6e530958661b51c989394d7147e5b))))))))
(pk 8 35 0x137d237aa86c1c8e4aed7a4e91b197321ca5555d88ee4de252ea6c36dd33304855854b7547dea2d2975086d1ea0ebd82eb8bbb342d6271ff8229e1c91c367f88a6663ae0e7a404d70a1fb536d9888387fba9d31687ddaa16dc7b2f93ecf18253bc4e796e12c7dc9b82d0fb5d4235417998d44366f778eaed9211ddf2d872472e2d5c855bc8d495eaef47b6eb3d24361079b451e91e39af86cbc36e9c631b338fcf4bf63799d25c6626ba7aec690523b2d8f45fcb02ff2d77f3d247108f4de3390feba4829c9ab5ffee29d3dca6f4793818d)))))
(br 136
(br 158
(br 174
(br 108
(br 91
(br 175
(pk 7 15 0xbf2e8f754a68b39c51f21609c0b299ade7774c6de2fbe1ec6d952665e73b9a2cf5ea52ba2a80f3af447c019fb5c1c74c5edbe6805c799a05cc3a72760e87dbe471684dad0f1e6632d56eb1)
(pk 9 24 0xc9bc40bd386b9a87cd6773b4bc13bb2eee93f7a17483cce6e1886b76660cbdaed4c4fdef9937320d46ef857c9b1cdf14a6e37ac73afcbe329f9dcc1d1c33f2db8084fa66bf32d83a3fb0c65bf91cc465eea9b4a44932a8a3e0cf539ae5402cabb7d746a2f4a96831f5c1a07193c70bf3c78b35d88bf83916ab0f92ad6db827e6f91def63bbe4de1f1c9cb539ee80c69d7372904c9d83b6e6287cd67b22c1b563cb5c516c8b11e0c2ebb02f2a61d39acaa1352ed11cf1c79c7db51739cbb1e5a738b40e4fb9d753f321e3f5b7cba2d3506dba9bbb976f43a1b6ea6ebd3b80bdd352b51cbd8baf6291a9dd7bd60057e87c8e4d37c3deb625516978138b0dae7ba6f29b0761af60989a8e1a9b49ae543113db89536b9cce6b9916254cdd62af44d7686734739fbda4132d7a988269cebf9bbcddfc87d157639de9cfda5df6902ec6a865e696c5f30d7413957331f3d1e5d81fc80f7c011dca44f9a951e9058ef5aa731eb16dcd5d6f956b4ba5a777c9748a63afcd443ebb540598ebb458bff3b53e7074f))
(pk 8 32 0x768a40e329f6fada65d7a9b914a62297aede655eb378d20b957bd1e8b8c9dfbe379d6d3f4f9157ac5522f6eaf92997f4d14af6ed12e9f4fded20bbc4a6ad5dbb80acfe29e70ccdae81b77c64ec9bac31ce93aba84c63a6bcc229972541beba6d52a9ecd357cf5b5edb7139d62ff98f4ce75c5d48a5e6ee1b48a5e5d8f2ea99d499864ef6f15dbad5a2d5d0d061d16996f56bb6ef30c63c4cde8b94d77cf3bcef5e8694a6ef3bdbc575ac2d40fc5dfce6ea62dfeb7c80cc88f2a75ef2030c9d452980dac6336553584dbe5379b1ceb1909fbeb4063a2f5ea54d73e31359686b2df3c3bddbce29daf5c5e9c3a4fdbee0b09adabd3ba3ca69fa72efda4073af3427d34625af335))
(br 72
(pk 9 30 0x6fd9f21d45d3e8b2b6f37c946f345df23dfa5937d4f0ea38857d1e6678bf23a8fbc8b1dba8bbcea91ef91312b4664ad5e3a2c65548a8f7b4a7c18a35501b5e717d1e8e274fe9f57af6badf1c650cda6c5193a55061eb587bce5fbd4fa1d7797ea817f517c972b41957ccf5269bcaa068e998ca3e8cb550c657b07885179f81def43ea9789e57f7847af6f93fe8d6ed01ddf527d0fa289e0f13ddf2a0b9722fd75bd55f17053e67dd06bd915164b2bc85431eb82c138bb75769bd7e4a9140cbce743e9f63ebd1949fefaf6fd8667421f23cfd339fc52bd171d27af6eb0bc199d70a337bcc9ebc77d80b10b5c677a8ca3c27ce8110f9bf5c2d273cfeedc3a818e616fd1dd73eb79ce5f26030101657907cd65d0335fb4974c93c5f9f4e81fc842f98b9ae321947055e5c7df94b0af3375e5d7aef76a442fc7513733ecfa965dafad517953ea6cd7b7392b43dd523fb5957e4fbe628ebc4efb09d7b3987b552c198f1ab46a5cafdd4f9578e7562c4f2684d03f523d5e57d935ec4caab2639470ef5826069f83cd37aeb9f5364f51ad5ea326bb22baf6e1d0efc9d7b78b8755599819e4b37b6eb5358f46d7a91d463a26cab1)
(br 90
(br 105
(pk 7 27 0x17e3f17948e9a68a9b49059af5ebb2717ca8c559fc3cc1e5411f9fdd46bcf908bb392693e9535f07625529b5d29a7d13bd4a57546217889aaf311ce6c0b1dc5e4578bbdaea7297d7e383e1949836eba1ea38590f6babca63903ebb2af3af866d780b09926a7878a60f7c9ad2a22aeeb9763b54c1c93467b162968beaa5f9547ac6663e4a693558f)
(pk 9 38 0x15e5936fca95f6aa19cd74b48cbda3d5eb570147f9d3f538b6b4f2f54652d24ad0e6e57b9fc4d72f3353fef2ecd834cea622d2bf55e4b010e73bfd2589b2abe6ba71183ca9c964daec445cb51ffdf317e8c8ba6edf11f13442d34fc722f859fb22f9eec39271bcab4be395a8f65536079db5e1310b595e57a98844d2ffc8ab94c57c583faec3f79e2f53becfa289bd6914af8b50c8b8d7887e60e269f39cc8666c9b9eaaafcf47c7d8ef5332ebd3ba6ea37c9070ca5b138cf5e4e26bb135ea95f8a999f5adea268bf5f1ad2dbcaa2f956545f3922fd520688447d3ea187e8b5d8f5375a778e4e6dd7ea9cde4b1342662f98789f0cf16624e24bfb1e4aa7e25c4d25aa95e0f1922a6ef52ae2143de65f7c89cc4a7ac3581ec447c879c80f9f17f0b09a87a7c2d03c3339f0585e4367e779a4dd6da5d6324e253869cc672fc73f5a974fd528d54abdedf4f80e3929af8a72714fbeca7ad0d0fd7662278b8ebaadd5beba038bf9f7d016390e49a332a134bf86259de0f6f27c11f4e2be2688407190d2fe66746237abec995b2913472dd5ea8b2fbe51709917c1c65ae93))
(br 96
(pk 9 31 0x1b31033e39f389f03c0d9aeffafd8a3e03d0f1094ab607c5af52714dbc9d7aec6516b574bab998e4b1adf4a76eb550c8145bac0f0f1ceab41e89a2de66b5d4fb4d57bcb9f69e1d19a8c8fe3bf25ec961ed7a5d4755a8b27badbe399cdbfa84f13296dc7526c473b98b5de4e231d48e93d7c1e9e3e5c0f629f2987a87ad5e6c7d74d6452797baf2f764c331cf7b2f93c8a19cf89c50fa30f54c1983c29c3c87e84e6b01652e9f7395b1092c87d4c0f0cdd62da18c7d487d3e30719fe94dedea28f8623d5d259db0ffa4f90bd45a6e5eb58b3f0e93cef6fb6e8b188cc5f079df0ffa1aa1e368bd4e4b09bbde2e75313762f52b6bb6f92d8da31352faf4af9f730b55e271d499f47d3d620fe1997c42520c09b9f5de39be5795e2f2987dccb69ec73ba258bf4682c25d1b12be7c34ae9153f4e43fea04ebd3665d4e43ff47bad13cfb0fb146a3df998a6b79bd48a6d21f0a5e1f53d61ebd62c067a2cce7973d3eef62bceaf64e1d0795e62a907541a272dc07798aabed9cf80b24c264e2a31090333)
(br 84
(br 112
(pk 8 21 0x1327d9a39c5ccd07d3321f2d17e021dba074eb173ecd6fb16910bfba03b1522732ecfbc497e71be962e9d3abe8775c31f1f7d77c5c5bb9ddecd61b7df6bc2694b82627ab37097f4d627afcbb3ab487aba5e2992df40cca259ad1722efb53b33cd5e1d4972935c0f45df4b71304c0ef696f8bf9f2ecbd369488e23ad8fb35cd2fa9ba70fb0ea755efc71681f38f5be1c68d22c72587ec55ed1607c4b95e576a92f66cd28c27327437985e45ee6738ecccb4943c7ce7bb2bc9a8b9ce2675ef8bf53f2e1762ebb03fceb56fbc53672554d897135d61fa663d5dbccab176f8bca40703f5)
(pk 9 35 0x75b998e55fd8bd6ababb0baa7e55d7108abae9f1fe93fba957194bbe5cbafb26fc16271c7ca3df7a9bc9bb58ad195f79d02552e82fae9baed7e397984d0f0eef92f79af2ebbaac54581e6b79b1f0989c20e025d2f04c847a1fa6e4dfe8ab747b0f27e4fe1e6ea6b53af64980be5eb460c6f8f3eaaeb8b8abf4965ad78b4fb13f5e4b2ae34a2de6bf3ebbf1f2a9b5e5d4e03ecd2735d6bbe3985bce638090222ea9549b0f35f071ae5a727385ac3f534b56baa5b8a79f95b555edf6ebf4139f6ab3f87896879c9f4d29fa331f8ba7974cb8856d3589c6b835d9d0fc4e27a40b7d3727e09d53efe93f170e978b30101e661cef3fad999724c4e4ba321e0dd64fc424d459693576b3adf4e943c1ce7198e57b2fcaa268ba90de0f2bdcebd48aed0f866fdbbc5ea198fc581eeb8b92c09b9b595a6b3993e332592d81f60ef9fa4fcfb12ea745af70f53))
(br 83
(pk 6 19 0x53a4de5c5a06268681f29e2e39259029980d49bcd62040f6e55fa45cfc1ace76eeb7381f194cc0f1cbbea2cbf6ea40aac7f)
(br 125
(pk 5 14 0x1371e917ba2ffbd361f8bd4deaf31ac1b6e45e54dba9051ff9)
(pk 9 34 0x2c9801af22e2c0fe727f2f79ea763e12e3455d775c1a1726d020d4f5f9ae25d74f433fed4c03c78f57ebd4b2639eabb45ead1e95bbd9ce726ba4c9e06a73ec365495621ea8b81e3dafbd93eec537d4b35fcd0f14d17310fdd69b22818bc4d25b1f7a8f76e01a9aab5c84314b50faf6b8caa95f1710a66de43fe4d9aa8843d536bb59ae6f108f59f8325881dbbe5058d63d7986a9d174a692a064579bd575b71eaec73190379bcf19bcff5430c83deadd5331375fa872a03ee98d79cf1701fc873af6be0e03dbcaf1a03d3335066553cd73e12de7b71262696960fae6f7c8bcccf4f07a0c9e1a6f7acac2c6240926457581a3fa1ef15d4f93c34deaa21520e22bd4ea89a7ca5857b1ce73e52e9fc5e55d7b25b1f31d72be861df5dba8bc691d6e93e53196ea9b9dfce4204364cea3adbda5da4b788424df9daee8f8425d9ff3c629f2294d550210c3c9b89fe7195eb7ca5ce7baa1bcfaf179f7bcfa9637a6ef3ba3ef59527f7896e329fa86769699dc1c4eaed0cf3aefecefeb2ecba9e9b83fd3192e8318fe7bac1e4a9f607a6e5934f7995edef2e1a4b43d7e7972a94cde9e6f917ec5ceb1cf6e19c8bf40c42a61f))))))))
(br 216
(pk 8 26 0xbe8c8adf2d4d33e8bbaddedf16a673ec7ce555dabb66fd96e7343c04faad22a7e01759cf36df7781e0ca3f9053d52f6bcfba5e65c5da5bb9d9aef4fdac9fa8ce99a264f6dceb4fe181fb5f66d1f3b7e7db36ddd6ef24dca9fc796a3b9a40f25e8bbb67c025bb6e4f77ad5cb4e0039bde45cd25c50f51cfc30c042df2a9d3345c69016c7c812dc072e225d46fdf58e739cfcd801772ae23e3ca2a3a8ba1e998972dcb880ea317a6d264e4d8bdb1dda734dd3337fcba451d3f1159f777592d6619799a8cc63cb354f243a45ae63ac7f356a72c5cefdf27ff67cf5a6d24f50f67d2a29348bdf2c39993617eba6eef494ffe847c309a4c6639)
(br 108
(br 125
(pk 7 23 0x4cc05be8f5e3bd522e749310ecf9dc27de49f79b7919ba6b0fb92bae73137cdaec1e9d2fa7d5d4a6df3bcdc5e35a6e262393e2d2ffc976de5ea9c5c322d45cf35fe926d743a4e4df4d68de239bc35dede5363274a41baedb95d44d270cb18be6f999d31ef317c4ca18e94dacdf3a4a5bfd43a9b073f)
(pk 9 30 0x30db68fcd7389fbb8033eb566990beaff37c93880b0cfea379af131ddac49afea879ad2a9ad36ad6f00477b59989f5799d5588a49c578edb89a999f66b3780bb6960e358bb7720b47d782de1acc770322f4a97f9a264d1930be7ceb3c98b572d30cd634c30be673267adb6c05ada4e8ef326bd1798864e7dc1602cdf1726633246f3282d015a9332f39a4a2aab9e63389a6f2ff5b6c7a2fcf80b1694de632955edbaad2af1f60a83bab9e3878e35f206baea9adbabbb5c55298086bd57405a7de6dfad1bc51f14994cd17c04c5cc91188ee0e7cbe8bb7dda8f628bddf3327c02c56f8ca734ccab362d299b145557034cd270cf599a5aba15f7c04015f1a3e45ff1c05e19330636b3f326193ad12e736ea4fc632d3b9926774326ef8b85a57dddf37d7cb5fc722c99b7cc6a4eeb522ba43295f33ad4a86b171ba9076ae735f357197140daf9b8e7159f22ea6b309a268e09fa2e67358a9bbb57524a7ef5aab576ee69))
(br 109
(pk 2 2 0x2d5f03)
(br 110
(pk 2 1 0x51b1)
(br 125
(pk 7 24 0x47f622d36d7d33454f51ce9494dea3486654416be50e4a6c77478fc639783553bb7982617c5d3336831fb374ae9a5da4a6ef47d63a557ade5374e16a766d8fb7c5acd5d4546d538f5760c1a523a9be99f79718a58c52639)
(pk 9 32 0xf90d29b773e9ce99aed156d9963d90252ebc755568be2fd3b57454ed1af62f9460ebcaf054f962c30189bd516078694c4fc641a66e945c5abb14c322d8689d1e959b9377acd7697b8a31d7a16dbe5696a2e45dab94e296d69aa9899018a7f4755e1a5c4c67e556ae62cfd7d330135d7a4ce6fcbb9eeceb4d336b9885c4bb1f788b5be8bbb4b5273ea28173535af4ee22dd21ebda5548e9299aded37b3edd378e8d4be279b85fbe447c34cb6d992e2913a62e2b64db7c6fd4787589489cd631066b8b4658a6f7cccc7dca9175faf2d4d21f66c74a4bf57daae8b5334dc8f6281edb1d0d1b52ac7cbacc776ba5533489ae656ae3aed2fa3d8adf66c54c54d98e32998ea3ce3298c9f6999adf2f5478d19453d5daebd1a69c078a9637975d87f56b16b8b5173bacca6ed454be34b7d7aa766864bdcc2737d9a17d390725415579545b5a95aab8a314ea32bcc05abd1fce73b8da428f80627999bff4dfcc687be5cef33ec7a543ad64a9943b55885eab150bf9d35eae4a99a3479f)))))))
(br 152
(br 186
(br 134
(pk 7 19 0xffaf3b4171b4c662c5239d0309caf06e7509d0ec7acc27b51a54e2388f1ff46f8cf09f3b7ef4fe59beab5164b62f788e275db7cebb585b7552bffc848ac2c2cebd6a52e2d03eed0cd175eaed8a76ffbb90f869ac69318efda8a2bcb3378849cb5ff4fd7b0cd5549e6521d476dcbd01314ef7629858efda47a4cc48a5e7d5a96e6f55312b)
(pk 9 22 0x7f2ef2058ab51793dd2a75f4fcc58e17f96df6296679f49cb62b57fe129f5c19a982657905f2c81668cdedff2cced8f3b826a773f4826e5958625ee919b986173c2691aaf969a3fc9ae17caafcb5e380d5b73a3ca657898269e19bfce701f87da76bb8abb9c6bd2a71dfa619ad4bcf10c50b2fe275e1994c568f74edc37f9dd2355a8bcc5861355d78e61b9f54b4a45f084e7ff578be058bfe48af4948edff9fd4eb511f0c6ba3d0895f35ebe57b7a44f92d17f7c7114f1c5f328e7e5cd7aa87a9dfbe58f96ba3b66fda7f257fdecbd0ef69de0de64e01979a62ff919839fdf5a531cb478b551664e6b3bef4ef3b9a8c7f318dbe33279143b9affe1396ef738c9a3d3672d8e1e8cca676ff96a5672c56a44bd3b70d359f798b6e529fc5eed8b74984f6a75520b17d6e2d618181fcb36f0b15b9d9a17c4f5c6dc66531e6dc067ff47ca3b6e6dc66087bfe897a4fac54e66cfeb53b7fc8f77938f3532fafc275a91e8434a3f0c74f683c8f527fa785a4f53b6fcb19b76453b17))
(br 198
(pk 9 28 0x19abd9b3a1a99b1f252293d5e23bc57bf4693996b172d5be5a5ad3917c50751df4b73993db74cc04013d6d4968ad0955362d4f8d273613b8bd9b0bb0401a72711f6ac54cce64f7d6ff68038f9983aaac79bfa558a0161cd74d180be6c898476fd3a5b4fa7ecb53df247149d14cfc59aa9485c6935d18db93cd7da2628d48eccc598b704c128d4af8e7d8b943295a9020230d5334c7f53345c02dfc0b84f17291980b8cc9e135081c8b833f935a6c6d60a55b77d3ea1edba919a8fda298f1a43a19e12da53d291e8ac431a379e9fdf29997d3ee923b5d2a013b95875f38ae6626b5c7393d09b78ba7f48c2c05c94042759b7c56008cd7a9f42cef7201eaa39b1bf6e762df11750b1fa42c0e1a6f415b1c537f4b8956a1cd2ccc0769b04e7c512de896444bb74fd55496aefcb)
(br 204
(pk 7 29 0x778d5deed5c96eb36f8bdce21169ce2d5dbc4c46643d4af4fb4e77af48a63ae5ae5f109496ee73ee6c3159a8c77e12d390f48edf6fe3192a6d4edf47f488f0b1296eee11f8c0477a1e1781c4eaf24f50702eb548e3292c4da36985e95e253de933067796894ae5e9dbd273840f7381ac428b2781e67d53ba83bc5a6bd43d8f9297f0faf2e44fa269f333f6e9fc56cd)
(br 92
(pk 5 14 0x14c3c799b8ed5722f7494bd496db38f1dea37f98c47f34bf85ae13)
(br 178
(pk 9 32 0xed22a52927af5beef03c0d2a175699f6858acc4657394dae0cf0b30bb35bebb3b9856f5d669f69853ce3ef3afa4651dcff55cc52bea5a1d7d29c5c71a57fc7af1c1cb4feedcdfc73ceb8bbd4abbf73f80b075857c65cc6c12d2f35e39388d45ec7da6a2a1e80cc6fa6b7fbbcfabe7709fb7d9fecb7a875cb77d783433dba51cf2bf0bcf0166fe5b8cafdbb81d33875ce8111f32c9c465307e36157c79bf97e7db968a82a1141a7528bdcb859485f358cdf477ff205b762ca92cc2427edc602622b99847fd6fe21129fe212706d3ec04d6df799bd1ebe73e29fe9f37f10bb8bcc6663effa2eab8ee3b93e10975e62b8d7c4a5fe11c93c4bdb9c7ae169081fcb05f174cce79f68f4fb0bfdd67180926618a92e7f0043bccd2e983ed7aafc69524d64c059ad1e73d0fa2c428f420ad4ccb68447db732e16211593ec7611f58a6625ca9f709ce7c988f915b715fec4da3)
(pk 9 30 0x799f72cc49fc2e71688a804b33bb97de63a69fce34fb97461dff62f5ea6dbe498adb347cce447ec55f9699c8a6c696fa7f3ed3a55b71594c270b3e434c9bcb66b9cc2333093a84eff51e60af48a9b19307e333bbcc272bfcce5b5e1293cc1b7d2b330b423c5bee10cf1cb0babcfe4fae5ba4438447498bfae2fea669c3d1ff8e7d7d8f9c129b7c4f78e16835ef99933ed26619edf0b5cc99d38339b42c99bb9f75a1be333a5230ccf9655d691dcb3f53e8faafa111ceb070cc26bdccd2a4ce7cf30657ca9338aa2fbc724ccbc45ccef61a9ddcd4ecd5cba46f0352453e7eaf9f4849e8794c67013e4a6ad6b9e64ebc77974a93d1ef519c27173bd826f1935f87409ceccc04a1ccf2470701e993df44cd1ddc4287b5df28f16784a11352d8858c5df3345df322e71c975b2049343dafcb1cb998694a2e6b7ca3daf7b298017d3b7967d77969f5dc8a2139696c478f91628cff8e25bbc722d7e117ef72c5e2d915c8cc27c62451ec5599159adfff1176fc885e4e34b15fe139fcef73b962fdba5))))))
(br 140
(br 166
(br 127
(pk 8 20 0x951e1994c5b1747af79b70c2779a5c2568a697609bd6f2ed7a69097098eaf552997ceeab9cb30e1ef8e5e147832867855e5f53e1b6e533bfec61af848963df474c3db94dfb858241fb7d2ff8ba94e652c35efac07c3357a442db0c9fddc198160cdbdde2e8cc49a88f61adcac773f6a577b456f9b571cd8e3ae5547d431a4f339dd8e6619cef7ac36bbca47e1a9cd661a8ea5203b97be34ee89f85b71dccb1d4aaf6bcba725f04cfe4ac2c91e518f9a66f58e697b4323d1ca99cb2aef29315d7ed9ad5de613aa13a3fe8de58e9e6f0077d9d23d5ebe195305b6ddde6f279bec75790eeae530cdf708af2afba77bb2b85)
(br 176
(pk 7 20 0x3bbe9aeeb7c7352109d1dd9a9113ab5a7370da170a570ee16f63e9d2915885c6330df0a732cd820b95c4ec2ef25c6b4a95ee5bbd8384e56f8e5c261756cea9cb779dc97397c66dcac4f867edcf0677262251282b6eb9139cff102e698d77fc69b95838553027dd12e3acb7f82e3970a391e59a73cb7a3)
(br 99
(pk 9 29 0x28ce605a3d83966170cfb78a838144cdfc65f9e30d1e14d419b9e61eccab885b6786bd31a7f5d7ece781c3be14fef3d0b3c90f5f7f8a58673cee199bc7a211887b74d44d1e54e8597d3f891881448853573390be2405d8c88240f1517d54261992dfb53b8db68a80e30d8edf1caf54e19e139effe58623c58fb70ad98f20392d0f02c67a2a4a697f063f2c79d72eb268aa1ebe32cd4a66180e879de3c0b0b30f18e4e7b6f4c61af81796380e5a4cb850cc5f5fca7771fbed5794a9dbe3a86605131e98ffc5f73f346218b5f8a963f68a55e3a0f852cc78b1f7c7abd2f9da72cd1ce6eff18e29a61fe399ac6668ba873c39fc6698d7a63a6ab984c73c9cb8a8cd7369a9c29abd3b86df96150f914aa2a638598766309cd8ef13ba457a6303984c5cf2b86ce1f469543e2742c567689185cd9aff199cf5b8cd199dc153fa1eed35745a95d6dc19833fc7e4dc9dbe57f9a5)
(pk 8 32 0x4a1677f53f2dca77bba1f2fc56198bee557bad4ffe3cdde3c693351ec48f0794619a3dbf94cfb3cf01da5d3777a54a64f1b4ab9864b9b9715c72ecd0afbe01d7c5fe585717924407e5334ed03887fcf172ebc89ec2e51d3ecab9ddfe9fc259601de221d9850e4b47ebf4c0ca66fedbabc8cb36fe606a429b7121cb9ee31946f7d95f3701d9a5f0d35e785967d80e616b4a94c35ad3ca0da573d1f64f4dd5e1fc62decdaa30cbecb5793a0bf5e3a7db2c0725bc72ab0c680d7af11e5be6fe0380739647b40a84a2a29cd30e3ce7a6cc5b973793796b0fc94ab372b642a771790494b8c7ef1b5829b92b1819a93b8ebbdfee58d21da757adcde47789b5956bc9a29c7c4ab9586bc34d40eef22783aaeb6fbccde1da1929dc85465cdc343f1ca275ec7eb4af20f73))))
(br 174
(br 127
(pk 9 24 0xcb9849de6611994ce7740aaf616ce59dea48595c245ac51acfe2bbf6350e6f485f2c748bbb0916dd7f8ba05cf922734a6290bbd65c1b7969f251d6da092f6e9be6fa546a3fef36e12bbcb3b5be72a977d3eedd8f8078f7994e166690bbb760934eeb2fae5c5edd29335e0b8cbef2b97ed1d402eda77d0df75b3bea3e19bda54e4f05c6d6aefd95fe6533dca2d39aec57547d432cc9e579d6e827cbe70f5738f63d51f32f6eaa3a57e105c9e09cab115cbcfebef4e77419fb4975ed35a3ad8e696d3f93e5711d2a0a8ad53392bc1faeda5dcc751cb0f9c9139b4b897bd9744169ff99cdb77d03ebda7fc2006e8e57adb95712278bb1fb73bc9f847312c4c2c337d7bcbcb105aed7a5a5dff6285aba36b0d8ae7335e429f0c6a32bb1d5dffcd74f2e3aa9c42e5ae8cefbfcfa6929c2e3a4faccdf279695a2709c3fb08a473afc1c35f31bd74812f8272a562bde7751c13ffafc62534e21ed14abd4f8ac7078fb71597c8e95668ff13e56136e42739d4fe18f68163266ef94e39a93bc06f4ef0f71f2d3b59aaf202ddfdb35e9e65717cb4751e99753eb)
(br 183
(br 145
(pk 9 27 0x56b2e05ba9a638747ca77314eb47355c534b0c9a3e8786415eb5cee8423dd47c1dd6c96e6db9971598ca87a6df9cebcd5d2a6a58c576b45347ff09735b5fe03af5d669a504d3b9cba26312b04c2456c1c6723b0804c9a6b6bcfcd15b74d7de1febcde15ae6d34fb01dd6dba9cc5ce91af1a5d77aa3e9fd9a1981f705baced6382e7ee9c0743cd301d880735b0bbfae967febd0d271cc916b538cbac7abdc7c7ad78e6423d0d2bf9c659a91f1077fba91af2b599e8e408858f9fec727a9a3d42060f2f421bbd2e39c0be9a016e66b97ba738f8e1079515848c7a8f8e623f392af699f5e6f299e3403b9da5da602d4e9110f88c7668071f771548464c450d6b0f9da5c7a7401e27ce72986aaec37d4f5268c7ef697669fb03eeef809a04435ac7cf5b358e71fc2121fbaff15af69620e579e8af39b1f76a9dbf5ad2f432babf6624e53edcad19fd)
(pk 9 26 0x43c68fabc85cc40f0d63e536f833eca70d299bd0fb1f5fb9d22f52581a672171dfcc98139f87f1ab995aa663d795bed2579d5be07830cc977434d758559ae583fa97547d2a63aa9cebdf7bc4fa190fbbc2b30922bad6ef172e5330abbc8ebdbe84dea1fc2720e35923759737975dce7ff66d7ab6179ed1beed7ffd21532ec7c0f1091c34b3d5c2b603fb9936e93d55cb0fbed108d6da6f8d13d2ced6fd0c07f6b3d63ead03c33bb066e95ad6c2a4b2baf7b1f258155ed9b5e4fb1901c82ddfd5ff4039ab4b9dfe9c326af28f77b4bb36e8f974af20255da5ddec7007c4a7ff15bf5fe7357a9ca5de2aa57628aded5db15e2351b372cc9abc8058af10b8cbfdde0f976136bcbf63ebc77d03e3577bc566788cce842fb796f16f82f7a1e84c8e1a12c52ef5ad0849a00ab673edebce716da5c4fdea74fe65cafffeb))
(br 176
(pk 9 34 0xc752bd4d9ac4e57166bb176e775e62737ab40ebc2b85c53a6809b095dc16cd32ebd3e385e57ac7da5df4731f85b2b4f639bb9bd3656938dfa6cdc6ff8aaaa682eba272bfcd36bf15ea5377b0e7375eaa6b0ce84f9ecaaa3efa1fdbf5ed5d7a9f1cbfba52f30bc8e63f30f2d3657107309397537035d8f6f32989c3f4f0aede4dcbbba745d9b9dc0cb31cbaf7da431dcc150c2d6fad5c6eb6f692fdcb29798eb7ced2054ae16c4f291d6fb1dfe25c0f819dc694dd4d5ee99e06d52ad78e193c058977fa7db315e57e705cdff6926f85376d33477bdb96ba33149ca292ba848e3b5e270b69b7f88519e658976cc97ac5edd18e6d0305d0da4bbc16f14dbac769c2cc7b0d6976fbccaf270cc754f7586bd84bb0d36177f8175d7580815017cd3af7f37c157377c562132c17f378a5549dd3607bfd229f1dc5)
(br 99
(br 211
(pk 8 29 0x172e87d4e01f7cde5adabab4efda107fad8f627148fc6acd149d3c5ab9a479d795e96276130a9d0d2c23f5380e24a7a8f86d6f8307ebbdfcdf53b96cd1a805a5c1f15ea5e6215e5884afba6b56abc85e482c7b5d1f138d40f8ffed3ed1e3ed89d04a3ca6ba2bd5cbb361707e3b8f874f44081776dd6694e4b52539e83f63e3d579df0a78e58fce5eff78ed0febdfe079ad8f8f42f21989dab9058f1ed3a3501d363ab7ddeb32e872e4f4ff6bfc0205eda0175e5de48892cd9a6f39c0e76b9dcc96cbbc165dd998484339b825a7a3fa2ee82e526f7f83f87e9b1a81f6680e2935b34ee07fc4df19865f6d384fefb9f780bf790fa935f994ee5ae94bbce84b52ef2ecdc847a57)
(pk 8 32 0x1db752d5abdb35ae5dde15ebca7c0712c971d46a76a55777c12354fdb41ec892b353e0beae05c187dd7a7f2d2470e20b8aecd77f998545dadaf095e9de6e614dc6607fda1af13969ed5e9c0af4e9f25ed3bbbfb665203b4b8f4b35b41712ec309789ce6acd326533e9d4cf27b342407dd1a4d6ef2ec3e6f169278fc4bf69db747caf07c2f243fabb1f15be75e4bd416357d34008feb40f866079aca7efe4165d17937b4bd0c1facc20b53be4587e0c0b81bcc41d4301eef533c7e6a02f7a067a57903fafed0bc85cbab657c3e2b78fa863d6ae4fde402e124b5ec7e87c695ea7f5d10772c4253da06198574168b2cce8afed50db769a8b35866553a533caed2f37096a761ed286d62cc2ecd5790bc866416d2e7703edf03f1731cc6a211f263995d5aa773bbf83f77acd9a3abfd75379b))
(br 203
(pk 7 23 0x53ef6f2416215d98a85b772866d5de6578d3b709dd4ec7d3fae8185e4b48629f00bfde27776aea1f5e819cc42c5af4d95e4af0bbbd7a778fcdfa1b796ae5dbb3795e34bd65c3318e4e2ef987e7a9b2cdd63bebd9a775eb572cc691098b09bfb4839cebafdbb4635d4a61a6f1e9da3f2eacc879cef4ed5)
(br 92
(br 211
(pk 8 25 0x43f46ba53c78bfe51ec63d621458f5496619f0a55766f3b574e8a7ba0c5b7b4171b40f866d5c7d95357e3aa40c9647518761ec23dcd084afba9befe57999f1e0f29d4c5f298e885849e6f9b90f9ca0554a45eaef3cc4c8e2b108eb4b8f40f2bf0a1fcb09ed5d2aaf23a4bed4d89d76536b2bcaff3394bf2713e55766f613d66e4a84d85763d6b23c1e21299deeb3a573cd0fb57334de427cd4a44ee9b15897c5)
(pk 9 29 0x174abada5e8020bd39dbe21cbaaeb69bf966f698593703f7c070192ed2e7717e53c8f389e76f3ecce7bb0044bf58a44a7ce5a6ec32ae9f3b89732675cd98603e69ab9bfde25d3ecd1b3f113f0dd1664ff8f384b9ae6cae296695e6d5794fa6f1491e52da2d81fe3cc5fe9b94d2ac212cdaf2b456f6bcdbca44a6347c3fdd07e0cba4deb4e95e7a290fdab94c0ddfc7482d7b612beb44bd796973b89b94d7b4b9db4e06771ef8976ec66a9eb3be6caf5dbc5a5cee9b357a730831ea6ed63351e9b1ebbd2a1352de25548d15f4e9f1d16e778bad36d5c330fc4f9529b095edf1abb3794e74baf1d2e03fd7ada7514adadf5d8f4340f9dffc326af2bb6ae3d0d75a45e207c33669dd76b452af1d4db576b05dccf0087f42dbe16ebc3f9b95c1d6faec3f2fccbaf05b536974a8a736060f73))
(pk 8 31 0xe57992d0f3ed2ac363af6eb5db7c757981a5494debd3d58db4f5efe09e5b36bd436974d92a34ef771adcbc7c6f359e8c51655dfe49af5d65f996950d1d6d4e216697c1f1c5f99c336ae5f3ecd7ca36fdbcb0325a91ade62b10b6e8f2923b1f1e8186a7c7ba035a431d4c42a14781b1f6f28783c3bdcb5ebc537b702b6d6691e75b50ab4961df6daf4da3f946bc256d3aea7c703ca612d4ad257cdcae0af37179)))))))
(br 180
(pk 6 18 0x1e67325b4fcbe3b15b769866a72dc43f0bb58a02238931985a4d2cc26e7296dd0f47e1af1ef5cf138c62efc74dbc70833c330cfc4d3096b1644130b7a97e26ce6fb22db84d745a64c5ff)
(br 160
(br 186
(pk 7 22 0xe5132dd7c07539bcd351afc64c33284bcfe6fe732f574e72239c231c64bf01c565f23b6e84bdb4dca1948427b71871739aae667c3cdfff245895e31cbc7a12ffd72aa8e73f3e9398644eeef5ef69de72edd7abd8c96e5f73c7343d22a103c2bff1d7ee91a5e2fa1a57b5edc4e2ae914b3fe7f3a4bdfa332f69cc261390997cd6a13fd3fb9ec3778ca45b7a32d)
(pk 9 36 0x245b73e8c9e1dd0a681f031d3dfda0cfc43296c5ffc70c9a57ac57f93fdf1738662c57fb95be5b84c2672463f986aa4d0ba5f9178e1bf1c96c0743c696ffec7d310d2fbbced45fcd8abd911348b98f9e652fc07e31ed5d81bc49f991346524cbef3f0cc38a4b6bd91188caa68d2dffd97e8ee3186a6ecc16af645f55727e2628cc879af5ccc60ff849c456472051518cfda976aa696d2d13b17297c48b98b6e8e7e7ae44896af426978655dfe4881cbfa130cad4880ef30ba92d9576db1190cdfee7829bd12e6dfc44b2d2ae8ae1bfdda779fc177bdda3262fe65e2a1e10c839f8b4c53f94742bda7076f78652d91c5a6dd575e3b6e467ee347f135b37ecc36cc077f95723b6dca5f53d097e0238de7af70ce6a76df9c728bd0b6babb037ef0e1b6d0f9178bb4c5bed995727e6901dce8fe269cf4fe01d3395b751c2c31cfdb778bbce78b58a9fcabaf4c50b39))
(pk 9 33 0x48efbfcb4df1e9495705cdf277541de2bd37c4a7f42c69fab91bfa8f3428cfb1591ccb9115d0b2aeff19c27f66c48e1010494ce7805fb699969ff3824c227b728c9a1a59ad36fc5d8a0064ebd91d3f843462d62b059b2384567d8ce5fbf6dba84cdff0b44ccb8c7a3f8554aa7685a73ce4670802cb08f0f16af1cca611362947862447e30e5e545602c4d739f6090ea02f437312de62438d189a038e780974c801a7568caba9b484d9679347f29d27864b655dd640b6c967d947a673e7a12a81ffe8e43d556f819cd0f2bfccfb24cd64b3ea9de656c96ad0b6ef5ca39f707a3166de2cce78cb154202092b047fb46f30d03cca37f3c883d0605c0b9dc233185f566f3308ccfb3793c56e709c5c2cd1c61d515d36bb6fa6e8b32e55c0cf0e2e56bcdacb279a2d098974384aae34ff51173d61edc3adbb8e3c35a8f0a8582135b40f92d8f4ab867fe3e987e6499acfb1d7fb6f42911357b3ac9d8a19a2eaaa58876dd12334496b15d2b918c632def0b4a3fb0b30fedc6bee5)))))
(br 160
(br 119
(pk 7 21 0x33d24dfca18b9cf2d2312eeb9dc4fc650b595b0a140f1922e9329ae67313f63f09238182fd02e9bd46bd0849acbe0ad3898848b46919c5fdb03fa34d885019d2af1389c52cbf42db16ab6b9f92848e50c5d25f2775f8a14b20b0cc0feae7e493067af1d5a8b89cfa259de31173abf7ab2c74a3c3c5782968ca78331ce74df4f7977a81a2abe9fd25b6472fe87b8ea88f3f)
(br 175
(br 174
(br 121
(pk 7 32 0x157e8ea3f90207c3d6263abcb0d75da063d954e8979fb9e45a62b247e4dfc62a776db4abe4d667381db36dc5fd7252bf9401ebc62bbf5b737f2cc4c5b644b4faa316b5ef442dae5ad3390b5b7205a6369f4e4684175e3d9dc575db91f7cc072393faad7728ea2cba9f171ddf40d49e606616b29fe8e80c75f52a4b666ce8dce2b1297f5cc37a5333)
(pk 9 30 0x913a737a92d16368ae2d01cb30995b3794b8adda6b2da3a3f278f45790636bccd6c7c4a7db5538fd724fad3cc3f5d1f2ccb971028b7d1cd4e3fa19daad1a22fcc740c95ca1350ddaa417966c703e4f728b5438b8ed2b6a99eaf22ddf1ae5a7739a2eb68bca4e57a4cc999e39ad541cf6bb88e3c74cdb709f663e4dae6b06286b7e8e75e4ba01c4a9d8e4fcd363ef9da5e7b490ab7c0f80e639af6be61cfead55a4732d4239f293eda37c7ebd1f260fd4b95b07ede3ac2278b8015f25b7c26bd158e4c362d743df24cd964f048c777738eb7df2d7aa2155684b7c073e442a4d6180ad49ff436874869c23832f416398b3776baa8bcd6b6af5da5a1b46106e7910980feb5cc5a6d9ada798eac745c571c80e01f7c5a45df55e45a99de85705cbcf60fc9f93f5ea66b5aacb0b6da2f6ccfa2d550fc25896ddfa3af))
(br 114
(pk 8 27 0x16a91176d4e796ec516815398565f918a9fb194cea6872df76aea9d3316a8f0924a9a657f0b58e45404edd9933e7af16ab5ea6b23b6cbfa33cbe13718e4752465cec53b766f9d724f285ec406f33cc91271d6ae1fb7999be882d1739a9d0fd684ed6c99f69155a8e541d0b195f8751caf2d2d77d2873396bb95b325e91235e7d937a45c5a92c2ed4885bcea331125b46fb1dcc03a4574eed98daed62af465a681ccc37962c709c24a7d195a8b4249e4ae7629deb5ca69af33b9f6b75d7237988ce2d317b5ae37fdf22ad7bd35c06bebd76ccc63e618c1928040f8b56a4f76b7c07fd8a5cadbcdcbb64ccc425270d79844b22d984b14bee704ae4cb94df2de9c3)
(br 108
(pk 7 20 0x1b79f9cd3faf1cedadf0cce9ba39c5de794e1861735eb9d8394a470c2de99870b1a49f8b6d445ed48f917196cd0b329daad31cee6b6fbcc5a276f1238685a9c0ac930d22349da59797c987d2c530bb93f85a495ea45ea72fea9862f0af6e6fe99cf2dd5af90cb2426ed1689)
(br 204
(br 76
(pk 0 0 0x0)
(br 134
(pk 7 18 0xc1638667ddab22bd39b14c34a48b4c72e4b6975622fb587522621f884d6dfb2d57f25b265a90bb48a13c5e449103875887b6b3b45d4dfcb576e9b7cc995e464cc43132602c17ee839fb01a7125b35ad57a2133851fdcea3)
(pk 9 32 0x333c257f5cae818bc27a6b2697504d516bb5bebd1884bd4b717b7f11f455e7a9f08e339ba70b154ea9a212fcca6181cedfd85b0f17e3f9cf1170f4bc63725baeb0a895663106ed17f87e11286715bc5a0bff70b6c4d43c668c064fb4ba8a19e67856fd5d28bf99eb0f459bc5f3daf7088a5a52798371d522e2f95f17557691712db279acde53e661622d575c307bc245f15f42574a35b9cf28fb47981af4d1f7698cc70c25e145dbd0f1dcccf2bfce8c13dae932678c3e67b5750175a325bc30f39e5392f14c2de2ed4d31ada73c371d52ab0d0f2d1be4fea8dda4e252e5216dea4f031943c5a6565a3fc8b9c62c7fdb82fe65db846362ba87a2e7216e3939af491228cabcaf7f1c3d499e1cedc2616d82dfc2339cf15ddad98b4c23273de79cf0c91477ec48e1629ccbf1eb8d1fc72fdc3c9e0238c0b84d4b659bb57ae535f8f54d6c8be9915324adf37d74d3fafc7169ad9c823fbf78e454c99555b0fc225b629dd4e87bf1c64ca1234cf26fc700aa6c5c670d7494818cb8cb7194945abf30b7e8db7b5)))
(br 92
(pk 6 29 0x48848b5b1eb57c3dd0cdfc7716dfb168d2628cf8ab14269909c273dc68fe31998c467e5d25386611329f9c47d0f24eb872f0b)
(pk 9 40 0x467bcf57866f3359266d2999b47b6ea3498dda48b15071da4c8486b6be16df8e12038c8712ffa6c52ebbe1ba4bad8e709d24579e1c55a055ea73dfb2fc7799b8cb40bfa7109bfb621d1f4babd4bf84e7a51f79e5d6cb71692fd1f17b8639ccc8e0396e73dfb397017545e1a66a0e321c40a97fc24226673258c72f25fb6f85c62179e5b804e7a480ec1dfb59347f1311f001562c563ea9ad363b4b8485bc35d12e2b8bc63dadf3bac9af5247384b7109cf7ec07d991534ec9b07f90ca4c0650df70abc9861d644c3ba77452fc330ebe95e0c9c27c16d84e06424cfb4c3df099a28f41c4919982d9dcc66b32bafa6d1a5f21b4e4af5fe139e4f290df307afda51f6cc049e0bfccf0d82a76298c5e23fa618dda814b65b8847245df528f949bc744e4f39919f86ed16c89cf24f8c3232622997337c8b469db873009ad9cf5d168ee194bb7a40ce11934540f81be8bce62d9102afd84ce7a3f8e6838be73c4807c99e9bf1c045aed2ddfb297d61ba424e7b7d76d422e7269773c212c31ce2a61b553bb4e7a6725282662324889a315847266db2fd7ccb096dd8634b7d2f38fa94c749878e6c30b5897f19d25bedb1c933db84ad49e1cba9c65f5226205eb8245febb6f0b))))))
(br 105
(br 99
(pk 7 16 0xbda38cba72dcf94ae304c3c53af8c51dbe5a099225b51964248d52acfc2fdb8f32b0b4af789789899b2d7c4168e4cd14f3ad491086227ae23a67543698b4db76ccad39492587853cebcbcafdb85ea5ab9aceff16e719705c35aba2d51f3a916744e6dc7e5794a7851d7fedad8af4fada1)
(br 115
(pk 7 22 0xbe1cfcebc4226416b51393d78cb15be40d098ccc99a39e627d7ab651a66d6c3239d0b9cc63a015f999895e8edf0cf8ac7266b4864335e8a885fb23958c51318ccd2617e6fccc4733426249eead5c32e58b0f22fa4528ac7262539a5e5d7b4ff8d0f27efd89a4715fe24fcac4292324fd7ee72fbf6153371d517d864745)
(br 103
(pk 7 21 0xe362b0d38f6e37ec27cf2af3b6648e19e7b9e5ac92ab19c7f22878f5c217cb098cc8a72d178cc09cb433ad3171d18af0b8af3e7966475ebc6eb9da5cbda71c6a5cbc2d633d6c3f552ab1ca35bb9826fedf24997ea32389c15ced7d317cab844abbdf0855429bea76217c2fce499bebad3d71bf434671fc8df5f59305139261aaa8f33)
(br 83
(pk 8 25 0x57abc28bc53d796ae433699ad898575a57af867cc5f9987e399ca5a99ab5e6409e82d055f19a31a44905a3fd8725789f38cbc3c99ae5a6b57297e1f8afa300bccbc7a878d28e28d3332d8397f5edbb9c932f87e408f4694fd0fe31ce5f02ccebc692105fcb58647495aa44adb6f5e322fccc4240e10da2f9cd853c49b0aecbfb97977191c24b4882c9a1b484269795f0f8161e1f8ac81aa788d)
(br 197
(pk 7 26 0x52e15226331738eaad028a5cdb742d4a99b4d49af6faf42dc30b5ad80f96625cd6c64d868ab574f8eaa368ead342dadaf2d2e35dd95e58e61a8f85f4e56b4d21510703fd7925b798dad5d16579eaecc77385a750b5ad85cb691f8dbaab0c79eee5b5ebb4cc3f1e8d)
(pk 9 34 0xbb01539ae0b96ab4c14f114ba3ebd70598a4d3dc8a72d17e29724f32f54192ffc998f8b4c72cd7a7e4fbfaa94f5a4fba185738fa2bc4cbaee6648d4d0094f5a35bbbc55e5b72ae15425ce1966bd13f0425ae1d45b740adfcc31539d29aee3255ebc522725d920b69f7cefe774881f7397d7a05c509f33080e6b6326777398e9278dc9b43a8fc61aac5455ae5e628bd25ce4fc4928e5b3632b424c386a12392b6ed72442b66a3625ab5c2da7254973da67880b80d38d32f0bebc8c9dd0034f7a5d5998c4fed62ab96f80af37ed724adf368df7ec048ee519cd6ce7b6e243dad5fb632eb1efe1d5be6331f0c6fd33cc73b97f8a48b179ca30eaee5a7ecc75cc8c2be22c8973b37398c640b4219d75ab045f5093fbd01de2a7ba8a81fe48c320ec4ba0db758a5f16d2ccebc63e8abb279ae3d8b3771d5a6bc4b9a707b166ee5aaf262170af374b58ebcf3d4e5e5c8fcafd309371a7e87b6ed3098c733af2bfc469368d))))))
(br 189
(br 70
(pk 6 15 0x1beba4ad2e72b0bb923f2a70cdabf6ae43322ba48e55c5ba52f795ac6b39978de2d858d23b48ad6d343ff62d524d63384b539a519d0b26d386aa6f4cc69f330cfdb7ebcd6998d)
(pk 9 29 0x1b7bd17f5d91409f2edd3317f622b7db844a93367ae2b754962fedd54251ed8ac961287b6eaa13fa5d8bbc2d687b8c82df554e8395df092cbf926bd42a3f15b1af954bc97aba1cf6b7837edd331d76ddaaaf48afb0f97bbe1eafefab95390abb58a5aa4c5cd3793618bfe56fa666384937ca1ed717fb751aa92c5687fcc07fe6a369fd2662b627b743d48729137f739e6732dcc3247399a2a49b5776a5073c76a6145c9323a663a421d1a25859bd544bf22dc8eed096b30af5f386611ce9e8c2ce2edfff22ad3259bc0773a9d238a2d5d294b4259aebc53b5e12fde61d4a2f0915877e5ab9bc36840fe84268b9cd48aa256a16a5e504ad4b5aa3901d78ee37382529877cdee537f3eb8d238612fcf143265a1a12cbd8ac379b58394a26256f98adfb5738d26f0d7d9994cfd7cfa0efd638c7521d2969b14d6bd6092a2be2bb229f3d21790a7e45f946f29359f3cb5e6d8855ed713188e5fe322f5a9da5865f8d26b62b4d1c12f9aa8798a0fe85da2b4fc6f63be417358f46fe574a2e45db9e24cebd7645497485ffac72fc9997f5b586fa4cd8e64b5e53a6a874660fcd6df1f26e617e2e18b))
(br 196
(pk 9 26 0x36efa50b7926e504c5dc65b70ce5d33e7cc32e8467fd8966622976de09df42dfb23bea2af3d737dcad345f075522e6dfeb8c6589943332868c6dd97d706ddba4d555b29d3de6bf396444fbc719d74de56c456b6f9552232a49609997426bd68848e7c9d285e717244dffe849a78ed1947330e55fbc992d8699a8de5d535eaf9109adf76e729ae72c8d504e2e6fe50ccc452d01ffd1335cb522f9db8dff0d8850175c5c8a77cd66f968bf130af360bff9413a1029c92bf65573cf1c3718260ba637cb57ad3a30772d76bcc36b9857ece788a05badfa304b7f2571b4c13862aebd1c8b425be72e2cfd3c48b4dbe14dfc654fde60e6164426df79a6d34605c371fd37caa2ad19d19dea211ae84bf0af95c897fcdf9f8026fe72f3330e2abe0e5234250eb9f7e5553f0d26fe50e57ac330f7c494234a79429984a7e4a91698d2e9553a7ecde35d78c49edbaf7e986695556cc35f18e79a86adba76a51a417001d3734fded3e24cc1756aadd974ca2e4cc7514273c77cf62bdcc6522b70ce1850e8c7130eccd17c58b)
(pk 8 24 0x1460ffe5334b1664e8b6d95d78cb5aa69b58f6e93a5fcf955c31b47ded798b4d6dba1284963956a2d0f23b070fc82c5aaa5f1318aab8cbfb6d43ae23b8d864af950b5ca5f7ced74a8d4207eec43f4200bb90a87e5287aaa8cbe32e8aad9dadf29724d5a276ba1ef95d975ddbc1c8cb3232c51f2715d8d65a09a28e799fe456eb4be007b7e8cb2457eaa7e6cc724b0f0c7b5bfc69e0b4e43d2fa2a2c642fe8a8789d28577338eda116f2ee345d0aa39c6be2fecb539e4c7e0c8e5da3c7178ce7ad85c7b17c65dc5feda1cd930551f985f61bb45a775a829bfada879ad0afa86b26dd87b3cbd1d51754e73619eb69751cbfc5e1716ada3da8d55881f6fe1))))))
(br 166
(br 125
(pk 9 30 0x12c530a7f46b97a660c284a3d5356c3f1a4de270354d8277094faf4ad9bc5e277987ef58b9de2553db807af8625a915898fb3a2e54d7b7971d5392c05bd4a4c4ca059f39e5b9388e4bf5545407c5ca9adbf9edd44cdbed826a56a01e262586f515bacc662e31d3381d4a8aa86133665ff51722af3db61c522f3538e60c4ede7bc8b929e4e7815967ddb8faa65602c060adb9f40cf5433787ec4ba40b6c7a03e8603f7915d52afa9dea48b8c6940614efd616b3e098a9d1e5728ba86457adea2115b6f338f00dd6c44d669d7c62119c561323f6e52e3cb75191cd182609a9950dfef0844d06ff3a6fd0d766fb751c929f5cca5d76ff3582ea18ccdc2696ad72a0c97b2e1347e1cdc895c7fcc0dab5f3955531be92ac73be87171549abb79bea6eb90fd2a8bb125443ea5d1913f5e137c6f50c4e77a6ec70d78c5aec1eb586fa93309eea1dad07ed5cb35dc5cbb779a4521a8b8cb97b52fbebb359431d194750d7ab0db6133794e6e39a6fde13427e72a2953bbd768a98d744ce3d294cde77eb07adcfa9c2d9d4a817adea2b6daec3ade37a98d2b909bccd47306727479d061d45c4ef322eae1e5)
(br 118
(pk 9 34 0x24435cd759575eb7dfb2919c0f80b4cd4e4a98ecb03ebb3594b0753bad2a55da61496cd3ec6519d3371b10a67c99af98c734ab8d15556589a261ce4578e87afe4ce1601b173c02ec7c36a55052fe73c09de6cb09b6ee3228d206c49ff41c73465a9135e7849dd0bc305f739f17f332953bcf75a5586b70df77a6c05af57e7dfb310bdef4ab6e02e7d9a0615863177f4cdcf2474c0bd7b31f58819ac69bf6732f84855e3b0c4d2fdc66fe26215a9cf42cb7454ac614a98c5f73dfef3d9a8ab7d19e62ef2b56e16dcce4a739bcca718e7327afd519db76f9e78317c845f658ac7252eb4ccc4f21f648b2ea8e7b11cb076ddc63c9938c69051a95e0695205c7f4629e42ce440ccc4d1d61266964a8e5ac6db095eedfa0a697b16196e2142d7f22a954db8c9f096189af8736b422bc77cf80c06c3fb9115f64f4c29238625b181529a2be449ed3148c6e64ffb1fcdfcab1504beb9e7d34b11cb8f10bb322b0b2a80dcc9ed5d6b9a34d9ac7ac4fd547f055b954bd8fe4a68affaa51515885d679019941ae6bbdd68fee309b4c42b50301a6d6aef7592d5ac30f055f2be84ab338f)
(br 167
(pk 9 33 0x1cd4fda2b89c74a61df6717615a8bbdaa194b2e32fb72d5cf23d159986385cb5af4dcea1f539893fdb332bf0a84f9a31c9f99d502e059337d07c9bbb95ea5c4ce6fbe02e659d57b987425cddda63336dca613c11ccc74f099ecc60f338f313ee6e39e682a1f6098e7a05ced03e4f215af1e9dc69e2df3ba1f458f5820a1a7b29ee5741d2fc7b99884a6dbb958514398fd77170f4b3056fb0a8b30b8848a8b5da8435cbab9a84e7299618d53dbcf3ed1edb9142ea8bd794fa8294a0384acceecd6f8b348f691707c522599af9cf3b4bf4e7dc26fb9b18170d6c2e63b2f202ca5747695d65e4eacdaf39ee518ca5ca8ab5322bc6a9b2798b35f6863a6331d8253bd7b4ee2675e366af1ec579ba85e3f4c72669b83fe512febcf5d996a1613a4cf05720fd374f3195ea732773349fea1713d85f4ed3b6a0fcf4e5098cdd0c77753abe2e2bd3331c766fbe18a856acd25b6e5f92877954e3f3b9ad4ca842bda6b6aeb917ce8ef173575ca2e0f824e6359b9769463a6f7ccd73ca1322514c28eafc1e4fe324f0d5cc32c760ae8e7da19b50b75a8519aa31ca4c63a8efda45609cf5d7ef343983e63b7d826376a3c154213a93f75f17eb)
(br 174
(br 134
(pk 9 22 0x17bd35dcc02e9c47ce5f13977ce5b52f65f8ed7bed7c0a92aba2632fea05ee4bdb5eb9e24e522f99ee9dcaf9b81da691ef2bcf43f8b43ed335ad44e743afb1eb5f1709d480c8bef6cef65db9e59f1ae73aa9632c6b12db75fa8b37bacbe262fce9092a03e57d13b072717ed0b19d224b3ea5597b72546cebf5c74a4d355e4e0ecff975392e843a0cbef6ccfb5d9fe547f60e5f228863c2fe55d6640a7bc17a9afd9a6abb9a545ef1768972fc1aecced27317b2f2fd96e073eb951e3b170b7133201ed41abbf836ae3a2ff6a7d7a32454add4a35a2e7311f7d5aae84885e7bf6eb17f5da68f6dcac25ef2467c2f7880b03848facb25096ccef03840fd4b00f54abf68abde96c77a1faf2586ae51722aec120fbd469350cb69a7f6eabe78a5bcf16dfac1d6077df29d2e9549c1b1)
(br 127
(pk 8 22 0x1be45afd744e1cb98cd781e5d1e72af5b03ebc97572b5d2e57ad71f7d00f4f7aad12a7a19fda9c7517ad40f771dc77ed638c2332abd69ad54e6913c7aa1af6dbb08ebe8daa67b79538c713d6eae1aaea2dabbea3c6943e8a7998e1cb7ed4b750dead739a9c8a4a03af7de18edd54bf1c97d4318fca0e7ebcf9534bb793d482d986c7c13abcea659577329547ef58544bde2925ed0f54c4a7403b1c8f1d2994b7e9cbdb5eb)
(br 176
(pk 7 17 0x187c654b712edf5c93703a72e47be613dd0ae3a53035f8b7451e72a4aeb96f1625b4aa7c737aaebcc575c8c9d78e6b750c2163914bcf3d337c5295ae35dcaab66256ddaedf228aee984d34a8cf53fd85ed7b998ecd4fe53d61372f1304ee49e3aba0f)
(br 197
(pk 9 26 0x1b7ef03552bc8f134dc0cf7bc274f6699a6a57d6f2826340b977bce86b130ce750f1cba85b72589a55ad467f9e35abd7c02ad62f5791a92db76132de78fb3b2a6dc8ba1afc4257aaab47a4f3ed3e5782abd85ead5f83975f9dd7075030bc96e269fc175685d4755e54cbd35a83bb496c35e9abcf7a51e792d7849c80cdba54750b2dcbe5796fca1781cd33948f7a92a942c277edd2a5f6594db75b372e36e2575e28cf4a97ca68596e5e3a2981d23fb0a74c527209934bdbd8d4131a1ed6a7f37f0bab1f01db75b668e9b970bcf585311f1327bd4c7f5d5a6e5c3905d691f6aa673113a450f479285d54219ce83c04ebf5ca4246b798bd89b0c1b7c56fb424d36dff6479a9a7d6953ed891f2207a165336e12071c958a5747d922732acd0c5023897aba47d0b09d29b7af36e0c4b079861e4589cafbd8a4741a1e3107c791e06bda5586a8077b2112a3519cfb2ae72af030e61e52aa8f5f0181e1c4175d4aa33d9a4a175372e15e0e5f47a98bd87b5e2650e84775cbd01dd7980c84959b9361e9aabd74c735bb45fde26e5e5a4960f3f62595530ffd)
(pk 8 22 0x71e9f4ff7bf65d6d9a9bb7ebc93c5989189cb8a60903b0f66291c44b12d48f44256788f53f4cf21f27e842b65af7ae166ed9f03e9b8da4b6fb35844ebebb221324449fb65b0c72e5f2ccaba7f2fc0b984172ccbf233e09bdae5be06d77f9fd9bb5be4b0bdda3a4e24fd737d3ec57207aa778b50391f859defab9016ed2909b7cdfd35b80dde34af6f11acda6ae77943bfea1722df788aa53af69f69f4e5cb72f8bfe509a71de07eb)))))
(pk 8 32 0xb26662a2b4ccfaedda352580c1eeb4dcc74248ca80f269430b2857cd6530bc06c333ca7d126b815257e8eb369fcef02e65d63542e6622e072935d38653304f2da96a12723eea93602ea79ba6c125e0363a7f73768947b170bed48aa922aed2965c4bb32d4c294e77472cfbf61d52aec7205e848aa910ad4fddd3265b662b8e50b6989afdb0d4e135e48da8682e17913f5bf574a4b303eed2d5762e22ae68b81f2f06d6392e2bd86a11c92ae81f0d56a2ee6ed35ef22cc6d9bef2545ffa8f07974732dd1501cb366a9ccb85b4fe25db376a5eb2723cf5c2b5108e58384f0f8697ebd9541edb9498dd6538784e25a7b9)))))
(br 174
(br 127
(pk 7 24 0x7337bb58465a6125de703c055a6917bc61b577a5434eb054de4e778edec2f49cd6e4c2537777615ead5de41691134fb08570bbdffb713b5ce75d5ead44e332a299f6be6b9d30d08a6de13926aeacb17e65b0b6ff236f85895d4aebc5f16ba62b19c5aa0e8a77c2c7a32dba54bca46dc2e95251a57a772988479d7dd6ae5f43ea18662703c5e228ac334589cadf7fd)
(br 176
(pk 7 28 0xb272af148a7e1989406d785a65783ee9140f80bd4dfdb4d5ec9fae892e8840f8ea5987ebb03ca4971cb86dba779f81ec1c0da576452fd22efe3a8e5cf34a4fc496ead6996602ff5eb7cbb7230b9bbfb5cbf22ae400ae4bcda1af08901a91d4b32ddfedf10af52d8eef1e7025e25f8a1cdcffb7fae9ddf4ba0f2cd7a5aeb)
(br 183
(pk 9 24 0x22eb8e8cb5f519f684a67d25e143db70bd265b57e17aeb2e77914d43bd7ca9724e4ab9cc48150c7a2f1ec9f766f9755b7d0786608bf58f905f790a8d4a5c13078e8f6dfd5c73bd0f465cfd939ac0fb157adf739ca6dcb1f04c86bc6b4f03d22b51aeb5739ef89aba28e831defdbc46aa182e54de7af1e8df35079cec2f137fb47a87884beff25fa275d8a30bb9c4845b92ccb9ed770d40617732c99430b2543cefd7611dbde64c3377f7f93f699a8d30baf1c05a7e4b121abbdcc4b0cf7c5bca86581677e14a84a83c88d77676b4ce6dfe7bb5a5c8256a774fedf489a81392c2e9fa1e5f3504bba5522dfba7ecea2bff7da5af89a63c42ffb2519315d727efb5225e3ec6fe1b537e1e5a487ab6498f5fb22a839bea0e38891507afb91a617620356caaf7bc9a1eb7dce3aedeb)
(pk 9 24 0x2e95cb97b6ddae4b652ad738326fbc751aedc6a771797c8ef36b988fb2fd3df2a1006e878e17dd0650c87989bddf75059de9baef384ed7359bd961eae8498bb56d179acbf843513ff1cefde41c4bc8ea161a3af26eef2bcd1feb1495f75ce62a3178befb9513717af5d678f6a989c2f3a825bb375eadad997c7c9a56bcdf260cf10fc86a0d422061e0f0429fdcf745e5319312e5d2ba5403f2ae70325b7efc56d2da7985cedf139d665ade96a752da572d74b93716020922e9895daf1ba3e26f0adcef5d0ef6ab685d747c0e1e51b5cbbe66a3b6d496dce34bf636b4baf54cf092bd49df74b4a6e9f1cc52a4f78ef9de26f7529742e3d2b4187e0ff4b80fbb86b7a778c9a916eaf05c7c9abc9663577f35cd86bbe0d7bf9c48f3b13b477ba2436817ba21f10a40af8af69fc0f1da8f5e2ae41cd5e863a817ba7973d2be6eef2f73fab9))))
(br 186
(pk 9 28 0xedaf6faf5fb0d588abf386b4ba6cee39fb47ad2e350d4be170b30bdd0ccb49bb185a7710bb4a66fe00e98669fb156a0f013bb985a74653238b40f66b98669fd8a265e12b9f49a613fec0574d6b69868ca601b5a3a2dae7ec665e1a349bc0f16856d1c5aff0d452d6b49e01b5a85b7279df1447e931992d50f76b9cbea4ba56d1bfcc264dfc02699b4ffbc734d8dce19a2c0f6b9d035599bfb15ec0f2f89d3fa162fe68c66e76a7f17e8ffc739b02e6433b7335a695d2258c97813730bfe4ee1aff8df4614d02abd9b79f8085a5d5f1988e212f97f7e38d2055fb79732dae532581e73d5e4b6a178730151b7d7c737717cf6621cd7ffc645a2390f6faf1de653adaf2bd462116ab6f619e1fa5095fb7298a6be4f1d15ecdff2517ba433f94fe1387ad93bbb0a95f7ab692c690ccc6e9c317)
(br 78
(pk 0 0 0x0)
(br 90
(pk 8 27 0x129dd5703cb48be0cf3f6c25313a1e2be3287cde2ff6bfd739e774c4022174e1372e07a5487bceb44e4b24d3693ede2ff269be4bd61df099433157a30b50f85984c9f5bf837cc5de359fabdfb2cc670867f5fe858332d0673f93fe3509753f1296bbc5efdbb5cc2d0f18bfa6b6eae3c235b4b0b41e35798945ac13176b37f6e704bfbf2012fd094226c2f4c6fa589d0ba33eeb859a8f08d50f21ea619aedfe6143d5edf7994dd256cde74c5b75337f622ba4b7e894c84fcb5baa6f0833759fdaea103cfdb145a7d4afc75a8326ff846bd20bacff2ae735d0f8584ee97edbaa2c9ff1b9c340f4fe85996b6446995eee4b799f6cd7fdd1b44b150d03dce29c2c332937f38f7c02bf)
(pk 8 30 0x71879fc6026125ff923a7fb2d61f1dbfb7322efda87f215ae4df76ff9695abf11719b5c5aebf1a5409fbeb434c9eb62e6b2fcfb2ade516bb22978f5e630317a332d247c413bf1e2fd69b22fd222ffe1027788cf0996ff3382db578bb4194d60bf65d6cb5ff3b4b6e73a102e00f7bf1cb362bf6e916a83a7f7f94994a2b4bf2da33cd3727a861f8f4c9b78bb8ddac56f92922a3ef11fcc939e61987abe50c9fe8e3959b0b7c4ba0eb6abe59e98f3fa6fda9a8d645c646719805b7718d536fac63bd36c17897cc6338b0660c28cb45e9b9ad7af14d939be6597f32fa53136bc19ad5467d4b16b8d884e0ceef586fbac67170362ba4c645c5b5e3551aff0b9c573f))))))))))
(br 140
(br 151
(br 96
(pk 5 9 0x18629198fbe56107dd6bdb7c1ab373769ca53541ffd1d)
(br 160
(pk 9 31 0xa739cfc0f8156ca6371e11a4023a8b401472cce7b14670d32cd2ae52df01dced9a16a21bd489ff2bdcf72daf3df34e563bb4e5924966b06e8bbca69394a22dafdf3bc5b8fbee1984168e633efd7a2e35e97e53781e3a1d57a498cde3432055a5dda5f69bb95e3f0ee3e2bf7e1e63e3aed6f81e691bdee2def1efca87bb5be078d2ef1d6386b16c0f866d2e63b575dbdc363afdb08df24eecd63e56c690d77ef2289684dbee3158ce1a47e03b6677add24dedb8cb0cbff4c277fd169cabe6fedce547491da701b5bb0f7cd2fdefda1e56c6475498555e16dd0d3a5d0f2ae631b44b804a4e449daefef76dcabb65518a2de3291099ac2d97d48a7058a6295d54f3217dabb951f5bc5f6b0cce67695c5abb1a575ef8676b6f726197db32aedf39aaab5c6fa1219a216e64e709fb19629efdfd4e7477618e58aa70cea4f7db92a55c4c691de5a1)
(pk 9 26 0xb916d2ce7c1337467ded26f3e57092ae33b0a97cc2b70a68d5da34dd0e21693f467505b8ecfd1f793f8245bbbc5aed9fa385b6e3be7d72dbbf63516b8dda9fdceeecd3dc5739e735d4ddded30485346462999fa33178ca448997597efda2ee376bbb3404191255d41d0b0d74d28ba85b34733bbbe7c774ae70991284ad1730e3e3394833ee07d156972d1990b51a7c858699f78f69ceabbbf94659cfc65cedfac7d5ec1739ac4948650b295b8c3df7b3b4049f9b25284a62d73a162b4f8f4240f2e9d198f725d19dd1fcbf03dc6db92bcc026a1dcd24b17a2239ef44a23a5a5f8d4008ca2e8baebc328d5e384c1b8b94b6fca3bcad36df1d443d72c1318ce39c22f8afbe2ce880eb73cf73dcecd1925728f335a6db281e4d9dc23d0d3dde63d5d5395a347794eb19c7ca4661cc1385bea773d1f6c9)))
(br 161
(br 166
(pk 9 28 0x87b4dfb25988758e223fc46e8d2029b28b613db7a07c08ffe08e477051a5dc7ce59b8eeba9b8af0bfe6332ef01a865ce3d7787f1325bc4c743c570a21e15cb543abb7fc02bda9e31ce81465e259b7b65089ff75835ee62f63d746619ac70a12e373d19fe32c79fe31e635eb3574bf54afa0e7fb9e7f97e6f2fa83f29cb8253b357aef5d322b66f19b6cff6f989bc3339ecd5b9578c0b7da7692f8ebbfb662bbf1cb77781f39e19a53b449da3ffb5a5c0ea0e9fc0c75a63cb6dc63212630cc19adcfd803f6856ca120632ee6fe08c6e8886f21476a818c96f46a4390cb736fb6e1c89856089c734dcb71c848f2c15d61f295e22c2bd867ee7795c6d568ebdd843619cd5caed09a75d97b8fa1f2bffc3bd7b5fea87d8f94db62b279eb3f8b62bd7ec70279566578f5da12e3dbd4fe2b319387a2b0f55f1e0dab60d8d06fccfdadd4879ba294b02d18c4657ae51a42db358704ed14893909ea78c5dca8e84d7d6d371a72e08e5ee7ed48ad846717)
(br 86
(pk 6 20 0x6f3a0d8b84e13b7a9291103568b61d5cc8bdec1792b0994245f0ff936ad9866914387ce50d1b65625f15588bf179b812c4c731a6e2b89f1e61c5ceebd42c9463111a574c8b53f)
(br 115
(pk 7 32 0x1109825ff00b69be2c413db715d8d7a2ea713475a6e5ed6f97ebd0a77028cc63463143d3636a51f79f862b9bf884070aa0e85a7f69b6e03edf608eafdbbdcc31ed8b836c606775e97cac5f9bee626cfcef25391176273378903362ff51b953f2fb9e09f95ba9cf0976bfc0f346dc3786198e4e6a31d7292af4eecd05323147adca31c866efe77008edd)
(br 145
(pk 8 37 0x1a64add4b345b82d855fe8f5545cc77884a9ebd3f8572115f1efd9bdba9def477cd1eb5f76c7c281589022cc02da663f69cf2dc5a35538d225dfea365c8bb4b8d5ee62bd3a3b428d68605ad18cd8ee391b49546c29fdc16d2e63966408ea9cc6bd63efdab53673cb777989922e3118bfc02c25f668175e31ad204429fc270c4710b47d7aa8b425a5c2d8c7ff53897314d857a8f7af09bd57786a3879a62172b08eaa31437a8e4e553b2f28b5793d1358621af63e77de95f9a25dfe62ad1de1e9b0a670e4bd0953b0c5a1ec3c64c74d850e685b295b0400af536623934df550c77ffaf1395f4e0530e9cc59a733184c5cb7608d18803171916dd)
(pk 8 28 0x65da8f6ca1112db80622ef5985b8901044ff2cc2d8dfdf36010ceba6f0170f1a70c4b08c5cff238d1863c563362770e51a8ad6df9586a9a8be7258d21353df34ad84c0776e98034cf33782c35c2a478161693dbe2d8485b7a0696805ef3f81a95d7ec705b31c67aa4fc05d3d78972bc72c400be51c808b5464f31d8f84c4b86a3c9fbc158a1d78574e271a10b099c73e5207bc7a0d3a9db7677e698f173b42fc5fe691ebdbc99a26109680205802ed12f854475397c4d1c4cda329d88e78f87a9e4595f7c3ce731c05cd85)))))
(br 166
(br 91
(br 174
(br 213
(br 98
(pk 7 19 0x14b9988e574ba64323f2860bae87e131a5ed52f7362edad8e298b93714d2a1fc744fbb04f7de625b1fe9790da4dc4aa55af1b696682e05c4e2a2549e8f4b652de55878cb398cb6b21196bd8e63f6f92cdeefef56dc4d1d27969e58bd8fd838f66f39e6e379389f7655f309f2964d5578e2cce4e513478853687e1)
(pk 9 25 0x18e79bc5be640fa1e6fa91a84e11ed0e465e2ad9bc7433ee768fcba39bcd761f8eb35dab4bc6f4399b1054e3432bae72577f5e8e5361a8a9885cdf2ccbd3681f7bab45a5042bed3cce4362e1cb35ce963fc736389c171b4cbcf9b882c2dfef073e5133dc4ebe1ee12ea2e1e2b51882d1627aa0f7952c87a2c7b13a2edf37948e4265f7d90fc79db7b09d3c5291396e993b4c2b74738bb7ef49cc71920905a8d7b3ec171ccea55fe2b359893d3652df22b7b4e43e09a59ef0f538fb1584ca6f1cbea30870fd04ce5aa8b9f62b10a8cdf4f7d4abd491c26b30b1f3659e7aebb49601e449be73c5741a825d8abbc075e842c21a23a60e6ea46a6974ee5d36993cfff34d7aefe63a6e79a9dfd988f045176fde94c5b0ae1ee57d34ce41cddf72ebc50477539bdea1f905170b75a5e85c740baf469eaa1cdc531e6a4eebb77f7ec6d4dc5b7b8eb358e4dd755b3618fba1e537d551ea3d7aff08bd4ff9b8672b296685b31d2d97))
(pk 9 32 0xa735cbde922bd9b2f61e31e2a4dff8956673f883977bde3faa34e6ebd4f1c16e6f17fa95d0d6e632c7e27062f6e8c66c44bd2442ecd3bbfc4eef0883e06ce6a7bd2502a5ecdd9ababb7fab4d363c5c8b9dfcdaef1f27e645ce6ba1101da7be5d39aa3e07cb3455ca055e687b34954e116fa2fef7b7774740abeb0a96607dee87c96878c98193c1734fbcbd416f84a44e5e7788d35a4441b1061ec5fe039744bde257eef4dfff27bc4410b9c99aa70948bcf27b9c07638f177acc0c26ad1e8457a73fbcd9a848a9a7091355a39c3cc2b7427bb34ce8a528e6a72cc6acdaa3974fdc73117f8225d81ce5a99e32c0e07b9b36f439f9e05cbb6b4dca5f74c27a72b45b0ad97095e8a46dffe27d1bc4c4e7d1394c779c5634d691139c4822cbbdcf7cd34c6d2c79f7473bd1931dfdcbbdf1ccf765f892a94e7b429df088da3a39de99))
(br 160
(pk 7 20 0x5530f6aebcf0d653bf8645e9c82f714627f66ca1342d22a2baa732619da6f835b295c5b365fdaf8cbcfe2fadc7313b2b0b6dc6216dc075cb95e62696e73da664320a857f3c442f69dee06ff5d1112c4b3453417500ec376e98df5ff17eddfcee1241739a73f8c8157f86c72f3f665e826e8c9bc720550b43d4ea2dfef)
(pk 9 25 0x2a6ae47dd3c5ccb98efa61e9974cbdc619fc44fdb983aae81c176d94829b0f1975b8848f0441b08e5ee08fecf712ad10939cd7c8f138564a23b282b8f08a589fc6ad94441112af884cb6caad0920a549c3220ee6f787c4131c64e687d7b1b12bf6bd9f5ee2482183e69b81ead7baec964f1712aee9bc445d2dceccc3250669e2e19a202a22191b2973f282b81c2ea16d3faab65250cb8c88e114d856ed9944492cc2360913465b31caec37ca09dfba3dfc116cae6bf129be1cd7e6ed95745b044e9372b85f2b96eb31be2d890f45f9bb7cb31299fd864cbbb2b55b0d952af8beba2416c970d762fb2c1d5ccc95b20f7f26fb31e7af847b48f1b398d5854cbb951716e754dae54eba66b5b052a88220db2b7dda1a9cdbe6cfb4499a66e0e32c176ae4ee12ba4ffe206df10887e0fb2983b72f8784e517c490ffd2fdb2b072086c2297fe3357f1fbba254402c756279e72108b62dd48cbe0e10848d872bb0b26d96327db9e8c539299709e8976222109d2ca4113276eca1b51bb988568f7686d85ca4ae6df6f)))
(br 81
(pk 9 33 0xa3797db296e72740f66af6f37b98d8faf5cb4115866a30d4577b98ce6bd2dd04e8ea87d461337aab655d02888ac670ce6cf7de4ee26e6e77098c89b089d62ba1933b6515aabdd7a1da379938e52704bbd1a55a623275053c6b4db2e0309d360502f8469729bd1e4dd6b6541519d09aabdc331f8117b9d3d15e584f5b5ecaf2724b2703e7306c9673417f9fb3265d630333520cdc277706b753ca20ac75697be655f71e8638da3de634b2e0cc9fbe251c8287f8fc5c2772a8de6770dbfc26aa9b9744b7af512f28f49672ff9ce2fda0229e14ee3d2af2d370d81381c38875893d9a14c67772d0456f751bce1e51822eebaf3c945d18feed6061f8f4eebd1984e2d84e6a3be3e79f2dc8227289e0dc5e54cbb1f13cce4aa1510851553c1ff2a2ec31a4ba7555caf22605e3cc678bb8413adfff3791a4f4419b2a6b0c41d5ad9bf6214784928665b8d213191d47a19e2e73e6e4daedc8d)
(br 96
(pk 9 28 0x1bcbc4f34f4dae51722eb9598a5def303e8bdec075a17cae6e4dae6f42ea91493b101ddfc6d2867a4f0d4dc3b5a1dc243cd43a5d4f29e537ef64dcb35d9b0daba337a20a6c73ef29799de64cef3966ec72f5bf74ae43ebd538417d2b95bcc42a65d8b85097bc84e140af10daf6d9427af2efe636cd49e2cb8f10e8acc989d7a14c69bfd286b339e6b645c53be69aaa2e3562631f49e9d72c10468a2a5bb1fb418e8badddce6f3c75dae721ee7622fa50476512276cafa2150dfb5b4b0759b940fa1e2bb575d538630fed19cad8f10a0512a231250494b8554d19511f81fc18e61f81b94ce15e9c26c1fec29a4b6f3dfd480a758276eaeb690d2b633d691716c7d1f81ef8523f2095b034f29c520ee42af69d1ea9cad84cee1d6b39b7c824f45f084e3203d1763884e6770f7e814fb419bff97adf37e2ead014ecdcbd34814ce5eab6608d233aebbd72ad08b7f6512c1e0fd372f62f843ad629f31971d1ea98693bd37bd1dfa6119c3f0633)
(pk 8 24 0x3fc4b1054bd4a3ba7f9d57213ecabd9f76e0e898b94d7cfa567ec66e58673217d4a864f6dc5bd1b963a9bae5bc7d128bb7953f69cb43c828bb4c333483d3a271c8251745f6936b33794eee1d0656f9882d645ef634ce4be25d28c30904f6ffaf4de57b176fbcfe9f574c1e1ebd9ac1ca555194ce3c92c07e1b1f69b053661deb98ee60e650cbfb32092cd7b3b81fb28749b4ad95cb2f67f0edd22fde338c917b919e13cf05d5dc175b93092ce80c38acd7b10d125bccd613037d19c258621550d43d2a322fd3f2c72c642787e13b8845603b07552984d0b259fc76cfe95158716faf44d4dbcf6f0caaae5a926dfefb057252cde6fb4fe1253699882a30a2f2a5fdea2b0d1e94aa84d3393fa99f63311))))
(br 193
(pk 0 0 0x0)
(br 171
(br 173
(pk 2 1 0x8eb3)
(br 86
(pk 8 21 0xa1af6162115cd5c1115c885de314a3d18b5be98494be9faa846bca40ca3bab3188a68c33188fd1ec2ba5f06623be0377c2d7a6198664bf5197cb7550c8ce6e313bc7efdaec0d8832c66eb31e429aba315b9023d42c42031cd18c40d48927dbebd0a698737290e24a859053fcd0361d27f094db73b4cdcc3a12ae4a7d56b9e1912520fdcc3085dce77f33a6f8657acc337205d5b1ceea883335e2c13653a734162116fff84dc49a94b0c94b777)
(br 91
(pk 9 37 0x288016dfcae51771934faf482156d1a80e79e2b873fb9467e1f95c071cc2ea734a942cb2bfbbd4f7135527fe78169139cd4359f0d8e6bb7a4f80bb686d410bde1de4156ada35c31cbbf8eae7788515c2e3ca9c78dd1de15cb44d34148e681ce83fb8eabd0aa294ab7666ff84f85e71ac0a02d424a7285dd2a6ff9373a3c9869f9bc7548af46d51cd518b3735399166baa730c2e0c1b2f4724ae6a459bfdceba9f73cd3c106bdfbe7f82895c8ee2cf0444a1089868c25864ab704b4cb707432ffc23633a841b092550e992c334e0cd38329f6e2ccc275cc48e16f0e6b361ab866111027a7ee34e7c9574da617d55296dd5aa7a2298eb6e16636b5dd77f1d50fb0aadaa8f86de24105c20f8891e74fbfcb378883dd05e6ebd84875b7353d57b7797b73091071e9ba9cc27dcef2b1f8821b25a902e221066f4e7bae81fd48e830a15d87be2a8afdea111e86f56084b082e615ed427459dd83b863a87e355b54e0c36dc80d4d1b1)
(pk 8 25 0x20a91d5106784c33a274f9898e31cd7bd7607ae9ac0ce73d577bcc4c7106acdcfaa2421070ddea75ea90a3fd371d42d8ee1905a6b70f6e40f72be85b61108e93ea760cdc62de5b8c6870c0a5709f63865b9b5753f6faf5de6429055cf0579b82ec14fce7a7cb70b3525392af46428f25ba162919ae833d970ff60a42b6ec256c7a2b96ec15cb15d014820fd1cb7599eb652eefec14fd757275028316f7685af64439b7d8a6e31414fc64a4c23dc3108b7ba4a240285cc6ad37a9c24a574eae40c19efb6eff5e888ef1a8530c1905b296eefedb6081ebd2977))))
(br 96
(pk 8 28 0xdf18c5d4e3357896cebbc1a57475e7568571a8bf6c2ef5c848b5b2cfcdc4245d3706c29049bacc9b9d309a49e16633ef3197253508ebbc19b16103bba60cc698f49eaf6dd88d73cf16f82a9016ec2c0b8a29cf131c5aa724c52b6967ce1edd9722eac4d9471508870d45be9fd74790908ff87ad7a9c4ebdf384c0aa6db5156bcc332962bbc79e5289844e079bc343f2950b9c25f4746650c883f85973a629ef4dd6e0a4267c3322e35abb7956ae422a162df5d79a169be09375077d1d6ca523c849cf6296ec173bbc19e1de93734c5a07f9c4277a5b0af41c3881bcd7ac51e4b76ca52c177)
(br 160
(br 183
(pk 7 28 0x17baa67a88dd6eeb98a5d9737c689fed2c53bae8f8bbaf2b302a5d2b977e904c11b7881f2b4e97417dcf3ef30482efbd3beda7bc5cba5ddf03ef12cccba2ebd3b81e3a1aeffad836df3bdce8605d8e79af69c63ada6b4aaabdc916daeb7dc65f81f13473fb4fc8e6f37d234e5de530c6c0fb9)
(pk 9 27 0x30c6085b736dd75b29af47db63c9cf1cae436bf7e74239c679728e7ef4ca3a70d826dbe517b42cb1e263904bd16c1bb9c32f4441fecadf287f68cf1ce10cb04f0986a5b66188d08f261054e78e75a50f286da639d9860ef94e1a9c795d48974e45381f9171a7f239bc0f7bdc9ca7530dcf30e9842c33dc5b6ddb285344439fdcfc006f549cfa6ad488527e2cdbc3bfb289bdce1b5b77ddfc0f81527f7a0e77a6b7281501dfb7e3a89dc4542efc23966836d33cf3ef31d72c17ecc1df7f972bd1b7c55a31f370cc2bd4fed9542cd77f0d14d27e0382e63bf1ddfc0a9dd4ec32e4a7fd9b644e577fb856132fc426586e162b64ff3f6102a69deb9ceeef1ca161bd98df523986c1badb5b4cdfce4d31a017ec52e326ee14bf9a863d5374df1f8957d2942ee8c9a7f59882741a1c9b53c0fadbdfd41c36079cd2a8b9bc748e375b0fd6d0b607c0a80b0e2c301d3fb34013ade8c70b852b9b2b66473ccb9c2222f404c70a00bff34b6f39e2ee05a266c894417f65e9c8fda44eec1cde0a5ff7f7b8ebbe84f72877d9ab6d4dc5))
(pk 8 27 0x16d05b51bf63d393081c2ba467c11f108ebf5986ca35372bd30bb9cc4bdee70da9f94dbe0052f9bc4a4e69f7ec22e7728575d7ec229bbebbf98e8f44a11ce28c2038612ff1874e1d48fb2a8ccb71b6e1b00975b6cc673edce3fee6870c8bae7167c7223bc444397396873d3baa20b32d0dbf6013945c0fada4102a36bbd37798f4c74896ec312037bbeb6d549e9129937a24f8d88f7b7a9bdb71a519e239ff832cd8adb9ac6bdf0d9bd4b10b734ad1dfee8c7b6aa3e2bc96b9817774f85b4e5d598daa23261fe9af47200457ce2132d2a3d05cfa728d8847db2ce56dc4c1c868dca80237f9533dd09a9532e65b1c53a227d509fcabde136e5339b0cf93f6d07dcff7517516fa7df47ad980e02c0f0b6735b417bd2b85))))))))
(br 134
(br 152
(br 121
(pk 8 24 0x29cc2aeb6a637590b259b7effc693ef78c5844c6372b3d44afc32f8d26b10bbd83e9852abf39df0fb6e23e79b389f279e710da934f094e47c34e3e538d0ae2662dea545c6341c4b0b15f2c8abfdcb2aed956784d72bf1e2c5ce06d2e297ebdbbdd6c14dacf51099f83a0ee099c6d45ed522d9b0be818bf459c46977a7eb3e3ce598996c15cabdb75a85795da99e8c7f838f38be813ec5d151b4b717d82245f5f9febfb82c13b29b2809cfdec7de76ad31a67c78da8adc6eb094794928edb545ffcab9c53e7fe0a6d462217c25c02dbbf61b4a2b6ca00cfcce2c4b563947bf9672d7e8f0468ca39b092f)
(pk 9 34 0x20c06c5851e18d7a977bb576faf4a300c8ec1015180b7ec59d07006d4d45159cfc16d8894ae7ed9c40367f780d470b18221033a77d18ccaf01816012b62b9ced9422c24a19daaf582ee50a8d9c584af13b38a456a0bbb98b570ccbca3004bcafc10d6f8677629036ae2b98bdcc6dfff06c2f1147958de8f0db08b30fc0219d16aef72bc8eff0cd7db298588aca59c5bf72609871f6264dc1655d22b37ecdece205f0cd4c363307c54e31df159ac6f52859dcc3b9188c566b910a8382e2b539dcae25b3c204eff9df46779dfcf3ec515d4dac7dbe50e08ef8477198acc4634639fbd731f6a0185d47767ba7e4a8b0da3de2ce2012f3bcaf47bd27e9f50711e32bc57b057d568426b3dfe03113f61b09818d26f6dd5ac2a959c58409af470e91d9c43b17bd895b761338d5f056d4daf6ec297ec69e30b663ab4de2132c264750a6db7611987aff50d7a9b63e4761030d5de9f92b0af636a9cc7768f2af2381af4ec79b747958ed5a808660dad63c6953a8396ebba214206526fe723eada8468c471d3b70a8c6945c56ce2c4af12c7895846c0ddfadcb))
(br 160
(br 121
(br 102
(pk 8 28 0xc74060682f8d4516dd44d2bef4b9ba4abb10991b29977084bc7a2f6bdc68e0bf99b509fd105a041d417f2135f3839f263f6a5a5acb94b0e99c53b8d7f79a895ebe20bdbb57197067999c3aa2b9c7ce357adc5ed797aecbd4716abe6247fa4fc84af3d3e98a587442813efc8bed63753db6ead4594e3f3bb1f2d46c7a0783e985ef9b75b910bf65ce3ed947ac1cd6192f2f4ae07f8fb757998a385e9625fda0e0d977bd41cc45a824a3e798fc262131c7ab91bab1f32c4af63e6725893a25aa7ebec1d562e27e3a6463fc6dbb2efa3382aa92df2a2bf)
(br 120
(pk 7 20 0x3e832f5f2aa749263e0c374651ad27ee1f0e978a769be4ebcb8f5a692616c5ead718fc85b5d8e51bb83f410057c6c131eb139ea8c51c8ba0e2d2d62f2a99c8b310fcc9557f2aa4cdd4ac1b210e97b1b2693f2f92926aae7018fcd7c606de23f92a47c96892d6377238c31bd905ae58aba362f7ca9f3)
(pk 9 27 0x7f9ade3f21faf8011b3cd7b6caf9458f50fabc0cafe77f9ad257cc54892bebd81be4c76e2b629d3178f249bcc5756b5755359cf7a8b86a39cef92d3e8bff207ae7e3ae9fb936a0bff3fb4bab1f3584cf9db9ffaebd798d724ce1afced3788972bc0419b71b2bd6e2f259046ba28b8bed30317a887e01fa2047b6b17fcd5e2dc710d12eb931c6d241bc1cc7ec983626be9083f064ba99c515f2ae9f994bf520ac6c4d556ea33818b5ae73dcb11151b35d026b9099172d606124cae4c7628dbb54be8a75233b1258366b5d818b484291b593f103656fd92bc56a338192cb4ac9cfc535596174da0b98eef358b62a5f8bf45541ff398999f72dd564d171eaec6735c68d60d1ca2063eaf8db9cc68c291669af58ac1c72ef5579025fc6dc692d75513f5ead46dae212f57e49aa73a90a29ff31193a17ce98e24af8f6ab57178da1f96ef5195166b799a63aa9d83af62fdb8344c35edee45dc7cacdb90885b6ef561dabcc9310b8c2623ed98bf72639c6c53fa30d7130664af2f4ea38be826baf62e2483798ac20e1a5b8b6bd47e9b73c6aa911)))
(br 116
(pk 9 32 0x2e4bb74076ddeadf60e6f1a287f77263178232a056d519e626f898979c2f88a5b6655c007ed16b4b8ae2203b905b77398ef226373f8b7caab739c4d1717c2c6917205457379cebcb715bb47395208cbfd77988bd173dce91763833c8125850b5413a7753be8bd17339ce5a837d2dd171798c05923b637b112f7e98e7af4716a7d2b31b07f1238c414694582e636df4cf133bbd17c301ae738895053b96f5ee7178e7c89e341cbb17e99ccf142ee5de8bde8fb9c4c742c6d3b8beefc35aae48e2ff9117b53195e8e5b884af36bd48177b9caf08ed9744d2257850ee710e8160f7f6ef73a4456dbb904588bc5e8188beb0d171d5a83522b515afeef957c9901434e95b1a5fb7baabcc1a2b6ef1925affab93f6b9250d08a55ac4a0a0c7ed0f9d5092bb77a95e425b95edf5092ae4d656c7b20419b72b254bfc1c3a952dcdedf5cb0745ea8bedf6991711fa7d34da88257fec0474ed4eefab95f1a522bf87738c9)
(br 180
(pk 9 28 0xf1ba6da93bbbdb753be8da1938b86d25524141a2dda6b06da927dcde609d10b5f24c0f6e62a39e6365add8b5088d0b8de254ca9e761af1266106d97e4321d5214c90d6fb38b0f8d0c2ebb4dee73bd7a2e32ef5192a7ad148744175ef31b5b6ce324529206ed1b7b9276e5ad6867e8a74bb09db4e60fcaec36978fc5b9f436adebcbb4ef76ae08b986db736f388520b6b3af45c8108b7da5d5a657651c517b5b073ed1bdf4b77c82da936a2e491b12b54294cfc2c7c1fe083fd72e067685c0b73f8d7b3af22d22f8b5e49bb305dadd5ced2ebaaf257f1b14afc7ca4e93f804bc52c137bb58449aff316b14ee2f671f122fbf7a0da4a9ef4b7779adf223aee3fb7dee2dd8a0cf9e33257edcaf1a6130fcb145e8b905b797d71a863a1a670c247322dcae2f1d7b94b8ebec98f9af6dc5e8bb791d08b7d76c264cf9e723ff8ad4c4811486d7cc219522f77b7c0deef932de25f5aecaad671d3)
(br 94
(pk 1 0 0xcb)
(br 185
(pk 7 22 0x143365bb510d93fc26415f5e605f3c5a1f4462ac344953aa3126c6471be84088b65082ca86b8cb731af875f4c754b9555161238bd8a6b68fe632fe9f8d824e7ed999457bc0a771d41161949dd0b50829909333e20ebc1268c22638a95747f6d97f61516cb5e36549af3c817c74ced628b4779ca1e71)
(pk 9 33 0x2ed6ed79996136d87e06216dda63d7382b7c346db5dc8b329d150673d740da162a2afec1582d31ec575f4592ed43db5943dabb00d7c342650fd95287dca17ddb9fb14addda16d2a227d32e6dfddbcefeed3a0368456e1f1cf2fabe7ec6bb5de135936988f84ecb633ddf4eeed6dd2abae73c42ecebcb9295ab6e7d295682a5445bf1fc32f425bb9db36d8447945d72d36084a8517c46bf6edf2b176aae742ebc0cb753b7c6cf1319dd020236a50d105b061aefaf6fb4c36bf82be728ed4690797d5ad0a4476ab4c37c61e5573892a57837bb7c262b69eca2ed2ad315db62119d8647290d8ae7f5e6fb914c55cea315e176ef7049e115dcb58365e4fcc45ae7298bbe8e809caab5e21baf1a578b74fd157ec8e1aa345db7b917be8e95ea54444af16eca16e2e8096ebb0441984e9adf67e2b49575290daf30edcdef5195838d2858af2b33861326fc9a1665a9d8203bc5eafac3affd987657ba8c376a2feb529738ce15b2d838bfe11be16349cffb3e85a16fb3899))))))
(br 158
(br 125
(pk 6 21 0x924dc638b338e7deba2d035e95ade0a9b3a5f08c79de5e255250ca93e92c4619d126e8463d3772f585f7675a85cb17)
(br 118
(pk 7 31 0x3bcef5388fb67249fbadf12ea82d0a2a017d0926b2fe85233e0177bebc6d5ab936b55deb5f194ba9f8f11e20f246539af5da2d538d20162b4d7f117b549892b51f73ec5e71e402bab711f6b3f7c925964da39379c49f888b53a49a29ce47297cbbcc8bc0617f22ad422dfe37bbcc64d6e79f5511c295e96199512cb4de4da087648cbf905fc18d78f3888bde77f5b1)
(br 174
(pk 9 31 0x26cee91083cbce73d0718a544ce75beb87300f38676992d88c5acb5fa0b86bb1ef9baf1af6a42bd1895e8bf3a1f3596a0e7cbd1f89faabd5aa28e79f1ca32da846f625dbea0f1e087c6da9d0a3e1f914458f67139a83f8917359170707d9bb537d798b0735af6df79bb4729bcc4779fad489be77887898d7ab47b368abcbb5725b7d1ef327fb4eff72dca61f2bd1583a2f7414d79dfbc314aba32b38b5753bdd566c426f3ddade6624b31d2afda2a03f79bde634884027748a7d4e6d2dc738b802bca4b47bdc0221afed39cb434af75a2e107629fb526eec62f731ddace3e2fa4e69805ca1efaf6155ebadfbd39b077afb4faa496c0588475bdd15399f6d737541620dd62d78f47442012fd54efce6bdd809b1eb10b4bbcdbe1faf53e6f7d8b83deecd89c82f37594b119c7402df34c7e2145cda01eba2a168f4702397f94570db55be4c7b0d18a58c7dcfb3b916026f4af58f417108eaf6bc82ba6b7d4780e7e6e6b92b3631ef2f039cf8af5e3389a8bb7de7ca215ebf6409cbd67385bd65b8857b7652ce29b569ce8aa16b99)
(pk 9 34 0xc8f9af625f1da2d6be189b0b7ce0b6c53fa539f148b92e16bc5377686d6af5be0135d36ab86a276f80b20bea6c4b1e0117d48867e31ce2378b444069b9046962af51e9b76dda3877d7bebf67280b9fa3c4a5adf27e3d9b2f8046935f38a3a45b361846e9de067620159b38af53747a3f1a488be19e4bedb4fe0ba2e2d73ab5dae30d7d23b14931e1ce4879e7eb6bbc45d93365baf41b6bd2af145df54a50cfecba0213e7148845dc7718805b68e5f4a87b8c665ce8e35624a21554a9dd1e5f26f26bcb711d262e739ca319b8854ec5af2fb6f5c32f27b67c57f296e8b94af5dabb4fe25927280a45ae625e17bcc35760bbb4af529ba2e69f782202636a5a839a50d67c975ef113f279ddcebf91a5f4779b1d6714791c22d712a54bdbf0b0af069bacc74a59c40754071e2f42c6945))))
(br 166
(br 125
(pk 8 35 0xe51376b7a8f58f8d235178c8ab43c6212fe41027e6056b20aa885746db289bddb65138f575be5437f286caca1ef06c3f50a92a92fd13fcbee25eb3976e35831ee8b8bdd694e81dc693d270df371a728fde65efd8b904d673d18849bed8bac6359bb9bfdbf548557a6fdd1ebea9d4627718b4c548b1265dbaf3867db0897b53a526e8b4fbd547444a6d89eaf58e77d33b8deaba644dcf242d2afe04e674a13f29ac5fdd645fab054754116dbd6ce7e307ae79fb2673a5a0442741d4a3498cbc4579cb695ba9d37192b66b1a4de2f729b6946c1fbac5e412b634aef6503ef0541d44d61b55d957b32e217ab8cebe95b1a54ea30616ed61bb98f13678a0dda9d7422fa064a9d02dcbbca1522973c112b759ca0a6917b1)
(br 118
(br 176
(pk 5 20 0x55cb062a527ee85dea23cb072b0af0b18adcc660daa453e3a2df38a3f8a1052be7)
(br 162
(pk 6 18 0xce205ed4f29b3a216ddeebeed3b97b728b8bea42dcf25fcd989399bf9e4ebd2a14f8b19f16e5641)
(br 172
(pk 6 21 0x7686ca46bab5f3eeb3b6ed82c1d854dfc0f806a414ce0541255433635be9593f7215cf26f029a455fa1bce23388345)
(br 60
(pk 6 18 0x1b04ff4744bebbc428138fb5170d8575250dcaf99610898a6747c22d5ce209db9e4c2755952a812be91399e52a2b91f)
(pk 9 25 0xb55f19cef29768a2be740a8916e573c991e059dfee1c5b711f4a84aecea8ce143caaa045d479e4e6214af1832c546c3cb18efe5a9e4f262b84d2a1b47d7b2c10b33d4345df45739bb5de95af1d292aa5544db524ad68862a2fa0403b547be8852a7697f9cd7adf77f1d081b115273ab957aaaf886ec0f2be1c4b7194e8cef301b58bf171099613578811e76e8a510f253573892aa21e43ccfa549b25c07224b07e513f1de33efda4443b7195c64e2db8f079137a36f6a8276a8a45d6e36db0752be0184ea54315af84d746aed60e4b6da3f9026f4dd177d47d0871cf87ef77793890202db6a24b5f75a3f3891e5752903e7347fdaf205e5c2af62760ed5c966f358a78d9c487eedd645aa0d41a2e4b6f24150dc6db291495abd2a3608a14d6c113a84de1ecde9f26f675e25bb486b745d852b9437a2bc49bdbfd6259366531aac7af943b64daf425af8f754a24eef037be711157b7d1ed8223eaaecb58aaf6fa338e08fc8bd0cfd8e209bd5f04d14a9fbdb14bbec2fffa8b7560ebb22b1f3eaf1b1e5d557b454679f6af5119478e3397e956d9fba12ab78bf83c7f0d55e2b9044e65dbcbeaeca19b27ed49525b7b0727e3db7c61cba8549de7)))))
(br 167
(br 192
(pk 9 25 0x57f179e25d823d10cddbe0ae598ea2dbdc8adf31be81b4b4ba518e630b845da50725ba9b02bd792c366b60aef3a2e12efeb94d949140c0ab77734b8779b99c58e16caedf6ca451d4c69b16ea47747b94751d2922a86e7eda23661b7ecc6bbe2823f6d72e1148a839bf83092e8515d51f31c0a6cc8a5ba55d5b4bf261712fb8b38b825dc0b725ded19c52a55722b9ccb731209f663bb4058866e0163f1d2bf6b3397b4c18b99c4ae6308d102d8ae732dc41d76fda2e219bb04c7df3539432f8816bdee2fefbb41957c8f05af0ec5c5f9bb653538fcf1dcaf8f3070531d74d5e7b576fa7f064783f5f15d76f7719cb5edf76aabbf2b2e5d6cc75d88a82e3109735e5ae5c8fd94d441f3cce37f9cb778bcf45482d94483266af3df8e16d2819d156de3d9771975b31c47ccb25fd9ce0ec3f1e13bbb07109295e3f29a101982eefdca95e352dd2aed3b88faf660c3e3c9da38a2e22209f937791028fbf640f3b5c8a5fbddb75d297d2fe65885429525b4fe1135b323bbcf0e56feba918f412fe658ca2a73fedbe4552b651b1b78f297b9969550bb43660f2b7db2d1b5)
(br 172
(pk 6 14 0x39537e72dc2495748a1582307669bce256de295b28c9154e635d7d091e5da5722dce3d9a9244fbed)
(pk 9 27 0x20b555b9dc4511549ac52573be085b0ae0774279b9f62e609b2a6ecbc88f98d5e42475479aa8817ba0d52c1f94af56cba730a1a9da4e61336022a474ed23ca3ff605f951539e770dcfe1e217af23cbe138b78279e389157ee6e7891ffb1d56e1a855ecc1c1c0bab62ddded46fea253890c9f88cbf68beab9da85a93989bda85ca11302e4b8276615ee9dac6728a57f7c1279208ed20916ca1fd9571bfecc355f9fb1c5b73617cebe9adca56d1e41c1c3ca3ce6f3c3984cd9267afae9140b6675d15d173b8eb8260ea452adad472efd9176ea40bcbb6e1b0994b6e51f14438af8f2e5667b058386d28fb5c8116e3cf9eb5a9a4678e72a79ea9a39709354a3e47c3667ee55b2af9cd175ee31489b6edb257eb5d7e94055d6e52294f723b966df42de7bc5228ada9daf10b8a459bc42eb91f83f22a09174aaf2573bae4c712e0bbebb50b1d4b73b69c2522d98753972e654e647ef929579b8571da4c709af3baea9ce6359b0a030f615de31e33cdc421d275d7bbac567771a866b291ad368a53f68d7739c79c15a911f5e2b5d86c347a523bbc42f28a5d6e7a7229ca0b727ec957f0eeb80b95daead8d77445fa19c33c56d44bb299)))
(br 86
(pk 6 30 0x13f5eba1b6e5b30d192906bb5edfb738971eb6c5e52ec7d375c8a444428b488ccabccded946920a2efa2f8d8bf9c4fbae8f)
(br 174
(br 172
(pk 8 27 0xbda9d553ef10920b37f2a3f82709d0e542fdb84efb1cb163604fa6a76cc7b4884f2b2c25bbc3f2545819ca264eb26aa7a3d47bb7467b66ef02a1fa2c24acdbbcc0d4210733fdaf0d4ed957bb6eeb6ae349040cf58b8e9023d26c4b7eec25b5e0e1ad365606159d4ce274de8beb87337f6155520b4886c172970dbe6129f209bc75f40ebee9e6af768f51432d2b7b0f65632b0767108a841faf7ca79ededf1de573b74d5e48bd63a06a42bfeb4d54ac15d7aec6560e7da553ef3551d7595eb34d94aef292a6f7d272edac3a8a06578e91426ba5236344b1740fbccd49fedaf1a5761276f8a2e2f1e29faf02cef17a2f5e41a564a8fcf14fa29da9552df06ca7ac398317aecdc3e3595e3606a15560ef33789d0fbcf2cd3ebbb9)
(br 180
(pk 9 25 0x26fda25c0e00e7577538efa6321b3ac5ba2de9dea70b9db5e49fe72bc1aeebd05c73d7a2e0bd3abcb996a5e8e24ff3cd92a454732b9e2b59f02e223daf478f19f69897e71ccd5d6b174faedf46976adc9ba5502797478d26e7315e6d1675195d1f53bbfb575791661722f37136b34dd2a3d3a1abb1a41ab9a9fb49fb50e9cfc40b888fc9cf157bb4bc395cd175e8b86ad481ba6b8a67f7875bd27e6dcf5e4562e4fda8bc2d56f5ed7110ae19fcf4fdd17794817abcd176dc5e659c57e11e74de6b7972fcf84d9c5b70d996951349bbb0e88b0ab5cbd84e752afb1709abb5f8ed112f256ee0e7280c9f78d2bb353a8cbc67d7a19451ce6c45b5134578b65b8d48a222d7b70a85bb9ad66e16e22d61d13914deaae51a4bbed3b8f435fb171e36a5e13495399855da47c9a7c66bd368f45eec3e39433d5359f6fa79afa84de22f94d64edb916375e4f9cd2a06e50fd761f3389d12e4a97a9)
(br 163
(pk 3 2 0x8acadd29)
(br 176
(pk 6 16 0x2f46ba2a03ade9c177898e17bfbafba0cf2b3e72ca95df475a68cf60ece29f27e3f9c8f408ee9bdd9ce7739f595e5ba2863f5a9)
(pk 9 26 0xbaef0e265f7af57796bcaf02c03af2fc84afa0e77ae9e9759702e74efaf22dd497a8f5af6838aeb610715e0728647bdbe598bfa6f11db2a3a5f1b2bd7a0f660e3763d7bc01fbf6663b7c6922b6a0843684341e56bc2e05ddf5e49bb93b52b7479f7aea09a8f555ef295ca04ed0e2579cfbd76bd8b915064ea8272a6f6dc6ce557c366abb29016255ca8b5089dee65ebc695babc902df3972e49b0dbdef12976b6ef3ce565c01c87660da0d79550247c953c4426cc1c5447c4ba9e4cb378a56bd36638e82fca77a049565cbdaf24addcdc526596a066b1a5daaf4dbc5747a5354f26db8858397ece28a1d7784b2121f950cb215f2547128da7d495112ead208d0a3d7b3de6d721f4da0b9ad42ed0e2cbb523e5d5cb5e2fa54b5bdc5c104ec3f5e481d707106a08a8277af7bf884cf975cc9fed368ee5676f788a4b9dab711e071ae9c0d760b96e4515f6b36ba9fb916eb53c67d854754872c7a7daeb7df2bc8f15f946fa54bf8aa9c577694da91515e9ae4b553bb825e6823bdd91efad986d0fa28ef3f17394f154d32f3e03a44b71d45bd38480bcf9da2da9da5cef6a2ce6c456d457d3f6b4d3f7216f4fbf37e7)))))
(pk 9 30 0x3f7ce9f729f42be56f2ed5b6ca22f7694de5777b0bfc445c56db1081af6ed754eef20b7d5f04f3777f5ebde6cbf209489452ba3e9bcfbb49619dcfb737bdc555d78bcc5b09974649bf7bcde33ef725f296a52f3551b0f1e74554ed9a6f57f612b99e53fb6dce516c8a888237b4d9ac36562d45e1b2709fb4ef031786887dd7bb2820e01de33e14a531ae92dcdb34d89bf2a84f9355fc71cc9a212cfbc7312f7edc20e068588827120e11b57798dbf8ac9c0613f3fec34539cc9dbc2703bd856ef5e92c3572ed8f7d5f3b56aaa3c67c95228b51398a485749b942e75d0b66d038b5ef296b22ad9fec522629d94e50b65e1e5cfb70a797b49c36175da4e76d173a2f943673edca57a216f2afd135e3651ea1f29707f37fbbf6326b7d4dd7b479375c867ef204361a0d775a7b9ead946575def2edb1ecf94257839ce950d92c39a527089486dba35eb3958384eb8be4ff2b656b9a4d7ce245))))))
(br 172
(pk 8 25 0x2e4f835ec57c6d363e3d02eebf102f74dffa2d768d7722f0545c9b0c6a3304066e7c0bf88ac952d3786d030aeb0f247ba23f6d781781fc49b5cacc75d63ca2fae29187360c29a2b27145b15150042d8ad769f32243a1683616dc140760e87ca4563dbad149545f2856f92ac3b705df53e12be2175cd66b66b83719149f322d01892d424d41685d8c4fd7be80d15e794f8a6f1a9cc7576936a4f7eb3ec5e8c066b29d96da1cab509d73789ebc75ea3a87969ad7ace53942a927e543f4a09d2a6b0bb05a6af2efe2b03edf2922a8d17411492be87e1ad9ada0b819ac3b3e411ea2ef35d8bc145a33)
(br 193
(pk 5 22 0x256d4e5d76eae34782e3a902ba4b69f60b389cdb28f25b804ee949f1227)
(br 103
(pk 8 27 0x4fc95fdbc45e2103e476cdbe0cef48261451d76a2125c5542718d2d2129f05789acde0b85b7d2904fc64d0fc5ec157daa56711170152a28c906d57a9b0ccba9fe424b8f2844e8f6cd3f67150701621066792381c60848067dd6bd238664bca26d46fd838a53aceb68a8bed42ff1109265d17e9b6d41d825a994080523a2a531c23f360e28212dfaa305fbb5253f7d60fd057a4523eca7fb574f80b31d869b27f0464790939a7e22a0af42681cc6dbd7)
(pk 9 30 0x78f3991efa9fdb2bba1619a8d2b44a5ee1caee6ddca1536bb0fd1e45394b45199c05914953f87f7a72afe7bc2c2d016ca0cf2aad8f7a3169ee148bf433867fdb5b335ece2055f55002f3108f68bbebdd1e648a0a950cd54965fc261631a8bfae0e5f70095e7650fd6d0e264a40faf6bcff8a8af2dc56fa8b93b4de28fe325037fc07547d7a3680de603a9eb3aeec3689dd77b02e25c11596e63a2ed309758a4ca7e0398c6d4518e3b81bacc6d5de6df20af6ea868a9742ec7caf197598c9517454fc071b4dfae01a536ea442956b8d43f3c6e98e22cd8ac281bd6c7ca5e6066b7d547c1778a7c3f4d8ccdb864420fcaebc4e8bbc49635a95575d1872d119cca7e8b2295b2fe6fe5ba16e300949913bdd42e53966c36bd54afc2798cc246a632fb5ce50a5f6a11c9fd1a2aaa6cde6f3ca032709bc6a17b80f08d72a3502e27318e595319bd0b3962ae30795a98e2aba9f37edce5c224c19930b94044795e986456bf91ea3aa455dc7ba3afd785faf612bf95ee951ac5cc56fb6e955a936fd85d7b9))))))))
(br 164
(br 151
(pk 9 26 0x4f848ca44a1b5511e7f7ad5fb4aadad775aec26ad9ca0796e85a2d763d298c9a4320f9427372adabe1b1db4582cd00544fac722192f1a4a33687894a77473c5ea2ed174c666cf9f05e02ab8649794e0b18e6c4a6a4b75829ae6349cf12319746448d24b6b375a64c36af3d67a1e27f4ca5d0f0df72f8f737fada277a883e19f93de84199f27ecfd727d853fa8ca802cd5aa505f3e1fc1bcaeb3e8d8ef02c571a86d67b0ad52c1e574021b617edb970903c5e2badae6ee8e2cf30808d7ca9b1a967f686a6935d2896164fe4a01ce25119121de892dae2b92a16e559e87daa3b6f3f09bfabe3592c76fd5d15c667fbc59ebf9c4ef04b5c7f1ad8c1fc5f5f824d6360dedd763518cf72f338a7e9f9b04da89673a13a0ecfada6307f5092d3655cbf0dcabae8c6f18544fd3de855ebd869961367172b3494662e4f8ba94333e3d975eeb3cbdac9f9203f42121853f2aefe3ab9cc63d32ef0fcbe4ae63deeda9453665c36e7095abbcc6740ce2b826e6bad5cbc36a1827ae2b0fd5ae77798cc83c190d8d7b8bd85dc1efb9be2e33)
(br 121
(br 127
(pk 7 20 0x30887e86feb6db75f92cedff3e82dec0b167fd698c1bba050d9ff8476afdfe49a7f949663af0fb460a75f30f9b7259e81574977606d16152236f5e250b3fe481feec8bd306d058d49687d46ee34cfc9997ed3e631a9267dbeb8c975e1dfb475b02a73d7b51b8c9625455a212b16d10da62d7b65d5a1495abbeb4ba1f1a396bdf75ced315deb)
(br 120
(pk 7 23 0x211fe9b3a20851b6ba86569eb94c7c193d678bdda775d71896ad2054676ff9d3bae83f56c5ee31b1ea8651a98757c9e71ab4c6b3ccbdb4470511d2fbc56ffeb8355f10830bc141731bfdafa6fd7584dff9d8b)
(pk 9 28 0x30b071dd74aeb3cc67de9bbfbe93db71848e8b4fdd2f4176b5b4dbf3852bcd67a23acf5fc9f6cce7ab42ff16098c4875d77599029a45787e257c0900995c97c1f2cf338d2e0db5b5d8277323b9de649f5a94ad14fe97f19c6559e0968eaffaa34593dd6f160aef0818f50f6bb6f3f0c84824fd99c26b3ea3b5dda4bff00c17e937fe4b1ec1fc4b5f0cef26b45abcfacb8020b8f841c675d9ac963d4fd185b2d4bce8af6dd7c3f7c86da68b3c4be921fe177f1a814367d05c24b6ba3986ec66e16bfec1b19bfb4fb9ebc4815853c25a3a4b5d829b19656d65d3cfc22ffd43dc6db93c8e16e8ce74f8bd054da7c65b301120dc3c9fef02909d15f84676d8accb5ed9a12fda6c0a1feea3da2d76d76dc9e23bbce9ded735b6dc7f5886ac13110b655d6cd3632e74f924142e3a9acb7ff410289f1de71b40b74ef269753c79e14af055d9070dffb654150c7a637581f2819fa56a38da1e02a3a993c676ddca4b758d)))
(br 120
(pk 7 22 0x49031ed8f88395b430dfd17acf03cef5bfe3dfd11cae77decff1b37b95ee1aa0818bd67b6f5c9b0fdf27feb8693f79143d78b8ff923d4df881b928b5ed22746ead31eddfc8ff56d2586e8c77eb05)
(br 116
(pk 8 28 0x9f739ce240fb6e731eb949f32954fd7207ad44fdd59f746960bc4fb323539ddcbebd75b349fef2866c36df0bd9ad9575293e55c059a6c46448e632060f1dcd3b3e7f728bba655c29a16dfb5097d0b66bbc2504fd97e7d929dd3f75ae6d51c93171d0bf6a4f9dd6a5792deebed2e16dbc90257b2f248bedc5fba6dcd21fb572f17f9092e73e7baf90a9976dfc4734715716abe24128e8217c4cd88e64131ce8f3e359fcbb5aa2c94264b3edee063a65e5ade791c369fc6794f13e47939bb5ce62253f8c917dba2d36a9a9533ff80f4588ed665bdd768b97cf72cf6fe575826367295b9249953e8848e6fa13ea6ceb6e33)
(br 161
(pk 8 35 0x15342bf659b82cc6f115b6550a7e4773b66623d9bc4bda0b70f1ce260273d9a0af16c4c0d7ae639c9719cf5083c0b44271239ddf4b95f6ac2a08f6a66e85ba59b0a679dfc477ed66bbcc69213d110d795e41d430cbf289c6a1f2d41b4b816ebee80c1425435a05099b5ed87dc47053a310ea6cee25d3f5df7350fb7282b8c349c263487a1ad7b570d966f71d2590384a621705b0a814006d6bc43da25caf356096b74f9e316c0b5a39c5b298d4ac21a18b8c375cef1493ba2ca61350bddca0b6255a0a6f1ea6c746604ff3b74a94c648e2fcd93c0cde7702e1a3)
(br 166
(br 91
(pk 8 31 0x33427d173d3245c4dee0feb536879052a16c56fd8e742127effddc121effa7f09a59fb3367e86395dd0be705bb51662988384d41739e4a16ce7e78fa4f35896f784de87d83a162b72b9c6c2f02e1790a4495cdfb315cbfdbebd454b373a55ded982efdbfd046b2f3946d2265c7578da57a4a10fbb7cae7f9ccc85e322d9ee17b99076151cd6e50dbf1702e59b9d8542d9dddfc752dc25bebd76882dccfb7d4b382ddefae76153d1feeeef6fda9a6f3ce75a109ee2f7305be70bcc96e2dcee1282179e8836ac2a64cf169a45155ea165985b50928e6b756b662b8e7fb1cc679c73991084bbd84946c39f3a871706d2b92f7f0caf5be3990bbd5af71e9d4ed50cb36faf7eb0a82df9e1bfcf8437a777f8c97a41c25041b0b6fa41b5a679ee16682575ecd85)
(pk 8 23 0x1463a9da4d5a5c9621fa7fa089f41efe097347b3ec0f9aa8c1282d2ebd7798c73f1533c9c5e7f92cd827a65abe83fa6dfe61411e9b78b92dcea17722e6f5c8368b8270b7847525b9bc4c264b541ff30e9a1ea35f8ff6b69b7d3bdec531046c0c276b5ec1ce5544ee64bc6bdb28daa161074f39e8c423d1e25eb9a1e6225dbeed1e8545ce9176b613ad47a65c5efdb94940f78884826a059b0ae15caa160a099ae6124a138d41f12b9e0539996f917ed3b59761522fa5c8bbb882331e8179bffbb0e7bba18268c82c0bbc883e22f3b9431981b33c0a812ecf5364b56bdd426dfd21f6a03212b))
(br 125
(pk 0 0 0x0)
(br 171
(pk 8 27 0xaf3dc1fc04475fa8c120bb4df6be8640885e2fdb651e94674e7a20dd33dca69a5337bf859d1f71a6e79ce83e78b39f9a896141b6995e9634d602a88ebc59aff319f24fee5fada006bd05849479ebe3384dcab6b9ea35b8420a05e71d4816cac1bb02b4d823aa366989fb34c95fb009b412c57aef30b4e8a8cbdce2dc0212cde527e0177988adcedf51aeeb4c9440173c69a7e251b5b732bd0a16cbaf731668d7bf8364b227fb9cc403fb34cd30171bc46aff35b3405bcfc22505dcee797c239af4e84f3ced3cb5e48a7f6d0086e98b9fdcd6132fc2d816cd6dd7a452c316cb5e8257)
(pk 9 28 0x477710b6ee566b071d3ed3f7359e9130ecc733ab9cb3569bc571042da1659eee911ddcd767cba94f103c736b2f2d99785fc163a9176d3f7b727c5b0bc05cac21e80375ddccbbce179edbe4ff7ab90a17f67b9e0339b5cdbee70a6220ba2e328e12085b37aa6adc2ea2d7e15c6f73f6d607ada35f78d72251d9b7cc6256da2a9f316f804eecd1936cb67877aff94c6f77191c0c744203dfb31aec148e3b849f096fe15dacba8217edc9c4739d45debf2b11c0df474422b458bd85be12e7839e7c2567a394cf5fa8a993c74fd829df09746b474a17f21032793803b287ecae176e59e00d173c02cc5b294dbe6b45b6ec22b39e459a13ca1fc9f12374b366a38498dad9de01e013b9adbbdceefe73cd6068f7426b472f3805ed24b6d9b8ddea2216135b31adf4c4fd1cba3b98b9db79fe9da85bb9b7d9a73d6a4a4109ff11c78854fdbf432cceeff31904c59a11c5ba44ee3264a016ce51f2cc59997442b0896e44ad6ce78913bca3e2ddd28891a6f166bfcef86d40ab94abeaf5be5fd9796cce798b4c752cdfe415a8b3916698cee698bc48aff62384b976513f8551e71b)))))))))
(br 125
(pk 8 27 0x16a11e74ad869930c98698ec30fd1627a1bddb74a990b66b98ef92d255bc2f1d4a89c821bca7c88b331ec7dee1f86a0b2d447da99ad39c0f395aeecdb5ed084ab5ba1b6e2093ff54c9f197b89fd31e52b6e64c747d62c737eb4a1b52ec83ca4f917ca07bf6b550ebc93957c7cc5d761303cee957b92db72ef9543d65f7ccfb9deeeb51779767eb51a9dc3f10b8dfb56869d675b2e3ee5544e75f17eb5dea64aa2f8f8642d884dee356a2cee8ba8badfb1a97d8fe189685b71ae3c0f27dca252f3bd23adceba2f2fc7bbd429523f94c56af72585)
(br 118
(pk 7 15 0x1f2e932cf9eb0a7f5b6bb13c79aceb4b13f551c920ecfbbc140df738a7ebe4fcbead718aee935a4c47a49167f9e7e7ebea2bb77f79e2745d5ad322fd6df49b50bc8b9f5179f9249bada6f905a11ea413b0f)
(br 166
(pk 5 12 0x3388f53fa44697d3ab99cf44177eca24acd2582f3eb5)
(br 174
(br 121
(pk 7 20 0xb512cebe9024f25efd34fbf632f12f62e250b7341945d6de57de7082f9ea85fc5fec2d20aebec7d78c4a621f4be76b29ce7af7d1e8b36b067d4f9ac975a04de798e215542d9a5a36a2cef4187834d3bbfd103faaa1ee51e92ce545ce9cec7397343b1e538367163e33d622fce415d7caf5e28b3594fd7b7)
(pk 9 27 0x3e6f6c7c278a8baa22717aa99310fdce1ebaceebae68fefaf3e3c8ff2eb569af72f64f1345e1efcb7c4bfb3347daf7ce3442197fb4fd53976e4f88436dd9503c25f9a20b79dda16b9805b82d85443e20382dc2cb516809f39a0b66432f1508859aeea295eb05bca533ec0f78a8aa8848adaaf80fe9f7d32198feb58f27d447e3f6e6951d2081e2d0b6f175ded7805407251d4eee69f05c64ccbbf664759b74de7bb4c4636b5ed2e0786d511081e0bbb4c58e41efe0fc7e77895d6a1fa44f19f1cfb57a2398f9adfaf0aff15e990d67103df56a25dbf1e739a69f0fe836d0d3531aa26b7bbac9eb51d4ab0aa84c72d6ecc4bf5a05a5bb0c93e76fd786dbafd864fac53ad2f8729b6bea86dbd1fbbabd055daef3dd88428bb6f6a197af5eb5b4bd38a1a8a3c2dd78e9896b4f0f04c8e7a3fa6885b75071d4796b0b06710d7a3c9ce59503ebd9b7a76714b))
(br 90
(pk 9 26 0x6da79f77801ef5acfdc6bd1cd9c4959f7c99c53eee008f2b5034f82e5a5a83cc62bc067ebb2eb6db4a80b531e50b0f3affb322293f5f1527e88bbe5df06d22cfb1057b19f5d5a92623e8a80e9832e99f1cd7a1932986d31af55aba4febbb81e6477fa9131519f95717e17ce01e64a37aef43d29cace2f1349d2d706abd4c0c4b865cdde6be713be1e74d18f05ab55d1384c1e5cea7552fb38cfddf944b8d2f95147853bd4afda54abf585a19229cd5aeb017d71b4ca31e0e7a5cc8f2d35ea45ae2dbf63492e185ea274cfd08eb4a22e2d9ca5b5e1174c839ed20b7c53faf9f1cf4b974959f77917e7516976382d61bf66f31fad9735ea8e5b57edce6f4a9388a8be710c6bfdcaf39f5d0b5ea897ce6ce3f473397bd759c5425f4aa16635ea096a693adddd26715e9151d4697b95a343a82aefe5f8057aba17ea76ace203459f0cb2a69a7f4a19f5c1bd6333c275e4ff7b3ed1e5ed043d454af28a66b8f33e23e3dc3fb5d892631e530fac59357dd4a10c2c9fb5f90ebe531af4a8d2ad718714fe4d32b3)
(pk 6 15 0x72bc5765f92d6a2f3109a86ad25027f21f9892d0f5a93f0cf9a8f2522ae0b36d860200b780b20877a769cf993aeda794ebfdd79fb255f23cd275e71))))))))))),
(br 120
(br 146
(br 127
(br 121
(br 157
(pk 7 18 0x35cc29e535583fb4d319972f9354eaa9fcfb6b97caeb569f94c2b9277e25a3ce7ab1f51323baf4b29263e587b318d876cbf9862efcaf164fa8bfcc6318b50ea2a732191b63893ae4f35)
(br 98
(pk 7 23 0x13fce0baeba5cb108f42fcea9ccb906f440867b041ae5bbf98dfeba3d559232e1ffab8c3b465fc3dd7098269ea32153f6680b1780469d8924d6d91cbed717b8d4c2fff42ae4d1a32a3f8f557841aa56baa81f29d9c2f8fd5b1572b63d31ace3b4b)
(pk 9 26 0x65f5c7bef168850e9b9d61239f679a98fc74a2b55128d1287f1091ccba8c1cfdf4e4117f9ab5bf0bfe67b109d0eebcf83b4ac6ab053ed22c5748bc931f8ac8ec2253b18f5ca7ba8d365c658eefd0e41629e756c7dfe4f8b29d3f0910ba50e2d5deb0d34a7dbb425c63b23a1c69e432ccdeb178db3c5106a5458f6638b58a0d253bbf5d20e08abaa475d7f885d63394ccba8c251fe16bd9c73cf8040f8b58acd51109467b7fb8c7a632791d6761094fd2c15d7c1a15c5f0847f3fe650c3f8d5a6f7834b4ef2f97b15fe35cf7679562f6b97ec57fb4d25b1fd1441f91c9f3fe655e35582bd58ecb72fc5a536345991f7cc762afafcb249ae538ae5d5b4537cc9e19f4def2c865da6d39436afae6a77ef22cf799ecc7f5c662c0be67abfac679e11a5d3f1e9024985b5d15b9c0f98c9e2f69a25ccbf9b0928d556885ffa2f168048e71b9f354546c50931b0a7e9628e3e49bbd631be91cfa3f6aea277289793ca5c8275e3e21029eb7969a8b3bbd)))
(br 109
(pk 8 26 0x36af464dfe1ed7ae75c8652f25dbc8d4b95eef9be0f0d4a20a7b6cc7506b9ec11bdcca2ee125101e4b9914a9f14a7ff0297b7d67ac9722fed0c944f70e01ff300fb1d5ade50e6f2973d857df76f7944969256c35be8798a00e4eaac2ac51e9774d3bb4b95ba37a29d5bef3bcbc35f9673b7e484bfc154e72cf6b207f24c9bbcd7e924328294f3acf4fdbeed43f594e030faea57552772cf7522c537e1c64dfe0926e5c65dc243cca75a2ab90a03dce871aae5ad94e7b49be807c39bfd77a43da649bd5d196f97b67b04ef2b9d66a5edc8eba9bcefa9f038dfae82c906f2ceb3dae6bc9244d03e5f5e9dd4edf1abe8ea9fa45ce0ab9a23b6e493cb5e8c9a1c5ec95c83c1079253f2f7c8762c5924d43553829b75da0ddf61eb55c6b67a75ffa5)
(br 93
(br 115
(pk 8 29 0x6dac89dab91ea89a05514a2dc14d6c8ea5c595e8fc7395d162e5c2575256921d5505ba4597dde432e7826020962f69e74e362124c05a292563ef9863f9d0c422b51f79578c1e90274bce2dc694bf9644a93159d8052532b7ea18d877df8385149897ccec96db10b8cbfa7d15357aa2bf538cefd70790eef74d9e73aabe804925759e03d74d6dda94079c636efe64a1f797a1fd66628ca7daf68a848280e2b7a83671f9a58f)
(pk 9 26 0x3b44ff3ec3dee927c193439d864cea501e7b1e40b7a4dd65d23426fce14ca3bc5ba66b6a7514fa1cc72ca8d8c73f7af456e9470bd3d87f8567857c630809d825c6852ad868cc86a9bacf4585664e73b77fd3bc25e1cc6e5eb92cdf92664ed4c795ed3eb39263adb01f1eab3d426db658d71a3f97f39cacbc738fd4bf09b6d7c5d569d1e93f46530dd5076f69638ead84765fc566517c7a2b6dacf1d4394c77f40dbd2f528973e5f7dd7920969d17d2639dd0e25efc517da66fe73cdfc92ae8b72c02e3249d957443b77b6c426b6a1a1dc6943d129d8d84a76a653bbc65c6df833c07fbff5299d92d1ca7799ecdf8caa710b6ca6638f094c7cf6af086556e5d19ce4bbc9cb25191583c771ecbe6347a7f5ee4baef1397e1325996c51084e1fd0cc7fcca5c537d83a941e03d8cf53d01ff48f5f6d8c6b3cadc6458ada2326874a5fc56770f))
(br 102
(pk 6 18 0x1d97bf5667926dd46527e6721f1fc77e61ed4c6a0d2993405547ce69fb7d287ec16fc6bd64b3a25631eaac0f)
(br 89
(pk 9 30 0x1745e8720b138ca6721d1cbdc3c8b7a8c833ca60fdba9076cfb0aba5b3d372aafc148e345975a1dba92d0f5a49f6fae9650e2f0cb85debae860bf3a8e7d97f59db643916129f6dd0c1eeeb6c5f214fa7f25d126f5453238bf564be72fe676b874652fcbfb5d670a4dcc7779058868c0fe8787e416d72876d538651d43b5c82d672ae8ce5d39ec63b2e50c8392d690673a416b3c64e5a51975345eea3bd16face9bbbdc165177a53386753556b956d78b0535df64dd7e55b1ccb8674b36c761e5cbfd17a29af686298d59eacbf258858c0d1ed4ea28772dd623de929a9bb04e8d8a7c6052afeb6a359eaa65c96212b24a8e3c924b1163a361c4b6b63261b2977a99731dd60da0582139263d2fe8f0994b8ae1edf9dae413c784d3f12faa2d1fc3b1f1da683f8bc4a2cfd361cc712cfddfcb37b15b758bd8a120a3d659d659dfb8c8b5fc0cf0559e04d29da3c5e3431a4d5b964700acf2b11c49fabaca265050d8a80beab3ea8a1f7a1d4e8febacd05554922d2acf17fd16425cef5ce7257587efa2f07f8a25a277eea10355f494c8ab43e5a8c5fdaeed0cab22b98e47f58be489492ab884fb4797f3b105927af7ee31b5232d7b4590a87e4176b1f13b7ca7ebad)
(pk 8 29 0x10f109d19c532b60ff7a3d01e341a367686ca615b9feb046a762505eb3ebbd2c93ae1dff5c86ce94cc6a2ab1eba422cd46d0c8b40969195ead34a1929964736fe805ea0d2e6ae3dd23a0f1384dce9932d2ff628ca320a6b663b2e05c423f1eb56560eebd9e5c89819fc62387e65d68d34a5f2f69c342fd70998dc6b93380dbd31dfe9b9deb0ed184a0d85d7205cb2fe5e97b57190fcfb59e33b8c930934a9f7186d67902edab17ed72b35cb7558079cab7f9679ec7b542046d4ed709aaabab7eedc5520f756b3d447427de4875103eb2df7faf6535cab7043a211933eaa3c369fb1426129767))))))
(br 158
(pk 8 36 0xfa031b1fcf6fa9b6fcf143b19693eea8abf30da1955026f0e7e689955d6149f2f0ce071343a42a4ab5fdba8aca2960fc18e1d28f29f1781e1592d11281dbaa94707d33d515af6491a15c54de668992c0753b3155e63d6097f178ac1ae956817d458863c13a55d37aac9f3701f3f0058fea40a9cf2aefa7dae902df51559e69e3c80f929fa532c5e2b4dc34bf9d89f83d7c4fc10a513a6c568f5597c170d1d8953c1ff4c4b444af7eb0e93d4456de013beda2f0781bcc7aa627fee9fe906f2c3d226b19)
(br 121
(br 157
(pk 8 24 0x25a7266640e56c96df8ed77ec39e8dd43e610385789cf1477ed77ef14c662f2c9f5163956c21f94cc2cb94b8ed8a77eea0feaab69905a76360dff8c5776b83197037981ff7e628afdfcefec5e0b1685a34df8b40dcf7fd38c6baa23bf8fe9e48532113ee8ecbdac77f2e896880e57179ae3badc18cb1dd2968be8e2505438c91c3fe71dd5d7fdaf1f068193ccb8d624c18fc6bbac7c7b1d5ee7bc9799e8aa0d7b25a864717884032f1a43e57158f3f5ab21f1f3976cd724d8faa8ac7ad60d944153f6b1793477979d83dabf75235)
(pk 8 22 0x2be9a54678e5ef12eb2ae7d1d092080b29a7f489a4ebc106b58365e0d2b79f01b1b9ae59da4828cf4fe55c05a453f24e53c9cb102539d1037465493975694ba3b496989a33b34c6a655069efe9263f8dff9af6a7083d9c7a1a1b23aa8ed16ebe50ab9334acd3a93a20d97436cd0f666f3d4e33b4e89467c82e93a7ae7e6cc9ff952cef3348be5108bcd744bf9cb5496253946cbbde92350997f9f146afa83419ca82eb0a4a73c915bb0a2d8fc912c390e022dc9ba5a212510f23b251613e5805e69ca82514ff693e872d3978a510d990d4328382196093fdad653965e2639dcc636807f4bf80f140f8f2e53191c655ee1c1d93825ec4cc57d0991c761b63e3d35926bd8685e5cbe35d06dce3c836abac8fda75fb8364d522dd3724f685ff))
(br 119
(br 116
(pk 7 23 0x4d92548bd535b62d7fcdfb42b4dd2338d2ef4db7e2d7d1abad7a94b9df36c95671098c8eeb248da6e05df0ab82dca98ebedd0777c0b12bfc75f4c6bd6f8ceeb1a5d2ef768bce7a7f8a814a4369b8bdf4759643c890e4de7f3429b93ed3fb3523cb09)
(br 122
(pk 8 26 0x210be673ec76db71b084bd426fd8bebf4f90b3cb66eb14e88a62f6308fb084dbc9694726c8f3fcd6fc0cd50fe2871d0e83271754db6f71a56af9dc631a8fc73ef036e99304e0c371f0689d430fe77aefd0af363b877dface336c93c65d1a5f1d54c1fd3d7213d1f750e29af6dbb91687ede037d3bbdcdf6d0de9355ac9bb410a4fdcab4f523781f5ed8fb752f8ce4709ae4a49e0ba6e29063b8fe94bf90e6f86beb755b58f8d2ff19c87ef294ae31d8bcf53378c7b6ea7199c4d3edb63b42c751fd3cbff2c0a92211d94cc69b2b334be2d4b)
(pk 9 28 0xe5896482804b716bb50e9bba46708354da1c5aed72cc71ddf5eba465cc5e3a467dd0e933671de8b44f2f3578b2f7b70818f4d28d9b9364f8fe4db797bd64def8743beec7c645e3b65c37740d3bc14bb36941d5392055fcbb3f24990ca7f0e0ccfcbcbde586f0d159c49b6d48769621d6fce30a3d56ad5b4362f1a1fa6ca4969fa3fcf93652563bf4cab238b31e3b00e0d4897c49bef9254c5a24936e8bf2929c7f02debfc7ba93b54c531fdbc9e25931d1fdbf4f11f1f21c19bf2d730536f07f5582e9f478ed28674f35a2cb2df128315cd89e9b290359c7ded9ee34c3758f8b4c81dafda61536e59a8ba4a5b4c8b77ec2a1f8a64fa7cd84b37241fb2e6fc731a65d9c9b065d16a6de26a6127818d79614cd71fad08ec2152c02d9ee91cc732d3624f6a947f610306afe362b40ccaf68fe9224ca76777f0dbcf2fcd64b3197dc9370ae3514e499707f3586cdf7227f69725335befbbac63f26f4962f0949f72e99b1d5f)))
(br 177
(pk 0 0 0x0)
(br 157
(pk 9 33 0xee00d965fdca8b39ddd0f8705d7a2bae8502c2dfe79e55e71e5e22ba9dfec54fce74cc15de8f6a9caba838dabd62a1d3ea2d9a2a9f80e8f39ea313457178eff6438bd1c030a052f05d4eba73e6cf35e8b734de787ef2da43ffae80ebd53b180411e0dda428b54d15c28cbd121ebcae98c06c5087dc9ea679ef45bcabc8afde00b9dfbbd3d61676a1dee06d6d4eff288180e7795d75ab86c2dc2966df3655a7ee79a7e27b857194170e3e255f6a2c0dfb0521f9b1fb0aab879259cdfd24fc5f9ce8a2c37c6943ce8a78ecfdfb93ff79e60cfb2384c4fa328902a303739f6212d23b2384dc63615d469f59cabee3d9bd3f84c8fb621f72cfd3e2b10a8c8e5fd0b9991512c3966bd7baa690e4fa29f1d851dfd337bc38f4c723933db27a6c17267de7efc4ab465b5e2971432ce3aa0c768f279ac921bcadd4a73d957336d85bf28d97990041b034a9f8022b15e6673e99a619f1c50c6949ef737f3ec6d42d154fed34fc02c5ed21fbc5fc810324c425599c7672c3b33d1fdfb15aa9cb3fa664716f0ba262bbcb2630d805ae9f9a6264d28d1f2d48b46a5f)
(br 151
(pk 4 7 0xca7d0fef01cbee729)
(br 95
(pk 2 1 0x8b4fed)
(br 155
(pk 4 13 0x3958556531d798c805cbf77d3ce2c6a1b)
(br 115
(br 173
(pk 6 20 0x192ccc56a74f8492f8d9a21df5568f4a47094fe98f69fdb6a339c9689b66406367fbc4253ee70df69a7de668534d2f)
(br 163
(pk 5 16 0x38d2279920c47ca5c8ede5434dbf64b09bbca3157ad5)
(br 176
(pk 4 9 0x2ad566a6659c94541ba2120ab7)
(pk 9 37 0x12405e71ec36bab715c694da3fb4d7a0177b66278587733ba9c73bd21ffb22fb5e2c131b6c0273d6e39b04ae4b63cb8c3626b9c07335d183543c9a3fc3c25cf6fdb9cc1b386eac4243da6fdbc5ceed0abb252814edff43a0431bf6d99bf92c36b70c6b739fd636bb402037580fc15633ffad76480c28e7dafd9a64973d220177b670e1e5bfc3d3fa8c60c9e7cd0e7ff891daf31e39574feab4cdce7f95eabbc6523c5bb4dfb7b9dd6710af7d588492810afce19575b13522947325bd10f4a691285a2289dea26348af5e255d2c3c96c7325b489575ef7f16fbab66349cf7686dcf15245ce0a878f6eb239cf0084a2aef2b19a2df66eb0d8ae65a2a3da7faa015d39e12ef5fc2ac906ed1b49f634550b06592ab90e9476c99990fd62b84eb83ba1d675bbdcabdb9236a8ae8ae8a8048e13ca05727fd7a9b00a7c26054fb69a7f4cc251539c2857cd5d1ec4acdef71a3f843c28aea725b02c93be8a515bac790ef3a4c0bae070b7250b3f124fd80e66d5e8ae9dc268929e1e66a8f6ffa7e6f0fde6bd1e789983493bb6dbca87feb753a5143a232659495e92bc5bca7e6921e639572cb357afd90f636bb94029fbdd4ee72b81fcf650d0fdfcb))))
(pk 6 18 0x251a43fe9f99743dae632bcf5947d53f9fef543daee3aa7d6eaeb2faab8c56f51f80b3d50f550a10d0c697fbce610dba4cd245606d7e5)))))))))))
(br 134
(br 121
(br 152
(pk 8 28 0x879f2a8bdcbbd0bfcd8a74f9e317bf52caac4ba56c2265ba4efa64f8cbe5a8c27ee2ad19dc0e6c5f7b823b6e332ee909a9937162a9d7befc1bb38df9d036b1cbf94d9cbbd749ddbf03c27ca6cc7fc1d9b7fbbdd38243ea3b91bf59f963bfef108a7c6294257a26ae8ebbd678350722ef61df31458fb121faa36552f18a59cb2f63f169f9259f7cc2f3a8b116949a5fa7c257cff3fd2b9c25dd82db2ce7c92aafd34d1f9a6c597bf304e0e9b18bff1f3e74caa65b8f965eecf3cdc622c18710ffd7fb58bd8f5fff7dd48b21735436f762fda16e33dcbc26a0fcb2a99ca2e3c29f12890a4bddc3b36748894d67a3c698f8e5a9319f74fdcf1aab960af4fb3629c52ab1196db5509c38a7feb3cfa227da375bd5168f2b)
(br 158
(pk 8 33 0x2bb2f15072c84dc6c4428b35d4d0b1a8f18d58c70e4594a3df2fa9bbbc188e1acb491881decaccce5a5f8e1b6480f8d88b51547a16a79f5e90f3f8ac3187012ae7e6bc8856ba072adf26a4df78ef15d885003c672e4f8ea2c17f75406211580ee955fa8bd9e2158f5825ab034dc5bb265bbdf2fa0a643b20259ace26b042636be5d6c4812fef5f71569b3e51fe9f4f5da74c5af4bdef2586bd5c7189c7a3)
(br 162
(br 105
(pk 8 25 0x458ea914c75b262b3be879d345e54c3a8b7e5100f2c87771afcb31b490e0a59a88eb740721d3f2463ec5933c871d52704a643de83f051d50b516fc07499b37e6fdb37255ecea8427a72c04d9c792c80e017ec936cdd3baf5825347ae5fe87108f7086cf2c3d62fa5a5c94e3f7d10af5362d6b02a880e9f25497d29a1f2eb8d55d603848a7c56e6b96a6c014fffb0452ee6b1aa3)
(pk 9 31 0x7f9a756269ead94390e439d2afa487210173e4ffd2acc8f54a667a2abdab6cc0221e586cd512192b066acab03b10bed6459d7b9977d0d5337f84769022155e59dddbcb10bcd41db6639b3e212259f4d8149f3cc39648ae08953fb315724431e72ee8ab6da3d2af41479439bab65365e03875b3253bfd828f09194943ace6b3ba6d26559581556875317b523ddc8948e03ae8c8aca62f72c9f1ab9f73e8a65e87c3447ba6d573edd49b3d8757f18d6e0a2fdc9cb6c80424931594c7ac54c98d18478b609dd0efbae1d06989ddd26ca8d8354423663c5b9b2a60df73de6c63e6192d02e143f5936ff72d0efa628ad0b17b964a79a3a490e2f4976ae8eb7447b3ee9af643c59f46bac1bfe2381c217d0a6dbe99524dc790f82069d531dc593ad93fdcb367093f72052cc339482b11c6a61dfe92e914f2d73ee34dfb47d9))
(br 166
(pk 9 36 0x2e916626adfa9ce783e8335ff35cd9d977182e3ed3ba938fdc1d051bbd80e21d6e053fdb39f558f2c5bf75a44ee31ba43b9eef16f4e25b038c43f350d5daa701d567fb9eba941aff89ba1ffceba4755d35cd81acdca7fd0e7776d118ff9654e55c4bbaddeba3aa898f9dfb4fe859dd670fc0755a1ddb839da7f9adec4dae83769df06a936bdb7e6ba321c7d2fadd1e1aba536bbdc9f6cfb425deca61afac5823d8f74b35ff2ac7e7bd187aff8971d79ca4dfdde5931a448b9f3bae9ad0f365581f6c7fa932558697916baf76097ea32b836edd35e835b1194da1756f3148d188543b5ca6292f26fa41ba37b8d6e42fb9ee44b0ea30fdaee920bdc6a3afabaede589b189ec6dacda683f83f0bf4e73ab05164daedc8fabe8bdfb8cdbf7ab7a88435afae426ef1d5557aad2fd16a65395bb38d7e635ff8697b7b1f6af964b26c375dc7)
(pk 8 28 0x1be8ec88b6a8acb489a338c891004c82e35768b584abae967fc68d2ef15c5e1fb4c56d2357b276906f8a8399676565745945541d8f922948f16f7157ab11d8e871b38464f961d314923a6ba87ef0e9496e8aae91d0e8b552d2e31b0199589de3efb8d71c7ff3eccf7619fc71ef453b11597d54368596f72189b2f962b66efe769af5ca68ea35dc8ca0dfecb48f9254097e4710bf1cdd526b278424f098990f2b959cfb0e77698c8749aa317c2c4af771c38ff4651350eb97a9b2625744698371f358e91dcec49487499ea565f39ea80cca5d3a90ffb006f53f97ae38cf3f172c25d78a458e9b9c3442f72914ae6a954e3d932e6161c74a6452562ce0f5c511aaaab7a884be858cb5ce85)))))
(br 133
(br 151
(pk 8 25 0x248c8b5de4aed2b7f496f9378050e06c962bbd36f94884804f9009d43971df61285246494eee31588871eadac4da5c708b7f961cb088aea8fcb8be68cba9bd75c4344e2172c69fddb1e45775aacfa64ed922f2cf9b2cf38fbe17c95ae91b3d250edbba13d9c1277c8b7978a9c6759e299917a4b5967a58a62b4db5d671137c34e93787dc2726e4a34a782b90ca1cdfabe5)
(br 152
(pk 4 9 0x1492d8274a61d460117b96b9)
(pk 9 41 0xab08a44241567884aabbff25e21223e03a1c9310f369415154fc79758c844e9f6ce046868c1ade15e98354c11c179c7be4d972822a4e5624965957ee7baa92cee87379ee1a43b7c0723acf1e54a3cbe771e892c5a7562118a8f9d3f59fe8c7ac3629ff29be4d9e32aa3dac0a5565fb1628d66cada4424cb2ccee26f1885677c8f4d951af6ff1d35b9cff149a6b16fceea74daf6adaa357d1d72c926c366e1564f1f793f44e7c7c149418abbed9a1c679620a6e0a3ce9f5076fa44c54213366378ab443f64957da49ba7d6f17bbd464dc5f93ee314b27fe582e5b95c713629aa0664a973bddded372d880fc601516cc8e2b4553f29b9414d9b901418fd89bfe6aeaa03b1f45b7ce56f3192b17988464673ed0b3a77045ad37608bc325ed5a7d84d16d35e7549bff32dc671b58bdef0ef910e22a63fdda75040c839285a7e73d3fbf6d345be6e41d38d4c8ae5be0d11190519c878b7cf2ceb5c8ee0db2045495924df29c3a7e03b9cff9114d8a847af7248d79b4c4161143bcdeaade58113a827fb59b2b97c9dc57b6149bc45cb470e7872cbadda75bcb0482ef1794ceef95c91cd98f38fae01b147e1)))
(br 143
(pk 5 26 0xe58e8563edd5ea5b89de66b7d19db632e351a7d56c445ce871784805221b51)
(br 96
(pk 1 0 0x9b)
(br 145
(pk 6 29 0x4daa885b7c6a37a957df25ae4b609dd7af972bcdc700e4bfd8aea1c021b75b7d72c2415105)
(br 71
(pk 6 20 0xc54d8d2ff1959f67b953eb960a6dbfef0b8f49efddea8b313e81bd517c61b3e86e482844822f51)
(br 116
(pk 8 25 0x16943c93bb1457192382acf06fc1afdff558a338acfb3d51c48d515d8aff09f2cf543f1b10ac9a128c917c6c53ee1d243aabcb0ce17ede77b4630365863da73dcb1a052b90e8e0301bb4ffc587fa2208979beff21f7580e23b672fe409d559db63d88e35deff6b0bf871eccb310d72834fb82c2af62b7f9e7dac521c44d62b8bdb6477cbbee4e385c90af60c5ee92cfb6f30c6b953cb3acac7fadf8df2b3c1ad6471c73177a8687fbee53)
(pk 9 37 0x4ab3c9dbef1111e456592cd757a0ded79e03df2af3b6c571bf035882f9888f2fda165f4fc0d0363c631e7eb24f7d5b14f32f01f2caa424718fc823d201ace229fb9d57e9f5ac743ae598bbc876f8315a44d6b88ab2ac3b14f5b24c4367a44246524ee6590eb8a8de5cb2e79b2a97b0613f5bd4264975b96136215a3862e79b2dc645725495ec5c49ddae58bfd20a475f893c64b1715f197584c1546b48b77d7ab145776ba684aaad9571f044b89298bcf6c15ae292bd828cef245fc80234e36b50c75bc0c434ac449475f3d623d503e52a98d1188928762d55ec7a75ae232491aba0106477d35b947457ff0e700f578dbcb7550c56598b388546ff2cc57c7abb7de6ed2f8aed98be4a7e012380e6ddef92e20aa26b72dc85fe9317fbbc0d245eb959c42db190079636a58471c0d7d359ddc70b7fa53c972fbfa49fb924997f9258828b898d9e52e59fea59fca7488972ef29759d8c088220ac5d234b89568e2137f58a50ee70fdcb24bac3f5f10926b397f0f7e95b29831cbefc249a2439df7))))))))
(br 133
(br 152
(br 158
(pk 8 26 0xedd24b602cb71e5a6596fa7c5625116bb141e4bdd6a2ef47037c5d66fe3298d0f3ed8be4f25a4c73180e4b239bf84cab84555c62b629f61751ae3b6378b8cbbd67312e298e0981cd7135575198a573f9d2f9a70794b227cb156ea225138a7e8adc6633ed8c3862933c75b02a23e7777bf685b4d3e5f51be555152984404df98a8afd01c741751488aefdb4c34953f14b175aeba469a57ed3fef45)
(br 162
(pk 6 14 0x9fa717b7c9f71a905ce45a2f62faa5309961c3c958be0721e893f948040ab6cbee3e582f9ff5ce5ff86555a304e72fb)
(br 186
(pk 9 29 0x27aceccf1e86d967db698de66281ceeaa5f8734cd707de77ef9ae9e4fd8f18d9e5853c66b7993cf632c1e3650e942907ee71beb4c071a7c635ef47f3bee863f18679bf9c78a3e94c3bbd4e8aafc394fd8252bac4951450743c9fc6b48e89fd5474072d2a0e4ff9e1e3c2b29eb0c41e3542dc66f293b8045e5f0d8d33bfae58ea38e5f1b6c565373b7d8a9f8c51c074f87629a7ef14c783b2998cc61dcb5a4a74a53f584d252d2ee4894d3e3919c0f251391c0c74bff7a225350f1cb97fe244e635758bc87e294bf1a9dbec1ccb9692fc95544743b4d24c946b07a9d82768f378ef480dfa6c874f70eb263137fff2a927cb11596749a676aa6ca3fa2a02d1cfa539fc21cff40f105a91cf23fde7481fc53a77e6f63e4f0b7873b0ecb4f18f0a61f5cc287eb27f3be1e9c4ffdef15553b0a8dd39d3fbc56d1a98ed9a9d8a8a8e77cef1aa89b2a72dc9e3b4793974a54e4716b0ff9de39e3be2c391d41cd3a2ba94ff3fd2a7f21ce417733bd0e5ec56c520b45479dfae29a390f4e5e115444e3b47b9cabbc5dcdfdbeff758e40b3a5de772dd445adf7f8aca5aea711415115fea2471d1cb65827b93b0a1fcbf9)
(pk 9 24 0x6f9d92be4fa255276a164ba62d2dc5f0e18a58f0ec63a3cbe7f539da5b8b5c647a5b42dae055fbef128873939e352dd0fef1297a9dbfd21d2730f3e0be1dd22baea7ef94f8b54e1d1da5013c51ed31e5dc62aac3461b37b3977ab4d70e597ec26c225de235310e7a8d55861cc4577efea9dd24fdd3ba28733e5cf15ddaab8b46a63ace7747a8d75e3fe43914ac3dfe4c67201e9b8fbcef2a83d70d9aedfc06262ae9e60eb221ce7c41d55cb452563bd49b2e9a70f1d7f9ff18de24aaa3a1b1948ec54669e1e581dd38ec39848e8721e7e9121f04873907bebe301cf955cff7bc1b67f8a1dacbf643f897b2e88fdf0ef1622cee42f1c8091fd3f2c8f255de2fd89ac51c98ccba372c2f056c777f2984bf3f78f23d3198aab832856a4d93181f0d87038d9c278fec5397f2dd6148c7ef87390575d47b9c7a2b55fa25c76ef00a7e03bc5880cf9fa4b1adf564d54aba7d41f08e68c77a7e1c07313a0dbc52a2d1))))
(br 158
(br 137
(pk 8 33 0x4a3b2f2089ddaba9b0ecea9b3787e55cb31eaab1195bf07eab1e19c3f9e35a13a79e7ed22551554f98e6e054d83fa7d5a328fb261d8e736ee23cce6a2a4db352c2bedfaef104eeeff7077a69fbd9367dab79a38c434f369bb57469887dd1eaab6bcd2c6332798d12fe49bf3cf951cdfa19ef450c81d7e8cb13b10be4ee6f4dd82ed77bde84719382532fb85767fa2fd5649a2d82ef4dc2cab0163e788b300fd3d50dbf1675a559de84f7aa009ddbec506d5fc81fb9c78ab736b1669629b79568a1dd2a44b2cd37b4d24cefa44527c67a68c0d59dd235f9a3fbd4932fd5bdcde213ed56cc9f8f1e7f52b7e0d27167fa450fe7d1cd08de419b0ee1e51a7ab4972447cd8fa729b3b0c9298d7b79966f16239f9eb691f56ef06c95183)
(br 122
(pk 9 25 0x2a92db33cb8d12d7953be98dbf2f68e5eeb4e84cbef303fbebccdebd8fcf36fd5a1f831f637c79356f30991cf4922587337ad3f4581eee0ea6dd66f4a425ec8ff20d238bf0fa980a2f79988c69c970e5ec3f6cdf4ab3d108a57cde798e8325c901d68a6ad079390e2bcc396ed31d6ce6055289475398150e56564ca0ed34e39a0e5a694f277d11db7b2ca880e65c937cb2019b12d391e3750afb19d8936960ea391294f34d36269e2a9c970e252f5101c444a3166852c94c6a9b5d60f58944ac427ef9f895f49e256f188d1f52a995a7219c1404510a07094cf9a1ca7e77e6c2c33a3e4815258aabd59f43b40e94221f8da5998c154bc44bd625a721d4c5363964cb3ecd80f758d2597f773b0ab7780734b3f4177c845aba2dbf0d37d6605d36a7779df0e743b24f7771df48873b93754bea49b0a8a904792cbadf253149dc14cb1ec0c22eb1a924f1091deee92b)
(br 162
(pk 9 26 0x114b6c3a6d4ab4b203ccd8f335676fcd6ad608151ea8d1e3a8b3eed29ee9efd24fecd5329c87474a3eccd325902a2b50bf659b10074feb11f5c35e9f34c58a054fb5080efa9b00ba52c22bf614ba0235c2991ae49a3c8e8a92cc6f32f770cdecbbd685839320ef585cd1882ef83ce6d11dc77eb69b7d287235d2b197cbde68c6cd8a8733ea2e939bacee8f3ccf33b69a844e5ee3dd25b43fb5cc97b1cb35263dc76f625bbbe31914764f29804be50a0942c4ac5e01ed74998b353e1463519b08437b13b2987ee31c83b53ae9b3eef957dcfad7067da27ba3d55146feb3ef4ab61db4c141fd5afda7d9b2ea720e9cd930ea2ba4d68f1588b543b1503c77208eb623eeb7ed154fb340f533ac8af3d7117dc39a28f0e34451593c7a270fd0b03ceb52df31d8afa9b51191e6413b26c1e5b63cfa6b9f608bd9dbeb7c4e743abda2bac5dc7f5c777b39b7da5d5d475b4540f69a6b13bac56e36f25f1ec3b6f27aa9daf3faa61c149d94c4e1a8f8704e9eb25999bd607a6ddc6f83df4039de98b)
(br 195
(pk 0 0 0x0)
(br 172
(br 116
(pk 6 23 0x796663195e5d4deae326e1c671341a9e8f25a9d42f7031e83b0a4726eaa90764a531b7b11c763da6d0405298d3a051e98c8ecb)
(br 87
(pk 9 29 0x2784bb264fd64c04ed1e920a695f4653f512fe633b479e3820678a93c495766c3f7367500a855bef563ec1dcdd589a6fe4fd665f84fd692a12b34df495eef31934d807f175a291496c1528cf1b4d2fb34a3eaf27691909e3cdfc7ccb334973bf9e4c1732c8f3c14aad08e4ad34b276bd964e452425fdcd3e9e48a3250958949c32a7a62fc96631dab66c50b34dea7ac3232c96768f29914472b31dd094e6326f037bbf64fd34d85631957e35091d488ed63a0aff63b1f562db1e2b1d9f766cd41125575092c4e6f32c2633ab49e531d1d8aba6d1d37399cc38e3925995679c79640cfc7531d38d3c4123ea187249675344747a58e687f12ac157e329390ea3aac81872ae3ce32766a874c1e3a3d6735d5914ac7194f4c04fa4f55a85ef5a15d63d364baafca75671d532c3187f7993b33d78e1df2e79cfc3d4e2f55684cab012291f42667c29a2878e9a66fd1a9661d47e1af6b7c47ef04fe2fb37d334ca0eb373337ac459b3c40b9a69514f107b7c32f4e1c2ca295cf15225d13c6cf854f31c833b1d6771e47cf85)
(pk 7 27 0x3f79a28097e1359d24944fc39d4ab7d9b3efba2c5facfc63d9bc56d3c7359a91a6a93d32e1148f9f23fd3ed671ecde5f943c655e8c07f360f043d4da894ccbb8c9e33d68faf79b495ed82ad03df8648f439ef36a49c453e819bf451f9f6d6559140274fa4fa461c8f7db054249f7278052c598add5f58e375d59d70e0f)))
(pk 6 15 0x26c51acf425df73ed3f4857eb608e925d6a49f0e70ebacd329b7590e52132ad1d2b05bf8f0ac8f3a96cd87197c8ac574dca665b1f32ebd8d54e9bd7))))))
(br 162
(br 151
(pk 8 26 0xd75572299866e7dea24e4b4c1fa4a572fddbf1be73fa35e1e53ec59cafa4bb38f5772cc0e2b5cdca344ffd194644d299584e6a519ca3ccd1925bcf00b948a49bd49524567613f59ee6bd71ef55240771b4c2b47c549359c95ab97dae3ba1095cd0e59b5c6a669d84e65d63959deae583caa71dcaf53ee129b570d47b5dd6de1907135b0aa1f7d3e439c80e3574a4e612cfebee19d4ce5a29d)
(br 121
(pk 9 35 0x212fc39c7159ca148e32fd47b8d8229f965305b9397ae7d393959ac16fc0d0e768b2894c562f3172c393219774792795ae0397b4a49397dc28d7aacee58ca56d9a1a2135fd47bd4bfb6ca649b1f45aa8ceba7bc3b073ea3b0572053b03c20dff07e397f70926395556a49f6c13ef1a3ce53b7ab5d168231053c33e8f6db8d1fc4d1e97c7eb3ab5fe390320d19eea328c32a2039bf8edeabfcd3349aff056ae499f5f63945b5e6c61f310b79037bb5d83be8737b1ea73b68f358f5394772cd779d528ff97b35b7e43e3f4e1b7aebf4f98929370fb7e4772d7b1a74052b8f6bd81feb0766b4dbd56755df814180be6068a9669f2f92aa9adb68f0cb8d4ce5bd81588d35cf405e5c266b0bd544e87d89a3297e0a0c0635e64776b1f45813cb8474c79600ddc751dcd29a9d36db61ff1e6a746d90d9aff34c419eeb699562a5a472d72538ee4fabe71ff9c6d68b0378c0277253b073e6abea8f0725ffbb611e8b962b7f97cfb00f283f6374c961dcb313a4589689948b0b7e5969aa53afbac0729d0ffe459944bb6197feb94e325e6324bd8e90ed3468acbeff19321cc9fe7a8aa9d8a1facefa15fb8bcd61ddca3c0c2a9)
(br 116
(pk 9 34 0x34f3d430e95be3bcf699dc568702a1273ccd6fe0d1c46ff97924c052981bdf7c71d17c99bfd071e57e335e78eb61c6a6815729a870939e3c9e386686f5b7cde777b99a0d7e2b31848f259fe386fcd252cceef32394c25a66b0b3038f2f7698e494c6777f885e66b0309298d0e41750acd79e4a8aa9dcb0eab843afcfb3147853590e56338ecf7470cf3ccd6f7159ee8f8205f8d1d6f2b66350b95e66b06791d8bfd961e4530f54029367734566b39e9f69a1e2d6913dc718ed80b25b04df3c1ca08c849dc958aa739f0e43d538edb0695cfe378fb3aff43bdca6066b6d994527b8538e59aa9c6d6079780ab29fd3772719c6d921c329eff569046abd9b2340f17ce91c5fb3794d35a452db32ae7963ace88555e5de672f6cf71d32f3e8f718873a76773ddace53d34c1e4fb7c14766b4b0353d0e0adb9b1a6410a9f4d95b318f40f47b8db6aa73d88ff5f9dd7b158ec180fb90ac14bc3a1d874fb3465fe038072b8acd66d87bafea9eb5760ef2e658ac3de36fd16f3194c1dad3d1e5ec18ec2b2f34c9e145faa8ca65b6dc6c54c9)
(br 160
(pk 4 13 0x87aafa5bab417611aa1e498acf232d3)
(br 106
(pk 8 22 0x874de68c20702f9e0543881404879fc5e7df299a25996473a87fa9d7c64fe25a632cd3c32465c5e4e2ec924bb90f149cf4d5e61ce5010bce592531a616311f2403c3ffdda613cf75a1e1f9a75a39e7a7f698934f047775d14a6689fde7e1493cfcd875101f6669b146a69b3544f30a353992c6716967da518784b0f7443fec258259b7e591af58ca6ce390ffe7205082c5d3396ec3b8c76e9a9c040aaa6aea1f4d8a7315c6ac10365e465391bfcd8abe699a054ac535beb040d75c6010387255cb48761326163004485d0ba615c0e9b00ee6a743c6f81cd7846701c798c33e6b8c64264b12480cc9ac537b1698d8277b90d3a1f50c5dba676ae40c5e7703a161462277f9df8c253fbcf512b)
(br 164
(pk 5 17 0x18b8f3f3638e82f77ecaba169fc5aa2cd5ecb37fbb5726b)
(br 108
(pk 1 0 0x29)
(br 96
(pk 9 27 0x14ce9bf81fd67da8427d553fefa067facc935a4b62f1481eb231e7f21e3b9156ce6a88172f0be7c32b203ba63bb4282f29854f91f09eefa62489f34592f698927d250f69b05daeb2f959241a6fdece8dfe2ac12f7a6db3ecab42fa4fa781b152b2f7443a32a99ea4f10f18749e278ea4ca42d6392c2c38cd0effb6c2b8725b7a8ca7d9e414925ed30f249272d20abf366129b914d547971bd40f01c2572eb4715adf1399ad6b39bd7b2976ae7df32cd82ed1b374f32f7592ea9c729ae40d868c4f59c79fda335954190f476dbaca621e14e9f4a6d3e30e95b27a845a41f84c2a127187bf829299450d191c6aa7629281e06c2c651828190f138ca06ad19364eacc194db8f345ac2d325092ccf414f58516e2d0d608f2c57ece7b8c656d877d8dfda676ad2fa2f35b6cfb62b053e9b16aeada631903b1)
(pk 8 31 0xc50e49bb415bf2594d3c2b0ac7910bcf927734c04fb464724d8aff511497c936d8ac9eff1386818ef45e788f99a06a30e69e03e0db662a4b68498a09f70c919ae60f26c024123bfeb462d93eea8ff51921b207fe73cd0b6d5cd4fb752cc0ab04e6d34fe329f60667663782ec227b67ac0780f29e8cd8bdf447ccd1c4abb4c02129f5c89bcd8726d7d3fa9954a4a362d675bea6d4585e7ada87bb58229eb37f569f754969fd3e859ada6793354c937b3dd1d72622f8096607e31d25)))))))))
(br 96
(pk 0 0 0x0)
(br 160
(br 174
(pk 8 27 0x798d3ba9c822f35a84b37bbe49e06c7c64538a75bbbb2dee322d5070487f84faed291a2f518ea1dca87559ac2639d30bdb28b2094964ea69db4e7d94f720d2b620d3c79464825a75d145cbebe5568a4f439044e078e8c8f6b43dce46bf963e8b2b6f3dae8a3951469566b1b519e61a6bc2d2eb9378193c4ee3847e5194b4972abb9869f28e47462d9455c8fae3959f59a4109278d476b4e6871381fdfc53dcc930a2d8e0ddf06a4d0f)
(br 151
(pk 7 23 0x56c938e56dab8f44e6104c987924742d8bc366b728d46a8d42f71561fc643f058a251c77d12723591ffe959c6d3f7fa2b1cb7ed5d166b59d82632512e1b508ec89f5bcaac292e7192515c1e03ee40dbf3f5ca3a8a1dd7)
(pk 9 29 0x157105fcfc8d10fbb1f1b23dab64716e0dc7ae6db9d0b016e5b9096a6991caa17bedcfe0d5cb2c065cc933805959b7460d18ee6890b8abe86696f24b2f9523d91c4f09e27fd222fe53c493be946ff2d69eedfc13b5b22903d5685b6ee5f4fb468a97346a9be04ab7ae4f37fe4df6b5103c457fce897cc3f48bec59c6a22b6d80b454974c3da840f7b93dca3a4a63623e84f55bbc25e797ed77af19f41904e54eab249256c15c91c95cae3804074ed3238b7ab59c1fd51a9dca7c7c6b6fdeee5ad34e2c5277f32e68380d54350b1ba2069ac6b06912cbb5deb70fdbf1ac93c5230e55a3208bdf4913f61c6a86c1b136cd460ddcbc4a2940ab121f310d4fee351b4de6e5358c683890f33271b128957ab628654a18eae4fd5ca8daee3892291a123d804d929e8ff9d4534d461223e5a515008eacd19475ea9fdcb3f059391622f7cbbc516cb94c97f71857366a8c67e367fc4a0d62e538e411d35bbdfe240d1de5925125b94539b7d838406f67da063a8f22b8f63b4e60b8d5decd3789715c3672e7944ca0333b09dc932dda62b0f3230f)))
(br 137
(pk 8 28 0x5fab38cd7ee5f9bc761059dcdc8a22f99bd1609bd850eece3397c3be30bcc8f5b6530210a8bee718ec9bd11c7838d983b5904944a5e1149be603694db98c6da1c6ac3b4ddb6c1c67298cb9d16ed7bb8fe45101cd30732c1bc6df0532e2cd097d1fc1e98c3515c61f8d83fbcf38dccc706eb4424b7bc9216324a4b568053fbb45ac548f481214be4dfe45a6b5ce326394d9adb19dd3cbf42acd3404350a05f2e1f92cf9bd9d9369bba59a635ec9b98ccf18a2bf5301f0078fdc2592e971f6fd77815ac9c45fd1360a6584d42c17698b35de499adea761b64bcc9d56054a3d8b3bf1ea78d6209d917fc2b7ee4fa3068011a9d8ceef2726ead461de28b5fe0c4fd7)
(br 118
(pk 2 1 0xab4fff)
(br 151
(pk 5 17 0x1ee37227bfcb5d42e53bce8757e23994e3f509aad2567379ada645)
(br 122
(pk 8 28 0x3364bb5f8ec2a4167d8858ab2ff3fef67abc67f5c8ea599892645ee6f7cbf69f804a61f6b43736efa249669e7929cc1bff125a4650cf5649f50264f195bfb0084c62718906ffc27dfb2f2215d3b4a6de2920ce21409bc35e73777833fef34abb9a27db141b4f3cb35916b144bd5e5c7502a62a0efdae426015f9e33f025ca24acb1ccb4fc94913a9fba219c714dc9bbee1e7f3c4b2917fb7d3f778ea350da6380bed5c8b4fb01f73310db241b167ebcf127d1de52443b379b06d0f8a14ecf2e07b7e39ea435bd8754f72a2a85bdfac7df747)
(br 157
(pk 7 17 0x5d39ec4e69f5d76a901835148e5e053d3fc145aed5d05c5295b235096483cff3cd14ab0780f0b9fe0d6d00f8974fd88a9407ffd1338df168bf2f1a8a7bc2b075cab35c6fb86ba2ab364de07ed9440dee1adb22bbc42e7c45a356d7e3)
(br 167
(pk 8 22 0x9e060d64a86537693f0e310a7ba4aae3264907ae29d5c4f9b8750a6b6094c8e4f78a6fda9109f266cf2e0dc6f95ec3ac3929da2a0502cd8089eba63168d4b33f7da6b1fb1b35c3877c46b339752b4d56a2a06f7a2028c64b04936d2504aaea473f8d5ac7c2d9b22d379352eb2e1cf93363b46af912f1ffd873d4bc46b161d65da69ac0deee556aed12ea9a286b9d068daac7b9247117e45315ef64dcd735c9df89e4e39edf89d5a6c8ae09e33ed8a919b1ad87c7316f233a6d150932364ab8081a1b92abf52489824fec96dfa6dbea46cd972d1db)
(pk 9 27 0x38df41b345b337f1a92f4e6cf10a3db95ae0555cab05eb1cbae1b2c8cb074d9e4db6ad7189944408e89bcdcda4edb605eb6cd3e55dae05511d9afdfc4e4d8092e3e9d9a3e0594d02c2bd1f3be55f9367acdc710fb0e2bacdc2b33cecab84beb877ca4d8f6e5a322488813b7884b752aeb3b18c69b836e7997508765e351c7856ace32b9ae59a1cadf880feb106af6d8fbcb9975092c366b37bac0c260a1face01cdcedeae5ad029a67339ed743fedb34f8d66c0c675cf4fc393df8e13258766e2b8363b0a7883c65fd25d50e0ae7c1c03d06b4093b04f189ce782a59df5975fc93c5363cbe966592056766a88c8b9750c027a0cb7a3eb680567d3669d96729d734c5336db870ebeacc50f19ae1556dbeb0a7ae266b88b71e1537d4bad9a599d8053ead72fa9aeab9e6fa3d9f6c1dabb6dace3f747157244f2fe5335f191cabb5c26eb33802d2e3560a2a73cb30af3f6cd9a028498c02053db5d9ab3a39370ffb18e492223c3db4fadab623f88adb2e134752402fad35ee65d0f8addef070766ae751dca065ed5b3b549970b9f5c6053a9b0087edb3d45))))))))))))
(br 137
(br 127
(br 121
(pk 9 30 0xa376a9c7b628ea598d2192f07a9cd13e8d94d4e5fab5525c945811ab773cc94adf7a454584360dfd79e56c2272e5253cdf5e5d4e12590daf84c4265c82d8381139a347aa8502864bc5a7d08e298cabef2c92d4e5584b9d2814ec04ab26fda592dc645ac5539dc592f748d3672da12f9a2cc60adf9464231c7f29ace5f390e6b54eaa4b6bb947b7b05f44ace776a49640702d11960ba59a3b8e4bd4e34bbcc6346317a3916110e5451e4f7d0a08d1aa928ac8ec424fd394dd7b60ae54ffe6ea072b6bbf84b16acfbdf868ed8f95754630d73849658b4eba41f30e46cab2f0aef413e502836760fec51ed2423ae62d9c1f83ff31d996bd8f4567931099771868351532eb3af62b19f5d54a3ca72efcd3d37e8358fc5879ae6af7ec7dbc95b569654e2b099f63b71af47d8d7d72b5cab8b17ddf553f96550f7f259a7d7a3cbf7af63d5579ebd1d58fd5ada55e502d9c96faa3b3c513cc73cb3b27aa8eea61c88a3c36b3d71)
(pk 9 31 0x39ab396e92b052e22fb5c673d22f5ccba9f8c5f1f9c767109242256499fc593522c041b225c46b9c8d827e42ba139614ab08d1fa15d0c0df4d18225c44e7771805fe13779654436a353568f92a856f09a8f29c6a108bd708f5ab7df328946ade6c29173b5c14beff7786e3c3186c26f9516282b343186dceef6cc790de58ae494d3f396c4c2bdbe4fb5088356110509eb4e49b4fd245716f258e5b7971d7395f2a18e4e5ac92c4897751a7cb6b956de4e44ead12df2b894234ab9bae44a5cf2c6c2fd7b1d4b28ffad75692cb88d5f231e2f498ff7a871622cf53950b786c65d8c8b0122c49f2b895a8e3788b5dbaf994b9d8379321a3d2e2ad1adecb20afa765f59d46e9b3c7f98464f9724ee77850c995804244a5cb7b94a5d4e4b1e86b5cc77d093b3bd89ae63943921ade456a67c59cb2f464cecc47b6b8885cc962848bd846bcb3e7fdf4c760e2720b558c804c4bd3baf22b547965eebbb402ab608f6ff4f9cfcaf9259cec435b917ac926cf1afcb77ae215745ae6222ff8f4f))
(br 99
(br 121
(pk 8 27 0x34f2c0fb6d1eff006acd6c21b5dc96bd4fa6c359b89e5e7b83f96e2f47bce48731fc5fbe79422212886bfcab2535c29e7b665c3f7c94dca052f7b91c4a4271f49c8ace95c571629389284414d6471d5e5d7a6b8e92b9972508fb994fb71b9c32e6553a09ae39205ee7dbcb91cc6abfb13f1f2899cdfc93e47e1a0cfcbe61e867e5abe5af9f28a9884b1f00a4a892aade660e1da04253e5f956f3011c6b3e0fae10a39e63f3a5cb0fc02e31d6d28c4812fd3f9c7afe5ca2204062a721ab9e99677798bf5c0b4402471a4b157396bf10a9cb5a42f282549ab1db5c5a729fff04a6591fcf969205e6e9f4dab43496ba3d718870a3c3f6817f9dc02ba2d6287e2fab094fef971a4493d3b63e75d71014ae9b00bfc8e92c3546cab23886cf)
(br 113
(pk 6 15 0x2ef2df234dd72cbcd79b902210f7a493b6be3287c5397b5c180c07248e0aedb3c9b8fcd763)
(br 151
(pk 0 0 0x0)
(br 145
(pk 7 26 0x1b39a4bbb2f36635eaeb0aa445cba7f25698058427cd884cbb0aa85e67349a22cdecd4ffed35caeb3c2727883ace017cadad32587ee776b0b82c75378ae1b0a2f66b56722b0fd833b7f98d56e74db5cc83b39de48e198f)
(pk 9 37 0x788be3b648d58bc6e57cbc45602c8132d0f00ac8153e62a3aaab084ec51abc4ef961399314bbe22b77f568ca2af2e0fe270175c027506a8af2c75192df345a0c06c72ecd856aaccf1e92c56f2d5467667af9ed3c59728f904a76f2e7adf95779854541b790ecce3960f8cb49c867ab1f20d7c0723978020affef9613ba7bb54c397962f4bf5c1a8b790bd8e6bcdb0806e5a79fe6a3a9660bf5c288407675589ea72492e5f698c442b6998cc706eb94dce6bf6a7c966bfcb091d36b89cfb61d89fcb0e7ed4fd7191ecc61b2499313ce5bc80a5eab23804c6a7258adce6f9b13c02ed23b6df22179b9617e3e6f5ed758e72c9eb889e1da4a0b6dbb5bcd9e1f077e379ace925eab4585e1731dda13af91cc76787b136aa0a5e0b8161e63be41b9d16ed3186c8edb7fc79cb1f8e705ce7f131d6784524e79b8b3c5ae4a1db96f1552e29e7188acf0e567c9479fe0b3605f1419e2f91b09e87b5c96bdb95674915c247214b8802c553bb495bc8f63c8aef1e59c756472f396a23f31b1)))))
(br 116
(pk 4 6 0x396e520845fe778503)
(br 155
(pk 6 23 0x2cf473927bfc9366aa97ca642f9677fb897453bc688b3622a6cad1ee51ea8b4f799d8a729fbd3d7496f30da3c9cc67b9df67cdc4f11)
(br 96
(pk 6 23 0x15a77cd94679991109188331050fcbdcdd259eee5e48be8a228452dad4e271a8451107f37a9c4ec6e70d81ea86898c2212d6624ab89058ea0883f92cde1a5c566bd8d68eff)
(br 113
(pk 7 23 0x3b4b7ef4919c45611155b85673d8497ca651b989c5351f49cb587b622b3bf950f51aab34566252e6f00a4a991544e34f05b3c393538eacc23961cc8f7acf6f967a466c5fd2620aa2210f69e34531168988c8897272c452cdce13f1c892d8bdbf511ae6c2771d18d767f797b2b17c0471cda784413f78acd5713c45f3e4f68ac622a4acf55847d4fad83)
(pk 9 36 0x31e89e4ed63d89eb956c4f5331610d9660fea1b5772aadea8b23bfc2202c75108287f3605c456d64bc5a297ef0605f102eae15f980ee427d6f2c3f26e2d6750dd2d62b64e0bbb5cecd77bc57287c35cb79774b592d4359c3f2fde65998d163553d7518b97fe2b7bcaac8ebdbd4ecf92394372c3943ebe2e2a647311713b59eab17d8c1a5597c8e72a32e236d6bd8761a5c4bf72d75560febdb1f8b37e8b37ebe4728f0a1f1d86fcc1264f3910be4c6c1dfe5c8d99706e6c26e31448e722da313cbf5a0e4bc48ac72c96ad88f973a798a6d0fc89df67b5815d1b5ae2353d85ea7e513c7662a717aac444db14ed5642ac7c1fc5a4f59de617daf7e355ec7b539e864c273ea8a019724f9b1392dda1facee96b72ccb8d54edf8b9720b6f2a1b789b1168d16c1d8556631169e762b0e4bd7b05f5a0c45b3dd2057ba2fab3198ee37892d7b6fc6dac4ea71ac9)))))))
(br 143
(br 152
(br 121
(pk 8 27 0xc239ba258f92843bcf9ef6350355c72d2cfe5da328dceee18e5fa16774fe01bac6f38b55259addad75ed1e3a525360a16592f9df7e1f3ce1287911dd7c953e9fc2562f13ba7c6d769d7ab918c9fc12c694b2ba72e1c074f97e6fea3091c2a35c80e0d897b140301d1b11844c392cd85fe58f1620c074f9658273f69dcc6b95eb1536a3d33e4620d4e099b4fa7f7aa8ca65661311ec3da79363a9fd8aa72b6c126cc582570e521e4a6e742ef61d9c807c764f3906539c229278e5cd7fb12eaaa7097c5e580058aa8f25969f2d8d36c529a8d0b06031d27a5a218ce58369a56080e9f298e536a311)
(pk 9 28 0xfa6f03de63a3106b953bd7e4369fc93299d8ca1dcfc39ce4795e82452778a620798dbf0e34896cc795c868ac0f035380b179898d82c5e5d10d323893b2989803c0d3c748e533bc24fe8c9f98c872783dea31094086c620d725355c63289458b4c26514f1dee4a709e580f3ba8e13bf10250ea21cad2ff2ae72d8572bd629f62c07448732a78a526533b14a977a90b4fd1c32bfcd432ce46cbe3d98f8c27b100926b9204a6df7ffec50773d19f01ed327a52f43639d82b20df68917fbed321df6f61c899ab9a98c37fc83cfa744a0c4a0794fa8faa40ddc120963fb10fbebd50d7b508f51e03fe9ac36e3471293c263a07ffae14e254796017aa8d3e2200e51832cbfc47c3af81e9e27eb8a37a3d1c92bf6063503dc677239be2cb33fce94622df9b))
(br 162
(br 121
(pk 8 27 0x14e58146c5aab1f53b34e5b3a3cba0d55e5b04729e63954bd7b37f46798a3a21aff3574fc2639f67b6b88e397462dac169aa32885bf6bf2d724711c28d746be0e77e4acd14e2db66b2157f95bab4d8ab0fd828f631797276c7d49fb8a8ea596cc797285d40594d8239569ace5dee887224c769b752ae14594a6ce98588aa55fd9adae8b0a630bab82caab90d358f442ba26e12aaadbaf18d33198e64dea03ae93c5e8b2b2e473f9799e575120502c02caabe03a7c2dff616884336279c8ab0fcc717a6c9e3a3d0dc27ec2b11dc59b1c12ac1a4a147442a639671b9ed98b4b7aa6b705a6d560553459880b60e6947fcaba3064d8140d66a3eb)
(pk 9 27 0x154bc4e6f5d66b7ca665363901472767a82b123e6c53566264d39b66bcf254fea2b9e32cd7b7fa8c184e17cda9726cc58516a312dd401a91cb94a6ad79a2cc4c9667b1731e7717b19daab0905d8263032786aeaf6c203a3eb0ed1ed351ae58445c78ef796b0aa7ff1a7a8d45160dbab0bb4c7f478a95c8350b741776b7e6b7d42d3faf6c10297b6cb331bff5c0a7881589545e53aea2c2a3061deea1abf7ea45f6917bca861f9aec7cb096a2324a2155528f6eabd558cead4fe8598d7b23bfcb3008e56ba9e5a8d84e8cd14e17834fe5af647758ca03a7c72c57fb7d82dbd714dcbd5466bcda8bcd7ce58ecd72f0eb12af680f57188fc5fef9662fc04d7591c767ab0cdecd71217a14c8ee3c0ae325f504ec5cb55e115e4c776ae8f2598fa21d2ce06a4ed4feb13dc6ab66af5b65f556babca89dd166f0bc16ecd967077676b9566588bce3126bf2dbc96585368e0f))
(br 96
(pk 0 0 0x0)
(br 160
(br 82
(pk 2 1 0xf09)
(br 121
(pk 9 26 0x3951606ab3b948355b27a8ce73c429fb55a27ad9c6abe5cf2e5e456441e9b5a63a6362a8d56334ec42442417668d0195b1aff55a8d8bc9af69cee526b59d43458e31be5c653d6c6ca21b22d8fcc3a8b2904bfcb484dc6d71954642ade55656c0d1677291b11f7f7b22dbc91c421b3e794f63fccb1b0ca9e3da2f1f3f6aae531819972d22681506a50998fc5a8fd41b3fc949e7207c4b8d6359e8ebcc34354a6ea6bb2618c96ec5b101a4c77195e85ec6c57fd50ea3895fe338ed64c934585ec7ea1762d8bfc9fca09a0c420d4987b0efd7cc1a9e6fd02313a3cd88161d031b37e3af29163b0dace3db7ef33073aa36b0cb254fe49bcf23b8ff7568e11ac21e763e523572aac2ff3966591aaeb1faaf30d62c34c0b077a2b6bb0e470ecc443c2cc4be397519753ff6e71897d57cc45fcaaf29ba83e213cdf2526b4713c0cb33b81f4a2fe3e788c67278bcd2aab970d102dcf5dd8557a3572a88048ef30b615dfdfe32516384bac98c73af4c428d70e6300a9314c743788330e055b8f5ceff00dd1bb9)
(pk 8 27 0x14c3bc4025f2503b5243d18b56d7b164f6788d3c6b43f6fee49e27e57386c42b3be452643d1a638bc72636b92831af72870796703dca6b7a86b5d462f27d0c65fd2ce69ad7094f397ccf16b6639e70e6ba1ee427f0ff109527c9951b10475207a1ed74fced565f4fe135199c51f95187627fc55cdef324c5cbfd0e7249b66e72aec1a24fe1e4a317f892ff1876216084d8f8f5ca197cdf21db79adfe1dfd09fc3d0e477f9d98c64e5a2c7c0bcedd5f47b2fa94fe566ae3106477d63e12e35ed50cb24c971e8850e1afa6f35bcdca4731e101ec24f14c38caa9d)))
(br 121
(pk 9 26 0xa76061b06e6cc6c59a71c8a7f11d3f82ee776a449ff25d592e9d491f51dd74c4a6df92b95e635a22c9d06ceb3b1d4b28594dae4acd2fbd4ef8f8d005a7bcd5aeb7ec2d818d436c7cc71d3f6459db8c35f331ca29e0676ff804ff3c8f3121717e81623127e080da374c6f3030db1f60bbe137eed3bdec3b167c2364f6fc1a0db65f2f0fdff82a2ac5ac1931a0146cd8bd8a7f87ca2632eb12e98d373729bac9e5f06c1b9d9a85d181bf0b83057fb1f3589278eaeb15cdfdb4eef525c29bd58ff0e7cdd12504f596d2c6343b3e6394474bc298d87c1dc2db31d8a8d5617ae9ddd65f5b4942824360a60effa23ad617dee1c6ba988e76bda8cdf93d6d60bc417e56d9cb855616a16a20bbf6d62da6b7ec2b5cbb82cbef17a815f328a514677df86cd6c66b8ed973145af131aad460ee46b7993e140676ab73b7e1fb05da5162cd2f767488e84a9)
(pk 8 28 0x2781a25b0ffa78843f7596627c3aac8ea39b6faceb93d40ffc969e6313d5b6ae6f66b1f12cbde61f8ef0e4da6ce3d13c9b8a69ec7c65271967a75d9c4f41627ef213b7827ebe5083efc45d1318bfebcf0896bb0f89f5661df0bb16591a7762b345adf4dbad8f8bc3f19d1c3c4690f741e355b4173b86de63d3781bfee4ec2e4685489da7abad3d3762599feeebd91dbedfeb9720d62d63ea79bd72b39adafb606c6fd71ec4efb0e7efc5ba92944c80f8de60c7ead71bf0705e1c3b326bb2ea12521dda02050635eeae3367e2c18b0fd9aeb15791095209d0ec166b9d8fcdc5e9b2579af66f2975869d))))))
(br 157
(pk 6 22 0xddface1a47079286c0c4b74140a65bc8ae76c7d46777983b2592de1258db6217192cae1b1edbcb95fea363ebd451ebddae87)
(br 164
(br 127
(pk 9 31 0x146e93a6ac05128c682fb0ee9ed21f9c87013e86ae8c6873b5283744ea3ad81500ba5a6d580b256d7986cae02b7990c7bd8912ff9d812fec9097f9d82e09ba43a713e77921d4b8f63d10927d4be2b8ca8643f499ce950d9c32ccb86b47e61b5b4adb7963e14d96efa1ae883f99f655d9c7a15c85f2e304b35f2be798ec7f1e6e31b3b3bf4dfa5e87f2aeb40a6318d57460f8015da2910976a53d41fc7b77f1d86dbcb1f45bcf095b41574ed24156bb8cbadaba8a94d84be3dab4683436bbd3e9131af677fa4139e356df29bf614b09774172563ec15eceeb383f8cab5dfffc3b0e8a18e0a355186a29564e8763fd61670d92128af68c99c7430d957d6250df48cb08ae0f0d4943512327d871d6ce3054fae78f426d3247ccde2beb87daac6bdef3d6d3992cee273781e22af67d871deb4873a8da5683cdf9a946490e96761dd088b465f2ce5fe9116733baacbfde6fe527ce355f5ecf)
(pk 9 28 0x3e8cb25258f268e0fe1ddec3b1f88e2d8ded087259d90221c2db56adbf45e769c725569e0f6b86c6bbe8f44e876f24f172eadffb3924cbccde10801878bdde7659aadaea33bf856f8c8f5ce8706610cb59d3691a631a92cec5fb0d5bddae008d8365e719e9170f1906f99bcff0603c15f53d8834ab078778436572b4366c27f691c0d67eb043b982c58417dba6e71edee4f1915dd6ab238bd67078f5361a7469a28ee9a9bad59a6c95b7ebd482eb0e8b3ab78b143826cd46fe94bbe41fdee4f59cad93641db2fff8baedfa76d178b4d7abfdd614f7257a8a1d18840b9d55b8c767d3d60bd5d784ff57502a3285b7925310555b8d3cbdf987e20e65cfa5fc7d67ad2887556e31b310fd6731b4bbc54cf5b4bc0c3bdcab692ab429cf4f814e9dc9ee331a1c3df7fa32ffe52e7d5f7a81bac6856fdc35d358faf6b3b8c7a52e061a5ded6baacbef575efcdb107082c5a28956d0ba767db95e634963d0efe80ba29d71bd4de22830760f59c0c6aa26f798f476b4454f2efb89d89cdaf6782f123741e63c29b4386c767d452fd6737acf1d5ed46ab49e9))
(pk 9 37 0x95be323b3151b05abbeaf48e74c6131589c670fdc6a15d003fbc4e2dd3318aec50f4da4855e7a3c1fdd23a343b4b539cc07eb8f40683d8d9c1d8d4ff9802f7517b7e475d20aac171a8f7ca05c14953f01c65c6d70b66fe3a96663acea18857542858ad46773989d56e9eb35d7c87d1379f2473bc94657abadfb943a87aaa28a271e845208523c583684eea3018decefe57a05f94e86a863d5dab0caea898ef200a8c7afd8d545563280e659595b074c9ec1a63c622895ca769150c563d519de48438d00a7f19d371be47b17a771645f292fe8bbd6e3b38874948a8929469c6a763d5d2ca2afd92dbceb1d108f44e7751a49bf3479fd14dbcabcaf51e91675671aeb8ebd75f0428aa172b5e7dd259cc4337a921f8697a760aeb0ec9c3bbd9aeeb3a2ba1e0f8b90eaaeb319d63b0f4790f92321aefb9582216b8f4190f0d08a9f43c2b16ba8d3c87a7c8a0eab58ae9dcbe411a9fc42397bfa421a2c1f7))))))))
(br 108
(br 146
(br 125
(br 157
(pk 9 24 0x4e4f45be434f71b5b687f35ed1e4fde9b6bd6fc8af3338ba570f6751c9cdac81b371dd77dc27fdee81fe6e596fddaf67b8321f057f7ba7be152ee97379df5efbf9c177a3bf790e055756f3eebb6faf4f618e4e60dd8fc0b8599fb52d5289fb57889e1f26ef7ba5d9d83b1fefc4fccbe45ba57260974fa1f2d56fdfcb25f27839b382c0cef2bd389e0d43855ea90c715e7d335ec65610db24f75b86c6d6ffe2326075792cc0f82e1b4dcbdde80f0576ba9b3201fa3bf255457c9f0993f5de17c97dc981332a2c13baf47699967de5ed65d93607cf1771c9a8ddfbacef35e8bbf7ba3d538f71aa4522d8bd6b5903f2c93dec15dac9b3e4f7e0fc7b2faed17a473bbd7a31c9c34eeb527c17cc9fa213a53e41b59435909f96df5686b3daed676f86fb8593799b92996197c9bc8b576f8346c6bad51179cee9bef70ee6e3da1f6dace07bf094329920465cddcb6b5a94c07cb2bd799cd82e5aeca806d6264ddefde1a5fb6cf48a5a06c935)
(br 112
(br 160
(pk 6 26 0xbd5909f085b73a7e3ce184e5a73c926a77c678152494ecc5a616071b493d1c3c130ed450739ae8f606bb56e18da692eb2e2d20255c93be13a796b4e19411acbcbf)
(br 174
(pk 8 20 0x17601937efdeb51bee81f4fc5a321a557b8e4cb57b1ec810fcf725c93339b872774a18d5119ece287756a77cf8d9deba5d6f3b1370b4aeb3d256aefbbbe3dcf69b1eae868bd3dace65eef7334085c8b3d84fbc924edce2d39d670ecc9c9d102e3b875380fa4ef9be822090e3b8b6f0f469162f1a54ede57a1a2d4cc76efb52cede46f417782e7277479badbe2def32eba7d93d0e439ee86749f0cb7a6b7a886a860d07e1d7b1e643decf9c989ab3c823b3df9fbce70f31ae69f873dd7a058f33b4165753382e4125c26b2dacf15cfb3933df79ba491ed4b9430d13fe7bc89a3b5eda97b2f75a9)
(br 155
(pk 5 13 0x37ed5b6de9bbcd5a74f60ff790eef95a8e3bfcf09553c6f1b14958a7de7c4fbb)
(br 163
(pk 6 16 0xf7492a8cc8cf8333e1b23d0712e4b64f809248bb52b12ef71b4696cc751af08ecf713a8385d7a46bbb3344a2f72fccc3936bba28a9d7b3f4959e2d01c7699aae5ec7635fba9)
(pk 9 26 0x10eb5033cf45490ecb8ee998082e4f1a887334ec175a6cf3d2299b08b476a739a48f333d2eb3efbc3b371bd24d6038f2c15aa44cbb6616c5a4ff85367db4badc9374196f0cc96972ae19553697c7b5d805ce4f033589759f96c325de7df184675153bcf6f8d2e6bae716b931de3dfbe66299b3bc1da8e96a5abd267be4f53ace9b9cc1db3865c29b1eaf1c5a644b3d483de9f70cad64f0a51de6ba0546bb3d3727a44ad99e1b2ce3a1f8f4a6666499933a2912fd55accce6ef5119c5652ebb4dc0c6d1a9549ba8a1e664ead06dd26ee93797eaadb2947ff7379df14a66640d52ba7bed8a46ca2e60665267361d0e27bb5c89def727948e9bc672ff653dc670c99f032615b93d139e2b8b49b1a266b725c27cb64f1de6edf0debb3b9458437a46705c798ace78b5b6aa33b790b6c1e95f990cef853a3362fdc9dd288c28edb0daa8acc933aea02c03ef96abf4d96f3e4d9a86476a20db9a6d3edfa7196cc87e039cf48a893891d83a1c32675398336a4ab88714bda8e93cc705d96ccb049bdf02f2239cddce1a6ee1985ce1d519980fd73f)))))
(br 115
(pk 0 0 0x0)
(br 79
(pk 0 0 0x0)
(br 102
(br 177
(pk 8 22 0xc8dfd2f8f6f316a8badbf143fa327d2b8da631347b249a816ce191b2eedcdcfa82393f717c77da96a5f1b5df74968707f2efdfe9021a9da78b5ef6d8ca4b7e7266f169023b3594bbac6b5a59f040e7316b6650e7ca5ccb2596a5f25b7f749f0ab39e6eb4f6d84bbf4de08693c8e7244ff7cdceb873ed130d6b3f8c9d1ef0e1aa78aba4b9336cea88ba4fdfe080702a4bdfcb)
(pk 9 23 0xd0ea6fbc05cbf795cf1c692caec82cdb1b0b577670d4839deee134f3b3b1847cc62d59cec7930d5683686aadf9dcbddbccc65369a3b6da28be77e8346af70d89fa429f7acebb0db586b5313fb4d22d6591a4ab82b97f2ef035ac6ac30972d4e92f3b3b575e84fcccdc94352bb0c323bf85a197897ccf9ef56894ec694972fe865be66e5dd9c9649b5756b7ec129749db3e996fcdb649ab476599d2ec5edfbbc4ba5c57051d5b49ef5a7b8d1d9279649b05e69ee4c4a2d4e9a4b29b59dee63495df588b3a5313904b4b6c9bfd1d2a5f4d205670db78ef4a33e68bde34bad36f96ea9994ce83b4a9e61d9cab8277d538d3cb4da6687122dd150a0e7cb4db75121c5156ccbc01d7a64c68cf608c7358b79655e7f05e1d726c3168f61b321c434635b8044702c8a4b3f0854bdb63a8c9a1d331e45a5bcf8f11a45bf7fbaeb7e7798e742dcc9ddbf1dbe5ac59f04b40d328aa70ed671d2ae3553be7966fc3d9d3932ae5e2dc799f2ef5f49f2179d2d2fa871349eb38b47645aae1948ef93753c9927e1b193454abb75ba53b5005cfeaa55c817b9ac34a6e5ae8ec94d1364d1))
(pk 8 31 0x3dcf704f5725a3c37ebcd769edb1697ca789a9fb2d98cbe9984fd3e851b5453f804bb4ded48172c0dee6a6f1acb44dcd4e4cdea2333652e4dcec4121d6a35de6ce2eb5943fadbad3e5676d92bade606f7208ae1ac35172f7e27e08ba6921d3792ef1d9de639cdbfde4bb4e259b3e4672fc6965b4da9d1e3b1aa088206c3e580b27ac3b9f8c89e9b47a9e88d2f96c6a7d9ba9d8249df943369de43854130689364d999d))))))
(br 177
(pk 0 0 0x0)
(br 121
(br 122
(pk 8 27 0x7792b16bcef3dcfbfdd6a207d4e9f9ef0e5db95ec5ef79f5b4c63681f02cfda64b53af6a25f75b4b93f16b9b526eeb31897bc097bebd37bab93d97cd9946e5679f65f206a8bcb415d6aab7ed33ec652fd6789717a2c18bf5e3ab5b28ca7589a86344d0a35e5af745a7ed309f2c3d258156a2f19dfe3525827cb4bad790f76533ecb572c183c70a6ff0a5d496d9b14c29c4fbaa0ce9f5aad21a0cf12cf65313465a2098f497ba879b3c4bb61edb74312835c2a2d3298bde5db6269e57fe94477cf82a8816c24fafcaf5331bac0d4ae7c9074fb6eaf34594d29d8a7ef4fda6493eaaa2c6d109acf758efa41e57c0b70a052bdd16b665ae9a4167734dc50943cf81f5daf6b693e92c3788b5740f8dbfeb3d3faf34da741)
(br 157
(pk 8 36 0x309dd7b083dd8c72f1ad7b933c6d21f416d5caeba69f640977e5d431298e4d2da47f54aea4bad1f93659ec172eaeb5ead068b6d8738d544c756bc7b08f83458eaa18adb632cfcc29e186c3e6aa8b629f8e375ea75d81994f8e064da77aa523a92c19ec33e554fb26b08ca3457abaa0b593107319e7de40a2cfb6297caf3dab5764f4f8e067a19ca439fccc63551af6bb96bf3ec8edb56814a468cac3ee79ae9df045d86d78d54586475592c36ad614581eea531cec326e154e539b4e70669bde2b8d453859f841ccb4b1780f14a6bc7b853a8c5c3252ae40a9ccb61e58ca263cfdd4e8595f86ad2fcdfd506eecfb2da672c97ca62bfdc68afe70a298b2bc18d49724f7179d93e20e35552e96964673bc3f1e8f7bf2f98e9fb141beebbe9)
(br 167
(pk 9 29 0x7c86d9ba484db64b6286a07fdb4a1b686e598ebe12d534882cb6140ff9dcb32c41ebc9f1c1fcb4af09882cb637ab9431e897963b19714db16b9655bac7f5ba865f524f6083cddf6ce3c9832f63dab7dc132bc190a8f57b1edbae9a030b325cb43b0459ba0572cd2750dbdfc41cb52572f14c6bdbb5eedd5480d027c86c763d92e2c5f2fdaa1d3772c8123996d5d57f242a4e27c836eabb1ed164b6180e48ec65193a2531c7693d6028f3d5727b048e05496cbe63dabe402a9a73c650fce053cfb52bfdd4e870339e2d029924b1cf9f3cb458f603afce589faeb6a920b441b06c4d01c68f9e4c1baaba65d0e3b29be55edbfa7d20dd9261355e6360d595fa6836ba514a9f24c0724a587f14436b9632a20159d55a5e7575dabfe94483ada49355b4d4f45bdc2f98e6a3b43abd448e5345aed6760d687b0572c9464e897af0807032abdd058d2b68ab5e134a57bde6e59e48c3a7035d326ae0a362baa6feeee17c16bd8463a70323e7d99719434a9ca7168530d9c9e03bdcee26f74eeb680ecb9efae0eb4357d6fd04cb51b29b058554ecd5dda6bfbbad48662c73b9663758e96a58d)
(pk 8 24 0x3b16197eaa8caacfa07fbf298df339672c694d24152c9f25a70cd7aafcf31c76f70929bc4b701c34d38b50e7d1a5d2e5975b1d8b52bcc2549538d3f55e4b5e90477252b883cb74f783df7b9716539570d6d5245a3b2f0f2682f153aed67254fc9652e4b6dd4418b0a31cdd5549e3b45abd4e95245eb50560d10c7e6e922d445a8a97eadef0533741a357069ebcc7b57dd62fd7487e04fe8471949a9f57b2d90235a5e459f327c057641b3881bd87b1636286f7552387edb194da1a39659ebfcde2a756bb46a7cfb926798d2cf56eaf63b0c682cf43da970f6965d8b0bf16bbe89da54fd241d3452eb51d43af607d5ea70565b49eb))))
(br 115
(br 157
(br 113
(pk 8 21 0xded9abc8e91c36daa8ca726e5928df99301a869557aafcc5a7750ccce88dfcceda36f7e06dd47b32cbf1360e315bfe47265b495535838ce9bd9b655155a672479a514d12eb899bbcc687179e23496d499cd96dff6d986e65b4899b7c167c9bc35b2b7e3d9c9b0d334a95688f24a65ae01c5757aad2299b7e1a136b8f22dbe2b56373ae945dc964cf834858163bd289857950bc9bc6ff31967984d28bc560c5bae8bcc7438f6999904c52fe679ca83fa8603d704cf7542577d7e0e1dc1ad40776e6795e774a8f69b438ae485)
(br 105
(pk 8 22 0x3ccc35797e4ccce4e1970e2bd5c273d30f7e3789c692ea278b1a689ebc4c15eaedf81f39ed70da669f8ea20f856a84d7b797194fb2fdbf7cb572bf1434de3a86d16d715c3e57b14c58b6fe8388baab38edbf1e9167b0edbfd5c3d9071abf9a6d2a24090ab75194365f8ed164e4919df2e7a79bf399bc13af726788393fd72fc65c3ebc70d0ce09d7cccaf77f0dfad86ff14275e8b0d59c41ce60161f2be66132cb7e25d16670d94b9384edf542b955b8a267195f255d240b8375baa2b9f496150a193b2f)
(pk 8 24 0x3b556ce5fa7e998040593df20a0f1c95bc02a0e874f8ec5e779ea2ef1b4aa327b2ad0d0ee97d6d6760e2971dd7956549f3d84c5bccc5e0b249f011bc769fb14c7e25ec9e8700f058b2f5bbd04d4fdf92435dedf9930195335ec6e48f6f909bbf5713f7e2f239a661927c6eae26b7e3b2fd2bba8de379353345b933c0f8c9b75098f6bdd75164632f39373845ac85355d4568f0defd3d0eaf3b6f6393512fc7699db4bbc2664d8b78ace2ae766d0739f658ca4b7786c765b48dbd08b0d89bdac52897efc9eef1b57b54132f73ec50d8f1cb69b3ed9331dca894954cc998cb5b944bf2695a3c677c992a84a4d09aab0e3642a558b0a7cf2c269452f794476ed72d86e4c1ed51dc90268d9da782fe868baad7db6ff3)))
(br 112
(br 160
(pk 5 17 0x36d0734a1d7416ebdb6c14ff0cfb2899c0a869d9987839873f891c355c02ff)
(br 174
(br 155
(pk 6 16 0x6f2ca6d7a14d03e7270e2cfbc6f2c9665a5f5b43e2695c2bb51bee86fb552e6d12e1fbeb6b39ac4e26869f649aa6aa8cfee2ef994b871788975ea4ad4ecf7ff)
(pk 9 28 0x1c9b986fbcfb4fc4b8c817f127ee8de6b632dbecc524c6fe6d9f61ece7f366345fa389a2dee93ff9eeb0ee0389abf550da22fe2a15b2d8e250dc99f57b4544d191b06996d3fcfc38b14ee1d6d6ca6b15167269f87cd6c65f5b9fced07c4ba2ac334bd15d870ea1702a2b94b8f469e7196064b0dd79f41fd0c389c98819993f99e0d91d6927f2d80cf5742b1387e4992c7abdd78c739f2d9d89bde26796ccb7f5457b0f1d7e1b2ed782b9f23831b332762c8c9a4bfcc672bc873c730e8602fe67600eb7323ec3d9e0f8e1d418f6bd9ac1a4e13aca6e5b00e7f1439f9d9c87c1caa6715cef00e1d7b9f6678154d8072bfb90fda65b348e6cb665b15ebc6919dda5e35b7d0f7d35a5ce4ccb7b486ddfe69b8729721c18d2de4faccb22bdde26f98bcf37260bace3ddd39d44b3eb32611573aa8b7555ff9abc1938a9bcf3a9d2333246e9e60c679fb501bdc764b53ada0381f31ce6e0b6cc389c98cbaffcff2dc038afefbd78a4456f754d191dcaafb25b986cf82d96e96d4e398e60757a4515778692dc98e4fad74aa53955cd6e4ff8b0aaef387dfd359bc341ae603726a77592d75ce29d6ffe6516d215b7f9bac87726ff1b0ff32b663c75bae9dc9))
(br 167
(pk 6 18 0x6193e3f9986d854976a5ad393e1bc527e8982072666d13fadb3e0cb3e731586ddab699991c9fa27ba0c389fe4b9300f96c1fbdcd24cc96731a766ba51eb)
(pk 9 26 0xde1a76cd26519d0eaea25f9c33829b2bc999939bb8dfb3a25ac8867ef146665e1a72d9cf1466632b9c0e0c887731a54f3301d99e02c82ed9fbbe7f133a29b6eac12fc1775bb5de2f4880ed98656404bd55c378c95717bbc6999dd13f99b3c3656f0b6e6328fb25c38b665932dc892dd7249fe0e0ec916f75b170db6012fdc984b91d432ad78adf4de1a328de961b359049261e5b15c5ee953996ed58a0d65b28869999920ace2f36836fd2b0ac1abfcc45648d37406b30566d99feace6b0cadeaf4fdb28daba0179e79da86713ccc348fee0ce18f2413933b8d22ba44e7804a5d44a25ec55d749f7bc999b47d81bcb6c51d379a544071591c2b5f88e961a50499e0f6b162cf24ee3992468dab3996cd2aff34fc8ff8a4cd27dc02cc705cee6306ccc9706d39e7747d97f6825d6d244a33f9ddcd743436209f66592d954e73d3f24867a2910081539e4153a6d8aef0361ccef46f0ac18bdd9c87579fbe6271cf0ec1178ea59676b0bf6f27fa1d51cc5636ae8f582348bfdc7b95876ce06aa8e23b6ebecf9f))))
(pk 8 24 0x93f516af19cb2d724c76f947c382853ed1e479bf8997e1b1db82daf2469187cbc5061bf5bc9eb02e5b37e19c953ef2e09b388e144fd702d7a3c1906d409e164737e3f6bb9643fd4783209d15c75c9ed165d7bc81f831d9f6bdda3ed5626a892efc6901f2c83ee7bace34967eb3de7ee90e99bb5e795e3673899e7ecdd6609a4770a633935d27cafd992c7db7f163b0d8b2e4cdff5876a7f381f25030b240a61829a4940a825add099c99b43b0ef7e2534a9d44961b57f2cb3bace4c571b574bf1a4b385cb634f7bd81b5976897bf2ce511f9c9bdc9649ef741fbb58a338907f166ffac6924e5bdb)))
(br 122
(pk 7 24 0x17c732525b0e603bc52add3f12bce1c79091742f68bd3f9de778561da9679cc05742816ba8f29fda68da066f5b40b36870b4bdd6123b2dc02e4cef1cd2a86b5922549ff1752bfd26e6bd849f7784acfe9)
(br 157
(pk 8 21 0x619975ebb332da46b07557c9f5b18ee65d9997e1473771a8bc33cd8aeb3e2d7d6c48d7f99f354a76a1ef08649f4aa863b12e55c6be26343a6d8649255e472fde7a7e0af9616daabbdbce73cdde1536196313902c2356d8e724bf266d94e6b3902db13b0cfefc192dddadb15cde0fe9baf1e87abf3b815f2de53e4d95cde636129da9ce9b05199273b993f351acbeda5d79e9b39be5c98b59fd7032cb1ddcc7a1570a76b5af37b5cf9db614da5)
(pk 8 22 0x27e66c37c80e131cdcee6d71dc93eccdf287248bc877bab82ca6bd8d2c14a4cd568759c6d320ef74ae39ebd76d5362770594c36a0850f9afb56ca3d138cb82ca6c10626cb27def37897acebb39f506e86752e3bfeaf8d34c9283f94baceeb6314372615270803fb932ce150cbe6fbab68ac0d55255ed773b5acf3a5ce59c9238ce0aff5bc98c8ee6411a585e2d945eff5d16a6e7c78cfbfc91b69cf679437fcfe7d726038875d178b7e9dd677fbc5cc2b358d2f676667a0a6c2804b3c13ecf9f15ccb904d61b3f986e8edfe85b650c9a167d73b98d22fffca1cfa4a1c5e9b0a1adcfce4ddee76caff57a1602143fae63b579adfec14de183b6f5b48570a05ff1a46b9f0ac93e26705a4f84f17489a1faf6fadbfd0b53005229f4965e66646feb95)))))))
(br 140
(br 160
(br 136
(pk 9 33 0x14a78a6ce61c3967df90476db69ab576e9df178f5220a452646532eef0c938cd1601c30997ea70a5ab8fb93f42bc59bc4e2f89c6f09eaa9aea59c4f85e5c6ff530899767a140d7e9b6bb6f1d9973575d938cc2d1ad3a2c49bf5a3e9f6e77a89a3b199870ca74f1ebcb8d91c6aea543551386d5ac37aa2cc6471d93d763d1b1730c15742601af359746a3b1ea1ca46d2cd5e27ff073abbe37d9fb44927f04efc5c9386d306626a4527a4702938abff833db1dbe585766b56abc7e30829cf69a44d6f96183355c8eb21662e9f82be482bd1f9bdda52eaf56aece8df04cfd0b3ed24a455f0c1332c2837163ec1bbb1a49ab027f5b6f519d99eabc25fc5cd7b718e92baf2e636d84d0e5ba90d8a44ace3b61aed5ae9df39ed3578f5f2916dcd63be661aacfa1436f53ed7b8e2ed27fdb217eaf1dbe5a6dbefab41818ebd70584ccb0ab4bbbc7a336f818d4e6bac5c36d957539dcde71d5f7229a1)
(br 151
(pk 9 28 0xa42975216f0c2aa90dc3f31a45a29f76fae58a87c35116bdc3b1a017ab79735a17dd92b3f25423d7dc8ce2f6fcdfd914edc076a433a25195008f59a136de16bf25417ddfbdd1725fa2a50ed2e16caf952e5dc33edf0c4ea187ead17ae98776ecc5986cd0a6986b2e384ad112f0b458049529c338e3b5d6dd41c5ff4a2dfd3289d6d81f9930cf3ad3995762b7d27dc7a3aa77d17b6d5edb8e708df299e51dbfd37d485bc328f3813cae1bd54585ee16cb75d32511983351099685adf5101da6021dd3faed74c84e1c6a2f30cf51bc51ca9e2e878b7289bfdf18fa6d2ec12bc5b29dafb251771aa1cfbde764e464692cf84df6f37e330ababf08972721ea234a4a1dbedfabdf44d3b16eef1919c69768b5bf0d43dd1e872199d15607527b90f2dad30fdbf19ece615befa2c4e198a7c2de0cce419b0ceea7871bca386a4ab4fe19815618e6497ad985344b91d9a1343c5a6b171498cb4d089)
(br 106
(br 204
(pk 7 22 0x10fc356448fe961b17f5e6fb2e268e9f673cc20261118bbc4d93ddac95fa2a99088ca12911562e6bc224c77ccbb6cbe8cc0ca426a2eb943869b271d0f21e0cc3ee0f70b582245f4d9aa44c09e184f3957)
(pk 9 34 0x1852cab47ddda246724c71c4c36f37d031d459446ac2513a3a9cf7d6cda62b8bc6650a922ea179ed338e01488bd8a4755cb3b646f1a45ac273c6579a84e386cd91a510cde78d20559a1ce12386ce3ff956e4fb7a83347e52a36439eafc9960eed5ea45742443c889b259a1654e297bef1f24981579e55c021bb960e7deccbbf509be81b52f96f072e19b952d2e76909bd4570fccbab5746a417d14a7ef86f524aab46523e0fee0c8cd7424b47ca9511d7ba848ef51684c690e4f0fc823a1a3d57e1333c335dbec9c48547ad9b0c932e270d57be86c8e4b2b74ccde70cad224cde7d99455df55c9513129a66e0d133464371fc0e23329668ca13698c93495f3c02337089a3284c4c5cc228dd5b4c7459bc75f43609197d19c5df26ca85e2b39a4c51a52acd1939a3fbcdf40c363ae3e1817e655a4b66c92c2d9dd4e55ce6c2ed43adc264b0d45e781a29abbf169bc750e5a58af74a80464fb23d0b4c441a30e6bcf379271779985247af36f8e3c73ad9946168fe099c86d0e328199a1b16b4d858ad97a9f70f))
(br 166
(br 81
(pk 9 30 0x15e22aa417db9e6a1673d225b98d6d0570a8212ad55516dc3cdf5f5c8e7fe34f7ece17d7e57e181fce9f68b17f54731dde4d365c7f8757fb7550f42a2fe824f7d35b8752c4b3dd7e9e59c835b17057fbb9b4e2e42a1f9973deb50fa2c8bed92c879d22e875c8eabd3dbc098ba45a65bb9c65863605ab02bdd0fe6050d8d287618c98cfbb7097f938dfefb4bae90eba8245c971387688df8b8889e3643ffcaff3efe1eabdac271d4c75eccbabc0fe65c4ec3f4aff71d37cc7d95c92c7373ccdff6d954366b5b4de77f2757c3bb5e60543888df465427fd0888708a7856c92a3cfb30f0dae50e5f1a44eba0c0dc5caa9e5d3d55bcc8b8d7f8182eec8547ffd0f82e550a42a2d2db31c839a83fbdcd90fb11ec8d26db7826c294d02a2e7bf491b93584f8bc389e3f3de54135860b8ce9e1125a1d724afa8196e1f98e6b1d4de4e33)
(pk 8 29 0x595d5ebb44d439dcef0cfbb3522aa575e86d0f1776ace59e2c29568fe8b6dc6aad13497445baa8a7f73512294fe772c9cd4453abaf43f1cdcf1a89b721bd48a52c6f1b0d56e1955ac4fff0dea654b3a2f7b611ef2a4f6985f5f84ced4f3b7dc448be189e366deddfec3f45512118795408a97d7a9971eeaeefe268daed09ace08ca966db9ac35bf5edb222e6e5d55e5dea65cb387b0ddadb9d154b4b7c7a49957792ab2e1b7972156d89d2aa57b0afb71b4dfdc8f65587b08ef99866c94e6c889bd2ac1c910a3a356dd0f063b77de23bdcb6ee702a9fc4d458e522cd1ef554ef148b4c72dbb670e7b99367fe7bd136c72cd7a86e1e6d84b0dbcb96f86bcbbd5461633426efb0a84a440708c3d67197e3818f1db75597dea130a32c238411033bd9))
(pk 8 28 0x1727bb0c9e7715ab25fb8ee62cd3827a66f8b61bd92e9ca8b7d7a0b93c7a63a1d6d0a33976deff13e542395d5b6c52dd7e65aafb8cebd9be2e29d692722ea18b0e3b9b59ee7b96be42d89c157b69b7fcc0a3612eb44cb4a9bc8f425a53f61be415a6d917e745ee2c349f86d24cc70a275c9733f9bea3f22fd222fa728f7faa553d37ffe6fc730a73c9354d514da4cbeccdfaa8d8f319da6d50ce9395047072ac5cde2fdf3b604cafa6a405eca2ebd8f49e33ae4ab3f61bfcf7112a89943b66b459b21b1df51c7099b6bb5b4a5de61f9adea71c0dee2261fc86c74fa02d4422c561c5f6e1d17ff30d9b2f52384df26b095576583e1)))))
(br 164
(br 151
(pk 8 34 0x1733e35faace6f29af466d98f1c355f2a870904eee8731af49345a562e5784f992d108bb3572bd6fc343f198338709739c7a2652894466ab80ce2e471db4ce3d12cd773f8199c7a216f44cb145a529ef72596fd3f9574f80819caafc010cd7b0d43b4ce806eea129b138d3ef45e665a2cbf358ed584e4b39a540b4ee4e9b66d134d7d6714ee944e8cca3bf2e95709dbd72dff98d7565159d745e34a25bc38f414e88049355b358a24e1fddbf2f72b171cebf090e438cc4c34edcf75592d7b1d614abcfe88f0f1290fdb37145726febda6c65dfee51592f9bc74bf2cdbf43d0edbbe84fb23ac4a92888ba8bb917ab255ac4b833b95d06af92bf5b74a6fe59894b785a1e2cce8954965d973c9176f90937d134c05bf0e8d1d8757eaf12fe94b6e13a1)
(br 106
(pk 8 32 0x6eb8430e9c385d444be380b14c04c39a19bef844823fe0932822bf05b0ef13780b2dd41d369100bac67299f70f30a1e7932fde8f8157e39cf488010ce1f3519ed98715072dc05a54fb6fe4a8970867ea6fd482342e7014ccb7f4feb7c232a839e4c011252d343e0cd72bf2551c949fc9a239846605b9e7e43c26163c51dee8e5fa2e26a2cb2d373abc0df434933bdc722e71d2c29bb816df21fb238e198ca3d0165fa2f72614ab644b4f00b0665ed32993d5e1aecf8cfd0f291ce8f424fe870ce19adc44e72861ffcd98966d10762e12f77d6fcd351272c8134ad30a3e4e29173a16a202cb2333644aa6482f5cd175bb24742ce3b3517f9)
(pk 9 41 0xf74dc6a3d7cb6e6681bfb2a121eedda64b59c0a7453f742c3476856f7582ff576c387d9d16cbabd02cba0b6246544e796fcf262e2fc94b74dd3f31b145adf17a7d9aa2115c8044187ec8f75dfa0c597bb585e877fbe58422773589e6d426c9c710f24956f59e497cb28779b145a4b4f8bc8bbcef6eb4dcbbdb917f714f888229f787cd6299d0a290614856dc682693727ca792ad90cd0852640b2a3d364448bbddf4d60602c3a92fbcc974408fb8e818b58a6ca849e32245ee55eb8437bdc28de7426a2f1798193d0fc3cef7b82ef56143c74d95d9b3dc0af70086d172743c2422b971cf70476e09252dd9aa32402e7192950ae4e3f647d952909aed628b4480b02dc9292aedb2c8b50fce26f1729cd56bcf25825b27666d3e0112e897342191138fff5e035c7764059b6187d795a4e38e821c7f7953b2d66ca387b852fb362e6f1d030dbcc3dad27a7cafb908a8bb27fcdb087571cd93fe86ac052542ebd39e02d45375c8ea059fc735b9176f0b605ec9758d0b01ff9fec72cb9cbbbf2492bbea4de6cbb9a0502d0cbe6f2ca45ea85b9d461c02a14fa7e66890884e5a33)))
(br 162
(br 166
(br 104
(pk 7 17 0xbf5b8ccaf5f053791e6716e0c2dd4a7817ad0bea62e0ccaff73d066b960bb5d63a8745d5e23d6ea5ff152ca9030545dfead0ccc66dbd63c4d00b3d066de5de179312dd3dd1705c24de06bbdb84d1ebb50e3a81)
(pk 9 30 0xabbfdb34b534b223e8f76a839bfb0d6e37f73d83b0abd45a6128a80e870ba8268c8cc3b7725848fb21d458629df6333b454243eced2833db6f29c5f8ec3b6f198de19b0e1c5ba909066963fb7504f19be94ac96e128a929f7432ed0e878662ffe2aa86876f25e67852071936ffdb3307c300e94d79709454874accfaf098330b915d86f1038b73233090edddee52b21f6ba3c9d9bca6db0d096338bb0586f7297684ecc6f8feafdf83304cde1f983bede68aacbf1ca6278f2f54e27a9c6687091656e5ef6a2a364334a53ff8199df0709bb50e3f3b7b213f982a9d8cca652b26b149ad0ff357bb77e37eed667a1c33dea2729c78b621524cdb0ee2e6f4da49633066d63d1771795579e70fc33f8ee409cc178cc9a9576cd8d5e6af75bc4e6777698e76b645e0ce9cd5dd63beadb833065e9d47931bfd55276ef98487eff6487b4ba6d51f1b7dc1b44d76ace3abd45deadb9b352388747ce68a95705d2917408fb0cd86543a91747a93381d0e6988fdd1b769a3d4dd9204c294a5549fd7b2ac33214bb0016d91e4344e9e0baea2e1753781dd70f02fb8490f40a1c273b24bfefaeb7badc5fa95f))
(pk 9 27 0xb43de8969eb1e9fb665915466264fcce9f00803a9af3ec02c4d552042814b750700ca992f9a603290cc2817dce38b32dcab9a7b33ecee6ca271eac9b0d97d23a6dbf45c7a776dc7f1e4a32a175329f2f8288f0f55e109a016647517205154f94c023cedc2993cec13f4fd586bc3b2389b6e2dcaf20996f2ce45ccb097ce9544a1a760c4aa9ef61273134de5f27b6e3aff6b0ecaf33b4c9548329f80d29d8cc8b8a584de76ab2fd116f151d93dccd79ac0ca4330a1914d9de6296f030cef4533e7f94542199ff3f8b45a74c1387929a49add8394c530adbc78f569adc5bd13edb30ce12139fbcf27f6ec20b361d804f530929a65be53e2a3c348f533f758b247a1454f59f285f67bedc6f0ec66062f27b668ba7f7bbf1d41d155d8e2628ed87cf2f606bb179653edbbdcfb9b2f803533f4553ef3cdba12386543ee9513f0d79e61c29872a6934b4926c2c3a251a10ba9bf9e4cab9dc519fd2a1e09beced152dcbe164ef3f507612dde79f65f9b0ce3259cf985d91dfe389fe143cfb2ae47c2d342131de3fa1e7d94cdf1e14c3edc32db92808af9babb9))
(br 174
(br 136
(br 143
(pk 5 16 0x368c71efd53a6d3f31c4ec39b8cd0e2acdd5e0d4fbaa1768bc0db7)
(br 114
(pk 6 19 0x2e8c8bc342d40a1f0cd0dda6f0fcbafa9e17d9dea4aa911c4cf3af137faafdf1c7ef3b58e87)
(br 110
(pk 5 21 0xb21fd4abd1ff4358516f91ebaca66ea71d85f227579d5d196d3bb2fe2e6f4dcd606f3)
(br 125
(pk 8 26 0xe716cdc2605e4937f529cf4cdb389e3f0b4c76100ecca5160b4ef5ff9febb0b4c22bfd45bccef37538d2bd1e8194dd3e97a594fdce063d4add353fcc375d6064b81574a95f09ccd6f531c7a527d34dd031f6ea783b373594fface6f3687435c99e20ebc72982058e9f8ce5a53730d5ba7d84d0ffd0fc7a527dcd39ab5679f33434cfa7e132e84e549593861ecefff5371e9bdce55522d75f789e4a9d0fcdeb3a7ca61c09beabacdc4df09b5670fdeabd8b33d03e1d06525e2add778dea53743ef84f66e15347ba957c905ace6680f24618d52b748e3d9077aac8f4bbf2e139b436ded4e24927abbd47a355a09eee1ccd6f2ea97068fb5dfbbe02fab94ba917b4e3f2e94af7bcefe271d1aa4f59765f17)
(pk 8 30 0x7d07a7ad9eacabf4bf31567af5ec269552bb32e6fa2e3559dabb7e9b7d75a3d76af6f2bc87cbf12e015259ffdbeef4dae8e6c36ea5348a7b145ebc78b1572aca8301a2efae38024a86996de5f271d1f4e38f5e29ff7d37939dabda92797caf275d8ae35458f65ddf8f434a6bf1bc4ebda3df6b387dcafd14c8aadf247f30df1779aec8e06fb5a27aaf4cbaa19bc8ef50679f7371cd6d75ab434b459d4aab59172384de7847991cd6af45bbc65378fb8b833d5d423f9d51c75dc25dc902fd63ed4c0cbda995254f578ed37c9d)))))
(br 137
(pk 7 29 0xec833375edd1ab14ceba91252ecfc656d53866862ecdf8805e64d92ca978574f0f5f79bf38ab09975cd6d53a7ff773805e68bdb99a368faf09b12c64e6dfcd0b39a5fee52e4f478d6bd6716a86341ce1ff76b0185caf7bc5c07fbcaf3a4d89205daa1)
(br 91
(pk 9 39 0x69a37977c900ebd9bfb77cefa0eaf239de82e1ccaedfdd24beb7f1615c68da014f974e6f776bc49619054bd8a399567e1c2ff7fac878f3b7fcb3b65a676891ee2bb1654ded30da2dabbae6d4b6e01c95d8792425878ae2d579238e7753e870901feecd90feb55fb927fd167fd082ef56fcdc7324b9a6e0ba1c82074baa45869fd74962d0988f94dba8ce8584805d63bbad741743bcf169280578e1320a6f34f79f2ea4a1d863997bcd3f8045a0d3f3dc82c2a0116aea7f0f927fc4b1ebdc3dce669950f644aa6d4937d97fd10cb24ca69fa1dd64716bfc27d9c221d9a9266fd5100f65ceb3bd4652a7415cdfdd0db7cdf8732fa5753d3dc57410c8929628d5da1302dcdca457eb14cff743bd53fbe82ebbde8792a6f94904eea70d43954c8370c27dd22bda2c1efbb7c75f57b618d4dfbbdb87a5395c0ac3c252baecf74153dd149db7bb388797dbdbe353d44f76c1d6755de85d95d7557f475b7ff9317)
(pk 9 32 0x5a4276cc3cc233169e74f0d90163da7aebb227ff359027ffa89e3f0aefa764a8390f5d877c86fe1926f036fddaec9ad0f008ea1c82a63676e1e97803320f75bf4f13c7e1ab78f2e7b6714327bd06a2689d3d6745fd3ea04136153174afda1e8ab6d0d2d22f8da1f35d70f07beea1837e9d40d1efb94c810d8ae5e1eb9c97d46f3a1f67a7a9d75ace1bdbc905e2e178ecda7d42a20a7abcf17151fe743bcce743b2d8aa429920cd22878bb145a12c73e9485ca1c59ce4924d51d793594398e5981bcdd66d0e85c93dfdb321cea1d35458b5cc6fea84de7da6fd109ca71386b577d198f5e7de0334faa8baf6e89e52d922ea6199f4d893770f07333170b496a89722fd6bd78849ff3e4fef9f5be9e9b2cf0ef922fde2780b4ddd24a9bb40e6e497781a1e9bedc5245c0b2f00c761e016a619f6417bbd0f55374221e7e83c797459771cfdc1735bc419f6418ed7ee910d9785e913c5dc1512ff85e5ff98b2739b8e64b7982e917893dd98782f13e972871787117fbbe0978b88392bc4e7da06765379b13ceca0ace2f1394ce9174fe4fec38aa1dbe13e83dd1d25bb522f305c0ef416dee19a1edf398f5d9eb95))))
(br 180
(pk 9 28 0x7ba7ba4af00dbebf9a87b9d96d1e3b14d1ff0f3f89a13bec0a98475ee52269f60556735bef643dcaf8bbfd845342fcb6bee71351ebbab0af8be68dffaf35599bee6bc27d95e4d7381a3f6e5788bc3deecb6e9c2f3358195ea77e7b9eeecb7d76beff9bace85a1ddfd5b56c2054eeff22e9ebb031d9bf9fd0f764fb3fe6e269ac5b3dce92db3fb2dc5c76ec90f7deccff4fe641ddc8a4a71dc6df5da4e57d584eb38b9574445eacfb35be934873243fb2dbb78be27fd191cf09bcf3ab13b640cffee7833d0f2f8ea23b81bc39a4e45d7e1384deeaa320cf0b60aa1661598db8721f35fe60f850f51fc71761f667dca9d2693663ec5b01d151d7f97e3285d5a61b5d512a95732c352b3faac6fc1505b47d5bddcc5dab1de13fdbe9fd1e61735d1dfd196db6f7fae97e3814dc23ae93edf8e952973cd0fc743b9b2de686a3d3faad45bc65a2c9e14d73b6616c34bb26bad56ad24ca452def72efa4ba746fc6cec17f3f934e7aac263d06786d670d2ed3ca5f6a8ab37e0aedc791e6f65b5d89d6733c5c5caf70aea3da6e739b7d45ca6a550b5527f6f19c693233)
(br 198
(br 125
(pk 8 21 0x1be73d9c8bf496e33eedf4a8d2ba3edd25dc89171fac9749a0d3bf99e09fd72dd537c8fc1cab9973697596d22054e732cb2aa56e4ad60e349941bff0a77c691b47aba39977be4bc1c4e458eaeb7e2e379944bff39d56e43d6163c75cc8bfc652aed34e2fa76031332d8b48ca46a8b773095d669d96f1a432348a477be2d30b247d572bb1727f66aae3284f7e05bf51a5a6a74386cfb0713ed6f150b77d99c8f07e39fea5dbec7a34d523c6851f195a61b7bd59768ba2a8765b7fae8d743167a1bb3f46f1f9177f9d33436ad194671edd61fa9d156fccdcb648adc753c66b9fd25d27d5e1)
(pk 8 25 0x185bf528b5d37e65855a9b0b6bb14b67fcff87c6af7677cdc25fc96f5194368f0fc0ccd527d85b79a1f871f63289f9a6709acd59c75d266e5b5f3fc337b364ee7f8373b0accb390f766c81ba427afdb8f5dbb7d72130dbccd677031dbecdc1353f89f9a8aa2db735acee719ffec83b175d06ffc4d799f6858194867578d47b7589a06e96156beaed377649ef359149d98766b648bbba1f950e7d0cfb0b650e2e5cbffb21a54d5bb355abb61ab0ed1743c5edc8039b37229327acdd9b0e038c3c5e2a1d94994af0641277d2a9d0ebbeecaadb76f0bb1d93c5dd6ab157761612eb30a61dccabdf2eaad9a32599cdbf0d6fd79f8ebb74abd74f3d9adadfb91764eab1dc3e5dbd55e5f42de6e932e6b7d2cb0abc6b7dc2714e662e69))
(pk 9 20 0xba7f9ffdb7b0da2cb2c25f882deb719a9edbaf61a05407352ec364ef31bdbff4ff067f869cd3ffeaf68f6cc3c76e685f50ea85b3790ecd75bea16ed8badc5fa213c8a90df173fd480e73db736ed97581539acc555b91773c8f1b0329b44d932caa34abd27fedd766f1a5846b561dc7743ade2ebb39ae90f7d578d7b21d97498dbf14d61ab1a577be516facc915178ae9cfb7dc7739aeb66cd76474ecff82df6956d9378d291e71cf164fa4fc2ad32c16c659b4833cdfcf75f985d317ab36dbc1b6f80be173cdfd75d39a45cb79137cd21fe8f25344f556e533653f9cc762de3fd1166e8ef0b9cdfaa5b8f4ba6f1a45ddd0b0f5f56618f85b25d28ac8effcc28b99c1dc5c5b3fcbb1775996ad559bd1e7442e8f4984d26a245175ba1c6765b364e7bf1cabae8153b498e2afce2dfff6633)))))))
(br 158
(br 137
(br 174
(br 136
(pk 8 31 0x1d97c6515bd4fb2391435df80cbb736681f192ea6cefce2d37fbc97c9a7c7077ceb479d78ad569b03e2701ac85e55cb95e4097ceb64af0592ab275d445f692d476cd168caf545915eb62ad7a792a999ec1daaaecfb95054af6f0eb595477de2fcdeaeab6b7ed316a7e99e9a1a2a9be55de22d7c5c4f178b5dadf86a7e6b09b73568b53369be76623e9fb7e8f35dd13018e8cef83b5a8373813af45bd92a2760ebd999ed6c811f7ced5c749edf9bc34d64ad555a3cbe33be7e9e7b7)
(pk 9 32 0x317e73cdf757799328f05841e544b6a190380ddf6d37537d0fdc793aa8b00ee8461e4ab33d9aa19ebee2baf6351312cfe0bbcdbe8faf10f43fbe391c268b7d0ae2f320ba86347bcab7de6136b7695e824ac5c748150825954df8bdc4f06fbd78352b37138bc9ba206a7f783c72705cb265c74de13ccd1ef92bfcc36cdd9ae73ecafb3a2c37b57af1a2b1abd7b58d7420c43cbef615e749f0f35a8516f91d44f5915a3c4ebda6ff4bd95ebda7ed32f255a634bc45ea3eecd3212ca82ed5c695e93d427720b4d9aa3173b2bd171d79edc78a096a34c3df3a6ed441ba5739c8396b7b3cf2d6da0baf5a6b21134cc843f16d4657a6273dd4784f34b5adaf3cfa2515b464bc5adb476111d2f68207d3705c941fc69628b55a33dfc4f1d12cdf8d57a3c3a69d302e3484c76df86aaf9af4419bef45))
(br 104
(pk 9 27 0x318e7a6b6e2f5145c09fdccb7cbef3d6a6cad357bef6299a226cac62fe91d3a6f7f044ef733520865a6f1fa2fcaf8b8440fff514fa0ae2ef70b67742c5e594d779288b0f208c44586dfaf0db68375af45778caaa1f6fa850f3bd04efa1afcef7330c68af452f1396d1debfa66cd95ac37e3df3cdb6cd31121f1aaa2d2fa8ace57b4d209936c9d1735a795e59ce6ef0ff1e13c45ee5f9b37fa6bea3ebd54fb23937e28b2bd549c4f1a7bfd6df25dbb0ac2eb3827f79b9ad420c27d7e8a348b51eaabb59dd26f13869ac593a632f81e5b0e8b525455539844654333ace3488a9e2d778fa4161802fbce4a111948e8aef5d903bf479deafe9378689cd6772f819d343e67798a83b0dce2b284c8048ef97d1ce06dfad42bbafa8b8bdde64be1dee8bfde2f7d9b5753a6edbfeecb733)
(br 195
(pk 9 31 0x28382fad2bc9df5cd7677b18baa35e9f5082ec13c8c76a15b4c3f84fa1f327e4a9f2cf38af275a845de9f9982f4a8d5ce53554f318ad27fba1f1781f0a6f78b54f0fe13cac6b67de113ec26779bd7ef57caa864bc133d954230fb7e69adbb9e7c2fb695e3533068b0fcc1413dfe83fbb9b0e731fbad433de8baf79917a135864729fc177a8d20fe4b798ad3ebb2a8e2ca2e1fbdd3759d3e412cff5b743ef6ed0ec4afbc2c22a0ec3064c07398e741d6bee77ccd6d4ad31eeef4aa8382ee639e9996fc3b7bfd27e07fe7ad66c95321935ae995e942d864fbd6de716a9f5b4e6ed0e4b7dd16d95b726e557a37f78150993f39b7e8b6dd6aefe65333bc729ba12d46444ac113531bcfa43698caf06a0e9fd7a2d0bd29efce351a58a27ed66c2ffa0b9a69fe23ddde87bb417318d7a40cf7e70c98c0dcff49e1959798d39a50b9e3c278ccf8bc33e63576b15de22f862f454b39a15f4869acc69fe5b)
(pk 9 30 0x8b208bff91d8b544e665c5dfbd69264b550e61e0d7d95e4e5177b7e3531f49eeafb388a62e7197c9d07473d32a3490f73af8af126e63da66bb5a8443f3ed55bf208e996f26e74b7c832a5eebd16d63a6ecbbee2b312537a2e846d97e8595761b053ebb0d228bd7baf24d55162093a852a11045acfb255dedf97fa66c4acda6e8796a64ad49ace179508ca1d9d066d9ce8bd7be4a6dd4e79f0fc3516bb3650630ebe55e6749d037a61e7798cf3e727e47c29a038733e4f9a9ace995115e66b1d4a80ec4ef2f3bd6d5539a669535cd936f50642e1e8e0ca382e3a57a298f4c452af380e23ea0ed339a66134d8c9869f31a5537ee57ddbccad6b06de90f2383bd843fa516f5af3ddb298ab533298150d2711e55b77993e8a23fc95ed6564a9de39b367e4e7ba55b35a8e7a5e67bf886ca65e2bb86750f228bf2f159d872625a98cf8bc7606c36f9ccb69142f9fcdb35571eec6351388808f76f2bd0f06f34ab9dbf0d1d45da69e4f98a6d0ffa228f345015ec270656805cc455fb664dc2caf9f8459f4cda66bb50cfd30c279a194f11de66b7d278195b6f96c3a458f))))
(br 182
(pk 0 0 0x0)
(br 145
(br 127
(br 161
(pk 8 25 0x35caf0b6aad2e7da2cc71a96a16c5bbf259563a8b5eb042f28e34a297c1d575afb3845a725cdfb98573d5d03f45a28d2b697dbf21550dd22b5583f8d00b4ec159ce9642d8d4beba330664e0ef071bf2e7259a6d55b49577edb06d5974d2cd29ccba298e22be6ce15d0cbe6ea5f59c45aa670ac27e96fcf63159c3b0acd2292a98aa41c652989ccb8ae34aace6df9e833d702db2e2c8b5da55dab0ad380e2cdb5de5394e149c59639cc0bbf43d7fb95e35bb)
(br 112
(pk 7 20 0x2da4de7d459336f7b95e342639a39db9c2936987195b63497d674894c8ea12b22defe79330fe02b0ccd39b73e0ed7a2b999cd4f245d91dba98b353e4ea19f6b386a2c74a6330c8573e1da859a7d8cdf5e78d56d0ee9d838a19f3924af965bfd25da1d5ee94b)
(br 175
(pk 8 22 0x3b99491d39668ac53e1f392b665f32e21f864f0e02c32027bd58a76f0a43aac0225c690550c6fa16de2c6bc3aac020a6b9dfd096ded7de431ddc560a011f9be013ec38297d430d19866e896d477009f6fadb88356378cc325a3497c167e004afe70acd3116b4b93f3539d8e05a70d56bf46294e74097bb33d49750cf5458ae7625beb0c3353dd29d57ee06da70ab6b076690abea48c94f0e438a6977664b168d0bf1a6945)
(pk 8 29 0x5f22a9dee8b43905bdd14b6b4eacf71695c7b59c8bbb378bffa5f6dcee274cfd7dcf5bf3dc28ec4a675d9977d24d7b55459eebf27f6e2d299921d2c23be94ccb98d54287b7cf718d3a86df43c35b522a7f1da1e4d792433abc3699f714f6edf8b4af352d5665752ca9db761af70e3b5d84ff50f22a2dbfd2192543a2a620a3698e411d6fdee2f8cdd228b54edf19865248b6216c38d2df3dc4121ebc855bc902df90f55bc1997fe8aff7f515df33e579b48727ce465dc198717c6694198f7af22c3833fa92df1a5bf2bcda57fabe5ad95e353a27e25da6cd1939458da596fc05a2af95516a9c8edf1a617ae311146204ef6fa999cc930a1753b89db737a86bcdb45eb928b2ab1399322c76329bdee3d6d89d4d83ce43af90e3b02aa1e91a7cf))))
(br 177
(pk 4 8 0xe9acef8f7d19dbf1ab5c496f3b)
(br 122
(pk 8 25 0x1d68a9f31fb9ab8c74c953e3d4711c18c472e7aed7b45a3c76bcaf5dab3ac0d4579a398af6bb1a8195ff8ea0eab697551d4796a48345a35156d01d9a39779dd251ea769703e25cc774976ed170e43abdbf490ef59dd838953f2050b3ba48e57ebb15ba4ec2b496f01a493fd24e07bbaf7451d89d253c3b0158a7d1492344b8e504e909c198c0bd6cd4f95f24af477d6d7b73)
(br 103
(pk 6 26 0x34724bba8354c96920d632a06e5b25a4ef2f947b6cdedf837d41685455512cce22edc05a71a45adbf597caa0d76af2f7aea1)
(pk 9 40 0x7329fdcde132f94ccb7762f669cf3e348333cc3357519324d7615166f194692fc26534f991ee768e05f1176d62f92770c86528667c6f391ec47530996461991c8733ea197ca6cd17fb82bf793d22ee5bf3957c8c9bd4bf2ca2d5d46d2567c6b63190994de265b92490516a7de24ae5b257ee1859cee55bdb706eca5dd08334a33b11a897acef59e3c2e8d5ec1731d76a15ead5a6760def618ce5f31a164acf9cc6a8229eebac181a655d67754fae90e7ddd64a8f19d17b61bce5b952fc5e339dd56db0320a3c6a3b78bad3c1bbf22c0cd67a15c05772e654e8717a490ec40a732a8582b0e4962bba73956fe7c4b69a8e1b416ac6227c9fa7626426fac2a2f0c82806ea161899872550433545f84da61d89642bac723276770f64ba46d78ba0d3b238cb6c33f735b6e5345aed1ecb6d941a833f2bf5c015d63d94d257e87cc649b6e35f2bd8bf4719c329f8f4da4fcbdd58b4e8f81529eb6d96bc4b8d3ba55a706efcc7008ed7b253190e4b8ced2e5d36a2cba8ed97bc6a1077d2bcf6ac872ed791da5f0c1bb63750a33166874145)))))
(br 122
(pk 0 0 0x0)
(br 136
(br 127
(br 174
(pk 8 26 0x1155e8b2ca7c694562b6e11df277988d7d455deea0cc69b38c80e0588bae08e8ba66a08bdfbaa795f7a0e94ff2059de5a03af48e3543b37ad5427d57d194591a0ccecaa8ef595004af37553869ba7ad79749761f3a1632cb48adea03cfca7aa739902d9a2ea7580ea4be43e9569a7dbb24cb28b2fdd6116f75e73fcace56938bf5235fe4ace722edcf93b3eaf6591983337eaf45471311c331f77b59c5e5f5d94f2a3d2ecad19939ab97b4e102333eeed6722a795eef2ca665f7589f7e0d45f9f40b7c7768f62b578fb956dfea997a57820e335953317787e4f6fca5aebdb78c727f0cd9a0101cd4597d98b6e27a93ac1f1a50e0cfbc0cfbef6297d56ca869a7df)
(br 204
(pk 8 20 0x1148b57b5c0163e7a0db5330d539ccbf57ce22dd9169e2cf57b716669114aee97c3f39ba57b32cc475b488154545a50e9c66859b753b15dc1997b7c45a386636845199a4d7aa07cbedf2f619b788bb7066a48aa788b4e0fc9c2cebc5b7a77ef0b46915e02bab384c2d1a34a294cc1c9c55529e596b832e6ba453ba4e202cabaceab6d94ea40394ef21b742d87ef51598e52b3b6c4e1369bbf5e8eccb3119833bbeb)
(pk 9 24 0x6f7d8756a9d0b6f97c6faf3baec024589cc5deb6a9e545595139d189a8aa34be6cfd6139746d871d19dd7243af4d79e1a69cb24e9e379dca7625d3a5ef78b2825f1bdde69098bd9575b36497b52157cddf2edbff46604c9feb6c335ec13ddb78da527d1f8e83fa7579761fd50a466aa8b479522d7619954cd54beb579e43d38b5da1c4a7cd2ed8b179c1386776bd8da27d557b1456a7ad11687bbd711c6943864695792949168bd4e3301c3f5eeae0d2c1c3f2957be9be54bebdefcf93eba16a7e1c23c58093e7a5f93c411d4faeca6333be16fa7da2873fc9d14e7dbabd4264facff55e3155c0185949df6e0f6335513ace77fd08ac5da7377aed7bd4a422fca7825facd27ac905b0cd7cf939fe89dea53af6999cc35f6bc5751fa907e9e5ec99f1d633295eddfbe07f16ef6fab)))
(br 121
(pk 6 18 0x527d8c8e8298b2ac1999e1b5ebb3f199ebf9fd58f5f21327f7b238170c1aa5f7e2fca47aba5991c758e19d38a1ea87d8dfa00b8d5ec0f8506f798da5d3e47d753804336daacb4af41)
(br 115
(br 112
(pk 8 26 0x7ad957795ecfaf620ed88e4d24cd65b4bed4e130c58a8ea20f3eaa47134874175a9c26be09eea5b48304d4750cd2137e864ded34ec6f23806bc5f20be9e6d64989c4d3e9a5330d264fb2b2f6cd5515bac799e67537bd42f0556712669cd4fe26326069b78bacb48ca2b2ccfbd98efbdbb77cab0e0baa51f37f76aa9e4c75b1ad9f607195e7a1d890f22e67798e34a6ded2c33bb14b348ad50fce1e61ae606dfbd83e39ad40b18d39da05de66d2cdbebdba59c13f3032bef6a70cc05bcf15cf856aa3d9058f58397cd629f9df6b39bfe9e650e1f1f6563dabcba0d22799946f3e6bf1ac66f5069d35bcbd9bdce7733167735ec333791c56038bd3e2ca68bdea7de5e4c85)
(pk 9 22 0xbf7a9ea8e06f101c82c8277a4acc9f871ce1f1dea18471ff5853b6ac14d631f4eb3e55c3e61c5431cfc390e83a698a050ff4d5d48bb53e4fb1ace65c1fb9905af5e618d24fb1d39ce9982bf985e7aceb5589d3cc1cc814b38bebf7e358cc139d50e57850613866de09ab3b782ee78a916afbd817e87576bebcf0b66b138198c1f0add66db79e4af0174df30ed3d5605fe98d0e199ad7b378de6515ef2f614d3afcd0e632da3aefe9f1b59a0c33496f8f34e77a093e5b46f23e1aad3ed74e225e4af499e6fee74babd4010873393d3f1900a6c1a45f67cea139de068eb32ace701df83a837d0fb73d15489233fe73193e9c14d3e4d1643d752fedf8f613178e8329c5e5da75a1c07df03a83737d06f68f53cdf37cf6c729cafef2b9dab396687ec980569d165980efa0f9bc2d56277))
(pk 8 25 0x2ce066337a1c073e2d6aedf158f576619968f5ab350e40f599669477aa7c2874b43d323ed4cbe69b432f76727cf617dd9777c560f4ec6515a66b3e180bccd76323654950ed9d0b1ed3ebb4f052f1e87418b5672cc82ca5d764f6ae1f9777cba756fcfad93bada6d68745af55681acf3f0988b4faf685a9c0fa7e346d18d677aa16ef61b7e4fdf410fb3ab393fe83416ca9d13ed82f7312e36ae965de4faf4b2deebe9))))
(br 96
(pk 5 13 0x19635d7d798180b1a80e530e8719f1e9962f)
(br 105
(pk 7 26 0x1071ec9cb695f8ecde39a0b12e34bd516df19d83b5c8ef93146febd7e2ff5c5f88a48676fc62a79b1a43df5a495eee112709e2ce708a1764c0ad7df076c47341685bacbe34a7c228f5457caeea0aea76c4ab5e575b521ff30a858c77c65826bbb89fd71a51d64cafdd52468873b11f5ef619deadd4be5f91c658b56a55abb2edaccb)
(br 127
(pk 9 27 0x17e19f70c904a61cd5ece3124c68577aabce18a0bcfafda6ffeaf62fc324984c677d39ced8af4960132c22ab761f8196f1bd887edd475f5da0a5e8164129f38d316238ac4d5f0cbab15aedae87922f21c53922b002255593ce0b8651dbf2ecb50e598237ac5af35c3f8b7de9032e28b4c79c42cee5986f3988d294028727e645657851bcec6fbd24c585ff7bb3e4e847d45ec94557b5689c96111a45aa717989770e3a43eaef719b7c6f3b7a84c5e4a349f7a6ef23b7a99750c56c309ebc69f7459eef5b395e3b5227e48de76f26088d22f5aba4a6932bcafbb0c95de976b3876df7b21dd354a18ef2469fa1a5d9d3a77c1daf61c29860a3f0662b32ca8af15b5ce6ed1da937ebb1a578286607fab1e89c4abbbf7cbb42bbb3983f1a25328964894d3ee538660b80ebb6f8332d76a1dae1a8b551adec19b5dbf6f928b229ad99ae5a9277ac1bf1593f5aad2a1900857eb3bd78341f6fbe7dc27876f27b94c96df90426df5597c56d73dc6decf7928b551d7def)
(pk 9 39 0x22facb335a9dbc8577af637cd8c95ec6ab490cd5a2f2c8b43b0bd9dbafcc3360e0afacb39db6655d0b6290be9497a9257c95bc691ed4a7c0562bc71a42625aaeb54960e43c2cb22d02af99632bd45f1da506bec1b3fee0dad3cd040a5edf63d8e96f198caf54d964be41493a684c19f57b583215d6591a4182c524ad4abdbc524e39cf8fb7a84d24d6347b568fc135395014ec4baf50cde7dace0cfd4f3d73ae2c5ead2c9af7e2501c150161319331d155a855d7a8969cc63ab0536bd629667735fbc5e15ebd0b494397c691ec458f6954919c96c55f6711e7c3be955d52494cde50fdc5edf9046aeb1e8bf67bb1e253f58c8290b2ad76f2c8b58a49552a94b399cbe61a7e3391c47aaab634f867e9568d577be0cd369232875594df2475d2da468f64ab797c0b5a9f3d75d5ebb3a39833837acb350dbdb32c8b4cab400b00b7c592cbf5e74fbbb44bae250a2f1eade3aaf053eca64a5f950673e18cdf8cc140169c3bc4df994f9ad494caf9517904755abb621975b2c75ebd51bcd4441f6055795a7caf9b95554937fa42b051118dde34a7c3be7556fddc1131ab0cd4aeccb1afd)))))))))
(br 160
(br 136
(br 127
(br 175
(pk 7 17 0x24d78489753806f5857b0c9ab46617e0ab9d7558072f8d55a27a0af467be1d93d844c438cca5fd45ed7c5956db13966faad490981553d0984c2beaa0d926acba8be5647209aba5d6bc32602575b9034cac4af2789a28131951516414960b7ce627297ddb8c2dbb0cbd93d0414bd89a2b6ce63b02b789dc7)
(br 189
(pk 7 24 0x2aabe7e499573ed16bb59df514d998898fb0c985b235d42f13db869858c213457d4a3663319df20b0445aaf6e7d9d15ed9edd48f5c2de1cf4cdbd5a450b3ed56486fd6a24df3f8b5e79f66205d64bd1f73a161c5e7afeb8e66f5d9f6a77ad091636e2f5c331a48e5f5506fa9eaab1b4e3adadf6f1bc4161ff0bcf026edebcb265dea32e3318a285b7473410023f5200f9eb91bc3)
(pk 9 26 0x21c94e6670dae0da282b82ce76bef80b0087df3b4c4a91df8d2a119dea1aab79e620bb7245ceb48cb7ada8de1b5dafc29d14a58bce338989ff0cfb48c9092595bad4ab9bf9b5421a4b407488c7cf129781752d1d37a44dfc2b4c48570d2c8d2db50dbe2f5584e333981bbe1364aadb691138bfe89f5a57efc276fc210e07538eaf3c3643e98f475b7ce45029945eff611867f6a6ffa9cf1542d78c2a9ba694419116587246fa15f029abba5161faac7d836aa29cd76275f1da846bafb7834151c5f17c8a156a172fbe912ae4a87eb6e278ed650a8cc65c7e9f1dbe20ec51789ddfc8e539ec2dd0c19be9e383d0dc22779337f6d6d2105675c48e19698456b690b66196edcc2f2e499120b14377e308cd6ac513b797b723635724d3f256287526444fb60a24db6bf312391ffd45e3ebd6996aa6ddbe362fdb718857ae991620e2624fdc279e5d620ac55e8b4ab4e45ace65c7b1d75c13fa1e4f0b071b45af35)))
(br 137
(pk 8 25 0x3397d3cc5550e69e347b190a7d39aef689fde27b9e65c4f0ddf862aab54897de647af2f6997f16aaf2ea70339ab433bf1cd7cfb5aace2ff6e74fa06473ec365f5aa45da2f5cbd426c713c75022f8beb2f55ab6682066bc8e1b12b5618ed16618ef5dfca2c65f44aa9d0cd0c8159c3eceedd7b5cb780ac4e694b38de5faf372e4a37afde5f6dcef31d58504690f6c65f0d92ea417545de1b3882ef6617caeeb43aa79b737f4fed31a5b32d2e72a8ad5a9fcab96919c36e74123e1d1a1a4827d8ad7b31c36b397cca3cf0841c273d0b00b9c6fe883ea3ef9a529c41636c5105b17788f8ea262ab9db72fc655a4711f9f8c9984b5aa02c8f5eef7a8545167a44e6b)
(br 125
(pk 9 25 0x52bbbe072ae77a0a150d5beb49af09be94d02a4c7a0e5cc3dfbe0153bc5b7b503fc2366f8e8bde7bbf6cc301e49cf37dde3d321e5df225a9574a3a402f16f3c4a4916b3009cd22bd229d0ff086d8c523aa715c75618a4c86d3f31f38ef0d98c3fc2b3fa94e0c20b7d459044eef179f5546f10538c589c59b38b70c3692f252ff23d9f60ece7549143ac8f61ecb4a5c2834dbdec06aab2054759f8c6db8d80c369cdb877e76c6dd8cd76a1ac6976d9f5075bec6baad5da860da28b43c700e854c62089ef122c6bb2cdf2ef2f2534b3ad20e9ec2943f52453c228d906d49155f0815845a634ac41b0c83f43b18047b6098e1b49e4a6ae71b2fae66b2edd86bbe59cb48b3b1225b57aff8039cd4e3687b7a3b59c2bc50e054adbb6d8463b17f9bf5da9c0dad82df0d89523242d59d7a6b3992a1de7aea48c736b7ddf8619e9b9)
(pk 9 29 0x18edf4280b0fde03af17f6a098dfef54d2a697e7353833bef1cfb00ddfbe3c75e3b5e2c32f3ee806b4c885aa79acfb71b76234b180778af47db9a9c82635f36fb6552ae18da4813b7495aff8aa1436fa3a9f8344b0de600d4857caec6aff488267d8d6253e98bf2992636db6ed9613082dc3540d6230d50d86f98d2bd81a0b0e97bf332865ad22ece57999e32fc9be44d0db54fb3e4cac4a44cc2098db4d194be063cf0af6d340e7c7fa0d42b0d4e5af35ec1bbf60e658ce34a0b6be4ca5e44b814da6dd541beb6ef0b4ca57bf27175d406c26d7cba91682dea5f1a7767ed37094a086648091b9fcdfde798cc2654babd522db98504c21327fcfa2d318052494650b2f4281b9c9fc89d469a49de17091f379569840523a53f278664ef5e0cd68d29cea37f31c5a73d3f988e71eb5d4f5e614c63f2682f0dfe49d7d50d92d78bfdde875eae9280ac73255a71337e1379994056cc9b945))))
(br 137
(br 151
(br 127
(pk 7 21 0x17fe94ec253d9d777d5516270bc6b5dea37e54c992a2d895b3e0acf5ac51a883b0a81f5b45e65d766fb144e211ccf0d16f4e5fd78655599703ed7aea3b9d92b0faa8b3e0a9c6accfc3ee0db861c894a8981384c5a29542c2dc3c07f3b9bd8cbef550d7b5dacee717a8b4d5689c6a1bbf0370956bab7e0d1337f7621551b39bf8b3179c646745)
(pk 9 27 0x29f7e22aea9545bc576858e4b6efb15ce3287cbe6f7cace2b6192816e83b0a97e11569b70fe9c45ab4bfa64b5b89c5bd752bade9d9ef044246351a71cb15de57d587945675d97987cdce4fd861968ca88799c64db89db7c9d3b26339edc677d3a9fd0b1948e1b778da5bb9c6f8ca5ba2cee1aaa861df95ede613d73d473ec8c9adaf32d21b09b6e4ae16b6087b37c68df77edd4315aeaed5d5ae2f7caa8afc1f0c8e29c6bbc95dd7d0f8beb38edf22b25b6e130c8d0fd0fb585f6b538ca1f55dec6cd4ec35f272ceaea62aba86ac9f6bdab4bbab191ddb48473b0c892edaa7e77e1bc45b6d444b3e2869add8a2d8ae1c58556a639ad2bbe578db4ede538efadf96f235765434a83f35bbcef096a37d3b0d8adf1973a556d43ec2d7fbee7b837661925ad54ff4f95a4178d54e34261d3d954bff4b269637e4becad20df73cece09fc94fea2cfe69479d1ad3ccc6761bc23e47625ce73cc75dace3928993b47444576296916c36873e62b25a2d76477cacef53b27759d7a03bd516352f0b6ef1d99c766d426f50d84544c685b9d6453a7ebf0f9f4c38af50b68b1abbcdf8d2b6d436595dc345))
(br 121
(br 127
(pk 8 28 0xc226af6aabf191de175c4bc324d846679057abf24c65ab9dfafb704e9d5a5ec3fd79de9e17d2daf673d4bf2bc2804379c1aaa139f1c49bec761bf08a0d7ace0ff5618ebc131a361a98c9ebdc582597e40a44fb1daa86da6827717a7c7353186dd87b0c35eab3ecf61177aaa086a7c7539d0d575ce5a46553a7e4a12550a130ea78f6b39a75618c68d837b7aea0535c0a3626ab1973fd12cfa36238ec36343b25e41fd720df38ce3b499a2090f2637f4672c8256a4aaa0a698ffdbaa934d55a0f8fde5ed643ab35445fe1ab3e8d9de1febc1b3b2afd4ab2b709267db6ef507f1daa9f69ce984135e77efc6532e7ab1aafb835a69f0f)
(br 103
(pk 7 25 0x144150f39e6308b0aad7ec33efe8fb1ecca0ddbbe5ea79c59f4975a334c626a945e6ccf705abc693208eb832c6338d5ae64c8792d4ef3c696bf79f414679ca28b11c69ef3b164ba23e9af6bc698570b757bce6fd6bdaff1fe0a6b9a0532a703d895553bb58abd87bc228237ec71a80f9842ef97998d64fe9bf7d3202e7b7c8cbea087bff18fde6aead2ca874fd9)
(br 99
(pk 9 31 0x2f96a5aa0850cd5f863e2aa8220890dabab257fb8047614bd15da6266382694d1a614976625ff3516412cbdefcf26ad5a5ef5e140b484d78542dbe38caa0e01354fed9ac99f63b5dafc9c61e43c5fda9a63befeff4fe3d8ac05be4d21114e4a3b7f9889b18361217fe68783faaab5e2ffaf3575533bdc578956aab0c224f8ebe4b6380ffe76706c67094106d3df23bc22ccb2647c817debc023b39e32c54fc69256186cc731bff9c11044be1acb59c5a616b2669d5836962c83e4f2bfdcafe70d20a562fd0f73cf33b19665f3441d4655f3cd7e135e4c5f59fe41f8bfcddf92c0a68d3e62ffcd5041c373e3a151058392d67098f1cb970bf32fd6cab0f28be5ae1b12ceda634555f519753cd86f906e8a7117df27b1900e41e769b5d4a257bce1fbf515e3b9dbe3ad4bf0a09b18f1c03e14d34afdd86208835f841d4962bf35757bac897838bdd7aed9b5a43de2a2c55a92c56670bff983fd5856fb0b49a905a5d6d179c9e63617f5d584685e090dafaa0bfdfd7aa9021ac22b73af984b4ad4364b7383f5f2aea26502b9c658a112509a44afc36cc3425da6318d05aab130d453e395497858e2f62540f9986adce6125d10d308d8975d6ce538362f0a33f3d9)
(br 91
(br 201
(pk 7 21 0x5cee2151abd02a0b575fb65764ec87f7998e053243eb4baf5b538bf6145efc3661aa59ef6bd0d5d931dda1134d62ff53a08ece130f9a1e1b06f6e053c704b1815d9f53d79dfe539923f2ea03e3934bb5ff72783fbb28b79983d9c4fd34f5ad21f44d358e2feaa5805414b1329cee37f114895769ac35eaeb9cc642e8904aa5ec29aa214d43255c1714b539cd)
(pk 9 23 0x2e8454e6cf576337e6307d167ba329a7d6cf10fd757cc98a3bff32f5bf338a7116387f88f6435f213bb3b3ce6ccf323e655a29d7e6ccc9977b3b3670222d987bfaa0ea2d8252c3619fd411ad55878be77988961a087b169190aa64da55c499b86ff5cdede21ecae1929c4888773ab4d1a95778b0e88c3d31d5e78e5fe08d17784b1575e235638ff1151099de652803e7b1f1ff26208723255d72ff2561ded45671dddab95b58abd110c954d4535a6ef26fceebd5d1c8c71b208d58a82c32b3a1e111a09196cc7b698134e6fd8ed3467629bff1698f6223a86d8c32121fb4d3b21fc72ff09ace1b20dde10879aa9d044b658cbf36b86dde2ea9d053f668f647e7008cba27886d6d2de44dbb03e8b20b016bc7df8baabf3a8841bb0f8fd939fcc41c47135f88b77e9e10ae2151f1cf1ec8d3357b7b14f7bad3dd4e0bbc5757a775691c35bb126dd760bd9c350bf5e9b4eec55c8af3f3c505cf542f14fd9ed5ebc44453bbaebc586c55eaab5cc85))
(pk 0 0 0x0)))))
(br 116
(br 127
(pk 7 25 0x66a0ace09130bf5973ab74de5db72cf7baf204df178d2349e59c6c4f61ed80b5e767bbd41bbb632bd54bbaeb16319904b4c37de1abe8b3a2cd6bc34a2d8ca7ef3a5504429f68e15fce12abefaa3eb3988ac811ec1a36ef0a1131d7236b6c94c68b016326c16f)
(br 103
(pk 9 28 0x164059139e766d6a817c440e99388c76d83fa9bde61d995f457b1557990230fe8ec5edb8b53987de55ecfc8c34142c0a6342ddfea16cf9fa2f5d797539906cd059afb5eaa6080b8b77bcc40aac3e6db98a7417782f67e4963b59de5c487798a0b7893bb7d6ceca71036ae6d97c0ddef17da456a6e5ddcb829eaf9054095fe6fa1bc9a7dbe82c5b0742f6e7ae6783ff045e24c42d96a12b3b575071798bcc0abcf593b2fb2bc290f8302a046333b755110115f79bed7ad5e5c651daa9542a517c32e966fd4e82bd6f39b82d05bc4410fe78b184bec9eca5ebc0bbc8dbd7b791d90a22354317cb56fbe8d224fa1441e7205e5eec6f8e827cf64235a08bb2764297e2c620a7632055abecec822de8b3ec35f13e79c64df9fd5a579c97f1a76c4f00e6f0b540ac179736fd9061bc764b538919ef0bf5e945d93c1f2bdd9416d97ce798e324e3eabf)
(pk 9 26 0x7602f67e5de1b17c2e42a4cb4938b0dea911337f55e6f2e4702bccec6fd7eb91987c280b2c85b4897c9c46b6190a2228666a9f279165d977938b661b3b22de18677cdf9045f83ba9e0144d7e050cf4da578e147c5f73c9c522c350c0be6b38b5abbf0dbe63f9bf7ced80bf255d6731c224b0daf64a65c8e3b6f026b07c359259976cccd5f9542369131597e15d7639789cd0bf90d5f30c273f809c35f1143e0689312ccf15a16f1f96f02fd66ebc5534d5da69f3818ede707c5d132f5c85fb17391cbef947fec9e2223217dc0a08efc6a3b8baf37c26063b4586c2b5d84fe413007c828b39eab82e1b3e40b5fd781887c2af826948baa9e01d7889eec71a689978f71363103672cfe7f48b0135f8bedf9357b31797738cb073e96979724d0b5ec64324d4fee72b37a4586f359c1d7bd44168120be5b7b7)))
(br 196
(pk 6 15 0x128edea055b342c824f0ae5398867dced725b8710a018c9dbbc4e9fc9e5ff302f64ab9a64abcf3b27a2e590de19a7b70d3539945c72e5b856dd0b60b6cac1a59c1aed7b45c692589)
(pk 9 30 0x2c841ecfb9ef44ecb988217178ecfbbfc8e27947d5572698e7b78b82bdb99c39bd76eccf2389df2bd8daab5537e1083d97fa78676f8b66b07adfbb793c743a83e7309853554d6bdf78aa69f67dcd3ef6ccd3137d0b6a23a33c7f17e593b4bfc6f2735aa93c67063bdd9df9bd16f945d55844e33906b4c309ca9be1b5a62635bec90428b24f0505705f7257faf66337ae7b2c213cdab398ce7b36556a7c9d18e2e09f7d386d6109f986f2f561ecaaa4a8536543f09b2b1826c3c250495fa4a9e70f7d9d01f78749c799d01ecaef5ec36b42f9b056abb19675dede58aed0fc340b16bc70cb0754c3ea61a23c42a8a59f5bbdc3c128b6f3656baf5c80193d7c3d8652eef616f2a189635e2f50bfaf8b0fc4bb38acfb02d50bfcc37d7bea095ed69e02bbebc5ea31722fe41302fd6c6fa1865fca892ccb8cb67366c631f68b3ea53a085e34fb16d35e9e04d6d2a2aeade5ea410aa5caf950fcafb90df5fde56e1287175ec69f71acd36f1d2bea84c5fe2cad17e75557bc29501945ccce69d39868234be945a63a1afaa73ec251639a570e2e61f992a2e6bc1b7df47516417993c2992bc5fbfdb2a7acef11e384c6935b0df2951b3b)))))
(br 127
(pk 0 0 0x0)
(br 133
(br 151
(pk 8 32 0x29c6475bcaf75e43edf19798d165aca743e732eddcaf1a3bdeddeb6931c6a3aad17d519cdf6f2ef7e18fbf1617fdce72a6b92e5db7e65cdff986be5b625c74666fc198ae5e39bba9c6d12e6ff7f08578d2d1d6153b7f0f0be1b673598ea719de6496cddc19e12c9bee465c112f159690fd5a3d0ac5f0f12e17a2c4ba7e6a3bdc916c753a295d4d60bddb9c3c65099eb63d8f5def935a8609ca92c5643f5aa72d0450f17916df7bd8d65933ace007730f8e4b35acedb96f98bb9512fdf08d61a87cda00fee7dcbddb0bdd431b57b7984aeeadfadb0aa0b12e43d858a4a84688f56777b7e2cad43d454ec22b7b9adf2df43eef59c7e06e1e1f9f37627f0fdb611eace6bdf95d4932a7be11caf85e3a2b1bffad8fcbef953a28db953bb7fd)
(br 121
(br 157
(pk 8 18 0x7cd393f30c4db7614906a5a149754a73a4d3be57b3dc8f94e16d8a2d110da66bcaf1abc47b2c9dcdf968efee3a88e655da2caf1a7a579cfee87b153f1b2b2c23b8ad8a2d1d445167b991b28e0d1b56bbf7906d5531935ae0ca8d78ea2219c33b917ce19f721edf9ee9c5a328ea352597c8e39459dd8aef7bd0729eb4aff16382220baa3292c0bee4750731458220a344b134b262f11944c132fcfcaaf933a9)
(br 122
(pk 7 25 0x1edbf48bc50e19e2c2da9ebc13aa470d8af13f48bd2e3649728b4c694ea3248b858abbf4aff0c4019fd79b269a50d51492bc6d7d2bfccfa4b92ea3441ff117be11dac543a88682e113b9b4d923a2d24777b95824e9f49712e9c45d7a086c295a245e9f92b14729151364960a79f68f90ec70537c553541c375e3af36970477efaa72d)
(br 162
(pk 8 31 0x365f5bf15d3f1bf03b6e769438ce1f9074d5073694e143dfa8d97fef67fa4c57336edef84fb2bd7c61fba5c3d473fc187a74308f6bd9f66dd35f48e3bf5b27f5259c1fb4dfa2ca9669bfd5cfa41d987a14aa8e4b8bdd516c565b432f509b7ec62f19705775696b0e364265a169dffc5f9b2f3da6ffc209b082dc9f33cc59aa47096cb4469da1a55aea3680705b33d78b5c2d9efc92572d5456452945a81d4428a47e20b62618680e12df9b2640536bddc77c25e25d56456bbc58b)
(pk 9 33 0x686c89c266afebc6d1ec3f1061f1b3bc8698c5bb0bb85a94aa0c075a04e12516c1ea09d0b4c2821a3939ee731c9456bffe06ebc7b43e133655a1face4aa3161546332de4263d0bc88377fea0e2b92e10d7bb2e019dd87fcce1b4bd984dad2e9355e6f7208af4e5922c32d9df95e5e1917ff2658cff48716871668d496472d2f77d0953850ee16ebca7093b3a1c6d126bf5f542dd9955da43a820d8b858364967db3aaa4d13ea57a8f427840287c3f01673c824ba7e0534edf14386512d30987dda3fee6302c890e6d3ea1d67b5256189739e32aa35a5d16a77f904670291d543616e9a73c0a6d2d232158cb0cb4b2c677fa2d4f4482db725d44b92c572bc7e3a470d820bbd92c361face822f2bf7f161953abdb27d1a0bc4968c6a70dff7be162379ff2547f50715d3fb4db712e130506fd0b68b511931c8233a9))))
(br 116
(br 92
(pk 8 34 0x192bc9e244c5fbf1db6a12eb61253bc46542db2aec33c80b11f0b6044264b3baede29e7baede63a06224f134350f9690b6be9fc65175e1adf6bc5673b8971b5166c8cbbf6d42c336c529e14d365de297378becc387038bf5b8d2e07e71cc652c904cce61987be5a2fad5ee638ca33d42f3c0abc46f5bb9cdfd8233a162db901cd8e07c35d8ce6b4fe3553ef85a5919de2a72af6ac5178397c35a9904b1824970b63d25f90b22c8e9974386d0598c8fbeb6930cce17929730f5712efc70a69f22dfa872f222bcd4a482c4af2785b36434d6775381317e4d78c86cfb19c1bb39269c9e0c8209acfda2f99af53edbf2ec4de3864a5a993e57ea730df2df8f1cb486685c8a4fb96aa41303ce698dda875dafc911f251911ff)
(pk 9 28 0xdfaec6fa1dbc65ebc9337d3dfe799e85e5679d9cdb8a701d4a86bb3b8d4dfdf9664f365bcf33d568b4b6e296dd7c73d28944dd379e00ebf9fde75e6dccfb62913238887f9e582396972539b9c6578ab5227419fc8229e2f2d1243781c4548b55abbb93fd5e36a085784d48662232be5ea4f6b0264a39ebe5b8e5cea9a4ff22f524aaef925d7887ebdab8b70c16b7f5f671771ff4c4892da75e8e4feff778caf513f88969e866e4c362046bfcd7bf703124c3d33fd28140e228596a039b7febb6f8e089adabbcd7b3796890477c0d5e4831788afc26417995fee6b5f02990d8abf3882136fbdc5f84d78e470da2ebc5ebb4e20332867d4ff05099adeedf0da041b2ffc42ffbfc80dda2f5db7de24b85294110aef169b2337205026d6439d033dd435e05bb0b3190a9fcbcb54b643f9e3982a088ac82d0a17d9deab323b7e4abdb7cc655c247adb3ede63e4dbe3fb9bc22872c8f20ce2c6422cd6bc961989675e67d9bcd633861d328963af30912cac79278c84c65239bcd61b4110f89aa68170c13179088f257c5ace6f39e32a588d))
(br 166
(br 91
(pk 9 34 0x186b2a125190596defa1c240a9661e67f16e941b6a5dfa8e78687c6543ee2250ff8d973d13fc5b10ffb851553cce17d7e916d92b0c6754d39ea2365642ddc9725f508184cd969ecca2d985b0548c586c25618bee7ee8b050fd7b19c2d81edc65b58a736e32e6f3035a888f674e70234eb6afeab9cd90fd7c65cce391668522d3258be5fc2c5f8ce6ceaec335b6e1b29dbf7212c6ecc089cd4ebed34a6ae2dc240aa7f1948ae5864ad98e5a7eebd8b23467db1059643f8b2e41fbb4445b34d4e69ef851176a42abd9972577f03e4150c5905f722feb6d0ef1f337edf37ecdaad332e12e77ba45563978bfd0b250da2a41d06ac848cad56d53888ad5aab0fc0c4bf72f86f651b6b6b5712d1687731975f926458d1b4db8fc0cd9115693d561b6f14e226fbb4074f0fc27083cfb9972585b12deccf749a2ccb5127119da6cd2ae3a25b0ce1438a8815367b289c734444f6f3dc0eb41ee96c97919d5a56a30b13889a916fc6739a8fd3e977bf258d8db85ab0ef76f7db036def74a559e38124a19eab4886ea8594f0fc0c4d2dc0aaac729142defea279be01d7eb6a9ccdf3110daac03854899a943fc30f)
(pk 8 23 0x37defbf09aaa54d90a3b6e65f36d286422d2e12b745ad4145612f42286336fc0cd687d6a0acddf16ec3673664a87814e44bb72a398d72a25c0ff0f32ead25ace08d0857a63f033db612546c1b879a6b7a78d66f144456af10d8c84b34b53cacd510e614f558ac72b20a6b25ace87cc275421e3ca8cc41c9655d6a107f7789ee0f8ad0fa540584ce78f70a8b21e8cc962b1d59d429509fe39ee11516d9cfd98dfa35ff8d62d8cd0d056fc7a2b836d46aed1121fe2ff0170a1f59c7b2fb7e3df73fdacfa4ba0833b9))
(pk 7 21 0x7d297aab5561b2ad3cf51a6b01fd5a22ff32e6b08edd44d974d1fd9ab554d5f873ffab2dbf2efe16d3bcfdc04c44377e2b79c59bf367b6671696ddbc7322dab905a91bf659ad56db830a6b82c5a6f3f1e9ee416dcb6e4597a1de2efe0bad39b7df6994e361429ceefe13cc2d30e85ccff6c8b3723a3160ef95237d656ab9a7610dd5)))))
(br 121
(br 122
(pk 7 21 0x168360636ff8ed4e53ac9461c9fe98361eebd9af14381a328d9d8970bcc78b2387a36a89895ec700f073baa03579d0a04efd9ac66fd3f69e2814e7b0b3648f12d4a158ecf3d05d78ea5918cec9ecd4ba8af4d309cb9548f51f176c7b736e9c46316737d4af36656123b1d66826abcd7ba2510f34e16d864807a691cc6547f09ec0ac2d3a9a11c2aa8480c4d257f11)
(br 102
(pk 8 22 0x57b4c376706a36f63a52e0fe59c1b0f62c9a51871d278c6a2bb18ece4a9fd788f2ea4b033635c8468384df3ca26a25d52f8c6aa5d98ccaf625c745a1a0d905d68a7632fe3252f222245f082f7eee5d555ade57ad5c6aabaf357bb0cdecb38d89725ad3e618f7e355ecc753d7a1d7ad5d05aec9ead0c9d462bb1b551685e4f198ce4b132e8284424966fd7e4834ee114fc14c762bfd556d2bb23bd4269ea1cf3b3a9c8b3a4f3b)
(pk 9 24 0xa61aba807069e3851b402633e565a691326004c9edcaad36dc6d19a231b6900eab6fbf3e4ce06c6f9a9d455e73c658be53fb6ed33b98cb2859e6af19366b4db7123dbd57e2ad755f03588a0e871905ba16cc7697539dcb467292bc96f31d8f7bf132a864d3f0ad98f6ff31c749c4626731b82dea5f79a892e1d84d0b4fdea4a0d04e7ebd853cd8e5f19e2c2ca8d78b474be458cc3afb30f5cd34c51dc16326698af6e57966a8173daac0adf94af620b54d105e9a1f1ccd5febc1a8e1937d89f1636f5e5b98b14cb0502c0b56a2239d29f82c1888d9a89496e65bb4ee6b62228e6816cda7542d861d52828148f8f6a92c13561b0b222a2761dc3877ce2c9ac92bc1b02f5fe69f8226d70598da5c8b05d8e57bccf40cdb95fce3699300b55789a955dc6ccc6c5af3b8da0625b12a86a2c6d319dcd77e6fd7648aeb0edf98e620676029220f98f9c1be279fc9e3441b0e2dd22a24b269c20baf194bef51d8da2b0da1c9ebb1ec7a2502996fc416c5545f4b1865bfe08c91899469bcabc1fdab9dcc6f32bcf1d160d9ecafad068b657acb2c4c459242754192c3e4fcc0892ec6b692eef208dec0a36459ecaa4b5f43a9b9)))
(br 125
(pk 8 33 0x5c934b4ace2f27b05cef52e589f3fe5c845bf7d59c5e6b31bb13c115c95731cc67dd57970dbe6e9167a6f1a42dbfd0f8d54efa65caa5e760c4f09c457b1b4defa120ba9d67291d17b06f44f3d97c03c39517b2afa5cac8f65f872e57468069eb959ca57a5cdda1caa5e5ce080c3589765c8360a1cc54beb9722f88beed86d6fd76924e252eb96dbd4be5d86a786d2b8457562925d6bdca54590652b3)
(br 109
(br 116
(pk 7 28 0xb91b311bac31c8d2c516a44942465ea49fa2f014464bc5740e8596ed3097cb0d2269a51c8d266796822260b834bc04648d69a44e62f1c8d28b02cd4aea813c4f536827dab9438cb11886b27041a32c32e6aaec248bed0ee4beaf79c2f8974c44c5cfb64895588d81dd782754194b6cafedff)
(pk 9 27 0x13aea1d720313d0974f5ced95670d5b643c6a1300e35670db9ef469aa42a99e1ea12fc522725670d7c8e832497232b3deef21275411b95f055c3db724456736d4b7b08672ce5f098315dbc8681bb3b787b0dc1c5ec32a4ab0c150f29870675243cd99ec65b69524d088a1d16c3e62cf841b0b3f2540c9379905a1cb43d258adb62f0d09a2fe84a3bf43e3b356715de7da01c9522a2db37946850e01cc99a2426f3d3f16ada1b0cf38bd67bb068c6edabecb5e3d576075c8ceefe498f459ff1a4af6f31042e4d0ffa7e12116be4c3452de2d0504e3c4ca9aa6b59df5693ccf1b94a6834d6854f17fb122cf48b5549830f5fe3657eca087eec751b4ee2f79ae42a9cd44e539e25ed9b04170ad996efa0bb04026d0db7a02ace68f10a2d976ecc1d8bfd8a0c13f9db4827aa3ead20927af2efcc96091ba257b15f7790bf0aff08969839763d0a57a1505c69fe69077121576b6af4692e64be845bc5a4de73c36ff87047d61e43de630e897f79845f583aad7e13b))
(pk 8 29 0x18618830aa1be482c637251a72cc0b7afa348c654c1d30aeb54af2a89dc830ed46bd676fea80d7f55d55124cbf1daea4162b239026fd9655de5437d5ed6d3e634801b92e6bdce62f96f0af0a2b9b4c6515960eb696f2a1af6fa3d9e636e71a6f408899e74654c8221d8262264afcd2cd7a4aa186c72a7051a4be2b73892e554c634a57b4f3db39d82baed6ae12a705305577d17c44b76d897082eceaa3b0ee1f128318ec11234d192556ddf2030a6f16f2482c1131db76eb86f4932db7e6c11932face07ce6d709966ed3cef602849b40fb0426bd966d7623dc3803fd515a4a2d657213ecc93ae0cc4696db7950d0eedff))))))))
(br 162
(br 143
(br 133
(br 125
(pk 8 25 0x24dda0b5bf993d67166ececbbd71777f6d0f99a5f616d89298920716b1334045d96734a6da00ec4aa478d3794cbe95cd05e6c50a7fba636dd440216c5a125f4fcacdf2ecd94a9701a2cbc9b31798b41f2e94d86db3151295b4ef7239acc2d31965b65b94cbb3998cbc03bbfcdcf976b94d9c86ff7ce97d6779b09bfb90eb78bc3d4f29d5c6316775fe6b62d539777cdf17d0d29bf335756e623397c4a722dcb5fe87cbd81d381de6c5a9925576c2698c945aff31cee12a26dcfe0129a3f97f083bdf9869ee4ba528b3b8da55066fe9d5a639669b2f45)
(pk 9 25 0xeb05f36c531404bfa8a9c62b3451ab7d2aa1358c533266efae6d9ca388a649f4f3cc0e493ff447b926d16455128c3c732d53bb487ddcd832f76ac90f638b3be2d798a4c91f3402a11aeb2c51a966015394dda633e3ba6ded2db8b54543d61dcc8ee066fe3970a6b57cd2dda6b14c54e2d4529c2f4fccb2c0e6b8d6532cdcca6e8ee2d51c2a6b802933e62a76dd754287dc9be16993b83e3918b3e49771dcc807ed24b99ab9dca66f1781afc32023b7bfdd06a3927ac39f6e6a50dfc58b9bdf98e90aaea29bffa57b79bf471e6c4ec4a930ea792d6735e10a510184984f5c963516471dd4c1b75c930f2394c2e22db47329bac276e6b11d4836951f455f169ac9e57e0e135491d46aa57342d9770936451d05c02e8a3527e6d780eba53199f30a7c9fb66dce41c416db3054fae89a8b614a879d7229de4925ac643da7804a6474a091da3db7c1ff))
(br 125
(pk 9 30 0x1ea1359de64501aee4949763bf52f2ed15670f59a2ba25ebdaec8fe623c1a784efa26df3e84d662c8f0164a6d3c8a0b8d0e864ed432394ace453c701edc3ec9bb017cc72f5239db5d7e35a88e4fb5a4de0eee5e679a889c35ae1d92dcc916876deb39148e4d3ccf50ecb27d85936aed67251e8d56eabdf93c3b36744ce19c8a2db0701b7c90ec1b49e768ac96face79d0ca47a14cd5124b3425aea1ace6d1e94e189e27544f1787bf4d652e6f50d671d06a29696dd4c1e82f1eb380ea88a5617ae6ec1bae526f4d9ec4fae536bd0a2b2ddb30b66f16a9db77f8e42f4a590922f5c37cf08b16c62ec3475ea5dfd29bccbb2289a67a22d378e5afb61e2a736ae97514ba170efcf6ddbe05b92e5288bb32e4b49b6f31836db1176493b6fd10088b3e1753d4714d8f6055e782aac723505c61aadbef58b63840a179729514d7cd1cbfd36df5f1bcc995)
(br 121
(pk 8 21 0x7718cbc2f5993ebd0f5a6a50a7d972598e9dc96ac1259ed2e42fa2598c774762ecfcd9ddda563b82aeaa6af6ab1b417095f0c9c817342cdb7ab62ff36e07d671d29924584cf569abab95e8527c170c550a2d3b94cc95e5f69a78dc8ed557e1655e6217342b2e63cbf2f8047567db8313b5d538caf43372145a2398b18d007a8f9dc3adcd17fadbe39ac161a8af4253e6d55aecee45c789f00fbf24c249fab43ea26d29aa0f8e5fd1e49990da4d96e154e53a6af64b2423dca2ce4180a9b05fc424c6c1512576af4c12feee05ff1dcea5f18e57536bd5ff5e25559898c8e01ba2deb)
(pk 8 26 0x13276b9aebc0d72125960ebd8ea7cbefa037997973ae6b2e544a5dbe2c35c6429b5333ce8b7950c24be02f8bb7aea8c4953ec6266c65411f32d75c8dec6eb770c7030b2459d175ffe1f5abc917ae57a6fb3bcc57f580ed8051d5759a6d2af5bfdb75efa192f2af9ebdd587692033ebeac25673acaa3b06af5593b0701dec772b23b6cc655ff6de3c196b956669da84a14f95b5c6b245aeec2625dd78c716762cd34d7cd4624e01d766c0cff3c35c1929a9786a39b94797a4b425d5c990da35f51e666882fa2a43b18ec406a7ac4b8428353e1a8527ddc77324a6b82bb4b225879dfacfaa587fc5c81c259a4a0b9ddfec29b0d4bc045dff287d66287e553cb3))))
(br 133
(br 125
(br 115
(pk 9 31 0x6f9dcc67319331ceea9d66723a1c963d6f7d3585109af6df80e766df33cdabef2dd40b433d4a2f53b3cd7e79a872a9b0ecc7ac268c62deaaea0fea1dd0839cf7cfa9eb243a2c5aa1dbc8fd6945b829c8925fc58e4d6f56dc264737ef6f30ed963d8f41fd1edf95974b3726fd5456b917a6c5b23c6faafa3226b66b923cce2f798e76c1f9694969bfc15b75ccf9d61faaa7d43135be397e3c74cc26fa6b45bcc68769b32d57dcbe79849db81c7a2cb18c6d492dbc3a1f6f1da3c8e6b13fc30cf188e56936fdd722fcc3cd134be471a6fc769e2ab58ec8e6defc4cd5c1bd60df37bae50fa1c29ee5fae0c97e9b23a839f64adba4e69960e2c4f38724ed8933e6734d6dbac6d1c8a685b3eaf88542817fc473bb34be6dc7dec0fea8e969516fd4e65c563385342d82af63d7d5d18e1f316ded4039dd0f89a872155ecbdff91e2c3b4b1a8a9c2d829784d2af9dc8a3e68b3b45)
(br 103
(pk 8 31 0x374d541a69d6896cbb0dd35873e6ffc2d98e5d53019abe9cc33e67fd3984d65f0d478066e2ee8198c7a2d798fb4523be8771e7335ab589ae30dd5ab123fea1f267a66d1d696b48481bea64758d79a79b70561512f84b2c62cda706175eff353f3b1ea3de6fa7d848c75d7f99b36f35384da216c63842648c54eff4535d3cbe99d518cf916a66fc53baa732fa40e5500e6fd4fd61276318f35c681974c514eb5309a641b6ea9fa41a9e94378f63d2f9ad6e16c171c9d775e6061a4f29ca9e61919c9efb74b4894388159237d397c02129f02e72ff27fdf18c7ed8e6d2e8a9ac3b22997fa8badd207d1e7dde54f0e798b2471b56a2b966d5c5aba8779a9cfadfd453cdcc591a22a9741)
(br 99
(pk 8 26 0x579278db9fcfb4cc3dcd5909e7715ac8f77e27e1920a278cda8fb1f7b76713fbf90e4b94c92158679f65f9ddd8b347997259acc6bd8534a6b38acbbbad3516efe3b2f97a9c298268b30b119286573b555932c3463db17a1ff31672baf67718f4e63092ae4a25a2f792f7433b552bcc3f999687cb31e93db61a6d1423b47beb653036ed434f36dee2f247b4d7d6d43416b25f9b2d4e41369cd315d3ec3329b36d8ad45bc905669ee34db7d82d039055aa73d10705adbd359a1b67128c989d86544ac0a728a508c871398056ab680720bcd31864c448e70e5d0a6cd96d1d9cc5a5343804c76639007d9a52f82ef91e3d2283)
(pk 9 30 0x9218dd93c7add414bedb568adbff7105bc4159977ab887fdcde3f299eecbb7c0c077dcba4b2e618b7fdd8857cdf935793fce60f87e3bded4e08569c17619dced1687772eff39ab574da3bac9ee65cf6737b8c6e82e599767c95dcbddb194d01faf2390bcca9c7b2ec7e65dfe41c4a5d98e4a4f5b50e77be2ecfadf9bfc6d0fcbb5984d35b5ecfb7d6cc774bfe2c52e9e76f71e8af7e0e7d5253e0c1d9693f25be17dd2ea594c73627498ebadf4fd39bf39b90bb136fc598a1cb49971e91f5cf75d925976b9676201f7cde061f94c9e340b62d4f819781dddc97484d330ed16f57b9f652ee92f0fd7b0b61a125f6befc2f8727d51bf2a97dd87a6ff322ece5327bfd4e0bea96485516ff56a1c7e56832e8d8f6b1ddbfeb1971eb9b75147b9ee67a4de9515a3db6d71161c72624f43ed5dbeeb039b))))
(br 167
(br 166
(br 76
(pk 4 7 0x5337eed750bbf9b76b519f)
(br 48
(pk 7 27 0xba6fd52092ce69fd85bf6dcfb19c64dab3814ecd652bbcd4796a95b66cc5b394d9f3347702ad7533d856bc2d93e8237c0ec36dd48971934d8dfed4c34e59a7f6d928e276b0e1cdf08b9a3536b0cd616d854388ce876daae47ccca722bad337bd1)
(pk 9 32 0x2a98554beb3a295f0f4ab6c3f0ea660c8b554ab0a864b2150fd673d0335e75b2acfbf35dac4f9d16c57a2a0bdca4db115d675ee1dc23435f7e413a16c150f2d2bb6ddee9f034ea78ce5213514368fc524bdb27cbe7be69575c2eaa9a4b09f9b75166cd56662fc54cd268b69cd53a29da45cfecaa2334dfaf65baedab904cbc7faa8b2cc5f2694e8a0719bae4a52f70a25db88a5f5392c7902a9fc15b732d332acba8f5b299c15d7d45b325a6c0aed84d35f352ead956a6466ada59a1cdb8e28fe057dccb32e3a7930579f759570fccb8eeca9fd7b17c9a4504d38ec161e29d3e8a15e2f088adf16ebd7e02a7daf5e5a5b61d6b298f1553e49a9d7d360ebdb73ec96a18dfa675fee2aa93d6f229bd956ce4fa08beaf3a9545947b43f3dd550f4aace9b32eb6ab47a55067d8cf765d81c782de7ebc6d43b6ca4933eccba2d436aedf0fd363a8f1a57bdd0f53b7c3f4a894e904292abb43b586574ec1dedb5e7b9af55dfd45676dcfb19d0f35832beb4877327dae65d5a1f9ad04d73a3b3dd0f29358516d87c78a62cbb35ca9bf4f9a0935f6dd78cb0a92bbf8bf5b8ec5f3a8f53a288adf3bb7e9fc4536ae87e4f16e1f)))
(br 178
(pk 8 23 0x19e664a7747cf85b759159a12a64b75bd4fb7b996528fdb9331d2d0497e0723c1c51f3614eb4d93659ae94c28d5102e5b4672991c3f59d168adf43d2a4f25bdf0899c7b0a543af71257a293cdba3d33d7bb3d5425f95e15672394c24acd7479ae8a4f7b88aa4072bf091e150456c3caf0ab39f64520948180a38cda8a1cec526df5dacdb8a74cebf09f6ad2aeb9b78f30ab504d64fe763654cebc17eb2793352a264010539)
(pk 9 29 0x154aa4b12e1e61eba2c8afc708a273f5e193a531c725841aa3a8a87bdf08124a09a7af2be99e1c5534728b77f3986febf25ebedc57b5c763386dba90ee89c743ebcc7250fdab8972ae9fd151d0096e3b4fae9145adf76acec25301b9850273e6b856de3c5559cc705d73ec8e3a52f54a864ece3a88770b58822cc8a531d768cb8335d7e6b9f27cc8ad41b695f4e39e030ba9d6d521e4245b018ca6e662be66521a3b43d2986d72dcbf2292af8a7c34cd5707945a849699d7a3caf4a579edae526bdb8db9fc9fc5a5f1dc525b007b4e796e7220b34008b5da23e47af25b39db4734a99e15187077570c1d94e8f6c309c591c9657a79f661d6aecad2d15e8b543b6715e8a34323b0a6de3cdf84f8b0adba3d48a6541a32b3a3c8e45071c36df5c29f355e533af129d5187335b70505b3b32d2adb29b0af7ee2beb)))
(br 174
(br 155
(pk 8 23 0x1a6595b98e61994553f3cf69bb8e75e40a80e35068fa975e6f2ed3d3339cd8fb24ae6688fa2a639ad26d58a4392a669c1ddd4546a721d9cd868aa3c6a7738e03b34b421ebf5ac3a9c87952399b369f9171e61dec071938e7423e6a4a2ab501ccb0b5750eb553b106992f6d7ae79e43e1d16b521ee80e1dd7359769ea724a2fcc873227abf0936b571d2b3e157ba9f81f1d48bc30b6639dcba74076b8b487c52f74e5a9c8625ae39167a32cd12e8a0d22e1d8540fb3464f37301d364fa1ccb8ae3f17d158a9553a9)
(br 180
(pk 8 22 0x1cc5eabbb5ad87166d4d4fe07438b5740e75e8f4fc98a99cf53b1ce838e62be1f4e8f5a8b74cd7c51cfcf3b51c4f16a1cee6dfdc8b53d611dcc35ed3951bd9ccb926ae8193d8576ad6dd838e893a147896f5cd640a1d3e64770ecc8e5e794a89cdd6bb2a2f65bae4a69d0e57d68e8694e323aa8b35734cf09a7269dd452668795f16ed4f9880e73215669da73ad2bee4334e7bb58fb951a877038ca2a35dca7ca477191dabcb5735b3434bca7d3128fb9dd05e0776ca90f87925a80e2fe68e44b6651e4717d96f73c98055e7b9b122a9f5cd700e1aed4571e1f)
(br 195
(pk 8 26 0xa9a6b47bd52a4f2f039cda5d4cf1f7341761804b777f351cced3335fcf08a4aad33e99ad5870e036a7e481d3361b0a957009676bda2296b4d74b966d135c8b4e4f93f1e953ec3566a1b496b4e55d862b96e07c93af1d99baf3601d74cb88bcd924fcda8b148aa74aa919702a0393c6abda548fd2fd64d91ed2ed73cd14026b9f0069dd6c2b3f2bcaf2846f9aec0c8f4521ffa0ae2a537d1d915757e49845af1581977f76e3354bd4b303616b53835246bfaaf53fb99ad750a9dc74a99)
(pk 9 29 0x14a39cc2b0d0e61ec2950af5c8b0e1c732014cca48e951d8b4c4bc2cdd0ba8ec5700a2aa9af3c72c1c8ac50c96868ea59bb4c6e469dd2dc38a3d36c31bfa673e8ada833ae95618ae87ad536ed31924d9a82b5ac3f58c462cb611d54d4aa2b4e39e691e5dd78ec8a4ac90d758d4f34fbcf1ae6ae4cded0c97834b54f7b1e6b232d76cc8723cfa2a7d21ed36bd3692e60bdda548b7b50e56bda39aee6802d714b98b3274b974d49f27dda5a6d2e351d8b48b8a4df580363a6f30087139af65f4fe8ad3afc0d26c64a7b5af5d85959ed4c78f29dad3f9eae6959f2856e179d95ea72d27f0b7a26587a6df7686438a2b2426ed46a564f0e8fb7c75b2044d16917275c9275d643e0621ff3d7b9b1cf7c2bf68a7ac9b470ecb45292eb7ac78bf0d1935ec8b9b06abfac5a322fcbcf3cb2e390fa3eb86d76a2e684b9b00815568aec2a16c055a5cbc6df3c2d966947c4bb4bae53f45525bea8fb0a96e55c026a4d964e8ac56fd0b652efec34524b592573da496fb5ce3d386aedb50ab8e5fb4d63a86966c339bd51625da5c2d8bd37a63cf37f368ae7312e598c98eaed26f4cd69549008b20acf9be79e752aa729eb6207))))
(br 181
(br 62
(pk 9 27 0x492ea2865a66da7cde3219bba6b7ebcafc50ce92c53792e3a04c64c55d476bcafad6f22d3f4d39f23b9806267237ad4b5931617eda6cba68e4f59b6f20b4c9bc748a87b2e1deb0e7e8d01ad35886dd7d6da69146da9afa325fd31eed732b52392d0f9fcbb4e0b4cd526d3f16698924e6b142be2fd5f4471a7213eedf5e6477341248c51324bb89fad533cadd5d6dd324dad79efbc8bca1fa94b695f0f82637a46ae075e9211672cdaf5381a2928976f9e6a13243cfa82d35cc2281d7bcc65ae7d94c7b2b1cdab85683ee3bf59f54e32b5e904d3acbdb88b0d9fa20e955cf5dea417594db28adef330b5d3f52534b491d5433442637edc7d99c5aebbcc8b31758c9bebe6624b4e7dd6db88b16be3184d445e476df345ac97a85d92be4ce7c76326faf6dd28379c8ea2a4a322bdbb5c344b24631355129a6f9fc8e4fd1db520ec8a69f9aa8ca0bacd5cf322a0834838107f34123aa92cf62f0ba9cd5c2536a712e3bb699adedf1170ffa4af774e1)
(pk 9 32 0x1b285a8277f7178ca6cec6bacc1e49e6cb43d16aa5347b6c3791a829e61ad24500c53e9a87ddae8e50eae50a58264d04cc31a9e659b7e6239d783c59ee09ecadb25a9dae8b55c6cb3f24d6ab5e284f1c8aa7fa27bcdeeeb6bba476534791c2b06409967d827f46b95553395afa5a4c3951cb7d16cd2529aa86af82ed7ba76c73eed775a3c3da29329a0c8132cd7b7097f586d70d539971c904414f75b3495bc37d097d3fad53f79e0166929b7131afd4470cb7bec585613950eeaa93657b85b45b6ef33d685839149e50fda2190adaee98b1697c953e15d7a3d540e6619c8b84732bd7f74a9d8a395175b7d333a1d8764a8ed0ffa9b516ae20e4b876a4534e3914a0b5dd636d874d23a28f7fbd212ebe7d3a16d5e252fe1945074cea55a6b69abb2f88ab5395123a55d26dc53e7f445eb8b08b32c54cd3652e39358a6b5775a8966ed5d87e955a3e2f5681a9dd2f729b6912899a98b036f34cbe92c299b0c2da8baf7cfa5a614d9a682475790f3b47914a5ea5f1cbad5ad71b7b))
(pk 9 27 0x133f716b655ed67229970332c76521f94d1e50f9876dfa3d3f2937917e8d7bb38ed635abf6e3794915d6f38b14abcce458bdf53314d18545a4984e876c932a36fe9ef83b7e3ed14f733a2c4d5788fa7fd25acd966c5195caebcccb45d79bca68f258b4af450d28438bb45ac5d324cfe7d2ff498ad6199f85f16b16bc356a1c52aefe8f37eca5a9cda74e31cf3924af6b0572455a9b2f7f29d4a7f467cc31d639f7164bec34525d7894ea61b14733e69b78aa8a0c578ec045adf1e869cd3f37964733fa3c17a5770c74ce9ef33188e5164560e3397cdeaa9fc77c561b7cc753bad6bae3bdc8b218d7a3dae2639cd2bcaf45c204c35154fe3d3198eb37ab5d9a7379a666f53948e5046fcec7a1fbd4e3b08ea555e8b6b0b92cae8b5823503e02ed759cd77ee01d86cdb51c8e95fbe6f27d67d230d88b2b56698c17399167cde29cc60baa9be7e6629392aa1e3d4a86836114b0ce9a6833622bddbe3b66869cc5a6f29d48496bdac225ba35dc8d94db51166dbe6fe926fad331d1cd147)))))
(br 137
(br 189
(pk 7 22 0xc94e2d2fa6eac953e57a3daa29ac3a765c938ee3bed04732f3cbe9fb52d69d337692c56598b9a645cca7cb2f105f04bd5c93e6b63531c2ec1139cc32720101dda75479b70081a9fa71ed14536f6f972647359874e43b1665cdb1d2553939f40bc3c96bcab9b35f49f50f3b9e76d45c969b35bdc779a2cc8ab688b361d39c7928ed88b599eb8769b1906ff)
(br 182
(pk 8 29 0x1560377539b286469978b5dfa53f8d58adf1dc17886997bba9d14aba1803f49e68bb2bbf92679581c57ce5c9e9fd428bbb92d85b74ce7d15b516bb29d8164ca2f6af3d72ee3a3561a1e02dbea739bc53fcfc6b5b8e9320e991d4bc774f0ea8ab943dbef3c969bbd1a63a967d3da539b28caaca725cdbbb7c337b9a190cb153f8ecbd4e9fbb4b750c4806ee454fd1fd5617cccb7769d39a193b8f304b776850f4bcc9606af66bb9a7da8a96e9fb7ed4e43653b6fcbe115dcb4bd331cb15beed539ccedb913fbdcbe5e6b79ba42d8d5bedfa9df49e6f3992dbb7c4b74a0c9addba85fe6c31a942ee17f6b6e878e59a3bcdb7d7a590a4d80ecd19ff)
(pk 8 32 0xe93c646fcc5e617015e63a0cbcdebdb6c8fae2718e05cec3d82049ded02d0c27f513e3c3b7feca1dcd89e824d8adac3f45c0641016df79bcbb6ceebb058426f500b655eceeab138acd69b18bfd843537de7daa1a6c19ec2c319dea14029e6bc7a2e5a87785b289041cb2773fe2ef30fcde0143d568f356cbb7027c195762b6f376b0f5e8173533799ac3bfa053aa702a6613d701b6e94db8900979ea33b4d79996aa6f2993c339d99af06dcd5176b5ec3251913804756fcb355a1ea145ee4338db9daf6b8ad37d22ac4e4f6cabe0adf905f55a0dfd34e789f4ac4eab1d6c47d3fbd586db93e6769ba6d5be4d8d479cd1c8e919dddf4b32d42a83a504db717b349479316b8920d788bb6f5ffe138191c145ac28bab4ec7701cc972d7ee45)))
(br 125
(pk 9 26 0x5111705d74ee53d62dcbceb016ae734af50ff9f799ae3dd2a252737ac394f72951450e45deb773e6397b4318ee833c7d68832a1deb5c948369e27769f5967f75e93ee62fd4d294f152cf486a7337e52ba8f4aa73a56edf2c81c3aa54c65e016b50b24bb519b16e43c901c17458179b21ef4632b804f7ba2d05a0e204dd4eed309b0adc0275a2f6a23a983bd70e522eda944f2fb5a00af4bce65ecfa6c48ac5ac5dee0d524716bcd4b87e9f4dbc4e6c35d2f56645f98e7ee45cb4921709a03d23a5176f0516bde1c74c5c77f70dbb1adeeb386a2e138b6df2c87e45c36ed36a1bcd3e0a539528945acbc3d5d8bfe8f52987e597d6fbcbc5bcc8e1a5fa54e8a2d6a75e82eb6a2e537211c75ee45a9946b4cb2eca6f3952544fa5f709904ac62d18cbc4b44e6258753f4b5726c693741c2512a0e7353af6e8ad7219e55f57c870ec3e1f94b88389a5f9961a950e9e8878f9b061784ab7aea1c172b6155eb031d20b1)
(br 115
(pk 9 24 0x956f623c82e775d7f88bf38730dda8e37fb9e6b4a2e45f7e5f16e2b0fc34f70ae566c9b43b7b5726e8847c4acf87f2403d115b2c9f12514a0fcde4715a7edbde80997ec40cbeff1aba65d1fc674389fac2bafba521d8cb27bcf9efbf25a55f4debdc5c6221d8c94157aeb4a8ae2776c934d9b09de4d43aa28c911c56aa7755bfc27d6dd5bf8b0ee39ae8bdef0e2b2e8575c91b5724fefc03e60ae2db74fa51f19cd63c4c633d582a1c97dcaeaba15d8d1c9f130acbd939ae54df9bffbe64391c1826bd2f3cc0cde6fc17dc1731dc99af0c956af2c94ba1f60edf91c4e3bb7c5867122bfdc3f7d6fcdfe2e378caafaceb1655eef549f1a0ce4e928b7986badbf2a7598c0fef36fc67776faadb32b0357de7a6dbec1dee952c92a5f79e9b6fb7a7c07a4076a15675ecee312b7f815282daf8b24ac625f76cc6af0e0a2b31c512b9e799dcae02b1ed077c35a99e91284a7f0af4e48b51ab39cf5d61b1541d7b79e5ac5bb4c376b10383cc1a86ed7b9e5b739c3a480b9f1795e43b1b93ac15aba7cef17d7)
(pk 9 27 0x470ae54a67dacea184e96d71e835d74aa9d564bbd157d23f22cbe3d0f4acfb138a1f4ca8a6961bebd76e91ffd2ad1fbe609b793abbac697249aa52bd04f547513b40e6ba04db9ffae0aab239d786ce6baac960123b78bb4a5e1bd5f24657b2a74af36fd619c14d4eb927dab3aeb4eb496faeca86aeb6b95b11455ebaee37b7e01ab37e652a0afd2562516a7cb212c659facaf2fb7e2b1694eda6f3d6ddc756155ec3f03e3d50dabadab3b7dd7765594c5643e595d3aff9567db570b6d32c869fe796fddfc5adf628ac5d9216f49912eb327c5bbba7edf507016322b50d862d00896ea88504f2464c7723bba4bc323ba1f2b6288384bcf4f93f449507c4bd6d5e1c79329a59d6e903ed5ce97712bc9b7e2f47035564729d7c4b47a4c603b7f8431aec5e13676aedf807ba5d952bc16d5896731b073c995fbf0d2045daf2b5ed0fb57d7f7))))))
(br 164
(br 145
(br 174
(br 121
(pk 8 24 0x9fb093f71cef19af31c1bee7bfa9670ddf8fa7b77dd610fd7a9b0971d04778ae32e3b0cf9f584357cb69e8758b2f55e74578dc3cb5eb3bc136bc1d8b1eafd76d35874c5b62c6974661d7d833fa3bc7e15ae9ed163d21eecc72ed16ee2fd768236b39dfee57bb7ae2e4fd0f2fcc71d8d2593baec829f61f10975e4f1959c3d867087b8b8ed670f7763687bc434ed1fbdce719834eff8fa363263bc50f2f2f5de3b5d6fc8bf3dc8ba7ff38d1d5cbad3e75b1c94bed90740f9dae4af5c8e9977bacc75abe83f83)
(br 143
(pk 3 3 0xde75c8cc07d9)
(pk 9 31 0x3ccdeb6b4c257a1b613b25b8aeff6faf587ea1e4a938829e3d0cedd6aeb6fc0c9336ba7738f764a97827dc699ce644e6b0fe15d2cb9f37684ada7bfd2fc36378cc59da7584f771c12fdc6bfd852a1b5b66cba8749064dc3cd36dce392af436fa9f091df3c628791733966c20ba2facf71e8c979e65fbade2871d358193c5eba71ed416d365fbb4c70da3fbcc6737a7e6b284ebeb6e43face39ef75be33d9af3e89cc71ae546f8b8976fae45ebaf3c661434d84926f1a15f92a8556a2f29ae5f271c8eb38180e1f73fab6937bcf698ce8b097888277b2b959ceedf8f5bfe6c2764f33a8bc3c69c5c45d7ff6da459e70f105c759d72c23d4f1173206ed252cbcf2561d364f0978ad45e4e4d9f433ca94c8e416ff57f647a27614b04b45a86872cabc56f395316fc35fe17523af1d7b5cb0b4dcc9ed645d37d77b71d962b7a3e3e4c8e6b6339dc28fb4d06ca94df26f1925418f44bb92512bc5a6aff33b2e7ff0b31af3f3cefc247f87a2e34ebfac69f73e88bfb172c974b2eb3bbc4aeb54d8bc9645ebc4eb913dc71e89fbf5ed6769818d9169b3b8ef7b2f71720b4df47745fbc8bff1eb7e3ce546d6a2f2edc9750e594d9046dec96bd6333b)))
(br 166
(pk 9 33 0x45d96777ba6dde6f0667d117b5177b8376bfe22e117b5fb40fbdc770a6dab05e273cd89700b6261595e9cc8bef966859bcd48b8ebde1e18dd939ee0cb56305cfa7fb9f64486feca1e2759deab94abbc8a8bc393f8ef17358aecd364c23339943be7ff8af412c6063127067ee957a8334a967d92861ce73362fae5bb4d57558c83ad3194df641cf9e2e1bfeef0343dee0d62eee6c9ae9e7a86a2b6681a1f35fb27a8afeffed306936569543bbbcd848b9afb7bd85687879aebfaf22e32bd092e7dd0e6377a1e0b939a68bada8782e7ff64bf366ac414d9dc1739a862f76434260d4f3b2d979936a1bb3f475ee36bbc663dd1719ff0cdde66faae50e8781a2cf9bf093bf582755f7b5c77bd76bc4ef632c89739ed32aecd094dad7a41262e737a2e42e1c13b33ac66b92dda632953b1f49dfe74bce5406af1b1dfffd1477d31dfad426c816ffda66f60e9f5c8eb7ae09dcc65a65fa78fbdeb522e36ff5c8e927950b69b3645eecbac663e8cdd627799add927819bc34e60d62fee25dbebb5c8df0f50d5a5)
(br 178
(pk 8 26 0x7c9f234b17497cfa2286669a5f90befa6f122fa502afc7115f35ebf04ebfdf9b705b4532943ea7a92d585357b5c36fbb77e39be7e3ecebf74a1b48b348ad719017f27e3896f84eab73b7f1953f4e237915eefa2ddeaa1250166f55afb2c76c39bd22bafa1b6fc3331853589f2692bcf9d70dbd497fe2e3e5b762b23dc48af470dac92d9aebe42d969fc13fe8b90b3482633cc40a845f955c6513aac953f71caf20c3c13fcdc8459f83bbaf722e8bd2123cd17ba1a55a2f582588e9dff45e5f0d88a822990f176ea41379ac7627af0eee445d94411dc3cfaef57ef8ef451d23bddc712ff974638babdba9ac748245e1e45ee5be71db2bfeec4145c45fdd77d675b7be8e873d7ffdb29a9ee41191d86a7e1)
(pk 9 29 0x7ba2e87a713dc1b450541709a544f22e122e7cbbcbf757233066ab8eddbf388bfe43fb2199fc71d72fa699de2e9fcb916f1787d71f46d6678e86833f33650f0677b38e8b93c8aaf1ae130ac8dfcca87cf52b42c693b3fd9af369bc5ee2fbbc66ed1161c87f65ae94af3dfd41b451a8454597c962735e17cb6471ce88a0dce7bf644e30b1b32a3675d0f37e8795f3e268e3fce3cdae5171d92b9d2b424d8c864cdd3dfba427fadf0c76cce6fd3f173fdb27f9a4be3b4b21aa2b6535bdffcc60d8abb8e4f79a85eec463a62ef677c3538e6cbb9fe3af78b9ee4e22ec70e767a48731ebf9129f202625e258788aeb178cc1b6c92a7f7894c6b3f4d90474e61319278328bfe0d8b9bc3b271b23b22eca6b3ffe9d7ee22e6bd27b8c9ac9efa3a5e1d8ceeb748cf0856870579ec5ffd0e8a438d114e90fd6d94de6b0313ba5361decb7c5e326c867b712ab))))
(br 143
(pk 9 29 0x114451aa20f617036cf85d459a512f379ac269d02ec635427390eee9eec99068996708745c265dacd6bb9c0eec324521ddd3fb92cef905515207b24c68a4fd12cdda6f0cbccdedfdda84abed88776576257291511396b7c733febc32288cca41dcbb522d34fd77b207ceeff39e6192d305cb3629adbcf318d5da8a19d7248924cd8c70e5d28852d0045b9a9419229898e9f82b6f8456d766bb206522d6ff58ee76eb98fd0be94b2c263b0a9bf81f7645a19a7e470098644ef2a5c8b94f291868a6c65ce4f0da1d14f90600a8be96ec1658c6b943b5d0f86cd6fa6f1a318921e85d6ee619243c2c01c90aa23ad5d5eec94ffb34457640d25fe52d70cd72c5be005de54ec069ad5e266dd0972a4de5c866f3b3c92e4b4520931d77981fcbac31320db3bd4c745036cfb7125af672ca7c07b7759ce8abc709972625acb1fe65d602099f976199673b9679fa2b7c5a6bc24f9ceed29ff61fa246be54ff311167ecd04c94a9d8123b6f8b5d962fa6192a142c94ee53a622887d5c368379e2d1a86d438f5e78d62c8a4b721143d3b178d1d42652c473eb0d5d622d9ce613379af087a53f459cda35df0b6d0665269)
(br 137
(br 174
(pk 9 31 0x9348bdc9e0b8b43b5db57657e7f95857222ed7c3e5ac58ee9143e34957a0305e7d7b18f69ccf53b58fb88255e2e34c17ba0dfe7aae0bdabb4495e8faec279e1b15c3c65442ae622d1dd75b5da356143c50da96924c8e272be1e9fbdcd73a322544f76b0cc5c49a52f00c0bb9a2e772a2bc3b5d9adf43ff71de54bc194feefb480dbfb0a95e0fa8463ae27d0c136d2bfb2bd739066c7a878e767db4d6ee70e24717a84af1a57ebbb43f7656a2d45c77bc259505c32f7d72bcbc1939d79dd6d5aa8ac85e762d1be2e35d0a1edfdc82ae1722e6bcea8f9971b55e0135c5b2205e7c73c5c762d767b4fb85544315980d57ec585043b02dee9fe9820f658d7515e6abb8b8830b11f9d44f90df7dd17775442d0bff9174a18fd0fc8e3adf9a4138a1ade98542cdfeb3bdd6a368d58dd5b4750d7b4b534a8b14ba9ebd5917a41af7d0a3eff27e0287b0bbc7ad7ac95f44fa651da6d7fb091d44b276ba12ee77cd8591b5eeee121ae287736ed1693fd90dbde7ba39bf3a5e3debee43b979945)
(br 182
(pk 9 26 0x5ab5476cd6745df437d2779954d77f798f76159bb5bfa622aae008bdd915e6c57f7bcc0c453a737695f72fa1cfdd569529f4873ab8b9569e57c3c61e976ae45e4501cdb6de786c85a78af4755fbeca941d4d803d2cdef3a97a45c65675d833de6066b0d9f8cafa2afdddfde69f19517e91d9589fa3b7f00217e14ae737f126ca779d9bc9e57fd0e2f526e7c948e259fc13da5973859afb522f72cd5756b3049d362f27f7527d4c645ecbdcc130f09fe88795be514adaf1a89f2729abaacedfbead52c4a93ad5a67ba59150f1ac5d1fc736ca4abf2d46c2bf3e92bc9536a9a1a273993cde3227eca6b7bd587632cd5a8483770be4e3b84fee16c0f9664b8bb7e7c9d0f7f4d6f3764b21388e7c93be8ea59ad2168b4d81be8de957e094b799d83517bccd6ef3e765e757423ba2e69048ecd655d36b525ff)
(pk 8 29 0x32954feed5d42c3676cd317649fcdad4bf0042bb5455b6d9d08024b68afcb9c779f2ae4fc824a1b4db9d0b5ed177d7aa286f27f22b5cef1a86bf2ef3e955a8ee44d3d993e735cb34b4aae33b9c5f9f88a6ca4f33849fafebcd32545abd7b7d4fe9f9152a69e143c47f30daf5aeb69152be91170d93faf316ca2b73e98cd58333e9b35e87fc00c5c5a5992d5a1afa4ba8dda9bc744d35e113a6c56d94648786d5645e93115e8a8b9fe3632e937be9ac4e73f95095a25aff734df23a0cd95f5ee8ba84e7ce16ac7fcaf47d7018eba5ee3e7350b41257dec89)))
(br 122
(pk 9 27 0xcb9b5edbf5e7d8b09ac5bb378e93e41682229ec39f9bec57a2afbbc28e645b688ab93d08a8233ae5be6f0339bdd6d2b114455d85278e9cfab7a8abcd0fc8abd8186de67d95ead799e7b6df261b2af357b34d0da293f761d8b763905b7b31e7765920ada3b7dfd1f6da7b2bfdc572417f5e1702812142eed12da98a7f66fd37f77ada2b7a8080c1e785ebcfb3ce542b7e9b6ae413b77adadb2f8e7b7159e7ee3d1309e767db3574564537adadbbdddfd63ea4d5bd426f76fc5645e92bd8a7dbbc94def77584de68e1b741af2f94c02b50524a78192824b493ee1591402b6b350fe785f9b4cbb157b3b357229388dff924e63b778776a9fdbe4c9fdf603ab27dabbcc0245b68763612c957a7c27761d22f58151c92569ec0afb91128f7ea7d16aed6a4502a4700e6a7e1173414488256e91a0bd2a6d250ecd159dfd64ff4d1)
(br 157
(pk 7 22 0x5aa8a2805bf09859ad0a22edc8e736cab383205dcc2be56723ada59a2db7ae17b5c660ce542f019777edf5b466452fcecf1098ed45b72ca7edb3509467d257ef235f79bc01005afbca4464d70a25df914db926fe4907c7ad2ee731c6bee6ae12ebf996ddf16fee4502965e24d3dc056a6fc6214ec1142e31cc859f924af3344a20bde17caa9)
(br 112
(pk 8 25 0x5106e49d97d422b2c9040c4b7411abadda3203eb3b992883fedf9220becdddb13b0e32bd8c565eeed7582ba0ad53fc90660b9cf9c0220cd820ddfd07c595d12e458c47e1737f1903527bbb40ffc7bb9a4a501f290cc9106595edee5edf513b0b33b568d45e49fa43cd8ceba8aa8f7b14286feb7bbb4dfc0f98e352cc7a0b8bc26fa592ff4805c6ddfd9ac54fc5a2ccca6cdfdbef70379e49199d22f4b7673c8e7da251ef2900cf89f2f2093ff56a470094a7f6d)
(pk 9 33 0xa4abaf2ca2c47d70a52f7458470d8ac2cba9ee2522bd9ae335abb4dfc975ab41284248f6d35dbcbbcd2da75009247ada85871e68220a3994419b00f86767eb06c29d373a2d7e914fd677b8b74fd23ea9259c4805b3669d887d5e4152293b18cb5b28b31dfb8996a3d3206ebc0fa6d25ee8a6f956ed291a6fc410a6ae0625b6dabaafdce78a46e490e5f6bfc9af6a7b8b75e5dbdf6e12eed56db905977abb7c3324d69d36614c96bcf85b054d87e19c595a4107504667cf70a63a287bcf906bdae472999c208935d3ec50b1e816d4417b98e696a94b41a2592fb8668b0fc9f054509afb3dc197652db168056af5ab068db6e57b6fe5961693c64d76b6b7e66fcb585b804d7e718c90a9fc62256d257ca1d9a77fe2087a33104af229e8577f12c4c0a562acf6da4a6865b5190ca761dc396d63fa4fd17485a414f90e8b514d9151cd7cd4924cc6abef)))))))
(br 136
(br 125
(br 180
(pk 8 22 0x5e451a4ff630de63fac45a9bfe85b608bc6942e2a30ddef051b2ba265d228f6bd7e3cf9777c17a6e531d59f0836b987edf9bd3e598d3cdb2df3518d69de3d2ec6e661ec1a74a666c3178cdec3629b7967db02934dfa717a9bbedb7a6874d21a44c6bc24dd9ad99507d9bcb73aab4786e6626f58bbbafa453093cc6ba1ac54de61bb2ef97116ad331b1d292ef786a6322b82c522701c6ac2bd9d477ac55cb3e101d3e5324ed62e4cc4d0d06018e7cab589f17b9)
(br 174
(pk 7 24 0x13eb9d98e5d6abaf527d0ea748a3c240d86bac59a059573bcae1717b0f66779eb7cbad8d6b71cba7f254712f5e5c8a5952b5366a9dfa65cb7cc86d6f8ceb86b9bff8c5fe1c5b35c9a9221defc213a9c95badf83f77a91792a6ad5d6a458b85d9f1ea9fbc8ba96ea6b59d9a32ff2adc91f37c1be2bd3bf589fef18d5615aa7f2942cb759c0394ace63becd197ffd)
(br 192
(pk 9 23 0xc52206312f77c2b319101ec99f8edf7d964cc8355424dfb2756006c4d6c994cccb59fc064518ed7726fd966f8d3b62eefaed6a5cb109976821f9156d2f3293581bd6c2ca7ae48bfe5ce9a229bf720a98631cda1eb7a665b9e6ee79da84e0cbd354d8bc8ba0964c20fb674d343dccc3daca9950d2525b84b7e29df17ad5f482774d86db97fdeccd5587541333fe80e8fe4a8e2054c1c38b7e7f06915f5534755a0399a6a5f8ce651159129bcc75f5b72fe33dae11f4643a1717ae9d4d3549a68766e34fb48a5a6fa865142bb4dff359a6836fe0ba6641788ce55c265b97c72eb60557abab530ccbfd649b2caad22076983517358354a54739b4fe5bb35beb51a5a6bd20bfef6366bac1e443356d366e1631f6ac29abdf2afcc735e8c8fbfa6b7996a1fcf34131e446fa2e6bab196119438af4ce79ca8759b9ea0c0fe5424366584cc43aa5ea9ba2e53998998350c8abd3def)
(pk 9 25 0xd06b857bfac4d6312f2eb7a1643cfe52b53fd6e2ee145c795ea1603a1d4e9fca459ff2dd6ac616c66c5cb701c1b63ef835c25a81fbc8bb0997ba916318bad42d8f21399954185eccbbc1b137bdfa92315fc714e9ab5256eb4db76f6f84d4e4a8e6c44fe1d6f78393fd4dcbaac4562f6a45479bb84c28bdc84e3d334ab78f5a922f6a6f9b48235b0b873c7166cfe39e7903d6383b05e2df80b6131d5e41a170e9b53fad5a6c631bd1f533d7a8aa540ab350bba31b91bdf474260d643d5d1937868fa0a3d549391307db117911c5b7105dea426ae92defc910558a165b9debbbe3be2e8587103ae452df87142c7905cee41031aaecffb3c3025bc35d5977853432a6ad3f8078fe2e5170e23ce18b6d99570b09b2ab52a6adc62bf194dfc01eacccfb338c6c2ef6f96e2ad8cebcd22e65e223e78c557a5ba9cd3df32d841abbdd663914eb770c336a8cf1e28ae6ecd2a5acfe7d85f3330e1669))))
(br 127
(br 121
(pk 7 27 0x175fe7faad03ab87e1332fe9f5971b24db7555db5d5a2ac6d3c3d5dafcaa744f8b34d630d77e31bd61c355d6ffac14ed4d47426db59c7a34a9d3fc3e01f3ba9cd4955e58691698974fe32b901662ba141d5742ad436631a2be9cb2c1298d2d2e8b2086a7f5d8bd677d3b96b0f7b1886574baa5e4c647c652986cfc9c783f7709b6c9e5d1a87ef)
(pk 9 34 0x43dd2090598eb6ab46adebd86beca80b2a73256edd975dc02fd2515caefb5705602b9b7ca86ebc5a8be74d57bd721d16a15e87eaf50c875ec6abd0fdbd8cb686d16c2a039dc8206c2777ae098923e84957dbad5ffc275ed7bde1d206ac17e27618cb2b7ac2db1a57b3ed5a1b7d01656ed4e6335ffdabaacf41384d1b09cad6d45caaf6d5ddeaf55b7e1ffa8d71dc6c566a873eb197eab5edeaefdbbfccd789742c955e4afbd6998eefe2bad54edf178fcff179667a1f2fd7b2cccba6535430cabd86b07029bcc5b7ca84e3e3b5715e157a32663f79ab972e4561c82d4814a1659aaa1ead870c62ed398ad7a25c28a4355e63610b6d74aa51aaeece5f9b7bd8f431f6ff9ff77ac1b1aa2c564aa0b5775b7e43e5d8dbac1b87d7056ff53ca94e15abbadbf858e675d087e175bc14d6e567f256cedf905ab8f5fe4e02d5523789c53d68f43e35bbac3de7681f69a055915d557adfab0bb2743caada1b55aebbcbbd729774f))
(br 157
(pk 5 16 0xaf22cfb0c450a6f5ecc6116bcdef3d7459ad370a95065dab02efc4edba8533)
(br 145
(pk 6 23 0xfffa4a6a9f61bccd36acb58b7a89775bbc770a8a73166545655270efaf413644bedcde4ab589e0d42df)
(br 121
(pk 7 27 0x1d7eb1ed9b259569268f1d3ec6755ff69a65bd4bf73c598cbe0eaf167dbab099f6dbaa8e965cf6b97e6d86d867ffcfff5364d41b7fe1cab8b2e8d06dfe06eacd902a779f320d86359deb56df8e86967870c0c37f7709bf9f61c5227743fde7faef58fb56167f85)
(pk 9 33 0x872aa874d359eb61b2779721e9dda9b6aed757aac146f31aacef3d434055bd22c3df092bd8c4f8b0d9bf0f9d64f54998d9df5987dbd53f561b37996479bcd62f2b13d9c77957d7557b2ceb315ed9dde6a132deadb35e9a63159da4fb1bece1b57966335bd67df7d6c6b66f8b5d266875520b3d85fbd89827eb1a3997437addcbd9bcc7159f7df2aa45ebb4b26379727abe7c575ec25868200a35498db7d66b6410b31a4f399adf68ae4adec953b46ef9426d06dac7bff06f052ca9f7dbab6e8b1355a2720afd42556d8cedb89aad209beacefbd85385d0ec139eb531d77aca66b1355a41551effc6d0957e3d3ecb3dec34cb5094db6598a7fc4e269055b2a37d79d5d865364a20e622fcb384f5e3d87ef5488adbe1a3a57cccde2fc9f99ace1a8b5d1939ef3488beacaa3c3618e1c27aa5fa66ef622fd335d39e2fab02b654887953bb4ce7aad1e2bb50635ffcee63a54d4051ac2fbed3fb3542dbf31a434b19e6de438db079527cdb1b5641601d5d5d49dfb70be95b3ad57555bf05ff02bff5c4e033680cd577f4f375e1))))))
(br 127
(br 180
(pk 9 31 0x5d84f422ef5cc6a2ef43fd09ece59c60eb5fb76e9951a495257eace8f1abd5abb7ea15389d44c6de05254c6a28f39b5c25bcef877726ea64dc2634b07748ec6ce72effcee877786cbd8f1b4fbbeeb197aee9db86ff52fdb7508d0abf3877d5450eaf2ba557af4bbdd61b1ed592a3d6ac4f67169e909bbc36775217c7b0aed50c3f9f39efcbedeaf2126fc9aa231f5bbc65206ac4b8456acc5de12a35e2fffad53e2f271fc73fdb972baba5431317d74e70e37e679eb67137779de15bf3d88387eab1d5abacede465399933c2719bb57296fd67194a6de4e2997e6aedf762ebb44eb5758bc8159de5c6557909ab41655e0e29c3e115af2bcf1da6e959d3ebfae37aeef619029acb1ccdae76fdab84aeb7cc5bdfefc7513b16e5dff77bacef0aaf3b31d614762fd5aec695669f72ec6f4fcddbf5ecabe5c0f966132ee86b3a8ab495df21f5704c36a6538d29c7e4a8ed0eb5f70efbc1b1a4bc518f459d074efac59c4fd2faf70d5233)
(br 192
(pk 9 28 0xaf2af9c4f422bbd41075350ddf7af938eaff20b09b82ca64b3eda5d83fb88fb3a04ab557786ca655ffb073d63e8660e9bcfe06eceefba579ff568f3dece52e368d2ba7d86dde8b555ebb8b71ec41b50daabbe1c0ddb853bb1ed4377aefd557bc3e29841df6ef32c261face2baac8147877d55543bd865d5a2d670d9e8b56343af4a652ed5cefa1ace7ad17b8f4bb1b5d199da32c1398da62a23498dde3effbbe86876faf4bb3d7a8ee9b8d2c1d67195ea1bee19aeca8a1271d03fafab286ced5cf5aaba13994a62cf76bd1b1044efb17a333d09d2b430cf7b04ed35bf07f20b0d5b6bfddbc1975f423aaa950eb7e4e410cc41348338f439bfdf06f787a375a3796dab2daee417f9973b6a8b37aa459f9d5ebdaecc62fef86ae8dad5d0e526f5ebdddfae0d2642b4d2ed6f32f45757a1bd4babc1bab0d5273cddf5bed7e9)
(pk 9 25 0xdeed1a8cb4d6aba2720af4eeef156eedf8bce78d5da5b81f77d108ac2d6ad9aad09cf2ddda357784c0e5f0de5629dbc6f5b997568d5bf75aec8bfa33289397c4e3ee3a0cf56ac1e4e66386d82415b7fc16d4e635d6f8cd28f8b38cdbcff7bbb9be33f6833ef17a6ac13b5de88dfbd3b8efdfb326eef2cb13dc1a6f478cce95f066ee02b0b2712ad0b066bf6bd55b89e72540ec66c4075e90ba72918fbbb45e24eb16cbd1661659d11675da6ab967216516f60eaaeb2af42ef2fbb61c7596624d24aaeb4e2dde731ab663a8ae7715bb46f52db937951dccae94e1291508ed75dfee7beff38a9a1bfb5dedf1cbda9971935b09157d2ed3e70f1d7d7a071f574abb4dee53ce2fb39158739c3adf952ae697125f2fdb70cfb96b5e65a1d7b760be2b6f59d768fe754d17d54568f69acf5e578a3ebd32ddfae096dc65de25d2ad31a45714f69cd0e658a6f7acef7b8ea1337ace2b459dbd60ec3dd80380b29d6fa6b9af21f2f26ff660addbce2495758d4f45e1ab7dce571afdf75885)))
(br 125
(br 151
(pk 6 19 0x399de8b0fc539b9f6f758f5e2bd77966b93526c5b14cd21adee96e84ebb5c9379ba116ef775bbd7aa216c3f4daeef227e6e749535d382d9788b5cc3e1a1f8bd48d7bf09)
(pk 9 36 0xec8a58d6aa743bbd5a368f6056f4dc0caba892a2a85a7d7bd94594f37366c50e595095428d2dbaad3e45a589add48ff52cf5aef0d84de607bef729aecf14da8af4c65a8dbbc638916ee78574a438b66ff64cb9d95cd390eee5ca9173b37786c2d97b58250b257baf50e9f5a8123503af4146977ef94c5f7418ef87eb691e8250f7463a69dc4e768aa16de577d60929764369f411d9739dfa0d9f65ea9f053a1307e3b8b22cf4ecd6ae50e59f795daa1b22fe80b9d7d439976ca3d06531dcabd97dbb27fdcaaa7fc515d17a9cb7296b289dbdc0cc863671ea88dac11d16436635143e535dbdc0ffcb3dc9577e60dd2cede5cd6badde34948d096d98bc40939646937b7969a04829dff5cd556bdc3a7af3459dc8232fa03bb29afc1d4886d0ebd78a2a157464cb098f1ceea10368b7aa932e9b3b92ccb13b7897eead0ce0c7b29a7c3412dec9c7a4b26eed5ab390eee255200f7b43a8457a7189796b743b0d992edd91b5bc2743bb23d4dcfb58de690ea08deb3aed7b0deb95254765d621b5ca3cd6412b))
(br 133
(br 76
(pk 8 26 0x307e7bbdf95195384bdfe9dcd96fd727dba3dab47adbbadae143cd88c4bc2583b7ef737807df02acccb2e46ced152fa88dfd6a4e9ab3577bffa3c0a049880fee349c4ffa21933a2df4ded96bc0772b22f176849dc4d1792b740d1482a765df73cf5db73654eb962298b478c6bc28952b8bdb7364c75796e772cdbf2fbbc64c6b553fe392a2d80beffe13720f394a2a8f090aba2f0a3e8b74abe16a2ab6b0df425f87)
(br 167
(pk 8 28 0xbe2f8f63a8b3594902a26295b75092cfb0daec06768f06d58d71a1b7b94a3db3c1c641c4b75105c0cab5ed374d85e4826caea861ec18eb7ccbb57569026b5d8d4586d1e879f16bee8a8c9575382e06ba16d45ce8f338be05bbd97e7db3067dbb5be5b49a4fb1d717e16a1ace3d6aeeb0fc77ab0fb3b83857aec3e872dc936ae7d988315ddadf75a2d561fd08ec369027dace07db315c2f29bbb5bea1a2dd6416c1cbf5ec74ce5ee3c268ed42ad31bb10febaf6d754c1c0e542fc945faddda3425223a0d06ade7c4ac4457ddda8b9b9ae3b408255ba6e5f4fa2ad72a4dcb7410b752af1b06c785)
(pk 9 30 0x31a13458f2326592b1028180ecf2a1f8f476856c882b312c2c3a02ad567253b2a32ed3199717b7dbfbb1a5ca7bd89722f14d896bf0a0dad122e6be0532050d8e6bf60f3e59dbc0b77e817add28f02616bc0bdc831954386b5da6b52557b4a5c9901abe7c5976dd2e4d76fdf0a37d52f8355fbf02ae5a6d99b21fad52a2fc1c250ae76f97d547b698179f8583497ac3b59d1569a7d72675255a2291d1221f5ca7d5e8f6bae857584a8bb95fb76ca06ca8f6b3aeb7edf20428f926dbb5c670fccb5692bf40cdeb92fa3e8406d7b7cfb3b495769da340e78bba1c7337fbadf87c1b377792abb3bdec2ba4578d3bba7e8532abe0989f713ecb24d36793538b3637250d573b795eebc77a212554a55412ced90d9adb7197b2817acde8b7d2a84df72084acef56dcde6b4586eedbe3a8fab)))
(br 115
(pk 9 30 0x7d8970469aad9887aa3edd65fc96ef32c2522408524766c45efabdb4cee3215dceff39e069fd4464ee859b2b5003bec72ebd488711f6c428f1d42349bcdfd99dd6e3b8961f0431bd97ca84abebbc4b16c50f92d9dbbe348bfbab517851bcc9ff0b0bd8d4463720ff0468bec7676dcd6f71d84c96416bd5ecbf2a98ee43dae49c36f30f61bd673b79f62c2ff9c073dffc366b68b6ca87d7b1ed7a63d99720691538c9286c4ef339af66f4599676f5bb864072cec5b2a2a16d74e60b0e00cff63772ad9c839166f147c77871a6adc7c72e441cf67b8d1bdfeeb2f61f1b951897e73ef0b587b96cad9bbd164aba5bb9dbf12ff8766425bb8d1cc9b771d6ac5b8912b1a237e9d79721739790a0f6a8646bed7ef35ec816cc36475f6a18ae12af769ac81ff2f6758db3957bda67b816e45eef77d70f36fbfc347b955c8d342ef76bfc0705c4bbcd16bd5ca45746807e534d91cbad45e8742cb7192f86c53f380e872dce73219b95ead654595ebad6a7e3f7c5421c0f2abd1f7deeb0ef4d157fef850ec25ff443ebc5fe15bfced98c9ad98cb4b045eef32e87d72b07e6f27e54957784b7c95a3ee2be9)
(pk 7 25 0x2dc646732ec1ce7a45b3378af2a631df36d31a98c4eab43b4daf1bd3743204768ae77190afaef12e7a9fcafb51fe341ac46a33c54a1943ff4dad50f3e36f5eab7d5a97d6703204c7423dd6d4e062f06b3e0acb4a834652be287318950a77723ba7d4e9b60a839cc5e0389cc6ef126dfac1b67fa43dd7))))))))))))
(br 140
(br 162
(br 161
(pk 7 25 0x9c332ca1d150909b1193aa1c021d99769ddfe85a2b863b4ad28f95725aa9690a3118850643829d56c331d4b2e31d31d82b38ed855daab1ea44386616c94576da3d48b3b773c29f114c3af52a7776a78767f166e97d846af70c94e12039cd82c4be0a093923966ff15b77069a90f74a7438cc313bee43e11a7da5706737d90e92cb4d9)
(br 106
(br 181
(pk 7 22 0xb35e198147e2cfb2b21f5f866af13b076f358df54137930bfb784eda45915aad838debf178d2547a90dfd93a38d2a19f65824b27ae4b45cb4cb41e618c8e4bfb664a0da219ae5366ff704a5ec3095696ebd4d9bc663a4df64ec8d3b3fe5d8bece0cf650456ebc9ee5e1)
(br 171
(pk 5 14 0x60e64058e3b15d8335fc2f8cf628cf01cee27511586add64cf5618f18b79862472ff)
(pk 9 26 0x3963151364eeff05dd952a7628bb6380ef760e473e94857df964665eb077c1bff8397f03dee730cc0abb20b96eee187cb529fd8c61ac8085f4e366d92dc0f7b8903363626417fd946ccbcc52665e8f85f0b3190ba72dd57a6396956c98bdce39838d03cb9609c75fdd91ac0f1d27bb22b72db29ad98665e4080f4b2d05ee5804d974c24d94699126b701c719f709b31a64c756abf076197bbe55b0d89b29bff741798c71c5e5a2b72cc80e30f8f66ff0c86b6784b705ac12047915c963501d770d8c67862a4d905d4e60deb15d969d930c46c97af4355efa3ac1292e5662727f3299066dfcfb55bfe3c31dc8078e96eec996cc33d32f704a4b96f7faac96caba5149888f8eb4d19e8f42c8e599ddeeecaf58a4aff38fda398664720a3c8baf2bf084a3f6fb5987e98545cb25179031fc07dd91695164660687d5ec2de0cc5e5a03d97149d38cedb972c5e2d7d1d6169d394587dc55529e71c69fb89db36f88e0f478dea7ab17fcb7f8d11feadff8203eb4aac21996d72ee4dfc15e9c74b3665b97bca6a88e583e0b05c2627e0946e9cb03966ed6fb4c32c312d9f10d98cd89b2ed2cd560cd561ab7629ddfe518592d80295d939)))
(br 137
(pk 4 9 0x11cc9ad6725c7ae5ee06ed)
(br 113
(pk 5 12 0x154cb659b3bbcd4f744ef109769d98755b96b9)
(br 193
(pk 5 16 0x9fc325b7dfe5f43e1fb070537ab6aaecb0a2c0f)
(br 171
(pk 8 28 0xaf5584b0dbeff0501c3a54aac40a2ffabd6d9ad4aecdfdbb08a63c2fa183516b91e385c47a935b08bd741715fa92d5a16548ea3c89d1e471a9662f1bf2a29596fd560a136b37fe9f6f4956f03568cc5506b9d942ca9579d0b6a902fd03cc4bc8f47378eb575398c25beff0480cffaf559f03e3950c564b45a3c5bef8c20eec14df2bc1b11bf841f0e5da1d2a062f1993ec373d91d90782efa063ad9)
(pk 9 30 0x1ecff79a2c5e2b57b6ec51486926ff20f653c4f2d37928498d0a472ce4e0cdbf840aa2c22f251687114addb7459beacd9433bd07eb31676bbb309492c1e5d977d9379972787e742f05d8602d3ec10bc04deff0bc5e9e5e0a0de63cb6754bd3a82e03c114797740b0e31c5b187567cde37beeda904fa35453c61350cb3b90de2b065fd766593e260a37fd04f6c13a1ca9576515bf51f78cfbb7b71e6069ed61783c079d05e01d7af1399bd78e326c15b40f966b6fdba84c6bf56fb6472a187ed9708a4dbc3a54d6fa3a59987854e03b121c7761a1d4b0487db89d843693e7c53fe31ce429c1986af2cfb79a2da616bfda673a2c1c564a9f13b7db22c80e39ba079a29f63aedc9f4d90780c34e8276c948e5bead3ec4d45aebfc280763d93963a8e1782f1fbb2b3a9dbed5c6b0df35e9b66fb584a932e05fa6f19abc2f4383cfad949c9fff1bdd93a39e09f51c0dec85ed906a90913aab6cde560cd72066529e03b040f094fe98e91d88438d0552ffdbc799)))))))
(br 160
(br 174
(pk 6 19 0x272a1c83515db6e3a5de12791cc84ab496ec82f31cd6bd76a1d565faf2ae5a426d97b86625c1c4ab07b1)
(br 136
(pk 6 18 0x10e19c22597e61802fd9942c8e63b9d4ed9b930ff84c823a1883feb9a44640718e0e393cfbc02128597d3f97ea72dc5ea42971ae54e35877c55b6e475d5d89db)
(br 151
(pk 8 27 0x53deb081559d8a52ebb1e582619903c692af2a1214fd4a853f45277441305453a5cf31adb55b045adbaed877cdfed56b6cee5b8d45aa77d17b15a5c69a207b570fd7613fb0df87e432df2b8c309c374badff718387b21db0ef7a212288cfec1e4b61aec8152aebadbb9d0b390c8a2a54ef5719dbe4be2a9d8cc1f81f843b55d76ec8b46597db6e7579dfdc32f76089a2d6dedd57724aaf464243f3df6d4e521a859d)
(br 84
(pk 0 0 0x0)
(br 106
(pk 9 32 0xe651875b4507f11e69c4eefea9a79e19f52dce25e688dee794e620251dfb0752799c786475db9ce78b45d407b0dfb4b60bd5fd5a2244b38fcd5e3f6a655f4f3395db7f0bf7d528febb56ada32a9cc9869e2e45bb7ab49745bf35beabd4e348bc348ebb28a7849c663238cbfed914862bfaa27b655725644e312b86d95a403f0caba33fd445869ba92c27cf0c4c1b386fdbcd4e34965f688c84cde7986f26aab7e88cace276fcab0b0992df549440fff2ae59391f90329ef153a1dfeaf37a540db21381ef38cf35aa80d8f08c376528581987073a2959359d720792a0d164599459337a963e06bb56f997260f45ad224a9b3ea488982dba357f8bca44edf9bc6494df9032dc9863f60aab59bc1f81e876c93dbf01ebfe10ca296355c7ca7acff46621c1e03f090b0df960957f7)
(pk 8 30 0xa26180787e754fbb62fc68e72248e0e07ff6da123da54e6ffc343a4424fd966e986ff4aae8e3c351196274d52718fcbd8b357d954315bf36d8a4f395fad901945b291091b2fbc7bf3e9e62d969fe06f309bb13d6d7d6f1862d8dad997f4a8690a8bdf70873290fd8fbd426dfb0e1aedac85edc6b6f996c347f078d68e6103ce8951cc171d44fba6b16c5e3adf9bcc77d4587ed95b48f5a0907b6c8aedbbcc9e3a7cfd3b8e4a6896902a8582dc5a254435b2dbff0a7edb4f118a42fc418b5436fde66f45b6cb363ada07dc95a53bfd91b29536e248f4e29fb207f5384d5f7))))))
(br 164
(br 161
(pk 3 4 0x1eeec9b27665433)
(br 174
(pk 7 27 0x136071325e20ef33a32a1869acad92b5e56bea79bcfbde0e5d8d9ced17cdc613a4fccf34c4c078bc1f17474b5843f27a6edf1ab155e0c33ea04c972aa47d078b5be32ff2fb66f3c02068584b4c9ec70c7ba9bb672d92a322d314dc38c7b2198267decfb8f79b41)
(br 182
(pk 9 28 0x1d0cbfcee4703d3e7ffdaf0cc42c5e6f278e5d567729b92e5f5c70cae435882ffd98bfcee348f3e8f8bf956ccec38e5effba4d92a3351805829f7fae8c6e66e7ff68e39373fde5d55c71d3739bb5675cbcc5bbffc4f14711c662d4a3fcff9b85867bf9c1d92c9edb611581ec4ee52a355bfc3ccd876d90cc49fb38e7ef0996f36fb6cf30cee7dcfd9482b3b03d78e199cdb725926e359c68775ac1d3e0cd1c4b90b9b0bfdcbe09c62331ed37fb7baee118b08914f6972cb6d83b0ccbb3ba33c8e8ad9323fcdb65fdb075e38775a4f32e561ce33b37ecc8e6380797e16d833323a5f12ab79f3f7ee658332dc02af7dd30d3ebdc76c7ccb0d6d91e6e69bbfb4770e9de7dc73bc0099fdabfb21a49fc26a19b93bcdbe0abdce34969fb3e97bcd722d73aae610065572d945a6997466ed1d764dd6553738dc724cbeb72551d283571c645a24470ece84f5a1d8eb59f7cc39feb8e561da36dd5e19a1c0f8589f952b6fa1fa9e9)
(pk 8 23 0x2e93e64a49e1dfa7f6ed4dd7616ecb6d165981e524b0cdf7bdb727ee4693a714014adf177a48eec81948ec3865dc90b7d4db640f250d4dc8e4baf081b9612fe38fea6fe135d25b253b15f0e2ccec9b9f60ef50cd8546c4e9168cb15beaf0685ae3b13b226871cce31ac2c5079c69e3168c27ee0d5219985ee4f43b666b03c3374cdcff196c8e97fb8e6c94abfb424db2e12feff23aac56a0e2feab0cd880295ce859d8b6ff8cedc49fb01efbba9b2066ccec3b4a4f764a5ce2b95))))
(br 151
(pk 0 0 0x0)
(br 113
(pk 7 29 0x11c1235ec8d2dd7e2743904d6df9b4896926c8f864d89805b77c9a7826dfd43bb280ee6bcb903cc9c730721c12e384d1c3260f0e6112135f90fb30b34769a147d1fc1a9625c209012074c1323afe467b072fe566cc1b56acec26fb24b79ace6f7c902c26b60d538eb9a31671ceedabbceabcbb4c255630b5a58f6473edbf60e5fc5665ab5eaa32fc153edb0d19b1)
(br 125
(pk 9 29 0xd6b3f193c5a057616bf90c2e7bbdd96085e0fa59b1adf3a6256cc61f883c35a59b798cdc82fe89f322129b3ec4bc755489630dcbbd37194dec7dabbae33dea5f93db3187bf52d3c1c5137b8c8e06916127aed5b557f3b1ad67278b59675ed8524fe31fbe33234aaab9f05621558a919453c64aeb7c9b26f32edf8f571a917af5b68592aecd9322703c5336553b0ba5a609d9365edb2ce3b5db7db665acd97c93f0877f623ab05755ab38b46a6cac9289b3b9b8c7adbfff1e0df7cb18f32f1035d9b24b4dc5ec20a752dba18e7cdd766f6138c48a7fc76a34882b138c1cdaf7e83b15735b7bcc0f23a44cb279fbc2063da8c96ad5d8e36f287849637966a97f32c5607e76a4659951bae6c692e4b4c3b26a5e62b89c8e659292d9572781ab40f5da4546c22d190105628595a2b55cfaf460e658d2c22d6ccab8053fc634d995)
(br 174
(pk 9 31 0x34fe97478d4d90589549caf95738c7b462ed07c8fa247dd09527595df44aa93247e1628d4872d3ac57ff23d36075a065cc4b92a2de7a9c0f92d0ed327bb5497865d6742f10e3ac45e2d5e8ca54561b4356aceed206ecdf04cbdb2619b8c4ff0835e12061f94b19b16b7dd6b38870986926ff4db7f0994af6400b2f7798f65c712a05e876717637d0dcdd69b9d06eea50c7e1cfe8998fb1c079ce1bf41b3e7d2b31d74bedba0495ccf7985e38f74c89b71c4dce63af35956fd00f9be9a38fe5d0e3263abc189b8be54962bb140fb570977841d8e8714cf7325b097980b03ec48104c0c6c5859f6e342fc197c966b768984b154841d3706ace8175a9d5accf1929dc7ff00e2955a6ee6ad47a86ba7396be4520c64e395fffbe1bd761ad3737cabc6463b7f504b6b628580e4a9f47aecbe38fb705ae3dd2fde65d270ef7abc65168731c62f112eeb39abd7663ffa79b22519671cca6df45ea1a1ddeb384cc70e5b)
(br 133
(pk 8 22 0xd375ae4522ffad84cb197d5d92db6ed334ee404e7513a827f14b47827070ad4bcbbad4e6f3b5c9968f1d40deadbb0d58e7d361cd8b3914f8f352c2148d2fc1a3c3bab11c0de68f32d854f4447a90ed7e4b4fa79876cc301f1da33e6d1e4f0c9ccde47208b53e1361c130a5aa30d3d7625c8eabeb0191ea5d62727a5b309829b47a9dd64b296dab78ce8339bced853e0793c822d956de1c0ee189097d62b55c15c9829e00e0d2d87671d51c69f7347f788ca0c7482a49b03eeb5cb6ea77380b4f876e7aae5c9683b4db983c4b13fad729b0ba8a4ed4ead03e3c2da3fe0c20cdf5e65564115b0fd87ebac962b6fa9e2da3)
(br 161
(pk 6 19 0x60e6f2b6b392a3c963a1340c56f30fc242659abc967645ef8d35bc6f732b64b1d951260f8dbf1d87dfee1cde5fc944a4e13bfe55e6278678944d1f543dd185931d1755eb5786db)
(br 137
(pk 7 26 0x5690469379d44e56d766309b7ef511df43bc78651a788e953e71afe4b06de392d84dfa40b6cfb2ff2d8974d22022b3eb2dffb6e61c79deff59dda2baed5e4794dd722f1593c058eabaa751d11ea3ee19a7443bf979ef54739e8ceae45665bff26f6d5985dfa2b73b6c767d97eef20bd72da3c6717ae6ac53fd9b)
(pk 9 28 0x87076028e57dc92c2721d1e3c9f1915d6725b2aee779ffe578eb79a6139d9bc484a0fe8e6b4f9bdf4952711c48ebff2d87612b6dc31daa9f75a408777221ee68d58cb6765dfd2fe659bd3e094abf1c77630dde1a88da3b9b2ceb932da6e1c5ec206e984938e85a8155937fe0c43897f339a9dbf698f665fec3b8f7381a733b13448209fa03ff7a84c62c3edcaa96c25e7c9f1669cef47bc49d56ed6f8dbb1fb384c4e4113cadbb5be3c833cd66ffc9bea8e8816f89aaa766ddeb562e434d68a8f29ff38b3043c9dcac3834aa659913bbfa5494c6b6acc9537fe4fb09b6e417d8fe20996fa961daa9fe644e1873c4a9d86ab8f355b6e3b2549c076d0af4c87599c7f51e09e55f59632e6d28fe4bc3cb6699cc53d502786e641870770ffc87cb613c78e6a5ca7df258bc579b27c3b6288f32c3b5fcaf0caf1de0e09ca98796c24eddb804961dbf9152579ad56e3515684948deafaa48f9ea76992df24a9bca4e95772006af9b08af3e70c243f12e49994f1483a3)))))))))))
(br 136
(br 152
(br 127
(pk 9 29 0x1c63a39c932feef7ed3eeb42cbe7dccc1ac5997ea078c476260be96750eb3a7c6945bef19f45eee38ebb7a9bf5d1cb59fc1297f5c0f758dfe6bb59d1fe412afe1c0f0d7edf522af18e1ca874e45add4f0eedcdfb8c315ffe8c5bd5e12f7bb9339f0edce24218a9f4de721cad76e34893307623113529645eeb1a53ff27581e777a8f6594f95b799bd16af09297d4aa3874f93daf93863f493293781e5f27bd63caf2bc4a9d0b594f8fceec52715cb755d16a1dea4fe0f2fa54dfb195ea5c0f928af3a7d02ab925e74398c8ef526634ca8fbf20f2c9da9f7627964da2781e7b0d2524f7cae50e5f3181ead85deaf6a137c9493faffc7ed5ebd6fc5a3495ede0cec6ba2715ceea7439bd7be7f4fa425f0274b32d5a21239f645edeec7b2f4e54ec50fc392ff98d26f2ec39f359f8ce8de591c8df7a6d3f6baa7628497ebd5221cbea7e74f3cc4b33ef17fd40f1e6947277cb)
(br 134
(pk 8 20 0x3bc2381f7b156a62fad3536b92c80a8c750be166f3b872d36bfce917ec6f4722c9dea72c03de2f9cbd34e362b262c97fcd7cb2258b7b496e12cb11c1538c369c472117e2a0c2771885ce4b6da2cdf5e77b9dfb091a4b24d99634af9b6deed3ec96eb77165ac56ceeaf7d067127c64ec5072a2573bf673a5edc7d24cafb3a53179b663496424424b04e0e0262d299634b072ddea7710983b592db3b2603859027632e8c3afa9557ffa9)
(br 137
(pk 6 21 0x5f034abd42616a5a74fa9e73cdfc24f94a9d89f6706784e269fdb7016193cadb7e217cb0a3ccb69bd522065a3909e5b0b31a7c274600274b4764f257ab7edbb084d7e2fae56777)
(pk 9 29 0x1fedbdab0a3c0724d3fbe4e6a712e1cd1a7c94bef369a6d7a34b15725dc32561c4a4708749a3b7e48b7fc61a6f0974dcc276fe139953f9d88ee788707861df2d3eff19746ab98e6fe9fda6f34f91d46b52eb68aaf1dce8fe0d3c672b2602c7657b9e95fa758b5e7fbb708e727aa55f97d49ce1dfc6a36201367f624c5b3e9a4ef26a169f0e7c694bf7cab434a8ce585ae5f169d098e71952db68f1d97c0c1fe2694b236af5a65da70e6d536c51cc768f37b6e9fc5b0e9e613a2f6c91cc6ef12072e8edd43f3b1cb1248aae9750089c8e4988fa613afa7fe45dfc8f652db35ad21dc7a542f83f00e5e3a24a5cb474f89c19ae6b81c8995fb175fbfa8b2b69f3e9a4b21f8ca498749cee9b35a3dd6c52d2568e89c1a570c39fd6da55bc618ed280b7ecde597598e72d87bec59fc270e4bb4a56e1a7cd68e4b6679723bc1c3b52db4a9bd5e8f43e3b89967129da7d1ff29fdffea05e5768b0a5675977b7e8a8331d86214797cdfa76a3e818042db6c52ee6c44d0982d1cc1b104c5b378e7ca9ddcb2dcdfd2386391265fe169fa32ce06abcd313592d4b4b3c58592f13ae4184fb33fcd2769f296d95e74d36f51a557e0f))))
(br 160
(br 127
(br 89
(pk 8 23 0x122c5cec62fcc9b73914e3e4117986b53539f14b5bd17fdf8282f874a19c1456cb568389f733c7d4a28f97e2ff9d3faecabdb12db6416273a20b05658c53b835e21fbb1ecdedfa97094350a9102e2881c359ce84b335249369cf36d692af8c476587baf09af8bead0e77e13195766595b1394b92c810d37e1314b56117ededfb753518abeb261c390a9058bffb1595b1da79846f4f10b6ccb6dd5e93ea6f9bf5e2bc7baf3f42f5239d33cfade095d48a9d5f5a53b66173bb141dccec70f75e1dd68dfae52e6d30c6d12c91ca9c5b854894b145f0e30f7d84940fad528f95b8553c319edf50f7a10e4ebd6fb9ef)
(br 81
(pk 7 26 0x157e8a8f6dd48132db6b38844e6dd6a7da4828af4163b25569b7160a6e5d758fb788459e33a03fb5709d7f72e57fa8395f885b6c35f2d78dce4a68edb621455b70522e66f2e273ad3572e93b9f6f587c3573b5e3495b43e271a2675edb10b8c8b4ad721d0225897c60f01e4ff47ed2c65edcac7dace5f6d9dd1c4097e2b7a86a145a62d3c2fd7e1)
(pk 9 27 0x105ab4e76b87e4a2703c3aa77397e924a0a07efd780f07f17a938c5e4df262d2da495b75f563075de78f6b6efc5792d563f630f5baf168287e73138bd0e1aa5cdf34825fd3eccebc34af4720472d71094bab63f7331d2d2ad32c26d72594baf8352557fd07e7c98bc5cba86871094bb14fa7431ac8d0eafb7e7d07ab62ce32047227c25b7d44b12c7e63ebf12dafc61317a3f998ab1f9d8e64e5e8bc83f8b90ee1cc4c71dd5daf161debeb5270aba4bf5fded78fd0f86b7e326876f23d83f9486a4ead3b904bd07a0b1c62fced156dba44e2bbd52e718f78449bd61f52da169d95ee6db0931bbc269217fabf502a55c5572c22fe1d929638ebc24d73da4b0938aad1ffea67be30fd37e663b4a521dbfaec7cbd41138975aad9ce31b1438d98e5d88c4bf42f5cd358ebc624ef52bf0ac9ea055fa4a2a3a4b03fa976dafb78c27b59ccb53b5c5fe31db7507ff435d641524560fff62c1f8d4f)))
(pk 8 21 0xac06e30958d592c55b19980fcc6865fee3f93e3afe20bfce916be3e92ffb580c97de15bfa1f897be5fa780a99d933b00635022b3fd64dbea7494cff63cd8bb4a3f97f1c9e6fb2fbbd4677ba034cc15b71db785c835b9af03176bf09c8947883b95fcc24d02773ae9e2bffce9fe811e772562d5cbfca40f89745a7abaaecde473598edfaac757cc6db6c9f2af1ab7e6f2ce618303e3491ed00ec3258c75f7c2d0bd720ee9bf9fc2fbb157127ca0817e81adfd9ffcfbb67d5cd19f5673a0305b52ce76b9ad496b9920f))
(br 166
(br 127
(pk 9 28 0xa439fa18beb6e8f7598c073ae1c1fc35599f4c92a5f744544b95fd96612798bc2d93e2c696fd3e4fc2cefde4b20a7d22bb7af1e41ff597d48878acfe5612dc6f52b07ad4a7479d612d44bde22a3995871d43f459f57f1a9de4a14b5dbaceeb36c1eaf22b1e27a4c8a97b75de5d0a7475bbe2a5675a2a125939a4482353b915039fb9f9fc252fc39e477a66c101dd7748207d892a0aa49c3ab3bacbb63479c6395f15b33c8f4f2d6bc3913ca9f4e3b10756727c218a7b8fd49503d5e395aa1f2513bacbe2ba9ff0ac2b9516456072f96ec36992632392563eb517deb7152558c952cd9d72de37e122f6c207ccfa8713dd76b796fc6fad1c7df53ace4161cbedc679ed87b593a616d9e4ba2cfbd676fb13e9de57ab865dcbbb51677aed755933195d655b631256dfdaf2d47beb16bab95b2bee9652adb50d7a0deb2cf160f071af9d379654e456bed5f551f1e4c46fc22b6d8fc9f0945807fa6377ad414bf8ad8eb998d47a522a6527cc8af7d53b1f6ae1a57f2b0ae2cfb7ab130c5eef768c632570bcac999c637a9f5897c5fbc9e65934afa72759ff5e32a665f25df90e2dd6b7a593da9ab)
(br 102
(pk 6 19 0x799c9f5c76cc3938f7546a19ac07108736702abdc63a8ca599cc42b26870609afa6e38e7917e2a7fa0902ab31)
(br 137
(pk 7 30 0x941731b8c05b663c92c424981cccebe967391ceb48af79f4ea1d19672146b1336d2a64b5d700d02c53f8998b316ce98e3ab5737f6b8e499f795b2675a1d310a5597db68f77a8dcc26b9ba03251ca866f09aceb92725556564d9f464568f0d59ddeb50a9e43e4ff52d439ab53a6db31912a7588f2d715bea09f439037f68231631922a944b4e742fcce6e2063deab9ff)
(pk 9 36 0x156870c5ccbd99eb54fe2055ffe1ae57d4afdf1db6721105f45ead6fdd77841bab38ca7f5ab7c428f6f033b42cec4b715dcca5dba8f632ef35bd44e4b03c6996ba6397fb39ddea499576cd3e4b32c672f9ac140ab519391b65ff3759b60a9f69ccb6ea33a5097f7fc76b15ea16d9bad87838967b3cc9e5406b17fd58f7c63aeac845f056cad83b57b3fd77f35b7e2f15cb38fc4e3db4c951c89ddc9f0fbb3ca8551aed784a2b95130ac60ff4e53324c95d65f13b7840b077789c931887e5634ff6b31c0adfb736e7ffd2fbce3c15a4654204732bc639ccc5fed44a99af884180798c6863ab7fca8ae3d92ade826dce306795260ee32ac1e4a8ab33c294b2fe49c3ea36b9150d5f2cf1e211749553feaf03f8d37a7f43e21db148ce3e4ab2cfa4e12ccc95fa65acea3f325419d077526b081f3ab0d51bfe5495af3fce8f2d75db640e2df9bd76acab064bb9254259577ad4b57732ff6f9892cbe3a8f1cece4abfdabaec6aa331dbff4829e20be9f52aa19f46b7e4f208854617256cef33781875b935e7f5aa6737))))
(br 174
(br 127
(pk 8 19 0x3ccb6bcc3b7676a57fd796bf4ed37b99deaf3ad9de4b8dfae7997807d575ebae712ec4faab871cede0793d775a1d037bd2aaf2713d0595ede217f87bab09feb076df0825fb4ef73168eb63d98bda5cfd61073cd572dc0585bfd95245296a4b625f301217e78ede76cde7b82cbe05e164ba67ab6ef907f1deb7f6e70092bf6bd48f681f2dde79cc97245757a9512e77399a801af1cd4f58d707a2cfb5eab1ec695d1e5f7c9775b10d52ab381f0ed7b6eab7dc21483f8a12fd03cbcea3d4f62fdda540f1be86255bebc17b9)
(pk 9 31 0x1dd7afc82d8a3dc5a532d2a1a875a9894b8847b37d9d361232b1625ab520d7d8b93ed22e662bd5d092ac1f2717ff20ed1da665a3f97c42f9bb167af256edea917ca1f10a5b5c4aabf312a5eba63a6e39dcb7cde5ce2ad4b93517e5a29eb2e75c19464a9daf1c6556ef11fcc26b90ee6e06d76b0190ebb376c8340cc71918b797c42f925d68c74dc59d772a09f9b7dcc4711ccb204fb13ca8ad2c952d032468c7621197f26cfd6dc7396a164a8777ad5374dab5677d6f9dac53c03cbae7372f859e6e773c9b9a6c0fb7e7dd727b6f5e1cc6a91ceb4ba67fc7d6f8b45f91194dc766fb7f37df72a0df32d5375d091692b5c67fc0cd9279d018bc3f066e8b50b3a031ab5251e65e0f92a4f036b167b4731d9b967f526c77bc2f2cbb473998b7785a96bb50d37f691169fa682d62705dd5aa169b0d03e2f7a837bcea169bfb3af80ee5c7018d62f77b98277d5b5e7b14b2124b71cb5d679d7972c703e57cdc4f9b55e1))
(pk 9 26 0x62349e36e8739f4d7e5d876e3858c1859b57a1d42facdba160f93987e8ffe36138d7f83984dec71700f8d1c63373fc640dbe52276c9cec2f33b74c3a0df4597aa39a6c6e3845c9cd94a16a3b0737f5930163b197d7fbf1dcf2a2ae34c1c2c94f94f11fd4efc2d703dbe27dc89e85b64fda934d8b6e5d1947f31798ab966962e364b9ef4dbb5b32fb0737f2cde26296c34d2c5deac2590970caa6c276c98c0d3734d4b6edf5d318713cfd83c8baead5373a1a6b1dc65b23b4a917c2d990b4a0eaae8e739f3aee38b5dba9ff91002e2e7efe4029b9b32245ee4d30791c8bb8e0634d660138ec426952b183c59fe0f09f4c59ffc7fc5fe4e9acaf522909e2ede13f98af8bbfcad07959ff370eda68e0fb17e7ff4f069ce40a7af8be523b6c88e77189affdc71a671c4c16b8ff20c061d0371c3793d798c638774887089148bf7d0adb0fec27cd534e65f38ce9fb6ffac63eaad03c8cf42c2485afc014ab26a9a736f36e4bc5c73ff5d98654af9b81ae461f577a2cf3638eaa69ace606e39b356286bb035f56b9ce875cc4ee95e3bbd84adbd42632194f71d5e52faeb03d7295a3)))))
(br 134
(br 152
(br 137
(pk 5 14 0x22c481ace3a9b4ae712877ee4e8ab6ec28f45c4bf5552bd217a6fc49ba3)
(br 125
(pk 8 27 0x2f4abb71885e66f94c58f207f64c696f6fdf4ec4b3dbdc554b85b70bc81519bc4251b3c7825f5676fb96b9d985276bb478a49f750963d7f1afd45912fd5cbddeadbc5c955f0950e32964964710996a52a29ef204bfa16d98f6ad2fb6e8feb23df62a61295c96ee5be8d16a792fe0d72a5eeb77876694fa2e94c2eb1a00bbd2ccd9363b518bd171091cd7eef516959337a562a4df39846f9b72c6945422f317902ef6ebb7043863fa45ccdaec192a29517796b8583b664b7bbe9dbc47b6184b6a9577acf31d5a356186f5bd5b7035cb1)
(pk 9 27 0xbd2f5d22f255f0ea54779d4a8842fdde757c2df591f152b6770e89d1f5ec1dd25917ffa13b7da896ef473a48f3e138d3ef2c2bfa7ebfcbeef75849f5d72b557238d2849e6dfe72c8875783ff6ddde57a575dab9c7582ed6dc016f43b1f799394f432bdfff437d7dc9ac2bdbcb30e73c422ba8bb5726b1bfea38bdcb1a6bb9f6b3b16abc4556f8779753a52cae43edbc49bbc2c37a51205bf32f2bce7b3ff9fec52dc0777804c72cb9f962a9160c16f4d34db3bcba9dfe6b4afa5925c7f12bacd25a833c3d5c1cff409d86972dd63dbeb0d3e11379657ab962b7dffb33ce2a1f61d2a87dbe7775bbf9c761d9ab8e6754fb7c75b871a5286923e4db59f5bf1ec34e84f838976643acc0cfcea0f456a01096578d225a485888d212abcfb7d108079f6e13eeaef2a9df2c79896a9d97f2fa38db8de757e2bd2a485917ab475edf0d6db7ed35b73589d4e00f980733a2a79c5d677f803b31a5845a2bceb590160b736c7dbe8752f2e8a84c3b4b14be818b4cb1a7cc53b7165ad84eb4d9d12ad07676ec2973b2506acfdcf1e5871a3a9138b46950df5e6db9ad85cb56aedef862bd4d1b1)))
(br 158
(br 127
(pk 9 25 0x124e3b515ea46fd48ef58847dca8fbb52bd967623cfa2a3bca39fb5618448ebe739025f493b926341bc2b12b24d51486f48a48b239eec47bcf9ed3727f7f5e79a0493159e77a083d79ee563249a86342523a2d3fc65f799c6c4662bf9d64af2f8967d175a257398b79cebf77adbe94424717b146a952fedf9bcdb321119695498afa52a9cbf8b5dedf56b145e0a5ab1103b61105c648e2124ce803aaec33cd4b9c422b42cec19dbcf2e3586ef759961eebea865d2db15b7c4b8ca65bbdd66219d48665795bb3bde1eac9f239152d61d557e2bd7249bf9f186758884ad9bc345608a39dc337494aaa58c4b22aad4c64828858a2b2c999253583b5f9c57c58d3b495ae875e867de579ce2b3b3ce8eecfd8cf49ce49aa212fe4b60e0a57eba1f0cc4f3e4398aa8de19bd2b2ed3e4e348cbd1b072d42cafd)
(br 137
(pk 7 20 0xaaf7033b23b833b019d4927c2f9d925562d984586554acd8c90b3b166ef7974a3b294beee2cb581d5874963c9f0e73abed98f2bd24d1f25366232ef557643a0e8c622d7f6923be72b2fe9b11f458ea499acedb3037796ebd2faaa2a4a9f7b8c85)
(br 113
(pk 6 28 0x13e15fd6dfbcc5e135d37cdc2aad36c1c4e3219a4a7c69370664b0fdbf59c77d940a8cb6c3819ad8a3f9f57f0475cab5f)
(br 133
(pk 8 36 0x92b543936419f0b64b60ad4a56d2cbc9027d8933c96cb3e362ace73e0ed9baea82956aa103f52c4ec17192687033b03766562bc2aed82db4381a7d1c1bbf21c962b0d6f6bb10aff68f02ea96636db8cebd9aace9d30b36606628a882db47eb92897ac5652220dffa8fab3e16e91aac68caf7d77044db87053226c22068afd478cc0158fd3b4f8ad9f1da6fa487eb2f9f5367755868edbc32e6fbb5e3acec1e8c9b4fa08760c9fc13a53e62abc6558cc3e854daaa49d833e32acf93ebe324a8aa995)
(pk 9 35 0x1566ff4b8975ea6c28d2056f39c16d53e5ba8cee61b9c621472e9f7972598cdf0e03fda17543b6b1bcea2a5f0c45f9fe31103589585624c69299164d88acbfb6685bf68a8c9ac747b4f844beabc7c71888c6bf6c5e39caf9faa199dd151d92a42bdde3ad91dfb37a91d4a3caeb9fa4cb5da6e2aebcf374b7c64229f3116876151634cb92cb29b1a6a93120abd3e4b6f56aed3738c8593695a6bcb8971ec14b2253b1ceec220396a2ccdb118cf9364abb5f19aaabdacba531503a84dcdc67737f2dd64c7b083daaad493628f8ca077a68caf35234729b0fde57afa2a21d4aad1551c90add7eea5956a6ebb06186055cc795ab7d150ad4e4b31a2ac42b71991946f05112d4d2a55abb4dfac4997db3057972fe8a989d956ba3c399164b02f9b570aeab7f5e03dd46919c95c7caf1a08bb78ce9df17f0fb9562630cc69379da95d8963d376bfd)))))
(br 162
(br 172
(pk 9 30 0x45c610d23afe524b1345ad9869d60e172042db2638d4d50130b79363256d83b08b4253a3ead37aecb3ab2afdc5257835525a6d5a2d60f0e14c3aad54b3034a031dd7096749417507556113aad2a149f190cf64168cdfa6d46c7dd91480287329b6106f64975ed73b253b70bd6655ca95e148bdddb4b26b500bc4071ab072532c072abb25aa9afb761e584d9d69f65174121d17176ac344d4a9f6db1bd7f1daf09957c657aadb7bf007abc1d54eba36b8a41c90922979f590597562d5931aaa92c8ebb4db5d19ec1dd92b0ac1f92c1457247b2cd5a356fb5c2b0fddadf1ada9275722f76765171a3b35fa6519768baf5d6b966d5e6c49522b56a6c03f65beb59514a5419ae274951aad855a474a8bfd79d09d464a0ae5fbfd0e75e3a1a40b7cf59b7d6b1f429720724029b71c522c9773e8a848d53615e9c90d6ce2ffd6105d7c7b3127b38f84aacb666f52871a966bb1f81b368772cdeb57a87fee14c9b93b35a2f3b2145a7d5c87f84bbdb8e395064abae2e33)
(br 76
(pk 7 18 0xb5596588bd5b968f066adb7afed3186632fb25b80e16c7b7ff472e4b65565976b7d54258d44658debfb7ff42da91dc7732147d6f5a9b22d358aa6cfbae2974a7f16a1d86b5765b3729a3caef5956be95)
(br 180
(pk 9 24 0x6cbef99bdb703526b1d45cb72f848a4bd56bce3866f776ad4fa454e9acd35491571de5c6f0671d38fa3ff7256544fe6df8d46d1e576296f16e0cb313475fef7af0f2a2d921dfe2685b4591e74e38a76d2bd91d9366bdb717eadbaa866b254296b1705be3018cc8bd6bdf96357faaa72c157aba8b066b1bfd93a3293ee384bdc33d9c90afaab39028f9219917351d569b271dee206ec59e3d2647956bd83d917d1eec98c025fb964716b0978d38c14db5556b7aed851e5a90fe6bb8b88137fb96a3516ab5670d064721c67d67a8c657fd1f9176171b2eeb3dd7c4d13fee3330ca833aa0d7d47a04fa2f9bd57cdd6a48ba3d5619902ecedc66bd43a16d309195587ea2d5c8edf2cf1ebb7bb6efaf557b595edb3a2fa16f76ddf48fec902e3f480b6ad360bb5d22f3c9af5b6f73057a85b8d543b1739ee978f2c8e74fd4fa3cd687d7)
(pk 9 36 0xe301c52319e7b24bb56d96bc66b6dc814aaac2d82ab45275ee5ea2ad5ca55a1c4eedbc5c8acfe8fe8cf60e5fc3a0352f74678bebfb0750cd69555be9f7b3445247c06339249f122a0271e19747c0152a35d91c8105347d3f4c30e32b6cd67d3a6546674c7f156554541d857f0b206275eace217495ea6a9ae4b6e2d44944af28fef65b7358da352055a19ba5572419d078a9274caf00e6d1579b4cb4f65daf1569ad56956c95fba8920d1574a54e8b6f64d671e1f71d274254572ad030d7d307b210cdb8e5597abae331a54a4164c5e7c28a2f5ee922fbed309550c6a4d632b076f86671ef648bdc62d62ecc64050319ec8a7350b2633ad5ed5da775cc5ccb2d6a832ec9ddb249b233fed30938e09217b240bec3e5fba4796dcf865176daf5730e1b35e8e6bd703f5792d5585d9194dae8761d733e45466db8398696fd960e2159c74e3a2f3ff49f43a8d56d35a9dcd619a88330384b19aed98f21d17eb22e3aec9b293))))
(br 166
(br 127
(br 99
(pk 8 25 0x1d5e9c759c41cde15f4b965fd6a0b3cf7a9f5a8cbbb23d2895eb6f2e5db8cbfbcbb7e1ab5ab1606a55d87eb574eea0f7cee94b1973bc978d4873f1b1f1d0fe2d8812054793bbf6dd465fee5a3d0b2aeab32e2c3a94a513897cba9c8b4b5a9d83431ff4b5d9bf5cab159e609d18fd6a3a28d7f72c41c1fda6a3fa9dfe799599cb3efcab71b7856aacb97a961a5ac5ada63a9ead6769a65de5cfb74bfc96774384cab20e3d9be6e37a2d56ec2b7ec24940ac5fe9f6fc5fed45a4fb7f8ad4edfd541615ebd78ab4374a1d5673a586faf5274dd057760afdf2c5e1f6a36ea658ca4b76efb5143aa2b39fa5cb59c663f97674f2d3ef3408c1cac4aa4ec52a35db195)
(br 103
(pk 7 24 0x1bcdebd20badeeb3d1a2aff0518ebc083f39ed15ab29f075f0f6651d89c79abd82b3af84f46db1da3d1fc455058faf5be96397156cda6bf9058beecfd992f5754e5e9563f7faeebc5e274a5a83f9f2f89c2598d779d5f1e2fdf9cb4feb86ff8e8dcb5797f66790593fae87c4e0a6fd2b2e3acbe8138f7e5aeba8a3d8faecd7412ae7c5e55d78c9452647938d12c4b0551cfb1)
(pk 9 33 0x63cec6877f82b572e6eccbd931355adf929a5fd83983938f2d7251488b521b64dab9e4cbb4a68315316bf83fc1ddcbb7f542c9a519b965fd0e65c815dbff8c1bde4b6eaeb1022563ee5537d796a52cb1550ede1a32ff204cb8f3b2fa7c1a95256a9263b067b261f8774edf964d3f5eb3a52ba990f61ed7ee46fd8dab9cc4adf907090d17ebd78e5e3f1f39ea650bf3e1a396376c3da4cde51b91cb73afa5d62a57d931dfb837f9e172aa20a12d30a3edb0aecb0f3cb2b0ee945772d6a9f408de32cbfd7aa8ad89da2fee0b09d7d64dbc87f5e79f48ca15ea8f5b53d8349717c94563df183f052f15b3b05bf98fc5e62ff1ed546960ea1a2f7ea45fce94a56c9337895ba9d9ce5653c78a7d452957abbd17152e5eec459748f2357aab4768aa3d55966fbdc1f38ccb31b7d43310556b7eba8f1aaceabd67b978ceac520954bf756ff31b6685f3ac9a1c65cb05271037de7c2b8b06bdc6614a572d3ecb06abd8b5d77b7)))
(br 137
(pk 9 24 0x55d9dc7f5b67df71097d7aa33dee45dd5885ea8b0356bfde6ef3797c6a86a39fffe3516d92c426f37eff4b0a3edf1c94a72542e578c5edb5f12afe28d2d8982204b356ccf178d3eae8bd4f5a37f3e955abeb6f0705f764aef7d5398b6d1fc9c9f25310a744b1892ce884930e8169f9c95fa25a235a2c0d961d27166790b2761626d6a957f172c76676059ab51926a7e73b1e6d8c727eed74bbbd137609aaf6d4bda77d17c970f9d192d48f4abf982c4ecfbae62a10bb22f60af5437792c3f59d1e3b51ae416a8fa34b396a5ae0e77fcfbe61d6f15d1e25c109b7a052117a6d5572dbd713e1a14c62724d54d68597ddea341031d35af65b605b3ae8bc64c6aa39e561676689ce257afffa5628ceefe178f8bd4e276da6ccb5f2b651b7896bf84e2f6fc0e6d8e8d1917d29cf0f8e7ab2b1dbeaa86546aa124a53857f536aaad859f554745eb332e4b5cb7fd903f25a2a327766d7e9)
(br 133
(br 157
(pk 7 27 0x32c341dab7d4edb6cd44f36f8d97ec26ab3650fe9a5f18fcdb36fd76bc196da1d538d263645ba924d46a28aaedb6d9b7887d3f5fae5d9754f5e1453b71573ea2e743ea747f6ddb7ee1960cc85972cdf5656739d866037ba55ae2b0cc0f8ed893fd28f)
(br 112
(pk 7 20 0x1df3fd87c5ea583a1d46e59f4a5890b7ed839962f292b1298aa8aeb469a17665f0aa34b7fa1f8ae7d4b9f37d3e91518bc6d7fa9c6576d4ff39cbea5cb5189d0e32b531e32d7ac43dda08069b3fcea8f9c653eeb7d2fe5f32c95b22c98fcfb13ff469bc572597c5f5a9d53ae949b263151f6d45ea305ff52336e58edb3e91d64e65bcc969b4555a9f1053635760633)
(pk 9 31 0x22ced56f509bcdbf27f6d83badc6122724dae0d97edb6af36783fde751b1365dab520b5ddee99f06694198d2beeb577989c96b38eea8b72517859fa49bf6a24a3541d5e9f6da2a8593f460367c141b5ea7759dfb64ac5fbab525f0a45bd7d56ba8c1419364f8f2a61c19937b6256cacf1edb876fa19fb8af4dbe929973ec570a2731b8c25b674eee58c8762dc4a211b23d8f264e6329af3f69ba1cc6912dcea36707064176d515c40b073a4ded826646f90baf6cbb457158a7961f92f6673928512dc6d9b104ad544ad9962b1087ed9fb8bee73dca48af38cfec0b762ff19ee42578b66d9d02b1ab0e6976e2046ced92e3c0d2cc06879bbb6bc59c68198fb902412ad495e965d9b305d75dba69dd6a877b8cf195f1e3debc826d9dd7076bd1e778b367b751cf8a47633ff)))
(br 125
(pk 8 33 0x16721c1f8aec5be20b6f8b52dd47b7a93fdedb13a6e7787e6f25884bfa6d6aff79b7ccb3b9daac52e7b5259ee8579b937ad7586f3b2595a2b2a29416ddee4387babf41f8ae3ab1f6ddee277dbb26c19b66fa86bb563c2b64f9deeccb6b09c1b6e8f1aceddfc75192fe2b7b8d6c6e403fe6092552b58f22b10b6ef747be9788b15edbbc176fdeaeb1dbdd2ac113ae8bd72066a378ec6da5554faad364add86fab4583a6ed6df851ddca9387e552f26fdedd5d6356dd1ef7e9)
(pk 9 32 0x3b0b732cacaa13af2fa83ca8ce19f040bbf3eaac26d362559a7f61c0d95270ab56ebc5e63720cbab5632b04a5dd74612caa8cbeb90d60baf6c3b07ec7c42d5dea33b6d722b5797f2e77f57c6459572ad674edc1dd5195e6e72f80a56c693b24d431a69a210986b07fa5787f5192a3b2725456c1d46f33384b561fed8c1313eadcef7c36662765a546db454bfdb720fc4e5afde91881dfedd35694bc1fefc9532e52e4992d1627310fdd67b2e421ffdb847faf1386926e7126670997dd3da2b77ac1ca5c7b188fde676ef813afff18fd51b592a2f6fdf78ece719889d467dff74b7e3ca2a74df15497963da2a9b1cd6efb2a129f3e855070ec798712d78e77d3b6272d7c74dcedc87eb396e33aa36f1977fa51ed723223e498be77d5e769adca73c819afffd998558374b97fafe40873955cb7c756c4ab98b0956e42b44d995797be9b39c947d9bf366a84bbc7537d78b74592bd65474d31f8794990fbf6a108be21b9dd58f9821f81fc3f37bfebc811a305dc27af12c3b4db32fe6c9027615ffe97ac872ca7c1588d9938f7460d489bff5781ad5e66f7d17ddd0e2147f36cc632bf68aa1c4b8f63b32ee4e3499b71daacadd26deba8e6ebb)))))
(br 151
(pk 8 26 0x2167b5c856fccadc6af2a9db4d07f3ed0c7b0cd494b86ffd0997d4b7aeae419dc619bcd4944332f196b950cb15a9db9ba97f08335cbe8fc33761bf2bf7b21d97fdc522922bfbfa352a8acaf859bd5b44526f1a5e95c65eec4b82b912a8da94b97a529160edf85b1a4b21fa17ba8b2330afdcab845075ed5bdc0755739bd0b5f17d57b72f43bdef9b076fcde2b8d2272ae15cad4afdb866f72fe196bea1775e951fdeeb26fdb756cc562ffea771715f176d9acbfae738df954a0cea68aedabbdc3f6bae9d)
(br 116
(pk 7 23 0x56ae9665d53442f361a44ab9d205de0d052577887dc0bce55016760166433d9036476cb51902f65b6c42d7c576dd474e6e7667ab5de591a25dbe40828848e0c1a21538cb145fc5d74816d98dc8816d97e45d6a966f315c81edc1a57887fdb26b)
(br 84
(pk 0 0 0x0)
(br 52
(pk 0 0 0x0)
(br 191
(pk 8 30 0xb9156bf8c461b132efb0ccafaea94c99e3eec980f1f2bf7f54632125851f3b084ca470b3a695e3174d71b82d5d46506760fedf32e198bff9b2c3265eeaec834f632c953782b155fadb6dd4832d4b1256f209d7ac9bcdea3db6d85bf0d719bc0dad5a4a81b9dd96daa906ec4aa910a164b6d9d154edb21bcb50a29859972a61b644d17b751e75ebd738f2b960e6c82a1619990ef8d765631f7)
(pk 9 29 0x1dcbd581b15fedb2ddabb7e4771b6ea4d6e72e4b906910fd4528fb6e6b3b25760ad45ac2c419865e2d435355bcc99eee5c7d994afe3258ed0fd48caef60ee310b2c0ce6faa7dc387ede4652722d551c62ef60ee732c426ffa7dff17fdd5ea316557213b119479d5e737d6e19917f41b7ec276290972ac515613a1a2ad857f556c833ad07b00a8ecfb1ec7963efd99b917f6f189e75e34fd3eed956349679d539e1619e3375c1d4b6e56313b373ee3b26219996db0b8d56ec623787e1b4df8b3f6bc0fa47ccab05b3a921f7c1a9dfb8c6ec2bdbb08e83780b0457ca9b3e732f86c1c6922a145fce8cbc27db6e66f462963bcac68145b99b508b33b7d5087621a775a7d0afe70ac527695616231dab1f6fe19917f3caab1c03aa8bfa5d5eadd5be23e6fe3c9939e9fc1a03c619550af150b26414331ed672cdc7561ab55d86d99af5db4d0d73a9d289708941f6fbdc77f637928948e645edf6de1717))))))))))
(br 145
(br 164
(br 127
(pk 9 29 0x1a624b52edf257edffc55dbde6439598ea18ab908ecb7768ece62154d6dbbd3f0ee721e474c5f198ae2450e77d4e739c6616c696fcdedb2f9be74764a36897bc6b67eb9a612091980a5437c3867846356613b84d15197607a866f1d6ce7f6920ae5bf17e79fd5d885ff5e37d68661f8ae147ca0aadb76109f739d6a4a775b55a03f839c679be9f6ccfc7d67a30d3ed7b081dcafe75e63b792beb4d34a7d73ab1cf5e6f25bd50ebc7a19b7198743355be851fbfa6f9dd70ae6f054ab33d432fbdcfaafab2b0666f31054397dee9561251338c257efecacbf8e8d9ca852584929967dc20d079effe7daf3b923e8f6dbd77face31fbb6e7d3504d17797ce70a09c295519ef567982b6eab15d7dd06a42c2dda9458e3debd5b18fbcd58abf7ba57b2e3daec241daf0aa30cfacc7c695d0cc55caa542c24de57cde5bf6971aeb177f41e3d52fb9b765cab6fcbf1a756defa3da45e61259aeebc6976f2531aed4cf03e733b481e1983f95e2d95b74ad57fb9759787e9)
(br 113
(pk 8 26 0x4b01607fb937ad4ec92e6c14763123be88e71958419bfff3c6586215b32b6631a61f3b0edcf07596ff7d3b928c51dccafab12ee46893fe3b5c87756a1a8ea69564b1cba1f1968e73db2ad476008927f66c4930b250addc68e7ae42519ed997f3b92eda8f4c473eedc7f0ed724751f99ea337480cd5a2fd5f4ad6ac3335ad5fb27be49613f6898c8235036fc757262497ec26413b83f819adbf0d2583dfe7a9d82e1047063baf178adbca6c25f2ad20ba4dedfbeacf1dd70bc4fa5cd835dc9e4d892f81b09d274fda7e1f105f648ad47a9a748ed19dee623803d2929412145f494d98c6a1f904ee3d8ce4b6fc56a37d8fe3a4ed463a8546ff8cc6f9614d87f3ff5c9bab71c01faf5d6273c0f31cee5f2542c6ae9eb)
(br 155
(pk 7 34 0x1f623ae0b39e6b5abb4ab9c173edb2f9bc7b23bfcb585c38971a9fe764ec6aa33789609dd7a027b325c731800b19538fde18c39bdfe71ee90b31f892471de214eea335a553c8738eab21ffc9f0a764ae6b9b13f7cab2fc8712f337bc4873a9bc20d61788ccec9c7d7)
(br 116
(pk 6 25 0x3fc74bf2542ce7826ee2fd571dcf663765de5f7abe4e6e971cd9359160f3f633438e3ed833dbacf)
(br 106
(pk 9 29 0xc47d84e55beaf2ed8829b307c4b83c6a34945b201014bd67c2f36f84bddb26df985bd3600b2b0ec201366c9b9dd2ba9b7cfd3ccdebf9e27ec1e6f49b9037c5765fc150e05f31ab7e6f3bc2c0a620c9505238660cee58207d36f3358d474b9ea2f3c95ab056fd5e1af32f1adbc0d29741ff8aecd6028d69574bcb9df8d7f2efe3aacf42dbe255adead9238cc0786ba235a51283cb2c15eae978d2df80f85ad46b6726df40fae419e11acc607a6cbd8818d6b903e71cabe9dc6b2c87256ece82881e5e6c85e07fd378cc340a74594dafc27932cdce87c560cfacc20c6a2439ae5845707e33078975eb5066e78d56d569b24abec0ffcaf0d3e95bc5d6bd7792b7cc4af87dbf3c5ad3c7317acee932e73cd9031d0b69b1a893f5d673cb334bc3825e97872cd89233616dbf1973a57831a78a792b740a240a56cbae694332fe85936355d39ffe3e854d8ceff0cd22e9609b23ac73f60ac12781866d94bfa1612df9b2af6fec8023a768530b98752c0a929e23bb475ac6f1dab165dc6f3e9d779afa5c7)
(pk 8 26 0x60f01f56f979ab46b6c91cdf9d0d01e579dec8153e0544baf50b239b21271c75de012f2cee927bb807d7c3ae8ee8795958709251aa1659842eedfb0702b8ee63ee8d6a1cce396424c7ec81f5671c8707aeb8da64a1285804ef443b6aa3e925463d5a1603e1546b5df042a3bb719bd677992c24bfc22ec8541ffe0d71831cda6ec92b1fd848e5f9cf37bcc0ebcc3f24a9d971c960ac3364dbb2a34f37c0bcda55b3f4095b3b593c34ee61fae64affa6d726f92331dc0a0feb))))))
(br 172
(pk 9 29 0x5d57859ae91f94d3b1ee40f5bb22f4a55c783b2cf651735bdc5bf493197b28d21c2d3ac2a9de6766fbadb78b81d8d4a054c6fd81abcd756559af07253b7d016c7c82593eb2d6d02a637ec5ab33ad7f2acac1fbccde6b16c7da8763af76dcde6b4b08ac3b0739e2d2cc82fa3475fc83e3973590e6b8fc3068af378d454d6fbee573dc7bd58ec14266feb765b335a3df497540feeccf88bd9c2392e2e07d86f977bac3383876dcb53a2bbb2369ad1fae1cfac823a9e2cff4f92586c5cc739905b281f0fcd6379dbdc9e331a61793d4e4ae6350e0b9cec72092cd38b8ecec9cc571d476e713c1f2714570e49d901c63fb2268f68bfaf3379a7ee03fc4558d3c833bb2aebc0ce3de2639654417379ad5e573edd6dc749e03facbf6ca0df923b5f6cd35a8b4c715bf6e71a98dbf4fa3dde3d8535f47545dc70665798e41ab95)
(pk 9 33 0x749c70970078e819e5e61a6345f7d2b3ee33ad1af51eaf01ce777705bda4c73e5937947b35a802e7fcfa2d317ce7aaf72ca45daf128acc3cbb98de7b4d2a03b66effd9469c45fe89731b6e6b7b8e81a55a68f870779cc6a76dc35f51eaf45b6dbe955501d0e966f86aed8b946e3af5a6a723e0df7b0b7edee8f5a98c93779ac6724ef24da9d88bf393c0f6fae8b54e45f4df2b5239a425d6bd60fbbe3af745c778773cf9040d9f8f77c921ebcc6ba2d53857a65f8d24775946eb6f8d36af98a815c3cf9c747bad745a470d2c11e51e71d4e03d17ce19a671d7af10a169cc1995674de49558d3f4af870ed45151d6c6d1697e477cbb97aeb0b17608193c1bd90ba1991d0e378d5ee9554554583ee06bb2777b8ce4f933e06bd659aae8a86645e7c14d6064fb52ae3c7979217f4ab4ef4747a2ae3a53dc33d945abad24568595f3edbbe4762edbd7)))
(br 133
(br 158
(br 137
(pk 7 20 0x3a7a4671d8d2af070eea875f30efe4559d3d95b2adbdb7478353bbe43f4dbbc5e7614193b5a5defc3b47a79ef6d0eebab5aa8a9d295245b8976cde59ab36c5e596fcdb33be4e4739d495ee8abe5b32cd07164ec4dda92a793e2cce4bf37b7e1fad536c4e913fceed31b66db774b568944b4db17cad5ee8a85fa09c642966ab06a3)
(br 112
(pk 8 27 0x1e63247164378e67566ecbb1f9d3e64df5bcba9cf32717d4d5865c622495539e65c65baada58fab418eb56a2ad964a9c96f3099cf089cd0ee920ab60e6a4c40598e117e3b65192cb7ab5b332c35761de9208ad83c4a724b3b3ac353c1a3cbdaf49654e08a4a5989e65daae49bce4ab50d463f22ab30af0703164eca473b7ba66feb9cb325798daed2b6eb5387e2f15d673b9431c87ec55d379e7a9dd7e6a5be34ba6d4905f7bc319173928c69ed48fed98697f2524cf6939067992a6c661cb9d3664ec9e73989bdbe397d0797d154f85)
(br 162
(br 87
(pk 8 19 0x7bcdb5c760cc6266e8c49ce605598c77c3af58c5281785a8ba4976a9e07ae470547b7501c0fb65455b6637596bf5dc0ad3ddce6df31a3c74a704773a567da02990420e7d44944ef305617e949f7a4c65f6a5f25730a2fcb33e379581f6187655ddd6d09c571e0eb7b181e478cc2f85db32aad52a7c27e30cc1877b5fa6150f2b227d3dc63b75a8d530a9c876ab97cde718ecbe9f2906ad91e273b81a4cd94331e59b577597cab814e4d94ed44de49e0e4fad42d95739e02ec5648f73109dc3b9fc4a393c91f6d454b5eb34c79c3514787)
(pk 8 29 0x1491e55ddbf41099598f6b692ce0f2d77e5f165bc8fdb91e1fc595d3ecf9dc0f8db36193b41e528f270b53b0a5910a6cbe8f6dc97d627ebc7ba55e65ca5cad81f251b5beed6aeb3936def33a52d825f21d3eed52eb3a5c64b6097dd64bee3783b9b5a6966bd76efe59cf97c193fae7d0780f1bd49d9d2e34797c94e60723c0c969b38d889fa307f5d80eb38edd64b512b2fb5daba3d527cb682e7d41870ccee7dbb13977bf17bcc32b300fd65f15ff473ee16537f459393eaccbec10cfa46219edc47d727deeed01cb33b926aa525f75b5c1fb679bac5ac590e76208edbceb5f1078d7e05271bf16a4ed03ba449a39d))
(br 195
(pk 0 0 0x0)
(br 172
(br 87
(pk 9 25 0x932beac2f2918d375ed779990995456c530ed732f30621e3c1f0cc94d8ce15e1b66494aebab25b5db281f77bcc9fee35fdd1c55a7d67339d34d12ce81e4e26cb2f329fd91d8692b3a3c0f2bc4fcdafeac19ceaac9d0425ab667bbf8534bf14da80e03ca7071591cec5938709aaa3c4f2b2089d6703dbc1df5efc9b5d54d4f8e55e6b876d74daac39f73a8203fd62cf64dcc3f09c79a5a0b07254f2ce9308fee5679e266f26c3a760c017ee0f0ec9b4b57aac82a4289b413cd3ca4666d84c96b382cab60659ad4c6ad2ae0f9d9ee1f9ec87e3250965606b2783978e60f564b923eea83b87c9be3569b783876b31c60fafd15409562cf5638a1f318153cb307fe71e318ecadb6d1e47b6cac9c60e8159c69efc7943b26b52ee6c9f598c672526df982818cc3b15b2b59c729f20819cf7baaa3fd)
(pk 8 24 0x63ca987075e8f23fb407e62b7d6d7149d867bb26d642956d3c962925b52c98f60f8af4f41027530e8f6b92dd641599761f81bcc8b0acbff35256acc9621e3d376a4df78569e53aad6a5977904bf031066f0726c9fe95607f0e65c1bbcab413eed96a9e39acd6779badae253b1052fdc75d58edf5de0f0effaf78771ace06d71da39d6ad1d81ededf8059cf0fb6d1fbb4b6f9bda5676ae65c56ab6f3ab26d6bee4bfdbbcfadeeb3ad22632d67c1e4927e3c0f7bbaf667d55c8f1941a3))
(pk 6 20 0x2cee901c3b0495d26f731a5c4b370ffdb69f77e43a914ba4879b5f90e4bd643a7c1e39f69bf7597e07ed44b74f74b0664d38653fae1bdd757de134fa7947))))))
(br 162
(br 160
(pk 9 29 0xa70a7ab5e87b556955b28a9e4c22b43f688ada8e21481d15df05b1e6ec870a4398d4eed5aa50f3b336fb28730652956dc337b8e9e7ecad9d1308187954d5396b86bc2651e32d704188fb0714f5e9e4a208d37d51d2d58927655b4332bfdd2a31db991480b4ee3378b7c25929cb5bec50d06a1a54330645a6faf62b046ac7d16db2cd2a1a5f3bbb4336cdc8743bc653b6494262f068cb6c82ce33a538cb65e606836f91c82d76f3b52d24a38ed441755bef3935e09b8caf14d6cc75da2bb6c96cb8d9190a31190278c42ab9282a4fb81bbe0a8715cc2a8705c5e2b9898e3232b6c265a73c7c1d6cedcdf1c76b5ef327b1f179de2c4b723dc68cf5cb56298c5a871ed84ad87e6f32c6d7b8691d722ee8ea988ae5295078e6aa4961a51f05090fd6adb885850b288f2a302a130485744fb11f43f26a8c325b776a8da447f0717fd9a3f929a43bb4c6b54b5e5130c91a5a929a25e4a7f3c5aed1b344930edd78c256ca0497f4f7158cad5c2d9f6477186ab4c25f65cde216da540f258e92b66d95ae352d76e199cc19abc0fb9e9)
(br 164
(pk 8 28 0x5f9e75c029b7596e6b8c88ec49f9b255d9d037ab7c3f2b6f703e2115adafaf36f1910b0743eaf259bb43f3e95b7c0fbdce304edaf7075e2f81a388e945a91c65f4b4421695a2cf5658b552ed7d2535ee65ab6273b8708e17438b4b314db7ac5985a59092f8792f8078e1dee07d6d38ec127e6ddab5379c60fe93e8ec6612a386773a643ff8170421a252d3b871a85a65a7f5cd7ed0b7ac2dc046aedb52d5c7129eab75c9574fca85178e4109f6c4274a56d21fe916cb3acd9e326cac87e92d7fcfff73e8cd7207b7087e94db7d741482ed5afd25bdd72eb38e07465cd1)
(br 172
(br 155
(pk 7 20 0x1d9243ae31d8adfd24d846a54321a1de9a56d4e307c38764fc901c566f7d6dd4e955a853e9bc140f915ed52049cba55570737b8c5a7671b2ca519e73d154f80e8e6ae1953fb9c73984cd924ad90f3632038ca7aa3849cf21f8c8bdbb0c786dcfbd44f8f59d2a6f1aa7296ae06dd83cbb79da8a4ec615599b1996a527d8f4d9c7a3)
(pk 9 27 0x6de1b4c4bbab22cc546a43f580e1730cc603a38c7bf0e5c36efd296315c6ab56bbad72a6792dac8cc1e4c67b6af593035aa2ade31c6786985ccbadaf8261a482eb951b9853d7da34d7565da8ab7dee078b605e358207768d58a4b673cb7495c8ae8a805868731acc31cba804c575daa6c2d890070e038b28e1700ec629a309fdc337683e51bd1f35e3d19e12b903cd7199685a07c0716a0759533c96d75d61419ba2d2ae63454e7bb414023579e79eedeb6284ecc592d51e00a932f3c05e6c71e9a9c6aa0efc7768b4bfdb62804740e5076d8674c05cc80d7936e788e19eb8e7e09a62496c167c00edc19a1d4e0d1ab9e996a1401c2804ae43e08b40a79e0cc0f267c6f054fa3887d32ae2f62a9db70cdd7ae05b94a21c1cbf1e9bd4ec0c94472d4f98c074a8370825866cc2fa96ce603c314990ae3cd39232c878f031cc932acfcda483f49f3c32b3004d45f85d714969575d18c2b8412f35d9d8d45ea77b9761681de64b2b626ad5670ad4864ec96fe86bae09eb03198ad96a5233379857eeb05b5981b5f6f6d))
(br 176
(pk 9 41 0x1aad80fead4fb7bb7e01f4564b66618f273e1cd95d608bc023662faf3cb6fccf3874903eaea65c0f60e59b7ce3815a7179709fa3f568cb859fadfb65837624cffbd1a7f21c772fcf20cf67442754a20b3afb527868bd3f84ea9696b36556cc8f2deb0795da1ddc82367ea2d5e06de248a3b587178792719f75aeb669feabd48f91e23eab65b359c420693248db499f00a1cf22d4788ff184ff1b05e5c5bb34dca95fb706603ab721b3a30c754b587518afd69a540f4db057219926dbf48199e477a2c300bfcb49d8e8790bc7903a6d7225e51e01366b711fc2125dc9c523321f6e43e982feef0a4cbbb909f3e022fd725a1dc1f0cdb20e8ecb792c15394ffa50185e5bb7c572cb0d44023f1dae838dc9042f03916c71d01c3972a4f31a9510eeebad2ea731cb2015c82e4149857eb4d851a6340d3786754cb38e8b6d84fbba1c82ff9754f0d94e2772436649bc3365cdb5f84c1dc94fa3d369fc2614f7e96dc490aba02d3fb6ee311b4ba5823cad44bc9d23ee43a0fd7056a2db9c74ab7f6a8b6d9fe4fc9615101b0a3f4cd73a270ef48d06b79d2330871593eb6d5060dd360e8b6febdd66f0cd1e4f1fae765)
(br 192
(pk 9 27 0x15abcae6d553f84b0daa8c4d95b1cf26a2d35070e8f884b7056345f0d2930d535e7f8f0ebe90838cdc3804b502d2a1dcbe5527515d77f2d63ce3a566c8e2d35c66598bf14abdf475645a06f7195ea499e0fd4e53b731566a30e4381fcd9c2db9af5574b300ed71991c5af9f3f8c207239662d53b14bc6fe71e8c6580f44aa71e3f8c73d6a355101fb4aa43da8d40723b0546a3153c80c37e1cdad5446fdbb08763c0665c9c33d944fffec52580b1e4dfb31dad3734a147360cb30d455b34ab65610cce6a24b722bdcc811081e71a0a3c7435cbe07e33981737f87033d2d9e4d7a9a30bba1f6e0d4de99b7155dc9d2833d99756a0cd2deca479280e15ccda4e0a2b9ad9c77b965c1625da5d0fbda479031cddcb3056e76d09251a80f150e3066fef1ddb5487a9a078be039d6d9db1e5d0a45529c72a7bedc256cb756d96e129b5a92d54d976f84e3ff8873cb660b46250d98abb8d9ff00f5a51a5833731dc955a8a9e477e32d66c39d58721f4c2b6c26f8a8f2b571edc74afd968c914692b557512e1f29fda4a30b8d5abd56d915038e3a536c6896ce0ee4b5574356705c07fa47af146a91d25c6a34db0b5759fdcf75f09c6643eccc24b2ad94873ad7e9)
(pk 8 27 0x292603b7c8eeb0933d7edb807d3769d6d30a699dddb0e05fa054711c3fc531da85a83c68cc92ed34ed5fe555f179e614b5db81a91f43bf5a92d7dc740bdb24bf0091cae1cd743f0320b4555a035dff51533d5e48fa72ef7c0b439206dd769ff6a43eee95eb308091db243b0ad704732928f694cf63b943c3dd556dc38daa54e3b1f57905cc67715c795072dcbae6db7d60b154ea22f5c968f73b4aabc8e5107a3c74b5877de9))))))
(br 96
(pk 0 0 0x0)
(br 164
(br 137
(pk 8 27 0x10bcc2b57328842641b3b1f6d97c963117b05ce8b5d2fcdbbc0adeb680fefdea07676df27a6fd2d2f579850fcfbd25f60edb2cdbf921dbcd368ea183b038d9c0ff8f8cf565b485eff5bf03fa4acc9695e3013c910855b517f45bb78023b598caf560e5935f9f78d67ad11c473b2fb6d83905e6e3f93e5d2699977b7e412ae0a7992c87d56b75a98cc756c93a10f8512e6c23e9f481c74db756749bf9b2cc16880a38c9fa56190f3fa7615deb698e059b0bd3756c106014969b31fe9db147b4f0c4ebe582db748953f5c92ba470c675053607c64944a42f955adbfea3)
(br 157
(pk 8 30 0x3cd2b8dae10f9b2d462b1b356911b234f8d96f268fe31c26bf35de69147f5b4aec57671a6ebb057cf3c7c1a875e18e2f63e65762751efc9657a39c6de06b7c7baf6ae5592a7c56e4a441b1f109bc8ea4332483c1981fd23640f95056d4995dc59e7f20513bc4b48cb85865e2920f63e4a217985fd792885f5b13bcc6a544b8ac6502aacbc6c9bfaf1f83f310513bcca51cafbb09cdfa9198a5bc7ec975e19bbfdc7b89ebfa4d37bbe5166fc13b15b292facea201db2bca4266f365ae07b7)
(br 112
(pk 8 26 0x5074b2caac64958bf402bfb25a903dbeed366b2ef73ad4fadd426631091c78e1d52b05b2b161c4bd276439dfd27dab738281edec1cbe55cf8293b6fc3b04c5b674a520b072fa7c0ce82ea03a205912084df8e4b6df60e5f4fcd86f74fec0f1d536ef6cbc67385bc6ab9229e019959db292de6193a529b00cf3eeac3bc6e6f3db2a3f8152cab6f32f3cb23f959c64e559ec4bd98827df980f199565f07761030f819265f60e2b297f8666c898823efe866f31b53c5b814a27548fedb31bc6606d94061982aeac8e38cfe73b0c92a6d6af32b6ba4b0cfa6480a0f10face7d81f1e5cbbbfa2d259b24127d180f865286673cb22d14b784c9ea32aee3eb)
(pk 9 28 0x813a0bee0cf2fc82bc71956937f40ab518f5c649ed949315e0e72f6c7db538d1cec49828ae44653f6fa6359d2d95efad71d898c655dbc55cbbd3d98cb091d8664f5e3bcc1311c2eb92eb226bb78cbd95b3204eb4995e65f529a69818cee30da23e982eb8662b0ef5b663216e8cf6cc2a45826f1942426633bb26238faaf8775964d1cafd98b4d94ec6cced0275d9ff619b97440cfecacf50a051321cec5bb1b6c6f19c9055f0720f1ace9219bcd5abb1d8ce2ae1456d996bd61da4abc1456ad8768e15a4eac55c1777f12e355d7689deefda6cea2aeb306682870984c915bef7a804d3916ca4b067ae0a6bb8d1e7c7cd781e196b9d2904a09aedf39e4b64a272900a8d46ce3dd769b02c4b82ed5c95c6338e6644eab5b4333643f299209292393daead89baf133e4f916bc7ee0613d71ce6ca276ab3c428954426db2aef9b392ff7ee43ee64a327befced7aadc617945b6dabe0e07c17138acadab4195bad4172bece0c3f5b4332eb64ed0795ea43a3ed053ce31338d0e368ac3f51204ee48bb35fdc4159850fc0dc6e5ada2cd25ce0a9b0e6c7537f63249191dd102956d74da084c5a333ed9b11bfee9))))
(br 112
(pk 5 22 0x1545fd23970e223e25c75fe4f37f656cdce01398e6d98ae3f5c8560ce94a0a5262c1)
(br 151
(pk 5 11 0x1646fdae11ccbb27b93ed69f7ccfaded72bdf76e13fbe163ead19c5a596fcde331d)
(br 99
(pk 6 21 0x1570c24792be886879736cc150b2532e72040a89725be47ed4b0d0e8b02a1a0fead16828660ced49663be30dae97092a77d876c92d9)
(br 116
(pk 7 29 0x670cc64718daa16d9a2a4a2125b37f12eb39cd3f9dc5e34c1fd4078fa48a7d5fe4ab16db364f971bdc82b397f32e7d88496198bf38c24e9865da0fc8d00c688648340d88d9471042f834917c4c63ef8bfee71e0b6c4bbf1b25717e96632bafcd79c767aa57864ec5ff809a497ead797e63725c850f93ad5c424b2ca484de6624137ededc0f)
(pk 9 32 0x365226ff55c6d9544c6d2e5979ace16bfba239702ac5fe85859ab4ed9945ff86bb25af568841820dcebc6829c2496a8b5c6d981f15b654586ffd7965b20a64496ca8a924d910bf6736cdced2ec12923ff83639b298b7984660bd8fb852c44ba9c3339a0832d93107944d90cc82f7db8c54e2cb64a4e9b28e7ff15d54b09ed95b4b5a72cc4e45583bfdb32515d6d6eaa7c28b03c74de0adbfc8929e624907bdc75f3b609346e33c53c4f1a16cb28709b6e55065faf5253fb946960ab50ccde2fd5a2b83c7453990cf098ef832ad9da948e5f071d398e6463a9c4ae66fc32effe6bb6fc909cd58387bc354a7623ed7ebc0f83248d0c2a5125a7af172ebb0639b0d560a15aab0993bb1c7889cc6916976ca65658fb6d16398d165826363edb0d1aa2cee0f966ed6c976c303e4ad9a2db61adf5b5cf069491d76de357732bd8e73df20f22a596f92ada625a4b01e330bebbaa1fbaac37381f5b4942df960e7c8531af6cda5cc9246b6dbcb0fb86f5233b7b9)))))))))
(br 143
(br 125
(br 152
(pk 7 23 0x1d98f8e4ec197b9634bfcb556c942fd760827722edae1cd73d8114f8f35c879b1a0bcef7e09738d207e6034d83cde16b0eff8b1a4957a439798de607fd2e50ed72d6f825884e5cef932cec39df7f9578d869f1a47b2fe8ab652f92a9)
(pk 9 29 0xe45c97872223c98d757ac14aa9c076cae70e4d22d3b03b92953a2a5cf3b65318776a2b072770b35ef586ba1adb551e65e52d751b6d1511325cb5cbed95ce52f3e34f9729403c0ceca4482c92aa4b9bb396b9d9cede26ab5b6aae31697c0f1edf4953e1b0e03ff14aa945adf4b914faf54448bf314fae6adb39784be954f145ce4af18b74aa8c3b390e56419760fdcab4e5e3e2e40fb5bcc7b31d3c3955526f2ed440fae84a659c8da354f619bf084fc2aaa18f7f429aa26ab426fa6f0789e2783d72ecbbb99f0bcf325177853e56d64cd6fa0d3d8f8bd4bb672cf640a8cde71a90152a4c53ba94554b2c1c0737cabd4c26f0d6ae063b0793e3c9584fa3151721a2b37836deb88c912b540f13c19bdea17af8fb24e463a54931582ebae72c8f2ff439bc075ab5d54ee6c0468b655d9d81e5f096ddb6064ae36b86a7c5a26ab5f585546aa701d364a83bb95d3180444cef82a97fddb1586b08a495154f13fd4a26a9b24cbed705cc63b8f))
(br 119
(pk 8 34 0x156fb25d65fa1f3b91d64cfabfa8cc7454817191676f2d156aefadf2fe5a4c6471931ce9432976f4d8882e872ec698546ab72cee2f379c863d7ca8bf72d4832bd6d889ad80b7edf2639650e2d09864e6e48a8bebb56771e48ea3298f0e817dda50d1175a1c262d4aae4a526088bcec2172ade563972afa3be705e87f96774791cdfae4388ed72db0e349aeafe5b09dc771fdd94ae546b885784c355d444a35c45776178ed0fa2c7e76b1dce36817889dcb25c4577636dd05c5c61d2a19df23ee5d653544586909cb3c9b9da6902fa5fc936aedf86aecece5b0afc5c57282cb9f907e143bad176e5e13a5ca39f42356611d08cd8b93b2b1cb3baeeb5183)
(br 161
(pk 7 19 0x6311092cd44ee733901d41c4d099257a5add3ba838299047b54608eda3d0e1d85a1c84e954405fb43dab0c191abb92b0e73924aa1d866594bfc2dab46559b0442a78369c82375ffbee7)
(br 109
(br 152
(pk 8 22 0xa6d4da117f9ceae08e29777435bd79d781735ebc638ec736a0c35897ffb91ff5e94618362b9d2234905f881c89064ed3073fe025a8a707aec5252f16a73ffb4d22d71cacaf495766f619b05a3d928bd2d1b40d8fa9f969bd72d7c45e17baf6a4a2f258e4814f96ec222b913b4d7c5fc5ae5b0d3ed9b14beaa1125a21d807ebcc5d72f66de649b0f9cd9709288b9b37b0b16a8f657b1dea73af95e5b0e5abfd0f2a7d39f5d763b8f2bc55878fa3)
(br 160
(br 116
(pk 7 25 0x39c0c3daec5a4644435c345d79ceaad609859af56d1603bbff3797712846bc6b050f81f1a4ee6f2d2f935a2c656caa1a1db6edad2bd166b56a9f1f0197811af17a9dce7456c062d1d19dfb25be54363e17439ffdbf406b92b6f52ae8b138d69dbf455f9c7757)
(pk 9 27 0x3650ad9c8057aa75a9b2ff8d40d8b725183d92ffa2c5e0c3ddd17f91194c1cadb8d2a34a8d9603d5c4b828765261d512e32c56cdf574d6ca32b6c7d8f634db608f71657b5b1f69728dd0adce95a7b91877232b6c945aa56bea80e25c693786f994e3f1b7febaa356b1f71b4b8e829dc5f7664320dbcf550e24b2617f4ad9441776a3af2045184c15864a1a8b0fdc636993b8d469aa1c9dc202e4bfe2f78af43f5dbb43b87378286debe882e130fdda95c3f4192d4790ec4d159360e6f11f79e13054ad5254de9481768d444beb2ed78b04171596eb6972f11158582e7748da990921652e655c30af6622e161205587b29b6a28544b9155a4733517276c35555c416d981c1dc2c4b8e95776b0cc3aa12356cbfe157af216a3ffce550bb153d996e732772aed989738ce4659528b0d7c0373ad4beff7db6e6ce8974e75a352e5ddda94594541383c2c1c1e78cabbb407454695b15865bc5f6b05291d8dbda9e294e36160ebb2b65fc1596454de563222acb25a2457b44bff5e77f0b75f55d860af122a077f8ef665aca88894ed5525a23d8642e5105d0e567f9d87e76f39541a57ec9))
(pk 8 25 0xff0ef24619229579e6a8ef748fe32dcbd5fa223e490a0bcff9347666cc2e7fa5094281f50d1e368f24f85d47e784a176ccdea74fe0aba6a2bc179f0cffb6c071679ebd0950de2ed4bae2bf66ff3fd2ca894045e9dd2b3eff05519b35db33b21f2e5760c3b0301d78d5753e47e3a036b0ed5fe6036f65ab426526b30d7abab79438d26f1587613578d51f1944cb05fdc8ac1f42d461aba0bd7ab604c19e60fa5097565a6cfb5d8ac36bcf62beed74ee357192bb76cd5c3f579db76062ffa4daf8b59204ccd78d7e72a197fe6b43977b6358d7d4f9297d2a5a03052ec95f4ee9b63ffe43ae557157d5c2bdbd706593abdff6ad751bb52a9b251139)))
(pk 9 31 0x111cb7ce5b7c72d86923abf75f56b695109828d247326b19db77c8e811f1128b93236d5513666086d0a5a40cff3cc613aa0547110fc7324ac15d6cc44f32f038fb5f2acf8ba3cd5e718f7c914932cbe20e1e4448e2b95af1cbf18b1e6a2fd99b93edbf60ed5dc65faf5e3a2c24a8c46bdc99ebc778a2cf249b9c6741604d56bae731a4916423af90fd2a64e40453e4ae7af17bcc5f85eaa2dbff4df39608c9af051c8906718adcaef217e47fa255c75e11318caf55b48d2270fc932397eac6715d0c0b7e3e595b06a18e4416af3226848daf32cc8edf057c9ac740db175ff5bcfa254a2727332268297d55f23db656aedbbfebe1c6f2888e3e0a272f536a4ae4b37691c6760e5f13426ba6b1ece6d5c11dbb7e3cc2264e647df7cd7bff6cb892411629ce64950896f24697c95fffcb38d71315255766550a4096a65a4dea38c13af1d7cbeb14243f6f845820cde42c15f4642257b9dbccb1e25e0c0fc197f051292ff8b1a412ccba2c53eff672cd237f18ad80a45ce1395393b17265ce92ff6d8f6878f)))))
(br 152
(pk 8 28 0xdf167a8025f4711fbfdc762cc45be74276b55610ef0928c9bb46d1ab9c575d8f63f772efccbb4fb08ce3db18032a03f476d96e02c21adedb8752bf41fb0b6edf62b9f0413faa7d152fed9555cedbc3e1c8732aaa6f61be422c50e7d5b78bf49f75c0b2d652ee72cdde7623989d2dc48312a780213dbceccba7cc725a2d84aa672058a1f85f50cf1fdc7b0bc455a61e93df7e3094bb1f4a93dd9435f80fe8c3d2a1b1f59b5e6cfa45a3c789e8f0e5eeb3cc68f09aa847a4c5672b6bb45c0e8cd73596edf8cee77182e365e903312f92b5ceae4114ff1)
(br 158
(pk 8 23 0xec3b698bcbe732562eb21fbbc59d343cf88f14be5c1ec3fad4bff735967060e6d5dee761bb92c09dddac4f031dfd9b1de416355d068bbcd2a1cbb87e45e2c9625f3a6cbe8e379ac85b7dbf59d5a07c1727ccbdcbb73fecbb1539fbcbb62413a2115bc6f79b07e5611a30bfdd7d676184c22325d8bc6a7bd5844e5b2aa956de2fedcab2b2516d6f8b81cd5afbbc96ad7728d8c7627d668badaf322e9fa32b69b9525432ee4aa392a2aaa63fbd20b68c22322101c5ed9494761a6247459dc5627fd8f00ee87e1aed4f8e49be704e0c9eaa2b4f9780637bd17164f34a64be8a85)
(br 164
(br 151
(pk 8 25 0x28c3a0f92dfb47f1d1a939df83874683ffb97676b38013abd3b837bcbe56d1d6d6b829a47f311c76a39537e1aa187ede7ac3e28d9d7a5e88bddde9535adb565d59dee9503e9b3bf386ac613958ee0e32bf4f330ca86a2b28e3e7dbe8a37a12f9bb93833e1ad6b8f5b5b692dbcbd7a8d28acc5ad5d184972be04bc3456747f2755fb8abfda169fe717adefd929663b2adf655ef24fb8b17)
(pk 9 29 0x1fb5ea5904cb1089c649451a3c21a5eb787429178b7d38c0a8b86bfffda592ca946a2c3a67db68bb417df31eaf78baf41716e5d871fa2f76a2e357977bbfce9c682b69aeacab2b167e37fb1f063fdc6740aa3ba6f2eef9ffda1d414d97634edfa2bad18eff7bdc8a33bdf244b1ae6c647524fd2ed18acee1179a7882bf0153df576349bdc613dadee8586822964e7df33190fc5815e66376afc172e0ece59dff2a7fa0b01be92d1ca193dff7227a08bf0180b0812c20dba8530ca91fe48162cbbff049442a58948b122593e623807bce85927fd2b254ad927db147377699e66af7249bfbc776312b279ca22271a580a898b88b6cccb0892bbce6743be5cde74d5cada6b3cc4a6def567639831fe8445a9ebbfe3b15814c1ce9bc420cc7ddc18acfd2fa4af469f41423da03f76d977042141248be17ed52f9e2e12c297831599263a6c22d350d6ac631dc8156bde7d47d7))
(pk 8 26 0x2f3a5b57aad6cfa4347b9dcb3057fd14a253684a0baff18a7f72b2aca3d2ffdb8f5ab0b361d1193b1e25ad5ace95e80740a496e769b0e92d36b56dd251eff00eca26ed5fe3aa7f05db31dcc924152a2a9e0164af924a25e95726b8b06d5059ff5e384d36db1ae317ae4eef33787485d22b23a3f5c23f4a2feb8d1ec12057665dbcb212f112c905cc72092474d3a53a74a59fe93b2aa9efaefa6bc5832de3ba578dca6c92d6c6538ecb5329b6bb1188760f8e7544239dbb5680424bc7971812db1252f0a32c3513184b8cb7b50edebfcadc10eddd56a304bf4b59f7f8cb6560eba78e33a4e316b9dd8e0d1d6b0ecd74f9b23fdc83)))))))))))),
(br 139
(br 146
(br 119
(br 176
(pk 4 12 0xdc741bcdb05b6df0daeccb846bd19d6d)
(br 122
(pk 8 23 0x533b11e4fbb1798c4215c6658673db6ca1b79489b93c5e8f0a74534738d7cbdab0b45135305245a4f2cb9bbc73bb5a0d5eafc211695935b8fe4784f6fad5f0b33f15e861d118de56decadaf53f605c61b868591a9e0d3b5313ceff2377ae8d1f2d2477fcd8918711094ddfbe768d292471e5593e49565d8f71884a7670983474ec25db6055e797c356d56defad28a64a5fc565f47b6dc6912913556241a679499568129a4449854a4dc8496d3f8b4afe02c4d17e10ad758caa1a7a51cdcf44514ae3db1ce48b423046bf8932688e562fe597b299d5d3786e91b0c8127f3946ac346550db65fc569fa6c268fdc461c95ea45d2ed5d7f9266e2f39f7148d3f25846109d092fc142625c21d479f)
(pk 8 22 0x248966c8edb4dc75cb0469b24c046266c8139af6061ce4b4edacbcdd4793f558d4da5d0a91768d1cf0413d29460c92ef2d372057f011b04e7a6bd4b15c2250ac46a42ea5c25f15b5e7c059ba4692bd29f392edd6aed22af2d35453e32611964144b1e60cdc1bb0e4af468933a2ddf27c91b04539b4ac2ed74806a51ee91ea4516c29fef072f37c60d6b97fcb397443a37fe4784fd327ce8bc2b6cde9b1ed824da7d823a9bbfd7640e13fd4a58d30d030d9fea60a039fe755a3db67fa9778379633a6f71)))
(br 115
(pk 8 28 0x36c8e376baadc6f531f3d8967e5fcee134784636c6a7e5fc6c488d1d6e3247677897fc768f4f397fdda329f7cee3139059dfe6c7cada7e11a4b026f5e9651e3bbd97b02ff93e2c19376b07fea9fe7f9d31b6c267747aea7e11af494ff9b749649706e79f2bb4671593d561183649b754a1dea3cde595d9f0eb961fb6c231deaa374a8f2f724def32cb021bfa1341a121bd5955ea9e59c46169ad132acac759d6f1081554271ee33bc9e760d04869d558355bf312b7145dec8b569b89d11c6b0255e96eafffb0f1fe95e61b467a49641be2a3df93553ba7e11991230eee275a509fbffc23497983)
(br 105
(pk 8 22 0x136ef539cc3cf590aa2cc71aada0d25c27fa37068b21afddf63e512d1eadba69a6e0863a6e8b05aa13d1379d0e86eb394dba9f66f1ec563b1eaac4fca608ddaee58f4fb5581befa51ab6943eef38cf66ff2876744b364ccce930421b1dd11d72b1f60be994fa75b793be64cdde2d0811a6f05d81169267d2a3f8f53f2fe6054c93363b12853cd3ebd11e113e11a46745ac0c78c1728dab3fcf371e8edaeb47c6ae586dc6ef0946a4ce3ab13e75918ebc18b27cca2473e55322bb9583365da7f09238fff)
(br 122
(pk 9 25 0x1d6ff1a34289c7b0998e9f5b4e6ff06adabe13cec51542d1092342ab61d4be127695b5bc1d758d17eda0bc54eb488769256d2232a7ceb6f24e16c7c93862762f78edd3d8515ce76b659608d4e35f39e7d7a5dfab1f1789c7696ccb4a2afc705dda2f48e8bbcc77f92e3bc462f539cc170e259628a6e50e3257abb6098eff1d6cdd7362ae0de706af937eb9f925de3bf437ea94c19edb24d3f97e7417f5bce33aa9f64b6d8d194170f603fcfea2b6a898e7b68fb3b5609b95b379e858f2916da46ab1d7d2ad7fff397bf710eb7c35826ea61cddc6a3ce73c882e2f892ed4c73b5bef2abbc712fca0e354887105d82edc23ec29ea8b47f6d97c6285aae3611304a451fc15565f09c8c1ed5ae302a73de7f3a89cfde6fdd05c768fe328be15760d5308c05eb3b2477fffd0ae9bb15fe9fa7c13466d28ef12bbe8894fb6ff58ab89498461ecb225d435dab6fa779dfd6b4891a3fe75846919f8ffab0d3067ee3f528ee3cb)
(pk 9 28 0x72bbcebc232c7dbd7a778ed72b5b093ef73a4611f5ef8966e6fa46dc5babd55d44eb224ce8c8c25deb7a9d44e41178cdd8d155abef82e3b72da6e56eabb0dcdf778dfa22c4eab094a56f79ecdcb9d65d230508cb776bbce687facb495b13be9cedc5645731ceb5513a1f2fdd8c73d8bc653e4b8bb5d57905c5ea73b9d467729ca4deec7b06b949c97395650f8de749bbbf9572f8f232bd5c633a2c6476b47789732e3a914fc794a2f08ce5b6d67138e8952613ca5e89794292f084bea0b98497778371d7284f3954ae7c3eaed53ac7a21d6ab71a54dc23488d4f98ec5057db68118973b9867c24740bcce88ccd893d6de47475b092d269bbb45eaea3d84634adef03f4ae627194d98f822ae259f39edb1adcd93e6ac57682796911567f7161191ce36893fde739374a054f94f7117fb6c112a8f2d5602556953eed5bb07098ac1ef0f667942a850d6bbbcbb3b3ee31da3d85b6c14bff)))))
(br 154
(br 151
(pk 8 29 0xffbb7cbd5a6ab27f3613315493634bbeb1f377ab98b24668dd8ac65db16f43f47a7e521b32dfe7555428a9ce253e29e5be41baf9eb5650958651d69a168aa85f29fbb5cb32f5c39e6889423f35f948b568d3155b29ef85dcd99bfead078378b093fc44be2b51b5cab530fc35ca7b06e22cee377fefaf7e91eab4929adabae562f78396fbac26c31aa4456ef6294be41ede2d)
(br 116
(br 127
(pk 8 25 0xd69a9b92cbf48c6e31f924cad8f72d9a390fd165fcb219ead53ace2d48a4656b4c49761bf28965faac917f9a55339ab8d17b07c420678da1ae9ca32e37962f8e3f2b62c05e58ce65ae92d1ed35fc02fad542d3f0948da63391f24672740dfd4baff62b12fc745a6a8bb5ac5f90e9ca787b0d3963f1c8843bf27fef23d073763d5397637ad05e62d1e362fc1c4bf929124890abc95b99ab4a2a75cfc92b24907be5ea5d9ca876ccd0bf920a12bfbe4c5cb73fd)
(br 167
(pk 7 19 0x356977ce1bcf6cd0b0a46e536f81877ac29cef92c9e4aa6265e083a155366c06457e7961658c8803d2fe452a77d478d8c62d9a0649b9624e58c49e914da84270f6dce631a8e620f382a15dad2e3c98ac5376d93666a97681b7f39f046ffcb22a96db35f96703286c5b629eb42dcb9980a9db8291196a9b37230eb145dafc65db4dbd40d0b39)
(pk 9 24 0x3ac0b0a64982579bd290bf926506a3877e46e0dc8fd6ab9f61615c69aaf9ad9a169176847078934d8546d76a6efa638f2bd609a8aa170e2a66b4c72e99a16e5619cf4545f8948cfcf33eb945aabce6384a67cb049375f9c84fcd2923be42473b620ab434adaf6bb03d643a4f148302cd81e2d60936b3bcd77867ab0645421ef9475effcaf63dab69b728b46a8a9d659294947f997e2ced954a55e5829b16e9a59dda0f50937f4367cbe9e8a418cd4784a6df2e560e3397e4b45b6d48b5428e2ce0fbd943630a58ce8d1e63436a10692cada78a107dd893debb2d264ceffa0e33603e6e62b1834127b6f28f50aef044dd3cb47a18d4a6cbdc78f5426ddda6e5edca73eb0d3a26d4ba2c18dd893318e1a46c1108f4144f3a1b028c51ed4e474546e6f851ebcf48f3a6656c63cadb0f48e998d37c25de9e5ee46a479b14906858f303622397e9b31acec31a0de6e7724d8a4cf6d2291cfc72cb)))
(br 161
(br 76
(pk 7 16 0x1747d3d8647032998754c39bc3ca6c16f90f92768911ddac79c064dead460325964a6f9e54580dbcae15c768d03e70dfcc5b88849bfc69a83750af6e537ed8a7db79b050f5b53f3cc0f620bcb029bcaa9edb4942d4e278936ea694c22088348d0f8f)
(br 81
(pk 9 24 0xc47442e706efa7f39ffc43ffc25ccd49c348cbbbe0a69d11a02907bd2463bc3e6c24c6a7f2fb4db6b70a3cef51a8f9f9f23e61e34beaa3dd0cf37f8c61fcb2a976b5ff8f86aaa69dd273fc9bba221d72be4e53c23e3a9fd57827fdd12e9b849dc72479a966bd6f87e920d7695b53cff0fec1189d2b6b38dcee5d5ade00cf0b0f3a76d08193c3615748c24379e3c87c90346eb714527cb6dbe4222ed119c220a9237efd50ad1b9d43c34bb375506f423e4979ab17fff39e6c1b92c3554bd4fd34c1922fe0cffe5b13b5234db1f026ac6ae84c0ce41e2581b0f239d27f27458932383c4ba117eb7396a8570aa339586629e24a7842744edb25c87897139259b824086b6ced4f5509a8e3c628f39c1f2ffc937479cbce03c25c6eff0eadc261a9bbb51ec4bda31b39ca3da7317)
(pk 8 25 0x1dc3238970fd16df45de6a3088cd39e4b7ce82d51fe5726754235626ea844156e33537553cd3a13e466d5520c9b69b7d557f33554c625d42073f337b487a98ebfd492c2661fc8a79c15de7fb180fd34ef2add6f92d3c5b895185760c5c4fa10b725c8f7a0d5dab3cd5b34c1ff3f972989e07f68927425deff0fc26f913af4366f79a8ca77b167528b06c41d5497de796eaa531e53f03e858298dda29bd12ea748dfe278c51cc6357b35)))
(pk 9 34 0xc41b8453eff4b79e12c284d4639761b668589e229f7348c93075c3188508d52f5a6db5f09e0f530d954189e48c2279a7028a46e9b94d22138789e6288ccc9f29d0f3eef8ca499e574560786f0dc3d7a9f26ff5e6554fe703da5a937d7a0f4581b3dd595b14fd7986f4b4f620ca593630f47f4590f408acbeaaa3bd812de2cc3d379b1863d626353a1e2581f1713feaad331a2053e2d2c684a64db7c488dd1e9ef306e1443de784f9dca3d0ae37bd18957a2a3082c46c2f932128d097c5b5ce9f4f2089f0f5151a85821b204423daa1a6b737e452cbf61954c426b412911b79e5093dcb44595e850e97c5c4f00fa6d441f0f55c534cab5f8752c6ac52090aa66f310ab47bf43aa7762f4698eef6094a4456c301fbe2dce53aaac103dde624ce44a2562f6eeda5ee18dc51aac35b4ce73538bc194ea38f4cd6d2c98c5e53a096e9fcb33c8e5d75b31a8cd62dfc152326e886bca47e98ac03c0e8bcd6d5d09053139cf8074ea2ba9ff3c1498e6a7e3d230169fdb3728e223e47e288c90ea1bd163ab0c2c3c2612a30d4ce7e8ab9639))))
(br 160
(br 151
(pk 7 27 0x314923761a44498792a2aed7596522aaa44f8291bda855d58f89d1652ed5c7ababb3fceaacb2d3492ef08a4e5930fdb01b83f6d5b01beda91d4969b94b23db0ae8a6f56e36d2b4d163a92ef06fbe340afdeed5e9676c37f465ded287a2cdfaa272b522630dfd1ec7e0adf23907b780f5587c0f6a528b7df1b4b2fa2d5d11)
(br 161
(br 166
(pk 8 22 0x13c5df281e40e12f446d9b9c0a8f208cac3bae30a7b947b37a1f6bab476a8757196932e639bd4425ce87da6b727ab587beef03d483b831b89a57093e51ec4e0794a6673969aa632a997784782558aca43be31095754570d8340fc277fe50353ceaf70f06e16e758c1183c2ae93c177ae8bddf12634e6baab77e18750a8375a4bb0e8d43c233bfad29e2dc758e0971b9bf8266d3a2d7a5977f2b8e5c2efe3a8ed454e878376301f568b2cab717)
(br 174
(pk 7 18 0x31bb2efccee12634753d6d7784eaa52f170c67403e762e45527ae27b79bf5a256fbbc1f760795b2398cc7539dc4fad18db50f89a1f8ae5d8af171b61e0d251ec74dead0dd4899a78ed0f2b)
(br 182
(pk 7 21 0x13eef6c42ab538ae7706ef956bb0f238a5bc120f14d086c6d83cc6aae5c2bd9e65dbb0627942bb86858848e1b8b85225d43740c0f45c6e24c24ecab093e34fea14cf0977f2339642f8d1bf7d4299a78ff4fe506e1aa11b5173b37c19c74e29d3cd9f30361e1b9b7fe079b23da94a21e0f364e663aa86325d9a735d5555c5c63d696727be40ca47bff539d)
(pk 9 30 0x3cd303d7a87b94726c89473da2b847842555e9de5cefbd8e625bb171feaba937dbf9b61bf0a4c3df19ff176b86c52c64759094dfbb499cc4ebd95b728f66c988351fcc1a847846fdf0fdf2620c5918926632effc367fe69cf08ca9dae7455d659ad334ee9ddbe0d1f9bf7a55e514bb79b62eead0dcf17c73e87f20da12aa92a8376f5d3c71aa8375f6ece213fc4affbadf30b78efae0f09436eaddaf8e9ed730f291d562b8862e1b04ba56698e7743695b5fec112f2b5ca5c6371426bf2a5bd9b6a136c6e6207bd45755959740ba7965ae0c5932661c5891c3652eab1a39fc6316f2aedaf6297c2313d9bec23712b64420bf99aef32ea4ca4ec6ea8559a3398c34a5c8e32aa07c9e6bc5c256ffa81f45c421baa9afca5dfc86a07cae6ba97ff0972aa781f4322e731ed7b313181f03cbb0612bf86a76593ab2ed16aade6f35a0dd49dc306a73e739f056d05cc66f997698e99b4d9a771be95335b51539f7a9e7f))))
(br 116
(pk 8 23 0x78249f42377286c64d25e63d17b62aa31f349520db1c7677b7cbf8dab3bcf318d577f4525f591c6c4642524bfbbc1a931c7e61ac9d342d32830c493538f5ca37319f3765d832c8c4bd9e8d279d17b29d4ed9438a30cca1bce859265d9d182538664c1b6384c1aa78f41fc7b37f594cc594cc1ff8f352799eab4bf629e7f41fb056d77bce4836f5f21ee8603aa0ddb2486c8efa3d1daec6e7c86d54ef0abb7d7af2b8e1b8ae773ec255abb2386f951631de97a9e078ce056c8e426e30757e0d1ddb3119c361213718c51f4c55c8e1d1a7656aaac92432b8eeffb17)
(pk 9 23 0x14707088cadaaae9380fcc11998c18b8d88b93f39168558a31e9734bbb8371dad18c236d2886f7c72aa8303e120ac0a458a0dc2c12677ab69a8c25ed11a6f62b7c1e1283d8541d1715623aa7af2885f436f387836436906a15b58687aacc3033ac51ab1c1af371c590ea31ac830dadaef0ea0f29c59bdaa71c03c6e498f5e638e350f8b2c1062f8d87bf4594f3058ea41a4f0dc5949c5c4a26a461e5e89e937983446dd516ef2f57f5686c4888e1e6d99331f0f1916ef1eab40f30c6ea1be8e8bc0a6c845cb175b4a322364a436b2251a5792ca79e6739da7028762ec1179cf48f971480f3973868bd83cdf0f7d00f0a8ace0a1b9d089c70183707a780fa180d3f2f0cb3b173ccac11e5286f3ef28872746c481a9e77f2916e30d5d86ca21be5127babe8cf172ec9e0f0235d2b63d38ef3bbbd022c1256f93c6b086e0c2b9ebca5b8843656d0d677d558e97f5ebcc6a71c676381be5cc1bd9654c93b))))
(br 162
(br 161
(br 127
(pk 8 25 0x6e1a06f0f1f6c423f753f90f40c7b6c87909d176c6e90249bb52c17108c2a372cd7f4fedb21eff08d6756a5c259cc4ce0eddaf8409d08d4ca131e33368c76c3c7582629e12cea8b0a85234fee303db2610697f8f20493238ae5f182bb0f5313e9c1bf189ed9519ecc26c83736f8c74693eac630f6c4a68aadabb2c96e498848e564fe31a12794c171099129c6c2ab3131d82df1eee9c8ff0f75a74940deeee9bfa684b97fa1975f6db06f57ca72868a5c9c66d6926d1f50a7f19b0f4a7199558dcbb4f0eb6476dd393b)
(br 119
(pk 9 24 0x624a248dccb2fe6d8e78c934540a6c8e50f4b84be12656d0c69bc1bb2cfb135ea87c8f561ef1f5507b43dd227366aece2edc6372c89ef61b29472421355667e96fa898c249621379cd2eeda927330dd304f6a1bfcbb3623b7974846ab32c672eece6f2fe6090c3d54e95ae32dcd94d869c756a6508f63aa448eec72b6964139a775d1910894696e1c934a6761c8eedf36556c3c63b847545be08b7ff4d828b26515298ec392dcd9290e77d2943627a9d4f1269b127762b8e46f3a6c94831cf1693650f38e6c91853188ccd8a811bff8c76b75b4e3e92ef68be2411c927f454ab24c9c6a648c14ca48c5ff356d495d7aa3f8ce06bb204932ed5c2056696e925d1a3188c53fee9365295a4718529a25e55735c625c1babb1f47f137ea6ca1e6f61ab1b252879943afb1ea4b850e896878def65302a79c67db575ec1b18f)
(br 115
(pk 8 28 0x15f9ace47046a38fab3787b32a862cf6b4d43e04b108ddfd3c93ca633359c4226a89da5232152d27932f8ca2b06f1e639ada1f4d831bf9cf4cc0a8496eba3e11b95e7dd0ea0df31ecf52781c7b97341a7211c6e06b393dca94f32532c65033b0cbace87aac4e0dc19f71e0de8656bb484e8e0fe028c92c7a86ee5d0da4e64753a6c34ed2de0d8b06f981a0ddaad339d23c2af1e0c76918dfb6312b32c3b87aa3e48d2bb5b249509279447b8c673566bb52967df12c5874ec7739e90186e0df8c8f4f7295b23cec0a5666f69b664748d8bff)
(pk 9 25 0x12bfc7a9d0d4931a0d3d835de1e1ac7933516182aaa4608f356e3fc1bbff044640926960ee0974f2d9823bb046b33660869d87185f343bea335cd294c76d9123c10edb266d133449cf1ab4cd34ac38a8c34d8590bb65be9ff347612d325320ec75bb0dc3bbaaa55325d55a1976670f63b6fe507be56f21f99bc60d71e98e6c16c99b362ae69cc23719931c9c6f8488ddfc3f365154cc93144cc92b0d977129a86a4bb04c73907bba4a121b850ddc142a0938eea6c68c163c7942df11875b2c491b342322db233a6c3f728755e435ba3b609e664230ed8c6835e6f5719ec3ade5d92a465a43772d52ecf3cd19c94769d1f273044e6ea1d6f71ad1f9b258f12627c7c6c959ca1bbcd5e4394cd43741bc6c4ba11fcd364423b60b8cc135ff069371f5624611837d378d860cf08f4c5766ad1f11f37aac5ff28847606e9356c205267acccdfe634e52b05709c6ebae5158e95b1a2163e7b47c906126129409cdff15a3da6096687177f1d47b131c11d08c704624bbc98424e491bb88f118e545a614cd33dae9))))
(br 151
(pk 8 23 0x2f6371c7fe3b69b09361d6caacab2eceb4e4636b04762330a506e319ed482387c11876ce4d06e13ded4c1e23db65325b2f88e6cbb4f9b2bd9d76896f7cdf4aa1290787ee56f0754a08b437d08ce6fdda6c76535187ee5321562319c6f3a3b72aec53fe534a775d169a837acebf8bfe1183a6609a964ee734d8933eebfc48de9c40dcaeed12ffa33cd6d6d4fe77bd92355c1e2d190ae770ee68b4643ff5519c9c69225999655adf1a45fd)
(br 166
(br 81
(pk 8 27 0xab4d86e3d17cea3d8f9690645d572b61ea156ae235547f147ea58c7160f46f9ab425c3f6f046ad8790f06e2379b8e394953e5b8be886e07c14b31a9a7be629b4f06ae3bcf2cd5e59792782f823062e18c77118d478e831793d5af36f991eb17410e8478a2cd36af2ba2e85592ee040c45c464f1d88f98ab3036cc6adbefe2b6672ea041ba0b7c63046aba6c59c5620dcf45fd543da78ec0db640b7c689fa12cb66cd09036f95709a3689266097e08e1e9449ab4ad990787988468f5811195556536da2ded3442c83fabdab4965f20b14df33)
(pk 9 28 0x164f4c0b7b3565674f8f44b1b83c1b9ce6c19e26e3f8e269d394dbd672ae352cb6c672f837570fce38aca6ab5a0d3266a4c25e41a8d07abca5142ab0fd4e372c83771ca64afa38f1759d8c6041e2ae23312912d697d06ec70f01e4f8dcc6c09c7198b14f982fe4e2b32ed5c19eab42a8b24c6555ea3a3260c12e0d833319a96ad0f20dc1ebe257d56af63acdaa3999117637d1a9487468deb24f18f570b2c6e3986b446f34ce862c84ba95188567379bc819bc7edb2cf5516c20d1bada0688d42216137b6d5449b19b63715cd81186e7355605466d4c71c37a180c6d06ef3698d620d4d98c6b82518b985452cc145d36354f13c598bc3c1a5fad023d306e0649cda1edf1dfc478101ab50f10b02944d8333ace77f3780d8c7b1ea904637a78f4934b069789ba155e280cc83f8c52a7512cd8a356999a751718cc8c73e194fe0ab58ee515603f32589c464080cac71cbc328ac6755a9926034df285607af6b3bcc799e8d26f94cb5592d6e0bc19906a786f598b80f1d06e91b18f6861d2947f2049e078d49325158cbcd178b07a0f0d1ab948bb7d69cac73b))
(br 171
(pk 8 28 0xf637ba733783d4303e0f7760e6eb6c1eb259837c098bf46b6743f029f18ca0a7db3447d167299b9576ab42cb761dd08c19c718a3b4582e52f83707a916dba3a59539cd19ed348ceea16313cac3a64c5032f4f80f0dc9efac5484a66c0be8bc75b7b4a46c7c4e87c7b12e12d9ebe9c76da46bb59608b4cd5b45e5bb4d23f3c08de7b041beaeee93c290db750f35b1196608dcc11dd8cada6c93ffc3496ad116c2d95597c5acd43c35b6321b94b057523569d2e964d91cd6ebb668ad3d8ce7da863662c34c6d5c2d4b18eeccd07caf3ed20319d0f290d2cd9a07c97dfc3b5d98948dab22ed794f1180cbc1b9bd761dba347c245e2d047dfd3e4991f021799078f3dba8360964c348f021b4e3189f07b04389b41717be87e32599c7c58f)
(pk 8 34 0x304c8f6fa1f8f25e1da7f799cc64c4b9660ba9d8ae5158678d815131d82aadb6ca1e528b318029e7ea33b65823ca8c6399c799728a74735e780cd5235d0b465dfcba570cc5407db4231a99ac0a461c5dfe7f1958a0af5392a687f3e0719f798756c9160746c5da59b048e63c7a8380b2dc96c03fd62ca15a49493298ad4e1751340a97e9fdc6354cc1459a2f3cc691b9581116078f56d19364032dc08461ded1248f1415ea73a65f)))))
(br 198
(pk 0 0 0x0)
(br 96
(pk 3 3 0xeb364f55)
(br 164
(br 151
(pk 7 21 0x30243c6eeb11d0f1d62aec3eec91dec7a07bba3756dde323b4486d3ad7ff06eff4a30aef6d0f24674bb5a48e861d4984d3b04696440dffdcc71ffa90781bff1a0dc7497e8368df4c3f2ec23195b6e366a45dea1bbfbb5d6dea3)
(br 116
(pk 9 23 0xa479fb6f3251b3ca9baef4c7601fa675f41ba789107af7fe099cff3170e826473e4483de64dd7cb273ce3b7f27c337bef22fd609837cc199645c0f0d3d58152db0b41a6c95de1cf8a9e9b2386da62983c76315260a50d5c77986a71d826c8b434a4189e35d86e4b29be4e8235dfd22e9e52311d0614df21b291232c64eed825c6e3322591b60a8d164a9bd694e30d1d6ccbf9fe62ef75a2c0b4889727cc67e19377032564cf2ea7dff3632cfa9e328348b85cade73ac08059d8c548ab833c7189487ebb7d50d1c75c5c36e7034dc4c3a07e6778ef07de625c6c0c946536e3c8d762efa132fe4f03e770d5e8379b06ea41a0ce53518bce124d837e4d0b4fabc81f0373bdbfe31c3ac5c0f7c640603ff6fac81aa40d8af3fcc9180fcdc706fd64fa50e3f981f785)
(br 106
(pk 9 35 0x2d12c3b8568fd11e3b050f3eca411bbc5ae3bfc87a7b9469da74854652d2b392616c87bb91c0a77a51b895bc91b1cad3526f364dc8a83c75657a5263e4dc6e0cefc100e7ea375bfd60285708e1e3afa068a8d66ebd1a616e8b5beff02b8fce2903f021d0edd255edb4ebcd26e1de8f6b356d38e76d4d321d26d74239b88f83ccdbb52a2ec185815174fed3617fa2b8a13c0ca2df3607cb2df12ff9da6d4fee726c2836e397714bba64da945c6a8ac895a43d235ed5a3265977f1a3a5275ef8f50b23bea44e3f98739a831686cd908d6d43c91b8e5d525da1a2e0df68ba0d648be2896d297662c8c1e03d1c47eb01b90f1b61bb079cce3a2e15c0a07dff7634078d6babcc859b4de0d6ece975768e0dfd39f94738508d230648cc8e3cd807e9bcc2362bb52982bbd737057066ca2e3a07923ffcd17671ca61bc2cb26f2972bea6c8e4098e76ff8b437f6c5c03ba7435bd9db41c9bf3976ce29f9d12e98e03ce8b5e64ddc7769485a23c089)
(pk 8 32 0x3024a25fe055b31d57a25cb2c148b94d559bfada4a1bba0911a8380f2fc97341bce1d7e4db0991849e12513e470f30976611b83cc20dcfa60debb07e177b02f52f86d56c139b9cbac72e8323cfc6f39ffd0f55fd519dfd48251be101e9f8a06caeb692d5a87b6d8ae396d03d3f296213f92e9536a319559376206df3b4c5a775ea1234a9b0d9b7560f048ce3287e8b59d373731c3daec5c1bded4604cdc41d75ea620c2b92f9936a48bb64528f4427b1186e896461bb35374d91ce8c83a9e27a22466274173b9285097ed0c7b5cab68230a122b8eb046adf2b6471a13f0b6443e4643fb44f4dd23babd06b1f5d09adb9a510a5d12321ddf2ee0812753704775ea0ac41e1288cb305196698e6c8ae7698e1bcdd6d5eb7d821317bbeb))))
(pk 9 31 0x1e649af66587e2763e8b26ea93cfa38e7b32e730fccb139e87b6f38c9e132f86f756d86e6392c07ca0d48d8f8aebd7a8374fac1bbae86551e8c5c71096e5f3380cba39418dc43d6339c719343ec7cc750f7c7dcd09755be9eccd0a04b1d99269b16fcadb2f8b3adcfba69fc24aa6766a9cbd25de7b053694067a3078c36a197c7577b8e38e4dbe86dcaa119ea88d484a254f7d62cd7586c7a71cdf5a37d9b561606e95ae0a11b1436e53238dd67de52ca6dea6f04b194c4b9af5588f4bedb1942c85b8e560196d71c685362ab55109a8377af28c7cc63f5165f188d8e3c3e12f36ad259bdb60d4698a459bbf7634d5da46c542f2ede46a2cb735c841a57397753d6ac624e1f833781ac6f31b97c963131a96d88b07be05c425f6f99cdf1b37c9fde7d27d0cef27d6cf887c8495e6ab5d3797ca6e50db6c9b3d50d5a52ef09a234debe9))))))))
(br 137
(br 127
(br 175
(pk 8 31 0x9ce5a282f455c5c166392622f8b6d741aab5ee4b088a5c4e5c90d312775c414bee517109bd54dec2f89c304cfdbe1a49b3c2e224bc093bbbff2cc8b8f890c10d4928972384317a2c78433bf8ae5c4625e316094904a7e4a92b8a7d1e53d724574efe2373b6dae7209c865c5745e5ac518bcb286295c50f055d13891ca7e29a1086538f314ecc5492e28a62d9e19739192e25a191af11b94e5f59e69ae2cd3148c145a7649c7d8663ae8f6c2055a5d6797c934632433ec219cb935672cc53b8794f4210e3c9623f1ff9287ca6bcf8d327396f)
(br 182
(pk 8 31 0x2869796c28a92c2d9dc5a47849da7e9f31c1b08df4c272d2a7e24c72f17109e7157ea936db14789db033722e46cd2ac525751966c2ac259f1118f93318c62c90db3e5bbf8f1113aaf4e5bc5428f48cf2c50f25e047e33e4feb8946a60fc5f7643c3b50a7f3988d9a397298f21db8d9a10d7d4315ab57691e592d46d9af58a9f6f1cb3cb1c5b8aebd5db66124a9fe704608d71bb244a141db9611f89f22575ca9fa8d9a09ab057fb12e93f39f8d9e30a2a574594b6dcb26e2339249dcf11788d5a732586d753731248934921f2c139c97ca662e5d194eb88721cbbb958aba2f5ebc424ec6f3811db0b147512e0acd5398e5930cdc5ef1099f9745af17f92926ac14112f310db094e3cfae551dd877390886e2e3cb2f8f692c234f116d9e8a3b8b5251eff0899)
(pk 9 32 0x2492843287cb2dd8aa71d893eae21943def259d735cb22614fcb12a4257290c53f2d5baedb4dc12ee63843d328ce4fb8ade8f0d209f4251356606464dc9325493b0de46f1589249523169dc2323e99270cab6d8d246a6314771742f9728734661a8c25d764843f17c9a6560da49da46a472d38b586ba1b3ba7d4253ea8f302068dd8a7de0989a7cb1f2a57c3e90c6f33d5d4c0928b5878f81276230e5d394e362baf8ecb36298c90efaea67d5d04bbd0821c9a35c79cd729e4837c5817fa6e72d158641286921a7753bfde21291b0273cdc6c0da288c39628f0a72cee642217a223750c8a1b4b21e7c5a69f216c73118e7dc550e2e48b89ec271b12423bd4fb4f9c11e68be827d0bb0485dd22e46ff3bb4e9ca42d98e65c64d76456cc751935b7fa7e339ffcad2ec3628238785f6f1d6f5821bc49adf888aba21aec4e3d825716dbb9f543138de58d3e5bfce4118d2f8a72629233371896b1924a4766deb97acf)))
(br 115
(br 175
(br 152
(pk 8 20 0x17b08d45a656c091b10ce5a54523e6c1a5b8bc234d9d92369a67e231c434cc8e370f93b1b678234786f24d728cd9363bd121b9610e7f087a60862649cbc508767bc4486ef5316dbdc56bdaaa7f48c341324460ad7b1eb8c8649270de3cf62539c3b1a8f421548736f948ccb26d67aa9f626a463985b7de6a12f637464da4846238947927968ab4ccee72dc8627e4372e2ce5d9e1ecf4b32cf492fe5b9963dd1843df26cee13f209d8e6a3bb9634938ab2812bad84625c9fa2638239b3d68ca3e759ed323dcb538ed152510cefe226d88ddae9183)
(br 160
(pk 8 36 0x3cc3dada70f0d65557ca66b3c1545a6638d522f30666af8ca79a38b28c898b2ef93f09e70973b21826f1c3ddd0f6087c1625744da1943ee5d8a56818b6db34d4473a0edb62a8c7724e0b22e4bdc2df881f9e624867307f3bfd6af1c12362b2f67632cbdb6095942ff1454938a10cc554cb239656d99de41b43f5958a6b6baf1036dbb8be3ccd4f33a91ced4ed35b61b926f7179655e3aa8d165129e77b797122b0872435caf724db6c542a61b95e65ec869206c554e36798867661a4848e5c4679955b9724c1877c3c504978e75c1b16e4a9fb0c2359f1510c24bf1e234268877ca1d8162cbf269761d5026f6c4dd6ac3709a1fc1f81549bdc1b398c978b28b2939432ca43302ee4727f561bbdcf6165d3310dde613758a0986c945)
(pk 8 31 0x3911aca87a2aaaf11ee7294455b8ce121fa282321aac457717d6eaa063398eff42c11f8823133e7f90f11e09e62d2b2f39f21350a7f49db24d1922e75555a9de2a24aba457f8496fc637c353f3baa3e36b9d740d42e378cfa8a4626b6ceacd12272259b51bcf55508ced70e646f1096696ee78bc922dd8de225d524d68cee7017c5148e18e4a2a5bdd729280f5db69fb10eaa37fa2d9a63a892ab53fc5096e35d511256056988be6ba767f84665868f22a1da3d15be065958aba7722be2194715aacbf0e6966c9f97428162ea44e523a278c3caa42eae49568ecf)))
(br 167
(pk 7 25 0xbe2f64e36ba3abeb0796f1037b8ae22a878a2b3c44402311328ea9f05cc75d66b9c738a499cb13aea3165918371bf8da8d3308aa89d5659575f516a291ed894b2891b5f2a33131c8e3286e1186d43e59af7b3968af108a46fa43051656da9deaa265368f)
(br 191
(pk 9 28 0x39984b222b84655d3e1249a2c32e9cf24eeb887f4e1d4c1928a2579f230250b5b8534756d87e91b0c8ea3639cb3272c282e0fd8a0ea23c16ba85f435b65c48a9f31cbad98297cf307dc3f11f6cc16480d2d88834e596e75034db82c9fc166b1acf01b88f0429a912550d68f80b48dce51ae225d4414d4116b9718b1ee353b9ed750fa2a9fb35160a1eecf59de656c519bfa32e586bcf8135c6311a66a76053f66b9d041b738b8e04c7171bae57b98c1b4cc431b946acba141b8362b96c46b8ce8f04311989aa6603e30f6ee1ad19144464a35c48f2e35a4711499ebf2c2e2139222f2cb283fab46c3548c82597a92d4e1a9d43e39bca15036921f6b62e5cadbb973b973d69a33e64cdae1b2292603e595b2393692b88c8d2662593678e5829e91d0f9d8f7357984512775954224cab91c69471ead171f511e350a8c88e762e3678143dad096cf68dca1b5597bcb0ec6bdc18c09157128c4392ab1decf43c63c6e5454246445e5857a73dd12f)
(br 199
(pk 8 28 0x5e2255b9dae5edae221af3920abf3a7cc792371b5f27772b341b536b8bcc475ec68b88dc1ab2aaceecd1b114a35c48ee51d94e3779b355677ba4cc131b410d4c08db1434e410ceeab48c2366926e56d87a760dd72cb36116298ebdc58391b1ebdd8a85bcf48d4e5f17b35333b844835a32539243d965218d46c353308b0c6517cb0bd376784dd394e25c5f2413224331ce6a72ca730dd1e08e6d9a26b94b3f3eb4923ce4f2f5cee0c79bf3ceed34546d259183badd3dd1234d97b4d221b9dd7779022bb5a9bc56f8112f4885e94c85e498d314f3e6ecf06a0de6c4588c5179b41bc959e5a46a3e3811ab46d9b6b8b3cb9998a7751868f691e71c830509a9ce498ed32c8da391942e6d3f2aebabd62af6e7253bb96cd63)
(pk 9 31 0x14472c6c94b8b141106c4322822762372a7e8a9252b9744e532629cd757a9b06b96b895b4cf21b4b2ed2e35065e63b024905d9aaa514fd22ba4a1ae059a639ae14a20bb34c710d7a5c581250bcb8dd5526cb8b5b9202a6c19d92e15e6492f1626623056b8d924268a10f9626e8a46d2e639927e11b36d1f3d027cbc6445819b5d0bd7125cee2e2923245238dac36998e1bae966b4a3cb76906ec62492e1b9dd7a4bce0b7e7628bcb3cb08a751b492153ecd38e7f698d04786a348c1bea1d58c118453505d74431b49761a7d9b331144492c73dc1b06d1e72d164bccc631889cf9a3b25cf436e042dcefa617a461a15d145bb1c1a21d595a6310cad3d8dd469192c34fd3e698521eb34411323cf57935b7d6c38a46a6788d56bb24c6e76986e32999cec73b8da1798fcb34d20b47d185e4d25c1851c95c59a08c6d31889dc666e9c1b15d3f35d1e0bacb0d9adf45b4cc6e7191b588ab923b832e2cd12990d6a86e8ab9403492f3b0ca486e349bc084bc598e03d306e8a3bf2cc7678abc0ae914e4240d1d54f24c75d094fd9a36924bc7262e741)))))
(br 175
(pk 0 0 0x0)
(br 199
(pk 1 0 0x63)
(br 99
(br 189
(pk 5 20 0xc5391d54e99845422d69bc464768b034da3cc72e2b3c3f49)
(br 196
(pk 6 28 0x1146b83d715cb2cd31c486e5315791056d91442b56e50141849da8465be32eb2cdc597e7fcff2d72de28f53a4971)
(br 169
(pk 5 15 0xee225c57cc5cb2151d86cf112d31c8c8da928b)
(pk 9 34 0x460d3fb69eaf5becd315159d371948cee0cd126e0cb3c0c8a3dcd8d02a6e639d85f742888dbec54880c1374d4425998ed726c248b2321676510bcdc15c4e68c9c86a238d5c45c56d165ff6da4f2c3d7c98f9b4568f4ccf5b1d5e6b3cb8b6c42e5beb65f018d0f6ba8a515943fad06876e5a7cea99ae9da45148cabac9660ba7cb76198eaacd15d8a2ca1aa2a1e11b969f12df47a67fe3607c833d255c417558927b6797914ee17a044d9790924ec3b1b5eb7c77cd28850bece08f5da659e64033d15c8e87b94ee1f8864511023919c8648bcb25c246478510c641be43f61064863ba20372d713ceac51e58f46c2890f961c51487aae1655f1712ce430e20c8a3c95731d0f5e86e48a2bd6b8166d65397561afbb96660f5ccb898e998ed6db3c2cdee6a3da397f8803320312bd4cda691967cd82b2159411450dd11a8e4b40860c376d398357101ac823a2639ee065c5223b43c8eab5077cb94c772d3e4b8b6836b8efc4511196bfc25cca6e9cff1ee9b5f928212dd068aa44cbb7d422ba7e59a16ad3b8972059abb6156998e9fc7505ce567971491972de21a20f1603b9b937f772ce5860bff8c977c45aa779a3d334959e112e237))))
(pk 0 0 0x0))))))
(br 134
(br 115
(br 152
(br 151
(pk 7 19 0x13f5f24d46ff605f2f713a2a2b08c95c608d369fb716da8df232e2a25c11823133e4a10ae9f2fbc8a8464b671f3b8b78c0b042292aa373792c6759df684378906e95cb49eb09a11aa9c7cb04d07128e2df2672cca72e4b6c11b96bf9e4c4a813964a791b)
(pk 9 34 0x1469f9361b1656f819cc49bc46779b5e793feb2517df51c1b378f6777ca85ef822fa7c652ae85b0c2249a7e4afc74ba8ac8e3ca1f6046fc60aaef820baea16062b0dac088e6d7b091fac12dc0c5949c4bed204d36f63dbdc48711d5d609a23205ea2d256ee099fef0f61ed652f0ac594bc538bcaf62f273d302779864bb160b15da9159e6e22291a9c5f467a8acd9d56e2552fe792af5936e325b7aaeb05b8bac96c64823f782dacde7a85bca466b6f137f3b942b493d0fa16dc5744bac6e431da2338c8ec327aef5a1608cbc5f03159bd67a7c2292a336dc4684f61a898f5847cb1863103189589538f3d61192b969f42d7b08b71ff3d49363e09e1f6e2c5605feba62d34ee670dcffe337f34db39f60c7a2fc674e2607d57b54fa7b01dec1bf99d7eec106712ebdf7beace59ce5afd5218e327135ee7d8435f7d9b1f6a978372fa58237fb0d0b089388cea2f5046be567a8236ebde0d55069b0693462ffee27fe679f57b2f087e6097fe0fc837719f7ff6cc3046ffe342c08d7f9672f710be880af7902aa923ed5314fdfe4a9c4594962baa87e3d57560eba1adb1659234a6e30b21ffa2f3fef6244aff319b1b45))
(br 117
(br 146
(pk 7 19 0xee8f4d58a5bbb4241b2f1b43b88c24b70d17d10946c0f9608e2a72e7e0db4e641b1678f5923b8824a228d50da461a63c939ec32508d766ddb3e0539943636e2822501d13b8cb94152302f3e1235ff)
(pk 9 34 0x23554e2513eb737b6caa9e859571e4efbacd3bd7a4a1b9b9266a4c64564729d279612c93791c23df123557a9233a92c65369fb0df3de476277bcdcb1591cbef93d2489f36227c978240cbf9de4baf479668ca16c32ae4a9f868448e3d53b7c5ee5fde36e2f113bccde134f92c4bb8e48bc49608970988d557d1524a504f5a360336b7d3f1363636b13180c2f113d8c6a225d3f6f95924c8ef67bac319b2f8bf7115ac58117a3826ad1b944a325d7cb018c4b3124ac3138ac69b10a3397cd6ceecd0bd1d4e559f8c62a4961f2c12c092bc5235d61a8b4d368a9ada7edf11924c9cb49b3fbc865686a083bf2c8b2bebff03df2e88ee9ff78d421ee21af59df826e3fedb38df64b3712fe4e18f2c4cdc7d46208d0faf829f6ab716dc907bcbf904dea1120bfc341abedc46e72cad1ed28faf887e4b15b4840a7d364e35150ccfc8edc487db885f4164e470364d9327d694fc95cbaa490ddde36a7e7319454c70404f71273b46ff8d9dee59276782345455e589ce5d9e1b2d275629dca71124e0a1f6042186d893fb887bf2778f609e28dc09fbdcb11f0583a8defe108277109c9af57c8f411e3ff18324c40a3735068a49e5))
(br 158
(pk 6 28 0x6b943ef3bd26475ed237befaad7a5982a5126926535e44d7c5397b88d74a0a0fe271ea4575cc921b90c0a560df33ae2cc6329f209145e9b)
(br 162
(pk 8 28 0x2f35ed6f82ec304d163e639044b75fe26a8d7c9ef5194fa2e8662cd75a6d8106e60de915eeed628d35a6230464b8305518b777095363f3b9161bd1b5c7adea7deea37680f0382c527c2b7cd421982344b98d4632f122d38c660d3dd394a71ba08319d4d588654f3e9c6aad71a4f22979362f26c7ad9928bc97458eae534d1b445392b955632adc14a7a0ea32798aef5c9063463ab662172a2c3648b7e923a2ad742dfee5ee26b955f4bc2fdc4d90375f9834c5bd856a531f4d589d460d338be423d799d3f47595f19d2bf9f48b543bf5857f5bc6e2353cdc525e61bbfdcb364bfb7d426f27d1db)
(br 167
(pk 8 21 0x2560926a76f9be27ede6aebd4be194180fadda35b323a42771454499e26b6574bde22d2a46595d134422b016df768f29b6691688460dc0c8a08cbfc530f344f0ded9b6c73c6838ac456ddd5106e38d260ddad706f6cdbbd947662b133c454b722a51e541c4adba264064a34b7705bc4c77698d82776f8ad41c4b9a33860ddc7ac47382c2ea9582dc586df85f2c1adb6e22b195084b153609bd81a46c44985)
(pk 9 27 0x3bc9348c2545220aa71dff56755967a7395bc572472e4dd1aed9c9067788c826c92464df10dae4513ceb5137dcd2302ab70e23cc94a2cc494f8a0db9425ef5fbd44cf51894d3e5e094491a574c89d33f6e24974b94651539a86e3257891734e5a2acd250a099e10e4944ad75c653a29cd15056ba4582322337100feb83fa8c2310c8a50c4cf4ba9e4c133d2b37bd82a7249924dd9f208dc5ecdf5555a54fd3e3298ce9fa25409b8af8ac928a3d9244cf2888ca264823714e6c8cd14dbe97f719bc6f6c10c3f05c564548d3f947d5493aee310cd35e4d749e71d18dc1a6702beb846eb71ef90a815698caf6133eb4abb7de6f43ec1031e8bcd9f328cb306e8b30a8d837e32464baa283cf8bda6dc5447939e4b0d9d46e9b5ec564f72b5c1496a137b710542dc278eac2b4fecc0a6516e94247bf5c25b3698f29f12ec14dacd4650c060ffea2cb36989d43ef43e7d2f22cf46534d6f5ec8604635aeabc938c1beba88af6cdb12914dd47b8dd17ccaa36061ec868b63e78edf788a652cf2c36cb703fcb2cc9623e919ae941ba28d1e295242436855e98cf677e0a8cab9bcb3d66bb8d04e36cb1))))))
(br 105
(pk 6 26 0x267a563ef751ff6b828cb342262dc67c570fdcad35e8b2b146a11fdff2e24a22dd55b0a46f71905099e1fbd5df36c126f02e584fd621acf49)
(br 143
(pk 5 17 0x1846a358a0a911e9dc5e1147a9c2521891666cde72fe9d7ae9f)
(br 155
(pk 6 25 0x1f4c49ebd2ffd24a8f4ca32b15cc760b94595829fc7531eecabed3fd4c2cb1e92f34fcc4c772aeb067dbe09133f71334bc594463046e36c2c08fa2d11e906efac68b)
(pk 9 34 0x1b604cf1fb6d8fb96babe42a513d97a9e2feae77f986e9f6f834f79b0fde64d9684cf56bbd3edf31dc5a62e22ca4f61558b4bd110be6d154fc14668857ef0473408cbd897a26782e3d0dc5c494aba6d9b3eb3c29c78adae66aca8ab15e69209624fae29f8ae21af53fee2512895da5ca37a1797c4cf3c7bcf377993719fa4f2da637172d815f1b8fd8f099eef3df08c837d4ffc518e48ba133d1ee58d7ff59f55a3d7784cf6e2271aa458a433712467d124b7f97deadc41b249ff2fbc6d216c360a8dffd677e044b8abd31aaa3d71e94537e2dca34fac2526d3f3ec92cfbd860deb26c96160ac6a3927d41bee208e8fdc4b42b8a2d9a32df551b886fee6e24a3516bb26d8437dccbacebb518843712a28f50aad16133c11acad716e97e8b8a5936453dfa73427eb037dd9abbc128848aec4595b8f29f4cff93f8455f0ebdeb89cd859a3262ab165133dcad2ec17a97893f4c5ea8b799bc65821b84cf630efff08d1663133cc42acf9b85958f996133d5a5eff616daf617d1bd5811eace6f29986ac371b)))))
(br 145
(br 146
(br 119
(pk 9 42 0x27c13d31af732d675d97f091658f4f97c42e3046364fe5ac0b5c76ab0b77c9fdbba046cb82a05ef6f22e9651686c6964eec08eaefe843d2e4799dd20dd2c9f27c2ff8b28379f2705a57679d2b3cf273e09d324ff0861d5b610cb5a5c9e32feeed5944ed71daac21ffdd3ffbc0f8b2cfb793fc43fa5d0dfa5be941c1695ce11b7cae5c6f90c9719cbb8b5b4ba6ebc5975ec0dde9202d4a60ee2b2841e2cbf90c4ab3cc9b795ecb27712f4bc5de06ff3be4e3e658b2938b2ed93ff4d460ffa7c23513224cc087bbaa0e9139bb524a6274a25fb8479e2ca15d22d20464433ec0b0575aeb3c5777978594bc8cf738cb98411a46cb852ce4f5a79fb6ab0473f93fb5b046ee15afe05cbee974bb1e6a2aead7792c90463532c9576d2ec085b061dbd87948d440dd7678ad735d0d4157b031de761134480cad2717ef20d529cfa6b692ce62139df62b13473d2e79e230d64405a7f179dc24b424c7df384dd23d7c05b4b871033d858fa9879b3cee016232fe34bcf388395897791367e29a4976af71748eb73dd76a444e0a7707f25ff811dd69777f5b474e7be7b92a3d5655939d2eedb2ce5e30c6a433b908ad1b8336c372fd3c96c23b3f0f)
(pk 9 32 0x26e461b22b5dd6c578b82dcaf34adc5678259b5957b62c960bb58542db9cea2a736f93664922ca95810d8d4c086f458a0ab3c9f3229928328a7981c22b8b290dcbf40d73397ac96ed10c571aa7d222762b7ee9229226a7e40a8cfb0519a737d37de608860d0ac23b8bb3e9464366b6eb60aca30cef783f83b86c3ca5d2cba5c5b928bfd2e137ab0545d7ee192d0bf51fa1b25c51be436135b09aea3c258232fdcd4e310c1b5ad77abad82272b8643a8f2984cd6c574b36ed0b6a8932ebb5ed1eab458193dea1df70d69730c298f95cd9cd8745950b61aec4e26bac869b03fc7aad1fcbf864cac36b726f756fb5ca66ff29478213dc4eb17c363b6b90cc3ca6feab17c764661aca2fc89ef36a327ce7b8f48612cbf67db36ba3c26df15d36c108a1adf6bcfb047953a6cea5ff8d3609dd36df4fb9d24c627e953812b2d11650aef1189b2a9547a219d0f2be40cf823a1b02d2e09c172aca096770a294e1d5139a9e4b028aa7ec5093526c6c2d6374816e93fde5e0ae7739b084c27bdbe5501fba486f5953ce71a7b99cf52f6f8ed1ee93a17c540a4b3f59ebb0f))
(br 152
(br 127
(br 99
(pk 7 18 0x8c0ac2be31219eb3cef6f033e486cec21a48f21baca1dff8ab24d947d187649bb59ea36054e7477067819e2315bfd14b2ee2c0a892c24bee93181e1ba84743a34d95fc45b7bfd86aea605d2bfa486fae22c6e73a3886492b13b7174843a359e606884635fbd143d605ced77f86ee9046956538ce3d70dc8eb3d257c92767c45d5249ddb)
(br 83
(pk 8 26 0x4516c724332cc6bb29d4bd193f8eaca098d82319e7e0b63aa608c482da4b5b39cb41253a29282ec09662d9f1f6594683dffad1d6751c7a9d27fe4a6658ca3d1b8cbdb07ab2b79464716b6cc7a5c5386d655ec353f7886e9f16505dffb3165c0aecef122d59ccb2398ddd748fe2b2b68f539663bc46b3ccbbd5a5d44c7bd9dc77c5917cebaa76f046363bc93bd9677a8ae98e2d75a9d8cbb3ba28cb75ff9f231dd8caeb32c6e7615aa207dfe3ba97bb459d97f5ecb22b29b6d3ed2e3dace5941e3cba5e9)
(pk 8 33 0x6984c0989259f1d8465f1c8611f1a5359ea29fca346dbba6bbd5b89f65f2cc365351b7a490fa8d14ef4922aca0ad6fde46f423ad77c90cfb516db4b8f205f26370d3ecec798c3d8d9961363e10c244d6047a8e09771587b532cbc5c656cd73ac1dff3b8906f67846d2e43594d76f23e8ce717f0455d82a651d7917c1506e2453d2ed7920de1e096c9ae08e7b121ee4bc4d76f1d371a3307ac771a433ed0f20e4fd081b8d7ca8bfcd90690cec3713d093bb1465252f90ca620eff0db5d74ad8ed6707f45a70eb12f7e0b71306cf31823a21dc3cb243d86d731c90361611a151976bd9c12d76f06fa5ca678ec8a1a87bb9cf3e6bbac36843bebb6437fab026396456e31eace7709c7e9cb3023218f52390e898d42ed15da6f96058a53f79b210cb5163974d181f7b)))
(br 119
(br 167
(pk 7 18 0x43250f3d29f37f7d3b9da1bf8161ab1ba25c118f7b9c49853e62e7309d9c831c37589dc44f9bffc988b272b26f2ebd8cb89ebbb8939748e7fa942196843621da5b4b9f472b21e77c9f1a1c9892b79878465dc1197f1086ba3b8f8b2e95d86ac45a9f27046622d03fd723)
(pk 9 25 0x144c50f62deb1b966e837fa1a9c81abb7c8e4ec16d7f6d891a51f37585583d6f2e534887625ee23047f49c1b7b027ad3b2c8d47213f884f76c7d0f474f81e46ff20b6722b19c1276fd31fef15b0a98547b2712dd11a1e6fedf0a1fa2de28fa231c9d7a4b389c0b7d2a1b02e763e534fa8587eb642b048b616facb8ea0dfc4b232fd2a1382d4bb081dd0462d75e3ebd82307cfa133e1db65bc90cc53ac594d5f7bd45be623cc90ef273107f758b46e593674b821f88f127cf57725f247247d274c3c8f60fab02ba27305f22587ba4ec46c2b3cbcfa1b82b748dfe472db09a4eb82b7a8f492ba7b218ef597ac3e7bfac971d65b862fb2c12a276179b2e7633ac2bba49137607237494589765cc3f13645f8a0bc87ae1d837d73de4fd3dd7b30a4fde93a46a2d06a37f1c09dee963e3535cb58a6cef84ff79c8cba3c47d8fb7161508ed2296b680a98dbf9576193f816f9d63b5d7a8f688fbdea2c7ceb2b47ed8efe93a6ce6a1cbbc53fbae0ee897827fe3237bad965756d11f63efa5343d3f67a3984769278f7877d27d4759cb297b49bb2eac877812777))
(br 143
(pk 7 18 0x3e4430490f8adea629ff3bb70c61cd9385d69dda7312e351d53f50a3e8944ff55ced853f806274ca22f1af88d3514d8932c7535b31d85afde167fc2cfff38ae9f876fa0d8fb4c5ea3230ef8f611cd10e78d54ff27a3)
(br 151
(pk 9 25 0xdc582016347448f2d2e87bada6c139e736bb0c978bb40dd1e74726b69f9268cad7709874695bda06c9092bef0764b053ef131b0e19dffe569dd8fbc5feeb31b0cef35919f536c0a8d84432d13f2475233b4bd43687b048ef10d7f847be27c46129fc8b3561a50492978245a247d695f41a8979b255d4ffcea302bf3a5ff2462dd324fa82306e594487139ffc1a9f9c88e0dc4996e312e595b65327e91fac2ee27d6dd3259b13fce7d4a7534c25e469fd664d89a598d3fb0b1ab0a8475af2491739244747de091abac11c96070c0b75b1336371c966495d7def0b4534750e64609338f912efff60485ebee27fb710e79cb34da4891fda31a8bdeb8bee093fe6d3f698ea919fe4ffdec2e74a08fd49b926b617a6c2db18129f69a6c7b1cf7aec6d61965616bbb93608dde4e6a14e4aed55fe55d234fd861ba30f73df7958ffba25cc6595826384bbbb1feb3fddea3dc47dff24d1b71c545)
(pk 9 35 0x7bc60d14be4086c218bab2128bf26ea327ae6b90729ff98dbe3e486e0b798d5b65331969fe29f3acce74d8da6311974268acf6136e84db036e29b204ccff937f5d8567a8a2d3cd74700c73ffde30ffe8cdb7ca8acf51c79ae370461ca6d298c364fd131db881bf3a6d85444acf5940b2fc816e3257786c12594c9b1f29af6df61ff59e45d186e2ba868622cfe550188c79518f61b15c8b2471ff89564b731ceec2a34feef59ea273a6c4331b7108d86c21b514feba25269c59c0b4c09a750a451e2ca65fe4f9fac2bb788f55090c72120d98a8f4425c7fc835597acf7d735d1ec3924799c1b88eb2d691ff4476f45837bb30ce759543fe7fe19b2ec5f10d77f2fa2cb258567bd49cb38433db66c5611abedec0dc8fff5d91f847dafc41d8b360c2735e6d67b0a3d253c62dc52567a46a216cc75393e62aff9c1281123e7251d4674fc5759e92d37af7a280cf1e47a3d108d22c31659223fb944aea19b59e91d187cd1aca5e490d2cd7b47cfe11e28e3e891f244b63908e7eb291e9e91508af36d7c09d06dd6e73ecc67f833fe45a6b3d25445e9f8ad3f9feeef53b)))))
(br 163
(pk 4 10 0x8514be2b16592bad72cd564a3b)
(br 154
(br 127
(pk 9 35 0x288eb05de2d0e85b90e9c49cda6d2e7c94e0fe1794c1b3c7793b4bc93ea49bd82b3dfe2d78d58ff27e924d0836050693e1b55158b4e0868a96518b62295c13eb28a9d2625cebf129c8ba64f8ee08572ad78e7d86e59a2b3e48f4d8ac178b7ddc23e9fd3e1b9bc56fa124b48f29cb0f21fbe947c37556284c4e8cf79ea302a23e9154d1b4df0a1255ce74ea2ed3e95d3e61829cc43768ae13d63bddc924be8ed085ffd7898d8a27e9e71cea72fd4436078950983d7748f15546169da735b6972c9bdbe922facd8f82bc4862b843ab1651abb16d59d861b21884962baec55124519cbf46ee2aca7a321b6c42bb398e92c37fa2589fa40b8f43774aafe4ab2ad3f4775a63acec3c0a10e8cb33ba1ee99f84e3b9644d67be92c27921dd15bf4fcb9a6f23062a3c8dfce47628eb4ea1728ee5fc5ffffd3367e0decf7aa48acb3d705b31c4be506bbead0f6f84c769649dce4b92605df8f9fefab289704dd0865aa16bb10370affe51ef8ea73dea62c090dde66f4916e5c5568fffbae51bfd2303e25cc607b148be20974e3e62bed09fe453a1dd1443ab2ac57eb3c6cf39)
(br 119
(pk 8 29 0xebcd1dc2bbbd3f12aa5bb4b8ef9b44e7c085b62b7c77350f165f7d7b39eb9bff4511bcf98974ed6de6fceb8ce5b9afce591586ac4638624672653e63cde5ccbbea1a1339e8836c37ce3e17f2bf599b0f0d67ffc51baf939b04b2c0b15beef6970b6357d3ace4c4ea18fb5d3ffec088fdeeec50b66220eb337dd662fad2e87803e2487fe142d5dab18c918b9d75f2397d1aa7d0f2713f74cd775d8ea6bc2cb3559549c56d33eb1f6f8eaca8793f3f739df85455cdfd7b1d53f4fee769849c84392398b6c093f0978aad766a0e6ea7e352cc37c5e9)
(br 177
(pk 4 10 0x7fbea9dae66a89d69acf34c4d920a3931)
(br 151
(pk 7 30 0x3b4b716e24abaac4e2ea462dfee6a6c753bcd7fc78ff9cdf8e3970e23cfbaaa2ae56b9668f69e68eaef51a7f48cee5b95c4facacd51cfc37fffe7394f5f3ce573cc69191d3ed31abc4b7488adae39cfce74fa46354fe6ccb4554786668267c4b957558d5e24539969ae1381091fabdff9b63a271477acac566c9)
(pk 9 30 0x154696d1444e3ab673e0d9c988285f1b8d218973ec499ce4e25d3f3ed161b56bad54c4c34fd542566cd60c7aca2cbae28d463daead062caa34f28d4ec5488b435e2ef60a4665ad1f1cb340af3c72f109e891dee4b9f08383eaf28a2cbb631ab0e74504c8f04c4a33f4e915b45760a2a4dd68e5de6232e091eca75940c65c9d1413acae515c9e65caaab51fb90cf41a596ece716cc726c5f9144b6d4241c8f10fc4350573394dd7d7ac0b1650b290f0484c1335ce0643f873639d71466ce7a70f704422cafc9e6b15422b8e5673261656d90751a3c2cabf0d3d6ba987bcd87b826d9ec1a4345508ae06bb7c8e5178f877db29dce1b12d2ed70312e3c29b1c575456b9e88b8f874c9a87361e89babab89c36b3af6db50d7641c3b16e5508ae1ecaa4e256e50d8e48e5f15c3d4b31f4f13a8516b3aedba90c3d39c02d7e8a59576f915a3ca63463e43298ae32661eb90fd1ba8873617c8610fe4e61b7b81902e526df75c72775958f8431aa18acc1bb299f2a3055166b6d3ec7d3de2131bff8b29ee21cdaadb6532ae3ea15ddd29c5fc0d1e4f4fe6d570f)))))
(br 166
(pk 6 16 0x3e887469d2b36acb29bf9f4c75992c5655a360837354f8a28792c430e223ec38bb5dde3b0327bdddcdfe5)
(br 113
(pk 8 30 0x4b2bb1f19d46e3c27736d15c610d7fa2a109bd43b7b59ffca25d71997feed32eb38d28dcd1fc06cd9ada84e9dfbc1fc64ff1babcf2470f08fbe7c91cfc67190470b3155722a3508c49469b77a7fefe3992fd48590b4bc3d21ec772ca3507f559661189fb13a320bdfa6f33e9de47594c5ea65eb8c45942b35468585b6972aec176a2a733b923ba87f5acf3931847ffad709bd5e20a32c559d8fa1ec3fe0c5a3a421a5bac6a08e3f818683fab5679caa8fa74f1acf395110c27355942ca72ff51769964a093531b0d8a47878258825ffbbd447538faca287a7df4b288ca2ef611d646356058ab3ce4eb625f8a2735774faba143ba8928186acf63ec577829c83f8eebf1dea9d3f44e624b65cb3dd262fa64219683c3256a7)
(br 164
(br 127
(br 99
(pk 8 27 0x1baed8c98857662cd605ce1b8ee05893994d8f977be10dfe0f0ee36530871774ff119fe7f83c37d70868b3132c2329b9cfb6ea143fdba90cbb4308c9fa2db298908664d7639ec4ffc82a88eb6d56a31f3af235f18e0977047aec64f92e10cc76b82391f78e31da153f6dafc11a5f784e535f04ffb1f17cee4a55d3f5b53e3b1f6aeff3184b98ef27098fe77993ff5cdb02afe0cf55bfc258f8da288b2779e3d9665f7f86e25118b3c5247ce09c1eabc08668c26946231966aad22362acce3fd23bcc8ef4576cf)
(pk 9 30 0x7c2c090548e2a55c234f98977fe613d93835972160283db32aeff0939ddd46a1bb09f82c3b63b94cbbda5e7f88eebe181a314ced235752750aac23a21b528970deeea2624a1b846c56306f632776b7d9a11ab52303e33b8d3e45529975112e253df780f04b9c0f48c9c9f6332e25c2db1497a4777498c755ece7a7d9a1d829962acf5159d4265cc719f4b80508fbc9c3acb48cef4abb04e358c27a2c53becf3974bace8a22ef285b14eef3c6d4f89731d5ab38508a144816ec0b441a371e5cde76a2c571fa827453d877d21dbbffc26a8e1216e922d188ae95f1bce927ab09d8c0d3b32f4212eb76558dd6759e632710c41d8ac20fba3bc6e7fb2fae1e5c6f8ab52319dc6e96095774759a0b664ba41cba6cd15097414b35ec756d608906e3fd61e5c864ee302a1329a8c21a5a466f612ef58e8eea262ba13f58ef8fb6c13f26f189d3cba988da5c1bf488b67b5d65))
(br 158
(pk 2 2 0x37d750f)
(br 119
(pk 8 23 0x3b9fe61772e4fe2a1abc9644bfa6b6ad02bb58ab69921e770ddf6f63ebc5df5c77594595ae3aaf6d348df4b3be895590c78b16c8ff13aadddf53fb4c35d76d84f84b29677d21dd863fe32365df1f04673a441b33fec09f7bc77d33bcff4a6a04335c7e1e48c77cd19254fed3bd83704bbcd5f49c4a55eac0be2f48573b5b28798f58b2b82c95d2a13563ec551610d4e6c0b5c48dc34e9efe60a898f9a82e73ff086753ffb42db8a25da3a9adb5ddc0bf92e7745bbf91cec35970ae7b768eac2594ed2730a10d640a3d8d58a5359c233a46e62bb50b2ca475dce0508f7cbb06768dfa7dab3e8ceb38be386e297c215dddfe3555ba4ece90dc465949c1b80c11b12750b084f5dd)
(pk 9 37 0x2ae364f8332d1535bff77bacc6596bba53f2ae8a8974fee339fe782734c6eb60b4d22324a48cdaed8161578988c64f9cc65ae6b7dea33a536d74ff388a33be41bace89fa5d651dc5966a7f5eced291a853f399d05d8108b37de3b76b4bd131c3a4918928833a7e4c66dc6b283679e514d9d5958f9f62ca0fd251bd8754aef1dbd4d6ffc4dfd775084cd4fa3bd166dd6ab12f69d2ee274fecd3eb10d05c236cefff8a30b6d569f3aa32b842ddc9c91847c95670961521aedf24dafb14e613f6ad1f66b4b916760d0663b07fc26c670d150d41d9a9fd8108dcfde0576f5a1f39eace7034282fe21db1c9bff0461263b82feb13fd44d4ef7d6068c62ab22fff6daed913f7cef3a47d2710dea0606be7fd31c0cf6c7ccb55835decd39e79f45747d22c2aab7af6a2ff919e756298a1ab17fc140f09dac5d31fe34ec35d706f8bac167fd158a8b279ad8484d42ad11dbc0e6cef2b86a3701b16fdd1dfd2748972c8ea9f84c0c14679b69771ae9dddb0f))))
(pk 7 24 0x511d6433aca614d05a77285b05ef1e582a277bacb3458dc5763ea12fc544525c054aebba42f5c55dd1907c5ca79f00f19b0b511d556c3ef39994f98d75dc4a6a2ca9f062caeb4f144a7324a8b6042d19b834fde2516cebd75081f171a9179f3a25b1cc770539b758a80b12fde5f03318d575e7f4fa192d77a8d4fbe2ac1577ac0f1596635478193cb29dd3f0f))))))))
(br 143
(br 152
(br 118
(pk 6 19 0x625e63f50b2ae9f24426476139299c60d7b1fe9e064e10d76752313c45cb0d98c398bacef3)
(br 127
(pk 8 24 0x28a46bd8f65f59b04a291b179e9f61bfcff4a08c1b5103d668b7f89076c478b12f4f9bd8c5d95b12a5c11b965a45845230d94ce5eb944bef47389d8bcf72f575382f635d923cea291bb56404b9e9d3f7aaceff61f2da659bb52304e29b41d90ce3517c8edea9f098769ea10d0edbc91eba2c7effef24647a844323d88b54e5f0d97f09bcf14447dfe38114b963b54a512e045a531daed4277e9)
(br 119
(pk 8 25 0x77313b6b8ebd426c13b97f6728886d76972f05ce9368bb11acf1676f788e1791cec68f637c486d3ba7f03e352dfa5bc10d67ed1eb1f5795131179bddfc0f9de9198acef614fa4c5ae3be7148efd2b2047eecee76524e0beee6c218936094c4311d89d89b29a39bc56e7e937f5c9b3de044d8865616cada461c568f949bdde25caba78342f04b1779d93d36c2d343b3abdb5c18c3f23bf6977862f16b142208e8b1f3b497a421b085e0cda6b8449703cb)
(pk 9 30 0xe74fda6c3526d76989298c1760b7cfaed318f40fbd2309b08ee1e3cb520c4588c21f986f52f2615bb94d87e9175d451e599418f8d1470466323396220454fa86cc67617c8627b6de3babd445796c2596041acc3b27856218331da6b1f2f01878b7b9d489ecb22fe9d98c9c39251388e2308895dfcbe922c0188c10cdb1672c7a29a035fbe896049ea4a6c27b1e63be5b9c6a3d076235e8f6f57c8d44e0656498d18b15da2183bf18b6ea3db04be63dd9de8b768bcdf7392b97d20662591adec0ac861b238906cec3b06c31e3b4ed62e91273efb09dae9ef0d0898ffc74aceaa65bc5e66f4789752f5049d98c8f1da38bcbd938ff7ca9fa1ac2bb3a2f9b6b38d46f8b1d93c5ffd5256ce5decefff0ff5225bee904bbb0291f38deff3a72eecdf6ea1309396ee0cf9239786f47033b84c5ed36594eef178d31eb83d08781309795b62a3cc0b7f7f838889dec446638c70c179b))))
(br 160
(br 127
(pk 8 24 0x5f86fd7e30551a84b3d5b09b69e3175f5729f023a1df51163ae31f89cb353aedea4f31526c0b75613b01325592fefa115ec57d7748ee64243453fa829d22f573141f604866041abdebba44ad7db139dcd7c5302273b9d83c3ea51d17eba9d85fe121d3bef166604beb386390eeceaf52210c6a858a776da1f446f18dd2e732e0fd4bfc227d1bef414ca8e28b2ee74acc4e5ed9d811aede2434da21b1f77bc57ae51ec64bb2bb8c563b508b426c725697092b607895489e356deb)
(pk 8 32 0x30c0ab776b3457604c4ab92d9ad88603d78b1a84a8cf34a2225eb39814433a499d7b65575e3e192531faa55dce3d84312eb0874e329263b440a2b65843758edda7d11ff48941dd655c2436aa24ce922c47b6d92c3cff03bd82f253beb9b7c61d7c4935112ac8970a9c52fa91313ac7468ca4316434ac0d218a2435382f219a9692b66f03458ee1f30a6ab082e2832926e57dc2ff3b15b513177f2ae0bfe6b2055156111f1942bc7dea3b6090ca38a62eb8eb6c4478bac1b6c3b1a3a4b0f4f188da4f608186462f9d760a8d5194c09d9261de113e44cb126ee0893984778f97b1de73c4c5070f08634bb1deb3af6c1e13fb4d2b088886598dae76286dd65916bbc3586ffe9))
(br 151
(pk 8 25 0x60686aecee52984a510dbe6fbb8da14c55eaf8e3c2553d631f8fc230a5858db5959bfd4622216944ee715a8dfe931484bbe10c931d46ded0f565ab8b411e0407dd9570b37d66a32effc4453d6558db9e2e06584bd862b112ca8da663bfc3615b3196603eaceedf112eea99bfed5c3636fd75b9dde353366eda45c3fc504655d153b7fd367777a7c6a368ecdec09648f2223cab238bd1e5337f5732c1e5ec86aa3686a07b7823c2eb117fa45f2a33a17be8d1673b0f)
(br 162
(pk 9 25 0x6a4270acc7635e9cde2ed47855247547faceb598a68cc27a5ecde05531728c51b0d5add9a5981e246f09c5024198a0f47fd1566a4703f6c5eb18694d8f93dd6628313aec69a921b0aa3e613b3222e74c705eda1a8dea5f52824b697ac7e2eb256d967ae27cd876522791f36379d876a401afcc73ad98e456a7d723e1ec25153a4c1d9b095ef6c13e679b2d641df116a7ca58249b6d4e398b85276c4f3c25c8fae2d4a1d04737464da2eb3bc4563b0d4b25982e25d82df769377a39255ede275b616cc751bcedb8108b88c8ef33b94917c50f66547442fa955c51bb3b5b49b590ada9149da6c3443518313d364724db655cc4956d319a80c2b4f45dc6db22e8fae066da14c6350cb5d65e78f273d560c859fc0a635b9da9fcb755c1d50f88f2c15e9cf24cb74febf2a8762331b05811a97cc4ab96627f505b259186688a2ab21892a6b350f39ec15ea7f095177144c5813b896b8ef8caac2479dcd9c6d7db2f5e29b0327af78a0f2f)
(pk 7 19 0x9b37d1ddc5c3ba2eb30cd823cd3ac0832ebef4a60418ed0a9322e4bbe2555a8fccee1975a90771724c953607fe0c78bb17981b8ca584ee4992aae7f9be257631c2f327e12640c15378a08c0f59)))))
(br 117
(br 151
(pk 8 24 0x4890c1e6132ccf15896b714c686c0580f9fc4ac62fb1f48bef39ca5327ffafb097d51e63a7f05c241fe05da2f3aa301c5574af3cc7178d421c7a33cee79e253fa7ea325a1f2339c3a0f32804f4c6afb95eac25b9cafbeb23f8fb1b23c4c6a068dfa86eeb09195488f23cc73b3e2b136438f9f612dc0aa7f0790f6f8d5577594c1c58291e718d76ee1ee0408c869b4a4d8862611f3fcf81e65ca253bbc4ab86b7436e7758abef9cf37fb45f2f2dd3f8c8d29925d3993ffe25d157a8ca078b4fa4176a1e9f3ba2ac7c9f2d4ff7d813ef710d6c24434fd150998604e7fa61ae08a72479ba4d8fc4e2de427841361e51231b71a94a48bb8971411efa1edc49a0fc3d26b7ce57d06efed9f68c5a5dc10269549d70f21fb88dc6ebc4e6916f25b8c83c5fcb)
(br 119
(br 163
(pk 6 20 0x4d829574540c2193cf405851676dee10ceac29fc2b333e17d3fb0c92ae3adeb7135ecf3712d0ce0433cb03cafc791d85150d9261e796334410e8847e6d4c5310d3e3b0f)
(pk 9 33 0xc108606e3d297f73b9610c4cb7168490f6fcfc1d2193c3687a3f7111f249cfbba177f2611b04c724bb19e51af2478162d2dc253f9b24bb82504641288d1ed6c245fada33dd11c9d0f11a4447a509a3364d9ccdb5f9d16d3988eda41d09b2e127b11fd0f6da52040a5625f7917fc7c15cdfd1970ec3fc41aafe2a0d6d7e27ce0a9a1446c7ccb7d2c84dd770bf4a5a61618e944b7963790239c3c4e3a9658255da5ceec7d1572dcef10fe1d1bd4c6cdb0cb6f608e97fbae772c24058b75c250511ef8674da082332b3f026f8df1d930f0bd51192515c78284cbf3ed3f3b8839bcf5c642afaf7610d98c266c8e60b71218b67c5d21e9751193f445635f02ee0b25be9f84814b7516f3ce2d4b26ffc122ae087ce476bee273dbe2d78dd18d7c2ae3711acf13cc65ba519086d76679dc37cb0bfdc4933632e583f8b4ee7a7d89a34dc41d134a6c0876f449e708c94fb6e28f4f55c27259e90f50cb70daedee1a27fbad8a6c69fba6e3fe04e9f755aeede4604232dc7959ed2e69f2d3e4ad9b2e2b66d0b65d2d1948d8243ed))
(br 177
(pk 5 24 0x1a69f39b1522a359ee56971e57bb8841e763a4606eb60a8886ed72c64232549)
(br 115
(pk 9 30 0x1e23d5e98cb70959e9f92a9c64ade73bff2c6d21e7b3963418ea2aba23fc49b55251583095d39634f39f8e53d9d238953ffa82d1086f5268c639665396124d554fc64e70b4e8aa7c6c26a8d47fc4a1ae042311e4636b057492c64d8d869973fc9ae779c584fe4d1d60bfe9c6a734df59366382a2ab3de2fb124379c64c6ff1350426f6809cffb48f3cebc71f7fe31f66910970ba8d7a51c959ec51d3fc4d547f04afe090d41154e74f822a9b4e784da6055868ab66859558fcb0b2eb0d5e9add53bdd2a9541b849cc4d369ad5eb7519c12f4f44c5fadb07378fb3ae594f67a87ca1e63c0a3b3f30c770228a9c2475f40c7e55bd7a9f672d9eba278de6f71046fa519f23c3dd5060a5cf41a1ff307e4300f8f040674aa93065fcfc5364b6da861bca4711c06f36da3e7c4fd53afa1e90caa7bdc421a2a1a09c16d91c75e26456c0a32dc53faa40924633ec341fb2e3dd59f72dc62189c4d03f1a27135cb03e51b2f)
(pk 9 29 0x6041e68a4611cfc9302638528a7ccb62af7bf817b3cdc526e8c71b046ba34c55127aeb6d693028e48c49265132eb26c156d018357d6d32e1ed9e516301cfe1ec9617382f71799167c17f1f9eb5d68f9da5b8af4bb6d799148672e1e08dcb1edae1e85a185ff15eadb81289913e8a362882a6cfb354fd3f9ea0d1e7ac547f094ba82e7dbea866e27b08dba837945a418dc40b5f371bb3e05034080f020d08744c20f9602aae6394dcb10db88d944fb28c7bdc43604c9d2f0a72fceb8d8515032fa46f32593e3672993ea990f636b9cb11978d5d65ae721e3a0e793750f60aae498d06b719f855d1e0d88c28c79f9dc3b7a6b649f16d81515833e78cd9247714166e8531cd6d36f1604231260b18b43a4f321d2284d8117c6d9e821581b962f977713a8f21fda7721fba92cdc7948786a7d1e9e6cc766c3aa613397823dc8a0bbe854119ff06b72473c0ae88f6282cdd11466dca36a7c153cfb1349fa3d7a9f35b1b24f897449570d758b4e8739fa1e8a9574f9ade098dce4576a5)))))
(br 121
(pk 8 28 0x1b8929de9fcabb0db8b33ef68a957549f123cd962159dc7cb15a7eef26a9a562a444b3ebb27a8cbeaae748d4f75822afa42b6173b961353f7b0779086a2dc5b6c1c7ca309b2582c5513ecbe12233b9cbb3c1a064e778504d1a12fa632d27f489909a135264f12c8d3e32a8c149f10dca00bef48d8fbb46d1a51aae74a61b4e59f3ec138ae0b317965309b4b9df710763292f0db8e08bf0a7711d7694c3a79a2e35d0992a8f6c3a72d2e1182e5157526b6f54a1e4e9236098ec2baef4679dc267dda09c527f715192fa7fc3bef63dbc456ba9facea4bf84d76063d13aa9dd822dc081f94fe8965d1be57790a9455b7a9261690c9f6303023a23bcb60ba4bcfa0e85ff41)
(br 115
(br 122
(br 180
(pk 8 19 0x30576cf2478cab928a9768f2c350ba468f2490827b41ae08da388a34f810dcb85d82e58484dda53e04bade814f9ce02bbfd8da5e798356bad8fb559b974f36e4669c88760aab31bea3c4342a051daaca0e8e79f45753e211b9791c7f09ef068a2e3e5a3c42b834e39c89823f05c1bda24e46aa515eaa8c9e053e7901e27b6c2bc8c7115b2123ae84b89e06ab91a4cabeb0868af66c409c7cb479f6b3b157bff)
(pk 9 32 0x26d7b1e5f4433e778fc9e5533a1655c4691aac3981f48d224769a2a230bd157598eed591b4f1c080fbaa250c9ef34b604bc8cab2446eb23e13c0f22fcdf4963b5d01e8e17aae2302d0b0a3bd822351457148f550e3b600b11a46240a3cee205493a269024989761d592dc6217d319cf5501e29cc234894e15817684c57302ee7da7c12eba1582733074cde76c9274fb01e263ee444fa2c5507ef36d04127874e32834a7aa677d31a458a136f2dd54348c4315c0fdc492efe90da279c45a6c46c09cc7697d1099028a8490766316a8ac9353848473f0abb8d0ba29fc6569859a3ce136cca769cfd431834f8a71afc7453aad58ec422b6cde2919218c47d21f7ce13dfcb2ac7554437d39f669f4781b17fc22aabbb582ba1c4c623e054fb6cd23057593f0baac32aa081ed34fd36c0bbecf))
(pk 9 30 0x22a61f38ab4892355a15ef27af528944601f2bcf98c1b796ab92264ab023ad087ded2ebd768be3cf9942fe11d3a7db3f13f1d8d2324369adbad7af1605153180f97b888edc45a4860f199f2287c9e1198db88d1ea4716fce9108fbdda55ce7dc463a78c81ec50a259f90fdec36324f09559cfc65ec729944f6c3286d5b1baa8e5e2831c693478d1cc0df66d93406b2197b471a5eb019d01b86926591de955ddeed55195f8dbef12defd41b5b63706ec72589af71dfad3e0b8cbb523a2516286a45eac17784c3ae524f96d747ee2a33bc4b2313ddb1e32c50bfe0279f714106e09dc43284323f7957713bc48c89443c09de143ade49079de233b9b8cfc7a7f8d1368cd8341b44260a0d4aa362a3c430ae0f347961ed2acf4fe516e3228fe329b8850f7813755fcdeccf397824106b9648c095c46253c98aca3542522a36e31e131b835deee59f3f0adfd9fba2f))
(br 122
(pk 9 34 0x86ab8515c265a476ebc4ad91dbe07dda635ec2b29b0c574fcc613e7134e76076c1726f04738aacf09305741181e05be73308ef791ef74842ae349f8f8bb81fa4d9bcb4aedb6ab2150f78fbe91cfb3a0dc6cc6ea0e25d7b811c465d5ad98f21199663271cd81e7036e8712b6636ff8981ed4a26ce8741986db42c26df768aec145474fc9a463995dbe7de713a50576f9a3f440b7425d8c431b974933637ab621b7ddfd3c11b9d3f891571e25c472bb7ecfef167b05451e6064694b44fc27dd4a7da45260fe8fe36d29684610a4afe512b7de5824d972ee4bbddfeeb793bd81c7cb26591df5e28f1698d67a6ddc25e04f763e0dab298ecde3a1d8f1bd6932c53fa086a1a3c46bf91e8e75b1925812593dd046e5a8acf25dfb38354a15f2ffc0a8277a6dda2b94d237fa2a3abd923df09a7e6f89e91cd368f2b672c1af58116875cb25d1289584b6db317cf249acf2f061d5c92b6f3dfe5fbac6e6f9d31f219ddf40aa69f853ba9e3b42db43a0529b6eebebb57ae5c5433a58197f09a3d23b889eb39ce413b8d47908c428f046065f24927459e4dec91f484adf1e5ce432398dfe2dc10e891464d9e15c54ab1793c26e92fc9612ff1d7191f6d3f39f719f)
(br 163
(pk 4 5 0x4653ba498560a2a9f)
(br 167
(pk 6 15 0xeb72cc7dd6c1219641bb8a44e582a7dbe4ae9d727c36eb8f07bba74e5fd27d05ae94b2537b82eeb16818693d4414666c05d74b)
(pk 9 29 0x24b7172c572dccb60af58544327bb44e2fc14c869349a24e21332c43df32c6527159e3b1ed8fa38933d37be944466dcf8231d9bc4ebd8f31dd2ea0825b898c939b74806c95326e88b494cf20532925cdb60df0d3f24b6e7c24a3cb087d20cf6f88c9323e2b8411bbd1fc5a125ba2a0a08e8835bea69faea093e723cbecb87b536bdd3094d828f2f93837c09bfd26e282774da0404311c9bab27786e64e5b7db63251119cdf45111a9af6416b9d37cc3269f796e94f902670ca5110c651d2dc9b8f37c1b6ce6bdf78f26fbcf4fd3f742790f9649bd0b7b41eceb6d564084c0d6d27b5ce627c08abbb82e904d9b4913f26981408de79ba24e1b1f098ae8ab021184a7e91db0e25d2ea7a7ebd768363d82b73025a6040a9fdd6d924d4e6ccf63e9153156931d5ec499381a7fcb1b774b777cf89376a3c76211d298f2278e93523be3ad7ac1badb6679022739b795ed3e10ead23d3841ac29f2fb5dee06c7d76bd43ee589ac08eaba965d233887f528be046371347b0515902b3b7e48e8179cdb499775c92822d26fa45ece89d36130da3f714b)))))))))))),
(br 146
(br 139
(br 180
(br 99
(pk 6 16 0x34d69878bf44933c68fa6eb696dff2fffdca73c4d5d6197f5c539990f118076fbb8ef851f258a2d)
(br 151
(pk 4 10 0x2e70aedbe5c8dc1e52121aaaff)
(br 183
(pk 5 13 0x38fdca621729bd43438edaead6d80c5bb795a3743a461a23c19d83cf70dbb)
(br 173
(pk 3 2 0x77f3cdf4f)
(br 157
(pk 8 27 0xf59b8d13c6adbd6f76f379fda86c0b570fc278d1b81a9fba857c1305e2338856d5f084b725b1369a3ad3e1f3c4970a4aef7ff1eeee7a7b86b5877f13edae25c8eff604423b1e84c36ec10fbbaf7c37a78ec575d87ec31e5d2915ddfcde8f0fe2c6b8f4216b45a46e316f567b0cbd75590a86e592fc0da5bf758ae7348c7e053ec2f2af29182e5b8373d86787b81438ec10703f165393dadabb95bc2b9bd487a5337a1ca7dc187b278570f60c6edf12d80c1f10735a86db296f06e2156a863f288ae1727ee35690e0c1bd0fdc760f)
(pk 9 28 0x68f24ceeb353c1189945ad3e3a838e19a6d70baa8a67be8f1442173d3e730fe5fa66d77b89d0f8f63d08c18ed2734fbddb30566a3cee43fbd6e66a1c1a3d1754de0b8ec65018dc7a9f08c4d02a0a5baac9e87aebcf3a23c6ea40627f5f34d7bb334e86dfc98b70a66fa89a998a9baebe031d4f30c79fbdf0da7ed44b7c10e8f8ea3d9bf9af13582ed76dab40bccc06b21b70c99b9e039b98546ed74ae2a83f7ff04647c3c6f1ad9de1ef7b684c5234c2b4b5dbe3deec7b0fde273572e47adc878ba80ab7de7ecdfe605fe0caba20f085a6fd9cf08c253304f9bbbce60badcee3b44a4388cb9e48ff231bc74790648c0ddfbe27a6612af2067c37edef8554ab33ba0691bc414a7347eeea9c4b964e65f9c65702ebbb65d9198596a2511261efff80f27e2907470229a4637dd24776109be1f4dc0d3a523b05c1a4ba789e1c59a2b8ec19eefe8f1094c8e25cbb3a750eca477020759ba7c58de9b884bb84dfd5298eb7fde1fd601))))))
(br 176
(pk 7 23 0x6fccb1e574a56e9fbfc8e2129ee229f29564463c50bb57711ed86ad3ba7fee5ced85ac39f397a4aa5e1e45fea0b54dca3c96eaa1baeb14ef44062f1687e273586ecd74be8b748d3e2fdc5458aba29b78d85355dc49ec3179bdee75de298b747b6ee41e7baaef80fc0821c32dd7a771e5740b235180e66e9628b76366a4475de23)
(br 186
(pk 5 19 0xd36198c07055b5229fcd05169cf6296e2b74996a2e5ff616045e878b73ae1e23)
(br 154
(pk 9 30 0x5c93d7a01d5a2494dc2926e9261e772a97838b6607ee72bf63cef8b29badafd8050ebadf51a66d31e5239f9ca5a73cff01c919d77aead50c930096e594dd56c5378abafee77bff6c9f02e6ffaa6639709a7f6cdefaa194a8d569ea3860046e0aedf10333aa47ff69956a69333973fe8c966f55a7ff648bf70b2ac92dfd517dafb66f06ff5d0f541a8a7d5aab3a03fa4f8d9562bd0c8ea3037c317e8a8c0a97e9ff735cf4dfe90377585706a29fff3791d4806bf0b3c80ddc554fba0a2886e5ee2ef86d46533f13327d50dbad743b8a210f2d76f86e13138b4521b8f44249b5c1a17fed35182c7862ba7fc92375dfdb4c99cfd460aa2054ff338bd1ea65d2993f098eb05ef5a7aa5885568f53c3f349f9775c071699ab26becd51f02db4cd3c9bf245e5b8ad720f)
(br 177
(pk 7 20 0x1f2bbd5812fd3311f1d8377bdc0f398ac66a6d386a9ab94cc72fae2f94d337ec0e0379a79614cce62bab247940169f2fc0772b66734cc183fef74b0219a371d833a8be0f1c4618da05a16c28794dcf0374fc5)
(br 166
(pk 9 28 0x13301a0711a661c4a61fb5fbc3bb906ffb05c633bc6ea2a5763bd37279487ed9b0dc6bb6d8975c88d45afee023efc25f291318e3c4fff037118d88f0d94c7637f0b2fe1be10fc4643eec7e4d728b3b8ec46bb0fc93558d04745ae2fff8bc1e0461b8f3a439ca1e8da7705d239f39e4fadd8687204cb7f82f7bb95e33e2b8edc6c303a16a7612983705ce687299493eabf7727fd5a89af220f754bf78bcfb969a8af5220389df4654390948e8f58139eef05c817eccb998314d8a525f1d5ad34f80ea89f07f0e5e66e32aafc760c55063af11b03c2ed505d3e632ccab33fda16f7a253b5c0f7897e38a4648ff26038bf53455c351788162662df5d370545bdd5a4baa0391f13c0fdb003aa25c074895f94d7ab0d5a551b54d03dcf0c6278bfe35ceab4961adb6294c364f0183e3cd9c3cd9bb90f3b98c4604677a2fc75b5fed980f8fe54d4b0e28788f9022982a2b54c298c0353f77ab0d3e2fc9e119ad0f7d5d7bd5018de1cd)
(pk 7 26 0xeb2c8b4b92f9f9ea3b9b98d4406d62db9087dddebd16e1b91fe2bd3198fd6732cb0214f083c87a9289d288ee6be88cb9e52e714c5910f7b682e77dfa3dfb13e6ebb72b14c774e5ff18b3ef777b024b603a4475d6cd5dd7)))))))
(br 117
(br 180
(br 151
(pk 6 18 0x370cebe7e4c1f252261809ada7e12747f83c37dc73c080790ee435e506e55fffa0d64b344d4fd2212fda46a63348ff3f07a4708fb524f8340f5071357ecf)
(br 99
(pk 6 14 0x1bed9d2ae047a03521a7eee80e1ec27ec792de89b64d0526a0ac7c3f0d85d746d605dc05c03dd3a0f9201)
(pk 9 31 0x7446879dc264f0408f5c60e66205bf0da6aba2b9e6665d6df8e73c99ef840831c4a499b7d770230d032309cbe9e266034f7a3e6a11a461b6fbcf6147fa20a74f263f7454c1b269de484f9d718860d444d0d019ebfc5b41c06998464f5109a78e776b37c1aaf8dc08cf79253db1a87a40c3c87856f996c3817f8dbc317dcf514f85cdb7d8b5220f0f24fddb3c027b87b5a2d06e8f61db0ae4d5a3e87c0b8fc3dc08b21bb0229b6c3f788f5bf10787c6d6f3de7ceb1ea9175bdbe9f48c6d031e468f94b05553c0dd8171a3cc0b783c219343491f5b14c105cda1b64abc8ea38945d62dff13c375d80f408f53f3edfea73086ca6c7dfebb8f033bb155ad772174289a7ddcada1f8374785cb94f5e8da356d849dc3153c37068ddc89aa2219bc067aba8b0fc6aa42bb14755795d8d5ee1be080f2701e06d64781e756e18381a27aff91e7a397612482f86604462d43c0bcf9253f41c495f1b96e7d8066e27c375e9ad819249154a5819249c1c930dcbe20e6b6973eca60c34e923078da60c3c92ee9f8483b82c0ef93375dd37c363d4faea66eb302ba73dfe910fd3ec115d230780f5b94ed8b58a01cd)))
(br 176
(pk 9 35 0xe614cbce9df10d3e48d7f7f93f631b0ea04933fcacf5b90361794ff9118f7518cca4f59e3d0e868f586b960a8ca632ab4373f62f4f610bdac36a7fe9fb9198cc0cdd9aff0627f722f02356e152ef5239f656f186c72ea9a65b6cbfa7c56335d297543ec115c1756ae45a06d2658e9029f2dd070d237facf07852017baeb02e60adb35a469b81ecd29ab5fe6f5cd106c9372ccc28cf239adea81ae6db5366879408a6bf9f51c13d1b6cde6b2b27c28a6a3ca5b4fd8bd06c08861bb9479524127e144e6b4fd532c53a21cd6ff6cf01572996fa914791db651a98484c169c399e567a162067cbf9474e0ed1a991c14534f8af95b647ca9a9f37e88d9266f53818acfdd69cf7a3e912dc5fd4d45d52d23c711f47b6ce929899964737f067a88cafc746786d3e1c50b05918f26db358b58af72788606a30e25fd3e1b7d2051f330a7456783f71)
(br 184
(br 161
(pk 7 19 0x2faa36b0425eadf1340f5d174bb5544bf94c37288a7741e512fdc42f6d92c672fe1b719342ecccaaa7710dc6ae360a7bc5867e1e58675a6aea4b204a605b94d6cd5350f5137af827a46740a8bc672982ee240eb86b3708d81)
(br 188
(pk 6 17 0x304ee1a6e529182bcf26e6b2407d10daa22f6cd235b45b812ef48376308fcfc8217fedbe01)
(br 169
(pk 5 21 0xd403c0fbe3971e807dd6b725840d4e99e1948bd0f4fde782b9e6884ba45a01)
(br 204
(pk 7 21 0x179cb88fb4c172f548ab76a6ba40f5f84c0f54d749494c07c8f6cd351a6e99af5041b9a9cf17ca60702aac3cd35e97b3348e7c02a33b7f4f9cf7e3aa680ee2f10cbcaf97ad301d261b3b97f1dd7aa7712ea9bc4db0780f1b899ae9da5e205cdcad0bd1314374b17a6d8071555331e98a0a82e00dd19c1771266d6cd36336c0e7a9a9b897a7de3aea7)
(br 68
(pk 7 29 0x18bbe132c9dcc6858ce055f8e526b0948b6c070480801d31e419ed723e0eeb94f55236cf0cd994ce5c135a4651fb9111f61b7d0b23bde660e948e5d1eaa47ee869afc0b00aeb6ea687402df19d768ca729a229c3c1771)
(br 186
(pk 6 21 0x534cf66df067897698f200d18795f853336fb4e7c177127c0736805dd0f25e1e53325b8c5bafdb61d010f24d17bc46c1e6ab18141e36c0b0509a7f5d0f61)
(pk 9 27 0x11f17c005fecf22f5d06e18284d7d5346c964fb19b74e13afec25223e7c3b5a7d1b1d2bfbe06fcfba0d4f1b30d9d13d48bc41d7af47cd6df060a530197e9ea8c56d9e5874c5306e7c15865b83c6b13e4df7d7c4d3591e1b6f24e3b61af49d0ff27964d5fb3a6b29ba5040637ba45e1b1b40dad9ac07be53079fe6183ee8060f2094d8c0b8bc28963d2986feeb9824b2931beb14bf03c15bec369ae9ddeaa787982f47c521b40d3e0df7cbfbc4343ab717c1e919dcf22997fec17afb5879dba20a7cf4880ea0e91877f673d3715d447bb37ab7c5eba3fc74b47d38853405b4b8da25d3750d4754963d5d36745b62f1388d9e423e1667241b0be74efd3975b3f6b717b14a6d99e4aa62c8fcf2476d29f6c13d232fa6f5547b3538bdd226ba7edbf8fd9e74c338bd0b29b67442a691ff673d7e3380e05522d36dae9acdfc47c03ae0d6b93ea45a9b8479f098b576f700b4c67033d14a04366b17a16bb3326722a77ab5c83557a3697c76d9dc577fb7cc11b9ae06db5f1b7afee2fcdcd995505eaff04d7dbe1a9e7d4cc9f446cea80dbe7aba67c9e99834f4f20f6a9cb93ea4ffc1c53afd135c9a7486a8602c37294f89a02743a03bedd0041e87e19ae1771)))))))
(br 188
(pk 8 34 0x5f09750daeebef3cbdba0a8719f00d7f664e2797284c2b882e55f36f5c4301e0ca4d63380e8c07c7938958c1055813c98ef47c2ea2b89712f24e2139d1f5c9cf45bcf0e95f27a83cfcbaaea47541d3e8f58c6aba2fc1ee53cc2c9f15a1f1fc4dc198db691b02ba47806bf9f6dcba84e664ba8d8c63c727ccab7005ccde4c7482aa61cc7572ba0983c37864d1d2fac09ac75b3016bae59101d5708be3805cce88a43d17fe9786c5714de86af1c089183eea7e27ca4bc52755d21e2f4f01b59546ddc1afd3ecf9741f6d2ea1ffb1cd8cc094f593ebb3700b31a6e6107a085e9b9de88b734ee90463e052300b7d8da3a8918da9181079e8a65a0de29dc5d0797825f0c0f2996e0ee4285e350dd3e25be01)
(pk 9 26 0x1b895a9180b54ee91d122cade2a4bf97c35619e4aa376f85a4fc2b04173a0127f742f1af7161b8d84363a0f05eb7d70793b8e8057447db348f71ff289ea0a0b9d15804c6d75d5ccddd2244f2be77d72fd4677077a91b7d745648b58e7443bb88d6775d8eb71e9371d306e3a365d3d4ac261b0d6e2a3e78467fdd70a2f405ef41a33d23319dcd6795d999e7bc995575ea2b0379e48d101a468fc5055279e0bf5c5fbd48d44bd356f9e46b958e22ff4d8436dc414b73c983e48aa31ff2674a5aeb90bd72154ec118ee80e6e286a7711cc14680aa5dc5f1de907174ef8ba5d2f36ef5b36f8adeec3241e010ee7906f5c3c83cfb2aee249532316a049b93c3572520a8cf53b05d22d00b7cee9fa082f06e1a8cf2393c5e3bb8f2a8d237a9dd440d3f395243d2747c185c02b92054ee93a77c3b232a8d3c85e69a9c9e776fee28f71a2deaa2f260bc180bd7395be8fba6b8a4d7ca9757d630154ae5b890474dc7a406d6a24b1cdaf16dd56e17edf5f512040593f5b9e4c1f6785e65e439ece461544eb4368fe3c7067a891c79fc753951fe516e40a1605429d3a61accf710bdfe99dd39e7dc56b89)))))
(br 119
(br 122
(br 154
(pk 4 9 0x53496997e730992cb3d263c42c3)
(br 158
(pk 6 20 0xf50dc138f1d902471dcfb212e4714fb7c3b2e42e1755179e1baec8cab204a7249759fa52fe4fc5392918a678e131951e49af89a02c024b62b)
(br 155
(pk 2 1 0x9f85)
(br 151
(pk 3 5 0x2311aed56c22f8f)
(pk 9 36 0x1240155b94c29cf1695b5e2ebab1cd7c5a2b8eb0b2313df6087d775229f9979df24ff81347b0aaca6de7195ade0c8fd323d3f29d07084a6be569be493fdfb91b6d3ad7f80879edb2fc9ad295b5753f15c5a017fbbf352860f780bdb4cb5bb9b344a47cbe5cb7d255e405e198c730100291a52dca663d9973fe2d4887f0768f4fca669e124614ee92fa47dd8de930e399a93fdf3ac6b9a2def421010ae07fe963f8759235dd07438da0baa3fa616accf3cabc310a7ee6c11ccd5be2fc0e01c05f52a470214c6b6e34fd6e0110ae8d52316f2522948fff43d108f9797f2597e4b5da44dfe125b2796912fcb91c2615b361bf69f841df67b93426d0701687668134f4c31bc92784d7c9344490a47bedea3021ba9afa4528b714a5eb3dc0a0cbc23d6e9750a4a650f1d724ffddbf09a7a1ed1b480abfa927e41c9e2fa18bfed88f5319dea2692db674b9df14c04461e2f3c5b8e24a8feba233bb7d5724175148c026fe68e80b4fdff3e2ee6a7dfe0088c4806e31dcecf3d4b0c377a80fc3aec93811e7859186dba23c4b8eee61bb4cf2636c96cc8e3384d2d91ffb13c5f431345723e7edf303d6120111e6523a1d41c02c119deae348e89f62324db6ff2b)))))
(br 157
(pk 9 31 0xba73c6e5c9e0aaf9f93d99bfb4d441748c6e5cbf8640f9e17538c71134f72f288bf3e03b0c388ee1679f8435fd9eb565bb7ca60b729c9026a71e7d92c8fa24baaf8433e9188c615b92d9adfb43a460380b2991f036e86e4791e239f249cb8bf1c4f523e51533ecac810a499960111fc5b8be8b0c021b3f48c50711f8f1d91cfb1590291a8a7c280ab732de2e31e4e7805233ec7127e5d47b9d58791b320cb0b3f27c96d30d8d479a2c349dc40379f885a73e79f1640d68bebf06b7e05804cb7592767822e4a1dde0d232cbf673c0b678bc5abadb9f42dbe2b89a7d8167e49996016e3ae7f9c67db79f70f635b0fbb04b2df297134ab054fcd6d70da3ca7741b9091c6d8ddf5befe7b9e8ec68a47659a18abbad7478ed8105d5d4b25a0d6581bb0a5b4fb7e07cc3b607f6b10743e134a67d9afa4360dd491c09d0d9613f03a7bbf89e7a53d70b7935629610df8dbc5330efa7c1ba79960dab7b8f60d6b2ac67df8ec171f820eeb03e34dedf7782ee96050f9487e1b90c15cd61be138d4aac761a15d814f8b14a1d82530fc11b08af81278b4e31859727feb1e78eb8dcdf8a58526342b8be3969d98240a461ec7e32a7d0e6f6598132fdc1a5)
(br 163
(pk 5 18 0x1a237487edb1d69701c6411b9815754cbb1fc38834148f8a7f4ba816cc029f)
(br 167
(pk 8 35 0x4a770c4e777ed226ba78e5c4303438cddb27982e9d731d741b0e6fe278173e3364b9e6dfb813d7016268da5ded89ce7ba50f166ba4c4b0b035d792129aae84c6e73dee0713d05c6034d42535b1b837df0d5d06c3cf93fee61a4ccd73e49ae35039e44f92837efef71d928cf5b8489428ae2d30cbfdc45d86fd24101c040dd9a374405d72b3dc9237531234a1b3224694ee130d0351056e2f76584b24e66b6d86a453e065d8734b2402fd886062d409dc0724c73324f51052fe41c2eb)
(pk 9 33 0x7908c17438ae2d23b6d87440760522b6ae88f98208ddd2273cc6fdbc4cd2ddf9355d15d8a60c1fb980e40bac57303bedbc21249558286bd67779f8447f0a231df0c5a03e570d0b6e9d7b66d89a21dd3d249a196467da44ebcd1de1c55aec930384e7b2f24b67d846918afbe3f1e8bac262d438ae50c43c084af88152944775b7ecf01d118daab30f6c936cc3f1a96f864f495375c29f5b0a83ada59398f4a456912dd161ae99f8c8c2234115377ca693b886fb5e49767e124116828dcb25b9cc11b71eb59e0589f94f7114f0976cf2f92808c2b705c68f949cc8e3d605829f89a1c45602c02416e2876bb2c25a20e9c31c46e9127895870e43d117cac91b9e609a957dfbe054c2231bf244cfb2f5458734fc9efc1af863737ecf2de4b7e52119f6341be7948d67837ae02d846e4f35cac17292dc5fc4724cb0648bb8b43a829f84967990537f719f)))))
(br 177
(pk 0 0 0x0)
(br 81
(pk 0 0 0x0)
(br 93
(pk 8 24 0xafbc6a7e132d2356f2016e2a18eac084b344ed7748518323fbc37f512ed81a7a863b10c1dbee2c9f631ac067a360c9efd80e52ef3c150f8ca02d4547d650c0b549ea2eb4fc5733b92cffa120dd1efbb89f7340fe4931f8d1fc3d7d8e999f1e4719a94ecb6997519b55022114447f4aa870eee2431a5e5ea0160441c244605b96cd67b6cae1e0153ee450ee52899dcc96e23b09e51464f13c18293fa253ee208f148f1e46cba2b99dcbeb34c84fc6dc665886010e2510a956797f62b7126a961)
(br 95
(pk 5 17 0x6ea2346b7172972fb551e8caa1fbb14a5c74db1b478868b0fd81)
(br 115
(br 122
(pk 8 28 0x3da58f3d13a4836e2b26975205d6659bf47b8d43095149138875496db23884063b1a8b2aa49240c5f9adc52ea40b751ed1fcbf846a18ca4b6da78e30d4a37093544e95b665a3c7a125a46501c7f2fe476ceac4d0184a118312f2ba8fe632580ab76dafea325d212d54e2779089add4829fb71fa1e8fad9e838aac4362d50603fa3b2a8d1091ecf03a0eaa4a8bbcc6f52fc93c6a1af4e38b2589c8e6d92dc63710cdc4f4ef210bc7db8dea136083245453f3ec02ba7a23334ca3e92418486d5ab09526aa7cf8514ac31dbbda6badb23884add1b48428106c5a5d496b2626be98d3e11b710385e3660e4a1db61b80d3cfb4fc4d24d9eeb2b)
(br 157
(pk 8 23 0x6e3711a26f28f4729caadf7554cd3f1b5677bb957d4dd4dac09563d4710834db06f56ae3c76178839b8e28ca4713533219b68f1b06f1645843bf1275adc433335587b8f9563705fc59262f213c496a93e48ff8b4cc860c53290a6716ad55a7ee50dd546c25aad71d86c42d344b56999f6343d93defde27cf75a2b53f15a5e53693984609bec1c4bcc754423ef7ed70d886c7dba8f63c18ff12ef10ddf86495c645d58953c5655c7c17a79cd3f6b846638f2664309f167a17928d06e96dac827b6ead1fdfb08c2632884df9347bedbed28260750c788d0d86e352c894ea39701c439f8fb12a7c79236db2db880beb)
(pk 9 34 0x1d31b96aaac7290e9162a664cd4b969267b32b4934f0572d51e836d85507f426ab7286c6e21c1fbff807ae079231a0848133e4f01c342971a051ba4516ab5d0d86d4f15a3794e51306e932ac79dfeb5dea132dc3afb27aacc6558f1e9961d19c36faab1a0d4932c7a1310d39561c91a20a1e9f7ca0ccd05490057ea30b00b6d81c3f71613068f50c1befc8ef72aafc7a55db54d5105c53cf5153ae9cf051a88facffee224c668c1cd4f1e885f5232670e79e3dfc987a1b8dba6483727ab600e0b836b603f704f6ffcffba775e848da014a3664f5bf785f1e4e04ab01fffc746d45ae9feb7cd398adca0ac0967acfb3f178ab4ad9897e86a7f678363f67972884388e5c7d731eaad33a29fdc58115bbc945e64ab19bf4f73d2977a82955286cdfa7ba5d626ff8f60390c0a23)))
(pk 7 26 0x6981b8ea19c87ad3eb684ba724ff999bf2fd68377537fae413a2f9d70f0088c0b723fce9938c05ab692e56141668c805b892a8bfd1fd336bbac4305c5f0df7ead50c4e7b1b3878c97925b891db633810bf27a412210501c6494cb568ce1ba663a411e7ffaa8d6110e35ae0dde634fda6c08462ffa6e27ff4dd)))))))))
(br 134
(br 154
(br 117
(br 118
(pk 8 28 0x117be3d10226c1cbf996c4de3c9f67717e0a893b8436ff973ec58bf40bd5d67d99609491326e4f54aa4256b58257c02ffc4ff38758830aaa1ac9ada27e759e8fe7936691cb897f7780e32113b1e0fc3b1edf99633be4a53c18ff3cfaf8bfb1bb0a3ce23f548e9b497ccb04c7acf23dcf9a2117eec667e5511d97759f685ae833d763222b7c7032fc9cbf948bed640996110a73b45710ea784c42930863a12329f8152f14dc8bf8f524de06ff3ec9309a7e2135fb85e566f844797e74f604425235b141)
(br 101
(pk 7 27 0xbf2973b95ba97c3a674fc651634ceb79dfef9e5c624d0eafb1448244d5b46422cd85801128a5d968a5c9bb2e34dd4038fa39be2901210c8980ddeee8f0c5ce5b77cebbc0cee8f55f908eaa74c5acf972902627ad72afd1dcbc352b)
(br 166
(pk 6 27 0xea8abab923e6edf9ddae21159fe34de1327c6c3a0c7effdcf091595c86c23fe577b8df9d5980e048effbbc07520f2b948d749ef766ffc2c1362e503bfe36ed679accd2f)
(pk 9 36 0x358a6b0fc5a2b99763e096eae7238b49d1e00cfc520d548caeb7c57ff77acf168ceeba19fe471340719668ce4f4fdd62d85b7e5f884de3d1b7369059891063ccb971aa8e4785f27e73f2635c120892cd45372c9d61a0c576fd50f2e75c4137465bfff134ff3fc4b13787da3cbedf6fc65b6bbfebf8f9122987dbed6211cf1e122fafe3253b13d7cb8d8be7c94422cd10c7aeff8c9670b2aa3c4e5f2fe219f9ce3ff9e3cc7753a31f27be45747b15148e21378f5dc2e9d5231e9644e339020b885a69affd735a104d7ce52039f6ad088751d67b3412114ea6e1179d3ffca212a43c99339d710481c23a2bb9ffbe21aa327fb10e94cffe8fa067a98ae884e8dfdf4cbcfcafc87d7cfa643287f6c8eb9ff4fc0737eb817f314535883a2fe84deab9ff7797c8e21605d6560ecdc6d6ae0b819addec0ae58f87e6f5101cb8a7cc53f13a87ee08915b6133597f2f8938f2047a18bd7fcbfa3c8a65c811eb1f0fd3737eb9bf813e41bdd5417159dd73766b8a4048f325e2cc35ff3fe1f35eb4de770491d0456a29f29e5))))
(br 152
(pk 8 31 0x53295eb7e498152cde5c96bb4932d6784db61151009acee629faa86c0c9e8f758a403e1bf613479fbfac50a6fdfd030d53bd40617358f23abc4c613ff3fe7c3506bce0382e59aec48184cd69f921e4a601110a49ecf06ca73a5709cbcfd98a498fff2984d3f77af7a4ff14fefb8c0926533a5fdfef505c26e97b997467491ee95532dee13037cd182e5552092fdf8fdf3ba4ac061b5194dfeee8a294701fd53e5bc24c4a6ef4f1e86ca75d5106c4a1cc5de0cd61e81fd1ea9e740b849791e85a8bdcea9f0bc1202e4888a1892d36cdb2bf49ce29b0e2d3f510d9978a7ba960b0775f98848373f2f8f2f54be26a3a913f46bf90e5e8f2984ca3062fe5f25a3c5a531793df4749c07ee439593ef79baec3a471a43)
(br 157
(pk 7 23 0x532ac36ad5da1e4aafed56114fca54316b0d3e6b24cdec1615eebacff324fcbc30599619d99f8f177ce452883c5144632582c65ae359b862a2016df384464a620ea182ec08847aec8bcac35179bd76321ac547a6e433b29f6fd3710dd6524503f7)
(br 162
(br 172
(pk 6 18 0x8e474501c0355b6eb3edd88eb3115ac1dec948d1d409ecb059d910eb4bbf724958077645b743a43edeb8f2e744e0ba9c7515b5cc16d9)
(pk 9 31 0xe93cc171e2bb7c9f7717aeb1f1d355d954d39ef749847c6adf9adaf916748769c1c3f9b1e8592cee2180e8c23ea4fc9af9e5bee521775ef6d1b6a6e5dd45629438193deea778bf1c75534e7837fc335b65e5be2b91d535ef6dffd73947743ebb7517b04795d15fec9f6b808a77653e85982cbf4a3e6ff6d7b891d655ec975cf3059fe8abd7be6ecccb13ca48a8584509cd258e9cd8f1780b10ae886ab728044d5da16dd4e847a2bb24bb6964e7bdf5c3667d1ea6298775f6c563410d76ab4792660b1792cb39a537bb5c96c0a887228bc9f54a678b05aadca23ffb27c8a2f122b2f8353b871178aef3c75b2f7f7544255d702af71dd2c2b8939a9ccb1597db7d933617246ddb525774cd99267d7688db5351804bf1091dae5265bdc47478d0b346b6804a5ef430f24e3059eea6ec99a02c0ae884eaac6b84aa6bf60548fa83804c17b342cc35f698b34428cefd9086a6a99a8a5523e51af996f7182f6dae51d5c91581d8a45965748a219bcb33ba8d563595b148e167fd46217a81523aae3c04e74d7a6ff9aeb26f14df51eff2b748848e5989f57b622956ecedd398a1a063cb1f609ac5a0117b058dbec81b94c17ee23b9447c43525d6599))
(br 167
(br 92
(pk 9 32 0x87c24ea447aebc92b6a2db50daba3c4e3d23e6e069d4f26f3e29c484f5fc6adf69a878f1eb6d2362965b2512b2edac8224a9479654457f49bf4825244e34d93586deade41735b2094a33ceea33cb6c1b3724ab635d58375cb2c514877b26cb151e7aebaecd60cc31aa1c176d9cf16aac47c2d4f2fa33cee4906d7fa05d86c52ca4744e535e4c5601a47ff1c2eaa7120baecc5a2fdbf8ea4f97f231cb937a2db08ffec368a715eadb764754fa9e493eb2095109c893ee7872e06016d82ec502a919670f9c6dfd7658a594909905d2a68a39e06a78741b6c1b3f9a496ae6ae77e9249c7a2794f37ad24b58339d522b5174b0587da2bd55a0491f6ce6e73958575927dcf5127e4407741702515ed2eca88ad4e5902a2bc96db1334c552ba592384c6702a62a2124b1e8e73a2fe9c4e3d0d19dd619c1523d2d44c483d950c3ceae3b2c17761ea4cf9d973a6eab6b96659e9085ac57bf)
(pk 8 26 0xee136b8bfb5d3c4f4985f99ec8a9bf4ac6b5f0bf923ec9df5cbfbf0f25fe89d92f84c673058814f7b8a725860714f55a4805ee799f0c926135152621590f8bf3705c8e774556926bb027a6ac9e1cf45a284d5aa67d6b26e8235914bb3ed9102ecb0595a56890649e528f583512924f764936fd5ae515dbebaeb5215c5a35d7122fc711f0c275d236d02df8faefd9041750dd248a2f38c30179709d98f2016e99b85faac261b2bc9164c9c75c8e73c275345339714d267cd727eef9447a251339565dd74fc7e69259602e2d536b8797c9aea629cf88faac42ba02479599642e8849afca6fcf79bf48931386d562137f0b11f6aeeb50db6a4c8a8f82514a6745a07d56db1d54e0ba7d755a2b1f70d6429a284cdcec916490588d))
(pk 9 30 0x414dc4e2b3d448ec34fc02516cc4947377788f9b2432499cdff59f5471e6d949d325dc21a98ec90c91e959e930e6b0eaacde55a9a7e598d2ac26ecec9f6af9449ab4fd1e0cbb4f37eec9dd1e0692b3f5ccd39e61f3bcb92cd7a7789cd8a9194a33c910b2a7e773c6bf3a45f2dba9a1d39d3f14ec996a4947d9b23779acc56c9af8647cf88ffecbd488091f3f0e7cfd865984ce6ef35f4bad4582c92126c904d6d72b2ac4b3d5ce531ea45de02d9791a008d06f651cbfa2d565fb2f202d811ec1bf5142ca933ab4e843e500d3a4329ecbe9d45396404bf37f593195e5c75060ed5965bf4fc824b294f26e03ecdd01a749e5a57633aad176c2ac869e452b148dfa2aeb7d7aa26b168932c266c8add927bac3adebba304b7c2656c7b77922a4d9359bd755aa1a6d22b5db6e1c4b2cb7ca6df818ca52ecb6d82c0614ed9b65b4a5bf86741afc71e3a33ca6fa06bd91195370960b3ea383402870345d701896249e6b32ca3415da1dae2b12d82ce7b6e4b10a4b310d568e9b4bd426db2fdd65fd3f4935b945627f7))))))
(br 152
(br 139
(pk 9 40 0x1c7c30612635071adfe53894380cebeab5e5c968b09f74ea09f738fce09e1b4880bbb86a461c3baca6c2630e24b6a0e02c5760be8f436f537b9e03168ae1b38efa9f93cffa0e63b04e780bbb21c95fb7aae98da6233dfbc29eb2b5c8a5fe01aa86c52fa876d9b576f9519c7e338fdc06d6a18ad5ac203164f1a77b8ea13d6fac26b2047b4fc33fdd6c627b9e619d7a9c7de092d30e4588e7138a253175979cf3e306ed75ce095da7d13bc27a48b10771bbcc65d060b9021b2f89ffb04c23532a9d5813f611fa88f38d4c11de88fbbd44f7bb0ae241ab554f4aa5f378f5e21bc50ea5edb2aa2c4e23ed9849574d50c5ec54397ead7976d91e96f73a23db6a606d06bb3586b6d1fc818f3c9e4d42ad05c60a7f3bde7c1dfbd27ece360f39c7de73d4549f49eaadb1e4bea28f2b02bf3f1a858c906db68ff06fd9bd7635b605ee52a1e73ba8694ab3f318bc298338eef5093c3f37894f8ea88087180f74d6aa3a6389af53693ce6a731836d9666077c0602590e9ac7e2301891ea4f1ebf69f05c241c911e0fe80dc7154199d821e61c53f70f28752a1805dd9258af713405b4c024984f9e05e8ab4632b17987d6e911)
(br 115
(pk 9 28 0x9cbf8cadd5ab89a0cf9278beb4935b48f47b7b954a3622f6ae11fa32dbce74721d7d826b1bc6f3d8c0ef9dd42b3ce75f17c49cf0e2ffd08a39022cf22e845e875f204c49c5947a4ac51edf481312b7e4deb6b1f55065c867c0bebbd22f2e12e864b8dea475932ad9e111368c1e8c45fdfc630e8eabcf103fb102bebf90c5f2517fe328f9c27123c823925ca48f5aba1c0cbef2f54e7408d80c069ec37d5c8bc6924219388109491b17ff673fd0866717d7e7ec27bdee875c9df67847a40d9667724aca21b0c676fc5ff02f90041acf01888370ef7277d450eeaa3cb88c0225ee65b6c12c4bcdede435be09e33179d1600e5ff8d4632bd485efbcf7ece74e208f791e435b72477c09f70c9f88767955be1a4b1105e2342c796098b0d72c09170ea31391cdea2f5089a916ef09618446bd2560d98806d897fa32f9bfa160b89ceebdc3257ecf12f778c4490c451af7279460ca3b3c23d6c30bdd568369c0fb115c9378bcf42c0631f06fa8a95ea035f6280e7c0ebec9514460d52c8bddbe09e93b9effb38ee43be093c0cf3e1d4622f498c909ea3062227844ac5b70d4227031d4c77882e05eeb7cee85bf611ebff)
(br 137
(pk 5 13 0x302121151aebeafb025e749a8236306fa82316c27ad09f50e9e1b03)
(br 121
(pk 9 37 0x1a93937f907f62a1ca60ffc535d0320e7fd0c531159e43d1fac177bd41760424b9c078111aeb0c12c4945f1e6e0b8d6d66eb14ecf075068b738461cf947dd974bc964e4dc0c4926eb39b0ab6cc6bbce5325609764b872eaf8e2dbcebb3181b2f2535d6d9f64ac406e73c83d36a1ce663a716dd5e86244020fd40f8231afec0160d24a61721c171130c0bb18cfff0242252e7db4ca6237ca3dd62f5d92c8fc095c138df710ebfc200a1e7e088f436fc77ec7b2fd86c7cf5aadb7d23dfbe73119d3fa33a131ce53d19169674f2ff5a6ae4b21df761df8bbff7b8eac16da2d45d6c2b97782ef543b02ee39e2c5323d5d62c5f0688aeb026ffbc46138d9d3d5dc945f0d63e137cfb8a38b0d97cbf3bdd824353e6b6133b94d8273afd4607ffc1a0d274fd46b3c026feab8cef1b099dcd50fb0f4812ff5f6daaa3d464f3159e6068bd5d68b2b)
(pk 8 33 0xd17f73d1b0be4fb8f3028e2fe0cf26408489a4993e475f11d2a7e60588c4048f56d9e1031e5e39e6e0ba4422599298d46a1ffaca7575c677f48754db6870a340b1f3ec233bceef3ba8988048ec203f7067cddf22ca5e1f9ee433780eeb6dd271a99ff0eb3c23f40c46de5c0cbf13bdd1fc92be26896f731f9594219eb09d71b6ca6b943ba5f6ec0b288d3ff73597b6c8e875d5caa8f2a331739bd8159ec308a8a3d162cbfe5608b93fe1100ae4c45eb297e6f22c6877021d87c93ea2ca5639cc5b62ba33581d15d1ece77a93937bb43a78a2e7a311ecf090c7bbff17844175deb)))))
(br 158
(br 172
(pk 8 26 0x62faaa8fada4513b94a605ab34d293d765980fdc0bd6779140feae4cb03421a3a9605ee28d7f0651f5b9576d705594b20017bd9347218297eec91401055306d5896b411a31659f81b5c4512f5ea9d96bd09d1de060468c8eb2bdd6d0d0ad3d565d0ae5609ac9549d9fa595db8e1d3d565459d9a31596556bb4fa094250ebc388a75654fcfb2584c1b5542e3116ac149fa99dfca870868bfa086a554df5a29005153ceb2b15ab2fb847595423da8d0eb6bdd564a1ae571c0114c22aa750ee351f64594751ebd5c77663edf6b37e59506867640755426592d19e637294c26594df8717905b315c9)
(pk 8 27 0x3e89e71e7ed701059fedb361a453f25b729b54773cbdd0e454a0a0b355cae3904d639710a3c761643ae4180c7280f7a163ca4a8c4d20aca00ae47948dca681c7d25ecaa8e3a2b94b927d58e3d18bf81194fcf24a456b9a6c3843c1728e3f4a9249d148a4abec93dee5950ed740ef8063892957a5e4c3ba8fb2457b84c149e01490353359be278ef64a6833e0310d5653749acd33a238d1914c28a65ed9a3dca2277845cb41c51c974b7547b4cbd41358ea1659829d927018896572b5c0b123e92494dae55b59aea474abea1d5f3a4b25f38ec543889ae658b5566b38ed9837b85372b2805a4f2cfbbc5ec6129deb))
(br 204
(pk 0 0 0x0)
(br 166
(br 188
(br 137
(pk 9 32 0x9e20823b60d4fecb05de47b598c39cce1150aed5886be1e93ffd810bc84faa6f50d821efe8c0d2f594de2faac5751a87dc6b0d8989e0c1a0621bbc5fae7d76421d1bdc456b7a84dde0884d1eaa9f1a25db0d8375fa4a33dc3bfc576ae8b016fa91909286d4583833e8950c3f28f7e4f50aac2184a8442f5438eac17f9adbbc9e075415f7e13d26b39d236b93c0c69f412a313bd44243099ac9e560db35a6a18ce2b097b93c34226b7d620d090d99a26c143a28435181b0750cd6c35fe2b27aca74eda9011216bada4a5db7f550f89abaeca46f1558be276b9e8350c3f0d706272155fb836b4f72b30549aec49f08aa98d0f87ead7d0d5323d3c7d8f25db067088309a21394b7ef7ef11fd91b04eaa0c250f86bddbc2173b581a217ba90d917bf6b8da590994d1ebb379efd9e960b)
(br 117
(pk 8 25 0x10c2f84ba2a1f0663ff77a2cffd7fae51bf09cce1faf4431ed502a2aed236cda6c55f1794bbfc84ff48d7f17e650bf559a6226a7d5a6f10e8c33885cf1e0528e7dee4f8d40b6b92f782699f7517c67e50227bb674050290af5cedb253a360f4bca5cdeb972b6dde5611f5e4eaa9880b7d098768c56e3667916e320ed76eaa70846d72e51d5044f39c138365dfe63729d3fee8be38d97529ce56133b8bfd40893e53c7a46db0893945b69fa300d7c42bf28c5fc9eec8f4a2ff5cd7e53a133b8af02032e863a0e6b77a873eb92183ffa109d3bcbc1786f054efab966aebfd140302f9c1f8bc6a016beef255186e462fe770922a47443bb6518ae122748c560ac413d56287e42f9c5e6f53ae5816ea6b4f72a9)
(br 157
(pk 7 29 0x116559e885ca31d727a8ca3db38e1c6b2795a91b40ddfacc1678dca1b35a9ff17aedd28f0fc62039189a1fa1ca6d751aec525e4127a28694dbaa8c57558ce0dc636bc5812acf4f2619435ac0fc45c16ecb02c7c26bbdf8a7949f1b043c6dead15966a1ba49e07e91884197cb2e72cd5aec86c7b6d82c29ab35819bca660b50fb8608f421e373b5c1b05bddb737)
(br 162
(pk 8 28 0x1974532147a86743f1e80e8c4330517d2ab2af6c5f2cbfe8877dde2f2f0ef69b6b75194be3c8350cd63a788d4c6c0ae90dca0dec7165610aaba434d6a1b9474ea1ae3e7f86828af5c2f9d10df4c12db0e0d154e17c0fee22bb942f7db069e2ef4548c15e830d2aa1d7aad559d51748749a2977069791742518f37fb6bb37877dcc4563572fa80389ae555a3c18bdb69e1e78d538971350ec08da6b3c4671944d4397c854678ddbfc5938b3d2161f8680e74181a67c7cba9ead15b6c1d41d17bba582c63411461ea9218ab7a74fae5776d83fa107e9e09ceeae0d10d6d15982ca43f3793dcaa1df8432790474c17765b4c16e3508eb812ec1ac16453b8f49e87518868f061b48bfe1caa46bfdd23befd9)
(pk 9 29 0xf19f055d88609d98e80d4c3a8a04b664b9666b0558291291a98cf2a0ef50d92364cd9ac9aec16305850ebce73b9e2f8eec81ea8362989b8c56d9e988a55d0ed8079181b1a0d1348f340509b5db612c129928d3e8698e7c5241049d29b104a7da693c636945a1f1f3b2f5b14bb24a73ec98bf06cf9c6c582c0a59e50268bed242d7665cc760bc5e78d51e4aa1918ec84949dc872135e467663cd6532783159824f439ddca353eebcddd226e0dd9093b8d4826bbb305ce6081f209ad461374a453fe5ca574ae5cb26e73b4a8dcc73bb0976db5b3058d0e62ac8674393cd6db6130932ec18f23dd202ddc4a19c7a0a9486b04ea0141fe4ceedb91a2d5ff04dc0b5f84ff8860a12106e5292dbab9bfeca47fe47a78423d31dca60b56b5c56143f10c0721696ab6cdf4e14a7c0c266b318ce765f5885f9fdb36fbc5e37dc094f93d4202dce093cff87ee515812e97fd1fd93588aee52ef01d231945e21d1)))))
(br 163
(pk 8 29 0xaba29546773059ac51114f1d09b6dee91e69d9e5123ec89182f5c5653399233e8904d17a80e59b13b2523a732cd0e85982d23630486ba5ca3a5347824ee8f3da17ba8c165191434b23a96613623618d18f4bf01c56b2872f64a4740e2129b1494e605574d6a0e14a2055592613095e92e689616918946cb29cc5653f3c6260b2ca0a05472ed987179e3abd4b32ac2c62073ba1db72236cb30e2e343b8eaa1e50ed996547a461305559c730584e6ba4456b6ea2ca38e791b12a4c47ca62b39fec01c8a594c712e0ba8d8205541db33677aa20991b102e0a03c8bcf39a1cefde512c80e129187178a1c157cf1b9)
(br 173
(br 184
(pk 7 16 0x14fea2877b21313c4f71c42db24d82cde21bdcec91418bb3af701fd37887ae3058e3fd0a41097ae247a2b9f5c713f5eab6cab35feb4c43be1b3dc4cabd2a26f10d4871dbe37f1146ffc0d44146d0f3eb547fb5c74260d7e7e4c2546d74159460b764a4937484c3653e5)
(pk 9 27 0x290fc9c8c9fff54431c6a68dea1f94c43e45aaa35d886538b143fa1fb94a6bb47a6eec958aae39b407826f005bb21bfbb629a215a05ff9ffae7fed886bb37947454274aa7d52dbab11fb6aa3a219bc27d201d22bd0b2ff8570d81f525327a6e65dd24dc9ee3fec71f4d44efbe6f9220175447c6af3ffc77a3b3379511086d1e765be52e91e9bd46a8a4eb059372ca084347aed5641748180aa4a6415fa8dc954437650e1fb6daee57891f46c1594422cbfe2cad98301a7a89cf4372817b22aa2c39d09a845543b7f773c406f56bb82d4351459b88bd2165ffdf0bff5d90da84de65a46ad10dbedf93cbf81b96ac6bacbeeb909edfc6d7bb8e7d6c87cf7abc117e1d42229d39c7edb37954e73ed5e3a31c76ff4983b32a81a8a7946146f78bddb6dfd702f2a91c71c7ff20ae54c764e3fd3ff6c59110eb18bf443a4227a99bc536d8a7afee3068dc9be3636fea960b9f))
(br 213
(br 172
(pk 8 28 0xa60b467b664f158aa6bdf891149dca533787a1fb94754dd5653228306d0a741b3a26b7e6594dee3d27a2b8cc167d338a6b40a75159ac25b0581b453a292b1d564d37a182766340a764741bdd549ba782e45bb2ace3bebb24f228281b4deebb04b05d19d914b05ed8c666b058ea368e966d32ad1414d3bb1eaa5d9351128c1a14ab71db308a08c6290b72138eb347a45843718d8ce551315aed440c756980f465188b6dea5df292aca738149516520371d82c71fdc526a259bae48a55ec9656d817bc23ae17c773c9bbb20d4dd82c74a41b4b51127385ff)
(br 184
(pk 8 23 0x63bfefa774ddbf3586ea822423d1fe221b48c47cbf513a12204a71147b026b568ea9b059be767fc4e6b29f28867fb97a42129fb8e3bdf6c11451b671d1d539e88437d55b05440dc70dfa1d535a8b7e6f08a78228ae548d48263ed50a7fb55ff48d7e7ffa9d97717fb7ae7fb7de23569712e59aea1623e73d9793ba46d30da5028e2ce8f6a947ca6ecc72e1c406ffd0b12efc738e33844a5c7b541ba306ce5c6d513c877d4fd9cf7bac9a45a6408e5f9c2960ffed67fa53ff9565023545dd5ff2939f5d7523256985)
(pk 9 33 0x185fa33f6c1677fa2f8e39bcaeac59795727d79e14f16b8690cff3a2477cc6b912e368f2272cceeef5d1d49623ea124cfb693d82ad1cbb6625ef81f39e3389c8223eab05c793b8d5df53471fc4ba0a8e619debbe5939e0556d12dc70eb181407b2625de8e5c305efe0aaceeb92f66e1c7a9ab90163a75fd8073b829bee78937cee368288f84a6ffe24582d4c120aba1c54cf5c9fb60b42c753ba464623c2904b28173aff779cf748e62582535eb67e7d56983ac787537ff11546a4825d247fcecd19bfa4abde38eaa9180e53273bae76c594e3817093bff8865225a28c1772db48e88792cc71e88e5ce70138f4f0fcbebb0f7eb8e55ed9afee097e774a977956889ea67eceb059fb3a9dc5f594d71c72ca7772a3ca6524f35031fb05d65b6c1aa7b91f0ed3ce2cb1f4439fec6cf774f645582ae35df970e7d185a9c355113fe1cce9da452c16ff4dca67769854a11)))
(br 95
(pk 0 0 0x0)
(br 203
(br 151
(pk 6 20 0x861bce4a59318f5d97baeead9ad7098a1a97bffb94a622c7822452fc111274a108b782252eeb9)
(br 157
(pk 5 15 0x591bc79c6344c6a118fbe10c85b637fc68dca5597cad4aed0e8f)
(br 115
(pk 8 25 0x3deadf7bcef71d16213dcf479219549d0ec1102aa69b117e8c93050602b16f37eb4e77717a9f09e704b12a8525594aa744f6082e6234f731ff007c6c424be0a1aff42c42775111017e32ab1c366f6043f60891739023c97e7c5673c2c9f25d45fefd93e234613b9de7845c642379dd98adfa556f1f6aefce38f463133b95679165271089fce950b2fc42219dc7a1255e72a8980b378f61107bea12c58f9ae5c6957f655519bc35230458a1fb2098df1e6b94aafdb4c4231ff3fe1c5fbc4440a87016d9acc11c117fbe7fbb81bbf4fd72acecfd7b884dea25f0d9fe776cff2cc05ffd88849f1f9cce39ad80dda4306ab9c379b560ddb01c3874f603d33fc437745)
(pk 9 32 0x1b7b25982ee537b057a1faac42532c88f2a830f406426b62b6d86a84c6a8f9767571c1241c06c74589bb8e9ffe6f1147e7bd0cab3151f6471c4427ff98d44348a4dc1885e21b5944587165effa27ef88601fd26e1b0fe3cc6a0e2f8f9a0d7a73605dec1698da10f852fdb3064799dca4b9f114174dc6d016242cfd443beb2860f1ffedfaedca6f29a780e2a8da864f7294c7556b7deabb623f71fb66b60908f6cc72ea72716df389d7d9a04afd139d9ac1c47c79056f26f6feaaca7381c932ab16f9553ca74631873feac37d51febe0c4e457d23eec17b235d65f735e8453943368ea210254df931e82528258a87fe8a6f06eec454f0499c2698a16e527bf26bd0da8b4cb24b45f6419ffe3c0a3684f068aa0ec1f57baadb647d09ad9d9df1a1659f0509439ff0b7b97da60394cc546ab1106dd91be8c42875096d11219d))))
(pk 8 24 0x37ea82e38e072a9641c54e53be0b9b3205577db6e38c7fe2a69b5cc71ee9feab1e16467df771a6d513e7fd838b2c6ffec3a3e8f0d8ff1d6bfef9c7979e03c8c54d47a5d336e4519e7f9ce3a71ea982ccb78aeeb68705c4b891cffe39a9c1701cc612baa348cff05443550ee5344bb4e161df9dfe60b12ed32f8efd9ce79a20d2ad121c0ebd31bc4a2ee0b8a3bfce136e8c17aef7075aa6b623e8b19305cfdbb98cfdc2db37b825ca34207f60382e1c447cc1685c8cfdeba8c0b69e6928f94eb20692e24e6d36d80e8cf43b10e982c1a3d72af4240e557720ba5fe8597ccdd711182cc5ca1bb9)))))))
(br 117
(pk 7 24 0x2d10523b7e6b22b97022cd12fe35de88c64c40aa3eb17fae740097fd3b8d7fb0bc172f8c7d51e771098a231d58c1efd512b5c8c0ae45c8bc97f51af88d5a10e7c64f56251833026b238c87ac4de1a2be318fe8c47572f3c4e03bf6d35142c3467ac2185157ad3dcaa482ff)
(br 173
(pk 7 20 0xaa5e02ffdb60b4c82039f1e9bc5f91fb674cb12643efafd9dd5a3ad9e4bb418b050bc07a27281629b5c8a5265990232f71c5506a2f1b913cd4d358ce31e82ee5050937a7c749e08dee5e875160b)
(br 187
(br 133
(pk 8 26 0x4f05d7a0dfa45a2b0210f57029bd26e50e977fa60b6aeff6bb954310fdc270cc788a3419f48aa4b6b7d7a1a314701c3e8f0464e12a2550384e6406c1603c26b915fbff182facbd164682ecd7fbdfa4e9c610d9ae35327a844552182d4c199bae192b06978e603b6cc16ff3ad8a493b935703e522c770279710f1f2585bd66d8efb864d971b058046701d8612a2cd20414658f89a3a0df5d221915cb841d7d11a3ceedf7b81a8dfe12eb5f3959614dd22b1188661451d6d9a08ff6d7046b23bd105c23cf223729ac3515071d6c42cd0393e2453ff3029666ef8a7d75406fa6090c34744e34f7ce3064503857ae61eb0563bf)
(pk 9 31 0x7198c62eb61b345715589d4579ec2db01a792675c788a0aa3299afdc5b4466c98fd4dfd13acc66445478860352a37a6ffe80761965ee0ad32cdea2d7d0b88b06be771144ead15b8c430500bddb6df3ba3c25461c53fb047727e4ffc62148eb098d0ba28715bab2c8ae5fc240223e2fecdae628a5e0ae3cbd4c80fd237e6f6980e0c08c7a26996c306a35091f55848a66403b128ca6b6950b1f2972fc59bf51e0408cc4be320d166501fd439fb2c98a6fde13588c63aaab43947724b2c9af8b4ac8b3f40397f7cfda1cc6590a1203321b1e279bc7ac7dbe5f52a18ace33363cc3dff5987dc71a9db11f875aa2e960b011f118e833c9a8612bd52db0233a3abcf2f97c743876f5b612b94574827dc11bb80ff660585ea7725b05d9a2d0656d72f3c8bfdbe9665955b1f258c7c1d50d8f56b66e53150db652f760b9f))
(br 201
(pk 8 28 0xc1605c3d019854cdead6d86b05a2daf9b1e76545e33e1bf8f305bf264f05db2039f3be05ee5228d166db0586aae3c305e685cbed9b95aef72294fd1f938f873b202479c710c8b7205ce329fac438e0c5e6203636b01ff8a5043ba1d9bee63e9116bd3653e11aef8c3f5cb5760421fb2235cb031e31eb559ffeee913c866b2f92606a3420c16376c01b92fa1d813dfa5fe41364d60621ef8c4850ee9ec91cde4b569ac6a7676d56a2314390dbe22fb9d94f0cd090ea152767ac45f648fe95f19bd2d91b3a243f64450623e100fd6499d963810c81989d7ee4b35a89b6bec1612fb29f29e53026f0d74bb24f569d903871154987d615c8642c47f7c0222b1aa154717ef34671e5ca6b0aa7db6c13117f0fae22979d)
(pk 9 34 0x1d6a342c023aab4230460dfe5f74a1ce9085bf5db0231eb7491ce8bfc23d0efd4532c31a2d176c45031a2937c47fa403fb117dcc171ca721c9f60afc05b7c8709016cc06df096be68680275005b243914b46bff95c00e6e0e30446a72690fb62fc358385ccd2efff0c6d8d37b5d89ae8b47e04c1eb3add28747927a6556dba59a073073274cd03a308657d91aee437efa2121e2c05bf66311ae465c175360954d924dadb61aeb8f568c804e3bd41bcba9c3bbf50c93358c9dc248ee327dd95363e217d2588f07461aad01b8e03ab6de699bb37298bdc3bd22b2960b308d3687e9781faa9d3b241dbc8b4520ae31591dcba694ccbab4ee42a6b9ececefca303a7c9332cebdb1e8759ad955977fe764bc82fa18a943a3d99e05546499b221b8d560d84c0f4843f75c9c735))))))))))
(br 139
(br 152
(br 105
(br 116
(pk 8 31 0x32e128b1d5cfc69b8a46ce38da873d56eb63aa159311fea26e9a6e5c278725de29c26e1b6669a752c80e3cc9779f6d300b715d5b8756e23c8050ec36fe61841d4878ee39277530d6e6b1a65707c5271c746d6992685b882a1d87096285a7e02a7db0d4f3e1d4a31186c5481f1d50e09cfbbf021298e197f6c94e71cb471b1eb0b4b2721d4bc61f1b4d4253f70c54ebb250e4a2db90be25721f8f6ba339bf871cf7125fe495c4d1e4aac51fce3328f7933ea1178b272014fcd93ec945abf)
(br 106
(pk 8 25 0x77bac6f4394966ebfc5ec09a679479f610e2de37ece44403848092281159813a827e46050fa6ff5d17bf1d29a6f3a9d7220ede39f7805726582ec08bcb773872ee1cc3893a1045728109c1e52538d8ac7a3eef221cb08464aa16b0afe437e13ba1e7e48928e402522b205ce26884ed31d5fb01d44b715823357535384a1e441344e6b1ec89373901dbc8709cf1cca2981e395d4f4fcf34ce9721c9b79c2b9dd260e5dcbc14caf221588e3c179bd4d02a108c9)
(br 96
(pk 8 25 0x1a61fa1dce859bfbf6122d39eeb37e1550dc9fa7bac634cf27ee3a1de8fbfc237cb7579e204490ebe6049644316ebea1b71a9c3187f62062e8c9161bfe7ce71bdac24c77781f439b269a5a0b9486e09d57ca7f71302a32f308375d02a2311032a98ad4e3ad857e77ec2644388ceb914c6743902ccf279c6a436f514dc73d4bc56c7d7c2cd508ca6791ea7546531acf4a53e1b0917ee271b711ea2df4133283f273d41e3730c23c238cc7333deae76ccae8737f39f223595849fb0f45602d3773e186deadd5c66fed329898d66719777a2cd6388752f08d8c9)
(br 86
(pk 9 28 0x18815ac99ed8ae549bd0ee736aa9babb4999fe79ac78ed987b91c33fd7c916fe530da5ff909702439b46291fde1178c402e0ae9f7b9ce4c360472fd9bfbb8525a3f813dbac391a5932f3c436e453ee25b87ceba702353a685337571c3727a1f7c968975387a1b88c6d25b2961fdd6c21f4b69e78a90ddbcef771e21bdc93dd625cf134ee437ba1e4bc1be041709752dff47c42d4dea3d17b9cee4b6f96c9df0e604ee52e1f9bc7b0ddae8825b62d2f38631605ac06e1ae45a1f84d89e94c5e739cbec2b4fcbf94c52e38e39c9266ba3302e743ea71d4b70dc56f97f83e1ad3ca6fa1ec68ce3914e1f1341b8fc20e38e396fc673b49ece66b1c7f70fcf44ca68dda65f1347225ddef7788ce2717cf7d42fe7a2b625d4f025534d6e87c3d4163d8c755626cdcfe790b877f8e548a6fd926ff3dcf4d665d19452265aa8681543e6b3b98d68f82e07d0e1197c9037278a67db57f06e0fa8d44a5d669fec468761873e79442e01f5308cde2b067ae8f2498153ed420734c04447f80ac916bf6a2eb77e9a8724f385af97ffb9a6e9924d915b2b9c83724471cae1bdd458936cb0cc34a11999f3f06f421fe11789)
(pk 7 28 0x2984c246730d69275332c4d15c7a32bda453338263622caf722b2e53c3d2f92138907a36aa1bd124fbdd84e751ef469c658686ce9f618fa99c71d7d32dbca84de3d27358cf4652550dd2262396ea1b4f8ce3d1d69a87d46f5178aa81e2f77b4d1d0d8e4a713f23113c41ce43f2986e07d81067a7d551fd3f7ce125)))))
(br 119
(br 113
(pk 6 20 0x124e49a94cb11a7db6793a5b942811e84dcf761b9f21bbbdb8b7e52db35b79f3d649620dd7f1b69376eb5f278bb33d53573ba9824aeae9dc522994d49358cebb2b)
(pk 9 30 0x1b837c213f49df6e263a78b44fee20ddabc950a586ca677b7eaeaa1a1cd6f91d27e17f9be222f0b4a90bc9ecc21349f2f1ea223dbc36532dd867ca79beba4a0b98ca772c22f51eb18bbe6b1386e76338375cd5f4d1745a56cd692d73645ec51495d3c523615f48f564770e877084c4e3d1ee3c20fbf37f791595b516eaa1bcb948ec61c51d4f19daed362c7c86eaa9ef2e6b94f591d428b1e86d84ad0dd165989fa474671f835dcb0a1c8f4b24c3e390889a1f985254c11f580545bf021ac13f274563d6d86e05462efc924afe4a0b90eeec339d3f317ecee6b619289c650d8be3c07d0e26aa75e1aabf60148bfd1e5b9bf8bdb884564c62dd08c245e6324499d892375982adf1388b3a9647faa8d09be0e7574b0fd863d7cb4d1a06e31b026213a68ec155752cc261adf0dbd75c35d0c7aaadf618d6a5d64a12386e65aa8adb63d0db786b8fe621ce0431dfdb4623f06bb8f4624a3706ed8c5e4c8f0b90e09e90d61bad1e11494991fcbceb315b926ae109cbe7ad92d1e45efc8fd5c1fc3e613a610db265d6f0ef7de5d54374fbb))
(br 115
(br 113
(pk 7 20 0xe7d7698e89a271ea86ad19c2fc73b89cedf924a771bf27bfe9d3463ff7927fa86bfb4554cb604651c98928f691fa4724f4a8d3f7aa8a7129dbce35fce324847eb79557a9587b6fd5a4f1deb)
(pk 9 28 0x3bc6b82d8b257a37f9fe804fb86f925249cae48f50927e9de6523805f22de445a5bfb0dfef1fa4b15b02f57cb0d826b7f85e4ffe950c59434eb91b8373ffeb026d0884e04befcebba473c78be8b6deb8f6484f1bfa83745be9d3a6b82cad8f434e9272c83f87ed5f7e33ee235c03fc91c93dc4a15a4bf11fb8ef9bf6bfa9d0ea08d50dc8f2b84edf3a56fac00f8687cd6aea347df25a4c7e323a2c7b1e8ce3ac537fed106be8ae766bb0c5f1aa236738371b5569bbf9891c947aa209e079245f792837a2338d3bd5b7cb02459d38a512dc02bac5135b6c30391e7a49626bab6472ca1c6d7cbbf92fd09ff4937a9d98a69890d390e445c71acaae3d19810fc3711c6d43748e3c52150d94527ab8f46043662123de751be43748844078f1ade2df3bee26ae82c1ea5f7847e377b577497f24c7a56c3f9dea27dc09594ef11586d3beb13c76eb0d9649ceb13c69ac7b0f7f43be92fe38cd6072b6e96daf925d6278f00e7436479e88ca113fac388d6df1ec56912b725b886c747ab76f))
(br 98
(pk 0 0 0x0)
(br 106
(pk 7 31 0x39dde8113702e17de871e57a0b96e016098e3c77380ea1016721c5e7a163c9cf08cb2bd135429fb057407fd9284e9878e11f5944b49f86dc8bce328bc4ada1cd98bc52492c781324e7868044e6c8ea4aeb48ff9f61ca1c453c37fbe71e2dabb025971b0aecded663)
(br 161
(pk 8 27 0xad1546fbf1deecdfe12866ff1c37b9e3ea5e88cbaf161505c4e373c6da6fbdf9c65c97046a2aac3de28d6b0d761f8b9745f19863e4e1f0e256b1cbb7bff8de5c8982e592eddfee09ff85bcfc657f89accfc3b31bc1227ad458970fddee72efdc3895ac70f9387c0bffb9e1838620e07c735a116f98611119d53c08da4de399baf5de731c7440e1ca4ce7adb75329a17943edc4388ab4424acba2234dc4223977a89dd868cb97781701b48df711bc8dc94f225d4633a86c2b697195c1b944bd4df0d0fbfc7b09f7138fdc23e174f046222bd083aa7eb8240bd12f13cf97bdd98cde1beebdc465d95c751786e743b81)
(br 113
(br 151
(pk 7 25 0x49fa1796fa47e97f50a1c5a9f8e7bcfadfd760118a27e47c8ae24b71e5fb1caaa84bfa7fb89ce94221e9f3b8e18bb53132daef509dc231cbe68ce337539c23e56d35ee274dc4d63a1706ea5c1bb711df5)
(pk 9 34 0x35f0d23ce1af712b66fff9dc96271e84dbcc951a8892372ddce71ccb17b5b7b494d0f2584d4626a3fae44e6fdfd6a8633be40ea9b7dfb2fc3f92b906b92a6dd543b88a7f24b238bff18bfe05437aaadd85f921b84cac12dc46d9d69a56dfe4b1e84dbca1c2392a227061ee3afbfad5181befcadf2339b42b78eec05eedc7ae56d545d4df8dbcdc5ace3369246e9e6da7106e126b7197f3ba891d46339bf5352e38d543a65b5dd861a04245e71d77bf488acada7e77298f4bf87b3e3391dc6aea205884f5cd7f9378ea3796b18a10bcaec91c92a7d81168bc96aa4e21197f23b7c989c9e19c4d445f6f375a37cf79766bc224aadd9ae25ea50bbbe5c61263adf1d1fc9437a1c27c97ea62877fde6f2a19f8de6ecdee32b38cdebf93887aa323805f2c30dd22f56e2267b0971be3969f3a7db6aa3a3c72fc222f6057c6ffcee2718f58c71a537bcab84d7a1519ded737a8d8554c61f89db62b35a4544e3a11d6e324927faf9f3c63d0b702a1bb26e71f7adac34398c5ec08ad763aff6e2bf9552538fd))
(pk 9 30 0xa19baf4b9e753d101c5638eec6e08e44126d0d962bd402fda7c5adfffc127b08b2fa5e731ce711a453e45b109615e8f78638f9d3e3d8ac2e1c888bc25c1bdd977754e24c47c3e13ab6ec1da197e6b8b38fe9bf750f61af982b21d62a738ce412e3a27a8df1e652a926399117ca18b358dc1b8ea985762a8caf9c1b8272e46e1faf6ecdfce51ba2587eaa75f599e47fa9acf60aebe8b5d1caf417617f94cd6fa3a1b9b648a12fd11c81f5b57a1c4c7488a2726b1ee2c1711787fe2f089d4ff30e9c721cac8ea0db9d70dfebaaa8d77462bb4de2bd7e3f381509620987178042cfa804e69101d7af3ee97ca65f8a7d737881298ad762547f2095b91e595932fc02f3cb71e407d9825f9ded204ea8d37895e3ce696d998b7273cb25dc34388fe7a717c9314966b894391e7901d53546f90b853923590287699b22f0d3edead78f39cf23abc45af985873b1db6c35d620386e51994d7b923d87372d24997cbf05e7e4955618b54e3aa7f3e0dc13ae3abe4e4aa53518895af1a3b884dc468fd3097e392805440723c61e323dbc7b38fe95ce789c171f269f705aeb5e49c6f52fef4f))))))))
(br 154
(br 151
(pk 8 24 0x34c5b84b6c93089cf5579e03c913ed772c905c2628649640e4b6015508ff825bf91e499f045dcbf29bf613878bd53b15ea49f3cde25d0e9fe737f48805b6038470d3f7ad537849ac3601fdf8dcdf8483cee2faad5b6da669a1f3f1fe49dfad53098961373956b5493f5d94f29a66f844ef24d673c072ec1e135399c2aa7e59964d6d3dfef95b1ed740fd7cd1b66fcf8064662fa844dfc5a6406cd939ebbbe64df9f42c5716b0cb287fc9ee2461bbbdcec548af41e925743c26d7294fce4f922c73250f82e7737925ae5f91c65f23919d16a43b7429faad8f9bdaa0dc44b204522aa5952d71f876ec2634ec844ad9ac2bf7a3)
(br 116
(br 157
(pk 6 22 0x1fb7651e5943b4c651691e31fa8b50ef114dcf6229f92ef6c318f9f804db7a990e796ffb05ba190169fc8c93b334d2603499b8bc77c536d8a524986e9bfb801330b)
(br 167
(pk 8 24 0x17616ebf090499724181e4f48be5751e08fb9c058a19f90167c9c9534154e9103e57478ae07538975091d82fd8b402f90bf91adc47c151e91120166fe39169cb8dc7c8d037e436470a05a13e63ca8f8e407f52b5b256968f9ad9bb11b22dc5a0239478af0b0a46ebb4ddee01668fb7c23f0b48cbfe1872f9498734d1c8721ef9a6ff86a10e44816d9857a9a6c8b462b714c0e0f8e0f0e7b3bf18853f70dc757664dd86fe072dd82fdaa6b0e46494ddd937e5323fb82473233d83747991ed265861239010e41bbacb701ca6463a9641753bdcd6d423dcc80b09df61fced8cd37e14d6a137ff2df6fe7c83e619e4170281c0b1edb30ce76ff247dc8c922bbe4075d3ec157e05311b02a499ab748df21bf3cf3f143d7398cdc3119fd9f6df1d764b68cf238b59a91c899a6f99d9d5)
(pk 9 28 0x698d3dbcd37f11f005c973cc569dd1ef9a9198df5ce9b91c57910c9cb8e7b0d258c2ea4b2c93891d23cd5dd6cf1a9a61fe3927669b833d8a764cb7c7467969aa1cf55c37d1cba33d22d9809534d977f4dda62ad4dc5f90db327ca6e8f16eb79a25e4f9d7c9d561fecd9ddd6c0f8bf0111f249cba33da6b70ca48f6cb77d739965948b7f3f34c64499a32c2c739dc7100bbf9bf96903dde3a9b819c976478df631a658f6ad3a1ec58acf74730cb2a71b359eff40f3d4921b3ac350bcb89a6fc0a75f6659571f699ca7a6b06cf1c5316328ac180d248e32b7d1edb5337ff26d8ea3a29f6456fd5740c650ccf1ac1fd4657978f36d567e42a9e2581893bc1434741fb7d48dfc491c7a2d2467e56d47c03dd8fdfbdd3dfbf81e5b407e4a454eefe3af64d347542913377cccf8f02894fd6e06c91686cb4be4dfaad39fba1467aeca147a7e23e1b05478ee78df3afa53a781e6fd854d63d097c8e94fbaef0c7ed7e296fd1fea0a2d063704a3df47b89f90f70c75be69cfccb06f1652e87039bb1)))
(br 96
(br 172
(pk 9 31 0x3e41e2b8d1d574221bbbc653d66e61ff80eccf4f0e87ec7c67238692f5716ead527a8b2b925a7b33c8e8fefb0752d7227c5a5b164c1f0f12cf907ad227358bf83a341abf9760f4f1e8879d5ef644e126b0bfc3d4837470a183edbcba78d91a37d391c22ec8e9ac275237ad2135603733ca40f60faaad775445fcb5719c7aecb0abcb8a41bf64e9ac4eaaabfa379d90a37a91b014ca6b5313d5a0a19e3fa6d2a77d139ac03a59d93232aad0803e5257f51970fcf54f4dc078dd0f6d9d3d50ab665b436d9bf6d373cb26ccf15adc4f8fe5d9bdde42a338ac070dc5201fb296b48360dfad5922051fdb7ae18e9bc24f1c37a7af4347aecd394c8b0979d325aad0c904886edeb6fed3cdfdfa2d78e1b2ee6ed358550f34def5e898742b6bbaafab94f2986da746618ab83d6fa05735daacdfc6551a4be45cb9bd62c098df4c0552ef1b1e837d90811bbe4b47fe0a15359e5df2d909c74d678e0dc483)
(pk 8 26 0xba8ecef9ad160793f0df5232a8513ee4aa35f2d328c260a91b66be37f2b06e17554d0e7554e17542db3df2a8d9265f3f6dfcaa6ff72d3924fb34a30a1a070f2247d0fc6702a51a7f7ca9a16a8686ef906fa64999033be6fa7d537e46133f19b24dcb8389fb7f8ce477dcd1d6c47eaae9276612328ac65a6f9db00b01f3e4fe982a8d4c6f0d92673da633b66756913b1f7ed861cfe732977f442db1597ceca986857f23789876ae1e79e6fe7d29138f40f6d86e92e79f6764ebf612530c3aa9b4b1425534f29f28d25758a123378e7d81c346543da629c8c32851127c36d99b2498260de68299bd603a6d21699089b354a7530c80e33a4546919b212cd9f83))
(br 115
(pk 0 0 0x0)
(br 161
(pk 9 30 0x61879f75ca9c4bb4d5e9dcc63743e0dc689ed93dc67fcc76093f2148ce5030ae3bf8818dc27ab37ffe5321eff6ca8f9c45dc86eff0bcddd91dc1e61a1eecaf4a2a13223ee529825b26cc440dd570ceff129825b254d03bb2bd0d51b12e5fef139b4dee03a46bdf3ee80c06316c97dca12db25a1e56dab87f372eefdee4718ae8deda2e7b203cb713a16126580b43c225eb1669434547742469f7459cd246371086f0cd5d74ea03dbf0629a8ca5df25b86c8e6f7643f5b4420307b64df80fdb392e4db56aad263457188ecc8e1e117aae8420c1b7a1f80c6e3fe1e1a1b8370643c97b69d97977aa8917a6a1ef73b242bd0fc37db519d22c34dfa780fdb1bf76a8bd078dcdfb780f2bae42103c77dc596f83f4356bfc0dcaab42c25a6a18974f7c84f5d43db23542c315c3f7aa8c4f17f271b84bced807d3c57b93789e1befce72f7d4e8a2bf908b73794d0f1d3150c36210ddb62bb9e15ce66e2fbb)
(pk 8 25 0x9e9f26e1baadbe6bad1d317ba8ceedb6cc0cc503c220fc18ea9f17a840659ec82ba1e8b09afc6a44aa96a32afb834e9ac1b9ce0c86da1bdb58a2779e552bbd4defa55f64d6f72a830901908adaa93019d2ad1b7f347bc2dfb314f819c9f40c42b92da75be27379ac87fba8af9f496df13c6e3a1a6f139ac0f942bb7c343762a99e2df06ee7a16c312e7cecac93f2302e7530c33b1063bfd6964b35e81dd18a7d7e6cd3e4b9b687e28c5cf7262d11880e226fa1fefa62f828654dc5907b139e1642ce4918901e962d3ca0283aa72899554cb9a31b))))))
(br 164
(br 116
(pk 9 29 0x1d6f52277779241ef643d06fbdfc1e8e9f64b7defe2d055f24f5d03649233e8d38c19eb7c024fd8e1d2d1b8f1c671743735b258ae6b56bdcf485432cfca6141b7c899ee1d63869b22f16ae890741e3571bf65de3c71940cfb0519c2694d02bbd7a6b45b7d2371a33db6db1a6b7b4bdcfb1d057cb7c753645a25b5bfd9b63a0a9a6a151e38ce2b626638e2c4df5a46f84b4d71ba551f3badabb0d03c6e528e08d28db92dfe29240de4afd0e19bfb5fb10e9486f6c020941a486e4b5f8b3b603f8b2301419e3a44b485732893e7927f63ca160123fa8d36493c13bf257e38ce47019950be306cf664621797358ea2b92cb2c7ccb6294a2c9e260dd660da5989f906fee6db5b0bb92597d0300a1dce1bfbdfff1be1325748ed34b21b48c26f901b175bde6e29bd5f25f86d534ff608f6f743a90ae73c7ff197cee11efc5e2d43b0419230b7e9234906df3b9777b3e0db9496ad6087e45a9925efd9297cb107e6fd2329af43f921bbe8d1ef2523718f27f808d1f23a50180727fd6d0fd8a3abe582ad9b9fe12fd90d39cb49476247fe0c5392459375ffac14f1a6572b63da2dea9224ffa7a1f5e8371b72ed83d06f69258687a5a3a91fbdc7)
(br 151
(pk 7 22 0x6e6f1daf64607b02bd1242c2fc6ebd13f4d6f517b76c087e6ff904b5b1744e99bf37b6d38b9546046ba4bbb7d35b4fdc7eeedcafa6f7706ef79f85fc37089dcd637a7107e106f6d9b3843f2983c76a32fb7ee5130b32fe9143c8ee3f71daf45ffb2130ffbcef2dabd728ed461377f65c7164e3844371a2b63b04e281e1137a9)
(br 106
(br 137
(pk 7 28 0x124f32302d9a91166eaa699b44f5b1f67aef26fe5c32e13cb8afa64dc4e94e639a4c32c6cee7db4dac220c0fb5306f50ddabbe56d35aac47a6ab4963bd56ad0de484bfd3ec23d91d4538a04eab7dcdccb34f8dab986b4e6ec80e2c1ba5b1f297d629ad3c28a549969376f86d8a2f379f225522f628b7b343)
(pk 9 32 0xf52504725f4692306f9092535a60a92b47c9659af5d6df1a7fa3ab40f2d274919943a476f0e9b293336445ec51b33701e3e26edf7aaf5d63522347cc72ef1427499bd3cb47c91d5a7e770688917f4ab3a3e44aec471a9ff64e30648c0c2273605ceef48be83e27b78e7893a21b0d08dc6134962a989195e6e03c35d9df37cb47cdf44223a07d24ea3701f2881e34e6eb13d0ec5df2edbc347f1f2ef4d1e8ca5e9d26ffe2781f1bc697446379076098f87f69a367fc0f01f2d08853df86e926f0f66ebf8de9b9d01e45869d871b25e0c2ba481f21cea864b77b14b486e2f29b5917f413cdd0e4deeb342203eec373789fd62788c07968bc1be28f5fed346537e74d75b843a12392915d2cab496a193c752cffc69bd8a4a49a9246df03e1315c34ee42aaea87cadb7e369bea4e6ef1231b9f491dd89294fc357a1d77c2baf4bbc159ec8375da98bcecb044bb7d8a6fc6bc494c291ff8236f83d7a37fb222eb689bf07af50fa4dde9e246121a749e2feb01a5fdeeb3ac468b7fb166f0f))
(br 86
(br 105
(pk 8 22 0x2e925777e6b3c986e6212ec86e7ec5771c94cb34e8b7e48eea3734fc2225378dfdfd3f3cb9fec2932b8c771c499e93f347ee87fdd1a2151be46512b8ec25abf1c7398465e2ee191308651b8571ad34593e8dec9bf2d3cb988d6dfe1118443f87a04b8e575c3249234859ea3437ba4a68bf3f1b2ef59bf2ac6b7c5e18c8ae82249e1537a93df2a35131c49b789ecb3e62db2069383711a1cde32e1197f7485c59d611a506fbe13868f41a0f9eac4c2ada2c237d0678c6adbed90687bc2cb04384bc2ea44ae36ef2569aefeb6b8f370dcb83f98a462f4887e02c176053724cd785d6f9f7)
(br 113
(pk 8 21 0x1bf175bf5feb45edb764adfa03d29bf9273e28c3a7760457f0dfac5fddffb3b96917efcdef5252fbad2487cdd56f9359f46e2328b0bcf36d37d330ae88c21eb148dc1b4389f6775fc0fe71e46c573b7e1e2f9c743deb2487a8a5185f57f07f114a69f41eaff0f07f17f32df1c53bb7587ef914cce7b3bcfaef5fca5c2607be45f6f7a8dfd67a52c57381e5f24d4337badea1fa8cad8ce477c9acf627dda5924faa1d124d3706f56730f6de52e55fa9753c8799c64420780fc27dec837eb00fc3bf3144779)
(pk 8 25 0x1560f07b56611b8448eaea87c6a2c87dc73e994bb4984c6caadbd3701fbf09c8453f91bdacad1df375d1a0dd5b24c0deb50db22f168d0dce39cc966cb7dbc8d1f6998e1156af89b8dfd58a299fe37b25d976937f8458adf4594c0deedea4b32ca7b60f0ad91b1f252c988681e75cdee8c937a248dd91104575b24df0b78279b9eb64fe45103cd91ad65d3b3a66b7fbac137d9be91e68bf6d8cbc5a864997d0f55f9702483bb2671ad2cc566883e105e41ddc75bb2bf8685c5d5962badbe223f6dfebbf2866fc34e3ab41fdbec58b3fc7971b3708af8ad86a1f367b3f53c08cf1fac5878441bff1e87e7ca789c1b77bfc5a5fe751b9ac38ff423ab06e26764e3bac375b494966f2c8d06e93521c74f2b6ff7c8847a3391cec8229eeffa6b24c2653a3)))
(pk 9 30 0x4ec28786be8dadae56d9bd1fc9e27a59dfc4bff0e2e5ec9d93d018f6498f5b66f25b2e0d8e88fbea8dca3d6d9bda61fc2f8336ce9f465c18dc1b273b86513518841b533b3ca7661e510903edb37be8dfe7e101b062d1fc8b4f73c7f8db58c27668a7cbe9e61df38e2cf7f35d683707896d301e1f70ebdcee7501e098dae9842a462b97448261e7bb8f8a38e2162bd4d6ceea313a8bc4d6c11d584a6db25b9475ee4f05c0f2f879bc353748c3f1d426a31ebeab4c5ce5fcd6031b81fd4cf54f30d583727af80dffca128330bbfb80c370d4dc06f26fa366101e75ee1a13db26e07dce91af56d379ac3762b6dc700dc73143d4463dd48fb22300f9182a894dcaa33bb084c750dc4dcea49a7874184bfb857c09d93361e947751df1cf5b422ab51b0b7c753bfa8ddd7a06319bdd075897f59ea278889ec40c6fc092b7c420decb9db22d)))))
(br 172
(br 96
(pk 9 29 0x1758630f34c78239e0f61a33d534755af47e4a83a46d30e5c5d44091f2ac1518272eb72ef6492cd07c4f7a8514aecc671c0d237d76415644f03dac60fa94df61d036d86efaa0e919b68ff24c0b581e125bf815cdc1336e86ff47569c40e2c80f7664a8c03beccdfa5361334d60c9272e12f35a60faa3e61938adc25ba9e40a96c51b081d3e1c551f2ccb2922dd75cd4e16b8e1d6df64b691983a651b0a7d4e92f47c3892da46d365c078ba86ffba81f0a052f05d473f0c3711f1e496da6642b8f4d956a9dac6103a492d966a7618370a73698075271ccd320523e17529d2586ac7b4dd16b05f6a3e668e27ab08e81e5271c0774b33d1cd1dad81cd6e91857db0d2438c67fec118a716b8c4fd93b3b6599857ac56aa69b6d241e767e80f6b03a5d42496e8443fbf0fb1f9bd8f9ad8bd5496cf5b6c138e2d7d5092c551e94833a6d807319d01b084aad436c9646f532907ab4459bd76740ca7d903d6ca3f835380f0a8c079a15eac07f4b25201d5b8ffb0b73a521dec94c8b0fca40cad9b212dec7cbb37d6f59d61d52fa344b07ee306a329ce9c7296b3ac3d0666f643a9671b2e7dad1bd42032bbcb91c35766ae5aec83c6f6d)
(br 208
(pk 7 16 0x2e991d08c96d19e0a69b354ffb15f18e80c0a74b2f1eb11b48eb71affd1f3b20cf9b545356051bcba878dde30549c40e1271d08e31b94bdcbb3d7d38e2938def743b5475f1875925a4ce718dc4907fe3293792d99424e6926af8de8fbf1c96d42bf1c7268cfb06399240e5338ee9c7b650befb2035d0b6d0572eabb3ed465dfd80f297defe03d8e0dce9242a84247a6bad)
(br 66
(pk 7 19 0xa7927197f491dba239d43d4924e695b278d04fe3eb35eda33ddfe48b5b63a869c750cb203fc99bfeec0a33c5736d254916740e127b9f437b2764ea33c6535954ec84f1b4c4d7a3ec098434d94fa1ee835645dab7b89aaa5923e8fe2999492d60eda76586fb)
(br 133
(pk 7 27 0x26bdd85b76d5081ed312e9f0943b7e49b22d1640ce9cd4e6d996ea492b28476a3e1d29037d83a6301aa8b40f4256cdb477ec03e6dd0ea486964a4b6fdad248ac29426127818fbbbc62b238f4920f892dfe32d2de543158b4d9287040e66f2917ba9d6e37d36436b4d33a50934a112490bbf)
(br 77
(pk 6 17 0xe86e0f27977ac07b647a71cb69d15de203b0d85425f1c153e87ba52493a9bf17f24d6651e85a64bac563afd9c6c656d8117e7a9f1183)
(br 70
(pk 6 10 0x37cb2d30adccd3320a08c576b6759d4679c6a12ee49c7611c72435d60cba640671c959b6976e349037bba1729c70ad3c550df8d84650607)
(br 190
(pk 6 11 0x298ef59bf75ecdb78207d69fab508fb4b67581c16e9fb38c1c90dfe480607a0e1223ea11d63)
(pk 9 31 0xdc9ef77d2499baa5eda6d81cebe538cf636d6de305369d63716dfdd68493897696cdbc0efcb6892ebab7d0dd1fc4ddf9d75a5d0bba807b8f7ed614f1b08f4ba2546fa0a53b59252de9a758925907b96dadf7da180705ac3d305ba3aff6015080b0911fa3e38d48bb0785706491b9c7f42cf1a909b69d68e24e18bc5734d6541c75008d66d0391f2849271c18de8e491b9c7f450f1b581bddd0cfb5a32651772424db00f246581c34f807db4df9fbdb0923f1872e759addb496c5b425d0ba66eb601dfb1c72418bc5a036cbe80dac01c91691f0c6e1adf19e94259a18d75a5d1268f80540f08e4b6c96c9214eb5074fd0849b6640397916dba3d3a294924807d35b424573022bf7f3ae8c96c1a4b6c3420b7415a9031c4eb3a5db8d1cbb3afb48077eca33a018cf03d06c2a350f8d81167ad51f0df0a8aa7ecaf744d19a118347f32c9687925dad4679c693be719becd0682a320fdb30df601f242873c1500b0dee4b625bf8a5d63a0f892596188c654e61f5853e3c24e2494b61f786d3fd9bfa31389d6ba2d397038e9e4e306d7ec1c92c98742122a8aeba71e1b756da1d43925936fac03ae8ea2d611bdb46471c97da32e9d63))))))))
(br 188
(br 215
(br 113
(pk 6 21 0x71aea84df94c1e6f4384977fe71fa98c0cefbf523297cde4b63e12db43f8cc672f65e21b9767a4e27181fbcba453ad925d9d)
(br 133
(pk 7 23 0x3e8d96129bfcad97cfb0dc77bf1e8efca0deb50f82bb02633ed7f1b4b2535506e6feee3ce8fb42c23de30bfa49d63e1f8acadaab97570e964691e7d3b5222cdf811221f06a992c551b8eaaa3d354265c2f27935d7294d822d158ec8543d39648ac7671dab84bd0efd1fd0e2691e6523df6556c8e83)
(pk 9 30 0xde45f972ec6e6b2ec3747f2b6aa9655dc83bbfc2558d29976531d590e86e4b603a3f9acec5ff09ebf6871d4de2ff1e2ac7e370f7d4c0fb4a8c42493b14f1f3ecf3d25bf07ed98b05cbc7b5807b0c7bfdbf4b679e45c795b94e30bf07c93586924eb5407bf6e50d5922d814386e0fe921ae530b5a9ce830e0b1586eefe32c9063ab15fe3d3584b6f8f2b6ad22c740f3b72a9177812ec6e37ac95b291d83753e90876df18fd16fd9ff740f985bf15aad463d29b780cd95f34d3a8bd5ac5291d013160fd9ad922dacbb541f8dc1fe3eb906459bc37d5c057db0a1f1fc6f4b37f42ad1bc0af551a1d72120d48371a7d6cbd8b1ee51161b243fbf291d8b6f2487f0f78c6c83c18d65e4b43d8ae53b369727725b50d420f28b02aa36cc194d3f24570681b82db315f04c714a49b20f8376c92b323cb36ea2b7ab8c96c254343c376d94876bb1a3e2b30f180f22f8c6e61553240b06f8a497e4d641baefa50ec60ecbc5a1b9bd0f7292c3f56b1435d2e382f60648ae478fc5a6cb94631a87834a46e49e95d25a865da3ce8776d8a25b7b0fd)))
(br 195
(pk 9 22 0x2e94e56d3cb22e81c5e3a964180c0603aeda6b75127f885ebadb6c95a6c9dfd658e065e2ca5d93641b6c363c6cdd17b027a0ce1fc7aa94dc6e5610dca5ac2f0187ead593b3742cedb67e85276ecbc714d3668375b98a0509acdc2c101579ed36181c5fcec5fd64e85973cbaf80a8293cc7618bc9b6b374cd34f6c5d46296e02d41c7129aac34651d818c7764d6ad5d8ed8558a1f94b0259df91ecd5096ec342db97918b7166e990da5e0f2a948de53bf0d2faadf5caa3e900f7654e3ab4d6e66fd0dccdeb01fb662a974b186b788dc65dd94f042a37c231d58ce1a166374f09e3707dd9292ed64599d94c1e01f765e1b5d932e1b8cbafbc4571d70354be53359a6867be86875bb27d97729af8d758132e07cb29f2fee53387b2b157bfa84bef10dd810ddf9c671efcae07f3b182c672b2ede1ec3b0797cd6cd6a717e3f17937e5e610db171e12fd90724510bcc9007adba215fa71ab6fd964a3e2e9358e3dfb14a4426b30c3c371794c1e2ec0f920c035dc963f7)
(br 200
(br 151
(pk 5 15 0x6b6194caaecc90ddc61a2b7d1d82794e381fc95ca3d860148c6d6046f5952fd95746f7)
(br 166
(pk 8 23 0x29a101e9e767eb08e9388ffec9d95c8dcdf81fab613b2d356884e8e3e0c79d90d8cf01f3b01ea61ecdf8ac31e9b54d354d7e8b2bc87f38d0abb20dcca0ca567617da6aa8b207e9c05aef190ab0279f765c8cac095bb241c533a2fc7830ecc68f0ddb6c23a4f7ba84966fda6a86c7d851e4b6d94f19551ee30791f1fc4f5356b58a697560ec24b47f01d515e0a8496217640f4f8ce1bbf279424d3cf6f37f5a509d1ac774329284ca037a3eab9a03e30af6e887a4f60a2cae5d76f691d2917d775617547f22cec539cfcfec9b6421352ce32fd082eaa6c2242fdd856aa3383271e5)
(pk 8 24 0x7b7e375245b8c0f50e096e012cc7937d75648cf6fdc89a29cd6f178ce9e1bc1e0ad61b253d960547eb080fb7e71d811e89d454603c6e6b55a9b945093c37df8f50b35be9c667f73e9c7eea31e8dffbd595bca1b98a5917bd5753eecf5297298d44dfba3d13dac0f3b0b25253608152307cd71e22eed083701f23c519dca3b0efe8bce8de37b8d72ab03d160a919d8adf4373587e71c6b8f5d9838546b1af8f6ce337f85ca2b2fd82f516e760107c599acbc698a2455284ad46c2535a3e32aecb223e07d3e71f7e07e15748b91bd460f5d55398237364cdc31e3c72e85b88f86e1fefc19e2d257e8fae4d671d3e5207c83875a60ac086fca479c771978483)))
(br 186
(pk 0 0 0x0)
(br 189
(pk 4 8 0x145e87314053e59b0da659)
(br 210
(pk 8 21 0x10a95b43e270d4f7582b69fd96f91ed6e923c6e18e9ee35217f6fc4e1bab6760f23ca584766b6e55dfa3a76fdc699bfb907aea1c5efb8a35b37edf4fa16c7a22dc3898556e0161bd41e4b728eaa77d0a42f65e7b1cd61aa319e765d63287dab9ada674ec80462ef83cc58723f3491f58a6e9bfee50742c65ea07dab9c743ba5643bfbfe1adc7a7c02d32e85f3ee3c156e2bdd4a8f919ec72c96696c2b20e1db086ed6764377a8ec7917b3402a0ed31c4bbca1975b9230ba871731969b35865d59eb060d07d9d0676db1bd4ab4566df64194180ff1b0ab15d92cdea6de6964d65248dc72ed1c782d6b65e1acaea338ef77d35be93d)
(pk 9 20 0x27837607cf0f3421b7dce35317f3b0ed2d8bfa84376de11bcca668ede7a3f97d5496d7e17a85563b29a33def24f3c6b6122d55f6a78f50a8c4b67626876bf60af90a87e32e1bba87a27f1f9e71c791ed6f6938d497696ca13b34d79e4d920c5fc5a40c96c5e536047b1e741b91f161ea2f8cd90d2c8bce391f76567191fb6c137f7524a7a4522ceff1d58f0fda602c1a2c570971a479d4067459c080eecdf8dcf3c751e765b85a5648b1bb02ffc2a47a2d8107fac8791f42a318563c8fa34f2efdc71d48bf94ddfd7287bdc37e338ca626e138ca41ba5a3f89c5fe3cec3a2ffd26c947422dfa290ddaba33d46f7613d01f7b493ca5425f24ff8eae8d284939aa31e5b60d5f94c27c7beea807f8d424b6f2e71eea6ae19e26b4caadfaf91efb1d3648f3b24fb83ec98a7180caea103deefa15cf4a18cf01d5c93da434ab66832fb1471e877e0cadb2b5215ccbf58b3be7f8376ced1)))))))
(br 166
(pk 8 29 0x755564f7a82b8325b0aac9fc61e688960f03ff03edb617b9ad564f2ad12aa58e8341e2dc4f9e551d7bf48f3cc6f57ec740f74964dfeda3886301d6efd819cf067c780fc487d5a3393d1f4e03cadaa01e9de273c8f90b55c3177ee23ec31d539493c6d51e50e785d86550afe7a8ce5b6a3c48eda24e30656ada1fd86072a9bdd34e7a3f47b20ae0cbf7ede2d9b6ce3aacc61a03fa6b729bd163abb27ba4060f530186807c2ad5593c744f8f2dbcaf12997837f3caacd6275d93d5ae5515347948eaa6b0deaf3dd906e967614684071d195fe50af9e5b3395e78900f45aadbf80e0cd9a1e4f5179e3ba84f2560f55f6fefd84a478ac2328bd9b1ee93970ca73e2586a8e98b773)
(br 173
(pk 4 8 0x69a8a7c96a779f235197e17571a8b4cf2e5)
(pk 9 29 0xe6a10f2e7b0bc556398553bcf079e314c3cd11adefca2936151d55b4bb6ffd6df1d6c16e80f1c471ff91f00ce3dbd9f892c6fcf76fcd986f5557c6db6fdd0548d7cdf0699ce874c3e31236469a919e41587ac971e1e7e196da3259ad56c27da1e39754d8fa7cd29ca4a7cd7b8133e0f2cfa45f55bcf7a82aed45e2d9959874ca30f47c79a3d77456735c8b7a153956da05438804aa47c5e29c7ba496cdbd33ecb6fa9b33a6de193e14c8abba0291e91ba4256e47cd91bfae8b75d5f1bfb8ef503ea2c279cd174f2c3059f09f1f431d63b8291a7cb699ab719cfb7ab0e3ea82464e93a9f20e03e5f516ccaccd33425e685d4fb618f51699e43c8ef4825a1e3b9abe47c48e3c7111f9a9f07c5171e69cf3641587d6288ca465db65a7743881f4f8bc838d3513652311f61dd2bdf9763644f4b53c7ab456a2d601e698d4e2d05107698ad457232d99a6aa9f083d1a8a477451323a78e3ba7fa564aa6ceac51eb7b9b2fd89e52f71d5b6a84e691ea3f54f94691af1cbf6cda612a2be51f49d6a25627d23719e7b3b60703af50cafeec96a711f5b4ebc39a1c456619f05e50f228b0f65eac3069387103359b3515330ddf34532b17a3d233b))))))))
(br 137
(br 152
(br 151
(pk 8 26 0x1151fc796f2ba376045e3694fdc0dfbc8af921877f73dcd35d6fef31a3d84393b17939262cf749bb6fcf708c02d323b7d8147a7e77318bd423b61fa008279cb77792dbd477a9c917aca2e44694f749c304647610dc4ea1110e48b59422f95093ff7a327ca393678d6fab3e1c2fb79825312ebeebe2f479bc69651deb2a3a1d466a046763637f248e3686fd7c6f0c21c781b5f32b045e8714f2443087a65fd0a8c39f9089df67836d66dfb9de927615d861b59e925fb146a1a10e8d653ec6df3b02394389a2f1b422b3fea9)
(br 189
(pk 0 0 0x0)
(br 115
(br 105
(pk 7 18 0x21cbc87b3df25c88c364a08c480a9cb0c17acfe363ec353868ec9ce32cf2b09aad734d0aee63ca25386c38891e2704643e3ebe779e843a350c921fbf8d4341ffbc3663848462b89c8554e3908b14efd71b892372488cee912c925889e9424c549a724eb924ec2f11f1)
(pk 9 30 0x6fc6b3c8113423569ad7d1e51c31ce076b838c91cbbf9dce38f179096d8bd5a4b35aa8047277a1134fb4980dcd6aa0747a795924c514a147001f8c5e51e773eddfc27a15991cd7de47ab6339af1651491b23cf43c702121ff38479788c1f9adeec7dbedb0d07f4745d10880bd1d74ae8d9e925d6046e1cb9ce7bd25246da01cd5679e7aac90de1c238461b98e4a634517fb11ed745a3b5722bcb8dfd5183de728c6c17f89de884f2f1b6b4fd9e2c52fc25f4bfcf241ec86aaa13b85e377251f71dd749c1b1a146e7c4f14531c35c0ae8dc274586ed355a8fe382c39179271787759ab61665eadb913de35d43f1eb7c8647a3f8684b8dbe352b167ab77409aba8eaa4347ff72a947e56799cd3d704d21827e47ac09cc6a1a928bdfbf30223c367743e592f15c47fdb4d4edf1ac7aef02a77c085e942bf38be6fe24b7219e3861a00bd5869e5109d7c2192b10db3c1b60517f4fa2215a8c9f25653ebe4245f9c98a1c8d4717e3645e0439113ec93b))
(pk 8 25 0xb0115cf79f8571ea1615185623bae3a36b9e9f337550f57e1ea98b29e27f47725ca8e1f610609032cf9e516159e760f68cb28d9ee5968611ebefa3b7893f2b3e9ee8e0459f46d7605ee5f35b6fcfa4b87e595e2139dbb8b9ba4adb298a29ebbfac21f86c6bf728a29470227d19ada870e3dcd7447b6b8ed1c3d1391c766a19d7a159df7815bf6761dd1797259657bb087ff41b4521ebc94b8f65f1aa86471af5))))
(br 162
(br 115
(br 117
(pk 7 26 0x1383fb14ee3a8dad5c9f1efa0a7d821c7beb576fc9e772f0d35b6c8e2f8bd23159f6621a2735d523cc6b41358954c45725e26b1091c2f51ecdf4efc6558b02a4b8dfe0fceac604747027d1b402770d17a29817d3917c26be8fc5e8f519afa46be5)
(br 164
(pk 4 12 0x6ac57497d46f5db6b86e3b10d8103)
(pk 9 26 0x18c189e69c639af17487b0fe18830deb4966b13c68a36231870522ba58110a465631fa1d4cc7a89564f3d5e225c56c0cfadc3cbc4e51e08c6370f6063a93c4f6d9edc95b0e09e1ffcd67af49449e35818f1184f621f92de79ad423d08cbe21a86c0ba5d9023055bb34676d805811e31ec77e6fd14e3048347f2597e1182fd45d528917662c81eb9bf2ac79f41b96e870612f44d6c10088c5b8f22bb05be6bfd85e6a08f6615d14e3439e373ae69b7e64c78a13fb25543bd44e858327c3713bc4071ae69be0762b0d82ad2cbc54ffe66a862747a9ca7876db1af57c2fe6c7f335c74415c1994f55155092b18e84766ad18bf0aab1ae34219b7541fd0f1210eb46751a3f8430a6de6a33c326653eaacd61bef217c4b79667a3fb02cd60a460a8a51d12acecabf50c6faf13590c421adba1086509586e51af8ca15c3cd66fc9cdfa97069d8bf56dd41aecfab5e3c1ebdc85e21ec8c1fcab5a1d939e4c370bfe27d6d0a8856ae3c5f054386ead48d551fae37fbd35c6831186bcfc38556df1a3c767dd7034fbc7346548ffd462b05467aaff628c3d8f31c4e0d0e01d5b0469f6b43aa87b20d6b6324c50351e5)))
(pk 9 29 0xb6c95500964720e1c4393d7c92c7feb6c68f44f2d24ff8373d926864985bbf51b9487d70159ad71d64b94a677f70f5bcfa02c1ec98e8220a2811c91ed10c787c508bf56d0fda673609886ed620aca7645a37f2305ad0973b2296d594a5c42aecaacb2a8d8a28d0f59f1eec946140208eac21bb299e8a6bf6117fc647bea78219e7b599584bf729d9260fe0c2139810dae4a46771af1446e519a24796dec8b4d696278187a811deb8d62cabf7646bdb09e3c5fab23a8649b7e34032b2fc9323b6d42ab729d95f6159e17fe8f557454603e322aed433dbd4bc495f0063d5523a86db37ebe23568c97b4c968b0ddadeaecdc8a2b2e045584c91d85f21f6542e524c3595b9567b0dfe776148d46b28594466f0dd0e6bf67341f8f76d3b21d9659208e2d9ae5fa11f56c22372b5f6cd5fdc1dfeb7d463b50c46df9bcd6a11163d5676734b2ac8be03eab611d94d4e91c945b7e26965246925903ec604a0964f542bd0871eb69a8a6594abcd3228d7cb2cd48d0eab0dc7b7abdd4227547dd939e9))
(br 179
(pk 0 0 0x0)
(br 164
(br 115
(br 117
(pk 7 20 0xfc2706be8f51ca8fff98b5a0db59f53c93e3147c6ff6facf08cc63da1829aacf50da6471d58f87e0fd7d1fc3525bbfada49c926214271e96f8184c4e362fd683e4fbce7b0256af8bca3e9494fc460bd1fe8231785ebede5cedf7d6b1647c9ff90c08c4bfd2414c56b1d4e9771acbcde7bcff5fc749a9c7de6b179263d25a48d59e8a60413a28bc6d8ab3c9e066be5)
(br 75
(pk 8 25 0x174bc219236d08c11eebde12247227a3bc157bb7ce6214a13ab52c1187a5eb2718792cc144e214a6a13aac68c724737fdca179f3478a4babebff6c43ab24ccb79e8fe5f39a46c50508c9609a3286fa3638c8742db13eb4abf71086e1b24319105247de4a0dc16488ee7924371b714f711c86fa065e77e075c477bb8c42e57d55be5258a2f892c86a2823086c6f924a8cd4a17caafda45f4b72be8c2ac78a02a13f7f56c8b4fd641b2fe9)
(pk 9 28 0x244686d565f23f19690d74ce362d6837a1b02f51265a5feecb15284613025afb6a22f08c4ead55938a169f2384fe424d2b95f4b26284dea2724c6b17d206df7a556a24993d5b06effba1fbe3fa5a5f29142d3e4a7c9cf25890f714e3a1bd514ef7ab9cc61b628408dab3b07634230aa306d9e3071a699d9ff3d08cf7e9057a836bea318a246e60eb2213eef8373193956272fba68471fd1e8eeb45f55ba415bea1834ed46ad87a267d66ba45ec56b0c635ea1351a84c09e9ececa863d4f0bffbae2ac6e9392238377ff1b5d8122ba4e79f8ee156798a7a6521c48c6a2c3d32834ecffeb9561fd461da1fc51ec1b50d690bb3e483dd72f35fbc2f8d6ea3d3ed563dd6eb52610b5fdc9ff90610894c1cbf245f42a8fead17c244643fd0f46c42c935fbed9e0c96e97c86e6b23a8643)))
(br 151
(pk 9 29 0x23924868708693de7780b5d4206c9ab728ec49218dcf74943ed7558b2f7f18323708ef531ec586522d654fceea1fa3e4867784a9b9496d85258c1ad36d8d9de49594246a1b5586f467d0d8faeea611928c7fe0dbbf5c597088f3f3fdde9f93fa35d9e86516a5c4e5d3d87ba143aac761bc8c08e029f6b3bc6928d565b3c48b79fa0dcff5f8d1ee24351c2b9296402f93bd5a7e358472311dca6a55b6dfe8b50d3e5310c372adac535941baee52ac34b2fc8d9f4243e891b3b6fc08d8c5a731a8d7bb949c48c8624d586c436b2cb46069d887ea488483756a34fdbf0358e2c6b848bb3c48ed97edf96509e8c11c9558b7bd143b2464d2559e730d9f610eaca60d49ada43e4413741a7a596b95619e488653f76283722969194dfb66bacf0defdca6d849ecdc05ce2d39ae8261d0f6cc23f3e0066e952243c67bde4632a48599bc2cfd9b724651183f0df7e17f5687b3c11acf69b7f3f72fd35d42e527d425fdca21fbfa8ff0da84a6731a6f13069371b8673dda737244edcbf41b84e9a7d329f61672898f4259390c3d55b7a8613b977e48a2acff909a1355a4b7950926732cb6def47d9)
(br 155
(pk 7 23 0xd4f19ca6b3d462b8847555b0c91383f594e3c0a2c8a358d89fa2ac89e6bad244b2db4e37bcdc9b86e7766a2c363296493379d90e1e868b4938542d8766f6436d71d9d932827e42acaeff920a7f8da2ccdc2a4fcea1ed698e6ec243d9e27937d75946b764cdb6b0965c0fd)
(pk 9 30 0x7cb8dbe1a2d139ac7621a8a7928eaf718a0e1c2145248d925653b87c8ae0c34f584ba0d3d4f6d94c87c6a13a79d8d73515db64b6123b572122dc63707a6a41c2795c6a750ae27bb0761d93aec8c14e792d847515c41fbf80da0c0b91883bcb8ea4b23884879f01856db0e28d5cedbc8ce3a8847a1a8a083a5b94cb3ed56536dbbf86e350f7c6216bfbcdc2b4848656f1b94cd5941ba984b9ba2a1c10c908c8e4d2da1074b48a1d5340211b6dca9e1dc366e07f20f40b739da46a2d628526e4dd2ea9e2691c0249217c9df5d7cdf9ca4f71a1c5a87d561e4e6e7639eae4b9cadf8b50e471b5e9dc4f10846218edac7dab2fe599770e0936b7905519deda10c6b4f518846a1b3b9edaec109bd43d37ff486f9191d850e2efe2d31cad805aec7dc64f2b44f371addcecc3b05842fe6ef9ab2b5260876da306094b43bc1a27dfd97f1abd4b6f6514063bef049ddca4f29a8c1090c496b27dd24c1fd5e537064501f78bf76138d87baeb28ab05911cdd6d6daac1fc5bd9fa4dd1c21595aeef0ee7653616d8863d1b1d95b47a35358b7eaac1926df837437a8d2f))))
(br 151
(pk 6 32 0x246638f2d35437323e847560aea1d8a0124d5adf9236f6994c453becbd46d1a82fd2e990c9650d19adca28f1524792552698a52f783576c5f727d225f1ae8c9565)
(br 115
(pk 9 27 0xdd1ea3aa01a549087eca503f91fbcc603837b98f12fb9adcc23d6cda403aac5495f955f4d624b9924e7a898b2eb3e268057e8f5f3e97e8a126054bef7730160150cbfa1517e83ae45e8760875b0602c075d7e39adee92e6012fc798fe0d033b0aba22ae3d0255837ba52f9253e79318ad48d729f7ba51e4bf8fe5fc4a8a02c03e78944a0c8601afd0b38ce725228fe23e27102d58f2b23dd942c2fefc7a8fe45108ca2b92961e44356a892843ef495942dc5fb960ac98bfee4750748c6b1397e478fe595289a2b1e4025fc9663017a62e80e3c376eaf500ee9e47647fd319749689adcc9fe04735953ec5322579e776f8d56d48a7cc65f25b140cb2f288f138d57a4a92052cddfd0e63b04370fef75d48d4601d328fd0d31a278f10d741b5632a8c03d905b852cfbc6a05a200a9748b94d6c119574b2b985963c761b92ae47b7ba4fa87b7663f891a51ec4322afcef27ef16989c6ab32576422f7ae9650a919bf9ca03bf23f95a7a71c8d64dcaaa56dc8b28d1a8866fc957e0078df2abee48cec184b4f2386eaa6b7baebe8f52b5d0df8cbb1669b2243a506bea29bf0d2292dee14ef0123e8c8f1d9296639f0ef70082b7e5f8300e8d65b6b1)
(pk 8 26 0x3d0dc35e36fd76ab7288476efe593191c3c56d62605dcbb0eab239786e4569a2c0aad3b8050e4fceeab2f24effb263fa6fc02ccb83ad5d8861f94e3c8a6ea761a216045fa192c82d327cf68b31b58bac0a8e7d16ad7aaca07f56868edde4172aabd5167d56f64c664069300c9f3e4729a8c6bf707f1aaacb2915ca3bc510fd91eada4f4a0ec82a32993e48c549fa5d4a3b378346fc6327933eacaa1b4c624324c8abf)))))))
(br 133
(br 154
(br 87
(br 166
(pk 9 33 0x5c8219bfa5a89cffdb6043e56150319c1bc799627d501defeaa16db4d678f1cf2fa0dc3f837b356b5c2bbd4427727996fa3344425f35750e9b9d3bb7ce7ab57615c19dffa483fefa0bcb997745735426091b6da16bf3fc8a22af9389e55fb838e9fa41479585fa7a3dbf15b570dd72273354bdd42db42c1e04e6ab41fd1e23ed30dd593e1442ee8e625caa14782187d680fc30d67d7aa232f4c43f4ddc39903769f72aeb0c29d23a3aef95415fea172a58d35fa8a3c0f1b3fcdf078981b3a8a04a46aa4b6f81a47fcc3ba3970d829675c21dc80fe5fffab415ce7aa6aff5d4f380f06e27d515b33cc607fba3c3adde87e1ddf12dff3703137bb03c361ba3fe8825b4ebc56439ed7ff054ab10d4206aa8f23fe84d5a1f8acea6b902122699633aec56f76d826a897ca5fc41ab2c8bf9d426051f81817eacf3d2acb2b26f72fdfe06a43a0a1b815098a7fd146ba903c16e5882f909d72b6c260f1ced08699d05dcb77f491eb86c8743d04ff452b5493e87f48dfd2374b66134886d44e9f7122f39)
(br 145
(pk 8 28 0x39055091c6d091955305e2771b52305d0ffe1b56a7d740ac5be2cba555b2a19bc0cff298842d3fcf1d30a91620fa7d6d3a7ae194704a30e37de9dc51049cff82c8ca129dd01f16ac8918902a6fed9bf69f886a8421b558780f9b2625327b66409dca3fead61ef8be39067aaa7e537299b0f61f490c4f5091c420633a1edb0dc4c7a9d316d8e5ca75d50ecfadaba10cce8784fdc6c97e658ce7da848e216d957a66f2c8161e06df09ed93223d101d50ddee56086bffa43d54e9ff6f957efc9fe826fbfc59a2636d86db32f8f2e729aaba44eab48df50f8f)
(br 103
(pk 9 30 0x2dd6d4b02a514702f970931106796e1ef9d453f91a44b22fd3f1cfb822d93fc6c918a6221b5136d65145f5f843b6ff92c36475d2ca44bad8e5c19e1c5ca23e9f9f6e7aa1c86e1e66b4c222fe8ef9eb8637dfeb7239b20da288faa3e9161904b3d23fc73ea10e899c03fce23fa9233901c829fa88194eecaa10d7e3c2da355f8159ab76180b9aabebfe66888cddfd30cd91db4161d2205594fcbaff22bacb2f74fd0b48b7ce75c456b815c78e8f6deba9556f8a7aba7dcabb0dc725930df7e34dd741246bbd207fe5dc3c3959f9029b61b1baa8163c5fc9cbdba0df0c8201f12cae63f5b6817cb97b223d4154bac88fbe35d7e323d0dc255478e272fe7db756dfb83d5f8ea3db071e3a1f6fbfe8675b5cce0d83558b6eae2da0707c828f48b7cb207760bfbd0a8ac40a11d2cbf23d6ec487df11f23eebcf12eda1cc2c626453ab0158f580abfd737fa6cf)
(pk 8 24 0xb20f1137eb945bf2184d6780f16857c9b6360deacdfe51dc19d743047d707846a86fc1edb4f8786bafe46db067ac1e21723a21bfd769b77e4d70a033a81f01fbe75d0ffc055103112f165be629f03edfdc956085263d21fb9ee17f237b957b6b3d437cb7f74b3d26b923d28a015f2d5ddfd7adf37dd69acf2ca1f5cffdb35c368e2736e86ab5237a440f412b4bab6bfdbe9e91b9c07fcb667cd59b64f5921f2aecf23a9319565e238d9ea1b89d230923be64407a9896d71590c35d3f556d86fadbe47f503db243fa48b1e6f84ec44159159e4cd92286c19e5fae83787843d9f1e45a1aa9b62221fd))))
(br 99
(pk 9 27 0x127cf3a3cb3d4c1265ca3911588ca270baf47a0101d3710996f3cd92586d422b2fc7cc78de888a47804fb2af6c6731f7ff6310dc2fcc656dd9760f622b1093ebe4fd1728e61c339e9a7d21b92493e4bfdf394ea4323c8a12cd738b48491fbe1ba46899bd232be4565f1ca38219b2513a2d87067ba567cfcefe27dce1b698c83dca10db2532cf4fc3cd5f4ef914071e84bb9d232b3c8f59f3e9273d08e61609aa9fb028b43ae9656784309a25592d359af72915aa57be3be3d169eea64507a5fa9159ee8a7d8cebb36588abd2cb1cd19372591d8a535d7c97dca1479f24a63a89c8e6586e4500944ea1647adc141b3a5e4a63c24bf5d43996451d00b6d882586a129f481cee011d45bf1d862691cfb48cdfc65dfde794642a20a5b54cd925e68aa87924b5d364499f3e534791cfb1de460ad35f21d4794169164632a16323392d444339144ca9c96c34905c5112ed55b61b8842717f1baa8cec56cc5a44ebb0573ab437563c710c87d4957b673bb8863c21afdf21e2435df39b2be0514afaacfc14f38327b7c3755b6623e3b0b0e82b7ea22119db6771781ea62081887ca10c74e415cea4a16394fcad865e57bf4967b1407f2030f)
(br 105
(pk 8 33 0x181e73139eadea2719cf5beba5f8f66f1c8c3dfb95453f13d5078e4e3d8e554dea16fc7a138f827f229cf5b213934271f87972a84443dbb23d3c4247a98be7d86ccb9fec47a3913542e5299bdf2210097e754627f1e370113a9f8e4a63293886f13645ad358aa21f9889aab3edbf1ed763d450376fc7abef96fa6eba13109bd5aab3650f658dfcd49157361c48af85f52c7de5c672294c9e65c422f1c257de5c365a4673a49111ed435443ff3fc2aed678e4e53d31d709cbc3162c7be4ad6fea9bc42d73fd966fd1547720fb7cc3e3dae219ffbf2b)
(br 75
(br 97
(pk 8 33 0x37a6e32e0f98b570d40fbcb833c86258501f8f2096d6152e8e46bff81c4e87c8cd6c53f495cc2a15d64dd5a07e3ce772679fec142c1f43fcb9ceb69f3aea739f7ccb9adb0a89cdfad4b30a92d1ee531adaa5e47cc78caad2fa844ee60f5f31e826d0251e27209b54e6bc2df28a48c960cf20897f3761e8156bab575be2f99542db7acfd45ea2fe65a6e71c8092692dd5dcba160a32bcba85d62713f350873ea1086ba11d759e6f9caf8d765d4b9afb62117f0cf36eb50ff705e51ef90d8253fd719465f7d42bb56e0e7426775194d724f)
(pk 9 38 0x48f7c0f5d8f921b7c82e929a6e211eaeccb087d6e9919cd8a621f1cc648f7c4b2b9570c657aa8b7937eecbb7aa2d463cfd98a3fcb9839166d13a9e84e97621f2829d5df9fff148fcdfc083a8ea15daca160a04353558fb6ca60e525554407194fff964210a5da38c63c91e04e888c4151401f4f91c1f83c7ae521d522996db7739c74cb312ea91dc2a4a16276da3dbc10ce81ec1ca62efe51fb6273132cde9e3ff5d64cbe414910a16f2e4b4f82996114789c7a457293cac149eb7ca6eb32ef521a84422f5691576c7c8207a25ea62a24b2976d833d67b0ccb8ce7da7f558391576212a9151ce8432b04f949e8582fb87a10d1e0af924c420153aaa7e74261d6f3fddcb223e6e4e2ffb8ac078754c671ea48bc82529e1de58780a7594ffc87722903f39e6ebb4fc5ae91eb058132e432ec4452c4de534913d55c8bccb18a2bdc824fa3))
(br 157
(pk 5 16 0x320f8f4972aacb2a33c5dc17148b50407edadaff17915eec5)
(br 81
(pk 9 31 0x137270445f1baac154450d5b0725b4d0537eae6aebf8370de47391106f9a9f5173e3e9f9f2d708c781c8e659f6eb6aee57cabab02416f6907f69a5936c6dee4bde4ab6f94dca9f86f0f139f25098bbe3701d1e48e7cf9d327f0cfb37f34df23f361e271bfd1299be1b9070aea10a0dd441467199f8055234fa7e47db06fbee529899b9d0879be1f12ffcc2a372390f47d58f5b23ac93747939d7bb10534a327aa23c2274cb89d3f0986e8a21ed942a23db221bb88a8785c47b6cd6c248f450afea43f4c8e478dc87fcacf3c437a121f027ffb8c67e75bc84d54ee82552f142a23151e436083e1cd5a44a1b68cb938dc1ba586c32608a7d0e0fa78a11ba1f15844431c86d5633887e47577cdff692ae04c43effc2e316ad750475701107f793a189021f9972151ba44364f55bda504270450564ff55f711fce2589a1b2fd45ea92c44e2105df22b10c5fce49ef755357247bcef9bcba44302c7884364b7713c4e1e0f)
(pk 8 27 0xa6bef9dcbdeb6cc7be6239e7c231e315d2d0d8dcbb812c83a228e089e8220de4a1c3f4891cb2c0a09bf56a30763d0b03e472ca8fac5f9d25f86d22bad5c6e130ea78c4f48ec7dd6a3aa2eebbb8530798b1f55a220d0c43b573a499dc7ade48551ec7c15464306e0132ca1db2b357052153ba3c560507a4556d92a9d237271be433b86df24f2dd2249bc47aeb0ea3a8c60d58f7282a91aef96da1cfb3a6fd5828f63d1f6c4eea320a862b5d279236ccdc5292c7c7a5592c8f2b9f6743d209892d9dc811097d544e531b90fb66db640795b949f0f)))))))
(br 158
(br 122
(pk 9 29 0x14c4987674a646fa2f4a2114d7c33d50bd77bf1dc0f1496c0d43a5108ae064f0ed4c9087eac0cee2f53a51097c40a98f1341455a9126761b869b3bb129bd4cd31dfd1a60f32c2190871539cc9626c90a4f3c1aaada10c694cd3fa057308616c50dd28169c971e12bcf7b8698c96a72fc770e7cc2cdfc1519e7419d4c8fadc9282123d9b154fa43de1c146a2bb7c07bb983de5b4bd2aa8818595725d24b69192c0e42c0b37e563bca4144f1ee911eb779ed3016433dd3ea64f14cec07134564b603f033f34d3f0129d1e744e5f8693cdcba5d5748e4a531781e56d5ab0f63f91e9f994ab2692cbbeb6fc14df71e6f259749c132184347094e84dd776145b63dbe26aa81e60d59583d4b7b8193d6d7a84ca6aa2b0aeac6e16e372b4739fd58ae4709868adbf4121c95bf379bf8ca5595bd4372fce64b921d8280b11cc8791a7e9f217d2495fbf627e76024fc02148e5d490dc86c539)
(br 157
(pk 7 30 0x2531054fa3eac7b6fcbe216b8e355b78dc3f1e834864fbb94c77c09bff7228761fa49dc432294cbc0a0c7180fc7d5a86475d25b22b04cbb7e7892bbddea9bf658deb22924c05765d12468ed28377e592ae3c8bd223d8de2f753804ee5922a09bf03d1665e29d6f7a3)
(br 162
(pk 8 28 0xf2e814b23aada35515ea46858d285ee455e94d6d53b5cb20d8b37c38140e0ed8ef83b62f7066bd52ae04e814ae11fa33b8bc391596e0a595531321bd3a093c7522837239d02a9622760b022b555148c534651a990e72e316b979dc5bafa160532f3c5b67c371c448f5d462b5501fa63c19dbea1871e81a8c56d73baa834bc825b80e8f499741ba3dae2b31a8e7ca407196fc7adfc5)
(br 97
(pk 9 26 0x1d46bc4ab05d4c71e14fa1d87d0b1daa4f4fd2d8554669bb9bf7d8675318adb34fc7a0eab70a537481d82870e8d3b490a9eb60b8f4ea6f3ba50e98c9c8707588f7e9de9c0d624b2fba4070100f8cb3d6c9fa5bd4f5013a2b95b37a8c3abec962e9ef37df5544e5327804eea3ba1698f1d079be509d09a7e7715cadba465f701e7aaa884ebe41495d2643d06028f48ec17c97dd2aa744e1f9dca64f5194e82858c9bf277e21d2a4d8d4e0381aa3e23e3c8799203ec4a619016fc9348847bb93e0f42dbf31df6aef90d034a5d4881e1d638255a868da5e49f20e00c39147a1d2791831fd9d098ae9f89614d30111cf61ddf89c3a7a42c1e061d91a8c9374929c89f012993c8ba378bdc72d5c0f033be2825b6675886d03c7b3915aa94c6374658a778ea946feb5381a8c49bbd1)
(pk 9 28 0x47bed591ca721baca655f18bfd71f64aacacc09de7e5b52301673039566f32196b80b1407dd90eef35d2aec193e477b81a3d8a921de7f03bf23dde92fd92dd6bb299274637fe8a3f1609c6438f3c984c4e21e3c190f4331f23cfc7a01d5883915aedfc3aa5087bf1a6a8621bac966ff465e14ffba343b04a6f756b7ebb6b84d0413c38191ce9ae0f115ae06130111e2d571e452152b63d0fc8f4f35722fb9bc262790ea6a8191ea612e3c0a8bf4a192d24d5d56bb239bd16eb4fcbf9d03299d90e8fe312c64d9f598c8647baceba1d687523f4d3ac29597a064525886eb2f036b1b4c0deee64f1e94d54472188f809d61d965be92ad75a840d7eaa1371ada2b2a97efc3b15676f525bf4121c47b689ded26fe055bf02f9700a46eb078754203cc6bf12d14dfab6f701e9e3d23cbc82922b48f5c6b1)))))
(br 162
(br 166
(br 172
(pk 7 21 0xb7a61f4071aa44550b5c436d9d47f2a83c1b99a074f187e934463bf80e3715c4b8749d04064f3b4bdc8a219ad8bc370bc74de21ab7e876a43ba13d63c47eea0f1177afa13dd9f4ac3f27bdd726f1f43f8dd2c28430545914eb093dee8cf6b8dc6f078ac0dc62f6d91ea42b1349c24f45204a93d50aa6d18b6a1cc31190424bd1ad703f35cf)
(br 188
(br 119
(pk 7 20 0x47be8e8be372876c76c279051489deeff718ed0e8cf0906ea2e369d09089ea1ab4f2be086bf2eafa523ae91dc2b08ed19ebf06a84ff7779e8cf1d8e213d7d424d172211b8bf0aff2ceb9e784d1a12f2624637050eaf8bea1055b437f724641872ef57157dc7e2ff841bdc84eb22c9356e18c69bf775d9647581cd)
(pk 9 31 0x1f576b91b837f731f8731dfe822693d23ff7a92c389adbea859a2b9764ead0ce4322cec2187b08657fc78d72ebe3706b78dbd72cb02bd23c6e7a2f8373de511e4ef706744f2ecc2347c4e7fa09e9bd0f9ab8df7aad5de150dbca7b89d5a8f06744f770b497ceb0875817ba5887f45f8fc29caf703278f6c2a16d84e7a5e6b80a86a1f3a3e56d76e32d2218454392cd6cb719d4327afdc6bb10cfb1e1fe69dc872f0746e7d4510dc6bb17869e835e4c6d99a340723209dff1063f8748441a1aa1e8cf4606a0a1f1ed463d6051e1bb57035053c0bcad70690dbf3781bfcac63ff487da6b8c27df87e13a2c862b21dbc1bb610fe84f1ebe0f5bd810332b07069541ae5b6bd6068471afa868cbd0d08656d65bf03e6f6aec08341a7983beb68781bd4e5f760487d0f3a067d0a8c2a90cd2b9bdf931da33c373a8f7b8ad64cee1375c3bca0d126fe3f834f71b89dc67bfd166b43b54e56f03795ee774e21d1dfdcb232bcb87e2f71eb874bf5fd1ebea3e9))
(pk 9 24 0x2447c3896e0d6cf24b61e28128f3cf1f9ebe1e685813196e947d0f8705ee64e1e5ae6a0b6e2d51585faec0871439e5dc31c3e98c7ca05cc76046d13b957aba2f2ee181c5b87143b4d42f3e161d27a5b684cbbfc6577f3cd19dfde7d110473c12551adf47819ac3954f237bd1932dce790ab7f85835b2c81f7b0fe786d87c43de879770947a1f61e0e17ba43f85e5b9cb9cb53487ad21c9c87748130e769c4f948ce03c8b0e09f75f09c9a0dfd7cf2c23b54d03e462b57c1fc6532e27215061bf8689ac28fb68374b3d00d7e9cdf034f27cf3e46c330c710ed3ebff81bb940f1bfd503ff01f761b514128253bb837c213de835ffae47c4f1d44591afaa69dd1e25f281ed71db0836ebb7d851e9e1e937fc4e7f8db4e0ddbc1bfd0be75764510c47cde8f71bd491a92ac3d8418bc0e1e4ff6057607c8a061b9276da3041c1e067739e2f15c72e03fcf1d4932ec4e7aa32289afb47342f069d291da9c397d742d19e2b89d42214785)))
(br 173
(pk 7 27 0x50aca92f4f4825348cee8b28705fe1b823417b886a291c3a1f0507ea4ee08ee926535e80edf83cfbca0718f10d82a724d5415ca7479ebfb315aa4bb3a3d06519902b0a8c8adb6c80387118cb7fae037d7196d079b6a50f5ebf6a335b393dc0ee40352a1df)
(br 187
(br 103
(pk 8 27 0x73232fb955467478480e9f24616b5d1e33b6d7d42aa422861f0c0991a8586aaf262461c909b2ff5f80e73d545fc372a04d74f10f2321f66ff65e447c7539e859d6c875308f8131bfd8606059d25308191c3bfd86b49236b8ad9184673d0b3902ffe5326891b6e84ff7d91c932f9ad8ce48d5363dbe06879cf3fc0e533282fafc46d994dcab70f2bd2870344a1204935529e108e236fbfc373096819831e5da784b5f340913e6a84c8cd25b1189c5088d1ccdd9996323921dbe4f9ca46274a3e338180ed7d331b108e21b14798cd7cd02e64630eff511c85)
(pk 9 26 0x3c648d4c65557b80fbb05c5e03c8e2b287a55bf4bd4f22c871ac16b89d4b9474e9fa852230917d11eb608d0a86e52e529bb842be7823a1c209a749cfd2797e8ca10623707be914576d278bca4fae9a328c9c2f7d8a688fb638f00f3dc6f4ff89ed772886450d23cbcc472ad7fa8db214c9e1be9a8d4472640dc65ae4f29f1a8b02858b273e1d463ab0bf6772dc0702a2f498118c6c50e9f8f09f5cbae4d752a3568b417728e5dfe390a3655af3c65725fa8c5a6586bfd84371354239060e41e6bb643b83c76d7031782ab63ca543095188bf5cb9a7b84253611d93c6d38fdd720f23cee14c0949789e218d04ea5558f884854a6d75b4195a03fb4636cc546a473be6fa8ce5b96046414592d2b17ed348b3db4b997215450dc456150b5c271a37a85462f22b61ad72184ea5c4550887760dd5c77229da5640f28f7fa437e0ada123208e85844b8cb968e437eb03428a60ccb43d55840f0fb52e8e10c058f8be56a10140cedbca19f1148453db2ad1b64a330f597c0a93cfb1ca8496c15b69186fffbf))
(br 103
(br 215
(pk 8 31 0x9184648c8aeb196bed9be91c5916db22afe43d521cca8f21edbc3304c411c8cf5a10db0e7aef8e37ffa1224c307df88dd603823368e4429f317e4c3937f12098718d0b575ec8c91b07bb24621ef8ebf335b632fa7ae1fb8de1f6fbb9710a1e9f01cd6c372fb34fb1eaa879f73983f837d754d45be8436c8c8ce48c7db14575a3cebc31a1f6ad6b8f5eebf0642c47ceb9185d5e7a839ae072471e8cf0465717e7c0abf1c96c37ebf91a7d19fd243c49ae453921e841199ff096768774aaa3caa8a1883c6e22b7fee6af7a316fa848e65335267fa981e1)
(pk 8 24 0x2ec9c43046310a57290431b7a21e84a621556d8bc94e0a8a0e555f5b5694c6543d849c185f9df72e15c931c8ce533e94c9c8aab838573143eb8571885eb04ee95fc21d0a0b35f7c74d0a8bacf7df0690ca57a659bc6ca2aab0a380f10c4ea17a81b0abc97daee9198f2461c5fb61b0bcf6cc1447c8b1ec132e01610dd86d9bf1c918d1f609cf2291e0e164785c8f2700e2bd071bf819d88b25ab443539d9690ddbe23ec3e5126789cd00e11b0a82e8700ed306eea8f23fe91ede2fd494c0c659385090d417a16251539b2593994cc60108c0a92d82b4c2542648f23d546e4523caef709413fc076fb4cf51950ecd2f88c6543d2b70465088a0c2a3cdfa851cdfef88f0f81))
(pk 9 30 0x21c87f76045fcbc823de32f9c6a638c82bfbb285be5fa313db27ba3853411ca84debd6ffa4a1c27b94f589e457b94eb8be87e53fcee291a0b98b08b5822927086668dc1b9383c625629a330dc8b92e6bc8dd04612bb4d4eb95181a984f0a2b05da6aaa3516150b6dfed90779bd212ec125b5105dd67d9cd86d35380ee5422b1058992460ac2bb2f1fea7319e4821c5a611828acc5fb3bcf81aa413eda1c8a87a2dbe1acd6045bf4ee1e5ea97d0f1eb6d493f0431e0833e8ec9edd5b60f13c074603cd2842ed901b086b6d8207a98dfd2b21594fdcd75a1c5e6fd14a5ea99b1610cca56c82e95c9bcbf46ff3d419d237148d1231b83c06e8343a67a88572d350b6d166f0d03df6035312325a1e23159d818a150788d545e532281bff0db4c32daa6ff228860653af1e0258735d22b3ed42797e390496c3214bed3247aed9b947293)))))
(br 122
(br 151
(pk 7 23 0x4622e6e7435efe5dbe61dc6ab26e340f81e7dbd3efb8908c73599182644fdbec67bd439aec375eae82e25f4b23ac9012349baac15920d5929b050e477e384e4739c8bf601858937a08fdd376b66dcfcf72463713)
(br 106
(pk 7 23 0x1f4fb7c8ea8232cc5371a277db669fb35be48c9448264487336ac1649f2abc524c1a673e8b3769bbfccb9bcfb6fb7e9fb05f2427c868ddea394ea59a2742613b8d565e0948c2fc29d43e48c252be95b0ee0524fb8a2ff7c1344d5df35605eb525dbcb828459e39b646658ca499178a130f1d64813af7e8cf09e7e2cef923a20f)
(pk 9 28 0x296f9181ecd62c9605223a93c02fd81f4fdbe13bb2394dca0602e36af40e49498b5647fa718e3fc791d1026ec42f3c0dcac100bf69f84ca62f29d34123dfa986e0f1e9adaa69f4840ba48f537629299dea13728194a3f8efb9fe3176cbe6f1961c0c374dfe43a8264653d603df428a62f005769b82b14ab7c834679bf2f0de4629f2e54d4dffc3ac173b34940255891795c06d6c1b059f8a689373d67ec527117949d491510df7c3d97e262ecdf88ce86e13fdf7015bee57a8ce09ab379d5b437718bc27d60d8bf2123ac98ce5f7ba8ab5c62f09bd46836b02eb0e8dc142391bcb98ad6cc59f9fba20dc4c476fdf7dcf7ff0dea5bf1b28ef83c8609cbf21b8c87294fc272319c0608c749cbbab17c4baad227362859271956fa4362a7e1310a1dd60f1ce06236fc338092429e22ba7e1731843056698d446d3728f58a44dbf7425e51652c53167e5a42181f64cade50efb9c6670eb7fe8bc268eb20edd87448b4757ec029f84ca5f2f741)))
(br 105
(pk 7 27 0x19121cdc29486e00d162f91a7adac9adaab2ca4a168719494930256c86dcd918d90a451a87194d70dc9ff63ec50d5ffc6bd4657281b91afa84de06ffeec26989d9eba613478f44926724c65d688a3d56aefe49198a6efb26e3d593ffda4e82f17e74a47aab0dc430ec3b1067b7e4ac57b4be465fa2cef9ffeea3)
(br 115
(pk 7 21 0x13bdcbf38ffcde56c91a86e336d8a49f60afa9fa285e119267b5d0eefebb7a054a7fa1d45a7bffe3a2f0993d6d1b43f37aadee59257c9e99a628e0ea2b7dee4f7cefcdb1deb24c6b1443)
(br 97
(pk 9 25 0xfbee26e3446bb337fc8a3a92d3f4116a462b92b7cdb0d2585d6cea6ea576de9834f643b1bdc8a910aea1921212d7e24a2ed917ae219763d1b4887a1bea117ea39f4ca34eec9b8d10c8f42c4920dab1097c36d0afe51317a9370adb252ad76d997c09d73d10c97c9b3098706a28effc48c4a1c4b627ee8e68757c927ebd5421af77584ef9d3fc10237e4befa5fc82c9b994d31b67e15d447b9a69d09d3eab63d93a8cdf3e84a4676927dd8f57a07c2f256c8ae30992d3fc51762b4f631d708c5a3b75d0b7c96416495f37ff2bd3e7eb14a39a75477426f76e57abe4e8c7d70d279ae7a2d0d89c48efa889df52dc6a36f491182eb8050f231077518d68cbfa3ad837ddf24b204fad90cad7ba4dd65d3a04d027649cd2490493bb36d74dfc791a3ebd10d76125ec9df2454248ce8cadf2463d922d7ca1649db448e882af5aecd4a05c3575855ee4a3a6fc3ffe6fe283c49db36fcb94d9abac14380421942351a4dcec8c1aad92c36aefbb145d92570862648c1e09a3e9)
(br 118
(pk 1 0 0x27)
(br 77
(pk 8 24 0x3b1094df2879bb1524576f904086866e0d50c3aeb14e62b8f691a73df2ec828a74350a1e26cc2e08d0e821d7ea7f3702fbf0fc6a7315c3adeb7c3bd6343fce8d0e90d3f20a2b126e21ac9f588da166b66357ca7f372526fd6e9137ff21821ffdd3fe88344834f60ddf37b148b56507278da82c0266ec46a7edf62964266f50a380abeb120bbc775b2155e87ea16fc8e4f24c681f3fc74860d56c1bd2126218d453d6c455937938871a0f)
(br 81
(pk 8 29 0x6154515dee62cbca895b0ed09f60dafe6b6e529b7c824f7184c3b3fdb21b29a89f67a927fcbf559d26e6ca89cd436db5707ce9f93a2703e014f92b6d6d252e42ad35ee7dba5aee532e1b0efca283aba0bcdc9525237b852afac10dfefd8970a6a7c0faa3ec19b82ef743a79376697823569f63d0dbd53e9fb5c8ed372b0426e312e0103e73298ec9ef94104687511d574148a2f4fd649b9c6d90e98d7e76931f43e8242a3ecf44090c59cd21d15eff492ab7b84c268ea4ffef8d0f9dbf712505be3b1d6fd8a1f605d60f)
(pk 8 40 0x1b1393c45492282beb633a494b8f4eb7e5f5094c4eaead727ffbbf83f81f09ab445e37cba452f21078706d4211d8faa46213c4f49f5f6c85f7ab7e747a2703e8a22a87a4ff3a4ec7a93c61ca150e5f2fd42d919d2442264312302a7d92d15f232605fa5c67feb9fe0fa841fd8ca262274913ced5b0476b9d2f90a84df2e52b66303edf8743fab49e3193ffb8fdc004c60bfe33ee4f50c43b6414c6d5c74860cf247f256d46ac1db947a436d98cfb06d14bc3d6f017cbb5738fddae7341048285e5726edef711f2b6366dbd61f88e4510d22ab7a8eaa29f874284dc62fbd1e5ce84bdc942bb6c264aaf7c1d5d22ab57e5df56fa7e32ab09b8c5eb22c8c88f0e0a2718cbd0b74d9127dffdd6499283c7bf188610c65a7a1db653248fe6e490cf36d1477e8d)))))))))))
(br 158
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 143
(br 121
(br 152
(pk 8 23 0xc29e1b2984a3c63ffe0d97f0f576110d93e3ca74613892edf2bf3a47ab608bb89edc44c1d2743848447a51353b04e9eef7ab8cadbe4ac4f299ec43d13e44b8c94054e4ff6b3b8397ce9a4b53ac98d4eca76e2266e2d37aa89dcbe563f6763db713edd2f2e132c978754444ffc261b0a88d8d17e1dc304958475c3b0ecb6a7bfc19e1315b0c4f47ee277b0afe61110eae92c84cbc3b3d1675c693ee3a37c90c7d80cf1cd19ffc67d8bcd4ad8967d4e51b2dae52e297218ff658d93ed661af87a0da7d9614e7f4d2733b8c4d107667bd4fb09916a6b26bb2054e87ce35f9963a97c36bf84e51dc6a81129d131092b03ea708ce65973b7913a1f7a97c7488ec4a75ff4fb4d446aef088bc683)
(br 154
(pk 8 30 0x39436477c81b5c4e0d0f5a69f818cad9f3b2f247009d0eed8163c63ed79ba1c2e05d1f561da33e64406f5144eeda458f8aea0d3c7b10c7a9d11f19c568731478282b34e67481159266b61aaf9dc0b1e6b036ebce4700cea874df0c399d63e91eb987226185c4fdb0e81883fc937e9087e7fd875322b097482e9124db6a3ca10c0cb23d63eaae9131bfe1d0305adbff13522df91d1e5f3fc17f948c6923e95337f8111e7a273596ee5519964793dca07543a96daa590eb1e72832460599bae0d39312db8107381533a2201d51d02fbf12e0e447d5450ee9c5)
(br 78
(pk 0 0 0x0)
(br 162
(pk 8 24 0xeae97c0a011a6fddc1262016b538ea1c98ada3a9dcb79185d6233a8e2f34bbea5d612f0bfbf3d875adca5f478bf54ab85167a5f728e4a75774628b3b04f1e6530fa874841da30085c71c8fcf014ed383b8b48f3475066123f8c1547d60e6eb34345e5b94c0dd6933d576e3759232fb593f6cc2052389d87ad3e1391d8402ab5198d52ea5b1e8dfdaccd6b6dbc0815cbc9e1b4ebf615bba8d56ff69a329263d063945b6dd2b200fa46db15d647909c0d137e55063bc5)
(pk 9 27 0x3b297628e23ed722cd4692a7c40d59cb0e613da8cf92750cbe43a46593edf2e96163ed7ff1fea21da5983e19b8d50e9e1f7bf2c86c0a9eff5597d7f2e99406a7b968b4d50c47cc643fce5fc1a94655597eec13c6ff91da621518ed5693014f951ff1aa7e6e498849ba3b1f13aad96c50c84b1a9e1386c48ae69eb97f30c8d46abdb28d3eab5da86e737edb1ac51b756367fa50cabed60db084326eff11f8b3933f571ab6c87dab9289e7c0bdd037855ccbb028bcb346d2c9758df36d0e629afc9ae8afde61051af58bf5f3ffd4685910c4e3546db6047af55597f7e743d0363bfe1194c6b4d6baacc0ac87b219563f0fb9bb5dc6cb0f4ca7f89fff1d9bbbdc6776062cc24255d19fe932ee44fda52ee28155649b750d10efcbe55a8bfd8ad62ed7eff87c48c9f376fcb2499383)))))
(br 109
(br 152
(pk 8 32 0x3292ffcd606858056d5e91e078150e197ca62f38ce4318f910e76638d774232afc53ff82a1be89449e7e71bfff625b0e7c8f18f1a8a50397fa5aec39cf37778bc4b2712738ac6d489881e82bc60c8fdc40f4fd9379721d1e3d59323fcb84815d3027fc6a2f47b0209a2efc2604444fc27a1a262b6af522fd80a92d8472316fffe07984a221a3f03de0f64e5e097fea3ce2f2cc49eaa2222334cc51cd10912784a2a6090e61d89a6c3fb0270ff9ea39113b2ec116239be045ec7c64d64de5dfb61fab680d55c62f626e33e31ff3711109bf18f45a6287916e2c24b4f844e447e3efaa732db6c206271c9d09c2e516e2271c89a499f64b09be5c6d61cb71efa300df24df8d0ffed3d7)
(br 154
(pk 8 28 0x2198e0ea789b48625d75f57aa3371bc6ad5d760673f507d7aba4b6126b1e384df31e4dc769c282edb0297b761c21a9eac8fa348865cf6db1b4170a3122b48c757c97e56e288394c755e49bacb6ea81fd1380facebbb21d58acad25c721304bac8fa9e6e56cab8f51048e2eeb1f9bcf8f49b926a27926e91c88d4bbb605f5c13062cae9d1a47b5814ab765f996ebd5cd5e1ffc2cd18622bbbaea2db2eaaa8d1fd619512f02e2ff50931afa918e90c6bfef14ba32a462ffad4c44ba5d847e6ebaa2db30e1da6a355a9d8a47022ac6876e9b7433fcf6d5c258dc7c2b6f2d22999c7f8d4fc16b40f3fd8f0f)
(pk 9 35 0x1c64fd2224c29264e07aacba85f59de5b842724c4d2f81ecb4582b851793d53f793122144beba18010bfec0ae359398446a72aa2e83c51945d1a21be584d718f5dd9aebeef3a01d56131e38eaf6ceb054a091e1ba17894fd8a357ede291251de2fba0277b9b34e50faaa3ddc0a5616f1e2f0457ec52af6c8fc221823fb4dcabef018864f3e7971d6166e06b26f9e73024a65e44997435c64e91c287c48e1d98c5968b4f8d66e258bc9e4c9beda86313acd08aa80e75849bacba767934fb6c65c2592762a1f01dcecd557715a3d4f441136d1e47978ac43ba1d7758886b6805227518d1252eb0967146b18ded0c08dd47ada5948b173445889d93f370dabbce0158818d48b5c77bc1d2fc0ebd00e13b605faef488c92ada9be04461dc3c09759880d6e27358e4fbc6605265d21b1444bb5d9bbbdcf4625308d1fbb0e0086b316350fa8cfb14c49e1e32b66580eac07f27cb2e3563e739ee6e1466e37d5b615b2cb0aec5f9d8ae738b069efe843515f629ac9b9d30eae11396ba1d1eebff)))
(pk 9 29 0x6bb5ce8848e1dab812dc3a5e3b17f1a22c548928de071e23eaf5835dc0ed58bc02d72988ed977bc170efba725bbac39c529a443b0e51d1633bbceb6c1e9cf19561747e10edc68f038781b1d885f37602375167bc6604f61d0b87aad877eaabbc34de4adb272a82f3d23ea85512591c4e5bb7d224aeb1765da1e27c0a8996220f1d44b77ab1445bc00f8162a888832a979d6dbbe1f0bb60424457a273a1fbeb6c34bd2f05ddf43047c20ed5c5b0c2ca3ed98684d5fe8de4e8f1143c97a40b9889d8540f9dc5eef43ec550e1c563021deacc0851150bbdbc7dabdb18c39b6561327c7f90ed118b1eab551584cee5317c3c2fce93868758a8b42c36f909a7c5e91512cceedf43d5643d642f1d8f061bd577ede5d642ad5dde0b8187efa2ce28bd0e2b2b61a9121ee23a5bc433021ddf6b84d42628f511d9d3161daa90c1f90705d1d433e4873b29b5d1edb3573bdd8b34361847e8683a8e1236978767a605b8a2c6d2c8bc41c35b6530fd0f82eef1e93859d713a3df4ac2723f0be586d710d0fb4d6e20d71)))
(br 154
(br 121
(br 157
(pk 0 0 0x0)
(br 151
(pk 7 20 0x3d23e7c4eb89d1718b09843776bb9435eedb43e2e2562d48c92c57cb0d462ee4ae2594b2d71cff85716a7dea8b09b0d1e1a8e11f6d8effe646da7ffc4ba7ebd15cbf2cb4cff7d6cd3f7c89c042759827ddaf9aab)
(pk 9 30 0x146185514929f4df2392992e7c0f84fb6350d61c062ffad18bea38f0e57f28c025f8905c68c53971a328d4538d57c8e49f0ae56d9551daeb2aec7b27c1869e9d159dd5601468ca742397f13aace9bf9653d1a8acc3876db33cb8abc80426c40a170f5027a9681f8cf6dd6c1b3a3eab3362db6572e0f46c7817f26ccf439ea06d7c33d5711aeb2eb5944b0b46dd8b2b6cb88431a03efe07d24aa6d7baafe8757665d16f50864efd9a9f5eb636c9c436b8d4b290eb8816a9971b402f740829feb9cbf3d31cb313b05e2062e2b72b66d1236c6a1a5c4f50f98e535384a1dad8a75903ebb51b355635439cfd6033c690a8175f86c6a595565fdae5c7e90736d54b360a3c0324ed86fe95b0d779559563f9c171713a874f60a21a2deb8a0db5c73816250410cd5dfccb834f6e0b2ef141fd16f57709ff80dbfe272fed34489755a7c7b1d5451e1a2cab8a7ed377fda18218f5f28b6b8a6f91a2caeb7a81a3daf5568fabc80746b8852e141f13c33c5c76ca35fce82e2b559ae813ba87bf)))
(br 173
(pk 6 19 0x5687125fcbf5092d22c372fd1592325ab6ba32916bf4842bfb946e3ea864f48c49f754fa1bbf643ff3fc1925bc399f82874b8d143c26b9)
(br 105
(pk 7 22 0xa306e270d9f30f8f17d7ee56b891af8f40419e56f587a217c99d650163d4b81f37a1c3d10c37519f61b24fabe478e213a609664ef705c3d4b656f584e560921aca1d875581f07beeeb1a1de5ff)
(br 93
(pk 8 32 0xfa92db7a84d430b8fd10cad4659aad5a329182badbf5143c45805ae0921f49afbc94641c7bf4f7b6e8d44be8b69b5724ca632bebacc47226885f27d91dca51926f511e7e17975966555fc428f48c8614be9a8b72905233ec37bb43c5fd73a35c0443312e25fcac5b8cb354425b63569aef77099162697100aa9f61b759663a342f94e24eb0dd6773115ceb4b61b728adee156507565052e29e0862bb0700f75b66332e015578a46cd051943d44c7dc9e4eb9)
(br 117
(br 151
(pk 8 27 0xda3df22fa9b7d3f463979e4ff4cbf8686e5c58623995251e16fc8bfbec4ffba9a2ca31bfa0df5ca5c1bf28fa5d8dc076c7b95cb319351946bfa46591d5bedfa3ffc6a1c8482ba4663897605caef31893ff7e49f77917e4d3eda6470e46adb379bbf917f6b6497f8d08ebf49338bf9f92554263c7fc9533d3e4ff948e7ce9fa9f27fc8cc85332a72ac92e25fc3539a33a086211e89723b0df2ee5ca5db69f728fc6a495377)
(br 155
(pk 6 20 0x6dc7bd4bf134fb0ae9f9abd31a9d0b1b44bb4ceedf5ceb804c34737e1b45829dc344ebb7ffc80a3f1395815b14faac7aedbf1386804b453ebf29f2de7dc26a3)
(pk 9 34 0x21b5c092716b5cba25fdc1219e094b6574f9ee34d7536f9f6ad4e233996bb0d98a894dcaf90057c8eff06c59ad2e23ab5cc545caf92d0f42b0c5a3f3f6ea6eac5cbea3ec8f6ea7bce2b6d1fdf1ea473d53ef210c838370cf0fbff057c86e422d1f5fd9a20e0cf73b942587dcb832a2397c97e8c140205216b95a5f6fd1691885dcb9ebbc883ffa971246e3448c07023030f981738f51d232f8a5d713fe489c47faafe6f908e7a3c6ea328c19ebd72baea81bfaeb91f2891f54cb009575d761a095c45c57df2e508fbfc843252e120b68f9ae19e6ba8805ca52f9a09fd4a5c3762b7048377ac78da7fd107b1e8e19d4443b33eccd0969af7f928e98b3c083723d65a6f9605577c5fca7ff3f6b33a9862cd19f8bf9183647ae22fd39f2bf27f55d665d185f896044e6695dce026a3e546be51d5698e4c5ca21086a6f7246fb28c4e128e06ea321afcf2e12b328be5233ec10e8b4cc44bfdca5a1e827020251b4d239f8432e25fa48d1a6b7467859f3a0e0bff458971d4b33165e54e3c72ffae53337dc341bc7a7c537bd68026d69986fb17e6723c378391c4e753fdb)))
(pk 8 28 0x65c432b96e3cbe55d4b24ff28ca7e91aa8ce66d58b414693ca6636ba898865c6e62aea593eca62106f2308e5c7d4bf89c509a92f7ea306f56d712f1f29be4129f98be5463a971aa2aafe12558d19d463289df27a1e908b2aeb8121837ad0ce93d21719291b19d03de91bab63fd4285b7e213ec8eadd733407c49cec4c632bf3fc6a9674cf8f9ffc32497e5942c5a9f6198c669c2b97f74a129e4ed885d398dde09ba9f438b431f9c35c41cb5d714948d57a6095fc2199410d8624b8d195426afc2a7e095691df2216cd750ec315c9747e8422b1ffd325441473909d3ec9ef97594e1eb9))))))
(br 164
(br 173
(pk 6 20 0x1d04b8c6edb5f7aff84cc69fb4c14431c68a21e108ab8a7a2c7bff831712f171ad43cdedf)
(br 121
(pk 8 26 0x6b46473d0490aca0a65aad0e246b2f7842d6c515976c1eacac42c9e80c4eb29dcbb7ddb17fdffc738433ea2db43b04b89d719dc683d3a750b8aca8716511a473f0f4f2efab295cdb0f5653e40659ff04d19d004ae15cea49d33ec38682aad020d971a19f933e571f50c43bfe35b31d4d6d3f3b91d562b9d84f5db797d0d7b9dc227ceadac12cde2db50da6b4b86ac50fa8d56012e23dbd4bc00ff98c0ee8248e5948db6ba2e2a6770057f6bb9476f709c4b1b23fd0865c67e2e2ba92db7bbd4f71a570861a8bc2ab06bf659ffe904b0bdc1afd0ebfc146dbf45aca08e7ef577b7941)
(br 106
(pk 0 0 0x0)
(br 161
(pk 5 12 0xde5fcbe38be8981625c4f910c6eb286a85aeab)
(br 105
(pk 6 19 0x718230f442437bb4d1fc1fcb8ad1f493166a46ba0badaee5ca5cf5cac1ff0ae3b5ab2aac1b1b8420dd237a9dd743c26e1)
(pk 9 37 0x3506e06ebebf9d7294cde477ca2c49ff2e2599da40200c8d8143d744af9bc65076468e4324b5b3eda673d1923ef6104a7c8efacda213d0c922fb02bac243df0eef26b8aeee02f34524124e7721b099c351d457e317c1ba311f7c9b79613ee7e1309f5f90c69f52523633bc8e28c3b23513bceaba4372b094696632706c33cc3b652e5e6f2599657a25c9c475778fabf1a327693baebfc26146f3bf5c0549dca3af961054114628c2392be3d195ae510d81b5112fdc92095cd79fb4c5f4f050f7e49234fb3a77616f21371dd891a8dbdf2e561043a31fa7c476314c3f857ff068bea37f896f2c2745f7d1d1b825cae9118d6615eef792320836bfa8d19e3cb7935b17f9f947166a1a8fb46365fd2191e786e1071e88fe8d4644252ffe0fe59411c861ab2825fd55d13e8873e71e3e0fe0dadff0ea04d74e255b2db687af9bc595049f248d7fd0f5d6bbe7a42390dd2ba0feab616b97821afba43404f49cf4fc9098053f7ec7943aef3b0b5d46b8b4c246230d67ea13f6570470fe919c047d2b8a1e1335b7ed0e7495e4aac2bb127c71acbd2822caaba20d2f3e971d70685ef0e8118de363f7))))))
(br 151
(pk 8 36 0x52edbe71aafa44125386fce9f6189ac55e9f54fddba8ce0cf10d3e5fc46bb167e78354b957d49fff244bfb6351650dce856c67fc78f23dceb6f5c6f1aa1f8b17df4b232b8d1e13379dc346e49f61dea792fa73d8a2d5de71a8f3423b4fc2980f9d13586350daedbf0d56592d71da3c2787c65099ce567da7e8a21c363bce020d49cbcef1d85eb2fc925ff840d565c300846870d7ddde2f4a5081196e598b7bdaea19100a1c8e7dbe53f39d2e983a2b7b8ee235591a3)
(pk 9 35 0xbf8d4ad3e1eff92f1b14ffaaa19027da8410cf75c3d8f5d9bc3f1ec597e48e8713e0eeb6c62ba877bbbdce8a738869f51205f26206ef254f00e48dc7b837fd1b085fe3375ad1b46a7d833d0e4b0dc8e43fca8d42db61c30f4bf8109cecff491ea8b02c247518d8c4a3e78b017c4b7db361f38bf3d0493648b4c7fc7661bf6623709c21ff86fb81186b0e494d1eef4f06f84d7a13ec7b9afc8230dc250f16f22ef611e8b4e79f6f99f4fc06c4168a26b2f23d8b2e97920dc793deec10e2fd94daebe0ec6f2249a1614fdf30b1eac38694618ddeed9a16c173a7efd8be94767be1eb0ec218edf237a2228083730d8a9fb9dea8af9871f67faed3e6f1d90dbe8762a3d1c0b8ecbc29a2badf27dbdc2350b0e8c14d23c8f2890f0c4ec25f9024fe8cfb23d8a44a347b7e4987ae51015950e3bc09d0940aa3de5c465f996634fac9bdd225fc9342c5954c59a04518f29bdcbf489e93dce50d188a48acb24458730f5c02c484e765101d3))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3.result
