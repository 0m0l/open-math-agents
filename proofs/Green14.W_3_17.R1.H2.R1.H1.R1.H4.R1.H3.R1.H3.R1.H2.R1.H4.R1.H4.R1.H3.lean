import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3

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

private def cellTable : Nat := 0x1000bd800619ec7ae00189000af3d2f41ea79e001e7000ef3caf24000ccf1bc5000e380010400068efbbd000233baee4000320021b0000f3b2ec1da75e00015000043aaea400060e9ba4759d18000e1d073cedb9c781cd3c2e640021ce5b9500057392e4400102001b4719c58003e1c470e000b8709c138ee01e66fe000930005837ade4003420007b000d8372dc1ba6dcddb6d0004f8001e4000fcd9b646d1b18005b9b06bcdab5d000658006cc00112001e900100800141a869e001f10002534ad24000e8d1b44699a1352d01aa67cd5b3c6b19d8003dc0010a0012466999336cc19c65cd6b2c6f9958004dc002e200061000dd8001499063cc8b1c6498d326c64001360014262989316c44002e60015c6198530ec240025e000a060981800599805fe0014d000fc8000840042e000265e9792f6bc4003dcbbaed000f58000d9745ccbaae45f171800151705bcbeadd000d12dab64002f0b5ad45f969306b4400332000a4599658003216458e0014f0007d2c2b016257e0016d000c92baae4001aa0008d000368007015855cacaac569552b6aa15e54cb3aa465151800434002a4a7a9d000ad8006594c52ca6a95000cd80073c000d60005e519458001c14450ca3a8452141800309404fe001630007927a9e13e4eca4a75000678005640035c9ba6c4e13580062c0017c99a644d131800674002ca0007c4b92d25e9640011600087000e92529412a49e000e4499252569213048c9ca45000538006092047e001950008f8000a40003a00007001158008991845c8ca2c469152368a40043200024449112268840009c87a1d000fa21a864003ee001fd000222128410a41c85a0d000e420a8211c40c8ea04479018002ec0027c7f9fd000de800240fc3ee001a43e8f91fa7c1003de000e7000788001cc003b0799e5000dc1e2780f43bc7a9dd0006880018c00076000163a8e98008a0e839e00213001051ca720e638e001fe388e1800190e037c759bd0009d800750dc36c6e9b5000d41b26c0ec35e00123000c21aa6a0d634c769a43d8d12426815033e0016b0005a800678cc32c669950004c8006dc001386398c320c5192624001d600157000df182600c22fe000b62f8bd1865e40018e00211000118000b8b82dc5c96d000fd16a5a400418599650002c1625840009a001dc2b8ad15e56400294559542e8a980051c0022a00132298a514e520a828e0017f0005914250400216001ac2789d8002f09c26c4f934288991764c40018200097000a4800174003c449925000371224809423c4a91c2588d8003140011e0018e228891164408c21e001c30008d10a4240014441905000c88004e0801fe000ac1f87d1023e4001560008300110800850781de002081d875800814000b4398e41d0718007cc00078378dc1c06d0f23607a1ae001a61a8698005d86819c3d8cc2186512e32400356000dc188618005a06017e000e30003b80072c003b42d8b41705980015c0006600206158558001085414c2b8a5000eb0a22805813e00095000e809a2604e12c2e89417849800364003002388d000668003b04410c22884120418001a40005a000480f83d8007840044a0021c0e839800044000141b86c0e03580000c000001986500111062180340be0020e0b82d8000ac0001a0021f001160521402a09c1584c0b02580080c0007c11844090210761003c07e001ec0781d07e0e4003180d835000ba8002a01805c0c82d0006d8003b81404c0a8250008c800794003880781d000e601a0601002e001600280980034c002f80380c020050220204000c3180433801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x21000580000000000000000000000000000000, 0x441158400a04000000000000000000000000000000) ∧
    ClosedState 279 (0x2021000500000000000000000000000000000000, 0x40158400a84000000000000000000000000000000) ∧
    ClosedState 279 (0x21000500200000000000000000000000000000, 0x42158400a84000000000000000000000000000000) :=
⟨(br 164
(br 141
(br 117
(br 163
(pk 7 21 0x8d51bacce0d491fd4b28b48d83737b5fe63bead3c36ada9bd1915aee10fa5ddc8462cf673acba35ef0ba8c494daa316cf778357984d6b731cdf10d9e5e255165cc583436c3d18bdef88baa35ea4a8909cd9fd0cf3d79b8bb9df545a1885a58bce9e2f497b1ded793d7ba7)
(br 151
(pk 6 18 0x1da0b2dc905b3c7d3d8756ca4bc7b17559c2c70d9efbb7343a4cbfc3de39d87b05bfef63c2fd210d77eec1edffb4740f4e96376ed5b33e3e9c2753)
(br 172
(pk 6 16 0x3ce9ced5b269245acb63809cc2642a02f626b7ccdb709cfa70cd8d726bb54e175bd8e0f715ebb02f3df89f94b2cca4a92f29c2d53)
(br 169
(pk 8 24 0x14bac5b31b1129c25e9b5b909c9c2a59da4d396399394f4b13db152ecc2e51746768599a2f518c596a59c897cc0d11a3499d1acf188a19bc5fd9613f6809e013cdf25d8d5008e5344aaa2f4d89c2e1bd4e7e0865eb3394d9491a8f05a1a3fe7bac31f32fc2c2ec9b4aaa9cec5986f7f708a7354e358bc2d43e496a2753de5398559abba6ccf3f589beb72c476e4390cc17cd58a7acbed0ad24efe1c7)
(pk 9 27 0xb6d2a2671466758aaaef2d90e780dcf46544164efbdf036d4eba71aeaa53dff68a75bada67a9fe276a9c94778db63b615b68d49e46a8f7338f106477928b685761b7c648f3a716e4fc6a3f98e9ab71848d1f437cf1cd6ec6a1b7596fb7b612afc50cf89b8b72436060dfcd4e39ed9bcc7073c777afdfd76b72de6f3cc6c37eda9f232fc06c731f4bb5d69bc6b96e9cc70b28b1e2135d99dd69bc0724e80d5b7c43aef4de25897fcc6a5564efd0f334c9d38693da786ffef398d5c90ac4f78deed6e1b8ab37bf58897498c2d8437172ce1e1b93bac8d9b12b930b2cf480ecdd9a26577cb4300ef969059742afe33227799cbb613cb2dc4e035d9cd96ff0269a4b86ce6cb7f530dcb6a776db2e737c4e4065e7f94f139fce6a6a72df2664e6c2f03c709c062a98bd6f64d561b7f31ae2d3655d3894a7171aecb5b2a9b8fe37bb10923879548439cde594c6f125559acb885da250f72ec3f9b7694c9ba7fc64d2c9bc73df9f10d2d9dea3690580677c916ce8947a2f467debbcb34255df9fc2356f17949cdfc95da53c86967e36121ddb2d621681)))))
(br 114
(br 182
(pk 8 22 0x2d8271fad818b642f39215fa58624f839580619877771bc6deabd7a9a25895a6a2c1a6bb49d00e3c0352d7eebbf7d9335c4b1b5620d0968f682e0ced67df14e59db3f56def59916ed649027329e7e2f025b79fcd9fa2d86433eb3b6f6768f6a7589db262674e27eb9cd91bfc2dc337b8f72019c27af4856206cb5fbf94b3cc4c1969619a7d717bfca59b5d67249ea5afcfca5aced632bb69c6b8862f7bc83fc938fe2d53)
(pk 9 22 0x166a583221b4ca54562d2c31fa8f33e25d88b5bb8bffcbba9993721a75bf7b435c346b7b0ecff5dad5fd4b698f62a3fe6adc6d0252cf35b252fc01cd5394c4b7717dac2c61ea37efb235aad7771796b453fca45e9b7bcb6763fbda8b4caf094d761837ae21c0392a935c29fded0201c32c5a7660d5a845ed530369d3653afc06d606e9034d35301a58c5cf73bd87d612b480af40c0d3f66d6b35cef75d7a65e929619cf073a1749aa75eac457a9e58e1bde43c5a73ad0cb52ced344b13a54659df9a9c37a1c56257597215ac168bc52269dfd43cd76189484ebbbd4ef89ce52eec87daceb1ef2b03ad0ea9ff9ee496f0be4a9bb7f75b232de2e723be9e22d8a0c96f2752c08043fa6949cdbeccbbb71fffab30deedafd6f7324cd97a490cadc4ea7248bacddb0debf0feb6a595e063fc08bca5a44ded0076abb0de93de6255b5ba6d24ef76ce47a09dfc53daa74f5ec920383861533f))
(br 125
(pk 6 25 0xc7533f5674b76d4d6b14cfd66418c9550316e0700e0e0b5fc5301b9c83b9993c0190ec5d73d9d653359623dd2494d249b809fe93d933aa2c7bb539)
(br 121
(br 108
(pk 5 15 0xa67f0b426b35bd190b8a79629d2ceb3596de664c0c5b52eec6bbac6bf6c9)
(pk 9 30 0x24aaf29b5e838838936fb34d3d809af72b1c324f3e26ca99363b1af986f7a8c83f4d1b626c1d2abf63dbd9315ee15ea322579868a687b236bd62726226af96f93cd73281a61a0e876bc16a99235994f7922bce5c3445bf0ca652e8b38920287a897d27b236bedeeb909ecc9b9358638c70d45b165b35d1949ed2f86e5349877fa0e3a93facad3d8e1b51b84b313f4ea69870f0e59d94679bc394d58bbc73c51cafa326b849b92b26fed2b49a3a652f9de6b8954beb43c781a259ae532c494c39276af995ce293dbb50eff0b96dd712ad63f0e8a4fe48b589699e1a4924fc4c250c5dae2febaeff56ad762016ba0ea5dd80bdaafcfe9985476b77e8ef0212cc70daf75d4b32bcdc52f8eb1eee1074d2dc940e21a55e62546527b26bd39cbd67295ac57afdc2bb883c3c78eb1c0c5d80a696c15868961bac535e6b34670c83b5cffe28e57c61b7892966ef17604c43106a1e5f018624ace93c2b56b9c032ee0e77b8a9512b5ec9a4f39c0545c91cbcd7e3749a20b54c0329e39935a94c845e9e9caee731b481e4f5db1a903bd88b6b057fb1e1880d2cb8c2c99ecd70bac406b4019fbf45d0ba0ec776ffc83c906dbcd073ef8af5dbf49acb5beba3))
(br 120
(pk 9 28 0x26fabd363cf7d3d228ecb6f35163d96c55f875406d4bb69a7a4547a8b67043015aeee3d0aeb422dfe453f2b4c34dcf0fcd3bb7fad6bf37113d1e2b53b0e1cce69bbcaa3d21f3c57a1f662c51919c940989039766f2790f0ec7e585cab5ce00c4f046253158d12b5870700c92d6a2a619aa7bb8bcff0e0f6a819033256b015faecfcb5eb955ff5a43b90aa3d62c9a930e81d9cd35dd4d279ce2bc624255015dce749e2bca462c9928187f1cd16884a1967926d62b18809ca7a8f28bdaeeaa77e390ec758b2d278d63dfe6b125dcc87efdb753d23e27eb165835936692e2f3283f15ad995e6534516ff40b9cd3d344d53d169b0926e30b2c23099cc05db2958bde0672c9bfca66525d767603785d4a6c50d0e878d61acbcedec3de380c0d02377bcfd4d39ad67eddc3b2bc49b0eac780649736c211a1e7790ac41a39d55386e9730cc493d0cf61881adeb)
(pk 8 28 0x839c9d61abd35d1921c7a439ec943b2bcfd4d5b89ac35af090eb7a968d03afe2634b0f55ab5d16705d2356aeba967675f090f6f21136fc2595e6ba320c5cbadda421aff5b813aeef3adef39adc76ee6592d5a16a6c5e2187ae42abf67af5867305a875b9cd5b4cb9ec7b43d8963d6eb948a5f5daea865c1974dfd73be15398089b6b5b84a1ea9effad6786fd6eb818c30dd22d52632ee861b6838ddc567ad62bdc23164c9b03903b4d547483daa96a71b99f3667b399f9376977eb714a49b7652c4dfd3f80b5e7b3975cefc70c58e722b464d70f40d02ad6bcceff5dc74d2066392bae77aee4f))))))
(br 151
(br 182
(br 159
(pk 8 23 0x1ae4d0af30b590d849fcca5f0e70f4c61b9ed228320658cda2afaa8d6e9e53fe93f5a5863c45b4130cb3b989a1b27054fe27543055148d094217bcafd22986a53d0f13eaccc31bcb7270f1aaf393db164efc590576b0c364d42633398f13912bf5672414f6b4fea544dc331d50db96055bbca4e7eb0da4c27bc9909caa6755a8ccfbe22ed132453c5661b6e899facb927fadce60a65d9b9b796659e19d8263cc4245fd663c648171e3bea9a78c36dd0f1d2bf1fe7a49598fe134267128276f34f615f997e74f7c30c3b3e61b6eaa978c335ecaee6fb75a6ed63368fef305b0d458fe9ab50cfba744436e9b1873315982c7447b4936e418db5449e68324855bbfcf3d30981a379e77e496b8c6b659c7fc35dd5445bac64f4b)
(br 145
(pk 8 26 0x3fc2ccd8f3f8352fd90171e297fc33296c56277f8ff25543b122969f6fe9da265094b221f5ec361f77437f0dc91452d6865bffc29ba29672113acafc76c30905d3821714e776b34372412cafe175dd7ebd1cd9b9ed333eaf17d9c6fe194b4955ec3f38db52a17b7924b6173b5ef8e786675bc884ad2e49beff698c37f0bb9e2ced7325f7fb344cbde1b60d698fe142cb78fe168a08d2cce45aa6d)
(br 117
(pk 8 25 0x142781dda635b5f097ef8161e7f3695509486d3f85c76c6cf59d991081825e77be01d4300f160baa9fdc90f0e70afe79dc8e4e6847bf6644b82928f7edf24f38ed8d50cf133c1b4499cdf7f3919c2b4a4836d25b637be5215297fe3b62f2631f9dda59b97b02e2f7b1ec148bb13b57a252f4b675a4a5b5d569515888da1606af5a68782cce0b1e234a59eb686585fbe3fe32a9dbb47f70c79dbc99e5a59f7ca5855bcff1701557b99b417727ba7)
(pk 9 24 0x94fd12195de7682c9aca73432436de816d71fc7f92bba0e4a1334d939e52c9e9fff47d1b57c1262769cece1b493dab37997c6c0c3f8da178c17c9b21117d5069ff86557e88b866576a4f3da9c1ab2678f690da1bd7e2cc9e73af82dfe4bacd4e618953284c9e2739c44c3ed298a166d02c6da77f1d8e65a8dfa60dafe9ea4f64c5699bfcbe2f591df6c17bf9da1622b23e80b4d08bf429a2db4dda3b59fd2ca4f1fcbe3c39dfc9b6e140b05029b5e6bd02a117dce0d3fff4b276d305e9bda058f1359d559e4796f496f520189b5586d20d59c67b0bb7c30c2978ec9ed3bfd931e2d379426b30b9ed6f621385e2ea8653cda0aff2314f71e53ea84e3b3dbb417e502dccc9e35186170f1eecd6e61bfd546da70efc353b3d77018b6a484c05cfaabceb34243d9ccb43ce65f1b4cbc6b3139e247acc2e361b5da0ab35aaa1a9c885e420becaadfeb3cb7f0773d69d8b9))))
(br 178
(br 102
(pk 8 29 0x16d578d4dd2667669bfceeebb456cf3fc6d98d7ce29978a65a182a7b4f55e5893745ef7cc6ba43a5361939ba265f31653b214d4e0a5f3ab32a3f8bc13960a7beed5d94d86ada81cbeb2d30f09c83897694d56b32faca1194423b526378bbf2d8d41aa743ce9ae93df156d0b00dba33ad8c4b3b265e1a9dc805bf9d35cbea7bce0a2f3754dfeab0db25015bab66d0c6ab617138da722b0997cff1b662b2c379c4a7fb8a5f098954c11a143dda3616d6436f8c1e1c55829cbf88ded0db378dd73b5374e86d05fb914a73b1ff340b6e6ed6bf550c42cb43bcefd56adc7882d99e51b7fc5afdd50cabed02f774c737632a5443a61aea186dba35fb44ea6445b1ef7f35d4fba65877d37bf4b5f30896c871a8215377b9f0ee5448a64a09c31af9e13e92fd5)
(br 202
(pk 8 24 0x1a59ec343ffc6203197135070e0a6f9a6a64227bfedd298789ac199ff3bc259e2428780c92d0f00e177f92313308b1464c2659a49d4cc383be437df85313cf4261bcdd0d8a7dd1313b196d860b25e4c04f74cb996c13c84233c496ada271993bcd70db18d8d504f84d2c9b3d060b93cb543d650e0b69b85341dff0a1af39cf9dab116d0599f43869de35444e7c4dc8fd0d34f0d0e2264cef0b6e8174e9ee0698a1ef349824e1c9a0a6fb74846f8724b5913935860a6b9d199b143c351a02e9a4f2c4ccacade833ffe4d35bfce18bf8fe36650a786779ae1627a77180c12e7a0af935da6b3ba1e732f3d34fff3c65619be18f6f7889)
(pk 9 26 0xdd157ee83bdd2c70cb764c53dcdf0abc49becf6ad30de2aefcda33b92ddfa2758a984a376adc2d347b3ff8b70706364273cd32209052ff74a7da25495070deb10685823ab5fa4f44f138ba4b8129ede3e7751e788ddb13086d468146f0da41906b7a357f4ead132c5be6e84a17ced32ac0b86c6aad2cf00a14381478d889c378c3fe0dbfb6adf9605ac4265e47b4dff7610389dd5d82d0f50cbf21074284f2d4c7f4782425ed05b4943553e4f134ffb2c36b741641f9d91aec36b92e86d5f82e59702c3b28614b5419d1ba41bfa0e72c74e36a59726bfd962605817ba65678eb7c1b70cdf6eb48eb1b3f4c09929a61b2ac8e196384f632c42cca3acf024f4cb332a60e851bc66a69eccab70d86db0c378898c9a7786db0ede29e994f5b9edc8442cbfd247ddd43c992cbf6587f246262d85816c43206416eda5583765c286135882c750fa7819619e243888eac50f46806a1b4c709e2286d970885aaa1e4684cba04e3e9c02ff43ff4cb8380b0e929a644738c721b86a708f6816ef20c9b545b5553b29da3602d6d57772693)))
(br 186
(br 118
(pk 8 26 0x5dbfeef0de67f32b3d5aab1bf7e535b9bbdab31db9ffa7e9bf8cdd4f57674ad7cb74848a6752631ffb69c2ef829ad96835b9be45bb01c69e319feef35697e1e9350f1970db18f6b0cc3bb7b00ec8e64216592967b4d86cd41acccafb9776e9e9fab2df3fb182d4e765b6ed2980774067e85559082cbc10d763b53bb465ce7dd0767f7385e76bd90eeb9df19779e78a6d4bb2efb56f932effc673982bcd4ccfb33fff43bd5774078c6997e1f09a65d80ca4fffa0a0569f6ad5de232ea74191)
(br 94
(pk 8 23 0x19c4cefe8e4769cbeed3f5befb8b6155a20ce63edcbb3e808c860a754c393b7f2caed08159f1a62de333ddc4e1b34da7eeb53f54dba0c83bf74256db877765d976e74e0bff30eec366b11699aade61bd660a5b3f89dba177cbfc30d399fbf3f49a116bb5355832425e6367a9ca5060abb2ee1d7a672ef74bd53e921178843253df813a73294c379fd6613487fa421dc610c36cce3a9ee5b619bc5ca343a4e53bf5af5439dbe49851fc843735d9db53baf314a6b4cbb556fdf9a72d867239870ff0f0661978fe04166ed97b)
(pk 9 27 0xbd1ba1e9fce566fbadd6c4e3de99fffa5f021ec0aecd70b8ebf63d0f5508f03fae1018bc8f7b2d6eca60f488321b26c38f6bd2f9156e8f7f94d0e5507b0e2772c3c65187a3dee98776df0ed0e87b0d662364fd08300e2b439dfd0267c0640ee4f61609ca3c335c3d43af47f0c84bb31ed48f636c60503806c90ec3064f616ab8d47dffd76ed5929113861c1610ceacd098cc8f769cdd699cff5762f47b5e7bed7fb8577188e70ed4a5c5ba302e9ca7cf16fcccf1b3b7e219c0b2647fc4a65f37da7644d51b4cedaff39dda6f8e94c16d971ec324cc8e18a45ca761d50e8e46c0ad971d17bfbf42354dda729c326ed9468f6171ef74845e05f745efd217f47876e199c77266bd397e9316d9e61f6a1ed971794cdf32b4dce5d8e8587b0caec8d79c970be59767b1b2596a835dc39287b29b31cebf5994a9c195e8e73a73f9346e9)))
(br 190
(pk 9 27 0xe45f65f249bb5a86cbe2779c838f5197e0d97862fe12b949c34383125a1cfd398f30cbd33559345ddc8da488349fd6513ff8e4724d31c66361f6824cbeec2ef0d471e7692c6877b02417bfbb7f82ee4cb922dbf89f74fd0c5250effbbb728cfd8f768489d8c50c737f1ff756684164ba9328359ab75dceccaed64c0624be3754d3c4cbcdf704d430512f1e9e8064e1704c244af3a48ed4f13b264961a0cdf35ffc658f0bc356e32c9e670bf3cd3b3fa02e0c2eb292ed872fcf29796f133ccecb29b693c6ffdd6add5437f1fe831d8581b656a93c242eb77cb76cc8f6ebfd878c92ed5d8bcb0b3d1e93c6277895862df0601df2ed3f8bd8d249b0e673f6cb742f170bd64b093b93a0285eed8cf60b4909dc9b472438b8ece689ea86ad04b16f28d63a451d9cb4d0f7643d186d3088364cda1756aecba0b8e4dbba05e9e274628edef55b35da22de509c2edd734191550cfa39b33b5067c80cda450bbf8e6739482a9e4db40e2dcdee86b1462b2bb49ffa0bdb91176f92f05f65c96143927fc924e2206e30ed7b7f0556b1aed57b4d08bb56ff9ff2601db8458d64122293dfd77fa2d44ad3c32ef3c03c6dd2ca18fe1)
(br 118
(pk 8 27 0x1d18fe8765e06da9af5a61fd77e508d6a0c978a1b27c267b9c7eb3dfb18742c6fbe263d35b24db8920bfd2239dc3da35c0a2e6d078fe8da67aa27e12d8cf2aff73ed334dce2b519bedd6308d3dda24e2dda759e8caf44abbaa8fbc9ebd12aa9e2bf420de23d553fd6f5b678a8ce779c87f450d7e2129afc2c2ec60df6e1b5eb3cad7e85d7fda679f493bb66769ffba7f1daaa4d39e6328ed976a326baeea3249885cdf24ee90776708e979646cff17aecdf2b16c9436bfefd7a59c62d9ceabdf)
(pk 8 24 0x28cd34189c9a36b74b6eecc9b96719c6ccb5ee33f43a4a369c8598edc1485a8f2d03a131a0dc23688886ef24d7796e77c8d7c4d729b4c36b28f34ea9ce31839a60f54ce42e32ebb1b45e12a153b1a83281e1c43f98463fab4769e8156626afff9e7da05adfe8e45ced7fdb87565be2d8d82fba24fcb392f05c255bbb2ec8ae13f9b4dd1b445bba70462cff5bc49ce2b289d4f6799d0e3aedfd51b8554442eb70dad5ba368de2982dbf2ad669cd4e3e9bee7ecc9eea349e919e2dfe0b127f08de671e217bfcc284dd057086f37c6d2cd08a7cfade299dadc2e0bdd8d7a721cbc6baf86c225f2716ea87327a1cbe522733909d4684e0b2cbf8e86d4656910b684da3b18add930cc9))))))
(br 121
(br 123
(br 140
(pk 8 29 0x26ddadc2ea6bfc0db2499ae1180ab6854de81d625dbcc3743d91bfd27b26155b40d653cf497b03b386e4af9c1964b26f191e67ea6a961b07034ac67690d420dfece2c52d9c0c0dcf28b97698e7df17d65ebcc947ed5bac5e58855acc9bd9ff9a3ddaab48f7bb1fc5ebf0de0d66fb81a5b9b80fe9accd17bf58f6f0c47f0ab7bce25093a5c180ac4f6c764f2ca5aec81c140b26b32d4dd8b699994b738620f86b133ab68944b2550735c4a026686b8a3b6a5f096bbed207eb24dde2d65efb9ec4a1ec0b3c4ac77fdd)
(br 182
(pk 7 16 0xded6b73f8c40a26bffe8ff50cf619dedc96e72fd543a319d9acf17a96d85a5330319b660c16a96836905395319d65df6b83a59c8dc2e7f20ea185ab72ddecb7b10f1cd1fd8b0532d4d6ffa05299ca0fb40ba70cb58a5c1fe85ce4f637eb)
(br 189
(pk 8 25 0x756b7762c578e5476215cf732b8a5f35cce2f134c4311264b6487cf6e907d60656bd2068b872fd2a6550d6e0cca5af098322eb357e1b660ba6661d682aeca62f20da407f696438181a299870672f8baf26690c50367b886873ae8d6e52cbd7681ca60e296999d1ad7609a6833518bc4aab36d35c0d312ce0ebd0b4a61e52d56dd694385ca4e6258eafc21c18a586147f3efd4330fcc83543559acadb59776e3b1c8b4a581ef6b2f1fc4d2f5dccc4d3f8bba6e1b4a6687fd37)
(pk 9 23 0x1861a83b34fe6bb4d2ca59b8ba52a865ea359e52c940d67ee96b2c428baeb1ba6f0bff5459e8383f98feb4828bc2fb586f7665a9d2cbb0ee194c6f50cec8381907a32ac14a6168bc5d6686132e7e90d50c06522cf0c14b3b259a342d029bb7550c432953ceb39fa12b97b00950f7425c0e19783badf124c1aa377a1c0374cb532ce24f0dd212dded792610c934f5e579d6e2f0bed616aa19494d627e8a61b67860686f8707098a4ae2fac7dec458e4dfcc9984430b5fa9a2644dfba6f5ab74dda86730985e19372c46efdb32ec4b5ba4f43ccf8968cb306a9867dfc284a5dbb5f732b166b85476f294d62dd25c1840e6ea87f112d6437b3732e28cfa4930abb4f7190943d90d444a19f76a181a1496b252eb41813119c0d0e52dd6b585a51f9d0f43acc1d0d536916b6b7e895269ad4ccf977d669dd3ae0ec41ff0c0d4304a056653cb00818a4b3138398641da9359edd7c9fbf77585a6f77bf))))
(br 117
(br 206
(pk 9 36 0x87814feed6721fd6d2b52cce55aeb691fc0df331a9b923a596c5b1206854a85afb8eda5a98a66d00eec5994d574b1674bf29235d94b13394a94b1ec4c758bd9881a93024c4a6177f8635c58dabb316b98b0f709894c7169f763ad908261e2df9c5623bf24d2cf7be04d6d5aed3d85ce5459ea3abc5f00d8e735db3415f7f956d3df0c4cf12ce7f1ced27b483dcf2e6d8e7f1fcc155b4c795217f1af623388bf3aaf05aa62dbb57e18efdaab683dccaf34abded783557af47fcf125438c924ac7f053a1d6a4f09465e65b69215d8da2b55e5341ff99719dd69535c2e0aabd3d1574b6bd9e1776ca40ae7fc8472f61314dfa0d6b02e38c70d568b416a9ddc2965ec59dafd66c7390bc2a49efbfcbe5a9cbcd76abea185e567f950cbd57b2649a55765221bcc8566bd3996ddad20afe0bc7f923c557d2c262dad77099cb4bad4ca870629fdcbf169d0ddd62180b2349e835f80d50c856bfb83339948dd9aff17a8b00897b47432e562487b5c2f0c579865c3ace020c52d8df3c0d688cfa46d19d7cf7c76929dec9acc4b51abc93009e3a6baa1b3c4a5f212d9efaaf3bc93bde1)
(br 176
(pk 7 21 0xf7cb3069ed6d35247e8c8a184cbe495b7f16fb455eb6124aa2eb6907e126bcf0bece3fc969ab2496fee0904a9bb9626e3fd69a44b7fb84ef1d2dbb59e8cbac252be61d0ec95dab44d3f2fafd190db09aeea2d2eb53)
(br 102
(pk 2 1 0x7f8f0f)
(br 191
(pk 7 20 0x348f8bad7dfe2fe966d9ae1a296bf9ee1349d0ff8eada370158a55c23b434e80d190dcaccb8cf0d4abbc2963092d2a6e0339d1935c4ace1ff4f9c69f323be79d5e01cf66d99c5320d0c49629abb176804fd7e679970cba68063237007c7018e87e501769ce9555fb08eb29abc5c49622d)
(pk 9 32 0x1638dc173f5437f3cd7c347f81d560ecbe6ebb63ad67b02b5ce752d56b6c06c9b38ed518bd45aecd71d1b5fe67cf33d4bbc671682f677dca5bf8fc1ab61ae12ddc563a047fc75580d66cf79f9c64c344bd6678dd8b7ddd0ca5568cbce06f5bdf028bbb380dd67ea232ebb3df9519d4c1ae5ff2ff5baec2d1b4569eb261f8dc7ba587f8e177f326b664c63d63ffdc147f92cebc71340d4c4864c5cdd8e5de54a4e7464c5d5957e731c3147f6b94c07a47f05f91e2b6ded46170b435c2d0bbcc78bd8f6a72302f58ff6e9e8bce6151ccf29fc48bd471a8b37fcf298a6cf179d826b4e4bbb26e1370334f3875e5ac4c311b9c85c6b5fbb6152996ffc0d2acc418929430991a2f24666e090267beebf3d861e15d8bdda5325926143a34b0867396d9e7bd212a4ae7ccaeb06dac3785c686219fd6677868665da46e033924ce70bc96746355df01979fc370b8e7594c536783b1)))))
(br 120
(pk 9 28 0x33c1a4d0961bb44a67c8d0a84d66b15bbee3b2ac5ebf08383afff9fea7fa1b5fa53bb20d08fd535dddcb31b82dacfd438b4257b4902f937f8a196d8b5896bda65211b93426030bfad9e831fcda0b61c16dad2408a750c3fbffe47375c1c62155bac4833b3162efe9db9a33dfc9ab5099147615588ba66055f899159686736bdfe4902edb16371b59ab5168fee43916b3d664b8ace6edadde52690bf4a476cd58bd98b5ad625f714fe0341cbc72697fa878e10ebffe35ad67b75aedda5321ad0bfff0da1476453700c4c5e7c8665ac95760944b012939d0f5f7f0db8e69f386d3f95e3f8942efd92096be4517dfd91d13cf0cc5892fecc92bb037c97f1431c81924da3c4bf87883175a90e9a6e051b6af00c026289f9bda0197e4225ef24da89a6b3fa1cbe8ca8aeec3533f)
(br 108
(pk 9 30 0x62c9b0d6af37cdfa486bad0613465c2cd29617e96664753375ad63faa189a1e0ccc367c91794ff8a64278d6abff17832670c6fcb1b59fb7709d2c3fffd69ffc22194bef96738cb5892d7ee139ca566847097afd1a7b18726ec13591680eecc2fcf92b6f33c95ebcd195dc8d70ac57eb59ce065580c8d39ca44694c29b4b34917ff4bbbf3f062d761b87b4169ccfe89cfd5e8a6fe7ebdf5b9ec7e81c1166d17df852fcb7378a6fded2ee53584273c492e176d567b4deed14c9c6281cb617c33f4a63feb0da2f3fb9c0b9a298a72509d653b10e94dfa14ff56b7be7bb32cf1fc7f16bfc5ecb295a90ac58b64fccfd131ce2192b103c72d45f1b436c1b1d25fafe1facfc9e60381c9b69bc5feb0bd66c4eb950bc4bcf20f26bb98b09fad9309c2a6f715af5e8beb639d8aa187e740db23cd7c159ce77c0cebf915e0e8280d8e3b56acafb2964bd2499e7b0ffcb129bb162315bd776a2d37)
(br 102
(br 206
(pk 9 32 0x18b2cc6ba586d8f15da0ccefff949cad6a60db259fe2d18bb55b1d6a6f7c16ca8ad9e7fe18a7443f94cc4da6794b53ed05a7c7fd9ea869bd06275ad27896be52c4c7fd2d8b2539ff38530aa865f4235e1e3165e530bc0cbe5fa3b59a9993ed33beb3252d08dd9afe0644c537ef59c8160d6b3d8c37f09c62a6eda2791a02e7cb5b78157c53a2cc3ed5993cee4eb8339ad6cd368578a7fa2d1f3cf86d3717a965b3961b167b79c618fe6d2fc9e842d83e392792786d9b6b5ee2aec62a6ed03527bb70c49e1df5da0ce5cfa561e61ad64e7fbdf0c7ad9e29a1099f22d0bcac4a5f3a2f806d70b61cb3006b55f0a12176185f8b17f1ca46e830bfb44e2ebca87516d7b1e96516ef590967bb42a05c31285c0a5e725b669b4ed3dfbb3169b62f8ed8b9bc2f1afdbd6fb813b1456ff0bdfeb40356aec5a1dd431cd4b79c6735ffc14a5b1ccefa1027fa5e02939b47dc49fec96aed1db95d80693c5a2c5fd41928ef297f1077f0cb785ac3064e6eda90489ea19442d6a6586eb796b54c79c0d3d051315af5aadb0aaad9a171596df2c713814da16acc8302215237b591)
(br 181
(pk 8 20 0x74870512d457c8d7680894140cff8310811e2b30be1e76c385c2feb5d910af10673bfaec2eb5f69f806b6cc592a914b051bc5b404c476bf9fe4e09c097a8b0dc8be7f8de7fa149eeb295991e38e05246091bd762d296c71350a0e0ae28449dfe41c44b792e1c65fb98b3118e24e98e24766b59c886523f8798e3a0a1687892c24a4075317c41d7c629ac37157649a542d3708837b16fe5256ffbee52c4cff3c4eb0de74ff32e29cf4f67fd9803221bc5a62d4409fe6e7fbdf02bae0f93)
(pk 8 31 0x1e742455b41b6d4831efa991afe5b0b9c816cc53e6442756f5acf78e0fe3aaba5a10eaf96c2e52ecd9e2b35cfcc7312962225f285c51d18837e384c36ad8a6369aeb5984e4970fecd6db2629af85e3f6793436e3b16fb8c474a5d109ab550dfc2e062b50b266e11023f9d8b5806a5a0d569ab24b86f2d81548ad9e2580a11b85cd7794373b5698f86211136ff86da852799f02779c261525cfea65f42213a5b0b818a7660ef859bbd6b4204cb6f38dc36d6684932cdef8ea666b85c0dbc436988ed23186530193f01995af3d8dd6b52fe21fb6d30fce619d33a1068c4be66e78963b0bbacd751ed2ec2f5f1b5870f14c6d599c8f7c9c36fdced5f3b56c0443fe878ec8a788cd36bca2f229ae3b29c38062d12788a125)))
(pk 9 21 0x2ac435ac2e377e88db33871aac4a62c50f35e62b5e3af493464a5aaccb5321f8e2998928e731c94098fefabcf7c9b63b39c9ab166814461d39ff47b312af7c494fd1269b8b09a4584631136defa992c1b89e1e027a1c2ee28af2c5ce530af3bce770b8a4b1919f9298e25e5d6dc33ccc98dc8d0133c945f8db0641cde4bc3189ae1261970bf99b9ae2b2d64b0e3f496be5e9c5273bc62524680c6b43ac54c17e7c898e727ea9aed563159ab4d717c080c5a21c4bf358afd1ae4e531585c0236c259bb5ecfa218ee71d8dcbf0878f63444a015f26d8b171c4313bad4d8b21ce7e16bc7f8346437cf1d0d04b7f31c7ff214e28fc9d6673967facd18f0f1fcdce714366dbc235a5af263fbf4460c2f3100bde1825ad7867e8f166b23525352c6f76295ac25aec054b14ed664dec78e1909b43dc3ce759808f13f45ecd3717ff1c9ac6acc313bcce7cc43adb44a29a694b188b86307d626fb58992c5ec4e022d0189))))))
(br 106
(br 181
(br 102
(pk 7 26 0x7f17806be4db21eade08606b7b995ad94ef73e7dc5a6720f4ff9ff4e00ffccab62f81134dc26ffe9896253873c837ddd6e7d5b4679d116ba33f28fb44d0db41d6b1596ce8cab720cff26fc5af80898a3f5bf98fa372d8b6a2e6c745f2b0e66f2f0a78b7080a9e0a838949b2b1f4b7d63cd94a6eb4d8afb40329d38a62d1db36ffcf16eec0b54e891)
(br 86
(pk 5 16 0x1260b29bcf9635ec9d5101a8d54a5917f83300c7a3f70a07)
(br 172
(pk 7 26 0x18cbb9bbe26331f86e55d1befbceb128ea8880d540639dfb4bb56f12d56a60f153fbb35660a3b51807e71a7e71e8b7c186b9b372de038919f479c2746443584cedbcabb0b82feda5e518b21a26222f0eb19d8e5805a301807bf0bade1379ca6a5ac444168f81c7c4dc5ed2a2f381a830b4d712e3d765305a8c443331a071f45eb1e1)
(br 212
(pk 8 26 0xfc2c635882e9a666b8c7a6beebff0bdfc0d9b2cc37819651a058fcf6f3ac534090a9ce59e8359a6c8d01f68938783fff179b89b54bbacd12ecd307a169a5549956075116906bb75912c5065f79c16bfc88bd36269afd63b6327e08dc88cddd0f670bf39259b9decb08c65eb33a0777885b54aa7c53416dd92648c7e3d0bb8f40447e211acd5b40e8cb12ecdf486e9bd866e130deb6c4583322bcef2a6d627f00e007258d0c8d116ed0ee5afde6f8804ec1addcf32b0ff77c59aeab598326f1e83d20cdc5e2ee6e1ea326ba88beeea86e0bd6038f0033fb2d7746b28f59aaf17e2791a728312c259276f371270f6908c1707)
(pk 8 22 0x272a71f5367f41c1103bb07aa600c0f4b43c0d19702c0bbc5640346658198199b92c2a3f4db6153b907a062efa6698100e8f9df20e24bc7b5fe6ebf7f20e29e4b4d1328cb1730f34dcef98469b91f92301889aeb28d04b02374984d0d136ab2d5601c7df2ffc446647e11a8caa186888ccc1c0b4c2d7126065101d1833530eaf5b080735ffc2d627f09bcc447d1627673023b68cdc3b31643f372c0978bf98b01cdb646a319c1a26319b2cffd3a86ab35c25b2c2e3b519963daa1d0cc1d7fed8f1961a03530dc22fe72a5b4ca59d80c2e24dae0cd1a21e37ff2fd4c263e88d983186758b35c441980c046bd1964dda7ac0de1b3)))))
(br 176
(pk 8 22 0x1074969b1a560ebf33a3277acc0c8d00c48ca714dfd50d6b5981c95e91618164b3fc09a671ed970decb3096c8d058694b20d4bffb120e0986f089af305834fc1334c168f097feb580ca35bbb8f7ce8e4a1897923fb2876c56632a4913ff8408a3cb40e12cd276c446a845aeea863e8da2afdd50d4ecd246d276d6cbff8ed832224724a8612d9f1e7f26a0ea2d292b23edd936fb9fcab0aed479340c9b9996e5e052ce4b9631c82b488d68fba9dda030636a3d3317aa8eacc15a567acdc3feee3a1b6a23f554980461b5824dfd3392449277d1842781234e524960196b021600d26b5a8ccb4b91ae1b125)
(br 194
(pk 8 29 0x21802fe0666e11bcf66b16cb93651c1e6a96a86c6ab23a8f693734d1a0cb8f40864d3c77c111b4198fdfe6e5309b85776b137bc55b4066498866eb222d568f76c20b236072c4940c36bb134ad66e2d1070f7cc013f34b590c749367a89c893eb595d9b89402722d70a5c29dac37adc58934782d46b5d38935ac8d1785ab61b8865b70bb40cd96036b234a3119fc41fffaddf23ee6f36f38da3c45ea86a5b610584dc27f235d6a758a072d8c2251bc1108754757a8f3e7fd33373ee6b79c16d84fbd8b16b72d8bc7ea862520d1a02530b6fc221686e11a5adc7ffe3a7ff5828dab5815af835d8e7853635a9e497717)
(br 103
(pk 7 22 0x23eeecf76bce468945e369ec9a656920e16a702ecda28bdfecf56a9c65cdd9936d1f46f3186a70bbce8d579c82c4a1bc0e47b5da4f322e1b13e24d59b85978b08d911f777f91e75c205915902114dad86d1bc9)
(br 186
(pk 8 30 0x20c3224c832cc43259079634e0c2af8cc83ef102d6a0c32d9733145b426af12461710c14b5ad0c5427af40c90691b1ac8ed7e584431e9b9375b4f61f7835d846ed84f2ed620d5a4b246c6625c1d8b42f76fb9fc9b832d6b4a3ff3d9298ca3b59ed4b1ee0c1632fb4eaca685facc7a9317a964d56d12d1a0253affcb16acd4ea5a999612c86e421b0c36cc660b6351ab4c585a7237052fded8677837b5864b5feda56afd8cdbc412ed74af47b2fca3543d058ea46d718f2c728fbb86d96a74a60b4278a61bc48754a73a10d6b1d37830d0ec8684328cdc7d0b566ad2b5c9ed6b025f8320b0b4a6cd3dab4c66b5fc40b18436d36832ee5df4e3c21c3cc322699790612eecb6f89264d3723d8f494d66070943de1)
(pk 8 32 0x3765a9ebf695acdc4416a34788681c236c27b0b3647ff84cb59f5e71b45e1bbf80b54379db0dd8ba4b8fc2eb58266d59810fd8cc4d85297776f137774e2f82e489be6698740a2a9bcdaac7dc30dd2e017f26fde2b32acbccf71e6986a1664b5df4d9e7b1dd19a67ef38f3813fad4da5952e4964fe3acf221b5361617e3dfe22b326845c366f47fa78335ed85f12c276d30c09864910ed72c659b87b37934e1110deabfcd863d364b0bc94479bd39e62ee4a788accf62d))))))
(br 101
(br 181
(pk 9 35 0x763f1d20c89ec01c0f8dcccd803516c8dde3be6d9a654d00732c1aee247be69b9c13bd0f6a84d3763809cf57925ae10f7f124a09836c4a7b8957711c30078e6f0fc347f7bed10f4d69d892473cd8ff8dc80672c32d8950665493134c9b0f5cc8ea6ac4622bd8b76c1d127e1553b0c44b6ad3fff80f44a0de3f1d8e686481bb626815ad4b1272698692eb11896cf65e0072488faff18b9956bcc1a39c7278e49362bb56eaa3b70e0cb6bd5f145cdf59e63ace1edfd3744ed195a706c58af5dc627241bdf34e4f20cfa5f09a7e5e178ff0c2f3bcb6d32208c5ef369f585e235a17587fe00e6c3d62c1a1553ab457b0cff8e8c11ed2db2352c41bf9efab47d1e2c5a6f3db9975a0ea32da9626ec39d3b2077660dfeeb07ad75dc7e25aabb544a3c63a61b9d76df1bed317bfd8e41d975e9289c551808dc9b9528babd6c8d76517b07a37d2b73ac4abd0181c6187b44026261b396fbd714d701bad8b7f8ea69f1778e64a87a77ac483d1809aebd0dc25b9c35acaa069a39a5c3b7b0c406b11bcde31c237bb65937e19f15ae4f7fd93fccda315ac4ca15539be7968b4a6cfeb27bc78f)
(br 186
(pk 9 31 0x9eb991564bed34d86b374eaec2335d8b1992f86b6eacc79c3a74b1bb4ed2d365aec0d33334b59da684a0e8692dcaed6b3901b2652b32155fc796d3d10d964d4cd8c8a26669f43bed94b3976c2b6ec723d7659911681c8d229de99b2cece62fc3bdb39ee914eba2a3189459111f6b81cd629c25a546d6c3ed35fe6157ef80cbc5ac971b97a6615599c8139c2f479db17599469ca79ac17eea685eede3806a5f3d2bccd133770d73653b90e73d29116a5bb61562d36b267c05335fe3387adec3a04ced2cdda75bbcc05db39ffc59a7ab252f6d2384675552170c554a577bf05e8b384a4bd0f7b29cdf74bb3b2cce80669c5fba266e9163bfcbe037f0c45e22398a72c8d52c5e2235c94a5db9dac5890866fba10d7cdd37546e64d5575a89db8ced17892861bbfd8612042364b20deaaca8f1a548d8f1ceb3a4dd097bad2aacc96b2f01809caecfe0f4e69ce763b7c7cb85fd4b5ac2637229cc7631fb4c739f7f08cf7c6bddcf3e1dd4a9da8a1be95174e29f7489e7d65f811f4f36f8623cdfd9c57aa8ffda66dac048a747cf98e9142a731d9be171bdb8f6d23b64aa258af51894ce0d09b35d63ab231bb2f8740564dfd383)
(pk 8 21 0x6ed5f3419cb0d36a76c283c7179cc63eed2da5444565fc1323c6ab4dd867dd55e23422e484d51324561ac9d0ddd867aa580b31413c63da9cff1e555431fc8b372a9c2064db09b9a83aee652959d852a22035a7caec5e9b5acb69bcdf00e9652c9b735daa1c18fef79617d344a7391f55363ad369eb28c5ebf9066e0dceadb1ab774ddeb31e1a897e56d3c5e3fd2ca87fe032aa95ae3c62f85774a8963aff6369892b4fc25824bd5a251848d2ef0d1ebdf3804ad7f79c136ec3220aaa19ec5eff47ad7366b28d4413da8f5ada6c661cd8e5ecf3eb691ceb4b733)))
(br 143
(pk 6 23 0x49fd26aef9154ec62f05bb51e3759afc03a5aec9b26d3cd65d810bfb60589826c6b5ad9fa8f727fbf7ac52c7393f)
(br 125
(pk 7 20 0x1d6d346288b2f7f9c8e6dcc79b26e0c0b0308b26a196c93cc893cb55434db4dde8373f241a5b33b2817ef07ec9e9bce708cce449b955573f25d6ed6bc1a25af8ca2fa6f0eca7a7f0dfee52b5c969ac45eed5e96b75b1cfeed9b1cc65c7437f4f6960ad3671fd7c9529abcb65acf7d625f55eeb06d517d57d90ef9217ba296d30b5527b62131bace3)
(br 98
(pk 7 18 0x3732e5f2d91a77814cb2deea0f4bb5861be331fe98e7e6580c553c71432d8be9652e0e41c6eb7778994be498cb9117c9439e30df75a6738904f59ba126ea4c4b13445bad7a553dc32eb625b788efe126f5f61b4c9)
(br 175
(pk 6 18 0xc34923577b0b0dfaeb631166b29392344379dfaa3363b9a6a5422dbe2df74fefd5a8bc9776a9a0c0987e9816dd5f6911)
(br 215
(pk 8 22 0x25fa5225faa869a399169816be9ee5ddea6cfb9a6468097e49b94b3ce22b6d3dc26025ffd3f42fad4e0dd363c5b21e374d11c31c81a1744d371927e92d61259a6d89246e4d75a7bbb586d2cd53a0f067e96ea6709788605b596bbb39ce5366188673a9e10c4ec426e1d431b94b2ef27e904bbb064b0464894dd0588dc5b1a69fcbed2a70316d3d00e6c9a1337536df298dd5f5894da68f41c041aa5bf576c38395)
(pk 9 24 0x8b4d832e5b2efe2d9c36ce71bee977fa5f9dedded73e197bd1f38ebb7fe1832ecf6422d652612eaf126dd12e3ca5bb406f3159e72493d641d6cbdf7b1aa323f4f7e196c8b732b58930ea18930d0b1efc33169bed2d77524945ab9e33b4e786b31b92c26fb8bc28dcfed361bdeb6290359975a9e7f92ef3533adfe2b9b390e6163994f76a18fe5b14f0ec9fba4dd1fa11854d2d7466b34d9f7cc353159c80c6ea86eb36d698f06fba256181b660cb325aa6aa19c80f1888e6490a87826c51e0d00efc047fbb3f5ba6e3f54f1c9ba861fe6d4b6f964fe267eb9950281445ba5e2ca5d4c6f812960bf73b5763701734d858dacbde74dbfc4320f244604d4f18b3a59fab69b10ca5665767eb9bf9faf9722ce9232ff29eea0e72a866ecd924ef2d97d57af48950dbebb83cdbcb)))))))))))
(br 172
(br 155
(br 146
(br 153
(pk 8 33 0x32cf34924e991c56123a670696e6f549a3df136bdc519d44532521f75011bbe20d5b28938757ca27e269ba2a0ec6a2b715e76bcea766eadb26bf12c3f15e2b34efc7a36d3a55f3dc11d6fbaeb54972dce84791b16755f0fc350f49e038ca29bc75ef292f89c26fd6bc7e5b75bb98d456a9386556534c7f7d16a65ee9379b97eaafa655bc06eb1e1357d3df52ee3e1c47a4f714e77e5b7eb16ab2380d9625439261f32afac3491f8d81b6441d6f450e9b093391d862997c89d64ca25491d4a657d772d454a44dc933ee8d39212beb0d0fef0d91)
(br 177
(pk 9 31 0x2a9db160f1672b85c3e0cdd5241b87c75246bf555f4b277c1997c92a4f7d43233a62f96d039086d5036cc954af7475d375834e65ef06b4dd6b152acabf646e2d12ae189214fcdd5435fbaca591bed440cb706afd1d7d07a4a97c3c69744a5956d7ce6f90f48a35d48776a35f4c5673274a5d430a67de4ab390c9029f867a37e5116fa99d07052519d1c27bb28e76ae28b978e9d2c8e0a52cdd7e3feb254096a35fac49d6f7908435f5baa1afefa0575e19106beeb3761068769715e5f159091dc58f16dad5192f8cc83312aa1af7238dc8a4484156e02bf1f835a70e0909e8957753417f44b6eb47d552c31991e2030f15515934497f0e0247bb0459c53250ec3069a64e6fa3c8e4db21124afa962b2d59d1943ceb86472a1a969a52ec925494b1f11c0b6434120d00e96eb76592f53415d6fa61d509e8de96b366add7f4406522b23c79d483c940e67d930f4bb5b1842e8f9ed7eb15e8092404159c93d7caa4a513612fe59b8466aa1e6e1f5980d2c4f696b723bde5b5512336f2d26c8d720ebdeb1fba5a83c6a1d987e1)
(pk 9 29 0xc6e17d80946fc13bb43c3e3ad8ea8ec3e55bb4dea40f548d61f49e365bce1eb5b9bafa09a075fac4768e2b59a95a20639fa5e2571e2709052d99c4412848284ca6c58b19d3503a3213449a63d465f65d82adc7d49e1b7719c7c675b2ee0ef396a17b96abc9aa40d1332c330fb7b963c27b75a275470be3d06b384d50ec1eadd63574c8e1187bf56db2fe32f3e597f0397b770edc66732240440f7e1a0a66f23d501130f9567ba1f8c52b7759a6ce4479f529744ce6502af804fa6599e1e5233914b63d20e3e5b994aace8cb18cef62fc1dd6c5a3c7bea4543ceca5aa97d466bb99550d6f43cb683d0d18c174c56b526b16ef132a1ea86eb470adbd41b8d8b2fa1ea860301130d8b10d23a0eeb7996c936312658dea97551e5f5432bdf9a665226fba3e287c784ac9f0a3283aecaae1be9efd308e5bc8ec7c293e3da6aa7c5a6e149f931772a76635f750d0377ee2fd828884e18b1e14791ca41b641497dd0d0f32eefcbcaeb0d9cd643392e157e570daa1a9d65fab6cdd6a5b5f4d3c33a5575870bb2da975dd07af7c26a5847ceeb08c8586875962cdd47138486d0f06814df3a5f923f)))
(br 121
(br 157
(pk 4 10 0xeae115ed7aee870fed4ca47111d)
(br 165
(pk 5 19 0x1e633d2c2ebeadc055794b5c3e4771488a6cb758638fbc06f56e9ba1ea369)
(pk 9 25 0x1b98b1d149ffcad46775cf557adb79ceb296758b0fbcd7a4f7488a7e5decec41bb38eaec14264738baadd7af3e10ddc23f07b9ae254f75ed134a7aa5a889552cdefd5b5f61bf0894245c4d732b61fc93e5a4d2beddd646bd35a647c9870c3d01994d7590ec7fa4e9f2bf59714aed7a96c8d6a4e1dd98929bbaa67097a7ed2068db128964af98af1389a25c56bcb675c359438a64afa7d049933734f996cf95304ddf3cd1c2337454bfb732d188e4afbc34ded7bde6b99456e2baaf493efa75e9016693d376e97d28f515ad42bb293cb2f9835d80cc3eb0f4a3ba7eb5f845ab0cf6f7855af12adf8545baea66de943f996e5bcbee1aaf756e87bc287172ecc30ddd4343de1692faa65f7ec37871b71e12824a5e2e4b0c4b5f43d2206e7dbf006a2c3bf6907ea6c6d4ab659c57bc3cbfb6cc98e8982f3d374af14c7814527f46926934afa65bba883d9bdfac5f2ddeaa35b65fcf42cb8af47aca49d87e51d23aa32908d67fa7f7f2a2712c244a921359af747baad27ab4d75d8a409cc2a8f23ff46d944cec5b5ec35f47e659d2487c0713aca9892d2588997fba75273af8a6f569ed0e8e32e4ab5fa53222d)))
(br 106
(pk 9 30 0x3f4fd7ef58f7bcd72f9376a41c64b6bdcea26bbaa025ee20d44ca37bb8d313cb1af36143bdcbb02f7c796ec47e826d337eb55f158a7df75bdf1e4d07b945c64b6bb8385bddc8f1e36c4d9d4ecd75dc27571a48b5cd41bac7dfb1012dba9f9a616632f9957e7be74a5937e9d93f58d0396dd57a83e139958906beb52200c2522c358a3e6c4b52ce1022dc95dc7e13420443f5ffd5dcdbdea86d2157c8fab123b4d8c0394be15184d9b75d90996377c58e264c3a6165acec4ab4675212be199644be80e5fc1c12d3acd4b034924acf09627e75803d90aa1eb15dd7e06b845329bf4c69f08a65935f4e1b2bb88e33cda69b0b0ee911e3cc6a2224daa0685536ab463ffd17c7e4d65fda983a6bca63aa735d3deaa8c3b8b0128fbc65c53e861b78d765dad994beddcd3b2923269a34ceaca987fd54e021628e897d563cb2d36a17d63d488b44d2db7ce11cc035f22c65fa996f9a11259ae22d56fb08d50b46e6d)
(br 176
(pk 8 27 0x1a6e744f6beb3427f7a6d6e5b78669d4321ece5b53693c15af5bb84561361935e6a77ec9374454b5f42754eb472962224c36f94b6ea98a71e1c44d8ade6c6ae25fdf56e7bcb08c50ea96cc8f0d8b04d7c53a5a1e8f01c62d9cc8e01cd858f965aed7d5b977a597753bf43cdf05a6f4809938137c4323b4b1d899ae11f48e57269865370a895dc51e920b4dac58c343754bf44e730906afd50ceb8cce04dff59a6d97b229d3360b098be3897f362930967860e4d8131603db027766f37753234efce3629d423d5ddc6d7fc9360d08e32d8976275290941d7e7149a5906122b84ec934aabb4711fe57b8b34b116830a11eaa0e9c0a38dfbf66c30aece36229f74442512b2675df0a98133601b73994dbe74535b966f39c445a0e52edfc8fa733f)
(pk 8 34 0x1861ea683507b9aef35897d7d465cc86d8350f1ec4d550db7328f387a19ecd70dc873665a9ac54f4483bce3c506471334c94e295e29b4ce944a615798941a4ec59cc8a7862447d5538556eedbe27b052f83dc8fbd652d99c37eb31a3c8ec5a88345b3bd20a626c9bac761e954dc14533458b15b4c8e7b2d8e84ddc5b29858aa264924a861b8e3259655dbc2ef3d2cc3bf186be145f5339949eb30c176269e39b289ae262fea1a3aee155b910dc01e3d379bad76734909ac42ab72d9f8d316c7456299239162c4dc6b8cca2d85aee8789b86670fe49279248af9e71ddb98c3438e308d965313be2a0d3397ec437be86eaba45df659bc798d7e0a51cb4908f231683ba692df)))))
(br 157
(br 146
(br 117
(pk 8 27 0xf53667451d923752d557e994b5f17cfa2462a76c4cf7c73e64dbcc2e439e668e8dcf7c077e15adcba5b86c2f2d4480c041a37676bd070aa4957f9d1679ad689931e7c2b6cbdec76c2b553af32c592b52f3613734dca55471c3b10bce536e7208f84737b68a432559b5fb1db08e12f7b1b93d491b5724b4c67aa1514c97d441a8ac4c8779ef322361361125e2b41ce4a46ef306b4cac564d24f7cbf64d84b70980e9ad48e42879ffe525c5663d13343476b14f637c62a90fa596e4b9543558b07cf7f83315e75f8a6f7bcf88d991e36bd463c70a39443d47b980cd84dcf606df96291195e53a47ff88fef1941edab392b669c552380d96557304b6dcf2ac90c3af111359caa8423440db26c26e021bad)
(pk 8 25 0x9a0497c90ee6c8abf00c446ea71fb615b6c591e1cae26e35dc392fcd2b22f90ecdb3d4592364e961d2febc453e85e761c979749b00e064da96ae7b3346ebe955c936c0456750dc6633f0bccb035522ba86eaf0e3fe7ab55fa1d9ebbe26a2a3e98120900e397e9be58b0a85fd4aea75dc7ead39bb0765e57271c884bc7d2b94f8c6bf51d61edc527617ff85f3653fbcb5153a95e0ef569a6f23895ef294d9142a2f5af142187653a8e8198eee757fd6c78490cdc28ca4f76d7ec3ff09238ca725e361d4dc8a332f94dc7a48fa157956e02e1111f97de76983bb5cd26d1))
(br 121
(pk 8 27 0x8e373997986f44859e2b239348fbbbb8a65ecd1144df33f17e6eae0af67a49f99c25cca3f741d978fa9eaad6efd79a66cd2ba1c1bdde3e8b19bff5a0bda5243ebeaca1d86760329397ef9efb991f556ff5d976ff8f6695f5e65afce6cfef1c3e6b80c4bbb776a66bd34d36e79ee8ac92c3cf0bc54d33305edd1b9487af3af42796ff57464d79afd29227467a9d734d2ca3a8689c4a922bd195f05e87e5aec57826294b83c35314c559a654649a2bb2375873d2fb384d92c35f5659e24c33f3a14ccb669daef91c8ad78ae4bcc886e476695ca4e5ec677562d0e4395c7444cecf6e978cf667243feafab2c3e1)
(br 176
(pk 9 28 0x133128547e0b349a4cab25789c56e14644a676584ee95534a58bc7e58bdb926eafb0c2fba6c99c4a690d638acca476e9bb54dd6f8fd2444dd2753c185ef90189937d77eecff027a633b0e3ccae137cd28eaa4d1a70e0dba3fbf3edba4ded84a4432bcf76497609d2c13b2244f6978e59d78d34b23e3532a9ba12743a565747b2c1361e388e4e22b752ee11f8ffdd83375064417a261996ab068f058e356a24d138ceaea60b93373c63fcae118ebcf86bb6e85e24970bbf47db7ea7b0d30e357a8e34565a4cf9fe1a6b12f19be83129957efb3dade6cea6f8fd664b85d643b9aa204cb1377eb34791cb3c2065947ffb0d4e2cfea9cb2634739a9cca8f798331dff2ad4e9759965771dc308fffbbc0e1ae6c5fd104b1fa6f7bb65f26995469eef3aa0680d03827d784e192e2059f88cffaaa8a3c06bb3fcc665e923ffb31638cda0c88d3e14f5248e1559bfc0c39f75a34ffdcc2a218fa6525d8e4f51d1e7bea3a4cc3597f9d96b311d8cceb664f3a9091ee98cfeceabe7f8123cea8e4bb163eacbce0299854df1f818125f761d6e8aebf060ee6b8ab70abaa0c38ff80abaec5e6f9951f3655adcf)
(br 117
(pk 0 0 0x0)
(br 182
(pk 5 17 0x2e974527a9c5630329776752b11cdc4d7e2758ab230c2e0d9a3f5b8a6df)
(br 181
(pk 9 37 0x177c2df37a6034915e2f71586a23a9a47595ba0d7679b29be2deee3c29e98734d91d54e586a7c6619d0f5e609c7937a4df1544dc23b37d944f60f06e21c63c9453271574b3c76a23f7089cbcc641dfadc8822ab8cdf129226c497ca66711c9c5e018598f4894d341adc8875e6378d551922994f918be3cd2c6223f4bea3fd4473c64ce3faac91c7d41adcdf3706b3ff3ccec35dba1b85e773017a60d244aa31384ac5595b94ab9657eb6c9b62629f7d7d066e117ffd769b1d91dd5a5545663bba8b3cc796721eb160d5fa992eab4d98f34c643794c6563e91d76154cca597825ff178ac4ef84dc42c537f876162b14f87a184dc777097541323367481724bf5d95d55fff670d1d30b167a75554577c76836513303370add43a25efc1aab239147d2f8dc56175dba9565f0632d4f19076d964ec539b00dd343d4e03ea3759ff8f5b8653165f83465767416a2df0bc031b9ca4cdb49becf5b9f89b7247c194e8c5f591d9187)
(pk 7 21 0xbf06659ad6db84df714cc3f2861b6bb80b59b50ee98af46bb817518bb06bf86654909b977d0f99b0cdd40c115192ee15ec192c49833ef18fd4447cc179ac06ad4cc76f332a0cdf1c4db4eaee044d8e8bdd9364de9a0de62ae9bfcba9203329bee4ff59a7)))))))
(br 159
(br 141
(pk 9 25 0x85d4ffeb1205dd0e8d8ffdd5f29e886114b5cfc0a515fbf1ae167ebfd5aed0b47fa41d83f5c1d4aefb8ad30372c4e5d0eebc3a14f798b069ccaebd61aed4baf0825db05ed0eddcd7bfc6c028da93f1d61a5d95c6cca0b1770ded02c616ec1c3dbf177962291627150bd12585d642a41b54dd5f05a0ba21cffd628ae7eaa0a653cd2fa5c4ff690d8fc4b00e489a740b0d5170c3835d388e6b97dfaa226734390f962ff0814bcbf71568a55b7653ff976ffd201854fc0aad6bd0d89d609a161a5f099ed0daf4fd0af5898eb13af435da0bc3057845fbf057de51f941697c8abbe2759afce75e05a26f82d0a9f9f12ffe7497e4d5df3084bf9a482d4661b3ae9c45bbe0aa26dc71da1d3b49449d60bbeacc3ec5883b991fcd7e26198a1623061ebff0359c737986f746b9da8f4e135d707271bc4768926f58343e672fb4ea97e2755d205d1347569cc2aeb1840623d3bfc36ab77126ab4d6282cced269ddc4e5f0d9b4099385562e297d7d7e91c09abf69ffd6bb9fe097325d678e0a9b411e9248d8274fe51cc7415c8f30b3fefaa7871fab3c715e1b75a34b)
(br 121
(pk 9 24 0x212bfb54ab4147149568ec3e06152fdfe974189d662f7684e30a284f6223e9616a8ff576f91f81b7e6189dc84e6d2bf1c52c3f39157ce3bf4be1fbf5af2689c2a8b2956f4314ab8bf139fe934865d98961eb9901df97c1ee96ea4e99007a66c4422a01fc9877630d5d1975184be035db740d126bacebcb20ae1afce4bedd691fe3857c34a8edc511f861a76bafbdcc9ae128ea233268370d644994b5d25f034f925ac44aabcdb4be6ba3259677684badf4ed09d782f43cafdbdd31dc53976c2336bd06b5757bc97695f431df0fa7b9cbae197c4b2696750e75fa1e995c57bcd732f499d3d598ec062d5a70f1c0a25714774662c757c3b3487a77a81ad2032f8b4bbdd05a72c752cc70a2588fbf434452157c90bf4710a7e31c28fca5fa424e23d6ddc0a00fb7f4755a3b31d1d66e2ac4cb31c97acebbf24a13f4be8ca6f1dac57eb30faee650f5c5e65647eafc3927debd1272c5a24df6ec3aedc3125aeed7bc491)
(br 106
(pk 9 27 0xfb65e1acb4ba1afd03a8af5d577419ff0729d5dc5367ff9cc756750abdc71034925489765912c5f96c35ef7d708fc52c7f984369c06ab750bc16e269a3036c82d55c61a4e8b72c518f4a32522389f8bb3a223f0abaaae1976cb53fd98f849b62392fd46cb48d6f2481a96467ed930676670854698771dfaac39c7c21517aef2ce101ce1119643a164a6326995da2f40e1ed512ccb31f0aeec430b1ac42aed86de91dbc641e900e35847fe2bbfce66311a9d3dc2d17aec2a63aa0b32dc27471d258e4c340af0c92321ce5a337e01dbc5ebb5549fb1da060ad57f90d18c5c19957644d216466577d5c4f2cb7ff884c2a20690f54932fe221222ae58c2b10aa88bd77117d92e03996929ee477d819649abbaaddd2cc6226f8eaecaebb89546fb3ffd)
(br 176
(pk 9 30 0x631ac9caa1f79aee254908dc23ff7844c213a6d190d17d0d2f74848c2ca659a6ad5465274d9c53de4f8c9b8f02f23110bac6d34782bcc4332ee9e6ad929717e4e51652357bd7caaf32fac5da2bd77478f7d558aee0aed76c9cc71b5255a2f05186884622358ff0c2f646e15112ee2f32968ec71f95d76c7fa017749c1a455e91ef86470147e4fa57d34fea3e0c28aadf14de8eede1ac4237093627bd319844704d4b36d588c265aa240b5f4198f747e9a32fde61b8a4662575b2f4d243ef332a39a7ed772f432df8ba6b37c46bdb34c97098be7ab10b1a4a6fcb6824c22b88c4711fec6bff16a136522cbe095fb0d3d554d015fe57137ed4e11a3e30e284667f18299dd68fc269b1b2cbe44c7ba0690725c8f7ebdc157af353846ff3ed9766b12961f0192966a727a5d04f198ff5e6e24a9102683e9b757d49e037bc496bd6e1b23e42bfebb31f0bf57e2f9b013cb30c1ae217fc87ecbad6dbfd4eed7532f74ddaae11132d4b924d17d61be41a0cdd76563f706111074b14b26bf72df21413540d8f6bca7dd296df11d96b38c0626d2fbc7097f7bb60a52fd269f9d)
(pk 7 19 0x7697f77dc46b20ec79e84e3c1ae3f4ca22302ec40d920a890540cd327348480c9b150b4298e039bc0a2741da42d17af806d322035f2a1e76ce45a1c7ca16d580313732aaaddb1ac54c7d23991fb4c8c4610771c305227c3da5daae4b803cb9b11c9c83d3e31358eaad37683e16254933bacc330d36884eca34f181b243b0f638934f491f3624b2910d65f4b)))))
(br 163
(br 140
(pk 8 39 0xed1b409759de8167bae3d7d01ba8a58b229d69606df40605ed113b73ca5d9372885e2e4a28c7e4c671e8ed4bc388fa2875f21ca5e1ff817a580cda3659014266e333c48064863ed269ba8994aa753762d9af7c1d9429d61e81d2331e26bb26258461f796898ede555f5b837c31b16d1841be181289284dc7fe757f95837eb9e1bf687583808968f5944a3d64f335440e3c25be8bed2cf65e6716fcb8721c5e4425535dbc367d90dc5f2400c7e1dd855e2fb565feeb120f2660fa1bbdf591d7a87b3c67e5df52795605a59b436240a3d14b5cebff3fe1c0a1b2f30cad6f21fa976e452d4bad10254b3c0c87f795666b26cf268c2b338a4deb211f404a772aba26197899297e51580dff1e52c378f7541c5d6bddb67a4bdebee5)
(br 119
(pk 8 25 0x36c62ad774bb739b1baceb8742b156593051b94b23b3c6cda06cdae4eb12d89244be582b343d12cd712c9e31afb0d64a524048a47ff3b6cc36825cfb1dd31ac90d39d4c8dda654f7497594a5562a10d829aeb2ff05893b436b76e8b492cf28a4b5e32f52ad5e1db380ee8ffeabe0b5d6a5b8a3f67adfa182dc34a82d1be3078146eafaa54b5e99d57a4f07a8c046e5f5bc1667adfa91ce4eb872f)
(br 121
(pk 7 27 0x2dd8bc32afdd12ceb6b85d9bfebe9d7333af3cbea252f485b772667cb340dbe8fcf952c0ddc99d1b26ed490ff3cf2e93355ceb6f0e177d1e96b31acb0a3dc8a3e95e5bda5d45970194b09a491562a44ccc3a59ffa41985aa377319af7490915fd0d2a16a43f97feee524747b81e4551a4bb4ec85967b)
(br 113
(pk 3 3 0x33d0edd39)
(br 175
(pk 6 23 0xc612f9b0e63f966ee962a4be92020c8dc459c884bc9741c36c3e7885f2872500b1ff897291ba29ffe5318b45224a915ebbebddd425774ccdc5b405ca63769ca0f)
(br 98
(pk 9 30 0x11cdcbbbb4df756e1239e46bb2db4d11facff3dbb6d4f7d865f1f57d079bae505277ba72c93ff4806ac79f6346632388f6e654951b480c5a3fdf6bbb4e35db345fb7395461c2c51dfebe9bbd435bfc5a7be5f0798f3487d203dc6609c8c0ae55b80e3ed0f57ac63c472f296728abc1776c57d693b7f64f4eca59ac5f922f6588cff3952545ba53d8b91b48409dd23cdd0dd37b4474281ccf0d4a8db8ce4ddbb296ce7bf0c07f586e630d678bc6d2124d4ba2479761b0e319b8bc9bcddc6a5bfd1f6287391b43fd46307a1ccaa590af850c1682d4999e5e24d4e580f1203ecce5fe1f068942fa5b2636c1c7512258da1bc1c4ac33932df412378a1927524e7e9318dd0749294a818871b836c68c29a205926ee79275e6ed18a4ba565cddf2aaf7591f86f79d6be374bed71b91e6f1d6e73306e16c7a32b364c070e25f49e57589ae87ba8751297be96e513)
(pk 8 22 0x328af5f5c5157e7b956a36a1cbe2af8767b8b1e247ef136666edb9d62b76d331cd7d9e871b59c2badc2eabdd33b357d523b626f5cf4399cec35c30a955ba1b8a5f07a1c6d921b577c311d865de1c5e3697c973ef34a5ee8af5b8585609078b4abd9e728280c7652921beee933472818e48e118dab748e8c0d3a8a5f58f64c06120a15e46558b59a0f013947b91f6a5f3ac3a8c6d05b4e3)))))))
(br 179
(pk 0 0 0x0)
(br 189
(pk 8 30 0x6182da7a8b40f2d68d278e5122701e4455e2e301f669c7d22bac70aefef32e69076fadcebcf41b742a80f18542e27eaeb08c04a56e7dd2c733594b8300e668410c062d1db1d8615ccc4ea352da4be717188acb4dbaeb41a3dc8a4214fb1380d9ed2229b85d8eb70b54b1b2684390f1e0b4cda51ee22b34e1fd8935a62d04fbc079dadc3602a5b3c8a42cdbb19a52efd77d18af38c7b55ba96bf45732565cdaf929679ca3a3703d6647478ec04bd36fd)
(br 165
(br 141
(pk 8 27 0x55ecb5f4360d55cf56fe6671275a6786529512b8e1601be6249c139fe91495e694ceee30de6eb5b895dcbb85b4ce988a79891f88a374597c1ff54cf3c30f36ee5a8584cbea5816bfa729229e724453982d367e5b95ecf03417a43f8704aec0622e95b91cf68764daf52c6fb47985d12ee743998fe8c293b73c4835cc97c027b1e6651bab5c430a8bc6b939d4d73b5cff597d9e5844a1f92092d9f9dba50ea354a70db908eb75d84301d502cbe2f7ea5b482e2d0f4aef849ecbd0d5be3812bb52c03e5aac06b733205d11ae3675b0d0f2fba8d7a287e101b37f9293f5385)
(br 121
(pk 8 27 0xea053b655a428d6cdbf7d81b5676a1337f7cfc2bc84bc0ae2033354ad4ab1acbe6b9c5a6ef846a5adc7c850b5e7cb091855df6590ad49c76af83eed52cf619da5ec72b2e29951f8be84ebf30de962952d7d4a97efc88abc28a57c17019fbed4b1501489597794a577de762c4e7be8e3e452425780c0337439fb2c8e7ce6a96c9a282e66b0c8d1607fd49c2e259e5618dca52af312e8944b6274a94afa1acf5917c070e768f4ebba43e2cdd7589e1)
(pk 9 23 0x1a67323b8816cac31c72c5ded4e48e6e32bcfacc7f67597e9702395d8db1a7465fdde0c39f35eeed5de7ac817841f857e3a888ba40d9505f531eef87fd0c31faa0c7eb7596ea2bee0e4943ad784639a4ffab2d33257840ca4470ff534d1dc55fb16f383b2c1a25bec471243c64a7c359c631e0dd676f53b774ed5f4d8beebc261ddf43a89076475dd3751d3693f1e78c64f7a907f27ecd0591c08f30901cd37cb65f8aa663589d4e565ca479e39d6fd8b70a6d6a0b4543b299ebb3b58fd554ed66dbad331ad76b53ad562c7e5224ed8302dda3fdd26609aa3f294aadbfdf377844ec7774201c420a53b8b1c6e11d0e5bea3751e331d2cc73307347ea47bd2dd616ac53297ce506dd35c17b461b1a4f75b758e873c631c4046e16afb16eb2dc39951eecf63a9632ccdba669793332f6e59d402793d33dfb8576eb098e2d71f8cb330b58b2db3e1d4b6eca98cc79ebe97d4b178d6eb5de99491)))
(pk 9 28 0xbb3b66658876e6a94bb6b31ce38a26bdd3f51cbeaaaee67d257e35a6df2731445b26bb07876617942ee6e999c4cfaed6647589ac5c3907bb46b43bf4bc4cdba14d71f5ef185db0d62ed2f2bb4a5ca0511976e641a05a664cce50dc702a947b8666c4eb56077e1d1e69e37bc088e0d5dbe6db72b11e81a6b08c26c714d5e7be1dc5b8a652af561afa35c23cf70d18537adb76aac563b1e39875907a6603cfc3f0485f25ae6524939563d7d7528e3a8c165ef0ec32cc7e02d11fa4aad4956e293c3aab8676fca1fdee492f1af8e515dca87fd434aa8751aac4e0b722d61c5e52a33904c95124e3ccdca1db6a068333b448d7ba390ffbd0f62caa9be88b786716fa0343a4f02a0335f1fa944fd641e71c60dd7e1bf516d71586c71fd884623f6ca5274d39d4aa296b9d7183d762589c2e44beb7))))))))
(br 174
(br 157
(br 146
(br 117
(pk 8 24 0x5e83aaf17cc9b78fa4f69417569d49732a0e1bb7903f3e73f254b64f3cc684f0115cfe31e38683e362fa965e31dbfa98cb0a960ef9d01725bc3217c5fe21fdcb4d5e24680be20caf513d1964d362ba32073b69f3ec7013883267ebd19268e8add4bebd43d46aa6223cc4ca5f13be458ff8d4efba32030db24d477e1cc9225bc184355484fcf3d80b09e73e620cb1c3193cc65655a30ff9f7e22432f4453b0ca637e21a9c7f5fe393644019b5b8fa7338b1d0f46a07fee841f475681f31490f46c7f7344678350d110351a97ce3645f2961a8ebbc485af43c77892efc879f74b9095c3ff10637e3b1b2aa975b45169b2f395b80cfe57c767)
(pk 9 27 0xb27dc72366706c8886be79e35f99e21bca93c5772c333a493dedc977bcca0e97d91d9ec26addfab6ccec3ff3fd31349c228e1ca1c8a172f238ed93630e537afbe4570da9f26fb91c762f32ab7fc468cb6d65771f47236a34a9148e3fe4cd317aa8e91c3d4d3d89cadacac6eb6a1dbb2c8ed0ec77f8e97c45d59e01a8dfcea7e239395e6c3f48b3d7e18d194b033284e8e4336f36356a9d6f39a20861feab14bec9e9b3298e87f883e0fe3ab50f4493f9f07d0f7a63a8d194b3131df86c7317d90e45e57c77c43bdcb1a86f2b908c5f11f613d7b8610c32555223a8c62618db8a29b2bd9bc1b2574d6ea5d561a4f41d62936dc5732621cc369bbf0badc8dcf76d193bc219c85c7fc7464a56b658b2a8f4c33a0d8636a0dbe83e8beccde511f03f457d55a306caecdb7c43e170995903aaf5e87c1987145cc87b71deb767551038f))
(br 121
(br 119
(pk 3 2 0x9de649b5)
(br 123
(pk 9 34 0xd2598f602b32182fcf51172dfa467755734819d7f4cf516187da4333b393ecbbda8331e34425fc95ca5661af799d8b5f4ef41977d7a320077f7c8bd62a663b5a9d05f9928b2907e65f2cc0ccb7218b4bee5f0bb5e7799566ab2ba0c5f4661bd9628bc754519ddbf018c1df6adb861e9ba1abea8c397fbbb99bf56958bbe967a8ba87d080ca0dfdf78716672cb575a8964733dfc2479e7fdd0fbf4cf42658db7a9d84bbb8ae72bbd598661fc54b12d6653f601ae7a6f329dea5f52fcccb375393bc567583818e68cea2f7e977017f1d95d9f0e18857bace7d85ce5fa25d6ff87d097f72b898afd17c697fff420f7dc33bcf36743df8ff57527efde0cca65a1dc8b332e0667ad4ecff1f3fd7e65425ad6d9033658762b7997ccadd2f7329eadc8d7f93dc997f665dbd85f6f17dc37572bb80cfb06b3c4b2b2eb7a7a95291da38af461db7689763e3f85dfe0cf48cebffd17c7ef5a239bf15ccc2f06a1c7)
(pk 8 25 0x1d4928741bcf2c311ce399c850ebe05e4e2cffbf24a381ec915893cd44fd860aebf0b93bf06be9bc3e929561b3d8e07d7fa9d508ca57914b5a247d2591fd660d9647339de724d61849d1fba49afb12c86ee124bd35a456517239c7238487d86bbd1aecea57885c52cf79efe0f7513b296265ed8a189591a12cae18e78fc1ffc9deea25fdefcbb67a88fe54fe3ee7915d4f7ccab51597ff7097446598bd84363db85dadc98cb1dab8bc577f1fad7fc33bbc24e8ce26ac53192158055d5ae45fe2c65c743d8c817dfb9f0d1597c7e3a469b6a543bebe62baedf717a32673cdfc48c3417eba43e0bcec91a9672f3639d51a92646acca4f7c1310ce6dc2f1d8f47f7ddec035a1dffa39f22f14ffa1dd)))
(br 176
(br 163
(pk 4 9 0x1bbd4ca873757d6a2fa6956975901)
(pk 9 28 0x157b610f9de8cb5e5f34ed56eff41906cb1e2eeaff924c6c37a4279debf31a4faa4957b3e8c5eeed993afbc241f2700335ccc2e655f9feb3fb8be6c7f98fa94dfa499e3e1797e7cc1ff91d4e7fccd764331883f8df9243f0e2e31afbab9838cef94394aaaddfab313aca662f3934fcd4ecf221573ca7720ff50196b6643c19ff8ca63c4e126791bb9774db758c8a47fdc258b41cbedf37477b0d378cb0e59e90b8e7761f22907af11acb0876406b35ab8a5de1b74be3c4e3e77719a4837e8bdc54deb6df6035a965a56a2bd4f35c7af80cab8c2b77e91a02b39b2ee6612339124c5e87c32d84ced3d44deeba84c92c9f22f90f1e4b23d163d6e77994e6cebbb3e0d8b23ad53603033764da4c25d52d6661791751cc91efb9fdd092c8bfbb8f4c4d5d97aaa13dd2db5f2a8cabed3d467b32eedcd3bbefd53fdc7f9969b715a4bca42ec38f63099bb3fedb41d249a12fb97dbe74391d7756ae2bfce6d2a3b16b27527a759926a0c71506d2b16265f74f765f55bf447b76988d1134d9a8cedeeaac9a2f63ec8073d27abe479c91fd4be9e80dccbc23a0cea3d76037ef899174f6c73661beccaa24d51abc56daad2424bedfc7))
(pk 8 27 0x114063c8fa31e21e9a65ee65665f14793ff17d1f0e478d38f671f9c419ade93c6252c7138884c18230f24bb16f1f9e12df01f5fc1c3b2924830beee3ca2e8d8c972ad68bf3319f7e4da2270bead6e3fd3cad6322419fb910ee2b1776419d23cbd2799ebe5195f4c3aca1bc4ec7a438d997ffe7f2edbe37f611fede522fa690eca4980ce0c7ef44d6343b990198fee6fa484b4845c7ac88906744f3639b4d34039b26c864717fcd7d17f0cd33a2bf18e6dc2be78af7327f1d71716177a197eca18f7f1e7431f46537b16d3d20fd2c32e72a5aabbce659c7783e438734d55262fd0f36a244bb112f26e482bfc63dc567c18ae10f19c88939244f5))))
(br 163
(br 140
(pk 9 32 0xc61e89b9ef3473df2ff6b164db3bc626740e93c06bb037acc6aaa5f5db4b8aeb5ee19db7d514abf41883ccf43c534b06d9fd6be97c2f8603e0749e2962e9ed378de91d786d36652cbe4b29652c1e77e4cd20797c2e2fb4e5aef8efa5af70a3381986e405d2844df9f542689aed6796b868e2bd0f62cbe4b816883c06f7b4e38f296d2079a50b8a81c3d2faf5279caa84dc3cf19637fa035df2f1a407f5b8a77aaa4f7bc5675e7c79cb165f0f57d7f926ca288344b19f2daf159debbe2f9974bc309b878d03c7a4f07f3ccb72ebb233f0c898c4306e8bf54b31ccca39e63ff31e13c0fdee184d49bbcced3d44d7681a5f24222f8950be9eb3b6ec67c9ba9265a92ce46cb324cfbd3680315f9ec6bbb26e287ab249b3527ad415d6abc622f4abfdfa651243d24ca768466beb99235db41d37b16e286c43038fcef03facaba5a89d63aea87ca5a6d176a6f49ebb8f11f45dbef0f71e5623bb54e21baf3c67c952c360600c6fa81b8f67a4a9ebe10d86a780ca57d72e5)
(br 119
(pk 8 25 0x36768da557faac5c561836848e3f945954b59e794bb157d3b5962185d55cc90f582fa597c4b53d6377c10faba1b2358b8a0a438da9eb3108351facc154f67b8a1b9be6628f52fc9e2c48776267d59ee6037d2cfe36a4ed3b46fde397ebb4be9bd7a0abba3085943e6753c25d8af7bcaa588e430555ee8cadd5599ea4735f377de1b5e83c93dd7192782fba870d927adef58b1d9010e4afb4abdc4b24d6f5883207a1ebea9eb376bde47595ee594b74ce2d)
(br 175
(pk 8 18 0x9bc3311add538bbab940cd24aff23aee864134b3b6eb3b73ce7627ee314b91cc38a5d6f961aeea20cc1e77a1c99af9ca1eea2ae367f6a6ac55dced0b4494687d1178da63127a4a697dde43e6f06bcaea36a0fba4305afdd26784336a5c032de999074cc7c87037c806ce5bcc5ca3390f4603750923529ff3b749f2ed3e9f2219785a1dfd6a59b43101b77268af6741d7a52c5cf9d3ba1de4cd1a431f406a5b91b)
(br 98
(pk 9 23 0xe6af872115e07afa9534de82e6243afa071b44739398285a5ab28139bdca6306af534258c57bb9df06491b0d7a0f8f09b9e72a89debd33a6672871f2f458b8e3cce16ad58672a9003a6a0715e9503cec03f1b0c76f782aeffc03dfad23b4cc6d3f5ca1c623e0fd1213cef5eb0fa947ac32e0d41ab146d5dd0e52b12f47d269214b941fd23f976d07cf01f4b07d9ee7d7b9de2862e2910ffc743728db297f71b4218981a6703d44caeb33e482edb493cb02ee503ef42479e3390d097a1622e0f1f19724cbf8c05a43c69263a5f5249d4cee51dec601dfe3b5bd4b1f18af77221d3ba20e3e758da0f7773cdd0d3ae6667b94cf429505c4c9981ece75c919c9185f0c171b675835943bd37a14961b9f5bd7b8077f8ed2ae432b3b189a2f0e3b73d242d7ea551e5f0532ad74d182e3ac5dca491585ac642dd21ba89)
(br 176
(pk 0 0 0x0)
(br 189
(pk 9 23 0x75b74fb52c05e51f14ef82edb6ac87cf1b374cbfbb3037d448be9332c341b36d527c4db4a5ca1974fe9ef1961f36c32d9f749632dd44340e4985cef0d0f424a59f11b76dc54de130f55ef7948bf0e15b996bca426faeb4d034dd1de79cadb55e2b7e87d7d1fdbb254614d1e19fba46d156dd758ac37936960210cdd36a909b4a52dc87f48da7e46c52c0f48c07a92df1eabc1ba3135d7fa09dee2fb0dca2bb90a394363b01e15db3bcc9c7aaf7ef53ad4b7c58624c4727561988da16a8d65a50f8c1f5cfb92461bc141bd4961018283beab22bade332906f2c860d996e509e268aee7c379944bfd7d96d32c1e01ea44787171a5d596cf17a599644f2917728a4e4032afcb1b01ff20dd2dd4258d46ef149ca8739fd2dd7c99639778d8e697661cfeb3cd2170f94b47b921dca1b548d8e510c5d491caeafba3acee8e718e68c7221fc8c31f7c83ede0d852368d897a5279ca19186d257559237dc6d527f7c82ba926b363bd838140317416ee9272ba18c5ef1e521a68378612bb15e0ebb9debbf28bf6a030539a4bdecf09eb02194828ddbd76cd965c61a8dca560d946568e1ca9a578eb61988128dc8dac733)
(pk 8 31 0xa3ed52c338d8d9deed9ec2d7d90c25d15e994670b83c0be7a1e49ace960dc949e8c94b24b3a699e0daf7171f32c07b3437bd828662ba1efb73ba51abd2abe99e53860fbdd219cfc577d4b05b256aa3d4171299848fb719336352cbeebfd086eb5f421d10197d176597bc92486675890f733ed04d2cc3511f0058627a9c8cb0d17c7b6e78e6966540e34367465d617327d40d12758f83ef3a262d45ad5ccbdea585c372775ca2cc3796139b2cf636cd516180d7aa349ed7aec14678d8f52afd0b5db63d233deda475a84a49de6916d9)))))))
(br 178
(pk 8 33 0xf3395c2a2bb88e5f784ef3a8682e18be45bab24967631d4fe67ab5ef0f04555ff246f1968799c190a4b2fd25d6ea03d255b847ca336385e7ba92c61f750791a7106f4a756335dc07a6d235df34b664d87d67620c6fc6f26c1763067266f9de715b6c333a489ea99a9b37d1eeb7b83bdda797e1bfd1233ffb91d0672bd8143776193571b5df63609e0a1bdf71ca0388cfdda5668323bd85c135448dfe3bc6afb01b4a07b3562fd5217ed2366d0da7e5f86536676949a49acd775d88f7b5d8283249d5871d055eb096cebeb4ab782ac80d8687630797db6d661f44f24611abb603bf8f2cc9377a91fa4c9888b97e0309139235941e68dbf717bb4bf7297e8f4e43caea76365a1cc9f54de788e72aaaed64062657e52bbecf37d8d3353b9)
(br 91
(pk 4 13 0x14358d9a734cdc53291d1eb2cf2169)
(br 165
(br 145
(pk 8 21 0x69086110b961f19f0e53461f065241fdd015ee6e86bf98bd2e644688b8a956ebcca57bd39beb52ba132cfbcf6ead47d2b828fda7aade32f1da5fec987a02b5111882d91e7da477bd6d8d69534f597d9e618098e70891ada50e92039e0355bf87fcf3e924ff64cf70dd9e65bd4acbab48fd76ae7095c7c2fbac6b5d8ff672c7ffe21d9fda3f752232f1c45d4431fffd7b91a02ab423cd7c87571ff23516923985d776a2ff5254a775862f91cd1b)
(pk 8 32 0x30f2d25cc850f81ae504ccc0b46b2438e28dcad3773b53d3ea9eb7295df37c0afe24ccf5931358e505755b8861f6951d53afdc21e32abac388e1e9ca875ba9ea35937dc8ae17e8bd66963809e1f49ea4ba9c3598e379a527566ab90f45fcad4fe43937a56abb96da65e915ca3969df6141b0314a4a6f4aaf59e77afa5f0f886d339137d746d3335df29cfe9b67e33f28bac3d5ee52f797cbf2b9615eee53a8ff48e59506da47e2865f38aefa676a51bd3aa8b2b4d243f02eb943428906d084e3f72030f7d73d6784cdff06c887e42a2b7adcdf0f8865f6987f46c651b90fef499b297ea2065ee9597f88c9e0d843b70ff7ebbea4f30ac60de3977e9e3f2f9962d22adfbabb))
(br 101
(pk 0 0 0x0)
(br 87
(pk 0 0 0x0)
(br 169
(br 175
(pk 6 21 0x1ba7c87c851b5385798adcaa2d6dbb66610c26c4521bdd06fee2a89c250ee561fbc5a79923d2eea8cc8d45eb6c56ed49ea74969a6f4b19be1445b8c1e58f5adcfe83)
(pk 9 29 0x3615837456225b2f8565e6594d2ed09d595a6bbe70dba0e3d4f7bd7703cf94d3df4785971394dfbcc1b5dcac0d1b62ee5293efcf7d3789d7af32bc0d83831159349b6ada3693da643443e2689acf6e5b01f243b5d91c2e1277b4c565b75a481fc2b2950310d75511b293af097f9ab13383eb627698ad6527481abfa7ee80d3b3886f0bac5ef21299b1c3ba715dc57b16475969c6238bf386c71adb13aecce9bdfa653fb0d46eb07a3da56653546edfb7c7c91f33a31adcca1e9227588a4329dccc99c78d99bda0d8b5c3ed125f85dd5563e9c9269c2fc7017cee9f253d107962f9b233565f2bebccb6362f6ea9ea732e9072d5218d33594e7502e547bb5677ebdcb55261835c86bdd2678e3ae5b1c9183c311aec81bbfd21464df20f5d749a6c57d3ac7946db4915e2b591b5df53c9a1ef9883d57ee61b75559629ed81e724789e9cca4cfa8e5b11f472fcbeed3ef01934afbb4b27fa4cf1fa8abd69c75fba9ef718b45b37c67556916957b506eb19da46c0d51b4def53d13ef1e499c87cfd7ddf6bea66d290b351e6f9fd4f8cd3b7594987))
(pk 6 21 0x18e8cc7da93d242458d109998b6e6639b3b4889c29f7eebad067f37da4fd648e653aa1)))))))))
(br 176
(br 159
(br 178
(br 108
(pk 8 25 0x60d21ebe9c47e43d9d279e72564ef119773f0748c0c846bea4f5eed971f658b2fbff388e27ecb5efe707fe21d0cfd723b4a3f58a264ca4e93cab072addc671b0fbef1c3399765da1f329ca8708c4ebbf9d197eda33b19aa8349608f0d4e71df555df176ef6674fe83465549753dfe3ff9c63df60f9632ebc42332e09d1cc2fb31c2c93ca190f48c197c331e4f5565877edc4fb033ae72c0e06fc4951d3ec3086c3c7e618d84ee533e43d9df3af038cab16a8aff133afa40f8ea4aa037c5970f7e4f4af1f388b3b692eb77eda1bdb2e0a81c6b2bbedf106578cd0648cce11f5)
(br 100
(pk 9 28 0x36dd09a93c4a27baa3cd33bab106cfc8d04c93a47c39f7543ea212c4e1d8f0f1dd03c06ea1b40e01e3b643605dd769b0bee3ceb9b4fe030e9f827af9c7587aad1c714a48378eb1ff1661e13f32aadd290f8d68c9109a22b50abef1d7d79b0d0eaabe1389603d7c36aafb064a4ef0f831404f14301a32eabe91aa86b13cf450f772bc4a2d7bbfcbdd7d0384ef3768d60daf91439e74452c73f31c4b54347b8fcaefb53efc2227239261ec30932aca1f61f38c7e3be613ce50c09f7586a2f90186f013f1d50c3689e35b61235f687bbac45f7e9461eb759c7091acaefb1e23f1992925c525b450fce4908bc7097d86f185d6f1984e2da3086f6e84d43130450e5b42691999df5dcc66468f98f5425d3928262246881c8c97d8249617d6eb199d12df9f777751187795c9a8c896bf1185223251fa9d13cca75c72ffec923eb1f88b2612cfec8d2fd27897f99693f1d0398f5544c7f88bfbe865d5243e1a08e8d27124950eb20cacc270d48cd191300d89c95383234301acc0f2722d845f64df1983e1df2b927a4890613a2f98636dd3f0fe075dccb9642743da624b357bf04d530c24a7ed23)
(br 60
(pk 5 13 0x186c763235ba52ed55f380fc71f9cbe713be230ac86d97450e0b)
(pk 9 34 0x223f9a6f3b258a247f238e27921113162c90984ebe1b2bd9b1a897d1109bdcd3bb947a98efd5dbfdf75695fac930e9a6b37bc4e121bc3394cac60b08b2e89b2e4a04e398f47adf8138d727c941d777f99df1471c440cc66ea01be23c56562ac5451ebeb1aee677cc66eb24f51196608b1df7715d648eac5f3be313c41c764f259255c92160d538f9d62cfac26b7436ea2700e0f27af79209e7cc3bff38e5d32fe897f8c16f89f8d365e19ca6547b75b2e2ff0d03b65dbbd416131848d7daf753b9f2464994416eb8eb9f5ef66f8848461df006ef04b1cb38ea86c33f57da665915ee2792e2afcdf5dd193ac9493394ff63924e926d362c1a898a8caee5fddf3b1a9c1631d7bf9c4e0b067a84ac71f93c65dfb9f3968be2de210712b2f39265117157d2d74c127562a204def0f5dd8624c26fcc3c661fbca87f153a3c1649efb464161292bc66b12467dd43ea1111b6d07f6663f5ed1ffe706a9c461c921f8064e1312d8d7b98cc93d4ae0246d072c5b2fb927fafb0c93a6494f48e444c55dc4977f56339fa327f9c1918727e20d0a08df12341df098fcae2dac333be0d44f03be6f148ce2a43741f25d562bea3d8d0e25d5))))
(br 163
(pk 8 28 0x24f15440792bde0d5dc75bd39fb69137744d87135ca7c9f276b941954307f189bba4558a234f6926fa27e1d6c60f01f152e33a3c16d292ca01f45bac33fa1c52444dbb950c48195769051b067beaa8481a2783310c1a39fb695ee58b707f1a883d1eeb7bd0712aa197dd57d658eb0791439cad3c217ddef791d8b053fb2d7b8462ff5f844d1f2a1abb4c9758a87c2cebd12d86120d6eb1bed628f05d9)
(br 173
(pk 8 22 0x2ef83554711b6951a35d1a6c7868e23606af72c5dfb7c72f56101a9a2306ff7cfbd9fd2ef94837f74a92fef31c3f6586bdea78fab53f6a8a9650e0b6ebde13f60abf4cb3ea283ffb1acddaba53634e3d0eb2dd5188977c489a8a51da9dbef1356f7b9863a30b843ea355d3d72cb1e9c0db2f4bae129b59268188f9b5b9441d8f079acc7264471247b4bf46c9bfdf23fb6e11f858ba71e83bb6e11f84b9965ddf38a445df7ddaa54a56fef0ff74221312c13c770d91147edd4da863b46bbf2fce944fc8edd25c4406f789a195901e237f0fea5a5f645539c846cbb1)
(br 183
(br 157
(pk 8 21 0x23dc5908efd6613c186b22c27f9134fd15fa3e7cfaeed90765f66b553f48967ba2629976a7eff964990a8fcdded964496534e824ea87234582445443bbb6e19c16228a275596b45468e518a3c343b4c9efaca89ad45b75a44e5f111b38556bf47badc0beda8c36ff1c41e38819078460347b9144ab8033ac775d56ed86c0fc383dfe1bc2ae3916edafcfb75be847866e9743b4e1dfd0771f8a43d18f)
(pk 9 31 0xfdd72b81675c25f9151b8a8f0ab749ed12cc46128dbb6eaf33f41c237c854e532b2d0eb570bfc1b0a3a0dfd8bbe7e8d554cb1d76aef9fd652e0d81efb0565ac84665258466c0dc39da4e1551b75ccbac9365867ef9c18456421fedee61ab8e671c4ebf33b4c0b3a33a0f75d58670f9876dc57ff5515e8cc71bebaf8a233b85481513ffcef43aac76b881f5452b0fe8a186b7d99c0f05486ab053f20c1307fc906cf8e2190e8973f06cba0debc0b7a4db53b857f8e1f9075f9d59db8738e0cdf17fb844a72a1c6b38577dc72cae87bb57a8c897856eeabf41c83c305935468f6ea1c4d3a4943fd977c6ddb0fe0ffd3cffcb2ae0fb8487b2e20f9dbddabd709df23aaacbbdc32e67118087d75ee151f9d67755b82d86eb510ffe277b65d550e1b7621a591f852e3060a1c4b579aaa3ecdd4ebffec1fab5ee7d87e1d0390e41ecc93f5ca1f8d9d5f61f4943ab966555b996fd367315b2e965c3613fff5cfbb107565f16c293f6eba0739c194657b99f5570b2dfe4b38a1f2dceb82baa5c8d547cc6551aa32b943b8673336b148e591b53e3e9))
(br 186
(pk 5 15 0x28614369d30aaef9ca1b7f9fb5e70b1f4ecc457bbfc3792e87229ffae0ae5bb647)
(br 198
(br 157
(pk 9 24 0x145865ff570849d54774c8c2ce4aef387da40b0ee9091104ee89c9a2530d7cca09e7bbcd91f5cdd07a8a92f44f7d37ec8d5615110fb7424efb23e6fdc21f059cb497e1cea7384fd70359444be2c82cee1934243e2503c9ed12cbbc26385a6ce1e1e23ffcbe9e87c06133fc1ea22711d469dc222c734e94870a89c9a3ef98a5c9dbab3ccfed45f85aac9a0d0f88bfb8d8e8f10df6eb54c302fcf4846540b650ab7469fdb220f87039864a0657f4461c1dfb6907b2fb2f5ce21b9f3f6de1129547cbf0c9de3bfa83c20f6e1f3941d526d95c379de2506a8b49d42d2add7bcfc25c597a1f7f91cf3c78331d2ff858b1261ac305a0712c3853c2274cd3591deebf9adce1fd0d88df38ef235cbb6032b776f8416ff09ab9fa3f227fc436aa87109fd56100cafcf8ef32c8997cf9c2191dfa63bf0c77abb5eeba1c1f0b714e857e7f4c9)
(br 151
(pk 8 29 0xa437edda46f85acfe821fe89846fea1ce85be31f506227685feacdf87d34dbdee5925ff7cfdfed8bbeb259c7fa9515057fcd2cd8d62648a09aa9157eff5707dbd2cf85fcab695ee6d0a7ced4b355a1c19234af3d08ac9faae457f8ea7add0daac9057aba65bb1d0f4aaee9e92e62cdadd07ec9e6fe55bdcf365d213128db4ae0cd6da9ef384dcfbfc435baa87da649268b34da92483e90b0d9a6449ce7dd5270749e3432f5ce7df6cbf5a18f146419a7a7fcf75eeb53bc3e4f61ccadd43d0386c2a251ef232536b20f2aadc3741eff73e77a1ef37c41ac5b1d6719f13be4f09ce5ff9c4aea0b10cb32789)
(br 145
(pk 6 21 0x4dfdfeaf7ea75255e86f63bde695bbfaefacd4e13e19baa4c3b26ec79a564340cbe9bf1524f24e9732ea5f34868d37f657bb74b722362cd9a9caa44363f872dcf78d89)
(pk 9 28 0x4f4bd09a748b3957e7993bb4c66b0efda1c729f6dc6d07dc8b4db6fb611789dfbff94675679bfd7f77c273db50e52c6d3519ab9fcbbe528a1162a5ba1c5bd53a63a288b4b98f2a1d3bd7a36927ce695c89190d8e130dac8efcbffb14a34930e5e893aed46cc606f0bace505b748d438450cffc5bc4fb37d95c36249d29394c60f6352189ed9f9c62f842a4bac273e7cc9ee4b739f270da1f482a4f52e359f7f27ca6b1dfa3507ee4bd148342c0da29b148d966db42ef32f881ae426c9fd77eaa51e1110ed90276f0e2b9657b86c909d65a6598588aaa1c7c227b688bf3893cfefb93aa95c93ca42d0e2be2cb2cb1968948aa6c2287591b5f31d6641c5a18d8fd6ec7479fefc274696652e7c7ff643e1caa8793a45724c1b55860b76b4b4b6e1dc13c05a6a9dd51a8776136111675aa52b3bbe20f6e9708a9ab3ab0ae59dbe9c389b1e295840f8865232e77b0d1e2bc46ef8ed91166ca7150b3071e37e47cb2dcaa9bb35905aaf1c5bf5658587ae39397e93d36e11273ecb46425865858b069de3f7fb1ca48ef897b7e93c4eb2d259c3a6fece16979d5b5450f7be3fd))))
(br 146
(pk 8 29 0x7f8d86c7534b3b70ded2afc50d7d5197ea40992a235b3e3bcf13e26109c54f3a860fc3927ec44fca86235a30a8287e4e3a22dd7daf80a7d2d0ca57d0fd151e5fe94bf0ccb31f51996f561fa1ffc2afb08de753a344d7f8185b6453f5fd3d1ef8c06c9d56aae192eaa3296347b4dba13aae6f3952e7fd93cd94b144f3649e5b9161a8c0d8f6e925ba9704fd89cbe34c250eeddbe30d85f0b67ae4947)
(pk 8 28 0x367ed21fdfaad54be875eb4c0b79acb161b13f5cd3c669bcd2aa73f934377704d7f50c923aca054709213cb0a8d6aa4d62c0b271847ffb393af36be127bf18a5d7ff14a489f4811d9ab8e104abd9aabfc26257d91a59df87455e6a22b93aaea1950c24a3d4fec60b4e061d75ef72dced3f81534f7cfcf3270fe6f376a81a8e3dfab0e86dd6edcb2ac89061b9503594830d81489ccd94dadc8f7bf02cda0e916551af97dbf5555e3f8306af57b8c21bc8d20c487c13c233afc7e4ef3929cc92eb73bde7234619e8198fcef5f82c1b928a25cfe1bd21384bdfbfa91642aac83f3152c8746e3cb725f181b4e132035132a3d6556c61bc5d23aef9f74e1b6bdff50f1c0deb7184fe7ea2edafd7b8159788774ac52ddf7c2a1b519a546b659954e5725c8ee5))))))))
(br 165
(br 178
(pk 9 28 0x838be1fbf81f5f232557a4f12c034984acebf0ce4a0d0912f845abfe1c8efb0916f747f6d846906458724268c8486b25becdd2508a3bad7e33f0f9c118db07dba1249ddceb6e858eb0320f24ae13728e534c9aa491711012387ce2bf1b37da667d97faeeaa0bb4d55e71133f09e7a211b6ceb3fb280bf6e78cfd6d3120dd5ec64917c3eabf3f742fee81b06fb015daaf117fce3d72edd6e508b485a907cce3c40c84ece2624bf9f83be11d9776914aec6046270724d7e1b6aad2e1ea17b484c976edcb1f80c3e6ed53ec48062ed5f9ccb59e1007db3338427f7c3ff9c8d69bad6555ba1f184bdf4b84df2a89471fddaa2a2c7eb276eebcc5d7ef88bd6018d9dae544f271a4c30b3d96cc6612e175f50d9cab26fbf7dd76ea98a2f007e7d39e8eabf7f75dfbe1f1fe3c7125fda4abc7e71dd62c236a33df92641b49db52334de3c52791a3e41e386b09e11548a8b76ec1f0b1661face10187db091af885c1f925f86bec136711b8e2ff1f4f508d2b2eab4f4a9488b58a272ef82d7fda5725d44cae5a7)
(br 182
(pk 8 25 0x6592e0d95ef3cf7f83510587fd67cddb99036d5ba030fe36fb1fa9139ca9e9764569ccc75e686c97559be3f7cbd9c9e6cf3fbe586650dac8ba4765e90c25f8187fa47fb32eb174ea378f75586271d79a6bc9c9737d461b7caad1c3fdd0973f7208d5832fc52fe99e5f6977edc6693afaab0162d865b6782df24bb74f93f591748a6f9fc6f81e3043eaf933bb6cf6c21ffda27897726512b8473273e6fca69c5b7687fe597c19ceab1cd77dc9e765bd9bb7b98c0c9333266047203010da0c4fd4c7a4c76e5f91416b20377d7)
(br 194
(pk 8 25 0xb144697c89561399acbdefb19f484718ce1906c3e1db58cc4ba355ee4af6ce62a67ec24383f2450c324f42e45469560dbf9149424067ae311a9305c92ed848d9c416c646a9248a4e657a788b39999f88e655969b4b74e2272d9261c43b161fad73048d95a137b836cf39a1c543f2b68a846d3d784cf04ccefc4f58d33229f814d88b9bde04adf9a32250f926a95b64ebba0acd925bb7b99e7f024cc9ccf111b0fe468c39e7ddc81e1cb2be0b1c87c7301bdc653cc5e309d395679f2ffc01097399ff165dff5c49d24d88e795dfe234fd7e558124fd9da9224e1d326f2ced499244a22cb38994f38dbb69b7fa983)
(br 190
(pk 8 25 0x7d4f0d84c443ab95df185ba1bceb067e273ee4481f3c5df6275df65afa99a487ccec6137f218445ffc95c0b90d4c5462a27aefafdcb19f907d70657c1cfab9ff2fce445330371b75fe5f52293f8feb41f90c3ebd2975c2c756e9fadd8cf99987f4f5ee5f95e0c4a7fb327ce35df7d95c3782a4e520b8d84914fdf76685deb8e44d6e63ff2ef333faf7569f4eb836727ee5148fe451c83637dc837f9b)
(pk 8 24 0xeb0f62352ee4fe729faf7695e91c05f613fa1ce5eefcf3769fc8abbe363f8daee2725cfcdf5923994169b5397f74393b6c9114151b4cd8f61ea1caa4edae63faa977c0b79d7ea795d66454bf999486b728378dbe4fe7e24fbf47219bac5b49d6a452e50fc225c8d54f63059cffc06d14e5678a8fe21fcbed333994dd824636272f82d86251434cd9e7e52f94d994e54384e8e1926652f333f19106c1f273ee5fadeeb3dc52fa8b28dbbda39d2449770e0b14d91dbd5f76e9104b3c1b8c2a85e0e0dc6e4abe7d72fc93f23ce0ef921becaebbe5841abdc83aef8647b398891abdeac06454e6bdffc6c2f97f86dce0c9cca4bb749973e784f91cf5631421f9cdd119b0bf61fc486bdf2caaab2352633dfc0dfcf6a6f69a3dced4719ff3d730d15974f07e8afb2ba983)))))
(br 163
(br 140
(pk 7 23 0x1341ecfc6bb329ca01e1b448f1b11592c9cace47f58678f551175b3d8d7c060655607025fefa12c3903f53af48260e0e50303c03cf15ac93d93c4bdea86b77543b4a897c4648495f67d905c6c8775f68cfd3d0c69037f19f244bfa24897284b5780611ad4150f5435b97da5ce75bb48881e96cb12c794527a9797d17acc5f3fbceeb2414a54e72b9)
(pk 9 26 0x862e1f25d0e5bb391f6ac303417abf19bab7d27dafaebbab9361cb11b46378946ce24cf03c25496297ce7c60d12c4b91a07658861f3392623df4fbea7298e8d6a7df594786397480d07bed86d2bec1c8f8719762673f99eea2e81c433b6faa3134f375f6d2a5a884c90433efde1362ea1db4fcf5f416a2c37ea488b14f67ee89445bfa6946be26f5a1c75b941e10fb1735a81e87b14cf2f00b729fd0ec6f3a6a4f148fb48bc0c00d4a340305cd74b20efe15e4cdfc3217b4887d4079fd7bdd9459ec37569066ee0cbbbd4b17b4d89073fc38d83610d481167f6543630300fa9ca06b3a2788759b9817252c018d88672172f5da5cb313dddfb5da4a1cdda581e036e7e148f31fdd05cbcdd6700d4b76af8ff27c95e95780ea89355c9daa585f29032f10f2c17390f8195fb13b59b604ea93330bc0566b2bb49ef8886670d894a91))
(br 175
(pk 6 16 0xf6a42d461b05f74a40eb98367d396e9ee320fee6effd4327a4189ad47db119af6fbab8b1dd0a5f769ca7f)
(br 167
(br 151
(br 141
(pk 6 19 0x2dad5dbd536cf094901806a4f653ecd62a59778ea33e4f78354b22cbf7b12f1e25c0cbf9b162fbe4b1c5bbbdd31c9729f62175dc8d562aeddae2a3dba5214521351a9ecf7205c3)
(pk 9 26 0x4cc1cccccf8f365eaaf491ad4f2db0dd6a957e57726e8cea2675e1032bf39af7ff02d87278ede15dc1387064da8e1ca3768ad9f760a28d7eb39b7da0c1524bbc763d239a0de61964fbc929df43c2acdb7554331e96bb51bfc1416444eb225cff5209d88cf247307acc25abd4b0a6c7843dd89991115ec9ff8ec58e64b8a4d66992719ae219a071cc5c7363bfec55676cf4b101a57b1916220331848c283f7819d5b1d6c7138696f633c48358f65fc5571a32cb91fcd29cb89ef22149117025484673897856238e397f3d9b02bb56d82763760b67b499ddab1558990fe11efd51155e0eade304dc66469650f7270db62fc8b3db42aa86ed91a9cffc130cc7381a6cbf1ca356669e152c26b26933d5e7f1c448742ce15910d03d89fe060591525dcbfaacf7699c4a23463ff3ccfe109a4f43cae671cea1aec141a2be92ad569639feeb327e7740a46826b20b91aa8e38ebb397f8caab6a3fb99ec19da50ec33b6b360ff73dd4d9adef375233dbcdc50f7bae4aa0639851cfd8742d866eb1eca9096cfa38f))
(pk 8 30 0x2963854eeafad2a35905848b1e110faa48bfa58994b557599c19b857d12b4b92c3438482429cc9b477e86b0b3a293499e96df1778fa783b4b7eafac3515905a9ed24e06ff9bb8c37ce8caaab2779c895fe1d92d78accfbaa2ce17fab9c5bb5143b3d3d2f41d2a493a8cb5e55727b20cdff78f3dd3981dc55dd8b33aad0ec33742c3a6527516c6a3d4592389f7546bb9d6aa884a1fee158e774596555a8dc2aa8362c4e4f774bc0fb53fdd4dd05b0d8d45c5fb38bef12cc8ce70d3a88eff73ddc21afc614cc4cb4a5f86622dfbf8e099ceec5fb8933c7637267b1c3b761adc8770d44bb872baaec98ef611ac7720bbdbe4c7b2fba7c7d430759ed4332ee8e6a81e0ab13fbfc250ebddfa9b6367aac8bb4e5))
(pk 9 29 0x1ee1dd75758860a027094cda8d6270a39a5be5fb861c29e646c32c34e2b57f551396dd6b1374481a1ba31ff0cc5e35f50e0bbb8eb812ee960a21acd0e58a96ea3eaec430507857c926e0e4db89bfa65537784041ea35f57ec36943b3d8cddeafb234699adc4cb36f311e3c47c704a0f2af1cc799857dd23478949957d23f0b91d7c731e6dbe59388eba5f74bfeabebce46b480649572ce1030497533048aa8d8e1ac2358a3a9e707dfb16ed9364c80f1f377e5145d7e9792536c5b484c8e677eb0d46a412bbedf2ab91875407e3aef8fa1f44c83fd3f5d772553886dbac36399da544065e75d7a1f15e0215697dd4b170558ea2455df7e9f73ed3c64755a6671f763eecf26b4dc2671d23f481e871759a13777706b9b0976d4b0a99ac362c26a580d96c7096bd9ef91d335d70ccfdf4d334526cba72fd1324447acb36ed3d3ae31108a2807ee691330d8e225e6381b744d639cbce498f44b249d3118731d94ae165fa86ff))))))
(br 76
(pk 0 0 0x0)
(br 178
(br 163
(br 140
(pk 8 23 0xc3251b0b86db3c9181eaa768575a074a9ca0eeb930fc383e0fc791e621a12a4c7203dfe4bc6326b787c5e0c83c03cbef7b1c7e1a91d4952a172912c8986b5b20f94e91340f2ac7d0eed69879279869375834788c3ebfe2cdae4d4f1ca6d01993b7be2bdc2e64dc80e58fd03d7ea180d61ba8ad76f79c9daeb9f457d75d8d0f43b4d38126a5ca031483df175cce26e367f698c96ff1203687a3aaf669ca22a3da6190f0d8f2c9990991e01acaac0384606dbd55472c26225e7689aa31eca11f0f0d5f39dfd206c398d96c3099a57f5bc06ff2fa884db7bace55f63ce4ca5161c1c72c3ac907d36a43ce64fb3)
(br 119
(pk 8 26 0x799d40ae526058f90e4b5399fba12c235ee17078bdc96fa04b536e81eeb75550ad850f178d75547097563949bdfda6e82d490f660c7b4a6aa2b5bafaebaede7635967a4f751253b2ed08c56ab551294ff14ccd76bc3e310b97d761cb29b4ff17bb73ced2ffbc0be2f7436b759c5349ebdc2edd15f44c8c25dd158d76514d5b3d5431170c7b4675f078ef3efd6c309439c85c6d338cb459fd4eb057694bee2b1fb342e3b5ae8e3686b7f14dd8d7213c2f50dd5331d63fc5d597d0919d9b65bd9bad44c592c621f537bd9ec315a67278ab6b8289639532db07b0d9e2fd43291f978dc9)
(br 175
(pk 7 21 0x1620bf9bcfd603e4f59486f1706ccf9e498905fde6edb82f0e67a48f962e46779ce55687c303407c96ea1c4ba206c24040f7299faaa1812e5061171ffb483c91ac06311b1e7bbf60261fc89224f1375cadf34079c8fb4d06406c718f8b9492e527858468d8aeb146716c367bedd7486707bb52ea7)
(br 98
(pk 7 26 0x54333ced1de55b8634f79f7596ff3cf18da533ae556a4998c2587f741a537f99c5e0f3758e0e33b1bad7da48f63ea798a7d72423ac500e133de4a2b79447ed8f352f63af98bd377493fe6ee928a5c4dfd729a6fa4781f86759ca779ae1b6953df7eb8ac314c976aaf125ca15b5d50c5d8cc8ccf9eea49893b4c3096cacf03cf71e61ff8ec6d87)
(br 189
(pk 9 25 0x5ab342e00a3d588e23e91caceeb7dddb11c5cfbef9b311fe20108d2659bedc96e76d1ca74f0cf1726b35faebb9df61a1d7db3752f9cb9188e1464c8e67ab05c17fbb32cf34b372afa026199c4967fa6685f230cfe7cb0de0bdee0bb911fd4a750c4cdd6300fdd17395f416d2a4dd36e5b49fdd749e8cadebb86f11b75f74566924e5d9148f9bafb09878fbd3625909624941194df4d2fb75dbb1e3e24a3697c270c8f14eeaef3cc309ea5992548a73dd41e0975c6238fe5f0781b62bebaeabdfa4d3adca03ea19bb1e4912ce57de9157bacfea47e196fbb631709550d9647feac58ce5750572625bede9287b3dd748c23b43ab44f3ab4df4de27593c248fdbf0c5f47eaf1261d2679c1bfecd2611fd3dcb55ebed981a87837c95218437bed0ecbe77c523751a55d948cc03aaf7561a3d8c5e53e77db2c1e64fe27db2d8d44a0798849f39159aabd86ebb1a1ef8bad58c2245bca40d190c41e29e77d3355e01df13486bec9381c12135f44a7586807eebed7d1f634781b930e43d5e5f70d038e50b09687d23747fa81b1bdd740e72b2ccbe7c920ff89d72936861bb172cce7d6f8732f0cc3ea43ade13618eccb179e83ff672a0729057307)
(pk 8 27 0xd9e2c986f44f0f152575583d96b7a9c531f6685e4a1e12e189a49090685cce729aee646fb40d8919dcb6276af8365953d2397f4fb12b930ca4d2bbb3d72ce782593ea29c3315ef5431bf339434250259bbd5783fd4b10c9267984a235ee77a1ea453b9648e567148eb1b11bab2c17b179ac893a94f24be3db165f01cf65f5c1ad482bb6d2b7531480a6db24ae492bb95d4463959cc9d5e25b2c3f95c4b65acadc1446a609b114fec1fba7575d2af7ad57d5961b4e3))))))
(br 165
(br 141
(pk 9 26 0x950b0dea2caed3eb8785b4c0bbe9aef89dfe605f6e39cc9da165f64c142e1bcef259c9e524693c87e9989d6033a857c491a4fe10624749e53c714fabe223869fdda3612e323fbb401aaf4923eb0579dc2b5393bc2e02a45df1c47f8896c992308c192518e1bd2e12fa1e3e06f0038ba2792349e4ebb3fe9715d42312c911acecf08d5f5233172ee571fc5c14f2fc457d376957b2636cc9a34172bced312994e38a45324f4529c71d6a7cc8967f2b97d69e7df8d3bf2ec1453d67f172fe4f130637fc517e6291817c988ccf14a482b8a7beb6718ecb247d60a5712c0664eff8449dbc23092e89e1197d7d4a86da1eea77f586cae7f06a4ade29ca5334af595efc3e1fb9498f78a662e653367f59ae7f2b862bfea29e90c59cbed31d0c494895e79269259d47ce6a98ea720f7e1b0de2bcce316787d568883dbde7339c81784a6d367aaafd7787)
(br 151
(br 182
(pk 9 26 0x5bd561fd87f120f3cbedd20cedddabcdd49b20523bb7499323e35d8b80cc6e232f19e206f2211c2784fa5658c060b1f1ff6f4f61e2982b3147f4f64f3b59c8a62cbece5b25d9ec36994c3791aade059e91197b4272db0c36b20b58a5f1f1de0ae7dccbccdb427b7c1c9e9e205b7416af047a84b0ca6c6ab38cc60add5d96648b81483f996f75c6bb76e902bccbce7cea1bcfc670fb7ac5451ae1f1156f5da7ba4ce0aed02bb58c06755bfb0931ccc5f4f4172cc6a6f1172d5da9e82929c501f198df3d6589dfefe57f9c3fa9b75498d4e473d9959e751b129a62e6329a662f5dce2a7698696c31031fe0cd367116ecd316f191f7441ede5317f4dba03270fecec661b3d8e1ebe8908fa427c764f33fbb41a6ee30db0b19375619fcd7311799ee214f1e914c4d5bf374c312cb13936cb5027907e60334853b709e6991136cd739983cf06c4ecb00cbf1669d9e1)
(pk 9 26 0x29377265589bb255ee86cb7c7931ca92c937ba0c777180e9c9e9bb93ffbf166ad4edd3b71a4c721641c7cbb690a6590ff3618959f248326f743679c293dcb5b8a54c2637824fed2c379acb181536cbfb97e2e5fdb862c5d394ed2ff132bc5b177bf12e2a9ccecf2f81467bfdd0fb18e3a4169bea0dc38672567827b436d2a5fa6f48270cb5c61f31f53aa4ca775057287aa7216d30db18491a9e0a1bc2eed1ff3cca469db0e87aa893ea1f5390e722720f7ee200dfa1ea4bf16f0c36d7ac56e9ae73bece61d9699551cc39db9e4a32bb59e0b0978c493d29052ca1e0aeaff6eb4d875626fce87ba8dea72aef721cc2659b6dbc35b91efa8b539fca4e5e64e339888d50e2e2354f5b2e93dfe6704c626764ce293eace54e4994fc4edaa3ee57ac562c36270f9baca62ec94d458a7e66edab5fcc937b75d73ced99c92221c1b25993b533b8aaabf61f689c19767dd3747cbe69d921c4b89cfee2cbd212948db2fcff0f2de2561f516d64366b9de1f38aab741a93e1))
(pk 9 25 0xde714af7984fda872ad233afdbdfe708c7f3598f762adfdef0315617fc522a7fab8ea4e037dbcca60e3fee8fe31e1e4e11948d6ab24687d22ac37bfb1cc2558af8e2afaadefe309bb7b80c7f87e1385c8d711c0cfeff0aa1c931ad86bb148a7bac33b73c933f9e6beb287575b98b31cbc61114fdba5fab0fea523353c91b0d191856e037f8d6bb5a8bf56edd21baf3c7d2f8bf19b8ac30a8d6bb55a1c4a02c99272a3fb7424abed1392c7155926ddfbdf8fe2ff1cb155c1bd48fe6b7fa38fcc9d5e64d7df71710ff39e770c19e71189513b396c2587e779b8489c5da027cf241a95618642907abc33d58bae113385d4c41d59c8bb50fe70906bfd863cfd0cce0dab20f579c22318e4ce112f7418bcf27484ee464eafe25585f395bd56ff923091692bb86f704ff709d5efc22f8ba8b831c315f48f3dabf9d7cc53671fc882ee90a09b262e15d4c01dfccee646279e5417b7857a2c903257328f117a4f4197f846935fce6513b99ed0275b9cd7d2ea9dee79ee8708a77e17012eb0d5dfeb55dff28154506ed9cdfefdb4275f0b8636f3ce0af95b6ed9cd77f2679ccfda5bb4979d41976dfc6f02444fe83b4831422eb7d3d89fcef886d85dc28dc7cb)))
(br 167
(br 151
(br 141
(pk 6 14 0xd29b33e3cce0315bdbdcf4971fe6c297f8f0ad37da678b6fe8789993b51eccc8751c3f92a6d8d47feb277469c70b0f79e46b905d559e2b40ee14987)
(br 123
(pk 7 23 0x1c52070c4e4a78a4987c81f0ecddb1bde7f5a96a1433b9f302ddcd3da639ef474f7a8c75501ac53acf76b28b53a1602a38744d4f43de6eaed67c381a9ae62721a9ea1e2558a557b4da54878c59ccf7becba82c0dd2069ed03adeb15378caa7bcef68cf2563e108eff8e63ab01b9e3ad2c717dd)
(br 117
(pk 9 24 0xf86109049662f5787cabecd889467c762948c0f11df0de09bf70b387b38fc91d658c1abf7264c069dcf24c3a3e81c8d21fc2c6b283e2c15f3d3ddf149ff263abc57a549332a1eb253211fb426d79956a254f5ef82cbaee0697e56c6a6ba325b40f8b4dec683b3d2aabf483bf32458bb7e4880c3f125310692692c8c2b4732627a82eab768d6aa49f7ad5073873da467bf33d7e24127beff18cf52c61b3624b9f72ed63090681ba42c1341e3811985565ee0badb3392e48dd42313c984b55c1c49ec2f88bf24627662d995daeacf69e13ca6944dc41233b4b196c9606e79c493753b027670f1b2e23e4dd4e25b3b1f04d64ce440644f1de53a7bee14645609e39defb894b6678975110d6b30b2ca4c8354312849de0a8e1888baa2c4eb26fbb388d25d3647246f2f696f2a19dbdf6b3d34be2b576aaf35cce1269e77cc5811986c5a4e554069b31097843155eb1b310f0d1f24c121640eaa5b4128d113278ea41f43dd4720f37887630ade253108c9e5ee52b7b384cc6ba409f51763c97f)
(pk 7 24 0x387b4cf92b5757be499f86bb84c886b91472df578ea67938b16a460726d258b9bceb6293c9bbb30c2954ed657204d6f1863f5c61358a81d3d5d82a0d2799d9fc50946792fb06a0ebbaaf551dbac39da2524fbf0b31d760a32bb4ae3b490547d22759))))
(br 141
(pk 5 12 0x11c4e01ccef2b74b51166f9fc0bed4b95cdd13d8a33b90ec3b2351)
(br 155
(pk 8 28 0xf9622eb35a82cd2c921f3487fc845fcdf49e6959c31d23f3af09c37b8b564e1d658c75f2711884b61bf6e9497e5f8687dfabb02331735b71f447444ef065311ddd3bdaf798acb6e28a6ac949ea7aaf1f8cc8a24a0de12f7ea6e8632593670c9df80dfaa7a4f1fa278e8f19b55ee139bdeb79377b9fcc9999127518926fb092da487ccf86be8bfa2b782a4f199194a431923a7b798cceeb0dbe5ac3b1993b20f)
(pk 9 38 0x1de3aeb76c9535df61a6eaba0c4ed2df81b50dd5242356eb8a77a9ebe8ad652493ba4684b36c5b4d60959055f5da038bdcef4aa7896570653b52eb40ee2ac5da8f53fed4d562898ddd0ec60f27ba447cf03ea7d4b36f1788c5259532357ba1eaf1a5dd93c01c4c3a136751ebf0c69ea647aa1e1a1d8c53bb83c1f1367a66275591dc89eee995c553c8e6ef586365d44e1e2bed430fb484d1ecf29670bd9329eea64d677e752f5318862df492914c257d7683c5fc780c3e9212a795ccb9e419da6ff4bf3f7ab3d0e0b5dc4f9a103ac55883d27b0c241613f5395366b3d5644652fd4c395387093bf5f58c31dd495bc31eea991dc8e7a97ef65b2fe6c3babc1e630e8c4344a53620354dface1be25aeec65b67a6dd5241e2443a9e91499d0ed23787307def54079fc1629dd1fc991fc2416bb6e80c156a2f6fadebdc3ef2a0ddb66a484d378e3f0135562b16f7aee257146241f3d4422f1c441ac34383d7d7ef090e8f17))))
(br 159
(br 173
(br 157
(pk 7 24 0x31ca7747e471265a5c44dd11d35505b483764ebc381aceaa9355ff43b776bcd375f8aa27e97f7719f4cabc56be3cd231c48dda80383f77dc8451e26eeb48ff161d84c4b37d8b5f416c71fb75c5557f2c9c8e4f8a9a2870f96ace0ff50eacc914ddcaa247f0fe38367e0f)
(pk 9 26 0x3a9fe11b75ab4a7f1ff9c696dfa65bcc4cb555bc62c27ecb88381786be95d1c7f7e2fedeb147edd3fe2c69fd3fb94b70d8c4ceb7bad647e0f0ceb7f38fc613f8c4485d3ce0fbdc6e8343ecec73947b8a4ba0ebbad4161841a77bb403aefa3d8e4bb8abbe1bde43e4889fffb07bf7c5039d7623f6951964d8ebe99c7fc786e18ae01dcca32be877d6955941c4874891f45ba3658830e1b16a27fbf638fd274849338daaf12be82ddad2a2d704d50aa22fad8e01d24482dca5506c7c8ea223d62ad4fee28d837457d1ba81c5327288d9323a8c926aa98836b787ffc18c7a8afa7f6eb9975863243efbd93ece5457d64cd76ed5e58a0e262c988c81fececfeb17fadeaa3c44872308dafa7e469248d09f39878e0f528701a8f557533addc5268735192d3229356fba1e2b28fff21f860f2ca39448ac993562ea15bf05b49261c1ac35914e6f3fdd6e727799d0eed1992383cba75f1c3b6fc1ebdc35a9755bcbfaac7058906beb919b))
(pk 8 30 0x26c9345fe0cbad86b14f4e21bc6b8994b75de29189649b1df1067068df680d8e6f8364a955aac57deb125f79aee29d330e883263d5049fdd66e80e4403519b12e7fea30d8e57268da8aee957bdfedd5ba6de6d3271ba36f355a877ec60b08c380f0649338b1d0f5781b671f1f6b6c8d562bf296307aa80f58e1817e6bea4662c74a921351991aacdc48d7201a7f00e6b8e9842761e398eaf7eaa1847c8d757db4d25e7a46901cc7272698e13552969bb5578a4c4935b8931c717357374c712b7923f836ed12b4c9c0f26a4e94f359d124c387fd20a4d0b163a572e5))
(br 141
(pk 0 0 0x0)
(br 189
(pk 0 0 0x0)
(br 99
(pk 0 0 0x0)
(br 87
(pk 0 0 0x0)
(br 157
(pk 9 31 0x1a67512d2270d8efae4f5c27089207ea0a1bf9efd53cc4ee279c2f367269a3ba669a5ba36d330f3cae5e0b02ccfdd0bacd8d36ab8e491d78470d1670cbd540e03e766293cced3921bce20f97955c84afb388bc7be1b7e67abee9a786be93d70d913d7fc62fcbf1c1e3e775e705a6dd46b633f06d8c170e0c774aa5e374fe62e58b8f5dc7563a3b4a8957747e72df2a9f752b54cd44e23b1f914aecd174bf078cc86cb22b26b2c4cb16ea8705aefb345d228fcaff29230df2c76cb8daab8a1430789947399fb64e4f683035e18d85d9efd531e7123c4c07b4cdf487c59442d9a4d1fa4bf888c731c7649b357ea452625572abcabd43bc25fd92a808c2b14765762c75a6b7b394557baa3cf1078fcdf09ee99e18aa8fc2ee162dfccfebaee67d961afa0b7eb8a67e98916e5507a89563c35895f9c2a7baff203f2c17f713275c222e79dcc5a1db878dfa89d78f234d33b638ea28333f78706b11175151cb78ef341debafc8f9e6eb7d330abbad973bd0eb23a0f1849361b8abe86249aa8f597157db514e2cc7ea6fb482c6656f7f9bbb)
(pk 8 33 0x329db841e0358969eb9b6343997a82cfe1b290d6bf254099b07be66c1f93319adde765b3497bf3874a4dcde1be7a70c3ceb97f3d48c0907d5e64d9a764f5c4bf1da90ab12d2839c476abe7a361de2c163e412fb0697ef7d0f2463b79d9756719e80e5981e2dac92602bb9de2526acfae12296705bf89326c7fa8c6528782fae35ad69e2cccb83f09578b0de75929482ce2ea664554db4abdca47f1b3b43e4ee818e9515eef3526ed99e6fed3554da9e8775e3c69139fd076bd7d79934768f23f0c8fb2b30ee4f5c16875de0c09b353d56cd5f51ee0b41a49a60f3f1d75895d1eebbaafc8fc5d492dbf5e505b74dfbb))))))))))
(br 159
(pk 9 38 0x23ea1aa88bad44b43438cca8efcbe737997f3d1977ef3baeaec621caf50d6e87bccbe9e8e78c5b596ed1302776930fc7cbb92543119d731cfc861f9d83f1b11596308d6f7f2fc7e5f115963ff2a1b18574a26fc673ab2ecbbbf1745e4b85a3b7c8d6275587e2a1f5bb18199f0fec48f3261b0d41c4a7380c3ed2a4a7ac65f55fe81f63efc6b13aadfbe92fd2fd5c773676c3b8dfe22bfb35ee5433bc8fed8bba877e732fb1977fa28c797c4f4f15d1e7d08d5956430ecaf665f88cbbbdcbf9b31e94a87937101ba86a31fe197dda49dd115126f1dc6eb2ed97fa1fb95a51ceaccf87e069b1c446758fef759a91db0b79f8dbf6ef0ccef341dd687555dccad3139fa318f3b71ba97d36ddfb2a19fa717dbacce22c76e9fd26cbb476570b536bde9cc6c706fec97148b57b995659308c2acb5ba6c37ecfe85)
(br 87
(pk 0 0 0x0)
(br 185
(pk 6 28 0x7f2f8f39536264e6b17d80eecaf7e92b78fa5df09774f2de26543fd37d9a47f5ddac6ff1d8882af7)
(pk 9 40 0x3fac8c3b31e875196de6ab7dad59cfe1553d4e3e8c562aad553d399948ef32ee8b16271fc6cef61a1d7d21c20f66fc061f29f1c8e3fd19517a9e28dda1d77259445d5665196a97653eaee9a6c73cfbae71e1cf7477a88fbf53da6eb91a8ff8f361d2edfd8677a1c3aca274dc92ec2ef0efd563c8f8709b99a323c5e35ffd430e8b21b1e764d803dd38b2d62b8a2b5f478b0dd751bb15765f71e47c388eaafb3b1fdcc4e1b518fe04e537da7ef19fbbda6e853ed0f7b9ba5b18ebf70b880c1a7f1d66bfd935f5d6a1bf447ed37c157be326c29ef2eeb4cbf9b06d9dc21379e67dd3a519791e8d6ecef23e1dc57fd43037b48ebdc4ec6eb055733d50d36c6442d0abba2d2ff3d860b4338b774af8eeb17bd167934b6b2c337da611afc057d76e333e8dc20e2c7aa87a8c58494a7e587caa1aea0270fc56492ce1fea88f7467abcd9e78750ca2b2cf1fea1c39d4ab8c5ebeb84aae1925b75acb4ce5272a1aca8d86e1678af8e363ae15516b508dd6d3dd51b2d0ec6a866e8d8fa729bf777b0a45a63bb71bec363ebfc5ebb395d6cf1ef4cdf3f)))))))))),
(br 178
(br 117
(br 146
(br 119
(pk 7 22 0xceb5be436db597bae7de9c8eb5052ad692be63ce873c9502fdd7c25c78b5afca7ee1727cfbd553d8e8f75ce20acd9b26c0395294a5a66dc4a8f5994af394f949be7d8e7123a9d9a727dc29ce88a2854c375ac4aa7b24965f2e56b354f04b5926375965bae522581)
(br 123
(pk 8 25 0x3efa897059ea2c707e1ff61f79cfb799d8fc3cfecf0c43ea7d97f83faf29d7cd7f514e7f1f82077caceb038eb0633a4d249ba9086e53b797f44e4feff2f8c47fa99c97cfe37a794fada1a2b9e62b0d65badac1dcf2d63ab305930525149af82a2a721ad07674438eea47eb8767dff9fddb4a8460dc12ccc4b5865a50c6c9c4a55f9c99fe78386275ec87c086386e78eb49fce57e0327cbcd253d1fb9d513973eff2ba9eb74d99f75ca2a675d159e2dee3cb8dc51b7fdc373233afba9f8ca7821ba6dfe1190dacbbf3936b597865c6f5a5add44a17294624fa6c5e8265215181c6965c9d5)
(br 115
(pk 7 21 0x299354cb7ad238df483e0d8215f2a41a707e3243e0e5b14e3f9ecb0ae6e0ff2ec740e0dea0347c0904a6a71227b05ecc709397fbce02b5f081a909c91c05e71fdefae56a8fdcfb16ec70fb88cb8af2fa556a7314fae0a84ebbdbeeb59f737029f6a485f7299cd394ef329d6a4d954714a7a3767d6d5)
(pk 9 33 0x3fdd55b44d823ed06b54599da52c831e5c7cfff395a38e93b1fe5435bb69a5aea2ceaab4ca5392dcbd8e0ccd9bf530ecd89276d44f43c7da4e4ce1dd93a81cf7cd7698ff8e5933df874ce1f4f4e562988cf541daabefcf5aa2d4dc22e82dd83a2f4ed3d77c9f690ed55165bf999c1489ebb09c70e8477e55ad535adc2845f8464f8c43b13c24ce0aa64221c7399c8bc6ee12396e9cffb50b6f3508a797188769cf3cd9ccbecb2abf828775a471b9cb856b444204f65ac2865e34d552b520742709971da1e0d8b6ed7a6bf0de695da92eea90ff390f4232e74e2312c96e9c5259a74dbf9a4a7a938adcffe640f3d0e94fab5a69bd8a738ba87dfd36553887d0f2f14850b954ba32d7d7ebb2b9ed6ef7935e645a786cdc70d15f85681eabcc361275312aad9567a2f8387bfa4b39a021249acccd674d90ff82f3b5395bff27ee0bbfe7fa346b5390e786769bb753a99914e398efe530ef2e14e933e99a6a8b2a7af29cfe5353d36d3015f0e8754ccf2b421997b1ecbc674734b1e49cbff844ffb8d671132275a99f3eefe7467e5c8a02477f8bcf677d7))))
(br 151
(br 118
(pk 8 21 0x1ec3d9895b4aff08c261bf250857e7084577b2d95857a647f33da95e21e1125fe5609d5fb9f73b52bbd9d57a4f3164a25649884a68612f95a6492567dc8ef8e664c3c25c64fb869f7557be6b9d0b6f64d23bfc62d34d84d378e94dd5f7c612856f6bb2126b93135cb12bfaaf0afeac6042b157a1e7536e16724c1a2bc9aaedc2174de39ef857c93cf07699b23aaaf2962dec262f0bce876cbfc2f439e0573e12fdd8c2647293fdcfa94c8d9e9b23b84f65e26b1e990ede852e47d4e1034ed90b)
(pk 9 24 0xcfc6b786e9e1f7dcbe7dcebce3d9361f3d83ebb3f188b8f12f8a52d099ff1c43072ca98feb24a710ef2e590b34b97b7de8e5ef7a8bb2b1d8ec926a24dd965ec5c08473d8aca6191d73e87b973178e03008f8a7ee3dcb59c02153d296ecbe59e5cdf174e41f4d5fd558c3aaeff3974d5a652aef8ba010a841d0fff95d364526c8a0e0d132023799622c158eaa0d7f9792467029d098eeecff7f69752b8bc37837a141c1a71fb8977c934aeaa838ba17393f9487ce29b3f06f5f84bfdd9c5d229cd0719f8445c71dac85ded66b63268f2f84d9c44e52d675511617234ae33aa898a6df13d074973e7cacfbcfb9cc8a427b7bcd70b6385789eaae7c148a22c84973db8964997516def02333c4f0ef94e5357dd7e0e9adeda5f0ba0e9279526df64f67dd26a96f45637f23d38c7b23395d08e96c45bca66b98736510ad9169c1d436a0ed93110a9453b3a9e52b366a1d7247026fe0403e7135b23a5b6955599487c76b7978154e33d9fb852a5cfc597f33b5ef2b1dfbeb54f4e6f78ec5e8f7b27))
(br 155
(pk 8 39 0x13f31c2bb0686f2d0cbab6c26027befe3a1f49211b56bcda48d2b62c7e255388bceaab20b6997c12f841a1f09856624187e55248d249d8fe9aabda655fe65f9f9d546a81bde6ed9d41c7e43e729d7c27d2220d6843751bf53adac8715b26be4142c468ecfe3711b717dd55ad2aa272ad382d6734bc0751a01c76570de7b17f922afce25b16d7d80bcec981bf93d97fcc4e373fa906f182b1b3ae5894463ca711479fe7a292db7c13fe9b)
(br 156
(pk 9 39 0x5785b12cd72dd48ab76694912344b64ce21f0695c97090779f24cca878960b135560890ea8bcc94b5f532e54c64e66a5ca7e91fe7648bc12ae79ebc272da3df73f6d9febe84038c57e598ac1a9364f33b3cd056e0aff592220ce426c7e6ada77835cf86f2340dbd12a323e9b531094f25cffc63ab735cc66b00ea63b02ab84eb71f5fb34fc1f00cbc2f9a84ccbf29ef8f1464453f53cae12e7cdc49374d408a6c613cb81f372910a99cc8ed7b36ec22b23f5b65f64ca5356687fe707c099f21598b8856e69cd5fadb3997bf2cb0ffa8539e041a87e56d786d6b23bd9556b05e6eae8c88c8f8553c0db24b84ea61bcd4cf907f39095494040ab3cb81f35aa9499f7956d908b83e17215f8ed6b298c3762bbdc781a49515b99b8c4853f39504dc8c49cce8248b04eec066797806b68f155fe842853f3334a622c4a3c152e64cdc371fb34955b023db35ae41552d7fcd7068c45eb31116d00ea7b49ed9ebf358739539f7b5f8ddfe22c5c9282ea7353d76d276df)
(br 121
(pk 7 27 0xefd894becb18bcfa87d57b2d933929cf33b487e8524760fc1ad5fb16e5d355d813822f5132df6857ed292a6026747e15818904fd9efad5af2fb487d9ef39501f95a9a14b82295a0d69b95a92820fa4fd90812095de63f95b4dcbc14be0dcbf2dcb82eff42538f01a042f3f80a0c7bd81f3f5b)
(br 166
(pk 8 26 0x5305334150adb37c2745d2afd6f46485761db47c4ddb1328370d38a4f653ddadfca0f80ce6d2c75fab866adcca0a4e84779f13ecf8a60ab6d7e2eb8506c597c9acb794df9b7f9c8f3556f96c7ba741ade031d138754cbe3de334a14aefe0f88acfa7753714c15e6c6c73366a7f1d95dc22442557f1dbfccf998a01caecb44f094d4e6b40acc4ce253653c7b84e43e4f82c5eab88bd2215f14eff9e0a5fd4d6a2bf31353a9729e5ad30763cdc298f2f8dda52d5ab85070593857a0f2495225bb2014ca924667d96d84ae0a1f694c56b04bebf118a6aa3d45642b8f85ab58e34aaa537f2163a6c4eb21248c6f7a1a5c7297f5553c4e1d370c595f14647fea291f1230a53ab957d68df9b18efeff532de89e119490bff1e9fb)
(pk 9 29 0x1829192f75658754eb35de38ea9a9daa293f0af0ae098cd7e4549293b4eb23686cb3abb66fbca9a9e78312796ec3a833f0aeb29aa1ed37c8bd544a681189b7533aaf83b6a3a0d3adc5e672d7d5971e794f37cd99676e15ac928271666ddbb6d7aef8ba5f47d3cc8de617849fac99596269d12c7e0aa61f65c15ab5e2ea9c2f470ce9281dcfa6a242fa7415ad51496d5b61863cbe035a5fb1c45bec9acb015ba9ecd1f9142ff356e7b84ad67b4c14e9e8cf9b1c57d565a88a693caa930ebbc48aa7654d353e9323ea038ccd29ea4e2bbe8f0165adcf67314c28a6a7c7049f91c530522ca7cf70a5c7949739a094d19a7225b9cdc20acb115d9958e8253f54d4f65d9f99eaeb63382b5314d548a08fcf7def1dea1de163013199c4a6a7b27088c62999d3515b2d8b068fcead4491f232d7f629974535773e1f47b3ffc53b348d7cb84aeff52f38fc030a0904ddb9f3d995beeacb0117)))))))
(br 102
(br 119
(br 135
(pk 8 25 0x5de46ff574a53985cb612a7c3b0673f6a1dbbe34d06fa2956dfe52143b86574773cc8c2c7224ffd44f1856b5592a2e427a6fae82ea53f56c971b82c08a527ce537aec3fcf41a1eb51166c165754c0a77f102d77cb8165e63353c5f6550753b3cd74194cf89581acbc3eba4b0af994133dde5775e0f714c829f4cc2e65ad9ae3bcd743e6f010a65ff8c18761efe65f54f7635c9f3394a77afa1453cde67e3544e825e786fcb94aa277dac39278a6d33a81d06ab72e2b4de029b121d28894debbadcbe4ac19ae6bfcd8d69b3c17a1eba0b1d5b159e6475107bd3aaf52c505d355ad66b6b77bc4a754f9773ad766c17f7)
(br 159
(br 113
(pk 7 18 0x2ffbc0f53da95a3b832172e0532e0d4a133a620c172e08830a6756bca7be0bef92aa25794f76294ac24c8da7d71457c12560f71745ffd618d864656831b15e1f3bcbe52e6d8b14b54ba2a897d3d05e2ad2b45971155a7621eb8ba826b)
(pk 9 30 0x8a3b27ccfa65f4d9ccd71757772eae92e831093a8a0b3b1c8aaab512b34ad2f39a6da6f7b97397a2599d1f8be973cc5f02c1cb1f98cd8b273f6ec0bd421ea7bc6c4ae5f0c1b3b09cd34bd7654d3eb95da706c4f960a0dbf3411750f2946b59ab493036bf2a2fc1c27a78cfd7699279d36d19767335d8cfd43b54b5a208d8ecb4d554de3863a93d3a1c8c1b4129405e5c3649f5d274debb75cfd3a3e2be2f15ebb66da08e9a1aa98b1dea179d49de667b53de56295ae0d8bece999aeab7d2fa79afa2bd5d1593bae3a99b3e79d04bb5292ceb4e25d363f4960933139ef9ae3615f5dd474b79d608eda9469ce68a3e49e952d74d36b773e8306e089cf3a2eb836ea6769aa8eab4ac4ae99cd556e8313bcd05de4a989ae246997dfe82671d7bc36ebb1d4f4217d198e248ca476c769406b79f8966b88b00ecb189c83c1b3e2a3fa0c55aafa0d64b825f484f7e83dd074d5cf8ced73789e7f117c1e4981eeef2bb8b0f32586ddf44a77c1cb07cef5f5b68b73be0dd8efea5f544ebae03cac01df4771a06ecc3ee5df1635faa2bb7599935a787))
(br 171
(br 75
(pk 7 20 0x397b24396bedad4c98b05f38d3f789d2a0a1ee5315fbf91816c53ca5e4fba9d0cd7f9c7bea5862ff2e0a6190a1fa8be763628f5bb048db6c81ea21b0ee1c3e272ef2b0473ec9aaa573fae4aac885046caf10709558af699c82baeea1381f39af8262d04f3ddbae3e5de690436f7c3b268e3bccb871d750b17675545781e124af5c562751699a7f70774dde8207bd920e77b4bef9b)
(pk 9 23 0xd8143727b9702fe9d972e5c7237f106ef2f110ac86c3dc5b0c5166c521eb9a61f1a66c5b2879b2b47ed78e967ce4b86e9e126469566da899daf1a1879adca9ae4b8d0f4c3ea784e362b56aaf51db2da1b15a8927938373795e22dd8b620e5acce01e55af5561be591f50587f4c1b64ea7ac86fee2d8cf2ae7d4f24dd0cf2a4fb150f0da7c83a6c16d7a382776f2c7e6333cf4f062bae122bc04d33bd6c2b9b097ee3dfbb34c2c1f4759f7887ea2ae54c6804f5bea4b9d71b16e1cd67543f1df0eaa642b0da1d1c87e5c1ad6f5e0cee654370384e72eb73784c5bb21c4e3f4da4ff783b9bdcb95727bfc5fcf9d4b6ab277d37b9769bdeb5a4f13a13cbb795fe270185d361f49ea78578dfdc7c89d77d4be58a8e0b73e1f7bd080d92bde77ade315b2f89cf793205e28ef3698b67e0dd6a7f167c52ab6bba0e311387fab4c9770fb5e07b93bc95876783e87277c6c6718a4f29417427787c377624fbbf796b0f83e5da4e1d9e9f1b68a551950967f3e6bc4e0283b0da6cf5d97c4a93c9df7bd09e4a84a1f93c366bcf31f4f89f42781e4b13ea78e49f8775e5c2503d038ac6b0bd935ef78ac24b652896ac1))
(br 105
(pk 7 25 0x1787027ea7c723eb36192b2784aad69764fa13dcc84be60079a848af5ad76cf2912aab978304da88753c25768e0fd6ccc1f11e1d57a956cb07baccb612270bb99f906c3b875d80e6804479aa94e5d337502ddb3535419efbdeb5b3e6c870d849ff9a7e5ac1e01f0e45a7103d696dcab9f03d0eea26577ce23f29c2a129daf4ad9)
(pk 9 31 0xc6d68be1bb2c8d9e1be2c5fb51d753ef8fc8a2bcfd1bfdc24aa72fa64f85c250815a62ff2e3e2ad657d079ab58cd015f3ef8be842667d5e773e735941beec76946267296682c842331c7eb4fa9ac27b55bd64271b0087bacc0f599b58a53f4d42b5d44c579e7bfa1b2903d77c1eee43a8db4c7e42be0dfc565060dd689ae590da996e6393383c1b75f38271b39aca0de70f73f56ac70b0a17ff591ad56e0f7138fc37a7c39b593ecf0c51fbf103d6a0f75515b16cf1d7dc774e1596cad1b5bb5ebbe3b2299e1bc59d5a7f70ac2d6a578b36a24bc9aad658a76cd058147dcbbde4accd1c31a1b875966d83706aad7ad57c0577c846b1d4cdf7a79f710f2fd75d80bdafee1dfd56a2e8bc0d641b665c1ad4283b529f807dac2f7ea3dd0f3bce2d84cf9230f9ac8ab20a1bd8ed2c9e1de68a504859a82eb5a6b9e6996b3b7eb168e05724f8150f3319f21d15e5e5c87296ec5de9a1d77d556296d656e69fdc7fd79b)))))
(br 135
(pk 8 33 0x417bebaf8b4cce778ab82d3528a5aa6b81b70534ae94a5e28e3aa8d0c7eff3bd092a4dc8c137ad1555b4de2961e7bca52b30ca3278c4aaa51060e878c4053484f254acef4de673a0c70c837715a0d03a6f35f4c8930f3c213a4a0b95db5fd94e0949e5296df133baa133ce2f5188dcb6045e3b7d897cc29cab35fa37558bd37a1ed797cd729c95f621cf698af9f2ba52b5e2f1b8071fa5a72a72dbd8136510859c94bcb96b4d4ce250ed77ee3af141a5b1d049c8c55dc8d6ad799c7b2b1db4c5f8d39f2a9fa4a5b2f95d3f1da1e3141a2214d33fcd565aa94a283d5a673e56577ee9f126412bb4ec68e9b684ab6ea7793449ba9afe6e5c838fd08594a671bc39767166bd7256fa1fcbd55cb8fbea285c53db1afbe9)
(br 143
(pk 9 30 0xf3d161b3d2d188fc767f2f3ce5586f613e0a1e4d953ac39778d1f9237f1d11c5e48c8abb7537388bf6b2b50ebeb16a2677329697c756b178f88ef60de7b5d909e4d5ad49038bd6b42361d89de70b0cfbf8231b2d5ec74850fcb87b0ff047c6c16e7c7eaae2b906cea1b79d2a7f188ac9c3b1287fd036be5ae1d3e3ce2704f0508ba21a2619792e21fd1b53bcdc51c52b1d1d99cc8c363b2bb356e7f339960848c6e549571688c449e69f011a6afd213dd591b09e0c99f13208fa16393e7f18aa8ed8d39e5c4f84f3e3393efd871e7044e5bf1ca335390b05682b33fac51b714be6743a9de7f6a67502f97d3036caf38fc759ec682dfad3eb884adcd393eede4fb9f339d6d6659086f4d50e7410df46d9abe37109d6b4b53b04c84e95a3b9a4fa386e137d896317562c57808d672e67f467eb9cf8ebf42e3133bae2483c514fcda7fe139cb899b)
(br 101
(pk 6 24 0x574bb2eeb5cbda95abe362f394de5f65a41957d9e7d54e56090b4daa882560b554aa5a4d3bd0ee7ce9674817a64fa0d8b51)
(br 151
(pk 8 31 0x26aba577a9cc9657c6c1bbb9ca1c3f62c2c2ffbcce120de2c56e2aec9b8d036855d1d97df61f714215b93e91fcaf1a5298df38ce85769e8fe1b9a9352bd8a5db93cbc5109c5c75f0ce36575d9ce54f7b1a763ffe8fe6bb269bb8f37d87c5eb72b3f3de79e361c3f81b8db2ea871f8583606858ed7732b8a87a2d4c29b975741649a1cad1c6700fbc120795b0ffc7bc17a17dcf610a991624be56bb98f7617e34e63b16c565f69f0e4af9837a416e2da8fb530aebb545f2ba038d7991d6abb8fdfeea87695562f5e04f53953ce6b726a6ae5d27b8a740b36d3)
(br 155
(pk 7 32 0x1b67bcfde532895c55dce2f2859fdf24d3996b2f34cc9e3103cb512674d5ef2ba12366181faf137485f4e74bba7c6baeeb526b8612d21b5b2bbe62ec6e9e2ba26aa1c35d919586d24fb167f2fa6cadfed3)
(br 97
(pk 0 0 0x0)
(br 114
(pk 5 21 0x21414fa6a72ff4394a3a560f74f761aee3b1f89643e35f6d35153)
(br 93
(pk 3 2 0x41c4c151)
(br 177
(pk 4 8 0x15d2719ed50e4fadd063b51)
(br 167
(pk 5 21 0x27cbb1a7243fd8bd4d86bbaa8cba5d4f609471d2b1d8fd8b27d440f)
(pk 9 34 0x65b2b5e35fa5756a0e6743a5441ecc1b5ea2d4c2e1198dd3dc65c5aeeaa7fa083cbebfc23313e926b8e034338493ac5b287536beba20893f09f0c71506ad5163153ea3a56a204c130d08bdfe2535d65e720f32079071a4d0466beaf9d7ece5c9b0e3df5d1fd5dc7634257dd696f5f4fcad0798e31569f6aeab43f079918e1af7c0c47f0e8b20b1a1f8710f7d5bd86315ad4f15e343646421f36d75410350e3ffbff0af415f576fd4a9fc5e8735e7b8fe0aea3f83f5e16bc77fa1f996718d5ad7643dcbe381e52d924f7fa12568b254fc6582240d30cf383fecbe12d27c3c36d35295cb80dbb0afde84c333b9739294626dacdb43cbe7be578f3fd99c2672529b68979661becfb878af1597e0c1fa221d29690f04657b993df694d1ef8463ffe978077f0e56fa07d6b21c3ea12cc39510a6893aa641007e73a9fc4621e4aea118aff4be2e81a4e3f3de6215a942b61df4c6b38fe5e2117bff49ae0fb1a9a158907e1d4cf3846b585d5637b2ae7b1b036ad5d9fd8d24d4d5462009f0ee5c7c5e253dbab8a9f0196ce358b555bb4834acbe07bec8e7339418ec7e098215f512b5ec34a9349f5153f3))))))))))))
(br 97
(br 135
(pk 9 30 0x157496b0b38b07558e8745fa28cb8ad30ed31889f4b6084bd4b5810ea86ba7f23404fccf5acd427c6296d75ec6e22785be4a2f67f1d9461d06b7f2e211c8587797698df1a24d9359b8a5586a945ae790e1863f7209a6825ac357d798eca9de6b8578641e2c7c54a0d1d3bd6b00fa64eb8d20d53a97935e28c4ce7b20f2e4d05877ee2441d386f55adcf6714dbfc7e0a257582241965acd8e93d7abf30f4a1d9ef3ad7f60ea6ade9b297e8fd5d7df5cea3a4d35cef698c495375f58e83acda5560b4d5541d03d7538a5514cd4e35849c5ebbd95d2d6f64fe991fbc51be78156b27c52cd533399c4eb4e7b69a13ab8a529a4ebf7970fea226748480bf5367179c2e9eeb31fad637679efef18a514b059e27d0810d754b2a4b9cd6e3f63bfd366f1538c45fd4f3830a5834597d0280afba8c4e9fa75ae9fee505363f2ba854e41afa6f0e2d7d53637295f554ce0a8759fdc65d75069a90a66c8c2c0b02f27cb91)
(br 171
(br 151
(pk 7 28 0x3ad940e498af215d9a7f7750b3393be6bb3cfbe468722618d9fccfb55506f4816f7a1d7ceaf621c8bee7f2fca9a4bf2d07d0ef7beed313235aabf4252ad78eb2964acea037cc742d64449c1f07d2a0496b4c3f648406068596f0597d57972a8900bf7167505bce52d2aa3a121ffbe3)
(pk 9 43 0x18bc35dcef18aa88c8afea52b4c83ee5039e54f9d79769c10fc3f367527efa2942cb505e78c3679fc095d6d8bafd5ac76367530fca3384af97324a69d5aef044e32e3735d7a5f464e660ef3ea3ac6779d70c255261cdf2aaa6469f063f5633bc4b13a6ca4a5032a3b7d0bb032a6b9dfa64739ee5c620b2080345cbbb6c58af013c7e4ad78dd7d6318bcd1966d82d379d591a7bb1ca519189389662f0cd72face4faa8179e3a3e113e8f56782cbc67096c8e08d91108946eaa0b5a8bcad0615cb472e4fe9bb63734f19ae313f89cd30d0346d061f53aec256a676bec81610766d84bfc5e4db4674c746bf320222d3641d7fa8de21f0b59222bd6a6461f859384e1a75d7aa99de609d7c7f2d2889677834062bc0d0b095f555671944453e059598c6fee1b86b15a070bde5c1aad675c30733ec706aa93e8c9c20f755dcc74275ab17fce3ad144f3f0dfee7e8e908de30ae0c1bd786e5ecf637481afab267de5a4fac89972e0d56bc6f60bb81dd6087d6679dac5eedbee3f2262ce8042c207238bbe87e0b58b37904aceab5aef1a04e0a7d0696b4ad5a60e88fdda6a727ce415e77ca6d91b97636c8361c0d9d65))
(pk 9 33 0x2120f575c9ab95ab3c1f1b06dfb0e1ba6a5a418308a0ebc82245ffb27c3705b20541632b3eefffe018294a674aa1c3ed7a0d9e12c689c7eae0bf6f33a1d05658dff0f8168244c98924def41a885fff21113a956bc83412be5c1b651cba5a1a84b8a2644e0b7bd456dbce029a8fc64c460345998ae7ff5c9f13aca0d4444079f994cf80bee42f3a90658bc46d6d0c4c9cafae2bca1f05a8dd84436088f8ec108a126ff786f8d27c243b06275106ec84d75fffecca955dfc9e7215580ad4368212457d87d9f6b00bd84e7ba717ed641a1eaf93af9ceae406124d55639fc140b4f8c4ae18f33ea873f488ecfec5aa8c69c279a8fd6a4cf1a69a945f2b1334283cf2665f1b1d6d60f10f339681627eb96b02e3e91fdfe2fbca45d70da5b64d2f65e2dcfc0576c5a0c4acb1adc57db1a07b9743ac8bc67ca4aa3f52bce3ab2295cb85b167becf5f86e0f34cbd6b02a7ac602cf05ccc8904ac0152a1ed4276506f8dcb8ebf83700c5b5fee983424ef5dfab8414622bd8b3299d064faaad57d17f482d6456871fa6a7b5dfdcfb3d8578d438e828885df72d40824161db5bb1fd9425c09f8bdfbd79b)))
(br 77
(br 123
(br 106
(br 172
(pk 8 33 0x1a71213ca9708c038e3061b087f51c4782f91cf269b33ea6ed8fdf2b90e2aaa6067e8affcaa03f314a456e171daacbe2f5e7d467d6642bf7f80e0c440d53294179681b575d027faff7999f415ab4ddb55adc2e9b21998235d38a7a52bfc0852d741e00d4cfd71399cd385622b5fb8eb7e711d41089d896cf76c83133efadb239cd6e9ebfcaed6835f538b8a04ab72b516b574e2aebb2d4ccdcb53f53d1cf0d4c6eb7fb)
(br 92
(pk 7 25 0x39703dfa9e79197cef5daa955afea3ba2e7c058def0db3c565f05de9efd30ecf35383136e1e4180da86f861d14e08add735f164aab6b9709abac366d9ae259698d6fa4172e87afac6a9f0ddf65339211cf2e99ff883d5e699b0cc3b541afa5f4942e56d024f91)
(br 202
(pk 7 22 0x568615fa46cb536942e7c5c868a7f6f3816fb032d72603dfc33ea605425fb9a714e6cc8ce43ba75d16e85c4ae88d38a99fc06a52d4dc1734ad4340dfd79ca5109e857e5502c11d574dc372271830fd3597da6cf418efca2e8adaf0346c14fbaac5652d74fd29d6a9c99b2cebae7179e5a04cfe9b3df7e1a9f)
(pk 9 28 0xe5ccdb05ae93e575e6ff7205529a67ee699c59068b56881dded3756da41d4c222b6b9ffd70dd4f3333c529775d3756bce99b0c8496f5c96a99e775ed4bd1bf98a60f2fe9c37be9075da9dd77eda5371df79f4841afb2ebafb814a5bb5a8d376fff382f3314a44bb55ed2a60dddf5a5dd3e4c732fcdcbf7f0df2c0f26b863fb3d76a7968a6859326ba669d295667d4bcb99eff41464a69b1ae1a9f17e038baff4d889562e735bbaecb4194ce5d3e03c2ee7ceff38a553afcef61b4d9f72878171d11c9aedf753a664fab56afb4d4842c977ef312b1662e0d3783dcbb2595d9b1faa519fd35ff2e01ae5c61fd0653d33f935314aab75d47e2699faa579cd3abcebbf6acfd0dd970ac0f1175ef452dabeed290ab4ebcd46dabd12df4bf4d4eda69dee181a9f0e5dfe6a23a7c41b572d2845c674e191cd5e70c8ebfc057d6993efd9995d032fe5294c9f3b6b65dd76954e72fd96991fda1e93))))
(br 134
(pk 9 30 0x4d90e3896f303c4ac31c6a97e88f12babf59ade7175c4d5a30fa9d7f8a2cf4cd1d5a131b207820da927a49a6ca42911a7b85ad4919863682f8aaf2e72fa60d9b85682625104d7e3c53d69ab7a868c8fa9042bfca4a7b53a9bb4cab5d718b4ca64173adea13c1b05dac38e1a1ebf7c487de9ae7782d038a6484f20d5e3101f1b415a83dd1d5bd54e275509bcdc569a98838daf46e31329cd361371554c33b37856427a0706c5dcbafc1a0d988620672ec3cf2fe88a63b6b30d9e178c551b95da70341e8cf5678c4b5eb89652422ba74e2cde07bf4293bd76bceb06ec7f9d5571505d43ed7bde6329921e84f0eda8cbcfbe26bc962931fad12dd09442f2e0fa899556b49bb31776b6b0ebae9e9cd4f4d8c5af7bdc52c5c632c11c53bd4ffad5ad4c02f8a8e82b5b3cbe31098dccf25baf03e9)
(br 155
(pk 7 30 0x32a6c0596c32fb5e83aeacda43e75224fad48d38948a41f44752296a0d6e6fb5e11aeaaafa779b976aea1799d4ac2e8d80f17faa1ef794ad52d4de4f9ded7bcd061b3b34ffbaed313f8cff0b)
(br 176
(pk 8 26 0x961f0b7faa9be99b4a9a9a523ab44f973fd267fec2bf34bffae5faae352afaa0759ad65682636eb8a4282d4503a66ea1a14a7d35c7397cb31ab4098fe70a5062747288576c4731eef482e0dcb0a18111636982cea223e01e7c1fffae8bb76c4426ab29ff40506a7bfd4b88bbaa0796a75fe9501f045630f231b096c62540e719bbccb2243d3defa51ea63954374945868278778dadd0f11e640992b1d8c7da6328961612826837c92f8e0a73f54ea1f73e779960944888f6ac6eb9383ec3158358d6abeb4cc7270ed530e0bb60dddbfceb4e27cd33aff0b99a990426030588814a986fe9ace6ab6585c81c275d37cb58106faea5)
(pk 9 23 0xddd8632d33e0316bc3cb7c5579ae1bc414dddde81e05529932920dd8986fd13af878e1330d1b2955d75da63a4a01f6a442b61c18c325bbc37dfb445607bafd42efab9753afe89de5f85afad22b63209d48aab19efaec560f3acde1be1ab5e797e74a66328f5678a50b697989c51fd37c16036b33d2d9a96b99f9cabd7e29c56794c56eb8abc6eb9c6ab970588b4f3e53a6aebab46e220b1d67d984a4b55a15a6637e70946f33e270894c614b46bae9876a015280376e275635373ce0f20c0f63a0b5e1aa72efaee5c26dc11c94ab46e5f1106d13ad75a64cc1b82c74a958ad2bb503ceb4e510b295d7ab15636a22bdc5062baecf14c94a0d01c63cf8ee5c16829f01e52a9d5d75ccf834ebcba0ea8eb44ebaf631d6786c3781e75299107c75f1fb570655f5d7663a9e91f)))))
(br 135
(pk 9 42 0x7f1afc515ababf1e202cd72e4253246119bc68bce510d56b62c68672f3ea575ec1343e540b15b2877fe05bac16bc12a9671918977812d960809cb929356ae28acc4673704be2a549b7d16a312959bfc6ee28b99d7d4d49a2b05bcc3404dc51db35cbc100e67c564bca9de413112a85c5c8d56f316db4c9dea335f4cafeaea9e4715bd9c5ff5a8ea944984d9515a94a4769ee294c482e2bac0e4ab3ad476a904e2e7934f6968dc217e897df5c301684a2f6ab2956a0bf9834769f0ce84d73fb5e79cd70bf14149a2102fad155a54a5069ec6fa410d75355adcbb3e09de6755eab1b9ec13e629fb3ae18eca65f32b5eb51dd302f1a0df3ca5f2b598b7b4d92df394c7b4f99f30d0ad44fb3f4ccfae98737a3287884e8757ccfe5ccffb13505cba8a6df69bd0f618907562a130e0a32e5cef3d8342c9557457b97214674aaf18ea9b7be542f9d53f1577c61d74cf84bf7d45aef92ce2cccd72bb5621f3334ec5f60d0f4deb51d3bce285de7d54a1d67e331d8d3e14a279f1c5cf0b25797221fb4d5d1350aec12f64d9340bde6575634ce2beb8260b115b90bfc9ad375c6ff7)
(br 115
(br 105
(pk 8 21 0x4c9568eae95d5ad6a5f5394dc53df15f18a36d0e4349b2aaa0b2b47c62f31dd134c94d5da2c3b51607bdbec26d680765bfd363dd746b0529bef974cca7052d75d7e8b72640f516a63eea945a9f9be4532d79b331cfe9809e1b6d32e17151979e3502836f35fa0473cb97a0d555f4ab5781aef691b99aa77f8de5a099c9f2e04d4d9ab76bded0eb4013eb4a556d5756a29e99256ab8a5ecccaed396be744534cd5a698a76b36d109e0f62c53bd2640da212efa930b6bccf6b5bcaaebeca6e5d7d5e8fc38723e7b7154ee5ce5e6672e84032d29d3e016681ee5c9f2129ad397fbcf3ec7ffab5a10d41c0dcf0f9ec1f8727da4fb7787ff2318c532f128b1fadec3697eac5f328b7b4353cbead1b)
(br 93
(pk 8 19 0x5adcbaba377d874d3cbad65282c699f199554ab582cef42a63aff7362bbd726f35ecbd576ac0bbdbec3e3f5a813fd5dfb8e483beed60faac6a15300fee299f9ecb5813f4dcb5f083686a7cbb3c2ccb74284f7d92ea6749a97daf295cb8fdd70ddfb6eb594e5a75c35b349b6a672ebe5af5e1fae93626d97eba1bcccef0fad669953b58707ce7d6bd27de394a39df875bd279de4987e0e0b72e4b73c9f20e3dfd8dc0f4f75f503d50c5a4bebe86a40e04ac75f975a89)
(pk 9 33 0x3e5e6c696ea5714e7a591a9bee954d9ec9b1f6e6a6b789d62a9cf7d707c6c9b3709a6d365ab5209e5ac1ee5ce57d8d4079d53b0d337992d298b5e94dbe9363e2dffeb469534717ec517d53499ecd2360e57d6b25aa69a778adaf66dbcc7493c58a6a7c6c381b75d8dd25f73e9515aa90f3679bdbeefb24eba4ccf2d773cfb94d2d6350f94acf3d988be0ed7d9eadae811345bc3beee29ec8f2d34c97a12f4b85c58729457364f92a3e574a6f30983ddc232e4faf6a8a60f18b3e88a63ef4deb2325bd7348db3caf090a7111fa17e96a5f5158aa75f5e674036399f25c1aa4b59ee9690ea511f48717f49ab51afcbc388b1da56d99f66b9abaa67b678f78b1ed5d28b8c5132a2fb17fee2e9cc25bed4c5667bce03339b109de6b85c1afbafa1cd6ebe3b72e99a97897d0c54d96be8623b86d45396c38e6a53f6c5323f309679cbe2d5dff33caf0b)))
(br 119
(pk 9 34 0x421345c564ce2e5c5799c03c4e861e72f30169f51b809e25a322573efb96ae5c246e19a25a7d409a6ce533677afac5887fccfaac534a8d3c8cc8eba4cc2e2bd9ebe895a63ea2dafeac995d9b10b3e62cc8ed4083e6e754189c9bbbfb907a262eac2512d03af847535680aad62a072ff170c9f06ee5e6c26470125607336d8daeb1a933f329c396a537f99180aba0ba943eb3317fa6da6473343ce30e122979715d87ab14c4ecf2c5aea120fee43d9e57991b3df7d30b049a7f77327bea2c56e283f449f73e53310750bc7cc3eada5f7bd6d8feac0537090decf5d81e05e504a367fc3957fab6eb447b53f412ff8af2f99f41ad75a2ed31e756a4bb43ad47e9aad6715fb4fce3fe660a841b90d6895cba1d6b03d9a5a19c56ad395036149c1b8e5cdc7d1c7e99b341f52e7cec05f31dbf59eb6ccf90935cd295ad76f289d4a0db9703c0394ae7ccf9b68c56a1f6995b0ef3086b416e650f335394bc4149c8703ced4c43f56580f952106c9cbe3f27dccfc9e77bd76f28fc3702d34ce6c755a87c0bced328ca0e05113fca4ca135326da36752d5d49689de49e69f5d78cfcf83e165d87d9eea5655946561c93c8769fbc36a24baec1)
(br 93
(pk 0 0 0x0)
(br 121
(pk 9 32 0x6dea0749e2599c1212664e21ef44e0dea3ac394dd6f6664137129ae0d5ccd125a4b2b4c40f62c2113cced404b0ae0c3ccc4e6bb36c35d4823e3162efa1595e41a2c870bea7455dd783e4ce0949fa1bf6439d4843e2b390174327d45fb3306933968efcc3f0dcb59a647cff427c7cc2bf7ccc5237ae9e77b042ba2c4199d12fa6229ebcf7c3e186be1d4d341676a8707e5a6f11a196a85767da992d427a4f8231268ad45ccd91abaeace574719887ad2b213fe7aaeb99517044318ad7b163b51cf05d7f7fcd17486b4ad530ba45bb62adfc066b5b641fce05fb1fe7a0278155a4b3eccd999f96a4a56a7cb56714f995170483af10556e5d8d43df667adf91fdf6cd7eb3d459d9039065a4cefa23dad8d1d905940f12d86c5c3ca87f176e5d6bfb3972b215b8fd9b3300fc8eca557545c1268914c59bac3d749a47213ab294ade951888f87d730c61e3aec971acfe67c0661e59346868c9076535c4abe896027a7bacc0f533bda652a1267679d0fff7f5c6e82ad017ae87488e96bd8eaca69c5baff7)
(pk 7 27 0x13bfb8a87e5d0f1badb4a8c58b61ad545afafd27c470561ad554788c47e96a7a1312899a179ad55d1f81f440b871da984e24eaf7997ee51830f3a29aa9c4c503d8b5f4aee1a7a4715b97339394ce9e7528fe5314d7d0f391893e3f1bd68a78d0a48ef7d756abea665f26808edf739295af7153deb99a82aebaf9eff)))))))
(br 87
(br 134
(pk 9 28 0x29419d0b068c45f6426c5bccb2d30e2703d4d0f03472e422bc685c1a0a02a7b2ff01f5c61d9d31bbee1fd128ccc3a53d16faa9a55bd964d5f9654fd779cb2853605b97ae8089adf1357e6e299393744593a3128874463e0279a6bceb7a07826921fcf4c22c9a0375c5c26e7b0ea71bdac577492379ca6824987d3677ad60334e182c9b279556b4149e533fc7ee5c84827ab5455d5acbf5232fa4ef618350f07e32ab396ad34179acad6a22f2b98dad1ba679e638c76fbeead1bb4c271fa2aa3133a1fa869058fb4d365931e5d0e26d9b81ace03c5d967541ebaf3876b432f2ef3baa4cb5197aa6905cde29f8841cca75fe0b3992eb71192ce5d082329ea6fc0321b30c57f03806f3a9c2f8e05dae3ca243bfc04749a71215eab5e75ac2e2f9998f1e0d62c0f29bae41c627591b)
(br 62
(br 121
(pk 8 29 0x6c7a087cb5e6907972fcfde763b3e5a9bdf293ca4a5574829f110889f1f1acb83517ff8878f833cea63fd5d8707e3c1b7d09f22abd8d4a927bf94c0457a1e3117b38a6841f678355a42cd29d90353413acb9932b17fa5335d197f99f213de75a90b97116119debe8881b059e740fc390eef0174362d6b4ded78c4870d5160d46b2e3a2735d1eb24dc606f5c1d15ff56b15ef36384ffe975d7c6cd07d1ef5a1b908293f7d01efd4b4e5c7d350354aa675d564281d931180f21f3b3cce065e7599959e83510fad667873ae5e15afea72a0f94c4f045fc1aad8ef3a1c5e4fa6f0e88d6aebc7e9)
(br 108
(pk 8 25 0xa720eba9bd6a870ea9b4c574a63b4dad69532d963cb4fbd6a080f299d7dd6ae17fab6c9fa67c2ef3bee141aa6f24f1f2a87ede23dc1e954dafd9a9a14c9041e4d4644f7a1371fae298cba1c62106b7c572afe90a0775c0f63c796504cac69be9f23f3c3186baf651e4f97d42ab679be2733ea508c63ab25c85060fe34c6424595d9b31a989a87568bf06a6b569d15e0c1342cf75c1888e3c30a948f6523c9ec8a38c42751e650fb3e2c9d55216394d8d13b4d05479f2ca1d3e5389f8735c6edfe5c1ad6b35c9aab0ba6c53246ab486cbae41c78fbcb414a527f189d9e06b7c230b)
(br 56
(pk 8 27 0x25a3b1ead5ac2355ad4cf8df0c9a4b6085215d70226b9742417be41e7d8d043044aebe181e52a9a662bb6488c6e2e18a685be2998d2dc311be93e1cd094a25328dd9e4d41aa4cd6683235fe32e37111465a7960ca6499a999e9f2686e7bf6a1288cabe5c47cd557df472e532b3068dd4609053302207b567c19770da84fe46b524df15e86f01134b428f89bbbc5f71a8a3dcb80a107ecb96b971187c38871660eba9b5ba6b1e1d424d6690e0f292358e0252baec694cbc18d914f0995353bd1e4b49c23052137c456b2693eaa07fdc14ca66aef3e65178464d43c0386f2975d86b7933bf2fd265321f3c65c380de9054a40e52b3d091ecf4f8821a4249cd45140e84aea7d560217c70b)
(br 43
(pk 9 35 0x2fe3d5d4d54e81dc29bd27fe90ab5e6fba0c4e3f0b0df4d6ef7a093499a98a78d28b7c0b225912e8718b39fcb83fd733dde67df41fc58bf669d0871c6f1e4781028dffc53d3568ec968cb90a071bbe3043a4598efa3f26f84a3562f20a8b18ea54b541c7afa443ac78d26906664da094d56df097c6cfe291f5b4574fee164c8d7141a250f9dfb9a51671d571e3b7fadc9a3f4cd8d37fae1cd751ec5bdee11114c934a612c11785e85d77149c22c62ca66fbefb94c849a853a724d0bc30df0d26a530b1bb16e5d4a1109f8211a1ed3464d73bf1b97079e731c1c6e61d5835d712beecf17d50771a646b58a64e6b775d352ba6e1f41d454ead397ff34d4cb37d03ddbe69d51f8bedaf1a61bcc2c3bf2d552a370472d824d2d6e5ca5438c5771fdc7eb4af8af4a57995ec91a0a778dd4e9a95de15690b975b8fd560cb296e793e56a89357094a1f2990287e08a5ef112e1f5e9b8a577814bc427c3c82c9f2e0fa7c884505cbccc8300efdfcb54e427ad4cfe7d0f1b957df4e9a521fffcb96a43f97224a8473fe25ac0e26f3e6f32cb20f73bceb8ba62de0d6a81e325aa0d9632e9bea9ef4b5ffd738aaa9f8f87)
(pk 8 25 0x4222fd72ee28bad7aa99c1141d2d18974235a9572f1e8221ecbbc133bc841f532918ad56f27d2dc670a091fa6314b6f482ca47acb182c0f410d4c3397569105ccc969a6fd87299958d33f5c0b59516346e714896e7e83cf15a44aa87c66be4f068e59c35f0e619d11833381eebadd8d9f1e1a7e58761b3ccf8e7dfaf2a0ead8741c7f2e4782ede6341a118dc90adcceebe3461db8c4fe52250a587734187c5ea623f3d3e1123e1c87e35e7ef19f0eca43ab54e7f5b95fbc63d0f631783f0714caadcfbee4f8fdc2317165a37cc690a1eabdf10f99d06f793f0e9a059378c9a533393846678b)))))
(br 94
(br 121
(pk 7 23 0xae0fad58f1e7be2c9d5356d33b2ce44a3dfa229a5609061d9a0d486b4315343ca52ad495b44870782765e66717b19598c9c27eb83e3762c532717a6f7988b7e93f3314a9a2fbe52955926b58b5c390ea6386d7332f21ebab2598f75d8da65a1f98caf91f5)
(br 115
(pk 8 26 0x2134c01f4d975c2eb57dc4e6982a335d41ca6a74d56b5118d956d5ba0cb49f1f7c363b1a577148462d3ea5bbee70d9f332375d341d05423e4b4ac0242370ba7bac5158bd837d4de87baee2bcd8b1a1baa945ae9618c50f5113bee4d27d9f3aeaeb4d584276a875fb99b56eb80ffa54858ea70deba695303514d0c1348f83c66a6ad67e84d4c87a4d5d30de64d1bb176a5aca60f385de6c2a5016b69c39649b4b8ab5cb45325c7e65b865bd716b69658eba6fedaa6878a7a64980a3cb59bd096b26f587)
(pk 8 34 0x7b84749d8e72ff69945cfbee0b0c7cdc57f9063e46748af15c79334d0948fa35a13a984f04534cd3e5ad5d2980ac5464e53549ed2523779b1c62e2a55d49f6f8d31e499de998c43e532691f0627aa6947b387e8717a278f14a14643ef7b4d5a99ad52788b7dd6294ceb8ae14126e184ea780a66d3395543a5ac337fae1d554121178fdd7059357d29a9499a1da66f9053e3779bab0ccf8d30d0ed2c7211a44c8cbce1c3a4ac334a8ef9a4aecb784621dc721e08827655565e95bc282312b20b4a960c82adc6893f1bd72b51e0f01e31e8d7496c7bae4e384ad5a2bda6ff75d8d4db2654b50f0db210fb36c1ee078ebae4db5f9c526dcde43e1a556a2bc76c71889e3cd30b49eb78cae11fa9d3e674d9358d4cdd4a78b)))
(br 54
(br 182
(pk 7 17 0x14d0a6aa7178df8251079d442568f6197dd32c582c887fa3330bf53427163f9709ccf8feb8beca92b050f1b2d67575f49de820d49a1b5143d5dc68f117985d9301ea6762d86d79de12c121f8dcf9a19a63c9f51cf28e188935a6837bca24ad791eef1952b04a7575a78cd2376407a9cbfe5c2febaba5744e99bae8f42412532d5)
(pk 9 23 0x2ee5351323c16a501fa63105604bfe5cb4375c318d87373859cbfd2007e5c0f713480e0e13a0ec69af8b13382ea36233d743c45459e52845c252b3d3372ebd1592945ae01beb5e51670bc6c674f97a3137d9e6735f49f7695f4ce6e11637dc4b547ef5cb39e42e77c9a078dd55f73bc36bebcf07522d52d26f3e3f5a70e67df779f260d4ca11830e5e0f0ec38f0dd65e71139ad01ea422529359b66b8c68a1e64d7a1618a7c11c331a0cf515ab4a407f095d331f9de6b95d75a2310ad33820415c790e4436d2d465c252110b27dd4948299a549f43d2d18949ae4d591b49844a64470e822b5fa660422999295c4ba983543c360da110e446fccca61be369ff3378a3cb0f07046ba9986caee2c791e225e1788d390e25046662bdc24d4106a79f189a16715affa43a7cfdd211528a5371385e8f1b0110a3c6f86e22147b5e6737d8cc7faae93ed2cd32937ee06ee3fa0d5af5a98eba06a715694f484b9a69ef111e5787635290f3334a13391e9fab6b))
(br 86
(br 114
(pk 8 24 0xcf999cbb9f390529a5a5741b4d04c32735c99d13aab266a3be5ab0dbf9ea717b1dd714c90ad55aff3ca83a9b1a679126a4f28efbe28364aeb972b34ca3dfaab1589def5970a7c138dbfb84ec3797a97ac35684e4556499949afbb1a2b75c59f108e1afa12e191d5141cb75c378b59141fd093d32fe5af84b5935333cbf14db3e2b23f70919228f5141a7326227c59e7f4cdd705b561a5a3f2d674e1a252b4e8cc24f0da6529477d5b4b68cfc6a0d1e2122171f29df13fbaee12b0db87)
(pk 9 31 0xaed519d334f974d456675ea8b07f3daf0db0dbe31e0ddf4f7e343acf6f9cba94eaa96b0f70db7bd7d0da6aad53994569994c7e1f635c337c38c50f19c19fe249c12d72dcbc392a3e0229c310b978f0098a1e2f69910748afa4e1193c9a08b7d3e09e3fee06d1ae5d7ecb06f26d326aac7e4993e6fa1e312963b9f7dc4f2d2bbd4968cee11f90888460b3c77ca43bf55d18efe5e5ea9a3c746c8f1b613c3c67078533eec7b5957cb9386c93ea15a3f4c07e0c39359e87a6df76988a3f4c8a664c6da1d069ca70b836e3c9f43dd5a65be08cd5b53ddde2abcce027be20fcb4c9c38fbc799cd3230f04ffb9b64dc3a22d6bf8f0b572e6bc3669d4a895c3221867484ca1f8fa735c9a47938879681e52b3d2793519be94f8e23ce934af04d0fad0d3833aa630e5417230422874f91927ca59ef89fc5789c1aa1ea231639589b68709a4f268afaec69fe311d11138dd9))
(br 190
(pk 3 3 0x2fac68267)
(br 70
(br 114
(pk 7 18 0x18c749d65e6cf2c98fa4fd59a2f373e52b1beed73ac64c5a6a091929ed6c9af8cc938738a2e593868a3242c59a735b35ac84f7572e72598b84c13c9c38849c42a541cb26a6ba9dcbb1dd66614b05de1361d058e657788e92652528acef7513b4a337d)
(br 108
(pk 8 24 0x3ea23179d578ff474a429e3422bd74ca528a7d7678b59baf562bcd9ebe80c14cf1f5aa5465e3c29e3c68a521f190b7c1af658c7d8d37d932332bcb82b47abfc452ac8b8372947c47a547c759a43cbaf5937c4e5fae631705d3bebe9f1531b0a5755accafd708ddc536ae9c29be5d051e4e1b83e53cb40c9df09b261b9857d0ba348747994b59384ea5af679bf541d1b51138e31ebeaab1655e7caa84d7b16f3410baab8ab569a5547195d1795508f9db21b591edfc7)
(pk 9 29 0x2f4e7d579fe28ef8f98be2f54a95ab5fdd5d2565b8c5ecf7bcca834cc511b8f8d8469c6b83525488a3bf4447ca3eff1d4de6515ed37bd6295b73d1969973ec58ae3c15e9cf734fcc373cea5be88456fb935e6be8ddbeb2111d2f4bc3707cee35cf98d2b3ad107d34e7d6b37d3dc1ee9b277d455d1dd31a693f32f73c4a87c8df4ab5af79940dfd60cbeccc1bbde3e6b8d97d15a32abd9ef89063e951d8d70a057e81e442b1132dafd4b5998d28ff2e2af950fb926f04d26eb563c034788fbd8326d9a60f4a9ca9cd30f715efa41a989a8d64dcb8beab8f991b5ec89ae10dc6d9e1f386ccb61c4d211cf8fb3d062b46449a9d7a441fa25ae98372d29e95466c8e7cddafbe81f7edb8d361c9ef8f042d54d56fb8de898ed6c985efb9bc5cbcdafab329088bdef0db994658b5f6ba3efd5ef11179963dcfa0ac938a26ec994dcbb8aa74640f62cc482ef)))
(pk 8 32 0x43843a14b5646e27e5d542e5255c7f290ed749eabc61c39093f191fd8e3f634a530d482e1e2bad295c389cca99bae9e8dd35e5d7e5152a3c0f30d09d7526fd58579659438d83607b0d2606c7c8c9141288591e5783f544b47e540f658178e4990ee163506c967afa64c77093e82eae7d557a36c43910d9becb632963e2c0b4399dd421ff63a6d64a52d2b62c7fc3f8421876340f65c650487aa4143d26638dbe28458efa02c362207826840b06e1c6f19e5c0bea6765926c751f8957665961dac576a807cd9159fbbce03d5d32a6a5286d8d552f))))))))
(br 72
(br 105
(br 143
(pk 8 23 0x3e05c3f2efebe9096a9eeb3c332884b5b5891ca90a44989d56a878f2888ef3a9b0c13967111e667fdd5cba6d7e72313a2109225acffb309646135301b973bce5fcdd509ff5661c79663e725a91d5a135f425fc12627f9fc3ebe812cdecb500f9ba8ba81d93515ae1c6c873188eb363cd54ca5d5f67b39710d11f04ed6e107dc8ca621fc1406d29c48e230a6d684f6269c9510e1e987b1b0931b270e224d397eabeb9f0fad6fb37)
(br 135
(pk 8 29 0x342472e245b897b7982593290266b1bbcab1ea515b0c0902e5d27a3283995458ebcdef6bc1aaab6c7bc62b3beba4a8beca8953b0c56aa440d4f82c52825aa3cd4a4bc98ac8f0a12e881b6679df4b3226474e6461632c9556a740eea0d01b598cdc9f8726bce7b1e2a766b4a0372e6575598cba3265f997b55039de3f1272f0e4394b1e196a51255ea77a1ccbb353911d6bafdab1fb55cb935f2cd15a3d0ec7fe4a94c9a3a81dcbafd49d70c3a5da6a0749ee5c2d080db582d064d72e32908904e4f75fb)
(br 123
(pk 9 26 0x36563166b552f5e65d3ef8963b569fe0cf32215de60d874db04672e11f3fd06f53cdaf21b50088acdfa81c1b0695e19a62b18896bb2b949fefa1595b658c5d00d763657488e797397715f41e4aafa1f3d8570e226dab1519799afe5c3febde61f25a7c61f2ff612a87052bbce26cb3bfce47189de8c8a30f969a93ee5c4456f363e4d86439df5452ad666282afd8ecb43fa08fecb3694b5e58071ac31fb329fa311b23ad401d4ae22938add7e5771d6b619fb03853fa841339cb07f9f3f72655296ccba2d7d4f7c3acc0c08dcbe1beca19e71d95d36b783566c77f94915a533e4ad907ebaada4227eb5f60f31c5755c3ec7d334c6b255520cc5d6faa657487e5c5672eb5b2be88e9f7508f2a0f11dde6da75397b5aa2fcd62989abab542c70b391899cbdab2672e9f63ab80b6d1e5eadecb596b53fb3193e0d31a7)
(br 115
(pk 9 26 0x6e55af424f9de56a69e65d69bce05dae9acd7846fe0c57e84d9166574c99a68627f9f08fafe286baa66a89afb593425ecaeb975aceaf6ad0584aabf484425d10a3db657545862b5571f0b6add9a1b0a09612dd7f6d2baa87f34af03f2a1b03508fe1452f3e81d3527ce7c6b7b07ffc37571fd34fcb535ecdaabe8b5951f07d479732c151c3f5581c4ae6d97ec39c53f40637f280d7cafe438db01ef626da11e69f72ea4c6e2c7203dfd9b5a21d7d7f097c8349fb25931a734a0070ebb9b360196b8716b373ced59afd15e5746ea52ae99c59bea47b8d93be0da1c9612d3e44cd5bce21b6668d9ec840f1da1dac7e9b1b937ec422582c1b6b5210d6182bad70d09fc0f09a7b94ad30629de5f47e0b61ad6240a7157d42710d01a879f14a0780d9aa7799b69c4bd57638f89b44e8f28a55709b4cef9c1dc3464449f18e2c1f18d2da9a1b69bea1372301efd268354ae5d7e3af947d3540f545287cf30ff2e26d869e636d36c5a6a2238b9762c0f53a32286c9ad677ba87cb5abd375455716db0e618c39ebf5b2ef3b58a79740e3f555bc6207fd83e42ad1b53)
(pk 9 28 0xc35f58d40e7bcbd1f5f5fa7f0d32bdf640f1643e1a5612c07516a67bc574e299f9a6db41bab3bc0db1aa6aeb4c9b63f62c53a75112e1dd4128d857d97bcef75120341ee7c4b1baba3f36d715af5107b83553b4c24ef7555da8360d1de8771471b5e469ee09d33cfaf0accb8c5038ffec15fda5453293c5d53a075a87dd47ea21b55f995d216184bf5e69ee81d278fdcba885aa9d4294a7c51fbe55d732b338a5aa0df293c95d44ca8846cab751f20fde5f52baf1c513fe5ec1c56597785749654ef8707e6ebb5aab6a4f5383eab2918a4f5a92b4ce2e181e4b2884a8b0f9de732cb8715cd88725859073a1c39d49be668a320906aef20f4585292a6b5b45ac3ebc428702f18356bf7de212983c374d58e250981ea910241af8ab6b8aab8d61afafd03daf698dc5d75511fa683e0870c25d56a2e8d8c5cb82c0f5f83ea573e0dc3b4c9aaa093ff9b8aa602f1aab4f4d3c3188b5a98c4a50d09b2f91bab8570d79acd0655e354ebeab6bcee2b1aa882cf64d06c969f)))))
(br 109
(br 123
(pk 8 25 0x79bedcba0ccad7aac7d35395f93e529d4950e6b8870346fc3a98ec5ef7b8a299fd41a075ab9727c9621dbe973a97443feba913ec062abb7a229ee2bcd779a6ff465ea95d0a575aa7b7bef4d75aacbcc5efe79aabf47f7135caa423ec9b1c239cd4c03bed563b7ded606a93970faedc9d4af3f48847aa22521f1d17d74aea7e9c19562f2e9ee9f6335d076bdc501658ca1a3ab35ead5353cd4a62550a6aee9f5207390ff2e8309b6ebfb0f10fa7b50e275081da6daaaba754843d355a9dbf2f04a85d489065af532e34eaad4a577f735e65294d5cbd6d0e5efcecb459e5d0765aace5351787d337c5f731c3187074ccbf3fba9ef8955db1c762bc03a67fab741ad4340675fb3aebc973a6b9fa62f33cd3e871b)
(pk 9 34 0x10e16f381f29e1d8652b5daf30c7df2719956b5d0c4c52f74c9bd54c717a87daf1bbdf2abda54778c3cf91a66f7a55e652ae94aa6fe38a0b53054ab0c77366996ea69b66bed761b67e5526b3586a7568cba978a54fe7be3a61e46f7958250e5ee102475b147ee7d6b8d36a658b5d7bcf679a954e952bcc74fbee49e21c3255f7619a75d73e245a9db330cad4ed7bccaad72d6aea6a7225bcd27aec5793ffa29484054ed7bcc9f5512d5d1d1f0846e3b27de7fae66bca64fb99735ef7c5edac3bde442947453c3220b5e8ba23d3844778a4dfbd579ef847ccf64d089593e7f252b42f5315b0e5a3a859fcea2594fb8e994c42114eba258caa1de194a63fd2babb7f2afdc83b5c4a633f2d4fd2f574a56bc890f73d4136655e4b048fea514c34c4ea5609e5caa230e1d4768e13646538c469cc74f8d726993fd2949e127da0f8e2b0b1fcddbe1e7577a94ce5355adbebf1d93e3753a5a870f8e8742daf0895b9756beef3830883e4a6b835cb95d3114d4afb8bd56fb26b5e69c19fb2d19731d5e113756a9cf7cfe637d95e6995996c811ae9aefb393dda87d33269942bfd708af1b))
(br 104
(br 123
(pk 8 24 0x2fa7e89affab687c050383436c6d6b107fd15ebea0f1cad8b1d8ffbeb5e41f1dcbbec878683e57a07b24d6a8cb2d2aad60efcdef887d7d8703de6a2dd720f5ed1df63506a58bef5bcfbc71880e98ca164381e83221881ffd2d737c3c87851234dfe732dc97bc77cfd2ce4cf1987223e5cbb19753ad642e5ed4720ddac843e7ed39fbcb90eca3fff7ecb5daac5712d4bf42c772e7ec1b16166984bc8c83637bcc7933fd932937ccc53fb72ecef97e20ea6c7b58636a12d6b725ae660dbe8a6c9b976380a9cfe726397cd41b08d6b5f50769a541bd4d311197aa08d352666265e3aaf1947cfd5739969d)
(pk 9 37 0x18c1d56e366d95dcba985be287aba527f4db2c4622d355fafa72a2d3d49e6fa07c68941a950afc5eae11faa9d66637dc5c588faf1b8bda6317bc7166c1314ebcc9ae991fbeef2aef4c53c6870cd9be2b4d351bb7c9b23f5daf1d44be2a1e52ab75c2c03f4dd7637ea1c166fdb8a6aafb9566fde4d87403b2c5eab0fe9b5f5d0a6744a14f4d27ba18bd8def66dd740f14c9a657a1c65daf798dc3eabb269aed5d7bd3355aab187daf1975a989118ee16bf1b97754d43e257bda687968eadf4d8fc1aae8c5ef69872e16699d34d445e734ca12d7f6a6311974d9beea74d3fb8444b16ab062f49aad6755ae5d552b8c7fea2aad78cba37cc46e02d2dc63106fea0c426fbae34f383c4a2f15ed34d134444737d5d7bfab1ab56995874b51f068a7af1b9edf712bcc3b8b057e7fb2d5346c70b1a565912dfa75f74db4d06aa314b4df65))
(br 84
(pk 2 1 0x1edf7)
(br 192
(pk 5 21 0x7c9a535fe98987de709708ac578dc686aead6f4fe9b393d9cbbecf6df3df0db3af2afba07)
(br 113
(pk 7 27 0x2ba4453d33bcb5e5834be92b973f82d2a9a9aeb50fa9d76a63726bf756bae6464db72f8d1b6917d9d02ef4299d6517d537ddd71b9fd3629e31132b1a565ac1e32c9665afafd637bd6671096d714a1af30366a03f973a12ffcad1175d2a6be6d9fff681cff08bedcb87c4aeba5736ef42567aa6bd5715cd7068ed7abe8a65f74e4d56b4190b973f86da9c04a575d2afdab8f)
(br 115
(pk 9 41 0x4df540103c6ee2b347e4d7dffd5a2112a7ea0afaa0dfaba6121b62bfad5e58a65c9bcdfbe8d3874aa6a3f5f4a53926baf3693cf7c7da0e73e64baf5c53bdaf74331b4e226b8fc7e9d323ea32e286c9a1dcbb1ad7a073f7ed4f547539d343d93079f624eb3609b55d4ef0191a32ea628a1a1e841fe5daf084274c1e43b7dc552883e9934250f716faa637c0903ec55f4df1fe989af7d4e3734f26e290eeb376a37c717aa9bf85eb16f3aad7a328789bd44dfb9fae33715c22bcbd0d4d720f7d3bf4cd31f397ad20e74f7cfec6809584709b16ea12c9afa81df72b9cb94c0f016346e6fb347ebec3e99ded7d749a9fb55cb9cb83cb166f3fa9d7d34e6d2a43b5cef2ab1fa9a6c6abeb9f56d12c05f63e751b607ec535d8ea75f6d457c79a64aa693626eadac8d697a8af336fcae9db8a02013f70a3d8e93dcbbdb2343bca67c195747ec6ad40f536bd367f538dd5a01da55ad56b79c9be7b017dbeee143d2a93c3ebeba8efe28ac3455a3ad4ef6bd7d069ae5adcd6e3f3dcb49f0b556a1e9b53e2a3cdf213d03b16fd20fd4472b26e6f1fa5a16113168fbea6f3bc1a531b)
(pk 8 29 0xcdb64c195acae1f7da7a4d6666b9fcfd96b977f8f81e955f86bb2a94fd6f12c5abcf33b394180f59aafd32c5c58f3cb23404b5928d659cacd46dae2df4e8e53581ce2d593699834837ee9baf7a26a255e82f8ab5179de011f23dc4fd2b26f2e91f4e20c56132943f07b326c1e81c38c1c6b83fa9d4dc9aebd5d2235f7d3f7cc6e9ee11bf03c056b4ab1a3607c8a7c02d4cada67e3ecf303141abd2f7cdd503bae1fd3fd1c75e6b96eb5bae0f5697a9abccac03dcc87d07a76284a9abaeb3207d3c588c78971db501a5699d38c59d7f7bc6f561d8e4d09))))))))
(br 123
(br 138
(pk 8 26 0x1ed7afffb878e4b0981604f01a32469c491805e79d04662e292afa05865c7a29f3cabb5ac08dc0b0ed10d397ea59ada51d31a6bd7983168c1ce5cac3974fba98b3d7a639d75c56ff5ab16be8d82bd5d53bf45e35ba1b4c0436ebaaeca88359c12d9406e28ddfaeab50aee99ff699c5b15d5460e0327797036f5570e1dbab3d454a1b8d85fc14bb52b24cdc9edffcb9a557010685c0253528a5032d78e5bbfd8e3b3f828e3e736d511654c9c6e021755fec1)
(br 145
(pk 8 22 0x72ebeaba570e26c6a25847ab4a9b93e6751179d4083786750b19f411749f3139706c0357397259b894fe4b8ce876b86b1723484ea17fdff0bce5cdc2f5284a848816212f18806089d564195234b3af510d0cb888c2fba1eb5057ebcc8d1d6ba5e2eb4d04ece5c52beed26e08c3b391a82bed50bc5b65627556182eba7f72f8e3f5fe13e5ce5c9d666b9fa1a310cbd509dfb8e43fce43ad77d53)
(br 124
(pk 7 21 0x1c5633bd2a47a74cd8b5686defcf1cb911fb8eb3390b8d622621288d3d12cffa323f85964ac59c705bfc34beb38bd53f2e03d9e7b29c34cb8f19803a345718b89b6afa0686eac2b17751cbca9182110eda262bd3a6c76d840f7f89533e5e1c03c42e5dc71ab162597d130968d439de2864386d5)
(br 75
(pk 8 25 0x41014ea11db1d3d4cc62a714910c4257141df62763a995a42731da6c6222ff4f4af9e2b4a6be8da6fa9c8840333ab071d28ec386c441187e1854c80e033714ff813a742539ffa986162adc9894e184d68394fab7fe902ce426224ec7e5cd2e7daf2282dfc36377f904b6ffcacb2ce73cb806a62bccc03c73fc8828a736fbdbc62f972c53a65798a199da6b33166e21870bafa9baa7f863d519394397954032f0ec282ce42b9589bcc2f67a0910de9e2ba9a94ab3fe096f3b2b40cb5979fcfffb96f7256f3ec7012b4c405e279dbfd5a9b3fc28bc04067f39639d0799ec333e9c145eff29afaf3319394eb7f14e5f4cc3672de17c73de677b2ed8e04bb7bcce37d7)
(br 96
(pk 9 33 0x2981323faa7a2d79efaea32062e315877497bfe7ead78e63a3479dc4a556ad6fbbfc5e37079466611ebc1c8452de9bb4846f3a9c5ec1ff4376b98fae5bd1a72172d78e424db23078a30732d5e32a0c64a2c70bb4909b689919312d6171784672343778b9955e31694a997aa2f5a60e3600d445ed24756d235a5370dc6f20bf850e9dd72103c00cded639528c4842379ea907465a44c78cc09e63210affdf31ec17375acb583cd2813cd7a358eeb90e198c171b90aad3367d13ca4e6195987fe1a1b3be41e55ef20e7ee3989070c514f441e7174987e68cc3c221198f6bbe8eda5eab5fa6ed84e474236cb8e36b872090e838d545d7020b227827ed915f426255c556135f56bb6d9ec779b36dfe2b3fd046cd7ab8af059280622bca0cdbc561b79a6c16cf2b6c3bfcd846143ecb9b0bf807a471f88074e11c47a509c6f107d2ab68dc37e188712aa80ee4d2450780613423f9cc84617b63f2e714a25589ee5ca77a07b4a17c1ccad78746d4e2b79811dee19c5ff55e2546487907bd87227b4ac761e910ea211c3daf5519732b3d57897acb82f56f9d477c19783c10314268782dfe3b48c07a8e98dca2c74112a32c36943846aa2e691c58e89eabfcede2309e2641d2fc429c131fb)
(pk 8 29 0x15789eeca95828388c9d32e1de97bdaf53de653cd7692b197fc3b7fc3c53c6f1639f8887ae1d5134c1caf28e311b64fbd32ba82b2625391139fa034d9fd57bf5a6033bc45f173e1bd62a3253215be0b38af0a447866f11566ee442e253c1c7597878237131104d62b62d5a87a32d7882a74d994eaca894dd755b19883595df76fff04d0e910eca732a3e637396bd8b20c643b0f04d1943cc4457a65c3109e088a97975f413beda7973912c4ab2d30680858b2cee5c53b710ddaadb2e0b050176cfe17c7))))))
(br 105
(br 143
(pk 7 30 0xfe4ed288c7890f2ebd5d94c622b67b184fd41a29e182314f977103652febb1e2eaf3accf643c2d314c27e5d76441fbfdf4473f91a3a4201ccf86f6984e267112d6602c706afaf38583f2d7977f8718dfca6a23a630c562c56bb49e9699c4f4e015fc6c5c06c2e8d186b7fc53afaa696dacf3808ffcb9eca60b720ec159e45017da1c2e8e6e0de379b)
(br 115
(pk 8 22 0xde5288832e231572ba417cb9de1fe9d5c93cfe3652f18c9b685c29c46d2f2e87fb24fb15547d854a9f81a06a0a6ec77d8e73c56853aff1de361bbec1a0f1ce1857cd798dc7fa768efac52b6af2e9bb52fa5505b9706dade87337a218cca8c445a6f330f1a98d40919396da5a9ccd3a6c159a3f035a263988afaa08b8823e5d8e572da21db68df51cb49ec85fab5b970ddefab48efb10caaf53586e5c168753b9fb531a8e5bc4dfa52a8b30d0eb5f33f54fd3288348725b0c6db6f464a216a7e284b4d8cbd5397311c5e556b4bccc32861336dea7ea8ab56b2941a9b1dbd5f43aad7d8da98bef998f6a4f7469cfb89de7942c7131464cfe299e579cbf5269fba69f)
(pk 9 29 0x2100e67c8d6392df3836b581e1a837543e46af6a650365427968c5f2ff5f483c714ed661f2e0b2b3d84e6384e56af644aa9bab9932bde27a2076f41ac3254c2c593eea078364ea6159fafaa35d1fc08becab0eac1dc76da3714c1582ce8fd56ea07abbe46e474aaed469c139958b39783537515c6d2be606e54db45d54236b461799c403aadfec75982e0a6e755da94ad421b817f6a81b8da3b34858edb56b06f6a7e11c2939e6255a9d428f7dae19cb9e7fab58fc073ad573212d6ac8161d7d06ecd4c87215955be46e2509dcd38363ff3f970de955141c2e515ef533ef3ac81bb58721c1bd9c08f1997b7d210bee3572eb5a7cce0af318809ee115a8ba9560f8e757eb0ceb7d43929cb94aef3de175d22635340e8db97c3418fccea706ed6275569bcfec6da1b7ea320b715f6ea4d1f85d567be5983555179afa3713e9)))
(br 93
(pk 8 32 0x15ccabac5afa0795d45baeff5ab1acf14c7ec715b8b1a83d3dcb5cd80bed6629da85c4d1326dfa0d407fc110bad77a999b96b06a1349ef94d9ae03e6f43d46af1887e2275c70172e34309a4f15a0e3143d47cc1fc3a88c496438c678f7d3ed8e160b9cba68fdcfa7baaf3df5a9334d9b9c9cb83c0bbe8c73f190eef1e5372faa6d32bb7d85d5d0dded8d32bdec5ebc3743ababe81ecf634bcfb8fd3611aea54fd2f7d934ae72f3329a8b43a8e198cc744cefa8b79b5e7be2b30f36c9a5735d57d92c9673d9c0feae3593191338440f79933257cf2e03cac2bc2c57c6b164ce1d3e3973f54c2e7b295d46e2380fb2b7b78eb07b582d363ce0fbee332a545ecfd283)
(br 159
(pk 9 39 0x87a7a3c56fe5c7eaa76ed639332f3827635e6727f1d8fc45c54a514f8e5f0cc43a5ebb397c5994517f8c4a517bf47e8762ccab5b88d84708f7b07f398d4bc62d9772e4fe3acf2e07b4a3b6398fcead5ac574259eb8e3af1794a3f55239cd6e03d341d07c389bd4ebfa953195965ef94fef29d958b3198fcbbde0afac1c35dad2a6506938c7138a6565ef26a54ca3b2bdcbd10af0f0af3b551fba9960cc6d7a89ae2598b5a877d6b3178d13be2eb8de9109cbd11886187a32b52d7cebb2a96d27c3665179ef8708e2de626592957aa2691b33b0c9f32baf2d09d33253ae632763591b16f7995062f61e2b1b4ccc70e1333ad7f62b84b096ae4d5e9d30f1c563f754cc3999d100c4b2d6cf933c711c61280ccf9efbcccac7595106938d2875744f8d06998ec5e137bc7e657531f5fec2c3589c9ac6c6a3155695accf7d)
(pk 8 39 0x8a0e955f5af72efb55bee3717ac53dbcc238d20d9e75f0d7d53c76ae8fc8ac504b0bcf7bcd72bbf6b58bd060789e6cf6f302cacc3fb98f5e0db502d3e6333e6dfa837bdf6fb8bdc5aa6375d342512dcbd9186fb17be22527ed4c4ce2ba3758ac58fed56b715ef634562f7ea0d9efbe933c3ee4d70a6c2f0da49cce877fa0d549f653ee06b29d71b3c10b994a889dfbe2c65117cbf58b870ad8dfa46be5578962562efa30cad8fae671b1a646e884e5a9d1fbcda50e4f96bc663eae295dc699caec1a8d38b35d13cb4fb384635d12834ce06fae3319d5b6e293465b2f962d5457a8837f74b4161591ad0dd6b4b4cf1ef18349f55438bd6b1ba5a277ecd99cf3a2514333)))))))))))
(br 166
(br 135
(br 118
(br 134
(pk 8 30 0x4139cc4ef3a41653d8156eb641a7a6c37ff3c9d5752a7395dcd53dfe7f4d8129e21819ba774de87bae24ca4943f71b7446f94d8861e9ce6ba8f4a1d32a8dd712a7b9ae561889382ae9bc50380d57a812776160b196d4fa21cf989b9ed36ea73a88661cea5695b685293545aba4980c36c3d3c82903ac5ea0f4960a8d8ce7f89047b5754e1bd7601dfe25894e752c9e4273e838e1af8d2a128dd6d476b5e8998edf15b73bed364625828e935d4827b99669ed9c635b0b)
(pk 8 22 0x3114bd5ba9bceadd7907609286279c683d0b374ac8244e71e67562b8a93ca56e9364874c7d49b443a1bccccefba9356c9af3e577ae0071de084d8ef3514cc62b565098a41adaf7ba8c267668937799a824483cc9a6054d15bf198d64101c775a9def32d904883d30fc466c99bc9b1dcc77feb9769b4d5458c71a2d927b760e39518ec53394c677fc114b182cfd53329deebcf44181c2878d51bace430e914166c82c77a10cdc054f7fca6452909477998cfe3209baee6a14ed62263cd68a10280a91b8b6915cf8faed91cf7d6dbac1148dc5665c6a6cc733da98dfc294fe37f3a78499b85416ea739cda6c719f74ee7cd75ecaa4d15b8a75cef2524cc75b7f924eeb5aba0b2d777632958da3))
(br 167
(br 134
(pk 8 23 0x1fceaf57e21effd4135b5af1cbb7b3bc8229dd42215ad6abdff2896b824a0552875fe426e3fc4ff55d1447e8c5141c71bbfc3af241422575575fb54830e0502d2aabc50ed13c98efe0ee3fc819ccc7f3b0eff13f486327b349193b043a3bcde01fe29da30f3f56a7b512187c6671145b526e853fa1ceb445d6997bcf663ccdfaae94a3751958a2dd5746e26bf2d429dbc70eff9ba6251c62905bb99c132b0e8dc4a3ead60afd1ce8aec8755c8c2376cca2be28cafe7f9458e31174ef73a798ef63771cee714cac7109e4e817a894ce0fc3c18f)
(br 120
(pk 7 18 0x511f076d75de78dce40700767c928b3b48d2b5e1cfe0fe7d8a7799cfe4b82a482c4231731c61c5b05a1d943b5d829ce35066b0d6f6575af479cc458ccf06aa516dce23959af673d96aca24ccf0f5422674f44a6502f3cbbb1c79fe762d9cc76a7997f48a77)
(br 169
(pk 6 17 0x2fd610a427f1ac1671631cb3afc2ba817f7c1ee30913dfe8bb6389325de34677335c43c16bd6ae2b1ac55e8fe6e453b954873423b9a788f653db4d28575631dc4ca9ecdc7)
(pk 9 30 0x3fc25bfb90de21832035f8ed071108b9801daee20d77e0341c442338dad9a63abaf36799f5bce6c58c43d31fe814edc53758ca543ad6c587acf0eff5ae63e34f25ac87fd227e8e9e4ca6b3f5c4fdd84fd20f1c2d7e7f4521c35e1f19b98cff22471d82d1e7f1fefce60c8dc9e8dd14ee07c7289e431ce4e1d24a5ba09e38c6a53fdbc71391e98e521194a710c88add374d4690b7e24ffea98ea78ed2a52b579b8ac5aee3bbde5b2fb3cc6fe6367d04f28f0f40629b58dd7e73331955dbb22797ffe2af6d7ee249cd018c704587fd48cfff493fd496cd68c89961634d566450c7167c7d32bf7c4c84630a3dd8e2180d9b6b24e34256a91fe42867aa8a1f443228e54fe850c26ff11c29bb258d31b9ae2bf4c664b11ddb41c4c97cb096df25552034a9ff2450c16837328cc8a35827faed9efff2c50ac6a996da888b0eeaa6509a0c79c86b0a38e354c55789b8aa1352c68887abbeea0bbb045853b6d2826fd44bc49f46428ab45dfa397ee27ef940b76c69db7303f1e6e23c38e5fa7799a1))))
(br 174
(br 143
(pk 7 20 0x84313b0702b5e15f8d19136a8fafc3bf327d80e1d779c99c043acf224987e09aecb0efe68383f558d5f80cf34991e837a2ac78ed160087e3d0488857abf0a5b8704b41877e80c62bbaab28bd8f39949c8d6c693456a25b32bd99312c3eb6d36bb9233d7d0e655133c3515aab164524de573e7b26b1a825b79)
(pk 9 25 0x7ddd80626508b773131cfb6720f886c98baa323a0ac221fd115c58d1165a5b97f45ec714d84df6ff6352d632f96c08368704673fcb78f05dd0af47d12f9dba78f9db185457e3be4c49dd11bb0a196a116df749bf297d4f1f5d9e223c0b4aa92ef2803e4df7c3bdb6033aa3be3658ce111f3260414d2a95a4d2d11c6d6cb2d77a5b02c9008191f770e086048af226f1a9ebb5126ce3a4d21f3b8a5b6ccf92389de930e47b28c66168c49874d39ed780828f88fb5926f25a90c0a9b39886024c9a462e7d7eb5e4caa21bbc693a633055fb2cef1dcf2bbb6cdd0bb6eca5ac0ba5468cb5de8f23ad2ce47a09e554069b31e7bdea2bf3296e1fecec536f93fec3bba6bd4b4a297e25b794cf2f83bf8c7c1f77a6abf5e8b6bb97dc57e82b29c94f7b23c657b670659b79fd8ec4c82977fd39635fe3bbc8f20fbeeec77025bca5a55f9c94a53ded26478767182cb33bde4d6348f7923c04326531e95131b7abf5d96e1c3b9ee4825f32327fb8d76d84bf2460a72d2b7ee97f7a6352499c52431a263c6d1bf88e3b0ba7d9d9240b1ba5077a55280302a325da4d7bf28eaad600e54057e797fdbcd2e597614e4f75d))
(br 181
(br 134
(pk 7 22 0xd70b129ce16c2d0e471f0502e8a4f12cb5deb4dd554ce31294b5bc87555193bc3a627951518317f0fe79fe771e66c1f8733c741f878234b998f3334a399f04765ed185e32a865ef536e7235a44b5198cc0b1f10bbc8d73c41f3d95458f2e2bae98f29333813c7443aa20bbb0eaa87c1fff8731aed0390aee791968c1136764152858f)
(br 120
(pk 7 15 0xa31f2a7f16c0a46ba2d9cc3514b8da49a87c2c5bff73e66db49881631479dcd28734e32de2c81dcf99cca872969aac6bbe7af4a44992994ce43d114d7477dd8ef92556385215164b)
(br 176
(pk 7 18 0x18c2b6f1e951d2bc51c9722b34aa99933871158d1e444fd15316c8e6b21c9647dd85bc7aed7a2614b70baa6f780c05065b4147b92e9eb371c0b2678ee65eb1c166c29d5058fa0acbff1fee677)
(pk 9 27 0x52b8b2c23a510cd280dfcd2b1ad67734a67f9ccd2422b63fdd8075d10e4423453d7f8eeaa9a906d61ce8e39e76f266a4ea73514cca50f2bb550ec5e30e6998ec19a9eea8c82a88fe916dc50867718505355bc2c2533aa8ba968ad8b43a08ecc7b798dce27c2cd288c621061f4aa54d4536b69bd0a67f1f66994143bc78ecab44974cc3be94828c89462d2b7de95649c51dc2dc47f29abaffcb4504c4369411850e13f8f2d08c772943d4d5763b65821af926bd114612da6f2f88a9f21f195d3117cee27ec51f0289f879246ba52ba4cc76358eebb08c7ed6724b34b0e4f86f5b8fa99ad652c8dfe2b3f8ba63e334b9663f362d14694ee087fd2dbca2c7d26505bf1cd753c7c9f7fa6a35a28eecb5ad043d0b395dbef89ebfd5d2d82e1c66e372520331d8f85659d6de16f35c17fb1c3b3bb2c9b99a350e428b78d1e622965b4a9543de8ffd28c203515b99bd54a26616c8dcfa54a53fb1aee6a3bcbd39872d844eece043ff4ca500a4ce4b59dd3de1cc6e7126730f058779252c779))))
(br 97
(br 172
(pk 0 0 0x0)
(br 216
(pk 8 27 0xce03fe11bb6f7afcfec698e5a998fe9f2664467d330f4ff6e63b1d18fea33b1f6fe3b0f5d462820201c456b44b71dbce0d0e63816fc777b0a50be57e2a4cc89efe3ffda1c046b1fc2bae67d7e151318ec7f23b33f5d3cc4442c6850aaefa0c767f5f9f4eb819ff9234d4231adf2998547d3fdbc067fe4fade11afc3bbf80c760ae2632d406a2420198b1d8d4cc7cd2eb04d2cf85217f62995065d93dd6714bc98c8404caae93e79514199f2319c16440acd49f716499e2b31b7477174fbe7f3b516a23285634444a1dd768c82d2675e87e1cf96590adb1acfe717b9b2baa5)
(pk 8 21 0x2bb3673441535750199e168702a1398767716fcf3a0a809d56d63aef8ba456942977dcc153b82bc766ceceb9f7746e9db71c8eccc3b1dc68b5dd34b5d7b1fe855d5bf98c71f39116ba0eeba7346e28150913edfbe422de76035dc445d1f46b9b3fc85ccea14eb443bccc3ae4a528c060b39ae80471bf7bc616d82bdf2925d3331beeee05e292d033f91d9cd242c9a8197e0baee39f7fe56d515dd25fef7bcd9e75c699aab1a4ce09078ae472fb7931d453e5ba8e1c1f00ebae296ffb31e8b1e417ef398288a74c7021893ed2794932a1e66c6cd889ebf3bbf7da5399480a891536b6d5d057b7f)))
(pk 8 30 0x3a41e893ec6dd22a1c7dcdb2ca4c49326e0aa9378d2dca59a264b0bd8f652b1ba82d0e3a1bd05963da90644c9610a2acd8f80c94a8cf6c699be52337d82df86f294cf811cca8bcd6355d0d6a5f2734cc069e5b863f63add556c28766a0976058c8a67c4c0aa8e6c197c99b6f658e91e0426733b96e9b02c0cd4334327387c1736029a94a13ff13eaa11b2d7ea3713ec1652a2c930139c0b252ee3e6683fa5ea7582aa5dd9ca3e7c529f4d71c777b73babd065e533e4fb9f2f9047cd7098ec7bc6c77db499cfb096dd9a6775cca033cd52fcc7e7c0406b79c51482c7c684ac7c50ee79714c70b3bdd76358d6e673a0f82cf692c70e27ccbb72b1f7ba8f1c42f3c877db1ccc63727122ff9f6c6c6ade1e9ed0f5df3))))))
(br 123
(br 117
(br 146
(pk 8 25 0x45825f12f1a070f4fe83995dbaa41729bdd701008ae846539c5e797acf9d70ff3e01b1ca59e577f80b4a420f8669bcbbb5fd98df7f12d672fbd79db0f99f06414e5cf8ea89883d659c56f395ac93bf0a675d710b298fcdf14de2b1c663295dea077bc1d1fd79049c0ef8868b9caa1d9bdafe7cfb8c944be6208c7d175d7389dc3b9fa442e7c3e0f80d15ebec437e4a1b02aa2c742b5b5ef7b9f41c038aa3ffe87888c47765a7c1327c6202728380765b4c4a1d3bd9)
(br 125
(pk 7 21 0x1fe08b2ce5274e283906a82da4fb21ea1766c3afb3715df6a5a74f4fbe9699f6bc8d5e55bc7675733f96bfb5ba6d9405b6c2a8a1589487f5411ca956ea6591b94ee536d7914f6771047d54889a850205212cd394cf7d7)
(pk 9 28 0x82aa413cb1a899efeb2657506a2bb39b8e80cd9b6c6567cfbff056595c4b5ac26ed91c7d33f1949b8e99f5b75a3ed5c85065217cee1b514191ccafeb71df32fca58b5bbfc03c74d8a87cabdef943cd6ddfa9e3b7f7b0ff031dcdd7661029131fae5302847420a7bed2aed6fbf111d7947623b23794a44cabfe1c5fcbebd3bc263a670975aff5bd6b3fefc767f9b9dc4703148e41545f2f667caeea037fade3b299ff1c32a11115eaa881407099fdcc3b904f6e47ba2ed93795877de5f10b99161fc770afa46ebb0c8cf93258ff8e25046039e6561dceff8926b581a95c7c441f1fd9d3e5214ce85d9077197e0cca532bcbfd7a1db25d88cea1642631598dfc03e7d05767b7c5190fa6f7bdd7480653456bfba70dc18a09babb2c7b29150546f15c76b4446175c086e7d9a6aebb2b12c855474b244b20a7f1d2f4aca486541c4dcfa77021949fcfa6ead6582c09ed8e5ddb600e761b9842a1cf1fae5345)))
(br 77
(br 134
(br 108
(pk 8 19 0x21f19390ac55b96faf2de7731854f7059c57320ccdd738a716679e715d70fdd9c51b9cc77575af21ad20e5385ad4772fcdd0e099cdd7e86d7b16ae9d0ad0483eff92f4bd2597b2787cb7f788db7a81ee3d1ffcc9bd8baa314f7464aeb0dd0d7d3682cf6514f8e155ad6efd02a94841f523eaba63cd96a1f3290fea5fc31af05ea8782574ff9e5750382a669ee52bdaa057cad6b523d6d1)
(pk 9 27 0x67e31597cb7af407f332baa8b5e9fe5625556bcbf86733a629a33f414a72199f8e09cc9ccc161807d298c2b823f8dfc98a7ba0e275105841da582233a97de6d31586675cf34a3d1df6a056785887a905bab09e10c6f1e248da500984be9ef8633c2cde21b18a7b946081811a9aa4161c9e43cb7f5371f2130ce73fe18dd4e8380739de53d06d7c31c6bd1e209a08ac9c83c5087e3dea0d11cf461d25865c3d30ad481b06af7c12fb4dccaf45683a321e986e7138ebabbcbd2534d7a165e937331febabb211e4df3c539fcef0d50736d138ea8ab6b0eadf8878330997a063e008fa1e10eb55d659ba9cd2dd9097ee2bfc4a823ab525b270e0e74ffe6515e3eb3c43658a7fa1b29e66ae9db3b3fc086e07d69337f9dd7613a673638bdbc70dd0ebf15bcaff238544e9b7edbdac4132a6c0816f45689e2ea9eb5ade1539adca495fd1cd4c02a35de2cae939fa163ff5c29fd3f6ed7f4ea5))
(br 120
(pk 8 21 0x1fecf20a906f0e25d35ace717b2a3e112b28b4f36c6937aa2fef71c9534cd1636bd76d2aa0661c37b5e18ef08d8d450ed20f17c2a872af3e0db9c16d29bc223b21fd07c7743b8a8223442b16412aa1ce7fa1f059fac786d27390efd15e73c184b21ea9cf8a03dfa361da5689c59bd4c03e1cc786bf6939d56618d83bc3e990e263b5d83ec75447af554b8dd712aad0f31e2c31d27330e714efe7c5170eca0b61962b9c952547e898eab378ef2243b8a153bc73b158c457d9b6391cbf8dcd2fc457bae7ea8d3ce73b883554f2ba7)
(br 176
(br 143
(pk 7 20 0x21edc4ca38e51b15ef04f8a29cf2c59e8f9050dea5ccc71b323825b94b3e9ee6650aaec3602b75b62fca8c21bdfa1fc329cfdc8cee11ceec75fcd856c36363aff4c619d5ac04e653d3d0e3ba6c376a413bc3782d0e44a24d851df04e66ab8a2b28e9632dfae4e0ba469f419050fa043ede80c1f7326a1f220090ce6737e515221c7d56d840621b5e02534f37)
(pk 9 31 0x520af2b4ce71d017f956498860a28d3a90183ffe44fbb132028ed785d1b09ce7f506b72fb4abf5ac4e186886f35962d1988b7ebdeab5ba0c05962e9c4377be9e5fcf5a672d7b994e2729c7148bf528e0b53d0e55ff11fde830dadc877369aad962a0acd944ab0a39caa0d9e824420ff48746be42a35bb6bf713f49cbf9b06f67d3dc61191b8946089c4b4aa6ccf83cffb514d38294eed84c456e118ca7b99f185fe3889c1e22c4b29f5653e38378547045c554d7c1694de41c6258e32a5d01e36a603dc331bb0d0611a7a1329cbaa786f10d96ab6380986e40d4bff2051b93addfa2bdaf69a6cee1dc4c85596c755adc73a797c7103ce94f63e46f907a71d31c53d7938ab72709c88e25bd3c4cf91b1554b2eefae16e27546148cd13cfbe031430de1ea0af56d9c660b6bc2a4a913233b8e4824431447f95a83aa3854a5f214caf28fae59e033988d39a61e156433b8ac7576cb5b60aaa637307c8a9e0fde826aba40611526e0ba44bd827eb18eadb69aab5531a54bab0d0e878dc74e60369404443e0fad))
(br 197
(pk 9 31 0x2881e23f54cd197ea5a73d58c153ddf118ad58b18f235a8c50f4f887f5d24152906323e3ac1c9f555f289c582b15ef03c9f2243d8eba75029bcfd146b6f566daf5a65f16bca35d4de258be772893fe673aa928abfaff391b898acb465f14deae97ce72f40fd3cf9a4aef52b145057a3e4fb29d587d731bbc30ce56b99b5eff76d8c563f5b6d7437ad27c255f35f8b0283c7c1feb84aef12c6c0fd11dc4586c6167579016c8f0f4c2f8cb541ef45962b06de5d77144a51051dc4eff0dbe2f33cbae9bd19ea1568a669eef88ae0e07d3fef62d1973e252af158e084ec593be4f9b6a669539c3e07b8a25b1bbc73b1e995d25689ce44d30b1e8ca99b4d8b7bdd753a0c2aad299fa0f9de09faa51fc080cd3ae94e7624c21a0ce6e5a4063bc611f61d5126a7bf1cb4d6eb5ff0140486837ebfccb14372ad3e3a4060628f9b83e29488eeff694d4235f8977a1f4a67f75da6d269fc80d6a025fb9bfca73708676150deb447ae83c0273502d24d6ddfe0fd3abad2af4dc4fe4c933cd4a19145a7fa7f1cd742c516a784be2d39cc22fbe33f5d1c72daf06c54033b0104b6181ad0de66175fb6f6b87)
(pk 9 29 0x16ed2af5b0bae1f4a9fa770a8ec53b58e6a514dc455737e1dcd2fe92d11acfafdc8579b69551a72546f4f526cfbcc19b5eeb9dce639ff2b72d0f5e81e75edcf2b894abf1d84dfc411103c3efd72697feba53abb7653ad432394d5a52af5d763bbf66c0a54d5b088fea9abbe57f86f10d360c936fe065bb4a27d7ee4735a2e8504b4d54d7e25bfb36030649bf7aec16663730c377e88c38611f798ae9ac9ce67e97621a6aff38994e6b5adde5359d80335be476733efadd7dc51f2bf3d0f9ae938a8762ba46541e1ac270a0672dfc258140c2a9aadcfa2548a0854164ae1adc561d5be6d847fc5f3ed686e4d5fd965690414fad338feadc3edad8e3b3b83bc3b4a7380d8e1eb8a33c77c3c632e1da7e63fb1de49a9857a221d275baefae1dc7626f0c7d7611370983fa62b34e082866e1bda55bbe21f2fc3f36c9c383ec3b58cbc341721b8f4cfc799812f43fb4b36c5a6a0119fcb174c9bf94f1f19772051d94aaefe9361901f761f7e9ed61dd04dc099bad615cdaaa9e6679aed4e2f8e8ac364660d052a568fa7714a4353fe8a7fd9bc999d954a73b80d761bc4307f94cb230ee289f9f)))))
(br 92
(br 125
(pk 8 24 0x41cd7d5ea7ba2053bbb653d4af89deebbbc78a9ee8c97d0f3da6d86ae88aa51dbae5502d1175d739c8e7717fccbdb38cb24ac5842161de89569789142a2bdba0c08ce56b2be1abafdb2e282a3b9166c58b45c5999d7c59d34aa91abed8b298ec578b741d5053973e77ba18efaf175db0af05c32af5c3aab191de34417abe2ca05857e9592b0f745e69ee41e55458ad6ac5a32053a4b6cc123273814f64a3b8eb16ebb38be30d09d1587aaa7582f899cf7ebcc3eb91)
(br 146
(pk 9 26 0xa30afb50c6c84de65330d941bd269e294f738e7d32c90718e19598e638563a228f1e4f12a716ae8b36d8c5642574f9a45f55c1fa8e61c18a6d8d78c41df38aba2b35e966d9a40d7ed86ca695362caeb9dc50c547a94562ca90fef3184cfb4db1b33c1bc3b53fc773634d390d93a7d80cd0d1b480636118a6730e7100bf5362993933be14cf742c738bbc654fb21d5cac25bedde3f9cb1ad602a231464743b254ddfe77e19092ae238c388d43dd9f6569b600c8cd5bbc5c563ca8aeca8a8af5943826fec6a2b44d2a5763a98e34e290d90bfc7a539434f91963a6dfeb776c68657013da4532724661c8ca17efa9e3112f582389c9959e9b1cdbad6bb1d96ac66e1bfd871ff3284672a2858e630624b32e37609ed22fdabbc4ad4271133ec9f20fd476d2b58de1c9b39cefa3aa39c23d85fc87b75ac9193e0cda64147692caad6e3e9fda6ebb0da7fc8a5b6717343c761dec6736f3704f1c71594386d0f5b91476431ca8cc667793e0cce6fb5ac763722add8e7ffd29d1a63cd90e1f6d62bcca3151aad6505458e21810dd4ec71bc69aa8ebb63e9f7dc8a191a01c3667da4ae9b6386f4f7597f8ec288777bb61191dfeb78bab6c57a7234156f5a77)
(br 167
(br 113
(pk 8 22 0x1fa1492c14db5f22990ed74d63b2aca4e43a85fa7101ffb1c761c136761a8c0b2d1c487f5c53b65782c25988c7a50f9b64b4178e38b9e5321d63ae8b567cce876daae438ea8b28c63a779c4cb86e7c67133f2f1558ee1c3a5782d44c63a62c74db096d28a19091a67b880d9b66dac70669f3fc8957d71a5398a26f938833189578614fb541879686e135eb383ae4942597cefa31de3a67b78c66fa41d33c664f34ba1a8c62cf814ff8e1bd12ad3e77)
(pk 9 30 0xeef7aaaf4cef893e8380753ce5863a8ad0aba72bb5ac06fd715ef53c4a715cdf6bd096be7be0f0e3b03b2b0e0c587516bdc5895f13bc3d28b83ba93e39b4d6d39c87fd290ee19fa764b7a180342162bf3c1313e871c62678ee77d1aaccf0eee4a454ce3aac15e6f6678c4aa31109d159ee7bb48770de68c97f19fec7052105b36c4590f56441dfec7301a104d5dc7338869e63a7c3b90feb56646621dc144b467e9d877f78e2a78edec468919014f7c661e54438643d538b6f5e96b46a06a426119f8e8c877b02d108632f8b0c03bfd8e7bea0cbd5fdf0b5430eaace28d50461a90936e9e15f1a8c9e33be0ae7c75ef255c4628ccb421aa4f79567835111cd133e9f094ab0ec6c31430f445de02e94d288cad7223356aa4307a5bc4d9f3fcc23bcd294ccb487b5956ff29a1147fb8e03161d3e4b0e8281509c496fe98ba33dad606f0a77b398cefb78fe96e39dc5310a97bd6b3fade10dc95c76a78278f3318f3306a7ef85464ca670ddde7b2338c21c3fdc1))
(br 181
(pk 9 30 0x2e9c48702313ea6c78adb2355506c715cbabe7395488572fcaaade64123d422c66a786b34a7d0cc3e8e3fe3ac741235297ca1d319a106c17ec3a0595bb0d36f5196fc6c72350557112b15cfe3ffd8a846a0678e554f7f9532596315ebe4a9598ce9a59698f1c46a4422821bbb0085ae956639520851c57cab22c590e7700cae7638a14f871ff1b98efee60437f3b9490aece60323bec8a1adf645292e9f625b8abb3e87700ffab92b564f8ea6743ca94b19de1087dbd954b4ca574faca9eff824a93ebd75aa24f778e69f0539d9b687557527a7734bfe46b45b7545587317192b847bc5c4ea6238909d2f6c873aa7231ff51877ec29b6d8da5feb595c430c61e4b1de46b4819e33398fadbc677dfe4123863ef195cc60b099749f2105c71058f56c30c3467fc3cb4aa25888ac1d25b9902caaa965480e090e57ff0d6f2b9033ea4b70eb54ce7ce4d2c34d8075d99476358544f5bd8e1dc8907bd19e3622aa5d34f156b38bf108bbcce2f688585f3706602f286e659692d118071ac3790b4d6b23a6ca6e2aa88c385f3f94c5790ba1d11dc44e4f3674d8a70ec590e369f04cacaa3b8ade6bd5b69b0ee76c7c733)
(br 174
(br 143
(pk 7 21 0x43c112e1ed43d15e8380549952d5bd2796fea4138b5f6b0767749a4c45b9759e026719dec1485af15ad6872f8d96f43a8b15b5e3c5e63ae2af55b519c6117261841f4edc8d87635ac7f72413a651ff3ccf117306f49dcb73485630111032f332ad56b87393ed6bea49f8b1334ad6a8578fe04148a3a73714837621e0d3cbd838c4672273ee43978d50efaade63b5d1)
(pk 9 25 0xe436b7256f4c7d487aa777143be78af05115d9943b3e55df6c379a54f7c8ad7b167476ab4b4fa421f6eca56f418eef9185654f3bd6f042b8db3d2d5da1e52651d2b04301d1c82f639f59b78a5a3798a54c9475b4061dd5914f6732df6e0643302a7ab7810eee461297f18d5c027f21f3d06e2a89957c5623360e8fe430176c3aa5055706cecc70f510bf2bcf8333935f13c57aa5222620030c9ace8560db18ed5e08af5447225da943cbb0a0596d74d2bb6b59640df7a426456c2edab8072d70f0134ae25bc6f21ece779af425afe222695f61991a76c28ef5ad2d2c20cd6f11234fee4aa0aab53fe0eba1baa8c57acb4b1b0c568287a0e7cab82614d61dcba5215856edab8bf865283fe33ad6339d41ef432e9158ee6212c1ad5006099f27ba8eeff595522158ee9555756198b3115e75e2877a200caaaadb054192a1aa4f7515ea7bfcef8269d79f15aef4697fe1e4155527dad))
(pk 9 25 0x1d6f4233ac580456471856efb0d65715821d90c57aa557b75c5de96db2c80886fb520ac36d797d5c75555a7129a785f3b05a1e0a02fb15cd857d2af4d288ce20cc4b055501ff20aab928827e7333180cae89e7221aad33c70cf9ec10e67560c91437adfe6a31ac26593da8d5df62366c2181361c73bb9011c4ec561515e9e2bb98e7ae696b408dc837ab8f11176f34aa65ba915c919bfbdaba1d95dd2fd8e21bce478b3e14c5d29c41944f6cb8de4da93905ff9362199f226940709b87db98457bb2f8cce26705a114ce71d6b0e47b2b98a6d7a5f698e71551b894f34bec61574a1a9568459dfe2938dac39fe2bd08f4a0aee36f3d9f15238a10ef7a08c8842459c536b8790f20fa5398319d6bc72664cc8845ce2bd8c2cb287077ce2bd4aa8c763bd2a572bd562b2af1ca5065a5dc3))))))
(br 87
(br 161
(pk 9 24 0x4aa7bdf90f0cce05f3267c1c0386d5c6957079364d810a5fac93aac3faf4ce5d39a6c764d81fd1fd36b71a55769fda8c3781e01fd5faaede2fd5d36eb99f015bc2722f1cbf2263cd47cab89c1508164de7b1c627958a22c584d561b5179bb73309dfe07dac5739ccf42ab3e70dd43acac721c8b31fe8a3cf673fcfa4390cfd0a2751a77d809f5af2357eb541bb67f45e2ff4abe4c9d951b1873a742019b1f2d3647983ba86b0279f32aa1773ccff88cbc9ad7467ca12c86f1ab8ae4e5ac5d5951a0d8c84ca272adfff4dc0966eb5a8ffc1437fd3fc09fe456e0142f92d6175a513cb18cafe1e386c5805a66519cbab5028999f1e6aba665078e36b873187aeae7ca30e6e34c4b51059ce652186fb2e89e7ea4dd742794a36a96aac446e3163a715d4ead7e9fd07ef32621a8b1ba8d8b542372710a9f1c03fe20cc160d5ef3e3af0d81744788e9bc40cde44e371261df3f46eef31da6e7cc3cf0d98d904b44f7e19ce6703dc9c399ec754ab2b9bd1b9)
(br 119
(pk 6 23 0x38b5ab51599d45d4e29e8fab7551cf4c3eccc0a7615b995bcd9330b3234cc9c3b0c6b454ff7eadf3cff3230b378e289dcd574e5905808289d568775554ded7a8d743783)
(br 106
(pk 7 21 0x12a33a3277965269575358e5a4cfe7c16fd5775c0137999a7ec4257494fd3f4dd62abab5a9c73424b3aa4c25fc8e665c731d1bb2a6ea8931c485fa6556afda6b5d507ab73d0f15b4d5d3ca75a53886f4d84b372d60f39ffb2d649a948ce90e9972af5838ae12f4dd7e27d828aef40dc3ded687a3277afcaa020b0db67876d7352ab3acaf5f1c3)
(pk 9 26 0x2c8d26ec764667d398ffa07c1d44fbc33ef4f3d8c36f34649f129e556e29ded325877c1e5496b8b9b609b399fcf94e839d777894ceab20fa68cfb691e986cf9d751a5a04bd53ccc6719d4744cfe293e833bd8cc7d42eb4c1eeae9ceebbf545ef75418954ef261bae75fedcf80c7de183da4797d82b0cd630faf566795b36c9b5733d4a5744efd1251e5d703d56253bcaed34fd906e05f97538bfce4c8dfd64ebab4ae0ce79f78e499cef2a2e7d2a41f48f2b77fab49f3912b9f7eb1e2c3715d199ea20f1b31136b74ae199cf2ab273f509fa1ad9c2aeb99f5ea9c16d21bbf73c0f7538a4e954644b46f2b8633f3e08d7ac9a6ab58e3bef37e65d10962669b0c2c22d0718b8ba4fdc7336c16064658e0371654c3eb8b5a92734f3f64a730ebad29b29dfce6c5bded32c83c36650085bae372c939a79f5b99dfa99ba9d8458f3f253f958b03c11e199c37cf33e47ba09e5bd8a5bd3cff3ff5def30cfe679b94b996e4e63b2811d969b3cceeb5d18c86ae82d6bad2de66751bfb3a00fe2b163bc613cdaba63d3619a594ce13b4c1ee6732a9fd719d5d833ed4e64645aba7f2dc9dfa32cd9a70dcfa0ce894fb5399f3fbae07a549f1d62c62e7c07c1c83d1e7d5))))
(br 174
(pk 0 0 0x0)
(br 216
(pk 0 0 0x0)
(br 82
(br 93
(pk 6 20 0x6303d76ea317c4fdcf1dca7a34ef519575e1891058177a3ca94abd70a6d7dacc224cef15b3efcce7b)
(br 125
(pk 7 24 0xb5e2ded3dca1ef79cfdadc541ca5a2755ef98c3a32a750b7c527a321d2514a93de41ebbceace2ae32b107aac32263514b4ef73e1eb8a5299cf20442c63b49e8cb9f4ab0ca5d21fd333dfa22b7b145c9f6753677)
(br 146
(pk 6 19 0x173d0d1c6bf33d3df0cabcbd1e80a93ac3c55c78b30fe249a4f28989f3a4d3ef3ec61bfd087b5519652077daad191b30c943177a8c65207678d89536f795dd5c5112b)
(pk 9 27 0x18d4f51fb7c92af6c27bf95508c3a7bf7aa329bd6287bc3f7a0c7b2abf71f1479f5c43e66f791a52897f5e4fd29b5e9bd1973e254ab8aaa7b02afca64345943a67ccca6162abd9e5d77e90bab38abfa3b8c47506aea2784f481b33f1b49e5fca62bdaf0cbfa75ef419a78a67a3558b8b19eaa790d85545f15aff57e5ffdb5e77bae67bf59c9b7b41cc20c7f4ceebb48e5ecc6fb951ffde83255941ee55d57ab5b164999417f63430950a5aab86536bc57974715d68895db3c99cf61541ac57bd7eff3bc5d0db16ebd5a8c790fb35dfbf432d1a32ebfeb14b59852d28eb506438615fc519c4c3163bd1e6a95883fd33c2c88858ce27f0eb3c7ca1aa1eabb62944af38a563b0f2715e9cc1476c363b48858f4456968bb55a57b33fde39beffc1d8aec77e0a73175ec0652bb14e3a8b7eaba137f8ac74c4d2257e9e5d705b167171bfdefab289108f9e3dbfb49ccaeff5adf6773af4661ba89503a32e7df60b33e89465493e0e3110959c5ab18ef252aad4414735b4773f9763b9088dcf82dec2ba365a7))))
(br 146
(pk 7 21 0x77afdf17ea557ac346419886ad823b97a756b17b0f12c3d69e313ba8db4cbb5afc1e9c6f4626573f54b3c51f110c6da8226477289e420ccd321b59568caede97a7f5743220ee46e1c699dd044b15e8794b1d8c627790f2a9f)
(br 125
(pk 7 22 0x1f63b9d4d477694857e72ab4f4d7e462d47762ceb1daf4140ed4cca96494f62bc379b9f0f4ef0e75ee7df6ebacad687a7ba6f6332a6af23c9d54d37b9f41d0f75c569515ebd6351529f60f715ec8c1e90ad7d404f077cea25295f77a7579bd944870dcfa6f195de633aeb8aea857c5)
(br 167
(pk 8 23 0x61aaa54a44aab3db1cf2b156a7f55a1d4f575fac632f5aa43bed8cebdf45fec596b3ed6a93c45a665721dcce93e79293db1f8a714af09586626196b215ad13ba8c2b32bbcfb1894986fb01ce4f63942cdb30cee29a21178e1e8742dc50c55d5643bc90eef27d4764e86295e41ab1d2a13551d119f3c6754f96bfb3ec4aa462c329ee2ad477188ed107a63873da077c46251c37dbde4db49e32bc93ee2cf717a313b64bd7144b467bc873a9995c1)
(pk 9 27 0x3d809087a8c8d9e63b0e3b07305fd37ac541fac14f74d43d439e53631329dc874fa8cf31d0b1fe0c1dc3c590ec6ad1d0e8c4a52b4deb16a841757f58afb4a8c47432a305a6fbd1e614f29984c53aa7d10c38730cc55b47d7fb2188ef143c8761c1614bdef8ab68ae1967ae999c5eafe4f9283a55a206b8c31b28786c9f07af299a8d5b5fc85c525856aa553c94aa31dc36218ec17577842eafb0112a8e1ac9ef9de3a031feae382bbd0aecb1a8b8a3b95d3a4253552944253f33090e4ccee314aa8ca35beaa0bafa61dc99c384c5aac6552521ec948afb5811e94308ac869a9c83b71326e4070190af4824f9e548af4f0a4affc01cee10f1c43bed76ab2b149f49f21b5875fe4a8ec1ad34a529e477b282d861b3efa9feaa8274038720a0ee443d5a320b61bfc834f7114fb784c736b018cb1327d6db0dfec980710dc4a30cc5aedf8e41ad1941d87b2e2a8dcfca438e54995fe854ca23fc38ff8cd3c5be293d7a7782c561b7521c01cef863c989d78a3b21d3f33fd)))))))))))
(br 143
(br 159
(pk 9 30 0x1449c28b9f51c70c532d2522bf18fe530465412bad64a221d34d9c28f3a2511cc7d7dd5862fe931c2c47225bcec2bb5876c8eb58b5ab1a30dcdfa47c60588b1ad74ca7055b98d0563c756c10282d8e8224a79efa6f69bf52ae2b19cd5eacb5813d295c7d7ebb9947ee35fe92f9e52425ad69f118718f0e6cd30ed5e108ce5e530c8a9e132ffe82d8d7bcc307c88de670ecaa4837c130d049469ad64efb0d4ffd7bc3d5ab1a05a4da525061c690f591bab0ff5ef493397c1185a9e82bfa2515531a920b10ce21bc5d1588b1c118ed6c6f5338911f5e414395d56fd39d86c699c4a2382c268824adf223307a98f4f2fd38a7a23371a712951673adc4a6daf6959424d6bcb45a57e9e82d6ae295d36a7b1a7ee34f8c62b26d543def4a97c16516225f2be199ca45395a7b2477825ef49a48acbed2d7c131a5512c8c12e727dc56bd86a2d947eb49482df2d7f9a0ec8c47c679b88258fca26438c9a2d4fa24e8406fc35a9fa7ecd449c4aed28babf0458544f15938572709e8af8aefdd226b878c61f5d7a125cfe968c46c1dc62fa15b86ca7b5837d53624d8e93d8625a8b1599c164224975e817fa63d3fb)
(br 109
(pk 7 22 0x7edd5a56add9abb755384bf94ead723b08e1b30dff09eeabd33e452909c7f1b53b5ebecd3385048fa375b05a913849e4ce1eb4dd40a444307794cf885c837afe645fe28157eb5aed4e5b6bc17f6799236682c2456451db4dec727537c619cdc1ef986f0380c9aea6349b4cf37108dda49ed6b3c846f416cd53c386ebb1854f668c742a41bd7afc2bc7ad37da1cec1)
(br 177
(pk 9 30 0x10f8cbe147766a8b63811299a82740272332379243cb482ae0fb1f5088447d35393ed342ce2bcafbe1124e1bed2d67c87d21d618dceb82a0e7314e59a5a1912fbed08842de9fd9745f10ad4d28df86ea96a49efb4cae69948095cdda73c213e95cbffb6913267492f87c2a3bc59040b1dc0bf8845dc1692a7854ae8406089159f60b01793288721eee1bce70df49cb34161d1fc639c046ef7aeefe516be1d650eb3e922d47608ba6ba8b679ce73f24496af20a9939bf959717414ae924212168769ad600cf577d771d9d5b1f704acd33342ad4248e3402d288b263133b49f7c87f2b3d8b3ca55f62b53d8e1534ce848ecfe9200855ffd0458e7df1dfe854ae655a9fd8d4f81649120ad24d1596c09c705a6670a93ef60490cc09133e5a193e1526b8a7be12140291426b8943d6461d5b27c223e652fa5b6a2f95aa99d8b2071117491c103d059d5fb1777c3af239f481386d2ae08b0f50b496f18161563f299ac77f1d856c60212675160b7b27)
(br 105
(br 195
(pk 8 26 0x95049bf9ad86ac63ed2786174dd7e15291dc61568b7351b1a655c2a4e326048cfd85043f33ecad9b6e3ecdd8e0db9f3389e55575e2bd381bb7b1ddb553b6c6c68153bab3dc8436797ee42c2e86e155afb06ad78178d5f16f1b33ab748377cafc15cfa6acd2adc8da48249c5748c1df0c5cf89b1de45f3384c82addef49f36903606b58d2d82ce7de59a63bd538561c370132a1cf22b23a9e9211b9f0abde67690598e4ea756a2986c6a9cfb126743af4b6d2795b817e522dd98c77639c894ca5b6bcce5f53da4f293c5)
(pk 9 28 0x5b57375b99d9fd57749110501293cd9e3225e1b3cf3b5ba9863e4683f4f372d6496e612b57658a4f59c293db752052215c04615aed4ec0115edefb8ca0e1e8efadc6360533de99e49af513f34b50dcf7e6770baf95b6b71c66e4b5bb1d914f7c5657251c9f614379351d6b6ac21dbafd4f37014dc2a457bdec61e3bd2dc8426a7b188b1a249a98dce6837ad0abe59a264f60376295faeec613018ee22cd13209b71d914c233a6b8e8e5b8ae1f718133a6abb2f57e7b6a6a148c82d68e87d030880e48456c3ab5e361c472953d13c7718576575ac318d9b899389da1ad65d6d99456c9b5f6e5fadcaeb796b29051df1b5e2b2e8378d66b1f497606cfad2ad679b907b59f6ae5adc86fcf8f7c516e1c0baf0dc6f6399b2475e43e87d721f296799c1fd2c7328943eddd250e2bd3d3cd38cdf31491a3ac36bdfbe14128a2bd18ab75b62202a9b506c7c134e264b53b6927148b7df9a5030f80a8cca58d136edcf90a5bdb601056956f53def6363dd7a3bb8a6ea75f14eef13b9f699c4d3139d31e788a5663bb8ef224d4497cb6870b))
(pk 0 0 0x0)))))
(br 151
(br 117
(br 115
(pk 7 17 0xc6a2715dfd4e015bf1c565f26d8ef2d32321e83c7f34e6c351eda603fab93a98f9e241f3a188e81ea72d94ea529392f93f2a3d9c84b1ea81f079fc07ab84d1954aba612de4cf2194caaa479390b0a40df9a78e1c723268bab55b65f1f4cf94c244c134639f4a1)
(pk 9 22 0x551c856aa1079ed7e0241d7a5202378047fd1aaabb16625ee9916c0226de59c7184533e55ca4f64e059364722ed52d08e5707dd85f85bb7c94c4e973167b25c8e4559a72a95d6f51afc07af48e7b297ce594f2d3844c26aaf33fe2aabfef9549c5572158eb57f1c5f26599f01077bdb2658ef8e39da8e6abf802277cbaff3d76c529387742519f285ef5be9c638569932593b0af39f32ce4fb4c4fda9ffa45d1fea8cf4e1fd9fde2d7ca847fed8cff29efbb67be9ec531c2cf20994a4e27cd3e7ecabaf9a6414be390f43eb679046247f2fcd83e9707cd31ebfcc20913cd4137617a23671287ce20f25974d852e7db298aee269915f94f2e98e61a95596f2dd811b9bbe16fca4bd39e53b89a22c149d094e2be93bc3d25c7f123f85033720c32b361f13596a412a669078f24e2f4a6fe1eb394f762fa6d084e9369d93a03c03d0b98995bc3e052709d1439a1a726c2642d18ba1dbb01f6427299d91))
(br 159
(pk 8 36 0x1af3f8f87a6b93591a54b09debb95ea2c259d7983b8f4d95bb2358abb9ae9bd2a256bcef31a6a1d7c0d6d44d738871626909671c2677a1c1e4f991bc9a49b4d519c8997cd50e885cef943f53f7cc764adcf854aa24b2520987f1da569574aae437aee5542a327c168761e999cf797e483a0f5748ebd1845d0dec3630ae83f4c868c9b4b9860b338e9c78a38bef1f07e1c078ac253764c73b221d2489653e59b6f7ac9271ad7a5ad243af9477e5925b163b111b06465617e56f3895ce426b24ef39c70521388be0ac3c683faf5fd931de4d27384f19a4af6e0963829a6dc2c1b0939c4a779e4c792bf62c8eb533baadd773b17cd284e73aac57c835c6d799d863b3cd51099d24f7a29127)
(br 171
(pk 9 31 0x63e9e90f57e0f819a549a6e4f3672d5e5cfb5efb16d7def3ab28f79e4f82312922d858cf0e635561aaf05aef461d8e1570ef1c6d7733e9697da60dc38af460b023196d86bed3b269b0c570fad91ce97e05a2a8c7cbf87c6646133e2ebed2457848d83f7731f5e05a5def2d546d32b1d23a1ccbfe08b1d80dfe1bb787d6488367f01aa8af1995e81e12a7396394b4a3ad30a0d9d4178ebb82ba43d38564755c030a7cd50e913e497c58c71f053cb1aca283615e2fd941f1d77552c9d1951c44ec473286fecf37b272de4570804e88bde5f0aaaa9ebf1741524a58e34f1d92ca5c032d393f81e659b10e1b22a75903d7e65bb037849ff4aa72571c287db1f67594a316eded7ad425ff5616d66afccb21455ef29ce9b5f4aaab16ead2ff6980fe4143b2657f84b4d365d26d655c650580d36d2a343b5eab4717de6363f836a593439674a8c1bff6988be56d9d85b23778d)
(br 125
(pk 0 0 0x0)
(br 201
(pk 5 19 0x631ce920f3da8d7a1bc161f439ce3d31d876141f634b98c3e870f7ccca22dd9fd4e1b)
(br 118
(pk 6 23 0x44e742c3490564d8efb1f7f28404a5cd33b0d24166c75cf294af8d19f36a452b3be26f1bcfe98856c9ef564d452bee6c2c232a34f1d198ec582dd4a4e2f605bf9e6ca63b21b)
(pk 9 30 0x7cbdeae42c6b1c6c577915e1d85af41f17e86a95f4cab466b85273a63e5bda6bc4723b93087493f8e1b3bc1e06a73bf9d485e4c74b81d5f0fad858790b026986e1c0d593cfc662c738c157a1f02858ec8887573f9e57ac68eebc01c6630b31c3c85f2794b52405e333e96be5d4e82b5e1b07c8e18b739c365bf0c827afb9f25d4f732450a99d9e220ab57bc5fc68e958367be0b61ad597fc2bbec2d2abbe45075c2e67398e30cb76a5f1dc6f058116f22caf0b607e42dafa5f198d3f9321de7def0ed3c7f2b0a99c4525d6e2b6363577d0e67d76aa5b22398531a9f28c5b25b86a3c635aef914143b8580d70c9917cad8d5cf945fbca3a7854ce632293645182a497d2cbb998d715df27cf61f132573faedf259d20f077319cf4603638037f61b1fed8d5ef73f6f3d9cc8a4b81ea7854ce225d0d2af8c5a6eaaa4fb49e52b9e1dc3659b0b67d80f6de0fd3678a509de3b8c0424c6de442ce1d3f858778a3a8dc3836874f816452d02e4844b67fc69c531fef0c5f216506d2ffe7b59f30ee51abbed8e1d42920595a1cf2bb9944ca9e1573e677bc149fa7)))))))
(br 119
(br 159
(br 120
(pk 6 16 0x61a09292cce77af84bd3159b6b36c87714e7aa69b5c7e92a9e48330be2292e184a7797fb56156e67c8d659aeaab7b1c66dbdf8b7ddc15c826841e516addd0af38b2a3e57476a5)
(br 113
(pk 6 19 0x411f04bf78283d7c3e671efb5f32d537e9906d70d6562e8e30648528f8de12ce8ef0fde90e167944c9def797c45837158c563ac341a71a6ef0da8b1a24ad1ddd)
(pk 9 33 0x14ef82bd29e892e2b02e316ffd528ab07de633a24f56b96b0fa9c18f143d43ce6a2468cfa612d3ffa3aa0cf4f7d8d5bdc83e0aed9c92f5d1c5515f9de4b81fd44ac3aa715443d739e55756b7e898aff62d048e52323eba6bbe31c56f5128855758d3f6b4039a8eceafdb584b8e12e1c91d527cc610de4babac68ed4b5616ad3abea3a160f83a696b5350dfe9cc164af4abaeb234dafcfdb58e2cf8a32493041e388640a38c93df5fa28e69b5aed58d34ab59d86bfe8585feb870e336482c4904d3217514147cf35f1047d8e5f0dadcec2bc6817c51c719399a55d6b4c1f82e64f7c363a334974f4e6b436c7950de22ff96f969b27a92528ef79cb354f25d6e411b10d0f39cef14f14565f24e6dd68e90436717fbdb45193543ba7fa0d9c449a641ffb517e46bb6fd4122d50db2f193622c9c68821f7125dfebb8995df519ad58c8e6daa34e20f9b1b354ec34d9d71a67511321b272b50436ab0a31b8894750e1684c710547345d1f5db43c169533b4c150bca22d36735bb2cd7dd)))
(br 171
(br 163
(pk 6 23 0x3ab3d6d8fd92375ac06af15f5d97b8def3bc9907f53215291d8cf441b4f89f87248186ffeea2b550976b82096bbc1492bc6957ccf1fa330c0fcd2d6160566b9)
(br 173
(pk 7 23 0x43c102c62ad4e79519f87f4e75a857990f8125a9c2497037cc87cc441921f0dafce7ea7569b5cbf65d788e640e38150f6db34b7b354e4bbcafd1587cd741b21aca492066cbf2942cb7d507ca514dfaaf61abc54e4ba6cfdc7669ce0ba3)
(pk 9 27 0x6194eb325461f13b16239db1f1b86d6d8daf3bc3799f5fb2d560a0e033c7b6c970058ebf64339bad6bf5991430a92e1bccfa7ba9d55071e97e0398e160f40c039a6959311601d9acb5505a0ff84b35c358f8a49d559b363f5ff0407e3b346b8591cd2cdd19d9fa272d8facdbb905de7ea398d9ae40a1e2d88cc6cdb6c958c507b8d0837e69ad81557eb996358b5b7ef2087a0d42343f2324d3c35a5c92fd669c8d9561655a0ff86e55e38fa1186e6b01847c7fa7203d834c533a4bb601c4591ce445f7b1a0b024967cab1cd316a8f904e5fa76fded7b1bcf8bf66b1cc69381559b17c160cc2632e3709338ce3d16bb5032edafb1a2dcd82e48ef8267a0b18f96a37645f2aaf608be9720bb7ef43ccd2dbc79520d586b65833af134d979e32c952bc5645b191abcafd8c5634cd538325b78eb587c5faf155d91778c54717cd29b97b4e7388d48a0f7ed3c7fe6aaeaf0d6fd9b05d1dbca3004dc35c141c16ab1fb3606aa00f9601bf5b676cd053987)))
(br 163
(pk 8 19 0x1249201439adcb26ab2540549260e2b3cc7c5207a7c43064901e86a8aa87a86e0aab3b80bdf01949c66a37145783f18ab58cf720267cee1b9ded282d5918baf09955ddc25db8affc925aeacb59dc02e437cb1566e14cd033976d862cb67c87aa5390f4f43c19895cfd18e6dc370d89965b3ca56db34cf82a8c37820f104e6774d406cd1d9ae06747fabe00672becb3cbfbfe12160eee45183d489623ddadc03050effcdc379fed711c774f59a056473960bdd)
(pk 9 22 0x1b9d4b238c162c4d2441cf3b076bffae10e277d2ff8a68b31a3ae32151acb3e0b927a7faa9daed1d77c211da9451087a370effce56774727301ade52528959ebb516450b28cc63efc3acffbaaed56a2c8e456b80fc1455593839ffa1116c6b8ac63b439ae6ed93a1b804e2a3538effe01864536e67c2772590de343717dcee62f68dc24f832b710d7e33e82048b8e0e607e98e6cb5fff5315d450c26372966a544e84452175bb14f3510d6e7252aec76270b1157672cf9c40aa99cc31f632d4496a76730be2a125d04c119f1d81e15091bc5d813707d9bfa0e79b7967282bd0b06b01710a9a5fd213925c24167717c5ab9a1279b13d65a8c3e6eb6d9a5aaab2e6c770599f28c02e2e43881271c8ef1caa2c24e2b05acadc77410aa9c8e0287747209ff25d4eb71742a3ce7bfa67ce721638e38d39d585))))
(br 115
(br 159
(br 146
(pk 9 29 0x2182adc195f9ce722927cd8419e1619c88673b4afddb4218eff451f731ceb08438f9de1bf4cafa672f2b2cfe1182adc82aaf3fd2bb8904f6357fafc1fd2715610351e9fe5fd173d58c5e9fb31c1fd2836469d56941a9059310c219ce1faa7eff8af290f4be2107e086ae241c6ac72c241c30da1eb221da5fdd2bf2e96e5fa8b9a086c5ddd1088b44d2e71c70c8e39d615759f2afa328b3451c7731d2ffeca30e22de509ba6a3b259ae95c3a37f24de63e909f4acb019c4d2ae69a2219b9789a756aeb4a67c5683c207e8dc946038abf6741d638fd93491987b2351651b9c93c3348d836c3779048355c226559561a8270f2ae8b1cfcae2926779ce4b8cc8332bb3d0c28e55cdeb72ff5104fa52bbaf6fede1c5089191ad4d710f84e6ff2b8e9fc0fc107e1c4cd36f1af5d3861ecb2093ea483d1b74421f70d5ad)
(br 121
(pk 5 19 0x1f1d7ce19c50f0f4d72f9af4d3fcb386bfd25ac9c5615b9c9f4b4c8fa9e4830edd)
(br 106
(pk 7 26 0x1ffc53b4ea33a570191ec570b5ecbb5b4acd73045dac5d5dc8f04835d055131a73721cf239b28db8be9a29506c8f93bceafdf11bc4b6ba577f16bc3ad698258667277a1e0fff9e552a8da41f51b4ad974da4d3534b2d02705071d4dadb4b6d60f8cb7fa8d644c453ab6ed67277b99041f07d0e989638a2b65d5ad266cb787f4410ff9b1a2598dc37ca6c5d25e8b)
(br 96
(pk 8 22 0x16a7349ac5410fe9a558241fd1349cc3ef1511f2d66f1ce9b1047ef5d0c9a1bc19d301ab0d7a87a88f8ac36cb15ce96be68b2ac85f7c7160f9443d0e2cb1554b144d4dd54253b987345a23990bef9ae428a71732571589d5af3f2b09e10cdfef8279bd9a7323dfcaaebf6ac42ad5588ba69708d04c865280ce6aafd8eb79cedc0fd553bbc608e623a17909d4ec38ce461359ac5a5ad37f92f5609c4de6719b4d6f2694a968c7f4755d34e6d7c389099b5653b9516bfaa51295e5a426e6bf7d2d0dec5c10a1e13c3087e32539e64ee2a8b7439bc82247a154bee860f7a7268f89d6e12addd)
(pk 8 31 0x4dbf5a5d27387d64d30fc1376a93e0b02f2c24e215803d5527f38a1eb58f83f919de0b213df109647d8e73fd62c0f77392e07f4d384b07f0d8baeaee0c7487d7c4225bc8b218b8c13c8ac49649eb8be56f5dc567333f960fd5349fdc515aee4d64612d71089816b2bba08c4d7695bdc53986f2fe98b7c8cffba58a520f7694fecd05415b89a83fa7ca7a847fc720d7441f4bf6c8b7794179e986282262d678cc65d7eb325f61d5fb0fe08f0dfa715f969d0cfbd30f97a8273aeec8d56ba26894d8af6e72423d3a732715cedd5161bd772f8c43e69a72a9393ec30ec3c134ae34343d8d639ce1a329aba1abab14be74d76eb4c26270b0e8f4d3652d51cdeab)))))
(br 167
(br 117
(pk 7 18 0x1f55d7ecd2fc26858e0f7fcd2871ff13229dc1eb3e3dbfcaee4c766a6a11afdfeb79e6e5fcea1e9fc737f9b828f6e47f1bb5cffb589d6f470ef5af6b58070f7e7a4165762c6218893cfa83e3d10ebcbd5f19e25deb78ec11573cb667dacd796e899eef20a9431121895d18132a89ff2fc2b358e15d6dfc63df9dcaa52232b407f6d08a5a263bd8d78ef9c1fb)
(br 201
(pk 7 25 0x21c9b6cd4f7a203f0d03a1d8b950063f192d7af2b4c49df025ded6bbc7ef9df3cbb8907d0ebb96ab6c855d578a316543b56fc8422643b91f6d7be43ebd2d0baf3cf31c68612ff544274ad3935849adfe7f7045673b4c89d9b673)
(pk 9 30 0x7ce2e906a25a0718aad37ba193e77a8c8705e19e42b61dcdd0ce5f23baaf3158161acbdead991e690e1dd7be2fb15ba1a0743cef27d8679b2e103df31fc7d8e7fab59a79fe82b1ef4299cf01ead3cd48ee84cf1b95c627f51e3431a0f3e8ee3b45b579b5e451dd9a66d681653242a2427a8c14ad7f7c954135f055ec0e7ffe87777c38250ff6798ed4a799e7f6ad3a7e8ec3bd68c6ffa11896ffb2955a3dc8a55ca916619fc6cbffaf4614d56f3ff49d22875c5fd0ec77e41d5f950967d5167ee795a9f0e89b3045f568c56acf24d6f29596391497399fd463b2d209fc826ec710e93c8c9713b3ce61193bff9c92e2b1f066415b1cbf4c47387a5a52917a8423abe6b8766f55831df825b3e9ef9fcffad2b6d546276799e3a5bbbe2c3a1d826b9de7934d507d2ec9be45634bfaf98746209dfb3fcfecd694e4149751d589c7f2314ed107c773c2af1a3ea2cdbea33c1557042c5bec8a5a582e1397dfe8693aeabea396814974b5faa30e14a24cc56b8224fd79b3cf38746292ed32cdb63476ee33eef8bae84252528c4756c6867322bed2abb89c451f0ee7fd57322b18b5f46a2cf73871a23b7b)))
(br 163
(pk 9 28 0xf01babeeba0b5539bcc9abe9ebe40301b596ddb9faf3175ccbe59ac592ecf05934e6b77f2ba02e43aae95e3fa3bccfabee2aee8767b2dd4235cd24d35fffaaa3f81b5e471860dbf35f51b163febdc9faabb730cb701536b03b9757c1405f20eff4fa0fb9732b2ea3a477198be079fcaf82715f6cf0f91caebfb9cae8906c9a5aec9583b89dd1fac3d2b7596727df3fcd283de53e9f2046642edacb5da9860d9f596378d2e1ad6cb1993984edb3f56e5612218d696ab9cc95d9add43c24971dc56848255a0d747f7db3ce41bb242035b4aeea645f9695b68c2b1ac02abaeb167df7be0affd8d5925d467f43d457ad79575d7571441c6d3457aaa3dd9e7d0760adb47398367787dea552b678a993b8eee9047673268eee2807fc431d4b59e1f7a91ff435807feafad4364b8ac395fae8e8af67bec8462731deee6e2ba1453272a37142997f7dbca3130ce9cc9743c55078e9c9061c9f189ae930e8d9de00c10f50e429bd0f18f5678fd1b8294b3c0f2ad0f5d046771ca1c6c2990da395d4f87dc30fa45c17da1ed78f9065a06eae83cfa26a392e7f7147720f937d83f9e8784d87969ae10a6ebcef1d07c6ccf3139ddc1d824dc58ace795)
(br 179
(br 191
(pk 8 24 0x3fe0acca3dd5607a7b18a69408cbb6f396a6405664ee1890416cf7532e8ede39f4d8f362d67f3bb1d5603fa4da09f45f7eba9155556ff39d46cf235968694c31db79ddd7fc24a54b736c3eb20b0bb0487fd77ce56640652a5a8f7559fe7df32314825dae8048a9b04bfee88707bf5863669848bf641f5e8fea56981e3fe97dc12c904f871fc06427415e9b9c1dc467202d4cbcd18a639e2796bc063e8ac87740ee23f3618dfc813a63bb23619ff1a2fc772c2e296ab68f103dec0927d0f04b3a416dd03dd4b7a6f4c0fd9c32316ba17eccb6d49b731d66d2d6e9c2a50ee26fd27)
(br 95
(pk 6 20 0xa5124595e07add0e03f4c2de479e7cb3cb7e526fcdb7e8b6745bae9c2f61efe56e9bb143e8756fcc69bf66f1d4d0bfe6366e9ba3670bdb1d36fe17f847545b3cf24996ec89b8d)
(pk 9 27 0x28c62cdce70def93de99d56f0fb3f752d61857d1987e677a1dd5af18b8ac6936e2d8a39da5ecdd4d0dca887fc9ee7bd33ebf4162aa4dba21d46d267e1be4fa0d507059ba7faa0f56c952bda73dc8278e84c10d669d742d80af56b75634f6fd26a1dc51ec7c24fad38238b9c4dc58f995255ff74d78ec3c833615e62759682e32188fa1f3c89dfa9b518496da6c8e709cfe7422faa5a7552a1c01f4d6b2db1dcdc11786378234ba50e0fb8805c90a1ea30eee73fcdc7f0347b83c417f39d6b03e54270ee6e8d408ffcc99dfe8750462739e4f2fe8f269b2b6274b5d46c15f053669b2ea06b4613b9c2767c5bd32083c07b0c8b2b6cb4b7bcbfb5d1e5d50e07b74708dff9fd6445a5a67c1b5ae080f952d6e2753ed6f82c3413c131db9c42a37f94a875bd5003b888d4ec3b7f02ffc87f4fa0ff47fa5e96c357c9cc850f754decdb0263327df00e358fbfa735fadec9b1c191cf5639d05c543a6ffbff10e36fbae8ffba2714679fd4396ec89a1b1ddd0d37b36dc5593996dd58b397cb765451beedf3616fff70febb6c30fbffeab372df6e26d92dcfa969fb04a300cde6cfd5580ce6fb43e54a328cddcb744e757fa96d65d5f)))
(pk 9 30 0x87597d8ba6b0d6974151229f67d5509f9058460c856cf9fc378bf3666ddbcb24e1de04130654a2149522b9c9b055200dbff41fedebe1f4e706aaae4243ef500b875e31659af1b99f18476127fc69fa0659ff3f46f3fd0e7239c370b2ccf9ce4b89efcff397ea90e75f0a3ae9959658d0579b0c3b393e96ffd39d8b1bab31abf1cffa7f4b4765f8184e1bc3efd023f92e1912efd0d6d77dff82ffffe91419019745f17fa8be82a53c81ffdd23fede5d0bafd2b2fe5a125fb91a61b25c8e6b3a34cfb8d370fa2f816180c45bfd64f658437a27d9843781e738accf86e5dd782467c46bd5f93e149b53a501e69d93caaba9155782c8e9b013d99f6bc74b6f1682b567e393655dad7efb0e41e8c54d81159f674f34dd10d97e5f76d2e28812730c0f51516969262fd193604d24f64a3288155b9c9b3a94a52970a03ca5679de7f1891c361fe086d668ce7752e8a2be5df1f4c559569518a4db678e96b01035a3759b33caf59158931da576ca4040f7bcd)))))
(br 159
(br 106
(pk 7 27 0xc69da0cfe0b04d72699da6bd1a677f44da44d4e8744bc682d4a15b1a19b0c1d575ae5a0593658b03c0fc11b2b54e9f06dfae283dc5d1dbcdf296b5e6570896bd61b4e8b5515a577706e8c07d1)
(br 91
(pk 9 31 0x11ac8ddb3bd969501aa94a529267dd3747ac302c4b4c638d9baef00e54147f1ea5ad356c127ae203d4e11df9db2ffeed612d12feba9b3930c9e97cefdd02776091abf20b8857544d555fbcc8acb09a217f75ef5f9def7c4d6e81df1f7de904a4bc8cb4e25c57dd832b5378580fd342189f6ae795a84c8eaea6d6b3887a729699d246ed3cf9edb841467ad066bd79b2d6a4705a107122e9e08874c3883c7f451acf344cd0f4fefb1ff482da707cf80363ad630afda55efd94e457ca1e73694e267c6f6992e729b06c16710de840b1e97abe0584c935c82567beaa79c69ba2b862570c47f482e9d9190612c47866e82ef45bc0bbba61e5f87d27995196bc62950512c4c0fe93487e0c6232e133cda9ba5e95dfd629596b1fe095d4a20bbc49065f134ae167435298662e650f159ae4ba4cd20f03dbf67510ceff2d186fe3604707a76458ba586ed8289667c8ac8d54cea2cc6987052d33aabb6fb1f7539d2467d0b4c8224d33798d2b29de40fe28843d5149418acd75533bcd4ee2b4cf37704c32d08dbedd545557a8d097982d37a5a4539b4cb36ffd)
(pk 9 27 0x573df0f7c97747be0f5b907a83ce555a5c555ad6b75e90b28cb6a799655e6f1db42b59c92f5a0b4d9e682ab7155ab25965123fa39ba7f0aaac834ead5a91e547cacd3bb70625c3744b28940fb2829682ae2b7238500f0a397f0923d1096ba109e507e3ade82ad2b41aabaeec6ad676ebaeafb375e46c1de8774f7ccaae92efb3cb8a4faad4f8b06c8d47df0bfa1cef7a8b5eab4651893c8838d4256f55eb16652b6d4ad8338915565f694b5a6f371417862cfeaad45e6469fa830993449b1addb2b6cfe474da29fa038e505faed91c36b7635374f208a966fc2974a49947bf44247fdd2396b2a1b67c217139295b8cefeabcc966bafb2cb1d8d4925c2a5fcd8af6b2cd748e4da906fed97772b77e91b6f2d55d1166c15c7395b91670b1a32382c6d90da5ac77d908517d5d799074927c874afc471e849e78d06eee5169aa052ffd9268b6184d9241e933ee81564a2c2b24671b4b79913e73b0d44ef516250bf927)))
(pk 8 29 0x519b94a4b5ecb55bfcef28c84435aabc13920892be3b669d54ce06e0a7c82f215e0f99ce498311927daf3bc1ea779a0cf24d47084ef6360e19045292c8c3e3a7f5dbcdfb64857723e928d0e938b31a1b12968f3d4160dfca7c80f1d82b77f82d4bcca3a704d468d208f99f0faf2811340f35de6f2ad5935397ec9feaae732ca3aa67e2dc9fe3acd5daaa9d6e1f519bf874e866e023bcc5072d6e7fbdd09ffd39209d375fdc2c359a25916b870e9567bec5793e3aa2a36905b1682ab5d))))))))
(br 156
(br 135
(br 174
(br 123
(pk 8 20 0x1e6222b67aaaed0487c60ade7f16797b07a401fd051dc03935390aba02fddd914f6f228c0abe25c1abb660368b1b3d27aeda4fb79b78fd5580d2581794aa8d760322accec4b91c42ca3b885ccf76a2f10c13bc5e23062bd6f5dc62033060648d5631d8e8045f9e6393ca346055a90655065ac4f26da1c77d23e21dccdbbf545832e2a8ce4f64500aaeba2fb583e0fe332a8944bca2f6a7a6f1df9e06dacfb25814099e2b5187944f6b5bc877420f91045b9ffb390573becb46465c8469f3e73f8ea88a2f69818f2ef5ac1f0d07c09ddd)
(br 183
(pk 1 0 0xa3)
(br 105
(pk 8 22 0x91260d55694aa497cca9a22029162eaa956fe1f32b2c75a60c1742057b08a0d193da9ee422062bafb1d12923b5bc6153d7a2587d7ed37626e78f392124556d5167db2a54e4fb0abd0ec08f334cb89d5eab6a8b22cf6051ddd815768774920d16d7712743dda20c4ef45e23c4b6bbab69269eff6fd3f56ecaab27b8f4e5a67b790a72174924dde24efa7b96d8d445bf58d53c7545ef175c5465768387)
(pk 9 29 0xd72ce2028cbcd7f756dababd0f4141a7f24dc501a5f0af3f8f96d6b46d31d39aa8c6882dd1d12b43c7f653bd7d2baa2dd925549798ee3b1d12c68399283175e518aec8ae2926adb63b01798ab0bd7476bb5ba9c741ab8b9320efa4de258b1c97d7ec5c3ca3bd28ee9104a8eaf03d2f8ee5b221f1fd770667e93994d8717cddc9ad6451bbf6057724d256daaf5587a873dbc804fb5b635c51df663f8f9a577214d24c241a5a87a3c98b4c873cd231714e4057d095161f24c1a0fd1cde5ad9306b1ae2acc3e028a2df3f740915e3da25987d7d096e8361e00cbec9b74e885cad639fe849e604b168807e5951cdec5b614042eb7aaf5788ff545fb5376071366f3764f1373de56992dbc5de89a3bde4773d96db16c6b8a931fd1c2f8b80cfee45f3c80d46e205d7c93174f345c3e3))))
(br 138
(pk 8 30 0x106df182a156f75171d7f8ec7b41b58c6a77b72538987ae2904f70e0e2e5ed3e63fd694dd63032df2c02b1de8b9fc8e4f994e6b59c84da5018ebf6899ac6a6691ee497c7d539cd96472ded6ff4f4e57d757e87ae29fd0e773ca039e6789555243e390187ae8cfdd2f37596be9feec055fee87a65868be6a39ab0f6bb823b1797d7ec999f2358d50389406b787aae95438c3c1723165b1956044187b5aee0f809c4a6b700bdad7443fb9574b3fd5b808fef62f659dca2dd2897cd63c0243e321f3d3515a08bd4524b6dd79)
(br 198
(br 172
(pk 8 25 0x24888875673059fe63a66ee9fb7aa2a319a6878c721dff63c87792ae3dc9ee27eac0cb31dd8c0509e69a21f259f0fc5bdd17a3c0524c6f2a376fec6b0860b18f3f6e2a8cf62f6343f66d13ceac1864aee44485e7dfedd8b6ff4f3ff114c9adb5c359430d7762ac0d8c75cb3422d59f8e6fd799c5c68f1f99a50d9319f727f9d9dc3f0ed8ffc82250ea2657e98e8d1ff6391ccd6f64796cbe9c2fcb)
(br 176
(pk 8 30 0x41754649a79d55eb9fdd5dcf31f2f96ba62b5b6132d7494f4449539ba777be5f695ddfa0373e758d438871294b75d4237ac965f9893e6c597d7aa73a53d1223ee9c93db39bf492777929c53111273693c96c9919af3a73affa9f0a629dd6bbab6c4c88b2c2ea39e105d5e7495993fdd27d8d517b5187b197218191f1df66523db35fe0327c8e578f63b96c278a1edcc99148fa01a37f59609eb8b379bfeddd4b74d238d6edb2d4f1905ba736342f762356652bb111ce3d21d047d03877793dc78ab39bf50eb3519cb3ceec6358fa477144ca7a5f47bfd9aeb81)
(pk 9 38 0x29c2688c2a7ad5458ac4c8171b1ad28d6477b1d9f7d4fec99563c44bbfd679e7e2aac0abb691d1dbee49268c7b6364cee3ddba1cc6844f3dd51b1a3cf235b2677295123bfc3f0a87026e9ed76a7292f091af4264d3f808ec5cbb3f29c297aa4a75dbbca7a31ef18f76e62dd4e6ff478bcfe359dc89f3dd2788e0bfa1f91fcc195bc7c2cc9dcfd6f1ad1e4f9e414a57c7b10d45ce05c03f625376887a225153e3f8aa804f665dc5519fcf28719f5f39dfe59febce012f064a6fc057b0f7e63ab507b0687694f4fe5ad1a88f78c83bbbfc83fd08b2a14f2afe9c7cbda93f39cf23de4c9f5b23cf222a23f85518f79e5ec5b4f73fd114c5abb78c66a467e9f4e29de477755196d6add1fe2c2f3a4f4773f82fe8aa55a2f6c5ab69e5a55bc75facbc616c2e7eab66a88894bf408517ba726b2d26edc88fa71caedfaf3b26521517031e68f05ab53)))
(br 194
(pk 8 24 0x5d566929522eac9bed976b552d6f23cb998c854cfbb700b199f725745b4ca135fadce6c68ec052e2db3cbcbe8eeec21d6d041ee37bd76fb32a0eba2e5acb5ba911f45eb739d11fa05567ca17157665519a82e14f19e48576c68baeb6b4d59fa4c602795dbf8c9febcc4307b665afab4948bc9eee72ba3e468e75afecfd533f5cc14fd0ba121d9365beda4b58fddc79f642020a79750bd6f741700cc8d5c926a8d5dbca27dfec6a124e924ee8753dcfd309091437bc82e438c928f391f05cb5a0e36e9ba844214fff61ada54d4e4fefb2fa7)
(br 173
(pk 0 0 0x0)
(br 190
(pk 9 29 0xcf33d05de492249a35dcf39ff1a1c8779213f23bfd1ec6ad5460be3875dc622515b2c41add128bf8b724a3057d17a0fec22e9249833d483495dc844b5f4b6119260c94acc87a330817831bc2273279ce79025850bc11042ad9e4a5660eff252a78c4763f0bc198d76d57b4c760aca5164d6a1767ca25e7389ae9cc2f79edc2d8ec4a8c3bdd0f25b33e27198efa0febc47f320e34ddcf31d116cbca2e66323c38863d7f6b0fcc70ef3914dd9243df4c6f212157ef8d6c991d56737fa3d2e3c82e559f82c131b34835d7bcee1f9169bc694fc2eb70fad6b5159282eb7396edf817831e3cb3e2fe897817827387cddbf65048fce4f20b243fa3209e4b6057f25e1c1f33e9265159d61d478d1fdcdec7fd74761f51949ce2192e3ad7488778c65795b9e7cd0d6ab724273fd3cedd5102966a35b0b935c525ca3dd927edf4725e0517bf8cf83515f4fedd8251a8c79964d517c8ad045e3f2dbc8418fe55feedc1635ba9bcdd25519fa74053fa241f1411978b76a739bb8c5618bc890fe258c5e8f635ec14c18adbac6b37e48e0cdfe309e426cf637e92e8f4335)
(pk 7 20 0x5fe7748e39b9c5ea7bceff1dadcff5b8ec6b5a8bc1aa1d7709b596bc9e31dc2611877b709235478232f065d725cef0ec2b4b6f2d63fbf7e9fcd339eba210ff192e733f8284d7e8747b4ab75553)))))))
(br 151
(br 190
(pk 9 32 0x8f0f61bc670afa87173bc4596ddb65e396a3c74ca477f91e156f326f232fe82e241b2275c6a8c2dd585875a6ea1b0910e372d51ab879064a57d59afb3c74244479498beb6c6d9ae82b121d9d2ba7e0b635fa5e59678d6873ca3c9a577a9cce28434c897c8e1db1673bca3632b3fcc1b7f3fff4f35d17d5e4873bca122dbc8fd7702cf2d2aac26bf470bf246cf75d6bceb8c3a44f79ef168f269387e5b2b8c48e2f0bac9954692d78ae57ba392109a17ba797ce6ed1b1a1b13826c825ba5ec993d7b1ca384dc62ffd00b725efe398f03acffd3935cf71e647ba924d04c9c25e4c61b478d61711879a92a22633de7b1a5752d26c3bab74cf1204d7416dd5bb34fceafe6ea5cc7fa0880eba5756dc51f9150ea305bf4fe5f5925d9ab72bc93e56f39bc803bd8f9b)
(br 138
(pk 7 23 0x1e6b2be9f5648e9b55bce7f0f57d79ba94f0eb78b8f62dc5dceb784dfa0379d978cc69b79dd44a133f9f95616798f71e3617c92fbfca634aeec6499ce3c45b4192d86ba88717922505d74a74979)
(br 169
(pk 6 15 0xd61f9ba12aeb523a7a27591d9564ae76ed3c53e7f6ea8997bc76d2c786313d572febbb8b8535)
(br 175
(pk 6 27 0x69ffc67943a8c16bebf41bf91782a15bc44763aa65b5db3cc621bb1d82ee8a6fe166fdb75dbfc6b7c828ec8a922b7bc44d74aaad4cb62f6374c2fbf036e22eaea6d35)
(pk 9 36 0x9538b3faab292292e5b39b3414ae47aa91fe506437767edbb84a6161598e74ee1aaf94f524565b5184ac86c8f59492247ee85854d5c13668f14367bce4576c5b69e79234b0a7af92bb74365b398b6e7c653bf44ea7acaefb34aec60bee9cc53693c89f844f6ee48e4a6be6359e99d4253ac89cab175994c071caecc4215379978f2dd82e5e572979ca77e5d82b4d4e17c68ec1adcdf6ab5188bce4d3286c4d79a2b4d6e3b59afc8e2f05ff711cbf98c14a75d4d4468e6177eade0a3b2db8ba94f256e2157699bbfe2f5f4fe2d472b68f5f91c89ceb7d744759c695d21136c938ab46aba2da55e4c9a165dac9769727cfe4d39adc8ee2ade2f2ba3d4f10eee587f0ac5d93ae89de6712dbaa9e0d4e76e8d91e43a153ade5b136c89d7ff629d09cd7eb78b6733f92e2e1b26acadf18430eb3139495d109ff5d5bfbce60a3b1d9243de854e76e95c72735b9feaafd6f5327b9fc9ef4e3ab78c21bc430edc325e47f24c386c4d631ad0e1611250bf755556a710e8d8f658270eee8be4b1a3d8d2c21339ca4b3bd4335031f67c8aade39e9f5d0657e79235babb9b)))))
(br 123
(br 167
(br 146
(pk 8 27 0x16f87aa3d39d8c2a3a2520ca94b88e364ab259577e2ac4c35c806611ca55761533e2da03290989625425b68d35c09fefd96b2f0e5d56a738fabf09d591c5edd5745b5f63091a771d94639872110fdab9f642e664c776316d11a88a10a1293db306adebb3ef8bdfc470bc960647cab460325eca22753b82197b907c457776eacab825ffbca3f104d097f4f0070e471d5fb18ece6ddb58195bce5baf88fe4b69593055737)
(br 174
(pk 8 26 0xa26470ee283554c7d4ca3b0a87184ab132d71b4a17f6c3a84ebef3ab1a1d55c9ecbd89e3e6963d8432f37816ec1f55e1d953ae35d8bc321f4760375c99d51a0d0ceebb3bc762b068c4a7c118519f8839b31f399ec1565461dd239bb2340a1904cb356a35167df065776f1cf2643a13c4143da9ec5e73591dd76a2c4ea34db510347547279f181f9f34954adba57f6a227780a1ad1909e1d8724fa2d038cb37bde4b19474a78e92de43bd0eedacdefab49eb53cb1aec9be8c12e0851dea37db287d574f12aa086405c6e65de7814e9db510b88e14797343773a92aa34380c75c9ec5e30dac1ad640681c5d391175694e61ddbcbc46a1164eca88d48e2f1dd13cef5f9615afed8cf7bd81484225e7b3ac111f1d1dd)
(br 198
(pk 9 28 0xbc398556f57018980705ce6571885fd461297c92e8cdfaee3ca1d557ffa21f8a308b6bed6446179115cee7e95e09ff69e0bd19fc62ff4ed8bc5c2a7b683376178ee141717afd4f14fed8f94bd82a41091b99dcd61d23b1957f42a0b9dc4cf93287ca6eac13d661be1c35961132d856639a35569e854a60bddbf4b32f2b94c4f15494a489d489e77117794f7b27c6313398650fd85d6aaa7331a97c4c6ae31167fb048711a0e7b685713ab00e3b2ac88859f5bc1927cef5f8bcf60be61db45c3bfe9fa0a7b523b3980cf22da4f846b7e943b8b2a35143b1ba9dc82a2a79ad2d0d63511233072deae67cfc6663375d46253dc515e7f33f67578b696860f76121a2796686a8cf88cc119e940d08cc7b89ef314cf846521f39c072d6065ae0710aa947a87cb36b29e9f2df4608ccab13c03b4b0e4a63512734a2f2d6b78beab265581909e62a939de401ca6293794b3e4db1381b65d51948cd26bb81ad19ceb3bf3e26c2b0acca5ba2f9d0aa8ce707c06f3a214d9d5138bb9)
(pk 7 26 0x612ba2e1a7e9dff667c17427d9882f7e3ec34ecfb7b2fcbc42232ccd40dd29fce555c56c2dd5dd9f3dc789ceb37eade55a9326e63b2d6875717b0f760a128b9047c235cfad626843fa34bc55e4c14ef16d69750fadeb30b988e6573bca4a7bf9eda2f050466f2118a6845227f6060b8bc84e47304fed2bf513b89321c943eb591))))
(br 159
(pk 8 30 0x3f42f378d59068a2f7431d3bca5e7aa256c22daf3a279de3a439142b7fd2d77ed2b8a6d5d2fe6a3880e184d65ad9f3f4851a38a1b695b09a4b5d5e86219556f1152ea1c7cc7c16779ceb31c6f7f40c2166dfe80717b7536ae8de0f8e3073cababb058075bd7ab769462ae2cc27fab7806e6574d828bd5d76c63f624c85f7963b08f55fabbaca0e2b08d43057e5ad4f9b4d4225e3110d74d7bb6b338b7e2f189deaeb4a46add961ecb4d79d938fd5ac8284622273664b2eca7bf4a781953c54828d7108cb7b31c40cb372f914d741508c412a1227dbf44ac991add658c4ba5759f14fab5b9c6de64c07398bc51e4efcbb415700e6c31d52386d07694ae731880c8da7b9c760f)
(br 171
(br 174
(pk 8 27 0x1ed13e30e3b697db18ba018551927a10e6de4b1d57e2702c62e0bc190e0ab7bc835bca0d6b21d0ed305591d92f27f2312d79e3cdbd4487b35b62eaab496746420ede5a7562110850c9f6427dad637d4fd59a0cac41e1c56aad2031d96614f243f52f3a915f06b25dd906572159558260477ade5e1df19a4ec35958060944eba5762b018ed064f31a1dcfaac76bb3bdb2e822e0d69b601c9e59823e8bcef0a21e8911f)
(pk 9 29 0x550bc3bfb594383d4213909ce1bc5e2b79030ef7c45c7c098ba8d65a50ecb53d056b76c761a7f12cf900d36ab7f02b04d79d8b8c59dfd3f415175aefcf93b85797ebe4e34eeecf49e0d4d39539d6f15ec61cdfbe4f6d7d124f51b243e2cfd793e4545dfa939f428b2ceeea65d9e1bc83bf3a989e5db0ee4e5e7e8c9df8545c17b3138bcac93c275140e0f8bf522043b9fc56d0ee61b3398abf172460f80e01523b6b96c28c8e6a8a202151894b3d55190d133cd7767c0af9bc9d43e5206011ded65527129557a027782d771598f3dd44b09de72e5a7c7a97c775b63e82a4f40ff2d7ade0770e2b036b1fcba3132cef5dc5f8759a0e25913eeab3ccf99e5ea33ef485f7652013bd0474c66a355678bad267d6f12c0652b3659d7ec5c2b3ae985df15db3c45776913b2e6f00b9c2b81050bbf484a49f019af471f7199632d7f26fb01b20f))
(br 183
(br 161
(pk 8 23 0x711ecf373451975184ae7941ade3a39cb21d446146596678ef9b39439268c86894cfd31155c74d87a9e4ea4e04d292617fd1fab3713efbaa107c7355ba4f773b166cbbc9667506b7967a47b57d78279b390d7fa44277e8291af339753fb2c43f63ce2c7609e6d5d7c2f89c860149cd5bb2bf17e8087a1f33d3be8ca6f21aa99e83691121b31a4860d1debcf61d77819a0c9665d19076433be12d09e63375518307ef41f51228995bad46d9e2ff99d66f5170e513bcb3d287473a83e6cbbbe1ccfaa06aab44dd7b1df7ee4468774de4dc43b90d91aa31167b2dfa5734fa91d2799eebba1be927ccf739260f)
(pk 9 26 0x3b6b791c02598721f3cf223dacb759d5374183787fd2cc06d285e6c9f02e4b4683265a91ba056b7b2d6e7074dd06872911ba7762cc76d67f01a4c16014dcf6475da5af3b74865335254f6bb63559714a4373a830a8f2fe8726bfa43dacaa87019de0f3ed6b013dba9fdce0baabba9527518219b8cfdaf482cb5a0e0dfd67f54672dd1fab790cecdc3efd8fdd28727ce6545af3eb699f3f51a498054a5a0bb88461b818061638b9d7caa393acf069fc0f4d93e96bec6138b2d46b7290b9ce01ee96f6b05d9df887b30bfe6433cd2639aa7396f6b1ed553505ac93d106f9eeaaab76e96ba2389290ecf2586e8e52053bc761bd95b96ae243ba80c05c8166c4e251f3750e0c894a59605ef5c56bbb2ec4e0293149661e6a5acd37e9bbca46b16dd58a11a6a849a8591))
(br 187
(br 146
(pk 6 14 0x2ebf01ac81a1ebed9603513a3b51bf1d937fa42468087d0cac8f946a457e8ec369b3a1d2f47dfa56512c9661d6e43226e51132fd3282e5d1ada4ee2115)
(pk 9 27 0x34afa08ad54258b8ba4500e03fd2ab8a41bf564741cc5bb9ac084bfb5f106e29ac2597cfab206eebaa8ebc3e9f6beb2ea1a8427dde08bf7eadc269eeddf8958be598be3a4b39bf006fddb7d9f41d25915040728fc493f9f2fcbe192ac5fb751ac81725ddd0456ed80c4ccb90e25aaa8ac91373f40548013bfd01a4c2ac32b35a87aeaed9de731f4dd08fd75174b5963b399c5367708cfdaacde27df76c3a4b228ac0425d94390eef2df040ccf73701a9ba11f1f21722aac845d15adc361f4ec8e12c884609ba5a5249b76db00c04540353a3b26e0c3b1d022b0ae09b8bffa3e4dd094926155726cfd02e71a5bf1d85dcf9ce0560974264eeb6dec0f80dcf9f7c1f25846eefb13de8ac86cfa0bc39b9ede704d09492673856ecab667386f2c21b6976daf158d6155b62e01d7652fd02e041dcbeff973526c5601d6d8548dd282a23e63fa6c0c9bfb08a11c5660a81898267502cb0655c2b11613cb30fc38c474c755ba0687e88561f6e8e8ed7c5fea0ed99ae2b5575d2438090bf42ea3f1035f63b55210b91abfd971047c9ad98ec6277888420755d76137bd))
(pk 9 27 0x6e80f6eb4b2dc52ca1d8caba67d39cb7bc8ea7727d78b5acb3cfa579b2eaa591f31062373d0ef3667b4c7564f22705b8a87bf09c37b5c135eb29b295fa0bf877fd0ee0d9cc4e793febd261ccdd4f3c94895aa7d65ad6499af34dcc1efdbb20aa9de421f51b49c479273cbfa310de658b9fc540129174d8facb26f2735e777b16f79e09e5f6a33bd8d0e5af8a4faac8d47960ac9e462f3139fd2638bd80807854e4fe17f2806de81c665563751df8066cfd3e976e71c556fb13b49ec2e791bd50fa07bf50958370d5c509e86ae865db70efaf0589c370ba02e78c3bfbc376ec18845ccf7f3f4fe746ea5a4fb4a72033ca9e02ed8eb987db982cee03295580939cfc38c4fef78fbf228d8d077db49e4dc62ab3f47d03c06527df5584667d6b53d09d45d3cfc8d97a0bade0318be56add3f5e57ad334c773cdc7f5afcc4f64010fb7e6e7252b5b9f08c0651d543c0284420f33e1de5a5fb9cd8fa6b09bce1f694078167bdef32d6f397556033996f5ae6c377f0f9795580cdc3f64bf1bcb580e55fe8770b0e876a9392aa4d24df5173b2de170075b9fc86abe4ac029b155f))))))
(br 119
(br 174
(br 171
(pk 8 23 0x36f7eafdfe1dc5d7d053b65dad5de51958233e8d7d63718ef517fb187d7bf2515ac75196361cf28dafa8aaf679def29aebb69b16314f74658c3eb60f4be62fe6070ef825ac3a6d8c6891adb4d7e0afd67b902a398bbb55e0539c61b9bc822402bb3b31616c0c12281fd79f6d0afed9afb5104f778367482241faa0faf8794c307180513c2bc7c036b4401a0a8fc9cb4a00c9303f13e5de84023bcf3b6cf49bb0363b0faee47316b6498204b53a5ffe9fb7641a30fd4753a1b43bf41ba2491ce98ecd70f80d456c2751aa0d853e51cd3af128e784df96d2f512050f477a334eecbc4987cf7a0832b5a9ea2bb2889925b0280f18e9256a625dc3d9)
(br 167
(pk 5 12 0x47794ea5fc501b3d057d64eda151aec823a8a6ea0aac1a852d78c3b89)
(pk 9 26 0x17c36764701a1c3b8d0da0e4b8a2b27a87a21251d78ba7e9376af9453f6ec83a300c76bf3897f766efe7b9a6747783c2fbd248fa1e03fa9d4d3179dfdf20e32211796ff4b79bc8312c6c3ae2ba984fbd27bd10fa39d4a39377248ead55557a1e1e87d7ebd75be9362f515dc49d4e224606ed92e9aadd564d9d91d770e14019361db1b242af91ddb02ee96ba61205a22566f26b6cfa34c92bfd44e1b09d1c9ef454669b9095dbdf232262b745ef28fa26fdd2fa0876616956ab753e4f9877f563436b6d0ee282f9ab7546ea43d591a55f962fa127b86a125ee9850c6afbca875ac8aa784c92d74cd73a22cdff9448395124bd6c95be87c0a362fc3927c14de2dee8ed91361325d45d6bf3c0be4335cd8bfdb2fae421a5d6e75471594737904314378cdd3a80cf4036af8a1c826b2085377f7c83053e90e02c6bcce2b70efe5f17ebfc6b63c596a49678ec4b5f40b74832ba605698eb7632416eb920d59258d4aa6c0a2e72b78ed55babe598766d44b6715ba0c36490d6761e94429260dbabe4adf418a8c8715f3a8db1b0e6ee7979ba452321507464d82893f)))
(br 146
(pk 9 29 0x2381582f7bb667eac715387113fe93efff3397c96c2a5f0542b78a743ba06c4e84eadc117cc1b3aa6cf69a8cb70a7e11d6e52a70da8a9aee82b7a557d2d9af8cff6e8bcee1dc71c9df85a82a9c910c4580764cd7030bc5d960205e887f2565ba520becc15080d9e83363b069d5d582a1c7a2716e0a6dc96f118ec11c0f257d0649b4579c26250109351020b904f8707b9655f9fa82af2bce3b5f4190101949781405cb76c5e919c9635f42687128f11d83346014bc5ba3065e751cb64d03a1c2625aa750ef266100d0e23f5558068ca4788066117aaa1318eef78bd9e5b492934ec8926c85ef411d84a996f598bd3f5d05b5fe21adfa84c565cb6520566c999f157f22f28815fb93aa29f21252fd2de31748725c5e9b595bb34ec2bb961356a22b715e69e8eb3d8c8af38b6846c9adc4a1359b78e492074e21dd156e4fc39cb17adc7ecf09b1b750389683a1d3f6b)
(br 198
(pk 9 27 0x16fcd1dc2a0cbce29bceb6d642a5e1fd180c7617c2f0abbee4578ed46f2bcec5fe956f2b26cf064745e53470fa1fd3a1c06fd451ce9adc826efcbce1e8c2c591c9729948ed3dbb20b7493eac4e3e96e0e6ea7c95921720fa9ba2ab709cbd97e60be5e83e67708f4e3592e03235db750aadcb629fe96e77bbe0bd185553f3d305eec2f299323bceb8b7caefb3c3df73f2774532543acaf4ea134cd349412cb4d47cc2e84b63badc2f0abb9765353b8a3108d773acf1d8933c8a29a9c43fb24532649f019faa4235bd7eb3051dff8b6eaab7eaef87abf27c3ba63ccbd9a2dcf4d70f8ec5bab1dc1376033ce9c5bfd39921db4ffc53e29963b13aa8eedd5eb8abe5389f0ff5e839fa3f955ff988a3e79890fcee08a73bcf2d68c9225374bec9e620febceb6c4cbe47d4f6ac06bb2d9047f4eed956e475532f1d1dd4635c3dac1700c8eb78d6cb35ffc970dbce72d31d6086c6b3f4fce5a566aeecb35d4c473e96c436e31591dd460b8c0eee8bcfd56b77eade7217b755642f9bbe872f8ed3d7fb26470bc281)
(br 190
(pk 9 25 0x1a7359226e480d153d27b6546873757c3fff0ef044bbae3374ec179b1d79c1a97c26475aaf5fe0bf99dd3d0eabe7701ad65cd75591d3dfd16c6f26dd56651eeab7fa7a7e0eee53659894561b3f708e7a967a50de188f84c81949796b36b723b1a0764d7717158355bcb693d3794bff1a2fa091c7d3b2085c5e59e5fc822de7d596970a699a67fcd428937415feb77ea6cf7b1af376d561523b184a0713283795f22ecd421ac87b30ec9d8da666b9559ff0593238480ed62a658d04b17b54f417156696a84c690c9e55f6d7e2532c9592b52defbe49e84f16e6f126d45cb5a28c96b0e415af08529e1766afd8b2ccbef8ef1894312b3e24f51b9238178b2fb0536c0b1e515338bb5397fc94644a060b99f6a0d462beaf4195ac932951c0e6996f7266464c5c9219984016d74642c9ec5fe97d0ec915be4b681d37893260b3b1052a1b7246a0cafc93d6d44257ac64e6c22fd16bddb634ef1996782cf37eb1a1184c900d96e4fd0a07d6c92ef67b196b4416bd17107cd8d87144953b87b250e5e07b24823e139a1b2c19091b12a3086c9c5f6b144b6b5127cb1bca4e0b678178d43a1eb5d)
(pk 8 25 0x150eaeb2c5e65daca64129a9d5d5acae9ce4fa8a6b5ee882292523b3dd51ab7668d6729b57446b5c17cb1972994f6b16c5e4e128f858d70870f35166276eadd362942bb0bb3d9a2f197cb4387ea94e59a9eba873b764aed592a4c967fe2e88514439ab702ae1b32f03a6bf912ba8506b13aade766b59a9e63bfa178b6bf4ec9adbca755bb31aeacb79aedc2584a54e855667de7033c9d74a745174f39db356e1d978233fdf3142f14ff56e9b668ec9f6bcef1faa7351149c2a14dc2843b4bbf5775d1089d6b5b335a57faae9cc2418d64562de563403a9ed2adc6164c2f27538de16fe7c2daef23575aebccea85ba9a9f34e46bb64d855b8bc9)))))
(br 115
(br 159
(pk 9 34 0x98c2f908d66e201bc9f7c1900e67c4312ddb5f439e96eb4cffbe934fd527fb1add6994d9bcfec4e41127ef9cb7bce67ce2edbe44e4be69d5cdad96026e6a72f99f6e8af34e0afaf9b589c379fd5d0e8900e5af3b2d5c140d38dfb7f949cdb0a1e870691474d696b276b3c84612575fb848d9b1c8db4ab71967976c0c97538494f09105c37a599a331320d487552fbae2cef12625a7f4ebe57c954ba66b925c185f6878faabecd0eeb6e35b2c12ae1ded8b7ea4707ba57743c9cf313e347555e4db8257a771208d9a62ce095dfeedb74738969710dafa25b3e59854229eb710a1ecd7a1178a6fe9cacc193f4860abf79eef86f2cd9f7c8071acd704abb4a7c9392e411b3fb8a5a5af1ab79f84206cb068cb96f9e6aa30fb2ccc1c26ccaa7eeaedbe4b7272c2ff0508c064689669ba9a68741fb3cd36c82244b0de7d8f47167d3509ba1a1b06cab05fe45053fbf5a501b26468960d35cbabf2dc3682c9afd5d96aeade7307813fd13be415a6be81a21019c7ede50f8be237989ed67f21dc8849606e58844a8887840542fd095f9cc1e06cb4a779188d2073551d9)
(br 171
(br 87
(pk 7 19 0xd2aa2bdc27f05d279f7a43e1401e58ac1a93c2c42f2fd3ee8cf3dbc0d01b90c53e21ea658365a3d49e0b20ad68da659969a78b05fecfd34c5e071672d2b1d90e15d903d2a1b0326e6f39c1dc0fd4fd05bc8f24e39d441ebcacad8121da596aaa7a077ca6f3c9f1d37534df6772d65d2c864d376c05056d8fac68bab53ca12cd6b0da9e876342e3ba337)
(br 206
(pk 6 21 0x334e56a69d199f05afa6b9afcf01aa9a6f2c598d3e9a6565182e6f35ec5834d715f51e403d59ab305a8d3676678b93e2cc0a8926eb2d28d05d5a60b5b)
(pk 9 26 0x19e5dc7e16045d79d8d3ac39d75e3110e97d96f24ce41e02dce875541c498ef03d4a439c0d98163766851e26687cc23a8af03931080b0f773fd814cd021a8aa93051b0acc0f7ea8c0b9c3b5b317f61a750133f85f6bb99f1ee4f0992eb2560ae8967559ebb8dd6448eacf3d810986f0e42fb7927c1705c06cdfa1343cb74c0f78408c48a4bac8ed8d1d63541c57aa967edaf174f3a65b06eb72a635fccf1b0301ba4fe7a85cea3e52b324f668699ad285d542965771266fd85bea0651b3e1f9d93f04392182211db37a9485d03a6f11dce67c9f094b4f34e0f8086b3c9f98d030fd261b85d6b09d321f95e1fe6d89d7734a1bca484f24fbce13f306e2f6d8b08ec73815105e09272a293ca2e0c9c90d3814fb6331848e1201d393e7f009bd98369b3263ebdcb4171e69c9f4b54426c92a028bb4a5ae71840a26a2c17e86c8dd504ea3e4f9cac8460c926b59e4079a26f4579c39cd0c7a99a154416272d94810df5e0b98417968839a061dd38371f0f4b61364956bd6726538fde6de0124c3e3139c0f5180d44b6d201d516de417a71e52a259fb5)))
(br 167
(pk 8 29 0x17a7f07b6443faa7b35f143c0387708ee72391cdbdc8dc8a570db3df1163b1d0500ede0788f2a7d89764b78eed623d1b51fc1ab580fe4954f80310c7de79e59130407be68a421279bda6f7144ea2c6b36ce6415bea1f3e7048e7351e2cfd3e9f6e738af27d9e43b042c8723bfd6f2d92673bf47d66d9ccf245599699b639db6336fabcce7c71fb5f3ad110f083f579d449e6f3f2cf5a8e109b997df6b6c7b433f16c5327639d8a75473e92a6b81b559e790955ec8d931dad4f67db47eff98e2bf04ea1c7abeed6b3132b7904844ff9fe515f411f68c7091cfa3f7fe990e85a5a7d95c38c1d0afcfb7903dd)
(br 201
(pk 0 0 0x0)
(br 179
(pk 9 24 0x4d85ce4b0b26fb21175e55b69eb5e133887109bf407a6be93e72d2a364d96273fc2ed670bd96b2d3f4e2389fa543781e176bf16092fbf826f50fc1f38a750e026b1f457adc24f887c25fa03d74cfb1fad96e56017f3a8d92786e8d9ffe3e4e6a7b9f095a8ee98eed327f15e21d2a317e545f05229dcd812dfd0ebeafb2c2545a8c874990f578cb8af6796c5764dc1de1d72030d8ba6e9b67849add47fcd07472fe6e7e520fcbe6ea2d2acd09b585d164eba84ff8500ce56cb5a7c3935bda5b045d1f80747bbb6a7dace109a9ef2b9b4ab323b5b99a0de7e3b8107d02141f6d77e5aede38a8c85c80f0481109743782d487139b5ff837cda5a2d69e4aafb4ce65b6bc5f3e96b05d25ade40284aa3ecd80557a87e82245f5b86cacaa74dc1f68df65848475e733e713d9ce3e3f27b69cc565b7502bf04c8b2917023aa4207bfc4ad53c909b809ce0b03dd)
(pk 9 24 0x37d37cdaccd722fe95f67d8b8285b0242799a90f2dff34c57b3c6b26be5a554f2d323b17c1f0287c084accb7d1e9814f3f609d32c69b859e9bec5deca459dbed6669fb0ed2aac5adcf25f5bda57ccb4370170db32979d6f30cd47b3e52e3e949fd7eb5a6ad2aab92cdf65d2fa5bc5c4e7f091758d5504bcb48ed3567e6cbb9de25f6686ef993c2927bbc4d853a1be78059f0ec4c3607814d29bb88f69b52420ee7f02078f66ee41bdbed60b8fdbb8fef61bb31d099c5e64d57e5a02b8cd2d556790b3467e6bfe1fc7c5b9b3342ad64296f5827f81e9f02bcdf9b5b16edafc15c4f35acb604136e6a65c8765b5fadc0566724e292d76fe53e426b68f3023b00e0abf13956dc52bffb0de2e9f43b8793bfc9cdbc01b5908fa2609419a9f20a2f7c498cc3ba7ba8fbf2e27279c7d25bec71520eff7ce5466b5f28b96b415b8e2cfbab4a4b85df3fe3e6d61145ded0f3c8ee6cd287bab6e5567afd8b518b8f7d474cf025b85c04c233d7b46950f8245c3b1dff2044f5b47122dac41f94daa8e92c3435bbc8fbef312d550f1d3caf8e7d660b90ddbb7b6139f0c96105e8ad6bf04811deaad214f979fb371ec1b0d1d5acf32ddd))))))
(pk 9 31 0x5991d6ea2d6d8fd09e64915f493b4dcca8b62c1559b4c9a77acbb6ff5115ed7ba2bbcaddc479ac9392e798de794389951f9115646cdd0ffe4283cced9fa170a295dc448af3617cd4711c55d13d361bd6612388648d76cef05b785eb20b4e1386d644cb166525dfabeb939f12655f4930f97c9f516d342dd5dc62aaf35184d0e15c6e0826c96b457eb7a6c1e5fa1d64f212820dfdd743957bb1fef317b89cecd054dadebb5f9cafa9a964e56b03c680f538e38d25d6ebb0691c26253cb2d5d097dbf8e4b243f61d8bcb5827b6bf3939f820ae238db9cf9fa6c4b9cddeeaee24a1591b3a829cfe98dae96e4306bea6a07e086f510f436c9b8a8738894b3b2fb28acbcff4d2ddc587642925af75357e95ce555469c53fd94e843d41b8a875dd3dce7790306d06fe2080ccfacc5ed35f508e3a55537a6c7e2a8fc63be8518ad32ad109077d6f92691e9a4d2e21087bc94dea2ca5f63e0977b8a21b2bf35d5d4383ce874069a8ba1bce2acd99e48d09e6d767f26f2d4f2d))))))
(br 164
(br 138
(br 155
(pk 4 10 0x3f51e66afac8329247d12d9fd6a2f)
(br 161
(pk 9 31 0x11edd23dbac77f0bafa5b4939cbc2be5edaf97f41adc97416e91f6f39d4f5f32c14fa1b9be7fab7145f9cc78ca2567aca0b757cb673d188d0ddbe762da285fc75b8ec2e3eaee4988646b9bb62caace7613de52463c4b6cf6e9e5c8ec8abf49638ddc5b32df9a5fb1cb0aee5b39d66f617a8d9e2a32cbc3735a0b1dba3679443864bc156ef391556dd51d69662679a8b24c8d1b80f4862e9cc765fbf9be39abcb05ebfb0a0e59d6bce2532f261acb797adcdc8a1265ead132ac5e3d24e7075bf8ffa2cdbe37cded617af5560b598fef67e03c6882cbd56c7bf0b915cf9e5e77fb4ca30586dcb49467e825fd98262c7b4d061c5112cbd86a7ade735f566174123946e58e41d2d323ffcbb9f85eb659bc8369328dbe4537289fec78f09bce25492ddac618be3cf2bd23d9c7f87268eacd24e72dcd8368f7b21f8b33014fdbf6385cbcf62ff9c5fb3516455dd047d27)
(br 121
(pk 8 21 0x2998e29c1c65b0baade63b6e86e5e288bca67ec3ad61a72ff2b56b3c9590e7ea9ab60b1cbbe799dbb1e4947bf58d14be976a62fcd3fca60317a89fa6e5fee9e524fc0a99d6b5f63dec47bf948be6e729214e58fc87f34791a9267397f8e5eff21cbea32b2d82fd18fcfcd2352a23eee2e5185293929aede7639144a925b827b00dbb99d1ebb7be09345e51499cead29a38feb7b165251fe92667d9a3f3f54ce48af3a8b3d96ce7c63dead5f29b4a3d8e457f8c524f65b79999feb2793fafc7ead17aa72a17c7997ba73eef2da0b19d)
(pk 9 40 0x18d6b34cff298bef35f42766a77f9e47e72370bc383eccc8e5f7174d2a43c111b5be526e3328bccb234ca82155acbb9566da6150bbfce2b29cadd04a7ad8711aa400cca434daf85ce5fe476c2525e3fe4c6f1e5b39d247fc70ec18b62ee6e175aced4f0980d8ee287f18dfe3d4e151796e8cc757cad28279798ea49cedf318e98d6ce2c7ab5057a73bebe8721fc77c6f99731dc5599485c5eb792d6b39c6fc9f3852c78f1fa9d2aad01bcc7487e2be2b59e4cb2f24d24e7269335b23e094c15064bfa5ac3267c99ad4874de98ddaf79bceb712bde6517a0cb35bc79bec70c6adf3b0a9fc745e0a3f4cd6d0514299fcb5ccdf23b0985ecde7167fb9653b917806b33f0f1ff2662f2d6a63f116457fdf96d069356637b0a6a7394155fe8a78ca45eff21e8b1b8c58e5b49b265ab4ac4edd))))
(br 174
(br 161
(pk 9 34 0x74dd7cd6adc7d03ed9ad6e61fd7dfa05fe173efaac5d7ea1cb0e59cc7d0baac043e8656657e8788d01399cfdbce5a774bc17ee9117d6fb72556b2100d9de877a349910a8ddcb315972f5b9fc050ea355a3c7835eecd91f048f0eee9387d3f6349516ed25e2a65fcf7dfabebbafaa324d24b6d7a0bb63f1b11e465772ad1619e58b5ac3887492612a3493a1ee9ffc5798be7f1b0d6cacf10e7f8f3a3fad69c181b1f88b5aade422eafd8efd5b85ce665699fe0d149a004e5e5239ac2e23974f3ffad1122b4d378c6ea3f1a6d46ff591f48e5f979d85e0bc0af53687eeaddfab5bb64f73f9f91f0651c1cc68a2fc932f795985e02e4e656db26c73fa0e655ad66d2128fb79a42446ac2fe290b7c111d2db924f47d16910e311c6f31df805e45bab20a3c76bf693c8d8d38ef48f179ccfee7c1ee413c91bcccac3238fabeb4a8cc77710c442e930f33)
(br 121
(pk 8 31 0xfd2110e055a311d6bc76c99fd0e8e23a7b95da88efbe22db611fd7956e1dab7fc0503f23fcab435b064cc2eb5ade81ddb013fefc756efd5f1af49adb516bb8c5e63af3046b8c457a077eb164d31dfd5abb3c978472090f763b796d42b4520b97eccd459f7c5d2897ce4bcb5c59339bd0746052d6fd564708f6a4d21bb915e54de79d211b26962c877f5b1fec36780d6d9157db53c9345d1588e305dad09b1c76bf4ab5fba2fce8bf053bbac9b1aee22abfee18bfd770157c7746b5814af29f762352ac33a43b3d1ee6751419e45edd02b72ee5dcd62ea9eb709a1086effa439e6c9fe2fad006664ceed6eb5ade5deb4bbfd2667679517048a5dfef1e3fefc4d7f519ba7ed1e34917eb5f73f)
(br 176
(pk 9 34 0xbf9e43dfb98ba13017ea66ff1a6efef11e8b5e95acab22ffc85706c78f269149315647a6606b447a75f933ff8223d49267cdf9358d5922dd811bbad539e49a73328ac4f256e1f2bead8f4917e0b1ac64d15b6b332deec2841999cacadd2429174c23fcfdc8f23c8f9e655baadf77ca664d634244e5e495d97dbe11057dd6cad1123d5a5eb7dd106cf53cf2526b268bcf9fbacb1d8d37dba275bcd85f359f292a74658e14ff4dbc8ad9e5fa6c935f54e7361b1d6e61ff9c98eb0844acbd0e7dc49f37665d9691ffde276d639fe5e7f91d76f788b1d645f4e5dd3cfd135b809163c0c31f4f09d68738f23eb5f247939cfd123aecbf23c8ddc35cd8ac274515595ef5f445e576c2683a7248909ec80a456427f725749a6fba4edb1bbf2a7b1d6da680b5b058d08f5a538ae3f19db051797c0566fbb7c470518d0ea26b6380b9bf55a4517934c6934937c92247356911cd6cb39b999d)
(pk 7 29 0x26647d68bdc9fd365965690debf411fc86024b8e756a791def5b8cbf764ca58e45418f2d8b7642fd2439f805be12f211df7793f8bc4526679fcb6d84a402df228bd6493bb0be9bd0e45064856ddce699914b78c245e1b6878e995344132c3849be228f1d5d92603bd23ce70627))))
(br 182
(br 151
(pk 8 22 0x7232372b77ec7914df1efce530509b1a3b5bc6462fbc84a139059eda6cf1d37c0a73e74be5bdd1ee3c73e1978dd72fe09d09e71d85e4972fea73dfdd1c91da5fa0d5f549a63d861c81c66ebd91fa6493f890f67f7393374887f618da9ca80b0bd4d096d562e8e78c97619ca9c2eb35bc767f47ff8590809fb86cf79ccf9be61b1b917e66635b0b8178d1791ec63ca9938bba9e93186f599e4a68a128163dfc734e47bd87442165393c50a7b6e15b60af3acd8d5bd93631d9fc2e02328cf9615f1e213189ba2e17dbd9a02938896d86671e3247f6ec3d8c17d302d984a0b7309c14043bf958c9ed9a105e9dc877fa211d2cc2b18e5fda58d1da991e4797bdd9)
(br 161
(pk 8 25 0xe65e2f89cd3172de212705c2aeea315ea7c7bb643ecc977217a282ef6b5bf411614fc2f9c85c605e8d59832bd3c86f6eafe3dfc73040a2a374bd1f36114bc2e3f3fe69ce6afda56efd4f42a9b39c7e4555be45e01b7986246eb9827b1ca11cf9799685e459a127ae58d935b644dd6782c45fbed35a9e5463fa28560c2f8f6f80a5e3c5e509b26edbfcfd4220ca94508bdc55188b902ee6cc8e2b917dbc7f9b16af324dcb484dfb1e092dbf51ef333)
(pk 9 29 0x29985e179948ab755659c9e56db7d0506dd2f98e6ca22f2a8be54f2d20b5df1af6fa688e141782ee91665e792b06821342f1a4126f142268649dd79835a4be653cb8437b1a829bf951178472f9f04f19360a4e0597d36d365b983fa205934157dc60584c13cab66991598154ee45f73209393d67b34df69639b999d426ebd853899142ad7afd060a0982a6cbc2fb742173f9ee3c13d5376c2b9613293dbf45d6339814bd4ecd20a6a4a1b2ab184f7283a3051b914a8ed6087305081fe95f0b9fd6b392f7e9e482f733196c3215e852c23c50f0debf099156e171d94bfcc3212f28ff63c61afacf33c79e5a5fefd5164d2da4b36c867d083789c4b5eafde6fd515f62d8d863f59223fe3f743ff2dc8fd7a1566b1a09332728f1a3b1cdbc3f2f2387e6725c4c2fd263b70fd96823b637f1de135bd8ff47fdd531b)))
(br 194
(br 151
(pk 8 30 0x15649ffafab3593fc378297bf5932f27b21d7312a9e3e92eb310a9319c90bd140a4b889ffbab376c9a7353438a73c7fc9b78240bfb331d85f8d1a605b3d0ffec9a663bfdc6298d9fa24cf3fe24cbcfd531e47828bdbe0947d385ec663537cb1acd0db74a51c59fd17044e9fa5e05b763c2e0a013b1754f762984a4915f7017f8bedcb2e109cbccfbe476177f86dbafe11635aabce52794bd5617939a66f896dca613aed08a70e9989ab7462828aca78d3ce532205d7df70114f746cfc32ece3c8f1f9beb723b754f7f7c4aa4a739484a29b3930fc8ffd05888ba65d99bea79e8f299e313d53c92cde4b3028439b2ecc5e52be894534e175845385f74368f5f58d641188be2c6c390e84f46b9)
(br 121
(pk 8 22 0x863f7fb55ac3785c83664d20ad5e61ca4622f191afb3b4bee695b39c427dd6c2fba7f8056dbafb890a7ef933f44e67092dd91debe828849c236613d58ec27020ea9e91e5fc53a214d7684761bdff045d966a61bc5e4bbf422ce29b6d696bcadc5a8bbec3873979fd045c03f43072b24f3a8241778c4d753558ec0437996fe24be8eb48bcf2a2c8d6a73ed2120baa684beebd6bff138ed942f2126b16e656eb5aec8a650bed45fff5b044ff12a61115ebe0f72d89ec8ad2bdd0eb756bfbc9)
(br 106
(pk 8 22 0x136a739013ca888a0afddc11dbeebd32886a29988f1ec6d27923c8f7914f1a082a89cb6110c8fbb2de996b6996d44445b46129a485fe87e914ce48de53b1da9762e3ef363f23cfb9c933f2e5b3cc8e8ac81ee59c94d7c8af3836c0a48a63b23fa318f565e4ffa708add987e975f2b556e5893722d5777e833cb6345b66c53a70a71e830dec6a6d65e4fbad96604cbff19c1bc3be0c19a66bb955aa9c8935a64a100bf53672bb129e5068f62d254e05adbf8228f21b48a699c92db1a172f)
(pk 9 25 0xf94f7b355065a693d071e22529b3caaed5a8f51cb412093bfc9a9982767aa6e9a78d26778926198ce79479780cd1a5eeeabc5e72f9356b48ccef18425ce3d1ce3e5e51e18a251320e12b37d2cc2df597794f739d8d56b1e29984c1edf473892d61bce75392957d116bcbd32cb1beec6889ce2753a3ef42c4cc7a596ea6e91db3084abc584f053b65b41916b3bc8aacd819ff149785630bf48ad7a9d4c4dee94de4dd0b29cb36faeda6fd56b5f040ce9134d7daca69989c49b297cf20db0b1181199c9e1324d55cf93493f744e2628a6be526eb6d37594dd79694694e5f79a0994a6796eb482c268c92489c151ebf5ac194125d6604f382d7e83268ad336979a8b198cdf552aeea9d44cb265f139da46beb5a6b54db7545e60b9284c7930ad4d42f26311a77bca55075fc785e2e3b38ac6fe21633fa0b74c6dd64cfea35a242fa488e10cbd5a9217fa956699dba7e891defeb58131ac6b53f96a210b0bb7d935168f5fa0a28ca42ff35cb6dd63b39eab))))
(br 180
(br 176
(pk 8 24 0x771f5d71fd9b1a47b9b3426bb02b76b4cf13bae66422d056c1de3f0c8f66288e52131fb35d74cce7fa75d9ebb63496f8138f4b8ad47d9b2cb0a9ed309b09e1de4b04f0b126278e1cb2c3fae7c26c2786624c0a13b3634634978c136f966444a2da7cd3c4661814eb93fcaed3356bf57d73832e11c9077d1ed316daf10261ed991f5a4b83323c77f2819be5ba273e8cc90c4b9f27d0aa08cc99fff)
(pk 9 22 0x67f9fb3188696746c6a46ab6b0d039ceaf108ca305e4c7315481ed9f5d335688bcc592a30583d143067f1099b081dfb31387b13c928213678b9c53af2416a3c31e5054844f76d290b24dcfa4ab43bb85fc75dfca450c788feb2d7ab506cb6f04d461de090c935e22cfae6f94fc8db07720c863c8979ede2dd79afb9a28c2c139223052fead9221b75e6c6af1111b3383d5f47f6ec9127e70eda7749110b1fc179a7fb3cfe2728c7b355a1b6ecb2e3d82adfa79fa7f25c073af8d11edd0df5d49d7e1c6b960e62b7d4576b799f41c97f4169e5837dff2e66335ff2622518ef64c8d5460a7392ee6282ca45227fa2b726b090445d73fe18b66fbfd4646a7b6e9e23bc47eb82889d73bb5e64dfcf6dd8f3cc564c5c9410d475a47b991d067955bae170aad43b82819bf6b5c275c8b1aff11d6a16398a8e6f96368cfd0cbbc8d9d75b3f64d985ad9aec2f1e2b4141a896dc2c6a4e98ad827e2cceeff5da9eb2c6b84b692151fa5c7fa8eb48e2ffeaec7e172dbf82e7fcd18b5f5865f42337af90d249a3321b617708756d8d2f87))
(br 183
(pk 8 27 0x8f23acc8d6b7bf9267745e2fdf59926adc6b3b696c436994b3456eb8b09f88ee813ba61c79be99dd97ebe37c21949f9d737eec45ce0d8fe2b511d1ec6f2da65f09bfc78888fe49d7337749c24855bf2c6b89c1dd94e71e2249e361b6132184305b3251b9c0579c86b08177a3b6bae4a0da3d48430de78776f99e92254719e8e4d23c6eeff48f02c25c7feb1a227b870cf61b9d5ae2d7882cfe2860cde7378b1a895968721ddb51e2e7caed1e136b)
(br 169
(pk 5 12 0x16f1e21eba4816660dddd9a3c9ffee1de9b1a6fa1c77)
(pk 9 31 0x1331fb7e367ec11167c78fd3a05bb6f9facf5b2b435fedb8155ac6c6b4ce7123b7dcfd3f209be7d0b31f76fb9158c767355adc7d1f84a49ce4deb9d70d939335f8776f83c853bca56601c6ce63ea9e3b2fcf2776bc209ac282d454f1d84c8e3ec181efea8dbf1e2fe54a3516f89cfc4cd1ef32fb9f1dd66cd15b041999f1dc765fa35f4f2368313acda836a35684ccf8ece6b247e7b371bee062f2999cd7d1596ff424fdc60cacd46bd290da4f5cfd51be5062b56bee7313ac91ccabb75c369a5db182b9c8f613c5dfcfd419061fda91c21e69954704bb0b20e8976cef91f658c9a5f23d6af21d41b32d93323c987086dc6f9faeed616c01dfd5a419dcfd6e4739ad6cb1fce6975d8a48506b23141116cb23add6b5d9cc36ad1ddf712022c2a1524e75d84fcd318bee9f702dcc03889aeaf11dde71d7f91f41f84fe5b0ad4b0bce6b35df75967914776339a5c82664c6a38866637ed65aeb4423bdb88e3fb31be761137c272625ede5fbf8e9dd93291f4b0bcd8d4b6cf5e8947e2b5f4ce05b9d864d094149248e747679102d18162399505e61c5f3c8d877b21247ae7d3379056f88fb7accd72691a8ac7e7dcee0c4739a1fdff))))))))
(br 172
(br 146
(br 123
(br 171
(pk 8 24 0x47639b81d35dc3b037dddb71df215b60c538cc425d2095a9d8fd423814dbf488cbab2af1c3e8117c8b5e3c5c88711a811f7eaceb8da7e4873b7e8456d8946b631769921f9f05feeb78abea871f591311a8baeda4f5bda415e9b3d4ebbe3594f7ff1ce2a174e549fe63c71d59878ab130f5361779caeed9c97d0fe398e8e638184bf712eb265238eec741cb38cceac76da63a143d3e752f)
(pk 9 32 0x1b8044fad47c8293174ace5761d73986e63fceaf85dc70ac0484be57aac0d437f2291534a0e879e8dd8386c69bbd793eea7b6a1c84bc87693fc6d0f3b98c9f3936d0bf742f88f2334b28db61c2f4224ce7395a8dda6c65639f0d44dd0fc125ea89e86e53f6ab30c0804460dc7d0f545be3d317ab8237b68fbc60d51598382602843bacd970f25cfa5534eea3986b202d854597ccfdd22bb81bfdeeb0d0e7da17e84c5e06f503494473b76d90aff1cc9b1c5e9f18e5f76592ad8d0565ba6e67c25ece4dc8e5661f7fed488e9cb72ad0f9621590f58cae9198f1691dc45e7dd2cffc4fe4ce2a38b6b0cd7810eeaa2f73807a8a5d40c1dcb879ba15a3fd81581209ac8bd413a7292bb74dd1b5b62f37ad00ce443ba2bc3c235125d77119b5aade6515afcdd919cda68784daf29e8e5dd2625becea0487253af9d279c5520d2ef8c3e557388f8614d561dd936650abde2b23ee86e1bee9cccf93e4d819cfa4c3212f0fa36b3f7))
(br 155
(pk 8 33 0x2a8f4be5b5b60cb38b6f8a680494038747c3a243bd4bfd21b899c34f0be48c8e0e1784d6cba2dcb7553d0eb38b7c2f78dc97ed9962f28d54f893f85ef743b5d0e8bd4e5f3da0e92be93eaed924a8a9ef9175db0927cfc3b7727a07b893d492ceb67c6fcddaa12b59b5927c7529ced6c2a02a788b595abe6ba751bdbc9ef6cdd1165e24addf48b0cb5575f22f872bbaf2fc0352375086a3743c7ebbabbe63345fba137cbe283a9d7d07786485fe67b6bcd3653d1bb553eaeb0d0ebbb28445e6da29953c3e4d43c2507098eca5775f5e60af746e0d5dc9ae2a1c5f25af575a44ec347375a5f2bb8d8f6fd5f95d0f1f8eb8a62dba42d24fadb3436b24d5b9ccc98dcdd471f88b8a878ebe4cd4d21f44e61b015961a95f5772bad2e72bab2474381e3)
(br 183
(pk 5 16 0x4db74e91d0b8af310e18a6b4e7eba5f59226eadf0f08c389fd202210d4dd1b)
(br 125
(pk 6 25 0x32301419527c97227b697d96a3e0fd9319ef161fdbeba1dc8e2ad78ae913a696e95bf56e5bdc9cc1331f4ab95d0133a095c9a734959372ba433665)
(br 119
(pk 8 24 0x767e7fb921ce876a725608191c1fb0e0e321c066f1274dcee7c83c505d08738191d6d8d6952129ad26d3e41f38e6c92a3cf57258d550586638720ecd6587603ccb1c0284cdf3f51240f9f21d3e2127ec956e405ca6d072383dc6a9d8eed914aa75ab420f454022e11527ac3927fcb6c853e0ed2eeda8b191c450b90c127c0c5dd6d91d97560376c8a5f25cdcc649c6f3e13fa767e473906eecd29334563a9bca562c927c977bd66b41687d58dab01bb6f38ac759361848947297239569f39d8e131cebe11dbeba0121dd)
(br 177
(pk 0 0 0x0)
(br 121
(pk 7 28 0x2fab457bdebf76c360b84f6c779c4a126734b1c4a67090315df7cd7db631c13f5f406ff80de712b2641cb4f80d78d7cb63f15e450933b3d86b3fe9a3759b8ceaecb7be5c8bb954721c54376549)
(pk 9 22 0x490927d9687b4add9308e260327ffc971bb0d775750e7f84d8e7217f0406e4192288a8ec73d9b835ff92b07ecea7fee891b68e49abd756e846871c813d9f4f3aac059a0111bed4e87ff134ac13157ed4b1a63324684d267bec6fbb0f571b0ffbec046e88edc537d04f499687b6c0d483773700a13aa5cea37879653f5a1f46eb9cd3745fff359bbe72108bbacd524baee7fc3c5b6ae6e479e8a7753dad83e039e2e8ace5f2cd137b90237bea0f5ce879fe47cf690196f4c2da1f4d0f27d7cb52deb6c6acd9a52bbe18e5a49f67b0ec9d41f63a7c1fc35910f989f0f819d74c957daf9a413d44679a575e61e78b7b943dde0d77187220b917c35e9aa9af83d41f4f8e72de912e7d87b040c5bdcddeba5a93ea4374d1cee99ae641b7c61532a4d11bbf266b5e1bd38065729fed6f2286bcd79d657739cb6eb407fcb202e435b3da5056f02c75b61766bed379ce4bb3c7ca50f5dca75b2085dfa3bb35d37534d2b72bc67f8a9d0be0207a870966f50127c841f03ae845370138cc256afb4d34edf198e9c21db686e03bb8346dbf65a18490e43d4609e06bf6c2372939023bc6214f8355dc1493f))))))))
(br 161
(br 135
(br 174
(pk 8 23 0xddb7015587c5d76cec832a5ec62b8a64f2cb701699b43b1a64d3644cb11b6c3b99aeeae83a5f21db69d8be1aafa1dddcbd82559f87f360fa6e667239aee3375a65b75645339ed7d49879e63a9b6507d793e20f7016941069d8f3560c83143e438e83f059f2d53986cb7bcd75f5a57a3ba30895e397b418834f61c4527b4b1a283cfd9d87c037e0c9ef763cf35743ab6c6224dde89)
(pk 9 32 0x3358c38add676f2d877064f98dc9066b1f7fcc7150e3663b131678cfcc7be95671714f6f3a54be5b691c42acd3ddaafa38d1a8b1fcb4ab156c6e2e57e730b82685467fa5a7b3ef9954f8f1ce3bec8b4e0ed1953cc657b8a35b36cc2e22ea7fa3c45ea227353c50d665c4fbb779c2a3f213a418e32d3ab90b81724038130af9f1c96bef98e54227201c7a7fd19e48471ab7dfe8f276fa89539c9cd3e321f35b8d6be936c17895973ff5e43bfccca54c745956267cbdf5a845b4ce5f2f3a09d1c932174543b2d2ccfa398b914760fb3c7642d327b8bade3d1c668c235a329287a8c8426171294fd52d393efff9fe7d1ce39676e66f9c7e7bdd0fbf9aabcb07696886dd41908d6bf3975ff66aac2e4751bce286b327b0a8fc09963b0fc5d257d0ec498eef8765d0ed6b46fd3f56e27c5e5a1da8cb33ccb48e4b60c7cd823a0ece3c23e9e3167fe3fcf193c78d02d06d22e3c9ceb549678ed8d34a0efa358bacf82f462ef0524e71205c084ad9660bf52230c0557f2e4429f1e416a333c0cb4cf63a8d7e63ffd39db390999f1844556b373e9691f772cfce6396d28d2da764d9611849e6df5d))
(br 138
(pk 8 33 0x2087116fa77762d9f0e2bc720fb335f85ce48e6e4bd100a4cea837d12947f4671bab8937939e3c1624ec86fba0ae733e82d64d7ff9cf1edd51576d400c783515e739f5af175db5b8edc526b74aeffad0dd6c4e3fcebdb8f732731cd5c8f1720d16fd2c9c4acbba899148fad23e5417ae89dc52db5f4e3fe9c8f4557405c55fe38572bdd56f513708de55b6734f47972a30d756999db0bacccfbcb6e185e626394b9578e2bb89669e3dfa1b93bce59dd0e63caeb7ad412daf8879982c83d3a4b495da253938051d05bae296ce804b7999348782f39148757714744a0b49693cacb162f93bf5ba4f96e6cff151fe379a3f)
(br 143
(pk 8 34 0x7b72ea6e3f8c4a172af1def67b161b0f479c98e3e706d7d7d33e0deadc8f366420dfd90408e6ee3c83e6b59a4e93a89ff634f3a25fd1867b9b934d0e878e8957af338a9ffc0f69d6fd4f6421cddff479659660526011b996e4432179c96397ebb642f380d16176394f6f3aa29550e450a19a1b6112c3d2c2bd128ecea039085ccf835f6b3011f8f1ec2e538edf31f664c73c9671e720212c696d45ce0eede2509014f59b6796799789cc7d569c8eb1a9a03e8bd54607bba9ede58d28ede921247b9cb64d653ec1b9afa99f39c2ffd9cef22272424139023ce35245ee339c451f461728c4cd91e9f)
(br 123
(pk 9 32 0x1703e6b389cc2e9eade7959370ff87f2915ba826743de75f44e7b3efaccba1991b9ed676d86f4667c6bcfa175b6734f44a7b2133ef2bcf4f03272c662ffd81725757de39e51c4eb06ac578ab73647b5739826dd795662efd05d7b25d7d7f964ddfabb87f1c2be7b8ff0ce1e11ed4dd0f7a9234f7427f9e7ec2bd0ef8b3c84ae3b7e9cc2f460a1bf5c4f657399085ddb0988c9fa73fc36b6cdc6b3ebcac667cddb33fcba1ae1e7393e792cdbc372bd3d17d5cfffb05e9de712a8c376bd4ef2a8c4a67de759bed1cc66a7908575990d4e2572b7ad18ea35731df2e476b707dbf389cdf2edaf4caf35f44ca8b63fdaee1b93909ec048e223092e177eaaf2c170143d46d34194e17571e72c51229f08a9dc84e6b0bebf17185db393c89cfa61aacf2eb5a138d6760fbfc61598ec01e1cea6bcec57a0c092300ab8baa32af2ca7c7008b9460244228a7b370dc18a19cdfe20f715ea356bce95fbae804791bb757e27066a3395f2388bf49f9b)
(pk 9 32 0xa73cdba38b0ffcdde72559f0fc6f667f9284957a61f7f4e642b73fc8ab510a3811ef459b021cf5c44e170959915ff9a1be593e10d3bce229be387edd153a9c8e42620b2f15147698118447a75192e0118566c77f91cdc48ed437638b8841fea9f0943e0ff5b7d740ddf6b30b90afb1c259b7d4cfb1df6bb8ccb3d669c1985f63f5fdf0dcb34ee45fa323ff93e0bafb5bacdafff17abf46f39cee839b77fce69d65058e39932bbec6b4c7fd3b74ed96f3da8e4dd3595e3f4d6721b752179e7a10bede723aff76546eaba29578ec35b7566af9a6ea0a8c230bb26cb33e42f3adcdd35d69f24e7f91c2d84bf7cd70408ea04e42e0b5b6cd79c3bbf18e6e7890adcfc0235bcea34f49f69b345f1c60b97eadc8a3f2204bae985c026e1bca8358dfaadc1f1ba466eda9ba2e5befd3d3f3ec9ee6e59facd725e83fcf69dd64c858d43d19d4176da449f23cd8b311d4734092eed8ec09d335a54b6b6c5d1f8cfd382fa435af96b5a64e7a1ae094e9f24675b7a7ba1e6992ecb31fa8baad53b93fc0f83154e03adb43d7abe91c4437f2b30f7fad6b2cbf2e84f6f2fd5da441b38e238b9b9a634c25e4d6eda9c7e82d3f667af46f475dc665)))))
(br 121
(br 123
(pk 8 28 0x31d2e6b9f65f54ca42e259b9ff667f81bec17cb05c0509662bdb06426d2cf5bd06565d2d63c721de615a201b1d4eef5d3881aefddb29bcc2ac6c7bba54ecbfbb02117ff29dde661b80b1fdccf035cb6ba7931a99334201b95db1cc6761190f077731fdff47fe3db8a6150646f5a5717883fd1b9f75d397faddcf87a43c6bb216a1b7f4439f1bca8b6e9a57d5a07b9e4c7c32f348a810a99ca0efce7c373e2f596bdba563ff197f3cfd35f877617a18b8d76c76996784c7cce3c81a87a9d0e4859647bb97753295695d5d17a7cc37b001a92b519c5d53d4b55c6ebb8a3574ef8ec49abbf65dc967cca8cb957561d682e425782e3b0fb2c933c916667dd160ad7aae95dd2cd2afb07d5dd5baa62980d8e1712df63b5ba6672edb5e7b0156ddc1)
(br 159
(pk 8 30 0x2fcede6de9c508bd3b5d41bca213f1277e73665747683c73b6192558fa70c9f07f261c2bb243d130fab7499a1da57c57969250ecb410fa32bb75030eda6766d2ea87c3c58872b130bbb1d8d43e87905c5195eb2d0f6633386033cb75d52dc61f8107ff4f7c7ef347e3f19c9033365a13b308b634cf1cbebe4bcc73e7343300c8632ea17e5aecc265a5492d72fa744782258bc888533267469249b21d6333a4bacb4c5a7c99c3876ec3b7d17fe9f25bf1ce2998af8d30f5e41fd26a895d3b08a44bc22c1bf2fd8dfb3c9dbd269c60acbdaf397323f7ecaa5ab24e3efe27de34938e670752b49f257a8c8957d42067924d96ea889)
(br 171
(pk 9 30 0x35fd43fd4fc578d5b527b3ce7595133894bee661c561f678af2070f4e6089c4aa209faaf8c9f593ca2e759221b87cf63ab7a4f2139d670c1ed989639c74be82a2b22f0d1d56d8d17accf6241faee6e755fd2598953e43c198c7404f6e16345e82f204c4bd5a41388e5e45098c84e9ed9343d671cf3fb0175f1f11b9e59b66b868ae1c9f327a59e2ff52ee578b6f78c4ac70fa8cb43cf6a08b275f5b6c9b2cfdf23b2c6b2f07f0c0fa7e0896678900c7afd0080da659335d6f15eb6638063d725a8970e1d96ad71789d03896c77eb0c919b8e6c913dc92096d644af78ec5eabdf296837c65b5fa32eeca693ae3399224f9e46bce85e457d592dbced4b5cb0e95e7cb1ddcd796d6595663a9d1132676bb99313eb78b2cfce67c65f959920bf0947ed47f7)
(br 155
(pk 5 11 0x385450fd4b6a3691f9b98f4a496cb3f387e242fe1dd14e4d7711)
(pk 9 32 0x13310e925a3857cc684f53b49077272d9199718a1d84f9cbbffa5da104cac5b25a1927d0e95453a97da7cc794963b490ab8be423b5a5e1dab6ee7ee3108c7a4063e89915bce2f56afa252fc0beffd2d1d82f1eea292277e9f84f9c97dad9242441d9a71afa0d77461ae5f5aab59e1dd2568f4c3f3349f97ac9248b195e7e9f2fd5f194ae8465cb0a85e442bafd19975b8b1e61f6ef0e222579ca5f67cd19940b81bcef93fe668483c31c5c8213f59b4ce332bde75998aefdff28995df28cdc8af3d517562bbd86e0bd9e58f57a8773e9549eea22a33287ce4f6bbefdf132a2c84ac033a3fd5c7e2417eae6efb7fa669ee26479b33ea4a8c243e2bbda0de71d229db1c42523b1f93ea32ce5af3dbaecb315e662a2f933b53fe5abb266767fcf417f91f6030fffb1a27baaedf2715765b1c04e4579a32f18a5ff8d228e888dc598ac7ebb3eb16f38890c3d692a4abd93ed7a8b391f9398e5766bed46968d61515aec3e9dfec10cd013f0fa3f410fbf366f3ba92ec73965805e739ad18f7e7c813d9be30a848bf747fc115eb53cbed9379d96b6c842a0bdb8e995867210b297aecf64117e695a249713bf5af47)))))
(br 171
(br 91
(br 174
(pk 7 20 0x34a1c7ea75f97d25e57dcb6bbad8ad7d37cbe8f4156aee7502874b71805c96bf647a1cbcea24c78d0d35bea0d43eb57bc5e445f12ded85c76b536d4b8bc24b68364d33ee3c65fdf191f646fbabee8fa723ca7b28c8ff5e752b6341171e5b2f0d75a53c979)
(br 66
(pk 5 14 0xfb634b424f283213ef2c3d31c79c663cb58d33b484a8bb2ad08fbfc72f43a6df7)
(pk 9 29 0x1fe59c698de57ec8c56cf5113a8b1fa3d777ddf2475690bf4b25e170f88ec68313b9c6f9dbc6892adf456cd1137c8a0cbcea251bd41cb3c997fa21a739cc68904ad812b7f71f3f7271be1741bb612719ad44ec6fd8f25f593159721cb9b2286b76c7eb634df336f358a876909fdc12a2cf1396fa199621793952218241fbc67d8bee9bcca57a6b89c424b962d8949e05bc99c79d3643e06138b66f8842e29c6914156936a66347c278331bf60613db60445df2edadead3941bed4e53034b88faf04fdb7969924395c2e3c819ce272d9be2da450641a87c5e37e4cb40b4183d7931d95682ea2798f1e6481985c061b625497397a0dea37c8f8d24ba9669b0349ef7ac9d70c898d6341832bf00fa86a69937dd4115ba2fb239e55a51fb98cfc837a05d9122bb902f779698cb69bc0b02e6f8311e6c5fc6ac98e5a824e04b321208114cdffb158779e7db293de3c614b56f11c5c9682e6b815b0863cbcbf5385e0dfa2da5c5ae3270962f8274e8225d4fbc58d1398ed424565b5e9f6842e1f1097d910b2c0388b1d85cbec987d6f299cbde2ddb66590ddc73641a91c7)))
(br 106
(pk 9 27 0x106c9bed7abe8850457131de58923b2d42f2ca7770771e7253fd3f5e44179a71962eb5ad4b40d867df53c134191ea312e4293bf31a9d86f20f4f24f82dff048ffb8571930c1b64171d807199518bc26ff53d7c3e5b10806f2df03bcbbf7f8bc26789048649f13f1e43f7fdab2323bf55a17419065e1f49fb16af3c6eda1ea71784ce586a32da48f29fc689b537e924ec8d9841e3d8c17a20651115b53a0743c037917b0c1bd424d963170f89627efa65e347896d86a712837843ced58d328b896bd51479e7065b5182ebf2dbee9bc1622eaa78fdfec682efbc6846f82e44039f7d4f7dcb6f917927aa3c463e6acae3f72412ef1ef23262e73861175418078d865be11a62ebf0db41ab4df2d9e5647f2d02d3bbc1a6f5388b3e3cab72a2d2d3eeea9724cea83a27b20c900d6c9bd45b29544506be5fb3d07492d41d1977b52ee557b3ac12fe334cb6d0f32a0d77eb1912e2364b247c698c45db098bc056acb019c91dbe2399544f6832b8bc03f75924cb682c68fcdf7937)
(br 86
(pk 9 28 0x4969a9eb55fb5e52d32f37bc27471cb3e2fc5c3522a3590495b51eaedb5e55a7c92c6625ec99eb2b531999f422dc641864ac98ce9cea82248844b616065183097b242a6fb05c421f41ad9ed6f00c2506727bcb678453e336c0cab6b858270c92cf6bcf7f641d1b7c2261e9a0e53c441102cb17477f806a4a3556f0085a8c83f71e1106a5e49090485ade4f8be4ec3518ba5353bed071a7ddaf417f8e4fd9e7b15ac91eae37d1f0717b858d7943c7ce1907456a3f1389f9259ed9e4242993a1ebf7e99f51a9c25db174f256cf20dd4860806b2b641b2ce59a031fb85d4a3edaac244e1146a158640d53e4785706ea2764efcd379b78e62aca8dc253418449cf2761990b8c283593c848128d649f11539e424bc83986cfa35581976c884a09db024f85d42796f84e4b85dc223897b01a9159518454cf38dc7008e45d41cb7da8cf2c684d686705e89e4b78e0b9fa322770aa8355a932d)
(br 96
(pk 9 32 0x5b16cab708b9f7b788b3ee76b576c88ba5f1248a7c825f2993946b4238d2b5979e7969048588e0f4fbe5e98c77cbef789befb436bd2a2dda9a79326cd0c795f04c1c631e196cbe6767a8aee920b8934d8964cc8c240d8d48319032edb1b2441d33089511aeea79d863bee647a4123da9124b93eef2112f7bcca830496c12c6b1fc8bdbe0b89c2cc75a04238b85edf7b16ffb89c02220b5541c5c5ea75f4f71e878051f2d13e01e305a5a87b48f80d47f1b6d8c99df66d9aeb6675164b83f860f537c9035d25b75a0d03d2dad48ebc822402d3f743c555de0d120939e425c8b484a1ed84f28e25d7c220982561ce37b7bcca28fdc47411f7f97702227b8f2b444bc5de3c47a23f8317d071a6e41691070f89a117b0c83c3def32a0c19955c884d0c2d8f91c5e8234323e0d86aa7281d6b44a2d2f621021f80aee5b32a0cbec107dbe722fc6a31e461a3daac04038e5a37f261f8ad062763493115dcce5f613d7ecb0683e5e6e11c8c90a7919be241bc782e83915390718e5777b0610224b6cbcc66fc3cbe3da3c454e92122b4b94e4b881fe63cdf420bd5330625d1e0d6bde6d361b84e4bec6a0c2482454e541f490b18f2379c7)
(pk 9 35 0x5c84c70b010682e73b86faed88b6f3d96c9596bde671cd183ef3ebc17c349044ce2eade079662d6a72562103fc6b78aef5ce24425e23986e6b47b12ec60b2b896853e07f1d3b492d49b22fa02fb9b5bc5eb152aa333b493ec31ba9d5ad7ac9ed04b78d0e7c744ca31ab2f2b481a9df6c71b994970be88354b57cb33371c6eb30f17739ded4ef7995a50524beb3e6058ad91a5a15595bd44c67e2f32a4a097d4ef24d82bce45eca02a799dff7eaa2991123ba1907f78f795f6ca21910a7c1595e3e39dec7bc663b239555bc067965a5aa239d3ea2c22bf6298c27d95ef3db18086a2f15e221ee5ec18f07606172f57f2d27d0f3c99684c660ba5b4f11cb6a72163b2e8ca325a2ea7846739e505e74d80ede43c0ba36b88e9b41fb02d1e4fa5ab14bdbe0dc79e8f1c372ffd80804161a846424f96af39783d2fba46d947a62fbca0b7d55c2f383)))))
(br 176
(br 101
(pk 9 31 0x11e5d95c23d388c794edf3db8adcbf7326bec45cd00e9e63e16342207b8edb3f1afddcb0cbbb79b1914aee24f40e66388cfb7cf6c6ac8892e38c7a66cb08d6f4c509f99aefce177171ce6626627a93d5f0f9951e0b8591ef21771caa8e4b94f9a060278e9c8e9e954071e4bbceb6c8a151055cfc9df26845a9dbe37fedc20b93f3329f9a4cc792afa78f1fa49d51fba53f16632b1614cc9441c78d3ab0dbe0b99b330ccc626784abd1e9779c6fad87eaa4425126b71ff1cc61b7c7137c5dfa8e3f3eedc3b96121cdc69d332d56c23b7fcc0bdac18cb6499afb1a2f8df172ce3c1a793ef2d8ef384ee91eae5e2ba3cdf4cc098c250e4fccd0f65b1aa34919900ce94846472d854fb6f8ba450af4799b66ae6b5f879c6758f37c0844e3fa34f1acd3d09e11bf6e83046fd6dbf4244cb1abbe2e846b74f51e5e4bcd8925e89013c806d65d06a4caa62a8abc4174a896f3835862db1e01c680733755b6fbad)
(br 91
(br 182
(pk 6 16 0x9ea9977db0ff19ff330bec8edffb0d648ad3015ba0e3c8f3ed4ce6a297110bf2c4197ad84d3d69479becd0aa7bbce223f41a4aed4ff41527)
(br 190
(pk 6 20 0x1a652332edafc8a6b668bebf57410988d7ca9e854c3ad3ee8ec6976b39988abf6366b7cfb9be7e4cc97ff)
(br 194
(pk 8 26 0xfc5ccaf792e9e9cc735729fe5067efe6a66538334ce3c8299e3435833091584c9acdb24cc88c6aee153c2acd23c89fe7ef3846ecca09ad3b7f74cc151ad9a79cfc45bec6a923cdf2862be58ff5551115dbe42b4e4d138995df22b355afbb2d1c225b4ccbee341516e8f245a0d1e636fbfccdc6cd88ebe8359142b7dcb6313066151ac234f4aa8e3886ab20b59aecfbbefe97d2532cfb5ffede87faf5a8322bf6c839263dd31bf4973289b36a2d2471f7aec44edcccce5db7d64497a57c6826f911ffc0cd498e6692835d9a6fc44938da753)
(br 198
(pk 9 30 0x17c7fe8ea78a60a8acacc50c8a2907bb9b1a9523c9dc2438a88d38b67e377fccac689dcfa9eb24ba3ce7fbe4d39f8320a0f346fd992fcb77627b6651e47fd3ab9f39b847efdf26acd8d414189cdd7be92b32fd57054df1432b97fee098f2077c9c8322c320fcefd0aa7b7e47ff846ec8f32dce1cfb86457e12fcfcdd39bed244a2a877c9c7eb61169b3239acc96d57895be479e4aea70aacc82caa8e13a9d9abb4923a315fad7b0d0e6f82fee419f9065f223ee4edd37dcc0cdbbfe5b7c3a645b30e8a69f72d8908a3dc3658d2f05ee68248dcfacc96ca5fb330be44e10af185f7e4184acce6847ce634df4f097230e5557fb817bf6fa0991e3435ff854258f2ed8e673604b865389966f983516f30faf63cd32be24e0e659117d37f5491a650f1ea2f30b20e097fc241998fc23febfdbe53ee82623ff826ae8223ad7cac33ca7ebba6f19fe528369a4aed3629308bc7e1920dfe4717b1ebc53ddfb679a9dc2830ab4b4c6b1f9feaeb5494d81dfed9db3ca6c9ab2dd2f3f4ae4d76c97551fb77de06864ff0d49bbd6bf9f1d5260b3cb75ef32aca0a8b17a4890495d4e7bf8d04a66c325caee7d4efdcd53)
(pk 5 20 0x23efc8fdd149f91f2d8dc5095315827bf7c5b42a4b88b37c8e828f53d4ca7c6a4a66ad)))))
(br 192
(pk 0 0 0x0)
(br 190
(pk 6 22 0x11fd48934b6b2c7f71d515ffa7367df349b82c76345fcdee846499acaa30a85b4871ad46c62edf1c4fc5981ccc26ad)
(br 163
(pk 4 7 0x347ac88b74262509)
(br 96
(br 182
(pk 7 21 0x2aa8a0b1add79a0c15276591e159537c2f9e934bb999dbcd09f848f479588c19a53e796090774be41c63f71a69068f34311f0625c4e558d5d9e59996adf3f74ca26bc3324130aaec5e479ea98225e4cc9edc5573304b6dd0bc9d6ac6aed333f)
(pk 9 27 0x1f3fecd13bf4f9cb3f66d7d398277329da89b537fa3aecff491432f85545bccae2e5f7ee69b756a2bdc5a7a4bca37cf7e092e730a9945ffefb826ffaacfd4ed7a8b1f42a9282fbaee6dab620b7e0ce1a220e12a2d30585d732f374c8ed514cdc6824441c6fd516bbbde5f31a6994b6a3333ee7dc89380fadb0c2ffe2bd45a55af31fcad45fa71f5ef159560d04f6ae34c8b185679dfba666ee945af89911d7e4fb754f43cd3e1c6111436f84e07f70a9c2ae82ff0d622bf0a96d2a652f9be2f7ecce6c417fbf48e9b22265e51ad2a4d20e93c84907b670ee97d330ac255ca7d789a1f43df21e85d7ca388e57893d339dba7eaf88f6a09cd25c4d34e66bf61cde33f45f13a55ef6ea662391855e75d8fccad7a0d86a71784f9b454ce176c1988e9379a9d772f8cc9fe26922f2de35c4fd0883de649f05a076189f259b08d6dbb6b71e445a7fe7fa1cf2c32f088e3fe2f43899461e5f826a64cffcae2f0d8f))
(pk 8 23 0x99a98be0bc91fa1730d982e261f70cc5ca60bd9e59fa7ecdbfd2e3ef3665a9a38456cfb23d38187e5e0184dfef2490d26653e2c790be30fc0bb522b3619fedf7dc2afab1e826fbe5772ee7f0631ff98babd25665ef5162b59a8a669a06fba8dc23f415105b1a09e34cc91acc87c7d29df77cb1a8e6fa8bbd1460d656c4d1871f06c692e795dd2422b6114fa67362ef3655135380d25c2b2cd411f9be73636ec2682ef44de540e7927ff56a20a8e3a732a6d9a2f107f4896a578331e34c6e198c8e32cf5be11057e7066fad58d922cf1a6cae6527c5f8b2fc13aaf91ad4e0b5abb632eb22259419786d8267f609e766578f5371)))))))
(br 117
(pk 0 0 0x0)
(br 181
(br 106
(br 174
(pk 6 15 0x4b45f7e4bb2ce2478180706b2112c97fdc2f133033b9b2676e1f71e3b65b88bd1c3f3181b7c17fdcae3f7987f7723cac5f9996d05e42fc7b9)
(br 138
(pk 8 25 0x278d6ee28e97a7ea779a8c5ee1415937d0f2997c26a76785de7c68318d7e3b07418f3931cf714e76c8788f9077fa8d7e6bb198ceb7c6f8b22f1ea340ec6e10c53a8971a94e63c5894ae7f9f88647f9aca0c256f9c8f2debcd06451793e0b12f086b8afa411577ea69b5b85c967faa8f43886b0981c78aa1b8d444b5b9fedfc98aaa6e11db347e8337d3322933ff4db3c3edb045e24ecbc86ff9acad99e99c9)
(pk 9 34 0x9b7fa66831d8df197e52282d1ee4726bccc332d27561f23ce987659a6fbedfea63b1775375e1074d3e1609ef3afd4d5c5153159f87dafd26cd535b62185d4ee11db3c7e4737e0c69f312b4e66fb9647e6f94c2a99b366cbb23dcd18932ee8c89fe0f38e2792e3f3855d7eff79f237bc4ab32cf64c9f0b94e0b831e5838f23e663b4d98e8c45f75f713eed369926855557d75516c5a8d9e3f32a66a25faed446b29acc8548ecf12c3e9b054ed6417ff11e8b00f1e1cb893e7965b7cbc2272a320c1935767b4332b4c975dd333c95d656c098a45fe13f2b04838b4de79c1945ae0b9d32f3da49a998dfa30be46c9c2aefb7192249952e55bfd77ccacf4126aa95c47c623de8271ee2496da12c7b163323c4198075faed45a8b84bec6a62255a38634789a991d7fe52b2e38b7c25358a62a29e696f2cf28fc5c532fd05571f777dc92c64d5138acfd924ec8f24f9ca6aa4d0bb188ff6f2accd8a3266633e3d3d4db35f6572296de4712ec567338b2fb1a99079a1514c2c2e3b4a8ae49a6cfc1ff948a83c247fdcb79988fbba663fbe933cf0fca744c6fb1f492d91e8bc59edfd303)))
(br 96
(pk 9 28 0x3fe3d9184f2d7c5458a6791179818e8e264756b741c6925f4a22b8270f69e34b58b27c4e230712a48f80341b84ab131ad24e6bb53132151d053c64f9cc7de72ad25c2791d968d627eec7d0aadd142e229da39a641b23f3a498e9fcb07cdf4b54eb63898f4cf2cb5ba0d3347a890722927156d934b47a0198e7927b96715bf14b77e20f98ae15b6b7a98a38a3fce559f5fe470119e5d596d7e151faed4e3a4789e63c314e1ec9b905d27ccd4523b8afd967df9b0fd3323c7c46b398fa3f1a89944e923b453ef8e91d366e110435df47a9efd5655b34ba4d817062e0ed1e123d14838f8169f712f0fc4446887d76b77c55617399362648a272bb89ce6779854571e4fbca0b79cbf6462fabe833727c5d158446f1e13e5b84bc5f4dc90acca8ec5871619865e441a4dc932b3422168cbccf28369d31144844a72f5fb7c45e23582e6c06e12ba9d9aab00dcd6e018ba1e69a3bce13c7f7)
(pk 8 23 0x1be2fe2f9d9aed960a8186b3b117de7f88c2f72b7418f1c4f2ae229b85f6fadb84fb3f4184883c78dc888e116685cae8f713ec0c8f968dc25048a1f3a3fcbc2a4b95d2d09f8ff280e9c0d3c9e53a41e0aed378899536e1490bf3506f3b23356e5bfb09bce39c0d628af0e7fbd3658dd04829a4f9c8829b462fd6ecd79c9a570f5568c6f2d59c618e66262282471d8554ecd65afdf6830afff656e3fc7)))
(pk 8 25 0xb2cb4cdf71f8c73696a492db755aa8fcbea7d4619f9b227938a66d32997d472b60fed0f0f41a968df185a59e99ab64883a49305a7cb52ae49100ca7775189379ffb3326e4b306657635d5648efbbe57abb568ecf271023cc0bec47cf4b4bc234464c9b3cfff187dd953834cd464d813c8df4fd9b2df7511139259d52d20c452d637faf9f74f8dfbb046f51c5596b1a6579ddc5dc0df426c7dc4049b5fa2c4763fb3aa5b240071d9914aef95137e5a922f0591c440ceec9f258c647bda31777a1d97bef2c47658d603931720cdf5d9c92ebe8c7466faf966a60a78f2340e711faaaed6bf67900a6cdf068bbd4cad302c7153b38618dff56e2edaec713f2ae4cf2259ae1ffd844b3f65e1d8bc5df7a7))))))))
(br 176
(br 174
(br 123
(br 117
(pk 8 22 0x5f5f8bf8cf74537a9e837bcc7d7907feb2b32b54fcf2b59eef15a0f0203daf221c92d8ed2f25315a667a465226faa273d82a8b5e65737fb39e6ea1f2f4ad5afb97c5e36172bce6ad0f90446d38688faf3bcf256d504b0989c3e15db5ba6c0bfe1991933b7cf92b87b9660623a7a450111b5b76555389f1c7cdfbde4739a6d8ebb7fab72cc7033968cafd665e2571c3fd49ba78f7c155a44e867693e5612f25c73fe12e0d4f0f8e2466cd4f65b997e21984bf171ccc7675a9b2cc1903227731cc7d4f3ff185f5a2346f2fe6ce3a5045cedc1ceb697e397e04f677)
(br 108
(pk 8 23 0x1771d174f9a79a5ea71bf1d6fd1cbfbb1325dc79b3e7cb72eebb259e5a504c86ea712c2030ccbb00ce7eeed4776398cdd47c4710d8d66f3096b51787abb0a8c9cf8f8eeff159e7e24afbc07e08e85018ef5a0f85e2725c183e0ffc5d6af1471c0abe5d92cbf793dacd8d421897061f05d477dfdeadc32a80d9c3c966144ecf21a1d06aa3b80dd57a175762fbf02e3fe9770e977837eab4cef21f63bf6d01a90360640cc18ff3e5267906a6fce7d1979613cbbde9f20647eecaace6bcdf56d3c8333b95b41df46baa4623465bf17)
(br 77
(pk 9 33 0x753aa6efc3eabd4652b55d87a834428bf5d76cef4de43c1baf698fd1b1f4ac10d6a7dcf3ab880a565c5ffc7aa8d5794d12fc7a1f7bc569bddb3be9c51078e8eed31594f9eaeaaf5e80f199edf037ee630eebd613c19130194a9f5a17f47a80cc6613613c5632ee7cef40ed977f923465463ad35eb18967fa917093c371df4c743c3e77809ebe9109eeeb27948cba0c04fbf5f4ef11196321dff163ba8d906720a3aea2efb167f15f42ecfa3191b9613eb4c757bee49e2ec6d95a626483b375bd01b3b97da6658ca7ba8809ea355e6387afa078fe19d459b9babe2599dd8e752e8fa1df3c5faec9e41ad5d8ca56757c75e1b290ebf4b0a88faeacf323710f4e6adabc1eb7df77903f663cbfce60a07f3ec278b6aec8d0660d40e3bc5daf36d20c183f45d586630cafd7b54550d196e43e955bbee99828e709e221301abcfb098965685da67702f5167ef4ddf94ffe2ffe5fec6ad3cfdc09dfccc3ff15e966650f86425b6d87)
(br 92
(pk 9 27 0x672667b29e9f05449541873fc93e09fe5f558af6751a88a65761493d5667b3e390e33b9f7354067550e063bc57558717586d315a0b1d4706414a819ccd76be896c71b35e48cedb3c99bd8e84daf1754473161c6f167c9ee4f8de3315c5e836391993cc661bdde5f52785f061ea34ada191df7a19ecb926d89d8d468646809e4743d46b6a0b1b3c757d4398cc12dc91df55e3be7710fb531abee52fd832355d3bc77e799f5b4144e0f4e9107725aa9767277a1ea21a2361c3b7550ebea8d7652b222e4435143e279558d58f7a1dc951388936d8d5fac77bda6404f57545657d55835b406159046d0e2580d8eaa1d41a259bb15e2306cef8aeab051796153d54264d88bde3ba2780de87dff0096105099235139aae0c8e031705b5af1e9af0043171a320a6bc886df135ec63dbd0edb7a1df77897cada43439cf5)
(pk 8 23 0x186cf0d9de7161c130bedda57ddfa1ee10ccacff88af04379ea3c8167388ebf59ff5e72c19a9eff014657a6b065f0dd0d0e17b39be1b6fb8ae0c25b2ea9065780214886732fd43acf5e8887a87557106beb33187db05c7bf15af23c855220d66c7672901590bd66f2c646a6641bb602655bb1d6436d321b614e6716cbd5e24fbf116cbba83309bfd578f2a40c61957ab60d8c1486031719d8665c3b9df0181e1973a06a90e99f1c61e3f5186fd3ad3438cfcef8ac671b34fe2cf0ef509d4bc99e1d1de431f43dcb3c50ef3a427b9fd3251590b95e8c9a6743cff887715e36c593aa40f258ef3388a8c1a3289de6ab9)))))
(br 177
(pk 8 27 0x29cc04852197cd67b06b0b33088efea9e4cc8e7f9ac084e824c84bacd96b70ac753c5d398fa459e8b335a4651d206b1f0cda56e7121f4a3bb3d13cf2ddc62dc0428b85e0a2e97699aa9117d2f3e6ed142ed2a7df9660f889d0549697f8997c9ba4e5fb2b4dd40abe822e808dd757f80c2e15a59e6b53e0c17415678d7e3ba0c5e493ce355c0522fd15b4d66f7b8a4d2d8b77e498ad4f1ac9aaa7b010949eb45febe8ce0f13554bb2fc7488ad9c2e4687d24ea3a22cae921726a9e5b41167ffdd106457608df8adfeaa92bdeb862fd7d2577792fc4e7bd269a3289e58669bad54aa9f8c1117ee9a78c4f642fbae3512d9e5065197aed661c3a2f376eda54612df09c0edfc1a27a7a45599be7b010f8b6a545d03f7546cbf7)
(br 105
(br 143
(pk 7 22 0x2d42614e4038d113affa9e40e0b767d06d94ffcf1dc5f3a1ae9c0a29ff453ffca22db675055d8ea316dc438538be48aa2237aa9e173adf9674653c098cc6f60aad4d2d406ec26855b6b753ca34ebb3a3d88617128e632689312df0fa0abd695662eb3c8ab753df253d35d55c470fa143eb9271252301396306efcbf4990f441bd21f49cb5055b03)
(pk 9 24 0x10b9f45a1966f23c6ad9e636ecfa63f93197f5e0bb18ae17a791f743ecf45247fdad026d796abf8ca7abb484856367941aeeba5745f757277638dd717cdf824c75a2345cbb523bb1d3d5757f4e06b0b89add27bef1afc366553a0c47dd04eed8e147139f3aaba055c27fc2bd6aac55f4e17475bbf4bd12ff38bde4387c140f32bdef90949b2795da0edb3389c5faf45d1d6a23ddb4d072a0dfbceb4e5da77cbbb23df0f54020f03e17aeaaaccbf9e0af0bac97c0652140f67bb6bb2e82fba395fb3d6566ed82f4e7705eddfa064ef44f0104f2c0a4306641bad595d559dc1f290191aa7a077eb2d56f435af957744717ad007e47731d3ff9565ad579b880bd49c88577f8bf5d5f5a653d69a888b31a39c4d65685756e37cd923a7a56d17bcc7bb4eb77e88f0679093e46ca7bb3389ce8170943d388b199c9a6e91dfa222eadc4cb3eec1dbb43d74aee99767d19f1adf))
(br 213
(pk 9 28 0xbe3ce31dce48ec6a55761cc3ab627268fa3dd1c6f7a0ca25e67ea51125176c01bf21e885eba43b99a6c3438ac7d5f40a1aa9d4fff191c9ece17fddef21e0c2199c49a7762af7364897f4f1917dcf6f793527a0c3b64ce635741917aec1e113b9a6f23ce34d31227538af1e98c74ce797dd446c3385c5b4e645012ec286f04a34190bc0622850ccbc6706fb94910880378cdcc4f02a462bafbac5158faa78af5dd55ef1dd7da62fd9268f8d3ae8be15ef02c182ff7269e7fe49f70f38dd6ba4d23aed060d97acf486b0e86d6dff8faf7a9caab6670913a4b1a2f5709c360d9d5c856985e8a5762c8ec6a7aec2406663902b3bde877dd57a89f74d4185e3612c5aee8c4cc6d257728e385ffe872db1a12d3518eeb2ca0d82f0dc961923598ac7d5f693c849342b654cc3be3293a90d4f51d68fbe864d0e40de67beff2ed55ff24ad07b2c03bd04c5c5278ac9100f4873ff2280e317c24ce02ad3b9fe7d0bf8c3be909a4ac99d5c22c6bba7877029f6fcca0fb8c6c11f7833978168b49d7bc5d1445cae0cebe6289d2bbcda6f49ab259a78149a4707852273dfd0ceb282337b134a747c6511bfb814ed978baf33df69c7dd)
(br 231
(pk 8 26 0x5b672f0faee05172217b1a56c59c56642905ae8beecae2ca491fbab445998e61d5b857e97d999c55b8c6fe91cc39e36fab4e22f6795d398292ebd67ab56e61b3d26c90e772249eb52b16d66ccbee99af99e24fd338bc157731adab4bf05ae97ff759934c16ec35e91595b330e65f6e41c67ae897bcf7d42be31be145efbab53499b2843dfab71bc86fab413142aae54db58b22a9cadb54895c2cafba99d465ff71f72f2b1dcad4f5a79e59ae83bf7d269790932c18bf20c885d44240f559cda4149a76c15948ad787a2b59adcbc2f9d2bccd658c771f49c2f5faccbde833c9ed77133c6269d09050b8f4ca32fdc4ead47)
(pk 9 31 0x743e6732f7423659e2e85f5a1103e8934dd490b9dcca07c899e1c0b8d1f72f11b5aa7959baf2116e938ad227f851b37477678baa70da8d5cdd0bb0d4602a759afafba8ab7198d41a8ddb1744e1b3cb1d74c60de170a05fb8eecf575be6bcc673ff31d69956a512b043ff69514f4e93d833fc6c0f8dd74fb978431230cea9ec6732717e4aee34cbe1deba51920bef44cbd0ef8f95d83aaf05d231e24279de6701e2c2ce42783beaa5577aaf72395565a4f55e48d25f13bd260f8322da02dd5d8ef172390c2f5749c271178865277e442ba4586e424f67932af5a5a67fe3c6841afc8e03f739aefaad8c218b6b1a2e85c04ff72157644f61dd8e9cfb9398de436bf492f22a9c26a7a0c05ef5dc9aa2cf093c86df73d89d76479e8f2ca10d243e051353cf60246bcd8c3b07319df74dd1cc07fd4e92ae1dcbddd02b90b99c06b40986f13819fc47c76d170befebb5e217b754f5b80a47b6c69edfa056369b9aec034532844bf0a1bc8a22c5b54f3d8bb5d69c7ea34b1a3b817fd6718aaa578c906f0c1b475b8097a25760de79c99746491cd6e154f2291def010951ab489d4168b19bf33))))))
(br 146
(br 159
(br 163
(pk 7 18 0x2af9da53bc062bbaa7c3090c499ce1f250f413fb3ed9c2187c9f0f43227bd5d23744cce77c907d46ba95d24062551becce122f3f0363e416727da44623477814ef93e4a0e5e92aaf21d3e09219192a225ad5af7988b091d1583d359344a1f3295cb3750d69e1)
(br 173
(pk 7 19 0x12a3bfec9ed52ad1376c86bfd5f89943b4ceaef9f612985e722a084d49c5f6d251bf7ca34233ed55610eb0da4bc5847a3eefdba5fd159c7149267387c4308dcc7819ae91e067d9f845dd4d)
(br 183
(pk 7 22 0x458515eb539c9bdd23bedfea2d6e1b06bdd04b3becef37749d0e99d5d567c4195e8864fafe0e0dd1a1c8706f49f9e50edbd52552554d34779adc4e1b222cd248a8cd3a2caeead3862c8f889ce1dd25843669dd8f)
(br 198
(pk 8 25 0x7784527c2c35fa286d45d443392fdce4f8363ebb994be2495e920b4da75e2bb4a35bb64d2fa6dd75bee9e6ead322bca471ada53f4fddb0a9ce4baddba1b3287da49b3d27a1de36b74d112ae9bcdf6b2c3439bb041b4da0ab8838d93274aa9a3595c4dc8c57a6275ddf6b507cd35f83bebb8cbad4bee734e3a0f7a1b620fa70f0e87d77db4aa2f32b8ac3e4db73a555bbfde525d37a9cae269ddd07b6427da5656a5fb323a49c10d874f8e98191f69870eaabbcd283a3386235f124caef91d26b1d7a89ef30e867a8e1b37ea1ea21e9ce3f7c5d443138c55ff693da53927cab450f166bf73a32ef105d55bfda6a8db7c465def158f5d446c0ec315c6cc375225fb0d260f5de76cd34f929f62615d92f519755a93ed304d259a4e1c59d3c26c71f8f)
(pk 8 23 0x293a27a9c6b695563c784565fe10f9de257d86d3d478eb4d0eb3512381afc3589c3aaa56ab2ba617dafaea4faeea30d97d457e8f23e1c4c1361a8a1cfc3f76c14e1475f8146f1847135929c147f66aaedafc36440d5118eaa8c4d0eb206f0857244d3f7bc1b21c94e9fe69bf5efd8ffe153aac7e70ace312099477bc7564891f368d23ccdc6276e8c626d2a6ecc25c2ea6eaa88fd57ec30a29f4ba4b33c40a4b9f814592be10662e9de0d8fc8c9c7)))))
(br 163
(pk 8 30 0xb35227c19889a6a9bb0513c343ea3209104cbc8fc308c3d4906fa0892d13ce1f928d0464818b313d971488f46adc15f2236db08c1911b6673dd5101888230fa2e67252bbacb2e054120e2eab112691cae362b8445e46649e10113e2f3f07c448236d2038d34afa27e7b96139c46c7829de7eda04e33518cba1ec6af380f1805661182dd1e8e18255dd7dc44dd3a55a301377a89184f33af44c7ff62da7098d0949b532a3c2293d4a5ef53c8f23c0dd8458d631d097393f5d)
(br 167
(pk 8 28 0x2ff816badd2bbf74f5466ec93fd1d8e256adc4dd2b20b1aaea4846bb6eb920ba9257c88ab5f2f1adcf1bdef333b1db0eea9e7b6791d77714f363821224c1a239495af53de72927375eac838d3e58e835d02bef767eb3da4ce123a5e63849f7d282a2cb54ff2edd763ad8dd5b5f755ddc559239e6fd823f60d596db9b1a63ae8b65e4598d7e4fb8af7a9e7b3773d23316d128ccabac69c8fa9e8342b922f571a71a0b74cebdfb07ce7c4c06b306513c3d166e6f93e5a4ef7114fd80cdd34d92f14fbefc7513118dd528701ba8bc94a2515987eaa7c0d59d7487d3cbf5192a4ae4aac31cf182ba5faa2f79544d65a5c738a3acf2f90775ef5901918f)
(br 169
(pk 6 20 0x208141691849fae8940bf6577abcebf0fd7ee26ebef1cebb1b652402ea4e6515e6c93c4e69e3fb86c8d)
(br 175
(pk 6 27 0x2cec659993e0aa9ce4bbae3c41330b48bac77d8498c04298d3e63cf0e40617f288b17f18571a416343c9ebaf798fee01723e52fac2b35b6fb5f91ab52f38adc9a1b)
(br 105
(pk 7 27 0x2ed8e2b1d55bf56e5f66888547c738e48db2ef3846630c85d4510c7d5991bf2395dcd9c66089cb1a04cf8bacd5b91afdd33ac92ed36d7e2b8b8cf8895c8d63afed48f76ffcc6a48f5d86c4ec6ad4cf85daf5dcbecd114f935ba71)
(pk 9 34 0x75abf743b0d65f6beb3d62914139e8171d4455f95149ebeb3c4c87c6b392b5dcb2c767aeea2ca6ea38dd2f5523ebc592f09b3da4470e85dd438359d1845b58632ec6a7387a951f2c9ba931b639caf012fe6cd33e8277753cd269c709ac81a2e1e80c04ef5f4d3d4b29ba2caa4a3771c7c9303d5377619a7ed461b04e1fae2904c5688d2a2734da1d4faa1ffbc7957349b553389b24ebe2ccad7b348abebaa1d449249f3663e95f59e8726e89591ce78465c69d402e7513abaadaa8356322d230becf2acc908ddc242d8291a23901c58048b2ca2fc9256455db154895966936a1cfcb4b18285c236b8d16c16d225222da58df6be2de38b68aedb16024e75ddb63445bafbc63b34f06940c4659e79161bec3c409cafa8702d184f8e51b4ecb4cd9658d63bfd8613e925d945f052e845db53dfeb35563fb817c639d9eed8ac4ec64463d37bdaf13d1328ba8e69826bea3197fc7364f9471ca4cea3e67c44a32388b9ca63c639671a885513c2316d0f50ff94f84700d6c89d5c93ea30532b48cff2f5cc78f3ee4591ff65e09bde1779c2323beeb202d35196c25256b775d)))))))
(br 182
(br 171
(br 173
(pk 7 22 0x37cd2aa0c9141545a0c3622bbe1bbf76d458c20ca0d46786552b1970f1768a5c58472309483245694459f7f4e43d7d2dab20aa9c364779c140ce1c90a279c318436b37e0b09afa9329c7c69a0915b0901)
(br 183
(pk 7 24 0x6c88de3afb55116652285518a11496927cf24506fe49c24c34734dfadb28f9c221611059ca884d90f3f5c6d9e0dbece8368d5548e55fcd995566139d088df1e2c28f47b8148fa53efaadfe131849f0a925a40a47cbb317424f2770bf22b33bbcaedbedc2134e32c2c3781786a3050ef1e73ef2478eeca53d1096f91e270a8acb6b30983)
(pk 9 27 0xa770eee40b2709de4061382f5c274dcaa0836a63cf2419d50195386613f0bce2675ea1674ce153ee88ad2a03a651719b0c3bd38564e9ee62c4e1531e357d3384eb0c3c531283208eb050f0aacd1d453dc646c6743bf501aa8d0f4dcf82c887444a76441fb31938ee63c698e9dc3a4ca20b489becca08df70ca6b236318dd19a50184c55220323b9698c2022e86f0909f85e7251664f7c3470597d0f12e13bf7d1dc6e8cb330826618664183184f24f80d611611bc0c854664613393e7387de5417c43797c444b928ba2bd317f87d4657543c26fba73a84d664e7f818f02d44e401a294cea249700f4ab309c9f72aa01ff819c3c8b494ff38244f06114113b4b84f23bd92cc37833a79230e480ce1b1e99061192b627cb08990fa71077e8e020aafc14a6033c93ea33558da1bed26cc659280ace8c0541b3a1ee7cf27389546c6a2d9712dff9)))
(br 159
(br 151
(pk 7 28 0x45b75984c974d849494f0c9be26443f1ac2599149634d2fbc2a65048db8814d38ec99cf306cf22555569b02e95bb4cbcd30a88b179d18c7ffa2737e7a09134eaaee9a4d366fa5513e13b9796933afb1e1d158885e4ec786478548f3add3ecfc5dbb)
(br 121
(pk 7 25 0x17e5f4b305f27dfe186f2fa9fcb338b3960df06f4c35eb9c3edd6930c2f95c588fa213396bd6a47c19999699ad57c0575cb5b8fc3efd41220bed4bc15d0ca4ef33e0d412b397bc5d7c945ad66641be99c4cc2cf40583cc9e4d2e95953c9c052b2ee757d7faec5d0efeb7534c68b393c7e83174b72253e77c449de9c4431208b88e2c8ff4f9be89dcfe3)
(pk 9 31 0x4d65906e16951eea79be8213018fcaa8eb76696e9b6639c60ccaa55c6970be89883cb269969723d9fc8fd05a55b85026b7b31fafa37bf40cb49a7e73198cdfa8d447e14a8332cd610a84bd54adf9fb965985e7e37966f389712dc5e478a8fdbad7dd80b66aa38e971a4791fa409b8e3594924afda577bbf616707baa28f6bd8d6370afda5a54159a7026256bccb447085895a5695db360a4aa9de698f3396644b0bde634d34b365981985478553db72f52513d55fa0efbce7799c494e8f3f74efc9eb999f9a3c2a2b289849aa2da6b52f8e1a2d2378ef4b82ac666f8e9259c0893b3ac2178569c271efadd773285175a66fa3d3e0aa3e27a096a3fc687f8c2fbe944ef17577d3d37cb5822233ad63cd2742ee320df447f969814be665b8264ad5a69b1f96d09c22cdf16d09451113f1ec6f3b885e0c9f11f65bcebe9c85d63627e19364738a48b74dcccbe9e82a7c5b4ce77fe9ba8f3bd86672351f9bec6b5e2e991a7c9b23763e244cd0bc29bea2d76052ea9e8aa84793d17eccc13d14d29dfa74738b78f37d8de2e9088168af88fd3f65a9fa93820337123a9d04474199e32a98f2d3355bec145ef922e981acb09defeedff5)))
(br 161
(pk 9 29 0xcffc2fa9e3dcc6647f855913ade7a9219c9f47a66148815ff0472df3ff7409ffa629a53c4b32d833097e8998cc6274b2ea70de47f6cdf5df73185fbe02b709accf5c76e9fca538a88372bd10da56db194fd75997118d3d99afc976189fce0acd9378d1cfc93379df2c69c514c625fe56dbcaeba6682fdf1320aab3f3ce15f2ab7ef9ccb4327a7e176dd8b4d9be45a4364d2ccb9f53ee80a7318437cf666051502b74f38273d2744f1845d37fae088561b4afa4d4d994df4cd14b27993a6d4ef95122bc96ed2b0d4e44f6f9cbca8e37c8a1fadfce677ef9e71bd6dbe536274f8e7d14dd67a8dbe37e3156dc1844224fbe47e45599b3174f2c341a9c23d996c9ee1b7c6ff5c238d0d96e4e9b2642205bf7cb3f391dbeea59f9447565cdd6782f4cdd0a798cb4f44d3c69bb6456d238667b77ae9b0dddf04d6e89e3af385d831843788a39264df185e5319b748eb741d994c510764e70fdf4f2051d5e858e6bf75dbb0397e61028de6969c0cc4d1a79d4e9f20cb0bca795b8c3beb944f27c8e0cb38c30cdd73ae8d27d9673ff1e0579892f)
(pk 9 37 0x6f8fb184333d8feb96eede53c96101acca0c9bdd09a5c15f38751d56c691ee22ee3eef99f7c83b3d9991e5d04bdd809be67ce64f8bbd72923a668a75ecc99e33ae379db37f346f9f801889d494cc5d70890f806b65857e5e1be2429d72711e2aecfae9275c9df25aa8d6db4d8614b6dd25c9e9f8976f8df332f622cd178eb91be0aa664765bca031ffaff1cfb19d1db19dca392e51858f249d44ffc22558f82757c9ec537e450540ebea4a8dbe33afd7bf602b92e90f15f660522e34558f23c9c8ab320bd717b7ed229392f96d3e8333e78edb4a8ee6046a976d46f97eec2293afb10c45b4b1eea4505bb3aaaf27c433944f04c0ae2917ef8ad18a452723c960ec7ca8e622fbe23ff9ba6fad91e459d57ff647d92ff3c27b325547cf4bc0ea6fd31e3f3902e888f4f14bd8df5b1bf258d08c53a5e4e47c13aa29faa27efa9c65f44fb7dfe1d3933c7a0928c7cf8e7cf5117a3dd4c7f1139496c3ace2610cff8224c647b9f5c39834733a7))))
(br 194
(br 159
(br 125
(pk 7 22 0x31a9988b0662ebe45e9e856d21483e6d7bf449a4f0977b3375453d267057c0ad7d9214f7de644bd0f9ce77d515c571b5167e0fc781363565a4b6b85047e2e83252b3ae8d851a0c84ca423574f2b3597d8499fc6054e47ca5c29c5faa7a7a575dd542b3f924953f74aaf259c68feb883cb1e22da67d8d7c91c4afb235a4d3b099c1bb3bf)
(pk 9 30 0xb43a54ced2796caf422be24fecdf21eba17c89bf067dc7888593c5d37c6126a6f6be4b8abf0defb3ef4876c9770b1661bdff6436820b02e6632ecd05a64684c32e2aecdf2fccebb0df1f0e59aa9a61d7f8efa49dd07a0ddf5f6e73844955f97d8fd7abfb326b758d5df5cd28763544365f4924c9365baca06d9cca2b6992672abd7abf554782c944d0d84d93d75506a3a1bcaebd2492aec7ccbea26c87ad5175089d2fb332add9be0b924147fd98cd8cfbbd08f5c2241e595a1bc582cdf47b1926660f8ded273e77b48f48fbb196e17164a0aabae6fb1baa3ce70f49182efa0660b69bd7da3469ac86c8a0a89be8f2ae302c3dbd29ff66575ecc7c761658ba577ddffe85e1c3f22f5fb1a82dd12ac9d7c4ce24e1fcdd4bf1b5dbc80cd1a1349392f785c40b31bc99d65d5f64983d1f1a432e208c19a0c8e7eff99d498d9275248bc4d4576c65dbfe0ee9557eb308cd84e99c8d383a3f246ce93c2675c5f4ef08cfba11eac13cbea91c3d748e4b9f0ea4c674cef483d10ee303089c95e8d85f7864b1a1b750dea2c60b119f1738ce11b856492564db08d1633ee9be73f04a58d449309af4e2aaebe71289))
(br 163
(pk 8 30 0x11873caccde22da6da93c3d066fb8f2ee5f671ce9f19ef5a482167ef0933923f634822392e22c8acd5595df2fb4939d39f423df51e36113e4eee8223fdd32b1a29e111e9df62532e1c4dfd25fcc7e913c8fa4ba9d8d1fd7897dea0b6c920a341641478102316d55ed2bd6347c112e8d2c2a45147eafb1719dbac6e1679ba162426fe9958d1fad4be3e88eddb37c84c3792ebd18d267384d96251efbf380cd1a671749f678894b84f9834391e7dc4670958d8a4322a64176658412b38d1d46dfa0c9e416127e41cb2e732f0fccdb04ca91088143b482c22836448e0d8cf229cb15e22432208bd50045e3c1f91b30fd8d651ff63ec6d071b5d)
(br 167
(pk 9 27 0x321a6fdce7797e9f609ef886f348b83211833414695e3f6790c21ff5e3e62a35f67fb882f0411a39231fa9e2da1fecf5e2eda7687247c64ecb8abc469317e17660b92334866a43abb2b85c0b23e308ddf2bc5c5c905d75f9f78c46ba55916f9f75f7d9e5443a4597ec6938452e5717f1bde08ccfba33237dfe2f72598bd7f3d1949eedf4712e47ae8b09fbe525d48eb8be45ba16d2c667b26369e833fc153d3f414ae3e49becc6a5767dd74b3798318a634cc099c48d6cb8bf524c83ba93c1624ed87c0af29d4e708f96ba952bbef24584fa2bb89ff4f0230a8a391515d16d11a39065e0effb99f77e1247d563595fcc57d9e4e293c8ebf4cc2557af58ce74994fb31bb24e6b353d8d7fd7045d75111657630e7aeb7ba6f98e0a0c8e2f31b664fa9f91fe11526743a3acb1aa0729ef25fd74e67e9ccb3bf2f3a9e608a5f64a1288d52a7898a5c4133fd3e730c8e4a526291970984a5b5b2eb31f8f)
(br 173
(pk 8 22 0x9b3ceb09788f52145b4fba384ae53609d74ae84c7ebd4d8139fd971705c2f131fb1a459e49b2900bb615058fa2ea0d745e5f5be8f0a52e26bdcb3aff605296791d1ec5ccd7e11a24533d6cc5d75f683175f4dd22d3305d5d7dd1e93d7ebd0b3388f17d26ea68c5cde34beb7417bd338d9f6f26fb9c1307c1f8f23f16fb97d6f91f2cba34b0a9e3f0fca4b6809a6fcbdf8b65c2f2c2022daa78fd45d737e48456ff45f66df6135f8fd1e190efef13cf2436dcf85df11e233bce3d389972795d70a2893fe2998fcf2aadd37dce0bd37244bf73842c6cb8b84de7ea6e9ce12fc5e7bd12494cd55f1174615e83241c7c43aca5efcfd3f70933594d0e86dd5a6b2dd575f737d9625f693)
(pk 9 34 0x99840922bfd07f231630fcb4a89bee769828f2ac2ff09b2c6f34fef24c664939498bef2b1a3c4ca2543a884df70d82d64e10a7939e4afa73f26fa3d8d7a0406cffebc90dff28f2e83324755e7384d1ec6b1817ae2e938f88e1f3ef24be9165a5c0a1905b455492404fc7cbcb4d962e832fbbf2fc6d0dfb699788ba3e855a42327ce77949199436c68f131abf014717fa6c692e87eb8fd9e5269633b3004893e153aa2846084c16f38264931e3504df4796116d659155e20506634541cfc2a9909bce2e86f6598cd1f611cfb2e16d70a924b1a0b14a7dd70924df57ad28f41d980a27f60d9ce57889b4bce8252b327d067e7529ff0298d0279cfcb608efa1e82d457a7bd3ed9726ecce72489bfc1be32831f1cef8b65d0682b24fa1da5977e2e4786c65d506f7949f2a3dd56139f877ae6785925668e24ca43e8f7b2ff70836b38d3ce02c91732ecce713913ceb307ff117064260df0892f)))))
(br 198
(br 159
(br 91
(pk 9 28 0x5f8d63f0aa8b1e273bce72452c26eb8ac375da47994d3d7abf4d85fd77381ae3d3dc320f36ee74326ac532b1a77aca0b0cf34990723516eb95e47aaf73e82dd064fbbd8cd9b84bd70927bbc48432f74bbc46f2ee5dfed7cbd70b164bbaec69074684dfe2da4cc55db3bc3d128f9fe66956ef7ed284c3e72e113259952cab8bf8d07c896718cb333b7069caad86de3e8cd48486dd4161cb9e6647d1614e341dd722c528f75e5452eda4f7e7c8a691f07dde5fe5aca0996befb2fd5c77c39a60b23dca9cae9984bed96f3a4c4f47e796c37e5bab8233d724d11507a4d3f6122bb04ff39c28e2fb33aed262fa91ac27aa87a83a8b55ef39c9a79f2abbd9607ba54826bf4981a131f0921fe87791a999be5f1328775d458d7be1b25c453bff4e4e3bf86bb822ef61bb63bc326e8fa88198775e7a62f4c9)
(br 151
(pk 7 34 0x8678833d313bb64b8433c89961064f3227889ffb7a0d53dd313b5e4504e3ca336fbe5e525cca9b7bcd3b259c682646ccd32ce1c3ed265c5913d1eab65dbbb6d2b5e5f1ac577a9534a2a6c193bc166fb1a229e95cb0ac9944aa45e0b0d95792dd23c1fb76e8a84e65b50e7571b2c8cbc2f884da60b4f4df6e94b18ae195e966652c2c68952b54f22189)
(pk 9 26 0x17e4126f2708ce3cbe731e4fb841647bbd8d1cfb088f984eeda79e2c227a8e4624f2193dfad5dbc66464f7f5f1064b683c90c4f7e24dc9db5c2d24f98c3263b5468a2c6191f02d45fa229192107f4aa4ec690c3e92ae690191ebf19a7d25e276d635841f34a346f126478fbec9ac6a669e9be58524bea26355c5bd11072305a4973cac9678d08bf63cfd3f2cca4fcc76d227bf6d4dadd4e05a3d983369c670913ecc327ea0df6ff4796867eb5f4e9b04f610a916fe1ceaf39de7243bccae879951e39f23516755f5919703655f66dab3bfc31877ebbbcc83e163b333e0371d5479553e59c64d341eb697fa5e72fc3365c39fab361bced258596eda510f9383ebbe3531ee90e43d16369bf4cfb2d6416dd691ea0718e1fece7bd1e724ab0e1bc971f9b087df11e7840b9ee0d58b39ff57ac3113e4abafc94a4bf0561f3bff4134763827387a6530fa8fc9a2707f4b74ff922f08abfc34cd76b29eb497d1ebbb184ed4c78d186824e446c3be489)))
(br 161
(br 180
(pk 9 28 0x11c779f1b32b96115fde25018f1fb1e573f4bfae2b91e0817dd3f15426bf10c1992e4755a8e3c21d11f9f469abcd8431533673317f4f2dbb6d32f87d332c211eccbd567b20ddefd013e4fc2bebc5d2348eb32a7a88fcfa639b0faa796cae17ee809fb37d7d8477a0e1f547fa10e072ce0c8f253cb7cb32bc93614124d45cfa49612af09edd3f443f3149714e2f8f0d94fdd41b4d04b675f195d3337cb0a48abc278d64bbe44594ff391c584a1a466a253f4d0667f04f08786199fdb6ce7a058bce8d60b4380a6d56a7aefbf547d726f191c7d267e6a714f3d82097755b41df5187dbe0eb0d0e82c686ca7e301b3066cb77bf7c0ef8cbaa911262b9f153d65fb66a23ecb75798a71980b4c19a8d57a4f8f15505f287a6da673e579366cb12e3515d332fab68fa474128f1889be51c788d2565bb68238976193caa93658e7f89678c0444dfbf03be3a2f878c79befd058ba47d39db5d7ae27bd7c629f1f0bcc4f)
(pk 8 26 0x2668aa7ea3e961065664379da42e5b0fa48e73311613ceda5841959bf7dfa152f05ed2743a23d556a323e896f364782a7526cc3b3d0153c248f7947144ea689b79111786c4e5feb9449ef53ca0a98af979cbe5bc7bafe620ffe79559ece6a24b8489c2eb759bf566718126b0daccfc4f5fef213b4c7ab8191116d6108766f38b5a789e1ad2e23609ffe52cc8d64e44f0ec7ab8743adfb70df159b29e8a9e12479145dc20b6b9b874a228afd7025f9610c2056ea2a785c4e7b59e308d175f89d77d6daccff743c97fe736d1fb9f7c4df2ccb37edf953259ddfbd091be59c78b88fb313e91bf4e5e1cfa4f1086b357349def8a9caf25f2e183))
(br 167
(br 183
(pk 7 23 0x1a6abc93ea316c2d44245d7e9448fdced945fde7a732ae1c8a0583e4556aa1ea49cdbe22e34fdf39ff8fb9db23291cdf99873aa1d9997d2ab39e113c615df065db3bc5d656e8a1a3b3cbe18689611329e9ba1f7f84ecc79648fbf57)
(pk 9 29 0x6909a89ee3df134eeacdfbcda50e91088b91ebe38b1f8c5f9d1ad13cef12bc835dfb1a7c1109ee99533596949f457ef8df3f1171a4f7e45842a13c213f1eae478ea665922796309510eddc13e48e2d85acfdc6389e27d61375ed46650ea3f489f5f07776c89ffd0909cb0848fafd67a66ab5dbec2fae077751ecf7949739936c8f32a8c3bba9ea9e76d2fd9f0966a3aaf73819bc9261d6fd1c1351acd3c15dd16d55e124311d4f3db419a27bf7d5657132f884865244719f48c7c473aee929bbc21167b84bdeafd361bf0656111a5842e8bc4f2f3199478b0a97d8322c279497efb85cd5699a9ec688f5c473c87d261c92174f51e5711ee7d75599e4799a7ffc22fbc1883578cfc69bc7a87a55658641e1ccf4fb1a99f03834f24192a30dfd87a98d68639d3dbf155bfef08a664a5fb8555944e3df631f45d5933fcf74c7d7318899bba66b7d66ef829f9798fa83ba265568357289483db533c2d561d22653ce1ce336188fd419a8c538d449e45f1252cd26111d751f2a967b0ba9489a0729e52271d38cdf175066f20e85c271ebaf6606e195cab7b2921c7b9))
(pk 9 29 0xae27c67d3297753fae2e936792bac93e275bbaf9a1531ebc63239bf3656519a9fba755fa298c6fa966a8b3d0e998993f0a71b3cc786124715e673d022dc92e1551138993f6359a1f55d3323f986353ba471b09f3f53dd7ee27c79d3c2ee4c65be791c932b809e5861b531e37c02ef57e2e5ea7be49705f7a61a5c6b6ea089488cca1c1a93eeba5973d9debf53c5e3c08d8f53fa9329ee48f2da1f90c0bd07fadd7dcfd3e9d7bbc79f717b3f0c75c5e9ee1267047ec6e2c22dd6945b4b092eb66182ff79b30df770a0a8db08fd9afd0230ea96c431adf64d6ead405339e820cbdcf7ecd7086c054f4dad47eb2dd63505af37eef81b11094bdd863d36eb979264b8b69cdf7014145154265e218097aa44877fdc17456bc565842b2f73e9e84967f504176f93e99c93ee6984d3d2465225d5047e096fa3c3376ff))))
(br 190
(br 171
(pk 9 34 0xb052384d04390551e3cdf2d82d872bd789e6195998ac2784704f30d1cc69ce2337de57f8f12091c4da57de480b72820bc235ee527a3c8e1b5f478abc5a57daf68c5184b1305846e537a1c8273877c8afb69586bdd31cc0e06619f92278298d1c8b08c8f92787e46f077cb3ef86f5eb86b4f967984329beb36194b4c23630a2419f1fbaf8d5ed989c13c2634c222c670ccaf108d66378c6e419b860da876d5a45d7634df678ce22cf63bb61635f6150e1b05845cc955ec6bd09c7c12e75f427475a9270fa9f70773ae26826f8fda5f9b315b648deb52923eb5c212f206b1f65fc8c23f53c244efbb860cf911e3dd6fc33219912c161b44fe1bb2cc46ae415452cb8fcbe2b9cea2120b1302c11cf460d71e77b2cdf1fc186f2886651bb1c8348f419cf8595c5ba31cf7a2651f5c4389a8b0c11b3e8c11f5c610dee6298dbb0f47c2381b662c2cb066a38711c4dcaec8f73a07090de5b4067465182f0ca31330db6afa833befc045f761b1df8cbec2359c9877d2b848cfd844cef2c20b73b2fa81972089ec2b3f895c36c50c84f058129de1b64446cbea0f8de0ab1fec35b4677d9f129151846b416e6499e752386f397c4ca0d096584c16c6c90db189683e117)
(br 189
(pk 6 21 0xa3e5314b69ccc7ba3c41df3e5e55e21b67e8986b67cf3e116dfa617ef8ae257e474183e9ce66e46640a97)
(br 177
(pk 8 20 0x14f3ee23dd8295c7d37d1a844e8b886a62be4bb3c4a99228fa4cc6f3186604ddcb2e610430bddb4c4f8d133821e272458e8cfb829bf4469fc91c789c926f28977b13df97c75c73c785086332ae15cfa4b8f9a61908d9946789468e06d8592309d7153e5be0430a18be18502d6d13c93fa12151e2f90a1b1b9598c33317e4689dc953e72df64d2bb197c1986f33ebf1ece666fd13cf40a25cd6c68330deb32b99f7e89c8a99a913dbb2cd96454cd8b1f42a57328ebf44fc25f73)
(pk 9 27 0x13417093416d53d1d1e84f1f874b7ba4cd76fba3dec8f41792081b2fbf4af059df781cbb055ab1b0d8d268fa5f3842fae16416a2999ac14f2e12d8fdbb777e208ae3fad3eaacca73478a33f23144c665254f6345c757e7c910f29f55c17f93b9ba118f2705c3b911ad562747377348f0bf5c63319df756c8f1aca33b959728cfca4fbea7aad9abf75ce7fa3ef8d7fa77935dbad33e89e57618fdc67eab53d9a5b199139cdd75fcf4ad0baac46ac32944f55a39cde50163dec139e966b609feafc4e3f999e523ff4fd5ff5eec3a9dd3d65c794abc42af908dd8ad254f559cd9a7b635c2bf0ee7e97721cf5d76b32834cc8e75d76390b8fa6b4191c3792e158f2284725cee5f11c3be965d0ef91d4f57a158d668ddf92f88aed06c6a667e2ed4a677efbe983a25efc8aa59a3eaac7e4d4cde6619dc8f170ef8cbf30b7452b7668fa444bad9d71decc3bb3e39730ee52b509bccbe30aef96f1a1bc7b12df))))
(pk 8 29 0x2e8745784d13c854751979c65c7b3acc81657996ae02befe90911e17ae1e63c6cd2050b0dcccee1d37c5c3199d5f9584f8d028866ee944f79c0b47a385d66465c6d69792311dec178275e9e3cf5a7e3db4bae133c9365f37d1e653c84fe20cafc9b6779d486fdfab4246fa3d8d770bb1a528249a388fad0bbe519658163ba9cce2fb5438fbead7909491cedf0a15e2f66b1a272b9be52bf7c85d19d279c0ba4e7ebd74dd690eb3d4ebf2b17e8d050ea789d64a537060bf8db2637398d491b21d266f89237330ed504d27c797ed22ea9f741b5fa9d06fd5b8fbe7e3b7711cbff9a794f0999d5d3ce671b08ca3c6893b35a635fb4c153)))))))
(br 174
(br 146
(br 123
(br 117
(pk 7 18 0x1bf6b2bd2357e5f8643a4b2b4eef8e902d12ca882810e27d0dc13ffee2886a0d1d2fd502e3873fa47646b3d8cea89f6bfbd34abb4a72050d7de9ccf2241d546295051afb79cdfe8c8eeadd21dbf3933f4cd32040dea32e56b5ff12f)
(pk 9 24 0xc3194ee9bc75f68387a6b8c456173ee02c6f78e8bc5632fd4c7aa0ed9634643d5bd579ae22a343cef5f4961b165defb0648d55cf0ab022f0effa22e47214b5bf551d0661cc3bd1571cf9bf69465b7befa421afce50e06398584eddd8b98cda4199cc8e1bc5b6d4710c8190353d59d514ae0cadcd7fdcfbb88bdb2ea317c13b57f99429763620dad908693dde2d54e45bf71cb77ebfd27866633bd0703b7830bfc5d7dd6b6f16fea17715943b612de367c46f43cb7bbc25a362783be8ede28610714351b1cae2f0dbb6dbc1a31ab5505f6f756782daa1df172518aebbb535f448e0c81a143785c730e0331be3d43ad73a98811f0b7819c806ae5faa832148a22fbdaa90e8be2fd1eaa37dc01eab77dcacf8e940515f5c71de870cc21fa80c860cd6f81ceb37896575f71f7cedfafb1d6380dd861fdeec61018bad2bb6ab01bf2917c060ac70fb7e3a3b7ded49bd44ab0aea5be085776b51e2e47efc4f8ca9cc310cab55d7bcf8c15e8c30b8e3a529bc4b6791f7af4066502f57f8e8acf6d1cc102e38f13abef8897efb872ac443acbdb1ce94ad52395ad19d54737944577661fdd9f4f77))
(br 155
(pk 8 30 0x34e9be5ef338a3d66cea024e11b5043225e635ac3867221dd19234d8d442a9f4631bae9a3aec25d7cf91dbe29bc8d2917456ea1f9b26ffc5ff78b7e6a7adc3a8a7b1ed6e9ea9dff8caa291775839551caa5324ff1fece5f812366c21978cf6e5fc3c8e7124ca57a7517227c923ba137eeaf5868722050f8be77a315365ea75f406745fb6d8dfabb17d344f64ff0bcd3654e756dbe2fd175db5f4f6a3239267fc93bd86876bd777f374e9d84dfe33d3875245d0371576be957a937a990af4c9af35b8ce8e49a37c4f677b5eb283b0d0ea2bbb287c9d33ee8d844027b238b9a76f6183f8da5475d)
(br 119
(pk 8 28 0x1f96fae9a6c6adfaf1d132a7a8d6e731fc92bb77cb796d012ac060993871741fc169e334d27fcc7bf7224a0b924621afd45a38922f72a335ce74e49452fc050e764de32eba1710dc539add4437565aa283216c8b010baaa1d248e730d97851f2bf0b859b04997b918832a28ca8b5dc43410db506de9b0bc323902172890d459262ab9c63d2485d5649a07515f28f14715cd388d2ee92ce3981d0708619875e806e2e3f51245dc55f487219560aca8d7a25949275a00d6e02143a5f2f3df028bfa8cf36758251ab6897e1db30fdd)
(pk 9 41 0x34ee9feab4e399d0ba1e0ab715f5e4d02d6ee80ce57d159de0d75136ac040f927ff0e1df0c51b4dfa2e816b56ee65e62b26fff140369ddc5bb4e99f9ec7980c57afa1c6cdd0132c0406e287cabbb6f757ead8573ba9d8e28f7405f6875affaee3f4f57d5b79e56aaa3e308ddd2f17d9c0dff91e48e87ba8767a8cbeaaca1c94e145d55ebf2dba8fab6d771fe3a229ce9ffba926e989ece53d15e657c8bd76c7b207a651dda561b4afa311dbcc6d56ff6ebb6e29ded78d7e32dba836e52576dd5716a6ed68daf9a626a8c635bfaf799c15ed3c67487a23994dbb87eade9a4ac9e43818ecb6fa9e682797cadf93aec21de896f1f47f037fddc7f2fb4c02061afe4e9fe9ee378cce7e6c3646e8ae3b6f1c5c875de752e91d5b8cdd0d75a4749d8473772b68def33aee9e081dc6173dadc052a3f8292a2c159e411b338e55cb2ca43b0cbd775d91c3a47d32de344e0029f6de3ec9f524c9bd860f95693eaaae7d8e3fd1a1ca300c9f643ee59a65d3abdb93ade96f48c5aa0dbd7a1bd8fa449e940fed6dead1daf5a5480a3e1912eb24763577051ded2b1ca609d5c81e333aeeba9b))))
(br 161
(br 143
(pk 9 34 0x3a44d287d3ff08da96d8d5116feab31fb4c8d1db4a8a4f2291d2acf2f95b8c36c7fa33da1ccf4d2886c09fea73a750f97ef6085bdfda47c03771d7bcce92c597cb651b96f83b7c9158da31130c764d229d06f4847cc230e4737cbc1e20fd1dbc74b692671f4be2f11d8facd87fa26fb285872651a32347444ef3ac11e2752f6963439d51cf8adc3228dcb98bf8e452f4630bf5398a5f4130f49551a8c86f12c1b6f06ff8a1dcf99cef2c23e0f6cc72f6031e79d9daab58e7783fff04f62f3ce88f78b35c874d28d16451b1fdfe5f17a8e79fe2f516a3d42fd7aab0c8e6f99536d3146fc83f52283faf03546f4bf5120f5338d905de757b07799c7c86bf3cf2d04b3bd177f887da5172ff270f1e4de1ff1efcf6d7b4c33d1f32fe1e6fb921c1b1f3a00b1e0b237e8eb995b06d05af3d96d6e4520f9bf54474cad34de906d272d1d60890d29acdf7fa5a471f84c5fc9993ab69a0bca020c91ecefa1e45bf17fa8bf8e48cf633c924cd38c825f698763cca87adee43ee3ecdfec8d8d37d0f23995d5a682c6c99270ee7dc50979)
(br 135
(pk 9 25 0x219ec6dafc3afd7900b93759c65395f80adbc6a1d20c7e1804379bbf626e1afe54bf63e96346eb48ed377ec6a738cc7c501aee8f8bbc7d583bba1267234f6c337493c672c6b8aab878b5dda326c883a17cb0cace17878ca36cddbf19c7cd7e961a8c7f5b7158d112f034eb5e1f0bede1740e839cf87c358d487d3c950fb890f4b98d408046d806483ff7ba63c31fd7764cbe87a0a4b187c36dc9770141c5e17b93e237aaf24687819a1ed7bcc919caee5b016749790fe48da6a7b9fdd6342fd790ff890f1f7bf485fc534b0c2fdd394927bbf986235d2f96aaef32011f0bfc6e43e678fa3cf20c5f08b3bd05ffba3dddd8efcfd468b683171047b472fe383306ab6cc7bbacc8ec6b4b5610125add0fb0602585c77c8f7bec6e7d770de12190887afb63092682fc7dd01b791e2211404fe7b17dd16d9cddc6fb1f2aa32d84f631338c2cb1ec2fa507c328212bf0db6907fed232fd05277a05c5ea71dc792692c6b8a5b17e8c1147fc5a55536d0647a20e2f7a3923e5ace698ecb6f3d1c69af926fdc61da9f2611f2d5f17e0d9323df99e837f28e6c83d26382388bf8cef4d19ce59e5b7987)
(br 123
(br 117
(pk 8 24 0x7f57598c819f3eb7b3c21acf2ce42e584bf0357e43064e4cb8ada4bd25e117d4b2579f65bc6769b35f97ab493d1a5f81755f0bfcfe4c116cf51e8695551efab4c879edd4ef064b09cd6d1f032bf17425bd99fa99246394688dad0bd1965b296fea78954ea5e447f95f5eb71da6cf6957be2b69e4d70de310f99c19016350cfcfe997af5a40d7a82e0cc7b219d8777e7be1791f886712cbc33a542ed2bd0654ff891ab78afcf7d87bbd1f25c950bc1a9d9ec57962ebd046c0f99c8332e733d89cbfa843ad0ce1922809edfc013bc99f402015fc60b82e7788d21afc5d2f39f7d9d3ff261791a1903473e759e5eeafb1fe8f433ff1d383941d6d1d5bcbdc77c3b4e7bec67fc7)
(br 92
(pk 8 22 0x450483d128a8e5a4db49e73e431e2c6aa08dbcb7e323441c861953944bcf62df47eca20c57c627f5026022eada123c387d90edcb4c7b784c046b49efbbd635845987adece05d232466ef5f19aee7141c18abebbc564872d25b5d110974e4733bec0cfac38363afd6379afa870de1703bf0f44f73e7ed99613de92f4d78edb5d1d9d55cb50b97dbd0e00867e2c72df666bc74af73e952deedd399f1a878a0eaa5bcbcf6b3234ce259f17787a5855b48c868ae91b9)
(pk 9 28 0x3e30eb79cc4bab3e23d6790e830fabd7dd14dbf4ab72c6358eb4ca8eb0ee330f34e96d99f6172ba8703af06daf2bc953fe385ec1a767b1d180d143099610de46807066b79de5e0cbcd9afa55f543acf35d8d074a87ad35f41b278f2ce61d182af7932f670e24641997bd08672bf023bd0fd4c3752cd9d7d55ee7cef5efd90ea22e5e81b7fa48739f1b67ba832bd20e62d79de8c90ece17e18ef2241c0e0f6b69578ceba439012ad9e1dd5e4bf64cbfa287a1d7ac7f7f133da6aa67112fe8aeec6ead2fb033235e5fb8e1df65457d0f4a30261ac86aab180f6cd93bf79034f222c6d355ab0bd961f7c5e054f6581dfb33e2de2e4b37c50735ceda30b9f64e5a0cc7c6cc6d86c5b4465cd18e74a00b9bf872fc324196662de61c4ec70dece62c5fc3c1a5af88ceb2e6577312fa1e8bc3ccf3399df6369a32abd279950f43fd8f2597e995443b9e874adfe91443241e199df6d37a4b5f)))
(br 81
(pk 0 0 0x0)
(br 119
(pk 9 25 0xabae966b7bb6b738f94abc98cfaeb0d932bb0e574ef527aae8c59ffe4f78a2fe32b55d2bc17dbd1475928e755fdf45f9b1e99cb0832bf598864db24c4b646c3127c563679e63abec9a6f4c4507327ae9b1ab566c981701c61696ba042bb6f55f57c4ff56acce2737eadd54433591cef338fd92723c555457a672c277979d61cc736be8f9a6aed93a9d55d63a6d6efd1fafaf392bd2fd265f1cb890f4e035ea3ee29fb66082f21a487e8cadabd2f7aa895b057e165c3ace1d565c91876c8faf31145fa606a3b2a65d1ee8dd1cc153d6fad519fee6713262ebf63808d6b73759e870f4ddea165cea6eafd6d55e7be3df6e9d5f5465e756eb1c2ea367a0adc973f15bbaff5b64c9bb6a7faaf1d5143a4a9da55f9cd6ec31f8bc17b5452b4af1ab47b9cc9776c748e265a99950fff4827d83)
(pk 9 25 0x3faf7756e1238cce97df6fd55a4687019ee9fc6e9f817eaad64d604a6d66ed9ca1fe556fdb324de4c1ac01c0b9ae9a6e6374e4d69ed68f9399aedb3a946ae81ff15d020d44c9615139b9f0900d6819b6cdd67d195dd2bbbf654d3511feb50eff55e9b34fa957fa9505eba125d17dcf85b8fcdbe58ea37daacfd966ede9365fbf3feb456affe85f7ea46cb6bdd5fc9b6e8b85d6eb91367f77326eb5db787e38b9076fe8c8db41a95e3f9742597ba0dd696acf778397f3f3cf743ee2bffa87f773a8367f5d0964d0fc389b3f15eb4adea43d76db8243d7e7dac9d17ffc017f95d8e748a7b55875fd6d8bacfae9265761cc715f27d439eb5af253ce6b77fa380fe3827fcf3fdfdd5757d714c75f5dcdd3d8c5e4ddcf077ed5cab723cabb645eeed1904b5a37587a7))))))
(br 121
(br 171
(pk 9 26 0x10f5ab52919f25c848ad86a20a753928ba93af81948c5fb2442bf30b6adcf4397f198e03757ee91247c3f25e67df67979d70c765726dbed8d7d73ed2b27487126c7c625acca6fc2ce35f1f8bcce3a92f21f9df0621c8dd8735a3b23aee8c3f079695f158babba8efd9eeaff1f97f0e2fd7c5f1b1cab7b0f8be5a41d944db7e8b5277bc466d44fe6bb21c96449287d797dcfa8c74752b051daed961d9140ed2725fad1ca77c5f5707d0f061dbdbecf3043bce82faf5f83fc31745e577e949fd66f95f9583a5e52b78ba7f328ad76b611b2497907fcc571f8bd274a8c49e3fb90431510bf485d7c008659359bf59b6e7c3d35df7bbc19f7ea1d8f8f217e904fab0df67dddd04e83e8765afc6252020ee9794b45fea0bbae185f9e6975c63f4d60a96fc40baf95e83fe1797cbedde8b3e20aa2d041a8af5bcef3da1d76eace412aefdc82e0102af9062eb27b7ddf9c95cce2f0f8be3cb3b484c8e0abb41a8b5f5861764c6bebdd4a7c10f989f43b17bf58d05770be390efb1784c1f0b94ff8af0f4621cb0fa85dd0d66524ef9ee09878cc3a331af98f0390f2d21ec9771b6b9790af672b8f)
(br 181
(pk 8 26 0x75266558d36f1fea25956e52a3edbda5d41aa8b32aef071eb22efd55a12a2b2d23b4af9904e8ae93490fa5dd69121d7cb6052b8bf33519cff97e821f639eda3c54f2668a573efb3de524d5a5b69597fcb475873ac1691d9f81ec167b0df6b2411f266744660ca91e578733361a397e3f73e2bdfec759618ebed09e43ba92652ff81c5641238c75c641228fc58ab1ebfd8e3f795d4b62ae3eca49f7dcf9148e82fb7931ab53475051f5a40b1ebe10cfc874cdfc23fff2cb6eaca0290e435f0874669e8fc45d493bf089a4feacad20dfe1f058fb6c273f8fcec1d8fbb2f07cb6bba558c7e2293f7)
(br 201
(pk 9 27 0x8b07c8d0988d5adb63546177eeb4ddbb0edba1c1fe66956ec1b3156ad82e4bbc776c05e67054f7fa7a0449df8935febcc602f60276f6322899ff294a9fc04f6bf6bd6ebb3b02b31b95f9d4933c9c8996a3e96a0eacf61b433fa7a5a1ba9c8104b99bef84b3e94c11d07b727f63097541c1c776c64e6648ce6dd6d851040482e6b57eed9ed6e6b0c7ee1d7dcea75fb9fced5796f1e849fb8bc1dfe32d683d75c69ba9318dad7224da5d6fc44bc132dd331feb6f0edfd8d9e7905e1d7643978308f9ffb6a79fe8d3d93312c09d40283631f89e7f9d4b71f99aecf69185e99d985ea2822bceb33267467bd20fbb66b0a6de02790648d598282ea7bfcfa3f978ffa457d6804a30a619de3ee4b781523396705e76b31745785e5602fb0edfc3b35906b7742f06566ab3d8042a9eed9c94b1cff7e2efe7f78f)
(br 92
(pk 0 0 0x0)
(br 196
(pk 9 38 0x53a57c5ec3232d22dacb11617389f5ef33abba8c6ae17695234aa891431ff9532f799d5d2aa2457f794d2eb8b2aceca25ec35f4c4ca11e6b23d5cfe7bebec375328ace89517acb3d0e2b2bafd16827b5dbee16c0f4bcad8fee17e93df057f7eac9976bd2db48edef12d8b2e97d9e7b6bc158281693941d6607a625e7c4ef0112e542b7c57aa3f617bdc791e2b81338bffc18fda8cbe7b83bac685e833b6745f2b5d82f8f3fee9ede541c73eeeaa321e0a4c599f56da0926c77fbca9e9443505621b991dacd8e2ebb6a7bfe3dfc0b8c74e5ef339eeee31fca88c643ea3a194ee95a1d86be9f7d2b6cd2c382bbb1cfc19faaf52d22c10ffb799e5a2ba32691f8c0b8633adec73f91af2a0835a5e48f95177678710ea382930fa6743ad8b7c1bb2ee5b7b23cc312c2ed283526ff8ecf6ca1891e1a87fa45fa3235865e10e5ebf458d78fc157d1e450bde53e92e17bd8148f7fbba22285709ffb0c9af95d8d6c63b229fc930d54545d3cbd5dc96af8fd8b229caacca4b8b582fb018fc8bfea2fde7da3c3d35c8a0d63696191f773b330ea933fe1d8ec70565f75d91)
(pk 8 28 0x1d415af857bb5a06dba90ca58d460ca1c1e4bc79fb0f487ba6da3dde8774a1ddde3c19c86be5babc5b2ee0656f310c5fcb643296319cbabd1971a5189a9ed29ff0e2da4a2843ad195ee66a37da48baa792683835af61afa3a45233d436c5f5ac39e51f33036eacacfbc64cef43eb4a35b5ec6f7043e948830e43246bd5dac910e96fdd47fdc8d2f4bba3c99afdbdf12de8aed9f7ba01f948f5247bb60b8c5856f92fb9048845fe17eeaf5044b597dca6b4052f272eef62e0c57d493c87a2fa8d9ca3f7924eb1ccdd5db4390488fa0f56696d6846c98d7b2b7745be665f09ac8e8d6ad4390e5e46c7b9))))))
(br 117
(pk 0 0 0x0)
(br 171
(br 101
(pk 8 37 0x26f12ebb8355f596fd0f5544c903e9923045d5100bf90eca5bbb228fff67b17906cb1a11b510488f8a2b72d25ba54586528a5e8d645ec5beda456bef305f24b56fa5ad27f413a4100b9636b4a33d8e9c8df476345d2d50f0564171f568ab040c5dc7b37e32de02c70641ac9a1ebf3bdf6bb8ad8d3383f2545ef79994bed2017b17f517efe5b51687492f8fda617d562d059375798ec18b65f3dbc92d12d0f9ca6f7ebb6d377339df46fb2efd4f203200f7e45475160472be2f1a60e9bc5d5d8f30e77d925af63bc7564ce25a1cf2530496a6f3c80c97065f645593dba83f2b8e3cc65dc889)
(br 106
(pk 8 28 0x2f6fd46aac986f1fa278bf8f63969a544f66533ddd058d349647c16d444abc3fd4025edfb48cb46aa2f2bb1b76338acdf5b0bfea44155a968e995a6b23f65a57c6836359355e930048ad50f51c90d3c9ddcdb557b9f4194f017faa8eab557b9f229ee3c3ba40b6584f20f26abc063b658bc8a7b8f56bee6faa8fc02458d59779db50f25c25d8d8d051f96fe2228795d84f593b6ac23b680df696de8cb2325462e2b40d86a36956611cb69845be058f0076947c95a71f396d29fc5634312c7e969be8cd5845678d11d655b8cc6ae7c406bbcb6c2791c087c5c65d98b69f2b3bf0b836ab91459c5f158fdef4137c5ebb2bacb90de5b79)
(br 96
(pk 8 29 0x1af2da278b83282444ef7a9e2ebf5db5f8457cf62b569c9de31d86b0b2c919cb16aac279de5f5f8338cce1d511399ceda1eab463c70c8bdf7d207a5133a080adafa8caa9115a8b1d2fbde657d863c1c043d55a22b69889dec71e7bc981e87781c6fb9f3445dbf17b1d5aabdf61f49855c6c7138c6fc2e8f69208afa461111048a89fab6c078c831e25fb6eda0be0f8e25e1e3e31b9011858f9331d7c20e3f1fef23d94cf6f0bb13996fce4b6adc99ff8d54747e2f3b6ade47aef8ef202b96463135d070bad8ea9e4bbee412720a3913ef4e0be19e55a2b7bc3aca48df61f3dc90175b22839235ea8b56a8994f6499f1c62417d17dce55acb7d9de02bf339e451fbab477265b24d0524260c3965b1d7b8c745ead1885cbefb095dcced2938d)
(pk 8 25 0x5da0d7a43cd37bf707f1c0606f1f0a591e8bcb241e931c285efb9de178f819fa2f0531d61bb0ccbd43fec92f22fa3c6d887cb4b222470a2b42c1892b636c0a2376a795425dec698cd3b22747cde5bc14bb0dbb2bc665b4bdfb07eb0c4f24e13c5c670457cbca3f60ba3ec9071e5837b18880c14b09e4080330ec91c89230f9fc1b71e8202e4ec8e2b5dade6dabe9caf58d22a9e8324cb6699bff72ec880d5f47bec3d1598e5b295d8ade4cf642e2ce99f71ec69be472f2c9f7795d88a3cd3fb0f4560d1e59cc447c1857a9ec91c44563cadaad100b8cf2f2bf4066dabb31fdd0fb27deee2b35e8a2f978fd8d37f48051f042f93ac8fd7d15a09f6df6368bbf))))
(br 106
(pk 8 25 0xf159afdfa8b0fd5ae439bbc4fc62f043731e30fe3d42bbb07ead4172f255e6faec8afb95c7e7967c19a534c7ccc3989e0a4423cbe0d5a3b23e5a99b4baaecf24d513ac16728d7d62c976744f64c89cd765fb89068aeed2574cccad33cad8198fcae0aad4cccad35126c939f0ea0e949b244f0458efcd77dfc524ade7cabc86fb95d334991e4112c7eaa3b56aee9202bb67235335111e7291bec03c4f268bbc1c6634dcdeea3e5d94f59afaef1378be29bce2cb01a070f63c872d7564cf2a300cab21b2c83764d31ddc156ec9ab5c8831e378ab41aec9a4b35df615bcb39d50724c6835f93526cbbc23cbcdf246823b39a66a247cb48fb21f7dab44d05c7660276d75bd)
(pk 9 35 0xbe4506116fa0846c848cb5f8f3487fec04b23c80c784934446f2de47b9c6a3c8080c9a82a2d64b7738c266ef20e3090cc6283de996ce32f19e42564be3922bb2bad81de968d458fc9a835d80ccaf31d693c888ff1e388ed760d0234b1ebe2cc571e5e34afd92bdf87de3d33178edf8fcc9912896c7d4cd547e2f0ea897a3feef78af79ade46a66e285e93743158be45549ca3a6430ea3dde23ef198a31e651ffc57a3d2de138acf2e2b97de4b1c6384f072d9952554b7ccd4fa2bd1f31d5c4797e788f5f4cd8e1fff045def2914b6bb646e2b1c3e3be279fd9e3a5782413384379ad23dd0c0d1d2f23f3c7e825beb40d02f33c83b15e8f2755fb97f7a57c333c83a66d3795f71fd11d5df489316cf311823e2ad9e7d951583e8e41c72b78a5f0ae998e92ead15dcc7d7ed863cd866c1debe4326c7d541f76d13a3d6e10d1fee1748f619e55a433bc745f499cb3d555611822de92ff1c5b45c9e3137335695df75163f17a0821a27a336f0579a6f69808f92693f6699049c4f5)))))))
(br 169
(pk 6 19 0xab398e3f20a5aca9d59e8e75e8c1f775fc01aeebc02713f35e33dc4fe0904e73fb747da26ea8e9f187e362f4931a8938feca9b)
(br 167
(pk 8 22 0x5bd8dab5a966deeb2403947548847ae4f95cfe15c27277474ea878f0ef25c3eb3637e4440c8fbb63178758356951dd7e3a0a2f979648fba17d1819b75fc2f2b14d5def16fae51b2945865977b8a3ac6dd2aea956084a9f0bc4aa3d4abc4a5f0fc38db4cab2cdb0fb9d658c7544dde7c5a9978716623f8b4a4b9dc82a2dd590aca92aa4c8c1fa36eb615aade4990e5e75d489803dfc1c43b6d2acee7ff788751afe0abc785f8d711660b0d9e92cdb2b8f127cce1f5531d17543aed8d17868b36f05eb7d93b91e4ae3598ae8ca331d9e28225ee287dd7069fd1ec754ab762df1f442f288078fbf1063d5d8dc7)
(br 115
(pk 7 26 0x1276297c1dc359f64b2f3b50a36a043e61d1ad8bea613e2eba023b53be345b2ba8f7144cfe52a35713f55cfbe211aee77a88e893708fc238739c3e0fe383e5ba321d62e34a30f11f3eba4d5b8a3aea1d9eafa603f6aa33e5dbbbafab23a8707fa8cb0d53e256de223ffd00896fd55595f49f0f88eba65a9c10b38753208fb8bfce6dd)
(br 83
(pk 7 29 0xd0c045b5cf93e1f069359eff3f8ad8d022462851ddafb2bbc92caac8bde11c9618e8350eb6618119d0fd411df45d14d1a9a74f162e991a8ba779fd1c49fd76534d3e21ddef982511f678438105f90bade0d2963b3cc324eca894527ba8f945cf1e5941698061c8ecfc6d74ae1b3a8093545cf95c3e7f1393e2b67b1ae2dd)
(br 121
(pk 6 26 0xf959fd4c742e028791fce63b742ea32f0ad9cedc90ee697fd71ceb61da25aa3d8d0fb3577d3d1db228d4d347f76f297c92cf8742aac7711)
(br 133
(pk 5 21 0x5796caaa1dd495c59ce292f6196f2c38f5d01389132a0bfcfe4f95d762b)
(br 175
(pk 6 24 0x178ea8e38bdd544040a770ef5651fbd4f25ddbae9d61c2f4dda815c48946c32b269f305fe2ba44754cc74f95cfebb)
(br 171
(pk 8 25 0x3bcce2ad1d86beaab1c2acf5aa6c75d4319f94774d854be35962e182a975906a275b26c7764ce7ccea3657726f5b32c4d549386299285eb14578e59be85fd4f9270a51acaeeab0bd6fb65aac94d8b24c4b0e4434d8b01a6c896b6503b3cb5a231555dc939dd43e233ae1a136448e5f70c5e14ef62ddb0f8350e656791a811a665d1229f07ca7c7b56870f9db36db22a64091a8babb823ac392fc44de71d5f72625acc9f5bc87aa3c44fa3937d197d52751f00b9c0983f4744ef2881c720764d7d3bd7687c310e056f2f2ec87175bc5e4f8687f5f5bd6289c561d826da00fcc3aec4b8fd91d5775d815ce0406aab3207b2cb41c3e238f)
(pk 8 34 0x1dbeb8559ab35fcf5a57f8bd6e9bc062b05673ad32b14be7151b5ea21c42afccfb1d669eaa99df244a2dfc02a35716f1dddb5bac5dd5551b8a476bc562f32a8e7afa870745d812c3d7054a6ae299599f14e8cebd99d4757e1cebb0ec8a43e5e7399e751333ef7b5ec994c0d03ba43850e2bebba211c2b3c893d0ba8ffc15e197764be6eac20ff529b8aa2b311174171e3c1deb8ba9b2da278467799f59b0d4415c52fa1d66483287df2be4c8e0363a4c3ea2a2c53dd14bfddc788acc151d2350267cbf04024eab)))))))))))))))),
(br 172
(br 161
(br 135
(br 115
(pk 8 28 0x4ca708c27a55b503a0e6bb2cb12d8b9d42f560f868b502e9ef7ecfb1d26e99d5ecea044782212d8d65365b97a307dd986e90f94f07528d2757ab734ad9b9d0cd2f602a30f43e0fcde950369c1addc8224121eb9f6909ad4fb370db10bac3c1a528733a45a75594ef6f22d9cf9ae1b658d186a54371f55e588b9470f06e1f0b86aafbd1e62f9b9cbd425ee638fd3bce06a7d040b95e36a9de6cb11fec2c538f87bd73cea5a97daf39d350f8092693c1eeab0d6973e8c9ec27ac0d878dabb937ed6a498eb1f450a977d30db7a7b3eeaf21e740d81c87f2e2fc643be707cf72a825b1efa8fbeb3daaf4a9cee5e0e39c3686a1e7b699c8f47b750207a1dd8fd9b694fbb8dcea6d4155e019500f9d4f9e41120f)
(br 145
(pk 7 25 0x1598f30b9ddb8d6174fa712a641905e0e3cab9a633974e21f372dc8f177b16c2ed236a7c67f9a6a3746a228dcfcff530f25d05e3cae2d9d2995324506446b3588ea55cc94a02b2a33199dbce535160bcf4a990643f2e8d63e9cc8e7b66fc8f627b620d474a7f23e9ccbdd14f9e656ac72b8da37a7)
(pk 9 32 0x1642351a6df20c86dbf4d4b3bdc3409644d4676421d9b41fb72af3fcec5c2cf9ffadcaf05cca078dbd63cac41edba77c6b910dab1952ddc8b1b33597bcd82e03ca5589c4ec444c8d69ba7ad94607aff34015b876e766723588388c1e9b3a02eb6adad374315732cd27ff7c1cb80ad93e2bfe11832c76596b36528cc9c45ea353890a9e52886dd9a17b33fde7239c47d7c97514f316cd75e8e8ab994ab34b783891a6b7458237f8b652ac7cde519923afd4f38811a83ffc5515f29a86da7667bd5b96603dcce8763a42951208d772101388b827c5c5d3b0eedd3509368b707b91140f2385d6f46600b98463322e97d6a0d48d5f29aaf56fcca8bd780f14a2ab73916ecd7eae490250715214da6ab13927fada5fbe264cda2c664aea61b47987ced460cb36dce2af1394dc1e4258e43f2b766aee74f6d0edcda669bd7583eafc9f0fa8b66369622fe639570b66b91556175ed994da56656e5fadc48da66426439b33a3b2e8764fa6d7a72b34aebfb50da03351355b578bad62fb2b9ca6e0c9f8e5662dd8a6a2e966e2021714b9a377b0eb0f9dac83de6173d877fd36a2d6e75aba6a4f94e3c2b86457295fe47f92ccbabf10cf4f6298e623457328fa7)))
(br 123
(br 167
(pk 7 17 0x632c9749f5f87a5eeb35a720bc6f33c9a6aaf44a1ad7bab4758e1bf60f49fea08f3cb10994c52b8a10d6e533d8dec720a3595e3a84d6647d0bfc94a5304a6bb163afd9a611ece52f9095650ce78463ab389667e4761766b858fe5)
(br 159
(pk 5 13 0x1f08c4e2d3cbada6e7fe43b652a1060eccd4d31e9e7a4275284ff61b)
(br 163
(pk 6 20 0x18f346b31c3c7d39c14359ac8eea3aa282bdc35b9adf5e2d11e7b9ec5d06603d8df3fe1adc800d5fcbec2e3ce5ade9a9c84f1ac9ca7b228fa6e32c1e63379e873cf4d4be42452d)
(br 179
(pk 7 27 0x69dab9ad5af1c8535c1bd51f2adebca87ba83e8ae1098be84fb7901c6349385c2c35d904616b38e46bcf4105d53f5f6e3e8be0febc3d0fabf373cd0bec6ccb72e02721ea544fd98de0c271c8e7ec1476bf08c1e0d9e527cb06c0fb303494c79e1701094a543d6557b)
(pk 9 26 0x69116de88f24e1d5f55a8b07df20f7eb07d3e5b8749cf3bd7fa7ad316ff60227372abcd7c2ee6fe672fb1e86bab09cf24bf57582313be55793d7cd3cf93b5dccbe135f6e5bf9c8204294efca1ba296ffe0fc60357ed2cf27d7ab779b9b941b811704ef364fb55a5403fbe7c999599415a8359bbcab379c9f9ebfcff4a846028a1bcb4022e3603c169da5a5107ad78b45d4b4079daee3ab26b289f6d05a3631c5aaa03f491ccf2a5888e3336f4db4bcc50d98ee79a0b452e6bfce213a6281ac7cd035f66b098086c4ab141e1d86a26416673ca0a5c0ccced323baa552d416927072512e8083f182c973cb4a0bfc2df309cbf35289af16a541fb52ae9899339e565045d4d44e7d09427d1d54470d1f41e426972a6a717ff5847a2aa9eacbcda426c70db5e71170a7590406882d659e4459ff01a5d6958a7a59bf34c335bb2c042ea382e694a7cb934cddd6594d654d29f05c3509d0b1706107af2ccb7139b9d9e539e30de541bdbbca4b99f08f8469bca52dbcb430cd42e8462e297af341a9cbe58b7b)))))
(br 115
(br 159
(pk 7 24 0x29ca71314a25269bdaf3c8757cfb0fc3de704eac3d07cda271c47414aec9bcfece426a354b12af3a850382cf379048f4fb87e98d31f638b43fcaef934cd7f63a4df4f7a4d399e756219e85a1fd2518241c9e8f95d9a3320cd964f508e79707f1de60f9383d36848dc44653c15e75bc2a7355a08981691682970474e2152f528d18e7d61b)
(br 163
(pk 8 23 0x844d6f6212c8d9a3f5bd3dc3d3d86789b1a306653dee01ffe0407f9c0f54625e602017da27a9f3435bc963cbadd1ce865d3ccf3fb727b394701798a9ee55bd558355b435315e70a90a278c22e8d75f09833cb29c13fe2e1ad62797585c8d43e3f012f8bb815ee1b64c21a3b495ce67dd99e40d9cfed5796b7fc807fc2b81134d44f554355be8cdcb6c35ebd0f5386f46011500f9cf22d)
(br 169
(pk 6 22 0x38db6bddc4ebb1794d6bf53de759b1c2868a5b6fdf69847c275e580f1bbcec758da9465780f0a9a823d896c431daade72105659ac54a7cd0b80add3d)
(br 175
(br 153
(pk 7 18 0x2f8ba9408789bbcec71f07cbea71e8072302da995725c141f1e2f392e50c1f00f9edc07abe7902a9923258bdf35ce707e6cbec8de751693cdab8ef8a50d936025286b1da4613cf3e0acf47179c838ba6d7b829f38e0f815bb97a3)
(pk 9 36 0xcd57885d8e51676e7ca995dcfb6790c3b1f37174e6399e805e6a7ab854a3257ec4b1d6f33e14a06ccfbabc2e1d7efbab3e9c52877eda49c43ca572ee2bf33e02b7a29cf94a01ccfb1dcb80adf7bf23e68c3703408f9474c525c5fbb8a5e7c798da8c13aa08b6e51a828ae2a791303d021606d7b8b6528114a4ef2806f50f25448a5a7698cfd185fe466fd9c205468f71ac2667d4e2462ebdc14974527a16b58c5154cf8c3f28473599fbe06dc679c96e7a1d8773d1f276b790c729b60f6cc121679da8777bfd9f61905c9b6518967c55f3d4219ffb270353e7d89752b3c082d893d2c7ec4e424f8e55d7b8286c2e3958d993db702e397bcb817a916db2f47969fdf0663b79b4c85f61bd1adb0955e4fd59f2b1184a53c90aac7ca94ae73638083dd7b9cfd93df2962b3b75aa8fce0a52bfec04d3461f2ee2ee7ca3297ac878047c9c55fb0123dc04860130aad7b96c2eb73c9bcd86f3505d25c28604b0b8a9e8f75b666f94038ec051f131cd0850e7a38deef399ee4d202733733c05d45cea361bcd58e6d))
(pk 8 24 0xe68cba899e5e505a36a7b345536e1008f413420262d15477d9e7b71b88e09ed66c6781d786ce6f935f6d9ac0f8b4165b175469b2dbf9726bffc791adc33d1fe2dcf49ea97ed0f099fe84042e3c9b97a52d1837e50b74f9b29e9b1534aa8b57c5f5bc528dc1e22bec6cb59509d08268c271506eb7363e46dd59e0781eb17b46241afb52b342e7cd5acc0f1ced45d066c733c21f92bac54a09dab341556e21dbe6db1991cc01eea1335b9fefb1c2ecd28b5eeb6d937ab8eca30aab473fcf9388a8ccf0815050f57ae13c8eb8ba8b41f7d87af9211842ebddfbe07b35cbb1d142d0c5f2735915b08ecdc7ca2bac5d336fa195df6ab23962a366bdb46fe52ac2d7db90160d1aebe0547fa90fa310e7b8adb03d8e6da7)))))
(pk 9 28 0x3b152e86d7e1d9f95d37a0c18e1baf4de7e79e9591d827ec3fe5cd236831ce9fe41504c353e2f7730d92ec721394d95da5050616e581396144f6ce6a20ca505a75f3cc3b49e1f0d034c206fd81b8e5fd8996664a3759749639478b4b8fb279bc273973b5bce7070353e7999a1b6633e7d82893a6584e76be21419cd2a5287cf3b35186d5c752739547a4733ebf7c08c32aeb2421fa7c2cb8ba417bf90f617f95f95e0efe4e8a5b5394f9ff51077f30628cfec41305dc428da41b4a9883f22e90afc8e358c205e11d04d4cb13f7947d31d140a5ee8aab519b4f9570d6577b15a70dc743659b96b62f312858d981ff2e733dca0ded4e54ef32bf9483d251891479e96d5e0d83515417b2c42ecb4f86ebe27c27fc0a81f6216b43dd881b66d379c4e135f8fd364b8da2e96c746f35eb5b86d0be4b85c545b1d41dbaac84e4a57f8d7a71cc1e2fac506826703ec857c92a427e0bbe5654e4c8974d8299ce6f97f8dd4eb28a22884ff3c5585010968daf9a99e550588c6b855b65f02c951908deb49aa991))))
(br 146
(br 155
(br 140
(pk 9 32 0xdc044d9350fa25b02aed4e3687ca60eeb0dbefa58cd0b6e2964aa2368bd96b7158a87a7bd0f051f4263687a4739c485beb1b8fa36a6c561e8bc1648cd759b9ce52c943d0add6242bf3538541985a368fa47497b08807ada175f80c57b2640ea58b374658d4a5929ce150f4158ac905416dc23b3a4fbc2b4f9247ca5893b43d09f3179db0156dca2dd3c8e16dcaea2f1506df7d10dc6d69833174e71daed25f2f7d62ad2d077c56e4f87b1e5ab4ca493750f4b67be2bc5eed759d6b9760a9793443d62c9b3d2c6ba39445af7bccb6374785fd65ba7c6d2940e3640e10dd7070f56e155384de63d83d290a168559ab75886eebf79827d38c2588c252760f5d56f0383dabcc58988eabc487bcdd3aa294f9d6042afc8c9df49e8f1e28e4f80d8d53dd0f4f43d7380c23daa83adcdc7f196a36b4d0f4d8bc6e43c5e52651d197ac3e67297963a9bc1c28a4674ef8f4c71ebe491d0fd9)
(br 113
(pk 5 17 0x58c926757af30f4be5209c347c3ab60687ba43bef0e836b409e94d0360e7b49)
(br 119
(pk 8 27 0xd3146a8156e452dc547583d2c15168bd8d72c16d69551cf7dae2b4dfde7bda66107aeb1d9466c2a47c98c8ceb5436c8ebf2973ed77bc94f79ae169d39ca586d2f2287aa753d6fd4556abb9d7442f16946b416fc8b67bea48e75b9c65c5816b5cac0a2575cd8174cd32f7aa9d920dbd4789268cad4563094acc6b8f45e7398ba5a7c36a9616b2d6ead1396ea5a291c740924aded91ce755ebd010f7b435e0e955f0154b495b03d5b0ab5d4f7c8d7b70dd9353adb5aa9ef90966d24e93615f782b9beb288b49beb42b4767)
(br 98
(br 102
(pk 6 17 0x20e6bbde29ea5b26f1f798e91cecea65c3be7c1f7293ddd497ac6b898f7a61db70d7a79585b3ba4e7)
(br 217
(pk 7 31 0x1ed35d507799ae0d58a7b39ce559991d14de5116acca6ccd29a5959dbef2f56cf918cafcd0b4e84d52af6db148a55bc52b6ca5c99071b98464f1cf4e73232b0efde6a3cfbf386a378af5a44c6461a9ac5b6685a2b1503511caf5e9ae81c26244a1d6703fd56d84c8e1539c1a52c588f1e4db949b3a5beb3adf6558db14c9efa6f58a169356e1ebb40b66f1dc6ad33af835cde6d)
(br 87
(pk 7 19 0x698b7d647bb349af7a9f183352c48c9351673bb55aabc4b96d629ceab26e3fb0c66ad464af0f60705a9b40f7b852a320dc649a0752e0e286cb08cd077ddfaac5b403add4b066bdc0546a058f75b9dbde6e4f7294943b04eb7a9d55a3705b325fb26ad67)
(pk 9 27 0x35a6a720f2a7c85cae52ad6985b15bb5aef30fb4c5a034ad34a7308576e5b8678cea4a31d3fbcb102a4aca262b997bdf2c6572c44ab7acb7093689f2f39f5ee91d55615a4b1a73b77b8da2f3b76e6e52e6c15b3212671314c5a4c52b321a35c9fac0dd22d8f57a75929a534695b25d9a9b7954b3a2d8e5eb09716262b48dbdb5b82b1e8d2576a17427ecb5a58e5a740e6504f5d102a321d2bdd613e6588487a83bed6644ae7349ae15e774c5885dae49b48dcae2f79b4c9a474dc788e7b2ba6c6d229038b2ecd06af35bb4da4ce73a57de06d86a960f5afda79c955e85d4b35da6cd1b4499624e557ab11847a06e932d627476fc95c523d0ba969efd856cd41d4eeb1ef16bd373349cb776e3f1df8f33df9a7396fd4c58906937bb76292a6b743c67bd6e3eac5326f3acd7bbdd118ded62e86b142d1af4ccd9b0f7e9d6ca72529ed437098ba35adc579d177369c660684a8a96257d87a747bf3d3cef6cd5a8a936ca76c650b4563c059b32c6ef6132d937da8935247be2d1e3de7bc68f4d9ce25473de1a1072ef37b78bcdaef796d2a4fb4cb293677aced854742d1b87a8f4dea2d9aed23adcbca7698faf79153d238daa5ad4eb37673b))))
(br 91
(pk 8 28 0x2f536154b4a83369921d26da7dc9e4f8bc2f1b34c813c879afd6635b3ca254597a919d0e325dfb41517da50f07a6f2a0d02d3748d6ece33a6cbebbaf40d13a651839d0cae933ada45ef380cb683b9c588a9494a0d057ac942f3b4cabb003fcd38972f6b82d1b8bd0733bcacd95491afd65b9aedf035538bc15256c048ab5c17b763291ae3edb45b358242d3497a48d7eb5dcf7c6cf951066b579c6e5be93acbd24b7f641ca3f66bbac94154975b35ef19d6c9c1483524cff78ad5192d924945b57a298384850b5ef9b3b1be150b49ab779c52a905b5a068f96f378256c0a9f7695c5e5ba4f92f781b4e06adc2a9526bde1b2d95f181ab117afcbebb062ba9349f2daaf4a9ae0278cbe913)
(pk 8 27 0x12b4a4f5ea1ec6a8c86c9f4279ce52c606e324978b5d37ac4eb8796fbd0b8d743d7ab12523d444a9a6943dce35da47a1a49e30a1f072f462fad5683819b2b5dcefa1e06af8c2950f5279b6a3206a689607348cb2797c56027a071b8950f2cef52a1e9ceedfb464d715ef349e1a21cdb27d37809ea2def7788465497def58a3430d062f581a760f5ce32e3526cf64e65c1cdb487b4af56a37fb769d64a951b66306e98c58686c65da62b26adc9eece1687a66a5688da24a71ef2ee3d367b0d62c9f2fb69acb8eddac7d6bd7997c566da4d4a87a93))))))
(br 163
(br 119
(pk 6 16 0x52674975d584dfeb164c17cf095d4084a025f3432acdc0a6dbda2924f6bfe9649759ce5e0bd9)
(br 105
(pk 8 26 0x3346ea62aac8a570a8fa2ebb61ba9c8a2ebb63e95d2341d6da485a36adcd201c7d65190db5541d770d0f5ef059708d7a3bdb5b84a6d0341362e5d082e4f8e5bb1d2badc3ee461b1304c4b24aa41caf3cb2a752d7c0f6a848eb2cae4d0da8ad336d83f57a93ac6ef6193aa1f69936d5b61b61ea95b8da2da133def7da76c36baf5b5ef3328afa426b70f59e0f9d2f808db6c9d85256f90aadb5b97c743d0ac3515c6cdb46d551dff80da5e2336f356a178a4f3a991ebd07f310c64ed0f72aa9def9a4e957adb5a8356e137f9ef8e83d02cf5538cd34bd5f758f61ebb46cf33970d8dc011b768ea9d070dcdb0dea9573cab6da2f8ea68fe3)
(pk 9 26 0x4d1372cd71afcf9261ae5cc8c48529b646bb1f6993090f85a0225170494f9c1204f07dcf8939be49cba7b84a4bac1c2509abcf2b19b8cf2ef4959e524f6ce86d779c5e5755a93cfd42cb8371315d6d0461bb73dee73abeeaf33483f6d195ee525f09bcf8c3a298f250adf6245abef3c08f28bfa19cecffe67b488f28b9435cb90bce69fb07facff027a3217f69ce06b3dda4a17f5339d1af3a24ea8e297f8bcf6477dc1d26db0cdf953ddb5b8c6045a83b5cf3b3e45277c2efb3cffe653b6c8fa473daacec7f8265e8c8df496bf6123b55861420226f6894f603df484d90a7b5ce69927431d9cfd636c7689add378350af49ccf653bb4562d39c3bfea2def3b79a0b59e83856f6735bbdf4f04c9af7bb56ebe0f9d5385503bdeed9cd48fa83b9709af7bcd6acf87dcb8ed7b8551dfecf4f4edf386b5bfd876a78aca713372ddf61284376685a0ab6ce335b8357bc676ced8284899794f7433d9cece76b3cca250db41dd5fe6bb4c914f3b68efb2f8f66b3cae51d372108ce718bb1549e52f3b6cbd7542aadcf61b0195e11ea9ec9b9aa38c5e79c25cbabc46e1764dd59a2f32f5b5e6d)))
(br 156
(br 135
(pk 7 18 0x1f68fa23bbb22b3de725508fb3b255606a4ab809a5ec7beb590768ce90355c0d12f53195c0907371ee48cf92db4529523ac5fea7515dc763ac62409134304bb9b4d2425e0a91)
(br 102
(pk 5 12 0x5e225ed743c3b82cf06b485f96b753caeff)
(br 189
(pk 4 12 0x57a7fb79c3625011b536bb559ca2f59)
(br 118
(pk 6 23 0x590a58e3668da4aaad0aab3527bcd077c8571a1e1b053994aadd6554279fd80894e54dab97eb3214da0e36add4f0112b9ceb2f)
(pk 9 29 0xa4108b9343ce77dabe3465643acf39cd7eb104372d5b41ec35f2a33dc65ceb2ffd96c4aafafc5fed5385a369ed9af39efac718bdc704b358aed46af751f637c6b383d5319ed3e15c1babd575c6638234339c04f46748ebd606afd6273be38d367dc12b1f23bd65e1b99e5e44fb06a8b01a96575b9ced258e381ec5565f679caf2846a7babce52d23de69cccf9080d761b899db3085a36a969b5bb2eee7d9cab2ab3985a36a6cf61f668bcae0321ecf187b56ea59283aeb668d0c65de75f8dd963ea07571789409da4df5835cd81a421f197efac287071469c4c9a370dc5b540ad5b732d4b571f7573c114dd075984d038359ab179ea934842dc60502b25debdef334b1a7215d9f70f0195c5713335f65767a55e759cb2fcdc3b2a9bbed4e53a40c5abca73ecdccb8cffb34314ff604f15c3efb8381ab1739360516811a61a49aaf43c94a72baa8d0de773e3b4ab34845783a7c02abd4e876868ece8263e3675335d6a77435dba9f6856434f7813cbbc1c1f1b825f9458d815cc043e73be2ead7ac979559ed7a0acaf56ef7a8918f)))))
(br 183
(pk 5 18 0xb7d69b76c22c2b5ecd2205ed069d74e3ad2f908db8df7b1595c368f)
(br 165
(pk 8 25 0x7e0e921d99e5f06fde399f28d58b72a6bd8e84c71b60f6fdf6720b8dc2ff08d9e1533eb6c834b0994bea39a163d3944eacfbb9ccb60421c7a2cc7b211d9a3e3705393aa090d5a9e1b899942ebf0163adb79d96b3d6288934e5385ab6bc7aa5a0bad659e4244146a9bb843766908865f820f818884d8e52fad3b3de753d6fda14b22ed0acf7d8487c1a2650555ef22cd8e6a587af61b)
(br 186
(pk 6 29 0x156470a8ac4cb485513b5cab230bcaaa135fadb0ae33b448959ed20ac11d33aca281fc6e61bbd88d38278e090988ca772172c9eeeddb0165a6d6ed3)
(br 177
(pk 5 18 0x37c5d0b6eb50b4765b1117dcc8ff7aacab01eb0460ad7679d6cf0aa4abf2e47f68354b)
(pk 9 34 0x1da14ab04c299f1842718ed9d67817b5ca052b3b78e2205b203d0921e331d9bd85537054167b95bc2a9267ced22898c2121180cd74e11479f596170106b815ffa565bf765f558dce475c79beed2d92a0aff9d4be1e84b48eb1d7b80c458511c2a2d21c67fcf524e6450bdc3f8fe43d393adca55c788876c7b5481c4daf1d820c50e50f43fdb73ac91915eeb41d2696f9fe693b0f11485a5569f107ac464a91935596118549da262180cfb4159ff43c50c0a45ea2fc2e9339b8e5657ebb1b80ce6bdc85ff9f4e27ae5dab24d53da472146e1488a6e15128ae099474d763a9e272692eb2420aab7ff6cc6e65122cb01cd13e37cbbce390132c286c840bfeed06bce5259bd9b809356d9cd9e82c76986e0a16d55abfce70f9cbc3d4f3b704f197cba7c030b57b85d6667d6ad30553d7efb2861b211ade71572decaa83bec367353d66f39ed96232a9ed8fa476f5397aa1b3978799f6906d0b9f79d0389813720dbd8a88eff1252158eb1c045786e35752c04642ae1b1b8286e42bfd23915291145a5dd1056a7344729126728c911e5de7b7))))))))
(br 141
(br 159
(pk 9 29 0xe6609c3f7769f6bb55bfec9e7efa758a35a895d9606d695b4f2b534e60695d8e4f9f944e6df0ff161b07eed63b2d14ca413afdf5d8bd643f1d730a49a7eae2bb1c7e4c967ee1ae758eff511f9ccb3af150342bebfb75a2b9be82150beb4970eaece6a2d9a09f98bfaced9cfb4edb14a3f7a584d32b398ed76bcfbf5bfd2433305378d8133ef947eea77da495ceaa80d826559eb63966c53afcdc22356f8a4fced79b9851355db116f28990a8d69bc3a1aa8b58af78edd3fdcb37ad7a9e732695c7ead65b161b5f00657b356bcacb0aa960ab211994970d907b635e902bf77686ce63f56cd4824bb2358abb7fa8b62df72b9354f0dab47e5615c56a7854ea0eed9cd4476c15654a8d7ef3410315d7c069d01403e580c7f45ccacd777bde606afba9ef01c959fb8033f158d6eda9c14beb3af0ac7f5a28c0c1ba40194ed7555f9ca9695ee22d9673e5c1ad7ff24bab4e6e5ddb249af575d9cd7e07da05ab2ad77350353d15aadc25f0e8aa6a4d7b71c5a255650f0aa71323f58a76a94ae018b5ef6462f7dc9a6527)
(br 135
(pk 8 30 0x23ca995642a6ce64d65aad4b5baec7d6686eae057956aa7a6ce6b73f1143b4f662da9f1653f32034de8b0a87e179f7cea54294fd5c0da72de0e5dd2d64483a7ea7bb9763f72e37eb108b62daba3169c5787da791d56290d5b9f36639e68a55b9d08d96a5857732f5dfcca78f17e7f3528a4baacc3e2b2db4a9d65ef3efad8b79857ee26c8eb73aabde5798fc2a76c2b3d4791504ae7317162b7199e5f1c2954e17cd76d36723596c2a4500b4851bad45e577b)
(br 123
(pk 8 27 0x26c67c4a0b8a4dcebf280ff9fe035794eff73d6adc11ca69eb4156fcb9d6970543a145e4e3feb4eb1772e365ea9e8bcc2cd3babcd6e2b67adb3ac5a9e1b59bac4ea51975a731db0ab2c23015d9d1742876dc3a362fd3cad2b4d46b1f45a7b03767ad17f3d2a17e95fadc0b6545ea51efcc2b1bf2e15ff89c6566f581316ac504d6af332d17f83dd4b79576cf759ee9cc99ec5ee5ccdb79ad5edac56a5a1b04f53c8a027b39559cd7679dbbfd9ecb15836aea58dd9a2f7585f35c714f44c5f583513bcdef0dfdc9a9db3753d769b5b9ce751727cbd0b29c7ca70d44ef33eeb7169d6723717bd9d68a13b982dd78f6ae539d28f2e3b62d5b85c5e27397675975a963d9b85e1)
(br 155
(br 140
(pk 8 23 0x28556d362f3addab64d23a6cce142d5eaaf096ba1e75b9ca71785f4b75d102ab2590aa793425ae9b565ca58cfd60f53eea571b33409155175659954f590df5fbc2d0daeeb29e168a9f96235ca7a5d507ace33a7c158794698a512a9b8f92ab65152fb4eb0ad9297d4598554e87bad2c2c12e7493a1145a293f1f22bd63e8ed9fb2cdc8e1fcdaefca759634e1b1f96d37353b524a46e51cd56d7bedcc98cf4e5a92ba8bc73e3d76adc7e7513c5b22c5b0517934aecd53d6e9b76d2c378794e370194ac56617277d6a56d67658096c02e779d1595f)
(br 175
(pk 8 19 0x150486d4ab11bbb5ef0be0d05b88bc15b1007376901bcdda2d4d82d0bbdeb7923794022406b11bdb966171b8ba0af789d4ed328397cb7d6211d6bbde59f582c3a4e9b71115cc55b9560402b4305c56f7a9d6e6b80779c4f00bb7620db29ef56249a49261e6e29fde0b434ae9b5b8082f68a75b5b9a45a675f0d76a489554ebbbad4eb2b7985d4d1d0ba8d45b1b06fe45ebb5bfda90a4dd4f35)
(pk 9 24 0x6c1b0a9b7685a4d5b873aaf0b4b6172f59b26a71ce92a5835c48a1c42b4acd4e83add4a694705a06388155ab30b8b5230577152c57ca0f94a5bc9483b5d6e739a57ca37a058159a321ce4e4d35c342f9aa929612ada9e25fade50dab45bbb238bfd4aed3d0c02e96d3265eb2fadca4677ef4567382f255b0940c3ed3624aa4834dc338a9079505e2da23723bcab72ba6ca74aba8acbe95b9a5ceeb0a39d2a360a9ce246705d8385ab12684f4f597048e4f6723bb69b2bba85d44672f027aca8369b5166b8ba7bf7719d6c674d39c1ee9e862d94849cff77e7465c1c1a4d2385ab70dd5a561d13ade4a6a755f2dfde2dc64a58902b4e52a8ab49f148523f59d62f5daeecd2b9348ea20a13336b732c5a7953648c38f580d62e7269383aeb0d52d9cc59e539d37d6240ad3e77e055da6a2bc5652eb56ecd2f937b4a56c6e671747d13bcc53292ab5ddda4715bde2fd6b232685d26843d6b7364d97c8a1579ab5a7356e26d1a7d5)))
(br 163
(pk 8 22 0xe64526e27d4b1b832abfcc59f3d78276635967b6411d4de4f8fdaf76d549b7d0c1352c1452ff3efba8bcd7edbccff0d40ae4b3f63fa729c197398b0a4de0bd8367985e090735d57be29267b259cf20bfeee739075e099acf635c6bbdb3c1b547e2453cf63dfbcd74de1ac4c1aa97db3c3bd60266d3a94943de723b2dd4536272266965115eeb05af75b4aa7b3e8e60f60b3d7c1ac4c1a9edce099ae2539d9eb15e6bbbef5e20f6c29c0c2fdb398b5f61b269ff680b8b4fdd66bffccab21b27cf635e01f6e9d660d010bf2c33af7acbab8c674b20ed73b69a769b86c169e796c98355e8dc362e19d343f0fe9e2d7599564375b441a7098354f8ed85b4f017b521b6bb5af43d622d27c1686af32686cf6e72b)
(pk 8 22 0x115a4f6f9411fbcceb5f21e2d1235f80d62555f598f11843386895d9ed5676c2a79a28f2f69f9d6148c818ed3fbb27a22de5ff52a93b64272ff2f9e53f0b4ac0fca26b23a9558b456ff09bf7c4cba19bb1c7b76e7867c03fc9caf70bb1c06ab31c28fab222c8e63bdbb6ae1ae1504ebde58a28970a58d93b64fd612f3d309ff8e55cf057ca05fdf3cacf2643ba4290be60af09c8bb3ac0c8aa5feab0abf7c4cb49f8bdfac2ae1392fa8b3cacafcba963ca4b91d9a1552ced7b63cf45f35))))))
(br 156
(br 119
(pk 9 32 0x2ed6c4520cbc859a8f37ca6f7bfd76178a9546df3a594f3f007ee2d3346f5610ddd38eba798cdf753833658a5a4fdf990bc994785fdad79384a3ef5527de0b23c9d57db86eeb5921388093e92f30a5ed187c493138eca93beb753ada8acd5b46ecdb6bd549f5f094a593a8b1d72e2b24d195dcca30bbc5f6862de46c587ddad7962f5a0927c9397f336d0e6519954176a9e4523d2c91b4c7db5cbbfc7eab37197445a13db945d75448e9fa8eb418756cec3fed47e797a28f4355fbadd9a53297bc7649b16f313acc9fcb29791a5b0773ea30df3c4aaec2ac5bcd918fcebf7519230f97606ff058394c9552e25105a1e3f75df2c038c23a271f84fd64a1b996ab45cf993250dc8651a302783e3b1d0ef5f2e598ddf175c6a2dbac09d7da2dd911cca3ce4af55b4d8fc2dfb9becd53b5e62dd7cc5b4dd126ed42dcaf69d428ab2725c7e0a75d9a98b79f241f0c3d4a5da16a8cbeb75ec642520fd616d7)
(br 175
(br 115
(br 185
(pk 7 20 0xa46e1db34e60388b6fed117eea33b10039bbe4e7690593f6613f3e1b678f3e72b84e4f8c204cd33c4831475668281d072c435cf88a10fb4dc366b29e67c19bce0d01a30d60512845dfb65a2f7b41fbb86f9e731cecf82c130f0e9389bed5b21e271bbc99acf3973b6d9a65097a14371bfb)
(br 234
(pk 8 24 0x7cac5e772e52b33ce09a353df7710162c9b139ae5c0566377c45792bf72ce09ef4bb17f67c9cd6c66b9701ce2a301bd0c32d15ca57a359f1734b4260b3610d0501423ec9eb89b09261ad2798fe6b1659de8b6a466584fb30a5a1372e53cdcaab76f0dc5a19909c6656293c9f53ce5050f25dc4610b5a52d334082de5c859f0970b4346d06cd1ee01cb6584cf93e3585a3eafd2d29a6c6e0a69e5c16184084ce4333b4b7cd9cde77987c7343dda724e1b0dc5a0695db081213352e5bea25c142afb174260b6fddb2b94b344bf94123e85af2a6f66b9b3cf9a30afd4fbe67c26528455ff6df3ec7be2d25dd7046da7)
(pk 9 25 0x38a08e7627d9d9e74195691089c7c9581d3653fdc2753a072da6c16f3a3dc038ee0e539089936a7793ec6c820495539e7f7b166bba84c044e519b2d9e4cd4b9e5fb86c7353a8b6999f138752e130d83405087886c9701c54527dcf2ed01b105268b4520b457b8ab8f22b8680cb452827110d363981174cd4b96c3616a8cafcb8dd344fe538fdc5d1c52e0973410d9a45a13f3e7dbb6874b69f67133e6f83375058f96105a122611536fdf1dbb601c17340a1d9aec4e672b79ba5a1856f589cccf92e71e5c0d62734f20d0f83e4e04fb2f44d188a3b665b2c40ccb7f673334282d00e0dea33e8a0591426d7af608e60a4566923416c346cfa71f7c4e29dcc48cfa8c5a9682d370d86e3ba79f701d5c1849caef386c975982d7ad2533a9e436b3359f6cd79c3657d843e7d86835b986d4f0f96c08970a5ecb419a1f9)))
(pk 9 25 0x2b38fd86afdfef7d3f5a1e4b8a64d3dfbb51653850e74ed77d9cc6d0b69d66bd098bde71cd9f4921ed14e157c14d15fe732f8990571ab2ec6cb3cd0baa7575b808151845afb0e9384e9b59ad830b880733e13fdc906cb7d63efe4484e6bbefb4ab2cfeedc2f9094810906858a42a176cc16f6c711246a4f829aeb787897d20b69c7df7d817662775948b684b76336682da70eca6ec42e210c36f31d0126febf276d6eed66893e42d0b63f729c7fd3a6fac14ae55ada8c74970b4fb1276dd86d9a02b7e5cf283a8a22797c03fc95f3445ed8761dbf1f556122f0159a350ead9a64ad469fcf981b1ee9520e0debfb9dbed2c56e36826e1c508ef3c4149f789a1a646f25735d7ae7d467be55d6ea209ce9cae4d518bd5653397ea0ab55be916c1f2bb97462a8e9dd6b73caf8434eb7cf2cc4139aee27ec540a6edf))
(br 105
(pk 9 25 0x678ebb46b0da5403af1d601c450321755e857943bb155e2ec29d7642af2955095c6576bd91549afcf03305b9741f187672e710af35895dd57b574e794f9a753c3b8cac4c68ea5acaacf602b73ca49bbb48ef28dcfb3699f229082b623b7f36daae9d6e7b53d06b3cd0dc370d2bbcddaeacf2b054f6a2c9acd9b0acf23726809ee5df60583816a9947bf320e41c565566254ae0d1e2bbafcdf34a24a6bfac527b759f674edeaabc7b951d6ae3034959f4f1e2b91eaa7979e91d2f994b64e1a181b4ea37d9d7b4a783809e79adaca3205650d9d6749a05434940d2b2af0b3ca4891db12acf59497c8d54b53d7a0ae79156e9b29ce8ad76830dff98d663a79b199566d0cc7d576a5a9e5113556962b0a8da06acaaa8ccafbeb137198cd6245135e1a951f61ab24274a58aacc6b12c796177db2ba32f3a71c4da79d24a994953b8b114edca938eda55e6752e15a96368353255775baac36de720e1f13435ec388f9d027ed57bcc9f4ab2825e40a3a05a5c90ea543e32d5c9a1aa5a492b3ca5b1b4b3d6fd45589156255c08250f9e5a44c9a7fdba482513a597d9eb342df)
(br 91
(br 189
(pk 7 20 0xf7acaad390b9954294f919d776cd0da0c12a76f8fbc6b6599be336cd4cbc66d9d2c053629ca44a0d76a780d4b75010fab98c14df4d31a9ea584ac8bc9c7553fca3230b4c5eb246a6f9b84efbb7)
(br 196
(pk 9 36 0x3584c04735723ac40672374d89cb64b85a33efb1431b871edfc828ae0d1318401df6e44715a7075ed7332a8855361b5dc970185d2f53a5804ed16accf2d2b2a715c572bfeca75306e274de5979cb804dd4ef90abce83f50e7f7771e178be0b63fb6dc2cab94c159ac5bcda63c8f955992e5b830bd760d3c81a25ef41adccf926f3895d405be14d979707077da693c65f0cbf508cd67545183b5c1be33430db04d88081a37218095abcca6a98e0e27498c756f4c7da5f0dfde09ef13097a9ee1b6cb7788466cf84d0d93ccb6303037aad3bd0149e498371a907027867e8c3c5bd1fb01b8d3e02cdbdfd64d99632015506803fd80dce146ec34ae957dadd18a73b18d9f6538af1ad8a273c1e0c06f526cdcd71382f155bb4d8d6ca67382b4e52f25ebaec86e0a631697ba64a56e25e9e4f85475795b39c573bc4dc6b557dc1c179bd2c9beb0d97a1bb5ce741e0f49440b367be5b76816ca0c9f3cb164bf7)
(br 203
(pk 8 30 0xa43df15e2d5b97de73b408aff78c134766a7a35934ca398ca254c53bb29de57c808291fac1ad4ddb4f48e16b4d93cf3629c2978a6366307c54ca4d1ac4e2fd9318df3447fb7986c5e0b6cc27eb2981ef4e27c2dbb8f3ade652d20d29c18c74e0a7d891b80adde76f96e004545aed37d6c959b2540765bb6bb12a9d6649926f65e212a7b5328c505aa792e25059be9b0998c55b798168c5bb82db71adf6144b82e8b2a96d94ab249b2726fac7dd3a548aeb470f22d73be30ad56f7bcbed2d32a5bcd7a35c94db4b61364d4c85f0727da646bad8d64db37ca689e30bde2759a685e9229bcb18d8b6eb2964ed20b07f7)
(pk 8 26 0xc54292d57395888b9a76f2e49a594b0d492842bef4fb8902f9824c23ee26dc0516a5c71fb107f709b33ef763ee39e31272573dfdb0541a9924e20a2506b9729a7c63fbbcab13afece2733ae3c2d37055f75b0a5098f973c849cc49e44e4d054644bdacb1849779d769e82e9efa774332b98ac9a4a8d887cd06a6398a5f69382908c2bb06c797621a76f886cc2b80c7cdc422ff68c24bacedc1579ca731a2bcfda2d3ac4216c7b2c795302e0c9f2dd905a0545a431e04c580ade2dbf394808abaa967112612ea4d52def35c1a816ab4fc956ccc64e370af00d1fac16dabb42b8b56e8387916b89f29718566a5ba8dd7c12df0df0a6b1c42ab1530e35445acc4e358b60b62b7d38e216bb41a7ca92dec412df2394eefee262f))))
(br 121
(pk 4 12 0x18b478ac2d752686f8daf67a54bf7e53)
(br 98
(br 115
(pk 9 22 0xac9d4b75a9cbe35d07370dd3479f3076287da309db46e7b2156d52da6cb1269a243b5ce5bb5de68a5f41c2bcb84d535389a244da987badc531ac2aae35c6bd395c9b9a35caec59b857a9e5a2ba9df75b854d715e1f01b971b898eb4e538929b9f1b93445c5b8cc2bc8fcd05e2f95179ced51129b3b7a8afa6c59351ced00dcb8545a7b41c7bfb397097dcd94c6bd39081bcf9f7fe9695de84dbd39d073b46d9077276a4d2d5f23bce5b2684a96524f9db0d6f6ae01b9acc7b53e694b29fed8b72968fbb5c9f39b13b32c6b32efcbf45114c2119c86b731f7378f0acd8ed87b8af15f2c259bcb94e6d1f7dd45eb9c48c2b325cc5827b69c22d3866054211c2827b61525ce7967dc15e708ca6073ee6d13950dc577b0de9c57118f7f2091315d480c1ff386f4b11ef7621cf99343ecd58bb68c358de6c6d336dca7a114fd7fe2af57d3cf)
(pk 9 27 0xcd53a9e79a9d4c532f62dd4bfda51119460df2650a95cb63b31617fdc15f676262d5de74d894a75da9926967320d4aa8c0aca2439c64a6832bb2d36be17e27f53ef4f126ed20d7cfbf514c4c53419cc2bcc84a8e7be4e0366cbe3e8765eed16d3ee038edfdf04f3892a50c951dfc9cc1fa79c84cae6fd65edb906957da9fa4eaed799d72a13d2c1ab723d39ec159184d2a1f6995b92e2773273b284f4593ed326af417a9c3473f669372f69e1bc0ee5cea4ab7a24ab4a9dda2d1d79aed5f8f1f6d732a8c3ea5ff8eb3596ce41558badf675cd94adc249b0d0345bd24f91def8f7dbf73eeae3dbaf1641d7ceb531261341ba93e5f7985aed5e9cf1e923ae9ffcac15ad94f45ef2b94c4e16bb424e7791db1d6f6f90a9d96cf357398da5fa725d45af5da1684a9e83cf))
(pk 8 26 0x33cdc16271cd460366a32477d8ae9c1ba9c97158949ab7678c23fd413e73ce6d15eec3759adcbc379b3ed94b3139e4caa637d4b8351acfad969529fb5a6cf3ce3cd77f8bf7dfad6e1f7bcbfeacf0986a09a789513458254f8b6bcb70c3f74aa9e5f62d1eb30fa4b3dbe12bd62edf994d74dadce65f5164ba3cec6ba57194ec6a60ae9c25da47ca94c1206d3e329c2da6ff1f78f3c1253a79a59eb14ca6b9dde9f7634aa697f063efd6ed52cdf1f776dee31ff4f9e2ae96717c8d60a8f399c8f7db0358337f3465135b9b883894a56efbbf6984a8b27c7b79268ac3ebd2fc2cbd29a9f199525fbe4e23d1d960114f684cab5ed31db3c5b77)))))))
(br 121
(br 155
(br 140
(pk 8 23 0x7a57d7b58b19cfcdc9f39c2a15cebc994954d31bb456b61ae2d253de3abd1d9ce5b26a074a897cc6d0dcbc2b768ed13dec6a24db11657558942a3fb7196256738b1bcc9f1b56d85696207338bc8557c644bd6232d71d26bcce70a8563d170cef2a58d0d195e87cc60557bace24fd99d652cbced673df39c3d3b6dc6e7919c5a368905456eb157d2d935b8ec6b11633f6baec413e658adb19ef8cf1f35)
(pk 9 26 0x12c5877666462d0bc93cacf22d19e54285d57b1612a7c4ff513f2469912573581f16baadd256c4f82ef90997e904be7d643c5e09ea1f599d59ca4b6d292a7d2ce8ed9784db3b62c6baefd7d0cfbe165de62b2fd4ab698b2bb262b0aefc8aab1b4f72aa79b82f52ce22657531518a1e877cea7a7a3697e17a9759154f7efa7a57f942178dc9a1f2df68ce7d3b64fadde53b4f706a577bd5a7518a2b53d934f47d2eead2b8351782f7694a49dd2d3793ff2f383532774bf925d4f7c537bce7b4f48fd61db31b734cd8f0f95f8910f6bbad243ba5b4a6a14840609bb0bcd6109994d02ab857d32835ee030a92f6635325f9a0b69efb3af8a6f27d1ea6323b376ba97fa4cd336fcdd2aa375877161f2d8db8c05750afc6ed3725d6af28956f33e4facd6d99a52b71d719338fa4d3c98ce894832f33eb3148dc8ae2598dfec1bfc42d121d63bb8ce9f49ff37e38d5e0b4a5f7e70dc0c170975427c56e154de5206ad82b773ef1b4879fb373b6c62da2b4b23768b86e17830e8b6c475150527d8d35533f))
(br 97
(pk 5 20 0xe10fa0741374b4a5462be934f58ac6d0b44b8a8afe5c1a55e2e75cd5667b)
(br 123
(pk 7 25 0x1a95034087dd455a5ec027d1c27d5b64523ab97c6126a6e0d58b5bacc75d6bb90bfcb14d56e3aa586e6b2f46f042b0175150563a145b5a5688a427b0138bec5da57ec77092eb779e69560acab1d8b39a278c2ff26adccb5775adb66bec8577cb95a373c93e7b59979da29099d53)
(pk 9 32 0x1c4345cf2c5bce82ea1f3f3ece86f660d472e7e2d035ec7d9de35599a6eea9202f39a99452efcba8c17fda64cd75fc40bf5cde0ef5adf161b8ecd6668d6193ec66959d1200c09f40bbcb9bda7b0940d0a44d2c9ad5ef7e6dbfceb096da1287cec1f336def167583e0da586a04d2dd6ed3a2af7b0af35fee7d8b1d4ef837eb277d8bc63a1b18b8daabd6d857da768dfac253b1f5fe57c107a4d51906f5f6c5bb401373abe051ec54e735ce68f722b9723a6f3efadb1f47641c62d0ac9305fee5cbe9f0058b0dfeccf84f1a8d7a43d5e36606f68daf38368ba12cc4206fd8945c030ca0d88561a914f38b424feb436e39357da5c52c48350aaf5463b495af495185ac732ca875343bef26ae73b7a87a15bb42a1e85a731d869daae1d334aecc73c5946d77f9f226cd56201c970a946d73f02fd83bf6f22ed4a8d9a9a9085724ae36f5b497c0d3ce35dc0d1f530353535d5a0275e38da56fdadd9eab18e15db0fafc048ecf1ad562d2b7fcae1db571d92ecd2fb1d4c2ab7690fb3dff665da7c4ff989f173acdcf65e0fba8ea7e1f4ab9f5e9153537e1))))
(br 166
(br 91
(br 134
(pk 8 23 0x32cae5f9f808040cc75e256d88027f6e1f94329413ad563cd2df2ef2a6e738943f0b00d2e1db375229b508c50d0f4f56229833b68e8f3e40352371434644adf2ab903dc0cd48860358a1e392bc2e9c37d32f4df76c8ecb0167adda7760e61ea58ce6c8d4c7bf195a24c7f8cae8cd57581682df0f4c8d6a5b738c7625737ef45264757a98a63f095486655e73aabc8a4a7a63c9b89)
(br 113
(pk 6 16 0x1d66b8866a4f919234e79023ff5ee37ad1e72c9a56ab9d0f482d33548af4e052715e0d771e2ba0934d7058905a2f93cdb4c83175c2cb26ab4130a4f9cb4c0a2d53)
(br 176
(pk 7 25 0xf795c1443228ad3d73e6575bb505074e220f8fd350576a0cae4e29b70063d6e2be31866caa9b41889cc8ed253c7ca8ff4f718460ab776886a788b238cc98e6d34d85be39a9e21adc8a9bbb29c4e9717614af964dbca825720b2369a6f18fd065f695316ebd5257ad)
(pk 9 30 0x295a94cbdead70333bec6a67d8e82eb678eb6b94b3d8b27ccefc3c6bb9d191ae16630c53bc494259201e914f8d6e5208e8946b536f962cc61ee78526fd653f7899f24a7d232c794f538554ea8e216add340353adb47a0d8ead5ee9b0aadca6ae55478fd4e96894ce8788a48a7ac9c33cd0ccfa3ca6169e4ea068a7235f1d7612ad001d254a28b1a7395f8af398dc7e1e94c3f538d06c75dd50d7568480f6e2985ab7478a6472c2999a8a3fc68f15e954d006129267d157679659356c319bfcb2d5a7211a3dd6b71354d5c1aad473e658ebd62da62bc975b8935731e55af5df1a0cce8f4d93596cd1149417593813a70529a6c7f3532c79274b57fb405ad007494d138552a639b095e71ec76591e0f454444e731da7353c07390aafdb082889f88f8e27e54e267cd8b400737139f9c56d760067e9505394d8addb5a9ce0b2fb2c2a22c23c68f5703dad6995c4e498dc6f176f52332a35c9525d6671200e0f5cc926ff12152fb7c00e16a4b3d9a45cfbaced274b81))))
(br 101
(pk 9 34 0xf7158e7d665175659682aa4d03eae4db0109bd753762c4db4d0db059e55783ea2c3d0ffedae4d9587e0b66ab5ce4115caf56a7ba8c3faf155d71a904f3cc1c7304cdf59d0ceb62a08ae32b4cd09cd5a8ec84a5cd351991143dcd7bb6dd76a79f96f8e8235f8412ea1f5a88b2b51d05654f33b5e6512934af17a738e6a33413f21f5b8cad2b9cdd69e8da22d4f593bed9d60e1f8a98e7bfbc2b5f1c55a441fe35193d1f534c74586ba31566593393b08d1eea7be52ac708b9b614d48e9b5da8cfb4be1ae7e56cb59168d780eaafb39934be3cb1d964d1155ed31f5a54edbf0d41fab6ab5ebb8af709956504bd8389a2d35ec6565ff303eb5df65ab4c3eeb54ab038242f19f7070d7c7db494b8451f4f86d0ffec5727ce71f048112e162b0b415792111592fad8e651809f95c1fb5d7b8c8325be35e1b48b4c977d9ba6ac7215ba6c377990a6e7aed1d95e0c75d6a6d9a7da56f4df7990aee3c4dec66ba0eeb28d7d62ea1ea496203d524ebc75d1b5e55c63e4f9d6b67c866fcf68861198d6cce4fd8a8c4b8a87ee2d847680e7df526327d1c01f1cdf5ee8a1117eb58f6439fb63c7203147f3febdd0615573de2ba3ac92e8339a1a7)
(br 81
(pk 8 18 0x199185568cdf6bfcd5a53f88274cf59d6f4596b912f60e568bb06550fc789beb506236e76c1749d6fb4b93e0892ed2156a36ad8f787cedb5c8b5e41e3c23652afb3aad55a152ac2947db3ca038bbf6fed1fd6517bceb835302f08fba2df3edcd386f6546e652afb7bc5b22a34ea2c9f6bca76f8df9b316ad79c795a369becb7f87daf0ddfe3696fb6fb516734dade0c87a9af9367394eb6b23b27)
(br 86
(br 164
(pk 7 15 0x64daf1209769f97cbb6f8df56cde130fdd7fe76a395aaa5370f98efb4ad4241d88a42826e1471491675ff90416c9da5ba30076fd38b73676ca647bd68b4aa42ab7c416ebc16eb18596f32da548816a78f)
(br 80
(pk 7 27 0x5dfac0bed99c3d08cd4bde558466839c423a2b10ecfc565f07ba0e9c22edc593e35fdb7a5380ac844557755558b4ed115b0edeb1fa0e9c2d4b8bb88d4882c9f41dfe12aaf2a93afecede64ebb53b409388fc253e38a613b87b57605225bcb076a3225b09b73fd5ca341cb6b2df)
(br 199
(pk 6 14 0x3ed3dfefad548a47095b9545a05b6f965708fd68f2b82b992729d6cfb55516a2ad114785acb2bbdf0fcb675d385ad78ad6a0a570995)
(br 213
(pk 8 26 0x1597def09af7393efaade576ce64541d392a56a2caa4dad29e3c428ea4ae3de5f7bea2c4ff98ac8f95273de24eb14c8fa73de2d525b255be568970cde2f8992b50673a75e85a53959efa22cf58509d5ced3f02a5c248f6f96eb61788a713afb1d458a63cae41e59be5b8923ddb55c35b4b729c5f0a8f55524729e894f5a594f91e2d2628df255f653b7d96a49516934ed272b8a752a656977eb0b4b62b239d7053be5165f2da9fa195a7dd389da6532bc6f94fd61f755ec1cff8f70fc4ad53bac5f274196f99)
(br 220
(pk 5 13 0xeb29a1eb17f93a9c8e9522851f7d38f7d390c191ff64d2f6aa937cab5a5689)
(br 59
(pk 5 12 0x55394e0df653d19d71ed799b442d015253ab803b7c235a5689)
(br 52
(pk 8 18 0xcb5f955b85a2d9129e3c3fad2b5342ff6bade7f657089e67bd4d1ea4ae11cb256096ecf8a45a4e3aca2fde8f27d37a923ab44722568b498a53bace2122f876a6139111e8b10b7c278f522fb3e7beeca7ad0fc5b63be0917d6e7ef2a0bac4e7e5b37d5a12a726fbb8996e8ecd32d761689cb675220390f1b6eda3cc1b7d68253dabb414df521de58bf1e53d696eae5f9be8f15fdad0c221d889f826ee8387e2d2ba3c16d6e09e1669d06beb73b6f4fb6f97b5a5b8920e3d1a86d09cbf59a73892d820352cb5d9ef169355a56892b87ff650c3fe1)
(br 45
(pk 6 13 0x5b93eed829a7d6a29509b2a64e9ea8b091bfef13f1e9bd542722a4b7472ad6844be02b22d)
(br 234
(pk 6 19 0x9de65f270ba03a1e7bedebb37c9eff6309354b2c5f5702e3d5a112f91d768782adc4e2d15d5a242216bccae33a9a0e17ef42cdf0db5192e2fd3817a8614fdf88fb7e1)
(br 241
(pk 8 20 0x66fd977b5269c562fc3ccbb735e44a78f05b5a2da3d345baa53c1822a4a64514b5fe6b723ad51e4e41828454e2b4aebdd4d7f992e53a1f442f915b3edbe7bc4bb69068f29b2c16d117eb4df0cfef13827906b722ad47e2548b5e27d4c36c2d51555253c79549b5a6f9ef13a3be5b88b4e76add2a453f32d56b45f4b87e22b66f84df6d0448f5f2d9cc4593a89da234e53d69f6df1be248ef85b5f1f8bf6ea2b54789bd7d9a421f7daaeb4df21e242f108a1e7be9d6453afc1811516bea5064515b2d6cdf3b44d6d)
(br 38
(pk 6 11 0x2d22b2dd6cd05b564b82daa5a97d1eeb37d9b8279ef125714d1e475383f6a5bab87e9f2dc2a54a75b27)
(br 31
(pk 8 20 0xaf6e47a91b49c9ed38b6148fa25b9f956b41e9db0f53a8d645a6f9ef121fab4aa734e53fd934ae478a72c9f14f58296d4e4e5b89d1dffb5f275b9da2d639be7bc88a7a1887a99507dce6590f2fa90db41e7b84e23a65b8932f8422b6477c169afa732cacae53f434a82d22054b94f44879f94eb647e99be1397cae0aa7533de25da196ecb568a6a7ed96e7e37e898b4f8a56c5b5b852deec87bde2db1df2dc972aa09be7bc88fc5f4d7da92b94e2d85aab5247669c3af29fec9a572e85310c7b38466a727cb64e7bc4bb689f02c9f270b5dabd3ed6e511fbb4df75bfd4cde2f850fdd7af1beb65b895a1937b5e128314a987e13449741c53d656a7cb65bb7f04f)
(br 255
(pk 8 19 0xb77dd39936f945cab2d5a222b7df55495a3f1682ed3f68a56f1e570ae53830b5071b4533f0fd3e7585538a56c9ceb7bc53d7937d126fad3b69708cd7a126f8169c2765a7ceb115b76d03e672762ca72e8152e53cde29f317d6c1fd3a7cf3115693e8a2a912f8b40a24cbe19f19853d52db3f410543d6e16a965b5e5723ca64f829d7ac879f9396e27477c8f0fc5a0b4ae0af3532ad68bf7a125b2ddbf827830ebddb0508cd4ead3384e9f5ea89ef168b72717ea93be1fe2ca2ab7a65abbee6f3df2a76ad94e534b94e26fb696e7594e7e3de4e4596a45f47b2e0ced115b3feb45bfb37cb7125bab91df)
(br 248
(pk 5 12 0x5f6f94fcc537be2645f2b16e7a29a7a4709ed5a8a62d2b8af1e0b4becdad)
(br 24
(pk 7 12 0x5692b4e8f149129fecaf1f06ceeb27c1423317d6ceba7273edbe5b89148ab01e7b93df2c1f838fd1119ab49f11c5a2fd5e9ef13c4f89fa7338887eb66132f841b6f789b1df27b96d7d0f67eb115143d06f8cc229f08ccd3c73de241236c5fe176d)
(br 17
(pk 8 21 0x2f59614afb4d4f3797af7c16d115e5416a3dc8ecd2ba9c53061ee2e94b234af6a3d44adb24f914c26bd7a566f8a68f2bf58ed0552b75fb2337d445f169efbd05b5a119cf717d2e3ca1e5bfbcdf4ae2c29c79be7beb46fd3829af1198bf7a6584ea4145fbd5685b379da974a9965345da189a2ba3d648e45057bc9d2aa26f95aed0522aee9c5f56adf162fb2d76aa5747ded8ef8a7d7baa3dd6ad4f707b8a5919148eb2b79bc9f2dd962d3b52e6f9f645a2eda5b8911eebe168ac8ab7115b)
(pk 9 20 0x2c49e67db7dda12b717c29db547be9c8956b51e094704e593548a707071e920255ed520ab70d7a9f7a28be6d3cd1cb72b3ae54f7bac88bea75b272dc41ab5202a31fac8b45f539be4d7d94f2a53c795c9729c9c5f1391114a78f7695c14254cf7add96834f414eb125b8fb8423327c1344137a5756e6bb4307e76d394d4a1e575b9efa25394e3cab5a2db7c5feb14d1e02ad10aae9c67b227c7c8a6f984031ce589c5a7bc4e8ef865aff5adc27226fa8b23a8848beae53c788f52b75396e0cf797eb463c3def1fac8b6c77c2715def5d9bece11987cf7d3997c213de96e7e2fd684fe689e2fadd962d1064ead25d7a6bc52b770a6d65d0cab16cde95673de24bd1199741689d3e14eaa2752eb37c2d5f516b75b2dc16e599d7a291f6691e2fa9a9c14b64e7589d1df76d)))))))))))))))))
(br 99
(pk 8 23 0x6eb721e4e09a992e3f111e4d7dbb5cb6a729c16dea7a5385a7223321ea613b8cc279b1b436ad86d82384fd4eaab15ee70b98284f9a2aa2f58ae47559e6dce155030e7c279d7954063c22b348eaf9624c686ab040f6ad69be30eec5ceb67ed85466b6ca6265cc8c791938bfc79af32af58894f1e5b8b576639b31b357eab53bae7a47e5846369844d3e54d37846cb4a96861ea0a891c56c9ab54ed7bade6bb89)
(pk 9 26 0xd72b748f43f39c8e0b34d5a0e55cb0629b87e6d0fe8956ab056d8f2578f40b1371df02dc66552de994cd30f08f18d7b345488010b718f4235b8c222530aa9c4f1e478dbd60f5be5f19a430861f95749196bfacab046dc67c9591c44dc2305a2a0b54ecfb1c2b510b7074647eaa82f3c62bf32698f37c466143239079bc038cb1df135d0f1137c177a26fc6ad37edc0af5813a7698149bd843f7ca466e26e4d88cd3ef113d2869729c5427530548d4db8c8f029f99f63ac497b729eb41b9f94d4ed323a4ab46d53c5a6f88a29f23f09d4f0f7321f8b443c7be667c3f0264776668a88f379b08ca235fada4b6f36bc2d732955de98da139349f398fd8b510b54c44df308398dd1f8ead2aad3e69d0f05a8af50655db85af333ebe3e6463fe9c9712fa78c686398a84f3609896584f2a698f408f1a3827c66d0fd9a22a2c2a0a8f238b7376ebb0db5a43e4a1))))))
(br 176
(br 101
(pk 8 27 0xa700d4eea5f0fa2e51b1bec174d552ad3d8d698fce53badf6029eb857ec74705c7ef291d3d708bd7ec701cd7f9c41566812018be33f05e0c5e56f5bce5f3682ea722ca809adb10fcbca9914a2b2dc2bf639c5fe7de32b3cc1b4ff1ad95a453629d149a9fa5c7395ab726b34173f17b84458e4fd8bcc2e4112b247ad491e2450fc0b2d7ee136d1588bed48a654b6714dd98ebad15a55f6336b46b23e3015fb84e29b2dbd8f30198cd4b2c52a7890bc5c034b7dab8368a8fc8adf29c552bc56132fa9c4404f35a714dc78a580c022f12019fa5a2fa68eb76d5277c04127f62049ffd9048f1f5a1791044c2527b4d4ae3c48ec7a77952a6f9c536ff25cb78b)
(br 96
(pk 9 32 0x2ae461739adb2fbaec47e15110fb1d24616996de7335c4c7fe9505c3edf254bc454b8a594bc66d1c4c20a818bc23493cb1c50df23ab1a72f63cb10a574d98c147e2ab1891ff687d3781ad044d2f3471ab1433b7e46864f47a0469a83aee3431f8694b572b594a715297061b58fa48243d269c5e4d418fe54c60abe639b5318d8b47b5324db27cae06a97da9b134da82a60aa974e3cb2906443f5b3cc6d9202471d2713785ccaf397c3f5a92227392e5b1d478c2d337dfec7052b89d376e0daab4f69b854ec7497b31b2c369965e2e0b82ea77143d7733928fcdb4838da9b5bd53176220f2fcc9a65ac4b1c655e153d6e22671296c7a2c59ae2f252c44a7242c4fc5c3b4b298daa78692a5e87a7123a48b8358c747ef30232cbc50d5c019c57d8c8e73ab6b1aac5128eb1d83a9eed0d0c96a87435039f27e02178fd367b12d89d62f85913cc4649398b318267535364743ccef894b0d3d86dbb96c45b70da047e646030543c7e9b23bad77669ed3db113f7)
(br 159
(pk 8 20 0x1f24999dda929a26fbca582d912150144a8b298e6ceb511fca822c0335b4dfec6266a2bc194fd22689a159a1541e39ef32a0cfb3f4b97c4d134e3349129ee2f097ca654da0ccd9a94fd25faa27a0a11a6a0d830bc9747ac57b85b42b1ea8881784fb82572aff9f741c675ddd38970822b4b05415dbbf02a913718166cc6db4bf9a98f8457f7887f5b393543d4bad02a260dc71283cb)
(pk 9 29 0x9a291707e9a027ce6d9b6a4f12095ba0d5e23faa17a3a5a177ec0260dc8cd6b21ea1e247e2cc2a456bc8e738680c13cb17318ffeec6b4c6df2d96dac48e2f4d430ca8f163bee9c63ad6c235b1c35f8cb1a5b34b72f4d6b4df5fb1def1265f582657ce3cdf35a56d3bce2f63913ad8ffcc7631fbfdd69731cd98c4505d6929b592753899becd5ee0a730191cb3cb0f445c2bf25d2a3c5e779b1c4e1ce6ae10b9794ffe06cd80bee3c1ff9848f153af75eb2c05f6ae710baa729e0c0405471526883b1b702e6963e53e55c0a174de4d44cd98c52156e5715c0d3c520b7628fc9f34e0213cda7cb76f8449b1709ad82e1209db9354fad3197c6b66835db0a82adcf2238133aed0f7988e24f93c4f9133e69efc58fc897bb4953d9aad2b96d6f4b02762bb2380d1311690f5074983708b322a4d58b842ea7668d665accbce222ec191d36e252dd62452f2c2826cbad2f29eb72d96f067ff7))))
(pk 9 26 0x5f3537336cdd57baec9a8bb5e128309947a7ac709ac87d178b4447506419dcb2ef737b354b5199c7beb2f889ef3a4797aca0dcce69c1522c371784adc9f41b5f9617a682e3b6f82d1be2f4f08f6c0ec766fc61adec063e88a098c549f5d93536cb015ba3d141431afb47d5198993985456224f9fbec0b718244db71bbaca3cd5d9f98ffde66be9ced22c76e3cb05e6bcef6dfeb23b0de8c5c4d47c135e79f1e991aeedac832a33ccde417cacbfc6e2fa5817b6d3e011bb2d04cfddcabc56f635c042d27d6d910cd3cd9f2bc2d31d3f681f69ea7cd7b1ed1e2a3d81a136bd61edae6712a8b3287a0cb8689446edd18a7132f3cd7c25225dd8d3f54ff0dc578ac237c61e83015b9cb160ed1d076a0bf99d64715f5798d57bd9572311f5e2de7a1bfc8cc9f81abcdaf1ef1d18bfeeb40dc5a4b9e53d79d3bacf6cb26bec22df5b))))))))
(br 166
(br 167
(br 115
(br 134
(pk 9 27 0x155fc2db5c5bbd2f71e8fee71fd1d04e875de4981ddfc135abb6f70de097bff94cc72d8fdfef2a9105fd1cea7b8f9ef0e9deaf032f7b8f426c73996b9ce77bc81ee2ddee79721fd04e9880d74bfc23af43f91bf8553dc62eb732a8c7e64974129212d6a8cc9051def29e924ce6961c665b3a0b4f7646b5188ad05d6d319076de5842a952f82ce75158a7b4d9c852dcce9483dc5325f4dbf9de2b75c3df114baa1e9ed3652f8a0bad5796c56241f3be8c0e73f335363721fc87e18d891ca185457ed846243e7fa6c13370cc0afc5c84a9d895bce64725d361197dfe729bd486e06a5072259dc1981ee646fec5bfd6ba57a313bc24e9e5ef7680758aeb15a8eb5cd8b2f9edef238fe475ad12f526bdce50740e5ee6b8757ba47a1dcf60f787b5e0ef45568c0fdefd6553910cbebf738bdc4cd743cf64751847578f639ac575e90c507d6c7f2b0b63eeb2f876af62d91a7b86d9d65f491de6bf12c9356af4e743c57192ee475694cfe73f680d45485da5efef7789a56cbebf24daf1d820efa7e2120f)
(br 120
(pk 8 26 0xd38b155ce7387d6d91ba185a1eaefccca954acabda3b41f57991cd4158239cc4259560f9e1899e07d51ceee1e9ae42799ff124d7e9a92ba41f822ab9facd2679892682f8e2f1a81cfd707ba0ed9703efc84f2c224cd739c4755daf88db33f5e3ae822b2b8ebb9f16f3aaed6bd4a07a3e8231bd00feb3b8f896d844595cb09c666daab158e7ed74333ef4a52fafd03b16d7c3ccf4a9da30b9d057aef0cfb92b8331bb4a42ab35d0f1e677410c6a8f9ccbd75f48773f4d6b41f07c0f8677ab50db4deabce4eeed00e2b4d46252d11da620c53529656a8ee0789)
(br 169
(pk 9 30 0x18bcf295d4e4ae6fd5691ce2ad89cb4a711dbad07ea3afde3b41ca58e574f762cc4edbb89fb53abbdaf3aad9e656557985a3b0667bf041f80e0678e9ee2938b4ac773908a6f7392be781df7c50f2138949c23e6e231503e798fa53df35bd2a9ce0a521f4f75287e9a9ef52b3d042ced7986f9e557388b1394bcac215f3dd6fc187aa32bb9e452e934f5c571c29f6b90aeed84f39e7094aeb54778fc9c4a4144635d1c3e85bdb11dc96252fe065e54e7aa498c421f52b9c414ef07b0f6966a3225af4f37e3b6c10ac16cf48c3b75ab150545851c4c9aebd13fa51af7e2be91ae6e0f0179e5b24c0f6bd0f69751c454ee0acbd73b1da53927d1daf1aed782d2bea0b3c82d2f4dca583d7731cee3e228fab675bdc5ecabde49896d4cbcd77313b40b6a82dcea58f15dd8ebddaf3c8c6d470855b2ec9d56c276854d91ddb391c47da507e1ea512a6207ba940f55916534467d56315352110cfddb6bc81e09fc3b6f28fe316a8efae67a4622c4e29ab15e32c717b627733c7abdcebb3e1e67b5c52859d714a2d2b254b14176d5eb05663a533cd7799deaaf235d1905a08c4775b11c1e388c2c981e10d9f11ec4857b843d28ee2f731c70feaf52fa89)
(br 176
(pk 9 28 0x3e3c456ea82eb9233c8fcea19af7119b53f532b546862b0e85bad059e398e76a770bde7b9dc314f2ea0f9c57a795ef0f151c4309df23071aa2a7f4da0bacf2ea0fcf7239ccdab3c71c8fde290ee292e8efbdc7e2ac8def7543c7a5504c523e2ac8c16ea53a589513413bdaf05baa963bd584ef7f689576b84237fb3cbdc7a2196289d56bc3f05f3046ef75a0aac172d07bc55fc151c8a76d3866ce6b6ca639ffaac733f1ccee5b3db55caa6e07bb857b84d070db75246c7391437c5f27570a1ee7227af6af08c13391b9490c0cdde0faf42c21b85e4cf89710dc32d1ce6a25b550f75b3d2a2195c971dc169f584aa2f7ea3ec72a84dce2d537554b39c9f259d4e70c511c7a3b41e3f8786eaa770ee16646f344098de08ee0982be5c9f2ae1dce6c51a53bb994d689abe54b09baefc373884d0f52cedad975eed2b1f8403d9f7a79522189)
(br 99
(br 218
(pk 8 20 0x46784ab3152cea935ee70e39d55c3bad07fae3851dde0781387abdc7cafd4e9198241254c5c23b9ebb86208f85db05391f84d930a573a7b8a54991df5eec72c6963c6618cd4471ed51350924cc6a3ea5d504deebf31ae384cb602d582878315f13bed4bd9685e9d2af77ab56a5f33dce9ee1d530f5770507a0f14a243a9ba354529892c39739cd367f1f96c4ed797d56f887a67989cc89c7557a9552655e179)
(pk 9 24 0x35fef3e4f79ef524bd52aaf4eac2794fc0fd516955c236c551693954aed4ccd8a52a96daf7e15c4e3eb159e162b007138e95dde294935fbabc8e108c748e5b295610b40387dd6778bdd612bf54d89662a594ac7588992317437fdf1854b2966af74d8e19b5884c0601c4613b36c4b07b2a778075b09c2c737f09cfc3f3fa5c794657b8c45b6f0af556a77b5320b03e53ef8c99e4b2a8ea09eedb5f040cbf0d52c51d4989c2d7c416eabdce1abcabde49b26f571ba945752c230b44b43daf4643d1d26d9896c4abaeac115890070ec973f2fc2b4a66bfa6cbfa59466231ae16732f25525af715d10fc3b6737f6f0969a9fd51d9fbe9b296e649f09af791ef454714676fbb82613bf2bd74d47f70a6a7e3b5a87a276bc56bb890475a709484ad9772911cec265f35d5a0f1484c5a07eab16b53bd5ad7aeed4cc1191f53983143d4f72f8c45dc86311f5a88ead39c3c1f258ac2b7929a2290bab))
(pk 9 28 0xe2a55118497731f897cd0508ccda59fc7094a1ee13b138419bb67f2a89a1e0a5bd4a4b1c536770332c748dfe209a6f1c528d243316b8771b9fd4b08d3605732f34124d3dd5c2b9d5125e9406603a6c45a9611b5ef8a90a664dfc332bbb6c71d73b8c2f2bb76db842b8e73bf529589cc9d0317843be78aecc505131bdee1d6bcb6ebaf49c265c201cb15724622c056be38ba2726cee58ac21d8ee7106285456b17095ef74f81b83d6d6dd52392e0a73a0ebbbada51f92603d2a71996d3e75f8426311f3af8b2b4adaf07e2f7df1935c9f254c41431ad1c8a9b68f96f0c43d0c7ac2bef2fb17543173f51d7acbe1303daf39d7ee15ec3caa06a0796f370477a534daf72f709a91f07e1e2ba22b5057aa23e23846b15fa07aa514f9d65f35d4555a99695dcc473f5c2a77ab1d7aa3a8252bab3dde0acc448229dc3a4e52956ae55877cd715ca510c4c6b8f4e5d0c7d770b03f21f570aaad5fe154d4e72979))))))
(br 164
(br 125
(pk 7 19 0x1dae6f233c640385af79ae1af8e32e136473153a0ffb5ca1d394ac76b95ec72967ac4cb997bdfe15053326524acb1d4b3983365dcd65c2842e9cff9067e01bfc7ec7b78bffbe59265d65975853df5c75d9c7f3996c4256f8bde16ade8324166b910e7d775d58f79d395650487f59ed7a4195690e9582e3ceb53)
(br 98
(br 197
(pk 7 16 0x5310e89caad11ecfd7056caed8c9d727b928354a995a5ce1bbb449d72f8994f472d6994a7ef2df6b9c48e7b52d84be60d4ca2daf8991cf5a76bacb89956f5c95a347f5904eb929fce172ab4ca53691ffce48a2e724d1962cb6674147de83d52dd74797ca57691)
(pk 9 29 0x1de0d4522539175063f40e92c5a6c65c6bb287edf01ef463ca2fef6ed1fa0a0715e257b3bc4b62d2a1ff9a481a9da7f7b1bc188994be6fa3f3c7b3b688f407eff9e1e9ef86da6f1299d7ac7328ec7f8f2ecac45bd8297fae06a0941bdb4a097c56b7855d0cca6737d1fe50ffd75b09506a606b5a04d2d0b4354914aa6f79d0df10c8ebf52c4d63be66297c96bae3c672aed0fe279e75e8cc0d4e8ca56da8b64445843bf778926968f46c2722696997361569e25fcd82a3f3dafc14e60999775d4b09c71bec58df569ccf6a49bd1ceb2f466eb4d8fe950939ccba3e0716133e734b48eeb19909ff9db679f30673569b936a619eef6da526628768cd2a82537bc5b6f1690f513e4a126f02f5a08febe7b1ce49a4a0b9f20bbdd75a32f994ccf6f907da32b3cdf73e2432b4b9d4a089be779ec1456ce824a19d27ae5ae7a6f1ce56253992211f35ba319cc7738fd3616a08ade66f803f68caebd69d7cf801d6f33cf8ccbe9b0b42a76d6fbc67bd3f91e3f077cd7569be32bf85795d10c5f5d94e9ef1ee3dd7194ea6c2d412f9d7ad3ae8f2b31d6201cf7da65c4629d722c6e16a6d3d1f9d0ffcddb1dfd6a2b675cad33bafd6f337e8ca6e5))
(br 197
(pk 8 25 0xf7fb60c3ba215d6995fe371c8dc5b0955b25fdc22b097da12d9d7a4412d18f20de65f4dee860bc44c835175a64e6b57bcb6151ba3e542666c728ca3d361551a9482310467fed7b0763cc94e71efdaff1ceb47f2b5b60a219f9fe0ecfc01c7f5a2eafcad36865bf87b5a51ea332854a6e54982c596de6ff111eddb0b1592a7e7c54a2647633f08cebe05a32ad33b5c0a8ca7a26456a2ad798359bc33fc4170f19749068c4a884464a924dbfd944884a63cad46524e7188314a51ba8dc293082fbf5ab7a96033947b97ac252dfc25a9d8bf1e11ad51b34e610d080c47a7aa32352d9cc76b122035247df925ae1ffb51eed9cdecf2ff814ed7f1327fd7)
(pk 8 28 0x3111d8b3f52d6211bed0dec19638ce5b49a320d90eed4be589d65eafeb3b54c93c24a0fc490724e6b7af42a739d6cf9e20cf6df2d7ad94b12c42f5c3e9be0575e8c9900a8ecf8fd7637293a0e7ad62152fa89db996bcdf19ce8ad8ef372877c976a8a0afd6f3b4eb852676926778fc2c13394a473bda497c160581c190f475813e8ced09f329875bf3d013f8b3bca119df1e2999c4477846bb4d8f11deb19d7d443d1d7655b02b7c75f499cf252a31ba4aec65b51fdbe530b536f3728f383132f29fcbf6fbd8760f7846e66c1837a3234a53f1ee963a2fc7ffe70d8b94b1131dbbb0b193520a72bfc8d7084ca611c93b63f049d4f4e51ec5aa5e380ed721))))
(br 108
(br 135
(pk 8 22 0x3de2fcaafef6451ca75a55ef45fe55732fcfc4a9cb559c3f1cd9d5c6751a30babdcf939af75708db0a8dbc22caec8db094afd7a55a3831a503dec7b3f3982a0e961560efc6e5249c77fb5e2b9fbaa1023cfb2565cb654cbaaccb346eb18320d9a8ad3222a0cfcf3729f3462db5ece5979bd8bbebcd7bd9321b94cba419076a8d4831ec7696b35fd6f175fe9b118753e7779bb647053f94dcca55773e4ee52e083dce8a352b65bc1e2b16c293ae623b9562bde9b5a94a1d3fa20e9fa896d93ea2d9442bdeb257188eeff44f11af73152fe0c4ee6bde9bc771594c534b1f47f4714a97620f9b96d6af8a6caf06210ed15bc625f15ba846d84a541be37a1fe8a3de63bbde317bfb)
(br 123
(pk 9 30 0x15c9beb8aafe759993af8ef63d9dc9e8525555f674b5109ddcc823baaaf5f642ff56d05373aeeb398551c4739b4a7298ef65fd58f642b32d288cfb559ce3b91dd60a729d8e5b149e8ad1289e5d2d68744fd5a9433a8d555828ba76d5bc2ac758a9bc56eb19c9dfead52e7ce6c5bcdb088b2b81af95379ce75ef678ad6289d2a1d3b91aa080d7ec4ef289956815cce7eb11a9fc6f561ceb44ef34115aaef41d5fbdef32fa0937f55efd816ac0a77a21dd9ca23ba9651bf42eb82a83bfc8d4adf7ab6baf644cff639659d7e2593ebd1cd7c7bcf158079bbfca4ce7394ce2728548eeb9d0ca76a874a62d3ecf6ab33c10e876545327315ebbb234de4f9ceb1472d5339944eeb9d75614fb296371304d09f78e39a462bc62328eaf608bf03af73ace7562d6a9c5ee88ae42370b6b7b614a05417991d948436c479bc07f563d13aac46fd6515f75c2673c56511b9d3accfeba8a9625b1cbe571d6715c15d6312ac4e8e3bb943dfbc42747a1cd045537bb67bfaf6fe1)
(br 151
(pk 8 24 0x2daa959ca1fe6576b2cf02e996a644c52de7e158c5a997b68564c9ccf6c2fb39cf37b1a8b7ad9cac8daf55ac9ec352eed42b9387fde15d2d09bf8c47ef7a9658d58fa9b5a91c8d293d91564770603e775f39bb6bb2bac876a48e2fffd68e507acaad1ddef2b60ce6255062ea15dab7ca08ec965ae33be7935d230e71dd3d5aa4966547eaafe761fa6cfe96a34568982d6acd52c2ae7d8e0d5367121ee55bc3d0fd5e56a6d6f419ce3bbfd1cf784bb27399477418fc1aad6c472bb60d56aa50b63f42a47f09948ee70cd83ce8be5756a322bbd8ac2be2e0cb17f9dc1f5a938a71c728515ce85775835b0ee0feb)
(pk 9 32 0x795f60b4ceb24ba6cad821f9d5b6165d2abf63959ce737bcea2b388fa9b646aa96a491c6e753f0dc4cbe3ba8d6acf833d96de57fb3ec57bd7e14ec55f9caa3264e70ee275f25cb146d83bd6ade2ea964511994ad0a2bcd2da96ace64cbe6225c3bab0d49bd5a56398ee743b95e6c655bd5a8395d2ac705b5327b68ea8e081567c1c77013ccf73a48ead28ac64d71596a4eb61321899c36e08ac0d7a9ce88c5c13167562b3cad650dc537e53078e5271fe2a4f42ad9ff8fdb2d49b573df79ac4777b3aac59a3ba6c75fea30eee512e7c7cfecbbe1a876ee3db6b4a2145775c707e963958f24fb066a43a844e7e07ec48e6721196b6a32314939c798e82d62423ffb5258a98f67d0edc467a30dc77cf2d43b577d89e6e0fac3d831ad5a93d3bf692670556c56cfeb5512da5bb0ae3e671dce513aac388f8dc0f33ebf63bfcff7288ebdded63d60dd9e3ac7eb4b56a9515af8eb651d7543ceb729d64e25ddf646418f42baa46697c20b41dcbf831493ef7a7aa276297f7db08b1510850ef04b1e11cffcfb21ee6423ba0bdf8e7453542b0f9ce489c59835755a8d4c7e7b7f))))
(br 178
(br 140
(pk 8 19 0x9c7c74f797e0fab44ae51833df193bc12f99672aaf8be4e215100f0f094be1f3955e4743fe3da7789042bef138323dd52128f68e6145633bbc272ba0aa9d2fc78cfa6cbe13394854c5235444584e389bc7099ca1f38832778a65549f0924dae0071296d0f1f41e79567291d36396a8076949eac48e838292dd28c47ce4e22baaf52a8648493eb8715ee13694ef4197b88c7df12ab396b7e7c4482572d2baaf7d84ea1f3957b864736f19e5ac721eb)
(br 124
(pk 8 20 0x27099eb0859dbe8211b275d58733b1e3fa985b3f64dc45553ef08c3f09ceb915d551fde5b33ef92baad664e6559147af75d9091cc7117f3acae55f98e9f8a872a95dbe48a7f37c0b1e39473adef5314dcc827e0aab8fe8fabed9545647b4ac72d7de559faeebb153abdb57b95cfe264f7b7dec15bdaad9191fe6451d051cb62956e66be0803af91fef2ed7b8eba94d08df5ba255b4a42eb7c95c5953db00e3f39ad)
(br 180
(pk 8 22 0xe670991cab7f0e9fc9c7b33ee521e67fcc511ddb44dd7589c57ef8b9f41c01d263dafccc5d973bd8cc13bdc0c507c0748ccab9e9ec6247609eadbd40c543e323d8dc628c91d7b90feae7f6100748c653a98cc07051d29ab6482fd59dafdccb5e2b2ab94a2fe51f3249497f6f2fb3fb47467c28bf7beb956441e7323daac8e27ea52313b4edab37e49cc912aefd5ba508d64d907c52ef73ec13c919ec2c1305aaf5a91cebf11b9fd7baa83e0f3e3b08c57e48c4bfb)
(br 114
(pk 4 8 0x12fbdccaad0f35d9eeafb)
(br 196
(pk 8 26 0x620c549c46e1def11977501c4b1cb2eb1ffa91642271dad7193270966e72ca88f9523f43559094ce6413f32f63bd08b5769848a6227bf680ea59c76cf6b10aacaac8ec6a83fc58e42ae2c46e25197753ae1e248426a3f66f8884b8f310bb192b8620f0c59f097da1d997018a5db8e3a839ef76875caef1cabe7beac63f5fd8a50862c7117699f55beef4316b8e55375aa1ee0cc26f84dcef9fc4e5733e32eaa779da4b6789149f954e9546344be3afe23f76a89de32ed73dfd406d29da728fc4afb29531425671c137542191ae81dcefa4635dd67f20fb5d7478ac6baf655af049d1554863d0ddab612fc4823b6482ef0e55898c3cbe55ea93)
(pk 9 33 0x1cc8fa488b19ac5363cc508b5285fc83561ddee91985f7fad116ec0fd5b65db099f0de078c474af192573c92d70ed24b1223f6799f2155e3514b99c99445b48eb20f924ad5d8322b79450c7d063c660c540e2752061df5156063c4e22764ede7b08e76cfbed62495ee26193aa879daf71994b45b4c276c6335d9ec7ca6ea8301c3885301d489e4832b1d288e5267d6a01ca6b143d2d07c4eaf046ada6562b3cbe677d544b4a95ca6843fa2aae08c4be12e795ae52da929a6c155e267c5592b04df052da9b10186f14dee25a480e413cb60a66294c8e22c062dabddcf99f578a6c37ec229b7876ae112748ccbb8c71a85be64cfa6cd73a58d519f1306f148995ca68411aaf891a2da13492989c1491af72be4d9c4619712c7f09696a07013c413e1e035276ad5038dc62035b34a65c81dae76d0fc524e3114b5c4b6cbc6476d570a5af7629aace2384fa8a3552633ec25577be37a63504ce29b1d819778be2b1568ac4e343732fb5e87431830556a8af60b3d496461c98313b5515a6d62fb64ef7119ec7e09a112c7))))))
(br 101
(br 161
(pk 8 27 0x1644dfc7f5766962624713d4246a122656f79ac462adff7585a75886ad1d9ba6c837210de6eb3f2f739c99cc9d75af3a321ec8daf0b46ead6a657bb943b6ffab48e7110c623b5bd7ed859307736099e522ff7b9379a3fab8b62d2fec4b5728fcf296c91d1887cc54588f139aee127be450aa8c8e371f95cb6d788a57eb41f97b5695e8d06b324b9627d4f48eea822fbf8831f425ee5b41ba91799e6576f9623faf764e8dd4f2d857e48c85c92d7388487d8964c273bcc0f55388490c226fa2905d7388ede58f3a196dca06af31757bb348a4b95d46470a96daf08f63d6f6568b475ed51e7f4137c8e13362313e743226f95d6a3739de672e19241bae730efeb573f9e6399fa6f4da7a2bcaedf0ff06b327b175ca3c2d235c7)
(br 179
(pk 7 20 0x1d8ba4f9aff91cbe51fdb3c88a7439c735cac243afe6f8abdebbeb555159cd069b099efae3da8c8ab2b59728675fb4f9ad1c9fd0873b156474b62b569fffc27fad3dcce7f1dbaf7e04bd8f62b041ececdf75dfc7f153e6c4b1ad20a947391ffc38deeff5bc06eba0ac66c76b9c76126711f26437e230e64273f2ad7bdda39295ec7b4f99d057e833f)
(br 98
(pk 9 32 0x249b3db85d0d76b17ae117b4ebfceb898b17aee445ad2f9ef75dca0b4e6ad3f37c66b8bdeea5f56ac5eb3b57e3a5fa2c19f238b7cbe2277ad8f6838325aad849deada30861db3e7239bf518765b4263fb940f1be72a46f818cfd69625376230621890ca5ed043edc713276ede76b93397c2a5b0fcf37b2299415e13958bd61fd6877bb5ee3c52447112fd7130e5ca397b118be4f91ffc3bded5b0472b7c76d887d8f062fc46cf96a6741c1f5b3bc836f957f68775a5284d180ebdc847f22a90f5e533e95217508d62b9cc5b532ef27cce3532f71e1ee3c543ff32f847f6c317262cfded62f59be76c2aea1e8b163d09fd1c76cfef66f915944276fbce8f7043d99f3f3908d0727c26264be67478545a1edc83d6da5efc2675f8e4c4ed37831c252f68e96bd6d7254f36fbad6c21cd10cce3f5ee1693effad13674b6f33f936df410b55a75c78ca8f23faef61d08fb5ca79bae7f37dd0dcfa0e2977848ef0b6b431ed492968f61)
(pk 8 21 0x4162fe5248d4ce733f2d87d31c3a7e37f9148335bccecdfdf8320f990c476d41f4ecebdbd72f976eb9596a39ed5d88c4c87d2c47616a4da97c54ed209d3cc77ad03cf4eb7997d653e1dbb6b51ed956285a730f56416bba08e8f7da339bc7906b25b114eb7cb214d91f86e8a3bf1fade6a31cadf31ca60c3b1deb8763bfcdec73833ed148fd46ed066b4371ca7e396b40ce8ced5fbd88a1d4fe3875be7ff094bf27f966b5db2fe0c46d7))))
(br 192
(br 73
(br 134
(pk 7 19 0x12a2579873314524c7c5157b8f8ef5f11505be5ee52d5e0ec2d3f308760c89e45130f762bddfe233b472a95e411b93b4453f257cc35154e9edd675daaed9455eb37c1e2139a0d4c3aeb8f)
(br 125
(pk 7 21 0xaa739de39e4aee828cb5e7f059e424ce4249830bfd64273254851473bdc1f0c8482c7182793a0b4e7cc88a428373272ad8e67e3aef7093fbae831fd591e4f51506b25b5eaee3f3fb5ef653)
(pk 9 28 0x4f8468bacce7988a435109213d7a76b1c6f7e5287605a7e37fc66ce396c576394e97e931ae1908ceda7c0fe69cccd6baecdfe64314976d65a51294aeb93e118d7677b7f89f72038161f49129b69fe01d9cff6a0ef588bb4eda28feb40cbc908310f81e3bda5f9aebde8bccbe792540f1299477ac01eaf2fd0803b38039fbd92e47492f9da435bcef0fbfd3603529d69f109db048801cfc86b44972899db3943e9b58bccd8537da2223026f3729f7c748425cf4435a22bddc82344e52f8e9e4cefe335d75bc2a82a2ffeda072d8fcb50fcef59d71fd681f76d1488c2768ebf9d70d4b575a487dd7078844e8ccf356bf7d3d699646733ad14edbd87a32bf91622bb672a982c27f7b7f92e1f5bc45f98bee65dc4688e675bf54b2738e84cc772c788216c9f3bbdfb6d288203e68762482934dac4ed83054246e3cc1f997bb4b5a3b6fbe847b3b6b485fc3391064933c84ac4673947c1132884c83d6eb9ecb6113ff9807aa1c8efb6118375c8472277e3efff84af680c48e51dadef9453ae4472d19bfcbe395fdfbead3fab)))
(br 80
(br 134
(pk 6 17 0x529556a3e3cd4a167c4c4bfed3ac1674bfd786306b209df8fc532835b687895627588d362b3f87a6224832dbc97e1308ddb0553)
(br 125
(pk 7 15 0xe5b5eb059e475b3aa87fafed16c9b45759d19c0b4e622cebfed371ec48f6678319d7a7b2984baf65caeb3aec9ef854ca12531102fae0fa4acdab993b5ecb22dc73acbfed6bd7a4f848ac2d591bbfc2567ab)
(br 195
(pk 6 12 0xca4508b733d829567e1162a1d83288ce759a0b7681e4594f622c448a3d8e8b4168ab5e51533e60f612d474e7d72ad6d84ddb052cdd82d3fad)
(pk 9 32 0xab156b6e2733f16b5646be53d9b08c3b830b4756d94d0705b9937de6ed4b49723994e6832192308d1413d29fe399fd69dbb20797e769d87ca9903ce57efb995df1d56bfcdf09dee096f71b8e8fc3f729bed2d888e3f0a76bacdfbb07dda6727f1c1d87122daaac2332d563f5bcc10cfcce30a0fb4d85bed2bd8769887d9a76e65fbebbe9eab5fe0aa33492feed7a374d9bed2b1c7e0ce8c513f41d56584e7568ebca77a4af43b43dc7beb9f9d7831cadf0fd7c1e8dc57befaac22c6622e394d9d578339280cfc617f81e655ea0e22b239524dfe22b59c6715e6eb103d232fc75d759528eb7c4fc3f2bc3d1164ca6b15975d3e03b0cc8ab13f5692e47795659a5f732730529aac37ff670f63ef2acbfd3e2214d9f1ca5d295a588fdd77f467697b64733f0b109e0caf4a513055649f07ef28ac2a0ae5672cd695b4656d12c488f6df1ca3d13e729d1ca17760c37e670f4a60b19ef4483e11673bd2425564558aaabf1dbb68337c4603822f6fac41f59d588e5e65fbe76d4cf7de622a0ca62ba320eb53d3ac8aad06556ff131e5c776ce509b7ceddd8231d9b3b63291563d672bd9db1d9f26e148b))))
(pk 8 20 0x155ca2527c744b0eb97b6cab15d68296946e755dace2d9cde5af1cb5a3947295f441675d1e76c81d9facf22b516bc137f254fe7e464febdeb6ac1f33aa96ce63f3f8b4ad5ee3cbfc1905d65b4a83505638ed93b6733afae7682d6c728642d09f1f12d91d7679bc7333dbc674175ebc72b9c5b39bc816f6a6c5f6d169cce9f87fed5df41c4456eb5ac1876733fa3c67ebd5939548318bbc5b73a8d457b81e2528947d63a3e01f47f10e94a160eb5e5b7c4a6f22dfb)))
(pk 9 27 0x338ad36f2829efbed56aaa341a9aec7e7b7bcb62ecae56d88e82f4aabcb134b8e3f08d3dd57a5a9f2c46f04746779a50307772a8cff1307e0ddbbdc21b8cd8e99ddb0def927c43388284cae3e9ccb9d767bea3bf2c784ff471cdc215855138bde8313bb69ea6d4fac3de695ce603389caff588ebd6778f9d7462bbfc153648c0675cf769562e712d4a33ad5cc82fae339f6a6f22b7a194a3b3bdef512998eb20ff9914f65756a8dc247297ae488aaa328faf58e55f996d57ba96a3d3ad479907dd5ce3f8502d64e912b556572b65a5b5919ed4420f2ad3e39ccb5439b39ce0b41512d9ae744fa983f2a338ce433938afc56c996dfe1324d8e7382fae2092aabad2ab2a28798955454a43d47a819ac9943ae70996dd4a5792fceb18b91dc0657569c669b6390af73f8a58f1d7d61eb2478c4b62b7914b3dc05f58ac1aa896ed4ab2a43c1e75b28a77bf6794f27bdf7d6576bc3a0a773289d6293667ebac8143f042f782f2bdeaa754ca2560ea956dca07fad7ef355e76e8af4fe5ead83f54317394a39d559cae2b19caa1ab16e86d7927d719e547f53a35f)))))))
(br 177
(br 135
(br 146
(pk 9 33 0x18ff806ee140a7453459d65faa35d968a01b763bde82cf1b507388ad964998ba191aaabb217faee0a491caa4e8767d8da5f32ada0e1d85d327d9242d165973151f76a6ba6d888ea253287ce87542805cd7a75d163ea6f04cf5fbc5d5198059f990ea985aa28e82f5a8cf3452cf2288ca8aaa4d2fdaf52a1e82a19ac87c6eb7018f0292ab61202f8899478fab282c77bcb34594d3465855cd4b7f2d4fe922b41dd54f3ed8f45a3c72d267c235bd502ad8b6653a35d8e3e05421dc10102b497eb69a15be5d61f2d8b674bd83883a6c3c26e98f0ec14528c8d106d2f732ad9d9dc517462df587c6e82474907f48be1924cdeb7570bb8acd7bf69749a5a58ff0473c731fe5ecd22169aa12475da8c476719d9e4d5729ee628d9ecf96690fb5c73848d0c04851e3ae7c1f3bf58e54667923e74bd816c977d64af8e63a3e97d7)
(br 118
(pk 8 27 0xd73d99f012b8eecb1a19a67ecde210dd5fe3b2dbac6878cfc663d4f736d212d4ae759e5ae3a75c6296302423ef260bcb16cdb47b7e5536905d76414ca4c43dbf268ac1df3789b6adcef63a3126328a6fcc456c99b6adcdcb2051d72c956d0949a05f53c9de930f0eb316bbe4fe2dd165715baaee3ba1eb7059e50479c7f10e81db96d46b9d521dfc87f6e5b852df4c8ee5bab8a5ed9c373d8f78dd6f899c7bb23688acd41b188c7285a598d43d51b18fd8e82ff7d9ec6d2dd9d4babc1dbae8c9a12a88507a7564f6c735)
(br 174
(pk 7 24 0x1d67fb0a8cd9622d762e96ae677a89097f1e18d1641ab8fe0402143bb7154860cf180fa11e354ce03398c445845df98c0b2c4c8f7dae657585df1fd3cf9d2a9e525a404852acb11665759dc3f3ca866a3af4d2c1f1cfaec885ec672101bed6e83afcb70a33d2d9652dec774d4aee5)
(br 97
(pk 9 26 0x3d6315504fb68ac7c76fb2bac9ca33b195e5457920e87e5a162dccf2d4951a6a729af459355fbd945b28f74b096d19748a6531b9a0d6e65e947365b5cb788d466fb13f4b07c0c3a76a4116fe1d0719e7a2994e53b0e911582c540b951af44eb8572c036933ecb35d4b5b80a9eb322e97c567f4afd8754b1d8507d8f64ff1dfc80b6af60e515cf213dba895645603d63e86baf4ec74fe7e1dd6f7bcec6d75013da187a8c57fa3df3d96a2c7d3f82f116fcf3f94be65495eb828523e1e9d213d9568e34b876c74d47eebadcebe3128884587f556e833dac9cc043bfb33df78c843feba90463b961d9d78cee64d8e9a816a5fc63258761d9d33c73b5c6822b4a888f99442f60ff58768b0e50369436cc664d3c954c546a4d843b10d06269fadc315f650c311d5167b297f0e87cfbb50b63866593d8e909468c3b658abecb702a5877188852ca6a7f51b4cadcf7bdf6793e75e90c4ec929e6718b4a339dc056e5f635fa0b1c4327d5c313ac856ec71f8ea769bc153be34a98c0bec7cfb65050a47d9d445a8fc188a967b399b46f)
(pk 7 30 0x4cf5c9323b34847ec7295908cdf128c7c56823b5120e33485195de23b37a85767699ee51bb13dc7d3e18d517e84ce02b20ec462863e9acb443d0995046267d1aa98cbf432d59838a58c8f737b0f7a4043efb590eaee11a0dcf8ff3cef07fa875942c23a4c87955ed4d2c6b87c235ba96f893ecb695d41fa371)))))
(br 151
(br 146
(pk 8 24 0xa717373f437f3daca6f495165b15bb469429eac9d34a4c97a230e85448e7d60460cf3cceab4f48ecb027f956e602a42b8fa11e799f962648ee4e6474710d4b6eb5162b2bbb467b952024f456452ba597132fbe3fecb8fe772e81d57cf2a84856cf962b8a9966955f4857ff26470f96ac0a4599e0d56474eff21322f8e809aeab115191ca5fc7f5758aeb32fb5f3ef19c14fe70f698e52be6791675e93697b8560257cf1b4d854acb2eec5f8269e6971dd557af5c3dacf2d7497c18897599d26c9562a3859c7d1e593b4b)
(br 118
(pk 8 30 0x32cc77f7b8358a36e58e8463c44c8fcbd33c36fbdeca6035da6f6997459976a05a6d994b27972f3426de595656da1822dd92eb273cd3d9944cbef9dbd455f78abda451fe7bffe422c3ccfed2b19f54564ac3fac05a97962a3f8fe564af5be4f7d522ce10a2699dc2cb08d24cf21962a5628fcf63dd53ae8dae3b7ac14dff6b1fde14cf0909f354d71ae56153affeac3af93b8e21523bad5794ae15733c793858d6acef2af34b5973dab9cfda3b4c557af5a66bb3c4d0cc77a84d2e96da66b8ea4c5f80fb437ade368c4a5331445b2ca5b2e22ab8edbf1fd5d538555097a3f0b00662ed5b6d31a1b3c846bd555fd65e97ef6aa55eb2df6258f097f9a3e5e2871c6598aad19c255a3ff254164d3be3)
(pk 9 25 0x15caaf7e333ac99ebe6bb490725885cc7306671d296f5188cd202c6838ae2a0b2d16fc663bf499f10587e964b4ff49b372c96b3c736972d4bc72964b6a88b6f32dccab65296166cbd182b4aa42b13dffcb638568a7587f1aa8066d7696a22c2bf182bb56784cb2231e38da63aa593b2a16a6d450f53d338e888facdb053b8d2cab1cfc02eb5df114f4ceb3561dda5591f85692b36f76862b55f108af1844da0fb5c5fab34b3d07c3ab26d0d45b19bc43789dc2c3b6d9ef9077b968756f527685d4b47d54f672d2c22c92f7c04e5769947dc704243aab21dcb394d71237b0176b9816694cecf59158866b8f81bf99ec62182c75da0165cf4d7693dab82ab10f13bec25720f46ab711f489eeda2de83710186423365c960463e3b82c17acc6d230886d2e4ccf699263c7109a522d59fd48743c5d6de021742cce5299f3da68036f1c446696c4cf8291649692975769433acc70bcb1fea34ae3295faaa9e15b38e8352a9f87fda2be580cf198e8cee1f852efc1fc82a63115fdff077c8086d7ff50500f4a0100ddf22c032c59fc714a7ee62c81b1bb47e593699f3d86dd252d2c6f5b)))
(br 159
(pk 9 30 0x9493f22bf59359a756b8f9ed2b01febd612e7c297af69d0ef524ce35c94fb4aaac565f0eeef8553d669160cd2c6ae14b6345eda2c9e87c293bb52aab757324583697430a95c270a76ddc9bc2719d6c6ff1d8557c27824d09e8b2e98cc633859bd6657a973b416f9097afde20ca7b51e4d0ff184a44e60a5f1e82a09c677015ab34a8bd4762566b9f4a8299d24a5f62d2dc218952d84f4927c52d5d13e415c6b329bc9aa2cd247fcc181548963b71dea55ef62d4509356935d6f55a96737dbde5f25dd6093b6513d16935695a43d0cd8b10de82d52573b784a510dba0ce86960934cad34958a3689c29cec9071df06eb6328b3bd18a42a264565951a582be502afdfef7a0e934ab849641f153a27a1784fb34b442327c3ed73ac0d7cae67685443697bc2aa90ab49368a29095d64e6fb368eda2436e0f)
(br 123
(pk 9 22 0x74dd447fcb0a8ec00c7b9d1b91c8a224e1d72bec13913b8728abd8be39a5a2b7f3e8a2e51d76ac8084f4f319dc6e45158b43ac6018b5a5a59bc01338de9a8dfac1327dfa2515247768275feb0134d91107e5ac8087c0245954b2ea784b075fe54792183116dc04dc186a9672c05c662adeff86e444563c712a6f5641874058c156e6e155f0a2ff7a772f58e3b7fa9e73174e42bf67d94bf9ce950a8992597f2bd808eadca2bec707c89cd562d3187d8eab4defb0b4ac953993e40e2af88baa2cd214a245379ce2b590782eb95ab4bd617fab187a75ca94af443e96ce41db89a167fd9413182a0de452a093564158f48d3c6771cd06ab9a945814bececa693ae34d5ec020f27cd16f063b597950437cd0a80a57e331e906f175cd2a39e7906714b48f7735b8acbd5939455fc63373e8bd4f5fdec950a83c155bc8a7b0de024f82ccef7b4b3c6e83eb57)
(br 119
(pk 7 17 0x1daa59ffb6add42ad72ad7cabb7008b44575af50544b602cf88a35fb6a86f6a5b88a77813b86eed01cf0dc4f350940f7cf1de8c151d7db4b2f88b456e01139b9d6020f17d08866a1dc0fb22dc1e7f76a6b46e668d6467c557a27768042c9f2efaa962b693808eece1ae95e647c0ca9f54d2a15b0b9aeb694bea5a0e1f39c5285bda87a888a74ce0b2aa8c94056fef)
(br 179
(pk 7 23 0x2ffbc150fa45bf82adb3d8389b4551939a6f26a2a551eef93d9cdfed29c80b1dc3ef055fc15679dcbe15e756c2943dd03a8d9e0137413c0137cd31a8b675d64e14a5786e22d04f75958bd4deed2bcfb5f4ab3c2769e68bd153e8579fc964ae2d46eb739f22b2947f3b050ac742a7f3d8dacf2aa94af0ace1aaff0f556a3b78d739faccd75b989)
(pk 9 25 0x8afb277cfe4d04efb698fa6d9e424271d3ec4e9b7da22bede5277c9b4663fd36c7db5a544178a8cd55a63d0a53abe1d337b4434d58e1e80cac0ce8dd62afd89c0cd557ba5c21e8f7d5b577758cbf687408268ca39aa327f6380ce32a1cea99513ec48c5c24fa6a72219f6cf8ef5dc088ef93bef31487b4cf1759dc4566873cd1251694e4a7ed4602f670d59d621a2bfc954b829b9d668667d8e738779e83f0f090dc9c49bc8ac02c74efaa862ab7b06e3f4b0487735d9a4d1ce4e3e1e8ee99ef23dcaf23552d3797ce52a6d06860421897277b52831453884dd84dce54b0e7cd529ef6b84f54953680c4986e43ab09c2db7edea41c05e2d57fd8eed30f8d28929462717687dae4f9da7410c48dc089fea22804ee2d115da13c2012a895b9ccc5936fec5b3b8045a3df3a9a14a2412068c3a35df6249f334e6042a1b4ee2b7fcf)))))))
(br 187
(br 115
(br 146
(pk 8 21 0x87a393e42a590fad3dd12b7ac1ecf7053eb45da9f213dbcc56bbbb58ee74d6a2aceebd27cda0ad3ed70aee56cad3710a97fafc28a9e982d475a9483e6ea58da1cb9d5c3694c5436b7c8455a7eb415757b2964994b5211bed8efc677b542888c7d7effa3036a6b71b4aaae569b97ec8ce97fc21b6543a2d15cee39d9f1575b4b146fcb6277587d190abe2bd08d4bfb1fdef4813bf7089)
(br 121
(pk 7 19 0x4ab1fbaf58af2f8ac9a259fce65e40bed6d1e3d8fd562d17c2ded0e777aee57a33ec035b9fa6abbb2c8473570f896a375aacdc25aace673a54f30b5fdf6ed5192eeb26416905d6d26eed1deb43f53)
(br 96
(pk 8 22 0x8672269b88b24c9f0a90c7a41f65c569be4c1ed3157a2acdd5cbd53159f0820402b6455e8f7e21b8e9cc9c219e59375aaf08ca5551202c0b9d7b8262775a8a091cd35b091ba152c1fa9684a6570b46d18e3812f7d6daddd64708c3702295be01727f23c54310ac64274ab9c6f9b41f4fc6d0123e463b82acd577b006f4cd299d39c6d5eead046e5f155e470fc2366988f601373ebac25c2d3d81511e74ab629b5e2b95b36c1186608e549aad211ff4aeb52c48b6553c9ce2b1216a96a5ed34d7a5eada89fc430f2f7f1991c3f4f45a0f5e6eb01a32aa62139b409a7c8664610cda31f8907bdc2b9b48aff5eb4a4237e88e92e5331c5aa582d2daf54b1b44eeb7c4fc6f2ac03b34765701ad2aa9401deaf7372aa894ae71f)
(pk 8 34 0x123f1af0ca0957e5af798aef54b1255eb04cde095b06a5845dd355bb4aa33fa20fc1c95152c5ae14626ab9c475ba967b2c21539c3e52d6dfeef2aaf93e510f9cfa45715c48587e5189368778905c3d4a7f9386f1e04d515b4a8909487d4c730fbf872a30fedc054aab298b4f20184e5b606ed8b4b7cd417f8052e0767eb6d9a8206a599fd85961bab8ae231544ba187a722b2badc4516a98293f4525caf2a47046cd3b8027e3bddc02458f31ddfc06ff669491c5b89532b8dd08ae53151ccaaa60b1993f92e15fdaa2d239ada96470ee57119fe7613c78f7c066e691dbe60fd8b612bb88b08c048e82df3a1fce56efb2b8be2d11cdc16b99d1f5d6abad))))
(br 108
(br 135
(pk 7 24 0x1cc6be883d35a64b703f231cec50ae0a6f10f5c8e03ec8bf07bd96e1dfb01ef66e03ed463f501ebe53228ba0b3692a7f075fdd5a682b15a51d9cf7a7e7517704f66e5d83c3fb729baeb15652e03fad7b9fd968246ab222cbeff753db56ea7bdf1581e1f85bacce1575d6a36ad9d72d8546eeb7557)
(pk 9 32 0x3e374d5652d38a9667c9729626d3e0bec2ab6c76ff23994e75a1fcac7f37b229db9d196ac432a288750bfbed563eac5a78e0f6d412c3a0f535f1550dd8a683d6298d87f52d8eff40eb156225af554a5532f8fabdd56bb72807e39dcd2bfdc2f35faf710ca558a08544b5721e4e1b9b4823b8ecaeb156e1b39cbd673f074e558b26457f1992fa6f698faab0d87548275a2d31cad1b47fd68225aaa0e5fa33d956f88e55dde83eab4ddd0c761f55e0d43793e4b3347d67798caf31b39cf31563876ae39cee12d2aa2bbb9f1161d1511d9f4643d1f4ceaa73976150ea299f591f28bd8f6bb1db94ea360ad58fe77568b45695f3416bfbcc563b9cabe58a669bcde3949c3b9edf63bd618a98f3d78eec76957e0d537a557aaa4a96f9ad794d563b97e8ac8b39a3b95d8eff2d4dcabd4cbe4abf8351fff64c81df7382ae511484431f3a31c5a31e978de99f22a07464ac4e3997e6e3bf583e3cb62d92d7c87ac8ce75dd54e2651f96ceb34fbe32938da5714b5621b5228a67cbf8fcad7652cf916cea13ef9147615ddaad2e1d1fb942f93c78e712eb427478e8f8b7d6098a54ce2a5915658e3b9ff7652cda0f15c2b07aec7f47d7))
(br 164
(pk 9 29 0x74fc444d29955ccaa4524bb113efadb17525daeb99f39e59f356fe2acfde47f2968c8e0de362ddbbac67ad19cb764ad0d77f3a02332c71f86c9775f9884047600b3912ee4803aab7c2ba26be8c2bab1956c7d16facbe528f23652cfcdcff25a4239b91faadfc735aeb0125c76533b954a3f90da170a087a08684fd4cd73ef8a6c9d7ab14cec7f3b806a588c8e3fdfca6b45953b10feec53116523bdb835ffeecedfcb35563e8039f93504773f91d6ec702297f8756e3f1dd56fe9bd765b01159743f55aed4a411da6f33ea5b1d465da97447e5ddbbacb6aa75dae472962becb7c009d7cdd8acb61b3b7347e56f5aacdc48ce108ede42191d96b71d8faceab393733e5ea4c7f1bdd60b02f1c0bf8c7845d63f15be562525b1fcd33f52cfbeb1eb9654c5bab0fc08ddda4e14b7c37ef5fd8e3b8252e9bd9a129ced34925e5aeb1f937a94e6726bfcdda1b1d96deced0bebb027b23bb4b7f8a1f1e5291e161d67c2524cdaa3d9fc6e5fab2d8adab09491b019b3ea62b5c8a74554b67b5d8dc45d1804ee2d)
(br 87
(br 178
(pk 6 21 0x4255bac446eed33eeb8f87d1e4e7f1354a54cdb70dce95a36b28e581c3664c1e5b67086aa4c722686c7ccfd4729a5e121c71fcd2f0a08641d4f8589f75d90dd4a08cebaa0bfb)
(br 156
(pk 5 20 0x1cb7c6ef3a21f05ac89906a1bc7d174ca4d7986d629be2b75dd71e5311)
(pk 9 28 0x6cd3272b4ee559b42b16905d6ad79896271b57bf606604d9dc8ac5d3889c0f1994f485fe96acb4dd6ebc78e2b66f8d283d5c569dcff535896c6f34a06fec3a2d5199f33aadd7534b85b275187d7ef31bd9a21827eb27334afe22c6e55ad64c53fb10ab41e3ef9b442975ee0adaf3f168e485a58f07e27d2815229e7f2dfc95611653f2e44318a7ca35054ba1759f694157147a5a2139ad1571e2d1dc0799f512da5c568ee2a44463b4cea22d26aa88b5181eab158311694c7809083ba176beceaaa0276b401df697194e53701eae00e576f8df0b4fc1695ca64e1119322e5f6ed7c8dc561695d6c2b768575a371bb71f6729be6e22abc1993ee12b63dfe2708c7775c05a50dd09464236a995a12d4cba5129b88a6973e55a0b132fe1bab5491eea2d3ae7cbf9c4e51b8a7a1ad0d92e558b45b13b3e69aaa4c2dd5eb0f293fb16dd7e62f7169be5b25c4688ce5b0b4853e0ddaf677d83c4287bb449d1338dfa8313a6512d9046608cc5a162986731078de8cad0b40b49e94ad1d8ce0f1dffdc9fe33ad8cfaf21f7a0de946ffd8b64a778b75467eb9e44f85946c9cb4ebf31fe3c2b9dc72f5ca6f9270da10de554b62dc7cb)))
(br 153
(pk 7 30 0x1ca1f33a993e52846cb5ee19f723bafe6f39d7a4f83282123ee948c9f87dcb4ccc5064a425547d5eafd047ff6c9be252872a272a9a0ebc14d9f73cc8e533e2a238563edcf9453ecdca245bb595587e031dd96bdd763779aac6c04f65b)
(br 80
(pk 8 31 0x2d5fcb52ee8bbf2ecac07bdf2574a113af325a777686cb7ad089fef71fda522998ae11d1fdbf4b0ee4e2f77feb8df75570489c0feb2967e3b4dfb71fe961eac9a5fb2deacfbbd0324bdf9d64e5faddd759495692308e8c12a59fa98d2dd8eebf01fd7111394b369a5532b8fffc0674ac75f84ea59ed7e21def6255ac915466fab4f63f2bac5f2bd5f9b83703c8acafdfe2ec89be6d5513badd728d767e51e6874feaa11b3406eb13f626f91df2c5143f51db805461fabc02450b32dd703c4f7b95a67a5809b34b13a98dac91ce62e8867792eb75182c0392cb3c876aa897b5a3392c9f0f81b3f5b0b6df370ffb4eb37c1e1fa996fe65f93b940f88c431de7e7914effec5bdfaf4729b96ded48aeb7752c4ddda0dfd77982ca6a5)
(pk 9 28 0x1fc2464fa9acc964ce2298f89f5709eb3a1ff70993b11b88a6d04d42ce270593e111519cdaa400f774442b119dfc9f7f8dd56b404962d9317f89aa43642e12d89c46220c447543a160fd10c96225faee11101adc36155128ada9424685be0a5313fa3275928965826b40f2dea82d442a2883dd71f14d3e093f94be65b1b89dc2e51a5531b46ee42937c461b8fb1cb7f6159e6a69bc299d6fba87c422bbd51bb562aaca355ebc1d15893f19c6c3f22338ee3b11799cd683bda7b0b043395be53149b9563e4780e5d9ec48dffb10d68e4ee5f9f95603cee446fa5e89da5210910786c37aec24ed1dd46ab5a1875ca4b8ac8a7b1f9be29528df3713c90b20f3944b0d949df24673bc7c264f82c3a4e139648f580f838442744275b9f84d65aad7767517c5e6079deea514fde8fe3f2175a4c7507acaf4ce6233949b9f667d560b751f8747f257aabc4801c4a9427dd47e75d779b5eabc248fa3c34b1567296d2341e39136cb8070660b5ddbafc116a5a99f7c8afb51a5a5bddaad2a157f17b771eb219c3e72a6364714d4b37cda7b1395c1352cfdd77fac5d78f0f)))))))
(br 182
(br 135
(br 146
(pk 8 27 0x36b4a7336ff3763be91fd9c8e46a339b475cc6ca0e5192825260233a10fe6732f54d2a3bd19a6d3988b595dbec772d967ae0303df86d1f0da52789f62692078add4c4b89b9b5e02bba896c7feb90bb675a0e01eeceba38c9e35f809099d76b53690c533fab96ec6d2baeb3fe3ad45378fb5e3c66255d8f1659484aaafd932ac0e5b7f8c6a3f24c6f90de3b07cea4a9e1de6f2dbac26eb9d7bbd23f90f3a45516ce14c8aeb8d5e2c98c4ce33daaecda198eb7524d964d15a096c741faa2501396de312adf9d7cf946cea20ff5d64eba110c97231b97b)
(br 165
(pk 6 14 0x14bea5f3f1ddfecb2d7aeb6e641f04e46fb23a8ccb7bc6bb037dfbfc43395731dbb34bf5953)
(br 118
(pk 7 21 0xf901d9ac642aafb3f05b261f8987f626317aff3509935673b9626779852e558bec86426dab5731cd1c7cbaf7ebdc5d33ecd33bd9af1ae75d6119a7a397ae7b589b6dd98d5c023fcd43fa35e95c87e3abc5fd89e406e7d93015197e62923ea6a2942133391cf939aed9aff6e0fd4b2dd555256e2de1ebb64e7a47632bbecf6750b55e13a587729ac8e915d5f672aed6a57ff)
(pk 9 27 0x56d72fb75af4063a975f9aeeb9e5353f2b8affe08d150649f730eafd1ccba376d447e1d9087e3bacf995c0777c185cf18e6135b1cd063f40e031c8a9887e1f59213915d6e4977c7729853735f99fcb2122cc641e58f22a425d09a7e3b908a7c3ce653059ae5b64d637ebdc438798dfa8c3bada7bac41610c4c5b5f08bc641e683e9f019e9fff321ec6020b65b91caf776d9a67516a2693f921d33e0d1c5b57f916c9af31e7f27cd1a279f8772c45a88a7d776d9ac73528cb641d976d45d732c09243bf94cf957fa1e2de920fde51e5a8bb684bd1fe68777320d5c761dc72d7f054a356d736f073b6c7c9dc96ada17bd4f14dcafebb92e5199da8bb60f9fade036e31653d352ff61399fbaecb116395f673ff3ed5c575b15ec8a79313e8e39beedd2d7fa583eeabf8fe848d40aa6a9e937e56f75f612970621b711acc51ca1f01cfd7b98cf2736c2a65e9163956f960558df6d85db51519f70602fe97597fa918dcc4bfca962e95ce5ec41d7f4b36165a7cab3dc3e6701519ceb257bb))))
(br 151
(br 146
(pk 7 24 0x1f52eef9b47607eefa9afce4e65bd55496114d9c5bd4c49dbcf8b7d5cb1d1d718114c39a97f42558a9db1e10c7dd96f1b40ff0d2ffc01397f8fb2cfe771a61ea59490aac8e5b49678daa2c53da0addd919369578e37b)
(br 125
(pk 7 22 0x2a8da6951ce4ca22b79fcd7af8a45475623b83e7b3f14ff81f63516a54c43da57726af7010aa4bdbfdca013d9aeff17cf796ae420ee58a9c605b4aee42eb36b5e5f7fb9f0eefe3ab20aab86d3f915fe3fabe58f6531e1dcbeca1da3dca632b9fc65cfdcc8f3ca771f9fdfe539a87ec6fe8556527316cdad35569758ec75c21b6c87d6a8f1fc26ae3fa38a51ef74b)
(pk 9 28 0xcb63010adf9de310a6e63f1b557a4564b6a87ccee133e1dc4a1f15b4aa8661b4d27e4c88597fe05bb66a1e33558eea5e6945b28bf36b87b610d7e07c2d62a436e58a5cae12dfa57639416d2ab2f8accfaeed47563bf70d2c521d9fcd4eabbff27a453b87352ff3a151ca1d9b4457320f965df3b8578a8e645877ff33e0ebdfa5a6a798aca5881bf877194bae56c5e8adda0339d9e52c32cb33ec597ac666954dcfb187c05fd5c3b298439e94cfabbaaad4e54f4d7694edb16794f4521eb13b3f1ef2caa2a1f958a67402ab7688b7f0fc3f7fa58e6ae10c7eab2158b1a96260de3324b8545d5bd4b3fa38c6fe7726bfe3aefcb6795dd55564db239aecf01197752968524767b05aaf73ebbe6d0777ed37fbf7c562653d22aaf7552cae1358dd8ed732cab80909ca58f5bfd9e52eecf636f089)))
(br 159
(br 153
(pk 7 24 0x3f9976f25d5554f732519bdca6b99c9ad1822dcaef2fe0e0fdfcedb72b08dd797fa515125cc761ff6857cc3ff32aac6a394af49465d1dbaf0aa0e77b4c729faf8e6ed1f149d4c5460b099ce1b699c8e64e7096686c2a76fc3e0d959a6a9dea2c1277aab2dd60fd87e4429b7518f2aa8c770de30e677ab59)
(br 146
(pk 8 23 0x6bbad1ee627417f8dab791a5134b99489cfe83c3c399d21b72dc6da5ebc4a1bc73525bb4d64e8e6e4735f7c9466f0ea5dfe0abfa965936e4c47a7c732e9ced287bfd4b1b4f10e7d672aca8dfeb73fc0e09ab8e644b752cac53da34bae8da63436461b6aa5efd9c2722b9bc74e13ecee4c83aa8866b8993e55b4f52f60897ed227d2c3a842718e4ebd239db9ae2922a2cae2b52ddb24066bf1ff49cbde5f75a8b72997da2ffda3ca3268addb8c2ea11b)
(pk 9 30 0x15514e53ad7b990bed562e95d046d2fa8c561d1dcae7e1fd1615948a8af038b7414d4a432d2a30a8193be318e8832cf8fb59413aaa67516cd513b26a52ea42fb0faaa8e0c29732ccd6c47bf1b9cf90d765e2e524e93db544e934b095d96950ab981a9d8ba52c8abb9cafc62e7e0cd287a4d9558ef52fec0c5ae0fe9412afbc0674aeab3f1b425a329669983512295d6ecd733da27d457c567d9f675478fcc36398927562a2ccfaf75aded32a30efbf9e95c1bd6221e85495c6714d90ec9149745216adaef0ee9b4c93512d1b99ed3b47e5ffdbac8718758cb7a39bc18dfa4d2c52c643fb57a0b369357d99556a339416bd1b54babcc62e898e6ab196dc45b2571aee5e12fc52f966f699d64ed296a7acb7e13ac7e921b4f66a12d19d9da735b8553d26a5621c6519d96ee520ec88a6322dd6ff594d4e83b1dd79dec6d70637ff624bbc7be6ac9865d6bd5eebf67c15dba6a099d229db8df76f0cc48a42a66dba548a9ab4805c18f97fde7bf19343f820aa0d917d7a3cf1a13f9dceb3ae0d8fec89ebf20f6bed6ecd594d6966bc56fb653adfe57646e527)))
(pk 9 25 0xe61cf507bec57af70de1cfe467f35fcebcb01ef63f890cb9eec4cd238add68a03cfe122a758ed2cf97daac8a89e70d2c2597fe393fd185b4f6c4eba49f2fc544589e2d9745ba5812839e3a737db4aad4977c0a68d95fe52d52c4d0dddc89f560d9dc09b1999f017325a8a35da569a30e97ff215c58bf0b1dd46ab09904f1201037f1fd563bcd48795d2de11c21f5f4decd1b5c86d3b4733d1ffe403c8cf7d2fa90f123a969f686a49c721afd4c5460663e1b6f4f9559bc4eb6c32e75a4b11b28cee2d3f22796224524e4bbca4fa6a1d0cc024b9f4ea365fba8b5c2abb7319a46cc639bac251b2a8a83c7f43d8cc7f3325f80e69455702aaf623fcc615727f572709d660c279a8ab22f0d2c1f03cfb5fb7510eda3d128d8afcfe1b55a6f595a8b45ba6a4ef641a98f5d82d02c45b1708eeea0b5c88a97558766d5a9f87d830ee8e2969abde450abb60ea94d59e6954b434f3f037d2d2e25eec8e653988b05d399f9dc553f16b2d6efe1db21d1fd049dd6eacf25ce48e293f8b4ab139b597da0854b39aabfac4fc8e25c5a58ddb2cabb71b4cb45fe0791))))
(br 192
(br 135
(br 146
(pk 7 20 0x75c7a5c84e935d751ad5648f4779bfc0576a58dd9fdb5991742a22a7acaf77f1db3b0862602f3117319a8514a339e9400ddd1b707d6ecf1d80735d2abdc05f637c65bbedd6d290ac80b92d8298fe37ef8880ad48a6d)
(br 118
(pk 8 21 0x2c4ec3b021ae7e657f28fccaa66bfad5d739aedec22d552945ad5e6c9b346eff2972c1ff9db905d7759cdfe42a35ba6f3c82f18823f426b9d28b3cded6a451d5bb1bfc764590633d2c7ea62ececbb7f29adccdb2af6b8c4eb82d34458872ca5a9823953a0039fdb80fcc26f9909fd96eb85576677b2ddd6a27b5ea0bcca7ccb947b75cb6b51ed16c8ef39e35b82d0f5ddd67406d283220dbdd977cc97e6e511194d7b9097e3f3d83be6f139ac48406d2d2c778dfac41673af73bd44b6d70fcebcd3d9fd6ec642bbf8fd88476c66d)
(pk 9 29 0x6fb1d80af769476c42433f694063b5bd6506bdf61043f2f6117e46950adaee55bd2a96c8b4b1fbea3215b030ba7b826c31ee55969b0becec4d3ddd9f97764cf1d73265837f0f68f5daa91d6f5b7b08884c76a787ff65db2a8d65079a296fb637f4b83faacc51a53f0f80a962193e3c81bec9701c115b34a15525d76e604345bedaf10de61cbf3351748af6fed28ca75044403b180c76458f77a1342835bc8ed2889c48a82a78071dbad6ac672f30186f66af7cb0c67e528e87e84048e651bc4522ca2dca72bdc4376cd0a37e223b5bdff2c53dfd2efbb70cc87d464d4f280ef30ede5b772875cc79fdf6c2795dbbb0ed1cb11a5edaddcca0ebf72cf473c63ecfd4591c9751b19cdccaddfc459472d648441399fa0e544bbb6a2d9b93296710fe7af65162cf6eb22a96cf01a6ab5392d734399d916dd065b2fbcd94653c8ed8c75351cf3c3bb7698f1627e8f3edfcfa6e10ad4069ab4a025f518854f47ba6ad2add6f0df6139b94f93980d478cd2fd889f88b47b2d9a3b25d76b3fe39a8cce545d74a9f7cca9aac92e4283116cb3ef356ebdd4cb6c166d)))
(br 151
(br 125
(pk 7 21 0x7f9c83d693f17d9c16925165629e7e440b698af23156bf9318c9aeb42a6551115badf2bbe9ea6ad28ef993ad2577c767f553380706a74226503e3d6275252aeb0aaac3b45b5e2d9591a9949722bca47695aa3dcabdc396a98cfc9a05adb5e632b00e1fcd5a57b59)
(br 146
(pk 7 20 0x1ca9ffe85d669314900e39fb4056455b9a314e5427c2b54054626550980d24e94f7f80a97760ebab4661b39956ec4a85462987b5669b2037e6c226dddee7bce48fa5910edf9a322aac75a53fb5c723fc9cb19e84ed317589)
(pk 9 28 0x2b4d84fd4f25c5d2987ea7bd96f5687c778ccb0b3199eac8e0fd91a535dacf3bc447554a60ba589aab1a1aab5c1fd5658854cf63b4f86743461fbe4083bab4d6c43188b5602679080af9f8debdc9519ead2c2ae33f9e877af0fcacd879912a7fda3de59cb393527e6aadb6943fa78c4f6d25d466694ed62bdd4b08c7bbf2ac0dfbe174766d136c98dcd96fe327547fe64883b72be47d0dae67b73255a5ce7588ad8c2a128127a443fff3901c55f2dd8fe21631588b9958b61aaff4192ebdce4cab2cb08c2a756c4d6594b1301884422754b094f55d894b01ca5c18eca5e94bf368bba10221ff0ec5a9d01d7eff2db0d56295a561d21394f63ea697ead1f7b472a96cfaa36dd85617e21b37b6acd70b7459da7aa3358b4bd62afab4d5a78d7a5a88d7b476ce66aece6a331da698b2699c56d787b9e2694a6b8589a733a1ca7577d13d355186f2a9849abd8ac19b4aff63669e503009ebf143014d443298e5b57f8c356630bbf28a039f89)))
(br 159
(br 176
(pk 7 19 0x20854ab44838c1e673944d3a129f87efe388da458feca51b7273881e0cdf1493f88b32adc2375886671252ec8743f7fd2e0c450fa5ba9624fd9622c2a6509e0dfe1deb3fd2e5b81f8cd367e453ea9fc07a6ad215deadc12ca8f638211a26aa7466d59103e26f35b6723688b4be7610960c13975a0f924ea0e82cb1b)
(pk 9 28 0xe6337ad7ea287a966b9d69f690786f0545a3dee5f61b8f62d8d0639472b9ad19a4f83cfea335eeb763064367294badbb88b7a694e43b66af422ef713e26227df7f0b5355b9d05aad03f2cfb6341939353b756a30ab34a547832451c8ee3138737282a78ed039dff603013078c39ac6adeb5ed5296cd3ef9cc36fb5baf72289d8cda5b86d06bd3948aad39ff88356b186d4734ce33b94a539891da4d67d28ada54660c8f3f6bf1693eff2f437a96ff41aa9a97b561d226bd1a8728b49c25eb1efa7a9412aeeeb270655a2180c7419bee0c7f731ca8cadebbead23513db87bfef15adc0ec9abbf57ef519a553d3fab4d71d7287172bec0c11acaf69fe6aa58900d3539425d2bad6e5b89a31cd7b8c3aed01b4bad8c9a9a935218076e367e09c2dd284a3d8d6f3181803d6806eda2a6a4b98c3645cd3eec82d0fac91497735188b55af7b1))
(br 125
(pk 7 38 0x697e509e2aa8f776d3d5dc760322af708c4592f8c56a5bca2f71f52fec79150fdfd2a926702daa0b697f80de54952d4a82ab418946d084fe53e0c8d403169f87654970feac3f52adb7942d9dff095cca79ccda443feb5921e0b4fdec828e7281e65)
(br 163
(br 146
(pk 7 23 0x874aa8988b6cb92308bd28840ce63ac4cab1eedab04662553b3b5ae669b81f4f80e07aa3695253556c6669bff89a1bff86dbac331ae37221d15a4b5e53d35dab7888c58c038ec86319b832ed10f2cbb5181045aaa15b6223b7fb2edcbb11648ccc555b18886d886372ab34c596abd6f7b976b7217faab189)
(br 153
(pk 7 19 0x7672696b8fa7f632f854056ece2b3bd15344563da72af6a8cf4626b90646ba7cbe16e1980e9bd46672224f8169135478cfc66b1b939adc7d9a8e6c87d5b80d7701cb14f723691653d9b5629ee6f7)
(pk 9 24 0x9f55234b655afbc79d5cd4221f5eebda4194ced221e6d5af97b9e3c8d8ca743a799122c226955a5c79578cab41b187aa30dbb4e6b2d70433f110219b56613c80c43630151a6b6225b56ec1fbe4acbe158f42bc5aec3ea35b6258863b29e671f83ea3ab3986fb40d71a6845a3c458c76186aedcab0a181dee551100e352dc88565765e813972c2208a968abb8320274ff1dd589ae6bc8057c55c1bb67f1b54f22e920d19464193d63b68a5f15aac6d5ea9eedaa3e9f2833f63096033c93467cb63065a43901e8c28ddf0537bad8ce6472ec32cb2fd5cf28d9e07eafad44f2927995a3ca3ed0fd46bb69409ff9619eac761ebb49df823a363bd9665b988b5591ecac684ab65a088f549a635ed513165f159d1360e3ad9e9641f5e55934e59683856f21a8ab3f4d4966bcef7433107c19de8631ee53706bebd963b394361f92d9ce77999713c9a0fc56ff9abbc18ff86415bac458566aabcf8d5af7174e50dc1551ae0ac98acf779d3fd566f04a6bd366aaa48c9ae6d8e9af7a5b9af311199a671faaf5eb3c4b2155a581f81268efa39a846a5aaf189)))
(br 119
(pk 6 21 0x162368314ed8daa3f891ce6ff464756e02cfead7b8553f16dd9dad72963aa329e85daab514d4fea83ed73cb76b2473982d6efe656588b25c0f)
(br 189
(pk 6 21 0x5bdb810366dbc361bd588b23a5a7333e8c2a04bcce675093d738d4b53d7607af76592e3b)
(pk 9 35 0xbe49f6c29aa325bd56680cb75184aaf0fb4fd9b0a104db636836d18e6f96337f146038f237a323ffd93ed2361842554f28cb61019fce45a4101ab3f02430e682da55e9aed24fa6a7131987cfc37a940fc63ef482d96cf33acaadd8588b52a127f5bdf671f366b3c965d4a00e9f01849fd2bf25b84f6c2318cc199fd195f9f4f94201d2ccf3691c97116ab03f19cc3336db2d7ba2836aba782df3d6d80203a8c7df93caa50af1b09a13a51683af94d8c99eaa3a55f2bf80cedc1bcd6934afe76c0c87ec8c9ef7fab3f03f1a9e675d9741a83e535466647e6018ead9fc09bc8d9a642ccfd300c5a7e22c9723aac0fc6cb5ee82a7aecad066bd456ef7a9e51fb22b2d2cbadb559c45d3df1e201ced85a2ab39f4dc5600ee70de0c2aa6a9ee6628a1b61012dd1a93f9e36a32a5803e9484cffb66802fe36ab3f2380386f116a59581f093f2c2aa6e0df441bb6c4f8b7192ef61ec1bc4f8b4057708f4a47398066a8ca967dd528dfced8199a6d0137f39a8cc616686cfd087f578c1d3f722e88b25d7b81e76eec541e4dd05a40cc6f52c3f55a10593eaa52a1e00e2d5ee353d96bdc9703d7c096796c061b9b485560ac648f8d4f395ee3a07aec4592ecbeb))))))))
(br 151
(br 146
(pk 7 24 0xb5d2a5ab91c8a2fa966d1cf6bb6ff0fb8577694edeb720352c1e86a7954d7b83f46ad086ad70a13a813844e31966d768e696f61eefdae632966d53c972aa3bb44329994edad3b6c98ded25fcad17f195c54731e3915546e71b49dc3691)
(pk 9 26 0x1da9a809a50a9677a7b88a8ced35d9d072c47daf328adf13852676859c2d364b51c909cd7b9ecd7cb3e4e6027bc4601bf1fef764c66dbfbd9f2ff22c22cec0beb2fc7bc6b624f772d3c62217ca7f688bfad53d1cdbc4580ca57fb4dd673639a87ecb3f03d426ff5f9dea31dc1f0b0a1bcaa86d7a25e334d3c57698315da47765af7b79f2ce7fac66a5ac91bc7f6928baa7300cfdfed31d845e31fed696b62f725c760bc62b7f95c54c61c4ed0f55c77c6d31fcfc04ed2990990ca516befa58532d71b4a58fa13388da3bc9297fe3b66ac75a296e1af13995d7abf1e213388da53631dd092a634904dfca636ab7b4e50dbfced879dab6791dae6f9568edfe3bb3be5de7bb5e2559329ae4b2d46d750597acd3b655a65335c3d1b5192556d37a7b82cf287e3492c4aea53b75e931fdfe2baf4e684f9b10ee162192711b4a57386d327622a24a58529d786966468799f4afc04e17b0f56438b9b94e1bd3ad646dab9c26d0f23b5fa2c7fd2d77c6d394a67f393f15d458da2a0aed6ee2b9ef7f5f97b9b457ff3ab9386542eb4ce67e4a8fc4ca78ca5911f27e63a5cd439386c4fed7bd994be22ff8f27))
(br 159
(pk 8 27 0x15c3b7526a0b4c4abd2f8ac3b118332db84377e6a4b8267b1ee0c84c5603694e2cd589aebdcae838872c8d27dfcb71fd6914ad150fcae1d8a91427acb78f3ace51d49fccca6720e3c970aab74824b71dc8a4215eaadc60eefe3f33eb78ed9ab110c939a214ae2bdd9ae6631b46373db228ede35734ab701d68ee21ff20aa896f731e99ae31d135d5a12670e5c6ab4855cc152bb4adcc52473220f0ee2d)
(br 163
(br 153
(pk 4 5 0x47d47aa9a535cd11)
(pk 9 29 0x52e08fc623b32fac671e66a3624e7b956498ba58659a89337a9b87795a97fe491505da588cebabd6e01af5694563f095baaf2121846a3c63940db5fda626bc942aff41cca4b15d3573935551b8ad8c9affac5a50c765c37de97bb1849b416357e6846030ec086f7f90cd4372346dcb4d4e53f6957bba846123fbef99b96589f4610de36bfc57e53adce551f86dd5046d08c777f9756e150469ae3f301d9baf71f9cd4416b155f95e8daff5df5be33fd4f1dd2c2a3e7599da54926a3e88a5672994777fbf9cc67368379ad883eae0fa48da46a12977b82b67309a53afcf261bcedb70a83b9a8ca561af24c5622555ebd124d7197a12e70ca5f77b5e1376d071f43e36b19ca1521a4663208cb5416eb9a86e9188446abce75b95c2b1e7bc218eec61b1da8c4b55089e36ed0c3099922aa908ee662b65d4665018f9e63b1dd4f5df516bc56c598fad234d4dceb9241ef4e539f494b31f9ac43b9fadd3e28c05fe3b00e1be6a3f1b5dab15bbab4abdcf31193e420234747b914777f1f55e4d5ce26a6b9b90c2a44d2349b69652f4a63424f8af1e922229e87ac3fc975dee1fddb0166af71f4912c9337007199b963108d2406730a94f36adc860f))
(br 153
(pk 1 0 0x7b)
(br 119
(pk 5 17 0x9f84e5fc7d3f3ca3b9a8e637a6f08d62bdd967fdb8b73f37238e4cbcd3b9940f)
(br 102
(pk 0 0 0x0)
(br 95
(pk 5 15 0x15cdea894e53293af4935b835510dcfc970fc480dc78a65d0ccafe129ab9c122a5b)
(pk 9 28 0x87d49f3cf5e75eb336f48e4534d2e70939d79320caa8c164a86c8e7306d9a2722a5ab569804da1b436ab6f3f20f469ee3e3d7161f92c8f70c59ff51b07f4aee82aa65adf461fcfd148e7b370fa3f24ef7de1b4e4433b913c369dcd7694eb7e9a8848626b979d106a1dc6bdf12198b84489507a3eeb826b83f54eb83836fe553de3e01f357e55097696cd713e05a64b7f90775555f0792ad2c63d9d44e65d201ce4e1c6633711a8d43fe34983f0f06d7f3577032a2d4f75d515cb7e3bf154ddd6379d58d2a259cabd799fc36765e80de357370dd7d771d9ccfa1b86f8cf639d8af75bdd6773a8727bdd705da87ab97c57a78f83512a8877aa0f003d5f375e4f4ba41a391a3b75a5a37699141aff8770eecb358f0772e8f64e1f96d5462bd062b7d43fe134cb43f270fdcc7f3b08d62471b57b85f079c2bd03e27afd62ff1a41e363c8118ab87e3db95994f48e731d8da11bfd7bac4ef8c3f129ab9c17c1eeae7d4f76a0d456f1f3c96feaed3d8993f96d4f41a89b99c6d7a27090433f4529407929d51a91ce5328ee0d6dc1c6676736bcf7d9a7212ffea96a8ceb628f4f4cd25394ca41a947547b4a3326772bdc854b395f2a34f4437f83c7715)))))))))))))
(br 178
(br 167
(br 141
(br 151
(pk 8 22 0xb10995c24174732ee11e36646a0705c943a12b23d91c348d7097da4960959a7b0712364c2e05f08f962b27b69426e2339f88e33d93268d72128d76944bca468340d3f9b12334ab7897625572573fba8e86742d264d8ec9bf291b8e1fba908ec2724497bcd7693a09eb0f924acbe24afe6f1c121a646b54db892424ff5b4e56d91b53217393a8c57091aa3ddef6681abdf76ab3deb7a38fc251d5fcd87f471284c842e4be38b6f29566d64aae57e17238572454fc66e11daee476355f95c0daa3f34b36ce129233905726717b19fc2eb5dc14b5aa3d9f87e2e4b2f9313db2e12708e919edfc422771639767f55bb6fc48f6aa46b5e7f768ac01ced6a9)
(br 182
(pk 5 11 0x10bfa3dfc54e13f26dedd576bdcae450905)
(br 155
(pk 8 27 0xb2ed13aabca22d257e5f84ceafc2a9e94c5fdb75016ccde1d8f8cceda2aec750548b4bbec248c5277951aaacbfaabb8fc0f79beb0feda19d0deda4d874fd665f2132af6c142a2ba226e895615664f6d5bd4661d80ef2a542e12151ff09472326ec50175b432355995599cfd666ca245994a6f95d9fc2615f79c2387ca2a559faec157f3a9a57cdf3dfd612e86bb25cff36519213dc54b434628bab6d36451b91651493f799d1235a84d5eb2c8c09a5c288f7116bf4d9d2f3a1b4afdc2b212693f46282a45a6ce87448aabd24c56c348b9dad)
(pk 9 36 0x2eda4ae536467f139d4d54577559e511912d6f5a55e656d12fbaaf73defe3aeb4ea3dc973894401c3978f6c29dbaaf788b3fbccaea62b7df7704ad14f6bd904edcaa327797d55ef2288b5dcca7be3783d6f30b95d5675acb16f320b2aeee869bc2bc13b5a3b6825d9dad3292e36d1541de6590afdf388bed4824e7bec53f84bbac24bebdd9ab17dbccadf982ab2aec535e88ad7f75954ddd47f079c45e72f676348b95a26aa0488246be44d67b5f6d35b622bbd9c45e2d7ec6e079c5c95bdb1cf515a26fe272b4551c15e084ac50a66c8a51d35ad1fc263b4425096b5c8e7eca67117db605cae46a3dd2aeb82419a8a7e53cb564b91cebbb0dfa935b6d7ba6f2b3b417520aa2bb3d95a6e12c62b2314d8ad24fb1a99b0f75335cac4e27e76aade508c2e72b164c5e470a87f24766c92769bad876dcc9da2529e99d6af8a32bb5eeea1257229642b7c58b5aed88d7de655b4345e28c54abca52eb5ee717525c7609d18f06e48e6a470972a4d864b681c83077d8494bcc8a3b6a4e5af5b4322b4a3f2d88b4d91cfe2a5747876f77e1c8bd6f25e1))))
(br 146
(br 151
(pk 7 18 0x3a1a5f890adedd425b393d7b3898baaabca66453365a8ed1c6769368626701adfda76ace3824c7aa84715f910343a31125fabba99c45233a97ece293b720961a08eaa6c6d1f0e9db8c8e04d5eb5bc4b17f93677518ce4ca9b76b1ab88f8f78ed3c219c89c9d63e7b2163c9)
(pk 9 37 0x156f9521bd62d2af73967be59bd66b95cb2fe0f9ed6688eb51ca27f39e10a2ff5ad24f9cf99e58f2b59475a2a5cab5f20ab48e2a24d66fd3615d64d732afc555799cbe5dd15b159be20a2bb42a5b095fe311c6d2d852c967ac88b37e5f117958caf8e0fb9824b2930facda4c78e0d33a4ac508119be6d31c1478add642bdc257ff61b4e65e12d64cafb214935d545e22f79d1fc84f33b63e8aa3304501c7609164dafc973595c294149edac5f2358da7f4dfd9364bdb6769ff1c21edf947da979b1d918da7f0fb2913c25e57533b4a29bddcc7df5d931dd65e0eec852abb48a9811f6b26b176c56b6c5e42f655bb60a82a1bd37bb476c9bd8da922f0dab68d4f7c12a225c54be7f7cb2327f340c4ce97eb094deb3222e3dc25c4cd1b6ca29244337af84151b6fc768a3d94ddaed8a4da22e1097157f2dfbc298bcffdb7c9d1ef7b2fc4cf59456c3dad995776f95713d1e5f1d119b02365709c45e4f8dab6c29f2369ef1876c8f75bf7))
(br 151
(br 118
(pk 8 25 0xae33aaf2904f3c16499ae748a7b19c779902def99e6755f6ae7d56aa0c6c4b2577b2c6acb14264f9f2c6ccb265d8fd63df5114766c21e6bb9f59ebb1096ce0bfb9d4aa864962bd1d3fba82d9efbe33ad6a426d2a9974dbf6d1e29ee637fb375b3c4a67387e2468b1172475780b578c56484ef521d0b2fce1572f42cceabc072ee3b0f02cda1cd5c8e3a679972d86364257be18fc4bd0b2f434abcf99c6d130a4b36f112fc9fc2e8982d35338da7e0c57aada0b5416abd6526129b2f7ed2e399324cafd49ac9ed)
(br 182
(pk 6 25 0x5ea92344a3b33b3ed21f5b4341c15769b756947f4da288bc24d9e244f7113706f600e270de9b55f2913c47b3353b56536598be13c3fd5420fb1bca0b69139ae76d92aa11326d)
(br 102
(pk 8 33 0x3ee751bc85af769361316f1bf4846729a80c30b8fc8e43780e470fcda13422642a46adefb91cf676bdb48aab1899555d0de55b6d32fdf3b4ed2501c425325522d36ea7116ff92b11eb565fc1bc6d1d52efe761d1dbace43eb2ed4de4c77ac884ebb483a346bad874c43ace76cd90f12803b3a9389f74d909b443eadc95a55a1ea7dcfbf53ac7cfb9d272239112bab41a83ba909ae1f291d0b)
(br 94
(pk 8 39 0xce35d3dc65d6a1516d00ebdd62ea6b3a61694e29b1b527a0e2fc46622ba11aff74d4e447214688b08352c9ba9d2d91d5a7b69c8da154d8b88fb24e451f7535621743e7ced7dd066719724cbbbf390c3363691c9efcfd511f64e69e8e7da57389c9628e5983914abf775558dbe506d7948e26796c8c4ae48c93559f733e4558aacf9bf2390a0d496edb085482b15fb8d6b3132f65fbee9b2de31cd6d04e57b29a9ae0b0c73c2e72eaaa62fac727f6bdec8a75d591f6a5b167e55673555f1b47fc6761ae612f5fd625713875c4cfaa99372390a43d7ba346d1f113cfbaace60a053fa183228ec5c437eea0b03e91ac57ed977505670ee6a05720c24306e2174da57633f)
(pk 8 33 0x7ffb83783f571a81ab3d54f66bb16576c3d4573dd59d43f7a6c2919c3c1bf9f3a85b8a4662463e725741c0396f45018930fb3e19d23d9703f2aed35c26e628167622317c554724b149c9c4469a85c35c2a45713090f391c85816931c5234d46217696c467d847384f3ef7e2df51173c2da34a49311a16bf56bd8ed1ac4e452b91c8f7b0ef94ef1b476c7e460a4692327b8f8ec7babc3b559c57768ee7a0e09fe2e1ea4f74996f12ce57e1d9aa0e779ec2c6705bb48e4c947b68037133a944f0961eea6c2fe0acb471368a74ab50957876ce1188a6a17233a6c817c28a50b39930b19f2319ef5af14b899377847a928a60e32e5692a16156bc4b4982e46d905718686aba607)))))
(pk 9 31 0x12c8a6b95c46812269ab3ebf117088b551c4737178ce17b273511d5c25450f864adc633e7e41cd92e76b984bf296c25ca826cce27c524c6a4a6713ef7e384e24c791998e1a3eebf833ca2a4504d4c838c15cd1ff1c4d6fd0622e3d514eec4f8520cc6e3c2235cc2726abb29c925d64898e121bc7891a8e09dfcfce8740d49a8e357b497cec1aec47a9c158af7817929ad04458e0d5b20d1c92e65536d11c4bf7170be5e55dd37ac563fb9948e73411f9ac7f75272ae39351214d15331d5450c2453711a54cacb998a48d1ee975a9cd2d2384ea60c4984f8e6dbd248a4df3a2e026feabd8d040f898b98cd7bba9d144e891fcfc099fc5b5d6abc5ecd68bfbd24a46ea731f8da250bfd853bf0da2565c27329570ad751708c46cd413272b9d02677ec13c21d7139888977d9c5454ec4369fda4598b81a6748cd55fc4cb3d857e0344d247e36cd4555236912fcbc3c55c1f710d6bf950978467c7cf420ae5283b123bacb1bf4d8bc6e8382784e2939e6fa88fd8efbbd88336bed8c2ab124ccebf09ab))))
(br 159
(br 146
(br 163
(pk 7 20 0x2488c9f6c2aa019d95d7659ffadcb214b26d1aeaab7268a60f69d5feb76582aab4aed1d9d6c66df386252038bb52f38a4ec6d0dbfec66baa890cf648846c10948cc5b4ce222b8543d09e70f1ff210c6afd94f79c53db1b45b403889a6dd965dffbee279feb72f)
(pk 9 29 0x5f96ff398e055fdca20c941da7f67d89135bea2d554ba8249a6b835f3da76de76993927ae52b833d63fb39f7361db22c8c43e6beb8b2a563f94c71d451daa4cef8b4834459b698c57f4403446b246c8d2fc4be9fb1595cd29a22d36b2a427d2ec8cae4d5b9feab2d62457fb4feed2f3b4aeb5dbabfc4b62839f781cfe2f33a1e7fc909bdb08da55b854a9d6eb828bc9c5223649148cc952cea93e550efbab4b892448dc4cb9feae2c4e35445fe5b482fffb03450caeaa2516d5314b312b8beefcf3b4d9aff17a4b615789d5fd5786f2f71f29037f5c2a1b7588a54f393b4b4ddaced9718ede27832693096e9fc7420fbb49a42aa3dff74b8ff04df79bfc120dc65dfd8365e1884ab9db64e6339080dfe0d9790422de55dfb4c6570da8a691a8bfce53d3e3afaeff4b9a7ecca0ddb9db64a799dcf1ca244a2aaff1117ac813e753cf38d9cce38e55fb06236ae7214122fca51689c8d64b97e0a9eb49c8d7d70aadce7366d))
(br 125
(pk 7 17 0x7e297192e673ae6bcab732d9b365bd9937355914a9b6382accaa554acb2c14ced263deafd9359a6a9b83166294225934d565f60d05b10fda41a7eb78554595d66bd825bcd445bcab14f3b2e535e2b650bc4b8ac53fe0a5735e5f15d3d08dac6729e51088befc63b235478282cd3929517a686241c62fe8fb3d7)
(br 118
(br 156
(pk 8 23 0x66bee1fa6bac930975509ca21929b1d895aacd7fa33351342c22e0bac4d73477b09cc30bad9a3b5f99f43cbc1fd50acbc76f35fb614a935734104f37b6cc359b46464d11672bcd2ad850afd578c476a442cd5b9cdfef2915f71be77761ad354190d90729faec1a789c55cb12ec7419158d6c6a47158db8a72606dcaae4524f9c57369f793cbb4141d91497ba80e1b459f6be42b3576ce2b779cb10ae6d77f7179ca424dc1cae13cb1063699625fb8be6ab766949ca41d058d64759ab759a1eb148cd08844c82ebb6175915e6b2729d9368376c86544d213f08ab26d7dd2a3a52b1159ca923320650ab85)
(br 141
(pk 7 23 0x930ce18f6a695d0719dbe413f0581b44bb6b97ff64133d55215c341aed09bcc63be838ed5406499d4d2b6c9da1655820da887ecfef12a3a9ee87fbc9a0b08c14bf0d596f817d70fd07e255e66cc1e2cb5dc9ef8bb5546324bd2f48b73e25590debf557694aaf188371cad14bcd466a78292ace18fd9fb9906fca119f684b337d5b64b3f7eb)
(pk 9 27 0x15887d121ec75f80dd6cb4ab3ba868693048d9c2663f58798ee2031e3e74f72ce99d31cf7ba89a14caa2499d925ebdf0714414e9234d5f6577c47e4a3395c67b2a49209a499c13bf759d1b5f14d608ebfb8f13ee6ba6a5e130da2f5b95c262b56aef2cbf48cb3cd3ce9a9ae76e548a3f0a7de0e24f24f2b92bd178dabf42ff062f8e58d6258ad2608ce3b7acf7efd579aea435c14fc0cddab46d26af7ec6c246269ee499debf514d5fe2b4e876cc8477c92fe0e1e212e590c17f977f636ea230bc3a6763b9f1289948f175a07494d6a966128c2cb064d7646fb4ab267d9feec25423621652f74c3117cd467aaeb629b19cdaeb5bce65735d778e3124601aec6d0c71d486752bb11875d6760ea1ff0ed13b35a33ef3bca2f56bfc8474d731c9635cd4421e335b30d7365f98ece25934fc3f53dfe129d0b3b487a8623a3f56af4fe4d4df430bf25b3d51343a9a97a8557d535f184b877ce89ed972461184df2ff53d66ad5de58f11347456aa49be211a14d94c91ef926baf554f2ab4c60fd7)))
(br 177
(pk 0 0 0x0)
(br 165
(pk 6 14 0x5267eb9d7425727f1c8d1098fd76c22587861286036f54f17bef7e5e859d72126dac95db0b8887ed2593)
(br 173
(pk 5 13 0x294229bf04f09e48ca33453b72c63a16f8e64cadead06f34210d7dddbb11491)
(br 222
(pk 5 15 0xfe1322ac564d70f9c452ac7ee95b3293995d7ec7)
(br 83
(pk 9 28 0x4d20bffed24a57580796fb8bcae0ae52f71cf2dfb3453d96e534c86cd537a540adcacb115fbde534f2ba55f2c7b21526b0653c8252b23410fa560f345e45632bbde5210fd2934f465053455cd6c28d4c71109e589aaabafe42854a7baec9d1f6d2fb97c56aacd5f93e9bca575b2d669ee512554effa12b485064fafc72cd494830503f729fc2a83a33568778bc3b9354a33ad0fdca6ba32bdced9998a53d6203841e394aa7a1cb1ca4a59a9e2f5bd5aed1294aaf6e14ff7a884b25ca1ffc5a9958a3fe5852ac7dfd64d31ec9159a1541b182af7731fc04ecde569a3dd657eff39969833a453fc54a52a84ff415924b19a9435fffac5272ac7ec63bfb989594ed249f9ca469c5d6c73f90622cd325d66534a4e5998a8492d701684943a06c1adec6f7894621f3939997ecfb529731c8309a4a12bf5)
(pk 8 25 0xd82bb684c718f964d0d6cb55c8cae84e22615d0e331d964f46cef1141c0395c3e6bc3c0bcd661555207596aa84d70d7f83e8d1159066b42bf6988a3317a13f04d3a83a7b82daf0d695941189ae6f88aab2e391a6b8943b2f09be2ff5dc447e064ae42ce4986b5212b4d6b19de2463e2ffb5350b046d2e259838a58eaf5c43f4be249a7b8943e31fb3991361e25c4597823ad07e03a346217fd957b43a7333ab82379c1bc07246bf0071b76c972ba908b1d71337f1dda319ab940fe1e43d7e5f8ef7a077c462ad34fdf5)))))))))
(br 165
(br 151
(br 177
(pk 8 22 0x2cbee2f01268bf0c51746b398296d75552da0c506b84b6bdcc74180923bf5bdfda64155f6d5f3ee0df2adf3a96d25966117dda7ddbecf63187ca16d05495630c55bab196b635e914b1c6bbb1a597ef41f585eb2f1c77dc1453fef55c233d6c88041a7e694973e6b1713be46b1936de55df3b4fcf3979e5e10d764e126de3854481206927363857a280a0e153997f2ac2aa46b0254d517e2ffbb7c5214553f91e9ebf70888b93d05720f)
(br 182
(pk 8 21 0xf6750263f7bce413dcf8282d6442ceb79d92e637f18b2317fca8397db6a8fe5e18bd9d7c206fac5c42e11f3ad24ce6faa8343e5f9e218a06282d93a8eeecc6f787ce64885ad9e7637083df7f75ed35cf6b2d7f324db04a2bd77f3bfc9aaa7f3b028edbe16dbec616241731ade93ac24f6a2cfe7323df9f1909350241c2c44eb927569911673484d92719cf3e78d7e13b5fc17b241f19e581ced1f188355442b537f48b505f39fd55a5da319233babb4f1025d5a4ce7ff3835038fe2e30aa8c46f2f4b7d5ea4557bf7e0519c7c1a80b9f292db1acb263c6681de53a86903e955389660ebe0f)
(pk 8 20 0x5b03fa9d65557824961f5e9f727135ed08a35fc4a9170d93a86b49937dd641fd249af85b223b7589c2c0fc497cb6c351a5dc081a61126abf2605c9785a4e279e487efbb85da1600d7c03bb50f38a48d6bb092c8b98802b64406af8be4a6fa484d552c9f50583512d8cbed275f09ae2f988fc5e42de2b679c17da3df925e97ea82eab2a09b269975a55af16d2fb1b4ddc7517222d82c7c0218a5f516b5178c43eb62f86848ca36d785d8c2354cbd292fe35cfec6710120fe734f56bceb7be222fb1858a44ac92a7bf249c0fafdb2ed8419062b38cbaa9c4eb76b84cfd424677f386cb487724017be7f220fab)))
(br 146
(pk 9 24 0x1930075264c15538c032a59eb20ab414e5c2314999cad2255837e29b2b4152a9b217df515a931ad64caf89cc9167934c6be756ba6c9f3b59da4cb876d5adbad1eceda601d2aff054d9efc906ebe79f5816db55eea02b56ed827585208c57d0f2affeb4ffd7b85363e15fadef09514955e9b3f836bf8e053ad5ab5db399c38ed2cf0f94aaf3f914f61b2b979ffd41455641195019b3f85b65abcf282bdb446b5a34c92e2ab2ad4dc7bacc9d695f79d6b2a2ad49599177cc1524917be17e6e6f15bd7b676c47badacadd555aa217b48f7c63acedec5b4df4f26ce335aafcf7dfe7f79a286fee044ed2ad3ab16c2bccaae655a17bcaa92a4fb9097f49f600e83a2e33ab2664f1a39e72f2ffacffb27dcc988b57cef663bacfbc79e75954285413f673593ee45458e78ea78caf736df)
(pk 8 28 0x11ccb0fd6b1c5e07d9e3f85aaccff3c62af1af81b6d98c487e4a3d9accf0ff5ba8190fa4c524423241f67914f6eb1286f1ca3355a5c1b6519e44bd08cbad370497fd7f71078e6731897dcaedf2b5e61522a5415c6e11fcbdaf638fc283fc7274d8b276155fb2c04245c17edaca9e8f72ac6feebbe23beeae5df5e450be4a997cff76bc28df2f1ef85fb45216750aa0ca25e970a828bad54590aef8d69e8eddaa78978f76bc8e2db7d64f3eb2ca4c1b3cab2f220964ba9261f064363324b9f956328523b3e08f6290a9948938521537d37badcfb26cf1295659557ff725c4f8c820d1556c28bc5bfbbce051237e485b0a4482174b9049c6f08844056e0d5fb3d56b6c7e4bad9ccf6450b67f8c024e7dc4e4506b492e5e33c88a87e2f1336a5)))
(br 163
(br 187
(pk 9 24 0x823993afbbaaf91c62fe1fcaff33ee5f7288eb1eb1071b723edc80a4ac4ec720dbfff874be7282fd4ebd2ff393708ee51fd09787dbfb2c4d25d61b85dcaffd78a2eb0d7dbb524ce31ba186a08853ed20b493a17f50ae4d59b2d3579dcfacc1ada5619a6ee517ac4822b1780718b1bfdfcb7b30d734e53d5b62579c2a215235b18ac45a0d6e0d5feb117885fd675409b2db0ba18add4930f9d05ea8ec0db3eb8ce046e50b8d6b17acbbf9cffeb81a1d93472d9670585dd524fbafb6d12cb2adce99a1df5c5f353b6a8a4ac570b8dc0406b385d35cd7f854feb22b6be0825948bd1a845f6d3a7fc6247f3ab2d0b263b7431b9114f310ed527692364d3fcdc371700cf45e3aceda56da9ec6ed9fd1c3fa4ac56d8edd6edd3c2a5f1ac5f5412ec555d4ca456e0f)
(br 197
(br 146
(pk 7 25 0x1acfeb73261b9ac935983e3fe68b2ebbe57a7ac9caa5e73164f7d7a38236bcbe5d0dcb68ff6a53c540af5cf52609da26affdca7ecb89bd70c4eb9eaca1e0d5d4d84dc6bf6ade72936ccb0c46dd75f2eefe65bae5d1628faf3b3de2397dd4e543d3da78553786d45b2e53dd7add78f1569e475b86c5f82675949ff06fdaa24f991bb648cf65f7222f)
(pk 9 31 0x75bcd7a0bbac5d3af259afb095f7e60b015933ff9f6788fe3fffe5865c46b2f16c9be4beed7575a4d51784d7ac5e4d4ad249af6acf5d07059d7f39d7135eeead285323b171205d17295eb2d6f0133ff8bd35769d66b371a716ea65421f2ea439a671284a4b16f381a96b45da317f1b17add54fc920347c175bd7ba6a7547373b50b2c4a8f4905cea6e56068901a56d39186e76bfbfc4b3f2c454eb1fcadf29252152123bd8db9f59825541d62a7b9e63665592b6ff9770f70b2e4d49a95e687dfc0d3f0b9c66bddd5a4375f0dfdecb498243c046e625e90f75189b85d03bed07690d4ada929e8c49379c8e7990b2ecc255241b2edf5907a18fe7d8f9d7675794f22b2611bb69ebce137f91dd4fecb3b11d35337264b16bd642fdf3f995dabbacb26cb5891c47ab8b2ccfeaa5e755e8a8521779525934f4171348cbdecccdcb12855e7335fd62ff17fdc1b23ac8c557c7815bf91a0bbd75acf5cff4175c3f2c49349658dda5eb413f989d60e75d51790ff38972811e48b82f642567eb91))
(br 96
(pk 0 0 0x0)
(br 202
(br 146
(pk 7 22 0xc55792bd43c25b2e3264b2690bf8fe2acb326038237b5baf72087ccbd2b7b11fc23672deb14f4f6b7170c4cd7ffb02e2333af70abae452462cc9fb96fb7ff3fc7baab700fe71fced35957ac0658bfd25456d99d7bbad6f3fe69dbd723edd1c3b7db2c5b42e491856fff5500e1d85ca1c1c1776af43acef3912af2f)
(br 141
(pk 7 20 0x7ea355a51d8fd353afda4d4ade72c4162e93c286077a574964c333961891c65aad2922eb5e212b1fce8e4bc7da69ff99242b0d821bddb3fe6a480c3fff8647fd281adeeb79eca43e269fbaccb72fb2b8bcdc8208ef5e6769f8bc87f58ce37b09e08df6371791cf105f260312323e5926f721e3abd018bd0905d7cf0a5d748d2593f39243acf2789)
(pk 9 26 0x4826338912aaeddabca07cc2a447ba46879fbf80d7b95c2476a267df9c12a508c4f280e0c7e55c09a47a5026866b6227a851448cec3a00caf9f4f14f571b04e13cca8f71dbceb72462e291230d0f85e0e1d82a41189173c86c72c1f9859323476137dc8a521d8f99de79680d0bd8b9012a5085e4835c6df70991565f647e904cd5db00935a5ad855e29a9869e06bec4d08f34325fc2f9a15ef3aa9da3687a4a0e15e304c2246aa63cdb155e25aaa6152468a6482ec7073485fed08f2d89882b42c77a4687d6f7f18af72ba6a668b91f0704a6a57109e2ef3a3305244c2b63f30844695bfb3d943a7b63524ffb05a3283a486f43ccbd64909b9470f94203361f300fe72ef88c62cb392f3cd9644b101a0bf58dac86f556905fdb18fbf3294d4f12c86487b3e0df9c5e22fba4ff9f25f05a3dd64310934a2f4f02f07fe553c43b9688a7b05aca38248a58908bbca261df389a897f87e4813bd2f3911eb87fe697db2eb117876f6471b3923e6ab2fb37)))
(br 146
(pk 7 21 0x31fbeab4ab14366937235765ef9ca78dda51e25779cbe151848dfb89a928475d3c4823020db29d7b20ed91bafee3432fa3d3d0efb43bf3991a1013ad4f72837175dd93a0f8c4610d0141c8d0ac499e1b92232136d0c6f49304f9c63ab5789a25aa9095d3e0976281f482e7280a4aee6f045e0076c203cd055db173af76372b86cbb03fe76ac9091)
(pk 9 25 0x162ce6c2b11ca91de84682769d89bf713fb0827d711cd61ae279840da4776397261a720379c2ad3ef476ef5da458fdb0a108dbd839b0c902a135128f6c349ea8a355788a320a19ed9a35984d971342eb0d79c441fc36c51a45cf1d99ab15da3de7228febb468d81de6854561a67f587ba7916a88a3954314708d7f133d8efae79af5db4fb87ffc6f1495891ce5f10e98b923b2460f7077cd7551f6918b945ef3be3bd1ad273be16f3835778825308f89643c06eba07495bcd26f1728df0715467c340b1f49f336d41c44b1eb81b441ae4c5c788cf3b3d86680767914fd03b382f62498c417829180c24663541faf772ff8cf241f0fec74889c9b86b00e3b2b810ebf69d41d7704f3c170c735ca26f985417019fbfc3f58959db545e2f45c7e0b24649a10ac2beb8bd9ef61ef3dae06cedb94563acf118b1f8b3aaa4a1e6f12124c687d63d848dde217119bc48d05f26e53b432f4322b0de022f05d0c4f063d767a080e33ae02c99931721f389))))))
(br 164
(br 182
(pk 8 27 0x479cb96bf26807235feab39b65c0227af155708935e3e52de260991c6feb9785e440fdbe5fe63234aadb9f76b351e47cf048dacc2e75c17a141f948d3b5246d96109251bd70a75d1c0b67cb4424a9785d5644213f2344c9517acce6f97988b2cecf2a98a46bb48ee57fadc1b05c7b26fe13aabaf8c8f1fdce6c057f099d7468b7f2bf239d73b53c2f7304f4c5b2cca5a42cd00ef3b26fea7a0f95db419d7eb1cbfef3110bd90bc2f477b)
(br 177
(pk 8 36 0x5e0528957197c447e343013cdd7aa246a4c1ee1728fc52a81c5b1dc924c3c2648392bd258b3a3c206c67ee65b3e05b20eb358cdcb6ab33e2b75a3ce6a3a48353dec1d9b9ccbc2a492492a7e749c92115b1385a940d04b794fc934925c8e6e26d15db26cb3d855ca32614f6b6c6b179cc8d0aac47e672cbef248e72b351e4a0363ce6fe0560e86d9b19deff096a357eea535c3b243b6406fc4ce6baaf5924bcfe152399448176c29253dedcaab5941bee0ac612df)
(br 187
(pk 8 28 0x179fdff6206fee853d1b8864aaa0c3bcd39add4f410098c6cfc1b8f06e37765b8bdbe58849ffff742aaeb415d9be3f669c85c94e1473ccb6bd5b91127646379cfc8e2117b7d06b31ac5d7c92f968c8b1370d23404abc2179b4323dc5e24b1cd04db6516f86f4f0dd8d6d995669a1dbac5eabc6fee24d24df41b27dc6f6e0fe48346e02471702eed1ea515412b2aa6688c3580ed31396ec52d1754f37d24cffc9a5fd3d412ec8b19cbfc8f9314aaa671d6666c4b434f4c9ddb48d7928f04b0229ffed35b6b1117cfdda7ce0927b63da09b249173fc9cabcf915ed27e8f7f24b92392562b2732148cdc25882cff965e05e18fddfd0f6994a76d2389c9612fe21bdb085c19ce9db4048d53dc26b8adf140e1912b37a2c8764ad91d5527d7)
(br 173
(pk 0 0 0x0)
(br 202
(pk 9 30 0x6799afbdfab6962764696283823a58898613f3eeeb20faec7fe3266fbd89dfe67dc88375fee0b513ffe57e37f186c6b0decf769ff1e472ab9211edfc7504e7963f88a125c6b6780cce5b4edaeb1d8f10b88796c261bfee7fff5137c7f7ff983bebbd81dff8deabc98a5b705d1a1bfe79a75888eb35e6b29576a0b3ce64396471ec8eff5b9bee42dfdc6e48e114f6fd5338c4e61bb105a48fc637782c78ac593f387f04760d962554718a49c28567aeb77f1beca2dfce5ba166878d8bad648e74eb496364c8e656786ffc49f73f86c7ec9b4c7443243089bcecd23825fdd27fc7fb704e32878a5f31d7bd0b49866bfcbe5b00ff74192e127e28b94ca55cd7fa1e136e8c51ad933e48a096f1e736591cfeb167877dba1e6567a7ac9a3cfebf23bfd9612b169a5506c6df596937)
(pk 8 22 0x4782ea504ab10988a1efe17eb98d93271d77b0b19d63f73e4f91b373ee3f4ae90b1eb94b9351254ad6458a97ac7fd84f382aac642371237c932dff779c2eeb7287e22e6fe1a4ed23f0ae0c6867bf230cff7e7c8e2e85cd84dd64258934fcd8d0f0d90ff9930fdca7f1163213ee3647b73ae75d260b0a8e519de6a24b76baea893f888e4e75c488d74324da42a122b758d88978244b894fc2db6d876233afda7304ddcfbbdf43c399f91077f7758ba4753cfb9facb4ffc728bd08dfb73ae46a559a3fb7ccaf662cfe367dceb910b049ee0c9))))))
(br 182
(pk 0 0 0x0)
(br 156
(br 173
(pk 9 24 0x365906fb472855644583d6e03cacab7a15d1fb8fbf5c1256d207a0a8a5c2bd7b3409927e4975c7e2e64ce23b0663c0ca4b265d003c7ade394baff76a7a6e24bee6baaf0bb4d6e953a2b09af50472f59fe848364127e5b745be5aa4b949256f79bfd73ae37c480c2964df028bf594f590505bad0508b62a15a09caaeed8e51b0f9ec3a0eaf48279ef16abc1aac44a2e395c40d0bfb82f440b1adf718aeecf5504affad25447683da06b171e0e55b23a091af390f5862e77e8848b76415cf2b97a3e06a8bacafa47302b942b2431395246c4705ed07b7ce617694f5d6575e8d0c5d0d827b42a0ba10edec560c813d7f387c693a93f71ec2ea242d20b04fd4904eb16e086efbd159210a0b1056c2e0bbd16f3d0f3efef62c894f5b652118d6e125de7fba5596264061181bdab2bf709cbcbd73b42b79feebf5b893ca378f03cf3a9e52920d1277e1247a275cb78485cd0eb8b84afc0f1bfdd2a4747b34e56ee523ce5cc53c6b5199eda82e15b85db7851144f1849a4bbde76159b)
(br 177
(pk 8 23 0x246e7c897453f794496c23390340affae2df3259835808b87d45a4ad513cb7d72b3af77c01eb91ce4233993206a45ab05e08e1cd8f0b67e1344cd7084646adb1acb6f91fc18cda7a0cec5b77e52bbe3b32a0ca3560775407c1d7fe5184a7e93495aac65d569a3e894f119491b9a0ebab93a79ac05edb13624f596041753c76b122b349a2cc495893295fbdf8c6e49e0452f3aae88cff53f12b54ab8d641663ead2698f0f82ea477c3f723c138c54372f)
(pk 9 25 0x53c729f73f29f54bbc163173892a5fa68ef175930bab9db3b1f38dd62f1dbae574923bcec9d512334fe89db229db38e69cd77ccfbce4687f064725c23422a89447bf13c219f5702208682e3c3f0f98eabb4e14747b48ebcf6491e5e824e18ec44b413f09174e118c5c6b27cfd44235ffc8aa67c03a882d057eeb13e70d7241766b26e531b92c72c6e3932d9a1bc6119c5251c1bb7419065ed55139b85db00737136edc9f05c7824b120c5cfce5643f82c999b7e00f9645078cc8c5930def94de72994565b39b7104363c9f01ecbd266848d68f713cd8d1e4739370e53f921231285be14e2cab1eabd7e12097581eb362123abc2cb334dcf9b72fdbe4f562f90bfb8e1831b816b7bf091ad247e5f6632cfbd3dd72544df91e4a4d3bcbfed79c498c507ea79ba8f81ffbad8ed127de3e887764ebc9126ae0b1be0a9d91c5b2684b4c2bd7768fbf5c90de3c832b255a746a88e3329ebb5db7dc8d0111cdcd37115aca482f342d81e8f0953ce46b23d13bd6a553ef77126d70dba9de1f05f59d76425e923f5fc237cfb9d7f7da64f7fac6fab9cad5da7e2381adf2bb847e1b1d84c1ab)))
(pk 9 28 0x327564f6cc6f7ef3a0e8f17452b358e68375edfb16022ebccb683ba87da46646b55bf9665f865c4b62334de3c13d642f3b16ce097783e9f750df48071f08040d0927acf62ab79dd4fc7f9236aa2e1bc230599c2ad283aa8baf392e62c7c96956c9acaec8596579ead8cca4956e227a41d8dfb16f3a5a0b0a8461f49b316d36a4d2b2fe32641d9b2c05a5667ad971990f8b6a402fe03936c98b6a4ed1f41c2eeb598a6aba82da41269d8a5ad2ea1f29c7c23840b537b1e1480ad4ff3d12c2a298f31d587d249cf384ef289afe3c5d5e78f3beb8974d8b6a566f3511bb7c2909c257f311fb2dc210868b97b6629ab0fc2c279232681d4a4d52cd7a332bb246c9aa8ed56240bcdf5ebbcc6f4f04896d2b190af70a8193b4963aeeb9e93eaa4b92337e6d8cff7e3192e9e879a53c5578dfc5937e775388b1127170b16f3aaf213fba93eb2933847d2419389e35a55a51e248c93eb9b32625e701799fdf2eb854ec9b04825ae3fac4c4230fcf5f60d4927dfb6923024934feb62c2a764f7ce4f7197edf04a4b8d98bdcceaa1bc2364de73293efb63b31fcdc4a0d0fbaa49be713320f))))))))
(br 156
(br 145
(br 159
(pk 7 25 0x3bb3055bd233235a42366b2ce672c9aac069b02aba2784e3f494bbe4ed798956f219a84e5d0de122753c76cd25c5ea41ab78461f8a824eecb5b8e6be3e877b176cd71c855fac80dc4526d)
(br 161
(pk 8 27 0xb31b9e5643e025e553c80fc8af4a8881a3de93982e6806af6734aaac463d140d1187b2f2127a16dc2f834dcf2d27d207069e5246b1f46f35084287c8ab626a14da599f964f2ab1ac7d3b0fc9c1cda66e254d63d7eff1b4b6f31d8fcf7d6cf07f662a2cc7959abd2be672213a62cf3b1752f114b604b251705d6798f23cfa1f83ea7acd986f1b5cca3cedbe0de6a3b1257)
(br 164
(pk 8 29 0x126f8acabed66d8ebccfdfe1fdb8f645925ae5985dd71d7fd8962f3b209731c82cda2ccfc8845d742598df3f968b32175c2a3a3b0bafdbf964a938823b7b02c94f2738f1be060192d179b14f735bdfe3eadc0546b21737b1ebaa0b35cca5f1d234ef2d99311b364aa30fc3565a43b7926ffcb1b70fe4937961fa91c225086f00a4b49947d4d9382e308d0d1956d6913b1a89681ccfbce77afc02e5c942252fec45b79969e61776d6e4751b4ac44c7c9cea336bd59bade6ebbb615017f81803270fecc2e01db84dbcd304bf96902b4cb79fcdb4cbcce9a7e50d7625b02f6c0a055612c59702d6d62c7d28de955d605925f950299a13216fd249b0579acbb6cc84b6ed80974f98f0dadc2e6ff7)
(pk 9 35 0x5dbeb7177946d79c7d43d77c2333e75fc8552d12a55d705c7cd5d51ac7d29ee2ed2afee478533f6206f0a11adc5d33e3ea3d5c6fbaee59e1be17b120b976b3dd713beea4522982cf02f67305cb14b46f7e7be080d6f39bb4bf364785d0732ecc7b027237cddf72f04a6d66cf37c4dd8acc26a9625b82839cc076d91e577dceb55d57985fa453da468e72ce6769e416148f15f6e82299b01ac4df3b0dce205efec56f3980a097c067213a95df09ced6e8fbb9d72b898b775a4a6dd71256d4a0e7914897b2c74846a8c79debd76a54dce61ec5d9a5bcf2f9c4061b59eb7798ddcf08cb011dbd7f79d754d206c140e67dc2879e63c06594dccdb715f3c46b8bd97cdf099cc5e84055fff1d14a6c20bcedf04e6aee95523eaef92e9b1c42adc766979bae3bb3156df024d9580b5bfc96dcdbce286bbeb5292dbabde558a8d79526f48fbf715f3cb6dd73ae2fda0a9d7d24e695b9bbd8e9f897196e476cf5f8439b1705d491))))
(br 151
(br 167
(br 186
(pk 8 19 0x2ee6ce65fbb5edaf329da56ea5b2f8573a9198588f26426735d8ec7fa4348f2f82914563f5f846ed2500cb9d6ccf80c8e9b0b2ee7c6b8c38b08cfac3ca4b129db21caedcf636902d7ea6de16ce48b7947e7de6c72a39ec185f121b26b087292eded79cc0d35c93b25512d08e7ed7915ce66523a6cc77e39835ec30dd82642a405deefce6433504f34e6f6462dda07758e9ef4dfdc7b48ccf7284d5639a1108531abf08ab46729d99a3f7d84f35e3291ce8ccaaf99b319aff91d9c45cc64e573f1deb144e1d2b7dd35b224cf290a91)
(pk 8 27 0xec745ce476ed05559610e52b9cdda9bf7818996357543c1a76b5c030af3ed3243f0d4f2bf124566a18406261d8063f63541d9a8ca8d565f4d44cd98354f75e832bf12c26797382a55220aff5f9281739acd8c0ede0ec2e9b4781b1bb4b097f649722bb6730512cb217573d8356f44fc9848ca153944a3f3cbb59e17e069f8bb4ad795fe5ec57bbe5588ced393a5fbb5cfaad46b33944977a5e53ac92e43e22398f1ec5413da0fbf2b6d2f28e53aa4cf032f9cc3a24624759d678af77dc2797688dea4509733848b1dae5750656af6d23ffe4547dffd9422d662639c788a10862ff1977f717065663a7280de5264ab1169716ede5f9e414f6d2735bec8ef1d93e0c846b7a075984599f186fcf29155b34cf0325ce79371))
(br 125
(pk 6 17 0x13ef725fe0b521edc43e4a81c65f18c4a4cd46b8fcbc3b72215320f1eea6bc7ef21ee0e8f1b4f3a42c27e74ea36aac0c3db89cdcfbfd6f53c263a03148157)
(br 118
(pk 8 28 0x2ac59b99ac02362f00e7ec98a68d26b9a15552398d62cd7102acd5dfb12ae349b3694d3cf5598ed5da29633eb09e76de852e3664f99a9f9350fd480e3e6cddad285caa730179ccf82f1962aaa7842c71ac8b92e69e959e15669480df88a5e290d78cedec02eef012975b4bc2b36667c197b234039c423b15bc7476bf17e58f6027c85ec55cfbaccaffe0d60bf082ec98133c359ffcbd82ef9aa7686b5fd892e2ea8b0a9ce9e01571c2f60284bf2f1d7fadf36290a89884f6bf1d95c2ca5c426b0ba91f9c4f3622189e2919911601d77c9aea92218469a914768d0165880eeb7f97b55b096226921752265f77cade45308a72c5b15176ec1d0d8cbb29705baeec043fb338ba94c3f572ee6cabc5c378526a52ea11a0eb2cb70bfc172f0a9ed5576426d)
(br 159
(pk 0 0 0x0)
(br 216
(pk 6 14 0x1c4845dc229013f7b149f49b0a3980d984c017b0be58159b1d9c45e06499a8029aaddbc9b5e84d932b82f3e3c9d)
(pk 9 30 0x10038ceda89e48cb0a4914fecc3de73d3ecd26a8edec7117792f6bd18b7b235970703494ff1db8445245446a5a89e924b522f426cb523f3a148358caeff17ac50dac8f72503b8b2c4c80904feb01bd620f8fde3a0181c4a005ee6ef42b7e1cf660245855a7861bd01125cbf7d6da7a2f3b70d98b3f97f888e8861546f3e3fd49f4cfb78b7a95e818a4da037ada6155911aa91b4beb780eac1f426725857e7eeb43d038946166b4aa8da2f65b265211b562da13111d39b35fe3e948c362bb9a8b3d2140b84b2c435ed7e2f05e5a5855507b33b4f75627a066c64e6a9b7c9320f8a885628a632acd8fd563d9d8bc26611562e3b4d56659601a7a3dcb39b098bfee22ff0066cda5702a2e05ead9a32ed7dded8d4457e5f521fb3e022981ce6ff17b4a1fabb2c4a797116158be52d3d8548a266eceb49013c82d641a9ccae9b214b562143689b35b7838896ed25d566022e740ba12aafeed360d58c04c7d45d05b1a9e40c0a924202bbe5880a9678065f1526f1806acbf9a9627655b99565e013f3eeb171598d2f7a6ac7c258b9be4e239df9f73f5d8bc76f6975b))))))
(br 194
(pk 0 0 0x0)
(br 175
(br 174
(br 164
(pk 7 23 0xab395bb953d76d7e53e68ac15fe27a76b725c152afffbb4c7d3fd9a0a3b3614faa76025be491015576f0949392c202225e1572aa78291395de3e84de57bc971268d51bfd9a1cb19bf0eaabcbb653c75343a4b00c93cb6ed3f7f93ee3b1f56628cfee279b3ce329c04e555b99b08070117)
(pk 9 29 0x878ea83fa4f292c598e086c1fa36bcf9f375ba9ca2f2b86b1be1536b53342ef92cec45851a9c99a12b10a05f3409676e751b1233b9bf8dec4183aaba8c28c834f22595d26de0afe7c34a2c49e5ef4a82f54620126ded05c66ea011f16366e68f7c61edf38fcc9e9595c5ed2920d73c51c663d2a35f349f65f4da09c8371ba8bce53ca4bace8f75633cd2d886c8a723bbd9be3e46b5a83324692eb69511745e73057b9b5bc2e575597cfa0bea28f7fbb343bef794fdf4da2817a27d39937f6ff51e37587176d599233d291abf3c863ebf76bdd63baad193d874354675b95e521872bca953d9e4aefb21bbc421fc547b09f725946791f48c86a4c0b6892e7b2d9e4579612ba3282277595fc9d675e91593208bd71957acbe25a09cc773e58fedb2eb355a8cfbc64e5b78f272a8c773cbb9de7931e6b3ceb6f119a432b336d421ab8c7f741394e967de25fc6449d52a2b92208faf2ade7bc60f70332cc4b1650cb12bd1955b3ce56fd383d8045df686a39b2884cf4559bb30d0ca7ab62515395d6f05a7457bbfe504fd8d7a4de4e7c756f3c92c9b5f5be326facbbe637b47b97cae0afb86cfaab179ca93da6791))
(br 186
(br 167
(pk 8 23 0x3e5ed507b9de10dae15fd0facdf2dfa5e51d8681a48d2b8d4779f63ef78581f06fdf528adf0386179289beeb498f259bad57383a2a3ce941258f206f59e6df5fa1e37dce6b8964a7c835d6a312f3cb375f099e5f90c21b9c484a45da517c9e42c261ea757da5454793ab7b84769f691dbc32eb09e43b77c4ae6a315de3bf9f309fb2e599843a8d4cdcf2ef82de99a2a277efc73f7889c63efac7d95f447676b99f3ef3f7d459b762ee89580debc59da48df6431615737d8c9b5d9d054f22bdce4f9769bb797bc2277c3b30b34797eede1ddf9cc488a9)
(br 159
(pk 7 21 0x2de7df6cef12b793e5be32de6f0c30fb32cd1a1d852a9a4ea08fa970565436ea0e9dd2b362df6ec6cf8f31decc8d7308d524a184efbb3ecb704af71a6f1f46295aa097384e1943dd64fba9e7a4eda81ccf895c4522779)
(pk 9 27 0x439b013cbcc5b4e2730a9613b683e2d1f15279c451df2a021b521538b9f4d8b0a5f18142d0bebc9b29eb0c29f319d4c2b73eea4e273bf1174b8c2ecd76c4e020bcb59e66b98614b97ef263b7129c7b45ef64f44ebd79c6642ed97b7830e31a5fba6c0a771db356e2d75864270c22d5f29ebb9d0b08b808c23af3388ed6f065be1a57594896ae2f3999f7690aef82d308eef66f92e9b1493adc76173e8b63944514fab8c144b67bd8e504094f358772ae3eb0affb868b616ef4045bcf62dcfe3349d02a5bc0a4f7bf1a54bdabcf898eab5ea2d04d0cef24ccf3a258dfd2522bf31ed4585837f7fb026dbd86e300e2b38bec5a0598dec9d7abf79865ede93ce72286c3474a415578c5a6631231adec5e7289c7486a8610b3efde87867bde37dade1de08c4a4610da1ef792cabf71589048a4358bbcc34431380955cc5eb7ed03eb7afc8d0b511eeab3dd6522b2fa1e711a19afc3661a54afc3095b09eb797fe705cfbf766a9e7ddeaddd6710615b9cd2a7b2b9cedf12cf25eec4d9291)))
(br 190
(pk 9 27 0x12c13dc766f60dfc9caea255b97d9e3e8b83206c46a79f34823681decf23aeb8def2fec2232f6096fa3ddfe7353dd6455ba93acdfab3e4b324ade8f717f384cb3ff0df170582b9037acc66b0139f8cdf1cb94fa253c805854912a8c262f171adae391e5cb561bfb08ece6eb17556a66a069e419e30da3225395d5ed7a12bf66915f733485245eb77cbac566b8a7ee5f0a3a05ed2ccd5adff605d9ef60d8da0bfdc299bc23aae2dcf6167293e2f7ca48da4512bad05d49c571c45cf2fba482c4a72ba97c3ca5424164dc645394a42b34756e2d1255625299a8d64d49c9f75221f61709cf511b54660ae1754de95c62702d4b5ee4f47b9ca45492955bee3ab79b3ad04f65b19f36172ee5dc49433ac0e133e5c412df1b44ef327c59fcb93ce31131accacdae06932636793e12926badc2a2f3b05ae7d775df798da1b2da544aea792a65d64292728bc28df178ee6a2de4b9ed36a20b35cbe35856cc2f0a7d1667679093d86c16a24ba6cd705ab0daae77)
(br 196
(pk 7 25 0x1f63ec5fe577dc28c8997bc759e01c615b8ee530e7b329684bace71aef68bc69c7d37c775d88fc8fbd85c94777c6102dbadee2631524c39fb25801e9d482f52cf79ca6b718494a7793ec72e252584f2b78559f4d419)
(br 198
(br 176
(pk 9 28 0x5c0aa9399cba94d47ccb3fb2bc5d27db08f61ae13cbae31d02ecdb3a7aef8f917a98914a4ad4e497668bce63dfdcd662f3cbd0658d9a131ac9f7f8eab817b362c1939495296f94d77cae4315d9e4b85c36733e8f7fddaf27c560cbb41a53bb3add4e73a8a8e9394f5f16c88df598897d6a2ff6d588c529a493e0ca9112f9be277525c7d79cda1d31b99141a2479ea798dc8fab5112b9dc2c3042ea90a9a7ad765173054b0aedd6d8525a7a83ee375bd98c2a77155610a8eeeb39e7846c11dc9739bee237189032067a8869215d2419eae7598af2d31893e7d2784ea9f2efb9336e7a1ae898c434959a5a9e8af7ef94b3dbe291f7c35d50f3cb4c64e12b33d8c4aecf2911d6f7f7f93ca297bced7b66cf4ae5f55b4854777ddcb4e14f3a1df07069dd9e8c99f4911b3558f6cc5319ac5dfb3ed28cd2efb4f43b9395c2ebbb7)
(pk 8 28 0x3d83b70d3a923446b9ad2ade4d0d9f2771cb46a78145a732cd2e631dc9c3b6305ed1794e44a737c454f25c2a6d0eea61d8296113d59d64567b4bee690af95d412823af79be51e32b98c5a15ff77c4778e853ef2d31de8e51f7c62d35fc905f71adf6f795ffcd2835629f6635c8272a92bd382b7afb86c6b9288d449cf868e52b037b4f9cf5b88d0d905541984a8906af51b36cc3f8c1537d048d678aa13678fce31a37abd9a41a469cf98a465f79ccfa7a75c917d988d59ec237c974f56e7d1de45f1390ee9e59de92d5710d664b35b851459dd59dc0d094937c7d73ea755af5d4da2e111d95c2c2e5fba8cf2121151a3b2b93e1a1db7ce61cbf7a78a4860685043051776f51ca46e914ddf05b6f79c975b94eec19))
(pk 8 22 0x7fa54e5175bd9ebbe0b4ef39fe42aa2db353ec0d9aa8c5b4fb7b5bb3ddb367df845e0da898df76350569c7282fd9f6919d6fb9d27df7c96dbc78b854884176f9dc4b4a5ec9f1d79cfbc955bfdd6730d9ca2479e3bd3c1deb246b78f6df7686d6e3b9ae0b1926cffa729d2805a70e9dc2aab51d3a9e3bfc8c43b8d8f79e1e354a4eb920e9dede29edfb27cef26e6ae42152d2c61b3cc556ea61431789b7c97a162eab057fd3b4a1b31a98eecf122ae6a3b91))))))
(br 135
(pk 9 26 0xd282acc8a659b8171963ef289ac3763b72cd1f3505c6f13c7cadd2d17433e64f8b6a72c22318e894acb902b62175719a45170be6894e53c98de624b633e0f3cfe47d5d80f3885b108dcd0226d8b38fcd7c8d67291414378ba8e22816c7a96f07008298bee550b80ab80f395c8cbbd3743d37d3c04ca92ad2aae7b139061b1c6cd20ab8bcc6126e558dcae047253babad071aed3553c07de06b18bda5efcb1ce2a00850a85cf2836e538e70d5bb4855350b89655839d4c5ae588dfca2c4610de8385596316ba5a02a4c61505429488d7223cd4eb63f32a9b8f2868965204aa9f2ed662512d074d5ce29b225c4af255f5a2c55228bcae1bc0f59ba194ca3cea6275472af3413074de0137d3bf1660d4b44b62eaf3b4a75264b1120a9acf9bf0b82e8a0bb1db94ee4b7396966d58c624dc63a7c796604f90b8be6a77)
(br 123
(pk 9 26 0x1bf1f362d7a51169deb2cf4644a33d1a92c7246a154d5622b17bc98d5ce0aafc7d758bd4856cd4ab5e2f7585dd799017ea8c94aecef15ac25f8a8e7a34e0158aca7ccd0369d649a4fbad260f2d77befd7a3715aca6a4ae3270e7b12c7ac564f961d20175855a4e7514aac89c9aa74645766068af76bad4ebb2693fcf87116aece769bac53fe356ea0c8f8cf668b95ceb8ca41452769a9097ee417e7c15e9a98edc2d51cda79db0efee5bd5a6c1772395bd98769aac69c54a758bc8e4a2e205b121097ac59ac4cb8b98c9659ac25fa9cb2f4bfa26f545f81246bb2ac5c5d14f16b96350af12f3e34b9b660dbde55ab9d99f8b0ba0efdb659f6c697a939a435097aca78087d5601dd63cebce5f26e0edcb3403b4a5fa91a5abb121289ba6a00748f1d384f6e0173e5704012f16605af10d6eaac99ef8baac02839f4844d4bdcbac739471d38071675015b8ec7d179b8b76bc47c766ab7589908de5213962c1ad3cae53daf273b84a4d5e4e712c3e2f7589d54a22b373cedc37cf05d5548bf291796945ef1b92af78571a5a534e5163512f48c7457a77a320255a785e163091a15b33ada4f22b1859e1b8b91a259262539c2a5307e1)
(br 155
(pk 9 27 0x69bd27c2576a2d4451eb653bde7129e426d88d9a654197d3d56e1b92a3b02a5471b1c63cb9efca2a79c749637675b72c716572c548d2f3632398fadf832bacd9ceb3bf89e5896d0cbcd56e525fe2c5c17abcd3095cdbfc69a95d256e1754acd5781311627cd5886cdbf235076595c174d42a9eb721598a89e855a77e739c414bfa70af3eadc565209b308d57a280f71b0d4aa8d4f129de4f96d64a7e926b9a53caf0a9676ef39daf234d8bcac63b4ab3597d44dd9c1c79c2dd8155c3b389634ea6fc86db2ccc639c5c499cf62ab0adfbce4d8de11816ec175717b8d094f213ca4994bfeb522ed9b7f6e016c576ab6695cca388ab16b32cedd977e161b1524f80e26cdc9bb33b26d624dd3f489512d8a9e8c909e66b541f2ab46c52d239de12bc99564b606c496d67d60592c75a193357500ac5ae00b5d5c522e49078ecb1bb1e74936ea6e1ddb89540eaab365b4c1eeb71d89048ef34538ed4f5b85ea9b86f07162241e40e39c2c6d82b77949af0f154dfa815952cedb7953deb0dc7c83bae90d8ea36cd2694bce3e1)
(pk 9 26 0x1d73c1582aa45208d99e1b7966a544e838b6e548e89e1bc859e82eb0bb34e63b12679cc7653f64aafc190d84602a35e9d762410b5f2a44ee2709c9c41a020f05ce2771a5007f9215b6abd2af382388125d86c155490bacdf603a934a06aed73eb6e09582a7715c9c3bb5da5351322d509a6c4b1572c4776bbb446b935f9e511942cd4a36d9ac2bdf9f68bdb00a6b013c8ad2897bccf792b8966b89969e102af93bbcca5db5dadb158b095da4f3c22665a6539829aecd185a5238fa587ac72a5a5356bdc267c8d0566c4c8bd767615c8c8c22a46bb7addb19fd6e289e264b099a841e05007fdf02dfdfd29c22e1bc58fc9cef7833695c5352d5da721874a58d9a5a0ccb3169c22e9a861bf4720b867b82549c3db04afce27d3e5c2e670e68e23588fc2fb1f52d03d082a763e67bac5c2ae2cc4bee6f1d38794cdd29445c175858b17a6b0966d882945c9fbe7be77c64da098fae9a753c0596b737))))))))
(br 164
(br 151
(br 182
(br 183
(pk 8 25 0x1f8ce37aa8b0b9cc8cba2b0a92aeb158662995fbfdcc8589256d65c5f591704db63a5ef3e2ef8fd5692ed92e2b0a4e471af2709fcee40fc2c3c766513a4f05bfcbe3a3c42a13395306f1db94264edbbe72e644effc5ac40a55829fb859a4f7ca019b4261562cb23a4e497284472d9beb1139cbd802f605b9099be4bbb63cd79afe7c8503b9911649390201030fc4c01dcc675f08b10ebce884262a11609422b0b1db250f09319e350148bb1029656c562f8fe279be73e22ce9cc9e1f80f3cb337e218f7f)
(pk 9 31 0x76eda906f09ab64d9a150e4ed925cc9993729cbd864de576c4ea5ed6663b7a3977c7b9e85e209d5617918e58dbe53850be2e7714f9c0bb3cb2f2d249f256c8ecd05c9acb1971d99404df1276da9ecabd2b8c0ef197fcf6d82449f685aa80a2e4e33e0b5b6b5794774e6d05439177b055f94f6f8f0e53b1849ef6c266706416c43b5f99de516c2476275e84c56793382c08df0ca3c72d385566b17f0757a81d2591ac5aad7894a4566ba3ffc3f01aac0a7d491e2529eb1acd9a1347854e476ff3fa990805a955a733efed2eb13b1aa962f68e3b69a48f1098267f69a9e838f1fd097ced213f09e7a1fd58fe04021fadb9427b78f79a031fc28ee068f10b9e4430f1617942762674912885fd6f72633185996c642fed33b7ca3f8de593b0893886db3b428bf7f17016b75614e17da3b6bc4991bd9b40ac652f2ff8b2feb17fa3ce4e55373))
(br 186
(br 167
(pk 7 23 0x251645414b3e15aab4e622317c2b2b31ea11e4c57e5daac14e667d7e8e5dd19767cc18c25267c975f91f2619f51b9172fcff42b224b27dccef7dfa541af682c7fd208d6c2e12f3c1576d5157c31e12d9f904897ac185ceb27dfa1d181752f2b98e68f15da9c235a7b76ad11c75f0b98ad5b8dec0afbacc4585ccfaad060bd93b)
(pk 9 35 0xa4e764c613857e0242f382ccc886b2e12ca937ce68323bb6143324c890a816cc731bcaa737f5594d1ec6fb954a33bd6813c8ce6223bbfcad09da98f4ce1bb166775b166261e293123de80f5ccf366c8c6655652fb938535a3b823a36984dfecf8118a8042814eebf2f156b5f2bb178ee47d58a51a2912095dbeec74631239dbc9bff163ac4b35c7d557f85e97128f3b0fe1cd6dfe3b238b60a135902c5badcfd99dd762576c2aad723cf6652bd178b82ebf7dd0630ab40455bd2f7e467d57dce45c7fed8b69e476fe6fc5fde9160903665fad82412524764c5c05e71844a0b338fa792d8ad6445a55af1dc54aa4e550bb3e5e85c236f4b612771161adf70de1708d65db1166f855af5df1f4f7d7aa2d6a5b6347df9549caaa6ac76aa9fddb0156a3d23318597f27c9dc4e430090aac80e79ccf6cc8e018f0d672cf01ca5cc17bb19706fb93577daf1da3bdcc6225a6cc6789c6cd1e21599d4f66ad47d3fa398c9c4a91ca7b4f7cca87af44ea2d6ac75600b3bacef6cbb49e59310e3c01eef847f2f7b))
(br 190
(pk 9 31 0x7f49e7ca935cca46a3c7844ebd18a3dd9a01d4f098ebfc139df95b7f0d8d6cf26af4971b5fe8452788ab7f2509535f68ebfc483ecf6d4215b25cfe138cab033f238e6720323b3426311d7fe5a3c1d23b9bcec989409834ceaf13958efbca0cccf8dab56342cd7ef8948ec9bf9dc2943f70ff960b64e4bd59cc539c43599e52477390db3f9fdbc1cd99ecfbe46ab6ff2c21b448192564d9a4725cec098ee77bacf221a8d247d39435a32c35dab27686731584f1140ef3a4849fc7d128b873965e759fe1eb84622865a18773de7227f68775a1e393128fbb06b52a31991851e3b1b56445a9eed80d930ab348e3b92e7b08fda3b5aa3eec36bf874bc2f7e17be412b2fce218a1b26529714a48fc4364c4e3b8912e419fdfa3c9239c98b84317ab4bf3f7f3fc17252c2f7c1df2ecc59b912ffe1fbfa3c9a3bab5085e3ba385)
(pk 9 30 0x1551ab24bb3462368fce6ff19c288dbb10fe333bc233108de0b0cecaf20967b94b5c65c256331df469198423d6350d4790de3cd9be27383d1b4fe8d1899ccef86d836e8c7382c944212b3a91763d05e351084428bdfe4d058c6071f13bc541df254e54e4d35d9ce7132b30b6894fc3f8306fb7c95b02473ddcd39357e4b82e4c42522f5d984aa3bf26118b6cb9232e56d986f28cfc1aafc5c3cb164182c91e6c9cfe46d0e9f85d6f10850c29788d1615277aef99f39acd8c2ee46f1c98745e0acb3964c2c9c5208c28d6177dddb39886b4bb3696f3fb65c9acd2de6b0b89ccf3a758db613f07ea414ec1da90652443774e2ac5e468db21816422192fb8a1ab42e47b33ff26293b60b3f8c5931431b476155a39d988617cb0e7421f9b45e475d88e2f21b2c8d11a3794f931e37e24213b5ce243f3697ff21723ac8165e02c4dd96cedaa3c42606433b9c7a475946843552632e3be07bd))))
(br 145
(br 161
(pk 9 28 0xb256a16986e77828957a270b82c880d559badce5e612738442ebcbd954653d0885422eb344f6ceac430de48485c42e702e9b98b70a0b3ca4f9c421173c72b40ae46e5963bc810dc168c4b5fdfe1763ac56c0ac702bfac49688efc8f1ccadb979ce7679f4761feb454146ca25ad79adb7fade4b8ba125b5f8fa151db1ce6ad6695eb1e63ce4bdf13af4ce0b0f491afdfca3375b6113eb4d3d1d9f8312d86f43c2ed19e6ef246399687e8d699595b87f6f1b98cdcc8c742375befcb27d7f08405fe3c557f1fadeb77f855662e1297e7e7639b1074dd6eb11fcf5be28cdf7f82d9a28c28bbca73c70992e72374f42a42d309758ecda59855a5ac988b1f5fccfb4c77895a62adf336b4e710c15ebb1249e75af3b4c2e0476095be3b72013f04e7b1c4e1f42bd8e63f0f54612b7a7a3b53)
(pk 9 38 0x3fb8b12b42d3cca2df0af426a92655d6828f7f81437a7994b3f90f5233066118f133e309d79c2785feeb9b11cfe2684df00e3fb5c0a057fbce7f13be25b6bd93f9769ccd31eeb5937d4667c7d09bf26c956f1d946769ace103aa6fd246133eb6c7f033bc6c41a12578cdfc84cab5a768778527b4a8d5a9212bd069956dbcc9237220373032924a845f89cfeb1598ff5a1230b5e2539a1cd1480e1db200eaad7a71fd4c2ccfe9b2cc4a0d4912c224e5e89d644a955f0deb4abfcda61413d7bac376f896915b17efea6750ade3b66a8f2c22951526c5cad09be9c370ab112d50a5e53b969502cd854df7fa100e56d195aa617720d61ac5d59ab4565bfb9cc450854d74a9cade3e8ec2e6f8125a6d2aa6c04a63e828ddf700e17b70e80d277dca766bd0df3a04fba343a4a1259d69faaccd0a9ccd74aacd7e29478dc287fed3f107262e58f6cf3eb2b7fce5af196254c6d1b0ad29ed0b8559aeb1e786c4059626536bf5b8fc76f60774e01ec4173bca41788dfbf2d8baedbf94f9a2765aefbfd6e36bce8f05298fc73ac84e0ae64de270569949f895feb71b47f9b0fd4dd68f2a889bea7bad1e1253bf02e5854368404f6abc7))
(br 163
(br 141
(pk 9 33 0x1e6848796f19743d241b64b0e8645285de2da2102552c37a67a4957da2f75927cc3f259e5292e8a68f5e6e3747cd4f56f16d09a91162eaeef39cadb39854763b8e8b0aace44a42f39f94c372f64cab1e291f9cbfa3482ff2de2eb6c7e7379c2a3b3f84eec1ccfc523137d78bce5540c3e225bbddad7bca55aaa34ebe86552f3ad263b7e3243f2b379bc66d53b435d5bce251dc147adb29854e67f178e67477168191a6085d4679550d66be08e995deeb7dc768d08c375dbcdd60408b52eb373eff6cbb530dcbc2aff39b12ec5272bb1ddfc2d0de9bcfa0b42e8f75bd8771f8ed20b38cf1e31743759bbcce7093f393af2ae8c0dd20b0dc7779124dd9754f3154cd3f5293c7747877e861ff585d65b90ffee6e1f8ee0449cf3b07f9a02b155e738eca673feef0090476ff158e8fbfd63f37ed99e1966b4694808af8f3f8bab6c7d0a8e94c0666fdc562d32c5c821de3cbd2b2c45c3b87b8ba3b75a4bdd982e1b837779d88d6ed6f490ba34ed317c42311a06236ac73fe3bce5fea2030b84c17d7d988d2f0a9af4200e067fe17129fc5e73db2f4067e557ba7)
(br 121
(pk 8 23 0x1cf837cf2fa4f1d5baee3f91d08acf38cbbbcc6e81c96cb3c89435a10a865c5cbb9dadd25d6535b6ef822ee4bbb0dc244abb0dffe2f0184d61aeadd679b10545a930482e4845ef606101b10943d1912d1aaf5b8ad1e5317aee7b9bc42199cd47b16670b44a72eb09491d6cf5f3723cbdfe75d1837d267390b59367bce7909490b8afa793dd67a64eb3ac8cee55956f6011735c9a03659098d9aeb3b813d6b73b0ee742bd3241ed03b81cdc8c359794c283b62ab53cb4344f47adc5e422b3bfee0915635a10221968fe6e177f85e773f)
(br 175
(pk 5 19 0x4d53c44263e895fd56358ee9bc02e67cd396603cd5b8bca6170fa6eff)
(br 161
(pk 8 32 0x588143d96bd39f1742fb2804e6c613dc6fe0f51df2f2a49aeccdd34ca2e9ca6f43c1621a4aa8959e3b919ce8403fef38339137b25e846c8b4436e12aa8359fe62fbcd8c7524297a7985b636d86bead8ce40d6c8ecdcb3f312adc15e7cd127cc5416b3e8cf366aaa9e11375e8556e2e18b342aa30505892a99c15242d01798e959739c259e5e558055fecd1c6646b33a1e251785d56a3b14b525ecf305f6225fe499e7241ad47566e3de30492f58abd084b3764ce412a3178dfac43491edce7d)
(pk 9 27 0x151ba9ccd5d8884d7aa71ba908d90f6c766130179ccb94fcefbe21fe9ee7057bae9e539b97cfa28ecc04f6f8b902e35aad397879c6464c61af3c459662a2f9f5774f33dfea87fb3d3253f2d64469104e9df119186ef363cf11659dbbaeaac80a4f53bbc045899e6cc24ea9f5e1ad9af60044c45fc7d2542048266e1ea4a8b4d07be61535f961f7c23d5cdc6e8655a2c0dc07342657c78c4cd3a2c4ef14d166b491dd7ebd6e81c3d62d25f2ed91d762bd45a3d34edaf8af3c778f62b5909d98dc5c7f11effaf0b4f6a2eb390b9283d85c5180f548577639eb7bb74e0ef17a35505a491823b66e67de7015dff8c66773ecd75810a4dc7ab70086596aab272150dd1a1700f9d4e67cec93ccd8f59175e62202b76bd4e1426898761194e446eb309b66a7436218fc4edff8fa7b05878d70b8239e4d0bbcac8c4a2e8484eeda65f7075356e1735ecc132f33dc82b17a74de1119e6faa47bd94ffe0acaab)))))
(br 175
(br 167
(pk 7 33 0x3712375895fbe7f82a2156686f3667c87b91db796bc8cdfbb40c1badacc9edab6ce59ac71d511befb974339b7ca09fddb5b430de2f143cb0afcfbed7b86de5997b5d9e51382a13cb2d0eb984ea33559118ee78c97)
(pk 9 29 0x6b1fea8bb024bbac1a66298f1f3ccfd793d7693828733dbfbac05279beb432aa994664aab0438f4803877561a6716de45beb678d625491b18e6f9cd09aec62513b3c6b00ecd1f536ab758900b1c5c72b78df02220de144e18ee408b430a132463b7f028737f79d09d04c3fa15f86f1f491adf13ecc3e47509cda78e721e8ec14f72d31f585a19d75a8d4c39f7f052989d3d091e38e4f4fa1b1d9798f3634df38e7b5bc5e9b09758ef3cee17a4ffb97a17df94837561fc0e69230bc6f15877eb05769365f8dd1bee6e1480d6e2f76c2674973fa6f1f52d5586d9a9b0b8dffc52cd2de04e46ffc9cc5e1d9b0ec5e93547d0a50ec20ded79feac1b9dd57ac370dddbfb8c2d84d733e3fb9179cffc3b3fa7b8ebb1ac1daceacfe5dec235818793700efdf0987691aace53d1f44a425f86fc717e768cd98fe1bd9f1fce7e5776648da450cb082c3787aaa3e96f521bbca48c2132359199f1745e2521fbc4f2ccade032b35e1ded78fab755aef97c5682eb2c29bc76b7e3f9bb6fba99f7493fb5e030bc0afcff2b170a69e2f29809cc8d3db1d918adaf3f938ffdae5))
(pk 9 31 0x7f35d25ca8212ab175db25a256fd45b854f0113aad6ed7d88b7cd11c0e38e1b172d38f16cd66396a278f4909eb079a775bb6136202cf5b9ca9e47e3aa959c2f2a8ce56e3585c1946bb67308d3647e796f8e12a7d886d563fe59ce3940a4928a772be47fcf0155b2d0812fe53b1c5b44583333e2587ad2f3aaf84a73f99f297952dbf76c6d4dadce4a742cb1cc0a8a9f8c01c70ba9ce4ec14785e672171ce3b947d2c69c52371eed29cec5d06d4f2d15ed32f1a42e95638ba3b17bae3cee054ee11d66739230de878557a77194c9d5a8def290a87767c054504bfbbb17f2cc97a6c5b0bb2615c70922b69b4bdeeb5b6aa587cd7e3fa94dfcad576cd421fec45e248f63d39678dbe0ee5e92a361559908fafe0ef2a4a9b11c04762d0b8cdb1c9845a9638ed1b15b92cede3cdf75a9c28eb125b77e8f697693415359622e368658af08485da5da358b45d2c508ed9a93f7)))))
(br 176
(br 163
(br 161
(pk 9 23 0x48f5fa4fe34f590cdc9f39c399af18ba11810f19b99c9f0275a77c2e151fc07cc7e00def5c2f0bac58c48fe445f3fdb86ed32d18f4b16d7a4617f9473963fe3c78dca5a79491f4961ff19ed9e3e9d0faf488dbd372a99c88556e3388c48eaf79ce727a472d5c872daf5962664879d3ecbac8c6e39cfa92392f114b7cc0fa919b8919e1317aaa279e524044339117f79fae0abce4197adda45d2393dc675d234917b332c28c0ac5fc8e738d247f22eb9e65e111719c4806dc28e4eb9d7469d7f2b5ef303546b5eb1ca4c4a3af9e3e27f49a7eec42185d56bdc14e658bfa8c3e0cf19662f1f48e571a46f733e5611748a4698ca198ef4e47f17370dcd3e512a49e65a1fce7183deb8bdd5d64987c4b5788e0aab55e15ec719a432731e5fc19a8cb325e1f6c22f9284a497ab196b9c234dc7e25224b4469d75bcd8cb1475ee4f448888663fb066a34915a7)
(br 119
(pk 7 19 0x7bcc59b68e89df4faf42af3a9df0b2c7a87c5c07e499ceb1aa071add40fcdb248eb3c0f2fd3924ce33e5bca2f899b83f27de3753d96c8d7aa2c6af2a3d068249b7751f25e7f1856223a481e670fa920e3d4b4936649219073bc2e2da6e0bdbb2f3c53d7ba3596ea935603c2d5)
(br 175
(pk 9 33 0x3345d5426aa2f3f998aa331e203628c8336905d9ed2be534e435b095cb1728ba96a2799d07492dccf5619e378b6a969450c06f52922e3eac255c1aef9cc0cf2234b0b180cf8b3c5d0779d27890da43dfef706c3263fb006236c51ee4566d3cbc66a546614307d1544f22a3dd1a2eed8922e8c80b94f383513ce648c378085435c9e24158311b6eab0242f067346556f29ca7d8d80cbe5e6329ee4beab04dea996e79fc854f353394048614f1dee1e61b7d9cef19e3090abf8c6e553279c252783402728bd466e4468a18b8feab835b97406be224059c7de306a4bacf78d9e4b72b0de79cb42bcf33e90e94ffb0976c67a947b8e9cfdb87da3170be2794c177d855ca3ccb4286a33419ca12febdd8cc09e958a5a2f6cb94a2799c336604aaf02862e8d1e22da48cae0cef513c0426a5278259c7f7267bad3ebdcaa1905fed2d253b6f95ee573fbca8f74b5f64b59f66bb3e4edbfb9d3836818a1be56287f5)
(br 210
(br 105
(pk 8 29 0x492b8edbaf58353b6be471b46e03d4cdb5db56f928a686f962992c25f3f88e80f08c2e7208c0cebd25ecb597073e207a0f6e0a4349aabc91f6cbe3a1bcf0dc32ba897b7f167aac7b4a68ddf2155bb16cb24cbd464e89424f2926779bdeeb06d9344a9df0afa8a7b4d3579da4efaf89a07a994e37069942e4674a077984957b94b5467949259a5b6825ed598869293da4ce4efbae7ebc6713dc1e369ca352d24612cc22983bcc0629cb33e4aaf03474ae0aa69f07cbd037c9e1bd24b2924dda67c063086f5b554d3961d2681e0fdeb3d54b71701e2365af70366eaabb86d91e4d695af29de8505c3ea41f4978ac465d2d4f8680d1f07f3da42cf31256d41daf1d06b3fae3)
(br 98
(pk 8 29 0x29e33b4f1f545a8aac5e15292fbaac575bde9bc3eca6ede46eb46646ab6c16dc651f538c7f67d83f6283c4d22c39f4b294f5798dc8a7c7ef01fd68e11a10f19d1966f79ce5965ef53cc797a4a1d268350975a8a9e15b2ca4bea7cdece03c07c7a7c316de27424b7251f46e2369dd5568a238e72b32bb4a623f597dca59bdef376991a9c6d26e305f6ea5a4ce4f97ccb9e09307a0e652995c5ecb4d3fa484ac57bcce729680c2abdc4d450553f5c7432f73fe4fbe9163f3d724819d77f06fa5e579cae03398f02b3edca767d5e5324d599e2a58928f2155b84a49cf505f2cea9f83)
(pk 8 22 0xb11755e83b65da4918864fa49e5960788d0c809c82e198a2e8d79c7888c22895715c7f022a968d7890d61a170977a7382c0deb8063203cc2d28380f5129399212ce5a5e4f396863259c9ad7a22cdc738d7b3890b9261f4650719d7dd7758241ed292ae068c8ccbe928c91b962f2690c84fdd98f9035341eb34195c2f1711f4a3e6f72cd2f205d1a6e516bda5c61951a021bc1b34d28e00d35a359aabc07a5db64d25612d471854375705f2c25bcc797a08d9c48a6536e55e55fa4647a7191a2f39c37835b94ce7ec28fe1ce1b061239fb3b61fb212f3c6e2affb4688e11dd825f62e5da963a7)))
(br 98
(pk 8 27 0x16175a0e928d3940e5e88cef174b47891473966744f067ed7aa341c569ee0d59aeb8be4b4f56e924197ce569668adf75ef9af71caf5fc7f31f9c4f2f54ccf66394b17da4bcdfeac3929bee2b24d26cde4109e8d27d492806145fea19ce81af59157a3917c7c7f670657be791e5f336cf18e72d562f5ca56334eacccf5f22aad2748bbe3fd45ea965b1b483fd6ea7d372c489e1737113f34831ea4c7464f99c67eb3ec541269a1bd73ed7c1e2a4ae37cf2cd3dcfe9e82855576e2359f09f33a34945986a98a66d057a6483c3bd9c562579bb58ce77524d242bf389)
(pk 8 25 0x13f7a3a1a2e49bcec51941c7f96ba83ee5038758c1f1b5e88a199ca63cf34e589a7d1edc85cdc3faf73daad6ecd0b9e6611af4731f9a343772d992c0dc666e976d3dab518ad9e152c446f385cae3eadc1e3f92927bcde42b798e81eb7926379c1579c23795256e79dfeccbbb382ef3bcfac4a2451f99feaf0485d24e4ed9079a1bd56359fcdc4aabd2d5b852c43a0f5306d7b914da3f81a0f7e20308c5c6868c80b170f92997071fc8dab2cd5c0d3392ccb3c4f2338bbfc45c482517396073172427c34f32d0efb221834ae2346c740d0cc25c93cb49147791cfe7b22b36ccd2191ed9cdc7c4dc19599a49f40e8d365c94eb92570907a9))))))
(br 151
(br 159
(pk 8 24 0x710d55768e7e132c59bb5a6e38d66f423493deb30af7a92e25f52bdceb2cd7c28ab2fd2178ce5fbd1f9d78da57bd89a4067919e1eeb34f3e9229739d68a418ff57715dc1aafdf2670d149a60cce038f26f2f4b8ee3eacca9eab7f8fd7b91a9efb371c243fc2c1a9ebb8dad322a3d6280c7717fe454337e63dd62fb4cabfbc157c9fe8b110bd4d7125dd78c9c13b1646ab321b694de690a9d76d77c83572281b1e92ed06cfd7bafcbc961fdd964b3a78542f0db8e59f08fe1517df82e934b39665378eb2358aa7967de7be6cd26b2cd5ddb0dfc81ac726b84bdaa24ed1c5db1e4dbb1361b7b81a7ca3562b35dc44d2be23004dfd3d3436bddc5d42a0dc60f)
(br 161
(br 115
(pk 7 25 0xfe5194e135b4d84d88ba72b509e9c226c43e09a465f45e2b33f22db95a8ba4579ccfa6ecc359e4332c4a71369bce7f3965a6c8a0cc5c2dbf9cd6239debfc73d587c39e9e8c130275cd9cf9b0de86626ef74c2d89bc95658d986b9b658904c32e24f54f7344f090ab4abdc973f85c8b6613646eb754a87de57f83e19809382fd38a80848461765a9eb326d024da3fb9c7)
(br 108
(pk 8 30 0x5b04d2d09dee246e6bbb9f53cbe4b4965ee2d0f0ed3bfb4c6f8b92d5e97d98e7fe3681b5c5962ab117b4df21716dbe959b17cfa4555996147396cc5af54e748a2db7c37d6c1561b502a9e14f3afe3f96b4ce645c7028b0ddfeb0e75f270bd4f0563c782f3985c3ae77103476c4b1cb29de5a605473b3715775914275ec78daff17eacb117853ae487e0ca710cb67593b38d3bd4b42eea8c97ab683a9d57a543e23)
(pk 9 31 0x19c2f272571c016739bf83d1396a7035645ceb12b9c7c9d76436cc4ae5cb4ab538f8173ac7c6d4f45e3eaad8eaab53faf435c412c05568788d39cdf5969a9f1d9c2eb30922888a9ccbadcf8e86de127d579fe0dbd08cdf5a898a87849351e221f0b19dd7d4328ab4c4e1b26ba835b2e673958bce2d89c2af3be3662fece1e55e230371c25e4013a452b96d62934e863f24591783525e73c9f7da6eb0b925969eb4e6c0b21e48ce77f3b2d09996ae46839d66b6bf10c55cfb4dd617711fc068b63d3cd99d2d7f7c7fd79af5e894ceb2fdf2cabb7da6eb39ec4ada759fd6da78e37c2ed3759f4490b7666d8e73bfad4532d32eb6993d599cc2a2e3f22598b7d0ce60047d6eaf49164571cc74697ae7dce4da2b4eef84b6cc91de9cf1e1d3fad44b4e88c155f3381bd74e1f6c5d65fa72c6f478859755e952a64b6f39c895fbe9b2b8131ce4a5b4e4b56c73bd1671fe51ce9e0bcd82a7d711ce5947afdfbe57a7338faf2398fc0a9db3468ae737faf70991a3e99f2c2b9fcf32d066f28fd248d0204d6d3be5df3f95cb3b325e06d181e81b7b6627c8687ba99c96811fcfaa349a2c0bbfa291fa7f21d3fac42ee7cbbde846f899c7fd78fac72289cf)))
(br 190
(pk 6 17 0x33f5fbfc235db3cbbe58b652bb96be46b7099e15390faec26e11705c898ecc0d57051d)
(br 167
(br 199
(pk 8 36 0x9b0d550698e6d769e84ffd0389489f076bcbe83246950d65b4ae0690ce5c4d22e6714d884fd54a9c85c435595e5a1c7fc2c7267236c8969c432f2099cecb9a471aa2eaaecc732ad8a3983cb138ba97da53933b36d3d9b4a9eda1755937ef76c97599ee3c218914aec9b04c5b22ea85cbbc195dc47f7bbf076aad44eab6bc2e0bb89cd664846a94b4e2b30f93e73630b818aa1b0ffd5710184f3ccea331cc9c16ab225896274be59e30f42ebb0b675ef13b5eb14275f41889371e4788b4b81e93ea719662e2bbcb885362f606625d9ea46b2dba8da13338739555927b12d560f0b78c1663f7b5e673ca48da27844da5b8dd4167933b3d249b9e8bfaf111cd36332f2a7a222e9d5d976e52ec29db8f20decedd9c7)
(br 182
(pk 5 16 0xb0bfc9b3272662b615d80d64bf1facc9d5238e797bcb4458ce2473d28305)
(br 145
(pk 7 18 0x3844f85d49c8f119e793f275516d5b7f273384a66c7f9508d59376a0ff4a279610b9cabb886111814793e4c2febb95c286e64baacb311b84ab25c45ad4cfa35363991a45065c4671ff3c8d887ecf1c89818d252eb7114caa6c2e469cad423bf33ce26d)
(pk 9 40 0x8d490b8a42e39ff9c8c754e527dfba8e725c493c249bdc4b7e5e4736792eb227220688c13ea6487267832a452e577f78e7ca143bf1adec4e7686afb9fa3cbe65398a53e22399d0a43e66296cedaa3497306617ff1f2e7c233dcd1a8a6efb888b12ae29725a5ee27c866111b103ae2a45324965d3ebdd7e0a22c97468cf1ac459ed56e2369fcf7c9750683c148b91b22925c170d1307277d55fb8426148f53e3bc2ddaeae21b44fa94b54677ba84c3452137551d8e31eccab2735da5a39cf2c486f2125edc4f222de5128f61a09d93fdccbe0cd6a59633ccb46de7cb12cc1e588688d611ce7929116575588b840867db139468da39ca44d2487c4f670673f41db2e1185c459cacd64456133de4a3bf09818191c4b3b128cfd761fadbad55c228d6ffced733fc333fdc23b37f25185f1848c7e27ef2c6d4f9033e5c3246d19dc2aa7083ced3da6d64b6eb493bc430b926e22edc42ffe25c4cb10a1f81a91227b622354e9))))
(pk 8 31 0x539ebb8a1a9e9eec2d276ddf3de9e816fe0189117fcedbbe587e6b14aef83cabc3d756903cbe6fd500dd6d213388b8fe4e0fd7ea512f145e29ea1e3581e729684649176937eac0c98e5997114379c8d4060c89dcd9a638980fbf16167dfe0584ee2a47fe7cbd551263e59feaa3f1704c4631d6e5a1feef96d9a959b254b621def8c71387ad1e2b795066fe2c435ee2ddf8facd1b4832556e6c925b258c5a953f1b9f0ac57c6b37a31a93fad5d64e7c83c7f677b1c3360f3f366aacb5a9fc19b1668462f5d892f84c07ff80fee4d8fe9b65b160797f1b5eb337c5629570bc4d5655ffaed62c71512a2a1ad4911d05)))))
(br 145
(br 161
(pk 9 33 0xf3bf5eed31f9149707be39f9f010bbf9c4a6bfbd39f27490fc156c6e139e227b25460aaa82b3e6658088c887f5ef8e0a1a1ff5874bf3893e27752ff9e91c55c11179232346d394f46e4629dcf3e7482aae7cca8aea61c54c347ca988c2b9c5f28ef60b4e115b8bfd524f26712cb62f9f8fe8a370953b48a61b565999c0d0fe3ac85f7b95d05d6639fd657775af75f0b3b1735ee25119622e07a4eb714dc87c0db217410a27c1edf829cf481f59835ccfe48c2ea7886bf693702813dc78fe3ca36f9e79261e7b699cc07c7abf410fcf71fb4c579142f5baa9bdafcf75a32b239b3a8b0fd7c0524f3660ba731b57eac4abf9b87f5f5333c5f6a1273e72b108d3d1b46eb5a721e378f1e5077d8fbbd35fa627c7a73e21b9d1933907eb2f93d53b309f3b24b153da87cf2b4cdcf3ab0f7631e33dc7ae917e5e99ecfaf1fa1e3fbd94ecc9f24c052437011f09753bc4aaedf)
(pk 8 31 0x7114f48758862aa7b1dc73cd25617768df17d4f2c530d29c7e742307ee2a422bf29bfc7e4999ea4244ebd26d9596a7be58e065ef628f09c1c6fd770f847a5244b4aaf44ae158d38897e2aa78fca7ee3f8fda54e5758d586f9b58f2d3e446a93a89ccb5886962cbd2a65b094b42e14d3518bd7b8347e152acbf274db894ac6dccf1c5d74ee634a994b16476695ce2a7874fd96b72ddc92d96b1f90bd2e3fd3c7db4f7a933e7db8a1e95679d2b91fcc197553af889649a8d6e6765b1efd5629272d8485c532d0a9cecced63810234ea9609e286b339bcabdc26bbe0d56d4aaa8ad04458f4e4db7da68f5b9b812f910d661f3cb1692bdc2ad28f75a98ac6c7dd9ab50a9fe6df6969cac4ae023f055b8951e6faad665282c77b))
(br 155
(pk 7 24 0x3af5b9c43d37ecd70b2f840f6c221adbc653b1d99b2f626931f08d97eb14b5a62a7099a16dc0d86929667ef62f06d4c38aecfc6e06b3bdeb6d4f0143cca251168f5553a9148994eb77296ebe0af6e4d0d8cc8bda5014b4be270b96ecd62741c56c2af97525fca172b89d2d1f4154f015bff9366d11)
(br 174
(pk 5 18 0xf9f3a22e8faeb28c791ac73b8df02f798edd96d32953c56ed05)
(br 169
(pk 8 31 0x37c5e9fe39e96863c4198ff463f8165a5a29ef5a54f4716d0f7228c7b946d1d4fd1fd6004fc026d59e34909338d8b63c4360cd461710cee4f6ad4e96e30eec70dacc9e9fc48ecef41b96f98a73ba29c829ca8f1518c485f3437d269cce72a780a6f5b82b8e0a72bad9a1be6469b7d94124a23fac539dd660ac591d1f8ceb6566894340da9e58424f2cd10c047d75c6588523facc6a7878e24a31d99ca5a0225056f9ca4b4e25b4de3f1286edd56ae63f781547e33396647f59cdef33abafdc2a788fa73e877c72db2c15ecf192e5b1ac7d7bcce48d038ba0d5d6a79e91463a71291d2d7d94eae3e84bde6765a4bf98c0b373cc6cf9b31fb4184fe6fe30ba915c1e2b)
(br 187
(pk 5 16 0x5b8e9fda5048de3ac497410bcc78e3e84cee174b404440652bb)
(br 99
(pk 6 16 0x1b26895ba6f4aaacb7097289afe6bdd69bd4f2297d8ec506d130463de8d89a4ea65e811c69c218e6a46b5d8bde67fcf11)
(br 173
(pk 3 2 0x3a521d7f)
(br 159
(pk 8 27 0x79bad77c1d077ccf312afd2a5f7f113be38fa63b97ffc824e5b143bef2918fe76e5bab9d622218ac7d5594bde4d2702aeb637bf1d6e63b1892bf51156e095f8da72a7b184cf9f38f9631771cdf1144f7f694ee13fbcf9526c27d1acaecfa083b8e6307da7fca68e5ab0e8a98edcb7229cb3782b2a1e6745d25d7e2f2fd99beea2fc267cb7f1dfc3bfcd67241f3ef9d89ed2fb6958b22aef8d6952f819ea43049feacf33e88827ac63eb3949cee75646b7599caeb491d824f42f7f251379dd5cf315ce1125f695dceb4a9522a9710a37a1ad25f631b0bc2fbbe38a903)
(pk 8 29 0x14425b0a9e67c43c6538a95c50c3629c54ae12922e0d826ab05bce2bd623482e2a438f50bacc8e6fe0467e3fb0738c8ab6a7092913e394ecf0129251fc939692a5e3947cbf81333f4d13d459142b3d1e36639eabd5b8726b13a7a4fd9834b3d2acc86ff9515a8d3b371b12c4499e2e5f8e6ff4e63d18364fd58b1f92ccfeb57212b32071a4804a6daadc719562e5df729e8d657368765a589f45e3f7ce65f69afd37a8b6bd0f34cb71cfdf3fe30b95cc6bf27ccf89ec598cc8abd33856cc58d9854932d33a463979a5ab50ee3a72ac06dc878925b665be77166270bf96afbf7dfce4ee1de8ccbbe6b0b8769c3fa8b4de67774358b6a59fc47f451ffaaadef29222b)))))))))))
(br 174
(br 163
(br 192
(br 119
(pk 4 13 0x1e77923465071b5f15dc14199ca1e5f49)
(br 141
(pk 8 19 0x14f1b6d2819de9959e091717fce086b8b958ce778acff1e5e817dca781f824776cba8f39af77ddd641173a0369ee48d57bd393bec6a599cd0861492122e59997dbc9846aefcf1de130729dfda51ae48da55eef66696691b91c8129df74f518a57033d28f7e66357206afe025d3b0ec47fb8efc98efbb0188dd299619032918190a5195735c808ada1b2b4101161725dff0a7ab626337c4b1498781a92198bb8bde9e4ed81962b791ace2f59c46a2e218431b61b7dce6eb58a4600c330c8b0b93f)
(pk 9 29 0xa312c0f68d6f7c5039ec5d6618dee020baaddcbd120c8436711e62c6ed796901a8277a4809a567af8acc477b6d3c8e9da82ce0f457fe0f4fff78296ade1738cc9b62e91491aee839616c2ff7580d1923a48ac7c177f8b3cd06c11dbd17c3eb12f609ff1e053ba42478c56ed6cb9de11ab4b62430db07da78da737f8bafb8b9f8d97a1b600e7f378b168f15a9e66ff8fc06622c22e188f8e8f60bf716d010cc023b720f9f77f915668f07c7e8d1151e5d20efe7fa3828d83e6867b59398782b8f2f808d63b678beb15dd0f65aaf5804eaca9df76bd94aa01d0f15474caa21bfb957648ba4179ee696daeb2f68dda6b926234477dcfb9d11c769e5dec48b6f00e0cc7c44f1b58e082beff107df1758370649db311fe0d679169e3b6c2cb496bc3585213c36d3dcdb5f135ef70357a046c21b75e97dd7b80bb4320f)))
(br 141
(pk 9 28 0xb311a01c063a3bb381a06afb345ed790d1e75a481e5717b5e14839ed9ed2b345d6bc192cc157ba34abf2a460867b0d3fc28bc0d097daeb03c9bea8ee4d7c4f6ce1b655f536d165c75d99d75666c7c9e5981afdd9e0a2fbd1617572087563176df779406d2af4bed70ff9eed8fe3f9dbd9db62bfc0d3f0661dbb60a3174310c1a8eb5eab018b41dfafca391d123066ab01886a22d116be2b9afab743551de08cd16fde9c2f4fd9d9e82aa06a43392b01566433941cef175de2ed12c2cbbde6b8eb31cf3aceb06a03dc2c78af21f59aeab76c9a3af7ade0c9de5f17432ff7778896cfd0cebd78bc25878c3d1a0298c91ae93134f292cf0597057df68ee8f166ab174860cdda2f0643bc7ecbfc4f788c84d9b9df12df72a85414976b3d6d0cfd6db40aff0be77eb7bcfbe6b8bf56f3478ba2f93cb32bcb0ec4317)
(br 115
(pk 8 24 0x7583d7dc3477e45603d56a33dd380fbd0ee7beba4918cb9267680daf7f9ebf3f27766a8a9daf0791cbbd8837da36946efab11c26e93b9dea23f3d8af76c3c43f486db2e141b7daa9773ba09ded29d06ef47c087d4d21a77bac561355ab7dc75f6b78cbbb493cb077268ad461dc96bd051d0eff7a465c049192650ceb07dda3a7781ac1337aade2fbc84efb1aa3dfeeb562f8fbedccf59d65610c773f1b5df53af4c4aa7b06679034eb3dbeea301fc84bb17d9a51af2c8274bd7781af27c8a19583fda36693f6d21ddf0f7a4f327d98823b803bd84befe2b7aa87e3b92dfeb100d96aa2b1fbfdaf7d98850cea9c057a2e2c4f615c7e2efbcfd99af603620ccff665ee8d4bdd6f2863d9f4790fc9e3cc3c243b9ef2dd4860785c0cef73c67809dc3bbdb9)
(br 213
(pk 8 18 0x769ec3ecb3bdaf2a9da0de901e3f56693f4688d2f7a71fb5e762220eb79071b24c4332ddf56edb5ebe11a2cb9d003a373c3b236cc46b90340d0d767ebada311d5e859711019a34ada7b4972b7886235a37d80e7877a4ee3ca5f218c554456f3314754e037ade622b78e998a793b99346b3ddbb116f078bc3bcd335c8762b83d7d544428760569078146c0a1dded462b2f75383c4421bfcd36ffba4611a773980888afca65af7cd39a8c7b2b2f493fb48c140b9a056628880876aaff116954ff71782367e576c7b46d883e03c0d779ec57d6bd01ff702886fba8b3f9ec9a7675d788d59a50efe50f43ebb00e0333d23016699f4ea37bdcf43)
(pk 8 29 0x1f1eb7da48adda22ab66cd0ec36cf44f76c8d2cc9607ba8f4ef0f174459aaac6a0d9e20cb9df33dbc43ba46234e8193e81af533c4865c1e1321865c4b2b80dc80f12d1e827214b7e4cfbbb64b3875971b679de3a89e433b6de559dc35c6fee621ddb6876d6d236cc16f43b0981e920aaaea5935c7b03cadd51e6f10d63bcf23fec310dfdc861db92ac14882b82fb9f7fe59b917a3c47e2596da7f84c4419995d4164f0881e7bbd07a3dbe20074691ef67f7959cdb47f31248d9d756bdb37d8ecefd0c41312462e04d0414761deb4907accd28edd63675dee171f7b7b4a05b159b350765a463f03b477f8bfacee0faf65f1d8baed85cffe5123028f8fcf2a75995e9)))))
(br 119
(pk 5 20 0x79a9e8d56455eeb71fa3ccfb233815a96ecb5953914e8774c83eb3baeddb057dc0f)
(br 145
(pk 7 30 0x2cdc46fb985d6f7c88d338357bc796ecc8fc58faea3dbfade3aa35ccbc7fbf31cb567f2876540d2dadd5c0f97afcef7996d65d47f952dd5cf2f2a0b3df6be3c811541a17dbc7ba196fd5e5ab08d0bb1d6a1abf7952acf249d2bf585fd9f948af32351f56ed37c96f49d0cfc3bfe43d58af4be9e9fc75d0e9cee9b0515bb4a5f7)
(br 155
(pk 9 33 0xf900fbf12c3f44a2763f0ee3ded7ba423bdd3cd37b848eadeb33947586d7a77b5c8cb849a5b15b16eb055ddf27900e0349a715934ae3e82aac8afdf69bacbf2ea5a1d0dfc9fadece1fd18d749aa078b7fe079729fa48ea46eda5ac991dfeb7aa9be65519fd77ef335d63f589be2b2faabfd6f1dd2a78daa415a933400e36623f7b0fd6129ea8477cf7e9ebb1f37e311fbacbed2bb328509d56de38876168d6b11b0976f49e1fe9695540f5df095d85d4fbdc3dfcd368bdd49d0331314ff868c99c36201f2aa715ed343d6175b16b347a6ca4623f097bc6052fbe9b0f57acd1f5279ded3bf709e4359f9be9509497b7bce57f97c7408cd64def2db4aac2ed37caa9158cdf7b588acbe137f8edb8c6cb159d60f6698c28487df7a4bdaef816dd4e72836b7b129eed360de91d2ff5)
(br 99
(pk 8 37 0xb087ec7053947baf75585cf7c348e2b6d1950fc49773b4e06b3f1dab69f87736f2876e5a5139af358b71ee7880f9523277af92e0335b55ce1471eeee1235dcfc28bb869d1ed54d73cbdf55b1d380a0d3f2a6456fdf5df1749763aa91ef711676c0d48f925c953d9d91c562bddf1ef181e25af735e9c45a797f3ca78f091835d2323bd9de76e9ebb94f7e519ebd487e1406e7c0d1229def3dca1f85d77ef77500d3f5984cf7e7bad3d8a8b6995c77342f7a7b17329def76c8a0b7602668d8527e6d3df9603fad6e2f)
(br 192
(pk 6 25 0x1ef36b363c8abf5ddc247c153c8fd7bcce44ef2adc7e67e32c435158297e04fef66f81e12651d)
(br 135
(pk 8 30 0x3fbd2fceb1c8dbbe651943501f458cc59bd361d63b2d36575b3bdd612775176ccb0af7808f2bec43cd7efb4cd2d89fbfce5a42e5eb9a6f43c5f58b26219c9ff1c0f3ede5d6770ef963e95c1719ca23536c9a9e53c0f1d21b4c3fc625a7e040792c3f3e88a2e731eeacb78e9ccfe3bc72cdc95d45db05b7318da57639376e8275d992de5e598db9a032fdc9caf7e789b394728debf589ca5a7b3f178d6174a9943be5a8bb6732efe3aacab078fa0b7b97badeb10fb3eef59f8cc746079dd1eb22fbbea2957bddb329ca0b4ebb)
(br 165
(pk 5 21 0x156c731e8bac36030b936827a547d0a1d38051a89186f3425ef3f0523b2f1b26b7)
(br 187
(pk 2 1 0xcd8f)
(pk 9 35 0xb0962a7bd9caf75fa88080cbecb5ba8d568f1d2be332f342320f6ad46fb3a98b84e43e7e0973c60badb48fa14323eadccad5e692c99ccab66fb638cd7b6c24bb995abcf4a8c7d2350d6ab5bc2d22bca4710d3663fb518bfcd51bbc593490fb6125c435bf48fb77e88ea7e099b26f9f59ad4e77b946eefb4de79229ae77be4a2b78ca3cf8af62ca3af5a8bb82f445d4df8c8a955ee925bf321e091e9e4d76bd8b49753918ad5a43f9eb34e5bb296e5e318951eb0fe588876eab1fad5ed9c2df1dbdd4fb12ae5ee5ad3b9f6353faf43cd886daf5193bc21d543c932df8e7255cf0c44b1653c11fe5525d7ed6ed3179d073e4d9d1f58891bd85cbda33906f087627bc73f06a1ff5aff1944f7d4511fedf8d6a9e8ece66758afd6f56b23ed3c410f96cef75aa9e7187a03f8f4fd86da1eea63413c1a8bccecf5f19ce4b0b1c13db33f45c65731fd96fa328d7c3fab31f58d80edfeccbd7bbcad29af5172eb1ac24d2d5e587ef8ea430e917e4617099ef3367f24f5a9e6ccd845ce4fd1f8c7d17a4813b8cf067123cf390fa9ecdd6c981b463c7ea785cd77b4db1ceeab2bb943905a3faf73b38be6899d9f4e0f0bbf8d9acb17bd81e56bb))))))))))
(pk 9 41 0x33cb275dd6f63aa34e5196c7495679ddc2822199f755844c8e34f1f5ef0abd80c26edc606a8d7cc60d5941d488f1e1df34eb1d84ddab22e8e85d6f7c8542962ce2c874efd73956f258673d99e2a0a2fec4972c2b786bb6a203a7250153b5fa9f8c6225338b43b9c3daf3a0bcc2d018e9bf242b9dcf9538545d558284d467f6694e35bf1ca253dbff675cce6fbde15cb18fd731b7de69e8fa2b76bde15023abcee706b3def0aa8b98c75bff197541a63c718b847328cff0255cb5f14e7a48c6be2a63b6cc6f63880f528e9c1575f38b21db3a9d7ce692ea738542f5c95826d3ac04013b175db4979baafc2a525776a9cda2b1d0b51e5e1b4ed7b5eea2153f8e95cdf39a3c04118b6ecf7912ecaaf785e1abb1dcb47be4fe5515633adf267491d3fb1dcd7b95d66a6179fc2ac76e078e7aca494aa854cfa32c9b45f81ed057de67dd8be0d5303477011b59cbdcfe02677beb8ecebb9a8adc2d9b))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3.result
