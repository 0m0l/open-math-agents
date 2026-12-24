import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3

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

private def cellTable : Nat := 0x1000be80019c000ca0003c7a9e93d6f44003fa001d6799e53cef2400340f1bc47b1e180061400178efbbc781dd80058400358edbb5000ce3b2ec4002d600191000648007dc0041600208749d13a6e84000ece7b9c751cd3aae61d672cebb94771c980065c00330e3b8d000c68005e1c470ce2b8500052800251c06fe000b86f9bd800244003ea0020f00019372dc400058dbb6d0001436ada4003fe0004a6c9b1800169b06bcd9b5c6e9ad376d6400130d5b55000c5352d41bc69ce0b4c721a58002dc0027a001d50008f80015c0006a002250001033ace400440cdb346799933ecc1a065cd0b2c68995346ca40019a0017264991326c84002ce0017a6398d8003740014e001c062989316c418c61cc7b0d000758005918460e000f5000a0800529805fcc0afc6097d800764003c2001f90002380081c00038bbaec5e1752f2ba17a5ccbdae5000d52e2b840019cb7add0006d80045c00224b5ad45b1692dab417c59cc2acc691658003dc0018cb1ac5000508004b96057e001865795d2c2ae40010a0006f000f12b2ac4000d0abaac5695580067c0029ca9aa4551518005d400218a7a9c5414d2b6a64002ae0018e5294980054c0037e00170519458006894450ca3a8452141800364002449fa7d000748002713c4ec9ea74501392969c4004220004c4d935800111344ce0007e4c9318004c9304be000ae4b92d8003992c4ae000f10009a2529440018a001104992524e9212a48e001e70010d8000f92047e0002a4791d8000d91c46e00011000112328c40042c8ba2c469158008011444e0005044911242884003e6001f04390d8001710c42c87a150009821284400102001b84190520e82400216001684090120680400302000f83f8fd8001c4003d07d9f5000dd8001ac00432002130000c1ea7a0f63ce0000d001161e278400438779dc3c8ed1ee764000e4759d43e0e91f274400304739cc3f0e51fe7212238c9b9c4590e180057c003860019a378dd8002a0dc36c6f9b50005f800530d835e001cd000d41aa6a0d634e0017f000e7800154003b46799d0002c19a660d032c68994348c91b2644001a60016d000da18a624002b461984318c180071c000f45f97d0004b17a5e4003245d975000711725c0c02dc6396d000498001b0b42ce001c900102800208b02be0005f000fd15a56400394559542b8a9162540b229e000c10004d14a520a628e0008b0003c142504002744f93d000d98004d89c26c4e934288998001f4003da001de2589512e4a4001620008c248911264840027e000a22388d11e464001aa00163000308008540009c4390d0010f80088c000284190500009800018801fc408fd000028000007c1ee0022a1e8790fa3c0841de0020c1d87510a3a400070398e5000f7800104000760001e1b86d80006c0001c358d41b06980005c00010338cc1a0650de32400404318c41c0610e23008817c448bd000d20ba2e08a16c458b42605916a2c40034e000ac1585580056400154298a41505180023c0035e001dd000318001484c12c268941384909e244001c02388c140458005dc0019421885000778006c4002841f87d0005907a1e0400ec20874110398006dc003a6000e40d83506e1a400112000860c831066184002dc1785d000de8002e82c0ae0004300018052144003d6002290001204a1240005e00026088210461002607e000740781d04e0e4003c80d835000e80320c40038a00049000ae02a0a01604e0009e0481102e0802a03c1681d000c48003080c02e000b5000ca012044001fc0380c0280501a0203800c2b80438001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x1020008500000000000000000000000000000000, 0x94005d640a00400000000000000000000000000000) ∧
    ClosedState 279 (0x120008500000000000000000000000000000000, 0x14105d640a00000000000000000000000000000000) :=
⟨(br 161
(br 152
(br 178
(br 139
(pk 9 27 0x22c213923adc394c9ad2ffe18d37fc921ec2afe37c2e3333cfc18ffcdc6790a2cb523f724899bd3f88bef9f24934e4921c59b59368b3329fa7d8847336c15ba1c52dc72f98d90f4daf807f27f871de8cbe48775c3d109c8c82e474b9df166b2fd791643289ea9b60adca4ef23a8eaf57f3bd547e39a445e428b94b5ca2b739192fab8f358961208bc0854429ca2326feab20f3efc49bde8714d0f55d3e017bdc7a7ce4042a2149ada9f017cd12e8872a1d7d8d16a7e7cccf358c81e7af1c3d5f7c9aa8b331f36cab487d60d03daeebb74ba2c6e9f4990ccf5aa74646a7335d8f00b9ea95a8e67e3896a3d8b1ea044f47ed9fa8a7dc476688e4a1fa5ec78f9d8c3953eb1e7aa6c5efa348bc10be574ebe8bd3b9eaa4c96ae3dee1cbf6576086c50244ad771e7aad49a2f7d608cb3c525aa39c837ed4c182ee3e5da25a91a6c20db2251e8fd081)
(br 181
(pk 7 20 0x1156feeff368bd5fcca2c38cb91749af29cc5454636fb95c331747345ac8b1d15c57f8b99172d4e68e040f7c55fcf545c848695499b095f8c557d2949de34ff26c0a549bde32891dc494e875b54a1beb5a745572bd4acf22a1eb8733f4528b688769525f2569bd57fff21b3)
(pk 9 24 0x4a85f02527a36dee0900b3db28ae3d2486fb228fcf2432b563cc55e355115769f338f39498c4355ed50c99e33c97b5fe45d0cf9a49b4059a2c7fa9195281fb4e401d9079e5ee7ada88ecd137fef952897b482b51964cd91cdb864258ae9cd7d611e9d1651024fc67b468063e9fa0be257310cbd5d60fdfced40a795bc56be088fdf1733fe32be25f5b9ce8f3aa7e3722ab8e48b4e9202fc9fef91fe081e6fb58047c705355fcdf3ffe91ef91b9ad98aefaff1a1f9bfae0dfa77d8e5db490fc1d8a1ff39b56e7d6f406283d4e34596bb8212ab4bf362599e7d1a2307814f8aff597a5c0e27a9f8f4687264e3e29150cf9b50734fb48bc90831435367a80bbe3035d682cc594fc8632bb9835e71f156bb2596dc6a2f8e7fd2e33d2e668d7171eb04d992608c7679ca222f2ed53dcc9f2498a7115fb25e814ae0f17bc75e3d6351c9f2932881417758f4823921b31586218eddb6efeb71c9be908539abf6524cce70223db6d82343f018e9ae6247a851c5eeeb57999ab2e0135c4a1)))
(br 172
(br 139
(pk 9 36 0x6d11d167e57db95e361ff2a112baea391a2455e3fa3e394f8df1115e846ebe0dd8f1080a49cc6a7a95b845795cf2856ab7d330fd8ff7d1b9fad4f52b5f60dcbb307ecec64b90814f83d717b8e5cfaf0d28895f64758c523657e229dd824f61d2bf4caf1abecfb966dcff9223ad4a52e0b1c8af95c595956b78deaf56d38ef88fe5b6cad85f27fb5aba0db09b934d7569ff3a7959eeb2fa7f444761213335bec66de820585c0b016122d2da6b77db1101b4433293599f5f3e5791a495ebefa60c6e0b9941b6d5ba49fe7286358ded3ff05c861afda30914ee37e57fe67a3ec247218166e7d5f7da48de3447d31949dc8c7fed76c4ac2fb2888c65575a242820b8287e69d187e84116d2bc6b09b50cd3fb0fc36dc6ee7648ef372ba868b14814e9b48f426d3f0d06b3979b07fb5b2074ad05c338b6f079168e6d1b010fdb4699e05cde476d2899cb817a325d0c4f0dfb10c3f1b13e2cdeee4ee2c7f4aeb1eba83dbc04860b99)
(br 153
(pk 8 28 0x35a7cff3f12faecacbd35cd67e0c7af2a9f66a339868baa7565a68b57194eed1118135eb6333594b5c6e9dc6aad88fe8d353631ded70188dff5ead3fdde824327edc4fb3da2125febbc4a51475b51f575a2411b88c146d334ee6b2683ffc6e52f35f15f05cfa22cc5008ae9f421b2e3551f78df6301f57f1c5eeb72dcba5237bfcdc8679bb4debfc0434ad1ad7e7712e35b55e1e018094d6451adcd8264345b4d5b5397c46516bbe8dd9e19ffabe49ee296623fb0b5d7217d1aa9579ae7e97198d02dd51a897e49a6bd6c45fa0422b36fef35fec8667a4871213ff5f683c42af77)
(pk 9 30 0x1494b5e7aa1c70a536f3635b80f1981b518d1f790a6447f0d1af7a296bdf33f11daf52e224a97f07f6bf22db612f5fe67a80f8df6356f5c6986d795ece493623e9add1416da1a360da1877ff99fabf8c61fb583aa3e5701f06f5d750e217219b618c2635e9cb7b1a4b45bca4aa6babf8baaca3ead83df21b6b05c867277b595c08521d52a9c068eabfab6cad46fc69d35ec6955741e37f7a488d1faf2abe4254ca9c72f1abaf1d85757c90a2d5fd2e922e88d1faf5ab314a1ab44a87295c14f8082d4f141b9b0ae37c1bb86d6fb1c92c75e0d9f3523fdbc3447d7bbd088f3527df4cd75b9e36c8eef8b2f91524234ded3c93c318d36f54669b9f19b6d78166a5214e0c5898f05c5cfc60a3b68cda729e7017b45f01d3fc10fe7dbb73cf26edc7a38f9a94306c432f80b323d1711a7da2318df5e1aff6a91709f67bd5783cfcc18b4ee05fe5ce56a9c865fed8e3e294fd8794ba0f6f11b446eef2f95f3bbb60b99410efc10597cc8fc91519b6490c478d99a60c5b4c329f8a6db506e5cdbaecf0bb86cdcfabbce914a6b64d0d672e3cad5dd1d5d5d6aed1183140437b61ad5e95f67d75918d73e829769ad56ecad83)))
(br 157
(pk 8 33 0x638ac5efc605398d5b53ebc52e56ff8c60f1f456c4a5575506ea83c5fd1d6560bab69f23565f10be0e5e92acd6ada67a7c17fe7fdb8fcfabe5683d1d68b2b625072086c052fde57a68adff905ac574bdfe4369add168a193fdbc1d559656434588eca31a5d8973c2f9f7c588ef6f00f978cc8d71df1475be0ba522f326d6fb44be09118fc6f0ac5e23660f02a5c3fc582e33a3148d93ec55920a9c8676031055c56ddffe6e0ac5e02cac8279b253ef8a0e17b32d62cdf21a5c0a3b11c7c2f0be556e8aef1fcdff639)
(br 85
(pk 5 17 0x1ffde132f35ff1836ee3199a2fe9b0adf24345a4aba5f65603)
(br 139
(pk 8 29 0x4b810d69a7728bddb5256e32132333369b4dabe2b6f4736f02ab6735d502b92a26b0131062b35dcd482428c94231c650c6d43970e6c75183db62c3221970245d338f36d97cfcd54599ae78a2a49e417d4c3823d5bb4d4642341d8ac93b551b4ddfdb4e625ced0e820c7139e0b30c8c98ca5c16b73cc78ed49cd1f078a57cd6331356dee05c599eb525c0b4cd46f2fb6d99eb75a8cb4d466ffe4756552b1a29b271213cdb945b6cd6f77fa4d6a451585315cc8ba67f811febeef50af7358f1b8f4ea4d2a29b51f9465c0d3f29da4ba2841bb6e3dcf4317db5b203ea31748273350e6df1f86b6c59b4866e06ec6e7a4c6fed5a97da60d94ff9fe84da79b14a5cf698ac1b2e9f6736610df5fd)
(br 175
(br 171
(pk 4 9 0x3f1abf97cc4508bd2cadc961323)
(br 186
(pk 9 28 0x6bee11d062e7797f388fa623bddb47100c5e283ff8c9458ef3f4545b07cedd38d05fde5762e6e1afcd9724a9e7c7cc355b3170d9ee2b4b88b3174945a9d2edf3f9b9e45e7fe2a4a719a3407c9e8b5b9446a38a4c863751a494b6bccbec7ff3f6ed82de891b776d4e2f9db63b055a935a87ec46fa78be364ba9d6547436ff8a3577f36a2a192fee29d3528f3768ac7369b593aef8b1ac177fc2b3f056a4634e4a85c03f8ea6f7de49d81153a3a29c6b0bcc9e5e2efeda8582de9bc37e9cad212f4992e8637d1c63e98dc3b9f25ed43fd8ef32b56a363ce2c8a37d3e8eff0db59fe1a97025bf3eb96304413a2e159b5e6b5045fe5c508badf0229d0acdf970ee4804f34565abcc03bd20a5415a892e7c60d0886bb49e25e2f6dce0aced9de99f80248b4c8e7e415f0086e4f959f2185f7b9ade51f1a7cf33f59516a749b09e56f5d493031795a2917a956302d305c5f432792a3579c11cea43b76c2b298a4730769ee84413c6358a457f5056048a2f8ac767cc8443c7868fe4737e5458f074c7369a443b974f8db3)
(br 181
(pk 6 24 0x12a375746a45daa3e973fd9edebaa3aa5317c46f3b76c43b758f2755fc1e2e8dd4ab1ebae10bf112b43f23539be6b)
(br 190
(pk 9 29 0x19ca8a447ef0563f678220e24625942b41f9104cf05808dfca56a730d4780a6d882f98a46782be31c8d2e06ede52660fc1da0c72960f8ac5fdf8ddede62678273f2d7dc6e72b5c3571212263e0e24c1c1f662fefc643adeb775418f2a517e32b5844e4eee603d7058cf69dfcdb33c733f451bed46259918466fef0cc862b518fef9050cdbcbe8202fb8159fbe588c76b815de6e849dc6643a73507ca51719da8bf8cc5d2dc4d83aea36f2096a464ee6d86f31d46b2b33d1fe7defc6136b9dfd53bf7a7e1fb08a59a4c641eb290546d61bedecac936b5b2d4659e333719ab63719e9856be190d59ed04d6a6b1f99817dcad8e55c76252a36cdf1ffc81a37295f04d9e01fb5625e06a550ab6158d541f01f1c4a26797cd60d130690ab7de2ffd473f75192e0493d35a9b28a431fa7735ac6296ab4c05bd6249e1f824058a9718ea4be1a0227148ac73dacc66158bfa748755b11c92d58bcc1bf651a678f436c2431914cb8a52d466f64bfcc1e218fd6ad35f14b787e8ea0fd4a5dac7c8b9908ac1f8ac64a56fed7da04c58c70d825a65f350df5d174c717b5c066f8f5b7f1bf84830ac0acc3e46b78cb05850e39997cc735a5ccf133b)
(pk 6 15 0x165423f3118c5c15878dff71891accc23631285a615810eec6293107b9db5150464262f23)))))
(pk 7 36 0x32b4d90d2e5f0be132fff4a89ceb479ae7f5dc04ffc0a8ebe2da63856fb779cab1eba97f12f95753e96798467631411b8af499cc27fe639bdfe6ba8d4bd6e57575958569f4b5390d16974947c0a9b1b9e63b2f905776b7b80c3666a3)))))))
(br 157
(br 174
(br 145
(br 171
(pk 7 24 0x736797df14a9fff6235061ffbe7fd64c8fcefdb8a39645089142f634e7faf4ff970c5463e1aadf4c52a0d08ff30bd453485f52bce2794f8e7db4c114b99d62904bd77c56229797d9c8ba2c99af1c0a8eb4ce6a757)
(pk 9 33 0xa2a7058caddaca29c8ef962ed6db1ab04b289e499658aa2e0cda4a737ef69480c9d5bb0f8d446a47a4fdd8264a733c6d97a6749aca7a291fcf6f3877dfc0b2fbb736bedcf966d2e3ee720edf22562ff7dbe649a2c9497c726d595bb28b043bfb278a4f48f275499159ee71e53b1c97ccf73fe3506656f171178acd36d8f53b29f9d17079f831a771e6a9d9bdc1f2c6fab7be6bbfb05657fbbedd8d49e31526de71c99a1113ca75ba7ccd6ec9e397bb1388659633f6995a8a1c71c411730da516db32e3c1102f54f51c4cf5cb2c8a2fb1a75b9b5cc7a3f73cb86db765f7faca6793ca432e6e3c711e9f72e7d9a80464fef6db056e0f77f7c472cb7399b5b15c1efabf180c24f91b3173b56c7173a11ccfffbd31b2f31ec1f2f79a67be2a0d597ca7c2f56fed6e293747cbe6d0f65b4cae42ef8e4128b99e0e22b7ac582cb475cef96c95ce604da6dd9197b99ab718a17d462a4bd3986ad6cdcaf243d3dd174f8dd2aada8be48b4e3f39a6db28a4221f9c449ed4229c122f6e67020d0b2b3cbb649ee0e2c4ceff47f6cb85264fe68b2970451c7cb36f388aadb7b994e2f66b4c6f028efd))
(br 117
(pk 8 23 0xc8c97b7ab20de89f33bcdcef7f809ef29efecc93ef84a02ce6891941b7ac46396658dcccfc7ff7809ce5c37b71beac5942dbebff25cdfbd8563cc29a5f3388ddf558a71799fbc4f53b2c12931c764f73ca165be118e2f98fe7959d6a524d9b1ec768715109ae66f0157ddf03188d9631726aadf56e7f33abf35b0ccbdb5a2acbfd5b1b80f78c2b2df77bdd10a17a8b15585f629a6cd8f0c40dfe594dddf0155de2efe17bbd2711a837c4ef3755adce50dcce93b0aad7533195061648bfe30ac8bbddfe056f1be2f1ca2158dccdf8d564d1cbf27fca871338afff1fcffb2aacbc2797828c57c47d348c531ffbe778afac62289fcba9499ffe09589b802c42ca54e75b3e7f617c5fc6cc4cf18f5922de35388d5b57)
(br 110
(pk 8 25 0x8a3983665663d0278f7f84c462557b462bf199c063f88cc8a8312b831e995ba9c8bb11491636238e83ccf1162304bfcc5171a8443667bbf87f8f80b324209f71cfc72853debb4e313899f68510f47c075675bdc368b8e27d4a356669ccab66310333af88b6231eb04b2d6fdf0112b99addeedeabc4aff07f798be4164cf7d02190a2175913ea31433f50cc5ccc0b35658c46da908d728bfff8f53f1498aea66822fa8d5fe0b26783d96f7020ffe46acf7b7094463fadd56db2628bf1bad26389cccc0a521fd23dffb)
(pk 9 27 0x97fbbe53b16cbad25a2a46ae3c713781e45fb97acb23ace8b625cd5877feefbea28c91791be4eb8386a73efda08cc54a3aea8e2e3d266fa3053248dcd039c591a9659bdc78e2f520e04db1760914cb734f731a722c932dea5c4f4036557f2fa4fecda8ea0ef91dab6ddbf19bddea339acac13d4e6a4ca4f7cb422914f5bec074c0a3f6d91cd6dd6e6257c988d5c78474e69a16f5de5f3780b34477e88cae91f2f91b2b17837de565f2a6763e436d355bbec4bfdf117fe90a3a126ede83b39a38e12ae3fcee28aecd08c3ab04fb9f3beffeb02472e6b30ec839cc71097d812c4fbd318c932dc7bed2af91aa9dcd29d1ec1077f7173fc461bc2f030969856b97fabddf4f2b893d8e9df604b9a1c73fc46415799c6ecadf68bae5ee526a1794ead98a582fb69b2cc4cf2f81165ef310799e927bfd95cbecd12a9e5f17cd5154e678ed1693eb4d1ffd60b28faacfb4e3977cfb623acc7cb147610d3848a40b7a1b00bed176f4a396c1b71341ead94808bec54e252dc167eccf1c99))))
(br 154
(pk 9 32 0x49bacc927cfffce663fb6d7814eb3f47cbd12c3da637bfe6e39cbc0b2cc1e8fb4ca4f9e085e933a37f3c5397dafd56da2030c865267a979cea5711c99ab573da6c4ebac9d60973c654ed3656ef0199856374d0cab90c6224f9c4287d645fe46e030cfb93c53cf0499ad33ad9bec0599337fbecbd6bdf1ad3a3f1b8de356ddf1fcbc1e62eb4efdcb0c50dfe2490dcf1f8e2a71a9cc852fe94bbda666d19f04f99ef99101815ce8ea9da38926ab6f9333fd3e665e83feab29d1b93f1f779ce2b7d80cb85749194de1b6566f8dd5bef80c12d317a7da263bbd3a3f57b2d2f073fccdd78441d5c9a4b4912fe8dccb1b0180bec86d132f4c3733e70dd7c9f01f7cefa7c065cd12680aac9ee74e99b90cd2e25d389642736097aa5cf5afd7d86c72ab12ec53482c2d1565a69f5180d1f2b90d96373b)
(br 178
(br 171
(pk 7 18 0x25bbe9757ac7b125f326617c54592dce9739cbdef9cf826ce24affe452774563cbe8229d051777cd9e758d2eb57fb10c633c6fb2ff882c563ddf3fcb5ef90c174e95d7c8b2e5fc45d82ff8a32434bb9d899515a259796a46e72fbe4ae3f9cede2b2fffb0486e757be2acb2b20be9b5f61ef90bc5657a567497db6635608d84865f0f03aaae74ad05df25eb2b37bbd149757b9)
(pk 9 28 0x12e0239f39490804e403f2454fda914bf8644dc12137d3ffe22b1fcd0b74dff01298392e0166f35f2420179ac7efe399f573818e89f421e26806e5f1ab144518a7333383ff10d2f0ee1cfc896a74b8fd0721fd44dab0dfab7cf6914933d54e2f1946dda8de96333524ca497165acbadc6684b7cb191162e6686e70901f5ca0b99a63b12ac8fe2565adccb8b15d83ce838c8072e73d79048b9395937cf8110d2e8b99aa3018c87801c1ed45ec4b48317f58dbd3347f7390c83a698e4149fec6fdeef94e3939c6792ec78e5162321a0b2b01123f6977e37fad4fb19e29b8fb9f37cad5fe53ade48718b1914810e2978b90e7c6796a8424090250d4ee79387f76cdf3794f8232975aadc05febe5ad1b10835e1dec504e61e952f48aab02805ce743f9b83bd8a0a55df4e8143dbd297390eb2b7c5892fe0839718ffe2ad090463e0a54561958a4bfb7baafc6c4f38147e7307bbe379fd14965e338e9de8ea2a5c6dbe253d7aac05c798dafd))
(br 198
(br 172
(pk 8 36 0x92b50297ade95a0ead126a5c02e7dbeea8fb4d56ac80c976b0173a7777cbac9c77eea36ad93a03b1e0de973e4d73d3b8247eb55580d59174cd49fc623f3a7112d6be681b798f1c4069747cc79d66125df3e969727d834753b86c129398e31f9febec0feb39ffce74bbec0652ff953e29dc413f2301e7e6f73c96097780c23ff65a5c2997023205add9697ba8df6327c6c77ab9c867e5e993bcac1c0183bace7faef8de06ef5f)
(br 176
(pk 7 31 0xcbb582a349944c81d12cc504edf39cef5279cef9ae266825cf0e549b5ce48da8f2c70c8119e327cfeda65aff865f692ebb70cd8c34e4cb290c92590a23454e3b83b737c73b799eda36d1d02cdf0733750fadf6acce7cb0c8469fba8256ab731e5c970de3fceeb2ad4917b8099995a60b73d6ebe1042be718a10141dd6fa0f39cdcbe577faac72b54f9cfa6664fcb8d6c71b)
(pk 9 30 0x1d84615a15749a6b3791ec1625de739fe96679bc2b05d63db911d9ded626a798414e7413fc8c20d75fe054ee05dcef561baa3e5e11857cf0d86b9339ccffc82cac17b06dd1d05dd42fc496bcf2b63fcaa7cda45eddcf079ef143ca562e64339677d39259a3374c32ff5a989bc74e8fb9fd665817c51d4b0a79db4c57cda32f1c6c997a8fcda8b82de39756e1b3674ca7cb0bc249eb8b9e4151999d85db556ca467fc8bb46d32768fbe219cb53876c4be6d79a1e19fb56a3d47cc5e6b2c63d65f078ffaa31e719a4e988bb1c0a3a47f55927c167f9197cfb0f62405593ae2cb87e5a8c90a3ea24592b899af1c23b71472cb7d3137e432de459703f9e7f8fecc3707018ffe739ab68ebe27383da69647d99b8df078ec7eb71fdb4638161245bd0d9bdf2ef31939d6269fec70dfe7da0f3c76b6f5273ad886717d12d42cf9ea8d684fffb012f4bcfbcf4bbe28380c977c4dc7631ac9f48b9d98825f13689ab20568648679e39e76f8b339e130ec1ee795939ce0492196633ff6d248980c1cfb6d2d7fc12e717c6c1b9ecf23ab184bd6aae4998a75f2f8ab66b39)))
(br 190
(br 169
(pk 7 22 0x6de75b80bea24d6bcfb431c51a9ce655b6262e3903cc4d6ada104727cf22e2b229099baa7631cbd07a755b0ea179096a768f1ac9369a68fd15d5058ed6b824e8ec2418c06479d80934ebe7970eeb217a8dcf0480ccda6aea4c2fef8dd3a0307)
(pk 9 42 0x6f6fa770458485897f9814d620f8fc1e8fed56c7110c94ba58679e12c77a581f6fb0cf99a1ae9916826d09519e68110aca5d4bd0e39be054b85f879c9f05dae9db04829dd983f333b56c5e410791bbff43f92e0efb1f75bacb440335a6863bbccd7d7ea8c66b10612476dfd0297a7d594b9988de6a8fdc8283b449afb0ea5a9ad5c2479c841611b37da2da632b512a613aac73340bde2458adce7b56f41e4d6442452c489fd94f95961c75188cbc4b07f9d1783cd4de4d838268b3b1bc82238a7393d460f6882cbd194573d1f2cae76d4b565ac415720f2e1b1093bc57db4cbec149ad4169773d6551adca4ccbd0df7fac1e989150b4c652fd67a86fdc731e0e373bf6a47f44c4b78ed3e6312e01058cb4d5e0e20f589b3a41c8ddf35be89b477211d4454bb18650e95a63886480b9c026a107beb61dc591464cc0a8f1fe6df8214b7a49988c3afd3e99cb96b78823fb466b079df3efc6ac84606fb2bb449a2b))
(pk 6 21 0x7bf7f9d0768814526e77dcd20fcf22f3e38998e7b5ce9df668f7e7b71df438a1fcc516effa0599fd80ebdf26bbdf7ac63e13bf563b))))))
(br 172
(br 139
(br 127
(pk 9 34 0x18435616f46afda3bdd95a7c19c253ff6960b30993eeea33f04739393d96111390ce7e3965da8fb3e8bfae57ef7d5e3cb9851d3e6701f128e5630cf6a7e4f3df056e08f00fdd7c96fab07bc9e29dab7a8b58c739622dcde38949ec11f8e56e1217f2d3ac1939d511990bf2ed55235ed477b995d5e9b2b8ca910caceacb2b542147f6ae0c8b1aa7f7fa6c06cb275fa8ef03ba9170eea4ac9a9de164f9894cf15ce5ee3544e56c3c09f91c465418443ff7af1d3ff63235ab0ae579fa6c9e26c970a7ce6a4e8ecb3c91fa62d4235745fbc231322e77e8978d841651f641b98e698f58f08d7c57523bc8cf2679bcfac77c9ac23bb91c23134edd44dda99dbb3c6306cd77da635a7895821fc963fe5cd5638ae20cf31284f6e3f427dec9365b8872ccf4b5c48f14b05e38e2679e62c649e12d827e8b2b18e2478c99e08b1c3c847eccb1fcb96e79278487f3e088db93daa6092996cd304b767471fec713109e5829f279491e391945b78d)
(br 112
(pk 7 22 0x45db2730447160a48d44a37f2693ccc0b4bbbc07c110d19e9f38957633bd3cab33fe34eed3686a84a21119723145ea65f3c1aff558227ab6a5ccf6e33dace7d19b45101f73c2c8cdf55f07bb6519bfb76cb430888e6deff76d49df05928c693cb1b394ca35f47)
(br 87
(pk 8 27 0x1169e1e3704c5beabccac8c39574d8d873fe3ce112ff67e65fb9bb5114b553e378e4cfa322cde4f4fbc725a5ca3df609176a06af292a2c25289f82332d1a7c255aff927611c93d46445ae8e0b23cf3a61ace768efad4a62d9c0f33a8ca2faebd92d50823fbc0cce09cdc096b77cae9f7f8d4a2239c884478b3d5fee0f9eed84cde791eb6a3783f478dbbe474fcb8be09ca246135a8472ff4974593d96b56c8dfac475ddfe0b23cf51cad68c8bdacc111d30d8220b2784d96f74f905b2da672129b727ccc119113d47e9f35dbc9)
(pk 9 28 0x8fedb4458d027eca439da9f1db3fe79cf4b3ec4eef94f2cdb41812d63ef2d17ad945a6a30ffd36bbea6af558ea668e53e1a666f60945b5f613293ca38da9724da664714a9b2da23505ed45a8e48fda131fbdce25783db2daf72976c72022ab7d424f9b83194cead92c8ed37be58939f87ece57022445b4deceef7d58f2db245959bdf56ed96960483af34046bcce3feb19d1c6daf37b444caf25022a4e0c0fed9c8cefada018453e573792c48bef5bf18832acc3a275b1a31cd6d337bac8eb53d5cf1bb2def464923b69fe1e863b7ee6ec4dcf1bd1cff527a88636b59728c4a9399c117b90d6fe106d9278e41652da6b6e06d1c31dbb1a13a3a355c56a7e2d79e136c9441133feaef8968f3656e67e0bdcf20fc6a78a271ef247cb9a7465ba906395c07de39f179b14f64e7b34eaa88d77d1d09deeb5cb148fd56d978e79354a2b51c44a0b51a183f0d232f14356cf24f608ddbb037652c2621a93225318ddf922d50ca6318d48e97307df680b1395dbb35524a2da04a3cd9074de7a96aa61fd1cf265a19b596075c7abda64793de5194a61bef8d4106288d2d7447e222439736e092e26688fe0b118686c20d2ea59a1))))
(br 153
(br 175
(pk 7 21 0x1a04c701f3fb9e415dcaed7a3e111ff1de34ba4da78adc24ee5f2c63f0b9decf009112335fe2118272f3e5b9493d8465eed76d358ad5dc8315ffbd0e7eb81bfd3eb5d326dfe6e07535a7720b088c78ff5d5dc3f9ad5a132ee097f9ba3e2e9c7afb786b1a80cbb0fc9b536ff3343)
(pk 9 31 0x25c97b55b94e8408dda213805cc6f43129a2a2279a8cd355b51b094bec1d52a010f136a72b88ddfc6e328472d376c275649a8b22b2c8af3408c909e6a94a997636658d6e1bd636645ab41ee6c156c8544338ebfe8cff1198c9b531ef36231b8e6cc6356fec57678164539430310ed0445bdf2534a83c23d31c8680abcaf3192e273e19e431fb9e095aa6d0b2d10aa74aab67cf9a4f45ab23889b8a6f3fd0c37a5cbf3657f3439954fb310d3ea70f0a4beaf4f9ff4caf0797d6e320ead37fab2732bfdc13b36486ea3019a6beada691f68a6d428bb6a8aff0290407d827301ac7bf1ac6d109cbecda6351283dbd19ae22ea3eac904cf9f0fedc1d45f4d1902d61c8ff438a0958db2cb27ab2d334c8d164d1f31c95e5dd1f4b80f9599517563cbeded1b53fc8c6f0b8722322211807ff6322a552e9a37a1a7cdaa6cc094bd6c230490dcf7cb2d2e32b756dfedbf64fbfd2a4d1199ead83a8dd7))
(br 160
(br 179
(pk 7 23 0x66a7855b7387f8f99e638a6ab0337ac891d6f0368a297a0b56c9a3fb6bcd31c144d5687f31c9ace430bfa6ed91853e70590cad45118d806137ca3e8e99cde63ab93af253bedb80a2fb388cc63397fbe23a445df73d1f615b84e7c736121755deb953e6f6b)
(br 175
(pk 7 22 0xd76f175f075118bbf16561b47c44417a1231f9fe20eb5e4e97f519168e7ba6f0ab60f3ddcf35a9d1632af43b90c1177f01f334be472903288865f5c76d6114ca27301ab6da43a0ea134731c1e1b5787e578d88891f7823f8cf95d005d32394ddb3f5f11d239ab5e3626fbc9b032224ded08c362fcee12bdbd1f1e7be9f14d0d995e2f98e7ff9)
(br 191
(pk 8 22 0xe6ce02eba65bdc7f495f9b3bd475e79b591af9c5f57919a7f67797ce7b77d811e3fdd595e5300b780fe40fe415645f1a7e8a7acd95cac9a68b456d0ff5d090ff9c9e335e1367e6f5f0bcee537c9e44deb198319322074f505de5e7a4956865791b30de8e239f47c65afac65333cce4147d5d4fab42777e345a2aeacebdc182ef1c66ef190a9501b4cc758f4eed619b9de69fd2a0eab1e437dd74235692abe47d22238fea636322af6562e89b59474260b7c812de5787532bef0057c478a421ace33abe8c5eed13401fbef5183c0f670191911)
(pk 8 24 0xba39c0c6cbaac7a541d5bd79b5e57829dffc65697c572fe518cd7cef81cd8071f10dee1e79a79af028ca2fe9b571f95afc68fadcaf032f83d1c07f4752ea830283d5cad564bab1d1f4a94cbff21981e88035f3bf5f5629abf09a2434dcf8cc351ad9ab603e8e022bfb8cd010d6d7e30750f4fa2e0d6deea4df3caea8dfe66b7e30756895a8fa7ebc18f5eae362db00c05f2d137b3978d1f613de7c47ba9758b8afe69110369b2a011ee0a1ec29642631904c74dadc8b31c6c9b568cafe29531d85364d075af230de654e669643653431acd326c6ab25b6f90788f6ecb1fc0c6486f70d80b6b088d7fbc9f7bbe4a22fb3388469b088dd4bef70dabc6a0213a3e43fb))))
(br 174
(br 203
(br 206
(pk 7 19 0xbc783a63f29f2d2eb79b4e88c25d323cd7cb1c9447366349742297e9a68ec17ba8faa1cc6ed08f6647fb17a976cb6948cfec726a34cb6cdff4653399bdf9cf7025879ce74b90b311d9ba0c66467db4d959994a38d835ced1378dcc9773c7dea94116564eb3ab23382935ae53e113a1d4bd7d23276bc0b8781)
(br 217
(pk 7 24 0x199704a758242075b6c6a347fdaafc6a729bcd1bfe866de6e7d9b26dfe52372168ab6133391d4a606af1f79faa6560781d28a49eeaa95cef90446773e591ca78a32b7fb3fc36de83d41a6d7a7f9bd4e56cdd4a190308d0d19f633a3be4460f9f)
(br 200
(pk 4 10 0x5289b9ca5465e31bbad6efb33)
(pk 9 28 0x47423565f28e237fb2b07551bf1b7acead9c83903a26d00b3ddc39539b6276baaf5dc4c6446a9a1c941f034a37abd7ca953a43a4d6569f7cdce6d9716da97e9f7cd229b88ee57d6010cf7bd3b0b83475b9d616a329c24a40966d96081645d4f0fe239b7f6078080f9c5759eeb347cd1a07d288a1654636c046e52d90d0999adc8c1a5e8ae0584469f60be61984c8d369d68a94e475e883a88c6fff75011658d47cd986fcf752eaf350a7c230237b96e701baccd48e46c23bf6adb0bfc5fd36de815f4de33d65a24d29df74a33e72e8dd2e5644a6f1bcdda20759d7c51d56c37fb022b6c05e717f01696ba19ca643aadb9dfe5dd72ba27fcf592e10948136dce321a01537b8d4e726d5d02f9963e0db24b9980a942c05eb1f34f25edfc090280d3e3381644f2aba72119be8cf34a4e6510db66f719fec035b11cae1ef92b2de4d107ac0f3706f3d38ed9c9d7754eb114dab2871c5dfc630fd86ecdb2eb7e3609e68d0279c36e2c11451c8d85c731f36f208734aafe2302ffce0d9e37fe32bac1f050cf7311e58df5e2610b3b2da6f35f47f23a4605a9f0b9df611cebace73735c1e0352b4c82bd015bd018e5988ec5a3276bc6607b9abddce5))))
(br 158
(pk 9 31 0xa575934f94511d7e21cc0cbb2cacfd807a24aef4a5b4d16f40a9537bfcd7a08f2f85151d4d3b603a064d5f0cc09846c8c2342adeb9f26bd06deb2b26aba32e9514df597b81d7edb4da6f56c72ae9357a5397d9e6bf5aea95af209f63e7d350bdfaa71c9448404cea3656acbe2ad80c3d565297a9dd826730b22524d2156db6cde417f9a3e8e8d4ba1fd5968a2d717c446f704a5cde97d95be28b90b4df21e0317a9a36d81bb65f1fd2edeb6eba49aeabfb3eeb64b83f9cdc1cabd118bdacb7a3745deecad1f5d41eadbe55c730fc24af52bf1c570676c2c5f3546bb47daf3311f9ca2adb45c78cf794d4e0dcf42e5835cb1ce294a3c093cae7160d144a598cd4bb409074edf1e1f9a9f8f9ccbe0f04d31aa2ab6af423ec39cab309656920cb14becb0b3ed49ae6684cbe0e3a23bc73319f15bd39eae5c8acb45bec5eb317f9cdedd4bacb91d3c77367810bb832c91e510183d2aadbe49aa50597a1759c6faf698cf14464755bf2143384e10255ebe213ae3acf13c126a279495fb584fced9151e1fedfb06a94ab0be0c67b8361cb0fccf97a71bc56e2f1d22d2bb676e2c6ad1a39d)
(br 193
(pk 8 30 0x4b9af5e6f4d8f35cd9becbd658d8e534d7c0853eedc3969c8f99a9d2e3fb78976684645fab0ce75958107c745f7f8083dce3959591d395652f10a2fb443625738cbf1fc91f7da9cce673eba8e76bb04655180b649bb75f5d473079cb4cfb474593c66b71b06c27146694fa12e7faebe4223fae135397e3a32cf00a6d1f3edf33a7c87bfdb6c6ef348ffd2119f706e8bc7dee6f7da754a78e39669f4b29b1cabafc48fbeb5d4c1b5713abf5b1aff10974d9d6671ebe9b37936a20f17cbd208147f56436d4408507bab1d17aacdd40310a6ba98f8ebcf9f12097a05335ae6f17c083fe9f11c94fdc5e8dd1d47cbff24755c11cebc7ad805db029bd1d5d4f8be43c36338f9960b11c686c72bf4a17)
(pk 9 30 0x5e85ea98145f4d45a286f5cc261de86d596d9711d48c23355d4dacf22a086ff45f6a8eb237d8786b5b1f42e6b83faccf6f30b5c53a3af5d28ad9bcdd867c2ea3eae0797de3b7a6f56df2664d1753ed78e86f36a547515f6ab60fb9c72be24b2690491656acf5be4ff55f8e6601c22eb7a52bec364f23c5ea969a2bfc9a8ebc747ccfd73fdbc0fae963cab025bcda36be0b2075f1cda166f19b678ee623fec5f0f1aebaed678f96f394cac8ccacbf1d2c7a682356497f633c27dd3beb7b2a11a29cde3904360f33c8efa934be8f83ad294a95475ef473a3e63a477ad5c13297ec8ea0d176ba3e7cc4bf933c373f5e7c8273eff61294d95c2fe12bcfeda9b7f83d3e6b89aac693a1ff0a54d79dc9d233457aff4d95f3e0f4752bc8ecef788db3b9588ea5f7519c8be28897e39f148905594f805993fbd36999c95e2f57dbd7e30e487e3565c7a39d17fe42305145bd7cf549d5c71ca42957c80becdea689a0a1755c73394775cac9f6017351b773a3fb7a0535482237549d9f5be882ece97ade814ae4d1c8bdebff0c8eb97d5ede4a8962451cba25fc5ce0eaff9b0972a4ec51a9cc9f268127c14976f19cd88e948af9379049a0f3767))))
(br 181
(pk 9 32 0xde3323a0584de0eaaca2d2c8bd21e8b5a9c34364bb34af786e8efd23a5d1c437de8ccc7363bccd56579b230dc37efad836a756fec031ac6e94016b9d297e5ae1335c6bd3bbddb0c6bc6c2069f89a587f9622e27a27bb45ac5a89f3c9d926ba3e0f7d4d978dee18f44d70ea8e6d4936d3d29176b86fd76898c13a5075438e6bf91f13199178eefaba7f07e630092df8c0a8f77d968ffd847b1879319fbbc420292d647e5d982655d395a4610b5a5cef4e815bbea3e23079a32afb1baf1ac6b66d12122e346f52cb2dcdcef41028bf8d61733e8cd14dadc6e2e865af1bd3895ce62ba713082810d15e83e5bca9bd7e34babcbd7f9909ac7102152a379b3f0fcf72d7efbc3c9d6b983ab002f7e885d4a4647435b732231a5c1eaeab49768aac970f7d8ca180bdf0b59721e88e482574d963b723d824bf7d2420e8b3c5d0785daf6f67069adf69b2bf45563990a5cd657e8ab29b319366e92565992e861bd0d2efb6d5646cd1a353)
(br 83
(pk 9 22 0x32c720d0265f3837cb67996a5f69238bca1c991b4e5e4427eff2746e9b3cbfca619431fbbdf64f490b11fe74907beaff77bbe276c78d191fdb972b3ce8661206fac2ff1b88cdeae52b4c1b04875fef8f78d65332f93beb6638afe463731faca51fc1e7d07f5b44a50361a0d7c19f63f2c1419b7a30cba0d7ddb71ef3484f765dbac6659c9ce046f7590ca6b732290917fe439050fd9a8c9e8e277654aeb28bdd247ec171e664f5bbfdf2ef017dc50090d6e8a6453b9176d93c635786adb6176bd565718cfad62bcebec6ce0ffc43490d456797733c864f0510d19148acc342652af5b96ef98c6396f06cae4f5312c6315de5560305ca67f9bb087f9d3ff444df28864621d199ba9d6ab47d5fc177c871371f103a556c0f57be5561b7fab60b9d3fc14376f0ddac0dbefcd31d5fd83e79ad6ef56dbc602e06a3f89bc6bab9b0fd56eb3580d4c4ee63cd97a0f1b89ede4d97f023fe05ce8c752b5fd95)
(pk 9 34 0x1b5797a435b81d07b088c1d4074a60601e8f7b342bf780c63f88d556371cd3635fa9232daef94e433797ccf5b8cb6a4853f5f3b27def8f3cf0c6a235f72286a9d5e2f992bf2ddfc173454c4ff1ccb6db3f11db26a2bbfd14a2926d430b2746e21bc916eede579446a77d0edfac77b1dd6ab1b9ad3a65a744195ccb4794426ff3ca9d2453325221ed0ca39fede21b55994a4773abb9e5e95fe6a772995d430db0ab60eaac937fecd47cbe52a6c06ff56ce60f9d26e8d5617e6d4182e03ecad46bb95a8f8155b079dffe67810ac203fa3be7536acfc4ff331d596f77c9adab1e37115feb71f86c1bcb6edadb23978e018b059494a6b927cc0f7c90c069cef23d18eff3f3fdc3fce6c7ef909991576bd772b94a7ca3af40a2bac213322bbd7bc72b5cfb1e567fc674300fbe2bc7c4d31cdcf9e7134377507f364d97f21d656f8b0a3ebb8dca6f931d7c030d55fbc459b2923fd664e814de23bceab452194c366e1be13c705810a238dab88b774d0dd7c19ec726cee31faa5eb78c678782d1d7c4ad37abfbe47d3b4a3e605378becf51b38ad37add5e0b86ddfb1fd782fb)))))))
(br 127
(br 212
(br 174
(pk 9 30 0x19cf9867f29aef9828ce7bf06911f3bc49dcacaed79e67f9cef955fd277ca0e6f52aad7888c8ecf95ffe96ff5e79bbe54c452122ce21c32a4a879f32762aacc6ee1cecea54890b221191d078fe609ca4d22f5d9ddf35c6dab9781fc55b8d6546dbea25279c41fca6ff2b98aacfaa7cd17dd469a2ca80b2aeabcb77f373948f655164aa29b635675d4c42433e75ba4e45094f8d9164560bec68f46447cb12eead313acefb2791ed9e752b3c76edcc426d1cc47f1fb059e2ccb3233412c73e6f19e9447c238a4e5b848ce84a6d33929457235598a0e530b148af29b6da4e375d5b1abdd7522bdd1c4bfa627dfca94fb3051c942323bdce22905a6d3b90be2b88e203e23390954afb45669967356df69dca647894250db238a1a00fa3a1df5cf94d7d52f7982ab22a10f4e2f7090de254da3aa5477d8473eab298e3a669812fb52c152b3a712ca44bcb0db4da38471a7f1f7967a292986c8ed3d1136fbe757bbfee60917cb0d666f059f48c520bd48dbd314c6d94d393816734742f6f7d99047975611c66752725b4d5b01d7ef088e1e7dd5929cefa2305bec8bc9d96579789682d32be9c1217d591cef41da6e72577edc9ba55f)
(br 178
(pk 9 30 0x2f8cb5478d0775c47391ebd6e235f52794472f1a578cfb95fd517e9478c6a090286704f45fed9bd78eef76d5ecad4a32b28569f754b783abfbd40e583825cef5755ee5f6f81edbf946b179f9e0a6c1283ff8473dfb38f2e36f14738ccaabdbb575171bc65db028d3ca329b63761ae704db92b142e41d82f9866bfd8cf7594fcd36a51e3048db6ec6515db8b09423c51e9a2647fff5c4cd26837ec2fe70cabe3c6a522c259e304ca49c8215bdc136f4e1236e8a472284baa257b8f18ca3e7ce67a10bf6e8b6a4595e42656614c1c84be38f53bca2f32815a9b720e72ed8d4f4217b9ccca8bd50f5174a3063d57abfbaa83b97f0432a2b3d6b962388f96410acdf33cf720d394ec18a8b998424131cbe719707fb10694c1b2ddc2d56e8e5e8391741d6ea54af739f04d745f2c67fd4725b848531765fd916cc78fb2560826285e45e2c98307305fcddfcb7fb20f96ed85f154a34f2adc575a9911c4cf31471fd96b8a948eb5cf835150836c7a39dc46b2d4af73356bb23ab14848aa69ce765908fecc9f06b37d92283b2ccb3506b5c91333223904beac4856b709e9f8f3f)
(br 176
(pk 7 27 0x39ad5ced35ba2ac65e934ae7cd484fff47116a7dc638d14a98a6e7e580683ec81bfab52b88d9832b7214578ed66f95e5f271ff077e332f9c3c839989ad7560180ac7578376ab72b2de7fb4eee93eb8e6cbfb2d7e441a506516d6cac85a667831e037da830d706cb178167c0d69b83195654bedae93b1)
(br 160
(pk 5 18 0x8c8d1423cea477c9adde67b0989bfebeebd3e8f95dae53)
(br 165
(pk 7 25 0x1a2d6bdd1ff11b2d8218e6cffb517dbce7bb8a4475363eb8e7fff34839c453130bd9aba159fe06a53fc4b7f83a88cbc17fc4567ff9a33bb8d71d0967e1b45abae77fcd866c25eb531f04b55b9c467cf196a446b569c1c6a98e6b78ee7a3a97e8661bf41a5e251c93496bb95dfe6b5654a6247669e6e56f91ae9635fb0848c349af3)
(pk 9 32 0xb8bead8c6aeadc83c501a2cc4fd95936361584631f39be65996c50441ed81aef51db26f95e471ebb60b1ae735467769f02242410ac6a25a72b64773a985e260fd89ae83a6c060f63a7ffc32090d663c7ff6b304c1f2f6bd384dbb9e62e3dce475753e2fabd04b1b54af0de126eb664464e0c36b19ea644648757531d5bb8e3d33ca60f194fe5bb793673daec7334522b548a29676a31dac158bdbffc17b4e6cc4de8a8f83c061f98eefaf4b257c59be9f1979a6b20e5f109fb9c53aef77cff8e79faad3eb8e9672c624132b0a5916b506d985f4e208994c64d61633779820b5337dfead983624b8e875f8df2f8b5c9b9f149ac26cb21d7b8cc1c9b79f8e275986b127995f0723ebd03ab59375b0781d7e48e9f8e8269f3ccad6221b67a3fac795f2aba82eb50fe6d4e5e94e3f6f866b29fb3a97a79b12dc882e6faf93bbcd3cc79be65f1b6b545a0e9f1b23104c1ef56ce71597a6b31c1ef96bb134bf469a13fe2b055910f391c3fa08f38eb449aa5359fec4fb85f61f87b0776c63d753b2eee39))))))
(br 207
(br 123
(pk 6 21 0x888d4b9ccfd1e318c8945592a38d447e70ad173cc8b2722f9606a8ed9222795320e2228a798d467fc532f097be3ced411193ad4c406a4538d9f)
(br 139
(pk 8 23 0x444ef8c82225f7360addcfff520f25e74ffc23ff5cae031be84ffefb7acb138e6efa99df1116ef4c427fcbbbec29d4da2bbd976a6b94b83111299c8ffd7149114eb2cc74d8e46bd332d0bbd2d1da64f3cddeb2b051416b51f8d47addadd3a7f8998e4b09009235ab1c713353b84cd60b25f0850ee231fb98fee3db6c6a32efe3d33471970f56a735b8a65ccd4b0d74c8eb3fe82632ef1fb2d71cde38a837d1cb4c5e9b3f1b59e73e5aa29af161365d5af8bc1e9d2b8f43f91b08e55d5770bd4c1b7f7fccb2226f8a67c5f2dc4cd5239bca616422236c94cb6793e630dfd37824f94d3672ef8d)
(pk 9 27 0x5652702f79117fb9eb55288c3bcfe979558f0fecf08247ef5f09996134b8c742c1f5bbbf9abce111a50d4ea84da81207fe936ae01bfda33a216b66aac6f93437c88bfd4d4a5e8247bc1e78e5ebe0bfe226622788ffc2222f3f807f4fe8e742ef938a609fd52b2dcf6ecaff25289abfdf2bd36630f1c91efe7317f99e533fcfed15297a574e80d56c707f2f4d94bdf4bb5c5c01f796e48ac791e6c15ff9bc15da82b97612f463b1358464447f1c934ae9d68a906b646a8453f784b07de68cdff19bf10ad0eeefe22203ff411128e4e6526b2b9b33aab4b02667c5d6aab075564963952a6c5eef9ac8eefea77ccf9f4033e3df8b88c4e7d3454c378969ee71e8e4a7feaf14c2262c223e8979fefb77529f66caf9f073845b73e0bf0af95c5f9b27d78e88df62ef936a6ff22273a2e328fdc786dcf2f9cfd368add14532e38da83967d6a23ab29cc3b36e739ea60b3ca2c3727d7)))
(br 179
(pk 0 0 0x0)
(br 202
(br 175
(pk 9 29 0x574366faeeefb78d1f4e95a2fe6f57c1e03579099119625fe43a05fdf36efaeac71f322ecb22e2f506ffef1c4efef7b7539658a1e993fe2d8e2fc7442528a8e80d98cc7e76c25ee4700a7e38f38a62d4e9dd866c8c233bd0ea3a164476f3bc659e2bcbdde222fff906b6f938fc645f11b39ce85146eedc36479b539d57d72c098494858f7e723b982b254243fe7669f0444840bce2321d018bf9e60d0b26267f79fc67088a6d862eef8bfa9c710cb6412cb2f5f577d154fee7382598cc8a351e67be53f4a0dfcbe3762236e126f1aba9cc237cccf1abdc22265826b8386a5f19e8a5b8de3d5245f2cd56db529bfb082ca1dc53477c9f327d0996cd3aae634d6298b11ce2608be67dc8b8627fde2de2edf61559088bd29e936164a0f07c8bb5442cf471ddfc520535f9a7c4e231dfff2296f0cb9f381b6e733df2c6a03e323e6a471a74b)
(pk 9 31 0xd3e7d9cfee2bf7a54797d949f65e8b65bc73eeee8b17212b988e5292382cbdcfc5fc2f9b19fde3585e7417abe76dcb1e9f7d8684b5733fbd2af9839f7db8fd961fb2e2cefacbbf8c8e24d379c9a2acac7a753e95f92ca35adc17e737c091785ef95b92265c5f9c84fc629b1fd395fc9a6f995f6712f9e028d6a773abb0be53e0f47d7723e942f8bc9a0f4fab22fb1670fde5842f2f9e82d5e2fc9c8c4e88c9a6b73835e74ee58090b9bcbd78ef97795ddfaf3e6ce9f73c16bb867cb47c134acc476745ecb31c6814cf670f336ae9f1e9ccde329ac9faf0e4be466682d7711c722539a6682464164f5dd829d298b0659e29eecb399493d84652731cde234ffd8aff201f3e0e1b19a9bfc5dcfb015bece73c9ca637d1d4da391f73f7ce8cbd17c48ffd81d7bd1637f9cdec48fab293be436056caee7f0de9a77ef51f4e384c5343a39a593a9e6af1fcfb0187be7c715f272f51f1c94d5901b377c8fa6d1d7cab8c897c4bcb57f1fc65f2ef84e0e18af91bfc0b9892d1f77cce7c9f2fb9c0ade88df2f35df47c9a0f00d2e948886caf8d5d46a6794e6447f3a2ce773c8e35cb08f174265be64db59cecc8b9196f59ab))
(br 123
(pk 7 31 0xe6445894d91eb297db2159e68b8bc94222123f9a2a7cfdcf0db2311f4c2228a342db2229f95026acb2dd41a9e04da809677ba9d3e7993aad6dc60fceab215b127998b1cef12d9f2cef1784458b8f73c9eb518cc76ef9c8399ca6e792fe42777c9fa5)
(pk 9 28 0x231ac835a91d83e93abadeb392763b127cb5a94c422224fde2f6752ad4e7f46395d89ff26dfe639ad6a6597a98ce27297be1591446f355b353ee60485a3ebbabd845eff27e6ca6194b063dce6b0888182b638ae9fb511f4c9f6211a4ec48569f1bc8897dbd2eac56a17c77e9df4a73c4e4fa97beab39e36c9f4f35adc671395ddf25d6ebe35fc93e42c44224e85cd9e39d9cd6ab4f8889f8e43f739e76a2104e98974bf18b85f25136444223de6b7d39f821bfc9cb7ef96edfce738fc24971df2ee6cb4217da8fa8eb5a739cfbcf17aca0b60ad49ee3d4ecf38f29e5df596b58a39c5ec13cd3e253545275095ac67098b3fdce733cb9e45975b822cb05993f1be4128b9c8222969fa5f710972bbf8267e4266b76672387d111025cf0bb0e89dbb5400c2f6e9f9b77c68f243d504d3cd9c125c6337bbe9f1ca3c1a36c2f670597549fcb33e2885acef04be888a7dcc8afaedaacf29fd325cd434dcc9e9d55a119f76ed84d9679b64729fb516e849679fb8cb1cb3ad4e6efb9e138362aadf62c5f3aa8e0c793a8e26b39a2822f73307))))))
(br 122
(br 207
(pk 9 28 0x13f5e35e519118dfceb74b8d3c147fa3924cab6b919883d3a6b7c90577105f22321b34d3250195d09bd23d3eb94c42b4b9cc1eab2194c5fde6be2b8ed17c9bde5c21df54f332e4e0bcd64b4bca9045fc2b79ac29220a5c46144e356ef0fe234503e55c9c92d629433b0a4ec0c9346249d9ca24fae971ca8e77b12543bab9f2286a8e9773da8af3b390be1a417d52ff4714fa4e9231fc66c23e7c12939894d77fb17cae77e68bf0ee36ce6a8c842ba5fc8c65c9d4d9c44e9d9cab24d3e919f34a778cd9501f1cb0a388ea38ee4e2f80fd5815a3a97ef2fe779092fe223d9621515300f133b9f05ea52784bd5b95f56ed856372ba5a7c078dcecfe79944c49fa54da3a9394c9af8c93bc66fd2580fa9557ce12cbd2e258fe76234d8de136883abea9537c5d344bcf319142ef2bcfee74de13ec9c370dc8f5e79a5e7c178d53d727c08fd42893ccfc3ae0c6a323d7388aa326964b8493ea6cb126961ae7d912d155e9737c6a3fa7edc9f9392632974f87e4fa8c54729fb2220352ca510a2fe8ea5514bd77079bc425e84787eb2b49c0679a48ddf227)
(br 179
(pk 0 0 0x0)
(br 197
(br 123
(pk 7 34 0x37eb22f442bf188d5e47810af8a59834746a3fbc702944888dc2235623d7a33fc88e3b652f6d807deb519d6a97611786a6cabbaa548e379f0aca5b10886e9fa573cf34c72f8bc7f398d5ee319d85fd66d17a5c2233e791973d6a475309cf3)
(pk 9 28 0x991ad44942967998e319e5893b12e5cab9b36c9c6fbe988e45fc829d4ee9f2f73c314b21ad46e31a7d2ed351a99c406c26735bbc668889d53bd084d271ca7628253eab470edb53ec2033599ddff10ce444853e2d59d959cfbceffa6d8774a80947f92757a7d351e6a58dde388d596c8bcbd73c729f23be720cf9a5043f54a9f222318d536766d238e484ce938c69b10f78d544670bd8b585e911088cfa4a98b5f35de45a50332c9fef7c93c163b3cd1fb92719cbcae9b058ce4626d2cdec48fe473111a4e673cd84e212eac46736101b05dff173d77298ae259decdfa03031f5677e0911026222711fd84a6626777f7f088cfa9469de6cfd4dbe2251b80c26b552a75cf3ea54beb55ba6cce973ee090fb9ef273bf4cd6abe7049d1d9d9a1aaf6257729b2b0acf3491382f08f6dd18deb17794584cd36dafad48f17b054a354a9efce5304462b05636d58f312fad5a645c834704ca634db747f5d5307c412f5a97c9d671185f88b2eac47e781397aee97624bec16beb))
(br 174
(pk 9 26 0x18912247fdff9877f52c8e9b059cc3b533e30f8cc534f32ebac9dd10ec1d49a134f90aea9b14f47084b3b0195d5e7d375061bf59fc536f3121a1fe15e2475cb63c7d335d5609bd56ac934aeaf3cd33aad754db9e74ba93baca6033cfc712757b6da7c26d162460fe472eb9cf355987acd4ab3cd18fd01bad2ccc2e95de3a7c8c567d8d484d16233e7019cfbc0d2ea7d26471184c6ef745a53bc09b3be8fe67f665319ac44df7db8cfecb7ab3e5274d17a4efd12aa6fa5f372bf588a7f2f9d8a6a37d558589e1cb133a8c478bee0fe8752b3e1747d3b7596f75af018e4be3713cc4560ad3ab45363ed22ab8e86f2a5bb99963f398e49ef771ea6238ecd4f8bcd3e9d90e983ce951c87be5175bc9d1d95d3ff2964f869159c8a9eef7cb9c6a5fa50b9f66239292117d3a95098dcecf3399bc1b4666eb77807fe9f666cd369cdf51c4f33d28340c214f3ec5268340cfa76393aeacf3f1c670992d3aed8f5891a8642e5b09e7a27d379fc62af77)
(pk 9 29 0x3b31c7dcdb12db33af33c7a3f5b8ba5f2b44a62d61da18d7e68c8f5d586ff340cae358edd603099ba94423b3118c5d3ae775b8fe13794866fab279a94be0349c8cebf9335eeef0ca9b12c69e49b0b1368629150c58faf621ee78fd6965e08512cecab5f12e7d890be3678f4c53eb71f84cbe43230c48c17244def97995d9383b11d797ccf3f88f10ddf834bf4623b7d77847d65fc21893f56231fdbb576bda22bd1cca2815361ae3c389cc38835cf6d9f2de60978e62b08311fec39edbda33e72116321ac79cc84be328cf39b9c716ae0b83663c5f9308e852ad5e7af2086bc7f118e2d149a29954a1ae3c0a9b074793c6317b841b6460b2356fb3313eab1af9951499d0a08e562915cf4a3339399f84b4a91dd54f8cd5b9cd432ac6abcb1dfc3daf01d135e24355856faa7d080fbdcefeeb218e23e37d53e1f1fb84f05f22fb2acd527b7671de963f83a87c7f69f2b9354ceb7c84dee158e4866b1ab44de60d58fe6db8b77)))))
(br 117
(br 179
(pk 0 0 0x0)
(br 197
(br 145
(pk 7 22 0x6790a2ece3718b55e3b9ec2ff30bfd3cefb5b4c67d918919f7f2ad93b4a183ee222ad9f8d8b6f9a36cbe6d1ad3475b2a539fd3fd2aba8ce4611afb13de26cbde6b12737ca95f6271aafb1117cbe84d5bab3dcff8bbbda647b5)
(br 169
(pk 8 24 0x88a6b69bd1d7c45e3c79b6b0d90b175658e11f3c7eb56d37917fb19f76223d6b76d0dbaa3f5af5a2c88ff675f3c4df96ed591114dc429fe6b6f8edf7c4451d7c59595ac26f5a80d3609179befb5322f96108bc4450ee5177f6db65b9fd6260be2e3888d36fb3364838ff88d9580d594dbec18fd903609b3c2e4413eaa2c9f6a26f2f9e3a9b9e78ed7d637d641b7d57db34eb78e0ea2326b9ef358247656acbe6d4069b048441bc5dff5b06fd6c483948cce5e08d8fe68468678ee7fe349cda444eb0eaadfd)
(pk 9 30 0x3dc845fc26d37c47799fe28e989eecf56cd676fbe21088a6be78eef1386ef731d1df2a50319ce27ff58c1965eba56137ca613222044560da558e66846c4f79d18b388ed500fbeff09133a38e2cb37d856e0897879478e91719c26445ee158cb65cf19f96e64984472d1e3dd9e33ddf33a085621b2c22238d5be09b27fb9b6db7633fdd0884ae97abc8ea5b6757fd3a5f610750ac447e442cb1087feecf09ed3e47caf9bf8be4e04fc70a5792378e9301b6505f8c1d51646a9cd08e79585604e94888f2cd04451d4a6b73e2cf1d4a52f57e4cb478f2d91abb68b09ed2be4e6dfd3be778e6111ef6f2db754677fb1c863dc4c8d63c7369471474638dfe5b7e80dfb895cf45d1c8f0ac679ad08ce267d21b0a99cf35fcf58d56c91eeabdd959be533b6862122213935a2a511c844d84f793a6e542c9f5ee27e5b9e6b4db6d9f5cd1c52e27a386c974d8bd4ed477d6367fb)))
(br 169
(pk 8 26 0xf2e3c7a675664d82f937d1f196b019f1facc324a1a45edd1645917f8f6c933f377d522f2c672759be92f689660fab3fe1b3ff10aefa3efa7f9bed77f3646eacbe7aa31e3a1c45e2b3fe74534e9b7ffc702beac591e3b3dbcafe39599449d1aaafe71e78c723e6e1a9d950bab1d2bfeef99dafac10b36b311b5226feb3ad6d88c12c9f54930939aed9d7f10e3f466f99389644403338fd8222242cb754ff339cf51eb4793aeb8bf3449ffb9e516593acd78a545e8777c5f26d594cd288692796ed896c6735b6c0cc9c5d2c9325a79170272cfc31dbd51e6dceb23c462504a548896f5b19c9c2547fb)
(br 175
(br 145
(pk 7 24 0x2f1be42cb4e8444dd6e9e278985fc185ed627a3cceef97cf91a7cd069bb7af1a4f79abbb08348c4440c7fb9de13ff1bf1d18ff23e6de1fb3c6ba539972ac6f9ef895ff2559a8e9499e5fefe6593ce66b173be66aea45c686e0ac2290594f2fa8313fbfe09f2f72dce7df1f9c493192f99c7139ec84253feaf1894cfcffb7188acde73194cec22229d0889ba3aa5eb)
(pk 9 30 0xefb1c43b3bbe256b2cffb8e4d92ac70240c6c1b8e8372737c088d1fe5fefad8889889dffc733f4e99d5e57c75770d87e4345948872e6c9bb763bcd75aba6b17937fe3733be4c577755df044ad26c170acd6be4dc74e7170e24afbc59163cdfcad77cc491031de859e3e6524a89ef9b333ccebb80dbc6f3177cbe211a661b938c5fef8aee67b123243aadbadf26f2227f0fe512b64ee460b9acc7bc77fbef4ebb1e8e89e0850e535a75de43f217b7c279e8fd96e3c444e61376d82ccf91ca1fd7cf99bfdf4706c291bff338de6e0d819e6bdfbe39f6d1d18e267feca1c756cd92effe2228e99fe4f91a19dbcbf806ff506489acce9d6f55eeb1bbe7bce7949b36ec75458e23070e9cc0bf1fee45d6ddb14addcf216a96ede0df7d1d9bf1c4effe37abc85d68f97d366fa3acaddf31cce2ff1c42ff15884d68eb2b31cdc793f88436b18fe8bb54c1d90e242c48b8dda0889b64c6d6ecb0dfbe2ff6c264dec95a67088f59366399dd6131cac256919360377df11af9a5))
(pk 8 22 0x1df19ec46719d89095d3aef6b19ffe338a7df5f19c72f588f888a9dd41114f95044508d19c8c388710e2359d825739e4f0556dc1b65f21c54c37ff0dd1f3cdaf4d93583e39484a4a6f939bffbe1b9786162efd7f7fab6052363df3747c7e77ebd2a1595cff2222b674651193ace7fa7835fe6a9789ee790f0a97ac3ffbfd741843ff7c9be2fef346e9b7c4ce22ecf63d2a5f6b0bc48a559dc1975373fc8caf56887419756b36da78c54d842ff912207de961d6c7beef4a80c36e4e231b)))))
(br 123
(pk 7 22 0x1d7562eca8f1b6db0a5cbeefa8b6b11289cc4b14f239863cdf23db24320fbd7b8ce07fe00e0e7f3df761fc6a94abe79564429114b0dacf373bf754e86ede237f9cc6f979895e76ab18d4186cf80309dccc45eab2ac88a98a521ed0dcb)
(br 119
(pk 7 22 0x21222735f44cff42373b4f84ec21d97e0e111f89077aa4ee611d6442a222b98dd34a3317b8dcf593107438ea49a982673a51cdac7367297acff339bd4a6fb0a180dfa965f5b95ca22118e7d566b09dd69399c87bb)
(br 113
(pk 8 26 0x25aad83e76f8adcae4d4eac6031e904722f77885174b2794c8b89c4c976704cf26f4596db398e4decb9dfbb3f99ded5564efada1dd3a8e09f3c0597360adc36f6b6484a23ea3899f77a11133cb97c47531d9f79fd62112cedb4a2671ca1dce78472c2fc5db6c8b95c463d29a7ddf23b839711f69e52fb388ecf4591e76eca11fad3c4f1c776c12df9e11e596edd99e6f1d9e58243b22382685b5829707117eba5)
(pk 8 24 0xeb4f876267d28c1c6db44ad02d7cdf20ffe09a13e9171bfbbf2e6397dcc9a1114fd59ee9f3e89a08e47f95fc888f52e264f98dde67bbe961198e5e939f5ac20ff55693d7945b2eb044d6f7cb1ac963d49c5e05dbfbaa624d3aeaddb27ac6396cb2d4c2fbbfad0c430db8a39fb9344648aad964f89ac62f1cb38f239a2d3ddecb088bbc4c4f2dcff4fba95f82288990f5871252ae38e13d9fee3dd0ee1321658959ec42ebdb79755bb7ba5c7ab765808a78990c5c45ca2794f52bde54da111b2a5d26dd9e4de63ae0917b702135dd5d6cf8389465b3e2e4b733bdb53a728ab83d8f1c7c1d2e4544357aca241d3ad19d509c9a4fa8ca8d612b69cd28f79ab1c73adb4a29f3893f4a088b3c67cbb05bb65871af1cde56e6ed0fde29de18dbd3a73529c8eff75f47))))))))))
(br 174
(br 157
(br 173
(br 159
(pk 8 31 0x3099add5b2f40777856b2bc75e2af5fbba87492fe2dbb51aea0300d7e322af56c0615bed1f3e378815f8e7cdacc0ecd56f3f597393f4ede4527d16fafbb6408646f6692dae74b93e4c03d31853aa4bba8712a4c02076d2321d6ebe029599fef98402cef347119cec24333b7db2b79aa33ee3adaeb5069526806ba922ea3ead97a4f69a4445594eb8bda933de5d6e4f817d5a65e825ceef1b3bccddd37a9c6ffb307e553e6d36bee2829f5973bada646f873ba9f9256578bca1b4597d1fef9f6034977b7a67656f363ad337)
(br 195
(pk 9 29 0x43bb3376f6f4265e9048b3f99fbc967a8368b9312ce265a2fd8fcdb2e796dc6f4fd38d31653fd8dc96c4626f48aac03c39b4967a8bc12de8de7f37b26459873ed4922ab1be9e3a7df743f80e04e3cde1fcd2914f27fca47d045d3d47e699711d42b1ca2f6449643fd409199fcbf4e608965e37cf8105e360953bdca74b7d517260a29cfe4b5bbbba6290fecc045bfb7623499ab7afdf1ae54f99c04a20ad9c390ec4359711c727b2c12eeb658a1d6560bea6733da13006ba4baf8c1267ee13d42a38e97873467c7f238fee411b04ba6517744bdac16f36b1d45d05c122f7d94e96870bda41aac364105c5d63aa3c26d32afeac1018a2ae9cccfb2f8c5ec10253b790eef2e807ea4f0d9ee107aa496b727917ac7af5596c101703fb5dd00cc51427f489fd639541b7a5fd84b876d77515827c66ed5945a4eac7dd5b74cc6655f74a50e043fa38ef2b045f67fb9b526045f8d0e67817f6a0c0588d493ee814d29119d5cb9916ede12c58c9b46f66eb0884a5fcb738963ee8dff53118aaba3)
(br 171
(pk 8 27 0x36db4c05f0afc12b7e947d49984ad3474b6fbcbd0a4cdbd340534535a68e978dece05f7495a334e486f2f415f15fb7a8fabccc9aa3ef8295168d64bd5b9051f65b722eea5d1603b05a6ef51a4b1134cfce32dea378eae97e93c2de9b33eef26a3ecb438c649986cdd0ccb87f8b30a09a4bd5ff7cc32a5fb38965e31778bdd29533f3ed097b49a8e918c4ae8efa7691949622fef1cb18d48b3e1730af99c5b646692fac848ed77af44d2f57fdf0bda5ce4da0db6c1965a593e4a2b09493275da3650a41692db25c3896db7a60dbbcce9f95fb)
(br 187
(pk 8 33 0x5b85bb540b93cc87b1620dde25807d242d4412491e8269c4b0c78168704a2c94efefe129c5dd51b79242f4ca960a8349dde0945b13bf2c4bc2c412a0fa4e054560fbcd0752f45e928c8fb80ea0c8bdf43a3acb00e6f8b11ef8a1dd83eb2a3af357e875065e99283ef22c126e6eed1de16efcb8de92cd32d0e14a5c951a2f4c6f0f5e528bbe645272082b8f50ac136dcb91e8a48b0add26361b7667d5b36a1d28b31b61d463363a43c939b562f12977ed506ab2dbe73dc722577c39cdd85bcacc753d418396f6c85018ac5fc87d31bd5b2e2ef9bcf8ac97ade379bbbd2fb49f24e372f7680a06ef1b1719f6213ccb2d2e1cc924ed36e3a892dfb2d311e56f661ddd2a4195da717f7c45e5eb14b11dd9abfb)
(pk 9 28 0xdad15fabfa2d4e4fb07c04df84be3f8bf97a567cd4d3541d5b9116d9045fd5e8854fafc5e8730aea9fc1f4bfb3bb5603853e1acef4dbf12f12db6e445fda2932f4244da0c5ebecdcda57a5b7a6d2feab77e487dfbe125b7af8b6db35f8cf8d19ee188b7818b6cfe0da09b8bf87f8f9144db22db02a0c9a39037c5a75036c807af7d837261b9a867ea7d929161bda92419f0036f21d01e7db45d0497cbd6f7088a0ba3eaeb78146f51ef6fcea9bd9a19c9bef4c1971ee753fb9bc12412f45e9b9f6375b692595bd5b904bd4966812040763de283e69cfaddb744053388ee396da837e379ade30d51f01a83565e6addf8ddf6f43bba2517a3b9587f612097d5e1b738244ea376f7d57e014f8cb13ed9a3301df50499abf35134e2de31892e4807467d4134194e46ef89a5e2afec28b1594cbaa4f60897dd6f4368b69b78d6e092977cef6f1abe2055192a3b5b)))))
(br 188
(br 145
(br 112
(pk 9 31 0xc46f31eb11eb2837621597adda98b89e1eef9d715268bbb8ba923df53fcf565128dc9a734e6efa88c4e4eb679b382032297ab2bbe4f1cab3f8d5b3ad16541aca7cc1eec91e033ad88dfd4b83d275876c4065e83ce6ab2efb4e59a4cf757ba758ed09b2db6516d3761c759893467b74afb5a443f5e8a4d82795bc62bd597e4dafaae83c9d4723523dbb3eb3c53a4a17e5266d4265f74ef81f7e3018a5cceaa89f704624a6db870e4f7dcf70f62e03e641e97e377f1b95c06ad9a55b0195cdac5be76d479c628bb44d52bab7248acb07ab6033ea968811444783c7fda423b439b7baad9cc51d2296f4df21506c837d5173aac5f25e83f647a39c918811481924de0e0ada45eb17741da8bd46207c69256781e37e2b989fce925f945e53d3ba510334c383e3877595e54539bee4934a28caff2780d44bd73b8323deeceab2c99fe625e8a2a6870172e97ba406d53aa626e31cbfb)
(pk 8 25 0x4d7d9a58a0ef905c767dc51a6772a73928fb3e6033ed451773049154b7a5f3223892ad3e701c6be51e52bb0c522a973b31e377f6ea82517311361df27d95f69f3f462a5d63b1287fce6d9f6043b0145db46dbdcf2fde587e7962899f7150fa4fabf980c6e577d0587e8f3689927d673487f7048946d62a445da858249f39f5444a44a932be980804c3f79603a7816693dd49a64df4250914a18a65f58d452a63d6095c37a9e71f628f78bd66f11fa5826939134ae1efa9f24d17d9eeb6095da14de6f7e9d6aec7685251cb6881a7))
(br 117
(pk 9 28 0x1fe667a08908caab0177c8f6ecefe9eed9d62553fbcb1fa5bc7a63e9d6ce4ddb7b89452422e9f5fa2b1be9dbd01aaceb57b8e0da89823d571e4c7a1ebbea4fa05db327542504bea02d3732cb82ab1c62ceb678f9ab65145da7dd344fc5c77d73873be75e9b73ac0134dbacbdfddf21c120345d9ab245d9e69ee8f5bca257f93ada72c5e8dcdef7b15f37abc7f306b2948bf810a8f97a8718f5bdc0a49a69efe38c4df75810b164aede3336f41cbf2a0c8ebf46e19f5be578ca8bc767ea3b7f57895c36d13ad893495af17ba44a1bebcdc33d3cc6cbdfb45f311346c0423ab58df57f97a059ef17dfe3f9b95b030397bffd5b2dca75362b1e5f4380c394dceffa809b61754eefaca4f65df8cb27ed2753bfea129b9a40cef6f80aa204288c6356cf0f9baf79dedf2af6541afdf30a49d4ef7f8ffb50fd61580afcbd018dd5b95fb)
(br 166
(pk 9 25 0x6907fe87251e35d4a6137fcbfaf10cb2a6903e26b481cff4a9b9f27574c2e22e9a4601c9a873914b4be5fe066889842a2a312851d9932c716b290fdd4553b4c32eea1fec83dbd588aee9b68b7946cd35ba2ab813d28a3b5bb4cef09ff8cc0e56e54129d936adf5163506ad9cd6e52771719a17743b33873fd0e66062df6b4c399db357093e4a34a8dffc065722c759605a79d6b290a2c6dbd3eead4e09bd724d3d2a7b73afaa0db45a6d2fb29bfc4a13ef7344749acac06f97791752f72f9d9cd41c09a277f290dbfd46d33fd9aac029a55928a70e096afec57ffbd93b15cff4d7c80f78cd0e03eb2965daeeb6d9cd214584e3aa0c439dfb4c91e19ab398a28451ee85d27a1e29f63629e59962636a9d39274f48cc432439f949ebf2bbbacb8b2b2ef1dbca6448e997c4f244fe58e9da46d32cb13ebc753dd144a0301ccf23d2669b996e84cc667ab2924db19e58cd3cad81539f3f6cd)
(br 75
(pk 7 26 0x14e34fde5b0425d355b7a6a8e21c81c577314bae540b258fed44eaa1775467dadbeb07c07de35647f00c24ae27ef49a45b1e69cb1cc8c39eabecbf697cc955d556deacba2cca765bec09a7874fb3eafda5fefb58f66021312aca6d9dd14c53bfeedcef0490aacc5d6faa3678f2c9af81351c51a9560affede48db7f628f5bea8531012124b387)
(pk 9 40 0xf043df6882fa41e6546d37548e9b84d5651b14a95c0467f4fe3b306735bb1c41de5f6cf9137f2542c4af719e4182e9fd8927757d46d1ed8ce43fbb67e01bbf09b2913de29b40bf78b8736dcb22cca7c624ec6fae084c9347963ea83f994117cc8eb3cef23ca36521cd316fac11cbaacb3e667e989e3dce67cca238c59167e7f7d56504556c129bfd466734e286b8483a448f45f0ebba041a2e9e8a841de9a2d071c4911ea2a2eeebdc081733aad158565d108b6a98377975a220fb42cf51184fd266e60d9e883c3e589e9a39a577d8b9ff8473fa94c2641d15d50d4ecaefa8ba44cb4790e843545a28136cad8ab519cd9bfdf5f5012b9d8cfbc512680ebc48467467cc06257bb836584f48a58f9429b31e817cb75453ab1183c4a131aacb33c5145dd54f128f5e5199f8cc8c26c13484d7eeaa4c8f8a09825b1a9d5ed14a10ccffa61e81a710b2c8ba687b70904dfeefbea09d5a55d52b98bec9)))))
(br 185
(br 183
(pk 7 25 0x3dc098bb699c7f2ec757d36f7897b98a7b99a70f5b60e28bd449a903e2fb9a3dd4c5916de53bdd2ddd097f7330e02768ec84deef94d444bd594f539aee92c467121ddfa677b6f39cf244bf788deeff25922efaa41fd84604a9a3)
(br 178
(pk 6 21 0x1dea543b4b9c0cf999e05eba17193069dc9152b44642b12b1efa47557472ef19f69655b491ae47f3bffc77bed0745c077399949f3a0fbea94ba5f)
(br 193
(pk 7 30 0x47c5cb1f2fb4c824f27cfe0d9d83c4bde870dd5fad8363fe9025bc5f4b119ba3f856eeab2de35793c76489046d6e4b8ec7ecbfb37a9c646ec510f152c1e2355865e6aac363d2919f7e90ce574c39c3a98cd144746173eda2f1cbed355f38fb83a7dbd349933efc257397c971b1bd9a3e565179f03fba7b8cc74e7de9dd698769d29a5f6695f73b7bdf)
(br 198
(pk 8 25 0x529474a8a2a2e1b20bea760dbe602e36bedebbe33c0751ab2bd3ed88a3a6f01fbfdda653bbceffb25f7ae72eabd14abd1b107be29e980e4a6e84a3bab349bc7effe39afb2ea76ef953be3e1bdbd07bbcbaaf86c5b71ff716da3b2bf4fb0bd334a83ac794c533b7d51a499a56b656c3f8dfa5f5258c9d947070efbc6db7a6e9591bdbc63375ff23a4bfa02dbc36f9812b75f14e7f14f4b9c96fb11e9bbea40bbbd83e2ea3ec83114954e41493ef68eefda587999f7fe5d7be4390fbb77bfca5269e69d306dcb9043bd236029b5264da6664602f26dd9f03f8786cccbf4a24afbcc7ab67cf4b4dfeef4d)
(pk 9 27 0x9fb6eedb4f259ff56c16403e838444f32b9cbd39a28b3145a7dc0fa30ec0b0f4203cedf7d5145f6be3ee0e33a3d3349f643a6a425fec3c53d351b9ca5b469b3093edaa47ffc074788b333bde876307ced3e2e1ce9fbc7f46932951dab20509e970e777fd46da6677424ffea9fe3383c589f0bfd34879a79dbd6f3fd2efc625798f26b4dd56564bfdaf1631e7fd6df5cec495df51b1bcad95bbabe414bacb2b7518e52fa3e57ef9eec1f7c41b3b47c9f0f2cba4d2bd39a69594b2879289e9a03d3e2e7b8ac6781ebdef9f74e9432d2027687ae28f90ee53935bd2a413fd1d46f8c0505e3e6d14ee7e4dbbd474090f07fd34a9e5d54e2ebed1f9725cec344dec754edd09becf9098f8d212de7fcee09d28df888ecfb175250629ce04a93745276377eda74c8ebed4ad2f90b2dd5f24dfb4580ea30906ad87af9a22caa5992fb4978ac14987f1972dfe4204a793f1d23ade65e9adc668268999bf9c5e96dd284fbabfc6f8c1ef926a7c5f67e93dda6cb1946a399059822b94501ffb1bef)))))
(br 176
(pk 9 32 0x1fe6603b7a1594b7e83ab7752697c360937a4e2e9be412ea26fd88d46a5065575f58f14648adca48f25b67ac84124d8e9bf9c0a0f4bb4ccd073644f83fda2c4bbf01fb76d89a5e97451039f62b1455c2b91978a3d7ce74580bf6827d95cbea0e4e1945c913409bc68d6e10541be65e346668748cf7dd6cfe1244633c148e8781edebab722158cf571cda3d27f47c693799507cbeb70fe64280a5907906fc5654b752f83d7b9584bff17a461b048ba939be4136c21c4b6db4999330821f967de98bebf56cde5e95c2b337b88d27336b26981c365c5b6e2c294f250489a19db46334943a4d36e8b9fce402a3b4a07995a681e4bfb0ac075b90e9015a6f123aae2b8d9752593452bde3a8b90879986caf5e539f3feac1cca66db69c7548e6cccf09f59fb1598ec38ae3fc9f48473e8b8a756067f95ceba3018ba413ffedf8cff964df2f571cde01aeb3eab6567292e234565a1d71d5fd268b73bed41ab61f69664ae9399ab8e234f87816fb8f9f6710cd7866fcda822881824096f0cfe30cd1b1)
(br 200
(br 183
(pk 8 23 0xbe3b5f192f5d0797ccfa760a834545bba1dc3a8da6af378dff4ae21c0a989653559df7f24c7577be4f9f38be5705d15ce392bf871e7f7299df24e7298b9ce9658d152227b9f2c05cecae03a9dbdeba04fc8f8c5d7a04f784bd9eb1915f15eb22febde5a140b6f364111c824854c07c71ccf1fd7e5f27a8537b05cef9db74e5b922a0e0e5797a8b29d1a1f69ce7ffba1c047f008bf4e9a6d9f13ac939efcab669ce02754f54c925383db24fda6dcb43adddd4b1b6f0a8319f2eaf2313c53a703fb)
(br 169
(pk 4 8 0x1ffd7f6b8ed151afc76c2f9)
(br 181
(pk 8 28 0x146faca43de9eb2add151601816f413ff43b740517572131caffc261389df418cd0ef980397838d1ff3223b65be595add2ec2deed06c3b6eb7b7e3bd6d89e2fecd63c12affbc7f95a1c8277e121eb37b4c9745575bd1fda6d90ffb4df4e1fc6a15ab6eb5944753b3e72b011ca00c6f09bda74a699b27f452bc9008173fa588a0a3b41d5b0f015a60f5e207f59a725b5959190eef533694f1d529bc76a0fe845c3fe55b658de45f9fb1d94b4c3b23295badebfcfb9703df409b60e3759bbca0cdb4a051baf)
(pk 9 36 0x475bbd6f3496ae0eaa0c0ded4d3ad7a7fef43f97b5915e287fbf0e51343f87f57fff5c7da8e8362fe410ac2653baa486effae483bd53ab8e7a65072a2bdf941fd57f7804f7beafd5c4b465c753afcacf7e13fddf073e9186cedeb7755943bfc3f83abfd44124b6561e778917792d0e0ea7f26bea7615c367f07bfd78b2b57b9d244a83936b6117eb0fa507f4b9d8aea33fce466852eb7538afa695ef6133d072988c1e87033083b97535945c973f8916e8775b25fe96d91d4d41ccd71e1de98390941d4e9e459cfeac114e7796b725ab83c8bec907ee9f52f1473bf73a1c8ed29dffe2502007ff5644a4b216ed63fac2b2db47507656390169b08ec912fab64d29c3f440f617941720856cac0f613f80d7e5f34c6c76ddab7f60486c4baf6f12a97ef7d26a8df10ad5b018135e0ff9))))
(br 194
(br 183
(pk 8 22 0x1f7a4b8d7f24b340e92e9df6ef7e300ecd5ba934c39b48c521228b7a6f7bf9c2349e2cc449f3f807276f563ebc6f5de51e7459f616ff345493bea41bf1b061192c1eab3064d21439d9b49adea4d1984e68a749bd707ce64559376a4a7c4b328b73b7ad11dbfc10a04a9c085fa76f18a62d5c25990d80941fda4d6e61e74580709229c409577e30cd18eeca1915f694e6db7a021333805afe101559aa9f3384f45fe00aff79958171767cceab7f9d846cf97)
(br 178
(pk 7 24 0x578769fa7594125f193e2b0569fd25395da5f607154e57ef656e0d0efb41ce6de995b7aff7ca1d16fb3b3bff18e29561193edf8c1203a52968ce40974f154677d6378e2096151d8f307c15f5be573563ac9a3904d5bbcaea55f003a5953e6839915c71fc5d2bbad63da4cf2f9cc76dd294062ff783c3b575581)
(pk 9 28 0xb9ef506fc6a36241d99877dffecac04f7a5d6e8a051b06ebce684c77ed6564b32215a289f5ff20eebcdf1ab88b2bcb99aa304a1c3c5efd9cfa25d5bc5720a692af9ad80d4a1fca515841b658c97f190ac1f495061650793b115e2506034b5641c85d95abcbe34951aeac2c4541d0a0ea77af44bc11bc72b8e43aeb0755064b00d7a84bc4966f17b4bb4ae492976beca0fa59ee0620d1878cb679490edb14daf997c4c1fc14ae51519d8ef0f578b6c0c0e689bcdb6922bde2a31284f39c213283ef3fb07ff4876ff68becde044bfc83cb1e36d29365493b76935cb2b4bbc76f4de57f901cb1e9607dd48507af1f35e5758f33c0ba4baf586f010dd78952e424d2592bbd7cb4904ec951da2c1ffe191db76af0ac4bb714d38176fd293ae57fa2eaca0ede9c8961e7de59b61ccd165b8dbf1876dd4a9a46efc87765057593ec2bcb539b62c3b1b22d9d292a1b02f7533d4e139719a5409a571c9597ef3f80549a881060ab2ef1bea03a5c8a4a37a6bfdbd30f748507294395c0e7c43c9dfec3560f8cf87a83fb049094b9d25b4be5e99bcd21d559347655f5a8dfe5723)))
(br 133
(pk 6 22 0x2e4bc69d6377d39ef78b6da5556838487f8badc0b6977a2e94a5c7531d515ccef04ffa492413dd117da64b76d427a9cd335a603)
(br 123
(pk 8 27 0x1b7ac9a9f3380cf51900dcd78e2e9b72e9ddd4939acad3498c33f15fef1c060199b0e12bd44eb5d36af8076e497343f99a2b17cce91a769d9d65f9517253b899dfe66d5877992505715789ee06ee9163a9523c6a2b25d871ee16932283aabda1aa7c6c0bb70fddd55be45655b8d40cb8656f88185cde5f575a47f4ab4d964b91594235ea4de5da6d1440eb24f88f09a4070e1fe484bde1fda536947baca7f34f745eacbb4d3d6429ddcacda6d3f9cd399966c8f596976999a732e88feee927536d07dd58e80b375c26d0e74b380ac3fe45ad9259632b70c8e2a72f56fb42f42f10a1282ea6ed3b383ee99ec41291d4d2e98707d96da0ef65148dff0e3543fdab71abbaaf7cab6f1c2ed2af8725f7ca3a06954b)
(br 193
(pk 5 14 0x1e399f712e97cc39a57c0b016266a2e43e9a9d2aef21)
(br 127
(pk 4 7 0x511e9db1438775643fd09aa34aef)
(br 203
(pk 7 24 0x261101dfe572f572bc52afa1277f8774f94476eb1902c82578b7a03a547633ee8b87fc58590efee5cb170cb78917fa7be91a8a23645e7e5d27689f045d6d91f9a6293c73167a9cd217314fb4c884d8c7b65e63cdf595f4bd7e339a8304d2b4ccd)
(br 53
(pk 6 14 0x1bd6f392ba3a19512fc9699cc23137452e1d96ea9a4ec8725d280e451361e2ceeab266cb8a21225)
(pk 9 35 0xa34e02e3f23a45cba5e2bdb88a27260fbe52c9d69c4b6787a1f976dfcc48ce5ecaca1d55e2b185d2a05378c5db694b474cf29d393a8d54be52b2d245983bc991642ff1df1c4b33e1c59462d937a1dcce357cbebaca212e38ef7107c8c28e0fe9a743ed2756ec63dd08ead7c774be67da511fcfaf1d4f539a7d3787ea729beed9f79a08934aff07775dfdd626af85d933d5ee369b76e3273414e0fb77ac4dae611d296e6a6d3070e6dab06df5817077fbdccf63a9b2e68b7734ca4d4648f910c9d95c16dd3983e2eb0e8a4ed37baac165b124b9bba52b9afc6f743a58a593e396f9584315eb5d0142af66e3b4aefc69262efe33c541c518772e3dd574e69ea32cb49c590e5589484736ecd0a0cedf52aa0faf13396d876d29aff5591726bfd8eadb6735747460fb1f887ff929e94630fb4cd2b3077e3774842404403fb97a2519e5fb28fd26091a9e504a4d652fc5ce6ff19eac28c5f1cd2118ce17627b9948be562ba0ee463c7f8e3aad5e932eed0e2074074642ce69304a1334454599e8e3a4c13b7bb2e1bdf58a5c8a946c04988961ddd5bbe9cd1a61df51ec15946a9311d3b7c892c6a9304a12b86f05c98a8bd3)))))))))))))
(br 137
(br 122
(br 101
(pk 8 32 0x312e45fd296695eec91f954b88d3679a4e6e8767fda427599349abea477b893e9533667c670f49f3e9b7398df93fde0d573ac4b4fb19324e629f332fdbabbe983115f5a54dd3dabdde5702f773301a4e533cd37bd016be9327f4cdd2e77a23a79b8c5b20431d2d37d4dd4a91dee025336c7c2599bd597799d5b4e8def323a88d7292bbd57bea030def6d326371a4cf6bbd36fa80d26bd254ec04c9c46729f55722a12392e47022591cc82395eb3aa931fa4e7b9f069e81ad13d13d1ed2698a9b3da4dba084ce564eef613cd5e9f3774c6db963ae0d1ae37ac76373af4caefabddde7b3301809bcc4565bc76c63c4885a772fa3ac242230297a37698e406477780b5f49e6532f)
(br 106
(pk 9 26 0x16824fa89bee3f07f2d76c942536cedb3c953b199c85bd53aaaef68b2cb12a4d174741ddf2223bd58ea735d53ddba091da5dcc37754aea5b9013a78740932d1d17022bdb94a934b0e3d9feec2d91b824f3316b8e544f705a175868364e75c4a6bce9aeae37b9168ec0f1a682f5d4196d8dc1e12bcd4ab73f8672d2b9170ff70fe5c0feb35dd69317addbd4211c7372c4ef1ca2eeaa5cf6320d9e8e379699927939f0bd6b91e67b6d8ddd643bd6e9b27569495eb64181157318f8b9d7ee76d1cd25a3af122dc216f8c8ff580f857bd6e81e6f619f295720b01f6241473108448eb1b4adc0b091ccff1d52f688efab489484a24b1dd58485f711c9fd761d55abe2e6a9ae0bf6c6f2f39a4b135ea3dec95d5112ce68ba2f1bbac5a393d42c7bf948f2e0586eed6aa1022428f02228a1017d53e67ac6471a11cd53c69e0256ab7a3eecdacc3c67ac999)
(br 71
(pk 7 25 0x35cde9b1d8f4ce79a7c95ab17d4c2a0f3128b2c231e9ec68eb1a964ffba953a9552a8360fa3a8b8ca7d269636cb90887e616226988458ea259183fac4b5349df10fc19c14b1ea94162f53c877eb6584b48a1dd96d7c750f64ceb65bbfa1022f31e613a4ebe709fa7dc1accf66eed27733d63044966eb4c1266a51f8119c674b0d1c9ba157d406ab3d80b4d96e7b7)
(br 81
(pk 8 26 0xfc4bbbcca2e3b1bb334aea92e16f623b98b937556b8e36ccd1e8eded4c190b27dedee6e8f68e395c46bb431daf7013347e478f4a2b890b778229aac1e5e3685944241fed7b9bade92cc556eb1db04842a511e841adfccd1cc9963614992db5d5048418f44b97e762c22d6eca60949ce6bea7377bad4453e6e9e6668221528aacf6029e13cce4b3ccddda7b55a2f6e239f34f80a5dd54d9ccd13f23c9f013d27963b7348a6721ccfed1ad3)
(pk 9 36 0x6594582ac8b468223f269cccccd374129b0e67f2ee719c989f4a0116205cea3a6ea58367ddfc734f25cc9716645c096673374e769ce23a4eb9e7a534e5a4c9d5f54748741177f15611903f695c5a1066d067474d9ba2d0476d2beaf6531e5db3e4fbeae728822e6ea93e513e62f29a2e1636a3ae27342a6dcb3914bb526977d5172891de6a592eef279d82d25d28bcae3705ef473d28c84195dd51d8e53e064b94b961523c7a475b8fc9e2f048134b2d7742499ecae731e908dd773747e32219767ee2111f2e06bca973120b20c851e0f08fd2415f8b67cddda6d3535dcf260d58d56d3660d4bb9a27dbf593e0ab9cae0181044d3b4479f27cdc09b77588f2d17fb99647b5c12b7739bf2e1d93fb5a52c32c4da088d13fee7a7b9ec9edd0328f3776a982d02cd57db)))))
(br 171
(br 145
(pk 8 25 0x77148f1fdae173f9bba79776678de3f9227c70978a37217f7c02f74a2be6419322c1d911f172faba328d5feab3365417ae5e547944a514fc60ae57fbbeb2a3d6eab27844d94543b916dd10aedbbee617a834f99d56a57060b1abbed2733372ccac35d51c5a4a22539822b71fa125484511f9cc85fe117765c7ac99bb22efac514f9538e5b64ea47bbe5f49fb8d96ecdeff0d55990e28f77f1a86df74510c786a07ca411334dddb8fcdb967345873fc7f97ed05c2f6f5292b1f5f89bae4e9ca36cdad2c2be375586fd53aad2c4d3dfe70fccf71eb95b86b2d0fa601708ae5db1e8d6ecbe93774dea08bf882c53e19d20c8d3b22cb8db15dd33b48dffccd7bbbed357)
(pk 8 26 0x3fc3235b4bd72bf0acaebb8fe671d9b4a3142bc5de22f9226f2d36ae4ce3b05d14be6432bf1181436ff1a5ce98a21eefe936b125cb9e71efd41a2dea87f08d362e2898ebb4ccdeeaae27321f4d08e63b61507de45b2c1e8b9ea3f27bba734341b2c646ea9967a656de67666570e43db9a64c1aff6d1d854c8cb129bccfa2ee991211e87a3442641bd2438a83d6f2e3790fb588360f4111d50e394656ed313d164123d6ec11fa4dddda1a3421494c4b67c4239faa0b43991ce65980fe7bc48ee5637e11bd9c19ce32e8f9045e760dbb93ede8dd1f5cb1ab))
(br 178
(br 112
(pk 8 26 0x1edee47535aa5735c5e5b63b7bed291286945a3ed0172d6a85b7e475011aa72b835cb3e5c9274bebae56f55d5fb832445fdfc979fd75f97c5e1595c82420f1bbddb573d52e45a4613fae8e815bc465773401a7c1476d20f5f93446394346f4bbf31ec31e5111df06b1847b917fe35cbde017bb697ad29f6e8f54993f1406d2375c9270f9d2e79dfe1d84a28a75aab79777f23b9cdd45eac6a8d511c948f1fd877623feae71db653a6ef48db76d965737454238aaac76c40d32e1f6517014b88f577ca4722b4c987f8b348dd3a4a4d1b3a406b1b5c8fed89d9577b2b1caac856b949aaf254dc5ac23b24c0c031a174feae95d8bbba5)
(br 169
(pk 4 8 0x332d2530ecee15b9aa4dc5b2b31)
(br 117
(pk 7 37 0xfe956cae46e87d2f3695f22efe77b9b642abc4982e0fab22a4755ca37a445e08795245f8c3454fc6874952fe158e2acd284191d5f56cae579acae758473572977a2f75dd529268224b3494ed35c3c9b36e962778192bfe2d33)
(br 102
(pk 5 15 0x1de3748fae8ba441fb4c42a35fe16fbb2ca5328d50e93)
(br 113
(pk 8 25 0x4b92e471cbba7b6961d33229bbdb2f8bc16a38d9e3d22a527d2c472f3fda52bd48448a922922d51ccfcd53bf845dd61d45ca5698a4b9eae3b406459f7d47287210967e875112a3c6f009bccf3d7f83c7e238a9885ed52bae4b9edc58252b215dd2b91289892d0e424fe1dd82af287b5fc91454108f3d1b291129cd61014b9ea4717a7cfc2a8777517217cc275775cb5d2d175fa2d71da4721334cc2fef0ae08d948872259f99ed459cd2eea5de1e97a7ca515cb)
(pk 8 31 0x71e68a4eefe25018fc5ade9bc12c1755a401254ed2f783cf40f175bdda078fc76d215930baa4c5fe22a388a97daa568b7a5fedbea02037e30adcc59e502ae6023504b7a03e571687f05608dfb4dade80cc103721bc08ec13f5009fa5c739311d27694b824ae1f16ee916a5ffee5ca441efb8db0788f65775728a9bc2625d512e23f71cafdaed23b1a8b54a09014f4affb4c62c05d923c8b522f295d548a4f2c6ebdd0849f1e9394a5cc9f680c5bfc8491316123e1c23809c7cfaba6bdfc9c5e370cb026297beedba24a9743f80b675c3b6f1a2de71e0b3e3bdbcda769d64457d25a451bcb5266e991334e787403770dfaf72ff664981216827bd3a870204ed691b8c25ade4eddc1e6d6211e4e2aa541))))))
(br 185
(pk 9 33 0x2ab96bb9a3b4b047d5aa64326ef540465c369d1187367cbedd316ba4c2cb18bdb99b0c9ee06fad293f963791d2c9f2d12c2bdd1d82e5e6160a6f5ba62d71d817b75fe0f25dbc6f2d49e92388f328de1177408fd4d3dfcb95207e59936dcd823d2cc9351694d1b70edce1c23bbdd577f60dc82d963b424f82979b7cb988bddf1da9896ae33e7cf30f4a8db01f595728e5398b53a658d864e22f6f4913793ffe45844a62e4667c6d9225363aa4cbe2f28a2ed7523b31528fc876aee3ba3d1abbf90abcc51608b045e7347cc95170abaa66ac11e955979aadff98569701b49bdbd045d51694bb45e87bfcaed729056965cb103d4ddf3bfb4d5f38efd7694a8c8e268cea4d5b1d9042d345ae8e9055b0b74a74e6b791dbf35ee5119653dee65c0b394379da3af8afd3ad769239cea418106dff8c2d2e5dadd9f3bd72f31a4b522571ce456e81b68ed5b20ef46d107fbd5e036257e8f95c36d75cff9fe49b054a99fe2d2f77c9f57baa8bd5973776627d99cd36478f8d8ea735775c8ed7155a950e4bd3)
(br 181
(pk 0 0 0x0)
(br 183
(pk 7 22 0x7ee712c165ca3d8234655f069d93d6e6f01a3947908f57d6527adc5bb45fd74b4d8ec847a15bf1a8323a1dde5df48bd4a28c1db16d32ad72d17553bbbca6388559d571cde6465d5c985aaeff)
(br 206
(br 81
(pk 6 27 0x2e5174ab70adb24753cc72528d49834fe03a5df118bc7642fa9d5ab0ed4cdd258b5a63226a9)
(pk 9 29 0x13d20b2b4723ddd5cb0a1c0f0ab4c52dcf387a6a027e0fe7990fae5eb9945ce3b69970fd2c975330968e753ab105a67bf3aae4c07a75ae2d179bac23943bbe6f49a59e66bc5ed0fedc6443e90113b2e957541293877d28a88dd516f3adc762f77fdc84ae3bcef93d2a2e73472ef808e45dfd6ec10199e2d47009e90f26172f3d2478eddf2b8b4876805de571a3ab2b5602dcd32196d4bb9c5e4396927528123eb89702411973a985af706d2aad4186ba655f3baa094bcb007ce23f2dfe6bba1c07720247525de66f90748ec8bd72b8b56515dba019e8d15cc5b68b472c247bdc368701c9d561db68d06ea3c6a999653ef8af6e7b8edaed90a91ccf6c3d6cb69b675366bc98deeb86c469d6ebdcd72f50615aee4eb48f302175eede478bc46eaa6cb43464e5b9583fc9b5c9ba65c93a368eaf405ef93a02344b55e8b91cde2395ab35c35df01242a6d772f55cd7366ac64ec79836ad4d988e87f474d3de04bcc2e5e9cc7376d1d26da34b797a93bf12ca7728a273328df5e9bd724ca6f89cdb4f34daeacadeeef9d20872919ae025e6b8099b6bdc6c027600fea028720ae74c2992233aeda3b20abbbebba9))
(pk 8 31 0xce922eb8f43de12d30a2c9c328a0607f791c93893edd203166d1caa44b930cae509aeb90b52d41bbd7721570080c76194b4986d36eab9fdc9345927f72917bb4f79b7551739bcc3d7d4de4d43b68c8e43fbe66d0ea01eca756377e4e3cd3d023cc933f95ddf6d578bddfa4bdd77baea410179b178ba3f83a935cecacbd06f68690fa68f8d32a35d3ad2facab44e74a81f9a69a0dd536ec80c9cb417e9ff3fcf3495198eb69b4f30b25b6d957879edb1e3cdd5474127348ea0339d71e71f5d595a834e8d5def7b932b4ab49daeecccacf7024714694afd75dc546622f7f1965a55360b4ee79a073aaf17baa00f4ec9a5cdab12e4be5937deafd77f8569311e1e3ce75df1780cde33ab33c76a625))))))))
(br 127
(br 136
(br 172
(pk 8 29 0xfc0d56669bc1642294d49f7cfd1e5cbf7972ac943f27a88a5cbc111e1e42bba7556629f3bc965c97c2cb774a28b94afd824f6bbd885f51c9725feb45965fe41b65ae5fb7ac78db02696dc3cfe86bcf0e049f79ca5f7689bd9e21609491d6e3f25fde9cf728b5d7e0bb080b7565a1cce286a723e68fbe4de3407d28695de5058bfae0d4e5754eab22fc74f985c0fcac6a872b997cdd5293e4bde7d3786d795f5d1beac6eaaf445f62029cd7999)
(br 207
(pk 8 25 0x38f38f7dd70ed3c578e81e909debd39ae07fd6f35e94a7d1208cdf5563329a768a6ca768944823d27a99f4fc3d2d12a16694bf8a25090c8aca253cc9fc7908f3871e90497a728b053e4729659a9dd148ef5cc8356e55a7bba1da996fae3aad732a48bd94a5c12acd4872975420d650d6bb3304241a334e55a1156345a7e1916c5d92eaef3d2f935a2b8872f31fbaa699b0495c465a3cf2b0b6f15283c0f0334a9807f42d52eb8ae93b124efa379ea3e9b688ae820842f2f09a29e530ecfd14973f1a5c03489bef34be5a6e990b9f4cba537a3eabbbf94d12b9a4b5f476c2626f2f)
(pk 9 25 0x1d91fef33e2add0e1a838fe522370606af2687629d9e94b41d96df9e69d0cebec4d99f7f8ef529e9f24746fd7b8ce4a79a7c33cbd3bfc8bb9eaca7529e6ff6ba7d56cb4386c50f11d0f11afc9a974f988b55c0f7d4bb5d4c0345cf6af7c8170f3cd0729bfcae62faab25e740f05375ae644d1d97971175669725eee53192bb836abba055fb2cfa799cf56cb36783efe3be9dce19d9706c83049685a7bce98a7c79d641eab03d4e6c9d5fb746f318f2d610efebbcbc355385a644a525b84bba2c66f5e27a531791dfa3467361685eccec55afaca255e32e17b11271a977b98878f621661abba7b2907bdddf967bcbddc7cc3796ec83caf3e167d14e6d77d703ca4a632af1305080c9a49c1e7abf1288e6a53fb9ceae7d6e82b32ff1225e3b15cdd9f733bc1e04a4e47b2ccc97bbfbb20db2d725dcebc42b77f6cfd0d4cd2e9)))
(br 178
(br 112
(pk 8 22 0x237d45a9aeabea9476d25f8dd9d250b4bc1da944ea5aeea0e63a40c2ffbbb28b0ec94a4cf19e4d2f2965e28e6269287839c1454baba0b9f35b96ebe7f9c4c42b721ddfb1531755f47687ab305821171f14e6252962e65f39596e825b73d10777af74128be29ba0e39070efca6abaa735f02ad78b4e39c1ef567914dfcc15bbf98fe6088bc726a99e3d8b19f0e7965ca73988b738a52db8f51c34b7904722eea1dce5ae0d6376ddfd962545ce63ca7b2737548d)
(br 175
(pk 7 24 0x35fbd0eabd85fe576f42b4e85d233485623411086879770148235ae15c59aff50918a8b625bd20b081834a21fa2bdf652c739724e413643d1657efe1d8e3e2c3dafd51bd17ce45458ba5b6e7ab34cd9ee6bca8062b5bb7a2357b0abaf351d34974038b4dd293a9b26c15cee96e8dd692f)
(pk 9 29 0x4bf940927c472fe72a775c2b37afcc5fe411d81d49d49eb20c2d2f05b8476096b9cd4b82738a5293f37bba32d4fdb9c83c3824f49fa75948764779692ecb76da205398fbc3aeff3d01977f949c7628a1e9405e3c3f150d6ae5493b3c17f554a20b9b0e8a4ee2c097bd8a7d1d096ac3c39c9d5c09fd92e9890f785a2b1ba2d312581d1d82549ec8e77cb83d0e7b6e3654e17a9049e8d40a42ee9ec8e66870b65d363b0ef15049e8b45e051b6629b1d8e683166ba45ffa42d8a0a95d4a8b31455bb5ee461bf5dd36973743b1e501beb4ee7377bc158aa5c965a104f720c136125afc683165f97c2a0917496ff4ddc8e63b2f8242a9b9d2122c76cb0f2fc42fc61e0ba74b9de92c0615922c45e078c5353e33c5612a11680c5fa4a74bb08972d3b398bcdd4fae4c55c4e974674a32cb7495c8414f94b41314031290b4b2df33e52f38dec58a93e153d82de3e2d39ce8abb8783d7b778fe8b4507cb92e65cf856e41552e24d25eff05f7)))
(br 122
(br 227
(pk 9 27 0x5dd96df0ef7a8ea6c461e2e851abbf145f63e65ce825c836a98465569b8a26f4ca80fd20a52452549bfaa4df147490eb81ed737c0ff753115ee8ebf69938b9fabb8f52a4d564f32955897c71f548f4a69b5fa4e79aad15985d2fa3abf4e855bd0a57ebc6af71290856eaa6d5b5d595aacf36e8dd6bae47987b2b311dab8065133cf6c13e6ab49c82b72393c7e35147dcb4fa4708e2ab25f16a6e940aa751d80d2e1afaeaa94afde10cbb2ce6bb6c1195b865ec8e3dc5188cfbbfb9aebba935d987bce9ec7981f23e120adc46c11f80c47d5a4e5aa538352abbde156f6cb2bb5df65c961ea8884692e7e2896997a632fdd17c12384b6e5c897f4dd34cb4faae693518a9a4ea4fb4abfe50dd97059ae79a6cae67bdd7176cf993cc6e527289ed82b72388fd312aac34b74598a7da509)
(br 241
(pk 9 24 0x350fe2a528e515c5720d8eafa03e65a5fbc42cb8b92f077510f977d8e55901f55bbc4a324f47997a64b9f8250f1a23e74cbc10af9076e6634b3c5132fa28ca8e54e86a0ee36e29ee5a527d1e8f55ca4e4b192e5bc63a237464065abb93ff536a4cb0f0f19a2a68497c830b46d99f147349c5aafae3dc3cf7ef7d4253223c699a5d6e7cc3748e9d1ad12ba3efa92d4aac45c2ebb818648e7249d72d252c42167aad710d1b6d78a7987db44baa4b4f72751e8d374f74b4dab6b9526176d885a2b26deff50b40d77298decf559e6288e48e4a0194a5ad7193cca6ab129cab719e1952ab3cc8f5c4346d82ebbc5ac832ab2552ae24792ccc3d1a045567bcb1c84acb7ba10972eded30fd1ccbc135c8f608d4aefa3d1f8b4dd521fb4cf31695edd7fcacc164cd1c4e608ae25358cf64b9f99e42351c9f371e4f2891c53d36088e34eac509)
(pk 9 25 0x7959d9049365e031efbf86ad225798f9ebbaa39854f3474ae0f178af72fa6419f1dfa79b5eee5dc6589ee25cd968113345c4697279ec8e0792adc7ee0dee697cd360916d28f977eb8f99bbf4ae36c2a622d3d3aa25ab05ff5728f8f1bca6239dc74b83c7eab531eccdeeed93c5a093df2cf7470245aa42a65d28a75c53b233d30c99e1a294f8a376dfec6b645a36df6667cc724d1454c77f537d25a4e16e09baa452426a1bad7523c6396a92ecf0f4b90b209ba93aaccf29998fed86d9aaf64bf1e14d88548401f53d73dcb5e39afb2ab00ffd71e3dfca3c6537d60a89b20b7db3cfb4a296bbde59f42d0441215f73e9fdb85a525e3f406971e8e69d7cb74a60f1fab8a66582d499eb7d314dee8e1faad6e524749d8229e9928fa0596a9128a65c299728ae53783c822937f1282cf40b3c6ab608cf4732be9f)))
(br 206
(br 115
(pk 8 21 0x6d72ba4e56c56d260969e66cd58854cf61a9ce58f665651087fee0b9738f1e81f4e8f41679bc75fbdb44a6b8904a2d960aca121cd28e582572b287ea665e0afddfc644d971a3d94a7e0929935652be98fb091a8fa7e2d01dc4111c9cd1ea5c2f7b289361c4d24e56d34c95c8219fa5e856b290b04b282f4ceaddc9d5ddaed35958241033e9f86ffabf7da6ee5491d7342cde3b4d8f6e6328f3f70e7e45823e30db5cdc479b346e87bf4249d00d4d94532e65b445e573f00a061b4a0591961c7bab8b)
(br 108
(pk 9 23 0xe4ee8599e329dd3b1ebbc3b3f3bfecfb2f3e6941afa3d9af948bb5c5e3746c35f2937bd20b9c9684b9c13e5e57799275363d73b04650cb4a3da08e665444db4bbe574b31179366ea4e5a153ece478fce36107ebde0dbcc35755449743ee1abebca05ae447bdfe85a6b164b95335fc708f2e88437bcf43d5135cdb65a479cdf4a2e72381d321eae70462fa4b5c9bef1ca28239f5cc17b969afe392cf1fe944376e7d208825a175ba174ec3b32074ef979f6ddfcd4927374d201fdb902ddde3c83e89a22b0d0f3939e8369557161edc472679ddb7d763a99a7743d0b2d14cfd8269511cf9c68ebf54e742439e3bef4d5865ceea8a9f63cdde5173aac6749a9ae532e25a76019f6f3f71563fd22d6bcd8d2870b77b5c5e513747347e42e628cd817ee7b993abcff46e9f3f5ee35a5d9)
(pk 9 29 0x7d08fb956d7e757eb5cdf7765cd22a213d5b90fb24390a891c3de70f65173a3d5c338225c12f65737c11238f4a31645e9aca065ec9a250ac7c61a67ae2668cac10ac5bba0d4706dbbedce427dd32dd71cac32c17db4dced94390adf5e4e23b08f6ee5c92d1704b5c35275bb650e7bfd6169d2853d93653606bb908488c7dd9e0d565cef57e3d3ec47ef79d7138f048d8704bbd970db11fc7a6ccc7a5ddded90e4bfd3e4692dbe73b4b05176ba692ef65598a381bf52f4a11e05b90a8bdb2b2aeec169a0e471ef781bf50e415942b045564d12bba1ebdb462c8b2594df6478bdb2090f65fdcb912a1c850755b4ddd195f76e25eacb4ae7e00fe9aed25e8a6ef63726961950ba8e8ecc472c203688dbb28ded7ad92a6a689e8fb172711f9501bdedcfa01eb991786571da5a6194edba56da4d747da6e56549cd25b67abb8d49bf777d34fa2f159a5de62019dab8c5a2fb77d36bf119342b4a94d856e32afe93b9cae8217e14aa75de097b96d8fe6f5bbd80cae5e867491d0e39b27003e7a64f2db8d1a4cc5b04eaf384b3282fb1bba63f4d96a9)))
(br 81
(pk 0 0 0x0)
(br 115
(pk 8 29 0xbd3952afc66eab6f704aea7d36c2b3ec7d95bbcbbbbe74af570568fab6065c9ba571ca01c7de6692d03ab497a952101a3ebb82ed752bdceddf03406dd1a856efe735bd475f2f735faabbb04f9799734a95ac95b00f5ffcd2acafd048b06bbd16faa40b3f917967980b8b8721295ef143d7d6b90868dc9cd735fea99de3f895faefafc0736cad5ebb9e62b7ae095df44572d35cff32efa3e0335efc2b5947e5334a757e5a3cee514fbf8d471fb0f46af70ce89d52d8b06c123977a6e3a08efdf52a3d93c7e094beb9f6eeef8b696771a2dd3ee9269affe535947ec14a9782b33a5a097f8568ff9aef9e6bbabc364e9786764a600fcdfb569f)
(pk 8 21 0xa94432dd56ceda49dfbaef91f5ce3a37cf2beeb85a6c33f63117dd75f97e65df11a6c5b4a23d4a6a7d144dd32351e83a0c9445373aea65dc970b54f97dc4ddcb9c06a510b9fdfbcb968dc856952083d1d1d92ba62caee377c73bfed4a7ba88b4ded5a28d88af70f0d9eea27b02c55ae06cea5cecd7fb7ca95dff20c5112cfb1ad2f9d72751463afa0d1b779f43cfbee7d927fc6c41a51798a35625d295d7b9aff46aef528dd2d9b21c3455fcc4ea7dfa98855727d49d534757dde61f9dfc2234fb4aab8b)))))))
(br 172
(br 85
(br 136
(pk 8 27 0x3dc5559e63db1374a25f6b91c12cb10e0d3824054f3cd428cae3c16ab39a497c4b3f18aac8cdd19d287eab3510e5ed1159c380b2be29ba47ed706ad90b2d3634060781702b3a1c0f4b1c416aeb44bf506fc638b6abccc1633aebcb4a4f959d7574169def01d57af8bebf6e8be46ff1db0bb13cd56648f94e335e9b29c110497a66a0f1d01816f6ab658d54a32a1edcde95e1ef9564f37f9ed5b494d937bb31048d55c47311c4f32b92b240fa7f7)
(br 178
(pk 8 26 0x3dcf854112891e297c1252b72dd887fb9c53f22c8eb71cd174bb46d1b961bdcc0cb7ab2dfecae22c14be39546bba75f248b7aff2b9892c121549f7014ff930e65add166a52afd56cc6db26f491fb4e6fb210a88f39b3ca36a94982f67962937bb3f9abc47bd4f72935305995c79769f68f39a7b5588dbb33648c53e157ba29eedcda9b310abecfe9c3fc1297336dba2ec2c753d4e6824cd239178f7554aee8e6cdbb078e9d17333354454a6aa2a853d5c7b76eea3c9d39b45dd6ec12b7290d427b06f6cd11c62d0efbd71ee1f3e1a8e8b2b988e2a703cc6b2d97f94bae52538e2aec53dcdfcf8b683d82aef94474383dfe633a02a3c52055f19e5fcb14f157eff2335c82af1fdb4de2ebc852f98db93b5612aadf6d7083288a99)
(br 206
(pk 9 30 0x23ca5b2049a704250b41cf6477d50e66f28cf43b4360951988151f29a2efae091c657750e52de14d0e99dd29fb29da6627e6090c9009c1d949774f6876eccce2191f91d0e9225858978f0a4c4c99a4769a9c53476e18d394a749736244647e79adc06ec944f3d733f688ccd23894a44b6f34ddd7b0da8d25cc0b377250e1afb5b8fccd4d88ec4122a1f9bba723cd9cb3335da4710a9cc4b0a8788db26437db03fd34e32e3df2873794a54e61549330dfb86fd76088cd7cb3047b322a66a48fc1263162dfed3a0a996d459491c96666a6d306b2ae8541247ece939a0b6880df5699b72c4a6c919b68dbb76cea997dbba7b3350e470cdba2eac519b371335cc96d345c12ee91d0efabeccd2425b99f8e6e696fdb613ba8f0e7b2479a860c59edcc8efabecd523ccfdcd2b74eb5c7fbba5)
(pk 9 32 0xd6d11a6da6ff255e77e644e6427f33dabaedaaca6f28d9af05d95cea3e45bb9aeda8f2ae49574627fb8dbaea4426a36ebab87ec1794fe6fab4cdb968f9eca6485459518d425a5244784a71e2988e2ad909ed2c8f64a0536a42841f2b4c9ecf17a314b7c9175c06ab3343c05997b51e2547c0e9215e53d99a999604ed795f30a61612ed24e993cfc6211fb5174a480c539f572492f7611ea783053af7131d424e699a42cbc1348178a436e3220b813df4622e955b5c54cb293511e6b82e29bcb1ed35f1d582558e65160a5df8e6a46ef7854c8656ecb29337d5b4bb84fb86abc49b6951028f3bf183ef3317b9040a234aab24d8852fd9baa299353a053157879ed33ae10e81f2956c6a05334f65e91d4666cacf34777a118153be3862af5bed4951bdd5b1ac7c3e5e7a5464739aada74d762f76ed1f573645c76a4ab69d2387b4d46e611547eca6e0de3b4d6ec1212768ccf2ba3e47dcc0c67b05964f6ec7e3d648d5ef7715ed9d2626e93b36ab159de9cda0da501aac6af71b13d273cde56f436ea89fae0db9bfd1f274d447ab8b))))
(br 74
(br 159
(pk 9 22 0xdae74ea1c6fa31fc5a4b4df20234635bd0e73a9611c35ccbd1abba7b129ee8723cf63f11d7bb44b0d9265d18d58ba48b326b8d7eb378e75771fa4b2b17bf5cc69990635ae150d92b16e65111e13a7cd1d72a870832752db36ef4e6822fa88e3496094f51af90ea5d14366f27a2ecac5f6f59587af15651f24b2d47debf194d24b9c4cfae77c5f22339f5d2e4f4519030fe578d1f9d79675c7d46d33d9f5150fe33aeac80c362ea767ccb00a34c864419d15054fc4b6d3886f24571e54728155ef1d5d8a32e8c0c730afb82a6a01f3b387e51279a53a331406ef27c35ec790bae32031fa39b2f984c030d4f99a25f5a74a24a3525f9c7cd3a7b1abea030903e488e03c1465bd33c5097048b3a4551027ea47846112fd18652411ac88b9923d3e3f2880dbb02e2b7a142165c8b593397c8b25ce15f7a7)
(br 105
(br 122
(pk 8 19 0xfa4e8fd913cc797dc7e7ba3ce7c12ac24f712baa9d1fd1cf3ac9d6abbf34afc8fd65d6d9c8323d7127a5704f63f658c9757d9710811091cc123f2893d1c6adc628257ba0f89eb8b0412712af9c7b32c227351ec8d9d2c139be2eab7a059c5e6a589fc836ca8cfac4485f29447ee0d6323cf282cf783ee1e5dc4b21d93d834fc16473bc05232399d3aaf5ca48aef14c75cd94317374e6b8824cb47a5c088d32fbf89607cabfa92ef605f6c97388f7ee12a388f3f5f)
(pk 8 39 0x8a9e32a8c9137bfc3628d3e37958abaaee62ab044d78b895dd13c6a38f8c163cc6e1247836e24b081dd7bce1bd8f4ee35c9aeb4ebdcdee6be0224740ee45bbe37be0873ef27e2f8e196bb1d49e4b3d9cd1413b21bb3e939e65f23c168ab8825cf0e45b7a0dcb3ca64e7bb8d59c739178b9623e0a1d710da127c96488247141c8e256f46ef71a90a1cfc77f0de2895d6f77c8418e2edc5b7a6271f171cc68caab7744f99478913f211ab9e5c6245730497d6fe971f93eeb5f97dde71f2ec1239bab8b4447f39bc68a3335625e2a139c6c3216194dd0d82dbd7bb057155b9e2e2c90e4f4fb9c4316488abf37315590b5db221eb5dc6523c6a9dc4b4f17c6b0e51a3ae21b04b04ce36d25aa22b397c73eb6090807f2c4f3541d177b94c6551))
(br 87
(pk 9 30 0x4a94716d30daea39745d52b66eaf0ccb8d7bc96ee92b0e06f5ec80cef11e2147f4eabf5cd977fd3e94f46f33dcc13297658ff9c25b78d48f1fbba42a773abd2e1aa212d3c6e99608fcf31a945dd12dee48f349f1c8b10feea3493acc9d69693bbade3f22f2c645e3815e56708e4d25a75a2b8b79e6ad8fd96339ca5d1dfbb478fade2630465bd96970c8d258fe9d01d64371a91e92871fab2cbd32bccfb21757137496af58f28bc747f5e7ca7197d18347de38ba5f0ddd8f3091ab8269ec8fd96d72bd22a657026b1c523bba871d64d5e88ece033ccdd6b9922a446c996bff9bb450642d1571774a32e34d232d71ca8fbacc894c6b4286502cca7835dd09b6704f1cf5e73ca093f1a62e98362cef1bb8e4e8051a0a867acfe0ad6457090bad74d68872ce8ae9f4147c0771c6e5f39d71e2c37db0c85f0f279bd15d6f73acc8dd3e152122bcc47ddccf0e395de0a81e1bc5d191709135ba533ea15e0c9fefe28fb9228e3aa06260650944f994c6ae0d1ca3f76c91f4e1a5077b8a9bda7bb03d2ca23f60a2d7192459d70e371d)
(pk 8 28 0x213209a2d3c121b774e73ba05a7993aa7e6bc52282c210bd9cb27c6c99cb8732ceaf7412257bd1e89160b02ccdc728c1b2544115466e1b6be8822ed8158ec3945ed7113d1d71dbc666825d667108d23daa05e981266b5cbe4b5c47e9727b4d974e49c129cdda8c8f338dc9e357bbd895ef05561aeb2f5aefa991fd1d4a86c124f0965c07df46a27b044d1cdda88373213924918de237685177751ca3090db5dd63293c36286e357ddf22d75199db21b774cd28b0ebbf825261c60a7a1cbe9705c583382775ae9775f55dfce3ad3ceb8745d36f))))
(br 63
(br 217
(br 123
(pk 7 21 0x1fed25baf653ef91b8dd4f73aadb61c15ed89adb96298b867b46cda120882b2e473683620c72a2eff39baa798e20953b9fdc870fd1fae25d49a6e69f531fee6671baaccc114bb2db4d9f72399)
(br 67
(pk 6 20 0x4782d173b74e36ebcba8c43a3cc8d52582dd8246d4f8b09f16a71fa391755f383f0fe1e2f4c9d1933db81205c591f4a0d1506b16d34b8d8161bf7)
(br 109
(pk 7 20 0x25b5595bf91ddd99dee7d47fe47f1f33b16232b3fe5bb7985b75d362f1d73756ef336da7cd3ae375e66735ffcd951d5df8a5d773945ee3cffd172e007e77e8d55920bfd8536bf4f9d71f1b13c6fd2fa9b51a3a9d7faacdca5690494a1b5f5f99c43a6e69bcc73516bb681756178f4dbc0b7a8e44cbeda5dcf77)
(pk 9 25 0x77bdc8f2113a26d1528576427ecfd1b37e15bc44f8b13c6cae0d93b59459bb69088c8e7f5e2736925da57e0504a3e5ff9adee73ec58de266d3323c93ab265cefa9f2bfc93ba957e645d66f68e9a743fb4cdc6687c9fb36ed6e8bd23209cbbccd26939f4f4582bf4e835bd4afc6be79aeb336dbff12e6091e9fda34656739c5445ed7593bab8d978bf199c463f8dfde4d5f89a34cbc24eb088c6ebf3f1cfb6322f933ab9a79ce7970addf5c1fb2d992c33da65855a692e66f518ca3cd7249a23764ccde6695d09466c8d734156c9b4cf6c57e58d825bb238ccedb2f6a8ccd02216399f87e120aaf9e693166c91e5b7ce06b6a3c165145c12ab0dcb9b4695f92336e2bb09a6755e39a8896fbb57e6f3ef795ffe7fafde637cfa91ff1f5f97cda57f9558bf5e57b79565f8e977a513a0c135065f1b8bfa0e9556679b))))
(br 239
(pk 8 21 0x1bb25353e8d23e20c7ef72afec8f6c92f1627a9d99d6106a30d7de58c4666ea588509664ce48967998824669d2ffd5265a5cd57dddcbb8fe4b52a6c2a1bcf897eb8850559dfe7d7986dcc39a0e8e41f7a667986f783473fa23b4d4eb709b7b65a207579a5e96d8fccd493a5ed2becd323b64a2a7ae2f82a0949333723baed95063bfe8ccdd56624ecd8957a0d3eebcf8f7371b0a63a4b049ae7f317baba13e8dc96f919ab9f5f12b92e6c33f6d1559562aa5e7)
(br 250
(pk 8 32 0xbba6a7f493cb6c96da5ff58caea4755ca57d58d2ab5e935bda227c26092f85572936ffe236d5d643653159bbb4575029bc7f4fe10beabbf79905bd2b27c4beaf474db560952af5a20523c9ace0ffd71f2ada48c4d03a9be3e9f3074b107f5e86f5eed39d891c1fcbeb1a2d270285c460dbf18d7854ca0e2db2f88cc899c9107517d7af1c631f22eeed30a86c67bf4d1cc9f3fae36fc4d7de9bfe89a3cefcc53f3655ab252f71282e0945ae3b5cc48711ec6f7492ad3c128bda68e9864ab4ffb2ad44a3319b2eeaf7312e9443ad2838a9846df433d667cdeb3a9095f41a94af512ae8dee529f269cd16df3a19279bb04b178e9f45864548b9b37ad3ce7bfd8c53efb298575c3faad98fb73ed311b37)
(br 116
(pk 5 20 0x49755d6d74ebbae6c10d825bd7d6d1bc68bde70cfc9e66ed8983a6059cff4fc1b35)
(pk 9 28 0x1bb377bd2bc57df93fdfbb1a237d34a76ee4885eceb17f9462a5727c933aacf940dfad94ee6f297f98afc2421dacbc75195f7e9b68b2b7c45d2742e31412757a05fca9f17b78d586cd3df855e62b9cf77778d8ac858cd3d0e3247afc87313337412e7dd8c53e231fd7e47e58a6acd588eae723c5425331b3e814642aa70fecc7f2e2f5a48546de9e60936fd4fa93702c28e58248e0598baa73522392b9c21633626d2e98c5bc664da3a4ae2bf52e090739d1c1bc92523df62a7d31798735294a8f48ae2dd887e469a163aef4d36ab9c9d9b7d9bddb87108a7b88242d964773ed3491df66ba599017b40ac247b76cb29a1cccfba719288245ea13789b82a3344deb9595a8d1f7c5de9d137ac46db6edb99462a11c566caf0174d291ffa34a70114d3babd04937f4685408827dc32258d33ea9b54e7f2e779ceeffa621ad3506c23643b2251c46571e1b1182cdeeeb764e993ac677a668a3ce37e99a68e6cb7ad373825bbd10fc4be394fdb367ecb891c360943bec35a662536a84af1cd597275f66f7588d1f690cb1578a3476e3069c6efa9aad343b76cb1923a5d98da7ec136e5adc640b3775492bf9b13ab5f)))))
(br 52
(br 217
(br 92
(pk 8 28 0x3c73c78f8375e7dae95e5d0baefd233d139e6c57f5cf81e0aef47044f6f941dfe87494db492c122ee12ba922377a9db2cad369f25d29e38dd6ced575e549133caae8ba65294f35d613fa937703cb7fa5575754b2bc5bb459baf1da2c20ba6d597fcee374dea7d84974a52ff5defc576bda29b295321c5447f685d92aebc705d7e4748f8571da29bab0cf6baca6054eef375c36e9b8a9c6a4d03ad33eb75bb4599a3754cff92f3087bdb45ecd9aea623029a63abf3724b4c47dae736c593a1975dd637669b6f4eb9f29ab8ae9d778dd7e5303)
(pk 9 29 0x7b2952915174d9ed847b3517f22a6d3eeb5277d2e9822ed80966b8bea4b21564bed71f1a2c822fa7d52ddd38cf44328fa6576d0ea73f47026f647885ce5c4b3cfec4b85f0629df67990e067ef955a99464da7c7336425de9b0b3cd4a7bd30d6c63f76d71084ae6a5351bb6cc21672e331e70e4b45fb11ea77cac6b8bb6d14b99a891f2c33095186b173cddb4b8844ccfc788a16faa5c36151948e3f3d90e7b2928fd3ce2c79bbd170f74a0b5dcdd3cdde66ae38174e75745717dab314a22fa9045172412cadc19ec1150aa3211a9aa8ba5d9605a97d49f1fa3cdda77f9ccd97dbea520892d179203a6eac652fb04a5cca77c5866e63632e9d9c8e0254a6eb7bde9713a825b31679f1fb429439de8f3f6cabdf6da39111f2eed86a3669a6df6736ca9c37bb0af383f04484e6854a69ccd71e733db4d0edd8b7c68a873cc67939ec0ebadc19f22e3d716ec96846e1bbfccea6491ce0f2c87030ca2992ae29c0fddc57d55e87044be4db685e8c194254687ed8a23f21e739c4cfb97b7))
(br 239
(pk 8 25 0x98b0df9d4e7d973ad4f84162891ec24223899e6ff55b35b9f76428b38a25197cea68bcd99a0e2325b78c8749aacab6cad5ebbb5dd667194268160647d334ded6e2bc58e71473978e9a6f314d8a91ce9f7caacf6a677b345e88a60331128dd6e8aab23fd96eaf3d9bafa68a58966ea0e8e8225157b9a2c6a17f4df2ab75516cc8bf6e72de9648b792cb1f5a2b8f15ec92475ec7156cc52c528e00e9c1e65e9d29c7a4c58d4737fb3a3)
(br 116
(pk 4 11 0x5216877748ed30ab9a8ca23f49)
(br 206
(pk 8 27 0xd3734da9c55ed77442a48f83eacf37ca3e671bc752752bbafac9b724a9f6d8e639e9a99dd438228b9a8e61fa952f384a699f825ceeaa9d4a9b518a87f9c3e9aad17044c54e7e6ef6d478a771ea5046dde5355d54db094c6a47825b5ec697d6dcdd5292c0aef774126ced298948f01b9fecfbed8a4e60af3ade5ce706fced3b71b1a64a8e0ca84a48e6b91f4ee7529aaedaadb4351b661ab650e32a4aac8f11fce261cd9b44c42aee9486ca357be8e6059a8e7e5528e6a6a78e988e6a7ef10f543f7bd334a9c965126a947228b949cc37360daaf68a65c8e12d4fecab11fb5f4cc7b4f9ce7131447e5232b8fed9b251a9b7cb)
(pk 8 28 0xd417eb23a0e7b7f922debe9decc660b1b438a32e7784ed03c6e7379a4112b76097386dfe5739f7b36d127469dadea6d3a870f4f99d2833ef0db9f69de124b2be10aaaca7564e6210f55855bb03cd5e62950e8381fd61b57a77692c9155857ec574c32e29cba4b7cbbc85a241690bb8f439b26cc59e7dac4061abeccd56bf311b86aae8b7704c7b76c2cb2755b90945713768ed98a08816cca4c88f519b968fa771eee9cd0f46758846ea7566299a4b1a96e9e1b94ed95593ee263b46cdbf380faf871cc63b5ce510448f130dd48e6794fd98974b243753b45d673a0891af3353)))))
(br 41
(br 217
(br 122
(pk 9 27 0x5294abaf090f523d5d614dbe59c46172b93b1f08cd39d2f55b4db7a6ffad25e8de1756d81dd72dfb7a488e579a2ebb6524788c9a577d3f80d0beec54bf6ede606ce93d568a6f3cc46155e37719b4bcd6d7da499da67b8aa74dcdd95c3f9ba77acc21fce9091c64faf6b72744c4605d594b7e2bf4b79bd8f88f373656e2a19ed8dd0497779bedd6a4a5336d7d467dd7c6cb7bd6175965ebaacad276f51fa528ca35b64625a8cfe1fcce823cd3fdfa6cf903365d6032173adfdc6a9b88e8b9b7ec3433566c9ee8e7c9f1cfb3a54c514f983e2e918dd276f4656833a2381fd1879d462a7b9b596fcd6e4851fcd51ab1406355eef2f061abd89ec3a6447a754cf18d346f33cd78e57e91bab8787f1992c0f87f3c67ab4df43c603e066cf6c320327a3cdaae0182e260994f06175bd56c0a23afa98daa63e5f80caeb702ee547e28a5326633534f8f626fab6c644dad5451fbeb770f6a6daf3d7)
(br 112
(pk 8 24 0x2e81fde79a55bd4b6c2a9c77df281eff6102cb9d6057f8ce2a671633d7403e7d9d9666036b9fc1feba41118145d37a1e5727c0dae6e209bc6e266584ca4dd7995d04dfcebd455e6966d14f88cae6f07fd73770651b4b3924cfdcd7ad94a23d92b772bfd0719fbc37d792c46ff1b89834fafb934541bbae6e3284cceb954aaefc5eb7605d9d1d269de5d56c7111a8351aadfe68eb95d5f3a759dfae9d339ae067591afcd1373ccafab39f04fa3daacdc0a93b788e5111f2ff67b81684a4a2c123b6e581b2e39b75f6c1238a86ffaeb06eb8f3ab07b6bec7bf703a15b75f)
(br 117
(pk 7 18 0x2faebdfd6bf09b44fb373e66cd76f3ed28bdff0fefa342b7f7bd4afbd27da94eb4f217d41b665bffa2ceb6f6995ebc1aef1f96f4a379703daece49238a86a93562756d3334c24f9fa997b2755cd3652c734699c2a7ca761cf797559826f494377)
(br 87
(pk 8 23 0x3bf68f61beed1c7111ddfeec1024fdb228c388efd0303de66cfd4fbdeeb3225f6bb7bfdc79d0858b213eec9966fc21a9ca1abd8fc38f8b05f7660fee3914908508812a56660c5a5d3e47da34da08db828879bdde1bf72586825aff66ed2e524b60bb66665ec9ba47278dcd948a9865294d5de1a11e125229c1278975fcdd7955d4fa9996ae383fa1b770353d1c52574597061a439fb2ca316b70de2e99ee2a1e5b89aa4799a151a52a78dd8a337b0554ba60aff94c463eeca5c9)
(pk 8 24 0x1a5de19479ed8b0ddcd32d2265ec91ec114e9837d365844669b62df62a4eab32c4b6d1f9e6939ec8e528a035599a51fbc2612be741b37295e6dfaacf7030249a8f9917f9ed85f603d73dde63e9b9e6ebef666d4d91d5c2968bc85d3575b2a66d23c66128b2bb7634eb1e6a46e1bed926b8650907abd0e7b375bb058fd244c9267d96f40652be0f76dae47025aa49877582bc193c2f9fe98ce8bbb229b80bd3cb068d8a5b249eb06b381fc180cf779b2dbbfb144da127b13b711c7e9f35f2c68dd1723a98d4cefa81bb30eb73774643b54106de82436236bb3099bd8af703441c90fdd66aadd46c17b84ccd0fd991d1596a20d8a27fb4929b01ae3bdc26676d57420d8241342ab454588f5397)))))
(br 116
(pk 7 26 0x3ebddd5493cc4637288c8fc4af901a0e39a97d4cd14b743f0914f3aad461940b3f65b6989be1c32b768e368581665ce3f3155cb86519689053652da25cc85b9c7ea365f6cc1059e3)
(br 206
(br 102
(pk 7 22 0x35de5c4fc06fab831a9ed1d10928e0f4e1c87fb1d6a5334f7b2fa7349d4b3cc6e5324672be3a8f8ddc19e7563831a266ed1c5e82ae7372fd3a965c77a798e61e71f0eda0353fb9a652c39cd06845ef463dc1673ef3de972c4ca517608caed9907eed12381d031fb2088de71118713cead25ce0d6e8a68c9723b9dae2a05ed35d56031bfd99)
(pk 9 22 0x1b4f66da70878f6d6ec8b3c1887bcdb84dbf4db4a53fd89468a4a692dbce10b35ce4da97557e691cd7bd910a589411f4e34c4961b11edfb428a16d8e83f4b33a51095724cc4f046da70afb9c78e747b77a6b88e634fa2604fb817b44d92530e368ca668bbed56527fdb0a59b5429fc8949f230e35598a7f635768da8f6ec0f807ca74c7fb8a2421f1b5415f7b88a2651094db78f09447f1fce4d8ddd6b8944ccc42a32aace3f694deefb539fcb9f46a2514f45566f7da942af73554666da7b3de5cc11a8d84d1cf706b325a5d9b68680d0769aaca54b4794b0e473ddf673a3a1f7653b685847b37bbe42ade944c5bb55bd8cd0e037d556f28966a1b45dbb05bdf8f0ffb64ba9ce6a4ab1302d36da317b0d0d8d42a29d5a119642e987fce73ed377f6f29940b6d3bc691ca5db438cae3cce8f2c058d1192c8f474129451d0b7b046a3f6e7239b5493bee73017b496d75594426047643de0f86a4e13877391c3c8ee086eab0d6ba4e3cfe93a9609e0b65cede0fe4a9d4390779aadae23b39a4d13fa0e67f7377ce55937ed822a0d2891efb76c737dca48e4b6d60e599))
(br 134
(pk 5 14 0x17bb46eaf50608f5ab6429ddbd0dc37f721506cc3575be878cc0d562157)
(pk 9 31 0x690a94aeb0c81ce9e67ccee4ef560988eee1fcba56cf93dd1cc9ba9c2e9380dbf499a6eb9c96de977410dfad41991528695d20ce815322fef75dc82c1f4eab64ff780cfb79df9a6bcef339b015bf9f4e8bd033cd77c251b118b4a7537567398ab834996f2b90577059ba833c79d3152fddd8626e035dd0efa99102817cb68a8309a0efa1a0def6c8faf285d7753b30ddcc4553adc2ef30f3effb307d4e4b4ee576f4826e88d56ff57907c0356c03375e313bf54eaeabdffe387c98b797a411fc46172baeeaf55a837f9742f74baac1f65b835cade8d4ad9b95efc576d6909bbdf6f12757f4a518a8495d191577aca536f58afeb1b7ecacb7f75fc80d1199eb259d69e7b04bf98bd047de35ebf28778d3d9cd6568afb739736af194b5b78e2e8640662ceaf1cfbef6f4ab0d7ed44ae534da8c4b99da093710fd637bb9bb0d6093c8e66825363f22e5bc725a1368dcdb164cd25aaf9ca0dbd05d164ae528af71c6e0a1baeede9b2940c23620cd2d6de3846f31303fcfa8faceb7ca5c8e934bd8e501aacf33ed57959d6a32b80e833ec3ff9a9b2f19915dd886eab2e8c4c3a51d73bed959959e37cec94b5b1bc2362af2bce92e4da388e65f6a515a70f)))))
(br 30
(br 122
(pk 8 28 0x1f5da66835cdf6926cf38d2f7db42978d84e68e45db216583596b18dcd97b76c2c2a1774c3dd7bb5567992cd93f217d4fb7b699b64a0eed70d4f3dc1e7e1fd5a2e66fa9823544542bedce39139a669ef96ed9bb710a9eef6707a6be2536b5442927b321fa38be321a47336bcb845c2417b54657b640b634ba2c8fde519b24f56980e998a27b0556f7493347b55b34513daa0593c68172e32238c556321a6e91f6999ed2ebe35494b88fd82e7278cd2816c1196f13)
(br 206
(pk 8 25 0x12a329b4426da328d4ded59bcd51919778d7d1c4c4d545c6576ccd29eb87e32c6a11a8587e42ccc173a95db6dc8303508cf94094711c16cb33f708720c66398df2866dee419a8a312f95907177744792e6f42121907447c100e8d3f7b1efce739a8691db44a3630468a3420d3f36a3def960d9b369ce3a21528541e9b439a9bcd5d90ab25990d7ddec127b9fa2c8ca3782c910ded78e76e9433dd0d5db315581d50a6ab6bcbb247fb1b48bf1e84fe62166157bbec0740bf2bd8e74a3187774d51ab9066f92365968f60907717709cb60afcd93568946466f423bcfe943f1cd0a580bd9528fde3f7465a3f9c734d94b92439287e8e6ae987e328f7ee62ab02cc99a1fc387fa639cb9b4cd0e7b79478ddb71f96478b)
(pk 9 30 0x6a9e4f38baad2ef35c24f677ec82ccaee235da22f7e7e1afb9de645fe7b033dde66ce994d983ca5924b369ee097067342a47aaf2ca6d33392d25140947fb0ce377bc1e7a80d27ca643333855cd8239b228b2fa05d7f7948a65a6579cc672c39e90499145969ddc3619e0c47a98d1cc0f29424cd256fee3e281d7b8d68c3dfec7e9e7d8486a09d30259ca65de49b68c8e79847a78984f1f86dcd2468cc38eb92d30d5ec12471bbb40bb5c8f6623c6c3f132ac53d70aaf10786d14372c661bf71ba6509590d17f68bb6fb6d11e64322a471b4c81d218a7d8d86407ccc13ef2e0de09398fe3d0e663539a8b2ab5c52e3f3351c16048198265243db05d5da3234877981665e091c134603c126442a32af76d0eff730d5f982cd1fa5cbbdc46acf1671ecb6b96fe8f3d556afe39104ce6374399855ef2e6bc71c4799698ca338de2c4fd90abdb7e9bc10d26fde4eeccf7971b0654711665f73ad999c26427a8e452f77e7)))
(br 102
(pk 8 26 0x171a3876962ef759e63fa3e69bf1216bc4655baca63a6ebeb242560bbe945396183b2799881d7764894f6d77d1ab36d365a94223cdd6d7558547ea532852e9ef7d258e271f462501a1d906fabba090d9efdc42f74712764722d122fefce14fbf6d2e0d94a2ff60d130717587bea97348991c07c427585936fdf601dd98bbb607fb81fc18c1d2f34d3d6f77da44bfd73ac346d070fd4ed2ac8ee95741134fd375a2ef12e8cce9381e4655bcccb62023ae03e53b40b157d99)
(br 134
(pk 6 20 0x73fba2cde8ebe449a7b33565751cde3f05f645ccc8eacb8f6d9719c1d567bc384a7d7dbbbce8f08f97389cfa6310d69a1)
(br 112
(pk 8 24 0xfb1bd5175baa1a622506e4bb11fd45276f5afa24bc5956cc2c8f1cd7322dbd1590b97c83ddce8f19cd07a4eeab6544d98b8ce8f0e46fdf437737b377dd38fe72960816d76c9ed1653b4c3a250950bbf9cc878b2fe2ee76d3cbee4d06e09460b189b8baa739b04ab8854b06b9ceaa13dec8f6a4c11ba5fba93b788f22e46dda889cdf7963d8e3dbb9723d451d7bbbad926b2d822a07f157d519485bbaea999aa23f689d0b329cdba06eedee1575b2df6ab1941a76dedc79ba8b232822da73252947)
(pk 9 25 0x1cd4c48b9a9e5c744ba66bab3b42474d366abb62985e89a6f6971f5234a247ec378b06b691cce131b89b16eb754db36fb0f34a2d3a037d195b239e9916cc9ade6982c1e9d5f894cec14d9ef7af91a204eca9b106d58533af4989eca54b335bb3f21e2c83f74a557247314a2dedd6de98b2df3ee23a4b5db26da507e42dd8d4d84191d0e1e4b9c8a2c6576cd9ab6993662a645b77a255fd835bdefce7ba6d82a57d8a84216c110948d4580f8e64a218710c91c5dba30111acb7544a09459259ce85ee699a70599ee8e12b543c6058168f7d5b7c642a14ccfc5c41d6f4748eab0f1b540b071c0b14bea7ee0d98f078c2f2c0b7bda0ff6aacd53788ff666a605bca093913aa7355665845e52933ed88bfbb76e70d33293e45091cdb56151fcb9ee7b9ef2ccc0b5205b78cc7f6c8e1e325a3a7))))))))))
(br 122
(br 187
(br 136
(br 160
(pk 7 21 0x7f7380c1e77c53ccaec2521a921ee49491e7c4f04b303d2a3f9bfe87f1d963d3b5d215d4f34889ebf01addcf825fd643cdbcceac097baacb42553dbb01b336a1028db2388e2d60be6255f3fa67eb80bdafa3523c0977fc13d9baa502fdca4cd2dd828e0477667a48b71bce66be612388ca4cd3e62d73b1)
(pk 9 27 0x4eb82f29de01bd8fe3b9b0b6e94dcbb8b1e6fede5ffaa5259f31b894a257375593223bc1f3e6ba9f2fa3a87a9b1a17745c1f60afd9bcc5e27f589e8f0d1799bc769b1192c64dfd6e37656bb9cd23ca28a03046ac5dc5fb29f37dde5123dbb045888e1bb04ddda60f3927ca520302bff36b97d3e031aa14f33fcc7ebf39a92e7118f4af32976101d586f5f9e7fe62f6258c7ed70fc16dda5c2236c647a67a3cab0f52cda35de374fb9c6f4706b3c3f97369b7cb14326a1fa2c92ac940476b9dae37278ca3c5f5d5594f8bd493ef60577745f71deab52adb1dfc8ab14b7422f3c1f8773bcda2547314f944a536c5f1a3b2952cef9b26d1e920697b2b05d851d5dd24e680cf7565bbcc3b4d91cc434d9eb493cc221e059de353ea14bbf941a9679589e63530d5897243fe70915c4f323edc102c853d8ecfcf43f78ea43f5d582536e059891f06564cf36d9eb762519a3c79c5608fc6e9f0cc7f59259ba8a92ada5c11ab0975e304b6d75d65f1fcecc2c119498eadc37ed470cfb88e66f76baffbc513cdde471fc5fcbd17a7d88096ba455cb4bb9b476ab574ae1724e1d194a94c62ab5fbc7e0d85de05118dc5e096b865ba0f1ea1))
(br 145
(br 76
(pk 7 27 0x1d61f99af71c8853d14a47a995117c2cab9f06a09058e4c4ef8f699ad345192d2285b3f241c4b43fecbdff7c6147651647af29c768d5a627c9475d66d320b3348c7b1d43b427d7388527cc119da6af0616a2cd88c7a28ffec169fd164c08825ae0f191bbaaf2c24677123ad48d4865c514da2cf380dc108989454b82cfd8ea289922c9bdc6276a78166ed3a5)
(br 55
(pk 8 23 0x1b70484a58a0b1da442f4f7b9b40c7be453643b21e52f383f53a6529b86f3e6987ea7ac4f31317e41582b7e6936253e0917448979b21ec462726d369b705917d8e5360b6ed6327a2d585581f7ded921893f21da9705b4c72668dca58a4a1876868fd2ac8bedae0536c9558947f2d1486b050eeddb5ddb4b98c7c53343dcb13d146ecbfbc75018f3eed38f23334a2088dd36678b62b8306e08f48b2e3885a7255a9b543902c3db237b68e484a3143b62f90d6b99)
(pk 8 30 0xec9df0a3a6f6999c4b2a4d52f19f831749e9b5bec9bd2e25364c82f5f2db3910c54889a5f02ab615b2df54199a5ec4283b2f6fa7db4e41124a91fbecae51706735db4ba8514a7b2ccd698be343314b4eb147edce6e229693fdc69e12f1bc72b8ca6c0c1045d558bf93ccdc25a5e94cc1f57624064d05c9dcbe5e94ec9b2c1158b6e7c8588eb335f6e7565245d268dd965e55e137d3e414ea6d1d2f407f21214065e8dd56b1a6dbde3a852b257622bb08c80d06fc2ffae7d937828e8783f5258cc462527e6cd5bb628e1da58f4c250b6ec1a9e10ed8a7b917ca0b35d49fcf2c964df4291563278f5aa65a29b697bb8cd475ae527f0088ca44deaf43b8e2517cbb69327ed73bdc5dc2f148a33247fa5)))
(br 154
(pk 8 26 0x389fed69944ab23da251392137a4e0515902bcd2e5e87bbc2104bb63208ed019cd779bfe9f278f56d3378c8141e92e74bab251fb2385eccf2a4e3f279091e0fd72ac4292e7199391cbd3e75df4cd6d8defad7518229723bb64783dcc19334bab3567623a48f73aefe3f80dde66d7373bcddf71bc1dd7d5cf8fbab2764fe680f65d5a8da6499289e8e32970dd95a4d461623db52ecac8ef28deb0fe57275e6eb1d85623cdd461e9780cdf13fbd3ea40f77bcd75ae38ecbe49f9c0ffb4b94b1)
(br 181
(pk 9 30 0x1a8e920aafeacae3d0296e30a5cb40a710ca388e1758f4aafeb26612873516776724d2b91ca31477afc55a6663d37a16d1754706327ab3ccb47ab191f2624c6a47b6d944e68c9047f5e25ab19ba4247520d37225a6eabda616af75c424d6df73bcacbbd41f4d9e5c22e99071d1aa3bec63249399ec2b1e4649e54ef7352eaf208784781e238ac9c465e9fc6da7694ac9e58a72c14d9491e3fac78fd26cb2c76e15c652672f506b9a4d9b60acb64e2e20bde2761683c172bca81e629b05c2b1dd746f970ed360d2eb74689910f23094348ea9d107e94d74d6704a2a2d498dda3698f55249b36b8e6855b3deb216d58153f9e6a32177b5cce1e6e05654cf1180b9710f7d9991d9c67152b88f26bac9c0b9dab26e824195d1d26a57bc5b65a16d584ac14556484dc935249aade7e39b4354666a5499094476bc49a374b9e6af3123a7f36927250d2895c67660babddb3147283edf279057555fc8372524bcbee7ba3c3b02ab24ea95119ba7349bb26c85be5520791c5a346ec2eac91eccd90798b2d26840fabeb)
(br 208
(pk 9 28 0x52ed73ca99afc5e3b0aca56bc5911d0edb229b95c9a032f4a47217f2d3eb117e3b9511a8320a4b09897c9d42b0787cc24c42b1abdc092ddb65717c3e95ae6bfc95c5a933bfa2c84810a15872efeb6cdb6a4096231e72957bb46d8acb293d56e8e1476563147dc34ae0602f632952a69b5f4c63ef136eba1939f248904ae6cb3565bb312f83c84f98dff446971e8c935e636bde2a5c9e79948db7aea0c5d615d4725ebdc2b48978969f57d590cd05fb8e484f30fbb9b6ce689bee798a924db67cfba83191bbacc40f93fd1c8b4be66152917f6c1a7bb6a8302caf42b610a85b2443ceb7025486c9c2dbb81e9a2f109bbacf3251176d847d63b168dc9a24f6da91bfdcc5f20d152f56e3f3ce8c05d9ab20b0adde24d3df35d4be41575ee623b3e9b854152d0e666bed2435269e231f965f699aa0b1ea29c85efb92927457a8bc31fa2517f58ce5212edb2fbdd274636bec767ef91f4fe8c2a396ec7b77294c9b65c0b428f)
(pk 8 26 0xef5e243bf53a158cfa5296fcaeac97a4d17c545dfcd3b178bd1443ca58a47884543b6d01b126b38ae0feb2eeeba311e722689a9d5ba2d36455ed1b8d5d6fb739f7642204bd80b2dea4031e9499e293cf5565d6b8b05bb39aed99a3eb3548d1de3dd73cdec5e5dcb5ce245b3562ac2ebab122f7795cdedf369966245f26f528ce7679b5679bbc666e15a3052352714f6d337b9df20b245093ea78548a1139aab706ed9df8235470b48f35e4e799baf90153c675e8df46ed8ec2aab39007db3b6c48b7411059991ec1497d94ae72fc9cdbd671ece49cd4a4fa84320b65a897e472883c6e57179490bd936456ed188454721bb6bacae6ea6cccb7dc6ee195))))))
(br 207
(br 136
(pk 7 18 0xf926cf7f4533d8e435bc63d50a72ebb8b42cfaa4533b1ec7e25dddce53559e835fa0d374e67b6e7d15cf70427b373d292e0fab312bbe8ddde67bb08ef74a52eb8bc977306858cd4a5a25a918e0991e5ab8a55be88c96731f9592d2ae28f74ac173c9)
(pk 9 32 0x17df22f3795daeef61277471d91f2772f578ec47f46fc63c728be2a0aaf1b7ad76126bc75755977ca8065e39378dd5e94a72807460f20aeeb1aea151d89ddba035dc825e337854b4a37d62078b48c488555cfe4e977fb378ec79cdd58cd2752b6d8fab0a4f3a571fc3febbbd779524fe946c49381adb0dda357a5c64f317909292a8eb2df6924216b5cbd5599becdebb85a82ef1fe2942bec76665e88d3a415dcc54884941995a532b4d3737a1b9af1f1db2b58f0acf34e80d5e645ba970d378378aa37cd291f01af182e8ff2747df6370f24cb4476202e6f56d99f0648e0f01d59a34631ed88f3e7347409479ba668dfde66f342fb775cd7fa129d95cab689b8765ea60ecaec20edba645e2d49ebb646bb743519c2be621ba3d528df929527ce7d410b40c3b5319f3e14549b87eb74999a47169c45fab39c9442b76569f16be28ae743b98948be07e49144fa88f4e699e641e66b4c393f0cc91bae64b84b9c53288d068272c03b7fb4b))
(br 197
(br 160
(pk 8 26 0x1f415e75649a7b919cea6a5129cedad15649a235f988db1325446d15657ea55eaea39294e6becf83949303ef4e97a0b2155d67c72824bd45c0901a2e727bc741653af95b64ed287b9f52899b4cf32233ae1c84cd4ae52fd1bc26d727b9d9665fbb695df54c6794bf7cd1223293279b68e7d47c08d29d834ef23b04aee74e80c8f0162637e8e4641dfd53129e6155f0725ba19f3cca608b9e49ee154945df17c8475b7dea529674637e2db9508fee47b397e72529d937b25f0555cd9fb467dab)
(br 159
(pk 8 21 0x73546d9656f911d46f94b3eb7c7128cec736d0ebda518a6d93257e8d51cdafa1a0337d261dc6ba3898edf48e7f1c51c76cbe53af8855959be7b01d1cf8afa32f51f5f97c4b47c18f79a5f4d91e923f6f9b625a8eee117ad1fbc048cbebda518aef22c9228b9127db68c9f3b3ef39f57fdcda9377f6cb2b5063af65d5230ff464d1dff5cea3f75d44af937cd73b5fa6c227c88f4aa8323bb26fb2b7cfd4e8067061113011ebc1f35faa2fdd45d4da8c7691)
(br 193
(pk 5 15 0x3d211bf556ef38347bbbdd2632ea9bde74dbed3e53)
(pk 9 27 0x3dc19e5768d585752f908db3e89a3ab24d5f9b2176b0abaf1d1f3f92eceef3d5f8cd9ac9343ffd209a62bacf8a09b3bdc45f0c3b8678d76b4dbb36d1e7c671ebddd5659cdcd07f47613ddd52326afc227d78e9111cda854c33a3ae2b191e0b1d8cf1ebb6c1111b648f3f922239346b84255308fed18344725668a32375465bd299d57349b249f7b84be3922c29523db251fb02229af59673485a2fb754fbefce1bf3a4d78e5179aacafc46377c8be6f89306ec863d82f35963562945f52ece6d4233c912cc8dc977b3b1b44d2fd625baa9bc233c7292132688c3ee5c9a2367957ca6c826fa8d7e370967232427b4986a4a8c6e9b208ba76baa3f3e1d8d9af21706cb28b452f3a9f5311d46e7128a838cebceac316111af5ce0ec2647611b95cdf3fb9dee475ee5d3ddcecea6fd8cf7c1fa4bfc9b22ed5982abea8c102c568eabd1737b8912bb676f0ed6ed46353e5ae9e22cef4f460ed7c5f2cea256a8e7decbb4cda1dfd3399aa37cc51f764af10a37ccff630e75756ac6e967b80b3eed74b39f644651cb1ee3db3abcdedea83fa3912855633ccdf19cbd3711ec4394aa5c6d9e78467413af44aef95649bdf77))))
(br 206
(pk 8 30 0xee746e9b12d8897f15f88c5a32d2ca3f5da0cc7bae7441f1e82ccfda2fe95de88f1daee67f907bb48ffb2499335dea539a65f6c4b31b73eacc8e5fa3ebb93476032b8dc645ade92262477b12d4867f27f17762a573899f28e8063b4b08f4b119e6ef1698edb11ec89b264034ab9cc188d7e93a936d8567f083fdb238d9faab399091deca3252ee93909ec4c739f9e806629d16bad56eddb83d3f531a30b118fd4a9cd239cc722d1a94ccd2727697dc4739fdc3454939275212e747f1ba6d4a23fa0b52f08c54c435665a389d536082c76b725d3)
(br 215
(pk 8 31 0x1bd9f136ce339d92203624728db66caddec28f95e8ee711854c4f3199a607270919b01b9c8e6e3949953cc65b49a9dde6bc749983118edf5098246eb8e6f310ac9149d5ee701968cdf16080eee5f898f0314bb2939f19f2b24ff24fbcd773f8476609533ea470abac09da199f254125a1973462461cc90ed4c9b6cf3d583b475ee1a8a158e4729342e32c49d78536f1da6759bbe44ef5d780ddb1751f1573a05bb80a37e14aa2155e159695668f6dd6c41bb1534b)
(br 224
(pk 9 28 0x1bb3708eeec765e85cfd298b09159ca64ad59561dc5658db73816759fbde4c45fb49294680e3a96491fb9cdfcf30976ea4033323ff5565393842eddba2806fa3e7d726354dfcbf15668d31266dc53f0d6c79aa0d6dc4c7cc6bdb29472958245ed82eee0db4b1db8302e9436dcd0c92934a515174a5373e647739777be091e1baefdb0777f2637fc83376b72baee723dce519cdc2a9f1b6044cef1d2c47391d88e6a82d2ab1d5bf989f4511e4c27a2057a28e9480dee354b2b87c7f41ae722ca86da5f5827270967302998dc2b3a79aee9a0d7b948ba031aaee764ea54e7ef3cc2a395d59a0dc069b77922b7d12764e1ba5bea3e1b77709d2f941ca7d95375f86ff2ba803a51e5a5679d2695d843faeec4faf309714c406353dafc9b5619d2c0662ed84c9a33c9cbbfd293b274c46a42721db2c5d2ae75dea6124e92c72b1ed12aeada2c494a3a2fe5ea59bef90ac67cef73e67cfbdece52cd94c9a1d9fcf32940ca5052ad89cef1d46a55f8c67c7f1c8ecf301a6e3e29a3e3f338e4763f9577f2723e03bb9ce9f15d9)
(pk 8 25 0x25a3a0902b9c8ea394917c8cf56152b8af272ac8c2feef2f58a6df55e533ac9f24d2ca6c4761524d1f5724cc496479cdd6fa379db39274f86b4c96037d47e9426c885fc5d77abcc42a9ddf49392a13fde964c9deac958f956f9312b956768f9e696a585d33fd644c4f58124b530ec2bd116d92e7c2d139d378c7294dce23c97753700b1f52a6dd660c2a131b94d3e41f096fb3a13268ed4a67bb82ebea490647d4d143e3bb84b4493676ec269f0abac2b0c9bf942fded164dbc7297fa6afa5794a58f94a91294693fb2c233d594bf2bb95c93aaddb1b9ed7762530074a9b4fbe51f5dd84a639212baac5652a6cce376c94b688c77f47da5315dc06534ff783b7d670ecddf66f7bc37f923e46573cc4bab11f16a58dd88aea677f3849569f0f8d9dde0dbbb6456f1)))))))
(br 117
(br 187
(br 159
(pk 7 19 0x37fa2f44ca0d1cf71b3312c26f98124b12fc9b3a60dc17be1504dba1fd9c4b1a5d4b7130312dae5e99e1c67330980e4e0999697820780cb6c661b7bd946e0ea1bc3896bd17a2a01a1dba6980fcaef84d7c092746cf7031bbac07c6b9fc41a4963d314407b22f4dd1893fe9c383627c9cddaf22d96d343ddcd33df2dd6af4b00a4f5944696fa341a2a122f91afa66876795)
(br 123
(pk 7 22 0x3fd596ece67ba3dee088969e510d5956fb2eef58cdd7e68dd24eafc737c324b0cbfeac5197279bef34946ea92ac0a55b3370370faeef0952f771260aac9566e5a08f930db33d56e19d59f8cddd5640a3fb5f2ddf0d2998c9cd93167)
(pk 9 28 0xa69a42d7108bfbfb21bd474c8e1eeba4e7cc20879a6dfe399b99be0fc2f2b83f4dcc67e834f1d2737db6da6e603d11d666d712b9a7be4bab0eb5c6cb8e6fff0a21b01b797ad73e66e3eb9f79a65f7bafcce1b57bbdba1baef1fdcc0be87456370d7fb9b38aa83e49c2a68be99d7ac0f8733779276f21c55ee19383ebff0fe938d9f53a067d3afc7498c9452c1537739535d63c07360ce87426de5a6210fdfd2e4226663f11bfc9b75ca8f49b75a9855963737526acaf1fc1eff0d3dcf8ab25a3f94c1a967bbe7b20dbc837310e4b1fd7d0e897ae55ddc43a2af20c731bb3f421eaf65ee9a58d1c3e6ac85772f5aebc5d7b20f7f9e51ab2a5c9a471304cfc2392c6b39ae2d79a0f5dfbcff77beab9d609f949e47775eeefac797aa0d96f34ce9b04a4ebf366ee3f3bd4aca09bbd10a93825e6aca3f2b91cb588de2fa6dae6f48a2c0fa0cd709283cac7f5bb12325debccb1f97bbc17a4b83ea0f94a740a5a55b7405048bc7f2143a83e7c675ee2d6714fbeff6f8bba1d239b8ab13c4e74365b6a0dee16a92bbe49a58d0f95820cfdfeef91d9ed)))
(br 202
(pk 9 33 0xbe1333b08697a0f6c83f8d0ded06c8fe82bc25e9bfac1d559269d696f968bfddf29afd5b3ac75ed4895dfe5328b112ac296ad9be663153fb3ac1bff31fc63e3f563d78ab6fc60eaac934bd2fb45df1fc46ff5fb0d06331e3fdeb29b83373eb4df212098ccff2715c6f39ddc0c390a952f8bfbfcdf8d5b6111fd506ff2b94df603ef24c06f1e6c67018961af79d3e9b8b29b97d7e9d3399be5b3d63bcdcc18bfa8361129ee463fbcd7c99afc8f4e8d9ded9d377e949d3797cbd276b63f8ca1da6ef95d3637098698badde5a0a59d459bd5f0e62bc536ef211fc1e2f4dcae1aceff150fb754c880cde9b0b86ece1bc962223c31e91277f19b4da5dccfb291755f8cde67f595e7d93ccf87327da7425fe11ff8e54fb531d66737cea3e62ad80d771bbe223fa7d7592bb62c6f8646ff6c45d577d36ff15ab)
(pk 9 28 0x159d6d1976d161b11e9dd777cae5312988344cfbab294dc9a7555687eb21c1bf4a6c29380df643d588f4b2ac4c158dc039d25bbe13a52eeeb6c9b3f6032bb7a370bfbc5f0dfebcd7584e96545f49e6cdfc1b90fd60d67689be4d9543b988877fb8484a67df93e52d3625fd8cf2717a2a4da55d57d3644ceb8b26faef5623ca6871bbff5c0dfa49c34ba32fb2995f5675b39565e8a8a7e506898a24b62097dfbd7c2c9d696da08bcd2145dfedeca93b3626c96ce1b77dd545d7ceb370280ce6d700d5f272992762bb8974a577788f2136af926e6ad8ce97f4ab49d4aef25a39d6a529577d72898957364df7956be9722ffe6cb9898a575fd2564e9b55c59b63af692632066213e1de56db45c9713259be75fb94a645d7c9b357f42a6ca1dee035dc956fa97ecda0502757b2de9be036bff9f5418ba1bd280c32262f0abeda3de4595dd5c75ec8bdde030997aa6cf)))
(br 112
(br 197
(br 159
(pk 7 23 0x7b80eb20556ceaaf595b2ca0faea95c443fa099581cf9226e6fb08223905ee9349d97fae7f4e991182f60bc4491119a7091741349f29606266d6b8dc37f34c888cf72e80fe8394d73f9b9cfbe3ec82170cf8a7f11f0eb2bbe48b0f593e75bee95958472031a239b2eb6f46e73406b1fd0a8e7bceb3836585472ee88cfeefaba9dc5d01897f68d27)
(pk 9 31 0x675f04eaddea31b8cb0b147abd63d947ecfb55a1c266aa4eea9b62b6def3585b5f4a6ff438dd84cb736efd2a329827337a9e153b714de9e3175bfef6797e1736f7cefeb8b2ed6099e3b7b46ae3c7ab770615457d9502cbaaf500a5e4129a7d241bbfe530442e727d627c9f36f69b44cfe6ae9cf2cfa7284abe12a2a2d3e7ba2a8c9158f5fb2c173bd7c2acf270bfd69517e2c5d5582ffdb7582e36d0eff1fc5f6f673ca67e58dac1129638e9bda557d6f73af2ca66f978cf1337f3dc1beecce4bf68e05816de9bb870962aafad5d099d7b473433c162695eb5941375a3c738a340b2059a22ab3df6c45b99ecdfceabafba0989f0bf59eca65f0a8170e2ff68d4115b8f5f687706ed9ecbe0ba39d7166d489b64eaaca66f80d3fdf21db5fe9d1b9765c93801b9baac2daa32445eb18bf8feff65b3bec268e721be5e20cfa58260b814c897d56574ab8367306ba8712df8302f14463545895ee5f439fd41855fe53eb3b75d2afbe33c5919dbe4b17448b11299047f10e937054979593fdecb518bcc5273b))
(br 159
(pk 8 22 0xc1281944f9bcd6f04f5cafcb19e3437eb0375cf9bf1bc914985df4461f3d73712b39f49637a0f93a5faf4050311be92e8c6445fcdf0ac6ff95d4912688d854191d45d019dcf8dfd2a93b83322aeb2c5d60fbcd26a830dc5620f91d491cac5752bb6c6eb297a7c974fe099f32a12d07fbc6bbe437a767ddd1c64e3b1180b5d06a459c67cb7792ce405c564fa8ce6b111e3928722c68473fdd467bc467f352a4eeb87f0d2f55b3226f8e585af964d1524b5d3fdf)
(br 166
(pk 9 24 0x9d0bedf335bab293bcbae3982de6252f658dc79b5e3a4aa3a8c5f03134660647d1611ed9c675752647b18cce7e4d111cdfdc66471ae37f9877bfd8efe26f733b65637d35cf34f19ce587bca30d331cc50eea791d3a6e1319d6516d979a4aeb8e7fc9d3e6bc4da33e72b06b39995cbd028569758f33cbfd6ba94c0a1067b475bb33a83e6eb8e64435271c82e02ecfae2375cf86efa4d612f55b0ac0a6f978c5d79a034b97cec42da2e97d750d3fcbd2761019b52756d841702abc06b2ac797dbb059994eb85ee77e02e1c724733963dafb332d312ac85697057e55755b269a205f68b4489daf88f2e8beaf6f82f13231ea7372c2d6623d97f632d0e10eefc1ca68562e8dd7ea356d17fe5f88dff3e39b270510b33c344c2f8857da7dbb454999a2de7564ebe45fcb6de6b0afc3b15a8300b9cb9af19f559345fb38ecf31bfe693e545f3c6246771e6974923fbbfc5f9f2769d870ed9dde9513ffcdb68ed73715)
(br 87
(pk 7 31 0x24c7fecb225eb7608dcc18853bb7edd97f14d96097c682e63a946bd2e29934b22162c83944ae42af4e8693582cb4aa3f588e8b7bb65992add894f68b2fbbee685eff6737c178cfe130ad25591be365a54cf7e7b506ae8ba9d77e7dde0314f5c47390cfd911c972677cde5f1c91d44341739a036418bad7574df48854f3)
(br 173
(br 123
(pk 7 25 0x6db315060891db4479baba1bfacbdae6efcd3ad7c9f6db23f7cd70b23bea24101a552cb09b661a146db6f77e215562fbbf962b2efb2d2d22798bedf77956cc67270390dddb6b79048e037b8bf8dc379567)
(pk 9 34 0x352c1555c3998963ad2d45490eabee90fee0a86cb87b55a599b722dda4d2e351c99c8eaa31bbdd3e43b3e73420db910441bd6d911fdd251d018352c47c38ce72258dd49888e35d08e9f559ba4998e435b911c431e6f1d180bbcd51a1d33baee383fa591d582926f904725f622dc89989605cbc4c1b3e1cd193f56762791c6a8751b8f1cb057ade55826f76224b43a7dbdc1a8351928916224733c11208e5822537ccd3fdf06abbbcdd99d2a43a4f869297d5b5595c541991d9c6aad41b115d4aeaebbe5f93b559625ccbefa58967b123e55f7789ecd3e56e8527f044902a8d2c1160a74ccdd71c0c79ec52734f6574263fa5a886e526a098831efcd1292e111ec09a79ed461c723d4974629098dd7dbc098d51998268f1ca1c672eb2d59e6c9c9739a2a1649026a2a5dd778e48e4923db959ab02dec13c10edf8ddf3e0dcb0a52d964755d1a4e57620fe5f595429d7b6c3d5275f94f64bb7cf2a217cd6ba7d2d56ef13d632c7e56db7b822261be5578b6daac0a8e55a5c7b8aef9b91403e052465d9d2713ab3da310e202359594cf1aa4cbd0b49c6782ee93ef649c147a97b7b68a4e412898e2f34879d7e317906ac2af3))
(pk 9 31 0x17b2c6a1cf65b6bf47526ef90e6e9629a386e7665d184d2fa5b1018e6fd8c7cd1dd5197096ca579165eccacbccbc8ed1029481fd44be4cbd4911d3e2fe67991ac89a51b1ef345341978c4fc1c8eab3fd8b688e5e3e4ec93ff58fdb66c88f3ecf11f06fc2f49afe7483c5837ba8bf80ac8a8d41f4979aff35069d12d9fe5196b1ed90d23df5247f2f4eb8333e547d029fcd26f77da5596a243ce8bf513733c565b86f2f1dbfcbdd12f1991656627f34fac7bfcd5f9d43f8cb3fc983f8dc15251d5f9bcbd568bef826a5897df2f05d160afca134bd8a7c8c6ee1dee4252c13076adc8e28b830b0cf4bc751bfb2d7cbf3ed8252cbd902d448eee959efe23b659e706d911b55cd0af7eff11cbd9cc1f09d76d6525b2931dbec16ccbf14a8bca0a2f2c3bb8359707d3ed57d99caf9d213397eb0bf9f4711d98ed2b2711fbc938a88e296fd7))))))
(br 113
(pk 8 21 0x14aab3e693be808a0e375af0e1593bbc472d609074b148a5f52c844a7cfca4916b6cf9e5296ec9f251fc868d2ece58eeaff0fefa4942daa35648e58f052ef2843c1d9436571a37eb8a96281644af287bbe0d8df3e5bd6594a483afcfe374f8c031fb325bc7272950e9a79891da2468c924aef2b91d7c23fd37a3a089cc3d479392dfe62877cdd67dcb68bba6bcd9273b26d10b562d0bf08894245a168253a8388fca0278f775c1cbaca049d957b2238ec3c05cb5dd3983d2a961e922ba998f0592cf35fda3746ad591de382c8cd513836d9537ddd77978ae5f42262547301fda627348eed89546150ff150ece573cc853eff39)
(pk 9 28 0x6721269494a4ac9ce651fb5182d92a58a377d09d6495d46f8bea4c9e390494b741ff2de7ee83849f7374995d9605d093aa94f74d41cf31ccf93f560f782625324df7b044ce49f76ba4ddd1c825e69690b2d631fcaf83be944ae962599d5677467922f0dc51c8276852f793fe5c4214f9e30ed2148778a55d197508a540b3eec177cbe7b96c96584acd5292fac0f45471bb3155b20de6bfc6e21eb17c912a849a376d77c6211bb6bf34992c12470185f92dd09694dd96907cb0dde6059a38705f0e4777bfc7f0945a5f7064f92d49bb87529073fc908a07ccd1a99107a4dc7d1896c64571ea5195f62461c8e088d4f37bf2c8745fa10c97d778f6872141c06094bd91f316bcc295f52934a2622d77bec8e2510c99384bf35feae39d3017ee87313d9cd33b2ddf05c165db1fc6d9e72e13)))))))))
(br 160
(br 166
(br 137
(br 173
(pk 7 17 0x7b8bc33ae66e73d8bbd1018050e3526c23bd7a6b33da19ebb0b68d9afa62bc08bd7e679f0065406ae2be76ad1d40556875c7474ab6b2bf76d32be54da0a77c7dee33571559c48d3b0e9)
(br 179
(pk 8 29 0x2c0d29b72db7c5db595b2479accc088db6e63d5b6c054be7bcef8cf62ba78e787467a58b3d538532b14528ba67380b1d71ca203211cb65565b72af94fa3a8f9ac5d333d86b47aa53e143a6c4d12a733e7ce929d1e4a9c4a708b9c7b871ad7c9f52421fcf9b314d946726d28ad692322e12bed0a431ab9ed3e8b164fed36b591edd89171e7ab3a1c1e8562d0cfaf3847a69b61051980dce5f21d45b762f3bdf3a45fc2672b64ddfd380373644d29118fe6adc731caae69a52dda7699e18769e2bea0b5ba2ccd73dbb558cfcf2a339b5994c3c981af52751e808c75205a3cf8a39f1b7738a64c0167a53bf9aca708b6cd7b4dd8680aad3e2356c02d65f5fb0b6c399)
(pk 9 36 0x29dce473343869f2f6066ab5e950bacf3a52a715eb238a2f3e0159c4d557c42bb8e52bbfaa4ebcc4d29c656edeaa9793a2f2a95da6d6157bc04f6910aedaaa56935636c9ac5d0d43b1c952af9a3e455bf9f247487ab72b9dfc7bcae793da60299016e380aaff3467ea92a7f19cbc95a7268a85d2ddb554d3735ca1b016c78e54a869ec2a162182ec582aaeeda1cccf4ad19755b4df2dd549a2f5faf8bf4b5e9f7cbc72b54f3ac4afd71de6b395dce52667994aaa52f5447ef7c4a58eaea3f8ce5e4fa9534730b032fc04ae2713b4ee73369a2d38ee793c2a571f3a6fc279b2bc1523aa726b4dac86d21b3bd54b6c636252b3ea519c1460d5ebe3589f44551ac33a25f5b0cd597f8413a7dce02d32baca36cceb7538c9541755a95254155e2f292f82c2eb58ad5d8d6f36106ab98eb769954a72a8f6cc0a6c6b01138cc669fa67433cc8f6ac8c1ce2807a26b278d6d19b368550c2ac5b736c39a469b4d677aaadb9f79aa531cbec31f)))
(br 157
(br 173
(pk 7 32 0x2551d612db7e365615a3e6bd261579bee7a4b4412fc74199e5e8640ce69a675469526bab5604aac2b395e69846fa2c2b8e9223fa3e9d4521afcec33af73d7ff114a55b46c4df777836959f07636c20ab942f6131d1f5186c174a81525e6be2efde86b4d0ecceac129d79aef022bc5e63ef53a013b6d6967)
(pk 9 31 0x2bd72936fc5d3cd05624376ae2b3f8ae5e870cf2c5eee8ca49972ab7398bc4ae9e278cb454eb74d2db21abd27b6fdf519275174d6573bf6ab67c9acf549979df24033b8a2b476bf5caaf52228bf68f31fb7e6741b71eb7191fc8a5f0e2b8ae36873be48acef026d268fe2ea74e6b1e3b458bca50e1755ad1679f21cccce335719cbaf89b712e77d87fa531cefad9de040a7288a3d438ec073adaaf4882cb7f14045115cf94a74330e17afd5e4f0d80cec8b1f7394aafdaa3250cf8abc4bd1ca4880c3639ab98e839764f9da10ae57a6df8951b3b5198e5e89fbf4391d596b2a3a5751adca2e72903012ec9f4283917bc3fb592456ad93e5fbd11f5d54197a92042a948eac48ec0a1584c869d2db7c53b95cc701abd7ff3a439adc062bb635595a5ce12ab3485d35c752c9a6b21599cbd0191d4df330567626ca8e5297b976ad9ccf70ca482e43a19ae2ce9b42b01cf8fe5799d4e0372a8c4d572322d0e05ccaac85a526bf6f5652180d1f0daf87aa7c25b93a5ea573a1df649cfa4aada4365fd3))
(br 187
(br 155
(pk 7 25 0x47d1d2ad3438684d264dc9134569d9f3dc146b2f79a9dc066397c1a42875e22ea3e2fd726f9c2bebe117ebe9f52ab6251aeac86bab2b3cdde3b2fe9cc806bf12adc12d30ca197ed53da48691c95e739fb6132fe9d3b96834ae92352181457e74d807264500ab9900d36840dbfa7056953b0f4bd9ce71b)
(br 169
(pk 7 21 0x2776255d174168f887b536b180b9e1b12632af47d89cbbf15e4d213e635e39ea1715bbfc2216a8273e5b8d532477da7ccbdad618e65f45a507dfc33b2e73ecd8ec0b4dc99cfb436437c84c333e4f9cb3065ad6f2449caa5979be2d161288bbb47a990d48c32cf2f8469bba9a395be97f1f24d596ecf2fae72397dae862ff69d82fff40d243b2da7)
(br 124
(pk 5 15 0x29d160b7da488c5a5f3329398bfb11439ac93e7)
(pk 9 37 0x47d3b8565705fd23e1768afdf60b7bf0297da2ce13950136993327b0a3f4ac44bf06814eab6421317b44bd190ba9a4750277ead97a47526b44146f1ab935a205c44058f96e13033bf0eb8bfcb3cc2603578ed1fe789c7fa93574fbce679b1f405817b91b12b2a3e7b4750164dbb615f926846311d628d88b025a458e7cf0e35cf4f5de5eac60521738e76e79856346aa51d864b42d572de48bf1f7bb9e0ce7a1d4ae67a3ef89cebdb40d32928b56d757c54a576240a3b47ccdb7e82c17cee678151f4f0bb15362dfebc6317815dbb9de56722d7c33b6ccc7d16d78c7ad85f7895c57052bd7c2b128cde64d1167b1f021749879afd30670b9efc85a1e616046cfa32b0199cc89e63655ee4700eea0f9a28fafaea3b08e34165a06ec8ecd552c38140e99a499e261b63e4eeb1ecea0bfa7aba9de6305e027aceac44c895c67fcc17cf7459c63c502a4de3abac4b4d379691294f36bb59b4645d2fa77003951cebbbd84042b65679bc75745d2fd9cbf8faea5f1750b97fc89dd7ff3a6922baffdcbf678272d1d9ac474e0f413458f85d36db808560bbf18c79972c9e1bf9190a05c656ed70d883e0b5e32ff4c79ab61b9d04cbc5a5b66b9f))))
(br 105
(pk 0 0 0x0)
(br 97
(pk 7 25 0xb71eb9d849e7aa9cd30b68815bea34934de4036e53c54997d5e28999e9af561547cd743ad985ee4aabaad4692af2b67b7e5382fcb7a8df92a323e86d70db21c9926d71adf915773668a7df44615320d13215a747df6b69371e3d02abc16cf29dcece1b)
(br 127
(pk 9 23 0x1a95d5e050ed5aaea74be0ac8c2f1a872918f5c25f090259e4597cf652e0c6c8b0dc7c6135de9de6ba933774f687398f0837d91f7dcb613d32c46a50f75dc1add168a054ea0493409d72b6fc51439976e2bc54ebcc8b0dffa6b361942ffaa0fb442b06fbe7cfa234f86b3756614d9285a16b5a74639ac5e1789f5df217fd0bce6bcc323f517ab85ed75388e7c158f54d02abcf39dc4f978569ddaeab6259e5593572be2f957a94e77e09c94c8ef129cca452195aa059ea785ef51b611b5cf355a7f9f16edb8f7dbbab7149cc5f045e537c8e25b728bba8a34b773d1f5c76db33b8f11a7d154a47c39efce0cff78b4ebf0b4231cecc47f57e15fa8d7aede8273e599be344d67867a6afdf2be330aca4419ae138272f3e919af4aedb3867b6d8d3dbec773e2bd9cbe6b09c940599b8f76df53afb6b5b8946b3d119eeac665b8e7dd27bddaccf798a4ce33e293bdfd399229ae059ea45fa5e3b0375d348b563d69d4a6b9d52d1ea5ef72797dbe25321bc25d)
(pk 7 21 0xf22f9f7dd36ec7d9bf915c767204ef59315bde739747acee26c7a97be85e28ae56b3c67af8f5c2023f408c985e675c23cf64f4997a29684686458f9ae092ba54bb129e6030aefc2a239e6678babf12b4d756568a63bec95e71692afbae61324d8197d3e23ab)))))))
(br 134
(br 154
(pk 8 31 0x77df5eefb688e54abbada8fabd84a44f21c680df4689ff4261f4c1b7114f39db6a84f53d514afdbc35fb10eec0584e0d87279f90e525694599aa6f7df3c03ee873661f8d7b02769c18fd1c5f33739095db5adee251df5ef3724eebf9315eccbf3f2f15d5e3fae5a63b4ea09e634c2fe71d9fb7620f7d7ec4e7cf8fad166bf0d76c8f1287ff6ef84ba63bab1340b3989dee5d9e6416135aace7c98250eadabc8e09cbc8709da79d3e3b3787fdaef81c4235d5e05d2d1795c7aea7cc6d8a40ad157df84e7d41e7311e8edf6874f86772ab09c0e3587973bb4301)
(br 194
(br 172
(pk 8 20 0xb5984806a41e13aac09554fa74095ba1df6e7f722ff19a454835c4d70afb5c237bb586a7114d064f93e8a8b43b9c12aaef948a748afd2be1bd7de6a77d73595e4608c9a4761074b898cae091aabddf639a4c72b53ed7ab0fcd2ccd60d59d5a7caa33deb0bbe43b93aab96ed6d27cab833d46db9e0b73adcf997d1619ed219eae7add595284e0356ddffa84f668b0b8a74c63abdcc45cfb0aab7763cf715)
(pk 9 33 0xd5980666c88bc7661d10be71ddf2d39be42d6b3bf3e19a4deede3b5060a0ba551d2d2ed4a798af3ec2d12117dccd615d2dd9f6ef8fc6a73774124277e1ce3f447a33c24573cd63b7ca7d5e3f68e913e2c5e37a3b2d2136cae43550bec88793aef85e85cafa5bb0a9dfa536b59cc8504417d90b9c350e36c9e045d2752a573db4855df25776d301b7116584f30acdbbd2d73d5b2b984080c0b91da61b3e5d8ba42d707b105a1681c9a3b5645ecd3e3198e422eadcad311f83c0398e5e9e62f1741e3f314fab918dab76220b1dbe749cd1290e955515708ccefaaf3c2377fea1f879a4d387769f0c71d80d9bbfb44e691c344a8a07017558b01ab0bc6b62af05b45b50e838d476051bd2aef81434760b41c6a394380e90b56ebb4f809209693cda7ed136c5a2a1d6e571b63b4aaa9ccf315508048c5503805df3bfb6f5c5d5214be4df35aadf8d98686f10f3aacbb9343a29af48840926ab2322c3c31a4ccaefb44c44e689ac2798aa97dae218c854e3e9208c5f57d815b804de8ae3c68071fcfc556b126cf4c2a5a68a1398bc460fef))
(br 202
(br 183
(pk 6 23 0x77c5a4d05c0615e72dca5e6dc85ff6dd9ecdafba4558a29873ef4c6bef0b709df7d021a3eaa85bceb9010adde576ed8e3580b4d58b1ee7b480a4d5e5a5768b098e631d9df23)
(pk 9 30 0xae7d1ab36882d6fe38fef89ed5e3b0aaf93dc128bed1e3b48fe872ff39cd05b3012778a7b34c6fd268a4354f3263f66879d7d1a9ad0e019af4b7a4abea76b6aa298b0d30628fb050231df57c526f1fab915ecb4e739b48f1bdda20b3d8f70e02da8a847d297daad0fce2ab9d177c49a233dbef4c0b0239d555cdae76e0979ce67d052ed56fb213eacd1cbc0123578b7bc2a5b90c5291b4f38e6046b9d0f107573696b4c7c2f2f8032a01553d85f0ee7b112d45c20936b2bb4b32abaa639765ef91da3aef47c1e15529cca42dc20700d4a0ad5ddeaf21398ba56b498c33d1666390d56dcfa4937d9d34cc60bcfb3af89ec636f7d969f4ab5e4989ba694e72322c9dfe812b623ab014b2b34589dfad3ce692336c232df4af96e76399ac0cd303f7dbb1f123ade97584c716bc71ee97eab60b934368d4b5998e0f3efc8cd912777b1cecebf8da5a32d061aebbf12bcba83807de294c8ce935555cad1f694aafb18d82d131c9a031aaf8060196ab7df0343fc104a2cae446fe4742cf6aeef8af6e0f18e06fc6fb68c7d5615b9))
(br 172
(pk 8 23 0x739f5cca4f62568bdd84aa31c7335219494405ceccd53e803fbce629f2a8a408d704071c7e2539b0eb9cd6569541e9e6f11df4efa754e9863abf74f711f4c6a847b94fd3db44163f779cedc666ac51ee3d84e1fb3b66456e6a83c0494af83cd26ba629432dfbe7dc500e2e1c45ade75f27b1fbbc525a8f9bc1e8a9f1b1705b643f4322fce620f77dde5f1cf1f77cc7eccf1cf6e3fe0c7d46a6797b8755c3f5b8d3ec94f221999f54f1ca2aacc4f3165687e4352475f23bab89f94a33fa9ec19d34a694a2d573ea90b7be43d584366a555bed54559f964efb4ae5198fd1c4773b12b48f9298eab50a0f11ce389dd153f0ed)
(pk 8 31 0x1cff4d238a2a2c35f535893fb693ddf535b336a89687c62ac1dd6e952e9077ac8defd7a91cfb4d0deaafb625bcf85d233e9bc4e5e0def09dfa465555a2811b79f4a3e60c851d472ae56221528b7aa509c6337df2031fdde6b4f82f177eb76550248829f55c11b9c37ea71c9118c064f5587387555e92a9f95dbb314f878463f18ca4bef35d5379cc5d7c8554a3b0fead8740616b220f24c5bde9f0b554db6e570389af75bb0e817f6097406b2aac5e7976d9a1c2ff3b2b4e3b0e80a7c1673528946a528e946dc4759e98af07457daa8aa3b297c8ae5566ad81c55154143fbe1ad56e7398ba73aabe4bc2aad83c060213e881b7a28a5e570ffdc2b7795a2afd0be4ce61a029d3479e0f40e6238ae2735595a3f644d25d0ae1)))))
(br 198
(br 102
(br 98
(pk 8 27 0x677d19c4f551eb560312a7c7a9973d56096ab9edebbcf6471741f7ede231a777363d524f67616d28620f671382cfa34aabbcb43b0f23bdc2a9b09d0cf70b59c0e5f8edde2f2979cce792380fb42acb4c5b5cf049e7b2e0cf6f94e854bb45cd613fd807d2cb9e9dcf224aaa7779aa37749a7b43bec65cf2390fb8ba41154bb4315497be7d19cabdf73154e7fa43cf97667529884e038545aef9635777a8cdd993edef2c1ca8dde1699496f39b6b2d361cb38de7bfa39d549aa36d3d53ead9ec7633df01d48529f2ab9d56efe5acae0ce621920f128e7f501c8fa613)
(br 89
(pk 8 23 0x6834f213fa15129ece596bb047e9acdb0e43928c5c18f5b5e41a84a557d277be8e25fdca1d6535bb6cb47369a9b2651e7dc875265d6cf93e84d567a0469bf2940b650eab7d0688b9e812af688ddf2ad0c037ebe383f73155a95f106af70b3a5b5fcc69faf702ca9791e5b2f742208af3956ef81c6f7d3de54e60b1c83cd3567c8f409ce84da7683bbd57650755bbe8b8e50edeaca4f6eca59632e1fdc6aaaa94ef81cf536c1dc0628557f32fb4536ef3c881e6b77cd53d7831ab2c5f730fdf9aba69313cdfe99eeda8734f3ab6ab77c07ec19dc1bc956e48621f6d41be4d6f73d47a3f659764da91d9916da3)
(br 53
(pk 9 24 0x11aa992f098c7769b09cce8f838873f6253d9e665a65a566e4191e5ea734f84e5eb90b6b22509d7f1ea6c9ebb625699945583b9ce1b632745506f51b1fa4bcce0d3b52847df34b2cb455d35cfd0c9ce03453d91d0ff7dc1cbbe6096ac7ae46b6723af6839969df8ce692d1ca5e2762ab76d72401c2e0b42eaa865c94a67d3b43c80990176739364ce34d226e71910d44cf37569807558957e572121aa877243c8701f3f72cba302dd37e0b19da467a53681dcf059e9ef960d1319d55a637d58553d2880e176fcbc017e6fa134eed3234d97fdf1b265c1a96e5db04692dea9406f955367e8069b7380ebf16f7c0bb3816ae7dcb0b4550ce7a968c0ba4bbe1ad3252fcbf138ed4a5519493560b6d4d957df3dc5adda486ab80b34b462199fe97f9601d561a02a307887f4f4fa1a26d37915f)
(br 71
(pk 8 27 0x5e0d01caa433caf12d2f9cc4f87565bb07827362af6a1ee405987213522813df2ccb138d35610fbb0b23d34fdb831c4f6f896827626ed0e79214749167114f638be231bbc0b3965b3e16a903dcc525fb3a7d4188ce0d5686627965dc991549f3bef8553d45ab94fbbe03e169e8e27b1340ba459ce742641edf99bee0db18273f3489dbfb4c55dc8feedbea694e89c5e083339682b7314583192977bdcc48731e721e9487ef81f3e55ae4c4efdebdc2d159159cbaf7d5648175bfa0e8b868a48cf3214f82cf2d51f804267621efe3cdcdb4bc28e9ae83bd31f03e948607956e4d25bf89cdbbe02e910d70601fb7f19670c7692ad7f738b54a4360e58045b6e498f56c467eab658c90e863d33834bcabed85621f3937a61781e4667550efbe45c340affd)
(pk 8 30 0x328552d24b3582faed9e5aa1699b651a6aa87e72ca7e1fb05077ca6c9ad22377ec66de0c2d3d3be0595196be945cf967d1ee7518e017db37bc3f39b3e01c7eef8b51c69fa552b8b5dd1aa7c4cbb2f790d67314f8f6732145e3a09f444f9ebc88dff2209f7f5c89e6a32a8cef32168dfa4aa028b9dff9e37f3a91aae79041e0390ae27614996973c39f232a30d1fa2f560cfc18dc3aed8164ab32e70b4ec947e714339658c7e8bb2c7abf0b0f403cea365a1c2a7d518cb2c6d291f178d557363c936841eeda2b44e636cb89d8c9cd1fc15e70b5e68b9f5a5920d55a1dc197ce6a48f7ef7643)))))
(br 70
(br 172
(pk 9 23 0x1bb529db8b6d1eb5d3c927be5322ecb29335ee83854166bbf249bf4c870913b5904fd84c53d93cd461e65fc917ee03e1e38e458aa2e43b49451c7922b44f8773c1d10703f4c3bea1509182670f289908399f68873e1e13a74121569f789315a6cb6d422ae1dd50aa48fca27977eec87fb0661c2a3f0497e0a5351bbc879257ac9ded248bea99522c8ba541ca51532cce3fef007a5bc46707452e5e41867aeabf95a121740fcbdd8d6d515a430b2b2de738993aa4ace8bece50fd168acb15597a6c122efc64bf238cf78abbfda23b3e5e3a4c5b5853bf62f1bf1976cc282f2296590fbe5a5fae52b43f49ab28e75a6dd80988a99b41e910980554d2325551ae52d39d247f15054c1afd9c2329e1054a6a30308da548db8232ddb78739d05a9401e93cb7aef536d193790fe806fbdf5f)
(br 137
(pk 7 20 0xefe5fb90e296be5a48526798a5471394bce2ec765e738a85e7e019f22cd93225298248e42e7756ac69230121fbeaa43b9f4c168ed9dcf2182f761ce5d154380c0276ef6888c825569b98ef13a9)
(pk 9 35 0x6401e9fa318e4de8a320b379e4cf5755935472dde91da745d56eac2a659695cc5bd79a6fbbc558b4e65ed61762d622516d41c63f66a82cde05934a66ae939bbcbd0465878b79e1198a90645a8a52f72b98e58c5adf50b4fce77e4a85e69f39cd4a15d384ab10b5cf9b5ce62429d7d27c3d9c3381eb1e5a8d04cf49214385472838ece75f3ea94514e9f7c28fd5f6fad3739f616a6c39f7dd69078e6fb4721ca4418e6631cea6f10d2274d676f43ea9d31491e2c46a52fb44bfe7bbaefbec2419ebe64945119798a68a8447a2eacab2886456f7699491dce733eb4a55fd917138ceb569fd217855561399e84ef97da4859f2c0865b6a979d3dcf4f99d145d1310c5d8122fce77fddded26295688867639fbece1dbbec22f33934070e2f9f32a87293ebeeef41da64bec17ed0ca680c0bfef640692417d79aacbbf7a194567368493fcf13f097c4d73811374cd17d91927be5a0c7925ea0cc465840425de30ad7e032db56cd64943b7c3bde9f687e785a9a26cabe48eb6a550f3a6da318ef91dfd13492fba43cda7c62fdfab55)))
(br 86
(br 172
(pk 8 23 0x4924fba68a5641e90b6350a5feecde078f55747173dbcc1bbe4c7991f9af963da22eecbed30999a16ed98247010d1f8e7a6cfab47ddf41dc7c6e0d4295aff30499eda5f58d8237e9a3c6f4db6b9c8f334120b58d1f530fee27ba8c6ae7909997532a220b17e1c73e0c8a123f431ea52470d73a856d244edd8cdb053873deca2ac63f4f007668af76d05983698f6058202bb7429b79c0166d1307bb0c182af93c6433733da4a6d711ebbb317bb6bb663125edb49e437741c71ec60fea4bdcfc3f9db60c91678b0bfd3641f06d5)
(pk 9 33 0x4987e8b11b094c76a521aba19d583c46ef9b055ab0aa94ab627fa273157be1336c93d34f95643cd88eac7996b8345b32afb67392bbd1f1543ddd7b9890854e633efa8c45f3a4ce6b2b6d99a83a852103e1dd1c0832679bbcaee0ca6f701ccd39b559894847eeda18efd8c20d4642471280e87524f8f576dbb617bbbe5af673b4c6f3c1a2a9df36c2d0ba0b38ab6395c1ea524e8922faef99c4ec11cf4743954f652c253338f5a204438a017f40708d998807ab77c471f8f59f163681dcfb273879084cd352afddf21754d5608c1931416a3552994a78e68a4f118e639a3bba0482ed8bef339faa7540e55218eafdab01ecefa23627d3648f6846762199b05b42c2f5fcf8e7cf15df694015173c6ad20d0897c9e257748692e71e8ab0e4719bdf680402076d7393d16adaeac21a23a52d3aae71cd1d53d2d2984e736edce5e09d9c076d522a94a3b33290b01c93c127d1c556b209dbe711e05cf1bc76f5ef99))
(br 78
(br 136
(pk 4 12 0xd9535f3f993d6560825bb07b6955263f)
(br 157
(pk 8 27 0x7d159357295af96f53a2f40e3f98b6a94637134a18c483a237c1385cf0790e04ab4cc9ada0f2321ccd080cda09333481266979a6fddd458758c11dff3c3217ed62021973cdf84e691704a3c23a322e9d58d25a66c24d4eb6ae52b57173c02460309bf6c5495c1265e3b7d012d6f0777fbd13ee236c6fe785ac5a631237c85ead0b708461f3e1451732522f04bba423899a0148f93594a4649e2f4537ca5bf6673ccfd3086669bdb40726627d7dfefbe27fec1eeeac60748582091fb4ccf218650e38bddf7b4faa54e9de12cc1901235fb9)
(br 137
(pk 8 25 0xcb0119c5398bcf7458777484662f11ed22c942722d488b67afddd45cda13df0a99616c5b690cf76b3985bdf2115c844e2464c2a03cec539b697067342aed9addd28d58357625036e54ada0d2d3f08c3fb952be7b9e64f398ca6d4a421a1390e16b301b44ad07be479e94d9cd4b1616aec4a026e4b98b3f04ea42b96a941e32531e82fbb08e4c2be6afd726272c46ee8bf4a3e9d3cd1777a2895ee34c3d29722a3b77cae43ed32c9d6637dc93446ef8fc4a19ab2d0fccd761fc6fd2a58e2fc4612ab39812ae252128bba028a1a87d3)
(br 98
(pk 4 6 0x1574a1e9f61208e6462f)
(pk 9 33 0x31bf32dcf33c8745d0d7e626589c3dbb7d4a69f2fcc5ad8418e525aef7bb1d4a667e92f08d040fa510c25732c78942a322acb52a8ad63e66f4fb98e6fcbf0f0644f878b129ee1e074a647dbf88f9ee663fbf4f1bf9e3132a48a4a879ac09efe2d5a3988b73f34866f699ee659ed913c29325ffc89e5ba42a395df2b51f09f967d3f608951713fdca2ee99eda6a22d99c4bf778e53cd1f77c2ad2e61934d3dde6a87865ab62c8bef77ddd107d59078e5e7b1c65b1c4a8a6c9b37891e35b4d6526ed98e50853ceadeb76c223689f8d28bba7b3ccd68f9bb52ab0a85dbf37a8c6a431cd0fb4fb4af70695a52ab0174cde43660afd8b42373cab43348782ee9bf2ac0d84c8fe63260c32860762c732965f7d7ee43e91ae2b95fa952988b433f67d7dc53dd0a4cc5210e6997b22e7d5679a19a5ff44f139f522696b14b9ebe17e88b7f2f411b37f727d7dcef73d7ea79622afd965ed20920bb63214b6cbc6f35875cf212bb362fcb6e458cdf5d5fd641a09a52b45691865f6acb90f62da6cad56be27555cfb33dc35197da1c7acb7b968943d96d590916d1175db594cb4f6681314cbb88de43dfd28a68abf9b0b5719fdd81)))))
(br 137
(pk 7 20 0x779b5cef714bef164304ecdd5b9499763d837696972aa5ce99f20f49cfb498e6b0491d0ee753037491f0ea2e03454f8b47b565c90f4a2a5594cec8b4f855a693730250776c94c7a1582e932fe10cead16052b86bbc2a45da9f3983caad3692f)
(pk 9 38 0x34e9827c9cebdcceaecd988d3577e3133fd9f7aada118359d05bd1a4cf3af76626f48ba8b39ff54195c0b1f3ed2834b4a515697cb7aeebaafb55b9d1e32d1e6a7cd1f39f68370e98854727b2e2268a9252f73dc0e98b6d8c73e0ce0c3eafa129094558c8ae639b837f334cb45359c110d7f428bf097a9f5967d7837791d14840eb690da35d047093377bec868775c42af765b6a888e4f6bfdb1cc4af7679968f82b7156507745098ba52a148f76d3d6fe03e6d0e66089893cc899eae855a28f93f7e4ff540fda39fd89f590555dc27dfb8be0f924965a19961b4a18fa65a0790bd46441fdbd90c74d81e1abe8ffd3ec7472155f9f4b4090abeae7129e663eed113dceab16a964c59ce537d497d93defbbb918e6b7c855a6730566c4620b16885b7e26d6c1e6d131077a359beadbe89cbe5e698461ecb33ae4428624e2b4fecfa73e79bd663ed89999df79c577d07b762f693397d27f27d9f6549d3b310cbd973ca98f54d6b939a25099271589ab55))))))
(br 154
(br 206
(br 196
(pk 4 12 0x3f5eb69d37dc95ab2a4c052f1fdb4ae3b)
(br 127
(pk 6 20 0x12a3aacf33d8911385dce902eac73e7755ee57178ec8273f7c03a3e59e4bf3d0c7058e75d823c6f2905f47aee8165ecb7b9ecf332196ca8f8cbd30d68b762f77dce47795659b)
(br 172
(pk 8 25 0x4d33ab3997ef23f923a4dd9490c7b77c019972dd56d7c828e73bae5015e75c4d1a5de5682ebbdc3c73032db7d4bd2b578b7acbefb7666da4135bc71fdaff432731ef2df65227043962755bb6039a50df41c9ec2c2755b4f040b524773cd8f31f04e21fd1fc26d8ede90c2c2418bf935fe6daedab69dd5632f7cb0cebce8fa6cb45f523cf2840f4d7bbed25b5ce03cd8c7ab47c47a74f2da3fb457291ca4915580faeef9b3663af72694b6a75f67303fe23f81ef33682a3e55d6d3b8f36d3cfd1e41fafa40279e6fe46999fb2f60d2973df64726fe7767e268a5f6ad80ac77bbee94e8f19e5b5fe6ab15b3b9a5bcfb72d385216adbece6da0f3323f2394e92b427669b10c90d2f6669c21d2c1239bddfd3345b4cbe5)
(pk 8 30 0xd3977f82ed9448f129ad757759595a6f2381ca4e65779405a1dcf774c94894420f65e0806ad5940b9323a8c7fef9df7b47c325e058a4c89cabfb4902756f7774a28723a3eb94879b7d5d501cad1fcae1380cd6ed9483ce7ce18f56e73f17e6c9bb9bab3f275042ffa5c63eb29e58429bddf11eefa55a26f3cc82ab02fe992e3e51a32fbe526b81da23f09df692473be72652ad5b06b2d5918d5b23dce47194936590d71c6573b691cb6df123d3bd5bebb7ae568ae827d793788665e547e9c107be5d73c78de575517358fe66644916884e9b11c4a13b45e54d8795aa7d3))))
(pk 8 27 0x694d83de77efb68ae54b2e729268a5ac061a62271ca41174fc765fce8c9be6c9a772473586372a51f4d90c6403f7c6d68b1cd61e3c8fe9c26eca6f497277dbea7ed8651e1303d763bd71a372bf6b84c1ea79f14fae0f4eed29f2f498cc9f18faeb1edac10fd8df9053a312f1db112b42119332db35b4de6a7efcf2e76f8f2de0fcaee91db1cd63cb300e5e1ac9e7fbb5944f47b042673e99a62f029321cd817dfab09f18ed754e79b58f3f499beba0b1939c0b9e435ca0780a6cc45d048fed365f7fe8a73f37d0e52d32af9c65d75aeda9d292fc2cc4ad20b04df721485811567e05d3fd39fbe65))
(br 178
(br 102
(br 238
(pk 9 26 0x7d0d7bfca740bbff527a4a755129dffa815f7e49343d813252bbfce0d17b9caa3b2397ddfda01150690c0e1901499f2953ff62b88ed7778ca8d4b3e4129dae346abb4749bdae837e20dc11bdec6f9232e73681cd92086d28170d2aaf12fb1c4115953bc5e35d6db7a74a51755c088203809f554ec7b1bc5477265a2557e5d2ab2da292c18175fa7c9fef9ce3b0a85a3d1c8d4fcd267b23baed94fbbe1552e96f0cbbe071df329a16a949a251e8141d470e17d142b1fbdd5d2090f488687244df17a8fbe03cd809b95f646191346f7d2f0be495c4de0cbd442e937dbd34fca943e4c81fc69b0081c8a921b4e01efbbc12273bf9cdb4769b11a4cbed10eefc4c15054afce0301087739da8380c23ed9f09cf6151a490ac3834422bbb07235250e3f11bf302aeffbe589f16a94064ff7c6d18ae92f538f0defba22c1f706dabc438a6ab273a4289b4b7ecb02adef729706414f85d3a5711990b5b40677d3446576b9b69c2743b9)
(br 222
(pk 8 23 0x349eb9d7e0797fae1a79764f6644477ca25779785e9132193ca7a9b2aaf85f25ee3b0ec3d0fe5f4385c5fd7488baae871bf6ec154cb7a488c9a3b2f0cb5b9c32196f11a94c71d8fe04b43d7b8bc073d4860f20955b5262e02eb910e3a660e4511dbdce1a03f4c918ed1da102d4741c72620fda528b9080e551946acb017b99603f6e7092ff766447a19d2093c84cd64117b792a8ec9349db1263a0e628b80e0f150a4b6c2fae9e5906bf6bb765a268ecfee0ce69b3d41e60c86420bd385a16dfa7c46ac8bc76557c90bca620fa3)
(br 214
(pk 7 18 0xef9df55154bc2a7dd7da6f39a7caa9b26a4878ec4ad8c170abec764d1952a09df4310c2abe19bf2e3a3a295731c129b7d847f5de92270c7e80a4b9d7e55a721cefa54ab681c21fd2a80ee73f0542eb7817056fa4da5294eddfc1bf6041bb4a50cb781c6f00ab9344bdf2d)
(pk 9 27 0xf29c2e92e718872f7c3957430e5fa048ba411c8c6a3564d6ef2a9474a159502ebb173bd02455789ac09ef81640ab25a0fd04aa0f306ef6958f2f2e4630a98991565261fcbc2d3d85cb93f39a0f7e21bbda57f89295b7ec930e7be9a3ca5a620ae93d07f4eef8aefa35ce39c91cc050e9203b9cbcd3f601f127db12566c4e1bc566f23934075701f41d0e05362bc99cc76b951bbc4324722aed1f30f4910a87a82054e4a81df2209ed4943a8c0aa8cc7726d00fd438fe43a457243c97062b8ae91a4928c68f4f7cb21c0e029b7b1bc313a42c8f4bb1d9aefdce839542a02f2bb623fb10e275280c76a32b9adee09fe41bf4aa244b43b153f126926bbf5c90546473831acb43bec4afbdf0af24921523969b4e59643879dfd70b5dfe7054f4f743fd435f11cbf77dac82f72a95d37868340954b4e0c48315c06622510cb45405c54150940b1ce6e68ae15a50dff8fe8241bede57a804952bbf7f185a2a7a956e521e8c2d9f02edd86a90cba9d51bbc41f2681e46cea5e3575e3af885eb723d52210edef978e0badfefd9d476233d4bc41312270bfbf3b99))))
(br 94
(pk 8 31 0x7f0693ab4d38ca5e80c7a93b1bdcdea383576a32d2c7f20d36c1fc0edaa3106696d60835d54d8ec0e0ba8ce216fd4deb58361c921e1947a847b351adcc2f550bb3e116ba7f14e7b3fe91565929d7c1ac19b4f7ee22a4e9c1278c6f8195dfa9f542871a9afe8b1fd12becbbe717e766957153eb139ccc02afa776b2cf54e3b0e8ca4dc93222f85cf9245635bfa7c1796402d2dca176292a6b2fdf81e2704e465722873367389c2bbd6fcbf2b8d15cb476e6c56ba7390b1b9)
(br 86
(pk 9 31 0x36b9cb4951a0f310100aad385a15312b5aef341f38e4b2c8908040e20f9704c1431e8077a867b7b8f58c5560cad05c071fc1bcb5be8205f3a8bf729ea3d4880a9c7ef87ba7293d47a4313a1c6d91603855a5dd3d94983e501ed811dcc85ea2301c82ceadf738f5c127faa23b3c3977c2a8601a14efa93be23afbba6213f6c69432b41711bbd3a2f4f954f55f8e72b2c86f02c121854f4a51e8548e872d3be02d29d94a3d5fed323d4eff96ca5f88f4320a2c6da853c89aa872447b260a267b62f18db4c182eb1a71cd5244c8ac7a9cf63d1fd6549ae55f98d740f21a2c4ebbe236fa1c2a93690780e833608e65716f056b7994310e6d3a21919ab728a450a2873377908b4d2d603e62faa7caa3b00f540881dea678a28664bf32a2cf60cd28547b73755dd310790c125242553d0e4ddc50afb83d2d6a834e3e2a9c7287da69310790fb69b38f6b8dfc3997e2af533c1543208dfce3c079cc925ec0c7ed0dfd7cd53684a2ddb314ddc9162da3d1)
(pk 7 21 0x22c7770e9902a349348a85acb02690f3d50ae3c8f0532e9c0bf6c23811de08128132f701a8d241ea72176f640ff9057f42e5c1021383dbe3e918e55a5fdc83952010aa38e7dd347edee094921d0beb78a76f2aabbb423992fc4799e71ae48fe37dca8cc1a1c0bdf3eaef84d0e3f88cc11593))))
(br 194
(br 102
(br 173
(pk 9 27 0xf74ea7da404a4c40711c7237bd855df29cae6d92090479cf8dc469efef5189e809f11bd6d8d294fcf8869d94e1af336c5254ae9352e98aea3cb013b5968a92d72fa4d0c92a34501cd65504e9dab8200fb79df96514f665a215a74c709c9a6b56d575d7da945fcf63b3ddbb6918f7295ca52664abd72bba61edbe158d42779bbd15da454931788c766b55954af24551b55cab63e97d8edae02c46f658df72afed71bd540735b7a13ef0c94a154fd3d18559217ed24a90ac633db2c07014748ed39de12a302eb973eecd3ae6927d54c7377ae37a91185e551d8a61dee04c94fa7a22e55fbe36976929f0be8e9cda034ea9572ab6de8ed3e235509ca70243a9da61aa349193dd8e45daa463957be691506b4e272c9aeb92ec3b231bee52b9ce1a2932431fb2c1a7637c93bfedb74997df24f4c15a31dfa5df5539c3457cb3db4c0af859)
(br 151
(pk 4 9 0x4aea7bea315d55de3f09a9dbb)
(br 165
(pk 7 23 0xbddeb95266f0187b335652f3997f50c81c6a73cd92aaee0c32f23cb59574e15dcb2f991fee46b779294e6b41d15bd9207fb992ab17b5cae7e1901c0401d283ab88d2548526b495f4b3df0cac7b1)
(pk 9 29 0x1a41512cfc94a6cbd56749a2272a6b15dae6b94652de4b3361595319b41357016f5e6027de72bc4d64abceba0a84cd6dea8ec78de9c77c55b31d36422bbcc3c576d3e694a49ade9a895576bdcaefdc8bcdf1cc64219bccb6a96e4b9bc44da72e68ca76ec1b4aa31be49acdde594a6a49d3ef18e01d29287f0182e31b7a4d5cad73f006efb6e9cac356d7986546572f0df72436d69a8d2572a4c5e01ab894823f5234ed131eaf837e931c9ed3574cb9b10ed77ee572a48f49ba30df4aef9fc51dcabb2b499be79ce8a531de6abbbc7141df62f15f4ac7aa92a5500cde572ab9e6377d8903e6cf30e5ac269337c5f3e0183c0fd7231255ca5462f3b24e99b26a759588df537dce03b9e9f13477b5e6d79bd90ace69b48d3a69caccae7c04f74e0ec79c90baca7b77c9431f4a7f20c5cd3de26b97d25ac3599a5f9b4feec69a72f24887ced94f99a4743b9e03c987e7a3cd9068777dbb17d1925ce5b66f7ca755b6977d46aa0d031e4fb236d37b65df1799141a543d0b0ecbcd665369f3cd479653b4ab6964aab929e28fcf51ea1d959ec05969f335cf5e224e6de60313ab1cf5190f2526cb6c8084eacab9f6bab60f2bb1))))
(br 94
(pk 9 31 0x37a8b2ecdbce1a929d3be8c62f6663b698142a952f86617b7cbf4e05571981cbd5c96813f2424ecd8add297897cf31b664435a6678b6e53a62066d2a80e5d8554e1febac495d266f8bc76633e20f5d0f04a99f4afb68d74063f9798ff2b364a8d36c926c543cca81936037f9b45f61a639ee3f8ba3d85c2bf231f090ebe29dd7c1307cf8b6e58905581deb62f4994ec10fe16c4f8aa8ef49f21685a9a2f3cd4fa2d3498ed3662ad9cca50f59484df0f4575c53dcab6466d35d36c735cb53ecac062f254bac4904bc57217e6d8e03195958bc5a9f62748f32f8bd3e9a1ae9d88c29a95550ce6f042aed26f9d16df369f2c72f8bccf656031acb46b32b12410b6b61aa6954e762d3d130955a4f434b6b1e6c868a4db5886f33da7595b122d1193ec466c995b315545c906371a74da594746a450799a18b5167b65b4c7a9343b9e762c74eda474fa1ca74fa30bc9b17e4d89450d9503d599687492945a28cd5cb88d08de69d1ad17bd2e527446993564af380cd25e4db7dae22d366457c460f65a1cbb1294a293e4c29039e94e03969cefb6227)
(br 86
(br 222
(pk 8 27 0x2495a7b01c461507988091c346d93c657067cc6a45a773852dcc9d32286ac83d3ab6b9b219faef920988245e4ab9909a5550e33ead253714a70f2f8e7166ba2c8a124ea0f70636c8ae6422f2b9179129f9c55b2ed09f72da426253a0b76b283cab46698e6a70bd4c96b89ce3cad610ab7f1c89c7f0670605eec630b48e4290a53a2d58e7dd376a5ea3d6ca155eb1671ecf05a166d836c2f69b53c146948ea77ab9c05e3c0b572205af18debedb444c8db6648e233327806e60aa1290f1854460f565564f7065e1cfd52d62133d10ee63d09d25d57399a9c6fe9b2902e29aaf743)
(pk 9 35 0x3695c04d911990ab823b7c978ae0702c5b1d22e94559f2b7ae1d879cc190b17825c783dcfef89e6fe01d3e0f3042d320f21048ed554e77f5c03bb050170e53e0a1803b3209cf4c16848edbb564f36b9cd3e39aa80e4f5211e9c35b40407219cca66c00a0ee75299e640743d6dde1a52bbe1e7b0cb653c7ae990e867cc879243cd89cf735ae411495c71ec4e9329c124c421493071d890286f625b3b5259e4c79ab4e3d35c7a399bf04ae2d1217aa4c78ae16b947664c16b931e3f82d72873547aae442ac34cd25ce3f931fc79e45725284e9371624174e6fe1cf04bc71e477b80eb8e2f1fc050efcc98f9b5942d5c8023372166a99f16608336f7b9353b72b8eea95ccbba55c9b12b94b99b294310e5aaa71e6790c7f499abdf08616efa6dfe677f126d2ad5ae38174eb29aa6d8f22e7e78ae3b697c83d1d39a943ff7d0445dc80e3571ed73580a4ccd0ee760e98640a09c3cc8b9e520c85d397336d30c185f7cf1cbca701ef235f05a412f8bda4358911aba05a74513))
(br 106
(pk 0 0 0x0)
(br 78
(pk 9 29 0x6d9d551d9e6157b8ab4a0f29e6c5e53cf94ec405dec2570089c5591b6a7e5466cb35eb8274aa83e3b4f904aaa4a73d95576296d35d88685e5e3e6812c42fa7358f7aed91eeac0855df2ac7c62fbe620bbbd54b41eccec9acd7ab2ec33a58ef93d89bf66b07864689c033a6cde22500e52f3519273645ed2b8a72ecdfe797adebe4d7de53e560de66ad46063f843a2520a593257518bc7fef9a405854a3fbbc069d292baa8f93d894a4a76fda2321d566435734239d3342a5532e9432270c94f3c39218188623a3307be6d3f80ee9dc806d1174bb013cc2a3204b217efcb2977ee4d568b0a9d892ec642ba47ab2a4c822f118ecafee2b835f52752a9919f4efb1e7b42bf7d0c8bee82eb7a9e4c6fb294fa60102b086b4c069351bbc672c3ebb5bcefaab4c944999135545525519869c7b73406ac3722675d263dedb2ec7b9d575bb35c0713b6acaa30ac6a6bd390420c5ab8afee252e7be55de926a701152d5f)
(pk 8 27 0x1e6cb53ecae4650ee4729028418e75c8231c8cd3d1690669fe31487646fc665dcb4c08d7d336a2d9773de19157b3ae2a5581fa6f106572dce5655d19ae7f172dec0ee6becb4dee0629db75c64bc0e70453a6dd85eaade538bdae3bab21c4c339669c59b2464757255197c42b7bbec05021509ee51ee0572412aef4b41fcf3022f4900e6b81de8c854aaf90788db55c169955b5d96930195c5ed31fc31a099747df))))))
(br 127
(pk 7 21 0x15cb9b188dae953d42755841693d578bb663be66b5cae54e97c2ed7255974ed3b71aab7f40e81584f717b2d04c4ad539ea6f0752fb08ed3a3ffd2ac3dded703c4edf104f577c0a66e7b081d59517c18f2f7d1)
(br 102
(br 172
(pk 8 28 0xde172183cf7afeac8da7e6f921cd8d8893a82572968c93569f01e86c45f493d868fde65c5e38343f760fe48a8be6310cfe3bcfd38e126e236d3e03311cb836ed14824f3f0bac7e53bcfccf89eef29b287518d21d49094a723be977a6f406951fc9af751905db1a99b1642ed35642aab9d10de249afe433ce5928c0f92faf1dea0d6d6f67427529f8bedea0c9a6b2b978d564ed192419ea3de740c3fd649df1c64289f5d3ccc55fd78cee146be4d4e9ad0c1e5779472ba988c7ae87363ef9de9f31d1)
(pk 8 27 0x132fa09f6ac0601ca84e62122c70ac06e6a5622319ea6bef9e6623cabe6f3590e3e1fc4e312feec77d8f24ef9f58e37be4177da752a1ad35f1222718e595641377d2a4ebcd506ac9acf31fab3be2a05d96f72b989e61e73d2c98ef7ef2c609c3c8f4806efb7c2aeba5f37fe5f67a854272f4f832c2634deda31a44d615078c709d58e443934e390fdfd2622fd712ba4d76926ae2f35191c8fbea6f4fe1349b5c135f01fd11545ae031fdac6380dbd574bfee2c7a7c70fe6f58d5d3cc7666b5cbc6b7d1db11099e6ef1fc86d76f83fb5f480d5ba50a8db2a1dc95191c061e5767c4156d88921e5f7d44e690fc3c8e9c2f09dae23c9aac0e0edce7b0a9774ed25f03de6adb9ea527da4a596ac97dce863f80c29e3ee709d5b10bc275291863e9d77780ef7d1))
(pk 9 29 0x2acef84afa92ef1fca48f4e6cf3a187f2f43b9f5b4e3a94c5654f88d161577bbe2c6fb4e874582c0709a0b5c53b69cde43c0f5f6f829eac2d7ce7efbbcc53e843e85a1b0eb4c8278c03c11d5d1d3b7d2655a1aba137daca8a87458bfdf0744351b2df5ea0da47b1b6dbddcf291187b39ab39665e0bdc2e9c07311efa95bed3e50790f6f89c55b7c3691d463fb0d3bbc465e36ec842e52d74397d16f249e721bdf4473cef9e6e0c73796ecde21ab7db9c8e3c69252867b69af855e527a29eb729dc416d610aab6638cf484dcf2ed4af72b8fe030fe0360fa71c2b03fbcb1d674d3f2b7f58c264f31cbb417b8a5d36ffd39efac4fa2f31d71ae0e7b31e913cababfa45ea511fd310ab44930d0f016c1da6d1d8e44cf662e780c2ff460bec72c81ee76fab668c536a2a18f24f4547ab135148ea56b88fea47fdc1cba647c691f7cde3b7a2f279893a76c3a8a7a9fe9c352f81cab56d2ca948e230acc406ef007472f9f17c5f57516cb29049991dbd7f99f32090c07ef268c7da27fbfdc436d7995d2fcb22941715610317cfe0ab682ede90c1e6397113aae74ef6217a13a7fbd5c7f9e935a3aae80d3b807ce2320b7a4327a2fdb93f)))))))))
(br 153
(br 166
(br 172
(br 154
(pk 7 24 0x33ad909ba7cd6572b2f67308598a74f2c86fb2d6487bdd85cf9da6d7913fca7dcb9f412ac813e8d0f76a033661beab61abe7dd90dc09f6a0263b3f9871744f538bbb4d3ef34d0869addd399a6a4860591f255f80fa6c65972fd367321107c8ea5f2901f011948f17f0dcbd26199)
(br 124
(pk 8 25 0x151089df645b592d91680df4a2d2ed824578ab0c469b4f8b4376ee2be8cc39ce1d5ed961bea8b88d36839adde2d09df484aec70e715471645908ff8738ca2acbaa8f825cc8bbb795dec32bcb986429f7d2bbbca396398278b4e611953a8c5a9b1195ca242ff39175376f55ebf19f4e38ffd6a8b18fb22d2fb0d97b48a6ecdda4ff719f35aa2cbebba3e2d41d480bb54bb3)
(br 194
(pk 9 24 0x6a474f695f7518942618d478649adb08ad13abc37de32bc0c6b2d7788389c631680d46c29f02ab8aec71adbc7fe3667c6fb5833e46e3e4d4add1e949358ae5a3ba05d3ee24d6fed3e30e81693da8d24370cad9155c57a3490c7b29f61a2dea3bfe54197c4ad95ca56b7a6b16a7f6d74690050bfca789427518173502ef61ac4f72867a4086ea3deab62d29c540b97ae84e6c4d86ae5018b6f5596104eaead916ad84e6e4fbd91d268a82a060567d71c11641bedb58586c8987b26ecb58b0299e9553868afa6ba94f47a453fe4f9a66cae52ad84dbd3e4cdb5466e2b7a4affe4fdcae30062cb463016b1ca54c761ab66446a13949ecb52d3bd3fbd259157d8069cadec808a9dbb1c9f302fc8d54603e87775633994e9228d0aff2da1a2d1ac08f96b9f0aa9c9fd902d0e8b0101f3994869f351e90f78b6d0b6c86b0d4e722b1a785c7f85b4d7e85)
(pk 8 30 0x11f45b76da9dd5916be55c29fe8b5fe697ef9b18c32262b8d0b864547c94a1d639b13b2c2de3e0a95cc773c4a92a75ba3e5a52cb7ae19f6eeaf23e46ff0f761a6c55f4668b58c0a976d19f90b93f5911873dde110ff2498f9495df4ceb63e85ddeb180e51d6dbb26e2e29f7fda66e23e6e9f51b0bfdf60e33d6e4f32bb182516cb4b94b682b84cc613716b768b6d7bbfcc069f4d836e6ec613a5d5f15a6ff6b1145b635752ab50d2c73e021383547f4ef4243e122b39b192f4466452e1733cd6bbabdfe8f9743fcdddb4fabd77054b59e57cee0491b0b0643a5c64c71741b368b0b598cc159647dac8fddc4d47d597c5b4dc0ce8bd51f73ca5b54e9765add36fb5112786e188d5ed37fe913406c37fb6a3aff33597aafe2d695f))))
(br 173
(br 152
(pk 8 26 0x4d9bd69a4c65ea2f3eb58dcae9d06af57b3ec77631ece4da05d1f614efd1c8dd2637e9d1748cd0ff52c6666b60c1a9e2b8e4e79d8e23f97a3945e873d02e2f4db0c7a0ef0fecf92bee438ecfb6a1ecb8d7f630fb89a9f3d7d93c631ab4c64aef61bece2914b57ba71169ec60487538ca3efb1eb4a4b68dd9e4fa1887d24326fd8bde54e9a53d65656510447a3b2ba2a7df549a4e6a831297a9f4e9374c5234713dc711c86a1f6bea61811b)
(br 137
(pk 6 23 0x4feec6d6eee8ca9caef6eea214725b60eac28a2eb4583efc64bca9df3e8719178bf864cdefa4089b87370d3df68ef03bd)
(br 127
(pk 8 20 0xdf2be7df6638bf843067a9dc3b6f979ef7104d842e3db2ca7b1cd986fccb1dbba9f4dbbcd64dfb84cfa131a029ee7baf33a4d326c6a9c0b7ba8ab8b53d3da77778c61393e0a5f47de6a6d7e575a7dc9f074aecc51cb0ebdd049e515a784b732f35f53bc4ccad3aae075a0c9a9b283fa0ab49bed60bfeb4a6d985e5118e7eb67d26e5df6c26dbcb31c3dcea2e1c9a9f1797f4eee8392f31cc833dd1a0597dafc66dc1afb9c7fd1951186c78bc36ac9b6e7d41bbc9a766931d2e150d57c3)
(pk 8 27 0x43877637d876711c9ecae6b4fa4c86f67900f899442d651aee816a40b3910f7a0dea863ae91bb439ef32fecc81dd8d5634869f8f9d521fd47b394cb8af71f63b5069f2690ea555b30c6994947d5e57152ac638ec16c261d79226ef7a5bd6c0b1365acaeebaa5110f6994929351f54a4f4cab06fa5f6cb2945b65ee1eccb9a095c56a933d6f5a667a78da3487362b6d2349ec26b7d416437b9ed56cc1dbec7b8669c2b50593d774da3ed358d3bf3c93bf0e27d490a7eb33ef79a66b5b0e2f62ace3e6a29e6bee54ab1c5f4cd2ba55ded64fa545419daef27cf4ae4efd0e54b76935f90c3d1533d261a6c6a374ea7d1d2ba55de37d4857eb4e1b))))
(br 175
(br 152
(pk 9 35 0x53a5db5b25eb7add93cc70da2884693a04638291f0d9840b6435cd88a1dee00ab868ac3dc7c0cc3f221d5e329c1b7cab71f1233ac4e90f370d397cba14ca8f6b502daf9622b6c028a3215a1c57638bad6359ce7702e97278991f664e9ed169205337c8696d9afbcf9372d515ee7b39b687a120d5fcec9ec3a1a1e8108ec52b7a61b3b8ca7b7a805f28acf2dd38e2b4f571d893d42c0124e9b599ea7b18ccdc731b09978874b5476b6c44bc6474dc773e51a48975f31cd9435256e1c5f1b010be7a34cf0f44c6bb5698c73710cbe2f1bad51f67fe016d1831a76d3c1e85ed4be76ca77ab7c027b6787b6e5c7019dc3d4bbfcd6e870d2fae39ea1347ffc361ccc79728a499a1e18054e92972d4dda48d74e73699d4f8767f61018a37c0f88637ff00a2e3e0dd0e86362929dea1b1a45a4a781b631318e53ceebaabf9ac9e131ba4cbc73214fab6d23f8f1b9e463cc70d17bdc2602ff6d27b39b)
(br 127
(pk 8 32 0x16ae68493fbb02bdc7942512d53c67e587b6ed357b0c76b9542a2b8f05c73053bff6d2af2cb9ee7ac24f2886b96b74fac61cf49969ce96a01fa7d91d58f885cd146857091ed7c676a4f5ba2b655b19e98263453cb0b0132e24675b2510d5bb093d968aa79b1f31f4d8adc38cbbccc2e2b23e47d7c652770c43cf25eac435b611eb64f24f451b0b1a463e2304ad465579997d860b8db2baad9fc6f9901583458b30c05bd9909dd8ef505e5891d326e9ccb0f1b343da86534dae28df193d97d3e6b53b0c7af7b71cd13af65a8658ee933874fbdc0f93ec3289cc76efef7459ecf8b34e80fab979a467af8178f93b1409ff0ba46658d9971777)
(pk 9 28 0x22b29ed4642f7438c74ebcaddde0bf69ebdd26e793cf52199f864ec742fc20bfe541a7ca5eee7abfabc8615bbcec46643314d26ebb8b18d8f8265336b52b43d0d47ccf4f94ac62bc5ecb73fe5ec2b06974667285fbd06c7446ad9252e66da47ed4867ce6c04d6cc31af341b1f3b0c33517adc20cc7f90eef15f05fb5e5493ded1973c133aa30d05fdfd9867f21a437893ad9b188c17b363983e9d8e835cd36497675b2755b49991174465f60f80c2b17a545fde6ac741d58a464355a6913c4df535b123fb088eee19d6c9bc3372774d95b374ec5a72d458cccc197d3f5b007cbd3e8fb7d967b0da7059a79e4f23ea6ea88f4c458d5225bd6c72b769377f10e5358c12a48ea8e99ebaa75dfd6a395265e7353ef71bb98531b8661c132fd7f14eead9454989d73430dd98ed362fda86a12d30bd3f4813d2cf307fe1b)))
(br 169
(pk 8 32 0x3ed1f076accfa6c29e958eb2fb3ca83e6608908247298e5e812b6d41a2f1f23a934504894ef684fed04a4d6e8ba44639517a30cb8fcfb9e5e934846d38d78435ab263e91caeebaa42f945c766507369b209a4ebca6645bb23f8661978269c8fd060329c567def4535e95ff109ca34d26cec9532ff619d1a48c9a3b7fbe4bd08e54a6c29b8850ce8fcd0c9f74f5b06479a17ad99b3abc4cd596111a2c932f7fc91868f9ad36933efb31dfe130ac5e2a098c349e935ab24d126b73331b76885217d4d6bc66c2df4a3fb50c43924e8492a262e876c18be9c69a709f9a49ad82b84a38729bfefc19a5c36aebca6b25de54e6cc8b445d1bb5395774669e510d0fce6c7a7bcb26e9c5ed35ba2a2c650f476b19908dff3e057712a9a19022db255f)
(br 181
(br 152
(pk 8 24 0x72a4e9d15cd7ef8b7af914291e874c18bacea3db522ca8b5af01775149e57ad88f8ad31a2f7a0fbc653a92bc2c5e978df5fdc70c6668a2f0dda1ad5b21adb27afc5f3623edf77a21404ae951fcc1869db98efc7a9b3b378d1d33d21b50d48d9a2da60d7e394d6ad8f7363d8df953b219b46ce6038618d3aefff30c1ea217bc9a3b6186bda54ae526db736ef50e6b012bcca74ad8effccf1bf2e261ed5ba302fde975795ebfd33bd0c6421f7ff9de366b37)
(pk 9 31 0x86579be644762af8b480d5b3329be42b25ff3b5d506be7ecad9b90f0dde64469b10e3e0dbf3e629bb10c54c61ee8f4cad3e4762d508ec93197b2dd0f0c15392b6a4424fda61fd9f21ba3f5b6645ef146cd96321a33f694c336316bb4bca5f6565bb49b98640f8b533f91d9cc95388e7460d4223179e9f287a449331c8ca352be4c9ed35b65afc66f61a5ffd88ca7a74e0c91467ca2fd2d93137efa998e5307fe1b06851cb5a908865cef66b7f70c7593774ead9f2c30d334577a54fff29871630e3f5b570873ddd899defb61ab6d343a9c3427b22b978f63db9975d23d656ff3bb154e6635f55bc6567ecc33b320435a943886cc43a708cf4d31780be7e2344dcad7ca1d0bcc86ffe0dccf60faf1539ad72f7a4da6ff17be6bc3dbfd986a3e9743b6a98b6d910c72a5723f867791777fcdf885ee397e321b4d16fa9bb8701f0d29fbcb552017329da62f7c95cbf82e45ded73a39bba77a169bea2bd39ec6434545d63eafede337dbb7c5dd454e8bc46b749934a4f9335b94f3623b514ffc6416458bebcf7020dfffbcae7cb0d5e537e6b19e980bdd8dca79b15d21ae3e1a5b631b44d1372981664eec3807e76b607))
(pk 7 31 0x12af29902b080e9718c8a87a42fd130669218d9a7cd10e3e2fb301823ae91bc303d61197361ff8134f6c1bfa84cc39601394474a51d5fe03b6a4998c8bd5c02ff458e529bb8ae1bb947bc38f752866e1795e9c293303a4d274c474dfd2433b0c19b8ba6f8bd95a8d072ba5476ad))))))
(br 172
(br 158
(br 124
(pk 8 26 0xddc396aa4aef35f262790f2f76edac5af35c7adfc20ddb1f9498cbaac6324f729496c8b5bb249fc51fb644bb4cd3bf48b51f0a8e4a2734cdf24d019572e52e7b774e7b83925a70f20e4774b5cd57d57ef729439b599c6793987ffe05c3b8419b22ae3dcf5f148fba588c61ce60f4b8d42aab33cb35db4b55f29338b8b45dbb26be4f23f01a5ca5aead814ae839b7eb9e76d8a8c0fa77f8d48ec91bd169715333714a1d96976d491685556d7fb)
(br 94
(pk 8 26 0xd204720f6f55b0abfc6e7bcb9ef6a7cddd69b5cc48405310836cbca71894a27b73d2edebfc6aa5567cc38e31fcbd1a817d297778b4f669da9ef14d3373fc7f20dc73abf213d99cd5c8763f4660ca389ef4c6af97d404a273fa634e7f82366cbfa43d7f129348eab9ae6bbf3e6ee863fd5235c27fab64d6195c8b62bf0abca8e8dd572465fb8b55f8b5bd0ae187450794a5d254ed755fd87334e990e5a9765a3e92513da2c98fd7d8d35ccc6efa18ff556038d41e87d92adf50e66b6c9266518384a6cb8f48073eecd07c119cf64af1d29e5cab33fb13c1b4e62355204fbed)
(br 194
(pk 8 36 0xdd24ae2ba2c74a2c242e7808d65b912dbb51cb1118cf75f3dffc4a45a91cce28fb78f68bf26d1ee8cdcc171ead98ee7b6871b799414da1e2bfd0bf64502291a178cfcd822578f46f9010d7d97c1fa604898f9570d4380bedb72c2ad1d27d8c6da0349696b1828b2147d0e7b3f3028574b4d7295ade9341e1334969de0435f69260cd75e7c860e94f39c5b2c9aa0d72b7a5683c2aad86a49af0c2bb06ff9705acb60ce64647466fb09ea50fa5965686b7a0fda36c37106389a68742e7be49bae094ddd1e901ab)
(br 204
(br 54
(pk 6 22 0xb508339b34a8cd83a633c3a679f31c80e49428b269995f2252680beddd1a808e17d337fbba390155908cdf74c0667988c64884cad73f3871ed160215559344afb97)
(pk 9 27 0x4b87201cb42c2d4f00f1e5f145f3149abba334213ccc2cbe79157bd8fcca38b4e1edf40b3c6aa8c9421cca292d4f0101d4e428b25f774cf0cb143e37cdfe633f446ba64b8d02fec048586aa7d391e791f185b2e3c8c5b8f19f75365e545ac72a292f18e4cf43bed5e9dd2e135399b8c71afed2c6a70dd998c0a7cc04468e69c8a9e8b02cb4d148f0d45bd8656d2d1b422be1f9edaf38f839a6a2ee872cf013686a2a1198f8fdc8b3571872d90198be44a5f33caf8a8b22d35fe350129d0bbb71c122c34852fcf36b04d3876d4a715fe998e352731ba2e49710d1b69d71358dd861371ef71f1e0e130c6e8b3db684ff7013b62b9e7354191407d9029419c4f78b21c5f310b05cf329f74c73d3d5b1948ec5a302d82f2a2a5e2cf702dec0b309f141e9769aad8602d7fb22dcf2d7ecd43d969c724fa8b12a2b68d36a280d1646530cc76546371b5163a96748a0f5cc46ed2052d183a46e5169868080c95f22138e48ad4d1ef9e353eb6cbd38346a9c605dab8fda33872685beee7808d44c1d))
(pk 8 25 0x7d638699abf8173326bba42531d21df315e773ea8341d567943a2ccca405c5dc768cdf48fe9278e605a643de4ee8705d163db6aadf5fe528b05cce2d191f33f440b8e667b8cd99dd865f9251817cb491fd5eff68b4deae78facf29f6cb9b423dfc9de8c520cfe6ad8569dc793c6ad324c38cae7b3ca0f2c4967e094a5cc36661c5da8ab11b33101439e5bbc205524a434cd568ad761b685fec496eec6028f8dc2dfb2960b0cccf90388b0b83a42e793d6a9dd2e5ff7)))))
(br 154
(br 110
(pk 8 26 0x17c4a1b9aa4c7b795aafeaca7d2c80b86175fb5c5f4d2b807cbf83c7a90a1d6a4af63285f0b04ebfd35623cce6cdd8666fe555a0ead9ad36bf6bad744f280fa551f17f3c90b32b5f47ad38db5599e32f6b7f3bc3c651bdacc756caf5d0a4c87b434ec4d127e3e0f5ca699b6565e9aecc03f7e7935c8fab21c94681e570f763885aeba028df7eada3ea726af86a1ddd26c0a0b039de8f6189baeb3a9355979598b5dde5e9085368fdaa1cf677e8b10be07fe81)
(br 112
(pk 6 17 0x7957c0f796b99849f70f6baad0c2cf25765b6894c53e3705eb283b81d0c4a5f4f6d75115f33c78f7657dca32b5f21aac6309d3e57964437a81f5d)
(br 94
(pk 8 24 0xf67d43bd8fae342d36da5fb99b7c6cd35ed43fe19acd231f5d0afbf1ab24d1efe4e6024f689ae6be982e025e84efac1b3a97e826df28fecc6652bf3133d713982e6e135eef2bba139ac0fd8341a42be1e57afcaf142d5daed14f3c094d34d6af629669eb4e5f87f420f0d03a4f7964807b1d868ebec03a6b4536be4f5bf8c1d707a6cade909d565735a0ef7e2ff6c6e07dae58c7068798a4a9c1b164d2076ac92d6038125eab2cc0d0f571f60fcbef16aa77d9cf49896da831295cd65227027e812d3373667cd24928a101df5de6b5390ff61a4f7541fbb027cb5d)
(pk 9 33 0x69b2c6207538bf315f02ee8b5d76933cbc62e9cc1e33e9c05826b7bbbd3c6b8cf2efc6a67bba777edde73313ec3c4a21d32d53c676fe5795c9e4d01a7c27317d6edcf69bbc069c2c662bf5c6fd3a6e7b6989cc39fb1bd0d48ddabc17075248357fd29b7d90db4ae644ad2fe9d3efb2c89ed30167531398b5434efb21a7c831f031eb8d7cb4c7b07a253afc8fb39210da94e6796f91e3078cf69cc07373ed0eeeb4d82a749288094f52257f31ac5f6692facb311ba7eba007d24f6ba7df48fb12afedbb398677e04aea193e1e6d3160c09c136c977924ded5dd2fdf6a5e42ba03ea49a251ab0d56ac80bece75e43538dc1ecb7a8cda7e5041cb4d837c7f48e7ae0f0228705bdc8f373054b2ed57c9e5ab119afe67a85f425aad6ac9e2e8174b09a55c277d4da7deeccbc613ed572b5db4c7cd3cd0f0845fc0766f529deecd1eecc096a4a0bfdab98ad5205fd8c6c320d793efa6325e5038367a6bc0a9b4fa0e0f2d58bc9b7ecdb24b5ef7b94b45975d69bd86be598b0cbf9b37af9b53d1f1284f52cb4fae3bef4ccbd117f9603a9d8678d5d3c8d))))
(br 186
(br 194
(pk 9 33 0x3587814633787e265c70bfca71c4a7cceef1d860e45aeeafc66396331817d107f757c8296af76f25c340af9e915dde6f8c356d4a80a1f728ae18dad5a02ef4079f2c7da6f2f6acc22707f6a053d95c6b45878682cbe4df24095ba9c340f922a5e24b8295a5ad644f6607c1cf66f31cae6e77bcd0a968e0ec631b762d2b9214d51eadef1c2d0b0b70ed788405ed2f748f96bab18c6ebe558bd2d1babda52f5b03c3f32f9ad96c3ac82e056168e96f46b3724b08a8c7475d2acd6430723fa709adcd68b8dc9e6c824865ed5ed022527921334e6b9eadb08d1a4fe0e1fe5927dc92496b2bc6c5010223d8b52a5ea0e730ffbd3e718df6b08d72439573d45fa356c9653c26cc079ec632680d72b7acb0d49168dcd6be7a80ab6ab27c5e0834cd0edeab6920147fb546235cadeaad5b495f34c1c6e139b49e66b9e5680b5925ea319de2eba5c61335bc72f8c63af16ac2de56a915f5666b7f58dcf7b948e50c922dfd6a074fc9eee9e5591c67236d5bae8b4f5471d906d951c50a30be95788de38b4aeada7c6e6b55808169e71f86b8e2f1bd4638b10ec20f9257c5153df2e85)
(br 124
(pk 8 24 0x350f936e31af4ee571686e4f989f3a5070f2bbdca72d7da4ed6ecf27d9255e1e7b9696fe57d3b2d72ed8a9648acb6c8d4beaf691ce88be0f1e628dffdee8acb0b73d711f9f31698944ae7902c25bb3dd48d507083970e72e1aa98b02e76df662ad9bc38be6ee5d16539cb641e1cee2974ee52c37fed6f3fd2ecc0f614556cc596fab76793345b9eff4ba1d1751a0efbab)
(br 133
(pk 6 14 0x45d3d7b9eee94a48dcf7b72de2963cb017922a22cde1c8ab18c60369558baaf2097d97a237ff835e92fb8cae56aad3bb3)
(br 206
(pk 8 23 0x1de0b2356edd944c4d25b6414a96fd118e5268f66e34f7ff8cc34055b6942257bc5a6a1bb596a3be9c341d58f1b9e45eefb02c5b16438e3da31ab6b1e03358dc9aff09b36f19b6835c6bd5587b9f80c27ef4a909a55fc6f4e1a1e0b4692e3f11e5bb40ba5fdd63c36878dd0e38cb5f989404461ff95cf4b81d8b03c01df42fa72ca71fa12f4142d778a87d3f05b8d0e151699a0682e911b8550e114596abd58f1189a056dc1745b69996d5c90f656c0fd45aacaf696241268bd0f76c7db8db95aff00cdcb7211fc5448e59a5e4677)
(br 212
(pk 7 29 0x1bb3db2cd51ed958d0e3955b9e8b457a96a8a0e39f4b4f2256b3ab0482dab725c0b9a93d24ef4907db9633b72e87071cf2ed3bf8302d74aefb82d692dc16e3ae814ad45bf31bc547785aba719f9a5ebcda924dd12de7761)
(pk 9 26 0x691687781312d1abe4354e964c2688b648a88d2e1703198e173dc9ab00a973588eb2b5dac8329ccc025e969f62a1aa0d56121b85a375aa49f9eaaf55c5815f75386a4925ef5e498b6f005ee5a663f56d419097a034f96ad692838cfe40316ff5715ea73092253e90b985eab1a2c088d0fe4ac7d747bb6cbb788c9a1e1693e370babd2eff2bb561bab805aeabc3fc7189ac2d5ac63d5c90ba54d3b5ee1fc5869b578e413f4961878c41f5e07ff9be770cc6e7e8b0d9459f999680541be4d6adb6a546aa72169970b6c61725c8d5efffa29c72577ced0821731cc34e394daae45aeadefb2ba35617d95d6e8af53cd31e48deba8f99faf181737ab6d3e344ff18f31e54da099f9c8dbaead472394ae5e33e692663f81516ff7e6199ff8fde41d2516ff56e7710525f47f02bfcdf63005a7db5fca4977d16fdf24cc7287296b3bcbc61f85c2635b157f4ee53ee210cdb4fd16051fdf7f26f0fdb7455b29ca4d56e5bbe60f22d8813b356c0a57ff3712edba46a8b36bda4bedee1fb33bdf4dc7d694a922965ee0b9fbee7721ccf44faefb72d718955748f0f9fd0765dee92c2ab0aac65be896f3b8177e605c3cb73903ebdfead))))))
(br 194
(br 133
(pk 8 24 0x1f510fa6a582571adcd4e9257bbd5a49b947277ef41eab2ac8a6579a0b22e22f1da3a57284fd3bb35b0ebdbd14ff88cd2ae18cdc0b5f66114bfa4bd79a31b0da2de6b6f48a6eab07c58a50f963442e61af8e7a45bcfd65fe1284887962a3fc5f0bbdd3eab0ceaebd860fd2cb118e76e378a82b25ec6b00b4eab28a1ccc5f218df4eef7763a2fa929edcae57cfb4467fe6b2af0f48deff3dae52b5bd3765ed)
(br 119
(pk 7 29 0x6cabc6305b694b4c468b26916ad61b55c40aa79f378ddb5add0c150f56c1515b6b8eac7bfcc635d4dd87ae27b119b99a1f9684d3470e7c160f3789f5edb5609c86f7296d3345a8b3361869eddeab5f15e2d61d4e2360ab2da8ad6057d4ce7d168397c2761c83134466f0298e0f2fab6e30c1b8cb6cde644f695656acbe55b0aaaffc4ff7bdc5af957)
(br 155
(pk 5 12 0x697b80f0e029f26bff0a299687774a24d1ba54f72ed70d)
(br 105
(pk 9 26 0x993df6052f6bd2e7c90c60ff780e8761998696d8fe165ea3ec31a0f5597a8b4e450284a1dcc12efc8c77306aae7ebc329c63f61b2c16eed0a7ce889e1761290ca9646325d560f18ed437f8a37574bd25e1dc9dc2e29d7c140b1953da2eeb7e929c176f4b4376b14e66411aee568b0e7c122d1b97c8c31c2eb32784d5dd26b558fd6e0fff025fe079e6b8df565a5fe5dd5ba2e2dfbfdd41a0e3757066ae57cf96f0733cef5f58f0270d85562d29d0d9782336c8c621a10162b0aacd957919f26e5792acc87bd15a1aa4f929ff00e5a4fb8d832bd3e2be9559fe0a2314abce64314319950ecb218165e3295f18f8611fd8b685228d19501c8556cd07439cc869f0378f972555e31a3e054bd38b54f695389e5a57bfd0cb5838f33f42b7eb8be2782c632f59869a43cd25a9f3062873af6b1e55ff51bc9e35522e2e72e16918e371e73078b55c0f38c53ae388d507279b89f9669ab8b)
(pk 8 28 0x73d30e119b397f66f549bd4e10b37cab61681775c183cf6cb570d67ea760abdf315ecc062c211a844ce5c036e7d9a74d564d07adddffe3070e5dbb38d163f8baf883cc77cdca7cca80d0eae9f602d8e0ab94462d3e5aebca49a77ab40fdeb08974d377f9155e4d6f516c30780caf3184bd7515dd73c264f60bfd42e9051e48bfec16f49a0f2f7086f3ede00426bdc19cc4a82a3e231b85949c64b87ae52b4d3fec2b730a1abfb86ce911b9ec32680d5ecb5bab70e8b4bbbc52ae014229432bd9aae0e27803e9a9d70d)))))
(br 224
(pk 0 0 0x0)
(br 190
(br 124
(pk 7 14 0x34afc7c06fb2487aacc419d22a212d5b427733722849593df6bec7e233155cb8da32e7ae7bbed6ada6455e233ef5c27fa9ae870cf3d6a37608d4274ba924a3e7fb5cf22e0bdb6873c904271bac6329755b3)
(pk 9 29 0x141f7197cdc2a7d75db2095a868e605a61367864870e332a546f5794eefd8cc24b5da11e67b6b05c666f2190279648262a1bc799eaf1a855596b81464f21312ae2da7a8097a8e30b0a816be8f1ea0b61d5c447f1e0589857caab971e46395e48502b8daf2ec2a30abf300497f712949eff6db6a242e0bca67a4868f51b854c9f7b35d1c6d7574aebca8326856c638d249a492f99ea337d309ded4cd0d191cabad755fc0a09b22d717acad46ab6cb0c34cd6967ae2e7867e9849e52eac6154f283283da8b21445d1ac4dd53982dc7de21ce549f6cd1c612aeaea33cdc71da8e3920e59a568cef4d8ade12cd187ada99e79874b9a690a0355ab2623e60466ae16acddd4394cbfb8e360c925f5df634fd1a491e599cc376b7b0c7c305ce775aa5d85a6fb277370f5b9f65ab3028be426eb756c46032be2aac2731699f2b8988d0a9b223921197fe9f460fbd14066b2d65ce65c7138f8f7b33bc60c4ec713be9ac8f733efd122b69b834270f71835e956d596657b1c463199e6160c0a695aaf8c1e89df14e0f4d2efb459d73f))
(br 124
(pk 8 27 0x1dec49538bdc3f4824d346139a5cdbb01a7ca463ab9b6c66dfa6b36968c557ae1496fb2559f96f6ac341f6b9e4267b76f73d4fe60b390e5e4dbf67dbdca51f5bc3852de8fa8c0b0f6ec78cf51fac6513cbe8e641877c98e92ab8b22cdde902bbdf6d7151efb5f6ab0acb8da5aebd3a2d4666b7692f71f8111518e430e35fdc502d6a0547cae719cd0e093d5cf6eca5241bf69c8c995ee3f4bbeb3)
(br 94
(pk 8 22 0x2d31697dd2ef1595f0eb5fcd3bb23e729f44e675232541ea0cc72f49aadbc7ab3580c64708917d60c922a57f9f0c273daf1ebf9223198e247113e995f7ae3776a0933ac74c75724b6b083c270fe9657518cd7a53e57051992bb40a577b80a4854da1e4f19b99b7aa18247ed5f1a8a2ba4c58bfa269fb9dc8203defa51f7d2b2c2c4d931f95066b34a3fde318b3eaf9a5f4c516f97d904c8a71ffcc0922ebfcb82d8fcf92e3598a7ed5833dd2456ba04d5d1d622414ee19d7bffcd251d07904469ddbd27c43bdec769dee66d638bfa2ad9ded60327711e114eafaee3)
(pk 9 35 0x36d39942eda97c87d317c6ad3470c646b9ac2e9688e7cbe77b12b9affe631c43aed1c360d9e2bac54e5a7335b722f345f6ba9778a73a8bf83cef252444aafa3bee5771105a1373d755e3399994bfcd3b8bfa54be3259d7644acfce94951853969451d6cbe50eea3d241657f48e92cb5c2c12b1e0b63a67f4d6f75cac1f4951b2b20be5419742dde8acbbc5d2d12a83497c89c174b546c2f94aa835655c0f7d0303acf9a57a3117c65e3acab42d474bd4b2c29f4aa8cad01907447bc3a4a5c34542933756b2d90a83d16fa56589fdbca70916566643be151f781331d0e425264ef570c9df2e6314768ae1ed92b3464bfbe93bc56cbb483c26579f0b4da634b9ec2743b3cd20f5eb7ade31030ae69328cfe5bd0cc1dbccf15e7ca70b2b2d637ff98ae31f7eb9a60a237184b216b1b4df660c96f77492f661d4f004c3bef2e52d3492429e6d47be911a7e8c526a7d09bb64f6898efb49870fcc53cb36a67b7bb7b405e0ac6a155fc638b2d4f297ff30f2f6874b92cd8c630992e6a01c6a31c5bedea53ce3b0e3eb7)))))))))
(br 165
(br 169
(pk 7 27 0x1f273c23d15797e6cdf6669535bb2d2e7344a1581ba5cf11df8a6c69c2a53ce8734134e1a43af35f545fb137f61c6a7d8bcc9af7713a67fcc20d321e26da2159347b2ea55f612b597ffea63d1944657a77e85e65770a89b7d9ef4878119add7ea77dad82a9d3143bfd5b7d21c9)
(br 194
(pk 6 29 0x3440eb95bd3995aad8bc861b61a741b6b3141d4c7fe94eb0dec1e69fb14f4c7f81e5d151632a1f5ce32f4062d)
(br 154
(pk 7 27 0xf6d2a777a4c128bb4afffa5c7acce6a73586cad146b64d879359683beeb94eff7d1aca7fb966f4d83cbcff7c9b836b20bbfe864d8560eb0e69fb3169a493a4e9fec756d1dd76880e3905c9ea7010798ab24d3225)
(br 119
(pk 6 20 0x35b37187359d8fe9779d22daab2231e86210bd4b451d4ed6cff293345a83aee67b6c9a5e8efd92f4b6c653a3419918f4253f43467631fc8c4a41ebc2171b13fe1c6e0f)
(br 123
(pk 3 4 0x21c65776101)
(br 175
(pk 9 30 0x3054e2d1aa4d75459b02e97d4d66f5aa542f58d63df8de3bea2d2b4d61accd385a657919a69b118d863cd9fc8e398237fd16169169b2f47135a9d1737d82b765acac2d325ffd148b1a1b31c2ee7aeac495a43a2f2bbe2de9ac2b1c5171697ac24d9778322ca885a659d30dff418f64d97ca811fe5ee7a5c5b5b26cc4a2ff1c516f905999acad02b09bd5b454334989a7fe6f7c90d5b0494ad6ee1694f2e6914be66b21663046ebbe45cacc466bb1ffc871d823f9d1947cbd9a8424b810ac97665f3c89f9ac61b9b6cb08bc141a9e30b656a2f661582cc4369d16c99651f308db84b8dacaedeb8b42b608fd4ef96133430bcc718f1c70fe748e38dd303f4b94815c7c9b34ee2d214e8099eb70d86a9c866fc51eccd26b1b0c5f3f1f99fe2c0da0d26057d493b53fe28f693d319d390d6e4dcba2c32a88d53bde2914ff8d3b53d8152ecc3f4334e9cff0e7febe34d3219adf2132895d1753bbd84d4c315177771863831dbddfae292f7197d5e39bf237da6757521c9d71812759e27e1ff8ffd74318e5a8e99)
(pk 7 30 0x12bd9a5c1717a7758f33c0baecb45b4c070d4b2d15741effaf8b4df1aa9c5f20e872101ce699ed128ca86836c790cff4ee6bb7ccf3fc690c174748c872d321962390641e466283be51d3795c08046c1695c36ff31c30d0111ddc04d4fae8ea595640a5f4b95dbcf23f37c7248854461b4e83d6e8b0d310121cde9)))))))
(br 190
(pk 8 33 0xf604fd8698945824b9e9993d6e045e436988d149dda43d1a4d25ae4e92e1ce771d98f6acc9ee3ccf13dad63059874f508c2cfc6f1300829043f57317186eee1f8020acecfc731e84e69d36e08a53a9eafbb8d189ea970da187bb53749819899ccc16b011b66f99ee36b8cf019dc735235a1304dd5e1bbbc505ac56f5940753cd636d752f95d5e231bc6d6333dc78c73f1bc68052a8f97d0441692fa1c1266b53bbbe98d27f6e01a3f6677c54b96ae64b898ccdccf0fc16be02e31addd261fdf2850f5bfa09cf81e66965f405845e31c1ed7237d44aa32090cc87e0f5dd46fa574fa4c2ada09eb866dc68d5937ea27fea863fab25591a49cca5de3738f0c07)
(br 112
(pk 8 29 0xd25f6d358eccc8c3e85872cc07c2c0b1a02eee91a42d27f223d6dcd3ee4fbd8de07754bc2f5f0693ede02e319f3ceae18065ca7027a42dd53dbba92ada5d86675607340f9ee71774cfd25edea4b9e9701cf702ef34e199e1d06f8997ed2ac47f65a07be98a74cdcf8380ca75e53b495ac834308c2f2f9ac6305da26f16b68dc910aa774a215f252ad83d4394f495ac37cbbfbaa3b6d211fdcffa054f90de69cd2a0f01ce3d7)
(br 173
(br 169
(pk 8 28 0x4efd7de949d7bea8b659166a693d8ec117d80d39b388999b67d418949a4390ddd3d8d5f625748f73ecb30fea970450fb516c33509b0e85663aca5b6c15ba9c3515164cb515060453e967361630c7027ff431d3cd9372660c86678029557b0f48d869fb0e6a1076cf8949bc192a538099fd775966501a43ed9d31ebd3e252693f1d78e7a25769262fa701bf1f49d37c0934635f30e9743fb70e50c9e255ff3ca747d4198e1ad729c01af3f2f79acb07fb51f32260cdfa2c334c2e4da78f445659ecbdb58641499748fa18632f53ad737df8035ebe57f3c37847342ff3724616b6d5b8e563abf1b7220ba590831ab2b5645fc76f8a6d1d23bf5ae1b23348da34c5b914b2fa809ee9db24d4599a5d26ee330063a669446bf44afb774fac9194027b5b)
(br 175
(pk 9 25 0x2f0535b66f346aef3d8bac34e95b3b6c8c78713a5ec30201f730d6d85b8dcd69f49949781f79af885ef68777d5ef1d19f5403cf0df4e3b41af34ed1ed8217e9b8c2c6a456cade952698eb9e111467cd315f502220cda7134b14ed382e58e1c7b3532c6dee068fc256afab2c6b869c739e5d208249eb70ad41c3b08f6cc1af991d514f8cc6f510dac7ee04c52cab76921dc1bd856f70697f459512e128ed6ce0e9c090e8b1c416da92666f29e2a18e0dec377a97ac20889707628f98d0dd98da7bbdb7c16fcd25263de08f5b72792e2b72edec43733099269ec61cd1a8a289ec083764a40287ada4cd9da6d9d2dca3de7d64834f6877d4071d41ab7d721c8733011a93d2289a9f91416874300add268af75ab690ca46e36e39b06604ba354aa749e052babd854e698d8ff77)
(pk 8 29 0x1aa71ec8b21998ce9dbddae78cfbc62ef4a9360a52fb336991bbda76bba389049a9d1d937ee627c77a43a3296d8c60d91b4cd6e30839f56c971d8d6971ac769d410d3341161f78bcbefa8250e040d71ddc7195ec134ed754f6cbc314f3e8701339b0f7ed5b2bc6336070df9f0a978c31a3653a1b4f09de47504949c623ae100fb402d643db9de728bc7ba7245bd1f7362a65e9aee6a29d96f2b8f1a9040a8a21c593c9b4590c266b18dc6438d95fcf1c72e0ddb836a7230a873a6185bddeb7a70afdcf8225f930de2366b71c73687923357)))
(br 137
(pk 0 0 0x0)
(br 185
(pk 0 0 0x0)
(br 127
(pk 8 37 0x9dc335afc5e0b3cbcf2fc3c3b0ea516081e97cb3224f25c9daee88ceb265afcbaa7699f46a9aef563f9c64740ac5f5337ce84e6cc7359f3330bb7e4b928a2669a23f37867d879f49a767d334eb0d59c231aeef9d20577bdc3cd35a5472ddc5d19d8c97f70bb1445bbb1c8b1b0bb96b75a9b25e47e6d87f48c30b2cceee972302be5ee6786d5b688fed26f5aadc9d2f299357eac83c4a650ed4e7d4ed58c63fb8f09bbc9abf29ab20f3d076d1532db268baadaee235ba2b4c6526fea2c1eef623908eafabc7a0f33cd66f61ab266318ed7711e93ed066962f9012e7cd8f4469a61bf451fce302bbdee821532d373e57)
(br 87
(pk 2 2 0xf61b45)
(br 202
(pk 7 32 0x7dda9d6198ebc4df2f9d83a9271d4ce6c9d097c45ecb268691f7b7d89ae68542199bec34f68773cdb8487fb36152753e5fa4024ecf646e79882ec28b43df87ee79e46c62a64eb3577ab38ca42657)
(br 198
(pk 8 36 0x6ec7e0261edfd93f3c9bda33607994232e9a68f6b76d31e64c937a89f35a4f6a8d987f864fdb93e35630d6662642124ab9a4d9983cb970cf2864fa765c95fa8d3ae43fb4e4f88f089366faf1cdf4f8c6154ea3eeea2c1e1b5b3684e1c27edd866d6392533ec089a59909920dbc669a2333c7efb5bbea3328c5105ed12adccf4fe91217ecdbf51ecbb6a4fac6c3244a61e0988c6d39470e5388ca6a3734336b2fa1f4d16927db34bc07805e9119c409efe6c80f91eb1895e50ee5a93c679fa1dc1158dec0f8bed4b8569d46ddbeaadb4ddd45a1cd40da751856bf7d9a64d5b6091e3290c2a9d29e5c1ed31a94d1687e79af77ab29)
(br 207
(pk 6 28 0x359992baeaca756319e917f9e2b67da662cb4b86d38a79bfb563f893371f1c6261b3241e3951a38ef282585268b65a5e6cd4651e93636ef2b814a62f)
(pk 9 33 0x35829f3e6b890b9eb5457757e09cb9acf3364da19f776328f5a6a33ea11a12fcbd82b1db8b5bf5f794f20b03d37a24fd64b511e3aed0861368cd82771378139b4b223088f56333f49cd0431fb5ade6ccf118489f0bd3626f2ed58dedcf087362fe7dcf3593749e5d11e863231ae48bacc6389309a3f36e78f74b0ce6a770b4c6909825cf9b1e8d027a4c479e43617d4d62f49fa1f9a5b416936a4d07a9936b7022a67e6c3795f5cb0245e6b3cb08549bd717e02f713f219b36fb46f8985447a495fa937d628c434da90cd66ccfbcd49da6d21908fe2e21fd42a7d527ecb5498bcd2becc0985a4b0df55bbdcd81634499b734b5fa6953ae97e4339ad34526b9e429266fa5fe9328da420f9b3329cbd38d69549b9edd8d8d31bfe68ba9745998df955ca538e233b1ab45236d2b2b8c4dc31fcfab78be2609e89843d7f7718603e3649b388f4cf17e91f887cd37be2fa8463544a47cd97ef2c2092f9ded0a8022399b04daed7b1ee8d9611fd26e5dcf5dcfaa649d32bbeca69ce3350265a8c46feddcf194bf23a733cde1f9e887bf932dfe87e849b1b495deac0b718fe534f0e505))))))))))))))
(br 139
(br 172
(br 96
(br 230
(br 152
(pk 7 16 0xdaeb0f01049edfeada6c96fa625f9bfd3f33d9ea29d91b809b62dbd3fd991f77aa86f3e36c97da1da40beb04dfb7892c493d69f6f5460945999ef4c56abe5487291890c904a5df55fbac4a33cf816526e667f98ed3f)
(pk 9 27 0x378ab0e0fe4a119e8e02533da5c26bb9ba2c87f8734d4d6fec3374161fc0fb777c97d2a887536269bd97e92394dec307989edf667a787f31c090ea4373ec3d1f3757e51972fcc6ac921cc3b3aefbb02d0c5567314d822871cbaa4ea9f923119d8e731ab496e730f28aad3e9669050aa97de2761d3e4eb2a21b0bb68faf13984d7701f7549d49eefb7bf5dd16e16fb12a903d2b46fa9ec076402d099d46d91ca1d6febbeece64f3650f2c533674cf9a4a54ad3dbfd3eac8f746efaadf598e600878067443f44bd2bf39cb8dc7cb4a9b314e542a315534d19461ba9a2e62fb01779ef4c867d27beccf0ae59475612379775b95425246ea999e71e8643822479babb9e4656df196f8cf9bea473da5cd47585a12dd2e66efaae38fb46ea1ca47f32bc2c87797fa79ed2ebb89755329f5656046566a7e149fb38aa97ab3693c7113ca59746929b7d1fb33ea8c117a879da3512a6ddb3d47ef74716ff4625292fc24ceaf5dd2e7a89d72dcc2fed438b))
(br 48
(pk 9 27 0x43954bfeb6bbe9881e8742ab248a9f5ec8b47092fcd09c6ed8fd9b9e7d492fe8f4cdb7f165f21f647338d55ee37916f53528c3c79fb3ec71cd360c8b5f9831c89fcc1d3be84f7027d2fd9f3ca34717f1660d875cf079e321dee7d66fb3f1166afaf761d21e8d56427ab3c38d1642efedd7ff1bbd304536626ed258685f6ef376cc7205bd8876a98e64f36df9b548726aab36aa9b5081d01d7e67b1cffc428745dae527e28e1caa42439f9bd85aeef2be989fcf0ae85467ced34deaff22e7e7b0db1fc590ee66bd5b312cd74225471c0649daa61a94c080e8d43f8b00bcb9e152789f0ef76d47af22ccf6ec9e458fdcdf7965197e7b14e1f4cddb995466e335ffc53fb293e42e2f8a90e04f73fe8e2c01bfcb15f0f247913d87229fb47fc395aeeb9e3290b2dbd23e2a7b0167b746ecdd658fdcc6aab33c35330b1c5feb7f43198a6fd82328db1a9ea21efc72e637bd8dec4733f248a9b6acab7de79249e7305c6ad9559ec2a0f1ca136a19f4f773cb24a1d9f77)
(br 76
(pk 8 23 0x39e37998db194fcddf1a94c90165592388beed82d36bbfd9fee6efb9e49430e7d872854cdd1be5c66935609cc546f64a8a80b1911341dd6fe9dd5fdbb73cfcc657db7bb60ba79465145c2acf19a0ee8e39ba67b779661085bb2969656a661fa8e3af7f887dc8bbe6049aa7e5c0b251f52177c06af531fbdca287cb55817d1ba7c0662512755180ea986b2536071dcf1c882c66ad1916bdbfbba6e8dfbb016a69e51a48e45fecf87d3)
(br 34
(br 166
(pk 6 15 0xde85405469fbf5e24b1eda6a603b8bf02be04ed47c277877bbea6d25162eabfabc0774bff8153d7026fc2a675d333aeca8d3ecad24bf4fb8cbe6d67803bc5ab4b743)
(pk 9 27 0x1f48b3379ff19538e5b60b8fc675e434f99c4f0f3fdea7313f2cf702d30d4cc5f9202dad32781d3d4fa62ef6ba4b8c2ea77b7f0cbdf27702e4b3c3fcb368d702de0f0abbe67cb8ef922b738d2e13706234961b2c0ed7ab5bb05c61a13ec24aad7559afb5966f4094638f695c4f7be3608fcf53daada63db9a5d98ae077e2aefce319818dc973e02dbcf52bf9fc58f2b739a18723bfb3242aab2ba5c737b00c96514eeab0233d829de2cda97090b87ecaede45a192edb961c7b59996674625bddf68b3ecddb556a321806dd0eb380ee0ba3dafbed6e7e4fb0986ada77e8b34c08be2eff8cdb5f6f7014fb796ecb439b1540f439449a0302cadc7a49cd0770030e731ca8c851f333daf8db5bfeec2fc3bb608954c7642b59a79b67c0bd353087af334b95db5f4fcf63c61b76fe0b3eca5165f4bb0e8f19aa3916082d46fbfed306d9c75e5f9dc87ef87e0e83f5f3f98dcc8adfc2e4f15f25fe97b701d0b9735472d941dc722676ec35fb6d71eb7f4eec13eb6db80e828654f25ce31fe2c67464369b79b4b8cba71dc1a499b2d164327b8f25edc1702ab4af0e41e39176d82151a9edeea36d3bdc63c6cb4580afb4c86ef95b362bd5a8fa9e75))
(pk 9 24 0xda9724478b29059f9172e249fe98e671838e38ddb07424416153f4bdb8f235643f3c1c90fb325aef723b6a5d09bb03a3c8c5d19aa34c1d39f169e7b87ea37d8bcb0fd0e5107be9f508c739a9f3126abcaa08aaf4df604e3c6afa809250896738b944391a31c68e7d79e109c88ca9e23a1f4cd96bb76d53ea976dcb5dd9e39e3c6075165d579110995c789fb4be3db8d2e3f7c50e1f9c724fffacc316ba5e1c8e392e843ce7a79a68e7b291484493b4fb6579669d18d3d76619ecf7d4c3932f64e67977c92cdbb23a2d0c47398aacc84e30580becf6972bd775b83a11d26fc913581584cc78d874d57d1a82dffa60e44bb8e442c72af3541d87189b21ea6de73c8467b20b946c5ee791c486e3ce6cb0786b56336d7b1ed9e152388fa645b7667a78a5b596ef80cc4cf1fa981e088e5a6ddb64da84e7247b7d6581c1)))))
(br 85
(pk 9 34 0xa639a59f91e6f05949edb443a79bab8bbcf61fb8ca495cf04b2427378093f0466ae1fa17d76abd165b2353e6719ea9b39a69b34044ae79f6a402a2ea8a6f669a1354de0b60bc9b44b5669f740b24a127bec8f12bba872930409bdcf4590a8d00f55a7c68a62efa8e225197695485bb3d4e6023569db867290a94ccf754163524ce8ca31ab76736984d1c477dadc6667ed4321caa0973d82735dd51bbc2a7b2b91d6fee09d53497f6ddb9e0965642ab33b04cf5dc52347e432788ea3db486aeb751836cc26eb8e73e622afda75361503c4e51fd56eabd927c86556d0da8fdcda279614971cde153169a39e4cac13da8cf7092bd46cc9f354389724734925558680507aba352099caef712a7403bf7be2871ce7d3619ee638f06bd95a8ccb3f867c78aaceaf6ba6de49f0df6c4fbb855cb0b1e57c9fab13d8ed8b)
(br 74
(br 105
(pk 7 25 0x7b00bc7a790e161b61988f2aaab19411218710942c43f7194ceed9f5a355989ec9f8316426a9562ab5c21c5c593d94d3e16022f28e0740b6a9ddb7f22c4198265618e31cddd797ba79901724fca222ddd32343f5c4128f108f6e6b7f2a8418ca67558e6f276f0c8be3c431b288fc365dd64d7c86c5a8cf69d3839f33a2c82cc5bd55b04aaeda2eee9447e432119cb)
(pk 9 34 0x490b4d1627b4c39d74676d9c332492dd5dc3dd199601b98e6a304e07958e6d5339ba275930e0cb9b2d0aee21e2c6c438cb9cb812a321470e6969f23b7a426a3ea4d8725822e7bb66a8d4cec1047e9b9a790a5d463a28e2da632356750ca96de9cd3ad08e7246fd500d58251b92c16d9659443dc2daec312994bb2d0b9a186843321928d1d2e43fbb4a2e12a18fc12eeb5c7b423060436e67ba8917e53cd098d0ca5d4c3187458e333243729b4bfdde7b045164779471c95586e98972894dfed35183686e61ad5146328ed72994632341a046a35596650cd58fca20de2c374c3324a343eae88cb42ab299baeda8ccd33bea08b9e38ec95c9e7977f354fa26471a254b865cc1bdd0c8247e65218734712c58a26a45947dc0d6ed4456fe4f68aee36d0bbf9cd1f88d713351673921f5354951f4c39c909e7eeb28dc67d44b9589e6eddb9e477774c09a7e584a6a553e8128c69250917ee97004ca42257fbdca6734c8e602cf0ec7))
(br 63
(br 217
(pk 9 29 0x1a54f0c16aebdc82f8a74de231b8dff5fe7daa857bdd6053e95556eb359346f959f5af419feae13be63fbc9a576955cd8e245871fa4d49369cc87ac1bab27fec8b320ff6a6dfe470d7193fde4faa93e2b5e7d0ca4b992764088d3ecdaac79a31e42a9f1baad46d723e9db8ef42097d1b89cff3ac341b759076d78d6aa42dd8249dfa9b09c6ed7872dd969273118853c12792fc695ede5bfd996113ebb63704bec110d412dce72e04823160d470a8f2bf3222dc637619aa38b2d17289ccaa45a791eb721da21f72bc55bf29a6e8cda154f955d6d7433f925a4d65795ff48704f98f194096b00fafa8c873747cdb84873a1cbf26cf795d7e3ac68ca5d6e3719b0e43849448e11fa4cf690f5cd7ab35d341a09231ed9fb025d65f2db75536ef7d3593447fa8be09422728c545f89db4d9758d61cd9ba904d7fa6b7795cb6c2ae643fb8de7912f3a35f68735fbfb48be6a718346c121ac58a39d61619bcd69b695fa684e25cdeac87f7490a9c41991ceaab1c7318671ed399b62cbbdf3160d1306a3c1bcf0fc34126f7ca110b2f65ee6d3cfda8ccb43068a90e45a7c90687fb65c66935777)
(br 250
(pk 9 29 0x318d5db57a2db4f221091e51cddcee0aaefc795ede02e2c651b32d445f6a947a65fbea8c87cf2fcbfbbabddb4f3683a0d42e2ea3e5f23b7e1b57dbdc4d527b9e644f50581585f40436666d1a8b2395af7190c9ee71a1b64353603ba6197a8247ac58cc6ebc9203a64868b05d182a925b83a02b886598658b01d1acebb9b2a37ba2f2f045fe597e64f2a69725c9d1b9eb96256d14dcceeeeca23baf7977d8d8841d0cd8c1b58dc621fba60b2c6e98de1b4f18eb1ddd1e36d78dcc455558baf892cbefa33de8dc2ad06eb3f867ecaf9b9d3cd1bb7a9b672fc4e7d31189ba6c5f67619f7ac60f9b89dacc3bb84f5bb4e74d36241619f66ce692326738cd37e69152a84e25f49eaeb2186c82675deac6f5599bc73763d74cb330a98aac349a9f38c6aeda1cf2da01513ea8edc47e0b64d714d7ddb706e3d967910a3cd7b8e0ddd9b20e9bb7a97ee306fd990646a5df52a9cc73870490e6561009a83768a28f299df0a86ccd04fba8d711cfec9766de289cddf5c40eb6b05bb29c91f5d914598e7b50c0de5adcf3a606f6c5bf3)
(br 206
(pk 9 31 0x1dfc8fbb877d06cb999bb7c882bb264dda3b6b54dd9b61cdf9f06059e33eaf73309e08dddbbec164a7d071cddbca8525cfcee2e786d7e72e8f76d960681ddb163686feeeea6d4692473cae2a16fc6fdd8dea2ed81d7910c611b3a088f191ab6ea14b7dda6c0beaa2ddb6590417afe45b5cc5de357d1bedf4c5bae51fefc6dae28b2b49123dcf65bb63ce9cee211a92493bb12bbddbb7775960919f3c2a8b1f50895ae352e439cc37085070fa6af6886badc647137418130b2d37d524fd807dcff43bbcc5560977516ed822cb4b91ccdf6e781405340dcc64c3aa8161bb4f7008d20b444a4d4584e5555bba477d8719205ed7913f1bda5ee557cb5cc46e9dc0ae791efbdf35c2747c259d3ede24bfd8c5ae9aef8dddd17e7f243f66da3833f477b92e02f25510b2b28b2ccdb2ee91c04ca99826aa5dbb3ca8576cebb73498e9bf902c66744d5535bbc429745b136fb9b7e9b39621153b6cb47433ad6e33fa5b9cf68efdb1626b8df67d021534d54639a916ef6994df655213cadcdc7d38ddb6edb58e02eeb0c8e69cb12bac436e65cba2c68cc4e6dab1b)
(pk 9 26 0x9d6f443ae4d638eb1a424b6f50e9afe691d439a9bdd467591a48156d984658710a19f901546ce12f78a6046a0dbfcceaa7f9880bafdf108a9df3649617782e551a86ca66ea8dd54dcf816fb0d98e9bab18e57ffa3ac4487c2bc4047f0289d63d067320a3eeaae3a6cbc412d66201ef77fe89a2728ca647a6cd514d1c42cc267919cbbdcc3f645c911f04936e3794c9e4b45bfce3326e0977e699b35907bc2a6b2199b6beb7a56cf88c1f9adb49e4d5fb1c242e057766efac85b5f6f126c4eaf0fd5eaa2bba53a9fab26d3a02c46f4eab835a6975e255ff0130e4dc9054cbdd2e6642da6ede6eb7a2ea74164f05d84d34b1fa6d772dfe97e0a699bbec1b2e7d0201f71e5db5b9ea62575fcde57d1ba5cc9de86e327c6ea658d7fdf32c47c39449a33109bb05dea608adc09fb7b8239702433ad1cefbbce375adc9aed8c6235f8946885171a955c7b049e1a66cbda6d34d990de4c3563775))))
(br 52
(br 217
(pk 9 25 0x65ec842cc2fff53f366a9e4655191ca4aa51a193c351f90dcf0d65fd88724fb49218687e8fda18751e27a95f9f89e27a92b8d9c1f94fbc78ccd409296d5532db3cf1490cb8353f4b8854bd4156fcbf9746b19e4411b9b37e9b5795e1e2109c6ed75f10bca987e8616d717f6934f5a7c82375319fd037a6fb4f5f86bfe29bb95cd9a31ede48eda6d92518a92e86e61a887095c496ef45cfcfb2e1fa885556570d0fce671ed2380b4fcb32e8c090da2e517d411459195f5b2155587e35466a82de4da9743ed97e2639824aa6ee1ca4799dcbfe79cf3f33caee35194bfb1a780ba783a6d369bad34f4395406e786a6c6c368446c1b6687fa73d0cfacb4386b44aa7e291fc98b124aeadfda3a53fb2d76ed361ff94ae97087243536daf2ed9f42e0a76a6c690df63658c86dd15f24f6d29b7065723df88486062921d19a6bf218252e1555a8caeda652fd36872113b7)
(br 239
(pk 9 26 0x46ae7fd778949e85dd26adcf2308152d1238d8141cf4c6e033d9341785961ab30cf2f6466a56e1a86acc049a674bc39f843e99a737f41d07375fd6c81d4ee4769b9e25774a20563c590e3660363006cd95c59bb3c8fd71ccdb28b07a195e7b4f8d16ee65b8583c437977c670b8aedbdc75581edd9ba47e98a2e321d99b6d631a43c5bab240b86e1a4b3d91ccdcf4b824fc368b2436bb2fec8b13ef2e7a1adcd53d8681d0591e4f69d1985d613bea7c6e621a25210ff4c1bcf3d8c204fb9d2a8953e3777cf2169201916588dd3f3665b327c0613bea6c6a251ba4bbee6292891e253c9ecfb0e354f1346eefd1a9846399b284128b805492cf2338b0ca9751116a56e87f4fb671464806f8bbe4b18d1f565f2ad99c2af6212af7934435605c86b7a313edd0192d2efb4dbbea71d)
(br 206
(pk 9 29 0x6b6a3ad123894fcaa7319076e0f07e17b21a47a85756481ada73faa3cb1a2379e3506b69c6dd8caa34939b328d7179034fe5cb721b76ed9c6e79efec926c94895feddb9e4733436a88651e5f7c1a0452ee84373e79edf4733f6ed24062c1a9232b9e02353326f76eaa8d2e21df8f716ef83a8bbedde557d5563731275754cc172412491a6dbe7a2c9b7b2ff76eea2c90e6a470cb961e47ae8ddbd315fa6023523beccbda7e61f8d34e49a7bb08d7e1702c1d3e94cb9b34679c25586a970adb311f0697cb10d488f02791480d5edec58c707a2dbb3cb9ed31bf4d3d17d8fabcb2ddd45d2e106de89556c3311a90ed14b54c2aa6ed96ab044717db4cd55c5b279b71b08f08f1b9b7d923964150a7de98e2f2b45cf6ec3f26d09ae9a3911957e6eb9fb2263c78c4eb5cfdbb7d3bb2e04d207d42b9e25a089a917947b38bbe167d9a8dd247b65b310b54fb5535da5364b2449a17fef8dddb51a499b9837689d97330d869ed42a7720a4abc6aabae7bcaa148336f225afda4271ba4bba52ef77cd56d2553)
(pk 8 22 0x4a05c4bde73299483c21970202f2e2526aac5d4e98ff61b8e33fefca20fc2154fc386e0607b1108d0fc8f3c9cc84d5da3ac6afcae7321b725d0c1b5905edcb74f129baef3584caca91b85df29b2cc4253bb1cd6ef25bed0fdc724eb3ee49ed16435577707fc1823e0c6c1bff313bcd663b4ad82e1e20c906ebc669749bb92eb7494325d4fe8173acaada537e0f23ca67199b6486bbd181b9729f7db4dd20a6febbe29571062c8167229dc867abb6bf73caa4f83d5d77c8f1ba986f6e5dd5d36e128b45df4db9fe51b21507aada2b7bf7968c9e6d13cb))))
(br 41
(br 217
(br 102
(pk 8 25 0x3cb76fa9edcf5f83d0e3f1a5684e5c41ae392258244647353e81925b4a482b1a1887964927be994197ac2acb7b9553e036bec8d992473066eb5d7e57d317e167dd9439f99ec34651086a93207d585265a6cb0da33adf53e9d03cfca455bf10da485716c8d9a612191397f1f32eac2b5e51834223282a86d3558cf6ce0cc7049ac2a472bbdc9ecb05922078fcec7b5566ea6c6513)
(pk 9 27 0x6da52f9217d4fc00742b33f217b3787b6663b6afd865c42a68b86a8e3c878f6ae2893eeb6bed1a6d06a9e5865f732b3af0ac6d93672cf6474f93ecc1bd70d1c5b7ec619bb9e51049bc468b2baa8e7bea42bf4fb5dcd84aaf907b8f33239efb4528b3f3df2d636ca18e31c7fe669cd1724922a21ab35c4783f1a1fc3a11ba99c633352fc3573217786bc807dbd562138e490fdb1455516136846ab91f4c2127dc7a6434daae8c6cb2c6cf2333f754a432c595c05c5ed0fc3fff1a1f8f3b7ec8b0fdc724023f62c67d6c265fd908cc691724a215bb996da42872fc5553d30d7ed25ba29b0bbc26c335afc35667b6d6595ca4663465edfb34e4d78376deb7d4f9edf5239aa4293eeab17fa6cb37586e3da20bbcaddbb6b1aee04a99ab469e3cabce31a2cb1941e7320bc8816fccf77e2bc2ec60747b7a9cfab1ea8e3c8ab8f2bfb605f947b2ff8f3aaf2859c65fc58caab0abb72e023633d5f6daae8f57371e4b4b9e5077fc21794591c2ae794a199))
(br 204
(pk 9 32 0x105de47b7474c7aeb4dee66a59615c6fcaffb068499a48d251ab95586fcafde904c5f5c63cb2268abd5a0d726de6c557d825cf336eca50c93e502987fc351b29aee0e6fb614ddf936161a3c6f298be816a6675ddefbb0e3328f0cd0a92490f2216aebca4d58f38ccbfd3603ba647aee791bb32a6ab33b54076e25b8d8736a98954360f51b76fb0494bbea15cf430cb35f1cc7a8d40817ee3551cce61b7a847351558d523ca6cc4234ddbdd0c1a3335e79ee433cdb8ae90cf7296adf8e567573de51df5f537f9c67dabd1e6732010d288c666790086835f541a955af9e59f23c797adc40205991a99e1d2eef2bfc86074a61be3caf7d5f8641d5586ca66629fd8f74333b88e68f2bde4cb2e04e5caf2fdc603e417f99c6577d6303a4771e64fa12d70d83985cba18f324cf680464d3dd99b0c0eb9e478b12c8cb46fd84bf071c722074afe783424823ca99a6576d1b39fbb7940a5bff84d774f)
(br 206
(pk 9 33 0xef0591c35714bb2ca5f67e77da634c851e7b73210326b2b32f642732eba044b410fce6b8f947b388d477c82879e1fd0a43928051ccb66a60caf2837644aa66ef8309bc8872154c2652ea99b9e473d83a3ecb9cfdcbfa31cf6a48a65221f720bca32a8db2e7a4a85009f8e6cc8edaf221d96efbac6eddfdbe997a66755a5dcf3351b6f6c33faf76d518e797160a6172e669205e9aad16aa00bec556601f71083a6755cbb6b54d3249a7f5b4639549ada9d1bafc2c8bf73f22dad2e6ab8c24ec855c1b682ddb3f7b8e6d5013da8c93a61fc39f99f7bb658365edcb94017e61a60d566c91897ae410b0a91def91c53cf0c75e0c2da28b50af202c3d5ed93c9ad3a02cb34f7dae47530c76ab6bec8f0740bff321cfdc4a046492ff55596e7e7b84854dafa89508668536e5bb61aaf28e7bc588fbb3373c8b52863bc0be8e6d531c7173c6a65ec8cd44cb1fe6a9ee1c16ef1aa3f4c53470c669fd1a6b99a5c6227758e21a37559c655fb11c94439ecef35d305bc92e8618e5806150b73cf237f710bdc6afb5c55665a1db805fd5287331aaac8e1a25699562c4325e2ccd428f27e4205e5ed1b)
(pk 9 27 0x2fdcf976d3c8a50e7e4789466846c3c8db8c71d8c2bbe8db6db984edb32995a577bb2d3c1b9546c84aefaff0b198d237d6f9bb89b3765b1558f7bf21794a65f8d9f5c6ab0221d192e2a5f9def35bd2081420c855b5ddc61534fd01298d2fcbf870de8cc5f4a3ef3acaaaf3228b9986a9b2f4cb7779de2724bf1a97eab92f7298097eabb219ed558e3b719bdca2a34f154941fafc2e3466f61ba3557e68360bcb06c71dfe9876d9ed4936a1b2cc3a6c8836abfb02a1749ad90efa57033a5f897565fa09ac631c646fa371ca4b8aa777c97ead0adbf0a90414bf43794a6ff3243becf64d2babd164a209c0302d3793e8d10fa6fb477ac875510898e33ebac6ed30b4c353c04b4809351e268db764f5bb9e3fabc46415fe59967b3993c6bb23daddf4914ee6b2b91d0eda4ff7559fe05ede8c6419d7b21a7b0993cb7cb6dbf76ccb533dc1d25c17bb794c9ee4711f763f76dcf2aa8d0c3cfabf578256303c2e8da9aefdf))))
(br 30
(br 204
(pk 8 23 0x497dbddb247884f671e9e1a3c8dc2467d54582c9647d33ddd7861ef4c4f661ede5e58b1997f21d082c874789785cc8b55126dd16ee91c0ac2a310dc4a6be7d50e2c16a15177dbea550d27dc64b5c4d577f212dd7d248647ed2c6479aa719ea8b71eee93c826732195b9cd61b9e21c90e35f4786c79662f9c61a47d30cb6fb86192ce3da095f39a3943404f67ab9f16759c67aa4808e50dbbe08bed2420223cc971794650c6ae1884867286acc3243c79716711ef502e2e5c60dbb4de53062cff325323c941f99912a855f0d3c91d7e19b1b65cf71ec10ca79ea6d0cbdb34913)
(br 206
(pk 9 35 0x87d3775bd6b99aedbdd42894fc3fc13f34590ca36a33db0c195f545f4d9baa476d3ca7be0a6cc59d48e474fe2c3cf06044226f4d261db5eea34787eedbca028b34e48d069a4ce137db76a8cd47cf0c3a7fb24751e553cae2daf73554c5306dcde561d6d67576c7e2afba2e5c0d98ed10ec9e5865504a8576cc838b1f998368ee7a184bbbdcf8e94da6eeb3a988584794d980bbaceae6a37956ef776cc151c59b50c372c49b7794054618334d25cd42bbb0e7d1a19ec83aa33f3335db7548e1a7b235333f23bca7e67953e0c26337dcefda497d2ff686bcb1645f3c439ccfc3c782ed80f8ca2506ed775e521cd41bcf45d46f7478936ed500adc173155b9e3f0d76d16db2e216091c2197da6925055b68dcf431cce686166d920f0684c83e79a6fc655191ddd6d7b9cf430690edcf7130262ddb7972d8e04e121a985cdeee79aa554b9ee1ddd1cd1ce35b9eec324531a3559d5638f690c479edee675590db497ecf29b4f2c9336a971cb10f9e351aaa67b83a3fa6c434132fb65ca26659944a03ba63f2fe2f44530e6a6f2f70991ef28f3fe083673fe0ee60c59ee0ebecf67199)
(pk 8 27 0x1e51fb9954162fe8d3cd534de41b358e8ce2e51ffbbdd52384c04a39f23f62c4dd190b745323d17109acb865f7366dcab21432bcc8e617f9b9217f558d28d3aeb09c0a8f8dcdd7f8adcea611b1961bef69f940b86f48cb5c555313e6e13cde889ec11f61f2cd5490d4bddcd90cdfac3818f43b3458c89782f70170f46eaa5cd3473e44effa697190991eedbaad53ea8fbfc2a0f697795c6a475190c0f92977b8c89b16e606fac2af929b5c65363433cb0d19219e52e05db8162651c5817ee09a3a6e758e335182cd57794645f7cfbe94756388f20dc58d2ad54cbfa8e31aa3d1728fdc8438cfe4836dd2e4b9922d1743da0975e7e031ec25de8bb68ce5c87b713d1dcf6589e6432bbabeacd743b9ecb19298d11dc3ee43fb)))
(br 223
(pk 8 23 0x1bb873c8db6e733f24f944e9faa9980ea1011f5c6655e6f4ef243fda8b2f751b2c0466ea6141109fee6fb3db2c06ee196d3990a38d27e194ca777579e775bdeedd8f183a67565840aeab2ce6edabf8de0266dd8ca2dc181596edbf3972dce6fb20abfbb66a99b2c046f8b194b85cdd2dceb3266388851cdd2df9e39aeb2dc55dee7cb957167195604da7e20fc47f119cc02ab5502b47a77e5f92d7145815a61834eede3e79e68d248fef9df0c89fb2d89a66e471cfdc67f4d36ec94641cbbc892ef9ed2ed16dd2551bb0c04c40e8f697f291cca980462318f8dfdf1b999e54d1d0ca737bfd3ec58f24738f69a6dd563677484e6eb76c7ef77d6edb40b7762d9652296d1b3fd991cb71ac07ee79339891e5cfb7d01954c4a3ab0d91fbe10c91543)
(br 230
(pk 9 27 0x1963700fb954e3794d242719f9e582311a23d2223d9cd3f46ed0b31ccd342f733293764995e501f04bb6cb4b91cf602c36f516563c36075a76eab32e8c6ed56550ab2c8f7e62ef99d5e25a3dfe71992dcf2971df7fbb3056fee19a328f4c47ff94c531b68aeede02cc908e79686658163f0776802d2f5e536f32ed86c73cb3ca8c82bf21b4f0853dd6e4919754cf64129dde5033b2f72399b8c13820592bb647817797d0d9174b955f57faac8e05996c854f26686336924582a65be9b54a3304cb2d8429c6db1632f68dcc18b6993724eb666761519f63a7df286eeb42218a886fcda9356315f9923a1b138c5549b0231157bd4ccb124fedc474314c0998c8ceee6a896e677e984e7cbaefca306d0d2465866e0d011524a8eac39dbaa816929b3155b0c343f38ed63924da1a640ebca129c47e0265a98f3a66903a1b29b54cfef83)
(br 244
(pk 8 24 0x7b3252f745aac8e071de523cbfc12447300f4cfc528b69bec8fe79865c075aa496736f6c32fb9603a33b54826eb834ee954e382e7319efc46cb244efd37db70719ffd496d3e99662dd8279925bb3a5c23326ec7ec5ae1750bbf0babf97e93df2ff2d086e1be1209d7591489cbf664b98ddf51bea98a637331cfe84e5114c94718d26b69b62d6eab1b3052ef2bbe097db9e667925f76ee9b46c7e1960a91cd1cff35c2df76e21316ce59251642cb6cd59d51543)
(pk 8 32 0x37836dd2672a807c2c3aef19bcd615d2ee95584d5923c6b1e472dfdcb7fb2df2cf7023ebdc2d6f2e1ff3c367e444a13a54a50e3723cd592493c6da849316069f8927fa6ccb7ab39e4e855ff2ed138cc9bb1f99968ae2fac28b69a8573c24ff9855bb197482d84fde44b730bec47b2dcf6898a85d3216d1fd773f1955cee4b8cf7c7bdc5774580e99a316e8517290499bba249985bca52673ff64936eabc102cfc4585cbb7639e591c0f15433edb28b7d44a3f3b76987e350e69a3c4ab9b307510d540485563636fd77a74f6926238adc0e909f1670750375ff09d77e458a887565590d6e45e5d1863adefc63d59908e8666ab190754efdb11686c2ab2ad99081d0a80adc35f66aa48d5495198c657e17410ddf4cba353)))))))))))
(br 157
(br 166
(pk 9 28 0x7b944b5f8aac9d40a49090c952de2ed22dcd0e0b279159becfb5d93bfe33e9256b61b699acb19ea497ba1d1728a8e74f7972f89d973d15b5fdb43bab0f4bb372749d3d9dcab4e976cf34caed625e773d5a62f1db0c5d57f33caffe2c7ffa47d6ad0c8c175beaf1be360245568bf0dc46c4afcd6a0cdf564bf6e9368dda73a05c152a22fd8150e8fb499a2e57275ad9f6452f25144ec6d6fbcc7bf1becfe24ebc9d1b5b67da2c7f49fa90c02d2ce2ba2d26b77c4e6d11b8df2bc38ead916763f8fb8b5e0db4ff9ff2ed323a7a80faf1755f6354e8ec53376615ba67d8dadb2292efc331b4949add5e8637d7ece7d9440f7cf95e5f2abf02b0c2f2ed95acae7fc9168d84bd0bd5c6d4f23fffa43ff697a2c630297a8fa8c7182f5e6d47d7e5eab6485e842f259ff23228ac8faf84971a4f69092c4b6e4545b488f2cff9d22cb84eb1484dbfe2310e8fa79e87abe7fce856ccff2dfea4217ce9985ec37e971184dcf2f6acb1a1f4c29af31de56ecd39d4b8fea611a1808a299915c6b890f6a5cfb5230d3ab7a10653028e25b70e1f37d62c0a5eb4d2e6a438ac2f252aefcbfe3dcf1b21d3e231db097a054ebea4b618fe5f67eb)
(br 203
(pk 0 0 0x0)
(br 171
(br 178
(pk 8 22 0x3c2f7f96e1e6f68e29729b3ff788fe19622d62adb22bfd631dd79fe2db633a192751597e9625a8d7c41797be11d59f8dff2e1c53e6aa8c5e5f6c886d4427638c940b908ac354bd34effd4967fce89f8acc23abde30282f3e0a6f1fd7e570f7f95a1b6bfa33fc84bcfb0292ac78c57df525886b537abc03f2fdf19e5f6f1989092de389bb26ace83f052b97c6f322b0bdfe05268710f4eb20d465f217d4ec93565fc42fa92756253bea546bb)
(br 190
(pk 8 28 0xa22d54a7a5e1d24058a9d6197ddf208bcd29e732d6dcb5572fcc81131e2c8a2f951c7b0ed59ed04dea28bedcd36a5fea71e187ec1d7976999b62da633ccbea4619da9056e8a4ea351f1bc761b64f539ad3197ba4d18b56c978c543c92d4bca52e11990bd9a4c829d42211ce4bea9510de2b7669df45ab25f195f9898efabdcbd6f18d51f34a9a744da31df4378a579e49b4a747ea30162db45ec218f169d2ecbd36d1da96b156e734cd69929a53a49625a978a2cd0bd179530e2dcf192fe5c1befd59f6734856a08aba625688d5e314899d487be77e29a460fecbc02cc88e45a28ab8dfdd4728ed82b524586531ee10c54d3fbc620c7c2f955b80afac590fa619574b)
(pk 8 26 0xbd2b442bf03eadb40f6da338cd75e02c7f0f97627641e6cd7f658fe56a8c0a8a431eb8f6193d2f8455a1cadaf29358acabd307faf2f4d6394c67457faf8f8abbf96468df95e1e335f41794a38b1c6c232249966d405d204dc60f24c276ac25658d78e3488af11815c682114c815847ac31fad52a87af4b12df687cb126d6acab668c26b511bf24482735f11ed2b292243b8c82ab1b248654987212595d26cbd32d44f8ded334dade571d9b6fc2b211374cdabe2355b31a5896e9e667f123165e5314dcf331181e0502c8632cebe4d621af8af7e07fd9cf635e331e64922fb21d75863ec4664cc5341d273c164e99970cf95164bb495db4e7a1a2ccc6cd202a097924afdb4662357df)))
(pk 7 26 0x3e3feb1a49186fb6c4ddad21789be4af9d19819b78ffb51b0df1ff3786db6f0924c90da69c745b2d6e2fe0920ac60bb11764d5b84de3e8c659cd3df1ff260999129890f3c0918a881))))
(br 152
(br 166
(br 171
(pk 8 24 0x1064a8db8fedfb1791dbb295bbeef4aef921d399f7253e39c5c53307a5e5ea74cefa373d4635baca434ba11ae7642fb05b453ba7d867d2f25708ae87467928a79b7e345f99c9a4bea77d33e8873d3eefc8753e67f934d5a69ec8cf1ecee97352bc57dfa546ff2bbb09f25e5fc50be7cbf67219af486adab2927f50bec6e7a7c374ae9917e8d77d7eeee3d3b7ee6bcb95c5ffd50c2f1ac31b)
(br 175
(pk 8 25 0x4bb1d6a8ad94ea7d9b3a95a5705ae389f162758ec2ef4fbdc42aeb8e510239ad5ec8a5eb718e9dc36cea338ee987f8dc2406b62edee9dfaa549643bc61774371e4986435b8bd24c31bda016427ab76cb1cb7028e21bdad31a2ba493b161ab1b48dc86ce3d8f5464f6d3d4cc672b8d33c8f80c5b4a7cda055cab71fd168a1a7f32f184ffcef47dff860d7fd8c6645da8649949acbe4bedb5c46b8ab51b2298634bc31c6d3e6bd33b12e0525b428b38d06bdb0c43ff16e866e6b90d98f639b36d36cea546d9743368d1b126c70097f2f10a4d25cf28b6516b5455b891b1e98ad139b)
(pk 9 28 0x9ef94b80b6a4b05d2a0b0931b4d21cdc93972584185f2a67fb25edcff8b1cc967aacadb7140b57b9efa8418ed6e9545949cc869724c6cca023f6044f1da114a2c8eae3382c8ae4dd26f4a654ff130cc2ca1da2fc4cce4f73c570261f35bb56c4d66420b1b151692175ada209c7d18ae6cf2de1ce79a8f493f2370c7bd2bd37a492164577abcadfc95d3c571eff8b7671bb7af90831a8a7499a1856a945950f41962a1cb8171fc6c66ad948d36b48d4e68724e4bfccf4b898f6874b819f15e9b3d4e6959f3064aab6159911aa8efdfec2519793ebfd2578ed2be684279931b2ba77d30377fb9c991c842b4aab6d229573d8948bf61a3551bdd760669e8b2194438ec86cd29a739306dcf5aa1d149e84ae1a37dbd7fa8321333e674ce3339a9da35b647f4aadcdf58ddb23ddd45458e7f6870dd30fe87212fcca075c6aa3616397c178d09e37ede7cad8d656af06bd4c7795772fbed2e67bffe53b8ce17218346c040ac2efc3)))
(br 186
(pk 0 0 0x0)
(br 85
(pk 0 0 0x0)
(br 171
(pk 9 27 0xcb101e959f27c6d0e635e4f9a836bfdad32be48410d8f2173587adcbe8ad30ad3a96441c3a4d3697d8c20b1b76d0e05417b816648eab4c46dc875f2fda4680ac2d192489844f2779646636564dc0a413e709849748cc56696b0c88e1e1b5d92a11ab3a49111d4ec51426987617d40a34c4489a5270e9d7978568d49922de9bc9e8a95064bda2b95e442d2c586b73488d7d2e9610ec4264bfc82d14c38890e1e1b2474ac6fab5dcf7bddc1d99450788fa6d21a1b18d5f6aeee7b056a6b7d5a69f6f4a26233372590ae52b445bb97da6b51949c44de21e185f5d09922975bfd35c96524aec20b816fd72b455e8fa5df4fe0781e8b91ca487461fb2dcca8a7c0a6b338ad90cd5ae621cb914c132668457af10af8798a435bb4a2c8aae66329725c155e5f4d7d4427345a587d4e215ed492bb0438c58a242c1050ea8ec3d82f264568a42e3f9712d7c0fb703d6e1fa11912978b7925b99bf1a3567)
(pk 8 26 0x1e9be9dca245ed5ca9641b05311667b07e161b335f183b518c91bc765135b9e19b7c3a5dc790bdc668625a8c6afa9ad5b3139ad92b97cfa99c3c921dcc9d021a28ce66607cae87490e67baec1f199b81b8a9dcdfc31cece5056828f8c79d0f516da666a9e50e7337af9b28a8601f45daa902eb1202b7f47d8eefe7e73029bc5f8b5a85f53b4db3b916866d5a8c73b66009e804fe5c2bafbd8e6a5c676a8a9d13109254b5d0645a2e388c7734ee433371e337b0cd4dc714e0bdc23cfc6e84264f5aa2aeffc399dc595cc54a777bb8f77963051ee76a32bbd90a5ca239c922dc71f34ea4ed0fc7f7f97d72815be51b3ced98316d525c3f02f5047176a39ad5170e0e25dc530469ed9924db1652d9334367)))))
(br 127
(br 165
(pk 9 27 0xc3fbf579bf4fbdf032d5df0537403bf2b7ae3db10454be4faa6b2c5a81ffad75f822a49d452eff1706c84d457f91f8cd5ec9a12caea42b3d970875d1d0a9170f7c934076e45c8b958a1aaa5169b0d4ae968a8e11c4b735acbbe66595ce69374c01b646317f5aef92680645fd45e427b0e1ec35475721439c8e68dd1aec934d6a235d96473ca1098fd83e5b6951e9449ad945d58c307b2c06627a1a8ac968aabfb2ac940f21cc70968487c3522156af114b11c8f35ef96093ca22590e98a4ddd9134bf5c2b018954c4b2fbfc06f904eac1ca465701861eb9b65f2f2b375658f5482352c42f5064d2b9cdec17eb9bf854fb37f7cbf0a9a20a4a3cbb68b77dbb146adf505a5df6f999e559a806d28ea561c18f5e96c1f4ba1c2b5596da3aeffd1ac5e0b9cd5e2debeb4854c3ae2dd7efc6ad922e164477cc522b5589a5779ad21591b382356df28e9ace573cde60dd52a55df846737b19c0cd9ea807fe971bf99e350f3642f26eba999)
(br 166
(br 212
(pk 8 27 0x77f9732cb96d674d23ba3b3d3bf09088df65ca3ae25fed592f7e2bfe935bb58f7cb0cbc43fd8b34837eb3853610491ca2ff12b0c699f44b1842cb57eb9444aa63e717362901448f7c5b0a7809c38cea487e9cca6eebe44a51239a89b84e66f9ac96ab17eb82429d729afda65de534f3ca27b14a3a1c1a9e29676188c4bf60d25c3ffda6dc1856b5ef129bebf43db897c22a338ce359660d86b1e47a1d2a1b37d7eab9f450d7de318cff59590b094d775f85411f7)
(pk 8 26 0xf497531a8ed87a4d72932c513b1a093d9e7e997a60bc6edfd5172b4deaf85651fad76c8bed46b61a78630d618242b3ed8c4a4d55afedcd706b38aa28c3870f469344a088e4f6caddd238562c7d5f0a9ec157327aea8a3948fb49ec2b2889516d415e98a5aea0c9b2a8e8efbc8730c432bf4962526916ada6460855d2a5171ff42b11fb9a5f44a8769a551465559a6af3e09aa4d6af278ec3d236999d6e2561e94fa2bdfec77855349642236f4c70aca63b4db4c6aab7ba2e887a84ec693536fb288248e323db43826a6294f3c860e5dcf1eb766b291793ed4fa86c58a645937bf44778db7196a7a69f45d7309ccd2b73d9cc7d5858e6547d4b78c53361e9db07c8bc74164576b09bbfa7fe89f4fc310ff484126a2b868a87351dfb575b))
(pk 9 35 0x7ee63d0ad568fabd591491941f7dbbbb83b14b1febed5b9d7c9365da24f19edcab62bf208a24b4eb9ea0daeefb7697320c76ec7e3bfb2e875f9f56ace5bca9aca40aefc31bb328e6b8a357963aa96470ce11a82c2666908256a3f2f0f9fd9b0c8a82f2376d96675a8fd2e9b9f0ff7cc7ab71fc9e8a973545e4523c8397f42f3211df8c66f6ec8e9fff4175f9f4bc8205130ec488bfe87a12118282c956f9be46f26eb93bdfc33f6247480acf1cb3864c63cbe7ccb338a8233ea83d97f934677f995f8948ebb9d51997ab02e18c33384eac9af912b7229f1183c20aee674ed585ca588634196e5f363e63297efbbc69cff7069fec14747f35aca6f2086d8a4fd9c870f14ce8c9778a05fb977af47c5fef84637b3aada4e6f60f5488d0e3fe58bd869bfa4d4f8e44ab58b11cc7195174ca657)))
(br 158
(pk 0 0 0x0)
(br 112
(br 165
(pk 8 28 0x1342abb5bf841badf556bf22a5df5823dff2782c472323db275a1a12284d2c5123863c11d0b390db6df4164bdd8d7db658cef61bf7c0192a20d2e3535a898b2c6ff67fbbecb1bf3cff1b92c0611c748ef3df61cef8d77e7dbbe7c89454bb6caadb6d9c47f297f2a7d5f0ce8eae815739275d59aecca4ef1bbd88ffb0e54f77ffc475592c065f862fd88dc9a0377814f6ab1964631b087956df4bbe42a5faaf5c86e786c8281e46bc6ea79abe472fd8893d667d585405d71092fbc4b5711cd75118ff225f593657fc365454b2c42ccf687474063787fd13406f9474476f58f31d633e67daecd60bc4c46ff6ba4b647139af98a6200c946ef92756cbbfa3a922a4367d25745e7fa38dc0f97129cf4b91efd1d689d6de69627b53)
(br 171
(br 187
(pk 8 26 0xbf2ff07ddd307d235e67794befa3b1195fdb706cb2f1f31e5762307b2cd6a0cbeba8ec2e17667328cf3ba3556232fd2de4ab371229f5fc1187a7337a4de57f5e63bca679645f9bc914b08d2756377c83c2cafc3134461b8417348c7cefcbd2a3b1cd5f25db9b258d9de3a1817e781ace052fcb8671fcc19dc0eb78c5d99dbc686bfdf0c57c8e0557f5646fd95314bba0893da2a0f8ec8b0f39877df0df16b75fed365088e4d27a5e4c0f77fca0151d84bc00b10a49a8df8bd8ede33cb84c5e39867c2f7cb0a689bdf016bdf4ae961785fe55190dcf3333cc757d582f3d37810aff333ca6432f41ee0c874af73cdfc9da335ca9b4cf23dc7b05bc60b31c86977d998c75f73c2f3fbbe6ec3ff)
(pk 8 28 0x1b476ff1aeb7fab9725dbb2af68bc68ceff49887645f6e1bedd763be71fb01721d72f856a0cbb1b8bfca4e92d2eef9a8efffb9896e7a786f2a23a982f5da38ca37cb817af6755a5443c257eb9155c6e18cbd35b144280d5665cec2f7d9cc2b5d8876e23e10ece55d52a5f9b8cec67c9f4f28f6432817fb77f354e66b6d1d90cb7a34ab0b5ceaf946bf6c2687972319e4706cb90c9ec3863990c6755a3b7697b94bf4b909ac86ab24584de160d4ba483ab08dfe8ce4708fdd7c8eb7a1593476da578cace06d79835cac457f2e4bb5aafbe12e346b5edd84dee7308d450e0dfa6be79268b6c9ac84bf36c571dd18e7f47a338988e5eab0fb43053941b775c230d5b2a0ffdf1ba5d561a475f73ffc5f17abfff530f))
(pk 8 19 0x5fb3ff24c8f2f35c8c6be1adb0beba61fc4677ffd3ffcd3fd7f5b22c63fe7f979bd7b48ddc79cd3eb6ef2a2894f20b0dd7ffe82693492cbcd2bef355b19e5fb61784c549f25f0e74af4b2972f8dc5ffbe4b92e36b3d7a56771b7e679bccf8744be842be43d7542e776489924dceffd8174721b9e17fa30f09f970f61eec2f231e735cf216ecdda5a4cafef85fd7cc317898df47bca67cb)))
(pk 9 29 0x5788bb463aba26dd9e5a67b4987f248e60f3c3fa304e7ca3039b1b826795fa4d2c9be414fa48dda65f2f04c374ab1ce7b0c6ff43f6d629749ff85e3b5a9cd0eb1c39b29608b9e355451f77f5a9cd86da971bfd3699487bf25cd4c3bbb2190f264386a2fad4feaf706b185ec71dff9ff3e47dac23dc89fec4230b97897897aea3747efc488bccd5ab3c9095560d9f11cdc128d925223a4b990e84256b28883cf30f6b2c45ff61b9eda87461795615a28dd963543fd698d9b21a37f51b832be7c37ff9fc921a1b4efe392451dad617e5b9e5a9bcbbc395eb0864945861b4b81ea0d1f518d0ad5dde254eb2933a1a77925f04908e4f6471490e5c33c96b248561cf9cb19cc4c38edb45e1db6b1161bcbf5561effb2d2e5f1a439cdaefa5f6f89bda87211d9be267c9229b4ee2f37f4cd7178ef31cf95fd66d0d673fdacaf33badf30e134ddfb9edd32df46a62b2822ab23948e4ce7b210e798e5fdf795d144a31d0ebc41e62c8377becd64d1d68556a21bbfdccd9b18c548ce23294b9223ad50f2e27)))))))
(br 181
(br 166
(br 69
(br 152
(pk 9 30 0x6caa321ac48fe0b9bea7d10f75cef2f23ed6b9344a77b07c7decc04328eeb9466eff21d787b7ff7ed35d2a92713bdfe7b1b93fdc03b8e6d5c82fefedbfc31a9c2b2797adebfebc43b71c42a4db2a4a858da07550beb647dad5cef7fae385e27f4015caba8ff7a55ae29d6d97a5717b4efc2eae52a8ffc8d75b07ff97c54652973722da61a0266ada8d277a6b898666b0df4c2e134b86fd7f8cdf5b46c8aa7059de3687360d86be45e028fe197e21dbf3547ac3a0b3fabd6a97b955b096ea5f9b8ba45552ffe48bd30699cb4861fc6c25ff2e59b1be18c95ae7945a5df4ae3d8f97284adf01c319c61d6719ffa83b9406babe4258fb12adbb60b294d947865ca6ed70ca0857dd20c5f995f5ac3f914c8d724ef56bfc05a61a1b4f095bfc4abaf1d754d8c6c31751f5aa4dfe9733c0660c6e2d7d133b08e7f43b91e5399c479730d9afc3d8b128842d651a49931635fed688165e0745b148abfb51cc05dfc57a867b46cef43eb)
(br 157
(pk 8 29 0x95004ed5b6d1e8ae3b1b2f101da23b21666d9237cbc57deb4c1b538f80bf795b5e2b25ff2f8876ce230b70cd300f8dab2ee8e28b88ebf61dfcb7a6e578ac77815895d406675685bbd1f6361c7e596dddca1fddf1761877ee1db98376a7d7ba4277b35c704a76055e922fbf15e6ef902a2d591fd7223618f457c5bf7b95eac88d863fb764f1db7c2b22c7cbf1ca8ff786e8677969f7a642d60d82badff871eebec87541895bc6de80e951c44b042e560dd8f7c4e6f72543b1b52457348b3f99c4f2d36adb06df6860d8ac28c517a136c916d872c7ffc5afb945173988caf5242ff67d67c88a0601a751ab07d9807f69306e8337693af15ce53686c7f458e57c41b666e7c80b385a81b31589e939249d3a5)
(br 137
(pk 8 26 0x15b40464a5a652664323b3660dfead0acdf0123ad63dbfc852a6790fe23de999c31df9ee5a8b91fdd8bc8f8e6cd8145e2d33d6ad31ca2e021abf1bef15b6b2febfe4660d80bfc9f1f570e524d4293db514e76a323939a67a54ab2d0180936318d11daf1982aacf4176bd9d7233abeb9566dc1fc316b152add815cf05a2c1a652e937d56539837ba520d664319ebfff13f0c7b897bc6c1b56335f96f592af715)
(br 172
(pk 8 27 0x7a9fc0ad15aa6f769530609ab5b4c342faad9ac35c54ab0c840c6b37095f9bfaf08b63d6a17f1aff309be6bd41f1b8840c7f4a8f629a7a2b7b1f2fc0eb986532b3d74601394af5f969363cc7fca579eeef4dabd2e350121bf150ef4227f5868ae0695bf67515fb62e855a25f90a8e6c3275c53723f5b118670c326bdf969254e0b1927f942e39b760b77525b4cc4742326dd91a8b50c1aeb17bf227afe285a042d6633ce512d2af513f9ed302e7b1c8092494318d61b9837a349150550e2c29bdfbccc3fe1a3ea50ab5caeeb1b)
(pk 9 32 0x2831be728ec574eefcbfa227cec871392fc84694a2d0ad572a4a8185b5b0b50c95533e4dce60cfd99b454c5fd2b5ecad754921856936885d1f1ea48ba6bef48b4a49fd92676f93715693278575e33b25ab7d89574af3f82ffdf36571275f4610d5be515a4d9ca062d0d72bb6575625a2adef099be2d0ac07593bc63019a276c88219bab45d3224f0d1e9beab23096f214d156b5a6d2a197b518f6a6ef1e9ae261a5e05493a2247b2ca4a22f6b5b944dc982f6fe16f94bf1a069e57bb9406ad94c171bd640ac6ec182eb7f29ab66b20f9bb3e65e3e11e4c653c42953aeac728e406730aab7b214ead59442a3e55f5bec069b56ce62d0d4a97e1d3bfc367bbe94b5c7643a1318cd657994dd9a8df8b2de30ca61d7bfd7e8f8c65709ef4c3578bdfe8fe88f4324b671adae9d456d4a2b323e066192c5ed75fa28832fcd615158c32f6bafc1573654667d2f6bb450863ef1992e846635146c3213338557e4a3dc063b2bd9d5b4df786bf497421cb30d516f5015172a22cf4ceb182cf537d146863bf15ed635a750d6f5595294b86453b7f88c6f89835171946a6b1c9edeecc2302a959cc49f65e4a64ef1b2e9177dbe257ebd581)))))
(br 62
(br 173
(pk 8 23 0x3442e15e180b972a1a2d5b2df11c3ab059540700eef3ee224f23fa2cb7d8d9a4aefd95d3b8a6f5de4d558776e0b5d45d3eca80eadbe2d16f84deb01c19ab3d4378655c99d74676fe855ded6cbca32aab60391dd6932ddf617d31ac76956bbbda4aaeb67087b46fac8e7b0d26ab626858ed46922e8c99df526d30534c3b3ee4c368b0dc31782c543b0581bdf1f69be813449a395a602679242c2b7202faec31c6768857b86cef039860be934dc9a45431819b)
(br 188
(pk 9 24 0xda2dd1c5be933ab9d7f1755d39a7a7cccf0e301157b4c91d1a527b6fae3998e69e9b7ac2cb733ab078746f8e4f5560b02cc9994f466fb0d8311daa064f6540b2280fb59661b7d9e6656ce7e25b9b4f4e6668b574aa023074e6d87a736195b0bb29244c3d05c9b4f446f96eaa93074074da90a9569cd9b403d141dd2673238aa2a9c873a21a6734b9bac7c63f99bf9bb1ccdfd1c19d38741b37632c693074da263d8ce7a96344f5db36a3a4c4dd8e2a2cb18f52cb7008581f1b71d6490776a9631e80e4b1ca03563e326dcd0c8a9247ae66d8e68b69a4df30b81aa745b2caa474c9aa737d3d93786d351b7c15667474bb6a75b8079b04c55bd0d4e53e8c8124aab0c194743516167a23cdfc32f9b4c2ef524b4d962af79991c72479a5861ea3d9649dd48ef7a70ab8ea474f29f68df021b9988f5537d6e2ac9926f67bbe668d3927d6c33269539548f0167fd8aef7659865527c5908340be9a3a62afd8d8f663aed7d91c35861ecc86b0d4ef553)
(br 203
(br 200
(pk 9 27 0xdc175686c6602aaf9119f7f69be94c6fd18e3920f4f6cb7586ccfa0f8d108091d6e5ca8770e8066b7bb4fec18cec6e53119ac0a552e842aa471c8095df306c6786cd63d275550d3ded14c861c8da8df7720388f1ce919e0daaff9725701c76eb152494e6c9b6f1b0e8df1873f68e9add69df9344d10bb2cbc6436d09b12f900c634d0dc3a954760ed55be7d8ec542dbd7eb36bfc572a6d3d85bb6a723df4157a817a69727817cf0b925f32e5b5a29556c05a6cb4b22ece3886cf0ff433d4df2bb9a4285518f44867aab60b3b28c86ed93cf4d16d2b67657afe087b4849e2387723cdb966d7191ceb1a23c0b4df46c8a37d97a2571ea170d82bd304c2c3d4f2e65ee51d68eb98ed966f8e7b4aa21ffbe4040b9574df6dc4d05c3dafe2eb2cda360d91836778749568cd972a71db454ce51630b82afb690574572b4837cb1129a1b2c0ba78154367965d314ffc04f775)
(pk 8 27 0xad02ce5e357f35be94c7181e6caad21b7f97a4d9b86e0a3495b366b7f9360733f68f9951c97b72004e66d723d2186c6e67a545458c6e9537c2e4d8bf875348ac0a28b58950bfc4a643a5533c86addd40b9beae33b06eb154ec76e3268546eedb2da69c75ba3afb01538f426d203affa3a1302855ae5d2982e5735ae4df3181d9c6c186ffdbc65e36755d51d0c61d4d66f82e575cce8e6b91b88755b1b81c03f6571f39b22cec6fe985da77f837a48c1b9744789))
(pk 8 25 0x1c6761b81b0c0aa50f5563e2b55b230a606d51551ffb15a64f70203806c3299ac3671aeb722a946fb1e9c602fa1a7b09a4ab603c7c2c033e63e2fe2b1a71feb69037b9032f4726b2baea03a4c76fb010ad25a45400be35914554558b236ec059322d5c07692b6e323e761b575873a274164e9b8186df7fe5c8ba05da52b4854052dcba0570d0caa02232b48e81986773aafe691ca956f5f158d15d6232b58900e0a37c095423030b9c6ce006f558d5b0b86f2a02d23937c76539b26c56a6c360382e9a31a75f51f29bfc5eabbac719dae55bd7))))
(br 76
(br 152
(pk 8 27 0xf5b4775ead194f20f59fe47ad3972c7d6549926d42b47f7ab6c523e9e47c76b53d49e8a05721f32f6ff861ebe4ad0160c732f2d74c09d7fff2bcaf5ca654e4f456784bb33d5111fd15a6b293c356317bfc641d34c66922521b53c8f72e323317b4d25aa5aa892e34fb0e33b0d2e4f17b3ab4c678c75ee623ee61a67b199d432a74b86d7ed6f8e6ff3caca97498f55ec3433b68a935c8bc6c8aaf3d82e6d43c7c55d302fd6358d9bd47c5e8ad3278d1cd0c8f9b887feb90b15aff3f33d86ac692d31469c935b6ecd6e79a6f2b2a4d6a3597b4886361ba794f723db32d70c4533abda4a2c3924328d99f31ab9e790d7f86dea49139b)
(br 134
(pk 6 18 0x8fcbbeda45a25d54f40721836e5ed4760b8ca0a4d52beae4ba7925eca9300cd865d33ac8fb34f19a4da65e49c5008d)
(br 188
(pk 8 23 0x57e19ccad05991c5eeff22eeb338ac3a1ddf92a9cfecd57f8f616618abdca748b8e7faab0cc95dee67813fd1d421e81c33b5a6933ec6dda8558a03b4b0dee93298f449dad595e043449fdb0da6f233db70e9db3c601dce9ca7499b1832abf9b76661a52efe37f194965301c37f7305f6db4047c69301d49518f18cac3a9b498abb4daa76a01f4d3c60c0256a5905591af61d3fcebf8fe37c2d75624021ebf6654e7dd8c3402e6673ef0d2663aa785cde92616a637aabb4568483b8e499b26cda161aab0abfc0e5d)
(pk 9 25 0x65a8dee3c74e038f84c8fa7808b4d26407338a7af098c8148fabda6aa038ee742782b3c0c71f8a337209d3199ebc5a173daba3b33c075cb06ff155969b77a995e3beb10e4337f330d1953817120c533c609060bd75ff8676c4f05190dd8329ce6ce21e1d0bb5fc436a87f9b275dea629dc89e17f43398df8fad4b50388fda8dd54439b5c86556a64de9de21bf1f0a8dd734a24dbf9551437327953868c315574f2e6190e5cec65a8ca79165da617dd81d8f1b22566ba2fe646300d9cad2d69caa6181dfe3d403c386a0ee3c6798f817653d3485e2bc667a94ba348ad558a170ce249f5e579fc53c31540ace29bd80be196864547fe181c0dd0da5f74e153dcdc983433027ad22fe34815701c9ee0cd2ab2ae5768a72eb38863d81c0eab7366929c0e66fb3d93ccf932bc86cb439ed5b69a6d4c6637ff1bd1d95a7b7fd783496ab05c0bac6e951359c057f81cc9a6cb1952e033060267a28c8b47f33b9d7))))
(br 173
(pk 0 0 0x0)
(br 97
(br 105
(pk 8 29 0x37b14a73d007678c63b09eb87b6a9b1aab533c711d8f5a64856c98b2b2adc55cb0bd99a65c3b3d7d1b99fc9cc6347ccec34595c5c7ad565538e536b74bb8c50b713f371e0e462ef72b59e86331c65519fa8e5518ee1c38c6a319e40769bf45943b5ccd6ee3d96b2a5c0b4393298aa3cb8c6347c5d5f9c792bddb2871c76a03a6cb575a187a4323db8e309cb8eb2ab9beb1587fe6953a487a8633f5c76568659d5d29e6d0f566590ecc7f1b2fcfa80eff3659ebb0cfa84d14038f1d3a6cbd0e17c91d85ed7de94e328a66190b71ee329ce39721d37561b7b)
(br 186
(pk 7 17 0x29c03bc9694af79f271d0a49152fcdc0adea43ad97e8fe18bf3f9f5c65ed71ffa47f870bdf586f73e6043721b4b0e87fc31b0f6ae1b0396e50a254a82bbd0991efc8621fd56cef5715ba22b8d9df9d6e43751a4ae43449dfae69c92d649898cc6d654f2e4d31b53)
(br 96
(pk 8 25 0x33cedc64765b0cb6c7a434ba1ca7d710df22cc2a051ac26370dc2ec3b937671fb806cad1751ec925482ffa470238fac023614fe45577a43ae4f72e49e1592cbdd99e4971b65c78e4868a4701155ee8bb9eab0aa9c72b7f3d008da8871a2e17dbc956cf62dbc32ebee039250caa1799f4e0269a3924f487530d90f2e4a490bd25995492e33764f8a453b376cf0ef2c67cb94c471b06d0c17a98f75c9202e4b8c650993cd34745933c39cb0119f2e3ebdb36b94c473d219a6371d57)
(pk 9 33 0x19923d3db2cd293130bedcd35533c369738c3d99e555187147dc1cab99e516595629bb38da68c08cc898d07a34aad32b8f9b31c82a860da30d88305f0e34854db92718dfd33d869757bb310ee443a18f59e3488335ee72c2f24dc6ff29954b9662638c6f44333dab81c661b43812e397a051199c6ef7f8b2b35abc16515fb78d14ccc95a45557792e077d05468636eee405ebd7e1588df130cbc49e8d6f497e0395a6eee5fed3d656d72ff2beb95ebf7c5fe8ad2c3719a572459d13de98d2aed112b649767be813761e84d2e8a2bbaccae4540372bdcfa9260f64ef06f81dc56fca605d0cad8ae07569721556f5c1eb24564c568f2aed775a4cddc521b4b0dc60e30b80a56fc5e328e3870ac0ad12388d5bd315aab1d7311f57749266934c9c96e4493532b81546d30aa54a74f218f8dff7e5e27f29c0cbf02568a6aa7b006aa3619d57bca723fdf5b0366455586033a33c3404afae5f96e577e6676893a7ad71b85d24b4c9e7f271cc60b1ba5dec4f1ec7d86579cd269769c59017f9263d9967867267f8ca64a0fdb9e55fca4c3252ab44cf7a91f7fa19a636e33b))))
(br 152
(pk 8 25 0xf9bfcb1a9c3443bae6756b817af9558f2c7757d3ee18ad278bfac1af9aff68867205b3c24282f16d43d24d3c038d2e3c51c80f90d9813326d923722d3bd8e619574a811ef4c17ed33698da8dd6ef0832692d5ec3497b8e768cf732880e6639be468aef8810bc7b73d300e863af68d95b010dd341beb3585c7449d8c7aafe3fa74d32f30623f3b4605ee4eb670119e67fe7fa196b861b3ac963197a435c8c1ff886ffaf37c15ef44c7ceb0c431bdba26f5650d47ca3cea2f57426495e80756dbe452db5197ab2fd61915accd2e2b5f2867d02ff06bbc6e6c6f91f55335180cd6328df9d09b0c6e1bd4b0d3f92bae6b7c90c6ece0b0ba1b9b3123f8ba56e8547c8637af1ecdb1524aaff22e986c4b02666d3339bac263493249ff0cc39b23a1b85b125dbf3b)
(br 137
(pk 7 26 0x1a471e28caff229e4ceb89416557b896f7d906db94f710ca1ed1cc55bb558e6048e3addbb9b0f78e3ed6eed40e86bd3ed0e4d10b9ea0b398540a558b90636bda290d86eb2a94d56157badc16ff774cf1ec98523db506ed39a2b30690c6c93d3)
(br 157
(pk 7 23 0x114ff4985cb197ae314f77cc07d2e45b51ded24e419241d3d43b24f69e926ff13d9a2c80f82cce05c53d56e727f9a9651e928646ae7a9d4ad16792776453d5960746ab75ab9e97336ec72a4cb45165669ee7bba52b524d872efa8d9261b5baca321cc90c907c8a8ea339ca1def445faadd7215fcb6db0c1b575971f1bb76668612cc95c9d106971d84a3628a750e5981)
(pk 9 25 0x1c4b55beecf60cdbf82a9e7aad5365e02e2f1ba1d47d5efb4dd594a3b075fe10d6a5ae3a91f1b894c3f9a57d8eca323ad526ac388ae9c0e918fad9b464d4dd8bcb53501bff20c15ad715a5f5b33068942cbec76bc69d9062d70f76ff25b6b982e95b325e3b618665e17e1fd30e3e4b8282f5d47665df7e18c7bb23bdf776cf199ac7b5213338c7ae61936346aae275ab021d86a7aab665d8c7a9e9b59632874e0b0571402f16b6e6ff1ec54568efbdaf264ed38552633dcb86bc441f58c168ad37f93aad2b656e8dee66193d57f2f8c0bcdaf121d6d370bfbc3d7771f0ceb87a56c5e6408651c7ab629beb9432c33d8aad5b225e58359aca92459319a194fa601ff6d731920d83e780e8f27ad9518146af76d22c90ba013dc8349a79867956d1f01d6fa6da6afe9310d4695a700bd6dc05d875ea7a2279365ed38c8d7a72bcc871dd88e75d1b645443bf37e2946a6c1d3d473fb37632a986529e98f9ddc9345aeae9f5f969d6c6a2c7141acf0205d99bb6b8e62aad8d50ee47b0940a5c3556b2a4c86d31b)))))))))
(br 171
(br 178
(br 110
(pk 8 29 0x79e532c4b76a2b294b552c94f5d30e8522dab2cee91ef50cadfcf5ee07c995c45dbf9a884d1da8b499994f7887da6aad4ae934b257d75cc6b03eafb603e9d5471e05cc87a59307ebaf70515df2e90e667141ecb0387ae1331921b8c1066bb70e2fc7fe22e891708f42418c9df5eff5bb722576235cf5a730ebc2b778e6239f94e7ab2bba870f658e31ff6da43372369f81cbf5735d72f98a26d0f01d963f6ed5d0535c67d388d56f2a15b8d0e25537b0d7eef1aadc072d2fc8f129a372aebfc2b065728e1eaf2e7bc73038355c87f74588e8728abe4c952d15)
(br 102
(pk 8 29 0x921521a9c1ae323a547281a76318794a2b6b8ef1abb0555d2d0f55a564bc3ebb5469235572c871bdcecad1ea4c2b6bbbaab1c48e218f5cc71afc1fb4a30b2620d7cc038ec54a75d94e8a4710f66d4230d2f420a884bc87fefb1ae4abd2aef60f8f5c1a143baa41841bf1bba1ea4ed24fd97f2c91d965975c710a84ada572be48d24c7e1545a300e7197bfe2e2e455ae49e92496915544369178266ad7a70bdf7fe1f988ed4a3190dc7e5144a31a49da358701d10f65bb3f9a4d633d40f7e621fd935a4fa9d92cbfc87820ad29c621847566f310abfc8e2aa4d0f4b7e618bc765a10c43472916be3a24ea17cb22751aed35e94e3f299)
(br 198
(pk 8 23 0x14ebf1141f4e07993b3111c97de02e1fae1ff0c03a0882038a8962b0de1ed7b1e60dc84b0b9ca1daa8c4a7da129db8c0c7575d2285dfe66f4b32a21b503c8ada6607dc94d383572e678e3d4103cd40f05f5d162910f681ca703c2e5fdcb0f48a7621187ad4bd21ff19adc622d3aa9fa9d76171d87acac3293ef76211578eb52295da79221873303d73ae07b5c0e01e2c2315882a7335511d2af91ca5e378e15993bdd571994a701de38171a356bb0c7eae9c65aff)
(pk 9 25 0x7324f1e86ddae25d8c4a6c6d7178b6299e318b1a8e0f6d94433253865ae47e3d0ea235f8f239656ba8cdfcf7718d4a437f322f1e464e2e05c0bebae41401c5516218ac0a1ad2b89e94a497da197658dc62d179f10550815aeae9ccd7da1bfc99ef940f38c7a4743998e6194901e4ca4e303c57e500e15969de475ca8c2bbf1275d319a5b6c69fb3aa1e71c56b8547a5e0db281547357a81c5c6a3695c80e3556f70aaca4343f6cd91a8554f6a778e6edb37d8772434422aa3097b4e3690906f94994989047f7da956a8a9c7a71f21bb4c373559862feb97c43c3958987573f62cb7eab728db720d151a80e0a2a9c67325854bcb942a6f4680e052d108d4644e6955abbe9ca7438aa2c731a6d0396a2b00ec32d176c48a6d4711b0ddd7546a9378e5d86b2d468b438780712d832f14fb4e6870d5aa2d247a074a70c7b832fc1e31b10697926ca350bd6bf8c6b85f5fc690d17db1077b577b5b8c3669c3f4853b1411fd25de2f0ac2ff92e4155744fc1a2fcbd24aeef6755cac15508d7e06a3e93251a19df5d10f5c322ac3ff))))
(br 190
(pk 9 27 0x964de5702a5584bc534bd0de66bcafae9753f8aebb1d91e7dbbc73736fc471a97047babdfbfe295324ad594cbb1faba1e24ccf3c2f11895470f69a4ca63f2ec76e7ae29e60bab164b2ba95e3e1e9ca17da8967796d83d821fe1ba97e763956ab72109a4724931f22e99262cfb0ff161784f8bbf4b25da48c8bb513cfcafb8adcdb7242f378ec7e8fa4d6a848a83b45315e3f2a3ec3e1c42bb1089bcf20b8f79465a28b5c4da46cd542a87e197eef214a8bc34de2a0c1b49a6feea432fcdb4a995aaba8f9766e612dcbf97e9e042905f446436991ccd0eab1b9b468d83fb4556c21ebfd7159a0c7f49aa41b0b5c2a0522c3c33616d19a5d8557bd1707b2b69bf1a37e331b5680a66da6a2fd9a13dcccbc058bf6a5dcf3222fb6dc57624bf7453a64991e630e6d6961b5d841e952ba5d7173d0e1b1a07)
(br 154
(pk 7 23 0x3bc63a27cab5f21edc8b44d1dd904de17b7e4b2fe69b2cf2630861e05ae8bf7caf8cfc4b20f796bfe63952afa7d4953f2590c0f23a1ed4d7ef8fd79a60fac9a3e51881ebf33d0eee8fc6cb89e874b8d8369737)
(br 194
(br 172
(pk 9 26 0x10db82ed7459a23e615dda1d96d3451f8bdab6f4ad1bcaf3bdf35e8bd33b95d5118dc868a3f6f5c62bd0da55657d1b4cd98705d843cc1acdd4579f3157c95abc44234c20d0f1bfbe4ad77f5516ac95dae8aab9712e0f03c8e4d0d6133ef09aacad3468c7cf06ea8ad745d07c8e9c631ed0ab4c0747cd64d77a2c9e8a1b5ecada2ab6f55961507caef936c9703c0b975795ee36baaf69155c5d7695616d2340f45e8cdb166d3cbe42a37559447e1aaca2e4b4c3f38d4a8b0dc12bc361c11d0fc13f36981f96971ce2dae71d7906c7b3cac815ac82e3e63fa5dbeea57de2f95595a8b6bcb205d0e02abcde2bf2fe6295ade95d164912935bd43bbf4c577911c5429d39643fe122f2e1bb688bb43faa09bdf174449af2db45c53a145197aa15268ddbd614f178d7b64171e50c936e668745ab2ead188547576a1b)
(pk 8 27 0x184824d0ad6e00e0f2b40b1a01ce3b730cba83d100e01d764d5b8563603d069da7de05f1103c1595871d0abd17f07568aca039830f3586c9a1f8c2e1e134755a8f856078c660c9a874e782ac7d79a215a1e15d7d59de77b8cc8a498302cb25593c3541f6247641193225de196e1b6335e96433874620b124d0ac9e6c82a5955104b45c75d40bc44ace89f8561fa124a8cdca302f6acb0d778db16becae2ff6e17c6719bacb5e20ab2fb1692d8c7ae398be45fcc8a3346dd5aacbbc15b16248c7181fa2594fcc8ef417759ef1b30c464107b4955de570feb258edc4c47152ea0a1f68e7e0b57f5943632564ef8eb8c71aa87a962d0af0978de828dcb5de36b9762d5642a7f))
(br 210
(pk 7 27 0x10c0750f6b9f68e995e225e47c8d840f279ac2bc34ab06d2a0c1d5166b2b8f4964d19498562d1bb5e942361618bd5a22e6407778563769b1129cbc554f23a8220fae561b5c5a1723ec22f7d8dd788ed745a322ab8e3b05a0777e8b7a6f)
(br 198
(br 180
(pk 8 24 0x5e1729cadb56591d0e6d239939f269733144692655d334c1702e1e1ae301f888565168ae4cf1fdea8f9247bfe60a21773dde470f18bc99e4143195385d429ac2631a591f81755367bc6e0ac172f613ecad77bc72f463506370ac76e7a947f411f65ffe6b91889e9e4c27ed3334b99ee31c6626d0f03a03e333d49191c302eaa1f9788e8267c998653bbd46b28c6c360faddcf0f5c9050e2e8b05656a8302ec54e477d2794e846361955565d85d72ef01c31b8d5fc71a087972a701e177e67184c7ab1e56aad88a5977c7c41a3358f891da2c1a29ea3f656a0c2b0982eb547d2c97f54552d2548bb8c7a038dc5a8f9ac5e2b68500e95c25bfd691b)
(pk 9 27 0x31c7d5647ce53c96ac89f48f9cbf26938ec78729fc7180ee23e3fe7500eeb1f5fca30e352ab61abfda8df63c71b22e0c6519a0c2591274a7b7bbc9a431fe3e378ab45f1075056ba779bf4cdb572a21a091f56916c1853de13d9be8c6fb2091c2aa0d5656a1c71951b0ad238adfbb5de58f0ea49318c18d109ca1518c7b7c7c8a431b0e5252690e0710d24bdab30cc19bc9ae79912b5f68c2ac86de3fca990f3bc1e2fe732d55c675c1bc9aab569f15eb484c7f38c6fafe1e15d71f067e07978de390f111bd911c7852cdd55db1e82a31a90eb0d16fb1bc0eb2a5915f44cb2b8d56d238df407c27c4b49e37994a83d6e1b0bb4168ac7b2b254071b5592483a4ad2692b8601c8271a4879560f26b2b616995a8ac4abf81d52af8b2b6077690bdd495625f10addec3211f92ce365692b555a59133711eb2a3a1be5957f55e94e39b70c4b47436071bd6ae330fec37898f547a24a96c7c2a5e3b))
(pk 6 25 0x6fe5ec360a29acde3b2b5c60b0787101dc78d65a1df68b36a192a1b7238cdec4ef38c2e26ab92a38c688c631a83da6871da94de4321c55f6c3c211ae6dcc21f5997b8d540be9)))))))
(br 169
(br 137
(pk 8 30 0x539e47d5ec938b87e7ab56617e98728ba3c1618f0b5cf5062f5aafd8ea6fbdbfdf16419f345d9784936b2d62f541d8cfd566650d43d5ed156acc0adc4782d6e8ab5971a72684933d88300f74017b2513c2b8b0545e231a3abdd05b832675508eabc82c695ef63cd07c20c67fe3cbfc427a4a21d3bf92a387aeabba9323ddf61d05bfe5c23c5de5009dbfc8420edcc91710e6d1f4e8bc063ed4868e17b78c90bbaa0fb2b3106361f546b495e20c1a4a0d971aced4c9b65831e3d69ad5a2af5b82d2a6b87)
(br 127
(pk 8 29 0x57bba7a99eb293c6ed2c4a4f05b9ef209bdb4993aa1909a2f756ad205bddf8f28e3f0dbfd6e04b170f6ec67a3a3a4ead2d79712ef736641e98cf16659dd659923adc32a24d691da6c69961a3d88ccbe24769a6da654ed84d5b695cae28b6992ec24a33a09e4166b658cae7834fc9e9b19eff0d1fa9d5b694da386fca5385e6bb6c059722665152a1a31bbe1b7f803e6f8ecf6de8b67147b63f0cd3b2d36d35ae08a7cb0ccb84d1e1aabd3ad2baab6511d975cb0db5cc4351482845eac905a68b609bcce4f65b0eb83195b9101f3e63f4d83d5d5c20b7b352d6c8a3170dbfcd3b890a5d6acc350c937860b3fcf4268f87)
(br 122
(br 178
(pk 9 31 0x3ca1d0b99ebc5f22d442934de232b45d5f9fcc78c1ada8a7e578fcca196f84393b7054966638ec82a5db9a32247537b2b3135be50e9ec9a2316ed7d96adf519ae8e61dd85a34085658fab5de447b7cc89d526dd8b42afb3db2edc1da1920710bebcb8de323f5d8ad05e6f0c6f8824d3226fa71c9d7449d9716be2158ba2fe25c2f5d09c74dd79b30ebcc34eaf44637950553a24a59d91e1fa75b247b3ac8d96ec7e4d965aeafe6ca76ba6daf02ec6e46b337c8bafb51b0a54dad13f4eb5cbc495f98c5d3062f2b42b70d72b2cd641178bb6e3223378d632a361864649dbaa35d0c5fdf109ca95d9b12d0417f3b1748c5fa22d671dbe32cf623ed75431e0ae31ec34b87664475d9f6b6c5d9b88faf5e0bd1ca9518d3aacbcb3a8bc7fa22ed5921d0ad74d74d65b0447844b2111743b73ab6a12fecfc43a9b6f9b65479a35644da2e766d6b921d8d0e5ed96321fb6b2cd60aa56ddf66fa38ead78ba461ebed172186da38ca289091ccade5c58d1c3576170f)
(pk 9 29 0x5a0f15d37d2ddb6091e8eab26d1339a5f98daadcb75ab78b4b7619b88cbc41c23798dcab608c7d85d2ce6b48dc7e25a3d1f099ea05ed4bc3731ab63491905861e4751f1be17098586b0bb49051f0176b30dbede337b44f52ecbcd22f0fc44c330616af56a2ecdc272c8dea5a3e371089a985e118c66f87b64db861beecde45cf8d63099b74b06dc6217ad70da61187df9a4c30be10c62763a4d21b0cbd11924543c5a07c7d38e9640f53754d95a92cbd61a3e9c729ed56cc4d6c372210b50fda23fdbe22ea995bc22f6882e18f488fa6359eadd27af5e01fb4d24a8791e651faf79417311eab26f94e5c371688bc50b64e49be476588ba55b5fe10b46877b4c330c2ec4477498b0f642f1afe5a6f37c87ca017ae8ac5d6d7c9bd2ca555e5ec7cda5bc7c6f6dafd70d4616fa4e91d9be5daeae788c633f0c65b65daea5d358766e15f286bd56bb65e3a4c86bf1be17ac95ead08fc32f02e6d36a4db908d46e5dd786b48334a3ab2c37f5d5b471afcab91bf842db1b976b9450daf4a858791722e1e7551ccc353049749a46fb4d66b607a4dac37f4b12ea62b533d91acccbe8c10ebf69b7cadd85acd1731979b))
(br 112
(pk 9 24 0x19dbb0df68557e436739ae7b124d119be31fd8ce2645d6efbcb3e2d6c26093aa4c8f0b48fd519d0c6ee786b07fc48c797a8546701ecf6e6f9de185a32f0d0d5fc6536f548e67f9447219beae969beaca1cb6c63358dc26efaba966dc47af25b9ede0ef0c0791c0b8d43e8bbebf3ecc3d1ae9f72c8ea83f0f3a95febcfbb72bf9ad2bb44adf91e43e0d9c231d9bed75fe1972bc2c9d03e54c3a3ff15ac3790a41ad95b33bfc3b42c42f5782dcf68a5dfea62086f5eb8e62acbca4d11d4dfe05e5978cb6cd1217fb32bcc66dc3199be467f9d9ffdf12f5ff7a4d22d2ea2396a2e3343438ce8f7976885590975fae6be1f546f3696a68d6756ffecefe612d152bc26163393b5e82693365b7a375642a7b7968cf2919af5b0a3bf7c50ede4376d963767520bede5178b5c176f4eb052cbec1eaeabc46cf6e16b125c1ecb53b9)
(pk 8 25 0xa3210b5ddab29652aa321cdbbe879228343bb2bff1e18af42d6496721c2c6705ed08bed4f18c6caf6d9715e6ecb4cf24376e186a66baf33eb887b7a33ca624fac95f177224b047e3ef8d09bb4fb94b86da26fb094d752b43ca37958572b4517299be9718c8f33843b923cf69725ed447bf3698682c76153143966b1542aca7467bf0d9f1c36945b5ee5df656c49f6d246ad8eca6af3709286caf2b2da419785cb599128f0c820bd7986b751ecbca97565166f86cb73710918843ddfe79827a499301e2583d0b5d961ac20bd789e5bcd8c6c2ea9688c661a3888d597e36737c7a9773c5e932989826c3ff)))))
(br 190
(pk 0 0 0x0)
(br 172
(br 134
(pk 9 30 0x1f14a83aa94ae389de848f1debd0b086ccd6de77918bd16e137a658d7b55bb1e8f83dde2d0d65497b7018e2faa2da67b23f861bf4357bfd9f6278587131b0f547be1151974a790b5dea5cf7748fb5eea56889d42de383ca2ee99e293f73cf24712a194ac31b91deca5026db70aa16dacb079e5470157c59f4870e6d38ce6909f98d3dc34ef67f6528e3078ddefb4856e2ddad0d0e7b0d7dc501b176abc6af73eaf4fa84c4e236d8d555155e4e9be130c55047789a1a66d1293f1f798cd737da0dc2f086f3715359171afbc8c956952b4c6aef507d5c332195f166f955c72dc2ed17d887dd41f0a9af0efc6b1f3c21acf70b6d175f60f37ef3e32a623bc5a6ea0fbaa38b68086a2ff4564b41ec237c312a5eed11ac78e5174efbfa0cc2fb1cadd15162a5f8172d31816af361df36ea9de520f0b23ddd3df681c4a71e21e5a5db5087943568f9b132d9e4bfd8840c7e33d8950c3996318d199c41a2947d332da6554f53)
(br 198
(br 152
(pk 9 30 0x1ae19288e249d223d2b4cf69b5aade9c1ed6331b7bb6d327ad50ecc3180b5b99bf1ee493cc516871c7dca7379347a85a1d636893c071c431ca9a8258c6de7949331a2c898bd42eb445acea65119921ed44c5f89a751f0f6925fc6aed924cb4e7cef4b1eb91f871ca75eab8cc85de97551dd32a5d0ecf1f9b49cc683cc4f60758756ff4e5557f2787b3284676aedadc95874581724c3a6d88e58ce613196f2abe4f7795b99a1c134f3bd8a2cca108dba71e323c65490fcdbddbc13127a1d16cf0651e1b2fb437ade85f23781c0662d31195dac4a87b45f8df2026b671de974386a95b5bdff319deccd2a01bf2543c33026b4afc94e0c77e1ea0c04d6de8e556c5a9d8e9b75c0cb6329edfc17b4a50e9745998ae927cc5a870d13278c41fa67b81119af49f9aeef3d9aeef133335b499c5d4e88f086223fa76be2deb76e7816669dae791cd4a2d2ea0d0ef918b59754baa99a183456bdb4b4456a93314f177bb641ed27b16f4ed37b99e7aa49214c4ba9936995166663616f2fd3c6b078692cf6230b03da50c0f67a3)
(br 116
(pk 7 15 0x739895c196bee359a8e235fd492568c03858437a9b42cc83b24fca50b00e6a3599cc85d6445ab3de44db582146b27578c089b4b4114a2a1a3e306435f98810b87824a8c8d582ee80e19521a87e78f93aa076b3dc54797b69334f)
(br 179
(pk 8 29 0x3aa3f36d38c68a1577d2e6d3f809cda6d1bfb57f98a7db825fbd50e214336d8cef9ca1a76a3955cd6de5a9bc3f3197ab1bbe8f0ca3da2855df3e6e79cc05a64bb5438e56781efb0d58c8763c5a8282cb5a73983e3e474d9454343b4cfc6de663fb78c2eb0e9466262f46fd369bdde5a688328b4c6d127b06fc5f98df456af4cede5f8b56e0b1c55ffc71bc1ed2bf2f4bf91472863abf587df0b414c88a2d5a97c6976cb0d0c053f0144c2b84522134c9d31b3b52586bec05c269b59868ed22db43183d153)
(br 197
(br 44
(pk 7 19 0x9d5184f3f050fc27a1a7bf0156d8fbe37c418f56946de61872d39910c43a7ed93a5f991326c4cceba8cdf80a955b6645cf0b6e9dcf6785b72eedf54bad192e05dd4f558ddb568ce87de30d0ca76f1f886ce9b923bd6dfd14e7ea68f9ee2327bbab50290be9246567adc7e533bd7efa86450277b3995c3a3eaa52be3df)
(pk 9 22 0xd25e8c4c6674d978c4b690bb4b1d0c6a62f51d394433f8878603ae1a963e29e3a32de693e62e17f8e94c2b7e1f872644c4b2db174de516f19f65fb798c0726854ba8287226099b618d4d2a21a4daf78b6caef7fd1bcb7b52d59e47a9416c3a33ec7e1ebf64d3186fc62e77a195d47cadc310c15f43ef8d3b95fc896435317af67785fe2f467ba8c55a4b71192c32aded59c92259bd9e876980eba4bd013f73ca36d430d658f8c770cd2a621cd8e54253ad4aab701209bd968719133bccad2a5fd0e0380d17018e9b7e2de855094e02779f1863c329e7daa9df2572b51d2873a5438690cab8645c061a4d05bed4bf37e2880c34f61577896ce431de4625278db37fd98817f4faa7d5d90cfbb0654933c7f4e0b50653b2e8c2afabc67c4cb15c30dfbbd330ed5df47c39ec80899b467737d2db0aa3e474311dc3532c7ad5dd09b0dbd0290b76efa38e2b6280a3ed355c13499c2fe0515314ebb610cc191e9cce021962b4c352ecf1837e5e37c5f2622f1b077502c876905699eab7391b243ba9919e51dd4bf6d0505e5892baa5c829d3196db794aaa18cc362a628e94bd11b7a8f96a5fce51bdb51730639538e1a2609fdc83))
(pk 8 23 0x2fc87437eeaa9575f92ff4d465323a90c41f23c2bf780df243a778992b4192b4a5d7e247d54d34799dbc4769c8f090652a906a0c8260c0a025d15f7a2f4b402df97ad67e368a55863fa8360fbe277fc9ca1690dbd30653fa7c95c6309b0d753066b706328cb0bebe27d2eb10c613028638fb0c54a31cd0eef89f31bf4c7e05bf30611cc810cb3dbd1ca6b17a6b26b7a5a62454312fe8639b3bd4c8faff0cf715c1)))))
(br 110
(br 154
(pk 6 18 0x13ba23295ad70590d845d4d9f2aad2666b1aef66e3077e53d744256b32f596f6338775bf948d7a71a26e111e6c5b70771983a61626b2af79afdf)
(br 178
(pk 8 31 0x1bb0aa54846ef93f35a9a8f56f3b60e8c1e41a2d1402cf1dbf2ed0d3130e7439e8eb845f2e8bdd5a36c51aa1833dc7f97448f1bda2f5321922dbb76dae2adaa76443f37ab8cff1c3f1aa9cad345ea32432bb8cf2f7c1e6188e65810799eb503a77b8df28adaa527469b58a2cfcf28170f6edf6a502bd4ad2b8cbbe3b716c3613ca2a7d879c6dda6d0eba0650c55ae45520c7121cf7f8d4e60d6ada57b71d5da4d45b083cf5192b82b5dbf)
(pk 9 31 0x1f9a6c2fe9c4bde135757132aa95f55bdd97e6ec318cc33072c9bb645e39de5db953a8fbbe4d89bef3bf086a678c86fc7764ded16bdf59377860aef54aadbe82ff7eaf5d0f652662fecb76c261a8bbb7d4781f0770f702665ef7ac7803deda5e33e772868e253fe30dc2652165750d5fc376b7181b8db06f6a7e4317f2bb6afcbc737de553e62bb3d752572b306319de0ac3c44570c803bb78fcd5c57f89848ee52680ecd9c61bfd030fcc690f183a54eb788c9a9bbf055ef593aaaedafacea07a3c0f71e41871cd99ec326c153aa57d56c8f2b9835e20a95def57f05cbabf365a55f4e303d1e60cfa02b062361ab65703b94b5964f9ab437fb9f6024aab66e7bd39f44fbfca7b8cb681563d6a3fb3a98377d958ca12a6ed2152af7d762c01b57d8d6a7ef0aa2c6dbe8ba7cd881fd384d86156418c645dd87ebd009a81766005ecd42aeea2bd4157d875fcd90ceac595d32ef99e5a058096a3f94ed458c8b49bae2ffdc642d0ad6595ab6d29d47c3e2074a92cbc637029abdc9bf92a8c62347ccf56fbcc31a3bebade56b68c1bbe2cf2b13bf5c7f675d1)))
(br 154
(pk 5 15 0xaebbd880d4ecace55fbe462bd4b22123afd9936cb0f693f21a8cad)
(br 102
(br 194
(pk 8 23 0x38c71072de5185dec9df76183cd603dbc54c34b25577ec9bd2b80c350772384e6c3f9a5c75fc6f1edc7a27783c6361a085d6286b4c71015ca95ae9ac1e56b7ac320de21bd83d71f9983233bcef575362d06d29cd5925764724f7b359edb4f5565bc714921b2d15a6a54d80b835066bd21b66d86721e366ba2a3e469d41854d64d0158f619081d3debe086792bab4406539541fde3901290e23596fb196131199ca586f6389acf9993762a49f722ed3e44aa7cdb4a47215017bb2bd90c83a21ddee8c49aea19b487af171bcd72bcb3df)
(pk 8 29 0x1e558c2ef215a4bd51cd978c631fd867abc737684356f38d9d40ea74c1884ae5ab45a5bd623734988546d674a8780b879068c6e05fe81f172b8999cd63768855f65e9480b4c6f6d76c6abf8cea7099acfc3fb5377e39eacbef1c70f366195d830fcc4af3b5d0dc05d631b8ba0f3e7e567576c636097b36ad01fee5ab123a91d8b9a4b49b3715a166903e6f26cd49b2b55b4aaf137ab3f6618a8ceaca74c7450cd9ef85a065bc2ea57cf95b2f1cad26aba871fb0cae718da676f1b908676f18d866b5a90c91fb7acb7c80a1c6f21d319f642dfb34b76d915054cea36d8bcd8e360c77ab856742b5de3785d86424b2b9873a236776d04f2f7e5947c6f1e4a4cb44f68b9f27e0f439b50c7fd7))
(pk 9 26 0x2742a860b4029d32ef45b4989df4600ddfc7b79aab56719c6b694ea8df23dcdc5372785c45d759e0f50de57ca1758f5d55d27ad462db68645b3d172156b4c9d13b46f64df78e321e0c418b063ef0c78ad389bbfb22d362326b580305b793bbd7c9acad8b817d2698adf9df1f0c7aa131fd0e1a69eed5934d5b317189f240b82b7e1ad305b4ab6847546ef292318566cea95fdc79d41b366bdafb511369c4012d053bd0cede1d194026a16c93984324548a250988c0586e0cf991ca5ea09e59db67863d302f3a0ab228ff9438fca7aad4171652a2e318bd2d317c82e5fb592b5b16db0d7502a3aadbe41e628216975f4622d719f4dd3a60c7d1716ada58de3ad106f274df8c2f487360a1a0201c546506f1df70dd046d38ccc6f1d35855968b0d0755b601fa43a56d88fe8f95463ef0ef037e1ffe4729acc55cef3dcdc37152119437923f8b4414b0fe03ce868e30d43d3a52ee99e2d0dda01e17da256f181e0434d6374e8fed10a90ee906bbc962d7e305c6321b0c3a8a707a1ed51661c935854070d01f25df41f6237bb69439ce80ab9a42aef07dfb3d74fc0599451fb3a9bc306f3f11fda6870331733bcb9863021fe91def2855bd7))))))
(br 154
(pk 0 0 0x0)
(br 97
(pk 0 0 0x0)
(br 173
(br 62
(br 78
(pk 6 21 0x7a96d8b6dc68fb18f17d38dd2653cb93c37791bead80add6523c9e0bbd9f988f0386e6c1323358379b218c829f554fbdf)
(br 178
(pk 8 25 0x6337c026137b5d4d1bf36644d70b9f87e764d872a69a98405de17404cf4921a76baaa38cc89b3f150767fa41ece36b8d297bb6aca4345b2d26352a9f8ce187e325b63d02a2d96fb23009deaade0abf1ae551b2d5d256947afd9340a9ecba9c72f1a4dae31d39a55d3b1bda66cb88c81255c6232adb8661a1737dee4d0fdc637a3a4db40e619476e60ca3934596eaa6780fdf5745d11a6c6337ccf594087a640afb2882786256d00c54992a43af8a2bbc762ad224df17b01c3404036523d3635b7cf7a709b782a021ada2338d3693b722b6a4dde3d5534adc195bb7f0fbf2e538c833a52546951b817e2451e994b7ef8df9c722aa91eae8fcd22a026b8566c6f038052c57fdeb0dc6232f)
(pk 8 37 0x186fac206926cc82a315b1a7e8856971ac635456987f5fdcf658c63d586951a38b76498a7e4765a5df5c1b6bdc6fe934de2494a8debf8ccd4976f1be411bcc6c30c6c47c636dbbb736eb8df274e1bef6fb4558daeafe12b7978514b91c6b056e6f7d4728b19c569b7652519a97c637cc6e7b2c5e17185b56e8af76977b8c6cc231a5d6e5bd39886fde3393698bc0e0b749e1a4a296da2177a23d8a2c8a36d371b2cc20758d3c0fe9cdec55d6ba5c728e52a2f6594f260d49de998d44cac8a793a4566c23e3682a737c9b31b0df6c448c04da7355b6d745a2b2d6e1e69d6e6ff70d82f36130d1947a09d06658a87e5e040bb58c9f554e7f7cde9bead86c171bf0c5e00dca4db78f5a693039869e60c86013186361918cba71505b75fe9cba6b36f7c43551905)))
(br 69
(br 178
(pk 8 23 0x1178dfd39dfae8b619c6ef84b020bb1d7440856f0c8d610a644f6a330e9c2ee9c46552f10e92664aa729dea33d8e547516f8b5cd67c70ebc33c0a8ddeb549a2c17219ac027171805f1008d22809dbbc5e6bae83287407bef224dc790ddf38de4f19df57a9caf026a3780af6da1acb1e7be071546a0d388471a5b67a8e5dd194069b3d80e3cc51ab2cef8b0253915c7b4dd9c7467e538690d25b293458a8d702251a97e3782e1b6a28c34eaa930176f0380bde019bdf149945b46ad624c17be1597)
(pk 9 30 0x2b262312f7d2bcc638d78cf8adb54832bebfa8cd33705986d60dfb8d603de30bbc166b475a646621a33da070986212b5d7a95f177aa81baf175845e37698c9ac146268d7ef46d6b7d01619547f029bede0d8fbaf552fe6d3ee4d862e90471129914b22fee7bdcfb6f983e36d901aaa2ebc05e3cfb4f3e20724dec0302a3ef84634c8cbd56d63c82316451f7d4977d784c23c35754661829d92e793be1580615bed848d5436358100bd9dd038360b809d8cfbc5dcadf87b2ed2a8eae577a947643498cdbd7e35eeca5c318ae51dbbfeebcf8cb815bd5669cad9af5c2b6ded11d9f11dbbdc6bf0bc6dcf3706c0e33cb37c3404a76d19810d007ed0601fb0cfe9792a3b56f5c238dbed4e4393490359d1e19de3bd99bb7aefe2fefb528edf5ae03a67c45fd25f6c43b1ab5d2eda2625d261b4e62f724cfcde82b6417458cc6c3b0201f697e5fdaea331cd803023715))
(br 180
(pk 0 0 0x0)
(br 222
(pk 0 0 0x0)
(br 90
(pk 9 23 0x577a6f7f9d7a3e3ee1f7c7e01ed4e36f19df12ce9af55155499b6beb2d247edebbe5ed3370bd2fb8e57ab74aef0c3bf49f7c2f21aa8827e6f05017afc224cfa9371b305d96d32fe3ab701610d1569421c5dabbc6c67562d3306021ad832aad40ac36f615bd3882fa76186360ad357f11d05cf474055b1755d19564c605dbf3f186bcdf17d39bb9214f5d23ae28b2f1a29fb8ca75f80e6e01578a8df2082e8b38dbcc3b28071e69d0c309f80854a747d74866f658bdae78cb1a79652498c8653eb854fa06dc71adda6155c7619a64b2c9f2601eca38b8fda5e317f279be5b6d318c4a510e51df44f52b701369c6346cd2dacb0d80e173624b7b4a3a60d84df2a9166c9b624d81349557298df8070c2a678f44c02008da71b55e8ae3de4aa2eb79ae2a010ba4c5c5e7be1c44ea062c01ebdb4793b36fb8543404f64ea641fd3805e4dec57187606e921d7b84b2493a76f1ca4d26f7a29e55144b4a519a94e071bc3407da18dc649a4abc07ef94eaa5281b767)
(pk 8 26 0x1c602623194e86d235e9cc4c3a42a53a2aca7b29de5bc0596314329cc75e36dbfb8d10a395bb7d8d334a9ee042a9365e186b8d4e53c527abdf6275b512b5db403a596010b198089b7e6c43550d4ca6783f9bc7686647a09854c41765a2b4d6357f3782c6e38da46f3b7f64f49904cbdc26667b65868670c3f258de6769f66205b3696593d26395ef4e1c66f3619d393c6665619ed968a3577c06d42b5e5e178a66df4e7b0a6e1c0455cb0d322ef1b0c626d046cd662ef61a9d148744ada1a328f465df0386bbdfd3776a257d81413a706ed195267e64da199e1b1e8c986ab2e1a5bd2e6472a6c1b86d70a9ae935ad3835c61bc6f05970a8f1bd9365e0cbcad52fdf0715394e719ec553b57c50abdc6bbd693f3be0767))))))
(pk 8 29 0x6d1ad2d0ea0df5619da8c0a158bfbe2338ec570ba318281283ff500b31fc476b1be8235879875b30e4c3eccccf5e3fa19b86e4118db912b52c9999cafb437d9e4825079923a9ff6388c3c44826fc5d96458713a810dd9b7222ed86419640557af10d9c6720d64674bc592cdbaa805e7b2cc34145a2adc4d021a360564b0cdeeabb55fd1661810d9aebdf50de1c37e81bf82644aa41790bb26ce97d237c1f47df1ae6c12bb4fe158de6d5d4bb0595b8c47c56ebdf1379b6561aa306f9fe6c1f874e1ae55498ca410cb2c0805a4712adba8d9df49ead83d75eff943703)))))))))
(br 97
(br 216
(br 165
(br 204
(pk 8 38 0x24ccf4b22f04864f487e721948e41357491fce74b6739d98064b62afeae9beeb3bc674b4aa74bb054dcc49e17f5d781709d580e9754091be5e434efd6116e79178259cad33da666c157f5caae9be4b9e5a64f61af255a652be49b981cfaab7585896e356c19dcdf53223dbb9c9e254e9885dfa0f5e49e0b679f6b675d582f7cc08aebb183ed71fd3a5d86e913141c9e887c856c72772b0dfa132babc7203507c9d5d97c6e7d62bf719a43975cbb33e10ceeb5f29331ca3955ab727fc25dc7fe67a2bbc72924373b76ad8ca0b8f4bf773e99cae33df0065eab5dc3c05d0c67133eaae5d887d69231b1117d2e96030ce965dbad88df96ff4fa1602c201eef4e1b0f29790c5dfaeb53)
(br 213
(br 60
(pk 8 28 0x12ea6a30e3d60b0cce32bcafa8a62605cb94991a648d9873213b701c320ba73fe28f975ff8d743b71783d8210fae4bbc0b534517f01d4f2a2db5d8a632d949289cd099497671a1d4ecc5f7def8662db41dcc9eb05df5dd3c8a45bf0ca7a8e4994c72aee5f317d17bbfa657f11bca9716d94c07ff5dc03b38678f0cf7c68a62fca671ebbbc5e0f12a2e652453d21cbdf2edbe1ea1c0832de983fff7e19533fd8ae508dbe7ffd2fcbc0fefaef7514d174549a49b26582cf)
(pk 9 26 0xfc67f5c6c3aa14927a04a1837bc674e4501d2c1b2e06a945470a67d71b31c41e7d1a92ef86f4c29eb8129db24345669d64a6195e5d9baefbeb341e0891c66813648f2cfad735c71d92b4728f9c935cbf9aece77ff35de5fb5cce71c5dd506b345d9f4fd4ecc6eb4dfec153274ce0712bae68b30accd611199c110201ce3c6898f3253497790d267a69373fc4649b7417019c636497def8912dffce3cf4319ca7dbb99c4b039fea67deff5b986b499438fd7104b4cd3f487678e38b8961a07334337acf4323565a19d66e259a7fe49563fcca1b4d99fe327d71b11f5ef1b0e2668b85d0399aef03fade5053ffaeeb01b4c2b6eb45854c6bfdbb9a67dd2ab1297695315f9a5aea6b73ea5a29cd35e5c09fed719e3dd2f1cbf6f998df01dba49ef07bf6ee2ca7ec204431b23007eb29847aec243a71fe1fdf0b))
(br 176
(pk 5 13 0x33c0b39277e4f5bbfdd54901d5e1b558d40399)
(br 222
(pk 8 27 0xfaa1c359c4aaf177de9d56c07150f526bf2eda7ac7e0d09a2a44af7b5dc460f2fc6c0467192ec27fe1957a5867d2ff0793a9671c91c60b83cdf1fafd77019762f374ad1cabc3d1a53813de115ffea60ccbe7e466ee9864466bff9fed2136e8a5763759835fe43038436e98afd9e6ec37f760f32137d4ceacb28d8ddbb8bebbd39fea61e9fea6042c09b34519e3473038546a176342629ef0fe934f1c854f48acd12ca42c4b3392374475b1dfd64a5fbea7301dae665fa586dec5d8f5d61e33d31ec6a9521a4da63f33ab0f409fea7d5)
(pk 8 23 0xd3d2671a6b38cbf0306a77e9af2a33ddc5b91bac3c3d34e4c0e2eff4562ef8747fc2063f83de6a4c86eb0a8052ce300f480ea70b0e30b5ba4a9cd7675680f37c8f2b2fc03675bf7806a6759ac56fd1938d144ad3691183c03b4c7a93fe150959c330b5b94e4c718d96e725e3bf8d218c6ad8dd531f86761d1ca5e046e9c77e0f068f4041f771874fca7a65dd7ed7691b3e8071af7ee349349180b2c26dd14c3cfa5303f5e9c2c338dcf5141e931919c736e80df817f48a861bb712ba4730ac1582146b4719d906159754e4f6e9a50d5b07baabb88e0715c086c563a17d9c9118c05258884c96afec2339fa5930eee3d0d81ea78211d406cac46dd0179a5683d5b0daef5662af)))))
(br 166
(br 105
(pk 8 26 0x33719e84d7e35f4917fbfe63ad599cc98eb9623a982f3219f9c349bdd7115f2671b8f02b2c7d1bbfd1f6bfcb49e8bfabb72adae111994d57bde708b95f9d6eef05c984ccc466708fe73d92099cccf339c9febf56851ab5f98eaff08f9dde8f94fad25715b9c667551e51f77f7bbbce36bcb9b267b2cf2f74929bd84a478f50e7325ae2f74badcce7b0387c75d862e9c65537cce47a5d6e69fbf34e34abfadeefa1066cf3b2df517d54d9c32b472a7519c6bb99dde862a9d6e31fc730392dee356dcd32433dce1c932791e2333cf6fad34e69cb156ae29ce551b)
(br 195
(pk 8 26 0x87d63d9baffad840aa0c6b3acc97ece6e51c7f496e96b89a4245fe97ba8c963f8e52b5de155f0bffc01992e91f57087a48c119960c23ad95fc87f41521eb9de53b5efdbe17925a243d2ef5caa313c14252eab61791972fd5c4fa12936bb3c4bd5b5d4c3e2bb56f5da4cb4f11bdc2a797c99d8625559f6dd1456d63d5faeabbf2ff4c097eef2feacbf3733b4d541775c6c571951be4d5497d18db6c6a3acf58667a79777b1296f14353d84c2cf96f9fe867dd275aa80a5c6e0d1b25437a6e3)
(br 213
(pk 9 26 0x69758340e71bfc4a6fe550e7969319d9046c2bf3c9bfa5c08cb7f9c6372abe9ef7f32d15ee93611b39d3cd1ab1de6beae19a253d30c9af56f73980587f4eaf58cf75965f2a5c071a7fe91d797b2d3450e666bbeb6c30dd9da5d77e55a2a18e6ab69aa9ae935ca5361618cdab7b8de1d0bcef021e46303ae9335eacbff913cdd144feb698ceaa190387a03a48a875e0f4097a232b56539a9721bfcd265a6257b97f14df1b955b36e516ee1cab08827ee4992aca8b209754e673a924d9e45e5cae8a19a335d1c73a7144bf24fff65995b69ef35df4084a020390ce32aa9cf47c991ae78c65934537ccf4f126fcc6aab129e5150ea37d2ae9b544ac995cbb12c7a4301c4675764ab8bbbcbff72eccb2c93d330a1cff61436649b2d9e6bb7c57118d828eb99533ae8c232ba28d5849666bdc08cf23ea6eb38ceb11b06b7698f9d738d0fe866d32f550b)
(pk 9 24 0xcc9238e4355d3d33a29ff2643119ec2acb010075eb65513aa4eacd76f88a6ed71b6997e21fac6ead95dee13d2ff0c90c7f1788a6f7eff1281c5f80ecb8eb3c45430d5591948ef373befd2ac25591bfd830dc5e68d790dc61a75cccc80e357ba8d24a4aad36f8cc359655558d80858161e81dfe1595d862f2aa98a6010b9c660c87f460c08bad5e7a69233bf85c0207618ad371dfccd5fe9be056ad430bd35b5cbb9b80e882c065bb440e2e8d2ae75e88ddf8f78ceb057c454131c67aafaebb8562f37c462577b0dbc6fc637057af3a986a63cb5ca5fe0ba28dcdf3eec90ca61561896b6007a55ce375df832b11438562ad73580ce35dc6bb8d5a6b9ac4c5d056b653886e3fa65bbca604d7506ef17d7abab2b17a3ead80df5d7a4af6b91ce7eb05be9c66e3dbaccf238e88a2356aa9ae2547e6afaf7fa62abdcd7930e3d7571b73))))
(br 171
(br 178
(pk 9 25 0x220ec2262ff77b099df9ce5fbf36b19866fdcee0cd70e1fd22a328cb73f332971a0524c1a0d7e61150a6b7bd38a719d90d7fadf04a33dfbed968e58f25c6ddbb0d8a5f8fcedd825bb8de55dd1472a5649a4350ec3aff01ce688ccd23983d53329d6ee62faaa8508f2cb743b136d5a5c1bce7e30cfcd967301efc542f8d179ce2a19173c339f5caf245c66917ff82b7711e20a91fc8edebe596db68735a498bfc4a66a33f21d544bda30cdfceb7239484dfed271c9823d2ebc651797d771e4fc07493312b2ca5266b7bb6db68d69cf4322bcce89bd829520a49831fae26686f55306bf6b855de7fe1a54d7bb8be820d3fe71831f9569c1a0735c64ecef4571b3d56235e2645e6b0c0e35d748723be9c40aa35390e2a4a856156f30d882abe578cb68bd55dbb0d6fe6f41345866b559f95dff35fbe53a547e2b8a814d6ff6bf38762bf7d56aa01c2b55af14bbfddf6bddc158718a496b4b815c677cef814d6f9932f4051588d3a9505c8e7198e943)
(br 190
(pk 8 27 0x327d1ccafab7ba2dbfdd28f988e7866952bba181ec32960982879357a54e691d4c933d0f2e6cf0492932c7d2c347cad5dfca7956e524b1a079cf5cbb186bf32262ffd5a617f4b31e47947168c42abcf2bf3336b9458e6c81f26e66b24d3d771e74c53972570ce0d7f6e19052acf2adc4a864b5f84c25533833d359269fb4d115e70e61967cee8ad3330eefcbc07e89cfb585bc668dc72098a4c9edebaa6623faf862eeee19b6eefe4f4999baa0b6bb1cfc6112654bd3a5e9bc66fa42aa0d1f5ddaede0c8bdb7d9279044b512b9855ef1eac5f2bb5452bb364ec1edbdc5a2126e3a43c73a5b343bc321cd12f665b669ef43b5f94ccc9e8a67e41816b75f8fda28b2eaa5f896935e2bb9883d0d85826d66572eda61a07)
(pk 9 36 0x2fc8e4b324161983af5743beae37fdaf68bbd2a965e5e761119f6ee0efbfaf3c9791eff34aa5919e912fcfe5ebeabf9832088e9c7da7498c95db79dc2f49e983c8d5dfb31cebfaf11dbf67c38465defc1449e95597e0a9568a5977be8fa4777612a9c6f2b772e078bfe72f61118ec72a546ffa03ebd052cae2bbc903bc456e3952aff378eb1e9640a5e230b83bb700e7dc339d54d2e3034bc3d6f5e5b61782b8f4985403afd77ab14f775b8c64611a09e8c63b6f4cd95ac7a7572b5cc524c18dd4ed10aaace32ad06fd86ef02a552c9225f9eaee5dfe80f51df8fe465b8f571239c60f47cc1a5d7eded305d7cfabf02d552c94607d798db8afe7411881c46e3c173bfaea76ece31b35e3fe1b452a5cb85def285445fb77430557392ebcd667b7a8fbe9869c4b0386ddb88d3b9798318c61bf3f838efd465e3fb5c0777a54ae5eb08637eaab95f52ce220fe5e0a970db65afc8f6b976b9472a3ec36f41e319835f3eddc2325b0955a504fc1442d5605b7a35292bb5ccd5c58e475cacb18e08379ccda66932af891aeb0c0aa353)))
(br 176
(pk 7 22 0x767d7e876a6ea9d5791e5cd0ee48a64a49b784356c4697fa53553eb2eee12d96552390ccb5c8e65ce4f5b977efff44365e93d8ab2455250ded12ea629992aa1c32c11ca5ca6869237b9a5d86d98af2994f4a5c4629df917dabbc7467fe10d9c92580700ea7f5ab19aec4a1669b9833a52407398086e292fee20a92ba8c4305)
(br 192
(pk 7 28 0xf909f5e5d91d82ea80869f65d962eedd8e7544cae81e3eaffd939baec73aa26877c5a4f6153268abb84ff929d1eda494679d617cbe2fa5698ec8b48babc5aead8dd1f0780cfa5e4a8d97ca6ff2fd767633887feaf1952e9dd1e19ddfc864147d7e6ff3896433225a98962655154cee7179048c231b0965c250ce83d9ffda688edb6ef5673)
(br 78
(pk 8 32 0x71e7e8bf4de479f6bc82f70bc0e923232cbc533f493994a58462611dba9c535503cfe9738c9d35d98693cf6f939a6b02d255fa257b9e4a514672e55955bcd7bf0987ebfb74992ad303855bf33fe35ccc8f3f572aca57e2f2a9e4649d133d0db55b48c894aaf71fd9e08c0a5f597e904cd6b80df56ed96d287579a6fcff66532aa185e5591afd156ea30fdc6a77b894ae52d2555d84636150ca74bf5511bdcbb0d94a9ce337)
(pk 8 22 0x7a23451c61a66971fc8e279187f25d6ceffce3d8ecae4f053f19daa4973ed0f47f33c8f208f61b834e451f3d34bb79b2a7430075ebc32d9e531ed78f28e2381c6f69974ea9f8af37174a6c2637e3b1a60701738d61e29b7a5bca1f9277e929647b6e1dbca4f5f8d84baabab419761536eb8d921b49f9d9bcd92749d6ffa5db3154652714557349501611bf48992a2a98e156b84c1ed23383e7355b3149371a6a669aa877842a1b49bea0f25ff39d0dcf0e7b0d23a5c7e1daa90ff4d1738699b097f12f0ebfdb6ea984bbff098074b12691383325e855d5178076b7c53afb2a1abe8139e48d65517ed6704b26ff6147dae3fc4a4132193b333644af379caa037e0792bff244776486735ae8ffd23ab)))))))
(br 209
(br 166
(br 171
(pk 8 21 0xf56319557887647cccd4bd14435261b08defc955710c5755922f55d57ae384e569cc0a8fbbcae5f9bf3927e5ce66b74ee5e0ba3e3d172fc9b8c62aa1b0dc6249a956077790d789187f611793b9efd1566a870efbad90bdcc7b2b218c73190ef140a24b5df9779d33e900b7e5f85972e19df3b85fa2754e63c2e2334fd1c6d287731729e98c68d67e3871da9ddebc4bb0bb9301cbc2f1a572fc2c5423e6f56faa61b8d7a45ab8c5ff43717a3e912e3ca85eaa73306693b1554c2f23d3)
(br 152
(pk 7 28 0x1ec4ee1b3b7c99b78ddc731f367fa31ef88d69e5df762f198bd8e5a99eef733de3aa0c2f11b33bbdcc799e7373aecd26526cdc6726e9ccc16ff9d0c79b33ec8c7145989c9d19bbe32926dff6ee3c042b58968743bd2495706df26e4395c059cd7e8c6bf5790eaac3)
(pk 9 26 0x9b3b00e7b24c0336330397fe3136768ea7d46ff179a1aaa8c6bb8bb1db0d6cafcacaf1a4b28e82ee765673b580e556d506f344ac70a6cd9a1775b0300e1a02955dc03978a8a601ceff837f90be75418698fa437198ce74c71bbe27b19aeeac347c89de3c63fbdf9f0c54731e065f9d93a613b297b8feef4ab22151dad7eabf3998e523fbdd464b2ed157701bbf640b8104ebe2d454be1a66529b31c763757026c305c54b5575fa6c5d6d7c4c7d25f92d559c29a4cd98e66475f25d9d8bbd25523f5b77814d2ae34ddc5e6b01a6cc75ffb96db6bfca6f11a6aa01c2e274f56ef345d4aaeffe7f82fde7b00c68d636e70d6662f13e189dc205a51f096acfff75e2464ee279874d48fcba2a55a6735396da833dc6aa4358b95c0b9c32d48124e9c8b9e90cff678a752164538f9deb6c3b6b36648ce3a4df9a45389eeb66947ccd761785ef7d2023f90edcd26773abcc8d2cd273a79abc583e64417399ad5e3d5394ccf5dd5b2b88dfe6719b94ad9bfd)))
(br 165
(pk 9 29 0x10cc704db6d5e9da71bd24e60511b097bce4ee56614e98ffe45c0ceb6273c6863cebb117f94b2755c3dde523fd846576cb4ba497a73c38dc4610d2ece0675dc70bcbe9633baaaf1b9ad85fff23aa645e4b314977c4666b0d59de150564cd8bb638b7920a8f49f0e5db2cae970d99a35b5c31df32734db9e92b54399af61ecc2d7865717f6221343a48fe33992ac8c93df24ffc36cc45c5e2fef36ad36a62beb611f58fe0ea53337fa6fe8461747f7ffd2f4becac4be3fc52abba1c7304bf83aafde692c63b587abb15df5892e66ce4de89e6e18cff19f4cff22edf2d14d98e6b7e329878bb150275ad5de1a7fa5866a5b0a74cd4887df12d5cd9337b308105ecd4c57150393bfe48a77fcbc875a21b4a9bfe25e9820657078bec1bb91762fc629f35f217b0d3806d67c6bc1999a1b368bf466668bfb1c5df9abb8cf9c067d6b2b8c762afef1286a5df586f919eccd36037cdf9deeb3d99aee0337898c57731b0c6ee3)
(br 169
(br 151
(pk 7 22 0xebd931d99bdcf39c4d71539d6965fe991e320f9e5d6e0b1cf68f5863329723cfa96ff4e8d2fc971712ccb32d32aadceceb252545514eb33b512ea6ef855e383a86a292e354b02197b)
(br 171
(pk 8 21 0x1a882bf4e88255fa66979f587788542631883853a48a9c464bb9c3c5e0d4b6446ab58130f35b6854bf89d4b17ffa4384c977e0ada97eaace19ebe05504bdf4dc2f6236f3b9e66af16ec070755fbeddc73d78dd865fb38bd77ef847978dc7ede99b095f86626739eee5dc4d710597e3228f38d467a71059b0c268a463b2ee0a8799ed649df6ec3476b70583d26326388c372f7dd26953)
(pk 9 28 0x3f19b86cbe8f82c1e4119c557730fbe2fe4cd86f93ce25e1335f403d2619274b1017497c80e152b4f6da31bcb36cacc8b0b0d3683150d852e1d83aa3dfebf5c4cd2584d6a0220af9ceaace1b8d9fec317404c8ab77732b0d73fd00f484156e4da4fa07df2d5a4c63e6caa1e0579cc36f144eda4aa8a66133d9789b37334048253633a7d429fe2a656c3bc392f34072ac5c434b8a9f3847fe183caa038750e21b8a6c4a2efaef2749a42a7cc360f6143b954118714c0b9e5aa1dcf017b25ca68a67669285f183ddfc1f5f904c1f2f0d99e18ff19188bafd9b9c21b3ad4760b2f93bfe03fd4935b2a9859a29f7c550f364283ab1d1f19eee155980be7e97efc663895a28fbfd41a74bc7e30198e5505c1d4ed4183d1f178e24653b9ef6193ebceeaa29ed6aefa4808a806496677eee0f1d9f25e77df6749bc63d0ee6d7b3be4a0791857497701df1658cb9cce2347d0ee7b45c12b1efdf8c13f96231cfac5c5fdce952083c46ad9ecef8bf48174eb14bd9)))
(br 186
(pk 0 0 0x0)
(br 155
(pk 5 15 0x4132e6bb03ed5773bfaade31da280ecee78dc87ef869ce6b9213)
(br 171
(br 178
(pk 8 25 0x1a4143227504be865761adc34c1f7c9733d6ead0e3f2476fc0538c465e5b8ce885f57f7d86d125eeeb76f07a96e73783d0e0d9266f76d49834ca4412c2e717e3619b3a292ef5f95cdec4db61bf5ee930834b2576165a5af1475f20d6f028bfa54e63b4bd38e0eddce388caf73343b0596051783b5e234ca4d2eda2638c5e3f0e36edaa7b535924415f83cd64ea35c9334a69da4bf552fcc8e63d4f2e056080eb2493de51693aa072df2cfa640faf344146b6d971c4a4194ecb5d8c638c07578fcc56a6b5fc390e5d8d8a1935)
(pk 8 31 0x54961bf4a9997abb97e0ba595caaeb76934badcbeef95aef57e183c1c662bfaf07a3e952f4bb4996107679fbe656f94a8fe8bab882ef8d0ec6e973783da70aec06a5e1231ce6577c16bba083ad78fd0e7aae2b51fcbee790c2187918bbd3de25de5d5d0966bc177b9e3f82e592e5c21e3a9cbc5fc1eb8e0af15a9ad0ee78fec291178918ec6ecacde4b953061c73e45cf33656ef334d47a9170b8c62378e9fa0ccd7ce0b5f2b46fc327a980a9d5c75a9bc1e6613fe9780ba42fd30980a03fbff4bd47d042f1afefe18c6579c64fc20797fdf18f0ee70999b491d412765da60bb08e518c8c415ab9e325693d869d5355))
(pk 8 22 0x7f11af17ca1cd61e66871dde1b20bfc11f384778e96ec7ff3ad55b2783c1d416af47cd6389ffb514f7823dd4b2c87df01e466a331e84796ef9aaea94ef66f1ef4cd30e11c50cfad99f9ccb97022bbbd0d6719f09bcff667607503304dc0bc757512dee97295e2a75713b8238bdccf48dfce2d59cd6cd3cd871c3b3fd99a638a2e0af12bb1cbc4f669b7a0837f6f0fd7d4ec31719a29974395ce3f65bb2090d4e6a2fa5931e3e2f9051f3fdea37f5d4de0b6ed893b8f697439b59cea3a02b6fb8686aa51493789eee646e3)))))))
(br 195
(br 166
(br 152
(pk 8 29 0x37a1ea586f0d26575399ca73db94d625c6ef12f12e806bc57c57afe35bfd0c026506c05731e33efe7addcefe9b1956e1b2f177efe77f4f4e8690e3a3980a9d9e37578c6bf09816571cb656ada2905a1a2adc8b4e45bf0993c573abb6f4cf621b3c3db319ce9e86fb1c68a5788eadf8d6d2fddfcf4cf2fded846e675c7fb4cda367b3380a5c0b67fd21afcd4fad97fe91283d6949b68aff2937e950f436bf9259e5aa94b8d686d3eb34c674b55)
(pk 9 27 0xdc932af0d840a3d3732d3d2395f13bcad2fb383d2fff0031532df19e74b7570dd832ac60c7a4332461f29d293732ff0d2ea6c57092546f9eaafe43326b2ba4d775cbf45f9be9d325baed84ae154dd6cc315a5ea6d725c9e23cf5875d53988fd31be6b9e93aae7cd7e9b1a3ddaa2895ee15fe57e9d5dc7f77bde48f68b467d1be0e8e526394bfde8f5ee53523d5a26fa6d7e1b86622c34504a8dee52860cd5b4bdc7f7795c54bbafda47f2b5ded71bb3867bf2ff49a50da661a9b5facf891eeb10e4d365718d78987f572a295ad7db4e1b1366bb0d95a8366a62bf5e9cd7030ba0a177bc1bff2ccf66c8187c72a5aa799e1e3a7fa53919f548e635156e3d9c7e59e83629cbb78fdcab11bdc06973eceafeea0c6a6727d2580d6e8e97608be55cab60fe909ff465af99a9add174cd32b8a8aeface049321ca4cc4b3d69afd465e532197fa466ff030872f56d7edb56b956ed32749dc35e5d9495c0aa31fdeeef372ac96ce1b55))
(br 155
(pk 6 24 0x16a9700e861ff0f56d701e1b3abfeaa700c4c953f90ef62f7b92e34ae5dbbc21e1d1887772af9e090131)
(br 169
(pk 9 34 0xa7fa85e37e9db7f4e870b94c82ff29dec60979929d9c35769b8670aee56fbe190f251b41f4e87b896fa6cbc1f73c1256d86bbbbed2cc03c9707ccc87435502e53cd99d7777ddd970e26197e9b57a3e0331436969b0937145e1c878f2f6fa12b6e0f17cd8f4699b6103ce5da3769a5825cf659b65e9c2f8730c970f326935f7c135faa91fbbfc8168704eb9960ca1ecad47a6f61c38a89dfedcf62aa9a5d144a0713626eac855dddf5bbe4464f7c67b4b22fcff97f99cfa12699711813d579a3465b363a92c12b70d078e531cd6f35dd69b5cf68a3d2d65c08414abe45fc261cda8dccd9c5d5c4a68773d2ed724eb635f0eee1b117a70f77dfe656245440e6f420c243353367e811a6a765613389f62eaa6b8e25e4bafc6ce86302fe630bd7817957ca3e489bc8fe1154cb325e5788f2f7d2bd2dcfa7348bdff24658c667be5f95fdf41618330e2aed1be541eff24c4c7d57bbe82965f8d104aa231ac0f84c3922f67369aeee097df639554faccb3fc8f03c037b28cbbad4c46333d6cbe8479eb05a69b68be452e0f6cafc685ecb099902c9433156e552fcf326bb)
(br 186
(pk 0 0 0x0)
(br 154
(pk 6 25 0x2aa1cccefdf9907535a83774dfa45556b9e194f77a4abad105d2a8fb09df863f57b4d46a7)
(br 134
(pk 4 13 0xc171999a646f73d57143b76dab521bbecb)
(br 171
(pk 9 33 0x1c6aacddd1c664bde68dd3ad777b446f3f97a43af8c617e15ca395bd34d7e3fbe99e6f2fab52e5f8787188dae3f97b5e0f1a579c60a05a1b0cd2639831bb5c1e48999a577df2fc5f07f7c7efa82307efd4195aaf35af17797eda665e694320bbe69a30bfe85f2a7955c97438783296fa34bf192a9e9a45edec31990f5ffcff3fccc93eae206d78fe237d0bf0adde56edae5f4b34d7e3fb8c8657cbb9e11b331105491ad05874e5f9acc182eb952cb8f779053a5e95daec269ff04696eeb2c8287553ff0c4c0f0fe0bb4586964635f9ad848dae5721bbeff43ddc3bc1e914e99e34328669ef843327186df81a65bcefb4e1832e321bbe0a19a312cbcd609b4d394e245c6a3330756d37a4c46f90790d0e0d326b41364ccbb29db52c323553a3c4af737836e231fbe6b4b81cffb5126fd2a052b57777a74e316e6b7ba2e47b2f688d6a97192ba8dbb36c98a5c6934eef8bc69d9632ea8fc077f8792e341fb8d6aff2f369c7a1ae27a9b6dd46b57d4e3609c4694335a4c3c512ca7bf7f8e343335567)
(pk 8 26 0x1a5d94afbdccf6ed152e9d2769cccc23f6719a745d2953be4c525ea333df7b8c53abf9fd88bdcdf174d337d152ffe870f359c791dd97cb08beceef0dfe3e7411eba919e2bdc3fb3cefea73d021bd674b15dc6de1fcf53303aff9adbb6599e6fba8be6f99eb1e96588a54f5078ba3fc7c14814eb1cbe6b2bd780a35ff98eba9b2170a3ee7abc7f411bd17be2b48e815d435ff71e417cb4bbe5dd6cd26756c0a352092ffee7a1ddf3343))))))))
(br 188
(br 165
(br 137
(pk 7 19 0x9b33e58c95cd3538f5baab32c7a7344a66a38054c2a1fede9b6597d1ded4e4b68eb87add1907a830a52faddf14918dd57450cb8c3d4703e6c1fa94d83dfed9671a29da9d51bda6a5df276ac6ea3cabb5011ad5c60949577faeada831ba9b3)
(br 152
(pk 7 24 0x5b5853fe73caa584cf916f91b7a6ead4de3571fe6b24056f1e12d4dc958eb040dffd1caede35818bf6e977364eb5d8a2f361b7f8df18f1a1dc5fd82efe1ae4f5c1e66927a45dd7f06d3647526c21ab57feb99aa49b7b0c76e97c3fc2cc9b051ad7528363814f68e9ccdf43a6149d389b93c3137aef8abfd097846e3fadcde5722b74344b87475246f9512cfc2b6bc4cbf057deb)
(br 127
(pk 7 18 0x680d8e6b01afd9b447214bbff75cd7620d018cd9cc42ea5ab87af62519aec6fff374c47f029748ee10998e7b1ba066be8ce8f61e18ed33cacc669e1e36753fd1cf5d7e4e9e988e748cce7ef95d7e39c323a6ce913c7ecd869d22eae391495c673a39d71eab557b2c160f3766c5dbda992ad715)
(br 122
(pk 8 23 0xef0786b39edf52faad3aaf1cf5ca6372ad89ae77c9d6c53fa25f58969d7588dbc68e84d5cc25333abc9eabe70bac26f298c2ceade888c25a9af9e3116b6397e33dbe2935a9a6466775b741f9225e80c0a6f94c3cab23ba8a69212faeea23aebba8995fde4991b5cdf1a7ae6f492ec1e25b1019cbca08ce525ce66491332872ceb71ad24b537a9922133c64929ab6bf5b8f1b4d1526ddd261559480cbb3e6fa9998b5cdd7d9b)
(pk 9 27 0x3ea482cddb9a6180d79293d97c5effb3a3abc1b8ab7468b74faa3d58bb3eb75ff5b35dd6b8eff4b1ba0f5312aceaf29bfdbc66130f4f652ddb548abaa4c721a3729854ce03730e6655f2fccf6ec06671293a2aab1eb7449aea3d6544a1e9b80cb8ff4930f37b98f18e473c1790be36f8f4f60b98aac8c4894e590e1a472ecbe075267b1e9bc736fa492e65296de80cd711b75567dddbeacb3d8f7171bbbe0d8e854d239b7edebbfacff5594ca599f5aeeb7d5df6f0b321e3d30f59a7d0924abfda879d17f8ca7940f12ba51d2f99daa7fd11afe1e5ea152fa3cfa98f6f1e8de15276ac621f263994f0c578d570a71d3f1cda23634b553c371cc7fd3a6374a65707e586993ffcc40b26150d5580c6f875b9b239c9878e650852b94c29c9b470cd1badc708e278dabb4b650ebab44bac95bda9d633e1f7f9c476acceefbeb0584ae5bc99b)))))
(br 166
(br 171
(pk 8 18 0x57b4c46ff1f46ef5698c7ffd25704d22499506afce6f75956a5fe9330386fb4d29e36d80ef500e7f65adc3478cae0d9527917de9cff60c1a5ad5a3ecb1fdb49e5fc33c8abf80e64e627d3acacb499495fd2725ce295946855f9572dd6a8e739cc54f46dde9a2375ba2b4fe5a55e8fb8cf9138c1b86550d40e2aabefd1f0c86557fc1aae05aae4c01caa643525268fc5186ae2acf)
(br 175
(pk 8 28 0x14e678f902c74eec1fc32b55d25fe870d79400bd4a46ec3adcd8dfd324c526cbab286ad3c98c302d3175fee67399bdda75fc176d52a16277ada6d86ea7d43fe19ed657b80db8c355adc358e73617f990f556d90ca9ed2bcaf330deada7f22f73e47fc8eab6afe78c56c22abb70ce751cee39feb773c999667b4c446ff26da73380526f9c33fc8f48f1d87ce1a7b05aca4ee5d6750591c5a68a931b3e2322f78b2c24f7c9aa23a1d19f65b478c7b3d11d446bef06cba660dc334e4cb549a1c659ed2e3)
(pk 8 25 0xe3da7336b8ca419038d0da1cd6cb08d98bd2ebfc5955f4c1be706c8a658dc9cdeb81368a3e031b82ebc75f4b0c321fd1d68e18a857d702190d530f629ff8175e97e377186f1d1c863e91744741b4c5eab8c71181d70aa55875e69b4bfce35380b6be53a6a11b4b0cd6f977abd541b84c6ba51f019accc555da49a495f2095add51ad76f92f70caf2bf4df9ff3a36ce8dcbb2fafdaece058a9b4c30ac9cd93653da82cce92e76d6595709840d59a431e54cf5b90e63868d547739929c07099ed0e6f97a5333dcccca0cd32bde4ee6b75709a67287b3db51eccb530239a77754049e66135a9c8a79d7c94a3aafae0329d4692159b15d55875b)))
(br 171
(br 152
(pk 6 19 0xd2debb31d88df95c6f95492bd9e96b2b6a54de6d32ad4cf5f34c968aaaf282ba0ad50e967e4525b4c264669b595d3f9159c5f3391d143525a68eef4931f17fe8460d67b7)
(br 190
(pk 8 25 0x87794f3ce3d5cc8235127b2ee9893f04463d0a8f18961643d1991ccad6bbba411e527cfb44f3ca38aa059eb33cacd1d5e7695183c15476d3f19ada070efe933ccb0432bf410c8d2835e7a03a8ccd1a3ca1ba542aab2f92ad533ce3f39cf416661fed9211ca265b5829314ab34b7954e68a0b118fc47075bd33434b1d0465dd1e36f469f53501ddfb707e6d975b723855147aef80e67da8923fe751a2a1c6aad4de93242db8aa6f5f80eb5437ef4aa8d0407d3)
(pk 9 30 0xab73aec46fa8661c13c32dc0e055180aaa31dac2ad913f58f4b0dcb2b0a5b110ded7486fe2a9fa8cae320567896055c76135854de8e9767f77c4b171d042caac0eec32d7be050a8c72b955bd7c47152456e6f6d4e9895d1f1b81d5eff4952fe7d0f0561c3289af1e72ac7b4e6190ff5ea457d2ecae7ab5c5fdacd1c253858950abbe13e72bb4d0e0ad5b08682d9a04d2c9acafce1505b0b4cbbb500771a945461a4a81446263d1bd2bee67882d7a43211fb81c6b69bf17df41e132f13ee94eb1d84f94101dde5e2d20a6935e095ce76f311bf5519e33ca203bbd85a46da88b5f69ce03957aa37a900ef522a4c6aef8db658448e5068aab87288b9ce6039491d96873f00be8996118ff5466a8d15d2a37c31169ed43794ec708a1f4d2ebc11a4d5abada35fd2b82b788be7f02b7a118d2ac0e3bc8efcdb68e0d53a59f554921fa5e92bfda8a26ab043fb7439543f03c5054b5a7350140532574e83d87df67)))
(br 145
(pk 7 20 0x29b1d2c2950797afc6de8bfbee0f986956dc317f6f4bd09bea6b3357ed1af02e07f93e5a6747c9e5b3f5febf49ef8efe93419199cde33fdbc6f02955f8fdb4f8e199cc44aed5317647ae36a9fe5ae039f1539b349880eb54db4ccec33c8fdf5017b)
(pk 9 30 0x18a386faec2b54e9aea60f0dd9cbd47ccd0c8a97e0403f7caafa63a9ebd26b8e2fe6f575a2b7453ee989439da030d91d7eef8f9d73719ff983ec5dd32d4e1347da2efe3431d4cc86457496561afd6e672885467179235fe99c47f89ec7dd9665d9af7e3db64c8344ca7498cbaa7a364d74e1b33dfe675946769f4d9d2bf7f9acd469a0e4924948c0f6d046d647aca5ec991dd75b84cc53a157d345ae04a61a92c39b13bf8cf88ced51d788bf8dc9b494a8ab5c7c4d637afd26393ac40b918cdbf082da7ab44aa0f5d586cab56911d822fed76db175852a31f483d788557ed1af165fa9650eb365fb134aea27f23c72097c5dfa21d5519816f5b6d0e32373effb4af10a88c4abfef8956119d9493347e7917f2a9dd35d9a481fb25e9789199b0e02b2bf59d0f9410a97bf52ab499a236b0eff0f5ebc4d6673066d1e6c8ba9bfca744c4f61774d65eaf15f854fb17031d127ae6ce9378bf78aba38afccd2f5bd17acd1f7f9acd2c54c6b3eeb91c66a6553efc83c2a32bbe7)))))
(br 169
(br 71
(pk 8 19 0xd21c6b6c737b457277e6c8faeec4b721fd4d2efa74ce8ba58afd2628f918c3d2a70788d7733df9f2bb17da4038fb2c7e303693ec5c36740b65f3c05e6f44535d9df2318e03bf6677d3b262367688ce1e530bdbf17e1fdf638cff27d18ea7a51f13abe29dfb124df7762752ace8f83da2173e9837f770c7d277ccedece976957c9b43c620f926918dc9f8e787f57bf8d3b5241e6bd6298c92dec196715)
(br 89
(pk 6 17 0x639ffce4ea99ed1713c72676627ca91c7d10abea1fe54194c657063d3bfb382b72bf11e110e20c63b30b345cebb18e106e68cc47aefaa49c5)
(pk 9 27 0x19c1e5319a181f7e07de231eb6bb98abc62673db4abc2e496a8be61df94d5e2369a72e5bc73554330e53a7b4c153f2499822fadac1059aa4f1b6faa1d6e6f03d0e6c24e19b1957e323f32bb7ede1f9b7e08f67a5fb54af531885aefbb39d2582d11182c648ba58cd250e01c2d65144cb0b050ce7c590440b3d1f8cfaa354c83660b26e9f6936bb0ca3c988e6631018cf69dfd8e67f39cd118cc2dd52ec2ae78d84f8b8bfda4fe739ae799ad33d9f51a54f4dd68e0ff4c089eaa22ce9eec63a87c39171b3aa9b1526d736e6ecda6d97c7ea739c41b4c7228859d716496536463552cf60a9d6fab7615933d99ccc9251b7acd512c22eaa6c6ac998216d33ae1cea8d01097a64925ec9b150d99b140b2bccbe72be9e6c9b62218169bffef81d7767ce6c72952eccf3346fe3c6644ad1758586efb78dee7f94653498edf00474a98dd84c51f638aac262b1e15035f056e4662fa19ecdf43b3baa690fd0c1118c945c6a7bda2187bcfbb95e69322b95e2efbfd447c6f28379e0f01d868faee2998ed2ef95a3287f773d936ce75b3c63995f4b26cd3f4ea81d77310066ffd170a886165573d72368f)))
(br 172
(br 171
(pk 8 24 0x77c2d8e36a9b1191c3699871d1aafc8e233659cbfdd854357c7798e31d891c2a1abe4eca99066e5761815bbae863afd7d860523ddc641b6446bec318ffeef338bf770d2ba2855cc555f8e7bbb8eaf15f2a08ffcc4ae3fb1c533710eee4adb82e14dcdce7e23a461d431d0c438e8582337bf10d7effde886070c816efa71aa1d241ff7f39febf37b822301ddfc631aeced0f02de513ccf1d1a88d5effd1114643ca63282d63de568adc966899f7eef9f37fb781bde6723a7d30b233a3186ddc462782cdc438f9772baaf7e490dcff4421d7990fcd3af6888db2673534cfa1662bee3)
(br 175
(br 74
(pk 6 11 0x124e3736da738f437388acd6a88e9ff060d55fee7b38c65323786769ce2e18e7f11e59ee32cb479240b32eaa2b8f02f2d8740b3f2abbdcd)
(pk 9 23 0x1fdfeaf47e770bf8237b1aaf93c65238d897b466cb4306c86cd00d41f786446a034757cf93707dd4ef8a2fa74e31199ad60d998241e66ab88692d91aa2e5565bebee193c8fdb28f9ed757789b5f77ce8be1ea60ce6d7ccb4349315383c34cbb7f354649e8a9656e170a66ea76f1df9b13687ee73299df39e6ce3d0d5eccf9218592a02d4e6d5e8ab76def06e96f6031b98bbcbd9b21d31c77ca9aa28c814c8b8c63a3e46058656d87ecc049e77c551b58f65b8ca1d8f23a9b02e2773f66f61ab1cc891daf26cc54eea1b8e3f94592986db586ae6edf26623778f2f6718a617195776a81e3f9543f9a6e3377f99f8e9c954b19d8f61bbede1644b38c86873d8a7bfb9c8e6a887d522f4631e4853c1abc43ef88e6cd3439a924eff17da7c9aa514e8c7d9334e278eaf5306cd6638dc1e71aef63c8e96ffefa991137dea66a8a6e65b8fc8fda38d1d7b1ed6ef2be1a9de46074165321bbeccdb11e73f7f013dff2c6264e68130e4e8d32d9a231dffddc645d4886ef77c7e532582452cd2bd1f788c5deefbe3b212d4824db6e3c102272151c3f3661ca2479e4645317045d5049a87e32351e6dd824f049c5f3))
(pk 8 31 0xcb4d25e50283d5b14eb76f493598ea347ddf1b6cb62234d8aeb7ab977312b8d50c430f33b7af96f68a3a052f52aa0c5d11bea7331d86ad9addfaf18ff8c5fe63a6d7c31398a9f9e68f74b5f531bcf9a90078fa835799d2a031fce315f7a2b94c3c4617a63a3ec50ca4deefaffe23e58fb217d7735abc0b73a3ea60dd4def360f0ced2bcaf9b430ab1055364da985d2a035ff78067b2b91d0e299b85363de951deb1e7b4543b10273ed7d4e6351b330b7e71b43a4b4cf7ff10c5d46f9cc701bfd7e71b30dfbeaf369dee33580da2722bb391437a76580c36d343879b596cf0a66e711cf751c99b343337b1e0fe6e035f0dc8ca722f25b6dde6d6790c123f2bce2cb1efb54d4637a9334f7873bf4c53efb155)))
(br 186
(pk 0 0 0x0)
(br 85
(pk 0 0 0x0)
(br 78
(pk 7 30 0x1bd5f5f977df244b954caeef6384cbf3f37b71d2aba9df038ae2590cc954f281c36c911e8fe668534308fbe555f1f91ec19309ff8bfffd103e3ea75dfad78835b5c657e10a6b72af7ce3615e20356caf1d34a9c24df3adbc176ec3615)
(br 134
(pk 4 8 0x3feb6e63e6de8aaf219cfb443cb61)
(pk 9 26 0xa4e67e8e8dfc60c91b6ddb4e29cf5ecb0f8e9ca739acad5189b34fb43734c3ddeada3e71829150c69849cf97df1c784078d01e35aa7cc7299eff50673cdc45575aa49d327c99a6bf5f01ed5af307c1fde0d4a8dd262a3233a07e147c0f17efc8c67c31aa5f33b8f21a2b4c0ae31f8bbb392c31df9778aa3305ace75511dbf4f0d42e0d6f228a8960fff25541e18ff631f08cdc62a603ffcce4b2eee32a8dd1d61fdea83aaa6dea8c86be5535b1c32b3c1e1b286f1d71cfcc4667b557e6d9260acb06d87d7aee0d03f7c432ee4b0f8d84cec9a70c7a328fcb6c6ab9ed937b0d2a52668a4308f4c2be512cdc07b3d3896073be08854cf1949592f28f49519331eadd9ce73f1981e4cd90d0ff4d4ea649b4d541e87bea3e9d2f8dd7e67b05772bd5a6f61b8c4aafaee5dc692ca63769eec0a9a2038783d131ad25f672a92da6531b85dcc39f65e518ffc4b7f80ec4d9c32de3e328dc7957bca372fa3e465b96e73997644a5fbcb2c43a33593fbe7390cfc38f3f435bc503cd9d3770cbfddf5dd86665f65b9d1c68aefb2355955ec35063d378149ee3af1f84c9101d63df23f95ae73795e967cc7cd8955752fb48f57e3547c6e530bedeb)))))))))))
(br 90
(br 209
(br 169
(br 151
(pk 7 16 0x1527f7429b1c763443666f32c2d1673fd036bcccce39195ce7572cc9d525135aa7d73da807018a6732ff4abeae71c571218ca668d472ee896dcc329a54641e553110d8e2d4592c117744ab793)
(br 71
(pk 8 37 0x36b1d8c780e2e95583e255069d475bd7e309cbd017c4ccb5ac804ecf61d96d78aa9a578a882c47c42b3aa0c9bfe75e1ae2e79ce0f01d5b5069d7e351b9e8fb080d5926b0cc54c8617b9c0546b5332a80c1e9d538545aebd23ac55132986c05fe5ec2954eabb7e198983df55180bfeee6d155f5d72a027d66986864eff934152d311b6752c3330d2c069c5a219901ae2fa28aa8040e153b670974efa8b404cd29ae2e78cd54861b01d770b23a7cb115c514cd3d8ed6aad8b7eb4954b5e780e1dbe810679db5d6e780e021aeea98e780ebe550b00e32436d383e7cb248af7c1f899f65409d3e1895c3ff254f1fe854cd3db4a09f79e694ad18afa701f45cf631f9d2c921ae7658ec3c33e70265b686a98cc72ee8fd84c204356e8a079b)
(pk 8 32 0x3696ebe4a7a8ec35a6fa4f658fddd0992dcf458b8b4f98258b9ce07cf98ba0b56c0b435c42a0a96a551649b45a17c979d1422738953a1e25808f5b9c0f84bb5fe73c553ba4089245c89c8a22df9c9596eb05b3407807f492a546a66d189232c3458d4cfda6186df4d5b710de4eb089ea6d4b23d465c4fc5a66b9e4eb682da6a351278d3b628f573ca2b73977407389156e0b1da7554bbb9d98643bb70205871f17e7128db4ccd01ddd73ccc0516d4b56d7b09a640d5e69dd63f24c0e219965a289351c3a28dc45575b3598cdb73e93b84a6b5025ff543dc94b12896cb19ae7db8640e02531a094cb9e190266972203e691a957d2d01c436eabcab593791a8b59855a49602e7bb6db6131472c7e66a48f36e4da3d165b9286f3859)))
(br 154
(pk 6 22 0xff6198613af9be3f27abc16a301bbcf897954d27307bc7935f58c724f010d1f1817b5dd619eaaeb9e6fbfcca6c07)
(br 173
(br 178
(pk 8 25 0xa738d2666ad596b9472866b8fcd7b90c71c945a581a8a660b9ee65bc1b5e6d6f9a4fd7700dc72a250352f7a259a864ef7bd3fd4498a66aa69e70bfce43028c8e22aa5aefdf39d86d64513077a4bb27575426b528b2c068a3928dec3454cb0f8d49def6573dcc8b6ce56aeeadcf557536779ac715645eee93a9962ad3ce3cb974e451a26ca4e3178e2eeb4f38ca282a357617a8a3266d752a6f52b2dee7b2a8e406459b5ab3198e27d5761a2f174d63b2aa681)
(pk 9 34 0xc462963db36587199a9634d615077a4086c6f3e9f1029e3fd5192dbd856e5f412b6df1bed45d18f866b19818bbbf06f69d663aa8912b2dfa4639bc543da592f9ac241a0b0b6dc71adf63a154bd33ebd84e30d80cecbc66331079cdccd157ad6a35c74726f9f5c3268a494fa5d106b6150d17f3d915f46408052c66165781988ec0cb5e1df86faa8be480a41d23af4ed00da55c02d2051d93d6a576dbbf7c01f773a2d4190d045e01a73bedc717c56a8a3b56c8b7b03603e43e745c9855ddfa80dfd4b2c20bfab4d6331d4e3b3d98b9e17d98145a2b8c5bb8e480dfd516e30e3ce5f1eedca792ee9b86a1ad6ce408bdcf73de55c65397f37f680406fc663071fbfd010aa9f4804034e2ef9c63698e53a96e8aee854be7b01ae2b2ab619b8f8327841b9ecb0cdfa089ee9dceda318d00708e5cf0d07205a42a1b7c4f662436f4c7f7c30e58534231e35f54ab6d18352546ef498ddb5eecb0fe2cf701a70fd1e5ba182c035e0dd5e7ec34b26f499e4065f5bb8cd271e10a69d3d2c937b9280365fb8d4760b498e4f502d9a492c9e8a15139b))
(br 157
(pk 7 29 0x1d578e4f355cf288f54a25499bd6fce0b21a4a285f2f8b39cc8f71b67d639078dcc4473b3aea96d345ad5968a52379497832f3b3cfadf0ceeb294bd2292979ec62fadcbf86510d48d8b71be78afeb06dcc720b5aa2b494b59265263b3ef87d2f25b09ac9a57618ba568bfb7a8fd785f7e3b335ca39574df691bf7a8cfa0406ff)
(br 133
(pk 6 24 0x2927b9e1a0fbb80b3fff237869ff16037783df29d31d97f8d2ba3ea56177822668e24f622375aaed26d35bb8c25dde9c8fcdabc862f19)
(br 171
(pk 8 29 0x611b71be5dd0d2f692db2f5e694bf46238cefaf2fadc71d8f3c75dfd0540e8a334590a6238467ea310a8752bff19cf7e07d64f7358680e9a5e4eadb3ed2b9e17f36a3aa4944359599e92bd7a820d1b5c7f4fb4e1ee139dac64e7b706d7ce748b49465412d7898ae2094ff5e53c93c64a2ee8225ae1456d692f5caaea5823a9660c26bb411da546361c30e35db4b6ddc28fb833ee43ef864e328a4d6a3f6635f3a9c3238da5996d8d2ef862ecd6955797a1a1e6253815845eae97db6c1aa5fa8e20ea6b0ee2abc5f32b50fd0c60d8fd1c630d89af6b4afc62ad18ef43fcb107be3c86c58d2791aef9b50ce78b4a835c620cefb78d714489bcbd2c1ded1316a6ff7191567)
(br 155
(pk 5 14 0x77dce09d5dee4d4e8177a4ddd2ecf6923731)
(br 165
(pk 8 27 0x2f308c23373d95154ffb8c7187552bbe77ce3f921fd61afc32012bbed29883aab2433e296ce018cc06a496f91cab26b30e944c77c5e16534b7250070cf60bb0a55f4ff4a80cd662672f5d8679cc7f81aeeef9479feb0d24faf6bf3ecd8690e894c675cecdd54582d4a63b0ad515770d33a4bf1afcf64d1c894c4a7bc016733499761766cbe9d3e97d39de3bffc713fca0dc60b98eb1e62572b5592f6f2ef853abf4749a25528cf0cd75b15cef525b6acbe2ad98a8319fe44a329d038677b7cb0c7b2f39ce201ed5fe33cda4cc7490f255df37)
(pk 9 31 0xbec72bab612cbec205bc1d41ed20b1d8e74b7322f1e7fed106bcd3b5bb9cfcf47c9e435b8c9ce665f245cfd22e8c34b73eee0b279ac0b32fa897262fbea08d2973a7bd655b196961e690385fc344bfa60d889ad7e8eaee946dbb8d9ce0673b10046d49ceb5ffef9fe5aa9133fddf7c934bb06cffefadf49a70c1613315f9b82f8ecfc826786c8b0baea6d6f6112d176a8f86f507b406c2c483a8d4cd528dcd6ad8d6a2cc668be7383452ec0637010b016964cccffe199dab656aea4105cafc18cea6fff2be12794bf2348b7386ac64147ccf05047b7b345ad5174eee93195bb8c12d88340b7601cb7c8cd76a51eaf61ab35ce6cdaddc4b9d19499df6e7957d386729c2e6fdb82d856a12bf3dede9f8e4ccbb0d97c0722d2c965dfaf269df5724e757e0f11d5de4f2b55b01c9a9d7e3259b9de073601e0a5fd24a2f)))))))))
(br 195
(br 169
(pk 9 26 0x3f6b499431eddb15e676a5886ff3db38bf32c316898d9b72ecf6a307f74513f12f2d71039d912e9168d0974c33ffabd99463eb6e516175416379e4db76b8bea13612594c36bb83ccc24cde929a8d77bf7fd6c6183dddff3da48dddb6ed963cb777ed3330dae2af5dc5a9b4f095b4256a3326f4b0cdf1f9637b128a3668e96ae20f095f2b56b8b4934d4e808d8cd9049f816d707a192b6e0996cd96a4d21bea519d1a9ecbe4757067e2fe2d12b38b707a74d737710fccfd7b43f35beaa356482af58c1e7abeddc9bd33eab5cb0c1fc30e3a407ca39d09acfe6a1dc4dd70783907f7f045b2d78b8c367ebdadd8dceff96d34b03c7541211231fb59639289a599ec4a2d1a30d9f3c333db9e1301cdb0b5c961afa2d0692937975b2bcce669c672d4b58b128cf47b49e5ff581f8ea7fdc4c4dba51d298cfe89d33da8b2d0f8ccf6e3fd9c53fdeaee8c9634369b9eaa11e12e78fd84433897ef6499c8ca3569a2cff322d7f18e5feeaae23f613d85930f5add15a48ba58b53a19250ca8bba071769d6c8694d177c41eee82db7337fb2c63cf3229e9897161c4f7f4324a7d29dc48b29a9c34256a0c72f20bfcce66281)
(br 154
(pk 2 2 0x15e5549)
(br 190
(pk 7 33 0x1de471dc634122fe03a293dde0f359f76ad4d2cc8bae31b0c9aacddd6e326955146aa32569bddf7e2f8c978c735b0c63bbcd697245706c71dcf27bd85fdd248c899165f99245ae2f619876a393d80824e3674d86706a5935f107517e92ec72fab0cf692d70101f7c5f6215)
(br 173
(pk 9 31 0x2e78bb365f27b0de69bc7e15eaecdad465deb2d144b0da712f4bdc63b7ebac9b2526c4c36897a7ebcd9b0484c29fa35d69d37db9b5ac6d4b75990024b3f9b194f257dba3eeb02896575954a912f41d5bd3e8109cdb0b115f0cdbdfa8bc318ccf1e983359bdc6518bd6fbf12cdf6177516b7550bd4e329266cad6e31905866e06d788b33021a8f9acdff44a29507d26151295cdfa464aa0619017def829defa7682eef9ef0c046e6581aca3f30e2c6fa347d5e05c4d7e66d345bb9343797988bfdf23c1b774988f6b7781717a6f080da6660715d65a58e2ee89149b75199886c18cdec67f523aaf0d7b905e69ec0765d38542635854fb15df327755d029beb9472869222f05dbb26beac211fdf0384cbf9e680eaf45a9c6a38bea6790c64cc266b00f777197122a5aa863c5b48df9b1ebbab7613e94b33e8d19bd58627598e31ad2f7ae834c91603aa95d359bebf6f5df37a6816701b36f702c349944723535b6adc9a371280ebf007bec2eb128dc9abf2780e8206cd98318c86e373d771b)
(pk 9 39 0x691f491d2cea37d5bb4a998f25bb3e901fbe33a45a60b6220cf7c1eae07d1beab573d2bd601fbceb332697ab737afd41ad4120b51b9efb3aad8ba8f854eb3703f5c5b855cf459ad24cc1efbd7861317f095e9e33192f0ced72ec2666b7295c407078bf87d6f712cc9ec720921b9f4e030a5b55e09bd92e9ddfbb94a2904b956bafd717c83d9d846f594af637096d75064d31c1e03616db622095dc6e18e5a61573cfc2287bbc5e2545e051a13eb33d7e1fb5bba17a92ee063ed3eb9d6f2930c71643192fedd9c1612d9c1ee784dee435f9aebc7257a7b4cde8f8facf3a02f2abba94d6c45dd47d845d73f481bd6bbe18bb45209bb8c6b45807ef85ff46c34a2cd27e8aba99e6f71e2eb4c9e33e583ab9e25d2abd1fbb86feafc2a2f022bc0b0f458aec56601d3d72907ac2fb72bc6cdbdd0bd7d86031b80aa847b4991594d6b5bbb7ca3019df2c6e31a43496d339b7dc966fbe4075fa744a4d0796fa46f363bef3408e24f1755e8fa8307b1)))))
(br 188
(br 165
(br 186
(pk 7 24 0x53fb8637317c45f7187197cdffad637ca60a7d353eaba29f5ec7b298186a70606dc2a1c695fbde7399988dd561577d764ab0e4c6724530f00a497d9c71aacbb0fd99ec1e6232676cd69c5597bae629377c5ab711ece8a071f435a70271a2a4cf20f494b38402a777854f6934935dc68a0f33857e7b713)
(br 213
(pk 8 26 0xd228807c3568a8b0a35e246acc8659c06051f80709af8039961b7c8a9602557a517f4b719924a92c6e1577c0701d6c176640765b7dd51fadc1261d3458d43c5d91cc514c180d840a5f7d496e30ceeb2bfe8f52c689a293c07cccbb4a9f3288f5268b335a635048fdfe63ea39442695b7294916e34a4c4649a2545491a80e37718c2e3458d6d7fcfaaf16afd156a29931b0699b64363f059346a668256a52927f813a75d4c6961315fa91f7499c68e269b8c4e8d29d70e2a2457d66169a865b50d4347acd068d8344a5266a619cc8a81)
(pk 9 30 0x1ce7180e38cca4f3c9bebf2986ffda46a25559a67495eb1b94e26ac934d2b180822131af396ee73392033e878afd3de29c1ff5762ec1e3609ffca93aaf139bea031b934c4d2961b0d53a2bad25c607ab453c977df926ab038b727fd3ed3b7c7d9345bbeeb01c1ea737c14faae25e18134912727ff4abf84adf7556a8a8b2dc080e0f67057e7faf29ec6e921aa6de538fc675580c082633ca80b0aaf494fd539d24bd02bbefaab354ad754a2796221a6f0f3eaac72bf49078dd5d27a99aeef8b56f5b1bd14cc347a2fa981c1aa70b3eaacc3a8f77dd6b1976488b5e55ba28d9c71d2fdce4f77d15d6ab298dc071ea49445a7d4a733c67f7f07a54bb01d1c7966353be721c97c7aa23542667262688ece4aaeca6e67fb0c35d6963d56f244b33c50685826a701d86153380d269640a7937cb447794130b137fdedbc457fb79a4b58406fae311ce3168df7e23b986a48dece01bd94faa39e599)))
(br 169
(br 96
(pk 7 22 0x13ce33011e705e10a3ea161fb3cd576e9d65daee998f0453d4693574be40eec2b28e20f470bbfe02e9cbb7d5fe3c66ab0d267ae1d0a98774c19764160704dec66e70213f9d4f963be32b8301f1ab683da42a55758476abb6fa9fce9330d2142e9faca478e46cc3a66027b331e4f8b45)
(br 105
(pk 8 24 0x2b2975e5558df529a6cce5789867ca13a2665be9301fdff2caf7d469ec130b34a4d360b1ab3491f879b18fcae9a58be910aaef586ace0f0ffe27c75d2cd76918b7c6a5f025f98df6714599ec4c3e3f2bea1044ad8f4bcb113d99cbe3c6fa8fc714718bac8f3644c5afa9ec2c6cd8c1e251acdd38f299490d1f9a51ffc66364504b0c22ff2226671e91c4a357d5dba749b70dfc6437fcb0f8daa1bff067cd8d651e46fe8f1f8c337f13078106be621bf8dd2191bfc58f225767e5967d62cd940ee3ca9b117f86d26196ca19478a7e55f94e7ecf1a54d8417079293ad74584caa622febf4744a0998e5f49b2b61275ad8662375fe92de7)
(br 186
(pk 6 22 0xbb3ca3653c6f2ccbd35382cf278e365f044f523afd9b0ddd12b4cf257d3c999623d4fae253c8100a4edc6746518a8cc0546b70784c965323bd8062d143cf3bba93333dc9)
(br 213
(pk 8 27 0x2dc8e3d29abdced90aa2e132697ca623b325bfd7edea3168d4cb08cf2c1a8b24363f288df2080b4caa0b5199c36ffee8afefe8b1e91ec328a2e32ee8136ecb2392e4c7fc98f2111f182eed84c070139a071d90d01f7065fc5edc166647bb664134f458323629252caf251568ce739e9c677f99128f326028e23ac6021a8a73db8d9256523a9b540f08e64080e0780a599a37a991424cb3569a9d4611e9cc5fe4f25bba0f45c985aaa037271776d16026791eb29be0886bfd5977f39a5d8bb3f17cbbee8ccb4324a20beb0cfbd68fcfd5)
(pk 9 32 0x5247a9907af3ff8cabf474fa041a964985bcc791c1ed3453fc172405ff8bb7aadc5b5d129ff46258aa5ae76958f12b7ddd127fdf6593110b83d99a549e5ab739af975bba1ba43be3a7470c544dda58942604321a66ff758f40e010f33402669cd551aa930d45848f2b29634739a6c9923c4a8be70042c3516b773b0e9f18aa0fbfaf39c0707aba0b822a31f19be928bbba620233472dc691e8b19d260dff20988e4cc79473224dfa78cefa93143216645fc6ab28f183c477a93c262e9dd02039e3aab4ce78b0c8d24c2c331455b700ec4e749a486c1dc473eac664f8c95bfaf19c1ed203bfc05efbfb784a867faa36abfcceb967fd4e3295a35563d7cb77f99efc1633bfd15f5eeb7b2ee382d6fe10cc72ee867dfd1c1309198100ecd1e7e2330b3d86b788f8741b96a67585528969fe27caf38d746518d04c05ffdd1ce654c8adda3b7f54039f8071b)))))
(br 154
(pk 0 0 0x0)
(br 171
(br 190
(pk 8 24 0x1492649c5b786f7a9914a79ce3455610999fba2ee29ce694ab7aea976256f25a8d85de8a8e239f94bbc2667332680e0561e713e4cb2dfa8cf79223993e92ccc6546671a19ee896aa1923c5638aa674933473aab792ba4d3f5bd1b85df381cd3476e34a38e7460ea6b7d4939c94cd01caa1e0ce9459a4b2fd05c8844ced92584c8f3cb1666c223d3cd2f299e706caaf98795cd2c0fb4321a661602c0e2955b5)
(pk 9 24 0x1a8aa36105cad3ca5ed475f20f5abdddf12dbc6995d0b4b06b38d4bb4b27334ed5df18eb1db8bede07c76fcda56565618cadc6a3af94995a0f5a9be545d8fcdc2df9dd54565a2d76614d0d51ad416922a8f8e325b7a3521d07577d6ac353b4b0bdcd6550784b239e6543f5f359f35aa2edfa3be71a9d9c141f7eacdee0f774d62565a2c7d4d60ff6b2c6ec395caf399a38c6895e7b724d1d35a2b2d16e76d0386e2eeb37e595b6d1ddf412540afba46c594cf6e2612225f8e51279f32fad4db86871fe8c7475bc64d5fad4d795835c6b7334539c4d0cab2053346b4d152cceb856a0463a739c4516b1892d144cf7926d78e8e3125e182638dcfb59e90bfd2657556a6f619cc0e2586bbccc6586fabdd849e8e83d6f463306dc68aee8f771a39bc1ec314e9459ac4b37807151343d8631d24a9912ddf05e747cd3a312dcff43c9951b0a3efa3ca58642d863576564da58f49f38e366828a23f4ce7b29b68c1e7be939c4cc44c8ce49a69106d254e663384da31e706e541ff4bc49b1f55af))
(br 198
(pk 8 28 0x1e413636dba7459045ee27ed0d66c3a0d9f7bf8658eca619766432db6e05f084fa76189804cefd0261b10096acdce5fc35fda330d2cc325977ae0833aad95b8eb0bdc6ff546a0d864d2e8bb10599acdeda02fc40e7c47570a3e055ab33580bae92dae33e98edaaa5e2952cac72ec4750292a31292c639906e289660fed626d1336bea54db1d1c8657692a305d37550dd045d92808bb039b52c8eceb7802d50593bb44bb18dd273b0d25161aa315)
(pk 8 23 0x296eb7596546a4782deff404cc0d2cbb7e80dbe2ec4d7f361be9176f7a30654e5260c277eb18f4f556d3a3bfa576fa2fbd8dff2a58d700b7c5fd7e17f419b3ed74facc03ee01133eb1693f28dac2ba373f9b35b4e117e9ade9be95019ed16921aa3152dc05efb7aaa4aa3a7198e4d1cfdf79794347a7a8736323ae73f0fdec57151cede691aef9b4bf8cd4d0cbddb82a260df6fb42a196ac515dc31f82aae7b4b255610205ce7198101d4e79ae97ddf378dec36105f5c038094e8f6f9ce26159b30ea9cf52a855df45b567308cc61e7dbf4049b035aa29cf16330158d3c025fc5ab8f4cf762b76b8668263ad56ed76981cd3bf3be3501550a8c47e9545fd2ac2cb5aa3ad3d21b6f5fe95c073d8d3eb9caa156b1b))))))
(br 172
(br 134
(br 155
(pk 4 10 0x1b80fbc65774111caada68a95)
(br 221
(pk 7 20 0x3bc6d0c72aae5eb329937f20894a04061ae36d24291d875968a645163228625769e43537ce6d6785af99ce6539d4fe87bfbfe3ff6aa8a75614b2feb4d164d5b8c7eb45528c7ab1cabcf7df)
(pk 9 28 0x10cfa2af783aab212e0c26ed292d7c98887d66da519b8cc34db20c1e377d49a8b3112f38127ba94786ab3e78cc9d168c6aa723eb31a3165d597e05a90d18ddf31559cea60445fbf74abb719b2d1c38d9b09890c6e8b8aff3fd1d1b8c6e0df25b6253de2c7221844cd7d10cd42def8d56593c72a6738132d1e75c539c79a5219aa71ab2bf1c7feef29bacf8bbe9a7ba3cef9b3e9b857eb03b315c5766a523d7ee7adc4ab1fa612a2988b52b56d622b32383c55b36b39a5312bbaf73e9b3b516c3ce1bf59f4a6ac82d8589140adda6710ce2da6b7299891d15eef601c45b1da779b80ddf22abdcdc1bea3f45239e49e45cd54a4a96ed11ce68e9b9170373cda09b738fe88632e2ecc2c3522ff42e19ed239cd2680c8bf75b98a2ef601be91598111d97a60e6cfea745a62037d404e69f321d451a31ab3acc39d16989ec04a2351cbea038949dd2a0380fddb9118d1d26aacfa6e6b1ec2f958ff378fce5599beb2db262392aa188e04349e23e9b9ebf3da9fe3)))
(br 158
(pk 8 29 0x8eb69ed846309badee75b999efc5fc503a497ea40b237b31eedeeb28d98caedc50f6fcf4c2d33c97197edbce7b805efbae78478c765c6071ce68952466a5ce1327b4c6ff4e6999a9d1c374772c71b2c6f8b3981c7012fd4bbe53a393ddd73df34a80eefda7cd5e79195ee38aaca2ee94a48711c7b5f59926fc7ccdebf7306f1ee79f40865e72e388edd4654a8b42f9653989c8de9e19525c1bbc6365e9d8cd35f39c25470cbee393169809a73b8e34f659977eeeb3c7b008e373b1d9616471f583aab205a691c0b2478bd4b03fdcce66e758cd60919c5da059bf1ec54ba80f57fabf0adc7558cc4b639ed566df73bc633942a5a399c9ce950d496985bf4950f2fd28a4ee86a3ae373d96b8e7352825e50691f4dbb34e2df31ceb1ed7d01059f74d2556cf3f)
(br 198
(pk 8 22 0x7b3119caed8f379ccae8b23a6f3946757656ad466f6e451d7795cc4be39b7f8aff674619d3780dd6568a8e3bc4394a8a771bba3f77b2dfeaaab01963d8a6c395830f8fe8782eb8c057d37bac3c2ab71b7bc5dff3ba95d3de9d78871fbb78573f6677b06b7141bbebaf279a389fe6cd0c7b3dd0f7638e2c67157d2d016de5643216174fd1663ff9863f7f8e4eab2faf1c0774e38df840a38d7c67f9e986f61d9d9dc57190f10ce3568c5fe2ac887e79322569add6ff1e67514cec29dc37b8df9855de38dfcd07778e2633c15436ecc49e9ddff8619ef2cb4595ab703d16da051e4ca8632256855bc17df01f5d53)
(br 186
(pk 8 25 0x2ea51996aad7ce3d56d3aea29f7fc0b4d57d0c29437e623bc9f556438e8b94fdfe1e1a8a8376d45ff30799c5a706f6627906a8a20fbc857067e9651d5293c2ee371aba9c761bc717c1c7612b82e7e67f37bb692419e43fff518549f3b95d1695d7b6f3fc675f318f2d748618ffec63790fbe1cf62efa8ccb435f5304a576c6da4782eab6ecfd46c2e79f986a8655a7762337918ac7db17cc66fa7)
(pk 9 29 0x5a474eb573d9ac579d18fdf24ecdb9dfd52add516bf19ac2a7e2f818db56bc46e57168270d566382c8146e2d05dbc657ae812cb678e6aeeec576451671b08523ceb0f3ac0f7c6e55f6706ede16e63e3dc1a856993cd5322ff336bd8f763bf17cdfdf186fcfaa39bad9ef218ebe556d37a98035f77fd18e1f94cbab1d3b82e56b4cd6be6f73c5ac4ab2fc1e9dcda5a6b7597f568fab605ae80c2a33b7bbe38d894df6e382aedb1a8c86a8cf60f55854d75d3c94cad26bbefa01d88c40c0acea6f0b065c618c8acaf6d9f946fcc18e3e6783a935599dceb434eaac2a22b1c2a6e21bedb8be628ae7ab2ad93463a90b1cf3190ec63ad5c2a75b237e26afc6eab28d8bd8ad9353aab75a1affbe1aafd95aea393227b4eb7ff8ac93a9ccaecebc47c8b5ee49063957795b2619bc1f3a394bf678affe65fd64b7eb07e5a57f1cbf75d8f08eaee3aebbe5faf8ae162bb0cf3847323d1596d347c1e9d33cc8b6d8c6c333037da5)))))
(br 169
(pk 9 27 0x2dc4f311b855a4175e277fa03ff0c98caf0ba5455a33bf8621a985ddd96f4e690f2593affc1f7ede0d5f1f86cef99ddd5fb2c7aa761a4ddc3267359f79d6e32a0d47d66b26ff9fe04eb29aa86b15c317ca737ad8a6950fffc3c6b0a8181e532fbfc4bfbf10bff46e6b5f99fe4798f8fbdf25809357e1bca96847532f868ba8f9bead80e022d61be2c49645f24d4ca3bab5563c5aafd245199973d4e3f6585997776384b671e90cf6e79be1b69622531bedf847ff7ce7661bb1c319ad6eef83cbd1afe8dd9ccad861bfbea7a4a74b0c7373392917626903e9cceee2f838ec9997d63de3f3afc537f878d6d20ba5865f314c7ec4621669a3613bf86a70dfc915fbbea3079ad9c61b3d2a51519f33133aa9cf77eb17eb1b398e628ac2a0c4ac4433df259694ef7b4f29150c435f79a61693f1b3b42ca30ea73dceccfac2bb3ca9e34895476ecd1173f65a9924348e66c28b39cbfb4a76f96e9e53457901779697b0959d12be49d6233d3cec2366111f9c546381166370aa8c067b31ff3e8d5b2475b9e447a745a285408932d658e5173128bba21a387e3479ed893e72524e9c95d30aa2d6e8a079b)
(br 171
(pk 9 31 0x2ed97ce474b2faa29499b9e299f53747cd6c36f57c619ad6d98e4daf2bd762bc6c1634e757853e763a2cde964f1767d5f25db95e072b577ef82e09aba8ddebaa547386fe3b7b127d569e3aa8adb8e3e3619cf1f0a8a6d37e218586296072e3b0fbddf3e9bd157e13bb834ed494345326d3303b4c9e01c69cd0d5d2668e1347cfa6c88f667127868a7c18c8164cf6b2b836a21fc901c4bef3be0dcee0a7d37ca87e2615e739c677eaa7d39d2c071cf4894430b66b1c459cd6fce4f69916cce0d4c2aee95546320be7ff80a6f2580bb5774a82ea3099686f1f38bfa836f4c70dc0ed3df2a86e96921329afc03af8bb572b5754aa8ddf1d0153a038dda57712cc8f5257e0b95d2aef09a8e9460d2a6384738bfed2f80e4eabc9d1a574b4637e5bab5152c73a5d296345950e3affa8ad7329d2b77257e49d778d4e6e733d2a262ec07152fcbf1abba2c0afade5188bb41701d8807151bc687886259c57e92bb857be578545dc51bc3c8b2a5f6b67)
(br 154
(pk 0 0 0x0)
(br 173
(br 178
(pk 8 25 0x4efe3d74e753b49ac2a86499e8635bbbed50bac8a2c431f85ceff94ea80994dda2d26cf1e55d27559ef8ba77ccadf3be0b8b7efd74439319563ee38efe69fa11507c9b15269adf11913cbbeb9526d505541fea99b0b784ea9377d8f7e00a2cd9aa60c17322b8eeea2c86678ca4cc37971b7a666383aae5008aa4e6cd53c927be678f5f15f90e9369a13194d6c2be2ba6f825df37cdabcb181c2aa333c7a935b8df4e1b86c92dccafdec6b37a8c8bfa29572fa75249a37f39c777073a438d4fbd9d129ee2582f7c1aefa688befbea4cbe2fed6454af784f6866aa269ec0805c600bdb2c8f7c69c070cf7924ab3a0177f39ce3dd3a8c685f47152482bceef0d25a5)
(br 194
(pk 3 4 0x1bd466b0a8dfdf)
(br 157
(pk 5 12 0xcc1202d3a545b4c166f23ccd054933c866dd203)
(pk 9 35 0x1e6983fb4aec40a3731d161236ea71e8d1ab9e37d3cda0726d1d463174ae51ca3df55bd4b73936477386aecdeb326d16e7334a86a8326a744de5adca5168a1a095d99e3d022fa9c35a6066b0aea59982f772ba9e434569a4cf72bdb80bf12bd6eda6b796f03531c0e47451ea4d9069d58c5fcdecda6b70d73cd68b1b126e701ddf36a700e5be2257748e8a1b4a320356537dce051c42457c9605843d8d336cd746abc41273ed3672cf2c502f5e05947dcf09db8bf167e1868f57522b8ef1d1f5d5849e8a309fa2f955eb1a2d650745f4334b7886b1ef1ccd167197e4cb72f9c637dbde4351b79fdd5e8a73a788e04356e0d669f5015b86bd80d0903a46e6cd633f4051903409acd3ce018ddee09450459bb6cb06c98f493c8dcc19bec667896864f00bd916ee1bd286533f41b03f7c473d9bcd64369a2a4a95df191514e959b184e7a3c635948e38cd892ee8248e9179ba516cb7ba2854fcd522a193c9b10e9dbc34a5cda2c6fb47a666b33c668c38c926e667d639e3aecbe1ba8e3e1fccfccd8596dd85c66262f9ee05f987eda6a068173d631b84eca014f0699b4c6edaf71b36a18bb29dec0eefcd9ad77190b))))
(pk 8 31 0xd296ce66051b93c4d33af17cab8880ad6269901c3207be339517cc60b89b37ef518adf7a5957be26f8191404c7578686d5b3f13bdf0d8792a779ba75a4071f0e465de1baed460b8152a3f019c6c18f4efc2199bab8afb4cca0c62a79c8e3db6b99ad15963dac74e1ef127373be3bc638c1457ba9169dcc8a83174ceff36f0d5167b33c7a9e45378131237b8eb632d2cbfdf39c57a719cdc0aad93c5f031d306c4ab6ef8146e13ff3592d16664f659be1b05c7c66f0b02ef912fbf63c19abbe3fe620b359be0ba3aa78f9fec3a4baf0ff08e315abecb56d1f73abe9418e7fffcffa03856ee0bdfa7d431b9ecfacd2660c41f24e48ca2fbe4d2f82ec2a34abbc4aed77c344a1301c963733379be9d26a8e6c0dc179bfa06152bbfcc70c07e9bf)))))))))
(br 83
(br 195
(br 166
(br 152
(pk 8 27 0x1b467bfb52594ebb60f863c22ef644ba99d498bbeebedde8e806cdd637c05346db3ae555ead2798e3d09bff6eb9b4cc0532c23d36cb93cbffb55228962bdff5fc88edfbe4dc015267a61bfae1ea5d14df5ba59ea19ef2b8ae045e3390f599d6b1afc48b7c4af91ced575a634373ad54cd0ceb6d1b06d7e4b0110d9e6c37a31ce486f9db7b7b8d616c2649e307fe8f9b6495fedd8649933fed41ac28ac3020ca9147686cb83424574adedaddeeb1a3e9373db28a6fd39bd2f42b661974c059b1be2b8bd366b7cd6c97bc478c3de3c1b868f85f7524b3c09efe015e29669d8c4b35074b75956a58e284d86eb77f491a99e33937a92edaeb1ea8ce635619accd0c39b321820c132e29d31abbf8dfd)
(br 157
(pk 7 23 0x9102430ac6f9977ab47adebe4cc0624cbeac335fc8ada6e55a796321a9e3e0145178dc0b7e3397e2f337c51fabfb1987204cf218ba8f82c9e97dd86fa93357f1c99eada4df6daf92180d7e375f307df2a6279477e3f9ccdbeeef774b1affec2b47c66bedd9494facbf4ea5caffe331b)
(pk 9 31 0x7d0cf56eb5f9788dfe3daaefc0ffd5788ccec1aea571c8093d1a63adbf807d227d56a2b4cab7aac615068e2371c8cbae6bafc475fc389af8ea7dc35285409645be5e2fa5775b5d4e9cf2afca6027ea95d6370ad3a6da6b1a31e35df52b6bb35e957e37183232599dbb759788ad3bfdcc01f2ef0d63058e5d6157fb4cd424d5b365949ea7b6d7b8e4106393d94b6a99af15a6730aac635c46fb5b4b99932ac0dad8aed5b5d4d9d5db3eb6ef70ad387a0e8e4df7fafda60b33af9f4537d0cf6c0a392fe1bbaf72bbfd14334625c949b5d9e1b095d72ed777c8b0eb6679aedf26a2c92d567cc6a25197b91f5315e7457bf0a9c1b0c6a23459b338c30daafebbaff06e6d7e57338543feba2f1e29aaeea01b4c2a048d688cb1d49a4b55894ce5e0d390bca60d65cbe2f0bccbbf8a6c60dc523f78fd5f8515300d2ab71ef8f7c4c824cc78d6a6114b355fd0c86d7eb51e37c52e53294d8253433175c1904eba944a2a11f96521a1504ad56ef757536725d0219c65963d5944aa34ad5a5d6eeebec63ed58ca416731ae2bdc36ff43)))
(br 154
(pk 7 23 0x12f36624107abca206ac5ea700a5f2cbc12cb47dde950ac063f92c86aa737ba495c326e3aeac33863f9886fbe4de980ea300e374d9cd711fe8fbad3a4d2b466ad0caeefb680a5deea32abbc7f6677c61a9d2eac069b01fa7fa9)
(br 169
(pk 9 35 0x1f17d04c2444e5c967b0aa8c3caf4790ee0fee97efffb2bc07cbac66b23d9c2edd9fe6765a5e4c61a5946488697666d2f0265d8483cef8c20c716147c64c4c775ec97edf6581e5d97ed59b3ad44412e8ce31ebcbc2ec31e9d15883db4b2c618ece4745662d74b09bea2f4d1db4b12c57e69ec9279b526c679e04a1fb4d44748c6a0304847475b07e6d8bb2a31a9acaf6aab6cb73c650c2b6fccef2b5df5d62f2688d99855edd9899e5c6f22a0ddc319e4bf3f19a197ec48f613064d898ca5c066d0fcdb6bf22cb3ecb8c926cc97c7525c4a124925a184af625f447fb6c926a63ab586bbf2597b39db2fd2cd6823dafd7c43ad9852ea3493d93c7f7724d96da4796f7e66972fe224da5cc4de679eacb0d7df3c2575be935849e5f37c8f0e9c35ed08d9a7468ffb3b0b0c04b31e32f163091f9e56eb528bed2e23a73fc674332179f2253b39b2148c7a3563a91f2afa256151edb10dd6fb23c4bc9b3bfc6546fbf53e8981bb323314bf3cfbeeaa87e3048e420e4dd55dc7c882655d6356380c3598c87a967b1eedc32a2ee8940e77c965b8d6cb2c0f6cf3cc216299834cd457119da8f61230a6abd1ed34d8adc77e81)
(br 186
(pk 5 17 0x2e8ad2ac32f4ce155f96fde1c6375c47db57535bcd77c5d20fda0c4a4d4e8dc5d8183c07)
(br 157
(pk 7 28 0x283af8ac2964d5199ad4326f51ff97cbcfaff775cf529347ecb2fafe751f20a5c2f7f9180ba8ebdbd574be970ac0aef26bfdf43c17ed572ff0c4b894a74b3992e64bf53a91ccfc3f03867baff5185ebf67159c67059bd7e86178df58e404063731)
(br 193
(pk 6 26 0x19ddf77af147dae08f5d6a7b4bab60bbcd5e2ef2ecbec2ef97526334f14d190d6ed30595d48d51b6405ef7719e15a977871d5b3fd7d269720977ef0163abc5dfd6e8fb8cd7c31917fd)
(br 190
(pk 6 26 0x6c1a71e056bf65c4a096d21bed25a66d51b1d41209a599c3714718153c03a7506ee4ae88c93441bf12cbddf35d77c30cdb89769fd1f80a487bba15)
(br 127
(pk 6 24 0xf78acd967c878ca5d6aaf5bb386c7befead95c512972cbbb307a293ace3258ca7dc6a29efe4123283c35e3f42a039344abf178aebb)
(pk 9 34 0x950f2fcbc0abb8eb495399a5caf0f5b84ca7183bb9fd2c835048c23759a8edb8febf4258243cbbc552fd0f40e35a712ce28b217d9464eb9712c95fbee03edd771c4641286ee96ef79225be446bf7bad52e4304a4a75dd268bfea01a1f4e25294b8d7ad7a29f6905acbbbd883f604b30fec1f6f4eb4b01c6d25be9de95aeabcbd4bf5aee17aeead295be39df8d037ea94cd0ee039771085707b6c0943b85fd55299e57d8dc19be26028e2092444ab75afb8d436c5fa92fb0f7744b01dac7d1aee9ac12bb8d44a9df92eef6e31b8dae362156706c5dc7ef735b39be6f6986c13e690415bbccc82574e9220500ede320b2f9766b9f5bb8c86d3a346a4f69f584bbb9771f2e562151b8927e5e15a2f493599bdc718da284cd76737bef5aee153104d7e105db394b8cccbba1d3595cde8fa75cf27922415babdd6498af0f1ab39777192a4d9d3dd381f7e370a8be8c2bf9bee323192e852f3426465f51d6c2ec913783f05d74e8977e2edf25ea3049bece19d7ec4426348c1e370a9ecc70c72104a332fef5879466733cf53302bee19d72e52ddc37df)))))))))
(br 202
(br 169
(br 71
(pk 8 21 0x47cc6e7be55b334a2fb36bef9e748fb1c1abb14c093a637e31ff024336e2a0e2b7624efcbfdf5923e218f7b39d1f0d1faddfeb95dddf474033a8a0f3da58e7534daee674a896adfd5fe027b063fe941bbebf079544a4d2ec8cda3f0465e68ce8ce9aff0257603c99b63e1fddc49cedf87e34db1598641e735f577f12c6a4d7e0d43a45556583f439225a7aca5fb3335cf15ece23688bc877b763aa9c110d5b182247a789bdfc930f1272ac25358eca5949fd5163daeaa3ebb9b53c356ff487733d875770d5952adae7b7996a3ce739ce3d498781cb715eb)
(pk 9 31 0x17def2d4e47795650caa269f75771f90caab70e4eefd9aaa30587324f28d2ca9d2393a83c7275a594769e55539df6dae79469c32ccb79b0cbec3953ed5ba486a794ef63b6f67e5be981b74e9b61b08db71e3d0b25fe73ac0ecc111ca492c25ac7c79907286162883c075d85959b559a73f7f518725df7467b4f673854f68f2600b24701dd0eed575467b411e777f05976735dd1f64795b71c93634b70386de12dee49e1e9f808dbc84711eca7f995dcdb0588e340432f6239f9b5876e0048ef232994d90d7711c6c16010d82edce75b9faf8936eda020132f992643b9967864f619c2a75d98404a6e701f4c321c64d6ea34951250963ad2cda7108311c593dd38954b517f9bbb90d9b4511a5d9ec2a1228d6ca76982c726585966337daa88efb66835f69b2881024b7511fbeadd91d25e381fdb4314404f68b2660919584869b6981e29b4aaa37f9e52453e713479da73c9a5f3be362f6626ffc9bba6d5946b4c934f276e466b90dbfccd71f14cb02039df1f543ff2bd9c5e6f990a2e7a76d35434863532f0dcf2780e29810bc1664328a9301c16d349ff4b0679e091881c9ef68f))
(br 171
(br 151
(pk 8 30 0x1b246071c69ef7245bd7c9bc2a62431988cc894232fdc71457990f1c7dd0c8e696628e58dde5f12cfd1f0a866fc68325ff412f441e05337dbbf9c625099ac9b5e579a97e9c2fcc8d49a950d8fda6472353db8bf52ae16e34c96e05574072b948bddb8a01d4e7e0d5bfd476cfd9846aed78075f11c5596ce0786cc54abd047a74b7b90c16511b88e8c71bea9eee08cc90d5d335f97ebe9351aee1bef81b03bbeeeadc8633fb51895540f53003b305bbf26faf729a8dc78947aee83d6e1afbff)
(br 74
(pk 7 21 0x6cb77e57f99335cf73916ca3f6988f963df9c6cf719937740da3a2b8c8a3226023b4e6a21fb4ca632eeb64a21b39e4ce3257d80e24c5ffe3f76d9619599478c379ebcaf8a7f81c8fe1ae467718f23fbf2e42c8b460cf38e395fb36b2d4d2cfada38e2c95125bfcf2928776db0ace6baa3d06d17eaf7595cf1f9b69c6a452536d18360755)
(br 63
(pk 7 17 0x2eeb70e635b6e4fa644dbf2542a62ce0d71caa1b4fe8fcf2e79cd774e25c95d7e0736beff9b41bcb119fea4ce65f7cdb24c56e1c7b69d541adaff532e4e3371284a1a2fed178ddcfa3db5f6e3d7749d48f18c985bba4302f6afd6e13cb1aa8c93fb155dff7278da6547fed373ccb3f4b)
(br 52
(pk 9 35 0x1e665eb2abc8e360bb1265c7ca0f0d6eefe3f69b7a576173c866d57dc82317ed57ff85ecad729a778bc0e17a58ab465c98cff370a855474ae71a59bf5742a0c7fe6e2bd846dbd7c9de46052e39966a1e5f9b854c5bb49b903e8c438f85558c6c91269f5c6a325854ffbf612f1549643518557e17ba9751e8992a0f47c17530fc1b23b33c93ddd45495947aa0fac79b346625c89b0eee4e8ae230f17bbcd645a37d80e17f4b6777c05a59df49ff86a8c65967fe986adaa331b906c1060b35fa2dc68cb4c968e0de88c70defddfca762a677cefff2998c63db3e9e56568ddc2a5b92232951eb3af86a118f39bcff49a1abbeaa2abbe630a6e5c60b893fa55455ba18cc3463fd128aa0b53ed530eded268d79d6e8a66836e3612f36822734073edba9d96d319451b86f7f0f44c554ab386a31a968c6613f6fd05ecc07ff0d33a9572a339aeeadce22c6ce03b4d6e49ff9557249f7d1f29941bfd7c8a3f71a5867630d33a8dfe1377fbb854e5)
(br 41
(pk 9 27 0x5efa058d18cde0bb447f52846d60dab847725ca18ad07ff9fe0f2f534b903a8c17ffa589784a0f0c4318c2b01c7f5184c971f12cdc2a5c711bbe1b036c6e54a8e91d0addf658c998dcffb9156fcfa321605a58558e315687e7fdf9f46cfaabde5caff088e9f8aacaefcbcb952b6d18aa355182ce7ff196591c2a7a0ac37a2edaf8e3d7cefe986373964f76cdd9902e9c0a31c317f455ea32ff0a98c37e39e4cfa1e5508d9ff84636a32fe9dbb17c65197a5fbf4e988540f3717a2603efd5e7f14cb71b56dc8be2fdf85c3319b94994f840a489ac86557184bc2fab1bfc65466f32c6ca3b72fba8ae1a1ffd3101c7abf61a4817b5df51ddc4a9e8d5f692da6ab8f7b99abc8f3e9991ea36ec0e84cc96e8632a4d9632c6ddcaf6f16f7e2fef9ac471567)
(pk 8 23 0x707df38f147dfb73fd7266fc0b5bb98f14bbe0e97eccefe5996667e1b52efd4634259fe982e336d1b30ed94d339f68f76796a353a77530fc951b4710c5b8da491e0bbaa53658fcb9548f34ae63ce7f4d311d882fb619518a93a02be97a95cf6115a4607f8e151b82fe7ff61ae43f8f8ce15431721e4f01d86ffbb8864f619736e2f2e5342b6885e46c2038d8d259499bec1625459172366a0dda1fd3a8dd53de482b26869e867bf77c36a30a82e4c7d6ddfe3776c2ad373eca5f998fdfe07365651346c0776c6a1597e3f6624dbf7d4e6d0f5504182c34caf893fa07beacec2b92bd3cfba60b4513eeee79a25f4b2570dc60d83662321fc86d977f77e770595546a718fdb3bff6ef4743fe1b0af81463a2af5337f))))))
(br 172
(br 175
(pk 9 26 0xce50cf68ccdef79aa1279430e51a57a3e9ba5025e3ff9b4af0f7f919de6780cde3233f8f99913d8d4640967b6b8cf89cd6583cf6f977bdce36d4ea0dfd4ae0f09bbcd6f9395fe63bdcf1d4b09f3229ce7467b7b2df56d1aab638d8ddc1969d391544e607db8ad7b18ea47b7788d369d7be585736ca617619552c794505944f6926f191459ecb1f352daf71afbc7cedca66e34d96e701bb977644bbf780d72adc39f7cdabc01d7a3a7b1b23b5b0dcf7789bd6d0d9a93bb231d1d2f44e8986decf37ddfe49551bbbc32d6a30f17a3753ba81fdefcd49738f7a505fbc5ebfcc8f763c8ffc5f233d5e3f11bfc343fd32de49fede1b8a32c6c8f86f6a6c160799619bc3fff4915bef37431ce733f2746c9baf529968636f6c2e6f7f9a66ace54a54741f8de18d5db1b86f774e94c6623b8d3ac837f8bf9ec172186c43b72dfbea39b14bddce3701a49ed8589df0d9ec3f1aa33333c8e53791888ea6649b5b936a62a8ded5f)
(pk 9 31 0x4e9b9b515fea7579bd5cda1caa621fe34514d9e1a4d3d9f1922eaa73b93bf22ab2b2f42e7c5375fc4369a6c678fcf29229e990c7bb74b5f03cbd6133ec7817617c5a67cdbc1cbf17b819750a7b4de9657dbbfc091b57f01abb11ec0b5f5bbfca5ce08816b738991b55e54ef1b941ced6ccace71b2791ccb53c5698c96d99c55f76b0ef6273595bea353580fee4d7755b1351cde955068e824b1daaa4d0d07fc81c6abb69c649d51d0d4d8abf1576980c65aa8d4360338d4925ece4638648fa99df5bcd95c396f452bec7b1399c1bd8d408d6258c2de721f9b65f0d809849b520c5ea195e0601b58be1b32f9cf2daa6218f2a66589f34afd9144643a30afdee756c86796cbe4be718beceef88d98b73223fb8fde5775b21b05822096980ca2197b0d7d808e454de97718d55ce470d50695283f36ba1cd2c09ef46795ecccd35e81eaf47863bc40d3f7cb8c18dc666bf795715e5937ba226b0d3a065fd8f00d7c4315dc60f3cdaf18c25db85e6cda2f55d5fd846c576b15c03bf3bdb5f6c31b2f99918353bb44cdb4649b433066f61872b382e0a0186a283c54475b472ae1b8f81fdfa5))
(pk 8 30 0x2bc3d265705d78ab6dd94a862aaecf667be7bea701cdc674d3aa6f621ac1efad931af0b01eaeaf5b989f862ce052b80e320b7da4d78adcaa06d139ffcff01a74656e02ad957bcbbc7c39878c7ff0580d896d18e6eef36b139e757530e8f5bd72977052ab8c051df0f50666964ae8ffd230e7feda9d3398a4d4e038cae568adcaa4d11af831f9c4611b8cf60b77d26da8ab76ec232ba2be4a53a5d9ec166397f4aa038d8f8919c6f91b80b77c2499c8f90357d96daafe37ef29edcdeef82e02f2adf2ddce8673869ac6ce70d8bda7af364b96eb4186e5f03fa4d2bdf2a30d0d80c055c1e03a766c0243379beaf2dd265dcdc97df0dc0c7a37c8c719f7be77c9948942b4e9347f611b154e4aeff31c35f8545e53))))
(br 165
(br 152
(pk 8 30 0x198132a4718e3466069304548055bd934fbf812e6fd1ac51698227342b07fd6c86a5867f414277ff9d4d86f79ae9a2513bbbfe9ba02393be4d767b1adaeed92dbbfb16adf4daba3c6d111814646f8c7293a70bb33079acf7f4654e5bf395a6e88da260cdf33c4c03119761b861764def4ad78069d2b6bb2ea2643a021586603e3d77f05ad5de7bfb2a739a8f18e40734ce6513da58949a012ee3aaf02bed7cfa77a752d88be6b3e2124b6b86934bb61bbc4662ae14b59fedd0198a3a57bf19989b81bde8e95cfafd06a299e3f4b3783c6baf09817ac9dcef6382c320eb78c1eb7745f653b106f58dd1bbd60337efcf67587bf57c5f759f8df3766cff2ecdc4d9f89e104a4dff6175bec9)
(br 137
(pk 7 28 0x49a2afc2a096bcab2b2f41e623939a25ab1afbcab3126a9814ae127cea47e395593c128a96499df528e7f8940a5707bbc8e1577d14dd1cb387acb025ab2d4447b73d8966999c98969135eb6617cca25b813d8ccf46a6f31558967b5319f58a59647adc8fcf4e25936a6ab1a069aaef83c052dfe67a4c112f47249d58a51c6fb7a3acb2ac8eebb735d4c23665bf399)
(pk 9 24 0x930db3129763f2586bb6150786d8f4dd6edfee664de375aa1e6c7263cb34aa38cca6d41e70d1d6afa865093e65d894a21b4f0c927563c6b1bfd84bb2586fdb4c720b30ca2931df0ab670c651956cab66c3bce52b530ccc6c17961cdbaf623c5057fd70c7e088c95f9c0b7b0e4dd2ec260b4d8d39fed15a76e2d5152d6f24bf149262998ce8bb6610b0670dae13af15c1ed76f8494b674eb5d5e95051840f93ef3bfe29d5798b5e6c453f1180cc3560b332e926dceb5f199cc95fb6e86bd7531997613079bcc4a75b144af8a1fb30d06a58961e0b37fd1bda66e91e1ab72965f3d388e5d92cfacc61d5a99df2955fc433faf8b7465e1be8d66c7b7c59cc37d2ed5c374c8a9f14d99f085f5e2964d77c72052ba297a2bb3b0bfcddd71cec3559905496af315587b4d3603fa20a6be679b17d7ede0b1aaf653a6c9b671a89544e733fe30d47b6a0cb7dac6e8c94c4cf8b5d6eb57386a6da7a237e3a13544358e2b9ce645473eb948c866dc34ddc332ca56e65f38b7d9328bf6295949e0b21eeca2ad4e6b32e81)))
(br 166
(br 157
(pk 7 26 0x156f91fe23da6405d87afeca6a36deb12b094c12bf259bea0dbde73e45608dad15bd506735b2f725b2b9212d5e2306b2a13306c3569dc8acf5f97eafff2dc7b65eb4d0caec3e537ad987a5337df249d5ce8e4bd019d6ce119b8616397d8918f5ef947cbf0b8564502f63d12bf3af584c5fcbd1c80d3a37ef27408e78f998d8cdff5b)
(br 152
(pk 8 23 0xae4d4b1ba3a35aef5c1e82296574687f49b3c2673b5f59aef64ee37d3254e475c5f718e367c8dd3a13cf4cb32bd9d55b68a3ad36f88bd6d31ec7c6399c0c5e8dd3b86a740e86d5d47c06f79b4951b4d5fdee66367b05869f2315254e32b709503eb75392336175ec63992b65ea8db5ee2e90ebbc729233b97dbe3c656c367a4ee5d6b78929c6ea3048f1b9d1d6783be3953e6b643adf1e86c238dadc39bd9953b555cb77ce18cd463725945b5633067b61d0599e92d3538ca2c9fd15c9dda604b9a198a4f194264567fa1ab347d864d2ed5e04d14ee9d12976af1766e61bf58c364dff)
(br 105
(pk 7 26 0xdf03e3c6574d875d59a92d78a6fe80f8601f64abd1399f4df7d8bfa6cab8f8dfde97abf9519ce43d568eb4b33d71ae7acb5588ff46965b181c64ddb58defcecb00ff94e6c3ad16b8e4346e4c9d5b2731fcbd497ba8cccdf7786df5363958d3a576b86918d14b3306ec6bf8a3d897d6167d49e0b1c9be8ad7b70bd55befc9b84bebff)
(br 137
(pk 7 17 0x2d51ca4ea9482cc9868a61ab3994bfd98a48e394d80ccfee3af9d56361b81665ecff2ac8c08ffd73da6c3deb9cf3726b561a9832e725b2b059ae5432bb01335731cceefeeb329b1cbaa7d6d41273774f68a2a02cad472b78a66abd33ba52b28548e8ab7699cc6837e5495324aab8ccdcfaaf4cf199c8cc6f1dd735fbc45d79b2ec075b)
(pk 9 27 0xadf2fa230ccca3a470d495194d3a57fd04edc92b71c6d6acbf1be373ec8c75ab7d7b09e37fa67190d57013f4fbd636193914c3692b751a77292ecce7b37d7e7381f1c86cd8efd735ca6e70986856cd46031631462916d5b24f1e99e7d5ec78c267ca9d392a35d519fa2b8d9ae534a80feeb60dbe8ca4a8cbb1badcf63e35b0d3595bef4e88faefb14da6cc966775d3abfaeae60b7ffd259f515adc1126fdd959acad848ca9beadc2b1a8caaf7bca89425ab35d3412d5999185f31ccfea54efd7032ad5b4add4af56d56664d9d141ffaefc300d86735ee9d35be4fb2ade8224d25b2b7788d5c5b9ea7b85fd15f5d6a9b3dc511d4fb2a57774c3033ece9edf6ef26c7400c0fabdb2f926a6c4df91d7d102303e507f0feb5d9c230cebaec237f9c95e8e9ec6ba60461f386bec4aeb2682d5e373be6d85ae6dbada8cf68ad315)))))
(br 207
(pk 0 0 0x0)
(br 155
(pk 6 23 0x70dc2b761a293a048ece4740894f6c24d05bfccd58e432bb312ffbe05177de23ab96e122ecfef7019d74613)
(br 169
(br 137
(pk 7 23 0x35a3e45325affac675be47ecae4efc16cb58ddb39cc91e7562ca8cce4c27c976cc24475382e965aa89848fd311fba7fbd8d72babb32348a32c4c27b5a99b4c0805fe321a7b3323db22399aec5eb153)
(pk 9 24 0x1ea25e59637d233d9f74cd55a82d6e538cab2846da479ecde64533f1b44732f2fb2bd1e3f37f38f23cd79ea6f279e314ce44894e4c6b75d741ad7a3e6f1ca699d53bb38b52fbec8cfb6f809bedc0214fc5edb9ce267da3a936d26a8d2406f937a9d7e6f0c5756aeb538664cf50df9c5ecd8ff0c16d3bf14fe55ecb6f49e8f80fbed6e6f88c5edf82360fb63939cff0d85d6d31b2bc47fe739ce6b88e4c5f32de8173786ebaa32480646ce2581c32bf0bfda7a20c84abd1bb126f6b275859cbb0c811bd4ce7298d97f5e4d1affc8e9195e32ff5aadd849561a72559cff1b19f0ccdeb0c730ca753e7f1c460ff9ffcde03f4237cbe2f61e61afceb5f80b386d6d73c79d37d793aeb7c93744d1191bb393be502c869ce8e8a2365cd812bb24c46360b7fb31ac2dffe4f9c73629d74ecb0197a3717fd784bb309ffcec40791993ac4dff6701017eb664933a317ec54c2f79e74af7fa3cefe2c635f1cc7af3d50e3af15186726d404a7f462d1269999cbb7fbbe02fa230955))
(pk 8 27 0xddc615e1331184dbd12c132445fc2b7c93c66bd24cd551f23a1ed78289134d5f857c575ac5fc6d91db266324f1b87a0a8f9be5423a33be4f49379cd3d495e71f99ad4c587e92ca8c9ade8dd2b6e09bdcd6f92feba1e578c35ebb595bd7d58c1ef288d6e488d8b5da9de7097ce9105aa9b2644b498ad339d9891ef84b48afec602d2cd449b3668cdb5844c6e1acac32e70d07adccd6a071196f4601d6a355d8d547ff1ffced365999348e1a0388d63d95a28668da20caaa58974e1f3557195d6b33c0dff5d9fcfa8e8bbbf37e18462ca8aabfeda7388c0e02f7cd6a339fe8e7f2a58071f8d3fcd68e2395464cc96fb03f440a5f7196acb0d7d5babb4e3bf6e28cfd2f0c0f3567))))))))
(br 172
(pk 0 0 0x0)
(br 102
(pk 0 0 0x0)
(br 76
(br 188
(br 166
(br 234
(br 77
(pk 7 21 0x1bde7fa73a97ba9d24cb66797543dfb7f9a76521fba0132390badac3d58abe75395afa92ddefb2a80e71998e768c3737780edaf613d96a7fb3606ccf32bb665fd51a49c6ab3d936cde518efb793ec4b4e659e8cfda69d94b4327b67)
(br 233
(pk 8 25 0x453267990279278ab33db334776acd5779ebdc123d40e31d9a6d6a190cc5922f4271bbaf9db433bac877932d23429beda8d867c500b5437e5064aa19f28169cb145dd45795b56bfe0de98db6cccb31f5cafd34d84c4af734c05f6f795229b916acef5569147aca34929baa557593dce32f70b8f756ad4f44bdb4e0ca8dde394a75a9ebfd8e01f0ca7b3da47acd8cf3724f58b563bdc6ceb69250ad51b3c5d694dabcdf18e3769159c6f89b8c5bfd58ab4fb53b7b4cecbc3)
(pk 9 25 0x87017b80598c7389f5ed9635c09900d59f6a6288cad45d0383940b98321733c07779bea37b94ce7a48a5799ff096cf7582e6f95c4fb555ed1ea539b1f665969227d3e18f51ead596719ec33dbdeb65ed2b3254600fd66e2e80c3d31cb4ce0f6bfe87a271b4f7121754c2ecd89bfa366d2aab8f50ba7b76dde03b6bea49e4d5321b007bad3963301c2402a3d37b835ef4e7d86db369809169c6786f2caf6a3b6736ec5d53999bd558a1aab7f8082ec3a2aa9b486c55d34f871cb519e438f57b5ee732adec053633b7dde55a9e1f7f3480ec721e54967fe10f6d75c5fdf11cd86f629158f795a8cc1fef01853ae665e93a3439fa856877554603de31997c6527bbd59099adbd4d12813e97d3e9ad8546c702e06158bfbbcbd8e9de4d23ba5bc615894dce73eacda57605ca7365519b4d154ecb0d3da6c87a3706925a4ab492cd2bd17b84326eff17f128cf4f1ae480d365d95587f75b)))
(br 78
(pk 8 33 0x17c3d58cf601cb03ab8efb0db0ea97b8cd25b58955692ee825656d5a8653da6932d465a6071ac0732d9cd8a412ee93da692fafb6599756331b370f6a3f4f9b3ab837f9bbdae6bd25e9be0ed4b98ca571c825ee92ee8945a66b28e7969b6d03ab513191007639cc7692fb03ab2cab4d6acbeb114a4cd7ba8b6bba091c56a930081ce60749e011b24e994d542d279ed6a556ba4c2d1b0c899366e3f9f5865eae3)
(br 186
(pk 7 16 0xcd4e03809149353e1974abb195c53d730c542637c8735706e7498540729d6c31e2891d317426e31ec9e05fb6d3594f28a932d32d15a69305c71a78542ed58c8534daebf80716aaca669f39b8936633e77956565869e5146ca31c76add9e4a7074076582e9367)
(br 134
(pk 5 9 0x439ece7cea797949149b9d0e6b4590d61d797b7a6cb)
(br 171
(pk 7 24 0x37a32676578b9da6bd9d596afe106b18178a93596ac7a8690bbd6bc69962aff30e987be1f74a5b5feafeb569b5db26fe306d23075e9e1559e7aa9dcecea1ed7f6f5feb2855a68a93c3a14f6303aab69acab53d7b660c9149b0eb0c60d9e07794afee3)
(pk 9 24 0x6757d2ba32a76d59596dfceaac941bdca59788be70ce65581d5fdae34cdcc761a6996d35f1355a01c76e70f53386ce25976675c37d573eac6df7756527b03b8df2d7f9864953dafe4dcea678dc5d2289cb1e9b4b0cf5718ab03e668dccf7da49ada5eeef0483c31be5f69fc8be7a532b4aeaa3e7e9a6bf5bed9ce35bbd1f34808bac72b6b50b94fb4d202723335aeca22d35f05d63a44ab3b05dab0ac745f05c6b53c219293723ae32beb84aaa6ec3248c53ca4d96193b22d39c622fd8f1a79576a37c92cfc44953ba04a4d505ddfd6ab2bdd63499ecf465f39169d46fab5dee66324b1ca7b38f683b8710e6409c6a71a14d3e9804c7269be7b451db4c35f62a5a15a328f6cf320da730e4c61f3ed3d4321902531e44ebf9967b53997b5be39e4c7673b29892462802c8b9cf29329cf5ee4755a1700fe98a766923d43b684c651e31b97d2660ca601c32b5fe7bb514ec3292b4afdb1940315263c6d33ca7fdaf))))))
(br 165
(pk 9 29 0xab39c03ee3fa38e4c1e1749b277e817795ce70f19b2e9cabc329e4cd37b24dc75e55b4895e5059cd4e5239926587a7e3316cd93dde6fa48d0e326c253bab60f75fd69128dc146607c98182740f8d5874973b8d27f4fe06f71cdfd6926e483f32f39e47f37c0693132ba21fec343f71a9c04fb365ab79f42ebc3f57bd8f20b098fea7932bd2c8293d2c871998e731980c96e70273c9fd0fc4cfb241e34feaea0f09aac68dc03df75ff8c35efab18699976497186c05fe4f8a617f81caf0596aca679ec71ff8967a38e4c9a3cf38e3f29f4ca0696b9c9a373d856ba25cb23daec06de61b8e21d44f7f62ea39ff1baba0b8b4bb610541dc3d3f9f5830b586cb0180efb6f88a7b07b0d2c9f561767a678fef2a0eecb5f474c8fb01ce71a7eefbfd4e6f1c93714357b0feca1fc99fe64ff3306ff5f2ad965f1c9ed16d59c87290456527a6c7e190239944641e6f86f2df1491b978b0da54e55fdbbf93f9c01ffbde4d8e26bf381c12a58fdecab658080ef293c359a06f5c3fcbb553)
(br 169
(pk 9 25 0x66876046a41ff0db2d408699a1ae10ad3036b0e8aa309a49ec353ebc6ff290e7d7940a8d15ea015ab13efacd2025aa79ec370c7f868ecdef2a4c71496d1ae953017b40581d6d5f5da790fc1610632b3699478ea7a9164808179645658dafa707f4e29fda49edcd1040e01d4ece01c51a4d042a7b369aa1c0709969261e530d46c5366cdad765bd288e2b2bba1a6d931a803f6b8645d322bd435cb3d805b46a65438be070fd9c29d062bbac33da1de49eff4b17c0b5561c722b35864b7c5d60f3acd4f6efb5c8f99ba4558ed795d9b0d4a6cb308d0227a2a6da65ac38d94ece123852c94ccffe154d0fca232d44fada8f4edb2d6a7e1eb230e5aa4f08514c9439aa6b543f749bd324d6bfeb28dd9456a6db324d6aff923b636fb6249a62b18fd24a67d4cdbb774273643b78dfdd54f17c094389eae8f42a93b53eb3af5c7339bccb9bc310e7af21f9e43e3366d4d47ab1bff68ccda7f4e00eebc451b18d196510493cf8fca3f999eddbcad30a21b5f8754eb29e5ebce12c2ce7ea9da58b515633f9aca6ecdf09a9dbd0ed55e586664d356bde53be16775cea67b7a9fece3ca08f2be05a781726da83b99)
(br 154
(pk 0 0 0x0)
(br 96
(pk 7 25 0xd25ea4595aab5c05f54f258e7ebc313dbe759b67583a2789986bb0086c2c6f05d26c34e6718740a9ce6da7a19809ec1e73af73b0dea6921db5965a35699a7ce73079ec367e34cfaa7c38de3f4b2bc3d466639010c74898659312f5c931b19aecaf7b01bea2b8c4555ff008a8cc0e176e306c04cc6ee76dfa56d865f3f80e1502c3606679b)
(br 173
(br 112
(pk 7 35 0x5caafadd9ad454eb293d26eebdc4acb739ec0bb1e4102dd6d735febdcd6deb9c4ade144137ab7b2c1732b3a8c29d2684eb63b3bf78b31eaee93dee7b65fdb0cc19866b7d5be2883a3d4f2cf026167b49a9d96e71e98305ccfb1805d8dbf68a2da4f3dbbe6b5e1eb5fdb17e0ee029fde5)
(pk 9 28 0x1f5cb379e4cb090d3bf80f39987e04d601f3761a9fa14d7b9ddfc77a437fb1c47ff46a329343f09311af48e43df737d38940fc0b37bbd9961bdd0fe48511b9f8edf53d9ee2b0d1ec3813b41c67e2bdaccbf5d714f70d9afced28a060dabcfa77f1a7de73f1c7b5dd7ba2d94950d83d65b5f9c5d619cec4f68adbf416f29f69c1b3f9ce07260fecd0e3f010079d65538718da9c059b49b7e9b649f7be379c7a75e00d05b72c876f4ec93496d7962aa98666739db12c3e9936a273f74877b0fc6816fbb5260cc2cf35edb4e57c54f1a75e5d93cbe1a7b1763155718e3352b70f460a3ce7e926da73c93d26595bccf15eae6f6f8544c488675de9fb4922393da77aebbe6f2aa9c658ab7a76dc6393d9966aef954de6ab7d9c063a466ddf35b9c65663d775760db7a3a3b6d53868da7ece0715d499c5d6f73cbeca472ef98b2ccb022ae980d3fafa724db628340e1eb5e313f1a80bbe53e9aca01cb01cca4f4b))
(pk 8 27 0x73a2b69f8d31f61c1a9bfb39dd150596330b0d1b41dc71d8d7885573998aae752c2641e66bd473954072ed14becb1b32269a7af161a9c975d76c4d2f1fab68c8e1718decd39a48aa8aa4a2ac7c7627ff8dc55cb0d1a79fea296338c8a7e0b39b4e209c62094fa4bb2f1faa269e7521cd585fe379054f0774b1c6491a4fc3062a4de7183e9d868af51045558d96936d43a74c2e3739fcc82f75167561998d49dccffccd793bb4c33ce3d5a666c2070c9d882be77f1aac67a455d9fc3be9d2d860f279568c3f739cf4e5d998cb2ccf21c9eff62256814825dacaeeb789801d15ce0535596668d2aa9eba35498c9bc33fe307df6724d96af15)))))))
(br 166
(br 152
(pk 8 32 0x6857526604bd1c86b46ff3128f375ebcd61306b3836ca7a01c34989d3df94527b4d37e695d418bac4aee31be4531f2f9f67403864de227d679f59c2d6b098fa055b2beb8532e67ee3dd49ed2586fb1c80a8dbd9535d34f7253eed6f8fa5ad397ccd5b1abdc6335b7df60219af61be41ad73d12aec1ac0519faf95cac18955ec33d454d9ebfe34c0f86403169c32d67b115896fbddf29d7f9b3a4c630158309bfec60696b0c266b4d809c7d229526b0d36257f81d25519b5d4ed905bdd655aa4d1f699262f5914dc33328ac3268dcaaa312bbafb33a48b5d67ffcb117ba185a49b30fa06cc734301526151775d64f15e28e4eb29331a73f4c2d251b)
(pk 9 26 0x61a19a57cb94df050946e1621d79f59d583452b5fed72566da4c1c995ad719d6cdf4b9ea34edcb399481cf5d4b0eb65f6ed36388a748255661ed1a65e987d5bf5b21bed874099b5aa4a3eda6d93231f14aea2aacc1b3bde9c16b5c64df0d013f5ae1aa5ef4e677fd8cd29d77a3ed75305ba53ac35cad91ba4d874657882dae76d14652bcca4d9e052b5fe9b4f0d835d2f7618e55945190f7fc61aabd20dcda28cac62e8d35f5fcfacf26968374a3e8dca937de2fb060d7e8ca31854655b0babf3a4a8be06157d496ef4d95a9d570f7fc7d9d531bdc20318e0933453d93d762b786aca456ccb7cc32a3195c574ec7c18cd784c747cbe8755b4d4c02a9a695615e5c69ec6c63bbcbc6d3452799922795395cad0d9ae6f5c089da7169a63e7bddc329ed70d95bd6195ce99b12afe0347ebcdf574c732252051fdde245a54e32a36d1753aaf2f93c2ed5969855e3f97c933256712ce1699f0c37276af4cc2ae02ff55))
(br 176
(pk 7 22 0x175830d991bb93c8231a6c6ecb55976dac33694a189702d24f65a9a4d46921041f5e6426a755e9357fe07bb6c3a489914dae520aeeff57983670a3b2ee95acb4eb0ce6a6b1bb6074f532127a4ce2b8799ec333fe7fd74d9af3b60394ca4ced35ab0d83016ee0cd5eb8a69e1beb)
(br 178
(pk 9 32 0x5dcaf5cac2b54b9a4beaf34d7469343f413cd26906ee00f728cef5db00e4d1284d0e979b348fc3f8d5de28bea7152d2eff26206e1d1a8797707ca95a0d1c5b28a6265465f248904bbf78d5a4da1e52bbd3a6b05312fb0d3601c4d1a523d74815f5098d56a6b7b968975e0dfb069cb8c11d5f1fdbcb55452970d624d68bfe21c71a1c5a5d9fd752ca8ca751ddc416b19d795d4b7d40a57457db0dbb3f277eb487ecd777c83cbb7d4fae5a5c262543bbab2a8c698671904aa5f569775797de52ab0dc7b78430383d714bad51491ff25dfe29e5d4aa35946843ff5f658caf73219350340ea5578b56aa315eb02434c18bf83c9303a1c649701fb601ee23d46b9b4d10d2eaa51a9c82d75c4be28ccc39aebc254e80e6b17f53a6c9a5a38f53a5d54f576d366bb529d2e26186d72f86a1fb407378e525274e3d1bf9eaaf594357597cd52ed26afb565bb67b43a5d5861dbbd39546d0f0d0a9220ad280761ae55681b4f71056d43f76d5e972be9d2fac0f0d0c98d896185749d6d2755243d4a5ddb6c60d137b8341ef72fbfd226b7746e5557b8c4af59b43c43bb8548b6a092a8ddbcbba4bd9af363973)
(br 157
(pk 4 9 0xdac5f40652ef33259c657)
(br 171
(pk 5 19 0xde3576ab07bbdef774398e55af82c966b9912d5cd2a661fd5186d5e2d)
(br 159
(pk 5 19 0x28d0f36a749b5d1541f0d6d2833da298fb26f0d8f68abb26f4abc5ff9078cfd)
(br 185
(pk 6 32 0xaf9b9d952f83cc18226b099762573df64f25bba7b4394e5aef0d9347f38cae6180e952582d5e3f97c9a71e1690294dae7319)
(br 155
(pk 5 15 0x5b870d26025aff4e9ec261b36052bbdd2546733119)
(br 151
(pk 6 27 0x3530262c300f2c9e1afa351e9cd6ac3ff07904fac41ba49ed347ddd57bed9603771954e3dc993714faf7bdd465719)
(pk 9 29 0x53e120b6b15389edab1370b9e732ba9e6156a74c50e718fe3d9c66955be4ad3127ed39a541e9d4b7b84b8252a7e756074a47f2b4e335026b9b0d7bc26c34f2d31e8e4d65123e2d6692e7a4c6b62cbaba739d184d6997cd68e8165bba7b7ca4d464f496d25e754c874d828d2939b24eace695298182d5dcf786e79cd5b0ba05419bc9729d37565fc25293779c6051fcbd01eb84bd2ae01ca63626da4cd850e7b4754194bdd6333c7a6f37c371f0109177f49ad4c5a6971a87cd49a6cbe0d56041a02cb49aaf0c3318ed5ab8c5d4f09e35a63a330d1c46a934bb2db69c37f7aa7258ff3a690133f718b2d865f3dc2d56860086bd998dcd83f55cd9360596679831e9bc4cd65a53079cfe8c45740906834cf6987416a5c6334f5d5f2f7638e36b0d80486d34399828d6826561e14b8f49958144c3db8db412791ab9e1b37ae201664369afddfea6c9d5361ff84a649d0111d4efd00d580d265a3ed6f5c31ca86cd63eeb9895c27fe2b756867185a524b65bbcc7279acc5e6d1836e60138c8efd499915642dbc41afb83e1b4aaacdef9d2097da877519ee6eace6f35eeef2b988790ea60999af)))))))))))
(br 166
(br 152
(pk 8 34 0x2280e355fb3d4eb57394a4fac7a922b8d17627579d6f512c342c0d5fa49ad17aec675b337c1a367b1cbfc05465e80c3980cbd76c963f8ddf2da13330e5ec521a1301b6a39939c047b676a238d805be4fe074f665856b147a8ccf432162f6be4f5c36994efd61b56cd6b5490999b9d1f2f472ff01808dd54bf02c6f4c5fb6a38ec471b0d34db586638952d3b836cc05ee92a301cd9a669fd837847ae706fac1b661e8d32b2a8dcbd4aaba5d82b13876ae0deb57be293321dc934d25ad465a037ce33db7f89fa618f6af20b08e7a346633143c994527d8cda78cb513f4c16651add7249dcc775824a2f93061b013ff9c241b3cd3336ecad33bacd6ff4519491ec993ba2be56333c761a293cb9cc848361a6d26927b7a93b89fd)
(br 157
(pk 8 21 0x3dc699da7705c7a53524566613327539abda6231294c086dfe129cd11d58ce03f201e7011fcc9cd4ed34594b2c168166f70cc8d5dce73fcbbaa35d83b937c99c6e8b337b8fe5727573ed05dfd9694d462366a489dc0f7864aeb6c530e58f516e712c472639ebbfe1b00ee62d2fcec0d92f6ab914e71b15803f7b32fc8b6b73d59f56184c644667245fa7b2ccd86d14ee7feb)
(br 137
(pk 8 23 0xf6965712cc808f75d48e22966807e5eec30a2171e96a36c37cf59d7dd0a804f638a6c11656152b8dd41bad1d138f67235c0968f7561b85d5db445fc0624d76e629734ade5639bf22bb38070c6b7f88c4e3446fac49b5d5b3199480ad4f6a633c165398ea4721c62bba736994d363433d2bd647545960fbbad92795a1b12fe4ae25e19de467b4d8d6f92995d1d57b64c7d73e4ba371ced)
(pk 9 29 0x35d3b8244a158d546033eacc761eb594cd71349076a4bb1ea8ca692256f4dc67b2496989c885ef0a7ae030d576f62b536461bb7932a73b6a777f23a9cd778e57caec7919932ac9400fca995227bafdcab39a1a8443765f666c750594dbea8df2e76d77fab39a250d7b8e5388ab32ee8691db208bdd7e78c2bca81a2419adbd37e9d1f01a6c462d09eb224cf532720ec6efa241836bd375b24dee2d7d8e2ee80fbac6ccb151b4327a7a86c1a7feb3347263837ee667b0a9a27649e5a6e2c63a807fbf9cf7d912824a2acbba558aab6668ec1113edfd4666559c9ed24a6d70c6b83dd77d9ed2ca692ef3301a8c9dd5c4a1bad877f5ee2bb38cd464b5fad5266beb0abfdcc161acc803059963ad571c238e8d786175ec6a2ed4deef9254c36b35ccd8ff48a2a6f5f5f7de05df2b8eae2baadde537c8b5f73a87f006cd17e92b590a916ac725712b0e99cec2d184ec8eff7788cd664afab2adec2b308a8a4d4324a95115ac4ef90cfbe8b4c1985fd359e4ab532bcd8196545f4bd73317f656033ec74c1f0ad1d09dac12cceb8f7e47d969ed762fc1664127969ad587c188755e9dfbc1a5da3aa7533094e6c25969dff4d41a2a25ad81))))
(br 165
(pk 8 28 0x5795b15b5dd7d38df0f1fd2411ad496f2ce75ff8a40347fa11ccbed26c261a5bfeac7b2bdf70d7cab332b9f31698b5c6b3656c1e32faa635ded6a3d4533b2d366394d86a74b699f566a4725ac74713346a1b2152d4b658ea50607d96d1311c51d2eccd1a23a2897b3f6238e1abb0f14c942a04193db76c339a6c7aa7194cecb4b1ca3a118d55995957d6ccd3558b46e574d8588eb31956dde4b0d5300d06073e8b47a051fdfebf0489515de937597677a98d83593239480ed7148d0a7fcc989f5ec4a6ba5b0cff31d6a475f1b9fe669323a3a6a894be0b5a8981abbaf1f74c675e1b451912a3a032d072b377b5d7f4e1b8d32393314db0b5fecfa57aefacff92e3)
(br 173
(br 134
(pk 7 28 0x672a3519f38bf854761d854099673fd76a2c8bd159cecdb417656512b98e7b6f707d8ea8e98855f11d93cdc7d52344a32c0b9a395f8e31bb450e3ab2bf2fb5df63b0a81941d5863e1558dd1d12ad493036986b9cc5b476071980e1bd6146b6528eb2b27b088b26031294ad5a64f0563a8760516da7bb175b9df5f555)
(br 198
(pk 8 25 0x1ae296198e871c5d3dab6d735e3a2fe31cefea83283a71881cc23b250ee8ce375812fb6d0efac0a1dd185ff9c32a3ef9be7dd595d026d24fae49f7a629664afd553accaa904e30831c46a03a2c052a7b15768f6352441fb0edbe6be9a8cbd4dbe2ab4b18e38dac1a35fbbc8fda69b30fe807551edf6ac244e32aca80ed97d25bbaf7028cbbe139319987563f05cae6249bd815f5ea01c9637eb07fd7463319d580ef72b6343f7b3119b7df5d7845eaadf75cb531cbd4ab44defac2d71980e557dab1dd320441d324cabc260f81f11dbdd662c75fb328e7021a41518dcf612994a28a2abb)
(pk 9 21 0x15d02cc8bb00d5d388eaec045f5749e71acc5d6efaab12aa54d6ab332f8dae9dda6e72f42b8461d17a9df2ba59474766f17f080cfe051bdc2316babb563b77cad82b442ae70170dbe2ec62aa02ab1db5d874df0a898354e7b7b88c0455015f3ebd40384333f0d571a27fd6018a0176d3b9edf6678152526376ce2b8c0de7688f502a337ae30fd7d254e056f8c9bddf1eaeb1fd54827b38cab3d06f3b0846042ba200d8d15160a1214cd0aef85538cf57cab22d04e31f9efb6295380dabcb387e38d4eb199d769273fb84c71859df3516a93291abddb43fe7123a692e30982e2fff466f70ba163e6355b32cd42604307fe9f9f51d266f518d446250fc4ccea75faf87e506044aa3ab1ee6c81490ff9fe8f7a2fb39df50d455193c957b65b08fe137b80aec0b152c66213018bbf8b0cbe6776d96934e01075066c3f19d9936b55f8cb64bf0b6b81409e63fbe2fb787666f8d58074ddd19c6757ce1f8d1ec6ce13b00fbbe25f990fdb75c1bd675828bec4dfa207)))
(br 171
(br 122
(pk 8 25 0x12c6450426cd258fdce35b112fe4f57c41e92a3330d24c32ed7399d5832a7a3d781e3f7303c1435345eace5a9e30414b0b333991d7c2f8599e329bc7a1d914c5b2555da8ccf631e324284fdc8a07df9fc1952c4bbf49339cc64cc8e8a718683c673f84c3f5abd7087fe50fd56732889ea5bb492bc68e3666a87aaaa486b764f1c5ee3f611c6cd4625d5896bb336284b32be12ccf6c4fb579)
(br 157
(pk 8 28 0x7912acbfe1da1d5e2b1e054a95cd9c2159df674b39c65ee83c614b4f0cf3314197971812c9f38a52a41310452c4b45577683ebcf77393d1d31c2b7c83ce671b69f8af314bcb2fcceefa29b386f7b50a79dfe73ed01ca28a3621df9eac2901ccb9a0e30b79408c98ca5d9b2ce643cbfccf3382265428e2dd93deeda25859eed58a521e9f8354bcb368d9cd36d5fd8965e3f566a8cda6de75ac92556a7ff39fe7f11b3)
(pk 9 34 0x12ca44a8a2583fe1e8bcbcac224dea79ff2773bcef8d1ef7aed7558f379aa1b3c767d7995c428bbff0fcd7650bb950f177840db56ac4f659899037bdf496dd8fc0acbf29e5661aaca1bd93ea83244fa7e6627b586cdef28feabc30cc3682b28cb76fa891c379047fb566caecabd1610a77c2ae62082986cc3dc2256bc3c7fed83fed99e262440a2ec2aab492ae4ccc79d9357447932efb3808ffc7c73ba495ceff6d047f613fcc8148ed79bd7c3d498ff524f3f0c83de40b8f6c7827962ec1436badf99668a4df504e551db27ff74f25237a59f46ccdebce2accb5dd781496c223ff949999db36a0b24c1a645d98a97d8642c3fda2966335f379cf6a192ba54ad029056b1437451b24c1b45311a93c167eb519fa92e31b2c2fa8fe957b831e4d2d87fddf522967399df1fe5be4ff6639a938a17ccf74af12cfdfe34664f2f8ec34ae326fc30cf961e06e12899d59564fb512c6affad49d5860fda4a87e35b56a6f05bdc1e8ae332d167abfca20f129cd141ae6bbab573b68d81c79a3)))
(pk 8 21 0x6b80e1d94181f6404963200b0f07c23320392834a632a36d620124676fb3155365aecd0951d0183c6e12b5ccd1abe2d68e2b2d702e687feb8ec0957e864a6a709ab2d16104a4db4d65ab3067ed2523fd83f9c02e7156bb679d967b27a2b09ce07186cc2b6a53878cd9a5f9ce1e0b3344cb53318f3aa8f60f7342a99d668c39b5e57b3fa3eeb92a2aee92b5939d4d1cfa49f39ec37fb1d82cc87e1f8ce18b2a9994161061d878d40739d9a197b4bf911ccd11e4c2a3b0d7cecc4a391f7274e5fa8bba49c530bd8340e7391cbe735e512c2cd6673235cc894ccf6095aa2b4c519b0225a6cde3b5957e3dbba64ccfb6ba39cf6aa6bb))))))))))))))))),
(br 120
(br 151
(br 166
(br 171
(pk 8 23 0x1de43fce4f21f52a786edb9a3dad7ae388fce61c29260a41c72c3e39dca0b8777062577a3ec335b7ae7bba76627bf99062d244a2668f3d1cf49844c49e82c761ec5c0b2f0155a02c3e9bbf20ee703e2923ad50f814163b1b0bd0fd8c67f621b72d5fb5d361e8d87a5e8b21ea88a363399dbeeabc250dabce7de32887cf55e0466c3d2f58ddd7910a389ec2db8842e18313eeb072939a98c634420ba0f140c7c297e79374d9b6fe8c613be45a55e01cf24b358ed95b9e3cc5d5d0e13556e8a7893ba0e478b)
(br 116
(pk 6 17 0xaf661a37f2befd7280b875a241d0fb9e93616f82c7b7ab9c87d49cf1ecf64e29b1986788a4dc5266ab85)
(br 177
(pk 8 24 0x1cea329a78682ddd49bc76c9ea6152791d8761b0fa128c0f85aa394a11b309a46a6e4e21fc23194c6ab549fd8793de107b275227f3ce7a387b6abf0f54cc21ea15ac9b309e8eb50f56acc5fda5f614a13b13de44f1a0d2feee4f1ac3e13d08c63b7da1fb8dd447d8c4ea7b7d5c47f31ce68d43298465054983ff6cc673f76952d5368432b9a8e43fe38553dd930c05537d33058d21f2bcf5e41ba9a4df56c9e4f56db5fb9eb1d18f653c3eee9cd6a8f8397f6e0a7ea036ec5afb3de12389e52471edc41ca7c9c23b767b50a93e16cf8e6a88e524a93c8e0b6941c388d25a17d9ed6f7513d27e79e25fc5)
(pk 8 26 0x957d2d34599cd8945d865686d7eef2f1e20b4be747b77b0c16842f14c2b3dafdcffa3514b5c2b73d1cc320ed78435b0eba0e892e2c3b706e7452fb145fa93c421c313847fd3f3269acaea9abc069d09d269386b6a97a2b304215fd56d8eae11c4f6636ef05caef35463c4b44798987d46668a5e3574896b9169068fabf82e20f85e6b47d869390b9e9dd87c75d4c26dae34f365397ea4d69b6195c07268563b0b60ed7d23ecbd3b9be1b77bfc78885fe2ffac18665e3c43436632a86677ebb8378e87ce6add0b0c4a8a47a2ebbbd075d4aa43aadb45a49a02fb1d9f59abcfae1bfc65129784a838f127be968f538e60c666337))))
(br 160
(br 154
(pk 5 16 0x19e166d3d3ed20cbe23f04788f5ae60d38ef1c5d5d463)
(br 158
(pk 6 25 0x115ce0b51806111e2251c9f4b434e6fb6923778351c97df3163d398f10d6923dde7ec10528a6b23faa130bdd11484bef8be655f6a75730b5e7b23808fe41)
(pk 9 36 0x73dbe1583d633ea33e7cdb48c8526c0ce6224773e2548a1ac211cf9fa4c8e3c43f739b26c14f5228bea52616328be3fb705fe6cefe9f4efbfa51bd830525e36fa4d7f364dafabad11eabcf51953e7f2dc2fbfc4404661a523c47a37ce8ba5f7db59f5268ec1730632895c78bfaf9aab8b12517748f778d17c952379a44bbd9a956e47398fec44d6d71b2fc239b3e9e2fb07fc2f387f4498303dacbf9f015730a6b6226d7d88bbcad575263f37d162e9367f0db455e4ee12b9363f615a55d1e86da2af35978097e2240c6393b5f8495ef0f1021eafdac5f570df3f2bdad164c6bb70694912936246c8c35a962270df23dcf23b0a4ccfeabcfb733bdacfb4a050bff6fc2360c9bc445f3f81604448d8c76231f5e7715fe7c5f4e8b970aa4950f17918dfbf257bd14bf577956ea50286dae6308c931eb7a79adeeabeca20b08e0e32b4e114b15b8a68dde572d06d360df2f1273647f46308f0863e1af3e9e28b954517efc8b733bdacc47f62202821bc04892307b4a8dde8b5295d15f554a509cc21e5bd635235d1b9ec13da4cd56891c6fb72e37539ec45b73f36318ba2da7)))
(br 158
(pk 8 32 0x4f1e8deae663c5160f70ced63035ce47a2c7fc32187c06e9c31d9ad7e3c5636223f8c71f45eb01baaa31086aba8f8b1b32b5ae3186e08ced47e45818dbd4e0e2487d1c47c503c8ffc41a506afe2e4f1e245d5dce5553999d8cd891ecf127bc7c445737f0a31139e1f238fa5908c78828cec64785621f3b0a0f858d7391ccc8e3dca02bd7fc78ac7a5921f6f974a6625223f91c78b19d28dcc4e0823d9594cf6678d4d5118fffe691dbc9829f8510f3b7611aba2c7888fb5239441145c528b622bf3cbbf8f15ab7648b9c8ec54ade6240ac1410efafe8175499e7947cde7f9189e911fcae8b23bba03691e2bfc2b0c827baf3fc3478955ce5e9ac1768abd151f0199aea51a0be8c6a52d)
(br 186
(br 161
(pk 8 23 0xdec30760f93c8f29565cf851875d3a07478a3a8441ffd5909c6ea56b91a2ef8bbcc476030ba6f14d161f06c1c461fca620f93d75edb083b6f989bcbc29a90da1f5aadcd4ef473fdf113fd30d74ff2773339d5b6397d85fa7ffd93afb073bd88528ea032684e3b31f34567d17ceccd82376b94d85a283bfd5eae89472bd35cd78ba0e7d6625278f1016111cf90f90fc1c838ad3ef89440662ef45c762f6b)
(pk 9 33 0x17cf9978089188505cae3526856c253057fe06ef3367560fbe4031597a5b6537fab2c24d9507e7b1e2c1f43e6985ff867fb59dff4806c3a2210ad888f1193d0fb45e68ba6f61835f349bfd3a4d316935b12352b8d8ff932b97c3cef3706c5f15904ccae93268dcd74a0debabd5d184353097b3359e55321ff348ba443ce2714eba198ae2c85f8743de0c999a4986fdb5c0a57c2a0e24c2cc282185de355e932395a638c783b0cfc175d37be83f531fd5e05b0ce6416eddd1fcce0ebe104614749929491ea666360d79199dadc87d2633fac31fcbc1446c3e475b8ec7f20bed8ce0e29848c2fa99e21a91504ef3b3bd5a2369a5eb294138bfe8680d1478815a43544f26412d1c18d1854c12abc854d1cde0dd8cad169e47f11adfac79930106d490fab95fcf1456145f3e208ed3e1fc51193a945dd06ebb0a6ba3))
(pk 8 30 0x7d2bbe2f2ae561436ef5b9bc1624d83279ff0f95cbc3eefc365f2f76c172f48e3b33181eb9495ff618df098748f74ad700968bd21eb2fe7c0aaf1d52d17b4bad54a5a32308c3323fa05575a262ff3b0ad07055af73850b3b5eacb32f42704ea4c5890193a0f7781e272698949173b2f406c718583828cd5e639497cef87cbd01979198557359073715e2fc2ab2a71b934ae517cbbc7f2f4066b45d3e63ae8f856a544b048f)))))
(br 116
(br 166
(br 153
(pk 8 28 0x7ac2f6dffaef47c53465e80fe189e5b22af9124d09c525a1aab911bf87bfad79850b0df8716a28f1a4c7687f48a3521ad2e7809ad5c8afa7d5243d18f471372bcf73e7d47970cf2c7d5edf16cbe60f441bb0ca2d2f527a7cc181d61d0b42e21f0a489eab96fcf90196c6181455a9ad1d6150e9f09fe893b7f45986e52d1619ac7295e773ebbd251d71e7973d6a66b94af722be1d07493d9e24380aa403f0fa2b9f63)
(pk 9 37 0x612d876ae2bc1c2dc907a57839b9267c9f7795d6a4f5f8f123d785b931a70cc70f63eb94f93ebfe50c7874549739491ca2bbbbc9f3bfa123631e546933fb0caedf907046e475df8789b998f3f9abac3675c230dccb67d9397e3eb1e4e3716aba47ae48779f1fcded48c2f2cc6fb0fcb36574c327d130c5f1be87dcf322932fe4830561d0d70985ec5f37f30ab447ff865489a27f4583b06d2319873e02dd4d216afeb927ebd4284e82b4571d75245e38c6d29f455f93831d78dd728fe63b0eaba0550a5575a0eb9795fe60ec62282c41f5d4635cb0bfc15f98e782805b549a2bbd0fc1c6fe88df9f347fcc911bf5e37e4e37ec637d5ab97fbd4af1ecafeb2bcdc7ab3183c31fe0e52b96fcc23f971c1f67549d867f32978e4797f3ef2cd8395ff869f73d0fa282d365e302cdb30de44aebd402b2b39a7ddd43e8ac1f597ffe6af2febfac69392a632d81c9cc6de10830d55c734482dc78e3072a9490e5b49c34520b60eef874f0b7148a123eb076ba2a4fdd229d9279249cf292f678e149b3454abc3dc29855f15bf57e27))
(br 158
(pk 8 30 0x2f95c44a1ce666ba8b5463d1d97c27af34ae49a5730b461ca24d2f9947b6c7618cb4c404174beef9d5f876cc11fa0e5523b07b58f652730b2ea91c9cde15c8c145e3ce8b514891c9be6b3123526f1af46fb721db371e02f309af3478159128aa343e5e8225716b493704636ba775788ffc29b937188ec5a9611d8c1130631b447f029bc063c4045a3773935dd693b7540347a1f5a98bbd72872baa89677dc8a68df504c12ae195e3beb)
(br 186
(br 94
(pk 9 32 0x11382eaa591e2bf4995df2d7475fe66f985e3cfaea23310225a669ec663fb5f455d06acd252707294f683bfc11b900e3b9842b1fd89118dc8f6b988eebc6fa5b48895cf59844e413fc839ed25aeef9f4a95cffc288f88c7f1c67facc39dc110179a17f3ff0ad777bac5ad2cd7279a0344b9cb9224cd85638afa35c822ff0c778fa549ec05ceeb225152c87dfeefee72b9cd727b57baccc688900d4b0fe96c57f16e8c50b85923dab9e3c99f31d95e8920e6bdb62eaf1c91c2f3c35841f8edf3b73b887c2af90e11af912bf3e63bfa8ccbe20f8ed7e3c41711cf84aa38ee1dbe5de37f9e9f43b0a3babfafc8916fe88913abef9707f5269dc5b57f57afcfe16d8531d88fa088913064bbcc7bf76da256afae39c19c989c1d7b092c9e29dc52890d6725f2253b9898f5d2baae383038ef720d7f546df1125b3109d3ed28efaf27)
(pk 8 26 0x4791dde7e98593938badf1b8f25a3c89dd683b045b5cb0b0cbe1e4585e4a4fcc074f26fc9dd6af1e4a4b6c3bf0b724c2b93ccee05bc30e47493ea9453c458c93c9b7ca55f09d8572eb4ee3c582838b6fe62ba5bff11d699f47729758f10ac82af7fb78b19462895cf76c6a0749eaf5aa1f490d73926a5d6474486f6f88eff46e633ed11bcb444c1ddb608a58278a7724f72c32957c9389ca5eb3fcb7e5))
(br 171
(pk 5 21 0x30ae5a5ce08a5496661a572d94452892ba8e613d1d8a70441c349d7bca55)
(br 160
(pk 8 21 0x11a75a24ec93f24c16a40b031d8233f0196c693f0f08cc2b3448c8ab98517f09e62944b046f819dfc4e3b4995cca2e45b3f1e26fb112b82f3e3bce5018ec83b597c912b80a7c2366d25a1d93ea5897252573d84f1dc23477eafae3846761fbd46331da4239f4ee6ba7f44574d2c6d1661991f45269d69139a53e675e1d8270691e896caf637f5e5af6355e6139f982cc5855c95d465f8d738b9a32fd853d049442dfd870f67e39049ccf124fba44a2955e46217eafa2638148372ba9bec2d75e5)
(pk 8 37 0x61331b94988eeaa83191dc93a171ebaa930564491ab70717f3347af370807b6c6e0afe8dfaef8be51dc23dcd7972ae23f7863578dd1dd958fd890e3f6160cc2d7447c4ffb0cf64790741695f84e57a0ed109caf5c9ec8e3ae7fdce9623b9e47ee723d7330967a34060d572bfe1430b1ffc4893af449bc6c2fd04ff261ae96c448c72a912319ffa4b656afcec0b5544eaaf5fb32bd1216ee48c66d6372ff0df205d7fa444d7457a25be579d907576bcf816918ecc47afad257555f0723735905f50d2905bd237019adf56161dae9f3319a26e47a9317289a337d3a83beb0de579847711e16b95da53af31a25f3d88df257b96905b5c7f5d67d890ac7613972b7d8637a5))))))
(br 161
(br 106
(br 186
(pk 9 26 0x18ff9adcf25e32f8c0a6eaea87dfe3f88bdd5e391e488fc275775aa7ea496b46fb3323b0a339f1c8960a5e0fe489785687e0eff178e4c794e536dbe3ad17333f21123ad02a7ee4c446b62eeb331cbbdc78db16ee4c4f10fc4687e3e15cfca476791c921588b44463c54440a3fa4e4e0ac762f49a0e8eb1de697d72b454443fedff98dd6e1fcee3f814df43e5d3eae436cf111edf7d878c92e67c935b5ca5ca3878bc8878bc747cad3c91a1fc214a3dd6388e5070db28547b336da13b651331e097f90d1973f69311f24b9470cee44e87c9f02b5266923ffd3e975468384e476f8c28f49dfeb948ed15b9bb3bd7f18e23d070fd0bbc8eac14f8b647fa6b0ffe39636e8a4471f21feb0fe4e3c4d68631e8ffaeb159e49693b5da26f824ddc2170160eb054623e0eae80ecf88feb615b8f15ca4ede0ec27fa2db44c585fe3794a0e2dbadad3fcba6b43ec2335a9e2291fedc561dc9cc2dd2dfb771)
(br 158
(pk 7 24 0x2b631e8412b52b8e4a4fcee4c2aa84e23e4eba80bb9678fc5ab79354a13989be158ec5d2a9e2ed8f3a2236d0f80f79bfca40b0292732b9de850f8de6e28aabec49fa87cec8c0acd6d118c7f3b8f803b72925523949cc8458fe8acff5c90d1b6dad5bc6f93bb63ce888fd0fe091735ae7acfb08ced2cdd)
(pk 9 35 0x13e838de144a4126379a1392cc73aae0c16b561a723398dcd7fe27d073c98d1f31ba9fe062582bac0259bb6eb28a9d6e4729b88fc6fff4b94fe16acdf6dd9487e72f332260ddb0f3393c43f2ddc8b9613c5630ac7f3066137ee344458d7246023fa4d1f398dd4459e1fa882476620350ac29cd1f05cdf61128e48e7d42a318dd643a4b01d15eb4238385cb78f8c1d9f288b3c7f5f27733d751e25f4754a13bacc41737d1f258563b41d3e5c8cf37de38a708c6fb16c3b66c2ab26167c9dee471e679fb07fe313c48cdb13a907024a70a4943ad2e2ae37311896d729f01bbd5437c170afcab52b4c897d5d6099eb702ae55c757f615113066f2e8231c80f92151f61d6b47f07538e1fdc77595c0a7949b76baabf805dd9e233dbe6f2f30a5a879b37d9094eb40935aa46521c298bacd689c679d4052f4ee71ef2af8ddeb4636754ee625f09eba2ab7c13858dfdbc6ff6c9dd9e3f47805d6b0416c2954beef52945f667a7c5b2c7d602dc84f0f9a232213b5c85070ac76035bfaba789bb2f2e67c09cbd071d971f2bfcd5fcad3f3d68fe7d63e6151e1eb8587cb917d8dfe43e176e8466b3060b8fc7f2f8ed84c37123c5d33cdf27)))
(br 101
(br 115
(br 153
(pk 7 16 0x4649c6bfdfa8d637b9d687f5e1d81813caff8b657bfc062f16d72fadd30a3c67c273c4d76b4f8ed1d18c939bb850edaed6987eda8f98036bb56bdc87acd0939e33d04a4d264214b9334d7939f36240a6148d750edba13edb3fd725b421f985bab9378b5b9c11bb2693d39ff63)
(br 165
(pk 7 22 0xaf4ee7937c121b1f9bc20c6ef7f1adf4bcc488fbbe085fdb0d7893735bd6311c1619b35a1e9ac56fa9b76dae37532d48c42b51ba5e788b660878da936f9ac660c461b299bc6ddc9a23ccd8c753375771aebc6b030b912bddb1757158c8f36ced8f5853f275f47e7daef829b5757cd913b9efd64c76cdb2d806ae9cc9c4aa6d272739a9d0db030831f92afbc161d5abcd51)
(pk 9 27 0x1afad1fe4e9f2aab2fb8527c471f2f4420624fad4f8fe356b0d6bbdab7493b0b72299ba5b24e3fb54ff29954bd49cb52da55171ae7cc29b9cc780c6eced78a6ff358feaf01a2e2da6944951bbad16caa8b80c6eb9fb1ad35aeeb9b51ca93b5dbc9f1bac4942e15d55e374b6235c8bcaa9f1ad2f5dd2716c7f5790b78e770a033905e93fd80d7c7d3c5f30616e88f0ad7268b6533d2bcf135d77c117846aa6b4dd16dae5efd8dd5ddad93a2efa63b9c067cca27649df45fcd65c81aba5cbf30f1158c2d7852e48cfa5b0de3f91479fcfa049385c6b7d6f9f4ecc1ff1475cfa366ec36b97f808b69328b7435f5b857257d747f2f89e3616fc706daa2ea98dd016145b0d8ff3e61435fa6b5e5536bb78b95176ccd5c4de5ce088c390293b1cd8d69bc0aa6c297131a743dd72e377183ad0efca568fecac36bb9e418f6253cb1a3c6e2f1ad7217e87e1be35d5853c635b92e6b2231866caa5beb)))
(br 123
(pk 6 26 0x656274aab68e5ccdb124d1bbfceaa1f5cb74a6f90ac36c0c8f3145cf3615d62d8ed256e1a55)
(br 171
(pk 6 15 0x12cc23c50fd1fd5ebbec8ded62121f9b6a8851c328ed37bd085e3a1f26f0fd57446af2f37a2f43e23553096c1ac78f8eba885aa5e1b2bc8c9bfa61de97a6fb939caa4751)
(pk 9 30 0x1887af2b758c7e3d5c9e26210fd8856f45a8fd72f8a1d956c1e284a6938c62d8833e9a9442bd78be318d611ea7442467d3b3116e7c6d8170f91f1703b43174b3e96adf3cca62d98b7b8507a7cd08623b095e23f8ba2cf3801a109dceeaac717734906b93be82cdd019cd3e9b118ed72347f467d4789f52cdeaf1b95cc41b8509d722d8776e668dde703e093b13c59a42e7019446e734fae5f111aa879216a810f11fad50fb76ff45c0fdbe3dc2a12594d82031ab723744286f6a89d3e8e08b371debc7289be49d7adda392c0e5d137aee2329abc9627313ab85328c28097caa8c3fd93061f0bd1e0e70a237f80df496cd24e7887888d36ffb51ccec951dc5cc26f118c29e3498e76d8466308fb6c7af890eb74c28f4ded68bebc1a761f1c5cc28832b8bb8bfe97793abcdd3d43d17a589cc423c3b8276eb0b10a843c44f3fb70f246b7375feb557dc8472f9f110aff579bab54993d0fec8ad31ce6fbe3addbd014f80cb61ba13be5f3608b63b7d0852df4aeb18d0ed63e2e19a84fca2754efe1b6cd420ea5160a2e8e2988c422743e66ae4a2c298509d1e54fa07ce019b3f4cd57bfd6ede94445ee67d46f3d7))))
(br 96
(pk 9 33 0x1b6e1f00ba7e76ec0b3f7549e3d334f284652bf9e357d4726609e3d12ae278c67362f6b40afea53615b225334b931a0e637524d64ae842bd9a6db2263f5a5d62e253350b5d5b1f2ccf3852b8b6dd01f76dbb24aa879bbfb646db5d59314d894ae846e5316df5db6ecaa83cf9f53c8db3f10a5baa75493b2095c4f24b01f76df52ab7672353c435a6e89e6d92c6a613f2ba0e79a7cc19ad3186abc95cd64f03a371e7f51a8fee4f113d4c096285fee70243f46fb011bd4f2d694439e79e9cccf6632808c6c10a604eb4e6a57588d9a6c532d9be8b94409fb0593a8086ccf4f7546a250f79e4c07a5eddb746d988fc4ea71a866d68f11f8bdfe870a0ac7e357d535282fc21beb0be6c3d933ab821b7771893770bfd6eeda9c9e03f71187acfb1751b0a031ba9d264645e1f35a1e265376e43f0bf059e22fde7346518cbef922edd0c27b85660d918074a57319f2bcef1bb583a856c483d1f2b9bebeaf2bdaa7e60743c69e2b40a7a61931750f8ff0a0fcddaf2f0f7fd6e5cb79846c06376ede11227e2f539f9a1f01f2f43fa36b99a4e6c9f7f86b72a72f406467f8bf8564f00d03bb3c666e86e2f07471ba8f)
(br 98
(pk 7 25 0xdb7ad3ed44e67dc3b84e7a6173944df25beeea1722337cc6605cf4d8e4fa8fd0775a7caa512511751a38b66f2897aa6119eac75fcf530667a773782c36569be51375f6534dc9c650ccddbd404cd73cf4df1f94c729b1b61ea386df5416843d745273febdf6c3ae0c169dd367e63291c366794de38db18c5d6a8cc12f39f319d8df54eeddbecf4846d99e32b9e3f1c947656e214f49)
(br 114
(pk 8 31 0xe772f9ca8edbc643a356615ab2106ea8c61ae14c40b28b9cc4e1aab9b6c2773df541c4633b8b0a623b5f19a2e7e17dcc6a1198d4e441d0a5b7639aa8cd776ec7eaf2aac6e792fac07ccd7d835422bd1783ae49177f01b04bd186e5859b7c917427789cc51c1b685bb66984842b10be67945dc78b6397ac03271d8728bc91cf3cc1d17063cdd6ece61a3d4f0e40f98236fecaa4a26cb96154d2e44c45e66a124a5a7cdd49d0ee7935407c13b3199a8846b763d7dec8735cc1c76d73351711fec6315e6392c72035c5d65e99e6ec1cdb7d0165693b649e925533ed8efe84f3608ec96db61e373467b2678e4aa0b3e61a36dbb1fbb603e4f45df64709)
(br 102
(pk 7 22 0x21472f416fa9cc43444941cdcd25375f4aa5e5122e4f4fc900ea1d90964e950fcecb180f9eaedb65244fc91aac6df7105f7255063c07ddb10c9c7fce0df3c42d5117472141caa930f876e79ad0f954f28b824a26ebeae4075bc074466a99a55398d47e85af4601d09daed6b768b9ba731a4f43e72fb)
(br 119
(pk 7 23 0x14ee51e3b11e636eccdb231fa8ea9427a1f1945f072bd9934c5f5772b8efac84e2b8a1ddbb60bad46fb01f1df1b37d1c99b8511edd331ef9130aa5db62e5994cdd25b76fb5d472271a0a685bb278563b57a95633799e8f7328fb623)
(pk 9 34 0x49b213998db21ffa9be5358dd629ec98b0ac3076b9eac743ba11d81d1ce0ee66a14afbb9f887ca60eedf22db639b760537b9e711e90f999c90ee07c77fc23b01f7c8b8f1cc5c6884a306c0488fbf9f339b30cee3b6c6b39f54d73f43e5ddaa0db31e8ba0e331adefe274f9e8e7d6846917f91108ade40c1bba141dd4a9b45ce68f6db50a341a07dbb10aa9cf661588df223f1b6cd0dd79ed84d9ff3c6c9e62d91e34c738ae26e9be427f88d36af3cc274e989473e0f60e1584eaf790c2e15dcbd39a430f9f305bbff7bae9d17259cc6edd954943b3533c2f21093dc9f813823d0f1909beff194569f8394f1d7fc29856ec1dc794e7235a75d661705f55c47a615e44066e90b76cd17c7c67317a4ec2de759c4eb49d89d642c29baeaa4e2721f3062cb762f1e8ca23375c78fe2e41daa8e20e1fcdae26ab5a391c4cf1e98a382dcf3ccdd23cf23cebb645b3302068e2a5194fc0623d9a7c38f7cc653f11ecdac8be1d519d5129c8340f9546addbb6d90133c6e617323a79ce755cd0713ca7ee7baca61fe099a66dd98447bcb987ad522e0ea1f1a25278d50a8c7c8c1d1d4aa2179827923945c79ce0e6164e8bb7623a5972046e049949e27a3c6a5533fb))))))))
(br 166
(br 153
(br 101
(pk 9 32 0x7da717918f3d0836ed980e7df94a7921e9a986fc23feb5436074c26358cfb6e36d712fee4c2341adc47a788435ea3572e476caebf1f1d797cf85e37f0eb47a95e5eb964caf012fccc62f1e20f1c295a0bbff09e56f49118e773ed5c8f02c221e96f75fa7feb466d3721b4f0e50e430f9f51e205844fa853a7dd2b18e41a8f7093484f9c38c618c31f6f5a610f40e4d578d55958cca0dc8f0450f8b6af58cd40b3f4a37201c78822ae19fd4113e65f4ea1c86487a439a816d6f2832a7b7a517d46d6337c4f4795c3c64a1f2d2ea0b3cd187b267d49c76619ca2ea337c86dc140f7840531e153eedadd3b82e6f87f4f97bf306d26ba9e56eed9be2fd68db1f4d7853e6a9ad7d7cd5e215716d24f108490a334db6632b483b16c727cda59934274eec317a8c3f9086878c382fe944af842ff1c3fcfa4e7a178167d6635c2b8e6931abd6e11185e40aedb0a438da4a3cc2bebb6374f90e43a61f27c398700fc3e93b1e24c233463df82eb18f10528999edf61393476a716add3e2f8a7d8b50f99be43624e15090f93e7c6142ae43f26356e45b22f631be2fa3d1)
(pk 9 30 0x16a01ee87141d0be84b85288ed2669451ef74128ba49e2453b0f17cc250b25ad1914220139289aae7a4c8397324dfb710732a1dd463b45c72efe92429e1a6d407e1c8a3c5e57545ab7252ba2ea328b9a0da3db206f6ba4626d60e050593edb9f31c91e511da2a8d26f3bb2bc478f1dd9b668ade9c8bdb03c6e5469f4eb9ec4abcdc8f1d85cbe9b9a978f29e7d4f52692f61286f6aed80c3e35a3c5851dadc6da2e5723ddd374549a4b4bb639fb0796fb7621fb5195a4631b1834ee7a0dfd96e87df37e795bb3c91e5f0f861e23e9e983491c8b9e3ce1bc77946561d4f1f1a4ed130a1e9f7130e1ebcaf61ebc885ef52698775a579ed72e18d6dc74709863c8db1f1d7b45279313d3b9ea493c40e98c2fe5127872788282dfccabbb12d6dab7c9f3d478c2095ca7a478b6923c7b63ee16888f050be4a7d2714af51a2b5afb72cc4ee0bb37d61d063df60b6ec6d80fbb60bd85e5635cbdbba12db90e7884b0fa48d))
(br 165
(br 160
(pk 6 19 0x6b4aefa923d76d26b723a771b6959d01b1215b5df57e617dd69aeaf2f23c1ad3f0cd93b8c76e058df2f930d7aebf60c3c537e3a90f11ada4bd3636df571ba8c2e15faf9f589a724c5)
(br 81
(pk 7 24 0x3085f7c6775a61af35ac48bcd736ff26f4815a13722e4942392f5a5def286ee438f54af35b89f91ef0a2f50937f2638ac121abc4072db10a58e49a0301f755fec29857b00cdcdf0130ba70ceb692d)
(br 188
(pk 9 25 0x18666afe618d8f3f461b38ebe24efd80534bfc48168f4ee30fecd9dfdac0de274abc7cc77bea6dad0f95e63b518f3ba54afae3e8f6d4cc9b4e58e28cc754f16b26a9c9b2836bbf108db491f7223c92ccbe3c49d69c311ed6bab44b4d71cdef3730863d686c788b59bfa43e4f9dcfac4a3c42328bdd694ff4f4fabe26f5cb4d7af07ffabfc335a33fba5adad5f97c2b5d536107c78fd2755640661d26b6755e7564cdee181f11da49b47fd86bc202a0f9350ecac069648f371f59dc8cc78b0d5e339b4ab4887aa31fbfbed591693a92cc26e6a6b9ae05f4d623fd80cbec3572c6d6bfd727aafddfc479e8f175648f2392ba4a2ad56e931e2f6a43d39d263c5e4c3328d6ccbf569eab192687c6da43d30cf10f62e244225fab4c18789173d499dcedf94f558c088d82b5ca75ae2fe4d616b5958dd98874a91095dde475aafd6e3c526935e3d478c5eb)
(pk 8 21 0x4ee7a1bbc95b5e293c858e73b8a73629ece135435f0a949931e51e5f14f5a231f0f863291b0f7c75b82f7bf5a19f59b83fb0eb675fe3c9ad4f754c629b5a8f1e5ecc20639fbf0a75bbd831dff3e38cdd65d6d5ac566b49b05bbc3d795ddadc4b2b2f91e9c778e4de19eab7fa6175a9c6db653b97cc7244c1bfc05c9309e95c8a71de3e2415bad37861fc1d18cc34db5468eb72b3128fae87ae18ab9))))
(br 171
(br 139
(pk 9 31 0x1085a2f5b8e26a9e485f61d6a8b236c7aa771ec3c2576b49bf68b95a31fba23cf90e43f5117052f59595ab761f3c3543b0de3d783286a84fbb5335dd35bf8d0ef0e43be606b6b0e5acad17d93e4221e50c3e0dc9885179200f995f4f2d24d1f1bede503a7a8db58c7ae7a1f0456e9349511ad0bcf61df52a3b3e68bb9eee95d26089fc439eae50f93c6873d72fb6ecf14f9345ab1c91e8689bb55cbead6a1dc07c35249f512e6dc735ad0d8bd5e3d4f871b64927844178b4f1578140ea9dc7bcab18227cd6e6aa3873debad05ade1f03c6d6e4ad79463e246361878d7816af4f078a1923b533080b0fc99287d4948c791dbb71e57278d2751aabcfcce68ca8b9cd6e73c7a78811b57d49ed82d01f1cf1b57a7a4da984f42587c356324f7411479f6874917c522c98461796ed7ef9163b5ac83420c799a4d08310a7545ca227a9917921ec982210e11a215aa3c428eeda2b3)
(br 167
(pk 8 29 0x1a461a99342b4aa3e9d639b3f6f1d87841586cd9e47f168375c1abd24cf89ac29d618561a057d8b418f43e5ef79a40fc393eae4fa1e2a4c219f43e60c5a3b1caf94a8e243e17b70258742deac6ef0f67dcf37b251724c51c49a7893e4f61c2985e701110c5fe49f936566baf51648bc916b48419f6791a8accaf3097ae4bd1367d6e9313648b49378863e91585f2a498a12ce95c57e75509baec293643ad708ec37bc5fe15d40a639e985c318f3a1e96b2b4f8213506fc7c25e14f5c78af56e8a934b)
(br 106
(pk 5 20 0x1996b712fe10455d656074f51db49448e853eb1ae4bf2f04a11937948f)
(br 97
(br 101
(pk 8 24 0xfe57199d8cc351723a4c17c36bb5ab714ebd363c4039bb7ad9029e22beb87af523cad43e8b23e61b0e1eabac4dd447088c78fb5a0ad5d3ca4e6c8fc91753dc3c258f2447a36cad0146277ac7c2626ee627490fe1be55f7e2d4ca619c89e5ad142828bf5ec36b55d49c2f291e29c3e935b98c3d1e236d3687e7c3d49b5a2fcfe607524767f507d364c782d5e788af4949063e34d8f1c24d8830f160cb54787b0f878841bd4bcc21e2b5afb9)
(pk 9 29 0x1ac3be6935bb0a08429dfd7e4f498d4661aae9ccf1c26a8ae4f31985ea43b130fbc881dc1a3cc399b670add0f94c8ee690f87a3c5e56ebe03a3c4f8c535b9ea3c9e33e578f1b907a78ade489b5743ec2d693741f15ebcdeca9add94993a20c15c935a0e80e9f18cd833d4bc7a89e61159e26d861333daf73be98651459706e78f8ccc567abe45b6c6a6aa4c6d83de787c1a35d903a43f6e05a987b24ec908506c3eb918cf56ec9e36d252a8f0ca5fb5af93c93c87279df251773cf12857ac3b1efcf557a9d78a2e3b7e61e35d2be1199b62984493ce144228e3c8634f73be47636eea18c1d0db6aadc930f808e17d5175b81d1d9aa87d4ead09e78e56278f19f0bf36c379dcbea7c48789db5a613cabad69eaef43e0a5d70d3e7a616ec0ea9d1727a3c4d9e37243f7710e9bc23197f41f6191e87cf52fb5))
(pk 9 26 0x4f0d8f47751eb52d64c338b8228eb1978ec78917046dc1365e8f872391725656057756efb22e346da4c3e2f55e04537850f9856fdb0ecc386b727ac6c885f7e45cc623f487f0b983096faab28f5b8287a2f5782e92056610fe1693d18d720d616b4bc8ba388f9223e1cafb195e1743a1ce764743984bc9e7a69b182e9b11ccd0e051b0b26115e115b8cad25f42876244bd840b5d05ec20462e4f77f3d5fae53eb722e8e0b80b63cac9f2d48e239aa7c2faf2aa1cb56623f493cf46b4ae61662b994bd26055dc6c17c48673e788116153023cef2c28dfc5a36d6a16c385fa408af49e9313e49556e474f8f11cc43e762d23b2be74fb4955855b8f143c3b93e1ea6d3bafc789797afcc0895ed2cad3a3c48ec34d9788ecd27d3c6d85927d6a1ea3d0e0b94c78b30f1312576b5248e074f55fadd263c5e52f656bbabc0b428ac438957ec3579795d269247330cf9c11083275506734fa1c4a2b32bdeb490e077d88747e14353c76da9)))))
(br 186
(br 172
(pk 8 26 0x332d0690fa95aadd84bc7f258248f2b4d636d4eb1814d466a2e1a4779a66057cfe8d724bfaeb0a7799cf8c730b2748c70f12953836cda4ad23c0bf59d55d61469bf53abcbd6886e7d086b924a58c2f5acbde6bfccf6055747bbf69d68ccf2debfc8f16b0a374fd19e54f8f16b53b8dd4c6635509876d82287cf22251af4abc3c648cd6fdb6ca9ca221a9dcc71e20d7cd5efccb536cb50743c6c65a9e68c37334786eb5530f11e46cb60e1a54fc18e40a63abb7e66359e258e8d0fbb647c5)
(br 122
(pk 5 17 0x37da4bd0447669fac321612483b0fabcc32d4ee071dae7e624f26dd9215e4281d795db61d612f)
(br 188
(pk 8 24 0x12a4890f8d76c429ff5bb5ba8c4f18faf7ed118f8661ce963471e5059ad1d0afe97ef2c2ddac6edb7c30caa1f52d9689ec915bb0cf32629920d8c737cae7923ab76c353ad08f5261b5af2cc3f8a53c4f7cc724710daac6c33c43eacc724ef0e1a36c323811b19f6756e3c4378389f2661c937b465a3310b0c9ac7578cf5d632d9bb377638a41c5b0b6a49449330d8953cc3149ec6e9e6ed99e205d8c530f90e8f2fe8c47c511f6a0d97f9f)
(pk 9 29 0xf16b8dd5e3529aba2d491b6e75223c6f0e06ad752858549519af0eed9cd5d16a786ef66bbe96c6753fcf9aefa0ed48d438b683a7d89f1c27bee14ea3ef1d5d16836020881d73d46532da0e9f3557f8661931269f4ebbeea2d71eb1a0e3c5cf470ff6e4930d7e931b975aea981641f1fcec65741d1e333adb9176b8b69ff29ae8f1494d26c2c3f1c0b14c38d73e360d82dd53dbb6373e6b76b4e6e73c8bcc3e1e2530c371794228d3dec3e8d8b4a6e78f12da49f38713c8f8b86b071e5448e16c99aa1fe7d9861bf249e3850d8cd4998db13ce455ed75194c6b27bf3239edcf6755770a1f03a7dc34213cf15ba1f3ceb41e3896a8789ec0b52475ba1f5762e0da3c3e85684bd57f56d7ec735aba1ab832ba8ca7de036ba4cdc1b37c6e87cb4d20d873e7d3c94d2546ed95a0b16809ed26c311e1f4fc1ed41985b6ba961d51a7b9e9323e15c64e313e38953bbca8f971199e2638dddb51137c6db0ea4cf78490a0748f0a41d1c5))))
(br 172
(pk 7 27 0x10942df95ce788e5f5fa3e0b42942aa8b56fe05ab6d4372be85b72d69e0e5b8d1cf6cc1ebf88e05ed8d607529d0ad74ea7cfcc6455d6febb895f4f113ebfa243907015ad8353a63c3c73aa1f04a6e61bf5384a16aff5d58c350befa7e637debfccefcd50f160d71d0fb45e433af52613c8d8a7e5037052bae3b5c7f656a6e73358cf28f45)
(br 106
(pk 6 24 0x87424b01dc79e287db6ee23b49abb84f6edbca490a64b8387c78bd487cb643ee3c17fe0cad20cf7842b7f8db2428c69360c31d8ca3478a67c108fe0ac48f16ff8e07527)
(br 196
(br 101
(pk 7 20 0x19868d7619ac7f3f949c4bc74eb2b0f13b0ecd663989d75f8687f0323d9a11edae438e4af96598ccf11db0c51b32d0d7ecb634b5d09ec5d4fe638b5db3db31b199e87b2a76cd53d46e0c654591ede50e4782c3c6ea33af0f64cf55c64e333c5e5754964942870ed4d469e3cbd4626e2352991e2d0ddaa4c459430f8850fa4ca64fba8f667860ac6b7ed20ad5adf13d0e07)
(br 81
(pk 7 26 0x3896bbb6c8e27949353763d3ca124a7bbaa3839bb66942a4bbbf6e7a4c7343bd89fe521e1f06ca3732d878bbbdb17d0f91c6873b52d50a4a3c29c3f4e10c1ced270f5ef018245a4f73de543e3c5271da8d26eeaa879166a4e3be7)
(pk 9 34 0x7202b44cd6ec130e732f8f22af7c391cf1278f4d6cc6f892f95a19c1c147ad195d1e25ae780ed4646bcc4e751cc8779ee842e66ecf27a7a841bbfbbae7b8f492682db3958169e41c15b2ae8565f02ebdc79ea391691c98f242a88c389e92dda1dd9580c5aeebec83a38419215c782cf173e8513f9c73cf17764e2fa4eee8d39e1eb76f293bd9b21b4e62473541f78bf3a0337c329de2d4717ce4575579ea7f353bfe0e1ee750c69a41f64370c3d0d509bfe50ccf11a94c1654692d93d82dcf0ad27108dea853664701f1a95e3c7766cb98f57b7740704a8c32fd87b4e1ef382cdb11c7219414f571ef29eddd4973c16e749e4c5aabe1d9d5c7baaa749c12921a41cf5ce320c06cadce1bb51ea11cc2c7961f74058d8f5dd17f49c37128f0f4350533d359be1b83a4f263cbd87f7fa4a3d716617f1aeeb9cec53b9c9e861f0a6239cc8f39a15a8c712a9ca2c9340704da999ade56ca4b9d270d1fdcf2d61fed8ddc390e8429e18f15f8c7b8da8a6631ec69263c5460b0db9cdb06ca68f76cb5a7774e743c3e5b)))
(pk 9 25 0x3dafc3b76e723c35ae29a74991d0a855b83c5090fe97fc1c13d491c78a1ea907a319457c9b3067757553df67bcac87ccc1ac394a48cca52a8e3a2cb8329b9d4e6db20c8e8483d1da8f6470a7751fd2638baa32a7a8ca3195fea72f99c1d5f3e30d1f4fa958fca5a8a4cc5fa93f94c365692230687f44c3af2eae69eff23c25a7194b60d87dccf5dd3db76a7295babcae43e34788f8eea1e8150776c7c6cc3da3183e0d7130d1e73ff92232a4de405248f19e249251bf4629a3c689284a7891ddb3361d1960e68cf95a0a4caac8dd4d5fd893f9adc78d7865299300aa6d30f8669eb8ec48a417fc3331d3d6aef6edcf53a4d865b0956af51429e2f21f603bbf306535a1f4fc48868513d4883a85de9f9b49ea6d9428f12513ca4650accd47d50ae528f8569f3e335bb9d0e37c65b20ffe2d56e9e83ab40f14fef41f9c1ccb5ed248a8d0fb9e9eb750affb8abb7eb198c6b1e2af625ae45cf4395e41f2b58747f51a4c7ab891ea7306f1cbf27))))))))
(br 171
(br 106
(pk 7 20 0x5ff48bad554a22179293bb6a0ac4f711fcb52d4fc6fb95db7751e4397e1f21f23f6f8c624f136c138469287ddb706aa5bad0db43e3f92231ddc522f4fa955c411be7ee441e54850edebf707ad20a1f2ea96ae8feb91799e96584142fa91e22361139171794c9149b6662147256e528fd16904769f41e6c5510c3f2607f26ba5b)
(br 101
(br 154
(pk 8 25 0x2123eee42fb1e2b94cc6547737e1ae28b8ecc13d4e39831fc4792d0e4384426f4e3a3ebaa2e6ab2b1ed789b87c9f7e23cc621f21c6cbec3498ed751fe6c9b9d5f8ca36cccd518c7b891ce579e8ca3e358c73318c2b36f23f046b1af08c687e2e1cf077a0ed98223f5d48e9e1db0e1a1c4f12df70a3c46b573128220aebc19830f9b2c37a8789d866c98fcf50c7823c482cd0eb48b97c60b6969063e3564c5aec378e5f306479ad358565720b0d5947cc708e0cc77ea71cd8587c6f3e43e1fe12d98205cf8a0f047f26bedce73e0d958176a3745c18f6122e362febcb63baad488aff5ebe2f1af20b596b4e27e146b5061f3c7bb8374105b9)
(pk 9 28 0x3784fd6e246311b486d5d578cd2a3fb11159cd76cdeb15b95c3623c8423f5864d256bc6f328b9d6e90c466feb4df88cbc312fccf51f82b9287c7a5e9ada44f43e6f5ce225718d0abaaf61ddcb978ec3692fdbd041ac291e3f8f1379d90e665b189990ef0e0b904f287c7b3e7d1e8db11b48149118cd61b43e4123abe4c930564d97eb4f50288c3f27cccb6f34176188d3a03b0a15b5c6ed6a4c7b5e43969bc765f0de109fad0ded3ad5646e4d47d5d7cafcbc2f3d255acc1bc717c8c435e31a4cbd07ac11e26f45f5a2d9443d2f0de115e6afb725c8298504769f4b15c9db928b08df3e931d83ca3d6aed9f55e3891beeafcc3e357e11cc78f061dcb9110b9c7895c91331d878e0e14a243c3e02b835e287cd773ad307ec104f16f53e85f6c41b0223f2e50a3ed22d1d9ac4115d79ad9f24b5a93aeadde42bca691f366c2cadf66389311c331247b78e73d4b24851f18f10f13fa1f18cc198287c11128f1358d83aa7713bd7e12b9057cbc6b58518ddc074fa149935ce3b337d9445a462e3a690e965b55))
(br 86
(pk 8 28 0xc2b97cd6e5f3e61145c07c733f0bc6ccffa609e96e15b0dcf059bc9f5e0469408a087f3b1ced4139a9980d2f6db58c4e4b1fb9ec48ec8278834463191edb6b1a1f08f9d5e76cfd877712cb62ba967c1b0707a77a38ef358ea356ec7fad6c98a12692df52b99a08add541a4a25fd8c113b09999e411db6dac6fabed3eb9529546ab5510f53fdd1361647dbb83d553d425aab5db22f3c4e3eeebf17715dd75a1e205b90d66ddd426b4b4cf0f108ebc235f9f0fd3e5f8f50a6d044f289cd1645fd2e0ddd43eb7215a99e1b839362da5137a4358561998145e33b9211942692cd58570632ac631afd875e5caabba67adc1e91ae5f2621ab77767cb70e1a93abea1b07ace9465044662716df62525bbab793)
(pk 9 30 0x24944a6db6c23c5cf6096e3763fb96b582e794d846d8a7b26b6e25c4f4579f8e442c55e70b70fc927a110ae6ee5cfd4e7eebec0f4bf9d6e1fcf82b7d45d6e2f4f8cd04e7f36842f230fd44c11b08b2e79bd823f354cb730706d8aeeea5473ba8f177564237aaeadd8ec78c233f424ea9b17ae4d6a4cf89f07529f22aa2d885448f26b32dccc0e27c866c423d05647e7d4cc313931ec3a87c43361ea1f3f154bcc3a07108286a4b3c407c6a93d0fdd75a23c2c619bbf1e445e4fcd815f608dc90f9859d078dd7e9b1fbe4fcd1f53b914d89aafab88f229e3d16b0c5f071555e839ad2f7d4d91d7e9f2320e1b6734632395abf2f82232b0f09a4bd0440bad118d9723575ab886d0fa6d7e4f2ebf6dc2f126bc7a87cbd5f9cd83b3c32b2f584c88b589af4d2bc56268db0a1df3647b9e3297a2f1b5c8fd2c233d30b6e5b06c1bcda99f5d6f7416e6e943f31247778720e6094ccf4db393))))
(br 106
(br 191
(pk 9 28 0x5b2d778ca5793079b6b89e40a2f5b97d725cae2159ac769fd6904bf9b04e2dc3e79a0e6b5444cf4eeba8bc5b028b4829b938b76b5bc5a3c4df1753ba3eba8b6ff4d9271f87b1ee4fc1a93995d1f29cb65c6dcdf2307e84ae9f6b64c827065e02c4e5f7fc3e49d5417c7e87d6f3636d6a67f062d937fe514f9bcaf73f4059c193bc9cdf5cbb7f54450f8f123312329be87f5ad1bb85e793f303a328b6b958cf518d0fb03bb08149b0baee6f98320ede8f08eae930acf31d8145b209be2d4daee87e944b10b9bba669344ac28e2870b6723fcb7a42db10b6de96998c2e88b77208ffe0e18c46aa5ccf88bff9179b69268568741d3e256f93682fa9174fd28277993623d2ac4b7a0b85657208ecf3615845a0533c0748d7e4e779bcf8a4e5520dc96a4693291bf7abf51124f7124ef33ea7609cdb7753e615734a87c1712c85bfad0561e2b8b0442de87fa6b50f2747c825c6fc61d6f20dc84679c3e37d2dde492a3ade98efab8e3b08f0ac48fe57208dc9a41d8985965ae68dd4de7987f58d1f1daea36d725776da260c7e4129e96ee11b7c79bb6b76895cc54bad1fe665b05076424d625f56b4df379e7fe5e5ddbd6cb0a6fa7cae4152969ad4781711aea5f23dad37d726f9ba3)
(pk 9 34 0x2351985663c4065cd296cbe3f9e6fa616f9a375296e3b5cde3b0f3b9d68dca52fe2411e8abfae3aba3c588632e34a5a5bae4de296dcbf25859380b9ac4bad313065f33cdf058fd1e08efc6e6faeac49bdad2f1710143e478b6277d54e66870562d8bd0f883eb70b7723b208dd49841fafdc90478eec4b0b8254c7b66e45d774a44c79caea5ce16f463d7f05d071048df53f2e4f104f4443f6661b88bf7e16e1f922e6488d6e3c67cb9438ec8f16d0fa9da4f288e7eb749fa03946943b68f2f2ba772971e164eff846fe0b8a4edae4738f2330a722d985d1248270e9f921423293c54457e5fa1df533582730b5c4b9b793809d07611cbc8dc40e8f105bfc5ab924f4ade6122e2ffad2aebfc5a411da7dbe5ca4e0f7ad09d3b9fa3cb92343e37f16bfcff2d984f17927d6e11ae5074eec243cf9a5996c9f6f6b877ad37c66d943e2f5c4a2b900c248e4b1b9094fd21fffa302ebf04e09c3f2d9198a3b987485bc2984b5bb36c79a226f41d27939b1bcb71bd7fe95d076b8fce658d4ba25c97ad4232d878e24d13d59e5fbe9b6332d0b4eca516f0a37a3c36c5b4108dbe62650b5f5dd49a1f5c90bbc5b2b9ad3b3141d5577))
(br 158
(pk 0 0 0x0)
(br 182
(pk 9 41 0x6111ed566931b608bcd278cd0a1ddfd8501f43e0bd8fae0aded253e28e5605fa3ebda585e823f46eaebed8bbcd63089f48ada3308f1622f319ac6d246318be9fb97f9ae6115a98f64a09d844ad2ae8dcd60351bfca63d21d4e3b2b18d722ff927cd662c4895fe23614965317a68c101fe9f1337d978032fb9313ee144a6b7f9e553518c6c243acacf39d0b4ec828386167598097ac26145fd7577f506fc651754e6d126cf8c76230b375b13d3ec456e793998e4d6568b95cc4f56b3aaf3309d814460030b2792428f100a8814a6bf1457f72cd6e238e46761de1144bf8f3483ead97abf6160f8bf9acbe7cd9a5ca4883ff337f44f5bfd85688d2620fae247934074fcd9e6e11d97d38eba95c2b359e6318bf48d6799e8df11b0ac4b093623510be7571da2f3463ef1bba051ea71c635ceb8b64e7d55)
(br 159
(pk 4 10 0x49b31691d0e0b5b89d4b6372e5e61b)
(br 181
(pk 9 31 0x37f0a6f190a6b2f288ce497c6b96bdf8c1aa9232addd5059cd7e6b2faf5f7c985d145caec48ec6607effc2a2e410d2166185af5255779e21e2293f251485886dc3c47bcf078a949b9e02f22ac3e0fd1dcab6a3899b0e8f119f782c3466538520c396cb55f37c3b0f2c2d7baa5f1db3312bb4c9cc2a3825c236693dbcc8ca629c53618c2cd4a9c5e87d6e57499f82c518d54bc91dec61f92caeb7619e21b2d91c6e6b9b1191e3d35be53a4f169564e4747d0fb08bab70d985e6bab126243a0f614a6c320bfc4772329f0add753fcbcdc8c9c82532a96fe82dcd96d94d5e3724f1dc63238b75c6649e4bbc8ea32f46b233117e792bd798df42da9892d7033325c7735de64daf87caf9e6bc46d1c28be23615830c69b77ae57d2f9e233679a24dd797daede3715f07134538566aa45ccdae8234afe4e231bb9)
(br 165
(pk 8 28 0x6111e4c6fb0f5cb56662242a78f135d2c47b7cf8cb2c25e333517f04665f0b5be2b05608db86687fc7cc7cd9a885ee75bac6c1930560ad980ff9a6b98e8ee63f237c3566f7f44b1997c919d74d73325e90cc56d70578572a61e2fa5318e1adca48a78633fa8ee7da73f022f9b73ebc9875c42ae7d932d9842b3369fb06a9d78e92ccc45f579e748be7b8b828fd1f8e74db91dd5cb7fb037485816b737e4c6398fc83fdc9737e15816def1d755312158527af27)
(pk 8 33 0x3e8a37e2306b7222f47b27b49973bd00d4ff43f8ee1fbe9f48d99bd1da4e47a1f3358df54ed52bb865b2bd6f1f3eb7b08feb701ab22e8bc9a0b4995df6c32dbea87cd6d2b90d7272b6756a8f92d7f85033b963a9f89f855c50fbc719c99aac37d2da9847e11b6b89bca6af5740b235fa4dbe30b840eafc4f2db047894dbb5aa1f4992da453af174dfae78e3e9b6579d05bec76d24e91944170292154457e6aae26f9bd7c39d9886dfe8dff97d89e0523cec518d677277dab8af2de93ea5a1f28f44fb1f39eba51a3bad51f5f92cd687c46b97db4e141f3fb2757eb96e1ab636f88c9e3c55d6f2fc5b01c78b0d890fc9972bef25c896defd3080c2e532e58807863c98ae5860754e239dffc6e3ee912ffd2608972ccfa761fd18cf44d36e1e3f65a1b))))))))))))
(br 114
(br 180
(br 134
(br 161
(pk 8 25 0x4bfb9e4f7b73e64b5ced6b8ec6d9b4e3ee5cc7221b573c3d3344b82b9ae5ae13934c418f1976c72049e33e14f7fb00ac2f7a0efb456bb68ed3e344a83bcc60497075c585274a82a94c4ef9f6159c83fd8cf7221d74712c9e23c1df6e71903ff1b0ae7985b920ff4c277d649c9d4727a83d3663ae207c5c6da293d6a7373c1ab3afb0afb1d84e79848d93d3c9aae793c16ad8e6791eb9e27fb9aab910427e936e0f5c73798844e7bbecfb0a2fb0afc6d71c935271b8c6762780a6d9f35a8edf8dce62c2f5a90b942bf418033d61584ce93aeb2ab9528a7d0971e730cdfa7d3d1bb12ebf73e276614ce9a22c9ce60f1cabc637599d73db14909910a289c952d893f6c672fe838769bb442efe5dac632047c59e7c3579eb1cb9cf76d72da9f4539a3b3)
(pk 9 31 0x52c299935b51f6bafc1e79bbdf53bbcd31d892fb0c3d2d815ad208dce6bb84d2d8731c56360f696e65ee5b5c93ed633cbd8904ad59c6318ebae101504b95f2e6ee798f33720ea5ad0bb9340acce3d176738f721466646ff3a795b9480a093583efce3f8320c9cf70b7db6b527328cca56a6397cce8b2d68db2e2656685a2d94b18a194b932371e8d44e10eb71e992d9cdf68ba299869720f56e5b672fafc617e75e3b19f0c8b98c07fba09eec50fb4671eb48cf84e68e3dcf783c391d17b527cb7872f99d6a66bec4f66731d868148e6b45fbc1ab6a560eb977ddc0dd241d9d4b5a2560e278ac82473bf0d6e9f31757e819f7675a9784fd619fd339f4cfdc93b98df5a9d8cf7e41d7c60f0c6e19c1facfa7d93afc055c1ec9f0a45328cf5a3d91d2eeea2bca3761ad4beeba519a3d0837c46eea8b49a1cb341cc4a504939ed2e33e90175d5ed69adf1312fb2b20add8637423adef776b43ba5c487293cf93e7c4ce4e3b5aa2e427331876cf57e6723bc727a7e4e027b7756e8af8934c5891bbacbe648bcd95e1e5aefc4ebb))
(br 183
(br 158
(pk 8 22 0x10fbb0d6ac257779ee5b0703f12527cd248909c4b0ad077b809b6c6b9354520701f2e7b655fa10816a4bf8bfd01618ddae6718cd67630d10b072efe23099df5b7aceb5509c5ab987112f31e6a9d2c2639b2713580f80db4da6f0720e765cce97607f59e55520ed52dfdd78633be8ac8399f12139131622c2752c49cf55149561c44b39ef14d74edc8895cf79de04c2470190a2c9aa676249ad727)
(pk 9 35 0x7e5b208ba158dd7e3b4e976715ab123257455b97c93f7b0c0758d9ccac9f448dc9a158ed072097ad203622938e3f8c44825f98176b3acbd418ef448b64f01b49ac0773c142d9d6821617d6a715b95dde8a6b02dcb5cc2271685b224397ac44aecd60d29739765a3d6d42d16dcf165f309122709d64eef24e891f7d65b4b889b7e78675c44b69381d417057274eebf2fb387883f3d3a758793e5b27d12bf35aa8c25bc33acbcef2242245bef670b7751d9d52d30aecef01507ac93976422762209d7c9f33da9de5e16f0fe26130c59cf9393a2d85b0b8864f3e5f0b44c16b0cb7de213be4e2719ed4c309a4e5f0e6105c2b1d8b40f5e57a7d89268090a0eb721d07011901a7c828856b8997cae97225146e2dbccc448915507e8c45f49e6f6bae41305e79cf7d0197af3076266330c771b90402aa4d083272d17231c9dac2b1138924e5d90b4beb0b13070bb0ac76839e7cf9d2c6448aa8231f58bd14b509b9e22764bb1c48e2ec4eee808e413bdbec44bf18e26b3b6b8267d2f2d106e407f58e5aefb617c48e61b98390749e1c448b427695fbce2142d2f9344db920b125ccebac6fde4517809ac76032f5725d81cc49b60f87ad))
(br 197
(br 158
(pk 8 24 0x1d62bc9c6e0d189c3d6846bc28c602b39273524e4a2a887af6887eb615176a2be2f2b20e13d086f58ac839099a20d4a36f5dc8bb8a5ca4e67610ad958d5896153426f597abab112d7e988c59d867d61a0380c20caea56bb2b0ad163bf88bbc324e8b139b5e727f783becaa66b2ae5d64f5a8e49549c2c0b3f4524e0b0df89b5344293e56083ece127d2125934078924f4192713972a5798cf8524e7689)
(br 182
(pk 8 26 0x3349c57255ae277d20b0a26696bcd8166943f253bc1313a95761e613664169259c9e6be24d1795d85f71a5e6573797615b0afac492d7cbb93a546331d95b085643af88f5888bcbefa49e7426d6c32e4dc2f099e63735b5d72ceac4daa3b8bb5504d853b09e84328fa097ad213a3b8bfac395cb497c6ef889fd63b7d2ed7561c1c39f3ada2166f273eb63caf8ae26b70f3b404be577d91e214885251f76628ae15da9727275954ec03a52e5e641d7649f0a89)
(br 198
(pk 8 25 0x41c14cd1940814cd5e24d3b605557da085bb51128475a0aca7a4f8f72b05b9f1d935ae962a9d65bd216c9feb8b2e49ad2cad3e4f9e8f1d05e5179d42d94a824f8b6fb448830170a528188220a24fccf69b0eb839ca9a555f97c26b53359ceb33e187ab193cb91318edc67529d6679f5d8ceb72270c64f907ac272f11209cf7b92244c76224b60f3de9f8b607709b38796767925a63b85544bbdb27b05b0a13afd1dcc89b6701b49057267b1116cad6727)
(br 206
(pk 6 28 0x9f5cfe36757f04a832ed5b358dda476571ebeaea106fb1c89f02b0a9b65609672edf42b7595fd055b62476893d93efa164d98f4a1efa6e58507798f36f02644bcdf48759589ceb8eec3)
(pk 9 37 0x1e53ca2b6fc1d622b88bd89b747712a3e30e76b083aba9f8cf6a22dfaa807512bb34a7cbba53114f0b6b9938ba8e6e5a585f5d65d99ebf80d063e3e2a3b82e6f4b83ab8db80ef0666bc7622c2c4ad527013296501d9b4104f55b75d51dcf2266131f905e42dc5826eb36c33dbe182ddfbad4af1c6db124161015aa2cf42da4e1313803a978e5672ba547104fc42f43a5be159d58916e4490ead59d896228ef2c88759a4aa0aea318894de127d76c302b5d4a6b3ca062ec4e7983313b0a136d6253eb71e8ec6d9f99cc2bb22d159d5e3b116247643a36c268ee6507ebb4aa245f89d2419754102c9c49d2a2f9b5b8c6374e97a5d80cd6134f93fd67d96d3acea72bdd1643a3961309c412571b863c2a3b9aced9d80d6a5d93f6e0ec6f597166883e380accb196344b3a8c998f441f3364e03b3b0c63bbc065ea3bad53a3579487516448562db3ab2b0989cc3c498579bc914bfb71d80e45668f575618ce72aa06b380b2a3b069e976ba8cf6e0935b5d85619e6a509e5f44b885b09c97163775b49549b36c265fa4ebb27dd693a24569136efa49c896120a2ee4c29d8589f49d88a836247a4f0596dae05f5aea44beae4277949acf)))))
(br 218
(br 127
(pk 7 22 0x17226d17db5f11df36ba5472333b21109059a2f1be5b22ed44ffd3d275162719c9ee20918c6a32ba9aa33b51c84a31a10fcf46f8bff15dc64432e396719c14d733138be8e1e87ace9712b984ab54f0e52eb53cd3f1645554483cfeb5c72d113941dc8b66b5be5cd7814d3164b27a68c9caf9f2a904d69beafbf2d45f4532b38985b09beb5abbe1827208ed3ebb)
(br 113
(pk 8 23 0xb91128b93c43715cb480e20d29e714d51e88975c589b33a246326bae7c952581482b95f8f5cf43abc959f4b96c1fa255ec22da4beb5aba815164ef29833cc5e416922654eb3b11dd6f99a5f57c72033c72c60ace39f078b01c34b396e7c44a6c20d3e1dd7c9c4f49c83bcc9d50e635224ff463979ae63128b62f7ac4e458b7865062270a2cb6ebf1bf635dfe907053ee1a4e2913aec9645e3d7d27f45ae79bac065d9f51201b444e5b828bb4fcb8897d6710a0e414da7df57c139e64149ebc79ae275e897e5b05971af2feea16c4e5fb913)
(br 84
(pk 2 1 0x735f27)
(br 99
(pk 8 19 0x5bcf90be9f4b667825ee0e87fb4077ca19cf7af6b44e5ced9db5b82cd36333c4cce666a027633d514b5ed82c1d520d4a4120e99df10299a679ad09f3c9fb292164e5c95e9be79c1f94f51485927926733cedda8c6b2b6b54f75cddc269f8afad12bdd3b8157e5ad7adc8231a957761a79075ddf4bab7dde038f3a547c965ab3904fa7626cfb0e2c4238ffab29ab2727be23b45d3e4d7db0d6e13aec67450999)
(pk 9 33 0x41dcdddf5274f8bc26414d8aa49cd3071989cfaed13dcc76225e609dd741ddc822f3d5362698520e9a8b9e72427258df525dfeb830e21209d1cfb0e43bbebb409dbe09f8f19482676d4fa13f198a04386ee0bb8349c654b2d104f7e7062fb9b3629aa2e57f9e4f208c8585ebbbb6663de53d5360a194261fa76e46356daefa5dbbc275bf98eeb4f1c89ea3cc7e8397609b89c7f0613ce5dee0cbe13390a3f75ed094bb13d4badddb18ece3c1fbcc77712799b6a2753c8993ba091c917b899476d3ca464cc78bc12eeb8358c265f5a8cb44629f41fa244ec493b8530a7ccae03b4a930abb177c18edd661b502ddc13b5444aefcfd68595db697d09877d6f283ac4460ee232319d7ad3ebcc76cb67e772528aa9feb6257e288b72b1aca3260d890b084e6b2934964f8a7d158b60b22cd8e46a5d89cb96a8ce1330679916e48a133cc8472325e459f2ca4f0b624d573d136e97042965e976eb01927922745906bc31c41a505bcfdc57ce61590412891d96e5e5e2f32cacd176271bf93f16bf1f75b270ed3cb72696c2f283c2b2983b50df3b2fbac2cd6904cd2a8145b49c16bf33dc971678c24d9397c44bcccd21e0e6cf5dde2abfe2c3)))))
(br 204
(pk 9 25 0xf8f597675d785bd517c2c890155155cdde5b87a89c29ad17a7e2e7c74b5c0604edc5a0d3dfa3301b2b01dde9fb93ad72d25dbbcdf615346397c262d4777785abb052bd3e2fbf3e815e6db5ef89ad2465e42bc761278ecf75db4b12d7452240afac2904578991205614f64e2ec794b5859adb616f549dcada46e33eb3ac56c4b0a292f1fd30a33b91ed9a0a626d4b96b9126f8cd5cbea5aef594e7fd8b17c1069a055ac5c2275da5e6334bb42399d872024f58d853dbb87f302bad9a226e46e6b53589778865c93856af77acb6e9f2fc4cb29797d1dcf316cd8d75f8f2ccd74eddc7b272bc79665e24f36af6b1ba3b978cb7f3223d2bc56f214c199e057944cea8c61326976b758f4b25e34eed137c0a2d47717e56970bd7ed2be6961eb187e9beb969d6a2c6b179a86aca0b33c7209d7e94776b8a675711e93d24893060ce6fcaceab28cbbcc1fd34c5863035f852f327112373314c5ddde627)
(pk 8 24 0x25a24fc13b58dd3e57f1312d7c2da7c33512826b09807749d6b721b99a7d166b49c4480dae09cb44cb95f19af0842ccc36cfcf2b2b1220bec5baf1735f6a3d973470cbb2a88a890f40b2eb50f4fced8f42d9c4fcc12224bde442838b69766805192db18f21d7780c6e5f2c62f44a7dbe028b75e014b65a1c40a2ddc9ac37cb6448bd340ac89212699af3273ee1b38c77b82e9d6ba4eaf32bb99d01ae5eeaf2fbec636564d79806ae7d553ec1c6e4aa0f5b2e5acd7ef1d9ee2ba269447452d6185abbd68878386b93dc88e03fa139f6f31e66e49f5a18ccd11227427c4ecfb176197777))))))
(br 186
(br 124
(br 183
(pk 8 20 0xa4b67b91cf98a53d0ea61b6163b017efb413c53ddb40a4741dad2d30ae55e4705815ad39368e5ce3f2941c8e058b29eb5aec2be825dd62514163f5ba5c76838b576798f3ad1e33e6fb05adf9ed91f87973c20c7cce49ea5c7ef5de9f6d14b38d6fd6884eb937872a46fe678a35a7747745abd3ed7339d8e76b4fa2bed5d05ddefa475dc9c416caf9b4b28b6c299fdcf7338ac3554b584e6b54c72291fa10241649edc7fcf14cf9ce4fb3bad156e3f4739e532e89)
(br 106
(pk 8 27 0x49c5b41d3e4b50a3f45dd576f77bb736db75a0e2d93a8e5f504a2eea8fd8266bb7ee039bb376f2f901c79b89c1c71c914592f95ac15111b6a47cb75a45a8eeb72b47ea575a2e7916d3c3762d9ce1d27f72b4aed6bb6138fd0760a2eeaf1e7596f270f0b609376a7ba0593ddb25f1dbba16ee3c19c1a90793d09bd2df8f6ca2dbb04be2ba9221068e3bb6ff309cfaf065b82c20d5a4f448397f333843715f3127e33c9dc787f6fe57f05b746e93527bf012be939eabf050e582e3c20d17d6ed2dcf239399ad1dc5a870591dfddbc393746efdc9ea443dbbbe3072ced697f6493d2873d514a3bfd4f707c71c9617fdc9427fb)
(pk 8 27 0xeb43a4e43c58b4ce9f1fb0df5ad332e5d62da4efa2d3380fbea663f6b587b4dd7d7680da4da96669f5ee8170e3510edd37f3ea16493fd8e46e9b63cf766d3f27c3cddbed122dfadbc4fa1d72531fb6a8535b5d49f8f079bd8237512ed8dfd98c2d77584e4b1b6938bd71d723ff937df816f97d335dd739bdd5225823f49e2c5a9e7b9082df586fb775f2874bab493aec93b5a16ddb1c9a8595f9215fcd077028dfdad6e89f799bc727b75c7085ba13e1a889bca67d5eeb19eef22c373c7c63c642c15c5e53d1c74597061c998ff6806799f344830a7e164965d85b7cd82b196e722f1c0a44a7ab4be975219a25bb37a857548582a509d5e569cdf28b29618b4dd47)))
(br 116
(br 166
(pk 7 19 0x23b99a1062dbebaa6bb5927639c7b3bac4d6bc7722b3ce3bebe22eae48ef751b9ee1b8831cbcce3c4c87ebf90a4e64d8b0719ae3d4299c9a26ed4f84dd63403b9dc79e49eb5496913cd4724b383458713841f6a4bdcbddea855ab9eea93c7927e11ff0c05fb9e65c083c239c5697545b142d8d9d71c6793b9e6a942a0f6a16dd53e3e8b70e184e028981)
(br 110
(pk 7 17 0x27c2543816f48770f2dbac8904f651ef85657591df589bc02e9012cbf5e61b77202b69bdd64498af4711ab8371e5239176de539b0d652d8b572eb673e912e69f489296d7b9e66f75aca627348f07)
(pk 9 32 0x18e9e27b35db3e2838b714fa6e26b0a39d70b65a09b3f174572eb13c4e09dc7d949f3cd7c525fe0c0b609fa6f1fdbe0834b3c7938dfe7897a23716bad721382893a941cbd017386815ded13db6beaca8ac469016ba6be98aba669492df562476c22d9b7ad0720a4ed1227042c7ba689a47459c77f99aa2906b56fb053e38b38cec73eb342ddd4123391f4d5d5f70a5abe637379274537a7d6a8911dfea597740578e0f676b39e376223b96cb467b92d48fd64771b91c4e185c25b1fdd5c33ac671ca7cb2b10d1899b146793b9c38810195cb6799895aa242db0eea75989683e31b68bc78dca55ead527b924eeb13e883ce96e57de47967c96d75758904ea17ebacc482268dfbaa7c7f09cc5a2c321c25d243b394e12b9249e0213bec504e61fa6d87967af594fa948f30f6a3e634b63ea7f08b6f32d571c5389448ac84e92f37d224cd79515f133b44a167c837276dc1a1c1e7ccfa3441b97591c8b24e7b12f9e7073e98452cda146fe311067bf061cf6c21f0ae7f735a69f55c6212b34f6b29f34fc93e256cb21aa489cfb71cc4a25ae4e3b3971ee416eeba3273f)))
(br 172
(br 160
(pk 8 23 0x7cd1237f1b666a59579aa6f1f3f88893da6916dc4a62144745ac35eb5a4897bc51e4db379a2d500d7a774b37507f1688a48f194cf98d50ed60b1b6224da8acde444db889b94d6896c66d6a9bc799648b3bb64e4d69367c4f09b3e5309cbf4fe8b0a6b5a55b6158971cd46689016b26b675acfabd97ef1cbaac7ad2ff64ccf94aef47cd5a3c858cd3d158e796773784f7d5073d9084e66c71ca774fcb2a4014d5794b3a20b931e0746d889af1fb398895fcf4eeb8e6f2fdad965b4e3f44e3fb62441758c0edbf8727beee28966fec795a3c6c1131ea14fc966ea37f3ca6d8ad0b13)
(br 167
(pk 8 25 0x1ecf20a97e3d9ce671e264f19d48f29119c27428b4afea147248b7abf27b9e3dc536c8a7e25aded43dc5014b935ba04dbaebd243b7a137b913751e5d6e3cad09e12ea0b9f9912951694d4a3955fc5d07a5d822f794ad6614a9b5497794167931c05527bf581602892b8139775e138f5d52e7e5a90a44fcc8ebb71444a5d9839b7d24b8e2031fcf22f0598a984485d3bbac66b1ce6291a4eeebedbe275db9ee26976ed644eed2b1e5b6eb2ebf15bd64c4cf5e2240c7b3941b35d4a15ba1782d3e7cc4a62f775e12b8d8cc055273058695a33428a3f04edc37f429638a6c29c7eb3ad38ead37aeb00b3d124c52ea53e522dba5cae61491319fd1123627)
(br 183
(pk 4 11 0x2901d4db525de1ca829f339e61345)
(br 153
(pk 8 25 0x66f926ae3ad5073e61cf7fb77525fe6268120e3487352debc44a2a106cb96e4d497b1f36fa44d416086e7b332f1abd59285d25686a771fbb61bdb83d24be20c972f409b776eb8e5bd118ac26d6649ac9e4d6014b985668934b6a79b5aa00e44d0b6a17bb5ad225f67e94031f6ffe5592b4721ac1cf91aa5da5ad48be50a9ade3e9ba02572f8f626373efbc5e5e83c89350d3be29df247d62c9edf23969296627)
(pk 9 26 0x5e87f8227015059e0a917868cd1cf70b13f9e3565ced8bf763f44867db26f1e3d80be6d46a898e3d0413a791d4f27b13f6c513af6471e6d45f3768971edb14b5eb09d1100ddeeb438fcbefa669ec262d4bb0abd59a50cd3cd50105b76dd5c46d8d67b9ec44f78d7f25f0ddaa5e1330f59ad4b9ba6b37b08288e09d2c05ee7b37b8f01e282710609deeb500a9841b8f5c59f54226e3942978db5c56ace1d6b513be4bc20d2e7b374530b0da29bc66eb374f2297589cef759b9429f9de723cdaa78f766f1eb8a16917cbd2b24b80bbab5258dca48e19a27e8bdd7f1299ec9c76b45d6ef6c2dc169219f3bdf46eeb3781684ddc51bbc7ac67b9cd4f1bb7127d713d922b193cd5f29d6f75b6374fb1787703c8baf694448bdf20f3dad59c8b9f53c1443a6dceb224227092d9a3770a3d828895a9ba8466eb02d084d043f3373c4a6e331060bdd6cd4881c81ed86c0566b381e47d20d6f2b54494bdc269a2699968014499b4fc4a6eb9f01484671a9f4bbe4de877307f48bcf76f07)))))
(br 92
(br 228
(br 166
(pk 8 28 0x43948697b96de5ad3092c9ad615df870cae1399a92afe847d09d3a571bbcbccd6978f3651db26bcd1dc2b1db5a63b48317be26684f5d0ff3eb758fe43590a1a8b66dfca0ee1b76fedda4a44c2b36db4e95c2739ad2376b41b7f5e6c319a106af27f45cc3923ccfac63cd97e42112bb6165a46fe734772456a36edfcbb7b0f20dd5d056198e7ba9fa16d343fcf9e7f2596df68d6937e2ecb47f309bee391684ef301da4f766b71e6891e7b4f9b9479a4434b29893fcf8ed99bbd37f35a2f1bcc5cda8628cc2d9acd484c24b6ec4a734bb09da4dd9b6bf17e19db61cf8118e613b7f5652117bcc2710e18f3b18fec48cd448cdc29650b7096c797b8db296eddb16a2b6b336b0cf605ecab18cc4f171b)
(pk 8 33 0x5b7d51dc7161fd39a02335e5bb4b2aea1d6a7bfa4d61a3ba48fc06d2d157b3128c38ef3e5b9b8848ef3ec41f8a51ddbe0377ac65b60a7d866b30da86c6eb74b07ef90596c36b76923b912c56bee6d210ef0a7d6fad1127d62af5bb48fc9af30b6290b784d4529616f0c6e6249d2697989c4fbdd6e79247e89627698a22fd1126eb724dab4abd1dc5b61d285b14e91b999bc054a350b73e1b2d06d6e7b47752b0c163f3cd5d16c5a43650a51dfd1bf8e4c5858aeab492ca62d9d5217bafca66b77a3e376b51752bc8b452fd799fcc2908f73ebb))
(br 102
(pk 6 23 0x163619be542716d0ee353e7f7ddbcc7529cc4a7d8af1d3e389127b9f8ee4e179686e449f35284e3b61bad7a1be2f6522a4ea509c890327f48c2b59f233e2d9cad4967baed71)
(br 196
(br 119
(pk 7 20 0x2c0605f96ea948916a7c02bf9b5a2d4fc535a2d4f82d344d2255a5a89cd6879ad3cd274fb7b440baf3ea7c9a78c1de24a67e4774fbe8145af8bad6bc796a3916be92d895d0a54df4fc5a0f52ad482c1c3)
(pk 9 28 0x4e10990787f2fb1c9f2f3268ce2edd2d453d68eec32d89a5a3cb79f4fcad3043c793cdd675c392c722537aca365a987d73e1ba36df15947e4d04b9dddf90ed5a3943a7ce3c09be4e5ad280a294202890669ad203c28cfe86f728d7f15a80a5a4b1ed765324f4a02c5c2d9f3e4b649cbb1da2e6b14fc6770fc6ec45262f888966ad50fd65a96a5b8ee2d59a5a98fc4768462d6802fcd0add4fa970fdcfa292d887bc7f6e9c7eb4828bb05e51fb5f0c0d293bc5ef3f23f1d9055e2df596a910bdad3347e535788330d5a6b47950baf0d828b8d9d6c4d6b78a64162476fa211585b6ebbf8d420d65448a4b4c318a9998dc20e7c1c96c63eee70dbec7139ae7aca0267db0dd1dc25edb45dd3798abc6a3f6b5e61496c6e449998b8f254b582414f86aca6f2ed174d176374626ee2548fc058714a688408df6f93a95f30b64ef27138e36d858a450521dec4af707c773cced814dcaf533ed29ee891349687224bd1b6b290be271ff58e374365a1a327c48a52d88896f0ddedb1242af5950ef88fd82a53794fac7d3f92c5b5e34abc76e86b441baeb5dad285f720bca526f0795a3f2998b046e968254b860b7f114e1cfed))
(pk 8 28 0x35a292d9f7ad2c9ad177d6de2270a2e396d341b6f36a790a5a6b47c4dbb51bb5c8bc76e8361706a1b7f4d603452f1386d9ad6e8b45b35a3f3754e3e22ec176c5b7968a5924282e5c7ca6e86cf228f8fec659427e3cdfad13a3b8913f292f691bb3e29f1e5dad409f483ed82db2dc70ddb2f8e5963e16fac6e84ebe304f728dd66ae20b8f8e71c1f1eecb52f169ba0a07ccdb58c6eb9bf158f2f46eb30198c78297976d279bc74e3e24eb3746efd1ba5a06cbfc7492b55d1f84f8617e5b376ed9f2d52453b83967ae45ba356c79893b06cb571c3beb24c53adbcbcbb0b682b89fd4a109aa6b09c796f523f1be289a6d9ae7237dc730a6eabcde9f7d497bb5ab945227451bbe380e39fb32773b229bbf10765e2d8e42722589eebb19b8971f27))))
(br 102
(pk 6 22 0x91f2a1f0a8e44a48397ba9791684eeb19dba7b9b91dd088452dd8e64e16b52f05cbb73daa1ba5e8fb0c98f33bc75d41d1bb3f975a444c502716c93fb8dc5d529d6893c9ba5db552c82f65)
(br 210
(pk 8 29 0x21df42e29214365dfd4a65d8e4cc9675c3884b62991248a979238e446ef3c4e39f9d0ac4e095a0b45b268da494ed4edb11bedf8445292edd67984ee0c1b44916481d73c90a6f2998e13e3177a2d68f3b184cf9149ec048fbb212eb145f1ff982e6ef44c42d8d975f1c011c9ecfe6ea8b4723857e5c62da9f69421b5eb24fad2ec0b130077625ba5fa44b5b8ee79b63e92da4a62d99ccd4a5dbad6a448890f68b9e6fc2c1312b5ad0d84f8f01b99c6c27c236da25373d6309dc4ba2457d8697)
(br 188
(br 60
(pk 8 24 0x4f657d0d2f94a1c3fac62d038e670e4f690a1a0f1c40565793834e3f58f6397b8e2f693ac644bca4afc61bdce382c09b280ee71e5084edd3e236c722d6195a5f0798bac36c722d138274fbac5b5e3c9edc180868f195a625f7584cdfd1c393753e376cbdc0b1318f597c35448f19ea03908ddc3da3ac9389ac61782090a8f276d2f8e2faa1deed90983549ed83e51ec27038d9472215bb692f77b6e98948f197e26ebb50f28949cd6f923bb74cdf50981329639f31dc1e239c97c345a448dd12b58a58eec796ef0c44e08c7af5a11c04b746bee4d313cc270d01b2b04db3e376c6252c6a5ad1b)
(pk 8 21 0xb6f6790b6a5f7760089eca1ec4e4a50bb4891ba8e2caf2d683c27db0075244b11ba8442da67d63e77613668db6fa3916d63c4e257cb68e0ecbdb0b6a1589099b143c96cdd04984cc1eeb2f4cef8a25b4851439ede2435759127e69066e84c9a62f224fb37913abd3e37269494dba4f9e31c89d53cc5bed8fc16feb0a2901eea3f4fb5a4279fc8261e16d885b377ac6eaca3ca14488e12824851316d4239126629a15e41639215946e89ae39e44d6a7db45b2257f5e29098f7bb1d9ba1066692a773459c7f272ca33407c263c9a8e5b283ad4f953016e8edfd13b765f794a5adc3))
(pk 8 27 0x1651fc916257533018e4df6b93e620deb14f440d15a7f5b84138b68fe14d16730863ad4ff582cdffa108d7d1d62b33b0a097757562ed8e53ebb0b65a19df5729beed9a25bc229138c75a00dbc5637c1cbe893e22d9d834cda50adaf37aea616f9747589dba1c7b3405b754ab2b04f20f2b53e3b16c7ed1e0cf8c9310b616feb049107b45a44e038073776e10c709be5d8a0b5f45b3379582cd6d0b6c4769f2ec7342334898a7c53f4a138d842c4e6ed92151c71d9be6f73f08b6921a7cc6adbf41389a3e3fb12a541d3ef3114dd2904f05750ac8b6ad68cec54a6d47e7cf313fbd2d0d4897946cbb37e11fc1127e6e977856a5d1b912da1cf31fc4e9b71))))))))
(br 210
(br 171
(br 172
(pk 8 23 0x345c46cabdc868b12b072389fd521608a5163f306863de416bf1785e8b964ad257c7a1483cb8622f2c6c792a1ad91321c0ba157768afcce4709a5d9e12342b76e382f1b6319e10eb4ddb8ec15bc5069b307189ba474b912134590e42341a56d8f7cca14536216bf1776250add679ad4b2535dd7e1e79494424710b1755b4db35a67c5e3c83bdc84641e36d716098af85bacd64b6bba78c7dcbebf33bebea44b0a564ddad13cbc8e0cabed6c5228be2e212973a948eae0962a0e07cafe965ad5df8f0ca07b51895d1d6146e5e99b2b692ee9a328fe3365c336efa244297d852bb7a66d14ba984f410dd68ab6e67bbd14276f)
(br 78
(pk 7 28 0xf96b8b641cb4912f1a3b9ae46287abe1ec59f37ecea0db5e0e2de121a3b98628bf7e0d158c7215b86f8f3096d0a2efb38901c43de47c2e2141c8b897780e9d3f86e8f80e614f4e907c0f49f847f2db7a158dc4f8390c176b91627c73126be10f79e03a746f5edd1bb71d825683cc4826f)
(br 166
(pk 8 21 0x3e8d4b883e876db39ad5ee28521d90b7cf6db2bd989e0713fb61385b2fe191c6761ef4d916c56278a632a1333d52e3343bc86fee7383e107a36c630cdb30c5feb92bad1b8dbf901f4e97c5b071cc567c9d99d713192a7d3b3350776db56e863ea844ea86329994ad48e5d9dd5a8dc8e972fa770834beef4e8dd63fa670ac5b8b82b41d1dd07deb48699ae2b54d7780e2537bb6c4f8b908cd4310cbf6e0ff075c517ed907d6985f266761944f14f736a28b4c711d2cce0e2d87b6a16ee212f3c2796e1c73e0ee3cc1b5a5f26afcb6cc73350e1399cc6ef1b)
(pk 9 37 0x19ccf16b115a97d6e3b1fc265db4a0e6254a0e4ae250e42131dbb6a22b54e39344f3d2b75a9648ba269ae8313945bad07976b884cfe63b3f982f5229c7a1b7550c50c9d4b4384d071fc76d25dec85ab505b7141c9b14b5622a89b7bc72d4c70a5c43312cc0747cad78ea561af20eb1b1232a8899b83157b65f19dc48e5d9ef4afac446da3e3dc44c1d2a8b859dcf438d8075656b77d2197f19e554196a63322aa2ae2221d258d5a21ec8835e7b95d1dcc88c660df125b5d5ed287f92d44c7f06f082b6220b7979bd22e0c58a5674b8565d908c68b27b4a1dcf378d0bd1fd072580ef31e6b6b97667d684f318d97c268fa2c370c839170e42b5337b88398b0a473ce96241e8b99c15a1c6bdc1abbc35c4b51eb12c475a1093d891d0c3fbe986aa0f57ae2c4486673b107f75a91da4fcd820af9e5f1a1d88ac6488c6619b6694f1bbb8318be315ae51ff5aa52ef890997d85162fbf2745e4b58f4b20bafd863f97af978e8b18d5e6b610989c0d1db83a7e11d97d8918d4c2e236ce338d2bcc85e85cf330f25fe28cf8633975bafc9e5b))))
(br 153
(br 166
(pk 9 26 0x30e146e36ccf2f9ad7dbf35867e16c65f935b6e45b1bb2dce50e2beb49e911a615f686279d87bc56b4a97ab18e40658e745b71ee79e427db198e5853af8bec32e92b9ec4e2e6fcbf71c5769af3e9adad3d283e8ea8326912394b9d6bb66b8f8138a22be394dd5b496d225f6e53a0dee4266fab9c7c7cc2766d7d1a47cb62be2434a74069737e3fdb18fb7db523901b8f41c37662da3e0ea6f978b5a2f097899a111f5dd2fdb4339f6e5c89826370a50a1063beea576752fb0a74161a8efa49d448ae272764ec480c5b5fd78fa66bab3a9aee589b8e09c66331ba903afb88672b64ae27cef850defd1dc265f30c5a5cf7e4139a4c90850a6eb8e9722bda68418644e50af9d372199d1723dc513fd025ad3b1adede243710b9bba318d4b9256ec66120cf77b62b89dc41db31c8249a4486b76356ca1c2b12bb6134bbc73d174fa3943c58ccb634d0b5e043722a1dee2799bd816ca3b86e863d1f61e2d6eda25135486ae3b0ad25a1b9ac7f76c3da0f851b287d20710b7c696bc4e10fdf1a9c2dd9ccfe65f5c5165157e2fec9dd6f9d86b0f54e1f1c3d292e985346316c6dbab7ad9306e3c7a63ae25fd690e52271b)
(pk 9 27 0x2bcba8be8a3d1b65f1b111789f2744b492a5f1c899144f44b832f98c93e246f4dd695f852e37b126f97a0318eee432be2d4a35ab7133c924644f44bb66f5df27171c4f5a2e389d07e8519b3cd72249c89b8f146e1ad12be36b5a09e976d1685a511251162371c53db15a0f691fe2a4e50b1662f22d104e09c4cae33a5316904df32e39b7c78335781bbd12939ec34277cb0ad22255cc47f112d697dd45d4bf09c7871fb58561a5131b9844ebaabdad17dfb4eb4c55941c06f97d3e692dac45851f7bb0ad72246e6b6f027a22ba885128b9709ede1a0d27c5b8f011121e2997210e5eef669b8e296377b92e44f37af9778090dc98b5d122262d5d219753d6246f9d69689bec28209c2f93bc7706f9624f28f9357757b0afc7a36330ae277e5b0befaddd1f1eb76410d999adad2d))
(br 159
(pk 8 23 0x6d44a25ee3d812d9166d44a44449b66b2280c3837e8c916bb22cfe2296cd64596adcec8b224c60062ec1c282ce3ec516a19829e138fa03014b25723a2d120b4bb4b4584afb55baee552fdcafcfa2d9043613e182b309162d6a663de4ad3d57518c5d5b8f48216e5cd1bf07b0c16260cfad8abf2bdec66bb1721e0248a2b457573df62c0f2e8f4139545afa415c80abd1dd3cd6976ad17634afc25c84c2c3727)
(br 165
(pk 8 29 0x27728b80a594ab5c7f37cbccc66ef43a7496cacde3fb454cd681add86970dafc18d7a036e9adf21089e9185ba2f7c8b406d35d31121d05d723fae54b2ae8ba534b9adf2c24776eb0fe98609dc96d165cbcdceb68505bc71742dc23f916f222278f35a864ee578997827144335a9e8b16ce972d32c93b6e5d6ba179e813d6c7722efc71e26f1c5d5d47f0135b0998bf444327b7c360ae7fd70ad3ad248bbc31eb479ba91ddec8acccf1995c08075e6b4a4b44f1b22c4dba1884cbd4cbf6f938897d3da2e0f7795c025a13298dcc57102b33431beb4dec35d9f4c17b2683d2f9d07be4d6075d2324882e244c65cc5cc2d75c79bc638436c316afcbb45ae26eaf8af93aeaaeb2b18cae622d3e853274fd69bc5d7e8ddd72b83cde2531c261b52f8dc678777)
(br 183
(pk 8 27 0x1164588b551ea4b5db5bb6b60f770f67517625151dc825c9b33a571eb765561459618cb9eba93cb62ed0c1f2bd6b453a5f4429763fa3ed91da2d84ce15b123d615aefac3132ef7e3e5dfad58f578fe8f8ba0b1d99ec4aea04ebd778b19ddebb1acc2a9432bc71f728efade79147ad6ce9c7a79bcdedf8bbc32705f5fbe35e32c49bc7f6bb0c82fad13c89827ad2f298d973c6b435a97c6e13d685f888c603778b705789432f8db0109a29162d715a87a85f297096869398d9cc29f50a5caa395783c6e0318cec6cb38bfb110757caea8ae799127a5c065b12ece616bcd65f1daeee7e13bf5cfaa68919d7207)
(br 166
(pk 9 30 0x1087aceef20ebe290649d075c5ad6244cc498cdf39e9e039f5162d9248e1a8713c267b0735ac2475a8ba27c1fdc7bf7b5cf783a1883c55f97c6e2e99c83a1a3bb0c5bfb31245ef61a0eb509a105b1ea1b89850767bd06a0e42f62bb49347fb915c392ecae7f019ad3c9a9c778e0357b5d8ed249ced592be2caf1322d9e5511f8ac4ab2ce45cbaee5a93fbcd73184ac7d3d0c6e154069e3b7d574f7ad2f8d68dc635799e8fbbc6da7b831933871335cf6577118e5b14b313ed41b6cc7f612f99c8e7a337b5b84d0843f7abd594e80ea0d1f01aeeb731d3c7ccedf647458846e1ae43fa4eb9690590e3fe15797c3457131c7899562c8bd93490b0e1847ef61b9e6d8354f76c8ec3666ecccaa5f6b628f2d6b0d2e5f13f09e916ce2756d4383fc819ce4cd832451484fe6ad8077675263cfcd429b6359973c81dc7c6938645dc6efb4f20771680d8949eea1b64ff1c7c71f229fc1fc3de7c9caa27c1cbe41f0d893388ed74b5a8dc3d7061fcf6ae39338ca7a9cd087ad70324e553580ce0d08db5a97c2b0ff866713e0fb6f085a93bbd6a678fec387015a1692a80f99bef0dc45283d8c8e8b65f5dcc77db4884560ba2b439215631fd8966a0e41d343f9db0efce7bb7ad1b)
(pk 8 36 0x278226cef72ea9be8ee6b6b8dc2b611d9090c5baf2ed3ae3d895c47afa8a7c9270c4bcc9c2dc3a495af61a1c9ead43dddfea5e2d715b8bc863e78f2b8c9763190d6ec2b58a04e4f72ce4f036cb62f21b3e18b98aaa5dd7cde5cdf82693d72b3a9483cce74df73e4e9c709b64f61a3d619bd6a5f5c75a2eede3b1799c5b612d1159d7749c6c1361531220cd3f5a95938d7f4be0589a5920e6fb925cb92f5317c33b92f4ea3e3b451ef78c77d24e43bbabdcf5c4bb098f2a68b6f82f0f689bc5b75f8420fdb5ba3887152ad92bee571107b52f2d7ed893122f1a778bc2b4bbed2a7a21ae47ac4a5df59b3914956722fe96c2e93ad68dd5e644df5dd5b457cb5986e2c116d7558dae3b73cde3689)))))))
(br 216
(br 171
(br 204
(pk 7 19 0xb543b2c4e201cc65f099125dc239e9c5823b2246895a0c261ca359a18c3431e154cda4a6f36327f0a0d2f176bb97da53e131fc823b4778bad27c6b6e6b584bd62241310cb5455448d9ac168b)
(br 78
(pk 6 21 0x728ed63c6cbb6f57e4221ef364db58f1de1108ed63daa0bd34cd43a2ef7218a3c9db8a425d894cd433e243a19a46fc730908d21c5e4f1fc7af1c342697356ddba412b41e628b)
(br 166
(br 134
(pk 7 19 0x18e1778385b87720e96bf3dc250b0e1df79aa107ec78ec9a6572a8e93a867ba7ab527b485b269bc7f14ae119b0e1dc513f0cbc2f11d5c643d8fa1cc18efc71db27847327a1a8758f69452f13f0cc1cf85eda1a3b334543a7de39aa334442d8691c7a8ab18c97c7771)
(pk 9 27 0x1db71e9a5d99e37f3cad42fed60e2d9593f976fa3b0ce0e9f16d0fbd0b647e7d7e5e9763baf4f2bfc706ee62b861d3d6ed3d348747113e2ee701c4a3fbefcb6d9bd6c9dd452d90ee8a3d129cdad58f2fa921d7d3ba8b175af6c8e5e293e524b6ef23a5c0773a1d9a3356a251591b95dad692ec963fbea790e8b07176d517e9e6431f390ee762781fe48a3ddb6912544f430fe765dad4278864bdb150e35de9150748942f8e20e8648ad68882b8b2038636aa5c435f0c853db7198cf1dc3bbe93aad5770b70f8609fb44a35245b217f3fc4e6669ee8a326aad54beccd2e39a391432f77da0e3299ac797cbb39a2eb552474ba1dea809d4db31bdc648ee61b3295c4722d94314b34435749517e436c7a03b8fa9ea453bafc31da9763b4f098e3d9bea7d52d0e5236da51dcc7579d5953e98ed61bfdca3347bdd4f03bd697aaf4f2b99d7ed2d758f87710ed1117b833e371f94b8cb84b8dba10877d3065e9eca9f3098c68a5d8ecc2536901d3f7111cdb11fc71849ef215d36c7f39bcadd5f86b94cd184f4cd2456ea5f2240ee9709a2a104f427a66922fab8f6c84d4442f7958d72ae2da9745ea8d))
(pk 9 28 0x5f27cbb7dd68c7447f03d14c543311abb65710c31e1ee175aaa1d93443676176421d2c7c1f8dad438a3555bf1565cad188d84d31706c2eb47b5e614f8aa97652a1d1d8aace3048463d6a0e911346b535deaa4237f8a30b071d9083df177bea243b225ac4f21a0ed92ed8e106d5903606d9ebaaa33ce39add2874d358fefad97c415b107abcbc17f3df1c23d298a0f16224bb09baa3893df4f8a5a0e42f1c478b19d8a1c68feb57958898a0efa5da7bb61b70667690995af1d16458d05667c23225e5f209af0cf88877d244bb4362220fac66452eaf176fa97c2c4421e33a68d7db17631c25699f0c33e11b0f585ad3b228d69f82177ad2449a62576156302bc2ce35e39070d3176d2e471a83d5e1baee2eee0d92f9cad28391c7eb1976c538e1e58764c6955aeb5854f8ede39ad4c0bc769d5783cc6038f2ce132f8c88bad4310d89ad22c5efcb19eaa93e8be18afea0d2ca5d54be1b2b57e489ad830bfc734a16c86db82f0d836767afc6575aa8aafeb957121984b72f47f452e1dd7914718b25d041b860bfb398357f0db12f54183c9e5b))))
(br 154
(pk 7 36 0xf77998ec9a7bd6a753baea6fabd2e0b2b56ad3857d1753e6b2f90cae5537aeeb898eddae56229768aba9d079547eef625d998c69537df12f4d64149c7217d7927075c26b534065718e5b1beee37dc4c2eb80a25861e87bf2dd)
(br 177
(br 188
(pk 5 14 0x7ddea6fcb389eaa621dafb0c7f2580c56df82c36af69)
(br 204
(pk 4 10 0x7a895b95a8a318febf37d164d)
(br 166
(br 60
(pk 6 23 0x4f67556f5aaf6b82d594fadc646e26b4f4e0e7737a5b1daba9386df4ce5f5f836bf61974bf3db5af3)
(br 212
(pk 6 17 0x1c91c1b838268442538452bb06d5f2700e9f09858a4c96e9a296669066748890b6a7af7450137ec2867b)
(pk 9 28 0xaa3637619ad1f7d57861df9ff7a3953e7991fef1b9ec1d2e778adf60356dae4d6912e1c6cdefd0a56a672680c6df53b20e4f1dc5096365b35da4060ddd43d395155f270e2f31fcfdf08966f64e877d3cc43a35ee90a6f4dea7b0c90a939e6630f421baa7934db0722366699976b1a7df463497bbd9ad6f7bf0c9a8a03358ed63d5b37d63225f5a49116d5e8f884c9b9acce5701b4ac7912d747c5fd2a6b86ef73f9acfe69d44ea49e1dd1c5c60e8a6694c38a5ae2bb5a58f2d6991c30f47f3b015a14f6b4165769339ed14762147fa6180dae5b23f5bc247d862dab33e0ddaefdf86d687f5dabaadb4b5cd793a78ed3e673193e692f1372be179fc82ed754fd6a5cbebf13d220d731dbe8c89f7135a90a3498de66ee889ecce2d90db84ea6472b0b69b5cd0edd8ca271ebd85ad27d0e25c33dfaa8a5d8ed071ca3bfe5e63ccc71da0e3951dc06bb99aacabc5b37b1fbaafce69e617ba7cbe668fafccec341cbb23e17f4dd8f46d8c65f285bf4890749d350cc317510ec7a79be9dc263ffc9750d8588775c3f9b9ed14341af0d3c7f5753ba298cbe4899fc7)))
(pk 8 38 0x2d8ef27cb717f2571ba75ad6f43d16dad1d9ad4a31a28d2ec166b4d33a7bb72bee2798671335a245d8bbf92e59f25a3b8dd3c3090d0ea55aa7eb46e0b55073c2bb1271be135bc744a29be361fd3e3350eea18cceb843c8a458367ace79ae2af22a780d4a4bbb83d224b78a1a13d6fd0568933cf21b4b99a7a321357976fb691b9f705071d80caab896d9f50d3ad691663078633f9e61d96d756b8893bcb78415a780ec421a2d9d7cb72dd34c4bebb86caa5db5a3193cf3bf036fab51d91772b395abf2fabc7f5d486d23183cbb27955adc3))))
(pk 9 33 0x2ba67a509a62ce45c9279e44d0b18cf8c95c9fafefaa0cb6416b445d6b489a2c123701dae9f62489ac2db3a590b72e35ab9be6ba688badb8e12f86c30fbb1358fe5f24f177719edc4f9542aeb4f4166b5ba2c269d2f8b657fb75137c718c506b72d8ddae574b26fb0a5d772f976d6a1802ce6d9f191db082cccc72aabf95d6ebaa8327d78aeb5abac9d772fbcc2c611c7e7afab70d67b632e887652ec538ef1c42475a8d83618f3994a3483a7d24a4d61b16ceba982433182b3b02b672e2853e2d90d5fc7693e15067e34f12418789ef305a2400a2dd53c35cf87bf4891ff7a7b2f876fa57c21be90debd757d49656ddb18f4b243aaf7c4b6c071f37d595fa7779a6384c7f2bb0857f23498e9e362bd0fc712adc8ab639404cf13fbd2e1b506d6cf8566b5125f3bdad3761318335e3921b0b7a43a63934367b2e9752b96dba18512bf2b5bd2097cdf1fd2cadf5ade1f695776721a836b53a6ea7f0c15d5bf92bd1f5655b3d91f52fa132f80cf9f40c5248a2420cfa35ad27c632f406c23b2440535ba2d876f9269af48a46c8a6e5683dae6f314eb0caa672f))))
(br 198
(br 171
(br 134
(pk 7 22 0x8eccc4963d6760aba5eaa938e3da527c5669612d942b3cb9239b6615c73782e31aca350ac6e3db887a5a5ca94413d5c75a37df9db2e397a63729e2794aec3d11e7ed41be1c30c6c276336121f5a5e259762720e5cca9bc897785777)
(br 113
(pk 8 26 0x9c7178ce3550aba3d3948fc585ef9138a7a48bc305c6e9fd6502bc377ae26192c395baf9a7c5ed6ae708430e9f39bb644a2cacc1db5654f27c29be6219f3957ed267179356e6e84e60d298cc6b76566752bbc792d9aa15b0482aeab2c31ba5e44986d2b2c586d93f861e22e8e7d60e5deca7c9cbdb03c31e1af4570ad1f52bbc5e2d912b284c1ead952e2b71e80eef45b0a575fa7c27178a6c5bc73e0e379ab3eceaef5757ec32e4bc3d5cb7452c145f76b2a2c6a8f5877733a944b09cc559448dd5c83c68f824abe1e90773dde9e15a7d4ab75f83d536f09cce8b5d8dec25a30a1d5ddad3b)
(pk 8 27 0x47c5eae85636c82b8e5d88390b6857b29f1042d6e0380bb95517a2d8601c2f42270bd12c4774799529613e6b70b5abfcc5ac32d85b4fb5b7e16d636731147d4ab1e9647f618dea6c2414f8b68b0e2ce9c778e427a3b37436ce792a7ccb68b872f55160f19edf933c071285b17b5a5eb480eb92b7ba43bb11cf536a7330a75850dd3d8f9911bb865e8c647f6d8dcb56213ababf2b47eb76b61d8785e42f3d0ac823f9873e0f30d5571c5fd5d2f4891ffcb5a225884e5a9882cdd53173855a84795bb763e6163d33de3a2d7e138bdbc30eb58542c31e30586ea983adc533ebb3e44ea4d1bbe23187334922472c1c5d98c3b9cc8387831eb5bceeedbb813aec5b0c6aa5a10c631fd7730add43a8b3b4f)))
(br 153
(pk 9 35 0xd6817c8241e1a018b8b4b966612b58893e2d614c4a23ad2f1a3e3f82eb8e4c78c6706b9ba86addaea0bb83195cf36d844c6372c9ca2293b09aa5d04c5684e5f7cb5a1a8bb04ae02270836f4bd168d7ee733ce17d4cee57541dbc8ee62b94f0c8d58257b89b50c2993aea1b179e86b506bab0a4fd6827840c35413eb52e56bc7018ba3d61132fce8ddaebb86153e5e319bd88c9d715dcbd2080be24d6b80c359220926ab71722eaef701615f609d98d60641f5a33d737dc93ec46e89076c089b0a4f87999ad85ad22436e413d72d53c6e4f968f53abb90e941cc9d6ad68ecbeba8ddae4337aee9d3109efc09d25ee41390a17dec6bd2d71c4b5ed98758b6d0a4f912c16fb9355851baea3d8b2e5198080d7e6b1cb721ac69bf31a7925de34028f996d2f67c5acfb699b080c769d0f53d12134067c09c1c7634651dc06ac96f3ac24e96bbf7a0f61da5ee4297373bcba8ccfa0e63856032b85f3aac8ed849f022d1bb6bd8cad6517f2197a3b6d216f4f7216652b709cf973a45bf1187489aae9122d857e375c8c606d0a938deea6a9f2f785117023e4cee7489dba2b8bdf2d735d129d313e70a5b)
(br 159
(pk 8 27 0x8f96cc11ecb78467b8e0ed9f6d983853547f104c64edf8891327adc862248b2854496c7b1317f3698c099ee71c892389b6ab8f82073854d5be0f8175935ab8e8209edbb90c72d8c637611daddadd245c5b55064b4862eb6dafc76b75dc5dad05d7eef4e8fe2eab28f856ae90c7a8b2ec766695da46ec28b6ea6b44e10eef73c8e26b76ed2466e4131387e5b1e8ba22dec36b7671d8b49e430b57621eb4c451775142dce1938126b6149fd6e198777)
(br 165
(pk 9 29 0x195e55fc1d563d12872f52a56b4dc90c6b00b33dab9ad3a6aadc87bca4b929d21b1e9bcbd1dcc28190e2b172135c7378be749d875d4bd4a92c93e97551df5a179b8135cc9c96b1ed25f00f9128ee871b9aca4729d01cbd8832532e4ca2657706225e5a46e1b1eaeed6e08a4d69c87227ae6146689316bb3c69311aa49989a7472098ac9a4f3d86c3cc9c096842d702c2a1c5ea1d8be48e3be5ae0f7d95cbd2e7050fad1ad437121d3c422f520318e935b770fcdd6bbed875a4a58203706f61bb5089939274e383fe149f2b3097f2db79ab8e6a97a1ca1852866304f4eb45d5d90e09b49780d82f1cbe319ad6f0bd851742b2f8fef91b80cbb6a8634f13d0cd2966b58a3baee6bae831c9c5d5a9bd851aa497c8745eaeb5d737e04e4e874bad493a92f985bba3b98aba376b927bf8b1ba374bd7286d770dd16b5ac115a790dae8ba2da70c1497b4b5d8e5b)
(br 183
(pk 8 35 0xd661b9104ef42c219baa7caeb28ec91b92bbe53ba7c631da3e2eb09df851aade5cdd4d683a56c9cb92145d95bba9fb88fe49cf44c79612e75a15a77194772690c9e3f1eec9070b8aa5c978f4bd5647615a3eef07b5aa607b5af71ea1c04a6ae8ec364fb51b89158f5c45d4b90ccf574768f883e5f05d859c090ad3e6127c9c766f0ecbd127c75c6715d485d1da3eba93d27448fee7ae4b60ac55219adcf2ba8b3848907c9d6a0acecce33f7a2e104f4ba16905bc3d9f6baece7309c4d65d8053e8939cc62d5c73bc4c165f47727aeae79bc6f162f42b4ebbcdef901b0927b9bb927bf14c0e1a70969f19fc3)
(pk 9 26 0x5c8732f6b4690cc2dd45afcaa41d169e37da8db6eb76c14fa2ca4939276b56441f31de38d22d9cc2aa61431749f2f12e896f5f8de5a7a0bc838dd93bc7458fdad2253d84299c44b990ee728b4f542ad7b641c26b9179bdecf90f23b4baba8b33fc9e96cc218d3e1582b3f36569f8730dbf93ea67a8fe5f1ed31ff2d68bc5a3760abb8624e8b1fc261cb39eb0d7eb9018782eb742ec9c86ae83c93eb491169bd7eb9bb9f2ac90da4be2eb0d168f8c66f3d453754baeebf5c9720f31d775f8b68ee250b3d976ad08933abac32599b845f2ebc71796a5b5dd7eb91b112d715a8b7b3053e374d61c899758b939a6ee49d5489308dfc8fe24cf879275d85b6d1a244632b41e6ec388761fc8f7cf078bc9396cad1691207a3ee609991ba8622554b51b8385b3752c6e9a4ee5686c6ebf2ab3a99c553746ed51742b1d85d3d13d0c838c693b78ddc310cb62f8dc76d220faea31955875d01dc9c656aad44c9ef1caa3d16a3b8dd865f16cbc554f8bddb01aeac35aafcce3195badb7))))))
(br 192
(br 166
(br 127
(pk 5 16 0x15b2b0d23a54beadeb55d2680df66b2ec5a8b69)
(br 134
(pk 8 27 0x1788457522f43a79de5b0f7830f4ca20e2da7b9e97438691c90bf4292f5d7aa179e42ddd5a487684fb2a1fdc678b8f8c37a96b2b498527999b97a87839852d8c641fe81ca10960e7f3bad61fcca41e55cf3b09e645654bbba7b9dca4fe639214066fa85c2931e20e7a1a7b2edf12b9485697d51f70a13aa14f4a907614f57c45616f9e6d4c790718e95c2977d536c3516df9907672ee4ff73be2f84168bc4fb2a8516c7bd6d51ad2f7d2bab65b65e9be673da1c5b211f180c7f9f0b5d6a102f15eb50ed23e36ed48636a89c087bcbd59494f5db77f506f94e9cd4a82ed9697d2eca53e8bbdcfcc5e5d)
(br 83
(pk 6 26 0x870bdcbf3c7d63b595e39ccae9e034e877f43fcfaba7b355752187f04e34be67ad426372f16c20c1e7ad7ebb90d7531dde2f1e96d89426521bf2032ed074e8b6b7fd9338e45d)
(br 55
(pk 8 25 0x27c3bdca4e6473389e1af6fa8b09f854779f174861853c86bfc2b495cb613831a7b2b692fb7228fbebaa52bf13e7c76eb17516435bf84fb2c3074a9ac6d9cc12b1ef737d95a7c86734bb6901ad5772399cf67216eba19599a1bbf33fa1d1ddf16931c064ecf877f53ceb43339851f2196c01e56ae2e868e4350d3d89d5d4200736a195df53ed912a14f6ed6a838418e45b1b99c8e7b2f)
(pk 9 29 0x4585fb50e533ca18dd5b2f4bb3f337da58467dd487638ed1dc2dfd018fe61bba78616854f1797d6a5d8418e5b916f4bd1dbeeb4ce0bdf5253c7a395d4ae2ea2ceac772380ccf3e10c8783b0a033eb1c7f3bdbd31c06ac8f195cf2fb84c37730abb4f60c308a576b2ab6ac97a0b8b68f98e6fb1168afe0e8ee035dd3ceafd3ae7c644cf1757e431cb0853d52ed69ddca0a4297e784b6cbb3fa3e6f9986a73beada0ba774eac44fe6b2be450ee1bf9df59de4b0835e30e1c63b90ec7018df2d85e93a42f657f42f2182eba80cdf2b89d45f958178ef3e3c8fe29391d10bab0631e151f0f71136fc45b7a53e23be23f4fb7e01bdd5cf1815a77c2b3aa0f774f175087a528ee03471dc18ca273e89e129ef0a3670b167caec3d675b841ab6339c48b2d87bf60e13e2d755940633fc9eda45b3e32beaa0e5e2913c92397d4ba9f91f19edc7aca0743d133986da0776ca11eddef9138d)))))
(pk 8 29 0x17752e0b4a7cf5438fec44df4e8ec108d0d8a64b2fbf1a3e36f5a55622a0d653d4fafc630b9582f2c29af5abbb5dacd69f8ec962ee85e431b5a357db062e45c6c18fc247f4876d699b9eb2831eb9541b0a795af6cc2b5c441b7c83cad4770d9f2eec46fc76d776e45e953fac20e620220fb595407859cc20d671076d1a36acb074f0ed5483e17ad2ec44c2be6fc59d62ee957e75f54eb36c84a6b2a2c5d41fe9f4248b411d61fcd6c2036b85b3efaf283824ce576c84189f4a5fd69895a41431886a595752eb72f9ad3937cf6c178eba8c6bf175164113043212baa99eb585339bebf2f185418240b683c382219de5ec2bdd6aee6b6b9adfa1b5fb4a2c4e07d613f663e2ca48b136b8265ece5adbfa832b84e31b77593eaebada2c2fc63456cb8093c365b))
(br 172
(pk 8 27 0x30c58bf3ed23caeeceba5bd344ca3f3b521998c7411fe0e8a1558cff58cd0bfd6bbb1456b95c314147c6cf6098b96a77f58a6ee44a1005c42b7b070df59cccd3f2e4545a1d0c4a67f0a4fdd4264a85f09f5a3e433319ddc897795e0e2084dcf423904a28b4875755aa7f5a45a7c26448830c629064e20e637598ed690a4e411fc875752b9eda48b77bf39e1b98b5c86d293a68cad6a7c82d1334b977106f322885d65e90d14a44206568ff7e62973db49136e2f8b4064238b2b4b82c6e2f92c72473321494b3a5a262b74e94c36c29add627)
(pk 9 35 0x1ad125517aee8747cf31fc9603c28dd8ec41d8e225e6675622f47730aabb2148bfe63cfe32dc276f862f2a63feb53b95ac44321e61a2458a0e9f449f25e4555d682c0b3cd9462867b5dd7fe815a89fa62ef17eb4df269ad5525a3e3f8c6c4478cf2031b693e8895dfe9ef0a1fde65e9f31ba3b8e479b58c6d704e5e7d532d5855413e94feb4d6a689fd69d827b762201b147e744fe145ed2c2ae93842273547a5f2adf8271fc5fd28a0f71ec24239269acae3e9ad7d139adcf6a935854c31fb82d10f4ecfb6e4b0f554166160e93afc93cf8f38fa5c4c5f9138514c4ef1c2275a628588a7704e26639acdf112be19fd2682cd71735a62aa6b75c93cfa0e575d84262669f2ec87ad2a9be5717a085227178275df0515a26fac7a770d827856224104d7783a4e0304cec5daba3e9d2d083a790713c7153614ab84841c7645a039545dc1ddec45d97141d2a4d558a0ad7c394c4247e32a8917cbc5d834f67c551e9c7a7a7c82533b155de2d31179aa366927c1d211fc35b2354b915e6dc1c6294c61c1213594d3c8ac47a43cf8bed429a7cb58b9e8998496a0c2f13298845ebf5744a3194ca4bb0bcfce8309b4831e9113eb417d68b))))))))
(br 180
(br 96
(br 167
(br 190
(br 136
(pk 6 14 0x97023549316266c845d754fc3d629bfafc4d21c0f387ec2971397ec3931428599e92958c4c39e90e2d2910e0fa5dd5738f2727571237e6c5eccf7175dd21b7)
(br 161
(pk 8 25 0x4587edc045d75478d5fcc19e4c53b8fe6f57396e52d93c8c79d173f3aab79773c6fc587a99eb2a2e79a6b327762417178db155833d00b693caf1bf94a6dcf7dbca48aa163ca5c1737d1692f55cb9ce7b713d9fdfc5b8f50e9495cf33117516958fbefe36336d3986c724231f745494d92f6f3e36b3b9d4643a6a79ad71388399e798f3f45d3402fb6226bcceaec8cde78ba331393c3663)
(pk 9 26 0x1e8fcc9ddde7af882ebfc20b8b2744e0dc5c57bbc4e679b3e2a34233466a5b060d9785aac80b3afb4973dde4e9f98317a9caebc5419093ab105e31ceaca17c5d88a8361a5dce0de26dc1f9714bb64c2bc8e444b038536e727863678c42e2d146d9835b8abf60444ae7d39b508ef318a95d0a5b84eaf2f5f6872f18f4c4958c6c3798cd1ea5d859ca4966170cae6d3383b9dcf7da6c8b4e33691dbed5efc6b9550e6a7efbf0d87ec186a8a6dd0a45e2466fb53b9e5573c5c45aa94b119bcc5e9a2492f0d2a159a3f119f78c21d66a3493f98f1d3853b5161653a115aae8a1e4a14ff68864972c514c39264cc216c4d157e140c742ed2b82d2650b84660b8773c8b5394f073d0e47ba05c9594db0f94f866141f0a8ba686d364929e29261f59542db8f6628b1fb087eafe57315b894f4a7b7f0940a8d2a8a1b979f)))
(br 178
(pk 8 22 0x21c2e53d0a2f70ae3814a14621731978c39f1d7e5bf80ef5e7e32e80b444c1b1256a29ce1ca63c5bc90fd994b9f07c977b2e57918378e9fee8b43f2e926874576d6e736f1e255eb94de88729b0980ecbae2df1be1ce874f43da737d87a2c3a9b3f199f6c97afe24f4489624badfdf992f4294e44d78f5288d7828126c33e29e4dfd1011e97803a0a2597258e201fb75add8500a851aa6d864273e161ce72f4fa1f1b)
(pk 9 33 0x133458144f98e143bba2d12b256ce7c07b37b7d8c8c58c79d2e18e1c8b4f8102b6363c4b9527cc60e18d549f6f8c44c7e10533427cea18c9fc2bd27403bdc8033f8881e778176170d2e4be14580a547b6f94ff13e37249b79f30f381ee7491c94ec516294bb312b4fb7c67cf44d0a05cdf67527f0a772560279e913f42824f78cdf9f0bb5df14eebf2798cbd1df3e04b99d2fcdb33ac5cb944897a14c4aa31258118a2517c241c895f180f83d941f8179a686788b9de38e56b92d3ba75a4df2f1e38598b9cc2a75cbf3622b292b0658b2cb4efb49cea2572e6602f497f5d7895a7e2805833bf122dcf68727a285ec4e4284e98f774ea8c1f60c16132573eeee4834589592a15afdf19f41dce875b97b5e30cfe241e60f43dfb0a7ae1225e42564fa78fefc268b225858923a8e53184ad852ababe3b404f2b74397a31a5a5c0a17b7d73a20af871fbb632b9e9549f5a5f0909be8a9f69011b18e491fa7dd631f9d5a661fd38f1803db97027cea1e37efc05cb8fdcf7d99b115c51637cdb136e40753c4ac260b8787f7e7d0fc092d5b2683c8bb951917493d9a1bf2e0b42984fa9f6fb4b117912685b727709c9aafeeb09814bda2c484be71b9b)))
(br 139
(pk 9 30 0x18eca28e5a260c6e29e2b0d728e6fcda9e5751a1f36a93ac16877d4265d8e6dc729e48a623d2b8dc06affb1a3d6ccbf8b013ae5cfb37a4a2ccd14b449af6f8a14b50eadafc62ce1580cc193b14bb1da7da4ae0fff10ecf8913c98f3dbdc3947e93586556d1b972c52e0d61c7e6267a5cb4870f0b5f59cc1b9e427d36c95d0a6137d3b9bc162e9accf2fe24fa872105989352e87ce714c253f673c846132c38a21e37b336d948e97338cdf8e281e6da1feb22bed3ddc57f598bfd7e952fc15465e3068a09ffb0d38e7fdce1495451b4d8da16390ca920f33ebc0bfb19b6b83754f5792e7440f5f1f9be33239466db287c3fb719d38eb4ac96fa661343e60c6317c522ae484ce5c53db8a598ab1602dc88e6a318172e0970bf62489fc78d7e91caea25c9456e724bb0a339b4dff0d853368a2f23abc084e8139a923b6adc706019ba1466fb53a4b067f979db28b3c5d8a4ea9d24e492efea87227c12ce28d5763ebe2062c43a4b80fd8d897d6ce89)
(br 153
(pk 8 26 0x4dd0a5117f3a8cc4c51971eb0d6e50a1e28513af4e805268ab93e7fe7d09a901194724f68b3149ed5c023150c93eafcd35ed125716273ed18cc0b26e29bf788f586c63c56fd2850257e926dec9b579f2590fd7e922726a2c134de125e7d46318f7125c80809e6f121361adcc51ffa099375cafe7a6b518b409e4d0bad198277e9f60c524f1bee41e971b645a56299245b143eff15e9cc1ddc02306265e4fa6d6e0f7f942a7ee70a5ba9cfabaa4c7a329e4851f664d7c47b85d78b9ffd72eeda9e13599c9f62c118f8acc7227007ae4d56595a7df11da74e68b1a8e4d7daa466037b98e3518d6fe3943ea54e83c6e131dadf5a2e59be908f5d577f291a92b7badfd172e7d7c55e7d13a2c09f4058a24448d915b57e226856483fb)
(br 97
(pk 9 29 0x274d687c71694b5fb833e6351eb5c8e52e7439154e02d7306b291dcff4cd3ebfe5cfa4f6627339a46324b715892c62b2b292386fbbbbfadc8e6718f9c0b970e255669b00e7d0b1b8bd152c8c6271ceaa97d6615d631136d2ba8deeef690133a5604e4f66b7079882cae973d99cdb7777ba8c6a39455d8e77599b0eee02f8a6d24ed7222c95bbdc7652c293d0e973337c72577fcf9b4d902fddae8b84e731eefe3f3fd85f13b02fc712b175d56ff3b9e2df9d2ea3513de7c138101102cd39cbc02cce7778ed3eb7f6d5b9ce1e5bb12bb9e7a1eb9e67a78cf70608baa669f4cac2149d4e662dab7f4db9eb7538fd1c7b99e7a8ff688fd6d73984e09334051717c5198eca4e4b745c7ab284e05b12df19f764c7117fbd64f9c46231eb31972d9efe2aa79cca4724eb3928911ca5b4e709e5cf68a8743e2f1b)
(pk 9 32 0x1d7b49f53a25867e92790494ab6fa357f8b40773fe2737740b31e739d3c4f1542e2cda45a7a5238a438c5970b54a67391540bcd19dd6028a4ac7633fd5cb5a97618b527bc8acd23ef6d709c7f96a9516eb33d711f9e52e527f84ef7d919dec3d4ac7bb935a05986d77198bb7d8a038d4a4f2e712c2cdaf72efec31a79cf6fe3cbfcc67c7d2f552bcce8a6627eb495f592516e4b909df672497b094f287c8e7b1cb6d283d9f09c16eebec124743e7b528139c6c7568d0fcb81e4fb12b4df7f825dea34dbe914ce94daa5f64704fce7fcb8e4f6450491c0b5ca5312b59e9d7729c09ff8585d498a45f89ce9e5d87a52912bbb9eff516675e18895235adca2f8a4ce6318bc6cf63900e0466f8a7dce1b011c8dd9c44a7d3444b1154892b9ec72037f80ae55d5f14d98b5c97f67717)))))
(br 102
(br 161
(br 190
(pk 8 21 0x1de0f1d3989540d8bbfcd8e761f8988713f55eb909cef67559bef62515170ec4c3959c6465696c52e1dfd3bc77461dc973cb61dfd87663b1237d7dee37c0c871e48e401ffa5b63931f2b17d268cbd7dbccd7470edde66b5cd7c293dee5523abcb2bbf9d76254762db9cdf3390fd1c97a45ccebb383557d9780db2965da932785633de2d8d4712915b8539f2e1b03e49567c130bc5b525e8659d465d81d3ea57898d17287e5e6ce0cfc0b5504ce4971fd393ca743efb6d8a2928c0f95d1716cced6abfb9eaf26c83e58d7298f22b221a4f13f12e3d599307)
(br 178
(pk 8 29 0x257b49b0781e959760301f32beb6253e2f578d14d0a15a018c72fb28dfed95c958d26fc8502ef26446a15abd2e938b88baca838f4be354e9321322350ad5e2f2e9170d0760e6ab2b3e63d7e379aaf3bd76a14da84c2e10a4ea933989a714e94a9464e43f07ac7ee22fc41eb18f49d8392b20fd69357c913e794bbb588358950bce2f976471aabd893117fd85f5387bbfa88a592939bec72e70d57bea6a84d726fc9cb94ba54958965b43e350ad274f9db75be25cc1cc839fc6fb528245bf704a5be71b)
(pk 9 28 0x1e40613615b4defb0de36e49e553838a18edf09c846e974b2eb1b036649e137dc9c6f17c6f9c0c9d8da522a4e1b2447cbe6ffaefefb2ab113fc183cc6d2b03cab270ee7d6562249cfd7cdf1ea49c6d6337de46f83fc70958edd6be3ce227a2c7429be0e9724f9075f2590837114ad63cf1dbea330abb2aacaad3dd3ec44df2851a98f30ada569f9bacaa0d53a5d27b93ccb92b67c4af9c4c794f155d6c49f06e0ed7031859f2faf1f4c725bcd57f6b5cf71e7e0349c8b727900fb89f8349583a3b22fd4fbe6c902b2e27e3b5f01b113d46aaf37c3585399216280e87a88931ec44f349df5b2808a4825ee3523b115c83d5a3f87cf34e0b74ff61781f73d62cb3e2f228acbb3f3625c7a4ede25622ae41f0fd3a853784ac065d8db2a4e723cb54a74fb132e20e1bead57f25687cfcdec72ed3e938e6c645c8bf5a787eeb7b9e616ee43f420d4762406367d91cdc4b75ae43ffa5df385c5e6510d86f3f14968b90ac796d917ec83b5c77465da4e6a8c77d9769e394bb9dcf15b2f49a5727cb7072cbaee7ac617fea9d3e764f2e64efb0bfac6a99b)))
(br 136
(pk 9 29 0x77dec2ff8bcd6032ecd9672f8df9b57b5a6f3fcfa5e273e96f380f0b00b3d614b62fff08318e62f2d8c672d5c9917ed6bef38bfac05f5ed1deeb32af4d8fe7c7f9e517398b6c283c2da1759ffb5f4c9b30fa6ddd03b072fdde5f1fabdad4d9bc76291399a8ba0e7247108fa65a5652d99d36d681d49bd8a72d84e876b5c7c507a2da596897d7232b5a60dcf37cad4fa283ccbcc6ab5aaf1f8e5164e1e64b2b8e8e96d63fe9f6fc5fb9ae52f976b1e25029e877a2033e994ff1eeb40b627c8bfdde3e7c7ab23d4aaea5d8ca838ecaebf6390709cd65db480cf32fa6d7232b5b850b69b2d1f3196f6d1aa1de63b9bf17e0a7a1ef3de38b9bf34abb6cf81e729bf27065a2d26f96d72fa2d256ce4a80a7945c98f3f357f6d5380d869f3d0f75abf256d724ebfb90c64ef312b56bfc0ed78ceaf197d10eb7ac689f329b3db9c5b4385b67a5)
(br 151
(pk 8 24 0xd65e3d9f7bddb6b8d05e64c617e18dc93b1c614a7b6f7079993b0c3c66ef1daf5e0d2564702cbfac1958e4ece75832ceaf93cf8ef1a52cf9bcb477abdf3178ec1e6b5199e6c2f9d99c8e18cbdee9f5693e16a4ed6865fa92c694908bc938bc4e3383af743e7b8a1089c1397a7c5ac44252878b5de13b0dd7ce4fa8d892973cb8726b7acaea34b83c8bf49eaa1bca5ce57e14c64eeb3c95a0f52a5fec7d0d52fb4da2bb60d0f279553e62474b95a87dd707087c6978ed07ff)
(br 171
(pk 8 28 0x14a6b285af5cbca529d90c561bbc0a0b27cd2af1cf29757a59358b59d3617cc5263d4752cbeaa8b4af6f27bbd2f3e13e7c2c8b8d0ed7f891ac6f1fb12780f8855e989964c1be8c6e52ee70dd69152b17e2b14eb44e2fd9cbe1a6b589bd365e7b9179f41c6c0ed9de57e02ec495a5cc18ef1103483f6cfccaab1eb902bbc7695af3383d5a964790b3471202c97b525ef362591dab4c57f1441fdd5e874dbed261a7dabcac8d5c907bf0ef9de432934babc7f3e365b)
(br 106
(pk 9 29 0x1fe12b4adc7b6cf24f33cafc1655b94729712d78e0f1c9b2b8bba520e9ccf653fd8e74a02ffcf60f398e40ec39fec4ff77a796c555f0c9cd0e4ad4a377d95c72273e8c8dcd655d6924c64e33bb64f398fc0ea1f1b1259ddb28be9ac2724f4a4acde3f6b428c9d48dcaaa7b922e2562496c7ef7a771e256539d8e49f6529ee4065c9734ef30c72dd8c8e2570e02c8e49596c9e16e1f3c85bb92135b5a5f1a33fd80e510959a59cb63cfe9e5ad43e6b2784e37a50b65a06be96c27291bf294a37cb60a76fab547714ac87422e697830b7f607ebf73c79f6364f2e4f351ffd0a6f0cead1be9594ffef1c671b3df660e2fec60f3786f120efe978ded22d9ad13be8edf7279b3e87e03a632e22d7e35198b39ecb61fc9c930e16a4ebe5399ee462957f8b47241c2df4765f37a90b61b0f90fb98769e0792b41c76964df169bdac0f2fee5e6372ca69928ba0eaa33ac67c8bc9858382cd6375c8e5173997cfccf6643380fdc536b1b4b8f1f8e50fbe949ec9e871b9f)
(pk 8 25 0x2f14f42afc98f614ffb8836c6df63a7d5a6d23e35259ca77dabd63397389596a3bcd878cd57f979b4f2328ee7a7d9873e9e26ddb6fae518d4e17f38f52e32c37e65b2e47ffd2dbcc2fe83b063cb4aa94e39493d92b16ae476c458ce632c2a6d866d62ba9fe765bc4896551eae4c57c2d79485896f2e75a211b041dfce6d4edefb43ae4958f49b5caf8b62d3b6647d6f1db5c5bbf1f8af32364e8b4f6ce7df3b5b27))))))
(br 78
(br 158
(br 139
(pk 8 29 0x3d1bceb5c763f7fbe20345925bbf0822a3019e4121ea7a4fd5c9f5cc4ac2d638dd34f28de1f129e3937687e7344c586e44934720f5d944d9176a4df17fb6512b89524f2b90f512da344adf5cf14aecfa8928cb82ff3df46e733d7750fb5da260cf2c4a21585720f62c5be38a5be25210d28b58cd1c8250e973589485ae1a51144e6890126a746f148b7f808d772791290b6983624df455513d73f6149ecc40a93f4e63d35435734e1db970de10d764f73f73c61d90d8b07ea3143da7eb)
(pk 9 29 0x448aa8a6d019553a3d93d48680bae3daecfa04528915589ae5b162afdc9c17d447a211a4f21d79af89edb7ea4bed0fa5c028a0f7da5d548b2d3b112c26380fd77bba42527b939846a4bedae227fcc19be4b39df61abb4be2401bec5ae50fa4a5d8524f3ad607e76b927bdcaa0271fcff4fad64593bee2e30844c5a912916f643273066fbfd0fa2e924b349ad250fbfc4a4b0ac6b9d2e2704eb9370b890fd6145a6684f14040746985eabec6d9edcf738226e32752971e9ab4e005132715e2c8b6b0ee8c6e4b30a020f3169550ac5f4ad8922c272aabc2b1be137c628a5a015da1f4bbfd346d15e769c7a8709d27693c8896d520e717e8be53723457dec7628d34e413ae6e50277337c20ce521fed93a047b013f36878bec452898b1f61c8953908d11249c8905c2829fb16a72d1e680dc9edaec290bc701b49836242737d3a6e43fdbccfa5cb9c761f82b8aa7028efe92ebb428beb))
(br 186
(br 165
(pk 8 24 0x12484965b52038241bf53e66245b448964a259c915261cd716d73ce5ca37dfe952ba5cb67ffd3789927aa09a898906cb7d64b9f7fe2cbf0ac7d6396d72571685b448112da4df012159471755177592b0acd65e912a773944d48b83f6ffd07bacbc778d5d81abb49fb06926f66f217d37c7ba721f9df60d5d83f5f2560358cdefb5cb164e1b944a4d14b9cf530e8b9169c4a45e10ba43a91a79a1ae9b90ad0d87ef1ee49de891730ff6f3)
(br 161
(pk 8 23 0x14e20e2ded4d30b653549e87c106616ca87e5c2ffae703768bfce39c52e65c97a7ed9f62ca9aedd3b90a739071dbfdce2cc25da7c06f8a85373bc5e76c6fac58cb95f977d4e7eb51a48e4fb1a75c58eda904bdcf21b4f12ea5d6a75c48629f13f6681a0d73fa9392b59572291c45e0ec5129e5266ad38d441fb06d8c8386ae45fd673bade6b9eb1a1f2b9f58e9383576fb26abd47ae5786c93dce4ff4f27d070f18f163ccdceb1b51)
(pk 9 27 0xad5f68807ae57e2ed499be2745e3577b6be20551ab53ed12bbd81e52d12ba8c685f1a6b477631e7cc6a66be2795c94a8d26af43b781fce45b0a4dd722fd972ae4f2c24f49b9d0e4d6977822d757beda2046f837dec4c56b1d725385c8b8ee5387a69851dc17538df055cf6c31dbf7e689be8ee958db1426d94fa1f7bae5083458f726733f9afc1eff477285a71b7b7ce2b744fc7b29ffc8a35f46113ba9fe13f89e41e25c59ce9753812eb468ee477fb6696c39b340bd60d5d8733db34132d9e6079048ffd696b9be37cb65f84d5a0a2b42fab414d6fb73e142d8fc3fa71a172be6f8942b7d93d270573b6abdbcfa767d2d3ed7616fac0f9f454f9e50fb12158ec8293af9be9345c79cbb9df651b9dee034e61d4fd793f1dc6e4ff5976d704c8b9f2d368d51a5069ce9fa51b)))
(br 190
(br 161
(pk 8 24 0x2f90f8a4930f8293d263f191cf328741da94563f49a56d3e2fe21d3bc28b6069f89ca2202bceb82b2917e0ff61a99e324b90ee65fe6b297cf4075be1bf84145d3dcfc4b4d145de7989c5fe790707f5497149ed19f7850fc66e4189d90efd615079f07bdefb1d815dfc43b0726a4d2ba70b66f82f2dab60388573d074fae4a20f0ecc75ca029266817eaa852c75c988b6518b45e5d242b1ab9cc777f0280f99ab28765b3e97abc6fb924d090f85e344e0ef09178a05268d55e6f97ab2908bf693e3b01799e6876a2e73355e1380ae4e226e143d3995bfab28ed2a032ed2e8b03abef398eb8a292971c8247e66a9c051a525e9be5d9089458ccdcb5d166881268b70713)
(pk 8 27 0x99a5f504af605de694e92b68ae4061d25e64503a3f7786a832693c7ab297ad2874b1ed7645fb7389c761c67c4b8b1dfd494999a135fb9c5e3d2f42b5196d83d0e73624bb79ad2fbf71eefa5a2f411570a5c57224864d57295d2eb91380869489826959766279c32e7295e235fada3b7ba7d087de12d51822426f8b91351452ed85695f8bce7073689d49b140a3b3344b13514d33fb43b15908a62e568dfa33dc943b2f39abccd5509cfa699f7b1f177b78d71da4cf1ecece669557d2569f8b334272153c7724b5f0a26955dd37dcf39909df4e45c923be27cd29c7679a1c0869b2594ef9cb8ec4b5c6fa59a0da483ababf9f1fa56f0a68e115d346243d799dcef6f9d87b3e09d2b1351dc142b5a3dec44df65b))
(br 194
(pk 8 27 0x3ac3b47464349fa55f43e965651ba1df656c503c82fa3b256b94351dddfd64eeba8b0a06ae62b34052d832be2d95a4acf61a02939e82abccfb129d6ba4e5101c6e6b2cabe7980df51dd89f4041e4ae8ae45e272e4eb13a68042afd29cb636e2b9dbe758debee75384e569892b37d275e17296c3f4beb79a4ac067bfd3597cdf213cd271b84e361de34cd7da4df57543f8a87c034adce27208ddae4ff59d6aa1bb7c2fc29f7075d84389e4e022b6e4938fa9f4c7ae420c9a6682777ae53a8794af82752a28693572fcc6e6f1ecdefa370bf279f2b68530eb9f504d15524e7668b12e70a57f58355583910a9f30f5ae53a027e64d50a5b0a372b0adf8b)
(br 106
(pk 0 0 0x0)
(br 198
(br 116
(pk 7 27 0x16fe1dfb4b65f0ac7679a7cbb1052b0f297381ef60b9d784df089b91496c6ee70230aa53d6f14ad2024c79353afa94a3b8ddae6f92b2973abcc115942b1dbacbb25a8f5b2b1680abd79a03b9e512fa8c7eb8e02b93d83ab48ecf3019766b1b84cdec4d2255e78496158979d5652ec4e011f9be0f06809be4afbdb53ea335827ee2d19ec51dc2d3b0b60e1961b904e8903d1dcb727)
(br 136
(pk 8 26 0x56aaf7dc4b8d7f3f997c6b1e5ccb2c9061e810ef9cfd4eff3155043da50f5ea6aac6971129f1e8567b285c2b4479d28ec822d7598a5634bccaadf0aa1eae43d13bde8529038e28513cba94c215446abf98c504c81d01e44cb9f999ae79547a13d8dbc1e6272a83c41964c95fec6b937cb9a7355e4c2413acb6ca19224aa412f0e51e8ec829f2ab0aeb5ca199262569bca7db2615a071da2afe357ba4cfcdf5bfa1c5a09d89e404df27)
(pk 9 27 0x5b05b8eb69bc367b69477c28f94fe3b0a372f8ecf3104c4f1e7d63d2c97c66b2f8792ddc972c2aa154c85ac435e3bbd2ede61138de138b607472a9c98f2b496e0c2e3134fb9f864274f972ed28bbafb2f8d2e5f528d8612db9a71c87f737a952beb1efce615c18d95a414f8f19bcc476c6d449ff89eab199106ca285321a7a7c4f303a7a8e485eeb937cde3f39b9e9c37fb61b7e6a5f61f85b9f41c4ac966f213137d6503cdb29e7d853dcf4ced09e3d12d42ed4a8d7b9513ccb90318aa9914bf305bf89f183cf834089ff74442e677209be553152991e9aa4f6750cae5079f0c8179308352b4f93e1e5e9720662a32775512b2aae40cba244b96bba021a7b224275d88918bac366f792f978f635ae404cb68b6ce63b16c734493fb432f35201e70c8895ca916fdc615bc79620f7755420e5da9048dadfcc4aa678a5e5dded8f31dc4d349ec3bee4e27d7c6278c79c2dc38ca94194b1b09c9f93a9c36f8306ce443a9027bc20d94ac609d3d7627d8fb8865cd593)))
(pk 7 23 0xc3f6e72564f258f19e5a5cfde511460e629769213d99018bc41e5c2b3db48d14bcc5a398b74a0c96ca67c975d8bb6b085126e297833f00512dae79393e75a246e5f213ccd60349cbbc49b5f67b399e6971fbdcd6372897ccd87)))))))
(br 136
(br 190
(pk 8 29 0xae7a8f5799880dde2e95a3de88c759dda28eeafe3cd3be147968934ad671e6e39ded127f0a252689a76677a896c257625b0944eceef32f976b2a2dbcfa5dbaa87f5a16c498cbcc5b0cedb2ede5a28b108b6392565dbdca2ef2561d41c820a34bcebdb41f8ade42b2419cf4e5f43e13ad7f5ca5f2b4c8adb7f30b2612bf2b31e0124f0e8fc726a0d6447d1fb5ccc7a1fc3a672109c5bb2857f9df07ce44d9678675564bbb2cc72259318a122f0772b30fadfc7e6d8b13bd7f1af1c6f1759127701dc6fa1493e0c0967bd4138fc3ce4f0b5e5cae70d1968eb402d96147239145d076b4350fa4829b2378145abc270840a2d986bc8f335d65fa6722160e3509de38c67c0bd5449170151dcb6aa0ec2ee896c2729c05e616c685b41156bc8eda9f2d)
(pk 8 25 0x24e95c3cfb0e8ec722679f8e4e6722e4c526522d9927052d9bc2993fd24ef313e5beb3ac05543214df3b90ff6c60cbeb7f2b581ddfe64ad3bb647287d654487ef509cc455fd637599c966dfc44a0e6f35a9da53e09de65516bc8de95821b2bba8741f3a9cafc225e57f27127660923bc75f9564c328b568736164e83b68ed3e412a8c4abd63916809f8dee74953815f1691dbbad76141edaeb45c673284e56d28271df27bc58885677e12141da28f92d3e416b8c92b33a9deebc1834efa25e376de544420fd2adfcad47fca0bf27fac28ad75595a2e159bc4e02aa8448d87c6b89ce40d93904a4a2626a9bdb465ec83868124e49cfcb409d271a0f35827d2f3083f5987bc4476c492cde8b905a22d1cc08de891f95a4775954eb216327ad))
(br 151
(br 160
(pk 8 30 0x78ccc29325afa4ae14e64d5f0a4cf9a4fe2435638a4deb8b588ecf0162e19a91388fdd048db115bfbeaa30a4fce7a11a7bd8c44810fce7f6ca4e6c48c7fa95f3e1fb3a88bdc66f26f62239817b1db01c1283bb3215115dc78d4602ee868e6b954954de9e2245a4d2103ad2138371177f518a409ed8748ec46b1f8890243ce578fcce67aef651e47930b845d1784ed68d91d7ec4435955cf6223927b306c0b121e25319303c9f473d977ef4ab5cbb81134c4b40f5df110b659288af8c4279dceaa08cefc62552ffd8b06ca4aa62b95851957e675dcde1aa225ffb)
(pk 9 27 0x1f4a37292b808e7d60f1cb4afd174a1c40cf93ede7b0cbe25a620cbac9e8b529343e9752aa80f1a02d9293d92d8e0d2e5673d93fec332af59d8c446eb41bd7064cedb6a0d46b2a093e3233cbd294bad3bfac5a315545fd1ad324491c35f66711204eb930d979d509f1759584672f9bcaf3e4719e2d5e896922faefb3dff889157ff9c23998893bea9ef0a12bacaf19ff95e2e299376dad7389c1961594958ed3e552097cc75ea9eacc1ae66777f008de13be9aaeab319c271ad27b2abc87913a7c826749a1feb0cbad264a8422e45d4469bdce622c3d6294ba249ef8a2ceeee0d73cae7b2755949ed26f0c73d8dfad72177f18f86373986a9695fc13f40a427d731cd3c3fea8bd98a7ec673233cf92ad67dbfe1f22c9efb07a5c655471e388d211b92b2099fac1a5dfada2091dbec6e2a96b11fe67477d86beb0ddd3dbaf0b07))
(br 161
(br 116
(pk 7 20 0x12a392bc01af7cce6fa5b37873075f1c1f09de5b6b84e976d31c9fb2ff87283d8f0e404c89775277679fefa7618e5bc447349beb5c76ff07e72cc353e16fac6e9595e9524c0a772ac9cdaea80c961391df46eeb4fa4e9e09de634453ae37330262ef1dabd4a0f20e8e7bed008dde66f2c7fe23e15d777)
(br 101
(pk 9 28 0x66052fb08ec6a839ccf5d92892679a2e9a139e5e724fec3f4ace787c8e6133fe9776cd716c2757b45729b709e6c29f4ec194bfd731f3f88c3f7acb2ab2571c8151d20b5ac49445cf9709d920d276f2cbf634970d33aee7aabc60d2b49cdee7d8c7947232672123b9d634bff9e307ea3c2ed9db30e175a7fddc95a4e9e499e62aa77fa6384e3913837a895834fd5a3286d9e33fd3c6e7fe24af6f0dbd680abe7d1b7d64bb653e551e31aacdf693be611d8e5e934062f4fa1f6b5e5ed97509c67ae7388896d722ff45e9390895abf9e3e6aa390e57d467fbe80cec19767ecf8cfb106adb6339728ffa1f21f27a7d8a4de4d7197fb9e45d995f271f8ce9cfb2e622131d14f8c4b633b5d3ea773c9d48495a4e2dbbff5416f47dc5f25d2b56c6da7cfbfed1578c72d91e0e0ccb72a5f23baa62ba9f356c27256d727a4ff63339023e93aceb18ed3f2e23e149e49d3efaeb25c9897fac28d4cefb3cb690c3e41d3e3cbffe80d891e50496649721e71dbfadb6670927ce4fa271b)
(pk 9 30 0xcb9cdcf77f4f99ed97d80587e9c7202b339d3cda8405924ba389753e125e88a49093dcf30eb3c726417ed2bd9e6633cb80a8c7cc256536c3e19c29ad3953a4f6c9336a3a4c9f93bea777d5eea0c0acc6cfb6fe1061de6afa822d72116e4ddfcbe0449c6dea6ded867b49a0263aeca788e9301179aa09e0cc29ddbc49fd2789dd531108b70f8d6a1f45d83ed1ed86d7762209289ad4f7f8ce87c0ac44f31d9449effacabc6613a149c68cc127986d077b9449e470dfb0d55e13b4526ed9bc84069c21930679f3fdaf7539cd33496090124fecc50fbabb6c6159a7c20df636d8d4642831ecce69eea8ae3404f576c7ff3c3e4b35bb20da51cdf6a21461dddea53333c4b1b49d3e373f32bd7c2f673b70fa9f69910f817d467089bca7517d8d4e0d8955b6dee090ced307d1c7d0b8fd85398d5d56d7bb6d8de0f2ef218e1e1a9f18e32388718771c8abf67c7dcdb0706d2b38f507a5c37ac33ed9390fd18649e83bad3a85b9219c29b25979d3e9203519fe0455979322eeb41c7202fb7d51c41e9de643e2725)))
(br 134
(pk 7 27 0x12deef21f9ea64113327d3da4c2344a7a96cbfb5cf3593e0f472553ff4db7720ea7acf642798fa657f270b69f25808bcc1909e693c980b60a1bd6d2cead16b53b992faee799ec84061f7d82d94b3e03827ddad41ce68940679cb84eff)
(br 116
(pk 9 25 0x20f3ab2a4c826b1dffa5dd65a56876051f1b83c67a5256bf0972651b38827e6a0de46705690605d3b990ff48f2aa5bfd946db934ac676787150af530a3f31f293e873680ac585475e954eeb94e6c2cb882c4df85a73369215eaefeb8e0acce614b3b3549dc6fe97ea82b1770a25b6869342ee756157e9720d946147742906bcee942d79ea555f9904bb970ac330af2955799e4eef536cbac66dbf68879da170513f4695ff96c3ae967cf602ffaf805c5a4bb0a0bfe5b37a94c5d7f46f7d7984bc2bf1f9e6971394651c1e0fdbfa29020f310b4fc6e6ca5b0f0837e75fac30e5aeca2b89caf50a0639e0ba4523b553eff87b6d31caff59c4f0deb0f5fad5012c48155fce7077f9a41b7d8ceb1d9aaef2b80daea36d693392c274d0fa79a933bad41ab2375f83ddee78e42b2884f85b48fd53ed2b0b7730a04e1e9a1dcea7ccf4773459d2c8b4677935804bcd795ab94081ff5ae3453a27bf3453ec4674109580ce9ad8749a3b6b817b8e6f784fbd50221e3f790a397757895c09472a8b49d6201e88adda36fd671370b770f22567967af49954f52903c769d26b0a7e57a0a77794b727)
(pk 9 25 0x3b3141d38ef8904f6970d20e051f4395a37398a7da7fe24ce7affb0c82ba92b069c8b708c8994d17927985c1aa9b4bae930c1d8864f181ada620d3267af39f6c1a04ff8ee5b02d32aade16a9d2e677c4825686bfd7c012d89a8effe626b3797c777e35bcc7aafc5a49d54c45fc7683fd2bc2fd68972d9ada25d60ef2983625f4fbad1a17968aafae716cf9a4a5cf18ecaf0ec6b38275f31196439f0721f42ad2a93eee2faeed6ac6de02b5a423b17a7c3396c845ed68cd070fd10c6ee422f68a7f11278c82ffa2718588077af21f5f2eede193799ae70c19962bf58f53a4d0fa5c3959cbebbaa8bb95ecefa4b1a9325556597914298d7b0aedb450f9f12d7d3e63b3649ede970eeee672facbee578d157bbd88ece696478ece03a9ca3bafe1e31bf2dbe8c57fad24dbcbe8207e3152932dd7834cf2e5f4ac0f06835bd26a71fa4a1de5624be56a3bcf92b5dcaa67a5eb)))))))))
(br 102
(br 186
(br 124
(br 106
(br 119
(pk 8 26 0x2124fdd295272757b894fc2567e449cd129dd83a941d348849764fb7982240f92a1fc13dc1158c25c143fdb3659a15ad6dbfafc4eb4e87cdf1719aed895ccd6b6bad3ceb139d693c3bea0ff687ee3dea0b063c07c722ed8847f8266adfee216e093a9df19f99fcdf5045f64b1fb64160c7fb8faa1e0c2f495ac0bc3e7bb0418fa322ee619b71b18bf0e1fa4e43f5a78ac8705fb8b64164aa30b2eb1bf8dd05a109c7e2fb99f4ec3b4f16c770cdc16c9be9f47703aeeb4ae542908892519bd62d13c85ba1689c6db890bbaf1c9e1113c5b09dcdc1a9)
(pk 8 32 0x438b619aa7dee28b91c58da4d30e79fb8f3a3129f23172e285e45fd688e7e5193aa1e8511defdb608793cfdd46a15ad21608fc0ebb6d9e3cfb0f9ee52fab5dd69e24f1dc0ea7dad758eddb0acaec121fea2f4a12908fd0f82dc79e512ee83b7ef7131df5242b0857067e63905fba7f8fed8f1ae5fefa88e84965c5bc2d9cc5c5e365445a39231e9f798f776e2e9d4ed948304d3884dca7731f99f94f4442d80f8fc6e448bc1d1ef4eeb39d8c16dc5445b26f4fb0ad2253cdc19cc72a50743ec1774374fda2796360a97582c113dd1dd44f72e2a60e73238530743eff5cb65f5da4b368b70e1e71dde4c2b6f74a14529eda8b2e0ddd41f4fd8f2214491d8227))
(br 119
(pk 7 31 0x30a3f362489577fcc4fb8218fb9f8c59c6ebe6e4625b1eec7ac6e9689f2709c9376ec616ee3272b5b32761ae4ceeefc9ea3913e8cd63462516986dd4f92c66b0e1ce62e3273f7066a8c512e79f3650fd65c13489c517bc1c843b41cbe8fae45ad2625bac316ffc4f227ad490716cce227ad86731aabda51dc270f27c06d28ee4fa5)
(pk 9 33 0xc43751dde6618e3e774f92b285c30c852eb74397f33397ffc7fa7d74c61c31877d8efac360f1bb07378f30a46e0e42890dd7d5c8dcbe67f9378941e5e0934f315cbe54bccfacd1c42b17bbc724b75bec5c548fd095c89138dd5962e22fb694428ec11173ea04513822f059b285c78b4f77797a0517bef585b799eedd1baeb2514b79d62d87ed238c5e4f7a509e9cb8893875c58a2efa9cc93671c8873cf7c8ecbe1ce08fddb01162fa99a5f7971e0b239ba0f9388945d760b24c7dc46ae3d5ef96193a463d4b55c7b5ad73385c44f6cde0f118f4ef5bea76c227dca704f74225d75f51b43b889b7f3e948830fab421676c60fd12161d8b69e312f06dfe62eb574bd231e6f35dc8b4527dd91380f8063b25928c4368e13feae48f4a7d292787e85f593a1c7b9adf52fc9c9389d861d84ffe27d28b413f5aec42fa93dd66776d6323976dde7)))
(br 172
(br 119
(pk 8 23 0x1d65b6b1eda1aa306af67c0a1393e1e375222b748270899c459f05c348b89dc7a10fd3e0ba25fe538d6a17d91dfde294a1e7c8d3bd8e375ecfb21523768c89798e6af3d57e3571edd99d1d1fc1cef62450ffbc57ff4eebf355cf689127f86d78f1e9c4e353d94f4a620baadbe6bb3e51a79ba41d0fd65b2bc969d7597a4f4517e95f5a4f68ee0509dbc6f0592fc02315b20f3f5f379a5ea071d63b8b6f8cd2f988a174ee139bd897e5f37d78d40b2f63e69e3f99f31beeaa72fb546fe41d1327)
(br 113
(pk 8 31 0x51897a5460571e1173ca3251c8ad872d97a3acb68b97b3e5f3599cd284bf2f20e43ac6a4be6b71e0975f0641c53465ea7dc797cd6677cc9f799a44cbfd6809e93c8b76b95bd07a9c5b45bf4ee5f71e624756164e2e3b5c79a4b6eb43eed9f867eb1b3e446226de778bf1302ced4596090927e0c49c2ca91692b037de5b51e90b71717a7cd6ebfa117427c8448bfd4dd38338fd77f2692c8e0dbc891eb3bcb625349c89c2d89f03fa42727fadf623b355f4a1aa170b695a1f3c9bd4b2e76c83b3a95f4e6529728fe21296caf42579f9f15e8f2f30b6f8c520e43d67589c5e09c4b2720ff68904d2709cbe2d04449c5be0d493d0fa94de677b)
(pk 8 33 0x8a5b4b25f615f54f8dc4a42afa7779ce5eee80b52a4eb53ca2e4258cc422afa7dad691d448d445e29ee26eb320e7cda5e5139d5dbb3dfba6d356b43c45b1d18ddaeb634739ce73fff00a5b5c75abe4d6ff25a2e73c9fec51124ed56ee9ce449f9cdd5fa292b7f848f743eeb5af38b64b1ca8d3e3f4f0bf8a622f2699a7cd5eff1f944fbde57019adf69f1a91229a3a77749ef7256f31bb43e8ba4effa76b5c7bd92724ed2172567c89c8b4aeb00bee9dcc709bac96f92dbe9bb42213f51a7e1ce7026293cf6089a23276ed17355cea303ac12109eba7d4fa8df6d2139ee5975a1d6aff6b5bcdb0710fbacbdae8c67c5b13edfe53390b9e5c2d9a7ed071b)))
(br 100
(br 228
(pk 8 25 0x7c82ff4911a0f3112ad514fcd4e1bb2fee4ac16c683c3cbd60e0b27a28246a8734f6303a87da3f1aa8d4e7aad5bab9491256d137c1e7b27914fcc5e0aae9bbd6856c517a8dccf7c31f97cc7923ca75c5c6be41e2d84df74a1ba85f5ad52977ce7b84f043746a0e9261582a3a705df48a9658917922d69f58f598506d38227237d3cfb3727c3ca327c696ca75f448bb10917ad12351b)
(pk 9 32 0x1460e8b8d57ed975c93c8949e288a24685b0b94470492959db75bc894e1be5e891bb5462469e56a8e1fe94eb49c30c434b65a16dec608bdad0ada469ec5aeb0230745d86bb0997e0d29576fff1f9c35512c3f285e450d09fd2562706a842df9546253d9e54b0e2141e5c17a25ee3b1690e5b6182760b0c5aeb5d8cf4abf797ec83889518edf2873da3ff52ef71bbec95b48b48a5b52b0c26f3115240a3fb7cf22470ce5f0e97738d730dbe45fe963394bc85716752246ae51beeb568ad30c6ae57ccee3d84dee0b58f03a4f706c3a8ac4f951f7f9feed99c2e4adba1fcc1379dabca29069f5110b4762d96fea72fbed2e2d52da826f34ac1f984ed52b83b04224ce974acd91a87538ddaa16cbcfa9f60df8f53cbb4d57fbbc890292b4b8d5ee92dd0ed828716dce7e39d123947435a4f649139b44cf33747918a877da5f12312891fb65db706225e44f33126eb95a2971a5dbc499dbaa22139be4ac5aa5112a509d77630b6fada365d))
(br 110
(pk 0 0 0x0)
(br 92
(br 90
(pk 6 14 0xbc39a361d3ac227b61a4bedb47c6d6a25fe4884e2da4e12bfa92d46a51c649f4118ee3704c506abbe7176261b)
(br 48
(pk 8 24 0x138b63597963d24ff5895a5b0e8de9124ef64afdc0fa91c4bd16b4a9427077278a17f5ad4257d67b51bcd61b74d29f374d696376de91923ec9e3b93e7235dbfec3f49d1c08bdcba9ac7c6f1c7ea509c5e1fc9ca324931dc8e7b6d0dc5dfe16c2df58a5bddfdae377dc4aebc0f3524ef617a489ceba535d224fec9278ee49d4bf60d790f1dac38938b7242ddd4897d9866b51a4edd4770dbfde637)
(pk 8 27 0x35b9c8bf4c47e35d28ddae793eaed1dc044f9f38fc4c4b248d16fac3fb883ffaeb37483e296ebe39754485ee74706a15a25868ee136f06bd9f5da378d8df7587689249beafe8f8fb255a8ee0d5f18ddba58c15ad1bb2c925bc1ba959bc0b751baf6069adcf75876b46e8eeaee2227c35b0d2b6e9123722a3fd64724fd2edce6fbaa94560d137f9225196d3a372ed141ed6989f37ba2e489ec89baa4baddb477c493e3f16c265d82b6f22fce5e16c6fca24f58b6d3f60692bf525fe4b25717138df2c738e02c8d3dcb2827f2236c64486adf0f98d139ccf614e17ed241ae88d7526959851c96da49124adaf3e4984e44a4d7b78fadf172c71dc7f270f2f9a1c6b2f42f31a32243dfd638b5fe61cfa3ba9427288c9e4917da09a1f49852562d09c1ed716dfea5227ec36f3)))
(br 94
(pk 0 0 0x0)
(br 166
(pk 2 1 0x10c9)
(br 212
(pk 6 21 0x6a25aa7b58feb123ed3c1c762fcf9f5e62d8b18bd122dc904f0e3fe7d892f86d0f15a45942b4f86d1256a56671bcb49f2ee95f613)
(br 228
(pk 6 24 0xb8815dc46b49715f49b7bb67b18c771bb0c26293482c9d3ed20d1dd653f32c60e889936f2bf9fcf613c29147feb112f30ded59dc1358cb649c2b5292d17fb0bcb42fbf0685cb88d92b)
(br 44
(pk 7 24 0x122d537d7d22244bc6a13b9c2b6f12bfb4ee608da24be31232c8918f9d61704fd3e146e897d7d93e1702a1d1f0da3bff8b661d4c799d8635aa705daa79bc716dc789514fe73898672f4547c172565a3cadfa5)
(br 36
(pk 8 26 0x189245f138be13a57711ae7c5a8727e9586136f1d86fe73de4978c76455f3f3107c5f4ac2667939e62d9ec9f1784c95b7c722ca3f8b54ad510dfa0e225fccf307d56363abaaf4f98a917dadbe4e1fd78cdd8896d6f2f1a945adf76cfa2631cb62fa56670b786e3c689f73a0ec12fbadbc95bb6c3293397c6873cc5b58c6dd6d7608d527579635c44e2d6f16c39c4e7d938b4bc6de9645bafe0bfea4e79dfae550a09c94138980985e271a9373b0c9ab95aadf04f1413a4e134525c3b48f56704e958be6b47775a1e9483fdce385da8c3635ce4237f1c3eab1bdcd6ae922d76f37dc7c9c7c61324a2b8fb28df7e6670beaeb7b16192b0d713bad5fd4ac36aa4ec0ee5f192b454b2670bc5aa56fce38265b04ffe51b69c87683f8e497ba7)
(br 28
(pk 7 21 0x8a939beeb09d656f21108df2fe741d0e1333bfc72f1cf6519653d64e2944dc4f25c51da45a43d290749ec67b6f3ac5a1392a85618365b0b6266efc71a0f5b88b43889dbcf65f3f31dad5e3c920e1397dad16bac36ff3caeb15fd85f15a7d8752b)
(pk 9 36 0x27e948992068adbb1b20ee4ae0e227dc47e79e56a794f183515ced682503b8f22838257e490b3e33fdd64492b73d8c5946a44ebc4dc5bde38b8b78d5821789dfe0d95a95bb6672e25ac352907c76225e65f883e5b04e17c697bc72563b3cc224be48b45b52a29fcfa262e258e95bce72d9e616c4e1c8381585fb08f97d7e2517e7de4291237f3e65d9e5ce6fabce6d705da1dcf3592b52af63895af8d30eb1b8b784c5b78e9c733c9c086e27f2e2489126f8fefbb1b799c2fe716cbe311dcbc8ee2f73c72fbbf2e2be2d99e4eb287ac9f8f20eefcd86b5034bd147f438d803f6520771f185e3c141ddb3cd27b199c6396cb539cbc6ca5877dce3827134c7824e44cb3633e662663fe9be3557dc4265f3fd2b0144ec28b48a52449ab874b1eed6ae3cff3c693595bc0e38e441c08c9d6ac171e3fb9dbb594459b8b6bdc5a37e94348db8c9c6addacae3ec693038ede3910850959ea9f60b8f01f2e2356add84d651274fb04f2a531b889fb897689758b495abfabd5d37ec6936f038e39290637df99070bc4e9f256393ccce93ce3841f2d97e3c69f09aca7e6f722d8cdf7f8e531e597c73d87b97ee2ff31594f9b78ed6a58d2b1699c2716c0e39ecfcde3c9a7)))))))))))))
(br 198
(br 124
(pk 8 28 0x1ba291b31556b8dd2f6f4ad1215bc1e397f92b7b83b313cf59721ede95a6246c72ff2d89d25c94ff2d90ea57ea76e8b5db10bcae5826717954360f31c29d6738a6e46d2a920f2566f27bfc73171b4622f695531d0e43d66098fb8364a5cb98edbd2b4de0f7f8e71103d8711fc48f7fde69fec74ee3ca4e185ea14c71294ae23d3243dfbb629da2e61e5c6ea76eb5c1e62f31ba5c83c5a6f0d988e61c06ed91c96c1138706625893d55248e87eb1c90eb40db6c1c762d7db9d824eaa3526ea4853d6ae2f439082d86aa568a5d7850792b7b9e6be249a588cb05874e68bb6be2ef9f23bec16e70784f2722e45d83ee60a7d298255311bbbaeb277a14059c28b4c2e097cc4f583c5ff7e739e9439473ae0e7bcf9ad8b895cbb5d86a77f9babb)
(br 172
(pk 9 28 0x18556e16ea4741cf26a97c7e4885e2707bdcaa61571b52ea5fc120e49d2c121c2237468fd3fac9f58d823f16cd57b25ffc6b4fcb53112ff5a56c413facb65f1b113d8697c3dcfc5e9483bfcc0feb9d0576e9edeeb941eb549bf06af84e971917e5d548b4f65f6ebdc5b6b52eaeb052b2fe3b8391b4e5f92b09c653131deaa51fbcc09f4b5dde5afca746ec1d3bbfc9eceaaeb04c54a2ddc749c15c5e164f992b2f867491c318cf5947c9f07292859feb3bc94275c72149c6c3284f9f55519ad77b12564e13b7907095c1fac4b41ec65709d93a7f0a4ad88b9c83844e7423649ddb0445e471384b2d8e7073ad09271381d0b0b66fff20e291a7216e949c76e8526b1ac10a95bcc731cbfcceeb0c8db9fdcff5c4df6a2e36aff0d3f125ad3ba4e791f86d3d1209d2b5d55d2a84ff2c1244ad52b694a872aa0e1e1952dc724286531e04e95a786edff39eaff3105f750d41d827924293cbaf3a71cceb8f3b9d6093d9897ad2139078752b79636753ccc403bcb8d506d8cc4aa13a95175f97ef37bb9e9c6f2e8d6aeaa2363439214f67a98c9c4fb52d5753f13)
(br 68
(pk 8 25 0xc618c83a7f121a27d2f5b3a98593b5c4b139e7ad16c6f9d6c2ad4bbbf4ee6456fe5f0c6ad67509d6549c164232dd06327eb5dbc15381e33d5f078fcddc2b5a2d6b8b663a94271f8dc31a0e3b4f8ca42326f2ff58df4ee703dee890de938ed7576c6aee8570624a7a9ed4c44be5f1b83622ca730490ac63f73c631aede08275ab65eeeb4e3883e3f16d75706ed8da56257fe670449893f4ace7a0b7f8ed0776b8b56ab94f309c538d6ebb65d)
(br 84
(pk 8 30 0x5f33ae145a3f538dcad6babac116de3a1e55ba3472798dc2d9691d3aa33ad765505a27938367c9ff717d3ec45d913852f0b6c28780dbf09c4249c6e1437f705c7f6ee24178d649e7d2ce153a871dbacc4aabf5f6f04af72f614bc60b8fc9a9d2b988b65537977fe0ccf9baf1d2eff7d978d3ba9daeeb1fde44f8b63789cdd4ac4ade697174736a1d8276ea4e7f866a56e795db2839e5829377aca965bc0aebc28b57e55131855d912e71b05e370c2d82d79b0cc2b7a41e8c83f5835225ddd48e0dda312f31335e2e4fffb7444b122fce4389cb509dbd821acbe4e9e0ec5fd67b0d61485ae211390709d2b01876eb9f0bf859386b2f79eb4214486d6a6242e2262e9518af9075dafc355eee0f0b2717607169276eb0d9c2568ba4ede79b0dc1982ce256264f3acb679a5)
(pk 9 28 0x12b62217bb44d3ea312b4feb462aa24e273b8d6fb9d5f81993a96b582f1db589239e5f687738d8272552beb39ed54e49e4895ebbfc197acb64fa7716b740d82627d69adb8e6f61bfc3782698f93bfcf25e4ad6ad7313852edfef75abb679498dcd57398c7996b5d176e8e71ba34c61398a3b96cbf2fc93a56b2e149f2f6909d1dc1112b2d311f9bdad920fce4e358209efdad7b86cbf922dd110ad920bb74d60f0d98bcc7e794ea3b86e942a95955d318b47e8ee2fc28ddce1360976d6dd43f43b04c2c97faa8958dd41c6834b558ceeb9d2b0231735b77e4ed9f83ca146c27379762a9e707ac3cdba83a773c9d75d05c18dbb61a773220755fcf2dd09d6b429766179ceb3f07895ff90e367caab12c137f8e9e21fac1abb09d28d6e14df1b955eed745cd76e9074773895f586fe5b0377a47fb0276b4bc374ee5f12b79922ff3c954ddc283b2f0792c6ffd62565b2c78937a4acfed535ac1965cf1ad1bd3e920fc297837ec6441f5d53bb127cb764e6b4baf5a4e173127e1b449857ba7731d4ec3358ddfe2d3116d895ab5cba67)))))
(br 192
(br 166
(br 188
(pk 6 18 0x195f6dfd25ad519cde66b1fd0f80da4b284c6917e710cbd3992a8c6e4fc39f67716a79896f93ef616ce427)
(pk 9 29 0x8e87df6d2f1d3b81d18c86438fb1db4974c190e6a9de76c28734efb71e794ba18dffd46f3124b285634ff60cf538e6a9b286a14fcc0e8c6ba94687e1d2f07349f60e9d0d27a370aefef71ba11ac7283a8d3ad68dc87e7e2e0684ffd5c219077f8df29f990ed521fa773a857a87a0bf59ad18dbe3cd428c643e0edf81bde31f49fe2b3ec5c6ec2bac4e538a377e15a41737c95be45dfdf6d68d094f36945d3b24f1d5c42270172eb540e9fe6350a7e6f60ed0db460c7b852564745c9241f2ec527356523b6822a37d2ecd6f6cf23d691a10fffc7249770f8a31a08beda5e3bd886d689c2df3a7801974f1dde3702a563060ee154287b1712bfb5a9920cc622e77977074adce2db03bbfcd1f78e87d3c2d8ed0fb7c1761f18dea13e83e15e3a7bfd896a843f6fe7927bca039762ee0ea0c0b8545cba9bab63185bff2f9bf3b8342e7ddf89e9f2133a5d4e8ee86c2a782257256fa5f73d176d59427a182484df2f8ec87dbf56943e8ee639e56a27fd85b0bae7d19befa0898e79697b13e9e6b73c85f45d43fbb36f6c264f8e4f74e36fd615444c1856074aeddbb66f826632f9e49e2ba56fb1a1e46becfcc872e4fa9cdde6739851a27f9))
(pk 8 26 0x1d6338ce1bd68b8bad7499e9893d754f95df44c4ae496c9f75978365c136f8265a1caa9bc02dc5d0c95a0e47eb6ba5d0f9080d9ca51a3f9bec446c0d16aea6f21d2aec7593d254ab5550d3d8baae51a435ab12bb0b60e4bb10990eb427f5a6b7ae942b625e38ba2f41c84c57c43e18c4cb662277899be6a86cbafb21934ded697cbbff08e43e345efad75a989eb04d2b12b87d6803d6af9cf3aa74bb48b692273fc5b41d46d2797b90c5e92f3))
(br 182
(pk 8 29 0xeb6b179be15bfc7f0cfd074840ad2b3eb15aa24f2c487a26199f041feee29f27a48fe03f584c3f9e9d7f5f2239215ae91b554488d84cd42a978b47f258564ad7297679624be63ce8ee7b4b9cf1a3efaca546fa9dd2da15a2e2f58f3069573a1d3e3f9beb9489550c7f2235430b883b15cec490ad460f3948f755926b22f5907fb3144868c65d1dcf78523b886a22be4f85675c93ae3b8fe6b0d2ecc1d2877d9ee284ad7daa2f9e92f6b4a2eca426973deb826b8bbc098d129790d72ad433152e2192fb439712edcf12b132f4637cf58dc5d85f627acf67597dcc5bf45f8a5e8e66312e3b8946e3afebe42f5da5621135288526d45d948bfec560e22f0d9cf5da1d2271d74ad2449ed1dc9a374e88952b5099890b9c27b9)
(pk 8 32 0x7d2ee4e17e4f5d268c7d721b44a58915588ddff7eb522e1349cf98693db47f5d46e55b94394976b521bbc85ff7e633e2af5852dcdf90bade3b12b51b27cede517e9fb91ca955a9ec72fb1e90d2e1a3b452edae4adf60e0d979be3de9c069dcc7359cd071d8dc322679b8895c3b351ac3635e73edaae45fef20ff609c5cc2eb86826632e8914ee7bf056fa6b2b86a567feba5c4ae1c15a6b12920bf72638dd85625ae62ff5adf85d97be52b9d7595a6f89c6b97856f73cad4769f2d)))))
(br 96
(br 186
(br 165
(br 153
(pk 8 21 0x7e9d01c84164acde4f1aa1c0fdc1026a510795cc4439aabd48e62c4ac6bfe1fc90fd249efa891a548e7eca727eb9a49203f75a1f35202df21d170734280ecc879d01285f921fec928725698a7d4d6fdf6d695a5776d4e339213fec51682d92df22df5f33ea24c3ff1ad2b0d45d976e87d4f1ba5ecc4ffb02dbc27fd8b23d2f264b8d497874993c7d66958f983ac11fa28985d7d1b)
(br 167
(pk 7 19 0x10e8b617fd4e921fa127527fd2bbac7d45d993c16eb4494e4ad7e87c9f14fa87e730cfa9595d42b0abfcb9850d40909ded2fa0645a7331321f0adfec3fac292b07be708ba3ed8e6a29795e2bf17b7c05fe93c8f17c984ba56a43f921325d856b8bdbe8b9cc66c77738c7aceb44a9c923f399a61e2a597ec205f5ae27d2f43efb24e49253cc3fea6451b)
(pk 9 28 0x523120b45c24b8733238e6e28429c2bb22b7586f1c210b2e985ad2fb0d75175266e89986ca7b2fcf23561809482e537d91c04a1e787c2114a2b0e4e178e48539de5f603a2648baa9e35a0d6fca684920ea2ef1c90a48a79e5d53d5651746dd74531ec7b53dcac15e2131e32ec6a454b7da4cc1e7298ac671747ae47d35df5853edca980cfb7ecc8f0059a7a1f19c903a4595fb04be0f49c521f7d9f408598202204befadf00a9f3849ebb7d5a14ebc8e017d27a9de589ad75b5c8e663343fd39de55ede5e49112dd21fe77da560ac025e350df47c929b48e0d24bd4e6217e24430e01e729be5a40c0bae6e24ac2894fd10c3b9c4a7d4721c4c958a4cdd64768a9ae709f42bf3401e787c47ae442cc8ee72e45e4769521ed1e265c885982436d48ce1c8bf3b494df2060afcdaea94fc8a3556500fa3dfe4ac47e25f6875c79dd51b3aca7613f9e2514f6bab832562e805ad35354cd732e2567b128e4118b)))
(br 161
(br 93
(pk 7 23 0x6c845ba097d5c9e69f8a3921518098a03ecc2f931fe4acc56576e9dbb73d460b87c01fdafb244a1a8fe2c0b45a922a38dd5322e5c43fb2b9e72499a2becf29e07e1599d8de28a66d91d8d50745f58dd21f971b)
(pk 9 27 0x165e17a28122dc85b0d6abf0815cbd407cdd27cb9665f7bbec09d69cc0629e404b31745e0f6c9e56feb9402727e1fbed65174fcd7217db36b0bfef8a5d5d1a8150fbbcf302253cadfdee0f49b6c59148bf6dee7329ce6669f3912b9e8b4994bfe489202c17540b528b8fc8b5680a77db3cd3e959fe024ad0fae54c974746ad6b7908dd470fc8add7f9351743ed957824f2520e4fc1203e6b5bd750e54972dd029091d98d4013f8b29ca42c2529058d7ec92020e84739530088416123f19c54594cbb3401f2d90f94ab56feda471d8bf9c049a87cceb2bdc95a744a2d9be5d26b95753ccd56090b68ba47450dbcfdb336e29f1b1164866a99fcc4d4ad9807b64702bfc16eaa2c920e8dde711de42d8da781687c87db28a669fb5a1b23a9d2e579de1b2ef9d2e8afaa33585b024714cf93f24739def4faf37de11087e521b21fdef38e48e029f531fe5d6ab9e4973b8f0e4091e2ceb30a7fd3a124cf922376b9e6de7391c0b8b7da79f49fc27d537d97b1))
(br 159
(pk 9 23 0x4ac3b6b52efb57b0a339f6cd0d96f09f45b2e8ce4ac973d9da592786cbef1dadc300e8fd9df62c7c4ed16610d8290fa49584e8506dd675bec3e2d45dd43b22b096d34de02936e4eb7d5122eb2a324dd49e136db947c3f794e973851d8dc8a130a213ba8127fd3eeb89a5b25cfa8fc5a493c1f862eacdd686de60ec5d0fe2c3f1323fe8b661b3814366fc483619e1c100c3ebb21cd205f2b95154e539ec9e87da61a3b5aeb0fd711eee472da5ceb45d1462c9ecc16b0e855c9455e05974c387c0b2fc5c90b62d78e7d75b797c4db90184d0b4acce33b7c02d20f75be4ff18f25ca28a1f898943fd9697c83d8516c971fbc9169ef7c637cf25f098dff45d5388f9723f8504efc0b4acc2517c9f8df677585fca3726fe004b654d6352bbddf228fd39bac8b1dbe49a921e7570ad25cbd83fc32ddd45392e0b8a92a2deb05f25ca68b61b81f88f6920fe4ed25e9c338aa249d92485817164f1e607b61b9f)
(br 204
(pk 4 9 0x5afb9cf2474b9071b18cf99a3cb3)
(br 116
(pk 8 20 0xb390a66d746a798712bee9d6c39243b312bda31d429ece602a4a39d41dc51b150a48ae51d8155e3cc4acd1efeae49b7e19b864c014ed81f7ca563f7c6ba1fd0a4d28db58835023f71ea3254eb132e11debd8949340b6f9ccccfcdfeedb0d3ceb00b0c1d3df19e6db67b669342dbcc5d5cb5d2b2ba766180ee01568dfc1ede44d41dd616c31ddf9fcd2ee0cd55c685126da4d61538e5b50abf05a63ca167c66ffb742bbcd44045ed86e79861baffc376d5e3f290d64bd8f63f620226a93970c6850b0964d73b5d8e25019e66204b63cd4405bb666b296fadea2856f99d1dc724f3349592e0f502f34282c9e4ac79ed84af0d8898f50b1dcb67fe08a52fd65f2d)
(br 167
(br 75
(pk 7 25 0x171438e2e3c5fb7c2c37e29f8d55e79137fc3f527fa9b0d75117a7621b604843329dca4bda4c43bdbfdaa0fe1ca3668f3fc1e7b0102e290c3e1c88083a3dd2653027b2e6b6a313628d65cc37d8fd7123c6c079b0fe6fd82479fe95a945dee8a3c9c90b34f)
(br 66
(pk 7 23 0x9238c9a76eed39c51343d753760f7761f61948f1988fc6a7936bee5c5ca91f82e1353812986c9e3104c09254be86c6eed1846c6bd64fe725df11f9258d18da725c8fe2a5ca5ce29813549e2ba0a6ab055e95b3)
(pk 9 26 0x29ce42811b6b7f6245d975742785ce9d24cdd73df60f4e3b9c2e3c66160b9d2b39dffb2399f94ef2bf308d90e19f6afc95ae42657526b98a63badcf927939ea4478c35f7287c0a454f817fd274e53cb803e3f4b0181627ce36f58d92642fb73a8530a981621fea5c8553bec532eebf1c688ec72161f626f9ef8cfb1b21f7b375f461be86d82571fc3e04970d828057214ba21f72144c973476b9ee5428b9af43f26ea23cc2dd1f92b5fa74f2bab33ec5c9a9b69d2f4295d262853770bfd26a741dde3c935450a7f3a1fc3e1bb729541c0a9f689be923f5c51f1da755d43f7e36b307bfd3af1c7e9f531734294d2666267bf390f84b694fbfcf38526df21f5302ecd7e671fe18dd4b8fcba43e369a1f8f6df5c98bad3e4f8794e72318a18f42858639fe889a9faf1a27e4ef4e5fc0326a499ae4c761bf21dce360dfd1be931354c36039d18926cdce260d9be0a5e31618d7618dfc0ebe2eb6ebecc463becc6fc635f845330e4c0eafc0afb2b41ed1059897c63752231af1ba27750f2c79c4fb37dbeabad17392bb90f387fe8a1c85e71b4f)))
(br 119
(pk 7 22 0x6166b0d2b03bf2b891e87dce3f997127b348f8a452eb1dc85ceeb0b135b4cdcfdb19a78c8ae730efc42f22eb16fc43997e2f4d8a35355ce42e7922616e5260b7a90721050f5c3ff3ec95a89f217aea039f0299a5141c854dba0587816c405b1335853f)
(pk 9 38 0x13c6786425143a5ccd5ca7d1dc001f87c2625ae9ee8f47c1d50a05498d4ce31cb5ad05d1f4e95a03bbd0fa3cfbf1256ba9e667619aa36c4b5d3e625e445da9cb8128802cdb95c45e0b4a26a36d26bf0dced176baea23cd783c3e23cbc8bf598697335e6179ee8f5f9ea5d5c4eeae48f8a0d60e7ba7fb22d190e87d1c5ca7c96c2b4b64f341deaeebfd26791a83cf6e9ded0e43f863da982c8a367dcb80e43b4de9733e8735a4dee7b511010091e3b7726b0149c536c847b532fdaac31ea17f79594c37b23c84dd81ddb2f17e9702bdae2a22839718acd146da2f2143b9e7cca526f5013555a0cd799eee526c34ac83ae266bdd264c7b123b4f91e6ba9ffb3228878a12b7f30ad45bf51dd48b728e44aef6d8637f3cb3798d409531ed09be19c53c82f690e0e9c78d8368f23baa9e28bb67aafc17a3c85d5025f8be1f0ed172565d22e1d54711f0fb602c3a7a8ebc3932cbae4882c9a872f2101147cb8d97f73cedd10a2e4793d72d2974fb1))))))))
(br 106
(pk 0 0 0x0)
(br 192
(br 166
(br 134
(pk 6 23 0xf70b5852ea8eb958e501d26256906a0cbf9cf6394392b73c41f08c6d6be8db0add545c5eed95c769e43be30f90ec2f330a87cba9f2121c844e3cc79cb81)
(br 117
(pk 6 21 0x2d97fb52bbab09f3dfdc7a123d262d4f2b913d51c701f1c5f62f11e04c285fd6ae6886ffd717187fc32a79f2851717b8f289d9d62d84fdb)
(br 110
(pk 6 21 0x7b92b79816b4db3e1a96c26ffb7f6df190fb31ea22af5946321027028f028cf1e9f3164af0a20eea9bef6ff51145c844acdf075773060be105b2fbff09836756b5f53ea6eb)
(br 103
(pk 6 23 0x13aa7aea2ebb6931959a2c73c670e4b775d71677ab90f3abf4fa7bfc85f1f921eee6716c1c8b87c2745d4e2f01)
(br 127
(pk 7 24 0x2f625592ed5b268dccf35b48b495a4c117da2d17256f57b85b8b17827fa42951ef5abf1ebea3e5f05d833f98bd7e107c2723c5ef5c3ad2337b82e959dc2e8bda295b8e1ce7768fd8f209d2b01a746e3299e8f9097d7e2f4ad784ad9cf87b4ef30f61f07aeb50a90a2f357028f301fb667)
(pk 9 32 0x4dcf19eccbe43ddc27309c887a43826bbb32eb45e6930b94bacc2ebf324dbfbd433c2f25730a0ac5b3c99e9f870b726639853b3bca4af929f5faef0745dd51487a4399ef247a2e9366090e7aaeeed1e4fe6935ddec83b3450ac89482e7901aee9d47d7e2575e3d6b4cdfb23ff13bfe87d6771914ad9d5a2635f9e5f5e63daeedbdb3e817c489c31aba790e663ce112b6791e0f4ab24c28be2e9bf8636140749a7c0eaeecf2773c6cc3dcea1ee8867a3c4ec18af4eecda53ed16d3c9c895bd41ebcd3b85c16f0a995ffc3d612faeed68e45cf4993b895d782e6f89ea6678cf31b5a6d7deb308c6c835c731d9d5ad872f898f18dad3ce8a4d995e79a22496d1e7776b4be933920e3747c4f18d9bacbed68efec66f51e6ae2789c5dba81bffd1830dfffd78a2ebf667a7f96c60cb4c3651839f3382ebda5676d5cfa273fc1d758c647d385df5be94c6fe752f39e04ce6523916105ffe48f18e4f23fddb79d38bdd70f94292b0cf1e82ae51757565615a772757d29018efe4f32faee7920e3d37f3db06196853d4bb8aa6fe7ab7d7f85277ae85beb3e67c61f9af0f5d79d4278b))))))
(br 171
(pk 7 22 0x8735a8e2d02bd683ebd77e76941d3ebba98db2b5a55e5dd0e9f57e16224f98c5b3052b14d9e6b4b599cebb92b39ad17b8222539977875783e48d64ae2d3c2eff70e796b5ce62704c25b0b63609d774704b2da5716619f625dc362da7c8e8b2570f85b0fc05c28b84cd6c53e424791d4a926631b389dc287c87d2b971e69c1316d889bda4272f)
(pk 9 36 0xec9f0acbe8bafe94389f20f5d541b5cdfc29cdcf5291dc49af45ca5cf2162497b539445e4534661517296ca8df52166fa24b0b3ab0ad2c5f7fe7cff07a9d3466a6e719d3f2e1be6ab373898c2ce8ea8d4443f21ebd4281edf26beb16fa3c828cf2e20f8c32ead19c4ca73a611ff859c84633e33ce8d49a5266fa94df48f024f9f5a54f2d9f4ff2d94cbebf570fa8950fb6b0a0f2b6952eff7c99e7df6e7292b94c853a63ad11c5a337b624aefb24d3e2b57a0e42a705604c4a6bb0de2e9bec292fb53a2e95466b0192ff50fa0ed2de95a0f3129095d2dfa75fef30475f4af3f852d85b625e278bd27989ec0629fd9ac6bd75fb4978ba33c23569c8b9e9af0f895c943827b33fd1e389ed0fad1a95d0f9ad9262d753b485eeb5a57e5e33fa84675ff2d9ad970cc5bc1618b3feb6f34aeef175892f8cab297bf5db37da2f95783c85c19ac72973143ea704c0a75a5f692bf17bcc4e34898a7256c40a313b00b071b824076d57583852c9be3319ffea77da5d25e6a322d347989c66f65a09d250feb51735a84d6a998529e2462c2bb0b6945db3ddc3d1b)))
(br 165
(pk 9 35 0x11ccdd64f29c49b33aaa54c0496478ac53fb1269d018b4f6ce48ded6972a56acc381353319892e88774afd7235b0acc4cae95656aca3b9ffde622d2755383c53d6a7467721137247f8853c1fb0854c905925ecb9eb0166b81498e2b7fe707bbcf6fb4b2494f48f6531cb09be8f04cdea56ff1c808f4f6fb2694e1c3d9e47e62eb130593c4a4b22527d50d9783f52108bf09be5e89ffe6b35af94ac5201932d30a3dd6cc5d5d83c726eb5de2c34a599b168ee2f759cf0e258e64bed4e45895c98b5a5d6cc935fce89af61b2d884e72911d0bec092687d924c851dcbb77b4858cce5f23fd9d3927d500e56158f50d61f0a11cf5d545cae3529bd8ae5a30bff25d68b6e8debb8ba1981b9970a43759a5d1625d28ee1b16cb5de4585ecee444d3897b9573bcdcc42993d700ce813ff257773483c05c1824bd47756c72a0c36037798a75f7ad1fedd92f3)
(br 183
(pk 9 31 0x364bcbd20e7fe9539557ed6b128bddd958c3b24ad0b5c0639e1f80dcf8792a7028269587fced6dc85eb91b92bfb36cfa8c7776dcf5810ac4b5a668e7f5a901d657389589afc5e396b8edfea67592b9327d0759516a37da4dadc28a7d973b39ce04bbb5a6775cb8f78b539d6f275cebec06c2867c59e485f671291379e1c68cae9263ab0ac48ba9d3afbc2c26857b2e7a9b7a973bc080b1d6167ede8ba31ed2a87ece9d5940850e548c2a9e78cf05c99e404a70123c5d0adf14e99e5e7c018b02e7efc871c8054b9eda4ea4292fb009754e4795c41f05895dc94ffc5398d7eeb4eedea3bbec9a02042978a4da0ad2b275eb4777dbfd3cb6613399d45edeb9e5b37bfc5d21615771b007eb5dc4f83aec3d494ba3b8dca65f2115a02b2bfc7b4e13518bdad73c072edf6f673977b947095c58a4b6f335d24766f36e146eeb0ed54bb01a8cd71db0aa3019769f335175249fb27b5a6b0d9ded76f585174a21b35836dace5d9828e03e773ceb27b6c59ce0431a2dad1165b032e2eeee89)
(br 153
(pk 9 30 0xa6e4d6f90125c5fb9113adba895e10d9ecbaa5c761b12b28cf95cf68390e949693e4ba89b851448193f7e5ca97483791237b958c79ada57e970db5ac4a8eba7409b095d46a74960dca74897d86ca5346621d26a27fc4d1e97806d68b4c2d6e976c76570fe7705cdf14df8dd3a1dbb94f9f1e916f62f19ff86fe21e8bd7fc928c5ca4bde858745dd50490b990aca47be2928eead8f19ac5acd2905c3dc2108b6854fb0a19ebf046853d19b9d79e1e6ea9f27d34f5168bc173927cca0f67dfe7fe15864c27a7fe49a89661e9ff242c499ad95a3af975485f113e7c06cc892b811f7deb95dc2b2f4060ba3e4fc92246e2ded85a5d70a9f5bf9be0b91e23c0d393e168dc26257b82e7781874e91252576c82d4404ebfcfb091df0a318bc168e59cee4ee6e4fb7cf9bf3fca2f94ac51b9da26be2375388f02a14a24ad755ccb9a42ff3e2d1bb9e0747ac29456525716dd13412b6951acae0eea2f6e895b1c17134caccae269f9f31dcb9a700292256ea1c1745dd47e1ed1ab38453b77fc7bd70bd665a53ce86ee951fc4365b)
(br 159
(pk 7 19 0x45e4dc82d0e975380a2e7c44e14cd27d9cb93e255610b01e958c6554ec389afb39010959cb60f9672da746e4acbb4d7b00b2dfc80a5d3a552ecbf0f09b5a0a76d46ebda2d0b6ce9a3b13408069df611ec203720ae73791f04011b6ce37a25750593c26c38900a7c5a6f1593e11d9f9c6cd377)
(br 127
(pk 0 0 0x0)
(br 99
(pk 8 31 0x66cc5bf95d4846d9cf92a7a145d3e712dd22d76107a151f6245d6eff9de1eb28c7ae83d6ecf86c27d3e8526becbb5383de3a2dfe1b4ac43907257fe9f663f30d38dd675749f25a92ef6d86682f541e807cdf663392dd1f86d1e16c9e63b12ea97c8f02bc7078dcd55f8c6925da99178223eee30b7495b055d76d755dcb43c9e899bc3214bdad1baa73c82dfe92fb4590a5d5d1f83cdec1b9)
(br 171
(pk 8 33 0x2e49f17a8a4cbb7397ab2826a9885babb89596c42ded73e7ea7ce570f73ad424acdd7d487f96cbddf64d39a4c1139f171bd1e1e96c8bddc7ca16b6080f3d038b598a2179ba29b787b42c3b04fb0b2240fda6deebaaad109ac5b23cb7c6ee8b5d560977ce3745b5dd82c24ac7b169e01ecd3d16b2f6cce1790fad01dcf23d072ecd6d29f5dcce41d446c498766844b5a87faa0e8eefb60baa4786ce7f6c926a27f8e039f616731379ca230eb7484ad335f1028b644aca3f28978cd920cc14adbcce73b6dc8891ebb65daef16a402be2d29e226e4ce49b742f0f4f808b3374cd45c4fc1625f6a67dc3a393e2fa705b1b0f5557797)
(pk 8 29 0x1bb0efb19e2796c893d47e27dc5896eb0baac1575e38fd0e224bd9a47b30bc8f4e16f9d2e256ff1fc58534791fb6616711f16d35f68b2ed3a449ac26c48932db355d17dd57e23eb4aeddc5d0bdbc4acaa2f6b5755dc765a62495a4c6529abad689d70927e38892f5dc39374f223f9e1c9fa5d3e33cdd2e86ea1d4badfffcc838b71f058845b7704c7f892774ac83b9e934f84d1f2569e33532b62d814bb23a1c5a5ffe5dd4e3d6ea8b10ec1c8f4ba59615f88fd6a1dbcf4338390ecd7548eedaba275ba8639f4b90afcdebbdc8674fb1316ff73a9c852e0b2f84c5ed69fea6fb2397623895934b9ff1b7ff659a5cda16890f0bbfb1b)))))))))))
(br 90
(br 112
(pk 0 0 0x0)
(br 192
(br 171
(pk 9 25 0x2a84e52925312b29d78daa6c2838bcabad1042bbb924f3bd3695524a5cffb311039bdbe4c113e51c27157ed889890f10ce22ee9415c3fad21f569ad928ee6250720b9e9f29b117777177924eafae791e3299aba3d37899771cfbb9891ea50fc58aa5e00e9e304493eaeb4264125693369e43edb4e25a9cfcd69845dc3ebf307772569f12d98f0ca672d86527ee55fbbc1d033c3ec1ddd8539a6d5e9f16e8885377578ca2db55f487df4959053e32bba568c66a91f4a25ed21f5f9ea2d91e9dc6305de43d16db54a9b7d8b0fc41f18eb5856ede3aca3290fddc87cc6eeabdb48f21f42735319cbc2945dddbc6b576bf14c591e9b21f7917a78d0cdf65de1306f1c0ebbada40ee411f192b1eecc9d49a4b3112b699ec2bbaaf02be720b9ea495a1984c61a3116c3e0bb2996d83e1f1ae7356ee0a7847656b12ef311c75a08b9ea516c275dd0774da793625a88f3b8f27abc7a964c18c6f226f112f1b)
(br 165
(pk 8 28 0xbfee1012166a630acc56614a6f661e7a1f1f587c68d681b1161fb18ed6bb0bd5da68a60ad76c27dc29856b9d3bd8931337fe00c5eccd6a74566e056bb3ed36345ec29d6210fe8be9c7f8f55efa35acf09ac9bc45765a613e97eb8fb37a4ad9856261d690cd68ee9d4acfa9d2d86ad27398e2d77a9c5ebb29f5cc2fd8f65b4b12cefebb1a8e2ef692505bff3c895c9b12478bc93af1f898339bff07b5a6287c112753e8d1292e48958b616a3b8b64b77be85ba4de2ed8e3c7fe328932d1bd79f75cfaf216efe2c3fcfc27361a87c6557b445e1b6b5f6f3095899894377)
(br 154
(pk 5 16 0x1fc9cd895898cafa6f219545e49af0d97d3a2569b66476b4bb)
(br 182
(pk 5 20 0xb67c631d9f4699d85776957541c857657179882bbbb6a4a74f3)
(pk 9 30 0xf29b256c29bcc43bff1aece3ff0b0aa318d39e4aed2d73999cf8cf4a2577e639e630e15343d4f7b27e3521bba0316fb53909e5e700eff887d075242e3e8cad495111a69072645df9ce1f8d3c643e8b20b8f6ede43d4f2a15db5f85c83f78f5a36a8cc291a7e14ffa18087e03ee3c9ca8d445268f9b2fc95a794194a4599d8cfb1242053ca5913efc9a653ca35487e6d4e678c64d9f9e6c295de3ff8cabf1336972c5883e9b2b48b55195a48b4ac264f79674b6116ce01a18153ef74ee5a4ad1f78e41538b2bb6a487c10ac0ee3dc59f88744431cfc35260bab443bacd96c3d42e4731d2a5733cc19e6f24da7afc87e94653798a77e91619b3a1f0ac86e70d624760f2b57e4fa54daec4d8baf2aeb7290c720f316151137bfc6557af8935d8f46ca0d856d616bbeccc8e7b3bf8d283ae99d1d529a4021aa5dd23b5ddefb73b09988f4abb18434f7d5491484cd7dfdb5f60b99eff1fa9504029a18a092b9d1840a41012fabafb53999161747a8cce8ea754a76311889a54966b01b495d46677da9c8e664f0d26fc4663560e92de9ea87cf6a7017d8699e3f7fbcc1a377707e139b0dabcbb2f)))))
(br 165
(br 106
(pk 8 24 0x38f1e7750ad0f86c5145ca4122d9099bcc72fb216b92cbb01f23bad0f8d1f6de4ac0ec9c7e8906da266478fcbc332f37eb40fd9a25d62d7d8942687c95e100c3921f5f1a463c533ad684d5c1b4f1851f891752fae52716d38e2d257f49e7971e6f8b1feb9422906dcb30992c5a0ace44f39bca0b2f690fc3f392565b0fc0eb124ac359fe14593cdf279210bfc7171f25875bb2eca24f0486cf24743)
(br 116
(pk 7 20 0xf607486f5d3fc20b69724bd21822093eb3056a24e38bf759384ad7f443f449279c9e017917e1f21f9300662de2d7781d354912f5ae3df1e4343e7d3f695cff8a48933113273ccf2093d8d)
(pk 9 31 0x2f8861f4b14aec7217e4f9ff3fc0c3f130445a43e6a4acff09a2ff46201a97d10fc9a798977ff89e268b8ac3f0bc0642d72fa58b46cc489e0da1b34d57faca1345df75d163525b0fc172724c5d96d9ac6ec5272f84c851c9343e375ca2e088b6938100f1e224d6a3cfd4a88897127a9a37e0888fdde178eb18bd65256074d11cfd6bb2561b595fed231d0c3e18ea6e46947d7412a9045d65b39ca54e4ac5d6babdfe2dae489216a8479f9d77245d7608a889ab4288f173ad5f92b29a88a93564e3ac5b7d453524490c3ef230ae4ff8f0bc4793bfdbc16de47cffd3c694e33509173f7988f43ef60efe7e734266bec3bfdca15950fbfccd7da4f4eed8d2588f08a4d17098e2ef3dc908f11e537cb8f5117906d0dfe03686fa89c482ed326511e0c5d9e32562eb09cd76c376e0dad358d8def5298adae5794cd6372f693fde6a7256938b65f1ce531b00d38a672f22bd0dff8548868e7f94e47790ddc844bc8d2e5adf28be0694d3ffb5a1bb89f526432ec8fd623c5c4a342b645e50a04866b674478d91d49854cf610d77c79f8362123c6a8c25e6a92ba22a4d686f12739316cf349c34434739a71eb1bcbb63cee4498dbcab9c3a5cc94f0b1a791ec253ff5c89b3)))
(br 161
(br 183
(pk 8 26 0xda7fa9431fb9e9f010fe487e35ad0ba20e130b3b11068bcb60233fd97147af02c7e56bade519a34f3164f2bc5b75a9c86d688f1b33c9843b286d845e8b3c8b12d68fe1f1fe67b282c7ed6c506c25ed1741ed1014ad16af6b5140693beceb2d8f37eff8e4219fb9de5459e59c53467392b2f8e43602dafb472b66745c04d63f278bdad7daecdb3e53e1456295b64b1c7ad845e3b07ab6c2b5c6396c921d4fa0675b6fda4e1daec72a33650b9e029f312d68bdfe342dbacfcc3bb53)
(br 93
(pk 8 25 0x1ff1f852687cd5179e48a61177fd0c8ea71ec607e248a1ade334f3e9b83b15eb4fa87d15aded9ced699bec9a6a6f4936f5308ac7faef01a7cad07b0b447e9594e791af5ad126eb8671466f293574c3a22f43e4f1bf5a178d76c1aa676ccfae0a29499ad1b751e6bc360fc6b21e75306d2df5b45242341b87c1a5e41dde4314dd998795ecfd61f9bc959e693a7daed17583cf2af8b11ccc473f094a6671a29a71f13faf29fea1c86ccea323c162f57b9c35e4798b04ae3b8ea8b1c5f53c90c523a73af8e525161afa828866723a290b08e5c781507ffb9)
(pk 9 24 0x7300c08f9a7b45652e236938f9a190faed4e43f162ee2988b09ea43279e4fa36a71ba7cbe536883c8276625164307b8f45670a483ce4279dd46d0f9630d8d10cf2be19b78697cf18cd2672290d920e61f2f86cdfe539c089e1667008692ba721f3f172257f63a1b0221b15b5c5b758f59243f6524a199c7f1516cd7f8662b39c9e251ea73f6c8ea4ddc99fece867fc3e0950f689fe521f026b436ff1a0bc86be162791ee3c826749cbef7056d6b092b23a158db345e3cdc8fb669cc6eff33c3e0d0b06d98f06c1d3b687140d52eb38f6b417152667216d923b6f24ac174e1be3ada4f498decc8635759b74443edbfcff5300c6c796710619b6d8dccfff160a22d632985a4c1e0227eb5b436037afb68b3f2399dff5e219bc7e22c3ccf6973fe6ded973ce4f148d0fdff0f86c432986c7ea571e6f56d265d92b4102c8b71e7e1b7fc522cc2a8ca5e6b343e6160e6164985da4b7380b112b90456228bd9a0e577c49637578d62b52977ad228354bcc21b39bf5c761f8368ec5459aa87c1b4e50af990fdd4677fc9b9c6676da5b4d)))
(br 159
(pk 9 38 0x454592b49d722ec1b3fd6dda3b8ce8ceb87c796753af1614ad2f588a5927beb791d5fc3f38b20b1158c2e8fbc70ac762eb09ad05c9c8a958490836d1bc55f23a1baccea749a1f11eb890d7605c863b6ba3e5dbac5a2ee889387372f2568b4bfeb78e8b174ce076e39ad11ede4345bd405f8e671771221f6c2d7d6245d6150f95ad27980cfa346c140b01199c54e7e43eaf1f9989971c364acb60be20dcb4c516ca3246a7928fba024f354d11751f1baca48b1173cd6c2132569f490057d84d6370b1d8bf275762cd237fb5383f45af9acf634435d80b6ac3e9313e5fdc8b495c5bed4e1a5dd78b8f72d2f95742b6ba7d84d6c2a3e3749355263b43fad27cf98d5266b1b4d0cfa222ca2ce7600b383d7c05dcc770ed16664d39a9d12a3e20f91c5d75ae55a6b40c5a7d2e57dbc23f5b5a670daf06bec5b22beed738d8671a92eea4c25337ba8c9a3fdaf995e6d453f1310d2673abf1273b799d4e02fb49d77f1)
(br 160
(pk 8 27 0x35bca7bf2981b711edf4a21a2dafd38eb98b21285da28f1e7e4717d16f24f149bd0c7d58c7202ed9ee9ccc9f4327aecf7490298b8f17b087f720a2da33b9595c7b83269faf85c3f074623495ac624dcdf9ea2fbc9720b6f278e3ee2434592b624b636e17ee2886453f0be7f169dc95b3a4c03f5372c290e2d265dbed341066697634c299afd3e5f27a566f2e4d6c44e3c5a887e92e73113313f11e59ebc6ab0b0ac4eb8b96d218d4fd85015117d9988724c434f60d47b77725724beb853e33e3eb24ec43c480893c7fb87f63248698df8dddcd1130bf7146b7daec8a212ed8b0a020e8d6b8e8efae0bf26ea021ad7335112f19b12c3ce4517ae53c5db54c48a4bcbc6d76105d7e8ef27ad)
(br 48
(pk 7 34 0x14b18b7d271ee5bb58c0eb127e53256a22b89aa03aafbabec9e4543063c59ffc4531dc8b297d86ff95fd622c94245053c866a5db268158947c5f4e45c99febf51129a9d262f3557113228d96ca25cbfc865c4c5e57fb8f219fa3b9fe8ef161f9e7ac0a5308faef6c4596fe80d8a4752d98aa10a8771b8d8c5e65109ed06a397dad)
(br 167
(pk 9 36 0x1db313f1edc93c87ea635e390c9e76f65cf7d52933d84c2907143cbc88fd15cf7d5762ced84faf7917f315e43eedbc8a3ba9d261337f3c606a2d8bd443fdb7be33b61a9a0fd71c4f9572a590a41a2ffcff76f68a59916ed81d49afc30b17b6133fe3c331e4f79b8e578937979171efa61ff2fc1d24d4cfff284c1a959eae428bf797598e8ee6745a2a5914ff84363f1794ccff5309d1114817ff21fed8a762867fc90baedbfc9b1666136a972177fd7e96495828aee2584a60d4593c04f6434573a4ae3a4cf530bc9254c765117f362797659d456f8e0fd262a5923d267b45f1e1da88a9ffce3d3436c5b126c7738f66e78538d791e7ac95b5471e53499aac52c93c8b29c6d790dce02ff43e4778a166f514d553be9ff25cf331318971ffebf29828830344d67b4f994d3e4235499b79c6ce729578a69c3fee90a4df6022966288c5bd95d131e46be8a6c4868fdce4affc1c47e722d2692b8a347ca29bcf1e7fafd89053adce36cd)
(pk 7 23 0x5aeab18463c6bbdf6e79cc6a0f18e42be2fa0b08bd6ab447913f25775085e6e46a3be787c7928885f8e1e479c6c1471386bcdbc79bc7957bed71dc79be4c78e95e712ebc58c471be718bbc7128b9e106c28945775693e625aec62f5248780a764942490b4fa18fa94b653e3b71e86376d0832ec8426cc293c8f182d0f98a18ce4bbdc792b0959986d48eddee3e4c791a134f477)))))))))
(pk 0 0 0x0)))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3.result
