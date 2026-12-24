import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3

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

private def cellTable : Nat := 0x4002b6000c5000d63c2f01e277e0015300075800219dc76ceebb4779d98001b40003200227001113aaea40044200216749d13a6e84004260020e739cd8003840002ce5b94731c939ee440041600012719c5800861c470ce3b84759c18007b9c06fe000426f9bd80083400054ddb75000fe372dc1bc6de000e66d9b5800669b46ccebb6500077800664001e4d7b5c6c1ad362d640025e0017a6a9a9356d41d869e0005f000f88000b1a468e00056689a134ad040038a00049000f28000a19c66cceb346799933ecc400118cbb2d000a28002499464e001546499132ac84001c6001ab0001c31ac64000f0c5b14639898002c18861e000b3000a08003e98460cc2b046198131ec01a65fe00071000ff8008a17c5ee002245e979800099785de001e25d975800781745ce000665c9712fab8400170b7add000b88006396c5acb6ad5000b08005e40024a001ed001018007d96458e0002e589618007496057cb2abd000eb8000fc00018adab4571592baac16655cb3aac5a1552d2aa40012e0017454951800574001a4a7a9c5414d2a6a64001ae000ae529498006bc00364a3a8d000e08001514450ca2a85000b9282a01484fe001dd000f480005400042001fb001032729c13a4de001ea4d9352769a13c4cc9ea65000372629840032097a5d000488001f92c4ac96a55000b42529413e49ca5a4c5f92580031c0019091a4500055800264000620001d000e323a8e11e46e00041000e58001491845c8ca2c4691523e8a12044c90a25000bb8002911043e0013b000788007540039885a144310921a8410e41c88a0d0002e8001910440e0007a4090180033c002c87f9fc400fd80052c002de001843e8f91f67c0fc3dc829ed0004a80042c0030c799e43d0f1800844003ce0003a3b8ed1de764003b0759d500102800768e839c749cd0000280007c0001c719c4390e1800040e037e00200378dd8000d8dc36e001c8368d91ca6c4003286b9ad0003e800448d434c6a9a43c0d180022c003406799d0009119a6640017c65994340c980059c002bc6398d0004f8001640036061985000dd80011c0039e00215000ef17a5e0be2ec5f974300b91825c0c42de001330006016a5a0b62cc62964320b11ea581242be00157000a38002040007a001a62a8a9156540ac29c5694d0009880067c0010451944290a18005fc001504f93c2809d14a4e400176000da268998001140009a0021d0001912a4a40004600000248911264809623c4b91d000da8003508c22c46915000c51124409821e0006b0008d10a424000c60004e208818001a0801fe001a81f87d1063e40019a0018c1e8790f63c0861dc4d8ed000a680064c000e6001f9000e10e23840037c378dc1c86d0e6364002f8358d41d06980029c0033a001bc198650ce32400142001f50001a0c2304003442f8bd000c00ba2e06216c318b41a05980032c001a02b8ad0008f800094004120001a148518000205013e001d01384d0a62640022c25895000dc8003d04811c2488c150450aa2240016e0009d000b1082200420fc2187c1603d0ea1e400272000de0e839800560380de00077000db800128340ce000600c83106a1840032c1785d000b605a160360ae000ad0004d05214400286000850006104a1202608c138440a8218005ac003100f83d000478002d01c06c0e8350009b8002881805c0c82d00044800144000b4098250003a0220801403e000bd0007b01a0600e02e001a5000c10120440027c0380c0280502a0202000c1d8042b801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x10005300000000000000000000000000000000, 0x4469400c00440000000000000000000000000000) ∧
    ClosedState 279 (0x14001300000000000000000000000000000000, 0x4469404c00440000000000000000000000000000) ∧
    ClosedState 279 (0x400010001304000000000000000000000000000000, 0x446d404c00440000000000000000000000000000) :=
⟨(br 112
(br 151
(br 125
(br 153
(pk 8 23 0x32cec6b761aff25aac6b76d92ca3c050f09ead069662bdfc59afe679459dfaf46b77d8cd36d53d5ea6d0f03adb84051e0d22692dafd4222399497f7f47995c3da1ef57cc569ae2dcc9f79af7d9deaad4dc39ec71c103ed427f32de1e5b0696f0a1e656fde198869d72b55218b7d915f4856db8570ed25f70364f51d94232a0fa339614c17bea1a716873daba477e0fc5a858f4dc501efe75ed5b9e6f6dad7cb71d)
(br 159
(pk 8 25 0x16fdaceaf9e536e3a7a755b0e6f655babcc56f7c8b36c9e1e5bf896e2b5e28ca3b91121c472df588ad3c9583da74164eb7c474d84796db25b1ed9d7f61b941ebc4f2445b5f81c45ecf215b9591e4f69507394ddb615bcaab0d2dcf2eb7a39bfdba1e6b2322adaba8e6fcb32ba55c495a9e9ed7a2df855881d7f79056adf5e91089e7c4272df112b0d32b5ca1a64b7224b7bf91cb6672ac238f47112fea111729e97f7a059beea2b6d42b9b1656f560d7996f54ea9e81d6c56894c7069ec854615cd844d3a5f87857b51d4b496a15a45c9dbe205966bfadce5a38ac1adabcaf7183cc494877ed3215fee1f9d6d0875d5a4e515ad856ca584f63b4aca716c350a5fd5f378a3f2514ef2725ed2c2155950a0d599b3d1665ef912b7de6459e5ae56c9)
(br 165
(pk 8 22 0x7b4ab6d5c34eaf7f4eaf49c57c1396d859b77909e54fbd2a5f74ea6e2b6aa13f4c150e07aeba70e81e1e5b51c27754c2f14a886cc2274e96ed64f4ab38b7fef0821344a178abe2b74f846995a5b8f6f8743c56e115ae99ede4a143c742267478e65be2b66c2b76ce53cad8564d0b02adb0fba713477165b626ab8aa1136f7d0f5b8754792194388e87b0d2a6f048a72debe8f3cdec09d2a386d890b19d6cd52ba25e45beaa66a157cf3ca07f1ee50493d472d87cadea5ba1ed5609af7f5185)
(br 180
(br 111
(pk 7 22 0xea5d9a6aef433d669ea8e673924ca93744aaddf235b059c7bae8f2ba7ae136a54eb5618512b714eb8247aae1f12d9e1982a3b87d16f1559ad1e411691b053716d13d794d2f655a492b43436cdfcca7b92561956e5bc9bfa667b4f4c882878df608f76e0d192b8ad370b)
(pk 9 24 0x1da522b51ee506df92a11dd82ab7299d6cda2dd5b84afd0856adf04f547938a3d0f98672779bd88927bf97f15b448a8c7287e7b2256e4ac8ae2baac8915457ab34d47ed048afe7d475868b387bc4f6bf9196748d7d275a3dc2285c22b8945b19ac8246ecaed82ce69bf912b62dacc3949675fc56d1c598acaf7eca5f8e30f0b0ce15a69f53da2c34fb68e4e90c8cb32c82cc86b95a8f77c1b4702b6287eafaedaad26755f6c485685a7af136877309ec7b57b75e8cb12452b455ea6b43cb377c239857f39a8aed03659608e68ad944b7ec41cef63d43126b798cf4aa1e5b5fc36c4afe64b30ad37ceddab9bae0cf16653c5393da6695555e61957f86d2a72e589735df17f5b99629ed5d63b09d48a5fe85caed892fee688ee576cab49830f0fc6cac48f5beb7711c868776d92c8339d2b26e93e213a1ebfaf6be49226dc0db8754518ada9045b8643cf6bf96d3a2b788591))
(pk 8 34 0xa398daa9e97dcf6795116f07672994569664e092fbd1c8971ea2dfab3af7de697cc75fca3de8aca3f882a05cdceaae5ea8f5d28a32257f574c9d547bf3ab923d5d2d82aaaa753739519b3ac936c2b5b5f9c86aad1e3bdb83c7764a6f3daaa3216a952fb98e8953ac66d79afe37c4eda9665b2305544d34dc698aab7ad3d2d8b7c9c0b04d121f8c15e30483d6d182b72a43fbe697b217cfa9d6fc713ca6f7a3cb91f)))))
(br 115
(br 106
(pk 8 25 0x44371ce48feca299c8b02dea6c9b1f6b80ff4b9a1d7bf79da3099c4d6d48ece63c6747fde19e3f5c69ed5b2135a4594ed2843fac69ed74d7623bbe46d76cf3293fb23b207fbd7663a3c82a4477d74d10e2938bf0734dd322f6537dbd39c24515427455171efbdd92791f76113245e9a6d64417d9b833cb19dcd4b70b5ca1ed02871c70d5da6d163d479d26cd708c7b3d884e4f0b1a7b5f40a6558a841152fa058f28ef21f99c2ba587eb13798e1f34d378b5f918149a4b2ba249ea398536478a1709e5a438086bf3289abdea460b4dfdf443efed168df0efa4f6b80a6f183e652c262a76f81516b11be9b77d42bb1657b1e3319cf3bb23e29c2ca4f7d6b91e6fb1bb543f64daec33ab)
(br 103
(pk 5 12 0x5eabadda6251ec13d9bced0269598042d0f)
(pk 9 37 0x142e9ac75c3be8adf79ac3a8f55ddf44a4b0b34c534f0a8e07fb2787b57956c233d0f1f57e5b34d856b73d7d48bd847b25d9afec51df7d54867f093c8f413422cd880ef7a44b47abb5d82e9a6d76528acfe6608561c347da847769ea7dc782c2b757db55d94abbef5b48c21431e69da9e7d48a2cea3aecaba6c43d6e610b7b02784a710ec9b8be602fd8aa0d51d5693d760eb11100bf742eb5c333039c5befa91888f6d9ea131d448d2b2c1adaa6d7e92c69bbe9cb4a1f0a6a9a5e71e16e375a920424e934c7985f6f20591ef6645b910747911d5f7d077b292b07655eb5d8137a672793bdcac4645542b4b783edd3ebe6d9f1695116931c8b6f3cc39a7ef1b3c15a453ebbe9e60efb497d5715de430858df01598fa790ac2467f51905a15c2049e465826f79b55b0a15c24706a8ed7279669e9c85762eb4481654b540a4672fa63bf286c433142cf1eae6f5d874daef1431544d5740a1f8665b2f5aef34ce49fd58260bacfa22046f3d8e8eb6c2b14da3cea330b15ceb59becb71d7130a339ac9e59a8e221d7da1453a6d766fa2ca0538048bf706bd99c5d2b95a282d44b375a4f294abed0ad289ed)))
(br 155
(pk 9 31 0x7b9622655092a1275a2bb489625f616da98e05814ad2cc6cf73a44e7174e9b9956629c6144a432c8d6165da3c141fc62b8ab7a2b42b4b4398f4551ddaaf91b7f15aa17d95f29d6c1defce7be0b42d1856bccce7599547286548cb615d2fb90b46f08162bca85a8f3334ef284c22b6597f455e96147b0cbfcb735aabb50869e59e42409ed15ca1235f16625f927157fbd70f2b62bf15555daf8efb4cde618634234207d2c0ac699ab9e417cf37f5d9d6c6a43769fdec385903627058feaefb34cbd3b9666dd55da47825e9ca595e2c9e82b4aa8f02f2514ec142b78794b6d91dc04313becd6af87fa166fb50a2555468ee7b0e2da34442f8eedb479698efa37d36ed878569a4793295a29daa69f32949c772efec6790c3afd8c0abd8fbc3956f7d42c11385aa156c4d07cf7f45b6b9a5e43aa114e858a15a3ce92baf6fb8b284098b0b0ad2d9151dc16bf3cf5c25adbcbd89c79fa15b3bc79c30e93c90fed8c5f26675a15a4126fed1dbf60904ff61c7679be6769ecb34e8242c077b966f42be9a686544ac589045dff37d855526f6b942eb428fbf3c107c2dda89aff5)
(br 160
(br 75
(pk 8 24 0x93dc515c4814a1a662ddedbcd3eb3ac11e52b43bacc8915b1e81655798f60283028aa0e89555f6ab15bdf08d8c2e14451cd568171beb882b40856856db8724ed8560a07a5429c4340d25858b536198aa9283429c4b3bbc56d08a74a8742b74a666f75a75856acc14e56be8752b86ebbddf4290df99f416f605b8bd7d40141b552a37db5069c7db02a585a57821e6241df63c94e8a8560982b300bf61a0282d0bda388aeac46c6af8141daa04eb06389660d13457f56ce5118585a4e852cd8c47243b32b1be053d9903b198c3b95be8148c9d2c7bb7608c942967b22a29d36851385b68b6851906782894bbd)
(pk 9 30 0x799b6fbe50285b95a1dd48c6696757b0ad97c2b4b36381a59d7c752f439eeed77bc48ddf35a5a2cc79206bad5a5eb78b315a0d77cc76d556fb4a6a8ea1d2dec8d7944ac427198bb920a2efabef9427ab7d394f604ed3daacf2fb46bed7c79bda340f124f15a59d28f2926777d56a513ac49e2b512de561b41deb77c8de2bbfcdc422516dc0e8ce5960915afb3ddd97633478a7458591af3c602c9d8c6cd1efa798706a49ed7b2a1ec1404d3a6d0696b109ebe2d03c502d6427f136e2c457d87d16aaa0c9c6cc1d1beaf5aa03bda2918e6d22b4555ea0c8355a1a2ec3bed062a89be28b5df24ea0bc605a5814f62aa4b1cf5b1becc60bea8d9530dd8c3ee586ca4fa0767965a8ba5f72860e758d916b48aa633b88877aa350a0d712acea8d690e0b31515a1d1550a2b599d4f69782633abdb7ad8f642ada35e62692fe944b84de5992a1c569c4c21ca050abbc55069ec2d4246b6a7904aad62a5279195a9201f1378148a8d77cf631c34445a6d7d87d163097dd1295856de99))
(br 202
(pk 0 0 0x0)
(br 70
(pk 6 21 0x3979a4bd8f32ebe0e43629e4a75564922b10cce2fa562b43addac5a65bb6942b4aa60ca8578c55f7cf22ab04c84f0a892fe19abe95139c8ca3)
(br 159
(pk 7 28 0x2cb6def95376e0538bc5d512162d84ef689799593c7d6aa0c1f9587420e9e5626533a49ccbb8d19c17c9ceb5f14ed84b785469e4e31e07fb693da3079457146d85ca85beb5615e30ad253a02d5f5ea35436ef6c65b7551df5c977baa8456647b55a24a55f19d246439774716e0c5bfab163464ef47bf7076ab486aad26cad)
(br 157
(pk 3 2 0x2b593dcb)
(br 198
(pk 5 14 0x73e6f58feab56ed25b0e324564beaad820b)
(br 171
(pk 5 13 0x57cebc54677a5bcb230eaef1586dfb26fa7a8676d5c274b292cbd663a357f5b42bd8ad)
(pk 9 33 0xf23a9aa23eb0d87736b6c87a56d9b6464d078e7df6e166aa57cc2cba89ab70b6daf4c7799b6616b3725f33b84bfd29b4ca3ac74957907a4aea9aad679c7b6d5cea11eceafab9e43aef31d6e5b92393843c694ae56d9871a56874d1a2bb915e1b36a243ac8e61dfaadcfbc2cdb26b54ac1591645b5f9817a80baebf827055b24919cc577abc8aec5943bf0cde97a1f6a8aa8355ba4441064e8371dc6f8881705df69ea3247ab8aa0bb7023d48cc716a6f822abbec672f59e67da3761359efbb9ac35b8aaae49593adf8d5ea2b72ba6ed3c99ddf9e8b7f39999424f29599df62995a10fec1eb4eba47d845ca6de688e1fba6d84fb8a49673ca355c5535a2cc2095ed579241235e8aece8b154f2c1bf819e11f3ea639ca5f276a9e48cca522a8f3eb7e597ad1abfad94235e56feeaaa9905873940a8475cd6ec945d74e61e5134476db2c31f70fd0a5fe951b6e6ac9294d692f21e5abae8d2091bc4d6920f5f217040fe67583af32b294e602ff74dd3a8f33ba6521d46bd685609a6b62ba165095983e657ea1b2690e8554fb62cb6cdb2cb39ac590f54a1f112723c572752decb7b0f2d2226b2ba2daab7eaeb4657fab)))))))))))
(br 111
(br 155
(br 137
(pk 8 29 0x3a9ecb3428750f7d9c9bc1d2f15a32b5a3d12bfb54440edb758a455b6cf75692da550abfc5478e64571386482a8b0ea5814b095cb66efaba238df3bef6220f12efe7b5746fa3df622057d734a75c0e69112b469daf7f3d856ab81f57962cb901fa9182d6c718d0e4b32e74960a15e5fdbf0a4ca6f0b5135253a87ba8bc3b7f3f08fd22e1d43ce5d533076244557b0dcd588895a04c290bf67b3a9edd69fadf)
(br 102
(pk 7 17 0xa473c20e3de0feb174bbd246c1395b12e61709d6aaf7d3bc67458934aecad2ecbb2b63c2dacc0afe2ba5fffbe5dfc2bf03fc70bcfe5fead2efc11f6fe675e8a716b6cb2d2b35d9a40a1e8f17f521ae970adca9c24d)
(pk 9 24 0xaaa5858e42f82fdfd49df6390b0ec92a180d8a65f5217849d294860f40a92fa0ebfb0412e175823a283be85cbc5bfb04a662877f37e32ff125de1acb637597259343eaff15c85ce18f28fce1f0cf966326824bbe695a0bd435fd94e233cab95d85cf6e77d913d904a3d8dc22f7503626a66654f43aae36d5d2e3795aa383d5fafeff010383eafd402b2186497ffa892d99748de5b15a7b8780f0f8f7d463cfceceb8f72c41ff22ad8b6bf8ad670ad2d9bd0a952bf08745bf862dbef14bd8d7488acb1e3296dd456b84823516f8ad2f479be1962dd9d61e6aa28779c5bff6695f92ee269571c4ad5d8d7ae28e56f503c3c24ff26e163fa1e1edf0e20f55207c103afcbd551feb29fab9fe2bdfcb8ff415550f16b56433e8bf57ff37c4134ab9a85b3a4866b25e10f186b652b8ad011963c12e10d5c97f9f97fe7961eefeec5f12faef15d6672bf6adfcbf94e5fcae6170817d3a1cad0f62b43966825fb1a5ad8ce72c6db2929f98e5715e59786f20b2812a577b57a9d49a0787de91)))
(br 159
(pk 8 24 0x2ffe2e7358ad72b54ce2d078357e8afa8783f74c0796a48f607ffb94d621e0d07f8956fa0d9574e7f9ccf18a17f1887a29ef19b301a0e717285a30381e879fcc607919597f39ebed51938a254a8f728ad41318ac8f2b4617647f0adecc6ff410ad52638ab7cbbceab732a8ee696e8de222bd0683ceab7cbf95a03cb62b4463d15c8e54a5be392b4ebbb0ad1ec3c68f6c6eabbdcebb02e94077b2b1d4b66f654aa945687aee8e5fcad1963cc3e510f1eefedc56b94d58f2dd6faed2a32f515cb97f74d3a2bff0398eb71347778b1ba9d68f240782dca5e85fbfcfcbfc6cb)
(br 161
(pk 9 32 0x10fbfa2456bed47378bd3dbed5ce3df70a7e8f1ed6cc33df55d8568bb8d3ddec3c5a3d9b674397e878be2b8af7e2b45c9fbaa3ce465fe87f885b879dc30becd3151e29c3a950ba14f675adf1661ed66b657af8b61501e1a15d1a1c2b56f8f78c3303f2b4f6674fdfee68cf7283c0ec77f39a078bed8e2a3daffae03dae174695a7ac61950adbb378afd43856ada7ebbd18f66d5fcb60541e1d1dcb7cbf8755d1ed50f9c88b19582b6286629d2a8506b943a172efed1e572fd0f8d57cbc167b60695a256e57229ec3328eda2efb19457e2574e6f4368b96c1a2dc697afe1c77a50f6fb16d95b46dff0b85f0ad24a85e2f1a46dfcc7df05cad3aab88d1f8f77abf8b5aa1f03c8d176cde3685ec6b6e13841e33066575be43e7e2bb0c5efb6aafe87abebd452dc7c5822b7cca2bc5cd2f6bf01e34e42fad8a4f7f630df6b6e16d0da2e5be2f3dc50f6d2b6890b87eff2bbef0ea3d2bca2df34eb8bce5574630f976c0ed2852ddfc8f72cffe853a251e854682a15db83f2b5e232dd846cbd42fa50acf78c2c95b1a7e8f42bef2886deefe256fe9e96fab96e70e1d7c752df5da3dca03efe309ec382abbcb66f43f4cb)
(br 163
(pk 9 26 0x23c1cf35332ba2becbc67adf36aaceb44afe462e9ed0f1bcf6599be125eea75adf5ba6633c5d1ef5c112f38b28a5b556fb25634ab89014f77f1ed82b6448125e17bdb1b4a5ade1ffe2fd0f2df37c3e697da352ae99079a5b35efe2df454732c219f196c8a87e58577b04da8d70a558687cb16fcfca754c675966dba8b3d3fe7526a285bff8790ffb1ecc85f1e9f9f7c277edebe14743c8b6ffc648ce4d34678bdf65b4504bd61fa357f2b401b2faf95d1a2b42b4ca6e6d1144816ec2f5f9bc2f5b55a712cdb617bfe1ec689191df5b5f824e2321435b752f0bedcbb891feb70f0e4b5f824e2b7192355c1472956d9c51a57bf9d4ada50137f428cbb6999ffdf3ad15e28f0bfa8ade7194f17097eda9f97f6e85559ee28463dfe1d2acc74596f4807ab3db6daeef904a53a1f47a2f4ab9a456b56595d3dac50f0fa59c9b4abd551d3f190ea3c1417c50e95dfeebce38afc8c734587de29d636d86ad78a4b8f3681437b2a14e52d7ec36d817fceb55a540eb639b87a6fe0f)
(pk 8 23 0x35ce2269658cda895de5bed263ea3ef5ab5562fd6c3b045bec6568240efa05460baffc42b02f78ed70fc7bec0daacda0923ff038ad049edd5e2db0b05dbbc5f5b6852868d5547bea2fc13a5375734c4b04092b43d8ead8aec34e826fe9f812d2226546beb9ffcbf04978a405c1cc2aec3d22bccd8265217547b6f3a95a2456adf0ad34c5a550a0b04bc407d2ae2e9a68d2daff1f2cb7389922416e54797f5647c68ad19178e67d6331c82fbff02ee31fc58168b093fd160d9b6ce7d5ba2824ab897d921ff99db45bbb03f096307abf812e743c2ed5709ac0f4381d65777e5d8396504d54e8e6b675fa67038f6b6bfa0ed76593afd6d1ae12c7fe6a96dfe3e8f21ebb9fcba5)))))
(br 121
(br 119
(br 115
(pk 8 25 0x49c63ebd5fba60296d7f3113adaac300b3aec30a79764f0147949be548f9b0584f761f33acf6639bc3a351943c0e967e7160e9b058ac24bb049fed6c6a20b74c1dae9b3ccb4bde73cd9c23bef9a51225e1687cf60279cdb5c02165715a498aaedf714526ddea152d25ae9b01134025623d5d653bcfb42fee6f709d73300f69e6ef9d66b0fc16fa3dc7a1e2f55e5bd69270c56ba6c049eedd289)
(br 155
(pk 8 34 0x9546dfd3370a5a6d5a87e52ef91abf84a3cbfd1ca1bcc07094cd1a4f16bb5c25b19e528f22fabf9a89c7f555eb2cc6793dd6b040763dee17651e87e29ceb221f9b797f9bba8aadfd1afa50d070a768cf8a4b984bb76c491e8d2e91e3a37a34bc46b5f6545bed1be2e80ecd7f603a0fff5c46a3d5c5e020b23d6daebb08eefbb51e3a41c5217e8ecf9a55f7ec2f6f5fdecbf9ec076c31793c7b0b2945e70bdf68d76a24170f)
(pk 9 25 0x878d7e6a393dc22baf635aa4ac797ade04d5a9b012cd0a43c2c03da79c52d8ac8d7997f7a5ecb1fc6f9db062f50632ec94bb4bcb36f03b48c2329755a961213b48257a974b4ef77f185edacd85f779b6bd2dbaa0daf8236edd77b4baa58c8107c1a01ae83ba8587319cc2eb57795e524797966493f82dd411e349c7d6be99cb7e0eebbb55c410b38f8d4b6bb94ceefbb4170f11536c6528d735aabf76416758e825ca0e6ab3bb4f35b2b7b02f05cb2bbdaf47b8f61b551412e10751c449fce1caf6ba2b9562ed33b550a39b1f7a6bf65472796cb2974a8f7067d2681d7a416bb95334bbebfcb78375bd5c20bfb02f3df534c7a2a8e87bbe42ad876f40e04165f95807940312edbb3b4ce574a9d6d20b7347fde90b6f2c96e45d25dd816b603a5d6f7a6a4bc79e7d92de6c56337f)))
(br 115
(br 159
(pk 7 22 0x6cf7f913cdca6d2cf3c114f1e9fa8ebb4a8750a4b30515df14e4bd244ce7232f673e30de56b291f24eb0eb23fcdec16e151c8f653fdc856c96376586bb27a2958d24f2b4e5f7b9a1d42b1a57b46589)
(br 155
(pk 8 30 0x13c1261d2ecb85aa9b23ab519e2bcea2a8ebb47a7e11fec1874d883df5571850f7581d9438e9b8fe2aaab1686d2d5698e350581475da2789e2e57949ebed196c624d2efbef0ce73d98e35769d7333aa24e3815dafb4be9b88b6a185e6653dcb89facd127f1ed12aef77cee11fe98e44a0b0d2e14f30ba5965c24131c890b09a154dc27cba2d940a79871c78f76a6cb18782f8676ccc97fb1ae08b31662e63a14caed1a9edbcef95ec31753a63904e3839cb188a59ad76b108c7b9cca47fd95a277cca48f273ce66b13292c821fb19954738ec3d26f769a42ced2b40fc5ccb1287fde4ebed2efa69a47cb388882cb24b0495d15f6ed239f786799bc5db1448ad2f)
(pk 8 30 0xad1ed5c771a8adb51780a16e6a1e2bac41a2ea2bed4d1ee3f725da6769451a9e61fbed17a98dff0f0f72ccf4d9629e38a09c93f16a5a6f9a7f84c5bb2494fd482bff1753f07191ddd4ae2d29ae9241c56a29c93aa7b6492c65fde059d8e37da9a3cae3ba765c497fc5a6fe88ac7246a97397d2788b679050f2cbb2aeb6dfe15baaba729d4b01dbef2088a5db6ff672725ac79c4dc5df91658cd91ce9b3965b669b1eb14dbb2c6e15d8ce22123df34ff2e9629e79c50ff6758c7a919e4856fde4abfe7e58b558c5d77d25f614ff2381df315a8545856b3a2f3856b29e6850153f1670a4f115dc7fd9e6e76a8ad7587984c5b9dfe45bd84e1c679701c1b33cb0bade33e31cb28ae47b3875f562998bafb329111fe656978caff89bd23dce4f45c3)))
(br 105
(pk 5 13 0x73a2f987586ed058fff37da246a534f3b74a3456d138e67)
(br 155
(pk 8 28 0x2ffcd3893b5c5e7fa9c7aba39a8ee9c6fb6a92c64143c92d3423828cabfbcca3caa1f62fa48626c19fe5ea57862c8d4ebcd0a1de55ecfbd3f27f1e225d1ed0aed1ad6d7f3288ea8bfedaf40fa5f47f179485af616c3d6246dfba97f5b708b6ca5ffec2d5fca53cf31693d1a9b0908efa9b2e8a5f665013485a24b7af1470a5fef0cde379fefa28f7f025714a98b4973a2682dc237a78cb6200c7eb93a1244faaefd9d642b8e2ea2c2b5f7861ad94a4aeb161affaa8a012958bed1429978c235ff1de7)
(pk 9 40 0x8f07dc742862b1adaefbfcd0f272dc387f8f0fc8812fe16092f6280d979c70bc1d0f8317a45155c1d8be731f2823afef755da8d692dbdac407bd8c08ff9dbd0fcff16a79f50cb5ec478c7c3c5e4418408e8d7aa43cdb149d4571f9d3f768bfc50cf0b43dd45ed515a572df2a99156e96ff2787e2b38b5cb68915a27020d7fce482576d514043f7a45bf22f56ab84bfe36938e4429c2b68de3a9fa35da29f29162c6f2f16a0cee2147301d94ca6fe29a39c8aceb4f4ae1d14a79b4e39f7f9ba9dbed770a28f65e3fc0c3d126b9ee3da44f394f4e2d271cb63de346f28dfaa2d670a6a9a1f762997f6708bdb6cba4789f8e5473240dbfe3393aba9fa9b553a0963490ff9d7891cced50f9b5ecf18b0daa68f4fd770f04f0e96eba6770a545973b698edd4c53d545825cd47a4bc53b637a0bfb23e6c2fc3)))))
(br 106
(br 115
(br 105
(pk 7 25 0x116fa50a9bbea5d319d4c5632e9a94f6d8a7b5aebb61aac0eab4622dc7239251c6ec9a419d1de76203a96bbb556d38ba7d259f46653208b5c7518f13c4d6e96374cd6fb7deb155abcbb74dda5333ac62816539b12edad15f947ea3c2f960b2855c92972bfcc9ad3ef4d14fb3623b722f6c8fb163725da3dda054b9f46697cf)
(br 165
(pk 8 21 0x2779af4777d255a87ca39cd65179d68f6b1cd65893bede23ef4de021fe7b29491b0d5a8c2e9a6c05cf43b3beebd37bccedf2381ccf28e9e3fd7a04d396418467625091cbd208e6e982c2d4070c0f89e3cca4f51d12efb38fb3a0216aa64de6c47b29780649421857a72ea38e4d018fa234af684a78c02bd7d514bbbe9d278bdc35d0ae1fd6440ebd51c0e8d5d5888beabc75b4727bd68970bcda5429bbb)
(br 99
(pk 7 22 0xb704fd62d103c9298df05b5d1ea43f249139aca03b0c470fc579219a955a3c46ec0a14f9fd508c352672345945f5061e09c92a4c2a13951d8a48bb2654ef43c8f99866e1ff0ca45f5aeb151c8f928f515e69e51fb4ff27e3)
(br 186
(pk 7 22 0x23d421f77ef55d63f30778b665e47ba4eb0fc72ca699de0d04707b9e526758bfc7f904cf0cf674ef14f1e0ef0c7365c22395fa47af4b2853b0979126e63ba81b44a75a4a785dbbe37c3f993d19ff1613c8bed58bba222c6bf2bca62f0be5fb4d705)
(br 81
(pk 9 21 0x1f4ce32bf2ac0d83ccee68cea57619aace9fd0e1de1f7a28441bdfa67750369d769cffa2507fac7e9955a87b6a9d14f7ac706650dbbae088b7aa38fb1ec305aad7eed972f2c4d61f20a3ca135a1d90675fe11feb0c5d2751ece07e748ffaa3f7e883417d5a745672676082d466c6927aaa0ba23fe8baafd5697c64832eb70a85ef59d7d631dddb24271e7d5f438df8207a9cc1ff1be25318583427632b3bf373bea1478decaff321ef4dbb51fb088768279fd5dbb4ceefaaccf3fc4cf184fe7d5a57b0f1d61e32bb7f94a851e34e0ddb98d1eed9277d820b751581e8f305483bda41a16a6f2e43dc4ea7f225ca499d3c32ef8b4ceb73277765e6d2ab53a29cd856e1a7d1fb18ce8f4523cee564e8c8366e2c23bc3c29c29f4acc0b1568827598af2b05a6e97cda9950a1e4f51c16381)
(pk 8 30 0x5087e931650c156945014f5d70a2536920d73470fda7b51e19e3e3a8106a6c8d24ab725793be3d7a588153aa643b43d36b1235ea4eb807be9e19e43d129e69adce2f587ebd068df3ac14d8be5ca38eb9d77c5e3911c9e6f97f30079ee1690a64aac2d7eee549cfc6b109dbd165146a3b077f524ff8e9f9ac9dad341677d94e2d2491f8653a8a9b8eec115b1c5b351ccae6aacbcd747bfedc285cb4f5139cfc669a0b5b9940b38f3016787afc01d9454b3b84d34b251d9556d220b8a98e7d61c337d))))))
(br 143
(pk 8 26 0xd3a287cf38f7faef34cce09171dc0a46ddbc41795cb309192db6db5450fbede9440bce5dd58ceab025f80aafb443c5cb18a458f7dbd604cb5f8096de21fb9e2f6f5d4a285eaee719393efb5b3cdec6461782afc527d8f7fd38ed2bf6cf37dea748d093ed59d412ce459698fc46763e55d8679cae496aab7d06bcd1a04a21782f34ae8cf3a8f049615fbc5f46f7d4793db3d1a2ebb0fcb53)
(br 105
(pk 7 25 0x3391e970f8387e27632bce6e9ea01ea3c5922c94ddabb05a3cbc2909a3eb1f351d8c9e8a93f6fb4450fd828ae922772b9e33a9ff1a68825421fbb4a6e6ba6ff5db94a40a8bbf5bbc4ff39f8c5ee9a8a4cd87bc1f45da37c125b2f59bdd35dac536920545bed6ee7b95fe71de2523314cb)
(br 155
(pk 8 24 0x47e1c30247cce4422d6bb13b6d7e46028b4dc53ab78e684d88ba22875fc5d19e5203e2c33f0c5e5b14dafa5fe6f4d814051fdafa01338732e0113b6c395d062f01f7a4b829d7fd4c8b862748b0c24fffa757dbf11e44237f01f14128b69c33d3a8c9779b0d14165247a9ee3ce22f699dd95896ca40bae9d5c48cdebb0884b0ce7199ce07bbe4f50f99cf1e63c3cc345c915cea4dccfc117866c613b944a92209cfde5fe29951f760599dac3339a458dda51ec447242bebff8708f54b4d3be4f6b5dea12db88d65dc9639c28f2ed486663c3c5d93c5eae879c776a3c120a230a6c7ffe80f7a8a5b7d27aff867f9ac7997549962cbd3b219b2bcdce6bc7cefd88ffb278ce8b50a1d95e715893c57456df0919c704b49d69d538d)
(br 161
(pk 3 2 0x3fd8cf0f)
(pk 9 36 0x692fe275ca9727cb466f4517aaf9c971e07a99c87ec3049ff1abb01c1e9d5080f8a5b296d506db7502bea3cc7f61f4691e6529118f27b85ae52fab12bc8ab19aeca589c747fd8df42589779c57a33efd9eda9628f1f691cfff561742efdc69fe37f393b2ceb6d5a51a1f0900bffd3453a813620f5301e6995db6daa0df40a96521f2333f3ce13944ba6a3b5cce650fc9e8302a588b0d62bfb49180aa6092903eeef47d39eadd372a854d768ae781e46dbbf007d59765ea3949bd2cb1e77f91ba77afa333e8a77b16ed089d75dcf00fab1daab4f385bcf1578af52a651f94ab8f50f384407bbe4fe7b135dc71cf72d594bfd9c29d5ba7f42788b5c0f297f95fce5b78afc771bdae0794a84b6d24f6390f0f5f5acbf8b729e775532d9c76933a85cf08c3ef45b0883f0c2dc4fca454b257b85ae52220899e5a73d59c5f4edf16947a98c7e7c52ada49ea151ddf41957aebd7d33a28fc633927bfc0fe7f308a29cdd8768f79174d4d125b6938e521380ecca7594a3ce26f2cb4b384fe62b028a55efabf5e9e3cf7f87ec34114c0f14f1cb18e960cfe553463c4faa7571a04d710fff73c8f8d39f7756090cca52c0f9b))))))
(br 101
(br 103
(pk 6 22 0x4481e44916b9661fa7a11d29534bda66395b16c34087cb7634aa665b73873196e1e5f71581e06c5547a59b040a6643c38a73d87fa89fdfc562dafef7f4c65e52b686657)
(br 105
(pk 7 24 0x3c9765820a8bd16672787d2eff19e8c0abf634794c538d04f5773a9a8ebbd5d236ec5e670cc690eaea322704892b1adf457e761866ae89e85b6921f962b8fca549058a382c5ebfa54a876b8cf395087e978a47f8861fb)
(br 143
(pk 8 23 0x1c640f1a4f13c17d40e1a2de0a9b0c56923397824fb6d214fa5e8c7b1f3e97405afea646fd20b9cbfeafb7893c7bc5d0491828d4bf0123de3ea16d252bb03ac87ce989abbd829d468a71aa85a41edb8a7ce5b81b44a1f44a541cb72f3086d34a982555b74fefe1be86fea4912b72b962fc3bc6596f16db31810b25d544b54605ff8bc36db9955a4583acc968b23608d4c132ff36edcb33197f54fc0ff6178681d163e1656c5e97242f486268b556b485d1c5b48d6fe8120b789ec3a4f46adcae1e1198cb2e77d20ce98a8599fabe6f8ce122f788acea2f31c5669abe09bf1b26d46847bb0fcb76becb357)
(pk 8 31 0x2154d145367618100859df87b772528d50a58888d32ce046aaaa98053ce2d2053036f474b27b483efe4529c3c02ccf53891ce046a8796782075199d62c34582db68f43cbc2f198fa8913614ca4f50b488dd7d47b21e07f39584f1185a9ad816832e833c178c6582bf94ca91a5bbb4921eeac6db054564687e1c837b111edc9072c169721e43c9f140f4b5fc081cf6ead70111634bfa08596076c3a0d36dc87c4516ecc6135f07e0e9267f0645c6d2d50832706bfdce8d1e976736dc942120e978889ff47b198d71a6d03dd8a196a6ae57d8cda53fb))))
(br 91
(br 161
(pk 9 32 0x23d7aaeca5e1f8c207a1e7107a2b2ee3c17d167114e9b7166de334ef103d6d5eb9e6ba951dff61c35fd87444cebb428e62d04ee16916ba7e6a109e350a231eda97745da896ba6c0faf8afaf42ec62f36aba149ea5055475de57cad196e5288e8ab9b4bd07846bd871903ebe36cfeaea08629c1a6d985ab0dcdaf157d7ee5a628fdcfcc608db7455f0e26995a51eae854693c67226d2eddbf657c2a79db93f337f28ea2693683d4e9491adc567dd0b9e7b0bd9457f105e2d7ac61cd2a12a9467e057f61ddad24faf97a4479aba24775f8aa6543c33278acda3e17c2f50db4abf235fc441539632ecbcbfd7c39bf99c9e46878e25517d10ea151ab67998fec3efcdedda893cc5c1719a8e33acc568b0e0765278cea3e942adf13b3f61a1e58ed45d07ebea2bf2369448b48f9b1eefe651467e468b0e4dc682f9b171cad8f7d33a74a27f7adbf407fb5740aa357d1a516b2f43d0c357f3ea57edc07c590ff121e9e5ee30af7a3df55bed88c9e328f486dbfa5db6c18bf78a2db76e957ee717563768c9185be53a34ac9e9faad2da24724f2346a26881)
(br 166
(br 186
(pk 7 20 0x7103ca9194aecf67dc219f72e69278f8f7331ec271f221d07fe812533f089ed2b42b7c3d09ecf32f6d9431ed704a7e44eaaadc219e9e2df44f3c22ca09e7e3a4ae9bd03d3f4863b9b5f5e21f73d7adb5f8f6a153e68928594a3a4660c6a2b)
(br 174
(pk 7 26 0x14aba9eecf9b1bb41614fa68aade22b3cc0944b3058ade33a690bdf87b0ff9a7eed04bec16d28231a8acdce4f05beaad4c518ef4ea27d6651f6598cd5f7d01209ed8c170a066b3574176e0393a24ca06c6ae43cc6782c77a5e8adb4f35b93c6a0ab4b1ccd37)
(pk 9 36 0xf651066f632b7c143ca6bf1045b42f132b4851f3c10e9955d694280e8299afc5a65574bcafdbbc4660cf33ceba268d5b6320aa8b9e0f8cc1ccad28cf3509ec8ccad34a3ed1afc64a69e2cdc9a50f55bb5766ab51246654cd438c0e27acd376da553af15b8cb5c2d72c6bb55aa14fdda6555812f4aa1cd5858e1c128c194c2efb0fa7ef109ef4057e89f37ac3f4ea95041c6a9b8c9825e2cedc13c9c4751d129bf9a7eb770bb557331074850c5f0a0f8cca27b040d8d4f69542bed3f0546cc2c41a97cca67b693285c5d5f8d52af5aefa13185f7e2d5589d3a6503d0623e76d154bd5b80a7e1f6da434cc6a4f32a841dcc587b073293fa1020aa2cf1a51745a01466d03c2e2f0f958853847b4de145eb373c87b6838e386e43c5c02564368794b92d5a26f993d7668939f569999542d22afd17a4fc14fc562eb5c65ae9cafdf4bf0793c789384a76303b18ace5e3da4fe85cf013697ee54d63982a1f45b0c1689290cdae8332b545d03c5605dfb6823a587b6de2bf0e93c730f9c82a07a2eac8312bf6aec3c0faf9f65357e14532af1815b)))
(br 82
(pk 6 25 0x2ad8d4aaf8b61e4f5f9aca5d34d888750a3ed4d7e2e99ea132819dea975d44fb55c697b7f03812257f72d22b)
(br 178
(pk 6 22 0x1ec30e37eff49e890fa2d6faac0f7d97e4f43ebe5babee18d01e03e257d3a9bd55ce6da7e3305ff42f4a7dbf9f5c52e0e57)
(br 159
(pk 7 31 0x1a614a66de3166e52ec31482a675beab4f5c21d4cccad21f9571a390d5083df9acd06ed4dbc52f77db8f7fb9c47b4deb8b7ca6e106b4a7e1605c4846ec05dfd188d6305a6d42bbc1b6e9fbb49eab878b7ead0e722ab3297bd7f6d5420b6391837049b9514a4346d1)
(br 194
(pk 4 8 0x44da1997e1c9b46afafe7257)
(pk 9 28 0x17f63035abb727cd8e2a6fb1913f9c4e053b7411ab4cb82a273ce2c9e9fadf2ad36fa32271991e5993f2fa216fdbaec7dbd9faac2e5ea997b8c5aae14a36f42e6701fae6b4fc7b51d3f4a9791b16ed36b1aac525a19edd4c3e1c1995ca5ce0ec6bb03c2fa24db1a9a30bcbf83df5568b4fb3f05e3dc693de67c70d05542aafd9b08be8b43334c5bde8fe099fab829cbdee08126d3d8ae0f5db047f7687c5a1e749b03c1cda19bebec2e4f2b94dcfe219559766d1685dda1c3ec6db2305434c664f2095db6ed0b91cb9d3ab4bf9efc5166b16f573f4d8347fbf0e22eaedb43e1c9e8f51d458695bd6d9b659c3a850bb716d7dee134d0764147b679ed86096d996bbb45a7df10682a8b0bd28c6bd03df6dd1203efc08e22f3048b5f4a79edde2368b50bd9d5d6947a2dae89534fd2a2991a43a2bb4dc189ffd03f7ab7d569a6c673a88fe5bea62df895597ab73d985d160d4fefc36fda515cf661d36154bde2e42d0c55828544f9a2df43e9714ef58c36e9b5de14a55834a8f03dcea6a29faac8de22beb316eb3faa9c079552abbd2f98ec125445b5725608e6857114db7ae36b6f065df3314e2453f114cfe36cfd565e2cead3e9c4d542330f)))))))
(br 98
(pk 6 19 0xffab78afd76726d4fd2c8d4a092f6ec0fd22691a6c12594dc6a973daaebec11582c65f6e7)
(br 86
(br 186
(pk 8 38 0xa91ceef64f0fcaf6ba74535d5899dfeeb61aeca2fa8ce233a582b2a7983c35286474a69c7bb706735eabb70a547c966144a2525b1c971e0cf9e38a91b849e890366544aefadf514aabb241a2867b36cd629d7eccca0bb6e59a71e64669d76b161a0dd3ab7d4b245bff4fd996fbb2655dac5aaeffac678f11a5f3c93d33ebfd6e9289198137a1cc6210dee8a4aec23f3cef825cf6183bce25349e63afd6efb7a3532912942fda17689a50f1a04c185ec78eb671ae0daaf5b5c8dbf7b44a849e22bb769e64f768884d7caf925efc47b1855f4acb823d51abb78a5cf6b7ab)
(pk 8 30 0x41af56cf1536b8661d364696172df4b801c6a5ab4b50918a78781b0b32be82a9b8d4ab0e43dd6835e845ec5b19853acc1285ea0dfd52ed5bd0260c33235290ace0aa5a6c1d46b0d76a52799c09cf2df0d0cf7a69bbe2e91a0dae19aed4ae793c1a9b014dcc75dee23dce85ffdaff898c5d1750f9861b87b42f55be387191f30eb5cc712fd6be9deb34b05d3c093791b0c3f155df3594aef4b3db3a540975a84ca3505bb487c4a368859b9e3df9a942e1996f918716fa93d77bb52d426544c924a5cdea104a6e352d98473d258d6f82c858f76a84ca1717a8b1cd6f9d6ed5d81e2737a75368331c8c6643e34fa92530cc8ddaab37d297a922cc52f6a15be8329bb43e9b03c1de6f2355c363da354a0ef2355dde9635b7))
(br 174
(pk 7 20 0x521252ae6ae309f05ec598bb0f025b4c37dfdf35d8b7d3f73d2d1e6d01738259c85999e67dd17d43c051ee7af86084a25f407cd1ec54ef95aac9e15f68050aaf859b082d94092d8f2d33f05f457e6efac45d51cc55766776abeab2799512856f)
(pk 9 31 0xae97b3a750e3ed88243e69bd56fa0cdae71edcf23892f7862eef6dc41a10950eb7ea639cb3bbe5bc6837ccaa86ac106979c9669de9ba66a11977d1b5686d2f469840efe6a1339e70bd7186bfb6bb0cdab6077cd76675bbb41a8f73a15f49e8d5096ebe36c485bfa7d2fab4d8fb0f8664f43dd92979834df7fab72dabe2ea34126d338d44e07aec73739582cb714eed55a32893b4767cca4f307bdaef55abb0596c7b6516fc7f53045687a78f3ea0d388ca55eb44d08c28d0220c046fab29834da8d42bb542096305bda6d120155c3d5f2bf764a9840ff113aca4f3d815bd810494c9e951550a9d5ea8839c5ab7c3eb14fd7667f305abe6d909b75127995ff826d7d3056ee78ac16c672fa2aa3cbfa8d4675b1ecc28d9616fb0dec9ebf769954267368951aa7720aece7fadec0e9d090754803b0494f43e6e17682c9e650b7d943a4f19e9589ea75323eabe675d9b6495895afabbe2478e3bdb853f3095d1dedca31aab57))))))))))
(br 106
(br 123
(br 161
(br 159
(pk 9 28 0x16c52da76f659e8cc506fa32f60c51b91191c8323f1448b71a0fe8e4f9108cc47bd3148ad7ca76b795e76d28d0f9433fb445d902ba7cf588d2f33587e8b4e9ee5846fb6d4af62ee185d2da762b395eed0ddf4680c9e11fb26f7995ef117c721687a20fde28773dd94618e185f0289d218df554b376be44456eaa4d796075bbe4e45632a3aad38962f74535d4bc839752cdfa779ee2b1852f838cbc41e3a371fac55a94874d5b0e76d1dd406ad45b5232721496fb52f5d3a57b6b3e29c31aea5e46dbd949c73efed56ad7329a71380f9e02a4eb7184b29d74ce2da95e7908ef9ec6444618e1b58141e6d9486257b0c6f8894773c440fd54bcd7e2b2deef14b93cdefb452c6ca2bdee1d99a78a1f7ad952584ca7bab511abc53869d1cd13d88eef88968f68af261cb229c8158d3a90db62b139efeadf)
(br 166
(br 169
(pk 6 17 0x186154afa444c6d60bf99431e8d3ef96c381de70f07e2486da6f319eda91bbe1d86e06c569d448bc0b873f89a36747)
(br 219
(pk 8 31 0x3c4439aefd1c151addfe9cce79394aa3f8703c7abb338e901e03723bde9c554501d9e3d901874e9c44d13aecd86ec158a8c6b4e9ddf05449c26f7934455cfb3b33bee53c9b4b7c766b101b85d672b0cda61c513a880e0c5e07f943f1ccaf70ac5860396693487a10c1670e036d4732ba2cf2ed70b9407ad93c6bed87e238b46b6756a898aae9148945bc5be0a03d3f0637b493caef6ca16c06ed43657e9c4422eb1ef4a2459b4d1c0f42b7f301e22ef9bc060aa2cf632a7b840ac3321361e74dca72a32df3a78652f68af42030fc9e6d9f68c1e726d4b17)
(pk 9 27 0x1e8b0e6cebecdca2cdec2edb05eba2b8be339397a37e89b639c3c5715f0dc14895b6f8eaabbe8c058900fda81dc44eb11cc90c0adae511df6aec36f103cb0e52ebda7caf79b8562831ccde2f1962cb19687b9e520766dae576cf8660ec4737dc9ad74d1b48ed8de217de7d7aaf0cc0a0f3499674ed2b8b44e2f07a171bec7442f5ae2dd395d3a96837393d8a5b419912bc657dcf9f7c24f148281de48b1713bd3da338a67da4af34bca74e10781e8ce289d0fcf5be3e8f68f82fb231135e84d7d286ca101b8c8744a764f054296087e11476796183c2a5a62c0b7e2d4de9ca1b4482a17cd3b6c6f814fb4633b4cb73dac0601f49171ea7601ba256f919a72bce444766324f178152ccf7288bc1436d2a16b80c8b2f28450ac20650b068e60c3647ba4e4a6438599548b8247053163ede50bb41423a38be24a119220f11948a53dcf0f8a56fac5cad2169a6553945f3913e58b8e4a64e4a50e087307940f2ca1b7436437a4060ce0c48bccf063cc8bcf2799ce52e99705ec03cc93cb31b7c5a3251b33cead3042a9d9ecce1720771039b2709780f69769949ed7112698312ae7f)))
(br 96
(pk 9 34 0x329d9469dbd4fa8af1c195ba753b58b0ce3a2fdb4ca2d3988885ea32bd21a7671d44b32da77ec3f67168aff15f9f66cf70be17997b4da30c3af5e52c6d05f579eec31a6e24f2cd62bf4d8bd15e22e3dcd34da5bc56ebdf913c5ef12b02e4f2d99d5ebd111cd7eed4dbe87e9d369e79e1b58659a90be9b4e93d7e9f58a76f16bbecd3af4b6226705fb514aef3fcc138bbec314696c3db0b679c546f66f2c275aeeef8c42ea46f8baf156abf3da6c7994a5994da8d5e2bfb211d753cef88e2ad9649bc634e8a761476d524f0ccd383d78b1ab5fb1b415ef4da2f6d5086710549ee6a93a7268da2d46d1726b51be0bc57e5ebce6d44f7163696ceb80f7a199ec4e69de2bf56a8b9d2c41c893a8bed0a68e45584c6ecf3ddf5885de29dbc873de61c62f10ba74d7141771dd6bbea134d0fa764f4b02a6d16ed7ded96274d8a45797b82f5947d9bf75dcd343a24de4629e9b14b69d93cb7db3ddcd1178bcc8a2ba92b3d85270c5113dc39edb4f303a9ed03bef5dd6ea1bf14cb56a6dcdcf81e853175d3dc731bebd418c9483b35c86a23b315c5e33f207ad42f23b228cc0acb5f9e7e29d0daa5642b9b1676cf7860f)
(br 187
(pk 9 30 0x47ae4f57407c3079ae4704ccc79f868d348bb9aed6b0968f49747081749662c01ef786bd7885f9d11b29a4ede19f39e0ae3ed62d4b73c3a6de6ce5b9a784cb4213994ce8b4e965e2bd7b8f68d7918661f6f09ee791982e65a501d943117cb343c9e7b8bdd342ef103cd7bfe503e1a6dcbcf3d99d126f34d01f5d1751aa108c39e4ce18bda25949e32c58f6790b93de28b61bdc1e75c3e907be50fdc3ae6776a6c0f3cbc4e1c301e9f2bc4ffb93ce24ccdab59c5e3a41753434d28b07398078773de2e57c85435f079e36f8c94f2891cc15266f66f34d1751aa14581f49eff79076791685ca6ab5338ecc6790d1a07a1387c4473dc0e7b231d9bd61729bca4f44a2d5c5772fd857673c8f90f11b4866dc1e399ec4e83b788b60c51dae1d3eed33a35128b1596117407bd9db6e7b87d36f952f9936e561fd8a096624e17fa69ae0bc3bea5814b346e6279e781fbe3ec50be579e594e5fb3ef847bf33dc36453e91662f5f89ce4b2bb9c53a5f8bc539c5770d307a722cac7666d5ac7687e895dcf24f3df861e071e7a70a98c7c8de0ce59605079cff95b)
(br 86
(pk 8 24 0x17e03f7a53f096dca0fe297f7d9be945185d2d91b94140fd6fbef16a353bcf71881548e2bffdc5be056f15ec3458b9fba78e5b11329dbefbd1e99ca45b6f794b0b7caaea435e8146b1f0d6170d3ca7c1e2d4b7b0d457688b7bc47475f9ad4223172d81e2ce8af48f4f6f21186aaaa1517696d9cb72ce0c5b75a5eb94774efbdf11aaab738b8a9ed128e6efa74b641acd2fc46b41ba5f37bf8416faadbb8c57ffba2569cae966d30bb390f840a3668ec17457b90db7bedc053cafcd6a24bedef44af6b3c99b1cd75eb1be85de6fbddf72536ccd331dc43db4eeb2ba47e2ae0b81ec65be6b5e3863a369d2185f55a34e0af1508aa971b87)
(br 186
(pk 8 41 0xda9661f02bb45a17cdabf788fb31bd4b1cd8df4f74e834d486382ed454ef0d089fe146afd3a275ed11ef2198290c88f736452d6e533b6ae538aeea10fac45e96050beed338c2e98b4b239b1bea7544a2e57e1855ef13156a7bbd63646b758cf218eb22ca35fef7b29a1ef153bdfbafca1b9b4eb7656e672914f0b9e8d014d632eb8db372894f645e7bb4bd9d3059de2bf3dcc453218e1a1a219169b58d6e72bf15bea4350911ee8aa222535fbfdf330b7f85ae3150e18e4d3af5e2226d3899ceb359edcf3ed3a6d73c151a2bef8d78a52ad4a6a84277ba346c99c7bf7c44e3e6296ba5bc4e4e388a89ed2f9d65781b38bf75bb9e6779)
(br 180
(br 61
(pk 7 26 0xc6f5c269d5aafc8d2de21f83307a8594ded72dc885f1fbb3a1e2ea35f68ada33c2ec31195e6d0fa585a815c87164661e088fef22e370fd6f8622f8dbf431cb3bd7d2fba1e1f0fe2aad22df48dc438989c8bb5c454857fd96faf45e16a8d5b85c15da1ca3788140f31c3d7e17e519cbd35d1988cf798ceeb7de8b37aad61bd88d3a6f7b4fcf)
(br 74
(pk 7 23 0x159179ea10adae0f5f9831badcefa92aad343cc1f10bcfa9d2b73d6fcd23d598b3bd053704b622037291f6b7df33a85db86edac34f85d5d11d82a599c763305cfe127e432bcb651fc45e4f8ac8ce11988ec1e2d9ee0a47b44d7ef93bdec34d7711cd178d)
(br 87
(pk 7 23 0x4f85f36bb52c6c9e4de23e791a976b94a6ad6a778d93ac8ae5769b5941fbdce9b94b67b9b45b0646f2c678f60370deb7d62f3ae0fe844bc1879ca65e4a18c8625eb8c4b7c1b44e58d195473dca51bdf)
(br 81
(pk 7 19 0x2baf2879edcd76545f6ed508c46503d45cd2c9f7b84a71efd922dbcf93ede267cf03dd345d4861fe19e2fbc3fb101f5a85bef2330a76bf28f2368fdf4eb194eb4537bda84c7218b386b101f448bcf238b71fa89c77de83b1be2f07e51399b25bd3948e5b96bea9)
(pk 9 34 0x16de2e987d8d62ad45e4ff68d362ddf513ac2fbea583dd38ad2189c0a1f1be19bd0cf8780fed169c3164ff7cae97a88319f38964e388e2d7de6f455790f17cfbfa96a44516b5d443376562ed4b315be22ebce890fb44efbd065911d8d3a32bd16df17c8cb7ddf7d7b97a3de2a3d7922cca5b7df5e2efdb80f189e2597b8ca5f5bb5f0c878b7dee97d2db470eb8e57a8339acafb0df4696f1035ae0f311b27b8ad8653684769c8afbd11c5a8a2f0bebf78a5a7786343115ef77dbb4b190dfbadc4e7978a2b0c5c1faba8788ec6f91a88152c5a173048a9ee97c5e878df09c5b218142f95e6f4b0f85c19d737d0a88a3afdaa44ebddda759bc2e83c30bd6c19e01ba896f854217fb119156df796f9eed70beed138a24e5bebf2306964a190d2d6f3e2f28674462e1ef7dafde21987e177dec6a27bc5b0cc4d7efd1c19317d85df58675bd813cfad90f5227ca5187d55588acb317a5a848a0f768b6f76513ef61f35e8f7e2d91bea2c6116e8e7b94b188e9d589d33dfd921fe222eb8b4eb46a59ee7b6d36b6e4517e523751c0bc5e101ef245d70f2a5947eeb6f629ad4f1e516c7e61c6bb4a388d6f947bd2bcf12f486c6fae9a5b951a879edb45782bbfcf)))))
(pk 6 19 0x2ef06b34d834bd3ebf55a269a6c62cdc9770be2d8e510fa1ee206d540d8dc150150fb1a7cce277b45bed14a4acd7f90f20aa37cac43e574577e7c9be75aaf0cc23369f167060f))))))))
(br 105
(br 101
(pk 4 10 0x2d94714634a52f13dcf6e985f7d)
(br 137
(pk 8 25 0x1979376e4b0f6e2f38e7bb495d1601cbf11cc640a27630620e2ee1ba67b96fa312d1dd896b7db6d381ca5c827f4e688d2c3196d5f245cdf080ca4249b8af6e0d2cc5797196d4e24b72f969803b7233dd375898e2b08d62065e699c839e4644e578a0ee074a25a987e2524f1dce43f58bb576aebec82057d2c688c72cd9f456f90f8bd437e1ac4621f6369ab18c4be9f527e973df5da8a9b28819eea57b)
(pk 9 29 0x7cbc4ecfd51c128d7e398152dae06a111dda05b14065edb246837048ba7b5092e0f09f69e27b31db18c2cb338a1ebf7d03c3f7eee9877db36fcd869e6ddd80789ebe911816078f32f2d188dfdf02be93765ee46eb70f8d3fd09fc9a7181515ae132e9caeeace7b5ec4306370eed36e0f8b0bdb6b7da87bebb0c843268b35cee58427da1f919dbf788eece9a430fd2cb7c26467725fd458268d3dd185f79768c79a6970986313dc25ae3b8141e07eafb1349a425aca388dee2627099dc0c0be0781afd1608e2ffad0f7d9b11a6c961ddae6881396ba94377c89d6f89a8d3bb6a4bc302b5d361dc0cd349bfbc69a09ae9b1393099a701849f4b7de6893622a410f81cb5cbea1ef901efa9b34e01bc863778ea156985e0e8a9461eaf5b8c8e49d2d187de16b89dca596f9cc0e27b0df60950a6e6b15dd66f154d318b6a590287cc7195bb93d65e16f879687c588db447cf38ea4698d9e05ec9d46dd9f2cecd11a6eade36acd49edae756b814b33b9aeed73576096d6fcbfb11d9578d977db089daef5bdc3e966b7197df53788eedda313dc3ea61e048c5da3bb0c98d7b65dc5a5)))
(br 91
(br 125
(br 153
(pk 7 22 0x6d674d334e0f47358898ae97a311c3c2d2313cf85e1df1a379b2751b95c4d3e39bef6c2f03a34fe08c1230e23e34e8ba7b93c9d33c96a35bd89cde6d9067c0e73324ff085206c69d1f1665e60d750f2dbe6f44134e19c37639a7c3e71c5d2bc1984d021a914b4e0cc8e4434ef4c272236d873bae0ce432dc64db272d0fc295e996b86675f62391d93a34e3f624e91dff5)
(pk 9 33 0x3883c8aeedbf3a2e8755a24552f5b9196eb134ed2bf4e9c62c0e574be878bdc278cbe30c1570ea9d772317b6c9c7db1c679bd0f2dfcde9f2165916b6a43c0b6dcbbe5b5559564718cd88cbdf9720c38be9c441b3dae3bd56ba60f58ce7ceb928cf411387266f71740fae0ee1ec49758d5bc4d7f9bd1316b6a0b320bc5713b48767dbe45e5a9167722f18837d9a1b166a18648aacc68d2e30c3b6c8cc273998fe5624dc4ec633e21dd3a47bd43db516f52fc9bf90a9162b8e2092f2fb390c90ce69d0e7df8c4877ac6d31e76dd38afab0b360a2ef556aabcc731dd6229c8a8253ae9f8434ef49a2de903a3132c8b41608ef7ef276d51badc7c07c3938cba74ebcc5d6913824395ec30fdb6894f2e988ba3aad3c99ed2e9c0e8d3bc464701f06f44433cca24a3b0dbc0eae077bea45d5bc427274cdfb5c236f31d83f24588a8f96daf6219592dc27ea55990f7ebc3cd79b9f))
(br 115
(pk 7 29 0xdb51ca5da3b99c623269905b52bba89cc34861f9efa7ba2c4c8246639c8c9a72c20ef2bc6f713d96b489b410a51a5c444ce56efa5a90cc579e1ee46d24eec2723e995a9f7cde3385e44176f98f5cfbd8d21b58a3b6c679fda099387bcb67408a564fbc7c9bb10e135a9bd0fa6c66074d86532057b7e9f)
(br 160
(pk 8 24 0x1f2fba578839614868b7d148155976d6fbc076233113e623ee9bb4da5dcdb195d1395e311748d0605a43597deab11eb9e43e11c18cc03166d97907d316ca941d56db1dcaf177184ff4293b906b092e05ae8b9b266b84fc5ec098c2c69738a376102e9bf73390eceda11317a952ee99efae6b9894356199ac26b618afd3c26f7ca138988cc446d0fe98e6cfddc5869704fd375cd0c66f4f1236d009064e9b1d34cf311b6f43efa26714bdb9f20e410fbc44e33b5e5c9efa7163f32eddae50fa6cf2f7cf)
(br 151
(pk 6 29 0x33ae8ddb7e16b920bc49e67e545b6adb60aec02b6ab2afe87c06ea52f3709bdf29b5e8e6b1)
(br 143
(pk 5 21 0x25f1320cbba75098e6b7096d4775034bdf61bc9fd0595d7eda8c43e8b)
(br 170
(pk 8 23 0x3c60c8c2d38cd9061641849f439e498c3d9f7a4122a2701eecba18b79c6f4593a73cba8ee590fe26cf460ffd768b4f1265dfc831fa81b8b6547f9119be788d3ab12bcd6f904aadd36dbb409ed96cdeb84c78a6c9b6df246bd585fb9e5d7186b0cc3bb5d37d175362b7ee26f64193a0e577c9e5b64df4fad7633387cae9d13f4e23da84ec55644de9ec56f7044239610cfd74dc9cd96f7a7b2ee744f2e0170647cf0661daeab751f3cf9bbf04e262eba94b5c6dbb0ca34681decb335deefb8355b6d2fca8b)
(pk 9 37 0x735ba61faadb6fddc2652d8c4f1711915b18702d7266f3ed3a6f7692c86f5ba24c750947f34f1d0ed0681b933a7a4e21f8c4cf76003d43ddbb4ba8b34aecb663a5d126b559c463ca6d3cd060335b0c5d6d5d4f72ba2d8efc32e4e1379d7c4d66dfa3d9cc0e3e3db946661a2cf76b80debe5361ae7b9edc24c06e7c18c4d6bb5583e1cfbcba59631361437d9fca1f837d174c737ba8adf227bf74e454da8b1686251daff7a25d349ead586579a7378584c66c17794b4e7dd9fbf0ba67dfe6ab3dc1f72d23795cf6b91b9ec16ab9b630b54722e6fa6192ed367dfc4982d2e8e9a63365d9926f1a06e4d94e6c3d30c5ad6cc32591f8104ec6aeaec1c5879e1f2601bf7299df69d970b786cb2051deda82df46f18d587c6fe78395d1b8253a27727d4184fa8cc31038ccc63f7a8c036225cde10dcf6f91beb9438ace453b481f9e72fc8636e16ebac5da040e3304b6a1f4d8e66d5ea9)))))))
(br 175
(br 63
(br 159
(pk 7 23 0x2372931010dd39a4d3cf26559384f18ab3139e72dbe14e7dd03713babe51581ff2aaca44dd31f7bb063cf14f2b9d8dacc6f1bd2f587d52e40dc9bbb14ebd8903d2ef944c273627d71ee25e6c984d489c3ef7618cb27977cb1a2bd7607d1177ca71cf6f36195ed7292df9f)
(pk 9 33 0xe121eb74dc2d7743d1b91bce8afdb2fba0ece21d5d2749d2c85dfc190768781ef1322760d2de37a6b938b4bd0516f9ec7b9657bc67c9d43d3e8dd8dd389c766455e22d0f814349d6d8b4e287a7c4ebf5b25af51ba7fe80fae5607199735c1cf66f0689d8c65c90697f273b94e22778b495d539cb7edb4bbe99cda4b268d258fbee948794216973883ed63b35deaa9771bba742197b3a8339febe68883e52f0981e199c5d33c4c51a9733a888df5c0ed3ef97d9b21e74d8df2276b8bdf43f7a9b0bc982eace53ec57e9cdee9b9e7951cafd27da91dfbb5b334d58f7f4e69ed6f95641bf4e4ce69928f0f09948ebd34204aad42fb79b9dcfc3098dbca7b2b994def35eec2574bcc132a851e93b6f17b88a44d76ab3cba61332bcc25a42682cf9a389a944eaebec790509c184d47fb0d853f3d6c73eede6c38925948b5cf3583e335296c2d9f2ef9556ce138b7d9da5e213bb2972afc0f558a3ce65136338be81e9753ee555fd947e9a7f5))
(br 56
(br 90
(pk 8 26 0x7d2940e971ba6cb772b18103fd3eab89dcb0446e1fc471e1ee7d74e3a7d767132a0c71d4877d72df634ebecce19a941264f10339f7e2fc0cbc72f15db499d3a8dcae2f5f8b3e6eac0b4b39608bcca04cd93606020cead6c8b274ae7d521c043676e014e81e8754edef3fa1eda9c20d9b52f449ae9daeeac0fa4b77a058bce4aed2b7db065069b0cf0ce78589dd91758d454a03c032de3ce067a59cd76535c0794e7ad8e57de053aa56d9bd362ea8bbe5b9f16fec05cb6335e0c3303d36a2bd619bc4ed21239c3497c643fd395ce5e0fd6ed7037b)
(pk 9 30 0xd202ded3b13af4ca9bbdaba32897da8fd4062f16bcd9cbd01a0f9e13ad8f736a525cf83352e1067995f53b79bd9a7ec650682d7e722f2c2054ed6f8676516a7633dd3619e412fae152890275c2f5eba81872b73604ba7cf447b73a95f7b67dc3c6bc3c675b27f4a94a5f5f7ca69729d3a20433b2b9cec834ae969b0cd3e32cebea943e32fd8fbcff37b3ef494a1ee54f26eac6d194a40612d841e20612eb00cbad870cd2de51e1e2d99e0fdec1f95f3b0a40c3f4f16d87b602008bdf69d0ccad45d298304bc52d8d7a651381f39a56f9cf5600c3aba87a8af461630fc3e654ec035b3dbc8a79e20f0e25cae983c834e9c88dce7ec5d2bcb7d0fa2bf788a6f52cb79b3d8063318512671b5674be5010bca5a45ac35ea6dc2f377d3fae6970825e407f4c5235dadd9175ecd7e51a6b4d1d86e99d3bcf3c9630b9694fbabbb))
(br 70
(br 170
(pk 6 14 0xc14bfe26cfe81a1eab169c97e0aa520e8945ecc38e0f53ea2f6c5141e0bbff2339eedab5c67b84f6c197)
(br 146
(pk 7 28 0x487ccae7f5130fc4e63b18ac65b669cceab35986053e963cc3b1a8e7347c0a268058edb73c0f2c0f25e94eb3e5183388fe2b01e655e18e0e4c9797e2bb8fa647f3882a69a0fe428efbd68be4caab50a7dc864af138d98fec63254e87ea55dce40da8989e2a22b399b0cf1ee27aef139328d3a3facaa8125389a639c479026773c77eab06ab1b328cd9f6eef95b)
(pk 9 34 0x7d30dc662d32b9cd30540f321f410faa5f28ec75dc1c33f2970c939134a750cb8a952d16f903639b6d06e69aee0e9713f1526cf73ac77e33ebab93d986e3c9f4ca0dc6cd129ac02bef522a399ecc3edb2690f07699f58e3c9ef8e1b1adec334a277bee190c83c4c0a9c9944cb2f5be5773898f454a13c633a8e895dc06dc5eb31c65a6757be4a2934d10373e20e1b3f853f4c4320131f11d40a84dea7b3693b9e506e75a24b87529f38cd38c772079f86cf997d7778bacea0f3a1c49c4c6513708cf13a25c62698aa3bc71d2891ecd9a94154ead80203faa5f2d87e8e14a5e89643e1dcf138f604d15dc4e0c62130098a0d3a19965e61f07f101e8cf90fa54b4de089f28689c9ac79fa4bbd9a1ee2bd53af139f82f9528fea38728ef07aaeb8ad143c0a37d2d7a0b5c109c192e26523373d3e3f9157d7887276ee26a5f1898f76638a5a7df5369d072b)))
(pk 8 25 0x7bf7df63acfb3597819f6679ae5d4ef2ee8e518370be8e7fad71ccf80edca831914ab605358c9c5f61ee1310bd0f51ea1caed648a8f72716a8a0c085ad9eeab7c2bc096dd33c825ae4da72d905b5338fbb9cf26b04a1e2375f75dcf6f8fadc6f83e3309cb6b8c70c4c8677a3e98f3cda013dcda37c3e311943d7ab74b130ceec19b9ea3060672c7b8136a1fca168080d06ea511f1be9632b736cf8750f53afd93cf70e9f179cf06fb0327c5ee48dc1f039644a7df52693bc6601de8d6e13086ddaa1e725be7d80ceba1fbc035844181d6a179df097daf57671cb0ad8fbfeda4dadda7c9e6780617b6cd8c303890e1721d2cb6e74d8bcc43eee7023ef31e7805364c313689f4ce79ee6d2bc5e7229c7bad947655757ad226f20f))))
(br 182
(br 63
(pk 8 20 0x14a312bcde5bf0f1c9f3d41ee773d2e2f0cd8db60cdcf3defcf6267cfd18e7b1b4315595e2bdee7b7db0c1e1c05f92ae5de21ee1d5776fa196ac7db77a09dec675f97b19d4ebe217d2188ac4f729368be1e5f83c3d83c1fe135de9ae07cfc181faadd318fafca5dadf1f7935237aefc4bfc33c684c71272a785ae55dd1c07271a04ee3b4ce57b0be69c455ac53d32bd4ae725c6993a949fe25d89ed95eb1c3c0e72b16b94af4af13f9cd73dc5d5e935aefba65376e79764cc75631bddbcd7c309db09eef67393c7f12bd7a5ec19e20a5f8b503b90b4ba78e33c637310781)
(pk 9 32 0xea0e78829ec152fc881e776ca5c87b6a3dcb98e97c151be110e73c153ad33ae300989e2e473179820513ba64edd8d3970ba73179cebb0f7a5e8f8062c6d93931f881f91c75f9ecc1f13ddae590b7d044e090bef19715804140fb68b16fe31be63805c8c4730f8bcb42df2d78fd2f5e278b9e06879958caf509ee708be090bcebe24c13f1fa7acd7bd27833a97b76ce3a913dc79bd9f16fb9eb13c95d2e8d3dc5be0afb338c5762b397c8df0187c5e39866469acc737be45b30650877ca5cde4f60a34c773dacce820cc89cf5dcd3b67a5f31c2d55d1dcf7111cd621e9163bba8280348762fb1f2dc830e8a80bae2739e84345ac41e904f717408828313577554ce398666389c3e4f389ef0f08add99cf7790c45fbd0c43316fd05fe507774c0f2c83d7d468161aec06398df16a0dcd338ac3e87814e5ae4c37de9163311728b4b2dabe576d73c848af34d2edabd67118964c700c3d7799caef9159c8df0f9b4730cc2c05eb80ed3be7abef3a96b0c0f7601f696f8daf681006f65f2f60cf2e50095814cee17d9f5221f7e7b3395c3e2d7282cda9fa5))
(br 189
(pk 8 29 0x2d55d20ba75882c4cf28d0e2b388150f6d48b2f4b9ac2b85eb3555a44e59134b1a78dc385f160b0161e3c83cbd127f944579e16fd11993f3617c070b4b8bce473b70c45ebd2dffa3dbe71fb41e33cae33cb7d8b7df6af5d8af9706983caf7df3e79090be072434dc4f46f49f879442c3b9588b9f16a5b685744a4ee403ef4bcb18302897a209267de8b35904476bb74e398c287aba2f3902b6b6e338ee69cb626054185a8cdca4b51fa3cf3fa93a6dc18bbe7debb426f2638dc962f80f522df8b02be8770ce4cd609db5d92e332df295e9cb6b36637dab20c334edf869c9c122d0ae5cf82f5fef7a74eb208d64b098dcbd9f0ef429b27e1e6d7e822a17d5ea767c4734b3a0dd62769956f9da77195ec67793b406fbc9f5a2de6dafc05399fa5)
(pk 8 32 0x2f6dc1ef5825865785f36b95762687aee2b4b85be4ebd9d96c27fa7b9d40f1989ddbc1982319b8ae13932f4c537032c8d727f9107d52efa5a0196cde63cd817d36093681b945a975d96f81ef90efd50f2c89c0a5e4595e092dbe45e6d0cd06878592e8b2d838be370c418fd5798e5734d50b0c16bba43769f5045bf0f03ecf03c73038c5f62cfa7d17c9cfb7780776d73b5f56c20f5090ee5e02cd90f7df58753fecf22a4870607078df4bbe48b0543d377b4405a5)))))))
(br 121
(br 161
(br 101
(pk 4 12 0xd79f35ded8cb6e9abf94b385dfefa2f)
(br 115
(pk 8 24 0x3cc526f7b764c3578bd529e4be1ddf70a747334d4718b4966bb199f021da05df35bebfd7a6752c3135c707e0d46e773b4f345af4f23bbbf3e26bedc2ff61aec9fd4ff70814b2db2bd7a4f4fa7404d38f7da3b8c719169f1eea594631f799ee3b9f6ca18dd93d3762189ef2cfbdf57602db1aea63772295d9ee57b6d7ac617619d62c8b6b7fa6ca32cfff903fd13e637b877d61a5bcf349f0dece0733b8f2c9f790c3126187fcd03fde18965fedbd71163f7a0f95fcc2cf1922cc4b083f6f3fda4f862324e87fbcf2e4322b7522c7e4d3cc1f987e83e1f9c3e68ddb62f7d390d27ccebb7de30fd9f69e9b8f)
(pk 9 27 0x28a2c730728ce96ee18d574cff6237edae75a8e2ed5c7e4fd2766fe3de31750f3dcde964b3a7ae65709ee5b2c275513eff707f1ee99ee8937a5dd9160e3ad6ca3c2e99bd07da9b1e6f633adc68ce0669fbe7c02d14fd8819ef61d4877fa6b8bb86459172c088d51bd3297867036d0ee2e17aa5d9d2c37d4cd126f70e34694b8516c3378ee6d391ef0fd12bb1751c2e9f54b0d765b7b8321db66f0b9787d2f5226a5b1a7c0c2efd9a5f60317b29d42f6205fe99d3ebd7d80efe234f787c78528b619c43a3d62046d9a60d16dec2dea69c382a9d11a1c14040dfa07573a9ef2c8d268df7c8bd52e12f3eca7fc8f724faece45eca7fa5e3a2f21ff7a7dfda458f73e4d6bc597ed8ceb3ef48bd9f638793c579638e59a75f7a2199d7e2f4b37ac6ecfb0309dee277ffe9f78602521731)))
(br 105
(pk 8 31 0x6322ce58e6df2db13bec4c4bc12fbcbbe4ae4c5efa09f0871ae4f9a03b4fd4e18d018343796af2b98936d7b10496113c629b7513b4afce407da6b74c7bff921916737c9dbd457b4d13afdfe3de2e9d5ae30b6a8d0776825c84da62995ec42993d0c23bce21936d6e9bb2a4b1bb0cf13dcdfcd2fa072d04ac5365309b4c18adf570a7fc73070f1c39fc71758260a6cd6bb7fed85781b8a592efebfc31c2eba4f77935cb227a979afe69aa9decfffba214a9b38a6c3693c89d7f56e5)
(br 98
(pk 9 35 0x6797381c3ca218ba7bc4d06e3b83d38eb11cc89bde7ce4f175d36947ac4e23276fa2d0623ac24b0309cf8116131cbfa01bf368247f808c8e613fdfce6d0f84e9e7355e4b7ba2da4b69fbd023fe276d5a49e8951dd3478141a7c5ab15246f86e504c896c6b239eed216c79b5e684c065d0232c9b8e2080cb66f847a6ec82414e29efad9a65c0620c7805bd7a14e97fa29bf791e4b362135709e18f246e97262d2de098246f2e9b9c93d8caffe4bbeb9dc6888dd6ed28f54e89139f664b6b6d5fe4bb6b8271c64e2077273f4c01e77fb496ef43e4b6db678ee2396ce4af1bebd9f1692e0dcace304e344ae32bdf904ded44e2b1619bcd65b0fa0dfebfed12e3defaa2ed7dee9d1e4e6c0531b934b2744814789a30ba6bfbb0c1bb34f47ec4eac56f7a2e9f57a59208168b6c11bd7dc67bb496c068f28c5aedca1cd12638e184403166589f9c2344b6d2bb47b958604149dd3adb7df38b5caff45b0cac9d5880899900c48ff2bbef46eb7394e89a0b15b6db3d2d8c4f9dca8f16a2ce7fb6703b18f98d1bbfc162b5b98c0cdba631983465d6e9b0f95c7372a0dfe67ed5318c4e0502bd7fb6c035ef39adcafb3cafdf29fab)
(br 182
(pk 9 27 0x13eca0143ded76f5887aec9abcf5d58db26a6f931f884dee3b49abb2e01fa16b1bec18bcf2bf5e863bb594f7209e5eb41ff8ff3fe1e2f75637ca75cd1945d0489a7fb4ef4c3831efa637c8a2c4c7f16f3836ae103ce4e055894c6fbb43ec37d3c90f6cf6731c0a1f073c9c9505cd5be72f937dc5e577514d0f3d9e43e6cfe4a0e2b93ca73bc4e05aaba2f078e615be72fbef469f690f8bff04eed02fa37c3e399319db4265300debef0f8ef0619d3ddbca2d1f2bd6d4560519faadf0c4441a72f61303015e4592bcc76b834dadafd098141b0cd7e59f1ce37bd8136a0c01ff795d8b53f7ea47ffd1d97de57814d672b7d56f16dac5d316f8610bb1adb0737bda8e7227ce535d9773a1384fb62dfffed0241fd9e417ff89ca67fc7a1e7b35d6113d5e26ba62df1dcf65758a2c3e83523df89c2123fcc59c3099e244fa39aeda74dbc6d9d3caeef4272d14bb576d7072ee8efb179ef941efa937281e811ed64da579c82d407e877f92eef57f3e47)
(pk 9 34 0xed4796e9717be93c98de05eabb764fa029702bab67ba68be739c7e73877a2067d02fc91629fd83008effe28937644714fb5d30ff0c0b7e95c4717d12880baadc77057f8c26d79d5e1c726d0c6143c29d17bb48c63402bebb271d7639a9bfc02b7f5c015bf7e115058fe8d05456b77f8e6a73613c4c45ce05d917a0cb2ce458af02fabbd7e3b8bcf746bc8314f3dcff278163c23e603735160916fbc8d9f450f1f87753468f3769bbd062eda28d2993d6c796d098b7d0f11ddeba70f7f663d2efa032da909dd8bc675336aba14de93dd90540aed7dff23e7413cf85f7aaebebfe5afc2f9b1dbd4af31cb209d6fc3d3a974b1794c23e5bb50f5be9b04c5be57e5a11e39bea8ef5ababf2993a94e94e29a1e0a70f7cadf4dafdd9526d04bf7e9a1d56f99e7c610b66d1abf7f8675bf7aec91c27b626dedf5f20eea9fc64f823dea97923c5e6b5e91e4effab31c1bec7c115beb7134678dd368d76a0dd97daac4ece7573c9449bb4cea5e6138d789b53ae22df5ea6f198e7ce736a59cb1fee5ed1ec47d53e5)))))
(br 115
(br 105
(br 155
(pk 8 27 0x8f15761dd4374dbfc58aba98d6edf769dabb74f9a1dbe33c31aca6ce7988e6774cea337b118333bbffe4e19674d2d5e3d823e686633cc5c95ce2fae987b96e12ba6ffd7e0c439c4ae9baeef90fd0fa10c472cefbd6c87b7f499d865357e1faed12a3f50c76119c6218f09bfbe7de310c5cbd61fabae15dabc724122cb536055891662715301cee8b33f6a97d2cdf87e274b29a198145362dcd0b5192ecef9175b3d24b314afc5a056cf49339667203bff6da298aa06e69a9e4b7de6b5dbc9eb03be9ece24f02aee6c945d527d5376a2b6c1865bb516ff60ab91bb386b450f24ff3e9c4aedb3b99ca6c67085979b68bf229b85d957915e5ee33867523ee03b7d79b9af6398b6c202ccf36576e9bb277ddc2535628a33bdcc333a98f69e798f)
(pk 9 33 0x1df52291aee4f73db689dae2d618e61e8da6f88eddda8a8374861c8bec8c46d4f4dbe47b9ca2c3e3b8b55c509ee1c9eff4d829fed7c72452164591ed82bc58387c7f8745a6f181eeef992ae904aaba8361fa4f903a293c9bf905ba9055d0fa3e7839c7cf971b46d3dc3e486c3189c5f6d3fe4f92294103b913b1bafd116ae22d5dae7d4fc322e1e9713fe5d4ce413cc783e15c5a8774df2498dc5e07ea70f3c673cac5d3c650c3b8b5cf632fbb4bafd0f6f356a5ca39ee7b7c043154d317b19c74218e679754dcaf13b0c9e8f1ddb6ec943d705abb2c4f2dd86f61edad07637dc76d8d2e3c783e0f0f20aec0eb769c4f7108deeda47a4bed76879782796e473368a9724a5fc8721d8fef1ec8f1e516ae9c58dc7ff1b67fc5dd216c534e6d5c89cae463a7d223937144e8b2334e967251e21ed8e7ffa59ca289c38292c9dd10c5d1393db7eb457b8b17b83a2b6fd199f49f561ee97f464e20b0c719ff6efbc52827261a78a79a31948c8e6db2e9c3d37dd15b561f645bffa2a7fabafdb62d53))
(br 161
(br 159
(pk 9 25 0x2b274c4292b2221b2b1c566478cdb15a86ddf21daa13dce24456a3b1d8239b6c8cc92d47f30bf322b4ea2c8d8ed37792c56e9d45f79dc2bc0ad37692ded77d4671908d4b2d40afddc262ead29e0afb51ed24627df8d3522d5d9c4770d3b45afbdd62852876791132b4de64f5097ef70c9d6f332b49e4ceefa5f7b0df115ba2e3d2c528c7b3b4afd9e56121f699113b8bf7b02aaf231dd1679078d34bebbc5632beceedd943b1dd17da4f7992d48b0d4eb18ac472c216c86227b994ed766ed1e83b8b3e0b7ffe8f72915e6cf7bf65a1a840688f4d50d1c0d3db2844cf3613df98f69e63ff0370c3bdd88dc561a7127c7a6bb4bc834c899891ec5a46bb5b8e38d428a8b6da5a87bbd93fbe30c7722716dbbe4f0291f3c3bcb047fdf7fdf58a5cf01d4bbe1f8df5dd1cc73b39f2c52f2487e679a799c11dcef0a4893dd429c34314697cf08e33b629cf1881bdbf7beebb9)
(br 166
(pk 9 28 0xe9df61accf16f61adec88f66f6523e24e9cf6f23491579f77a327dd1c8ddc8ca7b6d1f7a70c8bd842bf7ca53c65bb07ce50d9d636911ccedf2b9c41527bee8445f7c9e237d9851d4ab56db5b1c51afb47daed123eed116a5b58c7dec23275ab95e7286c4785f78475c13a947a2c734eb6cd69676e350afb323dc93fae4647dd8a4cada5b983768f3ac65127137a86f41497cf067aed1f7a03d7b143f06601ff6d37a67f3045c7ed09c6d6f5da9d231be3fbf6671509a7a55cb70156bd26f197b22bccae90df63cc7ac55e3db6c8d62e15d9e658bd8f72456d0fbec67398677a71054aea9c5a0f4bde9c8c89323c918b6893f0f2f7be2379a2a4f911eefc74e33e7d6e90c59eae5787e8788f69162c3de91efcd2ce46444f287c78e5f6234222a8b479e742bf1bee4fdfadc6f95ec3ed225e4dfc2a405a9cc7ac686c533c76714c78e63728f76118a33bf7450ef378a3b4a3f5dd395e2398a9dbed0cae365e5b097bc2154aff634fbe35bdb286367a3b4a434b3b7d8683b0e68f7ad84d6573d8145aa9c3ebf77d1ee111e787)
(br 173
(pk 9 28 0x674c37f4551b31cd21adc330f8c6771561e7df9339a4390f8b17b046bedaee055fa2d5cf9a20360aadc0f5546e32c16990f15f5eef15dae3bcb1e4fa776d0bcb3554573a7cb90c4ce7b3ddeb3c80ef7a4f93b9b6fb681cac312f15e2d197798cdab70fa3703687b04f92f3b85fb62bd8e8865a6328701f1b39552ce743b865b62cfb08a8b19bcaf76b5defeb0c41c796d46e20c22d0edb1dd3a1f11979668f0c2ae0510f4b30fd0391c6e4368dcaff62c4660f47662d2ba7488ae79709eed741b9b5f7f781e88962d4da1f4588b1c059b25f3e0ec7221be9d7e333e9dd770f93cbb91166745211dac59cb2d23a1bb587c47598ce9ad19fef08ec3e106622fb4719c9add716a290cb97dbc9e67b87c774e8cbf27d8cd4219d4bcb69f61f7d0f1c7dc3679db13c6d67e78199c81cca759dcf7dee16d8ef8c2f9b318666d05bd)
(br 180
(br 61
(pk 7 32 0xfdd1f7a17dbe7107aa2ce07d9f9a1fa90ccaf6182d65b4adc0a33a5edbb2fae12f7ec2cd9c3fc6d722fccc696bb6b9b5471918f7a727d829c519d3bb26d2bdb663d20570be91bdc13ab8d3e30cce4da333a28edaa138e57a1b19dee4d6a3713b48cee4732c8de746758e37d5156adb028338f1b47e39bb01f141ffdbd6ca61a2fb4c314adc0430fd459c893a3946fbcf)
(br 89
(pk 7 22 0x79391f1cced055bcfb0c79fab16da751b9be9658516e6887bd9a694d6dac586a243e5a84f21be7345a1f16ae38f3f474e13997d50b0ca6994d9e33537a1cf3473daf34b34d3cbefeeb6402a5b9b3efa32bcabc0b5969ad1c27b98b5c7bb4d0fde633c79fb2beecbd29e797a16cf88c5)
(pk 9 30 0x2714b0595d91896101a329cd5aafe8e33ecf76586571882bfb8cf307cc799d1a72748ec1e2f54e922bdc525a11a7ccbf60785aa84620a03c87a91f80fdb1b7e8da2267c625f6dd73c8476f70fc0aa26b8f7792ebb33e195b87c1a0aa8d88dbd3beb6c315ea31c9ee39b6df4dab7e685b3a1e628b4dae9c8c6286dcd2bc6639af2450cc4ee9ef5b721914da2b5106a3705453ba70ccb22387e278b28f9836bcb9af7c322a432f5ee02eb8648a88dbf5e6ae290fe84368681e8b0f8cf515e806e29c456d5d87c3f5b8153aeccf890dc81eec9885314af4e87ec48a4439a758679458cc11c473ea4a69e63314e3987d5abef6d87e07a434e9e4455fec11eec9f2ec677a71c3f0c4335788a37d20c489f622b17de05d245d7c7c239af27d9899cdac31962b6d3ac6f623089ecdb3e79632c59d172c6d91cc3f636b9aee4c1b735fef35da47befb316ccae89050d3c56b817619f6d84f3a697b806e7d6ef66d28e185d67ed182f338a32c2056da0ddcd6195da431961fbbe87a43633d8cfda22fbcf)))
(pk 8 26 0x513c89bfabd17b9138b4ae1387db3cee3905275ecaf3ef9bb49b5ec593c37cbdbb394525ab9a1f2c99ce6cd88cf9f661f353b1be333944965f7aec4e8b1e5781999e960fc4bc917da61a7a8e3cb29f52f5c79c661a2fcce6a758657bcc199ddf45a8b4b238e5aefbd868b3da3187cd76994fb1e1f43b7ac3f79f3c4622dbe3d9f6c23ede760aa5f695083bd129c8476b852a27733a7d3b1e395b86a2da1a29888b6b117b23c73f2de35d5497c47b71b8dbc17b8336dc3c734723c27056d4058794d03dcf27dee9d3688afce58c8d4732d3)))))
(br 91
(br 159
(pk 8 25 0xb48c09d1989d35865a2eaf53cca0c93bcf5e995cb38e7d67bb49da74d3f18a49ebbd73c829ac33dcb0ab557b04b56b49e2927299dbee788e4c11dbbb53a417de7cd93618eb8ba6b29af5aecdeed3cb884e3c73f61b75b7fa9cf7e7253ed39d95d33dce79306267dd8a5adae39fb71a3c174edbf18d979eda9914a9b5d1efa2b0c7336e271de16add4325e892f3613de9b097b12d716df8f35aeddae216bb55e1759c888201faa372c2a2078b1583505b511c9e9b43c2763b5d7a4782727126f1bef993a138f7aad4eb195ee9939f)
(br 145
(pk 7 25 0x6309c3c2f5758d3b7a4ebeb6c5bce3ef1fea4dc789717917d89c56878b44f042dd73adf917da14a779d9c45f517af44ed9e1f4eb9c5a311131bef769dbece1169cb1bf08ac9b6e41f262378b9b15fed1275b4de891743bef2bcca52b17d2759dd3b5dd30fb6d1661fda3dda2d132f7199)
(br 166
(pk 9 29 0x1b3d9d37bd6d97afb03a5c976746e7a1e4f134115fd31496944332bb48336b36bc9f6b08f31e7091c079b718824457155a21d82878acbd0cf19c8e61ec39790773a292d34dd8ca8c8b26459ec2cdae7adc7c460cd9d8dce0ccceca11573d98de4c8974f29ed1f782ae8c99c673903de60a8b4aed214f3c7d5d08ec44614dd5d16a08e7b43947970387adb22d1a3c4d0f07f19382b990f82a0bc150b4a254dc5e2789d18338784777b6ed2f71fc82bc7c1f07aedd3a2c68b19bf51c552ec3bd16d84dee995e69a1dc2329119e0a9ec9e15dbd5fb188e8b0fe67de53ac4399308a855c0fe511f5b9ec389aa4169d6319ed0ca3c733d93cce9d6332fd8fbc3a758dda6722ba48f295081b33bef43ddaa29bb484f7ff270b4a39f05aa5f616a311c19b59b57ae7fd03b197abf07eb811dbcae4f891336a2d8c8c6fd230bf77dbe45ed75fbcdda29ca30f71)
(br 89
(pk 6 17 0x291f08bcde80fdb131062cfb270e83b1cbc88ed5a8446690d3a8b15bee7cbde98a7e9444e5141278e683b6961a7487c5b6caf2d1e6edae519b)
(br 201
(pk 7 26 0xfba2358f8352e8b6cf4fa1f44af2373819deb681fbd06b6cb257a7f1857a20f0540d28a31787dcbb476ff3c725a321df203f5c07a25eb5c8c7331d3a9b8adf33e337e36a7d458ce236b58cac5f3f4db9b)
(br 208
(pk 8 24 0x17e5719386dc3a5d374e9c5ae3c9ee55aaed2f3414f9c33a1dcf2b30c6fcb0a6ed773cbf2ce891de59a2a6bcb8725c368833ae79610e97d2e07bf32aaa8d1ef4d714373cf0bcc0da8a6e0f48c1aaaa371cc5a975bb90aeaaa1e1d1b834ce9d38adc4ea2dcf5f965f77a9f32d710f10dabde875dff6f82a70e3121decdc4c5e87436ae8e60a87dc97e732e464e6b8580f6dfc8f3113ca75d31cd177aed1682d7e9f7b)
(br 215
(pk 7 23 0x35de64639de8ad0f3ca7d0ec4c9ebf3043ba64554763bd23288f8ac2edf97bae877c24fa1e264f1589d6ed70b1e5869d5889b9dcf3dc9e2b17afdb4151044e87cb82fa3da5fb5d6ebdf935c3cd10cefc151cdcf159c53a8b17969453ef327b19b465f3f423db9b1764e69a76fb6c9a76bbd5ad45a1ed25787d62db7693de62d7ca6dcf67)
(br 229
(pk 7 25 0x7ef43135cccae16a2f1ccce84e7bcd68628c3eaa83fd0dc70ced5a19d5e883e32608c93cf93ea2f37a20dfbb4150e4fb6f5c19fc8a20efb1145f0b5c2c2f4f968a5cef3286e2aa75f793d6223f4db9b2893)
(br 222
(pk 7 23 0xfb4afc38aea5a5622bd16d917ceaa872a7ec38e10e333393ef42f0b31c3c0fae60b5cbfa20a9ca6e0ccc9944c8acf9447f2bb5cb42d5fc6e73866a26bfa45becd8650e9b05b89aebff9)
(br 236
(pk 7 19 0x318a3c270b18f9664e8bdc4e1460f5550e878acdbb725c221efc1f339c5f7afe376b9ae4f36fc97e570ebde1306aa63a751b834569b89a7226455f33e6319f6e6ca251234483d60aaa974e8bc39c8ac734dc97b74d8af16712d)
(br 243
(pk 6 19 0x28cb8d9ee7b84cce8ba4ea338de83d554bd1f1cc6e46e5a1c72bdbf6b8693c94bcf84c70e2690df7a1da6eb12c26bfa105164ede88eff84157d33cf9b61f03dda6d7d4ffc9ae8b9b)
(br 257
(pk 7 19 0xbf4fa2dae2746b1f0ef9bd159b6510ee44ff0af466bbc0f2f9121f7cb8a8c58c8c15608344c16667c165bdf81b5deab41eaaa46c106898ad445e5db5c4cda9ff987863f47d05b04151150aee14dbbe8bd7edb87f0b9dcf389693e23db9b)
(br 264
(pk 8 21 0x3ee75b83d46e19aba0a8e6593bee87afcbb4dc41a2b71af19768c57ed38637db237392badcb4d79b36fe81fa247f2639f0415e3de876b8330b43c9df592e9e70c6e26236bcf947e5f4db9b76f98c35de85f3a51721df2d735c1e1e3cb5c336d1307d9c1fed10f0ef336b0c64ceb776919688c3e41033e1bd7999c4d8e7c677ccd81fefde60de83c59a216a8b13f6c4dcf15f196ebd6da336e10d77859bd54e9bb5d4310f5ea5cb1c13da6e2f0e330afb68a97e1e81e3735e6c9b6bfd7cf15)
(pk 9 29 0xbd0af7b2e6d16a1e0339776eddf9c46b38b5fdceac4e7672c919c46bc635b1574c6223bb096ad63336d447c526df0bcde8b4efb8e30f0ee57bf08fae1c1f139b2891866e774ca40f4d9b4b0a6ff203d82bd9f1b77abc705b0cf246d7158bc82066d70ed60a8e119cb9ae9e514ffc8d7510e8b7cdf8988287b68339b76f86b3b7c3fd17aa4410fa758c4de479db09d6a5ef39b6bd1981dae8b5105b0dda4f1343cdbdb2295b7c0f218d7477e6251634f9476bedac5f2ad433fb10fdb2d13faf3673a89645a9bfbb088cf23907e7555388d60ccc4f250d7e715b966bc7bd338f30f0620fc61c19fcb5c524cc6d70cd1b9c44e4628ed6ce7bbe5b4d70f898ac1995ebf0fb6c96df56a268798b19196135db4cf3e516b919c53a6711bccb099f6cb4dbfa18cd80e9f1f608cf6fde13b5d16e994bb4da714f93ea2c11caba5ce2d727c3fabaa728645556aaa5981991f098ee7a6ea2454d7829735dc48bbb3bd35de6221989a2cbc722f8dc3945ae972ba2ce25a7debdfa33a2c466c133cedfcf15))))))))))))))
(br 175
(br 111
(pk 7 22 0x12c3de80be9851b89adb55baa7c26abc1980bd833a2e99c8737a198e689474a7db6ea3db7aad9c17aa7d6f73688e9de9f74d44e53b2bf84578e257449bc05567bb3a766dc62931bdf5c2efd944679f36a5dd80174d44a5ddf7d3b11d3e6d633dce69ee023b866c7c2d233bd93)
(pk 9 26 0x66449cfeea128e4c678af7b874db6c9dd58340e26e79dfab0239133dfa68caa39b2079d14af4e52c0f55d43c645e722754e9b6083466e713279eef6194339d2f5ee19f0861f93c4c6b7b039acb29d0f87a4e9ee7cffdb5593b364d86875aad76c33dd5e81b9ec4ebd7de6b02473ef0f6d6d21cf707e047befaadcf0043d4f936f07017b6d5440f0f7cb9e4f11bb3f7c5e2befc4d7613e109d597603eac4d076279f3fe75367c93e1a5703bfe8aa72adbd3a7fb58a55e5f727cc9b65e2fb8ccab29c9f96e41be330cce8af8437ca6c33fe4eb8b6a4e94a2d3c0e69cb0117de988e7ac438b536271cd1dd340e1a43cffe68b453366f0fcd34c4e70f47f8b79d76472adcd0fd767babd7e9fd77ac2bff87c0a39752ba1665a22dc1f08651271c205a2db6ba375b98e5ea7e90caea1c0fc642194b05b69df93ccbc8431f97a4f879624c1e8267beb3ff603352cef93d93c630e9b9a1b8ca10df37a7b8aeb3ff8ced70f4c616054b8bcff576591736bf6d0095d7e9f13a0ec2dab4b0cdb6558f9b736016f7536fd))
(br 182
(br 63
(pk 8 25 0x1cb6c66ea185488ab93dd5b6d715e5c0aab287ec7b9adaeab6dfc86fba9fbd8cd73fc3aad160792182afdd43ba432701e19c2180f7f97b6d9458913ffefe82d5d5b6530fce9d4ce6370b0deee99bd475093a7fa85b6b76b89d5c9e628431b62c0a0c4c3f79c07889ce62c6878e76d531efe87db64d0f707b1bcde8c6a6db5d937695651c275276fde7683cf6ab574afea5fd880f29cbb558620fbd09e31c8b58e55bdcc6bf75d79f1c89b67abad718bfd8ce72984f1b85b8d7aff7caec89fe63b187a13633b54e74229d1dcc60b535ba2c65bd13c149dbf11bb1c9cbd521ee45ac227dc1e74ca7e8ed52ef91532aece55685a95ed71a7bd2f6acce059f0219ec619f3a1fb044c224e3885423fe630515ff26d0f95c5e77dc2e68bcae1f13fbcf)
(br 77
(pk 9 30 0x8b3c99c74e1c7de19b3c9e18fc87d9c0a74c46bbfe0702f50899dc715d2ff78e9d88732271df783c4860f1c6716279d4662308674c4f31fa479ee33984f69deeafb5dbc83301e44f2bf7d26861459c5f23dee9a2187c0431cc0f6bbb2fb23d640afbdf49ef5da265e9160abd1f70ba68dc4c1ab73919fb4476ae8318f2b9ee13ed8b02938335904e7b93c0b1ee187826627911454139cc7ed4361ea87844993fc8317b3dc9ea3835f23dde45d574560f13cceda029c9b55d1cf5c0ff4eb7f3e19c6b3e41c8b5c0a2d405b123fa67d26942db7ada89bb79ce680fd49f8b2711f0f3990db938a373695c8b79112bdf57e9717b9dfe5a00e44d671d0867102bede97a4fc334c5a6287b6aeaa39eddbcf1173e720ee72caad57456b70cce27b8157ee7a5c2c078a6d9e4122e9c1ec1ed31a6a6fbc8223769933863c4fe79d3b38e4c7b467bb2ba8dc6719dcb1c4f410fc1ffcff7910427eabf076b8e663a2db5068c5fe05343b71af6ee5d388238e0f9f107ef08bc9da579a7459c49968e7dfbffe81)
(pk 8 24 0x1f7f95edb6351dce113d8cc0f133dc6fbdd8bdef9889f1f2f6edfe7bb4c9f0d3311982827699beeb173b6d8c7bffeb8737a7b9739ae75327c73c39c53ebb13be4f7bd671cf7a07c58e79ed3a8b3dcc6fcbd0cd8cdb2e40abf4587ea399cf7132f22c44b48b7cf693e2de7ce229d757abf31174578ba0f4f76ba3c9f74ded3b79c381d3eb6f8626333d6113ec66793a9f26e12c2d74b530fd64f8fc673ee3dc8931ef96ed65bb9e65ff1761de4ff4cc876caa39a1933beeb14cbaa13fc0f6189bd82eb2898c25799da1a66a3a9a2995fc2440896b1f3c4fe81)))
(br 189
(br 77
(pk 9 30 0x3e5f78fbd4233f43747beb495df34b3dc620b51676a4422674fbd3ac5ffba71f72d4fa7b98ef239b6a6d339a60e331f7fd2b931d416af25e2774e0f5556d50f1302be41e4b0b3e94d7f6e0d3758f23fbeda9d7e47dfdadaf4e597d5f9391e0e57afdf7814666d42d462f94b2bf840743e3d16bbafdd40a0f1d556d6f67c5bcb5e8264ff49a25bdbe6d10dc766ae8ee596d5f798e13e4df7f5188fb3f1edabb259069392ec4977e23b35a5c5ef915fff1b9da8dc184e9a0a593ac5a5aedb53936cf938b2452e75fabf17bfcb435f5104ce610e33939ee0d7c82c0a975fc360fbc7f089f0f4703dd8a19f27d5ff6ed04e2d38c36bf7d2204f7abbcf8bce25dd5df2970cc57fdda8d7eb11fd53c9de2b984828b7dea64baba571dbd76a11c3c73ac59b52f2c9dfbf02877fbe65eafb37caeefa8b17cb1dbe4b1dc2282da8ce9e6113e8edda051e58e8b7dffe7999c9896ce6d47f3ee6fb97eb21dd621e84fea10c677d8b1743137cfa63fd87dfb4e134d1e22f2458821deb5dcf670dfcfc6e4b9eca60b26d11467c4c8dd4c8b6b08facdabd9b01c88831e47f5059edd3bb537cf)
(pk 8 28 0xb4ac9f503a9a419663966715dc69ca6ffb7ea8f154826b73d76da966ff72512f2b5bf2b5f9104635d2eeacf99b2ad372edb23df29f7f96c94d50905b77a512cfef45826a2eff503cb0afdcf4db6dfebd09e94cdd97de23aedfba2e8e63134fbdc458c73945c3b178671eb123dee69593af9947ef8824d5623c9cd98edceaab9f28e26eb5d9d79ece1327e7414399f3dca6699b7985e4c3067d371e53677f9e6d66d4d74773fb42766c59198f7447b2d189173c2f20deb6c057aa3e584dee16b6c0ac6ab17483fff4199a6260cd5ebb08d1db56327ead7e11bd2ed9c27eb2f58dee33bd97a5dcfa375fb979))
(pk 8 29 0x7d88ebb74da4eb3b4a714d3df4610619d9d602fdd9cfba13efbe6f44cb808bd7e01a26395dc958ec53b437d11d5d2d97ada5df36bec199358910eb17ff9a6267f8585ea6d27fe86fdd1ba6c276e5bc596e04c41cbd11cf9310725d6789a9b1f247e9f408997bf7a2dda08a08fe2393d7e6d2cf76c6e33d084e0ea28b33c3dee19d5c5336b7b5d1fc5e699bdfb9b56fae3fd453bceb44984de2638e57c797ba48ffdd7ed7017913d76677eeff1e66f22fb2cf33c7b4b5c1cfba153426fabf17babf7185cd58a6c1153a24f0c2ce38eae2bbf45e5711d45cebb33de9df19863161359e735e4fabd5784467bd7d2094c0a0ce6daeb12f5e43f6b0bc1d42da36a33fb65)))))))
(br 113
(br 105
(pk 5 15 0x2c8192629edca8da4d38c4dda8f188c331631dda5aefdc8f8a1f9ccd9259de64f)
(br 159
(pk 9 27 0x9e0f02e88e6218de95fcee53cbb5768d234444d7a6991bdf44a1d8d929b5613e101e0637af718bd6f670d3bd1cc0f76aeccea45f87fdc07a7994b07b183bc23fd40dcb09e52ce2653da5da431d70f2964c0c136f3cbfdd961ac59dca13bab31019e5ac9e0d7cef62738ee52db5c06675213f5de3764b80f7899bd19fcc78a79ec6703754183be9a69f5c9576ea3bd62996792af495776f3fdd198c6781efb247d8d07a6b51d6252d727a3d863980c8dff709b7bb40f59c453aff1f75ecd816a7bd9bc8c62a4e39c51282f955a757adb15863bdf8a6d6e384de8c98637609f668e3a72d78b6caf4474484c67dd9774741918f17b49419198870b2f64dcdd218c83e32ece2fa6f6b96c45258de4ce38a5c4f276358a66e109ff726d6da49ba398c8ef5937ae793193338ea46ec2241f3878c63f75fd1cca8c475bb498949ed62d77ad86bbe53ef43dd52e2784fe68221e46ecbfb76344b4a6ce3da192ef6b8344416ab57a59988a5e5e605b3bb5cc5)
(pk 9 34 0xf27fc1a74e39ca5df2052bdd5827894c92fc1e274b1252c38acae0b17babea7625b5ca515b0bc89de6fbdec0a9712d1ac6630618b5be48a9e03c5ae9bfd3b2d95e96976b916481b9518b7962383260c7e80dda528201e8a23270622da23136735cb23981e2f41d88e87a767169034e53b7b21e8a678a635f3762bd8cd6db1f4d88b1e33cc5869d93ce447fa17eb9af7ed238ad90e5bf9a7d29c1574d11fee11cd82b95fe9774d1a672b89d7607838c9e5d6ac0cc71dec0df50f6951d860bfc5fe4e9951c82598661e1f07f19fe37fe9cec6576ed62d351ed722a7a6c279931d36ff5b95e59b1a3c1457f908d3d48b0be537618a74795664a4898661f8bfded066223076373ba9b4e3a0de634da3867fcb488a1d4a3c73861f957ae0778b864431f3905c35d25ab5d36057fa25a4f68f0fb0e5c1e37cb15687966aa87757c83e3246e6a764fbb4da5ca52d9c0e4696ae88bcdc20333ac63524708725e9d4dcf6b70e922de3195198e1e75fad77cc54eda408e97b5711ff88a0f74d8756696bf340787c6525760f99f1e0cb77148d1ef9637fb388cd37667965d96e6796065d976062ea253ac66729ae18d79bd)))
(br 90
(pk 0 0 0x0)
(br 105
(pk 8 34 0x30daea3a2199c7bc773958949ee296d0b2f71f8c3fae12bd8dcd03007af766303e29e297d4e138634e4a467aecd209ea0268e5237f09323576d646819d903e28ceecac406ff2934dcd04a589bde8a2ba6266758814e3a2d2dcd77cf6ff7d1be37a0e9395fc776c21f9ac920903df2890fccea3ac5470c0601a91fea5f27b04a1e26eac68a676d558cc395dd11be057f8ee96ab11b87e31e25833ead70936eecf701ebdc771ef13416596d2ec0c7bc51b4a499b71e0effe17fcd5d2bc94d36fb)
(br 111
(br 125
(br 151
(pk 9 32 0xab6d94e39b4947bd516322b95f8bd521574f53ab4af63c8f3ad150c5ea881aaf9a692632be381f8b7e8787ec6754534c3c8b076ad5b66d34a946c1195fc2cdf948e6e6aac6ca5f15b678df369d71eb8461a2b46e32b7fdc1968ebb9238afdd78e8dc7b7efee6aec44da5fbd994beccf66d9b929ee062fc2cc7449ee6d1fcaec155516321eb6c88ec76f9cd56db5b8ee9b87e2b39ae863575951c0436b98efd551ee89665b15f84e12d88ed2f9ef048f4e157d208ecbd499baafc1b318a566def487f88035919555d96d5d398ec65ebdd7f1642cb69ccf70fd8c47d700d7abfa1e32c3ab47201ba2c77b2188b125ebdd7f0ef0b77ae9a0ab1bac58cabd01bd8f71ec0d8f9a22c558a575e90f7b329d64597cd7bfe91ee51efe322b0fba97f7b7de4648722c8221b97fbf1cc52925676519247ef11ed5d7782bdb26aee16efee4d70fc99b70f14947d70fedc5fd5ef659826baec8cf70e8f1935e06e5229cd27336c8fec8681abf8cbb7c3f1bcd7bf9ef35d6ea18af222fe4c6718337fab18ccde8123cbfd5a252096c1ac12fd180cc77a63020fe598d0fea637523a23199ee478afd6697ddf6f3c41fe36baba572306a1e7b99f9)
(br 95
(pk 3 4 0x18c5ef95da3)
(br 155
(pk 8 25 0xc7d45e2cd5c4d69575fb80ef45a6f4114a315e6f8bf91ff31df9a51fb61487e2c58b65165251dcc9249180da582715fdb66df3e188c091e2fd4ac5c2268ba8f1160e1b9cbd6b9619e0a28e2c81915ee7b5fcd6054638a28d3871c7a986599211c43758bb7efc8b2bf6c45467269ce2bff38065b1f07c478f7d888cc23693df0c44e21f7df344572e6a4a74e21f14ab98ed7015fac4068f135b66569bb)
(br 159
(pk 6 15 0x3d8cf391bd08b91fdb64b477f25bc5ee0ff78dfc8b4dee30def71f88c0c712cb1a862ff2d6e923203bf18eff560fc348fbb)
(br 174
(pk 7 24 0x5f9ae209945389eebb7d9ff8c3e45ea525bc78ca52da467f8198eac9d43659dfd3760aa761b85567b479ee43714cf230fbabc4e23fe1bf5aad0e5b8f771789bdfec6572ccc7b6465e19737a0d)
(br 81
(pk 7 27 0x6d3194b9d7f0ec645628a711cb25fd6c643adda53b588f7a755a88ec38f2fe6f8e1e756ad269aaa8914eaef89d5bdae51c7132572da66b13da3cf769709bffcead74e9d6878c81da731de23b95aff96dd363927526de852e169608efbc958965aefb3a66f8a7bd1ef0d647ff378fc1a0a83f2c5a1982db5)
(pk 9 33 0x4b057bd521677a2f0ff0db6c61f3ed5653a5b51b5c51b98c2cbd619c62c3852dbbd3797b82d738f51598652e44517874b6b94bec0f7f0582a2b6d51bad8a52c2fbd8796e1f91b1ba9bd1b8470b4b1794fc83ef1f2f2dd6629c48c59b4d56db6937dd8bb6d3dd2189ae72c9bdf211d4774e6f4beae964151cc7e5bebaac5adabc4bdff6d91719770f059921e1a0cab9b5c28ddb505a766f637f97b7f286631f4eb6d16033918ef56c5e5ecb43c1a0a7f8c9653a1f06ba75fcf76d425f57d22f7ece670abcc77f8f786b14498dee63bf8a7ef1138d6d3a39f10e2dc5987f2033a75eb5cb32b83415e15fcb65ead9b9a5ec595e3def134eec9c23f16c3fc62dfde2f56dec385fe2e2ed4527df147c239ed3b1dc531687ba71353a5b63ea61ff8a5b5452d9b5c0ff787e767a8b762ff634efd9fff2da5e8bd8a0fd5ef10e29cde8b4edfec33dbef5fcc6b603db0af8a9d9edb0bbe16ad9ee6ac57f6d5f780dd43e3deff7d815163303fc3972432b78f)))))))
(br 100
(br 175
(pk 9 30 0x7594bf7672da74656ef16d57ec66d5e95c397a3f7f4ec8dfa1599e4b9a33a3467e19d35cd36853e1bd6365df30e760614cec34ef8c36f5146898340db09af9cbf93e4d2d7a92e6addce9d91c458713416ae98400d4b9a2eadcae1c3e26b0cb0bbe9dccc34d520ff6168a5f6bd0fdeb6181bc6281c52bd5bbb0efdfcef9360adbed76e72ba5dcd18514a5948a2cb78a70cca6d03b58a4c211d87331ad446629268d7762973499fe23cec021a3589a3e76429d4995fed7633193034bd82bd5b7b8d72e816a5d9367f340bf14e8570f8c0b1f2494cb034664bf7a07066160252d7ff35e5cb7134b8febbbfe3710fd728f7df43ef124cb0fe057aff0cc83d415f45c7637f8af6725fbd14e18bff7c662da5b1a1f7e28a9fa39aaf1f15e27d35f68a49bb77dc925fc2d8a8ea051301e9ce9c4bfaf3e75af43f46e4bff15e3439441a333bf779df4116dd40d8dd3abd5def1fa4be5b46f771fb8682dfe30a361e519776fe9)
(br 155
(pk 8 25 0x2dba7df457347f554e53adb2ba5c381dac59a5dcd2bfd16ef6fe84314ff8bd7687ba86f14fde3be1efe447dc5799e5efda340943d9c4c14f5fbddf00dd1a579f0bc1dd76116dfe1984f9a8d7ded8d3d629d4b7763e4539458146fa5bfddf06a1e57bab0c083ae7c75cb0ec637c5e721bf496efc0f7a3aefebbc5bfa764cafbfe5f819203a7692af39b3374c7bc6cbbefae703)
(pk 9 25 0xf874effdb60b7645ad2199af153a7d2ebb28a0b56d49d3f514b6a74bddb27cebe6873ed28b69f458b17ba7fc7343818de64059d8365fed7fa32f7922f4da1d1406ea6b7d194ef186407ce45263786f6dbdc123656c7b98fae8d053ada28246676718dfdf1f6aa0dd20cf8a4ca5166a6f40fd2b593e78a4f7cc80afbcf0f3c524ae7b8d6a4b65fb0d6e9d6d0cc4efe7f96e72c61d7699a76d27fd280c5e26ea0acb87325c068d32bb1643524926c924f79cf826514930451587ce269fbf81cd7e752bfc45430397aded25b14e36407c94290e9714de97f3997ffed84d69dbc67781d7f15aef05aede227df1049f26a55ea4bfdb6f1fa04026d16e9dbf9a6573def4570b756da4803cfe21f805b6eb3e49bb30c6673948bca56f46e4eedd3eea125fc0499d975294ba6e0b20bc53a02a504afd8c337faf7483ee681cb)))
(br 95
(pk 9 29 0x672d9eedb465a39a3711c3e8b528bc32a5c07232d324bcdd5696d1b8bef4a16aef4810f8bc0e336bc50660ae68b6bb46e2f0fa96590f25aff4ada4578ce80b668da5d90e9dabc44b64e3a2c0917e87e050f8d97345e23e3294240716b1f53681b60a286f1fd2bb78964c7012648d470e396f51d3d223146f85b766d22a91bd6cea05ab61e73463eade8d4ec0da5f78964c7727d0cf5609152d98e8f03b905a6e2937d1bb6d4bae34969a5bc08a3b5c0a762b734ae09528661f78dfcd703da5973e7501b4f1447734e6f7ceab65f792e0489584977b88a76d2d71a78f206eb6056d97bc6ca746d92f47574b222572d15d8a46e6a747cb66364ce230f91297c6e2b934460a234d6917efbb176017d8a574588e38a92d02a43e9846edf767b88a74b6d28f05809c47d996c95d8d16fa5857f74dae6f8d25b5d82d1814b28f6da430d3aedbd147ce21b2f75fc2402dd45f473dd8226aee9de8d74d77a3dc272132c230b07f3a1bcdc381d1b6c1507fe9f4df4bea0fe33eac95d77307e4fa0a2b966c68adb23bf9f58ef1d7785ba3b8577aed15ccfd1)
(br 155
(br 75
(pk 7 17 0x47abe59d90954e05b4e4687812d643fa6f588cbf4fb85f616d26797aa56d52db3dfe52f4d2c95c5b5e84a93fc8f0c735cdd8a3912fd2e7d77a3c0f0f633901e7d9423f649779f64b881f79f74d7aa41854b28a4ba1ffecd6c36347c5)
(pk 9 26 0x479196d49478a3a7960b0e63a1e0d4ee3c8c053abf4be93a6b383e96364cefbdd326b4b6127352cb34e8d96c206443397cb6d2e364ae02034e9ad2fd65fd89149fbd4bbdc33d1b8350ed10ca6a5c04e39a6295e72038d01d48a635d61eb521c51e7e48bd0eae8a02fc8081efc9f720d4b8efcf9cb1c5eca693291235c41853ebf179772ef3e34e8e2814877164fb4d52450cc0609e989dea396111c67af1c5ad317d602db73422874161a7dcd1bed2972234c5bb7f92e2f7cbaba6fabbafcdb932cbfbfdb646033dd3b69c60544146e1c19cb9ffb61065f342d462beec5980db4915134b343fabd6f99f3be46ff6392eeed311f144169c028a8c5e092ff3b27eba299232f0b92fe7b9d609479942a93a5e17f507e5c891f7675960311e1d8d1eba8df4b399fbd0f729c177caf6194722b12f42d33cbd45e988ec308b8ac63cce3dc24c1bf90de909a52ef9c2b316782d25dbb252e175134cf392b897f625fd1de1255148f78a59895b6f))
(pk 8 39 0x23d157aa592226b17be4e20b6dafc056381c0e39c997c7f1dc122b527585f7eea3dc9a1ef0f46a303b29152081e74a399482bf04aadd53b46b929329d63bbc4e37a8d6daadd3ba8357ea52081e1e268f9f7912480e0712eadef44a9dab88e374dc1628f245f6e0364e913eea0739b6d2182c5ebf1b31f78798e410f889c95cb415248e9ca649c97fcdd832be5d40ad34a23772e8b27fe80864da93fe0cffe30ccc7ce4902d0e3dd5dd64a75b63ee3dcf7af6ec44a1be94a3f2d7f)))))
(pk 9 35 0x23119908ec9c56c62cdb83f372c2090e13b84b7bf8e4198ae121f91cf69d81464f34f019a6a84eb76c31762d5d37dc3e59421925c84f06054ba6e32d73d8f6fa2d3740dd2eec8ecc0a5b61b582d6432287a45712491d48a50db85429daedae239646c8153ac76ff612e9b9c4641214f9ddf501a87ec3e01b4cb64d0734b9d66ebb87dfb8cbc4e2574ec5206a131c6c93fec4f23a75ff622da8e83653def42eb86fc07653dde65845a5229ea09c3c7a460de980c8ab15863b9ca4378aba4546fa0c82710e2f5888eca697bd56a1fbfc34e1f876d42d4b2759ec562f632bc477fc9223cef5d58d162c2fb02c938afc8aa6ff2372c3c329b88b0cd34b9cadcca8958cc73dd7f6d427ff5f80d24eb17fc8e66d2c0774fff4b0709deef17eee10ef148bd43bf4e03bdd474ec9eff4b8e696535fbce8142362a14581cc3b74be9d47a79cb95dfe51fe4fbcbd2c0a07b113b19164d3d818c3fb0711c4e2f635081e29ee8ef4b10da8bc59f30370e18cf2ffd321f3b1f772a30fdd345848e29a6917ef09c8ec6457b8a75c7b5fdd586460f9c4fdfde29b0fce21f02b1a5ce45e8794c9f8a2393))))))))
(br 100
(br 119
(br 153
(br 113
(pk 7 16 0x187fff5151e7fcd81f8a424d91a1eb6086fd36471194a1fd307f8c6b3c62a3daa9dc90b63bca2329fb7689e23bf3cde262aed4d86a53c556a4dc697e164dad8df0310f8a45f302175241be06a4b0b9ac3454d8072dd3bd)
(br 160
(pk 4 13 0xc545f1afdda5d4e7dd4edae5b77c65ca0b)
(br 76
(pk 6 18 0xc70d8195e8aa2bd7d6d57f00fcdfe02dd074c3037dab90a4376e3515e84afea454b6190db7ba602308cf11ccefb6c2a40327394e9b9a0669afb5fc24e521)
(br 102
(pk 9 28 0x2fd6c37d6e4ffd769663b95d86dd0f80ed771bad65b6abb6fc4724dd964b6327b142447371b9f5a4c23589d6e572f11e9b6b5e95c12c35f91f2d445e35adc6fa55aa5ef21bd25bc7a84151fcc39206cf8b43feeaa70e0b36b6e82a2d6c21d6fcd150a9d78b56fd8d6e271afea4af536c34b4a8d5d6becb675898bddbeb2dfbe33ff89b0d4f8dd5fd093d255ced5ef00a6d1498bbd0cb7ac327f1a8a4b227510e93d0a9b5991536c69d788b3f4352692272f1b5458dc59f10bcc9ac75d1038d53653a3d7a3644a870bfcd449dfe12167ad95c7f1ae91fe0f6b57e0aa7d2c8d0dbbef58b3f8e4f8df351fc85a1b7030fe77cce1d6903db9669b2dcbcd2b6127b95e49fb09bdafae72fe283f0bcb7eca581f4bb457a26709174bf8afae70328a780fce04dd26038480bb67c5f)
(pk 8 22 0xbd6ba8977dd19010710a3f096a89a350717cecb6a17c6aa41d9982ff4d74cf3eb40c0e2ffa048122ffd9ee37b38e3af63c1f72c20642ee9bcc7630bb1e33d5a91e03e999e282f81e0e2f2bbbe217db5d5e0bc97e676485e21d5b95aab9e3df0fcf34f23704858199c47ae99e192efe42ba9660a825fe967530a666389d771aadc1c5e5730f5d1fca6182c8fe3715c6a8abd19108d9c3378186fc789cafa1)))))
(br 171
(br 157
(pk 9 43 0x2eba68d4ef19e23a7a7ba546f74c75d6b5caf292f6ea1ea24c53a6646c7807e67b7d7efdd5696f8a427b556577034aa3c5d171e6064d05d2c5d4ee431196cf3c173098ce7884bd5696fb5803e79cc90bc74fe60643c08aadaa8857baab8a11be6c63aff209c884e6aac0c1d309e7ae6b8e9cbc0d25fe2af3c8d961c72cc1a86c1e8d40cd730a3ce45edc175bb9e174d64676fb9a215fbf74782fe6d74cd142be7a760643c082e1597a1e728b5620a76b7eef0df564637d2c6f5bea2d701cf8525b492df2b22a7c751e033cc5c61156842f4536d6fc284daa57bd69ea669531c0320f3d1e15816eaee72209cb1a3e5c35979be01eb85e976f1e68ff704d1fd3b5db6f373e5829dbe762ccd655184969dd0897034505dae882e6a5580c46abe7a8b74e56c50c585006156fc6e2565c97019e687dba6eb355a0abbebbe92ac9e1593d0add6aa3c75e68a26a2977f)
(br 151
(pk 8 30 0xcdd2fc6a6b5dc3eb6037dd116f74c706a1f569d63af1bca3d14dde5166ac0f6e764570fe607460b61ee56db6a032b8d48d6e1f1e56f2c4102ea16e32b192acab572714956bf5b92cac86dbc756fa145bc78ba6b7ad7ed214ee977a23de723207579ad6e3581397b230cb5044ca23ef2374b4413c818a1e549644ed2d5da8f2e5db0a704c0c6b5c47693784664563afbcae35ab2aa0e68db555544830db0dd0436d87c6cc6fba1bb7bc0d9c8cb1838d52190d93f53a8cadf3afdc6e3ef1754a32b72bc04e993456a95ab5b9af2851e6f4efbdc4f7f)
(br 143
(pk 7 24 0x1aabd236df985fe214817891c6e78c7b5df616d5bfc8d5b22dfc5655c3c37c5aaf05316347c035e87dfed7429ccecc355a1e2151235ff496fca43dfe2e10b4c916baf3aee35490b74838c2f303b90f7f282a1be5539f5ce7bfa3de269c5eae96dff2c96db633a71a2b43c57908bdcd79)
(br 155
(pk 8 32 0x3410e85f174f72b886e1f2ca2d1e3eeec88e3de4f138041caf17ba716358d7f148dff303b5c8c9f0f14857a92ca48baecb5efd7f13a3dd3170b484076bfb2fc8caf487cd186f32c8796caebfb0c983aad525b085f11c59c2964f3dd377bee68d3a15ad3b23c3808412356aa14864f454ec6f89f56e964d3c6e75fb5be15d5d1ab2d5771dd0f6d95fc5c8d2dafec342a765a5b2fb3cff879104bc02038a57b5cb4f39d89d8c4371088d53fe963dd5d7fe7)
(pk 9 28 0xe54b2fedd7707aad70c3e728be6b34efb03c503c7806773efff15c1c2eb7ce78b7745bff8562f39964b468dd7e61f289c6b46c5db186528af1555a50407bdc759a5e340d94f99df211e25297f31797403e716eea17cb8aab35096d77428d676084bcb20fa95ba76f243d3c37dc85f2c63a31f646274edd30eb5b9d15427994f3a4c6a54b2d2fb3579e6dc57343eff74c0ce2a59c78c948d4f25ee8773cf513dbadb5f9855c413cc6b8aae6f0767672758517ab574c6dff9d68aad5d317dcee68af2d6fde892f22adbd962772a3efe05f61bacde4f4ec8d8afb3905f5b5feac4c17c2bf327adce525b6bf69728c2ea0be57b4baad8c8b44e237c5aed543ceb3c8b26fbfdcaab053d58351a87ad90b7f1e51aaf598b75996dd464eb0fbbc322095a30b25a37daa4142afdce520eabcdb6b0df792af941be4f8e370829d754ddb62e93de2b3193923bd0ad0a16c6e2a9ee92e6bfd6f81)))))
(br 180
(br 151
(br 98
(pk 5 16 0xf84707a88ad6d1eaf56e577365afc12765acf5bdde46dcbe534c914ef3)
(pk 9 35 0x821dfa5958c9ba59014b8dca185997b6435c6ea28caac3cf32863f82a23b1916c921b1ae95eadcf71d446b653bad3adc9576190d25ff10f90dd5a752a91bc68df6e13b911a5bba14ff60bf0f5ed58432c7dcf6650d5552b741a9ea2843244bf8f6e6d8be2a8cc68d5fb8cf2356c8d2388dbc26b7eae56bbecb7491987af417821389aad295bb5c06d2e691bb7807d4f7266551fc4672b70d3acf49265cad311a17ead5b8c9d609904f755635760b43d3d37b5cafbe3cd2c6a2b4cc3f9bdf25424e4b52377ccd609155b632f581b5b8d6f4f7138d05f33c15f9b92ac7fd2fddaee51d7d55c3ad53b4a554771a1582d8d8dd24e4347f12c3e6c8fedabc46a012b43d8ed3bd7a935516fa92a645b15a4e08138dd6dd5828a32679a67a7b9246cb78598dda4556c27bc7a288ad6dd40d8b3ba6f493151946f7c7ac1a77c0d8c4c97a423c7798e377be051bbed6ce4ae43beb7fbf5a06c86adb151ecca1bac9782328f42c697587ffdd5c8dcdf6ef22935cd5f315eec8b7d8408ea5fec273e7aed56ec53a84b9a7bf68278a99a8465aa7bbed8a8a4afd68270909d491af5d34ab5c05255a87ed6361ed37b548dd3262a96416efb4a5adf))
(br 143
(pk 8 28 0x12d56dbb442bbbf2fe497ec740dcbf0f4dab6dacb737c6a22efdca74bb6cf012f32d8232da87df62cdba0b192ffc10cbf12887e2d3b86b8dc1796fb5d8ad2518e44209630fcb7ca1689d0396ff5fde2793ddca0be73aa4b1bce1e39dca46ef37e8f608ad7f74dda67024680eac179e206354ebfe358c652ce6f492412c8076e0191ae9a476e7ba66fdca700f54a9bda58df60b35aad7f33b5ce4e78dd76e514bca8c5)
(br 155
(pk 8 27 0xd387dfe57aece469c1fbf33b58598b7cc7bccebf848e5641a50cea5eef85e272cb499d8f6a04a5d541f5715cb35ff6c6d637461685abd6032d1cc3e3bb0c90c5b17efd431bbecc32e8b7df3392e8cdbbd2846aaf1a2375e89caea51afb3dccedb5ff9c9617c2c2b84919325b0c8d097f97eae998aebf467b806ec75de8de5e555fe8dc8dd7eef91df6e4ab616d04eb0b91af45e579ad86c372ba5ddfeaf2693b6fd865fdd9b77a2125b0d7ade2ba317c915c33f4a85d533378aa8f5ce3651a7f11df1aea92d2260b46e798a0aa4c2e17e1e0be338a7155d91f7a4cbd21387fb5f60d8dc34b39a62d0bf2191834539eeed7defb2864b74afc62f375647bb4933ec2cfcfb62857fd9f6eba44dda675708e1605ff3efadf)
(br 159
(pk 8 30 0x6eafd2ce5fec69d0be57aac8c6f3beb6fddd48daa5dc93dd3d2b16c2df1230b23684921e59c5fbf8bf79b705f0b303bdf32df7682f817f4c691c5b10ba617c8dda6773b19777fe507dfc45abb73dcad73cc522cfe36fb7bcf665931d55234df041a8ef2bceb6ab1bfd24ce790a724b6deb77dba46fff32cb54f2523cdfcac5bebfbab1884ce79b73a836549265cad2690b9de5eb9ebf0be462cd6f97e56f10aeac16f3d76e9c900c4de4c627425ff94bfe93485ac24b15aadc95420f4af2ccbee415bba8b4e72bfc46b87678c52acf296de6315f3bc57eda335c8d55ed95e922d239577646a848dcf03d145aab78b94af5d9d75cd5ed5fce723df8ced734adc5b8d2d156f879bf1e5bdceab2df58637)
(br 194
(pk 0 0 0x0)
(br 95
(pk 0 0 0x0)
(br 160
(pk 5 16 0x450ae2c935c42b3f316b7446f9f5a5effaba5ba0a592749e45ebcaac56b632e5)
(br 152
(pk 5 15 0x6317c57e6bf966a11dd8c422b575fa37182eb799bcb68dcb7d7e6b9650cea2dca97)
(br 203
(pk 6 17 0x16639b92b6c8fe06c8cce3cdfcf12f508b30f4bfed42f9d259a8c9b6c33387f6daac0d331bee78eb791abbebf96fab8f25bebf454ccdea117b1b9)
(br 163
(pk 8 28 0x1a4a566e7b6c8d53aff630bb96a8f52e2aa84eb3c882b6ab0bfbe062386a4ba7aff77c6ad33be5e790b3923529e7bd69d8d082211fda65be2f5db49d6ef9e45550db9e6ff06cff0be2f452bc8b82e71054aecf74aa66ab77d4239fd56c550ad79e14eb0f994a5ddf1540c5b79fb156b62f725ba31a6359cea641f736f9c1e96f9d4cf39eb5f3558b38d11cdb25bfd32345f338eb797f9d4ebef9a72d46dbd6e6a35d333b4aec0ca4f3331546a3ae84e4167d56e9d637f81e0679c93cf9a967d8be33cd2b7cdb7269238e2a37fcc59b9ed2ff7ac6c819d672efc6ba60366a5384aace34cab9a52c4f7f)
(pk 8 23 0xdb5fb0d76e56916a1f9cbb417f18b86f5f7ae84e7330c08613cebc4d70fc73789af76797fa75870ec8dda8aec65fe92ef9a9d192fdbc721e9b6733b635f7cf25b1afe577da33b2d76a85f7dabcd231b5543a5aeedbf764a1466181b045e677289c84ea274871601885da6935fb51633faba6675fdf6f5a85ca8d8a4a91634018cf0fc6fa5a376f9e75d22be333b957f2fef2467f001c539dbe7a5a34eb17576bf0bee54591754f75fd4273c5cce561dbb676f3fcc5e67230fdfee6a2cd26d93cb5be691796617c477ef1117e686c6f8bc67be3edbbe63bf859e36fb7)))))))))))
(br 159
(pk 9 34 0x8de2bf0e887ccc7208fe9f490545be9b788df695fa7c3f3adce608555505db8682df970ddd3916f990b7d7efddeb63436968dedd4355a85d4de5580d6dca6746936efb5524de07a5aac6ad5ad8b73e8dc9bed049ed036fc8d2dfeb0f9926b574d1bbaadf338dd0540d6e57c684eac22743c0f3b485e21a6f339ab1b3bcc61d7573ebb134910d09cfca5605f0b4f8cbc5e6bb30a6d6f8c94af57e7287a06e925bcf8ac5389da3717d03737f684cfb9f7a3774f3fdddf11bb3b593b27eb8d69d93b9f5eea9e68de3d7603d1b5613a757697d4aeb4a146790a2fbf777c2c43ce6ada51bad92d3b3082f82fcb55bfc5a3ee5ff8baaf79cd297cf23755f280bece97cf729136aa8536d2bb499607a7c6b34bf74ed331759cf77de4f2bd3ed719d496e4c17f9c9df6adf05fe5142575655b4ad9174493ba05fe73ce7d56e7b493eb70f50c8e55817e5a3daebb4f91ce7e5132349456976dfc235b43c652ea29dec12cd1badd0a8d79)
(br 165
(br 101
(pk 5 19 0x7d86bf6b9ef4a092ba75431be416e847db7f85f231656e219f0fb81b1b9e5b)
(br 189
(pk 8 22 0x33938cfdf0ac9add2f5645bf6e04859df02c756f1ea53751f3656aef8ba4c09cd8185f34de9e42f852375feea4c69365ec7a482d4ab09365bebd5246933d535b6c96cd7aa25beef9457a9b2e91a2b3cdcc79abb6dd5fe7c3c8be9f735e226ea71d1eb617e07362e8f78742e93cf099b4b8e2ef7c5eb71ab9e9d0b735e53d6095c568dcf776542bf85c17f329bb145baa55ebc99c87e905f1715ffc8fb71e649ba929d52a8af57f42adcce2d8ebb376516daf527a9d51baf4ff9213db05adf0f3279e47)
(pk 9 30 0x574917f53ac6e5960b54f75080f4937bfdae69d7eb7d7743c56dd24cec8de6c936e499d2fe349b8f5fc17f10ef4a2b85fe73fdd4eceea844285bd17bd5baf19f024bfd26daee8bc5257a46ede05abbad237dd4f84c177f5dd0f39cac0c2afbb1af2789a41627d53a9f5fc8d2b3b3248d38e120bde63727782274799d42b60be04bc9779f1a6d76aafe090ea776cea4766bed91e2f217dae1d494eb6cee82fff9ba4d8c6aebadf03f7916add3b4be529b1e425a479d77faed430a2df673d6175bb485e8dde6344dbcc0d3a2734dbaff16fa88582eb77eed22f924646d29373b3a96e7c17efe5fc0b5161e94f8b7e2529592a5e9d492ff6e0e73ebb4e8f7b6f54db26f3df0242f8065fc5f0b2cbc5d933b0ca4b7cb091f3d74790db69c97ee3ee594e9a68ba471cc42415f80c8d7bcf)))
(br 151
(pk 0 0 0x0)
(br 174
(pk 8 27 0x2e8d133910b6a8b56bbb18f9e21a23aef6d4165e37adf1063c8dd7f132df42bce2c46f5d42afe3b8858f74ab00db56d9e3df17078077a0beae29106dfec5be06e3d707e766c1a269a60a96f82d0f6b93c65babf8ace4732ba75e37e271166f6b819ac165beab3385c136377df8afe725743d1801fd97a6cbd0fc3c56bf45b757f13ff9df07c0de4bf80917da4f2399bb7e4637c4f1bb6a7df7c5e1657fd71a9666b6e9caf55cef8bc0c2f77d3b5e9fe6f2cefcb7c7c570faf63cfb8b443b89c1f2d09e430fc1f260fee9e70f28908e6665841fef93b79a37bf3cffde24115d0f83e215e82ba68bc46982bfe69dbaae1b7451b8f8b53af120a1e8c5e91dbcfbc115f50d30fff1e3dfbf0f8077a7dce835574ae5)
(pk 9 28 0xe7234bc79879d4997f8c025e43f13d15ba75e23c80cce5b1789d8e4b54a44dda74c06ff136abb4a63403fbfcee5ae97ea3ba512a72cb0465b0ffb756e8dd7e468f43d6fa298ca6f4d574c2f96fb741223e49489b55b0964b7c27bd6e91c160fc2fb9c1206b09a6ac05adc8eab306371be35237a2468a039b1e403fb2479396c16103f3b70bde44792a2510b09f2795ce695beab28b924ee868b346bcc272f2dd7f27e09aa2e462675a2498dcef8582e21632b392fd6e3946a336751791f4524e56f91bfe0bc4e46074a3e248e5245f577fc4daa2ea2ad9451093c1669c12ea2641398f05fe68d66f9e6728aa41f47c6e04ad80dba75293c8bc6406b72bdeadf495dc656e75efaf55d6d8844ce50f7dea1058b7f7493fe032d83ceadd7f84f27b41851edd43d1ba97ff385fe216f87fd5246faee3272f15ba1e633917d42d51704eb7cac45474aabfb))))))))
(br 121
(br 105
(pk 8 27 0x16458ba0951fbc120bd5ea3c85f8f5c8bd84239e5ac79033cda68f30f1e4b2f31dd6f1a76aedc735629251bba49456a9ade26dec9ba0f43a5be51036bb54497f9049eb7d1a77527fcd85bf259c590587edb018eef32df03f577cae2cfd0c1656e95c06953a9d7a5e51645f9aec5becf24ae5be10b787ec609339a71cd820b1587de4e389de6fbd928cdcb14754a4da4f7989d377f09e7743d3641394b34d6333a288b2399df57fd5531494ddf0584fa20b9637dfe8d019ee1d43dba8af138e67e71ab452c0a39a1e2eb18cee6b545d8b1454b55d3e7019aa4222c971cc4a27fa899de2e78bfb1b4311f67375669e5)
(br 115
(br 161
(pk 8 22 0x1aa76eb8c8bd160a29d0a6737659ae96a8a42812162d3ebd1f1cd3a2727956f69cd7925ee97bae33975149607a816ac679c6e952b8bd3a584277bf69c959da4674eb9aec984ca2bbc8722c2979dd4dbfc0517e9da13bfb4b2521fcc646cb4a37338ce5e109848a3a0755fec783e794866547856ce79ff8e66d0bdf0f76b1ae3ddaad5f78f3f48b95117ffcd34b2fd9e60713657da8b7daad5df3e09fb6748bdb01c526ff98122cbcf2670083c6e018526fbe691f0d0ce8b523397a1d15176ebbd3a14a5db810575296d39d85752f723ca63777c59a581aa51bbed1749d6294f9f5b63f27a280b2a6cfbc969d018f63ff31)
(pk 8 34 0x9b045df26792bdd37d8c4ce5145a5d7a969f33ea9bbb0961356ac4eff07291e7ef2f75c45cfa88983bedfefbccf1eb209cd9dbede417d8c5aa573975028a743c3aa6fdc1db092dac4e71cf21309d4a6e7c17e34b134b0a6ca6596dde8fb371431c829f27b795c8bf3133cc4fb5f65e867a9311d6670f13b2c5e9713298dd163d7e19e3d17fe4b822df1e2ebfc4c1637e95f95eac0913bb514deecbbe216d8b57e969b4fa743b7d4c9aac8e3e12dae6b2923816f577159ca1ec6970734d7de71d5637c5a26ea8b51e7046dc3f07ada93c16bbd3e9d46eaa86f29c17d456112f3f77239cc7e90f2642cb9ff7e7ddd3211badffc224efa214f8ac52ffaa8a7a90a4cede984674c9d71bcda5446fa59d3cd81))
(br 111
(br 155
(pk 8 24 0xe592d9b6cd367c5e5701935a21d51302afd7b3e02971343c5eea574680d48a75c53cd16c8b3aae68bdd3739bcd6ead796290d2f4ea2d521d2faf52ce457bf88af7d8e7c77c3b78df7d194f78087d9eda1f246dafe4707091490ffb144e8759ddc1442091aa6e69db65a37db5208e60a9a4caae693ad7717bad358257f2d141607260297bb1f774e57a5fefd2ee6809bc96d6878bd766cf8ad775226afd88d922922fbff)
(pk 9 25 0xcf7e774e9d1be64168dd2da4b631965656edb5f824165257390e1de75596c0fba6dbfaec591f0b72c3f7356e39a1e6d5d9498effaa5ecf9ce01f18a43cb4fb33aedcd196151ab72555cdd268157f164e51b8345b3af4caeca18453db9aedd16fab684216c3a167cdeeb16c5e7308eeef542baee1de2ff2cc4bdbeb7493eeb4db571efbd01ceadad257d5456dbb2f17fdf857368703828b514d32fce66bb91dcfbfe4ef37dd4dea42f29878d56a9765cf8bdf5d39a5bcea7f00f9af12914f5a6a9ef1cdd546fb62931de2dbbf235613c7ecf18a15c3c53ff161ca94533afeefaddd465cd0324ff274bfffba70e45979cbe8b30f34e179946e0b15fa9cf145a2b350bf8732a7a7d1d44345b5ce4b50f37add1b81cde9f069155d94a1e048799451793))
(br 109
(pk 7 28 0x148bca6969b7daf58c15d9d0aea837343f5e9ee4205067efec91ace1df63dc1506e689a4af539b0f19c0d0ee7c774584e5d043f7beedc019093e47e50bd9403521dfec9376fe5feadfe2787fa7afcedf2383ba8bef5f78e671cbd8b3dd56d74cdf637c56c60343c2bdec68879c324bbf93)
(br 102
(pk 6 16 0x27ff8ea585f060e19537997f14bf37cbdeb452bf6b0c61eaaa371582732f30e8adeb03bcc0c4c879be8dc41f8b67b1a9a58151)
(br 104
(pk 9 33 0x17a62010f794a8b48a713a7c855b69d7e6b5eba6317f8043a58fe2b25fd1a95c5a01a24516308747891531bd4a0d7fce42dd9ce1260c78d393756261d5fea9fb93e2dfc271b08196f1418b4b653618c78de4cf74f53304a884d6d76e509a9691bc446272ea9489c52297f6ab951ea2625226dbfbc26136f27aec121f84f55a5cb0a0e96d7ad542cfac86222f1735062f4dbb22eb558dce26bd51429ac2f6f21750c5aa96fae6a7c420ee951428de4dd696cd7ae60f68d62167d36972616fd217957e8a4dba8152e729b95e8a2f10c798ef41396bb76afd149cfaa652ff1f0d77a5eac8afec1def4e383b5653458ae61451cc16bbd1b8ac638a0893c5af390bb646f7e46e4c8dd0ddb853958123c4cbdd5168df9f16e63f61889dda2d131be398ad779091b91bc2f51bd1b8ad33189a8ae42f52f323496c8e32d51afcb5a93d7a7ba6d8c51fb8b1bc33b60e2ba37c1753ed6d7783a5614ee57b9aa21ed5fd36533e02a0d7a8b5b8c8aca44e2f3b8d523c536df7f44fff0599890ab57f96dda850426272ea2b4b028b6b6fa0f9473295146ebfaec0c9)
(pk 9 27 0x4f130ad04ae27ecf6ea1e2d728b7259395e34e13ff91c7302bebc6f4c15279b8eab159cb182c4ce9a14a5e65de961ef417f85a8fe0b5bd0cf399125ed9df11d3cdef0746e62276594b95df22aa6139a74ba9c96e5f408d38a6f52e84354eff575f4ae35398b03804df46e9d16b6ca74496b715bfc74bd7d01304af74c1652670f06bfbf81d961dcad7e16adb6cf15cdd7fdfcbf02598bef401587e92e2c8780d587d99312c8e57ba626676cf83009084b89cac75a0b6c08346a72bf00c3d1b95cb70b178049804840766f9f57a74eafc45a21e041a5707394793c3f5583a625fd4f945fb18137be8143d7717a5c1d569de63b6a8b1ab1b6ce4ae83ff7de5fc991fd32ad7fe22d5b2138054c5e8337a1e1ac7a93e956a6728ac450f74cdef3023989c5590897aff149047f72bf721e9e04c5eb63554538dc1cd1bbbe0443d4272c97862bd01fa1394cac2781428df189c74bbf74e955416e95572a999c0a356d80722c77ee411fef51b91be345dfc33deaac77458c72f75571d4089de25f80a972049f614a4f1bf95c999)))))))
(br 115
(br 146
(br 161
(pk 8 30 0xb67da497da751637faad192cc31b54ca66365a55e85161c072b0aeff7461b8894ede1b7cde9f0ee2a06dadf7a1b7c71cd15e6bbc9eab53b5f888fe625fa7d2a1faf1c2b22758e66993cdaf8ed2c63baef5dc7f190d13e1ce63c1be7d16db0e2b958ee9d9e5a57e0d1f0c78b15de5b56d9c89d3a46e9c0ed6ff26f191e3e5088b6fd06f0e8f04db113c91b8abfce4bc07e7d5529db62d36a66653ac614ec9ed2268d999d421218fcfe0f527c6dff850c78f08872bb1a2c393298ed9e479d22687f18aabba09b17826da330614223b8e63f9431345e8b1e707a88f29de6172b96116fccaaac1458f323d41a3fb6d8cc68dfe75231350b2c0e14e44caff27a58ee9d236d99cac2b9d86f220e0d765e4314527bb79e31f481)
(br 159
(pk 7 28 0x4dbc26169491533b7939925c1ea203ddb3a5bd0916da6632e37ee7509e7ca58c8e7685aa7cc4150c2ccc86b481f993131845488eaeff8df39f36139042211527963a7efd2c6b4522a589870abb70789cf9153e85ea01f3eb0914629f8430a62990376a1ac3aade5184fae847a6ff5087ef36da76d29f13209fef29bfa19072b)
(br 182
(pk 6 22 0x3107f59f05bbb8d1e99cda2697c8bc1158df6e60a2c7c26f2db01e8ce4270a0d7f95d2e2f)
(pk 9 33 0xe4e3103cf2d2fdc0f168ac63e325154833e75c108a595e23904f2856ab19194cb453aeb5d56dd7f98c5cc1972cc462742b1a5c2ee769c1a234b2cd5d54eab6ea75cf73bfdd36b8c4962ff463536e83ffe975904f2c50cfbeb1a5c2fbae7bfefc2b20b0d828b2f25beed84599f548239b6c8a9654d5d6184b1f76a982d2e4ca5b56e81e4ee098d833ee792c5cc7ae7d46478c6ac468f609b44483ff363fe580f73cf26b7fa75b6c63eab6b919655c35b955aaa93c5d5752e9b82c8b268b4671f7d742ec6f313215bfabb5f62763c884d2cdac623e759d93edb13aba4113398a479b64554770e3e9ba760fa08df393cb6d0b2da705cd616c51543b9352f98e0b1fcea6f9d504b36d9cec2114ef7f9ccd8344ba7514a6ed20bfc9e2263834623f7e3c9d47c620ff4ff7d5714c9e8f2b87eee0ba2caeaea76e9d08662afbcf3269d3cbab6c9d8b322e2af36d8998abab79219962a3c520d978d9e4361c2d0fcb92e6f9f783cf3d5771786aebfe574d83518f2a9c4197ba116474f8343efbe286253fa1888e04912f14fda5dfe1dd145c8b966722bc91acd1))))
(br 111
(pk 8 30 0x1d5aa6921447069bbf4468add0f6c26b07ef4b7f8ea9cd398d452e0d6c28dd6759f3a8bdba0d7d9eefdd56ccd14a21246511728a95ba5cb311b5a2888a1fd28bb7c05232fea3aabde8d73307d2abbf6134e5925bea77afd775e88a5ddfdd309f6851783445ba23966174b88ef75c45cf991d41f824b1f78ebbe1703cc55f68f77422fa53bad0f8bc521a4cead31b28cadd8208cb5b8bd820d0bc8d7e67ff36eb81bb0c905b9fc16e4a69c36350fa2507faa555d2e9de2259aa70e2b258442f52655ea4a88cbdf4bf534c7d2fff3a8775a4edee95696f01e2b1785d0f0ceac452b7d77c08a23ea9cd3b053e5700a36c25945076e93)
(br 91
(br 90
(pk 8 20 0x5980525a5f40bdbfdce446ed6a9da6ba909e7cb40f179dbb62bc0fbd0cc23033643c7edcb72082ce45ea21f5b7c2cc082d160787c6abb8be760cfd34871ef339378c3205dac11aee86b7d5116948ee9f9261eeba61f333e9d34e59b5dac6afa6cf03f3edf3e955d30efbb7a2f41eec9a68cf27a7d778d43ea2270ba3124c2d54ede6bbc6a5e8b05afd5c012beab9dbaa24f53)
(br 159
(pk 6 22 0x216f0a5cee7b67bb5b529907042393b1a88ea286566cf59f6b4a14f72d98764f999c611049d24efb9cafd7a6f6cf529d508a5ac52f74db5d5ab199c89da644288e214ea6cc21616fd)
(pk 9 35 0x1d6f0875c44e58c5e0edea8a769b27c1c9bdb7555533fa076d86a142f533e83ee89bfb2efdda4b24e49214790469e7586e71dd5d69131ccfb76c5917ba39ed6b7db22d66375ae473e334dd8ce42959df97f3663530590ffd88acc3ae991a6e9f5ba6ef49b94d5d74c5a26e75f834e5370a2fd4c572e305bae74bc59bb36bf0ba14e48cb30cdf7b5ca62377827e495b9eaeafce52e1cb34dcbddd63691dc4d3b29a6ead26e61899a70f834398e5e88a61f5f80f0cdae52ed391192264649a20d3aade1427365e0a78f757db5c2d52dd07111cf9b1714f4dcff7cca16e8742eed39114bbf74a8cf5ea894c3aa483cb2262d08ff7b7455ae4332cf4dcb35745add6a8bc4d48774c2ebf6b89f359a72914eb966c690db61c35c9dded08e3a2747d3ff4a2bf7689c0db8a8ac5ae98e669cb2d7608be5c13eaa6497687dce094bba653b7f35727dba57510b15d3efbc1949338cfba22ae879f63a0b299bd7e0f15caa0a852ad457226729a2cde1c57462a82d0f5f8756e3e070f91a1e925a3edd974d7e4f0b8521e42d13793dba2b3aa99700f2391a5cbc8f4bcd91e512915e7fa8a4384fba53fa61)))
(br 81
(br 174
(pk 4 9 0x9d15b057a9badd560b2bf5)
(br 151
(pk 8 24 0x145d4331306a6df4bbcb707570742e3ceb36a0ee5b08271f23afddf6331ee8a48f31873105899923c4d8c98a1eeaa7041841e041881851440f134e8667bbbe72bf7d5703a6c3343c1b82c602ddf3038ca89cafda55501756f0c9beac395760b6ac6bf35c6116b04156ebe380ba97f426b0fc284b4d382a595b9853ddef3787305d65b809915c1a32c68a819bd1dc7f5de65577ba6e484e21e1d644d32a75569db18981f2732f50581a04faeb0640dba6c6f49963dfb22758d157d0cd3606736c12ba48dbeecadd06eb2091d2b)
(pk 8 30 0x15876309fe9f4ee8518cd456c14dd7ec305442faa3d4fb6e4929a3c1a9d608e81cc80ece3b989bb56d2491ef3a6729aba26ab03bd456923e4915a5f43c1a6582b7598568f768d98cbeb11e63d94abcc39f3dd48233cb0c4b4f37b89b4beba6aeb9d36040787c2c01f5aaef4be75b48c88f316716a10c9da256bf43f5f9d465b50cce399cef2492ad416ff738eaba26ab3a8ca9926dd5cea159cbaa76d2045e013106131670ee3124fd07a19ab89c0910ffc0f1846a0ed2879b4821994d7a57058bcd3a6c3f6ec11f7565867b208edcafd82fa6d208669b29a58ac5e570f9cc0be724af56492f33a924aecedd5f809dc5e91c74b22ba982e8806ba3ac9a9)))
(br 182
(pk 0 0 0x0)
(br 86
(br 160
(pk 4 10 0x38f8f66164acfb7bcaad5adb7caadb9d692a1)
(br 218
(pk 7 23 0xa176328cb5eaad3ad72c8a1b4db61714e89416b2c5a19f7bca1f50e029dd7ebbe4ab834c3755989b8fcb81729d14913a744d57f4a12ceeee992e61b98b7942924dfcd2aaa8d453ba6a9c7463ea169b)
(br 186
(pk 9 24 0x25a7fa83ba6d70b8983a330f66fa4b9d03cfaf45389b1bfc0a1365c7dd318d1007fd838661feac603f6daeab4b7f9465d1955bb93ed38d307c2c8c7ffdbdb7026823ba7db6bbfd75dd149cf00f8bfb618c4d9e9d4778df34e5785d1e9f96aa834748d7e6d9633ddc57e87d770702a02b169d50dbde3253ac4a6f7cbe4adde3cfaf7c0af5a6ecb7d0f8357718fee0e9afb68f4f83dba5f22ac6dbfb11c8bff2bdcf22c5c3196d50688fe87c3a6e9dc0e8f7fa2edc7fb5c8eb33cdba06df4d38b4c5462655fce9baeaeb1c57741d7e466981e968f77c0fd70ca79231a5a0dd86072702a2c97ffd4ebf42edd3a87ba903e841d2f9d5f6250f88ffc97e543bd56497a6325871dd2fc90b89aef2cd5675b4e7d13fba3b81b13648d346bbcb355ac80f43773aa99f444aa1befa8141c059f09a8c6218f4ca61ddf5febbcb374c8d3eb23aeee95a271597cb5)
(pk 8 26 0x5dc8b24bfdac29e6d5d2989808575d9c7720afca6ab24cd80988a7a8d586c046269a553d4eceb33ee82edd14eeaa3b3096e55277b6c829b0546c9d68952a1a34f2e25fa8f9d66e0552e03539d52f3a056eeb32dcd48d2c86e7c1068a7caf635f9454c7d56d77c7066a20d55a35541f79fb72dd8d2c2e534dd2e0a69c52b24b9b7f8088c38a1a5c2e69c332ca6c0a0eb7dab75770b))))
(pk 9 30 0x21e626f0113158d7da13efbe88eadd30ae74478cbdfb6bb74ea75c11a96431dd184dd57356adae5e87e3c8f185e6c6de3a6e9d47e89e6313efb91e47b0daa39db027ddd3de1b36c9f57230f88ec62e9ee87aad6aef784f98dad06ddc732a7d60d54f305274e9d65955a37c5abbb0db67d90b191807fc01f323fa4f8f959ba8f9611fba3a3101ef88f2ccae63ae36d1e6dfa5e4b17b38ae15cc677ba6857f3bbc367df4be79ea9d615811d3afcd36dbb21d18f980adcce1a6e9bc56edbb856bbc612cc473699d774b7fc3c33bddab8d2a14ff97c5856769552bfdafcdfbac123391bedcb7db11b1ffa5872a40862ce6ebfcae4d6a78ec662a758e862d54aebd088f52e7b552c473ede673da69576a58ba62ad6075da2f0550b9a46c3fbcfbef99dae1668b54e69f9884da26a54cee68a75bb5cc203d648c6a23eab5df3be4edd01237d879eebb2bf57394b55a6f0e8cf77d7743c04ed7d847cf2903d864efd9aa8f77df777ccf7357b24ef7583ede5638a9a7e6758fb50c539cf4e8f8e69782ef9f6e407a9ba8f30c915c6f759a8fba160eb88bed3cc75df6b9799e660c64899ce3afb0a97)))))))
(br 113
(br 159
(pk 9 31 0x76a6c82ff78b9a4f6334e9da6645e52dd8dfb82d5dab21fce0b3ed5d8148536417fb94731e203b74d91c1313ac975b80ddf3ac29c3959146f0e99c6e46e4ce415f6f52dd0f0c43e90837fbdae6f27a5d0f2c843fc7ef6b8a727ad99af8678de9ac41e735cd6f176b4ebf0366ce62beb1bfd5af9882110eed60b6a138cf535b94c187b0c0aff5b9caec3a9b695ea917a5f98addd4a4c9cbcc1e15cb0ac3a26bb059c8340f4b792f556c3359e5a5f52e728783c684d3ab60705b6ac35586da6edc16e9aec855696c6eb55a9493d866f31034acb63cc478adabc4deeae98c84c38cf6189e0b314b8dc0190f7c754f2dc840f7fbc57ae984376c3132375b83114341c8dcc421c30588e01f4c8df5f9c8de34698dc16f215a3427968ad1a06797296e8dcde62191583aaa9775378996c84e7ea3085e236c84210ed5443c37d630af5cc346110e94a3dae4f7280dab8239846ec60fde52e9c5de628d8c475a81ce676b79f52fc1b97e6b619c8e66f297ac44a78a0711a2b1c0f758dc6f1127bab04212b5d88f1862d65b7351a4e3cc9d5d3b9b66946d55deae89d8c1e93c731de5c9)
(br 123
(pk 8 32 0x570bd1a3c2ecbe2a0862fa64fbc7da4fb360b35cb497590ae8dd4620b159643afb8c460a63960bfe8882d6e8a4c9d3cdf8da4e075e77426072db75d52f0e1e0f91cbb30c4708f1e9b6e89ab58a5748b9d1a5b1d7f737b6a9d5fbe9763a070607eb6238c794975b8b9ca0b51c53c8ac16052c9d462fb2c1d075e56c7df147c6f1e61e2e0297ff7748b365e88dba9dbf450baed364f418185bbb11abd368a4c66229ad17ccb60fdb4eaee32d5478e61c45d5af8645bf34e111f8b53b7d63019863cd860f4aa34de1cb69db5c0e3f74c5afa8cd231e5355f407e1b5db3cbf2d734d28c5ee50ea2bc9334ef68bd45791f05f86232b960bb49e4146ba313f0dcada4518a1e72b75dddad569110fb5cd36ecdc9)
(pk 9 45 0x69076374aba6d72dbf7378069ef3209c9b44ff49b9d88e46e03139a60b79932b83ba97f2c01a38321e44a443db7f415019a6da82c4ef30775184ae838a41a6f748346e036e99608c76e8fbe8e6bba6e0a8344e1f03dd33693c55477bad00dd66922dd39ab0739b3b8c2057985eb6699f7fdb6327dbf076d53aea260b2ba59c741e3237fb72a4801a37618717c90f8af2c97d53a75125d4afe8141d2afb3930d7e5e0b00d5c0b23793a43e268c075b05a374b148fee9f504fa460b7fb04643e17729f7488c14921df627e224e915eae26170f88b8e61afdac17fd8a0195d5b2bbaf76ab4bbc87fa1e415dd371ae94b4be19ae52e77de952d9065e1d36add0f61aed18ff928f0f80fe98653aa236f0330e072bafc4675b54187d5d2309e8d3b114aafc0c3add11fd37b5d769b8a17be9b5df74c31324f75a066624f030c8281c7c02b7ad844745b8d166d28d1fc5561bd60ebac1deaae5bcbd592cd51bc7c5d49292f3ae088d5b0e18518fa6b23492f1fcb360aed77396e83ab9bbfb8eb7530d66b715d6f7e55b0fd249231ad5d820a17cb88d0e978c2eafdd6e05320397c579bd)))
(br 111
(br 98
(br 155
(pk 8 22 0x17fae6dde9245b9f04919040917728a6b2371f1cc5809432aaeca5d8c333ada48226961f2bfd39a2baf48a49df19a28334623261ac0f8abd0595ccf0aea5ee1accf1ae540f436c374c458eceb4ef379ae2b85f7dc967c5ea3d6b37a5d247c25749f54361b91b6fbeff5f949873a9259a3704ad870d40543cb5ecfabdd3516bbc2e6b05b1857db4eaf4db8dd0a12054df2f7fcb3450161dfe7585d25779677e5f810dffa1197dd)
(pk 9 26 0x46ff649cec66382ad715824e4335f91beff86bb61f4f8337ac147a971595db6468dc9d46e5704beaff19df5ee9125bdc9b46b7b892d37d9b679dbe23824e5c952afb3e1a97beb5b0e07691a95d374b9ca37195bbfe2c4c1605bd3490e7de7294ebfc104f733f387bd39baa24916db570c61b9a1f942272d520b96fc9f3981c7374d358df7f9669d0295ab9c1c5a0563f1235f9cd8dc165be931cb92bb64f930781c4cd3e31408721680fefbc67cde1c9fae8c6ff03f46a5bb68647c442e19d582f55cbd2a99e36cab0c9fec91e8114e096c4f958c8d4ebefa7787134ef85898750a9da5f745e83e3244efc960a548a3314a4cf9fe125eb68a5ee31818dc4c38a70ea7685a51779f0b94ba757c9348cd1639b9c2d8715b9f0cbfa57891b849ac1cb5e956c2c1cc2674d57d4ea3736e4bc718bfd7295ca39cf87d250a4178b9b6e1cd8d251ba149ddbbeb68d60b9721b2badd5681f7a632ba07928c0f7a0fed9b72e238dc5bb685ab6feff91b81605e08ae7c9253955973be52ff73e1a74bf6df89837a040fab3ea9c3e1d73f247360a2d3b35b9dfebba749f090b3ceffbd0b861fa73dde4f8d63702efc0b02854beecb))
(br 82
(br 161
(pk 9 25 0x5dc3bbe977bf4b378b307879189aa47d5f9bcfb46a405b6442c6db788d507eca350f9f0dbf7c949df7d765606c8719f7e0567c2e83d5514e2ce1e674b4ecc3466f087bfa4d28500aad2cc9bd4238a4ec95cfa9442028d1114cb07c11ae5d22d1978de0fce50329c470ebecce0e74f5c29eb5110dfd9e9a2581407541d3b6babc6abb223cf88bc5f6466781b8571a470d0e03c0edf6c6d71cc7760aaa0527e1eff4b1178ee82bdd46f76234dab687483b471b8da3ad18185603e4a8511392b78a1c3cd300a2e76378af046d3ed19f75d0f4edf78884474de30feea4c33742c20f43c1eff543a52d7376ec21a2b327c446dc30a7e50fcde3685e8c6152c15d98abdc5fe1aec87b4c8d3e9dbbfa5647ac441dfb919bd3e03521753bd2070503edb74aab975136f414e0fc35ae5607db01e37bba1407fdc471bb911b7829cae7c1d77ef5d41dc103e965)
(pk 8 26 0x78859f4ac4b297fc3cbf4faee890ffafdcddbbaad23bcac7c8793e4b8ddd6ab41ded0cc55a52b1a0663a116dd17d0779789f96ea19b1be85f45165d84aad866b7faffbe3e90fa23e9bb95b6ff631497a75e251ea65149551d048f995a4f71ef6db0c4736c369d788478521b6955abba75e2fdc2ac3777e594e355d67dc85e3fd4bc53a29ea3f7a168db4a4f99792871d932bd65207ea04b181e4c4d3a6a1fa49f752bc4d33b489c6e3ede0f80f2381605eada834441d3a2975bd3affe090f7d020587077a5f6b8a7028e7e823c6e1a034402b08166af101f3ae5034ace55fe300f8ddcb2c23ff81def9d5f61b42a341aa233097e8afd2dfe16fa86dd61e4ee08472ba8dfa5e02c3947a8a7ea74daf103d822bfb28dea3))
(br 146
(pk 9 25 0x17e1f028df16725d68d90e29d2ebb8756e1956f3e92c7d5fe4f8121b755dbfd77a5d2a8cea0e2eeeb2774d71fa288e197e2eefccf1728a09d4aedb7f8a7070fc8c2e12392a915c2a95e5453f35aa2be78e1577bc1ff4d436751d39a122617032492c511f23f52abd69370310d8fdb9f6922f8b5dc22c7cdac17f817aee87bcfb74c8f8e643bc5446fb6e89a239baeeb74ef4919309bb144f82869d5444dfa81b4adca3bafffa7d6db74dab31f6881e62a9d5dd8d24b2324486c8d8c8bb6dd1dcda4197098452e7c0c29b60917a149649248fcf8188e224b03d456db9f047303cb71493691f01f86e22fbd4528fb5927fc4bee5f43e50c06bbb0dcc71a83d10258c8209b46fd82332e5f81e7c64499f2d00f0dfe0788dac292d8a05bc14ebb8d5f622fb3e977f95cde171780696ac7c7eb492b35de46857f824db1f31526606570e80a7f3fdb093e03336d5b66380438253d14ee9581dba2b1713daa8ac2ec131d0a477711a4afc12bbc7f1589a64e41f0742bea5cbc077d117da5a6e1fb55144d1dd3ea456c16d8ca758ca3ced609657332f78c966076e01ab8d)
(br 159
(pk 5 16 0x7d20b5cfbe2bf5da66967d4600e4a7438defabb8a23976e95a54978508e9)
(br 170
(pk 8 28 0x286e75b89818c20196fb650f5cff2383e46b74b61ba48ac2629f0467a8ff96b7618ca2b6afa6b223ec4cb5a7ae1b9de0687bbe0b00c240cca486e88fa480b967322559a28cbec1975fdeaeb373943c539bd86e3664b0b6f79d5196577191552fa76610c89a4a5ade7a2349eb401a32ef6d7e09d721e462ef6e4a8829eb4372e4ef751305cac28ca5e8676f56572dd2544bde59888cf42a7a3fcd55c03db0a5240daadb2df9c39c748d2ad9e095f87c0ef53d75a1e166f6acf715cc2271a2ccb74a9489b55bcc1ea49998c2296b55b5c309919e4acf4f72ba287)
(br 178
(pk 7 27 0x30f56b94b0d83aa307a94ee4af14bb78cfceff1484becea1f2ba5c1cb2658abb0db7f9d3cbb76f03ca4740a7c16f4b835f6d8576efccc297e8161e57789ca5d335f8391bfeadd69240ebfe5ba6eb41ada83bed4a768aea07bf74eb191bce353150305b94ea19930eb87ee857454cc3f74d7794333b5d653b07066a54b7fb5d4994c544c16f7)
(pk 9 39 0xc31d17b467d7e263af6c49dd171fd77559d5453eda87ebb6b83a17bf4eaee2888cb3c466fb09018a75de97daa8b7d34e1f8e9e325ae493aaf52d174405d724e5a9f7f761b9eef134e599f3a87c1e04ddc75cbaac92a22e4913705adba32fa8fb5cc755bf75dd7b7eafa407fabfd3e3defac33597781cb25dea66f8e6bc9b7288fa926deed103d56d7571ef35acc1f6ba481ed85b6bb788f7adcd6178a721769f4572817a9454a947d77229cce52e51d78502cc81735c13a9ae0b9f69d636b4be053acbbf75dc2cd772998c9a7fcc2bd07c0c0f81c69d649b6ebf5824fd5835194ad2171927edd4419adf7bd8ed6b61e1aedd97376355cd36e6eaccd6490316fa4f701ccce50f192258555b07ad0dd9f236db7bcf6606ccab75f82d5cefd4e972cc65d6a7a05ca8f79ac1ba03606b7d26aae59aacd6a3b54ef8eeb34ccc4995c143dd43857960b9a9a439d7e94b53bf70557707c1d4b2e758a728796659196ed5a6f)))))))
(br 86
(pk 0 0 0x0)
(br 91
(pk 0 0 0x0)
(br 105
(pk 6 33 0x7880f92ed5db5dcad50e8189db68f1ddd54a19994166f18866d50fc6afdd8d421d2789dae0b72a5435310330f6d7614f1edd067d43e929b962390aad0f51338c2bfa37)
(pk 9 39 0x49fb75950e9f0c3ffddda9d92a4fd956a6b4cd7642ff0cc139097492a416b7086840c679eee98066bd70b6fde4a5c56575b8c27bb38920f76a58bc16537d6b9177baa3201c6e019d3485f4170a00f09cb3e2966d7d8de9e18eb9af334ececc282c84a5d333b5453424b8dc0f9d1e0929f21fdc3f74d38ea574d3bc64530ae76d769ae62db10aa573b6eab0df407946d1ae6acf9c91a95ff2587d950926dd0ecf3522f048c44650b54ce4b317647b96e674612bb2867ca11f6ea4a3c845653ca3559df71bbb4de4727c0b21b3e19aec12836324df8bdd4823b8716ef53612f93fde6b6d51fe2b718909d49a042a1ae9ad8cd3870fcceae529ac6fbef38e3ba7d1eebf4167d1d60db406a57da84568dd24c84797374563987e5317a6cb69773a92f4b26b7fb0d3ac68596a2058122019f6581e23574cc16a118462e988c318352f28e846020513b74330fc1296a543d44a6a129e77293002fa018895806a1b7e70c48e1889ef4aedd214da7c3e8dc7283d6eac0f777e49d42f23a77a6d3f0a230b5590bb5b4ae2bca7f718874de8dd944f82cb7aa26ab23bf8578ae584d92bb33825d351e26ab198d)))))))))
(br 94
(br 115
(br 146
(br 159
(pk 8 26 0x2629414b2782c56320b4862b6c3a5a7a97df5fe30512e36ebbc1bf6efabf69c63858772b0eeeb0389eb3b5dff82d2bbc162b3adf46cd193d857c9d482466d9aedf46cc9e5db1cc7aebf1be14216b1bffc8f4df3f08bacc8a46393b9d458dfe4b92686164570a318f5693cc49f8ad2c9e1952a6ca27a5d7ced4fc0f358c57eff23694ecedaf9db06e29dde47bfcd677ab0c46cca72a0443a8a2a8eca02d233c70ea40d91b4a76e9a9508d7dcfeb)
(br 145
(pk 7 21 0x63526a1cc73693c771cc56b703cb28eeb196fce2e0ac5d2efc5973a75f41222268516595560bd4ede47bd5b61fe178b969d4ecae0789d7e8a2bbd4e5f53b2bbb45d03c6df11d15377de30cbd42efb44da3e8b8c9e6d44a9531ce5b606d77aad5543145891fc56a9ca40f47e38debf1a8c45adb2b8da1cc804a7c589c62591cc7f31d376dadcff16cb36aee5719c1)
(br 151
(pk 8 27 0xb70262c8dc21ab92cf4ec154af52b864655232b5ac5e6d547aad4ab9927ad645173f791ee24f51892eae6be19545c84944732c98d68f392b9a87124a4127157d82595da0dcb3c16b1695bbd63b872beb8311ae8e413dda439616a88b5c75929557c453b3dfec56b72d99131efbc4d0b14ea07e1bf194c6a22637c2f557fe88cc192c61cb543825e60aaba0561f5427b3c8e4f4ec6a95ea49ed3afd926fc92ae63fa5ba6e71851af2c2db4fb7d3689b6a37c782fa73ecd8eadaaf9bc6a8918a5ee877dc8dbc735fab)
(br 155
(pk 8 26 0x27efb7ca549fd5b69b4dd8c8df5ce312ba76f93530462715fa5a49a685bbc658f195bdc2bb8e2328ee351895d96bf04a543bea76571c7e577a6ebbb9d5f71c966982a9b82db6714da4afd7731f3b4e7dabe5b3ba0707e214d93cd44b357091afda77caee2e29735b60b55aae926bec32cbcc0effb127a5beb552a268f14862de3854c48efbd8a6c6b90c1fac8622165167ff963e6072bfac9e2e32d5ad219979cff9d88a7ee41dd7e758fecac6354d86bfee1135555dd377d39195fe8d5f6ecf4750e2cb85c91b9c652607bbb7536bf7cc5)
(pk 9 36 0x96471622abb8d3ab9c51a4313871ced5da8551daa9fa7632b7a3cc757c3ed231dc79222e59dc2bc945aba3b9043e45f5ff1ca582c77752bdf8886d1d5218767694d865a77dc903ab8c95371dd0afbc932cc705aaf1873233fe6daae713abe8f05fc84f4e5f7b0dda1c45ae9d305b4c792458b8732719d6268f1dc16ab7c909164ec7877ff6191abe1c87171334fdb9c46afd58933ff975fa00fd48c858ce4aefbc77926381c5d5f6aa3c456e49fa75bf42899f67ef905b9e28bf57397d1dd0aea32274fd1e19078b058244d572a32aad82bb8ac6c9a83290a7e3f93d2df2f34a92e3e4bed3b12199458fee56e47859fe6aab049f49b9cc469c57ff279198fa9d5d3658caafa3dca6c2edf93a4c123555b9f6c927d9dd3747905febf44aba6715d162d5f1304aac6a96eae7dd)))))
(br 178
(pk 8 33 0x451e8468b7d06b7465630f13b3b757f88e464efd75b69c83bc9fb283a3e480925bc4d56351bc6f92bb24b6834f702cdaab212599c7c8fa3833b2c90e3683a33d689527510b04f708405a77ac778f4966a7555ced5f16f3d011d0cea447111a8c8751eafc3cab57d27b429369ef0f55899cfdcf80e52da356db1aef4d9c7395b9d65bfc2432b7537385c7526b753f8796192db195b88beabe074136f1893bac708beaa55f27f3b0eb8435a60baab90fd521ea605cd9cafd370c21de38b2a3c8793088cc8b27c394dbc3ba3c651994c5c5707e71e64df58c45253ebb185360414e87fd076e9ac5)
(br 186
(br 151
(pk 8 34 0xd25113de8b4b2fa4671c6a9e8252a19d72f5b438660b5bafcebf27588c221c9dfd84fae05e306d0fc24c8e752f4c83a8ee83f5603c33132afe57e0b1dd44e38c23a4a8523b7d9c45f5aacaf34f5da13cabec380fb70b4d3adf182cd7f90dbd466268b1b77629f68a354f4e43a957c8b4ebaf851ead72357dbaa658369381b5ba0dc452afb1848905512c87ed21c6905dd11cb1b40ac7225c87460a77bef16b752a1cc5778da6523395fb4e329dc6b3381b6aabef303dda756d4aab5154b2d2b734e585f79eedd8a1b7abac958b92229adc2b174c1de9987eca1894e1d16a2f974e71c6c8cfd4a68349e733bdf4315853b13bd3d0fdd41a3643be40f4b29a4f4ec889aeddaf304abe958f)
(pk 9 34 0xca0505c3bfaabe8f5e69e97a057f91beaef1de4a2c19af5d67d8e86a0cc6b7a75ee81fc97dabe1f0ceee32b1c4cfb4aa3d74dda7585c240bc9bf07e1722a9ea6e06c1226350cd3bb72feaf496e6235fab680531727de08c9218cf09c483f62d6e9ee591882c7724fd192a6e231987bf9d15fadd3b4f47bbccb731e73ec3e2d1d4796e24f521650dafb0b7cca6a5587242d55d191dd3757d1ea2e7c1375e67398c58bdeadd397d3507499dabb74d1e8d4628b2fdb45e28ea2e7da885cebce7bafe28754c174f53a8b235de06dae3ba54c71aaf4a1a0865322f74e463db825d30e82e0eea468f57d3bf4b089b04dae74fc632c1986324d50a7238c2f34ecf71aa54b2b76d416dd7f84719ce8cb62458f22a99274917ecc61633bca6b48d96ebcc617da7a1d5dbd1ae89d6cec31949aac758e9f6be092236b7aa296bb4935b2d43e364f7131a8cbd496a5ded9ffa5da95066ff1707e3cdb490d12cc57f3b03a8ce27b88e8b3f0d4ff4fe494910eb923383f623fe0ec8a283335bd1305b69c25b29f9aca4627b889c98e9d89fd870cab9c6a7b8bab76aa3da55fbdabf9))
(br 161
(pk 9 49 0x194114fdb8669782729b637de950a6a93ddaa87c557c39a738866638dbae16a2226a6df7af57ec6057d4b3acab6dfe02dd37a3ce7cc29bd55f11013dd1ebb995778ca1d9bce58a8c60516953ce28fbb740aaabaa1e6d4b82197a5b8cc54f5ba87aaa4f0cdfeea07750cd36bd7fb6b6d777d634b02f150c516ecc8a71449cbfd1edd1ae591dd7aff014b02a3f04e4c70b50b627cc4d3ccf7fbc22fb29d3675aa8ca1de08b6c3d8cdf1de7d393d99a63ee50dbaff555b6c60a87d0f7519439d5b40a6f4b86c0ccdb21650287e72c6969f4796eaf89df7b19173ec37353671449cf98c76f0e9ee956b7ac22c144fc983d683232dde4606cb2b72ef26b1a55f797b14c50ec5d555d4daddb123df26123c65ba2e3afdcec06fd84e029a70e9fa3db619a5a5f5dc2e639641519c101ab44ec44e7ccca02bbb6dbaeb69)
(pk 9 34 0x2fc58a2c4cd90f45a2c14dfe4155dc648ceb1626fe489f61166451faa98921f14f76eb6cf90a322abfd0f695127ff72a4b753acf9a8c71829b34e96479f5127cd41405190bb92dd2d2a8f57c0aab5fbec4ea2187753a72ff0e1161f12a60ca07533ee9b1245d206c8b821d57cd329be50f73a54093607a891866388ce65325ea92c5c727aab46950e944a44c338a5de328583635474367c4ac5fb1fe38a2b391aacc540cc4a668ace62a4594d34a962223a3291b7befe422228724d481e04a619aee35517fa5b28e29e950e969f222120f788e6fad4e39c814f91993dcd0fca696ab79c55fcbfc64a62e6203a4d153317453b54f747bad7f94fca2c3eaaaee7cb6ba8234b516ea3d7e02050e9c7398931c2e7df655ca917e9ceeb0c4892d3ede18d5aafb4cec022d3689a3982a07027129a51c9f54f5ae8531c621f3dd2a2101fea4f3e1709c669b04a58880863d230eb743c9e6d58f52c898885c33fb4ddff82277f60a5bb900fd69f3)))))
(br 102
(pk 7 32 0x64572582262e72ff1756e5b1aa7c3560bfd1e39814a4617996e6c9f7d87914086b0ef15fbed6e2ebfc6a9f5741af42b4496c6a87a7e592f941743eec8791511baae17c6238fbb0daa469baee2b6d4b6dd33b6c5b39a29b8ddf6159319028a5afdb93756ff5e80e8f2d98a93db501b758d7a715f836be9ba6d770eadc5632ab9f09c3d7612e700d94a631)
(br 117
(br 161
(pk 1 0 0xbb)
(br 145
(pk 8 35 0xe8ea0537233dd2ae9d5b8462d74d943742b6d86832bb749c5735e6bd17406bf806a40f2762b0a57ff4ced73978aba584e7bb0d4be623875fd7543ca4744cbf11deb5c4c472cc1ea87db8ae6109dfc17ce0f84805ceca03daa4f391343d4bf63a81456ab042bf12d8b6b229311cd9d07b75fdae6a913ebadf95c148779c1facb0e94826545a541d44930139f55b72c43c9cca525913efc276e965b5fe0c87fd8d52631278bad77380694472bd5b779439ea3ad5e88961f8246a39a0dcedbb70c9ac12d71a9157482574dc7d4b892b0649aad861f8247dd064b6b01872badb8abb8e78afbd4037e7df325ee84d4ada42b9157f5d69ad86d7048badb799052cdb36fb39d83447d7d8eeb745875e22702b6e95d47e37)
(pk 8 30 0x6dc3c43fe49d84f944f6ad7cd6723e932204138df74f9d72dd1bcd95c332777a57daa07565287658036f23652f6ed44835ea8899e2bd5f91b280f02fb7f3e7ec265fd2c8e4b8ddb407e59ad76ff758dd0f5211b95eb1f711d5f1cc1545d595c065e83dbaea02012b0779a58c28dd06a3ce5bd5838ac652a57a36aa3c6a07b9c13818ddba39ea412b83fbd618637e57dae9503c4e29c612d9057ebd8780ffb04e9d43b7de57394cead5f2087d7f5fb5d7aa380cf747912941866bb5179c5)))
(br 145
(pk 4 7 0xeeb62896a88a1f7aab)
(br 104
(pk 7 25 0x18a48315c670b03bc0c8a2bf54b890e45354d9a95c57b14598e8861fa148ef4929b2b0add617078074ae77fb683dee7118a5d22dfc05aa19dce020f5fc980707cfaf40af9017d1146e75aff5628c6ede31)
(br 119
(pk 9 34 0x3ad0f7545079587cb6892b85abf0fbc4ae891d51b9e37e022b2dcff69bc8cd7a53dd7aff0e4f91c1d267dfd03f46b50e93d1e1f88f1b8c2b714ed77db75e28908f362b0686bf50f1741a482b984a1a3c5c960fd16085a1ed714e8a9daba0b87e244d8bfd41837e42d98dd9c0ec115d1c788b7f19f1de1e4f14e72a55f9adfe2746e952baf488584759f46ed7168ba0b15b74de021d4aff7cbe82117014fa566c3fab13747965b41bec45440cc134fca8edd7883406878afcc1d1a6ade6dd17494511bf860d170bc56e57091bb1b8ba1e0d33bedae13b7af10e0d19418ac4d2d92c82daeb77ca94043f7ac2e062ebea2f3945c22705bc57af3850b6bb8b61c656e14f14d3b751b8ee43d3ee9ddbe2720aa2c9da54f72791875ba0f004381b6a751f0568dc0b188efb7ebf80f5721e6a7dff0ae9487fcd5a0d25769617e5)
(br 86
(pk 0 0 0x0)
(br 105
(pk 6 37 0xda7dc920be82d8cd3bb43874de311183c771a81a24756d238932b62c35dbc407c52940fbf153c944afc16f961ac75ca58780f9b0cc03a236bdc4c85b6ff6ea3dcaab)
(br 103
(pk 6 30 0xedba375dc1df4f743b3970f38add51e2642ff2bb7431bd7c96d1222a54fa6c3e95085cf157f)
(br 95
(pk 5 22 0x1e64b6ea748a4e473ef102b1b6a6c44b631378741e8f7d015fdcafb)
(br 159
(pk 0 0 0x0)
(br 155
(pk 4 11 0xa3ba89d7a835dcf75fa1e8c47f21d)
(br 171
(pk 1 0 0x2ad)
(br 160
(pk 7 22 0x1cd760bc46a1f03accf84f06321af3e0e4fe50b5fb1a6cf7459187e4844b616ab5ba9b6bb18436ebf7f916076d99f2b03ba9759f960522f283c9f38eb77ffd8f7a55e80590be56e54bd2e83170a31dc7345a940a2e9bd7af9e7)
(pk 9 43 0x9e0c39230f24ce4e93a063513a371596c169b630a4fbd7aae9213b8ebf52069e9e6bd22455b09cac8ab082c9ef28061ad1951cf70e47ac7088778a4221c9e0d4dd125b798ad3a2d2c82de2bf75915c8d793aa385d70a9b089d75c0e06356e96cd475e961077cb9f03a7414084b087030596ceb13f9412c610c2af5aa578b1ab7e721f88813872109fcef5360796857f90bba2f4a1ba91352cb60cc0efaca92c93d40395637f806c16c73e831dc0aff3956a96890ebd0fd1815e0c911391dc8d0a8a9d6e96c49462373ef75ac5ba27456ba9085265843763ac89aad9f10e7cb69d04e75a3d41cf8e3c5a148c4df351fa81d8e07c64b9b3dc1deff670781d77e8d7a96ff6eb860c336bf383867c0e2c16870f80cb6d9e85221fac48c0a5d254b674a5d96fae92e701da76476d2dc0f13d70af5191cc44a874b235fa2d6ee7bf8294515b9438c41e23afe0b2d95ec35d8badb6bb7433075464f4eb555db6dd588c8d58631079d56ce3b5d6e23afe22bbbd7fa953ef9fb39474f16f)))))))))))))))
(br 104
(br 121
(br 155
(br 161
(pk 8 21 0x3b4eb8b38966cd69a78dc2dbb792e08fe4f85d5c3977142d6d8e63b8df13658b6e42df7dc6eef85d2c0afa39574be9e5d96e34c1bbc963fb05149f7f3049fa3d4695d0ab315c7fd849e176388dc9fbfa2a347f3dd12a9c9f46eb61d778ef771761c0f1a850d36123773f221b3882d0eaebf27cfa0df4c76bb2d9673a072d85e2514777c8ae27c6ef95be00d6716634b39022d95df64f0d3115e27a3f5be5fbc9777a535148ab67da1b00d4d8d6b842bd6f2f)
(br 105
(pk 7 22 0x37838b7cc5fe579add9768afe72380ca6d71bc1f95e620d51c3a10e95dba825af6201c689e58c5917f7c513efe5fd63f63b4312d2f37eabad46eef85aac4f70fdaf2cef8e8a4629e0738fd2c237a5e6c894db90fe4ba7dfc978a5fc24718d2609b79c5eb35a34a453765be46ffafcbfb94579)
(br 98
(pk 8 30 0x23d8db56f717add36d8fe1ddabf5e9ac3ad27394f5422890122e5ddad57f8febd5fb6135b8e1136c6a4d5e291744e28554b8d6ee3084d6c8a2d9342c682c37914f09cdc2d8713237977625b7a377fafdb6bb4682dd69880626ed9f2ed62857ffd8716f008b51be3fb19f404ba8d2267d778c27d8a5b3592ef423fe1fefc169bbc829ace375defa03c6e86cd4db34bb91667d3ecf9aaf5762cefcc6272e1d6355918b908230b7bcfc8c1bb1653c4d12794557)
(pk 9 28 0x69b679472d5913bb5371479fa8b1093d8c0aff4b3b4b116fa340637db60756ffade45705108473b9f7ef2c60d648a5710af62cbc6d93d640a02de89c05faff633934d7dff22ba365c2d2e85ee385dc559029f1162d45294f4bcae2db915fe8e66c2f05016300e5dda4c57224feaebb49fd4fa22eba7d71db55d906ffb1ea3fdb75d1fd8fe45897828df2e45a098fef073bf0dffaae9d71bfd2e050245a7e6b6d815769779632f2d95de052089df416584a680b365785f3775ad84ea9e029e85e8b7697265d9a7b4381c5a05358df4dbfd37228ba26830391ddaff2f8d0b7374dbbe6986a173e17815fefa792cd3ed85d6ba94d4f5160e26971b217c6ab9f4aebec58151a832b8ea5a3b82d9ad608b397237fc7f0eeae4b86873e96cd5362c89c7734e2693d068b4da7e10ad8b7d6f45f8595d8e4bcdc3105b04efa255d1b8d46f97f925f299ac5d7c84feaef450842c266a44ab8d71a139b41ba75f8ae9b3b8ae216a8ee414d8d4d3de8056f42cb9f40a572df18a5c6158cdcbd48269713c4815168dc629f18e9f1089a374695d061c2d5f87e8b4dbec52781d7a9bb5b7771))))
(br 145
(pk 9 28 0x7658c72ff15cd263b9b508609d5b4a2c7f19171e0ecb13fffe9f57f7209f2c7cb4635be6d394860b4dc0d8d4774b7fcb91e1c59e76089c646398d3d8cc5b56aa75d3b1369caec9b8a89038f96205209ca35c72ff2c6f449569f2e589844b31d58e23f20b79563a5e075b1b4b7e2ef48ad5479f65f572827ffafe5b5db55144f7aa47d278e62d075bbfc4f9de77583165368bdb0df563178aedae4546f294a585fe6c6cc1dae83fa9eaba413b49cb102a6e5cedea7d9f84eb75936eec976be09125b2bdd628b20732e4d7966bb1a2f28fab2a4983a0cf55b98e37cb27bc6eeb4166b394b0729037c1b8efe2966b292278d58653c3b7f25b194e4b308b333074de37875b988a4af4ec6857aef58ba8c2e2db159e29e1d2ca344e292f5f9c3783141525793695ba3ce4c7634574d3696b7c08736c5ce528a4f755be2e27aba1fa2a3ce45ee776aede2177289db6fa268bfb)
(br 115
(pk 9 28 0x9b74c4da58e9affc5adb7d089ff57ce17f508a6da69ffcd259392c6257185b68b7ad76fb174274b175774bba82d122b46e9e2d238e99915a5811093d588fc5effb93562832046c2637a8a210be58f2f95922ab9c93a5b1e11b914502e9cb21f2bbef3fec43579029ff7e30a2c3f397ac029e399b16b5548079d323134e4ecbb9df2fa578d45ac6590f9c83a8f2f03e8de6e59769b2c8bdf43e2d6370c52b9306109c3aeceb27bebd6578d4bb237524fa8de8dcaf589c89aaecb01e3d649d9b5f84e96b10488e0fa9174eb6cfbd26d7aeae69ce32593d52f5af4e536c6067c11e2c5c1095e7a622be9758b085e4ad6743b8e83b985ee5349ffac9ffd842af11f3dbd31d765e864c4af4f08408620af0db5d470e61134c75fa59d6eb3e1dcb327b78777db57185bb7cb174424f632b81b4cd77aedf65651cbf757fb4d779eb3ba149e428690a4725cfc3b8b90bf603f2e3dc731a7c9e214b5def9318dc18c7a7eff6d9e57a057d4cd7602e49f9b1477d8f189c809a68eedb4eb1aee2c9)
(br 105
(pk 6 21 0x36cbd6e69a370588e4f696d4c735ac423eb9e2daea6a90876931c799601abc770afe6ed856fbfe3c91c7901eb8ded6bb27c9098c5626a3693b95f6e7)
(br 190
(pk 7 30 0x632f0be0c0a4f158b61a5746935dc6fb77ee8f0767c0fc851e8b15c53954becfbce729707fa98d2e72fa710e5ba5d165bc109dd83a4e3ac2131609660b15adc0a72275d9903bc85a27293cb54e2328afb55a5efeff2dc55ac824bdfe0f89d36e218995556b57f0763bd)
(pk 9 30 0x987059c711caeab3d7f2db7545add1e52296dcf8ace49f197ee8b31df6590ebe414f19718cbf9c08a42558ee3a2253364c27aedaa7e6d04dbf9c6f8b0b63c27cafb752f4ffd31dfbfcf12fe2cd6bbce4af92bb1f5b6c7d5f6fdd2e8abf13b24843aff739384de48de4cf97dd5d5dd56aaa97751582d3739b8c10b7ce91e1f2f04cb272e995c173e6b632705a3e4421d707536129f8b7261897f29b4270e8c247989b4ae0bbb0b216877c889057efa8b5dd6e892b9a7369c88eab4169bcfbcb9dff2ce7114c4c7109489cdb8b6a8422e9e4c79210eb92fb943b2fd76ae9739d3b067fe339e5847093697de8328a106ef98f3b1ba1b55a5994b782c0e56852d8df27874986d8716dc4c73ad0a27ce2b78ddbc6f9303f393dfbb18563a4e15bac97f810db2b16a74ae0b4dac427aac72d7e9279194ba2aac2bdb68f09eee59c72dde4e20715eb24135ba67176e3014c865c96f1556bf7d20d4a4815ebedff7f))))))
(br 115
(br 90
(br 86
(pk 8 29 0xf158f1d2dfe612cf77c7f5155ab9d663be397bcc6ff350d5ee1fe6ea381dbc1a9deb711f24477de17453dcd61d27bf262aa393d7585559e038d7167d361d7c751ead3e42c59ede4f7be03c97cbea6d7a857c71fd473e67a8c921a533e6ac07598186c037780f3d37a4a77adfad5dc9e9185caf55a75bf5153315ea4f754ea3875f1cde5ef8911280f3bdfbc49856ef8ea3888d36f7d0106aef15cd637)
(br 146
(pk 8 32 0x3e5248e7e72a2aeb1b6aab6dafc8bb76b99c8c55b7fc9fc7097d5a2a9373d7f9b0add2fe09b6ffd14bfcce23a29fe8f7c8b91b0516b7352ba351cc828a69c4e2d5f884d329a4addc49e868a616178df6f770bc6b7787fb96d9a68b2442f8e2635320e4e259ff28b5fac42e52bbadc5e7f57124ab4b58c6df1a98235534588f6c93df5bbfc23a3f4513df7e3932de63e4a570e06a1d6e415dc8db53dd8d1634ccb85f7abade4f155d395d360b25a7a7f5f937f577aae7c6baed3d1aac65a49c4350e4b49fa05ddc93f24f8394dfe3557482643b86fb5c7ec6bb4fa28d55c71631a85df48c426b2bd3eff29aed1689b69e613e40e7fb8a2863ba68afdcb44d3f0fca6592b1bfccbbede2edbd3c0d8b252aaef55a0b0681)
(br 151
(pk 8 23 0x35238751637c963d38ce44698e81f0fb527de8ae2d6351fa0b6240832af0b4d91e1d961a8cddc57017e4045a969b512254b900a5949bc6afb0cd765751460a55c30c4877ee45dde722bddb04bd1cc780bbe50c0377b5cc107ed52d364f9234c520fb79f466f9bd1cdb1da9f23a46239b03cb21b01d5e6125913787e9b5df24393204890b6b004c83be38897bcde589ab1a6c72b159962164d977ab8cb858326dc37b196bf72b81db3c6663ac5aa921f3b8cf8238d145de89edeed4021994cdc0257462ceee389a8570ee4169b35dc29e4dfd14fcc5)
(pk 8 23 0xfe00db93d662f63042598723124b30ede26279bdfba25568100567441097c588eef00a9c5023f966339ddb6366bf27a6ea201d70cca66107186e4bbe4650d16c76fdd456b435d681cd416034a2a715d682c619b274770b49ec9126f5f4e4664f05c52cf5589bad45ab83ba7e1167239362050ff2c6f44949ffb54377a9e27cdbbe2bcb0fc1fd147899f49b877db26fbff957b513166cea227ab839ed4fe44577fa78eab7d3eacdecc5724a78de75def4e6d4ae2f23088bc05da88e6e1b08f150cd6b52cd4bd0e2dffe3549c6318cd3f0b452ef6c2cc3a9e6f452efefa5b1bad2302248a7fd3d2c1f97adcff59a6c6a2bd142d1e416d8086661f9))))
(br 66
(br 170
(pk 9 28 0x17b2fbef28dc9ebbe771bf612375b2723911d36493b9685bd342221f587bc94d8fceff508847effc88dec54cefa1db8e479c8cb548f92b17cba774dcf635742e22af08847194cf7872216f636c223ba7575f29b29ac4ba27a775e93f4b57ab86f6a95e2e95ec54d11e4457bc8e918e536f9ab0d51f47948ad8c4f1badc5a5703f1baef07fa397911dc2ab0e63774c3f297caac4fd43a324c5725bdd77af5d464db22eaef6ba6fe48c3baf4843a6113f4cc9ad9249ff7ee7f8b8f79b05b6129a536bbab68a42252210e9b7f6f45a9b7c82c03de63c22a6299314cd6fbd1e131d185b617a3148dc9744421a7926b29bf755b5e7aea109928e324a30e31bcd9248d2e32530745a895f84309477c37a1c34735c931c8d5d2095d2ec6f94d82ca69e388ea3145794c3f11cfe14ab29a2910840ef8dce7915349ea37758611d67)
(br 146
(br 180
(pk 8 23 0x8f75574ce9e918462b85a4f736bad1b4acc6938c2e535160be3baa2e6b47b915597bc69a9a2622949373dfe92df0ecae8922e96ea758aab29a22265ef7c78765521d88a7d1e14e3dbc2e47b9f1492daab636a96889593c796c61faba4b260b15464c76e6ba314df8df45566d33b4b1c7929bb64935d9dfe1729a4fc51dc8fa2bf55a7e22e113571bc2e9254a7e272bdd354445ee19292637877925445c297355d0fd2d3f6fea437b6355e63d09d5fac791347a7ed50df63ba68d78c8dae1755ec203f8f27e2aadd34fc2ede4145b6c2b0b89fd7f964a637d135efcf5f091b9)
(pk 9 31 0x92fa329ef906408737124a30f9262c2b97c92af7f9f53fbf0cbfd143ebf55a3ffc88e5caabfdd4065aee27b9119ca5a2cd955191fc8dd4735d286bbadda65557715f64ade1c7aa5e8914b78555b8a80b5c4b6f17197ee52a644a2fbec28ae7bfd25ae171f57ddeeab29ae12bc7a16a7e646f8111db68b0f92f4422bde19d523be4bad14cfe177e48dfe6d28adc2e472c16bb95dc20fc3e6d29a0fc5d3c854fe3d3e465ef822785ce456534fd9c020fcba77bbefa5705aefa4010b4adb64114a325dfa7d444b89b82dbea43b50c3231c5036ede49f969059c99e8e1240b6d1649099913967e9436f3acda458fafd444794d0a5960b4343b6f7c9b45602460b965736114dbc1feb8640a789f560fa89ac6524af55cfc47a7c044cef996091b787e0ba38dfa4cec7))
(br 194
(pk 6 19 0xf97ac578e91a588e88653f82521715ef28f3dcbbd2fa4d8629b0f5a4f95c453a71c0314e4da32d8439b083b06dc47cb4bb6a9d5ba286506e9d1dc098475b498ea63acff4f9b)
(br 226
(pk 5 21 0x57b549f9572980a2d2e3ad18573e36d1dba6174f2942806293da39eed230aad)
(pk 9 41 0x286ff4b0ccaebf05db0b54ae671e659d67d4f9237c5114734ebfdbe6c9b5308a7db4ac577260fca3d0ee018a44a2f474bd46722bc9759bca617454f335a3fd1c268af25ef06649bd0e89af1c04a6a3a3cfb147d2bd857ea9d6e723ff15075c3652a3be625f581d456c22695cf1c3cb7f5a7d60a5a9a36af43e1747adca650c55457c9c8fe69aa70ef2c43ad84a183b3f7d3594a2c7a28661ea0c23fbcbb256d918ac6df575e38aafabb97ddbde7158ef436f77c7286c12989a8808f58ad78e2aa2538be3bddeccbde294f1c47286fddf1c4d4407ad0553297d78e86d1def8e5f75ddbde50d833e535b0ba924e5bd53adc383cb86f44e227b30e3cb88f20a72ec942e15fd7152fb8749e5301225ea25cfe0a6d45f356a143ca8c50fdd6bfc0e8c0e2e222f4c3f57713c730db8e324eb5638a787453be748698c9fc6d4454b43e6d6d99e494c05370091e1c8c37870fc57edf4d94c0ef666d33b865f0e8928a9b29ed936a86572b0ef0d80e43b8a571de4a6e4b0d3b7cf93adc6f458cdfe6d29a3bc6cd7b8235aaf48d6f5c7af9aa82e2b3c83cb813813fc04d6a381516db07293c8f31f24722e2bd18d6fb1411c56f9b3384fe4876d26d4cad457a31b7d5ad2f929ac7)))))
(br 70
(br 146
(br 78
(pk 7 33 0x4ee39b25e8add771f774ca48277dc4239a2db679262d138a7fca33e13717cbf71fe640b5cd6179f67c27029b4b08a983f6238ff85ee63c2794ccf388f62baa4784e178fa7d364eec4ba6c974442db459663ef919091a7192c9c89c5a9d5fa6d76dab5dfe9f04a315e52b16b88ec6f5888443e27721fb553f923c94d3e026b4da5aeef7)
(pk 9 33 0x14723c933e447dcf28764fbdcea31d9ad129a6caf1362e23aad7190108869a59ead63de4e3a7a17923dc8f9fbb1d68a6c2edb45849fff3df0d41d775b8fe41196374ce41abdc863d0256414f86f560d9dd98ad3c7dbb3574d3905b639a2df2029b74cb24da40314e227a33fcaa88e3bc93fdc472d30cfc8d6268c2738d5a49b1084bc719b510964c4d224f7ee23bfc8dd309bcb5cd6094927dcf511f445c96fa024f19559eea6455542ee9cf2964223b55f64adc8c8bcf73be45ec69b1180d17093e127dffe23db36d64095323eac452125bcbe45ef729c21d30d8f74938aec4c047ba895e1faeca32d7e2d7f8251e51e990dac8466d27bed79f8642384e71daa928f17d1c5395e3ceb870fc0244327328fc93f6eff05a75698f8f7465798f2c0eeaf9350210f7f58fa388f1611259aaddd3388c904ff02d72be7e1d48d1530af211727e08715213a32c8c9f47c5ebb7f84423166c4d80d767ebf1ab3f693589dcf47bfdb616a39905f456aa8ee9d2374d6e97dae219609e345aad821102fbc8433245d73dda43f530ff7bd14547b9a4118e5a98b88fa28a531972294f97))
(pk 8 29 0x3e8fe89e4af1dd16ab29af45d169780862b1f3e7c9f7232dcdbf92638bdc2b0b8e2f3eb00a5d5435298ac775e85fa92c122b4fdd8bd2f10ba68b5b85ff70f9efb8aaf4a6e1072fab417c7b9ec6fddeb755dc92250d58c3f0cdfb9d6f404eb794fadc12b5aaaf5a7c85ef58f7c875feb70138e24c7cb636aaed3e1f9a6f2092998419ef9c8d55574c2e46eb53c29c1791b74f85b82f5853810a77908f44a19b7f22a8618f5fbbac569))
(pk 9 38 0xeae20cc5ce393e3a45bebedf312826a6eefbad6780f8d6255741aa394dd6bbadc2cbde03b3eeb3dfd605d6e161c1ddef0394f9282e9e3be0d429660f12f5aaae9074c81d6f24ab2233b1ca5b08350ff5351abca61fbedd342e927b7bd2445c9465b098ec76aa801278b3730a0b0f94c1a2696eb2cf2b8a68723d350c22ec77129240093758d92bbbe470b94d4b838c2abf5830a362a076c2a41843bdc07d2334770c6e03c7b5680b984c70ef8a011c3cef2cf570fe57676ba1d87e4b9841de3cfd0d45d4d2cf8dcbde62a15d4d7585261fb11237f59df638cef58c23a4ba7b92a174b1d8617b996bd6ad6aaae16c33c710ec7f77c610ce1d56ae478b91b9142e97ac4c86deef8e3aeef0a6a512a15539ca5d6646f14354f709a68e32d867a1aebd7f82d7e961c6c87daab151dd308f8ddaa421de47af22229a124517228d330c92375ef0c2f587ea398eefacf11b84f5a1afca1749b556758eb1d6c2e14f4a70dba2756da34dc4e533ebfd3722c63ec9321852ef4eb1712827128e8a292fa23b18748c0a7bbd61f889c98abec5389bc94d367c775198de1b2f21b1d5d6b7234baee2f8dc3b8223cce7b8346aefc4adb7d3d4f98e534534741c9e22c163b5ad55a8a29e662b))))
(br 113
(pk 7 26 0x670051b83e58629891bfd22f2bbe75aee399b4b8ad3c3051af416bf6a9d66f46ebbbbe2b4f5b1cc3b13fd6d2ea2b8747e223ecd978661c90ad95e37c77292259c8ca68b733279255c565e82aec1e9776a35aae77d6d0c40f028df63ab7eed27252937a7521185fefb738b7062b6dbe866028d0e499617)
(br 105
(pk 7 37 0x3ad29a7b958f79c297bf1ab61457919dc4d663d704b6bb5ca0b1df6d03135fc3a4f19d141ef1297e46ba357f6ab687e8a35137578874424f4b1991336db7d9bca5e751478c5a57653)
(br 109
(br 102
(pk 3 3 0xb6b724f7bb)
(br 145
(pk 5 13 0x8dd7f2581a0efe0798e3502838ad331852d4bce8ae5)
(br 125
(pk 9 30 0x15c29de4b3758c299a143f05ba6916475e94a298e15d4724bc04b896775f54f31c178ad2d552cce28926b4c7675b394e55b4629c4941ba947893ab897a7d7a2b2ba5e285bea1217bdc758ced72f1905888bd2f4dc5032296c441217eb99d3e4f526990830baefe27c65d64c22e2a951cb317814073bcc2a3b04338a052cef4e384659d6e55887e57bad24b3912229706ea9e82576212f449178ece3bcb08bff25790ef33b5db0a78e60bacbf9d634d7fa3b913e4f966c7263bc12bfcbe0f7c504b94ce0d638e2ea820586706b61d56e7c9870d610c53dc06534bc12269f07bf5dd4475708fdf5d913b09d607186fe07599d53c0f33038366bbd6c77fc7a05a6cb2f1234b4183516715dd2e69a66389793e1ceff51e6ddfe0ccf25651cc95cd4ef8bceb1087e078a999a69ac4c65c27b93cd72dc489f5b67ab3a82cae2b4cc8c61e7)
(pk 7 28 0x9f5e866f79bad88f1afef9354f787ebb0494d41a6c5e4c2f99bfc4e05626b69f44bc8c29989c265ddfd243f96474a717cad87e9eac5ca998c25352cd6bf5e8f3244eff4d9742f22ed1cb25159c0e79ab09a793f71c9e93eb6e14cd7e834d8bd7a6aa7e491718c2ff1393d57ae25cfafc5e5fd2bfd24d64f635e89e15ce21))))
(pk 9 35 0xde1c89a7a308df36ff5e93cae7ffcbedb6bfa2039f97a65a5ca9fbf448ac1a19b04ae211e5bc5e311e4152ee57f8d457b5c626bcf99cb6f9690ccb37a2775278880fbb6abe8051b9352a6ca62fe3ec6e638fba9aec0f7c813c4bc7d8dc5f36ff5f9ace718adc6a3989c1daa1fafcbfbe58ed75dbfc039b222994ee9afdcbfb91fc737a570657e9de2d034dc165715addfeda9ca2dd43a330981fca01e048e03de67f5619ca77f27a8dc981eeae54fcb01de4039f93df64fcc5476b8bc17bc465d3bfdb55ffcb9ccec7628dd0ad26902b6a4113a157f5299dae4f4fef5768d0561e7c18deaecb64f5de8b06a5ce5fe0b15a95a5f57e79199f66d064fd7f9673bea997f1329aed362d03c3346a7da68a305ebf75ab3c86613f8c5ead43a0504d5a8e85188e59dda39fb1e6fd76e55b89c5fe7c66ff112783c67a2529328cd9372c26faa52098e96a6831f0880d489f0fc336b81979bd159bc3a375fc5b17fc96106bedaa4f1113a95f40536311329d5c549))))))
(br 115
(pk 0 0 0x0)
(br 102
(br 121
(br 105
(pk 9 30 0x3e806dd9b884586437095fc12be3f3fdb7162bebf2f459dc7b8afaf9b412ed76516ffc657ec469828c47329b2abfb6de61d189f5ee5788ed22beef7fbc4e5dae501dda8bdb15ff6be293b821c3b1096d357a1ef10fdf4e4563b9ad5f728c718735f4f2be4ebb9205e0ed2279297af8c59c34f0c91ab6ae5085f7762b9c50c6b3842438ed723f9c582057fc6b8635c49fe57f876ce12f0a68713bcdb0826fee71c847db7d262b984f70d474fa9b8abb0db0fcd4773889e54eb5f967b8514c31d3e3c4825e6065fc9757ffd3c44f0bfe1e2b81cd536c15541a8a9287afc57078dde7ba2bce12115c998d130c61d1fa976d9c74da2c9b17be931587de20516658c9378da56ee533a980563ad3eb45109a8e687a372fea68269574dfe8a7b8a718fd2f9b2b9f414354f2bf7e57f74f20e27ab)
(br 145
(pk 7 30 0x6d93d3d0fd8d569701db845e37c5687867e185e87c52ddc4aad4e27b04ba2cb858c067106a374bb0d0f15ee956d38ce5e98b0c076644cbd1b20e61975ba2d5230caf1d1746789ae9cf1c62727b846f81d6433f94bfb58af523961628112c9ec3feb858233d7f71c1893dc44d168f387da52abb)
(br 109
(pk 5 16 0x21e42bd1a8e6036d5fefb5b8c92d765e8ac6ab3fefee7)
(br 119
(pk 9 28 0x3927ab2ae579cbe3a3d5602aab847f15e24e2d2fa9e4f5665b1c496ff28df8092efebd2a755a6a895b4b91be08b35709c1b104fe1c5b74cd660cb391fc721a03534fa2c9d95b968f5595cbc304e229f7512daaac068371569458febf5725f196627268e4bd390e01fd011d72e01978baa40196cae1ce4f7138890657ed27853457a02232e579fff6072f55fac8350de2def0fd062d870492fb60d60c736f7cb22e373a797c7ddb1cd160432b97b84971e17a3c1edc5b879f16e958dc5a598d58da607724b3925cdc75db8ac080915cb2c2354b8bca5564e07f3e57a0df68a2bfd389f4af7417f351fe58703ab92cbcaf633881c5ff4a68c138876ef68086b2e3bfbb364b98e598d44e8b3917aef77d11f4fb6e97022f2acb6639ee72e134d16023575b366dee9ba560969a4c46e057f322cc561d6eaaabb9eec632974a92bd68b333c59b15495eb48a7511a84c4e9250d6e51db2f27c3c61)
(pk 8 32 0x2900c3c5605391a8745e6b0fd3ac61679e584e7c3e30afd7a635b0beedca43ffd366188f87ddbfc058c73f57f9225dea1e12057939f05abfdd5fcb4366fc7f0e398b01523890405165737dfe2bd1e238353d73ed97f971a6ec6f8a7117fa6b45e7f95c5d5fdacbd7bb845b1d09afe7bcbb87802978af7add7fa1ea48f134a8e9cb8425e5da1f97f05eff0eb65df2495093ddc233cdd1d0b32ae4610d705ce3be19fe69926bfb0bfabcb72dd335b9d3d5db850f0e8bd4da24f43a62194f28aec0324a3ba832789fc2fac64943dcec6f141969c3d30fb95da9b01c50050f8abfa5938bd3c61e2de7ab)))))
(br 145
(pk 0 0 0x0)
(br 107
(pk 3 4 0x11b8bd4a4531ab)
(br 90
(pk 4 9 0x119c95d8c33115e8ca1eb7)
(br 109
(pk 9 32 0x923e98606535e3258c294f439ca5c5e3df2a094524ea8b8a6de85eb600d4dd92cd4618567b8bccee5595ebed1459bb9224cb2e9cafbb53d6c724ad8b537192ee7495c68cd645618cc8dd267c0acdf1934edb7c1ebc55555ae2bf582972ba5af7745dad8ac17ffa55768ad5173acf5eec3c2dca80c9ae78e143de5ff6e2721ebb27bd65701a375b89d7f4db76ac02bc2270ebbc96315a66674293cd35b82f15bbe2ea5e606d511c0346ebb60a5cc727bcf746a9d2da7d06bd72816e48fee9caa66f3588c29e99c4719e1c564f3dcd649dd3749a16ddf17bc57a9d1f23bb2952754bbb796490700de4773582f29a06bf1343e09466724d88d44e9d636a81cae35dd7da7d7a837296f6a5df3c3b6549e69b84a1b056c56895b8c85c2bdd878d5e141b945e895e9ac9e038aab21)
(br 60
(pk 5 13 0x8d0f2beb6e7af5769d6e8f2331e4853e3fde4acbfa288456790257)
(br 58
(pk 5 12 0xe2f1747adb75c22f524b87afef2fb418883bca4f)
(br 91
(pk 6 19 0xbe0da57f2b8b64dc3ead2e1990fdd27aa4e54a4dc0b957607a22c29dedd5faf52506275107033dc9e17)
(br 161
(pk 0 0 0x0)
(br 88
(pk 6 20 0x25d1975ed7d3ef5966025b4dd7743c470e8c8ad1203175f4462afc4776d44e329e92f1b9c95d44afafa1ee517)
(br 151
(pk 8 34 0xf2510192e372baf48297e887e6b554e48de4672b92e37def0d98b74d0eab092882a0d36fa028911c2d95c966a7141a241a032cc3912053655b9267b874788c543cb0d71afc1a9b0113aeefbba0271ba95774dd375f12d1b966d5230e729b76d1558488bed0602fa23874abb7c32fe01ab2b009742b3279a779ad62793ee91ef1232a2530f2585b962729a3faef2bc09355e9c53602bf7daf8741a3959bcc4743d12324234a3734ad8492d19c8ca1e0289bb07feb)
(br 101
(pk 5 15 0xb2d2235f7fb744e3ee19b6d0f765aab7962d93)
(br 103
(pk 8 36 0x23ddad56180f5fe985e233dfd6bf8952f0afe11f8ea9ac32ffada83bfd70a676e7d8dc17eb4bf85f6111b9e950a9cf9d3d6730300c4c1413035892fc2425b8d62caf813e9625e8b4aad95f2392b3d9b2fe4e57dc8e100f9ff48ffc27a8ebf7e0b084aa9b2e4b9be5fd8e2e8f0fc06be9d4dd771cd1ecd96f48ed024457c096dfe275feeaed0f5295c8917a74ae8b07237adba23bc87987de96e9b5e88e33)
(pk 9 31 0xbc6617895216d89e3728663c7571340fa6be18f1d1bcf5e5488e3c8e97a8dd4b7f15aedab2c5fca92ae48db6575dd1edd4b81b075a98dc52471ab057a52eca591cab051ad4be41315479c80cb3d5c97ca70d4d2a68b8e453a5cc1bbc475ef0897e541cd60b56cb340dd4a3cb3cc54065e46e3a16da50add2995bf8eb4ef554af81b5d86b95412b9c9180d1f1baffb0bc8b6db2357c9a4aa59383abfced105b46e2ba97916c0cce0672a42d59627388b617adb2db764cf3d14f2a3ad2ba4e5e48c52060711d4d4eb55e63cdfc224f445fde51bbfc4741befc48dc5c2bcab844e03418c935c72593d0ebcde22f6e25aaa576907aa50fde46fbc5aa320bc41728374b96744e29d1f76a8c866211abc76ca5e9d6e46ed30b8afd1dd34c1ac4992a74e5e01cb88e2683699b03a585c96570f))))))))))))))
(br 98
(br 121
(br 145
(pk 8 32 0x1fe2e8640948acd6db339bd86452683478b544d5c60778b1c2d46f96127865046278fd105acd396e4b932bd3718e649746e833f09c1497a274371bedaa0cfe0437f749fab8273f1fd6e27c1b74afb631d6f8c97e51b3e8b1b9027db105bc9e054b877a33f22ac77a08226de2b1bedb02b75061311d3e7e5eb914ab96cb958de2b23885d58a7b68b45219d4be81b1383de8ac236e36ef504dac6728305fff39fe3e7d2c5b66c4f36c5945f66f0b154ef360b0c164372901d8b4db36411cdf72eb71595c1c3ef16d8c2ff2c79c65ca67170b7766373934ebd2bb745d0ade2bb8d71be85c59ff05f3a2d1ed22d0fcb)
(br 155
(br 85
(pk 3 6 0x578701ac4a40ad5)
(br 111
(pk 9 25 0x77d82033fdf52f9a9eb8f4c105458b78d0a894b735f6c32d93e67877c9ad3f0ffecfc9550e1604c58e204220bbf355cd74cd69f9b61615453fcffbd2fc151635521c55c350ff6543f8b333d2e1d802f1ca91022b26a33d7a2c84b04172ca5157f2e075bafabf619ae58b85797370a48a3744a5dba0b2b8df634f80eee03d0b1fd16bd0b812b29f1be92db7d8a3ad8feaf428470c4fe575453151e06d0edc8350e72395b22a4fddc03f92ccde2c209971bc09c453f43922d9e9d6d9bdf4b09be0d5f438132e90c8a8d337db3df2712cc162d47d0d6eef9966381cfe1aab935a1afde599b629a12e4042d719f92e57486596a86b3f7ad3e6e9c8df4ff679157c809c5770e96e3703d11bb4fb78cdb7d8a0737824ae850ea5516d55dce447cb5b03818df38a2b1bea093)
(pk 8 37 0x12df5b3c1c98ee2e7ba75160285358c209a5c5d3af93580ac4f73bf0ade92bf7fba601237293ef39335a4afdd3c306bc3798b89eaf74c97627bbe50a27af9873b0052fd6c1389df774d8641abc16bf2212ea5be282e3a7c8d3cb9f52c38157eff6095f3f02f2cafabdf2bf4911454ed3f570c3960e4dc72285c241a93de9b64f13c5c1dc8e44fb43eabf75ce90d36ef875f2bf4938ebd111beed3935a7faa16b676f9277827b875fb9c4069b807772377c9826a055dd3c3fd3dc55f9d24b2d2629f30d3f4efed1e5b)))
(pk 8 35 0xdd0df2c773dde6af3cf0c5d764f4f8c9c96ed601934b6ed923cb3be40e1636a9374d4fa16df4730e8febbee85a905b3cde2b04cb792d42815168dce58c982e4e075df280f7635fb01ede3d153f7380296ee6cbe73896eb30596c30e58bac115f396f74e40e5945be904e38c6f3220a93c49c99add35d9b6c695afbb525fee5020b73f276aa3c0aafb19add3729b5b51687c6aff5fd582e2df6e5c178b3587deacc7029560baacf76e8df31c3a457a72cc0a1aedb6a85fa63bf3913ffcab3996ca51e9d4911454fc066cafb6c5d279bc0577394dd3f5b89d1ee71e67ef4012f7fc1cdec346e0b1338ebf7d2cce253ce3257a6d25f68a17311b72d7abf6a92e7e52328a92ff7dabe9583)))
(br 90
(pk 7 25 0x274fbd9d96ff416ec94d37727580c8a4c6861de72203e6cecea839bd73be88fcff802e55d2bf281a8ca3271fcb3059d6220181766949dc6e390e229391838982d163313f76ad252d4461)
(br 145
(pk 8 33 0xa5151b935e9b433cb4828b00cb9199db6f36b948036dfb0b6597ae57e07cfdba8f7fb184f3e9b5d920916b9484d260b6e95607b5c8efc0e818ddb73f074b5daff00f0c2d1fd7eb1234eaf659171f393f092dc4dbad7231a82caec6298df9c4e96956d5d875da22db1dd1e8b7f99c05f70618ff40a9d16918d5774b9d633d1607adc1672596dbcc82577da0d2fc4011dd0da5f4dd12a5582355dc7bcd6759043e3991b75b6964f33a5c16095ecfe6c72faecaee1dedc0a8b00a34b904aedd6dbfca5f6c697caa2d217)
(br 109
(br 157
(pk 5 15 0x1cdc8815b507898668dd2456977d76b75fe17)
(br 105
(pk 5 18 0x3595ed57cbcc4d5b8535aa399ade7270c126a8cc93ae4b0b13bb4a526bb296ac9efb)
(br 152
(pk 5 17 0x7d8ef5255d1b82d7ef2e54dd0a2773a5d775dcb)
(br 161
(pk 7 29 0x27c9f03117deefb55aebf23738ef21c770e6e5f2f14b02a748dc031e4ad65f272854615991d974d5d034be053ac9c5200d4deb58ecbce30f2b64d005bd3c87b730d6e4f158c88befff0789f23769fa94aafd)
(pk 9 36 0xb71eeb2f2ad40a3df54b7f93fd6c9d93403ec96e4e4f1e67c137a263c85a3758b95b552bea7e35a76fbcb639a54bac58607d72ba54f755a29c3ea55dde2fbc0b3e094ea5cd6f2528180f01a75e2b14b9d99f9309fd1473c96c060fe50f34b1601a300dd396d3fbd02c06278c03cfbe93270574b80e553b7ae546efa1f13adc9e2bff965e81f7601edc9f277c93de209bd03ce9642903e9c0f8cd3813aeb16aab516b6a0b72a7efaa58a0270e06ff2302a2d2f7a33027d4c50ead55d38e8b27a76e9c8cbdf90789a3778b95b57fbec18bdff4ec5d4b8ace5620545a5b6a00f7a4f1682adaa0f0deb2dfe4aef30289a760f1397b165ee3589c72df5c469da78e8f5e67b95e2e86606c9e2738e8b636c297fe2b0325fd05a37237a5e7005fb0fde806eb6bb6a02ff82c4d16bb2f40a4e69c5a3c9861c662f44d07ab55d82db51387cd38b562e50cdae8dce229fa95f6aca3add374b87978995bbccb23c82a75f279cb8647ef4bd06c8b06074600fab6e0f634189e5806f9da8f3fe0ac1c0f9ca522ed4fc9ffdbf)))))
(br 101
(pk 5 20 0xf2c619ee4ce04db9f904ae1f7393e3351c452df60f2ad3d068afa9217)
(br 161
(pk 0 0 0x0)
(br 99
(pk 5 20 0xdf01deaec8db6c7f24ede5aa952bfa41627f658657ac469e9445ba9f)
(br 111
(pk 9 35 0xe8d7a87650c67758ad6e5e91cbdaecfa5c0a0f588669fa75fea56e80b168df6d935abbb1a5df29fa3cb27bb4d10cc1371b9c20ff83b49641e8dfa2f1529b09bef435879f4791e7bc3b02e7f2c378cefc51f942ad86db48cd3f2da687ba97657bae25dbdfedd058acae69ad79dadc411f34a4b91e1d2add38e8a5b697c967468ebb85ad7ae89d16a76af9a6a29d64bf974ebb9c4ae41db4acfc3907abbc736cf73a2a76598b417474e95c0abbb752e718b28e566ba7e0f6e071ccf8ad6e9d451be3e4faa71d1cedb97e2320fe31172de2a5190e8ac661728977cfd2c3a8c9848bd2fe5c2d7fb95dcbd5725474ae9c9a8ac65cc6ffe715f8a72b8d9a76856cf1be39875b54dd771915a7e9741559ba6b6bcfadde235cecd129955dc521c97d2852d93f9d9a5f2bba15bc56b7082b6d778933e4ae26333779cd72f4e43352bb2d7631acaffcb090a4de26851915adde212978a185d97b8ebc3174040f221ab7b8de28f0366b76416026715a5c8c02bd722dc087cae8b4b8148c56e69696f3a01ff02e7eb1348cc45baa51a99e35fd)
(pk 9 34 0xd745276e57719286e5bdf8adb54b9393bec82ceb1cdb68b05672320498078673b33f3b541989c3819de9d34503e35609ff2676d4736da2c8d6f57fe2f7e4737d9b077f9a5295ce052b86762f32ac89f77401875d8fe3b8d53652412b8cf79bfd7f1ba0d4408fff3fd46e275d030fbf7359a60b04a2c56db6d5623f9b509fd0fa74161adb9f49c647f3ecf8eec1467d399f7fd7ebb13e6a81efbfd8c7bc7ddce6b4ec47277ae8a0f5e91e85ceb2d9bd77137d01a862d9a7cdbf17d1fcd67bb9d7ada97b7e1f7f98e1c1f5ebfc1d2eae58b90b52a46ac697faeeae94f10ba2b0d3b2d93cd6ed5d89ada87c820b2bbfd7ebd73ee82e1127a20e4569727119cdb97a65f46a810eff5888d5afc27ae00c0be8febf5e88ca9e3ba36c938fb8e68b5b83aba8a9482f39fa0ebe5173cb)))))))))
(br 121
(br 105
(pk 8 26 0xb7e1630ef5f2f45949b4c673457f8de7d1eeda5e7d8a59b1c9277e08574731be9617ee054545bfc3f3524868d59669bebc6fc6d7640ae56d94aec9c623e8df2eb760abe2b05a6e0545b749d59126d109bde2310e36a9843f64be7077213a9330dead167778afc129aa3927befb3c8d4c330d5e109a94d8c97070b7e93786585da4cc30d7d9789c162bc777d94eec57be4c474e5dd4825776aee2916fcc6897995ebe09a25151de6798cc92d9bec1a05f7df457bbc9257e594b9c737d2b3fcd4a2a631d842b3ac16bbd824df884e29179cda15e8a9bec6a09a9d5857fc98a79249e35378f5bac6345569b084dd077d9e648c556269b59853578905e9)
(br 90
(pk 6 19 0x30cbdf30174d5f95d4549bd16fdc044dc4f1c61aa79f48fbd3e979914af5e243ce5b4d87d3e96fb49)
(pk 9 37 0xfb44169d5fb1bfd2d6deb1589677215aab615cecb76faf81626af18c9f89f56e3e609a65c93d61dba0b4ea8ec66b74c6cdf29bafc569fad8eb1d5de3bbfc3ef15982d96938a2cc5b52e687ee15ba5ef5ca13e38b04deafa2d11b315adbca5dfeb73528fd853447f43b0fc449e8afb091392fbe9d67c423fadc0b5614edae7191d6d735ba6c60b7fb8426210eafcda8a091ddfed5830fa666757df696bd2da5525764a8b275a4ca426de350b41c8526888b461d843cd1fce1c6675b92cb37a5e8847e496d7939f95563e4abfaa24d6e6f4ef02a0dc2229fa3d24a4ce99a15218fe095e8852e6cbc13145372c2975fadd047f8ac6e9b5dfef13695f4fef42ff589d97aca5f388bce56952d87d3efb49f31b4056e2d4cd0a836979a599dfefb5eb5544a4c62dfa8e38c9fd1f36b8c8b4f3ff428d42616a1493a2c6ab33978a46741bd09adc5e0d6375a7f104e389f83331c5b4c197ce0173f293f1f53084263aa22764fcda4e727bad4abbe1f449d6a609e2a9a4932351d5253fa26d39d4cc14f1aa928aed25069f11278ac4c4e35af889a2270db12afcb1581b7993dce531accc1229fd913caab57)))
(br 90
(pk 8 32 0x1193d7e37c52d9cff90fc0a2d6e019d88aee352b8bdf28a5b6da77cf2cce7b79ee95696aa2d6e0e2f0fc462373dbdf233bd0ae8e942f03cf76972adc4c274a8b071f06f2ffabd7f8a7110fc339b11909cf10ee841b7f381445ba1983b196dfea57c87d361273c5d3ea25214f3a8be4af4f99cb72c235b815eb554afb72a0d45e6414b2953033a337a6f9e03a31994da54ad572a7c4217abbb49)
(br 145
(pk 7 34 0x2b4573b06ac539eebf03dfbd747f6acfc3e965cea574d45931fdaadb0fafe7f1badca50af37d95c8203f9c1bfd8c325e2b869aa4ae96c1e352c80f95191499e2576d77fb6b19bef4015eb567f360bd6ea65807a54f73acce9d7fb9d7632aeb1aaef5069b4b0e9bc2406582de5b03eadb68b0fd7536595f91a66b7428bdf683799052fc403cad2a217)
(br 109
(br 105
(pk 6 21 0x45a503626addcd9227636b8f2a6be5ba9b1e786e10ea64a6e32c6457b947257cc9dba0be4b1b766cf3b726c2fd651f04c35348475d88925ec17fb752bf626ab1e46635)
(br 113
(pk 7 24 0xb7061756c841e99a5c5348ef210e33e346f14bd75bbe03d486629abf923ac75c91a94a78c63525aa8e0eb746932c41fb2c42da4dea743383d192a472c477e4271d56199be7d8b6a5acbb24a756cac522748c9ed852e2f74d38e35a97ac4f4aafcd60f8d3b079088cbbe627af79df41ef27fd1593)
(br 125
(br 161
(pk 8 21 0x3acfbdf6709e5160f4f596ef4e3b0ceb52e6adcaf0e3ae141afade97b94057de3cf0c9eb13ca668dca6b04440aa53b7288a232f46ea547728149ad08c6c95ef15ff67ef305d49a239b5b21028748626be577192b8ace38bab72bdc24ffad3b2788e33e4a53b5d83bd14f2e505712efa9a192f7db38672cd7e2bde56c2df648d3b2bc501d8af1238fd87ff909ccb850a42a9b2a09ccb1a7dc55d3a253ef0e35ad8b782f7)
(pk 8 31 0x12c85d4f213deaddc219ce2d79f3a8cfe7128d4079f5b1f47a894ab5ce2c15b9092fe5f6054bafc5e4f8cc0e3afcd2a99a5cb22f09fe512b7bd13525e8f5c285ea46a2b47ce44895895f91b97b04125993d48d456649715838fbbe512bd2dce89e0bd656f1810a92fe162503613072cf98ac525e9db05ba23609616b8883ba72c467944deb18d62187ba9159d622174ea2f11c6ef95fa927de56c57cccf5b962471df73b3ec667d8875c61a3e7224a6991671aaca713729418d58d2d6242ab115ecd97af31482fbd4b97aae0bea5eca9d667eb2f6ddba26ab1b52f9b46e5ebc8ac6a4f2f4f2277649eab4d8ad6cec96179b046a50dc4ad1c4506c6b69d87be1d9192b6b4ab2607e1073ea561ef8dd6e4f361854dcfc5))
(pk 7 19 0xf229e55e816271ef7ee059e43e9f15faee9a275b148febbdf5334b95d1b90a16551af52e19be50644a9ac31490a6c922102a2d06bd4db1cb17b77aeab2f259121a92cbe54cefb5287603b14f092e664b5850af7739f29b41b747973cb261ca4227f4b12abbb4cc569f6b8d45384d25e4c8b6291314e8345b1b9cbc4314963de29a51094b25aebdf3))))
(br 103
(br 107
(pk 3 5 0x1df07c6e057aa5)
(br 125
(pk 8 26 0x758428a57d1adc39bc9ef91e47c13adde8bd890437af22b571dfbd050041eba1f970388dc6a570e09011aa1d6c9f3e790adbfabfc02f17c95f9e006243aba574595ef145108143a4c7b9798d14662549d375b8bc8baa59bfdbab17282c9eaf8984c3a7595d6f033f1d64250ce2bf4eb48fedd1beddf2ff1ef1f76bd7dcf5eb18669f459b2be57dbc3e572f79e19a2a7f3bc07bf2781537608661f7c8d57717a2a77a7e32b72ba5c3421fb0de2f2bca1bfc730cc0bdf17)
(pk 9 41 0x16e0d7195eb7696d8def582d371792e2f896b9623f3e8bd370fb6c3f5b334d3bcc1b7af8b8a686814736aa7404466c2bd158cb305ec7375f155a442e50bd8c6a215555682a59f889c67e878ed8b6be3b8fe1cb78b0091068423e3be46e7d467d2faf9df033627868164e220f2e5b80313360a4cfa05934dd86e6b5d760aadc5387f36aa8fe3555a59b04649ed21317a5405761fa2b6b1b8e63793836befb11f91cf477e7d225e2d51fc387cb39f0eef155a0b2cca1b05f62200c6e3b814387c53be46abf17f501d1bba68d9ac5820d2c2221d57442050ecc27fad51678c0a2df2bb80a6f4dc162a8887d82c3486f91097935fad83f7dff0286e37cbfe83fc487f379d61cb6059b302237afba93d86329dbbe050f8d43b21ba68fa90cbfe49bfd7f3f3aab8ae9195c1c9d28f11396c770f8147f4f8846a4cce9d95dfeeabfdd4cc21bd04a913cfbd0bddb5cbcf72c87d7e469b058d5caff6ea2d8da53e2127e4c6679)))
(pk 9 31 0x2f23709a0e5e231f5209a8ca6f3405f974c5bbb7945a251db7884510d12d9a6bcdfbfc43445ebb91b9aa76bf429d6f10596c8dc8dc857e9d78adc16bb1f30c3af105f391cb25774e106fa2e74ebc90de97637d11f9442eae2f68e0f01d1bb7b5d47f31c746e78d2a78893b2dfd8e3062b4d819f54ddae592bdcd3dd4abf70a3c0e2d876595d7752c6e8af15eadc64573e0bef41703b5d0fa0d44a2f2e380fbd3cc8b79873e5b20b2f4e385eece11bc1c5f483f6eb6a2ab6c96a50c1a0eea7917aed3e22835e8ac166a3cb4fd85eae3c66c16ff7c8e60789c64453abbcd3a2cefbbecaeeabf4fa0d0aa2bd4f237387cd6e0b5295c421fa7d362b7dc51dfa2bf7f80ed3b6374dd9588f7ad8422d978ca5df210c6e38e7f13b850a52f8a6c2fbd2174a761fa0df68a225779cad7c4b5b1127a0f945b5ea6d44ae4f79a0d773f)))))))))))))),
(br 115
(br 106
(br 161
(br 166
(br 100
(pk 5 16 0x1e8ad3ed0c69f4e5275b0cd7b699cc6441732cb3cd3c6fdef07d3e0f749e70a42b4b1d99)
(pk 9 26 0xd6e40f4dce232fd9aa7134d28f7f91f2dda79c501ee4137cfad699a7b3a48d7e1f014593d53bb2def194b77f6c69a3cf38a1f871f4b39e6e9e7cdbecc86391cc79e6638f3934974d0fb21753ec1231359da68dc36692296d89daeb0852c4f456f7cf9d61712dca33be4f8b25815fa908aa4e3f9aec9e0354edb27e3c8ba5bde39171d3b4c7e75c1b9c24b52b13ccb306e923f6cc6644d3cd53cf907d39dc53ce7d8a7cdd3bb5b447f09d60145a7d2df67582a0f7877207e127a914b68966d5225a9079176c06c9f07b9385dfc374b51c9d7fe07b13bfa44867154eb10ed2551cb8614116f26b9e841d9f9bbe962b1974e9d22875f9da04720e1f7fafc65a68f2788ad7bbe3b88f999c9e32dbcf13c8cda9f03db6c6d28a2372349fead0a7e705f5c0e710bb4a768a4f3af9e19e9d80ddaeb515aea38a73ada61b5788b010faf1cbee895df1cceb322f2cc79b4dae7245427c6966babcc16d27870de652c273187dc8556d0e5f786c56368d30e964b3bb6cc715f6e23792c27673936a3c3a364fd78331b0737b5f4886ceed7a2c8f515115c11fc9a74e11a3973c6db1dc6d2693ceb0d65))
(br 182
(br 104
(pk 8 20 0x1167579df6d5d8856d03478066770a3d3a8b71c63e1017f8af6d4f006da90df60ec4f11e03b983fff339af194fd8060efb0c7d6db0f908449ee11b4851e851ce84765b469b1c9d5e2b5fa74e3b5c3e97c4e699b7af45b05eb3f8af2fcda1d8c0e068f0095cf8d6e163369e4ce0327b5d1f143ddb51ec6d731dec8a3bb5db539aaf3d93f1ead5b6e735ae671637fb783e020fffd7327aecedf45039c63cdb3b8fe00a99fd27f91e1c8f6f5089c279f3f7dcaffa11d8fb9)
(pk 8 24 0x3e3d1cd325fdb63b37b9c77149893cda34c9f3b89cda0514ed7b06f35871dcda7b4281e69cbedbd0ce1b100bdc6d9f4e3a94563ba9c5e1ddecf770b9e5990bd6a0ec0797cf701459673e1895c780273949ddf613c78af2f14b91c71751cf736f7d827f09dcf0cf2fa3d3fd6b19ee36d4e060e394defb849fa4f642a436d39ff1eeeb47f15a3d167d21453d8073e4d07734d219efdf368adfe3df1a8e8a97dc4715f8888db456daac44d1ddb68f73b4bfce1c670bac03b6f7c629e12d51e90dfe1ceb6da0dcee4720742114da8c084f7e1f178dbf562e731231dc44566f14908bc7350beba7735621f1358e01b9173fb1e0840beaff4816a9276d47722a831bec11cc3e26ac4e51f3e0090b883efbfe69c777))
(br 198
(pk 8 29 0x1148b9f111efe9c5df13f7efadfafe690c15cfbd9667d89442de06cb355aa9f1d9c65f0f79f10ddcbfeb421016539bdf1ec5f0e1bd3ed3a31b3005a73d9fc455fde38f6b34d995cd4867177f18271fdb52be7d1deab553b9e1f41be8272b212cdde5dc8aa5f114864fdf92d48f49ce2c617da62a75dc3a78c73ce2a433ee377c44f39f38e12d5fbcfa3d63bf18e38f3ec7d68b22fa3f48f610a7d1fa48a97f219b78da1967370ad149e69b4997e48a11699ecbb9971ebc1f7dda7af8536c7b7c70e032f1a76d9dc35fcc4e7bb844b5bb918734370fa0c7703979776989af938b5e656d)
(br 206
(pk 8 22 0x2f1393ea6148c8fec85e06e9dfe17c1d8082a7155a1168eeb56b549949e8f0c1a3b5c7a364a3f7c3897f05df19e8d85f1ddfb9f4bd78e3fbe3f081dfe7117a2c67ddca9d7741a2cbee73ebc055683ccc7253b9e2584ff5773ea7e5f36f04fac14bfaf25bd9b92fba0ec3e60a0cbdd3a2c2f4b4788d8e6be355aef98dc896aab64331ac853994efb9031c87bf7c72ca96af8e4bebefc227d94fb776d87d16599398c7b962f87305af0be3b9af46040283bff1a6bb8c7436ed454b60b93b4a722bdcfb0a4b3f80dcbe397fd085f0a82be5875dc7741a2c1523716f1344fbbe214b16bd6db3979a3d0e717250f855a12b)
(pk 8 31 0x1af31c39ad371cd77a5fa9dc22697ffe6be581f2d5f48c69fc8553bbad054f6f3304bb98260b95deb98736bd7ae18afb83bc2b0ee072bd77cb92955df0bee620180eb9fda68472189fddf0fa6ee9d33635fbea2c0429312b1dc2f89af96bc9c0ffb8bb13ee7051289a97cff6989fc174e0271d0ec429da2df445cf771cf7c3ba7d8c3e9d31c151357ee9d0766bcb458083ee9db541da295949fda684af14dd7bd67b6f14e15917df691b4c72ab6adb7c06da636fbe58d376d804fe8f2bdc42a9d3b8e72698e60ce9d4fa958b9cf71ce1bb4d0bad77caf3dbf70bea9c38dbb503cdce103182e60df356815c50aa773ada684af3d91eb6857370afe463e1bb1a1b12c0684fe29daff8e1cd1015dc4e212345b1afce2fb0a1fd662f)))))
(br 105
(br 182
(pk 1 0 0x63)
(br 155
(pk 9 21 0x391ca7b18aa7279bf01b9e13c7871cfc8e66e1f0b51e4f4dc62a9d56be4e58c55fa47782c072c1caa70e772bca6270f81a150ab56bcc9bfa14d53879bf7c10869cddc47b93f87734e537c97813c7b7873422f1c3e59528bc24b8f059cd4f630849c3a3d08fcf0692c1d8d165e079bd542baa4bee90e2c278f8421f632093c2fc5add4caeb4fde390ffd038e3e6af05f0b15e3f286580f86a2c679ca5f9bd9a628462ff305a28fe6775bcfea279cd7273749f68f609bd86ed45e131523cdfa1916c423a3c8ce43f58bfdf38cfb4573dda61c7fde4bfa9b5f91aee1ce14f764ae2a8f1df3c99c8dd3aa70e8a8f06d82f931dbdbdcb1799ee067342d4de3135f272bf530ee578f7c65e2bc9e4d8bd4dd4d6c373c587b5f6033edc908eff099de64f1cd1d8d1ea763dd470fd772ca589ade8a03a197)
(pk 8 30 0x1b6c56e676b9c4b31540e16b5b1e8f5eb18aee14e3e87192d6429d747196a47b2e9ae970581b1dc8a965c86fffd787bd8a32e636cd9c9c38d16b72f12c977336e693f9e20a58bca6c68bbf116633b95e7b4546c5d1cd6e1c14f195e8a595cdc4822e8ee7b977340d92c83f5775f9ffaf31dcf25d1967a472a11af9b39ff036e7fc8de69b6a3b862a6f950aba595f8d346527f31868530b63e587fd4e9ce7a34b3caac7750baa2c8423b6327)))
(br 133
(br 155
(pk 9 27 0x3eefdf46cca189a69953b1d771381e582a59a6654ee4d85438245ab45381c733a671ca318b0482262f0f85f07639ff2abf1ca18b5f942732ccade4b9b92edc6f179fc2ae90aa3ffc93a3e87c683139f505a4b19b00e2cfbf220b381d3c53265f9ed1868fbc229c10ca627c244b2e41aed33874dcfa277b1bcf67f3e839542d4dc44168f47666fc1182e53705cd8721caf34eee7131947e713a3c5aa1db31a311a6c3d136f60e3e0a76285ae97ddda7b4ea6f7e036c1f93189ff2bf4dff8def6b1699df4db38b048d7e9b16beb6a0effa39782f31f085f263b30bd94d60bf1e0f403fa38e2d4e1726dce8671f7b50cb971948a45b91150fc2154dbe86cefd4ea15f84434e10a869f0aa7fa458584f5e3f0b189cb9622aabc3f8e7f7dd18e59c41106ba33a78b469e30b55efa3e45133e93ec4ce1e94245a09d6b72fba254dc5e338711098f82d7ef7fb9d7e16e30b7a71d99cff4412aa4c44d67233d3307cecd3774ed28373afc3b3c60fc4a7de53f6baa62861f6da0ec52e133d76d2578453c1ea865f5)
(pk 9 31 0xdb3362626ec42eb5e2f0fc9aac776fbb2d4fa0d9a66731edb6a4dac9184548978b230fbe9c4e39a63b95ffe6bcfe4ddf92f426d13b9dd4575b61c151b68405677ab5cc14bee250b1cea97fe955ab446e72b3cf5e509fc36d08887df6dda4aaba919d4fec19b80e7b8f509e4ce455767160b493a4e5c7bbfd3abb4be4dcd0de8450daf1cdd5df2bcb35539f6c4662228f690b3e9f674bc8f0df5515936bbb2313dbe23b22faa852e9d36886edb2723c3a74168956ed7afdd4679e4d66dd6a38ff877fad323d5f6f85794dd5b653b11dbfc9b7dc26f6462ba4db5ae9b0980d428f073df9c2b31c72c643f8966d3b98e729736c9c53b5208badb273869feb21f74e792325effea6c17f24eaace388e79338eeaeafc8fff6d918c9b44ee7752d0e72f2166d6ea1069adae45df8ef8cce5fa58ce1ea6cd62f4673a85b63bc798f5e3dbe23b07a5927a6e96a1637c91aba4e2ddcf16d750ba75faba9b2d118ce4e261f55a29daedb574457fd48b757de27708ee6ba3fa631316e983114a71f5bd3aff3dcb9f4da8f4cc7f16aefdf31c4e7d2f25df9df2a9f6d69f4afea458f5eb3ae90efaf18835f233cf))
(br 91
(br 155
(pk 9 25 0x298c44c157ca14539725e6dd39da9b478c53cc70892ea77ea3f6e397328ee76b589aef1950577189d444bcbbc181d2f7e076392e2669ba713b493fe47c1f1043e9b014cc341f76cbe8620bb533709bd168951e8c4c75fd083e34c4d28e9b18e361dc4f633c777d88cb81fc76e831d5c50412f37476d886eb5a6f3dd1b47b8ba7459781aae9383e3b882053aa134e85bf31fcce42841a8d98fc24174e1d0613fc845f78caf227b601fb6066704e5c5e46f866d6452674d82aaa87de55110189d360b0e315dd1e3f3e7c9053e035758cd6722f55455164a65c13a9136350f50173fd3ea7d8ce270b0c3e29c6233c3a6cea8b0b0c684fac70060b9fbb9d58ed3c4c1fe2c1dc9366d9fc2d2aa1dc8d6f663fb13933bf2bae9cd6e7fb2e19ff279a5c5a50d557ace46263aee712f04cedf5201f6bef35aeda185b8c0a30828cf30732898a74b85a20874e8cf486654b89d74477d85a4f4b89c7f23d447371891f6e2363883f24bddc5550703723197e46f9725e2c85bbcaef4e5e11bdb0fa748d6eab41535d74c7508ff364d94c1682e5d770e225f74182a13ab4bbd048b271ad8e4f284c48b2f09fe5c88bea8f9fc1)
(br 153
(pk 7 22 0xc1077569378c417cf00ec4478ecca73c3f1e73cbce7c860c93174d78fe33043e45cdad909cea8d9c47e3694ccce6de989fbb4594cb0ac5b6c62f27e6d7efa592d348991e4ebf609b68473db57705be5af5f8e24605b68f45f38da9f6916b1f686f0319077574b5b7ae236b3901efe6c4e0fc79c4a6c13cdda222107adb73c2126712373f57c9163baee4632ea5e0f)
(pk 9 31 0x6d13b2e0b546d2e9dd91ef189bcf6fdd7eea0b41554ca46643b3886b731c6f71e7833f9d1526e4ce7e99fb9749d8f18282aaadcc72347bea91b4ea9b8c8ee7deda7113e79b3e3c9c8b11c2dbfb08da67a8e31e7aad14b893b7650caf7692faed2687c26864e1bf4336bea84f5b9db6bf46d4770a14af267dafabbf3fbc6de98a44e8d98efbd7639ade3cb4ed105b50aab56eec9adaee113b487be3f180d11ed8ae8842d9a39799842dfd3bd6443d23793e79cfe109859e4473a6dc2955367aba6f463998e25d1b6888985ad3bb29d3437142815093ac18f09b4c5804420e462390469dc403569ac53bb5aed38c11c4f4cc39be5c456e638c403bf1671983569c3a53a4bfc92f1e47ebc0d2f28ee20bbb69dd707cd8c7ae1a51a841e0e35e4f1ed7ea69cce20cd833af0208939d48b27079a733aee9b23c131ac8d783ceb16e41fab46bc3d75f403fa937024e7c52165b4987c9b8f0e7f94116a4ef51384c8ed9e57b6cc6b7293917b489d37da63211821f9b8b13a9b41574af6d89c9bc66d11c622b5887ce45e212c968596dbf05f8d16725969190f89dd57e0f53)))
(br 175
(br 63
(pk 8 22 0x20c2605febf14cb6baed3a793fd44d613029f14e5dfdbb471fbcff2f618d6f7258b5ff5627ebabc9d274d8273e574eaa68bfdae4db581e18f3df48373cc9d347dfda7dd1f852cd64dff9cfd7329e4ff3159e4ebea593bcfdb1af9d369f4b41b9c621d42276db9e266b9fd0a2f7f8cfacfaff13d59ae9757b9106961c4e9f01e85ea33e927b5cede784e31fef264180ff9e5ec522c937fa0d363beceeb2b546d678679ffbceb3aed1ffc2f27569ad72c53bcf39ff44f3d899eeed01e73ec0f6b6d)
(br 56
(pk 9 30 0x214836f79041df451eb53b938b48ac1e89cb189dfe0683679dbb04ea5e7507a75562b0a2af6baafbed0c62d2de7710602772ddcbfc56d2ca1cd4e8b069a75bbb20e2b4e85883279defc633b83ebcfb771d576e40f74ec669c3b86899063e41ff946fddf701e9cf57d18cb1cdea3ad753a3983d054aeb58b4478e2f721687fe89e04aecb1e48317c2fac6f0689a960e83b34e4f20beebcea72539feb1138b4a52df75cea023254dd771793dc6aa188ecc0789abdaf3e03953aeec10fabc352c7f158bdafbbc7279f520d5e79811cebd2c07cfb4ccc213913608c5f42657994e2b710a6e274cdda040157ebc16d0c038c273e1695d5782c033e1df5e018b3879a2769c60816beee195cb5e0d2f325541c67ff9b1c9e7d4e7ba80e93ab1539a4dfb33aec21fd7769999cf13338c4737732b78e5e696eb5cf0593c679981bd986750339f767942906ce7fb89cf277d9cff47dd8a7cce4ca4585df428991b7114ec10060f0a9cffa3187a717d4f8731b4e5f9c49c08457a81e9d4cd3f2cdab9cbc857d9b6d)
(pk 9 24 0x3f4280f02d74b09f38b58cb739a4dcf69358fb99434c9bc9cff57e419cf3fcb1967ce7b9f432889bffef579da510346dae65f34da84bb8fea1167f9976ca4181e9b3c9310742f37d5f701effcb3cc27273e32face77fb9ebb8a725a8c41df45af93239f3626e74b97724c1cce7b8c5a4647f6bc97ea078084f9d7e277e6d30625c9e3b39fae691379b1c97769eed7428c4ce797de8234939f4b2eeedd0c2631657b0981f9701d5e7b09fd50f5a207c7f9f2719f9e13d8421396b1af9c4bb9190b22ffca13b5f6277d18b9068fe85f59b413efebcea5e75960f226ed1899dc9b56e99a6ee7bfc3be39c45e0d1fda66c7d1fe6d2e416d57e7b8bc4eea698ee7bd77c9da2626f5dff20bb22be89ebd281b8f2f64ddac6d99bef6bbe942314b7f99dda27ce10f3c4e15832f657be9ee69d3c412139db407fdfb5099b67c0a9)))
(br 182
(br 63
(pk 8 24 0x18e3ddb5f42d5825314e741899fcf13d1518fb6fbda43f266424e854e5a0d2cd776bc56bf9d7b85662ed22a6383d1612ef70ea101f9cca9e2b45ff8639694f18daff00ec447dc1e4c07ba8ad2e36dfbef3585f7d2dc3b89cbbabe85abef6d85f2139e6b0bfd3933ff270244a39d3a03eba3faa73bb6d37630263727f9be8d98e4e979ff6202dc8fb5ec69b82ae9cb29d50d743f108342f6d34e59b6c3e72636389fe995cff939c5ebf6bccad28b0df7b145b046f85ff4ef8bffe1373f51638da45bc2696b1b79e73c846d29938d245620f00f53739218763030613b18a4f71c73d9b50604aeabc7bf358c5d1c73dbb4afd2291f3ab90784eca75b109f84bfab7d9f)
(br 170
(pk 6 25 0x33e331899c8b43ecaed686bb6181fcd6bb9e277d07c860c3fe08e32e527b3686fbe39d35efcffd79dbb61ffa9ff77)
(br 172
(pk 6 23 0x3f9946583039358955fac3708a9385575ce29df20b2c86ce7462bf73dfe41e331c31c181b44a5989c1ffafff960a2c8bea0e0b533fcaa97)
(pk 9 30 0x35e7b4b9ce4b82f93ba8390407f4caeff9332aeda1a66692d0246c299cffdb3c5aea895af0889870f873692c5960cb237f18837341c9aec5a17dce23b835b52bd77022d977c8012683b2ccb96173aedcd03d6e822b588df0fb4e089719dc4e59b6fe407e82673e86efa2cca41635d816bd8e63bf02bfa96aee8b2cc6f80bb4e99dc56fa271e1be3f0af8f67574d7bea85a7099ec1eb15dafdeb9f1d41ed237da1a662d188ac3eb101ef73386f89d63af7d4f9088f08abd567b9fe4d7661f69777b32810ff9e11616b5e4f3e5f66bf3d8722c7e223d9ccaf109b48abe9c55dea5973dce977f9ce2146cc7f905a771da6f8f7b2d97ac23fe11dabdf791e1fc9cf657932aa037fe3f1da5b1ad18e277d1cdf7a744cd3d7425d42ef8c41a2b418f53099eeda4e153cce31509a77694c412d3fda632acdd6aee07ea6d48ecffd79820f3a078b1d54cfe25fff36a841a3145a74ad6e73fe95d18867a0df83bdfb1f9ce739c82da479391531cff57bb5f7a2d3ba19cf4cc841396b6a45456bb4dcaf69575076fabf36cf8e78849c7522a6ed4587729a74985a8da1e93a279f0876a10868f75d31cb7598437707bedcac0faf27ddb7e36abc7b574af369ccbf2e83c0a9))))
(br 189
(br 113
(pk 5 16 0x77d9d4a75c2076b08abc3b38431efe8f7d3d136fd619dc70315ff2d79b4e47b3983)
(br 77
(pk 9 29 0x16219e3d364dcf9b674b2ae89f4b2591d9a1bf349bae93275c422fa8fe4111d473c964465a7f493e27fa9c966fa4c97a191e766aebfd3318b49d5fe0437645afbc476592709c343dbe9bfb2e4e9ee9b60838c52e2ea436d482711cc4e0d2f274857e4792d42ed1edf8b3d904b35f88efaa5f23cc41abba5c5e0fea4150b04d607a6e8957e3131db52bd778e3896e3d095e76fb613582a75410e20897058554222ff18cb32c78792d2098ff416cd766f6e757b3e85aaab67a3bd5382d21a2d7eaeff9343062c1c53f51fce20b7fafdeb5989ba3df47f1be0b3dcb0f6f955550689a8259afdb56cf69cfb7723e6c3dc4ceeed18834f64b8f1be9b25da72f1b57d413a9edf67d37f78ead23ae848536115d7dbf16ed039372f225915dea76607271d6a3a785e9bb722d04a9c4169caffa20c78822ea855d0784b91212d3e83b1caeff8c7bf53a23909c99055d4bafcb2ff03f5e25df54daf4b368ac4eff39f9)
(pk 9 25 0x3d8d5d1089db65741cce7b9d63db6d277d4750d56885e3dc5a5f4e86aee17fc8ac27af23ca9cca7b577aa85779f071f9adb14e2fea0778f697cd5782fea4e0d098cb2d2f8be2d4217ba83caaddc2ff93a95819c20df5875a2d3ff2a731c5e314beb75ddf2d7a8586ff09d6bf47983dfed2a1bf04eaa07a20a8ad6ef95fbe955a1162678f5741383db4cc260f14e7b696bfa9dff59b61a5d89befde770980e6c1dd2cb24bff135f78e9fab1abdf2bb8766f611e3b7bcbc2be5a757716b6a8b3dba750b4e47bafd3e3cdd16bd7e419712fa4c6bef2eb14195dea3f8af0316cb383462ed262749f64c7667820cb3ed197274c7c135b9a8f5330bfeff33ecbe79e864363391fdb2e317b8af25cc7364bcb15bfcf73396cba9326fb206bafbe56a83078f3b73ea5a6c9867cb9644e50e919d044107afe2c25e6e8ba8b4b20789a277d6d90aeb062b4b2111effb1175e66b2bdb64110bb27bbef51c969b511670aa125a765c620e4b2b75139ee7dffe4d954c75132cac60c2607cb12e4e6d7e47a8562594dbcd5d139f7fb9)))
(pk 8 22 0x551783d1393c25d55139ddac82d21c7f06aeeda9df1ae85da2f07771c821df7d497fbcef93efc41f928efbca1286f37687e3cfdfa193c4c38fb098e4f078af76f8e3a6ed61dc316b6d53b2093db099ddbce04a2599a75dc56f94bb4b287ee6bcdfb93caf71c5efb8f11b38efbd1e27854efae9b0ed672163c154dd77a5f28932cadc62638ae2d7e23e2e5be4a273ce93a8b5b9ee5a1083c3664b6b8f104ecc966f97c4116939177e045e074dafc157c8ecd2f8e658cb4effa989b85aca4ddee045e50df8caa673dceff735625346d2e9efb6d))))))))
(br 94
(br 100
(br 176
(pk 9 29 0x156a5d7755b5c4edb2e78d5f4541b6a3992d1bfc89fa2b229a8a2af91cb7d365d4049d9d6c31103daa4631033a7639731ca1bfcd462891a70d86bb634d4c0dbcc51699fcff4642a6e0c97167d9f21b4b42beb9259130da5efc86c6af36d83f2e9fea1fc0dba9580d84712313fa5c086a4b36ce5c3b78c734ca22603e5a7403afae6514bf5a6a1a82e6e4f9cc07ba74dd8cc72862d3b9f58d4c50d2f773eedb6a4b4675a1a9560c1aa6f2d776dff9b60d83e69cfe1aa285c7757db66f5dc8c0d9a60b919fdc92e189a8711b6a57c3be88bfc1ad022e69f27b36876550361ab795fc70072c01cdcd3b6df1c775593fd38a41eff459451aba2d59e7c7168b82ea3ca54567d7cd7729e81b5709c8357c082ad6b2d863127c759f274e95f9b1f00f4e4fac8ed7dd7ce497e68c02da4fab907b60f9140f9f92e3df64cafa5cb81c4e96c331c62ea4dc7cab2d232384c8f9c83ff0b92e03d472ee6014b03dce6d2b88ae6a78206f07cf94abfd53d6d9071e315cca634b1c3bcf8ad7e9d7536789afd49135f0b4df1e84fa691e6be9c4723e291e060407b693e8b720b40a0d188a23cf9c94baccc8b01ff0c74196fd4b9feae35f399)
(br 215
(pk 8 30 0x4f80a4afcd341d476fa2e81b4ea8fbb0cb64852b8fdced736cebed09d9c038f09cf3974fc85831d7822698e316f1bdf44fc1a5c1df5244e8f034ef4fccefb18f34696776c4986d52b9afa5ce4739a9b74dfeab478fb9267e6769650df2166c0f41a7e231f7d930ac4dba0b1ab4aee337308579ea87d732c9189a76472cf5fa6c06da12594baafb9d1e4b858daa63ddcdd22e7681ec311d3667286e2e84faaad4f74ab9d1e79b290a4c79c9571d7ce8c5)
(br 189
(br 96
(pk 6 15 0x69afab9c8d73e972709e0c462b26893e6b64d3366aa496ca248d730ba7e59f7a7cdec35911abe6afde89e68896f672764fbacde8b3325bccb3d871e6d)
(br 169
(pk 5 18 0x27747aa5a2cedf5cd36831903c93ef531976ca3f4c545d3ef4fea947fc8c975f)
(pk 9 30 0xaea243a598c9641ea32ad4190f3ed65ef751a91a5a543a6e0795c828b4b9a6e473f4a3fe7fa4c184e9247613a5d5f69c4636cf968670ceca45ace5da07ed8aacbcd9449a591b465f498db01eb4d3a2d6341b3cb06cb789f519d8d10daafae426671366c6420d9c8c927cfb45fe83635728a489da6be275454bccc49b51ed14c512d9d5f178f0d331a74aeaab2d65a6e47acf97159b53e18bb7d829b31c35f57fb93aabf064799112119fea72ed0b8acc72b8678b418467db6c647dcd5f4cdbdf2c638ca6662ff0e592a8d3215c89d63eaff511cd2f98e2a92c3d4e399b2a7aa8bc72a9a87fb92a8fe3523f8e0c736d61b31effa9e5c892b2b87bc4acf0af1e0e2675bff048f516aa146179988c859f79aa22aef57f85df6ed134d86f271e18ccd8a84fa911d219d669e740f258592d6447602c641e4c67aebfd2edb7d3ea2c6feaed28f1ffc4d6cf98ebba4d125dd49c072645508616a39b0d166d208ad772c8c8b45d4edcc925765c26fb3b373f2ba5211720b4dc9d269165a8aed2092f6d77158ed39b465cda639626cd81e1118945f54ff9d49c6f83099b7f6e629171953)))
(br 228
(pk 9 25 0x288175388f29917f6ea9f8880eaa429a86a16e486fe3917775cc7796b9fd35058a714b9914fcb9ceafc8bbbbec4e4fd8c4ebba2ce44c33cfd655fa24b46254ed9d4eaff5973e90dabee4559f1f6af9bc8dcc1897fa83286aaa7e222a82c098e09a7e07b198e5cbbff80c8d5f2248e83027243bea641ccb57de675a27e3ab807627cccfcd0e29ac9f5ce1d916549606570ca7d2c89868c3db350df629c198f825dcff5f996941a6c0377251a72c4c7f18ebb85ba95d2bba0166cc196143b4b23185ba14c4f53dcc75dc29bf1372534ec6af91ba8d94b4a810759957c4ce6246caef7c70364601baad4afd15fe4a6f3dcd4c1f31cd4500febcc45d5bc25a985149dfa39af89bcc364fe44bdea702d18c816632223bcc0b04227bac32e06b55f1d8d0c9da25181715f465c9f774ae0331)
(br 241
(br 33
(pk 8 21 0x1cde76a81f2db5036690b8fc6497d49b268e7b9abea4c607a6d4c9bfa4dabe7d83590043d226be9a41b3ad7d3a759c96649aa0fd9dce75af9a693756339254a3d5712d2ca11d24a512176d23c460f3ec67369132d3b523b8df069b136480d5f7d9f15f8574dae952361b4a7cd296de57fa68fe9d812152d1edd01d9a59d2a7dafa76fb2cae64c9f03ebb740e8db6fa0335ae602534bc5)
(pk 9 30 0x8f4a8358fc5d0ab9a4925f518c465493d570aa333e296d03643d31e24473d2e6a65700991c988528536c4aacc77afa18a48d5f9f6510aca42a91b299a5caf0ec320d4c80f72d361913d4eaeb39a9ad14c3b39ad3452da6bca8af3e0fdbcc56778618a30e88091146255f4931dd5f7a66e743b32a28c56789b971955ac9f61903c885f4912518a4bb9abe46ab697d9303152571955b5c4d2c89c48fe1963b0d150ed2bba4ab481be3b5c2d3b1135f1a10cd39d69faac0d9f623a44cb9a99460c5323590539759f7e4fce62cb9b49c919476b26381bfa6bcf808a1f535ca22e85af80b4db5b550abf6db5d3b2bf065955a7e4da99b4d5519f3a7a444524deba7f1483ff106417fac930ba46ab73944a6464dae31cb55f1fda50773a9c720e576992276e68b3945574a65cc981d1a7dd42e0244a289d1d90b5f08d595cb3c93a5941cd23873ad5f42c961aaca60b02d3f73c1964446545029725f4823cfdce62a955cd1e95da5f68a4cc82373491489c54a93f9d9a6bb5866b0108d58a75cab1725d7d0eda777d6c1))
(br 254
(pk 9 27 0xb7f8aecb72738175f0e725b61ca6359c95fe8a45324f742b0d649fc635a7e5318bac929f83be81b1abfc8d732714df9123edc93c182b9cd373fdcb1c9325cc8b933b14a1462058cabf127590ef1a76046f4ec0fdef1226a1b18ee924af87e92076759b53e0623494b7d8af8617d26eb4a769f9313e049f9fb6dae8f6e8c406891b2538a3926e3bc9078eae9d68218aa4dea713416436650ec6bd402570c432ae96db7cf8fa40d870c858ae7f2a750c859b1557c7514d8d900dda40da1dbcc3a5c3603ff8b08cd5416572a9bb370c8aa56229c87f9f6dbe95c9f6e9393e3bc91651a6e64ddd2969ddf8621549f32aaa93cca65f149aa763df0c62ae44c0b4be8769de06cd31b2f37255552e1b25ea827b12a4f7139f4ed86d51b21ffccf3731403769a3b104354ef8eab61b43890a5ee2f7f98c29998a8ac38c48a6a758933f891582c8d8df699bdc5557dd361b9daa6866262a759932a1db492f9b29dacf0113269b2d61b1fc16366253b6aa66956931547a154a1abe46451730855fb00dd043ebeb)
(pk 9 24 0x96b3d45da7dff69f418b3e7e0206b6491410d25d361b553376abe876f8e34e76d235dd0048c1df53692b5ab3c59e44ac92e4891b29d88838abd447a16d6225678898a147de0f7d5cdce8b6a95ce58c2e27c06d1a2c3a54c5586850af0deec91b65c6baf8054c9207a6e3fabe72c6c308eab9c1695ea41ac801531285260ff4993a62776aac167b8d9184ea320b4f8c47f6303cf3ed394be0bb2aad5f8914937d853123157c4daed53de767c701bb4d1d8ae3ee4baa0d373e3ccc50431fa7b924ea922cff352e74ab5e7e4dc6a6b27cc91867b42682eb1e9123132b90b93f2927e4c048857f3972fcf7799cc2c52894a7e8327eeb036fa0ba8ac94d7311b6861a9176acb05d949d930d7d5ae538525e91558922358a67e177d88b5e28d689324fcb26b55b5d5f9f0c95f0e72596992329488e5afc640ed7923f989d928a6643296893dd36db0e6d58e75a4913d4979d844d5a776a7)))))))
(br 109
(br 50
(pk 8 23 0x13ac1bfcb2576ea7e41d997395c16bff93ecb6e93b2582717de6701e712c90b25aebb86aaee6a6c65badacf9f65c8970bd6227536610ca98ec14ed7713f3fb70ae779ce26b715fd2677605cb815213ecfdf20cb32582751f2cf4613f68e9dbbf45a27f3f2c19fb7e9706b275bb052ee2216cf768fba75fe0401268cd583004c85dd51abaa5e31488ffe6cc683e726e597d31c1f036ea569560918839f33248e589638c8c5c27446256081ee79235031ce3effa996e9c3e2d4fc5d6e85dda2713f97aa01fde6ac190a9d7c933fd9cfb24297f8b51a48a73b07773)
(br 180
(br 95
(pk 6 18 0x5cc3bc58ffba87e6c53d57373c7a4dddbe9f8e3ba5311b18114ac43eff3932ce0d680629cdfa70a7a5483fb)
(br 30
(pk 8 22 0x125d6bec53120852d7a9610fc1fff0848cee14b3f4c93f4e9e30d9e0f897f8117489d54da37d4fa43017513b5475aa56324b1e99275c5d2c2306c4843f2391432cec922a7080ba727637d0fc67756ad88baf30cea49e90eb8cffe9574dac6b99e4dcc0e60496ac192d72b9d521cfba6956e8eeb9bfe7e017acf729b7506c68a5843f755fa55f79c9ea48d68ab991bff85360bed2e62264c56b805253649e687ece59ebb03)
(pk 9 29 0x1dcce079f54914ba44a7e9de0d6bedd39f03ba96b914862e9ab3f1ae59532ae99fff611ceb25beeb985c2bea948ad2e71df78441f149545463efd5196493e0f2ccefac15d4ae63642e8a47eb00bbe55609b7c459f05aba3b94d7376bfd06d52599c774fc89709055d1dfa82c0f4b85d73299c306ff9e391a6c7c926776bed2ae9bfc2e43b07f4e14c9394b8a40772ce183248fa6c3f7560d89aeede71489fa9891101e777577d2a75210bac4cb764d8e24e23995c948dfe9de03c8a040d8cfd4b9b2a935719afcefb2245edc09e48e62caba6671144adc894af982eca4f278f73037fa75768a17750f92c84a6fa595cd36a40793852ef83df4b28332014f9758c95077facb57353abb6e87c644277e7d4a0dd6c4950cbdc9dd76374eed5d9fe9ba435cc89d629d6c4486e2b3240b1df92a521aef847ba26dc174f0775cd3eeae254e54f2f2a0d6a66575bb1b867796eed54fce127fc7ee13fceeea10a7ae64903ffea4ffb998a911efcebb39d131594e17395c0c07830c497efb01388ef3d32910ccae6eb436666ea0f7c9e127a963018a79e8ec920793649fa467f8126e43118ee9b91d913737de4dbfcb9c9b152eac6e701acf0ef)))
(pk 8 28 0x1ce1df734fbb582fb0fb9a2ea0c296b1d51b3b5576c14fb5c42fbb125e663eeba78a678e3dca4a73b3ecfc9f220327e0786783ea99c53048d8d5cc6ebba5cd3bf8e7d23f90573ab7231113ba80c834f7fb753360993eb18b9a9628326daaf8fc29f03c732423a2a485c8dfe4e7cac4ba08c90214dba9b4bff2b98e9b80675761f169f6924e4e9abef0592eb28a078fa048492eb3ea44ffe964160257634180ddbce291154ca5732314d17a9dbf0a04cfbef3ecfcb1dd0c81272a89)))
(br 105
(br 91
(pk 6 16 0x26cc6c6fb5dac4e43bb48344a32a638c7cc2568f9a9820b2a3dbb452497e9f38ed464ef9)
(br 145
(pk 8 29 0x454d41ffcff973fcad6e1f0eed3fd3eee82e593bf9026ad7725df9cf1e3f92d8e6739fa71ff2d041f5701316e41ce2c833625ccf1eab7cb49f79a590ca321fff5cc4543e73cd6ebab483f5939c8e0feaec439f5d361d56fb76facd2ab4f3feff18ffb173949685a4229da96275aebb4b13b962a4eb865907c169483d486c64269aa39a7972cbb44747cd91e8261a798e73df9f4775755c52d22bd8afcd38cc36b11fef23d28eb7eafb1898e577f88f825f85ab2ed6cf05bfd219956ee44f2bb19cfc916754f0fcfb72097cb4b3d1)
(br 172
(pk 8 31 0x7d03f46af80d21a3c3f2556212430fdda8f25ab9dd3c60f7d7d04774585212ae82c770f95c09597cff95fb711938d30587e3ba2e58e687fb22c771f724fd4bbf3d63158a4b1bb482ae8b45d29bf7a3bc6a3ee4aff89c07b82922d7f8d521d1c3afce113b153ace179b28d73b1bdfe037eb2ba086cb5ef842b20aaa9b1e159e4dedc9e39b2a590fd6e75ac586314f1dfe7ff3995e64f0313dcd89038160da2d6e734c5fe4493b863e89446afa4124d545296afdf71cc2d32fde9b81df53b1cd164e7584e654deba3213fdb18ca90d16fb1cc464127631947f092c2c4b5ff5b8df0ff5)
(pk 8 35 0x1ff0edae6527b4a35a5b303b4e187ebb138d6a4ce5716cb0e6fad6ff1d83c270ed47da2b644faf9fe5603559dd1e268b707e1f1cd897448421bb8c60aa0ab8b6a1c73237f9044275beb853b51d93fd6254ef77a086cb52cf135826fea3247ae7f2dd3a8777393cbf23b338845a639b71cb2a275472435d129175ce9dbe406dd4da3da726df490cd271d3ebeff3d73b2be5dc7ee89c1fbd7ce47f539f9a573d635861e923fac7d2bb5d7ccf2cc7209474f07f1e61cecd2b3c07447fcded428c59bee37d860abeb4b9bee57293b99c69cb5043257e38e673a34dabe8f55b0658ff7b9a43aac6719bdb5b13d64611d1695db0dad3b22a957c80cb2273ddaeab2135))))
(br 107
(br 91
(pk 6 23 0x3abab99a783174564d2e135cd4dba3220d7c8c0f1194d488fe5f49714dc96841b7bf2c84dda951a965f203b03f19732e606ca17f732301abf45ba5be0be4655ca3c9)
(br 96
(pk 7 23 0x1068c77dc6b71c5d20c1e51ed4cd2b5f5cc7598e160cd3b041ccf6e574433ffa6b757e71d6c86c96eebf31df75ae6f37fa78b79657dcb756416373479acb2696e0b25d7ce39dc5bb0c5a8f17506aeb6cce50dcaf733927b054c37c187e8f6a8ee59e33dcc5388637f4d3ce8865c72bb2808e3c9)
(pk 9 32 0x1bb456ed54b9c88eab47bab050647a567a55a30c75c75c28eb6735d250ade33bea98a3c903cce536ba15f7b8e1df76f1c733a935125d6b9d7c9607813fe59e2cf523bafc8371cb988fd31d61648e3bd7f78330afbe8e3dc384e7a5ccb2c66703d8296a6ab24ba65b3ba391ae11e54dda3a7677d94659e96dfb99575a824e65adcde1ba6bdfa271c26647d4ed4a98a60f0a4658c7f4f5f7fae498d880c5956e854b8adba0b3d61555a42f5b9973db9671c42cfe17adccae2b0711989c70c678e58b4e35a2ff135d5ba2b6d83d3ac2c591710c3174c2b2ce6d5ae9a51dbdc44291a5db655d1cb9aa74ecc659a75dce3915fa0c55773c607ae42dbe570c7fdd34d358dc4df31ae7b50a6a734e71ce4e28251af8c85552b2c7f633dc5347f59c89a69b24294f53b51d3adb963226b75f271ce405dccc5cd3cd975c11ee6c3292e6825725cfd8272a6233901d8a5c4f722d95baea5b7c4171db574d27b5f1963676b00e3196e28219190596a59ec137abe07236d5f4076d742a25194c52a59e6f1f7216be4f9e898c8108dbc6bafae65fa98c93d024181d8a72a924fed)))
(br 104
(br 161
(br 172
(pk 7 20 0x6797c7f22a399a71de596c95f2d9bb1152d1ac89eb6b503cd80f4cea21c737cbe9affbee9d588eea42be9b6b6b873ad036993e6ad19fb6dfe2358a6cd59f9aeff4fc8aa6d76a564418de1da1b9a6d9e76cdd68a49c9f886ff8f1ac62b147a6df406eaafc5)
(pk 9 29 0xce8f44514758b235fbe87edaa5b6c9e19c697c69b1c8a064f67e47ffb78eb571a6c17f95eeebbc9f1479637c44ef95da5c28a5abbcf5f446476c61f5f82a95d7793c3bcc76b80d125641d8057f17a8de63aacd8ae037821f63155d6855d2bf3548456ea4fdb11afcea449ffd07f193dd69907e7ad35148623b41b88da7692798e9f631541f71c21bb93fbf4d83f328f75a2b5dff1c9bff0e3fd3d27b7bab182927b476f2334d539beebee895f1d2f81b9667089ab3f31cb649eeb06391759542bbb1be28c7bb8c75712dc704ee4b0443e67962142b067a4fc3eae4b8f4218a63aeff9038fe0fccbfdb61bdc79f8b6fd6a45520741dad928e3f91aef7f8b52fa8623c3b4cad5151ea2ff1dd3f295714b5dfeb20368a323ba7ca5fe69ddc2d457f9a71dc7f25a9c11470af8e7a1c9e027367c71c56db2cbfc733b8a1888853f1e5531918098ebbfe4c49b1dc962435cc39157c2c2624fab8af1eeaac5a5a708c3862564f6951f6c4f48908ae7f7fa146393f3f072358bfc42759927eeff528fc2708add5f20259698beb))
(br 179
(pk 9 30 0x13626c7c6226e5cc75de146a9f0fdbc47d4770a38731c229f2361ba5f757c9a8fede35b3d1011ff09b6e6da4f71f10965aa316bb7acf0722fbcb8d4e232555cd896bd4b23bb7c4301f1aa9fc95d160e972316991628cd68901b5d5697db56a8895d16fa4db560d1e7cac967863eb38e2ca9f4cff23bf00e399198e5a644c084f67c4e3d628b11c8cb28f49b212b5d508989aa8f2bafc7775fbda49bd720d9e28ea1ac789d2180d448f5aceb1647a5adb230884499c40556d701a8a5a8a63518ff864ab2e9b78ef2d2df5a45d0fba76d5e6a3cf4b65442d13b3646c5c2558c7fc8928e1f7f9a6bd6a2038d5770ef56a6fb131c8bcdc2d34287fbf750635611aea9863161bef2d1efa77357ef230886f5d1ceb3dcc715b6c95c8856621fbef0c445b6a64cae83f27065596c962440c2e80e28cdccd51c79b01076bb4a249e6728ad92bbd66bcf457ab1312cdf4bba904e53e1f2bafc8d680ce44e8910ae454742be857233db98ce559aee6d56b8c9cbe53e833b9733588ab5138b5f)
(br 89
(pk 8 21 0x1c7a2519ebfd772ba5df22896898965a298cf44ae2642a4516ffa29a89884e19edc960f2f453ad39f7e4286e4dff09f9d1320cb3046b16f94bbfdc85aa30613db1f4589c3bd12c16cf3dc8b3e7eb78c4b653d31c2706db2ba5dfe642714c4b5977d4fc4dfe65446f962dc534f56e65f52e744ea2db7f870cb1c08027bcfa16cf90be5b3c2d830b75c9f036daee29cd288c5551a8f8badb5ddf506f915ba7011ca8969465dff3634eea9d6d93d139b259a7208b5364b1345ba716aeeff9e9629e58fd15cc6892df7e413a9b1c8b8b73)
(br 91
(pk 5 14 0xde7dece23d19f56a639e66252f58994df221b111)
(pk 9 25 0xf909f27d5772b8ac9f96eb52e4e27c9dc93d41a5d56db7c8cd7c4ecb46458354f65d7ee6379ac2216539b12c993a8df4642307fe7fabeea2e89c2663a7c426426af8ba4708ed4c6b2088a594f540906379a94c4e067d3abea5c4d08c6b2dcff9a75dc27363f897759daf8a6237e09ceb1c75ff324b4efc9f484fa07c9cecf89f72f5ea89eeabb2bbfe37b587f4fddcc726d65f24633b957c53032ba355dc7f134c6895f1c70335e7c97c104d97d4faa677c3bd74968c6ccae73fe11b7c18466bf23793bd442646f55b1c6fd5aa8eb3e265715ffc26a61363887a7b139a32bf235118c293ce6cf98e5707b101d8ba08e6ca683ff12ec68ae671d3ece29e93a7eb16231a3765882484d59faaca212c83df2bffa7c56b752d534e72c127dae63a887db64b81af83552afc431069fea657314bfd7353086e9f7f8d4a6595ce7e01756aab51098e6f19392b8c4a69bab2251214447715e7de6bf077b05453c726dc701af94d7310818638f821b9d52f4352721dc7c73446a0fa9aec2233064b687d3471d3aa4b25b8ac912a2a3beab547adaa2c5d1ef390499d76e155d7c294f9157cfb9451ae603272d)))))
(br 99
(pk 9 27 0x5f92bfe26db836e961114fcebdabb3a97f06c131df5f3734537549d452af9398e0fa33af695d5638fbafa9fcf8a41fafce8a4c475afa2c9e5722e315adc629d4bbfc420f0a53752776e89ae2cb57c72fc6b53bfd8269c9fab8ffdaa75c8a564e397ec1532c60cff2339f914906e58e1ca9310ea3e317357e594fdfea41fe80c9508fcc629d6372d218df8aebf9f5888ef93ddf6283bb92b898ae9527038faee39db3cedcd9e594188886e5701df8c1e16383e833522f75f20ffdaf8ae27aabf4f96392a7f2fddb8c526b6ed7d821af51881d8c6a4ee7441834752627fa2cbf32193bb048a8c9ff52c84ee48b6b95d49cd293ce7ff6541fc64c56792a07ac55f33a2ca53e6b3ff7442bb8ae7a2aadb190fd455c564ff7dd4552aa459f6187eff2cc8627d49127c278fc33d1f9fea5f78af56bcf48b9c56393ca2fa47bd4846988e2e0869f7eef0dbbb76a293d2ad7af888d389e75fec3232cac5c84fbce287ea451d4b5976b24f3cc0ce171cc43c9)
(br 133
(pk 8 31 0x389e853a3933580f18eedb3dd5ab5d3f33bef963202adb9101e315965aead4d69fbfc5b88d89ee1d166b410c4375ddaeed01e331c57364bdd036673523d5c972c8e6db74e9ba435dcc70763191ef6ff43646cc75adda65afb374e27aa0db2991c6e145cb76a7e67ea2c456a45fee16fb82a8b07a11fa6f44a2531dda57c65d18fb50d53eff82a6a8b2b81662638eeedc65a31d2fe433cb7d7cb6a4e0a63fbae36eeaa5d16f9bf026c62b0fcc6c5b632b7694bba99ddada8b44efabf460991558b84b23ee2727b21a2c8c5b34dcecb175da11fb5f)
(pk 8 32 0x6b17acd57796510cce23b54c74fca6311088a3e6c36a8b421d7e6d1e90ceb4b6db938962c1192a430fd1e07a7e6f26571c35f192a3c3f4ffeba685647fe4b93859058c444e263cddf8b7af8f588a8fdc290c4e9503cdd135f74caf83dd6a3d0769fcb458ccf89b3529ee8952c98e714fc1fe910bfcce31113de6c394a9c5f2624c38f3622312b9ef7ed547b75d344ed307f27134b257d6db2be268cb64e3bfd7e6995fdd4bf50f735a7e461f8bade8f1bd8e4fb88d322961bcce33a68f38ba68ba954ec44996cbd68375de4ef3792aed5fa76d73b4b67a3de7587efa970193d9b47b5f23ffc0801a7ef91f757ccb7ba680489c57ed2c6ff4ed626b2c9629f8091cae7296134677))))))))
(br 90
(br 120
(pk 9 36 0x7c918382d31ac51b05da1d2a8f0f63295b9ef8e1c779245097da6e4d9eb47778fe4924a5f4aaef630f160a82c656f113ee30e0b0183fd8437fde793ceb4ec1504bbe3663faef7dddcfa923e20fc87b165f1efc154dbec162b4361f74f583ab854f2521a889c3a2c6fbc736dfc7629950fb74ae4f4fe63bbb82b330d0119658affe2ee1a3082c47e9014b3fb042b82d2ba5fe8c9bfc73fc275e257d65e26d19af216db55160fc79fea66bc9d2add197e48fc6ed23c24652f39f3320fecd59f3500cfbd24c594fc6fa2ca4ae0feaec724ef954824f137f8072ca603ce32ad681b2a0b693da1b7982abb8ab0a7649e80a4b1bbe4f5ec53fb4f39e423dcbe2785b43056c6469fb9d769eb797bdf1df22f7fafc21f59eca6ca7ac213679fe4ab92453efa7b7787b419dd3a7d7f80d3b248249216d9cead79e5f8492456cec3223b5ff0641230182456527f80b29335edd4e919b52f0bffcd7bd82a2b2935327f9cf139b0109ee884ae969fab)
(br 104
(br 182
(pk 9 35 0x6391534d5d075b96df90c63886c0cfa2cb4b213ceb678c7e793fdb27cfe4fe096e7317f163e39e2c3258e9dfa492bdb6399ac3e42417c9279c41260fe317f27fcc62d37c5e4f83bebfd6eae2785b3edb7fbeb4313aba4124f3c938c5ee71089a31b523c858db646ff60be46f3b8b0b8eb1338acae233fc97219ad639191205bdfe4f2b87f138bc9e5730aef0afdef7eed29e8479fdc553f1398e71e49be2407be27c4246d844d5d690fc4ede75a8eef84e9f1ddfe07db7cc36b4230baf09d8cd47d1be8f7f9c8fed2b75883b7dc2e8a589c8366988516bf16a98686e464f9234c8fc6d5739c89cde3f2c8d44707631f48c74e9155aba41130fdcc33b6c4727aecc7af1f7ac928f6da0edb3d5a87e37dad3f1afe98fe423f4c1f589617d74c9b9e7d02133974f6e5ddf93f27f166727a4f386773eedb68c3599c7e23fa398b3853d5d0bc98898efee61a96297c7313299219ab8ae34788f1335e34fdbc34cc2ae02d188b4a431adde44c598c0ff85a7ac8885cf7389c583)
(br 66
(pk 5 13 0x51d9fdaffdcf73acbde97d4731d620b2ef5388f05a4aee7f7107)
(br 248
(pk 5 17 0x12d5c4e9b01459c5777f91b5e4f37b9d8ece45e2b)
(br 190
(pk 9 26 0x589623898e537fb78f896776bc5db60fddc3bf8fd6b5b7335ece0757138d78887e731fc98c7713b9e41517d5da8e7b5ddf237f3a32a701ea71fcc76bdf2c1318fb6c8dfede8ef6b99cae5cf9dc8c73901861d797a7a4e8727dc7733d94cdb9ee71689cfa286ece31683be52f85a8e592c50dbc4eb72fba5fff09d3b3e5d93d9cfaff572b0988962575bc4ea388f733d98e7c6f46d733aecb9a7b9d3d8308ac7918f6f5dcce30a0f37eb33b5c55138ad3f05cb2cf1cdb603dcc8fe9eb07ef8db418fb041a2a8e69d297ad560b6d42e7f31c468541a785f79b4bff18c572d360bee7fb85c4ea611cb1347a3bcc73d982c478fe40f85c6196ae1387e7c9b29a74465e4ffe42317c1bfd2ee658b9dcfd72ba3660ed74db1e3b1d8198ee6253181d8df63c462eb99f362b7d214d445e7de9cd326f5dceb735f5e8b7cb7c5)
(pk 8 26 0x22547db8389d0dae635fae59eb93a447df5de4375693ca3fe5ad6f4580beaee1575ec163b178ac072fd737dc601410fa2c3de1efc656262dbe4d95b1c26c69b319593d18028c85bc01f327f7d7eb9b9e454a65941aed3f0e274adb603f44e698f0fbe417b6f88c5690ce2efa7a10b4c23b15e333be4771b392084acfebbc6f00805188eef15877398cb53f05605049e4d930f877018b0440a2c9ec77e3e89b7a7e8b2c87c7fdb2fcb9a2c0438ad4c2b44bf263130110b9eace785fac13c370a570771a703ba79b2627168453607a33aab20d19448c1f6dbc219257459786fb5baf0d39)))))
(br 92
(pk 8 26 0x212bdbc27ce39fdf350fbecef8b88a7d2493e69d80ede33c64f5cfaa75b9772b0ae8ec4d11e53bd6a46114bcc521c320506b717c9f892b81a29138d4b3af73c336e2f2991744fe5cd6f2d3b117b20d3e02b738a49495444a5ef4f1d569af0d6e8aa47ace06adbe83114b27aaef6308d4150ffdf51c30f0a77a4efc282bf3056473d9207a9d86890abf1fd6e9a694103acf0b94b8aa766f5dc34992334d6ea3b799bdb0fc771513e33ce15ec6906bd94967b04e27f0ffdf7ca5c362255de5dfe6897b0d45d1eb8a9af3f8f66115bbe164cc5b9643433cd45505e32f7a768947a290c3aad7a6df43e352bd3b5dde68f14e1d944e3bd7afc2fadd0db78df446991964f66a9de69b94355af8f24bde1ac7b3e967ae1743)
(br 222
(pk 8 26 0xd6d2b5a8911294bf737b68617feb15adcae72351cadcfe1ff5e2f14f3d1e44a03a5edf49f08e7f1aa0ec56096ecbe65829d8170a5589a76e7a8f7c059cadc0c5e0d7d6bd7e97deb19170f5a7d8c0b493ce42eff5cf562e780a14c7bf0b9986c6ea0d8daf74e653a9fbf179d99b39c09d9a2114fb5573608d45eb5a9b5103b7b6bac52ae12660be79a1fd9ebd2090b89c50fe9f7eee7436859271)
(br 100
(br 182
(pk 8 24 0x18df4ce03fd74e6ba327c92fda5af9f07e7f27ce7461f0b0ff1627e4a2cae0b4f482b75cdfe832e6e67e1a5bc6a9983a2e8ec0cd5ab09c41c9fa4f718d48257149fc566db5f1626b9eb705c79a54cb700f46e980fbf14f6a7e8f1dc5615cbefa0687f86d2f8a7b51efa4be564f47ff593cf807fadfb87e3fb48591e8229ff349ff3dc6088589bce4f53c3f82c0f14ff8ac528c4d226ee8f6333e3b2ee699ef3c08723f11632f036fccf63b18df7c77f94d376f78e62f1ab0577ddd1e8a6662b225f58c6c3f5c36694361d165f8889d1207ad6b9e2b33a3c9e1657dd)
(br 161
(pk 6 25 0x6389f1591b6c39378c2bdd0b93c3e834dc367f4eb3d77798ef5e7c72f0feae4f8147b1bf70fa0df7cd376bc6bdb7e6ae158187f2f6e8a6a70ac9a75b9e6ea79a1ddda6661a854b39)
(pk 9 31 0x3daa4f74ae6ddf30f3f8f459ad17a6c06f1c6f8f446bdebbc6f5ce669b82cae44baf1a8688211b787691aa585ee44d058de06a71cee787fcdaf2b8d41669bbc8e3cd45bad7aa7010d5254e2c24686dce07a20931c7add28b1966a72dd7bfcda4162f7dde3eb791cf8e7a34fbb252dd6a88814dcae353cf5e7233e28fa9b17be393dba9b82daf5de57f3173498479ac9dae79481608d353c2b571568cb25741cf9a65944a645868d32e7c973f73c07a31f01a5f7312f48b82f135e657ec9482da4075e1be7d0646e79485d456b5c9fc0d4f86ad3af04ede5e8b449cf2b225ff27dc8b9b49abce587e020b97c3539dba4dacc1df9a6b9869187ca9dc9431376df03d5a4fbec3628ee1bd2de3e9c89cc70ebf5b8364f815de39c10595c6302455b08c262a8b738d51eb985cae7f36df2f0d4a5bbaf05e3d6f78ce529ec489fdd2b0fe3599ddc4fb78a3bbb9a8be1431d0a13e32082da56e798baacfa8cfa473e298f90dab9539482da5cf1627b1a7c09e7af0d0bdaf21b2dda699a25d22b36cd4f3c760b348b9af63b727f046dd29b6c4760bf31bcbd778ace7814dd8d0a4373d1a869ca5b5e89d0c0e837c76bdfe729645159a80cbfeb)))
(pk 9 35 0x14556ae6e789d8d6b43e69b95fa6c05374cd7785cdbee366bb1cd10f8dbe239f6ef7c0536bf02a969b134a1aad06d3c50cbdf231586d256ec12bb617c7158635cc9fdf831ccd89c6f969f2fc087d25f61654db5077a8e9544b84b3d7ef94d8b826a4fee9f73f6106a9202bb58a8eec83bcde9f330cdad4ed6e7f45248fe26cac459b4187d240e5eb722f38560f39e4c26a6c6093b3bbe6f94fb7953dde0baa73513cc869fb82f6fa42e6af049187e353249d21fc5ce7b7984134f194fb49ceb3c331ebe41ad8405153b0b1bdf2bf4b0149452f7bec1ded85ae0913b844f0b185a56f0a1062709a779ede530840a8a7ce7dd7fa5b8abed82bbc160aa6e573942f9cbe35d7626208cb385d56ded54f835039ca7f3c5e59ed8512308fe73df4a6fbcaf1ab0415130f884c89eae27c58e70c2e090d6ac271ea7f1d85e179ac2873d5e536f454922f3810ce9ff6429b6f86cec06ee8e7a2e47f17a48e44cb3cc97e26ff4f8cdde37a1408e55c459ff610de6b3b0de1a56708d4c3df0c83f6fd377))))))
(br 86
(br 120
(br 105
(pk 8 25 0x1dd491e9e7bea2992e16301ba6ed14ffaef4452a2476dd7c9a70fbe8a3cee69c82472c57d1c2d5dc50d716e38d479c7abadab85baed3ce291995df7caee11c545908420611a97fa7cd852fbcaebbabefb44e6abc65af7c877968b38e7b6b82d0e32ea31d3e49e60649ddbf084b1c671daa69a4f13ebe122890beaee22c8e51b161b7416d9ea9e5cc714a095c3bdf936b20271a3d218ee412bafffc6eac7fd1ec32c9a716a6daabf2d996321dfe54c6ecb51df69246f91bf5e79acc6449f33d871ed957767)
(br 113
(pk 8 22 0x6e9bfd7652269b03b5e31c8d5d9b15465d506dd7b08e88583e520fc0fbe751082afb351366bda47bfdba323fddabff8e837448c26f1fe48d536273d289451abc03108988e7151dda5204fbccef92082d2ebb1680a6d1edd1341c5f374df562bb77c92af19ef5888d4b246c308b395f269e88e527151e58ea8d775135b5d7e97192bbfdf22263845bdeb1adec9204827d13d2102678f65)
(br 54
(pk 7 23 0xd7a0c9ff6e6a553af94b4d8094cea537fa593d33a241930cee8b4fbc613ba3f626536316b7467f76a9d47f8f23df6e388d3e3b98e4f63169f7fe9b4b6a96cc923d5e57cb657657bf703)
(br 104
(pk 9 30 0x539e8e2ff1fe3c8fe4ade6c8cfaa579120373b660ab1e1defdbe8514cdf1e864a707e060ccf71e3803537590d81d0ec443f3383be24eb79a2b1e38a70595ff721b9de14e969f38b5ebb97675f52bacf0fe325323d25128f5be78ebbc22bf7893b67d51ad03601bb0dd0a5714ef91af5ebbbcd2e610c26f1ada723d4c8d5f455ef03b1c8f37a7c92061faec030c2a48c8f932c30a7b0634e6c0347810ebb16b1ac9ec78d3035b2754f1df65ef184d6b3c33a7a6f3b8093d2cf8f34cae7df94dc4a47dde751086cc7c509ec7a954e0b1974e8af36aafc8a978cc6b2a710c9b29a7a6a2904204447dd8f1c3f23ff743b1b28d695ed779a7c06de3398492472323e29db357c22c78f8ca491906d60d93fb92f5018de8a4610a905aeef9a201afc431adad3a8395c1a37c791f7663bfdf2479a94c1f99eb48f07d9c759ffbc1ebcc043f03b1dae5307e65ec327d92c658f4dcd4b7f80a145beb)
(pk 9 25 0x4fa56be26f9478193fcf40e8c775ddfe671c75deef14f24a29ffaea419c28f072feef0199e489b749345f5fe57cd471faf5a7d57e5ce135b5c935f7d7558a3d76213393e29f28aa63afd3ebac914e3d5f7f8d54977d78cb6cd69e3a6e44a3226fcfe06c1a35750550fb4d2dbb2e75a9729c8f1af9a32dd093efd697cd783f2fe607cafc7cb8f7dc7fc623e5e298c2cc7eb036593d7246f4b95c16597febc0eb33f6f83a0c16926434e5d2fa2416ff6bc1cb32a91e34c8f9adbea30c8d10caec6e2b2e6392e552c93d924b8353e837ee892ca4aee7f0fe2aba999b863993ad9222f5a5baeec3657c3fb1c92998fa696ea4ba21a31f93e577994df578e6382c3e51494f95d8eeed789ea93f9bb3654f2c573575db7c97333cd3d6bcc72b8c8fe9f059eb44a6c5561812981b440e3fcb0a78cff929b7d4bdd758942bbecf5065351230362ba5f0e6382de69b4b75def7b)))))
(br 104
(br 161
(pk 8 24 0x258738b387ea3a87d783536bf7d5dc7c0df580d0f1e83e8f573abbee4481ccff8f60fc5406fac091446d78d3ea1d368375de421d438fbfd734b259fd769b0308866175895da2835aa39d4d91a74f2f78d71eaef7acaa75019ed77759d464a48adfae378abf23d83a3d770be575f947070d0ae64ee75a581caaf963830aef278fd43a6c4d44a03fac4236696570ef6bd7706be47f1dcbbdd7df)
(br 89
(pk 8 21 0x7343838e83223e031b259f6f03954291f4f19df6f637a58fc418f87a515713e286753171483b81a8ede198956eef99caefdc0ef37bed4715e299c38535297ae4d69d32e85c841a8fcab338ba44fa9e5707a3373084ae10c527aed2cb98fc124b6708cd84242968a194f0e857dae6109a8a73607ef81d5c0efd790a1e93c7379e405153e21faa46bc8bd93a41c58afc6e79cf412ba29d4ea1cae4bbafd27acedb191bf5e837ee421137bed125353c35b98cef63e278bc4326d12210715506a9c534aeef93e58c63e0faf1e6298cc888665f40a158e0fcde674531c9eab01f9)
(pk 9 29 0x13e331bec421d778eedb5592ee67dc180dae537641f5cc06677c88e9b1567bb9b5cea3e032990b161d5ecb4a66b55ae6037c93f340a48b6c939d62a8babb2d11f9a1f8851dea9dd39acc812e6b2298b8b99dcf75f0647b0fc434d80773c6533baa221bd604f6b985f9e3dbe93bc39f62500fe5d91ec12672bbe47c2a9a79663803af8114e6e8944d6b9bac501bff0c753536a29727c170372cab22a221335ac72253c4700de6526cb78894d7836de610df57eb045be7a29aff31c9ed71b22328a957d3e1de111bc0df64651173382e676ba93b852de4255a7c0ef5335cf438de218a37a89d68aab6b93df92883a9bccfb57fd6379669b6bc65f3ff1e84296079b38e57f3ec4ab2995f1399cc6b12d94d8185c44322d60b9085bcf45296b92d7355ba717515454cfa58cdff89bb1514612f46c45b7731ebce68a55fb19f31995340d299c4651ea7c42bb36d99c3e03aecec7be638aa273f66ae02eecd1a14eb89457c97e68a18a1baec54d0a1f7e2531a78466185068a6ebc5ba9bd6f515f4da28c91a43c6574bb5e9e3fc9444542a95ec44edb735774d8c8ebd7b9ea68d7f68514dd73d653ff8335)))
(br 100
(br 64
(pk 8 27 0x1961a3d25e5b58b43f0489f33f790bd3448459c49c333d1d8cf564918724caacc38a45a2497de048de4fbccede4ef3599ff70ce463c6308c7a2503fed9a551ea24897ba66fbc514df3432c6229f1cd463d9deb28c29dbe47c95f9e47de652d6329542a6dcf1b2412bdaa1fa25d3619f78127d86ce4f009308f5607ade4fa8824822629079bd1536b991bc81c7c3dcc949bcb235dcd45fba78e891b244520ab12ce35fda4b0c6cc7c4314ae61052cae3e3fb3966023183cc92f1432b242df9ba5fd1fb53)
(br 174
(br 234
(pk 7 23 0x3183f1fe7d6cd8d9aeff1d2195c82d7869b7cb2bb779ffeb55b5c52f59052a04f8ef5ee977b75f795dae237e1a7d6f1522180689fce7abe8a2622ff23c46893c2e34d5cb27af74526402036e9fc7df2c4ccf73c326c37e31f7151fdbaab31dcc4e2bdf8c98c098c1ea634c4eed6b929cff5cf1ceb2a94447b6af8996eafd74c75390442d7ca6228a5205af6ef5)
(pk 9 24 0x42d17dbef3564a0d479c9469a5f962d4df34531f661fad4dc8529bfc4ea7118fdf63791953eb0c971fe631d10b6be0791a544db641137a8592caa792a0b621d7c44095f2799098041f7710464262deb5153b2b92b2c534a80dd68b9ebf3dd136538de4c3f6e9ba05377d93c475e318b6883aeea9dba0233476012992c6afb0183b76547df74f257e395cb3d44aa07a03115fb33956446795ff30a7462c95024a8f34adad33d1257ad73c1e8b867967954bbb751f47612a0e0b1fa226414ddba024626f53eba8991afc6482576e8b250175479ac0617119514f10c25f9527b798f1e6659e8769d8c2bbdcf19ea3b79cdcf1c0307c5cc65d111305c2e9301a57ef0b67d3292a8678baf31fc476bd365b28b01278894e187e08e051544b2521700d7d734aa6d2d8622ce51221cd80817af5dc1d1897d6aeeff7d25984555789))
(br 222
(pk 0 0 0x0)
(br 190
(pk 6 25 0x10b5f4be6f0bbd78c7b3fa7eefbee47af2863d98693d77eb406dd06512835770bf5afa464bff3efb8cf0eb5a4beae61b95e8adc0fb6faa775)
(br 34
(pk 8 20 0x5fee85fd61f18586e892bb5e4dafd665ff1520cf2d75cc735b80cfe0ffc73d667290227a0c044f0cdd01531f49b4be1dba3f82c0b6ec4a8b0d00c099d1285a23755c7f07a5de3fdfb19af9b33c908d772993295cd8693fe20c1f8942d77a5f96235dc4be64fe598f66de5dcb3fa059b25de6e570665f0e012b82c1edc199f0f82d2536ddf8e24b751e9b016be1b279acde9e3a1db7bd6b513e696c7)
(pk 9 34 0x289f54c537d027259b7fa48670c9b1f374993faf1666d98702e1c032309c5db63d6d33d9a250e07a4977cdc039f31ba8f93be2caf816e9374941a7c043e0f80a4a7c0ea71acc7f73b0d1257eb70d06c0e295cc348924a9c1f0786c340fbde8950ed1eacc0f2c598880ca71206a2c179622fb4d8388c0b75766c370b3a8737efea6b86d5381e14f863ea0faa9b5cc72403fa8370a03b1a2df55f47a029647d42387afbdd321b853f7890bb0df5e3756e9dad68dbed7fad5c83106af3bc471ef45f641ebdae295f80c888c09d43f24272bee84405aff59ffcc1df1d16db237d9ac0417bb8dfbac78e0ef7edf5de20f5dd31fc8c0444d7eb1ecd3cd79b9d69995c3556853858d92cd0a4366433c1be8897dd1650cae0f1217f7749a3b4781b513ad337ad36fa57def03e327f117daef42a66758a77ac1baf4b44ac7006652d12bd60b0fdc3937f5f98c86cbe95))))))
(pk 9 27 0xc2021f825d311187735b237f3c10cd8253e61d5be465074767dfdceb037fc8dba9542a6eb72b87c6af94b57ba88d2a0fae626ed3382586ab0fd5e5797118580b1abaa5a8e3fbe52e5855ea697313e6ebe83277b9e9f7eec3743b7254195d5f3ad0a61eb4b99733ad3e830487d7e79015b3df065bd8622ff237529a4f54e75b77921bc9e75216ebe4b655ebb973bf289dc8f9b491715fecaf947070f9afad3b244428b25fea0ce781073fad6f02646f308e7a9a3202b9f7c0effb6181fd7c421f61ca956129f3ad5cc128f7916cd7319f9eab41a7d5e4d8845c214b27a14ae952ee1aeafb77e49df25dbd2abbb0c1201ab4903637c4aeb71c1bc5aff4dc1745195daa8f6eae6969b2d957d16a3830870b80525735782e0babd12a3aefea57e7a21b0df675f99368f11137ee0e3f8ab354f0c85dbc610fa880973fb33b6c279bc5d44246ff353))))
(br 104
(br 206
(br 70
(br 42
(pk 7 19 0xa41273fee99cd6b44858e3ff3db6cd6453d3d31574df79ecd6c6f22eabe1a6bdf54fa7b9f845ae96fbdaa27a99ec09aa639757c6525a63df85cea6832089db69b014957d1646fbdd93cb5c0c2eac4039242239f077830ca938e4b02119b06b8e7c71c432413c9724f6e63d9b614f8f)
(br 26
(pk 8 30 0x1aa5d7757c7cd36bc47752bc3f3902fe38307e7c96599a626aee97391be4edb3af4c273f2be57ac91e5ad72bf762bdd576da93dae6b464b58a0c8ffcbb74cd64f06b371e7b2bdaec12cba8b5e4964ecd89ce5af07e0dfe9f87e9f224793fd44153608a6e229fc9647723f6d7707e5c3f39d52bfce08ab9966388fe463c1d9b75f34c4d168e66c56a9fbfc4d4d9ecd33501a3c7cc6b314c343539bb9372f731ecc75ddfe049e8bd7731dae876e77adaabb0fcbb819c845ecbba7c9)
(pk 9 29 0xb320c63fc87db092f2d3a599d5f52d8c06054d3e4796483092372298b3229e397cb5ebba49c483b38bef58c79c77ee38978e3d7c032e771f2a6715723997236bcd3db7c7d4d916bc2264b33908a78e5affdce2a5f3d0478a966ea462f01dd8652ef71432cc64f76dbfeb0d33fe5d77286ebc54973ba7472c7164bc275d018b37bbc844f705f53497b042109f7cfa2f9ad8444e6cfe3c8f790e7f7ad5eb43b0fcd853f71500cfab1834fd4d3d00bd985d8f14d1e895a66c217a9b1c229f93f533acfa6daf724c01a99ecc477251a7eb7b96b42f365ec44347a996c95ed711c44f74f891ab5e832995e584b64fbe253f41d83e42e72254ae71e23ac4e73eeae91e121f86407ae44a300cf37673d7deb3d84706e75d94a7e2fbcb4e82fd1c239683e2a83b20c9c9bfa1784f3f31c4246b9aecc9d53fd7936b307e9b2cb1cf896d7a5fb14db6c9193d3d51c24eac12cc082fa26be4c1f293c8baff6bac5ceb9abe468761f9ec06d60684c3e8f3c80cf666a4f012e7f29f135af0cb4d24d7bdbdfad)))
(pk 9 21 0x3abcd121adcd12bbe3fcd4af8cbcc6c9cf57b0a72e657cd5c93d1dee4af34480cf48f4f68973abe6b5880d19b09af237b108bdfee1361f9298357b968dfc73549e7135ebdebb8aa39b845e96217ca26491de24d6af6210f7247c7b10baa985ee23daf793646c0d7c9e4d9a8f7734faccfa6b0cbda7d0602e2a320416db47b1a0d73ad402a63dd7cb9a59a977aee4f4bc97c546b824f4847b27a5e0296359a91973ae8255f5880e21802975a87c79e114b585e42b1238537b1977c5ee10194e17fcbaf5a1338907778a770a584cb37507d4df69f7b31be53e97c1603f1cbbcaffdcfa836345a5cd30340a7d2f9f3c94c9d44e1983637eeafac52d2e9f3158d9d4db2f13dd8fdc99c835a7b292ccf77c74be699c4538cbe4d4729feb3d6132f4d99c12468d9ec14e8c08a6e21c55ed2fddf7711cb00eb8f7af005ec4fd773bec12b135aedc3d69df27853cfcd51ec7))
(br 234
(pk 9 25 0xc6e701ac51ea9c5e9f32c370361789f1dccfd0bf1a0dcf669b7865663883d7d33a3dafff0bd4c7391e712d4f8848c0965fec641b711b6ca66cb77c72305bfd3e3e0991c1b04164fb9804b31beeb4f7dc5a417c723798849edb1382d77abf44dabfdca582f1f1c7036d5fee10ecc5793530d9f4e1a72cee07de7e85ae421465b83d020f905bda67146c5ebbc26a5764f0100a339f583ec71de73b1834bbe0bd6646faf8b9843453f01b7ac98f5e23fb05cb89e8cef683b3dc733e23d7991bdc47bfac725ef33e8bd76036bdb4293242972432ff01b9725cbce53e199296e2ad79546b804648c71b989fd6ac62575982a68f291628c5a4bd17d0c8112c0dc7ae6af919df71b26b43b7ac9c712cc1a71f6cb9e3110dc46ca59a60d895bc712de0c8c65f4bc0fc7b5ef34b5de6d7d99e483987f5416ec94b5e974b24d4e2f07f05ce11d18ecb58bc5a3eefbd135f7d85e02e7264f6b8b31960a9bd9eb01343699eca19660b8df5)
(br 220
(pk 9 29 0x1730f97b6a591344e9fd154e17cd9a60b1cc5cf188e9f9a60b10b4e09df3737200c2ebe6a2be1f3b3135bde410d7ea5f34c7b0b05e6ae20fff86afaa7b617dc6cdfe7b33dcd60d3fd4354e6a36fa3bdc263aef34c168dc540b3a7f90a77b334c1bf1cc77e14f3e10c918d730365e6989fb6bf4f82ce2ff598f96d82dc9a6536c2e17c761bbfd2704632bb734f9ecd5c5577b2d5febf2cc738271492a808de0e646dee577afc6127e3dffb691ec7387d631d664111bea798c4e3e7fbe93058e5075f24b6c84933e0b79c2131d76716d81ad5bf92fbc933e9d11e34fc4c4f379ecd31541e89ffcbf2ed1d7c218f023eae7f202a609ee66a1a803354997ce4e279339053aaf91b041a638c7db31df8f79f97991437f82c555f8e49d23c707c8d731cc6fabac37477a086a3b2fbbe3b0435269d984d69b7be5873322313b194302418089a328db885559816461a011ca88bf06a7144346a34caa724ffa0e69f7fb87058ca19c8364f5)
(br 66
(pk 8 26 0x13e4f6aafcc85eb1266b059cf4cc7ec27158f4d849e1de46f6df08b54ce8f63827b0bacf70933f7de6492f7178d900ec24f6b8654decf6662ae101cfb55c94a19caba54f061f899e419273f361238d3d78f7f58e9934fd8e04e3f6135b550ed061f911c57612861997cb32f0889b0dcd7c77b1bd672f662995a994f18f1b0cbd84c8d1ec55bc3dedbe1ee4fd9db53eaf8a78c9e60c7992f798dae4671c3f3c8f264e68193cf6de084ca7c052ca1a0d8386e8d9840dfc65332d55892f828f46c2ca24bfad2497c1104bcf7ddaf46ce4b32a98c712f3ea9966bf39a05af31cf8ce7ba2609ecb64dab9b1521da367bd0cff295cd5f5137968f724d729a78e250c5554e0b6bc4d6da7e92528d9a66b2bc60b7a5dcc788f6ab85b0e081f5)
(pk 8 22 0x37abe738ea2fdccc670916bc8dbc22a4235f075f15e731546ff708f98dfd6931b75c53fb68636bbe969b6d87df2ff34d397d92f5dd3c927a97dc2fdcb9a49e5d6a3bad74ef36713c324f225a069aa63de6d46cf69deef93c611e72799daefbceb5f23090983ef73e70fabe115b23992077bc87dc240971c266ad7031c35f4933bef2979ba71d69ef5aecb585393cc7757ee4badd1b03697d7731cf7ddc5586ef8e6bd3e6bcb404273f27f0639ff46cc8831f0d31addfe973881b46f6df1a609912dbe81bb6a21764f7bad6ba36fbcaf35a925c32e4e38421ae12994e1a73e41937eee2a9d01949a8e39449dcdbe3ce77502964fe88d4b2fa7108e310865e43e1162a01af91937db85a18b524d7eb)))))
(br 100
(br 174
(pk 9 22 0xa65ead4f5f38b489104341235b3bb5f75f25a254564b9a270456a075e4fd7360abed7011437e74cc89f31848939ead7c51c555f6089d8c82bbc5dda6de3081321bccbddaa5160805d91ccdd7dfe5e3cb298a613a29bb98d30199153b61f375f5d54262d0b406d77387a6335e6db49bdf98c4e8201963e81dcdf68c410d82b9944d4f5bac5f6b5555de3098dee44996a956889aaea2d774d834e4c66b7d396f28b4d04e88b62918ebb9882193359d9f3af8afcda08c9d75429a22f078a45f789bf6bc7c036dc6cd218bd37059f48c031f7f94d2fad2a7b98d326982e47226ddc6433aff8e0057ed7a5b4d68622d57d43b69aee4f09dc82ebac0c65bc378989da62f19395b8f6fade5bcc169ba08d30682c0232037d867eae606d13dc3fd6b5f7787b7e89bc2622079cb5ebbca6d328afb816b70d13453fe29df9455f37b67905ce022691cb36f040789a96029fd61b0ba6d27e05817fb4c277344325a9307611900f02ff2709fa87cfd99538fa21bebd744034fcda32eb26cafc861f05953fac4e333736127f36e402b9baa887d3c9697c05d11f01195395)
(br 64
(pk 8 23 0x155008054c9c33eef1875544532f0bfe38b2551aebe4be6a17aee461aff2be26f382751eccfc4be067dfe4fdb4733245fa1f5cc5e36a9a6d44fb166ba7a59c80433f42aebcf66399656bc5432a6154ff965f5503f44d54809c0a7ffeafa2a7d8cc8f28c6a1f395cc352991cda89f5361560dc552a5e27ee65931eccff2f036537eccd32a7e2a30f98a62741e14c1e4daae7630201ff2d68361f392ef44c7e660fc72862f099a8aa8b4bb7)
(br 74
(pk 9 28 0x7d149d4a48c4e29ed6aef18f2a1afd985f825903606db9ca596e0141a32bf8c46b706c47fe686bbc4e9b7fa5a1dcdc69ca93ee4b35cc2c2feb46df148c96dc829b4946d12868290dead3391a626fc765ab6ca1a584f1183f45af53a489db0f509810cfad462beb5b9666e35d2b5f012252a8df69f88c3e729b03110091a7d3714a65b80f876da9cad6a6feb2cae61607c1bd4bc2f638044e9511b92cbfc5eb9a4a6ca663a6f821796e07d69826db9edcd39657349397d65ab8aaa71798e0dc3615a8181f8ad657c09154c0dfa0682edd27aa55aa02d439bbad1afd675bbcc7305c8dbf161cc36619188eb57fa7e69cb2754dce4bde366268d7823eeb4ea87607fad730b21bbbc5e63ebcd7a565f115c9af867ae7c96c725a9835d3916b311e325f921324acbab6a4623272f09a5a7eda834164fe2e6c0362faa5f1f1a68b4b09a1abbca1936c6e4c702d6675927c797f5e493ad7c0ba9d8cc70274e59b04bdef5a2c1737aa84ec64546fa8b6d93c4d495ba6e61)
(pk 9 28 0x2e73f952c93c12670419fcabec5ee68ba960933e8626be88d7e76a293e8d160932a2534b3ad196087cb372396f0c97915255ffa5ad4f5202d4954cece043e49ed01be824c8075f39f2d53725fd7b6df12f9c89a6537036962ff8e0594ef5865bcf5955d657c3244a5e9da8bd633c9e1972d0fad350ae81529683b7148642d8df55f4b1ad4e19c97a1a93589edad71ad4c0bafaa70fdd37db0d3b0cf8a2f04bb4074760d54bb21fabe4af6a2cccaa8d40f3a694da199517b80186d82a3b2f7abe81b9cec217d15553c8a70a7fbdae0162a35d528a0ce496a25f70bf732e7af3e9bc0866be01b72aa03464c1794fe964f76cf36b252f9434f82d82ec8538fae71386c6c88b79b48223c10d3e39cc1186c362f0377796ebde019c8fb5e234931d3f4f907aa2653448d67ff3906ff2657fe8884e2816b5a8957f431ef247d36c36c7aa04274be366c12f09df126beb402da22fb1eefac11be0139aaa01464129e86ff3917a90bfe2a27778bd8db6db7d4761334dbd860bd78fffa3e6417b79669283b5fa0c0416d7c5846fb55359489daeb741a7cd36dbe4185b43196bcd456b255f30ddc4fb1c5449d6537f9065758c0993547c538b14cb22e8f5))))
(pk 9 35 0x18e2f3a5bfc4e16efa3c4d0afe18252bce01ed5da3cf774d2bd3b042b2de530eb68f394c16c146c5547e5e9f3ecd884a23e766491b0377112eff61bfade113c43140beefce9692e139ec52fa55b4593e45e8767222953ddbc4faf89e127eff653165b4aedccbbf0f7c386eff68a534de36cbe4f27119b582022e81e8f25f64234412210f87bcb5f8ba590fcda1b3956abcba6946be28f44de794547b91c9b78469dd95fba8b464055d6d88516a26d99c93d4c4e455cfec726f5147bfd5f9b97304d84eb106eb29f3f52f7bad1d77339dc8016d1ddd61a458d92e5e92aab87cc0c5dc1acdcba7d5d0e3a5d8c5342e595d835dd36e12bee66353c69d5de598d44237d03739178c7778339fe8fade8d3e01ea0b320ca0d2fad17512e4b2f85e32f9058ee515cc774ecba21973729f1f2c544653715f8c9707f4d1bdd6cec978a454fdf40495efa7d2fb692e4e31518af3439eef5d39aa60b6c2e4a6d5dfdf13a25d52ffee0656a8db5eb7179efe671004c91c47f66dd7cef849339d1f3d2ee26210f9d6da94c169f514d85f7fa58fb9cfdf167f2ed79ac549b0bbfeb)))))))
(br 106
(br 123
(br 161
(br 125
(pk 9 27 0x15388f6d2f9c8fe30d183bcc0d03715414f86d614e1d09c20fe8eba3f053e1c2879db14e0753140ee2285e20ec6bbb6c0cc8e773c69bdddaf146a148622e5022339a7f3ce1b135cac60178d0f50de61d0f89e5d6ad39fae11b0dd1b34d78e8311ea0e1f4bebba8f1de24e285493dced711619e4d7020150c2847361388169c9db12848d8617069f30a2cf4e0106d74730f475527974e2e87c06d0a8cc93b8c2701e50158e4307947b5752681f93967c452bb83bab8503755a714bee9c4ed758b95f7d9008a5181eebf3c0e239980665eeda6d9e48a07579dfd7bc4b68c7961ddc75c3dabe4311fe5879c30200df5f48a516bbc6f695de29b70a07a111bc5f22f6bd5515506e2e11da9c90aa16d9b1e4c95ef11bfcc35ae23a8e9ba85622215f28e68a831d7b64cc2a8cd087276148b26b4977e10f8572cbb8cebc0f8ecd486df350a6e8d9fcf254eb650f2f5052c3a10e1ffaa59e5dad7b99f)
(br 120
(pk 9 29 0x29768562dcda7c8e2870ac0963e218c6b793c6b6714fdbe45e79a6e667680bc5b6fb17c8d1738533e53e977a34fb5de21f055776bd47603a48d85266551192ff89148d628569df78893cce175dcf13294888df34edbe56b9939a009937b4c5149be17c1538bc53775a1150d4281b60f9a5f00cfbe52da65ddaf0b43446645e175caca2bcdf5de2bc5f4d9fc296f7ca6e2f788c95e238d7642b46cf99c45337dbad0b8189f2b2326eeefaf9178aa32023f8af010f88a6d94a5db118bb976a1a68a67696da1d88b28cbca34e7cb61778f51485d365b24f94ad9bd3a0717d0a2202db6bf7c35bea8ee9bb52fb5d5e2680c67651118f38594f35e01320e2abf6636faf1d0da76ea3fa90c8b9539df5b4363fa6633ca9fab04a696174c6c87e8ae142bee348d094ce63bed03f280377d0c332f8b7d6804b6e17ac6133a28adcaca2aa8c7f38bc4568532be5aff36d)
(br 155
(pk 8 27 0x19577edd77506fb781cb5f5a6bc701dbce45f03fda8d83728488ca76a843f4dc734ea2d2df5a68d3dc445387ce011be1fe79af55468a9662aa6ea3b94eda5e6db23fb1846ea1cf7698bc4e0545a587c5df634cfaef85dcee45563328af0d754b0f89c0c850d31693cce2746d7bbbcc2f995a42efae671bec69b80d868c34551fc021fea3976b8efb2e86957a373c2fb4e3a70ea17d91a0dbb8ff3e3b53e83b113385dcf61aad6348696486e7cd87c557385f0e2f1fcc40301f9)
(pk 9 28 0xef9e21f0d43602c632b5c557ee99a6ec32b4f82a7215816814e8361c151b7dcef1634de849b97c97db6f19617c2b49374bd787bb48d69bbf70280ab70768d2f80dfd6b8d3bbed781da69b8680c018733b9ac371b7d3773d0a140df1bb81bef77cc544d5de37dd978b4bedc2d7339179ee7729cfc36d49ddb13757bdc5e009944eda89a8c6cc3e9f639b67328e0102b2b0ddf5e387d2f872140f82686e1fba6274fa6ee4c80ef40dc539155ddca7ba331c97c0346e9cf2ed27bc516eac68a81b9eee573c39165e14b698e6c7f3ed0a06e2fab4314b6bdf5ca16a23bb5628b07e68d78dfd519f58e6c9bb17c869f59607da9e7484714e4d372948acdaf96bd2c4605ea2f58eb82bcd68a06d7a311db94c75752e947b91bc41f524e2e3913c758b0e72d71735e74da17ada7c045f))))
(br 105
(br 101
(pk 1 0 0x45)
(br 155
(pk 9 25 0x36a6f178184fe88e9669bed5f2e05139c4825b217d164b80edc535c203d3d8c5a4bd76d973cee6bbcbb457932438b1a725cee8c3bc1bcd92cd74b4b9dc0a2f87723457f0cba8e4dfd154624de092d0684a11dda63c9871a6f0fb7d76054b2cc826fb9a6061c03f930c0e071f52b117add8df4d6d73efdee98e60be825b21f85b2fa8d334e26d9ee9ada9ac3f0b6ed6e416b80f0f20b02a6e5907cb8bcd0e35f58e6c2bd4815f45d5b9653b1881f6ac7622728416fb630941893c38be3f937528bd4207825635882d2fa93627e7b91183ee0f734d6af0b574e00d5f4a8b349cbc8c55cd2601bdc26efb92e2f84ddaf33df5c2407d4a6c9705276e24bc218a43e773af4e45dbd89042d4662a2c5f7163120815a694973ec5b1631208be22c06e5dc91b6787f4302c3f8cc30f8c5da52455cd2326753ab48790c0716a90ef2e68662712f09bb16bb9afbc0dcbbb2598f6fc59054a2cc14d32351c6b9796669919318bdcfbf90736192e3e2f524dc1d814820f1d8ca590c43722ae9fd53)
(pk 9 30 0x2dd1ae23ba5df6a10f9041a59b0d5d31a37881bf4e5a18e623607977cb5e72639638a300d56164bdb92f219326ed62d2c4f1d79a439bc06018f269578afab0fde2b107f861d8261b7cb8ef86becd0d92d4a1aba2e8cf0fcaf03a34ed3bd47189cc0327b684d8dc83c08ec1e1d492eab1378b1687da829a16bc1efac6593dd3bd0cc6460940dce2da98c392e0f2f0aa460b16f2e46c10e6396630336b6ae7eb86fa13be6f9700eec4c75531fde577b28d6927710d863ba2c476e9d21be8e6d0d4e6c6402e3ea2706d0f58cb34dfa87c8237c5574e699e5627b8c51b31c27fa13faa76bb2ca2ce4eafa6791b97019128fa8e0f89dbd6e638470fe09426227b075e3ad8a6e72034b904b20a0fb88a114cc43d7d31dcd38a6e18b90f9d4df2e45ebd760546421ebcb041079c8ca6e59ac47736aec9e2327d5f62853050fb5e5e2985a6dfa05286fb14ed680a1696d2d7fc897fbb5a5)))
(br 91
(br 145
(pk 8 27 0x588678194cbbb542894c72864cc532e451b194c4da4dd04b22ba50709cbc0f1cc574bc563982a8b028382c5a9752a309a0f18b12c81fa4bee478d1c0a6b2c2ed368b46d179645a16f881a8da54204ae43f82d283fa308cbb482c1e05a86297993cb6db50b4a17ec0683e0ca51afc7efc9e2463e3880bc4e412b0cceab45ba71cdb61304a85509ad187c5d2c205142b3f4c6895767118a362f9bb0533686632302be5d3aad628b3dda460ac2d23dc8e232e428583e6c1922d3a6b02b6c8bab111d5d74c53db826d41a360ef14dc09061f464e83c737d2971f5)
(br 125
(pk 8 38 0x3cc70ba7c19f55a29da5ae6b44a0d1cd061623d84de458540b7134332f163ea6860a759b9a1db8ac69cb94772311ae16c7106de0628683788aa5e11ecf9152caef05907cc8c55158345eb778814e52e1c2f25c2d3f2f86b82beca4da7b9a683d78c93c777896c473eaa80eee3cc5e3b83a5f38ed8aa2b5b80d3310ae9ae9c0daf38439b4e1e99c483763089dc160558eb98c8f2e02fcd6c0b4be8607733605a6ce2d0c8c5ff22673669e5ab027c1155866b05aad526bcda66b1799c5cad20503cb9eea5a1)
(pk 9 26 0xe83064c699874dc0356fbcae79cf6f179c82f4cf9f36b14e98be52e16eeda5f206b2948aa0b01a500c52052fa2c2f977d0f8075ee585468c4454701637ded701a0d21bc76cc756232218111d815a69f27305f06c6fa634df940a1cc776239fb60c54ba3b9caef8d62fa1c4b8455a73fe341d9d3875ddf5b68c4be34bebb8c5822f9bcd8234ae7e186f0c55bc45073663a35a31c632524193b954aca1381f1a5df2722c75e0cc7c2233100ce8e6a5a1263cc74d197ba705a2daf4b88f1930bcba17fd73c0a63b168699847760b1d9a43769b4e34a9f16f518e21be44bf8870c2a8ed38f94dac33c7cd8204a3b521172e3b2219753e18f840a6eab18b5e674fbe8e10e31526b7ee9d37bcf431768cb311ac92e46228201f172805af6382a25f5e1635e8dac4b82a8e0b01a350af1c1187a67ce231c7cd7ad9f4ae9445a0dcc77d0ef30fa758d3ea5b1149cc42cba0cf38d755597801f3976935ac4b663030a9f1f99755663bb88dc63104b8ecca6f687371b)))
(br 175
(br 63
(br 145
(pk 8 22 0x3ffcf89342cd38fedb358b4572ca5440a83c7c87b2e7551168ac7c0f43401d8b68886f9dcd4de5b0cbbcba7b7c1a321c29960a03cd6696f79ad1be22761a894a06e6d5d810b353979e2049307aa203c14f12d3380aa409db2bb17503736cd8454eaa4f709618b37603cba03eac0f5b46b07bce42cb01eab2d34bee3602a5d29e26b1fc5e17cb8c89f431a259374f9a51273ee4dca197554972c9fd56f10287f50c5607e59430725f513aac2cda5082d2eaa92c7fe738b49a7138aeef12f9a50c5627e9c97f20d3e4bcf9756cf78d4e7c8141e0584dced20fd41a1fe6ea9c0f7c8be0c0e66740e9d368ba05691396452974ae9ba87c05a2024bcdfd)
(pk 9 29 0xe42d59a179bbe2e808685764de8dcb35a7485c65792e6c9f09ba4f26996fb4283c5dbccb8e5d73589d3a07a5d492fe871e0c0f4ba6e03b2bcdb7978beaac99e202e5b5fcd16948160f3e95aad334fad93bce05a5a75cabbce29b8ad6e4b720a9af2e0ffd394ee4b6d03de34a26c981ef12da97e45b18c38c10e5ae74ddb3c0e0ae49be9c7716d5e73416c69d34dac973b325c1e4b9be071f138e60c7f5bbe6889bdb392f07ca53a38f7672d70b49ca20f73cf3d78e3f281f194750994d6d7738df72bed287347e8932845b0e3250689a27710991b2d03c4e771565ae538e26db73d8c1e594a38ddb694a26322738b9cda6bc1e0a1372b9e13b68b607ce80f57994e5e78320c831f2f2949d27e3d46b6195672f3d337391b97798e5e7ae89fd6021bef06377d934c2976886e390ad39d3974bb07bae38ea4078c5ceaf15e70a2ae9a2eaadcf1394b5cb203f94e7fa4cd25784c31ab4df8e3394531b79bef61b9c8507995fbb685b7c9be9acda6546ad9f44e881))
(br 56
(br 166
(pk 9 29 0x1b58b4b87dcf2893adc0a26d79afa50b42c37c19063e39aadf6a502b5f3a05ad9b4a9fc4d20584e740d99e2d961b60ca6646f14fb44cb66b02be26d0209f880bc11352bbe97530cf0796f6101e51c132cf8a615e6f93fa02ade320b2d9833b27b494aca39fbe67bac01ba2711357632def14b4fa66fb52b6103c07ebceb36f154dd8c37f38c803ef8c93c170da94bded2fb42b5ec13ec7a0fef78e726a2ca998a1e31bcfe02694850780f837143c699813ce4f14e14fd690d93ba6d77699e04dbc65f6e999e0df50a29d1e82a37aaa9f16d4ec60b0ce090d9b2050c82f5eabe68dee31283e411a7dab1b6d5d14cb5f40a37ca253079fb3961694c0f5db8e016d1ad47724bf13be65af1c5076d7686094cdcea3c18f307cf8710bce4de5ddf418e6d1d2ec93a4ebb025441e32fd0ee4c290b5b0cf1b3f1017df9f02c5267a3bf438d9b3ce45aab36bc53a07b1a95b632052f)
(pk 9 34 0x183a94cad76333a2d06ed78b6c731387ce20ab0470e097808b7474f904025679936a244a1cd382a63029f112b2959e7e29db436f5ad1357700c3b145944e6d3664f4dc3413662790d6f51dda0aaecedf34dce5f64ff598c4e2b4580b054a9f4e86f7980a9d15dee9c4d4dc155dcfe4eedc3960a7c05e6debb8c44dd78d7f7ce2c101b06d7b280bf6606ba726c1bbb89a9b82a17db81b0dc296ea9c4d0369ba366f1b7c313fb8a96dcd6bccaa5d24f89b9ca6e7a75060e06d55391cdd2aa9cb439b15a885ba6ed3136b4346c069bb9ae117453c6fb0499da41ca41e8630353933c8835bb2fd02eec0f4f20a9b582653f89d3a9f01ad78d9bc44def83c41e1b5df669d56096d995c257a7c06fac66dbb854ee2c170aef065e6d5ca94c8e4730a26a660a9c537188ac31b7963be7385a0f0e73ebc8de92ae6616fd2ef5746dfb3709e1f181391d39e50ae98ecdaf6907aacca26def0581507c6fb367d2709bbec73a0746df5cf1f02df5afa51c4bc4f1dc09533be4f60b9690d9b9cf29d808ee4f19e2773fe98267651d6fa4c536f7a746f723b3ed0ce0ea6c63b9e46cce38f937132fa202aa60ffd36bc5b6abfb97))
(br 70
(br 145
(pk 8 26 0x136f12f27df358a7b4d3436a1105c8653dd43f2aad1cf950c4eac2563982a13fd1f58d3a85973931c5e271f25c53df6701b444ec6d267193128937f62ce6b1a75a4821f788c9645a050e0381e4d3329022907e747662e83d19179ac1fc6d9ea50341e07e75613b41409faf1ea1781e0ea272aeb43693295ed74db1b6a0f4d64df899c039f701d9acce3ea5331760cc609697cb0d76c11fc578145d9715a662d96134ba2183b1b484cee58403b397cd0936ca09407f57d39b2d336875612d4871cc1fe582be4569719575b50693a5e17606ed9e7cf68641dd7c4269d055e6a106ba83cf1290251c625207b580aa94b0133c192c9a61fde7)
(pk 9 30 0x141e55e5b0796a0dc4e070f25a05b3d8ddabb2089c3e0196d4336f96bd101d2f458dac69b9c4d06e050f9c713ed9f2326b831a64dadbe5b6d71fd56c1631900f579adeb0fc62ed02a6d568370241b958564e0183da94674768155cf9f2d7bb5af4a1a72d0fc0ac131bca7df24bebd3b2c00ee89680760f0fa6cab6b0c75e67133c80659555b138f38c5b9d0ca6caf7cb5f06a53b80a2d0ee2b6d81e71639b36b06a52abaf1fce9cd6e3aac64bbcb978a43c968fe9f6bc052c3ed30fcd6e7aac64024c09c6138300a660e268d3f342d3baecaaf3c6451c083c659f6bcfb4a050b40f9607208ecc7315be8df71f4f81e26b6daf02a5a960dce7835781ea7c9c5e9d289940413556889a054ed4e51fa79997434cc5e0f89d8d5696776bcfb4a32c1a8eb7d4d304a2d7665208770a98ec11881e5576a16e331c192e0f77178fe01938168807f24ba8f4a1f6d84f5e39a3ba8e26bb6d438c43ed78fe652c81e2f639b39e5aacaa942653f8c91555cfb9009dfe7a2d474196c3efa03fe4265e7201d78e781698cbd41c6b9d0981eed0fc9c096367da53044e59af9ff1))
(br 125
(pk 8 25 0x591ac0765320e19db454ce403f7886e1f906af3687c396b41a88e6bb87c4d4546d41cd92e1cc35bda94707df0f6a3b96c827269a5a3971c9b29930085aeb34e5b391be268bcd60520a0c268dffb10dc644fa80506021899381eb6a0297d29e66b130b40ebcf97d83b4a15d44d6bcb6107a94cd3b5f060b6d7f776e987dca603ed73c34f064ca2395302f3ce803a3b5e6d0741b494262e773e582f9742b48cbe47b83816bd3a072dbaa749bc8161f4e89cf70194a5b8b5de02fb46353a84da455776d42cb437026bdc8f8e26f52dd100cda0c0ff55080cb0fc5b3dd5d799f)
(pk 9 26 0x73cbfb3aed06a989c3f7db67a0ce394bae4b31276edcf3c8f2f91799dce17f69c87ba98baed7546c776b9a65a3dcda9eeb6d7f587e71c675783fd9f44e7418a744c71892d2ee49de79e45a9b858a518aee7931c5afa2f9dd7835f7b673b4aeaa39d564a328b41beb6b3e29cd9cf025146c5e52974b222a1f964bd7289387dcda9d4bf528ecf3edf67c02d106dd91a2f313aebc0402fbcf1a6b9e9f9b26de7b22d862e77517f67942d8483df9a4b9ba8ce83d76a992f9ca5579cdbb274df07de536e5016cf38e4c4dcfa5a0b6bbb5760f53e04d9e02d820d9432ef8e5a2ee847ca10506a6e7381027ed139a50a5c8aa779d3f2cbb35b5cb6264545b9bf28770efcd01d27393fca64e7d78161f7c7069a70ee3dbf47a808cb5f0618b5da4e6ad8ee18b58d626a6def51c2d13a136cd8621e66f76e5190126cb4dbcf1ae755346c65afa9dc2519751ce79892fa56ee59987)))))
(br 182
(br 63
(pk 8 26 0xee7893d1b9707831710e0f3695ea574e4b573c3d0b53c76c0f8c8dfd01ef1c32362f9424e8587f0ef5d46e5c2dc30168f1c0d7b7ce755f89e3f42dc64b8b52df6d4c65135d93d665bb7bc27972df0c2fb6d8df6ee0427574ac6f8bc133ddf54c566d25d3c2ba138957b667049c229848a6f72f0be7d0155b9e630799dae6d5780f4eb6c0a8dddb5ff22740e0af10201c11c5af78839384fb6070a943f58ec71d0cca37c5fd43e04fc5cbd43b89de22d021384877f92bbb613e7b18a9d8dca7746d8ece229d1cf732b430bebbba97c180b53215763b83a6f06c14b87c622f7277dd41697ce5af9f)
(pk 9 33 0x139c72be5dd58c1e0939c6f89c39e34a01f91590603f409c1f8978caea60bab9aed00b29321ba3b192fa4f746cc739c38c41232a0cf127f4ce131dc5d33b6d7697077531c5a7cb0556c3528eedb33babef3bb4bc837384a4bc585eef958ea057677e5c1475263ea63e483c6a68b188135332e32f7200a07c79e9f04f13b699dd5daa6079e44c160751e74de6b73839cee229959dc03cb66dae3b488af68d76d7389bdbe4b8b501efe75313b6a080783b16504f6fa99c707a4e95b4e18a6c71b55e29a944ebbfd3c807cf12d79409f2a5159c4f20e412749cdf1ce7713a950763990456677d8df311e47e0067483b1079054a6b339e5cf728df7d8e602978c6ec9d7d36849cd338f8075e01409645e2717c29cb8a64ea5048ac731be2f7d8b20dc982752720a2daf378c46f726bc24f257cfa9))
(br 189
(br 70
(pk 8 24 0x1373c5ed2050e13fad79f789edbc58e6d3a2703d3e726993e03a504da245469cb4b28d9a62b4e89d8c0f789ca953fb51f41ccb3e2b4b9c8ee055889bc4822f63ea01f3a724de35113a7e0c079b2913aec5f3c59536bb2c27b8b4a4bd860f4776da2d2e05768e6fab3208cbd392f365963111341c096b09b389c1a62d6fb89c7f1bee9d336303fad082f2706313e3b1c0f4148d98ff6884cac179fdd5c89726bb75768be20d2921a745d22a39a2cce5798e3bb0d76269c9b6b2a516cb53)
(pk 8 30 0x13e3b871433e651be1a1bcfc5944ee03edc8b8864f9cc46e8e415dcb3efd793f066b0ece77a88da673e5d01e03e5958a10e62bb836bf754e593caee0f7096d1a97ddf9f1cdaf3a9fc8263a15c8144dfafd73d2e6bc46c0d3ad26b38b965d28836d512f0773cd12c9adf5165b9b082af1dc98df751dc3d0a768dd1068d3b4c5763676621beb4728c219d4b42d4a389da10587169478d8d777a10c62638bc1ec580f44e611beab717d11dfe8160e512f168ecd662bb368a85eb2a502a5f28a08d389a599c711d8086da8a7694219150b503df60f4b2ae8e62d8339158139b9a60f46faab3aea2b38be96df286578150e591cc53b4a0ddd916cb0e2fb4ada7d608c4c71780f0ea515814e49d4c759f29a6c5f))
(pk 8 27 0x1747ab6a0d1cc2d3f9dc6250c7306ce83915258544e9baa75328d09d55ef59d56c4b532f03cbe1042d96a7060bd379d0702b68da532b5dc4beb2e39a2d6b96c9e0a886e2b5baa74dd2e6b738ecc5fd40a2f92ea1f90381d4cb66d17cd8e79dd06eea69a744ee75138e13e36da4ba51b4d66f751d9a5f2bc1e6c20e0789ce703d4a07def1d9a6fd4834f4d98e73cb3aad92ef7168c51a0bfa44f6d21447589ee2d0b561b436d5a4628dbb195ad4c07d081)))))))
(br 111
(br 125
(br 174
(pk 8 31 0x26dec2602b8e6d8222de33c1156346daa431ef5fc8a5a459bb5e6cbfccd82595f98c779637bd1ed84c7c97d43adc473a63f9119915e0b416d75fa5f0e03d9b4b537a76581decdbe7835af1908e6f1aec2bd498f5db5165fc8eac08dac7fe26caaf97fb6abf459b4bc06ea7b8df739c5eb6dafe3de71d624dc57f80a78f66cdae8f12ce29b8344d3defd1555055368fbbc9b3fbec46db486fb11afe0dbf1fd1ed61df0e9ee714dfcbbe664f1c0d82ea8f47a6f1a74dcb7211c53dda638a291e309f87cd13714889b0ebf3788ddd108f6d363ff197afc1eb9cb2c17c88a09822f14cb25d5baa2c04ffdb25df8bbd745ec123dcd1a5)
(pk 9 28 0x7ac1ae101aa74befdc2901f5a7f91ca3f57eed0c44d0e2a3c33efe7125f334bc23f430ba9e14eb433faaad6ba49c4157c9c8aceb0717aeeb6455de3d0c2f70c8ae996bdf2720e5dc5e1bd6a8e227b91ebacaa810cbbf3d15a1955a9d6eeb3302c33e14aa754ccfe35f7705bd629dfbaecd471555547a97cb78ec0c8fa6c45afbb9a1c360f9fd472dc35d5bc5ddc229b477255fc3a3d378cf114b0362aba9d69ff48514da7c06250c9542dd928c7e2a06799575f616460d865d70dc5f997080c53c2867c90c82eaad79b086bf747a290ce934cb672969b5165abaa4a66aa85c396780d8f70d6f5fcbee8cb21f05a3d1309813ac2e413ee8afe3a87035dc130ee50a756f30c059a010501db55d24cf815161f34cb6bb90545d50a8f4de1a2fefb52b1990fa3d209c85d458e0685db68f015fcdf361b4c8348fe432f9378b6f90d5dcf96d7bb5f538728daf7c81b36e14b51cbc8f195f918a3dfcf7020b7daadc23dc34db5f85d86abea1bf9a529e38eefb27e3dce999ee063ddd63d0675d3c3219387ab8ebb806dd36ab2bdafd21df61149afd5b4ffdf))
(br 155
(br 174
(pk 8 23 0x1bcdb5791801b7abc1eb19188c46d327471c2d2aff58afc32fdd651e6c5fafe37f365a6c8fa725aff5cbf4f36c8e34bfa6c5f87963fb1bfc12262e4d93c4d1ed761b1fd1fe0e9669bf17ed70e0a99c4c6fb053c447f57dde038e6673882e6cc6d6e9c9b3f9470534c5ad702eef11b18b86dcdb7c862794df8271b771438cb1872dd3b1abceb5d8d38b8bcf7468be1af2da49bc6c36469b63e96475536fef0113d860611c2e7f39d6e6555719f7ecaebab1a6db6d722017d26f6bf4597dd822e45ed40a4548fbfb1a6e9d4219a66bac85ae68158d3a594dcd30593c0c854dbd8358ba917c6fba80baef5d872d634e815169b867b4dd5f68c0bf96db9)
(br 104
(pk 6 16 0x5981f6f2338a484cbc270a13f90d03a784cfe3be4c7d057ee98df1690a9e92ff0bfd4852ec4fa85f9603f0be4c77ac4dc896d358ceac76e75721fefe759828df40abbcf844a7)
(pk 9 33 0x1cea691bfa9fd53be8380cf76981e342985c11788c3e77e2c0aa9df4639c4bcb7fdc2fbf85f25370f7be8145ea9c5c33c8d378df8ed5ea39ee99b4870febb886d38eb7a986bb31cd7c7626365fb9c5a41a63b7ba8e4fefb856c8d17b5c8861699a14d31ffd6750593e8ec0bf8706ca690a12b6d8c410b935de9baad2c82ea703978aa3781f7dd6a8ee15fa58148d753fb91d445eb0b9ee0f7605fdbc2586676db9ae7b9d628f14e8501aa85fd5eb4cdf67b99e2eb04550f75b2bd3342dd836a7d0cd0e280a029bbd60ed299a34defa2f7b2aa358aacda7cfb21933bf20e1955486bf81482bf04a5938b1d1a34b2224f28690d151e92d75debb14399f0817aa8148206ce35697e1e8098d397adaeae9c51635d55f57f599f57e72bf9c4825fdac071e890c46d55ccde0870e7cd96482721c5fefe4345ed9370a5fbedb91a7118f5537c5991b247c17209ec0e21b83d8d5f87df1ceb7d5bff88c1cd72d208100858f623bd569ee1a69871b7c9f46bfc1b5fd14679bd477a4d70111069fc4926c5ce78f8df01bfa4641aa983ae711b32fbb877f49fd33179cb4354e85f9)))
(br 165
(br 105
(pk 7 18 0x18ef663a86168d18e9bebcded0cc6b1970f98e6ca4c65a23924bcbe8f4f693bef7764975ce8e57504475d9ae12524bb1df8a5b439afd763ee97e34523e3df4347d284766f691787cd381490e6c9a5f3da371ba9cde7a3d243956ff3dc4dcf686468f61a4fd)
(br 189
(pk 6 19 0x5cf199d626d116198ce6594431361dfe2e8b9e3db36d647f01f64b1fa5208b6afe94d6078f16e48568d1fe7cc6db7d4eb0c5a52928feabb)
(br 100
(pk 7 24 0x9d6f1849eb9a14a72d918d93292ffb92ee45e9b97f33d249e089feb6bbf5b0e16758d86a573dfe39a2d3714e8520a481aa92e4f3ddb65635dee8549012dccc970d7550f86e1afeb852dadc1c56c76297b9546f00cbc69ae5ce5cfe7d61818f8e3fa331c2cd74be902d2e490e39b488bef5)
(pk 9 33 0x2cdcce521a3cde2f22a2d4ef3c16c5e8863fadd2ee17f9c29dea6d159b677b99b6071842abc0ae6728fe75d857906fe3df3636e0803b98c7c21dd4b9aecb9abc57cd9eed2de6959e31edfac0b34e34dd77ba68dfcf026301b5e0942dfcc6da162178d6c6fff461a60599a8d5b1dcdabfe373d823de63592e7ce8f23930ca1e487baff7309f2e3f8382c475de03262f7f8b5ce99ba6b0e8eaf39d051e18dce8d5e5b28f025b0b64f41ba361a3fa89746ca71cf96198ee46965926b1739797c4f752db688d6809385d70241ccf7b7554b20b4be713fe25609833728f8c0a2f0bd4331d3b732e69bebc1f8ee63b05d398eba0f506e7ba3c5a9d2c91c2edfaad26949b3be3a939d197fcb3cd3518bc5a51c1f9e8f4be2201607bcf73efb5e225780afc23b5ed75909b6a769451d1c935bb2a40ee1756dfe67b9b5e416da6d764ca4e45a5cdebe7479470218c56bb7acf72d932c83d31c73b9afe95262c50c1f936bdb60e2d47bb20f57f9f1a74ffd))))
(br 151
(pk 8 28 0x2b230180adc163e3faf63b03c772eb41f3fa2aee97cb98588247b3c0e733a1bf4c9b05236437d118103b6a3c7520ba78c0a83b486b77d5dce404c9d51560931af0e1f2430500efa68b7d0122a8f5f8a757524df03faf23486e9be915686da8081d7392bf479740fe3368badaafc97e4aac06b77d0159039692556adc160916aadc2ef9bdae8fbb038cbece536d79157de9baddf45a0e6f7ae3f82da1bab85df47a9)
(br 156
(pk 6 24 0x18fa7453796cff3b9ce3f8111df6d7be9ca3154ffa526d06e46ff395cf6da402d33fe5f26bf1198effc5c17eb4460d699217e860b)
(br 170
(pk 8 27 0x2c91addc21f5ccbef1a85049df051fce20fb357e5dd291e8265153c97da5f3285b93f5b41dfbf160ba726faaaefaf3e83485db07d7017e7c93da4332b9d7e8a5931db6710490556d707320eedbe7b5f2e3296718fb36b173afc3eb2add2b5c5b33d3351dc2efa3d56440e2f1ffc47b618f55456dae69715456b5a4bc2bfdc28d35e8d6e12f83abefebbac5d37085cdf76dbfc3f230311614f76dc63d88e2f3e6c2cffe94a5328b260291f5)
(br 143
(pk 0 0 0x0)
(br 175
(pk 9 28 0x9984ce2bdb5d730fc7b9b3396da18ecba70bcd966ba6fe78177fcd965cd1fd7319757d724d93eece7974337f1edb58caa81caa90dd8cc751c5cb663e105f0463aee1a5df4302f77d781a56391937b28cbd477d8db6fb03690afa809fe48aa96c4b5d7c619ff29028d742ba74735dd65d8194aef0b92f3745adc0e659e1ed5517ff36115c621bc50cfd98cc66fac9af4bed8de5617f9b7f87ea3c734cd3e30df416d94aec0a04575cd5cdb3dfe2b34edbc69d22bd416bf4029cd1405fe5915ff5d4b7cf267de161f7cefadb1a8e4f4cd0aab75a46df81f4953bfcc8ffbb813fd947fb3e865542c0fc9a4a2cfe1f72e86b9b01d75cc4d85f1b6c9645ae7beafd275e319be6d737d036056d45aab2cafd872e61f51a64ddbeec4d7082a411552f6a39ee837636cf9730fa635d07fcff2971020918f7339e7)
(pk 9 27 0x19b2409994125da731c268bd316a4813901b27eaac26120bee25fc7b32da694569cdad0c0a92bbe34eb6ca660d0593a7bc5a3df3e6c06b798f822c95e04caee69c5637c0aaeadcc73672fae9a1fba66bc24bfb6837be24e95741eb047720aac12ef9c52e8a9b8d24882bf77d9afbd4133ff9df40abf06aad690237c129b00d5fcb2821376f81114deb897331a0dffa016d9249ae8f727b884df7a925c84d36922e9bdf6138a098b5226f5e720519491be2eba8f977575af18eb3609c43e2b19dc98e2c8dc334e0f51412ab208ee1c65c7b8ee6f1af1d4e69cc3727d3ecb96925ec7be78dac72f98e3cc627166c5de97e49ec1ea5c77132ca28e641029c9930c52d78c965cf5fbdccdd0c6d3916aac3dcdffafc2c93d45c8a1fac51f7639b8d3a0506964d334e2eafd1e71169cf9263668cbab9c66b91ae5bf42717b639e77c9cdafca524efadba99d7773)))))))))
(br 121
(br 151
(pk 8 30 0x35e32875f9b507d3adce7ecf737a58072cf920b0fd0a47b7bdafc05c32f98fef2492fcb36a8ba72e8a21c129ee1fa392dd651b125f592ecf7ca01f4c9397a82ce55903d18d83e8da909d8d046734c6cdf7f04e2b677503c90281dcafcb2648f1cfde18193cdbd2f5ed70fc1a8d0e2e6329bebda43e3fa151a0d054168bdb5dc56b735ee40e3f734dda40a2687e5982a37dae0d1dd82fb0ee471fc17d49632732fe040552e52e63252b245407ea6dcb5dc0a378f9b48f22e5cdcaa8c8aefe7357fc635e64080465649c0e72eb44bfc6c99d52d1b19ab)
(br 189
(pk 0 0 0x0)
(br 155
(pk 9 28 0x20fa9c98eb71796cc58e65c738246b89739d2cafe22c6ec916e380fa57fae9da8f5fcecc73f25fcba695ff0c8f695bbab5ca6f94b91bbfd885db58fcb64457f31d8d5d69cbfaba0a31e9172aae6a6e1864dd4c227fa3bd72e51fe4b6fbbf897537cb0c1dc92e1a14c837f02bfcbceb4685e51e77a8a6d23fe338457cb834b64d38144f4582aa62714c5ee5376b82f2906f9a299476fed2ffa497f934c5b32c4d9cd8859cd2961f517022837f4b4d9a76d87eea8d8f16cdef8e8f4291a41ff4b154d351c7f69329370b06be40efafeb4ecd37db3364af9479c734e727b970bdcd589c72bc2fef85fadcc98de17873c23107a7569aba821f73b37ca5cecd1ee62ddfcbbd4723beceaf6075b911d2ef96dbfc7664ee6a38fc42937c8c4df6242baeb84bdfdc2ead727866bba8b9add38481c83018518ffc127b02a3e5c5ad71c50a9efb3dc620d5f8e64955069d626825998a49e72227b89a26b720a5e34287fe970716abac622fb74c123b3393df51acf72ebbdf1d3745a75086bf3949bfb05b0904227f049eed746baa3c620b9613179bd3a09099beaa8f1fc62490d23e35b51bc621cf70824d1bf79fe0698d8badcc3146bab0fa7e7)
(pk 9 25 0x2fe8d35e7f84f2dc6c7bc9785c607fbc8d9be27bf87e58a90e782106a6c75cc64b993193bd9aeb131c4e471e21d36895823b976ed0fcf76bd8cb271272d815d46f8e6e5db264b9fcbee7b31c4e5b107ef02a6e4be08d79d58b199a2b324d865fd65ca31468fb883d4a4735307f07ddd926411ce5c63264bb88e65931eaa4f147853793e36537f1b75c62ea5884efe6b74d76238e62708f1e4f293699038fc27cace0711e45d34ddfe05278dece851bdec5d60a667bcb9ff86235a4f4b965a494746c6d8503c6b5cb09add3335ca6ba34df2fd8e339eccb24533b1ec41a9234381c8ee9c9737d478dbf703dfcca9e25c65ed867151c889e921bcc9346b953374c27470cc2fac1571bbf93010ceb31d1e92e574dd9469df22b704a0bf106635ee0713d860533add37369ed832e46eacf74cd1eea77e35af2c5bbd82c990ea5caab44ccd0cf89c52cc4238669ee7548cf3dc5b913394b948aa3605bf821b917c8acd3ade584c3bb3f4e4eeb83795dfd06e2a91506b5dca7b94ac897531a3153e7))))
(br 122
(br 143
(br 120
(pk 7 25 0x37b8404f659e7127c6aef6954eab4b3249c4cabf7c83629d0db041609a35fb6c05feab279b58296aa98faf3e66e2a9af6336afcae8135e026d1375af67ad3cd7d1ca3fc992ade6aaa3415998328f29fcaeebb76a28651afc9ef34b6946c28b6ab9f51)
(br 145
(pk 8 23 0x3e815fec62ba0a22b90562cc7b99d97d467d42b2d66e39bf3eac8cae250e09b646bfed3ebadb9e2fa97db51ccf754ec1618f77122037472fdd434640cfe751c9ec36bb499479e382369363098284ead2c09422e72f9c635b5453b4c845e6468a36fbb5ae29ca182c2a509bcf6c37058a7ea7d0bc5864346bcb396dbe829583d95c6aaa8506bfd12a6e051ccdadb60bb51464e57e3e709955626090bbd6e4a64d35de9b82c57427fec250b6a59427f214b6d84aa06cec6f7b9fe6397ddf48cdebb14e1776bad68686cf71fd826781b3300e9f9)
(pk 9 29 0x7b237ea854711059309af6f303d50cca34ccade42b0df516e4690be2a05ddc07af66f195dc1a59271d4cfbb0cf7d9efc234ca9cc9ca6ebee3fdbf04178f154721bdef6c554ccdac7afd8e0de4d1a7c45c24f4cc17ead357af38816723e07a151f45c47fe1fccf2dfc9d5fe23053fc5c44e61936a3c19ada8dea0d51c3e2eae965f4b647cfb0417ff6db9e48ff26497b758de2085dc24f0fd3a8373df51ee7725f9f0dfd634b9d0bc4ff1f05fe87106e8e5ccefeb87e29d25ce7122bf098d6f6da32b5c550f9eeab49dd0b85f2729b96d2fbace1236ab827d3393cca0b7896da446acfdcf9c1850985d8e55947399af1fddcb0b24c08287860d84e1eb6a39fa3d869c5823949db3adb9f477236deb9825504c9e250aa0df91aee58e058287cfa8bbb9140d1)))
(br 151
(pk 8 29 0xd76bf52c8b57e92fa690d98f78afcaffb1124fac8f999f5b4292775e57b42912f7c494bebb9cbdad8f7821539926a115adc735fbeb1c9d08ae67663dcd26fdc5a932c3d88e25eaeb149f64593c9da8a70c263de3c45474296e2835e3c9cb4cd62c6e98ca8e6992d1a1423765916a6d7ec36d525bc0fbd9ca582a8958263a49ae0a05ddcfb6f44fbe11ca72c54629dfb8e69d2bc5d492d9397a65853633a937a588a3c0aac72eb8d32496167da97093cf6e533a2b4302d97a91565eb3ab493dca97e6651dddcbbb434cd53a8bcc4e345bab609bd0b1b)
(br 155
(br 166
(pk 8 28 0x8f48db9c0246e2f19f44d7dc654f44a14ea70b89e4df6eb52183d61a1b0e1a7259628f1ed09c8fb3d85b1445a5cf0b8dece0b9b20219fc3e6a122a9a26eb49e7146e340d0e832db0da180a59bcd352533174a542a38dfcece1f9ce45a4222a750a98732b6cb9f398aa2526e78722387f67d89c6c697389c12fb3cc98aaab454e153fa366788adc1a711b2a18d28787be0551a86ca7)
(pk 9 33 0x25e09d6e1034faa173d5515fb36f2857bc17a3b2aa7699ccade718f4bf237f44576921fa9caaddce7bbc06ac9467a5a86ad11de1ab31ce8a0d80858e9c344d8ed69ce9e287bfeb31fd8c7f64127a58987f48638694e1369287fc05f6bf457d32aa72cd820d2a9427b3891bd61f008a7049c57e1fa9dfe365b09e67d01493ce5d55eb46e1b04d66c17f87d76675322a9a06e92783e26ff055f6b1619df7ba84c76327ddc092cf37bbee7f08ab1a3edcfe6ab445e7bbb85472ee9e014103536d751c8253c123684a12aa5b4ccc3be3a147f2c4121bfb5f587cec119e73c2becc322ef9cece0f933b573d722cd8d70b9615417ff6e4cd0a47bee9949add6b431ddb659497fbecf6678a7217f74cc53115cf9d3baa9df1ed4c436dffe29c1b047cc8379c2bad14e7bd73ce28df5681333df68a3ff9e0819dbded17551feee46a7982aad099446b7a845d34d0adb237edcfe11ec4d6c27d085b9))
(br 85
(pk 0 0 0x0)
(br 99
(pk 5 21 0x927b5fbc43f24dab9abaed2979a35df1ed9d0a0970a85a4b68d14c71399a17)
(br 159
(pk 9 36 0x8d0e9dbcdd335f399abb918fe9ba0d8caf14df38d33a66efbaa7673d1c31ddccc289e0b0ef0ca8eef9bc17fe33b2846ce7eef38af71b2da84f723489b71e16e28e75622c960d5a46f484fe77acb6f33dd3337b4b6d3685237caab50eb88d8d9be08ed0d0a399561d4719e4f75a0b7514b290be71b24d5a22d3da07e3242c6a66d31b19ef337889ee4e11b8d42a77caa399da49e22d77ee759ec67bcd3a1b4ceed2153cc947ea99865ed3b1b7be77d0b423349e858de71648d0ac10a6ba29dc27b99b1ad2de082b3d3395b47bcd3b047727531eee7798cf47ae9b4a668de7847074696cde72d0a15cf113dda51f2cfa78adda606c5d36a36d246c7ba942d28f77c67a14d79b63645db14eaca1f11f4caa6de2973d21b947378abb6e46ffc525327324d9b5066bbb5d58252a6399a7788dfb14b143622761a6ddaff2bdfb9bc76abccedb3b66cd39daa63ee335b51ad35d151b6c46f271962910d568a5b58ba689f9718ba77d63cf3fc4eeaa9d0a454dea4faf14508fda8d7f9aea79d193)
(pk 9 30 0x8e3445ed1e97cb35bbbe3b89875fa8ee9c232c554ed422345d1b1fc17b73d99d3c1d9377e71c552e78caf396d466ac462afc86f50a35e2bf0f068507b47c920afd0aa15bf3be43e66b84c70bb4ce703c933a856e78990cfc8240a1f2cc2333066688d1bd790b7e2ab485d37fe46d6caaa5a842c77f9d1ed28aed05a5a84a1671103db987c2e66f5319eed2467204cb02bf7194129d9ed2fa36279db0aab72b0ddf3d86f42cb67028e50bf27c92dd4b3067f2592d9c0a7129a4f8d3e51bfa7cbbe0e054b7d359ec470946428ee8dc78aa9c8fe2b22ab79619fac319fa96f3b3ac469ebf46d08315f96f227682d6e2d633919e58aa59608e61467f7e72aa0d5fbab48b9ff361f39cda26d27bb85824ecd87c16ea8f8aa67f91a9ae61f45208c9cfd4693de6c3728179bd7afca467a14ce6691b8360a49d52dedda5b8b1f49632a3867eafd1aed03fa3f99b82a7108fe53bb7118288cac961d4c96f65fa5a345d0fd56d7049bd1e271b20d1bea754b8b3ce292fa3cea57c6e49259a3d93c8326ab47a298e66a175e4eaad2d076479d37b64b27)))))))
(br 120
(br 143
(br 151
(pk 5 21 0x6bb6c418adef5deda9d6a38aa06d7f60a666be4a5f7d55a882a03554ab8d)
(br 156
(pk 8 30 0xfba4161154dc5e227637f8e28df44682bc72fb9ecc1f1a40c523698a62313748b84b563d2265913c9c6999e032fbba7559b5823f91cdc3efa0d33a0a6eab6dbc4eb43633c5388e46437a41fc6798b882466d55b6de23fcec0753a5f9736e6614d77d33428828d86ab0180da787326b065efe20b5efa8946df55a65694be26be381b2cc1ade04e05fe0516aad1353709c5c160d09a3e5997231be3f8bcac428588229a9c1abb55f7c2e6f0fd14215b5561fd75f686c3ec12c8732697dc719b8352f89e5c059df53ff13a287e97cd992e8c0b2b4778a67f08fff5e3fd3d15e2020a6314d97fa633689d7fd0cc8856d4bf24ab0c979b4d3298088febe385e556866505b1c3fcb)
(br 162
(pk 7 26 0x2d6a3cd3773f89a9b8b66df07f47e9c37492ee05f4440d93df1cdaff5598c8257547267b2fda651dc52ae6ed0c44ff6d3217e0b324d286652ccaa1feaa5dcbc6987d1e02057fafd218893c27bbaba9b9b5538be5c4cdb48f045f99236861defe19ab3da8e0b4ede66d0ff553296d8e4dc16315d87e2f31cb68f96630baacb647cb6f)
(pk 9 37 0x5e9f7f033da5f4dd3b3688e99949bcce368fb85ca558b9e70a291047ffd765dc7839935e2e52668c82299d03655b293723b07a07a5ae163530fe5e5b6a8b21414b318c53e75fd76ab490fd37232861df2b0320b850db9586e268f11d5bfc6fbc40d96fe8c6589db50a8061a30c71e7529231768a62ebb118fdb570b196df619e496cbd1e8a27119305eae34638bd2189f6c2fbb8aefd3340abb33b5c4e8f4536d8ed0cc8c353632c995b52db6d7ed7455ddf7a4d223852da3d7673e1856b250c71221fad68c5563f858ae8e7a3afe9d54e575a76347a981eed13aacaea59325b784fe8858adb2e1c65de6efc68dae5923114986313389d2eed5daad1e3df1a4ba4aa74f6925d7f5db4949304d8f1de31f189e9758b6a39bc45605636977c2c39ff8da6381704317fa084c5314f1cb8c68e559ce626d13633f992860402d3a1f717d7d89cffbb87ec306dfaaa468f34d8c73df978e2829b88b5d63022326236db1cdb92230aa5d1))))
(br 151
(pk 8 27 0x5997aa6c042340875175fa13d702d9c068aba57ef1028398ab4377d551a7d46febc7553f65109fd37f34d7ba9bceaa545362b77c041eab01665ea6fc100b26a6598d440e0f72994150cb8c06e3269ba89141ed0c34e4cda2d03ca7be54ff7a87fbb80f6f2584d6c620ab0cc70716b437d5def15ddcb561bc38ffeb77c98155d6d89a63a6e969b5fbe965a1aee2d6372aef798c4ac270087169a794ef810cde26c6a33a8fe97d566f35f7703e667551de20372aee19c35d55396439773ad1d943f958a4f3e9e348ada03bad4e6559e69079d3b7870ba61c15154d34b018d72b4a672f9d5d724d2690f7f1040a26656377dfb96645cdd1282a6f497d85)
(br 155
(pk 9 28 0x23c4ddf20b1783d1efabb813f7847a9a596288df5160267524d9748b6247f342d25e3cb6292f3aca6b9ab114d65d69c5df8d3491a1c12e6a4babe469f323e34698dc333a8f14078fddf01feb0a636c4c77f170f38437ac2fa4a40371f701be4ce031445f65d6b51e4134a3d8eeeeb53377c8b1a9e1148c3994156f694dc7f77d3342914bc058e00e5de66505cb08eb1451192c3e2f415217dfc47f2275064301d1ecf769f4092f6c6987668d2ffe148bdfe8d145cdb05c57a9209dd16070503c781d188d29aa3b858ed770f143e8bcb8c7fc072f7d5b25e1485651fcdb46cb9b2663119e63ba2d62fbdd62bebfcce17d22209fa65d8699dfcaf3ec78bc07d2c73a9e72ec37d2cbfcaf17c691a8aff48637c0f178885c24757fe3651d57e5ff094c7f3896795d14f865e35470ba915efa9d27f63b4821fb29153c237d11dfc0a3aa9a0a79df3f99412a42f6392f3310b8cdb22de31c9e2399462eb2aa630d924b934716d99d251e31961161504f94ba36dbb49882295fb8ba77d49231c49adb8de7)
(br 99
(pk 6 18 0x22e48196d63928c6d26193f8cfc8cbfef10299d56aa87c154583a982c238305f53fe5dc22769)
(br 157
(pk 6 19 0x1fe03c085ceb79a15a4a497231af7d7fe975dfdec0f3688fc4a4823b871bfffb065c471ab2a3a0c62bbd8ec8297cc7f50a6560c50245468b933e968b2461a1f49)
(br 159
(br 107
(pk 9 28 0x77cefa3dfe770760966638cf0fda192fe696588af118cb698fbde7b20a4311fd6d8af4eeac47e22966932fca6410fe660e2a72e4c8203b40dcd669b5e7b33a14c8f7b6d5627a17c58220a30af2604315f8efe4b6f25afcda321fb6c23d58362fca6a58281b83bcceb14be8514cb98abad68699ba1b808619e0dbcc8e3468664e2c10e6130e23b5ee9d5d637de059711547149bbaa288ed7aee8b74e078e37efaff0a6ff5264ff462bf1b6d57d93be75ad0d2eecb1a58a720bbefddda298f20e2c28a5db3b3bfaf166060e11cefa925e2d1c46c721d8cf8f4fdcc42351cedf4be0aba6cb8a6470741b5fe61377c3101b0547327f0b1b483790c6d8b24468cd6b80ddf52bfa8e3e8fba5a9f7fd2c7758abc2eed97e3f0ca9a78970eeca768551d3adb5fd9c97fdcef8f71a6201e9d52468d1b7eafe66b6c9857b97d6034ecce46a9d58473cfebe4b0a0daf195dc620b1854714ca51ae998ef979c2c509e858d4cdf2d7c93ea0cc719e1faac2d46c519c8ed7bbea3b5d0a45c64298b7ac8270afa0ed7aaca6a29eb35b5d561fbad1d2c6def8c21e7da3bbfd777519416f4783f3165)
(pk 9 38 0x63588ac6102aeccfa1bb5372c28f3a7d92094a2ca188e0c3643b5e7dea3ecbc7a70e3b234fe4bbabc482531591b1d8141daf0b215ec4ba7dfcd0cc419f0a716b838b254fa384f2feb2597d3ca46863e1e58576b48c2a9cd39c582bf80cb6fdd4797cb5a52caf34e89d0bfac93cbc535c1e577b223fabb41ebc55d31cb237c0fdb2fe8b865fde32c33f4eb40fe506fcebc4ce8b0fc520f4bb13c55e35c39a9328f4b6946ff81f865b5171447605589e37f07a22996399cf1db7681eff4b1bf8c00edb48bfb886e6f7abf1a2cfdd15151b48b10c0a674edd9236c794e56ddd84e57977d9bfb0c34cc8eef1729b51bfe56a15f2e69328d68fdd907f86bb02b6c1e03ce503d654a32631c4e1dc6f7e183c9eff4677d6cce2d3d6c327f284ed6866667293cb65385dc9fae29c28b1e04e653c4bd1c996efe22938dab09d62de29214dac65951c6793da58ec7fe57cb5ef337bac9))
(pk 9 39 0x4b1a7048141c154dd5689f18343f2ff551649aa72cc328d7e8abb85743a753703a2ae6b04153881434563fa145510693f4222392ed33e314a79cdbb924fe41327cc7846ac0e7f2464f11ddcca75e641157fc90dfe9d15506e69bc40a2d60b1a5f388ff2e4b89d9732a318a3df2932c6b190b1fe649986ab7fb379c3ec1be514c7478ee415f8346ddaa66068755f387c0a3fa5a5ccd154ce5e09803f0caea7c1b434bbe8399427da32c54ccde8ccd49e77089fa8734e24de66b048928e5a3d57ce7d63b19cecd33b04a62aa5e2c1948249eca3753c4988a4324b1c5e1fdd659ca96164966f397705b39f48a99c3e8a057f9640f45b189c4dd65f6c7fb6c3b6d1c94f3dbb45eeb462ab13e70cf86c2e73b7a14fb15a185fe6bc70f921958fe18cbe6694c2b13428bde72c53e50a7ce938cfb2e5b70a3cceea278d1b44c8222c6eb4b6674532925bc7df7bb81be6e10584e589d2faf69)))))))
(br 113
(br 155
(pk 9 26 0x12e57835d4823e8329015b92e928eec6f722e84d3798e73470fc6fd708a5cefc92963b2a8eb734b174821e92ff22d95e3ee22968f49c323cb6d79b148b7735b20cf17c681d3ce4ca0b51d2cc4ef8c4f7478b8410cfc151c3807f2329547ca8e822abd61f5de3d0353c2f0514e0b2fd36225740faaba70fa3c5f2e57573fa61bb45e90d7e1f339b747833aa5d375dc1663a3d863799ef58b89e830282deb7ca6e2f318a0b93cca0bcb4918aee228d3de92eec76f583d11dbe4de4620d5490c5d471cd4669fd3a9b7778a75eb45874809d441752f0b94783013f9550b28e1beaabbd1f730b95d8a555188fecb9a41746c7ba6bf70fd860ba3089793bd4170f42f8b3726013e5199dae8d08e6fa3c6247f4c4c07e186b4623ea27fe1cdfcb80f18e8f6c8a46016fed4b03b5c0f10c261e8670f65c471c98863f246fac0f7a847fb73e7)
(br 159
(pk 8 32 0x9f2eb713cc70e11ead3144cda4df15e77ebb18ef3c339c8e1ceded2ef872608b1e48f71a47b884db49d8df86fdda4e7d779862b6999ce57a789eda5214a788e7bb489e620f5b666b9536f661b9fb4ecdd95e6510d5547a0d751b2ad4970331cf76938e5b708ba6f11c4fd751c9b93133c7697b15d9d5b431658a18aad14dba186398ba6a3aaa0336a35a5d5a1bcd77251819bae4ce3bc51a745ad0d332dbb25292c313aed15568f6701ef7de26f5f9af36a3aad3316a3da44662bb39f6d2f889e246a395f2659e60f699b6d5aa8ed731c355ba6a5bcc472ed2ed4f3be574c73b2af320b79a5dda78dd888dfae9b692603325ee61a789b5f9c23f4c4e5b5d98e0f4e2da133ee0f)
(pk 8 32 0x2f35c065ce351bb51eabe7054460a3f88eaa0283c3e019cff5736bc51d3c1f507b328f5ed2971251a5ce7e42e2315e2e73364d9185dfe1f05a5dd4e40f1fde66d3dbe5259a02e390eff576ac17d21f1911c936bafd03d06770648d2ffaf17fafdf20b799c7368fe525760d55694b9c43eea2308db5ec5373922afec503e74b9b39040320fc51e8d7c83d4b95e3b81417bbe47d3afb30bc3bf7697366fe95db7609c446649b9d34cd7ff9df90cfae5f2ea3f81e0bab20937b61f5cc9806692751ae66d686f332fd03d067b00d4817828f2da48c444e24bb0d56eace1f9625b6dd59a4ebb)))
(pk 8 30 0x11ad1489d476c6c338991fbbea52e8500c2daf19e239248adc8525c0d3bbf847944fc601f4cf9fb1af7c9910a065c989e7ffcf341300cbbb2b7464b85ba62223b1f52ff5689ef5b882408e0b2c9922f720c461e84538bce38cd8830320fab6a02973e2ca5cea4d6eff6bcdaddcbc2e429af13dafbffd8245a1fba9f2a5fb92e41154d37ee97c9e0378ba74cc33fac51c3f6733e5fe2e4285e588d65422147e04333f4a23d0319e6be157e96130189f7f508117f3f8601bacbfb88bc2efbd7)))))))
(br 121
(br 155
(br 104
(br 166
(br 145
(pk 5 15 0x6f2287458b76b88075c8bd510498bce4278c26138a2e0bfda7e4ef392e8bff)
(pk 9 35 0x5fa431ab18bdfe49962dc59129165e0b50692178d0e06934490defa58ded3058931b1be116e240e06e345a59cd4e57c8978553ad69ed1b1a949c3068949850821f4a5ce131bc8b9aed538e6b35f9a672268df0b65ebe1cc59fc390e351fc828b9d089dcfbd5fae8e55d1fe0c0eb9cf80f7354e9d1dc6aa3b9d629fbfd2e17267389cb39dda05737fb6db6fa0ec6f8dbe455431dc0da25192be3aef6d5538fe631dd1b44a1a8305f73b73931b4c8b851db8d14b126791a6e56eff1dc5eae8ff0d8d39603d7c091b1a9a43cb915aa354ba151ba1858b5a7a7ee9b543a23cfeb21b8af89b4e2be5a0c6a790d62dc4075fa0a342e8f493b5fe2ddcf19b710cafae6bf9f06b5f0bcb1eb34c3f084c5eda85cf6b70d615c96e4d035067f0b40e8da0bfd7e6bc95998c9724088868f61da35128887a636d850a46ad899167f712350a35972a916e7012bd2c02b6b10b417978c5e1be3fb18bc2efb9245b185c6bda26812e40769edc718309ca65c8438f5f47bfc4eb9a48967f14d8b13bfc1c22cb5fe83e113a2a133b9c52e4f4ab1a059a91636275c43a15e0648bd6e353921c1))
(br 174
(pk 9 37 0xed37cb794f43f25f3bec127b8eebb278fe8ad74787f25f1fd1f7f0f47b1a67f2603d278365f747edbe09facaa37888aa7b4be3c8985d768a4ff5bef611bd2f8a95f572c5d600c5137dc6cf5ae6afbedae46c98bef8d1ee2b0a57c0457bc806297dc5522c6c4c3b8bbedff1a3da347fbbc2c66dbd76028093169edaee742bfdf6a6112f64f77c169ea8e75fad0ae44da99cf5d135cce42daf9a45c5513fd67b0fe6fb5a57e157bc114fd732b85cd6efadfd60b1341a713dd4714ca380ba74fcb3c2e449ee5f468478ddfc1ade46f8a8f655236bde738ec96299be34727f42896df5aa362f7954af826309dffe4ff02e06c56bb78df6abecd6db0fe09f7dc5eb42beefea607715f8e02a6d1e29c688b1b4e961dd5d779eb2a8bb9fdec16a9bedaa8d9ec2eafaf78bfe31fcaff25e29825b6bb7fa3df69fa254731abafbd21fa14c234a985ede0b4b04b5c4e8547a7404b222fb2109df3f7cdfc2e2f35)
(br 102
(pk 9 33 0x3fc095e5faef0a1ba9412bd06e7585dd31dcbb4f47976d6c10effe7fcef41b197fda5fdb926e61c5b4555a8d8844c0b3623c3b6e592c6bb7361bbbbe4b5bcf45a5bf0b8a92d6c2ebbc554db6ac6d39fe8a590ba988a8d8ee26175b9ac39478eb32bfb57fab85b59b1ac5ce85451b7d86e2631caf1ea3c44638778c74be554b3ac2ddb03ff817e113e3db7826d60c5b453113d4dc8d854d1e174920ba737a5a367f11356afc97d8e895bde3154e4bf3756a4912df93daea2438bf0edbd8486edc8a1720afd4d25f31c831e20ec3facb99dcdb5fddc091e6adda9b6732fe859de8431be075fce38c1c56d730eae4218dfff0383b9349635b10cb26c896fc737f9fea6dde21b44a298835d3bed772b8888e3b82ef27f3ec4d5d0efb506a28fe5383038261c34e4ae2bcb768aabbc7f0bd7cfb0714d5dedef60a8640dd8e37cbe449bebe42943c60d14d15b62a9ca5ae6290ef0aec127f8b2f)
(pk 9 37 0xc77e095cc6f0df14a4d3b04b2fb012e373973b77aebe2389d3a1c3bc295ff9229ede49d054598d820557c082e178e8b53609212fd5f4ea2c6f9c477179a7925ba4dde1a03654ebbb4bbe3bdf94d1e8b4f00a852f6d89c97d1b34c2f8c2ff945ad6aef04a0b5dc99257f9f09229af87bf5fd168f5716e97ca6bf9a6bbb789cae8b3f80b10a4a142e557389b05f26f17cb7f9c98c13dfe5b6a17c1b5c97fe39c129173736b4db0d1ca5bfc14894639793dc4ff17450bd075f3d6afb672d774e698df22a536d47305ac45a7938904894f9965774f8cb24b2729225af85f3638ad6828e7fd156c3f66b6e4f744306b04ae058ee0f510c2eff4fcf747b5e5a8e1c4db8a59083b372c68a62630895c4bcd38293cdb7f5c7341b0405effdf61bb040e6221963fc98481a2df7d831e8b76b438935700eb72ebe63270c55f738ec8f3910874896167c68631258ae5e731e5957c0bdf0ba28e79d7f03e0cf1c856317abac10695c1d3c7b721537771c862b773b5ce2170ebfc172ca62aaee0534c1a5774e1292c4f5fc53bb5f6212b94d1eb7068c4a5143a0d77d214ea78b35))))
(br 111
(br 122
(pk 6 20 0x25f0e396b4288de1bbb5c16354fc53fe27ed91cc581cdb4583cab4afdfe350360bea455e382d7eff02aee351d1a739452e96c928af713f1db709a7eff2d81b3dc0805a6f9)
(br 102
(pk 9 29 0x6828bf5292c14433bffe3d9df70aed78e9de5eff6f0bc5c5deb77f13d7b050e079b8a56c4d3a4f5a1a76f1c2fefafe1cbfedb851e173586cfbf90eef1be0a977ff8fe4701d6c154dd8cd671608aa0d2085c3a9de023f8162c17708f6bbd218fe5e5de0db0415135a6597e36ce20a22c607bf4583a7b5fdc32c2f06e598b3fe3fab9827115eb36e57ca45aff0ba2c3bd423a6c525ab7758a258af0ef66b1125ed8f6e3b0d823dff95c042d014bf148b7f2563c69b3d167be4a884de0f5c65c2bad89aed2c3aafaf1d0ec7bc69b7f174d61be963de6b70bfdbcff7517584bf9c327ec97d1659b05250d8148b6d91d768a8f2ed3d2efbe57dac7b928f0985f844fc10e3f87f9705faadcfffb722088e22a97f6cd652929b143bbadc77c3537b505f182ee4966b209ed36bb45295b835774e8b2e5b5225ba5ce9c1408398365f4ea7db6029705dc8a5add385a960292eb32d505a497c15b64729b436929705cc7960d92fa85d450bafe33dc27b5e3a7edc3beda7)
(pk 9 28 0x5dc27d640a1a1f4a662f7503ab54432bcb8a615a1b1d90a3a9f8887fd747f1aa78a4bc22c712e4be9dd012db0df26b963d92e5d5c966f12c8f64ba6925dfe4bdfa4875f29e69b9a77dbc5cef844d569f77182cbd919f87f1acfdfcbba5c9a1783c782f3f9ec3d9aafd77756dbfca65caed705aed3e713a8b8f63a21b71869e211b645fe5710baa3edc6a0be70f7febbfb7081d8515d2f1a8be6cdf8d3a5727e2e9ffad2f92f471bcbcb109960d756ee6ac28b2c76ff7b25ad806e5e3c7af6c081d049f904d50e9b82a53405472795d8e1a8de41013fdb92fe4351dbf81d42a24ae02f95dd2f7f436fb17f3560b867ebb0521434ecbbe7b049bc355b7dabed74787442e15de975261ec9e7ca947a13dbd6c359f25a7e15336314845eedefe3782f2f0ec951d01d9d626b844c160d697b8d592af9a69041e9ad2ec773d14725f5b4fdfddf28e7f2cf34d618855bd501b6b4f42cf7d0aff4f44a3d76d725c5c970b6080ec7b92b7217a97f99b85c8af2fcf73f0f6139fb0da1dfcde138f45b85ae179b26dee4fd5c5d13e49046f27ef65a20cf422172b85bec264147ac234ddd6c85bb0ec5)))
(br 107
(br 194
(pk 6 37 0xb9a7ea3a5f6d482c6ff6aa3c735b8c41a268358b0d3a1d036ee5ce2885b9b4e0a95c0a8b7c808892ee2c11efa98d7745adcc75f8fe2abe4ae0d47a7b09453170777cf7)
(br 92
(pk 5 16 0x13d2bd3f06a3dd342ed705c984f50634745bdcdd65ba996e4d1a90af60bc549)
(br 122
(pk 7 20 0x304971a0ebf4ecaf9ab2ded7702a2c52047b35b0df68b24d5170a634f6af85cfbe2d240a028a0a876549fbfc1d1a530e9140988a60e0ecb2cc726aae0340959bdbe38aa3f914d50aeb4616ea76a38765f0fea6bd6d7114f4ea3a0d04aee852602afa4bec6151d3b2bf7cc1f9)
(br 212
(pk 6 23 0x23d4c55cc9b6c8b5df30dd622fb00a9c691b24262e56baa308975de35e676fba74b4f1a8e262fdd474ed1b2fc62aef9)
(br 176
(pk 7 24 0x15d048fdb6d57eff098127bdf3feeee9cb9bacc3175fe345551d3b0443898e3ff95d1afb7504a7a8a8f2e6f72e00b4e7b1d00a9b5c0e91a6fb7a7646fad777f8c257310e2277f2ff14c72baee9ea3c3b3f14d4194df2055f8084cdf054341d35)
(pk 9 30 0xe5ed3b4a87e8d8b0afe0575a974abbf1a2125cf5a7a415df1a8503d7d3a5fdbc85dabe5d4c35324a36012b8737a06ed87d650c727f029860557d5e1fc682469b14f6e9a77e7b21835bf9125d3d0ef4f01b089ec9f7f457546f980a018b2b9c8054c0863d9c7019f9d4759ec6ae6afb75d30b824bfc55991b0b834de8a9fa6eea21a38449ec68e90a3d979c93c6aeaa391aa71e3dae7ae256e64a95dfe97d7779b6c8ba2e8f3cda69860d8892fb0e14b9821bca92a2f2d16f93927697ff36cde9d99e25fd606fe4a85ce2536da15d6d71df6fa392edb5dc3f4780bfdd53d8d9ba12256e679cf62846ffd16f91fcc74dd3a9e80cb393ed4ceb47b5c1aea9e5cceb6b94c05d445ec6dc6b451e14deefdfc1aeb3f0778d3d8837f454780aa64be040efdf8d278b90b3f7ca8e3a4c0ffeb8d27a66094ecf5ba751d3d04e3404e209056fede46bd87f5700bac6104f1138a96da14df7f01da7a759a835520ea3b182a1af931))))))
(br 117
(pk 7 32 0x12e6f0d40e2f10a437155fe9bbfdcc5ed754e8f29cb85569c851d4de5f07f9731eef0d92c28487bed6a3d0bc0a02db0bcecc34980f5539def03d57228fc8d6c94cd3e42a5fec04bf68f4b5ffa70256b75)
(br 105
(pk 9 41 0x9ea7168a97871a09c9e57b1909dc523a7b85945255ad2ce223c6bad13416094ed12d846122c2e9782af931c3bcb49755fb1addbec423d1dfe5febbec6a5740b7f2fe8baa22c1cae30becbd7e72f94b1ab5416ff31235a5f6299884a4a92ef3532cc82bbb740e0f5bd86585cd7647320966b98c3bfb77fc4e9b95e546fe10bfb63453d57d8de3f9892e9bd1cff0391267cb95df22720966d30a6ffb74741d0d1bb7f3fd4f49fe57bb2f73fdba129aa0778fe97c3720b258ee598e60d7691513905fedb3d4c3237beea70b90c55e16a69c29b7a6c16ea7734c7e1887f29a2d77374bdbc3ab73dc37dfffdf2721f82dd4d4d2318a70bbe0b6e9a6520d51c3ad2313dc6a12062df7f9d8dfae5dee175456bc6c631482537ff31c637f12fbb2c9777dcbfbb7c82572cc97721d7c83416e16b9eeea8a9e4c45a291ca6f62b57b1ed2ed246e189812f517f6b13753b9c43a7625e8ed538feeb5e69e1d09fd4758d69f595fbe03e90e835f22f4d9a876df8250e1a8e72dd58c3bba13c3d1c097ec6e8720abcd2bf77f5cfb5f93c4d1ad31573562e16ebbe72175f)
(pk 9 31 0x128717a5f2154869c2488e6bf89c152aa20f51fc2d2f969b4dd7723edd245296d227634dd7711bf12f84ab84bc6d382a9b95d77aef06977ac0b6e61d2e4f1d7df03acb6d7f11d06f5b92bc71d7f37427798256ea5dd3afe8f0e2f951cc1f69a69c24141a10d1e169cc154d8412f8b494bba78a4be15d861d043b93d17cbe1d635de8f5bba9ba1ddd7df960d3181e3a43418309da6837e0cae9ba552f89d485e8b41f68961e6c75cb9301dd7b458adcb15f6e97022c226eb66f0e9b6766528a2726b14a92fdfda5b574ee993c5a8f2e87213f55fb6c244d0369b8bd775b8093dd287697256fe38e7713d954bf6bd647abc92ae4878661975ac5de4fec8b1a6bd7b6ea174c736aae7dfb6427361655d364764ef4dc474796a1d8763b0ba9bad476a95bb4b61832dc950ed2bb899489c2387a69973e3ab85bb6364b1e4df1d84841dd8a2e6ae6bfb7b))))))
(br 151
(br 120
(pk 8 29 0x5b34d8dd33689ea41d7b16b0cce29ed04f5798bb4a872794888245626fbc14a5b56da0c4c04a6b75c4eacebf20b0e346d27b498fca1596cc46d9b09cd43ac9656199de627af0eb1b2666056da2c6324b331c154bef32bb0dae0b4ddaa269b1aaee1d6bf046d5fac895923504b4cb1946af3293a939f86a093160b65eae29fb0d7e6709a8f8d372cc28276bc612bcf62d5dd7e92cad5690d5ac05bac333a66e542dfc071c7a8ad06e7b1a90bafdabf9652c31bb1753f61b78277f635dd1abf75ab)
(br 117
(pk 6 21 0x2ec1a29d749b7e57b1cd10ddae136ac52a7979afe3252ceab619c95c057f5dc563fb5eea1f3694ce834647bc7dc8a9311eca623cb947e75fb)
(br 165
(pk 9 32 0x11c3b76353aefaaaf37653303b382dd5aad75b908d5a48dbb04a5dfee1ab25b5ec076d7b82475d55fb5e1087012cb78b3565586adaa3ac4bb31491ef72a34cf7f1a5f7ea87e3eebb42a35d4b26a84dcc938608d0e9d3aceb470ac74b28bdb1891e3f5bac5947bc1dd50b63a3146d587165d70e6dd1f72b49301fea2ab84153895c1285d8d2aaf71dc4239977866d35416491a3a493295924f77f05b2cb263d7eb7058d5e499babbe6f1681d955a8ac3a1f5fa21adc7358aacd722c32ae3c653c848f7afe16cca399c8754744bc8255fc4e3cdba749b851e6fd5a8251eab17f260948ea81751e11d93871cc7eefa4a745aea3c91256fd6e830fc68428fe347b1d5da219af6ed21f111b71a1d951ef5ff6c84c1da4deb74dc5d6ea545bb2dfc6deeb5e23b15ba9956e41378f673790391a564e4daef5c9eadd4739ab254f77e3c9a746c9ec90a03cac6afd6fcb5f)
(pk 9 30 0x1c91033735b89c82576ea0c07180a2d81ed5d84ea6348dbf9c276dff5e676ab5c5cfa9e71a675bb0fec32621cb2a7a9bb752ab77535064cb7f0c98bcdd54706a783eafe915fb76bdd6acb77b88d7daec56b7afb9add02ac5aa676ba8e4f3dca556d7a2463ca5fdb432dfd64076535dbc0a591301c6bbd1e6bc9c12996e8340cb2ebcedafd58559b0de97c3d54536b4278d26ccab98b57f0595c623f87c27336e5bb74ac8d7200dd91bda19fb338f3ae329fc2db28ae3c2b02ee85b14c683d76a3df6317989c386c90dd49793941a6c4d6e0b188659438ca7f554e60c27ac9c4c051eaa96d95dbca0eccc652abaf8510af8ef31fcb7af54e1969c05825955456b5ab73941a6c63277d965066701393cc91cc531ada0c80bba37873380b565272b98650b5fd7a556b432f257225d2831ccb22b5b9a836bec9c7c3f13214c83f10cfbd213b3a3c1faf912f216b19547dad9585b564f6b52be5233ca03e4e7689c73f3af8987e672bea452f23fb1d8740a8b8d2ec4e521d059946ae536e0f57b))))
(br 123
(br 120
(pk 8 27 0x636d97874323bb4b97ab74aef907658ad16050b94a3c4e5891a6bf5a838d69b134f68f78e3b58de5b1f92cd64739bf63aadc29155ecafbdca2c62875b4ea9e756723caf75e71e2ca8aed175ca8b7dfb62c4b6328d11cd32365a14852f2bd95ca4f7de6731234dbbb24631f196eaed15daf97d89d366d0ba982ef931cdcb9365b757389dcaf96bc66ac3c4a7cf5d4ec4ef35da3daeed4503a2b5d94e51d395612860dfd5968e12d63cd6efb95eb25d5fa493061931dcbaf01c2b6d4dcd6d7c96d82c3a4f61aec4d6c27560146f2b4ebd65b55b293d86851fc4dcae75d9889e59bb29d2868351cde310289fcec31355a6d76b202b652dc9690a1b2f54ed3727b75f31ee51361964dabb4baae581)
(pk 9 34 0x98b65a3d5d2cd86e3f8aa0d0282caebb84f5e45837cadd2e72eb8dae23b9c5b20b6aaa8fe2a94d04b6c0a6b14f541ab6f18ff2c2b0b4512c98f937160d54e74ae41ddc961f8f20faadc744e52076f55ba9b8a918b5e1d4b0217add2e5716be4471a9ca2b5e428623f2c1f0401b02718531cb2398b42985a87f1966238c514a43f29a09558e627756bdb65e2b5b8a71614c0829c990a4087c5a3112f1e2704cb2ba0dafd24d86f4d93c1b8c3f11c644e62dabe5d4f22e18a145e1719e5229168a2b278e6d7171fd5522fab6cb6799222cd83b2c56b74ab6a6b1902a5dce16c980aa409ce39db6ca026324712919ea18bb4b4968b1301e503a49382792daab318d3ab6eb0de2056d4d61e439d58717249e2773b94471714a59ce32978e669a2680bad33b0dd9691394d278c9e64a2c78964eec14f7c98c57696591784c7ce48b369de585f614ba73936bed960d2a2d6e88eab0c43159418c8396e320433d4b09ad2e4bbaa939e70de311a7362d7887dd5a5d32c2726d76a2e33593d862391517538d))
(br 159
(br 145
(br 107
(pk 9 26 0x3a93d3779a5f055770682ca4bfc5851fc7b328ce85116319e3db07c5ca4ab6dfc20dfd4cb8655d2862aaad55447663a6e59b048a872feb732bdcc3ea2387ef13237d8ca1a5f51c45e663be5771fc1a3a26f7d9b19dbe239434fc3a0e6395883034cabbcd1be2fff796eeb8d2a83b6cf1be44656b0772a28f6da5b8c9054c686d632085aa14c84a78abac6414fc4bc535a5f196ba2a5ba7eaf287b6025ab0fc649d41478df35b5ca4af0b574e5bf28281c65f9a4b8ee0eaab6e43468bae510dc97413b3d3dfc12be415058acd9fd4d3cb06dc132da94357432730c82b0dc0d8327f5de3996637d1dea9ca4772a82a190b4dc33f21fc34320d57537029596f8dd3947aa91b2f93c82b24b06a282a05290b525cfc6fa76e50cf8a6e234ced81bf20b1850aae9861c4eac9c4978d5d1853b02959ac9e4131)
(pk 7 28 0x3a97619468de1dea4c8adbc10662dfd94ca8a63db029151d9aef3add39b64e8b51c829b936b88ed32e1ef3981397c619eac1574da5b18a36ac5fc9cb1c407ab976b9a4cc6d8636b38bfc6dd356ed703b696d0a8d134ef28e3a831883b2c4735b0f948a6d523a7b704eca6d99208fed2aaa549a36b212f3aaaac4a5563de3ee4cb75fe29b58667064993a5ba8e73f))
(br 120
(pk 9 35 0xefcb8a774d44a66eaf31043a6ebba5c7defeea331afdd7e6b19e4b23a7646b791e6b05a79fe96622d8fc8a27e98964eec7fd5f684d7f5fbcd1462ff1d133bfbd91a0e96ca7a1fa5a7899ed769dbaf28972633cc7190fcb73f0ca4d48324d8c7f5db951ec14cdd75c1ceac8d9dc32349e31672348d0e5b2ee431ccf63fc907155f55b72b68976d1be11fa9caca32b1bdb851a45638db86312359df2970a1e29eeb533a38e697d77799fe7b4978b389e3a13c99ec0a5861463eb8652eda09bd685bfba68f0ecb1edd64b93c7f479be2a727d4713d84efeab47b5e0e2b456500a9ee578994338c6fbcd2dfe621ec39df3bea4d8439564714b4d2bad69e06c05312ff2c9631361524d1e18b285d191325aba711d2e058b1a42b040aff7cb5e97167e6962b071fc2f9c6f72e9)
(br 165
(br 119
(pk 7 25 0x8f2b728393e34d37cb84168f957ace391fdf4ece7bfb48749507fa4734ec457fab1058c95596938e39a76e511279307e0fd9dd315afe3eed28f630588b956c71cf6270a08ef7ae74cd64173562228f1cdaee77908eeadb13a2482c633bc8e677d7f26a18476bb9df297073cac445945b3284eae8e42afed28f39a7351dca3de67bb)
(pk 9 39 0x5922893389dfe8f975b82dec9f89d977fb0fb26d728563cd5e7b42198ef137875866dbf8af278fe6d4f5c79c38f2e714ed56f34f5e27b994a3959b718f2b60b07f0e98d2e4e23b7c772a7bb66d5dee9ce38ee4bceb0dfe7393f1a744ee55f7036894c720aef1fd3f369ee9ea76e21c6fe731041c2a4368d74e41618e60aad82c979bb75f35504a4c8d1f88f7b99873907b209dceff9738b0c3a4dcb7f359d6e10582525f5b7cca82b166ffce6213b2e6b1641cd389a3998eeca084c1fa7bf871bf9ed374fe3d76e5082b23ba6ffe635b3ac128c416f9a9c3da3efe0e72edb70b94c713b74160a91a1c991b7611a6fe713b76fee545bfc160aadc734dac8977b4accc977f82c82714cdbb5504a1fbe46382d712e4dd92a6ee2a69dba894c71f1cdf2e8f70b94152f78c382271558c3f6b8c416f98517f2623aec622772e931f52aa0250e7b38874b12b1351f1a9f91af751c95e52dafebb0e2a3bcb2a15c22703e97cc9))
(pk 9 32 0xdf19eaca9fb9d825271618f2566d4a96433feb74b81e9ce6f8aeb79598ca53c79db61aec5bb7f895d6736cc5da2aadf3f15544b1bb35d27d5915b4efaddfcdb1596441714dd2a970d0cb1c1e65c65e2bb33bb40affbf8c5cba413cc9c462cae74bb05ee104893cb706859ae8ff2eff7569263fd56675c59c66316c87f56535f09ec7c12be2c38e49375598ed794bfd0a8a42f2a66d292d763670984f5cceda49312bf2fadc775dc4e30a6e0d2beb32e09416bbc9e598acb6310298e4bdfbfcf8ed24f1594954274b8adff5505a8d637b7dd77a098e4bedadce77fadefcc955208352f820681a19655553c0da7f24c663976d27a224cabeca5b79b07a877b36c1754857fef120827a974e4bca2bb556276313dad49ead9bcd10c0f719e6565758c822778cb8d706159e77ec75dcad471efc8eebe0a6b518b8b95371a72b3ac5bb88aebe395a6b7dc37ca7a8e2c722a6e8220dd052fed9b676e34868ae531cc8e3864c9252da32afe63a6ebf6199c626d20a4dd878d))))
(br 145
(pk 0 0 0x0)
(br 120
(pk 0 0 0x0)
(br 90
(pk 0 0 0x0)
(br 119
(br 179
(br 100
(pk 8 26 0x7c65a4d34ce4a34e473058aa8515add2e3517b745fd0af25bf39ae2e1dd9d1a6da164b92afde21ef1f2c20f84b94572c4945dfb5e1ada88d15b965c786b562d99dd34f4eb06875ae5905a779aba4d356ed16fcc6b87172fda40fda1295733194170a479b0930ba3f0384ad28a5b8d9b35e15f1b27ecd70cafc5534db56c259a49c8edf1d8d32afeb72356c850b4cc0fa4967f83374ed4b6a92ddaca2b926bdcaf15b82f9a1585cb4ad4d465320fabd564117f5)
(pk 9 38 0x42d1d1e4d2f95ccf2c16bb9ac820d728e6f9aa90a5eb71fce4097aa66971925c458fbab526574be2bac2588f99ccb2cd34676b143ea6681c347319a448fb705e5b9669a655ddb55bc19bde6482731a1b6796f960d39194b8bdd319e2d47bb4ce1d55ea8574f51cd3bf066cb418fcde65d2070831b0715f66e95a84bce0fdaf2341ad541b9a6b74bcda8e46873584c89aaaf4ed5625f271e728a32f97291a327297d476a9adaf5bb6b06e77d9069e0b5fb49744b429cb5f73335ba04a7933b766cd68f5b905d52e99b4be465ce6a0af17bad0e8fe886972cadde51eab469734dbb4ce1bc3bc9f725dcbe499ac8232837db95cebfbf9c2d3240fc97c3b5ea38d4cad516b94ce92232c9c4f131cdc26e825675b994ab1d6aa76374393fcc7265477dbe5af04cafab6ebc4e5f6398cdfc4e279945e71c3f06a761d46bc59a0724cbea5fc9732bd73650c3e6b5dc3ab7397d95c1a2f6bdf21f9d62719185d4d4fb55e93c76a4d858b80e070946f874b22b5b9cb9a32cb2d915179a4ba9da2cd81e0cce8f13bedcee55cd7e9295d7))
(br 187
(pk 9 37 0x1692e63de38ee6985fe28fe9c979b82cb26a9fd219576ed2a3a5f054564d7f36575d91b248d7222694689b75c2594f15d2f1fd2f89a0b695ba433515d0fd4195ee4a5ce6410fb33b4bab55ae1c3f1fc1abb924e3df280e4dc696416f63989904e46b1649e700e724f1fcaed7a76bb929b1ad95cad72daac3af6795b8d4252fff2328bd2ed299a6edd35aad10c7bc5ac34799ce9c954dcbe6b03b977c9741026fc69d431fce69dccd8d035c871b73328f8d724652daaccfaa2daaf5e3a850dd934c8f73686574b8b5a44f0ecaad5ba88633c7bd128f3399b76e5025e71246aca8f33eb8b996fb204a762e8b41fb3857ce2dea91c6797ce78f14369d72088556bcec768f136933ebc46907b21f825798247bc6abb6a995ae1cdd16f55d525a45b31ac7f76092179c9de85d73aa371dbc9d383b4b5f5607e57b1940949d1c107b31a5b6baec26ca446aa143cf65bd2576b6dd4cc26659712fba4d19748b64e8866e8989cf7846adca764d71a8fbfcb)
(pk 7 25 0x92d782e9b8d3aac52a9b8b5260c92d6ab208716d7fd58637cd6ae825f6e54a9657f16c1b5e576d5565e49e736c96d9a6a8a53d2a591cd732b9cb6a0b558987e4e491795d6e72971ab55cad799a7973c7863c9bb11ef627a3e344e65358f70a23c70b56191b5604bc2265b074aec683f0ef325aa0c3e0b73a15642cbde90cbab767382ed28dabbf81dfbf062b39cb)))
(br 165
(pk 8 22 0x17d999d628866d04a2dd31d9271e6b5592eab35b84166504a7147ea8565d35564923f2579c6bdef5dd424abe35a4d39ec124f0efce49d535c982d566aaae5c5c1d4a8cf07e4cd5176b97f8f04a6a194ec8ee2e936dadefe05f9e34a9cf73bf7f3696c74ff04baf0242fae2feb2f65fe3d9a3d89be4560b6db84b61fb5c9546b8a3c89c2dd1ed6dceefa8e1d65aa5426d5d2ab0b93c126ab5d553dd337383ab9aa7f2acd787fb20e58b296cefa543a092db485dd51116c126f07588adfe052430f7b234d7b26116b03dbdfc1f815b617ea0ee4c9e0749b49ee8371dd0a4f3da21f4e2be5f0488aadd335c69af9373)
(pk 8 31 0x1739b7349edb2676f15add2e4dba170350f368afb6dab52b8acecb55af11ef9ae6d1e0b82ba72184c08616cca1d55a3cd67bcd978972d87558177bcf601d628f970faad2cc7f2d98ebb82faf9b7de90bdb76e2edfc9b4bb91a5df54e3fa7a0b396b9306874f770a3e54b2055170f7e09dfd7e6427ce2796c1fb29c9b5c3253305c05fbe5b5cc3a178699499ec17926b9b3fe3c2f4b8f867264497021915645d05efcecfd84cf6cd24f3ade344592d53388a3cb61d2798e3dc4d1e1d13fff5e2b5b9c84a3fcf6bfa3cd7370a07e49ec6a2fea0bb6ccdf9))))))))))
(br 109
(br 122
(br 120
(pk 9 35 0x1143a5f0557724a7a4763c735567a6e99c69276175a33cf8e9e24c695412f967f08395c6d548d7b12ffc74f4ca2aa8ed767b54e714cfd6013fa542f1fcd2fa5bfd0dbad54f1a53417ba27ebcd79a8f6bbcec46613d71255a256c3fb9ff727cceff0d695777094cb6222123011d02a491caf692671d70a760ee860f334360b2d8738922499cf8a2db288c7b54e0d70a250567e3d4a8e59f01ab225336e82a20dd3c8cb6891d47a5ef34c1c8444c360d33453a3d7122a7d56c634d213596796c8acae77d195d64f666eb7d61f5069e8b3d13d15aafac73ed84299bb1b54b37b32808adc20a83c6f5234a69bb2ac37f824ce26fb6bc614ec3a3517354b695efbe449957539d3c4d5608e9e6747a9509c199483b112470fccf5d071389f2ad576a0ccb1aef8f73f024be89328343e578894daabb768244f26fdc2e0b669eb77d2a65d7803df1d7c9906405ae95f599c9e8304898848c013337194aa41b8a7632af78b3c10582a0d0ea7c612da6c6a96f985)
(br 145
(br 156
(pk 7 20 0x2a731cec2656955652dcc3256c145a1086aae55f864098df44202bf13bfc63f29f5ef1e8eb3915ad9f4325b428758ecaa15ba352a7e19fa59942e4a52b18f1404477ec338860b5a2d098efdc3bc479c3dcc98e95d842ba308e84cb0dc6115456b75fad6bcccac1449fcefbfcb344a152d7e6982cb6576099e0d)
(br 159
(pk 8 31 0x2ba56c370360ab9abbbaa541cd6158b37e65364f4369df4215d55fb96c1a3387b72ac8889c67a55da671d37dca1a59983aea5389e608ec50c93daabbb04b312190e8df650b159191d0cb588a24a1675541ac36c233dfb83f7c09f7ccaac428abba3d5b9ed82f70feb3033cf74ac6e7728994d1ef8629652253c27da648946fdd33f584fe2a50df97e0d89eca37cb659835157760c288a97c75df1dd0af34f45a8941c15e720a5ac815b0b053a0fc3a96232a893592b8c8ae39149cc6ce35a251484c6b14611f9473a79ede695769ee671383b4a890733c8ab1ab8d)
(pk 9 30 0x1434a10ce875a541887741fea2582575b8b73b9047f57444f6677b5dbd98e560914eaeb74d50e06c6e8fb3867df857cf4a2dc177333f50acf71fd829b95c0a656bb8842ea22b99d5c5aeec9157d0879c1f191a456ac7b95742096b942ce669d5acabae8b9aa0b9578e85ae7de73353a4dcb2c73fd6087c468387d8c7b07ea07dd3ab8cb60d299a83729064ebbd54a53ef58a0e8f60f4a210d0ca374ba58931c74ab5c84b9f39d67684a9dc5ca29d572c4e3882a29a8113ea379c2f4a7d26c108bb23ed772cb6181506bfff09ebb250eaba9646ac6dcc1709576943f6bcb7fb9dca2702a2b1b902a5cc2123694242d40ee50e82dc44d1fc0579cff26c1cb043826a1cfd60ce66b8389a0544d835739f6a668420a11d4a212b21b0776582da9eeab33512172bd757739d6e75ecb1b90a59e9c456ae82658f8564ef55baee27fa08fce9d2bb065b3dd76890ba96fc4557e1a2c7af6a2a30125b9088ad2a2444e252bdcb78d72afc46b9e37d965bb340add2cc1abba2c2819ff6fdda655d9ed86673ddfe03dff29424c7735a244e648a261d9b)))
(br 165
(br 166
(pk 8 31 0x508ba7a834fdaf12a753e9dbf74488a6ec6f13929231ab85af4482b4a674f8985e54955b1375f7036bf15fd27bb09427173a25fb871e62e1d469ac16ff4eb5c445d15fceab6514b2b24b14edaf155b0a24ca3e27b1af2e508c8db9bebf72e64483b2abce549506db09732e84c7ca1d71aa48753c4f13020e64f6c22eb9634cf35c26a848f9c735fbe91a56d5355f47c550e62e72d5bd924d5a5bb13ba127b9556650121)
(pk 9 27 0x1ab28adca7b27a95ed2a52b58b9ebcf96df273425b8f72b7119e66e135c57fabf72ee9aa50d2dd9ba9f8b7399fd29fc6eea8dd2a7274215d55c34a6accc9f9fd763e6e9434b2450eee30992bce1f3ddc27b35a95183d8ed2b75764fde22b765773ec615a349e9c3dd291bb2e12da66714a93cf732bf739dac2271294999615ca89ff1f7745cd74493fca177d4932a664239d6222d7a114a9da1210e721a152a37eee5276ece526890e287ebb21fb9ccad52796dae2231d085d3ee12d9eed57649e657eeb173ca127735db94429b44d5826ff38aecd5eb70ba74fcf777c560e171fd56f207fc15540db0dc45df594368507494ab749ffc810a1e76b25694f260b9287853e27dad12b111ab2fc081768438547250873c93df59c553cdc1fb703f151acac11951d156441538b6170bbe830f9c9fc5de1d42dd3d8b8dda5bb8d))
(pk 9 32 0xea037ab1cfa955666b74f907428c89edf7284fe2b023aa146add4fd78a16b0e39c9117298e3f89c2bb700cf89f0d0370615b916cfb0ee982dfe9f89dca2206efc92a1dd09d4baf7ac55119aa25362911fd905f4d7825f7ce0e03b5b0c44361b58accd46222ad2893f659adc560b0172b9e52e7f598cd543d406dcf54d78d40f58c8db6455448e6fa57f573c9f92ed09ffd3f619421d363e3a8e9428f41a8cb2c14dae64c4aebc04e523a6eacf58999c934233c129e93df6833acf9f76b4b99ccd79a8c71d2adcf4188afd9124daa4e28439132f60131c3156bd8bfe85af558cf07ef82b32fbdf6a51fc83f955a7e9b22542f650c9009545b0d1acd5ee3e838e61d41926879d4a890f84e033ed5005ad7352ee88d9a11ead371a490795dd8d14ce217ba55e617f3bd78e7baada563a178c938435aa1c1650fca762635f2b561e64cd821a16bf5cd7a8443d4077da1dd143f4b2c66687ed524fee57028e69b1ef120d33a35aef61975e9b3517))))
(br 102
(br 120
(br 161
(pk 9 24 0x49b8b60abf0e2f16faeabd69e8ce3f3d847b423baff019197e592b72bd6e142b067c7723193a80c2e91f08d6d55204833f8a53c5fcfddc3297d5c5e6681628bf97c31d6f54eb0b918ac67182b2aa0483320317b7536058a7bfa00d875e391a1b5fa0e7c7f75197d7debb87ff6014fe5b26f3d01834f11965135e697cc7054fb01752b08e751f96388099d0a69ddc5b2740fd16d5c6513d48b0c51b299bbe6a99fcdf635f3c5b59e32f5a32b9fda2da1b194be5ef75bb08d5e9c9c32ad93fd635ca853bcd7732819aa6ac533b843f018072a2a8cb054d1952af58af94385de74add9015c4e9d18fe5e0167d82a9d2f9a6324ab8a5bab1ee908a40f40efffadaafc5d03a36b4a9647f052d69e3ff7c29c0c3299eb465ea11a784206ed116af3c1bf3d4bdde7)
(pk 9 30 0x29beb54cb847b669d2bd5abef02dd4187e5b73dfe6b3b3ce7b7688824961f10808c9c43592fca42bf1ac32463fa945a596c20563ce4b9cc108f8c96606ec9cf0601d513d53359154e8fbb9aec89c03aae12d87d6377294e2453cd510ee94a4101068ca0dd48d7f767284a90679412a5c6299d435b88865bb259a900f8864a4b3ff00e306856443581534b60f9799ace23738b6a55205fb14c4ee173eac4193809aafbdbaefb0c7ddf62223b58aee5935be80d7e454734e9ecb6072595c7cb342b048e954b1cf8528dff36633181c5b37df2e9d1cdf4ee3ef2c292fd41cfed89d7044291d8626aedf796de68c0a042758445f62cc185952814569d7de687d5484eb6b11366e29035589ef335bef55bc406e9d2e5345a66a940ac7ce3ae352f6427214a69f60a0c420702a4c76a80f74591384e424623ea052f4dc5085144f09b126545a517))
(br 123
(pk 9 33 0x60a330c90cca9e9579b55d358b6c80a1e9c23e97c4e1c465ec623f175923ba5c93240d3cb19e9c4562d84870e9c719e12f2ab241dd0f34bd3812b1c661948acba26adc4f6513c67b1874470ff53a8eeb72c8e6c6050fcb6a14e99c13aa3b34a9d2705dd624956b9600dba3f9c43e6ae3179b3779ce73a7b144c1aac07cee672089a72c104cb0cf50cb59c42d4aa329467c499489509c8bdb54865843f358145c0f362753274d5921dca7364652fb41c50d36e87e4be9187512ab9f05b038d3f7cefb87e85591cc4d7500edc8c53e4a4f91c46e4eb12a464ef8e8bc07c0e5919383515f6f1a5bb0560acc9756ff4fae39f7aa5d2d769de758325b881a8320f9de3824538915489dda2954c56277b994fbce79018709e48d6928c08030a6b853f2a71cce33c5d3853c53824066b158700dee7d495deeba9063a4b93403b732bb32c6517949b30e745205bbcf)
(br 145
(pk 0 0 0x0)
(br 185
(pk 1 0 0x1)
(br 153
(pk 2 1 0x1e7)
(br 113
(pk 6 28 0x13c05ae2187dba585da3de591f75d9c701bd8ba23669cf2c7baace65b00fb249231f8925faa377ebd671c5d1ccb6ebf69b44b956267)
(pk 9 29 0x7d2f074a836713dc220562bfb942f07fae10fa218fb8ac6bf5b954b55763f973ab0e80cb456307e4f53dd997243a049794bd347bc527dc93762fc04563f8fbbb32c3bcafb07793aa6ae3384b6bb238cafe8a178e10e031f7636acb72dccb9b5402ecbd80ec47194523ab5925b34017b6a8c91b8562e5455fd772cca6db96f364d8d51dcff527102c9632f7289ae1559240c8624bdf50b297a53357726ff5367d9d72a4375490118e58ecbdae7245dfeb943e3b83d38ae67da517bed4b8497bf9ff361c7b26a2ee94a221f6d9029199a3de9b4565009b15343a7fbdd761d952a9ffc063de1d4ba7865032ebef5cccd5b8520ee9c3ab796698fb99d8c0f2ac131db55dd287b8e9780715aa0769459fa7206d771917815fe90c1a2391adeac4ac911df78cf635bb54a596f66b0c639d2cb0e8bdfe33db643f455b9194bf56295ea1f516fc5ed5a5294feff3e95815774d97ec3574bbea734ce2eb52a3f876489a057aee8b9242d1bb25f5665aee2932159356eea9b03810292bcafb1ed1973c665459f)))))))
(br 94
(br 125
(br 143
(pk 7 21 0x7335b67b6af33b8211d3887f2c038c6f9dff10d6654c011dbf3bffe11729de4bea0fa3084521c5c4b0f876e8cb6abf55bc58e7cd50ac8a7dfe737f04ebf4b8855d0fc2e1e28278711da76fd06e5931dc2f1131aba6874ae71fb)
(br 105
(pk 3 3 0x12556eab1)
(br 99
(pk 4 9 0xe53257e537f89a5d56dd)
(br 103
(pk 5 22 0x12a04b3d6e9b74d7707ef87e86c0a03109c58272574ba77d749b8add)
(pk 9 30 0x112035b9923006e11931e7dce3ad180654466b067b3be3f5259ec6584bf4f8832c2648c835dd824fe70667d5684ee2bf6318e15156dc096eae01050c14f9aedc081556a6cae2aaaa714950c73814f958d41833e2aac9c43f63b701494ab74af2c74b7492373814b3cae8196144315a5d8e778891d49337d76e9edf01d96ed63eeeb5c27b9ec073ee7208154afdca59e01a30fd8c39ce4a813d90ad65841efe293be30a15b3c9e03ea9dab504967b75cabf2358afe1d1f077520fc963428d753d4932a0ef5d95e29b7286e6bdfc0744b1aee2b42ea8747b60b5dd6b1077a54080ec89d4463d73e90fa9a6b731d8e0c4d15bc4825909c2cc1e127cd4839b6e94c41a14554f44ee9dbaeb3e416adf898152f14460191870c8c7c1b78f45a4f44a50c33d4560ce0914ef118703b89610227dd67309cd4359995208ebdf057895c0710b3b06ef8e641159a646a405e226814b0cb016048e5c89734032774cb6d7110fd5d4b94c0ae4978c9f11ac90635028ecd93e7213b194c3a5cae0535c507c33bacfa6c6f9c4d65b38e4eebbd68502a91df0e276d5826fb80d12f102078a0fba91014859d60d7437f19eb4629639df1d21df4e7526c921)))))
(br 123
(pk 8 22 0x12a6b8f72360873de945c53cf24b1bb35c3bca0e9aadc4f975583b8747afb0fb9aae8158d561faedcbd413876373a4812952c07e407529d98abef6d58c03953dde2225b0903ea8b7fa223adaf2ca50201b105d5d111aac9f4d60a3dc7d144acb01457099718075496528bb9ad51158a28c8700b532dcfd40ea2baea8258c9c295348c529f76a639d18086f995dba9ac3e71024e3ca928b062981e4cd9076950e8e3aec11c76ac18a4aae9c04b08d5bb0b44e6535a775d3b3391c0392ab7d9f)
(pk 8 36 0x14389356ac1ef02a5d54d96d8eeadd0fa6eeb41ad0779377581c7e353ac28c9f4d5758f7a78e3a0767773260c87c470eae6ed2b7b04afcab6b12dec5357326d9ebf07f567bbcc7dc855793bd5768c83ba7ce428a52dc2aba504bb43ebf8745a39965fe2635aac1cf6ed7f899493ca8fb4a3de3ee9b294ba0e63de23d2dcc88966b78808757ee994bf5f78655eabe7709946a71c4e9b0f818560ed592070afa501dcb6d53a6b00a987ce49dfc9aae3a0d36922209673a8df1dd821f789c40a591cd3abf4181e4fd97373ba948ca0d244471daf5c2265931a80afc06225b31ef168a57fa535fee7c0a61e24c7a51aa54f6eb5ae1ce7d7efb27c0eec3dc7bc0be4d6b9b9c27133894cab5d82fb3767cfa6a4fcda4c5)))
(br 98
(br 125
(pk 8 28 0x3189d4e86c4e393f8ad2f81e66b70e8bdd388f6af901bfc55f7d0ada94be45eff234bf361afd8c63aa62338b5e0abf2160d2435e701248bf16cc9d136e9273a9019e5af788dbe01829afab0a67e0cbfa9c1d4604837cb5fd939ffc021c5f8e68c1df222ab0fbec4ea63ef025203b2094c06722f2b87df2f1237f964732dfedd94f83d28e7428197c83c6011e75e832efce722f298252fa2933238a7c07cc6a9218a4c24437f5e11ae90a076c31e498473faac06577ad6309958449c086a8179be43d07df19437221f6bd2a03b2caac4d861701bfe9401e746236be292dfe52bff1838bdaf2cbc40a02696fdafd90f217c6416bc0d89ac12cb0d0a2246ab9b0baf342a6652e75f815aeab07fb97)
(br 111
(pk 9 31 0x2942f1aaaca52ba7722a29ecbe43ffe5b1691a7d37f47f636a82f399afd6aa7e5b96aa89e074a0525d9a97ca589258e9739d275af7fa35dc021a4311becb8bd2f8766cfa04a741d6bd6e580ccd8525c9f9afc8dd018fe1dc73e389a71c66c8df78153f6098e97c3ad78fe5b13f6796604984b9aa1456891fd2fcb0101934a506bf5fe9744874712f7c98ee7df01454fb28d7ff91a740a030f58771029f324fc1edc9fe5494cc52aba4f2673f61825cb2d7709cd99abf3eb0e490baaab1fc85dd0124a7d7eb71cc04c9771ef1233c38ff27dcc1e8eec374ebf25876aaac6f9aa73728fbb5c7b7c0814a504e3356dccd31cd8a5180e0536d513f750a9f93977b2aca4a50b49bff5ce5daa63b77e99a05254d6b174e69a0dc06b76ab74d54aade5d567b80ab38c1f09bfcd4ffa55599a7718e6c5a2e8074a6366b55b52deacb09ccfa29977e26f1bfd1852eedf9046a2663ff1dc06c36b8147323323d72ff21783c917)
(pk 8 24 0x1f754354b96e2b1653b2e04fb332ba5e16eb97e03f201dd6bcaa96265e30629a2bce977d765553d96d73159ac37cd6ad334294a0c9c55dcc07fc9d9b25c9215d3256ac4a9ef9c88cf7692e4c7b5cc6af9ff0492c6a6b0faee2bdd024d7af009edfe090fbc4c8b9fd271f52e0996526b19017cd88d382223a2477efcb4290baf259325c090a221519d50ba7b998f726946ad2bfd256e4bbdc7b2cba653577e719e559a8a6ca55932af5cb6030e038cd280498d471ecdd804850c8cf1fd82b5a998139178d54dae9b498a07d2a267178a4fcbfcb29d1cd3342b7506bf6bfeca59f)))
(br 105
(pk 0 0 0x0)
(br 78
(br 120
(br 151
(pk 5 14 0x6b00bac0a3d81754d53295e4561b588ffd015f7190dc96199ce5636a80c5ea59)
(br 143
(pk 7 25 0x47134f33aec3ed5113b7c01ff4b765e635b2b8bbee12da7e03490d7f25eed3ea5c5ef601491bffb8f6025bc30c93c6a711d0a6c3337e16fe434bf0082a67335da35388bc4cca5f74019961b841a22dd31c3a5b23006b6f8894306b84b7f23517c5)
(pk 9 28 0x374019945388e21384e0c5913fd03ccbe5e63889d8276faecb32e9e052dce4e5eba3642d576ed4538b9e6e9d1382ac66389abbc18ffea972c8753abbe182413899edda365f4080c0b37c12f9326303d6c75aeb7bc0430b57eeed4502aee1df0be7025b7ca985acd08329f5e73d953fd2abf1de69d5dd433e5d4d4ea0219643518b274e8c557898ec6dd4bef94b8152c77389787cecba89ef65b637089e482c4d7ce96d852ee25b29184f6bb01b95f409d4243e46ca0cbd8244f542607cd80cba966f34f286e14be1fa7ed5238116d953635068bc3e220967106929e9b13ca464df77096605fb8ef89f06dd4d818bc742902e235b28b152b614a740c88477299425aa11bb053e72dac3da4b6700f4f72ac628fa3ad5c32100c592314875da2aa5f0a5d6594edeca19f65ddf4fc09068a22e22cb6bd900a8e5846b290c34197bdd0cb3432eb2459c619a3a22bba5daa46ca4bfc906ea5fce1fbf)))
(br 100
(pk 9 25 0x27737911cdc79326bcd6e63203492339a508d8e58580b46c6dacf892734be26b9f48e4ddc61cb49669cb6e4fcff6e9873f972e52834928c737d2965966e7bf1192e4f51e447f66c2625ee60d7daef4aa61a8bd2e0d7d8c9ca8c9f9cc66ac927e927fdce530504dd9194944fd11cd7066bbe96eea977fafe7e23920417fd913a5339bbaa5cf1cb7d9f435d49f460531a959a0771cd8ca0c2f9239531f06b5b8fba7a05d96e80cecc913deb1f753ce5b24a5ca4cfaa61b5694584e6764994ad50917e656e419cd2e7c0227a953ee9a7901992225eea24f2ff41a5dd34064616f5548f8b6dd4ec4406b71cde20541a4fd85b469635bc89e043e269f25f5765252f8c1e006533e093583c7302bfce45e96eca5ccd29ba687e4f9ab2c03bf35fd435ebd1d2be92ee614cfb94ca722f7d92d727)
(pk 9 25 0x15d25cf94bf652c522910fd3b41808932e7e23013ad8ce46a528fd4c351b35cd253bce52c8c5fae45f31e45ef2759c77ad2ec1233d623bc8eed7269d233517658c8f7809ad7e4fe7d246165003268a3a961f077b611a949e57eb992e7c26e17645e274fa95aef3957da4fd10603c0a49494d14dd8412b9819066a2e6a7f49deb80781f992b4a72f5a7a1914d46fa66a94f7388253d267ce331f9c0900f527bbb49629a0f1d14e2baa6dae2302014b9f174184fa3bce8a7bb841df860c2664875b5a7d86724f975ca655b06a0f459d8188c12e2639080d7650606753965cfa49616bc4447454fdda537999c9f263cb897ff613c319bab7618d19a84dd610dda2b5dfe921df211352b12c2c6974508474213acf9a88bedca0f0c1078435abafcc02d1885f54ab9b6a6b1911817916a7dca922eb28ca237507bfd7e96223a83de2bbafcd360c22e28a2399ab98a5d992d78ebfaa5e700eb5ce5774bbe88a903758e5130335339398df442c708ef74aa78cf)))
(br 166
(pk 8 33 0x1b32780300f7c9bfdcf18603cf00df58ec5aa423f7366bfab16b79e954360e936ac77c6c07e7d0602e155b948445ae9eb544f92fb477b430781d13c9b940f496876b629f6265ad217113d944fc6e3d230149358ba9f2f7a7623ac515334b11e1b846071e90bfc9f26d57d0e88d279ed7aece3e620df6ab1307b922bfdf5573f088052ccd20be81d282714ef83c263a9d52912e21364a66f233c0740c5637d61a94f2224a57965264197b542fe5387b5a183be6537d9ab3f19ed74a81e0bf587f92f1b29372bcdba92837d2792e55af19ee7dcc27119e5ab8dfe1cbd6cb2479fb00fd075cb567d83de632bce9492bde3cccc6bcfcfc03cf7b)
(pk 9 27 0x3cbd8f6dd0781b2f63c8840ddb244e1c02a623831e5ab3655b0cce3dbca94bcac04cd74d108883a493ddab10083d86498db54cefbe783a92a5014a91af1d772792faa717aafb2ed10b9faf00f9da7e793e9e475da22b110b9eab23846f6e7dcca3be123d4be574182a9bb5e4d3cc7ba9c3af701a16a2b0327d94f7024bcae77e0cf6fb1975e3db945d7f948b2f2b1059953f2364c65537da0c42dd0cd77cac8d773be6cdf6063a1346c9e795ad4be0783af6d52393e3cbecb32b549ffb119785ea6e7bfccd39e27363e7d0ffc84d1b6e8fb1d7ba50a596dd7db5ed763ef9edcf4be834adccd48da0ccd076ea7c2f14d2aef73c432d53b882f2152be8baaaa54e405120eddc506cccc0cf355275bcc3db95f7f79eb17088475da0b13236ca7ba3d355aefb710991510a36bb82daeb9b75f6d783629d128beb))))))))
(br 133
(br 119
(br 155
(br 113
(pk 7 27 0x6221c3a969badd2ed271c5e351548fad5eb2b81d5b26fb45046342513ccf4ec7d874b91e7d531a23a7e4fc744c63cb7b0064c2f7d7b4d918b6ce9d8f612afc038a0bded7eebf63e23e25a4b62387ee13389bbe69babf76ba8e9da282c470c9980da6ec2f22dd9eda59465f9)
(br 107
(pk 8 30 0x7988a03b77de7221b98e7596eaf8d58bf74ed0b1b436e75a49c88e639e6ad67e2f6d5b6117cd660d4b8d5330e46e3b0d77e8bba287cc2dfb82a96f2f4259835557dcec3afcdf525fba6710ded47284a6541d3791635dab71ee7feb116dcaef33938e75a7a578a42df63f23cfa7b07496dbb5474fe299e0f59ec3b5a94ecaef96dbf7589f206ea9e01a7e8546876fe0d70b42fa4b42cfc6bfb74dda8f2c475fb89e79d095ab92cf0321ddfd275c7b39a068f798b6684030e1214e7b0fc61155f699a8582855b80ef6ea4f963dab8ae85724af7c454aba8d69e33c38b50696efc69ba122bfc84a2343a3952de574b0356f21ba78a58e2abe5df7d942120b1be7e6765)
(br 104
(pk 9 28 0xc7680e288eb122455787e76a7b485b8a3a0196d4774c3f398b1d475b60ebb88bb4e5eb2d9e63fdfc8a9f1a46a7ce4445ea42b558b58763bbe08a0c7be341296f850a0d53f6a1acfd2df2358d0e0dea1f89c0671ce1725b3187d2d6e77d159e380dc7060196cd186b771152bdb0cba8ec038b3a96f49b7f2588b68da66ceafdf4320cb68771442b6c89792ef94546846b5bf849d427ee486f2e1f2de7c1f5b97f39b6c2393b84a5eb2c57bf073eb2496972b978340e17ed5040e5b452303df834e47f696382388cb138467d247bd1610c5b4bfd97f386850a5081b493fe40fd88b63a857d9d7480c73162eec490e3aedaee3b91387e52e5980d149ef651eb382f77d8ed2d3e3e1433f2253eb27871c881d8ddf74f8756dc28b1391a6cea1765a5c2f9fb840f3e8bdb3a8582d872fbe310a3e5f12286fff25d8197f0f49847287cd3ec63387279bc124b937ee41c5697b)
(br 194
(pk 4 7 0x17e1e5a7cb60d25e157739)
(br 99
(pk 7 29 0x4b906d7e6bbdb65eb8d7348cce79ad933fdc6aa101a76079f7b0fc4795e856bbd99c3aad45504aefaec6aeaf5bf751ccf0aec7453d6daa5e353d56a46a3bf74ec06a44c5b22d2b10af04c6a8ed2464fdcca9d94f70afef9)
(br 102
(br 100
(pk 7 23 0x6d98f2bb86090e93c278a0747c18aae9c1d759652aec917746b2341a2d2df5775b8242512e59950e95d7717add159c73b58f43b1be2e8e47f83139b56717ab52319e6ca1bf20fd60ff152fba96277e18480e068bda7ad8647522d9a778479f5741e91835062f267d20de5d7fa4fabf2cc1a72f316cc0c4c3a2f695b)
(pk 9 31 0x1107764b0ba673425b67abcdda5791b6a1d38654073975a83b3b7ce0db65df236d52ad6754bbbe69a1d35bad22f6a5f29a75a113f6abbc0c090195403e9c0e77044245862ed84185f16268ff14e1bb82adea11dc27a55be5d2ceb12a2f69c2577ee95c2d987dd06452ade46710553727a5e2d9b8e1d508d647134ae01f7d6c019b0db8bc8c7f77db56eb7826fe3ef1ef6f2294ade0dda238838a1257813861376c96df027be37a280e842736a0da6e2f0ead8fbafe578f08327ab0ba622ad57f2795a81806e4ad76c584fb38a46de69a1363c22b629bbceb2e85314958f111beb525486e2ab84eb89398add5baee3bb6d3bc8db54b074b95e97ceb5fd2aeb422a6bbe03baf0874ae2f1349575ada3cb73848e192a4138628491e2dcac48e56e4f4ef77cae4696529734d3cc5d75818af0ff16859c0e7517a7a72b7228774f0623b6a952d9bbe9de7588f6f5dd2ea6aef0a5ac531e575fd153c4f60c24bb8fe1d77d2e95f58ba678974fd20745f2c4e8b753a81817bb36b5c2bbceb4a8fbad89d16f5cf536d2bbadcaf03b6d8d069b574af1fdd6aeec762745bd6e49bb4d08b4134d2f13a6cea2fbbe28068c8b2e450f42ca3c895e97454dd1e83f2a6391d093))
(pk 7 20 0x3e97018744bcc3a853d6fa272f2c35639f6ee04a1a6d9fc96ae599f6484cdadb966bb8d70a5e4dc432fe6783e960d1552a6f428cfbf0aa29155d9853d66f26c76886b725cfe14e1280ceb725b8a15706915378246fb6d2536852cfcc4c3d)))))))
(br 100
(br 165
(br 222
(pk 8 24 0x18748cb5a8bc79854187c1d9fb74e41c4acfcb5ba5ae86e5c970339e4bfae241f35d2a1dbfcf1c856ecf4dd6a9ad6ed2ab7d0701b8ac691b55194614cc97dd5592ba41d1ebfaf7899c4a57395bb7bd0d9b66353b072f783b3c75558e01a5d76656d82d3f6b8d4a53b2b2349fc2a0c16d272d7ad88d1d690946b2d8251e676ba7efdc061d63a565ef328c20946a0bc762769ea6601a94ab1b55ae4beeb6ce687e700e3c6b5bc693b24333974cd18564d73380da68d73e468749fdbb5ead764fc99949f87ddae4ccebb8969a1)
(br 214
(pk 7 17 0x1ae35b92d537329af2f394baba6bcc3dd79509aa9f233913add8c129db49947c1f2b1cc191a1f6a8df862b55b5c0ca173dce16296769f286aa36461765fb94312159bd2f7f35cd46704a1f6b19e6d87467f9986073f)
(br 206
(pk 8 25 0x6df1e7d62b0e572303fd18ee53a2f15626e5d8d2b4e99f434f412bcdeb65a9611e6fe1c079bab8125e6a9129fed9b7ce4dc3639913f4f29db057dc4772f9826a234bc2b0be353b2f85fba35231d0eed0c1df58254f46df79ebc075be5f651076c70bccedb21c8cd303ee8a183de38d6a713f56bb60eef6716f16193fe9cd301b748e14576bc2cf11dd3a0b30da6dd25a9869b3904871eb0f1a3ee1f150e5fbefebae9864736daafa560ad663bcdb461a6dfaf97046c7234250192e1639f39ce9b95a7d1539c8d0946b639940b797efbe302f05a5de5e2a11ef421a7c8221bed93f39ab5115c37d2363c6ac68e6fa0b6bc6afdc8cca26128f26f0903dd9b6bb47f3c2bcfc133b1f)
(pk 8 28 0x35234ac8db71b7c393bc7c4c4ee7a0c0cfb3f0d59a34f0d93d1abcbf70ae2474f371a99d829fb5e6cfab73253048ec08937cbe571ac7f1dae9fb0435ad43fb62dcd45be9c9a2353f6b34daef33c80dc8f32b870d71a8774352f058ce99ebcdb059b3f5edd06aa1a5f2f1e59a0302edc35a143689854ec44a3a97d061f5deab553a1b799954257d242b5e7adb73f0490a4c9e33c4774c6f793393a3d61c86f1a6aa948dc6fa469a7e66573c1250cec9dbb1f07ca1449e4df7fa85338cf3ad72bafe466eb5e33d5d73cf2890bc303e066776479d76ae91fb39b8c951de353395c8d3b134de27632b97))))
(br 170
(pk 7 26 0x4cb60d6d5cf9b7d8e6f17d1546a7273c2a2cdac181abf84c6bb73f0d44dcf33ce79cccc9f991064f7432630dbf20cfe377ce94bfa0e497f1aab81d0716a7436570eff5eb15866ee97c7f7de5b0e8fb9e5b54bb9eab6d9d38391ff5b64265d20cdf399b3ec931b6adb2736ce5568c59a58d)
(br 175
(pk 7 29 0x266bdb66bc16bf695b79328161c9b6741817ceed13f36a1194b8981994d839a6a06ef17ac56ec8fbba6893c9c95e4db5bb44db697334ce9f8d39ff78fad79b35f4afe5b5081a3a651935dafbf73d590a0b2dd2942731573e5579e8532a6ee739e94569da851a03fb00cb6bb6b8cb95a47986a379e9e977e716d940304a833f8678d03b2d0c9)
(pk 9 37 0x56fb2fdde5f710dd771dd82410f85ab7db22a26db25df1897d537e348d72d79b1ccae74e74f36da916d63bb5c96a37de2398dfb6f5aec657915a5cc69741d915236fde2657aedc9b412b9b64dca1a7d6692fb1b067460b9350caf3fb3e79890df66e6e66a74e4ae639af8d0659bf897c7af27c094b7f47bcceecba75fcca3995c4c3ccda34128f795db5c60ae5e6edd2cbc6aa0b0251594b74ce417d8e6bb6b8d4b20b25e7ee73cd958257137299b4211b3d83279941697393204a17635aec67237c7332addf694834f8deb62b5ba5cce035ad50bcd1ae7939af8531bcc648aa2cb66741a5d7e69a14068d5be9038e6aa22a3d16890e37cf2e78e60336ae6348df8e850252b869cecd0250ca549edaabaf596c6f722b61c6afe850e84e57a13a7f8e574ae270d02513bac7213c6875cdec81b3278d4287542c71dfe9167f27f061bfcc9faf13c4595c693427191fcaf37b29b602543b8d5fcc7728703b29e71836c9c06796b95879f2374c9))))
(br 161
(pk 6 27 0x2145ded8de062f78b75861de3479ea5da2a8f5fc7be59d57f6596ae8fe329f04a570688ad0a3dda9db0e7e469f7147bb463af183d7d18ff68a2bf2b5cd7e900f9ee7)
(br 95
(br 162
(pk 5 23 0x54e1d6955aed3f34d78a5f2ad3f5dcb9050a326bb35144ebbbcefe23fb7541b95cf)
(br 165
(pk 8 27 0x9b4fc5b1f974474b8caa4776931875a6ad10c9ef4d3b00f0d1e3c85a9edf38ec31387de63bb6caad7fbb23ccb3a429ef19754124ea7e4742077184a2216c0d421cd95a56e090e6b7bf957ba8f9f27ec623b618a51eb8b20f839e456ea3cf4f8daa77c766bbdb65aa1263831d68c468223ec83f3c8267c8b16ce6d5c3196844635cf07cd522e9c039f35486e74ed54bee6bca218473de412349c734456de6018ef3c5bd71d681d1ce7a79a4463c979d93a7907bb2ac442504b522f1aba122444bffadd3ba9bc122f4abcd0a5dbc88ec12a3e7e1e477469780ed3e4e9127a8416c60965db)
(pk 8 37 0x107748d8a7d9e305a753e03025cbcc0838bbdf1b8cf78e296a6bb1a3ca53f6f36596d92287a25e34c75deaaaba9f83d4869f1aee8c8250ed29db0c5b6e82ddaf33383412a753c2f16de5192f7632f288e85f6398ca04377de417d834d31cce509c6830fca67d5d0e9f8bdba97ea5fd5c0387faba731da5360372bec9ea13ac8637c6b06469731bc82c2f1ddf6c69daec1293c06a1158d52fba070f4839fb6e2c1f7165ec63ba5f05c19cabadb4ba7fe24583e46c19165fd5a5769d93d7f01aba574fdae0b6da5c9c4b918e48dd3bcbb5765201a2a9d47cd91e476596d91cdf6f113b959a4fc4fe2bc5ca1c44ae27ab19bcf00ce5069fa3d4227f9)))
(br 60
(pk 6 29 0x23412b16946a15772d2eea9b7cbc89ce76ab58eba63c97e111348e8f33f951e75d77058898d0953b2bd15da6f7db95cf)
(pk 9 30 0x791f76bafe468fd8d3b2344f47ed756ad5d3565dc28068d6706df74f1b1e07e353b3cb9a52d55fc25e64680f9cab876375e5d4dd7592ac73586b8dab16556e69a835595d97957ce559e75c17d901d8591fe345d05429f1874ae2b3923614c70596daef3e116d569742b5d1ef373cfc974f04ac56456ea86d0a876523f80ecc3ec875e69fafe350f5ac94caafe9fbabc89fce4ee96bb7871de49a076aedc3eb978c6b04c70707fcd2f8d6ce111d1aa148de75b82d474edae9f96c25097079fa3475ab2246c7aec22b10907e06699eb04f081c3a233d3e392d43ba4113504a6bcffe43b8388be86b3f01aed49c2b72a11bf95c56b7a100cb7cf960bcd66df4e1fb54bf819e5a6584b2fdb7c96cc22733cb55caa1d0c39b6e2185f6e2ff2efc334bd7f4600e7e239ac1a1cc89aacd0745afdca59b6e948b4d91bb2886eb623de5ffec645a8aca00ccef30482c6aa3a761d42957a46687eca468249efdd474ec6a8501996fe2d99e84bf9aacb3f2902500eef5c8d3380c7350a7e1ff883f559ca84c74289ad782db60e526751dfba7603178d53f5fdaf1f2df640df9e46e527))))))
(br 122
(br 107
(br 143
(pk 8 31 0x18e25d0bd82a9ba4aee0ed79c93b4f4a8c49dc28b7139d8693d5dc161d13e14d406c7f4ab5efa72aa837e44f378d41fa9df65194686aa2036fdd438a7f4dd573cfe44cddd7a4a3e29f5af4b338c9cbf7278d4d78732917b51b565100b0731a133bc5d3759623350c65a4bda54d33382d0d94dbdeaabbe9dbab92bcfadb75494a9063c4ecc47e74ca13106b2895189c77acaf4ed7f2dafa3945e6a1c325c2bedda7d1cddc6796921a9fcaed09427725eeafca12a9af07509928f51fe8dd7ed3c956bc1a32357dbbec332bd631339c8b8a2e5af0bbb50a678a27a9e3db7bbeea67942dd7cb5e71c27d0bce7a321706a7633cb3576b)
(br 102
(pk 7 23 0xfaa68d1ec35dc33d3cd328c511ed44f0a8c8a69538b6ac351eafb06b58cfba4a862534b4f6e8de2ab46852c97aaab51e4f4ab75edd4519d8a23754b673cccf0e7dab4188347ca3d81e5b6a63ba729904d35bde837734730bafd56dd63053762c96cd13)
(br 155
(pk 8 44 0x14dc85d82db2ccce2d31d7e92e996df51d8650d2f89bcd551544feafb058cf0e299955e1882e0c1aa785499ca914cac14be9d1ccd36dc281edc27bb462a6416d8481ffc7dbbab8316b9622a98e917ef458af3f13e765dc6a5775dd2abf23af9b0c4bc762bb85785d350e9e7503d8ee89eae231d3eade7a1aaddd587062b8ee4d1603f9a2c5add8a2bcfcb7759d80fefd4cdeaabffe6840bfadf6672b8771d34d8671c5093534cc67bcc1f989cbf7429f437be0de1a1df1d5695ccef5bfc6faa82d3b4b3e954b73f8b796dd351beee074ccaee467a0c964cb78b7b)
(pk 8 27 0x1ac1f83d8a3ce39433b27cb069af06c34286ae57713f536b8df1cc6a173229f2877d792d3a1225e3ea2865fc8632b82a9d27aaa955bd0cb10ee59a8cbabe6ac3fd3af16326f56356da14ffb7a105cb27862e5770f755d7943ca39320d1ff4232aab94f60d0c7beb1923794d174176286c350a8627719ffc7334db62d25bdd0815837ee3258ebdca556ee0d0e4b2587fa2bbe5dafb1ee49f3fe61ebc3aefaac82170a67f977e25907f36201b7d4ed8b6ce4120d55438b524f629ff1efec92ce63768245c3aca436c6411abc40a9d0682a8b3ec241daf25b58b497fe4adf9cbeb9586924babea8cd7c5))))
(br 101
(pk 0 0 0x0)
(br 117
(pk 9 34 0x16e572605159c8357ed78cbdaecd633de6ed18a48243f58924ea932ca3fe1f8e6e9ca62744aaae6b28977faa8f6180a39ab428d5fe26ea5bbbe8f5d80ec7dd1e825256fae4ec7e5bea96eae05a1025c9470f4f7255ae33c3f11caf799496c3a6711dbab5bf71be24eb6208d0bfce47ddf5d44cf689653bf0b2c1a87e723bdb9662d6d524d5273fd5c1a6afd6d82a6adde88e497cd76abe9647dcaf432db50e5ee4b0ca2b709027f7589573308993e868cbd438ea0e4ecc57715d5a8ee9333fcd55da764edeb5a5ddfe1d86ed04bbe92ea0d42ebe942ddeccaaabc52adb4edfb94ade9d6eb5e37b902867a2d60c5ee48a5abea37c48cf0a2de8d89aff658c8b5873e3d8cbb46f98e3513824a6b115526eaff490eb741caeb774e7bd11d926732256262a155be9f4a78716753da7c4fec5bd1136ebe5af750fd3f1437d14cdd4ab97cf)
(br 151
(pk 0 0 0x0)
(br 78
(pk 0 0 0x0)
(br 99
(pk 6 20 0x75b1aa10e8ba266815af1581dc94bf21cf0e6731c3e8ba26a69950cf3251bb1312b47a945955683)
(br 161
(pk 2 1 0xe7b)
(br 91
(pk 7 34 0x3dff09eebf1dd47695b9a69a69db0cce46abb434a9f7930a7b13585fd74f7188ecda69d91a121f8ba23b1345a670a71a577207bbf30e48fae390b237768bc4ea0a668e5f7e40efaa146b4cd9e6ebaf47b9e2e18a788872d7bc4734583f9b17ab)
(pk 9 43 0x3551c652a8869d94a95b12089c5bd40a597f804d1267dccd28e97ca6d7ee135bcca5c378d094bf784cba175edcf170124c3f4f5c2954cc3aeaa3f640d38e84dad76955aaac1eb0c97361f8b9c83506d78275ca55099ad7bab6b762868b1814a58b2bacd41a6d7e46f1398a3febb458ad6e834d8135594ec45d219ec73335e32d7e32c37b9484771e1ed7715839c944ab02cb5fb7be4d7990fd362e99baa8754d26683aacf6052af6a1fb9e9b50a0de26b8d4e91bb66e91031735aa3d93bc43f1dc35ff73c5e5a0d448273d55720d19e1ef57cc091d259129137565593ba10fa7b2c67bcdf2830e8263c393db9eaea6c5f0ca5321a87de3d40703a3c232da79e0952d589ca6ea1d5179a84a5071bf41891cb0ead8e5a4651a537ca85d51e1fa6d57da1888a6ed2ea8f16a8e3fbad196eb5ef30ea785884ea92eedf2328d7fa2c8c3f50a6cd6ca5083bcb16be5772325ff905b5459ac657271d3da204ea8f7c32d945ec9e1bcf60f44e899a9e9949e098d0fbd5b6c4f2213d7a75e28367)))))))))
(br 117
(br 143
(br 100
(pk 9 39 0x2c4e4218283d25cab27fa2aa663f82e935dbb2f594815d383abaf2f11dd3a8b07a091f669d89cf779aec4efe034788e2fe6aaa89c1cc715a6e0b35eb8f2ab998eb4be186a62135fcd331cde69c0a1f13a2c6a37c8299a43788c29d18a141e95e033588ebb1a60f45d11c069dc7d091ad42a744556c37346269a6b50b38852f4badcab4e80ec61f35adeb6b84dfa5919d9684f33d6a6fe18bd6d340318b93cfc447b3b0ae5c0a0e9b8d57f2613fdcbf8564de48533f9c17955af39338383d3e8fadcb04e17ec3f876f9b92219107abba6e2b618775b74e998b7cd25d0d54eb19f245740a6b6d45abbeba49276caab9429436e8b25fd7db767cd79248a7c343ec293afb2e35727dda81c7c2f39925bd0bfd3300fba97c4d4baba13b1cee9237df4bfcfbb242b93580c31fd6449575c85310d4452e9d80d125098b392e0e350ebb237c12671887b2e884eb71be5909fe8e6791ab752e2f0bc8a85332999)
(br 104
(pk 8 24 0x156267d5b7899fe576f31ccae20899663f8aa89555e60d11492f4584ffcf9a142aad42ec98fdf072c844068979913424c3571d0ec31699ab7f0d5d91fd567dc6f0e4e6b68558d54228f79ba1ba165caf0d50a2711dbcd2ea13588dd957f41239029776e0eaea2de20f40b262d997824ab59356c49745bc4564131c3eb72dfd0e6cea63c4e43afdd0a62792bcde4ea9f3cb12e266f39b6c8f7bb250f38b45e5583d16a2aff7db6df47fea14216698257f42adc1cb7ea9d973e42a5a256b5e692577fa841c97d4de16f432c97d44e39895dca1f917916e1138480df98c44ba185019316c3403da17f9c8477eb5d9309d89ad3afb38edacbbe9421f796b137a24a61f72650fd048123baeeda9662f38e2d6d9c835d524a64754f5f3d1)
(pk 9 31 0x559fe25d644cef914782407657cb04d2f57af09c4d472bcc40ecb998ff26646792e7ca6fe0d79a8944099cd2a44cead462e1355acd5033dc4bb7a896c95d1e2b33806f5988ba26477f882e81abc95711ac633d28e6a01a7a57acf39aa6a93709c583122d94efe2e95dba999eead47d9a541daae71bee1ab7f957f4d6272081447d709b9a132e84fad7fd9d90b1d77db55776edfc9bc86f4bb84678f793b317acf11d77c26ccce19de019fca1aaa7ab1478d41295285eef3054e5af97861d926d74acb8514c06579cf8627421322f32d8cf7ee891ff425b9d89d627acd7e71fcb6a3ea986266f4ec155ba156252f31d285ce851379b39aa12ec957f51f2db6d78d744e5f67917f52853b5fcae72228f76bb22689df62f618c6484b874f71aa7b572c5a4134d0fb6c961dd4a62233d0af345a4a887efbbb)))
(br 111
(pk 6 22 0xb5dcb73994074cc3287328b1fe4c939072fe5e574dd6e9992fce9155f87c163fcb4bb75ed62d503f3c4c3dfd9b)
(br 103
(pk 6 20 0x4e2ccdafd2ea16db75d516ff142e7cbebf9d13825fe73eba5427aa9cf2e2de840689138deb69f4a995efe82c7f3ef522a7fc5cb5d8db96bf93)
(br 151
(pk 7 36 0x9c5d10f60b2cb84391f6eefa15ae3db92de8bd6bf905e2857b18bf72d86ae47b595da763d9fce681b74993a03091bfa79677d0b6210dcbf8c43e5772d7054829ba0d7778a2a588fc3192196495834640263c98e62b1949ea10ddd9051ed0aea5a3902834644d6e858a5b9c8b7e80a1ab28f7f7ec49ecaee0d7d92cac65f70c97af)
(br 171
(pk 7 32 0x71c3120d2ef6019a8f7eb4aaab2c5a2f756bd25fbe192d2fd95fc39c522a76758baa3a54f750d1e722f4c324e89d26ee1d4edd4cf214d6af0a1c338f2ce7a22f13aff1e018ba952c8cfd52594f5cb729a88fcbfd892e18b95fd63f661f3c71c24b64b2db295691)
(br 107
(pk 7 18 0x3d8d6291a80e85ab2ce4af10aa17b7fbaa49bd9cd742bbafc8abfd03707a2e8d6a1537f73c0ab1c1a4b975dc965f3b7c83a2dfe31265541bfb87e20cf64c1faba862803967226316509aff624eccf)
(pk 9 36 0xea312ee850a5da98259cde0496cbbce6febb8621cae03cba11426bfe17c589cbf96c0c0d0187a4c5fc3df429ebf707a4cbfd89ac3f1695caf97034a6b1dba74916baad6a87d6188625b271208cb98e3f81c4bfb63b88e0b4dc3e35970e86e1cee44b61d26638c5e6ad434d6e457f0efac0e1e9555fd1edd9dd08d3b6c31352f960725cbab8353ae5a0cae69a4aaaa6734d169d6ab65dc87fcb930c41f33cb92ee65897852f2587a8306dde11c77de862c72832bed57e4bea1920df5597c1a3111d77fee4b9c9a68c542bf032fe1072cee5352953283d175ac4b809e5e35beb1cb1c1c9cbe03e759385072396b55d1659e4bb4d03ef783ed6923171c9704e9b7f9b6732c1c9a6e9235111888997758342f63cbe4beb3c856b19d5fb24ba87ec16ce8506e971ef575b692cef5965f78cf9996fd3bd8cea11304aef546f19e66ead54b976cbcf0de08e070f65d09ad7e72f6fb188449306afc5e23bda76fb7b81f72d86a59228326998c2677b189ada683d72cee99a15f6f7f795dda8f6578433ad4719fa728ee38cf763784b5563ae04c5f2e23add243e63aef458343985830898bda667b8f6aee9d476a92f420aef73b7e5b1efec8533c3f58bac5)))))))
(br 94
(pk 0 0 0x0)
(br 111
(br 165
(br 102
(pk 9 27 0x16caa8773c120bb54bbcee12d5750245e940f3adb2373c572e16655c3a187d99744f1d0e6eafac5d11cb7562965dd5b65b1598e2f7fa4addcf7212babdf739fc6f34824b72a5b30ecbe7fb29df3ff847f179a6c61d3dd245d6939dadb633eeba8cf573d0b66ea7a090f8cdb2bb8da62ddde691f73b812e498a5ce455a5b64673ffa48feea2696a0388e9d73b6cde0e8feeae985c8f1933dd861dfe9a53da18d3a4a756eca348bb4d3d50c31b4e8863ee3de3990577a7a723b9ee4d3a9b73409173559c8cd6c373c7c27a7a727dab0f8ef4a6b6a8adb6922eb9ec32d911c898ff3e0aaf72787da5ba3f8244cabd5348181c0786577add94dac2d85f7b6dcf17825a4fb56c63591d4a2667110f8d5c7bb2e68672b67d116e95cdd239ad560fe973d6e9f36d18ebd8a50289a2d863baac735911d87c0fb6462381f9e9dbb)
(br 98
(pk 9 29 0x7d1787007f47345cea1556dd6919402b2a6a9d02ad7a15552d8bdf2653b8b2b71132a75d9558bcae3def64b95fd0acba32c58ca4cae99515ff02ff47427b604ac47d7e1eb22f6ab97c4fd51b6b2d22c849a65b0e76b8e62e9a80db62257178afbe6eac4714de8e2f159a72e853296c69f4e1ab4a5c7797c98f77d35995a444b6f632d58076e04cca6add578740397691582f56b72fb30ebd9ac7b85d5c61c77ac0ba7f387cef849ee99956de6b32adc078c8aa2d86527f0152a0534c832e2b5f9647731cf752d525ddfd235c292f934ec83d54ab17bf489a2e7f948e83e0f6e4b89f3bd0ab151c3ad27ff7d94593da156cd7077becc1e88efbe221f015af8c7bcf61d07c732f4bed535d64c73fedc981d0bd39eb764fe1ae24d7eb765a54734e57b5e8944d4f0c38ecd3225ec3e99aac3a855f87f639df710756d2fee84f6f03a535c3a33c730a4f92555bab79f)
(pk 8 29 0x51c981a565c4f9b82eae55db88b5e2f1592b126b01b2bee806b3c034ba5f35b55f5c89ef7217d67dd74f495c34cc699ae18e5dd257f59eb6b2d6984d76f3d75699a246bc3374f799ce7b9c7385b5a4bea3295aae7919bdf47cb73554a3e06c762b7b35c05e9469d6add956dd1a8987c56e13481cf839c2bf7fb1b6c3a094a8123e5796cc65d563b09facbb3deec8cbcefa00f18b83fab1592b865dccc6903896bf5016ff58a7a7ba2c45cf4dd3a4c223be1c8dfe77caa36657650e93f186bba73eacc6123de51c73df6e95c0c3984d1dd81d7bd71cc6a1f07ae781b1357782a4105a6e4f338f7a748daedb6e9319e09ea13952aa2392eb3e0a76542ba80fe8577b998d79ee6aa9d3d7532e95b)))
(br 105
(pk 7 37 0xe5d7b9c7f84b54f7074ec810d55486f58b44a938d3de6f1877ce4823faee639a87daa9e5927af449ac35ab19e670e9ee75b845eb71ce949bc35d9ba1d45b9c4e28b26101e9497d7a6dec55eea95ae06c4d73db52cadcf73fd1e92fc2c9b0713032fff2469a7187c8257392c8bab16d5cd0fdcee51cf9bff5fbe48fe936c6036575)
(br 190
(pk 8 24 0x2abca6f4debd2e4d9373dce73cb2413dc3f2f4517f1afffef919fe970699aca573be1d9f3dc988daf0b09db936d78c8d06e2f6daca7c0a637f91cd9fe0db6a3da93590a165fdef2a4b9af2dbde935ed3564bb9a9f03396ec4b81fc84de326fb6d9adcae717556455a5762f2cc59cf0763fa036f6592da43453acd6dabeaed3e1f8f6329b95c5a75a66eb53d5da79efaf32b489ab75582e94d781f22ffe6c0a3f98e590141b2bdfd333dc06bb2ef3e0b135cf69dd09f5)
(br 200
(pk 7 18 0x2ec854d8a634468eeebd86b8dfa199f377bea394d04dba1cbfebd3c16e12159406c4d77cca5fd1c909fcb19784d1ac5760be34cb248dbf8f6ae4d9547bd79241538c2be5ba29076e8ab3e32a35f34a639982d6c26c6e7a4e9)
(pk 9 31 0x9f235566bffb6c99c4e6cca135b2b99a4bdfb5eef83f2e4bebcf711708f6098d4f83ee49f2eb6c9316ddf2a815b7028b3ce46fd4ccae0d5fb94bfc9c613320b3fce4ae2b5de0b428c8fe3ec94f81d5b5dc675e7d2b5b838563241bf89ed7df8d782c1a73b6033fbd8fb372e39dd9637d89bd906344df3dac5be10989b269f169cb0f5d1ae17cbec06fae772848fb3e1d5fa5dfe72e7b1a6ead182d490183a34de973287e9b46f9bb248ac7701b5d760b77daf5fd7e4dcbee88d525fe496ddf0c9ff2faf70adc1665a50b609028bae6a15bb8c8aa5da5af4ebfc9ea532f50d7fbfee50f83a2cae13668db2ca0a48fe57a50f7360fc687efb23175b6d573ab515b947ba57d35add7f8cff20e18e7eb9ae2917e45fe6df2529effd9446ba703ab8c8ff256e26f94ddd9fe928de111a6bdef199c5a06d86bb3b37e3ee35495dc2e7ee88d21a95ba5fe33911f3d6e650ff6a3d98e36ac3191c6b0cdf7ed7b9ee17fbe9943f2d95cc64d25f2f71c8053fd2f52f)))))
(pk 9 36 0x700e8d06e1d1be39c947a76036ebdbe52e35750b8f6f309e1dbdd5a4232e1f8d348a5b6a87ee3819862e13ce43f38b711b553a2e8c4443f708775379d5c72f1d5691cdb1f1ecdf2ed61ac9e1dd56c7d7bd238e06898d16fe688068d967c839eeec08988751ec3491f7735e60d752098cf48a49181fa72bc5b37785faa4dcf35b75b1e39379de0781ba5c7dc3a2d8180671d12f361a74c71896eee345b33c6f18bdc220e032e865efbaadd869747fee38fcefb23fe42e18c54ee886232ea97d7696bd9c0db1234220ef2c117b43b2b6d5f67b874e9dac9b46358b89e34226a4bb72752dcafb2cd15622773df90dab92f5e4f4355dcc5629e13e5cb873cb47c6bedc8c91e8d18a2aee2d13cd4656247a49b73ac462060449e2b5de6cf713b9cc42f0d44aaabf192b80d2efb651cef618cb25e90b9ee33ae18fcfd258fdbaeabbab00d2e571782220bd9ee1d708b0b75218cf0544eb6460373d107a51ff698d11a1cf706b4bafd8575b83d554e41cd2e15540de62f348476ae83d6daef695b3903d03072aff7a6dee342ee7a20196da5ee4687416620718a7946772ce7f978b95140ab16bccd5593))))))
(br 103
(br 159
(br 119
(br 125
(pk 7 22 0x21ed25ea84ca11d74f89ec3a765b16e7e064fdbdce2d8fc2849cfd8c424f1d00cb69f8653c036f76868690ed32deb807d31436e97cb6e2e2556da2403ed1be1d7e59896067f3b53c5b27a7b55287741af9355432e73cfc32ad4768e0ce9238a9c17d6366937a551221d783aeca7e03076ec767c4e63a6f7aa4fd5e34f5c1d4f7396d437f)
(br 120
(pk 8 26 0x16c578b4c8853e1f8b72dda3f912bf4b91c03e4a11d8d6d2ae10fd833666ba6162573d9632ed00efcfbaa6ae863f8d557cb9f62c692e2db793c3f4ec169ebd61da392d2e1fcfc3227cb9975e09abc4d73c5b037089d3d4ec5b4f0e8bf9365058d3f927bafef806d54fd78e4f4af5884e2c6874f6279fc4f0b03b2f516dda32e9a5a557e2bd3d2326fec69133f0deca9f1be96bf1fd334dc574705947ef84a08eee57c6a5c277f4be0b329fbee061d5d92f4715e75b1abba8e0b5b3f7df5e5ff9c9f4b9f9f44665ce4f5778d83bf1)
(br 165
(pk 7 20 0x9a3e5562b715b5dfba762dd1c0e12994a184da4366b64f2cf031d40eec2dddabad50fdce44bb1d18f6cdb36c0c3955ae92bd41f91089ccebce51eefc45fc9a552e2dc77a7cb209d08fdce1d1fc12cfc6503898f7b9cb742211d66fba5f3d73747adc56ecc688f1132addaa6feba4d50ecfc0975d773d31964a1b6cbfc7b95429de0ecfd7635ea8cbae69509d98d03276737b)
(pk 9 27 0xe54d2a113a6e321db089bcd8db0efb2a221d8d12b21b791a46ad94ec9f82469428d8e2d8c7c6ca15f369da7c9e46f684a1ef2366e3c9b4fad988c063f25401cd93c388a76a3997a678b9a34f8a85124d6beba683a0ed1f2846950e8f07fd36bb54473657856b647bc4c55cbf4df00dd316e35a4e9c7b943a235a80e1ff89cc034acfcc69ddd26e2549d1ab56681d1e22437c981e3feb48ad49f54d539c681f5c4dccd6103f38271a3dee994372b5d3b0e8fc8d6ab5cf5a3c383bc944e842d110f4c691c7d6ac69614ab5cd2e50e9e04e77c6f684f48e54af5bafc9e8a2b34eac6b95ae1288c1c5dc387635dac639ad93705a5c6466f518fa75e27e567ef61828e6d2a062dcfcaf3898e74c73da3c98744464b74b8fed237d8d1a9f2713f1dd789ff8b1a3562579151be46737281dcbae04374736db66b6ae713cb57f7f01f493feb31c9ea3994279f93f9703b781f55da220721bb))))
(br 120
(br 102
(pk 8 22 0x169679cfbcf13bfc3123f0cce6d9ae5431bb39e02c7bb52e4e5dea8564c8f3346289e11ac4708e6bfaefaec4e76cc0a312c5653c2623313f993a65fb9c8c388e2bc993ad6139b13fb40f76673ea3d6e288c594ab85cf320ef5d93bf044daa06575d92d8afbff4d34eff4c337613d5338a691d3313a3c53624eca792f144f31177df0194d11d151e7f16d337ae5f22e867395ef14abd6d77f)
(pk 9 26 0x8fae8b53a2748669ac68fea7d26d7aef6aa3d1552f9ec63f5be8b5aaa547be416bbb5e593aac959446c73a83617732fae553452bc4f7b686535fba540d88afae9afde5ddf4787f6390ef1b432709e5f28e8f651ec74d7228afa62ea24ad55e5984a9997eb457af7913b081d6783b2f9f52c5d6c33f6aa5cfe8f5cd6ba55aa97d779661d61bf775ab12be8e44bd930ad775bbf8e69d94f974798eefb434be13e36b96d12138e9d6e173c4feb330b2de03d180fefb75337c70362a8fcf12fce703d18ef9dd65d32f78e781e8dbc63c860e5dfe9c38c2bff076a709eb7afeb5b5d77c9a2985a7b433284f46399c74ea435de69b188a8c9de2d78f12bff0b27745a7406e9ad797bd218fe69bee19e3b64c26af311c40f175774befa99965aa315fc7f729d75f3e479c48c53e71fc55130ca27d62768fa8f58ef29d5cb152e422c8e53581c15fe621fbaafcc819bbb78a1f50aa622b0541c160fe270729996a9afa6b1da7874f1b293c555f82d8e45449be5465969d88d6cd57513dd5fb95e64324ceab696f62ee9f8275639f4cc25))
(br 123
(pk 7 22 0x258c83bca6be52bd2a07b6aed3a8ea30474607bb438ed32078baa6ec8dea14b188188f3933fdd1203d6c0780f0ec6ef9eeb14f53a639c7486f4b7574dda228d13e75896da4f7094299918a5d1223d70e96da594331e2745)
(br 117
(pk 9 33 0x954daa53112cbd6f10edfd129ee653adaf3d8479c0529b75e2c77f85bdfd4fe8a6b60946225ca77fa9d864c1a99ba9e23e8577f26508e8c47307aa67676c1d579aa22e57ee39b0db73d0deb2bb61a55d9734b6fbad0295eea9981e1309542f63979c8e6463a85825fa5f08fd6bdfeeb4169e8141532fdc1a99a5dd43814cff7f072858e9e9ee6aafe95068e96c33d49b88a1193c56e4ee9a9b0ac4e9ba55e27daea98a6e2d78b7d498b6286e93a547d9c50989c1c2d5cabf32b13bea1e7328a6e23d83dfe31d6c063f3c4657e8ad7aaaea0516becf811952635ac4deb71d286ee7b8427ca4bf64f250b38a64b83e66bb25c13e7a1117514ef6508752ef70f78fc2a8f62b1432e5791656b08bef82b16ebfdf29b81edc3b7f7ee0d3976098e2b3d95e1dbfbe5c2e782cfe23ba9aa3f893b2f12bcb64e39edd533031aade26a17f874f60b0fdd5941fb54c4595fd6c12cb)
(br 113
(pk 8 28 0x13d1aac3313c88e69078d7b188aeba676dbaa8e32e984c9de2bf09d9a7d469691adeff09937468db454ca299c0672ebd7506e5de1619def7fd4e1345366019f5eeaa018d65dfe262976b8d9f3a32347b2fde31a64ce9b2203c6dd81d7651b283a46937191682d123ae14ec8d09576274665696a977329ed555dc51eccbaea39e4ce077491115ec8ca68de9e1d8e3d8ac8db669a3dbaf978aa70755582699704a5da8fd6583a1d97b31462aaaaea973dd2c3ee4dae2383c16876bdba3669d13963d5fe3ebaa668da5af778ecd475da4335c457acb3ea672f88c1e0e916aad8652d55754b96e2b234be0e2332238911dd9e44e6b691f78d25fee2598b49663f9a72dbdc33140f71)
(pk 8 25 0x1be5a7a4f2327aef25ebcbbaaaa63325fcdf3eb711f082c39caca378fceaa18464bdfdec7b1f82f5e3bf7f5b19472bd80cf7d23a1a6859192c2039f74dec7707a7562a547b04e21a5fc1de5fa4f81c1f764b1ed4b7f479117f0e331a46c5041df6996bb953b13d657e2d6dba6ff276f637c4f6cf78beafd865916b94f62782d4f1fdae0ac30fca1964f1c66278a28ba4ce5ff46319882ddf0362aaaaea591fff712b14dee56736d7ef1186dee545531be44673f772bc4c65f3b484a27))))))
(br 157
(br 119
(br 102
(br 120
(pk 7 20 0x4ba3fa76eb6f9e8b4fb18847b4ddbab227f6403bf2c4257f768af2cca986074f4a84a70c50d3b1072bd15da01ca80868c5904a2a3c3bbacbc0be245661f0834156374eee3fa7a57bb4eb47f954ba293)
(pk 9 28 0x2295a5d1296c4f7b1fd8c05d1475770ebd547bdfd077be3dada660749cf4bc2f45df9d94be9d6e98e6b45b84154de541ac2787f58c9e2f4627bdb5515c8aa8acc327f4272ec6ed9de4ab1b8a8fe8f53d2de90bf0718b40434dc2d5b57153482df5fd04c58043466913db3beb636fef892f14099d3eac5e23ee461fbb3cf13dc5827c7598f62d3c49b6cafe5b45109c4ac7b01978d3b4b04c7069662f4e919c6dc4864c42b1279b7a67a034b7069dcb3fa2b0fcd58a5b3b76c5f7e5de7c8a6b58a2dc8727d10d3d1b7f577ec9ad3adb22b39e5e1f85096fe8773efc6926a115a7d6e4213e1392c87495b12384e97aee639aaf6e16927afc7748673f4d30b677b6a1fa5c970a88e55b6cd0b7723bfd1bc39869df10fd8c9e7d0ee128bd7f4cd6e033a63a6f436e7a3dd6d89df631c77892ed3fb124aac48e7d636187415459bcd35bb581d3b3e16e7735438adc750cb135cf4b13a606b611cd54a96c27428768b0ea77e8d7b640e3f7b099a66681e7cf60935a5f6c1eb7666e1fa5f1fce20acbb19152ccaa3d3ad3af131c3a9e96f4cb))
(br 122
(pk 7 24 0x16342079646f176b753b45b844c56bb916e71965af6a8b821d78a7452dba699b745672bb9edb55fa79af0d7c87ac5eaab715825a5aa8a59a7abb8a76bdd34496c1a4f4cfe9daca1ee5aed141a37939f8354f51cb62b4be6bd76ca2658cb5fa76896ea6ef94abbf1b)
(br 94
(pk 9 26 0xfa8d12d5055ae4f4b8babf0184c7e25a8ee243c64caf192a3c69c1c590366f89ff22b555c226add1ff48f5df6384c7e7b12187137210c360b515c4897f112a5bf44c3f099742dc6b13da31cdf88c1f045c7b5f8d67cb722c0d935fcfc1c842efad54fce5476e12b53ad6586e1de1b134618bb564303c3b15d69171dcb09157353a729fa7ccd26691d34be45de24545d4f42e932aaaadd01d5d179718f0d84e8ec068769f9ccdc2e81c5cb7124b8853e8b2c8d6175b29ea6f823ad170fd3f2b074bfcdedc034b9a4741d8c2e07d57b3eac63c26cb2cf1319f758a293f269d27f3e4b90842d713421a7d3a6f9474660b1c035bed426b727ed79735659d6e48bdd27e6f2b1be1b0fbbdaee36e5b5d624feab6a9d11da2816e45b10e331b55af1263bf5fc21261af18f7162e1c2df050d818dbd79f8d70e2e1513a69210e10d74f68f4712b6e93e8b9fa2b6abba860acd415455552fa6e953db05b56eaee45b5e7e3a0f)
(br 123
(pk 6 20 0x2369738e46f1637d1325e540785816b7a44f2b5ba768a064b2f00d377eee58246f5e2aa068db05f20b155375ba669789)
(br 98
(pk 8 26 0x6bd7704c8c7f2f634fa2dba2b27be57e7246ce42faf2ef822de86deb718e3f931358ed14d3115ecebdd6b74e56e0a83b43076ee6bc6cda49e734eeca2b3bed7a3d3729bf24dc1d21bad686651b36e9cadc56bbbe7d66be5f3be0bd8fbe4f3db2b9285cc60e3b8bc15394fd3ba9c17d742fd7a296ee4f5cfdb54ec153f83b2f877d0caa6bf04d4c66946cc606094ed471fc038a0a9300f9a45cfc3fa7fb61a510c9e35ddbadaa2a7e0a93bdbe4a0bcad71933664599adaa6b4264d0b640c766d6c6d820e9523bf18a700f48477e209379ebdd3da78ad5bd941aa58df3d91a764c9bb4db50700dbdc87b4f3d671cf672bc715a372cb46a9378a2da5eb60aed14f6139fb6ede5c765652e0aa437c8ac0f6e8b45ec6720f33)
(pk 8 24 0x3485df22b2c4d4556aa541607ada780c2a8750d86baf0742df32cd7935bafc174b2351d7776f2534b5ebf5b82d2c060d88a73476369db482c8d9bd2a0b03c0c155d9a49be56e278b868fec1007a79ec0ceb70c4756aed00f03269db92bd72e13cb629bf2fab715b614ecde07df0064daf4b2f18df54773d2fa1b4cc0dc81d5b35f1b6abb42eef9a40c6f3fc48019346cd4476c2535d36bbd68a4f3da241dc9a7d10d627b46d6e4f16c078dc2f91fdbd2eed65))))))
(br 117
(pk 7 23 0x1143bc86455cd1be5898e73af15ddb51cc5b5e0511dafdf67cbf7d0d0b2fa3251dd16716093f167412d88734cc7e2e83a6f019ee09555130b55f9cf3c9f35e0fdb0dd262aa54e41a1f8bab3aaff0df3ef297)
(br 151
(pk 6 23 0x1d382f4a322934bfac9c48bba2126e620f158ba05588984fe8b31a8f1f49a582c5a2147b4b298edc07b904aa1)
(br 210
(pk 4 13 0x7ed8843a8a222e9651ed518a3626a1)
(br 125
(pk 6 23 0xbf9d99651c3f01e307ef72fe1f9f71c754476b97f8a3daff0ec8a96d34bb5ffd6692110b5e6711dd347b5daa5fdede503735ac4f778a287e2e72265946c2662a1)
(br 123
(pk 5 17 0x117be8a7d980ece45e4697278b9157345d3f79e80c443a65)
(br 187
(pk 6 26 0x6bd55159d3cb8d48a898fa4dae85b1510c8dd0d6e0b6f788d265e329ff9eff468b50afe90c458cb28f)
(br 122
(pk 7 28 0x234dd137e9d076dab744417536a98c38680d8d2d235e7e8a6e52cfbaf11c7d4ef731c551d374a8896c9ff53d2eeb2239981316f931936beaa2ee5a0d99416632a91a7f099e53d32888c51e4545a8d9a81f66d28add2603b7adb645b8d1b420245da48cf2ef8fe0b32a37fb83ca318a5f111547f05f3d428b47ce86a8d0711279cff9aa8f4571)
(pk 9 32 0x1cf118318d13c8d8623b1a8cf708dae8e819941ef3146c8e59337be795dff234ba8923454f1a63b9a9658a351d339d16dfc01f3e2818e5e35278e60a8b4cbd388977dd118d6364b0effe78ca7b7b8aaa379e46cd9bfcd646c860d3ddd304abb3a955fdbce7cb91a3172392365bcfd00d018c47dce69a9a7154471bf79e886dd76515218fe9529affa40ef1ab246a66db269a76f671c5d6baa74ba29ca541ca7aa138b2371e1fe2c856f91893dae4acba249afefe1fc6ceb7092f15f1c5523437e918086b705b55a7197f34adc5650d0871aff34d2373c01c6874129ba3c1ad76c3626b4509c489fc29d9be367b3dda4d3aa26877b7165aac703bb4ef2592d391888fd22ee6234e179dc1f549e8f30da49fe2165772f1d10865fff1a16635c8626bcf0621d8d27afe8fe8e7b55a1a2a767b3dcc727a54e7c78b6659e4e48cb7c7f46a3f170772555e23a753d2d8bcdf1a2682ccae687ed7356288b6cb9ee2a1)))))))))
(br 151
(br 165
(br 122
(pk 7 19 0x1bc0ae36573282d3d3b4789a8e4a8898ead48c566f60add1e886845fa79be244f2bbbe63adf488b93882aad5c25747ba7155a51b0b4adbab78d1ab1ad79aee5139fbdd7c5da76a3b5c9e95af92b3f4cc423133b4fee79)
(br 119
(pk 9 26 0x9819a4e9faa3ce6bb6b9d5a594ea32c6efc8dfac0e81ccda49c6fb6ca75baf10738addaf31d1ec116d65bc019f637d6246516a7ebb1d9b5d334a83aefaa8fa1ccd51e99b5eb6aaa25a1ba66f4f43af588ea8fe2ffa83a4669838d7481c2c7f7b0ad3f1ace5af1391aa71372addedd7d350778afefe46c721543819085543bf4fa4cb3e1b7883af6d503d4e113f8156b3e908b22d108fb34e838e7b6634aa87666ab9356eba88da456168d4f41df5e3b6154264f425aa221d8d089fda4d21fb28f63febc172f844ae9f83f3985fd5dc9c75d128f2327f6e5bbd8951f819ca8f4dc4eb7469c48c45e20983704f2fa0ed37237896f7ff47b7d1d02c57f11cd7e4547fdd0b473136a83f50e6231346b937ba7070b674e2dd1ba3f4dd6e9d04f884faed901626e5f40fba3e939b97f2726eb6076d94869d0492d7c43a05417d48f6c036ba8e426d84fea95a19bd334789c735883baa8d70816eb354b4065b995c275eb884ac1d07ee52ff5cd6039fb74db0e4f704bfea8f1ae1cde9d80d12f10e96c841d75d504e7ef60fa1)
(pk 8 28 0xfa9f9188a87335b735cb4b6d52b287c5a43fa32de0ed645b83c6996b55076db2d0d3d72a66e4275383f1ff5e0e074fd7631164aefc3501fa77413d703d21b6e74a12d81b555aa352780ce41c1def83aca310b0fe260b7d055ca5711ceb757e0f1b23607f50d53a0e0b0e7d495a127e5d1d5133f0785083dd91d3283a3662029683aebcadb6a9d5e4bfe971478622667f1cefebf271421f81eb159036956e80d1ed513b4a372f8a126508eaaa8f0741e1fbc52f82c1dd5aa4627c13943a4215c8d37a513a751e72218d)))
(br 98
(pk 6 24 0x11a667883cde0efb1949deb03cf61d017befaf12efca9b80793f644d351544e367218ab5bf1185a7b2daaa35397341ef20fefb2da2aefd3aab3fd7a851ab7)
(pk 9 34 0x231cddf1a8df7db04d55bea74fa7a14e8086bb577ab67b6caa72cd7c03d25080cf72785a2d824646d9438398726751d0e51152d69765c3d44d6d9d4c8acca5989d7cc71cc6a97cb3f439a37e2039944edb2bb1a8fe0bafed45b0a9ba6e82c38259f8af83eee156d0d7c4c8d760d27ba4128d5820a9150587409596dc232da7e8d52a3da46543d414e522c6cc4ae01de5998fdcab12bcdbc329a6f78b84d32da245517576ed072789a8fa47b0e89f51177ebec13c425028e50d4357d3ad7f771febe5dd5ac5267c29509427d7d6d0d8354aacabe876def708e81b074aa2d876aa26e63df0c4986f7d63025311be6a26bf788aae17295d94310b2be4dd3fa9d48c0b7b898d83fa544d13175779a6e151d7622edd29bad6bab6137bbec11be051ec394d27825327bebc460e27ebc628b5f815c803f5e8c568b02a5f115fa7badc65a4e5428f01e624211beba8b6474e4736d4ded51b7af0df071aac96da182caed5348e8ad6e399c83dec460a03f74068d2ec5783c066b6cf397d4fcb71582094e28f79)))
(br 143
(br 156
(pk 9 32 0x18863df232592fc6c975f768749631dfcbd14e246af9ab286f8d87eaf991195f659e865634ec6df6da1b7d7faabdf2a8655f0cc6ea70d59fcb27b1b078ca9e18bdc2660b2a76534ae4f1543a0612f8ecfd86db7f9c81e953ddcd236327a365b99863320a2d115b94ce43a967f05826e4e7e6573cb3e997fb6c8c9ec68b424be17991fd82e75d81e713dcae530eabe1a2795f96670594dfe0506898b867e92d5c8fe05cb3387e584e250d5d0cd1df6aab5e89287be9f83f8d994718a4fcefc6c163fa5912595411a113b6af147bb5f6fad851b456da25afaf863330cade1a5b22bdc250fb3f2663574ccbf8184d02a7aec260f31a3318ba24aed7c7f13dcb9a1f9ef2e31bd6ecb5515e2bb7d8356e32fb5f4b81e1ddaf01a7814a6ff3dccadb18e90ee0d6593cf7952fe0f5d82579)
(br 152
(pk 8 27 0x799b9651b2fe35dc1637b1d3358b94f71fc27bf822623a0ff1b2340948acac5ca7b8696c17a113d8d3dd42e2d22c83b489a0b0fc12bcdf9feae3ec6c982e1d188994d3ca173f513c1e0295ce33f0252c81dec4d0591b2ebb0bb048d2f6bd7f054731a95ebe02537cbe0bbc88ddfda4753d1667e0283b1d0be8a15fe7fe25fc773d7e2c10fd8d1a8dcb82e095f7a81ff88b27707942bfa5d1bce0e83a2250f08fe9e9437952565dca8f01e9e1734c7083dbdd90d3fa221fb9daa8f0189b1a4aadaec01c6c6c0e0b4ba7ef64877fafcb)
(br 165
(br 119
(pk 9 23 0xfafa8d969a82a729b82c0eb74be3f82e7510c8d825e7609c4c6173eb9c86e7283711a1e5f1fc1afd69db2632eb96ba06bf4b564154c68afd4eaece669509cd1c3345d1b69a0d6fea19f81d3f1f9372ba1ce5d53f3783f2734cbadd3a5896f5d3980fe7eb23d9cc2c26a7e11aea5a83f07e7dc1e0d622d27127d7542551f71d982f19cd7643f34d4434eb9c1612bbf107e588b53a7b0b99bae0fcfb9086aeb9a0785d76bdb316b4e169660dc789f79f9aeb6616ed90b70c7ae7e07b0c2e8f46b5086e9a8374eaef5422d246d433d85c5b35d5dbc4e6285a4eccd38751b5ed9afe2d6d9574b67ca3595d1f8739ffde278463431e361d6505a8586e55bf39dc9574dd72d6d9637debb2d994bf8eb5e72e94430b65a73ee74e36ec85bfa125b8747e01f38fa2e1281269dceb71fc770fd8e351845ae112bb5ea392a061d048fd5a812a379cc60f25c061d72c6c71c5d7646baf6422078253a83bd505a44d6e539da725eb505ae38b9cafbdcf5d255ca1263fdbf)
(br 120
(pk 8 29 0x5277544ee56197f0f5b64eee10df591c4b23de9ba9807d9044fec35da8ed7a6f7ef13c4562f2ba746a34f3f6bd372fcb7e91a0ec66546a3bef686c35f8ba45af23468e3aa6b4dc657b7299d1e37a78a74f53b3af9cec91ccc3f01cca6f6bc57df75a75b857e99a7ab60b0177d379a85e5501f7d333ad0d8fe1dc9c152bafd2fa6ee105a247422aca2f7886a4c1d0b4be1a9fc4e75b84ae99b5e11b7b84eebf311af0bb7bc416998d425)
(pk 9 32 0x32805ef8d7f5cb8df255ac1dfa77c26fe09497359d6d551cce094ca876f7018efdfcc4267d1d4a8fb98c39f5c962e5e9a1dc884f7f1c7546b4ecce032da7a22890ed4e5fce3ce5ffc47b652565e847886a4efe3b9fb917f8b44e4d6a1d9d6e13f76aaecd5310b75d94037d5b35684aa8984ade589ac4f2ae143b61b952e896ad088b9d337ee677880cca5bea3ddf9766b7dd2088e9a444d22ed75bdfd7609406f20886a911ddbc1ea543a37dcb7f35b8586f1764bf98a660967e79c107f13bf88a66c60b4b83d17dd76b7f11893f0ffced784704b08e6c65b4dceebf7505f48f26b095a68b209cef7f7526b4d34bfbc83c0ef7f32bc96c6f875d53d29bc462a14f3e8c582d78a77ee02f544aaa69a0905cfe269e994cebb461621f7027ed0afc773aeabf71ee3190d121f77b11b59e45c17c13393c254f5ce225b4b80cca9f83bed9738ebc40fe68a1285667e7b2780c59e7755fb19ee976904a3f1657f0096a76f47beb49c73d92b2fbad1599d7609619d9027e8e9a553988070940a0a8e6b7138bfab04ae2b44b84ec9fd8edd6b43534efa33be9e1de5cc7422e6a910fdcef18d)))
(pk 8 22 0x7dbfabe579f8747d26725e39ff1fd7607919f69eaeafc7bc68a5fde4f706fbd93c444f48d37f03c4c5ce518c9efe3d77e3f3288ddf267afe88eaa61cb862272d13c4d7bc1aa7ddeeb4b339cecdfceb32b78ca0b130b53f1a939104f1a6ef8e5982ffcf8e0e87f2799ab8de3507574260aff1befc16b71b3b4f63188990595e36595d9624c260b8a46eaa1ca365754fcf73cb4976ed397da7e22efb4d7cff391dc5c25))))
(br 145
(pk 9 35 0x729612f8ef3f31c6f81aacb78ad2f2cf708c793f277f9aa69d3347bedaee54abb2bb814b3c6c3bf8771382a03bcfdbefeff72a766a0d509155dcae624fc0996b67cdf92c8e286ffba4b18e46d432c9bab92f81dacaee4bbf22a2709ee9f21a13e37fa3c746f46c2342572d99a46e591547b95fe3f3c463911748aa432bb1a3cbfe53345f14274f43a9e1bcc70cc574cf7f9391beaa95c6a9646ffc2525c6833ce2721faea4b25f57125bae082118bc46a06a12128e742650e9625d78bf76198aaa7b9ecce5081a369713eff2c46e5965ff7e15e12c68628d990258bce0d7d81acb4ef3a356e2eaeebf1974ccdfa5b1789d1b48589f76d4252c2e9a2bb4bf80fb3b14a96c96242aea6ed7c6436a9c25132c658615fc84a4f3bfaa66fd1632cb43abb9f65cd57204b7e10a3178b8420f)
(br 177
(pk 5 15 0x4df9e07aec645e2631395fc4e1fa351a851b)
(br 119
(pk 9 24 0x3ec2d94f075337b7683b7efbcbf85dc84eb5d7b9c463f110e5181a36a10f77fba5fc581a7517a5f0ea5d77fac131c152bbee34e7133e76ad1c030e86cd25b07fcae7afe23ecba6bb6aac8e6f3ce83a4703eb9ce598d1100c0fae018fdcf5dbd67648e8f3b2f5dfcd2a1220bdcdd7650ee0b4b995eb8d85b69231a08b2aba8de7db1a451f5efea16a8060f35f6cbc55d2feb666508c6df78cbce118d3d6f7b63ee96a074691d47dfcd34a3a7ed85dce261febc37c23952b46dfd869ed5172d1cf5b968e9d355a9d98d5e7edbc41d46a3d0766b7889fef05dcabf9eb6a9ada49ef75d3551a1758b5d0764f87616877174a9647b2b3941d9ad5d78a2a13abadbbf1aa2e0be1b95b6066534d1ae5a32adda75fb55b7cd3489fae445bc6b951e22ecf397f751a9eb652fe0601ad9ec5b1d7292f1f1b0b648eba271be4fecb)
(pk 8 32 0x37d5d0b8bfa796c16bf348fd1a04d0783f03d642e39ac467e7bc9cf9d554fb1a46ff80f05adcb39ecabb0ee628cf1220bea9afdd35f1e2caaa468d272379c1591d751ee7609c515f24c0e1f8e71604e0d79d2e1f95c3a35bbf409170e9ce56ecb545bbf09f6c7f05cb23629f7fc1ac138aeef98d9af3c8fe8b469c81e6437c563c6591a2e0e97e79663246ff11ed9c81ef92f3489c65af7291a3b8df178d5fe2715fd96976bb55f63b311d99c3bb4ed7f3c39859a4fe34a3db1e62c7b6534c53eb91ed76b6c13881ee7eaa1))))))))
(br 97
(br 111
(br 155
(br 122
(pk 7 23 0x1cbfc720d1a86bf47f187a867ac56c72ae75d2378badcff7b94b3f0bba7c28586a70c6ad6bf72d8cf4a91ba438721dd6875baff2bcbe148757a2c0afa555caef0e8afff8d6e81b775b8e56ed74fc1abb814fe34fa41657428c26996fbef9)
(br 102
(pk 9 26 0x4d931bd4ba9acae715dadadd2e1c29e968b76f975f5d8525a050746d39499da7169644190c8f23a5cbbbbc850af69dbcd6535f588df7e29571c36e0e8c7c0893296eb0c7f2f75a0a95ebf107a976ae70db8e8533d4bbe918a70ea950ba48f0ebea6396bba6c3a4c47a4d6a6846414864cce752d8a29ff033d6c9bfdbad0d14d697efe47a28183ae5c9a90c3a34e97452373467a6ea57f6e95dfebbda53c4ddf936e12f5d8147593d4b9d65f2dfe5dfd42d1782a37dba57fabfd2e139bfa6b1baff2f4fa5f0545fdfcb31f4bf0d5552f21a35a5a5567c3baa920dd191eea8d69fcbbc533d4be3fe93a9bca68e8e2af2a04e55a71f6697c53d6aee75e9b0ce6e911d146f33d764a80d8c5ebc7299b686451d6e8bf5fcbfff6e8152cce8aaf4d95c821d4f173e8b69e99c3a5c6f8a850a7be061077552b905fec7218b32e03b23950a7be972a8d7b67f85c5542a291c5b2260c78b6ff4b63b4b8cf05fbefa4cfb6e113f81797d417bb7db90b6fad85c14baefdd5b7ba75d0c2ee5adbdd06d5ab6c93e4103697390ba6dd5b7d9338f7b9a75954516dbc37abe3e5297454d9301b464376e4ef39aad5d6d20603a937b1d96d2181b6d91ef33ab56b7b)
(br 98
(pk 8 28 0x77c1b6db18157e5ef3dc3e0f97be404356ade695dc5e7222b236c552a734d770fa9167742a95dcb18a5ba7fef921f341dd22ce09b7f26a0ecbe390bce7fd1e9fb75b6bf631ccfc28efff87d822f3d8e41585077f87fe9679fe2e96f8ebbcb347a09e1d47786e721f356086a5505dccfefe1b9cb050aa683f3f3dd4edd0bfe4f94bdb3ee91fcd3470859de8f6f694abf7155f25797c5b27edd6d9a8fe57278e9335c6b7d42b7966c11787fb5a6bab9771727e553d83a1b05f4db9fe6ea218f79ee851a9c48a9bd86767fdaf2d3f478f722d3dff364be6a29b6ae27f2d1e0ab6edc1be8bb77fe32fdc86f0741bb768e4f5dce53705438ede2ca9a51e2bfce76cffbbcff4ffe4f6577e8af1726187ae0da397)
(pk 8 27 0x3ad42cfaee59452785c52461f14cf8dd5211cbf019049ea47c954619f5f27e97498a8476eec24f83fd45ead56ed64b9f88fb229e77b39a4f80ded5c2574a6d5e42276541d77df12b10c5531d86f9315686fbd8d82fdceb70ac51e7110eb8bd2e4ba7ba92e6abb2c2a3b63b0ea7e6772515fdf2cf21dbd8196c90b3d0ad5ef4b85769fa3d8eda1874b653d77c43cd3499e27e15c315bc951df0351d765b223bedfea46ffdc59b1608f76e57e3d7ee495278eafb52f65726b47bd2b170a3d6c9f454f40a3de0f46fb5dd475edbfc75a318e8a8259e1d077ee573774b1d930985b855297296281b0776c99c7bc5b570761b9d8ec8829451f16d1bb20e576961a3d7b1ac3e16a385d827163b0ea7aef8fef7))))
(br 141
(pk 7 23 0x52477f19e5283bcec6bf72b75b6e1058f7a6588e144fea23292f2148c7e8f36fe47b84a0838e5d1e3118b5ffbf9df37c3f455dd3d752584a0b16c5e857b97ffbd16e147b74981fcb032583f8e343be1bf2ebc7708353d5dc3a585cc68cdd8d059ec7bc9b6cb6c5b360e83bf68f13691914a3bb)
(br 156
(pk 6 19 0x25fbe5fe5b48fe0ea5f6c8efe9516b84dbd221297fcd85b9b0b25efcbfa790af74f40d0fa7efb5fdd92c25)
(br 143
(pk 8 33 0xab20ebf1d6be955b237cb3f47f0fceb3d0843d059a718f63a75851a882d64ac7a7e1155dd7d6cfa592657c2f82d71ef9cbf2be854f094037b91a9751d2f8d53f0e82dc4e52a703d5934ff4aaf3b1dfe586080c1296d0b2d1a8271ff17f0e210fc5e5fc984c257d328a5fcf60b16a280ab3b625f38a6e0305cb3d96cc702cc74b7387ed70edb12cbc2f7602932fc25450bcd774608ac6ab7554721646df8427f9601f50fdf6db636d40a756bd7f77cde729fa5f3216c59f)
(pk 9 27 0x10a5b16cb5b3d7f04a8d77c3ff09f40cbfdd39564e5d74fc854aa2c4caf7348d212d91f7764468b61e546aea8511c7676df5ec9588642f343ef7faf821afb79ae0b2c0252133a14ae2b0b522abfb94472bd6e0507a8b764f76bcb638f3185245659192a16b7428b495c63865495033ee3d9be4ac433b20f7f2fe46f0b745c173de694f4b60b4b8746a856bc9e4234ac314973792c84bebed71ec1fe327889ca10cb6854eb6d8242a3ff02e1c9eff094ff1471f11dc71b2533efe1d0767a5ba304a579ef18f783e4ecbfa522bc7bcc7179482c3ae1230dee1c63de521c5c4652e11f8db5b3ac820e0942fae4b8fea9c3e0b87c8dae7fcb874f669b8c160d4f50a230953cc647cb98d185c12c525f04ef93a8b3de77f187e6f290f7c551cefe92361d8746a6331a0bb210dfe98d144378bbf98c7b1fb38af3796cf6e14f3745cd9e8c0e12d7c28e1d1afb8d2e7c5de69adebec139451ef1a85c095182dae427f96cf6f727360efbcb3abda21d7cd21296c7dc7bc7bd73dce58d58a3df69dbb)))))
(br 117
(br 91
(pk 7 22 0xbf21688bf89d1970984af63903098284f5ef9192bfd41444e143f72bb2fdd1e9b7bafb860ca2ae51fb3dc62bbadc169b8ad1ee56bb5e078078ff57b389d704bf32517b95d0637870190bf73e5b)
(br 104
(pk 8 29 0x2582c8447e6cdbff7ca749845e62d2b83a867e8afefe734743f2fed6132727e0c142476c0a8ba201dcb7d6bcd3b9a1fac422ce4107a1bc5365efe0950ab107aa14f499b66f84fc44bdfc3f7b15fd6946d9aa0f89dfe0f506057d277f74f451ee6905e2bf0fcfb80cd5e527c3f08fd5289d4211e5f52914593fda3ee75be844740eaf339df5b2147e3916fbec72fc345b38e065707e1152ddd093e96572da2cb18771ba246e0dca7d34c5e1f90b7f7ee5ef33ad68fb964ae2d7b394231be694baa36e8be93af825d0afa46ff4452dfc14843670bc7cfbe20f815c4059b5fbaa0c0f5f6588aa6cb20f542831689d7e717534d6d8752dab161fb9a0372a98a35f52a7d1e5358a37f64f99)
(pk 9 34 0x3f447ddd92884af31bd6cae3dee17ee03f9f27d7e07c2f2aed36f33b52b4459513de4f968d7d92ca7c4e45d185074780eca6bb242ada8ee103c0c6b516f00d5c33ff703e35a889caffadb185a1bb22b2bbf747a543f7b79cecdb51192bd76ed14e57686fddd91851e6f3940e3647a7d2c1c1d4aa5b85acae7293195da3685094a1235f04e7dc4593a991efd71bdee11dd41c5e7bbfdaf164e5fa7bbd8afcb3dcc229fc8b2e21ee15fe717c9eea1db7ee196f167cdd909c1c59961289dd7e8d28de62b1077545175a1d2609c2eb84ff7295afe650dc9ddb863d928a15ac555f93e7f09abe65caa16aac6fe1ac237f1308f3b72b5cbf95fe529a0cafd135e762ff447e15ecdb036abcd42ce02542d7c061dfb2be2cabe7d428fa2195e893b3de7ba3c76b7f64a5327340dcab10f74af3c304dcaa38fbb84b3caf2b88d7d1eb17eefa3f1cab2db7579a8ac51bd76abee5ddf)))
(br 119
(br 107
(pk 8 29 0x3ce0d3d51caf4511dd376875cd1127b5e2f012be4eb96698bceae4af458543b01dbb2b700f1c7686976f6d40dbf2bd3d851bc744f37f500fcc7d83c46bf6f01fba4af4e1684a2081e4bf5b7a1a233c05cb4b94b5e2380b97ba29a275b704a6bdba72a3f780ffb7b142031afd2840f4ba2509052d7e7ddfb97f624ec75f27b6bde22e429140c1481c1bd807e2a3bb31b075230a111fa849ef305d1147a825174522bdbc59410a91be8441cb095e62f28dbc780607bb2b711dda6525947033795c129db6efdc52ca2380ffba28ae98ca443503ce3ba6fdc6f8b47da196b1788b8cf6bc5e8d82ef61c37a5a10df61f672b440b07a3daf7d16bc5cbb60d744381e8d8750b7f)
(br 104
(br 166
(pk 8 23 0xde210722a415fa5c1e8b483fac6db1f63634ea4c66f398d6ed6bb8c1ebea5dacc7423cd154862d0ffa70de5e8a06358b83e47a4dabb403171be1f88d283e4f41a2ca4a10b89a75aef74d828dc69cd8816ade638dcb31872dfda2d0fc232f6c35e35299c7ddda962d457ba2274844769711636dbeafce3f348345e50832c2fda93c8d7eaab9a9d6abed63767d7298e589d768a22b1190f9171bd79cafaa2c68a4c38884b4d30e3539a20b55456e68e596f6320fb9ae9a5bed19b676a16fd0b5151eddafbc62fe152c3a22e12cc641ddf58ebc71289a71bbec16867b73438c6aec4e16b79ed82e6e6b43a1416d78d6364e914b56306237cd319f7273e0fafd62964552edb630baec4df1)
(pk 9 27 0x176d7945af3871afebb2ed4516974436b73497cad3b6b112dad16d789aaab11172978db5dbed1a5021969b13afd6c1ab72bb48ca95452e1605e3eed5555bdafdab9a36f8c95ca9690cc64c12a84af0617012c50de53449f5fd891b462a8de128dffbaaab637dd93f42322ff1bd21777f5b26114869be69fb8b88d0bbb52e881e96d3e9d6d46fb4d8b6d15e34a37a865c0bb79fb9ab48cebc4b8de509c50a96434d836c777ca5276909e5c735394a1a351174a1745556bca2bf89e364be68574b8dce92195e4da5afe887e4b85dc89c6fb6dcd4fb9718c8355fa5b9b1b836b0e4da883f43e8ab6bba2a3bf74bbad5544c642e1f8adca5e1ce550a97e48d235c8421fe9296ec73cd1c78521471cd4bcbbf10d60c46d1798ac1d6cdb25dd87cae9b7dbeb18ca0e7cb649b42a7c6a324be97c84297add10c956cc6c37d12dc50308ed2a5d2577345a2f5fd3ed78aaaaa2b1dba68333a365fe5c65dae54f5c953bc38d6a22f0e8fbc2b617b))
(br 98
(pk 7 21 0x2dbc514a68cfeca5c7663695591350a2de90e8d225dafbeb17987789cb54b22e0f34f176b236b21d03d7685876698f05edc4b9111b9b2d89d3ea2fbdba2247154727bf726309bad3426c33b16ed6f34ecb2e6b55ec5be5)
(br 162
(pk 3 3 0x6b7b0e3df5)
(br 100
(br 101
(pk 0 0 0x0)
(br 86
(pk 7 25 0x2fc392a33d0edad1e9de7589cb0be8a6fc4c7c45544eb6aafcb5e297ea5163847175d8fdd2a19f1ebbbef15416d51a9bd3d0f3621636598df6f10f9183c97a522daa52bb11d0607a6f0c8f5b)
(br 76
(pk 1 0 0x6f)
(br 96
(pk 8 23 0x354d561ac2e993db096c585493f0a1f7a203abbf5af326f55f789cd59f759476109ca617e8d52f16152f107a8a274fa6e37e31fe0c3cf56b57647bc9e3eed8475f4d64d863c3f6a8d7b0bad585447bd0a7687a4b734599b63511ef38e3e4b9f71d69e6eddc1de62a673618f5ad9df1a7da297d975a329742aeefb0df1a51a52d97b181e46c430df1a53d347dc764f3eb4eb42c681b2da7f9a419ab36857da281f5a8df1e07daa531a1f9cd2b56a9f03d1ea56b0594e0c72fb9068c94875ba2f3cc3b1e383bceb6778fe46b4298ef5b309d612dbe57978d1d93b67c7dd362f01e8cbc6b9afb50dc172afdc61)
(pk 8 25 0x1441dba4193d36ad5d9769457e29834d93cc577419ea447a9f30e8ca5c8c964e2f20cbbcd81e8db9143b7e13f68a2a5d63a6f9877b223f38b453e11c239ef767431f0fc8fe98a5d6287da3ce0c3a8d9185d161e8ac8320d489aaf4b8eb4f78f51bd9dac274b12d371e56bba43b6f2f7befcc79877584edb637d45a5f52ee7dc9e4da5bed3e3a46b65d4baa1481f834bb5b747dd87d6140ff55ad41a3cde4c51f37648c272f6ab6cc54a24f93e86752688f183b2fad8f3290ef14e9d7e96c0963ca3ba04aa227961543e6396dbbd90fc09755b614872da0e7c6abadb65b5ad42d6b2b1a1bc37f7)))))
(br 120
(br 84
(pk 0 0 0x0)
(br 156
(pk 0 0 0x0)
(br 190
(pk 1 0 0x3)
(br 99
(pk 7 26 0x9e99e9e95c71e54647db0b6797e6f8ac5b2f2fe5f6da3c5fa9dd20fc635a18a275bf8d60a8ec0eae2b1fddf1975bc20b09ec1ac4455d637dea9f6da5f0595d77076e8ac252365dfba8e9d8c203)
(pk 9 26 0xe4f5dcc55a19a6b9a33c3f13ac5169671c21032b8ac645edd27b086094a44da42bec9666c9706638bbe592f74eccba6f5381d667dbb827368a7d69a0cd3bc52f3ac11559f2700cdb2b2ee1c4e8c45973f83e975395e262b4364b07cb5b7376d974ddb3e4546f89ba547bdb643f6d8df47a748de33d276e9e316c697ea1fd5c9f234b31d8b4b0dcb341ba2a5f4daee09fab185abad5dc5946db3865c39f63c972d818e2ebba2a71311074362700f1f51d67bd693d97d06e9b5dd041fc7127ea97da18a9faa5e598a89abbcdc2dfd57a26d9321ad4a2b1bc5b678a2934ef2a76da6c7f5dd4d13d8b1e4533daa3ee75d0d6221bdd072bda18ac7f236dbbeb277c0c5ef972f8d05807196ef080fc2d577d6c23d4592d9c70312dc71be0196c7f35ba98f4464592f3acea2c2e46a4a2833843a6e325727a140f77094e6934def31c0d8ac7f19458bd2e4f1afdd3b05a42fd8d4589d3a59636187e3288607b849ff10b76c160345d37e17fd470f59f20cfe35edb616d48bdd4795e7a2b63b5dc8a5e25bad4fe213cbe97e5)))))
(br 94
(pk 9 33 0x2c4eb5ac57f34ce35a098ab431be535e61d69d36096a35d190c391ef52326c2be89ef4ea7c96df7459c707fe23db37d1b307792fa73c52d44472aef8e32129bbca3906cd57569845aaa24e358b5da9b5de3de9ba5cdd592b89f6b2a0a658b2da96c81b07723250de548c4e26967adc0cc747971f16905f1e881e2db3d3b3787bdf60651fa1add53b3df7ef30a2067bcdeb3c4e07961ef8d6b480f0f787f115e4db4d1a271adcd79b0df77e03b4ed16034b507e974dbc52f748d6be81cf79bb1eb05c70f78d60301d5f2ab19b7d3512fbaea01b8e8b268a41c075ff5395741ffa1e97f2d086e6bcdf7ad90d30e0357162dff25895ac433388e71c6b2961a5471c0c579a6b19ac0f1846a71cce9da8f62bb3de2338e69cfa6f82d21b6a0f485f6f9a5171a715e7345e3b62431c9a6d69eb94a1b95f2ab18f20c221c7dd2e112be88d40f059e336a3be51ed24c9e8981b56a2697eb22751d80edca59e535f623b843abb93d222b5b)
(br 85
(pk 1 0 0x1c7)
(br 99
(pk 3 4 0x3ec6a0d0aed)
(br 155
(br 125
(pk 0 0 0x0)
(br 190
(pk 0 0 0x0)
(br 208
(pk 0 0 0x0)
(br 86
(pk 6 23 0x23e7a3fa5e343b2a4d93468752f2a37d36b147b6c4c4d9b827f54bc6cb0592aae06cc75dc0e1283a67add15f26f)
(br 102
(br 105
(pk 5 10 0xaef3033593c3a5ba72d907df45a2bec52fa8746bdd)
(br 61
(pk 7 20 0x1d32da2a5c4e726709516411be27b15428d3dfa6e574bcaa3c4f52a11b7ad9cb4e16da737c853de9703f4cae8bc209e58364b8d3f5268bc0f905a73948647c18e6594db818e1e556eeca6ee45eb1ed09d4d0252dd1cd8129d49eef)
(pk 9 24 0xe6bb22f0b52eeca1d9195ff49ff316d2ef3138256e95e9ecaa3dbab22695c12a592a1c3eb747812f574ec41f753149f5880d16218b6623b625a6cb6577fd45e9c0e588f88e1d06f0e37c154dc3abb969101a5c9652fbe1db6caf2f81aa527bd445b69de02180d0a9713a43069ec43eb725a868d392d44d768bfa81a064bc100e5dd36f27a74e76f96df950198aa06e9de1d2c6ee03b5343b206b65780ec76b7d893fd30e43cd92bd3b6d66072c96c5e2d81ddeeb1cb75f7a35a378193de980ec2237a95b451be6c2dbbd1fb09868aef91ad8322cd83e964d1ef2b8df74e01a315f77b6d611ca54b64576888072ab104a1cfa4d4dcae0fb7e5c5e486550880d1774eb6e58a5514ae97e9c75b14d95d1edb0757b8e23df7aefb12ee8bba03b1f72d9f505b667877ddb65741a5ce4db734af1be83e14522469b479303a45b65351e9b177dd7c75f82d55678ebb85f0ecf8f061c8a8c0e9615374fe7d41b94bb781c3ff7cc743b234b8bf6a3a76f33c2377acf)))
(pk 0 0 0x0))))))
(pk 8 32 0x750301dc237dc2679671e852308fd6b54af47a63e93acb6722d97b613849bf369429193ee5eac76978a4f91136a6b153c5ca75963a428f787ed54ba740768f1f70ef340ecd88a8421cf8e7deaaa8fa5f09e5c69f09d718d5ea7f2c92e73b638ab8a44c0d965a5cab72c833247ba97ca9a4a9d6cae97c3ae10323c8c756b0192bc235adbb250c67a06e03b1f72c88ed51bee45b64aac4d6db2851088f3e2b5bcb6f052d6d3364d9bc658daad29bbad2d9030e921f5138b88c0943a43da8b65954e69ac6bf2b9064d829720da63faee322b27fa84cc1592f254b69eb95b74a5782f1f7d72b852f17744b4b94b3d6325df8c92fbadab6c979b26cfe63ca81d3edb78aee464e1d2bd153e3471cc3f10786ab1f9)))))))))))
(br 125
(pk 7 36 0xbf11393dde7f2bf88dc2b9b74bb18cf27b6dd44d5fa32dc5c4515e645885e61d50859efcebf97f7b765c25930f4d13491cd94587feb1338986f4b9a1b9bee90cd3a76367b750fafc4ce53d1178b6de68550cb2db5ee53354a9f)
(br 120
(br 107
(pk 8 22 0x27563f41645322b01bfd2e9f7e378720ce6d8b04e28a0e449db5a10bef511a09064190e19f62c85266695c5321519626689b0c5c164a84a3f874277fdb3df4de414583a5d628fa822b0a97074f211f28c0c1edf46a666a158ecef8e95cc51f2c1717f17967dea57dd0dd832696211857e0edb751fff6fe5e4e94c16a7bb45e571affd1a2c2365699ecb11700c8f52650fe29fe8b1098ebb8141cae2fc12170cb1232788eab7f0882545264298d127619313a8e994f68a23af)
(br 99
(pk 6 26 0x52e6b4afc2e032c94cae954ec615d8cf112788c858c7ca26fb679a7b4a31ef113d1bfe3231)
(br 182
(pk 3 5 0x106d7b2b793dcaf9)
(br 79
(pk 5 22 0x8ba9febe4aebb91bb5a1ac45f452c3f084de52d31aff5f9c71abc4f666afe67)
(pk 9 26 0x3faa6b3193fca4222efa5c9f520eac9552f27d6c672317d1214e521d0c33d1b17f847bd56c212da5cb29b5ddf223db857f930e6e3109ac073e594b98d19ab161fac5fede511f34e055dc562f7cb5e42239b70657334829b38eb1138f00b9fea37910fd629731c4cb2bb95c1daf17e08a33e2f23631329a3dfe1197bf88c4daa41d267686e9a13ef84efe1d3280c9e1fd102571c266a2778afccd17042de38f5235f8430a533353b21794d50305d9cae119727eb9aa21d87ecaf929a29734d4ddba764cf17a54065b279aa426eafe4c9f34d28e3f0193ec48b60aff1e0259fe542c5188060f94df6285c215229e53389f29453796d3aca8c152ba5d774aa6e2f33536dd58f4dd5f4b2570b87e9ba54528dcd16d9c04bd40d89a832b948149bfb6247ed8d0d051e97c4777db69b95d7702ea84737dba27ae116f552ed0e28846575bbe851be8f19e314a9782f2c076b4b10bb536bbcf8a5ee883153ed8adb9a77e3ce12175a75846142ecadd3d931aa194bd8d0745ca312795e33d0b143f45b4a6ee6b752b7e428472ebf4b2b8bd3bdb54285d3e951318b4d119edd27dfc17ff8d)))))
(br 151
(pk 0 0 0x0)
(br 98
(pk 0 0 0x0)
(br 82
(pk 0 0 0x0)
(br 122
(br 107
(pk 9 25 0x5fe92d42166580f65a14e465b64208fd1fce20df92671c23df9f5adca41b952ec54caeba873aafdfe356bc3166e192c8332177b25a7a6993c6ae5479c5af3dc586b143fa5a0db5f94b9ddb83bc5b3ca4e82a5684b7e9c83ec9ae857653a4174e1d4f3e56e2999bf06a2c1fe0c1bd5f621b9dbe41a2e13c6217961c531555397f41fcc75e41899072c8376a911df6d78759483757b1962a33a97e1ac3d1701d8381dc46f2237fee206e2e414f4e25788f7ca116b8e25f41c1167c6597e1a105675edb038b629ba53852143105d4e85e20df90c49d275beed7b587f4afc90b55789f23a652abf43fdf9af0d1ad2bd496317b09c55dd19f214dbc9e7b312cc44cd45afc1c7bea669423525745ba83829d3d0a8319fda4ef328b8d7f66a89a54a117ef85a85fa35d05b68596279185c743f96e8df22a9422a9befc1a9ea2c3a1bff43539966216bfd2dec3522378b5f4613da162d1)
(pk 9 29 0x12c9b90d5d1be4170b5429cdfd1391bc5b509fc93bd70b7a9ad8609a9a7618ba8989c825852a1d8ada943a4c76e579d8c5b569765c2410734ed7233596cb9bf4729ddd8ea37dc3a9834823519dad147f18aee5702a6c7c18870b3e8c450dde6f744616af707dc987c8db5209acdab9ff349d98af635e841a410b5f9027f506598fec3ed8c57ca589dff7f4427af334328755d4a89b55ae2eff766cb196c419e865989dbb528ee92d437e3918cec5fbaabc076277d6c24134e3431eeb5fb6286fea352baee63a6e0b194ed2ad21d0d7775e35a85ee2335863af287ec6457e946beff8fba1f916284372fa0f46f0757495315d8e3b5c99c3626bb38f7b565864cf0d5a4aea135a76bb8cbdc3175dd3eaeccec3196d93922a3de0b6c577452f875b0c69aefbfe2765bb5354fb45a52efc0d1fd7e96eb555750c43a25608ca54a68c3fb9f22d8aa630f5d770594cbde8f4611e78daaa265ea355ad3ff499c6b69e68478fec6bfb4f366c5197ba5))
(pk 8 34 0x8c23a903ba83cb17a57da9148fdaa37e189bef74c53ed27a5a359f725eb94be21bfd3452294966fa927498d7b3c96ca18f88b47dd191c11cb535dce23a2305e5bc4656f38907e44ee5ed9776316a55d36bc18d7969778b6d644aa3e50e5accd09aa5e25a9fee3594de2658f1d5bc8817a16b83a88bdeedd274972d023a50f49bfd4867df3b42a32ca3f6b944b530febefe45b2ed636b82d6ed9ee525e5b0e1465db08e5f8ba6852b73282dd68ac7f1851fee29833ebe474fa521732119c732a961516ec863456e96172f12cc774d710b2ede0fd40daf))))))))))
(br 196
(pk 0 0 0x0)
(br 100
(br 119
(br 151
(br 117
(pk 9 29 0x7d85214590f82d3d721d0ab6ef347cb2884a02edce58ec12aef0639418367d0d3eccd2426eeff774e56befcb7025f86fd7fd8d8e56e7f2fd5c4bf120b5bb92afde6094552b80434ac54e355b81f9673416d53a0d0101eaf39496083f44a22d447769f49b96e58d41a3f99416c16d57e9d7d8b5260c97afea5fcfabf999d64de5f1af069d62d74cae5976adf9a3c4d2a2daeee4a036095d2abb4cde62ac49558a9eadc161c89755f874ae26e511d76db788ad640f6da0dc69fa8d44dba72575fc735391273214fb96ede37d14e96ed615d7f175b6f189bb14a7311d06fae51ef398f964b5fa0db3c82f111cde06dbaaaaeefaea1d0241f6915da9d5dc8272bf328cbca26ebbdb29b45014a9c933ac277f195ad6e6d94dd6ebf0b43b3ac186c8365f9132ce55c57350e2ed647303d10de2021dc07f890447396b9121c7e0142c50f8d6ae07e0f4e8eaef82217aaffec3a87bf4ed2ac14295c5d7897ea2e6cb010a4aaa275967e9f76c07b70e96d2a30a660b2cf281fec0c5716c3c9a10095c226fcae9b89905d3add1ebb4eb0685861c1febc0e3e20ed8ac39f8a48d41299)
(br 111
(pk 9 30 0x4d716992d9cb8c5b5dad9beebdc949572b58a79a034616e09af03efe0190c031a5fee9bb45b3ca2326f8bf0b20a66bbb480d1add5b8ae6c6f03d8d2faeee4a37c06b75135ee456d9edd352fdf48e6bc47a6488c4d391931dcadb0d78df75edd28cda48f9c94036d8fa2aece611ebd7e0b4911d1ad9e0357125af05a33795c3e036e9ac2d54ae688ed5584ea2debc3f4969fb1d6b74232d592087cdab92b8d58ed83776bcd2ca63ea69379ad76d56bbf79e805d4aab28b3b50f81a59bf2ab2f9c8d4c760b76a734b046b37355d536e55dad6a7a892259514dfa186ad0edc65037ad0b3492f86c92fd25d5a198ab5c064a85b9ac76496532764fbd96fe1c1ef5dfde6bf5c3f3eed897f4cccae2dfa8702c0b7456753afd4be11d7f0a47a1c5b2de7de995da56c97cca1d05b59332ddfc5be9753f8a4d0edc4d4be0e4f748564c6b1fc6cb)
(br 76
(pk 0 0 0x0)
(br 93
(pk 7 20 0x20d18acedf13c696dba6b4dbef6bb6c0247517d805ae0326cadba8f1a85716dc0cb626a9cca3e45c7625624cbeb23516ffabf728b6ccac3735360b6b148cba89bf705b903997de6bb80e341aa147b5c9e4aec38070a11efe07e175e29e5)
(pk 9 28 0x11e8e8d43515b78d78ad254334d2f98ebb9c95daab60e0f948afec4d9cb4b1b7d96ceb2749a4c8e5fbc539a7035e5d7808e66f1f9a54b5435a9fb31c197736397ef2d851063f03fe526d5a106b85028d88ddde9bf88cfbcc69d6e8adadd92c87609c8b66046be9a495ca52709e0c53b3cd203e21efa234e0756ac36a9685b44e456291f03abb6ce9c93481ede6c0fe26ab6ca5a22d15946253b2c585441fcb4436a9ce3c02d50e9abd45add74c737881d8aa8facea82d22e9ca4bc5371efbc3f2ba14a59de76f91e9deaf1ad6cc51fbba7d02528b51dbeb2451ad6cf54d26b239f70025aa4b65e26acd9e7b63f9e6af3aac2a20a4077efb7cbdead4f3892de7a1cb64527f1b2bb92b463c0ea28fdd22bd69fb092d06a2fa39b556c1ef52b72f7874527d9a0d5a945f401d5754b1cd45fb7d771b21db744c78a3f506b7591421fb0d48778a53c44a86ec54418fa95ba3997fe2929b518765b20ca5530a7d953aca5d2064794b54af5dcb641ac68ae99166c8fb70ad19b0bec18c8a43ed296886dd6db1f53ab92ee1d5b03ea4367a65841d4dd6e2b968868f2558d10e0c0c99060d70683751071f9b87e07d9ec6d25854a953eeea3db6f149fb8d)))))
(br 157
(br 102
(br 61
(pk 8 25 0x4904b7e2f0fd1e1d21924ad3a72674505c3a73e3c1d2e9cf0e84a0d9f3d190b17e8a19f6438b118df04a04fa47b9f448e61a3c3f1cfa2a4ce17a3459722a3d6123c1c6fc19cf179f1db547b9a1f1b3208ee90cb693f52e48604a4e51667d50ac7212cb26ebf0fcb652676abcc8d3a99a59d6cb8752ba41f486366ae9c98e968f43258f0bdbc56476e034380e96a5d4a9c81d1a3cfa2ac7a674b554dd2b25c1896a5e5bc60df15db8250ba362f0dfa293d3)
(pk 9 25 0x2ded808d30476b637feb04892f0dfb72eef2876461c235b72071ca5c7a78d3076da372e2cd1407689339bf9286f5b32c272d506a2b151f514f2b660123912b089e7dcb3f612242e87fad52cb187e6e170fbcb178b28c1ad23e28db8fe4a3beede8761d36dd3584ac11d6de6891552ea10ea285dda586fc8f515f8ac2e0f4b2e9ad53c95e022d9fdda827a90bd656116482e6ad9a852a171f53c3bcf7699ce79f1ddbe4719e3c7946c99b0b15121ddcf211c756f7434d18f30d7edb37bc91e1a34d2d4dd8d918eb477698f5de3eee2aecb55eb3cb6101099592d57e1cd858aa3d9de00fd4b2334869c8be0c17629153c6f9152a93d35cf73472585f5cd7683d451bee3857331d9455b3ad4ed38e1c7eb5bd3347a4ccee42accef05f160c4f47a2e30599796d251e9569c33cdc72785733d514373d8d2e52418df4b59249c87a158139f4497d23f03))
(br 117
(pk 7 17 0x20a087976bc54e1efd2407b91be3ee13d701eabb2edba236c564d7e592bca2e7e9379990a1bf2e92a31b2899e6d9ca5c5536c37db7f4f28a08fb77f39262d95afcbc619cfd0fc7dc42938a07dbe8b5e6b3530cd6179bd42972ced8f3ae9d1f7117cd01d9945d5fd7e6bfa2df3cf130fec7cb)
(pk 9 32 0x35a3618e1b6ba3f4a3df35552a34c7bb5aade2b6d4e65cd5690942cf49bc348f6845c8f1d42853e6046f673199f9a5f81d422e3f12199cf38f05b5e33c12833e5f492fb52c22ebb42c498c477d9d897427dbf83467ee885bf5b03beb4818ce07f8d7f496b7eed242facdfb601e8f4434942e9636db5405ba722b76afe4b83b38254ccb69e3383a37c6f1a88bce543142b17a0c3ea2b739072265dd6b610363506bf72613e5d33277b38bc1c566f5b84f2d00cb018d4cfa427df8acde67359440c04170f471f5c2d8ae687ea487611dbcbb672153c564cd226b71785a2f8506c2f4a81f4ed918663a553d3717adc061f0c7fabbc3e5b262b13cc74cc386b2cd7d9e35a5ad98c7585192c06fa6f03605cbadc1c4dc8ce8a1c76f74d4588ef5875149b0c0e9e699987cad56cbde6180c28cfb509ee8cae6fef207f4a48bdcd3593bad46781d77aa88e5ef34b4c1d2649ed3acdb309e616dd6091b4b5fadc8c08d23a17059d630a771e91ee4413956afa23a5b5ebb9a4745edd999aef2068181aaafac208689f6fb7898a74ec8fd24cc0c31c360c3572b62d9962413da4d57f2c4d8ece53d329547c75df1e6f4cc6b2fcf)))
(br 169
(br 67
(pk 9 26 0x39bc40e65d649481e2aa5c7f19658ca12a844ba783a4825e7143ce82076db5fba508b93708e063413c862436b20ecf1cc048cd9fb52ba10c0376928a2083e88029e572336f940f2c8ee96b08e59669c1a63c784361a49162b6bc5520a5ab8ccfc4ba14c71de892ede29c3de3b904aa174e67972a7635cb04a8d2bbf76bd1632e46545bc51a978c4b0b296bc1a6f79a364634f495c461c962eb7138af24170eb7515cad28d84a06b1b4ad80f2d1b03d244e048b15e4a580c6b34e74299a03012d981ee53c90acb515b0c066fba86590a96b08d373b948e3cb9718caf38d9af0baf21a11c96f23cfdb4b0e34973ba52dea7e752eadda221bba7486f1191062c8d37c8b5a93f45ab569190174f1b4431ad15d39799457e53ecd78c29e746961734d6e9c16ea07a6fb1a33970c3f7e9e2cae5b35b4a3473516396037e376a0f5fbb5dd5123ee0327b4d1454be789e021dfec1e4bd583)
(br 91
(pk 8 30 0x1185a2d98b40ba72ba4bc58ccd0e72429791a7313a890a0fa0d10f78109d9a01469259459ba7309d2754ae1ef2d9878d0e807c4d56942bcb5ff446af24f688d07397ee3ba746506e1f4591807b3cae4f35bb54afed30641a483b4afe0f1aa2b5dd2e3269d5a95a95fa45f1a79b1cfb4a72494f00cb4b2b7290591a57412ab54b54863bbf71340f05eeb5e02b095abb4eb06d2c67dfe2d79e724f3db03ccd059c93d3b01a57ed7613c087bfef686c6728317b9d5aafe79653cc4fd3ae03a7f2829027d9be4bd62d03774e425e788915a66dd6bcde03e65fe5c1284e570d1542fea333f)
(br 79
(pk 8 22 0x6693c0f4134b1c6542031735e66c2b944f8328b934f3c0d13faad8352ed511c56e4a9de72e742a78c9bd7f2c28b6bde426ba8fe177dead542390964893aeed3ca0c678740627954652eae36c7c7bce79ba0fcdc5e16aa4d3b6233595fb40fbcac83f240303bcbb5b6ea3b95c12a4968d7cd34bb4b2d845a0383a27dd53a944b79c137b4f2b09b68df8811d48bb9a84378beb9e942f235bb9d9b1a284afe6b70eb9e50c99f96e46b9c0c476900c97d70b6a85b766bbc8b3b601b78772ef268d36f0eafefdcc717ee80f2e156ba8dc371447ca19fc17d791b061683a2395385abbced75d9e4520f450863981f6c39db87fa8d3479e224f20342b489a6983bcd42d5ea4abac6ad942579fcb)
(pk 8 30 0x8d07d1448becdaf4a157f28d28d7cd73d3b0e96cf22d99ed501cf271e8a5d4ae76dbc7ec0e16d84c6db6ab340746dad122f03c734b8d6bfb35fba77ba51739e5da827d85ca56139e3cc387faa5d3342b9cf3af0a325addafdd3b7216eb91a791551246f68139aed4ee0ce69f6ebe61d2080b61449e67e6916c867a179c05aa07b9e836b768a51a66b4bc9ce17886154a3b0a0d25e2e6bb4b5ae894f0d5591e4ca5255799e3d91cdcf06facdb168e610dfceb5285c8f2729d068cbc5b59fa49167ae4a5d3f5712eae8b3cb7432e4d2eae68255fde69da84d68b2356af1963e5fc013faee0f4204a852b8681299638cd3c958d7f32796db6499f80dcd756e89ef3f77631d4a570cf5fcb6a10368b190f83406b2924fe5))))
(br 175
(br 79
(pk 8 24 0x68b52fd22a1f1fcb0b5f2dd96d5b6416db25bc8c9b66db487799c8f2e7fd35a5873ea3cb9e7f3a9de48e47f31d2e0b1be5b788e657130fc3e79177921c3d02bea0f254226038a395b527a34a47306aec5d641f52a344cbca51e24d49575b65287961684a6bdfd6fce6d87c75da84ffa5a066d79e46bc80f16ad83e1e9f75c5756e6395c4d178f9c87e07b5a280e5b26883fb5948ecc9bad9cb9c8d0fbc52c85e549031cfa25740cded7192d4e759d3a683c321c758539e8a24d65b0b2dced29496933a29cfe273f289f50fafe0795dd6aee4d39d0baf83)
(pk 9 26 0x649e0b0edb1d10c061f79764dbfb56a072b00a499acaa10ac5c651beed03c820bb34a3cf7886566bc47cdb7939b2dac7202eca48ac129279e5b5fd42175287f9463dbdb0742a5542d26d910f5ecebb35f9e791bce65085d1a586b509bcf24db0b2b59739fe942ed33aec0dc7676b9d612baf1263667d4119d76417d4693bdac6ceb51fcda99a0f5f44c4f7973de3af02492f0cdd7d2827b6b60251f7133ce37d1f24a8466b5bb4a52e1ffb0e6483416bbc6a2f03fb6269cbef1b63fb549ea7d6fb83e52bbfb3e9929f67f2dd15784f671314bec4e35ce37d6a9dc1833f5cc6d79eb2c216a1c16c74f56a35f29af33c0a845799ae7aed4207bcc7e19af24cd75701a34567299a8d15a2caff479726bbad29af7d7501a341df79cf897f2f2349e7293baf1595dd9e0791acd6b1dd422c2068372eff42d98aeba6bc1d8e8d6967bea0dd42040945796165018af1c90d61c7cd2652905be8bdd5ae2a78d4e898389ac60b37ddaf1f03dcae7c180ff5392b80c64afa2f73c185aa5c1d7607b6c5b445781ff36b89d3ad9e7d4545e6742a95ad5aa0c3f23548acf3bb03de27901fdc5))
(br 181
(pk 8 27 0xe7922f6932adc17161f4b850f3a0d251ad2e7e193c96a0e1f34eaecb0993d2c08d32c3edd574ae8d39178e7b4a21c68eb873f20ed94766a125f0d199245a5f3ed9ce02af04cbc9797f496a53ee49135cf1abe82c4d6e970f4c306a144d773282c0f138aa02320f5a52e352bf5e39c61d0cfc3efad269d5d32a0e59f4985caf0c975edb591c95fecd78d7f3cb13a747dcb2657d80b358c732bd243e56fb22d3cb2367bb6376cc72b9c9d5161f3950905dabb35b95bb4ac35bb18051706419785601a5fa496fb8569761bece427fa6e97b499285e13c1ebcd79061cc77d95cc724c60fd4e45e26ca0993d2e03021993cf09c73155825905b0d6ed7994ed0e1f2b8bc03cf396698cd42707c5)
(br 193
(pk 9 32 0x8b070fb19942fe5675ad5b3c5a16ae9a4ed7632785aa3c70e0ac3afe8573f28560e1a46c4f067998cffaf0c940d2b76b1c08d48b7d192d128db8a29e1f2d9a7e9d7d159beee437cfc9e0f0fe2b769e4cae780c64ad9ed781ee574e9fa5d0a5e1ac9c1caf7698ebb8cb67b5e76a783fe523716dd4695ce5c6b7391787c0fdb25c03af2b964563c99c38d7539f75c0f827d0316cce68b0e60fba1f17adce46a07b34271141662cfe5caccad26b31db53345a37dca4fccd964f03bc81510386adcdb72512f11697d47f1dc2d46a0d1915a5ce5af1fbb2f1327a847f48632ed390588b3fbb41672e9f572b6d3a37c6ad703cf2e785d3f6bc39b349f8715a5c3f4b2d92e77e18155b604031b3eb1c56e547aec5edd8a351cc0f1be72c33ed12167787dce174fca2af4ba5)
(pk 8 26 0x39f51a012773d6e8b6684fda72573aee8aa89d9a42f284e3f3b4cd8d04d63c59d43648d68b01c10d7247d0ecd03718d7cab74b91bbad9fd38569741dadcfae466f56195edd6cf39857b37ecd20f00f733f23456653cbea7e0b01b7473395ba5d823e353eadd8dcf2f23d375fd8daae9a4c1accad2e7a5f50a7e3ff613b92b81e633944aee0f4c717c90161d10b42b9cb421e489d0a4f69206f2eb71a4e64adcd6f242d1070aaca5717c592ff2b5c8b720fc86e590eba13de699d1e79a75d530d279e2b958f32ed9f2ce783ee83b34b8b34256ba50b2c9f9fd77195b83409d4e79e456b70681179c9307cc74be2a9249c7f2cc0f05aee57068bc646a9713d787996e506bec657272a7add862b669ca6392d5860d0f92f3fa5bb)))))))
(br 111
(br 102
(br 175
(pk 8 26 0x73c3581b45a21d8c4cb2d226adc39ed6b773a568874b08b58da44d27a936cd1665946ee051cd3a9b87fe90464569f1326f6cae2867dbbc91616683edb965dda64bf525d5d0e493fb18193bc9ea887ff1b0a5d4461a080f9e92c6b74faeed21c4d2d977638fe041ac74f713694a95e8b4527ec25e880d870fcd35216e8bff9e27f3b6d2c5ac699bb29549174b28a26d247)
(br 182
(pk 6 20 0x12f4a57378b3037edb131b66fd3ab773cd7762f0e722b208fe14b0dbfc7f49135cf9ef525f171f5d438fe22177f9ccc72947577)
(br 155
(pk 8 32 0x4ca44a95d2e80869d20a91fc307d771d4d81c1b05c3c715e3ded385ddb115b82fb640eaf7e5bafc2e61cddd8a4b375255bc4dc716f37f1cea5fb7f150b3fa64a1ef618b52fc4d5bb4c50971f0298e9d635bb6cfbcb6fcae8b209c809fc4b5f8faddfe38e067216f50184312dfe03b643b1ef15e019dbf865b2ebfc378706c06f6c3fc50462816d9bf592ee11d2df5d6fc05fe73e6ce4df3e98caaddd3d36edcea1cea7f4d8f83f2f9ccf88aeae6bfcb36d93c052b8e8f83eb637c0db6c9cfd80d0ebeee8bc67c34b26ee40f7eff13f772b81efce5d35d818a629157f3d014fe5ff5166aa87516051fc6f80dbfdd6333a5bfc0c9)
(pk 8 27 0x1da53f2492e426ea926758eda1add2e27daa72b74b8bc0afa1d642e41738a44bf21c9178f78ba72577de669679e2ed3e1e9417ff13d0ddd6ab48834a2a9f79be5f2ee062f2badc385c0239cb99a7d73e6c0fff7e3f925363a696e97e5ec700592726a9691531d3a31c3ed32f80bfd3717a543b1d8744d4ab618f253e2b4f492056e3f9372e1dc60fb589f92a50ebfc2e39e093d017d7fafdcf4b85d244dea36c4dab3e1d4f5fe5bb040b9d8c9ffa039c8ae7d8c5eff01d54eccd9ac1364f5137f65c2be5d368b35904ae6761b9e92ff5d8bcb))))
(br 98
(pk 9 26 0x186854dcaebbc5e1d5f945370265515f8afd5693dd6e1dfe4b22a52fc7e5c239fc3ffde0825b2ebf7d74ce40f0f8be28d70fbfe89a92e1668a66c11587e2cfc26e8233db623c61cc897bf13c08d4ae7266a3d0ea66fa6ba3428bca59661f34028a1f0ea5934ff5e0cadfae69c6f88f48eefbc0efbefcd79fc9067a30ead8c35dc4496553d78ec4d491963bf0e89ee9f40e355f8a5fe9ba588bef97a21f217183fb65f9a715db88c9a329c744a743aff45262351d234e4bd222c309d4e6b4ebfdaadef036638551d13774131f32bfe7e071cc8d869989add16a6eb701fa5fe04c30083f0437a96327c99b1946b510f95d3f1feaa2b5b92d0a6bebd257e223a42810740749af36d199155bbbeb92a25a4419f809ad6e57099934955862d9ee9572b0fad166661c11d23235dd9f)
(br 82
(pk 8 21 0x1d357187ec3756e856a9cde0b25b29caee0d02ba8df8d373eff1771cc1db697c5507a58b23a7257036ff63bf2fdd4a5f4bc9b66899cf85dd496b6db647deaff17b6d8cba670bdbc999bc380dbbe92fda55c7ce6880f42815172bf6bdca653fc7e4f6319a0f289352a4df3c66932ee2b7f8bce42b6bce7b9aaa558c0d93eca1ef7d6da6ea2414a93ae8638ecb065d70e2b0208e0f7d858d34ca06ddf480405d15257595fee799a2689b4f54608a7c34e453bad0353d373e91a5f850f5cbf55d78c72f13d5cfa97e582315ddc345e7275a5b4cccf588d5c4fa22e8bc0da5b188994de3a44a155d6e99e3a71f92f9e26b483a9e2233fac9)
(br 178
(pk 0 0 0x0)
(br 86
(pk 9 29 0x1cbf0d058740e89bb8bf320a633f97ed33389f92ae265f83ebc4fff13c5c5f8ea4cb28a58cf528866fe5c4f993505c9f360744946dc0e177ff5a0ecb038d594924997af077a8176575b2e03cfb3892499f655d8e67ae95fec3451fcbb97755dc3a64ded37ac1a5dcfeb7318589977ff1a99aa29b4b195679ca3a735ecc30866241a29fa9cd970664fd2ee75a6f5dcae59e33c3a1ff370c7b375221afdeb979b8d7ddce7c4b33249cd6182d3c5c0e0ebec2e551eb87c9233c444ceb65ba8d427b454bbadb630759deb175ae291f8994537141f9131f29fbdd9ba2c8ef4ce9cbe2ef75dd0b07d967c5780f267c4c82daba6a6c3f2c9af4bba6e9abbbad0fd3663b6cb2d36f24b1a6d2c44086f33dcd451712e3f5d95caf00b1df69d4573c4c57db1cc5792328f97e894d34eb9e3998e9226ea3faee1d112bee9926fffef15aba6cf1c539d3456a24a39dfd927dbe4ef3eed7148b8b4ceaf09dd81bd3eb4bb886e4a131d2ec3ab083a979674d29fb2b51f83f47674c3a51d8ff94093fbd6a9e3652a67eb49de53ba83f5850a75886eeede3fe5e59f5fb8e83ffbc303)
(pk 8 26 0x5293e516eb8ab19677e55455723b904035dd3a8b5b8ee6a16cb5935bfdd45b8367c0f05afd162caf6bc8bf5ca9dea130539b8c9e105aa3a0655513770d5c803a2dd4fc0a7376755fcb93f28dd979ab8629751a76e6502a5ce5af2dcbc9fdb24b9d72b5bfc7c52bf6680f4b208117e4b976d96bce45e9d328f81f365dce49f96057f806e7fa97ff49b2f9235edd57407c5df8e66bc07a806dc4cca054b8d7f5411ab5dfe328082f19cbe9901a35cb9c815f4529f3903a202b1cffd7b1a599a1353eff7388e7badcb20f1af767bb6127a2d2ee9ada87dfe03e50d3d7b614e8bd371cccd3945a5964c700fec90675e030e8659fea0b19e1f99a974b5b81062bf5feea33ae030fbec9a3))))))
(br 117
(br 143
(pk 9 28 0x379f45907499af7f07d9cd70ed540bc11bfb22c87c3cb03f2f741a2eff75e111f9affb9f7f8d6a40aa20f473459150f92cee1ccff4259e758561a27c3a8ccc4eff6bdf6480f9550d8c94bfb5dccb0283baf7f9e3244f0a1f67c7f729acaf2ddaf159c8b70d7f27d9c3f60cb73835fe8242834bcc3029725a8b9fa81d244d05b75cae72c88be87c12a362718bfd2ed781281325086f068d5330e37c1607cf8aa87a25dc5adc852f04e8cb93e72640e9fc319fc4d7abdf5fe49ea32845e297c1e9052e4de637caf4ccdefaaeb940b9f6c3fa5bc496564b2a8561ca1724baa8351609f6433ce99a84b7968b02b5ce65c39c9996b8fc1fcce1826642719bf9ad868b396bfd164bc6f1f7d872fa4c62bb74c066b764af769b61f06a669eb9ace02d77d87e7d1da2378de1d377d87e0d058c92e5e5984eee2b61ee87f02f553)
(br 151
(br 182
(pk 7 29 0x8ef6e0ce650c5a4b75776d52f8343e590e6dd44bd931d5d25f2b287c4766dcc48b725705b077e13e9c2cdf8b43e0534d2f9bc7349328983d01fb67ac2ac3bea2fe482cb2e4380abf8feeb5b61d4f4caf161ba9d6175e13fa50fd8f1266f8a1079a825)
(pk 9 34 0xf8750e7535db9947c5a32cd8741645cbe0d5dcaf440e4583aef447dde2887247bade764a8fcea5631c1a7498b1be97d770b57695e2bc15497e129cd132a57ec0e4b42a3607b3e0826f6e0b13536bb95d7e3e054b391ef76d16d87e06159ca591074b459eb312d942163b35def3a223b04aec9ee6500dceab3c57bac539d9897ee6f1128dfdd3904e601282a0c521dd38e62696794285891193ae2fe5781e8d68f945a74974e1d0fcb3c8249d75dc78437fa0a65d15749ef65ae1f90564fb07ea51efa095e7863b3d5b62879a2b55a576bc0422e8d0be9cb5e3e97c82767a7609fb8741ee3964ec8770ca1fb6b87e4c0e89b3bea06ea105ba722add14e2d17f67d729e53cdd482351cca97f85077978ef7071f524ae591847c7f059cb5e022b3aa4dfa740a5197c6a832c249bb20a925f6e904e4d34b4fa0535eb8a704bba8c780ea52457bf1fc82db78924140fa9722b01b0f96506bf9d07cd45fd1bf92d5d3b04094b2fbae5dcae4d2fc2c8fb7a128be965367275024c2ca4835d90ee9c4d0a3504bca3a982b71cd7715966855d8b788dd20acdf9d4567324eabfd78735dbf8aed0ab8ea273d15aba7b95de29b5f8c56ebf9433314e0b068707c5))
(br 99
(pk 5 21 0x2fe2a0dba354bbab041e8df1d5f52e37e89dc238f8c95e671ef15916a6f1619ce4daf)
(br 155
(pk 8 31 0x284260fe4f6d64a171c7774e758b2168449efe99a2c0f16815676d779d6da9ef0e84cbc263eff750eff402d6395716658055e2c89727b6fbcaf35cd8db597d0f949127f1f7eb41f0250150b9e4775bf3a61d6d445f5fe574b2bd7601bf1f8764fe3104a6fb8c95d39d6de592bd1467b9a6d87d2d53bab587e41a96700e0ddb17afe280b9a338fdd5169724a12aa850a64e5ccb7f1a87e0d4cc8b57754be71060eac94222054be3e4be067fc0dd7793458e9a9fd026237f0fbb4475352d73e8fcaf6d490dacdf)
(pk 8 31 0x652cf35fd176c2797261f8b3f4bf9746bc277f19f163c271b03f2bfc74d26e7bfce64b83cbfcb1be267e6d613672bd7e25cb83406a85050b179c61f38aaf3c1d1e4be0aed0ae50ac995e4be1835fe37d2c3a82675213ea0258aa110d9582b274b8837639b9e45e74784e679e20fdb7fb7499145aafcd6e695e64097f4b07f272f1e5efee9a9e8df618b3ca1f92f2a7daa937ea4c5d6864bf349d96998e62d2fce6cea10cb24541a9980c624b8b614bf83475d47358e7349baa66a10fdca03358c4cf3850ed9339d2e7f799ad7eea3983c092dd7754c5754cd3a5b9a2e87e9773c1f83e6c96d7afd5ceae44502969b0380a5e1c914d07ae1f)))))
(br 120
(br 107
(pk 9 26 0x4c35fcdef36b6b26b9e590598a90bd4a5921fa7863fb90b3b2599fef258eb190a4d1b74970666888444115cc9882c230a19ff02f18572c0485071542eff02c1daf4199334b2e7a79abd4ea0c5adbceb332c8084b7e619d41cb0bec6f316dba68546dd3ef652c2ed5334a522271a05c7846de174b1788c0bc5d45995b6dcf4933a3daa5fa7a66765e6930a799cf46d60b1d6463a1bc7e6223260604c0a5e15e6351790a03ba11e880c853096ccae51220e75116f1bf5e13dbc92cd5116b6109442ee80c61799be0c8537bef31d818881b44dd352b9882e92292ebabc477418a6890a6f4bbef74eea8cdd03b19bb661933c5ac83ecc68a53059a1294a5d45cb1f144285c17234f113adf72e3ea789a64238584f4cc4d155fe65f60c27df8ad33073340ac6ff4b1fc555903253a5b784a6ea88698cfa0d1d453352e0518c64b31bf0afdc0838162fd4ea0e3251bedb3340aa500cb835ff821a796ae056296f5df5d324179bfd2c01bf2ba59fcc42b0701165fe83326091f5025db11d288e5c8a036ef8b19f59a19227f91d18d53)
(pk 8 35 0x12c094a72c5ebbaecc7208f7aaa0d1a8aca44bea9175c07bf6bc251aaeede329229a79eb0b31ff4834163552094c7178ce1d2a6d5aba88c1cb35dc56d76eaec6a324bea2f4d835af78b387e2e4b0222071a7d67cd7838bc56624f87f0a6300cb87c5e4fd1197fbad47930573eb62fe5c6f96ca38cc741aaa356bd3e2b1798232e36869ea5c062b61a7633fa9869e2633f61311807eda3c089f15e2bb35aff48c26929cd2a4d23f6a88b2fe604bf62fe5d5c9244032c5df55b1a8c14902de691931e789e69bf4bccc0b530e5c9e8f635d859d2ea87e6b172899b1453ed5dde2798c966cae52979e66f91e56c123c065b78c941917a81f71735cb8bcb08ad245840d77751888a0cfedb4f4236b11adba8fb93da7ec4c64db029f8d))
(br 151
(pk 0 0 0x0)
(br 78
(pk 0 0 0x0)
(br 98
(pk 0 0 0x0)
(br 157
(pk 6 22 0x1f406d18b1a031b3189332b46414b3547c5511ebc261f036523091978aab7e09fe37cd44ba32e231722b91cc9e799d428b63)
(br 113
(br 85
(pk 5 15 0x7456c3263257bc76de61fb0e342e5299b5d7e920940d158cb746a5731)
(br 95
(pk 5 14 0xb7e3866691f14b245dd3c41e2f4b0c91a2f388c8e11f38fc47f67d1f)
(pk 9 37 0x4cc9e220940c99d7f98bac3998b0eea8a785bf7a76624ce3d1f71b2ad512618e8fbcc9115408d63235c9335b085eaa118f09e05af0f85d23d413faccf2891cfa6a1aaba5c93a497229a702be8df03a3d2351788c0dd51ff6753ae95b1fefa8c8392414780f6f5fb90045a326235754b8bd2467b95f65708c08df824dcc85d24ae837f84a4972729bee2b2bcd620b34476d8df2bbfce7e986b7ae36d9ae51be89b7551a807a88e5faba5c03a4e4b7aa11c2ba7b7c3aaab5a911d80ec53f47ddb63fc3a0ce64907ba5fac9ff5ae198645da8f8d1ac2b8dfbf750195ead50866997457fa330c74e9c14eb30fe85c82d51fa580427a3323500f7f243a8f1ccbfd9e0380688bcde5780dad2eea8f0e814737dff01e49645e46347dc194635fdc412883e2924051ed56b8744515f76c03c08831ad72d02ee1a288ba8748d35b798aa3c06045e35f100a4cb24bce7600c5669151edb03d2c8d45ae9d80ce3ba70fe0c11c695daf1aba9ce187e7988cc4a47dcd34443a9ed5418b5ae8f1ade2ea9e8d4470eb76298692cd11cb094a246a30383dfe03c8fc4232ccd9de7)))
(br 181
(pk 7 27 0x8a35d333bfc47d56e31cac33f7b5e26609adca1c478c0835d746b686e0f51888ad7edb3ef837632ba6f8e7241bc8afc9ea162a8d7d99dd36183a4b960c031e3508d5f2c935699a07dd14d248d64c32995e3255faad15b745f9da44ebb)
(br 189
(pk 5 12 0x7aa8fed7b7456bbbece46526940efbea4b8f)
(br 182
(pk 7 22 0xe4110e31e550a349d6b11ff81391ca8c441d16fffae985c6f81bf86c61d462d7291a4f4516ba61dbf111af5d1f24d783f521729a35d3a5045254aa4e7ce529a927b48a4da57627)
(pk 9 33 0x5f862676f5328fd95daf28c914cace38c7514b01b4ade63bf46299ae34a539357cccd6bd5d2be187e3ccb43f174dec303b5d9b146b8f1d7ccae51dd634794d771ddcd4b0fdfff44603a6e571cd8c04b2fa232b4e8754e5b5e4f08e580b55fba75d32cdf8070c75021a2985daf61b3402465933c52844b53338bb0dfe8b6bc058227c52bee857a3351194e0c6d435ff421a2c03f53a0514a9a2914b51a5ba744bf22a79c99ae9837d4b5c5aff3358cb33cfa874b920c51825974753be86760d24b343eede35b382d0314ffe6a3f6c498aea3551165d6fc895d03374eaee572091438c516fa6aa28fdeb22ee97e7dd068f13b2d4cb097fd30e9649644495217378747bdaa8f1cd825952a2d0653c33042e924662ae99692c8f9adb03a58d77e530ba5f41b74b21d7dff1657e92cd8de714baa846a57b55ae592ba599c4529afe951e3aa94945a3daa670eb5ccd2bf39e7f62e188d51e57becce9e2635d65248a9135f76ca4511bef22a999c5386bb8d4dda115b0439c9a52fc7e235722a0a3fb439b4252231774c97ae0e33c9e6af53383fc3e7138d4457626d265e5)))))))))))))
(br 125
(pk 6 31 0x754ea4337dcc75dd6e10ba9fcae20d1b91be2b5210ac9624f335ca578e8e6514104c841e95c1ccd72edbc79d162213c651fb52806fedd5fbfc3e9b45)
(br 99
(pk 5 16 0x13f41b7516c6220e312cafc4744277f0fa285c4eff)
(br 189
(pk 7 25 0x144632935ababf96c376d29f688cdf91975171128a589badd82b1767095b69d174a37f1c85a89afa9774eaa9645d1699d776d8ac0a52fc8ca6dd57faa0b515ff8e4ce4e2b99e3c6703)
(br 117
(pk 7 18 0x4525fe94d0775cd6bf9c94baaeadd41afdf4983bb4ce61cba56eafd64d63ee15fe99756084cb205b6479e945cbab7499eeaeb0cce6b5fc5072d78260c575058c44cebf3e73e94a662c8b270e695cd74d3eb7a6c4e8b017999d152c0c1bf54d5237f33bad08b597fe6afdce5179a0d36ea53456bf33eb97f59099f70fc06e565)
(br 98
(pk 0 0 0x0)
(br 81
(pk 0 0 0x0)
(br 122
(br 107
(br 152
(pk 5 14 0x153d2bc53b03acbe38eebb95cce9d419db45b6ff)
(pk 9 28 0x42bf28e8b52a7d72a7548afae2972ed7f83f9627cec522d76a5909da9e9f79a528f6bbfd476f03f974a5bba9cbfdf4aed60ca76049e5bb5839ce084202bf750ef510238b57dc9e8e989f58e354e839cab11d6b5a2adb7c4fdb2bd10c1a98cece5837d70a6c499ca5f7c3057d76b61afdf655e235c9da92bc1c57f4f2ccec376bfde2de58839bd8c477f84761afc3bca08ef58ba88653cd78beb8e3d7cd22aaf3b5b3de2ff5fa2183d6b1ac5b46ba05a8879a4141b67bfd2c074555eed2ff94e69f783b1ac1f9895dda42809c74f14909e2ca76ca9af06a2ea8d13339e2af3ae18778ff2dd5f2830740dc2d411dadda8a808ad7e03a7a06e16abfff08ff4953eee6b6a1d41b8b422ae6be8c4b32c4740dd06e75edb106b16adfe235e1ad99cd6b81eb5be9077e200f3797a6a323d1885d23be8d41d4437c0dfb4f971c9eca81fa89c500b0cbfe535aee0eaaa290416f3788b58cdbc1751a95c0a7296ff6682b35beb95ff2cfa2d4ff7237cffbf2fead07f46bfea18bccbf9da3d5dc64b670d7fa2635c78740762d338fe4ecfbcb6d6958639bf20efa2da225ba88fdf952948ddf7529aa2266761af6ccbde75a543bc26cd28c517))
(pk 7 18 0x71dcd34e32468a57293e41d868afa2c70c9d126cacc6a1cb1be2bb10e8b03e9243aeb6a8ac325fc98fed294a1087ec1588b65c78b1a5bf3a9f68a6e510e4b5715a3f7416e35128b97cbc59cd27d7899a2b27fee5))
(pk 7 18 0x5a3175f15b92a35abd869dadc5a999eea28dda22b3d35c0c3ff357703cb80a330c5a8adda37d4b5c069703dba772db55748fd9ea275ed3dcfbe22e788632c98e6a7aa4740e3269cceae8094bab053aa2edb10de3a6b8b8c8a6bae9ab22baa465b68d688e9d898df74d83))))))))))))))))),
(br 104
(br 120
(br 161
(br 139
(pk 8 24 0x19aa3bbee14f8cfae8370fd3a050cc44b12dfd9f6a4308e845ec6de73798fb4e78f1372b430d0b9e778da759a69ad3bc614435cc1e3875eb3794c48b17d9f6cebd5f91873d87405a13ec0abf398425b5f8f8ee2e7120450d9a0fbc57666b19cae6223babc2acf96b75eed738d79fc050d4f80ae2df14e71625adb219b18ba0e8fbb4057a4d6ba6afca1b88e66aed738a2d4d85ce45117380cf5f6891143bb5cd5ea3d3effe1286eccd8d)
(pk 8 29 0x15f229bc7347908df51295fbd6bb73b9afb2d9b6e51cc770134c6fbfdd30cca545ce1c2a485b64e44eb122a3bb5c045b1faf51a3c73e23eef79a72df8e6ecad3342b659f6b157dce443dd54a18ad4738a867c45214f94943cab11ec88b77e4fcfc2b7b44cf968e0c95bf657df7764499a22fb45191d73cdc6bd8c8c1d7e0d7662d7ad70fca3f39ca6687ebb7b27d5e837fbb4d730b6a1fba7472d8a62407675b6c8a13fd880b8dcd0f8ba57b9c5b4b6716fb215bc217275df2b8e81de57b076fcecf690850c3a0c8b686745cf8ac64e266815063343bb53f112ecc6453f5f07e1a2ef576301a257e59f6e49f6f47dcc08c52bba77d836e6758c22f5e8842ee758a667db39c9c53777d1ebb0899c52428fa18d))
(br 137
(pk 8 24 0x46638a5b3191c5b2b53a2222b191c9d67459398dbcc66f88d16880571c6bb139f229a8df0741a599f54d523520ef34513dcfb84092736a7e45a38ad2d98f5cd507f1a8e2b4b6d720a0cb4e5e6a77e81f9f15bf607efdca1495a44b3a37c9f314842e334da477a236b88c854666ff3eaf445fe8d50a0dcabb3699af9324b5ec7835a3a3c1c612db841dd78a7d615a7dc22216b16ff727dbcd7e327e2916f404b8cb5102518125a15a6f2db1b549f8ae6c4947509ace252fa0544374e7d3519077f856de91306da075b51ebb297dccd25)
(br 155
(pk 8 31 0x31a844d2d3d027e89dfe50a5d88ee50b9228b4f8b3d5c8866f099f342ed29072bd893ef66bd1ddc4b1267426f06ca10b1da496c4579982ff72e65cf1d1cb9f4e3ec1226bbdaa44775ebb4bcaf8e6c5ac22091d2c53f5327d185c5b178895383c6812de5cfa66a874929f48e31738d1723d4682cae2f0e8df7301ed2e74716d6b4995f1685daf42118fc098d2dbd6a7146a85e4427a395e8866f0ba36e6534fd3310c484509116fe70ef8494d7e44b605cf85d3373bd915f66b4b1bc247f43b6b87eed117097bc6fb5a29ef821a3d09db331491a5a665733f38b6e4ad)
(br 179
(pk 9 31 0x6f2b474d4cce17768df7af5b5e2becbd4946d5b3ec423e018d5fa59af4546824ae8c22811b56d1b55d376815d3412710f85df4989692af7fc3381190095b2d5fe96177d54e69db6710487d7efbe50db14611b6f56299beddf1d3a75ebfd7ea12dbb6be0b64c128d7a28e8d7ada09d1d7e6426f613f597a3efa6f0692e342eafb3408e5840b1416faa3817291362461d1470e8137abef5bfc2e0e93049155f1e82d8aab7289bd6a3bfc8c3b0d84fbe2d95a5719ad54943e0d7ddcc5cd4369d06e9d7d34e2ad08d3d7db65cdbeacb9abcb99a9b4773db96592d4c497fd7e3d8e856f646d668b4ce72328ae70c909fe97af2cdf6442d6dbbe5702b5efa8aa9dd343f20824efea8ced54ce84388d50dad68aa37d42b9d1d330495f94f6fb468475ccf951d6d5e11dad3da85f6e174daa99eb9736f0e6ab26b4b09c7765b637d62672d97326d76d46ad79119daaeb43f117db5ddf1fcae99898aea69bd625b1d3e86cbef9a7b453348bca72eb87e6bfa75f9f)
(pk 7 33 0x3fc8a9c9134372cdb6b9bc461469f65cc8f324cb3ff5f81413ff669c7574971638f38f7aa1b7fcb48bb137a4a24a6d48b9c51cbd7dc1a3546a84831d3794caf3a06a92dceac19ffbd1ec5cff738c8383576b1462e6db3348d7c532be44cd2bf0644abf7ab1185d31190fc81d0497aedf6b9f28469295d7baf3d68d8a029f)))))
(br 100
(br 119
(pk 9 30 0x264593b1afdd94febc6aa17acfbfa35bc54269df5f6bb0e3995e28d7f68aff6672bd9a63f8e1599b6e2ba26f466a94aa5ed6a335e66f5096c476aa2ca45d7d01ef49d56bb4fddabf1f4b284b652bf04aecb70fcff297a5e72c18677287c1f93a0dcd6b6bbbe5b0d7cb3e759ca6fa59d3dd8e6452f2281d5ee9bedced71cc5e96cd0ded6efd0af648931244aaee77de454fe37adf635009541d75a845eef9924ff8f587fb4cefb284aaad5df4b10d10bc6f7d8d92f783baafbc6ab5a99b96b574cd78f4a53d2789c095f88ee9b5c05ca72275b00bed2cac2afac4941bbec9d562f7de3e24a3d1f2b8ac39fed756a354f45e99aed4677a240eb3628a21c3a2a87dca2fed17c7f8fca5ae4628f9dd95a95addabaf1236d948ae58dee4f30e9ac24ef9afd67afb42b9e83b12672ef95422117)
(br 161
(pk 9 23 0x396d1ebbe0e856a34b9f08a78d63e2b6713ecebf295293d6d76337b5b51e10c57251b56780f69442962b728b9ae2f84611a202bd15b3cfc436642fce77c46845b10bcc0a4557787475c58d7da22bae73d108d0a7e4517ca53c484eb77c3e6d295da88742fb945c342b45bef8742f967856c182fc58669f11118bd9a324ffb0853f5de4f5dbecce1d1ac34eb1d6bde77c5c766285f729254fa7ee77d81a9ebb4b339d61d8f42fb9b669e4785f4fdf6e7279fc3a173acc8766275daef19068c25ef9b84f2136aef4fc2f8d7ce0373f33d79f61f108433bc5bc6def06b53d0a1fee26a7a249b8e9bde898a5dfce72bed7e668744514a5451e9f85f24a10f383e229d337be1384fd391a8a2cf9d99143e39a58bd1e0ea27585f72a2ddf173ccb3cb689f591684bbd128b4b31be3998f7bd421f17839957)
(br 81
(pk 6 16 0x13efa23cbe0ca655cb0a78c086d33caa12de7e7d925529692892979055d16afca6c666beffc9f24a330ad3ecbe8837932b5462a9424a01f5a77a7aecbecafdfe7)
(pk 9 35 0x2f99d8e7d86e0e0d143d7938de52356d40ce7d0665a7125bf077ec17ef5fee73be6f2f39c5f140e29f31796daee9bbee73795a41f6915ca9f21085ce2e16f3e05295f86657905b68b1f0733bfc5e7fdebb5ae54fcecd0ce5699a2ab941a1926a62f45f33a244c92892f2a75d36ba7c679f866ff0c256aae5809339487a0d74dae4b2a94c5689a52298d14389faf5ea853d2941d89deb4f811e6fb7d1762a58844daa4f2d949f475df4fc2fb434cd3e02f8e0bfcf442bc9e4c337fa94b6208c96cbb3df0fdb45b2b6d8ba6b296f42b56783256f4d35e7ece338cf4abbcd6495f48e1d633cfe7dfe2f0fd4a99bd653068ad773d27e8afc77dcd0fd3d670979826dabd5104bcc3f6b8ea842b4ce9d5fa88245e326b4cd4a1d0fc569fa87b4de7996172543632fa2b56ab5a308d944c5099f684f5dd917b9aef96cda568da472665d5092dbc4fa21d2127ea574efa2f5ebfd42bb769beac289084c7c5d07ffd5a8b6a5ae2b2b4653d0efd83a76bd653159b6948a5ea17f948ba96677345c19842b70cf5c10c4f6aadf5421856f3f35ffc352f0bf29e60072b63d6bfddf4646172563b29a79d6036d6c369eaad7e9f9bc2e1d7ac56eff3a3))))
(br 170
(br 145
(pk 8 24 0x293382a95b128f0ed1c3f0aa61049ae175b42b49ad85d55a7ac3744b94fe17488da090b62d58d7326295cc4c3f29a23ce1fc751fdf09291688146556967256af6ec090e946e70d8b636b94cd7bc4b10d1dcbeb0c31a1857afa5b51558be513345bf90bebb15bc23384e88b645335eb967e01d30c49ca3dce59e5ef437142fc5511dd551a89967a3ca40a96bb389617ad131aeb47c8ab14b094aba8f0485f9e8348def97acd728b8739108909c9f4d9228b91de3a1abd4b07d731923358742fdf157cfeb03f915b95a528af9390fdeb436d50e96e241113f920af5ceed9f892b34e78d023f4efe3258f9328d89f264f94b170cc585d8a73de846ac5f6f)
(br 109
(pk 6 24 0x6b95b7a4946f5bb556269eb56ec93c27682b1a25fefa764aed2beb5c42eb4645df90d659ac0fb88febb7d10b541a1d13768b83b1a52df9142f733e43a308485cc752583)
(br 105
(pk 6 18 0x77d4c6b9a12b991896cda549237b40ecefb28a2bc81d17dae8aed33931eb268ad7892e7ca09aec77457d52ae6f10eb799df657f94798e8e21)
(br 102
(pk 7 38 0x1309358ee217699d257ab1728ba99925454785d35824af1d6a188ba28f5e89dfe74e4dbc278c15b787df68a6bfa0749af46a57158c2d853372bed15db5f17c2f8fafdd31fd8d3a8b5de3b9499a721f9ace384f76bd588c2a510a66fb72a7a7905f8f76a29176c91b54ce57fbc22a2968f5e9c8862479e104ce272216ab85da6b6fe7)
(br 186
(pk 7 22 0x24f345524ad54fd567976a2a7781d17cf22b58c798aab76ba64c5bc767adb51fbb6363b15a9ea4ba6ab450ad3653bc64883a9f9e44557128863891a28fe3bb6c92aad7a6d648ca275c9609117d8ad4fd155679e501656a7ef587717ca5ab09e31c50daac340d8aa3f94b372e73d1973abff23588c257a2eafc3f457ad2465ce9ea66afaac845be1)
(pk 9 27 0x5fafaec8b7a7783f308483b1efb725338e6ddb5c097c8be1f158aab6077befba3b3ed9a0fde547728474629f6378bf1e846ac4274c16b45b551d8aa30a778e63d4528e426be3258e6ed3bcba47ab2508a5f252b4ef88a778d5d35d9a28aac62176a5fac2d09291ed4fcce961fc48c65cdaa92cb5de324d6ba60d232ee953bcafc50928bea5fa11b3463b9d2be925a397335173bb0be6bc556a5d85f5cd6cf9451aa32e77785bb9ea92d25357e873df1cb3848def91d0890d11254360fb7a75d3125a391eb94d45b1d02ffde57ab50f935af90fdda9f9c562212372ba7eb4ef83092a7f73ab261108845caac12113fb1da3d357b42b9f9f63c26b6de23fb2e6ce309df1d18d6c0d2b56e50c560974c6a3fe6b4c37f5915eb74f92af785698dbceb12d8fbe553be425ef452da3bd1e9df7276fad13c21b645adefb5da778e7bea38bb4417e59f43abbbb305a79175f6670d69a37aef0dc6d9c7a51eadeb35c851333))))))
(br 180
(br 145
(pk 8 23 0x2dd776a749e5b932b4832266a285a5d2f6a70a9dce56a30ad6f39c4e28ba16a9d1be2b02168df8c7cc611277331cdc8f0be0fc57d33444049d7623f18b8551e65aed589c93cad09d152e78c6f8d449145f2c47101739691089c67e2313b5e6673a7f6e15a26412cd1a3e7385aa9daf8c5e8a8c5154eb4cc22def1235d93cd68f5df44ac4b6ab4b05db53f27e040b4a16111c617c92a744e2ebea7e17e5)
(br 105
(pk 7 22 0x3beb5ae694bb4d7afd44ae2f9b51205fa237c56f1029328e17e58d526f20862c91e7df049beec090bee71957c4d12d577d2ca46f798d0f79e612ce4504d0a29bd4734e69a246af595e1f1377d6344a566becda52dd8c91dcdca8f)
(pk 9 38 0x4946a942d482354eabed505fbd55ba6387be70c7aa115391278f953faca12a9e76ea382fc68222f846296dd363b05f8908a2bc82fddb548ef3af9c1f22bc8f29ef35d996c12898f47de44f2e72da4f7cef95a04b9c56d098d2c5b472e61dc6a8a2f973e715aa3a27b4799f8129fbb41b0442485bc4f57c45ce6713de5d305f521f82fcb1bc414b2a95a290f4712103fe139c3d3b4851856d088d142f849267faf44a9d6f370f252aaa6e92bd27884ad6a99df6d71aa3ccd72a7e8d36aac6632631096f5617dae67295f711d96122f9a84da2b47af1a318d1d6a45b121dc7b9ca9c56ce816facce8f390bf73208ad3215a4279cdcb74515a4e0436a2d1c56f28ac3e7125ae6bb5dea146b9497ce27293978a28ca752512563050ad1989b9ca357ca4af925049b48ee60124a52d733bed7347b9a4e0d2be279d7995c2a9bc826a055b12501109c96e0c9634f8fe8e24fee74a24ab998cf5d1cb62f8123e2ddde73f982fea9e6efa77ba6d751dcf423b5b252b4b991d28961243449645469d290295f2711990d60d4baf0e9d9aed015cdf78df479a51e628663355fd78579bc0a05eb2b85aa0ed3f7d8d4c82d60c66d0a793)))
(br 186
(pk 8 23 0x3d6294a5966987c71c63df726adbd71ea35fb8bb97330457e53724bfb3069663250ee1346a1afc463e51c657defb8729b7c9c3e3256f7b1a6ee23a74648b3c2b441c4b2d3346a848c35821fecc8941b1b7c469ab181b4ef715f934fdd569456c3359f424f38b5499df921150bb376891a9ca79938d7ae25318d47c26475659c36eb20cc88953d339e40db9512eb1d742bf1708dbb3152cd7e3645b268ef036f5b92a25332253d1ec4a1719709a7b08fe0b)
(br 190
(pk 8 29 0x4b2845d129a78c92aeca14fd292c671de998334f07e0dfe3231bec7793dfe32a553079961f7d99d470bc7acd6fdb318cf2afaee5a953e821866b659aef2aaf44e86c0dfc6b992500d69915c67be3bc5a74f5d76092781ace6350c5d13a0c0bf8e5b6c83b706d993fed5b0ec8ef86dff443c86a323d72076588daa8316bb6899c1fbb2ecee05fbb494454ba450ef075cd769255daef74e1f8c85daa8a69918ba67419303e2fccc455769e2eca29e365ad3bdf62667119e86317c65141adf1e0bb68964c2e3b9b49e51bb24a0da104f9ca213faf5af43e174f533278beb99f62b954c96837d34d129661f23bedd375de5bbe8c9614ef41a8a6f0dbec1bb0c682c0be2e19a7913a305f1705f27ff8cb7a67af)
(br 194
(pk 0 0 0x0)
(br 70
(br 240
(pk 8 23 0x2ef95d8aa23d784d07d4ae2bb4f61b3b8c3df3be2a9342b626dc26330255f635093c338d19a17c5c172de960dc17d7cb04c05565851b5f14273a2ad2557d06d7a25135da4f5f91ff856136396b65b92c421f7ca3d47174ea25afbd3185d06bb0cc474a1a5288a8f1bfd76e1155eb55ad335e177cb54451ebb1551a19992e6b303e45ceb9905169d1f49a2e0cb334c1a23f181450ad46469cfdfbd258769422a521228b815f385dda1f5d987f897adc553a0fe44bb79fa9879bb4689c4542afb1a7e2173bb4e3ae6598c834d35ea2c9)
(pk 9 38 0x510dc3f8c97251683710cd1e9669d1a745a0dcdf75ea28ba832ccf662709b0769f00a35fd17f847144d486ae8846fa3d2d89ea771534ea3bc4a356aeca2330d09a87be3cfbf2deb7f967f220e8b9288d51d9d4ea38e68374e3fc3646b7dbe36f9ecc8d2698f0ddfe9312232b237f660b506e31de55bbde1538688be3bfcaf47787d13453ea38df46aad19a8da60ba4b180b0dd162b34d1e992ecc1a8334d251a06814fa2d1df5506df9625c77bc49a553fc15de38e62d1551259e34950c19a25c37fe9d716bc2633ef83aaf9a754e554509a6c896558f41e7fef5ac7be4f6d971477aaaa9c047f455da8677da63a64cc8bb1349f2daf4ebb5b52daf514d319926d91ac5157e8b21db6deb77d3a699057e55a202e4f557fa482fd3298c947344a309a6a2ab586ee4f5acc1b02e2bc35e205f91451a9f1be2312934598141be84f1639ff208e75e39517f8f8038da60368c902e1a39a269a24e62a80bbfdf51b5534d06ab512269664d454308a9f64ab7))
(pk 8 26 0x282f8e5a8e890cdeb7fa0c77c3a8d1a4bb9a94e5176d577370105c353a5992cc71602ff396bd11c8362861b1182f8c3e6d5d98e95e21a8ef0cdfe59a66f5a24e7e4c6efafb9b66fd98ba4f6f78dbf2df2da93706c057ebb28c583577bc4b35e39540e9c4aaab4ac33935da0c0ad51127a2c3e926413c615b44bc754ffb85f2f54ae22e81a4e52c6973892e7fe2b193945c63238f57aff09ae4a17d0ec56a84e7be211944bd61917f905c043a1f1941a8b7bcaaa600ec6ecf9bb6af90102c360b9541d2b0aa86c0a8d537eeab57cdac9119b7dbde1b3d18e8ade2bd0145aadecd4578e5983543)))))))))
(br 94
(br 102
(br 106
(pk 7 30 0x52f0a1e61b90551deb9a7783d14fb1a95d311dbd566d18f854a87c7bece1518a712c6ec4537237ca6731da1d93bcc203d4ea6a1e29992bc054cf093329cbd7383bd129c75143dc53c22571929a94cec3293868a3d7fa6e71d0c2b288774df69229bafcc52a511caf39a1c0a52cb387e80fc28b7aff4dd8d1e61d5b957667173cd0f51192bd377d99c44eb729b2b713)
(br 101
(pk 6 21 0x9d0d492bea9befad40576e98fbb9a537f852d69ec622d561c6c0846dfb7d531b74c92b9a1d364c61c1f88a9a57e3dc2264b17)
(br 141
(pk 6 19 0x5dabdf715191ab0cbd0079dad6ea60d4505dec495187c7b9f356360126ed05c4c247995f1e016b1be35afe592d4d2787b6b956185cfa1f46e158d7c466dfb)
(br 100
(pk 7 24 0x1f444af8663c33ceff4b41b795f1d3ac1d6d2373e3794abea23e57fd60ff341fef80efd59514bb4525afb11db3c3af174d76539983e2d7687519155f7ad2a4c2e288f8f78881433fbc045a0f4afc7c51ac84a5530fc92aedaa261f774f9cafe1a7cda95f3033177dba6f583bda199c99b779cefb9d662a0b87cceed61abebb2be3caf9b2118d875cd4f9b5df4ac9)
(pk 9 36 0x2540efef56a2b2995ca6e61f7999c4e585b5622e78dbc1f8f1b5f7fe7fc1adc33012271d44291f510252a3db30fc1de3ecaac5861fad92cf1b72e3c1f3ecfb544ea5ab20da63b92dc9455e15e89456c8df1dd3a9b89de2bf0e3fe5a941ca5f61ad1419df87facab4fb8e25a1f2a048adebe1b4053e8b02beaf51eff5cd0619ca95f8d8c2646d47af5f627d4a3513ee95e2b393694bfebd190702a2c056e19d593ea4a65d12b0f514612e544954c64056e522e9115b0c42671d044238141d4bf69602215e8fbb9a4f33b6bb495b9844ba76fb0d1f2446320d36f080fa7c4183478baf1af8a2c6ff34df75f2bfe37327b6e0e810cc88afab52bc641ead0f3b7df787ed561facb9f4cb9a97994c8c990f114add85c2886f5df9d28ba3d3aab112adf4a447518d91bfb2ac9cf41c79a1f4a4953e19a8bed5632c36aac4a7841736b1524b1a94de8f07517089e86516376ac51e32b7789c3254a71c8d7b5f289871b298128ccc9f378ec53753a5841c656ec64615ee60f440487f88033bfb5257a3788e9297b56076de7)))))
(br 186
(br 214
(br 106
(pk 2 2 0x4f46d3b)
(br 120
(pk 7 19 0x17a9f1b5251129824ab4fa9b2afdbe7b729eb9f93be1d967874367f259dafd3727a7e7b4e8c8dde537676bd1f758888e93e160f6b41d115f93f3f1eebe23ab4ef074accc5fcf7489da545c3a535ba99d112ad312ad6a66699ba8b753b3d99c8c94d9)
(pk 9 37 0x4c1f2fda73b3583bc6c835a5f9f707674962e10a5e97ade6295f62e494464d06dd0687d252d44d2f62c65cf82f5f4fd3b9513aef81b4dd128c8e83bc32c54962ef583ba5e796a1eccef3077ac5f65352885b48864365cef78ec1f74ddabf4fd3e7bab09cf9695ad26cef0fbbda50e0da09a50f9255cc42afaad7e9f49514b7edf41b9e2527a7af363b4fd96a9dd1d857d3fef89b2a329b89ced994327bcd8ec951265659f22edd06c69d10eb888b8a05956957d3eb5a876def34c6d2258c193fd694d329de44a164361c64a50cf669fbcd44092b56545d22676b8840ada7c93be7b562af4f5a11b5a0bc3b0467a2667291767c9e87e28645534d5f1f8da1f0922a9a0e6f7bbea2fb9f8dbe655a860467aed994d69dc44f62f3a66694f06b45f9160be3ef9257391814eb6ad3d9a0cbf9245d1711b33b3bfc203bdae58aad3be55e6b5a99b846c92aa6da0b73a893f1d8e2222bdd27af70f06d9f27f1492b0dfb7d8ecd63262a4573c3b690b8e9a61ebb2993dc20e0ef05c4d3a2d230589add29ac765373a7ebb27d1d9c794ef88a4a3ca5333beafe9071337b8941de66b7cc9df8ec0f156279fd8dbca09d8bbdb5517f6626e54cd565352b1bcc64add36464e25353d70acf)))
(br 234
(br 120
(pk 8 25 0xda7d4969ffaf88edb3d7aa22174cce0b6e6e29b94d5dab6bfd692adec8d27182be21bb8eea77ae7f433516cf493906cab25cfa89ccfc2e7dbf0423a167f97b3705a8fc816894c98d3e2219a48caf5feafb34951949690e13bdd73b2b42d4943dba9b9ecd2c64a6c8e5fa177f97e6ad5b69253e658ad76ba61997a973f3ea7892abfa43a15b45240cc8e177fa49250ea7efbd9e575aacd0d39555aa21ca7)
(pk 9 29 0x4f07cc4ac557e3a36506fa4b9f4ef14aa69244261d3f758eba202e27f3c4af3108d94fd3b75a7c1da514a705ebe07fb14eac70a6ee19623d5afdf269536ebec5cd3d3297b5443345d4a356ea89cdd3620ce9364ed5ec53edce263a348b99a8a1d13af93b495253e52910f9964522e9d59483a487545f73f318174a9f4b3e53e0d8cddd0928fa0ce55d7daac8847fcbf9205e95244cc8cd49231b2261db65405c8c9bac35535d83f282eaf95f5fa7a79d14794a55bae994e0bfdb5492898d6af8f79d65b4f5d3769b6acfb9f3bece57e7e36a4911f5cabd558435f4f94f144fecf1b6fd2a8aff512ff48da4450f6cfbba4df0c74234924a3bb191565aaadbde221f3955a510e538d4db3069439de729a72fc1e4a10d57ce230732f6288c872b42724a4f6a89beabee709d7f4a0bd8b6c160b94cce090cdbde23b73aba32528606cdfa499c4d06f1436644a183abe4f05d5fab1b67eadc605a94d0ead4907451b25681d2a17a23194eafa3d76520913517385d246ceeb94928a9f05bdb843e67db3ca64141afc07a52722aad92da9de119f8855f3e79ce75348af6e515ae1330f))
(br 194
(pk 8 23 0x29a945c9f517b11335062ae7e1d134a22f2c259b22f476112371149fe8ca51d2ba2e21296c5b49d8d394fca63453d9199a66b7979ca246e737bf194305f74b796a3d89f8ada6b57ca6b4b949ee10ef11aef0548369acf5ccc6f97093f53322b4f9bf29b4d3e8949ffdaad28ed43318f853f883e9fba72d0657c888b955257d3ca2632613ef96daef15ddcc834644a644529decabe112d52d06e515a6cc3cc64944fd591866f1392cf5341a9f88e897e2efb05cd905f48a6ff83673b692860d7d889c6be3a6a6ad8e242331b)
(br 106
(pk 6 24 0x5bdf0b54cd1b36faac17a56869d6d450d4d13c3829e363e38ff82f8c8c29ee64ed678d94dd128ca2b844d)
(br 264
(pk 9 26 0x8c91555689a968f4a8d608687cf8248950fa3b1f71b6aa3c137afa2cf2108ff81c5c9f90f3356276174543c6a95821824441c7755d7c3edb44cc825f29f2bba40e455f256ac6d4f7d2869fa7635a551125dd04d43e7a0bcaf394c9af9168eedef0552d4547635477b35a83369ec1d0f390f9ecc64a50e77851895268ec6cc1162e953e1f87994e9c8c94f6650dba9b93d26a764ec2e1f7b4ef2fcf61c27ada65373d87dbaa2bf4972d4d703a7f2afb0b806db49db95bee96af9ca7b9f8da2e4b2688c91bee6a4bff1bee1502e4d7ffd01b195d9aef46cf63b93f894d984b6fb937744b27ab40b877d108db423d59ec42575257d111980ed9e199ddd34e8cbfc9d9226de86d8ba7e4866531b37f95f32e51453f568c94d7b3f3fd448956d5a1e356e8f94e24a9f7d2febe72c19257bce3661a72b4a3d85c663ad3b067167e0568937254db2545f6361dcd49b91b9d1aaef1b3dd08dd34543e0f92516aa19fe926ecfb9ac30cd4aa2af911d)
(br 182
(pk 6 21 0x2acd3a0e1e461cc92caaf42eaebe885b48d85f944fd26cf5eb1873678e84961e076d46c8da663bbbc1561fce07532ef7b07dc9b3d56bf1b31b2172ef7b2992ba49ee10a8f64d)
(pk 9 28 0xb43d5a8d846ad192b0d67a76ec957e3b9161ee9835c2d33d9157fa3bc6cc154a9ecc0d8d406c1083dab57e8b09f67c3c1c24a9f528eec376cf421bad4fd06399b6756ca892d103d32508a6a19a7ecb506d1dedef1557e630e3252349156dfaad3f7282efb4aa7e4683d7367c913c3c3c5cc5e8c7a05df356bfff23d5fa76222b28eebd9aac4cddafba7458ef3ef9046e72ccd5eb67839481c5c8c9f10beca6a7b246d55cfd7e368cc2da20b9bb56bfff8d8d50cc2ed7d4aff4924dfcf49ecfc46e7af94fd7ebb96d0c1c06cdef922aa3bc6ccf6655b5f34cafa4bb50f79beda1ee8a426545ce368f52a9a45e7236cd24a3045b3e364fcb3350692bf22ddbfc8da1b9c1f95471db8858a7ead076c7695017bf499555b1bac4545c4a6cd69ed96ae1764a9993422ae88d25f20cf4c3c22f661b61edb32554d156e22d4456086cd6bb2505c382e4d349b5ec55c3e7e558381b7fa8a0867b3135ba7baf8cde770f7c69cb3c1d1b3641192c6bd0b98aabe037ce0a806f678cd4447fe6cf7b37c98da636bfd247124cf89915ea5a954466f39f62e69367bd9a6551b453967eb655fdd0d4d91d)))))))
(br 198
(br 105
(pk 8 23 0x7c99a09fe8c712907e57e7ba51083a3071ee9453470742a6773a54772bd7666c9295c9cb1b0f9ca4966ac537690589c772089bebe6be23b71a86602e298cc61d21add4cb9fd2363e22beaecad4a9dc71139a9a58c1c245357976b77204549dce28fc1f0b71877db139cfc842f30bb142d532bb6e1f05a377e54e8a330338a5d877b18e2c9a21164d294c3efa337744d1b1ab69f27d29d2abe0f560d71be9b64e45416bf0f8ee8d83adcda46e50cc5684d2105)
(br 120
(pk 8 33 0x52b9d1497693ee5e2e52989c364a6c54786792460b18d173a02b928666833d9f3e4f9124df94c1ffa0e450cfe5b43e40a8b6d31b882a733e54f451e1215a0e8334627459f1cd7303d419f70dc909fe4a60f370cd1174e7c5325ec676f27cf18a054187c4e494e9470e398b68c6a8ada3b937bf7d7c82cbf0fd11313b0627511994c4ecad0ad46127b6aa3c8424c58b0294c1d06f904b5419f2cfc6687139562273a0a8b5fa6e6afd4fcbf1b2222b4dc7f22a37dd383d52458153abf7d2d1b64cf93a7329a0d44dfba1d327e57351293d8657b6cd6094aa7e9d1cc153933bec7db51bed59f7894d375f8c7166e93f62e5458568a8b414c6de6982a9bbc57f7336fe4dd8f395183886ac1c71be48df6a33e83495d99b5f)
(pk 9 30 0x45147f11d82a72db7399a69da5f62102beaa7005cebee2113e252daac330c619d88eaad6e8ada459fa0dca19f1a94381fed19575f0d9e8cde4fcfd7e9d02fb54e051db34fc7d063955f9f10c90428ca1a4afa3b666d63b10bec0b4a3386d8b92268374df7ce36a4b344966a2873e916913eda92337b0467f745cc26b9876195ae9889cf7e5ceed3e4943a9ea76138a079504cad38e998d929a268eead41527b85161d7d4f4e4928df7cfd9128f89f5f085ecb604e2e2aba0f47dd06026b22b95f83a8e4f0cc45f33f13b6f09a21ee0d4ac6051b44950ed5f0f89d8c9e728d44779f3341c3bb1f394774d446e7460f1d0868f4abb5140aa7459a702be81c853752859f736d2255cd7ea2fa212939f90f96d951d145184842e78328cfc028adc6f9ab0083f2802d3a0d3bdf7ba63b89a0a8140f8ce4426d0e9d76e378f826f39a8cd4573bd86d8ae7dd53)))
(br 222
(br 54
(br 214
(pk 8 24 0x442200912bd3f2c95a521e33ab25e91737117517da0c2f45f194a756eafa9544de2b4fe2ca39378d870cf3a4882c63bbe4156d473169252f4c87d2404453e8d9775f6688d2866bd0fa7ccd4b51cb192672c6eca553738ce4c249922a9c6caf516a53327f846346daee239cec58914ed0db6a2e8d911ca626b85679164de5aa714353134ecf66b71d18cc866f62959a2eda0c968e50cd305544f66a9dc2b738471563513d9f25a38ac397dc4d4ecad)
(br 234
(pk 8 30 0x34a7ae14fa7e0d68b3decfae32a7d321f3eafb88e2ac5ef5aa08eda9291bbbd3e210dffb236176911dc21c8d85d3ebb61bee481dfe95198956e6aa5bd9735b1ff56bb20adc7b46c2f2ebe3da373f1ee88ff190761809151cc82db135babe461feb318e92ab1e713fab4f97662e92de3eb6cd6e0e1f4ddd62b461b4aae94a5211a694049866046ae5d7c6d9229fc81e882ea181f9c7b9f8c60eb76d9bacb79d9471329b4aa706b5453b2b53efb02e9e99255f6176ebd69f11c126743b5594d712aebecd6a7e9d89a7b87f25)
(br 254
(pk 8 28 0x2e66f1443c7497ac2a6d987c02c646e4a2543cbb33668219c559a2d6daf1cf6bbfd63665f744aaed55f20a815199c967c569d664193663a7b318d78e36692961f6f82a2b464b7666d99d67ac66a2821d4e0fa57746f7bddb98d0f7d57c0f1db661710f0b96db67b3192d57d63b8399ad30a76565d982af5a86073533269b6d9ad0ccb3dbab765aa8a10c7738adde2d492686cead116e2b8df2d0d3b0543e63ab5c956e191f4bf4ba9eecc64db36eadc36756be71c3ce2aae9cc5d9b685d5f73adcde5b55ad0c3866c6c74a55e8440f4a66a2d7a17137cb6874496365741ccd496ebed1baf94b3f25f3ca9160d98be30757dce5b4fe894a638dbed44bee39b8aa1e1b32b4b636cc39bd5f4fdce610441db55f73a7e2b40ede75b430b8753b2b1b66ac56fb049a70d995ae75ea0ed3e1f16a51d2a4d71)
(pk 9 28 0x1470f815a6cc95a9dfb378a1d9a6d26423eb2f1cae1e255feda54f2c56a6ebbb986710b6c91a6550f8b690cc150faad7a758d9a55f4cd13328766f4ec5ce4aa9da18cbf66225353d4ed3f43b37acf1b663a31a95b46d215595e43f4a6e59eb72a70e119f9bc0cde388e8f29a1f54fc94ad1431b334c3e0f0ed4c5e3aa741adc1df61e9f877ec2b6882b9f108094302abf61875aa8f010496bfcde19ab07513d6fd98399ad28f921cc1e6e55cfc56c6c28643fe95716fb4f99a5f77ce32ecc7db646e6e4aa3664ab6f4fc8795a0bd12361dc426e9f01256956e8764442bd27fec878bb6b56a266d7c0ba958ea75de59e6f112be01333f27db41f191d55a2b1b66cd7b16edd7fa7577a10c4d57db6632927582aa9c66cabf66337d6fb0ada27b074dff3ce0071f16a7d3b4fdce7b1a77feba9c3aa219b7415038b57f9556fbb35b8412ac1f2b71a76e157c2d5f217aabd656fd989a2ab78e6cc69c10cbc74addf9ad))))
(br 18
(br 100
(pk 6 20 0x26e6694f1d4ebf5b8b898a6dd24bcaed34fd92c2a9d22a2dca0ab75feb7ab08e050629cfc8b4b74d8d379f074898d5f0e0b8339f6d)
(pk 9 30 0xbd1f39d3b2c45cce830fa7c6d13bb0d485a4a3d58b1952209919fcb0716d1155cb73a7fca5e8fb8c8843f255b495e74ec3e9ae3669ce261a87f4a676188629f2560abfd06108f8a5fe4435e52967e61dba9976048bd7cb985335171b29d5babe0b848896dc29fd104c322f4728e44b639db655c2d25eae72c4bc63e1ca2f2ceb2864f41b891446a712e8f3f2ee48d3471104a7ec77455f0e0289ffef0c3243bda68e0ab7bda194327af1d53ad69d61d1e95a073940e52873496ba2b441d87aa8a6d59cd16b4e8e24b3d55a0905f482f5f08cf95619b95064946cc45a510b9445b4129fabe9e826568128f3eab4d93250ca5fadd7f8fee524ad9e52930d895494b6d2e9c38ba830fb6c5a8b0043172122e7c86e88ad63b1268e1f16ddabe2945c7dbb6c53b1699c95199f5243e2e7acfeff185b7472967ee51bac7479f157475d8990a89769d8995a1debe6df711245cb6a222c43252c17c6f941be98d4c9e9f1c688ad8f4952226dd4eea7064d2a573d4ee54f8892b5fc619ff3523d1903afcd6ab73b485ca60fc582f8c8a91de7f08cee8e65a93b17131583b9de2359609a4c0926676f0f))
(br 242
(pk 9 27 0x3678393daaadcd9e2e46eacff634f22e8603e3d70660e4cd9eb64f5d643d2d06bf52aad03e995056c3b7382add7ca7cb69fd110ef67a254a8e83ec75555a50d6ed380a0cc77af12ac3856aac2e7703c70a9ec895a69fb798c3aafa4bfd442edd3c4560e156d46f15a176d6dd2af9bc706f0ac3b555f2e515af5a993e6f01bfa0f87419637a6a4926889774d383b4349728db32b556912c3c2b9f0382aa18cf6e6981f6fdcc9a4fbe83a0d0f7b37cac946d68e1d7c9a6268c25b16fd60ef5ad70acf4dcaf83e6d9a2c77351349ef92862c94ac592cdc1f698b769a6e96d389fcde362c9648d387bd7fb30b25dd25438cfc6c1c42af85d4a57ef48dfc9f32f193ef94b9b82a46c2e9bb846627a599b248b449672fd27a954515c2f9e739487fdb9dda19b84156ea891725a49b9a49bcf471f9c666b7525c22e4ddba0a83f8fac73f2c1914a316fb3f0389f1b2b6a70d346d3f55b0edeb41be4eb298d30e7b20bc45f734c34e366f6eb67b8b86aa7b31bc1b6d40e35e1e0eab4dbe758718787e7a9d6d6dc969f457c8b43352b6a025320bc4a6aaab73adc27b27a86a9dfb33d73721e4dcb5)
(br 86
(pk 5 10 0xdbe43c56a7d5c6c99edca9d4905ebfeb043561cb683)
(br 4
(pk 7 23 0x1f41c5321df392a2e1981d9a73cb2791b9fbb303d5a5b4189ec57fc3c4c151be5341a58e21f7d7db36ecd0ecf6ab4b3c4f1d6d066273f153874157fb6d8c043ea3af1e365b0675fd654e1ca9dec2fca337e4ab074e235298396cc753f2a541d66be42eeb14d471b63629997da1e4fd585df259e71072b137a9cad)
(pk 9 28 0x15f09f3c504e28b8d4127adec82451995d96832c7ec1d0df298bbec6ae2acd2dcd3ab4329e0bc92bf3e257d692711eb66cb55a1d3ed3c8a734f92abc727866f96ec6dfeb73d953c5c683012d9efb9d6a3bf66929f55aab1b2dd07135feb743b879144f669a95635b3404a42eff491b2bf077caf1d156fc55b45d9866a3adfd69bb8ab5556fd9cfca9ca6a8a285cb3da18d91337af1cad0075c87671a394b8a865f69b89a0aabeed4f31870d787d4e59e17e132d466250c29f94c7432f6279a96f569ae0f8ea367b24a93d7d30b83b85d670adf285e3fac6f50c38c9512bfdba6d9a7df24a8ff3e990fa2db6eccde4a9842d4b1af9ca4ab379c95fbc9ecfc8b638a4aee91689766f9248cc517711cc969f334dd3980be9eccfb0e878c9586f43df6576e1bedf17668b2b25baff5b8740f1dbc2a0107c7754e6f29a1d41b91516c908b0f44a03ebc626418cce5ff1c68833510a9f7e5bad303a59571b299c2b3cf6a2519fad8556ddff472974ceb5294371554e0a9a6a2c6534ad1c41f075ebec734fd5529bc4053d14b669d5a3ad0f4fc9a6df))))))
(br 101
(pk 8 29 0x4524499f02a8c1c9fc60211c9f920558c3a1f4f908cd198060c0ff7a53ed54edf630a7a354b230eb0f6e1b35c0443f44373e5d4fc6d2afe905b683494b45ee98ebe34908b8a7ff1b31b7506924957ce724aa4bf0257e0cd70eb1a361b2a43f3f0d9cfaa492246f0c7685526662b3d68761da5ec4f6368760e3529af593e3d4f1c83277aa2b5ced9e494455f011353f3188a9aac8db893c1dd653aec4d0f)
(br 234
(br 42
(br 105
(pk 8 23 0x2c6286744e3a766d4b28e1b32b4a69ede6aea1e9e97b3b4525c9217f8f71e07dba2d34a9cb392f4662e7a7fd7f57aeb145277f7cd63643a5ecec7bd3d3adba8781c0b2402e92b48864b5310dcd2422b4e464a7e819fd02833d2920bad436c5fba517bf419d28e6c524525687e9db770c8ab9f386195642f7a56209af9562121e3b81b234dd1bfa28ee29ba2aa2724a8540af38a77e5285b678bdab1f3ccd2470e87f5f1632a1f46d12bafe4b103d29c8e70cf5b0fec3e20d7ca56d0cdf2cd)
(br 155
(pk 5 19 0x20e53a3856f3ae62ea7a1d79a546ad53d83f79c54fd3e7d9139ebe09)
(pk 9 34 0x2709db48a8c8bce11451f24f344692cd55b48588ea49187cd6929573f335cd0486652ba62d559eca7551e0ef3b4cb0a464125348a4a8efb3ad1e46e745690ef15a454196cdf227454fdd3b7655ae24910fa90cdfe0fa33e7e9f5258c330291cfb69dbce73984a69ae9e0e3f211495cd73b687d1e887472492a456eff07fb2287a233e6944ab887c8a9ed62494736d809182c1ca6b741ec543b27addfe8f73d58d52252cfc049f8e3f3ce453511bd9cf6f3b3e4ad033149155b6b55cee98adad61e1aeb6643d157355ad5874abfb1db146bcfe7c3a66b4bd8191cf3655a6ac8a9d7f25584d7c9602221d7d573f3e695d31df7a38972ae2494ede70e8ad6f3b5ceefa3c12af8b43ed50e96cdf66311bdb6aada484ab7d7f8664f51c3a8310825f6f9335a456ac44fe7c30330d7167dd36d114664224bda15bf60e450769228390c912b24d6e6b4ac40856ffabe57ddae9a8e2ed58d72b5163c36fd3355fdd28eabc33fdf60e033f2293f5f55b54cd7b8d827bdf7324545290a37d39c74e747ff94b8615aff8da0ca3a0dc89471f39c5d390f845bcf61db700be9b48e7e63dd53)))
(br 106
(pk 7 26 0x57dcc671736ac498df0eced984e365ea96ed248d8ba19ac5cd43bd20bb49bfa68cfce1257617e4a73df9155e87c010999510e010efcfe5eb79cd52abc3bd4d1d1e9de0aaa711ec31769295ccb3c8ca66f9d8de8da6e0e469223bed3bc61d0ca9cdf9ad11b0bcecbeeb74dc641de8941dc86f143691747a1e1c4d05784cb5395fadc612c94046512953e93350ec0a4659ee166b42c8d89aeb)
(pk 9 30 0xc91b8d9252bc974a139f0701619f7db910cead763db3ac5ce4fdceb663ecb7fa0c3321f4a57845251dd7a0e32bb51711f7cfdce8dc22760131a1f3e43e958646ac9fa34199d7e4a875ea8aedc27baf93d07d26ba364227639134fa950f298fb4b3f5b9174c3347b9eac9dad98470caf909628dc2676909276a422113f8e8e2cd21e3ec6e7ce38ba7b11dfe19b84cd5d8994875453ffb13b4fa1ebf5d8c9c5f73f923543b8c02a513dcc5a0a98c71a59646f9ae139292c43e5d5b8496551bff2c51b5599c66297db84cebf1742263976324950671b46e727daa52364315b129017d952d9264952872c4b722a508c91ab2a3a43f9a4aa32543b9dacf90848dd8443a2d9b9b62dd5b83a992445ecb128fb3c1dbf33b9df65cc891b92cd6d01213296aca6e71b3964b2f439a78c06c2cf5d11199951c4843f255b4fa14e5afdac0a6dde99ac30fdcef63d96797ee3ba18ad4eafbfc4d96a59e0ef721302e8afc27f60a9a6be9b9c8cb75571b36c33108152cb3c3ac371fd06ed9ec329a336fce2b192276711359aeb024f6a2ab25a98844dbd0f17)))
(br 54
(br 258
(br 228
(pk 7 17 0x713da36726f1927e057a2157c02a4ab8dce5a2c0a19af6ac23f60cc55ff99d5f52cb055ba2e24a559934e7fb6a0c0a8b36ca62e19847761e0ba2d7357d3ac673446343d2db4e4975f21f3f22cc95f7b69519f057c3c1fe8ea416b98e3a9ae2133387c2a54e6c93b727595ae7)
(pk 9 28 0x2948a8d917405f66773a892b3e5353d1aadaf62108ac4b6ff510b547a758e8452b3b378a536a76cd29be89b743343c42a22e49294fbe825baff5e8da33014ec49405f6224ca68f61884f6a31b27c44920412d57dcfc929626c69f11af9733699c8d3f73a9471ff0bd581cc629ab3d7e06cdb352a49ecca3baab45ea964b19a6716ed4e131d24992ac662e36b44053e17a4daa66d2e74b58c91dd1e2674c5eacfa3d10541fdef28e6cb434dcbb0fd37135348f13fd987f2b0e0736b459ad36cd12b7bc3ebc71b7cf66a9d56a9426e154f8c569bafb8e13fcec168f4eb43d0ecad19a25c3f67816943a1f5ebfdf52415173d75f4fc5b3ce9f1a5c2a38085cff562acfe6682cf70ec8d9a6a79b85b29e99a5343b53a7d620ef70a1da1f9ad21d95a27ba5375899abc7555b6636cdd60e95893ce6ea486621388baac9fa4cf8aae32b41fff55ade15a6d0ade10ad46f49ed3755a1cafa9404f69fbfd472e6569b4a652a9618757663dd07c6629924543))
(pk 9 36 0x31dccab3efe53713b75feb719338a529dcca4892a3312b68f9235f2be38a90ef14ada12197287605aba9f02a0d7a7b3712903619b763675b1295f69aef135763257c64f7de1e2ae36e46d43d4d456e6cc057d197c8476a22aa68b1d0170f43b8f4ab28c6cffdd0a91b236536d0e4b4a91a8ee9bfd7333adce5bc6a9109ccaf48c42a5236af95f964667ab23c38748db79f2a6c35da8b592a08d58475ca672465238990ed2aec958d9f3375ea3d45f73f2540e57af576a547a672343d7e23a7a1d0102b8516e69cd8c90161ff8afcf3850c8c65ba9bcf88e3692e77b0b8ce4a8ba7619bfc4e1d054a638aa71bee69232f581e540afbe71cebd177b294892a1623014f94a3dfec38d88d1bf90bfe77bafb341fdc48db1a1d8583bc4d4dc1539074cc4728f25c28f4de37a3d4ed0f46cacad))
(pk 9 24 0xf59ed256d0746c8df6b0d1e211b7ecb9a98d7636a94c386622727b8a3d8a43a71bd06642963354d3b5cdba0b172e639e2b193c428da0df623db441d1146c248d81e8cc573e05d9a228b5f2dc1c36cb22ff0cdce17ab2ad24e2e7519f8a9ce29e26a1d82d3b2b446c427b1efd68a1727f45864b09b7311530b1db3b702cd4de3886b1b08cb29816f62585a0cd315ae41a938544d6ed4e89407a0a5f7077aba029639bc442bc744ab7134a67bab48b05dc83d22a3b9a6def55aff135d9297dc6a896ef02cf6171ab7bc9e7146d3e64d98bb331fd36b0623b51575e20cdd9905a6afa591513d143d4edd7fadc897f6639bad134560b8786cc3883622cfc143999950c93f0b8d865ca0cc753859ca3d5121ed3232fba7a2338c6eba32502c9a1470be2be6388c95a05cdc9d630b8e3f48ce5e31de036150cc4a3fe951293f3213d10cd1bbbcfd9958565d9b88ca8ede1df9))))))))
(br 106
(br 194
(br 54
(br 133
(pk 7 25 0x21b6307a2b0fcce021f4f81b266d0bee7b9c46d250be956e9f51e9ce730859f1bd252b583e2f2bc6cab507a2b29ae2a30fd82dc6c9b9ea57eeab33c4953f994ae73efa7559b412e78982cf8df4f8c6333c88d917a26251051be134a5a88ba268955b9e8f1715c0d99)
(br 105
(pk 8 30 0x118cf457eab1a7367b4e7ba578b85432951a6e1f1394bfcf2db1ec423318e96252fe881b960cf0ca58f30dfec1a630cf619b67b2bf48d7765fc8669da97f53d29e4971e1fd784e134f72c146da5bec733d87ca667b34534b6bcd279fd8af676d421525deb92d9a34d4e0d867d58ba33b4d88b3c9d2857a23e3dc49e4e31e853048ba06ca4616d477029e7f6bb3d836940da2892963f612fc795765aec8c4266978bfa31b)
(pk 9 31 0x67131cd33d6d3ab147b9e8970804a0c8e1f8085f6da7c5242e7e939f1211398e39ec9c2356e77d990cf793fd44133b1c899782129add8f4a0db08e7ae67b0c33510fdcf73ac4af1d9b5d764ee91877b66d62f6866b9ff0f17ceca693b364fbe119b7e692dc6cfbab13b61933929ba773a745d067f674b9e06c6c81234d26bb798d7d916953c3c730cc5d73dcef662a1333d587d8b5265e13692dc6cf35ddf9f7c3fb88287a76ff0cd4576e7ac51b35c49448793791af35ef74a199b5cf738af125346ce506b13c990e7ec4c33d6d3b528c23a3646cfe670d9e914c3d0ec27e6106764487d5a257d8cb888da1e9622e2e994ce3b8465cf76429fee5585e7f2accf44373c998a85f3a55f4d5fa315687a303671190be7931574dcf4dd63a68e35ef23c9efa60d1fef6669b4affb1ec7ce46b986a6fb20aaa5352d474a76448db8a8ed84a7)))
(br 44
(pk 7 28 0x6cc9b89046154e723df98248fd7b9ea48f320d1b229d62ab21fd335ffb9fbe19fb87141260ef19b982313147b5b3cfeca69e7c20b56d42fb95ceab10b1806e0d6825d37dbf75cc53b85af33c33de47c7286ab5ec0f7f79acb333e6b7cea71b2b174ca69134735e0db8aae6ab3c8aeb62f1d37b8d81a539c63d)
(br 170
(pk 6 18 0x4516d6a947967be3ae6e7b9d62b7085c5f2bb329a0d08ec6520cf1b33bb9a3d73d3bc8f7ec8f309862fd6b8547)
(br 133
(pk 6 18 0x9291b26e7f4e8ae711c6c761769177151d98e60bcb57444822b63ba51c42e41a3b236d647b7652a98ae26fb5288aecd86ea9c8286c5384df604e3b8d93f1429f9e891b6932b7)
(br 160
(pk 8 21 0x1b09431b20279fee5b4edc2979ad5d99fbc3b2c949e14343b8ef65a89c6784e9f34c588405b6f16314aff46a188f983e691729c75a8d9ed1a794a0fafd568c69d4e13f883fff8ef5e286e21ae94a6c67b19298d432bb45ae0cfed44f64d73642d38ad996a29ce252bcc5c92e310dc1736fbe38a6ad4ffee06c33cc94e18a3cd4a8cd91c3d6b4f493b2796d168b5622ae86c132346c6cb3b848a44577b0f6a45d698f547679153bcd1be507ae4ecab4f036a9d6ed28f43ffb8d204ebd16948ba27b19c7d568f276f22e3d94f6b44efd21c574f5abc7036a9cd3d7a24f6a3a299)
(pk 8 30 0x18e36a27113036d20a765a9c7a755553943397f9ad377393d14e57b3ec5a5ef6bdceedf30b7e6eb4cf348360363f7454e81b5394b7e2d4ddcef7e68dbad8f4f28cc76b13f729a0d39a668ae0df98a73cd6b56d191be14ec06f4bad38a903653b4493ca553c6d568a8f8a80d6bc0dbf4e944d87b5acfb4d6b9e35ebc7aeb4bb30867bf735af791e9b203415fdc6cd4e2874768c03743611e24ed1f711dce8f6bba6fdbf1444a6f9835a36b8bab174cb60d6964a525363d51da253ca253b844f8d9c62511e9f1d378dadd1806e89453881b63ba3811e24d99182ae103629d3e86da512be4d3af5d8996347325ad07d4a0f909762310b6ce5b0a6ef91be7c7974a1fd7b8a9c7ccbfeb40fe96bd53aaa9ba2a3e3608ed3453b7cb84a68a70d2fc8caf4551db1d8e6e111908f7451ff60a78f51b29d1d567917))))))
(br 196
(pk 9 35 0xa70d38caabcda49e1e2d4e834f92f339f373066671106be53b5692473bef9a564a59e29b6cd3bd8ecb34778393cc3298886da3947bb29c3d560947b4ad698a95cf36717ef8bad746cc561e54f4765541b00dc87bac52ae3381b7289dda62aab46b98b4efc951e767ef0ed1de44a7927cfbed0c5a9b8caaaa271d14b2543b36cc9ea3b0ae6df06db0af51de0ea3cef06ce361a1b329c55077c3618e1e9ba3bdfb7dae87630a242e57154c541de3229e1b46e2503158d8aad0c8d3bea79da5a1da3bcaec76fdd128941d472783bdb09d6a684fb5bd68bb346c5e92e514ed0dda462eced12a77b1d839b664f695ef0442ecc27fb9b33ad0df7d6b4b3ea728868aa29b1b9da778a776a295ed25929b668768ef51d8edbc73524171791b273b3cbecce23df0bd7bc0370358a89dc6ed6857dd9afb91b309fba1b06c035bd6aad135a7f75713bc8d7dc0d8bc037477b79df4143b07785e8dbb514a6fbd1defb18761098711b9d9be2437f7c5e06cb3c825744a294dfb83a9a29954eb4ca2506769ef8bcaf03e1bfd944aa897394cde20ca65b271d10cda52e999ad851b1902ae637fc85fbe2bf49372bb5168e2efecdaf3c764f3f806a483d0fb8ac77a1ffb81b14e5929662f3796d7662a96794d686c771e8231b8d)
(br 74
(br 224
(pk 9 31 0x8c2e06d28e5666be6ee788d3d3b0437abf02835f6222d7d3ecfa0cb37b04ef6170a8e2a4e77eaa5994c1b06b27172ad9bb841a4fbd9660f755bd0e331ece53720c39378940d966279d20c1ee6fd3a33ac8241870b93cd6e147af4a6bb1f18c7e1e3ec77c382b5574c77eaa3ec70dae6ab5da4f454cd1de3f87d86dec0bb6df86d3a1c0b874ed5a37a3bc2e4482a8ef37cef459c99e291df7311de1d56a8ecbde6f7d5405168b128bee894d91ecebe2a536343fae786e1eead8f40e14cb4b6efa75ec4eec957344ae103d5af90d0350d80dfd41a7512aa934230ed77ca25554e42e275ccde5350431b3036e10172d0fba711dbecf6f8eebd390e6f70835da8aa3b86da6134a18d982abf7c8f7f40da256638a8b87d1641477aad87d105ce76bef9182a06c6a1b1151150d6b0b81087510f86cef035569fc17aabd8f64e4364d20c1f8a91af110b4d01a1c170aafb80d517b13566109db30bcdc1ee34cf758a21cd92abc219ea682e22d8610a30f8685befc367589dedc57f701e1b0541b07ee1dec15fb4ddc55d370a2a3c6cbb477c845dae59a3d477c4a5561e2fbbbf3b0ecd3c8d3d85d3ea51089a598d9c494a30c5e882fc21f41a7c76f8173b9084216fd7c9)
(br 234
(pk 9 30 0x2b9d99b806e8976aad3485e343e228ef11926fd6b42689c5cae8ef55a2229a889dbde3ed9ef64df4302ad9f554ec02fdff8ef6aa868eb36417534e4b33ebfdb3c82a2bf2cc4e36f937b5a052ad571b2534e72d5c2a3883b196a11d477bccf3b669dfdf75a19f12d0eaa46de955238a365c2534aad1c03720866313a4b87be30bad1b2534efd1c821c77867cdd1749d6b5a1ca3b4a7633ee63e3abc3c11ef82712e4b0f2244524841a43fedda8a77ee76e06696cc4fdb1a0930dd6e994a4dce24afb1373be3c78c2d76bc7d94a422382a2fdf167ad8a4a2a501ed5d824cd3613eee9b5c616be29df65ae93b676f63610e75d1cfb6946a2a3cd903dcca691287a7d1d8f606c9379289a955c1ad751d6e30810735a17709346787ab87c5b7642a723ac75a333869c94fb5b28dd89d626701739624d471eedcf66e10fdf455cc4ef5bae609ef9c8d93ad129f6152bd1dfee5b8f88a4a7796e8dedf44e7d6f7fdb30cff8e11e2a7b355a056aa364aa8751dbbe46b902d7b0faf042f7fbae65346beaaef9d6e2a01b966bb13784d7cec01325070d1d68ef894aab6d3bd5698f5efdd1289a9d9670f0cf10adb78aa89ac45a6993ddad7a30cd1e7ef73453ec6cbb51e8a699db34ef9277e95470f7fbbbe877a40a80dcb35ad4dc1b)
(br 244
(pk 9 33 0x3610399e6752af45cbb9626530a745f54a9f4b037730cf03626e1b8efc4aeb04e885cf662b6bc778a35f12fc730de761a692843175cc4d8d2949d08e21335cf24a8f74d15dbd388b5cfdc5c23af30dd6e711a4f3e5bd2c91af1724829a6b741b7bc82fb086f8e499615a9bd85991de1cbee2baa80ee151c5d158cf0bbe8c95f272b75eacfab40acb0ee69be8353ef8edef1928d9bfc4f5e06bacf66139a6db78815471b349158b3f5e75a7df2f8e7b3286ff39056251f01f2fbc10c6cdf1eaabf7150367b355ab7879663f5566b5f4f663255b8ad96ac372fbb1d89c514f99afa3ecb57c74218e65f707e5a86e2a03e87f6cc6cc92eb05c9a2fbec2364e40ac4b1a9dbf720c1ca52968c94eac4a33e9db9ccebb1ec981d7dc17530d0894928fafcd34f94485cea53f672586e19d129a621738154afb1de2b0a96e6cc1726c69c96ccf12c7c2117529cebc0bebdda8a5994d3aff5103bd8362860ff443adc1b7303eb72b1af159a6fdc2d4f663e921d96a06c6df7c8d9aad87b79553bed7b8573fdc0eb334df1c4d89)
(pk 9 29 0x2fb879df556f79a630ad6a1db613be4d410c82a5143c60a80aec2bf632cc03744cddec9e5346ca8e5711a8da433eed1e269209bedcf630cd1e210e5345a0566ef8e268b9051492557bed7d1d3b0ede9c1b3374e8ef1585d12a587d5693a1f2d4442b0ac91249a5a02b5e891147aad2bfc77389815a511b24a57d8b95c1b37196a8d0457def02ebb2122628889bec0f1e330d3cdcf8e4dc6f6b3c2887cb515835376352b5d3b27be3dcc0541bf1c1edc0d80faf0acc609e481ed17389bd93514e4a1924393303773209ecd5c3e2495d545199a4c493b457da252799d4770898cc6bdee940ba7556bd9051de7277c2a3255cc3e365470d089e2a2befdbfee34c221432b61c6b5dec8ae5732f45d76534c7c2530d9d28464da2554471dfc5492b355a3d87d730ba954514bdec763665341edcbb0845d7a69ba79d83da7464a668e622bb92c71ab9a767b3138d9be4a19cb5f86e11c951635cc3e0eb70d6f))))
(br 54
(br 224
(pk 9 29 0xbb33452dd9bdba6f130c7c6cc0e11211973c2f9e41f87c9236a411e94af74ca5ae1f5308a377329a1ec389ae9a6eb99f21f47ae65317a89a499affb93aa4a3d333c8d899b2490544d29a1e6cd6c4dc9ba636562e7a4bac46920fa9588bdc8674633ada8aed3374c2f9e556e7ae65246e3e241989b0d0f7ee674433bafc3e9bb9e3c8f37a26e7a97195e0cc8dd36b95e9b88649e28d9b32f4d926e61a96ecdef494a1a5e854eb17a89c8b80e4dcd478bd243202ee87cd215f85f4fa74d666a4a3c7c211304b391b5decd0ee63dc6c01ba19347a49162a176bca6b78c61aa2068b8514617bb34364e91288fa36151bfe40d1b7e4bc216917c916ce2b25af269af35f1b5169a1f3b092210eab1b2e78880a7c558ba1e23c95734ea94bb4f1ca6649287ae6e99e43f4f8895e9dd7834325547f218de951179bc6f7275a27848f290f621d2c392b98054c8f2f1767a45c0f0f1766f776a247c484719ece0b931edd646d4d0bce70847c092c28dec67b10b815bb5cc33cca36534c3e781f26e7b9cf2b15dae6440aa923d1be16f8d)
(br 86
(pk 8 24 0x17bb30c922f7a49fdcbd6691b2d0e39dc0dcb05c8daedd3bd1681bd702f7b6e0662fd341773e2501ba511abb34b0e0d134ae2d2ecc1b44b4417232608eab442146d3f247cfb03feef8e322eb5d1288a354746d491b2aff705e8e9dabc05d1e88727a6231085c90d243be381446ece4a551ac2e1e81e83352e19a7669f60bdd99a74deb513b174116782e6f7937f7d79bde07fdcc8cffdc85d946d7a2d4df0c2f8248862e271259db1a3d3e61937c711191f066e7a942f925478988cb7b0d37dc6ee619e2bdaef617dd351cbb3735d326226352d584cbab11efe38a533cc8ab32a58f176667a93e3afb84defb84c128deb47b06c04d18d832eb5bdf12aad06aaa06d6f7353)
(pk 9 28 0xc3b109fdc8259ea3b44a0e322e80efbbfb7386c948cf735588e1f258b846ce9d866b161ae652a51355e724c6d920afbba3a8984091a6578a5e53bc4774daeb99c85c9b785d13b57b0c0eda4ca6a494f3c720b8bdbd1b0371e7d9771f3304e21b9dcd3154cd626d09dd946e68da9871caf29a271dc14f9a4199a390562a56f46dd356b4e49b0c4b1f194199abf52a8978535cdcf47ab049473b335a488e8f2207782f077a252874734c734895e1c0f3736ba688e17392651e36b15294a4a3caf1239a6d0fc044f3b2e68dd5a95ce217ee22a25323077a2519e0e32fbe12ec4eaa6982a0d0719175bcd6e7be3ac4bb35d89a6f0ec2b535b09db3315117d8d94cd128d855a945dbcb7b982f248db5a6e3797883e15dbecc9c31219fb09730fa4becf2171b2fd9b613b669987038c938f51dc69d3334d346d334c543310c33cd0cf4d5146c42c330dd38e6b7913a72f1f1bd87d3264b3b300492a95bd2e3c35fce6648451a460551e784eec59f332f48d7617cda0951190fb58de2efb7b)))
(pk 0 0 0x0)))))
(br 102
(br 214
(br 54
(br 121
(pk 9 29 0x16ae615edef3bb344aa74cd6e4bf36919735ecbde994d5888841c637dcae5e43cb5cd11c87abc4e133d999523c04ac02d3ebaf95f5219dce8f7b1cd167dc3c5a4957ae6ae669a532412d2b15e8ee7299a245d2bd737394af1de669b5f0eee722fb49a21ae8a1f860f8df44d692321333949cbeda46f091af9a512381223bac33ee4bd6332a2b792546784410e32a25848d9735f6028b7b2bdc35f28bcb0ca4a29646b79cd311c98e93e0bebe02c36b3c9a6d5945d30fcbd093d89c967b11c776d87ef58ad24ad59da4af2f5ba09631f1bf5f2bf7eb992d9a495741cb0b9ae99499ab987ebf5106f39470c0a2e60f458666932f6ac5c0be1e47dea892438a9c1e4899c904cf289625ac31599a1f02afc5de4f627bb03a532ae74b17461318bb682e3389d6e2639992bd862d54e1f55b4aed1e0bd153)
(br 109
(pk 6 19 0x87a373d114b632f45d56ec8b652573b55739503984955379925ec3d948bb3e27e553d0fc7dc4376fb19eb17adc2170491c3d97ae6712319e58b35d693d953c87ece55e45ca5531d)
(br 107
(pk 3 6 0xbb5afc648c5aab)
(pk 9 37 0x39e9e926fdba411cc4eb70e91b1815169661abc054a61de82ecdd21f857e9671260c1caffb05c7bd0f8f074984a876b61a2c8966be3b9a0f8a1e94ea325c3c64893de2d1afa6275f158d6de4189d44734a95c8ce4640456bf9f3ec044c885b2668ba48c8744c1d2272677da7eedeca6b8562790382e3dcb2bf7a5340f44a9ee64f496a6ca8afcaf5afb24a47c194a0a5127a4836f20dc92dc2a2dd639f1adb5bb2959a07cbc5a0f8ae2b8bb4e0f51ad2f48e35919638ade834565744b160bb4d0bcc8de4439526134b51529a6b92542f337780a2b708bc64ae8b5da8c3c9f24a66af40526d32ec33c6f57f5abbc6cb49a54d0cf25389cb84561de457f49ac6506690edd0cc5e6681636125d80a1980e9bca9bce4bc72f0fade594b0f067160d1725ce83e4e0cdec17348cc841f49407ef4e28b5ba1eeb4f69ee9378b41afb10a7492f4d066634a9ee59252389807bd37e316adc7313899ed0f24bcf1762ed223df896c63dde8cc4d4a8c6396440e04460705456e15b9cba62f37ac6589d7cc67b0ce7c9f27e592552dcc969f8dd584ab9a66e314da5159bc3f61ba632521f78781b76295fd128b5946e62f1753))))
(br 64
(br 153
(pk 7 22 0x1c339a296275e82fbd9cf62db39efc42468d8962fb69f66d6d8b5b09bd1b33cf86605f2fdd2f56eecbec5a214b0cdbadb1317ac63c2173f296376739ce2fa9845371905f2f6e8b51e269f72884336d8497e46890fc655f16a59b5f78663c0562e7339bc4d77cf)
(br 99
(pk 6 27 0x386488948ba8951ee7866795eb6119eb752bcc9f9557c3a46c248a22f63d8be2baed4ae7b988d7acd27c993e8daadce7952af55fdd125ed2a5dfacbc17d733cd1)
(br 81
(pk 7 21 0x15e9f09eace2dd137ae9c9678d6ae4196bb2ad3f1b259782b97c236a98d6021a358d6ae87966535b83689b69f5ccb3169a68d78d563994505b506a86a28b5f1dd3ab161aecf6793689d779a68e6263287b8556531f)
(pk 9 29 0x2be2ee364595dee4899054417d4c49c6db46d3eb99e55f51dd1ac460a5e6eabe36c91e67d7327c99c344a33a532c4097936cb05f21ef29fab27c147909c5d5f21f44334973cdae5215cebe4f295d8857e9543d24b314b692f746dcf8be4f904736eaac3487f3c462e05228ccb754e720d6ebc9154c37a86aa8a1c9bd0e22ee9cb3d0f6c2951c61b35a7e88e18d937c6a272ab596a17cf6ae5e99abf1bde46129a8b85735d8f212e79b40a049097cef1f1e48b57ef5b6b75f95c333389a1b21f3e0532022951714d6529d0179d2adb46cab36deb9eaf90f79237286639db51b57c0ae592709cff79e68956a28ae773c2173cae1d378fabe6d7b17adaab515cd5f46e7cbd3efa2bc729b943e9f17c2617d5f5173c3671b23632270be5337a8b6e1b2ba6d6db9e0a13c3c5f78b020cf454a8f5e80a35b1659e0f9973cda74cf38c676b2f4f35628c5cf98f946d210da8f49190fa36bd4f8085f8b22eac4dca6b3cb762a5a8a695395fab1714d790e8e2793389ade512d0d92b7c916cd88a6cfb94792aca6a4337a3c5cd9764bb27db567869cdab77115953c595c4d878d73a0fa6f7e3c8f2bf17a59647))))
(br 103
(pk 0 0 0x0)
(br 120
(pk 0 0 0x0)
(br 84
(pk 8 26 0x938837decb1052b46be51c325974648dce30b54b3ce99adca668b8129987c44af41967a2bceec4ab591b85aaa29286fa29e7282e2fa0d76090fa9817a237d7d76957d8de9f7373ce55da66a3b79bad43b1b2950bb686128acf636b267bab779ab5d22b63b167fedf2f795f876336285f4a842a202964943f131339bb1adcecc5a39918bc2f95ccdfd98ac6be9d77906bec766c8b0b54bdec7659e468ade6af383e4469adcc835c7afc6bbbde65ef43b20e3bc045510b0c83dd7de3591ebe322b33ce6a0c828371917a2d2cfb46da3687d4c6b177b)
(pk 9 32 0x4a95f254bd1717c0d076b05f5345622de13bebe461c1a0a9867772563ba9c725534a9eef44b919c4f9c17511a72b730cd6f69308e7478bed3c237a88845a8953e050ae1e577c701117d91abf14ed3741e2a248ccd43da417e550622a60bf7637a4a076d05cdab3dcf10767dc2eb76cf0e0516be3c561b9dd3047da81b8242faf405338a47277dd99aad58ec0be4948dbb96abd11fc72ba581a99b356114775f6a99e03e5aa2c477252f789824e381576d52beb3d86ad58efec1f831aab3cd5afb92e9355b4018abb690be8f6cf9f267cf1115f36915185d0f2ce0860e054dbe61226549994a6ed7df7b9ce44756b3bdf6cc0f2a8373c1f2223c5f33cbdede0540fb9a23ab504aed1a0da677b1d888cde795f17c5a73ee9a65314a4b6867b74a6726b379445f0fbb345c6cc36ddb3287330d0de152243cad4ef605d445f35a7c44e4b5f5d92573d0f0744ae66d71))))))
(br 224
(br 54
(pk 9 37 0x25aad6222db234fd28f2644e6b290fa75e243c712bc150266e9d19794f8cc3cd29dc090245efc1999d67839974a6105c4fd615f4af610f7b7d93779a533919bc791727c2f12e68c949ac271f13178974a0d0541c773587e44afaf8424b43de6ecbfe781f0c19c6c190ce943ccf5673d1948757ec33c8112e950f1793d7978ee95f831e4715f8753a0d4180be967a7a3cc589c8c0d268f6151ec2e610fc79bb1ee36535eb69d06e1e6aa02e47744b9f4421339162e050147aed453f24dd2366ab5b745f5f09bc9c479639657f9e0bdd8cb346acb1e38c06ac23afcf90fa518586dd07e8aec52fd172ed5e5585dad24cdb992c693daac961cebc672c35d8c87e2f51175314c92479c6a8b879a510fd335cefb0852b765dacf1f72b3e3eeefd64ac6c4ab3c4bcc9f249143c642ef6da1c83d178946fdba668f72c0a418f87345e4a324a2af0e6bf3e4795f7b023e97990385ab9d113788e32ca68c205c9faf19f60927077055265a0c053e13a2698950e99dce262744d7c0445eb7b6f01e8dd95f24a7f1afd06dd31fd1a7a22edc5d60219f11c4bd77c3c4f80ca9ed86e70bd59baa2a6493cb9db45f)
(br 84
(pk 8 24 0xf12860aa947726eaf339a62eaedbac3197973a49cfb9976536d12c2516fac317465e269d7c23c528a25715172ec4cafee9162d2358d161977cf7394ca525eeb69445a9bb745cdd2e62da314394265c785addbbc64a3066a125533cca745769b8c97724afa4ca8a604a28978476f932eca6931ebbc5f20c2ea6e7dddb6a8944d6af8be0bf1e29f09f62817db67e8b9c61b6d5aaafa746cc4d1633954bde1757482fa24ae786b928deb3c17368244d1e8b3d5de37d55c3ba5e7d87c668bf9efa49831ab7441d7e59d624f39107db4234483510299a49476ff3808be0c91531185bf4d32d448b17c5c014334552dac4c8bf78aa7da222b1e8b9f7b)
(br 64
(br 198
(pk 8 31 0x2542f9253ac5ad269946366d8b0cd370b9d18b384bc6fc922fc492e9c14bf5d898ee495448f1c5dc951fb1ed1b72b499a05411c314f2d2378177694213efa26a7dea20546495157c92b584d1b57e7c9f3353a58576a54dc0552aff746a232f513b31761711f984dd716954dcd77791624a41054fc78afeea96ac6e80abf78968b99a6d73b948d4c448d84fba1be1fa251b9944bce2112652e905aab9f4638ae6a6798b45ee1172893e54c73714c5f1ff43df3c7bafb9c8c473e1793125368cc0bf5fa2235383027925316f4ea563b22e8904532257fe81)
(br 234
(pk 9 28 0x2f4785f253737b0cf68d8b58d256d98c85148f5d825145ad22ebc8f29f20b348bce419327d075f11a36b98b482da8db0611878123693c217724145c0500cfd5864c6daa611c45370bd284d1b41b185c6a2f1c40ba5c2aaee84e2f233ca2b1d107d24696c94170bee5131f07fa708ecf8cdb16aba17c9d440fa6ed929489ccd7297823e3531438f0d929a59dad77910d774e9e0cdb0d68b91d3ed919740fb941024a691b9cc75574e90d2506411761e1ef3691828e541cddba0529a8904449a10489a48694711395dd9e05bf70cb156de9f2be12321092eae9446f18b412a5b983e8ca61ee59a6ac5c7905e9548db2fc32be2d1901619a62e94b95a4a6e7418be1e42688a252f62f8a21e43deebec30bb9ea2fdbfe644b69a404ca8baf2e79b466294a90f3df994d1b2778bb9ce76d15f23e194d23c334f73c44cad5845e6b3c893646d55b9c95c62f0bfac224f6333492ae621419b45d4ddcec373dd6e521ff6d2d621e4d1bdd145cf0fd)
(br 159
(pk 5 16 0x230f2493a28ba43ebeb986499f6369de8344a37ce459d14b23)
(br 222
(pk 7 21 0xf85e2fb4a285cf220e4d7d8c8345a249bf1a62f748b379ee7d56459445d4c0fee8bd9a17ba7635766e1df6f8bae283510cdba6b6f789a6cf0fb7bc776daf1e43121e39b90ff1208e37e4a97921d56586fc3d5f3363bdc5495712cc8797b6c5d22aaaa7d3a17cdd0629990268b77e8b345167252a4f69477aad1353e66b745a9d21ed34be1)
(pk 9 28 0x8da4869a24c87cbdee4ae78664555f13525fb7e1e0fd1555ba515294e49155294c14777151b7d86e4ec77be3ba7106aadd3ef1afc65b57107ead0f20a355172a2b75552f1a67917a7f4328a4b907d1b6e94c1f2f66892910a53ced9486e9d8cc667915b61e557e3aad6e85edd7c755b1b0ba458dd131a95552688f352cda64fb92373a33f4715879165e47b922cd5f46d1997f44e753833498c11c9dd35b2c3764479284f779f7faca6e931a0e6e35d13531d1d8f7249253758d27bee836ea8c7a13a4b75476a26d55c6d0f7168625dde26b8af98da1769299454a6ab32ef2ef497b135baa2052ce2409f74d5458c44b34ef44a3bd476f313525bdc208390c7d6692b9921eda8b6a462cfa722f18b3714778de0a13b6bc55b3d86e0893dde3adb6054546f668cf2d334dcbce16da4a1e17008669c64f174e2b4a37ee95f8322af7b1dbd6715a276cc90cbdb52ccd54765163999f625e75550c4b9b8b5b57d6eb84a6a2ec95c54ab53e537091a7545bb1b43c5e0ce8375a861745493b664f69134cd4f8b53af34dd669983f551247d734ea7c6df7157d55ae5128650f69937c37cb5)))))
(pk 8 22 0x52e90be0720d5e34c099f52b7944ee1cb7e191e6f9203a1edfe206eed7c6723c9f381c1717d0f30946ece7695323bc1c6f87c519aa253234949f6d73d5f46a2ad5f50696d257f74afc3caf99a67b9c8f6e8be10a3c0914cd19a2f860be8f9529515a189d3a6b5339db4496b230cd45ba87cf8e792448f69e78cd2ec4eb52bf3ec3236a912295b33c45ccd0bec36a94c4773aec618a10867d7f4b9e4973dce47ef7b))))
(br 234
(br 64
(br 159
(pk 7 13 0x1b518da1922a639a211e39ba0c7b11d7cdaa2b994edc9d7e33a3453cb957336b8ac9051dfaebaf6b99bd2b2c8f135cd15864f55a8c6ca5513789dfb309e6e69b6c8fe8e71b6958cc9068d45f5b70f)
(br 153
(pk 7 25 0x73f7fbfcefbdb69673f08be6b46d1251d234bdf3ce7845251f3ee484e3cce09a4b6222aa627f29241f67125e55cd7ec36d1b43ae9ab99bda44eec2cebe1f36de9255f36909731b3f9d4c4d5f3786be7bda33497791478cbeb944219b6d7a4942419953efbb0e93c5a6f478ecd7cdef6bf139f)
(br 141
(pk 7 16 0x4947936c95291abe5b292b727b6a7bd9f7a0bfd0f37a73bdb781f355991b529edf6fcec8295f5ba95768f028c9e5739f27d7324a6efd73c997a5efd235309a9422ce9f3c8d3d7c8c0a7d27f679e44d570de45c83bb7a6f6e7d24a6a76fcb)
(br 165
(pk 8 29 0x886bb0eb48e36e72e10cf46d44debb2aca6274deba4f3d9b436b64a8ca4abaf9c362364a929a6e637c92ac2fa5a96e0bcdcd90d7b2493cac50f05e43454e12e75d41bd28e56f3e4704f358bbd0dde40cd9d1e57abe3cd8d59050f1346c3b313dd95721812a624b733d95f519f1e5b4afc92be175cd253e4945f1f03d25537239c8d4af86e767947144a1bf37bf21e2763512862691a955ab8442f341b94dce3ca4ab991e2f87b6f2629e51b25fe907cd9292beb10ab5237094369ab2547117cbcbf0f66a1b78e94ae7e85ab67a941f6769da4af5e3a0dd778ee364a6a1563c3f02492a78f25d1aeedeb46caff3b9e33aedb4f6256be19925ab14a98efa3c359ae35fd7caf299b6e63dc97288dabf091)
(pk 8 20 0xf2878caed142e0d5f8e279a502f4b73125fb728dae519918da2ed257905f9c87e322d2ae621921383e21298e6e79b412ff0baf2e74908f4a2e04a37dde92abb3ca3c42a516b942f89da43a0d139f52978874a9a2925110bc984f9e0baf4dda5272f4a6363552ba7bd2f51513b1a28889d7c8c454662d1c42d31ff8be460fc51ec9b447139287731c4279b9a61d4779bc8c3355a5995c66fdcb454ae98df5cc3a352974ac4648cd8654af8be74eadca2926636ea6e32f234e3e7caf9d33680bfe55cab6cab2761822a69e7fc6c3d9b79b51596a5e455ce892b7ee238a865544e3b85aa10dcee9d4aafa894334d666cd56a55e3b1a362f3b660ef453adf1d778aa50dfb7cb3cd33587fd)))))
(br 103
(pk 0 0 0x0)
(br 120
(pk 0 0 0x0)
(br 84
(pk 8 25 0x1455efb34c6afabf1338e2be791708cb256fc30b4c2d93526122bd6792a770854c515794cba4ab779c26e729a4a0bc505f07d9ccd5296f3e461ae21bc95adcc69f08121a934919ec48ab857350c79bf1092509f384cee02ab70bae6ad5632e3c17f0c17518a41adc3e4621529ad735145536f15f44ade329e4b07d9cb38ef20d12505455cc449e83bb2e7cf30c2eefb7445c213e5b757a1f0bd25450b8854c173652ada30ca35f5eacd7ff4cd6ee925c91352aec929bc5e15afd33bed1e3b97e3e276d99b5f17ca55325812530be946693ec1b8decd10dc1e885868361bcf96e6417d3c460a0beda0928f9336a7c89861757f9c0fd7cce90c1e8b442c32996cc6c95c72516d7feb6788b9d7623c57b)
(pk 8 25 0x29544d222012f467136f0e276ea3c5f02e2f89ec2694607c5f399628b7acf038a693115de571dc2f0faf817c5cc223f0f9c422cf1ce2e096fe139d4ca51dc3ec31082405f646af8bb1417ca62692b9e08695ce739dc2f92538e10ab53ecc04eb1ef7d89a7d866684287a4c57641a30a5beafc7d86e5f97f167c298b862ff49189a55a19a7b35a8e4bb0acceb2fcbf1f669141c1a75bef6f23cbc7092974d015fa2bb5a45f27d148a2fb4fc7af94ad5450bea615ab6e1de9e78929b7ce45ec090251a1e30ae6495629538a7c4423242f82edf766abb4ce76f94db0a54e23d8be46891ed9a365d6ae6e1456d)))))
(br 103
(pk 0 0 0x0)
(br 169
(pk 7 33 0x13bd876da564a88b50602f8e9d1915402a6490d23bbc0ae9c820edef0ba88c95569a6366074cd02f9ae617da42e1af8e154c8befd6a26dc45334a72cc1bb08472576833ed1298149a66b5e60ea2c62acb09aa2320fc2f59f4d319a05b744b7bc64b72a85dc552e7a13a4ee81a5f78e574dce287a364f)
(br 244
(br 46
(pk 0 0 0x0)
(br 84
(pk 8 27 0x358c2fa41bac64a8ef5de8940d1729814bd86e9d0125e8b94c56b98ba9f05d77444de6a180aaab355add1934c75855d680951fab99250282f85e582fba8305d4c73dcd8c657add0bb68d73e012ebfbc99a833da6b3fe8d42ebd47b54d65ce295ebb618c812cd0f24c1562e71dc7d2657e7cb30695e8a3292bd15f06f7c5d445f11a4b4cbd04a8a995f5ce0c53021ab75064917d252597a5e5559a0d41a880aad34e2573dbc0545cf66a24696bbc1a6d14e253ed5a2f95258965534d551f2cdf4b73216a2b2328be868d633c2a55a92c6a2db154e2a6cc567b317e3b0479d4c331280afd172efef9551a9ecd25778af74e711c2f87c66f3cda49af9c968817fa1b88f2cd30605a8f912be2761b1a88148cfb15b3e7d437b)
(pk 8 35 0x21e090848a8dcec37d8991694d59d448d3d16dbc50ec5d16bbed85bde53b2d456168694307c2a7b321f6efa76d2d7caf8260c0eb323e5896b659a4b7d9f117b11a4a45b981287f5ae114a461c6cd3a0a9256e9bbf4176329debbe0d0f81f0eef99c13441f9673d8a0ce7235cc3ecd4f846cd05f96b13ed143c0547d5aa54eb2f5662b1ee95620d0e4fc1d7c2fb8b515a7d8646879454ae161b83439454d06494ee5170a5add0f15a49ec9294c8b78c37b44a556266a58242fdd849416a59fa5ec6ca25b0ac5c3cf07b59f248d73708ba8a176d166db135ba5eabe830f8572c8d4a2124aa20958aedcf116f43d77a7a61)))
(pk 9 28 0xaee7a2afb4a7c44eb19e9517dca3f7b79a930bdad1ea50d4112f6faa919470dc17d9ea18f37629b2a5d983e2e1502a642bed6ded9fba1ab748d06d316153092e6639f5e813441f5341b9edc960d42f2c7961bb1c5a8669a0c0aab5ce5319056251dc171b256f5738bacbc2f5342f59efa0bca82a322734fbee50ae2e0d190552f8437f082eb3308e245d14b05625014d402bf658c2e58f2c4c63bfd618e3443ea657c2ecb31534ca6a3dcafb29aedac4bafcf8be0beb702aab8aad184af2cc1ac30354d25763c9d989c45a87446cc1fbbcd60a9f5cfba04a36a8c9ced3356e6928057675aad2995d329e5cf9e7299a29b9767a2a49b3cba27967769f0120cefb15960c2a66c8bb536322da0a1fd5b9a653419445cae758cacdb3caa97b254a2d0123178ca2a6605f4ecfc319ae7ee80386dd764cd29a3ceb315837057335660283713a5d7c5f125619130d452c8c2f94f9c177395f4b13299255117c05060bff5cf0ecc885b7eeccc8d6830544466256f042d6da454cc2f9d6534f16edec32ba2d8c648da5d96cf9f7b)))))))
(br 100
(br 84
(br 105
(pk 8 23 0xfc7aec12de1f358be056a761b96635df86bbb5f1b69dc9478279c49efd12f414a3f7b0ca631bef4d298669a2333b5e2ad4aec32987d0ec3f73a8c53681fd269966f452103ec75f6db9daefbc8c332987e6d4ed7e2b4528e186fbfca52d3b0547bceb159b697e8fbf9cce2c25792efcb35d97ff64df5f5f2a70aefdb3cde2ad295f798f94cd5c308d8ed1e8acc36ba56d2952c8d5a95cb30f8cd9a16cebee7e5)
(br 117
(pk 8 19 0xd744332297bba6f5b96f2cb7a28f9f066dd517583ea6512b94466dd36a59388cbcc3ff16e8e94dd515b915bc366d9aa744a698aac76d795dfe357ee8d8bc6f0a80247be64b717c8a6bc57475f73a945ea2964edb4a24439bedd9455e87d2d467c9da7d4a1d9cb738885f036287df6198b0280dcd7866054b36afc0635a4495c473e39b94331102b2c3f97add0d92dbd678cee72ef9e17df68fefc9)
(br 113
(pk 8 25 0xcdfe7ddb3ac822d6bd1a3c21dd63374bc0a6e88fed9a6191867148a41a369c36a4add2388e59ba8345228bd077ab734df95e96bbafb9c0351e36aa0c55618e68dbe8104f06954dd8d140a24baf0aa05ce2f3220dba8ba433133ac820b5fa964f74ddabba224a6b6d93d7eb71aaecbd45febf13a54a51e57775763e1fb5482579b41f5f95e2b5db6c8ec6fbc1be92ebd14dd6680a59130c8c6432473588d5e1faec57b4a7666eb89e0a198ac623d7847fb19b7a632ba0c5e21af97e579250be287d7abb1cc46365dcb25d115f462736935a6f5f93cb0a28cdfb014bcd23f15f5e2b9b48e5f9cc210faee89af015e9251cd471a5f4e15c42473347315f0c458c47af4b1d7ce4ba24dcbc220567c9)
(pk 9 26 0xf1f94210c3ab3377d0d887949f198e65317ed49205fe27f5718929757ab5af34a9aa4c9f5f86686cce50daf5ad0fdae023ad1b34d5fb16e933e71c9fc6ff13015ad17c26174af61cfbfdb3dae6b10859eb64a45d13238d30f967917aa39c1842b3396fc17fec925217ef7a708d7f3e59b5df62f41af5fe03f44feaa55f6f34496ca524889289bec425b910127fe94dab4a4e85f0ccbda5114109c278908d2ba62644a304fbf2ac6758d5af09c6c5e055df630be6b74daa951ab5f37322f1ddf2bd6b50d9b5fddd64ecc2f31af923db32c250d7ad9e59b34298db87cbd39bcaf81257f7d1e831dbfcad7298be2091b96286f82fb37546ab37ec96c6eca744c3f61a957aa269a3df794dca79c52be07e82723d33c7f30bbe571be2bec5e644b41dbb5eec865af30b5514b37991e769))))
(br 91
(br 194
(pk 9 26 0x2bb5e72d70294b944c9ee78664953e9b9d9024499396be29a953f9539f5673d9a79f38d913eab3591ca49e4f8820433199f88bec172086dad008d0e2e7e22fcc5c893268756fb7ee36444e7b35ce2860bd2a7ccd6ea6faf08f5eb25f5845441994c8c47af9f97e53050fbfd68f4aec37891f9b9e19a3dcafb1715f9fb9e53511f08afd9a279e62fce114ab9f56084a652d51ef57c05453be6e79447d1eb5ae546dcead5563644564a479465451170673f2d6f154ff993f3276ac94170a89f95309e7a19af4fa7622e9a3dca4f4fc257bca70170d4fd0ff346c6c99d7669d804d9a1b0142f9fabe6746e24893243d47ecf581ed281ebd77e9f7293f9da3635d791b01482198ccfce9e76173cfeed695385d9a4fc4c330879e0d7d8a62eafa899a3e14e1db44449b306a9f9a3c69a9e321b3956ab5e57fa663b3533e6b41773c4a2f46d7be8ec5dd299aa29d24a9f010beafe9)
(br 224
(br 24
(pk 8 30 0x66b5ebc307abbc3e89298821a23b1dad1b7c89bbd1edfaaa5de7f1381ab330dead2278ab6c0d9f11c3fcdf6cc2cc47e712d550c26e0af98396687b8a8d5d31b230a545f9ade4a167122706aad1672a2f1a806e6cc05c39665343fcc616a82afdc6ca086054a746da18bd56d1d88dc494a0aa6e0292c6db4fa086e2add47967e6d55ef02ced6cf5cf078947bca0685f9c8fab069cf626ecc2f028399a0222db57d3efa7d9f8519e967766462e83c4987ce27ee7ed988ef46c34e49f070b8cb4c15c37034d4897beede0ff120d4dca64f1a8082a0e55)
(br 14
(pk 8 22 0x3499a476b08fda44a6b4d50928c3c5fcc89bb334d59cf1e91255349b244b39131b1cf2945ce9b99c6afb054041d1b3081a0bc4806e0eed6f4cc7df98be10e8600f9b430edf3922d728cb745e9eaec3e19af484e578fd3b59a6b834471a82a0eed8d81f76dde4f1852ad72f5481acd157ef9e0f887cf8b4b346ca1a8a6e0e0ac907fe83ed0c344c8226f3e23a2ab0541aed338cc02bd0551b0fbe898d5cf863953037749e9545f3f)
(br 198
(pk 7 25 0xf317235d9cf4b3d3b46c6cc7f14f434f9bc1679ad6f61986e729ba622d5108538b91623b5fd1f327cd417618727e170902fa6363fc77aef178dea26b175ae59a9a487c7bc2ff9b43278bc6f51e7926ef1beb51ba43b610dd98435f0107f6fab1be7e779e630fcd04fa330fc279f29b942bd3d5fad492427991dd333b9e664f4d9)
(br 246
(pk 7 22 0x24cdcfa644121b9bb745f3f08f3866ac9b8b93ecd0ca6e2ea764650e2c4e69da69d179fb9fc47687a7dba322693ea1a3d1b326e879540ecd0fe0a193951231fc0ed4bf0bcc86409a1d17d0ccf9dc27cc26f29cd4086e53f39de4dc4e9d73a7e8c657666746c6c8aa15)
(pk 9 28 0xd42acdc9be95d985be62cdc9e68969889723579d54fa72465349320c8ab3d2cd16357250d7485e7f2866cc6685399d9e28afde2c6ddfa878fe0fef3898b44a19698dea18f8f1337ae87228673f5f1e25f6bbd1dee4a668559b8d76a234945a755f52a7e2727b76655688103517a2555a9e38fe50e7adef3135c94b305155f30a889f30e39230b964aaaaef178ca6e351b29de0370caf788929697dabe14fe6679e9370a90d873a6078959e227cc5e367f705f94d2afd5a54f30574303f1717c1fe263602af14e8fe59f993c06e1e62f0daad3a598aa3fb78329b8b3928794c6a0adad0b7f74ab745f3f3cd7bc79b788f387f2f7dd9e6b7753b4abf71a9498ab6c8d6cc1c470f4edd321b9529890ffc94553cf544cd0f94898d85f3ed7c9ed591b9f3cd3c66f383fc4afcf3699767b65567c8279984a60789472b334387943738d5ba0a8be7e294ecd90db9de9f46c6cb4386d64a16798a8d4b32868dad6bf71b30d8aad0dbc4ef4fa363661b56ae55d9ba6abd3eb0ab3306b0f4dd96a9d5faecc04a6a292272314e0539070563d)))))
(br 254
(pk 8 25 0x34835b0a252abc72b9f6fbd6791269f3fdc89724ef309aa8f8d833322e52d0cf3e705c61738399a4953e02ede503e8b17364fa66947cc441de25202e7116020e8da7cfeabc76de39fcc5f35ee75b8e60a8389a7d121f8f4e77db1d9e7a1d7cab9984666e316afdf4668cc5edd46c524423f3a278a3dba2d5599ae7172fcec8147b75451b11135585da72dd45cadd1799a5ffd78d7c085af17f3619e6ae02229e93d0f9200f98857aa22e81b34c6a724f2bb745e8d8d9155138ec679e4490dee933b72257bc0f6b4cb57ef24931b0c3a193f78e0d681c2b9fdb6894af2351dbe3c49e76eb3c070541a7235abbf7f3c76227eb79a19b21fe1e15cfe646b8f45f3f)
(br 117
(pk 7 24 0x10f35815e9f55f1193a2d0f5bb9e8904bc79f27e3ca2fa033a57e6e44e3b21e0d6bc0abf55afabd2ba6e3e43c2d86ca6a28bdd1bcc83f87028caadf69ba3cfb7a3327e3d00518479f7689df6afaf1c337a19967a883b6fcdf7b6785f78b9c47338e69d0fc3f81235e866bc727a64453e7661ad451808479f0bef118473254c97beef11265af8b922f)
(pk 9 31 0x53c49aa764bda529c1f8b31de3f999d566bcc8b948afce44e860d688b08eed92e994d869f1ef11f359e33512d711197d89aad1b7894bb46cfee27b12ab43d3ea20266b5ff1c248bc4f28333d05cf78ac9e1f35a7de6612edbacdf356ac6f12908fd308e3f7693c4423c6cb5ace0b9972a744d3e02d0c3f8a774daa9563b0bd59eb92d382ea563b511752a4f738cdf3132aeede25212b3bfcfb4e573985193d05fcc5f14cf31394d9a309188bb464ed1f39fc42f82f1b1ef27b95569f5ef1133daf82948ecd34e4f5aa330fc422eab11192acced0c7c92a423a57645d208c87ca614f458666b5516494042f94f68aa6866c89ed599b121cf3dabaf82fe2de31adc151cca62ebd43d443e0e9d134fabe898f41b357331af63b0ff862b5b8935f66a3fcd1b0291bfa3342e335eb9c9ed586351f311df7b1df6af1c08981730c3f1744e4cedd1ef6f9ab57288ebb30c66fabd21191e744a40576f173925136baac6488a3e657029e77a1f8885eed211927ac7f4330fe929e72a0f9844617c924acd19be3f7cf)))))
(br 101
(pk 8 20 0x14b68cf33227d62926d521b758b09daa56cdb9f8a524a709fd0b693fb8cea53f27b336a813434fdf6ac9f47aeca524426314c8b6a7e75b0c6ae993daa470ffce46f49122e3ecfccbf75d91242c76e4a0d14f3d47aed338cd5f834e442ec83be8ba664f404cd4fa0c1c83fa4f42f8ea700adb9ebe6a93c128f739131e95f9f8d7b5a220ee985daf5db553b6702d7bc9f0db128f64a3daa8d91ef3843cf11f135f1af76c6e704a768c8f17a9cd0d6c4f9995fd261)
(br 194
(pk 8 34 0x4436d19cca7f12c32dba720b74992beb08ed62146dd335e83054aef591257fc9ff4d343198a751224324489494d6a2ed14e0952fb112645f19ddf3084b9f019fc7b549e4493e223fe62d688c3ead4573ebf14ef588f0d573f6324a2176825f60d0be5b79b571d8a79e1b48e139f6cf2cc45aa4f8166866caba60d4ef9ca506866f17f85647637db5e576191814643eab108b896028d7765dcb7fbec27668defd799a51705c7c178d8660c61c5b67835d34182ed609a259817fb522fd1a4a9d21ea24c17294d7afab20dd4ace46c888da3029f0bfa419b7e8c9e50dba0a8df4ed1b1cc6a87aa717ecd9636466accc3e783e216d586e59aa75e383d63b73d14e9d37681296ac219f2fe0ce9a95467f5f)
(br 54
(br 214
(br 105
(pk 8 29 0x6fd503dea5ead2b342ad10295c3306b5ee9a49ab760bff67d8fbb23235e07edf2c3ea561a4bed9ae99e744076091d317d777a49ec9cea56ba8a487ec374cfbd7cf3464b0cc0a57b9afb6b066672e8ae5db9c123bb0c8d259a9b896cd9d97692fb07a5334d528b48d861fa239320bece7da76333581654af99e25cf294afdfb195ebd1abe612e694c1f670246673f0cdd49529ac6ca7ac695338bad7fbd256ac34b0f8c97b5f158b46f530cd0f02c792d4abb3687f5614a52a3096daad7ac30276a6d7ef1d35b324460f526b51ac12da82e90fdce6f21)
(pk 8 25 0x5a640bf25cf4adb495f815ae2f5e92b3e6432d73f097250f04b0e55b4496dafc126b5155847c395bb12541b1943359052c3ea3cf1252bc3f6da8b5d18c300b7a7d0f32e7a8aed2d33d511892c9f309287e44a6bd74d33aad3304a59b5764642558643eb5a2692a7cda9991aee361103e87b3ca9678844aa326f34788d05d391f1b08557cf237ab3b276798980a0cd78f6313cfa3674f9ee7276ce096a83d7c6d1cd928f115117c828db0cb3d56d573d5f23fb04eda2f6d81d05b3d76e9abf5de92e99ac46e7f985f57d1e226f6a97bcecd29419892d6fb2116809f6cd63130474961e89558d607c844ccb1866ad5aa413348a59f619a587fa6f3c219f0485f33e9))
(br 224
(pk 9 26 0x3692c0fcf334e718ce332be151118e36de9f95fdd1187e8956879b4bcaf8be57f9c954fccd798db7613b3b39fcfa36338be0879ebe078f21b0579e05749cf89179d39d617ccee74fc350f9257d4aab4f9a484d37e6944c6ce791049f4467e11e79b86cc4e36b9ea50134fac1e48aa1173cbc21af95f4fd580a27ce695327d18cf04daa055f73ceb6319e920531d91cf8bdbcc986bb04866d5139760f5f277d2848128ab5c7735fec57d594b77a258693a4bd230494dc81cbc6ae1b9cf78d37a534917c33648848f6ae313465bc1dc2abd9d80acb7daed16c370362aaad34c0a1f1917b0c9bb36fc04b9e59b77410a2e499a0939d4c82725198bcd37661a1cdd866215291b67a2586670f97f2e88f386d2c04874dc67bd60ae946c21270be4dcaa09c6776624de3990668279ee86cce46788464bcf5d101b2677b6630cd4a3bb9e26a3c5e0674af3d30f17)
(pk 9 27 0x6300f55af856151ac34d3245c1fc3294669d2ecd7e9463ef5e4979e73c986bfb6aaf5ce2617db4bd04f4c9692d7cec473e4ee7e2be1e2409c394374d7e9f137482e50d3e1a9d61b9b4d33b739bc564223d0f926d7d8424dce443785f175d8929be484d19566f9f3fc4e894d9ef5c943caab4e5426669559f891bcd91bcd3bf3f739e3d9db868d946cd3d25ba5814a641236199adb34c9a6919b7ee74789a1e5fced569f24cfc9f57d251ed5d72547bc1287b544d5f6705ea18d9b753f764aafb7bcd3f8e7ac5f1b2ae3381adee736911873e6736a7e26bb6b95ed561b8f7825b6bf7c728ed9ae74a88cdc2bf0f2326a36b7392ba25045569f5f79b9917bf6d6e9a35abc21c3135ac3bb0fd2a33754de29f38431217c5c35e94aa94246b66a3d06e2e3dec305f5df1c07176f0851a26be02265e9251ac8405aaafbfd4576963375cdeecf3d0f30ce70bec3fb7649280a1e891310b68bf1be2e0f5126d73ccd1ae48f78089a1fd3367cf912afcfc57c6f46490690b9cd2a62e44cfa1f3b0fde4dfa7ce7a4a17cda9f94c1247ce1b)))
(br 224
(br 24
(pk 8 25 0x44bcd775f27bb4da530139de692a3ce79f95f0f8abf61feac6d9eaedda090be6cdaaa527b3f39e4296fb13f9ea860a8380e6d63925217ca696fa096a80925f30cc6c1f2a9e7ce06d591249ae7243e7e2ea888625564febef3054af8693d8dcf87f4657d6c17357cdda8d817f36d05d4cc37fb15f171f0d6ddf331546da194dd62202a17298b5bac61f57cc546ccde2f34c6a53facf330f9c055fe793d37954b6cd)
(br 14
(pk 8 26 0x14e536bb9d86e6ff347a692a81a7f2fe249bb4aff0ca56743c5ea22e32ed6869f05d4a8b01298bc1c539b5ce8dd58667e1305f1a8bd60b94e2f82e14fe689069b43e2f19c5f769a79ea24fa8bee7ea45e8ba7426fa695dbe68db432364c7d8371f3cd264890f83d9f8a1c7aa22f73a30ce4373b9ebcd1b4dd1e9250541ca566892f6b49afcf27c9d8b909a5778853ed0dc97ec66f383e8f5da02a20a87ec376bb9c2e2faecc6d1b4849e5b20d1b27b1b58420545ce9fa7c2f86c9)
(br 198
(pk 8 25 0x8ef6f3e8be33e941ee839bb1b1b6ecda18fe9b8cd022f0cdfb7d4446d217dd39f11dde4f4896c9fbef73c2e02e7520b9cf66b0c8da54a214198de73f5f3c516798f8664f17aef6193dae8339f88e7ce76d01d444ee98f7a2d1ed0fcdce6d4f49e759bd334f96c5e4324271b54a4bb45eaf95f171a9cfa23788aef7253685d3e5dfe636ceceb266ab7da302fcf49d35a9f622d2ab0e3cc5d4c16cf9fa4a5170af179299b9d3e6d1790cef02fa4d9)
(br 246
(pk 7 24 0x2223b758de28b390294d2c5efde7a0e171bbe6298ccf45f0c839eb9f93d677da3d0be43e3c231b57c29f9c0fcf0bc9029e4abe216194fcc2a4366a10b1b6a9d463ed991448fe175d98bce415236f27e899980e0abe3aad5de17fcc7f16cd371b38905d4c9eb4c55111ab3429c46765b)
(br 18
(pk 7 28 0x5551528a773da193d3a22029f3d6da698dbb41767130cf3d7989be8a77dcfdce0ceac29670bb49a7edcf1373aada73cd12a534ced3f27a7c6727b6a544dceab239e603709f99afb49036cb5079bb1a7735a69aa8bd3b055da35460a55fe6b61b07d22f4eda19c8d4157393d2a8253f4faacb25af81c5ebde448885da6ecc0ab37394fc8d25e73d070563d2d9f6d333)
(br 270
(br 70
(pk 6 21 0x30cd4661b410c2de2a8948926846943325bacb5296ecc89477aecdbabee9d22464d983286ca73d598d6a198c3806e0b8547f)
(pk 9 33 0x23f309f6b4bc7c34ec44dd19d31279886ccaaac6414e8151e83c48d41520c7f1b327954599789d3669b83af7c4308e7ccd74dda598885dd66da89d6bb27bb42fa558cdad2495f624bcf7382b2461c4dde82184fc46d6c48aad244ddeab739862e43710f4dc6cca19ccf487f9a58d489464dd7bc89bbc3d2fc86e36dd514e90df3c55686759b486c89669d9cb9c5e35192134a945e9d2f79d6d0c64454c86c219e843f48c5e04de847e7f644b38449892af7846890dcf89ec488d597aa2ab2f78bd778fefb9f89ef375a546a3ef3234ef46d160acdca18d9aaa0edd514e815fdc6ad0ce4b3178d94f1c652a3f97bceb5929f633937224c737f3d22e69ab19ba1a3d349552a79a796b6767244cfb9c49899f85ef3055d6592d7c33512223669d82a59bf74e8feaaaef2f7f980dcfdc9bc7b76609fb385dcf27b4b5e25fba553b395de75aecc55108d67a27c7a0e0abcc8f54c037309125232d524d2a369f9124c4ee251abee7558a4333f57d8df6ab20b547f3353b0546b3e3345dfb817afa8b9daa4f22648be4ecdd2a888fe33a40569071846a322f1b233cb3135ad1fceb5d9b434aac97d65b))
(pk 9 28 0x382e05676420261cfcce351986c7f1551e9e69282faa11a2fb27e4c5fa774a9d1976a7e670127f444f4944d4852f9e9517d01af889d31b066af9b51b4feacf326f5663923f9260cfb55de926be499fa88f8074dc645cda9f8d61b6860aa30090db493d2d7a9d926f1fc8d3b6a91ed5899562e2264d7c1a4a7f386d8ce4d3374ea8aeccb6dd178c908554ec452c469e7d3287d6a05ef48c4c9288e798716e88558d86b2306119f9e7da115928147c29c8922037e79279c9b88c0cdb51eab396eb1904ce69866aa0586e253b4cc03747a2a90d8aa8f61ea24362ac6c4fc89a82ad33e630b8da172f1382a0e63f33edce265b76d105e49267e4917925377558c3356af9e66d55b545d063e6979a98bed2bd00dcb6057d27a3ca6491f0be0946e1b1fc5568649493cf3cd7baae98f3890294d162ab57b46d67013749a7c1074ad6be3c369f6e8d5766d0d332d8bfec116f4cc5e93cecd)))))))
(br 254
(br 161
(pk 8 27 0x1eb5fab99d6e0a93d1bd2221fcc8acf38789eeb13d8973984b69987f6f0fe1a39c899c578b88fc4d37627de93d8dcef0842e6c9cf8ec5f918662ee9cceed4587caed0d8dcf3eef51b0124acd02fa5ce9687c7a0b8be7d8e987458b82b8b82a59be3f9b34bb0879f4762d8cdbb7206f893bd0c9df39f77a9634aefd60d19eb51596da1a3c5f39da53c66e3bafa7cf33ce7617d3e224f1929654fb52b5ae72ec349ea66ce4fc7a5b6d14a33124ed5c2f96c9e0ff3e2b67277cefb27a44364351ea1f3f)
(br 119
(pk 7 25 0x35fa4d3122cf57392263d172de7e224641506b5e2174e7f43419e7cf012248c2ed3ae47bce67769bcb3df1d4a722e837380bd62aa7c1ad76b434fc3f990afe7fba664fe3d33c0be98d8a5b72ba8b9e0d1341af1c052a725b070553f36465abf7d23096c67a24b3c04debc734f9ced8ecf31e61c26cf5bae72d98a8d9fddf1de2599bc053ecd)
(pk 9 28 0x67a245cdae746c6c8aa324f8452dbc6d17c610b91b5be91a8ac37a2c5c34378fde3817a3bf34cd3b9e835a0d317bd24a21116e8bdcea29d96d334fb1dbcd5cd3c9452bcd2c4e6d45b4ec6e71324a029f2bb340ba2c4cda9faad8ed3e6717ba68f8c88acf3cc61070be893784d5b991a82a0d68dfa19e66f41a7c041ad2d8682ac5e77b0dc9f3cc5cb3e24fe0d6b432daf79e603708d86b7b4319c766bccf7ad331b3fb93e17dbcdae70b8134cafb943fa0bcb0c984abd78379126d3eb166d7de3a673d00dc151bdcfe6020d687f5734f253e39be76015a513a36db73d16d3b1809254f89b9d9a224afe68789ab3c08cef9e8c9d65b4cc5500dc6f19890546782e89f31b3fbc219af8f451068b95d7e093ed7fe6266932d0cda17ca54951b2dc65ba0d72508939134ad33e5ea7cda3217d45ff8ec61a4bcf1bf9ce7c7a02a45ff9b4a7df6674fd1b1b201bb92834b6ab09a5b912661b35c35c94a1cf49eccd1e95c4fc48371d8bd78e0d68ab73c2e6696c1236403786c9e334fec762b17bb5bcc68973d678d21990bb287f9a243f17086ed864f2d99c4c676d013ef432971daac219f34993cfb466b4c6c333f17fee28aac34ae89196b3d79cf82fcf37a7f3b73a3)))
(br 161
(pk 9 30 0x30d5d8daf2bc1ac5c7c172d214b0ff485f30fa6026ba4ad0c9df3a549e5b39d12ce79a940421494cefbed05da4de495f605d4abdd2bb448ac7bceb4a9afcc2fb43017393ddb3bc17697db5e0d3acdefdd334a96dda6c821bf294a8adda96e743e3d27a177d96ddae78d89e89c76092999e8b6a2968f0152f994be2bb2223da6f423f316b6c8ee8b1cc3f17b43a5139da92a593ce7910fe46ce24a051b5fb340b82e577f8b48a80a1e5b47e64ecf417c6bc70d22d6d8b96fcefce7de8e9e9217380fa7c4f5aec565b33b43478be2ec5de621960be6b4f31e3bafa7c2bb349283f33a7621a5764c32e94aa42f81fe25e69574d48bac310cfb9c2106a786b5da7d2c8af98b5ce52672f79127e3d2db6916a2d711378d77a5b27a3c644605e2bf06995e1f1ebb5f85787a6659e7f36dac1a1ce36bd1ae896c9f3e4f5e64fe77d8ce43fed3e2f82fc7b3f)
(br 119
(pk 8 25 0x13c7f8bde98e7cd3e6ed78a7ed0dba3fd8c5d3f43dba44c6c9fe87f56e2377abf8b05d4b3b0fe5e799a4ba2d2ba7646f14eb434f89beeade7e8d93d6715cb0df0fbc45a9d65a8bdf57e3246ab0e79adf9e22dac2fcf5761f2bd86d7174f83e1cd33b31c6c9e26672dbb5a196f3fa223da6ddba2f7f85f83065a67a17c09aa4f7d8af9c17c7607f18fe5ff9b0dd4ac35db9e630e07b727a5e37ee8d92cc053ecd)
(br 175
(pk 8 35 0x210d7213484a1e9b8bbe657b0c5eff3ccf3216bb1d9a6ee94fbe787e2e7da4a37b3b43012d93cfb33b6a7c6dd2f6817d31b27cde4c6f03d959f97608f4ba4fb6736b4346c9e5b35e7e454044de7e4ddae78da92a903fa5f44c15077252b8349efb11cda8db9e29ceb76a665b63bab18673295da94af44ab56194fcd3ba49e62a886c76d0c532d0124a999b53e19bf72a73c996c17671cff3ed0ff1b09b3f13f86dfe0910bb5f6c68db9e6b070542e649eb494a2f562ffdcf319da5e6556269405449296cf326518d93dd7769dbcf34d58be76e7)
(br 77
(pk 8 28 0x36a2bf98982e6422da7f05e546a51671f7fbb576095fb54928cff60bd28092db46d226937a364942ea70d94a79fd84d4489b4331b1bf5492878e691b7cd3ffb302fe619a524a4f4096c178dfc727e6f46dd95104bb42e59a757ed57d94488093d69068aa2b61a7de74a49610c1f4fc86e7e760f9aed5221724a8dbb5f7eb08e1dd2501e7853f38db3347a73af42e4f59d7e36cfa751602a22f8f31722a2d338771994dda17dfec346c4c92b4373c053ecd)
(br 231
(pk 9 28 0x1bc6c9fc3748ca6601bb0dc17570363d236a5131bf9e572cf76a7712199f879b78fcfb43034a73cc64f3c30233f0a7e7b4cf5e6528b9573bc1f0d3ed9a7ed6de04cd62dfb660bd15fa0c928f80f67ea6a56a956c3e791c55b7a7e11199f2cf33b54fb1705e8b4301ad40b8fced5ab9ed3aad76b714e26c36bbecce8311194fbb404841f2b9af05cc845bc7be7a6727f1b1f48e86510bf3c73ccc183f3b27aa50310c1944a352cc156f76bec32d2174f91c378fb4c9fc182e9fab93f9d8333d8db92fae1b044e7a7dbd1b6a82ae4a573fe3b2dc7fe704c8e9db68378ee0945bc4a66769d12c37fafd8c5d9a27e19e79e89e961f05456c76def34fa8808be7f8662974aac5d1b4cc4f45e89563221137d93d2a5b4cd1ebb44754d33b08e3b225b41fccf381fccdea89aa3e495e6022f9a557cfe9a1761a2c64ce4974809a6acc553ed0c5ea54a8d7e79307c656e7202f35293d2a264f79eed4fb436c2bde0bfac1f8f4b60df3d7995dd922b5afb47b3f0c9cbcf1d9b5330337d89b4ecd1bf9c4f4cb48ac154fbcc05445f34ceff7)
(br 238
(pk 8 28 0x5e8fe109255e99d1b0dfa5e6c762e323e4f5bd56671727a442133e864fc9a74974a7d322b0171d8670dcfa550fef35769c1be7a65cf0637a36c76d2046929da1cec194ac49d6bbcb72bbec6a9b82a29c1abbf4af78f31f0be9617d786f73d7a198679c42a244ce9afa59ebcc277b795cb3e25ced57d3ac53b430643245cf3d79885870d86f3faf79061ad79dc9e88811bf1d83f3be9a2b8053bce4c8bad57382e1a351583fe6759e653835a437a186513af15ff6628617d76fd98d4ae29ceb11f1d84733d3b1b3fb9e61afab1f1543532de33c29f48d3e7fb9a4d903e2fe3b34cefd65b4cc17e3d0de37d2a36d3a6e6d73c92bfd8df626023659a9f)
(br 245
(pk 8 27 0xe7a4ade9f808fea2095ea946f1fd6b4afcea3b0ccf9eb6d10bed1ea669dcf49f9ad7a8f53fe66683e0fb7b55f7b5df661a94a70134aff44b1b34fb561fcfa3332f1458b835a2f5458dba8b174ed3a22266d24aa57380a365b55a7c653f59e528447d3f193cf9cb78ec5effaac173fb756ebf6339d2515a7c05445f27a52e97690ff30f885169d61833378a746eac8d932ad467e0bf3c9eb553f06b92a3d7da8ed864f79f386137e3b1b42e4f42fcea22f9e6b3fa68645283ed6ab1978a2c5c44b6d7d2ed2fd9ad0c4f79e4ce7e3b0cf383eda44bcc327f9f9f4dae70ba88be27e667ff7)
(br 56
(pk 7 21 0xbb19baa2eb5e95f79a62cd3866719176861127f1746eac2393769a4889e990ccfa8a3d4cdf73f2b9fccc48de1a758c2d7835ae4a9d806ef58d914e8f58ecb699bcf9e1937f3865a185d1ea665b6905fcd445f)
(pk 9 30 0x11b4fc528893269d467e7e2107f9e096a835a5bc612df9d334ee7a24a9f04f99aada66a3d35c3ed2cb74caef1210df4a2961b29ca68966856ce37d59a48ba24590945561dc868ec65ae9f593d9d8f8fa333252c7a2e0d68c3fb299f6c35d90ab50124a9f76ba66d0fdce265b46d3f338c8108fb79155acf2241132a249453885aaed5589f8ff3dbc6773bec5c6f8f5a196f1d8899f328d8c2d211e7aedceed368645cfe821b92806e0d6b4361b855b78f86a669d82ecd2ba3d07ca703be97652afb69c9eff5db0cdae9bb51b33a7e229f1373d5602324fc01ab0673e654442d50648aac079efb09f38c26d798645c7d17668cd9dcf41ad86c691f738cacf886191f67f3345cb3c5380f93debe85e653e02d219c5f1c36dd12573ffa88be2ad2d44ce558f95d3a7f7da55fe9dbb44c333f2959ad0cf36d14e2af549288453a8bcd2ac34ec4da194b3f27acd0136c362544e7a4f79a8ef9ce70be3b0de22269dd57f87fe779a7ec7602a22f8d22e03cf3cd67f4d))))))))))))))))
(br 44
(pk 0 0 0x0)
(br 244
(pk 5 20 0x1f219fcafc16ff0e82a356bcc77a8f6e814cd17490122a4a73f94210e9f)
(br 105
(pk 7 27 0x47212bc6af1456a99c65869558bfd5f08544b30731bc6a74dcd6b1bd3be6b7f8cf5a63510b22df98d47ef289322c16bfdd5cc2409bb33421235e8b4776bb0c8aa6e328f72bfd154deb49)
(br 54
(pk 1 0 0x5)
(br 145
(pk 8 25 0x7386f9d0df144f1d4e24bcafd9ae60233d58dee5717d4ec45550fd4ee4a0d8d86d0d466b88d29d95715ffd12eb42643fcdca55c4803ce83ed2d6bfdcf1b1cf1b19e3a43c1394eff2085f19e722aae7cedf0d83a2179899ba02468dc531dd59ba3e0117c2c13a6ee2bf1682c8cab021f9f90d95712eb45547a66bb41500b18e8051be5077fce557071252345a3c4c2f95e0d3f32070be99bad7f8248a3a33dcd3b0248d1694f3754a22a389fd2b76251e450be463222a3f3895dd36868af44611be66378e9120b4cc65d699a9fc6da419e8db9f1a0c1a0eb717a7fca7f)
(br 170
(pk 0 0 0x0)
(br 88
(br 194
(pk 9 30 0x11b8922c6c3b3e0e930c9091abe46c8debc091b29c8dabfb0973396372f191b2ea7e6b83b1bff3ad7973b7426afb9c53d29af1dc19925738a9f5f8e366118c75fea9d3aab163130f0541b128468302a5eb83bfed851289bf76e8362d97fabee789f9906022cde68a62a4d7e220bfce30facfb3cd1113fb94b9e729855f5ccaff8a36720dbb1f6da17c3edd55a0d2d3f10f17d15ce2ae967e43fec1b1e8079e4bff23da223d87b9d53b8a8c8981b79110e787ebce2a3b1b34366122c6e548913f3f2da37568351c4729108744a93792d6ced1e091e4c2ed21e8dfd9afe72251b22631251571bc712dd0c37675beb3741b02a539c96f948d8752a47b8ec47117ac53bb5f6091b4c217ce5e709bcaf7824a4de47746d3f5cc1344cf019c6f5e36617dba3cca91edd875b0f618148cc34a26a2ab350ab8789bc885fb88807b41aa2e52af9e73ee67dc6ca51467e9)
(br 84
(pk 8 33 0x96b16ab9e04d12bc118495c270d85f184454770bcadbec7f44bcd1e37c5064267e2eae627768de3791ae68aa24dc28f1879c24a0926b9f28c65706b84f66e74360a81b175aeff6d5daeb5541ad0cdba30a48c8fe9bb69aebb7285b792651fb39ee61344b699e379b66670a49256dafdaafa1b53a28e6d74791674e5198affb31dae56d47b374b1a8da39a2b1bf662b1a95d18b192e56bb9f73394613f9f7fe7d80d7c6d49e70dab6e273dcae786c58b693190e226da8f89228673f3858d3b0c3ae6b4fd1e32127fa4b79ce09a31b)
(br 85
(pk 7 22 0x13f27e16bcb9e23199badb2c26ae3224b25dafb0da17c9efd162b7891bb4b49ee3b02bad5cd062bc92a72a8da79e52ac661ff9f0f068da1ce7c6caf91a6ee546c3e52997680a27267913d05dd86cfb04d1)
(br 165
(pk 7 22 0xdaf2e98d47fab5ad110498daa6bc9a944edd5cdbc09523c985330244f484d8c5f0f24e3cab7fb547f14e9f8665266c6c095cc8f9c26e7a24a99a17fcc236679edcc336e95ebd10a8949e4dbcf11b46ffe527e223d645134a1f10b9544ce791e52a0e223fb845546c23562b7284846c3fab7fa7f3d04a95c2e9bad5133dcc08dcdba2b1099d7aa33d72f3ebe70c9)
(br 74
(pk 7 20 0x1230fa769f73d1edd1736e89c50ad861f136d87bfc87e92e62f827cea4fb0bf245cf9ebfceb98fe71d5f56ae151da53e17c5d449d61f13a223de70939ee751212540e4c4fb6a304cfc14e9f8379c03d8bcf453ed217dd36f)
(pk 9 29 0x2d14a0479bf7ae1e9d4ddba66a4a0d7a0d006ac8c991be78fbb9f29733084dba9257725e71e68945ce262f86100fad0f41a4a940da55ba0d6d079236f57c4e354fc9ae623fe1f5ccce2131a4a254144c66720d2b8b57e9baf406ac1c43f56143d791a4abdc6834fccd0ce36dd39e8822baf14e33c3d7a7f99b1b6f277f35062a95dfb7dc94246bf3984232ae364c8794e5599e957fb545d708d438c6d6c1252e76eb689546d1289a7259984ab9ba889fd93f3d61980a1e57335060920ffe3606c1add1a8ba5be502692ae68c6450e37a61b47a514de6618d1849519305f3dedd4ea49f4093de17e88c6931e95533791384612926728c53599afb4cd3fe71479d8c448ee623d2699b68dad7890d79413099aabada87d168f9f015faf4136fa5043dbccebdf4b31b32d80afa3e2ab85872af5822e7c3f4a741a99d59af2268b90366e589279ed52957d1e3789c8c04cf56589309b35ce6b3ee663a6ab43d5ab5667ca1739be373dca59abeaaa1e6f8927c0946e5294cd24de331f6339f82db95c271f19c4a53a839f35f24cd2200a4b943efb8df6639b8666419e939e8c6ea7))))))
(pk 4 7 0x1fa935c572809bdda0b)))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3.result
