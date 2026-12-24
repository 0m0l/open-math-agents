import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3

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

private def cellTable : Nat := 0x4002c20010a779dd80036c00230edbb4771d98003ec0012a00190759d53aeea40033e001c90002f8000dc00028e7b9d000e339ae61d072ce8b94749c9800391c871e00164719c53a6e21d870e0015300067382e040021e000bb000d98006f9bc6ecdeb7500078372dc1be6dcdfb6d000c280069c000fcd9b650002b8000d40040e002210001135ad6400012000046a9a9356d41ae69e001ea699a535ed21b068e001dc689a18007d400354cfb3d0002e33ace1a066cd8b346d199800534002e2001826599532eca19864cdab24709918002dc001420008b000c731ac618e62cc7b150007b8002bc0011cc3b0c62185312c24002ea000ac609818000ac00038bfafd000eb2fabe400092001fc5e9792f6bc4003c200019000fd800029745ccbaae5000212e2b8400070b7adc5d96d2eeb64000f8b5ad5000358006e16859cb4acd0006480024c00120b1ac4591612cab018057cc1abd000b58005f95c56e0009d000612b2ac400178abaac5695580046c001a4a9aa50009b2a2a815453caea9c6414d8001e400154a5a95000c58001640004a0004a5194528ea24000b4a1a8500040282a01484fca4a7d000608002c93c4ec9ea75000a3800489384dc9ca6d000538006640008e000404c9318007b1304be001b70001e25a9612e4ac99a55000d02529413449e00111000c424a9212648e0013d000b98005212047c90a3c4891d26a8e40023e0016d000ec800034004288ba2d001078000811444c8aa25000fb2228811843e0004c4390d8006d10c42c8ca15000bd2128411a41e001670009220a8210640e0016f0003280079c000760003f000141fa7e0fe3ec7f9f5000371f27c1003dc809ed000ae1ea7a40025c799e50005a800268f03be00087000c080020c003a6001df000161d2740ea39c759cc3b0e51da72400284719c43b8e11e27010237c8d9bc530dd80025c003586d9b5000c61b26c4002946b9ad000cd8000c40008a00052348d11a6680d433e000fc338cd8002940034465994330c98002f8c831c6a98d000c98007040035061984310c1800654003ca0004f0003317a5e0be2ee001bc2e8b917e5c0c02de000d42d8b58004d4001e60009900071162580b22bc5995c2d0ad18a564001be000d1000b4152540aa29e000890003a8001cc003de002270010d14250400432002162789d13e4e400406000b8268998008889825c4d92c288958008709424e0021024891146484003d2001d02388d11e460a422c52915000bb112444002a84390c298858003b400272001af0003b8001a4000e2001f30000f0fa3e400022000061e8790f63c4004483b8ed000ff800098741cc3a8e5000190e23807e1bc3f8dc2006d102360821ac418d5000ad8002a4001f0338cc1a0650d23208418c558c5000468004f86017e001161785d8002c4002f02d8b5000a00b22c05c15e000c7000c380076c00394298a5000280a2284003e02789c1504d0aa264002ac25895000d2800734000aa002290000d8008b4000060022a10841086200440fc2287d000f107a1e4000c41d875000fc0721c0460dc2386c1203580065c003aa0006c0c831066180340bc2485c1582d8003a40021815855000628003982809c1484d000be8005782408e000cb000dd80073c00402002080781d80082c0005c0d835000098000001805c0c82d001068008101404c0a8240701103e0802003e0007a0380d8006c40010a00060028090160400c01c1080c0880504a0202c00c3080437001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x200000010000300000000000000000000000000000000, 0x10042169421c04210840000000000000000000000000) :=
(br 92
(br 126
(br 116
(br 145
(br 156
(pk 8 32 0xea3c56cf98cc1fbdaee1dd008ecbdbcb4e906120d4a293c139a113e4835204b661dd0089cf2d3ad242fe29ecf6ceba7d853cd9e3b33f383ae5e88ed3f78bdb957cce3b4511ce4740960f9b9f4582e39b9a223a0db1cd4a4e37386e7353bdd6da7eb15d3b862da7f7d2c9b9469fac1ba9a3913af2f0451c4c39b319316690a89545f67bbc72a444cb4c1cfd8f8769cde934ee11fa0ef9f6c85c85c894ecfc309cbe9)
(pk 9 39 0x2015339ceeb814594f42ebbe189f66af1d30ebe63d2ae898c47cce15e1be1a1a2729cb6f378d0f1d130278ff499e28a663176c89d5d29c4c3e67eb02fc07a58609261b976ccceafa265bb4ee3fd4d12bbbc6848ea8367f49887c4d3baf667ef02e7d8e674a9ed8e8cf7ae50d3eded133fb9d1c7ff49d88bfe7d8175748fee5781f27e9826b869e8f5abebda41a171892b714765a74f7b5ee455399ffcff05ce9bb3ad1c743e62ef2221f6d088b8790aed3152648d3c075c0bb0d5f11cd729c04125fa05cfde55744e8bcf1fe80bf5cd76a1a270f6f757c0135d89170da4c23ecee5c1bbdcae86b5dce22c31f3288abf76f2cbc3c9d4f88ba91d132135f2b7ce41f274535edaec9f0e4511505169fe6c2b97656c89c7645bca2e05d9ebd965fedf75b2f071c95dcfbc61f4143475ce263fac90b3cff75ded1c30de62e441d26f456b4522ff88636b2f3d0afbf772ee7d250eed95385ce82df0cf61c3ecf2c9844fc643d22cb7d97a2ec30dc1cf189f4909499d9e6f9133cd7df3410f5076d4c0b3d343eaeb65eec96278fde5af8a78da7bdd690e57c596facca53abce899fc849f338a7827973cb))
(br 159
(br 139
(pk 8 22 0x4277f66bbabb9f7170476789e2cc4c61fecfb343ea502e9dd764fffa2e878816357a771303fb9d640f3268da2f9ff9e077b8f9fc45b7dd6e604b19ef9e032c9f24b99e5f0edbba1fb20063b84f3f87b7387defb347295879437365176193e73b2824eaba229d2380152a6e7e8ec8b8183a26a57b348a45fef7338359d0e930f61df75749b171d9024f856ffa227ef61cc366a91c3ea533e78cdb0110e797c7eecfa91727)
(pk 9 28 0xfb9ad9aee1d69d447d8e8fb43238ed169bbe5ce458e90fbb4f170ea30471f8b98d2d4c377a2b260819af715f52369c1343b34b3193e75477f8be00adc13ec5684ae4f4341c7642e777b7dd6417cbac1d5ff71d235749f4baf03426e1c5c3f70cb35e65deeeaeb0190838c535eeb66745becc3753e69aeef4f90695fca4d3adf227b8fb22630f93e6282c19868f76574d393d90c68e0edf2ca1ae777bdcfb416c91ba9f44d2c9f267c7cd99a3a0b857f72a992ff310fbdd17c06520fbea9a1fbda703bdc1f1727c5577a39dfb21d6ff38173fde9bf6c557bb5d5d69db302e4fc5aef989b812aea6bfd3bc5d05b35dc9b8ea0a6bfeeeae5df20693e4e678984e0d281f4d1393ecf5daee961bbd1f60d0ea3af62cd7803ea472cb12100f6673a926e3abb12f5753b86e8957c514f360caf3da621a47dcea55537fc17f))
(br 173
(pk 9 29 0x42e906a3d222fd50c8ef5b30fb069ba6b2f52a0948e9d27ac3ce2e81e6d986e06a0b645753847e5774b57cc28ba016222fd50d57d873c9a57fa72936ec8babca7a204512502ca205cfa4a300881a0ce6ca52f967a881a9bd7d17634b7f8ac3748329e4379ec86e511fe4e969d77ea2bf97065282a35f8645f4f26e39cd506aff49393f6cca11df36d7713b661f64f31d45c5f69e53ee579cce98d747ca5d7a0b06d3d5d45c4ea52929cec0e8b9e933fd3487c4ae30343e3d96260621abc4e06a6e8253abaf74b53290881bf87b6f1cea1383753a0169db2571adf3d48b7d95e99d766ff378cdf9b9d5e30e14e85dea1a0da00be48682e9bb7d71bfc4ed99a118b09b813fb65605f35e18783e94350ba699e4e506df53db10f53b7d3e10345d7dc025d58c4fffa176187d8e749a3b5d32406a44d1b4c6026d80e2e0bea606218da6378d86af291dd9b9)
(pk 9 27 0x4d85cb66f6b1ca4df03411cdb1ea31ef314f166ffb83e1c45fab3e888d6c1c4e0d3bc1cab5ecbc5972a5030eed981ee7297b8cea736639a529cf49f425294ed9b11ca9518f62422895d75c35a6c3c1f6e40d351207524f9d66c5ee11271594e3e231f61f529173a989deeca53c94e707d189d0bb5d0f113ad3cf1891c9f9682068f6bc550770378d256f83b5c72f49f3c79ee713a5ff865220d33a9f4838e51c23172122e4c3ef40f257393e9bb2f60ca709cd4113bdd4af6b18f5bf8e7639bf81c888e23deaf4dc23b961b5c876ce946d98ff2cb622d3b0d8e26d71dbad376ccf4fbdf65e749d01fe6728e22a713488187aa74f8f97d92cf5370181246d987c8a68eb9dd26307638343d1d2cb09124aa9dd0ddeefe72a29ab6af98b2f0183b9d7504e92194bac7646d7779e8e8cb81acf85c04d75becbcfb7b986a71c9130d3b8175ddf296c602463229dd71b2f5768a0e5bb))))
(br 111
(br 159
(br 165
(br 232
(pk 8 28 0xe066ac80f1f2373992562f93e272f9e0605a778c591b49dcc6fa524bbcb1d44b3de317c76eb977454b005ce5c830a52e06455de1e0fd281ce59ffe394481e92b5cc6cf1d5edbe672bb2cb300c87ddc44aa938dfc1f44bfd4a5bcc9a1f03954ea25fe5818a1b93e65c59844ec23be45c0ce7e68541117636793eeb4db733e4298cfc7f2a83411802de0ed9b4b8388bebc6b64d905d2c3b9af941f720fd297b164affc758fb1780b193)
(br 222
(pk 8 29 0x2d6ba34d4ce0342445d8acb9c7df5954440f6c4f5745fd73e8972cd34d1fa8ba59dad9231590ade1aa9aee969ae72abf94c57fe7fe534f1fe9b7d7b2cadc3ce6031f16e99f806bbaf65951528fdcdfee4d718be8ac3ba1e1f06b42eba1f348ae48dce0f9c818e7fc3b2d05ccffca3f99f2257278ec0f13683bbc8d6d94860d299d6bd91c746f8ba8a9c48de05df2e02f941dc33e5907cc302e5945d45bd1a43552341e15b5d1bde154ebada786e3b21a88fb40870fa6a1ae783b8fb93bce7fc03464c3348fbfcb50f26db15af6672c917a23f31ab)
(br 242
(pk 8 24 0x319973c3ee7230183e5bae4515c0c19f3395445fc019aa0273bfcb18c3f564b6795dceb61ed96941f45cdeb622e3ec64ef560fac8fafd115293e7687dd77352a5d3075f62f8ed0f68b9f845dc9fdce84b2e7b5d2ffc1dda78feaab60d35cd7413ec59b3eee7f319080c5df5d88c696691722e9dd22fc9f012691fb24b2aeaeeff22f3595a7136972bc290a7fe49f7e48d5333af672bb55d12e7e9f3fe59fd8ff525bd7b4b7ec7e823aa2bb965941716694bb55d31649c93e6a0ee758f67cba69c8fda721b290a761297b464c10395f645223155a3847fc9bf2212bee41996ba111f01e1f73adabaabe4f26abafe1fc7b352329c6809e86ff52f44863e65c6b23a41b24035ed17aa399dd123a2060aeed3b28fdff07fe5cf6ae8e73c1ad56999f347f1799f)
(br 252
(pk 9 29 0xc9a6faab455244b8ac53639e3159492848b3344da42b935cb3ccc63f5f2aea1602534d878bbe19da55ffb64a65dd898e587c1f22eab51c34295dfe9655b195da549200221c5c9f4d75b28edfe974b8fb003048c4da619d99f35cd70e677383e06878fb379687f98c41e6835d7004635deac552c913d0fa61daa701267ffc77b1530ed6b9d95056cdf2ccf0fa5965cdfea6fe1da9a0f7775b7ff8ff60fa1aa282caf9379681d8d4c63e6d90124ba940094ffc17169f881364e5c9e26d1d5dd1b174949f44a45d1c7dc11d95d6f2687c173f647510f6092ba9b0a57517a635c0bbecfdc833070476a2ff37e522e3ed174d5ed20c8edfd6464c6f2d5b071368fc1a1d18e1e8d233edaec1bacfee73e5c3e25e390307d652d9e3fc941dd9c844cfbecdeeb3e8df6fc18e4ed2cca76241d8739ab1f8fb1dbadcec423b7d3307044bab7fb99d744b47e06db2bac1983d93e571936bad689447928177591a150e77)
(pk 7 27 0x25a2e1346a88c6de4601bfb98173933f9c6b5911fc1a3e3595d26a9f36c130ae74011acdf72e05c59913c56cf415b391cb1a1ec39ad3a12869fd89748343577237c8b285446b5ec56cf5b0eef19ae3e96c317d0f7e8c4fad75ecce2b3f534b2a3560987d6501315b0f664e7a922f9fb4a35c4baadfaa5ff)))))
(br 140
(pk 7 23 0xf7cbfbadb1a1e2f977d74b1bec7567f802852da89ab6626c3b68d73ae99127cff6b9ab0c4d2d6d2790b9cf73666cf5cac976c1a95ae5e99ee74fdc9286ad0e93bdb425567d4ee87b42b644fe4b70451366774f7427a12230117cff8790be43d96b6717364d9a5c7631f3510701b9)
(br 125
(pk 8 24 0x4ee2ccaffbd71662b5dcfa2ab1d301b6662a48f76d8d76f4145f98891db27daaf063dd0f714ae5f05bfed98be4f80d9fae4b94e4a7ff3839ff8bebdb3fdd312aebf797753a5c9dcc4e96c06557fb98ab4e67c5a8ab6ff39b78b8d00b66a2cf2a88b7a2e5a7d01bfe99cce9a82bb1c1b65081a52e35d8db367a1e4235995e2e53fda68e8d76fae983ef261689ec8171dabaa247311587)
(br 155
(pk 7 22 0x4c558565fcf18f9b5cd707b079c8ec09267ba7d5d16a2e7337645ac4452d66977913d9484fb31cb15e341ed748301f94c6477581a659dd17234fb6545ca40d4ee434b8420f44f35cbe967bb5dee9125a7a77a667b9dec8bb11c90cc4a5cd206ad26913a00ff715c55ec371d955eebac8e72906c321112af3d71d1)
(pk 9 28 0x12d176f739f6d3c26aa5a2f8ff2c3a525530606c5948948a100d0c227651eb7b92d9dfeb6306fe3b144b037ba8c260d22e177fe983a86e752e40a77448986ef73799cc67d91dcb98feff01e8a6244f5ed0fa61ff6717524e62299f7fbdc0051f810b31f10c779e7fb3494c9f570b978ba9c6bbc371da419b2de4ce0424f0f8f631b6ebb66cf29ab9776692f845d662001eb11a6851d99cac8b898ed3bbad692913d1520cfe45e978d6e76527d469716e9917d717ca6fe5bbbc111703421fd4f641a5375bdddeb67f524847606a30de4db36799d20c8445c83e2362e787de50fabb0af73f970fc3c59736bbf429c83ca9f2976253463122314eee75a0687e95bbc3e62fda6e857ca2efe1342743fa3898775dcaeb65a7b9d65966a7b444032645c3d8edf2b6468988d3655749684d4414213c22428c01fb54dfc96ce722117722d375bfcad4bb9cd4e94c7f47068fb21f1765e786457f99a52d1752e82b663ab)))))
(br 103
(br 165
(br 105
(pk 6 19 0x9e1f36ba896aad14c30d09834b72c5a761f4d78c8487b9f031fc88feaa0d6c652eff29cfbc2269acf7219ec80512f3034aa8a5389b56ca79fb7275c834b57)
(br 215
(pk 7 22 0x103d2034ee2cf7af61b9f67f89da4aec14533954ae9ae4e98febda1e633ed08ff9e22bfcb1f7347f6f8340691d58c3a653a771da0b7c85ffa78269a87bfc0fc6035120eece1daa983cf226f6591fddef74c18354b95caa63a61cfd6813fabbd209b55608ab1496a773af)
(br 237
(pk 8 28 0x60c3e0ff58c23d87c42aacaae931575cc3297ef9abbc1f61cb1ff6d855d29c6af751aef74b9daea55a4aa67210f9ff3cc30b70ffdc8fe4426032a8fd358b8439e392cb7c0969ffe7f731fa3d986527fce48d1721267fbe61213a21f06f2d8502035cc57529364baaa264c5bb425f59d66b4c0695ddfbebd80d148c84e4aa1f8799e8a97359fd7fe86d7a8964a7416494bbe94e1e6694533b5c21e6baee7334baf9ad229c7cb481909694641552dcb2be69bf5673034ebc329e7d9548c85fc4404fe6e6e3)
(pk 8 26 0x3ec9bfe115b7c1a8efcc517f35983f74cd2e769fd61aaa94d8d56759a7ebdb29c52d113691f3327914d2afc609b9f58d6408d5192d084c7f86d1da2fa017eaed428b32c86a4d2fac2b099abe98629993daea2c64bae9692e68c6ab5e22ea5319569ad99d352c370f91e78b201ffa998caee4351a7ffeb8cdacb0b8476b650d2bc9cb86a4facff804c3249fe26b8dd6c67fbac8832653af6635a544372143d4a739e227adbad69113fc3bfdb93aa13c8409fcce74af182e0eee63e1cc59a4294c4fac0bbc642673ed35ce1f5a437964613249c287a589cb817e642062014b1b5011fbc3eaa943e47562b99f0a7e8e57b1f22cd22553916aeed3fdd6c34b30c0c463e350d6ed22e7a6837f19397035fc69))))
(pk 9 31 0x2bf64d92d40257d14832bee30dc45f26acf755d6ca245d25c493af841ba97b495e57eb834eafcdb186dbecaf69eabc326b0b13bc99be73d9031beaf75a251db8128352ab03764d7ef2dda4c51c03307defe08ed9a77d72939f0cfef945ceada4fb5b0331abd9eef5ecce3b42732380254206ad2625f03775bf98c811db9f5b559122adaba84aac6a52cf77d282206e4571303130384aa5d1a7d9afb2409694e2b69e1dcd43522703b355abc048a744be5172398e0c1acd61ea25aab52b66d914b636a94ed00714f76774155902af8948a617540dc8c26fe0edb6569134958c574d7352d61a96d83473dba51746a0155a831832b7b49739b6c2316bc925543cd7528175b43b99ded15a9740541b658d255a45f3e89e7867d79af850fb65c7ccb7248cd7b249804f758cb52517d692ac8859d28c6e4fa27fe11cd5fe8529c560f7b22282af43d48fd9f68d22841aba06bf9cc67e0c907d27dbdf7c370357b3e899fce4452517d69efa606bd687a83a644f7396c333ee2ee703034fe3b1fd08431742817652652ef08d2a307778dfeab5b0343edfd09923fa18211670067da1260379c038a1a84d0a398c3ecfe4706ba534a773bdd12b6621b88f7cb))
(br 89
(pk 9 28 0x7fa58b52d4b9ce74646d74234acaf71f6a35665261b2063ed98999d15fecf03d4ae44711913cf78a1d20dce7db0f983d972e440f606a5d93ec472cc8cb59e974c1f52b9dae87b3dfe7d9d28cac42a70cd32c4595561ec56e75294ee673344ee4774954fb0790889cd79153545cd8c23be8d9a7daad5e1ec0d02e52ffe7f8d2a62ac94a312bac84063c6961dcaafd90aac8a9a1ad97fa395eab3f1324e320447a5ce7f9fe8681d1d6a88b308a28f62d1675d169fb9c42917caee7da6c6847a44c470318c8e5973aba0e9a73e7a9bfda733e9765c8e5d29290b9c0626eb46a8817ca0fba5d647e6288fb980d1812f471ec7e06b3c3ba4e34eea6d214b73a97218e4cba8ec95dca27df675fc844e43b9649f0dd5d315a6a01721aba7f2e86a8a05c89b4fb29ec8774ff6b583db99fa9b5251cf48e5fe07d79148127d35ae86b2872e62a6d3ec88aace421ad1a5a9de853aac1)
(br 82
(br 180
(pk 9 31 0x3a4aecf15af74dce43414529dde6715d6f9948be96d722e84af73d9034e9caf72d14dcede181ec0dfc037201d29157733b9d4d059e7da1e62724274ea8eaad46d3c4d92bd87c74438a07fbcb53ba8959cfbe84f5c13cf012e7646285d649c6063177915cb2ab9b2e7deeeb1f68d3e7b8c6354d4863cf89f6cdb1342876839611250cfb0f8f61c22faed3cc6d80c4d4a3af7df10c471765469cd4ea69dc0efb10c7b00c8c4c550751211f39eb806af96cf6f8fb06c94a674cf1f67486072631e68d22a9da791aabb47714e3d99263419bee70f2a83c2b870f62edd3e2b9a980dc8a760c539d133f9cb93c7df55be3ed024ef1296f9ed4497d2231ec0d1cb8d6b2d83fcfe7873271a9376a772b8ac0342a23973538a7131eee309dd4f5ee60344ae9653177c117191b99d15b7c1d1a1b90214f4081bd29dc538eb7c0629f998a013ffecfd8f646db11d12dc1851fbca9dcca8954e29e14730081a01bfa7c0cfabc3e2eb9c8c5613cae61ed0f07b65a246e6d39bf93e961bf5bd)
(pk 9 30 0x57a67deebb83c07d78acf541ae30e3ec749977069773d7f2bcc502a207c3ac81f0ee496bb6d96e08b2974a4d0f8b32bb0663be0718db3f9c91bdd158be8bb7c0f2cd321441d79a538770b21e94b6c4af7f73391ca6a58f83e5b963489baf172acab821fdf8b15a78adb2e7d040d33bc64635a94e694d0ed760dee73b6a6af6f9086949708a75e29e2b243e728ba896469f145f5a58b0b7cef26e70f1fd25030a756e71315a973d0f17d84e4afe61ecc4cd2928e9fc428c07b30395e433ab1417c9fd70e572be095ea7960ddca881e2e4de659258fb08fb2dc1033bdcf7fda2adb3b30fbdd1a4691a9595ee1cfe533ae674cbeb0e89b2b5d1743db373a0b06539fce48287d795f6c0665a5520e9e9f646574d3fd2806e5cc7aa23d3a3e33a9c19a3439ca9c5d0430b1a5b63d5bd739a4f508f4a0c3f7843034fb6bb3c5f1d5375bd87873b7b2033ed0aa63bbe67bbdcd2c35e01a955))
(br 151
(pk 7 25 0x45ce6d7e6c1b65777bf499ee4806bc0e3e7f19f17264233e2ef40331bd9a93e22e067681c3e2da773955b9bef81211da05d0d44af73d5a1a83e271757087d20396878355ac2d9bad7711a516abd941a3d53887443d45c3e1dced9a59d)
(br 173
(br 54
(pk 8 30 0x1e369c6f1a4d86a67d1ca7b354a4aa0319ecb403dae031fa97472d0f633da18bba96acf76429a3dbc18860d0881ac2bb87b11e9c836f8f6bc4360fa45b949a4c46cdc47236da6a41b063f57a1ba7993760d1a23174ee1129799d00d218743ba2eaba6f1a68355eb662181a6efe74934896a359aaf94cfa2548345c5a3707e6e27e994867b2182796856451733e4195c7b1acd56cceb90d947b63369e62ab17cfe725b73392abe43e9a5dd8b068bbd1ed29443ea5224d96a7)
(br 61
(pk 9 27 0x37c6318917c323e0cd72d0dc0ddf5da8d559eec19fa694e30ae98ff0b6663b6b081e7e94e35a9a804a4d7b5d1a238feac5a9fd90fca77c87f8571a2ec3002a0e4918ba488a6d5396a6ef76c89f47035569265db2964a2f84bcab2698d24924adb61ba257493fb2ca559896d1e580f334a934e6cf49fb438d18c64db2bcd764c54b7687053b693e5a7e06db3de5917df48311654d2abc7a794a45caa1c98869179babc3f43412eea7b66cd581cbe238beaf74cb1aeab51b794d964cd3648da626af65558bf840f25a5c0e074d0787df2356129c445f727f08ebb899a70e3f1ba250777f30d4b8fc13fa40f0a09a9f64c1d7b2a2e3fd4ec21f072d3f8d38dd1f9a418b74aab16cb7358eb917e673ca3b429e1afe5dc805d3e9291d56a6d58161b9a2ea0c26d23a2e228954f44b6bbec933eab3f145cbf8fe97e335d25af1fce4991774c831fdae52e9eb50c731fe0f7c477543e857cb2a4e3136abdbed3c1c3bb067f06ee6772771aec62ecaea908342aedab4830dc7e26af78d12ba60bd)
(pk 6 19 0x19eedb2aad4d1707b65c9e26cd53ad68b94ba3b354871a218cf75ef71e867b43906069efbe10d9dd4f9c8874e30351af75a45c5b4a962db6034dc8f3b860fa4748ef54af77f39c1)))
(br 154
(pk 0 0 0x0)
(br 180
(pk 9 27 0xfdaed99bffe1fe169e658260d887fd616eba19cdb366ff11bae8b8bfcd2e050f1faed070d7ff27df20e59b785129887f990899cc5b8335f64ffd3c0f1a6c9329b90f886c4d9a522f041bc4bde35ca71ad30e36d91ba7887943e6ba9cc1b12db92113a5ca65b0e9287c4dd6e7219657b2a0ba54a42f70692df4fe45dd27da3456d92d3064d2c968e825353b9c22b6a621d787d85549684e97210d4e805f2eb515345f9920c0fc9ed975a2e8d292b492cb512d9979a34475ffce945caafe7c96b7cfde8c1c5c45c0f9b6601a136438ac0f099d09f7877201f72147394c485830eee76cd040d3fe7995ee724f9546b64a9731af00e58fbdf6c8fbe4f291f7835ac32ba6e8d25a189feb6ccdf0698606f9657b9ae8925301b935f991775f4a1506d8c37e87ca53ba14729f31071ecdf4107730187b7fa591746db33d6c8119ed863733ccf1bd24a7b213efb112d6c9d35fc9e0ef7b0377da976c920edb9d170f7dacc4f8af45df6b43da0ba586e739e50fefdeb038feb8fd6560c1a0129f0fba5177cb2b5ac6742468c62eaf11035955c1ed1765732139067c9f2665739095500bace43e4087b7497b8d115b857bd5)
(pk 7 28 0x2ac45376becdb2dba4875e5bb8d865b6cbad3e1fc69b2ce0048bd062f9fce48b8187b429d23f0193e92ad2857788f5e2f889fce7064214f41af1fbd298b5eb139abce5f48b83badcd05fe4c111367bd4173b067f737b98ce9723e0713397f887cc40950ae7213a018fc754862065b63a5)))))))))
(br 115
(br 145
(br 95
(pk 7 26 0xb42ce5ea44eeb66a8fcf5b37fa4a0762bdbc69665e33cb0745af61dd0de98451b99ecdea71ea9f794f7c671da2703dd66f532946bc88b9787750d75bc663779e52cf1875ec37906779ebfc4bcf24da4d674ee812af89c99f8d65eb426db812986a64f49c63b479eb5ba584c2bba91c986b52d7b02e37267d8bac9f1ea952d4e3cefa19bea6af96fb90d45537f)
(br 88
(pk 7 22 0x7bd314ce05c05d3e72431a77a96a7a695e33da392e2d978cbc8322a9778862953db0b46e1cfe2df4a896c9c07a7d97a6ef88ef231a4194b1489207a350b91d0d4d11dbe1cfecbcf6db9b92cf27feb)
(br 74
(pk 7 26 0x2172380f18d034de302ef44e763d53c3b5390bf3ef68597a271989b59c63f7096378b341de41986fe9ba2c477965e78f7c7b128f2a42bc3bb8119ec5acdd513a177ff491ca7298a9bbc67945db778ce46b8121affaf33c53929779e5be861db7c8ebdbbd978cd4d2c810afbe3739f037b69a97d2a04ae9aa929cbfc76df21b2f78e28722833d8dd0bae37a6fdb65e96ef6f)
(pk 9 39 0xd7962078169fd2535a4b472dc687ca74a35fa533e2b5287f9f21b20cab141ed33b6f2298fc623cd7b5de52793c6433c871031632fee4cfa58811dd76af5b43e9a523337a2fac5a33dfeeaaecb44e894ec9f5298a6a5bd7ba2c660ece4b3cbbca51633acbf8df97b7c42f3721cddd2a28ba1744a5925e9f86f732e535394fac633b14ea71253a71916696ed2ff2a9c93d8cf8be33c6a62d8d5142e8bac0a6b5c7703796b6de1ef606defbda45673ad45772d5d9bc3bb9f2394e6e85dee0799c89ef201fbe72ca5f08fe33ac39e40f6047e25c8bfee051ac2f6deca54d3c913d0b8cc8fde298ec6e2198d1d94b233c86e062f3e29fac33db78bb69b38e05037190b965e43b07bd10b9031429ced15cd2597a1962cb431edda3d33e9e2d26d10de5ee9af6bbebc0a7efdba6430703c514fb310c0bf3e6f5ec5f8b22a926adaa57783dbc94bffec78de9bc4e4f67f2192c0eee7d695dd0b81eaf96cbc866bbfd5e8f8655102e41c4e4ba521a9f12fc626d2aa9e292de31f10e2e073c6f54b35ed229343a9778bd87793a64181cf26f29ee30cd5630f6d98aded0dd6d4ee89d768041d2e98f51d4a4f685d20ca71d9487d3486cbfac79267f5ddfbf83))))
(br 139
(pk 9 30 0x6cc1da1f468b218fd1235bb43b804ae05be591fa250f1ab0fb4477711e0caa8aa50d9e18d76d13b64d9d127d765b4c6cb79fbfe06530e0de351fa2c0e9d7dcf9b33a07bbc77d59189c3ba2e2cca745bac81378ed850f6cf3cbb6308b9d51bb9188df5fe1d3b4e047c6c85f477dfb443af9b2de23af00dfc5a8babe631d91c1e3187d0207766ed38e89b481df790693fc855fcf94cd308dec28978ffd10661bb4c34e2b8146ac0baaf1908eaed925b4198f0ac0a5adcf90bc67fd06cd5441baa5b9b461ff2cc5f1a78d6c70f220d64734c3d8413dd59a1bc7515e3c21dd125a36856d3d604fd166883077c2e05e317474b21b45f73e42cd232534d6fa2358c6fb1e9ef1908be59551c0809533e3e44a3a9af2453530c5816f45702ca0ef84f2afff2bcd4883bb8ed4d0fa2f3c6f1cfe11ad3213ca687e94632ac7d41bfd14bb9d06fa7804a78e98d4f1e10e15f798b0095d26f0da1b90a2a240dff65958127cfa428a0fbc8876576af9da60d5f45a0d4c1dadffe4d3cddc6a06524759e01dd9e51bd)
(br 136
(br 159
(pk 8 27 0x21763379fc5f4543d0d3ee9933ea6ff7a75ec918fb21f4cc4061f9629fb6947f9d94d7c9ba2a2d0d1d871833b3f70b948774a7a6ed95a0d25d8de06fb0745d14ff1295f1bcbbdf9b919fb8ba94a48b5e86c8307fe783a4a25e9e1876f5b2078fc1735cb4f6b18fdb286a940396afa18af95d0b8174029bfe7a466261bac5d42f2c061f52c294a7aafa594ebc8699f7f9da0ef0d718fcfea50190dbed94350aebbb863bbf72ecd7afa9486a1ea48ed5ed76cad747446ccd428ed4a96bbd387fe1a1eb8cae0787c24983597b5eea6679872d454c092bbe520c3f765d90c7740d6a7db6e5c67f5be886035dd3e9fcf677446cb515eded7594cb2070107b83450da80adacf03f0c1729bdd775173d8130d00c3e2f87ba514ff6167da3fb23c715ed1f840e1a2d369e8d6347)
(pk 9 26 0x18dfe4dc06b661a3a2511c1b1476454b6722a90ed2c0684e94833eca485d610873b038369b46fdb0181c07162e7f1d553c767dbd00ef18775a4ce52b6afc5c33edd26332edf75b646e450ed55eed981706f3742ada906f696c1a474d2975d78c7de3d452973e7f78d5eb6ef43db3a225adc545dde0df7cce42af75a15d23b3bc775f22d13fe78c39630c7fda7a8cdf3a5ea9cd74b22c4703267c06ef3d1b8edd6f9c30130d1ea2d5e46ef6103ed23f0fbb67a575cbd36cd0a1eadca07436be1fb18238dc7786638a2157f7c57a3a9cc367d1bb26884d39664db5459e5925d29ff8520c370fb663310284a6a4c4eb7f65e534b8b41bfc4bded0da3ed71f5955b3529863ec96c9083dbd26e8b590fbb6a8b664baf9f72916b42ce1cd22d0f2321610da92452b0becf4b2d9ab956d2116fb96436c3c6592a97d027b14534bc32ba172c9869684c3b6d9234dd20c0d6cccf6234b25e1a2f978180d29b36aed4569e47469087d7b7a1bb18c6af9854deb65ed6cca52f96dc199c0d6f516af81a1df6f))
(br 134
(br 159
(pk 7 18 0x6b88ec68a7a8970ccbb66eb2322e0733e5b2351d0a671acb30c96b463a3770398663436ee8b13697485d172191d3545d6851ad79349caf2be280dbc15fac8efb3fa2c470e273ab172d4dd1698a2c1b186fe04d44fad307343e2ba2fb23b6cc3ba51433ad170f96adbd16ddf7c9a46e1a99d)
(pk 9 30 0xdfd7319d2206d9af351706f1290d522061773e673f90b5e0dc8e85cce1f7a4dcaf26f17c36ca1c522e4e0dd3e0409ea9e18de28814304f6cabeb4a41812df43568038b9790d33f7e896c06fb1e303eb1d2309bd360c0cdf99f2900d187708f81c2455910da4c2cf5b6941edbf5f30ce9872ceb45c8af54d2c3729a5ad22e5a96e957e6f6c46c360c4e963ae92d5a6eeaf3522bad4e019248868d9e5932f8bc31581e45a94557db26310bad5a49f458b58e5859a56157c3e2745c7a968ad38024f8138e943f440bc34c30ee3d42596c81e8e0b58e5a68d5b329af11a9c67df3b22dbed9b0b7e25af86e09e8ba896d30fa1a4b422be0de31f68c3ed8533e3364955e31ec8d175bb4818906077b37d3d86fc247b6496a2e1f42f978df65ebdbacd54ad921434df1f67fb46cd97e1a90cf6619750d04f45dfc6125e1aed1ac7dda40cfea59a3676d649aa6eb5394d8c29e1ba50265ca74dd97807be6b9d9866807b201aa99cc37f78d1714b75e3ade19c398cb28787d773fabdb34bef))
(br 97
(pk 6 31 0x7baffe07bda555d8d46b329e1ecbeb22f93d0ba2ef73ae692785ac6642d98febca512b2f45176358b6cabec310e2db77b7c3ea51d)
(br 140
(pk 7 25 0x3654ed9a98c77bed926f5f69d0bbdde55e3ec381a1e58df27d01b2ecbdb310cf73b470ec7caf802365e61a3ce0c5b633c8d6592c868199c855e1f65f6937fbc0ced9e58dfb77b2f1a80c9f0d77db30f8c7832dda55f7660d00941ffb66a3170f3bed923a6eaf32e0ed9b5d2d68df80569616b87d5f27ce90d0fa9)
(br 125
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 169
(pk 6 14 0x65cfffe437b86f5e1f5291860eeebcb4bd218afc323bc86eeacb1a88665d772d45d45ee1be544b2f)
(br 195
(pk 6 19 0x85ea41b9f1d03d956cc6430dd2503cb2a2cfb6e7cce1f52a6b062fbc63a7b148c1ab66ff7fa63b)
(pk 9 39 0x1d25d2b9bc0d2d426b52f0ee9b90c0d17455b70db24beb15b9f4d03c7423aee1dd5d9bd128e856bb84fc3135bc77ac03428b87b22fed22fb96dff793ac3ba256cd9e4317475146b1604f3785d15c0c0396475d968e9e70cfff73aabbc5d0da622c8ebb81f862b405b35b520d4dfef7f19164b4542e5503c667d9da4a1bb0d172a8d4a7a25175157773489d0ad381757c9f0dcb41bd131241bbedd2f53723d348334f2306bdaf75b5b33648b5f2278cd16d994cfb961bfade9edbb9d54322fb8de8ceb7549f2d3551176a9be57712e4fa046a276cb3548e65431591915e9f637b603508bb9637c57f96548377bbdad9a2948f5bef610c67b034c4929e6f230777d8cc3753ca5952f2a9099ec6b6b6652ce0ee381c365c6f4dc562769e539403e28ac55ff3b01b1645c18ff4090a8a2e9bb354a50bfba46d929f592d9cf748c84906463ba2ecb7b10bfdfceb234b4311659fcfb001438681bf5d026742e06e189da727cb576a2bd8c6fb12f17406936987128b74d648603e291bd790f27f748ccbdbd2abda0d1fd490c673d1ea04845652333b5da5914ecb061bcdaf)))))))))))
(br 118
(br 113
(pk 8 29 0x2ed6cc3116def8eb08bede0ebd466fd58fba6bb8c2ffbb1d3d77adbf690603619d3bea6bb98c4e1cc73edeeb4e769ebb1ae0d0d7cae327edbbd8605d774ee4b3d85c53136f79d5ec5b02f7685d16d9a58fbef235a73cdca797b4242ec623073b14eede421bb73a916070714e73d067767db9cf36ca798df3d64832bfbe4e2dd7c24b6cb35f138acb75c757b3d15426d7ace29e9fee8ff92ad3de3a6decc84aff38f6ba52e9dc0ba1ed9a6e429d60c98fd506b67b34df45f68f2a4c25f2dbbd196cbdf7a9797b3314a9e207ad65379149d9096c851cb6faf)
(br 155
(pk 7 35 0xd55ed71b0ecb52bfdcd24adac98ded52ada2f8d59ea61b9669f20c26d53cb8f980c37236ba495be691186e9f01feeab664f20453f7d689f05c1773ab75cae05c5f2c8d55f5291a587b4289a8a90d215fbeb64a469db0bac4ee9)
(br 114
(pk 8 27 0x176d8bebd9c99d9ec33ecf2631cf7cc77b4c1d72735389ffc7b147a8a636fa419e56ce69472c1eb964c6ef3d02e07ae3367d986f24089c9a56def345b3de61d7b935f6435b5ac23ddfbb0fb45af1b60dcec7215b967ec7279a73c90f065a449574dbdce9837da59af6c0bb1e0904f4ec34ef285ce817138edef370b75fdf4dcf6885275cd18e61ba7745ada6af1b3d352ca473408f4b8f064686827dd949772d3ba171d3ed36bce6aa6fe382719da6e63483754e58679eb018e72f)
(br 103
(br 165
(br 151
(pk 3 3 0x6b84f2605d17)
(pk 9 30 0x7760e994ec935fade35a5ceef29aa95f1f682eb63459651a5aaea1b6c81ff5b0d2005fb27b5eca7458fd6741cf034e79a8d7b78e424af6b8d69be941941ffb5dd6590dafd8d709af56421853bffa9bf55d1d73b93fdccc70f3fd8e061a780d127d73ec75a4b378ffc849dde4ffea9873688105d091cf5eb79e7fabee44daaec28350ee92b9d692abbd091e73caf7d06b41e1f93ac5ac16b59119f05dae424c13c267212abfdfa09efda9b56906a8978be2b2aa895d168496475cbbc35795daaea4a5b4a7c95f87343b3ac0ef5f4d6ca7c3283267bacb9c0c8363b9dde5b8242b4986072c26d75ad3475837279095545aeaeadbf60329a5a89657b213aa06ae95c756ccf861db8c039061d6182a784d5d3ecebc319e4ce9124a26ceb852bd9e967d2cc3c327febd0f4b1b299d33af72509c58af3b148bab6388167c10981886dc684307f30ad761f333c4eed309691259ec93ac97b199e26351d73721d57adcd268e4febff42e5746a2a58fb82e60bdd8749c1d8efeaef89dfbaf9fb33ca7bf63b2104fafe18770d33986ff4371d1a1dd10eeba57c2e30faa86adf590d8b877347257495aef190a9bfc0c3b01a41a2b1c4c9eddf2c3b639be9))
(pk 9 31 0x5b1e62fde2bdb5f69fbe3b7390becd7b1e46e3309a6be6c3527338af04c3eb2123e8ae6a9292ff1af783ce1ffd5b2f186c687a6e27c716d02fb18335267306f5d16f75a4faa5d62730f66429a84dcbc6277851839dd4954e4f2a9fa7c93eb1fa768afee27792bf84c3391fb158c29e7f2f3a131d638db2f45b9bbe2e0d5e4a571be4fd55abd1761bf6e93398c8b299ac71d5c1db5ed088b9373031c94bccbe6f95f2aa35fb45d0fcf6cca745855b68b33e5daf5e8d3acd96a1286913a8b66f2e963495690eec26f98336f93ec6140b98e7f26cc3bb6337c6c973e62eaf02f8335acfb614b5a6e84bb32ee1a049fb87abaa50d9ae87f35da2cc3775aba6a0eeae3a25b62c2aa1af75da2bdf7ba84a3b5b3575450f45a96ac355b6c1bc3453a5b1744ba122cc4bd17159f4aaff18ebee40d95ada6a8bad25387702ee9613926cbc109c2599cd2a2ca70eeff2d3eadad73664ba1e8b9849a9149697c3064de56c3572061b57bdd46899f4a56917dcdffdf4c74a9c5cd9a90d694353339db67bbd8e8c632f65336f20dbddaf3b07740b2f7394e92918a7bc36af421b538229d2e8a5a57586eb4ee3719abe9ae721b6c701cb))
(pk 9 45 0x18cf8c36be0e0a69b21e653722f94bbcf4734ad06ab5ceff1da574348b3bbc869494a55f69c4cc1971b0d35125af2af8b54e28f4f30d2bfc9e3068b73f354b661ee7d74d8d994bcd79cd0807a4af4f21a535b321ea7bc154121e58f9aeeb48929dd4a8b215a4e5b30f56f789bed0a74ae8d9a12e0c9baadbe92340c6cc0fa68502e52ab63a4a4301abe581b21fd2aec101804aeb593d853cf3687b7caccaeabc342532e906e7b1af49cb0a6812854ef6f06b8d0d20fc937bb94bbcfb4580df9c11e9ccae925bf6dde4dde5169ab8cd9ceba749337c0ca7f661cb57d5e8130d8385cc186aaea492901a6f49396c136cc36b66eef7963875ca1721948be036b9eabdd3172bd183ab457534093aaf91a15d3cd4e06e9b1d77019f6433dc1a59194e5debd1757cec31d280d5d2bb3d85ae4226c74594ee94bcbce69a05c5f5a51642a52910bc9f63b559caed5e96468557fdc9ba2ecbc764339215794eff0dd5f23a2eb)))))
(br 114
(br 139
(pk 8 33 0x7fa94360f653f7d4a670b5a6f39a4d4dfe8b01e9bee6752954366bfb4341d07d743d3561273996e999ee30ea9a904de94ada114d15fe3a3760d351786a70817b5a789bfccea70f9545387fbc095c6527e0eea8a6a718e1a9a09f7629d76670753af4830dad838a7df7bbec53e5e7906c395ef21f3fde81e6a2cd3ca73cc514fcc0edf3c98d17dcaf7bdb1de595d9d451acc6ff43d86ae9ced96eda869f6994b9786d4ad2eca75d3194a6b2f48361baa0e79eb114e83b08fd86a6cbd6e6e0314ce9e58377b3ded5edce40abc40abc39ceda889dfdf7cc2aa39b7de54e6e09a5e54b921dfdadb0d85bf346c9a819d50f9550ba67cc1a9012060197d0d53613194ef7eb06af2f51c29ce83a3)
(br 155
(pk 7 31 0x1b73e2702e1f7fb07be64b186f98be6fc54586d1ca52cf3eeb47e1d26229b4b01adcdc6cb06f77327b3edde526d20d76af86971b2e307371d2bdf6dfc336583cbc3d866936b75d2bd373b0b36cf40652a5334ad2673ca5a2dee630f90b0c741a1d46a2eb)
(br 133
(pk 6 19 0x15efda9d20f679a6e9679398a7970447eb2d2efa6529e54d2c4ebb2dff3ec57f5a0a2b0deead2c2268b528358e727b9bd0f6bd195e840681b2f)
(br 161
(pk 1 0 0x41)
(br 98
(pk 5 20 0xa72dfb85f36a726944a1b8fd04f798ed20d8657a39f6bb3dde597a6e57a3)
(br 151
(pk 5 15 0x3529d9787dcec7758a7f75b5856cf43bccf22713)
(br 141
(pk 5 14 0x5b577987d15763b65e906c33ec0d294b2dad)
(pk 9 35 0x7460d65be1da6677f9a740a1abb678ed2c35f0687bc6b48ba1a4768fd122ff33394aba965b06a745d7a33434a6992cec3de68462eb618ed4490b9c4d2718bebd99d0d7b43babb1f8e86fbe5ec5ecdd375b18eb14fd917c66526a96bd99c75769bff5e3d4d0fa598c763643165b4d8940493d1bba6a98c6a204a558aa7076f6eb5b16c8ea757d928b291d8d467cc1bb663678ed77be4bff1be6c4ca698de1fd8d55f53434c6a0ded7faf6cd504f19f303da7ad2670eef1abe29165f22d2cfcc23e9067dfb9de14e74ef7efdc3aa4d80debd8353db197537da258211c37f0d31383675495d07a1a5b42a729bd2774504baa1b3b37fac7a5f0ec8314e1f34b779f74a30704c1a173ab6a5db20045f0f900efbc874c61ef37f6ef5c665c5f1fa99e7990515ce53e19ea773dd4d8357caf9befb3a57cf28e3cc58aedb8a5b85c61a9d5de6269d5752c8142e451d3ca5fbec9ee766c9af2cf2e75208f05f67aae81757db2e773269d896bc963b868fd0db7cfb60d69215b7f8d59f922f989e99f4d3ba5d2ad298c360ebd6b98eb7e6ecbcbb4ee90642635a43bad3d7b43474768a9b99d4af7293d1f6f20d))))))))
(br 113
(br 133
(pk 7 23 0xa62196f750d749975a516ef614d131d7252aa25a791d4d2cc33ecce87a9535fe96476f7aa7de7ae92a8b2ae8bbd65279c7a591aa1e6bcb524994b9661a1e6da6b21b769d737364fb53bd8cb9ee0d1646292cbfc4f662974b66ffb490d78f211f494e1bad4a594d459eb0ddc5910d794160d85d34e2b1cb492535faf0d5f4b4b5a254cc3e913b656d412903)
(br 136
(pk 7 25 0x75becd9533ddf00e1a01a16f1fbe5773dd4da1d978868723badbe3b9b8859cf74bef16adaa42def53c8a96a6bb90e38e90e077da315514de7d6f13a83435922f81ee91febabac23d8799d34ae87364def93381fd6b4b9c6bec9bcfb506c91fa15d6a67abd8effc633d2dbee58b2bb524b4202e2faecd9d74b29dca79f7de75a3af)
(br 141
(pk 5 21 0x5b3d216cb667d0f89b78f61707b6dbc9d162f81e6729e9b87658fd775323)
(br 91
(pk 4 13 0x1be59643d89d354a3a3cc2aeea6e95b07)
(br 161
(pk 5 18 0x30fad2de5b329205fb14a3aee57f7c6f29d965e42938a706820ee9535b)
(pk 9 32 0x137225ebad4bdb32a8cdee8cf640ba55d4358690633a67ae77b6d8f5ce743b34c1987a5d6f75692673cdcb6a5ee78214ec0bda8126f044bd692a8e99e2d7826d29ec1d7b8173983554ddd67a8e18e9dec26845756c73d7ebbac568b610fb9f17e771d74a909b4ed4a0e91dd6b227a6e8b448760936f881eb04fadea28dfd7b6297dba6f2de1e90bbd69e745bdd1e6f673e0dd29b8df6c13ef17d16350857baf529b87729db14f5ba489f2d4a4365e8c3bbb9833f0ecb2338ef9ab229794dc7b2df21e4535f8689529d8e7593bfddff3ac8dff1061d30dedda2cdb09bdd476f3fccc861036ded4b29ed3cce52a54d1d0ebcc525ddc477b099eba54a335b7faee4e1d9fc2e26e869e427ce2f93ba90fb6642963b04de6f653c2ae937465b9a19ece94b99a08408cf63b02eae8ea5a68d356288f4a5791bd6f65e85f64164ff3ae9e1b9c4ebc551f1995ea626d43c6a330f8bed9bbe2426d13b48eb46b784471661eb5b796c92b7bdd17d7b5a58516473709a15dc1e554e8df4c0f21df1f95f832deca95978795b535edd6bbb075e8e6189a6e4721727a9b5b2bdbad6bbbbd831fc113bec42e758329e635326f14f2431d876ba40b2f6f9087))))))
(br 165
(pk 7 27 0x3c637470eba6b4a67c67b475db7af630eeee05d50e96a63cc51f8f2fe1b610eee75a5e35ed897ba71a384d263f533957467b0e3703f5a4ae9379d1bdd6bb5380f671d53b1611de40ceb3799cf31700d18a68e6769e773ad76fb30676138285)
(br 105
(pk 9 28 0x2665ee40ef14e934d94ee908b9dcfecbd4f598c7236a5d14f36de3354944bb25ee1f174c5ee9ee4c5f78d979f69dcfe034d29d69611b874f28a8645a6e1ba998d15e3bdbbc431373b0cc6361bbbc0f6bbdc752578d7b5da67ca5d67e75987e36cb2f02bcf36af9540952f75b0a6988b2c6ef7b9d06e814ee7201e134c5f751018cf6ef2053b90ce49bc870a6f73af304a5225417ba85cded9790d677612a80ca56cd9225a54d03c8955dd545e1a434fc4346e1c1fc987db3ee823f03c2793ba9da429fefdd3799f165ee5f2255f0fb66ff5a516ef5368be9a3f0181e8682783e181bb9f4cfbbdbd354e17c064de9b92ee6cb9754d926bb4cf96f5d3400b0ca74eeef072904f4309ddbf6597aed34c6b7d61fe9b2f2186eef3c9cd2e7b9bc25e4dd645974266a45b48f3760ee0910dc94e61a176bbc6e7c6b3174a775a24e54bc3ba6aec094956945b183bf78fc0e8b84ef3)
(pk 7 29 0x316787db33be6bfc66398a1ad32bafe74791dd370e8e4d50f0fb661ded2961d6373b1ccb852632969a258abb78cfb13753397d8750ded7930cf32cd8a52cfc065314ded63538d16d74d63b0f9a1760dce9603b61c9e66e76079dc721d290e8c46393a3c819029a3b65eef07298b86a3f821d5396d862f8ba53597395437693fb1c5335de032360ca76f)))))))))
(br 114
(br 135
(br 158
(br 151
(pk 7 20 0x7b94ad81569071d60d0b97b7d96e9a9720cee1dca7b90b2920d12a0583727adbc69dfa867332222794f42e52f188addf825e677140baa97eb1d69a7719ecc2a744a0f6bb1ba2c82ce530c8dccecf73db651653d756942e9bafc671aad279f77f29538249ee7b6c98a4af6bad4bd9e87ad8ec74494ce2cceefa0c15ae8f25afb5f89d041d6c7476ca0d)
(br 146
(pk 8 29 0x19779ea244e9bb64a7968a79a44a3bf7218771f60d238ea2d0406a1093e08eb06f27bf1076b61707eb629decb4c7bb25532390cfd1919a1ee2cf31992337ba9068b33a262a09123bbda7b97b4831ba972e3e2734d31acde4f7421faefbefcc253afd35eefea7fd2149285506e7b5d9eb814598dde13cd04eff146685db2727a399d6a2419665745dfb29150f2131ad482cb8c68eeff70769a9c0efbc54cf9f6a5c3b94e9072522e0c47213b19f146b37029a1dc856a8799da7a2dedb49b)
(br 171
(pk 7 23 0x3bd7e069ee7e4312bda777599a45a7e6a62473fed25a724efe253917a9de645b06995d56ab4a1232d75ee2974caeae22e8fc59ad2538ed33af692bfc64053a667f9e5f433c24ef4c75a9d12323b7b40a29d4c7ebf5edded73c97b9af683cf78a192edee0fc92fcd5161c79175d4869a7d61138eb93d7b715fc111ca0c5f7f9e41a82fe5ec539995)
(br 186
(pk 8 27 0xa6fe1b8eca75fbfc19f14e851432a6fddb09de60bad25072f794ffbb0a7825d0768e4441a647067deec1b2bac44841ca81a7fda988443b8073332634581a53d86c188877092299a7fb9917cc58653db0da10ee50977918c6c45eebb32fee6825c24c501fded40e5d085e5fc222e9091cfc1ba098c4e32f568f73a16e9e11ef61c4e3242f19fc6ea5c8606bacf72ab619a629ec447bc06ccc04324b9fd7e124768d6c95750f59f3185da0d85d6fdaef8805473d1d034a67b5d3bd0d1453b6663ab6d6b0b28fcb735ee191fb4f0ced877348ac64def0e3d2278bdd08f4869a428a53dee472ef5)
(pk 8 27 0x10fbc4bfbda796afca71fa257b814c6c91a81e893bd921c507df347b859cfec109d16bfb60711ed9d8b6c62fb08a8d5096c650f17d846a8524f1fb06f75931431f11ab245f7930b247a3b90d26bdd054e5d82ba997025c9e9b877945a0d24b0a2dbf06d5074c87f1b6101a67e941a126acda1dc7eb1941cd5ee2584547ebd3e83c53917abf93477bc03ceff7057ba434d5ecce8b034539da830add80a3b9ef1592827f33ff1ff6a53afc858a8094f22db1028e3f198793b150dfdcd3e4190bbcc488ef31fba688b28cb248eb4b06b6a68545219b)))))
(br 154
(br 165
(pk 7 20 0x11590fc34eb8c25459d735efa2445d63f5d95c4e3b436b0b5cac392bce2dbd85a1e8339de45b161fd53aa8a7eae73f9c86ed3d7b51410fc59c9bf34ecac959f1381efd844b8ba2b2ca2d0512eb85ab20db96ec79eb2609dec29c98d6bf69ece6d0f)
(pk 9 30 0x1be18c369d3eb0c13550fce8970e9b5754e13cbde1dc90e93bac84f7b69b8ec363a7f3dc14761d27471deff3bce222d3dbde0d0eb98995da4adf50acd1cff7904f3e968125713a8377eca883bfea2ea26a481e423f0da30df597beecff14eeabb11d7c264898cdceb3e0cd546d7685391acac368d3b1ff9516a7761b094ed3baaedced3d5d13b5e081d8b262b0eb383826cbae653b32e617f3284902499a0b4ea3fe853fd76540ba90c91d7903505a71acad60172b7c00a8a6903dfbff2040ad94588bc8f3befd8e7dd03569072015a591add58c31eff787e02ffb15fbc97079c9ff51411fdd87f8773a2ce4445682f2318ff24ffb635d244e24af23f7d113beb68465fd997fd48ff0765c5d21458d604b4ea2a49650a21271986d292e3507948b1ffee1e00565eda8bdbfe06af66721393189c76e13bc1b40af6bea0950abdae7158fcebaf5d0e94a1ea0dae31bca1ad3d94aebb1165569ee84277b60ddeb4889bbf))
(br 170
(br 155
(pk 8 27 0x633def61b9ee64093aa6a27a57d0395008f75139cb0950d21545ef7613c191cff3e91d5f0501ea75d1386705e23fdae7f9986a4cc40d1909c920f405c5448663bf080aa9303c6b12f67814cea2ffc21649866a71037ecf19eda750531ac0b080b448e334bc53a8913c0d13815d5c4868abdfb43ee513ababb57e2609fbbfc1e5c495dd5353c632384f61baa62b475999bfd7b58117d9e7f568a5e74f57fd480d744049c294bd9dc433051adedef17b53a923)
(pk 8 24 0xdf530da26e27ef79fd7d610ff5d5aa30014290997050158d121acccd2638a1482e3f40aff85c9412d4ec3f60817435922911301264e3b44a7ef89fb0499735f298c1df75a2db5365f9457e433fb054cbf724ca3ce02f0d017fca24086ec341025ae1b440a1dd889aec90922f9f41aae789352b61bfdceeb60e172a1a6318e012146dea17c6b7ec0b87773aec6cfbc4459cc281a65c36a30565573d9f3ac291236bfc27e25f9119d1a1ba72fcbb2ee14bfea2731e50db24880616ba2aafc0d01bc444eb5d237f17e09ed3936bbfd76eaae98cfc0ddc87f4d12b28177edfd1131aed68373f8c744270abb02f85e8a760d0d6b94afcb4a1a086ca4adc4b4371288baae64246cf45b1))
(br 174
(br 160
(pk 7 22 0x8042cc093d668d50dacdbfeea1a409e5f8b68db7b2d3f59b7fd87f60ed1e128b7fe7bbcb896a99eeb8b5278bf6bd3a5e6b99b25de722253a97ad8ed5f07533ffadb5e2489aa49ec27e71405fe563601401e703916024e0b7dd4e33cffb9c1721)
(pk 9 28 0x3f35c64e7ad2565dae6dfe042b2e8b322b149480c4b4f070cb67d011a713f25cd2a0dd552524a8abe5703dc7fc5c627c95920113ad1d54145a48cdfffb11dd698409d416fcfc7f82b0f3db0577ed1c4753db33ad4e305ceca22a226af8e8ff0c8a6c5942339d6895c0a8a9bb9c6dc4273a1b0d82c1227f6b50348a15db03516a5ea6e73383a25fbbf0156caa06a104fd5417f47669fabacc567ae3b51aa02ffa1efd9f84286443b15d4e439482bf7589d12fd886841bf11165738025af46bad1d1b39133d33b9dfeb5410d2ca43168281d5fa08156bee6be53dff4252fc9a1a5fb2ad16f1c916a9211b61edee03a1dfada5268b9d00bfdb2cbfb05984a07954f5aea5e85db3121cc4c581ae7654222ff5d67d9eb6486bf510706aa1e4e5fbdcbf821359313df996801532e351532c8e4995d05c4c5cd1c64933609f3d0959de392fc3a2dbea613bed12a6e42e77f5d645f75063b035049954a27a0a22b53f79))
(br 134
(pk 7 27 0x198ca9ded736786bde412b8560dcee207d70ae1e5333b99b14f440e8e29e1721752868a5d1232f1a6e1dc5ce82367a6723bf45811c4c763729e7a85d0d7f56a6d050a65d5ae55078a6b9d6883335bf73b8db3f7b20813d33a1520e29191cd4aa36868ed1610eda834027d5ecceef52443ec8bc86a229926d743d9ee6e777ad0a742e8791d8326e2d9115fa1)
(br 146
(br 160
(pk 9 32 0x10f324249ae43e026be507f00424a1475f47eb532ffd93cb278cff643e924291713f080f013b41aab69fb024ad6c9fa72b85b40dbf0f6cafe8354577eeb8ecfe8a1cba495da3b422927a97a925391c770111e98fd2496612e16489c567d5947721dddeeb035d57b3accfa4a7d8ad6a82e72fdfc79f6bf63a5385979ca14bde2a013629d54764665a70a36843c2892b586912e848ed1580075d6d494ad66bd343d768eca7425faff2c86d64f599348792d29c6cfe8a12436b0b24121d4021d5393757525fe5aca2cb2827a92a709235b41714e431d226fcbda9e648edda36618264b09ea09ef13be19d2f16613bbdee5639068e4bff703e2833ca573da52a792407b5c27bd90fc203dc8ed1c1dd84e69880d37fb7c1c5d5edfd02eb52c857bf7f81ab516680bae6d0490da38d6b79448ee1465092ea09e8956a57425a9841a53a0bf84eb40f37eea5529234133494eef6103a9d2f1b4a66c5d0d881bf337f55d927f2d424776d0bf0efec497b422051c767504aed11d6976e13f8ac2bff7d35)
(pk 9 35 0x453d5dae54cfe5551758754e3b7f5049dee13a330253517eae1dcaa0791db43f938cb8d5f56d1994f2397efff7235a1fdeadab229ba8fbbf10dd9fd09e5fc925a2179512eeda6a7f8af5c3a5aa79ffee33ca29f99fd1e9d412d7b91d6d361a84e64aa9f4b5e91c664603fdc381dc079d7386bae339b212a9ee9e5de4b6d37123521fab58b2075ed16cfd720f3e59f73ed78a3edda33531e51a4f14cfc25c4e883210eee39e03cfe422b0354dc6f615be99c769aeb219a30acffcf213f9f476bd299bef06a74459a870d699de6682779b28ec8f315c48c84ad70f3287465d4de46c599ff9e53b64f5ccbd983758e9fde909490b4cd7e65f87271e4f47ac94353ca6a0d51da5fbdc5759f7a52e665d5f01e1daf418b5940f29073fb65dea489281ed71d5373791fde9abe80d1d290746292a43f648db2bcb661ee23d738390a7dff09dfd15de1a9993022b35d0a1eb371971971e57e8b8f2e9c069efb6b3dcebb4896be51b20f51198dc52332bd3f9081fbcdb7fc2ec3cad63cbf5a7fd83be18661ea9c759e15b90af7c0d03df856bf3fc50ae097e72677020cf83b3dcd14abfe15a314f6d24f29e29d1c7e42337b9ae1))
(pk 6 27 0x9299abe27758cb065a3fcb6dbbcfa6a2e9beaa05d3c76c1a8b3c3b4e33385f8ae606929678cd41db8b13fb976f452562d3defde467a6e728a352f21)))))))
(br 90
(br 118
(pk 9 34 0x14e369dce8ecfb205343bc62b04f5b14f76e7434ea21361d148112e3b0eef199d418ac84f5434926318db4d5a752145a1a5af4235f7f8671cc707a621ab72f2698bc8c7eb4400933b540a3b7540bbfaf18a9e8adfe572050d3ed4dab686bb4d5157e6e60c858ea69ba68dc110a3bd4a0d086e09e86b2f5d96a6eff116c52d6d4e0a306ea6225240844ec34b7d97b1d45ce0ec8a375ac470413d5f031fd073d4835c78373bbd4ba170ddfb02b839a1aa910a770ebb03f539dd61442f4e8f4ec9af20390a2a976f8d983821bebdb1550bcdc85ccc535f0ed31168518c7af88fad101f3006fb2044b8edcc3d94f4dc450a9a3a85facea0d26909ceea05779e4660e1ed6aaba740b8be7d937032680c694922187b574c685d4f034aec280f4652f447bd62be5e0d225d09506878ed319b4a90a7708850281a3323092a6eb2965e6aafb9)
(br 124
(pk 9 26 0x14ebb1b4fa1d9a1f66bd571594187f5d9ea629e29ce0ed1f9aeb5339c277b1d9e52e701dd668d61dcf2a6fab55598aeafbad0482cba9adc0c868a759d381d34c2f5ce3f5f406efff0368fb0c3c2be5726bb17cfd15f5d8e39e77a5257c0cd461071f8f9f5a732309a94bbd979278eb4e328c71e76c9ac23605c8ce545a75baec279c56e5b834539d1923adc2e42e2dd34d3ac545a9c3f6707d6c39d5e5ce4075c13cc3fe752602f0d07c01105e877067d2db9d16f20e3de285c7a7d073ef08f688f668ce831046e835dd4dc7db2e3facba9cb75663aa376002658c711f5b9cada991b5c741f7dae9346c869b95d978d40d01ae76e29dfc8e321360d0f17c6a52321dd5dea60d5d0fe17024e96e064db65bade79d56e3acf071ad5d01adb918c5725e98fd460da808cad8658c8f5d683d1fad132915b5d5f5d827b2f4123077590d35c48e3a12f85f50d424a8ae5efa918cb956bada691)
(br 115
(pk 9 31 0x363f83d81d2955168941cfdf3e9bbc6eb3c8ac76185fc1dfd1b218ed4be5dab2f1d3d1d15948a9976fb2f3f676fe94d5cd909fc1dc0c5b9642a67f4dc793a2b0b8feb62b31948ba04f5b031d012933f34cf31fb4431dbead01cfb01ad214287bb703da3d7c42eb5cf68c5a3653de33ca686cb55c8f0603e0d6e05cce5246427f868868698c8e884b360791d0bad2529b4a557f476a6d57d6e464d20f68442f5e314db538b57f51bb0a94a69d18c948e854de13e91d141dd68748d84a72952aed0d23ab8b58ca2852b8eb7c074dc94a9a7d4280c8c8e1ecae86ff81c1dd7b7f544a7d77b54a1bbfc79fd81c09e869714bb39671fb7d83ba38183d80e6ad96cec01cb7798cc41c764d7a21db43568768c5bbe37d0ca744aeb1d87d765de1b730653b7cef5)
(br 83
(pk 6 27 0x69567a58995d768cce9a1ec8e791fbf601aed48a50d8345b8bbc155f6068172ba8172791baa3ec7b7f7a95dc1b38da745bd2ee172d7988ebb729ba8b2f)
(br 106
(pk 9 24 0x1cdea67c368a573c4c19d4ee1d2143c36930da91ccec2e01a3fce1d0e73b6214652d30fe0e47d50b82bebe0cf7980f372bf110b884de81ae4e64cfbc9d19739322b91ffc35a6fa5a4fd3eb8a9bfc1d6daf9e506b6a53d39bfa35a2d92cf753ca13ec471d73813d4f7550d4dccb8bb78cd723245c701ce5374d1da9ddd55dd29dfd3a6c3b4d8c63027a180d1636566ef6b87dcc1c660732aead809ff53b700041c06e2a6a79e898acc19fbe9cdfc6d3486471d2a3c9340d0fcebfd83283261c034ed743f1dc219b710dcf2a6c1bbd06dcea791aa90876f0b86f9cb7149fdb2de396c0c034601a866773a253073729c8e8b1b65e82ff2c073d151bf124a0c0ccbd1dba83712048cf50f4eee742e3b411345a58aa110d8c85c060e8e218391adbaade6e22d06fe5254a0e8b29574068791ad88657987d2aa51a990c86d1c844cb796461a818755da53abf90bf384b1)
(br 145
(pk 7 24 0xe20d75de94198c98e668c7a718ca87a51a6e48f4a5bbfaa5077e8373215dfaf76957b6fb9f0a99fd7a322ac72958d0a3f216dcaec12b33a11ceb9c3d81d4aa7cb31ed83f49f362a75a9e537)
(br 73
(pk 6 25 0x1ab4ee46ebb4d72e2924fe53c649a486bb572ddbaba2ba331229887b32e408c8cffa434ed4e42cb1ca38279e406b503537)
(br 87
(pk 2 1 0x7539)
(br 111
(pk 9 33 0xa6e47d81aa6f415828c5760cb10c1a2d32ccefb04bcb7d2cbf80d2a7e86ea5e9a85be61530e00d2aff8e29855f6a6d7ec374d29823b92d5d1feec1d6eff532bb8f6a88b5d39534d1fdebfd0adfc18ec7f1fcaf3259fd4cfc53d739b6453fb99c8a8cbfabb01919f14e7a7334fa1dd7750926159db39f9a7d5dd5363185354e82ae1e89a584f727b076a2da9dcc5564f67a67cfac22633d9349c8771a8ec13d1c53b9965fe0128aad48edf0181a73ce32ee344fe8ae7d318fa31abf548153a889aa701bfd4a05d0aa22a634704f3c96b5d1ec728205c86550cf7fd29d74aee793490a8c3fc7739d14e1fde90bda2657485a6547f8a2b290389a1a46652e1229c56acca6f24290db0a71ed1c433ed6abb154343fa9d5d15218491c75bf831f63b8b554fce38d75ce4d2df23b062b210ee633c94d060377a1ee975ba25751281b1)
(pk 8 31 0x15d737f5e8ec1c3babb41233e86881284d88c2e576823b67a3297d395d1cbad506e67b7ec6339b60f686e0c26ae0dcca5b9c42e384b82851a9838879904fc0eae21a5dd9be0e3fb76e099f5c4f4375daba65ffab54769734869769a630f8cbfc8caae7c614abaddfd49c6048775148e720ecf21b89fd9a71ae89b148ec195987c54fa96204a637f4a51ed4c7e9dd2b9160bbdcec72ba8c6e57dfd3d6395d15349d53827ad40d))))))))))
(br 171
(br 115
(pk 9 29 0x12c3fe145ea3fbc9fd2bda87e6447c32c473f9398765c096b6e065929d16077036100e831e4ed692c94f4c960f8cfbb4ecbc4b43c2ff0e308be074a5ec76b76cb4ea50dcb2ff15615fa2e92b680e03eab6a96689a373a07ef650e9644e32e7c198fab8d50d2c08766c3c9ab4652b4a5ba27bc8a323b8a71b5cac5823872a8054a7f6cd307d35e44729d76cbdeec2766c791750f5ba6ba98698772cbfdb2bf150a8fc793addcb4d2a96b6e063acaef7d0b7a8be2cd76a8bad5f01ad5cfa94645687965fecab6afd6ed7b63396e06018ec5778ebcfa2cd1340de421af68a540794a5a6e4512a8c1dc1b805ca7f544b07438bd6fcf275ecb0623c2e8b32e60c8e96d9402a5b516a06c1ff42b81aa8c314850a80533e92954f285d16ebb63c9fb29ea657eb940b58021561a5869b2869d88e6c47402a6d1de5e22afd0c01cb3b65e5577995e4b223d2454bf8b0ed9c035f87154ed077a636757f2d8da1702ea6d9b55a46103d41c0ba15a757c8e3b5978ed0ba987dd686d110c6cf2cbceb1)
(br 105
(pk 9 34 0x5436812caf6a6c1a2f0807e1e7c25f6a927a68edfd434987c0d29e3f0db4f07d07f51b0d9d7b4ea0a4c0f83e684bc7667c3353d4e7b8ead097b072500f218cc9f583357ef3bc4bdd516a5e2a2de29294f1dcb3dd7b427561214955f4295dd6fe98336d94cf94f45bda3b62364de5e1ca6492a5dae3b5d6e7c8493dfe8b7ba03dd5fb1fbfa1df4e4bef1eeb5d5b259573f6c1824d3c2e5ef9c993493d12a2eb73a9ad4b2b6bf9147c267f621336f21329e321f06c66646b028adfe1bd3d85eebbd2c2a7ee7b4d3a553dd2d8509ef0b8779c36a70ec770bf3a1d850baf60dbaa7456f743bc54cf902fea08ec272dce5fcee868dc57d93e865fc9cea83b9345b2f69e03509550b838197e1d2ae215c2d383503034997b01a2d445f790ab089e68542a640da66c9b722b83e64b4e8b15ad28695628abc708d42e8717c7da62bf78ec7d7915ce42642e4f2a9e43e1ab91da77d93bc6e4efee868be3f3ea09395f3c84f354d4a2fad0374145c2a48099a4d7d1d94bfb3fb5d0d2a3903297b1e6389ccd259fdb)
(br 95
(br 141
(pk 5 17 0x66e58373755164242e0a39362b1fad433a710abafd76ef23)
(br 139
(pk 7 25 0xbeb694e1f0ae17b9166a0f8da792b854b2c2e04593343dfe4c2b4c278a1abea9784e64836953365e7fab9f485a5e35034c316154264422a8c06a013abd4aa9aecf34a3b436a2d6d2b96515a7506c28784e65fe7d2b0af15fe15a6068be67735da831a9f85293af6804b44b995f4c23656547688b3b499e41f45c53247f0f14ebf4565ff507343fef)
(pk 9 33 0x10485de0ea5d97a1773bab084d190bbddce8a6645958c54ba2c662b65430ac7ce2cb3419c502a9c2b4946b0ee334d02a2950f2ff3e81aef1990d97a083d761dd2521079b59653bfef6eb594b8294fab9caa2a7e277428890dde55cc4864d7645a510e10244e719a3ca6a4abdcb18950f809213314c390f54a68c0b84d0a430f99a4a77519a6b0a2c55154f574577e2093b7079718920e4930fbdd65ee722628324ccc21332a2fccf084289433070ac4432b04e1d4cfc5384eb6dc0eb6a83410fa959669b09ddecab683f9282cbdce85c5464f384e840ad72ea9a979ce449b7932a995c0902af6cbdfed722490d0f778d95b088496b2148375baadad72ad90f815de1b4ccbdbdd19a1773be85753bbcfc12e4d4f15690f8ba897fa9453b0814aa41a1714eaa1bf73e84e66bda015db2f01e928cc5d44a97a835edfe7d0fc1097ef1f84f9dd6151f70f535c55084e1bc3c66887a9c554aa689738fc4e3365e4219a9a1ebd9175c0b8b2860bfc3fb53e935d414b5790ffbf4e2d52b10d482851f3)))
(pk 9 37 0x10c138d7fd917cfa140f73e1659a2aaf98698cc2b20ddfcc7520a30ef2d164296b43c66fe1f03c8312b1d4bb2996d5b255336c5778d96ff4e50b88a7f41ea8664fedb08936557baef5126b6e73f87ce314c942afb648cfa85ce4069a968b790fea0adf336ea033b04d4aea2a65d4da09efd93daecbbe24d0542abeca1b0f8a87745d4095d2d4c0629ccc227a83d352cae2760c0653cf3154bff520c02fa9d0fbc5d3ca98cef629d02366302739065ed3d94f70232f31754c64ae1be7c3e75d3d76814f28b8a27f70d518712d4e031db1c6673d600dcde6a753151abfd0bad453a15de1028c9c827ff520c0679652ba5e5e6c809fee4cfe82b6c765eeb33834539c88720efc9061cd087c2b627b7135cf09cd5c6ba98cffafa85dcec73f81f2f39f580c0d00c76e6855d8964c0bfd7edd632c1a1769d441c6d4d97bcad84b01ff5fd0f5a403422b0fbdd2043d955ce4de64ba63fa8e12587137f6bd95dd521417ba1ecaae760cfe7d539fd01dbea6153721768fb9deea7779550bbfc55040629cc9e482ef1b65f20cef06ad56edc4bfe939f81fc06b75d6b94f23fe96a2c8930576cbd0ba8b641d7eb775b1))))
(br 180
(br 63
(br 222
(br 158
(pk 6 24 0xc4feea8d954bcbd8eef745d0341dc999c7f1f738eb248e01db81f037944864d8b579638dc50d89871f54c8a3b9f99b406019758e753f4dcf246e77fdb)
(br 134
(pk 6 24 0x89bf21902eb034036d6a4716e0cce1dc544dce23f788794cb0a19889d08ad99d7ea70fe932ba19b32f1034c2b04ce3ec0d544707e675bf744e6fe4294e222abf2d513fa3)
(pk 9 31 0x19cc7528381cdb65049d250eeea01f36539db00d951806560aecfca65d6d174b206eb9ca978ccce03a66c91d1056254bc8d0f67877531d15bbd958efa0eee622a6ead969e2b025ce7d01a38e48e3abd8becf514100f991ada9bc84603277f113de67517364b7dce7d23b3c2a1d6d08db3c8affc1f0a873cc508c0d2573bbc443b9e56c5a6cfe2bc55b8ad4dfe64b7732921d159eff5b53c22a95d8ee635b3c3b8da028a2fa9b063aef3cadbfcfc6b838d66f23bdcef285d7e672aba8daed3a416f91cfa07efa67f63872d7793f94fcc52f0e8ccc095477038e5e6291d3758ec0d77a1732edf6c995bf7e53a290aef0e0736472d63857539691c6d92bf728488f009950c09055895ef5c56eb29c66e70eeef02ed94563834a339271eee4ca66c7238ed93d4fe6432e323f5fff8cca70eec723071bb708c27ff2381a227872c9f43b8ba538a659ebba25d4199dcf099464aec2613f1c97f85ef4d6e4b5ff43f552dc3b987d9946757f031aebf5b8774049ca93)))
(br 192
(pk 8 25 0xdce67071d5b9e5d6df5b4aa7e01e123229b07dfcb7e6299e4fe4655070300e95ce8b2c8eb994e36c43f40d6dce8431a52def2994fac8caca5723c80cfa392b7581fbd6c96b7ce4e08bea945d1381a53a089760dfd6790deeb6c739731d77e53084f6e0e53967f63b99ee8c3b8e94e078a3e955c0b991d24a7946c99ce596f95c56b6877294e55533f5d5cc8d841c0622ef5bff)
(br 202
(pk 8 26 0xa7cc72a6f6b4f52f0e73467d1c8196f1d14f284854d9fc647e1500df47d150e3cc040e349df495b877039f7fc0e8c1dc3cdbb5c8c3ba1ecb992fe94e73f097368a4cd9471cce681175ffae654605c648eb71d566732da0221d2f34a881731ce40d0f0aff997bc0fd6849fd148e32fd34f0329c448c6d5d0ee8ad7492e715a978cd7b575fa89fc547e3e52a28f3ff9e29c0a7f5f9f51aa96b59f52b2a925967bfcdf25c45095bc2116badddee72dd4e1546a20c9d20db3ca1879035756c743bb9d041dd691e6d3bdf447e6193673237f3bcfa477e11a9464067f84afd6a8a9308983bf03a8d32d8ee791b1da6e6fc13fbcc5f993a29cb445ce035fa39057f6f095887bbc91b98391c7427b235959be888d9fd159ea5574b56c5601)
(br 252
(br 158
(pk 7 19 0x3fba80d7b9908845fc8d53f7387ef2214703119d11951e62846f75a050e111891875399e8b53108191b5c4bb65ff6c6d0d0f3f4661dd9e677f81ce81a17699d6089c2ebc91bdc4be53aad8c86518e8de38f26b8cc2edecf23ce79184bbea11f61e3a43e993)
(pk 9 27 0x4ca80e4fbcd7573f43e15460f91afd059c7dea13e76394bc4c27e76c82718f9ae53542693d5c16937d8786935cf2e13d754c0c3b8d6292fa0f9c89eed2c8b31acfd75984c361c6b1987721d753321309cc80c54598d6367e95806190ce4d27fc09aa55fa795fbdd231587735ef6df1fa5545048c9dd4442a81734bac34a016fb659c7e94e7f575b3cd162cc191f037fa9d2877ded8e22cdabb4b2474933a2d441ddce2e8172a3f531e5f5beb575cf35c32762ad8ef1b0eee7159681716b913a0afd448ca9df9e7d2fc8dcfbfa3615ebbc84edf07233f5ccce05d08bf4df7c0cdf7f83db306bf23018a9f78e07638eb7c061dc55a69b94d1ad8f2e7e8d991d46ca95cb48e500cb62bad81c94fe793aa09e48a7f10a04f244b743c0f5c2af55ab9d197f37732fcd9cce9cd7e3a8e5b071d9dcdf678ba36aeb2b99f44654ff4c46402ca43c0dcfd56cafd67ecacc1735c0649e34806073a2b73233fafc349d6cbbda3e231181afd6cb28aa6a5739914c1c6e12968b6ddd660efc07caa6ef21adc3aa75f864dc24fe6507e6238049b1))
(pk 9 25 0x61c306dd7e061dc02e17f408346753b197792dd68bf032a73f5449fde56600d97778a9e412f855cb3ae09a3549cacdd47665cb4b2c777909455f5d5a48bb79dde5f32440e1b54277e98504cee67e9c90bbc44d8393d54fe9dd7e542abf7246132b6bb09382ebf7aa13819495721120d831341275fadc5f6ba49517523167de15bcd285465d45f0181e99fb1427aead82054e29c67d4b43b9fa5ede4a506a15fa088bad156c3b8e63ff843c38977b43ba97935b11467f2dd147f462e9af6c3b8e793ed3308863554a11b77396e2282f221c90cf6a6228eb67533088c92e46abf4cec7031195961b39ed92d19f54a73bcace5d49076f9c96473deff61cf06bbe874207262b1553451f653bf5b818aef5850668ce8eab4336c8d97a1742c02425e484f5a890ba38fb9b81ba9d7e15804d89ba37f1ae7d61034560ca71d2330a599267ed517fd5be035ab065396a8d022fc0ca94fbc7960d5f45231d5129cb438d910a5fea9c779b1)))))
(br 45
(br 143
(pk 7 31 0xe7ed283f2bbca95d0bb2f0ad698a1f2958bdd0eee72332f42c21d2142bac3ba1770209e80481739186ef45db7caee744a1bbac56b8d85fbd7b660cd7539b3df64ef14f6c141dcaf202c83075d7956d979980254ee73c87d7685d9798d7c376cd115c37738cc8dde79b701984ae7e52badfca53147)
(pk 9 34 0x79216fefdff3e3b16666906e66536f022b4b5a2d0479a60ddbf1569208ee55738e7796710b7d2dce06538f23ee0a326232a1f0ce3fb98862590668e9932381a67410566242462e8774b5b24d0b9cfeedf37d0d6a7e94e58e72b3854b2322496a0e57906e37d892557baf2e0505d6b4b9d3bad4a75ed84fc79778f81e49a983c3fef14978e11977ee1c8e962b0ee82e71fb1ca9d1de1dc8d4c987cc48406c7517a0f80dfd07d9942e1dd73a7775fb9e4c520d97afc375d94e8dde7a42fe7bdb0ec62b56532f75cb5bfa555b462f202ecbf0ad8189c03475129d763cfb8961ba28ad6d2aada9819f9beb56113a5b28869b4a5e7d44a77b8f51aec381c8caa2712f028777b9fca87e747fff2222b091169ee45de7d8ed7eb4a9765e73e84f28b0e1dca716db28e563b9d04c4d8b5be3c8cbfaa6eff7150fad9be0623c2218710d8807978c6fc1b9137c1c54d87bdd84efc143e227ba9c539b7783713955b3fb7))
(br 27
(br 222
(br 134
(pk 8 20 0xae874b0afd614fa792d8750c4dce7933a0e514e8d248562d0e461bb53e8ba2a15e499c881da7df8eaa742e8043773a08dbd08bac5bf10ed53b97f9796c6edf531e48e4916db88b7eebd6b1f6b7766fc12bbfd20c28197e10205efc571ec061dde3a2b099b42e1dcea1dc75e505ce8e1b428cce051c8257ae80f987df5115d96b9d7e3653b9bf86f88a1dfa173ed769bb981d1d1)
(br 158
(pk 7 19 0xe0f7baa5ca32ea07277b1d84707d30dc3ceace1b1dc01e4de7dca5b62a3cff84c0c035bf38f454656e3644901b9d24e38065a7eb2bfd4a44334616d3299f8a68ccb2f5dafd6914c0c883ea716a5af28ee71b7f)
(br 146
(br 105
(pk 7 18 0x3cef81ae5d4066bf300d72bf42eb5457ddd615c1e3ae61c07b9cfe1dd9e017a83ba05cbddb3845749eb6b06c97fbc8edd50ade8afae7f09f981f08d94e15dab4a739ee76d20382404bcadaa542e5ae657157787739bf8ae060752b985657ea2ae504d93cfbd3)
(pk 9 33 0x13dd57599d3742e0419e8fc3ecf772f205db20481ac77547667271ce5e5fdbad576a252fea05c3b87b73a0bca176cb1c0667395d8a9ea8812b54ea13c1405e66fbaa9cf775fe83b81ee744aeb3383955fd1c8294e2be0c7bcdb2b717fd4ff0840206fb2fc54128c05027df8af0943fc7013efd27967f13c9dc7b014125dc2e48304187ffd0fc9cf74fb00f7c4ec7d73ad15aacb8ae19f71cdf866980654f7c90c99838a0ecf9f8551ad1d4e56e7a67573aad15d4ea2612d29cf4fc03467b8a7c3fd5aae7fb3242d2702877792aad529cdf43195db9dded722db4f7a509f1cb273db9124a5fa87efa2b84ee61427e63919c239330adee8c7a54fe94e1fd2e53ef2248a91b9873a5dafc0d65e53a08e628106ef52b9bf832091fa147b44fef70fedc0eb749e3fad77ada19bbd4d6e809536070e83b8fb5503dce25e432867fb96389bef81864d81d0ae6f752a4953ef075f6df73411b2d5cbd0e673377ab49aeaaeb0efb8c9be363a03025e4925d453a18cffa561d0e99a30861e8e5))
(pk 8 29 0x748c7a21d11e8f839fa65d97f332910b3475b915c9fc7e6b99df42394b049d7e13ad7b8834b6e1cad2a91c38e4884e8d76545b65c567fd1b698ee6ef6564918cc86a515a8bdce7156c8fd41cbe9fad765c1c7e2b535b23b98183e72eb5aba9f46d6d03f7a99180dfeb63f79036c72aca4e2b11dea15440e7ebb4139f8a139109d194dfc3f42aedee461f7d039fcfaff1fa9bc846dbae78eae54ae75a473ccaa39c7034446c81fb8076eff089e838775f8beff053a8ebdd048e22069f54bdfe3f79531ca339f78dfe76c7907cf57006e6ae15a9c1d4bd92335c6a2cda7f1f6225981f3cd73f1b7fa98af6f0b94dc7434bacd490eeb494e227d13b2584aab73cad8061c0ebb5013cb9b59ae366d1ca245d2cc198736166fe2b537f99))))
(br 192
(pk 8 28 0x7fce67d339de4fc9647a9656903bcb6707e944edf39cebbcaa33a125846d9ebbedce7360f99c38afcc53b9077534569e53e108b9a31fcf3fe3d3081958067db68c2f5c099cf23a59458b4074d6e1d462bd244ee074a024d83125ee10e730ee797b91a0284a93fe01838e8ddaa0ef159e1d0dc76fea983a2d1446ae8280bdccf04f791ee3939fee7612fe28dadc47032dfdd3f91cb29b081e471b5243ba2db498bf730ef51760f216fd4d97b92622a59d21f71984dbe063993466fd15b7788e534f3f9d7bc8d84a519da79343c3ef42ad29e60273e71d615ce6143961108afe98f5190a241a6a877f4fe8b5bb981b1)
(br 202
(pk 9 32 0x732a0e7d12e1a4f28ac708819fc7e4719727d4129d4549778d90edfea77ff4dff71f8068e53153a1dc3e9d1f438fffcfe39c726e6c7901f315d0f0ef6e52f5fb4f175167f5a4aa84a0adc3bb1cc8fe190373074601c52134a4c49e0779cf1cf28fb033987513c91c64fecf1b7e86ed874fb29cae054920e8486901a14442a6c925c9fc7e05c8e32cf56607eb9404aa22069255d73a978adde3f798fd5c7c198fddfabb9ad4759498d9648ea2c911524fe0d2bba7e0ccca9d9e84adbff083e792a81fbdcc2a81a32999066bf42f5413f9180d3bb9d28af97c3234a2bbdcc6cac84e173806655f8771f698d88de45d3fc256ee64c032a5f88db08eea44a28c47e660dce6e11327511512951dcdce0f329188a17733a1f40efc3a236f095883a1d07bf6c82784b9973233f8a932d110b5959a2a9401ab8afcc7444b45609e7f1f8a8fb3d446d6e01)
(br 242
(br 134
(pk 8 25 0x2ffabeca72ff7c3ba98ad8314ffd01d1ce8b57aa133a492d585215fd46079dd44b65b039b9d4a7eb0fb0f6795d8cf68bd4197dd74a7215fbf9ae6c472d40c0f6f20303dbea5f8ea325991098351ea363b8446bf1754475aedf35d092f7857e3bea671e56d4477eb3faa7221adaea499d9ec93e8a92f0f39d4fea24301a6eb742e797583bc243a40dfb9d0081cd9308d4e574eb9c6c06fda41f3)
(br 158
(pk 7 25 0x22fb8bf261ceaa70d86de4ebac762a75030432684270a1b3203b700f1c26428c3fa651aed97afd15373c8f28e23538f2cee71b217f03a991db0640c54763ab7075b2b919ef6a4406bda175bdd03cf592359d76e2f6f3cec2cf0ee330ee08a83bc51b01438aea70990f7a03a63cadc9c2ced8bfeab7c73f)
(pk 9 28 0x7ff30716b9270fdfc447f1ff51fd18cc8e49ebb7b81c8c0ca49b038ad769ea3018af6e02f51daec0d2060794ebb438f4de12dd645765c8787710084fbb549174083755775f50903f3e67217be16ba92b7402bb411c81987a8af247a425f5694d0f1cf3877072a919fdb2f7e6109577ed69cf95d27aec3499300ad517f67f5c6c4bbc836b7bda97b1c74aa2eb999c86020de130871cbc80e28bb5cfa5ade80cbb51aa2e8da1e96b73f67c4ba02175e47b120e15e496e27852527dedfe25d4c66363cb967bc2759f4b5aed425732cb5c4bb13d4d00ba8385ad017b8f2e032a09cc89f35413ccba02bb33b915fa8067e01820c32e65278cdd515ff6138cd7eb716b09ed5638f484ce6c727f5aa25b2f724f23e62aef3c969664c5939dc91e78102af0941c76bb1b64e13f8e63f5cce81ad72ac29bafdb28a23d31920db9ee442b4664bc98509cdef449d5da55b)))
(br 134
(pk 8 27 0x2af553b3c38674f23bdd60d1427de6b9ac25f5d4100ca5e8ecfa685c3b9aea76dce3ec3e2653daa42bc80efb6f9be26473380fa81ffa02e473a925687596770e85466a73d4025abf463aefe89ce9b8a747361b494f21bb6464205d20c6629eba4701f30fb3d2999ea9dd3742ebf134599c85ce3629f9bf88e12f5efa859818e8f51806fa67d122eed0ee49a7a10d66037f289fd4c06ce205495b402ef215b99c748ccfeb190f8a9591)
(br 158
(pk 7 23 0x19d9d0b811e6945d3af9c66ff1508e96b42061d1fe9ea61dd8e01db31c7c0e079f56e1dcc8f41e1e533e8a91dce4267097b302f20e326b29bf467a1909970ec02072a3b4109bcb9d8e5bbd3600ed45bd41d6d1657531394e12fa5657f8c91059931d46097f3ea5018aebca7742ffd0f87fce26b490905188e2c42a711e388c3b9e951b7f)
(br 140
(pk 5 11 0xb7397b87711730f9695c3e49e5b9565dcca73c893d5c5a85f55d5b)
(pk 9 29 0x3edfc56fd64ba88a2dbe2cd4dfe0ea0a991938fb412d502f385111b7a3e870a52a26abf5cec975236c8973ea1e1a459a4f19de42ccce846715baf7d834837edfd3ed00ad576ea85c0a53c293b820cb4fe3eab931774a998a4f78976c8ba3b339f5cd16c91b6f8f3fe43ee738a131c827924ec71587737e2e923b3f4b2337f9fd154ccb992fc8b4679a239a6fc262de4f0559749e7eaba322ddcb9c7c1fd97f865fdf45722e6060a85af2367e9cfde467bb9511ea8e39fcf71fa49649dd54c2a2d26fab545cf5b0f72c9d5319f30ce756a06b92b9686e2ad8812ab4bacae73cda7a1e55739ebbd6f7c7f457dd7f8e33b1df615463252854cc386b15ff8f40f0afa074210c3e780c7be7989f095ae1a454e466325e54bd2d6b48ccce2a8a4b964cf87a9832bfc97345778aad2cf49e757f8abbd0f1eb92cf8ad33df3cac2adf070300ce5cc2b797f4eaeb9ee90e9e3c80c07b929d4c565ecc92e12f043b095f47b909d464c53bddd48cfba22b80cf2b642b55ee39a6a247297e72eb7f589ea6ff075cef71d954fb490f854377f476f70f3fcbefad0ec13f9079a99384e15a57e84c0c440f81f55b47))))))))
(br 54
(br 222
(pk 9 29 0xf645b2369b89b9c9fa06b088a2872fed902d953339986c8ae4bf62572b1889ca39467ccfa1b10f98cc647c33a8988739bd2a9606c556ebbfce584720e3249cc8e43efa876ce13a9e45772b4272a75ef26038af52229dd799847b3a8f84e5ada3875e5d6eac28e551b29c65691db2b5d4a677319add2cc4556f9c0e2a96a2e653adc46ecbf39f1f3e5c73950f3f4392784bf47510983f7e1c5f1470d309952fc1f5c2a239351196bf3ad8f57e6bdb151e79dfd5ab11f5ae795102b0a94c3fb2bad57609e276c97e3e44b6232c73cc0c3abfa06e56cb79636a6e6a38e130994c0c5f7fb3dc83e1c2cc883b87df4032a5be384e6cb50fcb0af7b98b4062b029556eb57577b5d0f1ac93c45feaebcad9f80ebf4b1965eb77fb981b28ed248a2c4898ea7034751844ea26bb628a0dcfc224ed9367facbc0de9a9c8a8ea503da3068fb00c8cdc068c51bc9d479bf29c8c65fe261ee58a7e6e71b7f)
(br 192
(pk 8 24 0xbf1f5ae703528d89cfd5251606b3c745a5731459f58ee68636b33f1e87f0ad9760183baefd8323638f5fdb2cbce7270e8346e581cf4fea6677391ada9c8b0ffab1d6e89d41d15de1dd6cfe4b3f731b473addeb67261032b0072c85cd4728fffe3923eba7b97b4aae04ae52f34b3ec29ce5ec6ab9c8c7e7539732303199fd36394384b4212743dd73c6c93bc81cc2bb5eb10775332e3f213025739891897298ba32ee40c472c63cc3af2fa00dcde8da99e48d47293)
(pk 9 27 0xbf1655c0c754917efd5250dcc6c3b9a7a3bfc6b1588f9ee70279306cc90f3928ecf778e4ac987d24d242ba5294ccfea63bc9f30db99de1c8e79531949e098ea2dd606afe922b8e7fb1d4cf2fa1cbf54dccfe0611464e23115fd15b04df615ba87772f50c0f4920a873329d8363b5c3bcc3a654c7dbc9ce8ad9184e32c729d44ffb67d23fe806727ac19e4fd235b14fcd0886440ea215bd19535b3c90b9d8e6c8aef515bcfca0f95c7a7901938ae93d5d5b3f0ec32475dba9e5ff7b32e2ab6c753018cc0828d67d13adbacc4d6ac73f05dbf6c89ca719655b2229f54533a6ecbc0d45ad5fd5a44eff29dce262ac71b7f1fdfd472c33529aec93e8724f1e464ac074315bda845a4c5a47510f9b3a9e6ba2d90a5e4b3c562cc7454faa679ca4567738bf4275955ea59469856f25fdb97e435d7f5ce64db0390a3818e77d654b211515ad54929d9e358ea335c06a5157789b2f29d37192145b9c6c328dfc7f54e4711dff9b1)))
(br 134
(pk 7 22 0x44eb7e3aa23ee08d901ca53a35481033c9ce8eb760d04a75b7f46c74037f51ad0ae069a4ca40207761689c6ca09e4d2fdddd07d6a88040d6827b293494e3ace1fe021191804a756605984f031a433ef8cd3d5011b45965cec2b542394a709c741846fb3ad065aafb9c47e6df119d42e07362a1923bc834cdc1dedd0093)
(br 158
(pk 7 19 0x6173bf8dadc376c06325b0f80693cfc7f5fd08fb1d1fc02338710900a4f3fbdd0ee8096f8406324c7f0d66466b8dfb020dcf6d93f2e924f2b6420e8ffafe0679199e839b28eeb2b8fac27ba9c8c99d7aa1f49db88e26b47f73df8a73a5bb9c8f1c3eefed8a71930875b379b43f8fe65194e7a756fd3773a29e4464cc7029d0a9b3fdd4068e190eb6130fb13c1cfc6d)
(pk 9 31 0xba39c5327fbcdc17d5c57a93bff81fbf670358ee43fe6153a09c0cfaf2153fb9a8bdaf724f5b58e3b87e6c3957158a420f8f79a022b95bdaf71ce39542b6e42a0d6da48428ab2642a0acaf324f3f5eeb4954856d19ef154ff1dc574cf7168fbeecb8b6a0206d95bb06bd8691e5d76eb31d524faaef68d870272a96b0319855fd6a53a08ed454dcc758e328c09dcbd3391bdc854cff70285515b485017b576ea3f0f9e006e7ab9949ff1b3fcace6e73db44e734794df29c64792d2283c3ba9277870e80edc6c8ca706d3224f42aec95aa3c80831d1b4cfb75363bbc8055dcc8d4180c9c0e808e9502a4df07493b599d7f4fe5c27b1cae4e15bebaaec23820e012923d9cfb02515d977a0ac6d79739124869dd571b57d6e539b2643d872e851f9fd44f447c921024daa469c4932e2b89e7328871e7dc663d4203cc8a9d485040c0e6c4e479499fd0cd0282b7237b87ded4057607def507c8eff513a99031c80d4dcc76831cdf80644473f88a8b3dee82a0cd83e49e7e073923ca66d6605012333b3c7e84575ddb6e15b)))))))
(br 189
(br 63
(br 145
(pk 8 32 0xd74833a4d719f6df65ea0cce25e9ef727103251d8766e32f4322850e5b9aeb500d304e1d178877053cbb7653f9022dd3d97a12dd5449c61b98888b2b438b47c26c62a44f7a832a8978ec843ba38c68a1dc6b12f5b5be592ab2897159abf09c0f84aeef2a8771ac5f1fb0f59f2119d8d9eca1f4d506e46c87a216eb4c8ed4190b8959c4c96339b633864c2fd338ce56191dc84d3fbd1619d90f9173595c902158a5522db4b1d86ff3e376165e8551239cfa13910c8508352e624b813a14e6512a2596be9e17d9c9b9ee748e5b4265ecf922d550f4a13837471ffdd6cd9869973df7d6e0de899dc597983ae52f9c2a39f0eee44da72ba4ad71f995b4b65c7)
(br 124
(pk 8 27 0x638d7034631b932b6df004634d24b7f25a388b9acf92c1f033f0c870cb3ca72c848dfecdb849663afede48324daec72ab3c4b964ceb7110fa9b9acfb247efa5b2f8747d0c870196584014b2a13a021f0389b38fb8e576519d8c03e7308775fb9d4e59fc3bcc567363db30a305cc9399501ad9646b3fcd1cc5ea1f04f1d81acbd00a1715b5dce8203f57d80cff469a29dfc437e2aa99c91e3b99af6cc97b918e910eaff7cbf23a30a536117d15c48c4c9b6e83)
(pk 8 30 0x1896e5a36ba2cfa6796477119529d88fad9781a1d0ba6e213aff0c90e392c4bf7884967e25c3e4cfb1ea88f6497ee039f9388efc54df225b0aaba3f610e572d90b1d8d6ee246e41da1269a031c52529df61c81a316c87d454e50f671a240d13bad97871c83a385a076e073f4dcae8a8fce85d75234232b65455f7b87ef1d5723f5b8ebbc8122aa15397f039d5cb9c5542c22381a2c7e206172303db0abfb7f998c8ea0d9e5757ceb2daf6c3e2a5b9a155ab4aaea17188ee6baa86764bf27413fbc5fe0726670ff99cfdcae8fce8671ce6fe06d3f4a97e3eff702702c6b3e5506602aeb1d12b3971dacf2c8be35d310126030e0fd06e62bb385668c76dcc5)))
(br 45
(pk 8 29 0x338b75bbe47451588ada88444e940e7e371312f42ebdb2f175697f516068fc56672ddba103a940ecfc08210e36471bb10388e3715877315be211ff73a081fac35ad99d2dfeeb2ae381b84254987738a73f12f22e4a1dcbb5542e8a2274115b2dcda0b1cabcfa899e987f4b77da15fb1afdd5d3207ef52ad87c3ac445181cf746eb5b0311bf80796a1542bbd3729d1569bac0ffb16eca2c5a6cef17f8fb88682c773a17b63f5a48165e4708f4afeb70191f3)
(br 72
(pk 9 28 0x18497715333a58115f8140c7d2c55263f32a4a56022020e552cbe2ab086d0f959fc0319c7167cbe73aa86e3b47e462bef0c72a0a7f17cc56496ef07ff18955fe05656f96475df4198e626b0aafd0bb09889b88adce479e0ed265f81bfd6d67827845f153f80e599c2201994b1f8a12e3f1ee1d0d2a6285cffcc3228327845f6798968ac338e1f210a90196b6b9dbea68ace15e222e66c7d7fb8899c80e690167db04c3a6bfdce4dea779f9d79e8a3f658ff9a4d240a08ed940a8ae2a6d9e61f8f8804c87dc5454f1cb68cdb7ec6b3ff098e963487e9741b18ce07966132092b27d2d0d21dc1aab3e25c6b5de9e159aa0c3e4d6300d5b7e550aa57fc6707221009332560ddfc9a67e623f38c6e74bb673824b5062b6173bfcfe72e663e2117522ec8b6dcce5fc95d5169303b11d984156ce247e619ca7bcb03c9)
(br 192
(pk 6 15 0x8a94aa72075b03155251b9a671ff98e47c1f1325c03ff309d3dd1f497ef3097c8b5b02a31198a1)
(br 222
(pk 8 22 0x185c88a55ae4cd76489d94d79a2696d9031c8af784d8589ce266401b9c73f83ec2ef196c8acaae7639af6e6c2b34f336c35c3954ba65d84e540090fb6ca7fe60c870f9ae6c3b83ece079639221139659a194b3f1cbf997992c66dfec26622f8ebbd6d2cfecf114609bf6e594c43ebb072e5aca4fabf62f84df976124f10970dda1f0e0fc5576913dc43b38adce016fcfd916cabae7656b8be153f3ed2cc54c0c723f0ca1e3826544ecaef31a21fbbf994576ef461901ae5fc4b323fb701)
(pk 9 25 0x1d556cae35b3c2a2f99c4b8ceb865089cfa15c7657f8ceb5406c7961ba6169b470c8286518c936197d231ad9eb556dc8e54b34034d4b65069defe7ed0f77bfd6e1f13855c97d314b03a15301a9a13afe95fb24b76ff03a4a4c1b934eba8edcc47289ae79628060ec406e79ae0a52d31081b2ca92ed91859437f897110f94ac9657e8ad6e64cb1f6063f69ad8b48e55d72332a11fb966b22bf8657e9279fe020a1180a1ce4017d321240012b599092b3e0ffec80dd9fb0861648fdfe5aea86e742493c4594c52c84fa6445a5099f964431f311d74f1ac5f5fa1e5ac90f88990ea9aa8fd10f0b2a2b90e5a7934709f10c9ca2ff9923f670e21a5bfd768aa6a5c75108b656e3f2defcb76c8bea6b3ee4d7057f9d6599cb7e70ee0618509f514380d4a3eb99a1b4054bcc2232ef214928ced))))))
(br 207
(br 63
(br 156
(pk 9 24 0x75a1a080c82b58e1f554d5165e068fbf74dcdf7541e63ec9ce674327387b07bfea17610ad75953555456dc9eea22745b1d2dd542e781dcd0c327a4abda0ff544069adf73a177bbdac74b2614e1c06df37e0a581acbd20d0b8772173ac74de288d159e729a4089df9d645fe9142bdadc0d5333a2bad7e034d2db160774eef91827d67da25ee273dc3ba756a0372cf512d426b43ac439ee429a4644cf0af5cbe1f37f9bc8f296c246e645aebf97e3f4c672ca815317cca5440881a6447f532797e74caa61f5a5365c2b17d5c5b6e32c965992e639735a9b88a970ee0db2bf325fd856d6e16a0afca9970dd6d0912f70e6141a24e070fd4dc97ba1dc3e64bca9aed679d415b45f6f96dc27f732b84e2adf114db2747ec487d4bc373dc38b20e8b92b61dc594303bcb9caa8b112f21de09fcc9b)
(br 216
(br 72
(pk 8 21 0x292c609d8d6dc90ce15b639192c0c3f5b9fffccf612f84c64ac31e4ac84c2763ea8f719791fcd9080c5f67872e8515a889d840a3e099b099904f2a7b9f6ca6fb91f9ef848cc9225713a6e1b960540874793fedcfd8eb6e63982ef904febf6fb9adb1cd864a87e3a3662eac50feb488fe8c7131fbb9abe276ca581abf237540a814f636abfef28b213fe59fd145f2cb080c323e6201f5151cbbd8454b4791fe62231bf6963f6117cc455d50f80c39eeea5a05712cb094dc8be031bb68e3fd8cb5946c5f232c84ed92d0f685c8cb2ca4c2bc21f950f9880a06457f1559213e1159180c260a96451f32288f6ff3f2e2d5b49e3fa3018fff7fd)
(br 48
(pk 8 32 0x40fba67bf099b73a1a57113f792d710fb1988c4be0fc284cac62fe13425fbf43f2bfde4b8c7718fd1f819c709ff948c5396888ad94815371231f952e32730904fd71bacc44e0317c4bdb07d7b17b3f69ea5e4623b8c41363ba1eb61f0dfec898a0fb38ffd615075b0fbf7c75cfd21fed0ab1c8d6d4dc571a014973cc7ff1e5ce42036545b3d1aa277f87cbe1fe1961fbfc8c45bf03131381c8dfe7eb922bf8d7ca2fb8aba71bf390f9fcc5cef26bb2a2e397e5a63414518cfcc55d4b25dbb2883aea738db1ce39be44f77f739b12c0d4c44741df8b7d141caa5354c6536b9f94d5acff6bbf4fff6836f8c3f1973187c6dc231db5768299)
(pk 9 33 0x376d10a1eeb27793fd8d6d3ed05a71ad89ecf09b3c9c567f117973b1dd4e75fad3f12cfc5635d24d3a58dbf55d25e514d6e7e361bd70da1f95b8b1d96d8ff7910ebb2ac821967e4b85d0564e49e42e7575d6de1258ed612f80c9639c23e1e45acc6c40e7da30d997dd45ce8246c7158fc47032bb7e545748e1d0b88baa577ddce821fe787e736c5562c720a32d96d5d0e632c96fe2a8196d8e463fbf0996d687f2d0b98afc06757f2d918a1cdb1f8aa2c0744c924b2dc4fcbb7c27debb4c935ceaed219919edc5ab73f0edf9af6cb78eca23913f8568b9d04d8e45a4ccec91b17c7226647e3f56d2d0fa0df9af95ce1975b2cfe1d6239a2196f911c819187eadac6825a9657019fffde7f66503cb73b1d16df3101883fb1f1381cd92d7b422b2cb08f28c3626c701919c9512de58e72ef6f8d92e09187e1e1fb7c6c8f32798e3f6fdb0ff73ee0f877386eb6220341155187ed71d17d6d0f95de453b1258a92ed56504f0f95c74bdb931ea1d04fae9985)))
(br 186
(pk 9 29 0x9a57415b91b1d6aa256c0a8aae8d8b30c83ada29e5343f0ff9c92c3ced537fcb6784ba255d028da2addb426abfc26649c2cd4906c979693c32fd2272825cc8f84605647e9f47fcc5b4fc76b186cc687959881c795a6c94e655a75d6174fdc479e6319139f539db638f2fe450300d09ff25b1398dbbc5f4244bb1c074471e665268a13967f1fbab080d6e691665363239a9c994efcbfeb4503db039139f50c81849eae037f63822c6ff193f09a0b28f2754c45d484f7b6ff3fb1c072cc92cb10921908bf2e0e8ff60c9b7ec32031cbbfc59c9127f33131dccd67ed5d611adccfc0f4514272b3aa5f2a3e9ff346cef960d315945f215b313ac7c978e46c263950693f818421c7e227901b1d6dbe0da0ee72c8d68b21615b9a4d36822c8fc94653a5fdbba9fc438e466fa9dde22110eb65b9ee758e6c467dad5d4d3df9fd5d6111b69985)
(br 174
(pk 8 20 0x9a165356d09c3c3ef2ef21e7ffb751097f654fda1eb68fecf804987bc8af3879e7359fbc273824888da1ec91fdb04e0049ba96b8967d0b0bbc460454ac879c9c7f63664e63f6f2e4fd855ee7dddd455b46aadc396f1622159554dd4c8b8c9f0864148a04f1381a2b4d6f95d6a9c84e4d0d7975029f87efdf552ffcff45a0ff96bc90988f24c1cffa675d926f133e59ff84402aa8a542b3c92014b1b2a6b0fd92c236613b7f62012ab2158f9ee7fb0ada7e56b210287c6c72566417)
(br 210
(pk 8 25 0xa89cc28b7e2299fda080c5fbf64d95e473595a2299138883aeeb9a8a096c3cc3b209b08d736cf874be4d3eb4f416388c08beb6bab980cb232c3c479077573620640e1567c6cb43bb99e6dc851fdb00d6cf2358bf2c979e868837ef20e7f6380d6c278a65b6c29349fb4080afae2d92df098f2c96619a2a7d9682466acd1b4aae76cb1d6e0302a59cf04a7272695b426979ca41fd92df405c21fdbbba0a8297c029507115b4d6ca1a5bd51e41f3ffc712aa2a6ee67f7594e2296c58e7d61402868ac4e3e4d0185f36e2d3885e4367db8c2715fb6507cf2c42717cfcffcf017084eff2d3f95980d6d32ee71fd884f857e22ad1f117565324db61f8da01133f9e5ff2c17)
(pk 8 30 0xc9fe96f22a46272c9fcca3c8299439f6222f85382b94b3fae3850ce10179896651c7935b1c2a1907853fb1dcc8eaa150cc281984ea9543e68cbc380cf2c48b1dcfe893205077bb8169ebf73a6af6f199dcd77456c2c7755de878be3f1f0ed0affe781f794173854148059499fd4c1979629617d2f3c2a7ec70fc6585d662acadf03168acf23b45fea867fc17112ce1546ef69e0315b1c4d0f1daffb3e000819e456645f10918d62fa41b7d7e27535bb980656544767dc4973446851d0f5d))))))
(br 72
(br 174
(pk 8 25 0x4d3a4ec2d9027a69451e95269633c9c39ef7195988eb2bb115b1ac7abf04fdc44372fd76af8a7267a7e34b4f2ef08f30d09d5c3f826513b0f326a0954bff04e31b5a1cad8d636b3545682ea98b9bbfa82b30bd5b4c725cdde09eb7c42b3727339111b02a084c56a28686a92789d14a96d790a997808079ef7ffe7d0f3feb49585693cbf9a8a8253ea2a57dfe7fb97a111b02b2e7e59f13aba582b3f1fa1dcced1c86d1b358458c021f9c51505cccb98e4a589aec6d948bc3fb0f3fe100df9c8edf73f2db145a564245ea6205321e6022b340788ac2b3f61191f)
(pk 9 30 0x3da1656eaa3fb10656e2e77b504a8ab2500f1cbbef3f806c42cc249918ed2ec7c5f3df3cbb3f2ee5806649ac70f98e642a4dd661396e2134b4665611f95828ef5ec85d6603410358e543b8ba2d8b32935349459bda2f9883b3d2c768ffaa612b317c644e3fff08564f4392665fe96f219188c9343964ce1b5847c2fab37598ace64e2729cb485d5493115ad43badabd993eacf8354349349326b0dc617cfc139317e28567389aa674e018e5ee50fc84c4fe35cb399e6d9cc4e26139d512b332e5aaf82779323cbd78c3f8a39ca3f6da1d82eab88beb73ea5ff99467979e3f567c26b41aa358774928b435d50fada2fb9d76ea1adcdf407e503ffa087e06cf09c6dceca2de62abe88bfd76138f81a82f5c52c422d4701b12b92533f63226062201a3511f8d6bb4503984fffc36ffd383e84ffef30dc67fe515806ef312dcdb1d1445cd76ca3ab9439515c27fe3f61cf0758e6c670e260303a311bf81e2977fe799619b701))
(br 54
(br 222
(pk 9 26 0x7fbe8beaea2bf6790c5f45f3296364673bfad9ff9e1915c27fe505579b3ec20529d762a7a78eda59cdf4fe36006681393ff2b000937ec55856d649a960930f0cbf6965d9f8ff3152a9cf888eb54c4749e1cb84b3a8f121b9b864ac5a7e60ca773dd87ebbb7135763f0fd426bb0300cf2fb26db30b100f1ca6471b3cbf91eb89b8594fb4dc264e1f3123a22385f1903066fc9aed63ad80794c40302b3f080b2c1f131573a5adb1c53f35b9b0390d03bb0ca28dbf8ae273cad8d62fa1e2beb8ff2cfc26ca570115dd4b3f348d6d94c43f967f227ecaee137c0cae939d5f6cf11288eb3cd826a2b501935cf5af4e53111b2b04f459e5f0564dfa51c730ab88968b137cff26e17a06bbc06b73ecc25fd10e0deb97c0e443da2bf3a9d0356e62550c7503453296191b117fa5)
(br 212
(pk 8 21 0x7d0dcb638fa062b67935ff8437763080e59f8458826e7d73d3f4c61e01b5d160e92b3c6cf28a96271f13736398b9d6ea62bd75d90a259e87f78be46165887cc9352c6c448dde87d9f1ca9b991d10d91f0935b88b984c06c58e5a0e5c9c5247eed0c958968ef20700c3e8f7740513afcfc266b9fdd8079427fe61a247010c4f27fb06aa687724f3d138adfe2c89bfbd777d2445e52f8579e1f1cde8e59e4c3effc25fa497f8be9a431033211018ecba5)
(br 190
(pk 0 0 0x0)
(br 200
(pk 4 13 0x32a180daea4bfcd77f23a1e3f0287cfacf)
(br 252
(pk 9 27 0x743ca62219100edc4e420ad106ff1ac437fe52a01d7435a111f3df44779235b0adccb265da7997f6715668043489dfe7f92e579a63cb0faf5fc7d0980d8b2a494b1ac8c566439752b44967ecfe4c6b13aeeacfa691a8c3c7380eed15b25fb67a58f9343ea6b71ad9e2abba7fb2e2296a2273f0faa4acbfd0f159ccfb0309c54b20081c3aea4cc875cf1c25d0f1adcda70d7767e018c9e485fcb8c647e7f2207e4b80c0110acbfc6b15db91934c963475c2711c7dcdfe13950d96d0f432c7e9c818037ec4dce328eb646a4b1171a3bf2e1380d0f2cb3d7743e5618fee8825d0dfe2b76639e46dcc06fe073108cb5b3c86cca1f94d75d88afcb4559eff513f8086cce3656df45071fa06d3d162e9e4e679395f95acc45990164ac80c982686ed1faae137f09daa2c8aa547cfe8350ce60edf5da2cc843e27249348072c249ca0627fe0a89f2bacc0d69d67c2603451b0f958691ad167f2e3d72bbfe68d7324d21f1e5dfe96fcb9d627115c7442b2895cfa5)
(pk 7 24 0x639d6e50cc97f1259a6c15bfe215df00e4911bb1fc541e5dd11f43e7e47196b80ccbb4e572380b3c6b492bb50f2ca8bfc2afd11e380794eb34cae47ffb1382ac7292fecf80934bfc4ccb342b67c2ac42b7680210ca4aca17fa9b29ae067fcd5128addd48d24b9d5d5db2bfc7334720654c4266246b6f69e4fea2a61f112ba5))))))
(pk 8 31 0x1fec63aeb3225d0440bfa2c82c2bda676788579ff319309f543fa64d2c22f87c9a63e60ed43d0a2b32ffa986d7912e2fb0d9f0ff07870ee7d8fdc54d7e42e72a0987064015b2c9b5d015ce82e6f40ee606389d5f80d9ec43f737f1f63cfba307e00a14feff227b84cfc06550ad76dc0071c3cb9fbb7c319fdfa17204797d8fbeb01d0d8b080dc45aff03dd6269ac296e73ed4e1fe38a77f03a30391bb))))
(br 198
(br 63
(pk 9 26 0x752d160cbf90a2cc433e672aa9a24c69aef0be5ed1a2ccea6e4e7be222aa385792778cdc63f0cb0a11add62287ebb654c4e2af10aa31c8f8aaeac6394738cd1f95d96ff0aaddfe3b238be3ef8af69ae6df0f8e7bdb2a631cb111971d955cd4cfc8c1438310e1f13b889718dca1238c61f412cb8bfd0bafdce0ba147e7fcf03e1d36830b7017fe952c877109332ff0adc88caaef7f3a9faeebc6673ad36facfa8364b9e38826b9cf880daead005b2b709e1594004896bbe39bf08cca69089c8ab3476a1e96ffb3e16f57311874ddb285d6e80a14ec961fa0c475a89cb2b8dcd6e0e3222e74d656fbfc5d534b5f9edea82e531d9f8191aa2d1feb7899aa21d3efce706e310db8c64459467c80a837f89c613a83134d9f67c3d0a0796166835ba991b3c9734fd70f89a4be65620fbfdcd4dfc2c8810f77e05d015a8cbff91c1d164d2049313805ffd8c8b1f3f992f6963b730717d4c49658184f3c56506ce4bd700eda08b18e9fc5f6b84d1ffd6a5b993f79)
(br 45
(pk 8 32 0x37c743b7e4c384703225fa045607f6bfc068eadccea5c5f89a199f08956fb3cc67aff3f410ffacef03c56ca23690fc4c7b871d77ad08bd269ac8e823718e98bb423bb9cb5197f97b21076fa257f419f03dce6baaa9840dff59d6a65505264b222999c44fc65cecae25ac6ff13633f55d2ab64f4865ae2036b897194b0713b7dde05c46dcb509aed8c13630fe5d0625c9baedf7792c888b158ed4c0b93ff18cc9939534832b5892cbe4cf8fbc8b7575c4e88bdab4a9c3ed2fdcc5fe1d0e9254cf70317c45188c64f4a6b68cad242fe911f6a723bbdfc630144cbda342ff3dfbdd67f0186e965bd3c70813df7d92a6d3d758765e822693a338cacd39ed214ef6dc151f3f03a33dde4fe818b51c7a9aef01bff3)
(br 72
(pk 9 25 0x119dbbcc6a04a657ac2851e91b9648a7098aff5fe270fb3c446b04d55cafc387e0ee543ed92373996157e4d3d531c479f2c2ab915a38848ccee709c6653b621395f715542e463bcc33b4f7b5ce22e23d7372aabf77cd3f9c585ceca0ee5646a0c768cb98ecfe9f8549826af27ac8e4b567dc0a0baae7345d7fa5afd4c0c46229a1dd8e0d6929563bd1d7fa987b009f845fc2a7a4c3fa0c80ab3679955c7ebacd9e2a3e0395623d5061f03566b18a7535b9198c558e3b2c62c74244bafd6e72ca227fefbb1941ce6cee2c77b442c74665ca9fc2a7e23964252d84987f419418f98e462c932bb087cc6226426590af33fcd05100bfd643dbaa82ff73add927b41908ed1fef75254d03edb008ce93c067e5327099647e2b5b91b9cc971f3013c93c76b64067e96d069a9a49a3209e278484f9e1fafe58b8e6e502c8181f719e89d0481778166934b3c64971d65bfc648c45fcc4965f14197c65ce2b1f79)
(pk 9 26 0x2ba2a9c83a988dccf4772a878f37e13dc621e507555c4368979a3cbda3b47c159565050063a8b1db343e2aa66b59f8573c9aae89c7688897961d814f2bf1365ff1e8a807fe3dab72a1dffb0ddd3130cb2dfbd7685493cbe3991ad4d35934354033095b8c25c9aae9fb2de4092970fb3e01867da26c91f937b58ee73117c5d5da1dc06bf1f95535b8a6579806feff2bb2ccb9e192fc0d18548e6b09b287c33841487bfc3f962b0fb2bcc04878063eff0e56e066f8ebfd3438fb46543f4b3b40300d972ca6b5cae4b9970847690fa1e01ff81e53a58da10ca83f782b61431ac0f43cfe3adccd15c3e7e01ecb95d0f75c02402c32cbfdf0aff9d64443e1acb71bd07336ff8dd8852ce4aaa60ee2c7730f9194e4b39d8e55392d3f00c7e3ea6e622c201a3077671e6e315b8bd6502bc90edc28d52326cbfe1fa4c4bb8a9b3d4917d647397fbe83))))
(br 72
(pk 9 29 0xc61f8e9f95b9efca623fe13a49ce93c3faf9fa1f8841e2b3441a1a05c913b929f339ec813f896b181dcc7de4fe01e7ec913add14d9149732588c4bec72318f2b09920127ddfaed7b32e82a3fb6f89c0ad3b2ae31f8188a07a08ad8c3fea61e6c75a4841ccda7fe17b52507166825aca59a618f0f15b9180d163625c5fb6648efb775072389b29fac945d061fa11926cd61b39e835ba1708847cc4eafe0ff419f81bfc8e5842e75a462eefd6ef703027b2e38e4ac463d94c8c9c967e53e665262281bf953a8805effec76332ee72301854ec01f6d537529c76ac9ec715b19f87f2c4cf89d8d5c8bca3f4369306d2ba29e594124b13bf82655ce6c804c6c4031b413fa8c3feab683ade116c8f0b1d9b56d4244ba01051881efd04b40342e7233c8d8f99)
(br 156
(pk 8 24 0x6799e8ee77fb28e51c1aa0eb613f558d94b72dcf92623fff744cfef3f80c6531ada5bdb9284c4f4b57463366b1084efcac759b1955c5ceae8d6b6031598db431f33f8dafc7c4b62cab69ce6cbe391b0f88afc748cfe13d752f081b47c4763615f985134cc944dec72fe0fa12fc0656069067d8d9235e6d18dfa467b4bee73239bdd54ca3b8ef6a9788ccb7ccf0e73475f81c88ae83465fc33f7addc41c328dc9cc27fdc9389951d10eae5555f0eee70f98dbe228b3faaedb91c812bbc57e96c2843faa8181c27e7140e654673f323b3d1406767bb991c0e939973f8afaab55d22df86729961a60d7e812fc40a123a154c760ee6893dd97024ff0094c8688fde25371c25ba6ef7531166d6131b9e5837293c9f04d95)
(br 192
(pk 8 36 0xbf116c9fa49e573929d76a97bdd158d7c3d484745bdb0e5ec79c19facbe927ff78fdeaa3543c91cfcfb1d53758232eb4bf8b1e58984d88b49c76312e2f85dbfb0e451fa1c59b9d8e5f1f0561fdfb1964c498b6c6ef45b0b1dce2cc3f2662cf538784f248c722617c7384883e1d7b43d16b8c7e067331908de539cc62e80ca71de635a8564b0a6eeb310eca22577a86dcf6dfe1b5bc73abf91cb)
(br 48
(br 160
(pk 8 29 0x2b8d935bef8ec3e2eaf68b575e35fa28de3b2f0da19fd53bad37108b43ec627721b29dce13ad5fbfc3e1ba6c257653bfa9ff6cea432df6158fd5fb287cc6f28a53a7b1970340aa5e1f657fa5a30c696b4391244ae9181485214363dabeb6a0142e4c2b73fd2fd15948caaaeb9d84c6229ec72093a0db1855d707ca17ca9fa2bff90d2d5d61fd8f20fc2a01626390519e46c45fc5b822a2f8acaec2403d58e155666131d8eda04fff2592eae8d7805692e127e7508ba82bf6450cf76ffd017295dcbd3707392b96e4e139d9540c1b57d8dc40696072662e703957a844f20e53f592d08f2fe5318de427055fb91eef27bb913afcaa42e745753a309f9cdb47)
(pk 8 27 0x5ae625de57ee7639fc06ca0e5ffc6c1f2dac4be099d169b3142a99fdc4a87518c6224e2dd957e79031dabadf1d02b3c368d95cc6a4bbcac1f87804f02ad52fdca9a17099b73a1ab52b88bcb1c54a7633f0aee4c516b8c4c7eb688e1fc6d032a3b1b43f09be7b9f9097fa212b1e3a6eea226172eb5c62712e36460345988bf6c73a14a854bda1509fc22e7bf75b4039e630aa380c1b39ca8496531dc65c65f0671b4d8354a5e2f9fc8c06c7450f953f52780bfe77908a88495363f2ec6ff7b4fda490987b08fe6236c73b4ea1b4ae7f67bad16c715016dca7201a601910710cd836db04c6d5aac7630972f88784fc7f04efd04ae40bc9fc44278f25d2d29dd403b6cf07424fc4ee26211e7950fc878e67f3d87f71bff36cb))
(br 84
(pk 8 24 0x7c114653b2afd14746d4ca95d9e4113bc841032a36a253b108c3bfd122b1f89fbc261f87847d51406267908a17f884381e1e3c902eb5ab1c062a22ea0e2faba7e0492047d86581c2ccfc565906ab0adadfb65386d525e326427f412b9071dce1f654b5b018064472361c53876fc1d18e4f2fe8343ac4f720a047bff5fee75b150e5d4e4bb543d8a7627d9fdcbd44bc76507310f9e500827b2f1b3b30b2ada962defe0131ae99)
(br 60
(pk 9 25 0x388eb64aee7038bfae1f6398888c40c03bf0bf94b63187dce785a56ba134498b2a887db222bf2bb9d058e6c1ddb531d67b1c6d0987854ce2f8975b67a1e2d1f514163f784da70e7890949aba65e92d9116b84cda9b9c066224f25c5f657918bf85426f2ae9f885a743c0681a307eaea9c3617454fcc44d6bac4143b543db282e91a9df970180679117f022ca6c4ded449fa2fb0a4f25c2d5bea1a46c556e6335c887d844bbad948e13c3f2e93cae27b214e4c06827fc91975c6b0f812c901b0f3d81b53e4b1c06792d23e32c0e5f8c40c74b629848a0adcc36cbf1f77aba45c72129b08443a0bbd8e2db730db2ba87da0ff3803aea31ac2ac56308ffa3fd71975d7e6b8f98dcef23c879d73a1dcd972b624f22113f1ce39ef6e3cc1739fcd84c5ad3fb80cf262766404f1599f8391c6b52f09ecf627b24836a94ed9611a58c093f80c543f57424765a6488cbff)
(pk 8 25 0x16ef206b9349ec4f6379bf06c99023b29d6c4504b7d658b439ae4b67ff9681256b16dfe4e048d749238db8a355981627a1e1d96f2df66d267f43e482cdaec6260d21f0aba07b61425631e75cb5b2ae87e11791daba13c1e7258f4e6baffbdc6da61114bb5b598989cb74909ac86f36b8e4a5b19fc36bbdfa30ffb98278ad4daeef0db941088ad754596c95b428a89649cb7dcdc41dc9bdd4549b8d5d3f56d2c8ad84973fd9b56d2c8390b097c268c5bcb238194588030ed04e13f5009698bbd6d63897049318f8840372075375415510ce8e51c7e60cecc79608bdcc439ac4b7d9cb991d4dfc26aef787fb90e47417152e2b4589d8e7fcf2fdbe22722763a89fd047e2b73b891cd95))))))))))))))
(br 156
(br 134
(br 116
(pk 9 28 0xb4468274819d36e74a93a4389c6190d950940489494e82b422750e8e76571d32f754dc8652eb13807d2537a201fea3846ddce8d1027acbfbd0403b622ed90898e8aaba599a5b51aa811538bb79e458ab04ea06fe29c748eb657439ef319e8efc7303e53d5fb67d4a4bf3af6b3c5f966cf460ed75de7afe7529fad6e0a0f0d0a1afd774691d35097a401a119a2d4ca4594656ec46ad874591a0fcc96f4066b97cbf4129df27aea6459520195037067dae59420d4c3bdb44887cf66293d117f04dede1912df56499c8f9f148bd99d6b8998ccea6b6409f68a3b0ee5ebb0ecdc42f59ee6eb109e98fa8e7331a1fdecd1e8189a8a7a92ad1028533e674b3fbad4c0644215abb0e01c041662f0cf54bdd5b2ce3134b67bac1c5f194054198cbdf387b4779)
(br 118
(br 155
(pk 9 26 0x3c493a0d3ae2a4eef48b55925be248ace980cbb7a577a45662a8fa9d68badbecbca73a824930e856fb1adf9123b51702a60d315ed524d78b5a983551d12d59f543b3b45af25722b68eaa28c760254e85d8327b0029bba4816f83b768b2945bf3e6492ff4e1eec5437b54c768ec7516ea94ca95c7975d3911028d57d0bb063d3a53ff4e91e9d117ca2d8357c5616128ca129dde19462e9e937e652929023b02eeb10fa4e71a036f8862249ab9f234928a40b2fbf26f44437b59b5854dae462a2db022e9e947a4883b088302b592a2ef2bbfacbca7575cd768d75e195d11130da7eb25855f2375d169ba59d561abeaf0a0ac3a66aa63324899812ee925aa5e05d4c07fcf788e7714e812b91aa463154494a1299d28725168ce592cecf2538a031f640bacae42bb131d576fc77c494ef45f9a9ed1eb090d74261a3154cd0c8928a7a60cb57a614974c7a47f20357c52e862fbe689d65a01f490a8d747d88df945e6ac42b4e54fb1d5127)
(br 143
(pk 8 23 0xa9e9ad6b486efdbaa73bd61b668a90783615a56fa88518f6889ce7ca78b1eda8f7ac2ade3310a97546b0df66f75b0b667931af68a5a82571994ad91a8d3156f3ed1653d0d4d412116a54b535bb138574e69e128099b986a7ea954fcbb253402517d7b2cbfabb1da1a9329d87a84d686b0ee07a2d6a1b4b48555a637b19e4f4e8de754653a88ad0bad507a49a528a630dc6f3a0329e05c0f5b29dd2d389d44f4875f)
(pk 9 27 0x1d537925109a8174dda733b2f3b75bdabf452a8c3ae6f06eb4ab4ca7448a348b82366c1a9e116f73a9746afdd67544cc8861adfa9ea28d35b435c3beaf83a5bf7d2cdf9a37a125fc885f6b6ab325969bd20dbe55159d33d2fe88278b35b456735d6572253517cad29bbaa598cf6a13dab2150ca79bfa53b97f374d2d73ebb10fa847aa5dbda84dffe88783087d35f22d4847e4b565c252129ea99926b4e4f6c74a637c2ba8df1a574dcaa2099459bdcef754188dd99ab5c2e88a129aa9d1cf6865885e83d22df5ae75da0abee7cfdb7a340c4cf9139f6f15fa94cd28308f52cc046f53a2f21138117d48d464fb2ab7d5f3d2a3d4490c55449b7bef074a6e7bc359efe59b4c304199c092a8543bcf6cda1ba11fda7d217df2b6cb367ae61a7720466906325efac286486490c8353ca34e8edd9a4186ea5e33336a133a2483bcf62e9126e45f4ad8baeb751dab54b113b0a4ea08bd95166591da97bbc85aee9614b0c999aad95445ed430a4462e89ea3)))
(br 121
(br 106
(pk 9 28 0x7400aeee76cabe6f65e3b7f413c35b55b4d2fefc8f67b1d0b59cc741d494bf354471d435340165e1ac920765fcf8776673334ef8cf88e237301b9ccba1aa56cfdbfa47510ecd517e8c08bf73a97f529d6d3beb8b50ed9ed4c022c8ec5a6e7511c59b6b678cf990d46515cc7653ad9446a1c8efd997934ee9ec071d2357ca74eecbcb7370027547354029ae6a229eddf66b8776c54371d1ad0d1fd656ed9ad4ea8e9ba69108ea2e7cfe46b7fb4ee8b4956abb29c65e9cd8c031f7b303c3bcc815b290a870e998c8804ccdc3b7e07a29a75212b66d8a98d00a1a65c6534882442ef223874110ed916fe2dcc8194c1c0644ead9888e827977bfbba2cba8394e8ba0c03e714cd7305c3590cfe634523b9c432bbfde6577bce6061d7a1ed7486e4fea1d739a3d238700c64f6d8d70300c870b83ad4092315b66c19124fe0128f668e91c3)
(pk 9 29 0x429aa34dd5d74aed3b89d14b295ecfe2aea80d6e3afe91cf244a437598dde52c233155ec8c760d445e7e25a215951ec04a2a47b125747744c38239e7f5f91f495d7d805deadd7e065d81eba7695d3fcb29839d2afabd43a3b1024514061dccb8998cf316289d6a51c8c762aae8eb7876432d9191cea049d08cac8e85c3a7751bb14eeb42e9b88f494c060e370ed6dbca26f8b57f0cea9d50d166f26a90394e9ae789043ea05c06a376fb3a9d07776468b0f786b7cc471d619bdce08c896b5242b0f6d5624f849f2a4c3027257b2127f6cad55259f84aeb9c5f61237a0d6020eff2ae97b1b41aa2fcb1e4c8338667daac61efcc346249fd154dde85cf41d0a7eb0b66bba15bda8a159a9bd77592ce344900bfdecc28e0490db497396e025ed590de921a6654eaa6794b5b652c0c7952f457794bc8e1c0619d939f386af404e1266114a39f77e10386595f9874bd9223b0f30215e9d49201260d50d23d3b40f561daecdf84f28b49201b2e617f17c09d7039d59605ca5cc13d6eae91b64bd9d35ad0d5f80b8d6ecc365c64f91d26d38a4a9d5bbb6db5))
(br 111
(br 106
(br 90
(pk 6 17 0xbbd36d75564491d954f47a8e297f00f9c1baadcf831eef81ce88475188cf2b54fe19a590db6cc9606756ba01ef8ea18bb9507e6211d2eef6687b354193)
(pk 9 27 0xdec9a5e5573524813d134b02795b3d9b329fae1a9986ad716b3f6e7ca48dcc67ce574aa14fe7c67ce0e73f33d004ae86bcf46043b358815757700157719f58129e7f319f7b7e63053f7cbbf3d8ed2d494dc2e81e1caa517a033506b773203c5ac53fe5cc96a41b40131db16d37ecf66a1664484b3d93779fa7a5b65b3ca5e66d704fa0c14f16b2aacf63b52d731b7d373dab0446549548cce0054cde293b2ff7ca74dc52bb3780d3729cfe8ee67aa303248a78a96ca726683b8775652f448705accc93d924baeb9c84f35b8088695efcaa078a3aa1eac13c3dd0e53dfa0409eab7922b18332a965b3408ca995c8d0d60c51bba9c44fb754065179b607e6224a9806e62a3b8eaeffd2499a0b879d7059ecf7dde463c9d24a1ce703d595097aaa92494766f3b42bcc357a1d4ef34b64507df77a4a03caa99cfbdcf035435079311aaeffd86b25a0c0e9ad9afd486a7ac94ee3b4fddf898aa69fdcca5021983a98a9e5cd8cfd89a6aeeb13cc6e7c1c5f1505ca0c563531c04d70770367bbd56e7c8c679a817137a297f7a9c04d9a9734d0d43b8986baf4910b1c242c0eccc7093209))
(pk 9 34 0x869608c3ada199d4d6ea76cdd2e6790193bb79e81d77851bc9948032929c8103cb2d991a1737f1e956fb470fb2a13c7a7f9a3790f7c55951152c38a95d8344aa66710bd48329aea69a7473fdf87a1a8eca7954f444d78a5b6ed7f439158c477b4301efd490a0915e447b333dfc769be4dccce111fefc0c7b6d271aec3b98c4cb2e97ed7b292123283476cd0dbeeb1da7f417f4f26701d2e0d5a78703d75763d7798c85697cbfbbe791d9fc7689b999d8c0a98a4915af9e1cc6fdb9d355d29134133b66033f908454de4aef38947b12112fee9ad91b7d119cf4261ce82b6cd6e635aaa646d7566b68a984887f194642034b1d31a495b95d7a57070813df9224375e123f95d2ac9076f90c8e041888acfe40b927a971d08db84427a7742b6a8ea957e98c926da65cae611da2fa1ab2782799764a7756d493ae3d8df567ce1fa34db10bf2bb3cadad749225a19ee18f2fe116f74d583daea9b0b5c453bb566fbba01b5d6e7a4c3d2ed0c813fd76fcd76cc15d5c51931965ce3b5b576cf5dd2da26337fa7b5))
(br 101
(pk 6 32 0x402679f5fb65fb2a867bf92194eef231565e7a84aba808e8eedda737eecbba939d1c665df4b9a6a14fec351)
(br 115
(br 106
(pk 8 23 0x218d466ab0aa32af6665fbe19c8cd47710fbc0efbffd513d3f9561dc0c454326e1c76409ea8b7ed90d195201900a1718d0c87f6037d701a1e0c5b559d92df63ee9974a631cb3f76ecf6535514f012855e99790bdafe379d16cde66a63a3d428f0cea92c944b3caa593389d375a454cb81719bbd6db261bd297b669978b5433d2173ed9a69fc8c766f7e0772c35e7b45a696abd0b301286aa5ed1e69e1addb20ee13d7e7f47)
(pk 9 35 0xde2c81c04fa63b33f5a33aff66b5b6688b24da004cb90ddf19319de7ab6a7239446b7e6b9144cfe18753018ed5f98cc386827bae89ad63733faa4501b08eadfc34766f7595037b4cb2fdd274d75726e119505c093180bfc8c99ba04207e614b7d2768ad9536499c00bbcf4064495b902427f2990a3a5be41bc2bf427c22365c4de294ad5ab118f4aff4e7c8ca4feef3d2c9ed85c1b990bf2cc6b7a704380519fcb319c853731aa885355708c070095dde524f67d9fd844ede530d4b79b65b6619a33aa770c23356cde42d52a866f3f9e5fd019348ed31a9b095cd3827fcc3461a31194a2d5ad954757e05df2566d9b688c8a031dc33d006568e868278fcb93900adb921da84c32f842060ea6ab2a2fcd454f6e496d19e76604bc9d4f3d55c923cbf8375dd16b355c2800e10275ed4036fafcd953cd))
(pk 8 31 0x16fcf94e5de6f7605c65b221a6e8100cc6575ed16f6b3d5d449006cf60f7c7711e9a0267779496a476f29e5749c07b765ed9779e9091df60ee7ca79f663679e447ef7f447809554cce1dccbf99cd4e1e77cf5fd4036cbbcdc22db3be4292bbc544e9279f404a5bedd68d9db157796998bf5a56d65eb57cbda1d188e6f8a9a8509076fa688eca3d611dbea643318a8ca2560ca710874eefe8879781fbc0f372ddead42a68cdd24674fec3)))))))
(br 146
(br 111
(br 118
(pk 8 24 0x3f7095a4aff1fa648934186d5faf6a6967973792c0d441230bfc131aa792832173e09232cc0b13db3350cc929dd28305c541d04f494842b2350a958b33c80d4436b5d2c3502e1a90c1252928540ba11d80e762875e406a23d8511ec3c921a8ab66a0cf2f7018020094b80964b5eb9f7494afd5d492d9bdd44aede3f6ee121ab24096cd6d425233ebf7fa5aeef3d8874e7ec737aa701909f20bbfdd6d994bb6654fdc94fec83119fc186b4186af26f29707327b87b379ca8360dcfa42ae909ea2778cdf8e4eb59f696aeb660058484ce33b95d81a0f77856d9bc8f40d1ea9c86906c2aa293cc94bf53c79eb0d7a406901005d6b4dcff353d6ccc9d850eb9cd)
(br 106
(pk 7 24 0xdf4ca6740f09bb33a541dedcc33202e3ab503c3856597a3d017f796071537f67760240f777fb38b9e7f15779e8380cd9daaecd982e47517caee060457f724f4b2d7258665cd40e2a6f2a8ed8647195dd48351ad7b30485741baa1a8023cbaec33f2b699fcf649e6fe1a5a77404ddd367094cba6866ee2a025cf62d75d)
(pk 9 27 0x3d2edb5583853ec877e9a041dda854925394bfa9a65eba05c5592213b3c315c53e17e8deb70ee1fc87484a0f0a84cb0af85367740edfbba3d2923be452a737aeeaed425922a5db35c9bee9f730934bf04c256f8aba587a706ae7ca43f436bd2115f5c54a57ede30824762a49ef95bd74cf3af71e76661963e3f456cf0dabf5b41ce474655d1d23b5d1bf0f66c930cac241f1d07d9085fcaa409cbbdee85492fe9bc542d7774c273a7b52ecf2c20e2ac61559e8ac99a2aa48cbe50130b199e63bb52c9afd0cc24f3c42906d3502e019995d8486b76b0eec5642109feec8ecf6f8af66e7b6c90bee09e5dafdfa619b418aac330d759e3fc514f2cfb22a5b3cf421ddf4bbcfd22b185acae84f59fbf25bc912de0f73ebac28535309915ddc1f39735334e741f3219ed5d06d030e233f7e574fd8495d1edef1a1bf7c84aa722a3cb09d679bf57439870cffa621a6be41d4ded1)))
(br 123
(pk 9 29 0x138d421a9ec73ac1c6e677ec97771f6844786b2f0d66e1be7c37d223b4e9b9f6e9576fdfbfa017273b2a95d8d056d58e7a7da5a1295c64a4e809f91e91ca58ee605e088e8d6f1769859e9642daa3e217da0164aeef7bf23810665da731ad4aaaf9fa05df3762141678ecaa6f1d53829d9b987d2cf51a6d76f92129c8e83c43aa421be7b2705c4200b3ce77a0b584f1e64920b7dbc04f0d45ac8644905d6aafa49fe9b3031feb553bb92fe8278abe5164e6b5a41a1a0b8e72767827a7b0d4010b5afd24a399f978477952e85c3b80129d24838da9b2f5faed52ae84ecb8ff1b44eae150f84e566f9cf87715bdd03c853729434686e9a9781a1b159f69b90f367eccf93ef9cdf035f824529246acf2d46d96024062eb7cfb0723b9954f57767dd9fb042543212bb64dbff66e2e75faed1285c04cdc1c4fcf9010042b9242b1f224bdc8e96bbb1ad)
(br 121
(pk 8 41 0x299b34d574fec701c58f743eb6b9c19f7f8ca4a9a96b0ee74ded3cd9c493d9b03aabacd3fb843d7506eb7be501f2bd30ca876d2332195cbc13d41a0285c3ba242b86eb3abda5ac76f75750099742856989b95ca292562c1ffd94e6ce0aee4dd86fb194aa6fae31ec96ba732bc805f28729b6688c7c40629ad2ce3360efebdcd3c051f98743b7fd25f8dad2031910af2fe8c94efdb1d44b50406ef1f26c75bd97e52d5e81a54e1438b51ca786e9351ced474de404a834e5c275a896abaef0709794d13cf994386f88571dfe1dc4dcaf4336cebaef30e79d01e764dc0c1dc59fa591a9940db3790d584c6d9b89cf8f3b30eebbb0d4d5d657129c763ca3ad01f3721d20afdce1dd1c06ca4375b09fdee3374cb)
(br 116
(pk 9 39 0x3cdc17babda12bb584fd0f6bbb9c0957d5d42e330c675d37e3ce5ecf6f8a78c9555f7ca256fa18f3d674834fb1083cdc3b340e8e74d101231875dc3e96d988e6dde52275a7ba9c5221826ec0718cf3015a1643e56169c172020ef4f703a17ba52bb91d1287da76121bfa1ddb373a58180e746ca7c3639fc539691394853ecfa541af6d721228fa926c2ac1c2448732bc9f61b7a45619ebf9040ce9218949a09ec28e3c91d8f98423bee98cbb7ea172fc7dded934eeff7116df361f3f4c839d240a2d24a0152567c5459a698d76bb5856d574fdbb8a4377594f9dce9f69d39e5f8f2766e075533cec3a0d7c83b7719948cb661b81cdb7dee13e7b99fdf2794dd5dfe9f63a5ef94173a54e29f0c64cd075f9e8c89d955d151b29ca5ee80ad34e030eee66330fda4dd017918c6d2ffa453dd8b54a3b9)
(br 113
(pk 8 22 0x4b749d274a13bd2fdf2937270bf852a74f7eb3a45beea7870e81e8ec3738842c871d9fa036bfb87d91deb78f77c03da79adf81ab7eff3e03dfd52100c2b78a6fc85f71ef7f256c91cb4e88e3afd81e40a97bad5f07c3795f9bf7cd989cd48e07866643a1d847bf3ea4bfbd97fcf623af69bb21a8cf480f65c174e8a59cfb0d43a492187509504f7e5a633dfbc53fd5ecfb3a43ad457324732ea78f2764eebb2902e2765e4719072abfa061e4ee1b900d7f8e03d7e2c9d7f)
(br 90
(pk 0 0 0x0)
(br 105
(pk 3 2 0xfd6f26f)
(br 80
(pk 3 4 0x1ca6e6f1d2d)
(br 160
(pk 7 21 0x277481c84bf9bc240f0943bbdefdd2e70ee2e90954e8d70da1c56ae1606fded0fde827a5da3a8226aa3547f8bbcfafc097e84f6a3d84993f2f2c703818afacad39f1b73a6e84afcb40fd9e50fa0139)
(br 118
(br 155
(pk 7 19 0x69deebb2061a40afcaeef0ea9c0b993765dddd4925d94fef6a1b291ab2f5dc252ed37df3dc846bfb1f6425779d731d8f3eefe86afd86d5da3b65e349eeefe915d54bf1eddb761ac49fd1d53c29ee0d6122b613ad3fc9beeb74818fd8252529224a909350dabba925eee7b5aa5bfd69cd3774d1)
(pk 9 29 0xd9bcf23b29fca5bfa92ad4df1d8baf74c2c93e5dfeef5b5b359f7c81ee4866a37ad215543d1b6f7bdd887a70f4d57196bf69281ed38f7fdbdd40a88defb93dde5fddbe5fd03cb5c834c513ad4abcf9f21b739aa280d71bf69ecdfcbc0dd4c0f517c96aedfd7799a4aa54cc16efb9421b3797cef90c5d1377d5f5a9673953bcf237015a4aa3fd1680bc9e8b5012a42ce6fa7b1c9ed31e4f72b6a1bc13148b778bac2d39557ea642f7333a2834256d00f25fed9a6b7a896bdc372c5466d389c0f05c2129d424aa25de7932e2aac8741ea296bd8ec067fd3525353873fbe810dfbef4766713954a477a414a15b5b31754487094d7b9cf70954189d8e3374c11835d90b4dbcfd4d218cca794ba545ee3a57783823da6d06dbc27842825bdeee9afa4901285127dab24fd73ee9483d7366f721a2a68cce5ce421a90d15e8def2a2bbdf14a9abe0f2ed4d686ad76cc4e793d7386950684a13a6b7a0941a15494ee93a1d14e2a8acdc10ecd42abea0dbfa707b57d09419ad293ae96142869fdf3))
(pk 6 23 0x791531ae375489e3ae485ee92b3dde079ea2945bc9ecbb353f53701eae12f7b909faeb3c871cad)))))))))))
(br 154
(br 143
(pk 8 25 0xa5bf12424ee756dee024ccc30796c062be95a42b8b14f1d7b8cc5569ae5b5f02e619bd4e514b0eee75abe52d3a3aba02bcf809bbbb5cd2024cc0b91dd252d73f9e4ef539f104756a90d0a9dd76a493cba96e54021f1035fc30d9bdee333f96a2c843e4f605d24fc91d5c2d07d16111c795bb241270a766631b36bbadd2849b5b0dadb9ce4fbdfc30da296ce9261a9204ddc29368b5247976b91c3eaee489c8b422baa4aebfb25aedf31e1186840c23c24c63ab557730f38dee1b43653b313bc997955ee5dbd21b8b30d95489d856c07cfbaf1)
(br 163
(pk 5 14 0x37c06c31ca17519a3505ae222d3cfc5139bf940f3d)
(br 175
(pk 6 23 0x551b5dac93f709cf9509efc8ed9acbdae43b46b69d0964abeca59c33cbbcc2a4360f6ca0985b33a5da7e8ed3c8f8fda0c36c633378f27356d7)
(br 189
(pk 6 33 0x3fdfabd91cb537378f2e49e277b8ed1ad4199206bb87c03c233b186f9f0aecc0d7239ae917251d96d159f2f148907aad9e30818a94e2b0fa83494de6355b3d140f550dbf8e765aeef)
(pk 9 29 0x39f195e42a27449d5061f73a96114c1175695ec0d2d211c2ae86e8d4dd055f45afc0ce2eb73a081a67e90a4db78a51c3b0aa47a86ef69773730ebe2ec0c0d470bf65e56ece976d7422bf6f09f6423b367aed944bc89ece9ba3512ce342567dd6575123ba45b456afa8b3caa4bd7b33877449bc7644f8b6c9b0a5c586476cc6e2c36bcb9084b9f0374b91e6fd043a5eca8ed696c9b7e8154694e15227476476111f8b903512b4a0bab658c0f7ca748e55ed67a24c6a2d99e476ea5903654a769d9227753a0bba5c9f692ad20f22f5c0ee1c4edc2218b79f1b40ee57286b1b8b2f206749d729297bcf234d8ae0d39f67417a169128a2cce825a0689ded5803378ee5506cf574a70f986b584ae6ceac3ac6d926e0f41238541ad71b3031cac8edaecf613d31f10e7d6437179541a1245eccbf3f5b36339fd3dae9289ddaf871264834ce61e13a41e53b65eeb49c455840ffdd77c6bb9d41b3caa6757c0f6cafd1a06baad2f75d3ffde32b817f87d696c9b0d8376cf2bfa2e9bcfe7932e291f6c98d9e59227eb5c3facb5deb7c0f0af532aac5)))))
(br 158
(br 145
(pk 8 25 0x1c8098edbddf266bb3f94f30d1c3b6d0ec86270eeb7d244630470ed4cef75fb796a8d5d9fd7ef230a9daab82a4e80ad5eea75ecebb74111d6de219ad8d5cf8f71bafe2af6710f69234f35f3a44f5d16d4d9fb344a771557c4eb55ec221d7eb7434a72dfdc928978776c75de1dc0eceb48175eca73316de7be27f5a4056ab496ab493a138a358653bbcc6b53fa1466b4ba79c03c38ef23cf94f5a516c2e70eed98e9111bbaed8375387cf5db6f24a11a6bdad17e1d9c3a1d6ce25e463615f8d4f5166f6cd08f2a70479429e838a84443d9fc90a34a7411e6972973357cec274278e5)
(pk 9 30 0x19e798cf22d421ec43159e45ee06aeed47efaec80dcbc2aa716cf24500c28c7b310c17580d156f217a43cb0b2f74915d8185541b0a15e81f038d30c75c3b514835b3ae89c3f5088c61da8359fd5127f5e479f71e7ac798230ed62c73ef2eb0dd16447e8774046b3ca2dfd22c8bdc0c794930a558f63d1e48ba4a7271e8aaefde2ba6a01bd4145af62b1a2ec0ee06458455de3313daa97f0e83b876a5b5f18cc3b5402aeb663c89dfd5f7b4c3cf7ba174e2015580d76aebfed59e3fdec743da9abe8508938d55c0716daa16ccae850251ae9b7044e7797f37abaeabb31abed395d6c1cfb01eaccc7f528dbf01e23518b41a8a556ec96ccc657019eade38109aeaddec9d73f5f2212f88709bcc68a55db215e4a5fe44d06072145a081aff613cbd1a98642e3d3192c356b695714c68d7fa831a998a45585373f4c284f2a62ccb5d5fed71a81847663b94632981dd56b65cf62acbc88236af48061504ae3cbf8b6b41a18d682e5aa90cca6ec7f271e9d2ecffd2295ecd429dae1e9c225a0675b70c7d4df7e29af886354101ba45eeac6eb77bbfa6f4dd5f1d8d4716baa12a679211129655b0731f1))
(br 118
(br 170
(br 136
(pk 8 28 0x3c66e690e1dc22858e0357476fe95512117a5da635a39a7194a1a99fd0daedd2374ddb31d21c07832fdd2f411e6952494454fb541155141daed153b90bdd846652861fa976b79fd2d48b0d0518c90e22d749207bf0131453d48cef4a7d4dec72ed188f6623a719763b02e6f19bec8a7a060d0ec7a3637b9f7c666721723906b6630cad18c7046f8a39031e80f35a0233734a4abb4ce30beaae7d012fc0f2b0d50ac0ce94615a101e0d505c386c377e4657f0c06a7aa3fa1cfb2719c7aa6de4642d72cbda8a55618b06efdeeb5495d505ed16b7e1cc90688d551433030dad447fd522aabf860789366c76d)
(br 139
(pk 9 34 0x969cd38d544de0494b670a6318606cc0aed11834a5496cc24993fd352ff38d010772faf6d327964d9e278354c66278d649f5d1d3b321ad66077bb5bd85c0c2474dde6d05d227afca54dc0ac0b9f19abb0929aac34045f2bb9b48486a95ada77f98faa2bea6f762780d769aa1404b7949924bb0d50d6ba2fb662315da8dec6c2cdbe248fd2ec04baafd3537b3694ad6ee88c6b71405fe59216157cc71664aed319fb6d0ae9d2148a6e049ab1dfd31a8b8b4e869386a3d532b3780974881ea357f8172b32937c288d0886c9672162c22233d03569c268875d26f42938853ae2a68b3a49c1a7546a2b0303db466d3a46033d7145be5470aa97e0b54edf8dcbfdf7345b9f0eea1a9a24de7f93681bef8ea2e14a2e92945b98b59804a8937b93d4e1a29f92fe9714be7f61def2a8a513830121bd7cf5ce4dc4cfc253b1a2fc6e119ba35ccfb65e8119d097f8e0ebe403ed51fa1ab0a46ccf857848bd997e858e74bd84b4ebbb6a3fac610d44a79bdfd84a9bb0c0b9482568854586b6b0b667dbe4b789b176d146bdc0d31b888c440d14f11be9212ad2880deede3780d52e2f91b2d69ebe23b68ea03897bada06a2d6aa66a23d9937273b)
(br 141
(pk 7 28 0x5db86c188fda9dc63f722508c716320694d76a2fea89ef36cc068b12b565eeb7bba5de42468b57dc57e216f2fcc94c85835fbdc1b091bc2184c1df0de5bbee0509035170947da09bd7ee90356a8b4047dbdbba3ec9d6d1b)
(pk 9 32 0xad61d49477714b5a0a7761458eaaed5f4dcce26d7fad43b1a53c2b8a1a5a7fa353771149df92aa0845c55fa34c6306a984cc03d372ba63f7e433c9292429990d3b84914b3b8a896a2b890e1bc7b0de4f61dc30d6ed93094257f875490c0b81f0a313dd53a0935d09492d3bfd16e7c0b887868ce4f53cfbeabac0b94f0dd3baf70f604b7d71b0b9c8c868b7fa9c04924b794e435dd3e4a7ab3631eede3a6fd31bd1f49cf61ec44b0c7b5da4653b33e7fc925cf7ef0453fdd10e94f4929b812a20e7d9386329df2826f00953b977eeaeb9d84e8091a89d9b4a78cf5c0ba49235dd69ed4bb419cde128175aad063b50253761c24206d54dac351d70ad196a1289da7aff31cfad0ddaba4de22ea52bf712028c1b3b89e29924e2b52724a360e35f54e63b875ae07afc8d9c2eed4ea8969741be673841ecc07dec3a3ec929d82af8170ea914ad73ee222eb128b0350837169d08affa56a826fef08cce0cf976fd175deea863ab791a8afc4f0a06b0954a245e8bb69f9a4977a8a14debf2923035c6da1bdd5b3d773be4acca485d261c12d42503))))
(br 174
(pk 7 21 0xe7ca3cc2b078481f86a27c9b44b666f113cc535d08b9773de211bb65b21c72d8b799c9083b881e8c25039c6d993a464e21c32de06992e40e7274f71979388ca1af8f9af96992e29ec0249ef24e817bba08714430e2eaf63a06ba99cf28bc929e7fadb921bf0e932e60e8b84bdc674ce639ff53c269d719cebe4eab)
(br 106
(pk 6 16 0xd70f5f63bdc06f95b41d376a8094993565ab9013ccd71fb5f4040b94fec73f12479746abfce524be56d55e19ccf50940479746a81729195b7aa83)
(br 104
(pk 6 30 0x3503c3b91ada552101b368ed3c86b495dc24a49fa34f339e496e4180f3aeb13b661fa9a6acb6675df201b9111cf5c44357ab8f0948d817)
(br 82
(pk 7 22 0x1d6b80ccbae32ba8f33d1e5c84b5c867a6d6d71410a48c36afd4c5520629178409779cdec24d75663d8bf3ef5d049c849d798735cc81a1b2124279ebada724671f9c705fd7ab32f55b9d7c19e2bf024f55f07c9)
(pk 9 35 0xe8c2456dce8de93aa9da7a2c8dde3279d703a17bbe40637e148c564253c74a665bc526bf8e5aa1a43a11a60e6f2bf3778cb2f459e4448c740e55524f5b3733c909bd7848e7b30774f4372050d56792164e659bfd3bc2a9b25cf6cdac09440a923b419848dbf6be1665bd703dde7aff199090c064686ba8d56da0ca0c42c267759275d24120cc2476909d9e15de18af9e91b790e8832afb4fae4e0f62bf6cf41c0e84f2196191613a724af81bdd77afc401e1a8bdd761fa4e10f339a8c519752345b1c06bb84ece08849d682bda2c747e9604e873393d9e44353cb549cde21d1d73a509b7b80efc3ab69188744f2e2b30fd8aa60359f848355fe3b57754189c237621918dad3c6a850786bf8a461da642035dd13aec36b4f7688415d7d41adb6c1a39e1b7c6cc3a6b67eaed210180b9399236b4ee4518491babdc84063789c06f70769d765efaf30ba219b46bfc36dfe60f7c7663a9be8bfc0d39b02504884aed0241d5f39a3932483d9194699fa3b71833d7619fab8d848592755e4a406f9ab))))))
(br 174
(br 189
(pk 7 26 0x54bf72c7417f4765537b997fae3b5b306cad31aede7245ea236c078ac739536f8b6ab5df27a91c876407d3339b2a87769eea94e6f13a1773bdcbba6e448e359086c3ba81a4f6743606ad86c3f78e40e156ce983edebdb7cd99039cf12177114c8b9ff61bb6ef6390a970ef51979b03d6cd9d35db7c3ade5dfa8804ae787dc8e41aabc3)
(pk 9 29 0x6ad36bb89370351ae2ef0aedcbf0381aa781e1f1b3786edc4e1ba68e5f8f26e89ceb705a6adf9bf6e8d3654114709edd3d80e6c76e744b7dc56e6f0494c57a83cd3848ab8ba87f0e0200f37016c8577eb75dc64c3efce308e1e28eb4d6eef14e02e5690240d64d58070930173aacb736d7424768ca130c67c069a6e2e96e1d040d20315d57661b244eea42e20baeeabb62aeddc081ed75a5157e84a9a88846d1a1dc3ec35fada12e71ca25ed143ad9c4b7f723e4ad2423cddcc3ce3159ee36e715b7df2a2d703d77468172bccff671909328a46f303479e211b6e7d9840204b0d1bcdb32a756f73a8a2c7efaaad375bdb37f881a0ef3795f96922ef1911254c37915a985798f31622710e3c9907755720ad6e2b375da1c6b2f0094d9fb4ce4f6539bc8a453b86698874bd04d70e01f9257ca8894f443a0e53a777b504649ed4d6f7e46ddcd9b9abe0e5bff456d9581df367dca68a65fbe0ea2e7417337fdd3ba9e3c9c8ab9a2552f5b07492dfc33607039b1cc5b7cde82879f))
(pk 9 32 0x234e8a6ed3622c1b8bab9d4bd565baba3b52f7173b7f8131efc7ea30ebf8a40cab01834357f583712173e1beac488e885d8b048f909794900fc9b3a7f7b47665dbe06a5add4351146bda8c2937560dc02f9a6232e8bdafcd998871452065b8eafdd71ed419048da0b7d868a115b9cb881a9b9aee475113df3dcee8b7048775598fd57373da2cfe33d72fc6a0bafd830dc568b2fed484065542e44900bb99dd410171dd32ebb9bedd1476d708a980dcdce65c668a408ee6e7555f3f8fb483f71daee0086e1a0eb955add8e0d11c4716b53863fb8380edc05e170c9c80c1c8d446d077d9b5d8cf86d3daaca720b1cf4a751a6bb96e0041cd50d1994ff43abbafe77100cdf8938562011d8c38072f3ec008a6a8f94f3aa0b900c595acc3d730dfcc3eb6a31c8d0ce44336c322bda35f90e9c6017f0bf1a10eede62ed80698733812ddb094bb62c12201bbf75dc05cde4fb31ce781b5b3805771a8cd8cfa775ce060516fdaecad6d76fbab0df28e6fd1017af84f)))))))
(br 174
(br 72
(br 158
(pk 8 26 0x43792dbd19b66a0d7e365b8d29ff8b6a75653afd1a366f4717ef23378cb636337baf190e362867d621f72dda43664542348476a175edd6efc31bbb5a9f9c62c217526a6743f2024c141996e023b040a1f7baa0dfeef194944c556975ba46f9c7ace345a2466809013f715a455d242ce5b5361ba8fc1a750f905649da45e2cf5062703577265fb119cdb2877dd1ac37fe67db3fcc8716906ac677a9ad3ba44c7e432396c42f6d4036dfb6d9e8fd34c5a77b4867dba44dfd1dc2ef76c995dea7228703df96d5626bf79169de8e4e2d166ef1dab68a8840f0ee3b46bcf1d6c98b25a7757481274e50adf98677c435a020a424c994dd78deb49e87dc516f7152013227c7)
(br 154
(br 165
(pk 8 25 0x2c8fc6d661ce43b4df675ecb44455723eac9bc359771a5902c53a9575473f16ac3f270ae52b0a9e60815be9e5a787c3b62b9e22cc5914d8eaf68b4684901e8e3b748b586c95969dd65cbd119aab24d5185cd9f5d9d40ece07bad76d9611757b3aa9d1741853f1df3ac11151af2b48aaf6e945baa3ade072daf1b13932bd082cbcd58baa0da7b08ed0692c87657544e2ced9d57e3fe7)
(pk 9 38 0x1c42d751dad393512b873aa4405d3c73ed65138577e6f2fcd86c69389adce821d71779c77d16ca1a50517fdb21d054aefebcef0ae289cfad3ded73898141e07a0c7ff7899f835b9ab1099d6d0ddd6e05eee77f8ac83945697a77616f8fc1dd6b61a0a6ee267205a70ea9ce59524bdbd4ebb271a2293c7a5161578b651dd51b1d80f8a1f37abea0c4fcc057303e3439df0769ed916dfbaa2739e503c6889080a73f7e7e73eff2e9be3f3fefc476645755923f13d595655f103ccc7f9bf9f387e2b37a0b0dc556d3c6b2c81d15c90a83891ffd595b30716dfd7db01bad3a136f88ffe3b1145235ee8e5f265d77484b28056e18b72f0ff11cddb4e2730e8b28e44573c7a8751b0430f8ad13aed1aea82427dab0e91634f6af68acbdc99da75102adb9c4eca82ebcc13e7cd88de60f283139f875bc45ad1f85bcfd5bab4eca271bbf2acbfff11af79))
(br 146
(pk 9 32 0x1c4e415440f0147b2160c43cd25016177a1d2381eaf42efb03a2d121cb99c7eafcf779c7dc2bed75477f13e61757d0dbb309c5e81e478a15753d5a073dc72f78ef85ae5cc76bb7488a2a672b5305511fb7c7701c33d91c770a1733bd78dcdfd19b66431f7ee5b1a738202a35ee85d14540fb5139c4e255b2feb3d84767a77aba2a8303c3b834e7ce30cc5253efaba51b56751c8f65adf1d57c4e85dce055581ade4685ae4de8d237a58310d54776278a8fd4c0d7389f1c4736448e6df5ab50281e4275442ac483bace5e85b1a0e42df2bb2f69c4fb216aadf611fe5bcaa61b92af651a61d1077bf50d86f45b7d1f0db3a62d4dc09e4369c1cfdeaa2a5dfb57d161b5913ddc734769d763b65e06a6e6ff3987d4c9d90747cb9d1d778285d7dc2384f8d115687510f7c4f7510f6ab23bbdce86a171b57dcfad493c4e7e157dcfb397587b43476afb7c553a71d942e3d6f21927989f3a70ec9d446d6a3f53af79)
(br 140
(pk 0 0 0x0)
(br 134
(pk 6 20 0x8a42a653a2f34515d6b5537152f67748eafca35e44f790bada1f0f673e6d7e43450ec23314e883db19d1aef60c756a95ad56a6bf51d99b3e7109508ba99)
(br 160
(pk 7 26 0xdf53d99e873beca359eabc6cf7c6fb3df726f1ad0b8db2a34ac0f5f849b365cd9b7d140a1b5167a80bacc7683dec6cd09724eb4acc2bbbb4e2d2bfff86cda08fbee4f592c302a4a3b5ed772cdce5b71c841b3aef86c39f516b50d411d81514eb8e54535aae1f)
(br 106
(br 159
(pk 8 23 0x15eab04de3aa5edf6cbdd1597ef41d767f9b53389ef306f6797856bfea0da1c686f9c2b7545b7d4eac8b558f444e7df24b5e7cd59cf6b97737bd3ff0f889c38a3e7dc395eb6e739d98740ad99b2bdbe41abc1b64dfbf57cb8c09e38c27e41d5fa49f48079c3ebf558244e2bf5e72e6077d61b9eee8e38fc9497a86abe2b756c89d957e13dde89ee0edc659424f4dbaaee8cb8fb28449d77165ffcc4279fd98e629cdb3113e83c3b8637ffcf40f7361d7847dfab109024d5ff9975dcaf8a55e18387d01e26cc806fc6b57c0f5dd67d09558ad96db9215a1)
(pk 8 25 0x39077424769eff73996887c721de9ce17199b221f3f71388eeaa60d03c69d53733b1dce1f199094f65ef1bdaefbf09c7fbd779d3621ab3a8f54f7f485e303cde069d4eb8a35ed559109dcac6d8e06aeeab33a98e46ccb81a8d65339bdcf0de92783a863b015b476a2db2c933a9b7d1a0694e6f5fb978dcfc48cdef14e6a684b13d860e8b1989c8e757173657ca8aeea71a2c3b8d9555b9ebdb38beda6e6b4a1aea8d738ad0090c2aa49249c31996772e67d242b492f47b8e03489249eafcd9866cd26aca0d08828d7a22d980955ecafd9724eaf6ab599fd5dd5888da89163484ce3c773ddc929be7b4d14d9361677738d59574921d3c64e9ec35dc39be23e4b0c9074c85cfaa7c93db))
(pk 8 30 0x5f95e57d1e28489d7738e10cf98ff57d1736cc67be5ddaa7f957c90d9e3b50d0e577fa83166b6b09bd8369e1ddb31e6894dc6d8548f52dc110e342a21c6be4d876795dc6c579c07f938951bef289e504ce8d30ffc6c79cf0de4947bd84541e6cdc5ee275fe399ec9ab0e70c5dd67a83e23cc242ce0a358ebb89cffd3cc31744cf1129e39c95fb06af827daa67abdcd7775413c456a57639b21a51755333be5d57329d7e6f5abfd0576639395b9ca86ce6ade8f4ced99cc3a1))))))))
(br 96
(br 99
(pk 8 29 0x5fe5135357d8342ee21cdffebdccbdeab4163904db6637efdc6d9855c2b073a7aa267a0cacdde805775aaa685dbe2aab458387d5f10c9e18f5bcb76e2dd18d10ed409e7a366f7bbbd6d1c869f8f41a71223d0771495e36b867fe03bd2642e703b384fbdb31b38a6cb704de3d8b0fc1a22f8f3212227aef5121716ba1e57506d98695b1ce1e555cd1d70ca71530c3ad55f035fe0501d6e68fd4c8afcb7ce67268fd7e475771086db13a81498663fc709fbcb)
(br 90
(br 154
(pk 7 22 0x99cf883abe072ed1aca87d0f45a8329cde2125466fd721687d71c8391a540fae6c79153f0fb7921339f4664f6ef2229ce4053793739ae85e9ce42469f8aad2e2ff6511964b338a89a2abeefab35ce4f52ed9d7375bfa2685d3b908f20d32e46d7daeb63fe1a7e035f609875381e59cf880d15ca39072d363ecf488e6af9f)
(pk 9 30 0x7c9e909f2ca7aff42e1c6ccbccebb303983468278f487aa181cccffa646b07b35a085c83b1dd68d6cdc50ce9946ba17aa6331d458ac1086e41a536f3a989c8a8ea2c1bb06623ef5217a8239df61035ce29dbab57c0fc5d68e1cf2a99c87de908d8a8c43a1757c8e896881b735a83bd39b7410383466ab39fbcc3d51545b3261f247260d6f8ad4cce8a2de6215bd99ce2d1a130e0ea68b5a7aab397f56a052053b8edbe9b8add642a5d834136afb89cd4f286fca7b4429c0509456cdcdd6b6a3838acde6b9b6719f29b9eef8ea0eb50ad45bfce6d3f7947b44cbc443869f55f62f2198e90a35c56c21f95bbbdd7567fd10eecd5f227383fd4fce72178d75b294d6d1537778860b2ad22b563a8775a08e9bc451ae7330cd9dfed980de291229d1f6f29dcb74307cdf372379d04826fca5bbd32a13623baa9930c7e56d6d6ccfd0f88827f11bc1a19a98edd6ca06a25156cf71c23457e7a94e0e85c8e36069fcb))
(br 54
(br 207
(pk 9 25 0xb6bfd9a2c31b61c3b6922209e0ed5aa2b7361dacb9cdc989f7755b4e1e56b4ea2e2eae672bb94e367a1f265aaae51ca5ba62db152659df345faed573f795b888399dce9aeb397fb4e395dda72657651997f449b6cb71b338cd2c0d75b28ac8b6c45fe2d65494f56c45d61c33727511a3925152597531e52c2b573f0d50f28a0ff39f3fe1da1c13ccbb98f26d352d77a4a98f44cfd974c9e311bc2075a22b557d00a12bba6e9286abac0d5a206b88f7ab29d6c406b79d76e6fd586e58fdcca9cca36d6e735b07a985a8ea61dc4c951559375aee1ed15bc22d57aeb5bbbcfd04f4340aab115bd38b509627baacf6baedca779928b6ccc5a7db2e23cb01a8aef111d67a92a22bb3193fee28a2b110adeaad0f5b4b25e59a133f124b95bb8a34fb117373aac13d6d2d5c6d)
(pk 7 24 0x65f9a4a0f981aa0f5ad98b71dc57719a9a296e476baeea76d569610d6a99b2daeec4f06ccd3ba29e56b2b118e9c1fc261570b71e6acf99aa657efc1d6beaeee264e9cc996577ed89e39c2364cc922dfb0a9bfc4d1744263d238713bf5dcebca84b5c13c3bb9d255581ed3a28d86a9368b9b6696c72a09b7c7cf2ff24f627aad1ab6c286be4565ba22ab54040d3f))
(pk 7 25 0x1bbdcdeca71e61bb6738d2fd94e3cf7c02f35b9d10ade10a834bf46d59ccfcb7c723bca0b9c09e74f571b7cdeeb7b83ab40b2c7b346f068c41dfebf6fa589c02e2ab17e4d352d5fd39fe0f948d41035c5fea6bf4b21133d2a73158cc8175afdc5b365c703add5c6384267efa5337cda286f28b43a8b88e91))))
(br 90
(br 192
(br 159
(br 140
(pk 3 4 0x3d57d2d0bcd)
(br 135
(pk 7 24 0x558ab47393788c957b7fa27da5521f166773158d9c4384506694f7c7496f5ceb4627ad0505df5d6af6e72becc743ba361df740957c567aabca71a2710815ae54498e24dbe8438c94f4fb215aeb071b42ea237)
(br 243
(pk 6 14 0x1d9a6207a98ad795c4b77153d9836570126d581d08b5965a137a2c1c6d4dd6e302b02103c5ca353544993742e8bb2a9a5bacde0d)
(pk 9 30 0x3bb67aeb68d6bb4d79ae2b5f2076cf4f16b916eb6acd9b8899581a55a100d9a3622627ad0535caad3d4c0d5590e53289d11255b4dfae8b073d15ff8572cf6c56dd75da3b5d66f3fe6a7718e55139730362e0b43db81e869cb9a2a242da48d71aab4157dc5ee8c5c62c8bd1038342ee510c1d098373079bed16a341dd692a2d17378d83baad17494de0ed6917345b7d1c26ff6bcd0a7a6b8ad55bacdf2ca237940780f39a4eccab42379c836c084e5c9b4f52f3e5caa59111adfe0e09bd03d1a223ad9cd73306c42f64db30709f6e45ab53712ae58872f5043be0e7a23bf5164c459b55f45cafb11c49d58b02b40d0745ff9174d0eeaf99dcee3ccaba62107912e20ec4f96ca03f66fa1138b7d451a36b68692a2d2eddbc2e2e8ed9786ceaf68a35bac0d3937ba86c88b7dd22bfd9b40d1dca5f2dce3d53ab06dceb64a2d39df21f16225302cf302524f5dae76265f451c53074503d6ca66d0d417fb9b9d451c13cde728d57dbe73b714e2cf41d056e726ff90362e5583e5edc99ee78ed2ca2d0d1ac6d6dce22a28ba10b31315828981cb01))))
(pk 9 37 0x1c459b5c92ecc56717cb954669aef3fa0ab5d5cebd99dccb76921d78d99e0135fc54c66abca4daf95e74221dea738d11f8abe1d6e1688fc6da687ca7759378d558624c5702bdb4f2181a44abb71d739cece2987736667d75778333606bbd9e53a35d27d0f2c0354d254175ba4df6ca70a6e35f6f28d8e8896ed2af9cedc4dafabdf1c52d12437496515d51aafdb338eadcb66dcc3e4b7375b899c3d24d7449de1c56c51623a2e135c6becf2954de9aafb3cc4455e06a2d563aea849a8a71d9b9d1a5be6420e6f702bd99d163aa6e411af2123baa2567a2c1cc6880ec4de09e053f40d578981ca02e10fa352c9756e7338ce844690ad4b65339b0db2aad5ea61f610d26757d9b544ac2b1677686cdeb4adb7d165521469caac56c28b96545cebb66bd22e338281acf45535b9f87ae6e74145ad55badd245f16110aaac09ce98e62455f58a16f1af14f76809fd5cf443ea8b8bd8d28b89151c386ccdb31d414fc2ab7deabeea815ce683ed12bd6cdc47a756e82f6902e75a050693))
(br 216
(br 140
(pk 5 18 0xac6fcb7d6eef0341dc6c1589e8493001b553ba75b6bf6539f3456d0d19)
(br 105
(br 124
(pk 5 21 0xea3a6bc35835a9b85ad9b53bbacb9785c8df90f6e7612dedb3cf9d39fe646fa2af2b3)
(br 134
(pk 7 23 0x3da42eb560153512d6b8766d57b7d5f0eeeaa25646a4f16f1612daacc57f919b5c56d618dbba1e62f0436c2e28baee9303da089bcbe5c584692ddc444f589e49e8b64a0baad43dcb38a9adcf21a4f4c8f3ce1b3d5bbabac234dbe41ef2595710f6e961ab)
(pk 9 36 0x1e4715b795aea9db812baf61ed172155a2917573d796fad92afba474ff72b7197a04e4aa3aa6b7218b12ebfbcc1ef96fcc8aa70c9804aa84b9d6a094e2b4522ea494ecda4272bbae2c9ab4ee99f035e81f22cf7fb9c0db5398f2f6342d2bd79e88172d3d05768e79c5653a340161299e47467bc964768a57998d7c9457ab6ab5a42bb4593de8ecace7de74c1739b156e28b5ba35ce828a06b0bd78d5e1bef217342576959950aa6d6e8790b5c666248ef37605d56f9ea28ec5b6cff469f47689e069ffd5162b813ccf945dc51a7d5da54acc3487c236dcd8a95b092c55de539e6bc2d7cff8ec856d857743e1a6354afb50e0ebcba56d5f3d4586e7246db92cf7a83b5b56df75b9b7a883ae640badd26ce50f398fa2cdea25af51d5ec5cea847674c5578d75132f04af71a423b0e39c251df0e5e54bc1a07d1b1742ec3c42b06d0e5439c5de504b5d28d071bef1c9ef26fb78d237fbd1640b3d0ba9a34546dd2756fab1bd154e2df8a294e8d5307072e6d6acb2616d78ebbd7b73a0909e4fcb92c557b8d4ddd45a37fb459bcf41ddc9ff64f034a70ac5d9b4ae1f57c3495999)))
(br 98
(pk 7 23 0xaf98a9a1a1bba42385de36af41212be1c7ef290f5af7399cde0e45795346aa1e7e8fdff52584413cb9a97e5537f8da657ec13eed0d61b74f458ed7a710e213e126f57de4987ef89318bd80443013d47c379c54e4d8eafb3cfb1adce3686ad88816251e87bd4995)
(pk 9 28 0x63d3648c8aa2cb62ac8fec75be53326cfdb386bef3bcbbb5f7b16b925c831c46ffcea3487c56afadcc439c467ddd964d0d0d8774373c9021be75a9cabc7a962bc4720d159b5f28e46925991ef5039596dc43f8e0f90568acaaef116fd58deaf2aba83bbd1be2e7140ba4afab69ce2e4a7617307399b3af78a93076b40d415b8eb9c8bf5157556afe9bc0a6125d5c944b7a349c728c8f71cca6c8907b7f27eca71d37d00ad1106a8d81594641e841dc06969e41ef681f67c5d0bf14946b02b2b0ad839946922f1622734951921711963cadd0b99d8ee9115b1e4772eac1dd6574902c7362eeb8a349aad15859454a7638728a2ac7ab1ad6a8ed1f60d434ab22c2e922b1d044414226c74c5ca32f4d78b6d4ca008dacc3847ade9c5ae07bac45ca34abeb7b60edca5a64ac653262b7155b072aa290bbdbe8d339b2bbaadba505ccfb45c0d57abf0099559854d724ace6d5e5be21a4b78e06cb33c321c14c716991f01a4bb726215b45ab3343))))
(br 116
(br 276
(pk 8 25 0x309aedbbc1c5a72ab03e49f4abbb5ccc959153f6c5843e04926cda8e45013ffd84c43e8f775fd1fe5735d5fedde3f7ffcd7759b4f4ef110d76d648b963f7faeb3097a5d9f33696708690f835f303475cec2b97bb4c24c8d7d9a1fe368ab9ccecdad75da591e5cd71959a2f287ff62744358690fbfcc8b2039ad56c96792c69759bfa1acc972f77424acfb9a109900ff8281179af33b9d0b8ecca32e772539654534845962262a3ccb0ce386bdcb98a2ef9515a5a7b9c5a6baf5dac72119b60020bb3)
(br 124
(pk 6 23 0x151dab4558589e009779ab6b4e5745937296e1e4d5663cc24bbab21a4ca8796bd201ff013446b2da65f21f)
(br 187
(pk 7 22 0x31ed2e653d257ba89578cae5cb2ff53b6c921459fd7c8710de442f42d0922dab04f42ee70eedac239b3e07ef2aed87c8d5b216142eb3eefe62a29ae5d6965ce2affbba53a3984b978baad0f263e597f74476a24a3b91d212cb2f7555a0877bd0b94e03f3b629d6ffa73012b096dff67c0920d0125cbfdde545db56fdb9dae67071d0347690bd0127f63b49cd)
(br 61
(pk 8 27 0x651d232c533b9a99083f553abc5b82a20efb75fec83fd77876cbde45380229e1707ce61a3906884bc9de4d8ecf3d1e728d6199915510017ed887e2e2191cf5b375bc673f35be4267035162a0e7f8ed0703c84ab9606ba8ca1e1f1598bc800bf6e479a2443b0728915c6960dd1c475b4322ffd11f98f60c6b2f0dc890cf462bb80206a0a344dce538372291435777206d79a639ef086aed84b477c90d0b9dc028782219b98ad9876336cde307b642805df67cfdaacabffcf08a686e85e25638a7ff4721e6e5eeeb3eb6bfd5665cfec53c70fbba11de7981c8a7a790722189119a6c24bbbfd137388af516f68cad9083b9dcb1c23c5e61da35837f60cdc32fd8fad)
(pk 8 34 0xab3d3a87fd59079aeffb3ecd53434fdd7a1e2b791929c33c70e4ffdbc931e572e33fd12c39508b1ce6cf8e5171c997a36ac47538f2f9151929d0b8d7171cabc6b15530774d1fdbfa13004878ac6b4b5b09e2694b1386c50691ad56febfd44977773c3b3f717559e588f9f681e6fcad9cb06d7794993c0834ee872e7e5c2d63fc6e4309e3ef9cbb9ecabb3e0728d9bb5d8f0919b35520c13c0d3b65e82e63a9de28f984a2494e55c2e7fddd1f2723ed0bddd3b224c027f9e4f52f3d719095713534c34ab65c2e5ccbc0200ff4f946888279fb5dd8b9f23bab5b39a9c9a8690cfed9f217f2e3b7c94f1e79d8f83048fe8ed33e595b0050f218d62199785d0d0edcfbb8b2cf7ec7d6835cd0d779fd8cccec773a6914f5da763ca131e88849af3c869580dbba511a5fe878762bffe34d9f16d5e5)))))
(br 228
(br 60
(pk 8 24 0x7a62d9b3c6b531dab7fe7fd5aeec7315edcd1a674583a2aed2accdb31ecd5a6cd4cceab45e50f576ad3798a69506b7acb443b434aad0f265b0d908fd35e8381dfe06b1dd51a740f13ef09bd1da6e5399d6c84450f73bacdb66c72aba505d4c76f310347f6e4546876e53aa3876dbb259e11c3ba476af0efa81e2bacd6075b738fc1a3d2eeabb6eb778381a6729dd23b4ff8d2ad5ccbd45ac488de0963cb)
(pk 9 27 0x151d4d248ed5f19b666f2180a54095a3377955fd1d9bccee71ea175b676e1c870685a0687b50aa12e7af06d6adcceaf57c864436806083b5e8ab66c45a3d474db6212cf5b2c06a5e39340aacc15c258e3b7281d0e7a65c456ba5d61596d2cf46d76ad4732a1ddc8bad4fc1ffc99d71812eb325ff8451a62674ee81aff02c0246e39361e40317234c1f5414ddae00571813945bca35f29faf52eee6b8f4ab13d3b94f0022cd920e4bb973132e4b5cb9fa5a713c358706ffe6a1e212ccd7c91ae6b2a150ef167a7fabd2d168d314736667bd212e39a2a0e56638acceff57a9815f6011b32b45b1cce0db4eed0d6d98ac3bb24cba2c56dab4d9a1eb974b7f930ec6c4cdeb6135a21e78b75c35a2d0856ff4590952ddb47e16db9a5b8df7d5867eba3438ea091db32b5a2a9a8b9cf4d79a24f4dff57cd9e38749a59da6b85382495af68b3edc0a899dcece3116ba1eca75ff7a5adb9971cca663d6204f9634ddd))
(br 240
(pk 9 28 0x6ad0dd249124c4546dcc1dd6cda470f2077fa389ad748cc5a5445cf6e8a2688eb6127d748cc47d99148971c5cc47ddaa498d1feb728b4425e6dc44c44d3fee90359b4798ba015a959a2ab8629a8e0f0368eaf791e58a240d198eda62695981e0ae929c0d45d950c4028e06909ca29fa621f3211ceb98f39c6539bc0d19ba4555f058e11f5c2aad63a340d7f90eded8456e9067d6cc75940d739880d42e901b04b726c7455a8450e59348e235f25a69f86236ef156481e1f5da59469094c3ad9ffed5aca358b79c62a6210e3aabcc5e7068a069eb6c60edf48deb666034a8a7b30f99d72de38478daf8af2d748cf5cc45479a6bb6ac75d729ad260ccf27fc24cec72124d56b455d23bb7019a0ba54d1a9cbb4fae5bc73581b60106dbbbfe2d5ed5c3b46931044ed95d28d75d587c3b49935f315932c7e3a93a3fb)
(br 158
(pk 7 24 0x981ab77a923236456ef68443a08c634bd8f8f200853073590869fdb25562a6b990d67ab4909faab0db0fca2d21e0083487b9faccce755be3989e4cca00d403fb1b04f65135b37fcf980486675a7a8d4d1ed35a35459bf59ecda7d08baabd4c0d0733b1c66cf151b4359e908a843358b315cbae2dff525923b4ab1f0ed26eb30d3774236a3f)
(pk 9 33 0x5606a1eef5ddce21aedca336cc46ad5302f20e88f178d159a2b8f966cf13639ca6e82af0742efe803dba38256aaf5713020a3b6f9ae0d5dd3fd360129227771eb2e7fa351606ecc663d0db9de5cd096e1b73475dac76cce5774c1ff95235fe06a6db14f4272ad013cea2a35a732e572b30fadb067a4272cda4038e643a1bc1875cadc33fe055a937290c88076ccac598e9eeb8ed5da2632c42395d310f7f933f1b37567f395e3d578cc6c843066bcb057b5247b0fe6750e8b39c68f4a81c8876b1324690a99d715ef2ef165eb3874f71cc70739068475a46875b234c81ac7b70fd6bac8d6c95b4ceef5b8a8ceac2deb8ca358f955647a6739eabdd68ae97781a3315754d0a9e9d26eba9869263f0d6ea6f77b1d5a6aada49e1f06a8987a6b5922c3c46880dab46b648b384a2bac0f5b3d5dd198fc54f98045aab26424c959a9869fffd944e717638eb7d6e0689aad6b5f)))))))
(br 135
(pk 8 32 0x189e4ca64eb6b9c374350b84c264e42b68fdf285eee84fdde5fd5cb9fdea3b2ee951fdef53ba4cb6a7304f88e2560da79bf1dc05775aaafa19012af94923f5abd0f3776096aabe4455c06d956ae1da64336e27a1e35f16ccfd1fa4957d6abe4a75ababfd6d2bcb1af5f13402924cb6a99ccbf2e76cd8845170a9ee938895fcbc4e3ce1596318153ad427047e0082b94d8147b9774f2e78afd0d7cad814a71b11a27b80ecbbe65ea22369605bbb3465e2a2679e932d989ef37e19e11fdca547e28dfb288cd32893c98fc57aa1328f13b176e532653697fb)
(br 99
(pk 8 35 0xacc4f4c2b684d27fecc4fef7b8fd95ff70e3d2b493941fb47210ec58e72f73273151b27115cdd5fd7554dfee2f718d7ff76c13e72ecabba1a8d7b9d867660549f256af7492d995c4e58142761113f16d5c879355a5aee3b9a028db6653ad9086ce5ef7eca3296b526a34896d0dc6b12dc110ce57f8e1b4d13e6614d3f00415bf2a9ae444c09f0130f1314340b44a7263b6ca174945d2ca1ad3d16ff6ba999dce428d2028ec7558a7e682ea934d977cf2b88ad96f28f5c62e3d3f2ad9549716789fbce32cc683)
(br 63
(pk 8 26 0x9b95fa0b1dce6a8342ebba983b995c7ef2b6bbc0e66368ab60d99cb150af35c488eb37f613b53fdcc1d4dc689175177a925dd2a96c4f3d627f8accfd74242341ad501dfbfe8ecf4aaac6f298e64804445b935b54587893728d84e084f99351595ceabea13db1e556af9d66a89177509ab84987fde713d2a3ca69ac7915e6fffec26eaca0a320ad9f13bdc6caf2f9f0ac845514ea1d6ae273a38c5e42b00845d5c40afd95e59d688a714f1777badc4762177fb88f0b87738d5b1d0455795aab51edf8d9f32c3a4e4c7a7e3157c7ec7393301)
(pk 8 23 0x31c26f3c4836c7e9a3ca3814e21c6ca70ccc488338d09c8da84688375b84de4c23313a2e322afdb2889d31bf234c415f535e6e50fc1463c45fc69e5f5dec4f056781d54c3cc768a2afd8d931ea6d58f29b2caf9849da81336b77e224e7307715ba22af2a2e6155cd492f91f936893589ec24cbf055a89c7ec998aac0e4e869a7ab91a008c73c3c93bf7c4434dca158564cc9ab3618d7ed82b7c931ac13c6715a8e15b2bb282d9f1899014c9c2ab212b971bc98689462e272af29936c3664c27f0126bf66213e2eb2f9f32afcbf278e09)))))))
(br 180
(br 96
(br 134
(br 121
(pk 8 26 0x396e45fedb81ef751583eae773481d87d682569b9d41f85793d749ae6d5f039f63744b710d6e1d68f28246f74a75ed15d6e95173d99448102e1ddfb33a9a08da6e7ad9ba6fc3b03a34dd97ba505957e57309667d9fde68b38144950af66065b11a8a9156f1e9cef32ce6219b1d330f69a5adab4a7765e2e94ed9af69b9bdce828a85ca5cc06fe01ba856fc3bccf27f0eee71b3526c5ff58a538b56a758194ef47907ef47)
(br 111
(pk 9 29 0x55bd4b8edcdd512edd0c6faf6b8555a0701a19839bbaca4c3d7379e6d8aea9d4db3378ae068ae679fe5c2bce5b6183f5ac37c15b08129ae87338078300e9ba5d68925bef95e5a46f44be7778994e8e1e5bca76cdf43231dc07b6968aa5d20dfb5ddbe09eeb6cd0092c0cf2e929239eac9f0a44ac243a22d1fd7b5d30b794e4e3778f798aca71ea37f109fd1e4f6bafe23522aaf01e1cae74f6a2bf6bc37152923a981713ba1ad7278864d77086fb10e01a5c09ec6041f6b597789405c05d12dde8900cdceab78f694db483413ecfa462a7ae4f3784e3ae8b686aea97233e9cfbd00942d60029a40bbad66f4ded42cd04cea64d20310eee2ac9576595d65c84a10f7d5f252922a3827817572ba475388efe2195d02e52570ed9b0676fc16958773451503c48a656fa07c910d0b2c3af2a0cbf3eeccb606574507124de8890e526f5b2240db3420180f33e8cf27a3da653a0cc19d017bbe1826815fb667953579be8e5)
(pk 8 35 0xdf176a055c0c0ba094a1709ddd168952c8d9796df8cbeeecb85a6f278332f37fc86fbfb51d9bf37017fea7721737e185b42b54dbea72d94e47738ed04068056a5bb7bec79294b73a013d41748ab0a7760c8ce8f6bc03a2e63685759ae2d0ea90e0300e988621a3578a8127e658074196a362bb310cfa4253f79f2f20188c870436bacb40f7a424aec2549209f0a65e4744e6b646427d2991818072c1dca9b373ef6f1124a5b3451329dbe82075a7ed5cfb7399c432ea6ea0caf7aef03bea99be46066fbfca7f)))
(br 146
(br 118
(pk 8 22 0xd77bd10f63abe24e6fc8ba5c75e6a66f75838de0c03de99ce8a702a921ea3ae82c7cf3fa5d749cbbd0ae7d093bf5d0f0975277a4f6151423d198175725ae550f508875caafaef3aafff70a5ee0a123da2679f6987d8960df23a8a848106e6cfb6bc81cbf3a4363875f6078adf1e699de54ef511b541fb8857b33a2c3ba99e5fe52c207b68a86d467b9a7871ef50e77d1687b79775a60cb5fb43f355f2074610c16081a5f76a232a0611db434812ff5da1dc9069878b36103c5297e781c8e990a833310d7e9e7c9d7ba8a822ea1253b1c9cb8f3ccfb0740837fbbc8cfb02ef20a330da3643748aecc0e793d23125cc0ba50b9d84a60687cb)
(br 98
(pk 6 27 0x3fbfc21bb1c6c76cbdfd75a6ee72aa177bb9be47ade1dd045ff5730ee85c6cfe8e8780343cdf851a2c55de5a79)
(br 113
(pk 8 22 0x1f28dd40f6badc6f723082bec6f7bf239c28a019530a18cc7f5d1e4dfde610e3d61a48df6d08174be949e476fc6fbefb86f01bad69259719bbd9e46368076a8756eb4bab06e957bfaf745bdd1563b0ecc3ebf97ae90a051fb2e213330c72e0fef72497e86471e40a063780fdc7dafb259eeb58ee5875beeab765eeb7f4926128070ba5b0642eafa5d793765eeb60df2fe8e8700dde667cd74df57a196ed99cbbdbe7957badfd1d4ee6f7d8751d5cd9afccbabcbfaf91bbc65d7e1d140e5474031fbd1e7f632e3699e506762ccc3879970fdf47dafcb5a3d578a5180c662372ef7f)
(pk 9 35 0x2dc79a5c7481bf593caa1c3a8dfd7b92c3b6e10cb0e5542ddc520ff25b96b2e53b501de48c6e5bc1638a81c3f41b7617a2bf78d9bcc52ddc87ab52fc0a1edcfb030ebf8ec2310d6dba9c423786eb7357861819497ef2c2ff2bdba15bc0294f6e8a9b9c91abc77a445a08ec54af9bb7019f2f484b84812fc7706077d94efe82ecbf7779fdd63cb974abdcd1c43308fa0ee6703c6d5302ab8e9f6f74594eaf1bfbcef5a364dde455b3bfdf08687bdd49bcaa7f63b6615c05c67efcaaf73f81b980a8df221e06d98ea5be8fa52409fc8646557540b9bdf27cfb8edcdd36a077bff984e4fed9be4df038a5be4801948376f60ca7575dc57d9dfbe4122194f8645cf118ee1bc1f2337ba6fd5c53fc9fc428dd8321815fd75be61296bd0cbbe5f4a9f2d9f782377b06ae3ebd15cfc574364bdd77bf22ff40bb0de410d0b094467ed577ab96aecc7d9dd3fbe60110f3e70df59eaf072ff5cdf573e4e985197e862b87c0f578ea12669294b5838ba1dd9eef35ac6d30fecf9018aecc7c87331f5f3ee30bd678e91bbca5b37f1eb3c1be391a1e0e0503dddd674fb977432d5d67d81cbaef5))))
(br 118
(pk 9 31 0x3246611f348180503c3411b0c32b7ea20d0a36f407e6903e121e849a4a2c02481a8bf55ed3d16f72121c349b215342516d3c45ee0e1a50a3f6bd97ab580e5692538bae03eba91fa03a9bfc93c661254bd09d7ef0d96da2b561908883e7ee0379035bd2361aee7eae5c1c24a122141c24f5589e7973bc07220e14aaf60364b0c82c37e88e9809b8c248fd59212b854b33dc067ea17fc77d7b4f4161a93dde5f47ebfd6d1fa032db529b62bf248dd717e3adf4935e85ff2bbcc863cd10ee1946123ea321018aecc0e3d0302589ea25a2cd0169e84bda8a1dd5e42ef159e54c02abc5654f28cc3b7768561d5a463cc26831ffee7a0e43512ed337bae75b35f4c9e734a127d73b95064282b6e7874a7083cc577849224ada980ccb8b38785980a5ba246068697b88abf5d718f6ba6bad290b38d5018f2eb6a928483949879d5cf2feed00c1ddecf7cae323b539b662ccb5f4e46d003234288e8bdc66848496cca8232a9243ba12869092a0d6d4250ffd948d908e6ff1c232daf366375d220dfe663dc70cc3b951ae0d07427f948a85d0e7961506e743d4c851bee1bc301cb)
(pk 9 35 0x65dced7030343b8151475dea6af0719872e472181dc03c77d07f939f3c8c6cb5cda77ae7e221b8840d772d5972bca96d3975241666bb49d59dc10d7a2d69524d6d980e126b9ae856c1ded25d0bb89e237e9d5e82a336bfbff914848f0f0f85d5a94de9e5fd117f1fd6cf48c0e4206bdab63fa34eeb4d7e7819836be491fc79ea0e0ee078b3524553bb13d093f3dfaacf019d58790fb491be8f273ea48d6f9c4ded87cf4fe6f232d8702f1a22ade33e4f652478e7f55d2d47763aeecf0fd7c7b6e075b1db66225ada55e476b9b10f06adcafeb419d43baf5f9fd6e366f0dd4e2ba3dbd73c52373da13ca606fe7ea127ca387bd4762aff00c27bec5379018a8ec8e356e29bd5a520d3742e6f0f8fea48c078e575cea7006d77391ca74253846142e8d7b512b4b1dfdd29255d5b91c3c1aed4382db5627812bbbad0b83abae96494e7ea0ed8b5073cc69b0a4063fc2effb500ed2467f7a9d79eb65391088b509e1de78dafe1cb51))))
(br 90
(br 118
(br 134
(pk 8 23 0xdf190300e12deae3a2ba9d98115f3c5592bba5663a95fa4a700dc881ab8da347455dedfae0afa50c3dc1b93ca5de3253abab278ae08961a4f406aff22b8380c0f02e520195b0b2508ea3a75e941d7d9904030faf68367ab85acf665671704206de49519f605c23039b8ccc1f50a613cf614f031519aa92e49007d50dde2175b67279b1491a2249d6f8ed9794f0946a871096f66321765804aa63300205ffa292101807ae670ebc8072d6c764251bda448933a2d4bb7ca741648e9553bad83bfaf56896de110775bcfdf3d8009d00e171126d51bceca710faad57eee74d1)
(pk 8 29 0x3fde80c3b99d162ea12ef21275037206a350af5015da8b416ba89514e8babe1b9181ab6969bc44797a61eb5caa254df4a4853a5dd090e1fa0664f22123a425bdde8247ae027955b43d5f03027c5d76f335ca656a2b496ab95da7d4583ada79cf03a35047f609063688c836bfce5cca75b59e05c0f0720615f26c3f6afdb111d15d70a9cada1c64cc0dad7b6bda9b3cce5b7a2a463a220e799673164ca9b59e07ae302e226bad39421dacd2ceffb8125a977bda2f90a96ebae4253a2ee953116eab9ec3745c44b52d0acf4546eb81aeb6c73b6862aa20310af65a2aa2e046682d72977a5ada33a4b43bff322991b9db753906707fe52ef0661658ae3eccff731ca3510250f57d6d3d11dba0c19eb81a3a10b90357c1c64832cfab6e1))
(br 134
(br 121
(pk 9 26 0x219fa5acd169ddd547414ee05c6c76fe924b78127d9fc3c8970196b0ff9b4d67a024a5de033d19efacc49f7b804bddb7e4848af092487b8bda872e08e7ebfa038040f6cdb00b66bd8afca2e2d66a4b0adad7b54ef3ba024d93c55dacd2c86c4f66d2c9f85b34d2a0c6bad51d373d23195b2834249275c0c84959f3008467ed534a155c8490bb0dab5c3dabe6f5064c4255c75481d7727bf42b3f457e4c2e717201e90b75776b31d1977c256eda3f683133aa9c8060909019fdb3c4fb5466d4b3d19ad824857d664b7d76b30a81b08064d6d2deced541bf75d00cd98252c648e7a1dc79e703dec79e4f02a075d297278771d4603f58b81cd8d9c036c6ccebaaf6409ea2889030e823cb780b931da77fe8f2416f29d6c0e7a8c7724917158e87700952cf44bd4cb7b6473f66c889606572390c82756f373fa7ee012dc8e121df51373b01289a29b3ef33a83151d2394cd9983b0ba977b4aa1dd3bad29b8f7fa8b454145ca5fd694dd6c2b6a094bbdcdb3018ac1dd8b0757c4e8853abac18ed6e6f2592edc0ce4f7f4dd681253412977badcc8d2d0221903d55f0f777)
(br 98
(pk 5 16 0x2170f68c8b2f7491d6d61738db7d04a73818b8462564f)
(br 133
(pk 6 23 0xf447aaf4cee742e468b902076aa4b3c7b14eaa475165743dcb3af794d1c6c960364b66b6aeed77910b9fdea066f23b9c6caea173a2aa9c974ba2d0569ae2927cd5f)
(br 115
(pk 8 23 0x117018076d01c5d2c3b306876a88fdadf1d5a0188e2e8a02500d171a45ace10f8ba191a58ea91bc81bb864f51247758a88f14770076d1ec5b549aeb48e0219b6632eb44941a125a324667034294877a63f975a2dab40c812374abe562ee863b00e58ad6a7ab2794baca774abf6c7cc243abfb29e86fe902b78b8771d8ac2d5662b343b629f7716cb1dea086a43859818ca5adb66566bba83c21f23d8ae124b7d0eeb65b806f43b91248cfac191c4bc75be2b34250d68a5d4de1dd6e67cfeddca7748dcf914da7bf2bb5922b3f7b3224ad29b404a7f7061d8e5d97ba48e231ec85ce806aebbabf008860ddbe751760d0aaf9e9b)
(pk 8 29 0x5aaa81e1769794be1720f38e806868b94e10d4e3a1dde739e5de4285ca74dc745ed4e1c99f339f626bbacf95a98662efa017828b29de87505978aa98cdde2b1dcb5512812b53db6037c9f6798ba28a87719158df85dee75b3e6c9e45d598ad7419378041091b7dabf75d3e54e6b885125206322a8a0eb6566a0c568056e8600cfd20512e729e2e5662acf506aebbd6d00bd2bb2c7453865f640a014560c425b40287ae3b10cb33917a0ca6428c99f3a159e54c8d12429e8c332c0b94ad5128b687830d689260f7caedb818b3f09260189bd2255b94adb7f9d683b21b6797380dc9ec18ea25bbf52bb0a530dc67b5dca4563b2180dfaa6f5a37f3bac776e40a6e1dd84e73a8a8b74b9917538a7df35c7b5aa0141471b)))))
(br 202
(pk 2 1 0x467d)
(br 98
(pk 3 3 0x2340a87e1)
(br 115
(pk 6 23 0xf2ff19ccd69195b16bd0742909840c8ee92916f503659c94e538b8fa562d56ab9174605)
(br 100
(pk 7 20 0x5abe88c3d7d6f15c6d395740f2bbefcda9f2d98f67cfed920359f0f21ecbf51198e5abcbf6217a53cfea3fa3c1118b3a49d41b5e454af87c0cf97aa4c6801f53d19b52b8f43b460d6ba1ecfc22332ee7b6cd68b4f55fdf26077e8060e095bada83)
(br 125
(pk 5 18 0x6f43d9e7ae703c983d37f5260a2b8f67e9d708fdccb71577abefb00ed41c6c2aa75b)
(br 214
(pk 5 19 0x3d216d9b153d2381a1f2301a32c2fe53cb1eaa8f414670e75426cf5cf23eb973)
(br 146
(br 124
(pk 8 26 0x158fc1c746ca742e5a9d43f026f3923733fbd4dd2d646a83733a00c69425ad7c6f3d0680d75ff15c0d65cb75207d5d770255f3384c39e4b5a37bc09ef2219ce06b454e70925bb08aef521a771d0347c81b418ee574dc7f85c1ddbc06da91cb5e708e720ebdf5c261ff7a37d7c624aee2ea2c86823b7377af71a0f609eaeb9c0f23a9bc8e75ede548cb9fff2c27f0ee8b32fa3ad0b925195b9279f47485bca7575748e37ae4244206cf35e2d1239671f91c0f00e9bfc745751a3b813d6a980de403c7730771594e473cc511add854875cd4fbc1dc8d793621b3e04f2bb3)
(br 86
(pk 7 24 0x72f22d3799777b9caa7da2de919656e4265be34a512a775aa8a72434ddfd204b4397031687733a8cbaab540f205dee67cf396b1a7da146e0809a0c1b9d0071bd20f2b4e5d2eb736ba6f1a87a155f7cbab0a5a396a0f6e41a5a96e9060efe818b66eeb2c91ccbb99ca831d85c36a7)
(pk 9 32 0x30b0d3237aaf90c75fecf64a2d128a522ac7737791af266d0e1e466365877bcc6b0ecc46c2665b839f9f2033fb2cce9ba1065cfa83955ceef01d8fd5ccf2906e7f92357d37217d96e79730eee74714de4049d2050514961c8b768ab99b0a785e9847b733e8f7bc542b21b664652f618d0300d54d9a14dce642466f4ddf63d85c7a8e52e71b7f29b425e7bbd851b1c816f2bbd4aa01955e56a9d6fb59ecf9af83adc1a613f8e90296b52485150b91bb31eb6654a48def0ed7d37027bc9f21cd9b795f06873bdf91b0da0e03235aa124bb6cf6e4a6450124232eafaef45af63da6c90faee878a8ee46818385a81dba2af63b7794be9919650116621a0d770e8f8070f1f8a838767f7cb9de80a830daa68b9e6ce34b76cecf99817b5d003aeecc93c2d60d027807040d59ef9c6781f5d738cb9edfe7381e7d752921261e0497e5cb567b9eca76e1f1dc1761f0104779236cdcf9f41cb07766073674edca4dad05d0796754649e557f8975dd0b8d9e8ab2436a6eb76cd97)))
(pk 8 30 0x16e5ad3237d075dc6cb56395d3a0eec7a68b5ddfc3db9cce3b055bdd63a3b3ec1a8798e6633a13a81a30e942fe215fc777a2357297909f83ba3853b5750ee46fe5773bc88db50b51a1b91ed48de939f01f57f506afa9076d438de63f5539af843f100ad213cbad3712ef74a5dbd848ed41c8f6cc75b3d1176b013ec8c0d29c1cf24247b716a2ab76e53c84f219edf9cfb4dd69402e94129cfed736234d88c1ccc0685034a7ff967c91c5f5dc3e3f7794b6646d71b05))))))))))
(br 146
(br 118
(br 111
(pk 9 30 0x757779220c56c4f67b081ef45353ee35c1edabb58628f589123bdea23d52f4633a11eba40c12f7b2c0e662ff243ba9bbca8c992cf5b4297049d79778a992644ee8d29ce903f20093af2464206b983997d75743c9e85d2a75dfd50c91b103bfcbf55f61e5c0cc9151e5c0696669061dfe8f5bd44158495ac0d4b43cb24b3d1f77f9243eed2fc56daeb10d492e830861e8e64f14e967901aba72f748333dbcec07cc9ea5c76576eeb063ac701a83e91eb3c5609e21e42ef26d3f9721cf324a824fedb5774775e33d0874f26f3960e247bcc0d1d8f6999e8c6256027bdea80df40e21dddfd04f3ed20dd2a20b8491fd792921378177bae929c66467da5866bd8e19ef31019971551d982d60993ebc7585ee91a12bf972254fd6b072e56ae8243a53f545dc65845609625f90c3b64f09e73f71e72433b30a75dc7438f5cb1c0d3ff9834a3308ac8ca68307b79b54330edaaef5c49574c5b329036e04a0dc0e86e6906eb03577467c0794b19fbba579eb2e233b306460b9771e4cad2f7292357b664b65dbcbba5baa0629eb54cb91817506af29dd53780d094af467d5cef0e99483226ed7b9194a9781d14cdb36495d6aa8363a580fa447446d)
(br 109
(pk 8 30 0x511b8124374d2c85769a7974a6ce2befb77494079503a72e749636af4081a13dbc83bdc5d15df0daefde27b21bd1f5fcbabed9a4a593eff909d451743af54187612ef1654a49233e4e5c8646ae3390c33ee33a31743777fec2bd26f9eada33039572c71fcb86cc9e43719a4aef749d8d1c8183aaf06e2b0e46c5ff2e3cb7bdd154b1e4140e06727ac77da418f77db1dceb69029060577b9f0ee4253b6653c0e77ff8ba8b1f4a81a43102f52c6ebca6e9f7467eb366032bc8641b91cc68f27d9ea358e2a8a9603396f299ed8a4203a0caf2146bbd8e7945019bdeeeb19cb9cddc033a46e6f03548864dcdef7af0351e64f)
(pk 9 29 0x7a0ad837adecbdb30dcb0ac6518a302748c38652ccc578ae827fb6a3bd27f4fb0dc279b3427339b7e38549c7f5eef815fcb7dd2437a6fa33e02efa336ccdf2b5a2d146dae9dc86658ecbcfea91bdb3ef22b9074835703a2a1e1dc84a57b7388e588f6627639cb7c3bdfee1f6de06fd9ee42215773b661def1974657fba2cc878181dc8a71c1a1911cb3dbb8e5cdeee94dc64d3d19ae66035dc33b37ee3401bbc0d7494a24cb877f436b2453aedf1b2d4e9bdfb5deda06e748d7b1db2f3d1b325c767372f7018178d001570818d230ebd5ed97a41abe12bdd3fbbeae06a174ee3b754cb817119f409f6f90eddcbbb668c7b2cbbddd05acaed75dccba58a5080ccbd15bfb30ebecaf366813edd5f91021b5b33b25c014ceb9c0b668cf80c8d771ecb273e413ccbabfdc7aa5eba46a80c8db34b7b817924c9524467cc75d774b67817af9ee57c4baefbeaf0ea3b6837b320635bdfb790aaf22bdcdcee97d649cb1d9e96906f5ee1d46bbb665352333250bf60340c0fa0c233ffe1bd1)))
(br 113
(pk 8 20 0x1d32d6a40abd00acfb7dfb1d39f774b06c70e8707785cbfc26146b70eb97ed5e47571bd8352efd95d929badc1c8e3bf20e82b7cfb397cbdd9247b54378de741d6e7d82bf6477c824af7f1c9bc3d07e90fde432e4f7b8cdfeb2bdbd8e537e3ee0920cf77da300bbecc1dfdb96e6ff91e8072d6eaf473fca5c05d6e7defbcba4df617a7beb9ef67d8e0e7f15234b3a4e6115ce8af6a25dafc91ebe7f40a3a1d7d9972383db7f5)
(br 125
(pk 8 36 0xae0a22719f73e677b8cc7ed9a9b9292cf45e33e6745416ccad4c4bd0f790f6bd3d8e7a49c633e4fae40592cf43d418246cccb2e196cd5ac2729c543d278f2d9a107ded7bad2d3d0f03c85154c566c3c90157678dbee9154e1b367f5bcf7adaea04da09e674eeae804f5043fd4c1b7b9d9253c6d6974a8829de56fc75dfa981e7a2ae9402e77b9cbe815b3cc494133badfa8bd7b8d9f5aee7843edcb668b1593d94f7bba8de4339052ab2f2ffa5ce82b73e8184249d92e7daea6b6997402ef26e15b97babdde2bf51b442a7bf65e5fd117fd5f56e1dfb0207bc39c9bc5427033d75837b7751cc0260cb71ba9a6e0dcebadd56d7902df9f51cc35f31)
(pk 9 32 0x6246eb0b5a01779f43d827a08a814036f194dcaebcbdc474174bf63a46ae5ab90143e829648584e48c86bd80c375706d805497ecfb5dd455f7e0640f016bb7e6f7790bfa02a31fbcb980d775791a8e77c02fd8a88d8ecc0701ef2474c072c5f9d7d5a8ed7b0742ee71b1fb25e5009fd8e722a03077906bb9f6fd8ae8e3cd104f0151816b01bf6c23f8daeabeda5c6eb1faeee94dd97138d995dd57ed0b89b56a81e41aba672d2fb11caf4c03c745a35ee13c1bf1d09c8ede7f554a732e0fd5cfb1d050377bdfd7c53270ddd6539f520d5f5aa9e05c03074b1fb991abe3a907d21d636e366b6b161292ad65a80767d98104f77919ecb581dcdb337877848de3660907756bafafd809afa6ff202544537e5f99638f4c54e299920454ce52e61eca7d9945e41dae8eeb8c57588387b80404f8d4832163b27e44504ab95d5aae43a336d77e4fe79f73e46658fb6cd12ff3ea5b06b75f91d770f65fabb79859729bfa75adcc84e4fec70739e139a33a39befc8bdf337bd15c7f6a906c9e737d8ec7a545f9f9bd12f9031ee6f29d5cbf3af91d806fb9614e7e04b2ec93ddd26f805772382f5))))
(br 134
(pk 8 32 0x1b201eb4657295a597a2a2c00ba4555f2215f90acb08e0dce3a7d997574fe4704629e3deb99d4ca7f6455da29062aeaa9760d5e7d80dbaed9daa74ca034683b9c7577e91e80dfc6f474b3a55df3d4ea6f9dca20edaa2a05dfd5dc3eaef523a9c64d71bfa80e7945c0203656b95ca77b4306772ba5cdd55db556caebedfd4931a16a827a41a33e16b1b1d166c9752980409e42e8d09152901fc99f8457b686cae8a3aeaf68f8af94883e66d416a06aeafa89129ccadfbe1e4deae46d76dc471d0acca4187b57aeefd88db57da592c65bdbf0401b5dd644555d52e9dca773b7c756ec932d14127)
(pk 9 35 0x1d0b59991f83b6622af1b0ddb86d5c2922a715dc79dcd71b05054896c8c1a3203575b3b48f24636c75b8fcb8c16022ba034183a566cf74b6627517f524b7c167ceba7fb795d06afc475caea8d795d63abc6e367ce34e6fa3f61d8e1028c6bbd01bffa9fa225dd550afdc3bc41a3404c6a80f56b3fccc5f76b32a076baba6395db4b62ed218da6fe78423d739cacb2343ba4329c643a1d5d03b995ad5e42ef5b19b5614b11364258e0e032d7981aaf5735c66025be2cc7799cf24f58ea23c94b79f43ef98186ed98e8c070939e2396227b9ff2ebc520306b0d7ce8edd61b927a2ba54bc1c6cae6f2d5b5035ee3331f7c0e8c452cd732bb4e60623af39e17c86eda67ab58a85acf253baafc0409ed9ac9e42034922b2be8b9b0abe16b3c95b4fb418035b403ff6cd5d2a7a468248d2cded0ae386d1faafe49b37ff5660501293cadb095dce5)))))
(br 186
(br 90
(br 118
(br 154
(pk 9 27 0x15460f66a799e50af65b8aeb33bfd1713b9d65e1cc1e7a881e581dea1452e1d2c7b6cc1a137827b663affea06885dd65876a71d2ee1d62de19bac1ef62d7bb831e83adbec3a7bbe1de70e9f6e975e63d4b0350d45d8342e86a35e3c827bfd156c5b2d4567cea8af4792957166147b764425c5ea9b90f7a5be950685514137c69cd5e595dd20c863b516f8381a7a07d7c825a0d679734df0637f4b66a282b3ebbabb75b110c3cdf071a43b62eea1196425ebfc0d03113b379c1f554bb9eda78ecc4de5a673fe2d4b3dd629223ccb086a6345a437378e28b6bc79419245dbf6b4395e22f48d85235062ea21da8daf9b3060df3114d86f6676a922efec9dc72e0490bd7dcf61d5f97e60095981acf08cb149b55d5173d2cb11b33594ad80c1cc40d4b3ea92cf59ff12474f3bba1acf2e7c125de965ab6030775037fc5b437fc10ed869770f16ad94e22016e5c0175ba8ed7750f188255f036ee2b37f95d67c84f4b235a1ee7b3fe1bfd2cf81234f1)
(br 161
(pk 7 22 0x2a149578c56de29eb7385adfb3052de55176fbc681109918e40f49bc858516e76c2a94f385ccbc38eb75e632b67b1a57c1ee246f8b1dafd910777bfe0e5af69556db321334a122e8cd173664465196c1aa61110f55e44271d775063b545c4c61e0d6eb62791294685fb6b6a2ded235e443ce11af8de8c212d625464c7612187abad9cb)
(br 77
(pk 8 28 0x152206a872af18d95c59bd7ea2e8206b8b9ec0a15816bc22e8bd57f986d086dde5956b3627a2ea2a7181a821a5c4fae69cf3bf1db3017c178ecc734a2f8e781243602069691a14c1e480daf94439fecd26cfbcc1baa5657a15dd576c46c74ee068eb88145675af6ccba3f40aaf874a919995f2bffc6c004ac5ec17668b5dc230a6432c7522927486a31b5145dbe8b452ba09e94abea0cb7c58833ff51879147791377335ec443b94b07d47487ad191375a6cb7c5e30a7eae242d5a10ce978ea66ce291b82077a757149464a516bc435f0cc1a5bc715f6d76ff17c8464a4b485c7d9cb)
(pk 8 27 0x234218a17957cfd2cf964fd15f79d225d2d5f2cdb149539ec7efecc954849fb8e197a67b8c04e21c3c8d6eab3e47b3e633c01ff2d90bbc8d122ea0284954f456afb9d06ffeadb027e7856743a658e22ea43b319865195c5f778af67c5572eaf81a809e8283b963b6ac0dc88d8279b38b6f8968ca425ed9e5de906dfab2ad9ffe31570aadb7f1ca0db319a34a46cea5798e91590a9c6cae198dd20dcd97bac7438b74c8c44d99e7fc5d30255ec374834b0731e1264ff155aa33d8278df0ba9a41b3cce8acbcf5be42577a8361475ab2ac89098b890a655e7ae62b5070f5d85457dc6bdd68a824340aaf9b2de3846142213cb74bcaff31ea313bdbd983bbcf8f2a425ca95f6cfbce21c7e99ff9b3fda12622ef88c6069787d1))))
(br 134
(br 154
(pk 8 35 0x2594e7f3f61ddeb6d98ad16224bc8b3b4b6b27a524c0bc49087a8aecf8a6831d6eccbde4df72e1e6ef492973602422763b5e0746adfb48de74eeb4fe8d2073d04bc3a923b58444bb3b5b5cf2c6f8b3bfaeac3d4bebd2434b4eadf056a87b0354ea592bdd56d23836604a0ecf81e1e03d06b3e86ae5eade248ae34967de24a83bba0ed3ad06f697306049b689a1af125cfd58b84322031753babd770dd008d62b73899f61ed0daf9fb05d21711455b51dfd0042b3f516c4f6106a89a695b1e4856dd25bc4f593a61a073ff51150bdaa5b771fbb54fb2db3e8372eab1e6ee81d00c3c42bbaa70870f67c5de248691ad77c45910cdecf8d237aa1b447924aab75c199c2b0e07b9cc1f78b5f6822db64751578ea1a3653abfbe85)
(pk 9 26 0x85ed5cecf45835474865dd591ad01caf08d87b77ad545cbb20129aec6756031b2ac99487425ce59ef084bd3b80c4d161eeee915fe021597c00465d6ac857c05d4ff3ba57a775a078ab67c47e2b548b5780242708bef40ffb0d62b9245aa859253917b3e1e486520080cc194edee6476e85c756d22d7a2c471a3645221e5fa3d96c8a21dbea3b459168c6cb776ea8efec2d79001436780cfd59f458076d33fbc740191779b9767acf94e5deda3a768d6bbe25aaeca4aecc072a53c283b8a5ce35b3d167385d235ef341a1e04585d4bcfbb6949f576e73ca2f8a396d7f2d503213788aab52f472308db0be2a064929dd08559d84973d91254bc3ba999c7407d42e80ca5deb6bf96cb607ce0495b3d579094e6d69562d7f5b8440c8400866430f2acbe475ab6a0cf886e1a5aa7f37a3924a13881941beca0c8ad7087fb6886426f1101c345f507925b614406da3dcb))
(br 146
(br 111
(pk 9 28 0x24a72bc06e60efd8e9e5c6692ccbbbc0e7aa7ab30c68b56aed47fe1151967baaef04198556fa1e82e9c02bed5fb36cd09e919fd5e808a80b841cd9992023e538fb6ccf20ea0eddfb1eb4ea0d01190b587c76827df126e79861e3bf3d0f3edcf63b236380d6a7919961f60a46794921bbf68052e143d967da148cf2bbb7c56ac3e95a15b30fb3d0f4d078d2acbb7f63b2f5d3fad98c81aeb748ed155d3c83a6add04ae9d5dd77556fd9971ec0ac16ba593664ba34c30143d9e2ccd0f65a8f9165986ac8e7e9972ba837ec27842a15743dfe2a462ba141f428020fbf8f7bcc256d4c367c0f784c813e83309ecd1355d774d261960ccb21766c1d74bbb061ec10607b04abb774aea49002577554bdd88d775626965dbc0e7a6f0b5bbc067904f2369e899e6cd8446ae008fd65dfb3f6213ce0e6806b673788c1cdbbb17)
(pk 8 39 0x2179614521a98a855b32a09779e54cb5574c9b37d5ec9633008cd186e9a3f1d25bd141ecc1066cf1c0487006a9ecde51c057da1a198b813ebc0028c2c80ceb460d294b44ac1a9813c6ede42e750d506ae0723f307a090f687bfc747ec70715de52ce732a0e350d3ec86dc6cc278fb5723a6e6cfa58e45ebdce0809360f8c86434ecc46a534018365b9a837f0f32eaca725a1e7ea6a17249ae81455b3035170ff114ed9a580d57fd8e209a2679c454063f513c91248e52efb0ee1aa6092bb060030bb9886836dc9a46c1d567353dd8f4f2e6ab075bef8fe3cb0680c5c719a1c6f87a35cc3d91abe09e57d58fd44a75ba15970e20a00a02570d2fda8311c1cf4ae42476e9a5ac5d2c2a1a46709c6ee71a221fc4a535d246b75dd41c12eed59b3df5d94fa7))
(br 192
(pk 8 33 0x793aa1c6d56fd0389292f03b3d015ab9733ed89701f928a2ff511edd160136aa696d69111cb43ba2d93c412e3b95f0f3ac2493d6e8d2e82ed7a926d7caf2d59a7f648fc5fb691934b40c3fe70b625deaf649fd34dcb2699b5e8b323159097606e22f9fb850a053bd65eea24a703c3bbc6551acc76e90dad3b7d6dcd22e9486f096d8d04930d5cd01a023f42ff8779e4063f073394f557e644a340d713fb9c5d7794a97b250b4939c77dda2c7606a582ecb46bc9833f82a96f88b245f08ff87e854c8d14976d175b91788da92755901ecc1f80734fe2fa15ed1b77cb029fa4279a2e02e11f2be7ed1)
(br 158
(br 116
(pk 7 22 0x6b2b35b5fd6ca7612d94b9f578edab73d87c55873d019e61e4da49d253ce67e39ce076acff6797f4aebb9a1f09206bb6cd2157b3c09362acb424b9f574a4fa4b89a7901b66effdaec6d5ffe8689a6c0133d1a0eaf1b42e7d95cacd76324397cfae96adac21f01c0436092d9835aecfb03476fea080d576d9a2ea030919)
(br 145
(pk 5 25 0x7f0dca77587c7e433cadcfb575de5b6d63a090a77455cf60487b67a1464b7e7)
(br 106
(pk 9 28 0x879d2bbd4456dce0d55bb6625dfe5dd24a0ed997419aba6b67ad51097ed48e8ab6a496f9d6d2d6123eb1d5e47878d99ad154843567e5db3b733d5ecf8fcb990fd6a26e3deae73f292337ad85d1cbc021fade38567776ac1cb9133d5cab65ccf0358e8d533f8fdf9712e1f10db90f1faad6f098087e78c9722b3ca56cf28d12e009ffe24837ab9a754c4f7f2d443797394e3b453873f0fc0c3f5226051c5ad7ecc174fd89e3a53a7767aef340361f4921e3e5255ecf2117406d9b13d16808fe12070ebfc688f6e23ffdd8f47967a49af639483a6a356fcf6199fd9780d04af75068e97743cbd5b7800d3217570f2f6a967e68eac0612bb96a4dea7f78d4c8d6c2ead57b526bcb6599098087c76dd9ce7f5319f680e7f1a26d78a80d6aaeea7cf619c70cedee5c2213cfc59b9c548cfe5d01a9a6e6b32e5763adaac1aa04f2fbfcaf8781cf4359747ea62cc4b98365c892e77f85d2f87ee7b166a70fea3acd55b9caea716e1e0d55cbb9ec598be79a480db68c87e1fceec040fcd65d5b73a7729dff77fb)
(pk 9 31 0x375343dfc0d21455b45b088ca80ceaf41eba85c7400da9768e22089d27b56ae81abba017fdd8ffce9dd73d801b54ae8f6af8a5cdf5d850063cdabf94bc646b60f1a5a9f80f5709109d73dfeafb0abc1509efe95c7f8d2bcfc808beef3ca1ee74dcae9dd5f4519ec1a32f840f0b9011eed47dc284246c2fe85c89e77f8ffde1ec2b568a792bed94b2f6f1fcde5b8d072367743d9480d0a8e67835b0a142e030f68ab61fc27c05de3b6aa4a1e452788eb503ba17f4587b61575923f1e5c4b8bee71f0ea45e5928b7fa2a25ce494226fb5b63fa3047b7561c7fae96c1d0475de463b19c68ffb31ff9ec2dbcb66572206918ebbd055d852ba7e185176afe061eeda5b072bd6c35db5050286aba57f791a7e07bd86b7f01b9c3f34ea46b649f8e21a35d5cecbc3da1ab8cfb7591a5243475750423dd8f8fc0e3ab6bfaae94f429bfbdb3019df8e06db83729b0f51545a080f345d42e80a777f58342516a75e43d1aeeabee737adcb54fceafea70899))))
(pk 9 29 0x1cb8fc53b37303559e91dfb67847368bba56da7738fa7eef077fd791ce60a791da099d15920321558007663599dfecf3f07ea16eccfa4457baa350f4eeb40aae3eabc7e1f8da4778920569de8ea6fa5c747bfb0283429e7837f1fae5cf28dea8bd99f41c6caf225788fec7d7a403170b7660d559cda732f04036fbba5595c00d7c1b689447f035b11a00829ee10fd969da2d29cfafdab815ce3eacf33d30910ffb3e6712f2b5b9d16ae0928a1b4b6a93645cf03a257b33bc4912e87bf6ea42595741256cfa309feae00aba3cacbf61a50fe63b679ed243c9b224f27f4680d44a43685d5045a8fcf667eeaf888e23c681ac917436f22bd79b3ea45221adf456427f818fd7a1adc4384274c19f7aada7e3e95fb31b459ab052440d755dde359fb6adaacf45625e2ee1084ffe18784b80cf5859e890347fcf7734eaae9fc440d43d5651c30a1f83c048b5a99))))))
(br 96
(br 135
(pk 9 34 0x175feea81233424fb9415856cf0ea6d9e50eee71b0da82540e5515b9c8ca57749e51b684f08a395a78ccfab5610f72ffbf40ecbae328c025a80d792304f3dae8ff2d4a8cf2918da49753d03568f28e19b66ae07199972b94968db9cdea2b6b0b8b1366d3d2498ad4d3cc41d8547240d7557191ed8636cb7be84267e15036be1833f77adad5ea2265d3ba1a06abeb68696cd4194ec96175b8852b62aea9986676a92a0d09217ecf4c4b7296a3f263ded7fc0eb68e31d384d5e59fec929293448ddea5e7ac4f213115c3c967fb676a65d0f1b113c965ccfd02a8bf853d4fe1d03eee52b8efdfd2d32ea0c92ffbf6aeabe2d6559f7ba262ea1eff9677f484dfe4b8a55c6229cb490e3fecce77f9e96dec5237167bf58cb7f445ef2b78b51c5925db82649932c14a233dfe115cb4a4fc12f6d847e26ea8cdb37f948ba1dc85ee05415142e36795ed16c1abe76650ee2cae44c267cb070975ad992cd62b022affb5b57d97fcff13655900fd5055f575cf77c90cbe15dc46e301d69f834b6e9039923aa4cfd4847e47514157f9cd)
(br 99
(pk 8 27 0xd02df87773bc6a2539efd402bf63fbe3a36e24d1a6fb79d49a7efe04bab96668fc887ea4934b8b4e22b73ef7885d3a8952684c0dfa4d4b67ad5563fd98fd07e60e8746b62146cf5059e55ee21e1cff33964b462ae58da1508330e9a41d9655a970db6a07ff69ea2361dd0f73a0a906ffc4564f2ba890a1e358acfa7a1b97341db567f7836ff0eb543c74dfbe12fb31926d2dcd86d80f28462ad98ebad0d1b29dbe47712ba0a0281efcaa462a7ba7277734e9665cfe539fab5735b4684e688b8d7c437aaddb35b5d6e257ce8d899024711dd6e6e23657538a7fe88d85ff661b511dbc7a3deab68b5ba1a3ab5df3f8a5fb4b06e14a95d6d45b36101b7f2b1)
(br 171
(br 45
(pk 7 24 0x9919695c868d1d076d798739bcb88f20a4bef3981822e604b9d69f9c51c05a2117f089b5b1d6e61d4711177665ddf52c42269368048eb8d5d15e48df847e41e79a07c9918d8bbbead73b9d7c07269bca7d1bd6f0c3c019314e1dcc6c7eef43c8d6c46dc79328730a3b8afcfe035b11d7e433637f5b1)
(pk 9 26 0x3e8709cb09ffb663cb9168e5a1305513f8cb9b0072cfc468701a8e1168fad826826f36961b1142471e5cd99f995f445e52b32bf653997a48cb7f44975d04438dad9bca7575cf86696ab7731b69d84ff0352c9d7c7fe48a3370a98b38796ab29e52d5c472fc5706c225e0f28fe8740856c2af9974592f2cd5b328df34db8b10de8f2c1aaef24f1ad5d0f8e8da9993cc56030e65793ad125eccfe3f0aad25db11dfb71655dc2a6db34b5b62238d8e98b888a8d7c03b11f87829eee06b061c446b7f88fcd6cfe312b94e226db322dbca0c4b8d684227e33bfd7b1bc20379e682429c0e5babdf954980cacc13ccb8aedeab4683fea6f5b814a75a23b674403517f28a35b0e8fd6d5f3fd6f31d6538ec766aad4488b771266c32e4ca82a228d0f8ad6e7ec246ff2b85a7e1dcd6c8f6a4523018ed73215dc5d44a986d5b2d8783fce8acdcd03486f737ad43bcc9a1c49e54efa60746b607033fe592f08562adad580d3bffe1f9475034ee59731373aad0d5b4feef6517f250e7ede4c987924a01159544d450fbba2c47d98b4dad97e965745a4191d6c5d73925ea1bc24334cabfe2c719f))
(br 54
(pk 9 37 0x3f56cb7b345a996a59345d73964598150f5bb663a4b36eb034aaa2ff730f89e492d1b7cb784610e7e651b114355f574599bd6e7eb086d4590cb5444c7ed995188c6dc4dccce1dc441c228d6c0c46fe04ee8d61eac84740f5d49255c51794599940c8e790da7f2bb4f169f84766c287bfc15032143abe573f91cf25dc25c3cd525fe87b08fc99a76cd86dca4898f83e7973115367aaddebb96b667698659162a81ca7118395995eb884953492850da54f2878ed6cd2d843ec5f4239510d6a2caa6eeb2b9bdf63a36b8d6aa14fe25d5d3c857f6075aac95249b4e2d3cecd7751533bdb33f09ff9278f209eab69dfa2d46221355b4f459bcef1080dbe4d2e721c940f69e1246d77510d2e2461b4769e729ff0f0ddb22c3c9346bbcae3edc61c7e75ecc44236c3aef3734471fb8aee8d3ecc46b1584e694e3a2287aacfe36132b842aaeb4e5dc99861eff3f8d8895c7f2f9f)
(pk 8 24 0x4b2d7f87c225535ce672df592edc0e6f6207dde550e4cdf1dc670325bacfcfd83b2b8f33280d26b73a2deee228cff94f2435bccde8040d7f91d5f01934fcacdc43f3ccb0aa31ced74e4d7f0fd5c2b04cb842b1f056d43e1e5d976cc06cf4d57d0f4b69c960a0ee5bb81f79e25fef9350f5c6b5e67102a38fc9865f0aeed9b9bfc7eef1695b72252c6642e26f43c0f34f2df1e7661f3f88edf0338f5b17d)))))
(br 118
(br 99
(pk 8 25 0x16a92c988965beef3ad1018361c8d168a3a3d1b2937937ba34092271acde2996c4365f09b9160c391847fd263a8d2afdc924fa5f088ac4e6f61628cf9583f3cfd3d22799cab3378cabf7458c54877738330ea4f79fda21aa3d19a41baf3220dcc37575140aa23375afcc46cdee71ddf1481955b2d80cb7bfb34d1fd1b1d2ca88aa46424d1643e688876cc8db6156cd344d88df6f030ef3fd8556c6f1c0cc3aa94815cecbd0944e7a8b31c1a12f7e359bd6cbf1d02a5bfc4ee73d52f64b663b4837f58e6c063783ef8899)
(br 171
(pk 7 24 0x31074d93075318cb17d845fcbab0dff8ab5f87131b2a2be440c2aef57c06465721458dadbfd47986f220d06b732aff0ee576cc8d0f77ad806de79b50380e6ceba80d2c0d22c0d46fdad889919ad40aeb593db9f210ee275b46b2f7ed33e8790c3729ccbbd4c06a2bfc7)
(br 63
(pk 8 27 0x1a780e36b4f3d750e939134c0f096394c1c0ccbf64c3fa4d257b80dfb6cdbd6a8483ef81eeeab0c97cffe601eba2632fac775a5b66035aa541b66889010e669679645f1ad843752f64b9dde229642032aaf9e44ed9a6b11bc566cea750e21bf0181c1a035bdbe152237cd31cdb9999011b07779e8f4ad110838beb677efb0bfc29c3a8ba8be05316cca9be066fe39fd2334f3a55154380cfb17d6c266c44c9445407cf9f)
(pk 9 27 0xe543266747d228adf1399eab3edbe22d9a2a9c2792962fc9a29ee10185588fabf2f8df796f5b1bcdb1c0337cf406ff7de61913fda684688742b2c0643073cddc796cd845515352cf406bba988ad91b1c1a73e334dd448d7e361c4e7506953c9bc36b0ad80cfee381cd8cc0a7af19556a19a306d79458f3be73e467db79be849adb1c33214691b9f0337cfb069916af5220a77f8143b95536f9bca6f4844e125442a6636795b17f980721639315a0249e1b45f01a9264faa2c2e6230f1cfafd15e3213fcfa27330ade8be1d8e11461b50f61379e56eac049151d1be7c6592aebb59846664c7d81cb0c5ccf4e856f20343c815b6384e59d4e7c3989bdcd8f12133fa87562aed52273f5f04e5e7957163ad5834eb46ee6f92d1a1d6cbf039dea37bd2fc0c0d117fcd50609))))
(br 146
(br 111
(pk 8 29 0x1582bdc3db9f4028b4caee6c95bb1d9e791ee6548aecf429a3dc8454a414814694e7a795c63b3f24187014e6747e9dd2bbd2739a29e4946b9edd515014a7210181a7f4552e3b2047e090f609eab2343ff405014128efd86584e9f77329f772dc0ade39f7e9bc7f8266b6679a265c29ec1b4e063de67d15de460d7fb3617eccb9beba7b99add560fbe04f07c12b72341734d3cb7c1ccbbec7db1)
(pk 9 42 0x8e7959d9a010f9d21df9fd2ded2a992152585de67451e5eb9ec323732ebdb24052a3b0189c291d6a6e32aba4664e7d57447855f1d9975a83405c731c6f1557efd6a3b574aa5394f23b73a40cab9d1513bdc1556537f1db1e418a453eeaeba454fe53919975589ffa075189d00b3c5516fc76ab29d8e6fbbbf616bef7ec720437559971ec685ec062a4f7010693a6e539bc8efb2fc5fa9ea6ab7ba52f2c72a94e01c69fc8e7e1d60a2b9d4d46bbcf49ec8505d21ba29befcd83f40653d20d7757c877ed389b48eb70dde4fb7b9e8defae919aace7cda094ec7df1be1be95dc9de337de437850b9f63a809f48c5757634e94dcf4ce0342ef6aee3afea347646cf3edb97b5fa9c77824f28d404f4aef4a8343c3e7dab0275dedd16fd49be7b34a646febda8af75ec772ca7872348e888ec444be8cd346f0302f3))
(pk 8 33 0x55efa0949fc0646c773405d2474eee717c23d5bf3ba805ee8087f6d29c6cb26f1da9adb9b1c8d922f91c15fb2aeee5fdb8a79fc0ac7413237eacfe23992cba8fc1a111fc68f27a363f7313d10f753aef36be638fdd4df06d74752329dd227a2c26f2362dcedf22dd66b3dd51d5ba595d8ad416e640aab4596364ed9b4e7a7ea3437c036ae60e13a9c27590dd75beeaafa895)))))
(br 160
(pk 0 0 0x0)
(br 94
(pk 0 0 0x0)
(br 96
(br 198
(br 154
(br 165
(pk 8 25 0x88323968f9cb3b9d6aca95d970da7a0874b2e7627561b8931ca0b78aa84791d116e4d6d3c8971b0d775f888a834092fe044b2aaeb37989569ebf3cd78b27c81b4eca622e8eb9d5f0f22cce42890187505c981af2132cd7e228d7c81e35d06702af43c3a8b594481240dc4fe7921928ce87a08b30ad7b28974945d44a83018da39034fcea0070fd3c54ba8b03cef12f133780dc484f22eb3ad2e79632a34de8b035c4fe26ce12e0eaf79506572169e22960a1fa4dce25d1a2235875af67392a87e78ab1b41c4cb25745a5e105d61031f955a7a2c2ba4b3c03e7151f)
(pk 9 29 0x2c9cc720ea4599defd32dec668215f38cafd265473f3ee6528479878548862e6724ee04ac8570f197e929f2aba828d2129d7e51c4702ee9f70990b660a1530df6443dd4c5bff1054acfc15c6b9caa0bc6e969e702e4e81a03b995677103decd9a14955626cf00e5625e42cf41035692a27de7f3c81af99d074945b7b3969ef6b9d9e827f29cae79135590d7a1e0f01f4185406a25166742f6b9d05690981bc65222622b1d2ce52228b413cd7806fe08ef2b2e47232e569201a835b5c08ccc4559eaf03ca41ab9201d9de32a5265c7316538cf9e06bbd04feaf506793588b0182481cba5967a83c96cc03c4f03e1e10bcab854fefc0378ce5cf9bc0a5533897104a81d89ac56af863cfac9fa423fc27301a8338a16cd9e712645b1611f81e31ef3bdfa072a3e132910bc606072d675ec74531a07415f94e07ea54879c0956213e2507b308bf9579ee708bdd0f36684f7439bc277e45c6b8b9cc59ef2293f9f6f75f94eb498b3d84550f14f5af0288569759acf8b3283e05ed5eca7411324a26f757b5a6dae744f7cb))
(br 158
(br 146
(pk 7 20 0xc91fcdff21fb41d5b3c527e8681d0f3f4140ed521f08029db85b3423082d7c864a3aa633293b33f81e830dac73e5e55f3e6ee3b59e210530bdae80d613f95dea4687818a0c1a3332ea67e909c35dc063b4f59e1fe92e732ffebf029419fad1f279aeb0ddeb9764984ed4258e7e8fe065fa9d41985ef1)
(pk 9 29 0x2dc0377b9d051a66018cd161ddde84ab4737941bf8892c20d5020c13d091661ae832bdfa55fc8c5fc12b8c4303a38cd419eb9cc37f7be78468766187264a1b5f2848b37b5b32bf3ced7f99e31030708f798749108858bdd87da8d73bfce7317ab8c11b6b66f930fbeae1e089fc1c86e706a35a77badd5d5fd7c23871d3f90bdc0190d8781ee5d899d493f55f7cbdc76ddfe2ac3e78c485195644310d61d12cf53297c8e5c66f77f8895249af0206eed7fc834176bf66b42a1507ab35a0205d0952568b36486b43f08e9841da78b3739085d87bd3dc453746ba8ec250d67c81b4f008b72a87b106b2bde15dc9abcf57dfed98841f60d295a87bffbd1653bdc5a1d7ec2635f6a2302788ccebc147cabd6a020e868ed3f45b41aac57fcaddd61ecf0255f69dd6b8c0b33f58a9b66e2c4fa0df206b3dee88a12421670f10daada55c5abe2d3157d9ec9713d1daa0ebc85fff0de4aea018500c52035a2da0ca0ced46ab4e0e8561029f8deef01a2d0f232dc06f71cb6be4c3af5c6ab638fc0acf57))
(br 146
(br 159
(pk 7 23 0x366856b5acf9faaf9b35aab07c1f00c3b9d69fd4701aebbe5769fe47e82e210557807945a05c9c97332e5702af6f7655fbac1c0f27b3668b527ea980e1e5f9f81df25eeb9dbe739f9e8f57f94f97e9b3ef5323ff084b8e1f92b203f264f3dcda37d7d0d59ec03ab2c8fdff1fe195d10c581e461dcaaf531fddccac96f9eae361abc8e7e9cf1)
(pk 9 29 0x755bbdcfe10826fc0d5f458140f1d00f1cbdf3338034281774a0bfaf55f1d4623bdca72102872be03c1a3a46a461bd3f9096fdeffe3d085c0fe41d92bbdb8e8f7aa995fbf0ab7a0e53f28c3f9dd16e076ab44672bb54bc8eea05648fc767f535dd7f9e3f564f90341fdf32ea64c09540ab9761967bc0564b0c7ef93d57c8c3bb9cffa700cf5895e3f1e96ab407f27e8b56465f0ccdb848e1fb08da7790a1486c457500c074e03c6fb7df24a404381d490c7e07b7c8efc0a34e1ffca95d18bfbdc0ad39faf967f120277ff80d8516314205cbf526f0ad7a1201a3014ed0dacf5ddbe754949292e05ccd2bbacfb9da781ee2cc0a355840a1b59ef541e5283215324a76ecc0973b5b3315747cf97153a8ee0ba2a0784aef103d4d9e5977bfc0ae710f2fb42992a9b888fb3739fc8d5e30f6685decf3f4ab0f))
(br 86
(pk 5 22 0x3db75fb8a99eb13cfd42a1ee6c72c8977c8b3393f8881bfd5f4023f)
(br 184
(pk 5 28 0xe0766cdb924c0bacc59964fd73eb8c0f5303475497cb1cfe7246cf3c88abddeff613d)
(br 159
(pk 6 32 0xbbad4950b919de74b2cf3f50a057b81a8d713f81ebf537ba1f07de9cb9a92f90e79766df428ec0d5f964867f7ba4282473d4035e220e25d71abe3f)
(br 176
(pk 6 22 0x3ccb8ac391d86566ca7445865390bbd328eee7f901a7eb701789f35f01afd0777cb281b4e60da71e9101a41be6142b46c72a39c2a0d09)
(br 169
(pk 7 25 0x3dc0e560286b2ac850f106f6959578671332beda8394ac3ad37adaafb4e1f495ed5ba0b0c678973f32fc8c6d0151c03c2b35a9a0246e2bf6187c3912bf05d5e3337b132e39507cf46b4153716391e78034d65503dc509650ae78355a78ac38ca8dc48eb252af63a08b3423b4fea0db3)
(br 179
(pk 7 25 0x7a44aad5b13da7a122cd8e53cd205d86e2f7238758b1db35f9bcabdc2ae71a22d3c3bb36e69aa5db0939966017ca5aaebacc59ae5d86afda84548f625163f2b0cf086b0782b95180fcf1da593fa83)
(pk 9 31 0x119cb9a09586d2a470079499518ccf9e2bf2a39f742ebd18a385d8911fb4ac39fc44829fa4a0ee59af61acc589e84b25e32bf85cf9740a02c20caa2992870ac49fd5ec705d35a4ae75ef98b30ee3f4211068394ad8e56b759a4ae043e55d6e22cc8e7f7af6ada332161298b1e9dad98c442b978c1d8ee6b73299950d65d1f9be0ef86227685b95b1c24580e54d625d12ae3328355f3f909c8cc76a3308c4a8f8739586622cc7e068ed7a06006cac5120688908c21d128bab00dbc1dfda07af9542081b146313a73877af2bcfd8e233d7223877e23107458fd8e7242e67bad1d332a0580801ab166b118ee45f3e65bf16606e201e102492e24fc703c1572bd7139c581e2aa3b095994cc65d97dc652b050570a07d78f64a542a01ad1d44a4aaf4244b9fc56368554058db4b68d77b0acce92a106b8c0f71235dd120d512e808b3611d423b5fa0431faeb4eca5ab68b375586bbabc7516c6830ca6229eadc0ac095326bceb24a970ee7c59a0a3466e24745bdae76395e7e7f1daa0db3cf0391ebf620d2507ca2101e1adc031b48e4cfb16cded2a1779c627e86dc2174858548b4cc479e7f59))))))))))
(br 158
(br 90
(pk 8 26 0x1eb13c13d563b7a29e2bda09655b8cfabb63fc68cfab8b2be12e77fb0809114667bbccca4228daf8feab099fc7d6c8cb55d73ada062343e265a3ae97f94b081e0688a3b8aba1c3f5eb295f8d36558abc4f7a55e11d228724a6623d24474487d940df681d18667faf2bf66027bff12f7ce0f846acd8f24e1e1487198b3417b5ce07792340c8d8b3aa33791a6dd2af3bc8f2b3d89d45beb561f778e9e99da789b9ca6fe5baf21bd2823edce0d291b574067e2d0777a072ead22de739c987e79034587df5b65bff01e35ce7f37a2c0756034f48f7b09243f55794baa8b37bfc4dce7f5ed4e5b5ed04bdad01e508ffe6ceb3f8386eef5b22ebcaf068dbfc748cd)
(pk 8 26 0xeaaea025a62cf3e46d20389e03f4b665b4903e48f246eb94448d02e037a4fcf1ad8fe69d46603738da35deaf9d3343b6eb6792311d3984eb622055f1d80c3bbddb37f81a9ab592ae8269bd5cef743b9fd8e3f81ad95c74de36807931d63abeb773bbd6c8cf235a0a1a8b5774e3a8fe69107f8b2a91689bfd015b406d9ed496109ab594e6221eb4465204bbe497f90a4caec24d56b16db169f87f9fd457498b58bf27c5925cb83b9bde66ad86e3c9d8d6331b1ec571c94248dde6242d750f09aadde46ae8cc36e783695aff63d6ce9213e9292f75a6cc8ca50931c3955faf))
(br 163
(pk 6 25 0x5a720520b92bb476a16fd4d24a9ae32945969fa9abfd9b24b338e1027289bb355a03fb0a797660ec30f2bdb34055ac6719668c9a479e4dd3ada02a68ed5b41d16cf7fac81ebe7ab7)
(br 154
(pk 8 20 0x6cdcfde3692abe5f9fefd795a47ec58748b24e584ff0e73afca445cd09928d6790b0b13bcf9649cd7ea5d22261f7ff9ced277b17ec5287281de307dc9e4840c614583b3efe1e16692ad256b5b484c584fd110341c3c9cea407b300f0839880796fcc35f0fd3b862af0c3ecf85709b10288b4faf738ac061b4ca639c6f969c26e7397cb4e1b73c571f03f7b45e11fbd)
(pk 9 34 0x8d149f6e7397ba157e6f57c7f39dbb13665d2aa028d03c579748b2cf4ee572d0281a5355f225d86d3c56851faf6f4d9b9ffc473133deaeef964a896b667e8da2f64753315da2b217b84d99b345b9a15ed4c798a80aeec4f0dac27b0f110fd79612d43c7b45c4c21d6d0288d788d53de7f9b300d37bdd0ab3ebfd9d78ee8d53459e9640f2a94e1e0298959ef6d2361202f0121ba4afc26cfbc8728029322a9c5d2cbdd92b68ac93cb5163588a1ea4cc2eba5937ed3812ab02ea2553cefb065bb7d684ebe069efc46fc3639fcd9c68f2fb0878f3249726cd184e99d210c048d7bc2f4c95cb8708766b26f838b35a5017c84caaf1877531668d3f9c96e0e8dce342708aa0e8d574cee65952c92d1b4d9985cc98e9366a5be5526894050a991839ec3c2353c3ca222b8773f192c6daff03)))))
(br 158
(pk 9 37 0x1c0b4f5a7a118b537f97bef0255fab03457ad52eb65e8514aad0f1136cab33ca1bb796f66293a2addeb5885bdea68b1157c59b256d19b3d143e856721e53b06f1a6e3a67679fb9c3daf7f1fc9add69f69bb817b50144b4f65e2fa9a41a1e1f03c0d1681b6d778cd2fe08975fe854dde88e1dd6313a656cd5eae3f18db898b79cb71b97b5b534516ded589bfca5920fd5e43d55d79894f48478acaef4d16bd16ffa1af6b9c4dd26cca31678c59e6b330344d6e7f4603ba6aee3b568b5e82cdbed27f16c557c5a13c88219144ab43eaeff32db18f5a1a11c22d918083b228bd2e7268ec8ee723535b61ea31b739c1a3d265b3f2debaf68186faf1fbbcfeab60ca71da14c5d223db8dbac10037a7573bf846693438cdb31f81d48f62c8c9bdb5a3fb2cee3cad9b0e75b37fcff04ba55f55c683c9b52f0dc69f5843ee7b073f5b347575ced3cce7ba8c8908ecfbc0e4c45db4941cce26b97779981cf2333391b0b3d884f242cffc0ec2a4405889b9de8ce7a47754dd1a75797394e5246fe0128d6ca4feb7045ebcbaabaf68981f1)
(br 163
(pk 6 29 0x725a53baad3c0d3ca2dd51a2b37a1534472918e2ffca46835e2c0f1367ed495af667159558fd92b6add5f3d)
(br 116
(pk 7 27 0xe48515881409eca8b796f95c75ce754510a2a2c8b3a4d4c06f4b908d10060a3fb31cad2b78d29cea26feab08bd9818c70a294e3adfe6617aaf8e427b3cf07eecd0a9954fee680b3cf4d8fd01ff88a5ddff2a988fd42f26cd0c66a285cfec35e6ccd9a2c8b26335a0520f53678463d25391674ca635e13a2af85fcf3d2a8afbe8fa332b3fbd6d292627e87)
(br 154
(pk 7 30 0x7781e2b0dac2030aaf2fd6693faf62246d58f39e36af39071d5faa7197c909aaf4e3a933935981d88462c031b456bc201a2e89455f3e958fa7ef4e7947f72a34ca0ff2e9113969c0683c7ec945d458407fe39ef81f67c36c2ae8eded3c8d642a28b8fd92627d03549841da06aa035bded1b3cb9948fd12ca26cf8781e7fdfa4bb0a2c6743b3)
(pk 9 32 0x3f4ff53d98a77deff94abd164cfe3f00fd9f31d8ab4c3d7ee34123d3fd5e8d03d4f66b4955fa6cc4e2ad1cfb319a9954b7427f592dd4ee906f7a2fad2f740f437fca4aa8b574d9c51f9fc8153068424c5f33ffd4dcc667f7494e8d46ab1be3a722fecc8ea6597345294694e7f5a55e3f55f53ae108bd7088f6744c206d7d6d2dc05027af6faf473b32dd48d8f31a2bfec7d6cd180a7cbd4757d4455c23e33de5fe442b6567f7846e6b5fe1f538b83eeccfd45d094abc6c451567cd983d1a8b77aad448d854e1e21eae8148e7cbdbb4ec27d9fc5b82f539e3485ff6034770b25a7eecd190bb111c5c447394634c702c4be45d155bfc235f1f8183e1ef51ed74141f069080d520fd5852b556aec956d7b457cf1ac6c7e87d5e52c9574840d0851a3ebdb7d5f17d4c0f7d391ad6d517915ca787b4e172eae4d65de8b8887))))))))))))))
(br 182
(br 163
(br 143
(br 151
(pk 1 0 0x35)
(br 116
(pk 8 41 0x1ae5bd22f83687bebb56d5286e2aef954b8beb48ba4d8b46948219bca8b4763a173ec10e49e9455ddd52967ff5ce65f0cdf359d31e65c23fb17371d2a5051b292b5a3d081770e6824a5d91164d124a1adaa505a6e05f0f289b4b76f4997bb297e43673efd7452bab945284434187b47aee0874e515b1dce9bae42ce3294dc9cca9b9868f44d73fcbbe7b4a9282c610c85de04a2d1a2fa95cfae6362ea30ca7298e2e0d621736bb8626d0c5accf792eb94aed5282d6900f438be18ff52e1e13a5f65de3a8b9c3704bbeb4dce91b4251049375dc7976f702f5d22f537c0dc6d651754ae73ed0bb090abb864e3f5ef16dd)
(pk 8 36 0x1d66ba2e59779977f8daf9574aeb48126f3ed9aa10d1f0c77b3d5832d739173f211b755160d635eeb5dd2c773a0acf9fab4b9f4590d28b5af76533aeca2e9735c6a5f0fc1457b9c77862ea0a2a9292ad2c28b379091d451752cd3646c858dbe270a51b2ccb55dd55782c56b68579e4133cae6dd2af28ad17d0aea30dbdfd7bb9f21adaaf30f7c5368295e76b445b03164d57a91080bbfd216d79497c5de1ad52710fa86c0287b925d70c4e8b579a8c3df2905a98db4e65d764346bdc4bdd67dad585c18041ddc6d1f5c358be523c422d75af10f3ae317d146aa68551d7459ba8d52b1)))
(br 125
(br 135
(pk 8 27 0xdd478fc7637556ff186fee5d769e589c8fc19966934acc1c5caeda9860a69e1c9f2c5e3f17dee0db34aed3812c98f319863dc27fecb2145d76ae95c5ed3cdd25bfaf752e04a2ee957577a717c968e53f5c69e5da86b564bff35d2c1544d782b43743fbb1929e2fad1d32dcfbf699f2ec6e9fc78be53def5d25c105fa71bb4c1ab75764347eb9771d35dd3c4b8d6d3b3cb3763315a67d4dd6b66a94f60dba16631a732e53dd6b21b6b0240a4796571582e69a7c29762bb750a9a2fff85bff6a02d1bf14594b6fdfe6f19b0c5f75f396a8bb1bacfb9eba822fa9bfaf929e7dbacc63b4d516197eb4de857fb1)
(br 103
(pk 7 20 0x7ce3d2b5c17b75d62ba9dd8dd2731f08a55b7718f870a63da80ba1476d592f64feb654b94f02ec3376898ec22fb5d445d44a12dcd96eb930db2b7229a61aed9589a799546ad1cc705)
(pk 9 42 0xbf1585ea6dd67bfd6ae7c0be31e3bf6ef48971581747b8105bfd4ba67c4e0561b2a14fb05b2fc68915b817b82c5f42a976ca1a98ed8352873f2c163713698776ff5285e78cc36efbbe51eaef1267e2e3a6fc37eb3c76a826c78f2d5912ab75a4aff69ffd03c7aeb8e5a8302e3745537f9b528d661cf8dd4c6355c94d814776051e78c9c8800576277fad502ed3b75b2eb238befead505ceab3f06dbaf95dd859205d4ad3a154c76a0cc68f02bfaeb0bdee825b8e15d75ddd6a99769c76322f8dd4c0bad44556a573a0a158641d96261b1d419c6ec2f5aa3d0abf13a098db9a7856ff3f1ba60d6b4f067d86c55682c73505336d3d5d53cc5bac7412d0bc8e3ba25a96bdce9ab60c7ec71d2b6ddd68b91d45ce8238c74b19a7481b5ac30bf5d418c5ba2df752e1b0b7381476b5929aea5e22b1a9165d067c6cb1718115b9c2f02c49af348f15a15a71acd1703c5f58159f506634d739f8dd22a24718c102f1c6e82dca1016b5562eaba9aa5cc488311bf34f56b30c9e2752e634d5fa20d5d175178833e5fda91d04e04fdd65ab8ee733)))
(br 173
(pk 9 39 0x9bb7467048175ca781286f355672e25ca58e2eb7a2506d4608bc0a4b8d03d569a61c5c97d272259b7f51aab3974a69881517d905f6a7553c365fd8b9ab0a8a187266fc23ced366e07b9f6c9ba4310efc4e7e652fcfd1c32753f5337544a785e368b23a4bee74bab0d12989bcdd29ee7d7e44ea46911b5591f885756a8121ec4f775816edf93972fe094a7bdd3bbfc866c5a7eb8c38c7682b57ca6a88b5fb517ba6ffd3a70db2ab2d26e83776689af762723ad4067f8144a98d674a6f30d4bfcc4d977565fcd2acfc88e9cb4b9b31a11fcfad619d22d3b69c5652a6d13ae31bbb26ca0e1abab500056f4b2b6592837e6c8f9a2f2ec36ca3b6c897ad2a5d6a5bd23fc18a22f60f1cb686ca7dd7fac0bdc232512ebb0bd2c5d0dda54198c5a64978ec2f955f105fad619b511781ec1a6b8bfa376d28d195ab912d691c5af751e7e5aa443f9ad96baba012c5fe6355a9761b8b668969c7ea37)
(br 141
(pk 5 15 0x1836f2d017aa15ef04dd478dd7517fc674c945a6e9f90c8d6921)
(br 179
(pk 8 29 0x1ae6ed7996adee8d390d688fcd3d1c45e9c62eaac887dc696af162538fdd18bfa47748fc9b9bbf35c8d56a2bb5062fb099544d40ad92ae3d1ab7715291e2f0cc965b9445862b528156e9ddc4d8c63572f7036cb3f3b00db1ee7d6052517cbb5e3a9696567c5fd3eda63679d50b7dd5d89d7e4789c97af7348978bfae09dbaaeb0dd4c9cf6566be0caf1ab15a82eff6f18ad1ec33661e0dd5bc5d2278cd7e8be50d85ea2cf12f1757f4a2bcd51a8b752529e2f8d489e3369d6a8ed1eb6baa575744e8bbad6abf23d90dd36a28bb6583ab02b8bdc6bb1b7118cc6c1)
(pk 8 34 0xaea6d2ecbb22eb7be5558774a55bed04328e5905376275b762dce35d4aeb8b3ec41d71369028573e2fad4da2e2e90dd246f773aaf064d1b91c8252f062d5d2b98d95175a9ba1746e22d6a14ddf74fb4945f15d791c97d2579173eeb2ca8b9c5e11a8bfa5af78b4ddcf9bc22643723b9e34ab61f50764541a598d76353746c85864b178148eebb23ad783cd7724dc1d85b5d2d08cdcfa67cdd759198c3773baaaf886a1a99112385e72376e12eefa9c89dd21ba2eb5468ddc191c44b2435b9f8218b8860c4d57617b76256a2710e58c66a975da45975440a7f58cb35ef191bad6f04bbb9bf))))))
(br 151
(br 156
(pk 7 23 0x20bdb4ca8746d5dafc5d73e7dadc3ace1de6e21f194d54856894dcd95c5ba1a8cded223daa4662c63fe7b4f6f342960b330950fb92d650d47ed32f65d2173ee9365d2ce1a952de09ae849fd04ed2ffaa4332afd062d881ecafb90697a594c571c1a9d2f794fd52fe71e3173e33cf)
(pk 9 36 0xccfd5b56aff62fdadd7eeb194fb19abaf7a642c5bf604baadab70dcb49b895d1da14faa48ed425c457f6898c5af16656f33689d694edadd11a4cb595c50f174cadf04a606d3542b106b1a2ea2c99f4170f85af75a89833e6ad7397b724ca137e950630a6a4b593214129dd97bc67f29e1bb256ee7dd265ca4aea31b6a2ed94fe62ff0d26ae7dd2d91cf24e5691667e8ab5cae2e8ed67ba62fd4ea844e1994b5d686b656f0648e93513ff5378697027e9a9975cce8b5b96fec3b7e0d6eac2d92b87b42ef7215b96afd94d41710c3bd6bc65a6b6b24543e2e990cc8da275b10dc52745705c3e448bf1197a1722a65aea31330658df82b628b37aba5ace31d7298dc3345ba576cbcd48b38997f6386bcc5a4e8779a1299fd175e1145b98cabcce5abf4339e56ec7862bb1959d7b50664da45f4590dbac277f37f90a544c4296ebdb4663df2dacfac355e9c374e8c9bc86b545832dd09c2b0bdacf5b4271e3acebc77e378dcbda1ad4afff22eef29f6cbdce75197f0769f78750810e3ebc8729f6ce57949f6895d6f733a2c4e5b046ec6826878866dceae95a93d9f61f21afd71911489dc595767d99f1cbb2ee9d5cb))
(br 143
(br 154
(pk 9 27 0x619f51252efea96b3be35168adf338d90eb8a88bae8d7e9860b856882b5ebe0ddeae81769d5eca2d2a72b4b091688d94bbfcf89c183c36fe57ba375d9c67ea8abdd6bb8214b170d1c3a21a3b2f417c99c89ee952e276faee143abbd163fe7d5e359cfc69d75ba5ed1391c6d76cc9e72ce3630cee77fb5caeb4bdd30d487e748e8f77a9584c7a8167b4fa1f7ba6dce44ebbfca48ed3e969b3e44baebb7fa907d9bbdf79dfbe2ee92ce315bfd12c61f513c43a565e2eb9dbe7ba74a9866382b431eb0b6e61aecb7ea5d9542898ed1edf65458b91a0c1e18baa5128b469f6efca854531a952d647396fae3d7755740bb7984d3ebec8fe843d773f496a1671be5451ea530ce86d14c251421be81e8f6bc114e173e7badc89e2278da67224b6a9778ade32133eb885aebdb644f1e3bd49c3183e9573113a2485cef733abb7652e4778c5635bbd9b436fc94b4447c235ffa6ba96259ef1a97617edee3b048aef39f0b7e9b007da62a4a42dac4e7ba164b5f7a8a09f5124761df30d8dd4058b24c7d43763a3b59edf617fbf68a8f8bf1)
(br 88
(pk 6 21 0x3746b1effa51b188f95ce3866305f6e98c569d763f18c5d6e05229308add7f4fbe2628f1d8fc6ad3aba8bf48518da51b6f815bc4eef)
(br 156
(pk 8 33 0x29e5257dac5d3f51a8b03c9bb5cd407e18765ad7b51307d203d1f285346a9c8ba6a542b6d1da57334b9fa84cde4b5a92ea55edc2738d5d5ba6b8653a2fbdae92c959d3be44fa6359b38c3b2d6b4875480fb68776b1fb4915d3a3b6355162ec53a8f875086c3dcef3e528b0dc6abad045a4305424a95d0a4722e978ec6a8d61b7014426cb453ee913d6d148fb9daedf03d4cfde21a8eadac2e75da2bdae242c4f7cf0effd15743ec973adaa4a971752d6e7d6917c86079fa626ea344e5a2a03cfea4ada298d29da46eb17b9c9fa5ae73acf0ec594eec653a0a6720a107bdf3f6bb213abd25703d0b86df63a05758ed051a47428d585cf6e33dba1ba6d4c5dae8b55d9484fd2120a7493aecc78c796eeae7379bf948e45c9316719ba428b7163)
(pk 8 28 0x73950a9ac2bee9fa84a1edf25da38c769574ae8545d1e1b5043ea20edbaa75e1bcab11df5e5dbceb3e7d0e83c632a362d41218ac89eff7510eedeea5c3a47af3386dbea6ffb686cc1ddc7912c61d73b74896f83f5c87280780f4253956964874fd45764753a0cdf0ff0524937951286d599955d174eefea094fd32f86c97c81210c11d376ba5741701688a2aeb763cdf211f01592c6651b574ae04b2f4dc8e72f764a3c295770d087d6843ed738adfe1f6ba3cc66eb1e22ecc1eb9507dba6f510ec291c0b9fae31a0866c0f46aa2ee719d1aa6c090e344bbe1535ba9f3ce4739f5d17637f86b339ffc56742b21572ed49c9e0b9cec43e6bc7ad758ec6382852ee34cfe23fb7))))
(br 145
(br 135
(pk 7 28 0x531ba619cf6dd7f8990f29ca2dce672921669d14d44ec88473ed12cf517ba051d29a69a7feb0b4dda62f04efcdeeb29059bb05f36ab8d56ae87dfed713b0d7e53827f20ad29e9a61a18e873d9930c71d33ea1e670fbbdfe436e84da70bf0605a3e2c8942531baaef5da416d5a2f4290dcf77eb575aecc19db0fdc3fd3e920bfc148932d34729bac8cb)
(br 139
(pk 8 32 0x54dd1396b5d37212d5be44f12f4590c7a24de3b09e0c53cd38d381242b576a18ed092acbd37429bc2f7594db95c2a0ac31098657894d1c34f7baf685ed773f4d16e31e896195c885ae7caf481bb9e7eb9f1aa131ed76fb0e9ec96ec6ff05b14e24d4d0be37f41bcdca68b12817efc59ae27d67f94d69d8156e73f6a2dda7af68bf3e852b9ba448dc0a44a2f13a0dc26b7a6de78cbf5b9d473fde3530ef3e44c8a0edd86758d370dc2f671ad2cbd1ea25745d12ab7f9484bd3749bdb2475a8ec2bc5d62263c287c2c47e9ccbbe44e17876dd12d945c450a15e92b9cfe18ece7cfd693e87d670b78dfe47a24cfae05b0e8308867335fa77e217a937c2f8a5a42b67216323cd)
(br 123
(pk 8 35 0x631ae42b40b9a596cbdc4286ce895a91de3111a9cfa5ad1661a4dea0d8eef44a1158faced945d7e2d39e5a159c6897b86915cd35e1278dde359b815ab1c560cff4934cc446bbe4b1f3c6227607f7eac35cc62fa831ab815a5eeadb2d6c588b420b5b5cee04a7a157b33b9f1699a68ec799c696335da12e91aa3ffc6ba131ba5134a31bfd8e6413df9f85294a38ce867e56ba4767bafa47858b58c3bc517239be457ed9a61177eab1d711927eb19c318589d1274d742855751e0ea9ba43a869bad42aecde84d2aade322cc8a53af18cf13e4d48eeb1d88950ea6a9096b466356b9eef3ea57175efb1dce0cfb81448adfe52950c7beceb525d33c6640cfcfd2a835a8f19536b9d30cdeae89d347455be7633a90ea393)
(pk 8 28 0x4175859d776c91aa1e2fa294c5e1da394faff6c8987c65456cebcd05e3a4e650ed36e82fb526b2584562c0c498c57aeef33bda6bc78c79eab0c8fa88a9de5aa5b46e2f990eebad844bcc66b958568b4a19f68dd6716d96ca8bc7aacb560d76548f150b0ab5dd6df1de21bac394356bb9f3763de3a25299ded5591f44c79f4c3752f3d4bd6d3ebc6d3d0f159e332ff3c6c6507343e0bb48e04d66ab1a99a629164a3f7fa250f778cc163775866db6ac9eefd7711a94595134a75979aed96f07dba2f86ed1059026719a3dde3f65eeba6650d59d8343dde1fb5295dec21f59525138e1a6b122529970d69ae2fa1))))
(br 101
(pk 7 34 0xc6575aa3c358bda713bfd0abb1aa89ba1ae5e3a9835ef215d9bab58d50f677f51de3542ff295da8b7d2efc3395172dcfc53851ae75594dfc5d3bd562a8b9fd1ae77bb2a3d9c2b4a8b3ac5314d)
(br 133
(pk 5 20 0x148584e954de317aba8b4944bcc6bb78c73862767b5c548ea25b14c489299a7196af)
(br 115
(pk 7 28 0x5282e3c5d7557ec33a16e177b0f8a8979dbda29f16fea255346b06d95ba2ee2fe85ecbcaea44eea8ede3eb6781512478754a25d629ee9a9563586d7b40acf7fabc7ec975af6a68b2105b191585ae65c917df654b31)
(br 185
(pk 5 21 0x167d25e057c9cfd2b3c536914b7913ce8bf33672febd3744bc64252db8d5be6319)
(br 141
(pk 7 23 0x2d2c8d8a478caf63bf1ad2b55677936174b9c4bb76f30eedaee7778691f8a87d1e3546a95f7dd585081d42b5beab611a89b383a0bcb6de59c8fc8548536ebb318a59d3778d4c849c758fa216858522f6f738fc8576dd0c8842d6f7e16ef99dfe974a75e5)
(br 134
(pk 2 1 0x2dfd)
(br 175
(pk 6 17 0x1d0b334b39a7cb758f196fad585945f4b69f7b65ee71d35e9a99f67bfa6697b46a32eb7e33d28ce5d0a4edb9bd25)
(br 171
(pk 6 20 0x1bc2cbf6fa74b1e5b8582f3596f8647afdbae46f7589786ef75aafdd658e535c414f7634724c72266a757617dd56e6f3b65e1bc5f15ce89)
(br 156
(pk 0 0 0x0)
(br 123
(pk 1 0 0x15)
(br 136
(pk 5 17 0x6eb2a928b97655418fcc69a2fa251aebdeb48d4de3b)
(pk 9 39 0x1d326fd6a848148635378fb306e2965811c7be3de9913dee9f6966f495e33ad92c0bc6350d67ec7698bc3b1061a82b06d9714eecbf4f15f4db235378ddfe3947a18f7328a86eeb13af029912f16bdd0b496f6579f852f1e1b90ceb3c4ded318d576fe96045dd97a7a8b3546688312f2186e1fdf7fdfb9c3debc372ca89eedd73a2e57efae5d493a5af8d766f44a6f9cd32bfac43262ad971671bc678f96bef099ba0b73f1a06ec53aaf3ec8e8f726f12f228adfeb3ec93e8a98cc89b96bb65c44bc19f37dec3b448be352f6529cb7394f094e4a22bc6e533e8561651373a4a97ee3746b4b80bef74ec5a6e2a2e7c8f128ba3c7a798d9d2d63f5df502fdf7b57663459a02f04e2b8a67ce91d5ee4453564baa633ef57f4260a375bc3e648bf59d69783b156abb1a85eeb3f3bcab5ccea20ae2cd73b2a5c488d513b09916db44bd6a6f516f8ab6b50635b485a0daaef1326342a831385e1ab7934a93dbfadf58112f671a8b5d6a760de5a7bdf877486b5df1525a9858d4350539af6cbfd35c41790e2b9d1aea3a99b49d672ea7e374ba7138efafd4dfec1a2575ad51a6f1db5dceca960b8910d344d1ab5714b7567e9))))))))))))))))
(br 192
(br 158
(br 155
(br 140
(pk 7 23 0xe97b078d54b5cfb7b897ad35e4de4a34f35bf1756d1685937455db3d8c53de03dde4729e901fed087def68d8d59c67b75b0e912ec6bc569e19933e91252bd9ac7a6a0f22fb41c6d3d7e44234bcd76333b3d6fa80f1ecd4567a97976ce178b4eadc8e637b46a1adb33c98cf5d75bdd8446341df52d89eed9e9babaafbdd338dbbdd68d11ab)
(pk 9 32 0x26524fafd4b9f2f154cf4160f1adfe45c23e5c9caf5a6778dd213f74a788912879b2bc3ff7ebded75f7b61def14a30ddba348a3c7121b4dbdbc4132d7111f7ab09d88058dadb7de3f731897ba46275ba3447e413611addf76224fb3cef3629f3709c4ce8ce468b1754c5f611db3d2555b11480f77ba45d136fb3eeebc37fe33858b42dc33dd3e883af7131b7ed8c356494985ebd8eada55a4b08317629fe366a6657bfc2f27c330970017a75572ad0c4e1784bceba6290b858675e71b645df07837ef2de78c5d48956271a0173a3dce9f5c0ad2f6a4a9f0bcd9146dd27d57b081eb60b7ff8d1c92bac745a25ea452d731adb777532ff69feeb6c3db68b175695ed9e6b9b7b99ca4ec5aef1db70bb769ae1790caeeb5bef8a51c239ebdd92ba94b3de3261d81ef1bda92bac4edf33d58771a43c0f7ba2d75ef2ef7e36df6167b10db0cc48cd))
(br 151
(pk 8 23 0xba675ed70cc25e7036d2be4b4c3acd2532e80f1b5492979aa914fb4afb48665f67805e6b52ce3334999ae4c6f7f3f55d0cf3c33350ccea1e631627d9446bc756cfb227afe4a73decfd01e368ed24a5f1fa6a62cfc93da7f20d7a18fe3313989fa7d88ff99c193cbf1788b286ea7c44febfaf2be097bf7712bc9ad876ed35f0865bbd7af61996a0b5c9f26ef1decdd1784fd79d88d3ac4fb176d7afc74881d4f8bf8c5874dd6119bc68d5bbab28ef1e3caf19b1d4deea5efeaeded55b8141ef)
(br 163
(br 135
(pk 9 28 0x125408dd4fa082f35adaae89b53bb78fc3bba791d7ebbbdc495f2f775586474cf8cf7d046e57ffacf298b44bb0bf6d917dfd3189c9f61bfd34079ba2f89cae4f8bf7cbbb7cf74f81f075c5774f31245f7540f43c666f02e470dd624f590f27e0b369a7989235b0a1247a6270bd9e6a0a7d345e9e27227adab4b2b2525238cdfe6c69e6cdfa6bdca7bad9e3317d837550afe9f6577a77c6d044e8635c2f5754bbc69ddd26f3ec3f713aea5e0cd21934babb54da7907247e333b02f82eb0dcde3537f29be0dc77045f5a533ef75a78cd3e69e29e3775a7774a18dff21dc287dbad8313e8166a96a67dd3be5f9da0bdbdba07837470ecbbb65d6aebe4bb4fd1775b9aa7db740dd1d76aefe86b2bfb8b4bfbe75c2c963c41d747bffa8025bf29951d372d414346c6bab0dd4f8ed575f2af8dd5a9aa5e3f759063c862723b5d5641eab39765033feea4bed24aa5cf74f97376091cf6dface5d4866bf22de91)
(pk 8 26 0xde5db769c2e56112f0bd77df7b5ce528d5f817ad2a5e9dcdfb81bf4f122e6e7ba7cc31b4705da3712f3635572feee1a99b25c51af694a1628856f3b03b77c85890ddbc2f27c4bdc57f8e1991c9fb71efd22e94f38d5a1831b2d36e8cc375625ef721a357ee3045b3447651ab895d776127fa914ab0ddf68ed4d6a141b8774d864323a7d37aa10645928884f96c4b0a6a945badcedf3f))
(pk 9 35 0x5a47b4c6a928ba3acee9ef7453195badfde67f8dd5169bb4705f6e94f4dc4e2e91e3cf1c95fd1aef9e3c9459a781f122274f3b1ba67459171e26d0dd6d5a57e477b91198f72fc9f6eabe3dce5f9ce76af0dd49318f05b5d0145a953e2fccf2845ba5bf10fb6b67016ce33c7a2d68161f892388932b7bd1acb54af699dfef719ada25f4ce691ba4ba26f6ca6697b9f2ebf21b2f2278cc5f78e0217bdd19e92f6adae7703de739171e3523a9bbed2224edce43e91eed3c5f57586d7559bd33ea6270bcb44c6b37f9ef93e3617b416e74ddf363d03c5dd375a27bcef536773a356e7e33bbcdebb74889df4fa8f4de69ee70cdbd7e0cf9b1bb6923a34ab2233c5b8aedd54d8c675344bac4eff0da9b099de9358caf3f750d41ecae28d738cddf0406da6b48ba7a823d1b89299a9bcb435c9710d99db9c7a486ca6ee382e99c2f7a8f74ad28d7f02efaec3e387b24b466b0226c491acd05c0a34cb8e1f83deea95fef6a3c228fb49d5bcce1f8a57a3d766152e1b8ba25ebb4769f4946aab1373a347e7f7b5157eeae2e94588a9))))
(br 164
(br 154
(pk 9 30 0x6b9b2525745cfd22eed04dbc6ea078447f60b6547a93e8b2d5ba35e8375efe78ede3d5d748b33f59eaf8121b4de6257513743772e1d6be52ee0a6bd78bb74fb22efafd46eade2e8de61949fe68b69d0adf115bebacfbe40fb63da2db76cafc36b5ca55ecf0098bb655f59f166c4f6794917e6358ad5d1636057f88dda893e3279856c4446d45fe3a7efc8affb0e374f5ae731d1b5446d6ed97278c623a46abad0ae631722df2e5f4e1b5b11736f1ec10ecfae7d5442d35f9ab8293e03caf7b94528d653aa0f1d311ac0b6d1899f94fac4f1b4297d5b5be67738adfe60c6d5c603686a8ed15eb81ef6ada7d57c6d88affb67c921e8c6deedfb6f8e8d9f55f37976447e829493f92555dbfc368702b9a0a2d6d1990abc57365ba35bdbe523d7d5aaafa895ed3989127d9735c4fd78fefd7ba2c7ae5de8d115b57dba1f5fbb2149faaecdadf73bfc3f4174e2ab15b4297d67b24fdbb3e488fd7f688d3bf4c46d0eb747d4f8fbb2af82e01fd46e9f5e8f7649faee18dd19d775a3a468db7de8b41e3e9bae737e3de375dfa08a5fcc35dafebdb247d137d5e3a9f1babb11294696a881e83945e19fd444b4bdbd6fafc9f7d3f)
(br 134
(pk 8 23 0x1aef5126347bad92e737ada159b1991cdf423d235e8d2d715b89f19263ea56d75f884d86c1769c334595d12b6b5caace57689ed338171d74871c688b9ae143a2821c327d928e3a5dcad0aa21c4de1eb99cdd738ca863cd7ea1d23d3f5e15d339c6b0d68e3ea1457a214783a15d5fed7738ecab6e574f762f1bcc168d6f919adb126e98d1eff78d178b9da7badd28d5fa99cc0f217a8b7f)
(br 166
(br 126
(pk 7 20 0x18e0dae047693f7ee7925a3f73cdf5799d106929c4e3079abe8b1176f4f77b1f5ce60f8d1bdb27d45eeeb1dba88a094a4a21c7177dfe62a99d7fc096c9f702e75e0eadff1cc59cc1f9aa33)
(pk 9 35 0x756add6dd4ae22afb98b4c957d7e6702dda35d5c436b732e2f113c71665572fdffa45df349b63ef9496ec7d205654dc37441a7769eb4de22eabd95caf9daba8204b65c475097e1bb73f954cc15eb85f0a0bd6e896ebdb9aed2b8acfe33759bc0a8d75112957592cad97153c730d863e667428bb7750ed4b296ee6826345b2eb436fe1be2d92dd5c17b89bc45b20942be8a2e7af5e05eb7495f22e91d4473e329e7f294dd69f3cc7682054699e7447d916ab9bd5eea227cbc69b8cc45d5b2bb2badcfee7c45fad37d750a0b9cc8e730cfcdeea92294db134a12e37d5a44f639a1d3ad83c5a627887a7a2fdcfb2382e2b3bf0db7e4ba9492211c56a3af5e5bab9af945ba12de6e2b9dfbf5e6f03cef3a2f11c446cd71b0bcad7697b2942b3e330487026dcf25e37bab495dd66cf7a77574092a807f3528aa2b3eb68b3ec36deea1d22470d80bef8bd5ff25b8494dad2827d5103d4f319f10535fae677cbad15f02545acfba9f617afd8efe9f))
(br 174
(pk 9 29 0x35dc9ee1d6e821d6ea6bdad2e05a79bd09748d6f756d239b198e7fc0ddc6b46b13f5f2b042b437749bc76ced75d857feeb4103dc5155c8bc68fedf1981ebf716b8bbce22217573a08cd25b61e901e70d2e302cda079fa84a1186b40f5a517214710b78f5fc091f62d7bd456070ac853efa1590f49be1d02a13d10f384387768bf146f32d8d8ce69d7665dc4ce29e17a7d0addbb5d6d10fbaa6426d213e76828ad7ea2dd0ada6f5b1f53e8d75e62282e4f85eb68dbfe3853808c1adc96da7bcc82332db8ea68b5a5fe7ab76e220e7b987aea6bf3dea02ef9075349e2a96d1d53c711071b15be8afa73f0fdce07a35c4456d7e6f2fdfc6b3dc143b02b99bf1d7742572e8b8127344b6b4a24711d2cd0969e844256bf27cb6deea61d111531985e8bca3d702b6a2d7b13fccb635d357c05bf16debb204aee8b9cd1c7a442f3907299b3f6bc38f30ee50bc7ed711c341458cbcde9cfabdd35ebcf741273656f109ac71828a561ad942f45c7ee25a07aec874f0e628abcdfc7b7e39bd713fafdae55e700f01f694153e6d73f85e8b5fc419ce438e716bafd147ea76cb666dd)
(pk 9 26 0x15d618d9e8ebadfd378ba88315a773ef98a6f622738a39ddef9494fa2d1c1d7333a913681e40b9cf4fd75b7ca4dda3614af49e5de8945d22f0e90e2e44a2dd445170bda742a2a09278afdc3aef3a79dee8d60c61f36f8edd27ef1458f7fc6f1789f3f11077c5c8ae9fbcfda3d1f909bc2f27f1cc78a22f5d75114593f6c672bceb7cae8ebdd76e442abd0d4f91c369eaba7ef31ef5112ba3b57b1c8f1722ef71133bbd05d5ce53c4bb7371454295f770bc4729cce75f6c38baabbce4aca2b112bedc419162f5cea7aa5e66969eef0bd17638894bdcbdae71572ad83caf5ec5d6d61c62b732bf294bbded7bada2e99be53224d6b5371aead235db4ddd63a228a7f228e9e8d6eb03ccee472848aa4cfc710bedf8cd51fa88ed1aca5a8bae1ff3713e9cf1c33eef354faf944199aab51af7723e788fc0f531d5174b25ce5cde7e997c3af9c4cdbab7)))))
(br 165
(br 126
(br 154
(pk 5 19 0x30d164faeebd9657635a3c6d048eca8b96a35695b7511)
(br 143
(pk 9 32 0x1f102b586266b91e3e27c48a750fa1e279e8b1f95cc5a742a9d74e73b395244bc0f15908d657aeb9c76c2d72ca956cce8b4674d7ce4f8207d854d770dd0fe93639fa77c07f8b9779698f495cec769c848eeb5b7d046ce885d6e0ccf1dd791e6a679fe2b5287c0f70292ad2f1b1e29088ebbb1dc0b9d251d8e9f6d390a2e3ceaf97413659cb5de5b351c577cf3ed868b338d51abdbeafd130d5ede3aad61aba26a25745abe7baa6af727983b4b7835eaa545e24ea8babfd275473a8da3f8983753b94e21f5c6f91fa775dc76cd51b5da7e8814732efa99d36d0aaf988718d504e4576fbb33c8e6f3a47ce35d2deb9c4995f851bc175311b90dc85a2c769ccb07ac6714a2605d054c6e359bfd948ccee7c3299f569459d1bc371d8e30ceb4e1874dea2d97235a1438cfbc9e1d87fc6125b490ae303cec791e1b7286e9c0df0dae1c646e74145db29b07be038c17b4a156ce7ac36d7319f8372976cb7a39d647351876cdef199d12b4a25024d7ae91914e9693b494826fc18c18ec29a8767e67c7f51be3f726282851d99abd620d36b8e183fe34ef76067d45fe2b6ba9af68b702670ff93c4bc85e31b36e24743f5e9f)
(br 151
(pk 5 26 0x8f5a50d5f85e42078adcecae27d528bac2d72cadb06ea6f0dce5de8787d7b)
(br 135
(pk 8 36 0x3a8270859ded0d315fd37bae712f03c8486669495e32aa24bd85de7cf0ac859d1619dbccfa6821df55faee8bb197e678b34f9ac67eff780f3ab1afe123bf3dce1ad8d1717d64e720a11581ec23595517923ec7662b45f8dd32d52f3f877bcb225ef75ce138978caacc9e86a2c7cbc946b2103df4ae8ae4cc30a2f885df9e13c32d1787f93bf2a9646b2d0bc55633f0eb7d49067d175dc4d059e4364913d76f745d1542f8917c89bd9feb26705fd6319fa2cc40f5775c32f8d7ffe57edba4b5d4ab1e67a2c7f0f1beb213bd98bbc7c02ffeef5da87a259e533af658cb2b8c860ed9d8afc0f0f91)
(pk 9 32 0x11e702de1da43ceb869897ae33b46c5f0f8d669dc4bc19f3a8d63567c481e879ff8415b1d38a7fbc6e35f22533d1fd6ee06c359ddbe303d12cf2258d0f1a9248f85f150c758a5b1a5323fc7d6e48929f578c9830d0c5f8a0780bc4af191d5f726f7595d5504630866337b4e852c91d173ed5deae54a5de3ce3d245895be22420fac6f47f8cae4490629bb635cef37ff917ab3d0f0f94c6c99171d9bd1a6a3ad7163c7526aa3fcc7604aa8787d1eb4e9e2c08df7dc89b5e373a09d0f1b9ff532de1a1e6308a3e95056062c5fa9a2e823b138a3aafbadd235aec4f9b3f23ddece47bfd88c615dbb54fa85e7cb913c9f229aa3576e912f69ee46d16238eb7badfc06d4cea7d1771469f576d3bad7e350374fb8ff97e4c4da0ddfe1f5ff8ca7b974983823f33e390d1b47a8b245d45b3d7ee2bbbac8637edf49071c0f73a1e3517d7b1d9f4c47e261f3f99c764a06fbee9528d68f1b3fa4a626f3388ada1)))))
(br 135
(br 115
(pk 4 12 0x672b44aed52f18eac4e44b10bd761f214d)
(pk 9 35 0x19c4c09326acb812f704fdbb611acbbad37a1e8f7f9ff94746316eb1389ac7be52f655b4d2cb9dd61b8d68687c8d568b2d45d7e87a3d5d6fd128829fc37b3d9417428da1ed702d3194652785d68f13a2e159eaf87c37c294fdf10a4ff6517f2882969a8ceca365a1f17d831a9b312bf39424280b35ae7e098c4b28481c143ec1a9b5df345f6118ff84cc6f6cbd43ade8795d1fc5d0451cabb43cb4ff4c9b16df13e19ae7022d74b3af68b3917cb203c6e1d892b876886e085563a665eb1050df9320a19ae2d26d3c6a57514291873f84e0fad3f35d362e2f30c318db945f6f8d856e76103cd50f0c76e3c891f32c5c53a305d60e2d63cc567f1fb81067c4bd16c97ba46893348be671acfd073502a4a19e9b813f554b23f41edad9ee77781d12bd9689d05be7f159647c8913d75b07d083f0f1d64ce54dfe0e892d9f8b60a627e55fb09ae6b3fade7dea2279bf8cfce209fd58d3d0886256b18bf265169e5d2a98d4bcc962ef67945c82b277699fcc0f3adfc863c2ca194bb39ee81e761dd60ce46775ef8ba2b18e2d0f5ec3e1d3187c6e362c99c85e352e8b5fc120e10de535edb9c558f9a9f))
(br 180
(pk 8 26 0x467307c5f45b0b15da1cbb5bf6cfe2ab383f9e1781cff4c557369ea79477b17f99e241f8a7f959951e842f2ea7cad167f510d3c97e103c5f0e397ba37cc7f9299cbdabb125a07216259705d891f308bb925339cba4e0f9c89fa7091127d727f512b8e79d242e87c1d89cf285d66907f3ce76f96fccaad3d097b7315a31cc7931a78fb9ccec924f2ab9ba826cf7389c7df5442ba6ef5b1ad0f3f)
(br 99
(pk 8 27 0x59e55dc0e1bca03f8d891e77b198a2ce79b9d1c31318adce8e0f7696a8c4cace5944b88d87c631b8768d6b099ede878be0fd291d08a712468b98aed67b0a1e8f37c1c888e8416b2b5de147330646ff5fb122ecfd44ece369e892a9c909bce74c8e8b46badfc5a0e2f2248f318db0f36d617885cb811751a31f575afc563a95c50aa561c8f8b0ae9857fe5b89b42f47afc85a79a7b94683b9d1c67462299fa9689c8e8b5375a94851afe4c8d2eefcfc8931aecfd613e8aac7a9aef1898accf1a42f0d7589dbe4cfdb9168e3adda1760c4438dd62b45df84d1a0a178cf370e8f52b29fc6ceacfb66fa173cd)
(br 198
(pk 8 26 0x3fcc1fc6c225e220cfa091e2387d3caa2d27cfcf1a304e3c1d9ee6ce1f8ac5e78ce4aa193c19f23ef62b7399c7ec2228467a3d3fde3fdc9384d564667620fbf8cf0e67739fc59b7e684dff941757b416f931fb980fd5048ee22b45c6c45cf8169eef69c4e15a7c1f62ca678911e565561b0a0aed07448fd95362cceb746cd3f4e509238bae057b6fb9dde4282cac73fa2dcc8c2f5916e1cbf928979099d1710f3867469333490b9e6826ab16358ab1e09a1826f99dbc67ab0ce75048e6c440ec4feca778e2ceca2b47a1378d6c2339b7581e7f0739e6c64591b4f73b2b3e1e1b30bfbc61b4702aa67448babf2b1558917cf4947f358570aae91b95de87d3)
(br 140
(pk 6 16 0xf937014aab49087fa93e2f70151ea73349f2130c5e27c74db9c9a085980db3ff9b18ce393abb95d058eafbad449c17df9fe1f755b5321736bad)
(br 216
(br 63
(pk 8 28 0x112362e4d7fa999a46b1b67b7d6e5a5911a4d8445fea2ae08d1451b623192e18671b3fb9b9d4dff869288828b5349c9b7e308c70fff28c98b1e310ff126b3e1e09be56b293023b6c8acfe0aa8eb439db1b39a15ecd72b3abf8ff1ab4ab15e56c9156f1711c30419b20a4c598ec846c45056aabe35afcde1f4351713e11689c2510af635a251ab60e222765c029ad6a4a4a6f27440e890fbbdcedf75afd94446ccea2b730f9b12f61dd2f169acde618d38d599dce61db30a16f8d986a68bca275f8882e097dec5d1145d6c51b71594c4e7fe7f8f01caac2275f939ac626a3e16ba4d37d0b984c7d1ed3d6c45142b510f877781593c2cfa6ffa5)
(pk 9 35 0x493ff369e92bbc7682f945839086f3fc2e4ccee7010756c607532abc646438465dc62e0990f51581ee72ef0a2eb8f4e4545c3c7ea990d28276e4e71df14dfde33391b9c6c7682df620745c76826f235b8d2dc8c1c5e32f0a312d2153ae85a33eecfd3191fa872106d05611385edf4137ad8dcd05ac6c2c94711c6d8592c48dce8dff076618bd5048c6b67b7c0a470bd6dfd22b1a21c58d7b1b6fadcb45d17c9b3c5afd169388f4d163ae1a543d1737a685e1d5763427fe46a2e4750f877123a9a29c98c8dfe272209d2f66d42512272c8b302bbd4c17bf9560de1d307738576cc330c6d685ecf45d2f05e4e22db8f116318c2787fe47b0cbe1592e2bb1f920bd1f0a2df983e4dff4a31b9a92576278be8d529b9918be36fe2cc4705575be855b9c57bbb0b3178fe3e8489c457f84c2737f16655c4b25ceff389b138ff76738f6f9cedc39e1d18518c7d898631933f57e22ef61422f6c63a935952b9cde8f138d80e4d9cfe8334170d863176db0ad28b6499dcebbe68f0bd768c685560bf1c05e14e64cff4647958ceb642bb4274ddf4a87a6e5))
(pk 8 24 0x147cb21ba4ab66f214167918d9fc57131ad6ddee733f326b126c59ce284e99bea5ebda98db888bbd12cfff14bfff2b95367a2d04ce928cfcc1c5d0aeda246b45ce667ca21e7468896e895307468d6ff62ab154de3682e79a3393efec63082eff15c59b25441d84ad1662e6cf13e8c7ea934a0f98dfeb223ca65d7211ccd1d4eab59e050ebb4de0158dc93e270174642825779b7c057fb5cc76e2d0f98cde826c1d63e24ca5097a48be422b5da3b45993ec90da03a7c8cb23e2d53574983ed7cf18b3ffc726275e636ab650feae3b41516f10bd2f260dd088a6b1c93092f62b0ad92cf78cc5ce2a2c8dcea70f))))))))
(br 163
(br 154
(pk 8 25 0x30c1ffc43070b2863779cf756d648da473eccb9e0fae6cc41a3798ba27cb70c4bb9d0d5ddb2c24709f5ae713a26bd0a8f3742fd711df22cca883ff0746d7cd76f93e8d47b935cea59f8f679babb13ffbda537e32ef843ce25e3174d98b2d7caee7dacf97f9e216f45cff52e25d85768babfea8d0be09bf565fb9ca586e6cf4591784fc74b0b3f99fe0f115fd281ccceacf41b7)
(br 184
(pk 6 18 0xe714aec7143b9e920743759c4ec59a09cd158eab78cdee7df03db40f39d3648bfa4b5f0a2c8c7eb7)
(br 166
(pk 8 31 0x2f85aaf2fd3fbe8a3b17ffc37ae3335dbc19ecb8d58dff7295dcfb31a2e8d650bd67c66f812aadaec1b8c13fc1e45db957d48492a316fbf8e412901375fac9429ca9443f6bde93ae52c773977826f1c585ba5729749bd698a513b4cf6322cba518b90157817295a3535c146f91d3e05679f6af1dae91aa2e5f1073fa94ba2f1a714418da0817374c62eaedca45292cf22ebc76b894eb98c6abb6cf8fd079c415a7c1e8ba35959e7546e4968dff91f3)
(br 210
(pk 6 29 0x85528ddc3517ec7976c91489cba8de8b45734b4e82474f99e8b7e3b480828dd271ce1d7ff3fd497f0917d76b6b1746633efcd48c7eb707)
(br 174
(pk 8 26 0x37d8ee715897a0bdd46b08d9145e57c89c7a88ede0af075e751cc57fdfb656e11dafcd20e44f639ed2b0af0d316998fce625e7e8bacf6c9fe92d35b97e1daee257adc441e9794d5f1203dc50c572af8a382b8a7db3d0444f3f44afd8e092e7ea610fc97999d4a27eaff74af2fdfda4b38c66b4c2de57b9da4ab3630f5dce2f4f802b08ef8be5d67c44de84abc66ead3c567eafcb23293e0ee7227bdbcc7693022769e84ae5d8ec28b85fae363f5ba12928ed95da8bc573bdd17466c73dd199b678374f7ceb179bf12113e6e7e1b4329f50dfaf5e09f064f85e3f821f88b4dbe6efc9bba889681217abc1e73b4937013cd76d3c4789c47e6f42dd)
(pk 8 33 0xbe5315b6b4059fd2297c25162b3f59e1b80abac38645a15dd175785e52678dd36f8d6a49645d449378b74aee8b91c478d510bc44b4cfea426a3b4863f4cf6fbc74c76a8df94c6a5a1788ba965e321aa8239eafbfd497ba178dad23b4b2b028b494377f1473368ab681e434a4954cafdf37f096b99ce891782735363afd94b6beebae2097091496bcf138afa3b4f13a9b7f5dce82a2bf025d7fe9b986ee8b9be442f0de389790baf114f085abfa6ea2ea2cb242bb549219ad747569e893506e296b1dcffe2e95fdf2ec9f5750a8b753ed5f048b17b786a8dba57c42a7d9ea2c34685e5adf3521a0ba908b33f07))))))
(br 141
(pk 5 22 0xd517318cce4a44e2b78d7702a35846d957e2e85edf138f5339c5)
(br 156
(pk 9 32 0x1e286d6a43a988a75d24e53727ea6e338f0a350831a897999d5bdce2b2609ab99cdf9e07ab3f9b5917859245b9532d06d5c56fd29ff84f3d1bcc0fbe0da922532fcdee7559bd106e9415b4a7cf0a24b21f739b0ec1e73a273ea8d1c9106c7e281f36fea41f5a56d7e8a7cf7cb416504daae7b743a37788be07addd6d395556521abfe9a0f785f9aa28eba56046b7b4aa269b8ad921af30e6f73bfcfec2c41af35303c65f4d7bc2df5fbbf28428784b98e99deea2ff52f0f9fc9f615b9ceb8e4dfb79a14bc666a72bda099d97bdfed72a8ec5d64b087dccfe8b462903886e4984efd769278883f6e46dad95ae627ea6a10cfc08aa169d94f8e85faeb0881551fa850a5add1099fa44597d154aec67211b11e2edceb6f10829c729171aea3f56eb6aecd5afcc0f0be82e6cf46ef8f)
(br 179
(pk 5 21 0x1dbf19f028b17476b021aa37b46d0f0bd7b5da8ae215b16fb3dae63)
(br 155
(pk 9 29 0x16af68b98667baad1fcd16938eb76ae5c6dadd605d17749f467ee10ced137c1e3ab1828be3e99c6c6d3dfaba17b3927758159dd2d9398e93ed3cc3422bd717cd83734896e35b5eacaf4d5ecb22f81e47178570f0bd89d569f1b09f0d174285e21ddb644434b39d3ae0159dafd544563e45ce66bab8e9fa1788ba557355d512ac694518fa27352ddd4748cbbbf09816367ddcbb2939e369869f17c334488edc8e5ecac3e75ab2da7d4f9a86aaa19c856ef888b4db1184146d6d36054b5be42ea7d148c5f6ba2ea249e3e912fd69dac2e8aed74fa881e461bf913f146d1693e4e3e03c8d6dd385fef1aded0bf7d1f6cb4ecda3ab69ff845ef0b6b175dfae4ee0f06d35bdb343edd81576b6b24f7b46b1b2177ac82ecd87877ab8bebb53e7d2164a29130f01f84d45efa8e63e928770f4f96492ebbda3585d8a96b2bc4cb22f8d81ebb48cfac943c5636b0b4edadff49309f6348782bbea7c7d772cb4e45af735aea235a28bd48b49f574a47436a4a3da1fef87bfc62aaab1d86fa1558a4cdd253de31f15a1e6c2fbe498c6ffd713e2f09d130e28bd8fe145f1)
(br 173
(pk 0 0 0x0)
(br 169
(pk 7 34 0x19e6d6ce5544b2a35c4339eef3139fb352d6e21db739efb4f2aa24fbfe22ab1fa1e7bac626da5885e16fbe841ad441814de44f5ec34a890ca47e6eb649fe63b340f3144b885e22bf7543d084d42cf6d6eb15a246763290eb75479b645962ab5f8fd1ae2ea17c139d24e6e4af2f90935)
(pk 9 32 0x7025fa18af8275a92a945bca397ba4a286b78b0eff8459333753522d97037c18b4fafd2d6c1ad2e28d5ddd56ee965e4362130bc6e3dd84af334b5add691ad3eeae2bb90cec1bc171acdca43eae99c96b637b04d9c2f7f2bf5c32f5b5c89f167f218662f4696bab8dd8aadd22df622d4588ea143e7fad7bb4e17bac5c4313e74ce85d12bac3afb65ebf1ada76b85e01274de270e378dba1bbdc843e4427d7e85cdec2357fa771da8d2d0dc5d3ec8498e05167da7d1abd9d751ad1711375c84344f2d26f293a96b32c113e6a22fc4368719bdf627cac436e1327fa86a63979fc5de67514aa9099c6647a90697da7cdf17aee3195e2e2cd8616c7a39847d1aea4791b71497556af2362d0f116a437eea0bfdce57decbd913fc2fb731bc6dfd73dd7faed1667d0f8cdd51a2287c49d46d768b5a4fd468985e22d9cf099cedd16673f35c4593175e32aaed166cf5a50f0f8fcce29ff3ea3517e6630bdfc0fc4f8a5bb5eafb2ffb7c3e61b72dd0a3513cc1e1d14bc67cbacf90a249f6badc522f23eeebb3682ea3fbf06ce9171aeab76f89b19a59)))))))))))
(br 82
(br 202
(br 126
(br 163
(pk 8 24 0x4b57c4f93733afb7d8e8227c658ffbeb1be8bdd774ba64dc5e6fa0c503dd7d77e92bd0caf21a2b145cdf314b528cd8e74a5bf976394889fee3336891f99fcfa092d4d1742eafa894f268dc33be21f4d79be2f0a52c87d2df8b7e418d25a2f506e9f10334d1ed75290dc7ad2d12aee59227b9d8ec346531b29f530da62b496e7965167ecd8ae8b2d1dac37543f5c4fcd06d6bf138a6ebb9f6a26f2d7561b2d2a344f9f91f3)
(pk 8 36 0xe74f8bae7e9513bec32ca1e522944fc7f15a45f57d3736d751e66fdfaac1f712614c5178a5e68b8ebfa34e6b4bfe96514b151ade0df3ef3994d791fe3751d2b51252ea8d1db8a2bae586d88535e3b559c89b89650f6152b993e8c468b6d687abc5d6794ae4d4295cb9011d69e85178d476a58bee24b1b57124bf62ab8f4125eb9ae6d8687b7dccb28ba2d30d71c462aa7dcf6891b42aeee92d06c1bb9435a713a6b2785ebbb7ceb0c4f9d8757fde27dfc73173adbecbd373ff101ba2d3e571daf626d2ca32978b93c4d1744b7dd236c45fb923430c462b5868d125745ddea4f529c10ba6f1d291cc7ba40f0fa4ae7cc629171c1b5a52c729afd1cb3229a7ded6cb0c4d16961f5145d04ce8a356385e553f))
(br 114
(br 140
(pk 3 5 0x583b0c6ab6ab)
(br 154
(pk 7 21 0x5217b0c56d91d366ec54fe723b5f457f2af2cbf616b5b2db0d9aa82b71bc215ab2af4e398d955ba515da70df15b52967bc3aa9c2df730d9573e59058ad4aab69e281b7e504756e879657e71d70b5a2adab32bcbf5ed5e828aeab7dde547cd9f7d6b95eae05a2d15c56e5276aacfe7d8a4e13645db06e2f8f)
(br 133
(pk 6 23 0x39334ca4aad97b99d5e197d35d5d1baa233b4a79e0fe1ba9d6b2151790d120b452bcd95f1fb0b3672356c91f3)
(br 190
(pk 7 31 0x23c1606027d0bd1b36c788cd4598350f4a19e2478d73dc0873e913c4bcdeaf420c59b3c33e9438ca12db755fa1adf53c8b3b416051c7b8b6b62df5f85e868d2074343c4bbdc626ca4545206d152a8d63e98ed077215318a5b45c773b5cccaff3)
(pk 9 30 0x1daf1b55abee2b71511a94a50edf64a1e521f450599765295ce8f5b814a4a882741ebc0f56530dabd7eab2bb62347ebc28fea337b886eb6df759f56f8e57ab81626e765575b7d0f0f94a257b778e99ebc54daca438621edc05954df12df39b2458f3141ab2adbe59452dcd9574f5c37dbc70f9715ccfad57789799cde52c71b6b8a8143f4a18a163d928787d16479743a4bc2f5a8f5db8ac0a1a2eaed43c4bd7e17db0d694bb6d52bd9c35f795ebd85ee25991e35cf1da47be94b2aad8ed746661990a0ed721a29955b3cd3a30be35b6a5525c8f90be66482b5e5577b2f6fb0c1ff91d7100f7de61c86990ae9cb4f3a99ce28336764b4f7b5cefd8be0715bf6b9b63adc2243beb4ee40fbeabdae562aca8d73c8b4117cce2b5377b3d95185f735fdb15ccacfe74a0dd8e5daefa69286be619fcedef9d6285f1c951d9556e645be632494e9f4d8bb56f985906ac3b1d197317c0bcf3923af8ff7)))))
(br 120
(pk 8 25 0x11bf6cbc7b249b54eeaba146bafdf74e4d927f15e88bf429359ed927f65c5a0db6a54b547b4f4a0b50e4d5e28fc678c93456cfc88f1d0fba4ae3f19be568588ccfa2de33e3cafc429a35dc547666363adf52a2ee225cde47d1649fd1708e2cf5ab54291baed8dea51f8a9fdde29af0705adb8cd02d4b86428ed14374dc754c5beea21181d48174dcd4c92ae9536a972ca1f6acf612ed67a163c8f070b2fed86dbcf7c77ce5)
(br 156
(pk 8 20 0x4798914621fa96b04bfb651df1881fadd8b4f552755fcb17edf636e5f8739759feec55cca51ed9e901fab4e0a3923e89b37cc91ade7bf3b73dfa919f312925ae19cb132b9146afe198563e340762a5ca56ad757d97b7e88e71eb74492783a4969ccf96d74244ff65fbaa582ad1ee33ea351b196bb0a15be2bc3187d6680b9974b425ae7ce183b0ba9ae4d7615076214f3759bc4df1373534e543a6d5f6499b4558b0c63c4331dc275b629962d5b71d72bf561c96de188777b5cf72a8c236fc73f6d703c8f9e5)
(br 180
(pk 8 34 0x1b16a33eaaf8565e9b87697b9e57cb2400b3c3eef8bea2c92a42c55b2d6ac26aed945cb438d7851f09e15b9d459fb776df57d6a7559fbf10d684e8b9d1588ea438565456c914eb090bee5737968ce34310e5d932b82e130ae55b8da2e5bbb8f01d8a151737b7c3e15b7c3039f90afe0a7a2ba5764d4bb7d9ec2bbbad1ae7945592ab02ed92d61adc3e1d8f41379fc7e8b996d95ff6479fd152486e6f2364bddae2b02e576f96991767526d95b9970f8ca3438756b08fcfed75105)
(pk 9 32 0xd93efa96abe059c93564577e758d5a84f7ce3f21cdeeb41639bee2826f7c9b135176ff1e626a92d5a8c4adbed3dce8b2abbc2bcd04dec7397b95edc130f84014d8babd85aadcec76ca34e56eef78cdeb52d5325ef9062d5e26c30f06c3b9815f221db9bdd682078d61b88f91a19cb4625efa6b8c78bf2a8b2ca1e52f93791a688e0a3c170a1c85a5a3dd55e46fe710c6fc4d4b95d16c37ca1e1c8f29ee4d89456d3af6a5cb49282d5e2b52e861d048d4c9bcc9dd1f57cfe8f75a2c6c96af2fe3f7eec0ef7249df2d5fa2e4d751d52618f8ac8bbf9cc99cd5d1fc49a45f8c695e960a6fb0c4cfc45fac28b5bcaf13b526b7e885b2c02cbaf7157c89263a82c73795e85365ab263c2f967bc334661f302d8656d3a8e51d61465f899d7))))))
(br 222
(br 114
(br 143
(pk 8 21 0x3bca4a71e59404f90b1eff252fa3adee523c74be1d7bfec8fc2638809d5361f72a05db0ac7a758816fea954c4efe1f788fec56e3acb862b9ea3d6d4b96948affb1ebf8b57fa605f7d794c5518b73dcec4b2f0e2badda71582d8e7e0fa94357b8b7d74a4d205d37df29549fb0bdf5b5d817434fad743c166fbd754df881633edbd3f8be2715fbcfa52f7af39d840f7b838d54a46ce4faef3a1d1b43cfa0b6244aa6f703ccb90cfe05aa8f7bc35365baf38b11eb929c30742d6dfb61533f18949371e5a5868dba0732e2a075ec36161c63a2036e540b2cc27df35fbda747be986dd0b5b642a65ff629070876e54a5079ba61efb5d156db384c27d6b8ad0d5d89cdd32e67af209fcd)
(br 155
(pk 8 37 0xaf5e8ac39633be95438d9795e865dba70ecabe56aa7ee7aa5de306ca6240f3a57b895eec43eb38cdc9bdb80f5bea14a975ad7c28769436a55bc90b72fdfda277f752e8cf7065f4cc1fef3d7b592e41e8fbed5886ab272592fbd0f2c86ad7526bfb5926be7be45d2a92deadd6c167eeac4e1dbf3f35c54573391a9a1e3552b67aa5c25da0b1ac5a54afd2caaef57aedf50f25eb877ace3ed38ef8ba2a8edf3d4ebc90bc67720d953d0eded14afbb5b7b708742ae7aa404c2a4fc724e3e8437db73e78b259b47efdd5cd2f6ab3d10efd4b95e7619c2a97aed6fa9964f7c2f9528de5186dbbdc50d15449650f454b3d3e833e0b2180b33ab2d12cd695ed5fb1)
(br 179
(pk 9 32 0x5bc70ead89d9e967d0de2b2adbc482d150437653136225bd490a42ddd7885af0af794f502b62358ed8f6d6bf6194bbd768ef630a7d2165b1d89e2cd4acf0bc4e879efae3b15460646b5b1a48f6be16d665c5996476a259e667d724163bd11e8d8617bfa36273eaec321744bb6b827d23cdcb2d712c9c834ab95e1689679e8378a4bf723c65c4fbeafe0ee3afcfe5515a6e1bb0ad9c969f88ceb6b91a1e55af6bbe6d934afc5f378dd86071f279b097894f9759d12f2bed25fe787ef5ebcb66ac2cf12f5a512bd2cb89f4323aa446cf1d44a7625dbdf2dc50c6df533ded61a254dc768a36527ec707437e4fef3afb8fd9961b9edde46212a15f264aefd9d679bef961bab1ded67db32ee27d722deb9f4f5be8aeab496476e2f944af7293fb1c2c7a6f235b778aca51504b6df6265d2c774a35d6ca44bd12bddd4c436fec73d34fbe005c50d1dab48181971edd)
(br 164
(pk 7 30 0x14948ad9625a7a3cae87b9c666ea5ad4bbae0ad23dc89eead7bacf42f32e89ef2caac7e621dc731cf4ed128835eaa1b8a194b2edafb64b24baed94794f7b4aa7a673144acbd146d8e9b85b6ea3ebfaf7c31e5c17f2d9bafdbe465374d15558ea24897a557544abda29fd8fe371)
(br 151
(pk 6 25 0xbe6682b73919c731d48ab4f7152ef90ffee17ccdf292c11bb0f3ecdad9d56196296b52adce6f63ef08ff9e19f785eb67a2b)
(pk 9 31 0x1a7855379ceb4f37467ef65197f41f61826c96e2a50f0dda4218cdb875ba17bdd850f47e392cdfd63386e24dd0ada77c671d3bebd545d0ab5e6ead2c77a31e157b7157bacaa6e9bfef9e0552bfdaf07a7584aa1a65c77cf6570aa186ef1b89ba894a7a8ad561ef5ece529a272a8ca1e6f9517584978e7e6d6e7de317b9a2f8d58ed752c926c4a490bc3a4e71eb754f47e2277fbc2acb95d9e6eb90b72acedf558ba7a6e8aa8f67baa65c4ee4574a0a79a8be69fae0e3cf1902b9d4bbe6f4ddd5c4dfc71bb61ee6e5afdfcdf375de557b456e7174371da4a6f0fdebc682ab15585b2e2573771c85a5753fb2adac8ae1c956c08edbee2895a5d35525650df3e74c7b6377c671d71cbabc68f73e677a5bab0e559cd1c6d948ddeacb82f19a3d37e225ebb4b2c94eea4ad5122fb978ded63aac6ae7cf5ae541d75721b47b270a2594566eb7c5f2691a8e55c0dd49975457151599debc6837e29153d3f0e2377b9bcceb5723f1b7f5fc5b721f15cf197a506def6e5c52dd5e2fa24fabdbe4aa57e799cb2c22b153fb1))))))
(br 120
(br 106
(pk 7 17 0xb5b513466eb3cb58a53339ba8af4279453cfaf07d6428e7a354d592325a8fb8aed0e5a8e5e83aeef757b3ca99e1fdac8f1537fdedc04db2129af778791e7e056bdf43e8783b5df2367f3746ec55b1fcd)
(pk 9 32 0xce3d466ebd32ebba3576f91b19a88dd8f0f9eb3fa974635e8bdb509c4874ae1b9d68f28ed1bb9f4c3b43112bd13204aebb638cc6c86f745f7c6e87699878f47c6126437b8ada764b5cae2d4b38f65a51ba1f1969cae272306eb978d7b19b79d3fbddd24345d643f87d928bb9f57c7baacf3eba465ee8919b0dfb2a479f95eef73b2456df204371990c55ee7f1faec6cae8bb658e1647816dde215ebb6f7ab4bfae946a1e8f05bdc0f3f8fddf3428a6e46c75dcaedd45e9bdd923f47db0671e9a9299cb5f195c05fddcf8e7a46a14437721dd1d63b2f6f3faee3f2ba2e437bb7596283a433d2b936189d4a593943c3ef964a974d05ad8d8fdfb150e072b91b1c0d87326710de8fc5a8f63ea53db347b84c254af8f039d67a763a6e3f2b9d038ca3e2930541e68aded69ee7194295dde9b8d58e3f53235793936d81708b37b639f187c32861b9a78e3c8a0b929fc0baf02d9c724c3d1922c7b93a2dd3a510c77bcb78e5347a36edf8574d268f0098534e7ebb09dfb0debdc8df2ef5b45c4e1df1b7))
(br 126
(br 111
(pk 9 33 0x14947c532e571751226a577a8b3d3447954eba4a59e2ea30e8e35b22a2547adf30e85a6a254d493e9659ea5726245c322ad664f74976a951e7f07a250e50f8106f560f9af35c0bbcdee92653228dc4dae7479c6db3d56894dee92e86a51cf3eb5c8b1e0b23c7cb4e1ba487ad37f323d4c5d92842c5137292991699fc52503caea5191c93379c49b438df2ab31749d99e47c5cb5188ba3f994dcbec62ab78c4c872c2661db55e53bc860b7278ac4bd691ad1e3ad3cb4c51cc490ff186a3e4cfdf83ba0b94fdd469cd243466f4940f5598a5dede87b1e0b7344ba40f73bdcaa73f1817dedac3e52969ace5323065e8373547a690c161f338e472f57e1fef619dfee85ca4e87a7486c453c9e3de6259df48876ebc7278b75e4db171d87b02e1b9b2fddddf221e1a4a537d96f899f947aab13ef2da94b2bce9fd12c1)
(pk 9 35 0x117c6df759889bbd8e35112875eb8c7ed90f685c37114876dfcb87b6ca172046773772efee2d3384de9c5c7e435a5ef5e753b8af40a9c2917822bce96aee894eea55b0dd1295dd6a4a67d05c4302d6c0b72c26b5a1ea517f4e05a931132b8fd1287c6b448a27c6fc1d8f3eaf6f6a1e1f5b52964ae43711aba4ce3b0e37c9f67a8cbfcbc2dfba2a17bf66aefa0ba54d846a53a5d8eef290b36487d4b9b0d498fcbf416700946e71d927b217fdbe4fb2be2e059d36cce267dcdc5b3394c54dc7eb438dd6477618dda6e8917d3ba08ebdf987a6fa9b3c8fbb43db355a702ef7b669cea17af6394d193d94f44a57712942b2f74badb23b45965b3d4b3905e1853bb478fc5f2cb8a95e3190f605d0acbefd370094a7918af39a639856f9546a3f3a5da0ddca7d23b1e31dbf748fcaa526729ec752804a4f71438cfb7361939bc2396ab6499cb24367a29eb1dd637db4129075e91a49e6537d06b047b6c8f08de4c3b1e411ed4a37ab86f7a4e37a99e8587647d223414790c76883b5ec751730ee91aed6e141b3a748eaee2702e672c89efa953723454175b1efc0be394b661b791a3d34c5844c16d9738d))
(br 156
(br 99
(pk 5 13 0x19658b49b65856a5ab09596b1e2d61589bc858d16cd1f6fe27)
(br 171
(pk 5 15 0x7ccd1b2ba98acb211e566d69926a130e3275890d72a5856acb57f)
(pk 9 30 0x44fec358f6780bb16b9fb1ed24b1c3ba70eed7d6889d763be8da81e9706bcf652dbe478a8d6dc30b2bf6e61d561f5b81c1ef46254e063dde659613c706bd4cb7c4f0a7546b2c10740ba15aefda5ac0876f8d3cd52d1e8acf7e0aedc3b9592826c8f615fcd062966ac7eae63264c7b7d36d89795d535bc3a963662b7735b19e20997e679ad937be4b5a7964ae32bb46b013ac489d92e47794e3c3489cd56e5a5fdb1ed2f0f8a8cb8a5a3035e67471e6f42b2c3b14646dfcea4481f951e216d5d4552d884776b444e52d326f15c2794c6fcf7eb329396a5a9368c7baacf0155c5f874691baa26322ad95daddc5cd89d4c6244e5113ca1313b2c2863fbadc4cb05c7223cd79bf8d7eacf0fa3d15b22a0adee961ce56dd6058d5bb89d5ae1f1569d1e05a2448acc8874bc4e45bf6f91ade1d7f12fa9cd2ce6d56e573f89dc40bbecdf9a715b9b1132d956ab75f98a6ad53c779304de9d73c4e050f9f6cbc6dc4a71e2d2b44e6732b34bfdf017655b478aa697e4f0a15991e89bf8ff2ca271622b19138d8cbced4de44ef85669fe28279f)))
(br 180
(br 124
(pk 6 23 0x43cbd5cd05d63b1d5aa09455b232c2be94f1592c1761b092dfcc3322d5b3f2fe8a3426ae27)
(br 103
(pk 6 16 0x4e08ecb43b51cabb9d5fcca376c95c7f3a1d90b96d44e0f990b46caebbfcdbbac85df)
(br 96
(pk 7 23 0x3acb5b8d9c8c2666b950e5221f79f45b1ee67a0f954af7d1b4503a93973612d235aa3c9804f557117338d1b5872b2bd0a7e3d2775ddd14b22eaf652890eead4cef94ddeedf0c346862ea25d4ce52b3ef91b90b4c1b8535c4ccd1ae79621c78b5857a1be621f5a0e5258e6372313a9775bd7f)
(pk 9 33 0x16ae6ef8d6394be44289871f8db1ce5cd870c8b56821f1eb2eb65bc791e6526ab412ba504b5924fa1f0ead30edc1f004548f7f4610c464faad51f172972e3e6358106c233638d9cb0e150f52f412b243e2a7f45cb4e8fd6fae18f51335f28fc556d57447545e3f64205045ac3e2a21875c610fa94f4ddeeb565d6ea5d04a3fbf17f977c33f28106ea844f567a97736c93437c91e3e7f618ed04af7856f8a8fd56b72dfd84d8eea3b0fada08cbee1fc3314694c1ccee70c930f68510e3c672ebad04bfb523ebce7df0ec6999d5fccb92619fb6658ca82547c6a5ad947aa9b5fb1ad76eab151fd6eb4ca850f6eb1da8be7dccbbe3f6cafc172b8af41235bc2938851d535dfaa974490bfb5b9d4174b412b7c4e47df81f1991a2ae3152907e3cfa52ec43a3b2944a65d4b964e5fb327596204d91bb2c3857591b6e652710f7c99d7e418f53945d56eb13bd194b7f0dcb4ae09))))
(pk 9 33 0x117eab3e82afbf14acfdba9be465fddc5b2463f858050d51acff2d0f0ce3ce2562706b7d8bacbd7b67b8838cf743eb59ef7392a87738ac0e16078bbbc625dc99cdf8bbdfc3c2b1e7382d9156261d9eb49550f158daf672e747bd3ae1056c585f2c36c89cb51e1dd5eebce6de45fae698687e50324d0c6d4c96747682d932efb9adc0b0e96a1e332c6dcce44c3b6f613082a2f86717f02c0a3e388b65b08ba1c7ae4c3e6eb412da5ef8e96d17297782d7b732d04b3c5a97a73f87a8ab50584d9d5bcc3050edfcd19eb484936482d6a54e2b72defad4de4e573292cdc78fc436547b7c0b4430a15f668f4156a335b4b03e526d12b9463c5a7f1a24b354bba56e20d25338971da2b37a2f7701c9f141209b2cb99fc7ea6df4259e2a0520c285589cb15431b16ef8fc0ba720f592c4ed4bf74b7c9c417d0b16addd63ceaae19ad43685e6264796ec25ddbf794de8ba6ad5b2a5c4704ca74c3053fbac3bcc974c7e2d65df32c797eae2751afd7))))))
(br 212
(br 126
(br 111
(pk 8 31 0x11223f19a7a2b4f78c8cfb45d56a5e6692eb98d60bb9e8b1e0b29aae40f01fd253326f494404caabd1ca910dcc16dadae99f44869b653670e9c321b4f314948c65e8774d2d6d4517291d37bdaf9702c26da652f719c3ee48f46732633d1cb6d6b75e0fabc2664ce0b0f61c6299d7337aad6cfb05df25cbddc80e1874012029f146dd2958ce05f3ca0a4ed9d08c59e8f494ce21aa8e93ee242bda5b9a2899fd1294c1)
(br 121
(pk 5 14 0x2be7ab4370bc2da73d57ce8be1d46eb6111b78f695b296f7)
(br 114
(pk 8 22 0x14a53a6a44e6e97993508cafd5f3671d2d56f19897e96c7467d87db1d12f72c99679ffac6f9d0ca90b30d4c0f6b9ce5ad12ab3f8d90b4f193ecaaf49a53327a33def59eeaa7be4909cd48676b1f54d8519a79e8dc5d78d732ecf5a4b22fa9f34b5fa6edac6d8464fc7a1f21a02bb7b535e35250f64866286f6b26eb9f4c21fcf1e8d94bcc375246514af834e78bed713b89f43e74e61ba1c79015f9e9fb9)
(pk 9 29 0xf402e742d4dc8ac3afa7f17a89646c643a3e2f98a3de9952eb6faecb5fb06f9ef1a88742c72fe134239a675db2ba3cc5bc323a0baf96dbe322fcb1db24facad75b179f6d932eaf90285dee5b479f6a20b6fcdca790bdda7769cb63fe90fc6f5e195347a5a300bed918cb9cfe6729c29a5ade8f425921f1be29098a5d28762e1d234b5b4326e1f8b79e53ccd58f2123d887c2c654a39269bef95ece393a5ef1ca48c64b5ed898da95370f81717cfa53da71d7599c8db2532c6fb92378cc58e9642aff686c72a5238f3f85e3f43c6fc79902df43a37639e37a9614f3ab696375ebba66bad8163e430094b66c4cfe2f8e54cc9e37aa54b8b7e1d295bc8f983a9b99cbbb093da2efd87eecb66c4ca54a8b7e61b795fd6553fb1c878ef344b04529b8aa52c78ba05cf486528dae2345bb1ef30ce5e02f34e602f4ed917a2c316cf4a79aee0a5f1))))
(br 156
(pk 8 31 0x17d6e2635955d425ca4bdf7adaed5a968730fe4c306e5931f25e38c24cba4b7a639930c7cdaf0b24dee75a4f4d948d6f92a8c8baea9f1843c5918f4330ee43626b2297a919bbc3f445133a63acbab0bbcc8d5f90d057b1adb5a58cbda178dbf8f54cad65601deaaada12ef7b42ce5b138ba9e9c8f62c5d159651245db6fb5ddf3445b9732d18db23184b588727dae18b7edcb77e79be164cd921c5f2abdd37a8949fccea6b4a2c56179eb98ca6c528a2ba57e8d5bada683bc56ea2bf36ca5befb4f19ef589552c732e98bbd086ce5450476ef1757e3a96ea73e8d94847bbe8ace1b4552327b80befb5d5609225cc44ebb509713d753ed7709f9f748cd38f)
(br 98
(pk 2 1 0x4d13)
(br 160
(pk 7 23 0x96359544e360f9fb1d67c1f42294b8a77c787ee4c96147b11182d2d6b498b6b397f03f2c1f0e25caa0b3d66d1adce2facfb2c48c62cdac663f04959f6543c8fc98491e57859582b23c34cc22f4f8c564c2d39306c0b96e74f88e3ce594424c27122b10d644fc596e0ec40b78cf4e4b28b137f7d)
(br 163
(pk 7 30 0x4d2d7b55f4240f9e0545c5f45a249a47cbe9ce24ebf7ba9bc60b5a9d5c5d6af91afd04dec75aa2dcda7ca0595eb95d1e02d0f25e788416c92949569ef15c4e75cdf8f174cb1649e4bc26bd323caccbceedf23f2c81731)
(br 118
(pk 6 23 0x57e1aed2c2c5f23d702ea6594503d5a3c8f73c9458969fc2199331639d22b3603b5e5abcb27d1f42da763b9a12bc5ef9)
(br 114
(br 158
(pk 8 26 0xcf1ce6d085d7f21ac4cb984fe2ecd5345778478514ccaf07523249aae20c0937579f9924b88d141e9214f598fc2c0e3f1b5a55e7d6f8972d23ff667ab595f9811ac24a1e57a990b9cd3dde7e7f19d7b46b71d6dfbb13b3d1438dfe7cd8138eedf75c1dd7a2a08d9881f885db3ee720bfb1c2b3b3eea879894aeedf0cb49ee8dbea69a62417f63adce7368a5db08d8fc38c21c1711b5fc6008aff73dd1a2a982d8eef03efb89885d7f35cd98e52f72d75778bed3ded05da76b2ddde3f08787c55fae2f8fdd6b497ea43fa644c57cb9c7da1b6f0dc137f9d1e5329c708719f53ea62299b7f1fcaf428f460fc3aed5edbe8aa636e28f0ddb9bdce627f23a5c3fa31f98b1cba77a3cdeeb5da3edbb258ea62f9ee8d14c7c701)
(pk 8 29 0x17713d42d1f9fbeb48bae7559cfc8cf058cf77cce4521f2567c8f2f80b17ca47d7b69dcd87010178657d70393993fb10c58b4f35eca43e72fe09ca5f459b9d8e7f1791253b58f9c9448bec30bc1db5c52c81c568b840f0f292d77782cfc174162b7d3318629863daef715f7dfd75559fcfb2119ebc8086df2e1c25d84ba617a0759039f2fde005df55e922cc4bb4e87afc2c4559f7ef8886f4168970c2973c2d71a47d15f995801c7fe4176d649e35acfd25ae73a9765ca4939012b43cb28a478b5ab30374924f7b5150f0e0b6117992b3e80b5cfe682fbf8dd33bc162b02e3d4ce6fe596235e99f6e631e3cc55e842f43c17f79ea3))
(pk 9 39 0x57a11f9fd1ac73ac59629b8cb1fbd290f6848de16af813ae050993a2e710e3a82af750d25529378ab9715ce59458ba7f391fb982c5b1a04eb8ac0a8b81ffab9f1c34177a126f267307002ab4b69c9e69852795e04dfbe4ae468f5a82aede58bbabe589a99ef545d04727eb5759ce34de05710bf5cb25795843d74115b6b2cbadfc96ae49e25a145a9a2927aed259f9fd9e2b64a3f0be4104bbf7eeb414796516a6e6c3158156baee24f764d05cc43de5b9c84aa35b087d0915aff5dc45a055dafae1a08dabc83cd1a005d203f1410bcc3b7197e68b57d694b8ba164b46b989bab787b9e377fae05e8be1afd2c12712b9a1daddd645f89fd4fe4b02ae2b82e710501d2d7f349c3bb5310b5261c7a6bb3d8eaf9686eb7307d89fd4d1618b0e58581fea35a6e6f415a9fc96f516a66c85fc8f6345a87179dedf2b06e5ba8ad1a17a2d6ae2eb73230ba3fef7621711cb98d9bd6a8b53df05baa34571e71597d))))))))
(br 232
(br 126
(br 143
(pk 8 33 0x2f12a13a65d3e7dbab8138c490caeaf310b6c9189d766fd174905d2b492798abcad6b97778015d9491c5c210b5dd175a8a7d17c4fabd0abd82cb2c34487c748f0fb913a028b9775a5dd173ea17a45b15e88cf475719f6df6f1c94b7dae6c4fd286c5f3d579f6c32ca1e1d1f5dd1545d28bc58df17f354b6577a66a9d5a46df2c35294bee523d7dca261d2b8e4f82b4a29c8169f381528b20dbe2418f166949ddbdd241ea272d57e69017399cad684bbd7b7b5763642728b292c8beb67e8d)
(pk 9 37 0x753eef738acdeca8f362ea5ad1295ea54a1499c772d18cef446c4ef55026d5fa3ced7bac553b0b5a4cbd21b0a4ebc6b4955d2671c5ec431e8833e8cc5f1b3a4fa95c9057e3d727e4117b7275569a363f3fba4c48d64176bd0f3155a4a2b3d2c9546c7ea5b622513479177f55a951b3cbf42f18cf8f0f9890d7a095f344bafb6e9469c45e579f8a24cdeb6e4bf294b711d9087c2c24a8c7c87b941528ca3d2cebb63f7b1600b5db9ee7af5a50f15907ded99e3e3a322faf605b39f47493f2c16f40b178d719a245f43d095a534fa27af0f8ca8a2e17f5b3f5d257bace33e5d2d6b02e7da7af6895a43a73c84a78ead35f1e8796d88be7d0f8c99e2c7627d553737a9462b202e4c428593e8f3dcbbb72d921dc32d2c9f5054b9474abedd583fed711e8edde333e87caaa5338f6eded3793ee437cb7b4b27d0faf62f8e91726a5267f299d35c4d9c4771f7c5fa6e836d1a8796556673fb1d35e3712fde91a7a47912e6adf9bc0b9860f19a8ad965c8df8fca4dea29262f91e64193a6f468173525756cb3dcfa3c5f1b3d3aaa8ac7cea6f1b962cd2c5))
(br 156
(pk 9 29 0xe36a2ef37d0baccca5f0cf9ce42f9330dccfe8b2127d70beb252f2cbbe1215ac3958b22f0ad921f619fde9d26c8675057bf3ec31aca7568b37b1c2eb0f99d28d2c55c9213f9d4aa66072a9e9560f1ad92b499da729f332e39bc4e7f8a338f9501ceaf35a91a2d2d6f29147c2ba72b82e0fe71815a7d6a365545fb0accccaad68a39a4aa2a18169c4b89e1b881e65277c857b5b24fe4211ed63e1795d6e02325123fbcd7e5636bb436661b596d6542a4c2f77ad9c95c84fe1f521b3273117093dd8924f25cee212cc83ccd62e95f2617e98abde0bf0916666758aa2618cbf856daddede0fe6b45b13dd666692a2e8b34b455319237ab6f6b10668b1381812f9be5eca96a5f14cb0e9910832b011012a4e158485f8a7be50a9af24422d52ea772adf1b2b05d46b63a7a32c42b4b6387fbc1a4f704bc6b6531fdcac2434ad2b973997cae62a2562d4a9662732bd190bd2e9836e7dd4a8d642c73d2aad8326e997b8496caca68c337f39f53e617e2ebc782cdc49fe65977b6b0f9cadcd)
(br 114
(br 198
(pk 9 26 0xbe3f8359d63b163b77a317e3d497025eccc567a2167c4883ee8b47b3cfe2b2136639ef5e728919948db38f747955c4ca146b033e8576cf5a4ce2bdf11ee53babc0a85415daac83deea1dbf9a0ade9fe99543c17fe48fcf6ba02596539f35acf40a44eba7730e9a6e869523d3491e31ce9546754daf43f98af3d2a19dc87e6857bc731606fee8cae649eb7df24343f3ca6fe5912ef68d8bc7f1ec5b114be4e253ee7aaf0dc3c29778fab934a4121b327cc2499f27230a8de5097abd89de7ba969eab9dc2ae6ab7026b0aaac4e7a89310aa339a75cb287e7a98525ae23a5414d7f6871b42b3e05739bd767a35a9bbc7b5e4602a91759e43d886d348f4a50fc70cb8b1d12a60e524ba3d094dacbec91fc1731c8ccc9e210cf8fe8dd7ee63a90d74c47d405e69e8a66c0a521cacb)
(br 216
(pk 9 35 0x2beb1ff3c377babdad63c76e2dac4b8ccabe5561d365798bdcaf8b0b22d0ca60bea1750964679505e386d5f120da963b3b7c29c128170fb2484fecf5250d2a0ace9082bee8c0b7f8f45f32adcedc10eb9967b903b1207b65546df205b5f3c8dc44eff23e057b484388c8f15b6b67b29279533aed56591b7371270cabca5be179cb6b071ae17950f2c8ac4eae05b3ccf0164bd322d0ca525738f21b6416f91fcc1e69e33dd197b0ba8ccb7c85343a7ec550f42670faed4d04fe6c4603c8932c33fba8aaf647ae23670add96d488c9c523e2129ef37f254ebc362dc3290d8f862487cd95028ca1e4253599fed230e23edd5ea60e32512eb3789c5dcf6d655d5a794819fe73dd1854d615c73dcc83efe0b8fec658a4e72f78e532cb2ab3f)
(br 86
(pk 6 27 0x1058c966cdac4f2b5905fc84a6bfda69ceb92d27aed35f3cdae1e591583ed72faecdf218bcd72702e9210d0571275d4ca4759aaea8171bca12fcdf20fb123e123f)
(br 204
(pk 8 22 0x1e3978e5b46a494b9cce2b2ca997d7b25c48f7978e37a92de2cce7a41295a14e2fe67a32c866237fa7ae1fca65ad8ccaab4b9c56879646e692c6d0acaaf21752304f5e672e8ac5334163f8db1de8f61254c73df95da5927a9265caaeb3113942c5f43ccf1faf2ee14acc4e1de26ba17c871c4a94b92ec0ecab3c9e927e3383e644255ed11d78d90dce2b5b623f6166bcdab)
(pk 9 25 0xe7ae2720b03a363b4f7b40b3dd0a5f7b79f4244b8f4ac2ffed6ca44616f9e6579d8daf60ef32fc2d6a0b9cde8fee4af62058abe4cc362b2caf4b5b1cc5bec37be5b730be6cf44b8754fec199599f5e53771e159f9ee55cec72d5586bb75a5c5b2fd9cade789729214be65f0c5ecba33716f99258ce333945b9b7e3ce64b2ffb41c326c0b3f71e522726aaace646365647dd8f80b238f5b1f8bc0ac7d7ada5b0dfb0bd5625df2892fc6c4bbdd448719ca05912e65493c84cbb4e72b60f341787c7e0b6798c3c742f411499f6ccf2bdabb0cecfb246b17c8c84f4ad622cccc9930f109e5c578ab1c326c8c70265c99b998e23af1b17dcf9e95b9c0b14a2cadbefd89c093d1939a499e8b431e0543e57343cb7ee0b32f8602f16d25861633954c7972b5c48723eed63c5216365dbd44964cbb0dfc1025a482dd63e52668650d0c8b03094d61f525b27a49e2925c23c7c90da1fd987762119c3c49e5f37c6e6cbd7)))))
(br 120
(pk 8 24 0xb5378ba2a35b3cb49bbe7f2df1c8c9b3d776b9bcb2358d9190a1e327f7a2753511fad82c7a8cebe8975a131dc04662313bb47a2ac7df324fd6c26650a390b0095ab52f9920fa36c89854be9b445ab7df56d248fdc55c3bf3dd26f29167014926fa8825c447768be320ba60e91d1066166f5b8a9fc848c2b5e435bae516393c780b2de78acded9536387ef4af1e378eb8a2eb5a2dacb2878c8b4f5347c4e29de14ad5f8d6cf778ecd0de497e64b2b5455b292547e0b510e3884de8cb957bbebbc2ade3f53231d69c65156c178616aed9aaa654270afda8843cfbf2d4871e8ac31b43cf70b01ebed95edec77ce5)
(br 186
(pk 9 33 0x1c38f397960bea49e8dc325ef8cb932efd2c9159bd7e8f08d7e293b0a825ae296af074afeae1fb95e2adf779bd4d8e9dcf41c397756ef94ebb21ef17f10abf271710f11b0e72eb6fa0b9b4e25e1c6adabc4bba48b91810d2c95dcde2b47afe6866af8e242bbf545cdf86bf0f9682469dce5d6aa1287a15c4aa1fc37b4850e4ba62de673976f74a490244d7e8fb704f0d77716cafc1474d2e39e53a65c85bed95fa087d71a2eb7b502d7968905be6f5a815c5449c1510f2ad4e90bd2eb1ef96088604d36b7c969b6e3fc355f209556ea5aeb43577215bb79860a158bafc4e008861efd475ccf7af42e9b897efd253f283b9677571886e2cb87caf049c509c669c5fc0f1a85c332b7854b41545b28f32dfa2ffb2b8fe25932fcd9c9fcde75e6078ab6455a2b20c7925af69e696fee45fac2df7df2583b98d64d2a5c56bd9699e36335b03cbb738c581e2abe4b8d19745ac99fbe861665967c24467ab6ef46b98cca57b4515b254e1e735b64829cc961cf4a8a51e976a1b8512c3a09ea2b8a9815cc6cf787856144f286c4c84e4dfb74d537306e4efcf8814fe6f27bb)
(pk 8 27 0xb72903c6b578a55f42bbc4e1dd03ca8c6dd0caaf684f3cf9af87744e44bc40043e522755ba55c5235b64f40f69e557b55f4b8709a1c57a8dc7f79b1d5eb7824dd07ac422d6215bd7b44fbe03ecf19b10e8c2ba6219d5bfcdc456278f2dc554d05beaf8b0b4428607b25976f9360bac56cf1395c1438959a2d7a82a68f8d1186e5945a6b7dbc7a297c9edb81567dde7d89c0f1b6a39c5b3cb2bd91815bea667f7c3c154680a25e333ba4f5ee75af14cd75a98ce26ef290e19d099e8d8e5adf5589ed67f962301cadebbd8ea652e62687e5))))))
(br 252
(br 126
(br 111
(pk 8 20 0xa51ed73e9fd561c662a54d15d4f4f89524fb166a54d4789ae4e8747de867bc5da267518d77a26291f5a56d34a71fcc3da6e23b1378c3e9a0b4948c135dc3ea623627382c56d7533147f17af7e79e1a87d567d9e33b2cb481e2b77a3c3e9a96ce1d19ca47c8c1f26b639ab8ee6a874cf2c219d3d1dd1d2863b135df0c5522f4d8d792cbd9d422b90c4094c44caf26d712bcc9572c26da6d2bd4864a6593e81ef57b779e04a52674defc439296d08ea253fc1)
(br 114
(pk 9 26 0x1deb7ecfa49eafa2b9ceb3a20efaa94a6c3ac39a6fbafda465b43cc35969dc8b18d321a0b7d125905a28d993aca60b25b3c85cedbae2531ceb7bbc22536420b19234b5ec4e3adedf3aed57a5a56c1bad9bd1e05e9877f61f0ef5874de8534867d8ca5f2791646320b534b5b5229bd02ce9f805a173eb68b52bbcfdad9b11f9e570786cd4375f37c6e98573a3557cfc8f988e588ccaacffee3addfa79dfeeb49d63e420cd3462187d481bb354ae3f73bdf7dced8373fb9c772c7e1b90d35cec93e8ac6abb07b7bd6bf1bcea6e55212dfb94d4c11c9e75ccce1f1590954f5ce9af95a56cae8b1d949b2981bbf72c56550f8ec109d0c7786415b3af7dde759d29d7c7653465bc30fbecc93ea12e6cf059018f1587d16c6bca53da528f529a914a5de8f1f23d9cfb23c7cba973e986b5e734615e9abecda65c4ba1ebb5496490cc94caa35bda35455b679f847cdf443292ae2ce6b9)
(br 109
(pk 8 30 0x3c61f69a363a5a68fc167a1bbbc855e391b23c6ef643458e74f34f461947c418f4a47c6cf1960f9c9f8cf8f212cb9dde329ac91587e944223d3b13a535786fd253231b4486e9a42af1747f6cd3e245d15b3c0f45b9dfb5142db188ad1e8b1028627e929ebd9c965d657d33a4fded10bc6969a6ce9671c9d07ee47ca2724c32f1cdc8f4b779ed2ef84785cd6bb4f5b218d40252da3d254dde30f99cd9cfb1130ebf86e94643a7c6e5ea5c50448ba9a8fbbb64f68545a2e3a671ed32bbf61dd92d7ba8d7c1)
(pk 8 41 0xeb05bd1f509a642b69a5ade1b88f72673fabd950a9dd0d43e994a76c32ca687c16e763bbc845e5a279e7ef5d7701751529fc4daf18d90abc1653c5305dee8689fed3769dae74af67d7c36b67aae0bcf41e0f56bdb15ded952b2a994bdc4dd71a133d0f802e9dc5edebb55c5abed72b94f2aeeb68c1791a19948f36883233a70c4d4a8b6ca687f9875882f3d3f1eba5ee1bb7dde4345638b6daee33a302ea50fe34fa1f6ccb16d2dd65237bd69c87947512a15b27f57c137d774785e89218fd163a4e2da33d8b8225235b5aabb9126ec2f5329edace5f23b17eb191170b1d392de3a9899068cdcd3c6d97eba940b86ef710484f516728979e1a5f1))))
(br 114
(br 134
(pk 8 24 0x16e555e3a8dfd197f59eef3ea323d55be65e1dcebf1090f6e6607430cc2c9bc53d0eadd14debf73a9c48b504d80ea585e6071b73e2294ce461dce8f277824303f3039d13b87ea6d76a88de969364b23af4223738a9f52d1286aed56e67a21f1eb05d0d5d4ad024d21a82ea6d39c56850149512e273ed68782c66d94ceb32892aa953bb93c860b39bd39c51e9b7f)
(br 158
(pk 9 32 0x1d0e03b38cd12875cd7cf5da67858b4d4a5b519fda6a8fb29ae6443693ded9eea59b8cf42f68d56e3c0e27bbb851fa09bfce879b0e83d375ba8efb705af68f0f8c8db8b7c0f19a290c336dd61be38676ba6ebb2b9b7381e8b43d0514f5d635a3c5d5b9a41133f6e3a6dbc202ce1ba09ae74d8d6078563d37738d53b8849a57687186a1d92334d7381e35a1e0784bee6185ba9de648f8510da436f5d647d3175f44221d7715305a3dde2a7d655fb9d6dd548f5fc3fafe647f75beded14dfd4f43d3b94c0f73a979fd0f33fb8ce76420e8cbd912f49a1cd75ed762ebafbbbc7fa636bbd887d4b58240698ba44a10dd2ece1fbdcecf77f51ea6a5d340f6c8baea3b77fb403a690b0d16eaadd7227a6ed91d52e82a7be07b484d31649625d41c5d53b60fccc6a2e8a8ed166f213fa0ada937cdf8f33a98661cf4ffd61d0eca4a98275c597ecf0e87bbc92db1fc204a6459b3c2e93bbd0fa6067ca50a3af)
(br 140
(pk 4 10 0x35b3e0e352b60eaf1d2ba1edad67b)
(br 166
(pk 9 28 0x2f2fc2d49cf5282f8a05c2471810b1f0fbcc3e1796ebce4f54acb924587cc873cf8e6cf897bda0b02f99cc1e6f33edc42bda31cc2ebc178d8caf68a07bf9de213aa575486b55bb81456f948c9ac0bcd6334cf4a8fe335377909f4d44073c6b198b395b8971d90c643e671b6fb1d147fa51f7986b7a52acf76a73fc0bf6541ae2cd40b66d393990897cf30254946b191a99e1b720b69ece52f7b2de533ce62e488b9e467024792b3e53351cf303f9284163499e1a8fd26ed034d259e3df26da948d0a5edef94e4f43335908cfde19a61b31e99cb99186f3c67ef213d29992e694809cf3dc090cf54ae7ca4d654c935d70e46cf5cdc4abf6a566d459a524df3ea6bbccf4582c9b4be02b494f284bcd6e2bf2a05b8a102d348c72a8b4622d49914f98cf53f8fe8b1b4d0590babec2a65a53537d4d14169a431794d9ef4df5373b61d6c9698b367aa673d33c54670b1945d2467d3475e567cbf68a7d2190bacc93c1610f329237598f930273a484b9e93026b1f6123257b3cdacd091e5dbecda7d7598ac6b5275cfdcd2ed3557)
(br 173
(pk 5 18 0x350b52892ba92cf69e17b0dd4ac0baac663ad5871ee386cc937b6bf)
(br 118
(pk 7 21 0x29eaa976fbad4961a94d7af9def799bc7b9d0e15df9ced90aaf0736448d99c0eea16cf5d81c1e6f2ca9ada0a94cc2ae68c1ba615bdc70d9ef5eae1bc0e865437412bba95fa491d5866dadce7b99638668cbd958ab63b9b6b1d2a326a03d9c07857a73b615752cb9a0b1dce2b03bdcf43f24b567b7dae0af30eb6ea3205d7a1)
(br 156
(pk 0 0 0x0)
(br 163
(pk 1 0 0xc3)
(br 86
(pk 6 21 0x2ed03f695794ad45d0b759b368b36b8f56ec7395ec1fe7f24d6d68943d4be8a4d4598873dae1a47cf357b5cac9aff492c81d18d70e65fb53)
(br 186
(pk 7 32 0x31d6ea5dcd5636c3020cacc7682bf1adc5d67a2b2a7f1fc123d352fc2b6eaf711ab982db2afa1918270ba2732a5e7a7f2ac306a5730219c92bcac270c9f01231542d0fa4949448cab586c85053a448d219085193b4f1ac5843d120b65e923e1982e986477953961a1aab45b1cab0e878ba07bf7d269536c918d605d38fa359e8ad6a80a995ac3482f3dfb)
(pk 9 31 0xe629720e7aab412856158e7f59f3daeab9bbca43f103d4ba08e216d9433e62c2aef176dc43bf03ac82f57c85e9040be672fe0facf938d606edd7e86559576fc0b642a394345f11011565f9b9e685ae254166f0246b639640a7a75f49a3995067cfe36138dcd7d0d2bd8d68b2c958cb8f5ceef5eebce58ee6cdb0f116f45207b655657b9af6d3d8e0e879c90bd45be8e85569a8167aaf8ace04d6e7406d4059f27aa5c757eb716d78159d6040b75f6be8879c2a579e3f8fe42faf7295a8cd1801e1baf5a3b7b40f6eeb16f33fbe9d609379c563ed5b1d0d237ecae9c8b0f74240a75ed57c4060950d432a2b7506b3b8e5261e15ac8b6257d75998f6a0715e23dc8d7b0757969fe0943721abe65c2f715aa1e85f91a9900f9b2d477bdf55e0781436650f69ef6a2c387136bb02bda0790cab81778d6b7104afdb2590bc4ecda87cd0aa31ac1995cf0a8ac7de635bd1360287a4f56b0aafe3d2b199c8391d3)))))))))))
(br 120
(pk 9 26 0x1a7a2c19bf36bb46832b71cf94d2cb384d4bbdc46f0b16adc7c4e026e5f4167fd39d197463f5345515b528f1a2d7b80decf45616e3ef9fd5e19460ff595035be9495675b0ad9f14df0b37d973a4deb67619e9a52b4fe3372b62be2150fd294a522b5b3d03cb546d3abc4e884ce4df660569a84d927e1e8eb650d5da2e857badf3d5e357174afc2b7d1f82e9846743e7d74b7c868b1fa1abf5db893c799e0b711aacf610d160b5f8d6af5a878eacf7345b9b43b0a1aa6ec9764e13b5528fd4438b722fc668c92791b6475a71f9a713b89553455b52e185fc78eca6bd1a0e075a157a8a530a9ad6a6f4b3e6514cf0e07879647d47e6d7edb5930ae494ed86e946fc359ecf7c7ca6784b87d1ecda5959edb2bbbe8b42c8fa6b6a545492f9511f789fc4e3f57)
(br 156
(pk 9 30 0x1bc4e0729f31b0ee635191b37ade48671e47a1778b22ce022cdda425aebf2b59493b5398ba0e07b1cf5dea6d5b4189cad90ee183a46afbe50487957702b6597afe89bf165fe791e2eda7b530c1516cf39235faee544d6851730f9405f3cb4fb1961aeccaa60e8d776cf50ace7f3c6b6e3e72901cf02ab8f4dfb6b72907132d26cb68452fe2d638989f3c27809ee27df2cca8d50d71e84aed1933dee3256bc32c864555f3ec0ba355777cbacd67d76a02c3679319d4f10cc0eb6cf449ea8bdd2aa12ef1510db99fcceafe6ad3847d595168aaf8e9bd7e42a25a5a939fdbeb656213faed3d2613aac1e0221511d2d5f88dcd6d0105c4eb76fc788b2aa6ef6c9e9fcc8bb42d7c05ed54435cf7589ccc08caac4e84d9ed4d86d95933c7f424a83f162434379ebb424c50aa2056cbab8927bbd6d77130aac9e89d8642576bcd28b7c65c5864352c553b8c99746baae25724f07136bb0c0ab4e24e594d1f)
(br 180
(br 96
(pk 8 30 0xb67a2e84cf77e2535a1adaace58e5945c3142f7a87d27de2ca1eef5242c581cac6246544bdff73f8fceadf8f3a9ea3c372bd30988c1d8a774ff86755b3ab18a075bc68b762dfb505fa17d0edf4157a356d6a0a0dcaf628f44a52a5d16df6f01f07cabbefceb0b91bf6cbdf243c3e07bbedc3b241758e532eda3cf40e56758a238b3f81cfd1ab47a15a3e63efac3dc999c5567c07d729977ecd5639f6c314d2e25a1b0ff6579b3d413786fa5fe44374ad443af7edee8dd610def30ad310e3c3fb7e1d6a21e621ef9be17296e1b90adf2157c7f5e42cdcdf72a6eb02b0cfee66f27)
(pk 9 36 0x23d7eb3f95448fc902b3c148b59dca1dd3cfec7395b102f5718c84f7c7971b028fd870abbeba095b2102bf0eb9fbe5029c8777c3bd5868256396bb275468f649fdf41035fca46a2eb3ed58066c3cb0aeaebb24095b678ca255dc77d5bef955a095b3fb23c2b96091ec3b70a8f875478bad7261a556a5c091961c2bf6b6b78b8c7cab46526a2b27a0955665eafdadc3ebf6c814b417098eb0a53339504a53559b437076e3748d6b40c6b7dd6a6d09db96cf6aceafe5b927ad2159b4b417249a2afafd88b7367546310eeb346a994812055f9862e8772a34981d87ee0cbfef0d6e1f3e94afc4f1c411db7ca4f56c6d0bacd4d5f0240abf05ccfaf102df5bda9af1e6be48fcc37f6ccb12d68ccfed753732975b65448db528c7aacfdf56f15f7e2befca79cb9abe3b75ba58e810dd56bb8156a4e57))
(br 186
(br 96
(pk 8 28 0x102570f82c9ab4b7b50e5c3a084c0b43d3bac57e227537d0130f3505cc54defa5aa64daf5ab7de854e2ea5a2a725977d254d0f449bc570b1ad6aa40a2de68ce342a8d147eb65b9ce35c4f48d5eeb13baa0a9c78e21635ba5be6f7789cb48d4c54eab7d3a2ad8ff0c075dc383dceb7d492df80f8a8b57c84bf21e4f7c5a6d4c5592851f905fcdf0516c69d789355cdf2bb7bacafb538a3dce359491a086edd56a6eb029fd866f5a93cb0c95baf55a20c8c4e1caf574786f7cb26f75a09e92d0b8a9817ccbb935a81c66c335ad3778cde557594b9a3c8d6a21cb7ba981407bf2973535a85b8950a8dc2e5)
(pk 8 35 0x7b95ea864cecf7b514f5a7934b479bd6c7de38db7cdfabca6f938fcdf47c5cea271f3a89e69cc14eb042775b72dc1dd54c00a0946b1943d161ded73bbdbe25d9ea63a82466f64a2c645484b7369dd5e8d961ece296cf1d0f8010493ba0482ca6d9ba72ac646d3710ebdcd4c32190b7553691fb8747b2db7e51d65931cccba1a1abb8a6d5a1edd5ea1ba9746a9b644fa4e2fe712ddb87b0029babce54c1ca79fcde4e3f02c559e3f390fad927898287614419a7289193f9182c554e2f8657))
(pk 8 29 0x5c12a116fce69493ba18aa3d8e7f4be241465b938b70e4da710509b90e37ba9b7dd2198a5f2d3c0f77b7d771ad0f1895886f43995132ca1a1e7a9bbbe6a2c21290f2c7da2f1f6e23f7059fd69346e394cf884ce2125c6b0aaca1ed3d2ce2161b2b0e52a61ea3837e1eef83a1e6fad73949182d3577af2eede0d654fe572c880931f159042dee522df9cd2dd69cca4aee9396c8dc4696ab158975f97e164273ca5b26cd7986e425d35494b67932fc964cd9b7878b20b570af6fcc4665caa57558aca5b23e6c90c774392e984e3fa9044de3cc968c0a2774abdbef737f59cd0ae282577580fd2eae6eb432ffdce34df20972a4c07434687e5)))))))
(br 114
(br 158
(pk 9 29 0x11e4d26b3dbb58d407d2a3d95ce326f44a111d337419a1b61af58550cb7be3f0fe28dd1fa92dadae7def0c4d4162a87b5cfac2f5ee2712e3384ba02855db4abb0eb0d76f132e7193d81726efa3bf7fda61350ec3ca5b50399324fbe30ce9b9d1e0a885def7e23f80aed10c3c43856a6d66a573d19dbf1e47db37eec8f320d34ce7d9e21fbd2dba0905ba6c10e1a32188df6fe03db8ea98a9f5d4de3e5d4d199ddea43394a330fbaeaf1a1e7d85da6224af782cb77a658a45b60cde3649bd6edd148567363be98edd682437b560515253f17b3bbf8e6108608d82eebadfe9bae043287b0fb907da29a09b8f3dd4fbc89df7546bc1b50351512f73e6721fec1754c4952e1d0cf9ba8cdf57035bdb4ed94ee53c5d70292a1732eea95ded52e8d486cec355329eb8b310e4ab51d8dd34f323517625d5ed2923b6105bb6d34de8929fb50d7baf612fa7919f3e89c54a43fef33918f5fc67db339fc2c6e82d8f588c335b53d7334bbc33878970598414543bcd50e9f512277590ca4d4cd5670cd6f3c67f55d89f0cc3f69887af)
(br 166
(br 126
(pk 7 15 0x25cdf6bbe48cfb9ea496f24af0b2bd0c1582c5f139d3e992be6a3f74a457a67d799cc56d4ff6393f3f08809b89537313e9348e32da12bc6fe43a1653436ed15817404aa528e346abbf3c4e7d2be7d0bdf1af3)
(pk 9 30 0x42df778d8baf6b08d654567d1ab38e7c6d3caa4d115eeb95b9f45655d645bda4aef52213b33dbcf43333d78e518df6c652e24efaec5d7550daf7503dc57b0b1ec1033cfa4ad3d6e7af182ce9f61759eb705be0773dde0b4b595512aed2a84bd9ae39d432e55d56058f62bf96e46af620cbdc25f0ad53a39df3d0ba8d567f315bb53dc6474168aef3d0d5190142b1750d5eeae1b2352ab0bec2e42b702fa3ac34adb7dae675e11957ba25dbec2367ab79e5b638a5362bdb63998e5198f6a7d05aac1afcd790ac46ffbe7a9e24aaf46178da282c5d197fa60583b01492f973ebb395b8d4a9d6e2e06940b533627295ce8af752489dae7d33a4a566a482dc0a9312955ca76c5730959a203be354eea65aa77aa3e8fa844e7221469dd854d6f3c1c6bb5496152e7d4128d94ba309e686faa02e379f0a7b93b85a0a98d6bc853be9a5ad6dd6df452bb3de880cd0581e15d7293fb7cb3c5f19f5f6cafdf202f97d1cbd2ed3543154af73a95abff3))
(br 134
(pk 7 26 0x118ba56b11d812aa6f957bacdc088fbdbe3621670cbd1fc2a7f4ee6f77a9d28ce862433a781e28b72a468bed3dae7ce738597e15425569e7d4eedf75bc68a0b1b578779a196e475619cc2a5a68cfa890590c6c37cd14ac1d467d7305b740e2b878a643c2ab398d5ba892105db)
(br 78
(pk 7 28 0x1959e27524acd845fd753850be69dded15b081ebcaf5ff5758b7aa3df9c1738fae43aca61e74a868771c32fbbe4c2e58e769aac52e1b7309c83a7757a1286aad8f6a750d954e53ba1bd1e8f5f5fc199d15aac536e41af02e0e869394a1b3b34cf0ec394a4af6aad5e52bfa32a324a9f875bd0b77b1c74c97d21291b5b17ce427c2d944a691b749b0f)
(br 126
(pk 8 24 0x33c64e796cd4f79bad4ca5573ec2e9f91416676389da79bcf533eb54e8a6671dcf325ed78e66aa48fda7b91ea322597164b317ca4647a0e3df17d8e3369eef29448d90904afef058cd12d3c6b6d67ddb2db9192156ce74e30fc66771bc2c55bb038cd47b097cf02e1a2bbfd3017bf145dbd2715e867a579a53299d47ae29678d43772c775a657cfcfeb6758273e3bbef19086b5ee267a30afd302ec732335291b24856cb322bc68612e5b3533cd69286929296996eed09cbe5b29a496e28fdae05f98a6f59c327352ea7f2dd78d9351b95ad093ed8e19464275a95e8675c7eae1eabcdc2019f6bf3198be36479e327289297d)
(pk 9 29 0x186b385d52dc0456b27bbc165ec599a058d66f5b15909195accb7ccb154a0c87c25ad329484be197c3e7ae7ef3df2353e402a12bbd9714a1adcb584aeb65c38842d4ca6af2b0c8d70955867889b95bd10e17d388b5baf5dcea63aea82bf7139edd8e0cbeb79012ab919c15146a667c9b5a12e6ab393d15b0bea5ace644fef1085d247cbea0bf8f7aa3e83baa8c331a45b90a1a994e0aad370afaa75d79bcc3e646558716f8e460ea6e6ab53cfe4e35de8adc47b84fe074680909561656bcf01cce46e684949fc9ce69b5a50b79866bcde3b73bac57f9fb94e9505d46f0bae777f31f6bd2520955e161789c1b0e644079a98cc1759d2bd1986f45afb90eace67b8e393d4aad8eaf753d2353eae50375da12f70ea9417b4dee7c20eab751cfc8acfee661af30a4f0ad5ae695115cf5d12af01f0a1f4902ebb50126917c2f3ebe46acf5716ec7679eadabe57a4b5c9b14b556a60e0b3f))))))
(br 126
(br 111
(pk 8 24 0xe5eb6b2eefba6895ee573a3d3bd1b1296245dd7ace33a9af64ce629e782cbbb172950c8b8fbd3bc98f55ff61d524794debdb7e52ec8f669170dd7e5b6c3a158779a5e9441778db5a4a1a4a628b46cd3bd9178a641952b95b0fb9a6a2eaf6c89b0e19cc7eebd0a75125761132352aaf295eef3d193fada2b64af2ce6e4f77af63a8952cce3b7b9483e0b45d34d7c2a50e8d27cbb6b33b9e214b3a116ebcc67f995f120590cb64da1fa25799494437d8e9094c994a5b8b2a253fc1)
(br 143
(pk 6 20 0xe2525a7d8b5c77d5f2bf4d1720f59c88643d2462efade99f5e531d136f0a788ec48f5fb448ec4a571f9af1a35)
(pk 9 30 0x3933cc2392e38fa60b778bdbdee4d72debbad3bc602e1609ded7bbd946ca780bc2a6e746f42214ea6930a50ddbf3dee9a0bb6216bca6be3ad12db1d9c8994f483a6f78deec53ecce3d0b611375c680bc6e352927b4eecbc765a1d8d77adba69a306e94fa3aae1d7bb7c8d0cc457b7c861d46c95da8f75ba44d4b95b32c4cfa98cbdae48d5edf5de2e0bcf56d5e32967e14e6ed3908982dc9ef7ca8ba15b3048a8913528d90cc52c37297bbad6f8816165eb923c3a6416f68d481a639268947b7657bf833afb69dd97864766e33e996e6ebd99d343e1d3f219fc4fac323667649f43e42a482d129ab6a40b6215e994bbdd69b8b74c7e6e086fa9dd8171daf3e94f7b8c87ca5decbd0a1d5a895c5d72c69e13ddb69e7d6597bea54d1a7efbd0f8be66aabcfa7a590f859fc9bb937c994d9ca7a43dd75b3c71e3f0f8c8aded13529498a4a37c6c6e8f29e43e7c0b6706efe9683143a0b1fa599f1e3d9aaf199a4a72527b44acf12f1adced3ca5dea574875a769e43eb23c5d21a4ae964b39895cb2a487c845b2d76b67af6a3bf)))
(br 120
(pk 8 25 0x570ce6a59537d69c54a49b3c72167f1be8a691ad89a74f5fb2345c86b757ba57e2a5b42e4de521db74d1c82d9ca28c72fe40456bc0ba4854fea49a83a169dd0d68a2169ab646a5e20af76ad5f46567d35490d24e3c535a87965b20b69bd168589eb80bdb449f833ad529ea4ae7ca28967b78a49bc7aef91ac50b69833daab8fd351e52ef23449309b7965c452a97169de3518a0b1592414ad1d7c9f56ad9528d45f1f9bd6d5eb78f2361c90c9691ad8fc74168b860ec53d1b1aba47e32af2bad58e467d2c81bdaa49a64e10bdd6a4da7492c96782d86857c8fd4535c438aa0eb7ed44ebb6195617b5fb2ca9733efc52b53d8f0edbd0f299b7c94e88a3af4a13298a33e9db23cd736167be3e5)
(br 156
(br 118
(pk 8 22 0x5d2635adbdce6431e8a149d2d69949d2b000873314f36e223bb0879ef8e687f62305c53e6ab19638db7faa137355b4fee54e7c2bbe5fa9457ec4c6b47c923a8774a9a6ef75b73c311f09570d72c1d312a2fa29540f923887360afb51aad6f6b2d5fb23f2688551d37b81199577ada9a8ac85524f0bec444fa6c71b3ab795aca98e65c52d456e24afa8bbdee5f8719639cfa16498e661d467336638db9a89478115ad55c331279d42624e7c4c4bcbd7)
(pk 8 25 0x16e57d92ebee0e26b4355bc4a35b23913732935c3a02593d19e24b5738e106bcdfcd71ac1c64562faf6597364b0a355088b768d8511eeba7290f969bd6a458d074495dc688fd8db7c64846b1f0933d144dbf347326b3edcfe1f5a16e9c34a35576a32ede69c74a43db6b42b810faac34f5492e2894b424a85dbc4a54c3d83b7e5b4eed66041a129a85c303f11deaeb410381faa3537310bd159bceb1a5b9a755f8ed11d2f4662b51404754e3c71c361325dda9d2bbdf39f325851edac55cd08becf1d71404e92bb72122ee3bd70c0100fd5edc94930a75155fe9d882cd867f5ae1195da809b5ad1ac5f1ff3ccbb2456a29a2a0a2defd86eb69dccdee927))
(br 72
(pk 7 31 0x104a35ea854c35f94574b9abeeb2bcfe377e3b0d77ca7977ee328f37baa3a2b1bef90ee949e8ad16ecfe213cf674b28f7329e1f3e608755f41757dc1657715a2ddcc4eecbf0e57579f63a320bb517e6a7f45779656c16322b15617115fab0c147b1a3f04cfb1a6f4b758523e897727119ee54d)
(br 180
(pk 9 35 0xe39ea9deadf7b8fc3da15cf0d4b96e619d736fa1a2b09179255f29857ac15fb649603c8cf59e67131b62f7613f8c4964c970a6d74920b38f73cb2afa103d321fcc3fdf9cc5259fdd8b4c3b76baffbc96ae0fc87be3a4eeb0f455b2849cb9aaddf6e8b80f2d49451d85ad56af397377f52bfec5df529cb1fbbcfea414876fa0b0cbf7a3a4cbb6f96e86b8d04763aafad25fedde44a5b0ca8ac4e0a30c1d69e8fd05cdee052ba16340c56add4c3da14fe8af97c32dd34964348ba925b2a48ad7e2722f840a13ef95cc80e92949195d4c3812dfcb17cb2925151702aad1af739cfd4915b9db1d58a2e5a266fadbac768d925ccfad78f2ad1f4410dbbae19fc372de4909c28c77d1e21576cb9bad444ede081851d937337b5c85d65bbe567b7594f0eb69b99729028fedbad578b43757c0aea94f4df7cae1f93887d246d119b51d60a2ed71d9170d4b846538674ae3f39731f52d248aa970eeb57cbbb535f7cc3322d8f1381c2d6ab0c6ed6987d516b2e8f2b89c637e72e6d71fdb803e1cb5bfb1f5861f050cb7dbc01)
(br 186
(pk 9 31 0x119279505bdd1d81cac5f2027f7a2d3667a5a120943ae7977ca481c74ac2431f8cb07396fa9e11fcca1643043fcb6f0d9fc1ce4c86cf45632e70f16ba8f92c7b116adbe37340ef69305465be7ab69a0ea6b4e5cc844c3ddb8fa713d213f94a98d91b7d4b88936f2c553b8ffd23b29b78b6343db2e715ba6c5c7e4d19053896edc00a9a6e720e53cfe4b6f270c3d49ad48d0743c8d2c64851e3ef1dee73c3558df4b81efc6f379504eaca0b13a21ef54b9a5fdb8864e4dc74856e0561b1dccdfbf0a0863b0dd6ddacfa90a97caab434cb9fd4c42b43ee6828b89a6b7c7e27af2b8af5b967f1b6f905c49deeaf9192c156e72eb5345d1a6f7337c975eab235b8a4372c38871aa647bdf99fd6a1407bf3f0b6fd1a3f02a0b095ed4219625f5219a6f4250a36af8144e25dbe8b92d5c3d0da957ed64d28bdf92d85f4daca95e7eb52c9306d5e1d6c8d1e6f2ddaa0aadcd4c82210ee6e287e788667dfa58599aa370a038da1abe5bb)
(pk 7 31 0x2c0f05bf1acf74684aac16c2cf7ca98711c68d9bcbf5b816d44321e6eb71413d2a21b7dee1b9e82dd6bfd380b430f09ab8376e5fa30ccc37105a10eeb0ce9cb05a5438acaec22d5946bad05868798616a46fdfadc2673af2cf505c28832dfc266f89dfa352dd657718f0a6fdcc1c8c9c466fad5f26f61b1dcdd6828f20bd37f8950ce247a4cae87e5)))))))))))))
(br 72
(br 222
(br 114
(br 155
(br 140
(pk 6 19 0xaeeb15ce86951c22bdb4c26a9a2bf7adb3ceab6c60f6eb7e13bd1fe2763f90d536acb3e637f8583bdaca5d56aa28694d51d338cb242f3abe89cc63e0f94cb)
(br 154
(pk 7 23 0x33853c51229e6436bc2736f6a02fdadae3b59fa84a7d06aacf8149956514cb04dc57e86aef6b1989cea8a335b4eb2567c6b0fb1877955f5c55e55ed45136487d69c41dcbaf64889d4815b454357607b289d5455725ddfff872ce553d13457f8b3f8785ed759da2189c7d7a26cdadac76bfeacf94b7ed923a178ed69cf90e5d56af5ab86a2ff0b)
(pk 9 30 0x185c09a99dd4984f3c6b2cbdd7158111da710384c5c09534ea36d29fb4137a5567bda80adae057e8c7f4af783d995ebbcae1c6bf2d633bc2a63561dd7b5c7aa7fc5114aa9118b726d8a59216099a990eb8829c0afd9e46bd98cce7205451f09bc6f687c0acf5b965ed14c9df4b3e9c4987cc2139664e53522aa8757e0a65abf73dd5f87cb4bfab6482da78c9eea95b2c0c509fb426ab853265adcd95eb6ca52c3762bada5265c9607b7cff6f933973f715eacf694fc8a5ff44f745e27c95d54af048cea27b93559eadf4e0d932725aff29ff6cd3ddef689c16321f1128db392befd2d8cab214f49b13fc4c16f69ff2cbfab2aedad3cc662550daaf899e976ce0556bd8fa3c48ef294418ba1c635751ad9c0f0edab1accaa6277a37586f08c2760511cb2d321ac52bc64aa7dff2dab02d3c4b89c0af721a2515c41659611bb64046a3b5ee9556dfb6799cb2b6b0aaf28359954534ece57235b7222555d6bb45311b2c08fb182e9130acaf732f74aa214d5186967a880f455b950ef796056e17bf61c6eb29eaf33a1abdb2a199f56e2616306a6659333)))
(br 143
(br 151
(pk 4 8 0x1692b3747694b2bdcffb67f)
(br 180
(pk 5 14 0x395b7a677f1b5b65a663db91fde2a1342e3662cab6c4aec891f405ee3f29)
(br 165
(pk 8 22 0x6182f0ef6560fe15d9d54bc99fcb026cc2cee763b198614638fc244b8be1fd448ef9dadd66358fffe1f2d455d95297ca389b1da12bb62537f87c6b8f30a24ff2b30dfc7f1f63adc7f62bb3e42df4e2392b4781e7f0fbc69299dd6ca33cb5a080f8973b0673e2bb6578c7ac2adf24cf37b9d832cbbc3796e7db1b30a3c763598978d899ff96984c5b9f7637c48decfc90e97406aac8f8b56ec6b0b6e8f915a6eeb6cfabd8d99c5f3f)
(pk 9 29 0x2984b8ab3682baf3394ed215649b8f59f678c4576e3fbe857be162765130feb4af6059bd91ac370139fc4f2bfbc981154e8aa54d907b187d1f7ed4592ff319481f371fc4c9202c78437e12bd873cbbef6494898e9f4703fe530b3e8ec78d87c76dd149ba1f15adb1cfc4e5dfe0054897405251da2b078755f1eb3e2bc0a6f3915a2b38c769d631b3ebbc5b4e833e1d35b6b1562bda2b1daef1b3ef3e152e8552a0537b6b3e8dc49147d7b0e7155dd710f98f9f4255ed1504e8ec3a23c50790706054343b15c3c26fdb1863d9c8f2dc51741d21ffd78dd33ef875bee2f75146f47e048ae7293631c49017b94814de6eaed12eab0d5eb6decbdf7b6b148fec95eff5ec8e55434dacc79759f69d45be2a7d61875ba16753f0d84e025ce4c6c43227fbaedd61ae249bc12a6f9da3095297bae7ff0fa271f7b09dfe7f6f34a65f))))
(br 125
(pk 9 32 0x12f1502bd131922b7a3d5819bb06b7c2a5e206fc1ef813c7ed7234f1d729bcf8e7bc1d328f1daec4bcaa22b4fbb9c26e7d375fb8b3c6a3b5bbaae712f53d9438cf1b0aed04b455ce138f39fb739f63711842fc7869f73c6372812e3b898caa82e73a351c92f67ad26c78cb7a66e4a395b56f14781e7a2334abaac72bad5d662cc8f3b49a7e1b5517d9eff4ddd6ef2c8718d54d9c1b4d2050d73ebf42a0965ceff5d8fd69534dd9f6e8a63374f5e30b11f4d9eb494fbdfebf3d4d648fe58396ef8d6e8b6c6e9e3b6c462350acaa9bac08e8cc0f1aff83bb4c40c494c1696c601f1fed5ecb2cf3df091e547e2a930c304b6e6855f76702cc475344c679c7f82c6e3b4aa9b8e8be32c18ec07cb136e827ee6eb906bfd28c79d6eaab91e3723dfd430ec3bff6e8146e99f6c38dde5553316d60b157ca6e35bb269f8756bdaf)
(br 179
(br 101
(pk 8 28 0x7fffcb65510598cc31e2f8d4562febdfd621bc192c5e65ed9fcce37548a4a9d7bc324c6f8ae257a24e8667f308cb9ac562f9a97b7cb8b319cba25eb69f43f8af0932bc748162cf25953fb7e429f2c6dbbc1db1f459518dd37a257eca630afa8dd3625e2abd90bfd2d44ac1a5b899c4cfaf4356182b02a2614e9ba378e0a94f5b25bfa377a24dd3182d146c81f702fc71db7)
(br 83
(pk 8 31 0xbba62bb710697af76385e15f1f9b43b6d3ea24cbb3dc52c971e935b8af3a6e81ec6ebb2abd7badb3dc964bbac6613f2bc2cd7bd7f0fe717a4b9515e9622478f520cca55c59965fd153d1dad8fd84c662261db750d32c2e4f5b45f5a438cfacf15335dbaaf74afb67aef7f5c4938df6bf7b8892cfd8e7c98ef4dd7b8c9d3294bd1bdd8e4c6ea5bbef64dedc4647ff5c56d6e555db123c647e76c245b8f5ecfa622a3af7115bb8afca58e7cbd0b)
(pk 9 30 0x21576266eadc6652478ccc6a215e3de86eab935d8aa259e3f4b5b362dd79ba8956e33294789f514a251560c44af7da3215d414b7ee165863b3265d44c60b11eaea56d1bed8fc6a891567a583747b646a2a553394f50bcb41f9b517bada8f238ba07955952c996faa4bb58a0583f3bea478e0dc72c7ea47c4c2cf1a898a81e96b02b57f588993722cc556e5522f577ad47682cc85e2b9a8e7fc2ab545c4ce1b3a95fe303d691ad84aa35155b9f629337f990769b6ebaa17a8c79f59e05bfd8c47898a969f5c4db11ba67f7cb0d4358fc71148ae46ec7227b8106f4b9548a3bea1ec22de11670e342e30b182c6a1c6bf15a21b57d2f0aedca5d1de819c2e8552f8f0e5c59899f6131ec38cc4fbf77bddfd05f8e3770c6e9f68511625ff541edef2d9e2a8c1b2a99dde4dee22eabaada0b63a59f9d0dd61bd1b7f)))
(br 173
(pk 9 32 0x365c4c7479f2093ae9e3dca93012b27f5349f2b4024af1212355fa25e9d38b2e714dd0233902ae0cb0be544551e74f4a78d50ac31fd2e19b5633e4e3517caea6d0bd3b93970eb38fd12a14a7b0c3bb23de2133d2d6cbe4cb8be40afd565a51fd404f1fe86326c78beb52dfefba1864c30bd1ef5377cbdd6be30f4e87a558ee2330eea18754f7f8fd0b9c66e22b54295c5f751af5443711fddb90f5ca883722670ecd5a95595cfb06de6215a253415bd23da78d4663f678be2b7eab702679d7278cb28f26fe872646a8969e5f99a91486b332795c78547d123f312c8d537678be57671e8f7c63310e6b1dfd7b8d4a4bfe7d3760ed21c9d55075cda83e5717d9e590bcf72bc4d88f361623dfa6744954559eff0f98cc46aeaaac4c2f1f82dc40f3b1eeab1b9e9fe328f72178878e13a6e7eea9d4de0ddba9bab945d6685f7bba8d4ec5122a5d89ee3bc19d48e37c6d831bd191a89c9ecf974946ed85ebdbdccef1b1e09c478f0c65eb9f33a4ab4bdd37388bc7f5ee39d554731eb523a082c6dfc7f01ef5fb137ba178fc3ebd8d99c759ef1cb)
(pk 9 34 0xea8d5e8143e22e252611ca957897888fca8f668ecc39e29e71cdb80a1629964d31e24d988a5edfc66392cec96de3758a89e8e4add5678aa3ef1f52b6a8955ce0b073ef926f31c7b3c41295b71c8e5f788c6567157224be1b47e12bdba1b59259f88f13b88fe6a5b3ffcc4157028833655679bceb7d913c987db4f37e33dc5e5ece4165552e7dadcc5847fd4960595c71a96eea57c4bd31d1e5d066a4883d56ba280a146f6eb1dee8c46ab1ee5134b1d4d21b9d1285ef72bd2cdb8856c27a636e5de7191efaf692d1222af809fedd05e463e135dbdd8cff592df1c363b455ee2b5c7955feab31bda6e846bd3b98858a5edd498fd4ecfeceb615fd64302bc6f52c3e0b754ee594d713ed2d62fd446ad38be27af4b25cee67817dceb265b339d96eacbf62e3125791aa87e262f04da7d79d1d6460b3eebcc4669dc6486544712855fc3fc19a78cf12c22b559f4aa44bd193744cc53744a3f52ec1b89b0d899ff35496ccfde3adb4789bdc178e014a8fc4d851e9a62b76e0ca59fdbf0c93156555896b3bf75b95e567a19d167aed19ba29890d51fee9efe37382c0b0ccb36293f0166e69fdefbdc1))))))
(br 126
(br 145
(pk 7 21 0x82b69a5233d29f4f78b7eeb2916d33fedc7906ec53a56f61852bd4d6fca5b622d325f9f994a4e4987ac1e7f32bce586399a52e7b20eb91da089b99bc7c7252b3d6d1e1ecc4b74c72f51c76df33a0f13243b5ff34aa0deda94b2a64ddf14629fef42bbdb898bbf3cfa6fa28e98e191ea53ebbd355e8e64990ea947ca27e4457ff8be1f3eb8cb)
(br 103
(pk 7 26 0x47fd96f2918ca596d458fbed90ed449c7a3e0591d4ba95de52c73f89c4a9a61dd844ea0968e4763a9a65df251b8d058333ca676bc5f47b29699f2ca63a44a25ba68c67d34d2717b905a95ce7d5b4aab4b3ca56df28f4dd0a7d8a7d78c81f72e755a3d0a520b7c899f63276c1a6a5bbca28cb7a995867d0fa35b2857caecb51e750b13a68ef3)
(pk 9 33 0x14c61b7be961f1e5dc82cc23ecf07d648fa6ff52871a6e62965dfa968dd97b647cbdc3532b867b9bb9f4b4942f408e548be07dcb0cc9c49853ea9bd1135f9f8e4397b4438c4e251e944fd1c1d33dfb9f4df7c391bfbc505a432bad8fd4e32927b23b96fdf871dd9bfde3bdbf1e20576521f44af6cf14d3bf0bc46bc515352afc64b2094b3eadacf0f8fc4fac4514c12e5e82d371952a5abdee52fe1c77ceaf4fb5dca5de8f4d2ba05691d2696bbcc42dff47bd2952824c3b5a14f70b10b94175e7cc688fea7e27e673c707e0b4bb65bbb1313b06eb113f99f6cae2df39fb8ca342f779fd8e3b042f87d84a5927d5b586b6573d20464b226cf4b46111ca3453ed76ca26178fc227511ecf1ae8a2785e276cb933c17c400be46c9105b3d9d56e7652322cd60dd6f4652d05be6505a347edfe6c73b)))
(br 156
(br 207
(pk 8 27 0xbf631fa05225cc1ccb914778b181f4f55b2b1fdd6b645727611eadcbb8bd7653d04ac2271edab2b89bc999614cac414c7ad3144ad7fa8d73bdd8e740e815b52f410eb78de6dbe4653226fe50c6b4543da3c8d9e23fb1148988c7d764650e823ad3ded456f8e4d89ccb0b7e18d6be57e1edd5951fc689ee01eb56d657fbdd17d05ce7aa66f75262aab639891be658ce8ab6bacdeb5415ec8a6aff3f4c68d1913a585e4146fe0a9386eeb6cb0a898c43ea39bf468885629cf285e627f37d9e17db14f78e5ecd)
(pk 9 24 0xe833e7adac431078142f2a32f70f87b9e2ea9930ef7872dd27874d914b57a8de6736f145891d15de1f227b99ebfa24773b6138b55dc8c47aca1cfb0bc64e4fd0f8563d2d4d191e2f8eab5859499598496b62277f3a84d5f9f3ea25ef4ebc18e764c1fb9d45dbf097f11119ef5de1f47db80fd3c524658d1f6c0e62d9733b01eb72ca6ce389b821333a6eb753738e3eee426179b25b796e4e853f6ab1b37e50af311067a897db2598c55be226753195badb1890b24d84642f5b89715c7c456d5627168b35243eb7758f2e33189f99cc4cdade90970a8e516e8ec958b6b10fa5a3d19b59cd7b2a631945411b7f37c45c51e7a0513b285e1cbd2633f78f62cd809a711c9b9b283d430e5b8af31f97e25bb2e3d554b18feeefa664c51979db19c12b43b13b784cbbfb997714b656ca1444c7a8b6c9e338cbc79b0a15b2279a7ba316bff49b158abfe1f03cb2ea7fe11ccda3594df979b5f386e087536fcfedec266a3251530e4d2a9740e6fef32d59951ad934b44c4ecbc656a7136054691f7e22e4530f2c3657391a8aa256a274b23218ca0bfa9))
(br 120
(br 146
(pk 8 24 0x3ad1a535af55ef71aa1505830dcb6c8c62a65d05ee8b861bc707d1f6e478da8f10a2093a828c3db753236d61edb2cf1aa247e852c8acd970fbe96a39456f99debdd35776cb3dd2b728d79971fe110cc8f504467cc74cb5b28aae29a5a6f7728c256c8e86edc348c91bac77a71ee8f77b1cde890ecddaa2b4ebba888d6a6e51c8f4eb7d1cb59baeeb57bbbdfd2a8a8cb256d17cb22b515a51566850556e9c96fa65cf72dd0d36ae306d3aded46c7b06659e8b2b7287)
(pk 8 31 0xd3baa51a5e7d5f8d6853a543e1a4a2fe7d42a92e048e743ebdbd6485608e4eca3be0768d53e98d01754b35b63d5c1f8a11d5ed8cf12579da57e78fefea2ac83f8657e5229b31c8c54c8ceca8d0e0ee1a65c09319043ff2579546ba5775aa437b8c7c57eb569cb674adcd86ebc8c4ba283ede237f5a11dab2c7986e3921b47965b08cbe824371a29256aa921f1699e6f4157bd0733964fd6cb256d77b1859992b289cfb9578aa083b3c2ca2227e03e359de1d1ece25c55daccf2b5aeb1d91c45b230d9e6772452d2a97c44ddec6adca2160c71476ba4faf6ad7f48b1aeb4b1b7f23e08df7a8d434561bbac76af636963b71e7187c6d8672b3f15eb72cd))
(br 174
(br 135
(pk 7 24 0x1de673f81ee70743ff9d799fee6f43a546d7775b96b5d6431d8218287745a7437ea3b7b4ff969bb7cebce0bc32dafead04cafeb1258e936c86f26aab656d7b5de20b3c791f6dce33dfb3fa91eb5cd239c7bf9b585b7c7b372dbad0d13070dd1e8995566c3605b53296a08149ca2bf6c91)
(br 207
(pk 8 26 0x5ec6c377ba6a25257382cc5e33aef17422e3beca8a96df9283e2afc5982c5d448159e5937b296b9dd64d2dab532add58957c4df736c9ace08657d57b778e63437338a871a2a89d44746ad0b5ef14515ae89309b8b10fd2c9627fb75b06e263761db518df9c77c4e1398910cf28d87146d98c12d9c77ceabfc64f58f3abc407b387cbbc31450bb977937ae737fdcf92a751ea3b11e8f56cdeef618af5053640a61f10fbab34530f1a56b3533626d6b302baa573d3f0c6b598598327e60c9e8a478ba8d5ecce6f533da5547450589d6bcde341194b1b7f)
(pk 9 35 0x5735df862657738d6ab416fbd5b5b4567f2b540909b2e3da6ef092d382c651ebb186f9e2c49aab6382ce4fecf0fa3cae279c6bf0a873e375b68d37bbc0499b96fa99de8e6997e64c58e363a62bf82b23b9de9efbeef468f724546f9a0ad168f6129bb7c9a5465d53782cc46ce8719a6212576ce36f82c6d1ebf2b8cec8eaa67b0931a25b275a934e50d7ba3d7657138fd446c89ee61f4855e1a3ada43b64268b257e8f30cca6e532ae5d49289f2e4c3e6f47b2516dca2fba07d6990b3c222638acd96eacd92383b11c51d446438ca8564e66d5ed4be3c14bf0e8a3c8e6f1567a240abb5abd1396949ef1b55bdc9889a2161e8b3175bebd8e8156a278f05a24b2671967b0c557e0e7e19f8aac7682df38e27b4e05478fc1c7d42adac0f266f779cc544bad0d0dc7edf74aad1e8d5d96815045d37af607adb9ca2ce35bd1c8b79f542b7e360e32227659a753098489ef97bb4caa3f4d7ab55ec22d37a3fbf0574e3c2be341058d8cbfc04ab6399e1c0eea7e050399cd96dbd927f96617f8db2bbc647e7f9107e22e63d051ae703b15591e166f134fd2d122eaadcedf1b07b60ddfc5b3f39c733)))
(br 84
(pk 7 31 0xf9138a5c1ca66dce0781e5af06436d656553ae24664c0feec72bfbca4efab5b25e1e55b461838c9e5463a61ec8b58db709c89fcbaacfab6b93d04d65b89c7cf9b8d7e08f0ad57a08fab9bd8f452046d056c46af3a8709c564ad985fab6bbc6e975587fb265c4e1bd1d863b7f5cf288c888d484f9e66d478f906fdbf44bf297a35a8895)
(br 115
(pk 3 3 0x4e351d0ed1)
(br 204
(pk 7 25 0x2f891d3588172489afb719d61a2fb08acb2751aaeec2546467cd1f1f5bdbe1ec0ab5417d2d66aab0f6328d4349afd6a3e9392c199d5a92f7cce822aadbd3f9860a6a57038d766b5b73130fc6b4e2b19e6b8ad3ad10b58662467ae6b6bbc0e964cd5a751158cb8e5)
(pk 9 35 0x7cb17b8fc56595c6d9612dac39f8657ea6cf14250243e7c82e6a3cff0246af71fa6872e4c7563921dbdd37231318c4a1b87dd68f32e04c36ec2a8f75b787b26df93723271d098d77d6a83f8fca7adda34767532b8c278f75b7c755ee62ab54dee2c905ada68286b6a7f886f43e34f1302bd41ec1b7f0d2dfeb695438678e15af1eb9350abff4e0cdf46caae764a92fcbf6257734b411def0d5198652836c53455bb9ddc78c3357f16ec4c904759204ad59e721f1347b9b4e0f1a1a8983958566b8ad0cf7fb173415b17cfd73dbd7b8d9977eca5bed93787c56881c23c3457399ca56d3eb9aac464ca5fbd1e10c3b98c70d6ae77a7523a211d690efcd5a715a6e506261a2532f0deaea86eeb5a95eec9a3e5dc7986de263adf5f82318f31d269dd0c6b435f29b9777dd7e378d6d4567f2ee347f825babad3e7887b1f39e629bb2312191dd63b7bb7d84568f5f9f36ad9026d51e89d116a97bc321bdcd44d6ad392cc86b1eb022b4dca1ead1986b9534fe3f51270f4a52cb4984c7c358f4d32f15aa275b17c64160b01)))))))))
(br 212
(br 156
(br 126
(pk 8 27 0x6f1bc6b7a39c5f6c1f36f987ee4e5dd63d048eabe9632178f5fc84762d1fe77d48b7babedf137583d8bc751c8465c8fec3562723cc623f1210bc64769627943de68c3a8b7e3fd9ee4c61f2217f16968d04c6591ef36f91dfe267f61b119e445f65715ed851e894585b6d7e15897afc766f3f4f97239121394a698e668447c8f96393d1d417126422c9e8f473d5367b7cde9b8ec093189cb799b)
(br 174
(pk 7 21 0x42675aea261f3d7b7589a251aeb2c26960564f110e386dd4e93489fc1ac3bdacf625b828f458bf4be7cde8b4d44b89558e7f338ebac52d9890e1187c5496137b9cfe2ca1226344e37cc96070adf2eb54516518f16c26986ccb7e2cc8476cda1db15b44e8f639fcfd6c99)
(pk 9 32 0x84834e1b28cd1b85d444b5141d09527eadd8e02db5f918b31d3951a6f3f5cfa12bf7511075bad58e45b647fe1369dcc6b07452d09f4a92c312ebb8b309166f417d5da712e84e79a7512d5dc8dcd6d6d42594a4ad5613ef16ffe4e3a9d7e4981812357cfd468975bad5de8a5a17b260aa246f681812d778d8975ba92b545a289d5c2f64afc44091f533289c5f389b417fafcde7fdb1ac8d56c73f9b5c5532de780ab659d595095dd6d2d69c4e643b19e1edadd054d7b6f8ffc2f455477b4ce2af7baa23dda244c7bcc84e73409f3f0cb3fb1005e239fa3d576575aa379b2bbcfd39adaab3391bbc65be427f62649a70d2ab6c89c4be7adab51961758ed94c4ffd25dcd3a3d3202124cf1473c364616b84b0102b289716ddc5b767cec87b299386dbf8e53451b525d63b6c89fa437249cd499e79734f5f39f7e8e7cfcd202ae7f2b047b8c64fd2b435d63b5ddc5b215aeeae277c8b50d5616c5db4093fa6988a6566b21849cccecf138c888f88e427f0fcb8f)))
(br 126
(br 174
(pk 9 38 0x651ceb64155af44a5bdf47abef186e8d656f02c2f78d02753b5a516f70fb6f228ad3de87b441a177b965fe1f334bdacf4d0ec795416b6111dea3d1d431bf7c7b5e02e2f8c7a438b0f5bfacff1bc5e52f0b7bbc678cc9d99c4c757bcfb91c88b6fa9179f4947b5e673f19cdef7260510692b64b28b134237d6dc87cce8b1eadc552e4346b28ed0438c733713bb1d4ea89ef48e4fa2dbee7d7692bc6426741e23d758e90dfc3333cb1776c9f6213eb60b7fa9bd46b899d7e2e8fd05952f1c3ae207d12a6def46f5538db3a82472a66fbb23f296d898375a6ebb05bdd772d3ce761dc6f316c45fe3b21bdd7f14748be33dad3d1ebf3c6e4fa4f88e7465fe5bb6d308b10f87b4cfcaa5b29a7c3f371c8e5ebfc3e62b43a7a4337d78deff27e08443f1627c32a217a08d6b493e3b3ea2e9e529b39166909049914ce1f2134e59690ae9a6edf2aadaeeeb7bb6799b)
(br 216
(pk 8 29 0xb6ff9166a247e8b4240f30d33082476bb17c56392129b57b36b25094f99c4dff2cc72ff26dac7afa2d736d64f9888a0abcceea3e1b29db964b4230a2a58f9f73c9a111f532d7f9f46b583ebf2b44190bdab63dd3d5f7f9f54dc82fc70fcdfcc426f4f858928649dcf0ada5a3bfd932f759791cf43a4751625a437514d6d2d721f8aab1bdfc472d045fa33d75af17f14c46d2f7cdf4227f1c8ae7c0f23758b8e8bf68496d34bb611024ded96fba8e53e84bfe5f858868257dbc9f3122d1dd8a490a7c82f576362745f32923155e14250f67da08cbe55f2d8d2ed448da757c7627ca4509dfbe67d21059ea5b2cd0be421ba23b1d5c6e682ea967f1e6487c5d6d6a4b3c024df6e69085e463f59)
(pk 9 30 0x45b0b95cbada391f1c9d99f141fed66c7d7f0d95f8f5cb8f568b367a8a0d30cb1115cf514df5188c175e13f84ce4226a8adfeaf2caed9ee24c3d0b4131612cbfdd40789aee0b1ad4cd11e23d3ef5f47d530b38dcba28aea3851ad9652cbff9916ff39c78fd9412ebbb281eb68be3f6198bed329131f6682dcdafaaf9cbf6bf11578f73c2c0b198a19590fd0b21bb849b5ba91cb02d1586d812367355048f2bd02079d79db3f91ee4079d8bfd55ee6904909ffd16e22b3f9f4cb8e66a1a551f89bd26e19c4206dc5590f628f82ec78f5d79a323e585a5d45325b330e6bebf07dea58587605f35b17d2c968f6b1362968bc0b3da671f2ca289bfd10682df02499198654946d96b6b4685e52f2f84d189f9673cade1d6768a476fb888bfd7ef4668252ca9657db58cd86593105a5dbbb2691f156d6f898e56452646629179176c7a9bfe19ca14a3e6afd444c2fe219dd8676b23cbe6799e59bc9)))
(br 114
(br 174
(pk 8 27 0x987dcfa6e8f1383fea16df45bfcc5d69a9664f8c3f1b33cf459ef265ddeb1ec52242c26662aff888c8729b794dfc0eb125eb7c89e8a80bc633459099cf70e14f0eeb6ff787bc5457e80a2d8ea68f7b8d2711f39f457f83cd1ea69fb90f509861f45bc6f699d49755cb299fce1ae242b3f1cfda59e6c35c539f73858e7ac0cffb8fa718f55108719dce2b78dc0949e7caa1b9a8f0d3de0385a24e48437dec2271fa2e02478ac174c7a2b738d6f6b2be5868a80a6ada1f4c0f31ba63326054964a257b75b7c3e42e61b82737b9e85964e7fe73f696bbc7f8d9679f5faf6422289393d9a178f4fc0b5fa6bbc39d46da79eb7e5856077a3ddf3fd886d645d156240f7b410ab851e4778ded7ba42f75ee2c8fe64ce7dcc361644bde7af)
(br 198
(pk 8 35 0x663e2e9c8e80e1633c312e3ec9392773952bf06f71b38369b8717bc661b102e08c6d2059f8169a72e2e6f4672f9fdbe18b39fce5cdc62c26f319a9311770934ace6673d6137a02b207320f8cf38644d5310c4aa64b5bba827a2eb6b3389aadf21c2eabacd76f6b99315f0b6f9671c32ef339fd18ab1f12e3f0bcf5696fb25ce2659cf16728bb0e0b15ff8174c014380a25d0e11ac268cb4130f34460ffee777989c4b773bc66f42ef361bf6b3e585f06e6b909b7cba23cf1129138368659bfde417f0faac4b82fefe382e9e3f90f6f5946d85de7bdec2b673f84cbdc5cd7ff33244d285562b3f9545d75238898e642c0b39a3d38f)
(br 216
(pk 9 32 0xf8a43896f69540f1f9a26ab1fa98b303c55ed05162cccc3e6725a9c71485eeabd7b0e556fcd29746135da2d2d6322737be5de31754426c5ce0737a6a2abffc46fe071fd322d5e1074caad7e46e2a6421f72450ca9c70644ded6d62fa92cda2ccaa566848751114d23ca22e164ae3578fc84e512bdb4e3cb95ac93c4dce8b1754c5f2365e623452b1604c91a5adccacd5684b6b5375456621fb683e3649e2632b68ac4e63de0d898ba5a6bd9b5088aace58e2b512aa2d4dcd14c73c670724f1178cfeab07ebd8ea68a522b730b15e2aeff369e8b316799e8426a4b7366fcb30e3bbc67addee2ea0b9a52d7ef9c955a6a2bdd459d4ad6d39d7948898b4f3f955de162145918f9cd16e75fa97654b595486ff31453f8cfa35e47111b2f80baf3fd30a66cadd5251d90caa0b37ebd2d14c48afe78cba39c70de4bfc7f46154be843e663cef59)
(pk 9 28 0x7acee745b0d69455783f2d940f6d03c0f8733012b209b2aad6d0d31e49e331fb0d2ca48f96668f5ce3f45618cd160e379f0d131b7ca5ad4973558a41f7b1e6c838fdbe3607b89e97d6d7f827cfb916dd9130922af654945073f8beff1fadb091b23f270fb8adb34369aff0fada65d685d7b8fd141ca6d4af4bca2bde83bfcfe2396c433b3ccd2b687caf8b117fb7d141263cbda91fd12e37fac93545ee3d145316ff0dcb0ba4b421c527e01e5a912eab392aada2b7f998f45d5b5ee84b3d9466b3764b0fa24b45f4583a92cf2c8bc46f694b3695accee7132592c1c7cf41fc7148d237a3064a5e3338872c8caa4e4b5e9deeb50bd449914a5692cdd916c7095e1fab0fcf932d3a6c241f732a966190fdb497490cb1c4f28f4873f6b1fe2ab3d18da283b6bc91961a5ad4c663f0bc67ded1657a12be3c7bcc27a6ab11ffa5ad17086d5f34979c67e8d647db6cf9343fde04d58fe7dfe9a555b9087ff3f1e97718b35b48fcf3e497453270c8f521599198c4383e7eef6385e570b))))
(br 120
(pk 8 25 0x1e95f2d8c2d13bd97b7a7d75ac7c8265fe5d60f9d937083e1363b52d4b62c3615e97263a5b9d91954cbaee138d290e1361b2c4f6413075bbe0d935aa65df222b55b4d3f04c3abd05b2b723291f8c91c474e5794b0b9cc7b71bdc838df1a15f2dbc82c61ecae33218386edf69dee324c52447f864b63898b4ce526e36b6c7391d5f91c3d812319556d6be4fe47c41f2a89d2533c578c847ef55e82394717c0f2df11159f65292364d1056f58e52463f19a6159a2931147d5c7aad61e933f4adc4b78e5b65cbbe9d6d01fe05ee13e89dce25d92524632b218c63967a31e39fd6ada091cbdf3abc9aa43f56d04a56e8835dd9b56959251f1d8881ed5b21cb1d10b)
(br 115
(pk 6 20 0xbb05958ca246642c651eac33acd073bcf514563d9a37c4e2af39c9389c8dadaef6b16d8fdc47b1c68369a7d748cd5ebb637519076d67eab2923)
(br 118
(pk 6 22 0xffb6a62196327ff525f79bfce75828d2df103bffdc438fde671599b5098769514573e2767abc6d168f64b0f3631317c0f2923)
(br 174
(br 160
(pk 5 21 0xf98aef0291e4ef69551a39b61f73a08ff3d5b5e3f3fb1d2c8f363b3795f6ad9)
(pk 9 29 0x39f23c17d42def7e8ec0b8a2dc71b0eb9aa43227c7bacb41c6c776c0ec453eb7607169d1d85a8e9a4d9299c841f7f16b0c856d6492e9ebda98fe55075b63d46d6b6bc261f313fa2a979dfcc67e709e1a68b6d8dd175bd16add7c07137f9e86e35dd8156973b1cfea636af75cb298fedb638ed34e60a7cd7baabb7a1fcb3aa253a8b75bdc6e08e5fe8f16c577a5a688af5fdce828b1ee96ff5b5b5e19b0e3934d87fa27e51025978d83a5a6ecabeebbf22c8f6706ffe3a7fd78578f2b7595e0a825dd8b65847e96e74df7c23ed23dc159d15848a5926cf61a17f91ded4546adac1badee556fe488f17cce7763b57c3d8ad3cb4dedeebf44880c51ad1f4484660fe79645bfeb6bda6119db33c3fde6772f188f7b4c26a6e9198ed16ef623d9616f989ad7557ca78121ec3e7a3b2f65a7ab8db204ae5c7672b7345a1305470018a45f916e4a584eec5a26c426677fe126df871fc857eaf9c8cdfe7ea9baa5b3d456d39e1c7e23fc4c9ae4fef4472d75466bb02d33acb778c3eb8e07dea084f0d5e3d05214de6eb1d458dabedf6f0bf5a1ed49aa60e96ff61514127))
(pk 7 34 0xea8ef7213d7c8fc6ce45d10fbc6276dac3f525730f3c0a262b23188cd6d3390bbc16af8dbdc7dc4b257ffc38f62c07974d1e6797705c7965fe3fe613eb378f4c52e0977270c9138f5dd853741b7558acb23f31df2dc4c1cc48eafb08fed425d4c21b10ec25dc9c7ee25741bf))))))))
(br 232
(br 156
(br 166
(pk 7 23 0x8a5bcd1946a814fd69cbf8ba4bf4973eed5c08fdd3934d6b434aac2bca5b6354b6c299649398cce53414a85981e33025146b3f4656d848517377b92345653fb1caded02bacc9c849172496b4f4c84ab8ff2c1f6e9496318d88c75a36a2e6e7ca64e967e8f2e237b588e60aa79c67b5ba5f)
(pk 9 36 0x2da9813d21098da1817b4632d67cbea4a15349b561a4595247c9a855125c2f18995a9349c5901e5fff8918bf86966edb72ffaed696fad8d909e94a98cc98113551aa5a26a4bf61ae6934974302965b6d42f2da6567c4f248968a0ee665cfd57cae3e1b25d6a1b32e33d5429d664ea29a35aed89e62ca5b6922fed6097197b5fa9a35a58fda4824269a9625c4fa717b7136dadd66178be5b96a226df312136b0e36b96f4672437669cc7d4cb3efd312cc590d22cc6b5245f2b0281389d2442fd7b8cad2b5a12e28a6d7d42f2acec26de0e5fab5158cc77a7df1109c150a238e7b58d6e7c1e23bf5d5c52ceb563d6f1903df9cf9cebde073326e6f734110dea5b89b2adc4885637d5a3ca537175391124f3aefc228d6abdc4c75d66d3d127723be516df457b8993bad7302bab8a897f966912dacdf475b8d69ae70ed08aaf467ef3fadaab1551b12a4518877305f4c3aa6e7239305e84b66c0f16269d31558da2d6a4d2254e6fde50ab815d95cdd61adbbc2a1d16a48e867bd93921af8743ae54cc86dfe650e0762a632392b9386c5e1f55814fec7bf0d60bd0a9b1c2e90db3fcb63))
(br 174
(br 165
(br 77
(pk 7 25 0x2175a75b6ef45ad5bf6ab98151673e54b21f05a7c4ff59542f16509cfa4754ddeadf0beee7342ebf2722c8a596c75d2d3caadf1121625b27caabb0e619bb340ece169cf51133d587335d6eaafa0ad5cd564c0e07954456f281c759c6bf22d6d3edf374b7cc4e6585c2f3fbac65ebd213b511af)
(br 62
(pk 7 21 0x9f3ed2ebf313ff617be416b3e2bb99ac847d9627c179237416969a435b811a4427d32559ce4c432f6b1f4bb1355ed66e8d8ca028f1385e7e4d5f9353e225a823598abe73cb2a2be5da83b4f9689d6bfe3a799ca9a2caab57f)
(pk 9 33 0x137731dbfc653f4c3ecf47a344594ca1c734fd240e3f178aa1696622ae496dba42efe5be724a0f5f9a785d7f6701d5669b58776cdac391f4d923773cb60f65339d79c534f11495d5097e315deed94442f4d19d4c4fffc789ef94c84ea8f457fb4f57899a7f3e46ad375b9098706e227b93381ea7ccaf074dca1d8d229cb7c35f3c7bd827ed909f57b33e6d2aa35944e5abf4d39c86db7513afcb6bce67516a6d9827510f311459cbfd1472e64f8442c193ffd2d16dd1513e17932db9ba99c4414b4d31cd1e8b6e99caaf7567c16335e7027343b58384c275e72968b5a46b3ad5ada3dcf343a8aa6552be2c85fc69e6a591ddeab415b1b69ec757cd3cfa9f1b593276f89f6d62f09cb309dba33e4b9c6e85a3c646e9769f1b57ff9f867c12f721b26a7ceb293489cfb744572540ec4caa78e41f7c3a22852503b383e573acda3d140bcc070fad09ab8fcdd205957605ea2ecdde672809d9cc4fdb821323488847fced48f375cc0a6ff54e66c3afeeb26bac11533cfc456a6fb9833e67426d6648f4258d7934c7df07314599d5e75bfbab98ec7fd2d6b)))
(br 158
(pk 6 19 0x2bc6b67d3ebd56e736ca2e9a799f6dbc768b2ae987f760be281433d4fa37fc65aeaf754c6d7de334d6722ffd14c4ff0b1ac656c395630cfc398c68dd75c7)
(br 179
(pk 7 21 0x5a61a7dee27fa94629ff06d82fd91996db0cd3eb972ab0c1cd986ebccc30bd17944e52f47a0b6b45322d07658d1764fff81e3f4105951c086967c7bfd896d19bfc4eca2ccfacf2c9cc1c0e6da795b3865376d16274793e2d9d9fd596dd2cab49f44e2ae78e27c2ef331138b37f29793)
(pk 9 31 0x710c0e07439dc93dfe429f0b5976dd2689c53bc9dd2736f01ed9126b0c15d61ba2714de4fbac5e47c5849fd609177c0e0b627785f1a024449a159b4f87efe4d051fa842f69e1b324d26fff785a1da2cd31ea17873bc1dee9fd05d42b8a051f63cdf424de6cf261973e6f2abc6e71a3aa36167f067c4c9bfed3caf326746f38671ce886d53f1d4f80b6913eb21f415a91ccf7f833eb4b9f4257702c799cfbcc72d3ef6518a7545392a4547991479c689dd25b6219178b714c489cc57bc4c27f9857abf9be270285eea82266705fb22b5e6fd583c3779e51fe45b98aaf12f3fd9cc9330f914fc37cf8b3679644f955581ee723fab4f0b59dcfbc605199ba160ac505815fcc415df4234f7f8233bc7de114dcc4e5ceaf033e92c7837115a93ea272e7894e7c979ffe31ba3f37d8aed129748f4203cb3d42d8f5d8da254de0db1feb7e32db9eb117a93e7f9f814845ace628b0f82c1dff36321c3a67c7bf))))
(br 126
(br 216
(pk 8 22 0x27dfe27360f98b0d34e64de8dfbe1dbfd96bccfc9268bc722b220fc58fc1f3277b7d16894fac73d4537b072cd93d117b4e7d9ef6ac8dafdc52d12d3cb6c59fe7e653217b6b15db1bc44048ef893ec71bd6afd2ce29604bada7afed876c42ce65946e6e62e4934d68b2e337859f25664e51d866af3b60f3f6f97a5edcdbe3b6c93e63765bb6918f9af231d752d526589c825fef8edf2b8c74563de64667cb0979989c9711a5be8f5048d5eb6a8b1cfa362d962f1c93eaf322331731f37d9ea2e63b751b3f8f)
(pk 9 29 0x4dcff888973fe2db58acce0d79eff7b42f7b91c7be91ea46d68fe3343de60f9f4cac83b7d1f79b10c9cc51183ea515d5ff2c268f2fffc77ed63e8a97765d9ff1e673fc6e592e28ca656544dacb3346bb9722db1cb9917c52dde62523893e6281b631bf0b024bf22bd22f55791fcc89f722a906b8aaa5ec7314cbac2bf86853a276c8745edf1951756f1fee42fc5715b4faa2321f558fcc488f437e7f3426727dca242f117b44bd86cab6b9caa427fa937b7c3e313226eb5136159a7ffb0d7713739543938f38f9a07b6b0fdd876591e3a22dac4c3ade328c2638f5bd4b4544a73530421a1f7a0fcb7fa7d1453944f99259330c2c471a4b1788f882f5dad52693b922d13b3fcff6cf35b586f1ad2553f4668a27cfc6d341583ba0f1991e7e629a810269c68933c5e4974f3fc6d563f31738b0c59f5f2c8bb5918cdbc9))
(br 114
(br 216
(br 134
(pk 6 16 0x36f6872c899f59e32ff4b0dc791ecbcc33b7512883a30d91bf8c3a235a920edad2d0a59558cdb)
(br 160
(pk 6 18 0x49444097790dece473be3f2fe2d6c550e2aa3fda3bdf5166ceb31f0b3155b46c2d187d89edf2b8fd951626b69f40f73955ed05ed60ff1e333588f6b24fa605)
(br 69
(pk 7 21 0x523b0d8cf2afa964b1f0e5942e44f5a5e3159b67b903fb4ffa68b0edbc529b04fe32a9e6c712d0a325db07d5e07ff0b02c14421d2aa4a4ac93de2c435e4b364721847922b65e65248875c99eff7335ac47c921b6157f39cd8f)
(br 43
(pk 8 25 0x2a25df556d9715b36b326e6d7598b35a8b4cb9489abd862a7dff2d9f692caa6130ab2ad40f537b47485fefa050e4ddac73f1e04b640f712c8b35aa257b65532b3f6a63cb964ab2b9e0dbea3c5604b2a9a4f05438f96e6d66c5d33ed95f4cce678723c1d086c7c93cff2c05f9e9635c7a1a3de3f248fea2ccb22b31f192cf25e86bdd5e5469f9b1cb22b1542a269263a9824bda9b1d34546b6d6b696527b883f8665ccf0e7f558592cfc3ae639930dc76cf028885e86b1d0cfea2ab27)
(br 95
(pk 7 28 0xf7361da707e5b9cae2aff9344f986f1c359582735bccf46210d7697bac94594dcbfc44fb6fabc5670a4311dc652f1c68d52389b9cff1557a5cd08b987cd92c57492f7f31e2d59ab2050d3dbc9466df5fe78baa62b7581e64a939d252ce7feea53af3bc5e1774f14c5c7b6b2c9cee23e220e3f0b)
(pk 9 30 0x365d35aedc0a3366d3f5ed0af7be893c7dfb638fbfee7c9b94ff8f45822fa49eff4623af91f9e4783c8fa67cf12991e9a1f3626ff1f5fcf771c93d863f9607c4e5726abbd2d8e460e591fa9a122605dac49e41736fc7b8a925702a9965b58588d7e5633e599f1e7369f24cff925ed6331fb0cd6b32e524aed86b5c5af6bf7387cce7d25bfbaadc44978e471f8a76e6cb79a259b7fb1d250281e2b33ef8aee4159bcc5a5ad64bcfb61f96ffc5564cf15f2b1b57b263dc5b59163e65cb2161c4914ebd6e72ca07ba8571dde33685ef89d12672d8ee68fc4dc42a26c71f9fd35bf2c3b1577d8e7f1f9f7fcb77116649e3589d6d9e7d23e63ea5b2e5b6f9495444e4564bef3fe6b981ee24b7d43099f56a84cc3ffca71f95ec38e7d082dc5eeb1c8d6abda26d3c5649e07ad9540a3bdac41af1b2b89dcc44cbc711c78ac7c2acaa6b26b3))))))
(br 204
(pk 8 35 0xbd8b2d6b135ad6ce8b5a40f336f784c3acf6eb36c99819aea527f43509530d872ac714991f8984be9c7bd66fa4d157ca97bbc0f4959235ab584e5f559576d08926a27f4d19952169d0d2d7155bf4e7623eab8eb3077d4d1f86955a2cb255b11f07e32fa52a6aa31d3c0e1acaa32121f49e2d2242a6534faa24d7e571ee3855891aaf2852f7d23bd198f51aacc5a724f13cf0643eebaf1175ea4fa1f8d78ee2627f1b69e272d6cb698f9e529ac9212542c36463b2942ee77355ada983a92d39644eca269bed033be9ad9eea8489bdd2d622b48cd5ea666d36521bcc095acbf537794af795c42dcb5f09c33e54ca8c84ae49eb60b2b)
(br 198
(pk 8 22 0x7a42326f028e77b9e551b16a273309594892a913cec95b86cfc4466f7210d81e672fffc6b0e7f8d6efc701548aa050dad7f99109ef9ea68ca8b267131754cdee763a2c8c66827f1fbda535616ac8caeca5cdde25ea63f2bbdaab25c7a2bb2b3c6b46778f5ce879856d4326cef73ff7023dcdcb3fd2ccc36420d0b9d944dbeff73c72169aac6f230ac14ee36e6ff1e23dee5732e5523cca2cbe12e32786588cc7e25ef68f85a271ed5afd1e3a85712a710d655970c2a272cc2b9255fc85e073f6c80fc0d9f294b0fcd11f4ddee625d122cd49174e74d863625d16399af43619f10ebe22ab20bf85dc729a333699b79a981217a6f7950ab8b2bfd64a6553f0aa10559d122cdde597fb9d8ea4460cf99935ed1f2b)
(pk 9 23 0x4b118abfe2b848fd4911c79ff6c2f8fb981c4c8fe64787e6ad8d91e3333bfc6d356dc9952c5fd396c65343ba732e49f6d521fe1cae799f1eb6ad289525edb711f9bab88fd563265c1cf586ff258f85866475db7c841c546d2dce674787d88ad609e6ff81e4296f68aaa40f6d5b0bec42665a733cc4d9fe4b92c647c5b5ce6d9e160ae78284e21bd0f9182cac73957f8e5e8759c66058f8e73c472f9f61787488bdcd19afcfb17edc3df985bac13de59cd897b4241467f91991edb8fe7c1eaa8c8ccabda1b5fb9c7c0a03cf73d761adce49f56311aeda1525c0fcc35b3ed9be0ef9295b7fb92d9ff2e6893c3ecf2b3fc2c2a3ed1a921f1ac4704cf967a4b15624bb6198a86ea296558d3fe3d7278f4af7c6cc25424ce2a521f1399a474ff9bcccf0e4adfb7cfd3d0f85e964b9b26cf30b198faf))))
(br 120
(pk 9 31 0x274d02b8ae40f12eaf1485b650d412294ada6dc4cb91b6b17c6457ad1f0a871683fc8ff24c7235b73bda3f1b1685b64f6a28dae5c7c0947cb0da29350b38d8eef25bd290719261171e528a36891f9ee4c4f92a4a9bbc1d358744968f778c8d855ea9b1f299eae1b63abc4ce47b52d4c9d6b284ee2a67f4642536b961d6c6fa2cf56d6a9a0a6ef7758ed0a5664d291157a922b95de33f25344cb6592f663c6f6537d6fc80933d18fc1c4eef66d367e40604985ac048fb0d35c5b5d132e2d0258e7a1af0cc39a8a0f872687e89936c2765d95fa4b07f6b3225ad5b1663f428f2e56b15a889884b9b63eda1691d6a8f15889caff3c83b26cfbabd4c04955b463c78f946f2e67f132e1647816e40f5799d2553cf2be592788b9f49290aae6da67db32eb5442a761d2241d961b28b45640b2a30cf5b1ed92611eb5f2f75ab9eb6b0e1adac3b33a71b24c260245616b50d13b28cabc046d7940e4d642a10957b8ca37b5f223963b1fd5c7256391f7792c650b9bc1fb523931c9f85ae5be3b9a4b4d5dc4b8f2739618f47cd9ef9444e232232a1c2acf597d)
(pk 8 32 0xf5648e6f9a00a1e6b273dcef71acbdad4f508c4d9937e77913ac108e51c087732acacca0a6f1160d5f32f1392fd6eaff781c995ff7731ad3767bdedc375588621bdea7e9bc4583036b6dd9e235f34e276560d5f3b33f8cd2bfd673827313b51379f39519dccfc0e34121739b167f0ff1c3999d7b02959a07afc0e662695dacbf8903d5bbcde828b65469654884667a8c7e988f55f26f7ff3dc4d1aaf8cc895a627f2ca091d31e80f6e8633739bc858e72d971111fef9770af52eea6b4de26e2f681658e6a76e4dea055dca656738d711111d359f94272dff08a38f))))))
(br 242
(br 156
(br 126
(pk 8 32 0x3ef08f77d770f9463db28d7137e9c66fa199c7b1247aaf31d5e9d946ac4e2637a91cb7c8afc22e252743b3209b9111d1796fbccf33c896a95d1420e99fa2708a390caabda2423fe4df255f0b27c068bda84a15b5ad964fd618ca24c65bff7264e52ddb5c4c25945521d5a7fcd0f9c0a2a3d9e895b3d5ecc6e7d4ccedf139bf984d395c49994e6b6df04d8b27a2fa123d4ce71588c659d6bf269218ca352ce4b42f7f1eadbbd6d558c98a5a3)
(br 174
(pk 7 21 0x1a55f9f32c244e9a03ed9929a5981deee718b73709de73dad0855fc21593309a923e65b68ca55ee85e7342650e7207ef52426aeab39cd29db2b09dd67459e5dc5589498f01e3333c3cb18992d954eac509ca9d536756fcf74f7ead332baab6e3389275427ca4d515d8764f00fb72c5707f0c39cd6ed427eb32db13ace88573c36c967829eea92431e313301)
(br 90
(pk 8 22 0x8602aad34ffa71387dbe138d09dbdc4841a6b814ef84150d2d55adacf6f85eae3645b619727ccd3a31041deb89ce69cedab64657ca6d60746350f6a61d52b6ff0d91f3c6d61c3dfb86dbf0b2c1b9a42a6b6448489711593dd660ea6355dd56ef45268fd130b65049a5d286a590baa2aab0ab9a0bbc1d6d68a3d44323ad0d29244cfee66a425d48eeabfd764d22f96f103919111ccb7c0d72f0ada808c8be8ac4f737fbab948693b1)
(br 78
(pk 9 32 0xdc053b9950889125ee53df753f85ebb81e58ec5bcb825492d92b876c49776b604ba9ad3f57185e1a57733c9d67c124ce567f5245b928254b1fd8c785a56639c67511c2189bee5cdde89cf216483bfe88547edbbadb2bb512ab2a0aadd4c4feb621e73413952613328226e02b52ab36ef72189b4f2aada24b2ff23532386eeb5f838ed04ac2399eaac8c470cf9513ca5d914b1094ab1269689abb6473432746f48c41db25744a59fd4534e71e75116fa6db2598ff84738c5a742f39b3c5399fc446c841c4d2c143ec267576bbbadbe55b2c27a138bc3b4d1a338edf9cfa88885184c6d1a3a5a1c8d0acd7bbabad6adf0d2c222a79e08ddff81d891f6c7afe7b81dee55fe22739a736213a9e7f8a26c51ba213678291e5b2f9f11e9a269bca0048e4dab3f91955c6570da9d119d84985f05778b65a9)
(br 210
(pk 8 26 0x16e057f888ec9d040ac0f13c7ade644f6f85db68b5713d17f9854baff0bd7e71239422726633bf48fb64639908d94b6b0ad256d32eb434a24b2ff237f1699558156d7cf2bfdb23a7e9c866dc98df15ad9c6b593d7e65367289556eb32aff0e05e42ff075a8adf02a3445d48d6d6d55b99a8e072e104f0d108e423a7ae77550435e654b6b9ef69dcce57e1442fe758ab645a29aff3fcbb0ef690ade13aadd84353de68a4c1517f9a2c7b133af6828aea5489edf37871927b9c6c6609dcc789ac44f6c63fe314613c2965ee1be678f16b5b3e5dfebd913cde59468d7984f84bf3fa2d16bea11e72e4e5dee8d2cac9e3b71378d85e73449b579e13b0bfc27626f235c6ab3fadcb)
(pk 9 33 0xb5238d62fbaa8a597586dfb5da1e50993ce4232a8517d76c4e7ee42e7b4f3f8b6da2db2787db2e20c73dcf6a9ee8ae67362eaa24a487e5ad7f85f2cca42fb2e32dacb249e31c2112a6d6c2150aef8c89c8e2219b17ee126165c1573b54cb966152f86b32eb2ffca0cf3c6a17b89643e7bb2e317f15927b650ac22b6d926d48d8e8941717575bbd565a357f8beb68579e7f4b0f662526ee2d7e93ba79739baa2b2f2cc1287db285b8c1f0964bdba92597f9fd760b5f5712604c45f848885e7e8c909cac249e82542ab8ca32fdaeecf0f91ea6890717dfe575a9643e92584543db650a0516b84b8997af81c7bcce4c5a79fdc5776cabe5ab69ef9ea6a8752bf24e12bebf52e6a47213cc7416b8930966737f1d90b10bc6ccb949bc338fa22b59249faaeb3dad557c54224e73ca65c15e6c4925e85f346d6ca2ce4924f4045b612c456424a8aefd329393))))))
(br 126
(br 145
(pk 8 26 0xbd3bb9f4531c073c9b9f90a9267ac954c459c27fe490c80f34484473b79457512712f738c345caec3ab4cf378bca68a9f23cfcc9624047c4c827021a50130c26990bfc37c5b664f3637a203fe5b635f87c2f1f60b7fbc0e3a6e7b5845be477f8d6631df9be86eb1be098857cca713b252296188ae45f24aa4841aca7cbf1783e231213ff5dc8ab5d622f8f29fec489295518d86d8760abc13e12d0ec78fc4fb1d3327fad8cddebb948998f11141a5ea5ac6b35817b5777591702892a98b7dc44c4f9eb8b7d011323b9f72821cf127f999e59dac7a845544b9f6d67fb38adcea6690119cdfcf34fbdb195ffe8913e65ce1f713ecb)
(br 103
(pk 8 33 0x1868b1a1524b3c5f4787cfe26e67d7ac1badf27d8c8b23957abee633dee15b4a7fc84496d96e28f73cffef631f2bbff45518f4f9cce76ce55e4252ef22994716d3e3bd92bc3b0f99412708a9f4950acf17cfb3afe464a31e2bd7c1b917a1fb8c2722a7e68a6e51eefdf2edce34df5a19f6c4e8f4927d1db4f2a888cbd0b7cc5b4ded786499ce296f1d34a7286455cf0b0e50ba7d1286908c62233dbd7399e72161f08b9cd13f451adf3f9d14f08ca243db2b643acf9a53b61d0b1794c267d0fa3ccb9a30c32be7db73a29f44cce7f638851cb)
(pk 9 40 0x44bd435b227652d0591077e337bb8abe570bd12c50cc89548b576d2508ecd52df52d15b8c53ecc3df17c7a1689e6451cbd6130db2ba27c618cfb78eda6e2f82dbec4891f39930f7e672929cd5512f185e2314f7579a399edb7bafc2f8205bfcbbbdaf0eae67e2f98abdf2c38096dc2274c6fe7a10479d58d0abb82f4f0f89dc8fccef5cef7313ad5b2844754dee0789f27af13f340b422bce714c52517c87a9304fce08af7a2f39ec9d807db5fb9f7585e39494b2448be344af6670f8e861b692b1d3211317d5fb588f1f96724af1f85a91c8a7cdc5b31e26fa10a09d86f9344a02631fa7d1eca821f494c6296af63a64cf16db2ef144c3edacfa3a532cfe61478be32eb4685eca3a3c69f7a96bf41c70cd5afdf9b29dce686c71cf11d954b6738302ce7acfa2bf24fac306eeb72d3c16f49dcdfaff71e9c911ff6cfe7d629f3895fbe7a728e57d7eb492930ec7c0b5216d0f39a00bf18dd351267297badb91fa4a7f0e31c53e7bcce68e3b418a27e5dd8e7ee5373af39f5294bef33c3e27e585eef5b3d07f090c1fe6bf2d2ca3)))
(br 114
(br 174
(br 216
(pk 8 24 0x67db39c51333bbcb68b2511638f7bf36f91d6ee9f864c7ab33ae201f6cb284cf2c9fdef0e038d22cc7e591498b1e2f188cc1cfe2b731ba630c2fcf63913c7ea4b4f7ba7d6d60bc567b5bf493e59497f814c97e3a22af31e9b990964ce732653964e751373b1c64a9146ddebf4490964ef3f5b49a54b74ce7327d1ce3c4eb6be47e07eaaf8e99d8ee22b9e75970942be7f6dde8f5f8dd58af2ef9eca8a9a08a8cb0c2b5bea3f32e5db129b39f2335ece7f27fc53b7564503dfcf74b6f50e73e2752173150bc6f1c65df27c9db503cb0b)
(br 135
(pk 7 26 0x1d26f56aeb3448145d67b9adafc7b4cea7e0b192b29fb4598568f1907b6b9cb6b3c9aa8d54b0690d930e93afd2d0d6c90d0b5a817ce2a92faab988bdf399dac3a6ad9fe0476330703d1aa1dad81e6fd3deea9a24cd2bdbda96324afaccc99295ce7eda754b33f7fca61f8adea24e5df567369ef6a1a64c129df5653b6a48b3058fd2b09ceecf7f8142f59)
(pk 9 27 0xcc0bfc15a27938859c2d9e726f3d61651b3af398e4ef689864a60ef7fc8607bcff8f09e5be889e19dac1ed91427e6367f8729b5cc59bfd9813f5ea58d2159cffc1d2c0fd67923dffc63d4885d195b416151344e490a59f4fd16639ff2db1aa451fb1aa1ccc15bea6a59c4176c3f1939a6f1913cc1e12884a0b7d3f44da7bc6ef7b445fe05875b4516f302669a17b6b5914df47b1506ac44d9fa8ffa4a62e2f1b9d1e262a9647995eccedf1e904bbee4f771314b73a086c9ba9d0d9f4b22a7a5b3f0b209fb0c166773bd46aadaf73dc172509d1ab84e726059530cd105ec79fe822b59310c4fb6565937cc7f9e8542d379a59663e9cc6d6ded0295adabf0e914bef0b36c6d087b4d3465052c843715fc09c599faf1db77c6aa20caa2a858c8ebda8a1d4533028aa7a334d5b2167ac988d8729898382c5e38f52c9c89b9bbc163d671c8bc7254ab4d365be71ca12d9115c4e3a62b642e20b0e967399daf9f)))
(br 180
(br 158
(pk 7 21 0x112c719109d3febc7e894370ce9ba865ee19a68c1563b39135e86071bfcfb21a6f05fc6cad547d611bacccff4b82f74dfd1a90da38fec72e91e07b1dcfbe8a5306f8eff73bdacf3791db0bd83f0a99f59e2e897a92b3e80897215fa5a199ad6e40508858ad8d87)
(pk 9 30 0x761c0ba865711272b757a13470ecca8bde927f1ea13fcf2e2bcab2eeb056ce722deac74ce1c846426efff3fbe8af7a72ff1bc213904b6f042fc9f7dce0e82c27e31c4c1b7d39ab5fa979654452f66045d2b166ffc2f5ee1b2399198f5fc2a0f03e780efbdf4c6703e17f9ca99125ecad9255217b501361e8ba3655a4a9a5aca9cf9ef7e61d0a870acfd6783af6f48545de8c159536bc2f6bfccb99d9e2314ff3e98513c6d8e8ae62fbda2e8a8695da02e715b3cfd55db4322ac27a07613e5dfebdbfa4dce413673bfc8f9865087a4d85d66ff4054bc66ce237799d0173addff5603e288dfcff2baac8faa2dcafb43fbd57baeed893730d1174a36d5590db229845d0e49e21613f9c997a4b9d05d517d7eef09a35b52175cc8cc4ce0d22ecb59cfdc2ed2f1191dfa397f089542f330aa939f293132b62daa5e929faf6a33e8d6bf55b1dcd6e524136ea91c15937a7025d109519f53b97c8254ef6c53554bc6c2f0d22e8ca144c26676a3ea4f20a146dbeef7319239eb109c7b4bd7edf175015b434aad76332a174feabd1bfd38f))
(br 204
(pk 9 41 0xc71fc826c9cdef19fdeeb5524c9331e18137cd6891641ee642ef31ed94d5496fabd82c27ed40496b4276771738e77129c914bab8cb3f668b21313bf5598b25980ac725d6d2db11894de3c7cf0c94bbcf4334d7b733fa31643f272f8420ec75b0870a2fb65b7c8a4ca4e5de2cd6d17d011a456532332996ed848de93bbd6159d381320cfcb12ed3bb2c07f9b50fa568083f5981df9755359e570a7bd7c2b32b4b3f4fac33104188965d0926133e4ac7ee7237556a96041e9d64f1865625d2d6a3d84c0eafbad2eed348a61fb2e9776041a144d8e323a0a03fc918acfeeaae377b24fd492b694d557d2cf99a05e22d7e4869605020d89eb69970721334661a1b5329269525a70d6325663b7afd9e8af6abdce9a164b39a134e568a32e77b40a26af0de56492e6935fa1b725da30ad6e9af4c56832e4f5371d98f837f56e45f681492a28146c984274f2e73e787ab7054257efa3d63d3110147dbb0e1d417b57e07bb29e3a1acfc25341ca290ee3cb24acf464e5461405c0cd5b4a504de92af689231b77a9b28acfacfab)
(br 216
(br 166
(pk 9 33 0x17ee7cd91d25153c676295402d09d2ae381e638154b95dd4a6dccf46eb2dc8dd45d73a97b2534aab705562bbf88d896e4ccf1b960c9e474956ffd5e12e1b5a81e2e836561a4eb2baacf2f84bf027cff85704a12e167d02f958bb0bee8fb250be58111d2f3af1b3dfe54462932fe05e663f95962ff3dfe929fd6a3a1d47442f8a954fab57fb3d2cfb5b453fa3d31b52437653ec8e9a32f757f7b5b5fd395589b814117c420f175fe4522eb1ca92abbcc4376cfeaf430875e2f9c9f56e3a322aff5ed8e059b494af9a3273d6c5d17c568442a617ebd94986d927bdb96155cc502d2d348e6255578ecdf7cbb17cb4083435b201e1b0bd38f2e7fbf927fec25d5c67fed09ee9b6e53ca7d1d50b4dd6a69d1c1d5b3baaf37bfa3b75a1a1edfe2faed0aca542a8c2ac4fe93f3)
(pk 9 31 0x16d1895f2f24fe32659925adba72692e7fadaf76127fab9fe4e3ffec93c97492bc64e4b2b6aacce25a2bc64633b6321d944bbf462fa25e1aad128ab65284869648977ecaef189cfd65364b64e78e7cf2a8b33f4ae5913b9b2a126adfc8672369e594955f257139fa8a35b2ada59178074d24f0b967e2f8a5e652c2f21558d9332958ab9a552903addfb4e2494d532ece56b738cdd662aff86eec9bf273a4f5b4162a992128cf8ff2f1954fe0ee673756f9bf767f378ce1d6a1a1626722ea77739fa5f995589df47d45af9cd8e52ab3f8fc34a25ff4c0e3319622dc1f4f9e1f74eff159149cbe7795465372853558f139cdecaf6ad5deeaaed9e7f4633b9d944b80e3b736c7cf7523293f8fc0f5e3bdf4c927a6a2cb2a0fd863249e1665cae273f5956d17c56591305))
(br 198
(pk 8 27 0x2f6e6551999ce2756aeb3537c8fc5f63b9d12465916504aaef6f8d6aeca527307ff1385db83c7598123888be8916a913395f8b2bfbb55b896e720b2cbd7599cffc7b4c1d13362d05758ec56786270d7765fc34c2894940a597b5c0f1226ac26a8d76a1afacdfe1c428c43197f1ebfcfca82755bdded24f69cb219858678e1ad0b881d1b9cc4ae782a8464f699d4d124778cd94dfc5ed1a90c931fcb0ceb75250ab53f82d0831f94ffcff399dc3f054490b2950ba643244a42abd46f695cacc91594bce7c09561754477a64dec35a30a9317cc91905b49aa1767c5613992a6fbf467260a97d1856f70830beae7c93bbd6782c4ed4c23f518cfde33ff3fc36c2ffe056059e2f86b17c5f4c199089bfcf6dca48e58bb467ff3397f8f)
(pk 9 28 0x261ff843919984666c4ca332ebda61a5e799dce4125b18f0cc97055e332e42eb5b9eb99a1c99e6b330d61cf45f4111362aa59f986ac198afe23739caad122b47db11f301ccd567f655b73716159338add62eada32f6a0a68adb81ee265dd4b20eff78d567f3d73524c42c5bbfcd3aa9ebe505c4ab9c8c5bf37f95908fd0de532132f88d94ccff1b621e81eff2a2bcf1943b89cb9cce462b4d7fdb40e59338eb4ecaa04aab424348971ad9ee64263844d0ee6cfb6229530ad9b311d79a3544bdce5533bd3ec2f2291330284192e2e96cbe428241462145331e7b8adfe8a227f78c7edf190bcb2d3c84f41d6c2c0e7f0979ad9f2f9f17b8f735b56a1b1a5c0916d8566997448fdfeca460e7f8d78445ff26175652d489bfe558b24c5665df22e81eda13b975739354bfcff4619b12a524fc84358a9feaa2ab9028d9905669ef304e1d44b23649ef7422563f2161cf33c35cdb60ea33d1acc59e2252113fbdd73bdd0933495534fdff381b673e078be62b6899499c5798f56cba331e37e3cb7cc2cb6075bc2cf02c97884aa922e898dcbaf))))))
(br 120
(pk 9 29 0x471badb67a4474de64f49f4dfb734e84f7af3272c782daf44bbdeeb7a704a7840b7f0ee34a2b6a43a496dcdec2daccf8ec302cc918d4b208f3a425537b0dc9ebfac9655aaf0cfeaad20518870d1cb24c8ed0a63712a0d5018f1f1c88f287104de1f7b934a49754fe9098f05d3868cc657f7904ba7758c794ae4094cd8de367619e6e3d13be47bd30c508e9993be8ac36c7f2d9be20d82d9ccbfd29714546871d66d1e585504c68a2b46bdd863a7245225ad78f722160e869f96ca423dce7b0c80d7b6b32e5dc9d043b2c670e397f5a13b6b1f5b4daf0992c3e205d10aa5b180b0ce8b98d234fc5b96686c84a1b893e52d019ade7574ee90f6f71bf2863566bbab81c6dcf6a3c4e7b212cd5a2b3237f4deb3eb5545b58acd8dd5071599a968fa0f0948fca4252b6a649b5da86f0cb4c8c631bd30e58c8af6a1f6d5684370d5996be44d59a31b6b51c231c78f93)
(br 106
(br 154
(pk 0 0 0x0)
(br 98
(pk 0 0 0x0)
(br 116
(pk 0 0 0x0)
(br 95
(pk 4 11 0x2dc84e41cae75629dc270537919cf71aef)
(br 101
(pk 2 2 0x13721b7)
(br 204
(pk 6 22 0xcc8e4355a24fe55212cb9c3e26357d5b77918c629be5b8a421f9639571910c4c3ee78d65)
(br 210
(pk 6 26 0xbf071ef99fdcda6e7db0d129e85815ce73ddc2d652ab31b71ea31ee539937d4ee8d5b00a6a1eadcc512331312e27bb2a5f8ac4cfd17d9eca6c35ff0ced8718992dc5)
(br 216
(pk 7 28 0x3e46a9b91c3844a9744b76862ea1318257791c1c157d7bf2794f5bdf19b70dc2d61384a35141f57186bdad9faf74f48e7da12d3a2afcae1fa8b7059502a9f3027bd3ef89d5e0e9dca8ca2b3cae2656313dca457f)
(pk 9 31 0xbb11f0cd57e5d939770604646dbef97f870fa3c0fa74529ef73acc2c2ec3be8286b7f2cf7ccb769ebe0dc1e34462108f472a1f159fa0adbd242b89bb7f8bb0ef1cb0d4980f7635829d6777d3a8bb12785a3d5f3d7b5772ecd66ff2a3f49a5a777d230302ce25cb72f8ca2916350cf915b7f2807d370e9653dfea6f7b705b2a34fe2f8c9f6fb6a210d6586a42079a790db8ccab961c2bcd147b1a1aa90cd9e7e964375b55e7a7f466fe503f786b1eb6158586a27ff014c89709239d49029ac53355b69eec5f5b5de5217cab286b1e1aac92c2dcc655add958c4c89756b2d46a5d82897524161ab0d88c7a96a43e61acf2839726a9d6770d634fe6f82d3bfc8c55c66e5c2105d961cd4bbb68fb9e25cff2f8c82cb21a8f85d87b717c99d628c7986afe5b078d19f76560d6582b2c2417435a59278d9eb4f73b2a3c4cc5091bbdf406b42ab46a927b7cabea3f3c352cc4b8c977fe5fd33fec08fa0b1524f468c8976799805dd99b3eda7f838d6a624f26b696ea5de75b61a828ca3595ce242a9262915fcf91397c02be43bbdd5951e574519136795d9f)))))))))
(br 174
(br 118
(pk 7 18 0x7139bd30c15e8de2ced8dabc45d508575c7c439ff1e6181e61f7b9d34e7432c4546b08da3d1c660f4c41b6432be690838879987de4d8f2b2be29f35586ede39a0abd565753457fa6bdb6220e4e2be2bcc455f6a2bb8a6914a83bab1d06fc42754adfe5713a3cc915d40f5ec72bfcc6d74be995e07b0d4d0963e9e47f13fcb34d77d1)
(br 104
(pk 4 10 0x7a62b629db8f05b7d2c64544e59)
(br 94
(pk 5 16 0x9a7776a6cf77838a8bf9bbe4dab410fb0dcc658e2605)
(br 160
(pk 0 0 0x0)
(br 196
(pk 7 19 0x2acd45034d130e68abd57fbd67888dafc162fcb6bfea69fc535cca64cbbbfd107e34e04a2ce8aa6bdb3f0c7875d5146db3861d6d5ee675a6754222cf5f82d1e0a2b9bcfe3f23b4ebda1a55dfa0b9dd81d05738fd8e6f425568386af5357c27f236e60b5f95)
(pk 9 38 0x1bc752cc48fe7d12f6bc6332a81ee77badaf7fe5b404fd2cc2cd5c5556ef4d60cc3b269e5baa7349512af3383a58ed89ed3dd5315ed4c55df6d0f825eef07a39e73077d07b149b6564c97b87d72e7d3f485492cb060e967a2a165305a5ddfaabe313c6b62e99d5e3b49242ef18859cbaa1f3ec7aac548859260a027010559f37bc64d2eab13d9ebb317b91ccd29286973bdab977fa2aafa880b1b62efaec95616af96d4d04de7d3f40f7ba7f0f8d96d0cb10a1a0b73533157db29bf4944894c0aff4b2157c7416570c96378e05017a1fbdc877696bdf53af4a0abc6c992c2ca646dbab57c8dd9110389aef67f52146bd536ca582c6d56ce176c7af392f1f6b0af1eab34f26ecb4eeaf5313fb040a5b5957c9b2c56fc727bb4f221bbda420b4157b9839f5b5964552d8e26e755ef984b6e1b2f5eccecf0ed09e96e589786dadedc95dc624216614d1f12f0d34a8c3b67222c9213d155da49591cf0c14732250e96421d6c8ed65070cbbaf930ab85497395ded7f82d6d9f445119ff909ec7f1))))))
(pk 8 35 0x160efa3241c7456a8a2a6ab0157784d4fd2effc994f3da7eab50d48509758e9fade1ac782d5f6f86b7ef4bb0d415123a826f7fad4168d520bb448b891f9401d1c856efa658f456f8f48994cc42cbad51f4870dee3fbb73d87b0d415c55f058e9504d8f784d1e848afab1d56eb414557c8e3122366f1ec921fa2ef1bdd51eae7d09fc84edc7d0529765c26a40fb22adf5fc280e3a2ab73b7d12924851eb75fad58bab6c6f6498990386f749caddf46654a514443eb544d6c74a7be4fe3f778ca8a149c2a153557bdd776c95dd60fdf9d51ceb1427b5474daf7c0b3ff11334eb55b5b56ab3c557ee20a63c2b2cb4d)))))))
(br 77
(br 156
(pk 8 30 0x1125a22179d02aed1ad9717c95c5add721c6ab0a871561c768d03caaafe50dcb25930df16b1bf49943aca1cdd138a4794a391ee36d04b78e1fa752d7ee2925d63b4155a34656c1c8d4b276e112fce8ed88b4521d2cabcae286b1d6c0e03db69eef5a44596fd12e226555b8ea69bac507a9fc073bfa897b8a3474cdfe961787cce2a9ddee47b941638551a9d7f23cacdd46324c4c7c512e7cfe716e8d5ee0e65df17c1d5b1a65a21d1ada814c32a82238fe546bd471a2e4fd93a8161a47db8dd463742b01318ea695f3)
(br 126
(pk 7 21 0x2296d7f7673ec472a791488999d8f35cf9cfe7989f4b2dacc63f133613eb37dcebe26b889e4a90f86dfeeb618462969916abcbe0ca72e74b72ce676190fd7e2345c45f2d4b133faf6efea5da3)
(br 120
(pk 6 21 0xaf398f17c532c3967295a07268d638ae268c7f7dd5f047203c89d8e49f23e223458afbf6e72b48d6e1f4b4d13611157ae323d3e1ed86fead55e5dc50d1a9d)
(br 114
(pk 8 28 0x268af35796a096e9a57ef9d24f28933f4aec21561415277df9ce2c85d3628e488be059f4fc2a535626f3e02f9f144a65caea5c67859865a550abb434af6e1c6059c8dcb7f187d0bef23c56be39bf0982ebc0b6315ef1c7912deac5f360166f8b65fc7d23ce8d98f1c6a75115c9d73e82df08af7de7f4941d726c36528faf17ee4aac3b23b04cea3dd6dccb28a3cd5e57996275559c9379bac635e0bfcdcf9c9f7e49fbe61c13fcc9feb2479a95e7e738b18f8cdfb7b61b3fa151f3da6b56f91f9ed9ad3c5f2924caafd84fbc0bd9098a9d0985f2aa43a35311f95c533bb6bc226a91fc518db0a7acd093e8d40a25c6b05afc3e5a64bf5bb4f2ab64bf351d455b1905ff80abb59f57bda8ae67fecb187)
(pk 8 26 0x1d4c55626b546b0b289bccb549fc7e7382bfbb25e3817be22af42918b45da33f5de0b2ab646c0aafb7d6a857d0aabe474d4bca5bf2797696b557bbc7e1f1691b10c6ecd8c73cea0aa37e31227b95f9af194f0dc8c4544b5950a271a1c0b79a0a77137d2dfaafeedb2e246af1126e52bd8a8c78a28f63addccb59519777ed91fdb18a3ce8a56e29866407a696c72b4a334670fabc395f940bab2bec6fc4debb2029680f9bcc1f47b28ccc6344de661b623c40cdc8dadb1d6b7d1a6482469fabd567f63b8cb63)))))
(br 197
(br 155
(pk 8 24 0x1de7d2fe24feb1353f465c41629588cc533cc6583e2b45604feb199c63152b188564fda19a2e10cf4a4fd58ab4f9f8e59eb2795d573461c931bda35ac0b3d6e29894b01f94ca560ae770ca7d19efc48b27e688ccc27be72761596acea52942a346a85c4c26e794726b1ce11f84ca6687f2c141c6449313ece27cb335cc9bed1f8ac96c6ab1a9b1349f44b4f2699be96b3d942a6a23d2871f77d1f1594ae6c6297eac48ae64de773101f4bfc9867e73381675aadc67bf4b531f936bfbc4eec3f74626d2eeb8dbb)
(pk 9 35 0x12cfa33a3cfd3acf0dd847e2fa2d3b89a0b4f4fbfd942f2be5a24d816c657b1258db751a3522569058d43e1a92e2eb65be3b294781e0563a34c8658e7f6fd1efe4b8a0cf1e6e9f4dadd9534fb65e8a07a34a4891e4fb24454b9f476526ef50dd281b2a0b4546a6e32290cc5eab5841ae2b657e9f0e89f8f29339fc8fa29bba87cb27d1fd8113ec23555aed3746a9513d61b19a243e59456cafccecf03d163f715db740b3b22ba9305e63528ec7e356127cdd25e07dbaab612933d788b7e1b1fb815ba2dd6894f81e4752948ecbb6f5782e6b92fc748f394fad545943e5ab3e2f8764c7b62b7aacc43b5e96113efac59cb9b47b2b8aacc5eeef88b1e4bc6347b3913051ac7757381e27edc36ffe30567cba8bfd9e8a479a1f318ce0f46ba89f3746cfd67c8fa627d89c72b0967e9516f1985494ebc6a174bfcc17a95ed0fbfa26224fa34c4337f95d4ad39fa2a3f72456536ea5baabf32cf06a9f0bac4fa6705ea652351d95166cf0d59286051aa7dff82f96649fd092613ca652b29b763cafbb2bcddef23f9a3))
(br 32
(br 126
(pk 8 30 0x1cd56127f99f5eea22b8e1e6101d940bad767e2cd4939c581b40aedd7fd89016495b6b30ac86e9461a6df6cfa6d6ff5231a96ac4c3a29bb2edbe3bf28555b3e68cee62049f5dffa34bf8273caea6f2922f113e74cf59558beacca53b1bd5f2c8c2f2bc7ca3ff849f19b8a69fa84be49ac4748c79721a4253f9eab0f85995bacc9a62afa88d74918a92cf4d2512f9772cff7d2ac3f4a6ca8c285e28c302e6eaab1d1d87c5f429fc78eb337a3d3e27cec47a7cd8d66472af906bcc4a4632dd4a7cdf21787d0d3ecbf0bcc4e9fbab235dad)
(br 114
(br 160
(pk 6 16 0x77f93313511e3d7e5352138b0cd12c3141bb79fe76821aa12521f05fb02c98f1695c972160bda6c330e624c65561dfc702ed83517cccc518ae4146b537b65fcff3f)
(pk 9 34 0x2d7364955319a1405be9b3fa895cbf03da7a2cfab753ff55993d42f8f0aac8ab9e73263e602596d63f1f0cc6c7e85c702d3bb2e5db642f2b9686e3dc58e7f55b18e7cc6a7cc2f5fc50c66c88dfaf7e86b732dffcc6e4758585e07ad42a0b7d23f1dde2cccb8987cb2ff5273116031e2aa48b30bcfadacc6e4f559640b845a634d0f94a92cf6102d5c4cb2ab3f4e52795f941de6c45f2899e66262a17b1cfa419ddccfe8cc952f350e98aac9dc74b56a7fc297fee540b1b632319c1b33a5ca5ebc62817bbdaea5da32699cb80b121b9ddcdeef783a6cfabb7b46aa4634d8b188eb08abac774ead3c8c3616ab7b9d8a2c5fec2632bef994a5d66c262f6b4f6c965fe638a3eba9f87269fe45458de48c708ce0275438c62425c5e4d7119a9aac2f6320259936923152459d9f0dacf24aa53d162ccc50a9af95244b85822664775b7d6041dcdce892342b93cc556a4bfd873c9bb592784bac8a5e7fbf45d8f75aec1d9e8a3133449a80b63127ab3559fdb))
(br 174
(pk 7 29 0x1863d56627d74ffae5dd55e2ea9a258e0e3139a584ffc91dd138abb4f7556b6c66b3e53077fa2e7b6b11e9a576399dd5458d2598b5c996ef1451696accb56a54652a3e8adcba94ac753a3258f15aa58151a22af6c95c2c02bdd57859ce68dbf8aecaa20e07393edb2eb41111d8f8bc1b434fb4dd6ba56d5eea571d9090524a2f2b30f889fdb2641175860509153f)
(pk 9 31 0x9242f9f376df55abeff3f43e52d924957610e47bacfe3f239c8db7e2dcd043113bb09f52d410c56a6ef9760a31e25590a6b94bb463f7d15ce8c59628260b7d311fb2544b4476b0163a16b6781673a74ee91816fe1ee021f614925925ed62d2f8edc46a1a47ed94281e8a683e4c5e1154d8eb9759f8f1a8fc5e5a0e597324f6d6bb31714bb63ea5bad844c5445d47684abe056ca493212e4d3117d7196948ae1231ab2bfd2178c55f350bf010d7bc62640ea6a85184bdae6c584a40c09973fb889765ff2dcb7624c62b52a75b6b7617fb123113385e3a5b47abe178e815ef146cfe72467d567f8bf71bacccb94ad512e0de555952124c2664528f55cdc90563c7c8a5b98db75230bca50a7f15967c825e8cd101e6ea8d0bd76b632597fad559cf2b6467c7a33287134b2ac5f63a7a5))))
(br 143
(pk 7 26 0xafa8b8a7c6ac2b6a517c5b1e6f5a899ee4f95f2b94af9f83f8a1fcefd4a74b80f536e95f393f88d4dd457f164727f17d38b755e3f1513ec66f9a3e9ba93c3557c5ac9a86ad505f2ef2b96a3d4a89b7268d9bab56251073794b2f78d5f69d6e355d9ba2663b21bbd4fa5b1a47a3)
(br 155
(pk 8 19 0x6731254d8d94ffab32f54558b13e8b26338f9c4377e3b6cbe89f2fd57961431bddb31226ae3f7f950d46b6b5d85ea517df2d9712bd2464d1c23e8d89cb3658994c4915297aa575a84c7c1f96157d0bc44d592e3e85827d5483e9677a905b39561f44a2c169605af14ac58ccc5914aee6d6776395b2955bc6ca97c44dfeaf0bcbbb1cd09ffd8ec1f962fb64b21b89feb57d771a85ea2b53f)
(pk 8 23 0x29a7c2f3f8d92314ebc73dca92f0c012ad1fcdd5b91934c48f118622e54ba946a45c71fe2c8c4e8c578d941bdb19e2ceb9b8e5693e5b6f13e5f09a629952996974b5b9b1446e2675a7d862eadc54fc4ba6527f1baf0fc9f65314bb52feee4482f1333a599b1c6f6e86e696cfcc78a4d72a23383c378bf648a5b3fea0c8fd14558ce4fa27f1c4fb74324ceb2d6a23cb4cecbb538fbffd3e4c166347a9576d94b258bcd9a29a5dc36b57e2d60bd3bafc3eff3182d764fb38feb76237a59deb62f6e96eaf052773ed264f5f98bdf282f8d0dc513e8a3563f508c5fc6088f361789866dcdeaf22dd85acff47b75943ed39627c671c6a1b09b9a513ec4376bdc58e8f3785ebbbc663993fc9718eac8f78e2c4f97cb7a51adbdf))))))))))
(br 62
(br 222
(br 143
(br 88
(pk 6 24 0xea6ebf63d861f46a89b08dd1b9a43d19376b7546efc8c2af71c36323cf588095720aef4e516f1a7260ab73a8593775a52949d1ab5)
(br 116
(pk 8 25 0xf89bbd6305b5ded1ef6f7c7f2bc51cef56dbf76ca73b11ead85fff311352a1abba8b7437576f56e2e07de9541df46fb763c2def85b6b73dbaafe898dd8a048154a6227319683b0f483b77c30f7e289f9bbaa0a1bfe4337c15b58bae7059f40f173754a8f9a0ed9a892253eb02a5e8d5226b17c9f6e99a8b96b0bea1e590d7c36145d0f7d2c8f9877775a1a0fd103938ce6d78628c7fc024b54a25533ecfd6bbadd34a3e42d7652ae528fb0bca3fbd5b177af1e124dbe935e3cfe9dc9f17db59f4f43e26a2a5416e9b)
(br 123
(pk 8 24 0x3a4ad28ae526cfa44e1ad2c2ef13a34fb0745c67778fa218998dd54b5a6e8376271ae09485e4f1373a09c9fd569d2d69b86b3ff4f950558df2b6a150d024a44ec2d7bb843377b0b4c6863b7561131dad77faf6ef6fba439d42c5b172efae68529505bac76857cb0917d3cd62294c51777c49a80b779de1cc6df4f89f53c6ac774a3c4e8b9f9184ff398dd28f21b0968fb0b8dbd)
(br 151
(pk 5 15 0x4e7db2ba724a3f2c321efe62b6ef47875a3922a62c38b9177d076c5dba078d)
(br 104
(pk 5 14 0x3ff7f5d3ec2c9310fdee0d1e44e502a9b42a7afe2751)
(br 165
(pk 8 24 0xea27d5c7e2bb75d2c2e713e7dae3ca1fad15c0b6e8db9cc6ea8fe2e205bc6eb1c0929e0574871bfa7d8dd4789c95173b0ed1e633f87cde2b9b4943be761653290dd49a2e27c7eca6f05171a7d94df0bfb10a36e75b65890dd4da5bb58dd4dd85170dc7fbe13153fb08dde73ae38de811bb1730cfdbf771ba47d78d969f69bb0dbe05494b8f2a2e756f73d113ec21f28c788ffdb93c550c40b11bb946eb064ceafa4de5ac6ead7560987a83ddeb8d6d4a368f1a8ec4fb74ea05e70ddea812d3950440a4ab6eab78e77f9b8dddf04fa8feb4547edfbb89f1f968987d4bc7603e3cea0ac236ef29edf2d3950db5d2e34e34faf951ef9516ebaa0f9f94f3faee8bba7ac306869b95dd6854fabd1ea529ee9415127)
(pk 8 29 0xca536995baaf9aa56a81e408af718521fafeb611a8b36c5f4fa0996ee7d80baf621baa6d4fba57198f7c364c36dfc3177d63c8f16d3e8fdf5a42ae32defa250d5dcae7d87dd22f9646a8f2722473e9fdfa537c4e543f8d32863b69f2961a2bbc2a950b07ed3e86a8db619bf975cfab48be07948fd4add1fedd05a945697081856212e6ebf96c55de879f4a4dd5a1faec3f6e988989cff1e3754b1b4c0b02dbb170fc328d6edeec31f9130d31b7cc5f2d38537653c9c6bfb97cf75a6bd287e26ae9f7481517c187)))))))
(br 155
(br 140
(pk 8 29 0x1f2262180afea1a0fa9e21db96d03d44b07bbc86b6ab39a5d3e13bb82682f543556eaa7cea4c9a74e13eb7ea7529ef70f6868d5f2232e67c27fa89a5cdc274496a2271a1374f934170c1f3530e5bd09f434f65df494b9394b8ef06138b830c1f2cd6b7f9cbdd2ab256d25be89a97079f4ce7da1a0529ef74aa6b5bfc3f340255beafe9d7dca5e6ec189d45685ab737058bce9b509deeb8d172255a4fa8ad4877e10c7185e9bbdd1a8bf58bb11518e24ad5d2bf758ed373d35c4c5e4712634c32bf52885ec36369c6e137aaa887ed2b89c0a1335759ae4b2a8d4b376eab6977fb7f934996be544ab5713b0838e9bdcfedf8532e256d3e1d82d6dd68ba5bdd8c3bb5af)
(br 154
(pk 9 27 0x18a5e9ca476bfc00a25eaea815befd888fd81517eadf5ddd5c37586e1b19d13a46b930498baa96f922f86c96d605851777e4e3925f4a2ea2ab35d8b7cbb7caee4eebe23e8d901265dffb6bca7161a159438d4476434f60ef5ce962c9029f46c376e7b815777fb24d7e90719b3189dd986e2e460f0dc4379b8c67ecc7afa7515a1b77833e652d26132a879c42c5e06f8ad542a2ef1a6ea5d1aea3b778156f86f943443d3bace345954f1ee94baa81fd5ed60c2f25ad1daff31b7c178bb7bd4a44e7665051ed175d7860d0356261167297ea520edab14feb6e13053dd5bff9ae7d69d927f9543cf7b625c2f02faf7f89777a1eb4446b963acb8a4b2d362ad83bb13a6e227ecec6b1b29e3704ebc861b8d88adf7c57a977ae46718cdc9849aadd653c436270254b90b5e99f44acbd37759177c442f27bbf1eea55621f571a29f)
(br 189
(pk 8 24 0x9bdd9bf0a1bc33a59c975618f8a9eb501b9be2fd90c38c1b94f2a931dbac094f9d22f38afc897ee2e467620ac28eb53d9dc6df0e1b165452dc986b7e4b99f10cb6257bbe421dba9e4b1b84d5cbfe95109bfe982b7ee44fafcc4aa965b85be819f632252af1ea0e7a6aac099c07dbea841a4a3625a1d597f4455f51b75db85e0257662630bd1727cb58653e6e27f8d2e3dc1e03ca99a54bdee80fd3cefd70598ca5e170d5c816aa53ca76c2049a88bdd65367af0e4f4faed4bd0f7ba5fd5f55812be4a53cceb7259ac67578d7de27cdb8a934f06ac495ac20c7687d45de0ff020fb45d7e649a8ff84d974e7d2592eddd9fd358aae41fab15e497feedc5454a3)
(pk 8 32 0x2a4bd70587dd2cbd14451abbbf6a52ed6b08b58c6cc1e195ec1a939fe21930d5e9f2eea4cab454c64c520f26bb82daee972787caef19c8cbacbfaf7c85e276189f894265fd785ec377a94a7ef8ecaa7eed8ebbf8b83b4fa2ec3c189f7b59489bee9455f9b13f6a78c07c51a93dba471c39b8df0572759492f2d96c354f816fd8655af0c87d6da7b811a82dde520defcd80f778d94f618ecaa193d9c57aed0ce952a542b0ca7a67cbf897afbc48537e7a13ea09ffd597eeb5e8d45ca55a2b8bc2b9aa30d99281bb46131d2f3febc6dbe8d0be927f88d5c887dbfa4ca49ed0f57aed5c60b0bd579431fff11d44d5c530a178470d5e5fe9c1b9b2fca8af7f6fc2f4dc9c5a77120553e8d46cad731dad11d4d54aaf4689b1))))
(br 125
(br 135
(pk 8 26 0x219ba6b9af7ffedad692ff08fc5ac62f9fec48f9a27da75b4b5045f60ca7b0dfd1d977ee2d8f1bade7fc28dd3f30e6cb23d94ff53c1aa84fe498c4ea2c2ce352f6d6c3052891304dfceab2d8b5bab499caaa5e050166857b63f4b4f8c1dfc5c21dfd129e33a993fe328b794c7fd64bb52fdd6d73399f796c2f7ba88ec0ab542b0f64b4a682dcf9f5b5bac7607a245f5ecaaf69bcb6643e2aab130299d6ae61298b2b08ecde7d60d4dad77783760cdee95fb746ee9cbbd92149cc1e19764f8286b1732d589f5ab5155445bbf2702ad4767e0581668bf6ec79d69ac61f8877e6f5b73be53739e151e631561154ce895b4b9a37d117bd)
(pk 8 32 0x1bccae9e9f196e2edd1398cb6c4d86fbd056a13ad3785ea52d85ebb5dff6c16635ec5f3e815de0789d85ed73a096e1831c3b76905f7b5157b5a50f2182cdbe44eb6aecfac26319a7c3e2a652d5fb88abc66ed10c7c6aa510f8ab8afeac22f411ab9a2d9463c89f9764f9bace2610d6ab49bcbb0b2ba2467ef0e34b2a89f32b66c61fbf8c6f627b6e25b79ba3f06fd29ba8e38dd229d21687b098c4c4e5a31954481e559ab52d5e93e3519e94a627d349bfcb4dd0ed0be7c26649b86d9f1c53dcff79c4f7149d7130fb758e05f7993fdf58627511ba0b0f89b08a98f45377be31afe34782c5fb61ba2f139b24d44a2b4c365e85a5caeb502b7b9))
(br 101
(pk 9 30 0x5fb0dc5d66eb066542bfcd85e434dde325c2b4ef95dd175aa0b46a3db2bf7175b7489179ae3744c6c2525f9bb8e37568c4ced98f7b04f9b52ce5b31a3d8486eaab153d294deb67a9ba7c4de3b712edbfc54ce31c4cd06dbdfb2aafdc4fb45c2f75a6ef1bfbdc1f34d2d3e8f139690dc5956e65de47e9d4abb2d92dfc5ea245c642f1daed3721b256e5445d4f6722fee7f47ba97cb70265c4aa5ee4a67755b5177e18cef5180bdbac253c0f75151ba8fa2ead328bf9b2aaeb13a696cb64dd36eefcc653cb6dea23b0fbac54f6ff44f1237568d3cdedd7391954fe9aeba5c9a178aa254d9c4dd449bdb2d6e90c1bbfbfa9a44f5954d8eba775acb77e4bfe8b4aec3b27971b79d472e2d3ab746545fd7a375d4de5afe918cc2575feceb26ff5d69b4b6965b6ea95a8c60a07e5ad51da5a1f72cd8ed8627513f7c0be5d512efd4ed9aea667527f485b6fd9f6c302a197eae4b1b1d95d45f34b8eadbff1fec3fed3689b0a963b3ed3752e3b5fe57757574e3fab6f4a55469d4daf467a5fac2b99b4eb65b0fcb33a33fb6a9f0895bb8d2c86a21b05738b3feeb3fc1e293b7c9553eeaa2eb52f68d86d9f7af)
(br 173
(br 133
(pk 6 23 0x87d28f611a89de86ebde2fead4dee49ec38d2dcf8e464f9729749bdcf85f8ef71ecdcce63c947b4b8a6d2a51b)
(br 163
(pk 9 25 0xd49f22ef4b44e5df28cd1a34f177c9693edd7127b3a8d48906edd4d45d772d1fbd2d53961e386393273e6c1be262a56498d84de75435faee2d3b4289d94b562e12f1fcde915c96de2f07fd4c3364f653c77ee1e9d6b8bb0cc3024a5106cb2c9733ea61b9378a97a9c4d8c85e6ffe86cf4eb5ceec745d7ef773ea5cb02de377a66e3d1767eab96d90bc438b89cc3a2315129bf23dd513a2ea04aa79cf8efa40df0c2f5da8f1037e056d56b34489b5fe359989252c2a04abb8ecd8d9e7dbc883f366890cc5344da8d228b969bd0abb89ade7606edf5630cb7a557c4a5d28d1b968a78b0b294f734baa354d28d5a106cd545c38da7aee3bf71bf1c6fa5e4a1ed2296c94d2d1d8dce43b435375da15d2c1b1dfd0ec5ea5d1ade088df646fbb9ee868b8dd2189b5d53145dfd295dce6fe25)
(pk 8 26 0xb26b38d1ef40b2681e8f2247d0f7a9b8f5bcceb48f5656d6d6dd15d0a591fbfa17b6b1398cde35a7c8f0bcbec221998667a2727ca8a213f1159aa46e9922455843e326ae4eb2c3bfda7dfec7478aed939a5bb4432a4fd9beec4e555dc97943f29c1876536a51fe8764ffba2e08a6f8cd96730a930c5e29b55ddee96ca860cdcad09f1b8c8d4ae7baec862704e370494914cfaef7e292efc68bbfc9ed9794f22f866b8be5943dfe32feb6b0f82dcaefc4c31ef8696868dd5769d0be3089daee1d8e35ab1c4c3e0b2908b78a819daa444cb72957a472f18edb206e44b49fa2bb94f2954df371be973653169971469544c2f6b9e81e62aba5)))
(pk 9 28 0x8a5a2e0b68a32a90227316d69a03e25cef42275cb3608bd63045e829574a3d0b04cda6aee1bbb4789d17317bdb8c3b745f1c238f4bd91ec696ee945cb57b03d5e55521505addc8aa3d6c932ca34dd05b1d4a722f3644ea20b31c8de949cda8f47add27d45b28d78c03de90245eea5738cd6ec7ea2908c89f6290d4ca7d17a718fc1623ef089b3d0bb6ca71988cbbd6c4c546fc60dce79f0d9cfb88c4672dd9b88f375ca9e3eca21782e9c60547a2e375e33bc76e1ba8cf56cfb0c9ebb1b57f48f4fede3fb4e85db2277ca255dc6f3745e53d4597ba51705eb77e374fce9b71ec6d2e65311ba4c6f36bb1c9be3c37ee3f950ed8b8fb8925e382fa2635b91e16a51ba3f4fae51ac731a3c55856ef46fefbd91e262aa5ca41144bde8bfd94db06b75ec372d8e4616d7adc9f639186bd51a516be50c9331fdcccaf117237bc6f545692d36551ac5b6d5817b4cef709a30983c237746ba92c6d49450f72225ebe57b19ada4607bea9417aed8f22eca8f0b1ce3b745a276109fb6d763479ba2a7236f745cafb526e6e912bd49f9dd3))))))
(br 212
(br 118
(pk 8 27 0xb2ac4caa892cbfdd7bc0b523a44d5e8613f095775afb977566bbe98353c33d39ee96ab0b09da709abbfcb33426c43817cdf2c702796a4b2ef69d05168b85e554605ef95a597fdb04efd85e9f5aa2ebb990f7d7431e31cce9887892dfbaf89fa22d9684aabda2d4dcc6d7ef143309221ce37ca02ef09b9ff92d486e89188c1c862f35c8985deb6ff6226961ab16992be62ef511b8f1c79a02ea52f99a7ed3584642f59a52da4db6bb2be232c6b0bcf9a57512f5ebc5f2126ac9ae964c96dfc7233e8c8fdcb710f6bb45d76c79af565b19ab5e3b69fae16dd)
(br 183
(pk 9 32 0x11e0f7b60ec607b9baa35c5691be4f4bb96c39231a59330d5c07535bad7377a5abc7d367b122712cc3327bb9d792eec4b89e2409233d6104d17dd6e61cb7323138127b929f310c76e2ea245f7d5ad71913ba45b2d160e132ec3f116c13122eda89180b5e5d9777ea36a19059a796a3fb20b78e4897676067d2d13d43e8587c5f671abc8c4ea28b0713e625bdabf7ba1cde2207bd87d1672595792d19ebbdcc1f0b4fa1112bdadb1cb246841d166753452585ada2f02cc40b4f9ce998d048c322f7f18c17db4fd338be7d2c8f7fdb5a8b5d766b858c31927d5f137b4ce6e5832e568f57f0455717f1c83c7bce3d4239ea537babb592b49fadac07858baf69ff165931912b4ebf7bb8c12abadb3a99c23be723e2db7bfdc57e978e0d6651836f55edf45c3e8ae255135b48d168de607717aec96fbdd192a81ebd91a16b494df5ccbb90fa9ce288beb9acd71af4ed81e1f73b694c161f7ee597e3605917563b99eb89fa359f7fc2d5587e2eb556d5daf916d7cad6ff02c3e8a96ff5b55f8087b7131977325dfa8031edd)
(br 209
(br 166
(pk 7 18 0xf48505f79a5d6275f98dc47b4a5fef8894a2f85fc95b6d8b6c60b3153736b89ebc57bea951ae23222a443538bf586e5a8a0ff306f1a0ff507dafb25e5e69cdd5fba222ddb99afc5343e8d752180222fd62068c04e70422af16f53b2da512fd29b21f4d1965ea2dedd)
(pk 9 23 0x53fb5dcc2bb8c8a49f0490f78676374fc3fa28b89f2713fbe189fa7d0598fab0a2e32b5b9714feb0c91945ca5ad9aec627cfc88a335ce22c2b63246a55ac6afdc4393b638bc3d1feb9fd8ee67fdb1fd16e6c61f9f7aca531db4eb3185816a6ec1f87313743e7f02f9aace44d7e31f3b1cc95a5162f83db37c1dce68e55e43afed0e4895a5baf52c4d7b6dee5220634638b3a948cd5f3d45cfd1398c39cce501458394a7c630fd289fb506eb94327cea1ca44e8b41bf1c79ef86ef5397489ca4668b469fdbc720e64726c8dc38dd282b5715f838bc896b8e43a996e598c8c51b2179cfb756ab6968c7c45fb6264f96d13074673b73381d083e3766993fe3cba914b175cff6b9883edd1935edc84a5b216aa26db29754d7b8757d044ee7264306b5b42f4a5724d8d5fb1c31bd7f190963f76c2274d3f1f76a757346b78c75ea261911ce32faff0cb1b0831bef30efa889ff5ee77a7fb1d4ca5342c0e0742267f969f05))
(br 53
(br 235
(pk 9 29 0x2737294272b5bdba4de0b52f7fabc0765ea26f36b4ba40f73e74d79484d18a5cb3884424e2c9f3bce4b60b3696af27f7d4c7314afeb07eac0db1906ed6a551db09194a96dd5e6fe6071d8dafd885bcdd48dfe52ab39579cc98c9772c21ea768d2ec5e36eb4527d0c460587f9a948465048b2caf7594dbcd93713fd62f7f61aac768b77a99c96af2eeb13a7ca44d2c0b4b0e02a9e27f0ba4eb17177af74df96d359ce280e4ddea585ebba2f6e72a2eb36b64dcc9560bb53f1bfccb7634557c7e3b3f87e9f4f9c3b77ecc4c6af9ca2d3ba2a09b16e1737228bc29b76f187cf652cb77a10a6fc4e46fb74ef6c627cadc2f5a8693702f9a2a7c99f26d3938c5c7dab2913fd61c2b8ef06f97ecf4ceeb3789b55f5dd45b28b96e0ba6bc360be6f7e0838357391d9fbeb4fa8b65170bf4e3a569be343d3b1864f82870edbc0ee7773916db03a96cb8a8a951741eb3475cb20a97fa2ebb19d19d77edf457315f761657b9a99cbd3ac9b5f6c435f97f17a461f30fa6edac2f29e7f29394d528ca5918ce6f882f8d05aa676f4a485b2a2435b1f705c517eadd)
(br 248
(pk 8 26 0x1ba8a61aec66ea8be1f453b37c5e7f4dc6cb6377ac105e8ceb6e754b3f0ba1abb976aeafb786dd486c4231b6eb7df2afadcaed3f5817efb0c9cea75966ea3d6e621fa52ec6e9ff30f547ac6986e60a47efa145e2c42a5f255e645edc1f314dd6e9af5de33558c9d274c51162edd4eee4e77b3f8d8e6fc2f39c14b17bbb57d186eb973eaa3c4636a3d2319411e8dd7ba935cbbc86398a6babda765ebda2a6ba919ca911abdde73d602f5c7b4a5245b8b7c1734536eef23e69f)
(br 261
(pk 9 23 0x52b3ad3db757bac361b671782fe92dd489f7f47937e28d19efc553d825d93ed746a94c56eaf5f85e8c3daf239623648cea56ee75fa696e6c863fbd88d6ee9219c92c16433d4eebd9b42210d9bd5ecec197fd22fa20dc4c512a59648d7b29ef03b7acfd4e94dc52de96a58a71529173514aa38a9569b45ce96e917eb3bd3e45dfc67eaaf109f95e6777a2e8f455dbaa913e7ade2ddeda96e5213e7da1ad38ff5e6abc84dd37a1e07b642c6d7172927d0f6bb0a32de3799374d2690a9e8ac189fd39be7da29e94f32dd897e09b182a28ec2fe9097871a4e3136b06d385e8ba281e55432deac5fdd95518f515f243723882f58f91da6eeb4fd7a347d90d86bdbda42e2bb816e4975645d4f25c52ed87f262e7d44f89f3d055d8bb4fd584fcbc2362daf8b6eed910db7271df7605bf26affa4d78b914844e632c8bc8bc69f9d4b5ccc5565510e2d287)
(br 114
(pk 8 25 0x31b74c5d6261f4d57dc48aa4cd29632191da309788d4b06af93d977d6af29e1c336e45bf1bdcfbc237ae5f64af5b59ba2603bd6313a2bfd4ae2e775b7c929fa6352592b4a2cce2fb8b0f30fedceab94114bd5ef39b787ea40e8c4672e732aa26bd290fc3bbdcf8cdbe3d727ea58ca89bc29eb375a9954e5cf5e0773a5039de81513f876f54d05cefb05136dd370eebc3f4d02d48def4dd52f31e94c502c64dddf1c695c9cd5e862f6ce9ba94e4aac1872be89b)
(pk 9 28 0x7d87d7a26e7291990c3a79a1a6e6fb753231bc86af96b4e9bf168a42f3646a54516f4abc17dd9bd5cbb52a9c7934658905fc57ba45e9b87caa8f2fe0b7444b37a209cfde1b1a9a3ce4a5b27f1fabc5b763b5137828d7432bc33ad0f6eaa8bd5bb6525293b20c5d764661a68dd8bad247dda094bc9976c45f30f0f31f66ea6d285ad95daddf23f44a929d91ada11ae52abc32298d56e7764d8b81fe9dc0dda2e31c573264ba506b33621fa87caba1aa547a2aec17c1296e8f435a3f19efd373748faf5102ef84ebf3ed5e0545cdec351af82f08e6ecbdbae6055b9546eddf58ce12d69f80a4098a774250e7d0fe0943da1ad918eefabaaaf88744eb4a37518c85e1db7886fe82eb8d3aa05553e9cb1b5caaaeaff494afdd514e71710dbaab312d98dda591746453337cc8554de6abe86afd175d873abfa8937754ef04bb20e1fc944b7760ef9eb1c8bc374b799be231a2ea27f0bd5e5bb1b5)))))
(br 40
(br 235
(br 134
(pk 6 11 0x13e8d5bbe88ba94fb7ce3e60eeaaf4688e18ea86092fc45afa718686947f6f839ccf416ff43e9)
(pk 9 31 0xbf21524c9d73f86df205713a876b7dc82feeb9630c2c0a2dc2c858d5c32b7778dadafdf20757cb69ee3024c33fa902e35bc51a32b711412be6eec61ed6a5204d287bebe18b6e27fc3671b2f74abd0950d5a8b74e1a476d975b36b1a9e20958ca7cee9eeb738955cc766f39fea7d3d57bad0d6caed8c456a3e214b232957bac7622f75fd7cc9c2076483f2c1d0b25d607e2ea0fb955b1c8c65cefa1f50c592c1f422fb24656943d176049638c42aa0581687992e99cfc52582de8e593fe454bc2318630b45a9799cfc54b237f109fce46d16557352191b4b7104a7c3ff52ddb5abe07bf6e2bf3a41d7ee3ee32ab39e9c2f232925bfad614305e3d2585ada87bbd3eb632d38aec6e93f0c32d7ac746b8bbd6db204b1919485f443db3edac2f17cc3b71eac89f0bc845f03d855f5fd78f43d7d2cb0bdd227bdad773ec90d2dadd63f633fa2d5f760be1e3dff15ec6c310e17785e5a2f81ef6b5d0f5b74e0fa31cc50fa2f323fb89869f3256d29cc07fbdf43a91ee43d6877596f7eef4137baabcf47b6bd146d6e7e52c723649fe593))
(br 248
(pk 8 22 0x18f8a1eef7ca59c609fd5e464da70f55f2fa9a7bf57c42715bc31b6fa34dec4bf3f18abdd68945a9bdc7e17911d2c63c2185a3e2e45da8c68977ada3317d7b532943d6c3e0ba2638cbacc4fe8a22778ca9a3155c82c22b77a5b835e1c505a1a46ef5af318ca78453d9f94ae60925842f70ad5ed2585aac8c66bc6bbd759aac4dc47b7e4744ef5a56d43c16e65293529f)
(pk 9 26 0x4dc396ebfea2d72221352073929d710ebc0e7c85b13ae38aa4949a315e37ae32c28f03e4919c8e51e7aaf2bb9d0f0b0c7863e31e387782d9b51f6ec610d6a2d06ed6aaf2937f32be5a318b23f991ea6947543579c4d94bbee745cc3d7378d963bf22f16218bc320ea56bafc971c54ac7cc9a130d1aea179e9165badfc0e9636bbbac768b732952d5f395ff1411947919d6dc17ce3b4543cb21f60c0f7786d872c0b8f17cb7a502e2e8b2318cc97f5e3fac3195dd8f8ad03da9178d11f72bdcdd6dacb53717c0f6cb88cca48c3e3d17d1177d56a47a5ad19113f2dc6d63e1d562f9fa3255d29f2c4059b55c5b1c0e8c0f8463260752c5294e28798fa13a55fb5c1687a902c6726f427fe1b30c059b7d426f751129579e98bad8e8aff963d02e28c8aa8ca48b2dfc737d73b095666523277930f6be58fadf45735a5b8ed4f3f0ebaf7a1f18c0a1ec2fc329e3329a29f)))
(br 126
(pk 7 19 0x9609198a7aeb0bc8bad53dbb1112d3f5e259dad16c6876228c9babefc3b827efa82f28a7dbec32d2bb9baa0b78fd6ca69d3c444a6232ca6b4dfbf157ad15fe8ba1e9df9aec765abf0bcdeaf17cb2a6a44341117129b638a7cc9b)
(br 114
(pk 9 31 0x9c0ee876fa9e2b8bc45d58e7221a5192315d8436fbee29e763fa9ec776a4d7a29ee6eb13ddab79d4e5fc7cf38a03ad15f08240b5ba5ba9183af2e8696bdc456abbc63f90d2277ed5625d154b7630a9ea4d101f0583a97aa3b18def32971d844c2f2dc86c1c128c60bbb02d884d376f2cbbaf83e9bfb1eb7aadd4e60fbd457f39d3111e8c9fdc9be7d03c5f6b94a33c56a9d6595fdc1105a3864357653051ec515d76a379739d256aeb29b4ec0f1f4ca589d84fc611879aed758fc7d9c2f111dbdd739777b17d8e726f015ae4c3f8a45bf22e1e52564abff1b587af884c81d182d4cea3f1103a396a5eed703d107044ee0419f2cbfd252aa89b5a31f95d6aaf88e9ad27b7acbb13755a5d6861d9160c89671ef94d49c9d69a43ef0fceb3b534b5d91afc38526b85aef06822fa9f325b1af)
(pk 9 34 0x1d55b884c27f43ca7ef2eed1a2d3f1efd51ac7973f5d5a72ba096681717028c87c9a0aff5305a5a2aef0cdeb498a2d4da5d80fcd17865bb16c9d498692ef9a4de84dadee6c5b5e7f399f96e3b315dcde831aaf8b6fc2db757d14397218c7a8ec4e2e579963759765dc0f45c43bb193eb0db89abc5a0a3f0fef83e05223f976c6d431f0f7c5df4cb754175a2d4c6be1be4f43eb6b24a79f5879842efc30525c5186f5fcbb1b52461d5e7356d2b5b6b5255f2bbfd5636f9314ee91db19e206bc30df77f39a35a5aed145affc4437eaf115aeb8fc640a4e6188d6318f8cd2da222e9a8a1a4eb775fe8d4eea1ad76ca9adaee9684aeb058cb1abe6f268d911d4174e5ddffec2636eb08af763e2a6af82aed456e318c786b4e2b746cb04eec9c72445a9a8d1162711b757f2581d149aacfe9a73df192337989fe4e36026dda7808c546d6945b36265545a2a252f6a58e1b7f392698c645f459cdb964c3410b1beaf7b46b427f454326f59d74c5a1c26ae5f9f9b344456a6fa6ebb41e220cb462f))))))))
(br 202
(br 126
(br 166
(pk 7 28 0x75b9f734b7d771ac89c955054c92ad1aba81e417f889150d5f2283cff53eb3fcaf628bbf6d8e41ef3af329a91697c07d28cdab4de7e88a15ae643985e8bcd41bbe26f9bf76bb8bea5197335f88ecdec70d45fb225f8d4a3e3896d346a2ebd99c2f17d76a296d8e88b7bee63b42bac3e2fb5c85327e1d82f118b2196b9a3)
(pk 9 33 0x7f85732e25a536f3e8b7fdbee70f8af097ef9bfc64d208995fd37b5ce5b2c5dd7d2e379325e53c7de6cdf35c89a8228adafc66f3a65b9d1a5abb6257aa95f5626f4c6a7e2bdc5bea5d94aaef1a9b5d9694a18f190cff9b8d4b225eaf2ffacd76f05e7663362e95e6f520af4fc7148bbb0f9cf9fb92bd2c9a763f5373b7cb21f673bca44694af397f75033d6133b8b5d866332cceef460bd7ea24f8666e671daed12b281e556cb8a2a95358375c10d745d0f414ee4fa2549d3978abe7ebc644ac977a59a6263362f87ca5df378d5b2ea8d2d531f91f306cde3f414b5f9923c711bc6969a556f8734ccbbede2fca62faf8255a18ff1ab7aee468d7137e2a95691be6f313e525921a2ee2bf5a4e2652f1ce64fa973f06b171bd3e8d1145937bf1bebe46f1b65c58986af8daf8cd2bc5e7fad2fcd417b7a34fda1af93ed832343d929a43714f9ee9ced2c67591399fdd9e33dcc517711aef969e31ba28494dea69a77caa5978f9f3ae6e75d2e4f84bc116bc60c9f16865fbfc822f1129af0b3318975dd171fa1a592d7fa97983da15b593e8a43e586bcd4b94ddb))
(br 114
(br 135
(pk 7 26 0xf9db0cae65352bf76ed66a21dd36a09bc826cffaee6935e9883ae365aab42aec6b71956f74142f5817eb97c7efdd7e4342a09fd4d48664c36a654ca57132debbbc7e630784c353352f1f9ff08d719a1584d44dfe1f413fa337c4cf73b2fccca4fe138515519fd3f49a4d45b82de7fbbc14c8328daeff21afc6d88c3e60286e41bb6fdfcd)
(br 63
(pk 8 26 0x9b9e3156521fecca9a4377e7f60badef17457eb6893e8889a70cdbfc860053742955d75f134d2e3de9bad3465d66a5c662af5529aea4fa9b9d8ca850e8a2abf22edb0c643e7d314dcd45311529b1363babbd34e4fee0dbcdac644525339bd4b8de776a15c43868baceeb269411d98ad8d43b41eae61b727bac6b3fd9fdb51931dbedc9dc330cffa64a6deef151f74432fe7be188a31b5ab90b71a946a43571950f8fa4c84ba72dd4983ca37d5face75bb12d97d3b94a0e8c85bfea81c7b4cafc982dce521f3fa0b1cca1f87e67bd296e290f3414c352b1dd4e45f0c7ee64336cb7d53f70d0dbf81744529ba48c7848c3e5f4d8ca9309303a94658f1)
(br 45
(pk 7 19 0x132dfaabda98fb16528cce33828de6cccc75bff29c486f36c7395ba2528de65fc75b7cd089f9ae8660e281f7c2ad76fbea29c5fc2ce3de26c2727971eb8af84fd31b2cd2be6a297137d1225874c350da931d281d18feef8d46ca6d8165bc31f6971a9f98f3)
(br 36
(pk 8 21 0xae7d892a19a569d4c2ac63fd8ed9861f52f79868c85710b2241d6c93d4920be91dda61a25d437430a914892aef0f9ab8d135d56057ccd16dfe3542a94570d4bf080f4498863b415c6df33bc6c43785a9465fc0595016d777f30f6725bdb077555b1bac6549135fb09f816325bdb3fba8768d4a2ab9f05b8817aed3d163267028774a19461d8e0f866dc131c7e37de0ce4e6e23be5f96cba7f638dad516df413799c8714cc15362372b7228db78e5c9e46fa1bcdcee7be9c8aca7ecec8d97887d67244466417c389f50ab090dd52be19497c8fa9)
(pk 8 25 0x1c454fe46b65952b5c65a70f8160e19bf5cc2a070bc92918fbc196324f17dde2b4a19a329bded8599db1fe98be7b950f6ab6b92791948d23e9fe927315c2715dff94a7fa93ae1795983aac05f182c566e183b6bcd19529301e681f0d054a32c7230551ba9cbf87c73feb6077e98725beeb850c8446c25e0572526f5bbfd4c0be663b7ccea4adca5cc693ffc63e98ce41d4a432b86bf13890a8570cd44595c6ccdce9dd85ed6baadfe4302d76c2ab1abfa943db103889bdcc7642e0caea647944590ca9fa8782c3e52b18c7c5aebf30b8cd328a864f648ccfeff24f0f9fa6a1b86d107c654ed42a3fa0f15750dd356eab63193f)))))
(br 120
(pk 8 22 0x144d8df8cdd4a8f174a66a1438c7e2bd7b4ec75f95e57ba46a84a1c8a33375bbe5e32609d7c10cd1e8c0e9654fe4dc768575a175dd831ca058e1bbaa7d5b852f0a3dbe65936ed0d6f5a8a23f0e1b8d55e1fabe595f1e18e67f2de51462a1b57bf89616e7133f5c54a325246635b47f49d21ba18c672262a0bb778d68d3ad4af5e0d4cd1fae2936a515c8c8a3517412bc8dbcbb0664c455e99681c6e8944df85b62d45d6a4d85531da09bdf47df916fa4de1dd7e0cc191e3e5)
(br 156
(pk 7 18 0x74aefc70d6e6f9a753acdbb150f866ab1b961b8f57cfe4b23f9aadd5aedac0eb636ab0dc2bcc07f5630ad2e75627f30e3568e9d39a75a4c7ef8a3c8c55a7a25d98b656e328d57dd653d37412326d185144a96e32b6d4afad50a19b7ba80f6cde372c442bf3615b29e80f104f246d495f751119ccf4e2d117cb251e5)
(br 96
(br 198
(pk 8 29 0x36bf2b13ee5f8297e3e15a6f932e0c45d6a5d1ab70e15e6d97102d93fe77add8c52ae21e196ec4755bbc6a712d946bac76f757d6a2272830a399cad8f37f1c19c7b8a35fe228c36fe0ac6b7dd6d95b8898cae7e09977890ef196bdec73c76e6f2342abe13577ca7709e488d8bac33e28d3f97e267e579196711f9640b4dd5e218cd6fd5979c6f61ce2eb2ca5fbde3319ce3c26e92a74f595efe658204f8c5d377b9c95d84c63f4b69c556ec302889b20b79d40e6c9ecc6f1bbd1e657ba1a054dca81ebd5f1e30f161b223f3f9cdfcd)
(pk 9 26 0x3dc03fdc3e48b2f7b6ef0e90f9624635f09ab81605adda9aa2e8f77ae35b95f2ce4b737eec29dd2fcb589ee3e315732c2852a6eb3173413791c3cfd7125f793088d871adc4c5d2969d5e8b469d27657ae329711dadfa9d3d621baf33be09bce945abdde5783d4da6f3a7ac3efa7995e448b9d86e0e59a02fdc4dc6bfae5b149b5b0b62ab396102ebc8b26527be69498791ad419abc6f282d56d92695c65dd5e59944cd4351f087c6be05a5add709fc8aaeddac715b5b8ba71f746918cce5cc975645d89eeaf114d23ffdd68d75c43fdc7cde2a2df902e19351afe7561bbc9a4b2ff0fbe55f5a8ea1d689b095ad6d92eb153f03837e92acaae77fb0a2de3151b37815be8386b50dadd687fde1683db47b907f6c441eeb23f88b45bd71cfe3bd6c1fabad055f5ab8f30d83b163))
(pk 9 29 0x751b2a994886e8d1d796acf1b96c8c8e49a8b934aacdf1410cd3596d878e6c5ca78c87c4dd4ec2640b78cb363c479114994ce687cca4d8661e344cb1f0a5272a5d0d46ba86c338fab1c9d987be6f934b0dd056e33a732a306f2e386405999b7b4deb4c3cc9b5e65b515cb75a2a6d69b858b7a864dbade62df96c87b910b4d15f6d8fd5cdb3445a231a2d910040b6182987de0cc2ca65438df1dfb86e8d57993793b817155622c28b195163f10cdd5be6f074357ed9711164a6cb28dab1847c699ca790c3713754123cd9187cbbcb3e8eb942d7e2dcd5bbc7c483de65df11ad30b186f9ebbe45adf65af620df115231975a3d6a0525e9d7efe098ab0e8b8a9cb1c3f7e60d884c6662e9754ae8c0fde5fbeb7d6e130508b7b64ca522b6a822311ba8aaf6671ec38511ad2bc45124d22ea286e9b815cdd56ed90fa896fb98664fe6a75478149a454c6b6325a3ae1cb3f))))))
(br 126
(br 143
(pk 8 25 0xf89fff1876d4abbf1389345cb7b257d68d615c2d4a8b631f95fd45f24a9fd733bc6e7174d70b5ec6cad6b481f4f8d89fb6c62f95fb9722e02718b9c694d764e57a27d7713e16ea636ca2ea5625da31b312bfc43eaaf1fc79fe8f717bbda556d6521f7d0f1f7b5cda1eff10a24fa8799fa4f1b28ba879549ff755f75b2436ff523a54da4c6b620452d7bb6c87cc699f8b13f5e6f059e35a3b324fb1e6bf59a8d)
(pk 9 29 0x57bacff07b6b2914b925e3a35d48c9f72b643652abdc64fe4b36bb997a4b7451715568771a14cb45c5e3d37ec93bb293e4c8ba67efcbf4b2a82cfe1baf9b86f89084d56cab613325547160ede968766d7ee2eaef5b625b09bdf96c593ee4fc5e5c9a52d4a7a9292f2ffdc9cbad57b5d45d137369a8fb674bab2f42a6ef90e32aa2e75648bb6cb53ba0421b92bb0df262ab1f87d172dbb23d6df25a1c6f709a55cdaac7f33e16f5bb986de289b5da2e3d5aea760248d3ba5c0dd4932da6e3b33bc7947afe390bc769643c78a7f8aed969d45f2c35dd172fd698c2fb6eb2ab062bedbd1e858ffd4eb14b7de5b4b3e53ef1bfd578e5b8d1af7795c6087e8f5a4667d779165f0bfed5ecaa0b1ad56653b23c8866e7cfabd8bea29a1f5a4aaf68fcd8b5895e57db4f96f89d24962499d2f721711adb58be1f529bc16ce193dd050abbdb8a4b9b9957d4466b481e56b5cb8bedac3f7fe298dde5a6d9e31f16652f347ee7cbfaf211d71ece7fbe86498b44dbcff4d4fa95c8e594ce9b9bc9fc7df))
(br 156
(br 171
(pk 5 11 0x2dca54bee7e68ae49976b3ff0cae96ab22b98395c4c7c2a2f04f4959)
(br 189
(pk 6 20 0x25eba3fdc64eab24bb55debda087c54ce25a7d944e621c2a0a6f7f9ee25e8c82230eaa237f388543b93ab286ca9fb6338ffb64ff623146315909e5d3)
(pk 9 25 0x4fb885e4e216272bdc0b0113e19c3e549ab753710bcc5640b015a83489ffc2b941affdee8caf6b49098e481efd0dad091add4c0903d6e032ca4bfc27da72a25c1f5703df2178c82a3ecb922ccc39613b18084930c5bc049c6d6ab13b985f015aa6d95aad22107bab188af454642f397f29c7b5c84ad725d128b1942570d2d9619ee3e53dc44c1f22cdcb3fbac2dc4424a1272be22a5d1ee30226fdc287f7dad871b7c4586c42cc3f9c622443011fdac597b501203bece31385e1b8a6be59bd24b4797c652a9ac90fb881e8f0bc5f6bd11fa27112b8421dcd4c7eabad8be05314f9b5fc8fdff0a8d6a6d773a2aadfeb632b40eef5b633abda6f3d739fd7b03c8c456dd6675345967127c4fa5875345469d3d46361f375a089f22206d4ffee73538f37d6c71df478af37537ede68d7e6b6ef2aa5a980fd3a3cb23242b163934d934890a0e092249c8d5617be728c6b6360eca271551b6ba26d645bda57890ce4989931e7bff92cbe35842994fc2536b6713ef7eb1ccdadcd07cca65640fed7567591b9b1cb2b6a6d619977c85146cdedae89148c85fc4f90509bd4bb2a6a281485a2457f2753f9f)))
(br 120
(pk 9 24 0x1b58ff2c4d67c6657bf4aa8f2abcbba4090d9fce4641d5e51b79225c27c4dfb0f09a54849b9232a685dadf22faf2ea24b26e225caf8643c2c32566b9712eb6a6b543c168a7f1fa895d6443e5a2c4c1d4c6b0cca964fd2cc73b1ca94d4bbc432c334625c23272592d0a991898fd68b43f275729e58f1e8cc7e966f9b6d6723952c777b385487a93da64ce25c380e4d65f4966fed76e6c1c57cb0866d099ad54b5865fa3f4992de84e156d490aa6637940e21970f169fa57652bcfd3942a1c78f629134c4b3363bc6727e8584cf4097ca8da4bdab68a1ce41605e9d1287677930eebc451a8252e75b96103de879c5e8e42c372be0a292edef914afb7161685a5c781cd7344d4788d9d7b78e028b11cdcf48f32e973964849ae45315fcd915f2af2e4309f132a35ab0e8eb896929644c26f4d8ba2a259b412a8d734649bde2d3347ad84e338a47d30ed7713b65175f95c9a6677b382d6aeb0e398d066168a8f10a9ad13c7177bf13b9d6a0b469f8e52d15fcd927d36888bc69163)
(br 114
(br 145
(pk 9 25 0xd732992b5857bdc4d7e6a67abb47e655797c7aa70f10afd73bdc847eef2c95d34997629197b8cd5e4d27a8bd77ec7c2ac45d9ad0f63b9cd71f11338bf2c85132085bf36bcd591f9cd05eb7d16a776211997c84ac40a93dd9fa9b2c96ef8787c45c3c5f532c8aa90fdc44ccbe8093ae25ed897ae5735cb32920952caed315a46b0b21e3d0fa0accd5fb2576baa1a54d6ab67386935a2cc311967fbb29e648aaed71fecfdd782ce4a35aac2c273f3f6337399631128150d29e10bd711fe1f32dc3fbe8b37cca09ce983f9c61af499a72a6a4663dca0fa6a973943ddea60ff131bc69b8caac390a9a21c30b35d876cb6e2320ec45bf11363b29bd06583edf2ac3910ab9c3e3de60b1392f06a60fd595fa20f814b44f7f5fb598378d371fa07c1f32fd087f4b833a75e1d9381dcdce87bc60b159a6507f565489094a43e59138d66d7381448745a998e65de26a9570fc542c536b6e36bd7b673627b81fc6a6026dc66075b9503ade9721fed0cedb2ad5cec7119630f9a5a99fd52320b5b31e301)
(br 124
(pk 7 21 0x159b29961a89764e5a53004aa6b4efd84f01712b84bbad01712913ae3650b58be32b2653545de2f9cc9d5e25c549a8b4f405ed1fa2c386964b8b4e5724fdace30f36b1512e7f96392bc38961d4c7e7f4119adcdeaf1acca17738f79987de9b67ce63fb60b09c3f6499ae37ed67b13d990a8c8af6e2753c32441ac9d370cc1afdfb9dc0f2c2cc25af63)
(br 187
(pk 7 22 0x2dddeff7bd2669fa5242ca6467a2705950f72ab9aea494a1eb65f194a9930652b73d19712626c054d6417ded276d63e0f9f908cf34aa1e32337b5eee70cfbd04fec75b855184f888d48b26b951fabd5fe644d37dd7155a9867e85d05cee6ff05bda05fb84dc3e76ea2078ab3fa6217f10e3956a76c3f213263a999b18af73892303a111bfadb1)
(pk 9 27 0x1e8f6682c665213422f95ea654af90a256a533b95ec464fdbe728a78ec82855a70c66af7d8333b2210ad8aaad8e079fd5f53c339bd6f8882943861c0e092308e510b1269cc4d4d049cbf2a6bffabe46f731af3fd4cc4ceec3f6f9921d6c3e21627f0d71fa489c4b977863f191503dfe63af0ed12e2a6eb3bf7d16b60781c770ffe8bf2c53dee5222290e0392f5bb76557c7b8e5b85934fc2a8c66a6233223964eec4ab9ab718eaf0d7ee261eba2422fd03b16508cb03a910a32afdcd7b6138fcc5641fe1997dffcab2772777b2b38c691d5f4fb84a0a92f7ecfd235b6fbfd2cc4fe09108fdbeeb07330aa59e81284aca7f2377d3bb076850a333f92c97b982c4eca739a7257d49cc66a2012ff447d6232263b9b1b7833bb4b29e85159b10598734e47f6a9acb6bb5a4138755e189776bf73d796c8a140eb6595231b9c2c5f12e6c10a57e22a65955b4f7bdde52bc7c097bb42b24393136bdbc5237e5a26231af6ef7273c73f80f6c4d3b5b965231859047cc757b780be7ce33c2ebf42317377ef94d160e8c37a2ed9ee1c534dc5be7f33ed))))
(br 174
(br 135
(pk 5 17 0x2973b5a3de6436cf503eab45aa8ee2e32eb3fb04960a8f002bf0177d6a27)
(pk 9 34 0xe95bea9b99c848bb0d5d16a6eb26c11df83e60eaf9a710ce777410d89ac937cf0c37ed49275412a621b65dc38cad59f1fdb89bd4ec3316ed6c460fa8b6dd5f318d2de1a195de3cab6d61f42546aef2c5e5d6829865bada6e1ba5a2c0b7f86e969dcb27ad7394dcd887a86628774cc7823d4d535be6151660a61ae37f071ce68f5fe356baff62694db772af0d68ec0a53c86f93f83b368b30fa3cc4012dc2787b2211b0dc65de8a2db68d53733fabed96f134b6ffc31ac6e2e428f4b220876e16225661a47f6a2d0161288d4374ebf77915ab99bc5bd3d2e5f930fb641e88431b5aff73b1c4df27f1fa7745412a09383de6b6ff430251a263f26c5bbd1e962d5ddb5bfb869dd16ff1fbdd1bcf93dbe4fa1c7543331370d5c928817513e7d21981d6b130c6e3d214b31024663483eddedf9a4b615e6f190adc1e2d1fd32debe259fb1c9ae4c485ee361f8726e71a2e761eddc97efbe29b6dd6c0e304ba4395f9b81fa9ee7f77d3d866571f81237bf26a58fcfeef04dff6ee61c9a0e0572391b8ed3ba2938fe33820af516a157dbc2107e5ad9e8127dad3fdabac0e6bb9269b3c71e61d35a84fd67542f76f91bb))
(br 186
(br 98
(pk 6 23 0x7ef2a34ae423345c5f4161c2844f2e2bed661ef8eb5e5ea879e31f329390a364c118f13b28d73455a0b995e147ef55249a74eaf2d71)
(br 96
(pk 8 25 0x46ea4b425755a7dae5393f43e8f7ed7745c6fdc21c7e9c2a475f20bdfbc31433f70cf41bcabf739c91bf652ef5b43d7187d1f0a19b2ab8231296e24e2fc557a54a43eaf61a9a0a1ee2ef234b26168723ed897404a4f48d055e3b37862ce7ef50aac81dc91e63cc964c5fcb7307717513f725b7e1e47c288a122c7314eaab3ecb2ff30e92ef7f444e44bbf61c3df190969b03a59889bfb7e6f18f596e09867ff7b24ce528b5ed157198704de8d757ed1fccea0e96ef7347af68b13baebc3ebd3bc394bdb298b9fb03bbc55674173bb89714c59018f166d834ffe59a314b4d47968dbad1ab57f)
(pk 9 34 0x5bdc8a36ef1ada731736f89d4b80089dd557d16af22ef8d6754f19bbcb8fcbabc8b67a452e1edc3ef4ff4ea278245e3668c5348a83e75ab2fd6e4cf75599499b1e8db108c4a1b133d5b6398ef91775c3232efcc8a37061455e561b4e23ea3226d9139d85b3ff1cae35bbd372ae361c286e82ea46238d5ba1ad96f1bd7e5de6c78fa96b227b4f3f59225e922cd9cb2f68be2926f18d68791a24f4540e447613bf5b1947b4e6f42058f4365377059bec4e33bbfcdafdaaf0d7d669348c80e84a84d217eeb4075ba09486359ee7e5f9cb8aad41269293aade26c746ad5231dabdb27b90fa8de46593ba5dd7e868b32fba255c6ff2b87c849a52c3631e5f50244de2e6aeb50d6c9941adfa36af17313ebff673154145c8cdef690abc6c644ebf47badfcb5462df39379e953ea3caf915b94bceeafcfe421f195c657b5)))
(pk 8 29 0x261759c1c6b13aeeeb37a081efca95e681d88b50fde1aecf9cc6b55badfa01f9af737881f650f2341e2c2a7e5fe504bcaaee80c786b0788f2a8c2aef29ff0fe98b4842b4ca5d4ab0eff71469fc235e46d385a55578623d69330d5c2ac4130f0f960ec45f0d5fe735d69dd1385489bce28394e6b5b23f5aa2d9b475b741e7cb752ff43c8d4d640531088fd548c8099c0e6b1b9a394d57b9c797b0783fc4269684670741532279b1ca6e7de31f74848d64efff30d4dfc1f4d87bd))))))))))
(br 202
(br 52
(br 126
(br 145
(pk 9 31 0x3884fa25fdbad97ba50d5dd7630a95ec8be92cb3ca58a82c90ff1e61d2215dc88988fdfeeb5dd9d37167c611e958cbb8f20c29cce68f73448faf0bc9a7fb943d2574abd7b416787cc6ef4dcc47ef1df8f1b1a25151ef91663f41962bbbc7eff7c98e99cd69cd2dbccae63745bc6879bdf292a9747bfd8e9dcfde9e9849446bf166e73bb9f637c28de4dc8f595f963aed5bb01bcdf2ad3ac96b45e3793e5b045a22864b45b0a94b2351f8fdefffa2440c515dd737734a089f0bcb55faf14e37faec6ea2a5c76a24a7bc6af21a3df8436ba9a7cf1d7d04de470bf0645735211e8a298aedf286a1ea485ebb9e32297c6d8a75f404448769871b9eebcf1ef90a7e099d3e8fcfb29cdd5ee4dfb63e60a6ede1d1b8371d4337d8a1a5fb9f8a21f14faee961799)
(pk 9 38 0x114aa1799c7d804347eb5ecd1eaca5711cafee8539f82420e4a535a2de906ee942d7dd68a7e85da729e8688f40950ae94cfa2557cae25c9edd66292df8e68e1c6eb3142a0b666e13fce2cdff1a04722fb675103ccce82a43f57c4545db47bc655290eb5c5b6dffda04b62f33b06d9227f1d68146751142bac864fabe4765116a6359ab3c66bf112d413915cfd0f31bfca5d61789a043f5e2048dd2538e14d0a8d19b4f5fb3dfe1f2d3e9aa944d047e17a07bc5127d1b29d0748165639194c7badb2bf112bcb1147688885e733648ebba5db1377b1c8c450261577cf11c4e77742afd2ca5d445deaf22b8ba88e540be668bf5769cc534bbad297ca9a6e538f3ed1a4d17917c421d7cb1362910f9196a95e8fd62698aad129f6c1b8db63bbe0dd94cb657e28a7e357b94b6389f8f75a0440a33645ebb99033ca17d7be49f412944a1b9448a2bbc57e8ef8af76458f9bf4a53453a37ebf2cef752657d694a7d837eacbd921f2d5a5cfbc65222ab7c85e26727f57af6c1bbdbebb1d471b2ae4ee86be50b9d593d2487dfe96df75996f))
(br 114
(br 135
(pk 9 31 0x393c666dde517db9dee7f0ca19d57c3e5665944bfac187b133eb0ad595760594952a28b1a8998d855cc75c7ec3257a66c8182730a55f5c5466a283344d09a9ab8670aac3e63362be786f28d4372d5d98df8c6734d8f6789afc2f5361291a988ca2f6405f35319df0aa9a1e8b6787c6acad735c673b1e632d55bf4a6441d36896b97c295f8d96a2ceb7dc82b1e2629a61f67aec76820f14844a43b16b509decce6687b5c3e2a15f72773de0d13ddfc8f3f9da4973dde8ca623bdc8617aecc653ae1aac869ffb19a276493d0abb3191edfc90bdf2a61621f2786a63b53991f4f3c644975d8859e7079f3049aa77e39a5166ad7175250dca5ee328ed9d4b56cfc473099a97a887c357e9fd622bdfaec3fef0d4d644e53356697e5dfb91950fd16435f9355cc61a778ff3c52199523ad36433523b0b10c46a2c6d9942aaaa2cf610faec3b55de30bf6eac1f053bc74b5448e2a17b187)
(br 63
(br 216
(pk 9 35 0x17b234599d14fe51725136b6220edf0d30a891da5aa86cf1f872e29b53ad36835262b05ad544a5e41c77549515ce9ab6220f7be7bde5cf772e71f7196f560f64363239f23714e15020dc8d4f64b714667ca2df149d8e4c9d1dbee28a04879e4735f641d8f1378dcd6e0e055b75acbf4323b8c43938d4b87643ab1ca3d6cce0b11ea0afb98571a04263ba334ea7ed4b44a52a1df91955b1876a95459e0e527f502f91115238da6e6c9d8dc2f68e3cfa634d559fdd5cc7637074e5a91c81ea9be3df4f456ad9754870d1de0b0e46b8dd55b55876d43763b9a0e5074e56c8d04cc3e63166cf0e5d4da9bb2f159fb9f6df3f8a575073af96bada38ce0e433fa6e86addaf2514da8d47eb8d6837f3c4225543bbd376fbc68f0e9122d5ba915c8771c1d368e755f40ea5e63eaed67b7d162f8ed7331af2ec3c42ab911732b38bf825f5cb8d76f13f6688fa5ebb584568943d4a357541cc6329b6c7ca9fecfc867ec9b84562f99b56a857554d162fb0899f88b7c6ab76e070ecfc4c85a5dcd4da43479af354a5b206dce61eee30ea9227886dff06103ee0e9a227f2386bd5d957)
(br 180
(pk 7 26 0x1de23261c5613a67f3e8b8c9c788c7457fd91cffce3d7b449fa1b9f45d2181a63e2d253fa92c75b3e43b7cb2659e3f30c53acc0faebf1fb3c5f15a951e3e45ea83af71123baa85d5f64b52963d9b58e1b5fb754fd215f486b724b0556bf2a08cccc88cab7dce07ef0cb7c37b6070de252503d145209b3f9fde6ea91d7ec47cfecf9b521ad)
(br 171
(pk 8 23 0x6d073a72eb5a975c6435b9bc2647d5568682b8e370615c48f0171f92ea1f425b2b6cb4426aa380fa76bad7543b6a4780b2caf2e26b6a4b29b17c8c9a1c8933ae451f7543bf2ae510eaac8ae75cb2ea91fcf67d15221526c78ccfe47713997c22f0f357195b44964f92b8f8ae2eb89339e5230709f7d281b1f5719611ae64e74b1e6b8f62b966fe9f30a0eabbf7128af941ec5fea8acca8af3ba16c364908a190b6ab5401)
(br 207
(pk 9 32 0x5707e4d167f15c750d9e466790e3c92fcacfaaff62dd1583431d47993ee5b82470a230ea1b9a086efa3ddd7f68e5c6570dc854331a521a9a43a574356e46a51fad6cc2989cb3d568f338a81e4a7f537309a384e2c40ef9fb138cacd048c3e9df70ead435947ef9fe8463af76fb3e16d4463adeea9f22dd8c748d9eaeeaa9524ad50041d2dc55c6825ba1b7c4dd599f10c15fd6cf1038e4571d370a1bb9c165a3f559fd045385c711f0b6cbf534735d881df4ef1886e6d6cfe9a09e4a04ae05d351b3e47bf6573ef339a3062aeb3d96a2adb3dfb15b3e86f12156a8bef919004621f1138efb9a6be584e31eb6ef152d678ae99fa2cb4a0cd282c32aeb52de78011fa1ec6d6b0d95c5f69e8978d842febbdcde2210ca8726b935d92642bbe64c133dfc3264c7c53bf1c0e8cb3e6bc7db02d1e322cd856a87a259e2a3f63228c43964559ecad3d2e6d)
(pk 8 22 0x6b85438ec16b7298ce16326dce82075baffa8aa0fde4483b0b2b651e408ecc43aaa828b4a396f22bf97b45c73aa0b7c1c3fa6536f3adb98e3666d8641c4caacf46ef26c72337902ab7f455ee8f3aa191e6f1b866f77399cc69a0b531b365023f639da1aea8741d1c2aa3821dda8afccb3eb5f46c99a95d54d6cc5e32951865efa6cc6054ee2aeaa2b65fd0e2ba9569879f1)))))
(br 171
(br 27
(pk 7 16 0x111da146c233b93bbe85e1d0be0abf44ae42f9437167d5aa1a1788dd614c1c1f71d6e31efcf674761ecb4b557c3da69ff99946e57ced755c7fa110bd0a57bb214573ae6b70e1a8c7febaa7534442f075dec8475291adc6f99bdc4472f)
(pk 9 33 0x6534867f65214aa14de0f856e467f4346694a53b4270f30c2512528bccafaea8fb6a01fbf2919fd8465d5355b3e42c652aaccb52b26865448d6a3527ae3aa77560bf894ac739779fc8d6d0f6b8fa2f05acd436ad01caa94f99a22eab5eec268bb2731f0ab2f37bbc16394d5d997950d85f322c776dce1b1cc5332d86e2910ed4a2f2dd59cd36088be6fe73bd901152657dcd95d5448e5591a65b350da299075bdcf1cca19933fb2f5b1173471e0d7fd87b755763b5c56a7d3628adfdc93d87e4f93f8d456aed9e64610c3e516f045e736f3ddc55f219fd3b322be85f9a38ae8517bf7460e23f310faa5bcd02ed4d3a295f64434ef45c4e8ae3a453d8542770b36d97d7543d845f1074e65de5742436b7117b8acd4fe05e3915c985de72e74a1d6f3286acafbae73077ca35b08e6c44567c858ab2a0cd32b2f1781cae3e0885a69c0d281e1f5b94a5f39be9ee226f4581eb53e96f4b979cef615351c9922d30df38768b5635cd8be45722a661926731b537f1ccee38758e8cd921be45f1f797))
(br 180
(pk 9 26 0x641bd2ab90dcef955a08ec448acbd56e396f494fec7730ca314a857ce50b59cadcab642b761562c4cfa31d8dd3738f149e645c790ed8af9d1115cd8ccb4810f685c37224aec2b174aab7f9239f4a283cc867f621ef4db2af95c83168c267545568a7f238fc446c1f9d0e72df1fdcaea95d762becf32951eb6869ecef19b51dd4399b7e4f93682e714cca3638acca71457dc2a5623391ad2523a2d925573aac5d1f4dc791ec2bb5af33bce74a46f747e507cf72a3f63d4e8a88b3627d31db4f7ec2f7542fc581ed8d24dfca31c231591923d1c33cf3ac28d6b8a6525c8bd9b629838c6dd1778cbfabb65e750ac15596cec409b85214f9eaa3cf6197d20ad8efdcea8e73fbe512dda91aef998e2673a58b33e1928871137b99de8ce792c2538f30a3cc46d956e6692deca68aeaa22a45a56cbf8ff19f)
(pk 8 23 0x14cdb8f30a9d0bcf74702cfce60b7f39e39ef9436c4de37910563c568c074664a5e1d8276e0acf2a859ea3b07b2f3bc6e1c1162df458fce6d877aa0b5c8fcaae28274c7fa55b796c671c322633877131111b453b6df131c958f3f823e6f7972181c6fcf8edcd210379725e10cea387788453772786d12e7d52989c8eb39797b61d6f36f78f3e86ed75b2a83b8867e4634abb01e94620bc9c7a7b1da52e7a1e458f83b1f448f7f338dfde8ccc0e73eb756261796cfc6dbe31a3c7e7436de4f62da3ef2e07bfae5048f673f9cfbae3c5)))))
(br 120
(pk 8 33 0x521d4107a3f24303dceea955de1fb3bc68f15133fb1c3372397d3781c4edc0bd3a09de1d873a5b1501fd28c4091d133d0f3187c8fbb15a1a1d7f23cfebc962ab6a507235787c4d4ad11a94811d224b234f1a7b234921b517e47d630cdf63a9dc86bfb5eeb4dd7972382d7d232c21eed41f49fc9a92c461412efd4bc69bbad6e8f1d7c9327b111db19f5e5d6dd283347ba9232d617c95ec68a8d47a95048ab54686e3b75505719685536ecaf36f952933786c751c5d9b227b96be535054ed9ee85c73f6af072951d101e15f2c2c747a94fd35217a7289dcc6bb5dcfbf2e9e233d76829badcaaa563a3c7673a7d9)
(br 96
(br 118
(pk 7 24 0x75b8dc6fa82a5736397e8c7db51fa6a69f5c3521ba5372afddf2e6af69c8d68b5cc14ae2ee7d2b0b3721a95d5151da0ad5ceeb2a89b87c1be485f77178dcd8e6f233fe5a3c981d8e279e7509d788a2d9ef1b9dfe1be2b8ce9e65abd62be0c9dfe4e74a3b5b03a032cf1b9b19c60cd)
(pk 9 31 0x531894dfd26a56c1611dc626c7ab3c9ec0a2bf48747876bb86e446babdd2b70e8b78d6c1bc78151c13149c8a6de688102a771db66bc1c69ec53d246f7327fc381c88af1efa7f8b34b313eb195ee9e62c8ec3905ada3f5c8c7554a44db1d5e7f731daae1de486d2daec76a8a503d2f4793351f7d609a59d66d7c115c4f7c354ddd6c7754e5cc8d8374a08acfe8f0598cbfa51f07189953ab789aae6f5aac95b67a28d5774161f0d5898c9ec55bff21131756c91a09bca5358d0aad55fda8623557ddca52c54bb82bf68f37edc8d373af365e7da1a26f6ff223c681c63eaf1ada95fb0aaf6ff67a2c0a62bb81eb71e1b9d659e30ddcdf297be753518d2d1e2ae714b71a754b47a351a1886fe7b9d50c6ac1a2c6dbe2a76b42927ea59fd8462fa079b81fabe4374a6322da4371623c6abcd59ed922a82df2b30f89f1))
(br 88
(pk 5 14 0x567458b2f74a0ba89a6afdd57f56e7d4b71)
(br 135
(pk 6 21 0xcfafd1632d0741058be31e486efc5afa2a9632524627a75aba89e57594b087cfaab57d71be4f755c8e2236828f193502d745bc960e25c7e2f87d92af8a82ca46a3282b505)
(br 156
(pk 8 26 0x39e9cfb1dad91be46c1dbe6f410a7948a4ec68a7bec6dbe57edc3eb5845bd40ac79d2237e3e491cf1ab70041dcdc6dfd23f106f0bbd493f436a490021f2ddc4463c1c655c53ceb856e7eb89316ed381e02a95a232c46bf23b105721bdcf729af8737ba93d9cf94f31458dfdf918eaff639efe39a751462d23f57282a8b4244dcd8728563cfecf4ee9a9947bb14746736cf0f8731390a7a9d837463c372cfec72fed9451994e56dbd6e1d8ab1dee227ea5b5cfeb769d34de720a33a88eef97f046614af95ffd87d852c5a63570b59a7052337a35d4446f94e9d56964b3777593c6f8c76e463b4b2971315a8d754570511b54df1b1d988fd95ebee7e614d7dbc57e2ea462391ca39e53161159a7fe9)
(pk 9 31 0x8f19bbc541c3303d1e53d694634bcb96c57a534a7e516be8df655a165de59be228d074d65779f52dd5bba28d9f4b3f91c54fac464fd8d7a21e3c89fe9a1e289aff87d182c3b9a2b9fa08c94d1c3a6c22868d5ee57afba463833adf8a91bf2960166d486de34b45ab46bdc43ea2044f246ba9899b8f34e76f9150ae6df22af1ba5efde11e74666a8d8f9418f533be4760994f7c873a6b911b63e541fe84c7f4d47476ea33ca8f194b4d7d2be26d3a8bc69a86be4aeef195b73b1d077c6be5510758a3193fb1df21f15134139753eb7c280b36555fadbbc7ec23b37be4a43e352311151bf0ac5d465352edc15f2046d8e3385d77cb9b3f288fc2c619ad16db9fb7ccb3f8fc634b2a18c2be86bd43e9aeb1900485393a95c16521d6e9632b50571))))))))
(br 32
(br 126
(br 136
(pk 6 21 0x6cc53198913ae9a0977951ae92395fdf20e4badb69c3e57d686c8db6576ccb2596a34d35cb5b317)
(br 178
(pk 5 13 0xbd992d47adafb548b46c7752941964f8454b14f9e62321bce88c62e3f)
(br 234
(pk 9 31 0xa4a7cd8ee247c2e53774a0baed88eaa7d8b62e3f42bc6ea2f8b4c9cd494a44e6c502393a13e4356db3f63721b6476bc1da7de2669c45eda088bac377565216bce6a438d02ef1d3e89cd23c5b5f2caf1d654608c5229927c8f4611627196c71f9d8caefaf1d74ac9e9dd65e9254ad9394d5ed8ee68a22ada7dde8f31470efa8ef72af22df23e594a4d1a57c76b5bc45e63f6de7bac63eebe856d6a569d7eeb03dc6d91d10ae476fabcdeca21ad16ae143d3e2bd3f9f6c57a48a4996e58e488bf2193e5b6dae267e733e89afca4df8e27d7e8eecff73eef0e31757d75321b1e6bb19890f312cbfe159eaf89f0ee5a51f994be27d694d6cfa3f1329d7bfdd2642beb5043da16d84e2e4353ecae2133177cd2dab9ff4b7e7118ed93e53bfa2191f87f4e59d606f6d4ded60d5f47ef9bcb6578a3b1d0eb9f527fd28bebd8fcd764b3d36592f4f22e6f321d90ebc89b)
(br 248
(pk 9 28 0xafd310cd876b1436daf645e3cef3a4d526f99f945f1d4131435a71b95f65110ed3663761b3b3fb1ca68c531dafd146d05a731bf69f0811b6ba7d5cc8bf06b0a6d3eca8d7567aec8c99be8d230edbd7eea572492f8ccb137656cde57f9ed7e26c5d77ae3b2ed19856fe6143689b9a1e9251ebf31b5dce5da70a6768dccafb5d37b669efc43ef2beef641d9967ad8dafdae2719f2627f731a8d91cfcb89820c138e77595353e4d964d4b1795f191da775a734f17730bcc68f4bfd8e6ea357fa99186e4fa048bbb2ed36be6cba99089d13e8f413398c6dcdfe766ccb0d8f61dcafddab774bb411d7590cae3b2ee9918f3d85e63cb2343427d1eacd769bbadcf64373fdb3f884fba91dc4ffb2798c5d0bd12a48ed316567b65bf6c29c177a923b7f6d917d175663a0f6766742e53d389f751bd1dc40836c8ea2ecbc9cb8eda7e62686d1)
(pk 8 24 0x1addefba9bca44fb0a5aba08c62e27f8985928577a5abc2bf136fdb2abf3436749672c71a98cec8c4f96c7f76968526c5e3c8d5fdb6bafb2baa2ee2bf69cae75d9379191f0a47a90ffbc761ee894c6a2b6bbe505be472c8fdfec28a8ba1e62365f1cfbc36a4986adac8562430e5d05a7478817141639bd24abe463d9c53489f3b0026ceba1a1b42c5cc85b4fc79f4647e8b8658be4d7962b2c89fdad68df22473791abe3b7508f643b379028910cdb1c35ff95f13521bdf323f31a29f3353e532be4329d92c85f6c272c2ccd6c93e1ad7d4a1ed33e3a3b4b1ac8ed52952c27a7ca1b02f1ecc63c4cb7141edbc742d63f45c6fd9a277877b3c48f2debb6b318e8c8c7f28b9bcc5688657f7df28207b89c47f2c7639c77784d1ddddd)))))
(br 114
(br 140
(pk 5 13 0x177767d072d42b0a12191f4d1317fe41fa235)
(br 135
(pk 9 31 0x26a2bd8a99a1ed75587dee67099f74bca6b2cf0ec58658b9c29789a31559c65d5dc7af6b02193543d9e670f966085d19ff0ec2c137c9b1db3dfb1f5fa2ebfdb2a2eb89066163a86231ae8c834486cf155594c2e3ce43e9ddfdbe0e31ff5f986cb40a8b0db5d4486c967a2e3dbe8e312242c0b3b940b73b9b1866bd825f1fbe637fb9f788e525fb0bc0f7278be7e8d50a822eafc40b5c174c8b9de3ccff92ca1e0d67b3fe7ee2405efa08baa62cd9ec66be1365cdbe5ac1b108fc90ddcf448f31174cd1863ff336c1af477ffa40a2c756aa5e44abb816509c2864f37cd4a5f9e669016f63df7c07cee761db12d9898fdd3ac64812d137d995137619218ed69e87977128b3e9650d6b87cb4766bb09ad9eab2fc2c19636c3b633394814cc852b9882d56f95169cc68696a387399cdd73544bbf657429cd3bebd964e716756c8734ecd5bf0bcd7bb0399986ac3a6c72e7cef25c98e71673675ecf971d83bfdf2a4555daf6527fc783c0e4042f429ee0a361b9d55aeca9ae5ed49fa0791f6e0cd)
(br 63
(br 189
(pk 8 27 0x26756e159b956161c44364bc40aa85475de3517c4fa9fa8ad9174aac21f3eac0814c635ad871d88990e89a2cb026dd62a1f5588afc4be94b63aeb1377954376eeb1e82e708a2c76b02e72aba6aaad6d496d6e118ae72abbd05bce27793478d61c6cad3dd62dcda91117d4a296f3186eacc5b2bf457573a9b38ce1952b78e3184d5654ae9a4d8a5229464db3d1709bea6577d15c4bcd4a557c156c45d28c9cfa2c9bab3e3cd9294ea6b7b933c6dfc45937556ac92ab6b0c4c9fd4556ea9018b350ceb9170f23c8b3c2edb291663b5948b67d284fbc551f33a3)
(br 171
(pk 8 26 0x6e44ded95baba286c996b8b8127b52e7d22b7afd7b73a0adce913d47b9686e6c618a2f8b32c9f554894d6cb242d7b778d4f75b2cbc3f30d86f4f560978462aff09f4b2cbd7b17c6a73a5ea6ef7252a36386ed9cc8536fe3dd1584e91ad889127f6f227a9915c7d0e3e26c041aa1a4fa4533b9d7e555edd42c3e239741b8a4473566bdb0ba5f0ea30ee38548e2f93324c8e66ce465fc2eaf66a11ef1fc8cfa3b3388a2d38f)
(br 216
(pk 8 27 0x1c6dbee21f318a89a94d3f08e81cca1e6f03f8d8e4678c8c6c756e7263192183c58359874591e1bdb399dba8e918cfb81d9e167d02c64ed296086d9c2faf692bc6caff3fe2b08c4d67d23d8cce07613ea156cd3d6ed7ffeb31da5ed141c546b4b58d40f0a648563859fe0f97cb72ac223ca5b627d7105f3115ce3c9a1e2d7cf5724b6ab132dd28ab88b762362a650f15cc75ce6623e6bb1c2c0b154cbe9560b459efa7baac6228e87537305b5ce6eb6cdee7478904c54da094b1416e63f72ad507b02f2ebaacb786afdc4ef52ec9bf6e6855341b90cc96a9b7f)
(pk 8 25 0x4e68e7858905aacefd71bed4d74700a74010cf15f867654ce78e1b7f065fd1852c7996da1f9247932dc49f47ffbec81eac3704a5e7def03da0d1626cf5294628fb6516f224155cead92ba191ed9ea8cbc3b7d0f3eb087dce8244f7b1c622b4a8f209b03ed70a5b8a7f1fcb7266fc48ec3e42b11b5b52e47326a7b800daa1ab407ef0586a554ae70ddb11e3cdf059d3ac29e36739c59bcdf82e46dcc5f4587ccee74155a881c2cf7a56518cb28b6cb6331e4354a45d95dd21babc7240b0dbbc399d05ce8552adb1324e71c3ae76e01c9bfce4c82d3b86df6c71ad161b44f655586efdce779de1dce94d7a22a88c514a63eadb8906b8f39ff839f3b5964c61b0b43d840f56b734327021d19348ca66dff9f))))
(br 171
(br 27
(pk 8 26 0x3617838c93247731b1d0b585f1b0e2333261989324aea5f4a0d20d2849aa4f15d4a4de6c7235dd1b4308742b1cb4e33b8c92e54571f576a2e7151b7ec9ab31c91d346d8e47deab15c850e3e070c9b63b9d7ea6597faadae1673b63735160b75a0a978164da522d59f311cba059103c0bb62f8d416b178aceace64c9aae52f3273c726f7915d43b6f2bad89af607bad058e6645a295cea66fe5bbad05cd44eaff4ca5e8b390abf9547f1c6e6b6228e3c237bcee4085e6f758ec9b765d99ba88aac9b6caf80245cbc6cef33aec2f37bdc6e1417e3e5)
(pk 9 29 0x3edf9387a682c471b51e68233998be0a9bc26f109c34a4d39a9ad2f7cbde61b7038bc53e6fe4d7cb96399519ced9b27d05990ae6c73348944d3a3d589a6d8eb66f1d93416a515e63233f55b9ae334c8c0b754fa05a3add4a7403cbe153385ad91899083ea671e1d3ea2aed0512593385438f89b1434837345fe639a2a1eb02333fa12321be1d3866acd121dca06e4dcd5dde6cd355994cbf99fb57190b1fce71c7f4605db228fd16cafd7617adc44d9a52024c67b02ab5ec2bf37f1746f65ed95bb5cfee4bdf78ff4c0f0f94bcbec726db230ea29906e281eb71da1067f415b75233322cd63c9a228ddd438dfd615ba974d261375157b81ff222297fbbcca3ae73bd9cc7c8c449b235b998aea5d6f5633e5e1ecf669c6c0e5bab934369b73f322b9228bca66a221f33b92e3a54674d155663ea247d9bde0ee16f11eac2bbeb4e16393219c70ccfebfa31efccb4815d9184fe4de82178cc6c4556c7ca39ab8f9ced9143afef31da087cc1bfa6db2bf03c5f35edd4c9bde0eb9179cf1c26a5330a9a8e4de36643644c71bb64587655cc76bbc451c7a7b))
(br 45
(pk 7 29 0x16b71d6bb08bbb8e6f326b785eab1121dc98a99de6a0ac7d29ee64c314f7b623d948e57e744f737875cc28e7ef8e1b0585e8a32fe37911fcc9178eb983adb2989695cfb1177a301dcf599dd5715db3d943ea51d91ee4f73a5efbd19dec6df102448f317ca1ae2c2ca543b35ce52e3846d9ee16ab08b628d8e72de0c9d4131078a1d4705efe339b33)
(pk 9 29 0x1af762a8be7c763a28cdc76e2448a9d2aa69b3dc81b7378faca2a1682e70ab3d4a82eb1ac4d4c74de2fb9d9c2ab6320537a0f53f8656f1c228c52e4332b6470f8e4aaacb6169a0509974fe1dc70eaa96ece4df7e3c07913c67cbc4bc812abac327bdd5b8be1dea52e3837b6466f41ef06e261dea2cd5b5cea5f0bd840bed92f4137b1cfe15195b7239678a312efa88b656e7d67b0b9c893ad2f1b57d6adf3a8ddd603c6e6e199286525c9102aa82e73793366ac278e5bfb81d563e2b8de643e8ae4a5e6098becf4599bbcfaff732de5467ec8c26f6c7b62f75fb9ec0a17b3c74b70a26c2d90fd104b935d87d56a605739cb1dee46548a2afe7f5ed16eb317da7add693f4fa8cc455fea56488c89548e431d9c86cc6d8fd23e62397433ef6fc78461a49bf6cf45baa2e8edccfd5b1b2a233c67ce68f1e8a218810dfe4ea9dad5621741eecb543dd2e03fc8fe338f2a37d59a898da8330dadb1494efe60d28e123fe97ab309e0c2e9f2e3e37a3dde36e638ca285a5d5cef478294bc636c3346c711c7a2aec3fc3ab32af73fe9728635f6cbf75779735))))))
(br 120
(pk 8 26 0xb5294dc74e55e05ab9faa2b5176c87b42a1e755768bb643da147c34af2ec269c9ec0b754e9bc8cd3f3d96b79713dbf42b4480e789df3ebc5a7f1ebb192d67834b3e3cb227bdf1d4535c3ddd633e57074a5252ca30736b34ef96d6b585324bd725c0e2b8da2b0ae3dae2942da8fdf23e0c838fc8efb7973df89bcd3d1150a5c9fb4a4c4dce474f1a7b33f4eaf5a7f1f92d1c445434b188f43d454a97a75d86b3825eedcd3fcad9bc7622e22a63233e0b9a089214972b5a776fc8ea2ae1a56a91f24adca5ae8aa564b09bc99fa2a6a0370a8a1b84ba39be86aea57f4dee24d6cc60ed5c2d76d93fb08fc5537a4149a936ba1e632142d1e2922139a1b6f09bde08ec92949d150970d6ee82c6d1ee91d11378ecd3cd45c3ab6bc523a57a3a219e3e5)
(br 96
(pk 8 29 0xfbd5be4ddd515ccdeb54b7cb5c1be93ec8ed97ca2e23a9702add1a431d9993d87181eac4ca56badf9845bd043373eb3445f37f573ae48fa54430adae89157d1352ba4accfbe6b76e44cb1991814de47b4f7eea6f8dd372352cecfeb4e60e25cd09dfabad4eab457b6110baf2fd0a8f353adc4eb2a31cb11f5c43d3abcd3df816053ea94866310c8e4d5ca52d9d5fdebbe57e712a6335c6935c2c0b97345afca314a9ddfe7d69d1eae9a3b23154b134efe617292d1e1bb7d6d5ebf3f15fd41a43e0b425a75331ad89fc95eb4de7cc132a6fbeaf96f7e5b078b95e1b8afd54a6f4711dd41ad0edf988bebabd2d0d6cabec2f99a23a59b3f81f8b1)
(br 135
(pk 7 24 0x16c76eb41511d39778396c8949172d3696d916da91afc9a62af91a5ad556d9fee9c4cde0747b3ca5ee204a71eaf933dc881c7cca54fa3275f932dab64d4625ab5739491aac4cde352bed616c7bbdcc65b59bc6bbe05)
(br 156
(br 178
(pk 5 13 0x855a0513eacbcafdbba4fd4b3a78a34456ad9)
(pk 9 31 0x1df92dc39dbb7d7e4b8ce9c7cadd4f67a5b18b7f94b27b848512a7dad2b3d8016b92e33d5688d25c7b15f5b0d2fcb5964c44d38a7a88cd2be960a4d138534fb2731b0713678af1634789741233786d430216b17d97add67b7507130468828c968223de9db211b52132c9a00ab8bfa26a14ba931d79ae37786d214390b5f5b319844f4eae6b8a80234e8ff73ecdecbc769bbaad9a713bbab473d3da888c7c40cd67b750b5930eb6e6635ad12de387ef34794b56c829fd4381c88a918c946e3852680217efd6e7f2d71736273dafd6a2a3557d1a5b26e1cb4c64f6e6479444f92d627c988d5d52ba136a84c7b15e696b0d039785755bbfa221ed7756a868297fb257c451e5a573152e0b5eb918c61ad9a21692ec90f6322a26f9e32488a4ccb6c266b98f2c24635706b44899708c99549d5097c95d0d8f18edc57650505f84da945d592d3cd04091e158ec8ff67c24c2ae041f10022b797329be4cbf0e65629ae4cdf948cdf9615005fd0af546994ec44970280e5246e79476c296b540a9dd67ad5ef092d562e239e59a6343425f67a4b537baa1a2bf1f447be55b8add4fb002cf492b8cc544aeb4fe69d1d346ad9ab))
(pk 8 32 0x1349febf1b6d607aac77fb2123ab9c25936c7bad0b5c6566ab02d8c5c7bad7391d1a62ff2b355950a95b080b5a8aff076b95988ba8a9eeaeb8cc89256cb05628cb36959ae347a58d8558fc99fb22d7f39ad9f4fefe8dbbc76962ad99a1145ba8cd9ee7c0e55df449a473a361f74874dccedf058ec653645e315e3c7e13726f0d6d426ea2a86b7cc936dc8d7f4137f1c6fa0bf65247329b63ebb3d6b6c2a1f7bb4e528232c718c79f435ea727f4614871b32a690dbe1f3137ab87f1a7f4163a3cca63d7edb24540f61ce43e827f1513464ddae89041b2674656efc26ea1ed350d96071905a69bdd52e322df5fa5be766140e3ad74b0571)))))))
(br 197
(br 155
(pk 8 24 0x11b9e9f5146ab1b12f13db387fcccbae13e66163382b4e5b93db5c4f68c0be61b9de6ba33561bb751126a0b7146b088ccbab5d4f450cc644c3e896112f33a2949e74a3299c98bca529e19472c13fcc9a943e2aab08797a856ae2b91bde584e8b088ccc2f581339ae17aae688efe828ed487266e2f6b5d251fa688fcd094685ec60aa7d0a15bbf18a7adcbbab4535fc621990df7856677227c9a2be34492f19e947e097aae593e2b517f40a45e2ef6cf51a8cea47d3188fae27eed9e354561317507e9798c4ca568f0c2d0ae51a8869f15dd89f9dd861ee0f522a76779986a0bdf06a766446a5cc7da1ae79941f19a961a8a2e5a320b1798c522b05af)
(pk 9 27 0x11e6bc5537207b38d090cf5833a61639c704bc59647d29c51e1c6a523db864d5251d35560535c89ac2e59d4a471aa907cbf51f8a8cc8ee5346d40954b9f56044bc6aa5495fc841a5c59ee8dc12dce4374bde26324f9b4ee052d7ba7f35f7db2f75fa25ce0be097eef9aea1d913bd35c876672f94c1e394d535e3915238d475726437abd6f4cafeb17d7e6ca7605252dceb24b6e5a16e76ca35c40f753759c1ba669dc4515cec77bb7cdcb529fd066e01bcd8a32359ac0a5ac8b4d1621f5887ed52ec730edcd915bc25b746b37bac70e3366f618ac4bd448e67df73a340f3f8274d7e31a3d4e2a34ce45c7424548eaf5b81ee46ef541f185a51216fa6e9bc4f82e3c44bea3a698da7756527d6ef6b1c568f0b84817146eec81e27cc74cefaf1d66e945f1bb16f186f9aaf7787c0f5b8bea4fd8a697089a9f3f149af311ea56e96b1a8dd578bfaf322a0bdfd56678afb8a51f05fea22ba629a502f1ad4476bb37f59ba29ca1db123ca60aac6ed7c591e35618c8a5baeab79299c377ac76a2ff0dd765213f1ee5eeab2219f7b9a3))
(br 212
(br 126
(pk 8 24 0x6ba6e62f8a247f1e74a7d0bd5e73d71fa58a7e317dae9a19725df5d049f2cb0a987c5fe6bf52cf02f6587a687e590d8f2d10f96335e1926cb5285e5ade3967afe89b1ce94c4f32af6ba5f5114ce38af3776ff614357721ffb21a2a2466daf5d342f1c5eee27aee66dbb1aded12e8f7596b48c8c3365fefae5cdf22ea61af219872c6f89113c5e0d36937f8889e6befff8cb182b615dd3192d3f3fd7e32bb5936b176092b4a5b1c24de318d2e6ab12e5943d373c619a4d8f0bd9e33160ca6c54783c2271e6ea6fa5b6534b1933b9a3)
(br 114
(pk 7 24 0x62c7de1d92848fb567f3943cb22b0d839918ffdce02d5f1cefa53ff089a68660b078a57cc605dfe51d557535db663cea45f326872dc8b8b0c3e321786f2a9a918ca4fd87c2d1e31cd0bc8f5de48bf5e1d86b0ea6e68217a3)
(br 120
(pk 7 26 0x166b9991d69495ed197173b18678eaf5a5d9f9fc0e5629abab58633fadd383fdae926b930cc4f241396734a6d60b5239529ff09f2d389705cd29496d70b78d8f9419cb463194f2d1)
(br 156
(pk 7 18 0x33389b114d28a6d58de676218cb32932592f2fd9d354507aadd8e7f1feaee452f963848acb2d39c41e49ecf610f8be2662b7e632f38f154de2b7b5059e677fb99fd1e1f5146199899)
(pk 9 33 0x17718c21b8b1db3e897558be07afcafa9216b516794c32ac7b871bbbd74ee9958cbb9111d4f0f67ffc9575f2096afdbeaf98cbbcb5e0536b31f12bf64eb8f2c0045fe505b19580757cb0ffb69814b1b4503c5c168b6332e0c047b697095abb05b1db816b7053295e1afd6b95e35aa2c0a6f455b73b7cc6c75ba34e5565915afebeae2e3c1add4905a869dd758ecae2feb87b0298e592cc75f25fc9c9971f4e61e7855ddafdfea5ebb40ac797845583771bb679d629486f1c5f02cb3e8f8562386b334dc47af338737b3caf239b0cd9e35a4aeb6102d1fe4c34b05a9e25aac382ecf8330bdacb76571e6c4e6fe10f2340aab65ec376d975abe221d6eb72cfc521f463bdf48b2cb5c4c49994b43113495ba8ffa5f22231af39bf99548b414d757bb2da9ecf188f9189c79b5967d6c051d8ba8605b5a2567cb28a8b29648971fa92657d613bd8eb9490b1fc6e5b3f0d7e27342b44b7d168aef7fbf672af3f8dacfafd8e8f323894a1f86c4f028fc4bad577759a1aab15965fe49ea4b089aab9767aee8be07b657e26461f2d47d1)))))
(br 77
(br 143
(pk 8 30 0x2b96d5e0b6fa2d179f1bb863b1ba6a0e1f4f83691e94a25f393edd04e4f0569f64bb518d18cd66257898145f31b5268ae26828b5a8d6ecdd1b6feb8dd4d17e2e6b91e6d4aea3f375689f21a0bf917ceb8f1f8d9cfefb4e1ad137dba478289f1f8d5a7b72dd89f3355ed745dd35f07ed6a098eb91f0c9f727a887b5aa2ebbca15e687b14f4a2c9f5a5b286b7cb5448a43cddb1bb9e67ae38f289326e486fe4c35b27d4ac48a53d3bbabfac91adfedf8b8dd1f37d86c6316b96a8b2997f6cf15c7d1e1bc92bf17318599e5fe261a3)
(br 155
(pk 8 27 0x5f8a463fdf3ebbe932d58d4a7be4abc31d94aab22a274b1468dc5d8dd3e5ff592def5f0b35fad557d9e631a8ecaa05224d2e135131b0c2fd90894f27cfcd92fc6ee4ca25ebd58c9c8980f2a13178e53fe314f46afc38c62b4ad66676e5b88baeb45b0d42b28151727c637970cfdd35f65444ca5188397e9bb27d0b7e6cb09f5c8d765d39b2263b2d96577ca9ea14a67767f5ee6a1aa893469445e929efed0cd542ae444b652b57b8d4456e768ccf291c9abfded29e14ddbddfeeafe94fef3bfade35b3189287d87761accce55f6f98c262f51d710a2abbb64d4be5b3b0c7be2ae69334bdd1d85eaa678666a8cbf05af)
(pk 9 37 0xbd7e398f6f9175d9fe30d92f1f864ba57957020b0bea4af456f89bda472d7032caf6d65967ad215eb49169fa56a475d96bdb2c7e2ae04aa0b299281e1e305a246ecf1fabd2c89cf3e259b5c58be59174093924751df1861b631917d35456a478aafb674f5811745f614eecf23b65ed295ab4f2c007fc37761946ed3dc77eac38dd7cf8c36e98ebce9579d9870a06ebfe7cd51a0dc7ff3f5e9f2ecbb27ebcfc8b2febdcdb2d93ebfa506e3a48f9b14fa71d761458ec52dd26d7c89a565e05f5b90af8c8bcf8e4be450788b7e38cd7af29416e7c0f78c5f6feca5b39142be37f19cb7e3c707192c648ebf05a6988cf7d4a352913ea7db8fed786ed73742f03d2db2c19556a0552a34b595c5158f0439311317c632fdba7e429c994b0ddb7ae11f1816ce4d05a9149baa2fe5dc8f4a2dda71e28338a555e4b294582b7497a9944cc45790a2f2d67c5c7876dd4605fd94fafc8f965a19ebdae7e339b19e244fb12bd540a19e217a34672244a3cce9a5939f18e49822ce9281eb48e306e67c7297523ef)))
(br 242
(br 143
(pk 8 26 0xca7fb759e64a7e1a82bba1e2b5d82c7e5b8f1977cfac26ec41bbc3fea8d976d3716317c4fdb9c5767d45da703d6e2fabd8899763e2f2ec6fd97977edb28f41755727d67cc3b59b5f54c33f0fcffe3764794974c31b31656d62ed79ae57db89035ebb749f59679942e689f5da6ad594a88baedf15a98ab091060effc9fc36338932eebc6ff17d0570f2f17c9b6e1f35d69348ec43823abc1d923fb6bb5aa7c6c3e2fb5dd53e98adcfe0513350c786d969d77374b64b8be377087cdf8f2930c9f362a03a9b714b5d851e6b4a073fa3)
(br 155
(br 125
(pk 7 21 0x9a6c543795442f3927c36c61b62cf1cf8de941b932a84c9f5a889549b5674b15b8e309f36a5429906c449f6531e7cc497b456854d19a8c538a6a893ec35a988cd8352adcec53c14e97fa89c92efc27c4d7ab18da9952cc6966e61313513ed9168bc4fdfb3cc605af)
(br 173
(pk 7 18 0xd7ab1feca594f2ef569dd7e5e5c9f513f5f0bc2b7ff8cc353191685fc49f38d287e331b6325ba8c8aa94c36302ddc4bf3e259f9689987aece37ba94ec75c3724f61c6ed491f9862f45cb55f0de5d70affec62b11fda239fd9a2b6789b1e90d9cb3c7ef1b4e1f2d2958d10cdb5a97531d92f4f7ba6d7851ae915cdbe42f29ea4f735)
(pk 9 29 0x388c569c99eec9f0ec9a94896bbdd4b58cfc4e7ec0b4f361da333314b5eb8ad9e1793e2af17ba3471a5e944bde333bfd2518fb419d02b769e666cbb2d72abc30cc6b521dbdd0c9e5ac18ba6b9569713f9e19b1a4af6d78f74ed4b94b9f3189799d257b5e31b4f6077433365544ac340a4af681dd33cf0ce8aee579d866b5678ed83627596ece99f538d3dff41b6b8d7ea26409499d6f4b86f88a74b99330a8da69554ac436a5d3757adc4bdd69c633a7b29746a292bdbc084fb1448adee6a29c6359991deea2510dd0215cd59e4dd1c1bcd1dd0979f81ece69c6e921b3736653ae975aaee38c36fea9e7f4661b3391f02cf2d6ed54d3caa352e937f742be3cbcaf4b0aa0f69ee7cceb567b38d12662058d6e350506e136b8cab8fad752bddfb5acf294653e31b119f4e3fe80bc4a5e8bac1f313514e37ba88dc38d377ba331fa59b4d5319bbf)))
(br 125
(pk 8 25 0x33a3c597ff8d5662a60dc2caa1c635378ae17d79351f9e1bb502cfcf198d86855d8159ee71f955566225ed399c55955f127138b75942f2febc172ce21ba599f1c36ca8f19314b4537d2a59b7fb3c9f17c5d31238667fb3d7e6d5f27d346e3b35e3caa593dd062b1ca699f721ba37488cd31bb2d348e5ad95ddbc7b9b4d0b1fe373530c676e78d152525e2254f5c5f6785f8f55b9d925927dfe5f9ad786b31abad6e22fe84629fdb1c98afc0bb70ca7d6aa2477163b2a94110b6744913355f37)
(br 141
(pk 6 14 0x497fbd5ee99ceb2a350eedddea5259ba8c292317a4a8f05ba8df14b73f825bc5c494ecc8de5bb3b9f78dee82a26c379b0f99cb416ef1513528cb9)
(br 101
(pk 7 26 0xda8bfd77754698b65be9a2e9af7058fd7e976cdd1dd4fd313f71a4af74d4b2d5a8205bb6c3e2f29d36814a44cce27c2cb60b622fe9a5976bcaf2a1bef713fa4baf1885ed78f29d177b25186c8cc6946e9bc2f1533bc6f78a23b7)
(br 151
(pk 5 14 0x3742256cf4eeaf3f9d72d6d872cfad71aa342f65e1d913fafccc89f4d4ae7)
(br 169
(pk 1 0 0xbf)
(br 133
(pk 5 14 0xcb905b9f33a4a8a65feb574abd106d3968bb4cfa62a54b)
(br 181
(pk 1 0 0x14f)
(br 93
(pk 4 12 0x37bacb54595c525115b98a94eb0b4b)
(pk 9 30 0x8123cdd311a8c9c610672f705e3f12ffe8dd6d66ed832d773e31c7c654b674fba44929ed92d13197b8f973f1596089f7722497db1a965d45417c65776c9f31f1471ba5df5dbc9ab64d22713674ad8a94f42bdcb5b2263f0d64be596dd471807f5fe8de9ecec1cf8ffa5fed7ad663284193e1ff5390ed4fb6162275c5da3b36ab17d929a6117c0f3fb61b551ba6aeb2506e9ae7d560b15e3c724d2d48ae4d6114f78cd96b937b645f4b6703770c8b29693e8f45dfb69caeead90bc03dba7f6c23c4b66eb90daabc667a2e2c19b227bda2f8ba96b75ad3769e3f6ca340f1ab9f27b0e34b495d21b49595561bd75fb8989cdb2ad2f1440d7bad6e25c53fced1eaf8143b4f8df4b85c67ed5f409152e32370bc8a6d12873f1445fe7ed3b2aac8ac4a7bddd56bd26b9378f3b0dac0bda8d757f48eab5dd6abb0bdb252fd6def1825e3c575e1035e9ec619f8766d4b91e6a1baf319ded8a5ceedcea47a04ea6712f097f1c55abfdc81b1fbaed8cac0bdd6aeaa24f871b645d1baac4c25ee423c5f1adcceafbf3e9d61f9dabe7257b127d448db57f9f42c36ff0bc6a265432353eb29baa2897fa5a9a61ba29bf37aad4b8dd96afb662899556eeba5)))))))))))
(br 143
(pk 8 24 0xb4eb6d8cfa0583e3fc18166cc43fa2dfd7197061c2a8b1b6f89b4e0ee9b73066a5b2f96e374a0dcdd52aec6eddd1cb765b5455abaf2b9cc41ee8b1cfecbdd23b134e9dbe15cde62728fd55dc638b81447bb2d6dd0daf8541662af22784fdd3fb1c5f0f88f1e1a98c54a4fa0e57d8976930971a8ac796cbf4d6e5bb0cc653c8add536a9760cfe8b32951ba505ae6a7cdad9eb48975cbcd0f996970cca5f64949df3fa887b15d37f62d8f30eee0daa53efc9ae8acf17cffa2894eedd37e2e6f8acfe6e81792893167b18816f93e6eddf103a3)
(br 155
(br 125
(pk 6 22 0x96f945d95a71136ff2392d96ac1bb13944ab7758ed0a198d92f0d56d38d426c66e67a5be4cf8a92a146a624bc675b8c66f6a35c97ff92712bf197e4099ca5cad36bcff5ad1)
(pk 9 30 0x19e19f19ee6ca4e29bf02350ad1a97ad2ea28d5f0aac52f881faad2fc085e30cec89377223cbcef2639f718f59d6afa97e93a91a976738ff49bad9b30c760a5b3511a916e22d75abfa8d3d896579b9185acebd2205f238c27d1a7b7f7f633815a71d87d4fa375297b753ccc8d112f533f743391bc637d685f28f6bc7eeb81239481583759dc42e66afa6e8b937179fb4f627cd4ebd2b560dfd23b2d78af9a89f75ad5a7132d510bc45c4cc1dd12ccd979f73499a5e3367ecec36f6b2a4a25ef19c88bafba8d30d5e35717033b997ff4fe89f40a30ff06370cf4b9f4ca2ed5e6996972d0f8165df7cb7f75ccbc9e4d9dc578b15f084cc96a951949aac543771af86d8cb034a578d48c66c22a631952a7c9dcbb1b8157191bfa895d55a8b6eef75660d497a226a1a5b76c6fca506f0cf9a531aef891a7e31d3130bce263bcb9c404a655a93e3b52f5f13e9a33727be0d7e1cdb057368dd77f55f69dfeeb2cbf261bca2a2266b11889c2f491a46afba7b11a0dfa79f1fbe585fe726a38136a4abe0deacf765b0a354c5))
(br 125
(pk 8 26 0x25eba5b93c3b178fdfd3aefc8f1bdb307fe53262a5fb285a94bf721d991bf1c0a60dd565e3b0dd8e05d7d3e2172c51c9f6dcffb8e78986857ba95a731657395438d4d8ecbde337b3986ef4d133137db99e75b3a14aa2ae98a9892e4f457b4ce32a56f1fb06bf5b911c8e6997eca17859a0b7437b75f2fe8cd8f4dfe851f93e636c1b8e30e5ba4f88c78e5f45a4fbaedcce3dd9df2b66bf4a8b2a15fe1645cdf34b6aa6c320b22e6afd6a6f65311bb2d5f37)
(br 141
(pk 7 17 0x14d191d305a6f2544bc6f74896f4574877d4828a3552954de495194952ddd252e2bf538d45eea541365b5bc5ce93206e9f3748c64a7fd15137225d33adb57ca4ce456f5f8776e534769)
(br 151
(pk 7 23 0x65fd69c9aeee2bb652d51678676d861f20b1258c4c9d92ca8675f153ebaafd774696a8b2b5d2e983b1917c553e8d4b69d76bb499895ffe96b67c783b1b9d79aa1dd7fa772247a59fd97b9fc605e333e9bacf8f61b38551e9645b17021bd282fef)
(pk 9 36 0x23c4dd4bb957cde1957d894bc95cf86edba61ba7ee225c665bdc894b374b594c4f9773e2064a477f636292cb6df168943f31eb3069ec0b2e375bfa53d6a4fb296a8bdeda154a895177e3ac53780b3b7fbda8945594c69b06aa379314b8efa466ce5a535161c69299c54c4fa474bf188bc48e0dc8bdd5373e92a252d480fce423462ad2fedb78ccea5dd2bb968ddd5837127b5f8a91d1744a8bab410d703bb05ba2b536b4f4c5f42b2ad4eb3f29d7c4fcd311075cbb6ecbb6c199ebc62753fb7114478b06b02b4913deeafc33a614b3c948a648b2c6fb72a917c660e08de826e8ccaae2bf7baded81bdb351e38bd20a6dd41338dca7a4c6622abba88fdfd27bc34ee74a38474e4fa954b84bb78ca6c578d604fa55395ba2d12a179f0ec53232d6a26d7b5eefe5d690094ceaf955e33975a970293eb71ba5af7558994f7f40a628b87b7555f6552a14ceb727efcbf894de833717ffb20ad4b6591ca5836557c820a3f7053e115f99af3637abf9c23979e32160bad3746a257bbabf8b74cdd5a5fd1fbdce55ee91175ef))))))))))))
(br 212
(br 42
(br 126
(br 145
(pk 9 39 0x2def9956db598d8357d144e96c32147258e736b36bc32c8ac676f5c5fe25debec24d7d25b18ecb6de2927d273cf1d2f47c6f715ecce8b0f8ed34868bb28bc61dba21d9472b8aef4a75c109aa7ec2f19b1d17b6e96f8df2d771d8987c5f4d9b994c82f295a3d60db581ef0a2d4a1e1f0ecc8a624533463bb2a8fb5f6fa090dc52d3e39f135aee7522b51e2a6cf13f1eb66378d765bcc655ff71774258d943e9a323de4aa276431326a932c7a2cc5fe4713fcebc319675d9e25d176157db57dbfd26ff8c5f2144a1eb8cc4bb991663f5ed16eb0e33e9e99c7a27824f87ca54a9a26a37e6f912c79bd9eaf9f4c6a23663e94a5eb14eb8bfeb37db0c9f88adef43094a98dd1edf60c8f9af1a7ca5f745cd9cbd375ddd621f4b5cb56f98d7e7fe5f85e324f90d1c1b9bca7a3d37749db9037b6ff65e8b12f5147a9474db6cad2df718125e9f1440b2feb218a76cfaf6a2d851fe32953e5aaafa88cd7b458ad84ec7031512b6d712f7a55259e37adacaadf6722cf48ff1b93adbe4378cc92cce3e47cd04fcd378cc526a94edd6a43b3ae9d791)
(br 96
(pk 8 27 0x46af4537c634fa2db3cc8fc702d16fdc44c472c46df5ea66345c7e75f3a2aeedf5cb89b5ae5dc37e90bc96b4928e355843afbf2be09cd1ca68257f36f91cb5bd1a5f87c38cc685d56e7c847667220fa37a108858921607912da5ceaf4594a4ad957dc4b287b09bc8f6b11999ae23a29d7951a74b7c5ec637c123115788eff31c230aaf5d9ee662368bbbaf3d850c0b13cae4357a0b986d1667e35f7d14de223f6541737fad58f308c4e63cb48d0f7cc58c5aeb54314698eeeb514c4fcf18cfe5db)
(br 151
(pk 5 18 0x14cc93e7f67f5a5b1cdeaf259dbac78c5094ed964aa7a22f1fcc324c2f)
(br 103
(pk 7 21 0x8682f1b8edbe5bf9139691e9f3acca6a1705f832de390abe5b96137d753b6a5559689a8e52db285ec1abdd644a639d3c29a1d9ceb846be2d32966ce3a9d9a30d42ec1be52c44655f458e5ccec2372e06d194fd7837277490d27d690bb06868bc223b8d28efa088e4f88f5bd)
(pk 9 26 0x8b185f1b4f4164400ad8fd370f6896b8ae5c5f61c345a2e0277dc800d59863f45cce4c73b5817e330d1060787ceb341675d7138f56b7cc1e530cc6cf13a20db5a67ca5691efc87f8aee2ff33a9e87d34449f7826107d8cc87f2cfe5f9aef484a49b857af6dd5c447e66bad651be1f08ec79aa8686da20dbf266ad7cafe522fd2277bb90d68c63dc29f06d2ffec4de67db26cf58239b10497f84e34eebe534643e2fa3547f77405a05343efa5fb988bf5f4a35feca714f84f97ba9f2d3fba59f3fb44a17ebe5a1b9ae415a2765eafb3eee00c78e7c2c652d04a4fe26671789f32ba79a3467dbe217a5e38e4711f31e9fdf69dd50447d399f139688f7722d0f33fa585dfac7bac4c852cb2ff7a5b326fe196c885f4a45b98c9889a09f45f2127d5e13e45d673e9309470dc89f7d3a79c4f9395f1769caf229117bd26b9ed660db23373a08993ea44f889cde85f4a35c889b3dcef77587d1e4369d170cad0bdd2d9418d0e70ebe13fcf1c14bc4d7bea8bb97aa5478ca4a9b90a093ee731e216d7a6cb653b)))))
(br 156
(br 171
(pk 7 28 0x1c8b5a79bfd1abbb4f3445d5455f0717ce4665eeff089bcc9c2ba7e2806d36aea2423b7f47d342f61aee8b2b58beb426bb5fd46ad42f2d71525096498412bb9449d645961ca45751adff2c8a8b07652b26db25a32dc2fc5af65be10f90abe4682ef194b8f11505c0af68b5da9f1660e178cb6b448cd86ff2cd3)
(br 207
(pk 9 28 0x723ad1bdcdf1b633ffd30b92979b9946e050eff459bede5e5c9f3133d310d7fd45fb890d4cda6b1e292c269f7316db639bc2b7aa21781d0888634f9b5e536730733bfd16a62b8fb910dbee6c4e64f938f7726f13656103a199c3479be221ae0f62266f828b4d9d62aee7ff10e2aa2c581f986485e8871e6138c79de4d957ebbba88989190d11cb9915773185ebf77b7d94d88ba9e90cd18eab431137cb117ae8f31194ba6093a8871dcd1617884d987ddd6b72382456131a5a3dd6178c9190bf8df7cad13badfd5aa1a7a657118da912d63504b551bf16a8f53f64de8ecb6b3632c2ca299b715713ad505d6553bdca3cdeb751235598a6b1c23ffa6db5f33f8961c0e651e853e1b57d978e6ae6f6f8d90d3e07eb029f2eb73273d09dd7fd5a80267a695d45151e26f941754b2d1899d3984261c3190b0fba6a7d1a51227f9bfcc1f29fd3793eeadf626f9eb909d97bc72268a670d4f)
(pk 8 31 0x37c658b243e38c5778de646dbe0717abe6785e6f5313a88d8cec8e53ec65a4a621635245fb6ef03f5197fb27293709859eb4a9ada283a6bd20899bc6d8e7f6196734b670979c8392d0a299c883afc0aa2e21f46a689cdc86df33481e0bd37a6ff77863ef5b4bf767896ce44aa0ac649f134d7b87caa0e6e2a08df566555988c73dee03e256925e12a914c9137b110cd333a0f51d76c97b1cfe215b38f7a6b93335c968504cb4c17b348c5543e593793eff19468f)))
(br 120
(br 174
(pk 8 26 0x2aadc38b534d87181de81cec645b6c4f8596f8eca10ef84c718ed8eca093f81cfc7a0b8b3de994dbede077b9cc504d0c175896b5c47e7f63ad9e8e69afc8eb54165759bc6e1146cf47c8b0c0936350944b267a0cfad5dc3a2c645a166f0cb91776bad4bb6a65f91c1684abba9a181394d3f168db9c9d94ffd22109ecd1197a99be3bb71588f6d166c9290be42c4db6e5d6328d269f96e081d1789be67e7512de50370e3b26eefbd8bac2f74efe97144a0a2d144bcaa72c7267f33111eadafc279e2e8f6f6f68d92d9c5613ef156883eb2413f16d6d30fe2dce0b19af)
(pk 8 33 0x130e82c28a8b19e6acf913ae7f07ccd923907135229421e93113390949f836a288abdb584c390b4e648b4469c9a326e515f340924f217ca08fd845f2ba8966d8a57b46a0aee07a89eadc93c0967be58ec969d342d4cef5811d8c8da7af189b44485765727c4ec969ef6918f8af270f09dcb99f67d6c5f0de126b2b09eadc686f9cfe7b8cc8f1c366791be48567d0f4526c70494d1548c74f9694858f7bb80e894ce7ab60756734af5a238616888b5a1919341061ec6d787945a167bab95eca46f1939c4baa65da289d488f1c268e2b95eb4fc9a2ea98fc8c8e523595e523b268ba73f8f1eff3ebcb))
(br 114
(br 204
(pk 8 18 0x1c7e2fb09bdde26327f0ff1ce4f5cef684c42c40fde7a7f4629ea4b259584c50f7b5148c17ccb2878cfde0b0f8703a12d1ea2b941329ce38e5bc65ce648becf656107183e77a6227cc7a72470c1f524fa323f33a591b289956b2a60b51524115cdf564d5226611396318860e3b52e7413d1355f526a58edcd685f61462915439901c7d4c86df7373829ce2755d1af)
(br 174
(pk 9 31 0x14915ebdc08ecb2525eb3d92bf5371655107c4dc321ffb03a58f8f63e92a639e5bfd4c7314c83e9b7970b3478d20acfac4961a939b4a49367865351e53cc396ffc93aa03abfed459eb50b1599fb0fb1d5cfc248a75f841b53c44e41cc3fe9a7d7309d055f67bf7868b30bf6f44dc3192b3e72e612b32631e1ec2348e6a7c786592160355f46b327fcef9a75c2331fa99d66e7323d2639b7d4f8f088a7efbf77e23f08d229fd645e3797b3e7bb0cd8d687bc6e7caa893145b8bfc176e0e3c741016ce13f38d60ef77b4e7e7c7d26d9217e287bff9a984ee656293861f2dcffbce7d62243b9c0ee2ff532acdd8e66736f3dc8467d44384717aeb7f113fc1d16eb5fa9bddc9cf83976bd1ad7ec314431f76005b3eacf0c82e2054eeabe7fbb3175a8ad4b51e6c9463ee3167d4f06b430f7864711512757967d257f9cbac8e2241ea9a5df78763635872d039993027f9907b8f002af53f915fbb3f2eb27a7756abaa5abf53712ee5967cc8663d5ea29a4e613a9ebb0fad5412b38dd52604b4bbb5002a216b57935459f314f629e64d9c319a2abf09861f0d20ebf43d85346400a894f42502abc3d8249fddd)
(pk 9 30 0x646c395ad7eab059173567c56b8d5e1ecb2a6ff0e2ae4b82d67cf52e3c038fa92ff67a3c249d5520542529e1ec4d54d20ca9e5f299363f080201263d840a1ec01af91fb25361bbc16c379723f2886c7add120ebb46619e167b2a6a5930c9ebbd67c5682cf1cffa9af2e5905b283f34862613ddd5a049b501e5544b9ce5cc442ea110f7a2c26f54c1f55858670b7fb9cfea696ebf7650ba4125dcd4e3c47fcb0ae366d7130bd7f95966ec4bb3e29bb19559644cfcb3e592ec2d56cf0fb1037b3cf9083be5848c5f43cb23b75b8abe47991f5fb0ba8a277f8e7c9cd8f23f3ccf849861e47c36cf8738f7a893fbdc564253cff7d1fa1e22d9f3246611fbdc845f7559e1cb379733c371ee6878ac2c2cff3e42bb59e0b7a868acb2879189e8832724767c9ac227719666511f3087d454b28169632c4fda0b9bdd350f4515965fe1f0dd77595d52913ad3fc3345276aaf15e162921687b3d17cc4cdec7617522dc89cb257ffbf63ea923d1816440bc34514870b21ccc8fca1490afc4e1c4416893d71309b37f1cc482ff2c3d960b3fbbc9)))
(br 96
(br 174
(pk 9 35 0xea10936ba12593778ac0489dff57f9d799ce6ef70e2db54502e2d04269befb9dd66f1696ef9049b16ab41407e67a338d1cf0dfc92887aad51abfc711c04aee3b0dd7eb5c88e23b9469fc578496102dfef4ddd63b4ee9365e43413fa2b1d6945b9cf907e2e35b9d777595d3bace315bd5ff11cc6f9f8f3dc65f6a7aaf95c66ef714b3991c38ed06dc07e71a47a5b6b46e39fce6e4b76f75a7b0814bc35aa1dad6fad49ec0a3d8d57c637ec2eb7147db12c21f35b4b42c71592ccd051f6ec27f712711c896cea1dcd854dd6077f5d68ef729e39f51e21ad5f88e52fcbf7a3d31e284a2b5b05a34fe61cb25fb97f6a9bd6a227590cb7c4372d8ebfca619386fdbe18ed1aca16b5345d7e9b89d685b5a7bae2b24f35f9d8ec24363c4efda5b3695d5f46badc446efd25f9ce272dd6afb7d6a8d1597f1ec2275373113f)
(pk 9 32 0xab0eaf52f6d7d4efb702b1c6dd6df2ef7e5737b9d84af5f939649eb5730715b9c3b8d5a048b369c4ddeeb4137ad57edf578db3caec41fc8fd5bec47e05296cbe59ec33ba3789d7cafa30981efc8db23deaf77c95f520515cfd863e678f47c9c0e2eb6b028d625d09295dd4c09166cf15f109ac821a978d7d5cebf1b62c28a755221a3097db21a4e7f5aa3f717b977578baf74f54921238baf748920487c3a9adb12dd56c96102537451def9867eb54f19b37baceb04bfe710d5cc35b003c4cf21f8498868ceaff2c6fb1133fbddfb1fb0cde5bc5d6b5f15fd57eaf9fce5cdc5860a30c86b4464e727f1fa1a590ec9abe577375a0a7743fb54bb82a2eb5d39d4df13437595c0ae2afad7fc624b5ab5739cad51fb4e7f7b95e375c0e3f759be6c892c42f2def864b5a7ed6a88f2c56c34c5798a0badcc8bffeb80925d844ed3a192f257e46b8c964df394b6579cadc095a5f937f91ba8463b7d5b5df99775f9fe992d5cb757bab135d6fcf8863b522eedddbeaf95c5b7e0a758aeb2fe09d5bc5a3f8d18f10fc88c5fb13e58f))
(br 174
(pk 9 27 0x8d8aa6d1dbad718fccfdf0fedd84a231bf0015a2eeb7a4cf7d8f3a910895c1405db8894636d4635f17e1dad7539d157a12bd26336c786eeb755fd57c8a8f263b02cd2fc449cd735e2ef963a6e504ef2ee68f41578edd416b622dacafb22bffc0eb62df355e210db823dffecf9c6f6736703d7c2e5f887262d9cd6f8af61b89dbf37646bdbcf2bdb2afb7994d95f3ff89dff99dfd71392a96c5a6e689d9eaf9fe866f411db1c4edc7e8b3daafbdd69e2b65639cf5d846c447f14e744716fdb579bc8e36268b416d673f33fa8b111c66a265092dad9ec23fa63f61aa35d6dcba35412456004d7ca60f6b2dc7c45455f6c859146fc572e7215b9343a98ace7fe452181e24cdadaeef415b8ec5642e773678f914de2ba6059e009ccd86b1b3fb111d3488c709d4fc7ecfc56e2878d6ff29aac907eee88b08010507c1aaff15858e24dae622b1a4e6df02abdc44688c94d07e22247277b860b43966a4859b25899256cda1f73a3cc8c38a26472100169c39f4dadbc446b16b9d8ef733959a08887cd9c5355f7c88b24de23037738b1c6eee9864e7f06f0c5bd6bc27cf30dfb048fc75af0538eccb)
(pk 9 28 0x42e71b6f9fdeeaf90c3d888bb2d1a6f95c7645ea5a2763a0b9e532c5c1b965515ceff63f6b46c561a4aa35bd10d9e358128789f8995bc059886e5a38abeec95ddff43e3512bfdd56abdc8622af855abe257650f66573fd9f43492d56af9895d04966b69c3da1a1a409b976c80050d14aeafa08ee2f3426feee5cfe423f5dd3d3e8295697847a0b37ded77b9cdeb9705cb1f5104eca5a650d5293147d35dcba8837ebf96e5c2c271f6143d9e7b79706d016e5c996e29e47219ebf61deec71f9fdcce465449b678d6c28a72e7b6a21f9fc6662163155155cd49948ee227bcb92dbc0a7f9319efd8d7c4e3797469fbca3f0f6d925c5389100155a1317259882dde7f657361ea737ee0883943db65bc0a112bfc6eecdb3e02c0bc4f6fb11881deea2c2f2b1ccbde3e9394994a5bccf05839cad8fd566c2a87731fbd4501c75669358abd12baf32eefa7a1ab49116261e57e891708b5147cc24ceaa2994d934871b64fa7a0e2e9d59a8d21ebb86929559fcf593c564f168f83e4ccb38922738e7b0cb0fd84176b)))))))
(br 126
(br 145
(pk 9 33 0x375299204090eeb3d350bec8df0d4594df69b8fde306ef4c53e178a7acebb65b823acb6de51e96dd8b659e37f8ca948e1798a5a0b2a18f94fa0a3d456c2f26e57dbe996d684e2ca3fe53eb29a3d79ae53979166f57a591d6d08bf27cc954ced74d2fcebfd76429682cbbe2fd14fb0e33145bc6ff4dc1bd337c5e78faeda3c643e522d6f57a6f4833c545b949473e351317f9d23b4c852ce9178e52c4d45ee523bd629194765e83c432a3a9479e99dbe0affb7cb89fa9b935453a286b06cf5249cba6e61277c90964c67e9931694b49cbd4f8af4fdd94a8fbb9fea36c0faae7d813378917b2bb2eef59fd242e2bbd417fba4fb6fbad6c75bc86ad1ff3057d942ea2afa1a7d4fa2df21dca0de693d93740ad84f9d5b273d2294a5abdee861446ee062887ae3f60d255ed3512f76ca3988b6371d194b4dbb94f8886d94d29378ca2c5e3deb28baf2f01bb0a3d0bbdd12b250db562abe9bb64de8be9101324be27f9389f9b94e94b744ce9bbe2baeec1a7742eb49c9554d5e67648aef4a5f28b75dd91)
(br 103
(pk 7 21 0x895374ff374837ea82c18cb2f4b3ecafbb06e2f05e4e0dc9f4eef91952a598aad4dac1a2c8847ebaf84e8cb4af8e7b33b872e8696a171146bace88e9baef7cb6e752a288f9a5be53bb2f638c89aec574fa08e96e5)
(br 96
(pk 6 20 0x5fc57a1785db05f8e4262d927cfdf339a92dabc8ffe458f4695f9406eaebbdabc45c7bf2c3ad7175c852d5e45332260c991874f3475c7d65fc1)
(pk 9 30 0xe9727488e81cd527c38cdf9b836fc8e50cdff72682ce8f56e67c69ffc98008e5ef5335548b36937e2c441b44fb9ab06d3f0aa81291f03e6378d777a07de31d724f85e9e06f9272660feda6f0426671685871a0a6e3f1784fc040493290e8f8fd72eca17a0aee647a6f997f87c168d1f85e838e137e9b6eb2ccf318c9e969e89409543ebf4b53290bc6445574a7f3ac73a5272374a35d4d385ac8abe219a7a56ba6ad50585ac85d69682df71bb984972972964f7157c3dddd186035e3fd16f72167a6e27f7c468fece26fa7cc8d91e99efaa2c4e0dc8a2575aadbe967e2950129501ea6131bfd9275cf31f4ffd863bbb13aa33647d97b8d10b5ba692474588abd64f451ad56e76565e9b82cc52cacc271b8876be9f13e1f7f99149e296af7f98da76567cd13f0d7c9c49f655793824f7415c6af39ddceb455f3df7c57a054b9443f9149d13ad10d71a575a090571aee963f1923ba5d6ff57f4e0db72e5b620feee44631a2dea138f88a5346c7739d7f87b0dcd3f5b2f14a389f1ed298d1642d7313ef99fb821ddf2add634c27e138f8c6be52ad06dca5b09de8e88f1a333e5dc83c4831a430243dbad0d16f51d3772227cc8fc018f))))
(br 114
(br 135
(br 120
(pk 5 11 0x19de872d549fd2982a67c8581cc887dee706e8c3b0f6435a9bdb21b9d0dd1)
(br 48
(pk 7 21 0x30a998577cca68dde2b859fb575334e1aa4d22b0248d2c4fae4b8aec21cd7735aea91e0b234054d97e4c4f905a596b18f4176a4b53733143cf5aeb3e5f15c868ba821ee598cfc5246054799)
(pk 9 28 0x165081e7f19a88e98d35e35e5c3f98dea889d55697b8883b968cc47e5dd335d76a6e693113478bec2b49f47b922703d3798c636bd99cb28787d35c8bb2dd7679f5923355bda46274b0e299fdd5cee640b1bdc8f9a6b8599f76332307b57cc66babcb08ff758c4d7b0da33235a46902dae6205cd1309dc8fe8c1cbb6f83bde5a1f922f2e271efdb9a1e0e5f2683ecf8b3e0e168e4d7343c39fef5c2c5f649761c7f96d3a926844859343fed574909796b51353311381a4ad944c760e1f7be49cc1c3e0bcf2c9361e4b7d11bf67ea9fc81dccfc0b7c8d872ed391d8c24f6339ad2553969e4d31e7e8d68784f2c8d4ecf8492f6cf198be73591384bddbe412f348cc4fdcb13aedf2ce0e2b3ea980a7fde5edfb07291596512a66432263dbaa5517d9eaf87d1e33f32302ddd2ca2c974c139b450d0c85876cf0fbaa1c96b56a5c6460bbb2ef28a6643e9a8b416fb98be0eeab4eae14875da3d16a7f21d01e76360da4dbe4d5a8261a277ddb9d1e075da330e7964531677a3d0f67a98be63e645a1ecf2275c2ff60af2ff68782cc6a2ab13197c832aacf5142eab11213b411392e0956a7f01)))
(br 171
(pk 9 28 0x654590b275da735c6e3c6b138fdf27ed1e3e26fcb24bb8f1fbe899930f2c8be1ae8f1b0fb9d8e728b5d9355f2afb4ecbfb7117cb233533ee10463d1885de226f05a3d693eb1c0f772c69c4c3a1e613eb9533f9bc1682c7231781c3eaf8fc5f424b2cafd86d05a2d4c565747986599064451eb4b0c502fd703d7b43c642c0bc70cf50fa16c2d744a105e2b059fde6b486d65753788b1d9c332f816c31647a30c8be879cc67361b338595ed058702b331e47e1a61843998bae7778cbda6f41530587d1ec75b88cb43713c5d59ecd6b66d66041aa49eef2d5357d922f8c98659f504afe85e2b43d6a273f15d66021b459c0d339c50db78cc731d1b8f1989b92981ef921abe334dca395918514d8ba3e53ef14dc993087dde1c0e2f0d91234ba5)
(br 189
(pk 8 25 0x2cb099778d6929f50476b49693f6787caa6719daeab5144955be8207a2858e5bc374cef2252e510a9b645d41451196622139059551668b7426777be44b96a2f3dcc81f3207b0afc85c8326dd576d7bcb81ff72aa1e07b0bac5328a2fbdc4b85eea8ecc20aa55d8faaaef10e786564c610a1a7b0c72d9c986c55ef0dcb23b459a779156ba89cfd993f559d42f19315585871cbf9de2632553beecde8b3fa9a8a3)
(br 198
(pk 8 23 0x2f066dd3ba2417046d354cf70e73fd074eed75317d848cf4764081e6f09c680815a7e647039118fa739537331239d0d8ec0b0e595581d881cb5d543417db89c675c72323f99c4e3ccc5349b257bb1cd08382d496157ce512ab2be5623f119654d167f25db4c121d05f6ee67a5bbec0a72227e194584e3c4e5925b1202b3e2ae5ee05561c0e8ea6192b3f83e8fe62031e25c09c66e5cd07ed49a0970931e62592023e4d52d4c7d912e57530b2d43d800c34fd4f)
(pk 9 32 0x17dfb40ae37123be4a5320d8ddee74389d05d4438e552c84e2c63a65b8c859df5619c85371d0ee713aad042ee3a094fcc713758f078e59b52878a05daa88433af1a582d34f1ebad485d55644b76f0aa64c61668a8912fa667072ca1e77e78fc3e65fae9ab57222b97f33c7ef6a245647dc627212ca1e1f45b0a949aa4f78b3f1e3fa6154ff1e42e71f87dde5f71e65b8df0b31b089baa27458be6b9ff378d8e393261a605a117bd717d4d9fde1b3f7af2c2621fec05575e5cf900514c264c36a452bf155baa1c9ac917d854dc464df72711fe396e4e1b96269b222392c655c575a2de2ab754381ed40b7cb09cd1808371474c4961334bdd5586ec712f5fb4f739f6a6ef23c81726f7511192131109689d14388a1d6f2cff4a04d85cbd0e5e975013f4448464a5198a0e87bbc0e8fd71ed333c6dcc2c32c20b3ab1ed3e501c163392c4ca2f0996e6e58e71e0b77a6e1ba509fca885eea227aab1eb9b99a09e7c1d110eb983a12b9017d84e8a9e179e9fd198e728b4dcde22467a8f5373bb)))))
(br 156
(br 134
(pk 5 13 0xf9e9e26f5c627652e3bb3bc980f19d12db7e68bb825760084cc8668e7f)
(br 99
(pk 7 23 0xbb164a40f18efc63c918eee73471d92cc67fea078d15d355f7f8edd5cab4ca4457c2634529778b6d9ecd5317d8567b4ee86d649fb5dd9466a62209755760e97c464e2bb8bc73cf4b2ee961cde45221f536557c649c42e67157d9)
(pk 9 35 0xc2213344c649b1ea787c73f344c14de6514cd9c9129e5eff08cd0f8a7df9a72620484718f65133190f3fd472e6e2caa66f47a208e5710f9fc8e4e0af954c768d42564f37ba87d67b53dc7aa4dce78f459099c1c4d37f6ff2ca922b15c7c71593ff6f904937e7cbb5fa7ef2a9e4783ce7c9c9a71e7c77d515d34ae35a2d0af6e8acbc05ea8d53c45718cc340498d0d138be32ca008268f7239bf11c3adb9a0adc4784919bc7669df23b139c412eaad1c56ff429eb401089bdfd1dbde774f62d5b8ca6ee257af94c635a2f08a6ddc01f47a8c9fab73aa4e13e5e4f621ff55f69c2f23ec8cecf64bad85ae86812d913cb0b24eec8a21db2d4481ee77f8c955de426769c3e32936f99c2ff7bac2f5dd846457e2134732b0dd84c9c3684cb6cca4439d71d569a7f18c6d6caa6f45a9b0b90ff2d1998269a3e64ffb0b657723ccbf0b2a124247c8d77a2657fdd9a72eeddc49c8f69c3ebb2b06e69107d1e64c2cab24d17a9)))
(br 120
(pk 8 28 0x31ad7bb9d1ac76caed1682b52ec1db7dead26c26f1ed11103c51c9af35cec7b65ba63d052e1f4e6345ad9af9616c8b6d445ce366f35e9aeebc630ecc75f946b93b289b08120787adad5766f53524611a91f9e84ef70e27727363e94930c19387eec1f2d977be2eeb89877ed295314c1224919fd696dbc5666c13df91ecd78de2973b37d795e46c9bbbaca5c427c3f2138244dd77587b64a0227025ceb551a822f9489b1d87286c8cb16876feb9bcf4fb4dc5609c3b93f9dece31c5abca5cfcbbfbb9d1a2693be9183fb1ada65abd635eee765ab85945b6a3ad73767a40ceee3a1bb703f3481ea252d381cfc093f8fa6372b55ed90b3299)
(br 96
(pk 9 27 0x2d899e826097116dc673c69f3d5f463c975955b2e21d6d8ec27f39452312e660fa84094f66f753fcb21a8f31f480149bead7489d6cbbdf98a08b5d28d9dd615c6ebd384c2666ae21075f964c92fd6a35dea6c60b4bcf0145ba72bd7888166347a5e504e5b2a3c1622a42d2cc8ebf6c959b36a5ae325d24aec219bac988daa14a186636df10d8ad56ac9eb545a6374c12b288e21938deb769c8259605237557ad0e5d1e02d88c49d89e5ab1eab2ce486d48120cd8ab88d2ce6855f96ee2d2e3431f16bf97e2b47ba409318156aea22ca47c26f8eaa484398cc2f5de4c3626cf39779190969e9f55e331481514167a048f9c5fc9711eb446055ec2265715c72ffbd734e74cb652937e3d5ed975b095e4dc48c4402cc77739e547ad12e464746add64f75b0994988b8b656a86bf61fd7f7)
(pk 8 32 0x19e3d8d11fabbd1ef9326dc7ede938f67a67c16ef5b7496f5f1dbaabc3686772e1327a1a7e5d04a5780815d517f6cc90a7eb96bdea5f934da246f584d6e4e404a4ad9623d491d8159eaf5a0084eb7137aad86eeb45bfa8adf7bba4fa0041c66b747c25e5d8814f8fea3b5e5e8a08393d8013eb06afba56e967e47b4f29d7addd5679883a59116baab8cb7922705b1df39445bfd919)))))))
(br 197
(br 126
(pk 9 36 0x14f9a29fe0cb8b98a896791c7216090d6fce7ee5f8bc0b3f06eeae6e7de30bc4da47099feae53556cb1e75cf46a4a677a963293e6b7b85e1f4b73a6f7abc0b454791cf7df37cdfaf7a6fcb23e6f760f7c61794f4dc751c73455fd62ef99cdec139b88caff1c26b9536782473767da4a19c6ae7fc66ef558fd2cc488c2a2d9525921f0f6bb3d0bc865acb1e92b9abd188e1babc447df5b7d0453b28939f3a58f6ac52fec708a3057c1f3b2889c91c3730bedb2eb434b50b9d6f0ca59bc16664b23f0a7a79d434fa8b2d3eeb7f89a094d1243bb208bc894bcf13e437faee3f3164a4b1e454178e894c568f19bdd9dce5351b483333be1f11eff19a7de5a4547b9c4cb5de83348f0763d3fcc273d5dcfb7fb65d67b51e94224b8a21c7a08cf1527c6c95da87b38d10644f1ac662ccfa59420df28a581c2178d544b44bc891f1fe378f076c0d29ff9e78e68374787ded702a5b48f41f3226f754ad3d0c3bde312466593ec3e9a8f37f3e1d3f0669d794ad7671ae9f0e887c63d0a9baeef6badfe473eddfcdc9b)
(br 135
(pk 8 27 0x7ed8f3c632d055580ec67631e4a094919bcfe9bd7edf55a08143e2a5735215f5b215f2da83ef79a89a2592ff208f88964eb8590af4fe3d051af96681cadd80585a20a9332da8ec0e3a5db3bc6267a3d3b235a3682071b633f997ac27326f18fe41d5a6fa223e7058bc7aea6f7b50d2baec4c3644c298bd7c8cc7e197f059bffaf71501ecf05830b59fbceae47a5a53de35d9ef946b7b48e329bbeb48078d7bd49079c0b3de254cc2a2f4a799fd20fb9daac191f310ec99e8ab3dd5339cbe5dea28c676b98c167532c247292fccc3f878a7bc059a03cf5a7857bcd633fbfda5db29eb5da7ab2fc668c3a7c339d8853b7a9a1791)
(br 63
(br 114
(br 180
(pk 6 14 0x2b988a83857de8a393799d8e22a42b67a30e9de1ccce7253f9de7e5b8a94cb08d5c7e82c73f88f1e96431b5a3fa8ce514748edf118722fc88988e41cd99)
(pk 9 29 0x6f0062a128912f4791871bdd494fb2398d56e70ffbdbef198a0b988a66cf0e0dc0be6fe3b0c915c865182cc6e6a56fe39ae2735cc8ce1d12c736395247ee79c6155581cc88bbdd5ce77f334ea413c2c791f6a42bfbaa1b6f08c0949d86e0800b9e38fe22cf46fa08b999ecf9687c556eab2947b9c191f849558ab25d42d34c20e1936c955b64731e43e681d6fec5137040925b2cb3e0032f1c72e61d1936ab135153434521c328663e798f14bf3fa1a37fd3fb6a638cef97e37045232349049cc76f8539b7d4c1dde32574b39cb312ea8ad9e738a07ea39516f3fd29051f3e7799ec6298f26915fb9dc5d54d0f0974d0b10dfc5f0446e333f8fca40757ea9b9b20e7476e74132071c9d2a15c3cb1ee647e674bc70aee5bc9a0e7cabdb91e8cf90d9c83a2b98fc97c55d6a8ae4e21cd0041946b7733bc38891ee457ab10d048d6b0d04fdd8eab4d435044e6c3a52e1dcd0544de3beb0a4d0b2e624de47754863b413fa29879ba88ea4890e46974b01))
(pk 8 30 0x468901bf3a623f7f4761f6f898156e6f7bbe5d4c1afc4e0b37e510dd4c96acb4d8509f543285825dd28cd31652ba390a31a691e6c8c76826f26a93adf8d59688b8f5d6ef92398ed523c7cbf2a967ffd8531b47fd8e5ce6a5ad04535ee822696d3c2baadf64825925c4f94d2dc8efdd4475ba1a6f8f679fb2ddc4a20573a3ba919d389d9354ae35a519248f653522bfa363b55b7c656ecaea904372729328f602789d4d50d4334ec52ca252655a26b731029fc4e353f797ab947645251eab785a535c0ba2b8c4d7f6a2d1a8339534b4c686daa3f23a4915ff6009a74d7d))
(br 54
(br 180
(pk 7 22 0x1b3173b0c294a3d3b86eea90a03e240eae4b33738ac57b532a32631f92ec7cb52ad92ddf24e03931790afd8d888758aac374eef9a2517f1fb26272bba990719bdd537511d8ebf6575a0bdd486c93fb3c07be4dedf5ba9b464b58945fb65eeb190287d5d2e9472130e2bec957f2b72d79a94cee70861d48578e461191379fbea11d9a221dd88dfc43969f)
(pk 9 30 0x14dc91b7cdec915a1e1f2b965c89f024da482cccc6907e259eff6514f793455feef75848a5fe4777b7eec7f9b961991d588652164da511b119c74723a2cb383a6d12bb7519cb79bc959fae668d19c5e1aded51154615d2897bc61cf4461952178de388f178a465c90dfc4f8be46055da9799344bbb5b99dc4c1cdded26ebf36052695faceac19d87378a5c5d535ce179d02ccf8e47a33f88e3abb99f3799835aa1a961f1395df27cd9edcc7615f45a1f2e5fbd1e1d179bd4cb70b468c4c8e5fc738ec65ba3444ae8f6c9e98b29f41d5a57ea6f5a8f447a6b76b90f15e022b3bd0fd70e4d395213ec9ce3eecfe0c68f4dfde9cded929a231650b269895f8874c6640eb9a233cd13378cb29fc5e130cf287d365867ada251266f1b19310cbf91e2f39e54b39994c43948a8cc28576e51df1cb9a2aeea253343a27a614b7f5d283baea8a61e6ca9a655a962bf54e3f2715b9bd64f26218bd56e70ccdee68ac1e388e21f1362bda89bcc3bb0d39dd91465257540f23b3c0a7db9d83115def837cdfc73533a9ba4aeaa2cbc38cae497067d9c6aca6fe6f293078e1b22374f829bb0e8f9f))
(br 45
(pk 9 24 0x3947bad6e96bb136503986979a4a405afde47b29941559bdce5d8ad19cdfd7e218e4e91911bd4ce56e5abf735dd971c1adc8bae7d760b4b1da0871add08307298883c31e87965fecf071ad188e4a2325e1107ce31b1c874391e8c6d9ccde32981d9c766f3c79504f90cd045e8cd39a7272394bbc0a22e262ca747a857cf30273a5262055a826f21bac4595cc3e00875955c5267b92ecf7986e243a8e221d6f6381c52ef3a6637bddfc0e3a737f3d4eeeaa34f8ce7ca3731949c6473793624a6fe823f925f42d0ee70384e2f1949c2a311fec46fe559101d9cd96e7fcbc46e4368e42a89fb47e63dc0f299595cf56e8c7e074311bf8ce6c43721dad0ea3b2f2dc3b0e728a43bb11ee77c07a8a4a46bb65ef96c8ae1dbeea9fc7e47e69f35)
(pk 9 29 0x55ddd8978d6e7e6f94b3bccc3e2a07a23f7b9bca58f39a0bdc64d9fd8e42933f444d184edc65bb2715deebb23221d0dccb2c272a3f0f8020aa5dda8a3caeb4517ce55dc7e36bf0f66f6c8de4e878b6dc445e16ab8b49dc85d198ab9a0918ec0f45ee7f1fad594477d6103e1e598e7346c93fa92df1315111b4b1dc78c51edf4b7547e27135a81c26e57eae07ab03d1277e04ce288dcd96ab4b744c128a363bd06e73e1c8c3b623642c13df1c82fe653e7339cee6f468cd05a7afdce2aab215197ebb7228b9221cc2991768efe1a9f9fd2979dd97a5b9d7eb7379cd183e9a968bb273537f02cfea3824dbb27722113b4f847a50ecd05a58c8ec5445565dd0a2769d440a134d5bb2fe67f4ed1a1a910ad19134a4b25e9d9586ac380be696bb52bf8551e8a45a49348f9935690a7e1f931f6d443bb05b9b3d882379c9d15a253e597fa999c16575dd45cc4c0a8d5d9ccfdc5971d4bc663))))))
(br 77
(br 143
(br 114
(pk 9 26 0x27b15351b13ad42a9ecebdd4da1892b63553b259ee973fb6e42bd06efe69c854f67e34e76895d0d1ae4f6359650f17c6ac93fa8a9318fff627b1d516567bbd6c167a63f91889cf7f9e21d75712bb2f0dc89e7a8e09cac35474d289c898beef44a933df4feb38576e1d0b288fb34a84dae475b33a94f439fc121495c4e8f5291c6ab7ae1a83dba89b2f4c5c68c088e73e5ab7727aed8e094798c16e3be132943b350f4797185c290a56478a97c366aa2473f61da575d923d37882b34522fc5678d7084e573f0fdfc360edf63bf97434ae3f0ded9a72682cd73f17e150d1abea9e6b8a615c5b24ef7671f934e857a470d43af7a9696fb382c7a367edd33c4d47d244bd846a635a4fd9286d9cb282264793b93c55cd2166d8999cfef45f2d87238f775dc0a9af)
(pk 8 26 0x239495c36cbd253db28d1f8a880be6ecae74a94749a542aa7be74e74c925d934a7ae35de940bfb0566adbe5d543476575de3467236ed5246e23f5a7574b8b2976b58589fb0f9ea4775fec0acbe968994a553062a2533be4fb65ef71b5dbadd2df60c4f01455dd1ebb529889bdd97ae34ee47f51de2655a1b82453f2346b741be23a86a08570fa6a77e2823add7c96ab1814636e2f8fda735faa3454013e6d40747be6dcf59ef716e5058bec2052373971d2ef88fc7cddc12ecbb7bd4d7572eeeead5f42662377298ebc57651d6f597a9688151e27155a9a994c1872d4e86b5e7f7accb248fc6edd946e302ba43e362a9a74a8ad576af4702d744dd31d909ef95e6e8a8d8e816091b6e2785))
(br 155
(pk 9 32 0x3a96b252d343e2a22b72248151a4652ab18c6c98c6c4624f550d7c8b49c3b7d1a94d53f6005771f65fbae9dd262ab0fc2bdffa119aabc76d42613b71b5786e16f57582d8588a9ee5b65e07bddd667be2b0c7a9d49cd2fed45213af7b82c0b9aa5cbfc193dad45bd2631b75e53a838c98288cf8b6093178faabd4b98c08aadd1c756246ab8dbb0edee274697e55f50299d5f0a5aa5c8e5355979190a89344fe898efbf60d6dd28eb3dbf6eb19c9c6208cfe55abd49c2ae32311a7b0d5496ff20d7ad106e6cb30eb94c6056fa359781e4c4e46b7116787577755fd13b109dd8c7a57193d8c5cd24626fdad28954b0815aa3ee3a9d4729a50f689f872ceb560dcfbadf2b71d1a8630493168ecb0de52032528a3099ef94775e451d3f1128c68bc52acf85e3709cc1a95badad5ab2f42a1a572fd6c3f1aafd4f508e6fc678e4a69fbe1da26515318a7cd22515b88b11d41376293a80a46dd4a33fed8378e8c097eb7136dd154fab04e53c6e409fb4299faa9755b06bb52b92ec6fdc7b9dea4e8d98a1abb55bda297b54f4f62a881f19e39291ca784cc8a7f79eecb259036c55f697ea40b5e9f)
(br 125
(pk 8 22 0x89226fdeebac7a0bf1a8ad4eb474d2bd77692d7152b1c374caadc57e63bc6e97a7f8a9694f8dc2b1e47b38ce7e39f6719cd23c2cea8d5ee47191da88151e9aeb33d7b90cc1b6753c641617aed690e374bc66235b72bd696781e5ac73d961ff77ae3ffc6b4d3e51bbc47fb7488dd0b34f44d75dc295f36d292a1ecf03c8e277c8c98d846c565ae259114f95e7e1ba53dedcf1e3db)
(br 83
(pk 4 13 0x13972275c4aeb565ebb5791dd26241b75b)
(br 123
(pk 6 23 0xad4f712bbdcdbc632f740f3d4faec8ebf750db926a08cdeecbc8eea1d52bb5a3397438c2b46e95b31)
(br 191
(pk 8 35 0x23d769fa2f9f59e6cd7ff3ec5d2c91558d436554bda782d1a079543e635d8982f1e931ba267a748ebc5229332687e9ac569f31a342f1984ff18f69e262fc51baae3b231aad5c901452923dbacbd76353d5a14dfa2919ed2844d3d1cb3882ca556b552a5b291f48e4854636e9297f13e7a579d295dcdd2d7146b2a2c1214531e005d57f4fa1fa7c0a5aca3dbb154d5052d4bd452b9c72bc8d695ddd5ee7247c2e390567182276254bbc6cbdd2bbef)
(br 151
(pk 0 0 0x0)
(br 169
(pk 1 0 0x14f)
(br 141
(pk 6 21 0x33d43ae544aaab7c871a0aed6a5a2a8d7bc578c215d265fd7ba952e29b3a9f9f6198bd25)
(pk 9 32 0x1772ee51723f4d6ebddfd288fbe4c65775411720b5a40f02cfcc6ea8ccae1f7fc7a589f5ae92ef941b964994588c2e48ef94798c3ee95dcc9448fc4a20fcf6889f5a573ab6437447e85221bab7a4366432c404baaf97f49c4ff1b627cf814934fb92a9e8644c8eea3f7fa89eb75946b8bee4f63c721612f44f1fb37f23a99b19d4d453f9f4b3a4d0991fadd827d1e3d3feafedb1025138a8bb136a1436b7fd4589e4f0af5e0a13683d12b0602fbad594b5c51a09c48b71235131d5117512f555821a7db19df81e5a8d7165150d964fd420c4ba6a24558466b487c4bc0f69e62355da14aa7b15d64a14a7d5672bbba595c576713a76190da8b8c4a4a3f518144a4f6c18718edd222e7c5e17f35c8ff4d728315d20b702dd650fbd1cac8be392a1bab3fd1c0f08a3cf5d20b7fb5c3eca652518932c8f1927b0e3f735cc6c453c98e4ec853a45e7c55af3eadf8cea357cbfd604c6d70f897baaf71f94814fa2a7d8d93d936bd1e1c653c6ea3c4bd1274af96e7d2514abcc51a35552d7a5fcb63a4526c35117129ea47b6f6831db37ee17d5474642f0fc5151339a5))))))))))
(br 227
(br 125
(br 126
(pk 7 33 0x2bd065dbbb6165e271942bbcb2a6c19aad2eb7b4aa9b8fcb4ce0b52a89f2de9a5b8f1f7d23a8ae275bc6b66f33954b44dd29a6c369b87629bd447e85817c4ce3d9abb0e9853f1ee4266f33bc6ca96e9c732457a7edbe44e9a52f15d8e5d6caf4fb512285937a44fc79f2de47ad1ff3)
(pk 9 32 0x14e971a8f30739ad495d652adf119c89136a1963ad9f9bc453af1816fc0e723a6f4702b632da7c16c711cf0125b4a27c6f8809ea809111f99ce3cc758f14e20701285e6b6274f91d6abf29488294aa2dfcf81c5e1b29ee2624f93d8adee55478fc776e23baeec2a32cf6bbbc161b555da58111bf3e1c9ed6c636f0126f17816ce1bed9cfb96533e3998e74a4291dde2bdf8ebac4fb92642db9ce0ad4de65179956888c7f79621729caad86d8fc823b23baca94d6cde22ca2604a58a89e3cb6476211a26a2d52b88bec2b51aaec0e31ad4dca0b1916cb1c9119c162f1f9c4a81d4ac7a467a1e96b6b4560893d5178ec0a4fe9d9aab4c4977740901f718691913ebb6403f3cce55227a25e31d9e8ab4b930fc27fe9a8bfd3d13dd7e53e6e258fcb26753155bd25fdd8af6aeb3784d768e27cd7b6d9531d4dd6aeb37aee08a69f5b4782cf798d3e5ab0d4650f159de667d99c0a0b5b85af))
(br 173
(br 189
(pk 7 24 0xde89b02633e3a895a4a7f3e25ef774889378d0752dfecc9e2b11190cb1865543f537414958a9d03d691759e25ec95b37b9ea228f16efcfc8d39f0e2ed313489b13ebbfe8236dfdd906e9b40fb867b03ce992d3c0f44b9097f48cf0e89176c085d1bb489f13fd5489667b6f2c0e5e14f74d50e64b9295a45be7c1ee9a5c3f1b8418dc07c94392b670cbf874a4376c7f8e63c1)
(br 126
(pk 8 30 0x188dbda32178aef4ea7e1f94e9e5bc18dc37ee17f9f44c57682c66249ed9796e972dc4abb2db79fc4dd2b4954ce23fa87ca7c2f2d478259aa855daa20b3acbdee33949b33546e6e40817762efd6bb66f72073d5c4a4cebb4fe105aee3dd70ebf9aeb4c4392b7ba25e92a899dcfbdad73f930af3c1bcf47d2d306f3a9fc719c3a897fbd63f8c3f1949533e3644929e26673fb1de37baee087aeaf913158d99cd5d2b4b8948cf368698aeecae27a274a1b0d7aff886db6bb79697fc79b28f3f1ff95686acb1a267cfc2f9822cf7b5af6cfec73394cb)
(pk 9 31 0x14a15bda8f46b65253de61393e7ebf1ed59bcce15b1a3d2d12f743f52aeee39f6cde32103cda7a24de6d690de5ea5c049d03cce43c87e78c874fd6a575ddee89294ad6903c394e0f3e5b07530240f23afd1a1dcb0a158090389aee3752e3af773012568f41e7c0eaaa642bd3391e7e6f61d70011543fb6e3cc44de671b4f65b2d83cd2d5a93ed9531b7ca16ec5da367b4ad3d0f64a246419c252e78bf89d7307cdee1c8913ec6d9ef2c967e112a6a072a8abcfc60884e74d56d045e29e7329e9f27b529af1a17bf8278f309313e5576ca323617e3874266a8f191d86a8f31bfccef951e66f5d88151715a5fd05a3cb577d57714f8d23c8854d85ee4d3dee2ef9f1b52a10625e1bf1873c6aa722d6732d2e6f7509dfca78e6385f128f5c46f9f48549a0727f095d2d1e2bae593fe94d72e84c6cd44de6fe536f6387f6c8d1520265fe3b1ab90ac57d70b0ba3f7587a9)))
(br 101
(pk 8 26 0x1351494b6bc554fc485ea5dc9ea2894a7a35c5d6f594cb1ea519b1ca453de1931dedb9d652dd174374b65a8815771d9644ef93ec7e1917b2a358371b64d23e88ce9f7113e647b255b899fc8fa97f76c1b74fe6347be41d4ddba9f29216d47f2967a302a35c412d3f6c8ca615c4ffd4852a4dd68368faf0bca54a2b4437a7fbc75478e1bca27ccf964b197348ba6312f29fae2ccb4afa28d71654944cfe2a3a6623cefb98f6f4cca2727c7b5eef318a8151e1b2b06d5e9ff70da8ad3f9f627cfc27cecd1ef4a2949f2abb9b6e42baabdbca5d914c6ad4364ff12dbdd1f3)
(br 89
(pk 8 28 0x327e53d3eb6f93ab12d6513713a7453440e0d1275e21b6f78c69e1ce875b666af52ee04ba1b381331d4f629736c96718ba895b5215f34cd9c9a19e05c96a93e8f13968999e80a1ec2e051e3395139a0bc9f46b888d13299db2c227130fe885e8f2d352171ba6f442c499e94672bdea31c934b7897a87bdd03c563f195b44f13e51622ae95a9691898ad1a9a526f65e64285e1364a7c2ac6e944b2aec5266516729d28ce396c6c6646178399d5fee3dd92469f5dc66e27336ea529a889e6f56c2f19e7)
(br 41
(pk 9 26 0x7ac718f6e1fe94f5c8ff5e74443f87464f65a68ca6a4193ccd6c7a813893b2a149f06eaeb54cfbda88313f04a812339a4e93d94ae24bf970e1d19ebd8e2a1d36b765778d48c1c815be62339c418d5deb63374a278fec7f740ddcd9ee6988369eeb3fb651a46a644f7bac711b938f279959cde23978a41b4f6fe5e9bdd128cc8ee21b845029a2386e07abc672e825235c497f2e3a1c55a30dccec71f9ce5e44f2c093dfba216250dd8f121bcb6ee60ebdf219dea7b15a699a438c8ef732f5dff970ff1c478d1de60f5c6ef8e0f6746c38c8e22fd83f27f022043f199ba7d318f75df2d38c9e3fc41b2512c703a7cc97746b291274327f3867330e8ce32785e6caf0e272f10637a7b7b4cd21b7f71230674d481fa45799f542badd1d34de4fb8ad4cea26ea0472abcbc3344f739341c374dbd1d15f3a5c3f86b097fbb4d9e0ef4f766bdc47a7c2cde05aa8f51b28743de38ab1247cb0ad588f7a634d52eeb1e826d88e0eeb523d32075b330eadcdfce5d)
(pk 9 28 0xe962a0b194d374fecf47bda409346a371c897d7948ff8e8928db78ca6aa6f1d5fd18ddbb738e20511d5d4a298515853d53765ea4b8dda8873bd9c85466e94c8fd61d19b78e4755e929b2ba3b893e53a28d2db914f6690d72f4d05fd207ef0cd49bc8c33361107d43c94dd5a99d0211d344f3bce05d5605e326a9514941e69f6ee4f12f18db3745274b65d0ab97b4e04d8e59cbb477e3810e17669199c6d76bd11f38179d11975fe971d5c9e25e8d7b49eca7a8ac0837ef0e1d72466f374fe1beb0e46e467f7b5d686ba436b40e8e07aec6f8d0ceddd4e07aa07ca1ba6b17fbe9825e8d0eeb050aca6665a4751478d8be6f27b375ed23b63977a2785da333557873791bc615fb4af9a151781c8f2533913cdd4081c6f2f738c9e238dd4f98c0a8f233ecde3acbc37ce1393e0b7f3af48d3b19babb5a239fed4af2a1b74cd0e9ba4dd1c368111fac4e5eeeb65df50eb78149bd51d5ba63749bdf615da89fafe043f9bab4af3fa7c47ca057b9cf1227e68740b442a9d47aeeed2bdbd1a529ead8d68935168672e9af73fa7ca847cbd623a6a977bdb88e8fe25146b28d6f744da9742ac765eb788303a69ff3))))))
(br 242
(br 126
(br 145
(pk 8 35 0x32eb8d4fd1adf29ba89ea1a748ebb8fb0dd0d69d943dab904a5debb5152bdded19df8e73ccf5a7d2bffc6feba62967208bc3e396bbfe3c83347fb3d95a747bde09cdb09f32c4327e2ecb69f12fa662bba6b9c3e449929e596e2e90674d3ba20d9791364f475844ca5605256533bc639f6f114798a24c9543da2d7ff1faa6534a191f088bcb57a47334c4f194d4787ccf2ccf3908ec8ebe43a9f52ea2a55b65fc4b61bc18a23c6488753e17b896fc65a2622a9990cf8ca74aff3e5bdc822672c27428ca959e6fe90c8f96d54ce9bbe308cfb74af1955ed7c88e56e733a4a9f3e94d48d7b7be3f7bc4ff135e69e3538f0f912a17fcb5577e92d1f98f3)
(pk 9 25 0x9f1c94a2519d109cfcb54a9657db1c8dd565b623febe0947888ae5fd8e3d71e60dce50bb64d53e7bd1469685eca5b3dea6fcd32f0b09c275c66a5765194dbb8ea7e2e9ffcc4e1793f1e2ba144d34162e87ded29779f59e8b2c8fc77483f195298a4a9a858af189f8f579137d84f4641696895058e27c5028129190599cfa9a1f132c8ba892ba5b658ee682e9679cf8affac06a746456d3ded1769b9c7a30e371b4ee90bd0d657582c451fae5ab2c3e75ddd2fe14c41ab15a23931cdccd3650a7d65ec7294b2d3ed6abdd3ba1a9af94782d3e0a76efcab5e26d456385e8d44ac19f6cb048eec618687b60d5d97abd374ee85c5327854929f216cf67daedd61784e0bf655e9b91a145785dd652c341744a3be60cfdf5738c9cc653e27cea342f07b467fe532cbb8cb632bb434fb45f91be2f468f968fb25d795e2f46bac16f))
(br 114
(br 135
(pk 8 28 0x9ba9654c567d86e13bfff466a21d524d2ec13ad6767f7aa0ec1b52b8f48877b21d0fffd75545f3059e7a2a8c364d534b934824615cd2cb38c8babb1dfb88f83037a6477c96a259e2af74d7221f446396277545f2cb648e0bb6297d34b381f729c41f7826d7890ddde0b293f00f5b0f6b8d1267337caec4efe8eb067af7556523dcee772eefc0a1989e69351d4438753512cf1fad4ae44a3df47a0b59f43d8c5913413506a0f0fcc5547b5d35ed1fd7acef7239def7323de6bb1132c5d7c98a98fd46d91eef0b3ddcd83e716bfa05099d87df)
(br 63
(br 180
(pk 7 20 0x1b32530a274151751069a5a3754fe2944f309870cac8fc2fa25be1ae3fbd9e6115c5209ef1e47456fbf6b5492542a9b8d7f25117d159e0e3f61b620545718c8cd6d0b86e19f94927d754574720bf96b1)
(pk 9 27 0x16a852a5b8f4d43c8c7d64cb038edbe62f973a08fcfec703e491ad90838a44e7199529120e52f15a50a8cc78331ef95b078944467159cbe62a1e428ab642c42eb82d0f9a139342eb382c658e46ca450e74a22712e48264e64d284e6a1e0b7ca3eee8331f6a15ea84cb79a7e21bee7f42a25347eb55f2009eeb9d4a6796a487800b3cac16892cb191e004b50d1bd5dae4b86a3cceb739779f60edf655706ff282c1a7715d69461720ff447058e83902536cb5c7a7fd8b48f577d3e400a3c550d1f95c9c8f192ba25be75960cab8739bf8ae8f157372469a13a3e8c284dcd1298c597eb09de0e74a4e71e1131c5229498d1f9264e79c589844e543a1acacd3de58377fa5295bfd511b983b7ca6df6bcf8b6c669e59f4b25747934a82cbbb6a47ec8be639caeeb64c9be821d72e64b461d0e3fa648cec1d8f44a589d0f4d521544da9cdfc299a7ea30a0645fa6566714989597542b12f9e7f4b4d1ae94ca8f35c1cb25f23dfacf3dd630ecd0dcb34e968950d2a2bbf88fd7b8c965c734fff701))
(br 45
(pk 8 28 0x73b1cea8a08853afda9b4fe47711fa6f30ae74ded93ec4ed38e323c2c0f0918db039f5cc7417e995a32979cb9adb4eca634b4d0eb9870d59c8f0b5818094a0b3d5b23193ec1c7f6e2b81d97b9df2b54105fb91c65562bb78df8e7b8aa32d5fc0f3459b6730ec572ea88c1e5876dc2a13cd4b5b3f521c9d379139feaed0d7cbaaf75255bb2f05a5989026f1f8178ebf73bbd4b8ce6c724504feb60ec77fa47b3baaf91146661d3ddc83b9a8ada1af9df)
(pk 9 25 0x1d964b7baadfa2a924852b9392e1739f54b426967e757f1fb443d15c285d15e2d17ec33b2f73f9659e3f5de10ab09562af5ee3f4515a885ec7f915ed874641bb111f9864d94c8866e4efa4854ba23ef88fd529cb288bf6c96ff1e7d3656674c99c56654fe8913144e93ad9134a214d89b8b643752bf686cd7540b1a9f8763b2c6ce144aeaad43a0604663d2c5ac3794850d9d9106e8a8e452179ab85437bb0ec9dce99c6736e61ca51d02ed4fe894d5aa963f02baa2703dd80215d1ea3cf2f0767e9646ea9d5d5214ed3b86e276c99c8f727ed3490a7267a5214013a307fb7f5f216b1923c34963bc43a460b4b190eb7addd545770429c7c2baa22475587b65436d4b5cbc3fc794bcca315de67135b070ce59a75a1b9a4dca591fa1e268cc2a09021edc09f483fb0dc008d512be545c57686e1f7b3da9))))
(br 120
(pk 7 22 0x9a5a7b138da948e5bbd1da2ad89ecfc1fa7b0e5a93227ad613191e47a7ba20ead9a3d528cbbd6ea6b60e5b964927e46eb42ad4fac263e90668dd223942495b344c3da1ea6b56ca14fe47d109b194d13f2479387b2d1e7e326ba244e3f19616c8bea263b66b8ab2bad0af90d232b50f9198c6aa21ebca2af63b65c4fae90b)
(br 96
(pk 7 20 0x309367aef94fe8782cf4d7e9017aecf9613a9588bba1e358dbff5cd7c2273501187a58cbf1f35c8557fd8a633265944b3c1696b8df4e2854690122547df910a4d71ad444264e7f7b9a8bb9d89dcd1e2b0dc97774c40f6a23c539bd0cfbbc3c4cce808974787dfe2af913cd29bfad)
(pk 9 32 0xfccaa4c49ecfe99153ec6ccfbf3a82b644e1d6f14fdf4123c7e9a6fe55588c9c880ea556720575114714fb702c656aa6bfa07ca0515418d2fcbf1151d05be055fa9e0b074a7fec8d16793728aaee62d94b6303e586910155d1a7f63adce934a9166e23c8ef9951b99446e5fb11d9960945bc52074711410dc764d23263d43d9bd54b1851f44c29ae6a6a43e2bb184daedf3788ff9fc559e97fb04d34ae1f47a254b3cc4c60512a5bab248a71e2a574b27b13bb85244afb34a0bbdaa3369f5caf94c672ab3f8fc3ef921588aad401188852b8be3285d6a1b87b7575cc797a4570890ba348e8afc224e514694b3c3e32bf9dca20a5dca98ffd4b2d7e5b30a6a1fbeac6b27913d56f9492c19187cde3135156c90a45beb54b18f2d7857268fd2ba72c87c1c4cb72723cd6943fd2cb7c98b28fc66af5a6523d6f109df2e25a308cabe57d)))))
(br 32
(br 114
(br 125
(pk 9 38 0x51239ce250d07361b83eae0b714b5a84f3c8982411c60e384917aae753c47b490aa20a1d3b4787554d95139fed0a7b8dc77c652f0d9914f0e8a23c782d2e98e5e9899273e8b4ae2fea3c16967b8e429f945f2628f4d1942585923f14f1bdb0e51ec773a4e353cb440aba095c50d52e82b6b51d871be4f71d87538dd53fa4e84a7b0bc9a3b13a1aea8fded3d5b78d1e55b7037a573e7ab6f1a4a078edd51388953d5c8aec1b3219e213ef0dc7a0b9c3b8e070b0bb2c3244aab6662ba591c7e73089d1fa5a251dadad5061483d55d812a26a451ead89d0fcf2debb1c3ac4590f6809f686bc66706a8e69498f47c679a5bbb2931e0b0e9fa5b74b647ff4b5ef5a4b5722c8dcc2b79e5b0e347fb96cba44cd289526f38dd5a42ca3ed26a24a7b394d834d05aec0bf71549f33aabb1d87af)
(br 143
(pk 8 22 0x1c451853e55c5702fbac0877a73a86baa1aa995db2e253caaef470d6d82a16a567183d2f054ec042a1af391c8df4522a7d9a42b89fb576e8a442b75e902057bb4e1d8f31944a84ed4fa23db0acdc226b0c552f65e7bda8d512ea871913d8e827a41b7fd3fa52fba6bf847374d697417a80a1ef7059c54f3258c0b520e07cbccf2930b7629931e165bac965316113a3ed94c193e2454f5fc8915455a4dd33b8ade696e521d0e3d3502546d4d9a716bd05ad98cfc7a3d853f76c3b1e4723dfc3b34fe9fbaa1d2dc48fcfe6a2bb062b8deecb494da8f45d0e4ee517a3f3baf)
(br 155
(pk 8 18 0x16b371139c67cc3eed3baa5778c2bd1717541215e291a9e436dc395723a6e2975a2b728e9d762bc2a5a6d2e4f60ddd514fb5afd386e53e975760cd3a8cd14a097a4f64d9dc36fb0d6bcb279f91bdc0a453d1aff47dda9ee6229e6e14e83e4ed2e664088df69dca36cab7a7d1775e8aea370a614eec18d96aad6aeae50cd8c3b3452851b961d5791fb8d3a97cb3cc6ab3f3b)
(pk 9 34 0xafa789db252112ead44c22e4fe3f73d85ec77f4d99a0cebc516f14d7adc671533102f71196512726ea5326cafea0cf2cdcd19d6f5614f53f2db13b298572317aa67a5baa8956eb6473ef8bbc63b3ccd4bd183739e7caa53f7453695245f22c4993817d3e4fcc21c655779f61ea23b1cf53ab18dd1be25a1f14ccd931e31e795e1dd62132a1313dc7a255ed7f7738895a5ee2a523f78dcf7171c7ddb8271e2cdde2acf23f8163a30728936d71ad1eca63a6c70e312e2a1b4791649556e62474a5798ea5d4442c19012dd725509a30cfb88d88f4fc474acf05b9cba0e70c050f9a39037e26cbf52feb1c0b6f752dde8f4a4774725d1cc52142f5795d8e3f53272775f9f67a442a3352f52a3673a0da88fdd51385e629b8df4bdb3fa7cac09544b91ef556a227756db9cfe1fd9ed7a63b51494f4da68669ace0d5e9fd797ea63aa4a662263f753fc4a5bc19251d4b60df2a6b551f7183b6ebde379baea5b3f3f8cdeef1c52d8ee3b896cf47e629b6e1463d2d837bb1e99f6297f0c8bd491668787d4aef5b67b24f51c1))))
(br 126
(pk 8 24 0x21a528e75e57bd3037fb75d322c96c8de1b9309cb19e35a2277e3788a3215b312845891ecbc8d76260dd1f89371f36668aeeb67f483f6cdb65ea1a914a795c4c9f48cce2262ea1e9fb463ca2d90bdc56a9fb4a393fc891a948eeaf91fe787b14647c570b38cd3a31217288fc50d4782d76f93a8fa69d7d2712711e34ea7fcc6536af4129885ea61bf91fa5aec4eb4220de68e6e32e31f57971ab8e41bbd1b2a933284e45bca51b5b0f8d5955e6f71a2c711cafcdf20bc3737ba597aedf2b77c7a6f196fbdcd39bc5e3a7dbacaec182f2705e3b942bd1e675f9469d789a7730dd6c1)
(br 120
(pk 8 23 0x1f228a3048d96dbd6e8786d8cca45ee1b9a3acef3a328a2db52c9efae23b1a825c8352304bf85a399aa2a50bf1e35048c951f82c1304ae3961f41c76b44d045adeb622ca132d4613f11a9949ba7a23aa752d761dd759f3c4333b3e4d4129ec7a0de8b7dee8f80b644ba1eb4cd28f7bac456a4d722df91935c549c671388a59f94c7ec7a31af2ed8fd9db7c4c653b87b1abe544a36a850e7385d790a27e9)
(pk 9 29 0x8f0eabc8e204123bca7d854891b0d0fbfa51d3a587f34d769d8ef70fa0a589afc4edfb8d6e1323d5f44dee64355d2c7682d93edfd02f509a75d6271de57d7cc280e7a42b7f2932ff4e6f8f82d6d2caf4b44a0eeabac47279a5c654b27f4964f04bdc9bf2653bbb2ec7fc7d1612b919f15d361a69e0ba486b7adca37e678f99659aebb69ee3157cb8fec517bf5fd8edbe22b647abae32c8ab3f4eb76c82c65d205712eca2097493ad52cbb62cac61383709aba255aa1aea88e08eccbee1afc9f256eca798a8daa11e7544af754ed767cbe857a74e52e7b029881c8d927a1bb7daeafb52b317626ab4d5f8d8ab7f4eca46b70294ad43b7d04b89f37189c5f1f95d68c4debf75977f2ea054116da9f3c4e22719f395fb17c645aae653529e3f00457149efd2575a137f2ed88ae6a0092794b8d5e147c9d53f812a7ad29478ac5f19611aac9eb8c3eb7214b40926230118f12fdc5d4ff224df2a3c8c5aca1683825979f135f9fcd398cd9d378145769f2f3f699f26a902b7cde8e6bbf686b4f0a3ac7b02b7d67b3ed9791d7185adfe47abbe4d442be4d571b1214e7e69ff3e88c457bbd9a5))))
(br 125
(pk 8 18 0x2dd4ae904696890b7e132709dbcd396be5d7765b82652d37a95371d471ea88b706ffe642b06f9b510abbcaf94d31d79cff13a466496bc8165758cb88122d273bd1c9b99d5e851d9a7c8b74f445e395b0edba6e57b383772a5d0438d605832abc6273a6c32b714c1adc97c43864f41d5f6a29e4453c9babca791ffa1b812a26a0d6d55e9a04baa475171e69f1b87b29eca739d7ca6e57e9d978f51c7231bbdd84fc47e1cc2a7c8f1b37c10fc743af19b1a9be889fc732944d43ef699669bcb5fe413fe6dd)
(br 173
(br 101
(pk 6 19 0x27cfcce7f78c7ed3e6c5c6f481536f32960c4e73b50fd6a3437c4eadf9e371f71d5d85e33)
(br 143
(pk 7 16 0x75c18fcb534365abb6e977495bc4f9d72a3983ff11e3453faa27c9c4dea074f89c86ade23d1f87dc48e6f42ef74d29b4de9bbfcb4d9fbcb4457238390a6eddc573f269d93dd2e059eda9fd7144ad3baa868edd4b56ee3f15e9)
(pk 9 26 0x12f227a25eea257160ce4f3a44dbfd4e3420c0f468dd27dbb1e216e37a7edbc7a9ec8f53a5c6e8d99d0207b38c6619953a9a856251d83ad77b6686d4dbaa412fd51a2a630bccb90333a3766b5cf51a46b185ebb72aa393f9bd2d1286e9f48a467604331baa64a1127d7e2b8fc03ca4fe89577626e37f92ee85febaab8fa8c49ce952e6ec94b46eb29b08990ec5e3a66e3b428d436dd727ec76a5dbd12db26944a27ebb0bc4e3651ab2db631812d39e988b45e1f15295df4b2f1d0db2f205ed27dd51a62de1f977ea52ffa5c1afabf81fdb1bb2aacdfd529b38a6d4524caa8979f0d86eba8ddfef4de9291c5ddc991573e854b44a3bf181c7d40f8c91fa82452cdcdad9a78d098bdf25dd765a2719be597ff4e04890a27ee03fda1346a6b8b244ebb0bc0499b929a1e60e688a91cbdd6d25205ed291b114f62bb289d2d128af489f6b83596b43ef913ec61db527b5fba44e748bd1a7e1a968ae9f27b2906f8325d2b8d586652f15f86735443385621c1d3dea1d6f0e35dd762d6e9c56b1a29ca39178fc85e9c7)))
(br 143
(pk 8 25 0x1c7e1f397279f6e95dccb6abac54af65ff086be688f5bafeb4ef7ea5b5a409b1a9bd760ef90dc7ea71904ed3ba2565e9f4d105ea7752f97f65abd503b7a83fb299fbad451a9a0a7549d6a0ae9faf44aea8fdee1bb2f748af57ea7028831da0a94547e377726ad2e37d89f0eeb3e50b6a3747f1b831e8ae7e2774b9c4d771b0dad4691edc27dea6ad948f5ba3749f1aedd574ee6cff0e3dea8f4bb9b892effa83c47d9ea3)
(br 155
(br 89
(pk 7 18 0x16aefe5944f96e9c4e1d29a23d3eab8bbb285e40c29a9a744a71570bc74ccea3ba1994db9c7a433b528be43e27cd5ed3eaeca34a2a5a528c462d57cdc18a457268d3fe6aee274b5a9fb5ac19f9f269ca7a6e3a9f13e6a751abec53d8c57e2e95285e8d26e54eef6d2e1bf7)
(pk 9 26 0x11c850b3bb6272a25aab0fa6a9f2d9c8280b3b9d5c4fa677dbdacbc7133224a979768920f16626a23bd9ca416970cc77426a71fbb065faac9797e44976c7bbe5c6ed451866f7514d16ffb90cd4b8d58852fd474cccbd1aa957ed0cc27352d2efe5eecaa227e68e4144659bda9dc64f883014674482f0294b82f977689334ee27bcbc327c41866cd25799cb8663ba220d12ea85d2c2f5b5f99a77334824cbf3ca79495ef5edb022d3bcd4fc88329ee9293665fee9add931b2a86a8927dbdd2ec894130a82538fc837a246ba89b5ee82935cbdc7e34e743b7e9ec7d8e9d415c48ccc005021b4de93f97525f93e40d784e23ab937294f231d46886aba7c35cbc27eb09f88c6e43abb60dd68d71552efe45f9ad10d4a7b2f3629e5df4ebb0024f62b9a94694e98d42bee9734ea24752ebb715ab2f9dc53de34d1d75ba4eba2f472265dfedf23f029126c40f55791b063a3bbc08374d2af2f5c4927b7bbfd))
(br 179
(pk 9 28 0x3bb1e19a5c3654c70eeaffbce7d8dee9ae5a262a2d51cb31bf88e34166399cfee28d7a5291cb47e633741685deeb1d95eebf3d3dd8e6ca5edcc760c7778129c67033b8cf6a5d48272652e1bb89bdd529e477be52d6e338b3d94b5b8d5ca5f911f4e5f8c68e47a329789e8447756a6f11c44deaf17d104f0a6117bf623e9d2cc657acf7655b37a9c77669d5e2a8939111f919f319bc85f974ad48fb669ecf604aeebb13e4ee24696cfd76a55a05f5eea754081e7f9113b886674a4e051835478f445a4f9a72619cb2d9cb19764f6a86dc48d4bb1f28b775c71927b7ed76e9657f489e22178ffdcec572fc9eda6e468f60cb6de233a23a515c2cc6e7b3e9ea7c465427d1da96d69fb755f91d10f7a96ff89f192d5a8eb062bf2153d1bef09faf0e9b5229138d17e8f1cfebaf113737943a853fa4fdc3315dbc1)
(pk 8 30 0x4f81e3f7f8397a35e32ab06e6cbb62cb6d27192dbc92f79544e13fd3542f379d13e6253d44dd37ba9306efc2f2a5fbf84db4da7efac7b12866ef1b5251c71bcddc1b8bdc536e0de2f27d7eb77abb1bf18333dd3e8973ef198efa6f3aa5c6f139b2d7acfebaebc1d479419a3e21dadd4f5f95e739df53a91b748fe90dc3b05a917e1c65bfd759497e2f78cfe8d654b5bbd8ea54b7113e8cc71fa6dbbde092ca5de3f3bd897e6c898e52bf19817de7f1c63d1b967)))))))))))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3.result
