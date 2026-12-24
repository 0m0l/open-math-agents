import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3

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

private def cellTable : Nat := 0x40019e0014d0003c80014400090f3bcd000dc3caf21e878cf4bc47a9e1800604000ca001a6779dd3beee4002a4edbb4781d980027c0032cebbad000448006ac00288e9ba4751d13aae84002ca000c2739cd39ee61d872e000db0008f800649c871ce4b8d00099800229c470e00095000d68007c400402001e66f9bd37ede40040a001f86e9b98007dc003e4dbb6c6e1b5376da4003d60003a6c9b1800169b06be000250001580007c00456002266a9a9356d440004cd3b4c6b1a535ad240008cd1b446b9a1366d01c067ce0b3c7099d38ace4001a6000be669998002940012600076659958002a19464ccbb2466191336c81ca63e000bd0007e8004498c62e0008e6298931ac440030e001a50008b30ac218660cc3b0500057800359805fe00195000438001cc0038cbdaf5000ea2f2bc17c5de0018e5d9752faba17e5ccc0ae5000b6800331705be001b5000178000016c5ae001fc5a9698007fc003dcb3acc5a1658001316458e00060589612dab0400244afabd000b92baae16e56e0007b000422b2ac4001d60005d000e98000cc00058a9aa50000e80008c00030a7a9c5414d2a2a615452e0005e529492aaa415651caba8d000bf80043c001f0a1a85000cd282a01444fca2a7c5693d2e29e18e4ee00149000772729c4001da00081000d826a9a4000c6001ec4c931800104003d097a5c4c12d8002092c4ac99a544d92926e944001660011b000b824a9212648e0009b000518002412047c90a3c4891d24e8e4002720016e469198003240027600053001068000f91444e000284491122a884003b60003c4390d21e8640038085a144590922e8411841e000f3000b520a824002bc81a04419012368040014e001d10001a1fa7e4003c07d9f50002a1f27c4001ec7b9ec3f8f58006a400320799e5000c18003a0f03bc789dc3d0ed80062400332000f5000331d2744003c600221001051ca724000260000a388e11c67040001200004378dd8008a0dc36c6f9b50010d800860d835e0022c358d51b26a40006e00014348d11a6680e633e002090010119a664003f60000d00112800858c831c6498c328c5196620ce30e001ce308c11ce600ea2fc7597d000ae8005e8bc2ec5e9743b0b980062c002785b96d000cf800764003c85996500034162580b42be001542b8ad16a56400172001622a8a98006fc003645394d0008514a52400194519442a0a1156500b827c7f93c4e89d80015c003ba00215000e41324c4000844b92c268951364a4000e049925000de122484001404791d000468003888c22c46915000688003c400396001df0002710a4208620e0007e2088110e400881fe000c70004c0fa3e07e1ec448f5000b4800424000f83b8ed000970ea3a0781ce00097000730e238400376001f5000e180084400034358d5000100d23406c19e00058198650da3206e18e001a2188618005606017c378bc1c85d0f22e4002b60016016859800734000d82b8ad000bc0aa2a4001bc298a4160518002d4001820006b000258000c40041e00206128498008704811c2588c130458006d84410c26885000d00822004e0fc2787d000a58005083c0ec1e874140390b61c4001aa000fb0005606a1a0360ce00185000ab062180320be00135000c605a1640016c158550004e8002a82809e0017c098250521202e08e000b10009b042104002ec0f83d00037800114003ae00038068190360c01c05e001ae058158006701404e001660481103a0840028e000c40380d8005d40017600075000e20120400a01c0580c0300501e0202200c1b80427001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x11004300000000000000000000000000000000, 0x68400c00000000000000000000000000000000) ∧
    ClosedState 279 (0x11000340000000000000000000000000000000, 0x68404c00000000000000000000000000000000) ∧
    ClosedState 279 (0x11000304000000000000000000000000000000, 0x68404c40000000000000000000000000000000) :=
⟨(br 172
(br 106
(br 145
(br 104
(pk 6 23 0x1c485c50e37b6b09130b52489bfe231f89b7f750187c52ae6bf78a7073078a9d20c96810b)
(br 97
(pk 6 21 0x25dad5e12abec0bfb4b3ec8c5ce08d3949ac8fe465cd1edddfd2ac3f97a4f4d9159bbed075c4ddf0c274962343df70536fa498e39f2b37713bece26a233eb3956cf3edfdecaecaf7)
(pk 9 33 0x9d619c4ae614d93c4eda6b029aadc46f01d2f91ae318fde9d711bd0e0da66bfeee6d57409bbe78e287266bb57a202e09be6b47bbd63502e26a9d2bb0875545791bfc9320aae0e3f16526e0db337cc5bbbdb0d9e031193d8389d235517f1493116175234df5ba05feafc1fcfac1c9e5735958cb287b2127311199554a4fb931fb3c834091a5793c41997186e7ae46a059eca87711ae9e712220585c73db83313582394b8f5cdf20dde469de039ecdf20dc6468df36131c4c8fc57906133f55319679be0d83f91a3f6522b7ddc238a30bec75959e323f235a865712ccdcb93fcf89ed59a65db289a471191bd332a9f4264f930861fec6fab99ef6b7959ae0989e4ca5c1782b7bb7740906cf19236fe9a09ef695b08c90caeca8b26ce2789e13f0d0e494bf7713c7451a36cd7a256add1e4ad9dc4c3fe619d309364f1bda33101dc66b13c98d62956e246a3c1fcaa35a1c8d07f959afb59e2bd9c5791bd17b15726da4a6af96388e24dcf26f08fd7f21e2babbcae03210bd680b35ba89c11ca2edab74e88d9dc6f68a433121e1d1ef0d02ca323f6b57f4b)))
(br 103
(pk 9 36 0xc32ee4b52e82e576e9acf641a1d845a6b9776de4a979f5476afcdcc0adf029e905e265d90f61a4b1737506811b9cac9e05ec8dcda9afa32bcddd5cf66bc99875a9a20d855426b2b5a9fdd543a1e24ee84dc611bfac814c2bbb5177552ec0cae7b278c82d16c899cd6563748a08a92dd64193c664c582b852f377b2626b20d2b3dbdcfd2bb2c7a514f8fd7fea3ac1466edbb95d866add27dbc13d895d35d4fa8ffb06fcafb31755bdd60a9d3db771534afe64a57e427b61a4ac93cae812bc833ecd4453e0bb32b1aac96a689a26e5f707a5bcac834d05a1e27a4ba89ad5c7d14c0b6a0a627d479902ee8e82db784dba3f0185798673dd355bcfa62670a05cb02a695cf60a3b226b7c836b4737de78036e855bc45d57a3ba5e3f26b3cce573dd7e6599d3ccfbfbdcb771c0146c5496fb67b3426eb2bba8fc44f40ab7aee189ad3d5bc4cd70a8f62e5dc3e155780cae0b053999cd4160a3d6fb2cf7848c43dbdd455376ecfa22b7b6bad776188cea54645dcfcdb2ef7f2569e7b9699c065733cf70709acf5dd965747b5a5fd959751e268ae03ca7d5bec98ba93c599dbb89af620dbb8c93cae527b67b5a673df1)
(br 89
(br 115
(pk 9 30 0xadd02959b0b44d0e4fe926138a5327f552dc8c493366d0c168332c0b073073ec53a7789552f2189f3cb77bf70511b8e3d4bb3c8587a667b88ce3bdf6aca1d33028b2145c26eb5887c2c48b8384eaa41a048ac2af18973348bf5e82b076eeeb2b4d6976d095ec6e8567a666b2bcaa4f2a4cc55579c65515a23a048fe627d71d71959ee2655566b075bcac970b98975cddda507ec439b65c7b13d4cd2b228d334bc772a933163ee790eb9fd35f7466eccf08ef8d3ac3d0e43515bbe32e3502137da29062dcdf2b0df330652befe2e01d2b754836d6145278f5332db07930c364c2f60bae271bda9360ad71ca6bbb9ecaac3c5188c45235593794ab1c72a290f4bd6ecdddc74ddfdcc1d2bc37899774277d988cbc5065281571764e11da2ccc46f766a04bb6a614362e46b8cbb0a05a2b374b4559e337f01536932b90d178336bdd157a5a71cf40075c8ddf02954cc0996a902990deaa5fd3c99b5591842b138e2a43dba99a2a4c9eb2e209b595e5995b3f5a11bed9e8d8bf2bd0e97cdf1c7ac166fb2510f2a37a1d2fb742b8d291c43afb78b0d56b25542294f2fe64bf954144c6ba1e33ad6415bad79592ec2b20ad577)
(br 119
(pk 8 43 0xb41d03305e4192d2b2ad5e6bcd937862a8d9ae0fa56c34de146ce37a78a0bd9a0ecd70c5f5eac9c5cfd12f587fda722804a46f0ba6bcd905e2a5784f83a360a95936ce619c52b5d8019bcd07660e37b512efe4ba33455273f8e889ff0c4e9d491e3567a0f8d392d866749a362af459abf83b146491c7071e9fd7582ed1531e8e886f7126eacb2999c497492c1df47107eece20acb23f906169377db4b387aefb4e5695cd54da3d2f4ff56715abc828d1183aaa4b13fe0e54ab5e80bc97a0bcabf44ef87c97bbbc46a718d9d6566b95ece350ec57a491b33be8f78e7d9538a959c53c714b9d393a7cc38213dfc9e645799c713fa624b24ddbd1cf)
(br 121
(pk 7 19 0x521cd91815872b1721ade47ae37d3c5f8158a7462d671dc52b0b62814c96f9995cc327f43ac83b5766924d4574f15d56cd195fede192d0fb5c27a98e32bddcb783ed72cc5a9a664b756d5fdc7192ba5683)
(pk 9 37 0xb0eb045a7d66a6540ac5a9ed04ede05e6919ad9d058f8260261646fb1bcc5d4bbadeb232d6a743f532bf280f0b170f43e4f35b3af14febd491f5496f421be5ae20ce140b0985355bc5a2fcaf2eee330c525d2782e74179a4519c5b888785d4b1c548d692e9c4bba29a93d9b3f8ddcbd471325484020877103bab8dd62cd6131e9a90c9609995fc16238a1b989dbc63a199c12924f5cd50efb30643898f4bbafed690c65167d6b628268b6f14abc531b24d092c7132c5c14b7dc4248b759fd2e4b6b51b5bfbe15674080c9fe74178ef7071160a54d533191774b1c59c536f2bdad27a5ec5d3af1cf30938642cc341c22ef7f62ecd46d0267177cf3fa436b8b4e383aacca3a8193c1dca5fd05f5bbae6ea11ba4f162abb83b3a3245278ced275959a2d4093c64ddbd711babd1fc1c3ef7c96bdcf1f59ea4cf290a2adc45a55c527b3d1e6381728744519fdd6dd8abc1c3e4f95855d76e94a0c0baddca38cd9970d6f33a5ef103e570755bdd2b570582b17219aca57f452593c831c47a5a326a9d14dbcce38ab89de2ab4af77))))
(br 75
(br 180
(pk 9 26 0x176bf9688b0c46eb6ee2af72684e4690dc6eb1f9be732ef07057d5b07451190f091ab7111fa75ad65a7d5fbdfa8dd195354b8d2fd721bad02ab27b8e3f3d24decc2a9bac9a27651e93dc6233dab80d9688aa6163f7541985ad450b32cf1aedf0de2243f75deefb3cab6e94909bb86756fe6ecb914c889535f2cf72af74736577ca502cb1131194bf5a2a65443ad8f02c529bbacf4bcfa3bbbe1d897076efe1451165b4632cf27374399a5df6f95e528da05de35c36f73490a2eb47dea9145487a4b7735dadcb32d592e2365c7968ddf5ebf017ad1bd56c339b773ea8addef767925df45190301bc2d6a059774a269415e9940ee346ddf20d2f40a7f3ea6abf71ce3d5a2b3c64f44d168ace9ec29aecf2cf56b596ca8d8863c925dc501b16c5037de45e39c76b5bf6588d3e5171add9fd4d777a933c2b2a24b2d04cbea8db5cad656e8590c4f86679092e817c664eaae6599fd42b153aef71c4e1452cf46d0416bf30dd5145a577b3bce3162d4392594ef2bc295d5f9edc7398d68b05f7136224f39c08b70ae7f1a2a3d2f3aaba05deca7f55fbdf7771)
(br 166
(pk 8 22 0x160b0ff064d1383f2e27a355f8ebcf26dd82dc7260fa0c2a1f5d9699e612b5fee854e898320c2cf6b787c9e4e8e7aadd75d1bb703e5462f64f268f487579af36278b4f64d6edeb774e8c73d1b8a02a687fdceac28a9d46c570710e8dbdc36971171dd55645c2ae05a483db75eb7ecf659362c2d8ab78a9b987f60918530ab93f5a09f0b5a61fb7ba04a57acf099067d111699)
(br 173
(pk 8 27 0xfe1b67aa6b780241d90b438f48723628e2fd2c8de1321aa62d8f4bf22dd954b216bb13955a87d07f5e9a8de8754ecb0a88d7072ceb4270b6fd83bacf63ee590c8a83ea9bb9f96ffb051951b05e1b884cb7dba74471623f438fa1d6eb29ec28f41783983d4c8338e716ee57352a93a4e71fbc27cb1eb075be132cf75fbee0817d6111f20c8675b3f2cb3531beae8710715f641439556ebdc2294da295d7bba754e2c33d850bdca558607f1f2aa7c861b07ca46f46c06814e95d83f79975f882175a60eeb27229ecae7a463d815c656f7)
(pk 9 30 0x164188baecf6df85250f6e2d2ddca9db8df38bf4cb2b12b71d985b3e5745c21189a4c55762d37c37b521b8c2d4f10b77eb30aa9bb9e9ecd72a654d4a44eddc8600b2d04460b7b1cede0582c9d5c267b07f62ee31cc5a9a20e10591e19562321934880300c7a9d8a1e8292ee8990f093cf6c320c1fe8ac0bb7e785bad09b6e27969ec6a7308e7caca2b3da5641bb15f2dad036541673186dc450e2df77959f5ad0b059cdd6820116e4e8abbca0b4310cf6460f93c44f6d70b257bba0815dd8aaf73cbb52e364453d858872b61019c6c8f70709cdf5b85250b32f71067108d4d955d38cd8d20d27940b9e3f02c0b072cc52884dc69f21c147e57228b5bb8c264f351e8e66b53483191c6de2d22e120a2d4c8b8399e32418de6a0ad1ea9b0a2f107640740b8c149eac5593965c48a64d7fb3534539f2ae09839c4fc5aeb35a14ab3f8b227c32df3a237889f70e6a5907ef7ac1622e1588d43bee09c19f914d3ad190facae9c2c8d7da06090f4384c7d8aa9b7e6faf415944d44e8f0a1fc2a87450980db4f599ed7e17bdc9a6a618503ea17c1209bfad21ca502418830db073d2281b41ab91b1))))
(br 82
(br 123
(pk 7 32 0x1d525834e15d5970296ceaefc292e50e17e50a25005a179d522e769c260316dbf05dde3f4cd862fc65021f25aaf6bf412b54a9b1c6fbd954ffa4b16a92a62c169238ecc87375c4bb9be9b65d908d958887160a4b290998b4823dbd62b9fb7f05b6a78667c5911172b)
(br 121
(pk 7 22 0x1538a0db6b771bd7f2d09d2c7f489f664aeea7ddbc7d1aaddd258657152e63dbfb84b7b09f88a2db26f8fc646f099fd11e512e4e22ea23eb35a914c9734888c8aa8bb666bdfc77750a6b4af2bee9d678b387c4965c243caf369589e2a7b2bdba9d30cb72bf2bc5baae15672749e863f47dad71)
(pk 9 27 0x71428a325dcaad9967adf669055fc0a46a9a1e6182cb2554f85b7771429d2933cd8ee2ee0b715bdd438b485baab9b074fe4ddfc8775afed198f65f4d193e75715cc538388c58afad7fdd13fcdb0f06cfa3ba48465e85d95fd47655a741747ca66cce4d9877bbb8dddc42d0efb11053736d354abbfa1c2540626ca98b292116fd1eee1141952189d5fa569e1bc1d99c1b0b2666fba90f54c9e550e32eb4acfea6c465241abf60eae2ad2c0fa1ec377cae9b292a6bcb9aef10e876210d88789f0757e6ba785ac1e363f524b24b234d7e2b4d89c9ef452b0ecfe168bf4ac4e230e9ad141465c40ec2760e378b4e2a3b1f46d5f9ae9e27e18c869f172915eae37d9293d9d36f1b703626c7d83a5319053896eae492af5c579fc9f3a4fe4f7525a28ca56aaf638c0805ddd722ab87c3a21d30cfe4ff865907f6b07970fb64251bd53191f82dc5f60bb31f66d8793f2964173da4b6fd02e9c15a1caa12accb84d95fa8a0b033540b7f2caa63f7d8cbac85babfa798e3eb753a525cda48a959c44e4f4da36f638b6aa69998924bbade38c509953c29b27bac2d272abedd57f1fbb)))
(br 61
(br 157
(pk 3 3 0x2a6c1d76eb)
(br 173
(pk 8 31 0x155c50efb5e9f47ebfb5add77ca471b792c05d971a8725e514565149756df9ac44cbd65585643d3ecf30c9b6beee1f2a8d7515eefd507f3c8de59c5643c84d6df9f5b5a178deeb4be2cc3ba676b43783b317583651214fb755dc461827e596afb05dfca80fb883f84aa9b7e0343bec7e225135a2b7eece27d2bca82f090c1db2ea5e9d33b5a870195c17ba15ef559d77a4dfdafe8a4b139188ab79533a044ecb679ac44069f5fc4ceb2badebb9de2addc1cddd839e82d060b3888c28fa38baeecc20e887eb9490957df3eb88f4d4a9af3e6fefe5dfda751b20cd7c1c873eb389b1c75ca80cce9d3560ecf5fe2bc423550c32b56ae0a4b7b)
(pk 9 33 0x23635c9cd4bd8a5794916360fefb35c5bd91add6ee817788cb79567813d735836dd4e8decf4091258cbd74ea19158388c2d053a52f131dee0db7767a040dad08bae4178ee37a06ec299e6e9ab3c1dd59cc35cf7849cd68b453ea4c8d359ae45838aa05340a8333c733d3bc4e39b7e4b60eeb07f37e15140a26412340914a8f57717775a29911577125ed7f32c1893eba288d237b33885771549e109cbb99177cf09f7708d06164b806707ae6940eebbecb0914db9eba9757a97aac92ca6921e8167dd917bd904c9773a5799c274b0a112edec461f151cd361582ddd9e164192ec8ab7d4be8af74bd36541735b07111a72895a57a1ca5c5693c3136c1a4abf10ee9d66f3bd047c733ad1415bd88b86642a7b4388a090dba1fcb0673d9c499535a5e9d3d95eef450aeb90f7726cd7b2227b498b374bbd70a6782c0b898415367a3761ca24b1450e7308c887a4ebb65bbe439904c2e6b05b88fd65149b1e950c85e799e2a8407adda1396f7b35112a956e20335fac3a27f47b7bd7e6d231f82356df1c72a04269c5363d5fdee8bb4d4aa2bbb8a42f0724fecda8357)))
(br 198
(pk 0 0 0x0)
(br 204
(pk 0 0 0x0)
(br 157
(pk 2 1 0x32d5f07)
(br 102
(pk 3 2 0x156aa4651)
(br 166
(pk 9 32 0x1262107f55b5b0583933b2dd2ac74b2d69fb5f899d919f65bbd5c531cb257e1fc3625f561d06db99aedd4092caed6a5e7eba733e0918d75b90c8d1d5d79316d925b7473196b4fd40de9765dc7b9b152bf29152ee3d0a61032df264b3080d8593b8d64d65de6f5a292ecc706cfa13c9eb8a9048fec0abd2bc9657e3a2a23ea4989c964d9775bccf169d1546cc7bb0ea137731ddf4ea666b7511c09ad25fb84dd7dd3741fd6e5dc5496ebd60567a0c05150b6fcc728aca0b770ea7f4d115bcfa03559ecb46b709900cf6c5c64962a8167e0e610ad5ab85a037aeddda34995d3446419ed83a78471ef369a2a42bb49b82f056ab6e80d5f87ac192c23b7720cd67b011f5e66cf3aa2c6b40c08e1455bb906163d2277305aee679930aad5c2761c1c09906973f5058b94b7735ad50b219ec64b53c236b9462ed1731a7758a33fa568758393c816e93cc3159ed52287f11451bed2f65b548c67f5957858393df4b25af71f)
(pk 7 26 0x35ecb3c9637a1ccf55c108cfd8bbecbb8dfcd854f9acca05c323f9083b61ec5d576f03e8791329c636456a552f13837d921bb1670c1b78bbcaa009441da5e2183846199506420a0eca25774ab6ee0ec3a2ae65adf5f82d9f839aecf2ad7ae26a0eb5e6d5fbc4d7c1c1d0fbc55d1b057b))))))))))))
(br 98
(br 115
(br 126
(br 180
(pk 7 21 0xdf6b8529cd79d823bcedc46764e4427e711ffac0ff23cbac8c3ba25460acfd739453693291d5138a37214ae11b24db88dcfadcf2e5d148e0ad70c5354c7ee7458be7f2476ab7e639fd5fdee13bdd156e4310cb504647e870f8df3e4f)
(pk 9 28 0x287f02ace50a2e795bac5a0f9382a740a9ff0cc34743c9fd6502df88a4c4e7b7105cc3f9facb3f84a38a9dbf73b24b4f3615596c9c2f2ff43fa2a9cf1a38e20bd51643f915dd125c4af295daea398875373f80fe4dd1caa1d9fcdf2a373b7e00dd110fc904bd527f73b7f648fe63c5e1c7c4646f2ccae7c63a6cb1b644e628257511c22e5951cdf754ae0a272bc3fb9d264bb9d9e9395c8e0314fc62f1868e5386b1179582969dbf4d95dd66d93e511593fd99705f39d6c2a23bec1714a3c8e599f6a59a3b0d1d1caee26aeb3db9c4465f61f7f8b53c1ac3fd1dd62223b0e89071fcfd2b8a874b4efb73a4efef726c14a70744e7125361ee74d828a7816db2b9edda2ec2621752f9fa711121a073b335379ef124c44167f0cd2287ffe1831b7f3359dbaa87411fafec28177d87bec14e2c96a895b0afef6d453a04bf8f9ab7226d14e386549599a44d64ac584a6dfd9849cc4b90abf937924db8ee3ae0fbdd3cc92579d84e3afb3138abd5871b264abb3b7b9fa65e718416dd26469543b04d7bf8cec3fb7ef773a4c0dcfd1ebf))
(br 111
(pk 8 28 0x26733c2ef05d6e6b718e25aea8c9061321e3f71ad9863b6d14e2eacd85438b2616fb8a2b34645a57b664184f8e6122fb116666b71b5d6e3784caafb00f047ee71f1ce63ae9fd3c06d3c3a82fb6cc6f4ccbd0ab920c651487dfc0543ffc35185d77550ee34cc647e8a22b63f816ade69b0e93c63dfc6f6a4bb0c4ba8ad75cbcdc6875927954871f8287f05842dc4eaaf5a8dbc6d6999868373d1cdbdd10e7e6b7187dc56dd6d90459366f20e78c84d6e71a1e2b35b30593fec33ceff5fcdd0fe8edaeb5e9d3a8936617a5f26e5d7f7f8502910de62e35bbfc26cd73afe236577)
(br 91
(pk 8 29 0x7b6693626e3533351904d777d9ae9b2b977194edfc65e395c66044ebfbc4abae7eb0cd4d616932346f27fcafb4cd534e95cc4bbdc8b9cdb704e775c8890fdbc766bd16e92f955320b138e630271afd64875e6325dc6bcbee261b7369bdde14c33f20c232b02d6e20d3c8789f2586ab2e6dbb61049c2a0587a66131f8e24b84f0428fd53bb25f5fedd9238add5e4df987c7168d0f09c7ec95bc9a7c27b20b4f05de720c0ff2b2a84e160af30fae47e628120c26d4bfb5d1cc9194665deed56497714fa059a6392fae824afecfada7d9875cc720efe35613f4e895b5d1d86a7)
(pk 8 39 0x13616df2b87d6ee34a29984ddf68c0b0eafc740bb47e650ee683bb6f5ee83b2b10e77933d8dd17b30dd163bfe1dc148926829e41e3147da7b20d2b09add636c964fabd2ee931f54556223f2728e6159eb3ac5b52a9b56e974ccbb80eb3ce25d36dbd62741619928ff63eb7eb20fed720dceda4daf5562216fe335b6cc529cbf9bedd138895526a9ba759626b4f8f6590d63b976cc3639679c976e697cdb82788eedd2aa0802511d74577ae6693f9bdaa650ed7e0ebe83f561764f75c12eec9c75d2e1f45da13cf8bb638367ea7d2eb2557d87d2b8108897c921eda5f3f517945b445ca97ceee72ee097bae410fe00aac4a31c22b9279eec87c3bfe037eec3de21f68ba6d8febd2352e7e8c79fdd52ed735592e2731d560a97d0e43d37937f375febb9d2d))))
(br 119
(pk 9 26 0x5fc2a2cddc557f6db93ed4e7f90fc275e79d76f18487d924fee29d6c293087f58a974f9acaae36cc645bd50502c5ce0a29516b24ae67710cfb259716db354765406d9887dc8712adb4f7fa577628e51cade80fedde8e5746d9e1f605e5cffcced40bff67a098a7c5a53bc495abb6b5a6738d7e5da8e671c73c9c1d2c9be1d3111716b2526afcd4653e5524bee289cae032fea74ac150675458f2245ebbb9f57f5ed9257f620c0d049321d7f2a37a0bec670855c4c21f2d0a8b75a0aa7f43c746214cf056114ec2064e2e6bd799f5ad4bc3a036db354891c1585b3415fd4769fc3a56ec1fb7a559e3798b6c57a9c2bad5da5e291d6a14e9594926e57a4b6b45a1d5dd7e6180e04c2930759a49b75e9062fe3f15ae4b377959bbb8b5a0a2dc93352b29ffc52d74fab)
(br 117
(pk 8 28 0x3ac2aef01beb7733b68fb8378b8dee6b07e7caafb4e98c52b9b51b538dfea3f2ee958280a1b0df1f1c70aebef0b4ebe9274760fc3e54ae6746cc1a569e40775e266aefaa77a492e03654770beb0546d536498f7a1833ecba4caab2379899ebf0154fb9067ccedb486c901de293ddcf30ea9dc45219a4f3f1bd87954e859889fe2a3b57e8d94e0502f98a8de9d525d14adff4a72493fbba1e2a93854e3bc7aa9594e37d90a856efac4f2aabb882b646b7f1c7774ac14a78a38de80e7f3696e5949951172dc929453e6778b740a9278ab85588d5ae294e3f4aca50636e179b8cbb98b9dd57a7d248a82ade0b4afaffc4ace22c3ef7b9)
(br 145
(pk 5 22 0x184cec36b4ae937546f416e954644ee7350eaad15f67d019733aff)
(br 107
(pk 8 27 0x2adb84ef6a5507c9cea7e9f3109cc94bac8208f2b5784e3a9ddc3e6693b88e28f4f0d5c253941fcf73984d5c6cf27ae56e323f22388cb757702bb5d57f279ad5a5d6e13dad06d94a8fa0bacc5f66ee32e2e767bbe270bb789f755fd9e82553573b8ca8de431f8c948889d2b7da0dc76135affbbb8d2b219771bcdf751f8c906e73501bad9d85a056f33d7ef12afdcb9ff)
(br 118
(pk 8 28 0x58e2b7c392c2593610516ac2f36eb875b327cb85b746c5367fa4baee0ef4e6b6c2f11591745eff045c2f39fefd39c7cfebaa3c2d1f5817b9cc7196fc292a4dbbb428b1db31bcd6dfa2dc8fd8f2a304a2efe4be525ce2430d888c85ed31d2f1c67f610ab1053687f9c288a327b497129faf74bcdd638471c4de6ababfc6aba8c8592526c24fbf9731e73bfa13c50ef58e24f05f3cac6a313fdbfe85e93385e5a28a58c722e8f4ac3acb6409b7e95d96b47edb81b51036d531cb3ce3798afe276a35f6985d66aa66ef7bb6d7f3e8b1af6fcf1af369d3fa97b8c7e32f37b92502ef0e8554b6dd6e26b53cc277b8b3d7f7daee3eb2b3dd61fb88f9fe7d46cfe9a93d36ef4e874bbdc91b6beec1)
(br 185
(pk 3 3 0x2ad6f3263dad)
(br 94
(pk 3 5 0x30d1e9d67afe4af77)
(br 104
(pk 5 19 0x19ab9456b471bd78a7502496d90677c7afec25cb3ce3aec9654acce1f)
(br 50
(pk 4 14 0x19ae26ae3aac2dadb9b2ea32dabfadeff)
(br 133
(pk 6 20 0x14bfd1e7fd927afe626b22c3994580a2c558bb7e70b4640caa73b8d29479aca2bf987653fd41644b782fd9159c79c5668c80c96ef8885bff3c0a7e552b)
(br 102
(pk 5 11 0x1de2d0561ed657f9fe91dde0d93f7729354795)
(pk 9 35 0x4dbfe85d4390f07c6f2a82b5ac3f30b2e524251dddf1c6adf6bf80d025a336e6759e6a39f774f61197fade614db3c01e0221e164dccce3936111eb4ba7c5ae2037c6315dc969e25fadb32ab9c3a627e21ed417f63ac36a9a663e89b664f38f9e165532b525a4d9db778a05a79d629adfcb2eb4ba7dceddd7a1d8f20899c8e9f77c64fb36d7823f05660dc56f5c91fdc6220b78464442c3f6fd33597a26abbe16c3dc680b8eee87259ae1f8a2ceb8587c7ecf5ea2ae4678ac0ff8e3282b7ed7d9684766e7187ab535d9e82438b6dbf9df61af43a4b2fe5a14cd076cbab9c141d82009e6d438d96aeb47126c58fc3ebb8e7d69772a63e523f4f074b21fdddb327f97445325dbe4de05e115fcd632fb051170e9a8dc5170965dccc391c9ed6c7d58b943c6239d2e073be2d5eb5d735f6852fed6b7a7c17642d323f0145e1328fb5a5dffc7d355ad30d8e354c3db9d8ea67ed297992995f017541d86cab1283e75cd1d1f43e2d559c59de3f8e2e77d948290f1f7aaae7f2adad378eb9bb9071e3baed5ddb31476e29e1945bf9d64453578d5ab0e9373f9fd25dbed6a7c9edde3c5dd87fe076adaf795)))))))))))))
(br 118
(br 94
(pk 7 23 0x2be1557aec90e88d38e7dd8d92f1222b14e53fa1f0b5f462642d3e91bab679c75a32b1ca45188ad9297baa5cd1b07f093fbd618e15cec1d6f3fa4b2e66abfd1e080d1e0d81aae6cd8252033fb941b18fad47a56a3afe7d348eabf)
(br 206
(pk 6 25 0x121eae667a698b45dfebfb02f14bdcbc296a3e49cac5dded38175cd72d0b7e7cbdaf962a911c511d9e5dcc95364648f874bbaa62d3f5aed688b9730574e159b6ff447fba223ff380eacc7)
(br 198
(pk 5 18 0x1ec12ee8a63b4acd5aeba2dfa447ab7398e7f41b593e8c78f)
(br 104
(pk 6 23 0x25b57f0b452493d6179fd31db518763cd55e9aa4d92ab02e026390d5331d90112db643f0a14a8e911c3a228cfe8ee34e0fe639778084c120e791fd5)
(br 182
(pk 7 34 0x11fcda2c9e3d01ae58fecd02cfe6bed826db0bcfd1bc621b57e7733fa7d2eefb3ad2c2b839ac4465d46cd88de7f425d5a8bb9fe53a70975a13adcfe8c98f1e0dfd72b51d643d8511359774b8c82b27faeab79fb7f)
(br 80
(pk 6 23 0x8f2784c152b01b8ea178e9367a0db5a88a62cea3bfd1776b5fd408e23eab07db64d7face79ec8ad4697090ac8fe4191c67856d68165efebd)
(br 166
(pk 6 30 0x501cd6ff152593ddf317184adf9a848f63e433da77557d5f8db85776bb3c2cc2162265156f488e6482b5bec815b5a5abfd)
(pk 9 29 0x1b7af5180ca4c74513a4c2cc5d5f63a9ff283b2f0f8d8a647f48e7f4256178d516e2d5f21ba8860fe266e645df8573c647e1bc28fdfb75e536e5e626385256a21b68b4646f3591afb112ab3564bbcb849dcdad585e7f42cc70fe522e12eba2db4bcaa17ae328bd617977499d66f31cee795ad031a247d23825fd3f4c4db67a713aa9b3cdb3f99e6795614e82577074bbb667e848535b960fe3a24e8b4088e55d6fe83a061eb5ac249f989e558b87b360352abca0e8972e23f7daac3884471fbed3aab8084cdcdb5e6033d83f8a3092b47c91cd71d1ae549a75cf237ad2ad3bb6cb188f4b59b95de0e819725bf3caa33fe3ab97683aad334bb8f413959ecb04ebcbc0357c3bd609d6f1fb09c5b4f6f3af95a3ad7cfe83f84b6bbe8dbbcad79c045180c7cc75ce0a8e7580cfe98e02f4e263c4990d178c7d8acd79501193f52ecf1464bb730a4ad14c17d57583f83b3f92fb4dab23f0f9c63c1d22e759acbcb2f636f5b5a47f48e1457cfea362a030e84d5794af8fa8ec5195a97bedd7054763b19e41ab4575af45ac4770e88b640c45031f9774ace2ebea55c051e63a8eefc9))))))))
(br 104
(br 170
(br 156
(pk 8 23 0x25d64866f9889a16157f1be0bfe05852a130c74d3f0b72dd4c931d7a39dbc135be28ef0a4d4bba7712de97258fdd57a8770bc2dde2a832022acaff20c3f855decbcf39c8365570e29a77851a58b3c248d09f6ccd139bc4dbf9affea995d1eeacba4bf72028a9990d9e131bdc75fd9a4b117fba8fc14f427a0cc57af73469a26dc92c7ec1dcf4702ee4e25be8e51fa8fd1426418e39e47ab91e7167e581fd14e22d57d861d417397b92d51f)
(pk 9 40 0x877f9c5609a9cb01906ac2a43a68b32c41ef1665f1a676498636f70fb8831cae1c1c098054e0dee25a41cf259d49a1651cde6a84a369efff72e31bd3af36d9498ebb348d71bfd3ac5c314d744013f4611d3788ad3502269a7091efaf01659aa49202efc9679c7cad69af57043dc52274d3b98b14d9ec957cd56558d5cc24ed39fa8bc0183862027f72b1d8018f33a5c2af46241274185b140af707f6498ef7333942f1f98ed3e6b03fb0c13495514b794d918ab9147ca38b50653b5134ef7f9375d9661955584af4832389d2e0d9075a45e00dba3c834720b1d99f9c05d0b4d2d5965d68d9a810980d842d52c70b702f0b602056a9fa1f47a5f5c52542a92ea098a18e8f7b4f3635a0c6ad5b2c45626cb4060b926125cd1950b4728e31f0de9b4d6ea8a133551ee9d6424fd41d686aaf592cb0a1663dbc2d73b251e22cb6b57a1351c73294f35b9e26a9caf7f))
(br 90
(pk 8 28 0x1307f5b854129acf0b75614984a0b6389b64e7c1c26e153966ac02107645a6b018a8cea36d09ad59714009f9966382aac7f6c8c74d71028e25c8b0984ad467e8def1f75d1310a2635344d1d13fcfc96389967b1fc4dab3c72c71808a57701906177809530f73aaf0c7f55e095f956a73f5744cbf1151a9f8b40109564e2da2e70120d1f2e23ccf7108bc5cb2ee9596fd73c54b070b1ae2ffcc3bd1d5355fe5dc1bb2dac36d80a41a5645ffe85a691e5ea6dc8af6d0ff51e21debaae58e20c4d9599e0b865dd726f18b3453fe5ddb6da7a3695dff048d4ac96a9a3d9eeae7f7eb)
(pk 9 29 0x112fe4e6d7108b8ecb8daeaa472baff2e2aa5b354c41804aa126a98f1e31c59fd0dabd195cd925dcc77529c147f1fce93352884d524f5ca29abc57f0afafd061d649535fc5baa08a68a5aba947b78e63d07c3b01756f452a703f8d4b4bd4d658765616845c838f2894d581edbb83eb5ff9c04c4ad73e78feb0b005261d289a8905b2c5ae3640fedae72aaa691cfe9a4c763fabf49848f49a520d88acb9af4d5d6ad24473fa9b2eeafae8b0d013075cc73d7e61e59fd31dd5c90e884c10ab5bf2e0203cf00c56a5e6d469a712de2c7f4062d7b9aa66ad9d7e26e0e6d4f63bc5d5090e8875921f820feb889d6f75146a3ed6395c0b86eabc5921f0ec1090e8aff41591728e811e9fd9b679d663954d4a234e00869c4836c92b94ea3c040a4d1ed583982d0e0ac4764ff4fd37cc4b5d63f5b9ac45d5472b8cb0729f6f3af7dcce35adedaea27111cc538a4882b5bc836d321384cd4b41d031be67a9db4737551dc42d8209e79f)))
(br 100
(br 126
(br 178
(pk 8 37 0x203ae5486cd2bba9ae9992487a1dc6934527a5c87de99c05bf34a049243c1db3de66b43a5d260b8b49ea46fed83a4f15e3d9a9378e59d49d86267c689c6597fd5b98cb80b6d1db88ce47aa75f6d93d0e4325ae4065713bbfedce456a2e638c7d933cae0343b6cd6ef6d419bf31221693d6f7b90c968238371eae735439ac45727e3109f6a68c7fcef3d8a28745ee75ba69a92c3ea730da8c4482f3734389e87577fb9cd4c82256b9cdf4da9ddf6d96f0e6b338bf258cb2e8d7de11591f1ee3ce72d2bbacac19959ec2207c9dbfb7218c8fd86b2da5a6f)
(br 186
(pk 8 36 0x7e5935fa8ff29242d65c56ed9bcdc66a550e6b64bbef11c5349e45eb20feda5461c7ac047e6ac4205c76990c5c4b5ce752bfd8affe57c80ed36e1bfdd52352eea15c24b0b1901851aee234e8713a5d264f66bcc96322d3ae17b01487bbe49357da0395aeb94992c6b197f9ee5d23ed8ae620b7f1c457c235ebebfb6bfdec4d468c8fc9e931692ebf3cce2da2bf6e57752349693191be02031fbffbc799a179c6aec5de0fef16d809aead25b0daa5c871d70568b8585d2bdd4647e4f614eb254775f2dce3959adb018aeb9ff38a68d6792d87ee4b9862d35b8d5935278fcaa0c15bf84fb49acf73984599ad42ad55920db63e2bf4d77b837984cd761873127bfc2cd5d40657ef6323f5fc8d25b9c3ea7)
(pk 9 25 0x3bd1a1bca802df98854b4a71105725de34571c4e434cddeafde6e25bce2ea2729c5b0e0b4a84c86afc062729c91d5ee47b95985e62d11ff25933049c4de0acb714c177885445ce3de07f6baa7e6ddfbfc963bdc6e4834ac7b38a9e5c007ef1fc200b7e0a4b5c9d4a9de5a337f25c97b9e77bbee3c1bd5c1bec950b62ef7dacb66ba859853377cd655e20962e22d39677e0fef7757fc396ed483259866d679513845fe9adb479b6a66a14419c59c4d10dc4b41535b885b9a20fa8042a4d1f17208edb354d023c392dd51e160333bfd4e38882f0929bc0643e5d1e6ac271dfec254c45a644cc0121b3cd59a25922df64a7d992c93e0c4d1685abd0133c512ecfc326b3445ca77547845cffeaab87cd45a8a7e06350f57d3654d37ec4d5ca4c33b4c4d6166f9a87d64aeea2de71c4e3b6d1b05f15822ae3a73d02f38fcc1214235f9aa6c9bfb38ead2c92edccd75cfb29c7d34718f7595e5)))
(br 166
(pk 9 26 0x24e2955b8e6d695c93cb1d5ecbbb8d13857bc7b3a72d6a84d1b15d858edf69725df6877e96445b32b4d64b752b8ca5f9c385e45fa70a4adf98ece393850b4ed50088aaed6e4c785548f49a15cf013c2ff7d84b6ae58394eb7a3e5cd6e799e3e46d5c7b935fe8028a166a8b65e3cc272ef2f6dba80d96ef5cdfe613d35d4e7b4e4bc7c54af044d0bacd40b9c4bd3583adeefb6c1593c4571b7fabe032b8ae7364802cf35258f57bee5b8b7bd8a24a45ee11325bf5114dee979ae14c76055be482b8515ac39a189a7e90caea73244a356a8862a135bb24c762c24a3080e9fe89b3c176f04f46538de43b231df3845d77548d1bc7321adc49fa3dd92d0f6fd738285254bcc762348b89c9ef7da6b4c9359a90df72ebfd095ce22edaf78bc1f7392c7a2b75a615dc06da0997757c864f01ba91a4b61f77fb3ca7152bc123)
(br 176
(pk 8 26 0x17fa0a47f308ac501dfe94e39b2c16a464230a0597ca279148b96ff4640fe15b36a83f4491b27dc8a4d22b08cfc0ee6a6ff5363dca0a91c3a56b25744bd2d7bcac6597979a17b3997ec168adea8965a4bd16cfabf41256c1c2d047e234e9b784837f8c42c2ade8a2c898582b24965a6681817a996870b4501a9cce4b92b5384989973eeafb3f515ae4fc11684765728083b7a037b02b5d92520523590b4f9ece616e67e6c541b2694b8fc147a05ff2b46182df94588cb5a9f1774bfd9959caae64135ade326907f946f7e8b4d9b11966bca7b5387e95cf93fd59e7)
(br 186
(pk 8 29 0x4d72163a8a5c44d2d73a02b99dcf28fb2abb8e3ee1c573399ae837f99671c9bf73e9872f2bc964bee44d3989b966a857fd5f5cc6d65b5d730eab4c0bca8d9691cfa6a802ba2daf69ce17c04ffafdd42bdc868dadc2c26419ad838fca7138b5ae9ab24be1258c8db5cf2d42f278ee60626dce53bddf6db01e57887cfa80a4723fa5f9e7501f789a5261cb0f93cb25b92074af25bcd7325e3eb2eaff4fbedaeafcf69cc98080c55ec755ccf4ca21ce3a1cd557e80b47b429ad9e32166265e71193af6ea5399e36d3429edc57333c0dfe05ef27ac8aeb44b9957)
(br 182
(pk 2 2 0xa596fb)
(br 101
(pk 5 15 0x6505349732acb1cca4f6568f792f732de9fe7a511d)
(br 14
(pk 8 32 0xcfe680ae62d71d2faa639cfac688b802e9cd51a7131a7736b52ec3c92d766a7f789f57457ac905658877b2e4b4d253baafb0f454d604e2f9ea32c859ee6c6a38a8322a5a4c2d1362ae5de4b1e9e68f2a9b1adc42cca975efd918832be63b2a691170b4dccc2d15f5ebf091a48a8322baa2f7b499c67dee11988b6149f65310929cc8b245c7d32c8a57957fea34feca578f54d264b94e933231dab4b9f7e9cfb7b8cba724d648ba7d483d1c72c05ea54a725767297fafd2cbef24268ce4bd8e27f9593328f48fe95ac9f4154817dc8ad220e7c021aac9b29309117359a53697197d802e9c15eecb511d)
(pk 8 27 0x1354a1c9663b4988acaeef1ce5c0caee2e63dd695e5e4bf4e34ec0bd3fc8e5a761bc45cd2f5f11fc026582c045cd86d532ded38711bebedaff2a0e295cfbed0193117052a30fb5cfdbd27ec923ace48bd91ee8bdc9b15c552f7b2186226643de5a8906106c90ac7a12511917f15ee3edd5843e9b2b7a4fa4cd2972bf65b653bbdfe195296134f7972b0d31e97b2bdd7a3d995c8e6ef713a9c4126458716111e34234bb7d9211b13bfa9ecd69e9444e14743dcf8cd80de88326c29be7b1390c8b3e20c277b114acef71b21211764a5ea23a16ef632136d8489ca23a97b24ff4d7782e587dbdc45c2545e32514bf51a7cc76123abfd6511f4e316d672c9e93e012d))))))))
(br 80
(pk 7 33 0x5fdfeb938d1e093c23ebb71dc645a033ad145a53a5a02778964f86259e92f1ef4e51c36cf3bce69582e69b36a392d7acf605eff5ca5e3e5c846eb0fd1e3c4d08b9368eff0059291d9e39944cf97eb4cfee6b51ec719c3ecf177527f9cc1f2d754794ed6ae4960320d8663e535b96933d8a9b29c5dea3b7ee9d745974fd00b518cff63cb9aff5a4f693096787ca8779759)
(br 102
(pk 9 25 0x67cb94e7984783e108f0c5a95a299ee27b997141b34a569ee74999d8e3b4e3b526e178f45a274b888366a1f2aaa7bbb9c31e294e4611f54ddcd7ee7c24470e8b1c128045b54d9e97235fe9fa6973a4c8aff6ee452d29d2b0b5c5cf3e11b77eaa48df20d53051921b5ae749f4e1c4565dce65ed753137753915062308d8e18ffe6a7a0052f863519529c1b6b7a715ddcc95fbe51ce97cbe233f3b0f8abbcf6eaa38a34f83605153d88b070b16a2b0a8e2300a5e3ce3d9ef7789e3d5fe01351393c2cb4e3158e2a76d98e5036d52c69158d9e59793e8f29d2f37fd51ee5c7a6795001ceffcd57382b0b77e3feeec33abb46a47906ef0548ecf11b6cbb5aee627f7712fbb86dad47f74e244bb3c4465e7b77113db3b710573ed12f07351b67c3ebfd07f3b99aa4476eeea86d9238fb88b802f151)
(br 94
(br 115
(pk 9 28 0x3f414c257c53e1577f8ffb90a29d68157702ed9fec76187e08650bfe5a3f45a532b18ec243aa982b755a8cea86b07287f16a572f0ff6a30a2d8257c020fe12a37d392b0aeafa7464c76b583bc4bb98e5ff2929d863fe728890bebf6906b449c44f5fe10955f27b9caa9d0fd1c37ca595fee34291a9990dc6ddebec30167465b6c37793814fcae1f60e539ad7995d1b0f8b4efcedc4d6a7c1da07f31c667cffbd13e5a5384b145715d487dbbbfcb99058e690eb0cfd28a8ebd79f5852eb6efb4bbb664683fdfc5fcf3a3852b5a313862167445b626efe314be816d66ceb6c2635ff358fcbb88dc9855e611f2753ca72ff140ae22bd146d1fef51facb9168a76b0a294f942e7bf5cc46f70634e6f95e8146d95c732ae46f5eb6ebe6bff91a7a759c55c389dd173c2d5523)
(pk 8 29 0x53878856129d9e05710ec115da8c983f580c4f1c5041467cd2b0f9722d85925cb1caa0d95f8e92f770a3ae6092d6f43ba9abac0123fb5a56954b91d78b26bfea82d5bc3ebf95c3aea80c6584aa4f83d39720a8a95874aac1c24f7bc18e16e4a72bb3c9e95bac62bff03b5fdc85b9c923f2a9a8cade5dc3f05d6c27106d926398b6c9e573985ac295a2924e25729e5e0b77727f6c78d619affef355fee4c4069d234961426eb110b64ade27a28fe8e0e82e130a9ce201fc266fa3cd3ae37dc9a87dfe9d0193ce661e78e2eb57231472375a56327108cb5014bdad1cc15bbb3ef4958655d7a0addd9e4b6b59a9b4783653e5))
(pk 9 33 0x33caa5bce2b4add50e8ff877286a3db96e235f2996f6e89b4b471124292ca996743f8f01d711fa6b9de6c95bcf68f2bd2b9b019959e830838f4f3ce8e26b8dd507f097393caea3954cae25227b939c447c5ccbc7fa6a6f2a1dce2777d179061f51c063f53814ffca5389ae226ab80f09949e53a8edf8c56cf6a349abe6bad3a4732cbd92ea8af12baa2f09b979ca26a80497b491ec7cf6d3483f91a168aefa74837895e521f2b8e32b28a1caae77528e71c24b256714d93c4ecfb90efb0ab93e3dae4929c3e71d35cecfcb019e65a02f0911279e1d610eb9fe3db72ca5c423ce54457579e5679aaa38b933e6f2b881fd1f92e73fe563894691d73309c43a5578af4229e4ec53ffa89dce0320d2b639159227ae42e7f7bb21bee252495e80d9e53a565cff9062d2c8b9b8a6c4e091d2ab9ccfd74d0711222d706dce57b3c3e55fe4d4f9f097b46221ec2629a67bfebeb29b279976f025fe9aa76fcad0199da499da0c4d591f029c4b4cf57e535451bc407fca652727abeb2568a335523cfe17397c94fc1)))))))))
(br 157
(br 178
(br 100
(br 173
(pk 7 25 0x1fe12cb67bfd3b2b45b60eb7377ef0cc51fb9303c9337a3d0ee7045cef653acb0c843a8f03d1b4083b5bbbdb69637c23bf38aa637bbc86b71f377163db7e871bd8385dc83e4b2354aef60e576a19d6b74cf3d)
(br 169
(pk 5 16 0x77dc5ce2d4394b7273e0e33b52e53ccbcd2e535ad2ee16b2c33227f9e8e693)
(br 164
(pk 8 22 0xeacdfdcd1e33a5944b7198751b6ee5bc7cd9092c8faf82d156eef2ee7160e399c8f8ce19a782d15bbb071cc9acb7553725a85e5b8a2e32e38bbc9b7b2695cef4ff447a1bd2e62d4166b4790c5ab71beae4f3545439152dee6c1c974d1cd5e13cd448d783858f79c2d354789f4a9795c7b720f9e4331ed9d2cae5790dde49a6adc7b16b938a9c3da9c6b4d21add0e4ba1d5c97ea96f8393cd74bb5377b9228f157d9d1e7730cd1ba5659cfbbadd725dc869647a94f65aef229e8e273f33cd26b74bdde16c1c5a73a694a7a0eb5ff)
(pk 8 32 0x45538f61931da68f488d691b277dafbb8117b8b4a450ce65a8915332d759711ac9f6e52c386a996bee92e862cb5161e9eee451ddc99a9de53b6dbaadd1089debd927b5a435b8c86424a34a52f796fdf0e3bbae45f90c717b6b1e8e2330dfddc5b8c65a896e4c27993dc78f332b2b70fa4f0733cd6a50b279ed83f3833a9572c3218acf3522122fd02c1dba52db718cbbe3df390d6e6b43bbd2cf2d733bcd0252ef1e858f69beb58392cddee486354d4388b9cb46ad68e4e222872591f6577059c4e61962526395babec5c3a8f4393ddedd2b8f485476646b5bb992cd34d69690c730aed4589765839775cff85dd2e9332af92f368f77adcb760e6b4cd26ae353990ce361c35e7538df161f183b5dd168e572b26f))))
(br 70
(pk 9 31 0xb322d27a36078e5e256836f36fc4bdd229b74ddc32afadc7e6373bed0e2d2798ea5347f896e8b47c7b3dc4e763d8b5f6b23d398f78799a26edf9205ad42377b98f2ca3e28527b6a2d47a4dd5feb9c1c3deeeb77390d1c7b07fcb070ea2a8e33295e515b68d94a05e64f479090cd6871901eb9192ee8f21a1cd7fec1d6ef73c8cc6ba38b5ba3d9ea59bb8b47eeaa386632e20a5d68e5861f4047b5cdfe52d71dde79e3db88b5bf30f7743a8e24f5a9a198979cb0246bb921d2bcd6e4d659838cc63c37b8d774e207f756c8fb35cb1c5ecbb93572f78a7949a1134fc4d3d1ec9add1ed1c09ff1bc5cf74bb84d689aeee428f05f9177c1cf2331ea29c4cb067937eff1377bf20dc9bcdad54cdf5b8de87190cee8f6dd4f0cf392686196a47a5d3743bcc6f2198adfec842e7267157d1b21bc5e6875bbfc875ccf1983349e0e3db8d235c66b0cd1b5b8cbedaf14237207ded722c9338d1dee0903bbaddd1b3224dc4c6f7f237887d6bfda89f14ddc7c877b21d0b9c93fb5c8669aa7)
(br 60
(pk 8 26 0x1d5c7773eda9de26436fc4573f6715954c26df90cd5ae5a3571c1e16e18a394729c87f684c66a56a68ae77eeea394f14c314fbb9c8ddd35d5838e54a0793cae26ffbaa4b46cc842ff4dcf15ce610a94185395dc49e816b9bbffb3c7259a8e2d1cc9b9637761d2836dfc98dde4c7119357f85b072ba9c572793473de389cc77334e0ec7ac8734b053abd54553998bab770fe1a22c6f60eea7fa6f57c82da5269e816e7a54990625d1ca8cd43a4d1e836df890a7579249ef318ed26491bd0e1379e0e1d1def331cde3dce63b772c9692c71398ae831e83a9a330a5345dc594e8f6598dd4257207a8fad)
(br 50
(pk 9 31 0x23c399baf773a691775259ed4765832d6a6a6c5a6ee5a8e393db1cf27b51c8ac03fdcdbf73b54269176b5baa3a113547cec4b917198af678f6a733f75e6d68f59c5739d345aff3db5c2de7770b5ce07836f7333b359e130b4595dbf7b9bbc98c91eb9294afde730cb1294c4663d20d96314d097efa57d99d9ef37bae49e4d285edfb89c662633526c52e4336ee6a77866e2f72e5bf7bb5ab71657314520c934d1ed1cef234c5e29b71a6a67792aa4d9e6fc96e703de2877f90993cbd90631e5b5a3dea12c669b51d960b7b5ca5c9ee7799346b146bf63ae5866a39ac330ed73d927bb9362d72e2d6a9e6e08eea9d0e9b98991bd64c63f75353762bc906490b1c68e3d3d9e5344ba6a119c2d54971987351cf64eda619bc77e196a732ea63d69472694fbb9159e6effe399a52c8a977db75d5bfb90fe16f4a8a6a4ec47772aa4cef3d9a8890d15ee9629cc803decd5839c58fe9794add9d954d5677bae564af9e38a8e390db74e73992647f7efcef1a3725a294cbaa4d1536dd46ca71cd47d6897d2b75ee398b514f467199014792c3af32b5fed733c9e937b13f5a3d969adcd0cb759fce39e599e0ccf62d067ba689)
(br 40
(pk 8 27 0x3c8cc278fb397307734812d3ce0eff1aa10775a14abf747a279cc4229fcb774d1537b4b0f79ac1dadea439960bff7b5b996aeddc8a647b2bb88ce5a094e3d3d838aea7199150635d68e2730b9a14d1c4c5839346f3771c694ce1f6fd53538a76a3992c4d5ddad0f79bd7c96e7b37069ccd29c36a51eb2e5e1b5297733ba95c7acbf13cc8e52fa252e1e0cebeba27f41fcedce13633675cc4bd9fcc78cdf77096679bacbaa0fe7f4aeced08a77560e696eecd1e8e6ff390a5375add4073c67eef72739a5266a9c4ad28e6794a9e979732b59dbd92583b387432cb33a02dfab8cfad19cb4529b0b67ae48f39dd23ce60b4c68d8f83b2b49b88b9556e8746d4e9360e398741d571992f3d25ea519e29163cb9b7ecd4189)
(pk 8 28 0x43de0db3b61989bb9c68e39b2c4b1998c0d9c9ee7a6ee19a6ecd14cbc85979e03e33d4632ff1eb776b59628d9cc3076dc51b7e60caa19971dcd2dadf2259e453abd87bd83ff2c1bbd723d1cc4347676d50ef539016716bfd86a5088e7f43a6addc4ecdcee88e48aec68ce97c99873734b02f6e9ce0c57ce7f4734a16a970cc3dd39c3606e5e4d5ccddcf7ea19b0cad7730e3bbefcc36ee978f5e6b926bfc3a5cc41ee8e673d295ad536dd5012959cd5d68957cddc1ef77699aa5c96c1dced6acc63dd13c946398b32d1d566791f19947693fa2107abea578a4d0122bb28f))))))
(br 158
(br 106
(pk 8 25 0x74ed33894445d2e7daff2c998ecce34551bfcc7117a50b71e49a78d1a986994695ff267b5eb7321c1be5e95fa0dee24b690deb30292617847edd1948efb34a686f0fe190022d26cf6a49a1c960d84cf60fe4991b2590faec9effdf8572d8477ea983f96649e117e4305197dbfd0e4b35ea375a82c33933fc4c1993cb6d324d5ceadfa1cd6f66903fd9059661d3435bb3eb2d2e0e0f59eefa5192692cf6a9a4c1fef55bf07f2ce29a6df8272e9fc1fd536e8d7d413b721d0c71ddc6eee2574cc22d5d4d37b5b852505da298fd00997aae9ceaefe4ccf5294b7a965b92d7693163e94b26d26e802b312c4393b2a7)
(br 176
(pk 7 28 0x1476b7b24b46599a5bf2790c2641aecca6467652bfa5c1ccf004835dc52eccb4a41874ae5462c3de78532fbae4cf39994f400aec835c8e6c732c159a3d7bbac0497b2b2d35de1372b2d9e65809a514830985ee867bdcb966c903dde3d5c935e3bb8e4971373cc1e024692ccef71ebbc72a380233)
(pk 9 29 0x25ba9bbb8b07307097a7089f8e61bcc89a1fb894564a74dc96c1c465c7fa6a3cf63214f31e93572bb585ef7450b2952d23ba9fd69ba71c861a50993b6fcd319a2cdc65e2e9c9fd5c7263f8ca959c4b78cb94ad24182c791f0130844b32946f77c9acba9d990b3fc1573a625cc94f370885d90cc51bf9b8cb62b6b487d469994bca24df8dec1d72469a42612598871984c59942c28aeddc7f143992e468df972dd416c1c7a4d7bae44dbb432891ec2965b045f4158feafcae0b258d12220e2b4dd38b622e691216d66098096e1259d925d839f82467a804b2cac70b7979c4976b60e528b9b951897650174e91cdcd76198b6df8e4538d7bbaf5fec1c2d723d268e2576db072b4ce3312c1b37e66ef28cee6e9726fb309523ba71116cdcd76390cc0326094794ad310ec84a65c394a830b2cc399cbdd723d25e5004d26382ee85716874ba4c164492eb9466a3a5e079a7e2c1d724b3d8e62a34ba2f26e7bd349996e2c1c199ce94cac71e9a69a418aec1c7326b3d923f404869311723fa7ef24cca3e7223f2c8f0978a1e6ed233c6776367a61984a5d9e01fb)))
(br 156
(br 182
(pk 7 21 0x7f993159b0f7792c1743a4c2effdde9b6eafa954775478af93c774d3fcc6ed4a6557778525743d44f8f135d4662b9ee8e2c730e34f165a0c989663785dd8efb9ea7993ddf4713e1cef8cce3abea57bbbda79e0be9cd3572f5ec7d1f188dddb67a365732ff51dde9b838ffcadd02f2863ff76ddc331ccf63d307ef6bcc9d3bf5471260e5bc9d9)
(pk 9 31 0x65d99fa195d5719b6bb19aab4d47c1c7a1fe2413653489e4aaf6114f134e7260959546115696613488f6aa56966591239dc8c4b923ee626eea81e7b25aa857d96e9b983f967d4ad194bc11932b517a6e546afa9496eb94263ff776e9be131bc65dea3a94f67e92d3713845bac8e35a60a69a25e49e0ba95d488e68bc5a328660e12d275213f74ed9e563fb51abf285e80a6cc74bcfaf7369af41583fbaa42a99668bd37348b2cb29a77e05887ffe51eb75013f54777852e583c782265167b4dc4b07198a08890c92c2a2acc387b0af2422d095a6c23f0dd4265354734aca4e5c0fb17995e0abb65146dfa02009fa2258d09bcbe143b7e7b266645a22133fcfc62a24ed6600a02ef57d342db931c03c87090650bc26dfa6f640b477504a4d5f4cc0105c3e30fbb26abecd623a6687624b1ee952f9ba3125f90cc27090ffe18cdd654a263f0757c80f3a263b68d2f93b3731f83fa2f4ccb37fbf50edd288dfdff50fee4eab24d09ef12feac27ba3e0e197fb087dba808b0bd791468bd0120dbf097eb3ec98e97bdccad6ce29646ce6f4a3f4988b4b5))
(br 164
(br 202
(pk 8 23 0x344636e1349b7e37b66694d8d26f80ed7071cc4411ff3d8504d6f846a26912e52cb4239611f20f6694dec6e590c6f1fa8ee31bf0e556fc26e271d96e5be991094aa389f8de9b6bcd43f956a5157bf05caa99a4f671438b5af47adc26388d70720c5aef1e995355fa8e87198d4962fce241a1c5ad7a9526378046a19f3844cad45aef51e022e6a223eade2ff16a8ecb778f59c48330565a6e875c849067b352e4b40571696bfaa06af6b962e34ce4dfed1add0e3daed5f03d5619825a8d3b1b0e6127b3da3ca4427e4261995d566acf4be34e8d5365611444826aa9b1bc3f8dfea8860783f84a4cf613c1c49b542087838cca26909f3827370444dbf49826c55f4ddd5382f6f91ae35c90d6e96a7)
(br 113
(pk 5 15 0x790937e015ca68e663a94a26924e6e670b629edd547)
(br 174
(pk 8 25 0x1c4ae4d5d88792db6ead257faf5ec398024df09acc5a8b735bfdd4aa58d6299957bff2314b095cea22bd1cc228a6ec1d76a3b50ea3639173df956a8ca5ca55094cee9d0b1210e836cb13737cd9b9ac68f7d557e6ab9097f86f10ee49db09a936e20d8c5092f28e40076622eb1a546b909a51f4859d8e55f74ece79639b657979e7bdd44347ddcba228cca7d26e68d29731c4e65726a66b1a7f43be523a0252804fd6fc6712e7d30026fde72b9cad5e995e66e0d983989c5faafcf2c77519e8e33)
(br 182
(pk 8 27 0x4322e5516a3b8d17ebb46c7311169edbe7b4221ca4691fcc765384963402a3aed1b78ecc47eef5f801af82e1ca8c698cd1e9e6eea233bbd8e0cdaf57db36eea99a486b7a51372c4265160b7fcf63b90d1bb91369754740b3c730cccea50a07c4daf4b0ff12b1a6e6166b0098a8e3790cce639a5aaf4b928e19b777b9946dd9647bd8d5348d12c4c5cdbb1c16aa2ab4a66d784ff7666a5579b5ed637cd62f33ce61cc6a9b7b37)
(pk 9 31 0x47a5f838967b2d294e671359a66a2de416d5b28584466554dc7ea1bcf4e09bb12f9ba893706f32f7f94d65591e468746f9b91d83f765534ba73aebc481b5100ba7bb6fb8d3880e874ccd646aa6699f59e99bc66e55289fbbf1f92d4aea4358dea819efd76a3b1463f219462f144755957e496d351c33528a3fb14c8f2e4df8bf4b1374b6aea98ba9875e22249d8d42ca731f21477655c047e98c5e08e9b77051bd3752ef4e1ec8d7c096757cfd005d3a02a2a8c6571a4b09a66c237972d66ffab5f37754442273b15942f7b98573d8031e23ee6959265f92debf13728fc37a8e62d499a6e43115b4d3b08a975e28eef6565b4e6e9626de8c6026be2f0a8fcdd93732d2d4766172d6a9bcd33659d3898f1bf1ff279224ec2d553f41d8bce9f5e4bd44ab9fcab80af4d34df28d7a996ec9b8cc090cc1b289577e01219171e48a6e43351636ed51802c721)))))
(br 174
(br 176
(pk 9 30 0x4d59b9b777fa95373395c5eaac01258e5ed0963425378aea866066ab6cc498e8adfb9ccecf2782f949b99eff2689398cf45648e6ffca426429403873d99a78c4826c69aa50bdd5005af9e30bc139755f6a31bd84bb4d0cf52151e5e2acaf376552ac8e5bad63cdbbb8c7727b76e5de97b11ca2ee348d678cb715bfd9fae8d9fa320a61d6ea5e9ad695eac575267a7911c99d4abb51c6b29c21affc5ff530a8eddc2e03b2ec33714a124b7751cc3fe4b836bd4d25c8957634b1be25ed910c0467127fdd8ce72f6a70a72b990a21ae87b3576c4d7375589fd7327631515b85e55ccd2f71aceb9ae9bacabb365cd14f7e30cbfd53fd2e34ece21e57e7a9c65ec65a9f2bbc3309e36d5e5e916fcc5ec8d40bfd4e4362e5695629c8ab8475a37987347a5dcdf68c653473f225ded140758d3384bb7e4b35bda9cab009aec47e1333f909134ebe72a36003e4c46601d626bf2f65dc19ab819b8faeaf87d56cd24a6de681739c2fcb760f73a24f6d905e5562a475d78dcdc4fef18dc9371e337bd5587ccedd0e8e5de21e8469cae3f31da7f46c97b3e5d726f177e7fc627e84a5d63592c2ea9ac9bb7c37c6ec8ebe50c4263d1f07)
(br 155
(br 126
(pk 7 22 0x33866135b79eeacd5299cab52cbca32aca69eccecd7509659455cc72ce9a8eef2bedb699459aea7d3da8eef4be027b9a5cabc32b99d08afd9ef64d4b8c95c51836d3366dccdff55371670d979457b39d5a3b12edf74eadf297cde97a6e63b4c61f1fc9ae845cfbc4d00abf30ca304d5a15fcbbc3605cd664ef672bc62cbcf189e7453df995565732c0448174de3ba1cd8332139)
(pk 9 27 0x19c9a8d995489b360ca926aec92ca8132b73495492135da0484e4c4a7f275cd14f9867070c4dfd7d9ad69a4de53825a51bf2e659b05b7b42f30ca68c3c2417094a77b290ca6f54ca3116d9a693784a970929f679ed732b3c197b31f233b1c251554e26a1d319e11f264254f09aa7dd0ca3346ead9add29c9bf2ae7926867deb91579eef27b5c921287ce6b275412abaadde2bb25a340b34171ac653c732932f984ff21f617a2dd77d2867a614e6fb74cb7e225138d3d6486218944be9564de1cbc89f4ab24de283b55b115c73e391443539dc4df2f5cf14ac87326cdd8e4dd9e539352e357aa79e33c55c6aedabf29278af3909fe734cf6194ec3c332699c1f43c9e521257ffa79638f3376781dd8d755ad09b27931cf356550969948e80ef8cce52db0e9b99675b012944a2965f020e43aea9a45b2a98f635a299b9e4bde58fab347))
(pk 9 35 0xcbbbab944c74d1fea740415f77ca63853ba9e9a65392be73338af4a29d2c4dbb1b9a12204b53c06c9ce84dcdd54dcdf528cbd862654079c5b699f585e267ddd4a3998ebb2593d471c855a1373ddc65d5097b16116ee7a09565bf51db5c22df48e6bd5a6b0c4336afa9480e7a8fbb89a6b67f1bbc7732c6c9e3d6eaec6542c71c8c739dc8d79674c885a7f4dc6f3d9457242eaaa8ae4d5dc5715c59f49eef1eb0cce551157e31e94cb842224f6a38ccbb0a7197b25ce60cd3453ea314fa66ef725d8b34d54a242465e2f40db0dbf33bc5fe577b37c8333d2c7ba52eecaddc7a3987bd36fc586614e9a64d355220bdb1bfc819668f97b3775735c4b563da109377ca268ccaa29cc914dca5db51e2843c9bcf57c53babb93cf66755b35724b0fbbca77fa8e39c1cbb19188ce5755a64187ddea38ea99cb0c9c8f5bab225b07808d740b35956eff623d9903b71e7832f69b77f547a41f926c32f6c70d7f383a1096f6124422c1d6ea3b5ad67fb074d8c86612cb8455a6e52f91bcdcc65ecdf3590d6eef51c7bbb843bb88dcf5)))
(br 198
(pk 7 26 0x3ccbe2265aba9c7a794d3c91746c5b14f3fe05b59bcafdbf453f5c87f2ed468a28909497a39883f9f5d385ccdcdf165994ec1e3c55a5ff29bb3c0f64a8ea52a3b214e6b338b45f94889ec737f8ded69fa976aaa71)
(br 182
(br 161
(pk 7 23 0x135de9a6755b5515b8323496132eedc6bea22312952ee9bb9946d08482d56198c5aed4a4ce1ada969974aeb942356e32a54092d2ee35bacb7533e5af82c4221dd2931c92813eeda94cecf7985b9ab977bacd86aff6190f4de5003ba67d29cc2d3a73daad362d4ba81002971f989cc3365a8e6757e3c62ab528e6ff33a8eea7b3d)
(br 169
(pk 6 14 0x5da90bb90b72ba977d3988c7398f5471ad762d19deeedd5dff82cc9555f4d32c6ca56fca58f11751c660ccbb8bbb4dba1fa50b6e419ab997a93547c1cabcb)
(pk 9 32 0x64b5e4b757fb3d4a643eb904864b96b7b57cfa6779a6dc69259e876cc9bbb9bbd389e17de134ce0e23decb42d14eea19dda577aac9a1f74ec9bb1cc7a0ae84c8b42c4b37c65b3278f42687268b425ec8869a6a116983bbd56cf16946edbb8e63d9709e65de4933aac3ed3592bb771e8e622b926c6c8f0b5ebdc335613c7321f1e96bb2ac7c8f220095764923d67934662c8663c32ae330ceeedd51c7ab91cc9a1bcb6025284deecc9bbebc96df89a5a8446898e612d4199bbcb9bba16e87c962d1eae5650cabc95c6399a26f8b4a4c49e2bfb8a7670dfba427f59dbc5d4c85a52d5fea51b99e8d42b9ad8626c3ba99198a7744d7f4c7136364f59005fe4b16966cec7b9742be6457e66ad366ab26b1365d5ca76bc962dddc0ccff538b5d54a6732269ea3c7359d30587a9af331ca51b7fb5c9e2d4180b576990b0f4782eea7f4a721a94c8028dac93d83b74a7343217719a6983968f5aeceeecaf8fae728aedd5da02ab2187dd39a93438a6dd25b669bb544d27f199e1d94baf38e6c4d39ba99002d611a650e6b0fb53aaad6612b5f291ef62d59cb)))
(br 66
(pk 4 8 0xc2c1ca8cb34df5a432d088983f8e6ff)
(br 190
(pk 8 24 0xcd89af162d528af84cf326bcde3982f2f02899b990c52dd757eb5a3f43265d552366ed79ae625729f7e8add14ece7f91a65c522e045cbb807fcc573ad1899e64ad3736b585af0ff50b5839894b770b68c57cd69b0b5e546ff1cec865af379150f299c3bb9bb85c326f1566e5dd0e5289bfe32449e21f2b46576f84dcaa4ff3987365ddf9ba67f10f8650619ccac6b094ef6192d3ab720fd32e36f9ec8783acbbc33af9710ca58a0b47)
(br 175
(pk 5 13 0x14e78b54a6f85a9a41bfdaf1bccd1322a95ac8b8473)
(br 202
(pk 9 33 0xc989b9b51b4c5b77b5c96e305d0ecba55e239bf192d3d8c2f2aa6697cd69b84d62ef6499d4ba423f2588aff52f80e7e8ab77a6a1b461affcb4173d8c851fe14649e7b16dde0bb8c969b95533cf69b5d02ff6eebfd1e9067e87cf6c572cd24b3c617b11d2f9553327a1cae4bdb528653767b4c813587eaecec9ad325b11d336887ddedfb5d2fb4619435cbff07188b9817fc172b9ec9699a1cd615f2ed8ff2bb15219a362fd663443321076d77790e9492ddd5fc2190cd92cb269c7cf57dfe04534bed6b7e430536ee60c831f8e63d853782cdde3b9061f78af4ced6b6d3346d4a873d80e4f42d6c1e8e21b076ef641110f9a6aec3e6751c331c6a12cc177fb755c1995fc8a3a1434d81df2f610c64966203b2c8829bcb6d37bb8d677994ec227ed9065ac86d0bca179ee5e1be6731a1edc692cae14cfd9b9ad7795f7e11cf4be3d8661cde4389290d4a4ec6f4dd76cf4be27b5b7e1f6ba8f83b8d72a70ce6887d92e35d92c9ef619966ef1eaca8eca623121cc93b2531252796657a6ed735ab95645ad4bed1b7e2d1f8e7af)
(pk 8 26 0x33c07f87578acd68ca47e9bc9eb905cc49b9558a8e797b2bde61fc1c62d60087b6268966e0bc016eec935a590660c65b1039d442f17fbf3072bae49eb1a625237b5ecfa53344cea3d67ae5feddd0c426b334866bc2b9276cf4d00e0bb0ac6bfc8644336eddeab0fb174dbf483685e97c865a4be1ee283fbb84d4afd21d0cd7397fb748dacc6bea11cf0667b51dfe137a2390fbcf071d46ae0e8df92698eeec0f22d8d649e2dd0a760e6245bb7b1be5addc9be46f25fc21fd7251843e68dfb962e7b2d6794ed329317feb473))))))))))))
(br 137
(br 115
(br 161
(br 117
(pk 7 22 0x17f299b57e5dfd8b65db6a1f9cd25ffdc25866f973d65db190f357f9018d86ce0cdcb9945d66931b9c1fc25b57a80ee8c303ca9dc1f90dc5cebf9ff855f319aa75ba8dcb87df736a19793a7131a366b23)
(br 166
(pk 8 23 0x6b1164a759e492cddedd7b9726b7ddb662638ee095207822c7755c682e634dacc6bbb6d822a1ba2645bf2e6e9c774bd36db35f91ba4628d6464d807e736b343652e35975d3a1bb6fdce0dabe3b97323556079ae3a39957ad64839cd9adc1926085735e2374adc88cf2d6fb936c3c39e9b3598d522cdaafa1cdd226a6d359b1e50c592f1277b5827cc4784f24beacd55e836cd64abe64a343a4bfcc46e3401eede6e3099265d3a33)
(pk 9 27 0x32ed7fcce3b3987fac3e6c57c4c5d08f8ec47777d85aee0bc45456870b04645c3331160bef9b98d1d37fd05f068d9879dc17846d8b6e9be6c17439df6e90b3c176ba48fc440e31b74d47f9288621e13597c320b90cd6230be31ad5b85b135b25113af665118e6b74c66a4314352a51095d9c6b44df03c173ebc5860d98e4969a750e6b54dba35e721b9778541cd482c0384dded1f2e7798822f366d0e186dfb3f6fc8cb18d6f95d845d8d8e2ee1e362e5e458a90a5d0e4d99451f9de5384bd6a9c745228d9044ee93631f1d2eb93540f09bbdcecf79b3484ee2df08cf1a2904f6d92854c7cd4bef3616a4dc549711f9614eb590e1f8ca2951bcca2ebbe738b2edf42b860b4eb4dbf16d8cab6b18fde6933e5e3b88ebfb48704c8bedc68c31dc297cc3da32bd170669f3d62a1132b575dc8549713df8dcc8504c65cfdb597213232ecd4921fee9af9c3522874be3f0e62ff2568badd8b9bb86362483bba2c353585e4a689bef3e3ff)))
(br 155
(pk 8 25 0x15759e62854fd2f41da437b8667901edb5fc2454238ca8663f1657c33379e564c375d7cd657e1c19b54f3d52798c2c8cbbfb3c9c7ef4ea5ed37198e37d09908c23594cdee622fc6f5593c4c9b152bc5fa7cc46f06dbf6d1642410af9fb376e452921198f583a2dc51df0b6bc103d0e218b84fb04e28cc4f210e85abe9b7594866676c5ded8de0bc25da7a2bbcae9d02ebbcf3cbe9b6a59207bc48adb27a7d08c7f63f36dc56afc9e8a64cb5f3cfb93a333b9b463455580efb2a2324dc18bf37c076135b4df697c45c643c51fabff26d32f70ce362125d08fe084d65aea990c4f3b84f585629acc649fd88443067c43e2318b18f1b18ead0ffdd9221bb4bc4747)
(br 163
(pk 8 26 0xdb2dda663758f54fbbbc4697596d78b5092dae0bda8890d4568d98e6f9b6da6abbc86226d8ecbe69d1cd7ba3baac6a35db6f1e3524abeff2758a5b446abefcd1bbae07b466b77c77438f58603def3a1f3ca495ddeab31038b265db2e6b499476d35e18861b16c45f684caf3fe498dd68c4662cd51d481e7ea37b592f17bbac844442d99ef1b6b38efb0ea18a6aefe15f9d77cd836575eafe5b95a0d89fcaad8623248cc06d7f43148ac9306bd6546db607990e29f945698361f558dfb642fb3577926f76ebc4843e37b3473bf8837f52652930642cd45da6b7fc0f35abba38c8b)
(br 165
(pk 8 27 0x438f425531143f9306c90954de765c68d6012766d510aaaf3c436bb2707307597e976cd7995dbaab27a74c73375a64da877db3d8bdc32405aeca23ab2485b1f3ea75ee35f2331e73facb2758a9af6a7d0817f606c170f648463d6d68e80105ed669dcdb43908666d16250df95bd13b6db34bc934db3fc98e492783631858887c4fba67fbbc4cfeb1ac4587ae5e61f2bc1590c2cfd668740d95429d64dfc425583632fb35173bd3193cfaaf97bbaafcad3ee6e6931c56e561b3b1195334ee270782cd50ed9b073eb25e2574bc465fd0d1c36efe266b54cf2256cd2f8440f2aa6c5b6dbf59759ab701ebfa4c0777d9745b6d82f642b4760f1b)
(pk 8 28 0x1042a2c412a0dbc7ed94fb398b65ffc97f2320f39543dc4747636a51c87bf90b9cdf7eb68c1ffc87a3afef2233537fac4d9ab749fb65798cc3319a88c2dc64f55aefbd762d83bbcae63feebc5929d3cfb8271b374482f69e6ac6f3ec8c1685d67582fcf7f0aa63ef46c26e711875f6c185483f69f6579352aadcfcc9472ecc1bacaa3f657381e39a36e0cbbfb09a6cc82e0cf96b2fe6f067ecdf438b270c9dfd6166b51dfe86149b668bbcc80e4971d6ff6333251f62661ef3514d3a29f3ac8c236ac326cfdb413bf8f4cbfc6b726f819ab0b28b87cc72aefbfd86f76e9be0b9cc3f6b2a9724e4dcbe73a4a1c11dfd7ada59b750e97a380ec45ffecc5b5721fa14be6f85b3c6f099159)))))
(br 118
(br 135
(br 155
(pk 7 34 0x6fa9285e1757a9b71992103c1587e1931b5d9e51efd345e4b89ed01f4736b4c5b13b4660c2571a5c861cda3e69092a81b9301db67962b23786237c137d26a3a3c4ff677b587e44998fd0c8f493ec7e331b60e145)
(br 163
(pk 8 30 0xd729608fd4f7bdcf2bfa110896a59aebfe97bccf3ba248843e96eb1b10b5d9a430b174179206f297fdb26ebf8b65549abeb28242db6ed1c396d4b84a023bb2a5ef32e6db0fa8ebfb5374841b6531849ff26271c9e47df77a47bdc6671efe28ca45b2a94537a56b97f828bc7e6260cdf10fbb2482d57af36d87d2f6546e6cbf9a9faf73eb28e42c3e0f3fcff5cc56f90bab066f75595a0d92de57f3d012c6fb31cd53a34a16c24aa6a63b57d3a397437e95fa139cb690dd453ba17463a17b8fcc198af51556f36546db60799)
(pk 9 39 0x12e2974d2c2cc8f556bdfb0ce1e221f596d12e64963d414dcdf596d116eb145e0b37d7a5534f92fe074380f944d6a8dbf4d8cbcd2f4bef738a696d1bd7f6cd6e829767b9da652ef316aa5d36fc255364a5f719a4b32a9aadd37416bb6d9eb2038e9fbc5b6a8e0b1f4389dba2225f9b78d42c9e221733d7f79a497fff4cc4158d4b9a5bf058c43e4b68e570bc1f0b348542eff560e5a2331c664d622b70f9a5974c5949c28cf4ab129068ff632e9f5462d452cbdebc96609ed3f1096c25950b0ce7a05baf20382eef4cdfe3f9310994660a95375920dfcad3ee3c1b7916db5cfd4e9d04ea3323c3f9716dd504657ada134ab2f286133ef522934e94fd2f6524b5db607fdeffad73bfbe49a55ca8e2c77fbe04affdcefdd0fcf41315529a9affcb7038ca7f7a5fd364dedc5c8f7f8f8c765479ac1fc25336d2346f71aca6fe64783c3f6095188b8a66ee303c070b59ea0fe940724b1775433cc7a33149991fdefb4989cd612ca8217536b22da5c0721bfc6d322dbe37e08e4f5282fe4f3df714c99fb984b4d374da5d2f65cf63)))
(br 143
(pk 9 32 0x3ef2beeff9fe59a3280af4aa120a2389dfe525e9350bd0e2cf2b331cbfa11fe142d9a6b2588a3687498cc10272e102b3f5af7320bedfa096786c035697f8f2fe7e35a9790bfd84960798e14efe50910b2efcad6e8368f0f9a47e9327ed1ab5d7fa43194dc26a55fd9a1f3290d9a320b8a36987d3321cf116cdbaf28f43955264f97126da2ec8058287110934ed31d1e93592d9564e6b964b26dca424dc78c8b0305c6fa5a8e52bc9aafe9e25f99560f0062de614651f2a1307c673e29de699de2b60990561263b46def67855b84adb412cca95556d9848ca6e2734b744cd622431a627260b9b459330c9505dba6f15eef7baadba27358890d8bbbe4f97c4f0383106c776b9ac44072a7df793e951e2df902c2a4a29b708d30b6d4de08d71e3e1f5e425ef87149f68b9eef16c6645b26d1549d1dc48232a3a364b15288668f499be3f0ca7b680a6394d699bbd9ad30f88ed264b218fc9e00b536cb8cb07a826feb227e7)
(br 182
(pk 6 19 0x359ff940f662c894bbf3c16010a7542196fa3c7a0b4f5fc3e20896a3bbd53d98bd78665ca8c6c9257227)
(br 103
(pk 7 23 0xfcbfbc947dfb3c3e9371988fc26ef162fe129b8634c702b566a4d64af52ca49faf7314a2f5a006bf90aa6cf40b8c2757b5650e5549bee5cf2519943b417a5babbd47098b7190d476cd248fd2f79bdccfd146976fd8c9eb9)
(br 163
(pk 6 23 0x17ca0d2866a3b37bca5394bcef7942c92087651fcd64c46f03d7af7656daac19acbcc6f1f)
(br 165
(pk 7 28 0x7d8b8cd1f07c6ff96a0a5fd89af0e0f9faa62c1fb71bf0fc8b68f92990a1c3f629b93d2ce21be6aeaf44d6cd1f8fa6e0a87e38542e17f3f0fd8d6ecf092a640f2157dc74d95056dacbdd56c5d928db5d9eb93347ca26aa38140c2a17258f217b4c57f75323def8e263355fd6445afe649)
(pk 9 27 0x1332bfb59abf98af52e07a6e130531d1ec3c847eefb3d87b1905878916cfb6aa3b69a41759f7f14be4365689fad6fcaa64acabfb11d4701c06c3c2813940aa8fa9f66ab5c9eb72966d586508b1b7ab8c263212c9406e391156641d8fdde22977980eb771dac27fd8fac8ab656fc588a66937dbbc2179fa97d53d789e38cced050bf1f8fd3344ea4c6409fb5cd617b493039afe7de7788731a9f26b34848890e66793e93d5663bcfec52da3e27ed82cde0b27b113315a63f66f898c65b26dace39108a6e3c99ed1485438a4cbbe7901f1e03c7c934282af1b4db87989fb256d8de2fd0e6b1130fe397c6331d1e26cfc268bd3728a660da1cc612cf4998e6b0bda498ca5fecda3f0bde25f4c7e222d81e0a072a6d3bcabcd33b2290a609ad42ef06d6458ac863c4f079540b7407e6b1705dee4324d1c15fb190b478fde55641ef0ff662d8cdc47d8bb9)))))))
(br 109
(br 125
(pk 8 35 0x2977cc6c72b517b9dd5f6d7944252e8f759a6fb7582e6b4238c3951bcaf88212d17121b8eeae70949b231bc2b171af1e6d39ab7892cd57f0f80c1607e1487687fd4074bbadff53eb25471d78debfee91e711fab8e2dfadd269fc863f3182b7d9830baeae755b0c269b668e496eb053ee48e3ee211ff5d471dd52c5cd6571485e4bc4ebc30ab0634734fc71f74ddceab0bad737f0710a7caa6335a4df62321874770fbc5efe62b8fcc6f3259ad3c57cd4df1c90f0562e175567e0fe3f75537b8ab9af3ff29479b885cf02e056b9d)
(br 117
(pk 8 26 0x31b5e234f7b92c86eaeb61050cc19846fa7d8b59319c752ed047c766a05ff4a64c0bba3ecfe1a74af728d24634f1a6932a97c863ba04d2c30a9bf4a37c291e9252ab42a2c163313c8c539229f73ad5cfc93f13743324becc6f17bcfb89360a9d6177de88dee3b0ba9f259a94b3a1c9f4cfc6f34fa849a5bf2b4c3266b5b8b66f8a433fb1058ed4d3431874add0cc5a7c2759278eee346f439832badd3eeb231b64efe75afe4b17e2647b19f66325bbe6b62e9b85945cdf2a49a1de2274784aca6e6fadc5b35a7c5419fd98c4643713ef9f07)
(br 103
(pk 5 23 0x630b5fd566771d02175b5ce6f82b3c4243c16de9d30721eb2ddade6f72493c865761)
(br 163
(pk 5 15 0x2da60cefe9747ac87d9ba53fa573882814e2b782b5960e4669ed34e6e6721)
(br 113
(pk 3 6 0xa532f2b2bf92f07)
(br 194
(pk 6 23 0x262371288deeb355fd92e721755bcd6b737d3a14f52a9d27a0586d764bbef1669832bc3e2ffacc7839af4b2489cae43)
(br 153
(pk 6 18 0x14ae21302e14961337132fb4219cd09423038e2da246f75119537ca40bb4d46f1b5c63db373b7e17f7f75648b5b9244e57)
(br 161
(pk 7 22 0x388c9f82dc7694a2416466dffac942e9576f1ff6af830dfab09b835bcabb7039e5b5fa77cde350b80696217fd38adf9e5467edf33c88c233287358fc9601dbec97b98e37e3c39cd2117e1d6ef50e56f097880e87bf854e22fde33a49)
(pk 9 30 0xfb67a7c7e7d328705dae1cb3ede4333c599ef217265bc49525e67d8f86674d618f26118fb8926cf0e87e6c322e871cfab3abada65a77d8d3bfe9ac174ada42ab61ee76685d3edbef33ed0403bf9369edd4f9336fdc7b4b339c8c522ebcd3a2e63fc333837b1abe6d16c5fa6c2d057f1cb25a50baf37079e4111d594abfa5d08f34a19abedd4131c5b4fa3d869d7390b35562ffa8a57d91fe7074eb3463240bc1da1c85e6ab1fb9ca523b730d1edd3fa1758780d3a61cdbccc1d0b349e353f13f9facc8d34f80c72c3793199c37d1a0feefe781fd0849583b1dad32307336e6d6b55a74abf343a584b09b9c6f092add26e373a6fae0e1f4f865f646f335826327e4ed59bf6f0ddd323cc6e7ef93d2e65057f34fac48e337cfc822c2ff4caad0bdaea9b3e5d9746797e7ef1a2f13da46fcbe1fa67d671a34d0be6e1916698930e084f9f66665bf515a5f6305955d62620899194a829f5134dac57cc85c3ed16e217ea7dae97f6a0a1cd69b94a266deb3ac4a1271b19b48ca54694b9759ee0e4c230387e12a0fdb895)))))))))
(br 106
(br 123
(br 155
(pk 6 21 0x41248ac1e3bec7e174a591da4a05fd105c3aac6989adc4e6b21b8d1111b0c786646fac65c60f9f4ae9d77d849270bf6e4a0a4d9a2b32f82c5536af04c160481cf)
(pk 9 34 0xcf30a1c641d98a5f31cd27d47a94fa4c9e8114fd99e0736cd8c49626499c70313c0e0082e77c7200a59d5bf95ad0bd63445cc40174e46874d5532afd990292e094ad27dbeb0c0b1e7db69f59e3e9f04ec9f64b4914e116368aa5eacd5349bee3b099f5a617536b78a73d643e49192aa7c4eb33082a6c9f6e7d8582c2a4cfe85d3f33c67dfd482ac9aac3d615e7eb7e9767dfd92827c7409ad36b74390c6f094072482c2acb0b18c638f87849da6a1990c729615186c960601496c62222e9bed8f09b7e2cdfa951f561ac928759c2cf9707d9ed53092c3e492a89d6526c56f0a859f8aff647a7e5063dad69b3936b8a8b24c89be0ecc492514dcaa6932b500f8d2edfadc5b059f84d029f7dbad7f67ff8641270d289257bbe8161ec963e6e1f14b10ffb3752fe8a45d358a489aa331a63376bf8eff01dc66338cc2334abf8d7ded5b8e35ff7d988b0647dc25a77bcdd657f3193cd57f8880efd3ef3c176f19e961f7f88f59d6865fcff633f309490d02e309b0f18d2c5b1f962b315fcc3ff558523))
(br 163
(pk 5 13 0x55f516db15c8d14498bbfa953a55856d27515c453370a3ff21)
(br 103
(pk 5 17 0x3754846157f2112d6fcf4799e82f1d45b18632bc611fd8174948603409249e57)
(br 85
(pk 5 11 0x17f67b5e0a11c1c0b3a5fc966f21279aadaa5)
(br 96
(pk 8 25 0x1937f1e66237165214db695e3197d6e194b5211852d380e8a00f15b65ef1daeeab7112b8e2a4c1d2c53947d00e19bd717505c33166c58173626c5ae657ab3aaadc603b5d15c71dd81795d86bd34fbf8be1e7d3067f5c76ea3b90b176eb0c173be96b7112ba74abd7692e4a2acd3bd293595ee20b8aeab71c70730f2257618a7fe8a6de3e3e8faa5956f51dabf097df5c5561f01d158b9b4cade6dbac310ab83fd6b3f0a4c865c40745109f51eab3f04f49453af7fd358a7174f011d990bef94be8ee6a4f11654d9c47dc973c0c91a945679e95)
(pk 9 27 0x6f88926a49b3799e5337590c5482909be5cd92b2e8e7a87ed64f01da605192a6c44b4a611b557f0535e8d447ad30f5e2beb81489486515ad4f266bf94b1764a239e20eb4fc58a4d5b72281ce791bf8fbd69d290476db2847333199f6e3f7d8f82329ea8f6db1737da6421f855bdbc23167d13057d8de7e98aac03db987e4a22d6b8d719ae1f57846931197cb73f190fe2b3dc4a89cea8a589941004c1893e385c071bfac3211c2523ec909aa2735897144463164314b88eb2a8f3f04c3931a95bc07110f80c57c50b4ea0486d7bf91e161f236c6e36d90dae7101a055f07307197daac3a6a80e6b6990c57711b371161aab9c6291e033f33e6c1f60e22c995c5dfc52960b3898b8e0b92d367d6debc4b0a759d198ae6562ec1d8647b4fbe338995d3a4f6bb3cc6d78277f6d854d8dad8f2a9c5266bf1db6df9bfcf2a73322f52a7af2acfceb056e2c38b3e4d1e6d9c962b0568c719b1c733d471310597d49044b71baf7cae714eadc11d9f9286b8b05c3c99a92235e2936d482e29996e43d675a0e18979edb2dd8dd47caed))))))
(br 161
(br 88
(pk 0 0 0x0)
(br 94
(pk 5 14 0x25a939d583346b5ad7833c267453890ae5bacf)
(br 196
(pk 6 21 0x18dcd29b382a39525873121cc3825ac015e91f3700e6ee9d04a9cf2383974e54a32def4eb9acf32baa6303de88e469df46b1d39d07dcc862c1f917d9a90d065dbf3beceb7a5ec249)
(br 85
(pk 4 9 0x2bf859e7133b75722242bd)
(br 163
(pk 4 6 0x1a81918c674ce42dadd)
(pk 9 31 0x2925a91180f9505866718c7ba78f33b54ce8fcac379937314b18918c4cf7c1cfbe8f971d54c046fa13494976e0b0b8efe547b0fc5c9b197390bcd720be3b46dac5ea3d7f39e88e292223d2e0095e9bb952eba9be0b909d5a22e769a51eb76684c68b4be0391001478b6b7170e8d9952e228d90b58d2e301d9ab70b339a287752336993f0c94a2c39919aa0ffd2a294d92cc59e09f0660c5f82e03b756e8a29176f11e6d3f2abfae4442339a0b24394b7a215ca42dd6794819dfdb409879b4df5ffbeea2fc44cedb5bd6edd67eb83f38d6216dffda0dcb6b3b2e4e4511cb0665d37a3641579372f94a37f19dfc948423cd2a41dd4530f039ee7ae8162e0bb6dc4ea77d2e74335ba5b9f988eea9bbe47a5d8bbad7f7d7991e01058fcc6bff4f725c989d7976b3b33b173bdc94627e9c873bf0e54b9e6cd8bb74173efdc992e8bb3bcaffb040305dce191e0b626adb1c80247ffd77d3bd4dd297280282c7058440da4ac94b9b3c16c5aeefb0d08abc96de01b0de6e348ceaefb38a68e57fc00d8792fba6aafd283b047712e80257e72f367dc99d86b7a5e2328c4b9191a3bb6c2e7572f4d9f4c703c7277e3dad6bd868ada67388c90b7573c7))))))
(br 103
(pk 8 28 0x30e8e27f754fdb3af492221ff3f987b7f0ffaa6e6f8587efb396d80c51d7a4b3f59018890d2f37f0c0300dba0f14f9a4cce390fe100dce97af4721f7dafe2a2ee0e60e5eeea5ec34f9bee71cbc6e43f738ce61bd0b08dc94bce83838463fb7972671eb9fa94a72f17d308c2936187d0eb9c1ec9acaa2da7dce223ae8e7e7d7d8afcfce437708e5cf838b2e52509b41ae984dbf46dce930fb0cfca5dd23c1e811c80f072959cd6169e3074b215fcd62216e74f9a93cc1edfee0c1d26da5507adf67edfb0d9d99d536b5aef17b94b8487943f10fd9acc6212bff71631b388b0b2ab80793e9584a5d6a9b9c924bfd9ccdad69b5be7999c2d6e1d479bec2876e9f9b44886e4ae60f6fab3ec2417cf)
(br 117
(pk 0 0 0x0)
(br 125
(pk 6 24 0x35e3894abfabc51cd6e37948d48cd245ca1cc1388b189c7ec16965ea292f173ec2c46279cc72227db89be71f6ba9f950fc7eaca5f731bade249)
(br 88
(pk 5 16 0x294f51b6199c770ea02390e6a4c74790bdce216eb)
(br 100
(br 116
(pk 8 23 0x6317ec5424d20099d1e7df382bf6bfcd8b66daff3e25b5e15bff541618b4e8a4b22cd662efa6c8659eacf4e9d4f5148c29d7a74869f71d36ea8a7df7c9cca05ebd0e0ba7d4ab896ea8daf486db47b8e9f4514a352eb705d33c1cfb5fcb328a1cd47316c6a01754fa082c8cae7e366c45f8b63f2886f2737c65150e8f4fb88e2d7a5e6761aca6e6bc8d1e1f4da2a4825d416d5649b23479afbfe1)
(pk 9 33 0x5a5f7c2a166fbcd028d80cfdaf6b93e736d17f27a6e57b28c956db5d0e168108bec640d04d78e9aa6c8c7a46c1c23d787a96f764856021e87c727304ec827b53e9793d2f95e036da0549af274e8478183d5cfb2fe7e4f8b42067edaeb71101c3e578024ec7ec1caa74a2396da3cae9f43b382589a90fb7e123934a7c44d4df77c2d6f6f0f4efa5b6c07114fadc3f9e3073d430fc9b1eade999662d8bf28a1c171f866087b7f4bd86a4dfa13588ac89cdf7387db4b28f339b99be4b2bd9ea9b5ab76d61baa2fa8751f084c47efe7554f349fb701f6f05de6099f82cc96583f7c4bfb12cd4eb65d390b347f946235efc399e46543d9d3be3f5d101b8e0b5fd087d5e2854264b358c89c7a05aff3e9bb2acb6c3e4b27b074ec501b3cd6a9dd02336a13389af5c6b2312209e79ad3ebfd77c1598302608b4795e6b460f0f2932548f97c3f8a81712493aa515d485e1))
(pk 8 38 0x14a710fd8df697314bee75bc44af71b6c06b3a6654b30775c5329cbd11f66349b9c967f74c72eb29004d103df4db3e4f289a70123df627a5a100b429f25e9fd9bca54b93d3ed47da1826523d01279c6282d0ebc75e5ea09783fd93714d424c699bab5f7f1ab8d3eadcc4c61ff58277f5bdd53729628fae23180897ce824f6764625885f5d421e968f0ba07a02ced0728e49f865492229aa5d644b6237b4dd6822315e6639b0722b88e2a4c655ef9e01e14bc3f035169b5b919ac722fcdf33ebd2eeb0931059fb4f2afe2cb36f446bfa369785d33b5d3e5179965a95c9314239d1d7ec60cc628452d2e82234e8e79e1195d3aeb71a811f6545b7588c4e811308f3c238a9f71195657f4052f00e3db35bba99ce22f08cc4fdd)))))))))))
(br 132
(br 155
(br 94
(pk 6 28 0x1c74da6e12be8663b8d028d8fd9a395283f1cbc8505f3c9e4d82935016514be4b43e13559ccc667da26a885b7226892ba2905e4a54acd29c5b3205ea0090a8e8f)
(br 158
(pk 8 29 0x80edc269b06d9b8d5f93c6514863f2ec673d2667cbdbf1348cd3b20c72bbb860382e576533bc42a4f3336db47b8d4be4940a6e12a8e024ab3c5fe99b42e27ea5287107a9fb6649b06751f98313a1f09952f7a1dc88076d5951cd35dc9ba88b5a2882df0566b43a6ea3b699c8c1575a524a05e29d45e4f0f95c07269d59c1293598af6430e77f960d371d2b669d3068bc9a3fbb294e5ba6ec0464a80f478f8670cb2539e574bc46caf1338b)
(br 170
(br 97
(pk 6 17 0x13667ab21ef31ddc6abea393dba1bca73de4976eb3d8794f3726ccef24143d649e525403b06133c8b)
(pk 9 33 0xc9e6966c866f0c3e464869730737b463b1346328a97613166a1e03e3ccfea79268fd2e120ad1b4782e398de60d3b29464827331799f460d9e7d64d5af40f47f1a2af6d4acd2bd1416921539baa059ec2cd2a1a2565d179ac5b00465c767b6d3a306d74d0b60721854df6261ea16cc45f905c2852b5d1fe40f2a7d4bde64d4094a66bf38d71811cc5c643dc68ee4364bbe6f0a98a67b4dbca37c274a64ce859ba7340c39d59e32ae276a9af6be790cd294b6c07a4a1d5f31d9c2095629e3a952760b8e6310b478981ecf0964d90ab823798737f2298703d4e0072a4ed84c566ac15ec276161200a05351e7b5294e57b90ad1c0cbd82b9edf71a624783ccf3f59a52f49a8bd374b888b6c2196f90c7e6eb14ec2b9afbe03b8d6eaac9a3f00819a5cf006be1b4ebc79b2698bdb8d0ea6fa8c79b7d8e0763f7fd6bcdf51d493c6be8eb0bda8c013380e494095dc70e1f9894fe46b374b70ff8f68021d01c6514d6eaa98535256138d6396ca9b4ee718fe1c172bedd4d14a7e00d1c1d433d853749b9c185f248ef6434041d102e012cd3316d0145f5665cff4b984c1cb))
(br 194
(pk 5 18 0xa9f4a2d0bcaa5bc17802d984a03888482e4d0b79e4ec0f31)
(br 165
(pk 6 21 0x58dda64c43ad743f90c6ed8787d0baa8e1284c98556cc25f3010861d8e65b0bdb28b40f053a78f)
(br 173
(pk 7 25 0x33c0116d72a3a75ae7b0ae102d96f7301da7e4d1966f7351c0f27681610a3a30a2754eecda254cc1fced3a7459e7e88b8bf0501d3309746f732762dc042fd333205bbb6b87c7eb9d1a9cd300c147976d7ca65a0efc3082e8d6f09ae5e2ab01d33828610e13db1067689)
(br 177
(pk 7 23 0x16850b26b4d9be5331f99c163fcf0f95c4df91936899b5244d68abe4de6b6cae731a8dd52d268533a1d76cf05657da699f98337cd64f03f2c162426ed3c8dbe6766d920795e5516d9a6b216dadef3049b7cb240f29cc4856f133395f09840eb90fd3a1347)
(br 179
(pk 6 24 0x29975e909ba5413392bd3a57659a44d05816792ef6306642ce9e4f69a60709b5662bfd659ed9ed340eccda81718908227b55460cb62ac2dc8af4f)
(pk 9 31 0x3460aa4a67c69a648e92511a7364be540b96cdf2559719649973eaace613b7c423e1cc74f2e5537caa1c4c359bed1cbeaf3759c09c15ea3dec97572ecae10950b471a8f2d7680b3d94fe98ed617ac565567b342a7705c5fa3652dda5e27651fd391a6043e0982a9f25712f9633b3b1c951cf4c0a2be9c5e3087e6d9a2fccedd46caa274094eab31d924aeca8572216eb0c3f4731c5beec7578d5f2a5bc9ccf34c2e735c977470281727e0bcab04fc3465f6795d05845fa1d371bf183e3f2ab4157d5371d17b290850f9a31302bdae4bba38b0132d6fa1da65165126997a515f7d87abe4dc787f564ce0892cb85a243f0b859913709c3f70a8a6e9d2398ec5cd478f2e6a8c6098ed1ae50220cdf19854edf82459e5a4827ea38e9f28ca5ca27d61d7d3452bc98ee9e6c2d3c2eca7c95c3e4d33de72cfd5f08b8b176654e7b176975c9f94e85b674e427b007085d92e7eb75ca5fdacec14de20391ac2df9176ccaa87004a8f4c0cf9ab04aa7312edecabafc012af7e9758d2ab4e08057a6dfba7439ef694584d2b91cdb326b2d05635f4afc4869a1c0beef91365baa57b355f37e6e5d87e849e97a744e134793)))))))))
(br 153
(br 151
(pk 8 34 0x63ed05d65f2e32891f2e5cd9212090acf387ebfa09a2b2fa6df336f7afe0bb45c292c7e7d21076bd55b172feab1f90e6b8c6fefe3f8ff70a4736d13673f7619abcf78b65c9fbcc84c9dd12525b1771a48731255cea04c4bf80ddf960b3535f2e291e3e66806a53b765da2ed85376cb3255bd853ce9d1125259a87c72c355b8de6bd312efc9be9d03ccbdd32e5e5fc2cc865ecbbca35421396d3c6d4173f7aa806cb1f9ec5b57d1e510974e9759197993c89159cab2ff9651249b67368cce973de1)
(pk 9 43 0x23efb4d7f59794dc776b8f55d4714b9c47de7d5e9084c13d58530a8ec4a3bca484e3d43dd8eb96622db6acafe9b51e2866ab89cc57ad361a3d6496a72487d762cc216446591bbc443ef7214f016e95d3bdcc1583fbaaa659918511a2baa1c44fd354698f352ff7a70973b3b2b7694a1f194574edf8b6db294ec03cdca5bf94b04e38e85ac8d403f2ca47c655ead1b02c8d040d178c27a7277e7f31cabc31460d1cb46d3a1d416188afe16469e4209c3f56198a43765fd4aa9a3d865516c44cfe201e9823c28b7a5595c4e0a3dcd51dec779de42f7a524835efc94531d951e06c5c97d1c574f29774582e8d8e4447a620b727388c5c8b4791e4dd2dfd01346f452eab3e80c8cbf9dc176365fc468f78a925837d2966f17b9f556167e0b33de08cf53785b6220baef89d88bf8fee55c3fc31a4aa7286aa3b3e8e496dd031f2ad3cef80bbc705ffd031f8f533315ba961e4dc463e01f78c5b70994a5debf9dc1755c6168cae46b24f77b8d7f9b02d3ca4032361235c6439fa48d9b7e2f4fc819ddda226a3f1bc6d03f211db847362be121fbcfa01a4ac8aec72c77ca6ad72f673))
(br 161
(br 115
(br 166
(br 118
(pk 7 23 0x8b97303c0101da72f6d7b93fc6cd51dcfe9f4f39e3ef78a8274ec754757d7460902c72af24f7afc2bf276fc2662db43f9414fe6b3eb3c71a076b6605dab3dae2a1ef95bd58d41e31ebe4bcc7793d8b73a8f373cc5)
(br 78
(pk 4 12 0x68f0bc519f48dce8a22162d0eb4de2f7)
(br 84
(pk 5 23 0x276691a0388ad7a3788adc9bb52884a168a6a9077e09a96ed5b9da6f108d8e6e95)
(br 170
(pk 6 24 0x189c2f29979bbbd6fb4f2dccc766a8dddac700413317e92fee6707c679e9cca4a9fe8c61c378928564ba7643236f2dd824b88ade4d531c01778fd140705d050e1fcabe70b)
(pk 9 29 0x48e35358882b0bab27709aac3e5eba246fbcc7156e8d538ed40736c239bf719172817f061174309cfcc27a2255b8c59372f274170bca8dc18ee63b51a1dee5131111eb743ff913b5663a362aef3f444d487720d64e6e6038f585456cf707371f88b4d3b3cc5044d6d502cf4e9052f2f57c57cfa30bc69ca20d9afbf7b0f219378a237efbf36d8782e8aef9fc82873ea36415cca2b76680717e0ba1cc77e5462916ef25f727bc5356af6602705735e8f3ab9bae88a331da6dd20fb9aaaf8362518ec5266a3756cb79b8c1b67cdd87957847a3b90d744fd156e92f11597a3366f2f52295cdbacf7b98ec3c2c49431ac457c60c6b7415aacddf7111e98e06e5e147b625f23f5efde6a9a8c864be5da679dd319fa12c1da12fab2ac4fef04fe8741b57cfd00af6fbabeabdd3765cc63f5a697b508b98ed7799faf73e9ab7b011564df19498b5c45e66b9e85b5f21cee14fbbeb3cc3df153ded3ddfa55bcecc3a0b93b19fefa697e9c6e903e6bf46d014e8f44486417d4fecf2e70f3ca95e99f5667c506fc4101166b3e84dc6dfadd3701cd8acb4c7dc9b85d9e9fde22a3d83ce02deff77065212a5dc634ee9d8fe1d559572f26e7f827b25f84ab8a7e9aa01)))))
(br 117
(pk 5 16 0x186cd31db60790c776eae8abf38378c6cf797c10ea5c4620ee95)
(br 158
(pk 5 18 0x14b4dc7bb047ae9cf67d60cfd1dd0297a7455bf21ed)
(br 180
(br 182
(pk 6 20 0x3555a1cd50942cc7dddd2d5b98a2f3f5d3a74f687218caedc68f4dd6a55e5c118e54a223)
(br 198
(pk 6 22 0x17e41756b79b3d89de6234b9aa7943c7a24a0b10b986dee3d3550445c4774f7afaec63b655be9ba231fb3b57dfd16ca2d3)
(br 206
(pk 6 20 0x64c716c13128b84c1b3f7087bba3ce13b9aed51f4a862e3038b6612d40ae734ab7b30c39ac132279d31ec4f3745)
(pk 9 33 0x71c13d8c9ad0e1bd9587ea3295fe84af32cf7734d7169acf631876fc59f4fc7202d5047309b99125ddccfa417ba3f904cb3687859a5f8f23985fd3aa97978dd827b90c117cdf25237b8d4be3f4525f8d23b7e6b9b3557fa7f4822641cff572df1d59b096c2f05645e638627eb83dd4bc6537e4e0c0e79ea8dfb0bc79ca6b2d8c722e613f3e91810fa72cdc66a9f5b704b5617af4159043a26a80edfb8d6178bf312cc15a1f5cd62a7e47e7d4b8de463c988b6dfb8d026b67e57f4f64e31c3277daf845b11f28d984ee7545b7f47e7d3d9e8230f65c62d137d9a2fd0fe5ee7b3bcb403b3459078c37f0bfadfa2cdcea8541d143824692eb33d82b03f911d42fd462335a1dbf0f416e6b7cf64b939fadfbaa436765b3aa598b1848c5f8b697859f5bf7f58ec8bcdd359e89ac5be4cb2f77cb863b5a36827e91957bf03654f6316113b8c262fc071bd9f3725ff716ec18b6a31c6eb56a36768de5408a9a8f0dd505665e9d2f095bf679f6be4042deea3b3775c31a34e71ef47a2a9d40b3c773ef375fd095d38a30473552f3ee9905e46b3d889570465028a4316bdf8ed367665af9f4179e71fbcf2c715bb))))
(pk 8 28 0x976b09b8dce438123133590286223f5b858b34921e5ed7cdf5caedb3093ba41b93dbcd9e8121aac64e3bc89b536e2b136c2397a9904e763a64b8d60efcc2412e66155e5db676af95fbb64b7ef167b9cb630918bf6fc2758d3760b660babed46dfb1c37781d5c8ee2d7936cb68dc1f70ab3c9e91b7413c2739537d5f6cd8b4ddedfaedaa37cb7db13b5c22b7ea2b831682e87099ac45bf1ad7da8cd5510839adb23356917bb625)))))
(br 100
(br 166
(pk 8 35 0xdb03d01295e939b774fa3357339005e6f70c4e5073cdb3633fc873b52edd79951c7f2792af73ebceec4df91caf40f2e639cbc874ddde274e802e3b3c173d082c486d7679cc4456e4dd150af98a0b775766ef16dcb0b6da8c2574e43c39ed13a4735183ce9c7447dd78263b5ea3d7fa5137e016a9de0e45a2bbfc8ab74d5b7837fc73d9781c44d6132346f68c5f82e60da1793fd095bf799b3627b4e4ed223aff4159c98bb5fc5178b99683ddaa267de92f0082712cf65e6b9723c0c6ce08b5d3c05ec14b3f6bc82e2ab7a2adcd7371b5ede51b05d720365b85eef6b9ac56092edb363577517859185439986ec232a4dcbc7ab917b2f7b3c80dbaafcb66e11582be48bcb95fb2ce47e115c5e1180497f9a024dd8ecd57bb520bdd2fce1af7b9dbfc9)
(pk 9 31 0x46e74963f4080c2d9a676e9e4e61cc06f3005ee512d216a41ef1e882c4ceafdeca52a31df94a252bf4bc56e47b20f3b28c8f596c3d51e0738f71cd5f225e3c825694dd47e5356763c951cce4f2ef05662db2932415120fb94adb40de9e472ce1736d9cd94ce0ae02790e60e785a2a512965b932e5e0ac14bdd92f1ca94450e3f12f5cd94730492f3779e976bbdb7521b478465ee22c37985b34733a8e67add67ae4392aef1a63c4bc79a725df4f2393c8e892ed415a3e033a0ff2f38722d2494bbd2f5cb2b6d1e8465bb0e4adbc04b84d5754865e2a1ab125b46e316d9a330406ea162d10f38827bc1a2f08b90baa0add38b4cedf951af49fe2f3947bded451e645e7a133546f47b5ccbefc23be8336ffa528663fc987cc75c36a9377ae730d88cd41616aee9e4074059d9aadd316a6e8180f7994924ce68b9dc67a54d71eed81afcf1c06b7b5c5587b42ddec915e378fdc73b9b518028088ba5ef33c95318f33c7b4a1eed9cc1ce3d4ae3dc80177dc6168bd86ea3b98495525195b875c2f52e768d9ae32488b9e8c42c7b9e66956480d1ef6750ab3c7a07f74e439eb105c2c9bef857bc693f739538be9504017d23))
(br 125
(pk 7 28 0x1371a6693584aa98de59909bf1e634560f6b7e4b16ca26ae7075ee6a8d94a2cd6d3258ee3f78a3609a1efe03f763f87efa599cd9e6dc3337be52a11b694a5bf9095825fc8f0d12161c7945053fb3b57c921354d1b6ba03b5bf16c965a6b2e0bacd4321ce72cc590cda0746d9ecd249197fc5c18f366d425a23f302c07a5412166bc4f780ce98bf5)
(br 151
(pk 4 13 0x2c7357ca2bf8ab6d2f339edde6fe3cd297)
(br 163
(pk 7 30 0x1dd2a09fa1d1bc9b0da740f312aca15c3056a63def0b3be8e24f7c6595f3358f27abd65d4bd8662a2b71db6f3345d54765eb918db4b01cc1a74a501c7ac7f755012cd1e16634116d5f095a6cd6d9839b3982af323670adbdb314a15cb754df1cc7a46fa7b21bc485eebb)
(pk 9 33 0xa5bfbe8cb1c7dd5bdd52c651780e1d676cdcaf36b80260cce0b8aafea3bbcf646152212c01398f674840e78788dbf71989aa00b355f095d58642f131b9ccf957f16153523f26709b7e2d82e6dceda8dabe7d04655ff4251bd87b4fbc72db0196fa3a05e69789c8595e27b2196e4297414e9a4a5cf763d490009ccd69b0b01afeea6899c62b72a4ecd2e779b6919f5de22f12151d767e619e48695014ba5e79233a9e4394223a571d2f3207a04032ec5a93cc508873f29711b8d2cb7496d9764b2497f8ac4112a327af33bc11d5f6d82eef5ceff100bb75ce54c8880de2675d8eed745cb2ec2c44518977ac3338e632f111bd8bdcb10dd94bbc9cbb62e52ef8c8f5df3a29497e72852858b659adc0775329d29bb00ec49227194cac5df775f28b6cd21cdfc0b425f816a65e37e2cc5953728bbd8659b6c5b34a5fcb345fc07e4e61cc8cbb009e4a42e217b3cf89e716df9e02d96ec92315da5e5173b3bda1f6083634ec3ef3be8439d72582e239e8a6333b7547f7))))))
(br 198
(pk 0 0 0x0)
(br 158
(pk 7 21 0xd19b7b4f757618d64c64071f8a8070f8fdde2704cdb1ec3bbca2fba09b3855be572334f342a3d779666f9b69afa1b424fd68de2caf7134d22091109ecc860a91b2caf1451d34584617d5df230560fe12aa659b689c2d0169b252f7887c72574e99db37b)
(br 173
(pk 8 34 0x2895f25392f6b2c4314ab659197794820f2df653e0bbf80f3d26cfc3bb29966d6f3515d315f3cd65fc2f7e1aa9cdab79a8aa2e109afe64df9bf1637b4d87a08c92d96ff11bd9e459e1236a347a5e12aa62dac688bb7e51411cbc87b7fab6686a359e17d2129c53b51fb4d653e16cf626d10b4d0ebfd5e80c1584eed26123d4fac88d9e86152dded33778cb74df311eb2f8cb7d1d72e7)
(br 163
(br 170
(pk 9 32 0x37d8b3515e8bbef27febb29e837ef57f31872bcd53437c1f9631c5c4d1ed1c3e6890e79d72728f3a04dae329d3d1535bbe5174becb37caf02692998fcd4df13827ae4b870f8133d13d1d48ff26a91be54a2ea3a5ec346c3ecbe3b03789951afea2b77c3a7ebcc384b52c3a97f43784c074551dae3251c9c3b09c545d35ceeef0c1a9413bf9ea766c3bda27a35ddf2e830e4d9dce6134e3bdd21cf41d8ee2720eb89a74732bc88385e9296a46243a492c4c779e9f8622714a70f9330f6fe53b0d34646fe582747d18ab41754fa54ab6fa6c1d9aafecd0f89c13ef65b794701f561f195fc55fef203937ef5709c7a344faf319659bec3ff754ae1669d0c44d92de95e9b36c0e8bddf3f4f407a68572c03f6d2f97c925fc54d62b24626d6a7eb5c552eae7994ff828b925092cde959660dae80a2f2947d9cff158f1b49fab56f645e2a5757d9acbacad1a8e136eafeef77de4732fe9a538b)
(pk 9 41 0x529a97c137b0968c7e432bb25dad9b34df258ae09cded6ccaf0774dc767f4d50ba4bdeb2534ab399247e09a5bb6866dd7cdba53125b34047f3de65d1cab7d0f3ae9abd3d0f489d390c1e4bc1eaf517aed864d0ba57b5eac73b5b3404c7312499d4769bd826249c2f7ced9315c254a3909b04b368c88b073278f0ab7b00526177f8a36dfc9db66dd2baa63f194990dde5fe2b340f51da659a084e2ede18ec9d0e5b02a44f649996da3eaddea3b4d3627423a70f9a20b95cfebaa32bd294d0b5bc8415a2e5021dfc4c13078272fa691a8a426f85d248647e13de165fe8eef8eeff2ffe62da4d4e06dcba8ac8626a382e224e8a9309da39bbeff1dde657438c92da6079ec2d6f16c5554da02c9c576fade7eb462b2fcd8f5263f7f98956865384bb242d4b46434d5bfbc1ea5f5bd4bbc8d1bc074cda31f90d26f3492ac7e1153a1022b5752cbcff4263ade3da38f356092b465c1b7b8ee2200a58bbb7936288472677b8ae423d43ade225216a5f2ca4bd33280e4969bbd4745208b21891b41ed299d922a4b11712531970b6b84bcd5f9aa26dfeac394900407c531c2a85fea3bdb5))
(br 169
(pk 7 36 0x559f24b1757ede59b2a3c46b76589cae224d094111cc9d3362eab5e87c1b40b25bf005e63926a5dee97902db3e4fb4c8855adc85372c9032af2d76f28a1cede5a232bb3efe5398a8e3d)
(br 181
(pk 7 36 0x7f6acaf5e2f779098b687212d07c88df2308fbe19db0b774da253bf7f0ad1ca3f79240df2a3e165289255ec2b4710f78cdbc2d274388dbb298bdc9e50e294ecb311eb4d9eff4e948e6e7)
(br 170
(pk 7 23 0xcb09eeb5c3a573fa1754738efe65e7bbe67b380d728f1ebbc54927b056acce4371a3d9586dd09934c5963e04536f5df4dc5b4ccc50e492bcce1f1380cae3d1577f91ded4eff24977d471e90c9ae39b)
(br 174
(pk 5 21 0x2de662d90c172109a1cf22c179a35f31ab7dc197f323df880e9f1ec9c9acb313c8a91)
(br 175
(pk 8 31 0x4afe9f6eb3ddee38ee101b263b5094c49e9d276df762de06f6af89fde3b97b3631daee383699a029d24beb74dd0ba1cdac26c5dbf4ccc56f7269965040ddcadc2766d1b7e3ba6b683edcb1db57a6e6e30955f39ce4113719539d72e30089a414f9796f144d01ac92f91713af422fb4013db4d2f115c84b5bf99ca56d42595516c6ff9c8ab7705edfb4c8aff22eb25984b5376de8267119f0df034784a622de52d2feae034f049cd4b4c807471bea7)
(br 177
(pk 6 23 0x2709a0bfcc71c8c7f72aeedd526dcfb4ab6ea7e9481f22686b5796f29b39a29694f7f1ab7c84aea38f572cf)
(br 179
(pk 7 26 0x14e2e44fab0f98ecfdb9649b60bd9c69a23eec9dee09f394b2e558279f752f23e7c52fe8c7096d4bef48227079694f7f051bfaad2ee9d650406671329c732ccae3df2ca3ca6b7c57cf21)
(pk 9 35 0x52a8ebfbcde48d899f50ecd05c644dd3369a5e5595478e54acb5d80c1fdac6bdaf21acfa3d2f794107f3444c0f0904dec929e68b9c3e5cc1b71d9e774d731c5d4789a8792472033fa30664a45ed5949cd921914a693f34ab9d3dd961239a3d9d8e74c345ba9f4a2693d3a8f7d13c1321ee79b291966a04fe8e7de41094c76cc25bf4b9ee7bb74c73993e9a4dbfa35f89c766e4a1749f0ba0da5c279c29a56bbe967249babef04e5e3914818c72fcabbdb91569a99a75ee39a9482bb6e98fb60f0cb65d6ce5e6ad5a5d651b649c70124add723931c731952a3dec9c6d47af40f4ddba9eff25eab6b79b789fb2bb4cc57817356acdcdd55e84d3715fb561799da964fb1e4ce1cdaa53d8f78b9acd50e5176fc9c0709bb564b6d9845db5fa4fa3d6f1236cf9909b77c06c8516ac3d6f77accfa1c6ad6da8f79196cefe2cdfc4b14b410934b6c85a2633948735a9c77b0cab17798e492db2bb2ae47a036589c9b9e38efe6b09bcade6f909ecaa2d9a93ecea395c7acf26b1)))))))))))))))
(br 117
(br 135
(br 155
(pk 8 35 0x4df5d293cd28a51da2da1caa810ebed262334dbac74f852c78297b248f15079ec368a4ffacd6fb970fe7cdb0e61e6f24d2ec4dd82847195c30ab6adcc6038b693297d9ad3ef323d144ed19ad6e80e177a0b252f1f07d1e93d982629873da6efb37d6e6b62e2fcee38fbca4ad31d369fd2f3e9be0ba09ec0f64a0586d99df4b1b1c668a1fbd9ceaddf1137dfee21450fe5d5c1f21cd613450fe7f312481ec32bbf0563c6643)
(br 163
(pk 8 26 0x31b6c988745b1311954036b9349c5edbc924d2ef11ca2e879e3e613bbdfe67150762e8f111dbcd4866c6b8d7bc84c3ff38ac7c0f12efe0f8188edfc68d5fe1f03cd63f119a6c5a2f7188064e2377c9bb6037fbbc3a2a637d8b662d1add272e7781f6f20bec462613a9c03c0c4ec3deeef4b452de8a6777cdb7cd76dbbe6fa6fa9fe01e63ff4a2724bc4ce033d0b2090885eebd5fdb6d7139a896f13517382c947c0d3635bb3ffa99c9aef19d04f50c26a3dd682379f45b09aa7b63f4988de6c378bfc554a269bec5dea4034137c544601d28d65ef130649b1bcd5f619a27d24bd92e33)
(pk 9 33 0xd5d69526491511ac8ee8db6d02c34d93c7a677896f2599d2edf84c9ecd15ef139a7ba77b59f63e75ba8a8f52f7f7998cdd2f51e31bb17e2729d8b826bb5eb19e63f4a4d8b05ab9c7de2bc6dbf07ddef10bace7fb742c7777ba9debfbc4a715573adaa110589de47ce7e2de2c1fb1a508f8c843f4b79b7e6b5ba7fdc7fab818c4c6bb62e3bbdd9a57063a5bf8b69a09ef36c36ebbc2eaf409b18fda90baa184badd36fb73b8d5cfd341f08ea6ef00e959243d8bb8e3b95dbf3befe35432fe5db7d4e5fceb6fc6c8da690e4d5d952e50e3f61e495bddf15778f44ebb62e169679bdc50a53ab77f623750b295a8bbb92bb12ef9cffc30f84e9a2bfb8a513cbabe97b46688ee9b61ba934ae16c64b847f6ce7e0352157ec57153f218f4c6934bc0667799e714c57a33)))
(br 155
(br 177
(pk 8 27 0x438969846bb163785f85374dd2b9674c179bd66b6ef857a0e847eea55e9f5e2379a27e52a0b1074da8727cb8d765153e2d98df6212f70e4c4608fad65922ff7ad658e4275e99ad3fba9a217bb69de7ea73bcef75b0cc6932b777055e8cc7ba9d9c1dd091e19a5e4d4fac83a845b2419af69443c69ba0f338f8b7b373504aa0dace1a95e2814e824ee3f02c398d3e11e4eea4dde6ea7a5e57185356f54f771a29d3e848f9ba576723d3afb49a020982b2979f6ec33cb)
(br 187
(pk 9 31 0x2086f8fdaec9976eea3b426b2ec58b6639a5b31053576d9add926bdd0dd2addd6ed9e1648fe4c2a163f4998e6ce087dbbd28bb75c7c51ae83b5372a8b66b0b3484a95268f5bb24429bb1d170cbb1f8587c3f93978e9d3516c926498ff523c83bab72312fa68ffc41d11a97cfac246ead9b7ec916db4a49ba55bfb92faa682ae11cf926a70847d9c0de55ae1d64a5f231fba97b26d9a089c23674398e574f82abf198ce18f4aea3448df629933aa5d66eca9c04a82e1752f4f8f32a37c38a5456f34bc1e4f93dac63817753e97c120a689eae0bdc363a3cc17b3b668bf2b9526bc67f1456ce4ee185d54de24dddc4bd297aa4a2d354d043eda9f07c1eddd2f2dd9cae5385534175dae736dd69b8ecec3a46becaabb4bec3d8b80e379ade21f08f6c4e05ea9f498cfbba0423f32b93ede37504aea523c913c52ce33cb)
(br 197
(pk 9 31 0x7c7e0a6b816949e3f4ffbcdd4d8290a7fdceff33be363783a9a9f87416b9f44d2dbac5cd1fa6126bdd8ddef4113475c566327abfff4dd7f45195a479f58e11a3d76b22cef23d3dff5e8ae5e74a00fde4d23cfd24214f1744d13d767f7a2157eb75283c8a7da17511a3cfaa5db209094a170cbd211f2a7b0fde2a5573ccfb4d57db3596da293e9e59925eeea82c49278b93e0f0ffac2a97590954daedb40a9769278679855e8149fe259ea676c7bb827eee7d24bde3c46378169f5ec7954bd0586174f60a33015a61f2a0cd3d9c6d4d924fd1b7a21746f3587c46673daedaedd3195d4e3bc250eda77b27774f669bebb7987cd32beeaf5d479d281e1257339a69eb74dcc1a1c4ffdb5a2b0c3f2bccd57ddca855276f36baa05e20ba1c4e6b457d850fc8a0f4d02a0a948c33cb)
(pk 9 25 0x9b98cb30e122d9964619a3c23098f92f11cf90e37c9b3ecbfb04c9a53b0cd69f278b6636481edd8226bc5ba9f0b865fd875ba9fd7b3e4e6edd8856414cfd1bd5347b2caad313f582bf77338d79675dd953b732f5e5bde8d63e7b14a67136eb4c3ee0d6e232a68e14fed04d54d962377953dd374461379d2ed6eec92ee5e4be0bdcc42238bc3338ece6d13850ef105df614423acdfef6e9dcddc315f2c57138cc52ce10f5b0c5d377b9136ec671f3cc1b0cd922309935d647eeebd4bcddd26824d427da4c8446ce9e1350a94ce144fd19f587368247f549db75b31066d8c9bd8ac83c19366ff58b32fc9f0384ba6f4389bdb2641439a237af4c18ce429f5ee98665b27d3612bac6f705e7ea4dbba0f158efa523368afd3098de4d6cd0e11d29b382fb0a41b92a7e36fb904eb417e9aa134dcebddc2d6515ee852f358eab3bbcf93e5b36c98af538afcb649bbb18c33e93d537564e5bbc7d47f109f55f7b829aa68f91ca7670fd14978f27f63499ec157a3334c842527f7bf))))
(br 143
(pk 8 27 0x84c96727564547c06dd0e893c7327be0ff884b1f6f833ef087be7f2def44199e7c9dc225c29edd699858cf3a2a0ee274941bbcdf01918dd0cd7a034fc5f72b8171414ea83cd0299c8796056fd9ad1a5e2b7617e3adf7bf8dce1645506ef099be7793bc5ee2180c7e29bffb3cf8d96ff7389d25fd84d644ee30d213f6e76fdbe62e5f95c4b39e75266bd62cdb046704b6fa750c54aef47adde4619c8e5d3ceb3388bafeeb4fed7415293d2433854187c8fe7b37c67fb26d64df61bacd6bf93614244efae73fc5883f73ad5c8c1776d98de19bab1)
(br 163
(pk 9 35 0x622abd3ccfc11c87bdc292e16f2ef36a3f3f426eb54c974316cddf6954375a938175a8510c23b5c62547e6f80e7d0a4a98e432a89f686cdb8684c6122121d495a63a36134e8aaec1d438fcfa97a5c970ea8ac4e4331c92c342efb6b2d1b1872e07a910fc428c3f3ddc52c3f782219309caa127d4dd057a638aa4cc6134eaecc4df61d93dd6ea99fa7d2bd1b18eb94afe469a1f12f25e35428dae67b9fa8edb487572a8c7c37d88d346367592bf1ffe7fbd897b77296bde6cd64b52689b7f248f60f2b45fdee3cfa3e8f8d59cbfeeb0d7626e5842f7076aec47b358cc0cd5e6c3395d372ecb2695ebb6e938d7cb43538f465caa25d2b41b61a90150954988d345190d965e8472ec96bb66bb2121b17dd789afee8f0ba268fa36ef8667d5299cae7bdb3ac1d0a6759528662c7b2688c26166a3390cd485bf149981452676219bdcc6b29b77bbe0387c8c43cbb7c03c6f35a4daf4cc070f91b776984db4490c93539ff7a65be90f142f46109fedf6ee16bd77de2930f88ca442bb6eb5f0e09c7d0e827d4feafdec03cd161ffa8ac1b4cc334d98e9dd184feea7050325cce7a6580deeef5df5)
(br 173
(pk 5 15 0x1fb733b8de246abebb318b7bb2c374a988b78bdee4317dd795d3e43)
(br 177
(pk 7 38 0x3742d962fde63585cb15a05a6cd277a720e76631af8c236db7c21e3bded1863dd2e6fedae9d653e6b0e1390db8270b2ccfadacec24283b6ecb4195e35bb2a95d3416598b6dac43e9327a947e04614a74d8a6e9bbaec836b211fa951ffe670cc0a11a9fece75d87446f713b6cfaddc9e5525a4c3e19a952f478ffac7a03)
(br 202
(pk 7 39 0x45e6a2e54bbd96db46c3a2af378841528427dde6daeff4d57cbfee9bb866f8b66eb183aa3addccecab6a681bbd46d095a97b2c53762683caf6aa988c634a8f0a4b0cc2a9e25b38966aa735e06d60287393a147acdfcd1092a8b6234cc3333a955325b5e1f8aa79ab5c38466a9219f5f269f3ffedd657)
(br 175
(pk 9 38 0x14a422d9ab75de3f6d6eba757cad03f9c9d6914dfc2407efc0ddebc586c926fdc43bb9cfc61dc7534dfcbc1dccd2bba57bbe52e9cfa9d47a943333b46464b0a932a9ec3eb20fdbf75c390b758bbbe97bc586d199d6e93344aa6f8f646f70f841b18baf22818a4335299c3e032eefe4e08f8737c69ccec30cda697b46628a094fddf2bd261d26a0d04d414cd7fb8bf4f3060bb0f290df39db58623871a745306d1829ebcad6e8de1d077dee357135158c6b153dfc54faefec084d5b56e3ba6dbbce126fa2a69ecbbc5c75ee91a5e04e8548bf7a2e392c24d2afb171bfeec94776eef13db0f7e7bf7d1e144d3f52b460331a7d649ee32bdc837e7ebfb66674bc855c6fd5c9f5e932bc3ae30dfba622feaf1457fb259f663455fc33316fc7c5ff5eddd15bf9d5da9c3663ba6b7e57a94a4ce8f25b46146fc83ce15860392cc36f904fdd39f4835f1365e934f8e70a4613b93189a1d52a3cf69f758ff8c0a067da78a5635759ff)
(pk 8 38 0x8ca8b65175afe52855902ceb0d2605429f66bc47a53bbf14826bc61c52afb52b8d06f165bdd769329798fddedd07bae6624612a9a290b691447aeea9928484a2fc7f6e29410e84baba63069d7064e7b8bd2a877e05d0502271f8b612f10ecfe9a345e6a9bdc46c397866a54799da30a030cf15053a5293738fd4e054522f1b1b586cc6ab3319a625531b9cfe356f8b3e32bd349bed618548d653e937da94ce8f25b58f407fe0d534e3b7fb2e98315bf848b621da1ffd8561b75262347aca7d14074cc96a539da64ed4a2dbec3a858673b0d8e26cbdac5376af977b422f1e51da59b3e9cdf3dc8cb73f08f749e932aa7d644ec47a1ad8ba7594fa4c46f76e8a8ff461a67e2d84aca4d3e6a03a668a4b6b873180dd61f71b5f7257)))))))))
(br 107
(br 177
(br 155
(pk 8 27 0x60da627c79ac28d9f4a8b966def05ff78c8b3bc3ba694e695bba74fae7dc5bf3ddece6598301d15deb926acd59964d0f9f607499067f05a0bc05335cdadec1f8e0b57b8d07317c6ab1348d028aebe41749acf65b098329cc5d5028aef199de97376e5150219c389a165561457975b28676c68fd972c64b8cc3f452afbd864c5ca698d1e6f1543335ee5e5ee12a5614785b12cf538dd53e039f98b240f4795ec5d8682eb69bed3e03dbd0e43c536e74abf361e4d11fd4ee55e781b67a789e93efcbddcdd7929d4a77dca1)
(pk 9 37 0x693598a1d5f52ed593d92c333afe7de791e5b684617699666dddc9d120e29d62486de22116d5fdd69a17ffb1beded322f5a089c65b5fe2316ef3cccf8a9b0b698593dc74165aadeed98cdfe0ba1c11cce81719a99e0ecd497f2c95c6b8d4a07917505818b6da12b2b7ca0b26f782c7c8420d364d4e19466a7659661f194db776d7535b185585fdafef23f19ade6bf7bc5eed33fa5be29081eff0fe0e5bd1ef267e9b5d0e3f111dd566b210b77b070588b078ae7dd07f83b3dbb9e8122c2a8b5fdde0b5398848cd3fbfcaf6d3479668deed466e583c01f37957f46966de2219c0fcb0ff50d4ce8f7bbedc75bbcb7c0716c2526bfbbcbfbec675603cf45bc5c51364e5fc7c1b4bd8bb0f7b91a1d7d98c44aab77995eb7967a8ee32d917f1482972695527e4cbfe2bc8d0ec2722c78b2acab1f79a4cabde7f9eeee0ddc0f2e9a09cd62293794d97cda1b3cacd14d377e699d1e53baa94061687089ee30e8bf1dd0e6f905e32810180eff77aacd34dfd8fcc67326c60e29a9be633581ecf75699888934736eeebb9))
(br 187
(br 153
(pk 8 29 0x209177d9751e1f37d2f9fa280ebf9ac25d5bbb25aeb739d0e47882d6afa86bd6fe4db4ac9833a890fe4cab039d714645816a514254e8938ab820fe59a5e8f4dcd297590baa721ca713fd885170914abea27278480e6b22e134fec5b22ed0fc58de8778bddc44149849a7f6ab43b89140e75b716db48aa5419b332e735afe6a1953b5cfb3529da784eac2dfcb3cb09e82d96731df168f4566b4c4e9324dc5f697bc473b90838781)
(br 123
(pk 4 8 0x38f2cc88bfd56038fd7281)
(br 155
(pk 8 25 0xb923114f94565a6c227498bf1378c9b3f0fe0471fc9f7bb8fdaa71dd6dd5b90c5173bba6fab351e7949ae6947b40a9c6ef58f8798bd6d31bd0461f216a51fa3c1fd367b07758488f3fab32f7cddd488fe69ccf365952dc93611db0f54fb8d17741feeefb754faca288d4add4ddd6d3af9513c4664b8f147e5389d4b0e26948dde2d5baa094e454f0ffdc8be427d308c58cc3f499a6df82b374539fd62fc93511664f7735f51048cde6eed52e8eb26da4e4138deb1f9c6eeed3139af8c4149aacff668733d3cea5b4f80e19fc7b313a1c4447f64fbbe5982b4ddd5928f651f8b6235bb69bbc999cdddb5374989c24bf2bed628af774f0ce0f6d4983bafc93876ec5cb)
(br 125
(pk 4 12 0x84ffa85a7cd612d52f61b75eeddc7aff)
(br 93
(pk 5 11 0x4d797f88afe12ddc8379b746cc1fc2535d52fb5d4e7b)
(br 165
(pk 8 19 0x47d97930769212a374e8719e643deb60e465b96c41a883d992a4f60e233e3673a37f183aab6a9ccb19fb1065f8517b307eb5fd9484276e991e8427bc2545113bec7a2fd3fbadb327c94ccb249f2228d28b6bfa0d3e42c94bd4ab24f37de28326bdc4ed9bed7fcf186fecfddd3b6159ea53b8d97773dbec85b326c393db6942505d9242d76eeca4f27118573c21876eeca2367913c93c334dd923e05316088b43baa6e325f9bb8ccf90edfb689efe29c2f0793)
(pk 9 27 0x83756793d2e12ff25f092147bda9caaca4683f816d6dc93d9a5c270b43a974aa42e357dbbb6664169e066970971a9f077ffd827a9c3e6a6ffde596ff36e8eab2cd5fd92b666fb8d1bc07c1d3e4f2a65ed1b32a316d6138c80e7553a97564d5c6b8cd66f9838b2307195c1e6dd44eeb7fb2c8337d6e5b8b05a9dc68cb6b773f1d4e36a97dbb8a93fec8857c7ee337d96e3a9c9e3240f65a9c8b5dbbb2e9ac2fed349b9ec6dbd9967b7baff403b7c4e153d995ffa9ac8c7b13ed2acde13b2d831f856b2faaa687ab294de52fa28f33b683b7b799bef76eb28ca9c138c3abeaf63301feab77a2a7c949323e6f4c3dd5a1148524e7bd72a81efb1fa686a9a32a6875f6324e22871b44e0da765fcb61e55798a84eee01cddf2da67519e6e1055918aa954dbfea4d115fc9ec95a697dce41b8dd6cf3d)))))))
(br 163
(pk 0 0 0x0)
(br 192
(br 155
(pk 8 22 0x2c3326eb1fabf4137b8d0dec66b114524ec91f726ef3f1e9ba7d2e7f47199f24b9bd650e79094bf589e4d4267b189b3f163d8a85dc8c6b9f70eb3f28cbea4dde047b0b5ca4d6e511f0cf5fd3da339566db7319acfe837bb91b4d27c29b5d92a98e6168219befbc93659b53e65e7a6e7b9b5c8158cd1499f59e49c9b0b9269f0f8900f64f23da90cdde1f03deeb96327d645f509cf267d327cc81ecb25fd780fda79936b9b5ec2d72a7)
(br 123
(pk 6 21 0x35edaf27b590ff5ef29f01eadb59632d315e9e6bbfb8e79eb40973360b9af5c836f735b0da6eb4df7bfcc6cf)
(br 153
(pk 8 33 0x2ac443ef603906cd77b293d263f08727789eeddee6fe4dc79be10467d5aed5d39a4b95586764438fd4e0614fae673482b618d3f9092fe54aa5fe289fd60cdceb212b923faf28d514d2445b6d34530993163dbf4168b532088a5c7e9793d942373f63d0275385957cf7f1bcd373e52cc226a7e77892ddecaba9bacab8a77df65fe290a974f6fd0fd17687e7a2a6419bc454494a8c0179bf97336ca5fc016a4dc495444d22dd6cb3d8f43f6f8b609936d97f4f24f684537758a29dcfd399572bfbbc7acb27db8d2e74109407306d1b4dd3b2c5b8704fda5d665f)
(pk 9 31 0xeb56ca636d65912af077191a158f106c6fb13866ed22c1d348f4ecdbde20cf465b6b461646917d89d26d146c060b478cc87356b155f6cfdb097da8bea2165a3d9eda9780dbb983f97b05b22c1c254460e2cab7bbf9e556ef211973c7bf2979a2f19324e7c8d0b1077f04b298317e8f2349a16f30a6558498c444e8f74e7b77935e6176ec933141f77935e4de29ff00cdf6465d35ce07a6cfb7b5b833ea7d81933468f7960cd83a7e298381ee73daa88a97ca8104f50fc0ca22da4dce69a34e75561bdcd320d1ea9b2c69ca20bf96d03b9f321979f78c1e28f8333ec7e93b741164787d1497f263bfa9c0bf2e7095ba082efe45ef2dcfd32c92ceee65cb279838ccbf84866ddd92b719469a72e45cf4bc12f7d60838a16d49fea91bf20b52d99be20c9dd64f89dd71e478aa78eb53838830b8cffb16ff62cde7900eaf6c4795e46a5f4b89c5b71a0c177f7063780ec1ca6c915657f5b8c85b8369a5e974fb2ed059061ff11262c22f64cf0cc7cddc3305de5e77f23d551b4b92ea44e65eb2fe9edbdf0bfa7cabcba78a7e67beccf96ff0661f60fdf6f1af14431b61a088b252f6532a91dcc6ddc7a4db9))))
(br 135
(pk 5 21 0x552a4d320305d3e22167b11bbc256d597f8f5721fc98a7209f8f433bfa66f775)
(pk 9 36 0xcf2a9a8cd4f948d649095a935bb8ccaadbbbbcf61f097ec6a196894e11c99084a824d161111dfc29daa3cb311b8d57fcc35fb1194e833332fa8f5ba2a0b35651388696e4cb27ed328c9cc295c2f418de52b91a3df78b4dba55b7454e617f37938f8418cf293a2357d5334add36dd2fe83758835b9a43e9b3453e9743787e4cddda3676ea71d6824ed3654d8662bd4018a8de69235de0ce1cef39a7f26d3d721bfac8c2a076d6ee42f169b7cbfb516cb05a6615418a3698f6a76cc7a81215cbc48883fb0f4ef93b8d7198326c5b038298a53c8d356583796c15aa4a22e51212af66c32a9ad2996419954ff6439969e77d29461eb2c87c4cbd4539dffbd32fe3d34d4fb44f20faccebc820462c5694d3da4243b5650de83d46b7f2fea532054d22dbeb94b88c617b773f47ae39b0663222a705f8877ce64797af13bfc554d5bc555ce782e7e0cc7e42d99a97f1f88464c35cc1698d269b7cfc5b2cbfed3bf5c6ad3056db6e0a9190bdde2b70fae48ebc13948071f08d06e3442d46b260b325ff688bad58bf65b4c177b1cdfe4d6b172d60cc597f2a5fda82f77111a767935b59526b7d90538bb79f))))))
(br 194
(br 113
(pk 0 0 0x0)
(br 153
(pk 5 11 0xab2d14e066a212de3dec9255f19be22cada93)
(br 182
(pk 6 29 0x2fc25057565da5d660c6eeee31666f6fc2a5629c109d89bfba247b7e59ae604f57635ac279b9724deb0d3b748fbb2ee020ac580ac8ba6eeb122b14e7c58dab50bcb4a77525dfd5f98eca936d)
(br 92
(pk 8 25 0xab87091689e288d1e11898589acb37dba73134de6be782e31b3fbc0624e1c3791a9c2d19bfc19a290e0e08d2603306ab1131f20bbac0f1c62f16c858386704dddaec1d17a9456276da282626aaf776d9ad1e1f66a95c42c3301833c1c19f5137fc7101f78aa6511da9347bca95fe037542344e273c209d9aa54f8b6db1505c699b3dc71bc7737c2cc64522037fba94e833bd16e4634b)
(pk 8 35 0xeb2341f5bcca8c0624a9d1cf2c4191327dccb7bf5de6a65ed358366f80f716cc711c72c834e8bfcd496ef55e7b4c6ccb7770c76da5aff1604afef736cc066fb4dbb8592d576f9331908c77616e0eb91bb96b4d05b3312a8b66a16dacabb0ccc611f5b0749a697f53976415fcc62c63711c42ce6ff36a4caa631dde6bb60fde5fd4e6a792247b4cd5be55b2a103cca53eee03ce2276ef9608597b5c4c611bf8a35d97a330b356ee9b845d8b6eecb7780de6cf26b0737d7222cada9338efcddd7f35758deab11b3c06cb3ad86de6b20d72dff50893a3377853a14f1e56ec5da31257158ee42999a29b235e6ef6564a74b5bb88a0c4f4b377036e843ba0f37e2d0926dd8bbbf8b6556d37c9662ef268b1be17838ffb6f71cd16592c9e62179e16b8983dcc5)))))
(br 177
(br 97
(br 115
(pk 7 28 0x4540dfce0cd135e1306dae730e58e7b616ddcc6fb499b7149ccb6f8d677317f8fce353884e34135954d7771124a5e3bb2cdf3198a4df68a9e71a5fc9db5532a82b27682eab0d94c18ee7ff59a98cdf6784df64625dcf7f7f954c66f8ee3798bee7c2d6d1b60cea04db952f36b440f1bcc2c55603f2c97198175fcf34e7ca77108e0e374ee1db9)
(br 116
(pk 8 25 0x1ae31cf3593a6f389be8f17eef1df0825d73ca7a7cc56e4b160b0313cfc27bfb7745739064518bacb7bfa78de3980c777986f223f6127dc4b44169ebb0f52fed996655611ce5a4e4b04f7f8a16a291723f29ae3992da69d678909faca8cd55f752feeb04ca8a7e47cb9c61cfd85bab88bf83612e6a3cbfb55f657b7765339c53ede67b8d02ea13377c28abfbccd46f3592c06a7)
(pk 9 33 0x4eb8882da2c13b53a46aac2e92709a53e5a4cfec960b03351f76fbf8ef2d7d9255f71a63350b49db48c9b62f36d8882ee4b7a79cc3d1b79cdaec1c96ea53a2e785bfee7338fd34a6d8fe5bc06eae9d1eeb16a29c7282dcbce73dfcf7058fb9e72c9559aa0d91f2ebd658083930729e0e79f65e0376f529f4b7eb82eacfe8fc2631e0e616aff18ef482965bc0c714f1bf140dbacb7cdd9957f169a5ce8f2f65c1e418f3418489fa69d019a807a7a7472f11fa96fe38d58df677f8e2139ecec96758b57f1c64d7a6acaab359d64ed77f80d3b761682352ea5cb5b313dfd3a9f358bf1ccdf3533a4d979c7a238d5e799dcee0db62735a3c3fbb3ca0c96037fa77ec6bf5a74d6ff20dce129f7df5318312d5fd4a97c9db60335b8cdf75115dc534f08ab7384e9f7f2a9a8fcdf4998df6ea2313cb0b786c5cf5cf356ca01a296bbc8f73affbaff27a042d796a81f761d4fa11969d65759ab9d26637d939be123b94e16033cf55bd72ff79b3f77)))
(br 118
(pk 0 0 0x0)
(br 92
(br 116
(pk 8 25 0x4d27f6d04a77552a3c93cb7b9852c59aa855132305f79ae8324fad9e278c783b7765906af7396eea598e5c76cd4a8f4116d84732b5bf75adee70a65906f72699d9ed99dcc539ca6d1e6eecf454f31c4fef27697ccf224c4abd05f3878485ddb3c9cc1725a3c0b02168184ddb335b615026f32fa89a8310f08b85478e5c2f16eac93090acabddc47c538a78924ee5b3840a68e7b6cbcf09a236301ba858c95584639d25a9c11b36270ac1cdf2794e3fe70b59e41d2e5)
(br 121
(pk 8 30 0x2dda67ff8747302b1814ee9d29f28c7263f7504f96de0ec04938a0b6dc8d499189a9d7503c46e22f72a78ddedeaf0e7bcab5be7c4d75aa93ec702c79fe0a05ede9da502818cbbbb392c2308323caea56b6c5b348e29a9f23e298cd793778e26b195388feb2a8ee03751faad0e676d11132589a53ff8e629c9b8455a3da24b388067306d4a3573c2316d9f6e32ea32a6ff896d214c2aff20649e479e0ba3c23137792c7eab754e98ca727708e29a75c53cc65849bfe8722b584e5a5284705b4d2b76125aa4a6d9720f0bcbd28c724163873f26d139108cdb4d63338276614a52affc9e8a194d751fa7c72634180b828491a5ca74127baa4d3e3fe7dd)
(pk 9 31 0x536bfcab653181bac9e6d715c8369986ff318dbbee1193d8816be36b893d733675f38739e7303c85bbb07456d972711924f7716d3e41dd160bf226fccb8fbbb92e459d9d623a3719bb93a0445d7f31bb5f870ef6e615515f0a9f68c46dd40bbee42217da056b3752e0b137be1f2ddc1cc2db82f8c498740843962902f23a61795530f9a7cddf9cc2d63ddba15ce07b3de48c633af0b7773c99363b8974c426648b73b64d85d1bc3e85162326f8c5f9366526f368d0e8107445b715739a4f03b924650e26b7023a5c3b5f08927494d9c09be11dc854fb8d264fff3ad84fcf7610eed46e35c627da11c5755026dddc61dbf222e57573b05ce3b6876acddef124e7dd40ff8d221ffd99ba9e5a4508cb7074d3ac711f7bcb79273c0b7273197c9680cce32b09cffc39f381e42ddc5bc9e733f60e8af3a5043d67fbaa1d31addae4117bb9d7bad181734224e4f4f95534d6b79bb9fb3c05e3b34aff24b1c80d1ea516a0c43927bbb8cdf60e499116cc24e59a7c24cfda378abe627dc4c8e246b733e2a68e4af52ae5ce0325b754e38f5)))
(pk 8 27 0x73ed75139545283c142ea751425bfc2b0969f73e1df280c9bf2ddcab19454fba8fc4e63419e8594eb7831f6954c6426d9ff371014cade53a29c73ca575318fd144e22db0192cd5ce41bcc253e4223656793d6f60f265b846358ad7617da4ce2538fc3dc1c35c1f3c2d8108d3c0aafab069f094e3f5b8292ccfc1cad16f930aa987a85a6ef56e7058f18a3c9f6f0c62924a71f8c98d951e8319e78cadcc628de23f71c920375359fe71b7a75ae36ebe120c9d7f851fe152c719f083caaa38996de33126e31471ef0c5c29196995feb7abf2c4f698298d841db5de2e70b60ef77794ecf21dd))))
(br 102
(br 158
(pk 0 0 0x0)
(br 182
(pk 9 31 0x150f652b5ab16f2ad7ff404a20b44b274d91b5649ddcfd0949f538d5a72e4f9f8f731a767648efac9ab351158cc9f29dff961ed4f9e29f5e1563fd96604baf07cd6a7157b841956592f4a13a9f5ef30986f4f993eebf1100480a7bdd58d7a9e7416ebc26553f0445b96b71bd8e32c6f2d491effc7bcf29707025156fdbc8c25dbc13b770cdb30acc73eb074394bfe5acf29c233f28b4cd4d78469f325392d5328b7735972cd37624b8fb3251769bc43e22163f31d7c98577453983d2bffbc478c76cfbd7678cda66a931fb077f89bd75b99e647e80956e83353e52ace348c32f697d0eb0bd2616b729d3a9bb2944d7684e3f09b2d77c9effab6785d60e4663bbcff28b4cd526c3d0131d83bdbc5b4a5f720cf460e5ad793cefb790653b1fcb36d423d8f6963d196eb77289ab4de2f77798b5c8597a91e33fda519041baf1a3f2a3313a04065bf78d7f1b96192e6ef9d230676f0cecc276a2207d0ceadfe54c72480c97b308a756e33af04e3301bfe97419b51632c8f746a0fca8572cc9bb91328b14a5466276ebdddf9e15115b8de62da00945e6cf7516f567a6af61a92dde22dd139273d085)
(br 121
(pk 9 29 0xefc52afb350cc02f1193ebc535b0b69a917250acd95647ebdbc7e11b8873feeb6e03b2a8a270af508c4b4d3354ca2690fb7e65fb4ec9ba3497a6cd7452b3e2de3e8e2466b6ea9951394bfd2f0cd299aeaa3e8d5b4468a9fb74b0b9bab88cb8e3da0ca47eff1b6e252977f8e3b4b723c3266d96e6a1fea7d0e4b116cc7e8aa995651c8669213823791cb0f35bed0e132d656ef152671699492c7e6aff193da78fbd7d788f2327ee8ddded0e22a992c0f1927811f75af539928f7b61f49783c72b7bd8f92f2d0e78ec51a051ef1157378782aafa4eacabae03c61b8cda48979f47c6648e715bd1fdf1c4eff945d789f7b3883b77d87abe61e541451836d798e8f5235e2d8a321222e97a6e975bc3f231eda6e21989d3c49a927a9c4fff13e23496bca7dda5017a8fc4e1f2bee22ddc67c237fc987e4085da553cbecda9f0fbc41727b8d289fba4fa48f69610f2a08e329785d6bbbe0ec464f8a388fd8b80e8a7d8fbabbe0b84c25197ff1c8332a9f3c11e1054eb5dbf2a9249e3f455d1404b36798e91ca2d36bcd433c9)
(br 119
(pk 9 33 0x1f608edca7117513b8eddc7232571d020ec5b4df9b5cd2eafb2040a6be69b77d17a3c8e9453e4279fab12dd4f212efa297c96da438425a9edc656f20e4cb78b3cbccabb72147936f31e7ec462708f0ba887a0edc859d93b1eb981da1d3b2de5f097e54bdf2afc493d78a30b5d5a03e97072dc9645937fa79fe935505fab5c4e2b62e4227450b71d839c4173c8a57c2554c2c245b2d57d266aea875bc43dc69586cec2d7d6d20d2e3e9a866ced8697f0a0220f5c71f5d4b1e38e1e0bcf26e230b5645638c3362305168f4d50ba4b076c31c82eed9a9dfc1c6aa0d3a47a90e70f1486c16a3e94e29e297bf9fe484a8152663917c512696d9ae8aa6df9445a6bf6423938955e3921e8e143c5a62f2ee2b25f363ea9c722d9555f22cf9f64f969545b7fb6a5d84e24fabeb794e976124e5e55388a3a51f7cae6424d9c5bbe785a4b4538bfd2fb519c76e464b8b724fb4f6b8937d756d2a966cfd3294729f498aa2e0e13b3ca764a5c44b320c5ada426d7de0eff27b51f)
(br 78
(pk 4 9 0x714eb4c5ac1e5caa5698ef7)
(br 116
(pk 8 24 0x9f1732902a5d061323498fceff50465a1541990f53a2a92156cc59f69e2e6e2253b79153efb4988b8eddca4141fea0fe11b7e5aa75811067a05afa293c87bcc24ad618e6ac1fcaba2db31caade491f6ca2c141691a0d863f5c21efb71da3daf05014b68f7d6d815aa97d5906119f587bbe16d7b6d856f06d03238465198e6bfde945bce89fa52a3dc1cc1ce2a708cd4f30a08dc54a7c9652adff655a0c1f4f27d25e4abdb297073cd4f9e2adc514facad334a5c8329c124edfade7d993c853ed54b34dc8bd4abc21396d0f53)
(br 105
(pk 6 22 0x377248528836691248ddf57c23169302f509356afb8893011c47cd3e381f710b8a38bfe7c964988d062bf953e71290fe0e60e714254a7)
(br 126
(pk 6 28 0xc3d53fb4992d2e323f05249545b13ed7abda4beccd5d4847a542c3e6b906d78c87d3cb7edbdc4f2dc7ad1194bdeee3859abc41b13ea7e44fa50285ff89ca7)
(br 178
(pk 6 20 0x3de3455bb69834dd6f228460f04fed372e629a9b885d1e9089cb42ad4646a2dee1e88a0c2bfe20f74a7)
(pk 9 37 0x24cb85ba747906541be432ed9ac2f4dc9d95a3d57d179a95a51ffe6d7cbcc70f34de138956944a67e9f403d5f6dab2b4a41ba50a27786356389d9aa0db63a7ab4f0a52d0a1313bd140bbe9d0763f110149709b6ae6db4be953aefe12ab298e1749e3541b5d839e94afff703da56f906130b3597ca7154d47c8c970ab4aea1656a6153fd5327955af191382cba5e6394fa612cab694b66156f4388babec9611b54529d8395502e3b2789dfe1f0ae9805f4a41816a6ca1746154c284683112a936a44ed30f85dd70b2e7e4c20a4f2a909062729c0a0513b79a535676d186a50bf0a03ae542e9548a52b989dee4382a0c6f8b231c75e118f9865f0f6a65b05b69c89d8c7da4f65d6cc02d5918fc44f43e11a91cb7e7f93b1caab4c31cd46e9d9741b146478fd29aca8e5a69794ff60b1191fb4a49e37b4cdbbf0aab44e155508ede814e9f6231f3effc7e0b6987a97389ad373252305d02150e1141bfc236f13d28469653b07f2152db4852950557c25f64f973ce5e274dd534500bb5fe6b5bc962738b07f2f36929d448f11ee83ae12377cfa1759514a915069d0aeb87c53fe42d31394e0acde0e7d8b21c3ee215dd93))))))))))
(br 145
(pk 5 17 0x2369f2262cbf66a168f1189c06ea6b1a95623af66a053af7651f93c66dd77b77)
(br 115
(pk 7 19 0x3fd0866bb4111fb3f4d47e4f36c4aba2da875df5372cc476af95a62b2b505b3356eabf569f204fa9b95a166b991ae8de887c424ef6eedb11f717b563f4b9aa33173210b71aef5cb2424b34dd020ddddfc236d1f9f69ec3ca5a9331)
(br 178
(pk 6 21 0xb718afe14a78cc5446f7316d53618af0aeac832afbedc6a24fb136fcf135d9a5222626fc7b7587721677f3f2d38f3c62036bbbd9e275cb756fc1cb9f775)
(br 153
(pk 7 32 0xea46c365d095b5262c527e54730536dbede2cb6fb8d718ab0536fbc5e8908b4891fe61a4588bd807b300dd6fb4f0d45dfc1682756de501c9e6abfbcdac20dfdb37d956208dec9e6b6e36645242acd523317da0211e53508e4d0466ea42da65eb27023eaab5fca8e6157b9d073bfa0a95b616d73549a75d44e43ba1d4ab1764adeadb473ef)
(pk 9 34 0xca9e52c91dde635a577af5d56e2df764e13a0c33090c31afecfb61e7e5216d1fa4d7fb7bbc55bb8b5c85285d5ecbd6d9cc3d8fdd4ef27b791b74685e3eb66e34f671a879a89c0f01bc57a853b7f2dd05889fb6af8e6a57f8df75925728093dde27232af2c095de552591ee8270c3f1cfdc3f00c1b17303dbb06feff54d92bd52dd854fb037ba6c4e527dd298a74ab236ee39b2d86db9436dacb375bdcc5b2aaa669230566a1f804cbd39958ed86332d1762356fde4198a7473110890619a948795bf81996a597fff324737b137725bdbc9e427b16e5a4e09c447e7b7f96b2eee11e585ab71519907f65c88d9583b6c3314dbd5677db889067b4e89e54b715625ff687ffe35addde3f5cb6b7c2d398b2fe37c8d965fd24bfb1d8d60108f1fc9bd59974ad32fe849641eebac785188ac635f57a8124bfd8380dae1222a503cc4b4da43769d1189f96529cc4f41adef1bfb0c6b1986b115bd3c6f4cc8357c92a561b8d37ca85a965fda833ca41652f5084cb99b84624ef19907f65bf3d569397)))))))))))))),
(br 157
(br 155
(br 174
(br 87
(br 211
(pk 9 25 0x974ddd269f536f19a6af36db8bbea2457efcba36448a792898d12bdb4c5a4978d1ab6a368c454ab2f255d74c7757663cbd84bdc9aef11ffa245311f203e10d746eabec9feaffa86794f835a35e8abfa71dee61757e512b55d15fd9a689a8472c4bbf74e88020d612ec48868e4bf78a21336cf4c669347d768549fea6fa8f4ba7194ba9aef5ca9c538723d57db66f9fd62485fd4af7197b72a3bd8e3899a3eae30b8ebe63717815e3133bfa9e73e7977b0ec8c3faed86b762a442aae7495e94ea330a7134d3bc9aea8631cef26f4894ef26d1c09e140b0f37c0a7d4bde35cbd9dc74f79ab3d7642ca2bd9ccfab2b8774d146974124de38ae3ddb14427473cbbc9a77b3cf4128041ee7a1ea39c6842f3adb90dbf099a2e0ecf5a2347ed49e517bbc2e05ca3a182995e97dbe11025a57982e26dadf9decec6515987c85e97d84fe82e128267757ea38adea7957b4c3b84c22af21eb9688a6343a131e83b0973dc65ca537b3cbbe3655957d2caef908d7cb6cc63d7a23ad5bca90e7bc13473cdb70934ac04e978b0d027b367476999d374f90a94ae61e546635be9a63297bc63e4e3da61539c66ff5466373ec8b)
(br 176
(pk 8 22 0x1440a62abfd1885cafc0e26b1a0f6a7cc69a8f660b80f2e09b4885e74cdbbf0938d26cbcbd136ac076daf92ef1750cd9e7be536dd98e0cd9c573d14f78ad2bdd7c9c7216a8a779cd18b2562fb629e8e26bcc6cbb36f9217535abe562f18a699c7b94945465e9d2faf9e657f3fa4bb9b94b63455a9a2b2be67f4bd9a609e9ea6d651575f2289099fdc97c314d2bda2038f417756699d95570a854864bbb61526aae3666baf78abb967bd17b855cbb145ea260db47bdf84b4c171c6dd90b38a7bcb98da9e0225f5384d9e0995b25288ed9e01796729dfd5e4265d80ee345794656bcc840b876b9539e42376c3269b9ed15e8e612a77)
(br 206
(pk 9 24 0x26c7a766623cfa5d8fe11b1a4ff514f5d0abfaea84a29da4dbaa127cdf57814c2e30ee889b89f958d0949742fb755b4cc6cfb8cdbd4f3a679226a309d75b982adbf255cfd92edde06e3faf453b3b1c8dba89aa41797854c5b30af4e8b87b98e55aea0da0537575873e33fa43aea7f472f45a68124de99d76b226cbdee63d7c36b67e5884aa3ba94e21ae856f967f8b3b18fde3eddabe214faed63426af8f5b337c14daa57fdcdf9c8f2aecbb669f1cde8c3f29f06b7e39605fd213577b5def3744ba2f3d58bc978d39bac6b7eeaabac4714ed6ea34ed08abc57cb45dee4d84d08e55f0d1130945547616fcafd2098abbcd6a3ac9367cee7793463d590937c69361cedc2115df54bcda9b7505c27e448a6279e09efd4a38d538adda29d352e55d2957477b99f2f294550f8852ab7525f8d9f6cc979782edf87287d13c9e3b30f6952f798a74d33bdd5671a173fea1172a7ea7ba5ebe391b397dbe759f0dff2feb11565752cf6db8c57a505dd4f69f1dcab6b28e541bd21ee6cfcb7305c74d7ebab1a7f5376266367c9b9a73fd44225134f7e3b3c6bdb1c908e365dd2dfbab4c1771925a4a0d2ad5d4ec2537eaf1c90bd9c56534ba8d89b72a70a701)
(pk 7 19 0x14e43c7a6fae444c6799f0637c43337e852e5a714f2f2a31c8ce0e8af63f2f457257f5d79866f702b12749c937eaf78cff636f915651eb3de663644fbede6e2b6fdb6db011dc22a73db8c6882b591ddc621f45e62648a62becd2ee29b6814d4ed6798d947642540db7f178c6b26f8b4d))))
(br 119
(pk 9 29 0x36a91f55d55ed9ad642606d89e66c15dbef884cf766da493eb35f2c9e81b65c0892dba38729f69a6e97908cc814d02d9c9ad9aca8e495381bffb7a7fdcd07679f137309087ffd7d558e55f64a26fc94e12ab404d41b1c8ad9f3ccbd676c7d421dc65c7643dc56c5c73314d74433df17be46e72e3aa39a300d1df2d6cd0532921352bd243eaba8fe893f0221e594257eae09b19e2d4c378f15b1708abc6bda6ce042497ab4d25e331023a9f714df6eab6b3462ad3d202029cbeaf7204e6cf21b1ca041d42e909bba527c531a25d3a947bf4b82488c9e74df6590d06c29ceeafa6e94333ced9b61d996e9128e3da3b85abe6aa50ee44b3021985fed8e49227f8eacdb8093e32978930a6c92db4d30d3fd2af07564d492db076128e508a51d6199c1772d5cf13370c1a9768b99c250932e7dd2117db2ace4331d70d0abe61ab952ad64bd59f2421d09248e6ec0db0f4fbc5a657b9cf)
(br 111
(pk 8 25 0xdf86f2becb6c1b08f0bc51689d68e6cc583a20db59642fe7f126fc445f9ac25a92edb132ade588af618cce3b6d4757c33d30c99d7aa38e41b25eec4fd5d7ecb26f342b6afa956ae55f49e6521bd25ff5df2be1b6cea94b68fa74e19ac7d577ded9b7a9f6eab39653757e4c306c72323f77da666f94dbaadb427510ed873967a365e2529fc2e7575f17308e01cafc6977b5a796dcf31c9978630e69e3c7659346f0c6bbf36493cc8ba45f83597e5a2eced0126bcc72bb61eefbbcee52754de519b8628cfaef06c9b1cddd7cf31981b3bf5772797dabe7a0e92576198239e45d68bbcc85df26ed8efea1675afb6c7afb4b9e2859c57f2b8c7706cd566b0de6db57cf)
(br 115
(pk 8 28 0x6d14f9e790146c66f4613cf1f8e33f5795ac3ef9b4c8c55c10bd314d2f845e6fb4ee3bc32b8ae61795b4a085fb64be71996e667b0da325d1b6654ac294c29c270853036192bfbe57f44b23784a19df3565bc5de42e2b7a26cd5cd27d0984acf79b30ecf128c3bf90ee42f17956b45c01f31b863d157cb325c5c43b6029aba3671f784de7fe9b34932ddff3173aba510cd886ba7a257812ba3579d9a7ce17e5a185981436d175ac1dd5c6a84571745f8d6ac21795e4a66e747156cf43ccb5f7dba751c7def4f909375705fd29acd9a1b6ec94a64b26b631e39e42f24bfbf2beae63d30c95f68b)
(pk 9 29 0xb26326cf374b1bd1752bd9de518f34efb3b0f2dcee36be836d98499dbf4fbcd03de405dfab0c3f6fbe3bbbd025babd56435d15e55abf0ee58ba1bcc6aea1897df79494de63210bc86cd05340942f216a779df6bb91ac436b471dfa561b28c8890c59569f1f5accecab297d7c9f7793f37ee61a973c65ab15fd5f48cc57c2e7a3bceed37d5eb2bc52f79d2b8e1dee5bf111d6ec667782eae77d93bddfae81b752ba36bd653ad75c736f9b0fa2ab15f19b13bc752184d6427bd56b9d1a9d8633a6d4ac32b82ebb55e5976f2217934bc572c81787fa4a6f44d1a6db586943be795fdecb61ec362eabcd189e87a71d5caf8cc1eb16dbb15f2c862e84bbb619f46a529c94dee4beed56623d66d1c61ab8fa9bb6a5db359350d565d5a540bdd0bcd4734d5d43ef3fee528ebdab32d95df5caba6f04bc4df327795da6332f5c711bb15ca7575a637b85ef7190bac36df96b2cae4c600a7c2642dfaadb4d656a05a6fb0afedd590d1ca503767bcef33bca7631198ad5cbbd1a51d670cb2ae3194bde14c97caec32357244645a9)))))
(br 158
(pk 9 36 0xca9f27fcb8d94d6e538fbae65ae8666d96ea7cf3d13d0de2551ca5ef5929628f3ae52caca6e0c454705fa83feffb3c8a74d7782e8d35cdb2b84ae3574d6f34dd1eca6e0f2937684ba2cf6756d679fbaee34e8a5d0e163f358cadd3f95c7647f49a261368bef8d7db8fe47a48dbc708e36c7859bcda576a3ef78ced5329d7c6561db858a3353bc2996e6f3b98fcb77e81e39cd30cd77d111f45ac8decf1e8e5e62bd5d5f0ea919ea66536e794b0c6f3468735bccdaaf54f0a5c7e67b5cb09ff0cfe9f53eb247b0cc1f191e49536a3b0de3a5beba5fc8e76cb26bf633f0c4a0b5b949ad1ec32bd1c61c354c0f4bbd177ba42551d34332a26d1f3e19bedb306d659445474b90cf66a529e8e5e2cf6d8dedf8aabb721aefa6a4edb328f94b9d40e5958d4bbdcc2554e9467e0c8f06c72e0d5303cf2cea384a972a439f917f99e40f6da055362e132cc7e8a32e3594da69646b8ffbbb)
(br 154
(pk 9 37 0x3b6eab1dd943386a5d0cc7a6b3edb1bdbf3af54a8dfef935e6970949737d3ed19ec8d51c2527625c68a054a2a58acaf36fca5ee4d54cd67d886f8e5363d54cd67dbfb914a642851b70eb66128f52e1299baaf371eb94a1711b84d1a7dd4fc199f3bca89813522ad751cc6ec53b28d4132e12b4f5c6f8ebc9d51a68eedbf706864f8dedf9debb4cdc1a9d72d7094c4158514561cbb1ff75e5cbba530d3fd0562cd4728e55def29d92f928f6530ebcc8651ca7df93310bca53212b4d53706b7090ac56b13b755c8de6e61d71b836530984a6fb254aa98c94a8d5d90c59147e8fedda44ce284c8ac4d6e0dd54b8d686a99565983f9a213719450ea9dba046b4a75616531235dd85d926ed74577d53719a556df828c951b5184a3782ec82e4f8fd31d8caa79749ad8ada329c7a37c396f5d21db9b2b66eaa5c66efd7299b536d2e2ce8ee4b39e0a5715f8335c5b7e8602eaee465ec6dcdb5d64d2b7623ae4b97982ee0e6651719ed47bb2ecbbef3a951bd94ccba57b76b0d)
(br 178
(br 125
(pk 8 27 0x42b31eef83fdaa468f8d4dda63945a50350d8b937ae1614d2fd8d6d46ab3d475d76f88b65372cd8b9a90daefbf31d75c6675ae81a036bf0b35305e6259eaae49168e5e6c31a8ccb31b1ae51b78dae95cdccafce629f736d17405536b944fb47b5d5356a1d2ec31871e6e61a3f35fa85f8b2bed4a886873585d77de6167b1fa2b7db6169aaca2a364910fd9178d4b86adcc346f84baa2b695e0347ab21dc659b4c8b648bbf54c44b2e9da6863f3444ed8858d6a9a660d0cfed347b30d8a5d9aa5035ae6216ebb5a628ceff759cf1b5eeebaeef88786a385d15679e84ddac36fdd3b6c7259b8351cd4f668aa6622251dad5d2193b0b0cda6a7)
(br 111
(pk 9 27 0x4be42ca8f5b8010994bed476176497d1efb21e3414c0dd725f14af4c3c36dc67a92fb5e744b259598fc2c64dbc6915a2c181ad44edb595d39376a6e6fd14bed88523a83d5e848f1ed383e6c970ac264beea14dae4d8fd474ec33334a634a7cc97f0ccedaf5f04968ece37d835d401b24219db8218f750cc8ff87b45d8652ef9253659cd3954cda02bda43851bfd4574e1259b1b70532bf45660c51a38ce0fe34261256a976e631cf0e5bf51c1a4260de6da2bf190e2b6be01795d9a71d839b099ac0446acb8354c5d59c6a6c676a5f46c495df7191fc699b646a45cda7e6b4255b29e4a590bd72c86cce0e4ebc684d5ae30b4dc0f65359af8617ac8fd56e34cfe456a9087368e26cd55aafa48ca69277109c1f5cf0cfbc9722d1cc3593730b6bed2beb3c19b73cf29d99e7f58a6855d9c36d0af67a9b58b7e5943c75c33935a6cf32d2de1da657c7207af4a5c747b6d95d3b39d7bcdb3064d86bbfc857ab06c9ad34d9499d4767a1d5e28fc6acfd8e3da7e3247874a59af2bd7da8eefca62bc639ed40d10feaef3be3d9a62fb51d65b753cb)
(pk 8 29 0x1e859cd42194d54d4abd7b8f7ccb74ec485ec3751c81f6e8f4d936ac29d4b3855f7f9e596eefcf791b4a775ef1161b6cb29a42577ca043330c3345e3ba04a706934868e7dbccf4d75c268f50219b3ca77daca8e62594345f3e0c1ea68ba38c1754f362d52a17bb6d56629aaf89a9d8846639653339673ccfb705a9a7a8f751aadf5c539b9477aba3206d59346e72ed374e6d6896677a6eabfb28ed4b734a76653f31875721d94d56137d9be19bbc037284c3d926865b71b4e24adb40b11dc180e133277c3b8daea716e6666196a09a768a55b10abf3ef2d01b95de7fdf1ee67d869f794cb31453b22cfda18af16dcfb3968c9a326ad619167b)))
(br 194
(br 164
(pk 6 15 0x2e44ea6126b06a5f754a58a6506bf4a515f31af8322f678f5e4268f7783fa19e72986b9487960990e8f43096ccd776b7)
(br 172
(pk 9 23 0x38c2af2e3cba0bed1d5dfb54cc3a2243b2e96997458553679cbaca63d5bf067965a18536ea714a2f168ea55e79aa52bbbe6adf85f78d48bdd4439bde03b7e99888590c7b72168af0e6fc89a9be99cb9340111fcaf769e4a31683612f34535cd01c9a43bb1728637945c6df9e56e0596dc917ddb282f8c428d4b8b72fc5bc194753986a391a975da6ed21d15fa65039bf3ab726f85b50d2e0cbf3521a1c88378b6da75d80e5119b217e56fc43ab097514489bf6b63499ba842f5bcdf460b197d576b1ab926917d7c225bb48bc48fd6a0b1d00fdf1ac528ea77b369d4857a6bdd80e5f9bf46899c85f157ae3bcf682e45e8d452680e999bea26d973c551863b2c9a547b56340757d6d39129c3a1166bc51789290aada32ee2e52da77069702f6e873789a03944bb8a24479566a94072df2a667b269519b62877be5d8a8b11ad1a1e1)
(pk 8 25 0x3286be3a66b967cbe45156794f7935e6130a8af725179aaca45a4d09bf458d8f7077669eb972bda990ed343177c1912e77e970fd1154caaece0ddf4cc50bec695184c786f1121cb8c184c15b5cfd115da688d23d955f97147a6288ea3aa6a55d98e97a88f1f2cb94cef97ecd67fa6b2a130229a1ca7558de0ece3d1c7a154d2354a6ff2842f21e1e1134b9a986d3b4c5a87146df951626654df8232f9a3df9525f4685442f0acdcc34ec99f98df954b9bccb9265a525ccbae53a18ae2af3705ed784d213051c305c86a551faa578a37fd47a491465383606fbee47a2afe110ed89b725466507a8e35f555dd810bf08b6a19f179099e2fc4ba68f902be0c2b94cb77abe135842f3179a5df5c85c2444862db7)))
(pk 8 24 0xcf318f2a67e501d02f75ca947b94c78e594b42a67bb05729ecc799f7be8e288b5be169d7bca253eb9b5772f33c55ec333aa48e8fca6cec518343a03b6619b0deeb9570572b669a14594bfdbb3dadc8d1442ecd750562bb5473d2cc3d19eec9b80d4d05d17b4c739e315723729762c4db92e4651d19b94472a3b0dd5f700ef64be531ff5aec3c92c7f7894bab37299f76542bded4398f65d0991abb4bf4ecd6da948a012680e22e6fda82b2cd477532ecce9dbe51ab3a72aee4260962a94d665bb08805dea3b299561ab7fb))))))
(br 151
(br 120
(pk 7 22 0x9697835943db912039f645568af21f211ccfdb9ac5cfd8b21844fcb9379663235d724bff558e4d6430a5ccd93f2e4f8de5b09421a29453e971233b40d6d4782b2cc256cc3379eb)
(br 171
(pk 5 17 0xde773f8621bb7582434c3d462bfe2d8abe712b687d34878e594cce8f)
(br 161
(pk 8 26 0x3aa2c9a02d0f35a68fc8639137696eaf38dca55d2e99525092cda4d12366620d0995657992d771e1b3b71171af3e9c96d2b7c942f3367ae22a3b0d4a0d405979c211669638729be34d9adcd6a5312d8d69b9b87ff3a95c1b11cd687a8ff665a5db9003f4e9bed05cb31fa974f6638e4c48d258c45b675f088d7e9cad4da6e9a0b92d0267317d9e936b906cbc22210d1fa88b739cf443b34bedf9ad2f4d77cd27b57c39d0c1a25e1b727a21d7c5b0350a3ffc0d6cc96df9ac639e953133cb89a0d6f887e5379)
(pk 9 31 0x3298f994c567ded947a066091ecfc398db99594c3bf5f156e47f71dd9002369c495deb72367c55aee3294b036654fb29a97459138336d366c56d6ee316f24ecce516bd363d1503b44251bd476cc2dd557e395904bd9e8a49a4c72de3c873da596f36ca64f9e98f38444de76b2282ed5a1e999a377f9a5b349ba50abb296d652bcce74fa165ff27d2fa3b22a7c330f452e3e6e9781d9b83fa106796bf0f76596be22d9a5d229fe6fd2ec9575f2be2bff49f7b12c3dd5b5caf988f2b362dd2fbf8d11697aa21bb26dce9a038d654ec8a2e19a8ada642e717e46a1edcb257e6e4d6911f65955f74fd539e7c595f212222e54f9edcfda5c739cfb3b925a7ccb0e36e7c8af6bb6cdd54bc07af8ce7a35895e401bffca1f289a5facb1fb7626956a327ead86672ee3de49faf9165312c1373c388a5f54c7ddc8abcb298de131f25e25371eb46ad88a9af636c4c440f647df384bb94395309bd846b608dbf38abbecb298b0d3ec5bffb7e6b51c07b91bd367e1f9ce7eb4c72ca6e9cd1b735a7cb606885643fabf7380e127d31347ac9f59865d956c43c7c476a2b0d3499a3f97038db7845300edf92bf7b25c3e7b092cc2ee5d38e768715d94d43))))
(br 119
(br 179
(br 178
(pk 9 32 0x5c849737a19fa3185e23497723064b12ef1cd1b3c929ac6887c2995796093bc522990cd4ffdaecd2903ed14d057b6d2cae46c540b3492871dca47b5d37e2c12c36fd5f5742c4b636bc98aa5c8111a935585a1d73fe2a0719c43b443ffe522a97d460d0253b0253bab1173c4eeadbf4b12d8dae49d6ca40724d9e2dc1aa60d16d2f6407f3d2ed12935ab61697daecd5c8aacc397f9fef325b7de48d0f8a9352e04a7772e713b56ec89de76093d19d495b168703f142fac392d87b530f5662cae4d18b1e45ca66ac5536bb0c0727662c5ca2571ddf6e703c1b0e4ab351e25c191a52cb57cc667acd94d64dfdc953eb790bea27667a595dea25efd0e0fd92c83c3bb3da9a687353736312caff308ddf8689d89b341f07ffc92cd29623917cd337061d57d0e632116dcea9bad29c53162bee4b96b18c72ae90abf7584835664c93558cd8be4d61985d6c6989b5f935957e42559c8481e31abab2423e0fe59a1c2d726bae03f9ad58d16e72ea7)
(br 158
(pk 7 32 0xd3f2a7095d3b695df103c547d8619abe39124563c7a5757e0ed9a14ec31fcf0ae5917cc3a653528bf196fdce7953a595d639bf6d9785b1997369ae52ff2b43a673c53b798dcd5d1f1ca9c008b07629519bf6d25da28ae70be9cdff50964cda07ff2bdbb35d86f303d2fb2514fd0fa95b5357207f618aa3d724ec9607f6c54bd9)
(br 182
(pk 7 17 0x5380e05f529dfe54df657e2c00c98cb7d08a7af8ce74f1fb453b6cbd774ee59e6b316598e13268975f94e696d598c7311ae3de247e98b3129732e4be9a4985c5b193c565386d90d765d3bec655d67934c448f4ff29db4d6694782924c42df6d791e4903cfd7d8e59e7fa5b5e34e3daee53)
(br 164
(pk 5 12 0x86965f348d3a1c013f41fca654fa927fe12ae55f)
(br 174
(pk 8 22 0x1b33a7da2a36d74f2fcb8d1e7d8d10d28a7ad93fd2f42992f22e2c6f4f98d3cc56a6d00972df3cac6d7e1638ad9f861f4be6ab97895b66b1c171b72f92f79cf2f6bf35dfd2b82bc2f0b285e05668c352f9e2fd573f95b63b4f692faf9565d11357d634d166342d15b3a506ec897d7e59f233cbbe853ae51452569b45358d4bccec301f00ba752aac5485a60aec95bb4e4ff0ebcdd4c31f97829b6c9b9e6e6ad96497b5a53e9ff5fb4cea33051d9bb2cab8aaac48fa1773ff9da33de61d6d925a60bbacbc49e5499ef206cee6e7fe639e8cef279435d)
(pk 9 31 0xbb348ad905f9a65c7c14cc55b69a1c6dcf66b4669156a6d1665346897cf7d1b6cb29b6612c50a70b05d5b2b8f5fe870de0c597905cd22b153b14e08ec271413635a3314bb54b09de532599e8abbb2ad829aa65b034db9e8ad3276dccb22ae3210eb346b76468b612b8331479f4a2b336bcb58e0f6f502b0979966198b67dd783f7fd14d6c8adc8db2e1d0b35a3c29b5a62d8340d25e533207c05e5c5435d42c8faf92daf37c03dc8c734b5276706d6599c538a1364648f3931ab145b52f558f6ba0681fda6bc253a2bb4380e098b38af6869ac5b2cc0dc530a7764146a650136d7cc74d05f94e0ac0162384e5cb33f425756cc5b57e390c25fa5f69aaa654c58547e6b6cc683efa1476f5311cb65982e295b0bd914eea8a6947bc8b6c5a7bf00fe961990b830059a7d26b5eb93c7a8b9dad7869e6a61d30dfe26cababbeb))))))
(br 158
(pk 9 34 0x498f83b26dae75928b8748d27f56bfc5a5c169fb929524b90baed486fbfd664dce9a29c66999ce05ee55d33a3c931d4bab89314eb90cdbed649aba67d47a37f3c4d35892a5c9629517382e6fb3c4c1302dbe5756dac1f4d67b52e576574cd3f84c69aefd8a9a9d73bf36c00aba4d6b4cd92ae4331e925c68d6af14ae85fa6b3f34f235a6c399e54511462937b28731c8a0f24a8e81356b83b37c541fd7ac92ccff290cdb4aecbadf98d64d0a5746884af24d74c9a5c6d1f5988d7ea1c16dac95159665246b2cfd379b654f124eba52c9ea2cd86198de2bf69b62ca596a54b26dd5b4ce97a040f31dce39bb479912fff5d9255f7998ee96531e994c53baf91951c7a74a6ab46b16cf3aa755b55f7fa948bd3266bcdc1b2344df11ca3d923d6537981e49b3d9c07b3c9a922343f897bca9c6adb4aafba51f76771b42cd6134391a77ae89ada160ed0e0fe91c5fabaae795752c1cf48ccdf87376146a0fe870945b47ac92c665c36a48666743c551dd4ae1)
(br 161
(pk 8 29 0x59b3ff190905a6a5c12afddbed0f188cf4a2f01c92ea4ef3dd62d9d29aa53a6ecd66399c6712f76316b75973e6842497ce131899fe6cd2161cbcb97898e132a2692f2cd2d4ff37e25722d9ac263200b2cd2677db9ce4738b748d9b16b659b3e352e0d1909aee3ce71ab1108b156d687193f59e548fcb156bb6a9a69612584d6b2fda2965c1701c72afd012b4d22a33a5d0e6952dd859a6f49e8aefb752bc1ac232cd6da04ce3d10fffae8557632aea94d61df22584e53)
(br 164
(pk 9 32 0x1df7919c264d535b4e691a23167a8cf93fa61a5a6c6ba69e69729f576314483b2b4facd515baae0d335d9a44326a9acb7c9f5971db35d3b8309576697e966b618d92fc93d79e462967eefca3869b3591cb299be35d75e59adf9bc794fa5f28baeda6378f594cdf90f4b622fc94cd7a906a6e262115b3e0d794d09f2b155364926d62fc1bc63104972d64d9f653590f2bb627e95ec909755c1a8ab6d7c50392680bc9a51455b5ab657b3cd33ed4b25962f2ca69fea3126eb28f756e46b6fb7e00fc1cf84d94c9625e7f3896629f2b934099f592cc534dc957af2cdd897e45394d9a13871092f099e27628a77364df355db7e1bf2fca2f6594dc62178272fa2869a9c393a2dcc8723b2e44ab62cefd9eae9a7728ae34b37e6fec95776491a67d9e63b29b34c49bce34972dfd91bf159ebb26f54b2626fa5f4f93e844231af449fd331c965954626c5157649212908cf15e8d6c6fb11faa69acdcc98b)
(br 173
(br 145
(pk 8 25 0x6fd36d679d784977e7d27c664e8a531ad0f188ed6849fcd3bd11beaf0eb2d4ae45eb39bf9f653c5cc5ccf762953fb5ff89363d60b8d65cb14daee1c354ff9cd06697e0a726a2b0cc9db8db6c49624cbf0cc978b814d62b37edf24f2cbb6fea6f44af3ad29bfc77cf0bf1ad9d9fb43b966ecf2b2c947c93ff0e4755316c121a6d8f2b45997d9e2fcfd4cc5398d7f8929bea98350e84330c64cd10cd5343829f5b29e1)
(br 125
(pk 7 24 0x109d73e7397e7f95ec93edcc6a7fa96b36a883e0bff4f8298915e4c72bb27c667a39e4f95ca857ff9573f0e27c928484ad36238b603966d0bd536ccdcd4a11df3b3c9f14a1359a34b931268429a1c6b4faa6998864cab138e237fc550ed3678ae3ebb4dd229a4c63853009ab45d3ef1153f5920dab6784a660bb4d1e1f7fbaa59ac8deeb43f484214d53cd)
(pk 9 25 0x16412d7f489dcf8d769653e2179b98b39d64242e1c93fe8991b5fed7c5d0e7e945761235320727e4c54ece102c5fd4dbf053499fb9a1e26d382b28dd693b2e34d36880edb7195f68d9b2997e7ea02df95d2382eff55892cacdced181326d19faf7375b7e2d83fe556598ab9c843a649bc99951592dd6a52a7179faf7324f4d94dfed183565e577d2090f945ce23b4dbc8f594d965735596bb179f042125b3849668b8ddae32cd3373a7da3e0c4b1bc6e726e0c85e565d6df025d384df2cd5368d94d3bcf27c00fa2e0fe23abf3a6ac9f7e92f4ec492796bb25fb25173b29bcb46a996642e0c5b39faf3d887a221ffcf792b44bd773c9b83358d391a873fd66c915cc3fcebc12af26c73b412e7161a721e16cf27673ebdd6206ade5ae132667b9d27b4f2db84ca6d60ce49be57b5cebcf04e10b35867d23f5d)))
(br 163
(pk 8 25 0x4cf8ad0a9c7ad983b5ccc178bf029b592c67afeba974a2e2125d4e57e6f4a26ab87b9e338a8873d5f51e29762a3ab7f956af10962992f876bd21cee9b369b65f5118a1d344da51eb3cff10d595e9b2b8dbafe44da512f3cd79eb46c896d7b5c14cdcd2edf242f05cd129c5f8de4bf26c96bceb4cc5f9fa494dcc64538536b14da29a345975508cc6721c68e79dd1455471355cb23355891a24695c5464d6df9beca6e9c68cbe9b9b98b1263f75e2a25aeb26b6fdd64917eab57d47e9)
(pk 9 35 0x13371b31a517292e47ccf2619892a1de66fa9c6f65d4fac83fbfc2d476b2bd9a25a4d0e468de971e95eb61af085ed98bf539bed621c29dcaca286914dfcf0a707c345f89283f8aabecbad6358a9bcd28a06cf9268aaed182e1251be2e8e125b24574c3cbe06b730de06d96531235caea3af425e20db36e4ce55ae4ae9b8ae3e55a159cf15108a8f50257526d886e7fc9baad66b630e5f962126e35a9f6681594bd111d9e5912e314ecd22b65a69561f21f2c49f56c9ab31e4cf18cbe1333b7e60c96d3424fe8d0766a3e325cbf27faea8c6c6a964da305c285e546e793235bf4bbadd59b92ed271895943b2989285ed09fea5ef29b9be3442991aaf84e9485762ae7127d39a69ba5d4ada2aca624e9eed5f099d5345666d9992edfcf0a848b04ca5428737cd6998c2f6a311731daf23597594c9b1468b6b2985b9c264692716b6459f3226cceaf9952b29b6bca7d149d9a564964929d72fd)))))))
(br 115
(br 179
(br 107
(pk 9 32 0x7e8350f3e3f79c647ecbb0835d64bb5ca37d0ca269ff32eb814e4cd52b5924bcbc9f8085987bced34b87ca26949a5ffed74058783358e9e4c7e43d59f5f66ac23521dafd3827edafca25cc9ff266ab25010cc7e0aca297beca6ba329959b4432db80ed145314bd841ba8c5c9663ecf5d6256ecbca74f14d6691282501d9945610955d2bf59b5c17fd0e849324da3e49f453a793005ce4512bcb518356e2c32d2601e70fb5182b289e5ae514055d10e5c46fb972fd0f78335ea6cf24d5e7bb3d5329f31ad5824d526879976e1fe9c6ad6164bda463b43b46b32a2836e89744597440e8730f065d1059ae4ee4cdb7034ca16b7935cf1d88595c19266b61e3b24e8ad0eb745da598d41a5bb2049fe6261807128079cad25d5190e53ec843eaba503f85abe22ed4cd24c020d2bffed475f833ceafcfd6fd0e1622e54652e9d6673f5825872f1462be65e712ac6bada8cd1310f9afb88544d273a4cb3b22c989a8364c5bf3b330cc34be525c4ac47368f8a4bf0c3ff6994e5cec533eb963)
(br 72
(pk 9 32 0x934c01215764d2f1770ee3b6b9acdb2a1dd97fe4509ba20785967640864ce71249cbcc736c23acecd7450f71a7c7eb69e9749304d9a3b10fd9fec5cfa6929cc5c56a50475935a1fb6e389742e9b7ae3597ee33ff2d1b196f88794bfe1d854caf3ff619675f39da7ee2136cb25502e3b34a752b3d0f3ce5e323e75867642688a3355effe63b310d2f3a5e6932b7c287df9a7ffc3327d09e65d9bf955d3e88795e71e7ff5fafc06a9d4a03b31aeb4be0fb584c86d1b0ba71514edb09ac89311f8262827ec29e7c3b3482459139514864c2c161443af6a2cff90f03e1d7f9f4a4d6c829b9a02fb39dbe3593427fd7def7261893ff4bce9d65a20d357d9667cad7389772a36577c498a6c4344eebd24b8acd50cd1bafc73e55495e28ac20d004d52f4fac98b1c7babb943a568660ed8bb3449c3798ba524feb9f4630135c1e810c84bfc14ca255d92f85f65b8698714c2933545b34a049979d655dff12e988667d29404b72decbed85766a46b5eb9a503d02594f93edcc0f2cf5c66ddb5eb9798667d40a022ebf4f428869a2bb4bd86c2fb31353fe2aba164253f9)
(br 113
(pk 7 21 0x1890e12faed13119caafc51b1745a524fc98e1bff228d729733f9d86a3b03f5f69873ee385d2dd941dbcd726b95f048eb8e0798f29aa31de8c67da4a368935499672fc324fdd84c3e4f3763bff8a55478598d01d6ee70698b6d87ae8162e6be7ae5e89668a28ba2ffd91e41fcd7db2e9f74e8157514b30baad)
(br 106
(pk 6 22 0xc3ae348a76335dab693368c9becdf317f8a91d8d143c23b6bd49fa58d55d91b56f26328a43d65fe16fbc94b2da1ac5c0d2ed8d3e5b369fa0d21e949493f71ae9edabf)
(br 97
(pk 7 17 0x79b549bcdaa10ccfa3cf8ae5e3dd7321c94d710b53b8d72886027fbcd0f368b09797f98bf0ccfa80d29fe6af715e1d42a566b24f736a1d710cbc1ae114c40bd1426c917e979485d910cced8ffc36d73aad76c90ca129602539e61aec843a2be02e34a4fbc472df2df69ca897aba511cd52b5010cd927d5294bc53fb60bb2b963)
(pk 9 27 0xe395f084d76e7d0ea1fb697c0f2498c6398c0d04a63e76d57c494394cb7a2e63a1676f647990f29442ec98939a0e87601f5fb9ff0840f49a1aad9ad4126dffda8d7a626cd0ebf1960ec2a6890cfe495c9ac2edccec1e6335319f0c79fe3655877f3c9012d49763ff3494a36c959978d665ff8127fdc126119344fa1dca0e853555fbdd925997815098c373f34fc532828b36cc652a3b409945b085d056683b355ee43b4323ba9c16c1bfe127fc9bc5ce52da2a45b2d1abf34994a721e6ab372c6397dbe7972cf4bcff0ea1123a165ed8a3a516eb979b696653d7d2e531ac9ab57e59b69b4b329fa7076d4a42aa3b44537be1800a8eeac346a63d903c49d5a1db565f60ec58270a04c62e4d9a8ec35817ae8abf69d7c57f26d42cc36334d26f3b2079b6dffd997082f25ff172c77d0c594257bc984b9cfd597d98c6612794fa7f592bbe38aac94b2f3cdb655ccbc679c1ffd52ed9495ecb7898e771e6b9b2e7699b981e80bec52b515fb453642d5d934236631f4e6d97ca0d409fa62f7349be97abf353dd5f89529085d7))))))
(br 161
(pk 9 29 0xa51a81f7634433760d7db690f52e93b30d1a75bed881b0e5db68b36e6f2843f290d4aa39445b0690fb46d999bb715f90fff2a3a7caab57e5177a8ef71ad2c04ca4bf677257c6aff2b866ab6698ec6387b311ba6358fe12ae4d9d2b69e26fdaf5458d65d1b30cd78dca22f77a477baedae5765251697427790b6e6c03d6f94f47dffa6c240732ed2a34dd4752a5cc572653d46e1f9c1a98f38c8d769d53f610b1e6d6e72e93b4bca26fadc5b04fdb5bc8325436e528e152b3b4ddcf6e978866a2dcb86b8630f6e1f33c8042d8eae435169730d2dd9b4c3fed67967cd9015dd1ddec6357d9b65de5a435162a4bc1288d06f283b37c69c595ffcc3b90cbb99fe6fc5ae71fc0dbf4b93ff256a809ff318be38b9175f0830974f6e3d355cb3c6febe68d4c9dfb6e8e40fa2095de68966b93296c16d55a07a64b6d46546430560d9a487b5d4757d2f1f9442ad588b31a952185b5863b7a51bf166b5b9a4433596d4706dd8d63bbbc9d83d57ccff91abb152dd8dae0d0cd2a8eb9f3064544b28e9d6ffe8621b19b35bbdcdf1679d1cf34ddd8c75f0581cbbaee1e9)
(br 158
(pk 8 25 0x1c6688666bb71bed3594cc868a4fba5b349b7ef44a42cc9ce25611ad44a56a61739a966db7e893ced652f79daf36557bbdaec30ceccc312ac93b35b4c6b09163619813cf2e1d5c32f3361a3b6c22fd53439375d52a2b5ccac252ef1a3e8b5edc68d92767a3fd9da95536495e7e99597a2c2ef0ba1f468b72bb26af470c84a99b9d477dbd10cca94e6d998dd77391a2a6fb173585a8e1fbb02d484acedd22a2bf794a1fbbb9)
(br 176
(pk 8 35 0xce54dbbe4ec3214bdf0b32d16d1af168d297d10ba1f25c8d51d14299153b57267766da194a7a27d4a43748583b093213329e8647b764b9be3f6269276b3fe77cdf454cc7b263cffc14ca516b2216299a6c16429787c221866529940a6ddf2cf4605abb460b8721f694e59b8c261fd729515b429e5e1dac0d1468917e039476fb8d4cc86e3499858966ae9b4f83ed62365c930ec17763d1fb472f964fd2a195b32ba02f76bc9dcdca24dda616df834d101db342c471253fa12571ada59f3b595e469be6e659873481b3e1225fb2a3c51b336684456df83fb6966d1b4c2cfeacb5b110a1ba771c7706de6575eb2b9da8c2178bf4cda7b338ffea2f16c86b1ada0feea8929a4b3623a1d653f2e0bc9748fcfdb91a2a5596d62e6219c37d8df572bc3dd72761f0b15cf)
(pk 8 25 0x596e5b90f6e1d6d383b71a2bf6fd4a2ce362a4c1a51b905b4433fd16aedf2e7ed39b7476133f45fd92e4a6caed4ba9301bb96b529be85841da5e28de445caf291c64b945b7e62658727f2ca1c74ca0fff20405e1ac6b634acf611f82f350fdf1ad0e46ed9faae4dcc4b9936134bcab41734236773b6ab796be346f86bca979bd962fca2d18a9728dc5c48ed646b45c274743cf7339c0776e879a24ed5d265462ab957e5581f4760561ae34fd9f037dbdca2b2c57d3668bf43f183a653aaaed5abb8d2aec9aa55de97b92afca597bbd9e57708ae1d9fe1d5948e6ab257aafdde771cf015cb7e51719a57a8177aadf454b907966eebe1bf012e491d56c92b59dabe557ebb1ae5e3596fce46a7d0f982b9bd0e43a168d85de1f2bfa62bf9b5bccd8d3933d)))))
(br 111
(br 175
(br 125
(pk 7 22 0x8f4f8b3421cacecc25d386b86c3d478a3f498d7a424ab7347aa10b121edaea8503a52c3d0e91d3e9368bb0d088b17ca3b85f96472ff276c3f5c4fa53871bc928a01e4c7eef86bd9888551c0bfb3d526ae073d77ed195e226935a2b6acb5ab43f0fff1115d5e215263af58bb45cad0ccb3473e8faffef8d7ffcf1aed9b7d51dcb35f24fd884a5b443ddf1f82c78efde63)
(br 107
(pk 8 26 0xf2db1b68f795cdb423c5d1df29f5c777e7f069f2e6995a9aa3e0799cd9b2a110a53228090bd13fa3b866673eb8ac0f6766a82b6ddf71a3d0faec3caf18994c4d76edae39ab3e282fe1c8d71adccde719678281f49d92248a72f8fccd34b5089aa4f6d591ec354c9f421d29405b66731d1cd730e3cc607b6d96be4feefa3d9eeb34ba48f77ca587becd2b7e719353181e4a6f20a8733e53)
(pk 9 25 0x3353fffb5c02ffb4d3fa7dc76e6a2fcd71e8b44743df66a98a660bffdc6c59a66992a1fe76d8bb08bdff22f11c578487945cb7c94c40bfc976d6e531a417b1722a05e3e10f35cefd594c02f62ec2468cf1c3ba0ca43b9cbc4c424d7aa4d3731ba7348d67c1d1dd5f90f936fa438e1d23b794c4178ee66b44c6c470f90659a8b8f3b6c3c8321317d36c3e331a4bfe17472ca6c257b0f2ddd2e7093b866427d01de965ff211cf88688e729909f7be65379405879f58bbbe1ca16de69fe426bf8f780dff90894f6eec67600f3d7c283bf508db84ec8753be69e244678f3c5461211419b3695e8fde4d469e93cb1ab3fc251ee9789a26973a8e08ffed91a3caef3f358b94906ef0fb5d92805eab4908a3cb23e61fe5765ccc667beabe0d358bf3d171d76c3ddf0f8af2fd0f7fd669fef29f59698bf0f9a2ffbc6a38cc5)))
(br 164
(pk 7 25 0xcae9c5ccf90851abd259d9a249fab22e2e6393e85ae3f32dcff86712db215245419b6123e1980b95b7764fe9f1cb2990aa6d7053eb9e3c63e46765355b467d5db7e07b5e6b57d1e637921ea44cb3751c6f59)
(br 163
(pk 8 26 0x1f2211cd478ee39da37a8eff2cb29e7b7e6feca667ea3ccf12594981cdcc56d4cf394c4768da2ff3c3424aef2ba6632cc692faccdc97a99a11d0e478cad7692999f9aa3bfe2857da753ba74411c9bcd64aa983fa8eff71a8f15e1c8d630773c78acaf46d9ae3b8354c899ec666e4a9b329f1a67eba6fe667a487709284a52d73e912a77697176ca6d79aa4449d4665771a46a1cf41215f682b06c9dd915eadc68661331259ade62d8239250e97b7194cca276995a8350131ddef242147f87ca492ef1379f5605ca63d59438971aa3a3c8de9)
(br 183
(pk 6 20 0x1f9cabe49d9ab34f6de4ff9f1a26468cdb2995603b50fc29db9ab46cbad351c14c25316cdd54dbcd17a6e0d1b488fc14c2551cc536f306a1d44d2e98a22dbaa6d763)
(br 179
(br 125
(pk 7 19 0x5b9aa2b7e0a0d095b52e691b47387261b9cf893f413b327c07073d6dde647c518ab8296e1a1ced00e9f6a47ba9f4ae12b9db52ed989ab23c66633fcba22ff68eeae7c90bf9cc628b86986d46282f02fd39d74ce7198ff517933aabb3ec9ce6e6120fe1b31727f8e73c056482f18f1d945c1b236a4ff49698fde227eae3c417e6b6c0f31e5)
(pk 9 27 0x7f9d70ca43a5170f44a0eb8f6d643332eec930d04b2e06997d729997c44fffa5eac571f2adb6e9d2eca7012cb45337f3e6975b9cb3653626530a3ce7b6f29bc98b4d92aca4ccedb788e7fcc738d9b95c73fcb396be07a3607f5949965091a6935146e398b4cc70ce53f30e63cca67e1f383194f3f2c84a47af148a66391bd48dabe3d3199d94d2fb6c7703d1ea05eafb4591a7cb2998fb51e49d7ccf3f027abc828fc8729c7db7d2c927b55f6531b7298698e140bfcf3f29663f0fa3d24ff2c81b4fec3197cf2caf33ff9e71e1f2b9e694cfa2affd0ed30fa0edcd412b2db71ed313251f80ef14f862038fbcb6aec6b573f9c7c5c7715ebeb71e9b77a41bfe5f15e4fa7f03d26da6212987651e1f27cce63edff9f42bffd061991f767fd5b29fedbf2c5c1fd7a493ecb1dd5627ceeca4b5dbc557fe04bffb67ff936c77420efffc710b2de2f2ab5de68b7ab570fe7c5))
(pk 8 30 0xae4dcfbd131d960af374e971e2afe7da6ad9d59731ddb63d3fd8c00b2983b85ef9487caf94cf3db0ea6e0d669aaef759a82db0fa98f48904bccd5330ccfa9b2bb6dc7971a9942b8dc537b987cd557e3f66dd9960205cc52e841223b4b02e4263c18eaf50ebfde657310e44a00b8db46e7ce5126e85d39c72f262dfaf93c47269906571c93797a82b18ef0eb8ca8d97d409db4b3179b9cd4334bcf8627a1eedc51cee301d26ea9b71d8772a7c3336ab9d549ffb75fcf09b0179b57829b9ba7794b815c99d5f3da6ad9d5973748eedb1e98d1a0733e1cf3817feacb9b66f2ca66297748f5b66387))))))
(br 107
(br 163
(pk 9 29 0x19a2b690d4a32023f5b72bd473285dde0901eac2c948ef9464af0e8b51c7acff45e66202e3df2b1aaf87b17ba80e62a387e4cf31e768581f57ae066df9aa4c854aab51c5bbde7ec6a0b093147c567f7cadbbeea834648d329aac14d476626a98c3eef6ad75b8defb1f6228d16eb05f528ba7fc4edac658b0e65377bdcca262cb678555d9498cb4dbf3ea36f2d735a1d3766adca2368fe7a8ef74d9dfef748f4c5960bc182ccd52d954d6efb05c7ebc1f08bc82ed748f50e6377cb85b1d6dd89ad0e163555ffb1103c93650546c071165b24fa07927d58c93318c82fa9ac7cb73582a1f8d05e532de3c2287759091aa3c526ee9f68346fc867ddb83fb41417076ab46cd6d743bfeb2f29ff2f1be3a04b95d3c993b1964fa4cbd631ef89127fe22db2e21c25d40f147fe00a0249f4a5c4414fa569eb5f5d)
(br 175
(br 125
(pk 7 20 0x1ce57c6ff7f527cef8fb257fdeeb2967d0b68481baeb2cf6a34fbc26029796e65defe934c8a3f6bd381ada6a35e70a6b8217a174a7eba39c07c7a1e6ae97bb0d2f1f1d38915fce056fb6e52beb21f7553e7d930dfff0f9127dce7d036e7cab2e963)
(br 120
(pk 8 35 0x1908d430fe536fc1ad9b9cc5dfb7ff404fadb94ca2e9aaa382bc7d2f0551edf3457a76c3c19ff8109f1f2cc250c2e797664ed377495a1d2bcd31e39e3d298ff235279587bbedb3ea90879bc5f8b6320a8751dc74bd5f95b3f83a93d724f3c63093e9aab1abfd5d1146808026974a3f25de37dde59b4d1e0d748a8e7dbf18e1d147d8fe531f76e87468c614ea932235e7d88c7b7c9ce631ff955e0f1d3b28eecf6f969d23a02569aae3baabf51dae97b2526330c6ca69f48ffea39aa8095a28cff8f3ebbd9c6ce3c8d67b3502daef949943ac66aa0256b29a5e69749f59207d7cea37c8d1f49b8c646f910532d7c3ae9ab077eaef74a1cd2e9d27af)
(pk 8 24 0x25f05354c866b348c8dee9438b3562ddbbac1aeab688f1d395b1e67498cc44c5d50f7fb66affd96e6db8d0eeab7cac611e87abe3f19caf70536cc3fea6327fbdffce498cbfd0242afdee37962bcd3ed27471cf56e97945d79af2760ff7b69d347319a565ae97bc83b6a38e756d359c76e1bec9ce433ed1a6ac93b8c8f8475e319f96e478fcf87764e68b71fef948485f6e6f196686f630ecc981caef79ca65581db7cecfa73a0d97485e59aa3bbdd26334850cac64ed92978cc63418331d0cd7cd41485b59a6df7cf)))
(pk 9 30 0x1fe6308a7c5b06baa6a7acba1ebf4efbeb2628de620ba3a694b36d90aafbf9e498f79cffea0a52b68f65c8bde05cd5451993f0e02f150ee90573bab2d1a1c7fe19b455646888f99e046de282bae5ca656d2ea9b590e7937c7a62dbb709fcad981e4a76e979082eeb068feda183b71d8794951b2cc502eaaac94f9c1de91663ab95b361ecd73db929b69aac62e6ce738367fff1d4ef9243ab44fe50cde881e1def8ca3f146ab7930f6766ffbbee73152ea7f931fe4a7531746763f146198d388a6656b7eef6355b4d3ef21f0e91a635b36849ff84ad1976635146f317564b588d71c51b0f1ddb6f251093195aef35852073eba4d8c61739f4dba5374389bb76356f2996ad88c9bbc6374b9dd47cadb58ea86e93a5669300f926282f08de7779aca2630b5d3be1dcf3bfcf8304b9d27af)))
(br 125
(pk 0 0 0x0)
(br 183
(pk 6 21 0x6cc8d755f4bd98d2ba8402f0c8b593ab7c17c65d8e4970e0ec39ef799e692c307d97298db6dea933a9cbbcd5652fb5d5b21adcc6e30b53a29e747)
(br 171
(br 161
(pk 7 29 0x3d9c799c6129e8fd96799bd8b83bcf0f48d57de898d37aee536de65cc5b3528af52eda4a69fd02cb2bc1db1c0bbb65bcdb4e4ae98dba6e18d57e3f40b6a7fcabd07646bc596a52bcc6978f073766a843dcd778cb76aed5bc87b864ba6ee9de4a22db837798e42f3235563a2898cd4252eab618f7a41b9f3ba7123f5e82b09439da4697ac65104f4a04af32cb92ed5de16fce53)
(br 175
(pk 2 1 0x16ebb)
(br 100
(pk 3 2 0x5dd6ebac3)
(br 109
(pk 5 15 0x2dce4c76d1eaed1e774bb2992c3d631fbbe8af3)
(br 121
(pk 6 16 0x1217ba988fdcf76f2ca6c3875b9a20ed4acd6786aca6253e636d23431adb1bf5d10fc8c726329e7a7c0f6d6da3ce5d489b6671ca952f65361b359e0ed0f)
(br 113
(pk 8 29 0x12c1dedc8a7c8e512097e84a90bdc18453ec659baa4322a58b63dc4f5989d7a41b9e03bd429f1599e459334e1179a350e74e8a514fb2990cb33f5a87eb529407653305ed12582b0e8342597195a8898d4a3f18b83438fd4a0798d9de5d3764556d4a07b173175795de68ce9f36c868a2db8d5bca0d43ba431d9d3ecf289bff165327ea6c5cb3633a4d38c60fae8efa4ebaf7794f8347227cc75dca66718e942e94b8631bf469c12d4c72508d4b81ccef32ccd4fd317536d2d98d49b25528c4d1b7004cf9b92ef31de7d8bb0f9cca6237c53728a5dcee32532977d26f2ad9a8e40f66bcd86a5031acebb45312de4dc1b9d86115dedbae799e9618d86a5cb928cf8bed)
(pk 8 25 0x4fa1e65099f73bcb6bbe8b9e1f4396e27edda2eda447d0f28de811dc68cbb6a7fca6173cb5f2df3eba6780f6543fa46fabf26ad811659f74b6b9edc963787d0eaf1ced9c72ba425395d1fdb794bdd2da32ba7748f988fce4afc557f7602998bc5e44a75d45dbe309f4dc94de297ba45394c975d08abd3fb3c1d653f2976992f61e3903c1fbbdbb68f631ce9f428f3184e68cf6543ede186e6cac4743a9434f29e79958dc6daa8c5387f235ce9371c8331de247cc6a9d3266792525faaa523586f2adb50cbd526b71cb8caf4568a94d43b)))))))
(pk 9 28 0x3e5da5c3f88ed70ee8db5f6bc5c691ac941de4c1fd9c37e55b28b1751d864b8a237298265c3b84dd92ef215997253d0770eea2e6fb2995b8acd64a079e8c683e5913d4b26533dfb34d14264b9b80a60538a46a5d5b62eda7ad761a3d94c3ea38de0732c38cf3d7da5d0e24a36dc22bb2bc96638499ddae7b9415bca3c3f5d30de69ba5d94c3eef817f2a75599e3de92cb0c595d1e84db31861d4dedcb66faa64ec63df8887bd665fb05f4834d40e8c38bdd3e552ba49d889abc448db958c3df21ed75df9e1466d12e97d834d4c716de6ec1d73c4db92d8bbbde28f390f1ca60d0765ee9ca0dabe62fb2ba96a99ab7ecb77aed868d3bec3ab08bdb66f9e0b91aa3bbd0e63802f7374f986b9e875768f16d47778997194d76ab788b6397b9e7a2f74bc98ea21475b237badbf5bb4de2137d85a1d94c61785d77bbe624955a2a8e4b4b82a1))))))))))
(br 122
(br 145
(br 139
(br 182
(pk 3 5 0x6bbfd0e0acd74f63)
(br 169
(pk 6 21 0x11ad88cfadcdff51670246da90c23924fb88c705e209435cbc168da2982b2cc8662b1aeb3f89efad7902aa31e157483b7c8b60d)
(br 155
(pk 7 22 0x11b659e76a1dee9fdf8493c6df10d4b9d5ae9709e320a190e2c2963688e49f4238c35a49c86ea0da364ec2679873582e03a7c2cd169848e6c81bd26d06d3f8598c0f751c93daf787def057026b91)
(pk 9 43 0x1a817754efdaf16194b0a66b7634138e3e810b07dad37f3d4c184746756da7cc19a5a3ff2aac84ba52e36d846f57cd217bf68caa971116d64dfb8c6f4f954d2718b38f652e6fa37b496e9090303cdffb90cc41116c35bba98304746da30ba0c69fad892859a20536fb25b309ba4c9d19a92fcb0f4be7b83d3c74a7a191bc5cf2d65b80d2f90ffcc629a3279c84ff167dde6428b8c44d14cddf30616c666ffa5c0f408e5ee613271ed8c7a3313ca1c39de356dd70b4bac90c253ed1988e464f7e9056e318c3fb661078fb1b03f91271e5d2bd096baf00dc638fc9ad2fb468d90e7dd53ea16530c9e229f18c5add0275ff36946f177a6e69191e5d58d6ec5e290cc52e2db2b5e12ce26f8d2e432a8ca1cf73393cfae34f93f986fdc6bac517e3792d536ba0ffbbc86e96cd02629b3fccb468713a5dafae8ea03214f93d151b40abbde67237b622bd6577cc5861a35caa220316dd2a9a09be6ff253d6e77c39364e6b2589f1b62e60c4f6738d2455d183ab389d6e83bf35d7c211971afc6517306e3a5f6cc44f431d53cc8f2c70227a977cf1079e5d3af1a869e272f30965cb))))
(br 182
(pk 6 26 0x42da91d9488a3ff65b460bb5ddf3aa9e577dc43034b98facd44e87788cf217b1679b39ad47778fdaf)
(br 155
(pk 7 25 0x26f0426871134af4fa0b8a20efaf4f30a901a9f4f424f85c82fa296bfa842a4eac26b19d7b6e8c10edd4b444fe31499d5bde7bbcc45e4af35210ba4693f3c0d791633b46e533d946baf6d339f83af2c61177dc627f78fbe4ef3b98d84cf963c5ee670bef209f95ac331d1c0fe4222cf5755feb9240dbd1a77a29f2cc0d4ff267349f4ad0974b698d47297b)
(br 109
(pk 4 12 0x757999dd21678a798ffd6ed787dc627)
(br 117
(pk 6 31 0x421a8a82d1a5d3e4b718589cd781a362b5481ec9249feaa79b5e2728b8cceaff0d1eeb1c729c2859af61af9c39f49e1d1f98a6d96f7)
(br 153
(pk 5 16 0x6f5b6dc6d345222bde4cdeb6a6b7b1ac179ba4c5ee3f19)
(br 185
(pk 6 27 0x1368385a306d336dadc611fea7d30aab2c9b1d34b66b212e303e23853e1299868aada6a9f621f4af53d22ae6bdb2bdc7e32f3)
(br 94
(pk 5 22 0x1d46a139e0d4dca2d99089fa38a0ed531f80c86c2640382693cf49b7cc4316e3ff)
(br 119
(br 202
(pk 6 24 0xf05641a9b4be3e413198a6c4c23fe0d82eb7127cf0a66618730e5bac0d1d348f3636b71a7dd24b)
(pk 9 31 0x2e8a593beb0e9feaa6b4cfcb0c7259a3c26c9e52fcdeb4d012ab6c273cf31b4780d8fe5ba157e0d03e7f4751b35b174cd5f06de60ac735d54daf3e0783ef32df17f136a91e33e5b33d5b75aa6d7294cc58b2daaa618533593bc22ba110d4cfc99f371c81e8f2cc5b0c516ba59ab62cf2c969bcf93fe25bed11b1f12076ca9228b00a6dff94cec85fb2f3f099a2a9863fe59e2fc0cd7569afa8eb6425861c2927f551c9a2031103cfa2d93beb042215fe42c0b1f05892e16be7e181f09cf66b2c72ffea7f4f30d99f9d85bbaf0c885cf986060442edd2fc579f1187c81ac9676da3e8457b499e78f96d820b094fa581ed462ed48a79a6eba07984349e7d1f310c48a58dfe11628e1eef96ea4ad12fca1d96ce7515ae31a949f5c6c7c8b612ef92596397fa3c63e2031bcd257bcc62d6dff49d4a46fc778a03a66452db4d055f4781e4f6195d6e69fcebb4881d225158da7eacf17e9bdb03a4406c184475223e2c0b6881e5782b43cd1e695df30885a6e1c4b0fb52dca426c9414db2c1d92517a3c9bb6bd157ec7f57d5d405df64b5d979e577c82b01e163))
(pk 8 28 0x1a87ddf788e4c179247779818c848484f08348d4080ecb797554caec17064f221d0248d220d0768101a1c86833e67badb52cd233e7cd2873f1e3e6c6752a8fc96cb06a5d64d41589e03a04066ad9aa6434111b841a79b1ac9d53b00e5cffb9675a591ca5776c328491df945d0e434b925ae0ecd2b2823f31b476e678efd2412184dc1b2c1d93c96db2352faa6b737dd2d6197ae116e3ff))))))))))
(br 120
(br 139
(br 109
(pk 8 26 0x18439122d05cda2c64960eca214ffe9335ee1a5989c0d9b4f8434543cf8ae1a7bbcf4b7e7927c115ffc9bbe904863259a7f6872e9c2d7f57571a2b7e6b6bc97f68271969661357c3a2d83585d2f13eb6bfec873e69716434fa0782bdc017a7ce382af9a41614438bb439fb3c8940d59e933b8827fff91d5250b58d7b9805e1de2f3febe076f1390366c289daf02abbcda61f592cc9e9fe7)
(br 182
(pk 7 33 0x23c8ff74084b2407f70474385d2166ed81eaf924fa9b62e789dc03804ff78b8d0eb77504ac5f668c5e1a2c492877dcdcf747b375c57da47bc425ee9b3ece8e442576d9e317a6c72639f55f6d670368f78abe4b756481e627d4d9463f0a19521081d6e9e7f8f966270b36f5e97)
(br 102
(pk 7 35 0x2df3ed318aaa2f3493de6ca2db6b0bbe6d978de9ba1cc754daffe1f1fe1a7f851a474ea04a5a37eb4c6925e69b27a02978e449fed2effd84b219492437e4c22c12fb77d0e271c93d368156cc815f89f40bbeebe12fc95cfcd375711fafb792d019ceffcaf3eaf9f49e71516bc7de763bb6b1fcaa2d84a9b1c9f4295f97)
(br 86
(pk 0 0 0x0)
(br 155
(pk 6 23 0x6df275608de62f3409830959db0f27c5b25ae2be105a04c7eceb94c39a0a07814d5f73cf48518691f5f)
(br 169
(pk 7 27 0x1153e7cc183b45ec2dfff858b659b6857552cdd5b789daf36b7ef2130a41ea4796ffe4f6bd14344f7d2291fe66c2106b47f6769dc2f6d2cdaa27c26e39be7e90da62d82b2ccaa275bdbf25f978b5e9b3fe2b49b45746feebe129f6c4da9f0f94b5ea21197)
(br 107
(pk 7 28 0x133e550f88b4662274ccd179b2411ff09359a267634427fc68a14cfab46c3fec8b5f0361ddf37e0d527d1d5083c0a68711aa459fe078a3da0a647ea03874521f4516d0a1c51bbe6d2474ea185a6e2dbbe8be40fc206a89b65c6d87e2b49648de577ede38f9515e8b0f57c5b288751ef2690a0fb09d57d2794a04fea5e0df48841baf)
(pk 9 34 0xa3f41a12a29a203abef327ff8ff0a6f699ad953e5987cbd0527e2b7e27c5b3582e62c3c1b46e2b344ff4b7e0a652f57ffcffd727f2f5028b3dede009a25980e9baa6df84cd632128de63a5e8734ff8e39f1966b5c3fd5552e75609d42577dbf2ab5d2e824e1d78e28ddf79029925fe2d3ff57d36f33eb6c2cb34f9e2aa274b87f68f1b79fe773aed96f552587c4eadb24fb643dc7db7fdb368cc46296f356c860ac96b9d3c166914c858352e440f0962dee357a37fe629d03d967ccecb6270b0946f1943b35374ba0a1021b28925baa42f37336f90bfe164f56da6092da5c879f2ccaab2421f8101a129734bcbdcc553ff4dc072ccd16b9ac256685a1c3e27191bd0444b4b7bfd48233f91b4f291466c561b3441588fea87a1cc76ea8a7a711d8028bceb371ac3b2cb491e6f1dc141fb3eea43094bcc74f0342224864b0a2ab8d0e2db2af9ac67647bbe25643f941a9fc120d2783b12e29aca67d2f79db12c87e67509219923da7fc0ffb2de0eef33c45b146e2b35464b3a619f7b7ed06c3a4101d15ee71e414b8343e3bcdc59db6efb088b2febec96cef2b4c03f536c79545b0e87c496f77d0bcba7fc4f85af))))))))
(br 109
(pk 7 31 0x570ee0f80e743a3a8f8495a4ec13181eae36938e5ee554783567cf091f5b3cebc9e7d95e2709fcdaf3ecf4b52ee738cca664ec072ccaf13cfb51ba4d17598cfd0984f64b239c21de2858fcda257919f92f53c8c69b467637d0fdd612ba464d162e9d2966a360ad0ed71dcc3b7dcf70a28eebe2ad7d81baf71)
(br 155
(pk 4 13 0x13d3e696ba08b53a8131b8efb0b296d)
(br 103
(br 143
(pk 9 33 0x1e23f58feb263b7eafd2e3f3545b479a50554ae1e5ee4bb731d2fb3d0e32578a81296b964430d75445caf292a30b21c2b2cc3fb3ea3d659c218b0f22a5cf8decd168c849495d848a1aafc0d5127cb675c79a5540d0b312a36a357c15baca2552b851540deb0409e197229f8e897c430a82aa57da06cc2960ace16f89445f84dc6db61f6e4b54d9ed74dc3fd1a7349861c6f16c4bda2289f73138c8bacb327cc869e0a5dd3e60c9662b8e638b682f1f315f85d42c7e0a847505699beefa5de2af1f8cf396e0b8491257d5e21f1c1dbd3a78a141296ef8d1d92d1928b6dddf0b66ba745eb0b6468b4a98682b73858de819f08d75a1990246f40b17f1205c7624b16876084557cfa761966cb965d5036862587442c2b62b037a8111f664ecb32e16912cc512f17193683b64b66debc2739f93e0029febb28f38dfa57e63c5e75cdc1d2d869e090517abf16cc706c2852276825b65cc27e6bbc45b4ba2f77d3e8f57e0d1ff3aae5)
(br 182
(pk 4 10 0xe3aa86fc5634c757d1e647e7b258a3)
(br 202
(pk 5 17 0x2c8de09ed5b9be8384850e0b98844fc649659b8dd6e9)
(br 154
(pk 5 19 0x121445c1a8aaf95e247f119e0c7e523d278eb4cb3594fbccae1f)
(pk 9 38 0x7eaa019040bdb995e83fd8bc827e9b8645762aa5bb5b5f28aaf631a76510bf5783a960f823942cd12767b3c628ca1cee5708c7847dde43191792bbdd1e5b3c74c0fb4f299fecc4755711b2110d3acdc9fc4509f67884ede08cac67e00fec85045b31596d18f98f52c15fe2058c6de8d396e1b2f7ecd70d2f766091292ff70373b18d3b034b63f15d89744c64edc718f698c1ca2be3de428b797846850b439eceef7114795c468f8498acbcc96d31d32b8a6e9da66207fc7f97b177909a3fc53f9fa8bcf2f7192584e6e0c8eab86fc2868ba6b1a77dbbe6721354c706cda0dd920875ec9fc0c032b8f96fe601db48964b6ab843d8eb4809f30ee11068f4e362e9d3145e3f7f5aeaf89669e084f2bcfd99425f60daa81db587a64fb690f84ec1b719348d380ef665433ec59d545e639a47e321f25bccc47482ca9e052d944b315f140d32e9e6f61259a1c2d2dae2bf0875e24316d53b25a25abe10c2507f58d3b4ebdc228ad5497d50ee3b22dcb437ac652232f1ac68c2f65d51d653a6279b2c578bdedd3735995e5eef14f0884bc9bcfb16653f0e8c81bd659b7e439f)))))
(pk 8 31 0x15b25f34453364c5d5152e7d4ff85d66bc2f9ca92bd92eb38f208e8676c51a02ae694fba4c69d7890462e92968ab24fba88acb6f593f5b12d8df675cb8ae4f3f1ace9b7ce83dceadf04c6c906c063bb3cae6aacb370875b3ae4928a5cd2e94f98d8ba361d78b6d024f1fabc4faaa90fa2cc79df7d5724b5cd742621ee3cfad731bbf92bd36cb877cdc2697480d36db4f93c7c16c23f288c9a414fd4b88845d3d7aff23d9cabe3ae1210e8b8e43dd63ba36efb35e63f73bee8e3d17a3e125506b8c45b6ad82944ae31cb9a53ee757d6f6709ecd12cc23ee9c2cfd45e692cca2329f4bbdb5e8a128745b1ff91efac1db791e1595e6e3abe123d2d16f6f6da3c066751c7a12caf3296bdce2df7)))))
(br 155
(br 139
(br 111
(pk 8 23 0x97de58c4c0719d24c18e5c65eb36be68cde8268b3b27d895fa781bd24e8919de49e6bf37bc77a74d616faca3f7d99c9ea465daae2b9b7c98dde2502764d17da295e598de7d54d5fa11842622499fc220d8206ebc12c3e337ec618e6b0c50975337d9c8f1efd7368733fb09f90edaaf0c675f61439249bc37bef3b8f15c3fea8e4fd699958c67e301c833e5794406a157e393184a1d2927e6887bc9d27f937eef598cf7a4118f0b51b8d0501c5fb4c010df65f499b4c45c60385eccd32ce137310bcc16cda8d5634b311da7d888f3ee513f34722465e1f4f5)
(pk 9 31 0x81758f7b82e160b04c227f4d9a13139ad6f789f4a237f5050bdf90cd71c76690fcce84d14af25e3631c0af55f0fc0b68f8e9f05cc705df71bfee51afee0f1c89e43c3da654234613da429f676c3d3a260db321a5da996f3f62bb10ea9ff56d146ef84a57d89aa42510d03ac69f35037e8b0f676078e5860d57da429ca9f00e759f4b9a2c20ecb340c79a93c48d4cd3e837af489df2ef88549b6091ff6af8748af26ad366cf9e45ba48bcc4d50d27fc4263913f0d03647be561e379a5e4fa12ce17fe2692182ff0c14fe57a7c4e8bb43a0da36c93c93c2d67aba466a94eb522baf1812ee694a786817b4c5fac081de7f6fb8ea8ff2ae6d41294fe973193fcea041e71b46726d128b3354143a5c250b27c3508e0c2e084d2e038bf0941716908515d37fb0fbb51e24d75bb8d2e697d8355f67ef))
(br 121
(br 153
(pk 6 23 0x187e6f95ebec0f0913fc4b9adddf325f3648dee3abea395e57c59cb1eefb0f79966eb3534a8eae7d13d24efbaf78e4f30267)
(br 111
(pk 9 25 0x37ec413f66747a79973de4cee3baa970d16fc64fc5226695c44de22cfa0b4482250c6084e1034289b2cd3eeac79f9c69f2c91051ff593fde5967abc6be90fd8cfb6a320d71e329e9d13de7bcef0a77d7cae579484f9ff29e51ed51e5967f66c5129b3834f8425df61eef125aa672965cf26667a48c6283b25f82f303de29d0fea63257bbf8fb406f494e3a9bacd5d2630471a4b3fabe09e368c9fd8792b0c138d299a4a4a6a46561c7abec336129a6c1dc7937e592d49478a781eced5f4ecbe07fb86d5335978e09653eae6478fb3a4f3548f0799b9d973295723ce3f129ef13fba5534f71d5f65bd129b38bd048c7ca7d5f047cd1ce183b0ba1d161e6d7d3358d9d95cc3d9de51aa9e61e97794e7f5124e37781b8aced87c53a319f892fd0e93f93a1d127dc32f4de1fabc9b3e850ceaf078ad619ab04eaa4af47)
(pk 7 35 0x11ef212808de03b45c77350e6b1685d1dd1b0766c11d5f77d2ef45b5c703c9795f1223cdb8e8d87fb1e47c538f9a57ffe823e532f7c3be7b0f5713cafe6755683259df7c77570ebcd87b0f291f1b23d3b32a357ae3a28b4f6f2af33425e6e3bd164b295a07a49960467926be7d3d93c0f2dfaa3d48f365b739229c7eb3a3ef79e4a53a16b8eaf9a23b94f9f884ef9f8d1c5767)))
(br 90
(pk 0 0 0x0)
(br 106
(pk 9 29 0x7540bf0dc33716bbd634cf4fd97593e8a62b33ab19f40d6ba087757a4e18fd87babd177dde0baa4528fe674e80de6b3d09048f0d8c691e29c333a74d39d6022ce190a3d87babbc74ea335ad94bba452d79f2bd05b71fc27b5c36fe88253b46f59316146c7eef83f8741b16b0f248977c4da66ccc6f4124949a377ca2133734ddb336c1c25997358880e2d3105191fba5f445e160fe23bdaf73056129b5893b6cc6277f56a321fa2ba8683304b320968b33fe303423845a9deb137429dfb186660ae3208fe3e5c707e2bd619e2af0ff58fe08e3f15f1ec3c5a233e71b3c11d2e3f61b1cfe54ef1a17c10baef8d3aa4a97cd263248636fd9283b46cd252fb3a5ccaf14eb93ac7748c61b2a61ed55ebc4ce81569042a92571f93ff79ec134f348d6f4fd23fac0dea7dd789b01a23844ffd6de18d308b3a9f96f8f18f7f0ccd56a74cf6b9dc82cf2bc0da945778fd0807573a8c63f6ff685ba482c485d6d76bdf4a81377ca949f4fd2bc9da28ebb5860ac256fcc1a289c2646b66621d0c4d7f7ca95c3a22521a6bdaa749de11876bc414c0705c1fcb33e8753e62279715feecb2487c7)
(pk 9 33 0x210cd4299b6cf93be206a7cb5dff301b37097f1a3f996647890bfda216a43fb98c0b990b1fa78dbef5f10f1c31fd0d1c7e575266865145a0efd8fddf57d64920b6e0f0c69e3fea6d78a2858fdd5d2633ce8efa1f95c02f0501cfa69c21b716bbed7249afb55a35f69abec147e7d7539409159cb23fcf1d4759fe3594f414ccc700bc9df371d239a20a568db6e7593e9e87759f43b3b614cda6efdbf067a23fd1c716bbefb579aa3687098fdfa2bf57efc27cfcb8668bfc0bf8335a3704b38fe20f505454cdc723f84cd6168d857f89ac276e3f77d01e0bc3f755999a35cb91742037c40f1fcbe38c1d439a8dbd115fbf38d298af598849efb75ba4b3c7f33b6a8239c9053e0a1335858b47e6ab8e1d8cd06b6f50984bcc0f4cd48af1f82b6093f894bed20b484dc72959f103dd6e97d058867c7e320d405d26b3498c25733aeb9c775cf26c77491f44a69f0b35d1c7deace3e9b59c3acd27d64e4151f5f2a6d7b82765d669097498c4a2790b5191bea3f344fd69bec2a923977ccd27d910acc257599cfbaf)))))
(br 202
(pk 8 48 0x108265901c5ee184a528297827fe3d3ea026779a495f686b666c6b9a5e818d52d370facbda134041b01b4d922daa8f69984edc01d2f8204cc292a3b0769d6b8c70c3bffd3d9972527f554092f28ffc48db6a01c34f657de8c7355f1ff84f6f734b19df501648742841db85b6e72738e1f424fe154b254c43eeae1bbe7d4057a52c901e15bc3a6906fc87bda04f0bc8cdbdb673b134f58667c273fc2f49d6b3cf1b42f7842ca5213b5921d03de267258f5e4b3139a4f69f73b6d1e43ad8210998ffb0c28f4069d2b93f3c51a05014da36674bcc73e92ca5a62713f84ca55f91de5cf9607bc76bbcad0e96f1f36d6cdad261b75ea3d472cd3eeb749f98cd62d6bc37)
(br 165
(br 154
(pk 7 26 0x1dff7b0dda61209017ad89a2aa3da3486317e837599be35858fc86efe3274265993b758bf7f85d9018f5e618aaab8ea2c777980c7acf7ffba7cc3144ab4dc67e90da3679acf69e3af97f9a27eac835970e439ac9e4e7f8343709754f9913dd4fa97d920a16c61f4cb55d186eff259ac7d7b37d0e2707f091f50c777980c924df7f840b47)
(br 158
(pk 8 28 0x44ae7fe515668dc3bdbb66c9438f59e3fd1a1f4792cca19576fa661335a1c49444571eb543d111d15fbc4f8423c171b9f55c4ec9438f587b3f8c5b8dc44ffd1853fcae1169a7f4f84cd687192a99ed83705c15e3efac95b9a9a23e85dff848f3285d0effcb1e9961fcf0ea957d276b77da7c027978f7f515cea6997dc61baddf69f166d03b88b259a33bf48f86db3083b64b6fcbed3ecec2f3d5b7b07dff4716ffe4688a8eda9f2ccd2876d8292d0fbd1eca97c06671ea75e6578a8239aadb3bffc0356f4656c17223f06e964a62be4a1cd616cf21a8e7b4f)
(br 178
(br 117
(pk 5 22 0x2de92436d4fe4b3370c4f6ab26bff6db2cb7b7cc5f63d019ecaeea272e6ef)
(pk 9 30 0x1a8a8924406cb7dbbc1f8b7959aef4dc574f7925a66371e892f677993062bffd943e24a59e36a34cc2c79d957346b259e5d202d133b24abecf6f2dfee3295ffd1b78a6c8f68b6de4963b4e38c899d36fddf9ff5f137e7346e11cb2def627f789c7a09e3de32b88b4dfa6b7906ed10b4cc97f76e0dc4b15c97f61f71deecbbfe271e9733ef6cd1efcd4c1859ee5f0f424344f05d6e6db351e078e5953a1f212d12eb8e99a6de6577b8c9ed89e4b7ab9250c5922162d5bc06d3fc965ed017066a671ed6c69291a4304d96a32c85ce3f710d65a23f676afa676f3125bbdf79e13f8032fb0c4fadbd17bb7e27abc57ff328182b6ece05d0c05cc7d1f29d110fbc519953a208eadbca750146cadefc3b23d3a25d7b80dfecaefcd3c899db95e4ec4a744877a0049e2a1a3706e2c7ad1b3c57678c99c45a305c0393b9e7e99e3e5b8dc8da790ff82be5211f8f07dffe267f90b3c95eb60dd0ede30ffc2c063d152b98a6d1b03d1e6778bcbdf52c8a9099c288dc1bd956ede61e5bc2ead944c1aa9c67e67a48cfea49160df2de2ef1faadf92def65997c2a963d25f273598ed))
(br 190
(br 164
(pk 7 24 0x32cf0b6681e8f25305ff168f4774d93d1e99b4c199fc063ef3338c73c6791e381bcd062b7ea6da63529950a87a5a39590dd9a8f57ab6c93a88f58d2fda600bcc1d9a30ea3c5181e62b7405fa3743994c929b34cb5b64b3c2d87ab9d7bc5eedbd89347)
(pk 9 35 0x2dcb7eacd19799896e141b38efa22599fa38f693d5e809b59cdacb0e84d94b60aace575306e321837fecd2a9f59267b79b524c5b64eda6cb56cff2756f943a49314d88b24fa14979e2672f83c65cf27b6cb7f525989fe155b2186e8f390fa0faa92f6fb96f27097c6e4b4382ed64ab69d2189da6cb033aac8324b15b798ab60bb40606a7966f6278afdac21967f2a7d253b789cca4592ad90defe2679c7b41d9e80dfa81b97edf8eb683b7181a55af0b2ccad91133eb96272a83e649da1c556d0a1165b1ca28c2a8f9b7dc9d82e783636c7c1d828ab0f6583cdaced3571c70b38e155b24bfd3fed78ac89c5bde024a324903ff8a3b0bc364b1fd947cff05d6ef3076cb08f9e2bd3c0f3ffdc03f196f2dcc31fffcd30ae8acb6b2f4ccbb6f10183e5bda61f58dff27a2f4be544dd87c6376bc7b8643ffec216cd36eb7941f979c767404519ff96c96d3dc1ecf61eae1243b3d33cf12b637cd36b3b8e18d2bf7b512c5bc171e8a85b56da489fb5af779ac4e0a62ea5ccefc92c969f59747))
(pk 8 31 0x1f0d3580f841bed3545e078a361e64f9324c5d60d43a4a744b38daf2262310d35b34a985fe2cd78ab0bda8e3a88b2a741b85b611437195cc73c7b002af67a6622a3f5344eb0ef36d93cd67bda11ad95be3306678b3ad0c8bc9cc56ed792df4613af2837d4fa4b07f2cf662d3fd470f9474f67bac2bf584cc19ac9d82e870b17ef73258a83fb30dcd5e271912f62f1e2cf1f7f96c5b9410f59abab3f86fe4b308babe8ae3c7fcf11f1f72abdbf112583547db6f07955317520bcca772bff9af7543aa3a481e7dc22d13ab67a3e89de42dfe3d1dc5a032b806fa8dd0e6b56d4713bfc5a9fde1a23cffb345e91c3abd24a8eef32abc57f544ec4f57a6663e4ca7acffb)))))
(br 105
(br 143
(pk 9 31 0x24e1892ad74e9085848ee75bb14e9be57ff8aa647e2a57ca04e524f7ccbee7557a42551d139a3123bdf6bfc6f3071780222dfb6662bfd0e484c5e62ad49d9a6378aad745c92b53af54abfe71f830ef238bf77ccb974cdad99b36056260f8e536ffaaf18b6a908de39a9a7d5139555b2bf2ccecb1b6e434ede6751d12293e888de11bd4493b16351f40fb5c306bbe242ad52a824746a4e42625b16e345f68693b3fa82271213e760db25df35369c955012f56e7e83613f763f9aa42a27fd7f086a244e19caed690adcfe1d2193b112be6fcad379bbe49313541b669f4a4d451d9137706b1a6e60d93b2346f68dbf098b6afcc57a7dc22be53e7505b0aa84cb31c76e640a9d8267c161a07f3f1a950cf9827655fe91b4020d306128c7a4af0c3ea0b323ec95365784f6e29da3979e684cda860bbbe4927ce761e0bba48642491bc5bccea1bfe0baf9fe2213f3bcba72c6fe7d3b101ea54eadaf75e93b23455e4282a15a46b84afbfc548465b71591dce391464ecf39a0d81a3a6d5509d666b67ac32daf20904923e543c43c2382745cb7d710fda0eb482fa494d9a9d4d95c2887e657857e5253669f4afee75a91249c1733db)
(br 97
(pk 7 26 0x37cda4425b50179e39b5f4ea72677b1fa13d18121a633df6ab8f66de398da31143c6ff8fae61ce90c3512ca9d5bacb1059efec57e9137b734a5df1c7df858444da374b6632431fadddefb0afb42eb6770ee09620d68c6fdec58fc87fe3376a0297b243afb3ea6dde5713ab667f3c24f)
(br 107
(pk 3 3 0x15fcab71495)
(br 141
(pk 3 3 0x2cf93161)
(br 169
(pk 5 20 0x7f9551116fc1a63859d8679cc35f0aa930a598cd2eb7da7c3ae93bc59664f)
(pk 9 37 0x337c808e6ba5d70c65543aeb4fff824f669dce6357c4bdb64bec06f4419ff6719fbed703588e47d30897971b9cd20d19414facb343ae90f3d7698c1595444ebfe11753db7f046ac412af9a449bd22f7fb1853fd7a12e7624f382dfff480bd23a9fc30bd0db2e77198a7fac390474d8cfd9df79db01951c711718c80dd6db7a2e74f95420c3f387a90dc613649f430ded0109d76db8c267d2a0a823d7e42a7d5f09a48e3edf7c43c24e4c2647b8102bca7c92ce031608bc6647258aff9b58aff56342b5d370ebed7a26e92168bda2e02899b52cf708ee57b1740b83ff3eb6c1d4373bfeb8c2ab74092cc83ba61908e2410fc233fe3d69b1827653603048c3c43f8e5798dc1ff9c73d73857fd1940a6c062bf6c03d3ea9fca0c7fc8adddf12cf4773eb35364203f3077329eb3b7498ffd5f77de42c067d524f0c43be2373b0ad711e3b2477c277ec80d367fa494abee7ca9f3e8a33da02f33a5987955c2794918ed85bcd3a52ca4e3be037970955860b1d2cc9ffe61511555fe7248254bacc3d2694f89fdcff24b5d843a02fff569a7de4afcdac94bcc4e9def))))))
(br 85
(pk 6 23 0x306a0a7dce3f6bc0d641bed9102db8c2070e0ec23e7dd7e4fa8212e96d3531a789ea41ba17b8fb8fef3385b473cdbc59f6f63d)
(br 109
(pk 6 28 0xbe36fd8caf64a7f36b505894d2ff1b9e24b0bda59a7c26271b8753fb24ae6565a3108690cd64396ba4726aa8e3f7bbadaf09)
(br 113
(pk 0 0 0x0)
(br 119
(pk 5 16 0x3ec5aeaff163aebfad474e81ee713e5aada1410933b2de263)
(pk 9 38 0xf31e4b7395cf137e0b8e31ba5f91112eaa64781b2b0f07f9cf19d339aa79ffea0fe8c2bd6120d7b9acc47e431f7b697c85b5cec33e9517e3f4fa09058d40bd02e2bea8718d49f61d90c64eab70e90c66deef86d955bd0e3717eaf83b77c678c263b8b4fb4b78ab63103779c94cff60929992a103b3f4fb24c3e1c5f8aea4639d18f49463670937ff7d44b326bc2a965a3251321d903aead9ad86212ac8dc24facb020f86ead92d0425ce9d65591699ede38ceb92b192990cae4267068fd5b40ed18897d5b4cfee9e36c58ae055c96421471c2b684909483465ae024742bbe9f146aa40fd99c0b6e2a61f7a2d044b52cd2b21563329f84dd25bfcff81b397e0a1cc64ffb5d6d75b8c6afadc1db5ffeab99d5b61ebd78f5c278a3c6f71d02fb6d81bed9931ed71c81e3e57ec9e33a9f27845cfb35f08f91fd5f05253bd09f1e7e27fdc3b0ab0e6807e11fa977c27f0a3f076390cdeb8da66bfdb8e62fff5b6b261cd35d5dd625b9d8c11ca53f94cd191f7b929ff9959c41ebe41f432cd6c0c583708f2b8df8de3d53a6ac3de8bcca433ce0df46110333bfcd64375e58ea2df67fdbd0e9d2b89d96125347)))))))))))
(br 117
(br 143
(br 100
(br 154
(pk 7 27 0x1bc285fa5b8345e1d2777c2c621b6e7e8d44c56a180e5d976c5c4056aa8c6101ddb7e7101c837891bd395f38b48d52e16b3144481ad635dc5d49d95e2d9acd48637bfc834cc960377dc6121726018582dc4d764973dd3cae9b2ddc1853f48647818264efe069505807847cea0d6da4cc586af9be274d8b6030989bbfa1dc851cb9f)
(br 178
(pk 8 25 0xb94ed362d1be705f72ad278b29980f73ce671aca8e0c9ddca5fd8a326123a78f2128aa65787c86e749ac85637d1eb2432792c3f8a8d662db0c8771bbf4b8af5c8a2b200a5dc717ee3455c53773869f68725897c6afe59b9fa9d4b25bb43a7e71671096fd2e4b06b524c9c27259fa7196afeda2d966432dfa98b97e0b576fc33db83486e206b8da8ce35df8b6270fb46692197f9fca8c8b96f640d2ca19444c5)
(pk 9 30 0x6130d3e9667b2762d9acb9b689f7f4b887a589cad04b27e70a73b39e3d4715fca81b14317b725d909a2a7486ea2737c0d712b6e586c70f8484b346cb46137ba665a6b005376e0b6fb68b7093ed952b6c502cf17b74edcf4e5925a187dd91546d36e34df438deda4b4dc8772c4ae10c5a2b89673421f159a3e4525939656e2afb658de4b2b7a8b7b25b0d9db80caecd6d4df39bebf857a721852c9ce972f1e74ebf91f2eaf969c068e886970e83af6d1a284dd536622d9c72a0d10e671e3bf1ed523c3b92572fe33b23efa757f01116ca8855a8962aad2c80c7c04474cc93657a1f311bd14fd74e5ccad33b7e127dbbc212f9b990f0baafe06fda29150667739f7376387d4b2647bc47e9aa59ad6e62d98fb438de27139324c58d517802c47027e30e510d3082787f512cfafb7543abac946d9a0600e0d4098f1cd6b743b8c9eea277897e36d91f10e28cd17f15060a6d138580f9cb90bf1c435148bf6199ac2c14979ec85fa796fd38e7139b843b25b052d3349ba5daefb754de10b1b38b64dac425a1f7266b5c9c9f7f1b4289ca2c3c1764cd8a7101dd48a3e45419beb317f2a3113a29072659aba1)))
(br 125
(pk 8 24 0x17ec5e2bac7c8782ef11561cfac9869e4ffbb9cc5fa93a0725f8ad04c3e922dd9e6b35f81b21bc6fe47fd9bf43c34a1a2858b66fa4cd5ce47cfaf5b52f4a21e5789630687e616840bb9d14c1e6ff81a2a7ffdbbe6f80e169b78a6619e1e7982d084d010f849f5c66b1382e99b0de2c5c43eb0cd9af7493ecffd9bcd8bb0f090b6da046bee1f4d9be2735a027d61866f162fb2133b43c1da1c7757ffc4945f87db5866fbc5ee296ddef147baaa1c495013ebec256982e2dafedb9a66f5a6d33358665a71)
(br 120
(pk 8 32 0x35ce15fc29d0b169ce9e716754d3fb5d937657fc413f9cf812cf2ee94159007eb45614330c9a7c2c8d288862abe6157e1ce2bea47c13af19d79fc4425a61a3b30d7e34e27abf6d73dd9e6e77561f702ecf488b5f0a2dd87668a9f37cbb5793c5a91d0f087f393d2627cf92784df16b3828dd3a7a044b61738588ec6f2edfa0395e3ce3e7d23a13cc0c97d7cabf7fe00f082a0a029f16a8ed5f90f1a7755d89df6492ed3ce28174b272c3ed077e63abf7b954f3120d9bf9f2ef9dd257c2ffb241e3391506ad087cd96ae04a72ff12beb9a081bd25706d1ffe4ffb9c4155fb6c8789d367d1d24c9e33)
(pk 9 41 0x3fdd56e0766cd0677cbf063ff89f1e0da48eeaf92d0d1b3fef40f27ddfa5f3108e95a259249ba1f76038925a4bc938b87799db8854b64da1267f10274b74e2db7f713a2878bf4bc6607629ffbabac4e863e297fd26568744263fb3a530ce74b989d0142e0ed7ac317e4b0ff4c313e7fe23fe2e80cfe3fc741f43596f89336a1b3be8f34a62d0f86616bef18f3430300f24f723dfe3aaf14e762e91241b6c52996a7866032bc2ed672518acb1592caf4bc78cbe4dd633cfa7b5d3a7b2ca3c0c33c5d044e479153d5c5fd765f92d3a03e93dd3a033ea0b9cc51ec3211399c7c6f851624887fcad0ea7f619ff7af10cc671f2bfeec90195f08069febb4a64ff8619c5b77398a5cb9a5f6bba553412a2ec265a9374b0dd6570186b86f1706afa6c9e08e80aeda303db61f086dd86e9d3e80823cfe7fce95c2afa03106333ffde289db4eba9a5cb9b5d073493cb1e61d596994be883b2bc1d8bc5781dff5b69f5e83a4f2a33dde59e7e20aaed9de6a578a0b0cf6cd74aca489ebb59612d6b9c731278e30575beca96a14091fee71e742c3371))))
(br 155
(br 118
(br 172
(pk 8 31 0xb4ec953ca5b66b61169346f5126d08865eacf76910c9a6e7b8910d92223de87448242bd17ed71dc2503c72cd7e7b9645fd4c772bf426bd519664cb32e40f1c433763a3c278b49b4a211d2cb1d02d710fb9d35f0b4fef525ef27f2ce8bcbc09da2e8463af457b9ad23a69259aafa7f649a5d2bd094786c11d82998e9a0d8a33110a7abe12c947af59a9df314aa297ba4f4b2e910b1d7a91d5f0571836db1e925e623b092a21eb18e97a3d5f67)
(pk 9 29 0x12601c2d26f74f23e2ba40deb8cf7a3496aadb3208575855855087780a5e4d3f6b9b4024f825583a84a23a5e494093db66cdf64cb767184844fcdc66d339b7cdc64e3a4fea619e4c84361855a1d0fc1e4f43c1146aa319d24326d61fbaa5a1fb69a2e35b98b96af50e416b34836670a02def3f056cd2f57e080e6906de6bd35c79ae27eb9725d264ecbd17b4c8f8a242d0847460fd8e94bd285909ab66fb25ca8f557643f0f482dbab1527a5ed4d27d2950947628c5412a1930b10a94368a528ffec42975525e240daa6e9415585b6612eafbb21e6df351ea96092fe9cc70b3493d5faa6f74509da368fe0abeb31e10a964df6ce26f5b14bb66931fd5baaa534b24d502637789d83e6b235eadde556cfa4ab7d3cc3655d7e35b6a1c7e7df71b70937f6ea8a3f75abf036afe4d08c6137bcfdb3093b9d2b22c49a17db698d64fb2f14b5d841b01dd27a146f74f0a64cb324e75536d097bb380b3f62e0ecaf7994c16988bac84af5d6631e1a305c2f3f5ee8f71a22e57ec85a2951bdcd56676cc1b2d43))
(br 121
(pk 9 31 0xe84f1d1263a56a69249f7fd46d3657ef2bfafb0f27ea649f1c9796d28eea557344a71bc92db4eb8e52c3c5aaf8ef1e4e9a70ef9a1742dcd3c7924a93a9fd8e52e49de279498b0d9a68936bf3bea6e398faf1af4fababe6bdf52f4db0f248eedb1a715d5a1745acd1531c36619342a9eef218360f06ba54d71dbf71adcc42eb3b1dc5254e395e3c4d0ba2a0f77f983e950baa993e75dfe2153ea95e8b6ca5e21755e07695af8124ef427f5495a2e9e5bd7d64dfbea6fbd23a04d55eb25af3ce3c2e95edb4beba2b5b63eab89f1c1c4472a75f9f53ca9deae8db89740d08e1747493468d44fa9e6bc46895f8ba4f4d24cd49f3a2788326e9e7dbf4bac9153415e2011ac68cf968c49b2494d7ee94b8d77e0089741a4f09e627e203078c9b0ab26d7da995f98e97cb71d1c31367eaf2a1fa4d05e891a5389c1705219ac9bc73a8fcfb3aa0093435c70fd5b04b2c70515daebeacd78a72944ec32ed17930363c97fd87ed4936991afb3557cfd2cdd5b44ec615a98a5868116a3c0f1395e15db4e926ae37d54d41524a5347a78fb5257a59f67)
(br 115
(br 98
(pk 9 33 0x82218aac2d174dc5f82e4f82d1a971c0705d2384a8717e17f646f2709c2966acd76237c9bd9b92ced0d2cc2679ab5a61566daf3f1ee29caa1fd5d5586ada70511d81b72809f5a6132ccad6b053f9c120bc5ee5cf0bc1755869727e79ab46bc12bcf74f1dd8fed32cf5e131fa15a81293acba73aa7edac2649abf4476599f426d3df80a13c2e31f93cd6d36fd5f9501aa70d8afd64fb05d3b4c9ee36d26fbf21966b69d844761305165c988fc4e1648e8641555b4e23b0983680fd8da0d3135975cb5fd671886707c629d5443d36f83586dc966d37594fc687e2cd5bf0fcab2e06d910f3ce5db4263f7593b0fd5af733593cf845c2db9153ec50d779bd19b1393c7753a7d4a79ed3c4bf38e28a73641afc7724807d70766e55e199d91d92fb541d97bc5e64bb6d290c34ab6d21898af2b5aedaeab0efc63f8686c7573beb04761aabfb0af431a33f21cbec2c3daf01b57a47979e8c115f314c4de77561f90f4bb3bba2813ed9d8efe69d3ed5b5d1014f6fd649b06e5df40d21a02dfc593)
(br 100
(pk 8 26 0x10708fe08ab8c7ead138591a599a42483b57a7dcf9b6c926d46a1514afc343464cd41a515aba2b6fa40d49a5dbf008569ac55164c2caefb05e380de957e9ff76484f3f3eb09272e164327d5c0ddb3b981b64932367e16c903d87acb6fa55e0509b2e9adc606a1b7e7be8c439320f4eda80871b3ec3dbf568b42c1bf63574ed843fb7d086153f2e023cf95ed9ba7749f4ad638436fb11cfa973df0cfce93a76fd26d5f6976d6df544331ec93e438b7204f0d0ed7e3f4bb8cfa56a4df70493639efb7af)
(br 111
(pk 2 1 0x1d3065f)
(br 120
(pk 5 10 0x6cfa5cf7e579732b416026127e4d3a63ba7dc7bc9a6e5e49edb5e57)
(br 153
(pk 6 22 0x4f1c786b9ced844e358527cbc4f971a9f9047759358fe4cad4046ab9ab901c7f2cd7a7d29629bf68c7e0d944d29727a2af5641ef17598efb)
(pk 9 28 0x1724dde306e65e6315ec8c5606cf973d206d6606d3c0d596fc740f0248acfa6318acb99fc327c1ae9ef0771fc579fce327f7a27d5935c83ee3a6335e7cf7078ee4f2e602af5f8124fd7eae496d8de80b1fc937d167869fc0f78b544df0d3b29480fbb693dde6a7481a5f94e1377b7eda439315e7ca507861cec9acf8aa80ffd28d81eef5158027d5934e0ffa58fe7d61457dbc52f31ac93dde0dc925eb243c4e6a931f98c9ec2289f835650ee331098290ee5e20365eaf8eaa627aa9e8f79ab25d34a9f03c69e5d7a1730168ae8b8c7d1d6dba492c3d7a499c72babf0568af70c930d9b364a97055ed4d366cfbc933ebbca59f5507724b92ab8ad014db6d53f11541ead13fb1fcfa63590dcf0e4d539d639841d15708fd5f2bfb4e3a55efb93b3dc24b3c930cb9bec3ca58d9246fe4df46ffbc1e0bb90347fe2db5789ff715fb92946d0f372b4a55538f92c3c6a9fc333b9b3e986c612ff4451d2cb91415f69b1383c57e1bde2bff7618294eb97da5e044bd5ec9ee5554caf52893f7d761eef1dca5974febde97898e4ff3))))))
(br 109
(br 202
(pk 8 25 0x555d55ba505022b5a9fb66121c1a1b6dba5f40b6613530578c86d1836936b19295d930d84b69aaac9c5389f8e64a811326caeaeaa6126ace09e08c73fd7887ac1693cfc550e125984da667359033e6aeb550d1dafa3e8a4ce7dae966c9479a81ec6219f6b9fab1ae29abe430d7b994e10142210b8699cad8bc2ff5ee9099ab24b30903da67df310f564fa1479565417155ab5e2d6bbadb379849ac6602fcfb265713f1eac038fb1f4af33cd9c57424981393426a0d2a0e968fa41427f841d55bac5a0d0af495d02d7bccc73385)
(br 172
(pk 8 28 0xc9602f76482ffdd4a74bdc879f55592dc634e3abf76d095294b5f9aa4fd580e638fcdf7fd24a05664c18d598f0495254faa9be813596a78aa51d789ec914aa28db6b8e0afc5eea4522d62ee91dc05e49ce9ae149330a4db37548d35590b64d5954498e957dc3fd7ab862b24aba57fc47764f996d3a7c5f8599292e9506355f15499dcdb3356bdd5673c41d6bd0e5790f1554a9c53ff55f84f53b466f82e1d3f55936ae1fdb8af14fe880bcf151da4ca8a4b4c7f6d23b0fcdaa29b82efd24fac4f359fa0b90f49bafcc0fee8a1cc76760d9511d9e3266746ca5e69b887ab0b89e5a55927b5249d14dbaca9c0d9a313cfeaa3c555a89eab29c3b2dd0e2d2e6eb49a09ab6e6cfa1)
(pk 9 27 0x1f80ec3c5f8b37dbac7403f5090bf8a2cfdccfb676cc1d56b8e45f3318afc20a0e8593d0f3a2abcd0ed64f849b3e9cf182ea9e8d28755619956ad31cf77d59036864c43d0e2fd85b5e674f6e79b182c2eb83a4ff596887a55b8d3b68ae85ee7b9ae2817f32958c2d0a09d3c27cf9e3d23a932b4c67e27d3c158bbfebc5b5b3ab27d9c163f25f46c56d5925aee367c4f559f46641931c6cfb3b664789e3312f31f58caf1b5e0b1fa6e4c2d84fd756cde649f5407b52cc148d8279b1b68e17a2db8ee79b19acf8d724f318e02ce0ecdc6a8eb5f95b3ec7f754a2129a5d2aa55bab687f3e638f0ad610923c2b8f56417d2a944c63bae8a6ee92979951f704ea8b3eeaae8b66eb15ad49f49aa9443f6315be6c91983f56a3d3724e020784bc4a2ae99dd669d791ed78fa54ab640dbc49bba859a255b5599f0ffec6aa24f8fde251eb63f817f6fa7bbc5d5933cd1e2bc1e7dda3ee480f6743bf)))
(br 113
(pk 0 0 0x0)
(br 188
(pk 0 0 0x0)
(br 83
(pk 0 0 0x0)
(br 100
(br 125
(pk 8 27 0x1a0dea435ee12428fd7439ed744476598922635162bf02096b0adac41361e05e3b83e938e57dc70d47f89af1c730f62870521b830d165f82a2086a4c852588c42ee90ba434e95de2071ff58f5043e9537a38c34fb821305d8b8bf28a6e179be6adfbacf9d32e7b8d7cd90c170b49987f88978392a531c3a2079f548ea07866d7d13ace87d5302297069d18acfa2181492093b378bb253f37e0382ee34c452b21aa5d0344a08a7aa06ecce341a14b40ba2d260b90f62e9b0029f34ac8d7e39ec5adcc4b245fd51d57be94fb8da982da9a33d9be175c69f46d6e9da2b2a70e213574a3c0762e9ff71f868667d53987c5)
(br 153
(pk 7 26 0x56909edae815d1150358a1344fbc700443ee623c399c63ff4d2318f1c78f1214e87c471c351ee9e0213d84fb658e3dc5f54504f10a96aea7d405c60d828f09415aa6599a4df31cfc06c10a1f87ec5e12d44e80905ad7440131d6d38c64c4364477f66d85a293cad57e3f35bd)
(pk 9 30 0x3a47ec57a6b2cc8adf987f190c2d492bc510ba5d0e2fc0719db7cfc6f93cf95f2ccfb8dbf051bcd7d45206cfa9c317db09fadb0d28ba4263ea9c9d9a206f53ec6612966310a0ce5e08822604f8e428d95db68ac33668bf3e874251b38eda8dc075cdffbe113b8c7bb10d10cd39061ce9d3c0d7d8b18d91f4a2b56de9c6a361757a5727b8d5e2b505646f17e9d2bfa8013a90c84256e13669ad3a16b2875d1715a3787c428fd94eb2674bb7eda0b8bf759f13e281755c6aa52eb7125eeffa7531c8548a71733a7936ad05de3936d103694fc2e6332157e6895d3a09fb755648d3501ca2b27129f521c267e4fc518ece21ac8fc349721ba8fc4e8a5f91419a1c4c7ecd6dc6fd1931056f36afb255e9a893826a872346f17ed7df907ec9f63936c1a3c9b4934b666b0989ed9f18263f2a61a4fc9b11f62c4816e30d3ea4ec8a48f575964a6b24f489f3f61e37c66e383b71ad99c76a468d4de1261e26c9564d72e78a6c28338a1f93661fd4e389c13a6c8855f9305d4c93fb10a4d65d43708268a310a2fd7a9764a6fba82eba9fb44f4467fb54caf410946f01c2c1a52c245e3887baa7e45d99695)))
(pk 1 0 0x33)))))))))
(br 151
(br 202
(pk 6 20 0x2dee4c4d66892d857a125dbbd777f16d1b20c1a8584252f3147cd86b4d3453a4b21b6d289a7e71c2585be4eae6be5d9e86667)
(br 164
(br 125
(pk 8 30 0x2eca49b4a01b649eff73b664b479b36768799dc066e33b4d5d87f016273748ed7a669b0f9f47e0b4d528442bb0f8dea9a66afa6dce8f622676e12d2fdbd913f5e73917349ce177f2fe14b721ed66be6c010a4580ff65894507a71f9667c82534ba1aecba70053ee3e3416202a52c1a098571cdc16b29f058695f0ad78fd348093f6f16ac2ac3a3ba795ed73ec794a47076db3660d9789e54ab595cc55ba77fd9e34418fc911f5736479f47c55c7cdcbb4d3a7808078778d28b3b26accfb34491f1e9f43828c560ec2682c94969b35949b35cc7eceeac5195a4da8ad8b8021a0d89e0d8f8ee9793eab290787f9a7dae88f211f86b8f73db89e25f3cf9ceadab4bd9a3304b11c0a4b4cd5f1f93d5d4568bc79bf4d1ac665bcbc97dd9fe3ecdea87dbb3d)
(pk 8 24 0x276c9be2d14424f867ff34b7e873e8547f7f5df1b9c5b5e4b0677793e1b6ea56bd767de38a9e43c1208502a2b9cc70ccce8f68cc4969f43c9f0d82a0b9c437663ac9a297a75534cedca51e812cd2866679b1543f5bc171ad99a4abb2af83e9627be83e3313c3b20cd81f86d3efe5697fd78ffb316ba188fdb738d2d5305efcb3b34bca53a4fa6b5e590d414f61358281a8789f8a6b9b13d0fce248aff616fca4552f95e25988e3ab16528769953590d1a3bf05614cedc4bd78ff1655c50396f7f15714abff2bd330522a5b25d50375e74fbf12258abff05cef65752f3d))
(pk 9 30 0xe703406a68bf095bfb75eb8f66a5d344d9893fd88870884b626b58b343258563c835f0b16fb30958badcf68782ec5db62fc35c65cd7d0e7faccb7cd4e9a23d8b11e2e9749b120b6b10459a2a5d094b10f2d89686c3562e43482b99b344b32590c2dd3d747e2ffb3359442c96af8b7145b989445b2a84cd9371ec27b25ed16635dc9a2c2124b7882ee316c8616e2b5fb17669fb0486bb6da05e219a7473adc2571dc1a6b4668a6e6b39f68b66d4dc3437e128a19b338e39b738363c2ad359a5562e68924d3369d77866d7ae45fb09edfe122d92d1e67ae9ce2cda74e87142fe6b6ba19b4bd14494a2693445fb0849ec97c6f54df89ab91ddfef14045bffa177c1fc83b442a241696d98e296090bc536db9799c82551434d6036bf163f6f8d1248b95286afedb21a053a417bd197b0cfa2a6716c9d41b9cc7453d)))
(br 163
(br 113
(pk 5 14 0x670d3ff8365e25b402fff6699c4e14a2c30cc54ae7d)
(br 161
(pk 9 35 0x5dc1154bb62afbdccc718f4866032dd092ff135fc1af4827f5d2dd44e971e5c27bf93a4bed9b18bc556bb5ebe9d274dfd1e4bef86be94105c25a8428beadaf5d924596ef3122782513dda93b358b674a1a5d8fe52cfe9b3e925e2bd2dc3a9bbf93756abaab0d66aafaf3cc870d4bf797f9d1e686d7c047e12e07d584a1d2f06e6c1af352827feec0d74b0de6c71be271bfaeeb35a12748483c1bdc1adf8c41aa9c398e4bb5b0c875710d54bfffed35e0e9af0d575d8b4d04ee3a5c2687ab2492cc4a22d84b6bd27dbe917ba728a5eb731121530d351bd3aff62e495b9ac2756dfb8a663b37512cd7b51631da5579bd94a5d92e74af68c2cf6032b8af2ec30ccce8f63026d4d2ef3dabb3592dd2d9bec7eeadf81a2e089b7f156db5f925a89741b1d29b8618a5ead860d2bf8f06c499c333195)
(br 173
(pk 8 25 0x2ffbf6bbec2625d97fb35ae9b8fb460186286de4cdf8840da33f6fe2d807ebae89357433183eab3e80e29ae2bd743b151baa511231a4c8577b4034dca8dee22eafa09566778bdeba4cdeeaa0ec257a1a2ba2951ec0dae9f58e153da624593ab2aeecab3606887fc068188ec5f95a7d57eaf84aff560ed7a6895cc62cb2421f5dcbc012283f5d668a85955a31158afe03b34d5d62fdee0365bbcaf146d3076165557e9)
(pk 9 28 0x57155befc3be624e63d58ab4caa1f7b12f8d005a312dbe5bcd8274bf374e5b95caa863f0aeab6bd7faea5eafa6cab2babecd43bbe497985aed2f2752baa0082b33869565744b0b5fc269bdf98ef6155723d55a637f46a59b96487aea5ef333a6d4a575f64ca23be1086899384e7e5134526430b4d19c55339380c7b5974e4d7f946ada31366d0e24551c7ff1a26229e662a4b7b79a7536676fd08cf2f2b4ae41438b6c955b5e9a438f6a7bf89a24032b8495442a731c584d9795e3f92165546dbf82d31fb3536bb7b90c82976d4d2bbacc5084938138909ead5cf6434fe5903e925e568ab11cdf7b85a1ef44be018b26ebc45cc4172735f9a8da5e52bdd54553f5749aec965382757436d338a726ff80654d792cc5a6f377c55ed7b5f956339ec9d24326ac9cce8da75df2ab3492558f9045848aa4dde97bcc66d410fc5275d6cda352b0c5baba4dd263a743eaebc535fe7f83b2bbd8a95d2b8181f538ccef33805ed1b0dae4d157fa485b180fbdaecc99d15633a40cff9fc0108ba15fcaa123dcdc27a52fe1a24a4cc67b4782b2b4332a9a27de345947dbc398c5))))
(br 175
(br 177
(pk 5 23 0x836ddd886e55f2356d3a6972af11d9ffd6b72e63c4d6325850993d653e03291f94efb)
(br 145
(pk 5 14 0x6b963ff649f5af33aac84eb0d6fd15c6cd31)
(br 178
(pk 2 1 0x295bf)
(br 158
(pk 2 1 0xe345)
(br 194
(pk 5 18 0xebbf77d4a7563af37d5f6d4985f9d5ab5dce8737c34aa131380d04d17db8d53)
(br 164
(pk 4 9 0xa9be6abfa5e149e131be0693)
(br 115
(pk 8 24 0x559d66ada0d78aa66e7d22d8eee9db41b04c725e0f24afe15d7bd2814bcdfce927dc97d2a027db93a5567bcbeec825fc9caa41bb4221e310446addadc8a81e12ea4bfd9aef854ee12218087777f6dde5762e5557f9cbf8c608e85109d32fa174a10bd32fa6600973d381a8d36cd3dfc6fdae19d25b1dfd27d00554d168c1a8559f38df8554fac77a5e16be37fd206f598bd5b4c3eef4cda373b7cc35fcbf9b362b31664e2d84e45ed79ce95568cc30d17f05265ca4e280b577a5c9febcd797f522fc26eb0fa089cd14f)
(pk 9 34 0x3f10a0abedb6195e12469060d5733b51dcaa018036bf2182e0db75657c563c9d95f895fd5cc70ea5e62ec95b7d247bdd1ae38d7d5a05b487bc965578aec28d4e9afc508356d349955b6468355d48afc96d5b50143a3d26bf99d2f212aabaea52c3dec5bbda4839cc55cc74bc57fdf73c17480dc7d7af5e21496bb0f9247eea4e577ac5d9ee14d2d5eef10a3bb6dae154961e521ff534a664b09a5eeaf4b4c820a5b1aed2a87b62f173bdc4b8c57157b8695715262ad8b7ee7438fdeee352a2dfc559f82a2a95ee0d68b80dc613e2b0d79ad2fb254098e4b37c2b6d26132175ab2493bac3f722344e6b0698e6957c064de297f7b75a08427e2a6bd45e3f5df5b4d7f2bd6e5452f668b8bf09802252f34c54f707ab8d3c418a3b7b1f8350eeab6b9c2a7b8f49aff564f9d03a7ba3d9d9ed7f62e63b9d1790af47ef1b93172a5752c74d7e74212b9a2e5ed2403bb0a4fff))))))))
(br 173
(pk 5 16 0xfb935ffbd162eb27d2789db5a69f01d3361e1f)
(br 183
(pk 9 38 0x62268357b1ae77b35d9be12b1b90eaba1aa682f7f65ecd3a2129830eb8dbf574832709b0426ecdbf65907ce1d576027544805d975fe00a6b8d6e637f6599c835765e55134b6095744ff65fc8628d746141a1f009d8f2ed44b97e85a2e034384dfc18dc866514fed0e2fe097201136ba5982982e009a26fabe60d9da68496635625517f4d2cc279d8bb2c922dabafb485ed18526f175e18dfe3c31bfa2aed5d4ebfcb3091382e2d9552f640530eada8482b2cc926f8b61d0187caab24f06a2bffa405ee4e7bfb17485ecb7db472f8f75309acb20cc42553450bb40a822fd5f2aac80ca4df069662dba4d5b52c275b9361385c26ec8d5c988b6b69c476098a32eb509599d51d04aa93df60d68da61f59434f8f367311c13a1f5ec471dc0f7b88b92dbf0a6ff35fc667528669f01dfcc53a97d0486e95389afb9339c0a167cefb6d2a938ee62437d25cde6f906e94fb46d34987ca49e8ad79f800baaafdd2ff0017d1f07f4d5e96661c56d14adb2787ca52f836df9f6fe9369a6737136c89b3e0578d751e054b02b380c67570cd8c0695cb301b0c7f720534be5fd2c4b59aa63f37c25d2149e631ee295)
(pk 6 33 0x126ac1b77d0207bc425b5865fc1adb4a20f4ed7fd01b90e97f7d3395fae8d157e28e0d2c9cab2aee7172290aa95d413d0a25950fa6cdf27bad653e9329))))))))
(br 107
(br 177
(br 115
(br 139
(pk 8 28 0x3fc49ee8a17437f0f97f272ffae5fe02214dc390eca27e72ffc19549b452d815a4e0f680a25330cd87bbc421757ef75ffac36e1dfeabbff93ff4628aeca7965e5ac8ae0da3fb0d6c82868437f16c1ada6927ac89c58b34b9ab9cfc71da87722e34dbcb7585f9384b5dc19ac6f43b9d2e1726369b3e9dc6848df6d5982f2e8b39b383272fe27656763798bfc1a173fcb33fd8b50ab24f68c5f9ae088bcc4d9b49fadfa95fe3ebdfa74040bd9c133b7542797937975c6a9448d2dfa95fee34df0685609311c2ed428255549acf481b3e7d85d1ddae3586b83278e3e8cbf1bc0a62cdbeb03477da1dc2964930d312c5616eb051bc770ba06ed87025873f71)
(br 155
(pk 8 34 0xed3e561f95c770619aacad4cd87b3c0f06c65c61a71d61ed8fddeb904736d85f64fd72044cee6be2c31fb688ee6af05b19a6db7d85966637595eb915f976481499f43355a28ba5cb2e8c98d142e95ee377f99b6654f7e908141772552349e63da4985a5db4de5932e19d5f732f94bc849e6a98cee32a794bbcd641781e1d029c53689d5449c0e182c579df8e1dfcc0adbae49b8d658c49835ac31eb94bbf46456bb8e6600ed7ff4f3579e6d3e0c526397c93813467b734a4c530dcc35c606cdebb2eb0f6d9ae14fb0555318c8fd147713868e96e7bc253a55929497d8eb8ee37c99ded64de59b4aa206964d9649c53d13f1bc655e36fcc7ae34be811570f196565a3459999544e631630e05ee2e8db52c0983659b736ef6d4f87)
(pk 8 28 0x2ff66cfd8b66308f58bf404c20d425bf4a7c61237f2fe468f9f6d714646fb442bc7ae29829945c476c3c3eb7c2611905d1a163effd05becb17e07195f603e12708859bcf361620599703abf0985556eef190bda619b12eb7235de9336c54dbccea8f9aec4a56b00f82d779ffe11d3843e612227317917e598fefe11876a8171ae5b6e70265c7f8ca07295a2d9942e69197fc30bd068a8120b494a87ccafa5faec3dde778b11be43a017ffb75cb194affe9209e685c611f73e81e417906814db0f77ba5e6ffd38b345356b14ad60bbacb3076f29b6db2b6897bf966eb7bbca6c5d04aab2e92fd274b7c6b378efb91636dfd8a1c2fcc6dc649c6df49156e71cbe518d3b3fee410bf5c8143826292fae3ba02419b76e44e3a132eb5e76529b7cd97085)))
(br 120
(br 139
(pk 9 34 0xc4367d0e74ed7b769b0ffb1960e145e9781a3a49912cc9bbf9076882843afa6516c91967d02930b2cdb5c69f9053e1fade2259a0a15211126913f143e27e936aff2e095fd3fd605fdf39d4c5c6038a67dd24f499aadb34b0f7135c21f05ce28ffd17b0f3e849a57f0a22dbce70abf91489153c2cffea3f3ff089d367d04b9f2c0d714bc71976700e52555bc5b5fc2445b5d259877eb3ac752e0fe14bd927da2e5b4c51b9ccb450b611bc0769b1fda23b0f146e3649b4571a5cc44415d50e34ef35bc11d878755fa5e6ab3d3ad764abe671980b8f73a4d368ab20727bad17b4c4fa059fec67712b5052ee90f87593de382f8ada41fb0934afe65e7328507fa5de0f1be9b4535a1d655b26d72e221ffeb782d90b17490fea97738e27ec3566d133831e62694d8369f450fa050e389f9b48b6cc24be27ea693aa52523d88ffec82e9cb32abedd614db9314a0477bf91e1de6dc76b85a5c4e4bdbce3ed90e7f45626c1b816d89c87b54873547ebfa296feb4f3aafe8aa2b10f0a5201e05b674f159534f16603dbc4131a9fdfff9)
(br 143
(pk 8 27 0x4f85bcf8c7a51517b9c1775e5ff2b4e775aad3671413e90c982c25d271527fcb8c7cc533356c74af01d9280bedd3a0866426aa5ec3cce8f3e81e71fcd6f849721d31467fb9dd27e11f9515d50287abf1f9f69e0ad9bcd54b20de3bfeead993cad23cfd3627291493b1e479847514cffe0769e9b3a4ff289f81616af93253a469c87a4e6d84eb97105e3fd36ddcdc63feedabc7e64a57ff99423995841ad300bda2e325262970e8fcb30913d6cff0301e7d6a95b750e954db9b61e43daeff1fb3f8e55a020367836c93e89f5792fc74d93c51c793ecec3ca40faf91e13d6cc7cf2cca71f0bacaa6ab0f3e8ebd601f0a040f755cf1e97b4cce3f32aadc4f37fa114656ed)
(pk 9 38 0x3fc29bf1537d9a219b3d1557645b43c03f15abe792c9650f33abfd517951bce4c7f90f74f5bf84eecaffd383795fffb3cfd1957fac12fe140cf533eccaa2447d9da01a99d9ca2bfb2526882b1d748b6bfa8ede61282170f3cbfe8a9d31749ee1049a2fb4105c9c1f5bba5ad7213c39c76b853eb6e99a5e9d29f22d9a41fdb596ef4db8cb3139e62b246bb2f516c7a0a0fe6aa2abe274ecf35b0cd02f36d81e6b5c99d0ec632bc81f85b62735cb97f05e7068866f33069756c6fd195b6b6489c0f62e0ed9e9d019499d5f05dae0fdff09972cbfd582a1db67f94bb960a62fd3a256f8300d8313aacd6810682986fe5299b6d0e0b91ab734a4fc98910c6074f03789d975b435f6eb5b852e7a4c5a6521f49996c966fe74c53fccec601cc6afadc4fce4f16615ba2ba4d2bfb6966e37385a1c9e7e5fdd67c0ef26b74be8c46ed438ab8ff33cc9fabaf9d5acc94f0c687b76a984de35abec44f3f11a2c20ed1f7adf69ff2871f8cb1e9ed98f5e6935524d57b61ad3a8a8757e270751e9f941dc9779902fc3d9e079955e522927d0f96acab314dbbfcc556731994ead727961fbbccbae55e2e7d03d02426ab4c77b971)))
(br 125
(pk 7 34 0x23c1bd2c14b9ac82ea147a9994b25a50ba41ab06d9275e77f9af8e4cdcff675933ec86ca1cb268bacf8b99c58c0b7564a93594ff1efeeb1c74cb29f7f93c1bc7aac061687058a699d5c417a435f51fef068a761cc94eee93185d408dee27e97b2b0d5b3111)
(br 121
(pk 9 29 0x1c774b4c8301cb37182ab600d87e137b8cd55fab294cb56c5c28176cdb1e6d07986b32ad9ce9f36f02c3a4c8f74a5e821aeda57943dfc4174d5bc82e97801e5977579adddf85a69338e9367dfcaa8756f5c1f3b817fc0ad655906f32a9af9cab56dfe328735912de9e9f33c3a93eb30b190e0d3d5e1fb1f827acb287d3ae368ade637498d15532d7d7f02f56276da94f2d422bf96612694f93c7ed61ddbf35acb1994c66aef0f80ffc05f088e7887fd8770a878a7fd71da5ec94e8ea3a12eb8e31c5197506c9be3bf252d7e25fa557abf959d88fb7e1e71c3be6078d61af5451f80f970caf9c726caff28af3ca6a9dcca8f67197aa90afb7a1c998070d4f9a2c25bccba9ff4d396f3f2bf939b12fa5ede57f1c9d2908e59f30fe2d58daf267f451eea3b94f79361d5298d2f4561b1769a74d1e1e539e4d9d6a664f7b85e1d75b4c79b79fa740f0feac93316984b399463ea64c943b8665cf145606e5f70bcbf75b4cd1b535c54f71)
(br 105
(pk 7 27 0xeeeb195b966e731bec37051f94a2ce28a75d94f8cc31cfb393a0b9d332cd6e0382a7c372947c771fbd11915f318fc668338b1701733a5dceb71168dd63271278cdae1b8907c5b3bca55a95aa3a8cc9e812933aca5e3f4520cc77f06fb6da42f7)
(br 103
(pk 5 15 0xebe62966e33aaac6e0dc29dfce4fff687313588814587d6f)
(br 116
(pk 8 31 0x79f3ba58bac80dc74f89b41a0bdc068106caa4ec5c2b4f29563e6a05bfa4c03328bc238f85afde20d66db3a7a93cfbad96f1dd5f3f02f598c1f224f93e620aeb1e93676054fd59acd48f6306eea4f1387c7e8731f491e441f091398afeea748df082d0687bcd5f6d98ba8d3b0c1757ec29374a1c87ab1fa44d39d319ab0f3557f4bec805174a870ea7caf7993fbce382f2b0f2a9f451a5f93143ae3df697a7d04abe9b796f973182f0babbdb6ad8fcc8377573888cadc834bdb68f7598c7eef2cd02a40dd57d455f5278ffa5d3bcd2e19fed7c2eada21288f82afcde13fa7db0ffaa3aa2ba78e874bb8d3e3f40e51f65e6371)
(pk 8 33 0x52b082e08ee3abebfbcc6401e378a7bc5eaa05ee34a406555ba0be837871c45887bdf0887f734e295c50e43c4e6af34f87c83688e2252965c459f06e43b8d9417995a970bda1c6a61a49b3b9cfb0b2792f26c60f5a2da6737cd663739a87cfc1bd6c829736e10a3780b93c2c1384c66b149dbcc7e97bf8aa7956dd4f23a9ee933bcc830505c6f5fd84c81a30f274abf8e24e45da49f500c7c6bad9065fc2b9c0adae93cc50b613880e47ba4e247e1d72b63e754f35efe371c5d41585b42e87ccd5f78e2c2c471cadb))))))))
(br 172
(br 120
(br 113
(pk 5 20 0xca8d324d75a295a22973894b6ba89b64719f1c7a5af5d15fc51a02ef)
(br 106
(pk 8 28 0x14b89d7bdb6cb2685bfc8fc26485452de715a7c7e16e2c22bfbead9d62bacb24474ad99144e2c5b441cb4ccea9fa2bfc71d1a5571ebfea8a2bf8ac550b8455ad81534553231eb0df551f93d366775a29491b6f2dcafe9202315a0ecc559f2c913aa11586d1ff63be1b773074b4e47f56ac41ea96f56ad186dd5b2aa2800d9711f82becee6eaa471a7404ad4dc673fd0635b5065f2816fe0cb8f6c71b299b083635ecd6c3ef0abf3d82ee33135d6ffc627e4db2c51c797babb497bfc98385fd45527b2931114bfd1eda7f509ff2e5fd5a157ac1c29b1f93d3ee91f09993b884e44145b753498859ad3a2358f6e2231b02f48c8fd27af)
(br 100
(pk 8 26 0x334b2175ff7c3f1ecec97618700edb75ea8978f6956c1b98dbc6cdc5d21f6bdbf4556904c9d27e125be4ceadfc7563c8428d780c2a0a5d64d52b79cc900ec912bf6732602599f0ee66304b4e00a5dd21234e2bdafceafc932d3abf00514276aa4aadb2443ffd653e77d65b63f0fa36ea0ec45c943cafe6cafcad716bc79c780e51c592b2db05750f9d2375126e1fc110f69499442421039dccfd3552fa2ae4431ec49b108ddaf1ff523e8ec37cf9ce9e08708cc1092a3349fb7f0043f65ea91ecbfe23c87afea3b3544eee60ec11ca522380c9e9b685e4fe853e5a775431a93b3f6756db5ecd5fccb239942862999b744d532c79bf56994893ca28095b9f1d)
(pk 9 31 0x19dfff1c9aef9267e297136cf9d7644dbfae88eb85745e895b8fe26b366cff4f2cbac5156021bffec28abfa364f79a3ce280ac955fd6bc05c5b36f3135b5e2bc7f84746414ad939c41386e470e3e174988cff8fe095b38a783a65bfebbf84ea854f9c49fae18ff8fd5b227f986b6161b81bea711134e66bbe8fc903fe766582a0ab6b3ce36d5e816a375425aec2da0aceddf739678eff4d07febab75f89c829a111c84ea0fead11ffe41e9268884b24af5d17f4ada7ac969f6627ab657b8ac251bdb44f0102baab68f9b06e71ddfc29f06fd20ddc49aa72923ae8a4cd5669e6c4df3fa4989eaab918ad7f79ff9ff64ad1c70223a3d17fdd52d395a3f13b242718d26ae8a472bcd9a3d3e3f0b49a2b24af0c689dfd43c9e7fd91df6171ece5e551d9951e5fd4cd8857f808a3fb06e65087ffac887f5fbad9be274b8589eaf2533bf9e47cfe668c80db7af0af5a76d8cb8ac749710c7f591f9223fad1d9d4649b367590803141ad150b7edae70e8ddd73e7556d846572da9745bfba4518fbbcfb6d77d15af38e318f5247c0497b54cbea47a113714642879a52e5539e3de6218bfe4bdfdde36dd7ed5fbcddeda32719f67))))
(br 115
(br 155
(pk 9 33 0x3293fa6ce34da28eabec3f6d74456f48a33fa65cec56b54656bb8c94d2f83fb1c315e1feabf349bc61e58136c3679979376de78abb224db2af295eef09c90d41b62128d762773cac2f29f354a3ee42827731ed935945869351d83628c77e7f6a887b2166b91d5f2bef392654fead3cb2cbdee55d8d192e5c7f04a8a6b193b4e5469bb1fdee6a9955a51d46659bc79821fc2fc9e847937a2b534965561d4dc518c9ac8ad78de6b266d233e4f3b1588be4314c51d8d151fbd7e1f899c1d78caa669053da288bf4979c72bf37a1c91daa8ecd564d92888df71e93c518908cf825e90d6090bc9066e0382ba43d8a55d7c4cec9ae5208de87216bf193c8a12d7938d7858d29644e11e32ce13cb48370adde8a55896765120fb86f6509e473b4e9728b5e4c879f35d4a4f67b2ae50ed)
(br 180
(pk 6 20 0x4fff54f37b0a99b8caf358158dcd2161ef91f99a273df387c1222695fd330b1fbcf5826293d65269f)
(pk 9 25 0xeb38d8a35625137c16226fa5c8ad64e825509fd37a53deac8da5f43a5efe10dfc7c1bc4eafca5fc650ff64497f79ff9e612f74be833662d7097fe326e2255676874155bcd95064dcc9af931a9fa7c91cb2bfc51f87c139d87451f71662aff3755a1d26823779c2ef3bdae07c34a9784f362277d06af96483004d69bca8109f8cc4caf2b3b6095662927fe690a315deff438880216373aa48f2f059a8de87b22206dff84d5648a367651123f108d6d186f27111474acd3da1c2ee429628dd379ffb059c63f620ba1dfea535acf484dc2b5fc255931d8885a5f4bb0dee2048f58ff5e9fe709c45d989c6f90f7180e41b14be2c7737e5298c14b9a5d504bce130e4384985e139884e374d8485cced14071885dfa40907350e9b4b89c17c1897413d285cca7779378719384fd22de60b8378779bf8b9a540956a5214162973a76ce3f2f65282e7a652952fcd6fcd2f227247bf9107a8394339ae357c41cbcd50481be5823dc5e33bca97cdebf34afe55f4929973ee8d8cad6048dc53a4ca834b88a057225f23a10de94411df3fe0eb2bcc2c27085)))
(br 121
(br 155
(pk 9 29 0x1929ee38a23ad9a1ecb3b1678e624e756affa28d5f2bf4ffa2395f47b8e4408e2225339c73799a9f578afda0933b2c5e13ebe7f86654793f6d3661992578afda326b15055330cdef322ed966759e9bef9d54bbc03a7c03c799db361ee34d46f20bd2f9495f9d5ca54eca7db5e7df0fc4cc0e4fc72dec4d19b5ecdb0f147b1bcd4a7a9b7bc8a9b6b0fc220dcfa5dde0383fd06e4c0da2b120ebc6def32196a9e45756d3ab127c9c41c3e39dfea9a917cc0399123bf014bd87a5c11d92c3053105e9eea40729eca73e944f653f4a8ca2ea6a6932f48a33e65b24149917d947b6d2e128c56414a4b634ca17ecb4a4f22b117d9e1793f88757b0b4474e93ec99a8fe590d8df847596bfa99faa0a59317e829494d66eb2c44f3d19b354f991c56af404ce65a5da2950eaf15e552fa6d92db35fde674e87ff2438d9d7e4cd5a57c127c4baa6927fa457caf1cf3933aa254b93ee3baa6aa3d2ed7a4d06c99e99a3c22f179a425d519778029774a8b88feaaced38e6d98cd9add4de756d9abaa379dcc37313489e5425c727e4c1be19e69f5699d654435e527e6ce3abca2715952cb5348d75e6d32047e9186664c1d64a7f9ab)
(pk 8 38 0x32b7288c4491a1d4196fe396e1732ff9ec97226a998de73f55d1359a49eb21f56c2de3f652e598bc64ce8095a51c2311064ec237b8e22b24fafc6d827ee907efe9f11a071942952cc9d5a5e5fdd52dd5bea223798a4cafceadb86e9319114b892950104a15bf34a4c44e9ab513af399426c84ecace9f01b89a555fd9868261ca9311004e7672037f27a7d676e79848d56db5c66a3f15114b80e008ca4d7f20c8214d29f02f483655f2106ea03cfeb6bc6a3b82b946eef997fceaf6752734837fb43b5e096b0171b851aa7db44e649f672aefe35a7cbf93f49964cc2324fb5f2001adf537da3150959a935fc4eff310c99fedb5568735bca7c5))
(br 119
(pk 9 33 0xd730c17e7be378496e4edae74b9a88957d48d0530de4253654f3b68da04dbe65530d56f457f20a6e94abdae9796d8f9e5ae8da0526db61e554f876325efbce69c7fe7f89c454a8095f97dc81617e3e8a6271e47309173917ede65bc17bee95cd582a3282871bc1d82bcdcee35cd5cb8efdcff83f3e5527f363cbfb08cb34aa5fc6f056e34d251234aa8a6a0da36f371a05b61447beeaf9cc2448bd4028bef8cb0f234a2db46d366f9ac1b7195565e6e766a05f6221d8a3d7843c3ac35955dcd6dc7d723fbef21242271920bd5fa5e77f24abe306cb9cf35c3b3c87f7a29bb171dce3ce82f695714ab9b1722d9f4a52b8dd7351b6da053ee26bd8514aa42714b9869ff2ce26c1fb70adbdce937995fd795f4043f72db3ab38cd58cef21da0427ada5e8f7fa9)
(br 105
(pk 6 26 0x2cd59c730faa12975b7b5cd237a088a0ca883677389c1d591227eadaaefa5c55b3b2aaf9489dceeb0577f695f291b8a4afc059b72db15686fee957ec94bd4af7)
(br 185
(pk 8 31 0x1b53335986fe8af77493d5b1fa7d265559ef4fd2c9a2f799569343ed2943b0935e3c936b36a799baf3dc0e66aaf78aaa99f858a5ef2bdc75237b8906558f9560a9f1b8179c3585a1de6ad95527de778efb237d285b8b9c57ead84e2374bcce07f9f166ace29f123f3362fdb6c6bc1d46e6e99b08480e37b8b8e6b2ac5a1d5b0dc8a836d13c7fa9881f4502bd7bafbd865521e5db52f36bbe998299ac07091bdc463b16e96d9a989922b6dc76b8e29e97b9f29d4d677f5e6fb460ba1dd6b7454fb35b52f6561ab63f31b9106456f)
(br 111
(pk 9 35 0x1c74d9b47d87948ff41b456762102ec93d3e197aa4ca2c36df1cb314a42dc41753055ffccfe4fe063be28d013fa08ef441d8ca6d1b6d94a3c1b71579b479110577f2cfef32bca50609ee253e47571e38e36edb5fc61b8adfb59d82c2ebabe2911e847d046e20c9ece0b32c538b6d5f107ae6910dfdd257e3f89ed7454123d050129419444ae45bed14880cd94f1dc57f0577d3e41bccaf81b9df6b91c471c3767643c4ba1f007a8eaf5da4cda90e7ee38241ade0a6d59977d91b4debc71f320b59b4249e7eade226a64ead7a6f9c719f5fc3fb91c64cf26a9647f1e41b9cca2c9bfb5fc71b91c67edc930fc975e633141bd975c29f676930f802871fa6e6fa74475c2b781c87889a8a7ec6a2cb781829aae37382efe4f26edcfb418a6e4e3afe518b2fcfe43baa08dea9a66e35cbcd7f0b6138bbe56806efcd8eb9ad4a41d4f6763a93e02c377c83453ad9af87e01dc488b7c79c57252affd82f9caf855799a1f02a1ec3c4ba9b2783aa48ab7f34a6310d667848fe6722fca2b549cf0114f498488e36f3254d8dc52eaa9aded7f90582f1a7c71a14d506f3d7ab)
(pk 9 32 0x184d789ff5ed504eb85c60a2cab0ede69f0163f56370370fd5aca7f6f78638415afca79cb8370b311bcd69734a082aaa4c237082b5e57c6ef3127de64d697a7d04c7ec59cd4382b5e3299b26951e55aca6f048faf99ad4efb5bcc9379da097a41faced199f33f784f3f27f3b9dfa34cccec3612ac9fae6b6dea2ab68b3693f56e3859ab5e5577fdccd6277f2877c99f8cb5d0e6b0b79b8eced84c502999872a90a67c6e77cdedb7113e808debfbfd2eda053cdc4b768d5b9f27c7c03f775c785559afdfe1f4b82a2ad394ac96d51ef61a5e67001419aa7dc76cd594043ad7a66e3e5121935e2d0e6a6f82e99acab66b75bed3e623fe75bc4f22085c4063f2bde68a0bc946bee4f296bc1b1bd7f46c168f0506ca28ab24bcfbdc9b0b424cd6485a8de0bfb73aff4a266e2d60d5c41b55b9daf1ffbba46f5fd1b31589f1eb8e7622cf8dc4171597386f2627887f50b1fef3bd3ffeada5ec3653111b9))))))))
(br 187
(br 155
(br 121
(pk 8 33 0x9d1b20951590ba99bccd177cf6e32a82e57e1596427ac5286c9e7e282766d301d36871153d5369a1dbffb1bc4229f5c275ebc9f6b09c878a06d9ecadb294f28aec936f3d621feda26994bcd86871bd170c98b70dd9629a565d69d11bd0e6b6cda6dfb5e97b0b0ebe71a3d86e3445d609af1c53c3d44e4cc0ed46b2e09f8c8d1bd332a33f5535ba5d04d537b46a1adfe93d5726e9cf215bed4ba8a7e26da85)
(br 115
(pk 8 23 0x2e50428dbf1211e3fd993369b82e90e94e290526d609509261714b1768f72e405e5488b4bd224e0458efe40bd15c68d9299f827db84dbeb4bdf67eb66d3574b354c07e9ce925f6a1625d0536b91ad980f05331a2164fd7927c72adace9cf6cbafb359d3723f719a44e148179b7eb9da5ccdc652bbd32714fbb24bef74bc0f7990f154b85d75f3adf657f8d6d293452e166a87419f)
(pk 9 32 0xefc51bf6aca5982b57415e92cd445ff5e9356bd4bab70564f54cd2c921139f8352b850e4fcd339865d4adb3ac791415ed4fd5882935bb0fc2eb6d9530fcd05cd6154f13b85ec49956d8bf1393cd6d7d5b17eaef8e3c9b176d9ad927b8a4989dbf33b6d869793d1ecd61fb4ea3f1b98505879adbf4cceadb036c2cde3c9b6d74aecff938e49a956f146f13b0f309accd1e9f54c0e0af506d1e8aaeaa6dacf79bacf614590ab549b3e5f1bc15147a42cd25fc28f111ffd849d5951fb1743a363782b6936da9fe341be995792a959a05273df18370516093e38a271d5ad517a93ddf3484bec4ee374e9f4bd5a5e3d1986a51498ffab349e52c5214f993d6dacf05d9bf71d584aa2b24ae8b20a9335ed4a3d79aa6cf4179f60fd5dab0960969ca8ca2694dc25652f0f757d2426cc374dc3aca9d46d8b94f52ccf957b4ab8aa5668f6e4574fdf68f290957d53529f59ecd5c8667b81)))
(br 143
(pk 8 24 0x1f67da0c27c23f2ab3fa8669f0b46c7e47fd81e67e130a965e0b423e5fc2fc83beeff3a858dc41b08fcb7166fa5e6b412abcbfc28255667dff2c71c4e332cf4a081615f6cf6dbfc499f5b23e072887ad8cf20bdc6e5bcd05ee8120c2c2ed08595ef9e65cba7dd2b2ff47bc9943e33eb10667f50b40a7807f184e759d73796e710fff328bea65813caac2505d4ba6fb8d6d13ba46e3f1ffd55f367966b6d1932c9cdf1f853ad266b81e523b84fb05828ddfe9fdb41bf5a5d2641c2cf417bccb725f6bbe59a7d36e713d6eba0dfc39e1b8de6b1f9b429082506fb47bc95)
(br 161
(br 154
(pk 8 25 0x166fc4d16e9dd6b0bd6ed4d67d455744d0cd0f17f4d43cd8ea2f460dc9c4d7f9ac2d149bae96e974391a5b208e993cf0864dcb5457b0e9dadba1dd60ac2554d5d1aaccd228ba74077ec265ff05b7c7d4180e8a202ca973eb0a3c8322e4f5f3a972df138fd7f6138d7be0cb967a29065432d7b5d6e55f521e2ba75fc4ed1917beb961a0ba7679bed754d348bfef2eacbad189cffaea1cff9d1161aa9aaa1945f32289a9d45b97b19e2ca904651ed7954fabfbaa1c550615c3b3081975299153d)
(br 166
(pk 7 18 0xbaf82c662ac6f5d1f95fcb05a0dee2adc641c103d34e735cd89b1b9ed09b56ed79064e7b8376be8afc9d709569a859e22cec45d2f092b4ceeac2d792e3365b53ca2ae43a0d8fc0f79b6d9641953ddce6768d5d20d15af153d)
(br 185
(pk 5 14 0x13a3d7a33ac6edf9082e65bdadc9bc506fb4e7690c9f9d3916179)
(br 182
(pk 8 22 0x2082ec971b3cce7d094b943d02557b20cd98cc198952e8566cd98882e3f085d3bd848586ed7b6c1ba0da86b078c9b35dc6a0ebe2162ea5810c1aad375b80e28da8b4e25375fa690536daeb960fd3405f284b8cb375adc617b46d79acceea34ec36a43ee30d06971fb69edfef765c78b920ffa04ce0b42cbaada6fb305c6424519b3cb4db6937238fc129b5d02e9e8a0daf9455af3d)
(pk 9 30 0x2be5999ccba213dead727eb0f288a845cab237fa147011238b568842e5ce79b340448c3511dbfcac30442df95bb4ced4ab69edd5961baba129f5c1849518248b89bb52d8f5847eb74505659c5e02e12dab97fb52d38d4fccf2e0eaa89a5c86d022e75b65b8c83116c561aa1d3572ef9ec54a51b8fa5171a6c13b36fcb3151dfe8b7561d137fc2e67736a1a893f5178cb5eca769ebf0efb9b326e15760a295fb389a1632d984ac29b3d8745508fa3ebb9cbf4e36bdf62b623966d786606eda9a7d61b5f055d65162988b72b4e6525f6b389b843b2f3dd2e5584ac3d5b408f437dad7aa7e46f8c849ece3168b1e025ac11f837ea2a1b4e6ad784a3f3588badc56e4ff8f00edf21d065b8b1a36fc51ff04f4aef92afd8162224b328adcf6d982e9716dc68fda416ae88b25ee4deb)))))
(br 164
(pk 8 26 0xea3adba1cd4d637b5e0fee9c22eb24f84a2418e9d34ff327b8a498b25eb23a7ca166b19d99aac951d81edf8a33fd9ca2241261bf97f419af324f8f1e75ecf574fd33a6cf6d221e73c89e047e5b87ef51232ff478fc8d157393d0241c111b4d35480d7d2f1eb177561ecd5751f7326cb54d239832a8870f24ca8252769b3b0bf2aec893cb48263cb2f28ad61687355fc6f1acfc21e248d20ca179ab4cd622d8ac6f4cc559e4d37cc1c17395377c7e61e9ed18c1c389bae822baf135144e672760acab93289a9148a0237a1ceb042cea7e331b8511ba6627285e7b1bdee6e74e8983299f)
(br 182
(pk 5 22 0x815cbab2cd69301d375baba9b096cc6a646a60efe3d13acebd5b3d82e9f)
(br 173
(pk 9 33 0x4996e01d87a05b652bf9453627930f86f5d2a889ac5419dfc1b71caa651f25254cc2dcaecda2692fb97fcb0d7d35f2b65b1bb46870550bd6c51b774bdd92a5c257cadd97bafffe05c9e281f74ecc44248d35a6ca25986f04cb15575c6bdc3f9e01f8bb348eae874cfafe12fe4e2a48e623e8babf645f966f6048ce129f425a6dfb66f78b261f70627235ae2fcfd359662a2db7c1964ffdc72895a272967e1153d126ca6493e979593597f151bb2cdf4113a0c15f0b82ecd90f748dd9e65bd9879e89e294cf984271557dee67794fafeb259a36877f9ac830deada89fc2a9f120baadd2e0cd1236a2dfa1dae3767bfdeea99a949ad04653c07fa708f4a5fee0c8d6b85955c2f73b754cbfb5ca3bf112cd266a4f4ff58fc876517e6f89caa2d9abfca47e099f758b2285b3d5352b0dae6a826b7b948fc54f7724789c25296528909d253640bb254a9893665b148abacd7260ce09d6df19fdc5fcab51b327c5cb2ff722e5a9f8b326447baf)
(pk 8 33 0x11ebf952c8ccc47e394aba2771a998de59eb7fab67fa1c3e7ebad2fb251b5fd348d22f19a91194ba6e9b359ec5b4124d04fc174aaff138b6a987db47a0f952299e565f1fa663797f56c0e46b5e97416b9330dedb5b2680e276bda88d1ebadff5d15b934b9832346f4cdaf2b6d47e2787c20b05cf32a6765a663d7189cf6823794b832352eb76d43a6cd632aecf849a7e280cecbce7f6760ba4cdcda6e9c49e79e27d29662727c58b6a99268fda37b5d04d48805e5fb2e9d4a59906ff71d3e9bb7e82b70b4bb68449cd637844fefe46a1d36ad8dcd79853437150be91c66b13a1daea98f4faaeebe041b84d82b70ddabfc7a748f49db4d67bb9)))))))
(br 192
(br 173
(br 106
(pk 9 28 0x1162bacb320df6d7a4d331f829ac657f36f256f7d192938afb1f89c8f5ff5d3319ab09e8a6ab37f7d8b6036d2a8b0a87f3465d9ca459f27dfd85239a2eb2abecc62261b78cb2c27c5659f2feef271655402510362a7d9305ed337dc4fd5bddb96e16d64d556592be7e2bfc9fb78a5ec61dbd6598fc2d856bb5ebfbf45917532ac47b18374f4cd6f7fc50557e535b309ab0c8d20d5b05115bc372aadc55959659bdcfd4f98e0864d45b69afefb7588a7cb3154cd87865060aef13a5f54dae82523f6bcf466cfb1713944c61678e54a523e113e55358ef78b31b9ec6b56d79567d93018de3eb95f943268e589e9b1398d66740a6634cda6164f004f6ef61e7f4fa6dc9a7cbfd59bdd37052667d33040dd8f25c493c2129540e22ad9862a6ca299906bf05c8bc58fc9b7171a47a7815cf837e14dd05178fc3a5169a2a3c9c8ab33f5af345d8497c0daf11d9fa9fbf93e5b02316c8fecfed2fe140964d65b4717b114bd926b329c6dc1fbf83bb60ac75d)
(br 178
(pk 7 22 0x172ae8cbac7bdbb2bf463ada0c22e3eff2aebab92df2cb787f3caeab67f992220c1bffce88843e03bd85458b9b7ef06eef65cbe3d8a6d523f33d56998e17dbf78558c2c65e9b6b85e6a373bd57725523ec8333d7107ee995fd6c2cd6289)
(br 186
(pk 8 37 0x1ff95ee1d2961e8f005de635fdf6b916c0a9d104ac21ba66160bff7b9445bcff4011e807ef3f1662463678b6f7328b7dae55b1f146d3184d13dd75b15802f7110953316cd4abbf9955f8931a1cb36bc641fbbf093da6cb717e90e16831a954d874d1575deb216272ae15cadc9e55bda1cd622321f8530ff8663c5b0ff9c3f04c9dbc7fe1bf83fcb630a9964c8d4bc2403c79556f198277b5bc2de8dfeef1f96622166b5c93c7c7b61ad99617af03b5d5c98ce2ff6bd97a60cca3059ab0fb8150788e0ae16bcabe3835e38b6d32ae17b8fc5856e46f82cdfb92aeba14c92956c456f2ab4d739e4782a0c91d8cef574a303)
(pk 9 27 0x2c2b5e1614878b8a2d996deadb5ee17b8d6122893debe0137c7a71043d7ce13a6007ed2f138fd6a632fe419a4ae7ca7574c2a6dd3632bf7380bce831077f15de3b18c6eb5ce9b5fae2ae3c83c5c2773849958c7ce387d972f2020cd8def9e6bce2aea5f0f8833199edd56c316c255367b9d17a532ba8f20eb60b4d89c7efe5557e2db6bada65fc16e4e7ad9be6a2bd3c4f419c41dcf650830dca585af6d16b938b8d37caa19b97f23f0cceda7ebddceaeb3cfb125182cbfa1357dbad84e29798cfc0486e2dbbd56419fae780cdd44ab3dc846565bbe2b6f542471d732849075665fb6bd7f06f72e70081bae8e2d7b087d96f71ed8d066cb97ab7260b6bf82f142dced709eafef56c4ea9b242565841e594e5059b55335038d541ab6d7914b6e7ab03ebfd5ab673dd1297fbd83ac97f99396adabf77c5e07d5714164edaad94a47cf1e9842d56bf91566330331f4793e5e38e37b90deeb47859a94b8863c35c9c517b25d6bf9460dc03b688b5e5998cef1671378b6e349da2f56ca287aed9))))
(br 166
(br 143
(pk 6 18 0x7edc87be46c7c0677e5f1acd4a8fc7be94fd589fab7e83379738c85b25f6814f2dc45792a9774bea0cab5249ff83fab05cb22d6d047b0cd3eb23ea1cf)
(pk 9 31 0x12fa66f3005c771d581fb7796bd927b794cf086e9a26e6837cf3c956a26be9af4f09aef0f86e1ec9cbf71b527bac2988a37418cf8a4f7e8c365c64f4dd746b322744d6be6c9c8d408c8f4329e37b8c55fe41b3e0864c2d6b641719a951a1c170047ae35d2971520c1fc1bd6d14fcadabab70ccce9774abf1fa2bde4c0ff3e25f1df8f4cc062fe6e5466711700564836784e7ff62a23b4fbaf9cf2b2829f7064ecf22afb6cd6504d5ce9f4384e9e374b9ec1f5bbfc1743a7cc23a57abe19b9c7f5d2681ec6344638a327b599d2974112794f984ca4d5b1fb9d56ae90ed084d4c6377bb5f726bd8414daee7575263a65f27137e90043a7d5751eb20a68b727b4f84f9e45e341160544e9b8b97c778b01dfe4189a4f6e26b2d9a6301bfdc704161735e35c531a6c7b0e778a935c7c2135ad1a71c01972deba3f05adc279cf3b4416b6d4505cc24db720fcc427d3cc210b4dd74796e074d814d5e3fab25dd21b46d3a811e82eba2aff66dc8177e986b60b2acae79841fd5b2cf261d7ae9382982eff153c849068bf661ff1a57e298cf2d4ffb9059c687274b9142e23b3f45fa05feb74d1b85))
(br 103
(pk 9 32 0x5409063f572f34bd1e0331aba4481379acf6748b719a2b23dd1eafe69960eabe9aaeb256101e53393ee973d598f2b8eda2edb4b87dc701b9c8d2cc24f6039355d77b4463b2b90cb085aca7d265cb533b2cd26f00c830b0f95772b29f33d4c4d8dae611054143aa63f7d93c5cebac23723c61a3d72efb757d5d33aad737d89b03525028c98d8768ae85186bacb1faa64180d736db7815ce9f31845b5061f85c1749a2576c96e59aea0dbc3f2bba613f620d3d298371fb84225b89a97b0c89eb0f47b2c85561df0ef09aad5de7b18eba4f328493c1d9a2ab0febada551bed5c768c0637369864c59263f19759a95d97a7edf1401cfea62bac7040ff2b19a85f483735229dc3e163791acd659555375a098c7a327be3738da3723403e1190b2a9a824f4da1655ef3da5c28447e0a82e7748f5862e62cf6cd31dc91e55a14dc9a3d31acb0816099486e48306e0a8ff3f6af0d772d3348b643c2c0bdeae89bce3f50605fb1e98d6f345653e93d70af47adfe485eeab16caeb59c7e6318e95de70911a372cd3e6aef3d8af47b66ef559652f6acd7d95d131497bc850fee432f27b5b)
(br 180
(pk 9 30 0x450a3b22bb9aca59164262911fbe9649ccae39e4569027295b3e20d6427acc51fa5d3375b0bf6bed77392f4fb19d391596c84851e992f9b1e8feb530fac975682da5ce61b18c7ae2698756d720d96694dc9bb185b9dd6ef7bd7c1675f71758f4df21592a8de870b9f97c2cc5714b8b6038de08faecd00499c980e18ca8df4ad0b823bdd2f4dca2972a8de5927c241b8c8b0e55b54719f35858d44e8a7e33e4101abcb7b9ce9b94d2c3ccd0b426377bc850fde32ad8784bbe15167b8a6b05852cb2ca5d76f12f85d7db1641bb1b832a80e4fdbc9fae91442f1561dae4f8957a5cd60fac671f2d3095bc8a07706554be11bc418c8527ee49e594527028b7392f9fc784fcccd596e21f2894ba6a7e87183273593e12271b85906e738ede2222f47890a054b81c3fb90643e03a4d3e276c936120d8c6163b36e71d5d6b9af9a4f55abe079163d374b9a4841425ee9f1fb9cd4129fb795dcf3bcf4cf7b06f735b)
(pk 9 41 0x10466addc4d55f5bc11e7cf64d7d95497e784a0396f478b23f9ac2fe4cfa20e1c0dcaacba03983359f05eb6327ef663d28c538cde0bd7a5c6681bf21dca32a3dc181e37e6d58d5aaa9993c767b1fcfa11ad99b5f2ae6eae89345e8f0bcdfb4be6b16f09851e4e23c3fb295517abeea9667d0952fd764710b3f308909cc81659191ffdabf71a5766cd6276bab69b93e3d3e6a93e723c2dd66bd22cc0dccb8489f6cb3c9aaeae42793739a8ca6ec61df109920eac45360b8fd955de70589319c5e52eeb0a4f9c4824fee0cfd9544e6a12f8bfb5bfa72a3289a47d93ebc45046a1232008d7ed3a7b4d9a56f793cdb93b234aa2a14e719eb1836356c47f4e6b438027da4c09c2e517cead8f76f24eba69f9027a771229cff6aa5104b492fcbc6cc2c126e320af2797163187d3802512a9a462b79eb128ab0ad7b4e5cca93027a7e74dd04d65b02d6f659544e3d49bcc53888bad2eadd902356e0d0e37d91e94ab6315a6e450deba99b9cad7599dee8084cf80a6cdc5672b5eb7906c7f404a4c31a715d163be4cafd1444997dc16d6599f5566a459fe9db)))))
(br 153
(pk 8 23 0x5b9397f6b30612a94dbd3004b34b9564d0a2d8a9ece305019104e9b047ddfeca4c5fc6fd4eabff58a55fd3416e40cd56ef01b2d3612d66fa1d1e22ae956b93f4df43b2ded5f9662aeb998b311e0775ae9f88f13cfd5d01d5613d4df13a1c3f4116c24015ba6e8f54db313889bc8d172ea12d553439b68d7a215262689c837b9830907fab4d0e3f3aaa8cef6b7f0ab23483373090a4ff527b337d37138fc4a23dd3bad3764bdcde93004df279a9a2d2559349e3f5fcd1325587ec8b)
(br 194
(pk 5 13 0x66377784f557e75aea4cfb42ab35a5d724d)
(br 161
(pk 9 32 0x6a93641a059d8670535871b74eab6d1170040775ba84e7e0b778d6dcb33484fee3d85c37ed820958ce3cd8861cbf8fe5c3e80d3a8103e08dc46e47a406be088f7059db0f3077f0efbf88867046eb78cf985bf9dff2c7ddb00f15befb5c9a84434ad46a1b57cc63d6da051b33ff837dc96cda22b977c2d6fcd26d720bd9aa89a217b8dc5b0b752aee73cda1aa1404336d82f05725442e3887feba1234a6c2b5f3468366ade01c8a9749be35d6323f65bcc558ccd8a30bda20c371f80ba2d4bdf72b72726d543f38e3719ca37fbade75d3bd8e3c4688dff01d36351220edc7a7fd744e3be2ee43241f53aae4a84eeb9621d344ecb68c251b80ba6bf41e86e1625c698c856f1384df76bb420c5ba802555cbfd5d2aca816254dac6a68b37e8c7b59704321907612b66e0c170c537fd0dc4572d747899713437136e454b9574545864f44b89437117273f02541bfc7e2ab909c5bab5c372de5)
(pk 7 25 0x3f0957f0deb67d1bc448352a3c3faebfd0212a024243db320c9e5bb5b79c70445de5fc379fd6c558dc9fecadabbb42a19a7cad8f904fd4aff1e9ec65deaea4fa864038ae567a7d335289268aeafe6b234d2dac31bdcbdc25fb78ccc1a5c25a6efa4c9742877f8f49faea667561a5f20da67b03f2c0b429995a9765bcc26fe19f777ae49a6311eb))))))))
(br 172
(br 97
(br 143
(br 119
(pk 7 24 0x670b71eacc8bf68bd2a7cc5d4ab9d61a3600836a99875c457e47e957588b1fb49dff413ab0db465c6ef89c92f3409df79b0c6a47714cb9b22b6cf8f17961f1d3fd6235c6ebff9e258929f8ae3417f968649d28b8f3fa497a7c0367a108c784ba58611ab294b44e9bb9)
(pk 9 33 0xea67187d44967ed1edb019ac962d3ac2fceb2dcaaa2073d8a64bedf2ce1349ac64252cc9826fe0ddfeb2124fd59c6aad629858aa6d7410eaf5cf2dd3d562fdc6e7193135affb4932decb8d86e73554d05ae033162e52cb754b1d7ac88fd6d61bfd7f6b9888b9d53412d2a1548b64af412a4b799153cc48a671297b9c448790a486d6527f59aa67cf2732bade5e680a7cce5a72b51edb1680d0c979080cceff34a7c5af27fc5739f865d6bf9acdf59e90b5c8966556d970bbf3fe7b17192946cad64a740df98d38a8a333ba5ee8f5281bdb1a8199eb2f3bd00c85cedb193a55b565fcb497806851e8262b2f716aaee44d939f8932cf3afe2cb9979739e79a3b79a6fec237fecf10dc89dd2ab9fcab3f146677bb6d3c03278ca74548fe4d8475fd1795af3289a5c17aade49bf06f7338a21173286ecaadb4ce862817e16db36eac9f65ce97e57bafe55cb8a3d627c15c89bb))
(br 164
(pk 9 31 0x1ecb45b9a89f0884b435617bbd191ff966b29b73a79995aff86e01f78f635032a24cbc16e2b4bca4645aa3b3daede616d75de773289f3c4bc9c0ad0b2bfd3462ea7e859a57f097380254644ca311cc49cb54a9d7f996ba3f679ed5bb9317ca0d85ddb2895445df6b89b3a3bafe32ff4781bd5f7b3c27f22a16ae5e5eccb418fd5b3bf082a37ea559cf5d4f89d720633ee65e2697265b745594be625a41b5e80a3c2dbb56c65851b6b99c4dcf134ee0b033bfabc85a598a548a47e133a36b97b1d6cb42f6cd74465057f73a4de64688966e5767956b2934db311ded724e03aea143c1eccebcef9de79cfa5f31794e977727b52bbe52b393800d98a7e89b94b4542a0601a0c863f0af556c4dc20df3e6c0322955fc54fc90a3dceca69310906c5454ecb9c5977724facc52d75678453e4d5c88fabef6577c51b2d7acf4052f1b8f21abe57fb2ea944518d3aade6b92d36d34075d39cfc5b9680d72eacf0c88baa1ad86cedc251fbaa9b95e0fecb4534b9cb437268a34bcca8fbb095eff81b23d0aad2f674f)
(br 179
(pk 9 33 0x43af953d34f6bd1373c4f90b9ffcb4ad64902644f80a5e2bc863cd278ce8f60616e58a812f616a1e97caf194780c2d2acbc32bbee33f29095a8080e651297bdc0632866c56da63b094eaf4ad4052f47b2c64064ebb1654e0ad9aff65a053347bdc06c325f9e4310990eaf594ad5d8af903f84b68b1085a70687aad2f80e16f23ba4cf63ac4c5aff26f15826547b5786f645395d43f2e1154542c8d5b86e2fc24c2121ba1e9f25b6d73d4cf6b9ac4d12f22a09a2637d1dbd9640e13a88ee594e9354e21eaf970856e577add59e61f25392c6142120309596a51b9e32652cbec9fa595b95624dcc64373f401d985af769003b4abe73cce2b0537b3674bad18a92fb584e5a324f6d85a375caddb5cf2f7f0f364433ecaa533a9d962abfb46ab35824c9a5a9b66d7ea0cf22dad9e4db73bcdd5776401095280c64f2a74baac52f9353f4a26973adc24429a2a3347667d785a5753cd4552edac2273f)
(br 151
(pk 0 0 0x0)
(br 173
(pk 9 31 0xef21988c4aa6714d4072ba54aa78ee438a0392d56a9a66e74bdaf13fbedc06456cdaf14e6af682f754dacbf98f92ffa309e572ccb2ff5d41887b576cf25f1b77fd7aed531bc547ce82cf623a74bf8af4bfcaa65418b05fbd938e29b833d98c538ebfa6662d7aa603956565a08debb67cd92f5fd366a41a2a3d9485ce71d97ba7ca2dbd66d9aeb63db68aaec2a45e2b235b55d1c17a8a687b4533c711c2aa4ce653ab5dff1ffbfbf86f5fc2b2ceccf1151b857bc0d8a72a3db5577622f6bb15852e95b336f742596529c48ca0dff8026730f3cffd77bbbca43733d4e9d4bc2b365928aeba61e7988d44ada717ef6aa2c806538bf552ca35b4d536bd33bd90c24df654e9387bcf1525eda272fc0a7fe3f62bac12e0f34b3a322819c531ee08a991a6dcf097bb251768c3753a8e10ff8a52371bcc54aadb460335b0d2f5dbaee475953f)
(pk 8 25 0xca70878efee93106e53f5ab63f166b4bd3ef70977c7768d15c6ca2a64174a2add29af720d5b45db06f3a676582de79ef22ad4a3b80d2f4dacebeec1503c206fc6452acbff22bdc4e6973aed3ed7416792d5b31748fd7f35dc8a24ef3094ce0904de29d06cb7e0364bc485fe7e114e9251713db92c26d189ad6692cedb8c422735fc77f1af9cb79f38fa471a9ce3ffeb1054e4f4084db6e325987ad89af32b97b))))))
(br 87
(br 155
(br 145
(pk 9 38 0x1014dbbeffa8d805e976d5bbc56431be4ad0d7e4c752afa3d9249d5abacfef0ef02db11618485e52aa718a66d8792fd967c98929e6be5ecdaab57674db27926a4257a22c947fa209fceb65ee6eea9257aa53595fa95bf37393f235ab2785989c6d2228109d79a3559375d1b956e398ec957e812ab3fcc9b27ddfabb91a23bc437146057c76bdd52a8a8e4c0df489e074795fabbe7bd86db11f709b57b5e4bea5b62fc2fd3fca75eef327f6d9a8028f5e9454a6b7493deeda13d502875ccbd943557b8dd42cd6db4ebdd3652877a2caf34093d721ba11ee096b38d2a9b3ef2909871ac8b8e114be0167c9a8ac6b1dce38721f8d10c929e7de10cee3a71c8902a2e55970490fdf846b46c6e77ebc93559081de3c0877d79361187e3678494a744302b5987ef108df462363babdc6b25291171bd8dcc43bceae2f3d966662255a8b849339d2afbc51709214da4536b3dd54f73b964298bc261ca2e5511759ecd6bf1a945e96e5340de6de6c37511439ec9ed79a81bcfa5e6aad09652167)
(br 173
(pk 8 30 0x2157d4dd93c2c077a2d7bdb0d9e5265cd27af5c6df8880e6b6bc79422ce3e7629e911d95087a6c84a88ec3a4f08e54ef88f6175d33caee53cb09528aa4ad17552ec1d2aaed029df2dbc5c55e7b0c4854afa901ee4b9f733846f0aa8c6e40ac8b6c14f4155c888ee3d655967bdedd5d2acf8e2989e774f917e10ef333582ea27b82b67aa80a60acbf35a660b9542f8c82e90a55c6cabd78f4bbb927d56e956f78abc326f8ac878ee12afc1d8a330e7c4ef747843fbd3d4a4ddda5edb3393333de89f0227b6c86ba9d5c8dc5222ff227114fd9574476a9a8adaf3128aedee16b9eb)
(br 180
(pk 8 28 0x2ec325f31e9c7672a6a49fdea249b13730864c49533812eede517276d8a2c18914d1782b2732cf816f7aec9a4e37206de2a4fb7328b951cbe1516a1d059e6249515dabb0151d9519b9baa7b409378cd2215db2543bbdc6dbb238c512d61275bc85b61bb8e99949ec274d15579c179be0adc643b39dc6dccc7a824f2a3289be24e35d51edc801135c7658493b1a69267e45a6244b217e2d54f8dde2ce350ef271db9becec9f2757456ddb08265c822cbbb78ce844454cb4d472e82875dd9432095ff79efe484376fc250053720b498317e4d0b331a121b89d2eb734a899c13c671b292526e158885)
(br 187
(pk 8 25 0x25e9a7a6a9b75627b38c3cbd4d81f236fce52673a17f9e0535a36f603b86d2546d95378ef324d013c9368ef8d1b67b6e296ec4d8133bcebe1ee68df6792776b2cba273dbad9a675b9645f1815c7354117e43d9a268158757029d46c6e6da4d36f321ec22d290dd6ee3a36e36ba13f56bb74acb290933f216e68070b36540dcab354af765d791e80ee3b08582d375e798f30c9b075eebe15ca718929409772f00e7a61a689a3df727a747b8f3399a849d212edec8716a09e84aa60aab0dcce43def4a9252cdcffbba431a978873a9a4ecdc4cd347fa5293429039d9363dc7f187568bdd212550579f1c3dc5cf779b54a5cba49a1266f66bcd6875bd6ecba2ddb2ef3ca524eaf8d1e106be71d96bd275642db07f0974a6e3d052a67d74bbcdb9)
(pk 8 26 0x2edb69bf2a520a138f2563f84e11c08fc726dd702e3492b929674abafa69b70137e4fcf0bf2216a97344dbda927fef001f21bb2abab979b5eafb3d0f15d00eab0517baa52a89a443932975e2ae1007a5655de6889e81fce521558bf438593d17a05c6eb4faba2d07aaa6a4f6151d908930e52805eaebbeb69cfd75a1e055679c5e718b4ea6d34163707b4a175f07a7ea7c5f82edfb8d3737e85d6c95af663536e4efe794a936bd6eb91e84a755f55aba1bb3c89e53fde266799384f7b6c2de35ea1d94f63d21c584ee3c338c8ae736c89b4d15ec2d7925de9b291eae73414a99c77bac3a9f1561292bc2fdeddfb2cadb2caee04efaf89eef3dd74eff31ec86ca9d7babf5da96e449979055a678f)))))
(br 161
(br 166
(pk 9 28 0x87a742c3712fe5eef10ebcce7cb31de782cc2179f2fa1d1b1685696e5a164e871dfbcdb116fffccf019525d9ef31686e41bfd4af724a5f7a57e79984238b6ac771265e047a51dfb7f261038bb62f66daade50e2ce7f1124e9f320f44716fe4881bf7c2c2b2fb7eff113bed50a6831bb08534c7f30195e0ad1e757cbfd01258af0673910bda39f69577656bc80c859c3fd3709a53a7b18d2977b5ce2698acc2014398602f11131d2e6725b1fdd22a7a0dceabf5e2e7113398e2fc06169edbf110dd6e851ee9ae8ea957f6da875da03051e97357899c555d73890b5de5beed1725aba13753517e62cf749e687e0c2d3ba053a161dd9ef65ba1c5a9b6fd2e5789a3709a133e5e7790d295f8f15f21d98376aaeff80c75407566a544d7f8bf798362a63b9d9da5cf4d99ab9c7a12691177b85b691b9)
(br 154
(pk 7 16 0x6cf2cf63dd5803b14d0f7b3eaef0eab4e034bc5ff82d5e20c965780ddeeadf02d36e437edefd18a95b70104ab955934a93a039b134cd27274593b7257a3c0654fabbc5ef993406ea843ee65eaf8ab6ffc6e3d)
(br 186
(pk 9 26 0x367723d790b437139c18b42c074d4dc659d168a95edf08727db9b77997c8560205f8d3bd727a2694a7a162a2a3afe112972a506f76cb618f037614dafdeec2e328a2f73944747aade46fbaa0bb3b259350b6ffcdb1668bf1a6da5e16370b72e80c4e9bae8c29af62dc4e87883796238b78a9502cb46d2e03619ec56de3ab5f8916e246ff06146ac6e10c6f9e4b8b782f0b59ac379528a9e8df16d97437438dfcd67aec860301d3b720dc4fc62bd6fce707c695d33eec54afb7956f63ab955326d0ae454428fe1b84a5e6124a7b4d1a4af0916311c9c4f696e6180ccbdb84c254092af7623a74aabb7952eade2c6f85b8daf8cd16d4cf058dfbcdacd57dec78b7ee4ef3dea0b0ffb96da68474784d08f76cb10f0472a6bc0eae82d72f36f95d9b16e9b1b26fc8072df096ef67a2e534f6cb1e9746bf2e6ede51fc55dca3d4af75bd848786ecb79809fecf173b33d151b56189baf558a901511273849766afe1c5c8c56e0c02f37d476b1)
(pk 9 33 0x546015f7d8e7b0c4da5134f40667778aaad5d7d89837a985cdc6fc7827a375400ceb9766a53161a1ecba5464d135d66cf76a3ae5163de70cb5f9bb1ca9b0d2faff51782b16ccbc6a1c45f67eb85e769cdf39daa95a8dd5b1a651c1ffa3c7ac24b153db161f596e0add55d510a80cf65133a95dfaf0fd1b8b4011fa55af354eaf628a682ea68f05d2951a11c68989409acfb7e775b10b50b09eced3a947a6a97b2ebedd52a80dded465102e264e753c4a2aebed567e815a5e80b6d1e911d6ed1969f285cdc4e656a1ef577e2dca52dd34ceff00bdd6c597425c6216a3d57d8663b16f9e4d0ace3cbe0b6ddfa328f5569b3ddb8079c09f3fd9bcbc038fdb751002b1bbf0948b90c57d88df97b48cf5c8965c312d32d7400a95374d3ff2ccb5f99f01779ec97dd9d52aab47807095375d96ee0c27578af2220e02a59708aac487a9be78cf0eafcc4656793dbc27420deba01aba2b1e5cbdf38a8c7aafc372598b51a1ca26fb485ed79))))
(br 164
(br 175
(pk 8 24 0x10803b7b093d3a5fd5a6be4f2542a5a978dbf26a8fcaa524d9dce5740dedf9b781fd56ba2d076978a347a96c91fceaf84777f0ebaa6bfe2aca8dccf09c8b9857fb790c0cc4df2a9a807c64b2789ccf7b152de5a16a4ee4cf1b927cf6449d9613599dd8db2d56dd5067380d72ea529333bfc5587bc09f6ec90fe53a557f9be22e74cc8641a4cd4c4f69a7faec54b25ae724d895d978d29ac27b3389)
(pk 9 30 0x184d7913c90e2642294f5ecf336815fc7b6b5587bde4f18ed8d7c60048a69360347ade74046ffe48534ce8f3f53eca0f5c69a5466f8ee51b25962552d04e9a8305a0327778dc592dff1efa984aade2efaafe9982b5ea6ee7289ed3e6157f56f2421b9849c2722e320f3c2d0dd2c7b67d6c419350cf3f35bdcf94432656a5e3b89db6211b94b2d36810193d9e7b649853451bbc6696ba96f6f4fe28ca27b7f896ad113489727e4ff39e3c9a28d7a7b01b3d9256bbdfa3cc484b2d2194bbe6b310dd84936e9b2b4dbf227779b69e033d9369b565b9c65b7f2ca3c7fcfe8ff2db1463d2792c4ebf87a1dec9689e9a6b208dc63e510da4449fe4dce65137610dfd3ee767ae80701add2f6bc1fc54d456999ab5fd53f374d93ceb4a2724bbddf1e9364f0564c7154380ebd259c6c59db35feca816da5e41bb14b767a9f3feba4f9126d650968873c1d5d86e998aa75fe7fb58bfd7f56558a9aa75fe2394fd4f9658a69af26bd8cfae9acf75b096adafe6b6f117412901888f44eef43b9))
(br 156
(pk 9 29 0x4fafe690fef2040bd45c539dc939534b99d32891ef3cb347603258f62dcb00fe9b65728f7b944d213af27e0225b5e7a79bb27daf2b47747bc95227f8f427094d778aaed1e56a5d6e5951c261ea827c33704afe538b055089c5a9747aedde7b6792dd54dcbb16bff3972c2097e5edc1b5e22b9657fbbd4fd45b89b721464f0a3cc299adcad95fcf22532c5e79692c89001428bd0e8fe73cd0d37755de4198637312585aed3e97da7f984a2123d93496811ec0c9e64a5a613d14f73653e28d1d9b98a3011b6c9ef9c2d16ea45d54d9075d26c9b4241b24a424ea6cffc869d4b9a5334392dc69795e0d876229840bd929b6d9063bb2ecd745da1ee743b8c9616923feed3f47678c08789095e931deca8ed92bb20db6175d03176075f99ee9af816c5a9969e2bbce56a5e816593ccb663c27f55da3c1b57c51a2f4f98884b462b24b1fc3abd092a1532ed0bc3086efdcf63677613db622e4b51dd94dcad4042ca5b35d90f275d4d82b35618af9176f70b650dcebd2539eaea4c24eaa25df38bff928a4c962d0b129e372b24f6f)
(br 178
(pk 0 0 0x0)
(br 163
(br 143
(pk 7 26 0xd55f05a99ba97607b201b53388bb0c93f261db944b3e64ce5cf321e6cc4d5016194448b3b50c71d87e49def5697a09e212f3336eccef7656196eaf84ca58867bfcb994ceab7bed3be62ca8443fe6d20d92b9e21eea5d976cae3a5f4103d7e37e4c0d2e1badc3af165a740d85a1e7fcbec96ec4cd3bbccca7881966adee67da79a5e24ea4e793384c7926f75d)
(pk 9 29 0x32adc53b3d54a2e2d2ec6e62c37f95d3295dbb9d3cabc4356ef7f945c5a1bd904f075e2a087abd8375170ab9e55de28bff933adaf55f165bdd8ab3d01706d9b11c0351779fa12c1316bc269b16b7de6594d09cf413f1d33595d99c17157f836cf1ecb95d7f9ec56fe15443eec1b57e0ed9a1b8ab2f5798f49a975eab43d955333062c0166341fc3df556c26071554eaf8064e155109c9af72a30066c7a9735bce1d26558f365e2ff004df0942aaea740e0659cf17f033bbcc9a627e9fe68e4d4e2cd74aebd89be65d8a9be4d0ff2e0b2ca9c54f64d4b89cfd551ff5d3d21c072af5276b62d09ad6d4ab51225d93a788aaac160bffb2c9a2d2229c9aaf176453af65dcd83d51b7b223b21d5a0a95e3d623a2fb2bbea97667a88dc0356c871fef982fc4d5b31935ff68012ec9a2726d081db8d26951464ec8bb2749dfdaf0adba5cf209a6bbc4ea73668bd3754db992e9377adcdf80845569354d6e6f9455a5ba6e6e6aa158a21940c03ff1eb3ec9a944a73cd34f644ff26b3ca229eb611494dcbc23fa9dfaa23decdf4389cd6d7945699b5eeaad9149aa92f3a9de089))
(pk 8 33 0x3db5f723ba6db6cf2a43148194ef34ea94ce05dbccf43c8653a5fc95ffb8abbbff20cea6729c4e372df9629fbc166b4d09ce9ea158d4271bf1a0b678f6a72364e68ffc626b4d1533f18f6eacb35bdcd5e6ef279064d21c38f55b1108897792365bf373778f459237af77550e04ee42b09e6e825a41595bc232f1235857ab3c7a7b7fa5d0ead95bb788f3842f3296d94e7b1170977c063d73d94dbab5d0015d914d9ad042ddeae8f486eaed)))))))
(br 92
(br 119
(br 121
(pk 7 23 0x33ffd5f8e893da70c53748c560fe34e4b4e8ad9fccfdaab1513a549ee71394f1e05f30ad71199f0aebc0633c97c238d5fe0a37abcc44e4d36d4f3f9a53e55ab456d7e416784d0e6b25ab632c235a9daf7fc981584aa55ebd2644b2459313a1dd49e4991da6135ee2b784ead35e46942bcde871dc960ad793ccd222a555bc77c80b5fa3c054de9c915eab67)
(br 115
(pk 7 18 0x1d6b212d79e6d5ffe6b913b6bc875d549ac94f05363cf5f14373233e2b42daf1ea5cd693e917e3d27f2738f5f4a4fa124eaccf34e67a6eabafa6cfd29c57e86e412433a25f64fd1eaf5e49ecfda21c971755085a5f01c5af29781b711c79fc15046fd784c45029b1c414d6e43a9f552e62f4203859aca7594b8f4453eea8ca6caa9309e7)
(pk 9 27 0x2129c45720b8f439ade6eab78b5ce210a9733c45d52c16649bd793c42e95221ead649640c821542129b33e4d7ac9c22b674c9810af1bd7373b38930238e8b5859fd50535114fa08378e8927a030f73ca4655b1c6de0a6b3733dd501964f446e88eadecb94a229e36c75c729258c8b585e28aa92a3d36d174ff563ab8b08b5d60a4b1dc9e97a3c1b46d14d38a70fe5bb38e2aa611134a0ba4645393d845a66a96d8f5c4966100d0f0a7582e8b8ab717fd1dca52736410561196aaf059ac6da9e0817b7333ad582e75b77492c71328a2d6125f672c912085d78579c6e32629d3cb269c1fd36692a34f8ca2ab62d4105da48e9237b168b95e2fd8b94b6bac170b4388811f8c264d8a60a2b8c0746d9bd4649606c64b462eb6f3aa782d85c68baf1b67a14af92e41a7ab821997794f8b435b98a1d6dc9716c97205579be5cb51eaca5fa4514f22a9cb2591244ea71a144708af29c5792f1234e69318a9f1693dce05e915e964bc746b72aa14f649e32eaa0ab6b974a2955ce3d93ff)))
(br 121
(br 115
(pk 7 21 0x195c59a0a27f7105d11ca22a15911cf2c427c0905073acf0238c7675631356922ffb69e62d1bfdf0eaddaf75b08c4aa1c61da777fb6d9b6497591be7c6cc2f385997ca55156bd6e6e63f2be159d893852f2c87f2220d4838f9454f076f3611dd6ecf4db35b6114eadc9e55fe52e7932cbcc556e6a38d2b3ca74d93cebff32f3897b10ad7854638f572b5f049f6a89)
(pk 9 31 0x1fe256f4ba1cd63bbbe08e7fa284a74f39e8149a943a91c7724b6c259da5e11c4f9d71027fc7f85cf94ff378256f578ca0bfe0638a903a5119454bb9c7e147d29ecec92f11bc6e32b8ade5a5bc377382b3b57cc747a94a76d80d0e6b77ceb4f06f145a9dda57de437672de4f57ee73394b2594cbfe9dab04fd6b7a595fa5c2562e3b92cceb75696f3fc9ec39415e3e638836539a811ccadccfaf22871b7358de388dc264b4b8cb08fdafab3731c66edb3093ff5056eb191f8655e8bb46f9acda45e64f75951bfdaf930f3b55765d52fd502fdc5af099ac5a3266edf92794a7e087573523b8924a53a4f13e3c45feaa389b3eae3116db505fb8a4709abe2d3cfbaede1c492db06daf676c2a2ce2c93dfed78bf1bc656f417590f8f127543aab31d1ecf2be9b559c6d4e2b224f06373ec871836f67794ab2df9437abca52e6933862e33e22ad3cabeff4b9a556cf6d0a1df71d995e37bac264b6bc7e66a9194782bffa4ca31f6f395))
(br 115
(br 155
(pk 8 24 0xca412195bb401056b3720a5146cc713b5f52d99e646ac829e57e5e41f71078ec47656a28abdc450857c907a42193f05377552f1ed7c21d7e749e7731dcaaf2432605cda110a4bf25329ddd5afabf0aa12ae799ed11c1b2790bc8c76d7541fc5a9b4dc9ef242bd8118e55223b5464a37c91ff72a0890491611cf3df1dd1b57c879953c91fcc1d5265e9059c7973cf24314ca1624f24f0e81c64a9e813d07592dc9c7292e4744573b4a01c9b0df9e492aef90fc671b58f44e2a86e2a30bda8cfd0aed2d1889cfd38f3d92434cec94acae325f5f64a7556e2b160238b0921992968f443f3e04a54ea5f21836998ee2d7bdced8ef8ee08e43f9a37722750e04e3724b9a2b2e40e59125cfb883029e4be5680fe4d1d28659b118752b2568d2f894f278d9ea7)
(pk 9 28 0x650d270b3d2f80eb70b7905ed9063244433d0f5552f1b62628866e599b06ed211089259f10e67a4196bfa5724212b6aca7c1745273099bb5729d348c8273ea52d04e374f8884bdd5f8a824b5363d67801dbce5c89e086a7a6db93f1a8d7d253b9c256d16f192f843634260085a21ff977b936d504e6fda67b5ef7128db95fa6bdc624b7169ef3825579264e12f5ceaf95a434a431c7fef76d5ca6c973d4eb5e00cbc9752b4bc98b883160b62e348631c273899941dabf73a5f70637cda05c6189e81cd9968ca2a11dc7409443ad780f5609b08aa2c9c138238bb91ce5ac232f3b4ab6d9fa48f9455b43a2608814eb3daf57eb933694582cc8b76cf342e22f12938e3db769cdb2b4a854697eccd441993362ff837511ef487ef384a63825b65cdf289a584d44ea52198bca5e442817d23f4506e1258b3e2d49b684a116bec9afe74f))
(br 145
(pk 0 0 0x0)
(br 94
(pk 4 7 0x1fe3af32916ae4e24f)
(br 185
(pk 4 10 0x52cae20ab971c25ce5aeacd61)
(br 125
(pk 7 26 0xbe6c716bbe16129d1149b17751aff9d7adce35e96bce739ffc2a66d79aa1c6f710b01a758b92c1b66b9dd5d7642a30a7a555b218169401edee70e92c2c7ab29b57e97ab69d38e79569ec3c3ab8adc3a22db1707f4dc25b45adb66a3ca87bd6a437)
(br 133
(pk 6 16 0x5be28cf51ea972dfce55ed0b4bdbbc9fa148b641704a825ac33d273aac88d5ce7e0b31d79ce82b232d785bacb55b)
(br 155
(pk 8 33 0x79c292076abef88b45c11cc3c6828c75e4f18d7c039f9047fc6164db09ac2c447a4f57dc760a47b11fb8e5a593cb12c8365a4f71c2d7be25b988dccd3c909aba42ec8de67410971acb9e5415707be055b8de921b8f4a8ceddfaff1a45057e9178e6726d095662fe73d3bb455bcb44711692956c98e101ce38938d3f74a7d3a55c6d7b1706f6e4f05cd616e3b61fd434655091bc9fe0f531cabb718f5f2a670ae7a91643ccdede3b8ac1592a2adc99abccecf719c6cf18ea2ea82bbe8faf9a8525bc6fabe386ee3ea351d10a7c86c553d2a71c859eef9dd8b847cff562999a6ec5c3a2679d27abf97d924319482e38b45f80eea5ccaf4993664622c57a9f224749752f7c73d1ecec52ca84a84bcd569ddb14a2d28922d81)
(pk 8 28 0x18b85bbe08e62b710cdd90deeabd0a01c5ab2ce795709ab8d2e2255c5358c92c879a7c813db26046af6dbc1bcf96f520d70b9d06ac144951d445ce163d019505094ef580bd5ceef94a756f529a9f8b7f5984d1f510f35b798c54b9a4b7c98062c67bcf0f1596f4ff388fd9abe651214ca650a3262126b71ade096b040a45af9a9f8259415d697095b6e3416d04911f9a5ce4b499658e9f3d015144b9ebfff3aade9e05896ad67852aa5eeaac857ab0f249493cd6e357e3f5bfa40ac35b2282b9c641b46cfd4099de657b254ab729d7995565be2bc948fd850e97592d))))))))))
(br 178
(pk 8 25 0x437781b9ecc66db6122b7cce338de7b4077924b6ca9e687a89542ad51e17e6d9486ea55113b7e432af533c934942e231ab29c83249a545e4962d218fc6451bfd1edaf75ea7b285ea7bcdfe24dc5ec060dd9fd4aa4916fafa95b6eb36659383724a077dea22a9c5082adbc8d2b5fa716a7fe53aa9e28a237b46ef4e842e35025a771752aa3c6f4ecd853b8990184b8c690f7fa8bd885365a22354840622873d94e5a7258b51e37bec9c0da799de5ae9f62af93d14a4292aeb3d7aca4f558f55fafcdbe7)
(br 190
(pk 8 30 0x58dd9a3cd5967b6bfa9883faff40163fb6b7ee179a946e30565515d9b8c766f765bab85e5129cd594360395d41cbc8fe733cf63d288e899e97a3d5d3d94ee179a82b4b944fd22e28b2e95e2ef151448f2d6d388e39ee29b2d7f7529c29cf5759588fbe73286c7a6aa5e430399da3c9ed78a3418f63d5dd7e67651bd13d9569ccbe2ef18d3c4c564bcf778af51e0d87bd4557794519aa6a7eb42f11752befaa146aebc55f89bd779c547ba4721abf0de53c5a85197bd355dcc62bb6d7b8d38b55d1468f4e80228bdaf462b2d38634f7cec0d9e977ce29f2996831578bbe0213a2a773ca7b37c9fcefb3518ad7acecb4e51ab)
(pk 9 27 0xcf272ac8465edcb8c955d5354af9c60dd45963d57f6dde038c9ae6e871c7da7e57d14e3db00b8841ed894270b192a9136eb6754a262da23fe614dc444e712bbb643f6d780ac4e16f3438bf40b8a5f0369e32779fabed7ab68aa70ca2eec8b82bc4836580d3af76d02dd89cdfae837ef029e8fbcf2a2ec2bd805ff57aed9e2a227b3aa94c7beb5636a13f05837aeebc0a2aff35889ed5d36e7cb87eb6d59682d5d4f29f9c2f47ae26581d171f24dd08e32e3f755f628dcf9ed7c992665b886ebb6bc5a9e779ec7eea4b0dde6ff57cd4df455ea9c9b915a3c1fcdb47d5d29af14f85d41458a657f1431c2f38cef3fd77ba96f8f2ac15ee32e327f91aa9e6e4b94e0124c1fd769715425291e2de7791eed061afca49e315b52285693159bb68024bfa88ae8aadcf9e214bd7405f38849e6e4dda9370fe1288ac13f90dc56f7eefe57e211c65d635d593779275d6d43))))))
(br 177
(br 97
(br 143
(pk 9 28 0xc8a96eb4cc19ff1659528bcf79d22a7524427e7fb484b1fffbae4c4f3fd0dfccb7a19457d22969f7048aea1ca281e113e5c61ff1975e91153d3a520da95844f42ce452719e6c9b1c8b5d3561d797a8ca5c11d364971ae56ee714baefe75f9872ab3f5331dd6e9779f48593c1216f35c98467acaf27ff9e629e9a51f9a2e4de5fb2fe9711759a2e78dcc370da6c9f8a8245f857a0b57917dd2fa52089339080c9e2e46f11fb0dca5849f6709418f3ec9652c52e35c48962fa433d170a3daed19acdf1101c6a14f8e6773a4c2c9e524e4173a7c06fb327499fa2ed53aacc8a5a39d2772973123f0f585a426ba06acd17c24fce9865d0455cffd9a2fd227f3facb24f0330aca5dd2f76b7f1981dffca5e6b756dc692dd384649ea501c4edb2ccdbd69f1fa3c5afb01e5859bad4b6c5a4f0d3af458fceb149fffccb4a75e59149e0627cff9)
(br 101
(pk 6 30 0x2781bf10962ebb35c640fca28f0a7c7e4f7d81bf2f7aea3c926bb5036725772c2ffc83053a2ffb5d5b225995adb0b3eb1b8c4eb933bbc3329)
(br 151
(pk 6 18 0x4b089cd986db63bbdcfa8424ce9d10bc48119a7576d9c79ffb4f37fe589a8124cbc9d3febaf7f37f16c6d423f52a9753a8f33b67ce39)
(br 139
(pk 8 24 0x1de12a75333155a7ba97f199fe9acb793fde53a29d9f327bc4e47a7ddff714b94eeb93eff27fec5b2aa4cb31e7149cfbef26b58de14b6419e534a6715e596d7316a356d77becaddfd5d13f2c4ef29f1bca5afa30b05ba7322e67459ed1b2c9a0feada5f82972085f39e53e59954d6ea9be82e749a6cd52e7e1effe422786664a4d5ae62212167633fe7e8494866cfaedfd334bc8a4c7e27f94b8472dde9f0beb0cbbd3ae301b53b59256e10f3ba762bccbfdc9649ffe27e7934eab7c0daab46eb0be9047cda3657965bed9e65ff4d85e1)
(pk 9 43 0x74dd90a9c4a6c317e22f15c560feda28dc684d1ef756de880e538c8651ee95eabad188dd924eef2fbc3fe065d9ff3bb0de51447adb85d3eaac3377b5ca45df507bbc99d87a3ead77a2ca3bfaf1c0cf9ff8fd5d3adda4a60bdd256a3ce6ed5b33ca7199dceb0cd151e67235e5de4bc95f63bd1e677937d2ea7235f6c95a23905e64be89df1480ba5ee3325bfebaab24e19d09f5de31c76bf995e817f9ffc69a014f0b3d26a571925023794b47e61af59965baa2938cfff25a055b756204d57ffbcc26ea453e577a5564971c96ad99df61989c3aa9ffe74c4a54bbb6113f114634799d2f795b9a425d3a5d3ee94553bd14cc8d21351bd5d65bed5b1fbcf46e76db8cc66c4263b91142fc9ca7c2e3656d966114f18e4d3e71b7cbfdcb9c112ccdf452abbd4e7e11670a54fd2fb797556dac2c83)))))
(br 92
(br 121
(pk 8 30 0x79155a8b3d709a2f3190f277c24f71ab7fedb22b5a1c11caca93eaf3849e5686ec5ceaa5e679a533c0e67a49d35f04b39d73e8f6d96669b7865ffce453f168ff074af37c37b7b173ff08d53bbc9ff4a2df95843779db9e8f6da1cd68a9d16851e48d6d13e105439ad8c7498c64d497f20399ec428d9ccff124a3c7e9ec227ce9d549d214023dbde73da229eac3f47b0f345335be1c4f5596b6cd6e22ac33bd75591ab7ca870df682ee90a37ac99ee21de28fc64db930938588a7314520c6f24948fdac53bc98d3cd705c24a47d4fa51ae1514f341a1d02615568c7e4f30c9ff8c9ca58ad1411c7ec2930dc539dc9e0dc87a0daf3a9a319e7094e96613695f6f03)
(br 82
(pk 2 1 0x1d4f)
(br 116
(pk 8 28 0x19e71c28a26d2b6cb2a720c396526d629d3c2c82640583eef7329335504d6554092c9ad7590b6d93aab2b5725782e4b35bcc293b84054da5136a745613f13564d6875ca049ed77ba48f407d255934960bb5cd662161bb6d146f13ab6e9d667c0b0ba9a6be714e160b99489c53e4ea78fd266aacb0ba9247a03eb1359e3553a0ccf018593d7297b2b9dd68ae9cd2974fa0926de328555adef7348fd84c565153e712d0cb4a9b3a76d353e579164c4d3d36ec93d5f98e3799c064b7563)
(br 125
(pk 6 25 0x3a5b445af4ee736cd85528fd3eb245932929c1dda20ae20dd3cd64fba7160b31273ff6c306e3abee90a3f3d4d5bc06eacf)
(br 101
(pk 1 0 0x61)
(br 115
(br 139
(pk 7 22 0xba218a144f4ecbbfe20cdfd739ebe6539c242b6cc9b73602f3c85e6b84b9c9cd63a7cf460536896939d3c4512a73662755849a52f27a9515e4b4db9338edbb2759aa4ca77132bad26dae716498de7e9f)
(pk 9 30 0x4994b14ff97502f6d3cd82f3cd3ae3505edb1bcd649c39e4c23aff6d99fe634e07a48774f127b67135a9cc233de7854f361aa1e284c936e0918dc78cf332614516c2d92a52d15453c998bfc555984aadb60421d4e970940737e4cd5c65982e528b1935bfd6eda2d113f0d62a0c63e70f49763a6c4e810e92f56c93a73d3a0b5ffce0fe16eb2ab09f4c54a8497af8876a5ef215ceda45d5593cda9be417b4693456d892d6458771582e9e7ae4e21d25ae9d3d1266b228738a9c93e318c5f4ee7610974a7d65c566f844f40bc6877d765d68d0e930eea717e2735db96e3eb5a1db61c4239dc7b3614f368a7e3fc25217b6851f87ea7649b62e040f50e63970485d4a147e7168c4e16c2640d8ca95e6e75bbfd3c11318f7a718f2eb0f7493b6b93d9d9ada3028b1f94e8305f8d52e0b98f4ee9485ecbada3571ae9af9be6b61318505d18c8b894a1d7d0844a62b237ce304d6888e7ddb18e4c82689390264afcd8f49e8d1217852498e0fe46bfc3af216ec82e4f0b7547eab2768a05b74f968a541c22774a742493ed8b6539aed53e6fe4d8b93e647e74ff8bf1d214a78124702f98a74a0c1d4f73aae5))
(pk 6 26 0x28741d4fa67d5368179b8db67d292b4af9c5244f61718474e8aa1dc26122d771ff9669982e0179c5b6afbfebcc929fca8700e2e8e24e2957cb34e9f893155b13c14b483)))))))
(br 178
(pk 8 24 0x83eaab19ba73447e378ae82e23b408dd2e4bbf8a50b2c06da156de3792f3c1627345e64b873afdb2cc4171f8852d7f2cede12da23cdfaeaa8aa2d0e6b1cff833539d537de5fdb47e872d3695d53b2db643b121df6db69c99a714efea1fa2f0bcef7df9887da5a36e58b41bb14b94e4ee27d8fcf44cd95d45acb29c4f5513fcb88f5fe4b0dcc8fb4b52bccaa971fb8d344065994e3d0cdd464b78be73a94e199064b452964d5b63)
(br 218
(br 139
(pk 8 30 0x3fd14bf8cd532cdb50297827e4a722c5edf9547e2d8ff71c5b2aab652e765ae8df265fdcecf127fcb8ff2384b7cea1c1219a2a94c5f67fdfde429c7794984f14a5025bd3cff3257514b42d872ac5b2e5fcfcf3c20265ae723c2a06ffb44f5382d9b2789bb1ae14d70554c5f93a7464df1c93dbf2abec7e2db297f8a2fe5a8a391233c2bef9ca7cb05a4eff71dd571a3b827f3755b3ae90c78260213b1c51bc517aa6396fcdaae8ee17ce73aa8b647fd854bb3de4a737d27de611f94e796977a3d145a0ad371)
(pk 9 29 0x1aee23f095f62df909d6df92ab85ee20315f9f260a12ff32bc9e5dea5637d8fc3184e18a419e9941ee5ff31df656bbcc8719319994933d5598c128377f98870b0cde61326d20cd5d1eab6419e58d3c13abb2636d572697053503cc71c8fffede25d8cc47ef449ef2cb7dadf1e5bc57c7aefaeb3c4e16147e635294e930cf9c36f7b0b66db27a289c4ade4ec8d1fbc8665a3cc231e3f42b9eba59b66539a95d632bb14ad2ba7acb0cd9e47cbc2c8b6fbf8636f05611fafe2d148cca738a113609dae269f98f4251c589aa6da56d8cf79e155ff82386b61c557c752bbd5d4385bc851c406d309050b8a30c9fd9b45b7fbcb4caa62fb198f063aeaacfb85e6fe5fdfe8447ceb49b5260b9a212909545b7d914d29762bfa784bdcc257fb0b170568bdb6f2ca970a323f292053d5616ea9c445bf8fcf55323d55b36fcb40a6d0b2d31f3825a627a3cb48ad46a7e2126340bce5ffecffaa59304c065197f2fe4fe4ca124f3ef9c5bfe316139cfdbf6fbb))
(pk 8 32 0x7db68d6664eaace3e64d9e4edd8fac5f6a56d2eefe392ede4f4935797f0a4b2ae13eda454699c389631b672eab29cabfe38afeae98fcc0572e634f0965534aa30e2ff27afec72f1e4d9157f4f3884aea845c2b15185366b36da665a72b55319e149e6fbaa3f972a8b6da391b8fd30b6cb88b9a89ca7698b6552786efb326d845dc5fe037547101f78b02fbd2e6aea9b6fe8413dfd14e27ea2f2d387e8f7fb6c165caa57fd56d14abfdda3c834239b78a547cb87ea76d8cbdc2dd51414aafb30dfc665751445a6f36d212d196a53e89d012938e786e4f29d1eab2fe757693eecbf8cc71659325f5d3abe2419855d2d16dde245fc0bb4df29529a8d7fd6f0cda6adcb8f526eaae8fdf616538d163e7)))))
(br 76
(pk 0 0 0x0)
(br 102
(br 182
(br 161
(pk 8 27 0xca5dae6b2aedc961add80c7acb778aa532ee75af79b1711248b742377b9b33e804b7194059622c5caf950aaeffdd53a1b8f76849b6545a477ba22388ac172bd8feeaba28101b2d563f4e87eb51c9061d161bcd8fe56dee1b03d5f1f98caf65ff9969709f12ec9c2a33059b7fed79ade7c7064a9ee5027ab165a25bbdd45198bc5ee3f20c271b99769b3ff2a9ff2e9b01b2c390e4afcc6beeaca036d8b70bd4ba974d9509c729201dd9ff5b3195633218f11e32bcf668787736ebe3725ff9aefa0b19ef0cbfe125782e4b146fb75d9dbccb36631c80c331eb3c1779da3d88b7b305d7f754064b6d2ec9c72f14279aadec7f5d)
(pk 9 34 0x3f5ae6386e3795ff63f11e2791f57f6af8b35752cc45d5d31c83198d6472df969345ef70677f004bfebc2780769b7eb73592c65f6598021395af79937ea7dd746e3fd33176f05d5dd8418fb8f56dee9ef15bc6e31b5eae8f9f694c53b5e49053355bf991e53833ae98ab6a502752be3379929adf3a7de5a949c03ef1e8456f358c9f75b18c0256c8b98babd80d9fe5d92c92536f0187eba07a95affb753ed5d78bd83700bbd0863165387c96ab0563f2906eed8fef145f9419639b966ba291cbb12ae8a70bff778f4f6a57bafeea00e78a7678ea2cd4ca7ed756d7f195298bdc6667f78f459ba90a3c4e7b0b1f906635d2dc4aacff1f92ede559f04c18fae55fc92ef18d0612ab3127fec84f6ff3516541ed536cc5b69b2e9546f0fa6c4ecfaea7c9e3f2bd1ea5559a994e988a80238dd8c8b2eb0f37d362735baa9d4fa6eef31351955a9c256f2197026bf8de21f5365b8dde2dcfb29dccfb34e8daec7ec323db67b32b1d9f73e5bc3b0dde2c27d78f52e5a071dbc26cb20d3c2254925a97efe1169a9d2629f281bdde78c7deae8f4639f9aed))
(br 204
(pk 6 30 0x1c4aaba52e8f8492d9652f5792f49c857609138dc17ed0e01c2c25224f9e847d7426dd55a6df8c966d994e9ba5c7ec22d80ac2ed)
(br 166
(pk 9 22 0x1ec2cf668a0dbefc9b3052291e9c8a333ca2de9a6d9aa312238f6adab65a7f69b31209eecb30ddaf5bbfc3347a28b3fd3a7b5dcbc5ded2956f168a52f54f9ec334f2284fd5e5f9292bffe4f8cc1c777b3169bbab2dc696f14f24e5db1c19cf9ed3c27bedaff2d797d7e22bec155b6760ddd924a519a104216ddf6547b16889e87da53e9cb309cf716f90ccf3c2ff30bdeb9d3beddcd2e02bd87eb63d22bee7ceac2111b906f127bfd0d74f27b857d90612d78f43356d3e42d40a056dfb6817b793a4ca8c7a0dffc3e1652112a4f1917617a897c9f08f24556bb151bc27df84adee9caf8a9487d2fb8c9e222716753226f164d2fb35bde4283e85334be8149888244c8304d6dc66d1655f5291095109f93da984f215fe2a4f1e9a8d36f676af84fd8b39fcf)
(br 184
(pk 5 21 0xadcfbd966278dd3b14df3093ba734888a8fd6e8f0b6d4b8b5af05)
(br 174
(pk 9 29 0x16f2dc0b825ff2a35dc535ede7b0e5e709bfd4b7f4e22cf8916e643733e5f6b9be7dd7cd67b4f1f73f4a25f3d866afa7c074cd028bf66f8a8b3a7876d185ed4e13fe64f65c53d917ab09aedb2794837fb421b9f9a53a727b8d4fb6abf6f22ab3e866b793d953fd48a848d09679be0add384ada5beba75552df8c2e6e14e44fb2e3fddfc27b191962b6ddf439f5c7e5f69f279e89e0dd4b150e4a69d1306ced5f05c253e4b4eb5db53733c894a5c2ca75bc9c5bccf4b26fd709064f719089da96f753f302f2bafb4bc45bba52905c8aee7e4126f22aa31f6dff4e265be3f9aac24bfb4a53f37f5f35c7e4f0566ad0bcabafcb8f3d743b6c72270b71a049ea73294fd44b8f6a77551d9575c92da3d4093d963789c2dc63f355b68ac719e2b5c74b14ebaeca379a89ccb5f2df6c56a9d2eae85cdce399deb8ab6d8671e94bb199ecdbfb78a109d1409fb2b69417150a3da29af8f5bf752129e7dc40e7fc3367b5fa845eccf7937ede193d4b89cd47f5b196e2270b452a30fa5c6425958455e66b8cd375747baf)
(pk 9 33 0x617e969ca2979aab1a12a95d4b76fd3e05d518dee2a53f43e2aab4f95192c15898928d49c252ec594e7d9b9ac493d5d31c5a8f7934824a372bbe6db07d6ef63d1516837248b5947ae2575d4e24e388b4371388f18545c51b62a711b9ec5a25d295bcd509875e11426dc37276b7889ae03b8d15c1857cb484adb9c6e586ee2871bc452d4b38d37c962287295bc6f55026dfa8aa2c0fe126927294f67c12d9a2f13bc92da82b0b5e32d36fd2f0fdb723ca50cc55db85cf664f676563c8f7b295bf5f96fb627b2cbcdf938136bc5556b765c7b66cf7f9be9b4feb99e7a366cf3d8f6dc8fd73f53f5d2943ecacb07d29856ad016bb7e979c8903913fe4fed98e9790bcb557c8a0b6aedc24aad3355da5ec20ad7b7e7d1934a8f4ff6228f7fe0b93f3c7205db38e5a1153985c4cf51529163cdfdb8a8c58ab3e29742adcc90bced1c665c22a599c4fd35b555ba70945ad7a3cfaae89792f37cbfd24a2a3dc232ae89029696627daaf93ced3a4472b484d32e3f))))))
(br 158
(pk 7 22 0x1b7fda71e198b67d4cc96c365a5c7ecf778a9662ce7c3f56c2dff9483193a9947e2cd53bd4ca722371f9d87ed60bc332f544f4795329132e78cc2acf32195981eff0a780a6b2de2da372b75d)
(br 164
(pk 8 29 0x4eb5d9af33d9fa9f65592ad734a1f8c916d87e9a130ce58c3d1a1289e5fd1a4146dfd36ada6349baa337ccb1b34966de269091134c89a2c5cb5888cb118aca584da69a4a58fab5d8d3a36f6269f8ad4072cca5cc2e74b4278d69f09bcdae6909c5b3587dc82b02b3227a5968ffbc8f5c93c4f3f2fe4e7b596581801e559529093a5f0b7bd051b65a0c425589ac4d221ef271a74be3f47ebc1f8b2a16f736f412de644e4f13c88e4264bcf17f478fc83006ad9e12b2bb77ae53a4b0b01a7eba2959e52324f6d8b5fc5a0baeb2eb60379407c7aba5d96f8f5759e134f8a9367f1954473daba1ba7d69c8f6a816136f6aa3b0062ce4519067984d294b5bff)
(pk 9 28 0x82038b47777934929771a940612f8b15ea0b7b235c6210ac4244e3b7bfc2ca122d99addedfdc845afe9c0a6b716626b7842f4be4b970c7ab8cf68da6d6f4b89cabb9823526ae4456f139f8cc6b8d4f09989ac6f4cc7eeaa95fe27da2df573f7f13c9a6a2dca0269ab785a948789efe647f96a0cffad88497c5b8d056efb6dc67b278fceadf34b46622232358fd3472a72feefaea4d9e087f51c8b0913a7526ff1924c542bd6def73691e9e0db25ee9d166ff54cc7275272dfd39b6ff765bdb5242127a664b1174e9303c423364a6cdfb7dc8cb772e0a5dea33b78c84cf89d3afa2f13123536971399276fe9f5393f960a7ff335d09f4f37d26a74d7799e5df54cc3284269320cc960dded794e4913d34bbb92de96d4788dc19dbec93e22e272794b170cc45fe4d49a75af4d8c885a8ea23767d004924b2909b7b252e3aa86cbd99572c93f52e5ff6a02cb594f8b37f4d4d826544eef2deb))))))))))),
(br 145
(br 155
(br 121
(pk 9 32 0x13dadcf1d53c751ef12b47202bc91cbc4cf0271a7d2eb2696bef46a95dd93785472489fd3fb1074d77de27b4f466fa56513533e78de696fd2eef89c92c34cc86c2c63285660c2e99d04df7795e4923374aea3bbc9239617dfa23bd3c9f68f4ddf3b8ae71bbcc695889f5a6bb6577c923906bed6e99b08de3be7f9936d2510d8da218c4c3865ac3c57a39d312bb61a04924175976171192bd1b5a6913d9d6e68e78474715fd1073967c0c8904919a6ce6389dd69e66b493ff65cf74f1c20f26e6318caed69a4c50207a472b65c9bb3af4431beffb94d6c0a364393c15b3b4c4f5719cc6445ea7b112f9dd02d1b69addeea0d19f117a7791f74a38ba33a47595ea08e4df3188d024f4bf7c46b8d0474f9a83486f37d988ca05d42e8c17b294c6a5f31502f4fcf523e834bbea1923e913da63295b08341b46c92397d99c67632b5af7895eb74fb77c863614be39d311949a6f11bf3e69f530fdf78efd3e38ceaf3bc434fe9b8d241ad4a4de93702144d4a48fa46933868dc6a89e03d9292ebba29569a3633775e3918d36ce6e99c0e0694ab9d4c2d72b19cc667c1bb7b)
(br 156
(br 171
(pk 5 19 0xf6edd6790e7c9daa6e9c99acda65eb3d44c7356ccf70d6484d7697)
(br 158
(pk 8 21 0x6ec5ea7bc7e4dce63bfe69e6fb4c4fbb35dc7d4e3ae9de978d99ebbca7794d1c69dbab8ef1fa784d475d9a95c6f71d1b5bb0bbe3e7065db83e31bcc1bbe39b8e71ab8469d9ab6652822c977b09ea5766f953d3099ecfac903cd2232de0924dda3b0dbfd18cf237dd92838efdd699be52efb66d1aba41d94f6c737e6ff3d5d00497822334b8c233f4f9c7d333d7313fdcbd7b87edcc71ec36234a60423073da2cd39f611f8fd4308e5cdad7741d06cd7dd13daddf9)
(pk 9 28 0x35468b483f6909a6eea7bb7313765c838c4279fb48f9eea8d65d39eed4cf2f47ddea23afb9a4774ba3434eea1c581f6bdb9ecd574e8bcd47eb1d9a42de6720e6ba9d81a2ba946c84455dca07ca7c988d7f79fbcd959e27a19dfb310f7e6bcbb67f51f8591a447b6d1f83fa643235f43f971af7d657bc5e0bf4f35e7e7ebcc734dcdf0bf7b1bd0fc62ddaff70d1d58b7e0d4ba3652037bf0c291305c734be8cc93f510ea9f9f4a7dde56e5146cf6d34bab9af5dd1cf7111a2266ad30592812788b4645ec4262c92d70de1343b8f5e8d917e19be7e89e697b2bcf7079dea4838d24fe1d21b3473f2ef93cae234afee3d8e7c182faa1cf0c0f77953523e77f98af3bfde8e77a8816ae3f75cdf7990709827dea39490c9d9ed082cdd754fd2bc174cdd5c7468176231511cc4f522358377dae6190b74772bc1777a767b97321345e43a82866ef9969d23e78260ef9ed709b499fde4361992a209a12d39e64720f2e0a55ccf46fbe523)))
(br 119
(pk 7 21 0x2dd884cd6274cc173252f84f09bf6318c823eb21329b70d7e4c1ea3498c581a06e4ee84683b4cf9589fd7b1798fec06dbf485747e0b0c1b48e6a93711a56537add9f18d2b7db8cfba647becfa6eb1dd9f6276b75eb571a361646b5e0d9a5d27278b3f9)
(br 106
(br 171
(pk 6 19 0x77de8b4c9d9f439cfb3d054458ac7317fee29b732458f81baf3dd055c09c1d6a5df614746971475e430b2314481dafbbb35ace68c59cf93b6cda697dd)
(br 176
(pk 8 27 0x8dd2f447e97cc9825695e436d234c6b74b9aed6dd46c17af18c2e4f98c46e3ba45fa361f4fe6d160b9092f9bde0fb3c1f53df1bad135c8e1c1d823cf6bc9d8849755f9efba67f49ba1b338a5bac619c8d9a27698e5ee95baeb53c2ce0a563fac6ddbb309048cd7633be5c2789b06d984f972131d30b0f7688feb44222d743748dc3447c2c467beb482d20b0dbc417af26cc7ba7326ee93dc8cd211a935ad7a7b693f945b486973f51b11826fd8cdba66757)
(pk 9 27 0x63ef2337d0d3f8748d4dc6ddd3bc8c4c43579932b1f8de18d0c463f46d8785d4fe46a5d5cdd6b026c7bf3bedc9f05ca262379ac2dd3973138e47e3f74db52b4268f5e0591b6e108662c246e356edfb6a5627b210cd637e90d3ba16e90d0265734b6b091eb44f88c4e22468b38c4d6e09e8c7e493eb66dfba423d69df84fb57846dd28868139b970bad79ccdb766ccd6b4d482eeadf989efdf0ba8104ca53c5284d66134b66e34398c074bb4c8a6608f6a1c9e863a89973574d51cbdd6ed6985ad1f88dc1ed2bf3c0fe791a11ebde27308c1ba2faefd95d2cc1f61a99f068726bc469e1d5d98ce3a363710cfbec1bb34a20d15f9e0ba1dc61dae826736f9ae291b81baf61b5a1bfaa623ed309ca7c40e8d8c1bf11eec2358c88b08db423697559a873f52e38e3ec629b727fd690e851b28ab88d8688caed7294fa5db37dcde09de68945a35b95caf37d3f9f43a5986e976fc998c62c4468e79ad0b218fc4e2668cc662a277b7c0735cd131347adea66f19f657750b46c7e5284db3716ed69f7dcd54ba3d921b04177a09c37a4bf)))
(pk 9 30 0x6d30699bdcc071f8a33e81699df689ac2df6173685fee81e947873f13bead1a211e8c8164ab86ed708c6af3f7efca1de8c92e0c3ecd5eb255a1bda461f7ceb9e46b1846267eeae32eab830cf79de3715c46d263163bc5b74e0de69ed189df6da158d4e432351341248fc4ee0c6f2bda375227bba5f49f193ebbed6619def713dae79efae3796eae64b587e3706f02a20c8f886376680fdd6b594457be208d162b9935bbc7c159dea27d328dd6457e941d35241049c925cfa9e1656f7bdd86dad6b2a933e7dae778ddba4fdea11d4d435c9ef4d924854a0e77bdce9cf0bae8857a5ba4d1c059de646ad7ba51046d7e62ba0e6ea78d75a1979bbee2b0bad71395a426b7a2ea9b2569e3e5feb2bceba4f9a9c823f3a3a90dd9c2b4cea9a0908e5921ba8ed71ae69070fc2d2444fabd1a35d6b5954b1ccf3bfad1164aba816520e670b82bb50465699e5d2fb741be68c9847f6e0acaeae867f3512ddf5afde64a561be52075aa5c639c39ad33dabecefa1bb03b2787c659288b8c1f571cc770cf7c57ae82f1b)))))
(br 139
(br 158
(br 121
(pk 8 24 0x80817656b82fe267796180fa85fa1ccec35dbc939b598d29bddf8de690a29f540b0c770566f8da74fb584f338db37e7aa08d14fbe7c56b505660c77133cc51bff3d20995f46791b9f546cd50502ca46290d725e660df6694f89d3c77dd1acb92c7994bab66df826ed3361358984a82f44061bd5c133b9837d9e65c890482da6b7498e3b9de9a74c26ef3bdfd19d2c6f2eda9d67d0ec31af75a3e7)
(pk 9 33 0x6a6b799f5b605315cdf032364db6e9f9236d74dedcef6b33b77a9c6464be4125d5dc7a641079f9a66f93dc681d1832ffe99a4174fe4f032480ee361b74ce6b43910aef3a7148a82f35bb2b6c0fbb0563580c226f8af2f82991acba68a05767d8264f53cc39b59c58e310e2ca5b45fa793714d66fc9cc182f46c2971bc47c89816a98137b90758d6a7dc9291faa9efc13d1a5f5b9aedbff34e043f39f92a66f7981f7a366d7a4033a8b6d4be43e8ceafe9ded136b1c3f8d8cbbd5b76e351fffb0c57dd099ac17760ac0a6ff227d33f3803c7733efc0705c6f57614cd6e75e343b6b4958bb5c17408fa5b4f8a6f407bf2cc4dabe8cf16b8f889b41e125efd9248771b6e537ed74c69f538dbed1cdc1fa7bbe0ba1dc69b88d872e1ae9a082ee16bb0627b5ca477dd0a40dac1f35c9e78a021d0934c7d6f36aec333b8ecfeb0f47817f75e924d7143278d3d2ed19c645336135898f16fe28b6f37da66a99a46f6cc469735a0adc262743f79d5a334c899ceb6e0bb0dbada7f4c7099af9c6bdea6c0fbbad8399ae2206f7361e0edb667163f28ba2adcfd6540bfd1b56cea23bf0fd065cf226f362e3a40f9c0f4b))
(br 164
(pk 9 26 0x5393a687258cd753e166aa5cad27c0c9edd1a89daa6d3f20ad635e2aede95d60c399fc78abe522cdcd3bb001eee9dd9a75b411c707f78a3479497b3eef9898fe3e07f25bacb1ab7e0f27bbd5c5eeed74778b39125eff875bb0fe57192958d3fcaf5d1fb2edd77abf05616bd4dd085791c0df93ccdceba8c5f8ae6f3fd2d940634e6e29e4e4cb1741adf9de6469a95dbb9825760f2b6ef4dc72bd4263b3887655257adb080c45af40514fd61e0addf03d9d8751e84923472dfe3cc3f78ca6e01b690d3e7253caeea220080c24582d2c8ccec69db97a86ea802d7dd648645bbe8f2f7c4ca8504730f8ad8fc91c88a61d6e12d79885e5087972d5c4212651f3557b3f86b93de199b976bd32a9ff2ddd57faf4d2ad9487de272088fe08c8598af4d24b2335cad8b77cef3559a39924c76ebbe39877f92eba3beb61f57ecb77c960315f298ebb4dc466ede9769e253ff67e7)
(br 182
(pk 7 27 0x3253dd29f33deca46096a37b4db64ff763938cfcdd0f89db6f36732c895d2f8e6b76b8d19faedae6299c13bd0c0fe09d5a81b74a5c667163bc3e46e90d3aff833af05d0ed70b293506bfc469674d755b)
(br 154
(pk 8 27 0x196191447cd52b53fde6f8644a3c6fc0fddb6692ece4aae30cc578862ea7ba189ed28110ecb4357b5c87d18ee750f8e627e3058c819a37528a92317e2bda88b8662b6634a19ad159287c8c16a4df4fba88bb66bfd138e5762fca2aa219fa873135d32ef7fe46f1de23328be6705e436fd2e62ceda3698e5617b663784bcc1a8a9603f50d1b4781eefa07261c8cd45fadde269096980d5c635d)
(br 153
(pk 8 25 0x15ddf789faf7288265c073109a36e36aea3f02db4ffc99c3f692580664836422878711094df0f80e3f05cb3348482d3c5711a87139be12f96501c653783a335c9e9654c575134cb8df3b9921beae06399a78c21d095d838d9e59c01fbf2c68e1d330946d2e65a892cd44f22f3132302c49b42db6d72beebbe815743eef78a1c4e5579614b90e9835f765166b46d86dd338c8898bc47eae85d25af434e37939)
(pk 9 31 0x1d3a9a36faba5dfe3920f782b3063797a83a6bb00cafe4d3469de4e3282163bb8d3060382e37bbdb5e2ae2b819ac00d5d9bef371bf2e01f749742ff327c80d81dd9936412a237f2cdfe982ef4721121436a75130ef033063f826ad682b1837b836cd1ddb6599af94b82ef4737f8c1ee86bef370dff74bed0d70ece77a6e6477b5cc735e8d2ec95eb74ce0f0983b8994e5918247e806dabd01edcd1b3f56e2486d41a053230ba77b39443f42ff0173e60c9d9be577b9a78cc922daae99fc8ae60cbd4f2a835bf16db4d425a639338dba69fcb375ac57ae9a32135b5fbc6bf9592a9a848b08abad2751101cc5a30ba4699cdfbbad8d40af4cbf0c5becb4b37e629f3207cf26fe5b5d3dfe4b195d8e55d77adc2ef2dc6ef17e9e1f0b35bfdb304b506f57989c5))))))
(br 123
(br 106
(pk 9 31 0x2583e25b1f06d9b7e9f168d95b523b826aa0b82318ea5c270d38cfc17d2d695ed7817bad37d9ac963f6cd05d2812484faf0e8d55e6bdf61c0dbee563589cd12a9aa88eb2321a083bd2d7a56c474fb990d7c3918fc43ebfa44ffb1fa647d5169936379a22717e7d71da5f4121dd26a7d436cdbf1fa5d2b0bac66b9ae1f7dc5d3fa2de2ffc2ae4adc6722902682ad91ac6aba6a59b684ecfa821d4feb4bc7e1184dbe3b973698e4ad6905caca211b4b58d3590dbf1f1fbecdcd2ef45a65ccc706d5d6d04cbd169590c7efb57774dd3b95a1d5bb1b091089542bc23c68bf294f1f192f19f9d66397140bc8948bf1bf4611f4bbe110b83a771fa65ad5bb0e786209f3ff644b32a9f5b496d26ae9236345c8e48c94f077ae13c8cb845882d54c95681bef84b56c260d694b8d39f54992ae6ec79259e09ff847f1fd7d09a09a2d249357d8f81f17d20b9fc8cc9f13584613c26d1a52ef78cc190fa34cdb35b9ad9eff31292498435d2dfb4d5b4bc3af12aa7cd544db867dcac6e8b4bbec7ecfa0a5e1160d3611c36d1663a6a0b95b665b88f092b5708efd8cc2229f397b)
(pk 8 35 0x3eff09addb4d212bedcf2b2359282e4922b282231f98c2cc51b35bc585b611aeb5ee918e1c31ee92592f6e32b8c611408455ddf1dd646422d49bdb7387e32af79e78448c638707f8e49077bcef6993c9ccf31bd85711fb88bfda6bd6dc79ef1b31c326f42c8d9e11f32a95a3f4383b6d8c6ae91cff8f1931c770584e3bee3dd5fbf742282e75974a1db67b391fe7ba92b9ed365559dd778e6ba7ba6c92ef4af0f58dd7bab84473abb6d1b71c1e395b8f9ad364b4ac6eab8893c23ee274111b0c7e393203f0924dd11520fde9b62cf75b))
(br 119
(br 121
(br 163
(pk 7 24 0x6a555bbfcce5721f5e69cb945d642620cbbaacbac88f3bf45ed309b0633954aec5e66bde3ba45f146a232b31111252ff1a77a25761bc413e66ecacaf6bc95d9306f2274bed1a96cc96b1c57ae2ae7bca5cad7fb6a6eeabec6ace1a6186797ccf13dd19d9e4931f2ea5518c515609186befda2eeaf94adfe673ff0ca4465719f87e6f163)
(br 103
(pk 6 16 0x1c6bb4ade651717e8272f17398d2e4b28bb46034ac12e74af0c4f61919e47d5788d9c88ce1ae918dcebbeb)
(br 153
(pk 7 24 0x47ba78b3a36440967d3355ba095dd21195844345eb3f0644d46d392929bb6353a251712559714caeb77b9a660d74c51ac5e03bbe03a06d34dffd27bd177c1708c5335be24a2fd2b5bba472f1f211f3)
(pk 9 33 0x1772b77d9d3f925aeb73ed8bbaef4d656837756ed76d8e52e11b3b691a55355d9489dce5ea7f3e8e5f613dd7baef8e73cfbbb2ef6cdde714cafab1412ecea46c687149aab9b652af33c02991b5becaf29dd5bb9d05b6271c9af983748df6d9c562dfb69a8e5d513bade8a5d1795ebb33929a568263f21afb6fb4b5b84b9d8b9f635bb6703a9e9218bc54bc333c3435f50eb0c1a8a9f958e4eb33eef346784a3eec46791d6304877c4bd18c7da7cc668eda36960df91cbc40f0956986f2aa758d3b24d4fad34bbedb4c66973a088dafe65279571920b80e6f8c5f25a2e0d955b62b4dd4e7098da7bc52e9f39cd18eb195b5245673c8684a325e354fec536e5cce35799238a69e24c90d2e69f959d64f88f8c9f24ab722ed6cd2ed1955ce999a2f87aec754f75b6b1915a986f39585ce2abe37b698c94f8e31a49921a3506b381a253afde79155f748915c6494da7f4103dae51717ee70e3c9628cfdd7937727acd483f62bc978b9c77633e92b5caa71aa2e37c03ffd293562e2360cfb999a32ab9dc69f6b374c637954d4d68d22235f61a2cd5d2e06e9))))
(br 106
(br 158
(pk 8 33 0x16b743a5696dfaba4ad5ddf9d6098ed99a42d3358d69a3cd4dfa484e464f6d9a329f14ad9e966e6da450fe188f1ff44da9fdf6d1db913fe8366aff1467f5f6db46ccf7612f4668c5a66d361a7df6b77882c454a368a6bba2b4176e878752bb3fa330654c58178f37f6353322116fa36752fda6ea9666a95bec740bdd0f99db35708d3e6b5d8bf2cc173575b7eb7416990f97057b51a8faccdcc45f643ed2978993baae9772b0b1a9199f09d42c238257a7c23f66a10fa32299c52ed1a520baeb66db0777e8d81797cd)
(br 102
(pk 5 16 0x63ae1f35efacf2e6d322d7494d2b78aff56e442c6b84aebb)
(pk 9 35 0xaef5f5059e16203ff575ca4aa9b35e8994941dead1a5f9ed3599fd3edd9862f4388bf46c37893b235d39832ab7e6a5f95c631b373184e59a60d0e57b7f5d3093811bfd5755fb1fb2ef5e08fdf18c2aeb8faf553f04237a6b129859add57dc512c62e36aa2614392c45b5d61a18b46e36d95e6b4ccfea36d79ac12b94aba8bdf73720bec6b8be5c626a0f95ddd3fea5835d645925bb5b6aedaf3e955a452572cc1706dc66be1c074ccaf45383192a79a3438195c0ddb00d5a0ace0d24d114534ec4946bfc891b578de6bc5ef5954268297c6f347253e6a8f8449dfd9d68791b6ba66a4036b13e462b483a23fee90b0c3e808448db83dd0baea1f1f55d9bd6998d3f68246a7f6207d88c592998de82dacd7d8348e7857c90f948dead95e8d9fa8a4b67f5412dc699ebdfec3220ed1784a6bc0e718f9a39f1048b061a910d21e56c229699b122a344bcf295100ba5803697583b06c9ec3ffacd01f5e97d5b21eeab3d1794becc65c9704c2886b5e4b3d376d2a989af83848c22211cd75d5b4d6dd2b95b2b09db10eb929fd37eb4cdb36bc1aaa45f7675db9d64e2fcfd4f8aaa23795e28a5b4c16d411a5b5992629f2ab3d14d2d7cadbfe9)))
(br 118
(pk 8 29 0x2780c43d88751bea1f2b47739d444e874b9a5641624030c50434edb9fd61c87f0ea1c27a9a52eb2998b67fd6a44fa8f08b6b3845ac3b867d180c89b5d63b9277e35c77adb5a09bf116a750bcd3463a67a1e8f4bb186771d6fcc18f3bbe67de9f43a87ea8d9cfa316cd66779a5d65082225bf57d3f909b9babf603dba6b80da6d5d485f61c8925d9d64c4fb840e48845a8461c5fbbe0bb68187384fa972108f39ac0f5bebc6773bedd49e1f18dacac8bd239cc307adf67dff)
(br 141
(pk 0 0 0x0)
(br 86
(pk 6 30 0x188bf1f71b6c6f62e3ba36c905c94d9a492ba457ff56485b17227fe129eb3495e8f1395a12d7bc5f6673fc0cd687)
(br 81
(pk 7 33 0x4509b9cc697338a32e66a75a7eeb3b31c1b4bc6e8fa966b6c8489165f19f5d3f8bd2921146808b6ceceb5d2201fda6de8addd28a9ff24f3079cfc700fbe7d24a3c8a3fc7c8b34176bd0fe275add2e80b3b03d1e493ebc5a612a3a7f74bed89d6ae3c7fd4782c3)
(pk 9 37 0x125671b9fd88dd37aff089f792e775318a45955ae6bce7c5c77674c536929098e0db0c0f19f5c074fe441d88a14cc60da8ac3ad1b5d5e97db5df37ea4878631f456b4b2ba1714b0fa40c7ef984bfb0bb700d47876681299ab0fc9237a9b076db14f99f42e9e61b6682e31c398e9fdae31869bd07d8c885d31c1b297a2afc1db346b8f90abcad05d0e9fcfa3aefa8fd6338ee6ddb4bc8d596190a7f7f8cf6e99abf799541dbac00f0de652d40f33abf6babbbb840305b0b5fad5c18d85c6daba29f4b9abd11195e61423e060b9aaf35bbad0e63b35ae6b25a4704e3e552583ff6e33e82e2343adcaf47821a8fa7fb11fcd9ad7616d93e4b1d2aa09145e31b743a9790b349edb1627b48d20f2d38b72228c2e4777c07d79e31bfd9a6494b5f763c7fd1f79806dd13954fb851ec90883c3fd924487b0f5a7f413250bcc2474a3c398e11527fb59bbe2fb493ed2b4db688dd2825751c6eb8e69c90ba829fd17b5dcea3f5b1)))))))
(br 163
(br 107
(pk 9 30 0x293e81ef137d94ca2c8bfaa8f16f94fd789834dcc4a2f3276d68ee2db6bc89dd6daf2b62181bcba9482e3f139adda01dfe889445122b6a148b791ddaf19306fbee0ffd8c933b7c64fd87c86cf77c97d2b6bb568dfe157ab8320ed190d2b16a3a933cdf8b2aa5dfed190c0c0bdaea0394488cf0b8623c3b55feb8e5b9afd8b69b219dde8817efb5c1b5b12324c82eff4ddee1583e09cadd28bade484c1bfdb415a6f64191561c6fc16b4ce56f743215e8c0ac6588c9dd6b4cfe4824be378188a1c8d0916793101bfda904d414de697dad0933ab6dd678de0ac3437bc8c96f86fc3f923746d6ebcf21f33c4b5d2fbfe5c82f2adb5bb437d8e5843ac9540f47eed6c3a82d7b5a0ba5dfe1f07d07107cb3dfc9ee2e6e4632c06676b55d65219d487b4ba39e219382b36913463e41cd6ff9f6c95a741126a90a5de41feb16f4cd187ee34ee9b2181e3edb0473395ddd3069bbd166bad6de62714c395bef10fee1f6a37c2e357beb8d1a9218b1aa0e65ff04792ae99c523fe40794b3c0c6f8a65cddcfcb00c4e41dde3575fb9a20fd6ccef225c31aa3e8de8ba9945b699de5fea4ad6b82ef343b2c5d63)
(pk 7 25 0x25c97126551e090c0d5d3384c0321d490d8c3279b387c851acf18d05c69ad25e08984976dd7971a13cb3740cdb076ede6ae99d7a840d4ac59110fce7a1c1a63836efbc4a2e9582c0ca53766b75de7929276fb69b76ba68d4419db5dde886cf296304b3826c99e4601e5f5))
(br 171
(br 103
(br 154
(pk 6 25 0x9f094878b663b2c9ff26b4399e1709297896f5dea68e2bbd2e46c0cd68763b9e48cae6d93e04f2408e9cf7637858247d6e0ec866dd74774b23623f3)
(br 157
(pk 8 23 0x2933909ab3475cffba42f21e2955087abbce5d3b253aabaec6ea92193c96392ee7f1573c3e65abf9c1587252546f2fa3cf567b2c2af51d2f5cecd408e496cf33b5aa4fa75bb02993d1a67b9c49ce4fc94dd57512edcf2e79093b8afe67389879deb0cfadacbcf73826d514d74dd6395d8d8e752ae5eb3d1b4225abace73dd8ca24129ef3ca517e88bb2cc7338d4928a2d50947ef59f5b51b10ccfcbe735bc4e4e7574ae87576439f2e3ad74b32b99fc910b)
(pk 9 39 0x6ffd82ecd6cc253928b955e22da7c480eda45d18cf8b9657a0a04147479e5173ef521834cf973ed0a366787f9c1d8a7755d3efbc2f57608e9b4401e771a9fd371cfd97705de517ba7dd40c67bef2c8c328e41dbc5ded1e767a2b699cb300e7dee7d2884cfc68dbf37ecf1f076679f6cc171f80d760d2194a5d07c8e7034b88d02ea1f4fbc944ceae0398206db5e95321e9add17edde7d89ba74dccef71ce0625d5e4a2234fc3851d19ab7e1aefda3f709aec862ba44227d7b87fb6e0991954cb86174853fbbe1f2bc7200caa1305d0dd9d596914caadbcf77a1cb76bce10f2a05155c2343cbf58575bfceb77bbca7dd6d6995a99d9e822c167ad347d67de6036cc1a97415d86a3fce73a8b8078b8a2bc5f2cfb163bf9d49161c11825cd373552e670fb5a51794f88c3aae8d)))
(pk 9 30 0x1092b6ad188c9f6792bd3210ee46f21712b05623312afbb257068165a36f29e114ad0e7b91b2caad5369af7c6a2308d0af3c1fd3c90461be468622b7756508e6fefd6652348483bc90c45d72e4cc9c8a79230838967d7846eb6d16aa0feacb2355b6b5d3966674f90f27d449f521184e78df8d95b9ba56d98ab6e2353305f7e2d8d7b3e9855eb2735f2e0dea9b4ce7e04e462d82ea27bb5574b71216c1a9f09d68fc7d77cb9ee23eaf483ff78210f922a856d9a5c6b3714e59881774d9c97cf148b126a90bcfd89f07c889c5f837adf6826a33b2b748d40889ac38eb1fda027efbf4cc4d7b2f891e1fe901c34e0fa1f5b14815a34df3c61cdbdeefcacfb3ec7c17439d64611f4b5e650311970df556d3eb11dd5706627f4a2676b5ee77b17706d1ebc44fcd7f502efb13ba8239488b2905af4f8d89fdd13fc4f1ef2aaddad0a3d78adfdf7d05a3119d7accaebcf74e592e46d6e3e551f80d07e7))
(br 102
(pk 3 5 0x294ade553219dfad)
(br 156
(pk 9 32 0xd3a345fb11ca2e6882e5982b4db68fc3a236dc59efc9f876cd14236a9590c6ac463c63250f17eefb86246b708e09aad719bef0e235c1836689072921eef276e34cd3e3f7fb5da6b743a568adf8eabad21be4eda4c45fa1c86e9db32ccf782d36fcd47e0d2708c880693fb9af484bed723693fc7d179f5b4d79fa568ab708d8bcd5bf6d5ba7cb9a6e6be0f538c8aba9ffc83794bacd9aa2a5f51d0232cfb69a83c9f7b8f853bbc70ba719c76f9e7181b664dc1631bab734888b7a9888026a98ecd20ae7cd7ddaf32b7724f742c7f7fd3243597c45b4ee079498c87b747c9f20e5296fe4707ca33743fa64beeac4dd51d0228dd2f7ff18d07e707443addafee1d3559395a6628f779efe4f73540f6787fa3eae8e76787d4a3c0f6487774e74f98a11de2b746a4cb0e3491a9fd9e43c0c436a886846901f18df310fb5ec7f3579c8c9f6a34914555)
(pk 8 27 0x2191bdc8d4bee9d37756ccc47e0d6fdb4b9addad0a38691b5dd5b5fecf20ed9b7e01b2cf988fd6e09fb6a1ad432335e91ee5527659b66dfac9aa69311bd6e3f6a5f993ce07edda313bddad276436d1111a90d3ba34b501b46e765631936ee0c9d8fcaad1a2b8c86d6b5e350903594f969d373574c03f7030d51dde6a3b9a7ca8e4ec8d356fbfcd7a0e127be52321b8e0ba5fb3ccaa4d1ecc4956e20e87556fcc4873f1b303226bdad6bbfd6e41dc717e6246f3c1102e9f32b)))))))))
(br 120
(br 139
(br 141
(pk 8 30 0xfb2f74db40724a28fbc913ba47f0eb3b1905e15e94417b4cd5242f7338e47cebe275613ab3a29457be457452d9c6871133bdca21a119f817e51e9b81e1237834a47f3e452bf784cef3d009432075cc1b171f5e21bded18fc7df20ecf336778473cab9eed56fd5f5eed1ff7756d38bf65409fad98de3916dbf047249a2d779db15d94f4dbfb21339e7a82e14e3b6d5f09924659a3f43859e42e9cddf78a7d88d72b8739aaf8b61697c176536858e668b5c256dbde3c288c3df6c131ca249dd369eaf43d674fbbe377dd8814fc5285d49e1f59e733422dd8f2d)
(br 151
(pk 7 25 0x7dd9f212bdc1ae3827bc1fbd03c6f6bc9fd3098dd798f0a7d99209f807898a7947a13bcad6ea47055e8be18d95ed7c258be22b703b9448c95504461a52f3114dcb31fb05a8c82d16fcd2174d6378144c233f195ea7fdcf74f04fd93fa7fe3c7fdee7a116de2bc776bbddd398a36143de382fa914449dcc00e46c7d187c9fd3ff0b1cb75e5929b67)
(br 161
(br 106
(pk 8 31 0xd19afee56c1148b20b0651438fc96ea5dc83c7b51b6fc2f846c4d534daee34384caadf88cad3aa582e23fb117e23024e82d84c74bc82c18fafd06ca23f25ba9776ff69aa6246d084705f2d907ec6691e4af4236bb3992f7211dfa5050c02f0ba9fcc706c3a8db5cc1b66d19883b2aa29081b338759a6968bb8ed1b236fcd52485f5e82f96c11fbee8cff633a1ffe1a22fb4d85fe23649a2fee7bf485ed9d261237d8dec470be61ff573fdf6238f)
(br 91
(pk 8 30 0x1ce6e9241da033a74b365eced7aaf9bbb638ef8ece7d0e89d8243be69d5e9dbf1116d042657f293b2ae98747e17ce76929734bcaafb31c3a0d0bfbad1f39a45fb7e369cdf04716c9667104a8d0d635c18238da733890bea2b1fb31a68a6fc73df5ce7e907f2391ff81e40445fc75effba50284bd8f21ce417cea417a6c4e16424be7f126c4143dbd6041b8bd370baced010e57746db36fcd35131cd2dd16f8ef73789ee468f20869e22fba41e8d38ea37f1c8703b51e6399cf11338ef779c69c5e37ba93b1a705d84e716e923fec3a079cfba45ed2cd369185faf8e395e60fdde2d76e8751fffde3eabe230ba3b9d737241f851e9addae6964a5edb0bece64bfa64c1325fefa648583b17e275baa4a0da02840f4787418306c8e00ba4a28f6bf39d3921df157)
(pk 9 30 0x4e92385d5eb8ad4565175bd3f95ed707608ee3b1dffc0f2046bf1c51837efde1e9380bf23b3a05ae07ab905ae57ca0f5ffeefe99a840471fff945c7371cd7425dd029bc940dbbcd172bb5ffccd17cff4964a3f742de5cfffdca9b740e4ec233d0c573db3bf257a06f49245b0be04b51ff17d533f4b9834aa820db25a8fc40f1a55c077f728b81c47fde237ba705639b7e2d9257a17f28e871d9dff93b0ec6cb9b0923e6ba4e76920ed68cfe8485b5c41e76d0b40574446e96e84a6909354ee68b24dadd4bc24d117737ba5360bdb3fd08ee7fb6f799fdc026fcdbc1a1c7728b25e23f5bcaa0b8b63feddb4b799756689c4a6173a82fafce15fabd25dc3ba65eb9dae39b174bd363b9afde07a74e78f39fa4f1216bbbc0f4ea891b569cfba6ee4b1cf702d0ccdd1fb8779d6b9fa8f4076ba9a321a035f3d143c37ecc815dd1b15a7bbaf382e8d95487f895f672096fbcf1fb205e22f9e3b67bb11f87492cabd2139)))
(pk 9 33 0x11a7d360d279777189c44c5b5923f6bd15f617c63c1edebc8da335efd4b9a3b22baca1889d22c6bcc61da5bf2caa9d548de348be750fe11d4c49e5784a2d8be325511099456e276bc17d2ce47e1734b8a3488e3c6922cfe98f7237106f7553f64fb5c28f6c4317c3ee3b09af59c2330a9da3dcc88d143277279150caa8bcd209b382f9fb68777be119fecafffe47a240b4c171a76d308b3c5484c3a669cc9e72109cc789edb0bf258ca6c73fbc94dc23616d93fdfc9b467fc0f8202fbeffc72a4ebb4fff70951e0787d36e977daf71a280e62249bb4c8717dee7ba3d04ced30be973274ebc1a12fb378e3bbcccea4331f8514298f4b08dd52e6948e0acc19aa12a6ed32b4cefb7105f118ca472b5baf7338492c59ba8f0791e8a4b03c2429f28f2b5e26aac9a6f27385af06ed05faf96fffef046c9328745e527105b0f9be277890b5cc1b669d4bbbd64ae715125babd264a871bdfa1bdf6d20d027d4645f34dd224db190909a6edaf708dc55f7fc11648f5e2907c6c7f9a29badc9e27118fd1e397da97b99cc5b5afe72f4f17d9aa23095af1fbdc4edbce4ef7ca27bf49893cf1673d))))
(br 109
(br 117
(pk 7 23 0x62e0ee126dc4774e850beeb29f5bc1d13d5e527d714b88ac4f4b4e8463e6efd937239aead0be5a08dfe5a810bee931ddf6a81ddd48eaee7319e2527114a587d9c2dd7bcc4f3dedec2119694a74ae3b98e63eb)
(br 103
(pk 8 30 0x31969dccb3c02f61ecd2de1c259a21d8ff403161de3dd3ee9d24b5c878518d3c1d3d376283d1d3e9aa3b8634e3f49253aefe11aaaefb1a347a75ae017a36e7f74fe5757cfacfb783b81df7dd209685017dccbece3077d47d6306d5f21e3d2bb5c529e616681d7e47b5d8e0759dfbf981cc74280d1e0531f0b9d6f0ba2df115e63973dd6f4ebd134a29d79ee74ade217df671c77355ba9fde29d6ba364906ceb0ec8e2dbec193bf390f1e95c5781904b40d356bf0af0e80dd6d7f7276124617c29efe60e7e2c75502b081446e3b2d67)
(br 173
(pk 8 30 0xa3a56b8e3f204a7c99b84a8c1fc2df49f40f479e7c55d3a050946b9c9d671e55d1f14c746dee392ee09f3616e3a3cf71ca9eb0e675d20783fe274aba36569aec91aa7d4f05c083fd2f113cd53efba744ede23931d4a3fc96e6b0a0fb4d9dc40740f57298bc52ce63a366b4e945cef71caa99e96615b9c73915e47ee85f523f788f7dd1c94f915e320a16e34b077be3c9f75d5a3278e529f03d371974ab853eea9b3caf3895cad08e2b92ebe57d9c4b6fcd6e95bf38733b6f3a5ce08fcb4cc71c92d65ce2f5e0aaaf85e892c9e6b024ceae2daf03)
(br 180
(pk 9 32 0x397381f90c2fb8140ed73dce4c78f789cef15777d3e47c515c7c57d7872062bcacb76300c72576bc8f39b3ca43f3a4f051321f69ae8a3ebe1cb5453238155a973f51795ef734acb5e5bc1710af2dfe623b0f9c5d3b5eaf98e4fb9ce63dd545e512bb098fac38ebde68177c3e63abecf3ad495fadb749e1c8195c0db1896ce11c090a355c4a2959efa655614bbbe388fbc5238c98e9d1c8230baf3753cdd0557cd0318511b095ed3679ccdd57293fa4fcd404c73aa8bc3622b48e7bb54f79f3754565e2390b9c15525a5c69d799fc864c67b99e03cd9cc298e672887ccd574081e8d871d19187373eb88d0b8c671c227dd77c173a3f15e2b7e0493a4785bf1e3858c3e5106ac89c7e8a9634dc42639b9c73e66b9a40a46bcc4e3f571cbc5142c3f5b3088c25e2f30fa7ddf138fc64176fd5471972098c172b50edd77c15773dcf7291cc1a9f1fa74f333a36785816737994ee8a47336572ee7bb5456efc56b88afe74bdbc00c29cf5fc7)
(pk 8 31 0x6916ade2d69fb8fc5bc9d9add9b40bbe5759793c8f81be27bf996f4f8f19a9d3b98ead9243ba977de502f12bc8e03cdd3993e2f1c8b7f5a568b3e17c56c230325a2969c16529e3db24784ab8ca47fb35e6bc4e521ce04833af3590fbec9f1e576e84730a026482a4721d6ff77993c5b1e390be252041f423cd076491c9bc3e576e9cde71e4f0bed52de0a32bb86e91837243eea94a5daf0fa5392d29bb3da608d0c1bd666b55e28ae94fb89f63f1945e9f5bc142fba4466ab245938b48b574451a0291cd50be9fddaf84e87510730b05302cd98ee94ad3af12ee3afcede4ffd93e3f9cc667)))))
(br 106
(br 153
(pk 6 24 0xa04bb61366b4bac1502711ee66592d06c64b3178e233d47e4907f089e13052580ce7922ef3a3ded3a8e7ee1f5b5ed3a4905c7e2d0985993d59c8d7a39)
(br 104
(pk 9 30 0x1492da2c6b86fffddb624a2b6e3c45c2363b0ad6906c39b57aa7b83bfefd3dc735135d7336b6c11c5a3f47836eb364787c1b01bda5605d308ad4a020feffa6c2ce24f488fee2d2d391fda61d26fd6c7f47aff65e236569192502db2906a02849d6383e0d8be1cef43fadb62bd297fb4c01fb16fff3494b6a2f2cce228d9afb05a1b1cc399dcd7a5cd5fa03d67f8e72b3fa49f7416b99a5724b5c967b127fc746d695a702f6cbc39b371fcb7ed87128e3e7cfb7588e5c0192f0a5785a28b584e280fb925b7238e228dbd86c82cc048dd7ae2bc08928497d7a3e8a3f31fd5466855107e3618ad3c315fb8472e05690776c8b1e9588bd024f06db642136992ecfd8a231b92051c79dc20557389aef66dc7f1fd169f5d1b31cae974ac9e8a24bdff82e7cf764ed864733dde82db6133d8fc926b9b1841d92769ac9e6912b978b029380dedb7256a2053f3deb62bb89052b2206e7cbba5cbfd288e2f82f9190734639a47e17cbba5d86f5b6a46920f5fb63)
(br 97
(pk 9 29 0x2345e5134bdcc64ea9db4d8ee1a5ecad4b8ee9b138e6537a3f389fe3db398a36d71cc69570d3e4f1da671cad2e69b90c11ee02ad8dbf72b734c257bdb3c653e43d047eeb668e664b34ee7d6315eeb5718d6c629e27b8a6c2d85f6fc2511a285b712a8a9994b27fac1a6dc145e19f71c831ae925ebab7d4eb0688218d11c9c36475f61058d3e32eb7b34b8ed9e4f0ba714de3f9b6eabb8a43d8eff96834f929f32628712374a56ad5eb0babed476db14c663c1bf7e9bf972760e14fb182f836565e9c5098ac8b4e630fd0c5e5dc57ad89d0f787a8be433589c7e5dd5b288ca7ce2399c9fe5a8f9fc1d6111a08cac9897756ce29d40b689f9a56a6ca4ae2589ffe5dd5b66be9f65a3d93ca53f85d6bb3509d2711c60c7823cd337a496418f31bdf249f45308be322d7d9cbfa388e22c7e2d3249e1d35443c7e2dd27b1ef6da4dbbd18724ae95b18c97b4088add9a8da74d64f47af47b99f53249f9e614132319493cf7b408f097321bec1ada690be9f69ab69d5eedb38b987701b0f06deb3d1ffe1cc102f4f74b6c6af530ff8b7dca3)
(br 181
(pk 9 30 0x1d709f4c746c23aec662d35bcad1d78b24d242da8f1c96f4f192d724b3d1b22031cb6addc777c256d7630bed250efff76cd524b690bd120b15947e12563fee4ab445156f6d01a3cc831ede156de894492f127a560db27170368d9aab7aa683fef60e80cf1dacf2782f9c9cc0347968d2056316874402f02f1da5c0b372118fa42f9440adb5bd1fd67405ff27a090b3c9200ce7022d649c7d7102d72a888e8e61642c9b7986740501e1da678b9dbdb34ac2cc67d46c06696493f6fdca4630d1db118053cf634affcebd2d1e1077ff4acffbd0a4ad5a4af8c80eb904230ba36fc1ae3114affd3e318be568de277d9cc7b0e7eed536f24da9f3905f11a7da463431ec95916bb4c065513bec460ac91cc51e2ef925c6513ea5ffe7eb26d75ad8c63992b229e057fa56eafb8f10eb2735dcff08c289d642fbed924f1c96abc118885f4578a5f089c725dda6133498a7c2c650203278a459cacda4ad2efb4dc63f111abc63bfd08edcc5fd1678e708af6a82f8b25664eb5b08cb48aadcf87d2362f66dce8fb6f67)
(pk 9 28 0x2568a4377daefb359ca2f3541b4095c464ad3c731f8c94913c45ec76f0f36f494642f8ae7e711ecc6562d0e88cf3adecc74af6c8d33f342e9fd1cc2fe10c67bdb2de9fd2382fb2821a1fa565bf6c5a635122f6986f634ac7ee3b0ba9b97047845a063a0c726dc174cd6515d2379c52e2d7d94a5617cc69f1fb499b0444653728869c59a53ec5f3dd28131a5675712480c73294e8b7dc7bbd0ee1f60e11fa69288148caf00e73112484c29ecaae32b93c45653e623dda586de511916f61f7313d96f5170b45e6aaf49fd48d9fdb85f1d0150e9b8582e7b75835d475f617e564ae5c5baf487c2eb34b4d64eb9f0be3a5bcae281a611d314ac92d2561e9f290942facbed2e5bfe05f7b34a2a6c251f8b59e168288ccfc25cffda6e3b381f8e2463ad24234c094a4774a5d3aff5ec7806573dce6dfa5cbba7d2b3ded00cc632511f92472674b90b6985d2fb46d1e972498db472429599c2fbdbdcb7c09c46d55398b53aad)))))
(br 97
(br 141
(pk 6 27 0x61169b9bef3289a47e9f194ac39fdaf4398ae253fa62bbadf7ce3bbbe03e29f65a2b87e735231f13ddb50857dac60e62d6d29dd7b80de2429e61ea57f3cce39)
(pk 9 35 0x647315c03174b7c23f1977d15e7d61cd9aeb3498b8c4e8a958984b7bffeb8af36e91932b7b374c23a0f30f8806145ce45d446d7ff42075d7af15ffe2d807d26aa7ce995e9801e5595b9544e8bd922de607992dd195b8f72ed32bd5c8bd0a3cc608ae0eb9e5617c25f663414f30995c74051e42dd5723ce6cd523acac2664d2e32a89c2fbbeb2378488c96fb318ee8bc18299ade67b2be06d7418d815b044b4d17bacd5479f446f7c295d1cff9d0773fc77ac95b19ab9e1846422aada46add3bd5ed05df6b89c7364a3f294dbcc9efb3900334bec588c2fa564f77cc5d6d746c7ed7a74e68f657890baaee22f295eabfba9d0c1b093beb390758c770a7749f39da2ba753f9edd50ec7a8e18bd8eeef8fd2b3e8299ac731b1451e0f0a58f2bc47e9447285d2e2308be5130fd8347e19d7a5ceb3e6915332b7e76e98c4654e74bb9aa8d823dae261a3bfd9cf11c7929b01bcc239a429f13c47dc8ffbdd57c13d080c8ff948061135d44af3effb8e8f16685140dc945ea3b282fdd377a119effed23dce828dba3fb380ed1c8dbf16d1e1128cf9a565c48f57ccec9019c4facaf118fb90a74d2524e392d))
(br 151
(pk 9 29 0xdd1a3ca7b03a2fee8c8470893e815098ed466912cb6b747b4c17d62dedd2151650d04cbdea09544638c1a017889ac2c4e91a598b7e146123310b191f88a120bc2bc5f85a393de638efd34f58fdd330a8e59bcd0ed31eb7ecd20bc45488215a632a21a60b4c841b35b75bf191fbbef37583fbc4440c0a262a6d1bfa9d8583f82b6fdd3b6614b37181a5b075549ef307f53b0560d306f3279185a6ee3b7944644426d3121fa773485d16c9e03192bdd6c2f36984c2e2af422579144c2e844468af1414211818f67c3f194571c9f3bcafdc0880ef5745a17baa42b23be991fd17a5caa236a327663a0bc7ec578848c4b510b15e7d3111258c83628de234eba25cd5f5feb1c57fd84dae277536fc17da463cb8af122764c6bcc91f4cd347f045ed6f4dc4626352f09b5c9ef30b9f67)
(br 102
(pk 5 18 0x1ce698918be9b694476ba9f15eae895c7ee3abcb7b0931a096900791c8cc621992dfe647f)
(br 161
(br 188
(pk 8 24 0x1046298ea5e7be683f9066e9d107fee2cf78f249cfe278dba29e224f142414ecf16eb1c3999a6635c7f7019efe304d518ac9d82c753a24920bdedd141d1394f7b1a16ec7008060ee7353044b124ec511d354162e9ceda23321fe79087ef1276690eab9baf1259a43af7c19239a31fb9c456e328bee9792c852b47f58399070a746f3af9c9d9478e8f0936f8823eed23dc77a806c70e63f8d81c82161cd3af451b412101b6767d166b46c256ef13f496cf91cd5349ec468e6af00f6fe716d174c2e6077bbcec243d2f32a14525898d6a3276ba21cdce128f0487352e745e493dffd1f9a8ebf375a4879098e4673f8b10011ff3bc4845f)
(br 104
(pk 9 28 0xd38d8322403e5d61e5792c0d2225f500c59d6863db108aca32373a49e717463e081673696b8eb3b8063fd34a2ade0d3ae5e04bcedb7a1cd8fb9b601cc49613e72192439c16bb0fd8958022400973bd71d91fd9a5efb9af4cd3ce5eb8ec704a881cf4c87ce0d35a597ad39b95d6f2f709cfd64108d4ef397b9a1320e5d02b8bcfd4dc16d2e3b23fe9bada8ca24bda6d90f39decaed7076b711db104a085802eb2597ab98a3335ee57ed14c88c5647f2badee3bd3ffaa43ba473fa8f3de361475f22f639181d8931b5b9733f00dd69d8691fab991969c23824eda663b02f1d0237d95e812124b0f8d91b40bd85f3874e7436a821f3844735131ef40127628c46d74117c526bb2b6c93c1a36320b8079596e2504033f1a3039ec5cef474caae5b848ff08a2f72488bef5490d94431d3de0bdcd1a1aa9781c9257f28262f05f8d9499a7b690775c03cad3b63)
(br 181
(pk 7 23 0x2594468236803f1c2d5fe11f837958c01678863f39bc58cc5a601ed00e63d68d83b6f1a70d1e11171bfe9ddd47e0ed5e51453680e16621a0ea743fc23d1dc8fdc3984949e8946e924bc57a8a1663c78d3059ccd69d31f7693256db3c7717c0e7a317f9547095d59753a62655bcd19152cef9c17cb7f398d14c4a2e16f63abcef74ea1)
(pk 9 32 0x1ccaff52f84dd45b45e9b82e36ce62f4caf359a784fd249aa63310b7a8c03094ec6b18c48e9c739ccb7e578357a62d462f9b466368a7bb9ede1ccc4af2302f170062f4944669e8b99a1cc751b2bd6f1f6ff40e319fd3582e229d29311249822de218b91d3701c730957073e713b614132904cbaf8b68a373b189db5409451cf2b08ff4cf11fb08045e8ea8e2c31e7eb30919cf6f34cc7e93a7513492b3aba4cbd64ac5b6d3eb9d9b7a0eb063f1ebc51b4e9908d5e6b095dea767e9e3d228c1a2bc778200811f2569b681bd63fc2318a74d1c1dc8d178c544d28adae764a714fa4ebd35eb0fb7fb87778863ca3ac3c7e57ba4a2a39a55c4ec1af76e0a79d3ab7a6e6ae982e6395e8ac20d7dbacfd11d8d3ae893b3488dd2f731480edf7dd4724b11f8ebe7bd78c781600c5c1076c3c46624901d6eeb1fc8e75dea1))))
(pk 9 31 0x36edc1b2b7069b85ce573e972531cde6cf4139fdcc80e6ecad3727621889ecc6dcb7a895e5bc75049f1ba53ef6f4792b572f5efa896322f8872fd65ed916f3711716dbf358e643e90961ce57d62c67857f3a90b1101ce91d2898e5a7eb23025fba9eae771a366a9ed65d27b9dc2f8f72b79a5dfa67b743a67dbaf52e95bcc2f8e71783123165e8be574bbcda49bb7443ca5e8be39bcc46e0d0448b78e92be779f8813b79a4c4ae23749ee28296ef5b3cc56e2d835e68778c127616fa42f8888c8d4bac98e6ae17d823b52eeaef86a3430be32cfdb8e6da7d739970a97b9a759e63b8377c0732e34546d8c9f14b187b9e8ae947b8c65c3d4d57d88d7ab7bc4d2e73f0039fa9d82fbdb1babaab2fb00268a936bac8d59d318fa4f7ef8cac72e3f2b87b77d8c7e461faa852ab1781821dbf9c9dbaae94ea2944e7f310e0954aef13598ba8fc8223c2146dedd2a8fdd4ae621695bc78e39edec71ee22d252b9dd5331718fcaa17d9e82ea95992565bcb7ee986561623eb15e2f8fc067d78847291fd273f9a9045baf3eb0be23417895406cad78da2f7da1))))))))
(br 155
(br 124
(br 158
(br 111
(pk 9 27 0x149537545098884e993315f4cfeaf425d28a6b6d75b707c46127d29619a73c3f74cfe6787c5b09c612d305343a3d36f12935e58d227aedfbd64b84ecce31c69e8f4e94addb33e8ff4d865f1c609778de59f4dd6751f619488d875c1a6b9cda8e49b728e1291a695799f2f98769b7abebbeaf98e1d7493b3497317e87798ff2c47f6b32c24c8649bed07f4ce38735a766661c782609ed165dba42e7f0fc5b14abc4942fc4d334f3d767ea3cf15798f530269fd9288b925c7e4d28a0dd3c49292bb252bc69de53eea0ec9ece33e788fe0f14e193323d715caf19379e426d34faa65cd3bd7a330dd2520dc244c07dda74ae616715fc4572b7a9e33fa5cc2494998b25d6f4719c2223c305f895d3a18ad3cd1e5892cbe0fda3ded433a4b357a8f799f4674f3bf0d84cfbb1f46b4fe933d3e6a129aa22e63a6f3f91e1f6119c2da53eff134cd458ce9fc9da4731c3a129244f9f74aeea72b)
(pk 8 28 0x6a1159dfeb71a37b5192bc46690fa9cf1ae48a593d527cfa69119ac5b09e0c7d5dce9e4c23ebb5e9762de895a29579760f7065dcefb8f2cf527a3ecac1d03cbb75b5c3afa0fe4f793abb7bb5e3cefa38a49ffcab8351f1bc642534f95eb8dd531d3769a3ca4245b4ec434f8b64dde5acb81f4f77a8e07a75ae3d8d8194be498e56f7f883ecd1ea4731c926bf946cfa9d51f0c1c69fdf6ed990c8d4cd2b4ba363f190b1dfaec92ba5f52799d51cbb07bc61c3e93d77de95b8dae574ebdfccbd1aa7bcc1588dc627877ef3229d731d474ea3657670076ada35fc89baa287c0f718dc338f95de50e9d327bcaf23637cb))
(br 154
(pk 7 33 0xf2236ab8c2511598ea2156951d1b2f75db354c9d8c797b4dbf2df2415c333d483cad3cbe854e42788fcb0fbcae01f766b9cce89fd3d9e079f455c1b4d375d8f96f1e08d8fe4af7c9f415e652a395d097bd51733f4b7c906dc19a5d51235472ea8a324f69b3c867c32448ab530d44bd21bb2b9f51e699713c1fcd45e639a5d53e937bdf1)
(br 170
(pk 9 30 0x33cf44c3ca5a4c17a7ff2125def48605bc3510931c74521bfb9e6361a42c8d0ff53f9777190c3be4af0557c7765a36ad6bc10fdc9e376be74165263c799e9d296595a1b83ce367f9835139e8d8b4d53de74cfebca7b8d48dfbf91f3ca3cf2a44f6181eca553a1f9733c0baf65a36f3150f94a5d5c1d153477a1fa39af6793c92d74ebc8c94a5cc77991e3e2d0dd9508543fde35c37bd6507c3765249dd36c3ddf65752a778a992dd7319e976b960f0a424dcd7ac2570c6bb58d899eb9697aaf1df09b292f9ed4c5dcc29f328c6aef5dcc32e69bbdcc25949fe82b1467736d0099e61bd27b0ff2616762d6564a27e786c61a5ca9e54b2cda13cf06c469687f0b59fc66797a2b52e5445da86e6be5029946eaac2f25c02f27732d99f5307d959db2d0c1a761b29521a75965cd8e1d5440167952b8c95e1f51ddf5f061e7950def5964767)
(br 202
(pk 6 25 0x3293c3ecf193e3de7d47b0c1599f7ae3358884c48fd2b69bc82b3ed468d8025785264ef0ad45a618c87cd7c93f946b7aa9b25af6bb3a2f349098eeb59)
(br 194
(pk 6 18 0xe33116c6f658b4c26fb4da897593be295bc83742639a792570eeda60db36fdc6573ebc908b6227e98e95a89af1669)
(pk 9 27 0x679c6cf2a4927b5ddf6707d733f47e892cee9cb9a7f5e9c85728721d10e729fa013aad2679146594fa37e9b5c45d58ec0a26194bf373082aa62c23f990b6b9df84c4fd0ac195134e471ca7f2e6690b654577300f2a397f4b76fc8d62e2d8d7a8e99de64513d11184ae79bf09299ea35cabbc9e49306d3678880f3ba926e3226088ca95bd77185a2135bc58cacecd1504dde1d4d82cae799f3f99e2aaf0a9e814c575e1b856a6581549e2547d56ab8d5a6876b8b42d1c87c6f192d89dacc6a260543b8369aa30b0568633cd6563293ce4cf0fbcc53959c6539420f72ab43d1567cacc8b30974eeb4306729cf32eb1615218bc32cf4ac2fdc921b8a203d5e09f6e61fe74c2c852f84c1735190dd9c51bfd2e62bd5a1dc7acfca06e9e1d65077cfb8253392a4216eba980dd5e9ecf05cd50e1363b3c4ef433f96e87433f0dfd3350ddd6136934dc66a4f4ea36afb0caf6548ed72dfde5472620bb38741356855367f472a395c7c121577b395de28f54ccbdc1f15eb0365687473e4ef3dfad0824ce4f2bbdd9d8bf4781ecb1bc59f))))))
(br 117
(br 121
(pk 8 22 0xf1479a2f36118c569533aed4a7f19ca4faf3590961452b6f433a7b757a8f59093060d45612b524dd29815bc4f1f4ea483b3066b4dd2b66ac9aaf49f124115faf0acaf08b98a6f49fd49f8a292b57a864eeb41f9fcb7e483c126333b270cb7148a59cf34f6f8b56f40a749225d2baa6463384da4b3950e949aacd374fb9261d7c0ec56ecc30d59d24774094de9bac3eb17e4e94b688cd533ab850b664e195c6b7a1fe9)
(br 118
(pk 8 26 0xfd3f80ea9b5dc7ef3182fb31fd3a524f4fe69358fcb422bf714d7e6eed10993ba14f7e938e09ddb26eb19b47e4f7d1493deea98f8d49ece6ebcdae426375de8f41f413f6bc3f6246b8d0e5cc1587ed509af9d36d9169ac0d90508b3acfa63ea21bd4ac9d0a27c53adb5a407fd8e380bc49b42ca45a971f829a9081e3557b3b57df66948ece3eb68de8f31db51b5c5a6aeb34ada72488ed7aaf84828695)
(pk 9 31 0xf12b8907f5d17fd31cd54feda231f8571cad0dd4f08d0abe9bc971d86694f813f25afc1dbfeb0fb75bcfe88adc7f72de5134b0d87a7d3f924a484ee91c1d56a74b4dd8d8856e34e57276e381ef11dfcc798ef5892c67bbcdc764be9a6f11fb275e036a45ace69badc76e894dff5d51ec371c3a24af30dae469f0762b4c624b383cf17f46be1a95918cad8219cc6fb3a1abba63fab55fe68466a948594472d3b0d3c115e9f48b9a14fe5478bd9a6824313a5e57b24d16bf1c2a11c15bd43c6bd26eb0c1e41e330f25192c42ede7512542bc74bcad61e8f62e47f3fa8200b1fd02f453fb5cc63a254c5446daea03a563f619ac6cdd0d3d4fac15b3ff881efa3d8ad7d5278b8e97bae743b9f4e3a974f79010c6a5eda9fceb696767f5d2513ea0948aa78312a3f0b2490cfac944fc70e8969cad2900505de844f09e132d1d3e805ee3b2531ba53bee54c122335279690c42a42a9235637bb39d6291df31f)))
(br 173
(br 75
(br 158
(pk 9 26 0x3bc81346a43edd2782e41eff205cc9ba9b27bbdae4a6ae27efc322ff8c52796d4f0b95b2b5a6fca46e3bc2f1b3c4afabb8d5fb0f0984ae95e83652ef276ecbd655da78f1e3dd3773c1dc30161f05cd84c57d383a34506d6ebd267d241cf779a6372f77fe42b7caec3eef788c3d1e4ad6b50fdb76e9aacac35dcac7fd1f4792b5274ddbbcf478ce99fdad0da7df83edfb7cc330c7ca7be1332544ef9107ca5612a995356795d6ed6b7e8dbd9e499b7e3e77ce8af84a417ee17e9eca0bbb0a77e6fcae4f0b17e3fb338c0e6e8594adc2e293fabd194dd86ca292baeca801dd1c18b276b72fcbb0782c8ec82079066ca70801003e67c6b8a8fb246f132740e650b9ae1f4f204f7465dbd9ae87d6c340e7bbe97a3dbf00bd9295a71d4dde573e894fc42bb31039f2b15acff267b082ea9cfe37c83a60995b66dfbbe53924ad36ef83ed377cfa4fcf2beb4d31b91e523dc0dd8244e2d93b0ddde815d9a9495d1ea986727a45764bbebd4e818de3ddca3543cb)
(br 180
(pk 8 27 0x2ee06f46b3f83667cbc47f7d479fd46ccbca571c7766bba2586658548ed464200bc9aaeb1f59e8d837f2d7b5abbf73dd663f4429def54de2bb2e609a186e6ff5e78eb594e4c70a6ec37eef093cc72a334d66e30bf7898e0794966d3ef46cea944e32fce415c3ad3d8d31171baeecb7289bf841a57cb185444c65f0669c5ee17951b5184d3e0d4cd0c371441bfb8504946edbf0dd9be0084ca8c44ae7b71baec8e3d34dc26f13742bdc48d1e16a706e178bf07f4f8df0d3e889a83f64ed38486e2e0855337786ecb23)
(br 92
(pk 8 31 0x5eb5a45ef60d40b7ea2b295a3de2efa360bf61f9e0d46d3c27ef44fe5e4a2233d7323516fd1e55ae3582166787c720ed5fa0a3d2f788342ddf6b95e8d874489e5787d48a4253d80257a0486d777c176147a0bc85f59f4749bec3f2caf71c725392cad78c9069ae5ee9ba790916db301c0f257bad7bda6c2eb0b299d9547bbed73ca978a36161435e90538c4c2d239e4e46e08786f7a35758884caa88599e141db2547bc4f68da0a107222813ee5ce81ca7e7b5ca5bad7bbe0784a74d6c6fdc3917bd2cadfa0853d)
(pk 8 25 0xb7b54781e68b25c60d0511953eb0f20d2d89c2dd6dd514faadfbc594f33e9b8727b7a826532c6a0695bd6b996d34f649379e00a471c866ecfa3772c2a7545306e7a24a219e232b4bdca1f4ea4712efba72c65dea759e3542dd2a789c987acbd13fd212a082e0d6fd2b5106cfa4f9cf92f5964367a75e59282a4218dd2b03d953a7a3d182dd0dc2de4175913343c34fa222729098444826562143bb63b2b89f7584dae8790dc6276fc0ddbb5e1f63fb745b06a6ebb1a3396490dc6576b93dba5de3fa6e07c157e232ec3eef859f40f27fc4494f781946d2b514cc761b94b02f2e667915829448dd7e9d3ebc7cbbc2595765741f7))))
(br 54
(br 158
(pk 8 26 0x61b2a369b07661ef453c71e1f7861ebc377efc8fe5401eca3e654aeeca9ad84f64343c2a2e87bc301c9fdf2567a3eab5ba75bbd941d8f4864f232ed8e69b389e1fc5c1f074a8ca56436782ed69edd2ae0479f85e885d61ecabb113599f92574782b9417676515d889edbf32a7933c3f4c4af7636679a6afdf33fa4cfef11fcc7673a50f2ccf11a82f68f2b81e3f09b7e163d8f90dd302144f792995ad5777ba451bb6a3287ca9a9bbde71e1b5a6730b1c87ae34c2dad2abb64ba50223fb2d9c7a15dd1b84feff7)
(pk 9 30 0x45e2795d959fee65cb3df74cb7b3acf4c7137cff2327b96c54ef10acdd516dc6227d393ac3777bca6ef707f129a616ef86eef7551790dc76d783769eead0afef1e1c7650d0373cd40f676ffa548fec9408e3dac21d64a3dde22436ccc4cf0dcb13f741d3d0af43d606b77cbdeec9fc3e57d9da6e95e7a7f2aeb047655df07bdd020febb2c1d95fbd1b63f93f8e9efba3385c9fdde373ddd632e3b2d9d8ad7e0eb2dd6f7ca658695a4ac1730fcb3dfaef4eac7cf80bbca05949e06f5e491bf73af5cf2f75732595df6be1102cb9e147d3272c6e0dcf46b1bcfa4f4f902421306c0f517b87d9c0b89ece651e2bb25ba194fef32d94c71961be425758cbbcad0b41479515d3e3299b5c0a374323042d5decb4f8b6232ba361d2a037c94f6b40e93dad35c6c7d2f9dfcf218d75c1a2796c0fe4c09929098ed6fbbf25d835f40f8c95a93796540f6490a040d1bb8ec8613eb5af7a3d46f0d1e27f6ad32127fa6e6eab8c7a322d9c95a279e4af6e6e663b076568de3d257ad0dd767df71ee5b05bc35d99feeeaa3dc6579b83f9eefa28918e49b8685e9))
(br 61
(br 105
(pk 8 26 0x16f793d9860d3e8e89daba473382ea753e573398d0291c1db0fcb77b5c141777f0cb9a7c1b03da662afc1f672f72825cec23b261f489deb8ce84cb23bbe7592b63526fc5cd8fbc651d8254cb6b8fc2d2399655a66ab7b295ddf41594eeb4ef005647e9598bcb088d520b993d2ef99ce4ca5bc3ecb96157d411ea5e57b25023932e75de15655215d707d5ddf05121935be7dc2375887e4b17339a82e0a169d076d72dfdeca0c695212bbdf7409b562e0b82de1d718bda29ae2947fda3db6869845216089b837a53f9f5b7c9021f1f7176515cb04c54fcdad322156540b1705d3a436b9aa56c64090cf3afc765bc1a9998af417eb04b8ec1bdfbb)
(pk 9 36 0x5768755346daf45788e4260ba0465de59b4cfd511b4628d6988a89faf10af06d7b5a811ee8d2b03766df993d63d8fc8c258629f7069c6e57b5af21d15571af232361ace4134f5da377cc3d69ae0f05c2a2e83e2cd1f486656c60f99da6eb748e5e5df9634cced68fc6ac68aae212a31f5aec230fabc725d9e816a455b5ae32eb31875ad77d238572c57059d1aecb63d1b0c127a0fc0997ba06b66d791a6f84da303c653add29f7211b509a8356f4bd8ba05ee0b765d9cc1ca0dc7d6587d5d0c8235a1a6584f243af16548e16d340be8f4d3576eb0cb4e6bd86dd28f58eb7d3934fa6c8c62b90dae3e42f76599c733e3d8c6542a847221eb07fa4142e977020fcc70464af05d2b0ba6a91de28d85a0472c96586e0b947b778c81f8b997be5dce8727a79c39fc07ccbaf747d1918e841a06cbeeb06e1f636e951ff54c09ba1472cb1ec1fdd655974baf241d35f0d1e631c83b1b75a5e31be8afdd34ec8face810565f900f510b6c662c2670509650dd96314a6460fd42a9955db2472d79d237097881eafb17650565a5e819fc0947c3aca42622335f0274a3d02dfb6f905c122c1a048fb504dbd8b828e75af70af2a7a43bd))
(br 176
(pk 0 0 0x0)
(br 82
(pk 8 31 0x1769d11445348e0ecc72bba43a97a0586ef04d76813dba5a6ef61af5f42be5d63cdbb8c0f276d683b2746e5715d36dfb0caf3f8fb5a320d98e078128fac563ee98370ed2b2bdd2ef2a6bc6cca520ef2c652a9d77dd8a594c7bd3cbdb18c972bcb6ba586eb0a27da60a0ec1b75a74c72a82ef749c8ae2be5aed3aefc93688d7a9f423257a3f54e5875e484af0a72c7c43eb3c6741bddb5ddfba0eaec1dcbee3ac4badaeaacb255bdc63207dd8648dd29f0547c0f07eec6e8fe8b8570d9271f78467418d7b0cbeb3b1383b929de9fd5cd309996a43eef00b19d2ef0d9af209b75ad731cabace4321dcc4e5856ec9f3931c86f4c97783ac66bdd977d6435f9921f1b86352e9068b69f57e270fb5d6433043284f64fd1daf42d370cddf93adde39f74f)
(pk 9 31 0xa52cb7158cb0fca65f893b1b31ccbef1c8c6ca5a72cdd545eeb4f83523abf1e88c1d9fa65572ac33dda607a2f40523948e53ece3c5f5973f996c82667788c8e5653e6b0b6bb4c1a0a0bb25037a3ad8c1a3959414e8f4aed7bd80aed31c15ad2198bac1db5c1e9d1ea5f05926734ef43b7608d9cc7758756505ee20e58ab187d76efdd07bee57e932dd8c4e4aa0228efc519f05c37f07aede409971da565bfbc4dda77695a6dad0bbb4538b8c7ba2991c3e95bd14ce9ae539227cab082e91c1c956bf7b17670392a3e7d19338a34acc96f53e0bbd9c77df2746d39bb4db5a9f31fb8655cc3db47e14bb0eaf42aa2670d18bbd852b05c2cfab795ddf036eec82a1328bbfac14ce32efbdc8c3eddf49de7b30c7463ca7d3ac1e33ab8479231c1146c902ef29390ab2dd8bd69b8cce07a817a7ded760a23652bbbd038b82e88b0f29653ece83ed6f48cfdfcbcf))))))
(br 180
(br 61
(br 158
(pk 8 34 0x2ec4666491185d04d9e8268faf09a7e8827df346d777cfaaf3bc6e1d6228d1f06fe5df70697dae2de63aeef29dec18e60b7b037f2f30ba433d2b883e5ee0ed1ea9a5f438e6568482e8d13bcf462770ddb5ccf7b1ee283ec2461921bf4cf6bf79e5dec19e46e5dcaecbba5d8a51a1ec3cac68f3c3dc5bb2350e43cb066571b1ed966bbf2743e827d78a368111a66430b1977d0ef31cdae65ab84c371ebdcd7bbd68bb61d189283ec1baa26776eaf59a24cc45a987bcdf84dbe4577f0661099486f0e69cf826eb7786e4606e231382699d7155337c5f945050f9602784e29a37467b52e9a2cb77dd52b8bf4bee0cde11aee65873ef3211ba3183015e8d1a23b515bad0eef132b8714f46266f163faf234fc8b31c97f2d768a0b8707c4cbb0fb59595)
(br 170
(pk 8 25 0x1de46d4a740f61bbe3d3119248d52f4730da3cc74fe7d4bb5ad7f91511b131f3c82bd9de0ddba140de09f82e999337b6930c7d157bf9092d79984d84c5239aa0a822bbb9e2f7acae526e87fbd2e0a8bcc7612aef8fca51e971159f581798e63b45e5eebc174cdde5690d05bbe508a2810dde68d8df1fcb2379437829e5a9df0e055dcd6b1219e746778aab4cb2224af636ca79f73bcc3e486caa4515cc4ee599055aa36f7791f67)
(br 178
(pk 7 20 0x1a68a28868c8f6f5040105cae1267b2c4e59a1c8467746ac8e69b2c172b44ed74395cf1f2ce1a75fb3837bc526ba74a26eabf9f703fef2a0d2f72d1e0b8d3d6832e7baf7cc1f33e504a08346e14594c9242687798f47ecb39)
(br 157
(pk 5 15 0x1fa2a6999218350e15161c85b52efcc1d8f615df1e8e60fab91bf7)
(br 190
(pk 8 23 0x64d52fccd0e209ee67179333782b30662d31a82b43a19a644522a2c6a8759112886e468de8bcc443c2bb8a5a71b32cd4374be9985c089782264cc24a6bc8a66433133f8a6eabbcaf968f1ee367f4ad34c4c3de5bbdae133935e8d10e1c3fa566def14efcfddcd0df460de747304fbec5c52ae77e8ac77e7aee77f7e3aaa5761a77b060def52ef11499dba5745626e89fe0e78e6672ba5de3ae6bbbd0faf3759612baa32577b0fe8e473ef168d85)
(pk 9 32 0x1afc25786fe4490d75bcdba1e89949f49b1f0f5360790a75ba7e25ff75712ffb84dbac7f7892728734e9a81e0aca57e34397b0efeb7ce78a8172cd3320dc218dda30a5dde6c3213ac7d966a21b4664539e668763f0d531de39a07ee8af78fb2e3d845e0fc23f2e663ee8d1951f89c14869d425784394f6cb28b34860b3605811be51658286bdc3f0ae8c7dd71aa1a7b4e9aec23e57816042a9dcb0ae6917802976a758abed3a741fdef379e3e994a9e862430a81149fb2cf61f21668df9d3926e640a3297c333315a7e408e44ccf098aa5cad0fd7c7d8f19e17dccf194333fac37ca8687ad4347377597de4ff8509a222436b4d47e0a3d1908ce91fc9dc7f2d38ee91c1d1526a95a9793b024bc14647eef48eefa053a539e31f752239a8dba7b34e4fe7a3847e5234e979c99ed7295cc7dd3374fa51f9bb))))))
(br 75
(br 158
(pk 8 26 0x2a7d1e9df4f678ee0f47a7cae1aa935d9e3e4a6570ee577495e504f0c8277ddf54ef2ed4c09ba328f953d8f59efe8a453dfee1bd024611b76c7375e25705d0ef74131f5a3461f778557713138dc31dbbde21f5f06198d854f5caf2ad6adc7340a3678a8a08bb2b9e2307f0cb7f73834307d5f8c5eb4caaed3aa9a1c170a9dd94cbe2f721b5a639ee28c347c50a99207c523865490c8b847b574e93653de1b915c7762bbbdf426f774c544447972c2aef34e563234efc398732bc677a0b5346432327f2dc369d491ba398b81102a55e69c524761e79ba1595bd88656a3c088efd5ba56578a34fe69be815e7a093fcbeec7e9a784d18b1bf9)
(br 170
(pk 7 18 0x19e0a77a905c434cdc637125edde82511bdaff7678f51e267b9efe4c8d2521f2a23f944f71f154204fc9e7dc8bf7708a503960dc43c540b133f2c62f67b898f4f7c25386797bbd14e95c840105c263d610dd69c1cd9e7b65a8a3cae57fbe4765)
(pk 9 30 0x51133d187c16376bc8d409a8987f486dd5df957c0f30f7c433221f88145b5104c2e74eb209f05fa7de0b65d692470c867bc9376bbb5a61290fbdc4486d6b83235333b4e1bb2c2cd2c596329ba05974b4e695bccb8a47fdd77cfa3d7780f01e45606f75d532c45aeb9ade0acb7b4b2dd9a66977c02098cc101e8281278ca8a471a9be168114ee82b0053aef8f4268f41c3204266ec50f85f8826cb8d95c1953ee6ebc48a81352883b48e82ef95d3aefcb0a242a7e86e513170603c15d36e99302f08ecce784cca15238655a77fb8563657120cf55c1f90a8b1144b4845d6669d975f1897885f4bb16798bc81caafb0cf2c329f71c1f1b13d8f7ef0a6e973698279f13de2a56bd0d00f4798e0d793aa84c2b33d88983108998ddaf5d38ef12d52b0520b4accb86eccc7a65179243271a8cac2a243909cb3830b9ee4e6920588bd084e73c24a82e9d78b7432ad07fdc1fa99ba868d9dfaf147b9fb2b71834a4f66fa660b89cc50517924d36e457be50f1ef15ea82eefaa61f1628cb82b146e09139f)))
(br 82
(pk 9 35 0x3e771dc16ed7452eb223093fa91d3e6ab7e56aa4aefbc4fa9fdaf2bc7269adf5c9df32747c079cfbc3718c6af7e58fad7909252ed686e138132c6414c6578d9e29b2bc377982823bcb537a1add32bf2dae814ea09f48472f61f6ec18f854b1abf2b89246f161a7f1bcdd9b0766ba795e0b8127f06a148e13eedaa2bdecbb0d8d58d82d074d64eb9f1a50f7a69e58014e8fd09a48518c1fbd3989e3987c1db7e9ba5de2569aa31cfe8ad7b5a7d321093c974fabd4ad147e9939f218d7a3f4540a772c14ad5d87def941a3ebbd4384b4a0a7f004c769b082786fc53f98ed46b2599fa723ec8e0fbacea9cbbd070c160a1357e009fd03dba0d8cb4de61ca78d3ae576a97a8407f084cfed46d3355d6638d38920f0b0fda52b450689d07d7c13d5056714da7644fbd06eec14bf7cb51a47099aa07b0d373e9ae8bd6009e4de0b63a1c09a4c13c46fbd94e580f099182c6f1b85f8a5f493de78a6dba790f8491076439195d070b19d609924647e0acb26eee09377ad707e2936734af295)
(pk 9 30 0x53f39650bcf01f3697c727e1f2ee6f83e2667f7a6effa28ddf2ae307d5e6595bba26e74f4ca1a1ca7451b742cf608ef45df4fe223d337704719be134dcf6c2ca8d8fa6c92eb051e835029d7d0722b07c50124740565df610b45e690515789270cae148efebc9536817195ef157e0f33daa0d4fbccefd78361bb5a14e7e5069fbf741babfb849f719e3fd64633ca8462b96d7bc4733ea36d332c4775aeca870a8dc15ee3d5dde87574c7218d1dd1b2b88cbd1c95e572188f2c78c8f1795a0bb74d31ba1e7c1491df4d36931deebb656707c520f9545f76958cb7a71dda0cd9373e8134b5a0fce9a6370ee013fea7544bd232b8ef688e8147f67274cfdf14640422bbdc31054b8c732bcf657409f42d2f75c8e615e99c170e33e238c2c1fd1f5fb83e9d07cc99f7a9599de2860cf786f1b0ce4eddaf4abc45b48e15e34c30e8d9772b15de265ee0bc537e67c56193a44a27d11fd9ccbe23774d299a3272ec8d707c63dcfe68c8c7f75a4ce08a50f2cbb2940451bad867b6e88692c763))))
(br 187
(br 75
(pk 9 33 0xe9092f11accd532de6d04fa5423c9798f992ae15ca9d0aab4c73d829d682cf2041580ed789c44866ad305c93248665d6a079f7e201c7cdd0d77c490394bd09052a40ce823e3576133cf6348554c86276fc1a2db51bc5a71437c4cf8cef0ccf4fa74ad2b89511167e579632f74f12a65cad3aa40ac577d2b43a3603a3d94128f572b5039652d30b09ba64713efbcb749c8fb3c6f0b7db4ddf613543a5c2501c1748e95a05d20a8256a3c929d3db74ae39294267b0d1b29f73091b2f403856a2e0dc671c39f5d643230b20b8c3423b261c500f2e10e4e9bc8d2e5777de24fc90def106d17dd862884738e7c45c2a26d9904c70dc55bf4ddf4c952296cd37454fb83b31799e0b82bfd3f4264112b4c230a8f07d4c081fce467a8bdc867bbf5926fc2b43a2b4fa4414be4a7ca7ecbd748442aa4c184a4601d6e1a69c39d26bc378c5eb0f838a290fba5f5a49f95f91d24306f905c137b79846394d95ad7eb80b87149f95bac1ba79481e574eb2849e904826a8740b2c890cb3594dd6f3e89ca2f20d22f48b671ba458542b04cac87ebbb)
(pk 9 28 0x1f82c16e8f5e25720fb8289f82c171dfe859f52b5e84628bb71bdcf6876ec128a2bc56357a1a06b390597bf27d377e90415bf19c35a43b4f974cca3f46cae769d86513dbc4d29f2d81a674509b4cfd289a5634b31b845e14ae676e7f62ccfd74e0aca2c378b7eb1a9baf4ce6b1116df72e5dac6d90e3bd4085b46f4486828d9abd6c90b74571e7b750e8ddeb272c40c8ece052d127bed72033a151b992ae7d33f28afee3d231e52421b4b5ad731cf6f14ff7a3fb95a66e9947e080bf965b28dcbd09b4c15df3d9f5e6d53ce1906472f604dd650b1f7cbcc3740ce9ae3d87d3d3f81e0a799d2483b16adc45c8c25a62dacd23abe1bbbe812978b0d95e7921072f28b69f354f6d375bcab9089ff2638368178b2d2b0516cf61279fb39054131204cfd661705374ad14821aafcfa35c482e519436c8b7763e86fef1e06fe49bbc8d254dcc2b4c8424ae1fe935))
(br 102
(pk 0 0 0x0)
(br 94
(pk 1 0 0x57)
(br 82
(pk 9 31 0x90682c458f753a09d7e79cfe0fbe8c72d9c6132374813ba0790cb33f45b11ba53e6927d7664894dc1a0edd396099fcfb64241ed74ad14c7116eaec860d13fb5ca9dcd3a2c37c6cd75291c6efd835df0fe5855af7a1cc7407cfb27280e85a7f2ae903cf69d01ddf78b198ebd32f270c15bd036ec2d69e49921b4f03b9501c7e97659667b5e9f7a6cec7c9bc932e19bb2b4ea4731dbf16c1ae9322cc1bc1f9665876dfbd14f8b3bb7a5ea7abf4fed7653e84bd68106f46c692af442b3f8f83b0c6ddd303d3e0d11a2a772ccd7b27ba55c159b408521c731692f836759cc23297dac8736b2a3590fa4439fc370e7af12b87b7379862d06e7c2043e460d0ebc564de9d06f5a3eebaec7588c63b4baa6f0de133d95d86eb4f88e7f0f6c6fd0c6236189c587ec2271318ded3eb30dfa6069f66e06eb434a74de63408c73fbd134e08b18c6466f82b4d373444a31d7f044e8c6a7f6b83e998ea0576520dbc7247e82c8dd222e6aa569b8345b3208c369fe4233e82c46253eebef13f8693ff5a10aacb4c433e6e6d69aa1296602c1798c93c1b77f598e5969749f45b39)
(pk 9 29 0xe93ac34a8469d8b4250b6dc09915cb82f5e3a62e596ecb0b915d6b713b7e13c20f8af98461285baf741ae1951ccf606a78d3bbe8da0448611513e1e583c5b8b9cf952112e8e60da04c73df89962d699a825a3f6377c7292b3dbd19ed47b6790d0ed306eeba491c9c26163d96c91e0846ae63b29de842049b49872bd7a71c7c99969be24bd83b9e09a79f596469585f9ad872ccfbd3e4409184da60787d7a7ea5de2ca6a70627ec07b3c1a27111a42e5121656169f5e48619089a5e35ef1f24a053a7b327cb5a3c89eeb29bb9619e3b929d3ea05ad91c87823d53d2ef9662fd3ef45878aa36c3093ce58de64e99e60993238873a3f7ec2aa4237d1e42cb3098ac5f8409f9f13c5861aca64b2cd2520d2141dd08cf4154fc50a89b7e64dbaa635ef27c3425e6793d41511b877c56ccbbb8d45bf79219a24faccea96c4e5221a7fa413f62bfad947a7d5bd04c2f122091672410c1c386ba46a86af857296613328889c8665cb21798a092171fd82bbb)))))))))
(br 105
(br 143
(br 103
(br 165
(pk 8 25 0x9778676a1fea65d6a4a6cd12f307cb6554765bc5e432a864fc056aa0903ba8be2a9770be60dd42e28b4c6b7764345a8b6550beb2dad26df70d201da914e8fc65b33ef90d4cbdcd1782e22b213699771aeb90c7f84ea12f3655dabe7d1fbdcd217db43405de584fb7a35677b8bba76ef35a7e0917c860d23024c8b1d4482ecae3aed3a2e31cb7e2fc2f8fd6a06ea31c76e5b65d37c133a0bed11aed10f6bf787d39d3048b0a6fc09a8cf96605eec14d20d351553f64397d38fdef76d1e60a236e551977918aaf3a606b68beb)
(br 170
(pk 8 25 0x16f9a0b9beef3355e6698a53f70aca43c753af31173817077115ccc49dfba7f08e54ebcce93234b06ef01b6e1f7390c5f5832692a1d092762f814d4fcc30fba4e7eb3fa91c7e117d2abbef30ee59ad0507555e60be677d79548db06abeda7f56eef2bc773065dc3e23ee490fdae105f6dbbe3b95ef31fb0874ebd608f50471ddb66a578fddf79925037a0a9bc11c283af70be6a63b09a0891a53b2f75a2e6d682a94ba89d6f33e97321a08b75cc7594d5248e382fd487ce1960c2c0a7e75b50af78170a10fde65e9488955ff53e28ddf79b57b87cface07fa892ea7d1a73df8ef46f4829d8465ce955291241b6736e0467d6f9)
(br 169
(pk 6 24 0x2d8b45d457ce514b8343ac260c86e937c97e32cde444d6ec3e20f1b4c1fcdf112187cd101cb3610beaa75d6bccef2a9f)
(br 175
(pk 8 29 0x1ce4c19be0b84dc63788834eb3ac3943159d797dce742218c8f917f938c467c208c86b9fdc8177b8d9af27213114fa34139b8ea856aac83e12130e79d17f484a76e9f749a824cde882c395e5d2ef19522dc263ad223413322f83e65ef929bfebdd7a0d34a7da6f2ce0c4288e4a3be165f21ecd2180e053b89385c561f4bf24b4cd5d4ce12264be6f3a92505e09a90e74941ae14e7be60ca5eee32135ef1a2fde66ec1cbaa5f37c5b618be229b9f594aaf733b6a7c25ce8171b4dde6bad)
(pk 9 31 0xc36e3799a5b93ba7ce73e1b7e2d997dfa8075daa9d78c755ddc61739da85584b320bc3ed3409546f35627387c1a626a44eb0a5d8beecbb06b081c8d82d6bccc23e056275b1a6b5aa1872ca71fac5b6140954391f00eeb9b98993280deb2d39a82e436988f39452f1472e054dc32c4170c91356f443690c4e67c2a2e7d66a0d8a35ea7cd36469a470ae3353105c459c516104c3e433066fa0413e3313aa05545b3265b209ed0697e97d3e52ef57e91c17314bca2c3617a26f9f45b04f69660d34a6f05a61504f081bd32769f672dcbb9ec9db46491bc4769737c86d4ea0f98371baa4333ce2def41716d3eb1a59baae3218b99fa17f2c8d57e34e97349552fe91854fb8540d36d8af41db0cfac3c553a71f2f28d79cbb525ec8e32c5ee0cdf4eb34d231038c8a304dd494da305c5b37c02f4eb08e3f541db7661e49b70b9f5ef8b990f2a721966f1864ae389bbe3273a4a0bfca530203776efa473e87465c7de0da7caef996f55e18aaaec57bebbe0e9dc1b4e8faa4456bd0ef97dc24946bd38d5e7d1f402ef93b6707423f8e6ec861d0d9a4d49d886aa2af4b35074c28979)))))
(br 89
(pk 9 29 0x755ad7ba7dd271df4c2bd1f7a42ff7d2e670d70a27625dda4a9befa664f1dc03993ac4d644a649e964aea2fc03b7d148a445a75e6e384936f7e089b8342fe53e82b5eb4c62df97721ed123abb7ac8205f1dadaccc7f5e9b4e5d6a20744cb82fb68e6c824da28ce6dc417df265d24b495360a37a6632369db4c190c58517998895e369c924305fd7793b81de39247217d371dd67a4ea7513170dd81241a246497fab45c6f211276dd99d6e3974945cae60f09501260ed0b13e11d389305b362688e2d2f852bc096de3b3445ce17d46249d2530b0620e13afaccc8bcc4688e4975bd278b18ee666717cd17177ad8bbf1fbe4ccf749e919a2f9669783b74f9bb521d5dfc2a20519112198334badb99d15d63831d551444a24f4a47124ce54a471f090dd68ae93e9a43a8234e1786f723)
(br 173
(br 54
(pk 8 23 0xaa512cd88c4e5a62d9a8c67c33ce4fdbbdc69cc3d96140a1c9905ddfef2edce0a12b4d87bbe0d05c2d8ec11b197ccb19272ec643396f76682e99ac87c333fb40d61eae16eef8faecaf6ccfa4edee39326a55698aa14325f82e57028be93c9d255b5767e4132dce738fd6cc3d2982cde153f05f1d1cb4c656ef76d226b95d15df0670d96f42cd715bb325097b3732c2977de5dbbd0100523b0f61b2f6923b3b4c65c0443239c83a2319c342ddf0516caab221bb69b250473e4233688eb7ee1bc2da823fa88f8e4af5d8af4e1)
(br 61
(pk 9 23 0x599e4fdd688c25927b0e72db5ce57a74ae2eea50f5bd8a27231f70e6f4fd26cbdf79b99af364c2d4bd9f1adbd43cc2bdda75a7f4c7b837088c2fb5cf624551c849a8275bce0be7e0b0be62148e592d346b9cc848ffa4c33de58f95b6582e3f05154260a5791ad6e11939e75df277dca728f76495c7c3a21282e579d6758b2bd15e88e9970261e1e3f3ad4b5dde30f2c2a759774147af0c3a4274f9076c3c51af994fcfa52dd2a2bbc8c379cb77952f774af297bc8e25f09834480e0bf3704fc825446f0c939ae1fcb1a70b224a29e14cc1721af426d48a5b69867a4137dfde93954878890cfd45eef948d3b4cd4a283d60beefbac553af721fce7792fe17961e5224ad1988517711a8bc41eae99665120899ed37c257ca987ac1a0fa664366b460b88a6d97ce4dda36990d96dfb9eced36828c45f3fbb)
(pk 9 31 0x2b7a6bb2e488fe9795cfa816567017c154a8ee85529992fe83aad95b575efb867591f699441fc304bce150a5bfb9c8ebf7ef987d202d85a6e913f15eb8c8fbbc82f65391f8299c17d96741d95edd4d87387a47189bf0d3bf9c310a7e23b0e4fa9b8be4bc2985b2205579b4cba5482c17f0d91f5df33bd83b14fe9de1ce108c52b766514ddb241fd735edc6edeb2952bbbe9f3397611c09f5df91cc273ed0f8753e726194f4e580fd6c5f22f10b0aed46f4bd2a91cf2a4162709773149a732c2be70c12c32d8522da83ecbda05fbb138c8b609ed2bce4423961e1d28b25e5bba609d467c395df39e46a3920577964ed32121e5e9507c485f49e446da1ff707c0fc1235238e49985f5e98dd9453eb20b297b918a49d035b2ec2e0380bb9eb656caf17aef2ccb326ebcaedb72517b961ced792a61b255e982f6d2b8aacba44ef7c22f72de5ee399b0a9d3855fd6611762cade1698f8c83e460b3905e281d16cb096e9485cd)))
(br 180
(br 61
(pk 9 36 0x4b5a1a3842b4d3aea8bf4cc39551982290b8c566048549bb0cf39fd659ad177c2af197ce4e6939c82c44e599a9be0bb2caa8161b74af02f78e6573f07e13766aa665505cc5c1efc05392935355ad348fd7a32e740a195b779872d1a4ebdd879495e096a44432e0e9cab8596e3b358376bd2bc6acb0b99613227f728525173b0d2edd00447fef0abd1114bfa1a6e8b188eaeede94918d6d6e29962a966df98bfea6d0145e46a6ef728976d514720aeb657914caf44e0d15ecb230b02d84e1adb2d05fd209f81ad2e71f0e4130265dc1a41228b846f485e0bd6eedad4bb7e5da189cc24669739845d90489be523f8fcd41bbb6e949a5ce540df3f8a2c445867d1180305a621a34bb9965dba615cc43eab7e7b9df76fd07dfd08d5e2acb5e8d79ce75d98b8d06b0993481ae716b277c5eb1fd0e7de62523f05d044ecb9f)
(pk 8 35 0x3e56c4e59b51ddbaa32c3d6eef8323e01cc42c11c9fc36ed9517f581af7bd037bce7690b01da317e8171a6884da62d89cdf28986d316c8ffde5eb1af97784cb77a051a57986392a28ee8738fe42ca1403bdca2160b9a5545de16a2bfcf2e658fd6fd2ee7ad95e0d71a05239a448725d8a30734d208ee7b21fd33417ebbd06cfa42ca66fbbbc8c52439f1ad0a25fe76fc4766921b8eede6dd4b9be599ee469f110f9f891c2951977a66b4e4443e9f67047f2b7ba136190bbd9709a305f707ccbbe139f9a42dc67b8688e0a0265de8559c77b5ebe493140908bf0b2aaf595dfe72edaa7daa2b646517189da6b2bb051c8511f07c4e6c5))
(pk 9 29 0x2b73322910982e37816c7f0889a4170991b9cdd0faf6b6f2c94926923407098d3956ec1a09b7454fb9c59174c4e06837a1f3a22382794307c13ee9a472d373bbeb705f27ac1f7911951e4584f48835b71addd6612703f848e59d2c97969b9c23eb9700ecb123e5b9c5f07ce4ceb70523f80f1c99d96598cb2adde6434d84eec03f7ce3b6e8863e921185d908ccb759c7ce2f9fa67699452e44231382b5a7e0ce1b299ca9923772c5b09f0d44cbb70569bac72bbc23ac8c140bcfee138c828b6d99fa3f699459667154bb0efc2fca2822acb199f07ca472b25dcdc17a4ad86f0683e2ca48725ee2a5102617c8d042c1a6434f9289023ad37984c57a456c5f220b390cab7ce3a4c8df856e9dce978d3954d5d2d316135941bb0cb9c46c3cd4495aeefbdc920d4107c588b4c495b202234de7d07fdddf623948657737d04248c72bb1375b0d2b644324e19430a246d4603a6eb7597b8e45b28a6431974b4dd642f22784165d89590cf39a8aa1a56eddee0be91a74ba08a9278c1d2048d05ba09891a459e724a41df77385cd62ef)))))
(br 163
(br 103
(br 170
(pk 8 21 0x483d6a851be37c2de8c6ca554143cfe80b861d352bcfea0b8ed486426074b325b71d7da70a7f5de8a57fb81300eaf4bbbc2925b6770298ef961560c8a49347cc3e3184cca8387d2fba8f452d04a225ee5e81c8986db1ddeecaf31464ecfaaf82aa488172c3ece03a16d2fdd2ebd7da733b6855dc0ea0e5836f62bf48e62fd354bd3570d178360d2aa081b30cc9445aa0dbbe410ec3ecd1dc74fe83afa0f915fb8bb93fb18be3e87d9c673e8ee1f6187d670d412a0e834d5179fd06caacb41d6f906f2bd2e130a5e9b6543ac0bc2ff91ab38f6f71f654179a1)
(br 190
(br 121
(pk 6 13 0x2f505ae8bcfe8cef34eb12f474c691c5ccbb7dd322f52450f62f9a91753383b25eba214158370ceaf333a0e0520e8bdd5ae053cd074adc761d992bab1450fe5)
(pk 9 31 0x12c7271d953f876ecd3b7276975d10a2d9ef7a189c925b32bc5bef8bb0a8249452bc96eabd4dcf6070c417daaa3e9fd41c6b76e1bccb359055f745e41c263217a4bd10777db60e8ef7ada515c12f75c11bb3d0a16e070a8b9da4712bca773219c7824ec97a09a71170eefd1fb2b77b5c7a14756341d41ceccbad35bb7dcef92f52518779fc68bb28894de93b4145e556b469db53fe183be65bbd82c958158991461982b241d8ac7f4b61961bd9967f396a09b2517c0e8e464283a5184762b346af62e088eb3b098c91fc69ef4323b86de61b6323b95a9ec499bfd97a1e9df0c9a3d339bb5173bdd5be24dd132d2eb8e0562316d41cdb69298b174694405cafa91c6d945fa8c42805f867df998b872217b5a6d8a35909907798e8b60befa107bdc30e4591029f4bdf375115969d0523d7e545cc6b92d2f0af75ee517ba65e88dd18cadca4b79598fe52ea0db4eedae41db20e0568614cafa3af30128eae6cb8625a5613759fc3d45fad0be698d971ef96e88b7f70c6a5fbe2f5b7942fa5cd3959072ac67d9e89e8f503b2fc77799dcdb32ccaa2dbeca8657334d8c3275145dd4bf053130d732a06fd120e97b57b8345ea4ba9077bb281bf36b8bb47f979c77da2f3952ce191f))
(br 164
(pk 1 0 0x19)
(br 202
(pk 3 4 0x754bbe53579)
(br 102
(pk 6 23 0x3efabb2ec36f36577c7e23fa0e056d8f5df79b29507fdc4c69b6be6d0f82981c2fb19dccdfc8e31e76623e87dd32ac37b93b68babeca2fc3d32796a91d96427b8a39182f2eeaa0d)
(br 165
(pk 7 20 0x3208acf4770fae663bf25ecdc22d50a977ca2efd43d79323ce1bdb190833d4a22584d8c51620b8bc5f068eb17ec8222fbccfad31975553c89bb1efcd53f5b4c4afd545f837dcb2792af58b61f1dda625aee32117b6d3539072345ed6ecb92ba9be0edded7cb)
(pk 9 28 0x2777bf0690dee0ab71c70a4260c3e7b2cdbf3a9edb776054937dde1312d0c79f45772dc96133ac8fb8a5ee1a7575b04b76ffa441ceaf51dc8d1072cd776537cf70d1169aa8bb9e7aa2f69d905be9320af2e68296135b87d8c845139313ceb5e63e8e554ca1f05f2c4171c69d5f2cdad2ac8e60c1a4262f32a4adec6b60b2ac6bdc881f75b5a2ac73735a79316582abe97917e506c1146f72bc3ef30e5ecd6aee9bb54659d0ac5cc6517306f45ee11cb6b43e2a0d8241658a305ca295834abd61537eeff580e1b028172fc8df1162657ba349fd08c7e62bf05e57708babddd8724308e5d9da07c17a9d44441d3f8c9447a3798305cdf11550aa2c2c13282a7600e2cc41b640bea3d2ee222da3442dbde0501d5e30682863f4acd334f7e1f1f888b6967b9aac30f83f98fa5a8431efa68bd97492111326ea222e156a9772b30d070abe80fb58c16bb2496c534229abf31da2f3548be6fe47242318be6275b20dbd)))))))
(br 124
(pk 9 31 0x83ee9b77cebf78217caab2e908919ab3b3fa3acee033fad70794453926340485de1dc7c3bf9b0c8218b5bb649922f91fcca8ab3d62ee3e18e76b20ac7eafe99ee7d7f41f513dc2fb7e62db289fd57c461ddf64707f0c1f809950bceb61df5ddf45dfdc45e883b018770d8290b6fcce8aef3cb00d5e6a8d189c2edc77c298c8617cd50fcef36c95c74ac8d456d85d6b9480c0b057eeaacb798eaf491de6ce57c2f817f0c447a4df6836d32cccdb70f62986172b6303d944dc14c42f8898ec1b0d42ba8f4a41b03c748fe677a651bd3fa5ed7e7d4112791f003918b6d9a5662afa470a17cea95ed8df0bec66d911afd4b35e8bf7a234e28d8787ddf29116df9670cfb505d233894dbbe57bbd2bf336cc6f377ca2672aa0b69a307818d9cd8898bacb357dd564aa0aca27d02e0edbc8447e2f9a36305f9592b8a37c44aa6336c1e671df5cca3e11f31a97ac5f2819b60bd3763bed4635217c7e8af34ad8bab95)
(br 89
(pk 8 33 0x630bf28bbe2d82b146393e96e12b182fa4a9d24e15554b9f62a0d4de08c18a97721abc412bb48bad18c241db5d6eb69c6d3826560a60e99c3452e896a37ec92b6b8b188be4ae28451a3159fb36819b40d1217de88114cb35ba28df1a7369cd7631105945e57d495b19b44adca3bd74ba5efb0d39cacde805e315a09071fd9271df5df03647f04cad2385f673be94cebc5c0bf65b40c17dd44bc10be6735451acdf6dbe4b21d6d42f618f1dae4ec26b76681e13a48fbdf4521f4dd8c197ab7212d3954af1d07a2c5ab7a31cb9f5f67a2ce55042af1f24bb8ce23ad2301e2be656c06f2f311ce9047228baf44412c4397d1f7be97bcdd8ce46c9138ee43344bbb176ea91cdee57)
(br 75
(pk 8 27 0x2746d39293ef92bc2ac63117c6d39cb1483c3a8a232753627690f4bc155f03c24c4af0eb5ca47a231dcbba493bde21f302b77d55f0e94b5c4e5dde6ef8f9b4e6075d7cb2cc42537676429dc307701ceee88a54060aea1652ef987e44e1f6dbd30c922f4aa2f918f9977138545aeddf0aaec7daa00eecaf03de890babcc770e94af4c586d73ab5c7ddfc926c3b81b74d6f96b87cbbfb880a157)
(br 109
(pk 7 24 0x1183f5f5179bea543442ce936f3ae31a91a36b4af3391a0b8a835bfda23e382bbf79354165f50e95592f71ccd93a770eea5be9708fa433951917c551185d8a145df1c949559290cd1ea244eabe150f30c39bbb275272eef3)
(br 123
(pk 5 15 0x3db0c1d848efb5baca52fb3caee571f4289c06c9)
(br 68
(pk 8 34 0x30f1dc3e1df24460f888ee3b867d34c91ded9cf3ca0558c7d5c11eb8af9429b45761f51e9777d8285b76b60e818c6153d8fc10c42c5b7d9f5b5ece42333af43e391dc4e2b8b521dc3bb28fb6a0208ad8f7523ce8822fdc9def9df289a3823d37cf7c701de61f13870be760944889b88cebf45cca31faf49ffbe0af6bdcca2e31eccc1904d7cac91ec5874ef9c99f7e6d6535dad2cc8874d3676cca9d6ca566d650d1a66583b4862706bddf41356da659a5f25b10c5ba37b66520d16d044e44c667018be36910e80cceb32e5ddf7764513b947b1972f224301c157ebd0ac04fe8a348ec31ced0580d48cbb6c9f403f70280c8df65dd243196cfab74b95dbf592ee23e9)
(br 83
(pk 0 0 0x0)
(br 94
(pk 4 8 0x77dadfbb0eeae1d297488d2379)
(br 107
(pk 5 17 0x3e6a951f21e17940f1d4e8a31450b68d59d0101a472974f5)
(br 61
(pk 9 26 0x4d801780cfa464254cbdd25886ec722fdbe5d91139aed13ca1e790a5dfa25dc7a2ef7e554bc07313382fbeb5a075ad3fac93eeb8cb76f5e88faf2078a3759fd0e914f3af86553b9805edd2a2a8ba1579c3cf33a6baed08244e9b392bcc920e5aedae125d83cf2ce3ee98aad4c3dd75909bf113913792991442f84908b60beaa192326fd106825ac51f0ccadec9d0e6ed94abdf09d13767d5220e19a227054bdba07908cf9472ef904f5652ebd0861b0c67a22ffa6ab5d2b2bf289ff2836257a03c92ce28cfa4279396edd97a676b4969730668bbe62619e89d04148c219b416b8f97723792a92caf4b8d6deb387ddf4bd3abb07601aecfebbe9783c2593be9e508427dbb1acb80d8704d70d592ec3e1282893ba0d3fa82241f47eede5657a7212448d47e5607651bd8ce4e828ee57a0abf5e845f4bb99eed4ed1d73630d8c822fb7e9d2abad92395919d0b5add2484bd8c8cf5b3a87675ef8280ca4bb8b)
(pk 7 28 0x30d3786f60acdb3a5e61ee996441f7d22dd91508f2468780d19797b5dabc863ee8cc34d962b62e424b6eab7ae2fd94339531b5f69945f85115ba231f6b90ff44d7e3b4acf21d64b174bdba3188c531b1414dae4b17e3f878c3f2c5f89c84af64b75943abb0b8849bcb62e1d8c6231c89cd7f295b8efbe069cab5e0a6eb2d34ac45babd0be4afcb0cce23648558c59773be673d))))))))))))
(br 171
(br 137
(pk 8 27 0x426705c635d9779467420325673b504631d12bc31cb289027afd9e8b83db0c17ed056f456eef8e44bdb06befc9b428136b4723e09ef235e45f2a77f9823626198a567f594174118dda7dd7685f08c29d76cd1b6fc8eea46928fc5138030995669c1a04a65605ef1487ddf13bec4621ec6be7908e0f9dd1458aedef95af43a9f5b83414dc1a0bec2f88cea960b9b62d5b01bade5144eefa795ff74e907)
(br 99
(pk 6 29 0x38ecb6dddb6b175b9f58665cbea29f7ff20e3b905eadbca5c7e034db75ded6852b6ae4f799ec961f)
(br 141
(pk 7 26 0x1966217df60b02cec8a85c1a7c4b0ee1977e4cd4088ebe031e88bf2ba56d250684e5a79dfca6dc5dee3aa78f9df3b8cbcd27f9838f2b6d5bb31ad989cdf4175bb4fb0dec47b637cfc67527d8b77907)
(br 161
(br 123
(pk 6 17 0x318e455622bc772af3fef74d91a6928265646a6edc2a467f9f802b91f2bdd6e46bc85437fd3603da79e9139fe1d096481ef74df79e75add)
(br 185
(pk 3 5 0x32e05edeeef65)
(br 119
(pk 7 19 0xd2597c0976ceffac96688de514455131e58ea56afa5c69db70cc3d698654c961ee8cdea0665b6b35df07976848ae911adcff13b6204cec9485c68a0303db6cba6effdbb16793cff80c556e7a57)
(br 111
(pk 8 22 0x1df79eabb32f295c7705c2341ccba95a9018df107ef1620e5220fde2404f595ed92b257d58994a4132b1dd9ad250185e238a4f44db11e9be7e66b6cc55f20f144d8c72e5e4a04dda473a5aa75f962e420ecdbea6dc522abc0d29da10fdb6702fa1e2c442574656db35426623d41076e364aea72068e4df09b7eaf83b6d92bd25ef9b6c3233d1291dd9d987ce578f425dfcd30c77291fb359283befff)
(pk 9 27 0x10f1f887c0b2e90227769ba5d6e578260b8fd6e5dcacdf8b523a9c8d72f7c43ef0e42cc78c3a6ecc54af4843165be8f5928eedbcbff471c91f6c77068f6ed2e57bdc0e15ea522991a8164ae0bddec301c7771bbf8b8bd6d4dd9407e73f4a26339da95e9765f5976e96db0d2e34e827df20e5027725687b257512b3b92f539413de036255e1dd0a5c2948ef74be55e98d76ce21f965df9f4401ca72918af5708c2734060b5b96fde779f85b95b2c62a2188bef8622d48fd553265c6a34643c0f76ef37ca2e64a31a5538c589dadcaa0d95976fae9658bb28ba1ec42afb80e43c3b107311fb7a8177b8e39c32b8bf2183415a475ea561374ff8d13f5c1a7620ea4fa5141094c596ef66b265cf707891d3fc71ff91a1311954ef0b8b617c74cdcb6d797480d36db0d1dbbb06976e96d05c2e88caac629b75add)))))
(br 123
(pk 5 19 0x6d390bee737c1ae94d8d54b75e46f57de6167fbcbd8f5de5731)
(br 119
(pk 7 23 0x4f9a9897acd19ee8b3b21ec3056729706ffbaa27ee83b04ac7f6e8e95c65e6953a8e76c48ce1d6327d089b8f8d65c1297d331b0c8475cb9f31da48e3e893fac96d877be4530d8d927d4bba7c9ce0d094c52ee9649af5825ceeab74962a1cc08b)
(pk 9 31 0x1fe3d1213276e718624e739ea09970be1cf49c60acaec69987be673b2c8533798ef6e18c657987d3e1a7f775390c69978633b39673ddf5b624127a43feeb20e45e427da360dc70f84c7713c2b05cc641de4d10e52c883b0274c2663069e81244172ccfa636df1a3453fd61ecdcae79e94ccc629d444ea752bffeb11d86dd40bcd331eb8d68cbd6a339461eed1ee7a770ce16794f586ebfe0ee3f823baacba627bed8de75db3e75cd1209bb77bdcc7ef21f77d488e9b464df18fdd64d85d332e62fc96429f39d54158ee1173a66eb0e9553eceddf4dd36eff335a8a7a6d2d834c40b8abb5a9b43eae05dc69bb3b7549db5a9998834d40e1e899d467659f36dfe070f74c6a221282b698dee74ccee75efa6ceb961f3aa789fde571208ed38d8cb8d17fa2bc914f4c46f2b8c6838be6df49518c17d3e0beb337305c8b2ebbc1a148d1356cd76125e7229732d545b0e45f3ae5d32c4a7994b18c615837fc3903a974ff0b9d5dfdf1bc4b7c092aff8a948b)))))))
(br 175
(br 137
(pk 9 31 0xf8db3ea56a4c5dc7291f317498c1f1171c4b6fc510f8236e56141f39953cc080abb2aeac5c0f654087fbe56cada1e6364ab7055da6f5cf211c772dfbc920295047db4f85f06bed05ceca3901c6dc525baa1e3988d2f22efa0492718f88792cee77d09df04f6dc5608e9783b409247762e69f934c178a1117c05399bc3bb6a2bbe966fcac62f1473056b92477ffa349426c4717ee3305e4a6e2b34c14ee0ed92a7c95f79be118a0562399504656848bae97926dc150372a7cd6561cc75ae97954db715b5d8b83b69b2dd92b674125f024afbc92231dd4ff80e79e5617673ce14bd4ec17da5153734e7c39b20d05f4ffd976c61ce188c52fe9863a4ac5217bcff77d3e621f8261e2e3995649ce2a69b9c2fcacfbad92b622338f042314533e49caddafcac9db5c3a1321adcc44e5516df68ada56e7cad8924887fc1a4506b511ba48ac66beea08ef98a29540b8e490ac9cd03ee9092934f34732a66f7aec962923411dd0208eefbfd3c207fd92a569b6e85f701907)
(br 107
(pk 5 11 0x7cd41ff731b6c24ce5221291376feee3a2a56e90a46b5add)
(br 169
(pk 7 32 0x6fa56233498dc656de486df9a74dd25df595fef85768238de8256f8e7552ff2941ddec5d52548ee34d9aa6707269f45c7317e29ef83953d554c345d0f39e56630769b62ee31cca88d5377f28a23a1249d7ca05ee1de739cda36998c2fa1f2b0e6ca1d9dea5ee8124ff9ff2f35bc702fe508e1575dd0a31c94c5c0d3a8a27)
(br 185
(pk 4 13 0x7b2297eecdf6ea75c7756527bdca5de1f)
(br 141
(pk 8 29 0x17fa9505f6906a28452c8beddb4aac90ee0be10f6222dbd4d5ed6e36c5f491d50f211ca05b6cba6ba485187858a3eb34f78bdd9b661e24dedd8df8bc1da6c7773adcaada6b64679f334db7b1212d0f0892cffb769283817fca0b343a1072ad2eb40b2485ce11ca6fb748d8b6d88d3a0efb4ea9a7c46cd305eeb7971c62d168dae0d3061325a6662fd5491483ac8545f0ba9f11bca05c6ea2fcdf1efbe0664adca4cff6129cd9880dea6287bfe89fe6f348ad13ae23b8aca47c45ecd0fb9be4a82fa0e66c11a6838907c73ceda115907eb64823b6ddf4f014f681bb279be9f77df67940a7f6c7be389e3e0be83cac41ce70a53de1c8eef33af7)
(br 161
(br 104
(pk 2 2 0x7b7515)
(br 99
(pk 4 14 0xf29207b28ee032961bddc777d36cd20eef)
(br 109
(pk 5 13 0x51ffabe7211d92bc47c32498b9dc8473669526de59baee38bf)
(pk 9 28 0x43c68e05a2e1d77c771256481e7fadd0b6dae1cd7c94dc7766d90b4940f6ba042734bd31bae19d78e08dda58440c2177d880ef2214ac22db091e6576e4ada357d2c1d9be8a57f5ddfff43dffd60b835364223b40451b4959dabebd73bbf9a6ba49e479959a724aec5368d536bb3b66a93fc34f2b45256e3634d9fe9268b89c330da4a95aeca4928384ad4926ed88e6ab2561eef84b35860f1240ca9d41766dc612fa1fd380f2b652500e4b6f93714c3f25118532b6889b41c2e8e55f61e24ac95fe8ae3fb4e0310f2eca426568a634c53019124e512b30fcbfe61f3624a6f877efa5e0b9cac5cd072eebe6f9ed365deb9a59abd2af2fa20e92e38bf18d77b6150326cc3ceed17405864917e97b35c76b83d928129c5c412561d0be469a5d282db3912f8e7f5e8bade4c381ff38f9a0d1f32b65d1bc6d3a8adc60ecc5b6417950aa1da94db2406079cc07b290b8e0addf511eb4188f94a8ee6df047c5cc5e902f098d3b9a530ee44773792924a1e3a92d376eca62690be43b69c07b5c852f118364763ea3f8a5df5d9abca0493238a44e8f7f6621fd4ca447762fb611fca74ebe2fdc71240c0948ecec8d7199629534925bcbd140ffb8e72d6b389603f7))))
(pk 8 30 0x690447cebffa6efbfe924ffcd2dfc9f6c5de74dd9fe9613e2ba98dd6dd73b526ce6544b1ce9e24bd639a97441c924b5d9a8c1cf99a255f22125e48b461f61ecdff0473ac45ff4d5fe4952eb11d0f71ccd279dc29860bd761d354730f9577c43e6cffcd24bbdee3a5b49657c914ee25b6c5f12f8a6e39c875bbf9d1799d64256fd4732a66bea974a2ed257d82509d30ba151c855abc6ef873689d52c776da053cbf38dbe0ec0ff582387a6cbb33b46630936b5ea5408f5a7dd2fb31ac8fd7c129617ebb6f8ee1254bfb6e299244a70279398eb4bff7b1ec7305663259f4797b6f9076d98adcde32ef57d8498ddf6239b6136ac3c6f1e76dbba6ca759cc770766fa9)))))))
(br 185
(pk 6 30 0xdbd57614930211f974bec0a976d22c471265f2052d8b6c627a4a619f17408e487be619b6ec87cc737b12c441adb6f9e5969d74badb916664f2bbdc839487dde432ee3f)
(br 107
(pk 5 12 0x759d2b52cd6d950a8f912028592efbdc0a1d7b)
(br 99
(pk 6 35 0x7d88b0f68bb1705c97c503dba0d648522d7c139ae936d8c13f659ddb5a17645cf96c94527b6cd73901fe88c52cfa429b30fddea39bda7c0a4699bcca47eef9077b87395de1f2ee43)
(br 170
(pk 7 38 0xeae0cda62e6a8d3955ad6b9a9a505922e6551a71bc92808e8470fc31ab383b0766cc3f2fb27b12b69679f472cdad693fbe57bd996ea83817d0752452091db02b0698b6f2bccc3af987fe183bd2581e99b9ccebb82ef153322cb37ddf7f996772919f9c4b6374a6de6c91f1cdde3127a6dc6037d98dd5d28aef64bbe0bbfcfdee43)
(br 200
(pk 7 35 0x45ea25774cc92958b6db6d79593f52e694e89830984abb7385dcaf9cdd9f797b2b67f9443d85db75b18eb87e289d8045112a6615b12f7d475cad7717c5175b7018621c5301c92db9f2a1d6b8c2fff649fabb8ae30945b4b7b8cef2839d5aef2490992d48de447305f8215754f92d04067e4301371cadb6696fdae4adeca4c46f6d22ea975bbad0486d5d263)
(br 180
(pk 8 29 0x45ad8f6c624a6a0d1fbfc706ad952ed8ce76b7a8aad5eef2eb39c36564ad09d47b63d7223dc1258e643188ecd3472c7a55706db62e8a15097b355957b96e299085d20e3182445db0fcb6eb28e56e7f75cbb0332cc549ce3572d05ae52771d6c7c92b0f797d4a5bf21b181bdf1cc20e3906b7586f24254c5df65b8e7ef7025d46d382b1fb8331955ce4431bb7b08cac3f1cc259a42f73191a9775bc90c2b04f625084a9ec34ca112a15826352312fffc1296189cdd4639641c5f98c7edf77851d662cb95b5c6f56c3498cacc6131cd6ef61ccc6a4eb6aef9e6839967ef777825f2032192d042e7573bad760d1073f296dbbef777bfc0d3faef8e6b73531bdbca080c965dc869e9f)
(br 123
(pk 6 25 0x1f6db4bc25f73e8b617c4b6373817d0729c9cf2e3511b7778a56eaf1895046f7ec2a7cbd0d075ec9ffe110bb74061f)
(br 177
(pk 0 0 0x0)
(br 169
(pk 4 8 0x4f907c3c170bead989be03)
(br 210
(pk 5 14 0x1af26a09ff338b6b235e71aa2ba42fbafaa0a7ddf0f91656f3)
(br 230
(pk 0 0 0x0)
(br 119
(pk 8 27 0x338fa05c8c5cb05fc3c2666dbbecd3249ba1c7c34bdae017e59f41dab66eb38e5e8896232d8f9006dd5b90f51c924cb71bab1bb0a1fe00beec55d5899cea0d8a24c6eb74a7cdf038c666029b174089281edd150c629105de4064a6e36b854b2ecde750262b1b275099a8634844b8a9773aeda681ff2f4e592dd2103d5b1524977e489e7171897e00945f31e5a8bec15e48ab6796a2db9c1a0be0d0b908deeb9a457d1f4c7ae562b60dbb029d67f8bef24417da208dda7f35d2635bc527d2983be65da2f53fcbf4cf6c1cddf7c391abacdf09a7d7a2d9262b8d06ba8f8adcfa7f6fc5b25ba4c6b35f)
(pk 9 26 0x511373ab6d180ed30b6d5ae7079a030a31fb718bf30636c2b4cc1b4682fb12501de6c5dc696350d4cc0577ae7306cd5bac892ab65132e98345f9a9fe26755bf18fb03adcd6ee5620eca03125417d81edb719834cd2b6332d9a12ffedcd26a0d6fd04cb667c56d3f74d356dba036bf1c0bf76f24b12475a4acaefcccede608e72ca43ffc7ff9a112c3be99a2f24ffb066a1ec45f57da6f2fb6e81eca578eb3dc5cf2c62bffebb6e99d95248428153e6332a4b5c250771c06256659f5e8239a495dd80e0963ff27ac9076bed817c0ecbea5d8ce8380dc724bcb6cd4df02fd4845b7d98c16b71462e17e56a99834fb8ec0657b8eadb5dbab233b71d99da4a03b6d47675f1cd52a8a305f590969ff1a2b257dd93ec6286bfe0a60dc1b5c172bd650548c4346f117fca403a592b17fa92b99aee7d8692cfb35d6959affc561e52cb4cdd4d3e70492eb6093516dce17d88de0941d04eac60d1f)))))))))))))))))
(br 165
(br 95
(br 154
(pk 6 25 0x8f2c7ef734d54962731b6dfe1883376650b169a89521b241af74ef5138bbb18bba5b8d1e5d818a224c30ab18e4aa0b030c93908ee0ac97de19ff2b8dc17d62acaceb4715d07)
(br 158
(pk 8 30 0x65889a8dd0e3d03c96037dd79d3618890730e7f7987eaf107078fd1304edd9407683eb8d6e9b2c3e9f7992c95a7f32cb1e099e9502d2fbcf8c656e0b6b6a365d1ade646adda21072aae65ee92b8d92c4e3d9b9a669cbe130375807bbc6f5b2a61505b26bf19c021f7baa61740f77a0e51345e603eb6cd659add68710732df2b606edf07ce80b8078ca2e05c475aca34f8e6e623c6cdfc5e34c02fd1189db30a81e137790712356981986f16533bdde406bd46e7c714f8f2cbb05c5f3c81c779ae9b2cb61970f77bca3d93c617c58dc56f4da32188b2e75d68735f50f11b9a2329f34c647de4a82e03a563f24bdc57a0e154b36b58f3b775e60330f874eab6eb1eaee13ff9778999d965790dd657ff3fc64dbcb1254e88d6e6ef57b25747)
(br 162
(pk 8 21 0x164f25a490b6de336c8dc06671e887bc643546e63d5962ec6e95b2d8789d0e6b1ebbc5a8384392ae0c8af2d4acbbadf7659796ab74a20d99cae4377ff85a218b50d1cff11259e576c3fcaec5587837ab5cff4b08b7cbb5dc0d553acd8736f1bbac3207b24bbcad0e20ef33effcb4cd5be8e2601a1ea6df185e6b21a5f1128e965ddd659b7ba8a9d95bc37ad8cdf21b2dea3ff85a75ad92d072b9f6645823351b3ffa74c457e49ff3f9f6311196bff34bb65bfdaa08d4e5f0ca36ffd68464ed7336b611d1c6af57b)
(br 170
(pk 8 26 0xc42b8dcebde84425a3f259e4374b0041b517b83445d3a7d6562e57db24917e58f4622412d22108bcdc54c7795e9a63c35db6732c77a1b789c7a032b9dfef470abadee1d1e95ddef28383ec95ee4368d9dbbccda3b2ff80dca896d7066735d07248c57706bad0e0c954b6d8fcd625dbc13de75f71e817a38ce6b59d84bbc66dffe2601b531905cc59d96947c901ac906cb7c94731f45aed6b4665b5996440d6dad83ead8b4c909f9218f7b)
(br 190
(pk 9 30 0xc91511fd9d3ef13c5f7de7798d1c2d51c8fb7bbdee6b1df6fdaea6269b2d1e372de4e69fd81bca1934feeeca39f592adfe62d83c7532f1248f119312b96afd1e9d79b25ee4423f96b1fd94d61d28acb25a0f1965d01ec41a01ed02dcbd3ad996cd06b0f77a3caee841cb4f4ef01e3715577fac9a8dd3e3b9f4159440dcd9774ac3edd6d989ac19f8c6edd6d8928cfaf4ac622e9132c440cf7ef1ea8eff1ad6a9587bfe646a1a08e582b35a564b33b6d4731c91a938b234ffb53346e8f28a6d9907185e4b107036fcff32959ac5b06aa627312d2dcfd31018cba9af23f62626e088f86e4b3fa4ef29a4ca013551dad03d8635671070d9535ada64c3ef2ef24bbdd7b95bb796fff3bd53190e589695c5809ed018b61d35222d138dffb0443e9f01db797d422d216ce865d59ccb491e8ce6686dd53fb6ff9b45ac4eb477b)
(pk 8 33 0x6c2106df69d954fe8a3618763c06d36b8d3bf4e517966db02eda2d3715ffe09ee8f4b7d1dad1e2f3756187caa8e329d2120e3d7783cae0a8566e7ff90346e3d256a3e5de887bd446951e6c0f8e76c83bcc51a5e1d6eb35fecec1a5bfbcd706e3cbdc31a88b6b4dfe08e41caf77b49de0f30f752f5ba0f06bbf2cc3cf4cba395daa4e9de0fc0bc1956c47a9876f258239a45dffd1e9590715f83d5c56fa8ced1e96fa39de1eff96857adcefb8626ec78cdeabf4dc7a5effa8eeadaf607d961ce760366b0f4ebf5179ad36162d5bde28f7f9feae0d6ee534dee20f8781e0895352bdad79a49087cae3d3d9899dd1ca39681b83c26c3cb0890751cd5e4f6fb4b0c8ee0bb0f212bbcff832d4341f75dd67))))))
(br 85
(br 139
(br 118
(pk 8 29 0xb4d909fe12445f47b4c2cdd2185ed6a30a15cd05fcbaf71072ab45e621bfe74698557d178b69bbcda8cbbb12cc03510aac434e0c0145e3f21834d6b779344d2cd69bccd7ec031777991b21505f6d235b1fd3fc2f86c1a6390bdc72fb2533154de4d11f945e7c66929382f8242bcf2c2a8506f48ffb71c76061d08816f7fd1ef7d708d4c9bd6bcdb65781e01d6cd7cb74b1813ff0be0d59799a2f721b79ff5fe8fef)
(pk 8 29 0x32b5d074e83b355ba71f7bec259c462d8342f945baefb78b4036a77e6937640d1f2de13e38163ca8060be11c4402efd2a394bee0cdfdbb460191068125497b5a2e430a3c4d7132afe97bba5becff82a670b5b055de172cda0182f793bccbb8d36d2aff79bdd676c374a2e226de0daf0a0d2a43d653ef70f89de65dd88b201f1ab6b777a3c5a4b6d8342f83b3feb2561e140bba06b17d957b82fceade5dc59fe2a63d21686913a5b11dc19fd47b4daf0a1743fc2bdc4e1f3448ede345d07097fefd16cffd35dc031647cf82c97b62585d90a806166c7a2464b0b028bec4ade17787705b45962a57acf480a4b630992989d365530b52bcc5ad21ab69b826226adb56c869d2359dbe4032367939ff799e4073a8f3cee95adb20e79f733a1))
(br 143
(pk 8 22 0x797f957b93f3aef10716dd05507bb0aa2de980f4f8d44dc761753a29b2d1390bae8e4f86813473447e2d0baada1fcc9d1a7fdec7b51702747c26e9fe54b334a75370b64ab6bb20eeb65211abe6c8ce9d71deea9a3c29de7a20d4f8288b8c265484c3ba113b857fcd321098fdc65178d815a4c775892ed6b9ef468d85d036c8f7470a9ef5aca9d4d81e2dffc2bbcad19d0719c3aadbc88b295a9d779074251de417240aa3bcfb815e43ebb81d65ff432336d76112f44eeed0e556b6cf9383136503c2da395b32ddf999cd6ab7de19f0b5aada74a976145f)
(br 151
(pk 8 24 0x7fbd86eeb28e42baca3b56b8f662546284623e02b1f2266f67718cd8c5a215f37b8a3cef787943c94d8acb4c7e6ac5d3607bddde7a7977bfe7c0ab2ef1e84cd49cca6a052a83841c481947c261a3c14c5c7d9aaf97bfe3da768e07dee6d9462a3a128e2ace6bc55950710fef1298f6879ebdc05ff65bdcff628f5feb8c0f0569b64aad8eecd1387c83acb0eb8540b3a06f323)
(br 178
(pk 6 15 0xf66d8032af6f32dffdba093d216b9101e42462367489edba24a0bbbdd6cb0189daeda9d637b977)
(pk 9 30 0x164d852eda22cfa6a95e67ffc2d795321826fddb56c17d07107d319ac1b176d85854781671ba32a1371a564354c0acaa079fdaff6bdc8855bb5dc4e11fb0277a169b03d975ee1f56c83db8d192c2a747e00c3a54bbb2e89cd4d14ee14d85483b8d2b2ee2c2ad74acbb81e9b21ec5d3bba3443a3e8dbdc16ff107130508ce816a65790d93e4052b5b6301a1412fb718b6a2b1f90dad2a8be5992ca2151ae14b312571858befb22f72a63e0545f2364d6272ee42c42a17c247a63019bf7eb8c3eb22720ef706f482a111301b270a75ba0a6a0793a851b56deeeb20e4636c07e122e9cb108ff6106deb2cd406d7a74af2aad97737e613b36d7591f90721a56fb5bc3b8c4e3def07b0e0a4364b75c66b7790bdc3e5dd1b6589e8e017ca74d7da03c943fd591ca1c2305658e4259d80c5d3cb59e63cc3f312e6665b5088b0e42f90ac835e56e6a99dd87cdb1e48caaecd5a635119fbb5d784635f311cdde0c842d337980c3ff67936caa3c85b41a4cdacac17d2019e80b3bfe2beff75b2c3add01b6617f082892a361a65f9d66846a6f30f25708f3875d9a8d81edd0ebec494d116dfa4ff9756eadb258c0a2b477b)))))
(br 80
(br 158
(pk 9 25 0x2d9102e2659861e95dc7a17caf0502914b3a5ac16dbf35bbc6e95d4c2b9605eb06e7e16cc3d39742335990a90fd217f5a4305b2a2c8da568f7b90c3eeb6157090590ddecb79b5aad81e0a190b6bbccd68583b4bf855b0caeeca9d30cd864447ce0c1eef2a56de55c0b2a789ff76670a6dcd81ef71e42ce89cd31f79814d72bde78bbdee8f0b6b55c653dfce98887d7b5b275b63b95cd60b87de79637da2adaf717ed6855ba74b316c2f80e1f11b7e5146d96154d82f85dd2b703c3e655b4cc22ff2091fd30beff3462cbb90c87e926d6e265eab6079fd31c1fff19eed61780ecaf7d68dbe9cbc26b98623fb3bdcd3f25dc2fcd81e656db0f71d9fd66875ef76ff0af49b79609289b423a17e998e237934fa4e32ee5b0a00257e36cd3a2c6fd407bfe1bae663e9a742a191504e18500aecc2258985b0a4e92d845953320522e22b2193b920b17c05c292c8c163e6974f9017e414a86e120eff87d5c0f3c86e07aecd3ee6d1511f5a0e6d8f5761f75b8ee3139771ddee8d829e6af47)
(br 154
(pk 8 29 0x3af9c23d6b40f2a9e8aab0c6e70e23ea2fcae542d88d92f717e6f95e360c95deeb2c5acd2151275cb18b0669a1997c6df964aaafa360fea98be3f0682343f927062a385de8f34bdd2c7b6115311906ebc30aabdc460debd6090bee354dbf219fa2fc966975a0e6bc39eb16958aa2a8be45e46df89c1b8690d0e7b8b1a654495c6dbdd5d5fc910cee0941c62d21d7fc6e33760dcc52c4e8b6b35a1b95f2caf84dc71176583b77b0c25e256b253a017b45d0e5ef59af5cff310b157b0c9e850b34b1fe3706837550aafb35c628f89af0e8f619a462242a460dda6d62583d9234c2cebdcc943e11fa8389de64ef59e4f577)
(br 162
(pk 9 28 0xc22a44114afca36f67ff8b3594513da14e896425a9b03c1903f6c237936fac332b7b1ed0b347c2fc0143bad845823f2adab84600bac9bcb5f3c84d94449dde64bc9a4ae2d41cdb2b8dc870910ab8e40de6c3e41c5f8b43efc460fe12e0c1ae345f9890701d3301e3fb62b6854439eb06fde153586e641baa83e8bc1d907653117e16f2c933b5dd62609ff984f45de16481e6bb3b5a16cd4e9d6511f0946defa9d4ae7b0b52dd627a38556a3090891b2ebab1779a6dd657952f6b67fe13fcd2838ca742b4703c7abb864f3373fc7ec2d68984802552ec1e1b87cc186bf1c3f84c1b354762ef619160b60dff64a1d3a597b0040f6180fa388de261f78aace21891396843425d8b0abdd6c392341717f5dbcef15d178aec4546e1d6184b2b5abd34aec156dbbc253a372bc63e51dc11cd5672ede483b442a41d2fb8e42964e945d7470a9e9ecd70af689444614c83ba989a4dccbb0d1a50cbb7e8839fa9d34b0de2f25dc8e116a944aea39aece7b57eaa05cc8cecf6a3adece421d08dfa57ce483b2d4c00576725151cc70688c838767f18995faf16199ca224b78cb295517f5ff85)
(br 175
(pk 6 19 0x3ed32ab7995dec3339ec28152c65da64b322bd4db0b0c9632cbab782bdc83aeeb22cf1834aa13316ccb3ea1c96c0b472b9763a2d)
(br 137
(pk 7 32 0x1ad2a859592c5de632afb6a590745e1753a9b0aaf5eedb3cb1668b6cecd632cac90a8f0c89438cf471c8975b3ffac137ba3d17a1d5b3f3c84869fedf06e1f09b5a3241d5bd316f2a396919dee0f04c1cff85bb1ea56094ee1)
(br 170
(pk 8 28 0xce5477596da75aec3c1761a1cadf7a8874c725a8e3d20e0b990a884e157d94d3fe4e8a827fe64ab9a7c8677fb8ec4ec94ebbf0de4aecb962f4af582675428db6dfebd51c54d268d9ede5bdd65a7796f133fc27e5d62d6584868963ce5e11689697d6ecb6235cad1cd7cd03ecffe289a5d6cedaf005fefd07dfe00eb459310d114382fc603497975b0c269c7ad6a7f676a3eda4735485d48dffb34ae3a4e87dff1e61897b3cbac5a860b7d5a3479a486db14448340dda0ae8d2c517f83745fe51e69091eb117b6feb3bdac677fbca3c9607bac85ec091be8b8c68e345d45372aaa68f348481ed76d96865ee2477bb3874b5d75f06ec933b518f72813ee1b95c54ad65bbc5a8385)
(pk 8 28 0xb2a268b8397f91fdef2cae6b9a32fcc3f45c292c9d2bd6c1bd494577fbbcfd51c96c2f3699fe3791c56fdc15961f7f4c21f1dc8ff37b4788cf23ab680bcdae8f0faf423ffb45faecdb52503d865433ed1c9071e887fe1caa9b4b7945a1cb4f8c866b5b82e15336167fa5460505533dbd55bc39ec3e21a5a6e0030e0badcdf34f8c65975470fac2fe9cff22d982a73647eaa8009c96c5b6f2cc2ef4de27e8f4feeb829823a7ad35fbcdbd4d2ca7fcfe054b144b6c37bb256e322d133298ac8e8a26727)))))))
(br 118
(br 158
(pk 6 18 0x3a954fe2b7af371c2ea6c0c9dcec3a15c3c6d85cb277dd2b006547c0c6edebde85b6b8ec65e65ed4cc3ad05f578fd7f41f9790ffc0a1b85997aecd798ab440be6584f4133f)
(pk 9 32 0xdb0ea5641c5f62e7f55f4fe1fd6aea33448995e6122323f05036d00f2c05fb3107c32ebea75a0ed14c1dbec546268968fc5f3a9ff40ec8141aa98b659b8c0a1da1c45d2f5bacbae6e0ceb41b2b08828aed0a85b5c37c29687d2b616b50e436bfe02951a8b1f98aee0b620e24ea14d11f8197bb51e7f5879885d0be3a7f4c71c84c1b74e102f6a32cc82f02b505f324bed154c05225b3a868176ff8db71dfe0657a36174d77fb51a17db1713d915bbd3507697a36627fa11689f346dbdcb1b8229fdf6848f13e635f6c5b7d9fd041cc4361448732f66acb242d03478fc3ef39d089071f86fc28be2d1faaa352a4b05a0e9bbcce9c83909544c39da2bd8e350d157ac12440b1367fc2edbc1076a35030685f73a704ba72db71d1b0599098839fd4bef50ed5f605b53fa31af72e8a747e88389b6b53b9a1df6062cff85467a80796978d5551ec20996907311d79e985505f0a20e5a420606c78fc9dc3d6f0a8f83bb657d5e95bde6c1995b0a2f2abdd3a2d0a93a2fb68880c28fcf41f0a98bad6c13b78b78bf642bb5d611cb0acfef36b48657bdc1e210a92f6d07bec2f98b3b12036b83f5563abe0d67))
(br 98
(pk 6 16 0xf11e2720deba7f3af556f06ff8cece5c761bfe95c1a3f3e55921ce6b6b740a98eea90caf0fffb391907)
(br 113
(pk 6 19 0x1927e560d0ba6254aa15c20a17df6253eea99d64aa728bdd63396ff82ffa2159d3c55c1d398ffedc2fb93b3661e0f)
(br 111
(pk 9 33 0x36d87823bcc7e8d8b53a48e23750a5733b64a3e09cb0e4b78f83c132b3fc15a275b13c66c121f71d5f46d6e9bb0f3fd8cfd7995a1b83ed58bf5316d3225c748e71e1e9b8b50e358bcfe98eeb799b61207bab1953032dfff43b8ede85b9dc7cad2333b18ffe3c130b9b1362e7463570eb5313cb18c9d1dd87b6dff4ad754db2e95c485089d477125eed4da74ae5693f5f3159f19fc05ff0f82380a1f5bc1db2e9fa62db5a759288ececad120eeb782b3b0183b798e4487763bd0077a0d798244f0c60bccec7f2c0aae9bd703e2416ed4e57a91c26622423a998eeb9fc0fdbd4949fd30ff6a275c1f6a85f41c5bc09ff87edc2e8b9854d8196b894fdba0e0db51e37ac726c5f35ce463af6a691d9c4df8811168387cd53196fbd05ed8020db531c638beeb16f2b80d5ff8bfa03fd448e88712c405d8da20f9fdb22be3e0f83ce5e6698e4d3eb96698d163048dd96555be3c41c281bf192c2fb3fd2ee0d6d3148eb0bcc76d4600bac123a475b)
(pk 7 29 0x6e0a183630fd190a8d8ba3f34e6c9bc20d18dae037f9ac77f7478dc648b1f02c38ff0b6f03a14c9ff1b123c428be3185b1b9193ed14ac096cc1ad461588c6220bd602fb9aa698c9aa3e1605f0a566a31f5a1c1db78c71b1dc1e35ffcd3adb3805f34495ef346cebae8bdb63b8fdb53e673443eff61cb575e8373ff0a2f3381e26034d429699201ded91c907))))))))
(br 95
(br 175
(br 139
(pk 9 36 0x16443b1f5096fdce56c5f3ae98c70403b11dc23b7863f2b7b5068db40ab6e711d84b284c4a398e4c8f29d21834aa2735bb73bdcfb323391968633c45f82f121338e463f203c4c6ad6de99aa460bf5c8246ad9e7ee8ad862349603bc8bbe98b655b1a003cfbf19ac71fd4922d349f661bd1ad82f9776184ce417fa9aa0f92ea3ec9c601c2663221582f9aa084d890435d25d98cebad73948e70e00e7374992a3541739d77e5506847d2671dcd23256c5f168186318d6623b1cb4df76e0d01b463189a09a486311fa88ec960317c630bedf90cd33e7d96ade33de351541355a334b7e4117c4e6281218eeae755e847e4aef1698b4c57639d78416345e33b1cb4c85df6489289deedd83ce5217cd417eb7d4ce2d3f0322fb9cd6ec17fc47900d033fb5dcec6f145f046369090ae52f4b4a4f203ad8ad8bf864fe3e31aedaa420beeaf15735fdc623f95e9a57642afc476e7096516e482317d9c863941c4fed711630cdd36b9ae8398368c1595d8db6f264b3e692a3cb19cd643180d6f3545e87e7822078cee4139259d5490d5b06ed)
(br 143
(pk 8 26 0x2ffc8c8cdda2f414f954266dce19237b9a9d2523e97d02d325907046839af7bab6877036eae9191cc964940f94f91fdee73a9ce33de8134a0e348d2c51e41dce463bd079d1767233b464a90bee73aa655d97ac41738e4aa694faa4bd6ea4a60d88de5d24932eb4a5baefff0bb7517ffc2ddd4eb24242d232baddd3471cf76ce0beea6a39b4caeda41dba7e36ef5d6ea759f3aa0e8f73b284b68c99c7f5b)
(br 151
(pk 8 25 0x1042487c576d5b04766b5a25ddf3a74bb03002ce1bfb663e40faf79d76f2d52c86cbb97c57ee7bb3db7492cdff17c89b6ff9f7788399479d74709dce33af0dd3117f9cf68f6bc1a272f5a46ede8c48386c3a2afdaf1f8cf94e993de5b94ff86253cf94a39889c8384a7597dcf2ce46151ac017993b7bad1777d94cf76d756cdb6ee4a0532a81a5f3755f99e8e3151c7f3a738d6dd2fa10aa499232ca39f121da8c65373378fbc8bdce692301b17c655f86447b66747add2f8ffc839004a47e03112add28eceef9f27f27fc5c84a43fd1919c1b17e8f65b778bbde59addfffb)
(br 103
(pk 6 28 0x20496f759313ea7f5df92933b6dd50e97c859d9ad6ea0465ed6e33ab9e47c7b19cd19caedd25949ddde75d1c5775a1cac57ca0341)
(br 158
(pk 7 28 0x77a6ccbbec3c928120e6a0fad387f34463d2f8d38e7e464da9643cfe8165375aa08e4383e555cf66701e9ff6c86c91ad752a576a329533895ee21c12e9953537d928161bdd071e76907276cd3fa1d7bb7502ca17c86fb09739addcac52d69be155777cf6f7a382531ccfdb656080d3aeb)
(br 141
(pk 8 34 0x18e290d8e41a5dc34edfdba9098792db7d48417439be9b344074afad641f05317c17cfcc730f5a4dfd9a493ce0bfe23c7eceaa9b8c017a225d57e0da1cd162e49794ac7fd71e7d83447de137d79de483a7f682f97b9483abf4051e0d11a5624a81517de207b2b5189c7ed3357573baef5dfba799d2f411cdf2db4e9e7ace60976c83e731fb5acaafdd7247399ded956520ed331cd441e569d6b5bace32f7)
(pk 9 32 0x2a9b92c1a2d8c58913491a75c3cd14e95778d4fd0faf6b592435b8bf0aabf390fee1f9cce9326721d4a7c83ac848ea94daf5d92dbaca3933849776b44387209674a6a2b6b443f4dd87556623b623a7d29f38ceaecbd4d2132ede434d34ecbb046ed379fde58fe0e67fe926fb65de52ede5070954722fd184c5bbab3fed34f5950ae55a9ce6735323515f9c65ba5df2439cc9be638749db2574c78356496c93dbdcaeeb353990e5603fd4bb89de24bd787411eac5d3a276eb345fdd8d50d3ac0c07d8bf50192422d22fcaa7c8fe08ef2888ecd390ffdceb399070929198204b240fa5d930daa1cbb95dde0af5e700e8faf7b83e64ce625241c8c18a8e12b24b6da7f33b2a0411ea66a9e7252f9779595c0e65655679c83b5c869d1cd04642a4603138be51c739519a55a608ea3bbe9fa995d94d412e76577caec90be139fc6a7321cac46153203fb)))))))
(br 170
(br 153
(pk 8 25 0x144aba4af15e34a595504d61b9d236c8a58235306cb40dc5f641bedf26de70da1722ef80e114b374cb2a2f288b72ccb571ecf4158f4e8b5d2423d4904c67bce73f088efc90ddd23995c55871edb417389335b7ee67e0d9d2c26c90e83fba8bc4ef44842095e775b24ce0b86bbe1552c1be45119e919c54271bed81a0619ca890d55ebbfce812143bac071e9d06e7a659b6255c05c97c6d1835ceebf703e3701fbc0360a1c96373fea05bbaf76b1f91a5dc7ac324bd17490ba89c1766a74ae870b6dddf47)
(br 151
(pk 8 27 0x104511951decdde720e96598b62f883cec51788bce36f8be52d63fd4483cbe145077fe195335883a3e09f90441d9a2f81c4b7395341d17d6c8bc5517c839385106a5cd697d533e81e739acc7751e8bef66e39ffc839545b0698b2547359aa0a5d3e8f22b0c741e75a739c7e4bb7083a93d98a75de1d7dbfd4703d1ed206e038bd0c20ec982ff21295e93b350ee57b9baff105aec79d3a0326d0718a91e9ffee1ea19cfde3db174ed1ca39f9bb9256d9206dfea4851e68abf4d8c8fc2ad521f910c83c5fd60fb2c0bff60d3171deb9cc35123f9a90dee24ff6e81e7fbcdec3e41c8fe7e8a2c47ea385191fd3e7e9081ed476e433567)
(br 119
(pk 4 10 0x4fd9f39660db5d60366a2f3681ddf)
(br 143
(pk 8 31 0x3a32e994fe9d03caeef510af3b7595925eb1c64bcb75472c79c94ece78bceb04e747f14488cdc909492da8f20ea392dfee7430c3b7ea62db20e55fecaa389ceaae974ef3b748dfb9dea5e4e93af7b2f24df0c864a89862aef2cb433c8a87dde155265a0e5eff9cea221945e7d3178a9f3b2bdc513247ac28de95dde8f73b29be82f712759d2a274c5e2212d4c942fb49ae12a3b3867124b7bbbeb6157497a83a3dba74e49a99d5b6d3f)
(pk 8 27 0x1f66d2ee64b1a4483a360acaa6901a5a6e60c4e8721bfd6547069ac5f09bbc173174852262bc4b16cce2f8a4cb287f05ae8380f6a82fcd9063c57270ca1ba49bed820fe4c9be274135152ba3d081879541daadb17c8fef73398fce74e4824cff66590ce0dee430fa3cce3ff2271bff6c40bed5932c77b2f8ccbd12b90a367195290c84a1864a6fe47a430932c413da0d04c1a2aff29676f22f8e92af2636f80f32c5f06d6c6ebc899ee0f0be429b9921b04512b6df3f04ba51eca434bebd61b68fc59c15bbdf9ce91dfe72147b6adc1af7ada5865ce436533b75b49dab6823f273c99d9bf7d46e177ff43b2b744505f617cdf676274d81ee71eb68ab6d5b59669cc479cfd4074b8353a036490eb69bbdc7acd0ab151c17797784dd2ffeb)))))
(br 158
(br 177
(pk 4 9 0x527f40663bade496132eeff)
(br 189
(pk 6 27 0xa9f502d717e41de68acce078f4afeef8c7f7dc4e6fe362f4a89d1bc94065e911b807de6fd49ec714eb7ce79ff6db466b)
(br 157
(pk 6 19 0x32c8b2e9a6e12af4dd6a87cab0d95eebb01e838a4f411520baddce6ab8c3eefff0face94cae159fc0715fe4b7ad8ae7b3999)
(pk 9 34 0x28bcb460acc18dcd1cdc6fa35e2c3c9697c4951be351c337a8dfbc0feae4a6d779066b7bf0e73237d6833c652a9892b5a60e7c1be8f4ce72f588e698ca0b9faa8e547701ab6bb8a4b656cf177ab6bb47e989646b11e0867c85431af2bb865be15c3ddf2485c3d2b81cef70629ea148dd040733aee1941d1b2b77a0dfbe03791a63701d2fb58a6d768d4730603235217b11dbec3c930e56c0dcafa6a39076199deebb77de4c737ea42a677beb40dc8fe54df4151cafced1f535c0e039b05dbbcc9a417718df4c069f2726fac69d6dde2a0b829190b80cceef185e376d89cae6f86d3efc4785e5f01c494adc3f535eec960df464a69fc095d89d4747e982e3ba2f25eb49b2d852f2676eb4660d1fa6279fcb1df5b61ed1a3641c96755dd76eb796592674adb580f0dce675ff36dec1f054a5ae8701b7ebd28bc8b7d46e07ca83c38e0b2dd7d55c12c197a0713a74737f9ec924456c5de9e5bc5635df2b80dc5345ef2d19d5070c938dc921e6839744b0f45e2737c7cd34b0678da305c83a75e55b01c4e4b5ddfe2bc4ead92d2fa0a91776b3d95b2239b5))))
(pk 9 42 0x12b28b75de41c7a1bf3bad47099be03e691eb7407cecb1f9143bc5deff0dceb56dede5043496759d6444ad4714f7a75967b6eb5fd6759e845ad536bb5a5be084a6989e716c0f9ff6f35bbf9ca4266fbc57aa984869052b3f23c6e65c39052c3f037903e41c0145e553a7b1ea1de6b7d473b5e57111ff59385be0b8d4e84cdf01f525354dae4b349888b5a8735ab61295fb8e7b7aee56dfe6256daf4b8f4966f89cfc24373987eb7b51d7ac250c66bdbfc7a5777a6d760fa350747b6caa6d028db4c6b75de914c94e56ef9d6174f657ff846cadaa74eb57313bede5bf2c4e0e4d65686d6855b673e7258871cd6f06f389c9663b2d1ea9b4e6e03792ecae4b79f723dad0fbc956b61535b96433c4f5eeef95dc19077925776624dd2dde27019e6b6a45131c8657094fd1edaadf2e176eb46d6ecd68d2eef698fcacc18f406ef907794eadebb86e7f8afe29b77ade9d2186ead89cd4fd04d7b7cc8b7b74b7fbb2a2f09957a95d2e0d0567b37d0e78bddfebd95ac89c95a1997449d6730cb1348fcd61bcf82a2bdec51bb08eb4969f07d770a9ad2fb5069a4ff3f21bdcae75f21541c32c5479587fad70dd6f67))))
(br 170
(br 90
(br 78
(pk 7 28 0x1b83a6b03f1c2e58ee8dab92c47ababd02e3b23e6cfa3fa3e7d9118414c75f7bbbe05e3a915da817ac1f378048ff38289d1ea97c47f584d6c7e9fd872ce78107e6d5c1bfba76de3991e5a2933b1f71c5832c2520ba1c07351aeb60a05f51bb5d5c0ff565a755b219abac6f8bc1673168182ea48d46fbd0010ff5420b21b20ee3713)
(br 113
(pk 9 29 0xad9fe5a6380d8fe677f64ecdaf6472ee31068500ff6050361eb71a731da6c1b63faf64720ad389c456c31b8c7416ba6d862703d5f6d20e9241811cdaf01a0290ffd3b5b898d3fd6e43314facb51cdcf7a5ec0bec1dd7802829d1220e0aad1ce37571be46c77311fe6304b57a56a6c28362b6be0df8c521db5c0a4107b5d5b46dce4c6984829b036b80664746d57d6e3bbfd92a7c0f1bab8030ea6e0bccdf719773fd88af57219f888ae11a06a7ac0a610375899df6139905a31bc736ba362d75d791b30969244eadbad3656b5e13dbf701bff951692c9d98efb56cd43ac215c3a37169253624956bb08e6142dc34095a07b54291b9ff85b43212b692c7e295e8362712517cc26f0a1242bccd11bc4ead80c5d02e197bae813fd5d3a04c14aead8dc6898ef08645d3bf045dcdf3721803527ff19874643ea3df8f36eb1c6372229078e6c62f4af2e6e7ff57c0f67)
(br 111
(br 158
(pk 7 19 0x197d41d478b1ddb077d4a5e6574ba1cc748e6a66e583fdf1fe102ccb46c5d92b35e69d61e0b94867aa1d5b5dc37ab60b92597c6019a33f66adcef8e69dc9492ad850a7a8261f4dc922f905d45b2b6a42896c18178c9d078efc1da31e5c610bb66d9fe15a8db1f1637)
(br 222
(pk 8 29 0xdce37feada6e5984b0852ad894aac3960fef7316c63b413c7f04fd83b9e760f291dd869b2144531f8f8d55a72470905d8444875eaf80966ffb2d9db5eadadc4a23b610567396c1fd8feb2a9bfa1fe82fe86fcec7f610f98ee2f3082b4ec2b614fab7a2f4fe9b616be4741da8cceda32eed400cf9af970e8124ec4daf54db464e7b72904ee8e6af90b51de95b20e008fc177388bedd553099b75e9f1967)
(pk 9 34 0x2f835c6a9b5cc45af53fab56eb2591d1f04ffd0e7184cc95b60d6f26cb40afec62ff0e8af04281285f05569fd7fb7c2d2e6688decd56d3ac30e89dffacbec2fc8e413e97bbaf37fa900456cdb13bd6a350be32b7414ea0e479d4aaaf87cd10147c83bb98635869b216e9fd16956ff420e0b9db2c41e7f2bb7475ff659191c18d523fd075a7129da731d81a45c0dea883cdc17ea6f730fcc53719da3b4e1beff4c76eab5d3767622f1e297face0af4107829fca5c74ddbd2f9095c8fd777c41cfad737d2ea9983294d8f8a43f5b02907e3b43924ff0560edb657160302e91c03bd2b98924158ca7cd1227f988061f4b2d02bfc034ccb5d4c2f22f2cdc66fa5c0d6260c17438ced0eae3ff92d53b780d0eef8caefd605011ffdae0553052e9fc9dadaf58e191aa5a1630bcad91115969cc4257bf7ce02de82d00c2ffa6d6f56d7bce5723d847da8cd4e6018d53ae5a6ce356aa60a3fd0de926bed20d494c76a30e9aa4715cbd1f6a36dae66b9b616241406af98edabd350ecfe413993fd907507029a1d799635f2d8e30cd51b4bb5f1781e83b6abe2be7542527d8bffcb71f06fce75ea97367)))
(pk 9 34 0x23c7ecd313541bde8c7853e2f7cc0bfe5a29568fe84b34b9abec222632903cd67447b18b4ff319d46f7aadbecd54ec91d7b6f04e03e70539d48fd1795ad7f5814640a028194b8d1e3fff236c53e1dca7ad5b19a8fad8ff39d7af00f09d656ad3875a8c3f39c7e01ed05dc64305319b04c5d840da8ffcd6b7077be01cc85cc371d6239850480c1e0b1f0371bc0db50eefebc0a40a91f80c448d00f5fd60ee438367d91c29a2d7358de39ade3222eb29adfb80effb6d92b3477408ff0a06271883c87e318d6fdc552cc47ad3e56dd63efb0be9d871c75a305c7ee3b2b4774d9adb4ff5222163f41a43036681fee1f6bdd6d47fd77e474db6db47f46e8f31e701a5c2a7c6f6a356cea0bb8d2fb5c07d620f3a7d0c1ab04d614fce71bdd6ff218fc37b55baaf81e0ad369ba2f17ce73bfd75e77d3b1afe775bfc9d85f1f113adfea40ad4e3e10ee59d409ea87478b6e335196ea5c4e3537a2f7b9b76e4335806730a7fb5a2d3e00fa8cb6c531e3e48e0b5b35a521fda074fc14171dd3e378e6320c8bc2ef83c17d6c6ae33b6a61fba1d1619f40f57c3ef75eb38d6c8a40199b042ae887ffd2e4ed5b614fb5e569abad0907))))
(br 106
(br 158
(pk 7 20 0x34384c158c1addae6b417b02bcd6d7b8fc09cb84a4f842a16838735dc3f5a3c2ff20fd261ad96ed42d0441c5f16c6e58ac97c22725cde0bed67fbd8d246aa67b1bcd6131a61d17ed56d926138ec1bdf6cff706672916e37d735859071bcb15ab657aee14ff438eeb725362edb152c5660d9a3787cd61622e9e317743)
(br 154
(pk 6 15 0x635f09675eeb35815ec0a2c86613f0adbef49d0fa0455070de66e1c91f675afc92bca5df1a4a84bb9a4314dbc2a83bfd87b6f7)
(br 102
(pk 7 16 0x2de6b4a70caf6b56fb70987fd923ff086cad85656d0c7d61968bba0e610fab6167e09c4f5e1dc0341c6f168960757b2500bd3a52e3bff0ee136b951c6afdb107cb36f5e36f1f5ac90a7fdfb)
(br 94
(pk 5 14 0x80e1816774643168585a1bb15bc360f80f7418b486c7a5dd6f1cd1fc20e15f505b6c9)
(br 198
(pk 8 21 0x1b6b78dee338317c5bf637a74736d1fd17e6625abc17d0cb79f8f4eb41cbb8838dc9d1682e9717799ebc31db77aafc456da3fbbb5335e13d68dd688c72586378530cfeae891fdb6afc4561f2b41f9d7d36c3990f926bf35f62cc92f46f62e9d1ccfa2d5a2b50721c2d6e2656c5a398f56e22860b5bcfc3dd6b6d15839be82c030aebbd1fd41df6c9521ceb7c70aa4ad89883938730b7b02907f443fd250f4170f192ffa74f76f0ad7b01992cdb0c77cd605e15758a428759ac71fdba20f79ac5c45616bf107ef151b0f40b5a2d8f23cff6ea9fb30c7add6a82616158fd79bb921b)
(pk 8 30 0x13a8444160bba21803e0c595e310a2237e68e63af74cdb72587c4585ec1f7d06d85fea99ad4406378895eeb7d90c7e345536580dbab7856bd022adb09ff6f0987e6badbaff7b1fe1585b55f83637309ccdb2a7c18de2ef40dede0328badaf3f425050471bf3431a7b1467d3fb92c306cd7da1d18e0d9506e7b3636cf6da57de8590d9add4175bed4985af6d829ed5306cfa3787306f92c3ccd2adb3598592f608b1b7bfc0a2f9fe7e66bfe36a26df5bec4c2264e14f8b66aa99852d04251a3b4d604f375e2126f7ad79ad833fcfc16a7fbd2f509aac301a7429159b63d161b20eb5e91f6c97533779fa6d894e3e3f83e6f06f533fa57ad38f66ef1ca47a2de7b16e485d326a6521b8c7f9ddd2bc576cbd7f41b0e88876abf569af315b8884c156f150ea0e8f))))))
(br 104
(pk 8 23 0x3fc2f68e12985616b95ff0da090a021f1fe5a0a431fa056f1a23ff8768e16c0446c2b49ae3756daa0b47d5a6d9471f07923a8e8fe09cb58456818adb7f7854376707c375bf24222a816b5c69d6d80f5e0895150a175cec3d84e7f3bd3fa91d1b01f0273a3f8e0f6c140f73e48262d1f1ce5a0662e31e0d033a0dc1b85d69ce07d86ad896b63cd504b4ade61daf661308fc283af6c634af50222e746cbd2a03ded3e1b98d48d7951a850045ec8ea48fec967cb3098daf7587cef2df7)
(br 119
(pk 6 26 0x11416ba1cd11398e0d9f51f851b5bc878e6f348ecd4094828f46161abc3fd6b47379a07fd929d2b55b)
(br 102
(pk 8 28 0x2d24718952977856181e636b9ae839dfaf6b59268cffc3470a4170a4c6812e76ff4ecef1e8185a3e48e41eb628ec2436be476d138880c519076481eefcb28e2c33bb78a306ccecee14371551c96d786e0b8054569983660bcc597840b360295611fe4a51f8c17d6605ad947272b7e656d7711018578e28f960ac906d111c848616d780f6c61ff06e14af3d63855ae1516ff613bdfee34cde60356c4e5a2de14fdad0aebc3e20ea3e59474336add8c2a260b2216b09eb5)
(pk 9 30 0x6b41cc6aa47b7f39e702cdc32ee1b8f4c445843adb17b47799ce68c1401ef4a5c76542ede0dc3b778e65bc8b6cbb8266b8565d51dc765ddd27b86b782969d23b6cbb87a3757d9a3bb5a39bcf0dde8d8773b07a5e852eed721bbf0d1e1d7a2d6bcc7e8146f2502e1ff0285416f5d2eb08ebdad2161798187321616d80c2a372907814d49d969dae57a36e9605e696bc0f20e7f8ea05014177890d5c6437389615d66223b40379a04151b0b37b8e2941db6a3fb83f019546c4e39bcc45b65dc112aef3d1637fe8e05eb1929541c1b9836dd6ca3c090d8cb7b0b8eb2a3a368166b6cc4457a03c4e5801bfef42ad78fc73218445ba7acebcb00d69def86157d18e6c15e76584dc603825e8e9fd23f9ce844ef32ee3e3fdee851b29659646e2b3a15b39adef316b6cc4efa3fba4736851f78ddd663875961f15568e74216d1d6f71c44c5b639b2c37c9))))))
(br 118
(br 93
(pk 6 28 0x53fa528f1bbaaca08375ddb41a56cfcb3f6636b42ea741bcfe08e43032c8a592839c99baf3102cac7d6777dd61f)
(br 111
(br 141
(pk 8 33 0x1883637ce8fc5b05c495c68711623829bad6e62ebce14fa4da957e13358d59c223e110d19d770d47e5605cfbe15111db41a1d06f6d5fb1fc7e6aa11cfd4fa529b4dd6e13338de6b16db4bb84d4c9b06ccc0939e0a0e7d1276cdb751f3357717bb6847e6a9cf5f274b6750d39d9c5f3665287098de00b4c888f04bd0ec45cd6b716c0af9caada6b6421e511d5f8be5a05feaeb3500e0e1)
(pk 9 30 0x2be62e3b03d8b9af1f3bebba1c1f2efd4af8766c1a0fc0dd4d11d3bb66aabe3217dce621366a66efc14e907aa1d7a07836838178c55a9803c5d5331af4db62448262bb9d611c2e701ec6e3168fae60445f1f9253663820dd494059b02ae6a46a0d16d905f7f88be8eb9d8bb8fc646214e7eb08ecda2e2eea4cda929d5f47d9b618203f69d6c83684ff0f94b341a73f54d9770ebeda8cc72b2f43a8f0c6b254e98806bd4903c0efbe1caeec3c9d9b02a6edd2b354efa6df40a0324a6d3a7f8fac9dc1c93737fac87daafdc6147ff3db84ba3a2d2cd533e87d2b00c490a442413846564c7276839d536032ee1ba19fc36dff41bbd033177d87803610bfe68b8296803eb928325110bd5c61301ecc3e412d610376509fefa018c784ee38ec0d24eaa40abba6f5c0bfceda6357c83a4703ccec483677367))
(br 194
(pk 6 32 0x3ab082b2350ed4616a5b5a434131768925fe8bc0c433616938be2d802d3086060dda5506fce06f0577037d7292a90a7421790d6e5dd87ecc2d4c5df044b53a3e06ebca9dbd2b)
(br 103
(pk 8 28 0x12c5a775cce50e0bd6114917bd76c16854fe0102f4e8bc248b6deeb370736f24893aa90c5ede147faa929928b75c0ba4a04b041fcb3185edf84b519a220ed55366818d301854339d05df0fa7f311bdc6cd5bd6ea9990344c821a3d66bb541c0ecde35d34798316c20b340c8d5ba0fa3317bd249d47c321a1336bad0f085a73eb9af87ec0575e73f0b4b721ba88f3835a8c9db35d66b2b30eb4ef8974688557e0d99bce60bc2282f0b674e3a9bd1313a9d60899929f84e85ea8729b7814a4069200c2a18063beb4db958e9c0cc865aff62f96ed6992ed06bedcecd0f905e5e8184d2b1f85f5dc10c2e100dbe055dc97f533888654b9c191d95817fe8fdc67d63)
(pk 8 30 0xc7ad8add7d4825537a449637a1c5acd1b89c5b2eed32a9a841dce6f9cfbf68c6e6ff5e20a0ed4522e9ac6f21852661a38c8837ac6d8be9b66a66ea6ad7bad923f676ffa4306ce85e8dc6f4e82ed9770990fec2d20f1e25f6bc28e397c5f296ba48e71f9af7a6fbfe852920893566837683706eaf9fd248742f8e8b4d9a008d5d61b2b75fb2486ffb840c337ab6c6f54dad094bb90c0cd38f6306adb3a128de0fda629db05c61feb5530befb648839bc5a37034acc81bb69373a0d85bcec93fa0d67662e6152e3ea677b61fb181a56d7f718fdf0e50464febbe523e050bf6f31)))))
(br 102
(pk 7 30 0x2b684cc5c62d6bda8cab68385f06c4b62b04d8d1aeff1206edef417c021076b7fa09ea873530e46e0296d8e5b99d9c87db55f31c1a323f2de565bbfef4bd17dafe718e6bf8b19f606c5f6d1931cf9fef171c73dbb5198e4ed0724835b4c317e472a7fa18a7ddad)
(br 111
(br 139
(pk 8 32 0x1df05f1f39da6ba263a3c53ce0371852b4b98b7238757ac36b87c0317d071072d00dc662c32582a1d6ee72273a102ee8522f82fa0f6437fd44aca1dc66df3b539d5cbd334e45b3e295dc22e16a90b79c341f07e0ebc20f23abe9bac6ac9a7b5af35f10d50771d6ec2132925a7cc8053120a0e3991f9c922d97757c5a9f3534ef4ad0f9f87e41d1ebd068c8b5ba0a42c2d52dc038217cdb3668891de3045cf668f4ffd4d1a3e5f04c067327f3681a58d56fc6290f9f586573575cda92c621045a625d54d3a529b004772b8b464251a2c449b6c63e31ea318daa29af97bce6da49cf1e91c9b0bfe2738d31f12dfd9fb)
(br 124
(pk 7 24 0x3556c5b75f7e7f0324992cd92d6352fbace989a9aeb7ce8f15b03bd0a9b9fe68ef7088353613200704aa2273af13a2252999bfce97d5b2d2b64dc13f590e67c82db24b51b0d84c70ebfc9db8c445f2f4b71dcd5739589fd5b6a32a9a7c619d676bd391fa5617d5a3379daa3abd4db01f38c8f8739103d7)
(br 97
(pk 8 26 0x1331d6764ac95bade844b4a4fa2d8445f4136eb6da350d05f3522b1c737c23d6f59a7d295ba6f09d4060d3ea0ebc9b5512236be6da66d55bcacadb1235b5bf0298bed71cc64392d1447822eecef5e004c5b7acadbad929159b5d4635b2b67ed78b5d77453af12f42f9abacafebd5b030e549b4132b094a4727d419b0cab62d6d095d47e60c06618be0d00504d55a7e7256ae3c469daf068c94bfa6b80c0f57cee6573ea0b6cb311582259f53abea745bd653ce1d8f2f4e38774df8af45e85d6bb6d79d5b60acaae3115b92e9044a67672255f13b06c78fdd6ad014ab82bd1b6d2b45fc73adee115edc65c6e70b9db8a4e6eabb8969fda26929a72ba99c66a7e23e7f5ef59a3d763)
(pk 8 27 0x2561c9f64fe720087368a3cbd91c28b6131892c5f0285fefbc417e7c1a24399f825d2580c2c1088e6b7305e82493118e4bae29eb57e4ffc71c18532089a97bf6378905f82e39f4a4db95abe0e868c8fdd65a416a9d5b64ad0f12bdb9fc53d65b9dcc3ddf0d2571e4ad9ac5d3e2eed11f6c0e3370fe3029cc468bed70e6b762e52960465614a5ae6f96803e9294b2e92cdf1dc3b257c73352488e44950e97d3e6f9ad975aeb2da37835d4bb9abac234d42de81803bd3532189242ce97a7f4df57d0e7fd5ecfe16eba74db4ac06d40a64b78ffb0775e81f88e35dd0422066a7fce41089afb639a09f4aa5e8cbc4289c24acd1756d889178770e7ff5c77a6ef8fc920881baf8851c7c3c079a1ddc6db20c3991e29fc0db695e163))))
(pk 9 30 0x7055f97c158ee8fda1aaadf93b6e9d5aaddaed69c7435d12df8ddf02dbc3e0f94a07ac6b363595fb806f34dbe20695ba98adc63d6dd6b8735bb50aef87ffd92b7b5bce007ffa64ed634015d12d3a0a6e8f0e80751a01f885310f80ed6ffa6fdc4e0edbcc8b987d336d111fe3b84651e3479daa758cab46ef3b8da375add2b3f039f38561fb10ceb6f9f59325ce6481853ce15ad596e8be0ea563510e08cbfdc63e3f05ddd6b58cda4be24a816badc8608e5685f39f3b0a0518e0b08c645bf0ef9217c11c0c523a3ab5f8e41783b409df8f2766a0ee08e8f826a061860f51df702f81cf8dfa3f2eb8ed0268a4533069984a6368d3e17cd6b7218ee20a93bed4c1bfea7f6b8c481427ec296a0478f1f39df764f76248ed5136176c6e3dc0aebeb04d503e0792c29b20891847db415a98877ef9b4c8070203a56b3af)))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3.result
