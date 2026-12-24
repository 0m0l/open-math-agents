import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3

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

private def cellTable : Nat := 0x1000468001a4000ce00031000018008b1ec7acf6bd5000f83d2f4400064f3bcd000ec3caf21ee78cf7bc47c1e18005b9e077e0007d000df800449dc76ceebb5000ac3b2ec1de75e0017b000d53aaea400178e9ba500063800559d073ce8b9c759cd800304002a4e5b950002280005c0043a00214719c538ee24003fce1b8500016800099c06fce0b7c721bd8007f40022e0004a6e9b9376dc1bc6de000766d9b58002d1b46ce000d46c9b1392d8400302000e26b9ad8005040027cd5b550006280027c00350d3b4c6a1a5352d21ac68cd7b44731a180028c0036a00065001078007819c66e001ea6699933acc4000b8cbb2c679958006999464ccfb25000a18005a19063cc8b1d000b38006340035cc5b14631898004c400278c3b0d000a730ac218860cc6b05000f1800759805fe001105f97d8006c40024a00041000fc2f2bc40040600221000052eaba1765ce00225000062e2b81725be00209000032dab616e5ae0003a5a9692eeb417a59cbdacc5f1658003ec00114b1ac45916180056c001d2001d3000ed8001215c56caeab4579598006895855cafaac5815580058400342000ec549512a6a84002e6000da5394d29ea615452cc0a94681498002b40011ca3a8d000c580021c0037a001c90002a282a01424fca1a7c5113d28a9e40031e000a04e93980032c0025e000730003526a9a1364cc9ba644e131276984001ba000e64b92d80061400322001b24a9292569412c49e001450004d24a9240034a001f300011800014000120010b0000023a8e11e46c8fa350010b2328c12045c90a2d0003a22a8a4003cc89a25000dc2228812243e000d24390d2468612642c97a15000cd8003f90841e000be41905800294001ca001fb00108800819003fc809fd000fa1fa7e4000b07d9f4408f98001b0f83dc819ec410f580029c00174799e50004c8001bc001f0779dc3c0ed1e2760f43ae00197000c31d2744001620014b00027800140e438e00046388e180010c003bc6f9bc380dd1ca6e0e636c739b5000bb80067400106000f4358d51ae6a0d834c6c9a43a8d12126814833e00183000e68001e0cc32e000f2328c919a644000be00056318c5800708c430e0009500040182600c22fc6397d00077800578bc2ee0007100109800830b82de0002a2d8b58000f8b42ce000602c8b1172584002445795d000ca15a560ba2ac5e955000c48001ec001e05394c2a0a58002ac0027451944290a18006b4000c60004d0001080089c004304d9350000d8008a4000284b92c260951324a09c24e0020a248918000b89023c4e91c2788d13e46400268459150005980046400122001ce2188510e4208820c449042808115240400326001990002d8007407c1ec3e8f41f8798005fc001d43b8ec1e0758002dc001b0398e41d071800794003b8378dd000290da36400218358d5000ba0d23440019c338cd000498006786418e0017c188610ca3007017c3f8bd000578007dc0006a0001f0000980087c004342b8ac160550b22a05a14c2d8a5000f7800814000502789c1404d0a22640038c25895000440922440012c2388c170458005ac0029821884110418002a4000fc1f87d0005c07a1e4001c2001b70000e8000640001c1b86d0000806a1a0380ce000380c831800094004001785c0c02d80072c00078158540b02907214400376001d40982504e12400382001c50001b042104003d2001ec0781d03e0e02206c118340e8190760c04005e00165000ae02a0a4002c6000850004e0220801203c0981d000bc8003080c02e000cd000a48004d80801c0480c0280501a0201600c2e80433801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x1020000508000000000000000000000000000000, 0x2596c8a00000000000000000000000000000000) ∧
    ClosedState 279 (0x1020000500040000000000000000000000000000, 0x259648a08000000000000000000000000000000) :=
⟨(br 134
(br 154
(br 127
(br 86
(pk 6 20 0x1de91adc2e6a8347e8994d5af731844834a715bee3517ef20cfc3affb4c1c073212c1f2c9bdf98f463599c07930d7359b4f)
(br 110
(pk 8 26 0xc62e3fe2e54ffbfb7d0b72dcd0793d49ba56eb335ccf547b8b83996b665944cf91ccfc176b07d49bbcf9fb97affa366b1734d157c151733c0f38e0db9d8e5f171f82f0c73a20bdfe2f9f4ab6e9186a636f2aa46a293ef0fd6c6f8302fde0e63969accbf22705cd6071face9c170ccaa73ef59d1883fdc649686d71fa9ccf33a8491b6bcf781aa82e6735cf92619f233c69b60a6b4f81daea95b15e45ac71f8c8625965f43308efc1f75d235ba8d542e6f19d3f9e76d4e6fba71e3dc732a5f63c5d0cc7d54a2892bcb32e0cb361b9a2db5823678f28b112499aa8d73bbcd737d2343539bcc926ca0cc281d97d14ebee394ec72acf9b)
(pk 9 30 0x2cd8a0e5396845ff02e5b850667c1ab701dbc4b9189b2d96c9923f2db699ee166bffa4decd8ce9126edd078ce9a9df8e630b8657ba8e3503d1da7af5597fe381d82b3cb64f9ef39c97deff874de8388d350b9360ed62d9acde9ce8d8347336c5d2af936498399044c6174691fe13aa96f2c0d5cc96c77ba9d3d69e155ab46f31af98eb924d97543591a7ca2c753aaef57e52fa3b55b3cdfde4aed5b95a31aedeb851da4622d73aad8b41acf3224ccc8e5aa97d3ee33f9fb06a3b2b58f9e1a8e986ae1ac0d6e1a86ae69e21e2c3ab976aacab32196b18ce64f6f3dd2926ed15ae79e6b71a466fd11fa974e5b1718ecf358bb2cbd76985fc9467129935e4619d49d17ccf76334d26176f128d4de3a7e9bc9e1d0466d03a7652a0e5545fee35f7be9956b53b192b5cc5f9f2b528ba34f74f92ce729939d06cac37d4fce749afcd9f89159828fd1b364bbf0d3355f516598c2e934f93e8d8f)))
(br 117
(br 167
(br 108
(pk 7 17 0x328f6078e6bd13d0765f4acb12aaf79eeabcd31e0d0cb78ef7b0721da73b598e01f84e965878d6657fd56c525553ca32696b9fcfc072fc8c4b3db6ce60e7f6132a47dcb6d565ba4130ffee94f21cff7be88be9e0f92b5c7e68b1ca0d16aceeb27ba7147f6f3be466bcf)
(pk 9 31 0x13e07145e55fe792af3dd73f816ece8dfbb63c3c55e3e2c9e4a2503b498e876639873bb7ac5f3790dd2d60ff652ae1336d0cde7f32bf4ece83fc9e0980e5b4e3faad0ec8757719567e4a09947b40a647c20df2bea703a192a738267b49986a83b0286c48feae8ec1544c2febb1fc7c024641dc787b140ed8b5f4143d6b16a8bf4deb39be3380e72f76fcd3ff9d73d04cb921fd23aeff6162dce972e904dfaa2f74f40fe4d24a07a6f513f2c2bb5dc97ab37ebacd2a71cb4cde2d7bed8d6e643e8d264f628cc4a2f80f666fc742464b35dc8afda63a39c835945fc3de35aaba54428af83a59f6df80f37b1e81a53da7ab384abef2fb1fb9a7c3f1f5193c13194cc881f61efcb0160e7ccdebe03ce701dec5fb317e7cd790dda3e34fda44e62cdfb8eeb7fc0bae899fc33b440b6f273b99099f17f4fbc0702e1e131eddf461ff04fbd4633b7e3f1cb2cbe86573bc2cbd37ace94d37d9282cdeaa9efff7487d57273eb9ff5f768fcde55e8f142d4f21e652fb8c3e3f09d8a6f516bcf))
(br 171
(pk 7 21 0x38e1e052d7cdfc87c39ce4387643daf3d17c33c70ff39d8b2a37e8a9c0fe739543eacf563a0d76e353a8aadff21c1bde151be0583673dce6394f0cfe2719f39f7e63aae8dda79150161e958f670772ccf32eb)
(pk 9 30 0xaea2ab67aa95539f1d8459a969c91a3169e64d07984ca3f2a2fb0f18d6436b345ac2a72b947f58b4693df6dfa56f614ed70f678b5bf499b962c4a0e83d2b818f6161fb987fa6f98294f962dfcb6d4f230657b2fb8df66e5ad2b57e533ec2cc2e6b6b7e0741e43d2b785731d15e4caf50501e46aa0b255bf794e0595dc6a283d465eaed843f4f29cabf4c3964e765f78a7c20e53a529c3a8ec8a3f67b7aaca76987a652519dbf3728ed76ab63b3c651d244fc139588b0531edc056f919068bf84137e8fab76381cdc80eead978f7f1936cde4e722b7c19bf94c457949ce43fc39e49c02f2f080f76a1aed9e3f5ba8d7e37cde9b552a31dbe45939d299e03e8c6f92a49d44aae33bbc3361279db6ec76595c51c21477e5a3b01e834136d8cadf1661df827e9b7c8cdf9bf91866c5a3b41ab76592dce2f98b17e8a772c12dddcd4ac0f0ea19aad1da0d0a722199f833a3658278f27399e7ebb37bb546a2ef5ceab8cb2c04ebc23fb4adf9f77f972b3711bbd0a92972d2bb21ffaf9acd4f5b67343619dbcfba32982c9e9f22b2d8a83d2691b398f35bdd0697d168fa2aefeb)))
(br 157
(br 72
(pk 8 28 0x83c8693879725b35838da7785816188c292dff2e41c7e83d6d5f29855c1c2b6d8b4adf305b14c46ad5577a5ce9b7e3cc3cce1f8db39c87b982607d344d6d19cfe5f41edb797194d458aad7ba7a098da63ce739b2ecc7329f4837e18b88b15d07915ae7f379dee61f71a8acaae099fb4e5b21ace598f0f319ae171f87d4edf4c9501d2659a9ddeabaadbb8ca12039f87f26f7176fc671a60ea6696d8269ce73fb0fbb36b2e4f603c1edb56ba554176702e3685d18170acf43144c7683239dfc3e95a8a9c8764f72ae1e6596111fbd18c789a3b02f4d06b2cb4252bef02bf9b7d3f1af7e05d9cb3c1e5953eb)
(br 77
(pk 7 17 0x18d145771b6c7d61cb55ddacf36f4c8a632a0380f6999273b58bfbf02cce7fc3e5f19d65ccf99f8e76707d67ac39e79ee16038f83f4e3de768a0f98f4ed60559c3f572cbdcfc759ec24556804a12ed2ffa77fd572c990f833facf3f1cece54a76317)
(pk 9 32 0x76b593c0e93551169cf8eabb7d116077fcfe93ab29ba5f6a307d7d446fe2d2b1b4c60a01dffcfef0e5df6e0f83f8eb71fa8f58d7637ea8993dd8e33842f97ff7a8f0d3b7b9674630b88afe5e87dbc9cfcd21f5f8beb7a7fd4cc7610e9bc65ee7f1fc1e145a8c3c2676815bd079b4207e56e568cdf60729a8c3c199ca45acf735b6cb6535b433ffaa4e77301e6dd2358da7f40df31c97d0cc6507826e939a7a8c9308a6ca67b85d4eb27f6371182e1f7341fd7666169acc22da7de75d9358dafbcb015efe4d76b0e8daa76298e5545f6a3430ad6939d4c75af8380e8ec67bc31e9e5855df844e75987cfe1d610f4a7e4f7360ae54beeb4f1ccbe879ac6d29b4d22cb34bbecc4c1975eb8abdc6bf58c84e1d7a8262a731f3ae76a71af0f7be107e6d645b445fcce081adfcb59cd2679eb8790f83cf603fba45d275d1b6d964f35cad9c65f932ccb636fac74e70eba5fcf2d645610b9ecd2fb1b77e0b)))
(br 162
(pk 9 29 0x110f9acc7c9b1eb5119b593ca512d945b49d9c2e2ce6fc7f8fd59d7d1f8bb928c49264a24e59d541d92b329926de554973c0ce6d66cfff81f932da563e8ccf45997d9f33a5c88981eaa7d853683d2203f552dd65eac833e66cdf2633a7bcf42dd54f2a84634170fa1bac07f28193d1a83d3d2b67cde6bd33c92d9ca8c75f47d46c4cc24ebfd2b33fdd264984e31f92cdf397fc77367908d1c93324db28b60ecf733a5cefc7eb4d5a86eb2a41d10fadcd66f2ac68fb068feabb09e457f5cd2db1e9b21b86b39d73e8d21a79868a0f05d8529bc2a5b6b7307d9e7f4ad8f197cb4c65171c8ca0da334d8f18fc8de6734cc98f26663eda7bae4b2ca63d9c6741f8354cf71f5361631d2a34d6dfacca74f1f4a6ab81cffcd8ca56593f059b4ff81ca7595163a762dcf8b95a1feb0acd897a6a312d4f079bc9103a507da6165904cde47fa56db3f98cfa0a81f3f08132dd995a12d9557f759b3d3e7b9f5ff4ac17c2b52505d505d66ebd735cb61736f780bcffb)
(br 105
(pk 0 0 0x0)
(br 101
(pk 2 2 0x159ceeb)
(br 167
(pk 9 31 0x25acefb93f0c7245278640bdec281f6b9a0fffc936f01f1edf8ce20d0727c7d7fc7c64d7e99df54ef0fc88fff7e2a268d92ace0cef7d690f62d9eaa5b06741d7fac05ef098863f7fcb66f2540c7255850712c6d8f029943d5a6d21e2afad7fa46987bacefcc7c1c9627c317dbd4f94788dde9a5135502ad9df8a62f34076f257fd1b04fec4fa303fd6e60f8c7a55f77a1b0ed83e8e233ee9b092cd37b0441d1b5144df6ab0f39a444ea0e7219dbf398cea45556ae325bed0d854f3e4fa52b53fd241a037f76762836cf8ceac4bf381db143d2fa81826198e55a7374a78beaaa7eb1298e8dac11654f7db7a9b785220ea0e19c55b92ce7ceb527adc0684e636b3e645278aa2373945889488666941ab39ef0f6f92331a7c2b12b72818e47b6b59c6b25ad0da259559d1bdb39d1057f5b7c6ab90d894b3b581dfa25912066df501edceb359f42a198e508c13568fa737da7eb8bfd5ad6657bbf5d64a7cea9d6f2857692a9eb5b0c099b70e4620d8632098da5b499befb62928faeb7bb1c1cfc03b170dde4b48db6b5319b7447d056783a4f5ad5ce3f71f1be1f13b90775ccd779141fb088bbf3c3d559299f4445bff9)
(pk 7 22 0x1456e89b5b7e33928fa36dae73bdcfe1f31e9e39c982643d44ca9f91ab4d6f59ce7f13c7c87442b9722b2467215c33df47f0fa4d8ae30ac4e56ed957dc6711632ff929514590d233fe3c65b7f309e079cff67cd0db156e8d63d2b48d227b49bdc9e07b38947d55eb))))))))
(br 161
(br 157
(br 174
(pk 8 26 0x501c6ff58dff994c2fbdf671485eb98f76416f38ce362cf752a243a8557e1d1f2ae2f0ea5162acb12b99a0bd61eb18eb7d785f50f3759df470a1d76b1ccb5320b780d7a9c80ee337e88a60aa7b4559775e11ef14ddc9daa665f49dbdbd452773bcbed7e76a76f33bc0f449db824bb9fd379dac60cf1e1d7f0a687eba6c530ad635c3b44b1662cfefded1f9f39ae77944a7a3afd7a7543b289e37e735ff483dfc76bfcec2944a8dc60b28b51c7e7cedf48a9dd7e0e9fc1dede74a376d101ed1d102d12f56b8f63ab16fd3ccd6afe563fb78f3712825feaaff8f3500e2aeb17a3b4520b7e0abfd96718e9bdfa11297f3aca3aebe80d1ff8928b175e35378ab2dfe6247126ad651693acfec6f525c38ef798f7ae8735d9)
(br 195
(pk 6 27 0x8b4cd378528b73a1162d470de15150651e8bd47f8609e7380492c54eb5143768f8d70af5ba803dfec8b2fe3a0355f826874ad8f)
(br 162
(pk 6 19 0x26e6a187528b515d40783b763fdce8709df33781679aa7b51a6ca609a1ebb163f8fb8cb2f329)
(pk 9 39 0x1fd44b331ab5d8b177f512a3b9a9271a9e6ceaa15811b5f8ca2c7ffd1dc7b959adf30eac7349be3e6c72998b9be0bfeb8901a3b9ad0ed5fb2e1be769587737aad9dfcb2d3573bc0f39cf99cd62df37129894e7424a6aeff8eee34acdf76098575dc9bc7735be6bb2f4df62d67ed0c7d74ae89476df573abf6ee117358b71bb53b5dc1e6389c051762c8a989425c49f3a0f1dc2771a73a56ed1fdbfd487dd4f21776a8904c89a2bd5095d52b41e3babf0bcd739c2b3b7e613aecdee74223e38d0407b4f5cfeed7e9bd4701aafc7fabaec2783146145e2a83c770ac22834ac176f04df362cd2638facb8dda3a00f4ac8a83666c70a05c28e945b9d08b165126fe305e8e5d6bf09c7b35d97eb5e180ea897f02328b0ad738eef9aedfa6fb1c2a56837a914274da73aea0be2dce9db6422f31da79a76f2eb4ac44ae77e74d94ca6687644e73817d40b06098abf8147d8b09c9ce0b35c357ee3a27a91477712bab8d2b083c7537a2acc2715dea14131ae167394422fd1555fb53b593f1fc9ce1d4294dc686053f598710c1d7fbfcc7a3aea439e8bf2b10d15a4823f37fad1d8d38b1be2b3cd65bb88b0655c2b3cd1db7773506dee376b5c879cf8f))))
(br 160
(pk 9 35 0xed5abe682e252322bf5060458b9bc9566ae79bf47d1e736e32d60916188317aa8da4f3c80d1c83bad312823ca176a4195e184ef990f8c86942257a719ade6450160236b15e1a465ecd90fb415d90dd0c5eae056bfed7773f4f486c6419e7440efeb895d52b7cd053d513ccd2633f44b060dbeb0490f162ff347722ace382b1576b768b915c63b8fa6f3b42c373cca6473a3beb4aceb5a9f3b18bf05365b516f8abad6198f471f9beddd661c5126a79a8bfb5c7686bfa7e5203d44a7562c55dd637e62413fa83afb83acecf7112ae6e3cfeb33378ee6b295917a8b1bed279e30ddebece9fb161adbe35c1bced53d03f7ab7c96d50e1d5903d10d5fcc6c401c565330ebe6fd46a6c9b8362aa929be43c8782ed7e85c5e528d3f3721a288343371dc72fd5cebab16ab8bd041706bdc4351c2e7e1beb88306a2514175241dd41dddc83c582babbb4d421e0d8b55ed61d9570562fc33f0b90f1641f6b4a7a35b18d6f3115ee09822bee36ef2b1bf4564fee6ce7)
(br 169
(pk 8 29 0x382fb1b5e0c631f2f46ba632e82c662a621b861394dea351f8fba662c5452ae72e36bcd83e630318c3e354d90dec577691eec82cb283312f5ad0e0d6e25ea6a33a035d6930e51589eb0dae22d911435630e5913996c76a179e60fc1e3515dc0f8d5157a0b21b590e1c87ece9a7448d766266bb7cd726d8d0e0b4699c2d4afcd5d60463beebd16768d62b36b9e6a2597434a0df2e49e5988a929146a0f85f4d40782ccc9407cb17dd79057c54745f79856ca897f04a5e93038fbd4d6fd0963b0ea6b75b2e83c45fd7ada8a4a9078898c077f07689b389e0b1a95743278d416c7314ed96b2b57eb59fc6b0fc2c6adf089598d5c6141160e6f82ddeb38cef7156318c220a1f955b17)
(br 183
(pk 3 5 0x18a89e68d2ab3)
(br 195
(pk 1 0 0x7b)
(br 174
(pk 8 26 0x1f87b71875f981ed5764381c7c7e71d6ae0fe092cd1c6559438d51e167e60737d476b949af0e533f3e541e1fc6a891a9b8ba8f9f4070f8b965ae2354fcdde9d967f207d4915ea799b9941d5bea242b44f21d51aef0592c6a077a9bf3653ed107c3a346a7ce89ace41b8fe61fbe68f21cbcb5bb0ba89fd5186e8d75a6dea0b06b1a37438eee3592a2da3dd2a3179292c6b844912575709ed4ca0aec9f91b961fc3a92d4165374a8dd6b9d0ef2cb328d676a24056e3b595a8e5ac387ecab9e88a49493eb23ced3e8eef555c6a3e057da55ed472eb25328d45daca396ad63cfb5fb8b16abaf11f64ca2f0bdf37ac3a8e41fe92ba25a8b9f9be3a1a9e47cebb51dc96d329bdcfc826a930daa41f3751ba6761fc68df79b5d44b16a2f551d3d7785)
(br 146
(pk 8 35 0xd603aa0c37051582ed5ad312afdda41e0f8ac9689a6c170e5afccfd8243b48ee836b7cd2b4ed6683d0eafc652d68fea43fec9603a7a6dc6baa09fb542a35520a1f861b9f482527e82bb55fa183a2a8ac884a8b2590e34775d53b10f068a1bd98a6a43baf564e3a20a718fa50833576845457cdf1da455d97d518307358bff6b2435253343b6ee0af30f515abf7cc35fd6b71245026df59413487c5c1a9538e092b7707d116b2bf9b38eea1f21dbe1afebeca4e3a3ae2883ac30bc76525e07dfbecead51a0fdd78e9f8d75705e7aef)
(pk 9 30 0x655a95721a75651d50416bb7ab1e4608b0af9d55faf6ee1f22887c33738d6a79cec15fcc55c8a9899d8516a2b712fd6393b657b82c35bf6ae0bbfc446507eaed2359e655c56df195fabaf1d1743887fa828bd1b82fcc8ac75d78ee2a028f8d5471bbd5078567cd943b0e03fd95c7fa18e3afeceb6704b040b9dd9c7d04d07a4d7652baf3cd0c23967ccd615c6e0b22b8d470f8baea62cac9743eb8fdb38fa79975ec732bfe2e6705632bac3b6a47d10f9ff6340b3cc79cd8bd1bb58fc658d655e617257194c170c28b15dfa0a2e0ba546a1a925744b38a6712930ea567eba9ec2ed6ef7cc4b8285b5ed459c7d29aff0585c8d79b5a3c79c112b4b994155777b8c6759c73a975e1c5279a8aeae696d660ad79ed905d787501f576fa4ed945d6497076568727767195be7e37e3544b160bbd4df0a59a234cf2172991a55361f6e4448d4fc3aacea24538b2372e4505e19ea1417d737d0e37ccb44f31162b05e7a3cd0fde1583ed))))))))
(br 105
(br 217
(br 157
(pk 9 25 0x1fa9c7dd734d8e00d6f8c8fa099871e1ab1fc655eb2cf76df9d6bb898dbae69d5c1fa7713b60e92cce59d39fbd59595e9847c3acb8ca9d0931eac55b9a33876c876b2ab53f19858b0340a45947e24de3d6c9f8837d58e6f1c875b78f316df0aa0d0ffccc61a4c828fddac74e7d7170c82f4b18a558b5225d5c7e1d358b9be55e8ec7558d6720ff58569d9614f78aa9dd6cbd7591ab135e88e383d861c877a83ac78e506cf8790ff34acc70f60667ed85688c90f1ff19ea2e595162d9fae2a9572fc7394cbf739559eb38747e83da653c0cd41d316b8f9ae87bd565b6abb3d0ecbf690250ed76d8cb3eec194e787876591f98fd7ddcc57ab6d8e3d953690e00931ab2aee72e73262c64894244ae1eae19bb2cae77cdae54c7f52e77a8b853577196335f34198b1c3a559aa127e43d114be72e7cf59e8e8f)
(br 152
(pk 6 25 0x17a5c21d09d0c7ea251864fa071ecfa2f3f093ae76fd8a9119d3e36247ff64a55c7c837a546cb6b0cd507c26eb18fbd045cc30625870df0f67)
(br 117
(pk 8 23 0x7ad705079cea7db0ac1e8d48cdba25ab7a18c85f4072adeef51aed04beef50792d5708dfbf1ae65d30ab7bbd0e99a9cec4c27d18bec6528a7323e80d09c3a027b65f2f50ea2656f8987b1f3387e44e1b4cd65f67b6c3a8f36cd655c1e838c98a0a73bfe5f87a0f629af0e3e87e914780e2767d7cd1e3a51b6d850c7723e88836763625af36df8f29d6a864e71f2b907855de5a9fa0695ae0aaa87b1f67)
(br 115
(pk 8 31 0x28c31478b586d7c7b16518732a4655d469c3f9f15c3f4ab9c4a3e6b98874dc1f528512b7e1f438fa9b3da9da764c625c20fe1e3cbd639dda1140c958b1b4dcf57ccabeda3dae6351106978db64c44a1489c3cdb2a25113c60e82b8cfb054a3e4270895d2d3128669675be218f67f06a8908a8b0bedda2a620a7212ad433af6a30397a26fb596f1700126e1bd91736daec591e23f1e695aa89ab5d4b2abbe6db6bb287f232d61c4ac4c61f17d0ac339c624b093bbd05256115c8255539c3ab287319551f1a1b92a9d39c726f48cc6c21fcf1458ac9bd363de3c3e253ebef2d4a0f)
(br 102
(pk 8 19 0x3d8ba197bbecb2c879e67d681d04c7c1ccb83cb344c306479545f0e37e478fb11bece11739c0960ef2c34e727a1d65443a626d97b2cdf8f165a46d3ca2ab4eda738ae338be6cc79298d0f4d828ce19c5db67d0265907568fa4897872be0fc1e8703e81de527afacb2f1e0bad5891a39758fa7966c594685cdc3f39c1f314e7568e59ea755d28cacf41e3737d4ecb0bd2bed228705e7537a35366711b0f673f)
(br 79
(pk 2 1 0x6715)
(br 172
(pk 7 31 0x35c7d5f4337a89b97d6fc6748bbd348ca35676998aaeb24a3d8fa0762b4d573136a7c879ecb17c3d43a34174aad2abebf6c8d1d188f62e0e2c9799c4b0390f66ce0e90d97ce70bc722c97a56f2abfd28ceb6ddebfeed679e52e4be11150be453ec534a0d3d85e0eb512f0dbf24673beda659434eac51f496a895bc7c2e6aa44a66f17cbd447d23d64c53ecbc78c7dacda9)
(pk 9 27 0x3eeb150647c5c171be3691dc24676992e53ed1c70943c23ba568728f9603d9cde478910dcc26596860aa3170f47d1a6323dc4994518bb16ff8c844c48f43a9c3abb43699be1ea3ad6c832e5d923db930b8d6762d4e4baaccaab83dcb23cd7a73ed85e3286e99a7d655761318dc5df943a4bf69da3a8ed4a4883b78aa0f961c9035c9bc33222ba9c0ce642c4c32f34ba52a347a258674a31b21d34ad4de9f173a6e959aaacb46f19a0ca86bb51291316e51b65dab34449ec6bfcdbe91d1cb22a991715d2325d0e628f0721705d2d5719d2aec33e590c1da60f82fb66f12e5a9c4bde83e671ec893be1e262ce651e37339eff144efe3170ea1d43a1e25ffe9ce33d69506451072ce9604957d87576829bf86878ce9ce47a8c7dcf520de2eef415765efb03823548f4e71f49702957c23e8d43b3d235f14547614355d0e0eef4c4653e478fab2cbc78ab6a2b72da47d9b))))))))
(br 224
(br 157
(pk 9 34 0x17a04875758f9a4d60988b7cdcd51c0ea3fda9ce830e9bed5cab61c7904651e53c38abf780f0eb7e87539512d570f90e88cc26740e7aaec775cee3b2c40ce9f5c62e0fb12f4330e43d59a985f3116ed7123ba56e3438131fcf07dda09a1c8762eb63139cc41363cbe97079646a9e2ce3d9ee337df341e9ce830e98e0d36d8a0f9ab787ce1f620731b6d9ec3751ccd3dbcb1b764bbfcebabe607c5e9c9ea3b1ee30647dbe29ccf122ae3fea30fac1e63d1e63e1c3571b4c446589111aa8b9bf2b9137341e33a1ecae0e4f626d9b6c636d8c5dbe182e1f311aa1da0d9e6f89f4e7e1aaa97ce6537d855448bd02355a1d6776edb9aeb4886ac564ce94e5f53b0f80efdd4ccdf58c53de43c19f635ab9ee3577826df87d73a0f41dd4615f4462ad57512e977a1777aabed75f4e83834ef55d06e79d65236b4d07beddf9641a9e0bd4ba4e6fb316987f07ace1ad50d41c8347f648777389e098f88f726a83c9e635977e101dbc3939aa8b9873cab9655b0bac220997d11c17f0fd4f97)
(br 152
(pk 5 15 0x866f55c970eb0483f9665550fe4716f9abf2f46741a56918ee6f5ce5ac39921d1d3663)
(br 117
(pk 8 27 0xf9a190cc86ed34ad9fb61f1ee2cca9136e9c7e6437afd0454be9ce0dd2329e1edd58cac5d1d96ab9ff622e1d29df3437f273989fcee7cc773386743870671f3135e16fc4b74a1f6714e2e19d3744c1d9583a9f97682c41769e0937a3fb283f37865a9fd7a5160fa78feb5919a62fe2efc9585c8b09716ce59e1ce33f99dbc4155c31f4775d4ab3f4adda7bb790dfd221d26d88be36e9daf090d6b0e41e28d68f26fad978f)
(br 115
(pk 7 23 0x6486252f408d5a41a72c5837adc78b896ca1c9fe5afab6c771f50d36ab4e0b96a6e95aae0bf7a1bcdf3d0d86e961ce10e86f37c7854173f53c3139d297365ec71c337da4c51f87e1d67b04aca5348119bc7caba38753e74e76094f9a2d8a917355fbe6cf1732b0c8cc62cdaa19be6348c7e1503d572c273bddac683f1705ec989b90fb3c3fa719d02334a56874785e1fbaa9)
(pk 9 26 0xa9de3e592510c1cde36daa9cbb9ce15879767d19d0aa9cc55a1d4bc4abe1fc8c1b47cc9be97fbb4a2f3ccfcb1942b4e7f312f4fc62f9b79eeef69b7c1faf9ee54de89aaaae62cb6e4ff9bc953b7daad9c6f6d97ac59471fdac8964674d25c98ad54e3732d57bfc7d9fd3847cc556c5994bfcfa368fc0e3eff9b87ecf6bc079df555a6f51cc8d16c62f8e64625735221f129fce717218ce855dedb19b391f0e35f75524e769cd8299d905cca76bf91e1b6c99d0fffea3aa94f7548cc64daae5a941e670de85cafa73a468d0721cfa81a1e36b2c3ecd91ebaa91168375ba71e166a9af37a45361565da90f3b6285e948d7b9b436d6a460fc6f65175912ce70fa357c87baa902e5ebfc9ec5fb1bee58ca761e9bdf62283c156fe904dd7bf0c5cb3fd931a6d54170717a0f41a56ab07f080987a22d5687996ca0f03c302ecf7e519dbf01ee69950e6fb2cb31370cb1f31877520f4f32e8e539d25aa9eacdb14b5ab18a5a0d23c2f8f06eca1b62ef2e3c674e75f07d65e3c3eb3aad39c8f0bc8c2ebd892896ce1d25a738f85e17b1598721eb54732e9c433f9cbae6c9b8d0dd1e43b1707c173707e73af9fc1)))))
(br 210
(br 157
(pk 9 24 0xc3968605cb190fa15f3149b577aec79e8b632bff50cec317b0ee6070c87d2fa92ae5e09d917d06efd3b30829be3904d8f193e74703a1d2cc5a2596390f1ebb514acd71a7672e8e8712ddeebb381673ed8c79931f44dbcb6112d898f8c36a739860f313d71f4e57e59caf9735c05b2c70f4c6862adf9483f972f2ee7b45597d38397797e11483ac30ebb58954d419edcf30d1c2a350ebdc3e6b8ea31a765cbd7588b73506b3cf532db0c8657b67fe31314285e654e37fac0b971a86d5f01fec4878e046ddd39cf50a0f7f85e31878175dff08aaa8e4f7d9eb5a615e8c69c2b8e33ccd929c6abed661218c98cbdd28798e72d7c78b9824012d321d4a56b385d77473e73bcc753359abaa9ca6c8c6ac43c721f4e831b71e55d0fb6ddcef3207ac78ca71f2ceb251f1f44a3973b11943aafda31f5687315da3b01e1f55d8ec12f0e759f5d9729df35d857870fbb5ff29435151d676bb777198e2f9e8f)
(pk 9 27 0x2d4ef1ae8e8dcf7180f39b76f56ba1b0498cc4974da1c3e0fb5fe687b2e89b4c0e6ae6a9c5e6b31a197607f98b5c7cf0d7ffcd025824e36565c874e2e31989147a7b251e899147590fd127aab2eba8c60c8756516348c626769a73aaec7613b803fcdd6aaa396433cf7fe112a56b7a08c1e3e6946a2507568c61b4fbc22767bcfa599b022f6d651cc683d06a44d3b28d2784b7fcf536733686b18ecaeaabb09298aff521569a183da96483cda4f5561fbcb0ce0fa9dbeaea9598d6a653139b851a3721fcb527ce1c458e844c5d2b55cca5dc305e8e678abd98125937cb28dd5232cbd4ce923b3a92ce0bfa8fa6b3506acf01edf9922c659cec70ebb659098ab6b8b87d9701e59d97a2a728c328ecb8c69d8d64a3ce70e9bbd5c2a9761ed22636b1494070b9a82662f48eeb22f97a0f28d68df3e8bf06436bbf396a62d723d5a2907a21ecdc5c6faaa26633e90c442fc535c6f65acc5cbc784498557358fb6cb30cdf439c66a0d66ab22f32176155c3ac4a29763a466be5c4baf85))
(br 203
(br 157
(pk 9 32 0x83c1d59c7d55ee478c23ed7439f39bc7e83cc7bd00edd2a5fdf607f2e860997c8f154f53c83f2dd252ef62b3a73aea1d596d83551a3e107676c7829de3161055963d774737fb9df0797651d8a5976a7cf33e0cc66b98d5c0bd9bfc7f419f9848f1f2abbc14a72e289ae587b43d277aa89bc7d36e7582d9d34a0d106a9258fd4727a261f5ec3eb4b2cd625976a4d619eab7e5427b5a5e0ba588f3e9ac9fc485e1f7bd04d785fc4bf9553d13dabde6a0bd3d4c9ce8241f47779afecc7b89098f62a1f568be6c2f1f46307a0b1ee2564db47ab47e6fcdf41aa55534df5e39c8710fd7133b42e7e7b95519130a6b3bcc6ab92cc53b7ba187e0f0fad22ce8f43f09a6c1e52a721c97bbc7d7b05c170b9707cf764eb2894efddf69b3dbbc7d510887f7fb082661cb988abf8fed3310fabf6b83eafc5cd635bd91e7bc38f7f37d9a9655a0f47e7d830f17a51d8d757a87d0ed061d6581188368e06abf63d450ea732e3ebf9130f619738aa3c47e28f61753ed90ec88f9ce1925cd8522e8247b2fde6d)
(br 117
(pk 8 19 0x5c1765189f4ab0cef69a36ed46834bb09889f7f5bec61db87894ca67526b4fa0d3687bac96f729fecf9a9d8aff9fdae621d4d22e8d17316b91e7f5db1507aabad04574cbb41c318e59f8670fa2e82ef4d9fd6a19ddb14ce7273fda34db83c0b95df84f8e721e43cca0dde1fb11bf0d9e7f4d84e9ce41abe14519ac4af65f348545e1e46b4cfc17c53deed078276f7a6d6c5b52ec3e7f6defdbcc5328fd475d9de3e87a7679539deeab67)
(br 152
(pk 6 21 0x1b994327e918b91e7f3e63e0fc5cfedf379fa9d4751aab14824963b8fa83c8f3fb3c4e1f8145c74c3067ccdec6a25dc39c482ecf4b67)
(br 115
(pk 7 25 0x6d37e0be3c1705cddeb4e0b8e828c7aca3375d9e53b1e2e45ce3cca0bb67e591f03b4565a4a762c2afd23372f5574f86f7384b17138c709a5de82edca1c368f83f445a8bd1c623b0ec8782e7badd31bd5facaab181184aff9b4ca1ea46bae586e2baae0aad61439a4171f63daecf02331ce72460af56143b3177a0466d9be0af99bd2263597e767a6d0e1d79b9b515e354a0f)
(pk 9 26 0x63c9546fb1df65a68350cde2cd5d0f6d1a95ee87b4c63aa547cc7cbe6d03a6f39c01a6e01ade8647a4632baa575a4b9443ec41876cca8eb5112c1203c3a875237cca9b96528ebb0fa46baa56ab9941b54748dee652c4aa994ed479656a8cd84b96db3f91f0e7b8bd378f167083e6ea73f989b951cc691a1b1e6f329f4f523bb21d01ea39947287663569b943378538932a8e3eace9ce1d6096582e7a915aab8b382ff33136ecf6bd8948ca8a2b295a6f707629caffc25d3b723db896f15abf3b2ff21eb714372523d574f8c9f46f90eabed756be5854961e1f5b68d9b21b4d67cf094aac90ecda3ea5067e2583c3f258ce7b46b4dd6aa69128faa7493b1ced9d2ae0ad73daeab57129d4c57398cd3645fa205834ab96594f02fbf8620da3e3c63cde3eb159e0a1fc73cd80fa3abedb31c79bf65cd87d41f5719d76172c8f90d5ba60bce73690c9bb21fce77482a0d67310fe1d9451f587c7d87c1)))))
(br 117
(pk 8 27 0x2deb250b55732b2fde23cef6bc571ba1eb9c3a5db292e13a9d39f3cef1684d3675e3ca737af8bb6f48b08c8758fe68c7a93f08196f49497cb3a1aa97fbd9eb50c8f98f4a2f5bcca469f92f6683e6f0e9478916a0f05bde87d1cca16c34d8fac78fdec5525a1e3f2f539e26c7a0f439de63ed57df6d3071fc9731148fa1db68605bcdef18ddcbac965f4e7bfdbf5d8170b9e47874538f0267e6748323d6a0beda6d39d3e8d69a8d0781d8aaa5cb7efb29c3e65054e716af8cb0ec6504cfc5f6925dac916289aac2759d85067f55cca4ba0f7b1ec757660919cf59a43b53a350797d9e7e48aee73883374ad0f0d36290fed4bee92f6a82e6fe6867552f5a613a1d39cf6868f1bd3c2b82ed647b3c7e5ea89861c459695)
(br 99
(pk 6 23 0x65f309d641f4ee9d3635c6a565a87cff0ebb0230fc573c11ba86d9e98c87975253b2fd22f7599730d9ef0fddecb92eabac850fc5277190bd129c2e36a8a7b8f)
(pk 9 23 0x55c2e616b73417b2872ca3d5647603e193d61162474dfdd41fcf2ca8e6fbed7543a89f8de2e51a539527757433f28988927b56ee7fabe3c6f63e7a1adf34db4cabddb69cec2c78298d2ca2b3993dc648fb9c1f989505bb066ce6f3167b0811a7aa731ac8f8b2ca7cf7d0c2677d1f5107d884a648f9e9b7cd0ae3fcf2c855a81584fea26967b9a864482baff53a8dd2f5df53d7343fcf37eae2c97855adcd6f0c86619b9679a43ec67b8d757c78b95735a1eb9c3e1d67ba5de4bdd40a8655c558472f74e76782cf4cfba86d43d549db0b6c642f472987c5c83d390f15ab315541fff93b552f56b4c2ffcaab5d48777fb3fbc2ec5fd8f7b2af774e75da1cdf8533c7751d3ba70e923cd0ad93bd86ae4eaa6196b1defeab87f4e875e94e596286a2873ee4c87d1e1cb6c39a3b3c1447d5c3f73efa5aa416af48f0c8da869d956a22e418e98c7cabc122a9ac7d464547678d73221e647cfe1db9c617f511f852ce973298a4ec2aaa8eeb0892cd73f43b3c973287f67abe5cef5122ad978ec55c76299a1d8ea8e4b82957ad3f2d597a2549978d0447e88c15379bea5cea1cbe8d6db1f3d05cc8b3a963d0d66894ecb8caca1b292b624f37)))))))
(br 98
(br 217
(br 117
(br 160
(pk 7 23 0x273d3a76373f75d542d3ea1cbeeb29b5ed4d2623e9a63d1692ca641b5504fd29db4d77b478c83eaa87faef62d9b14d3b918818d63d1feb8751ab5f2075ae885a81a3539d54a6823ea465f43838f64e76b98bab0eb597d0e519b2ce91e322d236aed8b6c3612281d36f27b1ee88d67d8986dcda0d30c36d641a0e82b356d2d57d0e3d968ce5b54d1ade6ba8b0a0a1c7d01)
(pk 9 31 0x4b6bb39af037cd042732aaeed04c55132f81d261f431ade576e343ad589a708d668c66d54b569c6895faed4349a0d34b6cfaa72186ecf29aaad415fbae8716a016bf259a529c745b5ee08d6ca43c4c9b6ba340344f286b544c27423554363f39c0c3bbbd90dcda4dc6d7a63d8385526ef7da6d765f1cc6acd29984e361712fcebb512997a162600d7e1cdb46b4a1280b5cce3d8c77b620f89daff312c39f7676f1ae7b42359a8984e8753a06a23ea73bf76e465fe33a8ed707f2e8347ecf599e74ccf0101ab5498abac69950724d06b4c728daa49a6f6c4b67321afec273146826a32afcd0dde7b2f87d0e3ea73a3c206d60fcfa35b12987dafded545e95c31fd479274473aef51ac93a222c653abe633b8dae62138056bc2db116ab8d78ef9f9436aa478f8aa8f8708f6b69075bcf2a3672d))
(br 152
(pk 8 28 0x1f1f46d56aaaac15ae1f4b4a4646b87c1f6bcdb7aa86b373ea7f4c94d7fd30c68d76a821bc28cf581f6b86137d22f778624a50684576b56b8fbf55a8d933288db5a76aadb09d6a3ea18bd1a19dbd069cc29f0fbae88ef46866ad358e556657cc6ea2fd430548c45329f2ffb54167e1250723c1ba7cef4a2f1681d04faad11356ba5adbd6a55c5a82db349292d4719434fa49c286e2735ff4db65511738cca37a4603d45553e0a2d6b948d695b686322f41c21683ad48f87028168ad8036aa0737bad6d1cc1a1ed45cf87d4b0fa9433b5a2dc135cce0387c446b8dfd5be6b968c8ba3536a2873f)
(br 157
(pk 9 26 0x18e59cb31f54e7ae121364c7f263ac81a066d6bd2acea1fb12cf122e37a9d5c53871562ec663c0ac6b2a720febd70a67ea1cbd7485dacefad0bc666fd5c6d0d7a98faabd65569196bace8f157d4de5ea1d0791e8d8daf304698ce7d298ee9cf0698eb906faac80e9629c6d844b9d43183a07fa29a3c82b23b8fb0e4390f068fdf9c274125bd5fbe48d81ece29f0badb60705ecb1d9ee331a1daf5a55d6707df2db192f4a4de2e82478939a6d75698a0bbcb22e3691ed28a185158e0346d7121d5d69ddecf051f988cbd4a5d6f2079b28d068d78f4e73109c0789a0bac47d9c199b482b3f9a259bc988bcf33679ef0b984c9068c7bc8dbc8ce89a6eccfa61139da2f358cbcd128b0b799e07099666d14d1e1bc287d17eb2a81cc4a6a7b269bac8f59538daf9a8a6e08f840c5ccf1f04c1df37180ede338a5b73669a73c1438727ad6f905ddf6726c3b1b16d6b4795)
(br 167
(pk 9 30 0x14edb79008c87e791f4fa8e7aacd476d9af36d2cf23e795acab836358d7c6a43fa736f08aa4fa76aad6d33d8f75aa3b332d911698974d9432faa845e573b16d73187eca62311f7fd6c9f3592a4d4677d68652cbeb25e03f6757612afde32a3839f48659d92bf53b1c7c4e164fa47a896d84580a46a76b98ae731b16c2d643609bbc1c5e3287fa0f529ad08a4cfd84dc84e1f03b23d06c0ca881838faa3821fa4a7edb34faa89415aac9ea0f673c87e89545259d68e481d9cf2acd6b2f967446d178fa3d5da7d7eb6ca5675ab5d85663951f282338f3f46b3d91e9dc0cbeb343feb3ca368bddee919c22b5f92ce94540763e083e65be1665199cd160a1270cd06b1d8f6b1788b328221be131aad1363c646bc749381506b1e33d6616548fca1837f2e3db3e8d7faaa5b12d38eb81b7d0564554636211e9872d28992acd3cab2320986608d6badd28205ef1b45e359546d6d15ad6676f)
(pk 9 31 0x1658f468abe3d65ecb3a379524d8a0d8e89a0dc7ac826198dd66b3b9d5b46fef0f8da2afb03a65310507159cf4415828f31e2b54c79f49315323183c9b0387c7d1be0f2519fac6fbb20f90fdafeb46b3e92c728d6db7d09c87235a939e8875571174cf21110ec4da3ca54d33952430e75c399b28a59e6760119c46f99fc784e72ae1bc9b1233c6a8acb58cc1a796ba993b2d54cb6afe4c86c55269ce62bb251e5110ab48cea1194d13194fb5c1c818235a93046ff5396692d1a33a0d1f5a4ab8cc9566cc2d407c8eedb32aae919bd64ab9303d9c074e71ad894c13151f2da3dc6a1d068e4afcaa077b2a098f766fb0ab1a55666f1ca0d43bec3ac7c1e08af7361d293e94e2a023692939d550ea2e31b47d59251f16ece33857cc134c8d2a09866b6acc6753b251b43e63decc7c4d449dc994d677da3c48fca6c94d66f26c1c5dca6aaff97cc7d9ace93eb3f139cc56d7db4c331c8c805454e0714d69570fad5b69f2fbed2a4d673f0e5bcf2546daaad403e43e4b078951e79ef592f3ac8368dff2facd9e6f19d44cd655c99263abb191b45e4a3eacf1b)))))
(br 203
(br 121
(pk 9 29 0x35fc9fb6cfe8d9ecc61d03e5e33970ce131f0d6663e09bc6d590672f5769619e1dee25bfe8d9bd0f97226f287f6d37d05067b3c8ce6f5f07fe71e63e1a521d3e83419ce931f37ea1b2eb3f2836de99e566b2325faa219fc68eb250f92da6933f539bd1b5907c5ea585673625550ff4f3cd73ff36c26f9fd1b3cd1c8f6da0f273fb8147e89e994acd64f2c7d507e7526d7a5582693cbd91fe36968871f8cdfa861d679e675093a26db48cdea75935e2b5ec7b7b7b33a1d78cd1318f4fc97ae95624631271666f1b5ce008f8bd19de52cd5ad7a9c5cf28db49d3079e5283f51db6ff833b344fc8b6f99da0f05d29bd4e19de6b456f99d41f93cb8f26e69eba1bacd3b34ea83cf2a1db61fa59af53acc1a088bea0df35423b338b90eda48fc9e50fcf9a64aa44b59a7e6c86cbb3ccbe9c6b589f12c33f20f5c93c26b8ce64c31334cde3e4f40794a0d4753aa874d2c41f1e56b1fb5d4ecf2470cd22e03e2e67bc9b311eda67ebb0bbf82e6f2f802d6a7554da35ae7feb27396e08f9c131dd4eaaa30ea32c584eafd39dae8626dedadf31ecfec22e43ed82f3a8d6d2f7412d1298a1c64011f49a34be8f35)
(br 81
(pk 8 23 0x2d2f05d0fd67f612d1facd53ade6ce65daf2ab1f6616b785f0785b44f6ad04beb2b6367b678a96cd8ad2dbfc1f8bb08ee1d4e746d8f4edd2cf37ac97d6655e6d29068a97d499a2d7fa8d66a4eb8d0be7ef94a2d1335184e16d13ccecde5219f2e835a6533697f9d7e4f25e2a9b9f0339f83e5b898170a53ff4729803e45a4dd99af04cbfc5b39c4abe34c9a345fd33f6da31eb0fd06d52a85ca87fab6735)
(pk 9 29 0x139c5ecf77becd67b06d9b27c55ad487c771aece834ad82531a98b2739b85c77b68a6cb2e1abcb1e368bcd62ee6b9fac91e5a2985b559e2ac39fada28d68aa261f6bd972739a9564cfd4987db66b98a9c6d9ceb50b5acc62934aaf8f0b496a8286b663cb066c1fbf66cce19172892d9c4dd12998ecb4ecd2abd56783c9183f978d9971af5991b31436b2d34ae8b255d875ea217184cefb35a9ddedb59ca66a0cdd2efad14d9128b608da35951df6a7b46cfea2b6b2e4d8fd28446be0bacc61fe3c5f172776741e0ceb49b2a14cd9b44b64532fa5e6d8a6d6ef4ed051b318a875e1759e0d7949b0d689e16d8fd6a6ab3a362935e98525a36bac33ad591ec7b9b46e095a69a998f2e1ecd6945e8353b16b4c5ecd6f24d970cdf6b320dd33120da2b31480a0c118edad6d41ead34f2e632a957b0d4ae293685608defeeb0d5a47bb23d99c8295671ffb57798d07a1b4d8ff2431967b2e6bd6747904de2b1b8d)))
(br 102
(pk 0 0 0x0)
(br 196
(br 117
(pk 8 27 0x144c7d3bf29f396c3e623d82301dacdb70631c1228f8464c4b42ef738d7671b745bc33f61bdaca6cf0bbd44b669cef71f4616f6920c64c51d92948fa3e14cf2ceb647a8e531ed27673d31e63e8f3e22637e78e65a2e81bebcf2ace1eccf901d9e9659eaa1d3b49a342d5330af5a6194794f3fde087ef6f34e162c2da249d3a8e372278f3291d9967a738943ac5566c329b259a5e3fd0e13854fa8e11f43b9081b5bdbed36ab33a2eee74130384b7720755d365e94d0fde03b286f0ab62dfd78fec373876242d03d894e01fb6a38fa6259b481f1e59ce7198f73f5f68f1cbcb4c67146ff7b01e9dce94c63ff2af66cbada767e1b3a517e9909d0ed644d39f3c5b1d2891ad6de44d7ac2338933fd333febc7b9fa3c071fbdd45b6aa22d0e5a2d8b619cf4aad3739b6d3b395)
(br 152
(pk 7 21 0x308ceaede9f18c7d440f9120b560120516e2cb3057ba8ebb9555581cfa6091d0883e6d1bd2bac6b75b4d3e2ee012aab9c95470399236d76518f3c0a6e479ece9f9031adfaaba3674d3bbc22373e8bba894e6527ccbec3f9e16fbaa99e0a6b0703ef48cd9eef5d844d2f775b780716e783ed6b6358da169f5660a7e1ad95ee37478322def2f17)
(br 84
(pk 7 17 0x19cb39b41e25db4b53b254fa34b3532dbc85a3a9e4b20b7fbec3a1f536a47b2ee9355ddaeb2ad0ce6e9b26cb49fc79363e8cc93690b54d6737a36cdac528d14d9792a328a87d0a6fbd641968545b646ba21b8e8545b674e7cf)
(br 157
(pk 8 23 0xe5679e0a2962531bd7afb01e1626ccb37fc8912c665d6afde5feef1d89345acd9e1d467eb16783d3b0facc1da7de1d569cd7f8673d3dddf6d3ac260f988ffc966c3ce82c4d98c23286b27b0b9d331f07598f763755b7bdce849e4cefa31b41f9b44b1fb1050feac013ae0ff9d099e70a8cabc9867dd6cd49861cded6292ce8e554ef734d94cbfe3b1f9ac8f19c3af25e039652c4580752bd7cc3a259f967818a453ef544b59dfad76b29e1c734343a3cb3f929c673c9eb795)
(pk 9 31 0x35aa8fa073f62ccac227a552687611f40e64c48f1ae9d76531ae7602ed6b23392d4444c4550e3e1af19d3e83d675994c7df2b6a3053781f074697cd6552750714dadff4ec447b498f71155b50bab43e15ef3feb60f9adbf7d3bcfa126ad5bef5ee50e8ec6e3247a0f2f8fcd66754668b0c8ce96ad6aaef1f547669ebc2a15ef059e85b3f0fdd48df2a456acfc8291aa4099f4a71b23566e75e71e27fd6376665053ebec5cc6c25b58816c849d466f2cd49a4548d390fb8f0ad131f39d76537bbbcda01c14857aa9d1bef37d6de5677e8b98a738bd5967a373e8763cbe43a0cce0fe7d738748de10fb0d39d6d63d64d23937a8b5a341f19cca629ce795065e91e876796fdd286b4f8fc3e6fa7afb177b9bc24e26609a8d1a535d81c793e9bccaa2620fdaeb4a6f75b15438cce7454154619bbd4eb28d9ef2649d137f586f08a7c968731a216ce5aca6cf044d6cf44c96cc7d0cc43ac9fad4aa3633b4dd73602f64c50791e4f4a83e94671cbca905dbcbe874d80e9b4fe39ca61d63c330de54fcb3866a349a9d3b6b2f)))))
(br 157
(br 121
(pk 7 18 0xc71c3eb231eb8518cdabf2ce7aac6b872cf2e0acf4daac6d1f3107cd708143fbb8d662c2694dd1c359ae3caaa3b6dd68f19f4763cc414c9078d51ba70bd4e8728f6587dc61172ce0f19313e705f1e598d5eef68707)
(pk 9 22 0x3d58e17310669652390663d71c8369c3233533d9885dacabada39aa551f2b5deabd62cc367ec0c0a3e3956d9c59e1cc496d31c87da4ad2918acec2521f6b2a4360fa9ab58f31b3d3a90ed2fd193f75c8dace57c831ad4e7055943b587dde6d2da609836387d84d214f5a38e4b35344d4ed67eaf90e553b18f86ddeebaa4385de5207b66a07fd42f150ff96dac80f8ea8feb8e3dd3984c7878dcd82e0f95a2ebb59c45fd0d62eb3acf8186a83d553a94c775d56682c4d49cbd2afae43db594390321e19ecbd67acb5da4861f37c1353a76351cacb3daf8e2285d643e516ba9a5b6c60e7b075697c7217db56661ffaab3d079d71b02b2eeb7e8ea3163d1c46c2916053504cc7612f4775d4c6e91b56d04cc4738f2ac14c94f0e59b1d1fee2590c3ec74f469cba2b5ce603d98654fb66df91ac0f06813598dfc7c79640e2bee3f75ece32e8a5eacc6d67bddb68f0c807b1eb26c143e9ce812139f3bc8a81cc7edbddd6b39ad1))
(pk 9 32 0x1f0beffa579174194d3602b1e3eecc157c5c5e0e0a41d6a2f79c796c3e626540c15363a258704c1963d3ea43e8786598d07d85faef195b4fa07ecf3cb3558d8327d7e87d07eda3d14a1a4c3346d5a535b68967aa56d9038264362c9571f6d8cbf50d4e7d2db5481e3c8183bed445cd71ba7d2367ad4c6c75951b3d9a1c79635acb344c6707c1d550c291f2f438277628e0e870ccfd5129ad468a5ad260995093798d98b5d64faa2b3947073c84fee209436f9f969dfa598eccf1796c0e86b2ef02c9fb13d65120603d1ab1dd39c0fd3351d26a1ce1f538ee7ed5d1d86e276090eb0ca789a76ba90f1c2d8bfb8d6ca1bbdea8a38f53c682e14877687154c90e07b13f5473c28f06e38e8658e9ce6291a26b300995b609d4e2e875d82b3c3e7d2cf09a9261f74d1b3d896ba4ff4df2374e53c36155cc2db3707d174368d67ad45e635da1dee86f23a3589ca70723c1d1b8c8f8156f2e53a36071b8760f))))))
(br 91
(br 210
(br 157
(pk 9 28 0xff92f5579b7cd6d4ea835ee6b41e1763c1f3bf5c7dfad35ce5341a4f1ac31485598a5bd4d83e41a157c3977bd984c5ef07926ef41f8e6662940c5dacb2a72ca96be3c27a062ff60e3334f8d9e64789e4b296d9e6bb4eaf741a4785dcc1d0c7dc2ea5ae291f075048c747efc52641fcb822ccbdc277a94f643373aea01f8e1d2cc3957c655d5c070b8504599ffc1a7b92cc4603d6d19c72c7383e3acbe66297b9ae72ef19fc97b2c0a05f70ce668703ecf3191ea7f73dccd907f2e0fc24adff98ecfcb0d5bf1ff86d7cb37e3e2f03afcb732ae2e59658f3dfbe6abf7627932e36590f8b98b2edfa76b3b3f58b3eea705c1f35116d356a6dff5929259ce1a939857a318ac1fc52c80fab3893181d622eeb03b5580ffd21c1a0aec49fae1ce1c3956b9f6cc70745c3f1b188cc34eeb116edcf35c63b24f34f3c3e038d589ff291aefc44ecfb82e630ecc91b41e611f190f4f7a707cd4c2f320d29d7038b6eba363533e595)
(br 151
(pk 8 24 0x3dc3775a79acddda1d55aaedf28fea7af19eb84375e913cbb4c5c7963a26869b29b09b84e5165eb3d9425172f42759b3333906bbece4b875f3bb051504dda0a8ee1057b6633af1c375eb3c2733f2ceb1540c15270e2ae2f0c7cc78d7e8d6c2ef33d7cb653468aa6e9c1c97e3c8f10e13950b8ce532f5faf523d8f5393c6b5f74bec953b091a3e582f58d7999945f641bb1d3d5a7bf7a7c967b99cef6340c2a6fb1d06db7977a7c970dfa53468c77596d66cba0d5613b08bd3db6cf40e9ca74b82efd27e5849954fbf45deed329a1a352b55a0c159ef2479916de5d2b3c7855d736f3)
(br 162
(pk 7 23 0x9eeb1733c37a7718e273cd62e4377ebd929c647d73a5643a1c99270675dd4378762247be53b258d57652f99aedf43b4332170ae521e93d647c277e762359bd430f56749d5c2b9e784aba8e25957bb171c3ceda8d31b1c1ec3116931d1cde494b3d309b1efb)
(br 190
(pk 6 19 0x28e1f17590accbbd573e6078bffa836d8d67982e673d8427d93ce18d78e197eb125c63cb9be87)
(pk 9 32 0x65fb64bd2fbcc2b7b8dc6709d674e755c3ac2c70c286e240e3774d38f3d76b04cbf8f35f1486b63cfc9ea17d3b10bf8e3203cca5b1ad3f64c51e3cc643a47badee653196c63c3a479ab12fb7c03d8f8324c03ec9be370df992bbf3b4d5ac5e4bd44c6755c274e761638671d2a056ca9ccbdc7d6284ec723cb6ef59c3a625f794b964c64b291f4bd55dfa6fa0c8f795984e9ceb3b08758e5fbb18c6332c76da0f432ce987504d136fd6779cf0d627977ea917986fb6ab324798d39c9323bb215bcb286b9f521d09c2b572ce79312b2f7a7004aed6cb3293197a9f5396cfa1535e3966db01e9dc69314b28f36b5f2c8ddc6225dab9d39d56138754755ca3e3c3126542b4e6a15c2119a22de66f889791aa1aaffa17f6c1497a66a9d2279c1a33a7d67498446ad63e8f32fe294e2fccc6b667649fb316404ad95ae637bd27aa5c783a8abdd7635622e3598ccf9f7bacf971675932630e53ac8eec121d42b768ae6213aea834ad0e1a83a8b8de19673c37ddc17791df8c09f0cc8b98d06812c12baa0f178754addacf65eed75e9ce1d25c1dab94f844ffce65c26c71f)))))
(br 176
(pk 0 0 0x0)
(br 196
(br 172
(pk 9 30 0x9326c44abacad4c4a634a6c0e16a988acfd66d91208cf8be5cf3a1979ee5031cbe61755995677bf59cd6c75edb1e6a2f8459e75a456d667365e342deda50cb39d8f870f3b6b65e0a599b8b97ba6cdb59cbcd24a5ac689735523155c750446bfa8fa8ec7c6eb3054397ab3b3cc86a0bf5828dc3a2f0993d4e229b2d948ee33a7573a15be60ba583aa44d4f7db07e263cf7ecf1948f3f87d0f7d3dc9ed70eb39c1ba3cb6df526f988f8367b6d5aa78d0d496bd2b4a5b6a704e562d634d6798e8bd0adfa4fb20ac6a524af5cb4172787c63ea56b6d06e240e79bf50c1f6f95c1f1d1699effe416275cdf328dfb53f8b5d64b7a87e1ca89109a37ec056906264c930c4ac879a7b4bf483f735f6d1a59cd4158b95c09c2bca7cc57a71fdb6478f28bc3b20c52bdad1fd75e8d4ac8927c4494ff32f5653b0893d6d7fdf6db168bce64a5dcb22f43ecb8891afb3a7f1d188c5b5a2dff114ea29ad3df6ccf4b3acbb8236415c688903ab14acd42ee17d337eab1d0b57a545b46ac94c390cc47fbaf089f675b78f206655d9a2c0e5ab7a4f65d364b251aada9db1eeb1783f66f2837fcdf33)
(br 157
(pk 8 33 0x35b5ca94dbf5cef7308f83ea5efa3562012318a7f2cac4362d79fe7180f9d89fe99a631f588d5fc4597a088aaaf650e6660ebde873facbac2d9a81e0bae4dfc761462bb29a760a2f9ce152917a7635434791d8221d4af3a05308fd99842fbb957c79aea74e7e69574e723d8f75828750fc181f0a95a9d6539c8f63c07b5f6cf50fa1b5dc487d7f01ddb5fa4f2f5be88b23df353a56871fcbd6b98e3d757e5ab2ae2f5382e5c1afe91b0ab396729f331aa7b1e27a18288b29b183e2b3a8735a4d8a4ab49de7d30fb9eb0e640ea2e5399cf1fc4362a72ae9116ab63c4f9d8fef31f4c30e15311586256c966539c8d4b93191ebecf1d)
(pk 9 26 0x11e4331476c2314790f0ed4e64db55c4b1b52358391bb32cff28640f3123b0abb3f83123787ea610a8ae67f419fd6d9aa760cace7c03ca83f3b03bed4679ccc5e9e6d9ea3e55a7996c8c501e65b24fe3c4e3587c526bb27d0c51f14957b8d47d32db2f8ea2e0fac8226e95a6d0e4ba349b2d82fd38f0ea2f31418e81a9b99590fa35590ac9eb579df407a0d39cfed74392e8dcf1c63eb3ad4cafd67a0c6af71676b998709c2251b1f4277ebe6fce0fc3b9a8318e9dee35236ca93c2ab936a7373dd1b4b9998e999bf864291f9705f846e6c82ec51f407ed8db174dcec41e3d890cc635970cf9e590a0ea5c03c15cab1112377db3317bbd0ec2aa55ab30df6c3731bb2ce0c2b97b4e35a9f2e15039e6d9e648d1b92e47bcbf415ae62c7bf9ae6b950ad38566db6cf6982aae19691abdc9735d1e9ce1d2f8eaf3)))
(br 76
(pk 8 28 0x324787cbea31aa18fa4f999f9431acbed737de6a3eb7fc452e7cdf3d9a472667e46729cd44f75eb92e46b2ffe62fd8975f0fa8e6c237333f599e6321107663c65b647a1c3ea7e917e363fecbeb31733279be9d5677bab5f6a32d2453e5b7fdf6a36662e0b6cc8f13cd5ff3cdeea32e54c358be5cc78c84d06819eb1aa19f2b9a22d754af2d5704d1b5582b09d63a81da0d598fbde2b7d4899a9ec8ff0653e7525dff19c963f7e63f0eae6abf0f91b23fec96fdc32879b32c267b967e66b19d5a352d8262e27966b7cfe79ad862d4fc3e478b564658de283f358d2a07f333491feb22cd326671a359b1ca26b39975a43fba0d7fc7d77a9)
(br 186
(pk 7 31 0x15a626495137e709c3a179bb3da6b38260a830ff6cdb3ea8d07a563bbe6310bb3d1e318d610c85eca1c6f855d3d5a2e6e534da0d2b7cc15676d84e8d23d0eb31b0a9be1d506cf6db2d3653493bf51adf5f34ad4e2b8756619f36dacaceef5385cc6c28dbf8d61586a3411f58487db05c754acf9b17358afd31bbc8f059ce6d9be63312ee1c334eb3a0a0d9e47967cb4e7d7)
(br 87
(pk 8 22 0xcb0b93db66f87dea7ae5d576784e1d1acc55af57e8c5d7e25133f1ad6763c96d4877efb9676d82c6c0b856c7fa98c9b658d61c87d705cc7c6d3c870fc1edb0fc4e3143fe9b89ef32b4f69d455962b75e6ca6355b49689bf6186e3f0bc7e739d6d7153afd5b6ef09d040ad76da37fa9b4389f0cb498931e7b3a9cec4b43e318bada51b1f1319cf61387cce7f3bd6192ace43eda36fe0ce63e6c95b61d411320bf7f594b0a738bed67d)
(br 197
(pk 8 26 0xdc2b13e36098bd6d17413675ebbf0b74c6a0f85cfa86c50abdce74fa86350fba6fdf986513393e67eb6775c15b2cfc4b0e259a652b3ee259f42ad3798d9d353e6634f0f34f43c3622785a4f69826db2559fb8d46cefea18fb39c9ce79939d2eb4f7237133ca9f4125666c51c94cce3bc7c1f8d9fd66531b90f960bcfb6c7e8345efe91b8246d29fa6b6707ec596633ccf9a1dfc151b8d21c27d9c7cc6d71dc87f98334b3a59bfa0f1ab6c8f7ebbd4687e17625b58af313c7eb30c2a624b5689ea6f543bbd19cb4b21ba7ce72c85a673ea278e7)
(pk 8 25 0x9e13a444f7f5392ad51b23db625c398b9e52cbace628bbbd28d6704c9e6a2d2ce9f2f30a771331eff8d4a5de7d0b67386a0bbcd9767a08750d7532e17a705dfc1e8a67cfc1abf9e66b190bd8c2ec432d743b4f1409d3dea4b4135a1ca8b93fbdd65b67bfeb1413cb29cc42be29ef643f4f13dfc3f2d69e346b591f6739b78f36ece59871dfeef521ca83fcd64f2de2489b5c325b6233b1e5f4386b39d1b47ebb7e633fa76864784bc68fcc4fe5364276db3c3f8765d6737eb38b87e7f43313513bc52d3bc9f2f1aa98d616c3b0af4152d8982d2a1114ecdf6a34f874130b599e3c834bd06b38573d3c3f16b167386e75e2826ef3ee39e8e1f))))))))
(br 196
(br 84
(br 127
(pk 9 29 0x2d09e4b5a734349b4c328ba3c6a9b2a0aef1940bc7765a6afc2737c159e05b9c8e76b8b48d8eacba0fac372ca03da66f8b59eb5616bbdd45060ac62ff6bae74ec02b54685d06ab9a46a47f5874a4b2ab615dc9adae3fb9aec2e395a91e012a374f92a1b11893d2e4eccf057ccbba345f398e854a7845a59621581815f9c8d356b12ec3367599e75b998fe717c754e4f30b5888e3635b48caa5031dc8719a98fe76bac8c6343a46d394c0459198c528956d1ad8cd291b12548d9d9032fa785474ab054bb0b5e25d8dbc51c5a7dae0139a0d8acdb6f737a76bb1bf59365a568b9ec8f3af3c629584a4e327804724b40c9bf7628d42e731cd268db58837b4a71e128a6e7cc228b19281ebd14a3cdf4c6a7cf2a537d8c44aad4353e794c61359bef325100947d71166f9fcdedb5385c9b4accc114f03b2ff736ee376137e4acdea71bbc7fb6253b610ccc807d5d8b2996c3a538f4e7)
(br 117
(pk 8 30 0x671ea396e26a369a9d1a532962bed2641af98f319b1898f40d1a1385c54c5ae18c58f15b049442e146263e6fac77b13ef1acae63cd73b1cd8f71817d353a1d850d3b5992f78ae7d2cc94741f76c261f4560f21967364a2a44daf24f2ecf1299e15b62e49e66312cc5eec05c28567b4adb75b1e5dc3df128d2da765366629f5d9c498ac7403d7fb3cd61d0acd29d8aa9d94736984dbcc54f0ab159e39856d856fb0e8154726f1ebe098d799814f64797a9e39b0874a4699804aad39d670b9374e19a7b660773322d3b3c97ca4e69e93d4ce32f48f2982f9e0997d998bba1ca4d3c2b3ef2d0ebb3295db2ecf3dbeda6a30ad84c97c7d9f)
(pk 9 35 0x4d8d62e8d828d6647d17c6e32ccc3ab3a73b092e1987ecda61f4a43325d37e42fb5e3ceb1ee658cb3c7b4c2e9ceb383e7d0cc3a6fd883f84d20f8c86659c2b5897f6666a4db18d97903b6fd1b678bed654b3292ee63c64c42e47b5f17dcc6c2629ceb26959cb6d33982e5fad16736f7bfc3a9ee07874f779df9d6d6ac48bb849c337d8aa7968732a4f83c37f2637cdbdfae8c170502b984cb34e78d063ecfacf66b793996a4d07aae75afab449d99cd3cf23304c6ea60c8e6f25fef2332d1bf5948bb9bd67de46ce6cf3d94a73bdd03468fafb2da0d0e2a237d62abb5dc92e62cf13cca37ca8d36ef41f3e10eb5ecb2c46728c6d3e1f4394d1abb057d8fa51bdecc179ce07c5d76df57387584cab39882e5539d2c137798b99b1e19864c5677796d39df69b29a37ca511b0b4b353f7251f51a0bf78ef2d626517cdfac24d4cb733299d9366f46c5ab393d263e828269f064178da1d10cc3b4d573f8de6e2585e9c32537959cb48f0c6650c675cec5299bd06c1213ace3fd65397)))
(br 172
(pk 9 36 0x21aaecf0cf77089cd439cbeab0ea9367aafea8359ca603cab5d789c37cb92e3141abf09d9eb359eec17df4e30da7d25cdf09d06142962310b2b044743755b3c167390c3b4e0faab17c78dbc7c698a529b157b3acf5b5f34ad4edf575469eabb8764432b9ec4494edf057f5bb90a8bcdc2be78dfbb4d8ee6dd92996635f365027651a96c6d57e03d754e70e989e6cbaed5653418eee34ea55dc44b8946a56377cd67f41139bca6d9729a0d2b3cd9ea77cc3a8df325a6daf4ab5d874bd21dd9c9cf8f0516abf65e88baf6d8b5d61db23e8d46b41aeff46b55e1965b6ca2de79fab3f303ea4dc528d418b5b66d04c599125c2ebe1f4be225117ab4d6114985c5a6295df33cc4aad819ef3e59e34aa3c83191abf43a159a55a8d1ddb604683d8f538b404e1875eec5568b68c38b25432d9538b3bea56ab5dbf48cd4788cdf53d61c7eb2a1cce8659155c5e44a90ca589446b6966ea14d3ed359c3acaeb350ac182e1961d2b7ca71a85d147b7b80d4c49ef0fe42f9f47c15bd4a6f2831f4df622ac15b16b03bdcf5f21f18d9a27b8501)
(br 157
(pk 8 25 0x167fd5101ef2833997f1eeb19da647aed39c9b4e7179cdb6e3c20a228b87a8517b25e80adf36cdb43ab17c28da089322b51c27ba8d3986c8f8661c01b8447d14e701e54b3538e5078cb8e41c5cf343a36b9c54b904cc6478e86282a126fbd16631f46d0f0bdc7d597597a8763c8f7ed5ca72c8fe780af71f546ad7b666eb07e6c1d79030744dac52a67181e88a7bf05deef3218e9451e1781d36e33185ee6318abcca71f55ecb1)
(pk 9 27 0x6b15b7f948d713511774f82b35d9bdcf7fd1705e1815e6a95105ece1f7086ff329d6d0fb9d31a35ad2b00aec132f41c25f2a3dfa0c939b065db1b8ba8e0b81e830af3cf9a566bc171bd105c3ef741efdb382f0c874e15b08c42b0100f099a82247c6fd17ebe6650acc59b19ca265a39874f2e4305efd6b0ac5cdba7006347d67a6de5e6376d87d4556df5f362c65a398bc22e2cc5ff2957cf08bfd4682f0c299b28a7bde8b116babf5f953d0ad9e029598c8d27c5c9f6b4d98c3ec2f743a702b62d943a4555911ab445adacf5ce9ebe6b303c46bcd8d908ecc365577e51f67b6c6b622e8d36d8688643ef1a8eaba0d366f9b43779999966881e38d654737cfaa30d970a2c96c020af365d2e06528f8dcbd78118ae83d573292efd0cd38676c328f0087539e1c28e15ce2e6328991b7461aae05e8bf4c686f7372cad88b3de1c36d18be0eb6e896d8a6670e83c6e6a1ab1189ee2fd61a9f5063ae9c6365e60daccc7d55dd6e99c3592ccf3359b314c545ee372fa1cbf1e097adb66fa9c5c5dd668d298666c6759d8f61597d874a44a9b77acb6d465328fdbcb4cda4d88b3c52b39514fd64f8bbc94de71b))))
(br 157
(pk 8 25 0x1ac3ad63d06aae33bad39e092ca61f15b0544960cd4ff383e73ac46f8d45d0fe4abc88c8b3d6629cf761909939de4a81a852594d4ebf2631ea66399bec312594fc89726cccf66f23fd39d84d2f7308fba6b2b31cab7bc055f1f5ac3529aedeea41994ef311362799ab6cc7eb819a14636db49ef9994705616b18a89ff8929d8566365686af3296da36559e15297b9d6f327b33219a9acb3b68d9930926cce26f99897a6b291f9b)
(br 151
(pk 7 36 0x20956c767ce13b2e4b91e393cdfa6f69a0f20b2becb64b46a44fe934db1ea76dac92a1c65ee3dc7d5f4148a350eb38c9268def29e6c17c7f58822edb7eadacbb1e326f75a1d76fb49849dee91254de6629de6324792a468d0f95a9b48cfebb43a360950df670f97d4ec7acb093d4c5698a953655489e8709e2ec7a1c3a6eb289c3)
(pk 9 41 0xaf65f337d06636ba0d2ccf8263ccabbd0796ca5e4be824a5e804fe13b149723c1593d66926be2e79bb056cfb86f9e251a8f98b0e26fac17f207bf3354e722784be4f4f8f3820fa3cfa1f46b79bdc74291705eca1ed8d7c8c3cccab2b332db0c665b72b5d4fcb565f1b764dc35a305c26c2cf4159d39c3a876890c53ed856864f1769e5c9f1519f454e29622e58c0235d921b5cc7361ac39905d9e8f05d7c178291fe8f9c1f7c8bb3d0c132794cb6476be0fb1fe75c1e77e5d3677a907e08652e139fd230a1f6943e914eece6bc673d87a09a0f5951bac547b8d20f5302ed9df7699769e639c9e7d32ed6415f4d964c4d798d06bac54abcd9ade6065eaf3430b92ebb4ec0f53aac9bb37db334694c3ade686cce6c3e17ef0d4262aeab599aa7609a0f0b8eab506b2f2602a566b62371161d59726ddf846bb23263510b8f32a0b98d686a130abee0d598cdbc1d7066de67b2af2683c96ccc940ed8b7ba7655f6c3aa0d4e7137053e3a41c251b304c6b172f8f3513f831eb79cd97d0685c376bf25ab0aad1a9db16f76d85d0793d068343304d4664439b87299666b538f)))))))))
(br 145
(br 146
(br 172
(br 155
(pk 8 26 0x10e5d78bf45637dc76f80d09d76a7593f9941f5abdd661ce30918f6807625f1f5da8360e1ecf00c5e8c7b4ed8300d9e541f61e0be953efb5d61e6bc643c0e11469c655deab4f807ce93cf24184c87827ee1aafa073ca53569e67ca4099ccbc83413cf33e9c4b80c530a7ff836fa835c61d62cff8f5f6dfa7e44f727cbd22564965e61cc91ff94e49241ddead07e0f1f49e1d41f2f0561fbfde4033c952fc1006513517c3322cbb9f251c7413d67f80ff94273f90e4a069c67ccfb687356e7aecf65f4ee17d9dd)
(br 171
(pk 8 25 0xa7198b88ad7538e1dbda7d658b438df2eb6a0ac294d67c9c79e0502dfe0ac75090beea05cacde90fff591373ca6694bfd7562d0e2f639897f8583c4762b678dd643bc3b1cc7df4bda3887e2dcc09d598b310597aa2d7594f874b5e2cf43a1d975ab209cc55271c921427da82f182b6382a7d296692fb5336921ce3095967934afeaf7710ec2a120b7f38826fb16a0ec751d64168687189062656cf3f89652bd218be08c4ffce907b99c76667a6816627ca0317caf796ab6aa9143d2dc9bf94dc49566864b02e089f240b499f1bee245072ad6e074962dc7c96a4dddc7f79ba8229fef21d6b0f17c292417ff01c9e92a21383)
(br 183
(pk 8 26 0x2a82d7f89150df317cbc24c7500cbaf521631ff87a4501ec3cbe45009832334a66fb2943b779a84496dffba8be62978483a8cc3fe166e2f97a0a1cb617cf9547a2f43d4f9e6ffa1fb866babc9144408a927f19729139a66acb9d5f1698806b32ac117c890cde4a85ee3444f0d42c2600c5b77a1e6209a4c1eaf9a9145ef759c3539a7816be803b21bd689e2227844914bfc877a200d065bba2125e51e39212f0ca57f92a0f4397dc5de01bfe4f1bbdd8e911f48b1a04575e53517148c4484c5eba9950f0062295495a972c40b15bfc11a702693f600d75910b57fab50e8354ea4ba8d4c42f68be2f9abb50c132fa199e64508a1e5b59bc8f98ae79b5538bbc18b4c5be86627f1ac951e6dd43c87b7a952465fb4d)
(br 179
(pk 8 22 0xdde52ec58fae3763b877732ec11875178ae19d5ae2f36390677bb52f7503ab166af944ff949058a8d4e64ab5620ee5575b203af3a94034315d6a63fe85f6e638eebb7fc137917a1a5cb77990c0363ace4a52c5bfefb17827241adbf1f5013355a92bb4f3268a4a8bc16a73d67c824a2fe3a2497ebb45a0b67b885bc6b70a20fcf33e3b71248d53f753fe83456a4976bcc2f85370ddc4bc2fb171d9260ca85f831a80c2a490b7100c018cc1300775599e6975e87712e2b057755fe25f8c4bf78c609bbc198bbb1260de63e525e9cddd4e9a718b59e169a8545)
(pk 9 35 0x911cd6c9f07778fa035c603ee9e61e512f1cf89e6099e8a3d9ccf327c8a5ebe779060e8235018bf09248bc8b64a74f1e66e4963b7e418d43ca8573d776ec3ec1e278beeea4bfee37d8d45e7ca528ec147d1dc3bd5c8c4509f090d47a070deedbaffa563baeb04074ba4a1e48c298b2f1145e0b0e228aeb23b95b729c5f2af72c9dc5ebb33f1c457ca329e70655b8d2e59ba9ba13aec5e6e389cf148bc5709d146f0c6af50560c87051d97a279bb1c5f23377375158f0e3b40f5d588286fb2a782cb68d779773762f9aacd0ec65fd7126f80fff4943e0c37ddddafb1dca45e4b8746f850bc66150990eea1ec5e2a13b7ca6c469b20add8547518a1a78be8614798cc1317f114d3b468891a8dc45c38be652eae2ed62ddcef8301ecc8392fb13c6f0441f227127c13507a6254076e0a57d2b37e7715ace17c946b7776814be3509b3d7521fc617a37ad314115088d60c2f04f1c834d02a0dc6eced79d1b5)))))
(br 161
(br 165
(pk 8 32 0xa79a7cadf50f2f8a6e762d571162f868310d3f74354b8cbdaddcbd088da6f8ee4a13c8383c4032986a16298d1dce3da5e909b9cdf08bfad4e301ec32c4a8d8b007daf98df4788f8124f68e55ed4476be459c4048a3c17100e0eec424066d20eb8266e631fc7c369fd76fd2eed5bae6e103e844ca2bdd9c4575d58254c3009057bb4186e6d37dc608cba8daab8ea1bee92803ed3187cbbc2ddcbd1dc5629924d01c3e926f9285)
(br 171
(pk 8 25 0xc2820bf892d75b5228ee09a56874921e14c63aa3169997829667ca0792e747f82612a09c14de18efc2a304d2b05828885e6d007f3218285e958160dfc3a7ec74e90a7ca05ba85e2abe056fe0f090c9a5714c1652848dd04535feb90c5ee36b9fd465293ff2184c83fe60cc2b5743291b84ec24be25a33bd4b19aa2457299bf3bfe6f80d308debfd1a0c2728cee1897100e922f1ddd24f4ad07b7a7cb5f8ffce857f98a969291e875ab1)
(br 179
(pk 7 19 0x1fd570b47f229a82cb2558854a60d31e3577ccbd7688b1b914b494bcb2971fc8aaba0d1fd7a156673a0580e4855fc80e6afd7cdc6b277a9aa8a82d665e96e108a05371ab4c55bb8eeaa5e968acca2e7e26182d17f14680692f3)
(br 178
(br 159
(pk 7 24 0x278f3411d4577cd750de7a0125eb772091b0dfdda41058dca48d07a2a0355df6e917eff7f1164b0d52905e60712c3c4f4065e41eee7aaae37158262f6ea3a1a8ea7bdf496fb5182c950f37c2715ca5f31bbb4025bb97abab48be79a0d90a4357f04c7469dde1c00cbcf3ef)
(pk 9 36 0xb54f42b2f0397cc5d2f28d512034938f31e60346a1e6f9882f892997679faae715418a617aae41e377a94c3b06d486d229b1058aa78f315ddc1d41622dbb94cbd00c550f3510eae8351c1fe53156ee55c74ae0bd15e0a4c13116aa9e0b1543dde4aca2f4a7da17af58edcdc201c065e9be5343c16b9cca351390c861b97a03615d78049892f762ab9ca6212bd1b8e86fb8937312f68eed523d5e686b9c03ebf19c162a92715cc4df55c79f13f316a3a94c3722df337c025bb8df43bb15fd3749e5a0f50506ef2992c45dd4ba92bd4160716850824b7994c152609bbd0f058a9571db55d5762d15f8c01e3ceae0351c3a1586927168aee3b2416ee59bb8702c8283408d3d43de4833343305a17de3a8f7ee0f4bc0b375917cf34101aa31794a50b4530f777df5729177473721b54bb5f76852350cc6f7dde45e77d5c2f4fbb43c4d738164a436ae3a1ecca9355c5e16355ce1e89cef557980c9125099bdc6801e9eb9c270c4aa99427c25758307a6b04135a663ebdc01e0373401efa5e0a87c3154063543dde0b46928048fab22f96bca444b570b58957f))
(pk 8 26 0x1e47f41efe62fb515c4957b2768acd255cdcc59dc4517a58c58ea069dbea5d80da3845b3be9253406a31ee6fa2fcc2c97a08dc06fceed493f60c9a2f9abcc76ddac8da5da93b45682c222fcc9a95ad837effda037cd078d4a96a55cdf1bbe67ba35d25f7fd0f60969b7249ed51dd82bfe8ac5f95855470600dda078448aa8e03d46ed654788337dfa03632482bbe776a35931fec2959b9fd791dcc6b5871e61417816a5e43d7e8a60b8790f4534ee70bd7ddeb38167d6e8d401e5e3ea78c63715d2b438460893764501ee6d9157f2d)))))
(br 165
(pk 9 34 0x82abf14ea0997df309d061fd0d1fe1e2bf1259b7d24bdd80f73a9d9af84e26e1f51eb69b7ea4f003bda89bb27f15b46e2f2580d8b0f7ae1f528535d8c3736c546e5f61879c5751bc3400eec6e3ef938bf9ae6d17f160a00c3ec353c5f0c37e0b8bbc5edf4f94fee68755d4ca06a1e354fc37dc92e3d46abb51f1cf0da2f56aaeda0ac213c5e2ba1e5b55c30bf0be6cf319282db60b44a7fbf3ee8a3c33b86e8782a092e6fb8cbbfd559fd9f6a219aaed342049baad84ca29e27d9b4932a7cadf44b570191b069f2af0f026148781ea3ed2ae86ddc86806078ec8706c5816149a43b51786b0f1f0d4a6058792a7c5f60c162f308a65effb8c169f256b8f88361cea5db6dff0cc5e83c53080c051f25cbbed7f129548a0bf407c920f5a92eed1787cfbc2368d2cf0197a0fa1e1500d95f36d93416fe56a51bd38bb0afb41239c9708a34cf49c5857f4f971cdb37428dc55fae2fceb69bbea2af75760b4350f38f6a4b1d1e512055d928dc57f5f21f3b5fd58c3b877ed6382b8bf85e24c1a15da43cdced6d80604e1e6a8d0bde500616769517e1a02edbb53486c131dad1)
(br 171
(br 157
(pk 9 32 0x1797c7cf85bf056bacee305717f33fb885f475441e0e17c761d4ec458346f7c9a483eccf354b32a22f191e18c36173006839a9c5fe1e30a1e5e3748ba4c46a17a939acd46cf0bfbffe7fcc4da43e0c0d78d4e4b6381f88dd0d2b793998c1003c20aeae3b81c47a59566e611130e2c019b45f3fe79c6089fd26faa462c8943f1c55cbd1321e4f83c96693985003ffa0aad9e52088562d8f7531d06133e6f528f855663050048ac8f51b10b1cc636698d85b6fb3ef77c59f7aeb32d8cc398cd3c0f54db6fbdf815f2a44541631aaa308f62a4c3d259a0e63acb5c0d2aefe37e530df65eacb04bd58b157865e9af0adf32f6db7755b3c45c24898c5e17be30fec60c131842fbab100929985e7f2f4025b6ddc75518c60c2b719f2b3df7ff31cff06480aab2ba885743cbeef863116c2cad0959c3f85d702b1814c787eee1380b2b31b6c3aab04dff51835918c9e1d51b5c16db55d3b8c00d8d5c6254c7cf4d)
(pk 9 28 0x30814e9a319adba5334f74fcf588a41c9ea78e67ca14e9fb27d0fdf9f79e312a51d86461dd53ecf1555c15462f23c164af9b5db61d1583309814d8aee4663fafaab3e5869159df61d6bb6f1c266e128f7717729058be92633df851567a9d22e341bff46483a0abe0f64354dbecf6b99f4733dfc869e95b8c297dbea0ddeff844560d3ec86cf29aae0727b8d3e4a157fa0f7fcbe1141bbc56cc879b8622963d1c6e7f8631436ae95b7728d58b65e22c3a0b67b8db70447671c1a262abb5c9e84a1bc4826d00f1e36ee19c760ec17fc67f1ab9c7b6435860ce35661ba99e0bf9803ae0584c08d8b003f95fd2b20e3a1cc26e3b914070bf8bcf17c263ec2724fb5f47484d7587809c77444d0767119853116f5e1d43ad55729aae48bf3efb37d29cf1cc26496fe1e09b66dbd78bfbf2a5fe52715e7a4df980b24fe7b8331c0d0665f26bfe7fef13cfec782411fd5525897d20f19b3c6fd9909fb185fffe0ce4ddf0d866a10eafc487848a92df86e2f372158440b2b81785e50d2290d86931d815bdb3cb68645527820ac17ae553fc18a477413fac8046d25114bc16c44ad3d3441f1ac8daf2c5a4b6c9a37a203))
(br 173
(br 127
(pk 7 34 0x625eb543557353aa7aa655c4453fb25cabf159a8c01c1253edaf06326af5a4191468e9c2b655e0db600d8422839e520cd7d8e38b0979b8c3240369126b65f9f0f7c6ca3e84a9f469be83ed6d9b44bef)
(br 157
(pk 8 33 0x17dd55ae612719d28b292f4be93dd324963eaaa0f21e6d7788a0e822941e5e85861ed2fbbc9afe3daac94141e7cac593e751855759c2402554a417ae21bdd886309768443a5f7f2f556b3412a83415ed7cd85c4a09da5e45371571be9ee66bc1e0b6906683c5608b2589090b066e68347f2a56b48170788b2ae9a5e8562123737c5566e6a28031be6efe5e8a4878b59b9957fbed1fc6ff32cc380cd14bd7bfd034c221e524d6fa829216ffb6206ff9e21e25b995039f285682ab97a83c178e3998f88bde3)
(pk 8 24 0x1da8751803c5b67f2683fdfe54c7398dc9befeba8c61db705ee2936b0975e30c3b9fcdfab9049721ebeffaae9f2f14b88588d2fa8e1a9e16d2a55d6dfad75d73d0f7fcfb67e118e97a225d0dcd6daea4d7ec18e6c6c1226439cd39afeb541b72516ba914d26fc33b5297d16d4d89577b003da37f9e557b246e21b49946e2d5495279144f5f29bbd0564022f21a4b8cad2a5ff1a0b0be1b6d9ff4d02f88d3b1b85e8aef0be0bfbf4dbe2ed4354b8ca6ad73a5255ce98866e37da797cd2ffb6d3b22857a486c125855348d17f79045e6d02b372d75d6d53b1bbddb64edfc9a16435ee03078ed3edfdff0f5fb4406acaae2917a2944dadb0ebd3b008ad624b9946e5afcd07b88bdb6a4e96614d4a03)))
(br 203
(pk 0 0 0x0)
(br 174
(br 159
(br 157
(pk 8 23 0xa5bfed3e7ae9e95398e6272b65655b481d8da5ddfe1b68ca683388dfbcbe0bea8da831a976be4f0d5da2f0b59c0bdfe2c155215a8c6d4ec162f47605a5a0c2755e1e6b9fc0b1d71cc728ea4fd2f518aacb8ba46d3fc38879ba1dcd3fac9150e090cbbd735eea31ff0e2903cf32784e39b575dbd71cc5a0b9d51d585433b540655fa4c76f95744bb56bdc6a8763aad45fe49ea873fab46d3d6eddab9c59370b0dcbc7f0386f76df2b78a882f7345dd)
(pk 8 29 0x86c916656375d5566e492373f94d1a6937d568e650bc0ba3b750d77bf9cb681e030bc562ee1b078a3ddc1965f297617be6b51f55a7ca36fec3bfea31d2652a4977a1e87a386add29996ff157372afd73a8ca66fd2aeebaddaff43c34f7910a9b893f9d0fc590f559474b9fdfa4b0e8b5f21e25e1eb4922a493bca8ad7f807c89fcbead74a1aa46ebd16653e7a3aeaf71ba87386faefca86b178e37f9b0cbb16ead7521aab04bedf9573721a07806ab68e3f29fdeabfba1aa8e7f8305b166bcb29f01ead7797d066fe2e091be4b801e2ff50d59a200c5e92f30ffba43ba883dda3c4b5989596bad556e21593d07944bd2b01edc8fa13bf4512adf1baae2ca887515ddaedcbe67ce39398052b1ba0f4510f2941e2fdf618a3dda58453b0ac1aeaa31b4f3ed))
(br 157
(pk 9 27 0x24b76ee4964f398df35318f63ed586bfaed2ef9a15ca86af7532ee0f865dd93c977ba2ba0ca6fd09ce6c7ab806bb5478817f6a1e12eee77618be6a4f244878cca633ba40f243695c2436101a2b8aaed64ef0cf684ae70096097dc8faa24c5fa8033701a1590f39f6837c3067bfcc14cee876b9d06f715df725f45708560a03427fd55dcd5daca282c3885fb9772e6dd39a8a3702d765e43ece3b8167d212e97797cd484aed3cbb269518d4c920b4ee44497654e6efa8355df3318dfb43ec1248ae38058a67fbda0cee4776ec487a9207b91f5ceae75dcb9a2a068162bbd9d0dfb5de6315dc9a92450559d46c90c53ed6ed5bf96403349042c6a4577a89cd779503cacef43cbb2f7e948ee691a8069521d914e3aac7382958560b0ff2c96525670350782be6e2350ae1c3f9abcba4d22ca900d7f2a1545289141c2a354d1da2a031146f0f2d875e796bc6ab39ce3b1afab8d37f228ac10bde614b49143b949aa7a0755178fe16292a512353caab4ff59b3c9d7)
(pk 7 38 0xed31ec80f228441fe3f923f9d3b97a8d48bda3bada812015dc97d0eaa3dd9ed07b5c3725619554c010701e030bde600c89349be76a4c180329c3924966b951590fff24807d2ef21af887cd59039cc9615ace01dd07ae94092cc9a217bb457882fb2a2837fd0797c963da49a97d51c1fe530b)))
(pk 7 24 0x7350de6c304d269ebbccf5f00917df28f954a1e49fb21eeb882c1543609babe6a5d4447f594ee5baab8452e37cbb87c58879ab5e3f90d0f04c5a5dbbd1316f320b8a1da8eef62cdf3cf140343ae6957c586f0c5fd73bf3ce6b7cc5d12ec5662d65baf55ce3e8da3515498710f87596bf104493cd7f2d))))))))
(br 125
(br 152
(pk 9 28 0x19f93ca353b0a917a8de8d778ffd6ccc577b8bd3fc4dd5bdd787f1f97a451d4a2f9d558e36eca5dd121162cf53f8bc9722ed8de87c20fdfc2b2292e114f97abb6d9bcdc3f2ade48a5eaff51b6dcd71ae7b50d645846e112ad949762e89f641bde37290527a0e7835f22f1bc5fc58a3f32b09917653496f4fb6d8c523f1791506a4acd9e37516db0aacb44a61abb8c35ef1bcabdbc16fced112acee55eea71e78abc93f12a08453b51aac592c4a55ab419f1dfc4e382a4fb2ffe2ef3e52f389fce36fd62524ed946d4331af1deac62db65e228701dbc91034b567aae12666e355cfbc9253cc8f82ffd37cc914c6ddd1add67b0a7e8a1d06ba93dc4dee937609563a0f9b828b45371616669207257915c3a636ee3baea4fb718d9604291f0297725bc6e248f9785e9e62acd75735fa0a99a834eacf77bfe4b17aa8ca4608f26e068de1f67aac06bf46e82c302128f82e2c82ef7592c65558b178ac9235dd0dd943ff5b752f1b)
(br 157
(br 159
(pk 8 28 0x2f76897476fd3b6ee521dd572a7f21fee5e65f5edf9efff9e808fed8e794ad693dc0effa95fe0cd3d40b5d22c77d88c90bcfed785e1782bffad295fe11923d1464b1d2b41aaecf6f98e3f408ca895d80d3cad75b4970780eafdbbb3d0f55fa4c719a3113349be87ed053268e7f7374bbced816ee1d51a0f33226d325bedcd41fd62b5cd573caa31eda60944737f0e7271cd41483f69772e7c46bc943bbc87878acbaada13be63baad76077732fb233a7655e1e39e2907331c80edf6998e1dd8bf90e6bba3fab78c55ca3f69dc8a3f5d84e810ea56c71bb3c08cdf3fb33758aa0aff41ab507b8856e34f)
(pk 9 30 0x10f0ce2f17abb2944caaa8d5e649974806a685ec4628ae615b775832e62f4f3c914455e8394411ab877556665f5772b74ea83dd6107fba973a0e08a752f5d7a1e49b275d11d324d589dac2b72a1bf6ebb43b1ce6f539bceb3d6789daa356fe792567b1d40f6ebb43b5dd20ef13761e55e4acd9e01a7e2dd8dfead39d730555bfa893cb18e665442b4ee082dcd5cd55d25ba035667567aad5ae758545fc678c74a1eccfca26ed292a9aa4cccfbc4f4513ca8fe3f97bda4f6395428399ec58a9f3aee58ad34171a8d5f98ef36fc462d57715119072f2abafbd0e91927b06f6a1e199aff33b61d8f667927ca849247a3f811e66111db3d12f332cd59785e2cc907fb3cc9524927b60c2be39255605c74d2c867b40d12e5615ef41731f0aba4ba46987f6827c594b1cba81a1d718fab49a83dbbb681))
(br 117
(br 172
(pk 7 19 0x9f933ad347b2594cb941ab5aa76a91bc4b9fef14f147fff9cc732a151e96e7f23e09557f8ac3dbafbef290f5664f8e5cec3de46f1f07f16910970f6bcbfca55fdb8de1e99cfb35edea0f3750fed268aa518e7f07a027b83438a6730fb78def284cfb4526fccccccac9)
(br 202
(pk 7 23 0x1eefb49b1c3e8ed8b51fb1b81ffb0a52ab21d88a83e628dffc8798809da8f18c0c914c1e61154f01eafffb40a5295f46f0a94c7d02dfb8b15264fccc31051f0091efd55d0692ba67c5b3eccfab8dd8ede6f5c4b52363e8f31edc6f718124db41e96f9d38a375452b3388f599c890fff82b8dd0e010ff162fd158231feda683dee9127b89cd3e97)
(pk 9 30 0x1ae1dc1f4f973df452ada4f49bac25a2fd55e49be9cc7d6adda2f271159c40f55c9e82f60fe38c7e2037147b8d8d7321be8f17eaae3707daf62b4de5d6c2c746c03b64f9ec5762514b904ef0ee65f363a369526eb4927b4d8a8f0de0fbac2ba32f5c647a0d22e69968934c5577e92e8a1bdec4bc49a5123cc8de3e87a360afd75c085ef126c1e1e7b5ae3e95a49c2707f08ab416d8fa283e9ac713644ca15aaefd25c07b16ccbb1bfbd1b250fa0bc950969fa24792efd2298be6e2b540b1cde83e1c007b5f331d1effc962bbdd68db890fa341fee19c1f6114f97198bad6d2d8b6f6ffb76892e83d8a8db1ca3024faa16dbd0e83d55e497154248a034bb92c77f0dfd674f784bbb041f9237c09de8f0df271c496ec18d8f66662aa3bc96dafde973bd8fee20854f995ae47acd078ab8bbd57868a46f92eb4141a47ffceb4d1d35739d8762d097355646f0999b283f44e929e274a7a0f12fac8f1bf1c41ede9719537ec1f02d5d6a8d995c58eab7fd849a7f25eabf41f21d49251e0a0fbd9de0b0693f54aa9e0fe107e36013293e4b0f9afe24d339eb7)))
(br 112
(br 177
(pk 8 28 0x795b6b52fb494e68233567bb16125cb6850f4fbe69b6d79ff759d7db7f814c5faa4ed7f0b63ef643aecffb16141b22204ffff25cde8eebfc14c6d333b43e6e4122d8e4d0f652823e014088b5a19479db22c71158903ee7fa328c7e1f2b7ad849ac718c8a341f816f21e7326ad33639bc4592e824a5440a0ad902c43327a3eeb07d0294bfd02a64ea251f5fe64769db021598c331f993f8c7758ec2db0f644037020a6e29a5c39cf4ed624b952f)
(pk 9 31 0xb265ea46eb9c619666df5d2ab479eb65fa1d875d5842ade43b191414b644d0e9d90e95baaa4d057eb0a0cde633db120db60244cdb19d1afb7ba12ed22aeac5875c68f00a0d3b3db7554c60ac2bd21d8e4590edf374768767ceff84e92775b9aed0eb1d7522bd4abfd08cda3bd524e33aab14193462d1ec7310ad2e316f829658c41b2024249a016d84e63c239b7c084f29d77eb0a757bb6c973db1ce6a28978d8a98804dff231435da837f20bad0e452c9b856194787520eee3ae8fb61bacd5d0655c757526828010bda1baef8d8e0aa3dbe005281ce6977e9e58edb22a0dd6fd735da0ae325dfc3bb0b1c9724ec88afe0f9b80183604932ade2921b6f49a45858e41a5c1f4798c2b5515d7cf5b96a7f1fe1cf6aa299b5f3cc7278f8bea916dbc6f159f7d648bcaa8dcd7aae835b5068386f52c57fde50fb1ec1a29aa944f639fc1f6f374049d6346f794ff8ad0f045287988e7ff27a09295056d48f07a021f2f3f))
(br 108
(pk 6 26 0x12d9099a96ef33356a0ff7ed0f4ad8693d5147b8b45a44de1eb1494e21fe2f6218a58c565c6913fff9efbf288e8dcf359e7fc454b9d21f6d33e4c41f269a27dba08a7a51b)
(pk 9 37 0x195da1a6f251ba7f88649fe2370522bf5aeaa6f3fc1047f1523722f79026f63bb76c3b56b470e856e28f5d4fe4ba058e0b0e4385efca67166bc4bb1c52834cbdfc86f3767e45eee922875846eab25cd7f1876b6c1d6de5030f3b4df667485f55660ff4ad85750c906a96c14edf2ff9afccc29e22f1d40b1cc5d59061a4187a0c7cf21feb2680e9f56aafc477009171633a343227eaf78971923cbd112abc98bbf693ff64f9333b6ac831e9df079bca67308f4b2f2ddaf1547dae6f23d5700b9d34a0f14dba37141a6ac994efc4f94eaade765b948bffe29511dd3b1792cedb57fc8f55c56188bd4a53c9ed64bd3fadc8a5339a786246e66eb1c97aab8a677da73255b507be66f2769e516790173a5b94ffc3d189797d5b3331fc03e7741b87cbf8c4f87cdf59ab6b8dff39e664b2dfbecc332d4ffb33d74d0caae83599349e49bb7ac336ec1a3bc6741ab68d498c87a189796fd5718bbfac1f2583133268666bd66fb879ba7b16bc4df1dd0ea2d74f91e0e717f3bf8cf9d999ee38a03d6945ae9f3fd52dca3c4bc07333f2e7402c73fa89cd3e5b278bc7c28b55c1d998cc8c13f))))))
(br 174
(br 55
(br 127
(pk 8 23 0x5eccc55cd66d5d090365e9101adfc934bacf725829bdfae24512d1e945307f97d23d464f52bacc7d206bf7f2605c5e67c2b966ec734f1a9292d118479dca61dd3e5e2b13e5393060453ca601b8eb84b64e9479f425730be4d069ea8c6ad30dd4897c45af6178064f40db8df1b914d33512a58ffee23eec836f5934af8b36e4a734f4a403016ffe9154ff78df80fe692c9ea3492fa5300c53930acf828fe4f1f57c4f7b1a73ec69a53a04de86a331a7d24528f1d7bf910e7eed348bad3ea33dc3fcd45fb72ef5c47c99d6be94ce3de79019ec734aa4cf69f0d)
(br 122
(br 159
(pk 8 23 0x7b87cbb0b6badd486647f822868fea4b69362a48119527a0b08dfe5b82dba8355f8907a98fe2983c223ff1590ad58788707bddc4a7d63a433bb21afefd0443d2783b8bad7c5286dc5ee425c50e958fdfa81aff7f5b94dba55ebef25195c544fe924f590112e532ad497c273fa043ad73b80e0b0174737cfefd1503c1e6d05f4f21f2444676292dd2baa88d4a60121e6d77b8db433a1bab55c6ebfdc4ca931543c3755d7c2c331482cbe956d40c0b5521cf4be86fdc4f42f1405953e5ef27a2b442af777a45ae8a15290cda6046aebe454f13df71c956ae199946e2595072ae37439fd2416baa569d556a286f703a0f55532f)
(br 183
(pk 9 24 0x17d26ddc92b5dda9159ae20ef2b21c9789a6d389e4bc5a6fa1b036818da391aa0f1488894cee9b73dfbc371782bfb8dcd71f7b23b39d2d07e1aadf5fbea886f738f6d32efdc5753857b34f71fb2779a87237a5ad7379b9511a907ddca1b2b0b17d02d657d3c17aedae16ad1124517d4a8193c0e3541fd60cf550d37954bc9a87bbcab8c25da910cc6a2a05b5fbc2f85a064a06bd8917db121b13eedfa061177d6836afa2327bce9da86adbac86e985e9e17a180d568a93fc883c55496c5895bbac86c2be4bcbeef057b4448de19091d4a7869da9e97eb475d6a1da1a0cbe1d6e75171aa0a96bad5af2435f25178b7dfdd9af448b473bcefaa7b4de682eedf9555c3e6fcdefb85e335fe55ded264f4eb0719c4487d22503c3e489d42c03d254e0e5f27a45d64a24c32f2dfc8e93748d5074958f92a68a72def3bc9207aaf3b00f350e5bf76a4bf7dc356537e5f869da86d110f41e0e5f432231abadbf2dcbc87249207e94553)
(pk 9 23 0x1b86e5f0bfac531b61e52ef45152eea82cf2454aa2253b9cd692aea4e138ae29f75be77d7e7bd13761ca2f67bd929bda1e91023590a6df424bc5f4b8f724a7eb3dfa492a487b485fde8a279a9cd2a371576fbdcdd6315bb17767c9e46e871b5763bbbc16aaa3af0ce96fd0e36944bdde0cd77a22c34f75237ecd20f353a54cdcb4dd62ade1b9af079286d049cbc5217bd99d0d5320fe914fac55de2190cb4677480494ac95dae3b859de45292dba5d6923b9bc54118d5a61ecbea8beb482fb22add54ca4550c86c1c1fe35f23e0890f0721f0790f320adbdcd59129b483c0388a98954f6907f3a437ac5f35488bfde28d9439bcdf3185691498fc8a0ff41e549e5b576139be870898c9e453b54e49cd6906fa2bdbbd245567a425d15ceab97d067c44b642fef3485f4ef0e59924fdd01)))
(br 117
(pk 9 28 0x8692b63bdb7e5162c8a8484e5be6856810b4292d25f9b44e661993dc4a5bf1ffbcbe16951bf3121dca6270ad3ee2708c9cd4329b785528ab261c7b3094d99a0556bb973adf97dd62b0cc594c752b0ad0e3e553daacfc6115ca37b864a452696c3fc61ed249f83fc7f868090c3e930e90d531f555469dc85aa33792f7b89de1fe77e3a0c83012f819c381438a803e61e154b49eab17d2f0c7ee240b3997d3fdee0466e4bd7a49dc493d07bee6cd21b7a1f74168335348bbc53eb6660ef3aff6e1fd84aee252b5b85a8a9f1507f8578125191fa1ff4ed1f8f76e4d15512c28155b890ad8b07f8ee451b8c82bf4de8687bb3ddbf8bbb2af69565a879ed66a1a81097df6eb0c643aab93e87faa33f4ae2ebfaca0effa65959d22a6e5d789be9ee76d177951b9dbc4befe15fbf997b4656d2f8eee2023b47515dcf958b51237639142b193e8ff6e62c298754df7e8fab73f5fc53c464ab3e0e80c390e4377e3adc574ac02e23e8f)
(br 112
(br 157
(pk 8 29 0x93915ee57fb1496d374bca7af717734592f331973a1f20923cb6c896d9307d856dd2e62792de57fb4dd29e88b741127a115ee48ff49aff52dd748c8bb838c476697d3dc9156f6aae33a11adaf655157ba4c116f56e163de468c377b8cc5f5470618caba452f6a30cc8add667bf1aee64feb16c645dd465511058ddd2488cdbf75a98226bc532da230c96088ccd20cdccb6f91bd11f024a65f43edffba8cb6eec3c034a4969173abb74b334f5eeb68cec505a8dd62a6914bddccb3e5bbff)
(pk 9 35 0xb277a0793d56fd25d5fba57fbff02ab96c449fcdf47bc8b254b655dd8b2280dd9cdd70515fb720b0ea158ee370e93414df63615b9fb466fb0641223ecd28d7d29a9c27a5eba8b12e740792b5ce6a36118b47990ac2f1d37dba25c040e0a3fbb4ede42bfb3768680f0ad750553bf43aaab723b8abd9299aeaab4182a9c2b7eadd843a87514c60eaff0e5d9bea315c7e4bb1ca3d90aced1d538e7faba8c5fe9dd06f220fb4777ea8cabb94dfd84b2c60dfdf51e4bdce18caeb828147f0f445359178f8bba3a1a6f93c6e13bf2a1203d8e514bb7d05614198c51bb41bbd63828c92e02b755d4ed73f8fdecf25dd1cfe2a6f82b658b6b856a24be9ef060b3ca9889229bea2970069cd516143dfd5a872ae934914be81ca74e7b1ccf75126305c25f4399fd4e9c2b1ccff64c30e53d58a7e407bb927cfe87a0607e74c2163f951f176b7ba439ee493bde1cdfbb15dc879b9de9cc6eada2487a22deb957762c371f3da3c4783d7ee9a57514dbe81c57743bacd24fb9bba7314dcd2ba29be91e9d912112bad50bc8f2af24f8168e7bb03b3e6fa553c23e8ec28343874dcbb4fbdca628e8f87aea830f80df9c71cc2c0c3))
(br 155
(pk 6 18 0xed07eec15568315879f828f6c3d76a41c7b83c341f151f50ddf90d03ea7b67623ee701fa59980ff87592501dbfba4f00341dd2696664f533e43eae1f87e1f5b61edd55c9e2b)
(br 157
(pk 9 27 0x2aba503165fca666616b58a1f698be7d3b41ccceea0e8577e07c73dc0e3d1b43e501e05917dd99ba41c24e057ed40dc79a1f07fb1c2b22951ef16692ff6665d82c2743bf4df74952ec561f1760e7fff90da4c5e3b890f754788195d5f91526ff97d35ed329f902dd2e61feaa1ef73a7bcd78072a161bbdb4c87f901d14e67d518dfa1e9e8541dfd07bcb3336a90ed83cab4d8aad0939cc06c1de54619aae452694cb3269dada7b4f3bc59a0e3fb89bec709c7c074f51a975817bf0fa7b1c866aaf76fd65d6aba8c6d87db837864f49b33dd8647addc50f41eb28734b4d5aaa3711e5407f2531ed0e7d0ab99541181f07ccc0b00e8ff751ab4479b4f71273dc6605cea83c67716179bb01c287e03d07a8ee20ab7eb01cf2fda2058fe38bbeb039a47d269570b2d9739fa55570595c47f10ee8ab753f1253aca756139a1c67666a3ba960f70f59a6907f8dc7b1baec770e97d57298ac03c3bbf5eea6dcf3541d50d56fe2994f34454d0706d1f59698fe7d6b93c2c87efc4f2991ce0b551dc3fd60afcd769da51b2fe29369e47cb3bf39a8a3b9563)
(pk 8 29 0x6b950551f0c87327b3788f35c7d5665055b90c3f0e15e241f830896e81feb7f2972ca1d6ee248f14951b90eecca830555d2c47b7497a21ffd787fd379f8aa9564164b5d43e732eb456e21eea8f28ee8ca8937f110fbb4e8101c2943e193546eba24a0b63828cec5279bca63e9c5ec331768f4ac8a871f4dd06abadc43d48fb7c876321f08a65137dbb597ea8d5a533d8eea76bd1ed0fbc8f7a28a1d2895c2a3f712aee036183e142ac637524ad34958de0cede750eb7617f2dca223dda3fe27bb7dff1b8d20dbc9563e6664ccccf7e0f9b487856ea45fd3149f41171196ebfe47f8a4dae75263e8ce03d50e52d470f21f59e53cc73b)))))))
(br 62
(br 159
(br 140
(pk 7 22 0x5d8ebd4c13beb14b61bc08045762d755ba1c8a63d16b90c8b6a95994524f37cabb9fc798d4b64f8321dce0f6eaa321cbac0c92eb220ec99cd651fc811d3702bd52a9f75a0a8e5657e8747f49f2982b26aa760b255685714a296830aaa9a93f267b51902b7da43638f9cd3fb16ed6fac74ac0794855b90fa1d9)
(br 217
(pk 9 26 0x2ed2bfd76bf3c18ee40f6a561db5256672881e31702225958e00f5c374acca1d6380f372fcea2cc70ea656bbe52ec84b2b1df9daf49cb51f2d7e600cfd3715c2701e450ebe6f56387ebf1cd374f8a96c3e69fcd5fab5beb5c37e1eff8dacccf351b9a4b4fc1995db0c6f8d5beb1ca603d2b5b915f30eab5456b0e43808e1b1cfa2ee561ac0be65dc3bd58e1f1f4b48717ee82c87875d68dcd3cc3ef576a88045702e562ad1a09b8a4a8fc350debeaae77a8fc2b0cbb3717dec863e4aff5027680ffc353cd0ec77cc645a3f20e57be9ff4af1643408892a9b8debd6e435f510debff4863e7ee2edb0ffd2d09dbe9f38aef522adcdc9be810ac30faea016390f8712e2e0f0fd94922aaa8792804061d5d9baebcb6012fb16453cc3a2ba8977bea56c7291f44f6f93d1f3f61ca6089921d2f8fd06b495b297d1c79addda2d3e71fa8874270af021f5a90c5ae99a8e9f40804be6a3be96a820243178a8b56a178ec38df88bb0b5bad5c47d6e86fdac72045648665dbb4d4edad29aeab9c8a714a9587486e3450e97)
(br 239
(pk 9 23 0x91151e7da0b1cb741afd7cf9d6a62fa517e354636a1e059c6ddba032dcc74b822fa1e821f6994d3eccc9ef628e2d1b96ab6aeb0216e38b697924fbcd0662d7c79f105feea484bf60d684b76c1bdc794d4312811687c3587293e97703222d21ea4b69a8f79d7fe43190b3170616f10e9fd4af16f3239c3eaf9247c2f255b0bca83aa66b7524aee4fb89e6831a845fd81168dc3e41c30b48d2a1f71667337b4b698b2f019ff17a49e61f0df8b1edc0ce750d644ed9f7487e8e7a35cf9c250ec58d330752e1a89ea7e1f1907f89c6d43f516f96a6e1fcad6e5a9e62d1bf443e40c3ed0170dda7d3896b3aa8a938d50ecad27fed49430097d02c732b5c3e875b8fc64a2d8b03fda2f2982d0ed4962043a941d92ef487e9881933e62fa46fa0fb4532d2d657fa1fa1b4d3ead25ee8d77985e3aa20b1fcb50f897687151f80600d7d446a3ea5eff)
(pk 9 26 0x1c56e225449be6fb6a3fd1dcd7e551aaaeb66eca25773a6564f859da6495eb9657c6e228752b7115dd755129fd28ee9dab2373e76fa76bf9687cdd5bc385e2efb67dd6e21f2f82dba2d6ba894c6a3ec3218dd757a94dee5f0f9bea23516e385a1bbdca6514a43da6485a370b21f3b0b5552ca2b61497a5c492d7f28af816292de21b5d6f30bd19a79a89f29a2d547d28f99ba58b816babf1b4b6ba50dba971e7d683c167f712fcfd685a5279914fc92fd43a563e97dc6091a59b70af1018a34b3760addd65b951a45b26419121a290c7d3e3e8167b1f58edd00ab4a69f2fa8d99fb8c80325f166badde63cdff5aa1cfe4fdda12ad518b5c5cd0ea1fe8033ce885fc59760f476dcb6dd2133e5bc3cfda3193507e6fbffd61f0ea3b1b8ceaff699720b6e9296c5b53468da2d0de8d0fed83))))
(br 181
(pk 9 30 0x3cc55027b4ac5a3722d451e69479db8f31bdabf415018dc0697dbae29f7f1bca3b8e2c5b44454d0aebaae728da96afe38c3bb1fd1ce715161b914b4a390f2d69639c61c813f9e73e76fe96a79807ae2ec4bdcfba825da288bae41799033e4086fc5ea9f4a5a9028bfa21fba924a5282c77f46687f2d4dad27ca3c08ab88573f34a0925e6024ac7ceb9f9d4a8daff93d99bad46155f749da2bc5e6879342fb7059c5ec01d127e096aa3ee8f9c62e8f028a28ef305a895aa7dc4dec75bb5d2b69075446ea252b5bfe84bb72a29f5db1c9ab77f3892e4f6ea4a0a9256452d924fe87bcdd8ff0c9a1bdba8902eb96887ba9f6ba4ad61cd74ad023ec64685a8d4327a29496c1f4ee55c482dbaf9bf390e1c013c4175dd1f4beeb15868afcee26e40246df721dbc2add019247c799bb1c0200c6e79a7caa547b3a5ab51bbda1e5f0b7749a017f11457293f87c02820b6ba5a72ece92fa513cbef35143d4612fec0a4c633e9ec8d27bacf6ad5d5da5b49a8d9994d0f05f1007ba0af169055e6a42501c38be7f00c9ea343dba4accfc8fe3e43894abc866450f9bc033f6ff830d)
(br 93
(pk 8 23 0x1db46487d2b1d3fd22829f3524c312bcc7f522d2a9deaf9e682031d756da758020383c539e7264c4a6d0d45f934f2a9d67f018585a75c1e4a798da410182f88c7999d0f12867eb41008da19917c8f283c7ed73f8f8929fe7f411f8f93da6335b44bf73ae7c633dd2c95ff2fbca0a8ea8157f9a6fee2877e9c75c031dc45b53b52897ee3f2ff936e0fa04fe559892fab9deeb5711a7d25447f0f3bd25928581683eb4bc411f3a4d4f32d43e955ae226af9af07cfc86f92080c5a29ddaf7552759f19d5a5f649bc7e01b8bc97d078db0f13d0f92bfca422ed2d1f8bfdbd47f97c2b12d060f34eda4a2fbcc4b445f43c0643e7a2f94e3daa43d26b45287a4b4fdca79f2f1fc37afe4127cac555434a524876a9e8f8fe671fc0f250de6e7e65510b7b)
(br 214
(br 71
(pk 7 20 0x17c88daa37fc8aab45492955e63de06493c01f21b4445febe0300624e2e4951a330bf3337487267c6a1fc2dba6bc95128cd5760dc76dcc7198656a53c0a195ca73fa48086e2b926b58cc737b8cfc1)
(br 121
(pk 6 22 0x5541e6f85afe556e692598c41e6a164505abe324d5b847cab45fa31b45e5f51a159f16eff048353adcb64b4a3cc3810bf0d01)
(pk 9 27 0xb41e9abf8ed4bdd89ebf86a5aad039c9f2fbce18eb7f0124b6e9da94ca15fd2ba49d5a4b0ac277cc95aee25f6ebf4b378912e89a69c0b81249cc85a617f1bdb85ad738bfeaee5da044a6a0090f50ecd28a597d1976a8dabbda854164a86ab441f0da4a25ab7c2af3168ae157f6e8b618915d0d354125f546b90fe540337d02bb1689e2af3194d549c967fd2b75467727527579aea0aad289fc9e2d493cd3aab46e825ff12d7d6e9a546c61ba7c55762d0e83b91fcbe5ac1e4affa092cab1c379f6231e50d88d458ebb28fad026a3fd68962d3cd6d5683af592bfe5b2fa82a32449e6add5c8f3569999a3f9bc6a5f147798d4148a01c580331faedc6d2896c032937adfb44a9add0a93d01a05d64a1640806be954a4b348242cbe9348a5a1470f74a7b55b96d7f37bfe6fa7a01948d9d0b2fa2d93ee7916ea8b653a92f85be5ae2090b69950adce05aa98f8cd1e6922b126cdad28a4afa3fdb844d1a090cf25ab5075e66e5149450032257382c8ae25f28a91fcb4027bf941dd1e6922d3757c6649008abc97d067c2a5f5ce198ce392290785ab5e437dd2da8c0cd16095a0b92014f2f)))
(br 108
(pk 0 0 0x0)
(br 71
(pk 9 29 0x5f78ba5461bc138e66714a37d8c3f4b00b5c2f0052bcc0dc2d6f05ee912fa9ea8da6dd0895be5263ea1f0617bcba52215a1a114155498369bc3d7385e5f41b720b486ec617a1eb897c402032341780c83ba9526331145ea73f87a8355666a34f1fc334452830ce2df3e43d564906a34902e1e019a89733369251f554a7371e66a5385a7c03027b9bb5a92d31dd2b2e7219b8ae16fd6b93c825685aab49a60b3500d22b19e65a7cc3e5b50e98dbe326f21a290f89c402b751cfc0bae0c4a8e5605aad3814ce2563f33817cea9d0dfc87a490c07842f85aa875e2bada82c5318bc87aac1e2947f80494e96452d1f10f86012be1e85849cd263239d06e24b02e88fa516aa0f7cb3311b9982e7d462fa53a53c51dd821bc086e8141a9dae4fd19231a349ef31fc7abca9d44a4ee9badc77553cdae05a7a8a09684f292d1fa0649b5409245e0362b3314a7fdc8469600e1e258fcc22b4a43168fc5e01f23e0f83f6ad707c0401257f21e674e9ccc97066092dd2a349bdf8bc8066b3b9)
(pk 7 16 0x29d99d51b90ff7059479249523cd079691a2d3685bba4143058b6044a250b019e5553c4f87cfcd75579a1a8a9c52165bc14921e0327dee2d1bee97e9a0f34a764b5ce1d5da1a1aaa79a7c2d0b21e5294027d)))))))
(br 69
(br 127
(br 159
(pk 7 24 0xa3a563aa4e712ba0dbeaac6998041df99b91dc3724475062b84e3bbe615a760175f6b1637d14fd0addac5a56ca3afb40f0bd7615aacd2ad29a7cf645f53899006aa7ef149349f9045e1597dc42f7b2d6396eaa40c6a8c8ded235a482935a0adbf129902457b1ecb6c88327db9150d597e737255ed179d7241f6ab16532dd7)
(pk 9 28 0x18b4b2d735cfa4551957acb3e4531a5f48192c64f412cbd9cc86a54b98c3aaeac732828077c4caae1d0068aafc77066dc84cd2d845bea1f51b6f02eb49a097c5affa8dc5da95b1c5722a9d3ec253eb9ae7d2f31dae837a8fc5ab9c9646cf8fa3b8ab0add77fa3d79a7b498b4d4630664126eaa9f20e1aa624bdb785df34cbe637364836e5f17d4d050e9067e666e92ecaa8d05845eb70ef10de04b23f5bfe9656e6b8acbeb9ac20192d5a2243afd1334084f669aeb25f4ee56b4cd706c772597d17914b4936fe242a2d2284de69f4e680ce6f121aa6066a726499cd1a5f234fa792d29d92a93aa9357f0a6b7199ed54557f0bcfa6e1f6ae1f5a41fe356f96e01baa01baa031dcb7fd2de345773492f9a1504cd8e492bb4e615deff5b8fe7734ab4530d2356e4a037ad905a0dd9a0faaa5f476ccd469f00c951afe735bf08fc7f5b8c71a8a7fcdebfd07b0a8c5e1fe7bf73a4eb1553c348a3b8561d1be7d3db3318cbc7e825301))
(br 157
(br 159
(pk 8 28 0x1ce7a116bb8d30973a86cc735569e535e8197253223099833d7d31b452be551af5a765d94c063982d2cad058fae25322bd43e6faae4b438ac4b1ac1926082fbb059bee2b9cd235dd248065f14eaa08fa36b7441bb37a55eff1a9a481e215858821706f656926a857ac56c9532920c065ee5d6167eb7c2fe21ce4806fe00e762936956085e827d1482f74bab1c92fe6b0f006535b)
(pk 9 28 0x39a3319921b8896dff925205369264d07935d2a6748477453914ecad10497d5104e6643c5e019efdc53c5104a3c287bf9a95f9fcfa4b0bdee51a992d04ccea8d7ac276d341fee018be52b77b1ee0bf80d6e94c2c17d7ec55db335682d54b2592e42d22224826a1a8cc83d147b41fee3da0b74b6d3374da19915e4bfcd02fbd047adfe7502da4f235398edc2111f5d65b1aa09040d5d7ba40317d350f5bbf92ca85729b331aaa90f730587f8635382979543fc2f3e8d4544b0b2c94dcc0e72c9dc01957c2d77aaee56ec74f5061d406be64d7f1e54b48e683d54b6f71f49669110660066b04be41e6f4312aa0b177412f06664878ff540b535b5465b3992c44819cc3af07fbe635457b1f092337fd061e5b1b5a64921e164eb5a19bdc879f419a4ba46d7b82f164b7b03e17dea7605b4e0f1e4d7aa96c032feb66628c2f74ccda57d))
(br 172
(pk 9 28 0x1d449bb9bb76934570194cf76e4abc4539d8a9063e269abf829943dddfe803e24372f2fe03cf695b89a6c83ae2c05959dc0a2b02db83fcbfcfe9f1f5ee69155d8d4e60ff46c3895aaefe4b94dfa0346e6505349f3ab62c2b2583fd6e05419fc1ff0e8a79115541692520180337bb90555c52368ee4d05a0abf0ff21f0e55816f63e3d8adf25eef5554c7b3c9fd4c1fe9d6cd11555a45448a083e65ec03439a8ad452b557f3675c058332f43a0f2792a08d407ba1e57155c973f9be732f75bb422911f4ad257b419e4a4be03279e7330d3da5487a990f3507cde917fca7040400d572280335d714b725db7d3b2589fc415faa1d8eb01bf8e30f65033350ebddebfe0b372451b53b25f6897746e45fe2876f71baeccb6e389ab4831279648493bf692c2737c6e71ba8f82f27dbd2532bf61dbb47d4ecbeaaffb887ec9aeb35a8f)
(br 122
(pk 8 22 0x6a55fca0427713b4dcca87538da3fb795676438ac2b92aca585e258f8d487fb93c0441f1258965e1587d1e43c53224b15178064c87557b92acbc9754b31a9ff429c1896569a251a894b7f76e97d41e1337b2e7bb9244892dcd4e2f9d5c83d3439fd7f1dcf74997cca6f98d078d4fe02196bc39643fcb9e04fd37abee198aa0a4c3af12d7da6d72c858bf8a5e7bcec326a55c2bfec1e55b690d191ca453cb6bf456351e57edf76259490f56934def669128fb5cad4f12c9ebe41e271ee4487950a5da83de5293cbe6ac535d8c02159324fac5251c3aa08cdf30ebca0f5398c02494f3f9247cef5bc6447ee8b9494994a1fda23ca87fadf72f45)
(pk 8 42 0x13e25ab9268c3aa042b25d1dc3a1e1d1b4a47747aee507bb4730d49ed94355a17a947a0f2a7b07f9be4d05035e23758e751ee66f48a6ba511fdeb1e49ecf76b92c8a7b05bfc1fe83cdcfe88f8311e353dc113ac3abf5dc995066fa0bf49a0a83c1fe7b5b13d7c037cdd87c47d9a6f53b08deb340443808023ed7e235db912c0a565f3890eaea1d5f34aca4449b963fe9bee2651b82b09bd4e3780f340ebc4f3547a4492f65f4ec9df10d78eb75e075351b45e9273730e710126a9cde0a008f88f11236cb0bf9e5ee5b4ee57724badd84df1ddcd37824ef67f5f432c653)))))
(br 76
(br 159
(br 122
(pk 7 22 0x3b19833ef75b4dee27f48a66a05b483d7a58efe226691dd3bde61f045d66902d3c3e1d25d50661f1b4f3089146ad31c96f9d01dbaefb69bd3f507b88bd485e5f03c3cef77a87a11804962f1b4f32a4682e49079dfd60b32a8875661a01ee21787c6a3aeb34bbcca7b075d7067ca7cf5c5f8462f9d616ef86a122a8441dde36a49772129249aa542a2ee1187c3)
(pk 9 28 0xb687d963a1ae7715abf4fea20fa28a6df2ac3a3448dfe0b5537a5ff7526bd187b1d1de3ea53e295b2f07d8f06e90b53e83ccce36e35c7d73adc8a9eeb07787950a85a73758a82dbbee9f4939be810cd6ea3760087f03c03e18caecc5afbf7bd4643fac24e7799d3e50ee0b40aac24ebaaedd7da6e97ff6e66714739067ff331d1773e2f85a78bb91b70042b0767c9eccfa4bfc5aeb1997f953ac54d79f3e6b6667c419dd4ed7f7fce2967fdec1f0101ca45aba82c2713375aad766bc3d2f8d7cfc3c878adb9f9a8a599bac3f0d04f32ada86a2ad2a1a92fbcfca61587f3e15e9518553f7f856044b2f03b29435e776f9b1dee453e7091121d56804f9c575b9ff2ecd79173a6f8571e190cbc025d8ea330e3170cd443c3b51f384f466bcbb51e2856894725d5f9f3ab557b4bb1548fe8a3dd9649e7ceba877f43177744892cc389ea335639da972b4b65d77d01bbb76c38118f0cc7871f0a6acf2b7d0ab7c4f03dfa4b854bd5a7e5546bade676a18d4a686cf66bd443d790dbefd554ecf356a1a3f7f02c2ae96bb9999c3b2edbe17ad8565dbf55611526ba989efb8461e0ea8763aac069efecebf96c9))
(br 181
(pk 8 24 0x1ba965e7996ba4d2aa8d2785b998b71d2dcfc735f2ffd70fd99f796c6e634a9c45edd5ce2da239c3c4543d49aea216169147e77bce762ae16d73f93cdcad4f3510761ae517c4024526a560b43cfca67cf2522f148589df6adba47f87a1a3e2dfc90f2d21fbab5871e62f03b7ba7c3ebfe044ba773edd0bd2c9e5305854e71a6ec3e1bd49f7b0ad115fc38b3a5404a729bf3abf51de47e5222fba440d91ceb77990eb5378c9ed6e79bb47f5721de4d263d72b544d287738879ce18f957869ae3ce07f42a37c6805f30531a1a5356a76798fdfc0ad9b0ca6e935c2cfeccc87eeaa96c90ef198bea65ee9550079bd5cef317f583375a790fe747f5ab4d25d2528d569bd1dc5753aa95bee167ba1d940f53d7fada6f4935e4b1782d0f3bd8d2a03)
(br 108
(pk 0 0 0x0)
(br 93
(pk 8 29 0x7bdc66ffa5811b72d56a88fc01e6d0896c6f168bc66e97bbfe83c3ea7768389a2f74a9d8e7768d53c4bccd3e08806c737a4b3cd07ab6a8038685a0746bfe4d1aba50def13e8c03f78461e244bd0f735380f071ec7ab343d7b14b3a9d92d3fda6aa6f46a08f6a45ee7300f43b79e4e635e9244f673ef4911cdfe7cef4234674a7de625e6639a454ecccbe48d70ac158f92c5a27d380d4646c9329cd442c925b71177399ec96ff8daef56a0f27e1e0f42cf317a9)
(pk 9 30 0x3537a9cbe399deda8f86bae16ee9dec762ab5755d9be8d74a8d9987a35278bfc924042d29ffe73177491797c07111c92e36a92185dcd4975390f5e7c02c7cb56ac63bd480fe53e275ef666ff9aa341f01239c973c8897cf29217f78db57148d572fe0b4d4668803fbcd2ef5ea73a3e3939daafb9512d849dd235790da11071770454816de8be5e92650185ced2031690cdd6925a974bbc96b6844721385b8e0e568938166a3eb3349518bf3b1a53c0b2f7b10fddf70d4d2ccc034975bdea8722f7bf7a8d0b4878daad48a35de032917bac24e397b9a60f10fe9731ba355b56eaa135ec7d078bc1ceff74687fd61f8d4750d1ec5e0317ca43ead51a35eeebb9cc58bca5469e03c939f90bc79070fae762a05c47d568f20e5a2297bd83ebdf49df0d398d4e917c97ba8dd633037bfc951f8cd7e92e08a939a0f2da7b666735fe83c5e0b291aa1edd3f0d4ee0f9b40ff912eb6dc83ebe06726067eee424f97fc722eeb9c22911f599c181d8da1d00d5759a3527a04ffb9948bcbef3)))))
(br 127
(pk 7 22 0x16e4f55419540652ffb9d2fa1e8a5de82824edb9cd2413513e1a77f4a3423c0f2a80d04bfedcb27e01e735c90d5f7ac833e3fa7d344b368112ac3628c84cff5ae01478976686553640311f042ff200ce97ccde83dd76e829e77d6888ce68366bdb899bbd027d0a4c503c9681e6e12c9ae8f9f2a30b9a0652ffa0d467b749d2a3825680cbe9d2a67bcfc9)
(br 157
(pk 8 20 0x1de4ea9d41ddf3a85ab4a682fef6039d26e11ef403ceaf9411ff0f072997d46aa7cbee02c7ca67caad2f8231497c0e4f5624167d2093da4bb058999d32564b677c3c7fd741731d67f2bf1ef903a0904ee799d9a4829e2680c6621e033ad2ca60f0ffc4bd4827d5cd24d96293c8616fb951286d6e6e4eb24e2abd693b7c0727abf39b487fab9dd0fba1cdfcbe83d46ef3a42d05d64f4ff35003e6b09482d07a097dd22bba1eb71af8e73585fced32ef35eecef697cebf2a51d0cdf7159056ed7ca4aff44b433707f1c1d5fca4ed787157df52b3742b87423293f55fa590f7521c4e3f9af7586193b8820edd77ba58a721a976960bf9c2425b9b1d24a55f977f7263bd873abc190dbe591bf8e0785ed77fc9ef94398fdd5c7168f)
(br 121
(pk 5 13 0x1ae6a2a52fe32e2502872587c73b2012fa63)
(br 172
(pk 8 25 0x6987aaafabb1b6d406a445e134b5b743c1c163bab4abaef6655918b5f731ccd25401a09a8e65f198b56f87d24f95543d79954c7b2b41c042f277e5af0d7bc077b8c8d4167ce59e2408c775694c033e3cb7d66346fa1e350d7b503e08041152654f8ac1e00d6f791bf6e4b0dcb8d9e253e35dd086037b0fa0f1334891a0697dd6ab9d77725332828173e6ef9006fb94d14de6484d53353b5cc5f00957f0a86f95529f3726bd3b21e823e41c51b5d65da58546bde4ffb83e829d4225e62ee90fc58df553db141f5b923ebd07a097d77a12161517c3cfaf5b3178a2917ee8b67b17c90180b2b5a5d80682d7075d6c577db8667f008da8786b3ebe8f)
(br 187
(pk 8 25 0x1540e4f0ea36862436af874ca9f2081e7787d0f614693d3ea556f70bf05bc9731c479aab53e36aff810be815aacb5cde1f0ea03dfe4367fc17b1efb419bdc7a23c56a3ea9520bbc9d775eeb2c29605705dfe49d4bc40d96baa92eb5293b7ca66fa4696caa44f9dd8545e73873e69e8df86fbb160bcaeba3c81006a3e1ff4afcbee107d6b0639b78812dc392e8337ee88f3dde4750fbfc902c22748be01ea483c451e811f28faea43b781ebbd5f198390f17fdcda279a8b9c0f1a9f2c883da3cdca5227cab9c6a1f4341d5bcc47044feb3dd941e8fe4b966d5028792d7754331b53d37bca0952049715ad00f2482dda4183d8b792ac215812123e40b29782fa394d3fd5a75afbde03)
(pk 8 26 0x19a7492b55c1488da01ea40641b710406c78790f416520cf89ec7593f9500f0ad5922c937e6368290d00eae2fe386a19ab353fee4365e11e6a4b82b740d9ef069603bb49e2d4fe0e0cd4935178080326bf50eb2b70d64f908faae61dce4372f543a083fd0683cdf735bb75df27de7c164baae7dcb7c91731dce756cb5ed3286565ae872a498243d6a0f4193fde8f11eef5f0d425e481e18932a0f3794b5dec7be27ebb49a5592c2fe37d8c5b9a8aaca1daeeff26eaab9a6f0cbdafa05655f71a82d1e599272aefd0beca1d24e4bb891dc333281a43dbe19dd2cb1907f1377cbb4f2b247995fc928780907a68f71e98dc4acbb455bade03bb))))))))))
(br 181
(br 62
(br 140
(pk 8 26 0xaa1e55320a553286e1609d7e482a42a19790fc151a7815d7266fac5fd89e3a49206b54ec2f762d26b375e660a80c159e9482aa6f719fd5a834bd617b94807ba00c143a25c59959993d344f666be00c94befb6ea8d9982f11f5bd2f5a767aafbfe932d9ecaba655112ac33dcdc5fa245518bf1afb12bc8c844298f5a25922a85792f8ac11ffdf48a8d05568e8eb5f19054f2449ea600d021db9de65ab8d4e417f19316ebe23f9536f5c863e7597c3e2a5282948f0b)
(br 151
(pk 9 36 0x3dfdd946f76c286ed6665b62c0becf656c68f34faa45299db3e3cdbc943d92f6becd32f5ce4f8068ea76d9af00c9f240883af27e1b62bfe4fb79577a9d94df6972fa1b0b8e785f018beb9c6e5df12f74a7d47ba27b74a2cbd67914553e9304e686501d3d9837813897ced159f53bedba2ee48ddb68a5304c2a03374bd2b4bacc79aed94e30465ba905240328b5194d73915f6c25f62e19da6d102f3495cfd696179555af3f219e55e26f629504c9294be974ac6eb36132976c286453f9bd1a4bc62ff966636beca385f01f125cde5e31bd4bd229fcde8469f67c106501a2a7d0ce37671691bee8e9c401c08974ef2c2ed5ce9f298ddd649870f1bdba2dc9520eb9f41798be05c6451b50f27ae74ac97255994a1d9edd0a4902f63924a86fd1b5d6e30282ba9fde4a71c0bd1a0981d866ccdff6e807024a84ba46d4ba458a57eb6fd5197c9e5d78840914335abd64b6cbe01a5dc4aa1e62facdd82b33f94a3ce243d4a492ef2824b55a276a4b8c7c33d864f350f4760a49eb4d)
(br 173
(pk 8 20 0xf70f96ee5da0328b1522b6dae38e08065168775ad5b70c01d9a48547faa9f31d2b74be7b27c945725b163697ac7813778893cf521feba5d247eccfb4bec5b8b8ccf84a058e8d43d05b923b4fbad34c737003e23e21201a073cca3f71325d404dfc2c6e611f712d18c75b19d22f4b86365abda31af8dee3c67192fff005c6ea31c12a8b43a2a9f37006e37f3a4bd3212f68a8fc6eeb416baeac22d92f3)
(br 195
(pk 9 35 0x5eefbcd4c4bad041687e2dd22a480f1026d4dcbeccc3214134338c14b43a73595dabab6c1bdda1e2f775b6473947163e70348a715d573a4a8e3a49099c618173ce2ca07f8fb4c59e61bb881a864739c7b4ed1dfca19716ed0541f21daf32ba1edb4105b8cb604e2b53f2aec746e4fc90dcc87d0e65678651407b6d0dbc0571a08abcc02db438dc3e65a4e1d2aa0acf492b85e6479d27816da1d0ffd38ad5c66f00cf30cb2eb8473b8c8a876d996e8dd99aea09a1b3dda1d0fcaca397a9f43be6ba826b34138c352757e522d01e457e82a9541262325ad49e5203c8af3e3102f343ed38ebb3d2b1c605faed4ad9e2d3736c7d2612436edbb1c3a53fda374acaa2bc49f6f0aa92ed3d5af343b3c2f7193ed46d6d99fba3cd7c17aed5ae979b897d9edd1b49e95c243ce7e340a79eb806b8d09154fb74d2160980add9f1bb893d8b514ae1924dedb178297d0ed771679af6094af330df271d6e9724a69c401f1934ca92db67801b2cad0c6e2bbcaec5ac77f)
(pk 9 32 0xa2f2454914cbd7a94b6c540afef34f9c4dc93ae5bc3333ff80d147c5af96ee23a5147a56c705e6ef279875c5ea24a36058b1bf6949fce2c5dba564962f1cab452e051f38ee845c58069b87c45a56c20199003c29a13c7cbe92a2f73cd8e3fdb9e4cb6c1f4d6e82ced47969ba2bb6c06aea5225ed4fed700ccadf4de12e7ed75a9e625e0585147f43eb2049f79dce408973f5e85f7994879c0909c59fd4573a7dc5ba9743acd9ed74793e4be385f6f4d1fc8ef896857e8b0d0ef24f7582d24edddfa4b97abb67b1c94ca52a2e27f28b6b8057385289159e67b79251e67968fcf37133d3402647e8a640600fd43fbab161d006ca7351ce0b3dc16be15dd459b7ae4b0070688aa2c5bb43a6f3705348193701f10fdb67f527126f871fdc619c4037943dce192d3ade64901212dd43bb51e62f1c924b3ccde333e7692e29ad5144bee80d239cd2848c8320b01829e66ef532832ed9287a897d1e4335e45799f0f3e25a432f534ccc5e9203028cdad0be01d1d0e9f7e9140b2d511978c0295b3ccf6f213cd288e9c5fc150c0ae2f363bcc1)))))
(br 69
(br 127
(pk 9 33 0x3e6c653150a8b938a0588c818d63004d39cc9433d63bb0d51294dbc1bd5f50c8932bc6a317a7cdc97cdfae2573f9e150ac0af43accb8d6d2fa0a8da7546e5581613996b6cad539d6ab948bd8c632a0a3db78a65ac225dd9f7ae3718c5576c355ea294f1d3031bed1024b928abf5e7f68dc151b6119452a88b85c576fe4faa9ec3a0193d46823697c64812f478960af6a3dc682ffb5c2b4ead27957332f9f946ad1ba9c88d567d262226606ca5ff0639f62e048ae9036e351ae755fac4ba56b8033f6d93c01a99b64af629fd9aee625d02d712e22552216e04818d399edb6c2abb5fc86e2f604ab3f15292d102478feae08287b13cbeae697ba7c55f9cd72b85a8f468c6de31c08de6e6b8bcfc630a31e794f84cc92348d3edd725c42a935753e2d0415871c4ac72f8aa560ac2655ce37348033f389685716eb814ee6f11a7e8a32c0b8edc40c176b16937baac8201f5902e648d1902b65262d575f12605d61401ebe01b5d9ec27b2d91ce531b94947f7c44ab73e90502731d38bdcbe7f638c70247a9cde5b41279771b2b0d)
(br 157
(pk 9 29 0x2bfbb328accdc60b290a785fcabfb8262aeffda538e8ff560ff270aec455eed862d5d05b64b732a1ff124afd4f674654f9e22dce7b9cf88f26576c601a2db4f091f4be33af2bb7137052ae6138dfe7a425d72b27a962989d04876a5ae29b197721487b0a12d7aa05bca3fd38c35729cc7564d0eb3c7e0a099dc7f0502f939b16db7feea2bf2f05a0b6cf254fa3e34c7c65c6db4ad4e2a36b4887c91b59e9da8ce61fc1a52ccd05c5e41774e6b0b5f1d0200d0ed8b5ce63268abb4e69b8bdc20a816e8fdc66935d16dc55b7575ad0be7a1d15aab765b6baea0b3e5299806db43bab902d205f11b4fe3d9dddc739a24d5dcd59994add2cf2f8fc2ffce41b5f8fa2f7742f0b291b5750bcf9f1c0ba39476939a3a6e84cdd75f1c5924ad3f1b914550edb6abf688765e3e8f)
(br 122
(pk 9 25 0x4ed25282d57657ab89ecc7ba250f93d2417dea1b07fc88dd382f3d1a2ae5e17c6f089a6579717f235e4a8fe6e29eac8d1785f0f6ef101edc81d013f96d2e436dc3dd582fb7e295a3c4fd730991debae764f01a82afc027b178ab5c6e636de719e6b48d25a72ae9655a3d6e79d71347cfc6f0dd0f6badcca569fd5d8a4b3ade63487d3a042f5683fe4c85b97d5d0d4789f1b3ad6e9721e7b4d6e9e7dc8d2a12e1ef243c7c36c68f6fe25a9a1add38eddaead4a8a409fa3f4798dc63f85a3b3b4fe973ad34b9cbd4a0598f8897f20be364d452aa3b2529796fbba23637b6737090d321546aa9291fae134fc7197d6b3d6d734c6e2c28dd5c86a04aad026e1b9abbe6ed476c5995c63726b0ae71dc8a6325d036e256997c9e822f7589e556e3705b6dbcad20a523d3d40845664bbad0d2f8657a76956b9bdd2d301bb)
(pk 8 30 0x12f022ac263a3d751dc4b9225721d025febd2aca855ff31e345eed3743d227dcbda3c5d7d5ad9c4f9317fac26f204558eec409bf19847c493c0aee48d9331d39765b39b849737b8dfccf8151cb6fd23d22e317aebc6e52fb4114d3c6db61d1dd7529dfd0f0fb0a28aac75cebaaaca663719fd57e6b6ce64a0b43de5bea3b75a9c3e9a37926a3e7bb49a1f1170eb9ae1f0a21a2aeb51b0edb1b86ef58167dd89ff30f9bcd221eed8dc60ac2876a73223edc27eb9e4027b41acf4ec16aaddad38a3c71b78223355767c902696493b5e9cad370052566f71b92db91269f8c76f94159a4914ccde4a97c226e4a74d7f1251a4d32b8c8a32c59520916ba87f01f29dc3b3c8d262eaee3876bfca48a959574d3fe65c5ae7f1f3f))))
(br 76
(br 112
(pk 9 27 0x28e1f012a2df509435cf565b6bb7737b8cfeb727ce6b9c81861f679fd458efd21aec167f6bb1d4573da94852ae9cb707e04b62dc24387cfc0b39ffc3f3dcb509379e708331f33c29d67355424079e6bb0ead50f17b3c5adb5b0fedc535541a032ac8d3f67ffc0acf46dff39aafa6ae04cabd722748bc5255e1db7765de1205bcd25a9e68a0a1f1cca584e34258b6e9782969573e70587e7c2901aa8287de7e617bff46b8d0ecde9f5ce0182d118bab87df33f28d22bb7e82d57cf320c73e159edb1687d8b33dec0db5c11524f8eadc6bb852959af72b716a440da98de5dcb6194d7fcadfbccc27a658a4f731770cd99acc22e9792af3e0b3e609a360b8d30f69847487e381346eaadcb65637b60d3cdaee0121ea1b2fa1ce37a4ffa8f91ef8b661921cabe7c6899b5dc88cd1667f5876f5e2e067c55cabf9022729fec691540bfedd4f41b11ab32a0ec09879adb1a47f87afaf46dba4f3f8a84f3e2236d9ee6a60cf91145ecfc09fdec9f7581466aaa23f5b0b6c6950508b75f79981316e7c4cdba9eb332f3332da93ebc2a137d9af207fe2f0b0adb80bcf1facc331794c0697)
(br 127
(pk 7 26 0x3fed354fff7a8a9d5a735b51b2a6f12fda55e307a03666a3469494df67916e058e6f9f0516ce92a02f6aa9a40dc0b6c5aff8063e8ccd97bd467fd7c8de393ede2facc963be34076e2f90eedd3c40f68faf57bacd8e3f5392dcfac37852fa1155779a522657bbc9ed856e5b0e94ca4ef01c34435bcc8da5ba7ca465068061e93c4f5f2f)
(br 157
(pk 7 18 0x3bd0ed3d4ac45d5c5eab5f0cdda2a7ea21ff5ab4c59ef5755b5d84fe2b8e55dbea698c8661297f28eea012d77590f1c536ef1a71d78e348febfc6dc2f1fe6677b3339a0d59badaee2cf6e80f63851842a1e5eb7748b16012e30241a18eac8f4f4bc3340b3312fa48368de4a34d555999)
(pk 9 29 0x25c648f6385e7e38d5c9a28afefa719f5ce56a29c56eca3723afb18b2ab9d572f8da016eb1dd297610fccb6fc8286d43cab0b0ff3335fac547cd79f6fa732997a1f15278fa32aba34be667ba7e6f46d4e9eba50d0c6be1609e7855dea8cd4fb0f9008cb75753fa761faf4c68d82ae73791ce451bf3ce28f2e7db5381e17dd652b737a1ea7719f82d99e5dafb29aeae33ccfb743e8799566330e813741187ae74096dd2f6245ddff0f92e176f623c3dc1a6e43af35efeb51b6ae16f727543f75de92c6fa271b9c47bbd2da26aba9c7d1b5f488f741abee29ebbc8359522535d54bc8664504405849dbabe68b2d93c23be906c3cf9fdab53d48976478bfba1f46dde6bc8a1fdbb4ce24f538447a5bf956aea619ed5c834a6ef48a053d3217d029edb8ccefed2f0814bd5778bd3d1770cc64a8aa56cc08c6aae4b056ad6b5d1323d6e2ffb88f0b5989e6bc965e6b8f89e8bd603))))
(br 157
(pk 8 24 0x835ba532335de2b8b1bbd4f94dd19934b62126e9976a3c9a495d8bdba2abae2c161e257dafe31755e6c21fdcdc7348ffc6dc3fddbd7c895bff183787bb585e4ffb6051fd8fc6192b4255671a784fab3727bc4e3ae4d36cc89e8f3cb1cea44f693b428f8f343d765eaea84bb46e1d2d829fc9ab7630d28f4f4f78798b8762f5e6516192a23c33766eb7718e25b1b875465379bb56ec6c24d0581)
(br 127
(pk 8 26 0x3a56e8690d2af19575c33293acb6f7b72cfc9bcab1b2a55a3768e64f0a9f67a151f47fde0c9529599bde5f6198dcf6ef019e4e637281aa01b6c332f5daf911acddaab9a5de3f2faa313359ac73db5d6d41a32c73cea3ed3e0902b36dbc8667341435d25b5307e32d508a05e4ab80fac3ab36dba50694c7d291bc696e6d4f8fbf22a6f7b8296d9e4162cab8d759d2e639a7a54e317b3d46ad4123e7d2302b71fc9)
(br 122
(pk 8 23 0x166e22d02e30d0d92de48da0586ec5ff713c7c52ef0fe78b7d6179514d1b240b0fa688186f22a37c6cfeca37eb97618deed454ddf2f50f9913ecc1f0eaae373d8c84d31dddaa49cca863bb5cff548d235ecfe4b796ebbcdd32d72d8669709741817596c36c6954bc815f29aff2061a6577acdaeab924ca3c2f15b57dd2782d24b523eac37848169a23ca9540ce1d92e547a016b90f1f3f)
(pk 9 27 0x2ad06abedff1b58a769794c87ad26907bcfc142f5527919a8138da4c68da1bc45f3e90f0546d5aa37492e819f09f0774dddb0dd828de2c54f8a8292e161f93c5e0a6f44c975ba36417f23d3e46697bd67347e5b856d957c58be9726e38541586c1b3097e504dbdd40e78e32a5ac399209061e01439054b8c15023e59aa94a8c6d0f6e26982dd46cbd6282d5aaa9e3eced84fca3f10f1feb0ea4440d5b770f92d2304a3ffdf66f0ff8d439c869a7f25c25e18ee015d56a7f7ea092d470f8fc01f21fbcd5c243f2953f790525cfcadf5711e25e04811f26956962d85fb933c378ef0eaea38280f63e111e3fd721ec26bcde48c0b143f2a55f5cd74be39c3f40db90f6d9916d3247bfe22de4147fb73b585c6dd6d8dcf50de8e43bc5a3d0c9f17a0d7fd0f417eb8c9a25cdd8ec2eb8d9c4813478118dbcb1a8c3349fbac08e767dee20c092e6eb32048265c64d769bd84a90575db3cd5d6f8a268330e47d5e4402866a0c0b5d6cf2873f11b4bb0945bce7ddc9)))))))
(br 83
(br 202
(br 169
(br 127
(pk 6 14 0x4116c1befe7e48553584a9cc6e81a7d1185ff61517a360d904b6f7353a46a86bd85f971264f4bd7edc5f19606346d)
(br 117
(pk 7 29 0x1e3fd25e54368460155dd2e329c119dec418784c5fef61643c7a89a456652c541e1ec9d8df810fc1311838caa633a7a6935de0f21e5386c7243eccd78bfdd262382037fc338f43dc1678580e82a47b32e2fd883f69e1edfe7c814b99e4f5f3edcc55c1c1605df9940eca6ef49ec52d9ccbe83c03afc894c98be43f8dff411cd0495)
(pk 9 37 0x493a4ab5876dcebbd46a26b687a9e8f7d24f6e83f3e0f9c7030f439246d8f93d3f7ffd97fb989f5b521170783eab8dd7caba0f2db296e936655c81932236c324a49dba7e3ee4a1e8d05a2636a0f7162ab4bf0d8e654411542506994dba4e530cbc82e343b88cab3157bb7db6e26ec2f47f39b6c7d663f1cf14b608c8c91b4732a5f9321cab8f8dc0b02df8152e9162ad59e373c4dbbbcb83ee25f4fa346e6543aebcc65164ed97db15924db9d8090e2a40c120f1a1add0564c3c6d09f765eef4bb52c5713297e36102ca4d4ff0f437c29592e8755ad61a26ef4113be9b955a080d1fbe6773df89374fee2c65e89a3e1225fef49a22ed45627951025f618aa1efb195f296d8a1f26a1a9233b8857b6278091a0ebe08df2b1b00b1f56abf493b14a4bee74d2868dc9b078ee89817babb1521f1b00c361d2ab7b826ec93de34878f46d0894152430f8deda419121a36bed7c86ab02c7d3c29fa97cb64f55c99f9c7f3ba89a4e6da26026ec6e7603)))
(br 171
(pk 8 25 0x36c0a559fa059fc67cdc6069c65a41c321fda1f8062d292796d751bb3dda2f0aa0f1f11e61e55a0d8e559e8601a449e82be056d84f8b0e3719d5ce8ea1164b9d94844c6a24df51eddd2b3efb4224dcb53f3cc0db886145a5f6d856dddda2f8d5bfe255e78231b3b5c40604efebaffc8780e123b1a8fc8ecb5050c775d4ab0138bf887f1833088a4a1c6d40c2442454771b51b496ee0a00bf88b8793db74302c38dc5a7685a8d9cd8e927fb342dddc020ac51a909fbc230c6dda0994cf3eae611bbca36225b6816fd564f906fe39ffd0d756fe48f65e3694b3f2ea3a36159bf6f853e7489258d8b02fcc274ac55da15df4959f87f6a4ac177721c76419b47f01b3cb584b8d574d)
(br 151
(pk 6 18 0x27f141fd439b88fb52690f572dbc90d8c8d01b098f9e0a21e052e23fd455db6fb93cd49d56cf7dc92fa0bf80597)
(pk 9 36 0x19440c386adfa130de4b68d21dd44780c973cd9fc549c4bdd9026e25ceeab9fd0d109e6a0d1daaffa6ee12d7b4168cb06878b61a0afaea81c74f5bb8bd5743b0acf5419dcdf7cd0e63a1c5a47fe8caa4527abe111fc6b50d4542b5db8d6addc0f57e0dff056694f506f301fc883de6f29d97d41a0b4f1e6a575734c597d2e2892a134686a7f04c5aa250c2b8211ef3157b51597f1204a50f17f6db87fbaf438068d1b8aeefd3f456b5425c6ed25d86ac3165fc50f55f2e044c0a1de56e375d55762cd797d62a471d0649022d719fcdf0a089b7328a97cf35aaeacf4fa688f63aaef50546b0acca576f2799fce382027a9c57726e6d58ef2799fb57051b86eab887cec17c61ba7e340b2471af8bf063701909224f677b43500757ba9c6849e541ef2babb405fc5ac397c15bae371ab00557c596a01153d865b5abb16ed0580356ba803dd0579158e201bf9db572d2d5756e97a798b58e0a871dd076e7aadc6d5d4158e8721fb55f9ccdf4939e6f22d690065f08b16516e31feae9a7e38e18b50eb538b9a2a878b31e1a4bb74c7923e829fd5726ed82482dbe3c33cd6a017163))))
(br 172
(pk 0 0 0x0)
(br 195
(br 152
(pk 8 27 0x83524d22e7d70b27925e617d5106c3c663cd941096fe25e4f4932c09c7ee864be28480d7355683778da4b1f4caabaabb40305b15aeb525cf33721e19876b9c76de4f332ba4d791a1f5883cbbade237a7b6d0cb692aaf24b32ee8aaf32d0bdd6ed62ccaaba46035ba4f1dd477cdfa2d43b70bcb74f552f477059bcd25595665c6361782e0f0bd8df590eea09956df49ec5bb57567bade416831ba1c085e6f3d8eebaed8f8e2019ba0b1baaf3b3cdbd556e2d7f)
(br 157
(pk 6 25 0x28eabeb96d9e1582f55ede11f3160784e55cad064f0deddc4775dab43ebccd74d13445d514f8c5533fa6daae1a1cfe81)
(pk 9 34 0x156abc6c8b0eae6a8e4b2369adb12efefd051bcc2a3817f62a37c4bdb87bfe05aae0a12958dbc2a34aeae3e490343763a895546d5a4b7ba053fba4bbf47a80f72776f7f07c378db1e1e1814c7616fb519e0ade1f48bf4041bb782b5517bd4770fad5b70e4d735fa91990fe76f9cf5519d713fba1f55a1c54ffc48d91bbbe2835840e0347791a4a56611f43aaa046f2a49795307ecc55f8f1bb5fa4d21a5c8d27aa9902be36a38c1fae43c046f5dbf9aebd21a056a1f370de3376f99bea3aea26cadeee36dbf5da4bb094cd2409b92c025e81e491cd2d4c92e0d0714fac8d2a05a37bc53ba2994a78ba83bbe09d6beaa3287e041f4092dba25c18d8b56f48dde5f6e934975ce32418d80468b4b55adcf0193e0a9935fad26466bbfbfe19b527d2e8764371ccf5f1b93f1a63c0bdce24f74a7cf637db601beca648e95f2a36b792437812fa99769f35d4cbcc23763bcab47d7138c0c305e2a37d726a4bac41fae5ddff34a8dee8da1da1b1ccf65aa613ae36964352454fdc77b8fa4b01798794129afcde55c55fc55fcb747a409168725c93238683daeb5b7)))
(br 108
(pk 8 23 0xe6b53faac5fedfaad7e182c337783d878de0232bee9279908b8cfa4b7fc4b73768dfee37c76c700f499be7f6fd66db9669790ea96f02f319ee64d63b9a63d5469ff7f38e1e4fefe499e9186f0225f7b88c9e60306f9e863cf8d6e63bfdd8f30f866ff8debe019fdcd21c8d1b1bef2d87a1f433f8d5d2ff9cc93021f57d1a4d5bb1c331e7bf00d0ff23c7fcf98f54aaf34693def315946f5f0febf6e63adff45f17de6b546806ffaabbd3fc969b660cf4a44f7922f77aa9c63e190b0cc3c5f86c707f1643b752639b6ab9fc5e3e0ff19aef326b9a812d)
(br 112
(pk 9 25 0x2462232c52466e6bc88b4b317838ff86a30a917fd6a05879cc1898d8673ccf84817163e3a416bb258dcc8c39d09559562218917a1eb3fb0dd8a018b79a3a47edd1b088c97f85f4acc1ef3455d77ba83f6e7e546cf35da35e646df5067480c1e9cdd33d044bc2d4365c1ebe5879cd0f9fce7560f8b52eae6ba190f91a68919060a3ead112acc822d790f4b62a44d74d33a1b8f66af7169d21e9fc028309d0c33568d8f8238b5b93408a9acc32e62d5d828a7551b3ceae59a7b0f21ee9df8bc1d8330f4256ec58625bf3169ae902b142c0ba30cc6c113dca65b791ac3dd29e9e68d8624168d36258b570fe3e876ea36f32216d51660fcd0641dee87a95f46f0f8230c876e732dd34f3c731c91c196cde679bc11867305718fcf8afd6a64141186ddc9f8db7d156f2731f832d61243b719ede0219e683f8b2abcc5a4d81)
(pk 9 28 0x1030f5193dde4b7183d2f94d4686d07bbca3dd2783aa5c313e7faac1b6ae05bbeb5547b2f2af07b163baec1e9bf7491b5c6e4fab01d346f65156dea3aab5ccafe71811bcc80ce6b98ed74a1ec549bbc0633e40187bb61507aeb1d80632c58f8d332685fc400f6d5b3fc7f1bd583ee60f97a0ab75db7efd43b8d2c7fc76e9ae079c604b402af92dde84554115f5220e3236a8ce76602e1e4329af8ccf80190cfeed16edc5a05e20e7dda87d86d020f77eb336cca87408fa641f4b87822ddef21b0faac15deb14ef4b43b6cb6b3368357f9f793986d4f2a86502874b38dbaea0fd59bd3edd3ee19fc919234b6b9fc297e5cfb3a4caadcd1b4be1b45a16af8c92301956fe650ad01da8b56f760e2f97a92acf60f988c075f17e8e4b01a04e62690f74667c01e5cdda316e7803790c8fa7652b56e89ede7f63acd9f1b12c2f1e96d4652b3678063e97d748d46d7980e7f01))))))
(br 172
(pk 0 0 0x0)
(br 102
(pk 0 0 0x0)
(br 76
(br 188
(br 166
(pk 8 24 0xcf114cf00f46d1406e253e00d1b2a65e461bde6154f63a70077649010078ae332e46d9732b3341edb03b896f00ce70e2d72fc41bf3315493cf3cdf5dbd4e2011dcaae32c3dfacba1d914d5e42a5a45abb2ef289b8dfab9c2b0038482c6bea156f292d58d999de01a6a8c7343d57114d455e8926c24c60b10f45fceaa66654b4b315e24019bd94798bc564651c385bc4f279cfeb825e5e482c2bffcb24b46d150679252cb87affa04225e237273c9129aa1782ca46aef1b68c2f291b5668d866f245279cd09b4cc0896c3c493978da0aef1543e464ec9273451537aa8459235778bc54a63640c3de5099f1e7b56a7bccd0d1f)
(br 186
(pk 7 21 0x5f3503a6aab9de2217c6dbca5c6ed04bdf4d788bb8deb75119906c61a8091421e6adf92de5fabee219c088bae2cc75fa013fa1286935db4e37d07d539b8dae6f4694d3e86c1b6c0351948da6fb998bddaf310f1780d3e17e66e371516782c5367b5c7f83639cd0f3529fb2af97)
(br 190
(pk 8 23 0xa2071b45eccc79957d76fc166adec73edb1413cf92c4ee67fc94716bb2286fd743d8b51cb93e6fc717c2f79db924445f1aa905ede59c962c8aa2d787408b5198d5def29180f28a4799f1204b4922d1267d8aa35abdc3306635533f8b4c5af93f330f36f998eb8ce9046485805a90e969b4ed29a1a52e61a8662def2aca492522f83912c5c3cb714d6a5b3fa7a814fa8f2433a914af8c46110b2ff87a36ef2f1f)
(br 86
(pk 7 18 0x53922257d269e6add26924e79e65327aaafabb3cc026ab3218bc66248f9269c24ecf17b98378ea812bb0e9e6035f07a2f4697d666d27b8f57157cb80e5f7ebb4d4a67c426ae2f67977232f9490dea6fa1d1b718046a3a55c7c19d121f038b0f3678b60d569253998cf03efa99a7305a1ecb8061890ccbef1)
(br 70
(pk 8 29 0x7b0eaeabb510f92d562d00b1cead2ae5e3686a81f211088bc5ebe83bf45f1d112c5bb6ac83a382baf83b2d817d21799d311a442f25bcab45f531981f868dbf4def21996c5fb776ab4da05874ab8795703a2aab74bd517ca3782cd4aa54063a4e907019cc2b7f8b496ad00a8f3c2e79dcb161d57c44aebc4368bf7e79004d73333d54be9edc6b7639cde536fc0346bcc8d2ae0e87ab496ab3cc0317e5c36816d2a40060e8d4f6aedd2595a99ad77732ae1ec594ef3155daf72a3804199794c9)
(br 238
(pk 8 28 0x21cf3aba4c363a0556a737e3e55fc90cbb83a957350769137dccdbbb16075358d9245b5f1986f6fac5b3d7dc5254e0783afe83ad133c07d1ce2a4aba281bd577ab110cfb45270faf914334261bb4bae090abcd1b35c0f40955d5dbbb16fd6fc2fa3b88436fabb3c8aa3a36c58ab775d5faed2245dc5fa262e05220331d8b22bc9ed1b27a7dfa831b45e0f88a8b8b7eccc02798df80cabc3d3ecce9ce25dc358103f568166633a0b0c4b161d5d27317a4648a2de83c5ec5a91d244550f247570abccc7f994636a32a96fbc2aa2a3199bf8112f3302cb34f4fb6d99a36a3a720455c6a201b3329a4483b9d660b51c3339b7d929a43d5649836796c44a04674e6ef1b4a45ee397)
(br 154
(pk 7 23 0x18d6ae87b33491625dadf45f03db6baf0bf5755a0d2474798ac5f19aecf7666799bb3e6fa1e736d9442d245619fd6a7674067985646d101e5b6fa03af92c7f77f917d44d4df73301c6637b7d77233bd9f8e55c00cd7bc9ed6a91bfb5dba15c19e64b075bebb22db83b023fb745722b8db6d731968ef04406a3c190fdf5464b4f947299ba5665b39b7d51c90035f51b7eccd253e33a7)
(br 202
(pk 9 30 0x5f2f444a1c0316aedeaba9fdc5570ad9949be9a8bdb710da71aaaf8e0df2f57eae3cf7d1fe480411871ce45bf710bf332adeea52b6f003110c49cc110b157bef16fc5f012ae6d4f84b00d7dc4bcab76d12af24b317b8a4777316a4abccc7cabe5c113d16b32da353e553b917cbd9700c6d29492ae01f491b450086b565baae9f65d277599a0c7f6f9c605da869c7f8848453d62d25da55e04aea81112ccd061577ed71426aca47cf300be617c7d06ba8896e8da531b2df1c1555c44e61890a9a82b812e2dfa057524d12af9704548bf99906f3112df6f5e10f74b169f00a447d4e58cd51d7c7480c45c5be822a4f365c11a22fc0a4bf5d9d2dc41e5b577ebb556a741aea48c917e88ab55cb4bc6d2df33126af97290abcc7e55f43a4b2edfb8a8a0d754adbc8381baf40a268482c458ea2b76e849cbe8ce81d9cd3b9749665acbaea9e8df9996c44a446d7137ebe4b17c0600d0f488b54977)
(br 254
(pk 6 13 0x124b58ea276d5aecad1e2812ed0ccf3496f38f976969bd02599a8a8ee2df47c930255f2e5241e09)
(br 262
(pk 6 19 0x11ab923d751e180f17f3d8ebb3cd44dd46e9c79a92af2e55e482c545ed771ab212e3abb1d248aa2dd0aca43a866b72d31702fd)
(br 270
(pk 7 26 0x11abaea5eb7d6fd47666351ddc55af98ed91b8eb9486b760137e530e48dfcabbcc08b33112e23e51dc57c2b02309d75568da79aedaef9a1cb4ab67a478e55fe8bf44cb97e040181580cf359e7afadd4757639d7516250200e0490e4b7717eedbf712ae078cf3cd76875d5bba046d1d524624359111255e6655d11e6a4abf6956e3976f)
(pk 9 37 0x5ba89418891ab6d9786d767b8ca6603d026aedf914775db754502ab666a38089e343d0eb7e2be115140b2e79a4efac738fcd4e0f806ccc02dfacd825e52422ab33d2349a3822a57653bcd9738c09bedb801e345ae2b02c55c06dfa1af9c747715994ba52599a04334390e8b75f301d816be15d3b1cabdb9695727a7d46c751712ae4acd998d61a6fa05a1e679aa367318f9fbaef401db86b7633d764f01cec43c06735dfb121891699c34240f00633ab8bbb7eccc35e2112a49f798f3868225235718122130e483a8065292813441f60971cbb7823fa4900d55ba0b5da04b2edf899a9d46409e92af0f21361cea1ce1271b401978df4499b029dc94a7accd22225c7b42139f5765c8a42556baa1df32d112ccd45028dbf54771ddc2bb8a0dba455dad4028d94760955d2302322aeb0c9f435d4a66fcac7a26667728f02fd2ae5ef6e2c212868139a9d8e16e291666f27e5c590d5703cb7835f639c35df96e5dc2db30b4fe33246b73fa06ec8a37a9c3a914fec71bd8f572af6fba5b9bde67152424abe0940a8d1b7ec933d095baec07915268e08aaea339acd99a7cf31ac34ab803e9291aa7ac588901ebb40b8f69079738ff))))))))))))
(br 127
(pk 7 24 0xeb14ebd5cebe2d050f78d488af5b780afff5a298f5725d2313cc93368caa33d226aaba7ecb3ad0cc91c6d72069c778d2f8daf22a3ecf8aa46af8af5b147d4f8da5b66691f79500d9e3e8757fc5892af68eedb0ac37957e0a91a3632f57b8b52c6f53a91032554be36ad40355c0d93d4cf67900cf2bacb64b278faef2071c7283ca4be652f)
(br 176
(pk 7 19 0x6fa3d17e99e147cecf1d237763db753e8da7b7f99f0e7f1bcfe6fa1d4efd009520df1f114ee49215d6bb2592f0c87298cc4b9503392bb6e91b02fd26bbc57c86be36db5a92e532943aff2f82bc86766439155c1f43a45ba5eaaf6e6571)
(br 152
(pk 8 24 0x10f55a1dbea1219816e82601bfefb1f46d4ac3ae24b8330ca9828661e113743fe487fd9020b2425bc999f1f41f4f5b97902ca1971b756e848fa36b8bbeae19288541affadd0e4b04c034adf6abb89960c1599573bdc3adf497419fd3e0f90dda9fd7609f138e292c0f995d41308d14321e2f81388520f0da64a4bd51052d0b0c90eac7d00d7f9941377d983edd4fe78226792d667f43cc5b8a9cded73fafa2370f15897c73e37e291b2f21e7d19fd29eb727c09daaea812ea3ee90b0c99f8b0cd069c47d573288a9fe9efeb)
(br 122
(pk 9 29 0x17a40962ccabe07649e12437ae25e89579e92cab81e7795790ccab8caf77655dd27b9185db28abfe114ad22eb6f76b5d45d24bbf6ebccf0edd49a20c5422c12de4d0ea8d59c453ab438cb4f0c435ba0ef746dde87156d92c9a9253f5bf4cf43c575d50f0de545145a7126bac5717c2d76aa92514b91a550f8118b67f14ac3a9126a1ebb41aae2d6bdce17c24276eea75d5d7c42797aaaddd75e2eb2ba5667d5b6cab9696d0641eb948da716f2ae3346c8a55c3488450e4d1f1156ae99b775d8fe3a2a5eaaaee4f9c2b71ae757e3bbe66fa8e2d7eb16ba934970fdb8d7ab3da0c6ba2d5d4ef77e88ae96eb28f683ed11b771b00604ef26bd5551bcf20d5646bbcabb789ae87b491aef1988b739249e2f408aa1e0b1f08125faebb279690f77adebc923355004a91b6899)
(pk 8 28 0x2366efda6f2da187aba97c1f55b6d7614d75daae368da914a3bc81e012d6ecbbd733ca93ccaea0f96a1fa2f9a04de14794b9023f0cb591924310dab1568d5264018343c330276f1a46899ebadda586f71be6bb33e368726ccab51a1e40c305b6cde9a6bfe81993c2b7c17a15562b9e917f21db864eda27f1163bbe612f027f86fd5d58249a5fa729ca7817ead4c5a9cfb81a29133e1c81bb21db947b474a3430e97cde2f9598b19768157a8d5d5b65dc8cdea7e25a82d5cdb0320240f0e8daba957771ddea576faf72d86515570640f557bb7d156eee23bc3c81830f7ae55c1e2f1dd4e13b6cdf02d5d752af7d0e9b70cdf4abe557c427eb9b47cab9581d4bd4adfaddcabeb95c223b8da456dc2487766bdba1cfe5a65))))))
(br 127
(pk 8 32 0x248b5ff7148d66a340a36522055636552d35e736b9fcdee362978e33f5a1dd54064f9a8e33e8d63b6d1b5f7494e48f33378d496814a6edb7699507ab566525f17806e962d0d791ab8b1c8a4b1dd54651b7e8b7dc4ad7b70bcfa1dca4e6869351ae96665f4f0bd3ec76b9b4868086a5f16e9eb3f2ad4f866a92d6d39805ee813dc01736f1558cdf48db6016b9fd3d2dba5574f92ada39d6d395)
(br 152
(pk 8 30 0x3248ac15c3dc5764b05b145a3f9158de4e63493ecaa700cd7632584edb1f5be87432735beae55fdfb46f831fedd023f8cb6e4620e7dc40337b6c0b879289e2b3897948114897ada1eb9d7aaf5bbb6ca44a2b5b45b258affba4de9d8d44fbd8bc22c531811becaba9f19c7544b691f4399dc2c2f83c3501873929ef26455e1f6e3e13c5e1d1f71c58f291ebb04a1b0ad2b5bb165b0ebdcdf4193b6f710add0338790d949bd1aad7d8a6db7ebe691aeadf55aaa1d2f5d9026ee695722d3bc976ff2487b2927160a3c8070f36833e2179f421ede94d492520bd248d9ef9bd5766f98c6fba55c65c69f1b)
(br 157
(pk 8 35 0x17fa8d07ab5554e0f9dcb61ff92f2e31bd5dfc2ff728e496cbc89fd9a4f95060fe2d9e1d19d5573022030b065465b2f917483f7537d0bc7d495719350ab247ff2457485ee6493541e3e140cc7d7d76539b42ab9979fdb65f71e660ef57795d506351386576aa693f9f43e85e978fb161383f57539c6febb2a1cfdc730b29aeaf51f496f235054d2487c08d76db056171dfa53c381dc2bb5d22aa341e29d551c7dee7fcd5cd4180a3e830b6666ba6db8f25e6bb1b9a830500c6ae95d4f56b85b3309df307f8dfabb43ab54fc42f666f2520bba81)
(pk 8 37 0x64eedddf3cf53aad75734cf91b1c8d8f7760b39b9ade40a9ff5f637a1f6d6e4f9bdfddad729dae9a3880a7c7d063286b748a9525541646d3c87a341ee69c7b4b341183a837119ddc0f8e9b97aba935f301ebb3293e7b865ed283ee6de55d0f19e3fff268bd7af9da8a19aedfc1f3edbedc0b5ba4b3c9a7f0cf1dfa37eb9a86f48d6d6b94ffe3f889232a55a9713b44b2416aa879908b27ec5b28efebe1bc661ed7369f69e48cde92115bbec9e0b1bdd80c19d713d7fe555cab8e82c7ca76f93db723b37236c665077e6870ced8db457f3b44e14cc81e5f237fa6f48c018c9bc16ed5bdd81f1d32866636b97f8804bc379024cd07c2e1ec5b331d3334f49197e9a98d236b8446d1785))))))))))))
(br 146
(br 157
(br 167
(br 174
(pk 9 23 0x51798d57de4f3ddfaa4e9893182aac7d7f05603f1c7f053bde7ea14f79de8a2ad69238c139781fbd3b90bc3fcd67e09fb7f5574ad05eee92d9496db76eb8c1d7b47ce538b2dc07d7798f7560535a8b2acffff3b53c7f019a8c5dd9fa7e7a38fafe6bbcc277ab140b3fe39da9e8f0bc9e5b07b47639eac6158da07359e6ab62e9c2a3ffe9cd03fff5c487cae51c0f0d3351d8c1f3189c31dda5947609ab0e5def45aff3f58cf45d39a434cc4e29d3c7c7f358489e1fa4e0f4c5d1d8ebbf501d54fa71977ea3d16a53c289e9f43ec37af0ca328cc5addae8e848d7025824019797735f80edf02d58df1792d36ad1f49e457ccfc0b2ddedfc3394808c62cabdaf8fa12c7d7b2f02e8c0bd29ea1e3fdb47fab854ff337b40a6a55cbba3a1eab2efb51e053171d94701a0c302c07bb9dd2ad0ec143fc3ccffdaaba737)
(br 190
(pk 8 21 0xef1acdd56748741c9b471f5cd55b76186fb643cbf8e4dfe9d29e39b572f2c8df771141d6b3e7e33f4fc19d63cea798f7dab6a8dbbab5fadb431e65e9bd710f4d3686e878d44eb4616fe430092da7ce6b2455cbc6a2eeb3317d21597236bbc0ed4835fdf0685357861aefc55d0dea98943b6d84eddf16e90ccdcc59f85e0ecef1fd5fd796e3beae0ee3629667d5ce359b4bd35ce5ba290b1ac0e0242f83fb90d3c860b7f3bd0f4376aae5e27b47007ed9ec095a666ebe563aac2b35b773711)
(br 161
(pk 6 23 0x524f3f9673d179475e9d2f3519f7024c128761feb26bab884dd84ed734bd4fe7cd8d0d75e3f0231e84481ff3d6ee958e9090ea56633faf8c6f94133771935beb9afd)
(pk 9 27 0x4880de697d5659158312a2656266076269562a0b679348369d7dbbaae41b27167d8ae5dcc57d8ccfd8790f62c96f9b3d75ed726a5622496bc13f2bee4bb437ce3ffcf74c5a6c1637dfa09dd8449a87efc7d85b742f6235fe7df7859ad0cefa39dfba369547a0584c7ba30dae60f66c15a1254333a4f706ae55dd22a7329512db62d56047da044a3fd79fc1162c1d2f2b7757d317ee075677f8a88962d9fbb83a6d0bc8b27bdadb2a9ac5e5d838d5045eeeaf5e2ec560b5535a8deedb62f1cc70f5d2f7fbaba6261e05a083d8790f84ba5baf94e941df8c682145af5bb8567f27b470b2aef950f5c0ad0d9e6356804bb4750f066f3425ae62ddb5621d576bebc1351bfedd15d0fa394b1cfebe6e5b04f5f26b7e5bcf0261d58edddf65e80480f4acb6f577aebdfc2dd9539bf567ca1f5075c43dea7f8eff43cddaddd0f3fc766e3fb7738eaeecfc3e7ab31a1edf5bae30e9bafe3f10fabed87f5f958b355250f0cc9998a7f5b17a7ffd431bbd5fb443c1315b758b2fe38a702dfdef9a559fc8a87b7762f5ce68df7f8f))))
(br 159
(br 174
(br 205
(pk 7 25 0xf8597c96e94ac6d5180d7e71dd5aa77abf50e7f21f8cf34307e1e1dfb476859f4925f1dddeed0587dac5160580c1e97a8d8e1d47d0570f09cd655a1e3551f1625f68b601aed5ae962d3d93548755dd)
(pk 9 29 0x218d352833e527d1c3e0ae9cd78d7671dc1d7f40352b538ee55df5dee6f887471a8daabaac9e3b8bf8ca3c254401f35da3e779c3b1c03e19cc53b24979811aea3b85fc6179f5d236827dd2ae6fe4a789ef77ca21a8f5774bbcbedfa3bc1221f3ab5964abfbb4957ed077b39f390f1c0785ec76b12cda4f38c062f8a70fdf925e68a17bdddaa259f5dbf0b1de19a3b00f5d756fc734f3ccd429fd1f3c33cd060464f638daa2e32aee917bd5442ee721aac7f1651d0efd76a1bf851eca1bf50f767ed121b6763b6ed4ce63e9acbbc71660ee8960792b15fa9299bdeec04954169e417f0566a05b740603bccdc0adf38ffc684bb477279e601f10bb37fd3cc00ea93d4efebaa0cabb9a03d75418acd7c59af49c1afea9385603d75349dced959ee161bd59473b555fcfa5da9d15ba1f4fe1afef195fbb44ef51acff8e057470ea3eb75eb0e1f1778b55909fd4ac4f799da6d5d477208ddfca3ee9470187ec9fb443973a7b557b9fa033cc5e046597f09cd71d4d7719fd473d96dee7355179e67d2afd4f52ac7e7655d12eaf75587e257))
(pk 9 30 0x5d85a0c9e1d47722aeab27ca52df59e3e62f04d0f51c2c3aaeab23b915b75713c4ee37aa88da86922125700764f321e167ffb0bffe17dee488c1126606dbf01ecf3e51ec334f17abe369e605c1377342f2f4f3278277b01f24eddf43705b1636c18bd3f53f8ceddb1ec83e3561b5753fc3d39da2f550bcdc6d3b5fc2b71806b2dddcd0ae7fab5da186ebb7373cfd1d4a7058dabbc58dfa25de2a5687d7389575d4551d9bee31cec3e0b5d8b3cc22455102d0f3738dfcf71bed8372bc3909735f97b487c19066d2122ba8b8a786e1baf8f383dfd3a578f2ec16bab3cbbabb7d1b4f95ea2f944bc22a385756e356a1dcd769ff74c5a1e3713cbb0b438de8e19a4b74cf43151ba4b7dbb976044871f4562add09c3ca575735564f2ac835ec8784dba350b15776ba875736a83e81c6ac525948ad56f727b741b10f59aaca444e65dc3eb74e63527bdc5e33057247dc3aac137cb570a5250f151135737c3ea36727659b39ed75e1d50dcde22aeebf9c4024be3e8bb9f29fc226feb90ee7459abb9a59ab27a887c56867a8aef9a1ca6a27f43dd2adcd0f6a844b9b760ad475c6bf3abf0405a1acfcd21dd9fc23bfc7))
(br 171
(br 119
(pk 8 25 0x5ade0f20f7b02e06ab02f4c41ebd531b7bce67dc3c270bd3c4f6994c976d3bd6e1eb149e77a982bb25b6ae0841e17de6f526c56fd549fde815ae40b6dace7326f7fa8e627a98cc40c5e6e7374a1e5b4992c4faa1d66c20978fcdf59275e2abde01b149e0e14e0829bef513cbc73b03076d89ee64b44e19058a83c5e0759fc86e25a0b0874030729b3dde86683519df132270dbbb8c6d27b168a488995d2b05b15048683c178e9b37f54be7ab999e5585bf8145767b15c633a26ef552fa6c4f73b698f671cc83e0615bbc83c2d36abf30f76fff3520f2790f925b4bc359b44cf20e13)
(br 183
(pk 8 28 0x2120996df6b6bc94d3682b200f886bff0f4a409c3c6d432769e6df49078513e8c9b41b31c6266e3f385a1e3738c578d5212035675b536f27363826864f2f02d22ab97a0340bde2a154d227660a66b0386a30a84c0b3688614ab6d2fb72ec2bf1acdeaf7312aa6a1205b70d4e73ab6c03924328ef5c2dba709e9a368bd465243b53f189b661b82af441a9ae6e943c5b4d4139226a294e3d21829672bf5135c7dff3)
(br 95
(pk 8 26 0xc440ea94792f604f5c91bdc9f62fb3924bb8c7629a51d85de4d6b9e4463b2af671b8269b08ba4553daeef1b46605954bffe30b10dac6cf04629476be09cab8e81ed8f6bd07ef659f1dc77d3148485c110cc6f4595c289ae2c292b389a160c55dde9a2f06caa17c95b16da77904dae823559b3c7e4d19e178e0b0f04e62acf8eb23728e037096d0f4adae8a6141e9287b6dd2b321e19a4d678fdc4c5851350d84c47eb367a0e398fcefa84d934ae87b3e1b156609a0c8a55b0d7edddff51a0b8d1)
(br 87
(pk 7 32 0x150576c714a09b46bef40cb7b3b88578c537bc3c5e17a6eda03ed85f54ffc915fadc337781dad07b8bfe5f352e56ed65b2974ace33a93a06ddd575194d36639adbb95414902e1629574407158b76bf57fc86c5b1d84d6f52943cda039afbc920727a0c1e0893db61d78c2bc4ef2f1ae19dae1e312aff97d064f352b90f5da4934e2c613)
(pk 9 27 0x1de0e06b366383a8ed326fd49e4d01b0c075eace152ce6fe61b5f3c57190353bbd670fc1c9eab492f00e33bde5e3d4beeaf9ba4674f45dcde8580e3326acc6a62c91241e186d34e1c4f6dec059de0e878ce5e92f744d0c6b542f491b49a87aaa260b77d1b88670397c964d6b0bc9e31692d7437bc7710986a9b04c5e5ea26e95d8da04c1f88c3d45ebb6b98d7a2f6dc1dde8ce03a5b1c546d628a76329ada0997d3cb7f98d4b714c00ded3d4ed0685f78a8169e27c328c26b6a9c0704df7240507279df03b302c920e830577b1c070194cd443b77da8cbeb6059035394d0cc677fb82c131783c3c0a43c1d5771a695c3d41c54bb01f7a1866098166a1e9de6d59a92f759a8cb60582acd0cb6111b61e13966a76c86e2afd465f71b1c868797acc9a06dde90da5a0b14b3922e7e61b9b46b3a837db3efbd0d6d04c09f197cb75314e26279ab8e9801f7a9d3aa18284e5200fdd665349258c69e40eda4ea899ad502c5e1780c6d4940dde5b13c0ea45387967ff0c76e00c2cbe5ba9f50f70f2fa292dae0f)))))
(br 179
(br 161
(pk 7 18 0x2ae03b1792f370bf88d77388b068c637821f9f42f0b0dc8a835fc7f2f5bbb7e835048a3f2a51d14909b7b87949c608fe548307907bc7f0b057455541a56392bf871bbf41c52d61ac295783da46b4d9c606f3351fc6eefb30fd075196d89b422f9151f55701a3ba0f42618fe13)
(br 160
(pk 6 20 0x6b75116c126304d56ddc35834aca3da059b956833f5ce41c72ac0498f8b2adc5738d47f3f419e636c7641a29c4f329e914b1cbf0f)
(pk 9 28 0x57610580baba0d86d56112a9b98b43d84bd7a6f8f33e86e799cd75369571bedb8906ea3aea82e69342c6afcee3497f0d66a8a31bf41686db15e883ea4bcc92fe3f85aed562f290890679aacdc495e8f3357ca43c660567d0a2969316fcb440a49799161f4140ea3a9dceaadde697fd8a91116a28a08a49e643e6d34fd739e49a821b82eaee687fe6a91368904dac543b773e55dace545e1601a6d8b348daa39cd036294ea3aac6e6374cd577495594322a0f3ccef4d3588a79838a26a7f538dd07c3c512b9e62b289ce0883cd43f9a955d47f199e6071b45e0586f4e87040535f21a9f8a4fe826b5505431b4162f5d82326cfe3682e0c397a2d8c0b3166a0a117873bcaff7e717ada79a0c33ab9f4769ce1eb215c537f6fea964561fb7e9a1a80d8a3faac1e17bcc52bb2cbcc1d05c7fa3bc2b1161aeaa4b3e1ce0123f0d50c7d820190cff56378721e794a50dbb55755a9d762986c514c38bd5ab23f859fac72588309562914adcd6d9aab5f61121fde49ab2a9cb3c87c11cc2d069fc535702b6206acc3cea9b892c53413c7)))
(br 183
(br 161
(pk 8 25 0x1a8e257550699f17aa8e07a56baf7875667e82975ab91444a125cacd2b08c18a9c671c77846a112b82c5e82225471538af5fabb2e5824119574180d51c38864cd3515e2a6601689af6872838f004a0d05572ebde61e829b9de358762f58c05c29a15c777eb8c8a1d5d58f76a56c2b34331d93bc9e6306e030b43c6d2afba41e5482f31da572f3048aac81a51fd40b0aafa69364f7e50eaf559d475ce0b294173b46150593c5e7d28992298ddc61d88e2be13)
(br 160
(pk 6 18 0x28c16e8fdeeed06bbe94e35e6866e95f21e13430090d78b77610b7bac9053cb6fd43a1a8e09a56dd71b8acf5710612dddc4dc82df484eda8d75e53af8069e8ddc62bacedd71ab)
(br 176
(pk 5 26 0x15cae57f7228d33239c5772fab9ca6b2babbc07b16db3c6357294ad0e553759c7e1d6eee2ab)
(br 174
(pk 8 24 0x1bfb3569d56548a351b5b19a5330857a792b39d336ff90f743ff52aa4d1883d772546d491af4ccb357154a9f455ddcaca0cb3cd51ace99a92530b3b55615b20a7bd5c917990f88fc2b471472bf4ccab82a8ea2c30e7b9e619a4d19a6552a4f7b8da2f5b4fa1abca4aac9f67e302c0187b3715caa6d0603d85cded719bbde6e8cc7d3be1c0595dc687a73a47a20a7bcc879206835c2826356a0f518aee0341ed38bd5545fabb0d7bca38586a0bdd29ec9854e6e1a9fc3c0b1eeab75256d3e66a51f8cab1f656f0e714fc6f30d46eab5127ce9c33a4e1cde7ea298fa87915ff17b7525c61d4fc27db6c95564bedd0ad273cd0fbc7e5374aff612748e6a25546879463b21f360cf7e1a9f564b92986a16fd5d80195ef29d76c643d3614ef95bfe3f4d)
(pk 8 30 0x835385bed5743c8ed57356798d3413591b94a1a8c5fe69093690fbb02eaca72f7ea1c55c2dd209a1255d3cfcb06b6aea51a68830be6d7cfcab93f3c419b8759e351f97febc113f2c194efa05f3573ace27a354db3e9c137497dcd26bf50e9591defaddd77f6abed1bf61a774a1de52b5db7d09a37058eaac6a52dfb0bebdcd5f5ceb39505e7f0408a9f85068346a7dfbac9574d00d44b6dff3b557f530e782e9d76ab9226ee92276c3a4f13f2934577368841a6261c1da73f6ee3b61d771d93c3ffca5dd2720fd4db4191544e7aca8c354d5102deb2b4331b9aabaad878c9585)))))
(br 172
(pk 0 0 0x0)
(br 161
(pk 7 27 0x4f2cee8723e763438d564bd7cd57c27add95ffe89f473cc1e95807c2229aaee5670ca2df726e47705d115d76876ddd477e9beb25eaaee30a5c826046188b60962cf94068ae8edd337122250ed57409425470092f5bb9befd3731)
(br 199
(pk 5 20 0x15f1dbeb3d49d0506f51f57397a15b150eab55cc79b82dfabb05)
(pk 9 30 0x12ce6ab25da3eab4d224a2b7d594f0ea0d13f8c86d34c3469deacf5cef71cd57147fb3ef168283921d769b939a3ee4a2b7d0461b50949879fa13a6b89308454d7b4388b4176d1718258a68f0f74ac93514aaba8960ec9ae6615d6bf3162be385e87dd31c3d03c118cd64b2da8cf727db55a2f412b7fe17c3aa94c90f68a9b439a4a2e61be9b8eaa41dd3e7039ab10df49c7cf0c606b778c318b74ddc73706a09cdf28a58faf543b0ad1435b9c458705a48df0ac84d4556aae389fbafd0a0f70a07a124f5d61a8e036b92d856e686a87efc87c4610a6e27f68c60a3541b8c6e7223b86c5b8cb97782a1ff4c7b210f31ca8bcaeafc0e7386ff886729643ef590ad49bac71582617fe4f91755398c14ae6faeb8b86afc6feeb3ca7e2012ddc3ee397af51898c57527417ad10aca4e9a0b1738a8d588eecfe31869fee4f9a9c570097ab3dc544bd0590f8e0c0576b74777cd4ec58a3e8565ebd41b18b761c5187646f561bcac41aae55f6bd4bd51c2dd02be2c06bd566a4ebaf04d751d08b0a4aaf1ca3cd29d4788560b1c61f190cdf1eb386e8c69ef503c2b953c9f4dd01a0c321bb5bb64dd3b90f8d241645bb)))))))))
(br 154
(br 127
(pk 9 33 0x16a17adfd73dedcef4a4b3f398d69f39a757e9a503a7019a7cfd035b92b3d15ee0329e6ca36646dce197dcc54e6b5ce5e8b8c4fa5ce9b4f41a122efb34b76b5d97abe2e68875562fc99079e48a292ce7de41a50096fa4881e2e7b487566bbf45dbf0effcbb5f44b06a7a0bd99a9aee26c9edf6bdfe4301bebd6d55a0f2dbc9ded32fa5b795ce4ad746aa94ce69fb537fff67b77e910e9d45da95fd99e01a9f9a29e1d5c598d57ce6fb734ef9b1f4ef6b08a0e035ce7dcf91a9eaba56cfc2517e989be83c285fe35ceaad1affebefaf4ec22b9d579b2d8fa01b0ad50786b3fc628b5d7c45b3c0bd9f343a51c2a0d2579c714ebe018fcd753bebd2ed93e692ae2ec741e53b58fa736305f9b3997adb59937f6e693c4fcf7926e7cd4b66341e01bf9deb7a315739d3bdd2235a9f1d1da0c01d114d26c56ef23f921bfa334cdbdc45a88176c1980cb3071777fc6b59e3bc9b4938f)
(br 122
(pk 9 28 0x62c53c34f93fae53bf94f572ac049751fbe51125497347baaf4e9b4f94e0bef08aec025dbf62fefa7e9dabe48d73aeadb5d82c46888a3f9fd903f8706936e1acc5c3831f0964efc83ff85c6d4761dab50f98f16774f01efcaa4e8371b0aea138ee8d2295b44add73f3c34df177f9c7c5de187ce635a85d75c58d7f43892248abaf31fe6e4df1dd755275141a3618bb8547cbb3fdf4fe29ff3d90d4357ba7d1a9b6bc35d487de926b01ec2a70d71a8a53d9f996afd5d9fca3f1aaec25f5cd02c2e634db5894166d10ff436eb90d3dcd5139afe735e57fd68e3a3a0487f8ff668ff849e81c227f748ea27b7683d4e0f9dc6d1ed29867e66950febb5b7cd843a8967aa727a4c166b92239ec8f5519f555ceab8daa3844275b8d49e934dbb417752b9f303bb4d63680f95b1044024c6a3b5c1683d7521bf87ed6ed2574b7e92e6a3b55f3c3b8fea76ba88167e075f6ee36b7ebab9a938f)
(br 120
(pk 5 9 0x316fc1dffb308a0d1f40a2ccfad66fd8c3c9e0bad1f40e0b63a7d4e199295)
(br 117
(pk 9 26 0xf9b1e9d87cbd2fa5341e1ae3486c5ae5f59efd59e38737f3143d76faf41ec7a5188582663c927bcd5d463c3d1d81d97293314d82e16e937f24136bb8517c1cc41567468a62afe1f4ed8a83c7a071fc7d03be70f76826e6a49ad3d748cc19d5c6d97d3643dad0daddeec57e8f49bd77058a60ecffb07dbe989afbc8331ff8358bada09a0f63f9a879ae3ef5cc5a1fab8c7d1a0f85e882ec46baa430bdb85245fc21edfa52e5223f498cd566c35c3c3e547cd8c1815b6c5a76c28d1dd7537d06328eaec7e7d31e253f05ffdeca39883f762fc8d4ec7a760742e399ecac2254dbf9f71a10f4a3ffb3169a7a86cfe8359ba40e9341e9b527552fa9e183e7f418d6c416cf920387e8cf8312a83cd16abb7f0692c2c70f5e695b85cf29c6170f9ed5749a7052fa9ebec134f)
(pk 9 28 0x2507d0c3e8a39f40f0f77b5a8b6dfa14e3df4cf6f8f77fdc6db15efe6809fbcf9d6a03c3a599afded6145556ffd5c4a432ac42cd9bbc958e13bf5eea2b9c29be633609429eb36e6aae9f155aac9bed6f773aa2ffb1ebd1acf9bf4d6b76ba8b161506903df8d6f27d7fd8f15ddd4e3297cc45fad25735fc59b3d8b0fa8bb5bf1fdfab729e1b2b1c652cc2ae57c7209bedbeb9a5bd5cc4e69e0440e9e1c8bb2ab148dbec363ce6278e43ec69cd7dbbb1ca8b69f83cb91c8663eb5d54ab6d65565b5d5bbb58bb8622c7d35b1e1e152784c9fdff91fe9c63af847bc4ffb17cb32a94bbff90ca306f9ac8fa8ec775d4f2d6fb3153a59f9df460396fdfba0b3dc9e13aabf53ead33dfc16c53f75c098c5fda5a225316336283f67bf2adaed66d93ebbcf8d6148a9cfd37c0e9f01c7cbe9b70f613fa9c5dd1b8e0d6076b9bef6a2151a4fb71563c7e16c96194cc6c20bfe82ac93dbb20fc521eb3f921c68977e74d194e0ce8dacfda23ca7e6bd6b105b17786bb5187c913f16a7ed6c55767aac1359c1c9)))))
(br 160
(br 102
(br 94
(pk 7 30 0x5ba466323d75e874adae56d16fa012279ccee4b2ae682c0328e0181ee714a288f279a9647fba1a91f3e56857479783ab5370eed7ab02d566f69caa0756c187d1fedc164f37a07170d4a20e3e808c6d74353ab47e0128d7e515f1c59946aa7601b74ab0786457341603a535c5c17b30d)
(br 64
(pk 8 25 0x20eea0e9b5a8eef2368a80cca8da3fade30fc9e7f28a1a5dd1bb75b2279b9ba91d58ff57ab80584bd591bad50ee74771b4556d5571aac9f4e01e1e7d3a41f4a80fb6b6b8d547b9b791bc3c3ebf8ca6d17b74351f522074d9fc5f0db14dd4f8495703bc738f9a0fa4f4d8bd550dafc6368c6fedd63b9a2e1b97a959befd59748747eab8d4771754bc41f83a8aebd3d024a3cd0dcbcfe630fe545edce23501fea3c61a56c2e30d5beab9fd5a6337fe42e22c5ea763aac6d6dbcc3bbe6117ea0dcd1b45e7f6d8398d7991a9e559b0954a5973b9adb7e8e7cac835279e76e5c8bc021723c565bb1aad4e53f1a7d5a03)
(br 54
(pk 8 27 0x10c5bb555a9dfa63e24f4390c5e543f7676488bba71b9d474ac799b98406038faca38bcc6e369c75cfe87663b72cf8e748ba928dc0e653a6de3be20af74b7b7af195d9da2116dd0380f51c7ec7495b8b9c6493f0963b86a3a356e370ac2407a8975c23eb1eebc4762ec251baac9d9d0ea476bad3b1e1a22956d74add31d9ba2e3e82f6e03c65a202451ba8fe1e1be91b6ca7c236994b73729c758617a297a354aca70af0d8a451b57548ed44547804373a6adba2f27adde45ce2db7f2cb8c38f3c7ab803126ccb6a35a93d562eff803c24342e078ff234882f6e3ff105d2cc73f70d124b8adf8cdb00e0f01d07ee8fbcd)
(pk 9 27 0x5ce38e7f00c908a7c8d2a8700c6d17a6c36f18c2f34f17592871b5234360c4fdd2a85896ce3e861a22b229cd869c6126528f19c6dc0791a5641b8e7368e43b8d5c5bf171856b2abb5d2b28b295791a8e32e3957baf6d97d8651638daffa8ea72955cbea4efa51cfde2c72fa6dc94acfc6b858fd0cb61a9c6e743c90ce0bab8bdc96e4c6807933e0af74874524b194e01b5d4681203c8c22c586d5964c7aa3f2a3e51fc5cf3371944f8adc60b14c49e493c166a1adb9461b750e87e25a77eb8c22b701d958add45049d577049f9d51aff2570ecab5b8048a95aebee755c541d2ea7e4483b121fee222ad48fab55e04822430ee6eab9c1fe63228aaae9590d94ba80c79db80df3a1d57f876125132a9f9a43a38de0febc3ebe891e5e838ee154a4351db10eabfac966ac4ab30e3fd5cb7515a9fca3b60128d9e2435b9b946177196eadafd3edb5543525565b7985d6470caa22c5cfa0f35b0724b5e4f438fab35516ca82cba8ac3c2e37a7e9))))
(br 127
(pk 6 26 0x14f475591585daaa53aba458ad738d1ff85cc73cd9acb7373296e6d00c838ec93cd14f248a8ec2e9b1b4d6d700d4466c71fa7dbf)
(br 122
(pk 8 25 0x7786e2176b96c079f6d804fe3682d335bf5994cd6b24aba866522aa51ed3d1aad1ac5c37a23f5ea7d738d507b14aa942c8353e5b7e8d7dc6b6ce88353cd6fd56db44a6f4044f25f20097a0e4f83d21c341d1a253501d72e3769ac354b2db6e3313e2df690c2e11868b7be8cdae834683db727e0d13c2c7b525b4175a37416528d1fa57ebc93dfc49c4a0589ed64b556d0cc5e8380e9f0133a39a8ac511283553f93d078d50e4c370b919bfa0e6c1fc5c0271d3d58b67eb7067c4117cac25ebe00c9)
(br 94
(pk 9 31 0x2d4fd73a7c8d1ac16ab1fe2c8e725a1e396108986e38654b7fc39878090d00a8adc0e4780911a54163b8e53e9b2d9ac44517ee39ac6f85adc7771bb407aad72e91b8ca511bf0f51dcdc776bf5c6c2b7f2146ac6a798ea2f2c2e3bf02e02865277e5438ae9198dae1551358bb0b89461adc9ea4530d1cdb6151723d73bdc0f55365161318742e167e9bc763ca08fafca8e54a1e8d2342c52953602cfc6ee2ab7350e7d21a332d94d3b7f154fdcd6389ee90380496c7171fc7701235a8c34b65343eccaa8687c190f74290bc71d7a8dd56fd43a460348a3f43769867caab61982b20dc78780fae2af9a2e1fc24a262ccb0f013f29af55363748c8f714242e0b8ec43a2b30b82fa4e929c2dfc9f30e3807744380995231ba8c18ff6e3ce2dbae20b0badd3e9e6a1498f0f4ac3a7f4396d6ee2ac4c1a6fc965b86f4e4b7541605a52e548a5b3add0389466c31d90f112f)
(pk 8 28 0x1b479abc3c1f8dd8f0f5593c5d646d0098d0c772abf82e3a93fae1fc8d854ec72a43c2c0997888099b87d7f1129ea1aeaab61638e8cac7593f8668ef7d0e96db1d5a1ea7ac511044669da0d2588b112098b8da2f2ee158751b883f94c3ab97addc7705b15ae3f38809e4be488a2a37434d92b75249ea35ba9d85c77e59e68f3eeb9c8ac73f8dd3e9b058a93c33518da2f290baca3ba214c3b8be8964f1ab9061329f9a376b8fa1751ffb1c9e9f35a3b1535)))))
(br 172
(br 174
(br 117
(pk 8 27 0x10ca5282bbc2725f1bd48a431741e29ed5a87cfe0126d3c81cf98a2a4ff996e0e1dc2c7180ee90d2679c9209e5291e6fd4b5fedd7780f6ea605f8d6e7f009f40fa02394ed25eed30ad5e337a86cd39f499fbde0729c3c86a21eb14a5053e8d09d26712458bf9a8b74037683816dcaa01febc93c533643cfa250cf552683c520e4f2a039e57cc3f247182ef79bd8a45dcbe4543c8d4fbf53b49adcb900c663da464923ff2dde637c6f8ea2e469507dd725d0951dc603d0617329720194a44545287daa56ab056e3ed016b)
(br 180
(pk 8 25 0x9e83c025c5ff39bbea94a6c01858ad0194a5089436094ac968ec4b565e3dac94c976bb8838ddaaa2c7f8d02d4725dc48576f89514e383cadd74af165d82f2fa0ff7c3dd59dae8d04605d2edcb7fd016fe173e84b6a7356a7d1a3ea6d06076b9fd0de62f8a55a7f2a8d4db8a668bb3f8882c94be2f317644480c02cce73295cadd4dffed1c70c2a825f4abba760b1123ccec228d3b1376fd0af695a4add05be6ed4181f164b878b36e176b1f3e37ab04a35dae250c15a1eed62d0ec276f90fe23581e09dfc798b85)
(br 171
(pk 7 24 0x5d82a097d49f2a1acd0ccd797c7759148bb743dea83a1fe4f5827f0a60b7ca7f7bbe707a6c8797816e628ea5069597c032bde27fb5dba4906e229867f0543b2ff056ef7853bfcbc0b0283c1e17a1d524a1bbc17ee4349f21dd76b5b710f52299d85e037900b5a521806430044e914ffa9df6f6d0aedd3e54f)
(pk 9 23 0x7f1f4358956c6764b74bf3e2fc98d6ddef4d96ef30593c3bffe4496dbf0f524bc01897de5f4e4b77fcfef2b9044c3cd162f778c39c729ebc94beffa908194cfa52f8fa9b71bfeb705ada4f49807531a5c844f7c8954446b14cfd8d7ba6e1eb72dcf3da0e5dc19ae86f30b8950c06257f2440752298d0670f17c92185c25f30f3e93c2f21f95d9fce69f0085d0f49dd4510f81bdc7d5b9f5fe837fc0cd6d56959121d45f43e3493269b279e625b75724f9782c6e8cdc4e4dd5baa82dae878888a9f3f8ba39c9219b9d34a56b697d089491b0f6e894dd0083a6dfa833cc7d2dd3d3e4fc3c8700be725141704177cca38e43a9fd0ec3d9c96d66b52b0071b54437fb35ea1bec6a98787287c11ed6a95be6875941ef217695b9647d0b0eeab2285c96b2d60eeab3e43bb9243d650e43cfaafc2e7f2e5c60200cb2e3bb14eb9ac2e95a0cfe71c1009bf9241ad01ed6aca364bcb7e415248b5adc5eb6948780683c5e17db82cd65f00f795))))
(br 158
(br 112
(pk 8 30 0xf4b5e286456d8ccad83c5e0bab3627edf5e2a4cd07626676efc1d18920d435963829440481c26792d8281dbfa0cfb6b14d3e0b5f463a7c4a03472c8e9ac0e0a2a831f066036788703a880a1944a8285426cf20dfc19e3809c775a252665587d06cf27a1d453b94099f2fb660cc5fff01f5101356ed43058bd3b993009fd93d9ec73ce0d49816acd633afaf1330381458907e8ec7424660b4f8065f7161aa9)
(br 54
(pk 7 25 0x7b03579af8f30a224a6687609db83cf16be849ba0ab56b80a3b3ff69db563cd0ec7051ba8ad43e7f15daeb3acdf6e61e60735af8faa33ebaedacb1daeeb3be69b2f48a835c67f4369f5d9baff9fdc69b356b96d1ac548acc226b15ef)
(pk 9 35 0x3cabfd5af715444265cf953a34e69162cd22ea4cc7ff7427de79778bc6ebe2faf4b7450bfb4ef2946cf8720997d3c22899b7e33ab4a68ec6e18955a347d03b17a904d283e94b74189099b12ff9e4134b099aac892f2fb16918348ed5684805267f0fbe6d753d94367b8cd78ce83cd64f4245e4266d3e8d399ede3fdde222ddda22be2f9122aeaebb85222ed4fb8cbd1dc5dd676bb96c02b7112d21ee4f424f6cf07daeaa357f8236fe41169112a7df8bf22547921db9b12ed4892ca8d6f20a4abfd7d7577bedffb313b9b3133559a2dff7dbb44b1aebb4187d07d5c59e78cb627db861ce0257c04e440241d8138ecaa524f19c0e68b7d789988962d3efb1892fa62cbeb77fca403de1ed8e132fee9a827c8845b6296f57c5fffa0f1a6dd44ed2f31611b26d9f435590fa0c5fef1f5ba14ebb6c57564fc24ed7f0bf8e130b044489adb96ab72f4f9fc1f57d1a9b56d50bdac5f4f2fababcc56243cc1de5b69f2ec2d360e979fc375d7a7fb46b451146fba22e2be18914e5e0b2781d664a35ba926448a45eb3595f4c587a93088564f03addda9b78ff0596d2b41a121d59c88189227ebc0ec7f2a03)))
(br 190
(br 112
(pk 7 19 0x3d4a5d5a402566358c490f071ee3415d58b6a6933f8df731e52f1a5e625ad2181d0ecfe2f9f1995a13316e014ad622fec76c5813350264b560d78c356f9c47cff0c19bcc8ee77204c1dc1a83)
(br 94
(pk 8 21 0xde99e437dc3cde8c496ef35689ff24f7ca6c4bbe0d6fa070fc34fbdc4f35204a920d55aebcce9bb5a6bb8cfa41a4f1ac3b3bde643cdf768090241c67ebfe9c66e82d0fbd8e2f8b13d0fb303df287b7d46b7e5b03f10f1fe0b19c45dbb6d8e870e85df281d7cb75e04dfb8b0d774a2175b8cef9c3ce36ebe6021bf6b29baef1f50ed1a4f12b2a6c5216830097f0136f9940756ee977c471baf5992dba0737eddfa7f5a660fa5e694dac39c6ffc9366a396b9a5ad07b7435075689996cb309c3c4ab7012330c5db8c7f8babf55aed459e6e32a2bdcfd076b87c87cf9de87978876d616dd2ebfb4b37f11)
(pk 8 39 0xdd2cc6ac5a7725309392c674ca5b7b4cd08a6e1ead3f9ccf3bac541e6e97bb4b90986b069bb3e4f0d528bb86a09381f00bf5aea26a8d6fded079bd41a41f3e7f0d71e1e9308b1477c3cbd5635e6ee3979076fcfe4b41eab1ba7c22934d8bd8bba21e6f5a3f4dc88be33f8b8cc352517db339a0d5a43cdc19cf9fd567d097bc79fbdd4f8faabf1fe43c998e23309cfe8317f8d7199ab884c7d0460dac3db5dba4ce383c6b834298cd1a7f49bca171793c599a5c5069f878382f5a20d35dd558f46b7e86f563ea7c5f41c946a6c490f4fa349556ad5b2e526ef2f44cc5dc1ed9d52ac2c87b7eab328bb81dbb54807b73fbcc35362414ebbd52331602d6b56eb89fc961e0764f05813ab21e7911558f5da04c2e8303b79b716eef257955abfd3e1e979da7f79c09)))
(br 206
(br 112
(pk 7 18 0x44ccf6dd7cd0f2cc1369a1e0e862f6b51a73559560ec077982c3d4a4f0fadc867f5d43ef600c891a81ed80e1f9d9238a6fc0f450e004d59fc8687dd4c7f8ab267ff1be7fa3f12b40287145975011af113d06fe86aaddb83c9f56bf4550695b6d279ffebc354694e06a1a89467c8ab77979c107ab6a0f468d48495aa93)
(br 108
(pk 7 21 0x3db96a9ee3219f43e5b5d78aedb38eb4a70117e0490dfd565b9125ba5398ed4f16c82f64a81b5d3754d20f67db66b9763ec30ce7ffd1fabf9e21dd8221359d1aeffaf8789f84a58132fb59bea6693cd682012b76ee449db5643c07c87f3ebf50c869e27db58a27c1e4a7b2dadc5f073504478ff11ab67804fe224060b)
(pk 9 30 0x60b2dc91878b4aedd4424e83df335228dc6b22a8b8c454ef319d41a28f1cfab4018583e9abf8057c551101c6a4a0bb7ba811070266f3378d05bc9cc94fe1a97cfa05d5873b6e6a4b068819ab480e2b02eb4ad0fa586a8a014fc121811ef01058967d3677f95d4be9450e37c1d6d2ac1e9b28e282216439f5bc101eb774f75bd981ac052e0d245727f01f74b341a736ec98ff3600c2fb44fb58fa1f505ff093a76bb2dc02819ecbac14a5983b7b89506a9566d265d57d7e9a81eb5a18ee395dbf4fea72f8882c00acc7af735a6d265f0702305e7bc3ea0d6c3c0735843ffe6ac52547683d5afca3e80acc5dcca1ea4536b705844260f9e50507ab42bc8d7d564101bdc6ac596f364508a3786e2835e473ba41bdaa7399fc01cf9ba79dd4161a84c029e2093d1a915b844970db69b07abaa0d6b26de6279f4018fa1600e4cb607e1f67bf)))
(br 102
(br 238
(pk 8 21 0xfd6bb6cbd7ab7738da9142e57388080e03afeadd22a887d0ee4a0f6e83bf4e25459e3f9c2e45159b6a30c7d03fc6ad592300c8d442bc37787f898b647d2069e4240f36f756a5fe31168e51e566ea1e6e374359a9d0787d5fcf95602bfdff0894807f19271cc72665f87083eaed47d2f835e30e17278dc2cba8747d0bb5d648a372f44cc870ea3a576e424078ea0ee79c35155b1d654e870080e2f8bdbab773556bbc799b96e9e2d9559f889e161765)
(br 222
(pk 9 27 0x84adeea6f88b5fe37678751121982661e9fd6b248e773a48cfe370dda47f6567c2419f7f12ea3287dea7f0bc248aa4ed71160233767a570c00f12190e46f522c246ecf4ac2e655274b195472eb0eb70b80f5fe959091d67ee8a27f1ea1dae225de3767c093bc2c5b01feba8ad09923e9e65c95d6715599b70929793490979907d6ada3ea6cddaa55dd2b0f8f42bec4815c9555270fb5d4ef9975867993c7de320f17c3b16fbc3d94c8a876db55924f0f97252ef0893301c2c83c955a5b67c1679a1d8faef4daac6d582f0b62a7dba3b93d450e03c6877430eb6e1dcca875157e875677a1da9d5af30096edd2786a3e85c2cf25e4ac66072b8db2240babd75f3c9c612cf0fbbd079751d08a6c54424ad6aa81d594fa4938cf8dd9e9b5fe17089941c1ea91c47b024fd436ee716bc35db79152287ca1cf9ebfd6a370b83d651582d6f0f)
(pk 7 20 0x37cf6241597a45a3c903f56b57cccf8687e30af4e07c2d0dc70914f4738d88dfc035c627d1c2fb39e51333bd6c036ea84aff3feea8ffcde866395feb691ce224df33e4a0f247f33fa377702c87baca0ad758790d5fdb9c64277416ddd6e3a86dd10fd5ada653757c3daff78e54e5dc32d92300c6a1e2fa193cb36a778fc241f51edcb73e96ea25bd7c97990905a4a04bff1)))
(br 222
(br 94
(pk 8 28 0x4260d150f8dca6690bcae9b4f8ca9e075b47981c4b2a947b5515b9d04c38d96ad9954d4373feb809a79c5fc03e4b32d8cc1e696db00523b562c5707657da876b93cfe9b8d235069ee6b097c62a9f3f9f49faa53350ee5283ddb6635889675a074a9f6d687f233cfafb62cdba725430fa6a5e8562e9b149dafb350712a1856c589548265f0f0b965ef05ebcc770fd577bc8b602008ceac01fdd8a6ab26fcbc963b8f69fba05c79c3517a82348df33b57ab27e8092ff7177da8174f48c2715a56873b4ee1f07de4f31db737d19ea4ee9594e3aab0fa1d844ca172356e9e1f5c46afe244226543dc4ab75ce85c1c41e6b3eef0b)
(pk 8 26 0x12842489ad7959f722c9377bc15e7843c8b25bab3010b94c77434b551ba49073994c0544b3ab1dc2b43551f4d8dd3e04c5bf75128813f707793deff245fc8786c43e7e18f71a04c3dc55541e559b7e9a94e9f87a1209bc8f522c50d4794269f434ac729419c3b5fe40c13690054c4b561703a6cb3ef5693f55ac8d110f501a3371c92adbe1d4ad8b329fc8aa20cf6d546ecf4fa6de604d3c17ff7bcf8a1c3f6e005ad369db6d8af23743b2290c7c2592a7224abc58135b374f30edfe43ad1e6225c97922e2ab25520b))
(pk 8 26 0x1be2c928ebd922f3066b62660584634f2bb517ce1e6790f87431aa77382479db80287cf51c13510cc07802cfc7006ec2f0f0263e0cf74b252222f6b4cf2d9485d0d2b559ef8c6ff79772248906a1ebbcf0f86bde55a8e54235435027760ea2e1643a1db82e08ade190d2de78b21d9eb20bd382d6a12d93cc72aa3cdbe8d4244586a7ab3b6dc0625806430d61fc64f5521e1fe425be53d690e449c769981fe21e034f0eca783c87da96ddd38dbbde2976858862f6e48d6ebbf989e6fa9c26ca489e60120aceda76521f547cd9444944670c87a1944d4036ea6e461a8590e51876e0ad9e3fc4b24a356e8351f528edf2549ecaffa44910b075486af37f)))))))
(br 178
(br 127
(br 176
(pk 5 15 0x57ab98d222b82812ab1129ba73f92c976b82aecbeef)
(br 161
(pk 8 30 0x4f03c1ed41fe62e6aaea38aff31f5251340cf56b1a8bdafcab996cbf477b5f12468e87294b5712773e6868fa0a2baef8d754d9f9c573e70ea22c8373973afa0f1d2be9b778745a873ba666e835554628fe69b4f17dea2ba7a92701a9b37a5e55cfa2892b9a845850d649068891b8d48252c32751ca26819ac7d3e74d874776f801d7ff506aaa8d574103d25c63520c4f03e197a6b178ca276ba3c2f1033541a09be6571aaa6c5e435b7dd46516f55d95d0d1ff40dc4aaa8d0618e4dc399d564bd15619dd8a40e34869e03a062b8e51f44fd207f9d05460191eb22f9f50790635a69b2789e6e9d4fcfde7b8674a370f49e9b2f7f)
(pk 8 35 0x35dc628f195c6e41929f41a5acea2ee35e0bd803bfc826a7dada1bf5cea4634270ae869241ce74492a5361aa0d01fde5f0d4a6394fa0d2fb58a2fd6f6a936624a6e2f084a4608d4a60792830045669291ecbc8daa22585365f17cdd3ca36521af9bf5b6f515c7b5541a0804777cf5c06a6c0323c6f030ae15d3dff7da1213cd6489305ea4101819eb574f9adde3d8f69e5e289acdb5f8c7dc68d46e632367d0c277e9940e17752e34da8c076b1797d2c3d4d57c5b7fd4717c13ed382855973b1e992f71f4d64f29dccfb009848dcd7225362d978a746c95f5225f4b8259207aea2f1ba46ec2eacf31926b24a7a6c0300f2f0038d9f17c8f41b5cfa2f874dc8d0eb1d39c647a6db60a2f31d15df6897006a22f92d70531bbd0d7f)))
(br 122
(br 161
(pk 8 23 0x21e46397923d561aca4dee0d41c7dde0f858b21687b523b4b9e66c1763d15c15d7a6dde68b2a05be6c4824bb15024c4be5eb777688f3bad46f447ba3e48bd21d1e2f7e63b9640e372fa6e186f445a670cc22b309dc7c4b88f03b12a5e5d43e4794ccca2985f0697c33328acc506ef6b056b259370de195fc8d0d218f90c3ff3246397180e8f05fa8d53c59ef2c9132f5368dfcabaa52cf4cc8981a3ba8811a0d031c82bd55941c328e5ec1e91a1dfcb23515d7)
(pk 9 33 0x2d50e777b84eed2f5ea5afe82cb50759a729c771a81d0dab4273482dfa06877afc2bee945ede42aee9f51d73be62b01add431ba3c43c33dab5dae32d57a3a98477db11f092cddb77177443adb425bafd012ec07db63146d48f7ee28774300b7416bb5501adb318bd00aee1d8b0788dbb43a9c17ae15df31280a198c01a3b6d6b9e7e8d25947d394f0d095dbc8053c76a5c56d92ba1a0121fccab738d507a1dfaabbf8be922f6b989bf4342bb171a12d73bbbdda55aeb9eddc25d380b588f09e8f865b6129156da9cd642423dad3cc724dd3510eda358699e7b36d6a4f3f9a8580fae1a856182db7762ec2c5e6bef3d441aa454b3de2ed578340c66f7fda0f27a834677bd50ac903859ea3d206d67ac300a520c076da182c9f9293218ccae1deecc686d11f1248690fd5ed361383b1416ed719573b8fb1581d8ce97ae323c54be52820b21fcd9e9b778bd282b01128f83e00a58127f2ea52872fbbc6a82dd17907d5c6ddc1aeb9dc3567bb5772e6aeff38bb075e87c0ad2b9d77b1472fced3749bd4da4daee2f5680f438584e5dab68925451e09c076c0701d1a47a6cfe947fdb1541fd1069dd75008662f279df8ad723))
(br 117
(br 187
(pk 9 25 0x25c40ded2ad4b59f1e92e251f2882a4c277ea34ae1dd1eff9f3e92461f5146c345608f1ec3c6b9243d3ada0ae26f70f84f4729ca43ef72470d83c09ba5cd6b84e8d49bc803d29decaa452f7469770ee8f14c1e43c105656dca248deaa491c6bdc8fdb3d5fa47e380ab7639773e8db5b87d0b235a9887d8f762db47779b939a7d447d01edbbebd2a0cdf510fbe6d36d9cd1a13a7cc4970afe4f03b927b8e8e876b89ef9c874782b23e8947a66468ee971b8c42aecfe1caae92ef149ed1a57195766e22cb58721d1e2fa7db90fb623d050dc7aa2995f9e57b5541ed3129c96f1309df31efdce6478158b5dd3e5bc3623e1c1fc73e69fba0ae25d04be3ba0f43aec91ebdbb4cfbdb5229b5436620ae77a70fa5186cf9f32ea62ab7baedb6a47c2ebae2b4782eb6e8f43556614aa544b6d5491c92369d6a1f0340a0acae47e385700d149f477919f3628325c534e139be1f8486d8fa46ffa4505ec8fdd07)
(br 177
(pk 5 18 0x5a6607c2eeedb1c9dcb5bb7920d1eed0069c47c8c1d3e86b8c47fe8c53cdb7f)
(pk 9 33 0x10f5f14ec751d3d489bd4f8eeffaf9f5245b41dc600c9823df34070a1dc8f1391a6bef38f1c777fd3b44d07aaedf4dbf988b4fa6dc48ac271b9b615f9cdf0b2484ec77cd2e4680f25dab685dd29b7c689bdc972360f09c16bd35c15f32f477aa3154aae9f15fd5ba00456d725d312afc927751deef56eb8dda5e98e15fced447fe891f7bf98ec25d5be91dcf9af573774b858dc8ec283b8ad24b5ab9f34b98fba0bea77bf8db158080fee3e09cd73baa9d2bafd802078ecfefd1771f454161a4f0ae358d7f3a731ff394e273e606a0609f14df1f320c1d842db63e5391d9beba97aa739c90114c17ba29e13ee23fb40be316af9a94f97a1e8052802ed116f99f467975c76ee7cee692e8d32984eeb3aac56832f5471f5dbea2ebf70d1b96a0afe6e31dc3aa6255fb6d846e7ce4bbd61cf57f7e93c7ead4fea44587d448dc9f6e3a625a848d4b1f6c2cdb017936d23dd1b64b4f8fc3cc743d6b1a1b79edd7e71b99647da09e1af727c898a9bd7dc94c7c3d00a57127f35d7a48e1dea2d97de58a38c0414837fe93125a1ac73e9ae4af2dd76b8d3efcef77125ea347d439b6ff54b5b727807b7fdbb)))
(br 112
(br 177
(pk 7 17 0xaeb71165e8571f434c69192343db5681ef5559f28c4561d5b613c579eb9d2e2d6184ba53bd382b8329cc22b41fe8a77ce2f564b23e2b31b6c5d61a89319fe460aede086dc33e75d91e7f314ab2291fff90c5d84c7cbe96e332e7918967c875a62fd0a539ba6366b3c1f0a1dc5646bb148560b6e2c8fa1c14c613bb5efbb9067d0d07)
(br 197
(pk 7 22 0x7c2ca585cea7cb3ee9d5298dae7cf1cd7f2873f804072decc6806867b6ad12b6da68353ead2798ca68d009fde6465afe891a7c3fce84efd27b1d6e531e544cc41303e18c71f7353e1984e628635c1d67d56d7ea1b27bdc4a536f227a9061a46ab03ab4c6d700b9a6fc597f7aa51ecc60e971ef6c4be39073c04cc52e86075b5859eab41278f95)
(pk 9 21 0xab92ee6bdd6a8295bba1b4698c13a34048dad2d5543e9e5a87c97c7053f9ea36df300a535aae2b235b93184e4f7eb74ff2323b11203fd8c707ab90f25dacba8aa1ee9df89f2782d8e0e87c129ff4b3bd529672eb4e87b8d6af729ff43e968f13b071f73b4a6b8592d0f15098c75d56bb67f51deeab555907cd6b289aaa7c561393fc8572ba1c7a53eb82bf99757ce55d8dfaf5c2876e9f3bf38bcbafabf4529f230771ea5ca723dea25d8d439dd3343d93f94e4be393b27b1d1ab2147f2ae19aca1e8215a447a2242aa49f6e12bdc7a8991e3e23c2f621f07f09f63aba44bf937ef9950abcc13183abf9f647e388d8ed573f84ea8bac3a35fa2a8fa469e46a915b1a94f3ee27db8aa4fc29d4b65e0e94ad4c45d47a9f27a3d55ee4badc0991e3e2fe998828f0f92f8e56aabf8333998a264b8583c0a41f57e75a9cc5ef75509d64448a92e7f638f947c8fdb21cada77ea34b54f25cfb0fa939b8edd0eedb7b9f3621f47975f27d93edcab92ef70981980f29b725c283c3)))
(pk 8 25 0x21ecaa8f552291f2783e8f03fcdc37e74b7aa62155bc3c81cf8380f361fd1e91aa9f447d687da718a1eaadd5953f1848eae879f2a8c6e5f3fa96fae6a0c394f14d531ab5569f3153c69c6dd0fed9bb8e01d9e159ddbf312fa9b1cb8d0c370098dc68db207c563976a9d6e62545f4541d8fbbfd553d49f783e03b2f31ff82b23b2f1ca1ab4c4284315b6d06acefa2f0fa7af7781db7f0f016361a14952ba1cc677399a54681231b215f74b3068bd3701c4360e3d5946cf81f2fdb2cdd96efe299ba9f07012dc794bcb2038a27c1cc68346ef22f246db48bbc17c6a3ad8217c1689a476ea767aed5622c02632a98d77da7f20f19cd0d6e90fc8260a9e76a08049237ca6339ad5061562f2bb0aa79fd0d5905fda26b)))))
(br 167
(pk 9 28 0x1e8da35f7bb7ecef19957111ae1e005b96788b7792952ec267df494e67dd89ee6a1e022defa453cd7c076e82db70495c331603bd4134fb58453d7488361eb34d2aac5b750dd2ef317fafcec505afbdcd71f5d822d45a8ed77ed598be2487d13bcef5f4904d679e1437dcf11cfcd2335576e90d570197aa305652ac7dfc0a7aeb853ae16aabb513f94f9e316aba09fbb7cd3f48b518d702536baf438699fba49099576ea1a22cf94a2158b416dc3f1c4da511ed6ed513f8aa1a7a116137cedd0256ed622d824ca2588a5e82e8e1337e878bc6d63b779b5117d1ee245486e78b70b8b03f75ea46f46bbaf799475b80ced04f6c51ff280f76a56f2dfabf05204e79472a076198dac79e99f69981f0af94b37900cf3e921a8f0467857f38c5d807c67a2c7d9ef6c5b76ac653fbb4135581feabfba717d05f35aabf7fc134376aadeacf3fb0488b848458a4ff89ff645f48bc0b62d5956c467ca1d3768e0fd1bb4f71176e4d8f41780cb3ab5a66baf1770cd0ddb3d399094dc3c22c3efb3e7f251201953feb37487abfcffe7909ed3e555a8c5edb87444b73d8bd1e9e6cf6382dac9b153776b2f4161333c3e43fc85213b75737)
(br 127
(pk 8 24 0x468c28a8acf7a2dd3300900c6a9384e46bfaa98e9c0cc06cf34a0d1afbc5e5f0d71a7b1167f179ba56bb09d1e2781c45b5dc491e6317d9a3593de46b938e21d398dae22d8e53fa8be6c23f3cfa0da7d0650786a4faed8c7328ae749bd388fcf31e93b0b5c1577fa358c4060a117da0bbc6d2fa6c0e138bdc73e15c635a013998d9edb437dc47d12ec6eddc7709cc7f8aeeff9f2b04bb5c6fd5a9943ac2867f1166bb709e86aad39fdae7341a47bbdee3bc1c9e73ab8da77cf928dc9781593e9cdca56bbdf4f79228e9c45b5d5f8fa368bd55248f8224ba45e5f4dd3a5c15b6bd)
(br 121
(pk 2 2 0x10fa731)
(br 122
(pk 9 33 0xb2da7f712e3f987f5bfcdc68a5b6a8ee6b5398c02c5824a787116468eb6c49013fe78c6ad752f69c02456eeabba4271baad2b71bb4bfdfc96f2dd6d98cf684add76ca1294747924968aa7625de2c7f95b7716ea39fcf954ec42b01edddb92f462c67e7ab0083bd00ad52dbaab6ee13b4e8e8f7976c38576b116db0e9786edfffc7f2f7089f5517a6fbd21d76ed05b1d729d0e5da3dae6b228deb9b7532b08ee53a788f375bc33f38fcf571f3bb01ef54ac9e368ee7e70b32d1cf9c0263fcf95fa8f3182b76aa3701e13a4ade1c84b588aabf6e28fe86637ea564b8dd8556db678bc45d1155ba13956dbee5b525c69e0a81dba6f5898c2c62d65debb772eb9e8690907fb776fbff08efe66b4acdd091d115f28bd438da7ca3bbfe826b1ed3c16dddd22577aaf7557f84409258eedf5e5bba5684bbcbc275b4bd493bd51db3c9e5de13e57fd5fa1d585397a19af093c8af98abddabf614335b773fa12e9434df0490e88f8afeedc498d56c12c26531fe22c254bbf8759e5eb6dbaa27bad)
(pk 8 33 0x146c70bf8cbb28f8ed721b4e43545c6015a9fdb6f9b5d8f8415b29be90c7f3c51d4f0f9b04c214304c393d44871f4360a4d025cd0582b1769ac0175762c9787a395774256a63bb2788f3b9fc877caba88f03c9ef344b9b96b62db0eb3cd77313ff2304bb737ed842a827ba183886571c2ad603b1c5ea5c5e63abb1ce63c3c8ec9719957ff8770ef0e7f634e31d1de78669176bfeaba09167a957410bc0ae8f0ec413027f617ffd1e4256dda25c8b7eb8ccfdb3598d871487f231a20a27a8c28d5c2279fd8db4637f8c7fe53978fe14133c26222d6d519e530d125cd258cd57e0ae1816530d21897f9a8f3cf743d3a512e868787a62876b2ac4bddb8d09098fc910eed7ccbe9b09d8b794ac15c663778dd6ac4c7fb9a652f566c21d6b88bb7))))))))))
(br 160
(br 162
(br 110
(pk 7 30 0x8346a7e7ff424ef719d37cfe018f379e3624d2f64d471cd72ffaea83411655182b3cce6db5d403199641c7941e8d1139a989f6b2aec467506812ba94f88b3c50e7d21cd6940ce1286ba926c4d26b2992cd811794db31e518cadae55834db88d897fd6695aaf47329505cefd881b51d576d8aacca39b41a658213ed726ad37dc7593781cc5ff24e7a32889cc9496535d50733)
(br 114
(pk 7 20 0x53a196f5dc95efc07b5c9b829320c684589bf4a08dd79adb665d7746b7a1b7e017baca377d250cd1ddd483470a70fff11daeab4cf7fc493bdcacc2915a76292b6d66a3cf4154f58fe526f0b77)
(br 188
(pk 7 19 0x1bebfe49112080c448812ab992a6eef961db6aa534daea01c760cc4499d73a93df7ebe6d1a8751d26417ca8edeeaa2ab62c82ca933006f2074eca6dd1a8669b4996d091e8229ea696465ac8d51a1ac8ee5f40799527c44f48962cb64d5d6cc0187ab313648045dd5741830afca845ff5932a76dd1a9acbe94d26b33283bf)
(br 82
(pk 3 2 0x41c72a65)
(br 88
(pk 5 12 0x8219efa9b7162ff8e63dc1dd1e71a2da6b771330f462879e90fbf)
(pk 9 30 0x5acad33406272b595b4e36b3d4887d1114d552738d5d0d0e642911c727a95b1a47cd5ce45513fa1d0c4cd22a4ec580c44973b1e4875752353446b7e6b82bfd5a8f32250f2b0e950775dc55cafbe8b55529b7d4e7f13d2a94ab24064fbf290d5ae31953a7ca94ce6038592a07ee01fc42bff620886295a97e513301cd8546bb9ae3dcac0681bfec54752ddc3a6ef5722308732030eaaedf6344cc2a1d712997ddf8660d84828f3d4acc8de94736ac7229fbae7f46d9c330551adf4078aab94adce80f590ff1aa4066fc743cd6a6f6fa9dfa6301e2a1d7fd65ed8b6c26dbe3bab5ce80f5943b1199bed5cf36751c1175d899821ad0ee20958a529ebdfa636baac91776fc6a8201ba80c2b90eff2804c6e6b5dfa8ec1fe549b43491d62a3ad84aa381c77f97fadc2545faf62e4ae0343b5dc66e748354acedfaac134584454018f433bb935944acc4ca032fa198abf11c97222d3603d47328756dbf93212826ba6dfa83d6a4a455fe5b3780eb57ebd879eb811a30c0735252d5bc32c671efa5588228201c1a35d8a880ffa911a8749adb41b25bb8c788088f47dd771a3aae6ba8b8aeac741918f7351f44a831a02199383))))))
(br 167
(pk 9 26 0x6f6beb6d96d0959daf1d875888221ff1d94b165594657674dfa0d291d4b387bf280f2af24266eb019f94b237dfafe74b7b1d2259e668db2884f4a452b799bb56089f113d455dbec735258208e664101b7762d0f08d4065ca8e8ed26b3518debc83d675a6b1d75e2af096b9d9d31fec787b777e501e1d43d4f58b4922c013a4923301f65ae32b78023b3a0ff65295a82dbedd08b32cfae7197165aa3c848cade8a30b78dfa7631ae79ac9559d4687cf437a2ae7112012b529ed2121becadeed59866159abbc802b9c65735bd577688959d4692ebddce6ba4154adbd8b51ce33eeb98b32d918e9c613295010ad5de5463d167225ba354951bad04d601a6c57590ccca113d344c9848794f84a88b21f0c95f5801e14359ed2d9faaba5613edbc9db44feccc114dff87f518247a7c45acdcd00b7735806c70f53d26bb4f7a71d0b759ab9b9116256b07f97243d1edf985bf31e2d0dd78ea2d7476ed599bc035f)
(br 127
(br 108
(pk 9 24 0x31654f49a1d1477e50eb6e8f123c65919aedbed734111bfa3d30653b796ab3c729c833262c635e8bdcf29d76edb7f074cadb51c336b85704b727563571eeacab84556b675d91e56232a5663183099b98c4ae28bd81d1b898220f54f91bc7d4a55eb1edbe9a707d274c118ba66c7956c1089cc665559ba4fec74d3dd673e173bdb13afa49a9f3caabcf4a39fd65c4aba74f9231ebb53d7ba89356c52322e70ea97fc9ef6a0ce265e96271cf9e4665b41df8e2abdd7923849bd8f6f0c863dc8d8eb27f734b357329c50688238bc21ed8844cab6acd06eb6389b0782df8b6b783c2907924d990fa5b4194d694e338455ad94f847d9f1be350cbd934c48f75adaa3ae48b7ed620c81eb9f56679f714d696d04a75e9bd3e944ac26f41a0f2889cd6d77345)
(pk 9 30 0x20ba634fe266b541ad774f5bc9d76b45af2d4ce91ade7f1bf4e7dee3e90526f7071060c1b3ae8c413fcd80f6bdb9a784828345515aa0f43eb61106341c0db5dbf41af762dbe5581c574898fd6835149a0d036d762b7fb634dd336f69e9654e96033b7e0972110f4dcab4d6839b0f2c186d746a7adfa4d06aabdd3caa4f5315753aca89fdb6c720c7503b599951da083fd57adeec27b4db99ee0ce6d84e67b4f46a949b5211bee7b28d1c72a71897d56aca89fd4eb7198393622aa01cf78d9b6ba7bd69f26c533ed6414a32a0db3610188367dee01ec53e9cd3601f11aeb253a780ec27f4fa0c9ede01bca44c2ca46d182116fd26aaf71f49aed35b8ad93e2366c9b0700d06c548adc6f6555795101b34d57076305663dcf44fdf8fa6b711d27aaadfadddaab41a934194c52d668b7fd84537ba3506b98e6abb7e55e0cfe9eb6d556e0771eb250c57d0189319bb5757fdee8348b1c3a4db33fe19aad6c3f3cf80ce36bc1947089aabc8adcabad9ecdf6d88819d5a8b1c3a322dffda6faf1aa8d668353edf9e6460c9))
(br 122
(br 188
(pk 6 19 0x11566b76b97c16dd1120741831a9fe88756ee41ffca71d21a44079f298cab2addd44cade26c91379a6ba9c3aa31d93fc491aad269dc8893299)
(br 207
(pk 9 28 0x2bf6f0a4026ac32bdc14ad1a046538091e1fdbcf7aeb762c3a87f4a379abad4e158dd6f3dc3008f586d600b18df47b5d886f7f1cbad1aed5b91e3debaf41c7ab7f1835879dc15906e69edae498394d5d99c676a5603dfd8b2f6c8650f5bf049265f62d1db5dd6915941ed90ed7a39cd46eee38dbdfa7f2f4959dcabba04ae711603c95d916a112020ec5a0c0715845024bd1dfb5bba8eb36da37440ce0bb5245dd566b75acd267ba7af316bb8758790446b7d0c1d3ef759b8d49b6d771ad529faa28ed5aa7734caf771acdbf28c3d3e836e8f4d7a396aa3bb9477bd93dd46361ec630f4175b7cd993ad1a4ab3498754ac558cdfa1eb6daedd4359089ad7c418758a8f0f1be2a9f1abdd5f80f7ea9dd6bd24e3615916ee9a56856b229fd4fa6d2b3180588c6ddb6d71230d0da887a9ea0ca49efbaca7dbd4716d234e14b1e6a0d7683b7e3db580782a3a6cd66ab3088b723c9f44c6752253316255faac8f292b4953d77af2525b4bb86251a835bb4c1fdc2b62b392316ba0f59063775)
(br 177
(pk 8 27 0x813472fa1d83fc2ff103c5ee2c03dfcdeb9cb5910e845052b329dd5fbf4fd81b5c72ad31945a1c448d56d62a049fa2b1941182b86012038096ade3f6aa4d65e4de02d49bcd5acb5e2c4813bb8de4fda8458b31bf41fe9a3ddc686012b9c0e6f62e30604489a91a8a47a1993e49075b3f50e6346e29faaa2b29eb4deb282c419a08fe0e5cb770eaca56a3935b68dfd7904221e875472e52bdf9f97b5d6835ff2f5662247e87f972dd0cc3d7baca8eb327fac0ecb75)
(pk 9 32 0xa2e12876b31be45b04b6d654e0eeb9718a2d5770938c407a09a88bab0caae5631c5a8e2a81caacc08c3319ed1fa3bd59d9d116f998deae33e5195aa1c622b6bb16046c12db41a56a3dce418fec7890937ae72953b8d82566db3fa8e03d2b1d47f28b2c965fee702337bc87f62a76ba56a3b171ab70eb3d35c9f6f53a35e4ebff87543c6a95a8e9a13e5dcf6112e75f4947b1994e9a4fae78253c92e737f1b16da8e7f7fd2b0d54e92f726c7cf54c67f490f95dad393eec58249aa3d5acc5cf58db358347fb21af15b882d73591dd43fa7cd28362a737a8e1d5c57c2da1a7dc6a743aac696d1da26189311a7a489776bb8ce97246db87aa45b69247dc3dcfbdd7d49907246fc3c7f5f620397c3d91e4aaac4355c97d149541b052b00917c7a4cd9ea0c23506ad49addc6516010f52644075f11f0f11ed65b953ddbd89776eeeceb6c0739daa5587a4c3d6da3b7353d2aa350db662b9d0f0ad7c8360eac27caa4be741addda6f2fa1fbf6091f2d1ca731e2152f96d356621e312293d3c14f49a93ff1d))))
(br 177
(pk 9 33 0x25654556fa1d1e7f39a96e866691aeb48a6f596256ffc65149ae5603dda9e8dfd54f6e991be0cdda30c4aab50f6ffdc35b7a158ff657c10d1e63349cd026ab748a7f37b16ee2fc1ace3816e1a9d0549ad362d9ee7a19b15b4728d6ee27a0a1c07a764b32879fb060e4db14de7303f590482b94fa358a3107377323cbd7e465208ccac3ababae0d0a9d2dfb33797e543d660a565f8d8548ddf48ecc9fc2bbbaebc4299e66ffa0d9321f080adad897a453b4a9bd1b38d97e975597e84433db3d2ea1fe7143eee7ea1f1d048d18f59cd1b6ec19f5e299e38e8e62aefe358a4798e3a930cdbbe6655db61920cd2b066cb661521a35d6db830769d3408babd221f491e32a349299f416d90e43e3752ea0e4327bfb16315e51d01f08d6c5616f2cc05da41c74091bffe3f99534b335875264d1e86bba9758f6ab3e0b43dac1ded51a47b5cca8ed0ecdfcad05ff7496dda832a154f1554a1e812f726cd80e0222b786f7b7f1ad0f88afdad4e3bc3b135)
(br 87
(pk 7 24 0x3e6fee6adc6c489b7951b56c14f8c5345cd5612cf134ce46282947f33a49b70f5ffd70387af743a3b6fa836da8ec28d97d55d6e6a2fd98abdd646599fcbe6b20e3efc8264621af5b5d85b6832cc3a46325f89c300b77)
(br 187
(br 117
(pk 8 26 0x3143c557b525526a30676643fac4a8dcd81e9535dec45a0d496fcca8db8e391afaf2959add748def293d22cce082adeb60aa461d5c506f7b6ab90682ccdbf066ccdb6dfbd967d6abdd471633ec4cababb522c751c27116df5b69db0adc7b315b6e8ae6e5c4633b975aaefe18a3445b6dd66546ca98f06918ca7d754798e41bd506ce1c3255a6e0b1c9edfafa01dbdb6627ed526abf6151dc43d63966dfe6639a1e5b0f4a846e661587bd4aff048cb10cc3adc795bd66a3b6d493f576b)
(pk 8 27 0x113a70eb333fb5cde4ae22a95419910f2db03aaad1ad29af065515e223dbd488232655206d6646fa1d64e687a0cde4fced3d6eab4bbb10c92b33268cc2aeb62a69bf93d890fc7418381d4cd98de476676c316f237dd22ccc23ff045468355687aca34620ebfd3d07f8664deb20f2abf8e9d8f76d4362b8f6fe46a6d3c6fdd46f5f47bdd137a681add141775b46445a0ead8eba9960d0674d1e612fc8838b36adb190ebe1cd3924dd18b601d166c5b2cb6c66faf2a55f3a621987266c88d3d6b6d680e0b4a3d50fb71b2bf11b8d5cef2b9d3625ba9d8756d88f835d4b9e45854e0accadea8f63b887796ea53bfa468338c676d6f572aa6cab0ee348c9f3e2cb122994b631eaa066f612adbdf8328cc76deaac741d9c1))
(pk 7 21 0xde55955b50eab90f8e9b8255df803c47d3580e3edb934e2d6e2b73f5fd2241fca0e45628df438ad0615469dc9e3d808d6de01f33932ae7bc120ae6cdf9f42a9ac47ff8999cdbb4ca47b14d71b))))))))
(br 151
(br 125
(pk 8 24 0x8137dd9fc3a46e78668dff1bf752ba42255c95482bbd0d867141f37bf42e323fb3d0dc091a54dd650562ba60bdc40aabec3392790b9923ca4720ae9779d2aa338e414a5de9504561e410f94dee4d77b8bc82e665989c2a35fd866811921e8dbb489ed9995705ef18ade2a46c08ca1b8207a3f54fd05deeca5bc6f32151d2463af37a494d0a8f41f07d4c0cfd451f3bfa05548f4a31448d4a559a6ec731ff4f5f74362e6a2d8aa05e415c526520ffba785dfda1f1ab35eeb31587)
(br 167
(br 121
(pk 7 19 0x52ae2fbd994158ea45feb17e8cfcad779b24fbda6045766e6f0df6dbf0e9b87a8c6684ebb493a7af70acf26909fd02e39eb4e6386e157c2b0c74f97b92a7a35eb87865a75b137b65b3a7bc4490f4a9162ca74d638ef1f110e8d75736f9a6ff3cdb798f50fb5a450d4e79afe1)
(br 117
(pk 7 16 0x63f34ab854768498b05ff099bdfac646e2ef7767828f7571e6cafd499ee03ea539ebfb84655b317082bb42246f57f50652bf576c250d99a040b9e4fa6a9d8e3e3f3854f9efd619fd0ca999d74e00b7c3a7bfd936b9172b64de141a243c2966676b0280aec1937f9913299a4576a3390c94f34b90e966e982eb02fd80a949bee41055b6f)
(pk 9 25 0xca7cab7e0aef7d9bf5f2efacc57b1461b8790fb3487806ef818ef7e95527dbada67b29cccb6b4cfd33c10dd8ea283241726fea424b933a5ea9d2999ee854fb2977c3d769317e45ba4fc9666eb30a1305bc55ca8cbac375db1dd69ed511630fad92cadbecf5137c8f3c7810dd4e815f2cb1d24bf998c7114953bec65eb47677d5cab8e89c55ec80cc2b281be60c66e81666cf59f5ddcf5012f47cb349f373665f5f65d8fb1d659e7b610e97cb74427c069ac71bb0496da6ff93e3afb2efacf9d65bca390259cf9bc0ed47acb659a53afbd57610a6fc22e96665f7794eefb822ab887b7d987d54a857a20aab992ce8c89fd8a5575f2cc9fe955d5a2fb0bccb3676524bef3f452cafb0fc24fca0a270287a338750f2fadbdcf78600c552bc97fb771932a058eabb4fac1975e99be08b32b94e66dd9b)))
(br 83
(pk 8 27 0x11f8e1f438aa12c2c5aae397ea06f71f48147c32caaec29a439189eccd263b205566e48d49659455a1a1e0585571d0ab1bc082c303cab4fa0875bc8d75f111aca71cf2361abf21dce83208e8ca86b92d84e35f78e566919ea91e151cef758f985d695a3b51c1f869a75d5cb28f01985fa27c3051b91e013259a18e5de8d20fac862f7f282909adb22f58f49c82027589c5b6b3f50945218e837826b00d66937a8e5f65222f7837457141ac540c27eb3bf3c27b8f5b1d035fe834f6fb6167874a5de53f717cfa419275cf8caf52ade24c6bd5c613a0cb2d68f06f3732e15271bd148f32f3)
(br 76
(pk 8 29 0x30a8c2281c92dbbc35c91bd458ea723d0979bfe31d58d06648446f8d057fd3d7dbca99c4d66a49cf155ad76865b778d766810caae031afac89852fc3c7780d57054f96dc479f5a1e871e70c01bf97f80773b1c79e7947ccd9249b7d866e69ab14f7eb13784067b8362ff789c6f00c9135990577d68f33bd8cfa1ac3dab48bdc7d4f4bea4a25f2977ee8224c893d607756ad2d93f462da993f024d32ba41459a9d575f9b30b893464ca5b41ead59a4aa80c013526f3ca53cf303fbd0d4573b887c5ce454accbd77615d345fc27153d5cebfb2d80c6b076613ceff6fd4635e794d8e77d983377a6cd6ab8502a902c3c4d55d8f25bb64357fc030e46b3643d8c7d6e89f5f4f23c747daf8bb866dfaec8d9f425ff75a4a0f33)
(br 55
(pk 7 29 0x2ca1eaa5506ab74a764b29833159b1a8fa3cc6a536b30f9156d6c637a1e8755299903f663577a81a0d2e5d23e96d565323eedba0543e654e79b3dde8d70bfe1d9243c299c59929bfb06422fb299e65f6e93f0a6e8d4493d64d93d4855d647c3666ef)
(pk 9 31 0x15b046e79b16b335bac1582dd6664faa759e7ee418794ceba232a0a51eef30a53a93af1c7580c7c81920531d2a6936aa2ee9f32b1df6910cc2232c16286a5493763215c159aa6dee15a3bb58b418f8332499e241a4a0bf49a7df119318fa967baa9be1cbe17756c5a1c96be29e7e4b8b74723515252ac9b062fb044dab92b319b6609f71f5532749beea032568d318dc7d7cd8abab6c9f353f804cac726877c8f64f2ad4c95d2dd518955a54be9b628fa4d919ee3200b78508aedabb6cca32922a0ae2afd76c524633fa27f123e89efd5de3bdc9b35a7ca6de6c66a34658c3e7f72aa63638fb36fe2ae6f8ce202f327d501a7a5ca1eb496f72ad7d3b4db8bcb1c3ec52abc87ecc8346ff9030f2981980d8ead0f94c8f59bca0d156b03e9ea4812f9bd2822aadf976790ac9687311d584f04f348935c64884c92e56652e6a0fd8d61493bb659999c01812caaaeecb64770f4db3f0a0c3a03e8799c2830e80c43f0fd99d0c1479f58168b33297799d))))))
(br 154
(br 167
(br 112
(pk 8 22 0x62fd9f7020b21c3cdffcc2885cf5b10f81113adae9301a9ccfc25399006f23519ab83d03b4c1625f2df21e56b78d5e5441611db27cb306bc9be11a307afb1f1e6cb399bc22eb20d0b6b14e6f3254619f16c3ee67f408758ecf912b5cd7582c22bb9398893cd8e6e4de03c3a0a256fa8cd6c4b243eda0383fef0c4a2b2073e05b70890d6ed61f6439d2d184b3f8a4fbec22b71ac894e3344df41143d9fee250a5333151b780719cd1662dfa7d5a5f5285bd80e7305844ab991a8ffe4be8178a2c8fb3d8eb3915112b128d6deb2cd0d42dac7313803b72cd6e351126b252b7acfd62a2a3879f6115be66311ef4e326b1105b3cad5)
(br 122
(pk 8 34 0x7bf5a9d846a4a6b37b4d8a6c5b56ac82d545ddd66b69f7a4cbffa4458c656b324f7e5cfff0222c4b10eabaf37b6cbd5955116dfacdff2999ae1e15c048de1fe30a1e95c37ca77e092d585574da0d49b7e6b37b9a0ccd16aa22d262efde3bd8ae72549aa88b6092f4a670f4adff6dacefa21eef4f5220f889de3a9afb5d21ec76596ba8bf5b6c59bcf33e5fb1b757ddcfda38edef1e657748c2df0f186eee72ee8e31eb2ae459aebd1bec819b5bae5655f770f8f337d13243d223a257da7a9375c086f50cef6b620ff6d87d66a25dd92f4fd437f1bf746f1151c3a08c0964f3378760d5f1fcf32efacdeabe79ba117599f3e7d99c0ebfc3d7fcc43df7a7a77a503954dadca3adb7e93cb)
(br 127
(pk 8 24 0x1de3107076980ebe77d68fa15b3d7726cb74e4f4c93d67accd42b545b731ef7d17cbb4b4a51638675df77cb67a7a9f6ba1bebd49c5dcc422835b64b2aebf261aab47d0527a0e6b6dba6f72044153f136792acdea32355599a03a7d73b4d26db1a8446b1ad5c67ec4fb59da54b6e95fe930f49362810899d0b69464d6a77d829958e6727e8c133399e50ccaa05ee19d7cd7a8cadfb2581ccb25b70ced6659d26af75a8acd8cb9b39a064cbb358aba4bfde37cff58079acdf4ef9e81dacdbb9fc3a54ef9f1ff3ce9a3c21f4b3f7556b8d5095b8d78ac2913d96df7bf)
(br 117
(pk 8 24 0x646f35c28168f0f21edf7e80a339b00f7ce9c19b0bbdfcbfc7d21f469362aabf589ae1e0af749a56fd48b15767f790718a3bff874b31165ea0463858b51de5543a54511af081c662a910ebffbb8c24f42993293d621d6ff2c4af7cf106c3d475181d972cf4997d488c7bf1c39954fb3dbf4d82f34f71fa6f073bdd0d972837bd57ec610adb7fd8a8eda6915509df33ec97bd44a33e9b3ee4cdfb1247fa2b9981665c36eebb09dee5ba5628878532b0aed9ecb3e99ffa0719f9661ddd0f312a6bedd5cbb0fb0d90db5bfec527b4643624e436debc87d733f6a954f25b83a7bdeb30ab7aa34de590f74efcaa6f9feb)
(pk 9 26 0x33d56fda69f49becf7ef3bc1cb79db6cb38a43ad21dfe6b511de0e64f751dd0442c61073e9366b37fac4df5d1819d2ac244dad0967c3c99bcd21f4e195aeecb32e6b1775e43d2867ece60c46320ff64b2508b6c3e9b3dca86627de26dee074ffdb1ca38f8a9379e2eeff9951d84733b2651565a56c761399fd9ee686b322bde43e9c2affdee4ddc0ecf4a43e6696cfa1a7333339f03b1f51dba5068abdc7443e6c07ef930ceb0aaa4c0ecfecb0ea56c72db6d9e0b3d3153ef7489133e8cefc453be7e8cb350dadd8aef44c94079b7b90f1f00feb260503a9c0486b0f85253e8aaf8d75f21b1f35b7e7ba55199754ad39fd896dc0a7b8ee526ad74cd976cb43cde9e9af2acfb15034d97d024af5d99eaeb4f9bea39eb0c37fd50fc72c99137f37198b647cc74a7a9ead64a2b31c6b6670d66dc31f5c20891dfaeb8ad552d9efdccfb2c2dd03a6c11b77f2cd84f57f029c989be1d4763259ffd10284e05a3b621e64732b61e56af997eeb7eb0acf985acb3849d6075b5d29f35ef7ef0c997d65b9b17c745b6582b9f75a53ef9)))))
(br 127
(br 174
(pk 8 26 0x4406e93726f9a7e50c96619b4681ceb37806bea7298676594ce69e27aab2dcd39ae755ca64694c1d229f9303d5f01fa41d855366a6ba517dd23a26f2e8c34fb4060ce8c0fde0f5dae933a53927d63795519ce49465f7592caa675153bbdac9f0af79ad36a33f5457dee4adbcd7c71beec5cede0cdfe4f4de032a3e93c6a076a31fc89c232dec74266dc89beb779aedc9308a7e4c4c95bb4b9279e4953356694d2497063ea4437f592ab522be7b1a93e4b229bed7bf)
(pk 8 32 0xde6b254d8fa4f74835dd7c06cf2ce0cbe83b6c5373249951a758d2f85f81199beb53d9d2964f893aae40957e90720d532afff20d0764fafa46888be73aa67c896affad8eb5f0196679eb2f53e111932c06c555fbc9f55c6596eb2dcd9b6eb4dd1b18eb06cab839e540cd792c5ba717c0691a6c07b71381980c22929e359313c7d3192d36c718eeca8c325b61127bfe5b749ac94551d8dfd667412afe11d1d73e9108becb61eb6c0322b09ac6bbf35dee7b5556b6c03299d7f69b518fa4f13e3375aaee9408457c6f6b5b86b4db187d455bf79de6a190c6675dff2abda6d6e5f1be05beb1dd654eb6148c65966b30fd8bef62dd52460321c09866d6f7396e958dec69291aae6575a05bf13807c71fca806651dd3))
(br 122
(pk 9 28 0x4ecdff7de532fa1e9fc203bd40793e563520f33863db00937e7bc985fc4fedd71e4675eaccb32e4cde5f40deefd451beedbe8de228239784d6bad38df6e17d0f5d9fddaeb6dc18cd114f0d9e76d1138d7323e0ff0c2b154fa1e3233d5b14d653a8f6c09969465822aa19f356695aaec2fed73aed48a2a953229f934c15e0467ae6c931af2fbcefdd0abad2957878ab01286cf5fb2512fa3b55c747ccc8fffaba9fb6e5b6c864751af3f5fcc611555d7b4b6928f887bbf5daced41e3a2571a13a1eb723b830ad76fd6101ede37d11264c87992e416b26fd546f93eb045ac5b9124dec5f43d29466ca7ef0cbacada84fefc8b4e75bbf2c75e5c98cbd7832eb645ad540c7c6ffdc1694ef43cce83fa653b18abd39879ad33db8d73a12837f3784f7e874c60ff0ebce9beecb21f5130d3928f7bb0ebc9716d70b126743ab530fccde561b1)
(br 94
(pk 0 0 0x0)
(br 117
(pk 8 20 0x33f5f2cc5fb3efc9eac722b58c2fed76531e26151afee668bb895fa6fdf8fbd791927571be4a64cf79a2811bf4eeb0f8ff8e9861d6b76c3c69b99138783131a54e9eb2e42b54ab461ad564c88f7999227fe04f7925cd71c984be5778a433f9de95547d9b6213b7f791535aae322bf326f2ac322a4f5c33d3e175a887f6c7b35d7691a512cf83e65409cd8ade250b3149bf455ef67)
(br 125
(pk 6 20 0x513292a3416536bbed26aa48c3e6fc216edfab291b7d7350209f3fd4167db2e34540f8ceae8ec8d11056b27a8f9bcd7c2a2fd4099045551ac4cf249cd74433543b5607ccfbc9)
(br 112
(pk 8 25 0x8703d6dec65b02f5ceb6283a4407f279ad234a8536f6b55c4555d99b5d6a638ae5db8c28d93919fa65b1dbcce3095115ac674258aab6fcc8de37d47863e6390fec740f81cde9155c640bd75b58adb7ec9ab43a2b7679758e766a3568746688e6c9aaf4e35a50ad19e05e55584dbabacc3e076e60cd28b6be8ad4bbf09d5285cccfb6b1ad026f913ad67a6110ff1a4aaac240b5b1522161975839570cc11813fbc9ee3e0787887d5197a664ad91e5282cd6ad29956444b461128c3e641f5694e1e7943f4c33266b92a1e15b6bf5ee7f2dadc4a3f067eb18078440ec55921ed643a77ef593d1d1bf6b157e9bd27441fdbc7d0c93b2fd5103ab4d6330aab554d6dfc6b1)
(pk 8 29 0x22f334f5cea0d3bd0682c114b2cfecef2aacd06c369f27ab44b11ebd307527d9988b113e9beb26d882d86ff0ae9f538f5df6d44c777348dad37a636b9158a01fff57e519f26d0dbcebdb11b37546f834eb1f1e537d67d3cb98f3d6a783cccd4c0aeb4da79d617262c967cf593d06b08754e75a56e9cc96620b3389324dff9b7792f334cd17708926c5bf299accce9ce65399c35a1bff99a0cc5079bcc465f55719d03a537fba49a7a0d5b1551a07619a0d699cdee933dc2c8def0cf37d69f6e8768c2df938ecc39eb992cdbba0d67458c90696d77778bb90d471931ebd303d62d3252d88b0590e6ca2fd53b99560d047bc3a6b98b0bf896c2a75da8aaf478995))))))))
(br 169
(br 125
(pk 9 26 0xdd3492c93ec5dff112153d735ff4ad8e818350643c1d9c57d12867d2598887aad850fc110ff79e0c847ef9d066250ad64161103a092333243a95b3c6e81cb17582a2dd0893cd6e2cb653a5486b9f3994c72ad469ae1ff53f86bc43907ccc4132354fa261746a0f065ccca8d6b279f616073fc8988332422cf2d9943ae6ba599867562a6b88b02e784564c506896ecb5918978c7976cc3ea826bb1b74666546b9f1a8b8623812cf43b89b815b6e3591babf4198d0e25cb4511452947c25350a8ba8dfc4525ab2b46a3286d06aacc5c51a5316d5aa41603c120db43f47bc2a0777b2ca4a39ee20abbc668949ad9e05cb32f8da8c27f22b1f6cc366a26b3144c64e33f851fd8f02c126a519b82afe32c640d24494aef1967946c72288b6eecb17719355112c1ae37677c986aa2e2d640dfd023e30b2b2c74856b088459936ebf05909cf0cf1922357f20c090919493c924b1177b)
(br 167
(br 162
(pk 8 19 0x74d168203c01a08dd66ec1d7f21201b10c8dc3d154166662a395a3b6542407b8df37fd3d5ce115b1ec7b95fe51ad367f0a24d6c458751b8e6c97788b0ea3784e78c44fbbe12823232c35abd9642bf74ccf39acf58072b5adecfefd02db5d64a354ac7d59d70d7cd80e1d73339a033bd274cef2a82a3b717694033596d9e1d4532641b73dfac0b41a3df8e6bb778dd2b3899f2e786633e523b1d5916f6cdb0a6d9f4efa367e1)
(br 166
(pk 8 25 0x3d178248b1b81df9cdca0536876ddc1bfa2e1edb5a81feca1bbb3a76cecd75132a7a2242b7481517ed7e734c70c05e36276915eaa255ddbe9448b31a560b765d977daafcabb9f3b7d01c048adb5cef99772b719da7687b0d05dec521e06a490fa312f59b8e687b1807fe92b1bd12190f2a3d8066fae768ed87bd4c6ca07f85a56d6df35c450b6477b280359bb53d87be6e37e500fdac5b677cae9c01816f7d319ce6936fc15ac8292c97d93f0f0df03526fb4f84480ddf131be930c7d39a65db01c7d4db186b461500e0e1)
(pk 9 23 0x7340339ae92b40e4595a6759988c01a31beadbb4ec070b6ebbe08df466cfed0dc550f113be4c1d257da9326e0e661be5973bb07f9cdbaf2ddf2b5c86fe9f3b733006819d93ba7eb0894ac8ef6c2a3b841151b7d28dbf7593337d22ceb6faebceb4de66666d67ec0e093ece905b7536a50f1169360901e8115518f403ccf24c0924e6a03d13ad7ca2c35497a845c77fa516b87b1c38e758ec331a96df5ea3ae6bb8c3fd0c512e31f4a58ed71ac3dbba26baf62a88ef2fc3d9ed65c9b949dc651d7db3f38459d94bae6c7fdf4ca71a6e1ec52d84599a4a0db9c6815963995b6a215add0eec20af9b8d524b6b2a26dc4cfef7c214c2d37b007ee2242a95f9cdca7cccf9a615f469f68cc6bff8fa0a895bea4fec3de2da1e6b615b472e9698dc339b7587b7480d7c45820e1af186a6b3f28380fd61b80cd331cf93e371a8abae6c7d799bea1e154f9280dd64dd38df4331ad5853b568e401cf838b9b9dbf17c94ef071cbad766e5e619ca4fcd05c1491b9932d51456007c3f8c2b1)))
(br 174
(br 127
(pk 8 24 0xfe2fb852b29ac85473c6916286f856b0aefc4824a9bb70add873eb2994b7e4a3527a49ac55768a3ad06d67353b09ebc6d40ddfd86062a914f495bea097dde7b5dad4060ea71f4dc91b1d9be97763bd47f1d77994f59330b9856e24d6ab5922add767bf98e806526e58a13bf54ee339a8c8d6b4149758f7bb2ab528f13ad773e715de129d6a959b9cb074454fc6e3904be9b49bbd96394f8fa1955f15d4edeb5ac1b19c65db295615b531f100d71a29c4286319f8c692455ac6b3da4abf37fef2646d3ac9ee5d9577a0e10a4abdee701)
(br 122
(pk 8 18 0x13ed3128aa0926be879c5eec93eeb1a80714933dcd9a6f74d99d3a53e8d29844c625456b3484addb25c83e017b13e4d0246a3db5bae260ccfb1495ba5383c87af94c9a34ebd3191acd4357b808a5137b21c35dd8649749b800a2bd953bd41e69759ac0edabdcf8f643d0fdd28a42ba66b0cf4b9a5321f3352692eb33a204b0dfe1d60839655a4575a08a9a4943aa7d07807bc4500bdcfeeb09d2259932358cd23dc1e67)
(pk 9 22 0x518a96dc66a19026ff01d36a3d35a9cd5ae3254390f643f0e08c46674e20b26ed289468f46b1dea42bfb95274ad76cb6141d100d5aa0b4c6f8a07d67dc872656b5a09eea403d4c9fcb0cd124e345348b99650efe16d23c41c15950f76d2364c860e35f59d78ba7245d894d615a2c961410942badfd361d1f5824ce31464b6f50f48a7b8f9ac55227ad969c941609038458d41e392544eac7d38f7a9c04e91c94c6e8d43a4536a300886eb41fd243e4a08825dfbc5bf703af6ba3075e6b9b21f6d0a41fba69a7d094394c87dd37f07bf4df609c52d585769b732ec3d3e87d5b5ba872da8ca6f74a298afc02f65ca4c7d1edfc253f81fde77a941eccc2a447b2a5de2999eec4c863bb0be6534394e7b21f88a916d4868735c4c0b4a5a808024543dd8f744d343ee8381f22a54d91dbfb9a2a6b07c566735)))
(br 181
(br 62
(pk 7 16 0x3330a75b2999a938bcc759be586f0ec81821b82e140850fad5b60191454c396873cc0ad70cf53331fe4c33cc54bb3cface2be430186f478c2accd6679a1cd69343dc40321fd65f49a7124f70596b33ed66e9018f3eb49948298694a895061ea264798bfd67d)
(pk 9 33 0x30c122a1c81e30fbdc01e75f19b86f84672c16e7705de3e9ac55ee899ce1e1beee052072dd65f77bd445e788aab65bb4becf75845875fc0622a1b2c6e3215805aeca1fdccd69d9a4656a8d3d8fe031f61b0ddeab5196e97dde730ef103ef6d7718bff687bbc7d67a926c14a3eb35997c4bfc45991f419d99d2540740c90fa539e864a47a411baf83375828ca08750c6ee356f33adee9d8063422f45abf5dae71f53d798ef9bb30f87a26fac3ea281283417a4a735b9874ebe25b11bd724eb3cfec498da36e88deb47b974a760700d3cb302c9533ad24e61600e1e77e664f49399a90330a012521d48b3353af8be27bcc02524925feb1e67b0aca43a86bb43d13018e23e6599d5c9976006c905bb1f1280c4b3b0e82d97e768984e87b72db3dadaf5257cce6ad7f0bd7f1f399452b53b2fb0b6cf95c465d66ba71dec962ab50d875e9da4526fb0e98d4e1adec6e63cb1580407608d58e6643a6504f96522fc88969c2ad65396cbe0194c991bf619530a93e088d633d8ab0ade6de667))
(br 83
(br 195
(pk 8 27 0xc22d0c2b83c06e966668b4ed94450a27749f09847a43ff9032600d499e37d3b63bdc3d86c28120a53566bb82b08ddda9343ca5ee2afd0f5d6be59f1845d9a1ed3dd7466130997e875acef44f191fc9dc38d7b39a00ccc9817ac01fd88b2324863ff7adb898030073bc51f46e43badc7d43949f09be39cdc321b08fad46432a2eb89d8161bfb5d6ae3616090ac076ba2b17bdcb1257a41bd6158740e717abe867ba29eca2c416fe39ef847b05899d65f639ad228373865832a1520f1d7228d7cca19b890f40b85da6e3fa046ec12ed434ac659b2dad5c6c21d84906650df0991567d053d5956bae20bdad47d4daeb96f3045a4a05061eb08763b66667bbd859987c6fea40809004876aceb1994837cb00aace422ccf1)
(pk 9 29 0xdcb67f2f9acad3982c3d1b9061e5f36de64df1a4967234890f4dab5ae073255952ea59d5b5864e276c9e8535aeac7e6923878677f11beca218551967046e6523be2667264334cc82649fe667267107924f4ae58ef91995040403f35c4a1e00f132b04997265fcf1fd99835826fb3dee9f613cd949bb31061e59ea0220efdbba7b1a415226c1cfb6b879d2547f1535c91943fc51cdb150340806ac7f16e16199402ab870a72d0503ff01dc4a4beca3cb4f5bf02e04d641b2b14dc0563a45e63cc0302be3f80f6d7d5c6cb19feca48301558aa34bfc421f0c0e9b08b0e08565bfe43d5e091d0575c83b500aea8990cdc7743eb8586ed408eeb5195d50e652f513db31f7d2d67c0a3e834861d77ab6bac6502870fa45f72479eee2d4773c321d2fa1dd6373ee0de22d4170b3ee738a921bd41d37195d5230ff19561a8e97d49f74a4e1e856269b5ce526bbcc07dd30da80488b75e596a1f1390e8a2b2acb62126618d48633488f382937d97c35e21fdedc65b6162a2643372d789e65f21b8c680474416540ae479b3fbcd75a9fd0d067d8f72dd60c87f09e67f09c22afc8acf2fbac6f6603))
(pk 9 28 0x322513b8edfd4e609d73cc0ab65d5068f2c9303199e59538af8bef77d80c3d9e79601bec567e7f524d5906cb196543c1f17d28be15cdbb0878fdd97c5404db4d925e66d80b8d76c50ad22e26b152f8063a23b1d4f7abcfcf328d633055baed0e1f0d7de03512d8f50b02446c95275b85607298063ccb73e9b811dfcd95977d7026b7fc034d94dae4c4f78c87d0e19a306408f36505fb2047a3dde7d23587d0e653bfad3695a26e9a3126ebc93473339a32e66a432490b0f195da37c2803f51d0288b271cccdd63280d968499f4e1de23fb04a1c07a56c71bf0d9987522a75f0f3eb5181d94a1e5f0e833c71fd0ec28237382c0120b441dccc3ee205009088c80ee1e08f59482d0993562ce487d24b5a1dc58aef0ad9edd6093ce7c03c3acf2372c929e0e24857781d1a7f3cd9f449eb33ff9dfd26666e91fe659e110ecd90e1decd25ea798c9cfec65851ddee5f422834344cd6e97fd361d7db9b46052cc66be778442cef0382c6acb01814be1187e193))))))
(br 166
(br 125
(pk 8 29 0x43cf673408a51ea3bb16545c5577198dfaa55f9cdae5453dd38f780f3e3514b59e4fd6b0a493e60edd4f8d6095a478f6a5de9f4a28a7cab88d64628d57cc54168ec0b7a9ed656d0cc674a9f1f36d44abfb87561207f5daf99fb3e735ac6e5884bfadf094d653ea621ea1b7b8a8967c7c0fcf858b8b3aa5291a7c512a9f07410f9ac6a9e079ebca34a67305b8c6c4a53141e635506bdfae8327a6c4c38440bf6251f0c46c5ac63c669aee2670939b0446a535a0f6b82dfe73416faf931adc4b26b299cd2357ee6f91ab74fd172787c6625468f411591ba098c14d762918aa885cab3d1ac7c9eb08dd4523550ff19207ca92a442ae287311f79fa2e0ad9bfc0777b5a0a9cb)
(br 167
(br 197
(pk 8 28 0xb55db6c23e1528eddd466e9f43c1f3143fc9f4ca6186070170dbe32bb48b61c26e92633d0598c143aa7c0eb6ad5577488b37e0487d79879ab53e0b4c487c0e55460f8893efa82ac47b87acca52b51df6a31163d3088bb23152a1aabc927dc87ea79ab40f09041abd976994a8aec263cd09ef6bce89452b0aec5ee86b23ebe7fa799302b436541a92b5004f9c572f7f4a30afb6eedb24a1d92c8fabf3b68eff94657e7d1bf0ca6607378136c0e6fb0be6354f8bfc2d5af9fda0a8eeb6e9f607924357e33f49eae7444abf19d3fd134edd7265b7bcf9acaf5e4de98bff436b321eeb2905be607f720b5d67f47a988ae810fc359ac8d46743cbd436c57bbfeb6997fa74eed505e9bfaacb5de61e7da07a203)
(pk 9 29 0x1b987e676fe89595824a20e3e82d2811a625bbb09276d361f49244b58f5f9fb984d7470fadc84485775e7a838c7f41f22c74fed11aec95fa887d627aa8edaca0c09056db24d924fea0c0857fcb22ff35b15aa563e816bc30168ed0292f994b1502428f4c3cd35cc6b352762d57116a397adb05058fa20a507b847c0bb51acdf0adb69edd783efccdc57ffa07116c582cc60b02403fc5ed7ffa37d771a6c16f75275af34fd650fafd112e362c45acd476da7a65a739a0b614d87c14cb6437c56a759ac99445ad4152b35b6dfa1f0aec70c159ae07e68fa3318d1cb1f3ed3e76a6510c2c3ef2b37fc0b4a6b309f72d05bf7ec24c2eb37cd6597e88976bdcadc29f75b74f99aa043e0ab51ad8fa9650d8acfd070ca548aabada15be66376815e91fc2619e93fcd759da14151f627fc1d027d0106fe13db5c628f32acfea9c6ee2476d7e651da33370f5d2b530d1c01889e6909fd054337222db67a2e9c6ba4e426c86a03ab5af5fd4ffabf539036b31ad50235b29fa14f7734dd7a6b9aea4c5026bcfadac2849ccd703a1219ba7bcfa749d3ae6fa4bed05553d4da7c3d408a666af7a2f3))
(br 174
(br 127
(pk 9 31 0x936b28bd49e08dfe07e593e4cd383d54cb73345b8c68d7ef07288560db9d2e48d00e7bd64a7b806547332d3f269b299299c9e90201c981eec933deffc26b8ab08c327deed33a23cfdef8ecef00c1d8034dc11ad36824a11511f49ef619cd62340303726f7eb552981d807f7bebc67507a4ff996229e8f400e357b91ef4c0d928672a7fdaf7669f1520acf67b8d4aa0c52030451a3737dc565efd615a4e292cc9a7811eba2ff867198a54c0e4f528f70649de699f53e77fb9ccef531a8e744731179409ded61f53c0187dcbeb0fa76f7c185dfbb4de53f3d7fc232437ca9294dde01e11def736398e7d69f408f7372600ce63dcd8a5e53607694866a6b29803efe98985b5db0222bfcd7a45ea3527806e24a7b749724f8c475525a68254f27b95d5a53469c67d4811aa46cfba5ac16a81a3d73ec51abcbd5ff6137c9e0194c98c60156a34e2a4fbbf)
(br 162
(pk 8 22 0xd7398a8e71af354adb243859647c7b0f62bd74a7ea4de8b5553aca1c95ba0e19e6c59611590e0e03fe8b1243a31b92f79fab233fb88a39d920f0119dba354115059be1f25fce779278a56a36a90785a6c5494f60193ea45ac9bac541dacad0390fa60b3183fba737ed2724c4393aa49d96e9155a59339220e19937053c77915a6ebfd592579150087c69957594ad4961c93430894a799d1e6c93e9e958eec54db09acd707006f66e858d6e6758a67aaa05f7a501ca78639b1a6dee3525ac917f626117bcb296a700855de94ef9d9ec7143c097782a1b5dd49f4bb719fb2b3180f00f2bb571596ed1045049e08a0f91ab8866913da7a1e9e5cd714312dac6e01f643e9abfe548203218d64c2ae2a40bbbbf)
(br 69
(pk 6 17 0x7e755d7247e7249edd2283e15e4033e73dd5a0f80c9f64ad21c570786a0215759f4c7766b)
(br 121
(pk 4 8 0xdf8aa44e6ef00bad4ed3)
(br 177
(pk 7 21 0x43e4c55ff5198d2b4392d36f2bfc9f019025ac31913159ddc51aafcb5812a47107bb00e01a26777ce23cd63586b550edd4698d1d9df15041596a4adae6362fea1ab5ba77795d9177e4371b201e35caddaad7bac98d046fcd85)
(pk 9 26 0x49dd9bb1352f729a3536733bc0ed2915d2bfc3d5191301eec335fe7387807f582a9f8993e87a355734816732a1553550d643dbb61419298cbbe21d4ab4fee2537f67147b1af878390644eed14298708a0c9f29e25da28049a4330ea6be4cbb112c2736bbf3bd50f22a0f21ac917dc7c8707eec89953535c911b542a0eb2ad08e98439ac7c1f0b860738ecbadde9b2050e354d81e59fd0a2aab6ca3494abbf21dada7e49f3f428bb1c9ed0f74bfead3624a9bf9162bcd577a6c0f0428ec8dfd722966047305a3d0604456a8f955ac46b5851cc66832536490387d65bff243b354f21deeb20223c8744d2b21fe6633b9f383beb839f3596e8f9d148607478576311e23eca4e1eec5d839c6b40484f456ed3887a6e1a3b614adda452abd8f9264147e28438ae7cf0dbf5b5f340941aa08c7b83bd49e0202d4bbd07be60146bad0529d24392bf536f2f7899aec6c535eb407fce43f52afccdfa79f38067cb286bfc0731a56874f804ee22d7e77f68633bf12a82362e984883ba4336fdd64ac500a7ceed603))))))
(br 181
(br 62
(pk 7 21 0x49711e662e893d75e6ef99aca2d21960618d64f7592a4514010f47cdd24a543dd22579fb8333cd4575e4f29a4566f2e900e7a48b8a882c093893c0246a543cd6917fc1654512a7364a0a9004e28601b752b32d69e66b3ad3de41ea93ac336ea494c18490cfa4a52372ac284844ca4f5d7ab4034994d04337db74d6a305cb)
(pk 9 28 0x34db1566dd1729e1ea7ae97dbdc7d21bdd969beb30b99ae93c45b4d7e3d7de7b8fa837f86581fade692d60527b9616409e64f473abd6073c9e6b305f79548f018e3241422a6dd1d6b35500ca71a01de7ded63bde7d2245e7367d8f9b8bef2dd26b0700ccb9bc251794080f34588b0f84536ff9add2dd2480d66f600cd639f4a7c9926cb4f5223e9287ae9a320807bcc1665c35595218f655c0416ef74c9c3c0097aeb0f526634daa80cbb491ad54a9b93a78bec8a39c89551a032366ca65fe9b82f3058032523c026bf987c798531952fa92b9c158566370894df9cde9aef201f35f6baf425049b198f327db4e6a2895547c2afb1e966d7962b4070f32dae9174a1f466724487ffc152b435190f5f4ffa4ce2f3ab74957de438223487a7574992687565dc3cd35abf4f35da4d56f65db2d7fb28dcfb01e15cb43d261f32a18df89d2d6033ebdc68837e29377bfe2a19e1ea351439ea9))
(pk 9 25 0x32e46698a87d7b2901e482d0f4104f46bcdb6e34480d7cc16031e7768724fd75c79b5cf6f54dd380f444dd3a1c15763e8ddc6187c46d3a8d2455e5042b1b9969303bceb906dd956bafa259a1f49570faa20fd75aa8d0f710fa18f393df87b557cc9f3ea1e0b5deb87cce00f7cc7d4f7e82dea27d39fbc50e74d12ac15d2a30ca201c3dac9293b353aabbd7fcf90c2c3cc9eb9ac1c1f9b0f3ef019e43ec500c7acb03d3e6327c0523469af0e653e77b9570ca854449972665226ffc89973343d4955f100e22c9c94d9afec00c9faead00a9c1401d987df7d24a00c161e65804a60a7da9de68792efc4ff34143d112e91f4956687d183e22dabfefd32a1d23009af966be09cd1975f9f4031e6d66b83bf546e265c31ac2844c398c3e87923ddcdc879663f76aaf335a7d26c525a452305a6df31f4d7e2357ba1cd7010f96679be65341e9308a129b3597d08919a0e5844f5de7f665d181f47eee1e67c23cced86b9dd2a34387c0324e1e3cd0eac79b28a8dd76338fa0a014181)))))
(br 181
(br 162
(br 110
(pk 9 22 0x113499de6fc2c7d3cde454f74a555324df333b3d28e9384f927bbd5b55a79816e639a541129e6d73f93e8cd73ce9c4b998f35d9b99c77bcc983815466fe04cacf1165d8dffe1981c5cf728ce6ef6b92cf575e7bc2486cdffbe66a30c84867dfb5a6ca305a12ccd0f4cf72d7e6a24315d5fa8d8cbd6b9665407ef2a8af3d106ffd4c072997a3398e1c92898cec56b8fa165ab58673ee26942f6e519e7edbf7ba0bbd0903a6c0b01fbc96f740a6e4cef39b592799b4c73039332b4ddaf103ee637d802dbf994d36ef1c5e7a6a2451dfc4d32234dc6ad79b6d4618a381c968159bcc22ccdbf29bec55ac69c35b4d6ef51f2258582b8520481eddce30953b1d573ec81a308aae370569acddf472073cd3ccdfcf7731b6816b99c9649c4075baedc6ad5526c99bebca3bce1271db63b3c731dcd6e2078128e7accd0e0b938d)
(br 102
(pk 7 26 0xe69e445d76feb5ff810fa88670d6ac51726e81292b3399bf469f307b691b4e0071afb5bb7ef302c0adf733afc071751816a3ba51a6dba0b27a76213249ef32aae4a36f55f8377bbfd66525b733333ffb14ce667de1ba057f8ff1a1f6ebeece666fb3e73fbf557490f806dd0385cdfdb567389c55b9490216a377a5204b62a43d187dde9201b1)
(br 62
(pk 6 24 0x538dcd67b435bb343986ddcea7a622a942af7998157d09caaa522834aab3113ca79e629599f5ba250b1880d26a3)
(pk 9 28 0x2483a3425fb5a8ce43814d9bebec5df5ddf69eb5c2e7153550721a5ccc9240fdc1a49257994777c0910fee66894fbccecc28df604867ff10dfdd39f6498143b5ce6b31fec1203d663ebf29b85b734f3bc1502167da7a1728f9996d2233a9b4987a3393d7fa4a93bc73ccc4452ffb08665d7bd9e031f702d35997d3efbc22ff93ca43d4dd19dec225298495077bbe8ccab81ec5aeafca84f132a058ea76d94b3c16ddcf6240620d018668d59b6c4ad6dd4d9fa93ccc19d191b8a518580e9eb33ef01d2419bbd2d9c46c90502d2a6cbec09dfa7f60bb4c6759bdce67d89c7d279f736a30589efd867de5cb6cc78d3738953bcd6358594786b3235674e1f56d298063d7da4c6b00c55a6819b5196d46aea0a19c911e69f94e20348acc4cc5b08a9d1aaa73255994bff999f9584a8debdbb8222b02089773bc11019ff52ddc54e6c09337330a977df5f28033ff570cc3ccfe9ec9f7a8d7380f753bf74ab92851a529c4c162bc4a4bae0963ae75592293be7a931a55daebb29dfc2ac65c99cbaa499d1fd8274c3a3ca527ae719c22143f99dba070f47cdfcf60ae33d6bb97219bbd46ffad4dc19845de6bb38531a1124d7203f793d4b99b1))))
(br 167
(pk 9 34 0x376dabb6da0aff33dacb19a9351f3582482295f41ae94252b4901e0187d015db0847c9b0e794fff30c3ab8bd418131cca63e7add44f94f78145102ca666fe30b7700b2aef9add4f4be00fe695f6f582ca2d8e5e9ec6b0728de66939bee1ea7a77f4a56afdf320c321d1c01bbc17da32e2df9483669259d572a32ba73d75e812ff97c8b0372becfc7794da12e961ab9d26567bb5bf4a81147ab80d999578232c339b66205e6b3296fd8e54746b08f0cf1debcd6ea7a9281263eda180622d0974bb6e72ec7c6b7583b92901ecf7d7b9a05e091e6bb44edc920bc2409a339ad6058bfe5253d6df69f69367ab9cd204f497d4608be7675767f1500d9e3accd026e7347f7696df504f99ba50c7d49382d473c2bdd79257a005cd7f7afcc6679fbbb8c7a94582cdc99f0c1fe37e6aebc3b5708b3cd75ff5e05d183b024ef3c949ea22ef3e81b89cfbd20759cabdbb15f9c162909e89cd55f3ce3d702e4967ccdaccf1eca7b4a3921f5fd05f34ad57432ae163e05b16496ffdde8b4939c7c485713946b6b166b878dfa551605af4f50392cbd69a28956cf30fe6e5e9f407b39d7fb024c4bdc7d55f085)
(br 127
(pk 9 33 0x6798a48dc9504540344c45d5cdba397a1396cca0ccfb67b1f3c032951c9bfe4a007263b1a24f1dec834ce91ad249ad833b291655ed84fabe11477ab0d5d56db329b9d64a03d85c6db7ab5f8926274336c977e36e4c01073e86e08a79292706c4c33aaee2372c5f9c0e569c13d8aacbd09eae7f2de99bf55d2682fceab6dad463c77fd85aeafccfe2d329d8fe9b6cfbb08b3100fb8cb4414f710c5631fd7b1ecfaddd5606d473f84fab7ead89e0af47fa144a5b5b49e15ded4fc435efd6a0aeb3de189c5f31a22ad9e48ffd827ac6ffad88bd1d17c9406fb07a4b244f4794c41b260e15009038de889f06ec5271b8040f15c7d67a894c3a6383b8949e18451bafb58030edd9eee63edccfb8324eb1d7240ecb691358cdf61d038157d54ca7b80c19cdc989e39a2282bdcb12f5c5bbc2455730adc6014a2fbdd24450ec13294c5e809af7f1b0263989036ad728e37e23591f44a2e2d75e9d667188cad675f177a6d66824a54710891ce1d2b9894bbc62e20e15e4ae75546b4d0557157fb7)
(br 121
(pk 0 0 0x0)
(br 122
(pk 9 28 0x2f6dda7c455ab85695a050e3e1ff88e8ca0279d71dafe1f45206d4efdd0fe92ba82f0a34546e6543daeeba707d4e87a34166b5d5aeb691502c2ad329edd694ff83a027f40a3c811978d11fc4a3e016947c2b5d4c68d0cf7d2044b4ebd236e7177572a33a538042293598a61aea0fe9c4c5f21d3e2c0b35a3c47d13164a3f88ad47f47aaea7eb0e3547ceb813729d0d943b5643c93eb6b9f2a1ae74922954a947479d63fbf17fc0b090e35ae62903cd2f82c9e675b9faa7dfa8c1218fff328b57e4f009719f2aeafd7688f451b9a7074573b84fab808c5d50ec08c6b69a77fbc9ec3e7540eb54adfdbd0095175456b11e7b4353a04dc4f3d6ec6f528f87fed868127caab27c08755fbf55700962d6aba805e4a755eda3b94ed6a2d74adf3ad29d0e1cef07a5215edd0ed7319cd81bb5a9091d01d3c81d3629e5ac2c49fceeb4cc92bb797794587aabbb5756bd6976024264d478b1)
(pk 9 29 0x11e5bdfb749e4781d3b960943ae7558ac3adc9e6e59e22dbeb6c5556e69fc75ae32d16118b547cafece5bfce08ce9df1302c9a9c13e19a77fc125bbdee9376bf50e2a6b6259d5a2aab25796bbad4ed3b37155c67016daafc8e75ce516db029ba1dfaf9b16d70096d1f29f096dfaf1d6e6af78874936b87eae24599ace4f1c49d5badff5d5f6ed47856c3cad8d558162c630e53d5b5c6e51e43d5c45b0b6c5b42e78ad62aa82eb910dfc8dda7e224e04b5e36e7b82d28a526d343d8505d63e2b56c56c682e0566eb4980b46b1d73ceb54c7717fd6619953764447a7efe1957308f88b76a1b881f28c07dcabaa250a528f874dd883e63674888f5bb8fda4db6b311e1f19fac4790ec5c41cab67b8f344f2625565757e5e84ee24c68d7340e455a805aec70a734cfabad0bd3163e14ece87506b9addce6bfbfe1bb11da3e861d7378c199fc025cd00a4788bd07189fd147d7bfe878dd0422139568f63a4589581bb3c90e9d5f9cdb6abbf58a4f59bacd783e67234056a29f9aeb0ea3cabdb9264f19b58823fa3d9ebd59c81622358955ce758fb0814dc056b7fc56ce8c9))))))
(br 125
(pk 7 15 0x1fa7bdbbee8ea2d7f9a8f914c6a463c9483bf92351376ff2cb79d84a8d93021bed8c46bcb09c9ea23e490576e95eefd51cb128e946eccb7ec396ac6db48d1a967cc15765bd139a1d07b5c920b7cc73d735d29472a1fcb13c1605ba11ff451acf7fdeab70fa8ea25fcbb55daefddb1763f2335)
(br 174
(br 92
(pk 8 22 0x53bd40f3f72cb7870fa55cee1ebf4b70a77dd4a66017abe6fe65b197603cc66e6fd4e55dd96937edaaea8798cf28cea349479efce67cea1cf4eb5053faec6ed7860fb76863e768577698ff7a87d9663a7df45dc4d275643204e5a76917fcdf9448046e6a2b6bb9e6316550ce4be34580cca87aac1e63ad50f8563cd45995daab5120131d3954fe4ad743c033197c1c3fa9d6fbf3ccbe0700d571a00c5dd6fde792f81d5403399950f77e98faf32c1fbcc461ea4b336fcbf2709)
(br 127
(pk 7 20 0x7a43517bdfe07a9eb180584726b435f2bbf3de8cdf8c7575c03d383b0a9d7bf924321bdcd8a65537c631d01b4e672d5d68d4d8d4df8abf8f2ff13b71029fa35f47f1a9c70f4cdf9eceb6bb08cd1aaa5303b1e43d29a54fafa75c8e590780f1bba51a9b512f9ad3e65d38a995760700ddbde0e63d4f4abc7f957731feeb311a499d)
(pk 9 25 0xef75adcd61f34cd1a2a7cc570100900f0e7f0fadd2926e6a7a1f3f5acc461e9293d4dd1b74ef2a666b6961bf434a149faa3e70fafa205299c86dfb58435b05c4f2c4a899af15ff14d999a416a26341eab791bbadba0ed31ae86a79f19ca607668b7fc168787d5599c9886a26b4994e1eaa07666674158b60f2221e5bdf957dd2256482a4be4fee6896ebef039ecfa24c3d496b21bc8fb5c2aaa6c3a95ff1ce445bb15ecdfb5a8bfe1d55e941ea31d3551ad7559cd37d62aef02927d6ef02c4c6b66620495fbea8cccae8d29a6cd3b56ba0f058f44a15ea95cb10e7343dae6555d24ebb09cdfb50fa35ee020f997ae4a6582c30e9f40ae1996e6a30fa4a789ea2bb0f8bb8058bba03d869d4873baa51531dd562ee76950e017cc3efe69a34f62b87abfc7b878339265c30b797ae659525125defe87712ab5db08a8ff0f25c4c87f58d6e6a34fe53012d494df00d3925f3dd0735043a7aafd6ba8b4e7c5b1ac6e935403c7b96096acfb2eea41e093d54f6e93ecb32f5ccba27b5b839fa5f50d962a7ef7aee42bf183df987dfcf725129a9edde0203)))
(br 83
(pk 8 24 0x2b5966b82c13a070c3e877b8d603f641e3a35562ad9983f0691f5bfe32f5ce41dc8ccfb7b612d8730f1b9b686378d6318cc25b79af855b5cb4ff77b9a5f39a92f36fd0f27db89d8a6fb5194dbb6cd4be632dcdc02498d0d61e01aac74d787477512e3cb5aa18ddea878fefbb73af1c1c8eaf923158876bbe9d63e736ac87061fedc4ecfab8409ebcb7ea1dea373fb1d7f84eb737f0f5598649979e525f0a20d24f3177666e6b165fb700db6ab008ccf2c79afb9a0a151990eaf0803ef7581e1d70d56f50eb18dce991a8c8d5b152f9f6030ad6a8701eb68d4b54905db83b0f81)
(pk 8 25 0x6e24599b1b9a8307e1aae03c81bb5b5235b822fad84e6a3735028d0f4630114ce6eb0673eb6bfe13c93af7f972666601eb64f7bc1e9ff075549831361f6b8ecdff4b3c91f35460587aac54d4a384a39613a34bbeb6eb3d8ee6aae5aaaf4e31eda466116affb6d9f85add63f2635bbdd687a8c5524e6029611375a1e017b87d8d8a4f5577c9a7c5406666ef6fc554f5a19fd64b4d9d60e75d1a7c16df8ae59f400adfecccd258d022a3a0f8172c658592c77352353b3d29ba03a6cf6473a469ef2db779fc955ab71ba7c3ebe2faad99a48fa1f77a93ed465f00aed2327a6deef3))))))))))))),
(br 133
(br 159
(br 137
(pk 9 32 0x2f18fc46ee357e7ff24ea7be6db29bbddafd469e605454e62299f82c1f2adc401cff4ddf7e9fc749d7783eaf51c1803c18ec08dc5fa21fcfc9da363e2f5ce862ae5314c6728fe3b734fd820fc4ef157a368d6fab9d476388de3a6c120f838c75fa5c1f89f1b57d381d2641f95195e6e4be817dcbf2b147f4ea9c3ea271a4eb617e98f77a808fc545eb50fc30fe4ad7df9cdcb15053a8136b1c3fbf50e0c727ce04be822d8fdd8be82074f1e4a69eefda6c73aff34e48fd3b629262f412f839068d88cd30ff782fe2779fab40b8340a0b15471a7946b958cf86e41fb54332a35c67c9e826f990c95e2e1bee2017487a1fb8d1c01434fbf38af55bb4caa70ebc40f27c8a012bcdff513b021fe9b1102c50ebf51bbce3f6822ff27a7e4f7fc9621faa7c9dd7e45278df7ed33c96d02af622d8af5fe55cac751bbc3ffb418315e3f77e9d5f24a8e3f77a0a893a640169a7c1c2ae25f4163a193b9e2becc699fa0ad49d5153b1f6c3fbf42d8f5473a53a57bb5278b120f6d9ec7b9cab1500588cbf43f86a327bf3a05058e5f171bec0c6c17713ba502b2f38c12d)
(br 157
(pk 9 33 0x6b067454efb5d5258ba8c52f7d318a98a63427ab5ff0fa1ac517898ad2f07437df9a5ee53aaaf13c27993b17fea9cafd59be409ca6abec65265e4b13f4c4fa37a94d1ac61fbccec86e4b6c27d59fc6743ac70cd93b7eff94ecd06821f8ddbb9fd46a748bb58e81b4c5c4cc73543a015d589f931b7e51ca4fc675ca5334d57048306e227a4fdfa265351a765cb4d89ee62412f2127158d0c77e69c6c99549e8d5783d921603256ace3629e9cb552253519af7da76d307a1df3fab51a44fba71900de2a354f2c9f7e5db1208d71a728dcdce3859552d271e412386937e56b148f946beea94d3b2aaac2db664f6646c185e96d32d833447415f03f392fb3966b3f78324365f0acd7ab53aa9d44d38a33a2a52151eaaa266fd5e159320e3d3ca6db1c53c8e929dbbc731b2ec5f5b3ee0c2d97b12092d458e89911a0ca75629b385e87246281e4e29efdd)
(br 112
(br 158
(pk 8 23 0xbd10fd58e53c08bb448d5e80d9ea08cc77643b4f53b64579ee025d1760481bb5698c4e2c98f3ee728857635d974bd77a3e7a9fa4edd84ee209cfd458cfadc2f7dc6251fbcf87adb0fa893dad18dce59e390ef4d6e953e68b0fbd5ec93df9768df73bd9d46bc04cf8480e8766db2ee05d246d6902c5d35b91c6321b777e9af712632eb1d46cb749fe25d91cdf14c956d638563edb8d800dd96c3e112946cc6848af65261388eb76efdace08a3413a97491b26ad2191aa71d45f6db59d8a163185705a8d92361a7fab5f943f8491a023cb6d2358b4d67255bb58b26f605c5f6639da313e4ad7caa73ee8948c54c818d93fba6fa8dabc3bb1f9a07d7b739a6f2dd13976c66f8161f008aeb731edace24d6cfda3bb4c6225676b2f)
(br 166
(pk 8 20 0x3e5363d262398da6cfb267b1bbe373d47c630cbbab38d658fa27683e81625f3e67c11f6fae31546d5af23763d0c2e2f5208ab4a5f62f2f43e16252ae7f8976cf431128d877e263fd17adf18c2b11dc4a182bd1c93a2867752743b0bbed1a6fb8839e6ce318bca5670b8fdac8d1659edf4675c75651d89078cf965c50c675f6efb3deafd4ac79fa4701c945c534681ece18c3b6b01)
(pk 9 25 0x1656e9402c551a35261398d67375485d8f0fe2f3f2eaecab1f628b39f8e679c61aef9a46c976cabc783e2f0438a527404d2374994839bad331c1c44d3811520858abd502a3856fd510f42a9d16cbd298c011f1ee974c223ffa6ad0b1a6958f6e0fc11d24ea54f5a6fd515ba1b2d8b2949d05a1b0f47feec762845077e377cd9c7f17a0286c163b8023e1131839bb26c46fbc4552657a057659791bfe31f4360b39b1a5dbf8b7bea9dfa00612c57aa9c77e2089c63ff94e34451d6d02496d32bc8761d2ee8ea705a36c8772ee290f8909df4bb4cd2583c080e46a8cc6a2ada3823e43e68b28fc6a70d3356feb1e37eb7c41f713f9eb124f3c82579f07f3e4a7343f62630bb772f16e440d949578e14e8b3de4a6ce0e8ddbbdbb584f47b1f62a7639af4159a8b7e525695ce6c6b3e7db647)))
(br 167
(br 174
(pk 6 26 0x1e6fcacdcaf233408c7cfe6e4272f4f2028769d93dd36e994fdd2a2fd11caad6a356907bcbe81)
(pk 9 31 0xa5ca7e50b72a9cfe6fbbd2227956d92cfdbac5b7d2af9b54728164f5ba567f62cfd4694dc9571c2a772aaf98c4f01005f9595396cfeefa1bab48a760992d6627afd502d2a8b771e2acfff42ac8915d224b593726fb3c3ea75ba89e71dcd0098dcadf58b2a948a8ae86d6751c781dde5f6b0fcfd72c30572dafc09cd34d5ae695e2a9f8580f52ef2b6ce290704d3b17f3c9e39404e6a539a331df2bcfdee4ffb17c7ef94db7d92d99e4877577d14771af9fcdc9a2d6727e3c35bca1856fd1fadd0da065cacd4b4d3b3724b04d670dc1c02554f17888e55697a1fb3c2c0eb393e0993ee9e605946ec123851f3d285643170e7e3514b76511d4aa3769bedf35db7cbd1dc6d3a66a406c0d2044e48e2852861585ab57f88ec559d187740fe81fa543498f97902ca2795a571782c3e69194ee67bca05fccc6371492b94a38f4f52654fd51ef18e1b12948da3bbecb66fbbcf346760aef452cfd1bb150ed470af441602e89dd0279368384aca020ac1f0700f0ef9ffa555ebe61383e5e876290b3728765673c9caa23185a76396cc6e79b38e51f6b1493f747de980bd3cf59e099))
(br 172
(br 102
(pk 8 26 0x8c59e2cae2c734b4d23541f5c966ebd5f977563208b1159a6b7ad2d896ff1478ed2b699897803d2b5d9ca08cd7b143e412326555aa94cca7dc15ab76cb30f81fbfc3fc256cf20734b1f8cfbfedd6db16ce7934d2c3b2ad395ab3433284403fba194fcb4c6eff8260b3dc5b2e4f2add458b1d2b15baaa36c18dd524fd5238c4ddb3f789e8ec473137c01ab4ad8ebb09405cb8f)
(br 87
(br 160
(pk 6 18 0x12ca84eb388b296d82ce372a76d36e9f73e15113e5016e52548b6caafb1d2e80565c45b8edacabc738e2cbb65)
(br 103
(pk 7 22 0xc9ce26555fd8ca0cfb1d63b4c5c8b9622f0fb3d93a785cb103c5117b1d33433348ca447ad166395ed3099073e2bcdab51f34dcafd5171112699160ed7e199fddf1eeb2078665d9f35bed9edb20c3a36a7c135b45eaf56ad84f009fc6d7fc6743a652bec8cab6cc4181b5ba3556bb5b64e41bd43aab77d5a0996caf9eacd8e54ad64ec7ef)
(br 125
(pk 8 33 0x64e56b9f3dc8ed666bfb1940d6e728f889fbdd95fe99be05613aec9ee2f725e7d459fc1760d9e652de79ca5d276cddf35b8cfadd031ad76964f81f4d3b1ae34657f1caaf3dc4edcb14f7ad3bcaf62ffb6c4cd9f190cce5712bdff2a392980ecf59148f86f99394a95e7f2ec275d2d6b5b65314ffe46b58089e2a1d0760cdf0fb8989fcaf395b6b72994b15ffe33bf74321643613)
(pk 9 35 0x6cadef4876837bb163962adaac742337fdea4457e4e55b325d3c650325bfe40dadf609d7f5dbbe8761d6235ee53b1cb773955a84622cfb310fa761d7b9ae7d22c71b42c65098541c1dd32b6ff2ce342dcf8c81c8d3941309e264f99d6dab59383e164f418957a783dfb03b3dd32f2e435979edee1119552781d3ea46b0c5b148b5dcd89c7385fbf2dab4339f2e49fd303956caf8355b127d2e1789d7b92e51ab35b6b30cdff9e8633e0e15e5eaa5b036c51d89195fe6903fd857d56fc625e6eed63b1269b4bbec75fead190b1ca9f532631152dacdf609bbe199a54c9f3129ab4136399593bec651bde18cf8972f69bfeef87d9e64ede866fb3583fadcf95e19b270f4b9df8af7ca699fc575bbfe4b8dd9eab3287ac9e3b1adf6a4e332c729ee9ba3dd52e844b913e0094cf4bd0edbd2982cdf82df2b4c9fef3becc7b3203cca05acf3c25eaaccca6e59eef0985269d30727dbf7162826b363b772a278f63d93c7c55ef3e1d310d297df94ccf190b12f1a0589746988c339fe2b73bc1997adca7bb2602d2fb64992e023afd8e1903caf0d297aab70058b5d9))))
(pk 9 32 0x2c83207ecd2e03ec83e7b2f5f37e8041ff7239271a1389746f107c0e4b4364e84e57fd83e2398bc6a83fa603f67640f233e550e2577545653343b53b1d08d228d3e71fe197257d9372bfc2c32914766507c1d576707c4746b14af532cd268d08b8b7e62c66a94c931d5b5687b88e3e4cd5b3f9bbf13171ccb3efb5694fbcb25e0e8c952ed8a450f4968695a4556ef192d98aaf0774d1a2da99de971505ab45e722db7c8ec470eb14722bb677c657a9ea3afb2bd4ec5b897844ef95ebd25c0796c3e69234da59c9711aafcd7a47d897cc6e5d67995092db9472f7a1ecf89fb20b4351aa0e8396759226afb727c6986c049355c70dc8a86fd7d80e97ef038ff9f7b3a6f95c72d3805de33f178e6289df6b7239de94dbb9a53eaa6571638440255ac4b9754ee30e845f78a368059e7f6395cc57b5592c3e4ae3b023432cfa67dd69dea986d3211eed938afb708e4bf785edf2dee8ca8edfabb76a561d5596c2211dadf6ad699bedb3ec2c0f8f)))
(br 177
(br 118
(pk 6 21 0x2a93caf76a7afb3d8d60e5aaedcea1aed56e2ed789df5d4349d59431f2ced622d8f38af87432ca09fc59e7f435daa69c538e9141cfa044f620b)
(pk 9 32 0x5f658ee2a4d2cf7497dc67b46d8f03e498661b6b25d8f6741a04be4b0c9bbf163aec45e3c63c3e395acd1682a71415d7df672a05764ba0d0d3d25efc5f3e3955e41ad194821fb392e4ff1432bd029d16763e7c7289a195e592f3da78d672a3654e26563b2737e6b51cf96d6e111937e555a2fe3ce50e6098f532093cdf5bb8964efb7fc132bca66b15b3f90224ba0a9ed9ba17b5a7fbcf225b1e4fa5daaac5ebb3bc33566adcfec727a0b88c9f69b3b27036a41a67cb62f25a977897ee89a0d93ceca68183ef6174773d874be7ceafd4ec77d92e6b53de911a18e41c2cfe45e7b3459fddeb6ce527f1e35e9d27f8a0a9c2ba5d4b8cfb865c826359ca0d9395e164982bf3c72c735a909f677ec78d6ca3947432448a4975f151747b32e74d7b7e9e9fc935b14a741f35fd92f6707c8b41a067c0ca9b384ead7b94d1bef79b331e72add2864df69d0d1fe56ed1bb7767b1c3e2dd598e970ae1ffca190fbbd718e4df25d5b760caec5588d3a712f0bbf794ec71937c3ecf820ce3d9392f739276e17c3e25f7ea6cd0657d5388be9fdf9a50cba4fd577bcb1))
(pk 7 21 0xefd5254fe39c589a66e01f6a037f952b176ec5d1bc248ded9c556b54ac7c555f1b87f3c637f8c44e8f5de8dacdf6cf6daac0fe40eb17122a1dabf4accb64d359b73cb946255d95b389c48efb5599)))))))
(br 171
(br 119
(br 112
(pk 8 28 0x5789f7ff7ea763a26c3362f3725907e53d5188eb3b4c37339a51b2ddb526a2fb3ca7fdc089decf91d3d7fc9b93510cd031693e9e8454ea35b02f4bec33a5ef24fbdcce170b70fa619da6f29b827bbc9bece64873bd59c62f7a15bd8972f3efcb8a9c7b0ccce7bc10999ed88cc5934d9672d3212e668b7eb74212c9d7d120944ddebfe339f7ea8219dfd228da9b1d3d4ff075f466fd6e5e258087b7967c2ed30873af81904a7d0269fcc2ee25473fe2b8c92e3f5d95e412b7a220901f71745a98ce19edc030e519ee5e27fc4dff40c03f6d374a6d050a5)
(br 102
(br 166
(pk 7 16 0xab7d908a61759ca3d1a334e1985221eb8ac907545e0d9568321bca6d8a91c33e674599d1746bdc933d308b156d46c0ed2259cbc7eff8772e2b67196c8333aaa4528837d99c6d0560dd3833adbec3b9552ad47b3a9f5dc53557794a7c853647)
(pk 9 31 0x6dd18bc08cd29b7ba75eb286a7af318543a361cb781494a32d6fc2e9ebd368dacd11452c392d1299c999440d4fa447b8a6c852ca99be0517175fc17cf865526d56721bae84ce36555f25319445cff8e7ba10a629a22f0a5d2fa1bd902f19fc392d37eb7fb48ae42ae75e6d0b8ce02d92e58edb2f2dcb42ef06aacf1e55201ef28d56634dbdcbe0517212537718ead9eef5e2ba7af7aa1cfe14c2b3e1cebc430a2e411d9308772052efde438d9656d9f08b8348c761cbbd54858a4703b564a8655cebc2eb2ddd473f9f8b6b34e1bf87641ce19d78050921db8a2ece5df1b1c2fab5394e6717284aa524d9790968d337318290a7c978a539854fbf2393af14cead76c711cfc3755b4d4e9f4340c67795559c85d2ef00c1f11e7bc95550cdea6681ff3620f8d0fdc5b489bd8efb94369972a319d4c4738e9c86a777d905d645b76178b7364a9f7baaaf588a355394390984a7bc06d7211eec43670ff0d476e17ad967142f4f13d574c42aaa39f28c5e0140d6e171afd33dd090fbd5463fd2c3fc74a210b9b346e362aaf9cb))
(br 97
(pk 9 25 0x8911c7feff008458e73270ac2bbbfc473d81db14a24ba9d873fbd0a49a6359538cf7fcf83328a962bc96245dd14f0bff2717f7ae908eef68cc4677b6739d27faf6ec6be0c9e0cd4753bfe81b3d0d466237bcb14bdc84fd845264f41aed64fcc852fb27990ce19b04433256cbfb02fbbfe932ecfdd2a6176a506e753636b4de49e1114f4a8d9e64dcf75f05dd7a89ace4f4da19f3974b56e718fcb3962d558b3974728ed23da9314d7a984759d2e1f8bc33bdd4bca8cdc52238ffbe0be38c47e5f51418a65a871d097b27b3fa26872e94cdec33dc5d867bf18ce7f68b145ed3c35e67111bdd3ae4cb3d8b53ef29baa0da73adb113e72c4b7b8da62b27e65e7844cf9966732cb4d77239132f206cf5f0679ed53d908e6d6e6d8db867e33b3c6eab539888e5e97f1c9d79a40233a4cf62d69aab1d4844fdc89ebb94904a591195e937fc673ee7c5fea65af1fe68b4f5a6aa5dfbc5309bf635fd2ff9f70235e960587cb78ff3b4fc3d9bd33ace824fce9473fc1ebd13f710312768b1b436f78518577bd92c5899f07f7f801f70a5ed313ff62f579f66bd3c0af75f4da5)
(br 92
(pk 8 23 0xc9ca11b14af28d593af3730db4f761a721fd83d30c9ceaef07b239cb48d69759799b2ce24f0aed672395ed3591e553b58af5159c52ce7e4ac7e5187566fdda97289b8d6abdf3e0e546f7a289b156d08e7ed320925bcacd2e56e675ba79a2d3d49805674232e56692d8a6b35e239a5a633bdc5c9ec56ee9eaaf085d0925845f606d76c9d3aaceb751b4c672d13664e355f949aced35395e5c8bb9a7bf1b8574b8fc9b79b21959a6f177ef18be5363f6b156893dbf63a1ac9ad6e2e1ace4e3f25a5e08e499468d09615962cfb4cc8dc676d87f5677ab977a98a726a75eab275e9672d35911c7967c9f4b85fe50e4f5f)
(pk 8 26 0xfb69a269d7904a516c7796a348bb42b0366b09d7a56dfb894e546d376a456727dadbc2e7782ff69b48bb40dace4773e4bd128a1ddad3579ee4749945022d1afb2cf1fbbd6d0ad0e7b35a453693aac51a73efb6fcaf1c9ac36247fde7bc9816ff5bb8d224b0f49ec5519de8ec97319892deab356ec5558fce4b762db433cf9de6e2abbe73bf2f3146e9f1d0fc9f9e40caf4ebc39b705ecd2de4d9ef777cd973e42f206f2b7279692bdd7c2516d1593a53d894b68ff59af70087222ef8ec473dea91de2a4d469176a5aac6e5f2891fe23a49d49d6aef856f53cac9d66b14fe5a11def3eb753)))))
(br 139
(br 75
(br 167
(pk 9 34 0x6207056a243dcdda1956773b4118866efedf2af6c323ab3ced44c29093f92db68d9f2a93e582c339596466bbc96f744c448ce1d21b7d9e37dfc1e96a624bb625daf42feac4f4521857b643b717666444ae18df2ff164addadb0eaad8bef817e64571128ec7795adcfe2d67914ef8af76db0eaae8c73a9744db2e762c2b679f2b6d466295dfe4acdf3225d137c20e83b56c59b6bb95b3c14fcc20ed187531fea4ec594582695b2d1b11c7f8e0521513e519434d2ac2b8f9dfe1bd10f52c7eef9fd8e76d584492cbf12c9987fe3fc3be78528c6c9e3940d2265a25c11cb46910574a9a15f2c47ddcac482d845765aecc5b399fe5229d45477ccfb85e9b199bf0ad0496cb35f05ee11dc6d4edf36dbb422c7269fd0df95032e43adfa7a173345f4f79b59d22c52dc10be85fd993993a948bcb15de5b25d9a058384b15b6c7ec7435272dbed3a8cef6238df51db163bbe6a4e452ecdcc8261d2185639f3ab4f308172759c9ebb11c0725476640a168205cb3bc65347cecb616fbb4fcb9e86844b89376dd1014642d361b95d564b2daced627bdc9b152fa10acf5e4d6c4ef41314d81c0469e058ec430a2b1fa36cb02c1d7081cc97f47)
(br 137
(pk 8 37 0x9befaedea9dbfe932f89b2b8aef0c636f8878a8c6d849e0b02d9cdaff1baac675f5e579bebca68b712ef7e71b4ef8361ebcb3a7799c6f54d0359ab6936842bb1df726fcec9f21348269e3bd610a16658db132ceedff07ab3932cca395e8dfc9359a755d98d05f9d440dacd19d037692cc742a3f225651e6ecc858eab25cfcefb898cdf61513493f14f25d8d9d795dbd811b3d96c74ac7e0b02af4777f259b9223698ca898c1c0b6b)
(br 157
(pk 6 19 0xfe3fa9f99da0b6c4cdee164f2b8fe846bfee496379af6292c19b1320b15a449bbc5e15edb0a6f4c6944659ca76e05a8b5936d38d9b9)
(br 162
(pk 8 30 0xbaf86812fb96fad33726bc2b7e702f7c1fe8492c86f5a39f2a93aeacf0fdc49beb716e57833ee68e4f0ae8a98946cbd257ea8ecde812b9d2e0295d8c7f1d219ea971bcae4f5dc98cfe9fe20d79ee56fb90b446f857ef99029defec41fbfa8addc7773c89e87de9ec331b21ed9b9082433496454a7905e991b69e2dd80a84c64d95d3b67a89fd0546130a42c5cdba893c86845c84c2b97a9588f6625e8739470e9764b06e29d909488e7e79432f5664b2967c34f215d72c621518de380697aef8872b15dcf9f6cdbe222991292c8a865727a884a8a2b97a9db1fd40515c11b18648a0b439c95bf8573f94b7e1)
(pk 9 29 0x57151c2df770afb9698ae2f68ecf48a8cb332e267bbefb77b7659bf9f726bda75704ef6260334d65da3e4b3bd8ab22a8e515d4f850baf45d1e20bb2ba264a2a3e7887b6cf51a7c8a3294834d3fa12ed88a4db0b8e4bc4c9a77dcacf25c222669128823279bd3e5dbd9a45b26bec4713344c374ba476c456204d669f5d1ecd7887bef544c1315e939f642ff9ca4d11c3a2aab527c72ec9e2bb1cb6dfbed1d8852e23d1c7d8527a7f893eed5b8aebb4b10bd556bb4f9bc9ef737c162eb11ad145711e1804631bb42f563bf9e67631e1a8ee22ba04a3b394472add9fc23a68741d0add9b8f7563d8ac4f3251f2a44b77bed365d2ee4491cf79433cf12ee7c6fbd4deff04fc0460ffde8ae4a0712b49ee2f7d8ae5dcb347a3487fbc8d33753826b63c30854a3b7b0fe08d76fcec72569b3dda5e9ad17092b023638759e2bb4d036292e9b207771b)))))
(br 99
(br 166
(pk 8 24 0xcf0118165722bb5a7855687006cc313417a82caeafda67b08f91dd8b2fc2fd8ff2ba56ab22bbebb67b149eb382c855f98d0ec5be64b6aa215d747e7b9e42c9e42292665dd12231a5e6ce1dd76cb2ee7b2ede4b35b1adec0b1db3c87822f278ee409cb0597a5f9765df7c5705aed1c8759adaf727a6d7f94d9e7b0bf5eb2cc6f9974e5438d9ee0af0e9b014970eb659ddaca190f6a597b1ac57525f9743f4217e160cf89293cde97)
(pk 9 24 0x46a5672f4c506829b69a19a70e6f3f91b4f1fc57432ad8b0e4f02b19ad677cc86de21d13896f1bd2eaaefaedf3b523605698227ae98415677ccba4b8aa10ba15cbaddddfb54ba0a8e7f3f268d34f3fe58058da2343b88ca536fb90bfd31fb1d84d600d97ef66343aec9b6a5af7a612b9f37f1473ca8345a6efaca1c9715deecb2edfecfea2989fac3678fda695be76a7aa5c2fc96bb59d150e43bf8fede17e9e59d097c9b8202d15d072e2d4c8856a9bd99132cfdcef5ed67dd9ca469828dbb49ae259d1212e92cd325e296724f5860cd05f910862376a14767e7f12fea9b61511efec4bad85596f28874b9674215b0a8a9145978af7419fc8e613f8ae5d6f1acf62eec4fb5f1df0a7f7285b77cbd5190daa6c9b8d84cf4cf3de9e4ae03b593a94bec96c71dd76b28db77617b276fe5ff78fb8743298ae16caecf77d8ebb413fa7a7cf9689b4df322683eef24f1f7e42c5f50a5))
(br 87
(br 103
(pk 7 28 0xfb1746d9645258ce15c2a1776249eeedc33cf7205a938bb2ddf66ada5b4d92de8b22be6158ce3a2cb7923ec2ec892163381ce5e5dfa9ea1fc3bf82b5271b8da9d496926ddba9815c2e6f9a5d291fb5b5de68b2dadc6725f4cdacb78221c3e7964d6cb67a4acd6d2d94d1b0ba7a3392d36de8de82ed3b2cf40cb69b25a4acd6fee1b509f942ce0776f9cd66bc6eb715dcbb8725d1)
(pk 9 33 0x43cdceaa291036ef4b97cddf19d3dc907dc5f2fc9d5ef0326cbc2ed9a128a1c9b91321bf364dcf725727540d4c9b1bf0ef715629096e42ba5f168ce4da9a8937eb08c59a079b5b52cb74393a8394d3481a75ab064d7b722bb1a8c06c8769a485c577432e98c7294c24e92d772943d9acb9b02e298a550319c32cbf9b31fb853b6b6cba6319d24af5b97a8a8e2621394a40e82cf597e752717ebb3f9370e4dfa85ff7c6d19d458a4b2fa8c5e53ef21ea94677a0375484c8bd2603d90bf5963fd8640de98666ca621df858522fd034eaf6fb698b42eef4819dea46edf874332f37a194b0bd03155f3bcce01fbf154617abcd35300d9cab917859df6617c96b0be3b4192e865d49bfe322d6585c2b0bc2d9f367b5d81b19c0b8190f245b2ac5518170544be518893754c50881b4253098a5442ecb49904c85506cc3fa4e7f2bcefaa12e638ef984504fecb4267c3884b419c56b31c1564d61e9ca7f7b94c0c532424572a332162982216cf64e5b3dbbc542767))
(br 105
(pk 7 27 0xe55508a4c6762b7e09b5eb23f2e4836930c89ca532bf4c0996896ed03185af34c91295c099733b0874e7a04da69367244d7b153b3497d3c695d0974e2630498ba6412c759a86db2ef7aa45582533677a4a65cda0c932f6b128bea9c9c42aa21dfa4c5acf4ed36c9ca5fcc25c8aeb52141aed939fcbf)
(br 69
(pk 7 38 0x5582578a97ddea485b37297ddaf9bbe62374f722f988dddf1e81cee24b9967e17d1c72e39d06ab6384ba2f64adbc5b2995e19c93f9b3a5125b7a1bdafd46f49d3413be1d93a52ac9a760ebc2d9ec5d6d64efb59ecc7ea22a9da4d8a634f28a4a0a9289acb4d3192997e27ae9663d85c5ff97f312b5e9e4b4394b14c69daaa1)
(pk 9 31 0x2ea26468bb33fbd4b62d49415191419c6c829e93b38c20f030dc9eaf206be5adb4c57a93546bfc965f2d8b45fa0a76f9f780f3a96d40c0e03acf6659fbc88cb37abfa3659d0a7525d53bda64f86258be529e92454ed04de8dbd45f95c2d5993c96c61fb2c5fa0a450c263bc1e261fdbc0e15d2c5fa8e4f2169bbef5498b71624c5c45e9377d64648b968d93ca417822df989681ae4c7362dc8b1bc0e36a8a270d46c75532d56a3195163bbd0d4f549d93adc91728b8dea205173caf9bbd9249b52df4ca23945eb5f6248246d4897c0dbb52c4393ea6ef0485280a09aedd2c52d98d261129928da767f2e80f52c946cd2ef514f4334920e446174bb4a4ba2492551869d91190e7512b789426f6f505ea4fe8d915df671de4a141335eef9fc8a25e7944b75d223157fd034ed26368440e7e86634210e74dace0cd3492676868d9118276601ecf4cb3a77047b25aa430b696f77da6cf6c767bbe25c90ef0c86d79f637cda094a4469dbd50484fe21b3897a625b59558f2c4db5b1545ea59d155d97c5e82428d968374dbda8c5a09abf228f71b711888dfcbe2df78f6d792c7b9d5bf1ee762a59d598f6d2f541213197ea687))))))
(br 115
(br 137
(pk 8 28 0x5c212eceeec2cb57ec5d9a0cb2a748a3b7d8eaad147e4912ed4c96bdeae73bd894eb30cb11b1d566f0cb1338641b9f2e56d69854ef1952a37d9f6ef5bf1ba261e92e7cbe16e7d3a8b56db3f2699a7df031e425d9a6f0845d259795241289849d73abf25cc64df60cb8e15979415a60e37acc5ac6791e4bc57bd0d4e9bdb17c4babd8e9119cc50341a8cc69f14f90774d842c9f4377dc65f318a8b4de62691f82ce44da1851965aacd3ef26c158eb56da8a8d3aa19ed64ef2f49038e5190bc21ee6c173fcd3394ce05d39363249838ce9617a1bbc3aa729c1c675b17)
(br 112
(pk 7 22 0x136dfa194a8caf3d8dc4bf560951e294c5d9b4398b6aef50c325d316f9f26f6c2e4ff90654c33e42e57979269b378cf0326d67f659adba60cad5edb617a70ce3d8b8585e9bb70161757b1d66a315f4433c0cd32bf7e74b4867912ce7d0e51b048fda6861d314385dff7dba52d6d12fc8976e2bc67315318cda5)
(br 92
(pk 8 29 0x5934bca450963b164d717da8e4ba18caacb3f788736b7239646f7151d548e11eceef47286f25d9f08b6a615d167959de9f2b78db2b26a1af659f118d2b3a3ca7225cb6e2a382aecf98556dfa1b0cdf18714a64dcedd2319cf78f6ef76c37a7cd26fa1ac8e4c2f2cdb6e263da11db93b3bf14af2f0666d0db6466a1aef5397cf64bb34db2ec0c729503948e1d7acf3ed289838f754324b395bf59fcd115e86c251b2164d8f7de7932a759954a8020e0e545f55144dec4822db708fd8e4b804a6d23ca72aae26377d0d0e11d0cc6ef8aa1d57be7c179637d53792cdd340cd31c859672669af8a64726fbd67152d2ac6e1bd911d9651d4415671ba9d64f296d34d93447323f0e6dcf20e058fd36194d590eaac0e4b867dbca1b4cb7deb317)
(pk 8 30 0x4a1439b295aad0636a6c658ef2aceb6d98954d0c4bc4532f219fad4ba71bee5c462baceef17aa8ce5ac505c1e880e53b35a61442f968615c46ec2779690d8c535d097969b695adb82c77a8182ef7445a63312bc3f1581b6985aef5996c6f54d5481a50e55f6e6fd964bc50de9da1c9fb09741cea2f516fd8119d265462fc99debd9ded51b8598a4a25c9966bd97dde0b2a0adbd9c03e47796472bbda67e5e1531874af258236799744ef37f2b33cd9cf2d25c8a60eaa5f0582ff22f5295eef512f82fecb3370e1a74c2b988d9e8734f8ddea7f9a52ace25abd26a3489ec6732ca93bb512894ce5e4df7b14390705b78a6a70cf977a6c03bca9c0295bec95f377a3f43b1d67315340de5894644749a6c976f1bbb556ef86f79cbcf31d9ad4ba860b9f))))
(br 151
(br 103
(pk 8 23 0x2cde56643b26fc2621a38ae06cf614e53cd11963e580221a33e43c11e505223ab29b3d97ba632702d915d44af19cb23fdda43ae99c2ee880508aee09aa96ce57da93a087a7219084e5f310e4f463270b8e40d45346fc31034f6ee42d22cce4ae2119df34327a451fe05746c70100a872715e6c5c57966554ec5f57a7a7fc0d3d206b69f2ce99e8b1e8bf9b4dde8cea303f216703172bd1fe3926d082e4fa4e210ba4407dcab1bb3d8ee2834f9ecb344642e432413c281b77ddea452b1967a9c2b012cd8715e727bc329fa8a4ef69f792d8ae929d)
(br 99
(pk 8 30 0x4912e10ec6239c9a55ceec90e4713b2423e3d1528464464f2b98a5b821066e4c18b657f9314f79376111d1491c9453d09765b7d8a53de41b17706121ba1d0d56ef21cca4de506bb27847a7639fdca59a4e98a3a12835d6edbbabf5ce77d4763710050a566298bdf0e1663b9878e435915d250f0220d09e2672cb33fad3387319ca5295b8942575028e96756825f3fd917f3c4bd38bc377b2ab2232b98c6e7f4e815be9c9bba6df70659967d561cef2199a2d0c3d37a3944c3755b18739efaf57ec514af8bf4c25e064c2ee8eafdbb97d8f1c57b4c971bac8bee705fdf961c9569de23dece48a50949bec24e06d0e69d9a09a2c3327abf779c6c8734e8464bf)
(br 91
(pk 7 31 0x81f90b3b3bbedb394b653e5be5f1553a1d6d288e9af2f5efb34a9d0e63194243d915f6d6988e1ca88b82e5723fc438a53969cb3659aca1dc6ef44f175da2623b4c8ff16acf3aa7f8dfe5a897c554c7bef057a304154ff50561cd127bca27b7e1740d44725334e090fb9961733945e49e9d)
(pk 9 33 0x1686fce413268caac3d8317d6c5e72cd9053c82b396db672bbe69a313d5e16a8d030b97ecc3921ef05e9e5f5217f2459c1acace5b39566975035da989a3197fea4896d0c5fc3885c46e7f04d2681b1d08ca43acf7a93a026e9c9c7b32d081cee931997a66f533411fb168dee4e168f4274bf659b60ca4c9cbc42ab290233264e86c740dee2e2cf2755b88150a4dffb243833644d8f8a29bdd67761931c8464a45ab2179b2a10b279b5d9ec3d679962fca682564b28cd26e3b036ed4894bd58a972f8375cbe62f4764b8b95f67b1a23a21997cf64bbe6175928abd08d24ef702b279d6cc2d5d7aa445d3219012921c124508ece192a39d425ca4dc6ed67b8acbe6b395e32f54115c53e659c5c81a8a14d0ca449ab3a753c2ccccda089bb32bd1303681bdca7a6846b68e4b91bbd5ff152977ae76285d6772800cf4f65797c2fd3ad34f4eaf52da44a4e517adaf77794e8c4e8c92e43e5aecaf93e48777a1bd49e4720d93aff15412d86ee57b94aceb689f96239a679b39094d985e5309bbc57538b4729267))))
(br 101
(pk 9 32 0x312ff4f0e5d227d1425f4e428ba1a5f25c9d2ed989f645b12709e2e3d20c36f97f0853d0d779663dc707a1701ffe53da42f9b52c62a651434bc5f122645f083a0ac9a2ec2e2b349e5d2753aacbd53b7b34c22d5ee537871a091f9cbe63ec5cc80a827885ea7add8817b3819e708c5bc57a984f2bd912de4f2d7aab4c86e3fd9e104a9c38bd5bb8be68729814fd8e3db1349ca6f61597fcb02b4c9d3ca6963bd544defb16c5c841eefe482bbace58c9bc42173f00a84afcb13304d2241e39bfbfd7a65bd4669d0d5aa482bb97595e5a0c36da9bd0d899f65f3945f4bd31bfcb0b8c9ca5f434ae21028ebed0d3787a322b98a7441d125d93a1af5279ca629d5bf7cc86a75a643e45be5ae3fd9e1715edf43b925ce5311b5ec96d3639bc13eff74a2fc5a8252634988e0b)
(br 155
(br 103
(pk 9 27 0x844b1f97fa1f77797d4643492bb77a1fb3bd25473eaa59158a667109bce40edfe622ac7c9c9221fb7797d22aac9ce519b310a789e90dfb92aaef19d0e424f598563935e5fd33ecb69f5799e5274f497a81b2741fe692982bc9c4f24fda134ecc3f824ff790f725da4bec575b64edf85627a137f05df3bdfc848ae5f411d056dd96fab9cfbc269c37c819d04c52d49d461d6d9bb9f84bc22b698157c898d7e4fe4727f422ccc9ef053c314f91638b87fb21d71b893f5187e15769893fc3b3cb3472bff51ca7cb29e3d179f4eef8bbefb3c17887e0eb17177c0b49fdc2f50ed809fe54ad0f738a4e5e94cc58907fa9d9eefa0aeecbd5e44f034f5a338be72c8e9770edb4af083e70abb6171b233a1d7fcdf7a2d2b44cb27e570842a754257672b6c1df71716699cb325a8ca3bfd76d37da1109bfe47219e7caa8469e44c962e12c5fdc33fa84fc2bb2b99149e0c577aa1c2e621ff9c7cb)
(br 99
(pk 8 26 0xfe59c2ae70e9de7fb22aec9fc8a2398abf4f164fc95b14e98c15e177d56cd3fd5df52701a694c4856899e557e42c70fddefe12fdedb963f87e9d82791fd3bc4f50fcc93ddfb50efc9cf5d0b682ef856429d16f7eb503672b2e1c77bea3e7197b44d0e77f102bca0aea9392456b6dd8bbf992d56325d0ace45d7a87f6a7ce2edda265af78e5bcef44c08ab3a4efcfaaecd319d07133df8f0b3cb5ef88b1674b389d94399638c4e742bf9e556623ff7ad33f319eab23a15cc2597fafcf9c597f9d862fe7e9d2d47f4ef112bc25a95d56de3f9c97e57e317fa7)
(pk 8 29 0x7ef742172744ec4c5eb6a7537d22217b93a0e1513313a4ff714913f20e04c5e620b8f5452ba13d08569d88e91691086fa76cfde7927e98852c4ff51bf0e6f032e24e93ed4fe0e4b37a2776c6fc3844d260e42df98b8c5611d91f3f7deef52fc4f274de5d25acca45f4610a79469d7ba1dc47cfdeac9bd66692eb4d4edb44c96ef339ee2fc074ebd84e81cb69125adab340dea2b6792278bda66f2e8bf2944d255e5193aaabe274cb2231af846266c7779e57ba060e5203c92edecf3ea6f53167463f2ea4bbd34aecf288e72b7e28d3d6d29550397a1fa74df671331ee07f281b4c842b439bcd25d4b2ee4bf1674ea9c1)))
(br 103
(br 112
(pk 8 29 0x1d2b2191ed8819bdacdeab74bba5ff27f7eb60f7eeaf9e8af0cc675bf4f5ff1940f9d410c98a069eadd226be8c29bddb48190689b0b7e9e87a81fbe99456e2e8727c2c81adc9df27926699c9731699463122ee1d27bff058ce82bdf997054e0c4bfeab57a1a532f34c4bf742049e06a37ba1562508deaf6b34f429bd9af1fb3d454ef54f42d3353a8145dce8052581deac2a6f667417e941206d25b02c5341efc96691e8e3ee5b0ca9a0bd50e3fcb28f91747ef21e93b6e05e9a44913de393b69a4596de6fcffac92e435d16eeda6f6b74cd2dfc9a65eaffb)
(br 102
(pk 8 20 0xbcf7e2872e4cedfced3cb70337efb0b4f9bf87206d7d905eac0b832e93a7b990a6f2a319cb0b9740e4eb12ac2cadfbb10b97d2cfd9e6cd8e7e2583d4ea06a374d5172e745f4f70bfb421f89d5b4894d6d16d22369893ca2bfbf35e5d5a8d7a179419cb6bb435abbd4ecbd54f28dafbef3ed6e5b0b6f9fdd0d2e93efb2fa5d133593f0da72f79037bbfe5f584674f9475b06cdfa0c87debe7dbfe2f0b13ab96a86d7787ee54391d3)
(br 162
(br 97
(pk 7 18 0x21f8c2ef9a8c5eb5e2ff7b37a1635f3ff668b21cce098d7a78d78bdd2f272259efbc1727af6b73458cec740827ee05611f7c63b38d358e9587ec4fb204a0eff1f909df445b8993ec7f3124b81576ef099674e38cbd670f939e45e7b4fbdddfa63cd7e9f04cc9cc95)
(pk 9 28 0xffc0dee4f19b2513775581a05bf4f99c2ba3fca272197bb7e2e1765b0bf69a69aff19cfd8e5915c0540cd7e126bedc47f1d8bfc0d87a99a7b55c2646f391852ba2b7173081b4120cf6ef7d30cb1fe96c232db6fddf0ebd558e4d717e51f9f3bbd51cef9da04cefb3fbe70625a8e25854b8aa0353eb68701ba374bbcbd785d88396ccce2db273283378679d82fee4b85387620393df7fb37d1ee57b295add0eb6881af58a7a6bf7e2596fbd3e35fa7130e4e57fc4f0b99c5729bbd5e0b6a6b34b4ff4f53e1bdc50f09c8e5e90a659d54b1d0c8b95e54162ce4e1be152ba2073989938ad3e1bf176ef032ce121cea0b418fb5b57b1c4d6219f8a79938cb8903339035b7cfbd15f85fa9035919c0e0b35e9f87113f743a069f4b2c96dc566c2198cbbf4c050ff3fa1215c6740f0aea3905f3c4f33a3fabcdfc39860dbbb1c5782f13d74cc2c41b01efdc76369fcf624c9c653713fb137af51c9852b6785ffc3d4ae15f3cc5a76472a205875d506c74ad2e71be6177289a2bbbe6c76143b7087afdde4f22b16dbf290efe86e2cf37f65f6ddc55876db8826ef830751d9164acae38ec8c6bf4b897a2b71885639ff9))
(br 83
(pk 6 20 0x3c9fbf2a126f438ceb7f29d9deb65d13323378d843f728f7f2960ebbc3fcbd2fa7b3ca752ebd50e7d8e90b0a05224b9bd553f6613c8467b379417cf3cbbdf7065f31c5f0d)
(pk 9 30 0x278ceffcf466c9ca5c82a0cd220cfeddd8f3d2aef7d83a3d8560b79077a50d0ababddff778a8171cfb074167e4f7cfde4e5c8e4bfd7c974243fb730fb9869d0d779df76c7279782fb9d2b6143906b9d8546e9435dee30a714b8c8ea1925cc9c2beca6f263e177a7f8aa1a87b303a15c6a7610e593a7e787e175031c92cdc8fd67459e1d435df590a29e8a7b1df343aee18149afe778fd093458ce835197c0b7b79278acf966278ebdc163f596faf2324b9b435ec9de49e5ec508f55b90e2b2793a0ff62fb055b3ec3127b3c1d8335e2f33dde15fff217b944fb33f03bf6f641dce7de120e0454beaf108299f93fcf5d279f73caa76793fcbef68699e9a519b42c5f01bf2720e4fedcf2b72687a5f6799c1ca1512f9ca054d0ae64672e40f660ac173a966df816e53dadc9b030749a8643f73c8e554b333b1e896e5e029c8ce8415cea963c8f66755a2910e964bca3ee867f31269e4fd6c1915e9a91639ca9fe2b6794cc5e625f5937e3948614c4722b2999678e1ca6b3fc884e567aad8edfa44de94ccc4beb29fe9dbd88cd0fc648456cf593499c7957fb8677b9358e0b31a74f17)))))
(pk 0 0 0x0))))))))
(br 177
(br 139
(br 75
(br 167
(pk 7 19 0x165b08efcb9e64be8262cb0ee16a9ca33dcad62ae78f2ed9aece557f1ad5709facfab2e8be0c95aa52f25b0b6949e0b96256b2bc9582d5bd9f945fa363d8e05db1548934153b89c4d7f6ee679bf0fb89a4f1dd8ecb311ac28276e156e909758b1b)
(pk 9 31 0x19e256a3b1e0a956eef5b977c6e023559bd8f1b9b74701a3bb48f2dcb7c95c319665839f3edaad3e63e200d4a3bbd9d2f4bd7a93bdcd66359ff409bbd2682b8bcbf9b677afe532585549b6d27d9492db94897d3e4f3c97d284adc97e256de79ac5b8e6594966559f84fe13aec774ea6f9b90469d92c5fb14d62d2955318c73f658feb6b38fec4db13a44cbc2c535b88b56ed20dcddedf919204d580dd8cd009ed9be034c632f2a3bdd568622db5b9613feaeee231f9eaadc4a4f48a4c5a527f0cd898e36e3704cf2bf382d3e4f5d0ba88de5faaaf744d8442fe2ffee46e4b77b93da4a4b7864352b7f1fe26c27bd58c96ebaf2d7884b3954332d3cd62f4f854d694655f36de58fe259c5b4b6e02bfe1128bf2b621fb8b08ee3735a7cbf2ce6b7a9f3b892f5ee9f31ab0d695bc64154f2dd2ca575ec16d3e5fbd9c509c7ecc6db2e94bc8b5dec6c16d2e58b4fe716379678c7b2eabec8a325c929eeb659b0cb3ddc120ae806f2dec531b07ecbaac722a1974973b3c954b4be5362bdd063f67d689556f529bbde5acaacf3f914ba7b254fdd))
(br 105
(pk 7 26 0x4c04ea82e4f4c95f938f75ca90b9f7728b9fbf201fbdb52d53cbac20381b17e912230bb1fc98ff62664d0bf9135e6f1b7275a82eaf519561caafbad3de0a49e54c4d1777142cf1bd7c673dd3d28421327ab3f92e564bb3b38b8c773ca52ea769257ab422933ed7d8b3e19ca53b2d60d246e936b)
(br 99
(pk 9 28 0x38c0ad9d0e2fcb68b6659eacb6820aaaf7b34882dd99fa0b9ac58cd762a436b390a56ca4d612fda8ee2ac15967b79f521ece5f2794ac97a89b3dfc0a6e58e89b3d5645632494a0828d796425f152db09fcc64f860fc3a6e5f3725b5db0a1df9c5efb5d184a6d4fecf2e82e85b39259c165b796bc4c451d96e286fe7b20c6e515c619dfb62f9211772e967521fb2c8e2cfe4c67f296167d599e6e5f397bcc7997671b1f6729a5ea7b5b4af5194c673177b5aa87f9ef74f4c5c88a85ff91ae497d043f17eef46c0ef30e424f4a5a9472584a89a0c5e91a3bcaf7319ee89f7ae538e085fad6ed964205f6abb31c3949080d06c9e2d54950e5e301afb9594346c72a5f920dc65ea1bd83b8ada84e03445a0c7efce5ea56bb5d7bbead7dc93d96423e321b3899a1e92ed48a7dc15d8dcd946d742d6ed1b522fc5ead2541a0907566f7dc9077fb2f899)
(br 81
(pk 9 32 0xabf3ba5137da8c95ada36177dc9af2faaadd843fe36780d8bacc5f904f9279e68cef7b16fecaf629af0bf5f17d6a1b0380ea409acc0eef1be11eaa91fd66d78a45f85fa7afaf4c9d843f5b17ec7489e527ba528945caf7dad488eb58a792a55155e9af3d8957ca77e37e9549d069ebed6e2f48a1b629af5997d4c054a295b85c2735ef2a3431bc0e48dbe232f9ec4ad2963fa185c8b3b02dc961328da6232ad67a55ebd50c6e4f2e58a5f79dd122834af30419dd0f5e6f4f29118873b3dc53b1777d948336bcbe845532f2cb2dd97dead172a65f17e922a55b31729e09b18ef5b4886e1ba10f4b6930feadeaa32910eeaa98b1e0b99f208fc5554c9e92191b978e5088c89998a449a0ee7d4f35a89a494c9e54824b117cdb4f2c9df6452784ece01343e5f64b223372f51944d3b5a8bc9e928d94d05032d)
(br 113
(pk 0 0 0x0)
(br 124
(pk 6 19 0x5172f51add96256937993aa8bd26b725d695593a4c55f6671eb5a9e94c0e77df797c5ab312c162855e50b5dc2286d3b)
(pk 9 35 0xb724cbe265a58dc7b32e23598bd697a8454a695bd6a4c2ffbc2fe7a37e785ea44a54522f0ccd7a4d9cfb8db14be2d3eca4be2f49a18b58a845b821516ada4354b3cec51dec92cb4a32b5431bbd555041c35acea4545e9da368242ba55236d7b18695f35e8daece237b4eac52da44ba2d9760ace3cad635c937f13172332625aa77a9dd0bcb69da4cb959bed06f577ad68764b55aec538e6dbe70b8f643b5db259c9c0d8fed7a11a7544c1c07fce1799d4617abc57715f24b6b6cd635ad92c0e6cea52db0404606df69eb278732d8c4d08739acfd1305436b33bdeeb45235bd505de98cdc9de9ef1c3aefa4ab4d7c36fce57a8ece779f6945e0a2d4117e3183bd54c34592d3a83bbefcea35995e45372928994d036fc0dbbd7aa0a1cc6e356e281e97ee8075d2cda2d5a22d082a718a95f0e070362bba52cdb92931ac94c5b6b7dc895af01c86ce71181d677b0a80e6e71d9d65b6455d308b86e1fc3439ac372f49dd131253456fdb8d79fd8eb22de585e360b6a34a57ba606b3348dc965f779dfc9c54a4c68207213d9debbece03acedc71a551bbca60a5f638445e8dacc5a82527b5b81eda6efab16af9)))))))
(br 151
(br 99
(pk 8 25 0x84cf3d9fdda37a71674eaf166ba9e629910836636e81efb9116834397a57995661d7ddda4442545d17ab414c69343bed22e53bc18fed099f27971920cb4e394c87ae222d064727cd892654eb62bcbf21c57c709f4f0472827df87407b1c8342dd15ef64d91c2bab5f687bb2cc956c2942552bcb12e22ec85282a4e267c472b343a1afca1befdbb996e56381d5d58b6395d664d1976d38beb67a8ccac42824d594a598dd8ea7252b8f)
(pk 9 30 0x388c7f22559fdc92ac994438e43e256d12b7241c9b1f363ce4e1306e66e0fdc86b6d79e411808d0d9298d8f7dc9ce5841acd2fe4df1516acbb59e1d32a1d740bd3d2667ced7394a17120d7a8ee52d93ac62660473610cefdc7dcb181b3932a711c2a2e77a6716cc7b57739377173b8338ea085d64ae65a9ca742ef190ba4928c6a66f429c7b2c976381b250b9c98f1dc67778be84972731e5bba59b3c2741a4c472117e77a09ba858db6871525c4aa77612e32c4e25d749e5f2993a1d430c39a744c4321e58cfba4d77baafc59d1716cce2123ac8971ef6658974cd7dd988e7958aab108b8b30b8b6af1ccd89e32872cd379685658be4ab5f0c85cbc64e7b0cea1372a4eed11d666d76a451a7b1f1e6585785e6c658f2fb3fc81b5d9e56289e542631e2bbbd11c7396327b62a98dca56ab5ab1d8a4f63eda4e975a737eef4dfd9a0c9711cbfeeef103cb56a0d6a7b15d0e4e9e54a338c9d267949e42bb521befc39a719c5a579293bba4192b2d64a66feee0d5))
(br 119
(br 167
(pk 7 20 0x6467f78dd93b1884c336b3c664edc89a330d985a432e3b39de99c396bcb90c9dc4da73bc5d376f89be365a4c09361366cc69384ad3b8ced6d6db48bbeab76aec675a8cac9fcd25f40b3cba4292946bb7)
(br 175
(pk 7 23 0x1af04ea16287a52822f9d9acc7c892de8b6df916dbc357a4c9ea363c4751cf233192f833824127b3904739ef0e4d7f9cc26b27546fce6bd2485e5e8bef8ce319aec8ee1ca503db3bbd76b29b2d97c33629de9b437e762f9610eb7e5da7b2411373f392e2f9e50cc092e771f89731b24df14e936c2b51de0936c78fcc502324baed06727d867a31c8fcb6719ea59f)
(br 187
(br 99
(pk 7 18 0xafcf2999f36e211e0496475192a4e595c57aaacb1852e2812bc9997e492cb323595eb225d3a7e1491caf06c876211c94f69e27494b704841b526f65b1c8d67e13bbf826fc8e1c83618c09bd214da4c640dc983134879255811675de84a5e504f39e26d902a9f8e1)
(pk 9 28 0x5ca13f8aecf590cd85465b2fbbd035525815eb45f360bcafde43e42b50cda8cb6714d934ad52db67f93bd7ca777978b7f29ec60cc862619921ee6d5694e331ff2708a11af525398979efdf06def8df455ce9d5119efdeaa0a2bcfc0a6e77b7a743a64efcad2742284f2af13a8ff3dc220da7a495b3be753be262fa5adfed4647fbfee9088c8eec76596d3aa4cbef62d164b977a433632ef527b9ee9d639ee7e61922d2dadcf7522b8ca752bb8853d036917c845e06c3faaefb2cd7a0621635bb0bbc66083738c625cecd95bea00fad6bc06adc8adb55871edbf0453aad496d9370206cad9115dd6e4726c5ca1c8ac25f6dbbcc6854cad2748ff0364994ac8bc9ec9e76b76177aaa81a265f4111d4ede9b6ef259de5ea76b0528a5f1893e76db40dc4656fbcda8c2bcf6e68531a9d02bb949b8c2b8a7df6c0b3b1951cbc714ee4bc622bb1d3b53bbee32fb367e033e3353b3288b31a0671931976cd8fc88c0d91c81a99854e8177d3a26c8e29ab040aec2631025723a2a0d6ee239b4ed66903f2d672711aa88195e4d6d95fdcad6b1ca5))
(pk 7 21 0xcfe365b66f2f8b4bd1dcfb5277b3e9cde996724f15fcecdeb21eaaa066f45b36530b502a7ab16fc54e9f37b1e3f5943c11b74ed798648c6e2b25f6d9b9718be11736e26fb6dbce25f6da12cf929dc63b97d6573d54e815b6269dc3bb793b3f5929cdedb4e94c9db7a4eebf5c883eedb2bd969b27e4a058f3edaf43a0653551ca5))))
(br 102
(pk 4 10 0x3d27afad55a792daaf6c16fb591921)
(br 71
(pk 9 39 0x30a045b2a579decc5f05b73df3c814f1bcbf12d674e45f559b0bf9ee41cf1cea13d7bd99dcf28cea6c676959116760b490dc14b21b839bd3ebab1c15849fcf7152778dc1502f9c17e33ced8975a0dc0fe6dc34993b9e67637ea6a8277963c3a81612f93e4b41bee4dcf2ef17b305e2e67256ef37dff5bb6cbeaa5781fec67b1fc966df561caa69cf2779797ef501c5e2a8193f84c61819522e2bdde9b9270c7e9d9c6cbd506164361925d858f63a9d562e9b8d2df30f16dbd55424eb7522fd07361b9c6fd32a30502a68397e9134e153389b02b39601ac2b2b756aadeadb53c90962fdc506cf61313b9676e12712ca8fd3abd56406a76e2524d29f434ad644c658e0a4d0e66c16b28423a1ae951bbcaf5d1786635ed22a7ce10ec475d08fdeb3528ed9e6bd73ba41c8ac70e9e6b4be198643c2b741864ca0a62cf419dad78b90b0ebfe7e3cab358aad2bddff61a4c84ba0c16ba6e459259ead4e2ea5065de5c875664a175d9b6b02f17f2debd45354f25f93dee436a03a8eb24d05554917efe53)
(br 112
(pk 5 20 0x9b5d17b0addea866259c1bec9b794aa76b036b3aec0e420b07bee7f)
(br 97
(pk 4 10 0x19052f9ca2f3963ad564d20b)
(br 115
(pk 9 40 0x5cbfc8eea71f94cb97797c5a0e4a9bcb2ba530c5aa5ec788e65496d9dbd4326582a764541b8d6e728fd13193885cdd56f51686672e266cef4ce93596ddc33134f5e4ba0d6e3f169119cabacdadab3abf2e41baac64e59b5209f8937e8325ce525b8d5632b744d5f8b40d1ddeab263c66abcd982ecb00a2e65563f6fcbcaf2fbbd6ef516fd966f2fb6eea4eab1b899b7e2f3954e5f89b26f2c5ca50672addea531b83936c2ab5b82e3bb2cc9c4dd4eb2f56308e795798c30ae3714f7aef0cb5e4460702db49b111dc547282f96906eba6922ae7432bd66792916a1955690dd514b5e7945f8d336a7b52dc77595514f78bf3486eb75341ad5eaab43db07945d6eb34cb819880f1b43d48bbc5ef272e24068ded97a9f76ab6b88c7e5334a1a52da11c86cdeb535e912d58dc4c8640d2bce233b9ded9cb3db4729b8b7de431be13bd85c6b3b277b17ca9259f1294c2faa9f7a8b56d33813549cbbf55ac936b93c97eb5172d564c8a618b488dea830b)
(pk 8 36 0x1464d39bf65f1939408d76df15f227836516036b3a47f8df8463957ab345df1bca37edcb307154e56e2f639ca961cbbcbf0bf6f1f38e7892ad95a8b2322278f37b7f8cb2c7f125e954394b2bee5519ad3dda4147902d6d537e784bb35d3dc1eab5c672368bcde5d3945fed8b64d9882b3c67c8bf639a4bad78728ced9897e4ce38c67cb3d7f9557c542c7d9c9ca620a059937c2cf6cdf39e30ccacab64b3c78b64b6bcba77)))))))))
(br 183
(br 139
(br 105
(pk 8 25 0x20c2d43c9c85672fbed262acbf1cbeedfcec37f45b27172af8bd5e4ba56b2708a4deaf28363bec473f2cea61be2e5e08feeab6f27fdd89bad0bd4bc9caa311c0e42b3a4df6535de59c82f644efdc2fc6b50f58371f23971e4460aab5a93d843f871b98b3cbe6f64e678b98e862f26b3d658f37954a0af8e4a0a95b1e8771a49d6a25168b8a40b9ca098b8ca78fab2682f644a2a932bdea7e1543542a77aa55687799f27a0acb63bfe6f2797c2679088a8ce69298998dd3eb3a4d3b4db0c9)
(br 99
(pk 8 32 0x1c60659b0b06cf2fd25676f3be1d477a8835b4a053748ac85f9521a9268dfc4c5e576427d913f29eab4879b11ca485da432acf21cdcf2c5c441ad9c7ec845dc3367f782872f6cac7984b8bb5768721dbc84552906f2874dc9136ef047cc1b3ca447434d3f24935f6df46ee6aacbe62538e2906f2b3f0ae89b966e2606dc468d9a419a1389b4f44699afb93d93b238225fa7a538e43664df1ace0120f08237659a6c9bf5bfc3962418dcaf56988aaeca7bc20e132b5d845059e624dc329490cd6c9b15e2599c4bf151bb0b1c85286d3beb60cd0bdefdea6cc6625220d7672ada5613b0acb1fbcad3724bd90684fd49909ef6767f202e16fcb)
(br 81
(br 167
(pk 8 22 0x13935debe02a0844473da7e7b745f5267f90fc724f59a0b9524cfcf2fbfe829da4a442749a8d5ab652fb17bbcbf15b9ede1cb3d54d7a7a074205b3884b64d1789f54b44ab20aa3269bc276e8553d721c8663df7aebdbea44b96384d0a2f4afb2cd58b4c9c9d8e45aefab4439de494ae37d0834ccae03d0556afcc7f42bb78aef0dba0511c5aa3814dd938625af2de9f69e2f6e99e97082fce44bde59ab488722763cb95b3c959b)
(br 162
(pk 8 30 0x45913fd83c1203ea4aef8aa0989b6e5735f30e90ff56712e3c7795a36a33bc9eaa4dfa92906c5344dc24da0deaa3934282bcd98b75af38c15940a4d989f9f9f6c459b814439b2bb8548b29a49c8a61e311dbaa36f0ae3728f06b3a8c9ac39e15d549e5a00d93d4ef7d98d3b7e54943610aeef45a7707366bd9e9eaa967749b4f3cd9ca457f062fe1a1526ecc94a6426bd264f6151aa94a68119b6215c9ef272a490ace5a1ca7b31b766d248f8e37e270af8e4f31d4897f38857a6f08fea2dc92a968df0541312fc6fc4f20cd6d3613)
(pk 8 36 0x2a4f5194d225f9bf08bb349769f3accd8b50bc489c360572fc297ac127ce8a12afb4834ceb5c73b02e7b74476f29057771b78bf597135e72911c16d8de14cda0b1e53c25aaaf2b3908042fd9995c4134ed24475926a18bddeaa63d3cf6dd2567e381cf5f2fd77bbe45414a7b5529a4c474ed24a5672781c27329098ad40bff25303c4c2727a49497254794a82532927bbeccd790309dea778c52bc82d6cd966ef1501e6bd133938939454c4dc2fc6e42f3c4f24d9152c89c414555495ff410986dcd96c02b32b01e056548bbe2ae26237863ff06f56daebc5fa4aceefb88058f3971c4d792d3f)))
(br 113
(pk 0 0 0x0)
(br 87
(pk 9 34 0x5f82b97e9415c09395d5fc36db599b493e39fbf9c2b89c3de58aff35db8c2ff0a0aac2fdf34ff3bf037d8aee2a7297cf9d65540da49c5cfd6332cbb2fa0a1aad8f4bc44217493808399b37d54c9d0a89594939960207e110cce586d67f4be5486d8cabc79fbf9c6f89cd20e1fa0c9ac7ac803c55686c4390084a5fadb1e0bf4da7aa304ff46eab6395c2b89c5e633f61b03b09762fdec81a926e08f6854c42673ec28f2cbf7e763cdf2985d2a08ce0984e372102fc5c2735e62819cb1363ca68f727b7cc866ca6cd16689c6729b2eb4cb7171b6d9e5b2915d655604efb427f673c39dc7360a62f981b4f43f5b15d46637d9497d05c45ebb0fc1d565f80555646729ace86c7fa806ca67b03febd5674372417e07028578320ca9c4dd8e7ab94d79bf367eb3a370e210bf0b814aec794cc9d8f5641b775ee5f68242390cdbf04ca67e1fb94e30ba1e118f1356af72637dc96dc64397365a16726a13f5598b1e171ca1b7aacee8150573a49a455f9cbedf46572b9a370eaedc51b592cb15d)
(pk 7 24 0x25059e58a9f9bd1b5b2fcba15525f26dfe7eb561088d2b790f8c2bf11eeac4478e6346cbf59a5d1ee07360972c02911b9bcc65f974bed20bf4b058f0c74bf684159eaecb76704e9b2da4ee87b2fd66accba82425f46cd22fc0e764d9132fc84b48190d5))))))
(br 119
(br 99
(pk 7 21 0x4932d6d27ee11e482e7bd4c45583067b9ef0f8985e520bd492b65386c7b2232569df21f9e5b9228eec79743f82abb39dec789d67b2fcdd97a4db8a4d7622cf68331252bde53ca771a4b2ca65ec38620be4a556c792a0a9d08de937d97acf43a1b211c93e04312764bed55de4d9108e11d85561121a75f)
(pk 9 42 0x2e98b8ab43d299358ebb618693f23b98d8f13a44b6814ff436cf4397d562d0b8cefce2f07b1397d96ab4d8b50f797a924a2992fa82d18db69e9496c5a8737203f2d4cdea4c5e3ba492925ed761737c672297af577db85342829b7d96ca49f54de0fc861965899edc87e335ce67f7db61fae98dcd2fa754e658c66598c3f211dbc2d5e89e4d11db776cf13c452d63c5c57d586f3b0bc2ead51c9a2ee238cc56a7aa9fa9c3f4e8e6a8c670cc9d2eb3d053fbe4db4929c8b763a110a74591ff17aabf55209787a71b6a8c9a0fe1a74ef2773c43424ebbd545fb7e44186b641390afe25b4f14b789ebec7aac5fa70bc0b045cdf85d9ee32264e170e5be714281911815ecc3639e563c2eab1491dc6089d415b0861bdadc179fe2b50b1e3f0f49d96246e5cb8a07964eddfe487b62131d7e1c86d31ae4dcb8d036793a5f49bcaac2ed7cd99e42cb51b1c7e33adc72ad2749a412aa579e521cda5094d796aab4ecdb89c4ee5314eda0bc889d01007cc929c6da55bc981f7))
(br 157
(pk 4 8 0xb3aad3d54f3025de22ee398edca9c77)
(br 175
(pk 6 17 0x2364994158f2f58906149e7288e82fce276c915b6873f46e184ec78dc9e4e829a4775b9bc671cb3f8887493f2fb89bd6ea4c60b)
(br 151
(pk 8 30 0x3709d2b2f4e53e757e26dce3bb8d0f968ecbe4e884cf8e69d56ed6da105193aec7185179972c019f2f60454fff354e23b8184996e56dd929d48b24287cb16e9c138763b92791cb65765b82419657ca43d19767ec37057797af51ca1e0993bbc9e8713873b64ef103a7d9bf4f426cbbd2672a08873ee342390bdb243379659a7aa7349f011bf8e53328b4c4a09b6e531cce5dc76372f50eb25782b8c137ab188d5d93ce543bd49d41a44bf3e4dd391c42b2ff97ce5411ddc602c0b897d043d275293e0ae36318cbd7a93af72bea88796f523a99ea59554a9b11c72b37e564e456d9ca2a734dd75236564d38b297dda09a9d578f204211571a3a568777954dc77719c7d45f9767)
(br 155
(br 99
(pk 8 36 0x2aa5cb13d846729a1b5aa5603de8bb2250afcea130364f6babf454c65126383188f5840e7dd99ca95ad4bf046ac8a32c03d29ca5f866b357ec2ab55bb3c90e06da5daf48ec4e3770a03c473940acae6aea95aad7622c3bea7ea19c9657ccb205670b9e1e43dfb1511f2cc556b3612fe39c4fb0a2eeb37a88e72f7909527138c341bd608b6f5432fd3a1ce262494a31a7613944732e0aad225fc790e219e50eab06c4f23a35f67227642273c3314c18d18a7906258496651e361d4e112454906ba8750f24b33941167cbcf77866b6418af4a3186ef4f4f6b38aec76ee1994f13d40360c44fd9c4a525de47053f1641111b0653054bf476b6c46501241b3acb5ddf9612e33f047774f4e3f652df4bb43c9734be86b9d11d8415569d)
(br 87
(pk 8 27 0xa68709cb3df961cb105e624638f2caab1e09f10e52a5716eac77a852686fb99616742eff2d9e15e097ec9bef5276671963a7e3f72f1e5b4e5055ab3c5fa061cc7c3c56544ad58f557cddf28b2fbd505312ab05621fc885e432462b2b31caaa48cef57eb0b1e5f2a312c81aaf104bf409ca0abb1715e834382b3e8d28e51fa909e89c0da1109b27281cec26bc2e950d87dc0b0b270ea5714990c694a070c2a9d0ae40b9ae29413c3425e8b2903964bc822241c72057c81c2f51eb962f6fc2ec42bb7c62aa83061c6c60cdf853f1c6628de2c2f555acf1e4515e9d33c4acfd8acca584beab18e3d0220d6aab623fe222cc7e3866553c0a536fa57b9adf8260fc2a8c9d4211394bb98241c79134f13d88f9fd44f20f793aa3aaab0262e33c13b30367)
(pk 9 46 0x542e5f394552b01f655fbe61d0b803ecb9a72a0df5e1d860358ec25ff466bcb2be591e9032257fb6ef568ce80a5f81310ba064f469af42b57e97e13ddffbbec2e4f053f438cb40efeda65fa807b0f7fee697dab45b9da8dde7db5e4f57aaa5038b6b29d53b1e37f9617522bc85ea5f5385db6c79af77a4f46ada52720380a32afa455affa0ce5f74a394393a3f2dd983132ecefc9d5cec22fc5b1743bebd29c573bbe8765e3ca4f76bc47820bf51a7a1d67b6d66c3eefb276fd7da8d66ad7fd5e46a097d78c4140bf9445acdb6830eb3d855ac71a55afb3f53efcfb6bcfb9119d27a845b15c787e9d43c90a90cff3f298893f704626820341c861b17c9e7bcf4b62045556cb394b696cd0d8e5f6452917e6717388b63857a1b3c14bf01a7e7d8b97d554ef56136cb3a425f7128b14ff4bd0bf9dd917c63271e40d9924e25f96cbed79b61759b8c06bd4af2daa9af393dd3a205099d294bd9c42f67)))
(pk 7 22 0x9b4d34ab50d2f59edf534bd49217e9b9f71ecdd05f3559ca797e8505fb7cee0fc6ec4a9ee6e6dc2b82d0432cae95a1adcb892117ee35bf9394d7d90f997f0c16054d5685f9caa877fd31812049a3b99c276be0a44dbf5aa7b6638cbf5e97fe5989ca1c950ac90599f0467f76f105cd6f8d2caad659cb8f)))))))
(br 105
(br 71
(pk 0 0 0x0)
(br 89
(pk 2 2 0xb9e2d)
(br 145
(pk 0 0 0x0)
(br 139
(pk 9 30 0x1473cfb9e5a606c19a6bf2d28ab3d3b2f9b6d613d28bd92cb13df1e1e7bdf52d05cf7c86172df20230ba50fc97716932011a56dc38ab171e4e52d59712666c7e733cc8bd52aac8976c4a8253b44cd69b7102315dc4634c3af44d92896897143aaf7dbe6d9ea5a36fbf6705d96bb8625c2ed39b0b536df12a784c7aa08c5f5f2933eda524c59e17b24984c09cd97a4db7cf2099695a592fc2e7945ccd9a5b6339094e4e0f9cafdfaa068be933e27cc8154b672c8250e86c84a58f37dde8b4d2771b62f9cacb0551243622fc82131139b37d44a091366e649b3f0aa51094a092fb9ee86c372fdf9db6a2567461c5b3cbe2fd04f2a1b48bbd7be3ba7c97713905f42d371ef9a65a89a766b12c91297e3e77ac3a1b88d3f6a327026418665b7e42be396676b5358e53e92c612297d4f592c9d3689b793fc09f9215ab0ace48c94ed93a7c17395d)
(pk 8 31 0x24864e84f739154afce86c06ad44b2567699bf9b318958e5d5d8e586b294d7a1bfb15c4a6e931afc9cd34f1cace9b31f91dc5d0e6f0f2e98c7f65a4dcec390983f0ad659e23837f286b3966904c06aced34d8b4c6a7437dfaa9f0e51f8c662d9655632ac89b3a59d390e7ed3b49a891cb6a579726fce235ccdac8b954ba4ba1d56b5196fb5aed6764ef7520e7ecbed3820ab658f41aecc4972a99538baf7922fc17102ead0ac9e93e5c454fd294a6c77438b4c7df4ff12f5)))))
(br 99
(br 201
(br 155
(pk 9 26 0x218dd939e43c1991166f1518bdbf4638e1d3590497a763cca3121d1cb54b897cf6eefd1bf1cb5651af74571969c6b488aa1b15ec8fb3ed6d2c1114d34ebc278704b95d0dc68e7b22a594a211a75ec4ddb3ee13a2763c8931dc6ab41fe9653c876be4fc614a53adaecc60a35becb631c972bb8cc76e576035a687e6c87ef28a6120a1e392e034470553f7c253f3d80d1915c334f061f92acc391506cf09c3aaa7ce5b77c08d0d9b931d3a1d65e5114bb1b52652aab343ad9aebf1284b1be5a4152dd94f13c67fb9943a488e39dd21cef87f0f8cf6a398cc7afd4e23b1eb2c72c835f13a4916c0bf665b155a51911d0c23a750dd908f8e2ca56f10e4a28df6a79652fc08df93af2c8e9fa5096d6af13af3fef4670fe4deeef90657e958894a87e2daeecb1cc7e42cce3616c4f912fb8ad92b97c197eeba9a5f6a319d27a45295e9325c699894c9cea447af20499d0ecb1e049594d84be8355b1cca0a329328e4bb17919dec47764c6efa1b2993cc7f84e33948ca4cf9d0cf69d106647b4eacdfa8a5f80af253469f2aeae6a3b0bf03567ce2390d948187196452b08f0915394a58f41b31b)
(pk 8 29 0x4a2295c86ecebb117bd34ab4726357e251aecd9317126579424dc88b51dc549df31faec97dd7e9069d3951a2797f0d8f0744eaeecbe7022293ab3a1b275edebb46bf5f9c5fb14c6770d32fc7e5ea280d1dc94f293ac73955f8bb3f1dd8e1d59ce557ec49d7b588e6346b1e8126e4b2e1cad3593af9263b5088e75e6b15d028d27567ef90edfaec8d2b947cb4949857138aa75e4391d5a52c7a0a0cc624a1a0495def30ed37bb3c9e592fcf7c42dc09ed06dd11ca5253a277f56a398d81d4396c54bf09c47a7))
(br 71
(pk 0 0 0x0)
(br 225
(pk 8 29 0xc4f732692e9af4d8e3650efb551cbbd5ac7cf2f80ab687bb0ad365d8bf8dad56711ccaaaccca2e9b9343364bec70bf03cf7c7f7c2e808ae158dcd26e5bafb1dc49aee7a6deeaa11ed40b65c64d812cd6a8d8bf2915c72c7251d1088ee331b0803ba9b2e9cb4e2ea28ba8d5b5561591472dd1b928bddefb556b1f85f865889ee2fd7b8bf719f91675e275eb2d2f744d1a5d6f)
(br 189
(br 155
(pk 9 28 0x13af07a94b31b92fb166371ca43a6520d390d891b453ed26ef69064864ee8cf8dc38653d8f1290cae24e341b15ca5558505675687be42727f121ee96615ecac39dba13c09ee4a4f9d48d794151ab43d557794b742727acd6cc1251f8cb6dda0c3d7e88eb3054acc91a5b40b7eb32927a56868321e39513c4a842711d05891b11d843ac782a8e81453743d59d391a3f5c6692bb76cb59c54f0f9623423a186877793d6574ab61678669cca40b159dc49eef7daaa747dcfb846f94aca455c4d65777b8cd793da6427bbedc6654eaef21358a9bf912453d15349954746f8a5396c9c4964af448a3d96246d8cf2a7f9148361c73890aedc6fd25c272bc570f4c69d7a4dde595f4ff638a9dec4d64586872fc15cf51ccf4f1128777accca03c8a238758e7bc09758f55b5)
(pk 8 24 0xdd638eeb52751a423586eb5870eacf0d93cf2849d3cc68e52a7ebac21fa35843a87e243e32d4653d1543716397e30ae864bf214a1f8ca35850e836219274570ac5445ad43a87630fc5526ecdd7cd676298c851a4ebdaf2c2743abb5d2f936042250f8f2a948ce1588e06dfac5439b92159a356a728d79e2fcd2c7b0d382b81d578509c72afcbf1dd8e425f05fc1d390e832399ee2472b35aaad063b8daa75b11a860a75e6320b890aef9d0e3ba190c4e23a579643acb9481bb087898d4e922382a199013a5e193a1d32b14e5590567904cae8a38c87455e5cd59bdd5f84e95e5bf71f1b))
(pk 8 22 0x6f008bb3af46d476fc8d912e84e658a4e857b267a2864dcdd3753ac4142750cc88b61f733f1ccf5ab4d668d151ddbc6f6b3746b233574c3ee6ed963e6cab9d7c93c9750c7426caddf95eab0cb29ec521a108b397789ebbba2a37599b95a9ae9c599b08132619c6f88e4c427cdd3905bc69c346ca7b2ef38c6ad827c521acd986675e2cc30561718ae31ecf111b86d4721fba895501e02599d7bbd31f2796bcb0551b0c8de1f2c9d35988e556a70cae9bcce00dd5b7b2c0b1b1ca1a9cbf)))))
(br 93
(br 137
(pk 5 21 0x6596b37e80a1935b6c72370213bb4a46e3f6990c572d10f96c69d81cf66f)
(pk 9 28 0x79610fc3d92dd13acdd98a8e48dc55a926ce7ce0b5aceebb41275746921b14b64370335ee99ab57672aab6dc7e44373692865ddd5abde75e2065d9d7a11e5752821e38763a45faf740d3af21f74ba207a6c9d1a425a4ebc3a69214ff5693af5862ea538a049d32e0b1d0ea9c69d7bd49d252159c64e6363c8c5f39a4b313c911cdd206c9ff4e559cb632d34ff46df3b75ea7ac6988661fc98e724091c8d6910966f913e5895672232dad0edb2120ee92ea4322378f968a434e9ba82f52543bf280f5aa565db121f1c8a1d12d9aaf1e219910dd92ec9dde396ea1d8f5d0100111def0484b3f132db37b14be21ef1524cd8dfcdb58de62dd155de38e4920e491d21db924de0162ac94b3dc464bd2bddf24a144d3b156d9669735ad51b59e75ec7852ddc7875da8d5af52110f18d9c464470137403de18f06364db39ba86c4ddc520bf675e4d978c402545943ddb721c6e9b62acadd6609a376cb3b89c89b49dd6f275e922f156b2ca1cde6b5b83e58792f5beae8b875d92cc46ef59cb3429d79ba021398b6c72f7038c6df2c9d5a9aea9fa6f21aea3669c3b6cb762bb212d63))
(br 155
(br 162
(pk 8 26 0x1c6aa899652896348a8db6cf720a79ba57aaef59aa259e8dc19ca32bb4ae19de2a22a1b38b29fe7bc4d094a4d5475e51c2719fca1e8275d4b3f14ac8adbfd1295ec98b8931a7fbfe42935128d915b682ef292fc719d7b1e2bd91d4f155da3672b1ef9cc6bab3c2722b6c40d963f7432835da4a051a2b671b52b22c050f5545f84fc464a4dd4f229fa32c213ace57650573e7b23240ee9cac794995b74638d28ab9addddec282db27d9827233413e786709f3b1e8d83aca3e7fd275fba5222432df6d8b82c4853dc276209f3ca4cadbf509731a484ba506e35672cf5593b090d88e2978312ea486c9f74531bc72345b77984a381e5f6554a4b25493448878ec2ad5551fa9eb669df0d91ac5ac054a8d712450ad66db87)
(pk 8 29 0xb291cf41875598be3a6287218131a75e67b8992ced8a99e22e48a3c0e3867bcb3218215cd69d7ada0aef0eaed044e71679950e3395e82bb4ebd8f1b0ca28b6ba0f7816da55990a36df8af65fa7eae875e1ebbc89bdcdf7e98d3af32c9cd34f09c9d8617ea48121dd174079888b0f5b6b3359143ac74094d9d547ce7e50754767a5b27ef789e2701a67c894964bc5b19825daf8877661993f18b6cf05ab734b39287538f9adfb0b772a3270a67b9b67c703b02ca0acb3856b04f7b8e7f299f4694672fbbc8522c252821e8a99444a365f91b275e14bbb609dca7bb131cfd5d6f8b84f3222d7501e15a35ea1d559578e7298a1dc4d78f))
(br 139
(pk 8 33 0x16dc5ee0bee321125cc505f305ff471d9c9e6cf706cc9e7532c0dbe6de9ee6f44e275fd867b99ce31b1882929bd42549cc7c217e270369feb35b6721f3e4e8442ba8310d751b728fd5986ea8bac60ff3c2bad1fa2e2a15a44a4275949b3949c4227dd0545f1487ea2505c4a5f97bbd5a29c56b1f397554577a856b6dd8e524c6e1c44d93fbaa98c5cfebed3d35ed31c8622fcddc6f531efcb315568bf8181556e26355311ca546e36c388736175790da1cf7b3526fb17ea4cb098650db609bbdee5ebb5197d248465b17f058a5689bc6866371699a71b310baedee84b6b58841b2d)
(pk 9 33 0x1acb2425f556da05c6835d9ac4f2d39619290dfea48bf1034f7dcfe8bc5a2a5f0c9bb9a156263fe7aa7ed121681a25b505764e9e62826bdef361cd9a67c3655138397ceb521d6a12939bac2dde05b69d4277ed904fb3f3085f380d55bf43ae15a873363f63aef4c27a55d327c5017aa82355fe808cac0dd334f726f50d56a4c5b7df7a939465c97da70dacd5ab586e6b12896aad49e7e52192d63cc55d3144ee52c8a3b2955691328b49a3f312d4da72bdc9e135f3f121ccd923939af6397e27909345a1693eab18bbd49d468422e3fb38171918c2eba4dfd31e06c53e73f57641222d0689b6c976598d5a8d0365273196a4b3df9c728ad09fa25a4fc48c65f8978c729749a6f45f96dc62734c2fe6cc640b5e5d21e4e5f157e767d904e16feb8ccab2bb2dbdea8c61d0b4bac58163d546577c4d3f52741c66e2ee2858e4ea34bad3b3c6ce302e5a4566bb5199767269378ecf7aa0494c47e6e5c49476b87))))))))))
(br 139
(br 105
(br 183
(br 137
(br 103
(pk 7 23 0x65fdd3e57a4a0a66aff758fc4ba1defde8281b2174b2715ddbe56a79d7fb084fdca64ee75d6e948ca8efedae71459b9ca4bb3d4495e2a73b236bcf76232f3c5ccb3ed23a2625e4105e182e103d3f5f05d053c3f1bd51fb8e49e627b97bce3edc72ca264617faf)
(br 87
(pk 8 23 0x12377a8546ff82ef2f599f567ab5d48dff59afb28193e5cc89766e6ba8d5a1ebce292f0a9c8d7d126fc1eced26ef87d3eab088e66c9b24c14d25f412bf7e06dff5da8ac8fc229e84c83f71bf370369302845ff41099e75926e99c4ca4d55923227c63feb1c967be0a2fc9c310f90bbeffa8bbd4eb2d93e119746422f7294707c5f3f14f1cec098f40ed34177a71e74e77be79ce3ae294e8ca226b969aeedab3b7089da397)
(pk 9 26 0xef78c51948fb8c418fe5cdd0e349f8caaf3bd2b72e6cef43f425259692a35cbd9755a1a1da44871fef80bae2e08946429be74ef9f9946e1f8292f3b13bd777c5c7e1e85ca72c08c4e4d22427db4b271cbee7df3a1fbce77d75e9d8485a1b9fbbe637cc9d26f2c06a8b1f60e4eeb49732fdf88ce4438f8dc15093dc5c9d07e6d9399565c784098e5647e95b0e387f4464e72fb6d82a18dc158492edb0555bbe2f7582736719d85f830ba7a26ce7be3e1272bc4e82826cb71568fdb611514efdc9be391936348d2a49ead4f5361c7f9373b7fdd29e93fdc69eb3dc3e07e74f74d97ca4a8140f9386f967265f1936af516249923973cec743b4d8285df348cc649ce8720fcd9961bacb95d9c64dae17ce7b452e2d20b57d373b38a187c22f3b6d6479c1df34917c3427649dd6390669fd12baf1b9471d945b88da643889d64d9c93ae34b89d918831f5690b88f08c4d3ce91367f7c89bad85cec3669e39c744eb1ba8f2c5f3dca9f6f3a1cad69b0b1c3eefcd9dae29e9b12e758545479732f9665979a60fde8d37d9882d687c5e078699e4384839cfed17a8c5ccbc99f0e50c5a4fdd9369feb0ff1c9bcb288b8739389d1685f0873a6db4d)))
(br 112
(pk 8 22 0xc5231ee18931a6d472e0f6ab1e0c1bf13cd1d84df9665dc62775eff1d3e437051fbfe169bf2a220565ecb1e8766f0aaee9a457fa884cdf5971700d90899a098b7fff20c5f5bd2ff2f1336fd4487dc674a12c312f9868af0defbb4fed364eb1d3b416bba8c22b3a4c8e2bc84578b42745ba485ff098a9f61795552bd2b3daee86caa9d51955264233b6d7b9529dcf547a613f26bb93b8e703b7e12740cde9bd0daff37e25f2ea4d39d9b722871e7dcde127639bd29e27fd28a4a8aa226f65aff48a7a12737ac28194c99a64af3b48910fa920ddee98a5893d4a3ceaf308528c8e939f)
(br 102
(pk 9 24 0x2e38f7a5951b4d44b9173f7e4ef6b123c8cecf04e3dcdfe35e5b96519e5f686054396cf0f47e4e88fba5624ac4aaab43dfb514a147e63dc8cecf5fe2f3c96f18d7aea1d2219fec7d6533524ead436cf4ecbfc5d44fb37a5a39d5c93cd3911681d3be27df9291483b17d79ff9561ad217af8a637a0b8df72fe612798321e119417df5b6e6a999e4fccbee8ca4711ee4bd7396435f394bb36045f66990d768da47e0732aede4fb1e897a54536f39d251974f2e99bff81b59c623fb6ea44eb869493c42b9251270fc9b172e70f9e777dc618f3a1168bfeca6ca4b96ebbd3949d41f9167c8532c5c9f85c5aad2b54a193c5ccd86d4ef18a5f616a7d113de4a73c43674343972c65cbaad6a3ce845771a6c47c62d3cd9c4ad225a259e1ade81348d52a9dee9ace91b9a2e76d4484e16793a3907f7)
(br 92
(pk 8 26 0x7d90d761baee1249f9df96af3ae2f8887f6736d0d0afbcb6b85fe546054d5d85de4c06ea8bea186fcd1705b3bab28c446dd587d7caa4d21bdc2e79561688b2c14df6705dc29af2faa844ba84faf476db59c024befb3f1b70d2e720b97dc9cf2169c8453e16d521d197442393f10f4b942d27f85c5f42272a4414a65a05cf212ace59b392bc0b9385f640e4d25cc9cfcf32619a09bee6237dce72aa5e80d65975c657acd10b29710b94bafe21d7b5ec481da88391d0eb85471cb96612eb8a8ab596ab073b4bea21d10b94fc1d7165b7d84e5dbf2fd7432bdbab295ad576c40d8890afc53ecf37b2765c5efd87eba3b4fdc52e1a5ba9d98ff432bd3eb54252b629a0afef2332e3e16c34c3b69d)
(br 97
(pk 9 26 0x34cd25cc99550ca857dcf3464f4bc95ba79c225aa7aaf1953a699bf0ad5518bbab7acaa3f099a62bee9feb34b9d4763704409e9a7aad2a24f4fdc837bc30b68ce1ce34f2d8414976fd3e9d9a5ef3fcaae3372e75c0d56556fd3a154a1515b27d6cb929a746f395e4992eee7926befb0ba09c993aa30d7a7ad36fc676af59e7a4be57b74944ae936ccba29feb90890e4caf19c69abf6a606d65f4ce559d85449bee2e7ac0bf4fddd6725787e65949c44e5558558f58e597aa7977a2f49ae824e55f257becbd170fdf679d286bfdc79f2fba3bdeb253adaf1afcb826bfc2db385ccbee8970894ded4678e4a93d2f29aff4eca3f265f744dfb0bd299779c7ecd3ac5465313c8565c97e334ebe2558187c9afbc9ccb378262f2bc724d2742afdb5e23fc47accbbae7cebb39bf65f74fb4a7b90d9e7378da3cfa611fb2bcf72f5c89ffb74a06ddbfc2d698e4d273bc4229f9e8176bc3f938d78bd757d)
(br 87
(br 152
(pk 6 21 0x33e12ab1f41a56ef42e72994b2ab32f683ea60f9682d1fc277f5ccbdd1c7ace52f9be2d41f1956f3a1c6f53a01ee35d5102297394be533f)
(pk 9 31 0x33c6e624faa92826ff964955e3ac1b5331a7ecbe0c4cf48325c9b0ecfccf21c2ec7516ca051d38c516cae2df43a6fc2944a5d06d703c5125f3f9f2fa8caf1c93a4d55b1c44ba06d236fa4b87c171d19388b5dc63bbaf0264dbac7209ba5464b9ee20bb280f311d4624b8f1d60b9fce99e43b0128ecbb53341acd7aed8c6668c9f3d76fcef56bf344a08e7e10cbf64aeb1556a99f6b34bae94da8d55f3735ca15435da4d2eb1e728dfb9cc523a227d0df59ca98977a99a6f43d0ebdee5794cffa8c2639b39d60883d550995e4fcf46d2e49b15e235bbf7b8a6e7406aff1ba1a7c3d17a7aa3435334af0bc45ee5c83671d102663dd257d5b39c45e06d0fec2b846de3dca33e6cdfd577aa2c2fb7bb9a9a07a2bf5e7b9eafffd9cbce9ef467b979f9d668a51375a2fddcb0076bfd96b9a37b8fc1556cf6b94cc9daec785d08d07369303aa8bc79d7c5cd10e7ec39d321b42359a795642eab5d937938e5f57d8ab9703049fbd39d2e52654cba23941cad5f69f59ae115585d8f298bcbe1e95a7e1313657086f0e07d36fbdfa74a31baa8e597672d))
(pk 6 20 0x4fbae0c834ba6d7f9da4717708d35629cf484cf8f847d7711872de37ee9578d449b298e40ec9d3d16aaaedd67e425562e28b2bd9417f1cb)))))))
(br 213
(br 171
(br 137
(pk 8 25 0xbd0294a26915198f6d36bd7aebb2705c1ce3481ce728361244d3970745811836866bdd808839fca6cbfd665c39073ace93a01c1b1539488c676da76395da6cbd2b8a597613ce2a82420703672d29ebac2a79c96a67291185d93a6c5ef735f6a613b8a3174f27a35e0f67519c3af59a68b2626264e9793d2be8c31277f2cfb69419f684fbe7465cbf0997f728c09e39d3c2670d13c6d5f309cb3632e4e97c973)
(br 115
(pk 7 18 0x57e023170ac9a6f0524df61ba92d2e92616a969315bb44fb036b765d0867210bc5d284ae57d9bde70e5fb294ec54be039e4c72991b4832999caef9c9f6944b239bade7f0ce4c9f66d155fe9db9d7481cd39301ce0af5f25785efda512a137e58ba7da585e48de132190f74132e844e59b)
(br 93
(pk 8 32 0x4ec546d6da440e05cb6b9c826927d8523d1ebfe826c48bb92d3122d5c85dc3d391dc2d59d32d9789979f78a4ed3a832270d20bec8e259b47e0894997bfc1c4e9bc966597c9759474f5251374a8d8a2d09b989635f04af6fd3fc132fa4a76d303b48cb3934c98cb829baa152aebba1176e5245f68982a8dcd267a952128ed815049fe19a721796a6d54bbd702997e2a2cb0462e536d79760a86cb8fce6bfcf3a44b939537d64e9ff0897dd6423f62aaace13f22f9cc6cedfedfa7f81c6bfc9082b36a44fb19dbc72bca17bceaaeb4a519e71fb2cb3a37a111c95269bdd)
(br 60
(pk 8 25 0x12e992af4ffb48d9d6bc4b2221c9c51a5e92bca3212754897dc19a9b0444a5e3af2ef144a0e299203cec4a43544b5db895529729674111548952e243d39d86e209a8cc5bb14a7956de25a501dca415190bdca5377f8de55079d8a42f243fcffacd34587afaf37a755fec548885068cfb0727419a2f2536869a32bd36dd931a7f68460981d93a4a4c5e912787f553659d5db1574aa0bce4b916b9d7dd1b7e295793aeb04d36924d9bdba5d2bdb62e548dae75574c4b4b13)
(pk 8 25 0xe4cbb9b09c98be6db4ed764b80e765ccd1977c5361ce8c08dc5f37fd8add5c86d34eed09048e5dd501ce9d3dc3f195db949ae29482c5169a4af5511ca3529e12fbade65e489583bfe925da110ee9f6aa72a8a564295f310b793d37966599705569593c26279495ee209a8c5e0aa13ec5e6d07a368ae4279e8ccb91c4218cd27413b34558b8ee1398dae877fcbe15a890b67434b98aeeb69d527621694121b52d6a212955070412729d83340e0a1ebcd384766935d64bbb28b7e0ebeecde4e81c9a0a17a10ca0b1609b5c6e42aadf8745caa7e940571524b378271301c09e9933462ff97a537c95e9ba92c24ea6c575d93d1393148d3b35a451b4a118262f1c8287e9ee6eb0feaa6c9692dd5d)))))
(br 165
(pk 8 28 0x5f04dee658ee72aea0a7286cb7bb5625ba436f38d74b380fd6937d9492d1319d8af7378ee51624e0a2f11c0f964466f066b88d1376807f27e796bc53a2659c87e2e7ae282fa61e7b75d2ecbe5f9ef56093aad0e5f179bca2cba135c865cd9b8266f2e8eeab172790abab0bd5a6636d8ef6ed62e596bb69b3d44c62fd240998d0d2668279653e4867734de5b66349b7578bb2bb6c0474480e7f738d8cd63928b378ee646f35e2fc7ebb15cf2adcba9b1dca6630ff8d3a05d48a5ac8684be0993a397ac2f9b1caba34edeec9b926f2a36758abb35dacbe79ccb579978e735c1c7b839cd795e01cec3f60a32f7cb75f92ecfc69f93685f221be4e65a8928fab78aa5)
(br 177
(br 63
(pk 8 25 0x1547df1168abc9727308a76ddcb154e5496ae51957a5aaa92c54bd9118594c5b94c58f1693a9ea194abf0b814f3ba0e7f70e406cbe9e93a57fe6a9ca7da512c885c72fb9efbaf28ca6b2f8a6aba6642f516847cb814263ba46dc65557ba781cdaa89277ed6739ae99665d4bac1c72a8d6e3b81d54a49d16b2e4f0284f270444ba30e7ecaf21bf2b70e57472b5815e7744faaf39065fda811873671ddee92e3434f4cb0980d2585de40a09b2ebf279675d35dac5dc2dd14a744fb79338dee176f)
(pk 9 28 0x2d4034a714677d84e4b7307b0cf717b2cde94aaba43536bb8cf72fd6714a79e52d58ad7844cec0340352ee89286b9a8b2d5ac65d2dbb7714a5265c8ce4b7ba1b5cde7956ee31965e94e3870dd745baaf1499cd4cc524d5898eb6ea579cc53ce09aa9bd3cf75a886a969ba5d6b1af3cb3b1c605cf20d45e28a7885fbce9d997dd2a91d0d3137adc5a6be2788c6299379749a7956e9db75266bc51606896aa44d665fd45c0bfa829eb9eb34d65303352b8c536bc06cbf25997dd398ab76e99bd76c9d2aaea1808fdfc96eaa5afb86d4a7be293359e86c13dd083f5f2797e279684b13fdd048ee0cd2f4cf4a2fca6f5731048b48504de446f3895ac17f21545e0da92aa797ab7169aca639b2742292fc94a87e7be3cdeb72df6cf38b4ba6b29bcee89d946a6dd250b4bd750df6ed4332b0bce7ae25aa51dd8a4a9f64f628b85a864326734dcacd358bf35e59d39a1bd50df9cb39))
(br 195
(pk 7 25 0xacc9f7d62f4d85faedd7132f5e758233ae8d9ee2226729e22ce7aebb90e847fcc4874ae3be59ae5eeda1839d7057132530231dd762fc19529e1ce3c279917ee76ae3795b8e6c4afe19449cde76c4b5b8eed65a5bc38772ceb786b713765de544b3d6aefa1f741459bf8add44874ca39ad4ce5c6fcf06f370c0995555d)
(br 189
(br 63
(pk 7 26 0xcb34dbf937d9e774cc3fb77b92e72aa1dd3b6a0355f9ae174a275cc17dd2ddc6e2577215aeae2d7f2db35c2f0cafc28842eca5bc3944ae84d794ba7bb2c5c172d3587354519b6dc9355098845f174a2ea757a3eed577279cd606d93bade5ba3cff357e79aa7305d7524aa132a8535d6e770b4bf0bf5ba750e1b02e1363dc409ae93ab7434f)
(pk 9 25 0xb9287af2dd5f95db6554e865458962ff8c77227262ab99acb50c51687ae16fb85a6993c5c550bb4d8b6a4b562597055bc4c17554a0b885945f92cb76b2d71ce639cb72c659492c068adb6178ebe6ccb0bee81ee59ae2f262589a2e523b93a322df702f370ce50e1d754728247353512dd4335b4d36ba5db1ce86dd32c5d0d8cabb6e83340dd624aa17ecac73a7839b722754caf9a8e16aedf39775f9458e7b65a9ddc632c328faef74122091cc72ca6b639c5f4af76986e6d78b8d0c1789438412dc87af2128b494232596aa6d7512dd43699ad36ba439c6be58953c66264b41212f9286f9e616b168b9c54584f63c49964a173f0ee2fdb09e2f6e0a8702f132e54872298981b4f524965cbadb6b7274d79ac155fa1e4c521749aac5e25c782a1c2b1f396ee92472424b0bae86b43a0c5fa1b5d3d4a238b5cb3fcb532cb5b6d755a192974be6d13406eedae6bbd16bb92682b6edcba863f3acd527bb2f5e5d4884e79e8935fe66ea74afdf32750cbb0d8bf3987e86d6745d872cd0b809d9a2b71aacd90d968cb8bfbf9))
(pk 8 32 0x1aebb02335aee5ee9fe9db8957e7e70e8b6b9950ec053216e5b8b166e62cb1b4dc45aad7382b1662e2924d2bdc469fe5ebdc4bdd76dd9dda9ae777199727ff1b5dc4a4a4d76de13fcb4fc5525ae5716753fcd6d31ddc62baecbf0bf4965aa8da33b15ee9443b04d2496d6dcbb196ca2bb0b272925d674db2e3f6797af5580d43687aef7055b9cdbbe409aaa446c2b7d7496e9cc677b82876e3fc5a08f6cab1a75c2fca9bca42a06a48ca13256b91955ecb8b59e269f84e558ab96cbd6611dcdec78e7ae62d959f0cb9c7e62e1da8de9e99e65bb9a411264119238b3b4750ec6f65734aa17e55ca378b4e5328bf61266409378fc4e8683d3ae6d9e07cb0757607758a2c64fe1b6cdc5c98903b2e7387))))))
(br 158
(br 171
(br 152
(pk 8 19 0x1c67d7629530ac6b7296bae5d452d2bb865dd901da6afc2b2f438377daee26338eee2f34ec9e53dda48775f2439cdbcfb55678bc2b793ed656ad76fd55caba8de7e74e2c8528a62f2d74d5f9ca690ac94afe19b839bd4273e50ad36a2e8ef708aebc3aaea95e5976862fd65963f3ca23856694f21997ea423727ad774373bd4f01327c8dda7c4f6914f14d61b98bdae50bc135527867bb95bc975e516ef8cd938b78133949e53755d)
(pk 9 28 0x1f65f4675a9753b48844be2aa5498bd3f248736dd2cd731bc84be15a582f4a4b0762faaa8d264b6907e13394112f4ec96255f4a73d0d6b3e4132fa4d3b4d9e4292cdeb92c97d35993b95553b04cc96693d35954ec965f4de7259299a411815ae47257e72c3327dd39aac08d49e53e5feb0fc399e8645664f0d064acae1fda8933f29afc7294a98852811e7936c6239761a50a4d362ba7facdb4315d5f9adde9a2c3d4d972f717f9173bf1a53fceb4bb5493a45e39a7bc5d66bcd96ade39a6c2b08a8ecb7e3f099e4f22b4ed2b4d9e6bf3956ebb6fdde8e56bea6d92b05fb7a9bc7485345972a3f229b9d86b22fab3ee6d94eec6b9f6790dca49aa9425dfadc2731b3d65ee9b7aacef3ba5d9ba69b73954e595f9462f729367226692cb2d77e4daece6137597e1c8bf4f))
(br 165
(pk 7 28 0x196935c84be2a31bd6bcbec57683d1f796c52fa1d3fcefbab465f143aac6e5f2f48a564e65a93c9af747bcfe7854bec536fc9c84b098bf6379db73a1101e8ec57219b8a9e54ecf3a6a3b1cc69209a4593bb59e53ae792e58a2fe6c64ea3f29beb1e59ec9d226bd3b6ee6e5f01b5df11ca6dba9d3c992ed74cf6f)
(br 195
(pk 7 22 0xcbe28302b99af5f93a5bb4bb4de5d3c813930c513976a871c50cdf9608dae7813c58ca8b1b8a2e0d449c7b5eac596576650d2b7baad7532f3c9db78de77c2b32c5da8df0e55b7cb90db2c5f5d4f24a1ac80f62d2b0adda0aab1bb3d0e325ddb0c53cd25f8645ce58c6dcde93dd)
(pk 9 29 0x17c2b1cdcb38e793a7359be41465f90aec996b324b2877615cd2c4eb8757e6f0576a39a7857394a5462f4f965ae9f4de593acf37f19c4a8e59f3ba6dac9935c28bb2e659dd57e79b71c4b7dae5ce75f605b76fdf5ec5a75275ef58a870267e64f9e912fad4de3294728977e6ff6cbf19615ece5f1f25f43b11cd7159a5deaec65f9afd36057faf7bf9cf21a10fc86d4e296317769325bed677b977bf4dc919696ef484a472cf4db582a099fb89c61ae886e55a97e6b9900f0bd15f8eb96aba17d5996b3a6b9b97c7e33f2e1aea95e5c429b27e4b1c95964b5a93ca4e4f7a97caecf7b8bf12f1c18945dcbee83f659a77e522fd46420342fdcab3aedde8e5d64e814ca0d75db1756ac535b8d9ef587219da2b827b6cb4d9c663dd406ae77125ebb58be26dc190ff39972b02687f33cb4cba8280f25f1a44be830e427761acfccbe21fe873c82d90af6a25bce5c4dc335772bbf388e8301ab5d732fea63b9a13b8dae23b7743b5ce03d6526875da6dc48447ecbbb6499749b897cc72b2f527b149536875aee872faf38e5d4895babab5d2b43b594927a0db62f4e90d649222dd65d0ee2c598f76b5372c8fdc6eb636fdf))))
(br 208
(br 171
(br 113
(pk 8 27 0x713ca2ecb2eb3c63ed559decf42fdd7132df85e1408e5b1014a258a98651c19bb260b8c6a57c5d4e8be7e28c2ea4bedf93a5a32e32834f5cc79f4dbf4993a392fcfaf37ad24ed57ac5f4b96591c944a2579c69d197b7e4ebf62d3ee6cb23f2e93a111ca93dc676eaf8516f3bddf7d20bd4584449c1728fbd25c50e54c2ffb8dac54ec22d3639cbafaf3ced22ef5c10e65fac8fc94ba75d5276be13)
(br 103
(pk 7 27 0x32d3e31fca0a494c1b03bdd25a6f5cb6b8d78a3917696be98ab9768d7a1fb55398def5946f38fba32988e625cbac139e8999f79393eb286b75d6cf04c84b929af83d489960769ed19b4a30294d07c9473a97d27ac4844cca35c93f2279c0a5cb59975f2f27a29a1492a1ac72cf2e4beaed3aa5bca8cd1633b1508c55553de9)
(br 124
(pk 6 17 0x4f67a5ec516e9972914d8aba59764ea31f907898fd675aaa4a09abbcd94cd972e46f612553f20fb814bf2c115f)
(br 223
(pk 8 24 0xfcd7a13bda33ce9b1780d97e848beeba4cd33be0da8d53277ac2830eb5864ae3bd0bb5cc9a4bea7f14349ba9b7e33d466b06d6b43eba7c5e2e429901cea6dfaafc87e5ca885dbf77d8556cf0e8756eebab1f6c399ae0e19de866ceba678bea90f5540e2f430eb7f9387e0ca165867b7bd28c7af1ccae1951f906d32cbbdc85ddad753bd2f0dacb5c9aff30e94473c2b5e21dc6d2d31661cb861ac5fde972bb971cc0b255439a1aa4be8bf4276b3fe624cdab51ba0d93aad196a73e20a8369fe92912facb97ac9d365c8ce4b5a93d732f1ce7d3a13e3132634e4e91414dba45f6a907463b8d38a35dfcb274d8ee174122ae5b994733442a353004884fd560a62910bf9303b64f8e5feb)
(br 233
(pk 9 26 0x3049479642171fbb4c966f12fa266c70a572c7370c9caad9e624230882e846d63a5671b221edf72ed66ac9aca9dff987ab28469d856658ebb3ee1b15269b0bd673ecd66506aa4adbb970ceb3abb276de873361cc9815e7ac4b3c32f9ac8e797f29e8dd32db38e5c6e6186a0c22f45a1d8ebafb9064f506abbd585e41fab5d54ae984482aed259e2f63ae90d0ae146d4e9051d88e2f8502c1934c43f1cf2e64735c824e9336909e5ac73d3551521e3873ac488edfb3c7e6b2fa4d558a2d17e42f2c739172cb8e7aef54ff63aed2796559098a088e5f519bf1cc9a44cbcb9e7dd53054733935a6c96cbc5345bd5decf84221fbcb556282fd0951767c9f55e25feb0676dba82296f525973acdebbd6e9cd8e7cb1af4985288fd744997a62a9b5e912fa66ac9b4cf2cb5e37b6696574c753f216b1d54e6dd0462fa79c543d11dee7b9b453229d9f7938bb2635fa62ed51771c2fa95565872eb930daba068164977193cac27610c9b436e5d7571638ded5bac39af433b7a06b5fbe7b927e54679cbf375973ce5cb5dac5d6399e167cab4341564c764ff31f81619e5471d997971769)
(br 110
(pk 6 15 0xd329a09a48346cbbe64190ac8b941e3988459fb9d434de5a7c86164d3e0ac5b2e0738ae9eba546127552ef1173da5f)
(pk 9 22 0x17e65c5fb2da52651865ad0fbe4991cb21eaad5506c54f4bb9024bcc3d216aa7bd16a6c6e2f84632f0ca45fbf148da0be5ae46965d9c932ac3dc279d545e19f76fd64cbae567113088e2e60f1c47b973bb04554a8159719c5a410acfbcb5165f74f355a644c5a15d624393bf971fb1d0d746e9c8bbbbefb95ab1d131382bf92fcdd5e8a27ec3279c292baa33b496a0add8462f8ce544b1c97488d369d03d117488919d3d519a4b9177153ce51c89465ae655997e544bbc232aa34eb8d26f6d4524b0236eaf4dfa1ae99ef2d3179097e1cb0b995482644e1965d9c2d11d96dd19d8b0e8fcbb9706d69011f91dc0ae69dd5dd4ca332d76ab03a6d93e78a47a959f9ec9c565720a07f9b442bb1335f4c12266df9bd05fd5ad8e1937064561d716fdf3299b1c376b1793dab0de1a2e4c2149b0c1b60b7ecf7110852ea6d55260ce92ae04972e3970d622471675c85d02536dd1336fcddcbaa8758f97a66bb8a74fb822ddd596b828cbeeb7aaaf26582332e5eae9c414dc65dbd16c32ce90dc4bd4e80e4123a4b983f3908f0f1c41db0e483976bb93ae615a7a49ebaa978a4aa9a8b10a4bcac828bf9f)))))))
(br 165
(pk 8 28 0x13a2b927c6796896ef94385c1bae5adde9bb13258938e51ee45f35bacfcfdea0902ed7a6190cfacf8fb2e7d49ffa64b4a256bc4a38fecb969bac13f5c50564eae8847aa11972c59ffe4d7e4e274b3a498b97ca8f25fa1dba5d79c27708158a86c9dd757e2fcdf93aa641e99867c175d05cfceb2a44604c5f93a49cb3617d96c59fe4b492969a26cf498a8137952279c9fe836b3b86d27e0c870a4e934659633f890f8cdda27197e1b8be132d0c656704c56890da7e59eac32a37282eba90e1d56e32b813275bb3673aa2171559ce52742232cb3b9b677cfc171cdd63f7)
(br 177
(br 81
(pk 7 22 0xdb793ce82833349d8ef51472b370dc3719958ee4af8f14c533ce56756a0999b8cb753c5cd7e52762839baab71bd588beb9a213917ee302e4f0cf242749538e09e4bf317745ea31caf397d25286d050ce4e9d2195acb20a14a4e8bf79314916b890e58d8ecfc21c76b965f099963f4acf3b3c0e2dcb8558f1082e797cc59717)
(br 91
(pk 8 19 0x77e1b03dd8a6d4e2d22afbf7514af4afc295fb1ee39f0ddd78e1fa49c548e5898a6bd9731ed2efb0ae96a5a793af3d3e396165c95f62e0ca138dafe4522e1f84cba2f299281d24a92b6bb8d6a621716d9cbb630b58b897d0d63c326ea504c5eb108504ca3c7178c6492b984739a4ba0a5f1cd8a90b8a4bd2b75928269e5d8b56a7341a0976f3c5241310a4ca865b6a4329e38a5c25ae5cdb17cb)
(pk 9 27 0xfb65c5413758a65e391ca94e39f27865e70aaf5e37bb66e8d793694ac542a6b174f8cb9588e76916ae75dcabf0bfd9ae9318f742e2adb32c999b6dd79fd44f211a597bb0dbca0a9a4a3394f89547e4692d7949ec5c9cdb0bacee65d2565e17a9bca4a23bac79e097d8a437d265889a5589398373488911c153e659665e2fd8e669e74794f39684bf62a6b14f1e0e63c99853cb8635b6c5c29949cb3c9d55bad3e92179318c67270e46953316bf71bac13274829442545fa49f7064f8c93de72bfcb8726b1912b95d6b3826cb8ae585367931a5b6cf051759d10ccbaceb1d764f43617f3eefa4872f2bb4b94afeccb3950548b3b938a65495d69fda9462a0a629f2ed449899557c4becf0c969ca67f69eaf36733dad0d84736ea57970ca8d742f0cf14e9960b850992b2744a546ecb2e8267e395226b7dbb50d262f496fcbac2f3d9)))
(br 175
(pk 6 18 0x2905683a24b358b04d329b8d57cc553f0ba125f7c0ef7de8b43b8971da85f64170993a29088bea9df9f512e335aca6c9e643a36b775d42f9749)
(br 195
(pk 8 37 0x3590ec8b21b3ba7dee4b4ed8f435eae68484ee3558cb3213da8b5cb07e27179c52b32b0aed70b6d60cef84e1326aea3881cd2bbd70b6d4282db5ed06b145968cebe5b8d75e959b9c47cc2bd5dc079ac06bd5063b9aef3bdd7667089e65dcd94b25900d4f52773293a5a56ab6213ac4742d4b72d8b55934ca0a9f0e9cccb6bd9cf17a6b2d4b509ea6b9963c1325874272177d2b27557b634ac9ccd708dabdc2dc295aacafd3a6be5d3e5f859b532db1cebf04c0dc3877ecbd50d268e4d6c223a0ce55ae59966f8e65997d7921e77135996398ee89ef50ac2704d974ad0ea4edd63c3)
(br 189
(br 167
(pk 8 26 0x164df2701a42869321b9455d5df5d090757233eecfcf3ee368a50f1c43f60addb1e44c49d5e4847ee2179aadd398e4824132d31d0464bc1b992aee1d62c23a69c6c42d0a6deea4cf26d17f125549499e56982bac13253273d61b1e5937d947efe432099532d9fba29c586d0b71c6e62d717daac542d202aa96af813179cd5472c267e9b2eed066b1e04e1b9b15a728aed3f2422386d5f0265fb28a267f93fcbc5737f36b209b5c476b0dd6494cf86f763d362f32b1cc5979f197194ad8b0534856c7a9414d8a92826cb17994474f)
(pk 9 28 0x3e60fc2ff2d29a76a17f2b12ebd92d5084295aee5eaf98ae97c39c2d50eb92c5712e7f9e735a6cb3a2b3a66554f86c691fd7e31508bf4f7241253762894bde9ae6bbce86a0dc415f5cb30da564af2f9600dd717ee26e14cae5cb2765d5b3659f530ed997eee27c8e3e4856a79cd78f1b79604cfd8f7316a6597ba7e51fbb49a1d056fac783aa51bb1610ebf3a6b2cebdcf3a0dbadb4acc7d5c332ce55d79b6a279a2fc2265610ff1eab62c9a7583b05ff11d4a4be28b8311c171c65f2d8ec2bb41abf32ed5b6c58749aab2764815c1789cf5c9d2fb1e716b1dd24cb0fcae15a1bf397af57e4b35a56ebdc3a79d88abe5754dc38d779dff5873eb26796afcdbdd7bbd5c49a423b8ae4cb3b9e78c937132facbe1331f939ae9a1fe2c371d31ee520f08298e516b2e2c22bb76ac734e8013c72e0df4cd37325b275582b3cb3ae2597439973f15cd7f25ab586fba0afaf825c63593ac5b048eef20afcf647300d69da94596a57712f3c4c9963995c9d62dbacbaad770c1caaeb88706e679bb55b09e5c7de977ba6ef126b9dcd74eb12d))
(pk 9 27 0xb2c21cd2d86eb17e92392792b1329ba643397389bb0cbd1cb893497af04d5fbdcd68365cfc321bc3ed8665636cb5764f0debf0532e386e736de3c86aae243c3b7e4d65f3ce9b3982b62d943bb4659bacdd8325fa6d7a251370d872ee705f0917e872fa1b2acf36d964a373f275398fc4b96c408bf2a4f96552a073988eec5372e327af5e4f47e09c965f5cdd39b4cc7e25975ce5ebc942fd3c279f9c9ae4b0cc5c39c7ef6a518e6b3e8cdcdbcb55173362e5ac32cb4daf4795cfb90ca819db5c9782debc79a6551b8ad274d8befb99f3b0accd4ff64e64fe5d67205151fb1d366b1684c31cc9d7afdbf2dd39bed8a6e4be6b039cbd1dd76944d0ab58e70cbe9b0dcb4a31689ad664fafeb0284cbf0294696499f970260532e7a78b85f25612a9d8c81417b39ee2732191679c9d05e4a0caff2e879f)))))))
(br 178
(br 165
(pk 9 28 0x7eb962d699384cdbd72ce94a7d0d8bc08c535bacd03682afd8a3d3ac1ccbd30fd05e71ebb606cc9a6722bf6e5ae9d1962ac9d2233a1caf04643f777d9ef50f3b27047e53fdc48fc3b87e7dbc9e7dc4701b976e6f7129f1b67f449f7ebc62bfcb3cfbaed222f679e7d32dc08cf72b5af67aad2c2fd337bae087e34fed9f963e024fe45e23e5a7ac5bbe2a03d22c9d9e79f5d281e8fe0811a0d3d3194587caf1505bc17359e3fdb4af749a6f2ce68ca9148bc7715070fdceb0aadcdc73780f0d90d3a67cf8f391cae7e7613dceea24068e465baaac0a9fe6fe7fc90ec61fbca69a936f2c55c1e38274c7e67fdd996277ceb8139b09dafcf38f97e568fdbf94db4d08c54277fd0e537e7db2b5e712f14f20e057dbebcfcde19c167c5386c65ae47ea47ffca742dfed298c5567a238f6e7617e3f5f3ec8f132dcb75359a6b12fa883cb37b16ed09df37aaec6eab2f9f705ce8fa459ec9c0378cf38a7362b59487dca3267fc44bbe7e7cb416987c5ec71c8cf932c72c7ba17a8a7aba04bf24223b7ed3629df6b489bc7ea22ffec541f1562bfe239bc7ecf516ffdd29740af3a769f436934d94c9)
(br 171
(br 113
(pk 7 18 0x2ee77366d9bb69ddd62556b78259b3b2ed93e78e655e5e1189dca9423819dea0ab13bf32ed319d8a8316f976e53d2bd45745f192a412551658b47ebe9045fee6a47e09b7e5f5553107dda657aaa0652d240d76afcf3a7a9f1c9a7463f274bf0e7762bad75cdd5193)
(br 64
(pk 8 23 0xa326dad48d78e295e9a6cb9ccbe4e8c904aed452dae629bd0d11c1546c8bd3e0ce98266eb4d6b97cb2cc10fc134351168ae822eedafa08ec24e827645f6b36c2813c70b4bd3e79316e95c9369af49d8fd2cba295f693905f699adfb6c14c44732f6b24cb81305d32fc5fb985be52505973ca322ecf5062394ccf2be0c979dcfb690157496de3f14ee8c3df4256eba8fd0d6be589d5738e3984d4cef45136a77b8574537cedb1a4fc8497ecb193ae41c41b9c0c3f9301c4cf5ccb28c670b5cd6cba7fc8c9d6ec2b562dbec32ee3d7e4932fedd263c3489f6cb3f2fa8d3e5920cfd2cd326627eec9687973cd132daec7731970e0896de259f3f2863f51b735de596cb8390774f393a5)
(pk 9 25 0x3bef9ac8e61d41c47490535e1a25db8d2f2f7098e607cb81774afdb686ab6fa424c80e5c9dc43ba5275f2e8badebb30bbd311a4b2d9ed75d85029a4dc21b48bf274577a2d55af49ce4931ca26a3275369d87799a7de5d054cee2b92dea13aeac58dcb95d9960eb518eb89993db769a1a39a74171548fbbfdae098aa8c5894a27556737fd041365cded32998160dd64a5f11cfc51f5a765d62d8447552faacde0b8e10ccd7e0749a1195f95d06eb63aec726b0aa510dcbd30fd7a5a8e1ce844b51a4d7d1572eafd8e866b32ed2ba69c91cde472b2818aebb03b4cbf9f1095312d29096137d0b9665eb81426226a64a9d27af28481199075dad71dd8b2334944acb32f9e5d8e2534e275617397ba1ee4b79818ce7ca52936fa39fb16a89b69d3c97e99aab8686282a6ba274427ed26a305194f4bb2eae496a6c72bfb53cf7a09b758c7953255f2f)))
(br 177
(br 191
(pk 8 27 0x611c84cd39fb4f5d796b77bb2ebb2b6abbd39b2714c725e19769fb5564ec21c97872f9ce337a5fa4b88dee940361b082a6ab15e999ac5ef75564ecb972a45db0bbd64fbeb1a54aca0993a5cb2ebb55a7aeb150e72759c2f734366f74cd3b2931a4f5770d2942752b7f12252cebdccbb77683843fb4a9e8cbd6e99a4c0e9252b39ce7c32cb8de9d4fa1ae8e253e29df55891fcee4cbaede71af4ecefb9976af33a3e7aa4cd27d96941c39d52a0e93aba4ecc55de31ccfb0345e435d530a9cc824c6ddf70fc0e5f8bb2617e41e58b9524e80f975687e14251d176e59d26de195d69afc419f8a6ddd33612eb2720bceaaab32732239056e5365670cb7904e65a4149adfac32134f)
(pk 9 29 0x36068606c9e6f39a54c496edc97af7498281ce3e242738e890cbdc5e864e97682926e479cbc0e9453bb9ccbd2ed3cef42955449cf2cf76fafc31ecb39827e4a665cb5772afdc22e1c73036bf37a26c62eb0d0ee301d0e94149ed79965f9541bbbe866fe3276bf39b3c143cf1d7f5629d5dd6738d572e07499f8debb62d9eef98a1a5e973b1aea5de597af38f084eb3adc16ca8e7d5564475d56ebb27f1e1bde3ad0f5250492d24f37b2ce643b5a1a3901c290fc496544b1a4cee255b93dee86aea2382a0c7e6f1c606e597a43ef9c6c2b728be24271efc6770be1d5594e35bbddea52f22e6acb3970fd3a6318cc89d59e4c1bae61c6365dd8b9192f4de1fe58eec2bb652dd84e77403c2fc79cc5f93d027bbbacfcaddf4c7a1c118bbc9cc98c47434baaa81de60c0ea1d23b3f421ea08dd9e2fce632ca2e786aa2f2939b7771b1e6319758dc0ab207e58a6ce1fd5ed85d9bdb8b7532f27464137e777d3e6f5d))
(br 175
(pk 4 7 0x104b5efb4ccaa93f2e2ab7)
(br 195
(pk 8 30 0xe3b54fb239d534945bd423d7e6b56b8dc4a4c9d2d15fe45f87475dae7b775d4142d02da96abb7a2d312e3b229f90bf0735ce749dea6ba6d265794c3427cb3ac667c655d4e69f17c396489f1996ab28b86b7864cbbb05dd1cc3ab757565bd4cbb2d3feec2743abf861ba0d0c5ac20a39826de930398c932f1c925ab985b0e878f006b7505f32921258dd5f84ec2879692efa1d8fdb)
(br 189
(pk 9 26 0x6b92e101ed75532ef2984dca67e7aff2c2755807b3cdc98ee8dcda877e243265d911c9d55b764cadbb35de4637637137e429cdbacb816ac473f32f6ce7584171ce36eaead327b891dc6449e5da9770cb569399c614335f9bf1923813c71c75fb89658eeb501add3f2d07fc662d7871ae5a65da8aeba82a1d8e9f6d8bf8302beba1b2f9679c3ab164e829ae07875b6c735c8ebb2143ad4c47eca73414a4c45cc990a7d3639418b4f397c4727556875dacf0d144a6c771b8cb0ba66f5afc2db5439aee681279d0d6eb6f1e07ba638d0eb43a392917a0c9375a6d545ef735e5f91547fe4843342b968d36a274dc8242bb1684c4ee1491e6b4f25765e5c75aab273cfd97c470471ec92b4f71ec1db2b7ebc5cb48c5fd7e5cfb1e737c25da7a510996ad863f1e7cbb164ea5a0537612090da88fba73447512cbbd16d73e73ce21f965d6ac5d91693a65a115fe5b16bb2745a14cb6d88e4eee93f9db7)
(pk 8 25 0x1c7c665bbb4dde8ee71a5679a42be585fe1558532be5c65f1a785a65f2c7e4e8e49774ddafc3f65da957b679ed2cc34436cad447c701f1e659852c9125ad044aa2597c64f436615229b565c0adb4125438fd77ba5aaf475f94171aa8264a794e95e92c5530960afb6e5aaec9de5c774364a398fcb524ede0b91ff9cb5da7686c64fb12e58c97e65b99bc62fdb7e6f4ed0d8bf4d948a996c648953c62cbfb517797059732c1fe5f95ab2e57d7)))))))
(br 203
(br 165
(pk 8 23 0x4224fe443ee23a766b1dfc82b891926eadae1b97e6328b35844bbe6db74dcdfc120c185fbcf08cf38ab91ca56b5c857623ae4f22ecf358bf2c628bc6fe4deaec262e5bc8766eb2aeaa23784c64c6ba59c6bfb2fa76cf3ce4b1dd3659d5624af6ea9864a4de5d173365304cbe542a4d9e6dc37f76ea7f9e4c9bc57aeae74ccb24dbf395223764e9b5197cad79fca89bcf2bbd675908bf15cdea289bdc773ddbd9f24aad3a56bdca3369053a1fdd42f64e791773ac2a259e9f0a7b9910add56bb0b9dc611bfbab406aecbf104dc1f8be2dce80cd3f870fcc85eaf55cff3adf6cf298ce81b4c542fd0544bf5c7bc16f3edbf5dadde5ff11e49f63e6c5b77bb1e6b423f26f678c9118ae5a5)
(br 175
(pk 6 21 0x2885eaadc2743b5c79a344be6c7a6259508c1315c9d4ff3272159d7615f2e65ee71f85dae9fe646d8fdda09d1b221d162929b05)
(br 177
(pk 9 26 0x51664fde827e43f9d8c6048118b979cf9ca61588e1b4729965aec65b7298131bb5ed9b677067bdaaf76282663afd3b59d024f9c068ee6f0233ce23ac85f57d4f510a0e2ddb2eaa76b3ac97c5a2fc9172a192cf2176bc693b9bfacf23f35ace5c2ad7fe58a4b1331dd2b5963c3a6f439f0e51ddb62f59c3aca934335e2fca66ce9bd1b6d45cb5deecbbbd6285e2665d3cb54e9939df79d0e2d1336fde4f737a4cfcdf4475785d8f20f2cef4f3e13bd7dd90ef36732cbbab1d21b1dd05cf265753c9f8323ff2e51e76219369975b8563b93ab5830ff1e0ffdd0c74de7b972ffb5c674f5e4b7c9c33dd44bc51e72f1953a5bdd9bc6d27e0684f27d92cc5d76ac2175d997b2f56bd59d66b2598ff765c572ceb3ae7a65fdd5108dacbdd56acadddf1b556cb388fc94d7622d06cf35e324ea58d7e290fd6dd3797e08adf7011d92b67d8472b122776592f0b90472b06ff7963945c9d2fcc78fb6d8a9be59be482ffdd034f467552bd969f67a7a5)
(br 189
(pk 9 32 0x128161b897e70e9f8b4a2c659e898145aab17e6b2ceb3cae7fd0c676cc61f9b87ecab5612753edd2ad6e6da1a567e7dc959c9d61b215c73beefce6dcacf9d0d7cfca48bf4187556cf1bad49d616e8c98cca9fef4c582aca563717ace634184c612d255be5c55b1c78b7db7a2dea65fad6ae2465baa309d3e6387168c8fd9e5702d7e55eee23372e2f5d4ad75bed974f59f9615c09d6c99e4da65cb943a1aa49b7944b24ef50ace5e8ee4f0aead254ff2f5ea620f2d8c4b7679818ce5690e9567279e727690afcffce9895f9c571dc9d591690d510ac97e32d2b5eb87e7f265cded82fad494162a8c96cb09fdd3e1956b1ceb3a4d7695b0e78561a6d9b9435c39d850d65d121f8bd0bae0ff3c640d21aeb59372be679e76cbd79efc4a7c06b049121f82a1b9a1d190becb7584069689f65195d97c44be61b853e72e5afe8b07f3fc9ff5a56d94fb5dac82470b573875e8b32a563761622c968dc7f9717)
(pk 9 24 0x1b596d25bc98262fc57551bd285a16b48b926dfabc17651122f9493aeb41aac64debfca82ecf4d94bbd43ad49d65e4b5c20679d294cbf12c137a6c6b49171e7aa3cf9705d48b41716ee81a0cd9251f895bc448aadc679b8b45f8912c115cd69b15325f43aad9e37a7e5daea04686922fed1b9f72b71e658521db86e2e016b4fc0a2f5f8b965c86873fdd30add9731e55752acfd9e0a224b7c82caed06ba84ef99166e7ce58574396b3c3a65deade4e8336774376be3c0a376163dda1d04c9d37db8c64964bf6306f64cb80f20cfc2ba5665cb679963f8617e770ca74143fb731b74dd1f9e74d8aacb5c06b79dee3cb2c2866f2d3f3b2d36812c2c78757358242b13db90fdbc6fb2612d6b8bfaa8b07e23ac8b9bc08c3f29492595c936a1b9126b65d061f9bde7011ad47eef61c2fd3b3edb)))))
(br 103
(br 113
(pk 5 13 0xd31a4e5463e33bbea2cbb5dbd0bf651b4330321e5b153d)
(pk 9 31 0x1479e6585eaa92822ed776d92693a32f6f1eb737d0a35c32dcb7825ebd9edb6997de728d899ede5137994bd01a159ade5aeaa79dc4b2717e2bbe6db19833bf0e0badc63f9495bb2ca69f2fa8351fb0bf7337ad47bcf46554a9a69fcf01fe2fd3a8cec5489949a9f31398ba1d03c9c4ffdb5873a379cfb37af8bfbbea49658bee6ab49d0ad8bb65f5762fcf25f35ed7876e90fa64317bbed63dcbfc9cefd127be795af3944a25eaef8ae33ee33a6f63cf864ac8c32e59a25a9c31e93ab23912e8fedda496f1e61bb5bad339a118ce9bf9d19c258f4d167319dff37c12ff19fcbbd6eb5c6749411e89998a11aa9cc0f72d8b7693a99aab3119c4cc72abff19d3ccf5a65ecf06f1e9917c884b72aacc5ba238e5a6f3893f64b4f44cdda8189746e75aedd3ce07691f696933e51bfe84cb10897030e52fbb69a7cdefd8960e51c9555f4fb1961ea5b1dbd552cf912d7d76a7cd3846793ce825e979ff0721f70152ce6f776ac9979f63b3c857c4267e99500ade913491e9af39b4dee39316081dfffb152fbb5467da112e453d0cef9246af49ff197647a9e8ce97d3de45da5321368430c421567271f))
(br 145
(pk 8 27 0x2783edb279c9c4d7e3982307caee23328690f9ceb83e0f9cd10e47af196c8a648bdc8fcf886a814ca7c08d7501ec55d90a1dee5bf16a4bec39cb87af1bd6bcb366c97e419833cecf6eebaaecbe860a2adb269887525746299dd374ddafc39530dd3d3651c9258735d9f6f15fb16da4db8afdbadb4362f921492ec8c2d4bf168fb6c279cebb89711bdc842dc51cdaeb564ed2923c8fdba7cde0f82ae85fc8dbb08cb50cb1b894fa18e66d92dd2debfe5f179b3a3955796b8da389518dad2aa89b2f6a2b9db8a3e795db6d241b18db994278fadd745db9b78cbba6281fe3ecbb3c5fb76898a1f4d8bf7dc8fbd)
(br 75
(br 113
(pk 6 16 0x2f1eb1d6844baa326f1555cd0579e4d528328d8a23c133ca904e6f385a1f2fccf17a0f27)
(br 233
(pk 8 32 0x2d48c2e2f14dcca5dea26a376a0dd2ab73a5f65c8483f6158debce2fc2ec9d5417931fac49362f65fc9378f14b4c1f44f6cbe541f2ef2ecf5d0bf9f24c2e63d3693cb7120a9f2ea478a433772d235bb1dae42f2432a2fd8c170fa469d90dbd17eddf702b2c0ee7522c9d9e79d55e42e9f157bb2f440bed84bdb02bdb35f0c7c5236eb81cd75bb190574f70da3f9714b9a5dc9c1d1ddeed74998aae883e36b1e82f749816df74aa173df3c5add29b98bf69)
(pk 9 32 0x1e8b4352b056149a77f2d8f09c5ebeddf31e71b81a01ade0e8ded437076af1cca6586f0c158974cb0baae4662aac55e78907d2b7cd563732e5c1e9970b54bc9084ce08f956d251c885b262907f2f36419185a11299a5e33b2e919f6a356ee9a527961a661ed517ca4a83d0f85ea45f6920c89572616cdaa8a23e2dcb83e2df2510b61db8673c852305b36ad211dd8a2eea225fd9ac323e4151ee9a59e4cdaa0fe5d27962f9495d5dc5626d4ba65f99fea6699e707c5d365fbd41e83d6b49b9a358511d04834679c9a7371e1be5cca6d97dd71a5ee5f8672d57b609caecba1ac5b9a1d6e80f07c29355469f563c82cb4daacdd3fc1f0ad2cdb653be77eaf1c692a422fd4c86f9b1e05cb2683df5b714d3652176f0147d6f44a22ad728941221697cdb6aa2ba7d7417559bcc613be6f5418c8ae4d996d7ba79d44be2fe460ea3736c2f8f268283ed6b7512aae82e5dcb891fb3ce81b5cbade2eb766c1eefcbb2eb74d2f33b14dcc32d76da46b72ef34db499e7792eb4d0e2a8b1bd66b3f27)))
(pk 8 24 0x1ea7a968d7825f8f5176ba3b0b58e585b0ef4582eca169ad8d3e43b78d6358be28a53c371bf5d3e224ca2ff9a32fbe6eb7e78de0b968d25f98c174f4faf44d77f891df03ad53ce58da1b7271590d1829bc5e1788f0c2f849df6b33d3c0a051e97e318563b3cc179c292ded1f05cd6ba31bb40ee6996b97ababbee698dda2b7ccef8650c7da65ac585a3a372d4f7dd6f0c9363715bc9df7ca43b53bfa60ee2dcd056def9f4cc07b71cc1f330e01a43c58564afbe2f01e82e69eadef998bb57686ea6b73b5df1e4ae5f4ac7d6b650e28bd784677c6f550741d4de79ac846d1f17866edbb8679aba92bc585d6e37ef4beba659be8908c5d32ca2ed13a36fdd20faf9461f328b9375a56fd9ee656598d132f2dc3ecbaa2af9b448465fa7e5c146f3d7ec9d365d15f323))))))))))
(br 165
(br 127
(br 99
(pk 7 18 0x10c9677ff5bbb2cca3213888f083b81e72a1226eeeab65b08b9fade111a1e1372497f1c49374b8bbeff112c08c9d611937a89b97b9358cc71fb8d120bf34c2b87de4888c93a7f723dee8b170b727c877795fc3fa15d)
(br 93
(pk 9 24 0x37529d2dd3ed8ea2516062fd2aced3067233fdaff639629f694a2c5f51dc9acf48db44d9d4e9289dd59d3b69f7948f36d5d1dfdd3bedd27472ad62ad94c127fa58b6802950944c33389dc19d986ef3a77f6795a6cf2925c93d4936d57819c66ffba49d628e4a49603509ba24e57a754896deb263d596452f8c9729e948e52703269741cb396d3cfa93ac55144cdec7933ce924a5d1c9517de48aef0cc21e29629b69dfcb2bc54bc01a5257ace6e42ef568a87f3d3ce9876ed95e2b84e866e014ea96066967215496317c5254ee59ca5f69a4915769481d465f77ab43fff85527a492babfc96b6218c94b3c9763bbc02068375f378052a4974c65bdd309ba5717e79ddec5296bab6089a495b25b1dc4c777eee5bd8ab4b12e09f8ee8967728b2839a20236c07be22bbe9dbb4963bb188315c8af958a728a8ddc4c6de046ac2777dfcdd768ca8995dfe927fbb59ee230e46f0c39a26eb2843451437e8808c8b622bcfdf3bec677dfc433fee805bc4a7b16e49562e1157ea6dd108a022b0c772ae4947ef9caddcdb77d5ffe9fcfc4b4938eeb171c32a51510f75ed8afd77c96db4df7)
(br 119
(pk 8 25 0x17a74c65c966f7a0c2f7f0bfbe45f277bce5f4bd6795e3937a0698cd0669bd0b91fa7a23b4cca2f9977fee5ff223bdf7cf2ff06c1983b659dea32e5f6bfe097fb5e15ef399fdd564536e8e012fa4e9674e2df4ff2adfc2e0cfbbede71fdbc99affaf86504150665cf1bc199cbdaed6cb7379fd08cf637639af5d9eef3db415e5f5b11d8e9eab4f38fc5fcf21d1b4fdd22b34f77b35f034a0fddff75689df2963d984b34f2f9f713bc4686cc9c8a06966db9857d77a69b7a0ccf6654a18dec8257c21ce3f9a66446633d99c1b83615b4cfe339e7379eebd17d28debecff422897ba8addea211d7f9b385b4a899c6da253397d1b9bd0369db3cf69169a4d46e911c224ba1b146f2dfba5a637f7825237a5c9)
(br 109
(pk 8 21 0x1a64d1342b6e85de77f596eb674a090dfec769ba596d5997d7474fdb4e08b64d779d2542bcb128dcf29be7f26966e98ba427f01a0ff1f94936ce1bf6ba4379273449c64fea439e054b166a92dd098bde5b492de098b0dbd8069eab33bdec3762309edd8e6367a49ff2fc8d785cf57bc345c496848c9da7e0125c6eab63803f890ddab332e122b2c4b442e93639347f6e711976e3c2cd5bfb5ba4da67958e4d6592e116798c544a5b51089e53df992046dcbcef21fd8fcfeff8ca8972530443b7137f3b89dbb64baac0232c705dfcc63ba1f7)
(br 97
(pk 9 25 0xeb6986620656dbe4e9fe2fa8ff51bb4f679cba67956555892fa47fb8a8d6d4f4f3ba74ce956a29a6a496cb179122da5f712245eb70f5e6365bbc94f3a7aaf0be96d3629bfe75d24d175da4dcf38e585056dcb77b00aac964a0a37aaf2ddbe7f15e533fc679da779feb745114fe0a5d01a6e0dc873db45d628f69a7f5bb4da2ccf0af7f2c0f1dfc4824f70419bedd65c9df4d16e6febacd4125125f86fd27dc84136faf9651225edca9ae73b66b34b70a83a65b404b76bbd8dcb4dae69dbb1ddf2dff5747f049ffefd2535eac869a68b57f91be3baac6e277bee99a11a0606ceb4a257b3edff79c7bfd0dcaf2292a598be42fd98827c8f3afa2ab34f617b718bfaef93a6f574157dbae8e5d295593a377f339dae3a6f3bf50ee1a626dc8a3f09ca22e63309e77f3785fb7713717ce76dd3a6988985dae39e7fc2217394a837834b86f8e0ee6e42fdf3dd58f38f7ff2692e6456f16117ecf268c84e17e8a4b8fcfec75598fc87624fd41f101f7)
(pk 9 33 0x145e72db2717bbc77cbf037e4ad1273797dfa12d14fe77cbf4e8fb2f8cd3a8057a17eef2a1e7ad4ff3b8d3ad578962bc2f4ef92f4560617ed9d12d3fd674fb1bbd945e4f25f9bdfa2fcb1c53a1715389ba89fc45b69b7facb27fe2b4caf3799c2cdb740eb5966ce9119ae9d03b73a69f4bbeef5ec4988c47f5493bef2579e6dc4715d5a177797c1ff7ffe5c8b7f6036fbb8ff2df2705d34f51dd6f4438e1ff9900cffeb6b7711f7aef5eff81e917d85d8a4ff82266076ef4a2cbd1c39d3dc8eee24ffafa451c9fc2665f9bf4c5bad96fa6ffefcb7c9cc9d7205e8bbe9bce817afc1fe86ad1956c8a2d95cfe6f3befb77a4d2fc6f52e2ddd162de4e37ab9599f73de9219fa7ee2d5bc4dea239011b3a288ba68b3a9ff6e2dfed049ce9dcb73693fd472402f62ffb7008edd7ca24b804d9d056fda67b922fc79ecc54ed00abc5f239f73d16ff3a75796797fe4ead37c0c835b8ae1bed847c71fadb77cdf09f7292b72fbc41c9fb89dcfce64b6794e9bc32f6ef402e234bf7))))))
(br 125
(br 162
(pk 8 26 0xc5eb3c839bd053b06ee36e84f2f7a380f1317817e98d8d69602dbbd8f3d2fe34c0735d0f9370bbbe9317c9093e42b1e6f1fadd051b7fdd6133bcce779be1a7d9f684f25b9fb89bc47ef4ec88ca505669fd13435ee7b02979e52cf219908be4a990d1bcf80a3feb328fdeb174767b614d126b35bf931fee6f46cae46d853b1ca267b17a7c0e7195cc8fcc95ee908a76a2ef46b68b378dd6d5b87eb708b0b1fee4d7fc6715d130f5ea79922f1c96c47dd)
(pk 8 25 0x845b537b0f44726bd48a07599756eab01a86dc46b6a13f88e5996ca56e0e9f228676b4943d107deaf79d9b65702bdc54fe1b92c56491ce1ee84456e8a258f87aef98aa6c7248090d9f070fa1c0ed6ee9718a9ca82a3299729377a901d3eeb77b580e649f4df27ba4c470cd46b335bbc729f04e267b90c6c0f6081bf179a24d421b992bddf0f8bf74cf212929e987be26b37bfe393bfb4fe098cee324a9b745d6e9907ce3325ea1b1e6ecdd24135986f6e728e50864a443dfdf2ed6e72bfec73794805255e2e9ca7feb174feb7492a197da68bb3e7e10b596c0163dcd62cdea4aadda06d46728caa3804df01df5aad080ea483bbe46b338965d9f28bf91b21bcd2a79214f9fc7e3e4f9ac8ed0a6815a17e8e56e1317))
(br 119
(br 81
(pk 9 26 0x1be5382ef4fe9dbc9ff8b1cdedb43b3c3f08ccfd313bde93177269e71f8964e9ec8ff77875e5e804dea2c72692ebe899722387e07e1c320df92f8dfb76129864873f17e1a4a897734cb905e217f8cfcec23f2fa0d92eb74e8fec29a7d9853a432755e5f77b4c83ffb5dc9a32f3a10bed35ba14111d245c0ccf3bcae5de93bef3bf3c42cb3279872da44ef5f1c6853a89d6896722688464fc5e79df33797c9d11c7289a4d242e9dcd904e2de517b02bf90489d40fbd289b41e93a23bbeca1168a58145c9a37a5c23990168a19e7010a682b69b2faff197788e579fb1c5fe331955a092e4eb1cdec9dff1b4e75bf4ff5b5a6fb5f42436dbb887f3684518cd375a3787c3af308b908cb7e05d6e08f6962285e8b1c021fd688785bbb9a3201378dd8ee336e59062be7a5)
(pk 9 31 0x4dc3e414f2856450fe6d0bbe2ea889c1386696c2e8d87e9d28fa83ff30302c39e50e4ec928c3da1f3040fe892d8aeefadaa4ef5f2924ecff37f186eef82914975597a19cf29d63b8c926eb54485c2ef963bcf45c34344338f86f0e6f7f1362750919a13bbead0de1cdeb6f1a58879b38d3a6f5b945cea108275081a3709d0319cb687f227fa15ea76fead86c0ce58fc4b823d99c7bad5277af90b8274dd3a87ae95196d049ae2c77a94b2fcc903f5c8ca16b0df5c8f8360de3f9b7f391d257a12b5ac4346e232753a92ccb9b0ceb69112c8e2182219fefb2fa51dfe4b92de7fa44be4b2d94a755624def549252bc73a6379ed9e9b28e3f3a094b25460ff25288e6b4f689bf5ca4c6b49a908fde4df92da6f20951252bd7cf51b5d28991fe139bd465d17450d8e4b94997ddf030f69536f675ff18c73669e54ff2f87b8331240ff3a4de4a3252d5a292f9963e6b5b5de5165dba4a4c13a1805c60ac6e6f83fcde139960d26989638f621ee5eeeeace3fca437f1072e8e1bc7619ccb8201849e4c9f9e56ea21f4d03f96a2515f77d9e6b49a4bce1128be7e19bbeb687fde25923fb29de9a32f3a153))
(br 115
(br 87
(pk 8 23 0xef40a43677dca20936f7a9f00a105dc68767bd56dd73bc1ce7d96e85ecfb06c846efa689a673ff5a5b81d6c07254b03e5ca5bbc9a9f1ca91de14fb42015d7a4eb46c8a5d25711526b3c5ead6392ec2016bba54c08db9f677ad3b742e92bd5a4b087ed294a7c69db90ff4a6930b92d3e45071e53ee887d8e05c2d7436325f962f329f32aac6ec70098cdf1fb6cde81b27dd23e9fe268b9d2c525a516e890bdca217b1be14bf2da0ee50a895e875d4025b04c94fd4b4fc9)
(br 99
(pk 6 14 0x427d708b89a5fab42fc1b309750a2600e2ee232162b7a89a294c73af60fada53becb17e3b52bd9b900c188636629ec2e06d4611315290a37245242e5)
(pk 9 30 0x65f3a0765f0ebc0dada2a530974cd3170e7ac6fa6966cf3a190481bef98c39cf57e7ffed0a1cde75d1084f61b8b9d766e24db9fe63b757e1bbca8737b152c0a696dcc6b69bdde7bcb158982e5f80faff614a5337c2bbefd57e1115178dbda658845c4bdae23439bc6f4bf454ec06c9724b7017eb4351393dd98bf02f6a76933a815e2a436e7b31fe79d9e2f1b9d3471737c0da89cbb53b17eafd261b1254cb6653dab58a870ba8c6c864289a764b4ffe31969465bd4ad4a537695a223b9c98f5d1b3d986ea377cb4942427195d5da3e3f1b50e9a0293677f5a110b95064d7125ca6fb2d9c853430c8ddd4de711c9191b45eba0fd0bfed323724df95e5f51a562996a69d8f65ba265f58a2849a5b77d0e89a1b17e795a6530be94a63e453952c25e4ae80d83f847b9b52710f1b4cb62697efd1f85fb9472aea88b855d2ff8bc4a86b4ce0bb143da1558ca26c5d32e8dca65594d3fd04849c4255244d8da918afd17228bcbeb69e53dacd4387b19b2c24efb421cc3629f69664d5fe86c5e9176950e67f9deced132907)))
(br 109
(br 87
(pk 9 21 0x9b26d3e7f01a42377a01f712c7c868032566e92697419b6690da7c9ebfe1155fb8b8642e2f7fca836b8e10fa124bb5f2d6c07d2d6eec36a5435042b74a45262f2ea7d6665cdade99450b146bcb6a6510da94ca4d3bdc57e8a58eddc22db229f8c30c866dfaf130eb98c83c736e8e599621d9bc47cf52992a5c6da75cb0894c9d15ca546484a2f7685328b8274d994c7fbb4331794844cb4b95b70fc4b83f84c29b660bf48229652cf4fe4e218dedc14974ec02e75471955b3cdf612dc5d44bb7f2df16e502e33a448dec908a633442172a19e926d8b0d0896f98a638fe57923ff49b9447e921710cdb5d3eba152481fe7e17fd25edc076925b53086bf26aac650c9d2edbe5bb5e275fc7cc73ff2505ee32abd30dcb931c858fb3434b76bc86f789fed7a698b5a012dcfd8696e919cb7b)
(br 99
(pk 7 17 0x33fb4545c9282950d0ff1c9720f11ecb73605caee2da0c35fc27648b696262cd285c647c927b24a521a2e34e4f682313e7411f090c5df3769490a263675fc4b0e9a0f93a3f04e8465c5447b0bc15d3945f727)
(br 175
(pk 6 15 0xd30a8ba7f97a9d87d44a524c749425203c976ba6e1a88972a0fe987f939a62e4b7b16e85045464fe1f4eca525141bc969bbd4ed938bdde5f4d85c9713)
(pk 9 31 0xcb3f59e82ff95b962a37073fbdeab170e5be0bc4c0a2d87aa2e215b3f2c02369ef5a9d454b7910e2735b04ad4f61198bc461cb2f4c82be942d9f79695c46eb44c9ad35305d45fc77a25e594edcfecf44e7f87b7de5c363de084b394140da67b28a6e58ae12dbd68be82f79d4cbcf2b6265bcff299670d804ffd21c976176bbdbac6d19299fb6e77b0d89ddb4259896733b144efcb827ecd97c39424b4393682653732f1cb35355821db6bbd59ead43653cb15e30d00af3b6c3e6fb3d8f02bdd344d9daac5f1614529fe1b1d76266450b9e573a659eefecf43b1d8b0305e6d3d1efbd1e748a58aa4c38fb988d9f963f0f9fda6d7274f72b85cfb82b63febb98b510ac06b2c047b111ed22b6844a766275373b09d53422761b9207d047ee29d65a11b88cef6ccb935e9d8f70d1ded99caab2e45cf786c960baedde876b8fc474d228ca91fd2b3c85ff55a1d3d498956d222ae324d797217192fbadde9b1fce4172f34cda250fa5ab4926da745465444bf7a90f7b62750ea23bab5fd3a92f7a1ca28a40354e1bed))))
(pk 9 24 0xad4366c5ebb51136da71efa7a7fe06323bf369656a13b4fced0a57ef9b6deafceed17a7a86b27216f4ad1fe39df0132f141e82bef8047f4498aad06c4d1973a0a73464a216b4874b37b2c19efb890102bc4f380aff59a09bc6f652749b0d21a2bbd906c5b6c2ee364f561fe385e4ffe2013faad8e579ed2e0045b7f379c71c177d20d5e189123f7bf2685719879f8b1cde8ed061b24011c7a78c8a4e9ed8e17513fbb47f865993ade514d13429c4164e1f71de9a7bbce07659d77c3d3be65f4fd9de147f9b195bc6fd35eccb4b5587f8e30a59796d56bfe47f8fc14de022f91dfd9146ec74daad3d1bd2dd626dd7b615e5acced4d418689bfb5981b1ef157681804bfcf3a59fd9e91151bc4bdfeed2bd0d6b8972a05450ac7eb63fa6c9530fd851d866eb3a4dc8a74af8ca0829c44dd7cb21a9b1e8fbcb05ef8fe6f02a2fb90d20bdd59c71cbb4b90c08c86de9626817b505ea3f55b1df377c3d173d4e2d786966dead1fbfe0272659061546b3779347b10fba45047ebfd7c06cf697190538386ab522427bfb0f3c99e9f9c9d052d9347e7e72fb79ef0f727ba335442187639dc2ef2c54b13d869ec9b764ffeb137279f))))))
(br 171
(br 125
(br 93
(br 152
(pk 7 25 0x96a38bb04c3ba17d534a3664c35f947eb11c6f831bd3d756ee257df4251bcb32c74bb3f74966b147e84b3d65ca217f0fd47920fe4b74fe6eb72ecde512c5cec9e9f25bb554fb0beec5d6f6593d134fbe71f3ee9fc4bf23493ebadd0bad7c17937a84db3e7b72d53fd65d9bc85b6f31be22e9550b6c37b310a5914c52ec913dccb2de76e7887be77eddba75f9045eafe97)
(pk 9 30 0x18b762097aac529335c347cac7929e9136393e0cab3e0524f0d986f83322e77483de2b44b2410be4410527bed3ef227d535dacdbdda22cc2b88c97aba2eec558a8da10dec14959a6b6290524d7b1e764710aaf589dab27465de292f4896dd648c15985ed78b91d13b6a92f2793dbcb444ee29b65d2289d8e4776e4adbdc52c59a972885662a92c74fa6988e21493554f7fc057bf2729acde77adc08de548a49e9f395ff04cdf661ad4c4c82e608b0a37d3dd66f26a7dffbfcffacc8e2fa52f511d265b6bbbb5ff3587a6f39ee9c4e306524e9bf24fc0fc17ebd099e9d617f1bcfb3f425baefb16f55b9f78e5db724508b3c64e54993d3e19492a917b8f7de2f4b89a0edaabf21492bf2282a8937c9d61db724bd8e67704f31226d902bf9aeaa924f77c6c29efdd3ac85bc9894adc5ba2f27bdd6e6f1bc2fa8134ac1676418160896de9f4ec22c7312e49b0dcb))
(br 69
(pk 8 26 0xefe9fbd59237e29bd4998aba5f472f78e45e979ee546f76d667b0e72507cbac6f34cf90482eb65ea8a9473e6f179bd4e85a277c915fc92829f172a93a6f25acc77f9afe0639bbc5d716f6b14704d65e9ed0317ee8c73c11efc8bedc732764844c7db394bea069359b48a382f655ef2ebad08c54732f229ac5d274e6f7066cf9b6de9f9c5c1cf0d7ede34eed110d1f93522446e74e73e7dc127d051b59b462a1704c5eb74f)
(br 81
(br 113
(pk 5 10 0x6917a085eaae6a32bcef67c2d4d46c525413)
(pk 9 25 0x69a161258b31553240ff150d51a4a2d55130701fbc1ff95bbd8516a608131fa2877145adf153bcb8f62d145d92f145b94b52dfe79634d08bddeb365a5c2ea20666bca3b8e5b1c7b37b8ad3554299a912d88a1720a5b147b04dbeb277498aa50b9907bc0a7db996cc757b5dd643d32c970546495229ef01cf57c9bacb7fc475508c99240b96cb8ca5c733fe132a72884be93a7c239149649a206ce252cb32cca10eff174a44a5ce0884a566f79c666a769324eaa0676997c4e538a94ec9aaa0e212f0273dadf8a1c8ba63485c4e91c22728c8bd7d38cf864923f11fbe830574a1a4d76e7e5a367b6993adb7120c9168fc8e732c8e16c18470742455a9ed21d340acb322a21152f256d3562432567e8e154f909272dd2455ba5ebf0d7aff0e8aeff91508da60e2aa32bc32dec1d26847cf2c5c420d8efd5036a362adcf64304efdd16ef621d36e95e06d335461eacc6632dec2edb0f5335da4d2925947ba8777d57c9ff72819f7cf284abbac5bbdda7b1a4c57b4894c910e9864a9cae65dc854962dd32f6f92413aab1d46f2294eacdba84428216c884ec765839261a4367c2d48a26c7038b83d3f7f))
(br 75
(pk 8 26 0x327420531869cc0a86bed13cb1fb2eeb1787386c120a060d9df4b86964e84f2a0696413be87c9845eb5b710bcb2c517761e81b394f64bba664b17a0754730bad67c5160e0390a688442b37305ee796517b289dcaa55422e13509f8a4179f2b82e2fcb96a7376a285f04a27b0bdb8e6974f197ef8fdeaeb41179da43544f869bd3e077f21ba645b72684eef88ab6d10f685ccb36a80f3a8a4ed2b74b2dc7a0cd5d162135bca34b941dea9ac1b7aaec65a13984e52ef8e77639fa9d20f8a4102a1154e87b65b2703a11ed3491aa59a3d06693a5134d0a4c19aa56e34b9576bd34d5484bcaa9303aec5a4503613bcbd50d7f0645a84fe86aa8845d3b489660e55eb17a080ff42217bb7108bd767bd32df2e9edf1cd44de6bdd)
(pk 9 28 0x1bcba3ed08a9ccb6a3a383bda09bea2e991bbbc9d2dd1d48429ba6349570de24b9a63f7f2443fb6acea8d27f036d33b7d72e551bcbb673a86942d355bd5971fc75e6b2076457274e6bb44fbe4354771699fd976585d56093a86b0ca1a2cb5fe6f65dc4b5efa7516e11a064b9745b9b4b4c69174b0a976f67eefa12932e3d84e48a4153f04423f06c13cc4997f99ba57eef59eef4396d3cb4965c9f9271b9aa13a76d739bec92f6d9d27cd793f0ef29962e212d04e96075b4afe061bdefdb8efa139aa815df9f16a7469268eb8354d761b72deccb7d3197077406d2e28b5db4d49dba6b872cd24d67b2681d46e61adbdba2ceb818a53a28e073e5dacd772efb750effea2744e8e67b6d915778a9f2693fa6ddf52581ec93eb6adc6bc1365abf20f781ceba2cef81b8811845ff10dbb4954334320a9f718462752c1ee8e841ce5595dd11ed04ed07553ca8775bbd3e5b68ae8b13f5fa74e36e39c239d462154146df316811b947b076dc08df31fe5904e6524d0a2a8abade5a262dd1630baf2c75851109d46849dcb755489b9dd8153a3d87e9d77c0f72f543a66a2686b7442796abf84eb8b052dbfe44b552f)))))
(br 119
(br 93
(pk 9 28 0x254b511ddf6620ab6df80da6dee3ed2c8ec514b9ada25ef1af2e4ba8f2d8e2913aa8f6673fbd4cb8658ea4b46fbb03ae15d16e20a3f28933314de37b7a3f28d8dc45b734b0e34745962671b3f928da8337a3f51c88c8ff09c477cabb01a84856b697cc65d3fc311188e368297d36aa865b048214e5f1769acf79b379bd25edcb34cbaac742349bb4e66bf2196ded7725d9732feeb79b778da7b3fc0c413186ecb15ffe5d25caf62ca72e610a0f41596b762cf9c4b2b9474124ba51bdfc4aa2f2935d9cc88f1ccbebb96d28f90dcb44648be2d49a78c5c52f76c44bc9372d24e3447e21855d42332df3997549edb4cb2ebbd56874e8b17fe5e5c6dd5057f1b6f78e6f174158af2aab6a061988985ac5eaed48d790379d3ccb903779e765c99ad481d586f0d036b7223432d099b2e198baf657a091181b49b7a1eeda673153d25bfee951bdd052a1)
(br 81
(pk 9 30 0x3c8d26be938ce06d8dc48fca3e7bc9f38161ccb9ecf9c6d6291284824cf99a1b5be81a4c471b3a4354a3cd9f61b5496c87a32bd55de933e7a63940d7d19742cf4da0673423920e74cbc38ff1ed2ddf63bf392e450bb3d4712fe67ce92420ce1d0339a53fe5276984466d7b4231ed4a10f44346238a5972442f354438e7a857cb65c7ba291519158e67a590a528f36255b47b19a7544d0e111c8133cfa3acd5fea4b368c427336e29367d8ccaf51aa8854bbc8736afa18e852466de12e9c0c3fc9b03af198db053c86616f67b6dc449c216e1d1c9767b271172ee637cd90f544bea32effe98bfc9e714e74878555268192a782702c3cb2089708c79749bc8e632c58fe5744a2414f7917b20ba6cb3e59e82424f29438e5fc59a5e1b5a65f5b57f8e79742216fa2626d19df2389632e6d0cc198db06882fea6ddba1c9ac71cd092ecf4a25d532e06219b01417f5439bc97266dba51eeaca388e6f7fc33cb9971129920ebc95453c51cdf032941389cbf9a726bd)
(pk 8 34 0x146aa84f9bce40e4a894888dbe6344c79dcd335225b4388714571c99d64d6f50e5056e554f438df6b40c63e2a10d6a506b561414392ee2652736415f09e853fd64d6df96d6d7a97c1b698850369833ac82b1d46b6b9a7fb4d03213ceaa7b4f35978970cb14a4d61e9bd645b461ce3b4cbe82411387313ab105269f0c824221a369aa97df64f5a6fb554396deac5279bc3d578da94a38bbb3d6ed305591f88e877fc33e297d5526750c56b4262e5d0ed31ce0bbe3299a77d473ccbc94ea35c0c5ef519c52742fe3959f2206853aa7f84ed3629bd2c63bfb4c2e2d77c7943962f29066bd50e4b514ea6fef1847bf2849cd8adfadd04c744639e4e4f0ce73cb8f6efe991fe7f1ed289544e63277a9e1ebd3125165f629ad0da7033bd0c6d64e3f8742253969)))
(br 115
(br 93
(br 158
(pk 6 16 0x379f85f9775b1596efbc96d49c43046d3348575d212232276b6e439b0fd6e966b975cc92efe79e4962dc91392484ba67)
(pk 9 27 0x85ae0da846f5af6e2145f29f3ed28df6dcae395118a5a65ea7d971fa4da81d69a06522be16f1b76e16f922c4c9dba5bfeb37d9b10b8ae964baf58d9c494d275f92dad71402e16f65cbd038daba2c7eafddf077c26f038da4562faa49cc5f24d7312b19cbb2da67e50a2da29f94b5e4fcb6e15cfd2d140694bee40e7066bbc8e75b5e488c0e5c945a93abf1deb34977d0623e17307465ae2f911f3ed9def29751b3ce9375d136d9735edcbd2d874965d09c214478409d9a2eb79e4b486d591b7944c19a44613977be6336cae214a3be8413250f4222f394b62db54d8b54bc52cd62b98c2932eb7c30ee4db7fa8cbc91cc1575e5bf223066e51dc9deb85e6d0ee0e65de549adc868b7cd37da4b2e446b51dd3e5d028b42b19d2c19a69f11a44f396cfb77bca7e8903899452849d73b9143a2d425977dcaacb3a4e0462a6f53e06e362f0f3a6de96d4488ecd15d3619617793f636813198965e117592247a240e1811a7dcc4939b7ecb8173c13a29b25813711e9ac851747ee48d908acc2ba6d82316c4e2baf439e99bea4e5b46c9488cf3aeb527e89272feb47))
(br 137
(pk 8 22 0x15facc4bab04d0dd67334bbc36b2c1496856a39bc8da223690557eb515d3686df07ede5972867737151c3685778e5eb10a6d4f69df2f0390a79728da3b908bdbe9d5eaef0732e734ea33a1194cc08dd3365856173afc8c615bd8e67c15a0c333498e136128b7fc14cbb7c73fce65e069329431dfc519da766632434cf9df4207153ca928b7a85ff27b15d31c8dfb534e360d997476f8897c2ac872de62214b2d777424570f4a4b6312a922f0296dcc8737e6c3ce7205b56b96f88afc5bc50a399f0a9c67cdf65867210a4fc90ce5e1cecd96ef9bc30d)
(br 109
(pk 7 16 0x85ea039ccbc384e7b317d5be629e7d6dc42cbaf413adcb4f581887cae9356efce628b911ad5ae81d11bf3a8d2b79fe9f10e382b1d446ba41a68f76eab111c3176cd27f88e88ae2151cb8cb0bd262cff2f4ed3ca6b2d0d971691fe9b40fd465e7da6b79d6bf)
(pk 9 26 0x968d925e563a4d96db398ba7213a49d3e0afd49f525dcb7a3bd15c230ba72398e6e9926725a1a8a39a7e06258643b727c45f5768bdbe93ea5646765d25668b96a5a05c1597a6ddc96863f14d10f7a6ddc963f21a4b836931d847fc4d34d28db96e971abbd15d5a9aed335c5cc3f9d6a3f5b974d1617b1b51436d975668fd6ec50ba6c0e7ef81475be1ec2e5dd3098229ee40a09975ec277e71ef1c6d10f7fdf0fcfba2deae8b045c18db24e5137da76e08adddfd7e4b31fa118da1caeba58b4939497a79d272e62cff146f6e9209512bc96693ceeb39849df694436cc8377a7e3dc9393483c53bd84617106f2b50eb485dce935242bbe494a65fae7cef45d37acb04c44b9378e65d02363a0c5a77a2f49dde0e7978b6d40c967b12d962daf63ce65cdbf2484daeeef37e73eb69314e459988dec9336ed4a52765e5cef4f625a59f33a11df4b518ee6413a4e37433ee1a79eb3ee3613a1cef6dc7b4a04d57a66f1b4fb51cfad44d73291350eb54ff46daeb6bade5a6efbfe522986c230c8fde765c1b))))
(br 113
(br 99
(pk 8 22 0xe52fe11d7593a1b4c843a23aeb19a398612515262298f77684b3ca56af990fbfc4e745fa25dc427e348bb88e7efa5c62f2eb24baeaf994ad47e13a560afbe53fce33c0e738afe5caec71fcab3cee2cf3fa11fcae2ee1593be2eb37cc17a305e364a2128c5cfee215e36394773970bb3b177638854bbe97aa210fecf2cbb0b8573f2e833479582b9d94752b21faf4874441c321a1c720d8eb284bb4c42e32cf1f9f2b27f502ea28498a2376a569d8fca4e749c7f6585c5d848ae732964f5f87e51faca593eee39d42949d4d17e051cdbc734e9233b30eee4d51c2b14787f32cd745dc502b0a5d67ada4d8dbb44ef1044a3d9b4caf65a13dd76a4eb59d511ccb4b0d)
(br 93
(pk 8 34 0x51df39be8b08c886ccb7552d26a11ba5ea5fe01b42a25d6d29d0fdfc833b22328dd9d30338a1a1c95e370393ac2848366e9555d0bc8549d2711ae948aefa641b54ac9763844b6c2bb3726bc19aa311c3d5994aebdc52742bb5ba6911bbed33f89b3b749ca2d8675887be86934f9f2c12f6651ceca45f4234d9a59f489db4e9ae887bf972a93b7b4345a571be7f27488d0331b2e69a0a8e6365d64fecf5db1d850d32f0d74b72b8d2d7ba5142d1098b4eb675440d0f68a87f4b9d7760a4563ae85b0d7f90d824d26f2ca6360f684be13b1d6620b49cbae1a0777d465f9f6b6b2d1b21b04549dbd966477b85fcd97ff7c869a4d84d462f73)
(br 81
(pk 7 20 0x2628f06cc47518e78a5b5ffbe072af68b37303cd8c65e77c6f61915da9474f6c6cf6559d8bf65c309c3d16a4d8a23b1caf028f63351d6d46d27669daaa44c5c4a61a424332b6390cb5456aed01eda9da8d3403929ed3ab1c57390891190c5c395563b7)
(br 75
(br 137
(pk 6 25 0x109e9378742b22b27694d96c2ed3293a5ccb30a3f21a3d2cf1d3b0f3c37143cfd24b96fb5f639f597f83a447341a3)
(pk 9 26 0x554db27cf5185de971cf3d993faac3ac76fc1de885c9a5c8dac759a14b72f2b13462bc9aab5b8ccc54b8f65eb10220ac525d5e9d8c8bdd34f57f83fcfc34b7f2633a7abfd971afa3eb426784def50dc46fe49b4936e61598c0e2a517b0276e2b91494b72f7de58aa0a7cc45a69147f4eb08dcc60bdb9d38b2ff4dae94694e92e5049a633427b4f4b62f388fed7d3a44ef3c2ea215325b0f5f5e62b34a323545e2f6dc67c32cd329aa326fec5791d48841173172ba7b1097b09fc94333111e1a7585d6695e69518bd2f26adcaa540e7b25436668e643486a1710ad7613adfa5f6eb1f96f461ea76c50fe4442ba3d91ca4e962cd85be27acd839a652869084e5f04cb7a94b2e82c29d5445a7cca261a89bd39f7d8b016193467515d1969b461dcc88419d5dfbe869bba0df796424567cd747583b31d4cd3421fce1d49a77109b48617c9c75a68cd190cde8e2ee4ce52bd961d410540911d7f9f91d8b6dc5d14ce1ade1072b1d5f9c5a1d1758bc2435337d936de21b71768c0ec351adcdc33f330c343689a95a16ee86b08ee14bfdf9ca6756df1fcab17299a122acb8b4b705cb098b70ca125553f55b1d9e05cb1dfcf1b82f48146557ce96e771767697b3))
(pk 7 21 0x10ae9e7420a59eb296384ea13186822d0c132e472097b98bb66217f0bf2cc15990386e989b321d6b8ae0ac71ecbf31768ac67a11097e82930bf9b3f8bc4759857df28f2ceb28a14d2088534fc177975dd351b73a505971fb7e26d990d9d4829d5ba518a7510f6ac93a947e91ff7d56257f1669ba68274cec73c2b717)))))
(br 109
(br 93
(pk 9 25 0x13488dfffb678dd569e86bdeeabacd36974b2e84e9522ee125c054e897cbbd43363886ad6663cea637e715e483f05436e3d89df22fd6d13253985f8570f429bedb4eaad6427517b89f4e97e13b27d4246d45fc947fbd8f66917e7215c1b758b35dd31f62396da663489e759a7d9725cc055d31558ba57248ac4bfd7b2e8e1eed4e6c72daecb545595ba69eea2944d0509cbaff0ca2a445b4c84723b92beedcfb2592eb24cf8bb093eda6d76dadde6a87eafcc6eb399771c93ff16c17a4525a2ea49a5ff6bbdd572e24aebf924739641053197fc45b16c4efda45a6627da44c5cc9732e7f4fb4cde4acd18af6797c925087ebb0e9fd34732d197275e5269f925b4f5d65c9cc444d13affff0fcbadb0e9b4522ec2fdb892ecba7cbf172b68012cba3fdec1184629ef1144b97f7f984ff645b4291642ebe91c6bf5ddb9b642a7458aa7ea8fb9281b2e3926aa8abbcbe917fcb975a7a7f4a5bb97b429f265ea8b4fbcb778f60ec5dd317e732f)
(br 99
(pk 8 21 0x1fdef558b59bc93513438fe4a87d3319119cd3aa889a43929d28a065f565f30bb2d0566d32126aa9cd2c4bc5249c957f8ac9275d2da3daad137a2f25036d31fda634c0d09c4e32714711d12e1719a5dcdd7f699e0bafbf9c5128a4e16597717a6317d423a7958e81aa92ef9a59032b954f644676a5fb8427f4ac577b0aeb63fe4e9b5f89d599cc5177b4d2fb42b74cd6464cba4a08c8e788bcbf)
(br 87
(pk 8 20 0x1ee3e6a2fd4c27362c39741725555bcea4e9ee84c539b1cd7a18bb67445eed01b3bdccefc503ff2e5cbac92ffd990f6e4a4eaf28179d7e634e1fdc164a56cbb5c06eaacc6d35edc95a6975fce2f254e8bb967d125da6ba4909dd6864d13b6e4b0acba57afc4b6486ed036bb96bb4d961716a8913bf304f131caec2f65e1d65fcafcd25f92544a2cb82bc965d0f0cc5f1254e8fed332dcd08726969f68a2e61dc977146bde51efdc76a69ee4ec375cea1f38af66f9b8bb611872427db993aedfce2597fb997e17e5d2f0bf43aee57fada5d17817b626df)
(pk 8 23 0x1bfdaf5372cf12c93f9034ed4acc5e4d148ffa62f44c53363d95dde631be9d2deccd39dc30d2630a446849da1c4b253a9fd6624a15bb8a7442dcd7e31add3ac11fcb41494b56fb88bd3adb4ea446c724b18f70312db9f3a119271504c59da1e88436d778bc88c575992d0312d2d514945a6945e42b74504d63fa8e57ff9b090a8a2609df3adc5c6b8277b0ad03169cd353a92bd486f9db8fe9d10a1e5c4ad3274ffc437d0ae9ea5bbdc0e775b3cdef121b7e090495b2d0aac2e369dee532d2b1e89056e5e34aa8d27f4d40e767110aee28cbb3c5e8ea11edd2aa4bee9d9ef035ba757a8bacbd1129fc5d8bda1cdd2df395eac567b4cbf39))))
(pk 0 0 0x0))))))
(br 177
(br 99
(br 115
(pk 9 31 0xf6034e61ff6947108cae9bdc4a2d96d25afdc8b3aea2316ca4ee190b9e70cd3f4bf1da964ecb55d65b4bca0603479c3344b5b19c5f8efc6188c9bc15c585a4e6170ed123acba86cb8ca59e7116e3643f1449fad57596321705c3341c24d74f3b48e513223289f2177e90df3a5b39a0633ac9972fc2fcee5b41dbd2db5a7683b1d0e62cb2298c2b17e177b12915215ef6b615eb2cf0ebdd9aac7225f59e7207de258e7575a2cb69177ac8cfc6adc5357732eb3b8aeb8c02cb17a267340ddebd6d533edce97d8a68b178bbbbd7adaf242944ab54192796171676ce732c97bbfbef51eab57e501e7e520a5331b1c23e131c4488bcb30ae82ec4a3e3c3bb2cc8f6e3b3a69de62a69975356c6c373d4d2140aa496058665889136f3d4e37b79927438157c83435d21e3c473bd891317f560bc6c93eb869663dc3211cedacbc9)
(br 127
(pk 7 22 0x314ba326f10755d664e4585d3d73a548196de77d99ee65f0b586172cf1eb659d190ada51b98fcf07f621df9485256ce0be4e9a5d5f8188e32eb2065ddf6ef2af3bc663432adaa11bbe59d316ef8362aadbdd84feab5fe2b6717e73e24f45f81d2679c8294a649243354d2ad77ce52cf2b6165b1c5f83fbb65b1d340df9)
(br 125
(pk 8 22 0x20a5ab5ee7bd5178baf65697546291fd57eb0ad8640d2abf914ad171c52dbc718288c8265c96b7ce85f0d39a2932ebc7865344d1939d5520c3add989796420577a15934c58e01590fd972750eba5934992ca5bbe63dccbb632bf3fbdf2cc7a29970d12c4354f54d4345fc852b341ae9bdd6df8446f1777ca6cb1ed031cbbe5211039d569271dd09bfc9dee6fd670d327ad1795)
(pk 9 35 0xbdc4e27e013fb0b1c5b56549ce57d9f8fce5fd293482a1d84ebe2a2565975d7b9da4ed50f296c56173bda19a1fb7a3cb2ea4e81d506c206bb8f629ccc55a2fdf72fcea24777bf4ccbb63dc544a8b106aa98968741a2b1ca39554cc96a2fd0d858f59a080528b52d81b3f14cc928bf614d17a81b0a0c8721794d590fded045f804a2575fc1c7689abd597131412f8052d47c6717e9da9def8af129ecc793ab67365c4702d983b7ee361924905156f3ad861a553d8728097e5e8012fddf62ab50d55f70cdd80e72e7949f9d08bb93b2e73171249ac2832a412575aa8ca1ab597e27792bac042a2f158aeee377f2c2fbad09e71b58f1917d3f04ec5d0c7e836579cdf97310758fe219712fa9194c58f19156322e37284fe621d79c8d9df5de214e297733f1ea8ca625d996fc7f832cd7ce5086af5956752a63d938556c1584330663c8b2ee7510bd50cc5e74d16754fe3905d07df432539b2f961ed0975c46f93551b9c7bdcb6527530d10d79c6d088f38388e4a42df97d678be3d17731fdf5b445a8deefb297182190b854b6cf6f06f0d79c4defa8dc4bf4f))))
(br 93
(br 127
(br 166
(pk 8 26 0x1c4bb049a5271aa7241f48df2ec31ce7b91cf14db5ebc2ef1e2313d8c5a1cd0dbfe48a659766ff7cefd9cbad5ddf72b679d72ecd7efb8935459ae768bfbbafc1bddee8bb3cd9dafdfab1560e1d92b2cfaed25d9ecf721bdf4aab5c9add43b57f49cdd20c1bf2a5603ce349cab6738c4c39b689d4d37a77c5508dd95dd796d715dc2309b768a6eb485ce9b6d63d2bd738847a4009b55d2081da9385509361d96d21133ab1e7749a4bf17d1c733beb6a1b7d3b1c9a4f648eba26ab43b729ba3fedd26a5ad3a53d540ec9d294ecbb42822d89a56ce1521f22d92294869a5deec0cbb07595ae89ed574967efb7484ed4d20f5c6d44d8c524f17ee50bf2fe3)
(pk 9 29 0xd700433d3b56c58bdbb08b716e808ac1976ca00fe51ff2a375d1ec8e958b7df15724ba21ddb3822e4eb9f9ffc21fe39dee510cb51b5e48a3dddee9cad73fbf4fcedfca43ef87f8e1596abab22f0a71dd32ad856371eefb395f2bcdded6297255a749e13a06b98377b495d175099f262bde7149790497bc31ee975146916e4953dcb5bc5d116c5a18c5ace7ce22ebf31d7176eccadf4c60ac2c74d1e77b85665b309e2ed2bd82a06b998c5a5caccf3a4c69423deeb781c6fef56bbfd2127dc72779baac654eace139f92305cd210ff1cbaa35993c4a545f544a71c906e54b3e4d21dd288fdf0d324b483aa1bd9c15869e116a34909dc45a73f51069584277e559d8e372110e286e5bba6d8a9465a9b9608785df4bc5b6bb76b1c5a20f17dcb6d8ecb377e512eb906cc37b390cca2274b944a9a38a5622b8f))
(br 125
(pk 8 25 0x3f5bf93bce48354dbb9cf641373af2ca4ab244360a4e3cb35cc9e9300efad4765c134f5ee9519346508d560167a4c69aa84af20b1e09fb88a325242a34e973b78bd5507cb74e641a34944c5dca4a3f737864e6f641392788e9321b42378ca74af178c6017598aac658f398e5b6b72e8fe9d6bc9d8b2df05d66edbbcb1e377ef9f85eba82623a4d1327fb85f246f7f91e24f4f25b1ddbf69111bd9bf3dda887dd222693aa4f20ec7b899fd66ba50d3cae9de131edcc5e3dc92a749b6e3b70f46708acd0d268a5753b6fcd796c96590e6d5b7f621924232e979ea24d9846e63ca37dd6b)
(br 115
(pk 9 30 0x19732e7e191bae7730df9779c7de5c14e55b4f297989e7be4ee361364e3c5b579d2544b3aedab28da7659c9104e1179e56fce565c2b718ebe3431c81c5ebdc8999cad7512f55b4f951b26bbe3b11f2c778bcb649b33a72eba2c8ff7da76594b73423719e52d197f6397ac035cc6959d1677d4fbb6a7b97118b51186493ae625b1c95e2597844473cadf9caa4691cadfbfe339dd0996fca84de87a7324dd1607168446d59bf626616acdbfeb35d497471e597c6dcb93b72885e7097ece611293946dc232fa4429a92732943686e3cb296759ca7192cbc88a58924965ed78068b693ea6bbedcc6f19cb8962679691dfb3493b895e70ee83492d9e744c3ddb2e99765b1ec76ee2ef7924decbc1b8c6c92cbab4b91c9484ce1a5e254b07e0697465df228172cb68dd91dffb46dcb0316c7284d42a348a538facc6d770f58e11168da07fb4362b78fc903925203bbc541375a4574525e794979c6fc4c976e1a4965d615b5096caf491517897135aa76f3264312a5aca1b1335596ca46433f7b2ef2f539a4437b2c4cd974a63792eb1ed7743652c7089e7315bc9dd)
(br 119
(pk 8 29 0xb75cfb9e7192ea26cf6120e5d76f21ea8e85746d63aed735632cb17eb58b437972cbdc774b10f97aa7501d80a263ca7233bd946392fd517e062fb3d0bed2ab26177e9105ec2e50db98f3d2ecc8bed52b72c728981557ca47bcad552acf5bf2234ea89a44b42fbca13ce38a1b7168cef544d54722096e1fb197e22f4b44744de548ba8324917da49edee818051349ab5556c92e62b5725f43d658b5d22be4cb652aaf748a2601398e53c923483d59a6f11cbb3f92ef5687e852221b7e249cf07e84bd1963de732c6f971eef3a29967b391ecda0fd0af814b9dee02db15dd6597399c7be6bc2b30d9a3de7aec3f42b78225e2a5)
(br 113
(pk 8 27 0x371bdbab5ec86ae94aac641365c79ecc2eb2cc7c50d4234f59d62ad8bd9ca542fca35dafc7b446085bda47ecb71bf82bef8869cbac5db38995b1b32c645275d42529a3490df765cec3481ed50d2d1e7237d6cb9759e21efa44132bc79c5b461ebdcb62e8b672e2ab6bb8ca45ee7b499895244bea8f3909ef972d972520397fd20cd6904b88d971cbed3b759f60e5d04c475186e5ee62110dbba5566f4ed1b16bad663de3c6f2fc135f079d74e49386b2c7365c6e632d77af174bc15868bfdd64ad7ab2eeb76a8c5e42e23b774a365f45)
(pk 9 31 0x258fd5a3ece7d3967e8519e1585343f4e89afe77cbc37c73a415767f2f5e2aad6f3be021ff01005568e716dfd8eb33f26a362f410592251150d21bb6b52bf4d49cb32c049d32cbf1665397030f29b96fe795d1ede5edff2db54beba53b0364165ad50dfaf3ca965fec8358913b25663ebded589599b9554ed568993bc462ea12cd7118ccf294faf392497e35eb7453ec73034f4e205fb6b8e45a9daa95528bf7e74126e20cdf3ce5b67904b6cfe397bf70d78ce58895b573b2e4a77bcaab2eab251efdeb4ab5c8f69d32e7a436dc0c52b3256d9dccb41391ec52cbb0a75e5be11f770b7da869b6f659e3c3f9e98f03597036fe257917e8a0cbd9fd758e37395a4aa795b5dacb8e5af274aa5bad22911a06554a6580974e55bf583332cbf3ff25564e8e56e2d73566321952422ee5f394a98f7d832a789ff4926949f9f76635caa28f7842695612fd973feef2d43486434154711cdfafd8f6db8e590d2f7307))))))
(br 81
(br 113
(pk 9 31 0x4a25dd0df4a63311b47e65b7658cfd8fd9672988c8f3579cd0dab53a9c7a4d7a4cb75f5b1fa6f1979d645c333b17c6bd4a760e711cb72098a5562395e4a71ab9711b4ab7b31e65f054d15eb72fbbedfbf5ba0f5edeb365d3b12b726bc9a6312e5c18b7e2c749844be934af55436b2a3599498cbf8a1c64de903b37f47712b31357c3340d297e17cbfd556de65f41349acd463cd5e114361fefc91729572eb3a7634aaa931e796e3fd52d0dc22833186926e959b1d0cc41974e4ea411c2df95e7b30a0d7d6700f328bbb3cf657b1d84225f6bba0dbba690d56372fcb920c5f2fe1a41db82672950e78439525c9ba86ad90d717b08ec24bc633dc7bb9721acb8ee43900b2fbf32ce2cfc22d1952765eb4e37290d59d9ce2cf5b59717c5c64dfae4f38b4e559d66ad198df568b4f3db84b0c1cdd36c1)
(br 119
(br 103
(pk 8 18 0xc240cfd8f63b271158f6e178b8c8da7fc4ebdaf8c9b585bbadc475d5bf3f9c5bcffc9cb8f3b89c85e59a8594bfeb41ee28c9c6655a57030b817088a81b789b463fe39036216cc934c50ef1e1920707222b789be4237b7028b6b73dacbbd7c64da17cb73356697d3db8b8d57143f67b89bdda866ddb8bd46caf308301e271b77e56ee32e163a56372165f2cc50e5bf19dff2de1c6d91678838ecf623b368ee433b11adc72b663c65010577c5ecb1b5b6a3aff628365ba8e473fc1)
(pk 9 26 0x65ccfc5438b34bde5cc5cb49bc8723877c7f9763dcd557c82651fa74cf1725eb761afd2618e0a06794e8be49545ecf3ce9332417f0bd8a925e95e5f44d03009bc9de32ce3ca7488c2ef67389932719a8e922772e59f5dc6d297b43946578a75dc2ecb9bd8e4bcf1bee65bb2e372746bcca1d9e82424d72fb7fc33e2795533668c4657d1974ea1d7f84e266ff9ff6f0cd8f6bb85d6e519979c1fb0a746e65268298b1d8f0badd7d0849ae43308b3d7fa8c7b3271f48d7bccf4e3f68434bdafa44b6748bdcd545cb2ea4e38406cbe4d74a26912d9498b0a8cdeaa9d1cb16b42bcbe8584df46e92bcb91f98b2d8ef60cde67a59d7f9e7fb1e74f496d775190e71b50329179053d56a1c4cd3aa0621ce522f17764ed16293cd1ab48245dcbe886cd10ae565131e73b46cbe2f6bced1fa18e50e8997d2698b1ca5035932db80eca64c792f99a0bfcad9cc4755ef))
(br 127
(pk 9 31 0xa316daa1559b8a84623acc23907158e5f1bd4d20d5efb98d9d6909a2b5368ecf7179c9ccbc29e86cea9aa3a60ccf79614d316a966bdb984ee13df68e6c77294755ba5549db3a1134a49d59dfc55e25da5f437798e8642728465563229e71a662bb9fff27f2f01ebcfc159617310b534a3d5712ff5b73349fe48df3cacedb3e7afd8a5b2f53aa2681bd6dc5b3d9938fd8f194d33db62e5ab1ed789af9c63e19142eb5b73fe294db383b97ac114c910da606010701ce569bf749cad79ec5fe2c5317fe79de4876e8262d5422f4940cb7c61345c02e318fc2f3a06b501e9163b7755a488b6daa9c65a678789c49516ef38acf4b909af61cd9a516efbecd262ddf5f0cbceaadf86f9cdbc1811723f603d56c28679f88c2f9bc7e0de78f3a2906fef27dd6f7a7fe7527414fb1d79d25f8ce26bca3903b0ccef77efca05579dedb84d1ebe062dbf621ceef85e49dff243009bd275e41b1349989af354199c7edff557e51b5cc6f5bbbefca175f2ff2fa0caf552693a19d196a65005bd8f5ba57223c80ab40d9cc72fcb056cfb5b9f95cd03728b577b6e42054d5189b06b31356ebe2159f49ff3973c59ffdc45e9ea8ea96eadf393a5)
(br 125
(pk 8 23 0x1ec8465bd9a1a4ef92582eef7c4f3fa0c95b51ec9ef9ef4db170ca69e6aa138bbefb8225c8a2635e172f09a84c60a3215afc477792d543f63e0806cc978154742331a0d0447921be8ac42aafc5b96054dcca95a11e58d28acf31275570d3f2b1db689acd5537c962ee6036427b7f2917b1e17197493477fcd6a1aaae639f78e4ca790f49adf3f8669da8d0349b8d6caacb0bb2e34a5bec5a422162ce45e3dc139a8a0bc231bf3b2c8c4fec7c35b64500f931ea2ced1ff2eb6c936d976e2d5bec7bec2e9a2138ed888dbe7f3b58c0259a28d33b0a9cb2c5e820bb8b1e2b0d38dbd270538b924d08f0d4155fd07)
(pk 8 28 0xe9075eb29651dec0222c5ea751b4349004fdbbaea3b68e1401e249c20bbf87f8e27454e9e22f6f3a4cb8ffbe2f6385c3f6f1e8e75a3beb6ad59b1c15e58b967fdda4b7351b0551b087ec5967fc5d34d788a90b8bd3b5a80472c782ef6cb7497caa5ab6446b3128960e482e8316b1eab0d4111c6943508422e5af1292514b2f1e17f1e632753417ed0e5e4b7089625c9291caac0c7b5529239c8a4b57ec789a7ff24a34ed9545f2738a0c5afd1b99585547f3f6588f9718dca1a61c34d68bc72cbdb2f4f9c4a8ad8cd2bf637dc9f72d7888db930b7a71c52b48a92426bcf663b536f2e17b707)))))
(br 87
(br 125
(pk 8 27 0x1f67331ef6eb77bfea356813aa3db5bf3a892bc86c3f452e9ecd6c795ecb00db48700b6d745f10f6d76949b7a4366b39d93bc2eb4acb1e4d072bcde9ec7b9243f164f08c2ef78f75fb1cde80f26eb64e54ff8e67bc7a8d9e0ae2e690db7a898d2d6fcea256557086b55a4eafeddc618b69ef64efb3d95e529303104334995e2a7e0751b9ae33db1c2ecb211b5b1ffa038c7da2bb97433275c657bf8299c144d0329aaad2090cc8a84641cb149537a7f7948225d535a4d0356ee8f636f74c8b42e01a927e0abde4e51f1c5cfe77d8f69a1fdb8656e5b8045cb298d56d2cf0aa4d9e9aeff587e77b6edb639fc9a4e8c842303dec0d7e777e49c26db839cb720c64275330ce78fdf6e6904b2c57a6967d6ef96de3aa00df5db84454af5184ec76e9cd768467f67c3a1)
(br 109
(pk 9 26 0x21cc5b717b6cde9af274d6422fc63a29e67d7faacb27711170b2e2e9ac0d9ed972175db90e947b72b480684e8c4a2687436174eac59e6d2df176ba176b8b4713940d7ab5f1e590a71924ac7456b9aef0dda63439e6368bd2b32aece20db77759c529cb6e02c9ab08478aba64436b90b1c5e6fbd42c34dc36c1b3763aea2edb4b9ffe1c9793a64e8403541bddb5cdbab05638b55573ba42e4d4198fe844f1ed23f7f065064cdef5ef6d77e51168981b63887938cacc9d49a69bed96eeab1748593cf41763e1a924a3da0d0e899297c649daa17db95422b3194317e79872e6ef3bd4add08c3317ad864a39fe1b0bf5136b8b5564af563b94a8c68337c147b10dedcd13868563ee1ac272b2ea47b4b1adc6c9842edb42329b71727dbda10e70d7fce565cf611685f387b1cf7bedfc5cb88dae95b6087e8326856b7050898a0c91f3a50542e453590c340444d5fc3494c692cbadea96e7f2fcb)
(br 127
(pk 8 25 0x7307cf5606cf3d89c2c351c02cf31219fbaddf5d0dc1b01b3d9feb4adab07bef1bb4914df2eb14fe81aaee89a86eb323ac047b5d84640c127dd1ebc6580ab58c7b392a97482487ba9d33c4d7b17b75cd0ac84acb9e3ad7493576c2c738f1e04655d744c7263c04ab032bc5bcb490d78aee41206eb6dcb7c57da515a94d27945e7f31b5d64bf2cd399497cd9d2ceb9d412b5e57da4d54020739ec5e92ddf5)
(pk 9 40 0x206372b5e777b5ddbb99efe65f18f6b3a794c5470897756512647b4d0a25725d57add854777c8a8700a069eefc5cbbc8aef97c67277e774ee8f2c6c3d95eefdd1c826cb9359a14896f640ac9d6eafc3d3ce5e0b9846d6453945e7f46dbe4232efe802ef6fcbf6d1a56c65ada51761a534c9cdeb528ce2d9f8a66369729e9cb96932fa1a7b2bc5e5f80352896363f315be578e99a5fd08895a4de9fdc526868d6c7252e805c6198fc4a9afd1ee36cba18e56e811a1b3db4944bf9dfd66bd09de133ad7deab206c5ff61ef76088597aa6ea90bc18d900a5129f8c934bf1c9ecc6fb94342fd49c7ba8701b579756eaa9624dde526f495acfebb612bcad7b179af2d90f9397c0da7aaa543db5c9065958357ec74385d65568198f8a916bbb7775b58875c2ff2ebb10b94efc22174fea496d4919712faed8443663904d9775bbcb6f559fb25a08bd9381b73208fc9524aa5a1fe19e5735b663518b50e4542215d007bec2735b455ae9d))))
(br 103
(pk 8 27 0x4f69e22ec4f7cbedb40d66b3dbf0f704027f37a758a41ad146f3a112ce65f6eaa96c2ebfdbf7da0913ce6ef7d8fc79ea9bd1b7fcf6b76d8da4b2fd989eaf5fe373d8bd55de279722f5591173040ec86772d5cc835790ca26dd09fc6bc078914c261aa067c6dd033944f4257bce3eedc33071e74363c6593aec7e734d01c332cd5eb34dedd3bf6e7f40cb733b6cb69cd156c426f3eedd7c389fd6a75e62b40b6e5b7588b63c0277a0f7d76cb9091bc5e2aab30ac9b96759ed540e2f44d965b2f95e732a65b2e77a12db58aded193981db165f0dd7563a8946dfabb3f8eef56ba061bdfef6011a5e6b337e547e5783b12f3ef89a578f4ef8dd8b4f0cc13edc72cbf)
(br 109
(pk 8 23 0x6f4b759a4cb77abcdc5bbaeac7395a47b71ad036aa10f4b2e79b8a7517eb34f20fd98a64ed24f67b98bc861fe28b5d276a18b68e40932b9c65c798fc2527b731fbb9ac3f293dbf11e72facee2a2c4f2f2938b5566fc34dc7aaad6ac26e621ba8b1161a527b7293f126816af7845412258cc9a798bf63a1ab9cc42ffa085a55b8f5565d9e3ce7efe74adc9af6ff9af5ee56764eb7327b3435d284ab9e83a5e598cf7822b956a262eba45a26d9add557cb61f97e2172950b50cef0b50c3443c59717eb72dde6171fcb7b62d8cc16da50d4acc61755b78221bf65e4355afb6bcb)
(br 115
(pk 6 22 0xf61caf295fbf156fa7291716ab4ec6fc6c9619b9d015bef3879d2d26effd422b5097d8e6f8df728ab2dd22d2b596cb8b53b74ace4b51d9f585b226297e6bfd96dba2f)
(br 77
(pk 5 17 0x44d13274bdde3f3ca81fe8cbb3d272cda56e42716bc69eb10d697cf38bf)
(pk 9 42 0x3ca26fe955b87b269577c876ef302aa5a5677f967d634b987721bfb6a3d96722a1975a6da64e7b0cd3f5bd0ac9a3685553353abed221e65dfd552f3ce2a85cf38668db2cf65d42fecb93b75ad8efd9e08fe26adde6ba2df69d6b4417352746cfedb40c673ce0d954ab8e739adc5e6f4ab2659c6621818da89a365a5a9cc0dbbd3185db6399dd6e8199f26fd4116a44f3bd431b9b2d056e5f53340db7f55f65bc52a9fcf3a06579a58bba6792b76ccd47603c9a656387566836eec2fd3f86ead76a0fd43356cf16b6d3f2a2acc96c7fc4b696fac0ed8a18feb99a75f34f615f55697d62b3c0ef7e09d565cab3b05394472ad18f70453f6179ca179904df6a375b2e55b359cb3c111dcc3487717a0de63f51d579c098bd66332cc5e17a9578e61f8eb533b32a9e87ef634b5e1df9d0fedc3255bdf133e1a5baaa8fa4323b98f19a150aabd72172aadf95713167765877ef85c957b104dbf343f62aa8c7275f476ad406a7a5cb4855ccb42d3a78826df9897aab552ff5f505d60ecb72f0819dd97e90fdd7543a5a46f6b0d2e422d344d199fd46f38da853cef152fc0f67e3b9bf2705dcc6774a15b8b5ba2fd2279cb7932da0bec5e5bc0cb7f546d6d555f)))))))))
(br 183
(br 99
(pk 9 29 0x113cfda7e279533e1d362bb93606ac82b8dcfd0fc49b5163128b6c4a0937df10f3a4ab3b1c799cea09c7e6da0763ca24fd1b00372fce844a62af64ad76f3ac89df104e7e79ea9c66cbb4af3d0eba3cc9df913caa6c0f9610edeb24559d9ebb84b2111fa8ef1eb3f9cbe2f4d81c5c5f9f37dc1e5a3b256fa5ea56b2c9cb605e6dea2bd65f768570a0579c17f069596cbe3eecdea5f79f0906eb20e3b6fca5de9b6243769f80ec641ae8e7593a471c84be5b76829160be3c429d2cd8f874d02a84a504f5f3550cbb0b9e7ef99e0e4a8717e0225cb6897cbbd9d21eed56b56383b2d84f76f63c2e21cbb97d30e756c1c6603949e70bd1203976cc2ea7404076137a1d55e469a5d2269c11776fc3128dfbada238f317e8763c7e0349d40d54de23a8e7a2dd995e94b3088f3d329793da1d366732e79d0c9055bc6f79c0e41e38df9ee271923d96c5c825fdfbc966864e8dd560bb0a453b55cd94bedd667efc0a5e8d93d064ec4195e9e8252be79c0d96d5a6127e7b789e2de5f121889078e5f8fce076108e5a09e72f85d0d93b761be0dc5764ed9c2fe1c82bb0d)
(br 81
(br 155
(pk 8 28 0x8b0d27756689bf522869c62704c3a62ff9ca7efcab9cbd7cdfa2a4aaa8445aca8c92aa5e9af211559826fd4372c3f09dfab2ab51d9dd267a7bbe152519fbb0524aa0e5c8f3f79ba85671708682b979cb1f8971ff79dfaa5592c7ad50d1ca1d564e89e94f20fc4f2312a42912f96792871fe3859e2c7314109d228da1a4d0e79e1a927d9f9ffa315e7209aac9d21bde4357ca43f5316d2e4204dde79d66864b94c850e4eb6fa4bf)
(br 56
(pk 8 29 0x12b8f75be12eedd1638d2f4875ede6bd8f65b6cf3a1c76a52a86c83364dcec4fb338d0fe47993a13bba656f438e5099621dd63d850e4ef7ccb096064ebccbe82ed44d23549b2d0b4629712e4589f960df47d39743aac63091bd2b826cbaac6ea3b6d1b16828da1993ae3c681a767be9983d425df51c6f79c913c4e25f25f8cba104c9d598dd1351b1edb43b0a45db6713d569131614369db7505f6ef16aabc84593f2d0eb3c34256e93d36ab4397fbe2d0dd56865f25cbfc71e649c78390c5b17e949e0731f1ec9d0e4ea68af327ef0e49f36f23cfba27d5519de88c393ce2d4244c337ccef819e527b93944dfeab21eeb2e729859e79d6c42bfc4d79dba6f55b4ccc322412fbe672bbd974621cda8b0f395ca8bf8e17fe5298f6717)
(br 67
(pk 7 29 0xc42e4ba0d9e6c49a53c1359b1c7ee921b36f2ef05c9a9369a266ce9ca7b34ecd0726e483f0701d34d2446b282e286b8d3a26a1011b4e1c4f4db7bd8bdd2fb2db3d034997da6568b88e2fd182ec4efcb10d51c8d2a52265d3c8193af2ad798c64ec917e6c276129b4951aabcc1125bc862f0d17d3632a75349bc70df1fba0bd3cbf)
(pk 9 30 0x2a86ef324546ef9355a79de50d2954f3c71bfbc840516b10718d9c79d8e9bdd18c38bf9e71bb49b6463d2aa828bd9e826f43479f7484cff98866c799683bd68385b67172a9c79672e5c7b6e99593b2efb425df26aabcace37bcd3a4340ec9c2874893790eac15d3556bd1beca729da4d77b13d45a4f2746e928a2334c60c434b42eb396439e85b670a588bba1ab25359b7e5f2a6ea48c597c679acbc9ba9bd33134c524df462097b2c86a84a2ecb94dba371353d67be7189c552d26d350dc717d0c9ac7cf1be1c4d6e9ca65c35258f8fdd8913cb920eea1c79d9cedaa43509b310a68875ccd89a0e0c6ce799bb74de7b2da6c2f2492aa25d97bb970f3eea6c4b8393407b3a7413110efc3962d11ce57fc0eb397f6c045092a4c5740c869d77b1e6fdd21ffe08d51341c43672a844b464e2254dd1e6119ed8eb329b4c88c466c3daab2e2249ee90f3608d12b382724924a5f809d54f3f1066ee37ccc6c78bf2740e17f0eab76f1))))
(br 87
(br 125
(pk 7 22 0x4938e5d9e84545dc79feb6b8826ad03acd2402375df7eb3d0abd031b8d201aa4e9f89d38d88aba50d59968a67d79fd91d67e799145b8f32f1b109d284a0b888b3715c42131565c43d6b242309f8c0e86a279651221aa2e65dc63f871d754ef81a1a928257927742e87f5)
(br 127
(pk 7 17 0x530ac0c72a63f77fd47aa6838f9e9a1319d292633ca4b448a26daba7ac36493be5fb0d90960606c0e6bd271e277eae377bbea4e6bc7240ff4c59398ca4bb5409df33163d96845cd6ee885b6ef8b58443ba9d)
(pk 9 28 0x3747245cb8d355bad7718d2a4ab36926e7e10ee915aeab0401d146657177e60667f8e32ebac63480885bb9639a9d8992484efcb5197c5e29a0934c0c32e6ca67eeb07fba6562d73d71d0d41ad09d213f7798cbb9625365aca896100ab486e267950d2a33cdbdd3f46e1c31ed2101a455129b69866b24da1909048663965ce6a7419a6ee8c596ede2436314e9ca8777a547ea6e3a1a5a275285a1f3392e41db62d46d640a6e0112f10078c39d5dc9b15e267ac0c7b4236e59ae4bf680e7e5f82556bed73a569a0e0a4521a6e61436a262601eb5a46ff190d01136aa495bba26d965ff5437031710e554da89314ad0363a1c577aac9fb2cb62f26ce4213fcb83da14367e52e6acae9362e2aa750e9393baaf05fb14943a266e9f81b59a6dfe93a65e5c3f65a139dd73d404424db2e7e017dc8aebb155996dae970bdba55422e73574e5ef80e37c4d39fd0938b7d67ee59a4f9fe7493a26f577d0ead40dc64a0995f8f1ba84af0fe6c026ec89ba3325dae275751318e39ba2e10eee5bbec7bac55fa67)))
(br 162
(pk 7 19 0x3a9ef0b53d3b4175a6682d4dfb17efd5b535df03682429477a6b5e7dc6c4d7b178f7365a842f7c4b69b0b7d774d5ddf9d669d928fc6d56a26de1ec95d6c27a8097e4f6980f0d8453b30cdb761a10ee984aa1a6f08d9c2d152cd6c9a6da54982686bbc0eb388775973760844ecd3e6ea9fa5fe5b6db75df799af4ed364272e0101d0ace09c9)
(pk 9 31 0xbe9e4e96c7993d4b175acd849a6377bedc65a92e2bb08a11a4bf06fc52e491995e6fd25c6224f393564ca1d41acca9268912e0221db0374bbcc9d595d46c63c1dec074a12e5fcd840d8f37424ba4bbdb64a5ddd1ba5d4905a6f76c4ca2dbcc9d17e4a19c11e64ea46cecf13b424aff42208a7e5c920390cd2455d0108924dc49372935ee322cec0128b2fc79aaa76553708a7854858f2bd3445492d3fe314d59cf3a4aaf7c92422eb48bbdab249f5431e7df71885345fed9df9b1e60726a50375c9be850377866b38ae27e5d0d94a48e49564b612bcca507d5362ddd3f1975d0d3d64279dbefce1e65b309e6bee2bacb844cb04113f1a46e5a3497e2f1ec2d4324fce65275265d75bbd261a37c5cebf846d4a3da1ac25d9b35cd349c22b96cc30d3fe94a497395d69b1f9eca9ba86908a8df4aaf0f3c3676f)))))
(br 99
(br 189
(br 127
(pk 7 20 0x174b5a3aed842b7a97d8ac73104efd33cfd57ed34b26ab447f72eace2e7b9e71ba89268ee452990974c6dc8575691198d6762f182e9955e7a75c664baa256a42ad5277e98b1d0cd2f549e21c4dc8274bb2227dc9a1590b14f9c47cb02ef38f39fb2d8e6275f1c793a8cf4e9965bb48b05dde3e76576c2f398534c48664b396e222f93197e83)
(pk 9 33 0x433ceab0dc8bb596708dc8979e651b3dd6d2a93b4c67150111222c5909f2f882f8e5f9654ccbad05c96a4cf4e8be25b5a116cc5a65362a36cb51b8c10bf7b9e75b64825d92fabf1332bb1c6ee27a996fd251b29cd8252fd3673e2c71946c852e268f3e12de3c3585de56d367309d5a697b93a427e1cdde8b86f25e4d2ba5a89692d61d679742fd8c186b191f97b64277e75128dad56d19d9652315766cb2a6f77a8d68505062ae55d897938672eaa2a8564bb7234856f387f3d5d99e8a4e87ee79fb092eba59a8d9ee63ce5f82e473184255b39f960bb4754872e2ebf4c64bacc318f559e860251b1e863f82006af117c9a944a458cb8646db6aec19970d4f17462030e37226faab47d785f3d031c9b94259d258960203754770dc7e4b2d994c7dccbe27bc111663c189719cb8cfb3152eaa8bd04f3c6c87e32423b98dc6014e8d30f67))
(pk 9 28 0x4d1924b58b93a7be36592407f3a446ab6e504a588158ff3082e7925871c49cf22417313705c0b24fc4d22c32fd292ecfc93859731fe22445f69271e831ac37c282bb11cf6cb856de3ce08f84c326c9adbb8891bb1c9d1163774d3f419bda4cb2ce26b58cb08d6c44af3ac8b8149b9e6591683a38149d010cf31ef3a7a0a48bbc81d67116b6a0ea89a6b4963e1c5539ab6c9ad068737c6c56a11911bbcd20aab69bcddac539b1ce36f434d8776b27a1d8f17fc4b31bf097c308b8541e3948de5f63f8c9a71f9558aaa588c45f83116ab29826393c04436231c24f116835d82f8e5f8bb59c5d0941d1c378d9278a1e1a1a725e69d9bd0367b03804d2afc920153056cb89cd07fa434897c15c5fb8e3cccab58a7115dbc6fb52eece9b27a36973e6c5c18c897b52cecac2c7ae98bf43dae93cd6f546e190479af9acbb8ae2115aa0cbcf888b1773c869a62d690c7486c797af50ac45a6cc4d61d27b3c738e8696787009c63ce4a36b54184e4203c372ccb2fc2f9addabb17a4d5f97e4ebbf094b8877b388e4217fc67ea2a1e1ab215c5671cb9d65b8d83279f2e2eec75d096bab2f32cce3f746cf65d628ee875d90a6cf54e98c96f63))
(br 189
(br 93
(br 127
(pk 9 31 0xa211bbc99e837e52ac7928bc4eaced8161d965e7328422aba7e06c5f9971abf2da95c310af8177719215d2755f98c1494bedfbddea3ba4b6dc62fc3a03d0c7fc44a2f72859329d0acf3867145f9caf52788e830ea497c6f9710ccb8d85db562e8cabf6130f125395eae374cd06a355a1b13089f6b965559fd17cbb8e25274a4f304ba4f34c33de54192ab393afb2927c985534f39e3cc18aa282b961cf2fcb112665e5de4e8bf32d8b14958ed25f1ff556273268df3282728babe1111df67e0a992f32ce7242a91056ed22c971fae35e18f7e2792fd476e92d66a7537ccac967d42bfe90deeb2fd0a217eed8858966f7c79669e2dbca7446684e714eacbf4330ed74835d86575e711caa82f25d25779c53af551cffddb77497e87644db0ac1e397c045539bd549cdcb4c15885731dd89dd70ddeb6a61b2089f82239c789e2f18d58df16274ef2bc65aed986cd9703d4b3df4d9eb696ca5de9334acce32ad744c4713a2b54f7e920e2893aa9e62ee9347e64fd6da8e92e2b377875c72d)
(br 125
(pk 8 24 0x3c9e7d4c4175dfacb92cf2c7b2527293c4ea17b9f9972e90a5c5e2e8a4fe48bb1bc78df5a4df66335ed334985ad5f8af02744b091508bc81c4cfd732599e275a9f69e25fbe58848daa9350df2693919704877442e2eb1ccc84e1d27bddb78f32c6e03ca4cb1bbf547de421d195beb6fd41310da8153a7992dd1cae39717db83246c2a1597e90dfa886edb61d5593a5d01)
(br 119
(pk 8 22 0x189e7552ae5a115cb692cb8fc21a256a635d0fd97c517456b21145a3f28b01ae2c72097913cd8838a5d56a368192c0272213ce09ecfb8d6ad794973001db423f5d8cb2d01a2b8e4c6015e8564bbca6cb6b3de7ba5148fd97422d5af144d64df2f4722b93d366dc90fcdf114ea71251bc105a6ec437c263b720b6d6a86c765c7e6b2f4f29c6dd65ee29ef206730ad551b86c9771ab494024ff5)
(pk 9 28 0x28ccbc7a0989749b65991f90de5c39cdbacf39363d26e4cc4076475697d341f8014deb991e7e22f0543349969a94e6636d93a0bdccb401794d8be1a254bb4cbf000a06394bae632916b4cbf099b1d568726f742314b490fc5136d421b50672b0b3c9b08e5903a25669096d012da77fd32c7e5b6bb4c963b9cda492cb59a014a1a75cbd2e9cd66d4525b75cc9d60bcb622e6e3215273f71605e2139ff11cfc03675349e4c8565a190ac42921b5341315d0db8aca4c5e9bcb0e976361caa5252b716d805c6d76fc726bc6d6a4a291f8e7ff7d96c0d9970d2060240e4f9f56b4d81eafc930aef2914814b657e205210ff0fe4842f22f77acd2e3a753bcb492223cc0da64469b01b69f50b5961300d9fb1cdcf2c6015960ff29afc5717f9494deb822098ded4cbc275b4c9679d269b5ab10dd0cc62d1d0e53c39452ceec3982cbdb85a5996a55c6d22f4d9679700d5))))
(br 101
(pk 5 20 0x17b1198f225fb5dc8772bb4270890a75319cc5a81949939085c9663ad0b4b619a5d5ba1b)
(br 125
(pk 8 24 0x56b2fec1506632422e92eb9a447352b771a8dd66295bcd1fb8c01eb09756c97246e1c4b7daff69972cf519bd0084c9100c921e1b13ac5b342336c2ea3f7827d8132aaf1cf2735a0693293abf40d6e12ed6a39f95b54ba5b8b90db7ccbe332d56ec7ce83977e89365eab9473397b48da920602275046bd5cf59a633402b2bfd08d0db4c55eef3ef17483642e877182a1b0c80815977fbb58f639bd49ab4d7ba75a7f955c6fd08a0933c8da0922ccb17104e382feea31744e20969b8c0427504b2f6e63fd9ae868fd1febbe709d556e8765c1139574c72e93ae301b30b94ff175ba4b5a1)
(br 175
(pk 6 24 0x1ad976bb3c824c46624ea1b6d3e742c7bf5f7215a36758b8d7d37ebca4baa9a7ba35dad56068759)
(br 91
(pk 5 13 0x943341bdd27566d7b71280a1c5a628b80da5c4efeb8d1b)
(br 115
(pk 8 26 0xd7ef73ba6936d8c84584b7b6823f60146ccb007edca3ffd662fdefcdfee89fe7e173af2dba8d8365ba369a2dfacc49a5b9fab5ba836179ccb1e7b716d1a12d886c5d962d154396d65dee6209093b743a2f9fc89269659aa42ddba1ca55f9780682ecb8d884049665b5ec91b79c4b86c6d18e84271681b4892dca3955e259789784425486f7949d2e61f7652bbd6c17adbafd4bf12b1c1349c9)
(pk 9 30 0x2dc3cb6f5a86ccb1937a0346740cc4f74163bbcf3dbb4c7fba5b8b86ec369dbaad85466371802c4c9cc934b7c71f99ec7170ffb508f9a12742efb9699cdb72d3745621a131b3c03fa5bd9801f738adcc47e25ad759ba64c6f312a74b74b827172de0615d904b653ae3412c996c78fde62713a5abb4369fe228e6ddf726e81aeb0fd8e412c784e4b948cb3c5acb4ff4100d6a061585d2c0bb9929bb5a1590e2832dd1e602ad15c33c64df77e8cbfbb74b55f8f34eadc31014a1692e29ef66411775faa1c4a274ffbe7426fbf525ebae8d871014a71f74884e52ed2c39eca44df64eb30109dda81965f3abf293271f50c9c8ce631cae61c6ce58c9cabb09dea1425a52165d3a2296964145afd64f8e876b88433649d439f80da4566365939a68c46566ba8dd971f8bd8e3940d44bd4e55da1d1b214b8cb74a1cc47e034577b8aee95133193a736bb9bd4363684544948b714bf)))))))
(br 162
(pk 8 29 0x59b52b4d684a4b6b29a7b398ae1678de29ed07d45e35f0d38ce3eb4f01d0d89954269bd716a9a5f89beb17e46dac0e1a676ac2dbe21af5986809132131e9a2f3fee6f32abacd6e939d186e271ea7ef5a692e41f15a8dc13c73f52c4fdd2c908b619ae9b3582b2ee25ea3604d9759d07fa42860109c5add31923760acd13399bb24dd4f24acc1349cd926762d17e1dd0d3bd9409c917b585f833dd798dade197746b88a7563a18dd36ddf23ac46d4860b8471b1379690c156566bdd36dddbb7)
(pk 9 37 0x37c1dd46c02b5596eea3b8dfa5eb5c970e766d635abc5d415bb8d9c4f5ce65b6a25e44f868485627f1bd5ba37d977aead22f0ccd9c5b6716b57887636807eeec2ba6e114ce2cb2e5388e966ac5d650734f35ebaab3deb836b7fb8f73354e24b9e76da8ef2d75d45f243ce6ec2dd797bb5edf2e274a96e920e19379e75ab6d6e5e95e2a09b5cd78f375245589eaaa55c6c6e55b50bd33c657a486d496f1ae1a2f4c5345df9b76d968dedd71359670f1ce23ff76159b937db62295d9ee25a96eb85a3b92589d76bc9e711686dff67a896d9db8b39a264bb26dc3b496e884327681e01e9d179e72ef1e5dcef15aa21d908a856e6b8a5cc5de3b90ad921da293139eba374c8cbdaf1f700f65c8a3bbdd8b0cc9acf32b0bd50ec72b377fe821da5d75c525b64d6138e3dec777baad5add8638d56eaec8a9227c3012ed6aab7eb2e5cac93a3a41a49b90e9355622db6cf77e3904f55919d134ed6a4539dd9f292d245e49932d4b2337af68ddc2fd37d94652a5ab74da15c7106f6fd6ee1d716bb8cbd59b2e5ebcdc9be9d914cbabc9d5d6f7987991b86804b33cdcc6d7fc840364b792ec5b8de49a1bde70cbf)))))))))
(br 137
(br 127
(br 154
(br 165
(pk 8 25 0x8375beddeafcb63199dea3bd3b5d4425d9948d7aecb17f3c43d6553b1af4d0d8a717d118cdce97e4c22b60b83641abcf5d32077e9128f2734d09494ff649bb5852e7c519f7590fb8223eb4225cfbdda669faa07c884a59e67c332057b90cca456d3dbee482e7f30ebbad3cad51699edb605c2bb194193e43ae658cd3a50fe7bc24fd157e9d93c63d318f773bd28515fc2ffa048abab6df65735986edae5af5a3b2eccb78c66f28b5b4c5727465df138eb171969aed096ee7f3f)
(br 99
(pk 8 29 0x20f1ca32067fbe74e6f477cff6b327428d5db8ce30bd129cff0c4ea9e48fe4f5ef9aed8fbeaeaf3efc69ebd7538de57cd9eef75b2cca95aed8e73ac633a6901a15911bf54ede4188511a624942b7e82bbe8d3ce3fe7888e8aec57769dedf4a21708171ca777abd250ed451833f05cf7a2647f7dc98593a36d4146f79c2e52c4170569c2b468294f85df0bb3cd64e8eec60bc08c70c63fd191fbf3a582b0eea731f7c6544d62bb8cb192bd6d335bf4ff0898b4c9d79463220afee5f65abce17057f9c2c4f19a75c7cd0c5d96627f539deeb2d82322545b53d189177d8e1d41b0d39a4c5aca293ee437b85f7e7cf272ff22c32bfc170a8d05d89ade7f532c51170afd5d82f8e0b9fee73d4749d43408cf637b8742e8163b78fec7579021d419fc569c175132931b)
(pk 9 29 0x318b4cadb408c9293fc727a9bd0d08cefd01a03adabf7ab6ca261a4d390e2653b99ebe47763289436b8efc6326b8c58cb4637aa9e366b9bf4c627ea6275af0b4deed9d86f217ab18ffdddede6303aff211869de748a8eef8fd9677969e63b3c950722aa66f4d20a86be17d8f1ccbeb0b49d31abf052fb11cd4e073af2e762b8e30393c9589e71c772574e87ea1dd0e04c22a73758e684c3a643bb37d6228b6323bcb12f913cb44a1cb7da8c6878e21b1b0c085bd33195e77f72193aeb4681d4e4ad78c262a67ea53e64ea11294ee73d41cde3bebbf88455ac932357c74cec72af2e457ad906c665ebb8d75f2a2fe4eddc6bfec62a453ef04a730622d02db03bcbbcc6e62cc2a72a60a32fb797ba353b3380e3cf3b9277b58626b5f3992acd9fd638d294d8a3b8ce25d76d9e74949a04a4c66bdfd132712b2cb653351197a9af1dd3a872e6d312f7fb92cdfd691b6fcce51630b547be33f0a112bd81cd6d717)))
(br 112
(br 115
(pk 7 25 0x8d2185d8a6f35dcca9cc47ce2225e372616764d4edc8ca0445132d56d1b16d1306c3d629e52f02293b26f71348dd8a795674616e9e0625d46e63992e7fcf8333f972b644b32a25a34af25cc54740d3fcc46cbab4e62f52b69edf6d3)
(br 99
(pk 9 32 0x5ac989d7b8cb7a0cc9b1469fb8cb78fd4cd3e251b2ad1652ff5e47f8a2d77129ecaddfe33d6d756b8dd8e1d29b8c6c2af746cbb889927a60719e05c48ff7d7aff15e7467856ee49f3506b365c8f716b8dd8eab0e85e8ca319e08c46e2cb8aa90ced3731647e376bb2e833241d36fe444b29698cb892b5d88155e518956c91e988b1a69788642e8f34f7e69ebb144b518cc19abc1931f169e5cbc7bb1856ad59a27647f93113b27fd321db5e418dbf604d34998c19ef8e7ccc67700bbfb263df1af2d811a4e8893b34e3f190a7136998ca6684902fe69991f8eea75c7f8663647fab61b5c40fba3c31f7191fa9c2d92746ad12cea738117746d8e323f53d95ce1c6de7365d8e7f1ffb8e91b1947b5c0a7f3163b5d4e338433f3ab3a26680bc6c777ecfba363751a0c7e1d5595b045dd664594fea31b52c8f753d937c0aac0a3a41e15a8cb8e78935b579278b1a11f0c8d3f735064edbd030b8dd23568af4acbacc86e3327f15ee6820c99d04c7885e826f522c592622b32d8c66f0acb8ca46faf71d320c6de7)
(pk 9 27 0x1ed2e5effaff53b2e0a323db98667fd2cd3111ee8c2b8ab30d2f3c1146af69ad9222d1525d454e3191f02d78d8d32f39fd84b98952dc98159bada9191eb51dc02c56bb3d263ced749adaaf9da98c55311f6d103a7971f80566698048f08950b9df34ac85c67a229b09934e46a30a7a633c1f734cf3bece640e121fb8667babc654e69c8c89d1590ba4d3bad37f1638fd6637538b5035125ba546c544dae737d9a7260054d5e7f1f65e47a4daed33496e7662a9598d0f9a06b26916c2bfb15449d5ffee5315f3aab488c16d02a3f7a2530ab11bef3a44478b8f73cf478919d27ba6021fb1d8aefa05a64e8cb091455c464baca9cee2bd3b34f08af5323e7f814c75c20f4c2ed719c3234a3d823cf3b1a9ada3be9acc7f139a7849629c9a1b25398e744337d85d641c7be99881b6fd8504a58a4b468c5a526e303b5daf)))
(br 189
(br 70
(pk 8 29 0xcb41a08740457394b2c59755a446e1ca05ffc90233b14f9db6fd46e8bb459a277197b2a2c60ddcde71fc5bd33f204e69d3e6622dd18671b4dfaf56d8ce371fa4d5f8ee86ed46cc9a65a16b2c645c4b4e34d0a9cfec2f55abb47e1739466462132ec9fdead3510ba1b1dd1bd732cd31cc132ca902c49d35cfcd74246cc8c61984933921a715e947db7a73a21c96dd335f0c8c8d909864633bbd263246bce57bd49d5131015318d06e69fd236ba8a9d8e5789427498feaddeeb193145d1e019feb9d8d1ca7f972ef19caf211b99be22342afd6d3bd78bf144219a2db27a677af1b8cec5599e777952d90347e40da9c0e6d50c8cd3696b)
(pk 9 32 0x34e46027e2fe72bacc61d5124664c7dcb6a4e1b2dad271f2314985d4ef993a91a8d5fb6ed471f75118d3a33bcf69c50c9df50c83b6d4783bf1699ea9d5aa9d8aa6fd0e5a65a38e989d3af88b4d795f6a4785f5c918c8ebe202479af0c5a7f30d38e5579448b84bc50c748201a653a430cdab113a4785c677b8b7d67f8545b78a12fb59963c80b4e04edd761004c884e64a6b75f14ff32dfca30c7f17b210f93cc0bb522862d7b83afe2aeb512e73257a9c2e47c6c431f9a45c721e9297da659d61712afe7df37bb8c8adb21c8de42771277d4f5010867dee0ace5f338b1b6c036a48da6a743b696a532d0f9fabacfd8e2d4698dee377909d1e29a46f7053ce139230127d1e2fe99c6e748b0a4c634e984c9d6a73f38969dc6b409c613b1632cf51caf0366fd2ad44ab571afdbb93a9ac5da615ff40ac61675ace393bdc5ed365d26e3cb0ce19f029884e2a57bbdd60227e45cc4999009885d487e1718e37b45ab596d94b))
(pk 9 30 0x534080a269135e59fb3ddfcdff937ef3a9c8ad715e8992ce4e3ea40a74647bd1174a7929a913de608a6c62999c53930ac6c8d9119af0ba9dae841c9a2d04b64bee3394dfa65f5c5a010b8ee3ffaaca34674c4a53ef0c57c949689a35dfd60ca785c513dddf0d7f9b3a95b15123bb6c322e947f2d53b5dfa4ea366347853e5acb510d4c6f3915ddc55f829e34e4ecf8a691fb984294fea3dcef02b9ca7376318f4c49a77eac281036dfad5231705dd6728292e32e341b6ca642e262b54697a6f3f1a73e652748ab9d1a4a627b0fe1ada43f712a7c5c646e8f1eec6713bbd4f39fa7e3599339c648d8fc89d82a0db6ab193129fd54cb459949d95c59ed3635aaac14528162319ba319a62c5d847f640721d1251295e9e4ee04d7908ce468df4c431b1bef3a049fee215791b2d95112afd7661f9bf4c29d1098f89dea893719c4395d10aa36373cf4e18fbb5efe03bac54b48673698b4c643647f2cb1fa8549e7ba54321038b8d30aa76eb51b9dffc8c655da8eef575ac85f5ccf43326ba18eb2ac617919231478b138be6958aee91a5190dc5c5a29c98c69d0dfbc17eb18e368f3bcb344527b39956be9ed))))
(br 115
(br 151
(br 117
(pk 7 31 0x26828b8056aab40a9c92e61f7151a3b5ce84ba4849925c5b5f63937aecb8160c531a2a0bbf5c43e93638a81b0089cd2269961a190534a1ac765d1bde6bf58c7d775f91f7475aae74982f4eab6ee5113a0c5beb497125cd25f9f)
(pk 9 32 0x10d31cdd9619074c53ce073a151bacc62a62c9a44d7ef2f91a5e17a35a61ba171732920c2e152d09d45d70d28ee20d96fc8f3cdf7c2ac67cf7caf6906f0d6f1d673292da050e8d2bc79d0f94d9bd341bb2c668fa85439a3547e55f8855e6f4be06c73ef3c9534934f2b7df3f50d9b05dbc4dd333e58b5c4a44274ad757a94874c6c59955600c0ba51d8291a972ac1b228977185ff29a4cb4d65d5aed3dd913526ef2da369d245f064cecb7100f4bbcf6868aa06a31c602311bd8f7da1eeac27519bfeb25c446d4250867cb881e9434556c49c4de50351b1d654864bc422f63c91bf197655fa8fd2c7054eca50d9b31e4997d6a340c55bd248cb33d90ce8566497b28b5270b82b14ab86a7f9bd73204729bb1ccfcb3cf17782abc7797e1a4b874b6579486e545e0d88564e575d38f8de5137d5a96c3af577e8e7dc25bbb1ce51755814dc3781109914728fbf408da2ebfd7394b2eb52f9ca830eaad0e326fed0743dfaaeac7514d0f5972967aae9c270b3f5332463435a42bf15aeadf59ea7a3b2e8edd65f09ce5659bc3a323e07d0a0596a719e273415c5f6af29d2e25d021f65a6ccaab1bb2e95bbdf60a5f75d99f))
(br 155
(pk 9 31 0xa967ecc2841f3279c8a7d9e74acb37a529fe01b3cf3ed289914e6db4b7fda6b6a1b30a5b26257a93b4c79e7c5406ce56b979d23284718984c22325c0dd9ef196947a7dd9964294f938c97445abaddeb3513e5be2445e936981b0f5e1d7948952d450eec8bbacdde1979cb214e71a0af14f9a864ee591569f65aeae3642b639ca9639d151234d2eda8377806ca566e9f29fedb69aee4f208ccbc732e8bbd39876349f423892e4aec76da0c291477fdef9ae38f0f11dc142f2304b65c544df22b4d6d6d8ee9691ba56b0c351a47dbcf63f083b3b341b5c8a6f25cc5c545ee7d1374a8c32f3b6ce649c0cdf0cf7c1317ada8d1ece24d56d3ceff9cdd2694a3de9879da632a35b45e963e254209c9f4b230ca44d3f724efbacb26f056cf92d8bca4e63e86cdf0e9e604fb351be73621ada8cbb2eb1705671b7cf82eefadab2630c623538c5d14b2cb55a1d8eafdaeb9d845e172fa5ebbcdf4337a7cc4f694a3fa46a89ed5faacd2611f6ba0d8e623537dfbeb0d)
(br 167
(br 134
(pk 8 27 0x1e5f66a6ba6a5738594fd2198874e3e2f56b2d641f8f8ac3f17914b62974a5b2d6422b356f185b08acd8bf61fffdd2d365acf7c1586bf7460ffd43d51b9d2287d44335996c72e95782b03b798c52a317968f55c9143e631696ced3508a8b9d378e4a825ed4ff4b74aca1b31b4c3e0779c911799dd621df92565b99da53265a894efae45472163ba10ca182b085629fd4af250b15697444b6e4f38967e9fbe7df09408ca2c2232cb4b5156a8cf396dd67302b4befd931cf82e42c657b1aacdd65b3f7cc0b0a2e4bdcd62d859723)
(br 188
(pk 8 24 0x1bfc7510a99a3713595fa8ec37f7d28850ac6ede6fde717eac6fe923bff8f38f5f99ab10e53e2214ccd648be6f318dab30c63df07292146a3e02a6c8c48d34b56f22744a2774246faf8116fab23b86bcbbe67d9e69d25235136443ea308a6d26162585ccd7fc6d5d7b3c85a65293599334d5d22683fbe9e749b3dd32b77925dabaf519beffba5a69b2177ccb4d85924bcef5236ebb9df058bddbe43d69cef563db790edea1f0a373207c28153522ef47679c6a849959636eee0f8566f568c7de8dc5eb2b312e9dde05c35d219924d2d)
(br 179
(pk 8 21 0x4d058ca675b60a9f2c498c51fe7e432829df8ce3b216ac9be3e3cd90593ec71f37cc7df32ccbfb310b1277e90eeb2efab00a05e5a6844c62de687cde3f476e9ddcf2cb638ee6f97dde86cc6357a92ab53fd618fbe0b9b164f7e53ecf051a8eee3fd0ce866b5fb2404c29941162ef55a18173eeb629653e9451c7d65ea0bef83fb64ffe8ac32997cd1dfddc2a6bfe921f1bb1d5723)
(pk 9 32 0xd4c6caffba4df794948c51d35db099f7fdd286ad5d66fbe63577ca277e7c6a14c65191ad8b2770b102b63e204eb91bd59e62c7c14eeef877e37ec30d4dcc432875da05cad75e91c2415df3f0bd96624d1d437d9e79c0684ee75d263656d87dfa918647e6317b6cc56cf98564def8dc15457a1945f0b659886f0dfac5b8e126348d44b3df051f9b4ef9e42968c66fa7fb7b1ca71b9956523ab2cb9bbb9df0973f645a86259f9fabd03b143fad292cd118b187e6a4f8d5bc32b7b7c9f7aacd393e3395e5c9bd24bc9b4ff1c9b40ce57845d34e3f0567aca18e67f9dc3219e351494340a5a6277e18fc86df1f3ac1f2f1b4a536ad28b7ace9da76d951c7e79df34adb6f2afcdf0f94753e79898c3bc328d59bced5131fe87736dbcd4a26f1fa18e46e350563e4a5786a6742bd9470f934dfddcef8ad6549fd1bb159667ffdd2768e88b0d1eb1db2c3ae697aeb678e78c044cfb2b3dd7eaef8e69c0b0c430a3e75b10178c0dbf496f25a53b19be79cde77c1686a49bea731a217dbd3e6a734150c65a251f3dbb8163b1f989f6df1bfd679d377e57))))
(br 179
(br 103
(pk 7 21 0x72b2d0d74ada5f569bf2f34dc485bbcd265fd964655a913ce92737c59cbf52698f91889fb216ef2d8c55e353f759d231cb9b1978465e9997f7ea454da45da92efdce3f7cada5e8ee728f2cf9ed371334dbca3829e4fcdf44ef02fed095a1cbd87ac777d245e9f468f61723)
(br 87
(pk 8 19 0xef2d4fddb6aef8d4cb62b6ba5dad3e21bf96625a31d2771bf396605a107b84c4ebc534c1c15a2817b677b8f49a67e0579d0e3ea23ce710fe118ed64643584af62dc6fce98908b2bd35df19ddaad5b472d2722fa9842d0b4f9b684afeda31b5713221a3e62ab32b1c023eff12342d6a71ed88985bf2829155ac5a45d6640f85e107c2a1653d2194d1958b5d59eb576b1d56a3b8b2e1f02cccfd90fc5e56f781c84df5ab6cf69ffd)
(pk 9 28 0xef82d1a6f83efb269c837ed42d254ee3e3269a616a75198d678503779a6540e1eb274e1f9f26facd305fd9b75a02d496d8a9b3900b7947c134dacdd6ef19c728684210b07e6c335996dd6ef23350db8919ec971ffdf13626c7f273f6afb37d0319c81a6d0b8d65a6d9d695b4a71aadaffbbe397e86adf46ace8a7b57a984d55fbbee345015cfda96aeb4da142340dd332294733a1b1ddeaefa9d8ab69366a61e31ca35fbde90d20e6cd2a3a9df6b9d1a636dbbee3a23ee53486c5c4571f9363fafd7393e0b32315b18c4cb521ac4e40ade055699c053cf6a22b7b198a6ffb3d9d29d16c816843185a7d49d4e5a991bcce65d90cb8b11f2c924ce982b0c85865bec502e9dd335183ef39c428d26a1ac33ec3b9ab783e7e4937aca29c46354d7ea8edbd8c620ce562edbb4849a710a44cc9c55e49da89a0a3b8569f431965249f8934dbc6d7b77dc723)))
(br 95
(pk 8 31 0x18e7b48849d08dd232a31bf5dc5f25e5de089cae9ef87731e4e285f026724c0c0e1e76959ada633d8c65ec54b0ed77dc58a046cb57a5cfad4c4ed69b2b340ce57974b094cd06cb77bbe3bbd9d32ff3bbd1e7fe624b6da0da69d4f6efc5039e526da319893ca4969d66299dbe25c3afcef5162c99cde52cb69bbe845c93fde86eb869a68698ba53fd36927b6f44374c57fdbbcf6626a126c99d8a77ccbfe3db48ce948446aef74a1aeb067b2c566071ed0a19e7a7)
(br 87
(pk 7 20 0xf6b94bcb8dec98e5a63d84c2c67598a7a44ec2dca2f94b15656633bbe49a12a1ac347290bce5b759972f28ddf0575b1fbc0b758deb2ec28493529ee4cb97966eff796889858d3cbd95998bd229070bd6dd659ef18b94c816eb292d9ed3126232177ab5039df3559bbd0d9f)
(pk 9 26 0xb37f36cb96dd679d22ef09c0ec71b4a4e543318214b77d234ecdf9b6da1a481d5f88486c4af04c2ce3218febf1688672cb8261605d9a05b7a0aeda058385b168269177a4ce50d6f6db480d9a8d27fdbcc4a2cdf1b4de82607190d76f1457a4d3e79ddf4f6a65c6d08a12f87bf65acdada9177937262f02dca17216c4db57e2d5b0677598abf692ba463521a920b37a390b12dea79f136d38bde9444b0b02f2ec8165c96d972977e987218b7abf69593b74c5a3503a290d04ec75995f245486e5baf88c4187e5279da61b2d49dde311de9c1d22fd98cc7e2491f95ee2b61fcd90fa4831de1a5a852163f9340c3af5b53649992b98714178da0e5080ee4d972bcfb350b0964bf1a730c34133b56ced9b0afe38ae931cbd936a2b29d26c86ba676876d99f63bbcbe79e9da6e952737c327733892df10c34933eddc6728b59616f5196c2b2fbd57565c6a67318b2678682b34f4a06699528b067ed434c4acd7e37da68196dd291598aa8e4926466997867a7290143705e23234c567eb9172850669e12cd351084c2c215c867b301696af69866cb826a3149abbcb60d81ea93959ecb41b0ba46a5f77839da0a32a77da8d3a98c5e3f592149c5db7b)))))))
(br 151
(br 117
(pk 7 17 0x7f8117c7ca7e37912808be9e7fca894e79629e1a6b5cb343626afa26a339779490d9f1fc289d0ad2e29ddf5100a544c6e1bc3792cd1f07c949f4d64e7ceffba50928f9c52896e48774fe393e26af84d6516c2a7c0b96ab74a08ca5518ce9349d717)
(br 103
(pk 8 26 0x3a486857cfd3ba479c0432d3bf86ee529e890d4fb78de14e9911a68fc71d08fe26f40a0c9014e328b51489cc5536cf639c43f6caefb2cefc310ffde502f521f4c75d6d74d2489f3a5ff010053ec7057ce870279d77687a65f1399cbdf12ecf41baddb72afdfaf573789956a1bd593a9582bb45f3282c34d3439fe4099f3bf448153425d06071c9fa77f1b9277c6de7100d26b7d1b203664c7279355af7228b7a6868ee862143486bbf479f28cd945b9134379f8113e9b4e4fc917)
(pk 8 27 0x1bc9d8f945845963213bd58ea2a70a3d3daaf008be827299414976ee5161100b1d96fd53d94f94e5e9cdf35b55ad3134eed70f8dc9f53ba53a431390d8c02fe07c97ed5584ef52998cca0a0fc08bd8e329fc58a3e35703e53b2c9bbafb4cafd08a754362d5382ad4dec7658ca1806cd1566e653f4c7960a79e249faad50c63432745aed4ec3e6f00d910f4d5e32a7e318d1e4eca689be6b306ff16344caf5582995fab5f229b78c91ec753a7c560decc42219f69a0816ccd3138beaf1f0e853b3126116094ad3b3eb2de18c22af5690b4dcc6f07ecd11fc4e8fc31cdee53b68bb2129927e5d2736307ec9c71d5bd6418ff26b5424572dbf5aea28f2cd3c341ce76c54d69a26e300996c6ad0decd17)))
(br 155
(br 140
(pk 8 32 0x613527c1c676f5b46f428709edfc63b90f4ddf7a83e2b37d4700ee617a7a74e2fe1cdbc7732b1da6c28a22fcc63fd13eb44e8c5cdfadf8cead1ddee1f2bcde39a790c09f37ee582b8d4c58ecb3ac9d7f56a6278f91bd5b230df355151dae91b1da68f1ae87430771bf4d23391e919e73adbf6c7e9e751073f87deedfbc908b944814f37bbe1f21436dd902c0bfbfe95ad576c283439e71c8163ed8a8e68c462f65a4bd559f6af1fd89479d46a9f37c722f8b4cc06e5d93dd8996af2f58e77f0baf8bf419f67be592aad5ceb30f5061d63b082eb9de7279af1c9bedb03bf8fe6b0cf716bc7caad09c4f762a677dde35d718bdcaf1bff6ef5b5bc17deddf43adaf55a85cff84deef59995d6fb65c8cd747a5)
(br 112
(br 81
(pk 8 26 0x8cd43b712ffbd5757d82d9559455e153f6387f064fb7a4647a5076e72e73237ac93f235687c642253842710240f14a77f04a0c899f8b313a3881350a1fa987e8f0fdbd173854d62611519edf35914c953d5794a7682599f86274c8af29bca6f37e99a737ccdee25ff51a082bd4afad3be843ec457b7efb424221fb11921171c49741a442edb48c8f0b73d325dac9f8ff0e4fb88de53788f9d46fe7af3a501d7f4f5e2f3d85d64de953f030c60c7e4509c8f48d842e1f59849a74cc693)
(pk 9 33 0x13e7f511fb8875e6f37a59d5b09734d8a52ce86a5488d66bbe0d8fe9f7e8ee6f818de2e9fe86ca4295b4394c9502e745b917fc2249d98eee9070af9f29acd4362eee7522e97fd469fe81b4daf1ed2c7f711f18db44a2ae937a11294363ba7f96d6d03c69a669cf87e08964a266cfada44b552170fa7fada86dc6d39d85be27fd4d7f8cfd8af228c9bc3e62cc5a7aaf5fe17259bc57bec9d25c652206a34d46f9f77da61897311e7f715a8268d0bb1855275a2ad1ee21f77caf79c7ad6866530b95e5e77c3fa59f4217944fd0dbd49eb8b8d9e7cae74af41519495a073793adfadc93817ada53dc250e250ccaacc19c99cc3e63b235d2b1d0edb3fbedc56d3caad0fa4c8f1f84e634ff43615e954e4605ca83de29d8ca269feb69e715f64df8566f914c6536f01b3fa12ce4c3ed369))
(pk 9 36 0x4f0d7ad1a82422f4ea7c813ce3bbf54504cadb23d9ef55ab5c1dcb48ccb32b3610b82e624b879fcf1b259ef0758446686645475191a134325cc22bf1b24fa136e1d232cb0e385be272a56ef197aa8e8343a09bec2c52c797bbbd8908977cefd2bc6a9f6b91e7f4e988ccb17d013f30272d96ba88ee4b2987a2ecbfc31d7e7f4626ab314d3a9101b3e720b132274e417c08d72720a3d23056c755988b967bffe94812c39d8bbd261d0b9a4af4198c8adb29908ee6fb4c3e73290a2776481204a3f104d0dcd396cad4777e9e52e21f78137da61d50256af57cd47418ee43db7ebec2e7941a7a72b3de70addfd240bbe17392ccc86432c4d4e91c5f95ea22fa50ec3645e158eefd191abbcdb4b226c7f9d34659b119c4e72ca2de0a23b816d9bef57e82988c64f9cfe9d20487df5137d66f53ce6f0519531b61ef138febd4649d479c64694c9c7c023e2478754091927526a38287d6a5279e7f8c7e07)))
(br 159
(br 103
(pk 8 23 0x31189cabd1a62fa7aa34162e24fce775ce07f9a2669ed862f39ca3cef64b86e1de227efa1fd7e91b1c778651990b04b9f27b17ea74d30efffef83afd372e24e51d416797c55bf7b81d02e21bbf93d670c4f2bd3aefb6d23538efd21767ff987a0738a7686f387fe26e0cbf6ee1cbb4e85e55bcfaec5f64feee3bb1e487e62fb41d371e762a74921bf93dbb8febd18ebb1c9f1ca9619e927b1cff56191f8e53704daeca748b7df958649e073156e4e40b6c542ce976c8c5c4315e86ad46bbda68143bf93d8b771ddb6328ba9d8f0d)
(pk 9 31 0xaf05a0ee27f866f4d78eea77ebe6b6b6dee3938a497cc6039332d9caefd31be656603a781693df0b61a7489c0fb1d8becd435eaf18bf8a34f9fe3fb7a2d93c3e0e4ee349df123902cee9d01f14faf0fcbfc1f4ff5ac362c707598c47ec7598fe934ec96ee0f60e877bb14b88d7f6996d04bd4ee331d7fad5bb84e5353b8cc6963ddd8ae634ad6ad74146a0c963f17bca1d884e3bb8d4ffa4ec5eaf0c7b5fb46188c7a68317734fec332fbac773772d8ee960e5785fc6a309d078893f31ddee13a8dc68695f8a1fd897d0d7e94d8a08abd67bf02cafd8fbe0392cc90d038ded1a7cf8368fc5e920b10d7b539fc876b3e59d29de527fcb7716b1c1dbf64e72bdc9e2e38e9a9c7e05da96ad3df89df205b485c6264f769f1bf4258167ed3197ea1b3e35c1fc93ed249efc2721a2fdadb21b3fd66bfe2d24c4983a374c2e2d7dbde49ec9ffd257ada4fad))
(br 167
(br 157
(pk 0 0 0x0)
(br 103
(br 136
(pk 8 31 0x89fdfdb7af774b7d476825f7d79ee39a9cd58c321aca44f77278c645e5d6ad029f863846a9621afe3ffd7b7c354338ecb94434d92daefb9205869797a3e6968a3fd1872c332434250835861f9eae50cc99f51897d6db27f7c4b611bb164935278967e86c8c4fd9a2518fe349fc153e6af5860aeded90569ff23e72274744627f732f47b4221afea7918fea2071948d475a51db4d)
(br 164
(pk 8 25 0x13e142d96516db42437c2476d7bc97c9f01276b281514059f4377c0254ec5a689e95ce60756b276f0de158b350eefd37d4e2f815fdbd8b77de4e49f37be53b688b63796d1dbf2efc5dc024f95df5597f4c0177f0dfc0a7f4926d96d84d7f0ad255adec71be890c6f0b561fc2b3d0937c3a03dbba9d8f0d2cfcc7f327fbcb00bf3dfe98bf8bdf47b3ee3bff86502d3fa7642ba8b37ff5e69ed9a4a3c247f42f2351ca8c129c153644cbca2dec9cb3df211ec75324760b2320b1)
(pk 9 24 0x7f13ec58de89fe3efd922b7235378de86fe0ae396e417f5e5435c29d966885f213fe720b51bbdf6df6eee6bad96ad4fa68c835861a98b1c6e450ac0e32e16f2753f2193cc8bd44873b02b3f9bce40eed491febab5666c1472b89f57482c966bd8a516a71bb2c6bda454be6a6ba283d3bdcbdf17ab469a23890b9ded86a32fbee25ea7eb976c72cf93e5727e887efe197eb7cc725cd944df9d8e519153926c16b7c8144f054d1c8aa0a7df3919246f86ba56ac76138d94a2db6050b2567e0fe7fc8db65849c672d5817162cd593d6fac54358edb0afd48a6fbe593fa7c15c7967786edf444245737f68b7df3f42a49e40ad372e29e5a75a9b3d72cf2841664861964e8616074f2564ad0cbd6db166f5b256be4770d3ca56154428f92f5ff898ee654328b48ba5a65781e05c73ec4f0bbb8adfb28bef2cdab0a686586ab6eec765bcbe723cf)))
(pk 8 25 0x2a813fc34ecaf793157cf38f3d99b9518df24debf45e1f1bd354e35059fdea6e5e64c84da9267e67bd4c94e7f1f02dfa813f5340b7fb225acc220b434a8ab768dd0ddf7f8df3d78fd043ef38de514d6f457ef9a687cd26f05a1af28359359c93bd5a734d8dcf382cbccf33dfaf276b7a963777de7a04c4be6f47afebca67f5a69da6f1fd39ea67a6da8870d9b0230324bfde42c5f394dea482d6654345c357eb27f1f1799d064963586794b3b259bf8c63e30f6c93855ca0f858bf4c1ddf0ee7ba8caf55bedae0a82efa7f97c3f0c1f039902c3f647583f90cddeb362bf4de79d0bad4e32b3228675bd44d3b2f46a37d105a69ea2b1b8f3b3f1603a9c07a279c646e5fe8b6479febcc5a30e78d232131bbe1f4f)))
(pk 0 0 0x0)))))))
(br 145
(br 127
(br 99
(br 164
(pk 9 28 0x15714eaa2dd7904705e315dde9cc43ba6e49111d2de47af1cc4e1d1563d7e17e94eaa594b5f15725bc2997f7d2facf75acdf3054d0ee29d99fe2ab4f125135185c54dbb23109c4c5f6b8c4711ffba427ed5495dd9269f744957bd10d1629d6719b9ef8cba5a0d87b44b92a25ba4d7dcb17dc066d92236e96696035448b69b6700694c43dac9d7765676f14544fb91308e7e32a9db243350fdc88c239b436d3857f2e76c97459a6676aab49c69a55ef58b1a7bc8c535927fe2bee5672cee89723315ba4bd126a8ceec627a22a5b151a09cd9396df6e3598dd9e3bfda6219d570bf46e48d932615f0e863b277dda770a08e14c72304786c564e1d522429a7e9f3ace034c6a3c42bb0aecb3b985e9dea9b97e9dfb25559e31b940917b8a18d33638d3890a194dc65f350fdef90dfd8749a9121b4c697d234ff40c91a998cfb3524face6dd3f6ce33d0e4e71f1a241b6dadeba314098d7dd96ee76d12d8ceaec642762bbe3f604d5964673c626e6524c74abc4691664cc64b8c4c8646ae91d939df2ed9cc51a66fb64fba349c56d9388ebe2c80fdf88e5b7eaaa537423c9f1a3c3f7be6eb1d92ad3a46494d379266b1b)
(br 178
(pk 8 24 0x1ae25aea24c559c0352e7f9bd4488c89bbea323cb69131252fbdf9d31bee44ed8ec8724b918de91fa9fd1b3be25e1ae77128d3bec44b25cbb628d630aa101ce6463b3897f7c5b2eefa187407a884ebb79257e9af61b24692e32edd737e769f5fae67d46bc073993529e36317f0bbae33a1398ddf4167a8b8c3a32ab4798b2cf1a0c7de2d5afaf152da34b28f0cfda317f23714875cbba246d590cfe271fc754e7f54a7432e91c64f0daac31d137a39c31a39ec922471bf7e190462adff2eef3133eec4b98c31be363196c965986a2634e5da1a8e148c42623ff7a512c8249e9a91e239c7675ddd)
(br 108
(pk 8 22 0x2ce0cd9cc6ba110e97c9724c86a8c691a19bd5784632eeb9aec29a25dccc249ada449a1d922149a3deab377cfda7379eb234b086aeb83af78ad9329c0c6fea9757c215fc9cb392c189ad7908b277bbd67a53ae764ec2629a77b9896936fe487e08e15b46e0caa37b19448f76a8937d924c84c9675ddeae712c74edb39cc1fc9a6927248b0efbd5c7bf4b08f76a58cea7b2c537e322ba99bfc9c592e875ce9a2c221ebe66296592fb38c6a717f8dbca74d46c5314e4d3d08b9dd727a29a5a068db7ed7427bc8cf7314959dfdb9)
(pk 9 29 0x48d4e43dd1f8ca8c17d84c68cd51a5325ae86908a0653558dcc47ebe372dd7bcff2fa7bc34248cbade2d90fdfb462a3eda1f86ff73110ae8fcf5695994d7d6d7f18c9ffe5671f8ee63ae7a895bf9cdc64b5db79754e053b807d1bc8bec5dab6b1ce2f9f8ca69ba2390c6c25f9a939239a5f4b8b6d6bdd1a8f1bd5b3f4c96dc523fcb3424a5e97d24d4d468db8d854f545b77dc60a5ff6716d4fba370fe4a466ec9052bbd4777bacee37cc8f1771bb5d8c95aadcd53d124dbaab46b68b34ef23f0548c0b8b028ea86ba3f6cea75937a64636ec6c1fabdae5dc50c9aec69a31dce430cf2349acf84b2a771b275da26d726ace5d4230cbdd67098dbc5b591bf0828fe7e4787fe47435dfd05dec9ca5c6139f9abb997ba1a9ca78d98cc9e460eb78633ba5a111ec2d73ddbd2325a9d1b239ea4d1bc96f56eb28eefd77c2385074fd64dd2ea3c48d0d385393a5c6f8d91b1fd55fcf))))
(br 155
(br 159
(pk 7 17 0x389fd1593be54bee91054f7e59d3c7181aa19ef0ceb8644f2f1fa192edd5d087067ee6bfea30eb88ba5eaf2cf59de9375a0aecbe86aa2bc4e6a1c60d5e814a3da4a091c62cd4dd4a4f29956d2f517e5663491a515ae5dae98b40b28adbb59cab1)
(br 117
(pk 8 24 0x10caf5d5bf5daccb633ace95884292b3cb38c4dff2492a435f2580d33d742eea80d59dbe42277ccfc2ea5c45b3d5fa8e2be4acf6a38a19f92f18e2c6e76dbbec211574e2df2d8861dbd4bb67a0b8cb38550f16bf7cd73f2ce03c7ec2d7991a5c629c13ad3c6294578aca2dd42de3797c57bcaea4c3f2eaaa19150a446f62116d7bbe3a3787b6f5d314977c454ba4c8e36d0a8c87ba315f398852884c62677ccecf498952d66256f12e2fc37592ad415824a2de0466f92d2691e31091c89a4d0648c484c984e6420ea0a7aec7b4a11eccb5e24c3c6512428a19cf379c40d5d81)
(br 119
(pk 6 26 0x6332aad859ec58297c7e40aec89f71af5e9cd45129c8d24adf3d4567937d5f81a71ef97398ddf2da45655585672bca447e32cede97469216fa2a72053c96db)
(br 177
(pk 8 28 0x77cffd688e948371a56c2f2726501abb5a8aacbacf295744bdf6b8ce06c83a71a6aa1b57e844b248171d9c9228ec8858789896484d7f5833f17318c949906ce2187020a15167e3215e889229ffb8714bc65d6f1c7021105606a8bd6711c7b6f39bbc850459fbef721229be6f2bc732a62f0a5677f3ffe0a2d564e60a53df62251dd6a732fbbc5e4b90954aacada3da292623f7d74b2ef85ec4efd5f2489e514b62a7e18955553a362eeb69ed029116dcc4708bec7382489782c953)
(pk 9 30 0xc95ea957a46f52e49876899afe4a9c7738cae263022495dbc6f492ee5ce3a71a04d76f5e94e6f7e8cad414cad7451c6aac97252252af1df96d9e958cace4ffc243ab469850225b14acba5932593b9448775777a854650ca51aef53a4a571b21b8a757351b0ea9eada403c95de93dfa5d3731338bbd938a8cb9823aea1874c51453df9031af562420ed9caa9e59fd2ceb651eeaddc62ba159158566e68df78b9addd06865f0ee799f2b218ca368d17c5fc494f9eacaff220c932aa15301b8d64e55b39bee33ec8e2e9dc5d327e5630252142c481feab53612361d617d88e8d39897c69c0ff1d42217e9c16cca46455a711d6d5aacace621d5b6ba6d8cc16500f194367bceb8c671695ab3dfa435a9abb81e01ffb652b22aacdbc21a58aab3c9584af6f8d3c6797ce67a9f739ad72eddf7ca70c414b682a62599d5a4a5793cc28d7db9a825b2bcca0aba522399e2f32c9c6925a107415fa4546c13e7d9c6286dbf712ddf7c46fbef755e321a5ceffaba4de723f)))))
(br 91
(br 117
(pk 8 24 0x3efb7097ce64aeb4115e97e23b8cee742bc748473afe2bd2e5b9a5be532f7f386f0ec6f9f8bbbbeba2be7567a761fd1083453d5b8ab0a119cbf0230dbeb8c3df32b5d9ef71fbd544c865ff2d17c27478c2e6f4cc7f3989c13da91e3bbf28ba73515a91f6d3bc96af14eb9ff76b9aef4d0fc34efdc5da57ac33bbce681a31dbbf25a7a53264992e8117d11b74a504729e9cd8619d62bcfd043fcd7797b0ee2ad7421bf4b2aa3494149a9b10873c42f21ea8c572dd2cb6dff1289760865af3f98a82771af792e906dd85bf2d28dc4b6f29167a91ed8a972dc5d6e6047da1530de96b98bae32f5fae256aa361408e5ea79b73f9cd3b4cd4ea912d8b53c4f58a76325f5d2b349b7e7b2592eed5b8e7025b2979298566993672ce138750cfe4795f1b)
(br 159
(pk 7 30 0xde844a6317580f4365371faf0ba3a5d9d4a8456d40b8d6e3abbe769b856ca369e4b7bb741da249e2c39529da35463138e2c22312d18c094a8a34bc57d585b5392759914fbd0431155dbbe377b973a5c5e57efd46ab718ca5)
(br 177
(pk 8 26 0x53873464d3114d67219c8893f75a44bd3cad8af2d0999c6ce7335e645d19758a66e8773926299d60ed8cf9c9e96d5a93e2442bd31813cb89e75c7257a19880ee0d8431e2c34e6f9d65a81ef85e48ace77cb4af2da9bacd79dcb2eb4995e2f5f0dcd31a5394c97594998cc473526fd6cad99486649e60b09d62f6217ee934be037bf374ce2a3afc94a1109d65b412c28299adfe28c697135222aebe32bc527337ddf26a4caf61316296881430c42b25af18cedfa34517673f0aee3693272056d4c796257a538c1524576fa9595edd4328b25d56b9d84c6154d7f0d2d796d033f92bbcaf15e8c29431bf7)
(pk 9 25 0x5a328117cdd647d9bb11926b37fcaab5047b15ef2da7a12ec8ce9377a25abcc2c49ea78939d5ff2bd5a5417a590a0beece4f4424fc9d04895deb62eac90910cbfc6dc7efd06cb7c2712fb18a6036c4b4dd7ce4ea3f3498cc8a2c7a2ecc3169f3eaee3e792713cc484a601194ca9f84f9d5ce8458577670acc683599677599d7f27346f7cef82aefa9d98d95e2f2fa933d96d037da7a31ef536e9cc9504f24b39a146ace5b6b5c48b5e6acdfb6e77fd51b3912ddea314cbdde9af40ca51a7956edd41759e529cc1afb3df4233a37ee211577c9a5d8e9955a0efb8b556e20eaf7b712273be4772d8bd66dca6cf1fd9cb3967e31a2992f3b0bbb1b5ce69cd4b8e62ff9115d797a3f17e34b3adcd286ddf1549b5dba4f2d05e8d2d792faebc548565ae6704463ebfaf0abc9c9c67616afa27a9b10c454b708c5f6821121a77f))))
(br 179
(br 59
(pk 7 28 0x1a4f6ade2325d79389fed79b6e5b4762234f2913e1887a487c44d29efb2e25cf0674f28b62ae884be4643691df09df73174b4b7568c9cde52e1ad9c49f27ea72dc9e933db12da79c2b9c83628dd10c59ea364e9567278bc551e59c9e19d19a81a767b39a36238b4bd3c93c96b5254ee36dd9249ec856767acd644a23a4a8a4dd252ef59d1e46f6c2f2d8d)
(br 43
(pk 8 28 0x2d8aa454ce62398b15d67b292ebe08bb8b2ec48bc4d4212c2391837fbff9fb673a4bb1a13454d2a68dace42fe630ba4d312a7f7116b9d7fd04e62f4edd68d1ee462bd297718c7e4792ac8a6badb3ff1827c8fcdb82eea64a7f16717d13ffe731498a6471ec5f2331c938842d257adca9298b3d85e4d4624a2f21168023b7fb14ca85a5eb310c185e8f0a64ecfe4e22d3fb15648cd7311c5dcf5388367e153ada9111cc3272320e37df05ae67159168970926c45ea62c97bad04b2af0b58b14a667f399d66a83f229a09ec5e4f9182bd2929db18a649732bc9a4f759ff2ac9d1b1798adece57)
(pk 9 29 0x21efb7ea63f37b146e819e544c8a57bd45f26a7adc29e149add264605a86d2323f48d4fbd18d2677fca1add9f7399e918fd6ee74574ea912db8ba5ea2f415949257b13d25bf2b6dd1e21a8ca5c4dca0a78bdde4ac4e234a9b6c849a922d48d261991c7d98ca54c97714ea626e48f7ea4a7a1c54d47f695de2f10e4e5abcbf5739a5676c5a1a503532aeb3caba2bc578a9dfeb17bbcf65d7fd3d5696fc9e63dca4ab124130d891531513d89ec85cc9362bed5a819f62ae925fc98add6d1ce49ff4794b88ef95c9c5d7ffbc5d1170415f2e26323e1b1650f58fe5a2fb3856953bda422db51a46a68226e2906c89a9e3bee7c464e557c5eeb13455dac51fb8ac975cea1308bd25cea44c5de7b5971294adb73390423b99d7e49e26847ffa51ccc447259259f27124e65c636279234a1d16f6413cf78cf6e13646b540c6731717fcf265b62a7b378bb92eb7426a37b88fc648f14d248e6274d920c5aba496330c8c62ae93de5c64d64e18a5c2b3a496dd69335388d4be59d6d5f3b)))
(br 75
(br 211
(pk 8 26 0x325bb9ccadf56709d84a6ff9fc964d0eaacc34e86b71785f2331034b6d0a35745e977fdbafd718746384634e53975944a8f18d588b679357ca720ae90ace6573add12a347b42c9d67612d9ba5f44198335d7196c8f4b26adc5d26b3d56812825b09e4702210e8c715da47a45f32517ace7e1a94c8f178fd5add3995eb7269fcc4814a9e7fdeee755ae95bace51b9b74d23577968ba4d74addf31a8674a5b3feaf14ecc57c33dcc6ce25db453ad46cad74accd24b46c9192fdcc4b6a984cfb44bef59d6e844d34845cea78692da98bdde5f7bc995)
(pk 9 32 0x4d5997dd2542fb48b9e973a68b4f48d81791fece74b274f174d2937b951ecce845ac685ddedc5f62d7affc7fd231a5b278ffa9aebee085319c150285222d59cd24781b7eab51af29648c530519ddf34591e2d7aa58960d96c4bb39676f9c7f453c53f93cbc4f28c1dd1349e81911bfe6bd1afb519ec932bcbc57a4d025f3f9a54ecf19ddd0bdcc8d39f7862a671f7469a2cd27f569853e2624d7cd446c0bbef725b164d76b748e348d2350d53e0431a7f928bcf34f28dbf92c7fa7205df417fd4c7b193bdad58689dfa7399fce31b3ff044de95baf8be7ba59cca49e2fb5ef2613717dfd6e09d2e9eaaecc523d897934f1a7bd23fddef7ed1451b74e4eef5b5cea4c69ff92e25979a2c22b72a8619287b8d2e53464229376947beb6a7a528d9eea6268542345f7becb62f87ffdd1bc9c88c9708b9d5b50342548d99c4db3897d47f512f122f6f77a92bf3b6c7e86961796885ff823dfbd59d1a818ce7b4982bec5a5b46dea4be90474a2bfbeb3a3c4a5b11c5ab69484e6325a4d674119f744a82f526a7843ef6e211350312f6e4af5c9cf62d6e96c96054bebb6e674111c53b38f6053da14f08f2211fec3f299314cff1b35e3))
(pk 9 29 0x7b8d2cfd81b5b53a9496d03258a7de40e115e11decb66a1aee8b52491c66898c5a2bdfc5b3512a68de9ffb8a76720d69258967f229a790646933986bd62c967ddbae2377a1b06d894475c6c217dba757d78ceb7e690f2d23f77c6e95828c52e8da20376e36ec98bf82fb023762c168944fdbe758fdbbc684961be5e9e59075dd4784292c4f75f46c4221e27bb73098f7907d61fad893b7314f3dd1e5ba59a88f3f5fddf315d0a3b7409749fc48f23a9c37c472295f85fa350ad5788f853c112aa70dc7e4b995c54e8dbf8ee47bae470c95af145246dfba52792cf7359da46eb179cc8455df3392442597f01b533bec58439fbb78c544b080d22b169d49b5a15c971bb2741a5615aed84df7e9fcdec61cdbfd4cf5127e15ce62fa70c7e4ef954b12de64661b50d2db2ff2fa6bdc3a5285cea66a7535e9156a096d25eae939addec40bd9c5af794f5fa5b2590254af49758dee6214b9ee3bb11f9a86a497b3fbbd5b9af47c308dc3311948f91dd6d10a0adaa6c9cf6c5398b7426a338b777e19af11e462f4f15fbf4df613996e9e4b8beb17a964fc6fb788646216386211ccd5224f1691c77fdc6bde8b74f47acec519f896e92cff))))))
(br 119
(br 155
(br 117
(pk 8 19 0x518fcfaf579bd7f8af933e4b6dbddff748af1ec33550ec4874b9876c320b9e2bcfdf69492a313f0a90c53c94d26f1a67f8ee737d824e3f0e9e540fb93f1b5f11ecf197fcaf7bacd37a6f81b27f90f64fa56206d461919f0b5dca7bc5d38cd28bd9048f7e35f8109dcd28f93f8972f806c4fe5ee453f38aa9b974a8c77439bd02c45fff6bea11c65f4227b7cfe3f09cb63304793ccf9f9758522525b1fe4b6cdf4140bbe4f9924a3cdf67)
(br 112
(pk 7 17 0x55d90512b1816d8fc9377de737a06cf7ab0e947b3eec604c3e47e0a1bc2bce7941b3d13c9ef02aab698cde4adf2ce0a7358bf9672592b8d74b27f43911e72cb1a70b74e7b37a06d672e988b6947e648125b8ca3a53f974647e8223ace8f)
(pk 9 33 0x715396cdf12c8e25188ca4d7b08a676b34718133fbab4825f5e899ee9719d498b262f27311dcbd69295d86f8ed64a78cde8d25e83756c29597a6e4dea1b116a3b275da0b9a33994de8a2337be3be2257cbd20d150467553ce8dd3a1209bdc6cf6140ce64a33ab4e4619f46d266f2293ea52247104a4d7b4b8cc4df229bd2dd9c4a4b5da8e95b3d5ae317a3c6f4f9293e842d104343eea73ce9d92cc7fb8daf4cd3dca61c951b05379beba2d3a96c722391eaf097696123d65b6efaa8bd7653e48171293112a5d0d9154e6fbcae87bd109d766f8e5df23dea7ba986b2db6105176cead7f16d3c6459f1603bee13a14339a28d2c48311ec4fe393c89d5e23d3c42956408a119c34afbd96d5a4f4cd2fa62d48fe8af523cf5b23f96ece16d8b3c5e679a6ce21b2bb0bdefc9e4473ddbcf3e7e40bbe614101b417d95e734f80da095ecf4fa53dd048e4fb23c090ea4824ab659dbe217f03a8496862183e4209037029d415226f792d9feb423a3e88c93ee7)))
(br 187
(br 99
(pk 9 24 0x79ad61124e3f6f92822979415f28b0cec26dd5cd0f46e5165f43902168e17d0693a48d55a7751949d08ca3f1b43f4b9bdec211cefd5b3a1bde47e83ea35b683fb2e6f146cab40a3ca22161592dc0b9a409bc2a0b166fc83c32323b62d45233708eed051d65dbd655faaa082dee3562c8a9271dd760b561b5657655dcf9df30548c6a5d228dd946f59734f132e824d11ccba5ca4846ee2068816f417df2cb89e75d8297523419f8dea3f8c4ac9777d5b9e41e104526353995f2423e5d546e12f36ef5188e8ec3abb55b11946a9379c23c12466f423da462ee7aecf3bd46a83e493646f494132a56f2238dd76cb91665d23e2718c4229757e4d4ace211b2a2733f0c4d5eee34acc6ab49294148c824747bf9ee311ee23cdc19461ddf6788b1fd2f24ca32e5ccbaf95a6d1349302fb295b4be65316f0ca9d91d56ab0432e5c2cc9dda36b08bed78f6fe68b2967a7aaaba9bc65cba112e43c45b7159439fd39061fd2e7ecf1feed566f5ce21c21d2db023dc8c312bd7e6c431b31857bde5ccbd38c47edf86abe8f2da6ff2e42efd90bfbf821c9c72e474f)
(br 59
(pk 9 29 0x102621fafacf02ec9be6346d0e1f8b6889eba1ff1803d1d8fd36db25d5645a23571bbecf918c415f377cbea2089a24549a704f9e31655cefcee33dec8a4e43159c25a16f9a6a51e241bbd93a3c376ddb851420b8497711bbbe655b56e359184dbaf0528b41bbeafcb2226265539fbf8fe42cb91c0b1a8868a564082b3ca47e914b86b0e1ff189717bf817844085e5c7f29258bc0bcb96d0e40c9559cc9e3f16acd3adc3da139ada92aa4b77d7481569c87b3f1b5225b56b2e73168e48f29ef3ba1d24a45764e5b5567acae7718445a21735de922ff218dce1661224b216893d6e31a480ba72d5b8fdfc2d39a146659495bb9bdf18c8414722247e9720c13a5f2e12f445a815ba366a0591c6130a0f7ea732aad092ecbbbe23c8eea28c09df0b25cb79205bbe7e51393892e7f1ffb8833f1fedcd469631de8131abd1e40857a2ca4951c23dc1277ba217b7f66828da9dc82dcd278354f47903df3beba612bc2777dfc9b87620dfc222bfb8d0345972792e6577c7f231891c75)
(br 67
(pk 9 29 0x3187585c49b7f017dc5f79d2337a0537446d2248db1a13987dabd7fa8d0da44b64b9128752aa2bce40e859685a7f5d0af9181607c80b2911d545af7579bf6993103ee9b922e48123c13c89c0b3f26de5023f26cb58ac81d2251e67965fc496f67aa9ef3667a965f0a8e87156df1c98c08feabe318ae90502b34f6cff239a5bc40b7147dce0df375a0a53b7c48dbd7c693b8b46fc119564ba6f1dc5aa46d33e1b37a24cdb09374e5f434f782cb8e3a27e214d2e9ee7bcdc8ccf86c5afe30a941944b5971f84ea35b4e4f2e647a282d2db49bd973cc8d3c0a38ec8581b02c88d034ad0d2ebf9ccdf26e0bbc835546569cde4af92513f816e36f2e9658a102c3a05a6eb53c628252cb9c926466e3ce06d93bddbf519eef6911bfbcb6f239258f6163dcd976244f2b886a88442629e478fe4c623da1927d8f6f3bbcbe5dc79420b39abc9b2aabce63d35)
(pk 8 25 0x3be6fcd49686ce682ef24a8dd2524f0892cbea120bbd1e4d8a5dfe43d568464c21f259af3364dcea89a06ad10f97b40aca1d131697d6fd030f53a96d5b24e6494797c9617f7abc621f87e5f5883677f3d136128c08864c8ff700d3f91eef5961e315e9273a9d7bf4e12cb4df539a4312bcb5c6825230dc2dee29cbca7ad0b42d6e4b91e9193ddf26cfce6a43f3ccdbefbcb348f0592cdea7139df09f2e05989fc86a7a8ce6ef9a819f5b979b5793c8f0588b26c6379097ba90cce6bb77c164791c1fea9bd5398d66aad8c139))))
(br 151
(pk 8 28 0x33d080d8f69764ee33e84641206d0852de06d555e37c937a527391ed292b35a24f18c74df0afe24b9be3b829956a87811c55e8f1bc97138e3ee4fa1279f3b8919ddf40d906f5d278dcd79a4068de724bb8923cd45eef7a98ca447b2bbe8759e310954d50e912d91e9f8221717e548a046eb2c9cdf3e77184f4e38cd64608fbb2540a561de9c979f2ece5097181b2791c319be893d4e15f99a26f494cfa7569466cb64f329026a538e83282c6de194518fd421a3573e32c8cdf17523559a576035eaad53bbe4511cc7c641293992874526a2f569c8815da8f3eef929754ee3b39733cdf67)
(br 159
(pk 8 20 0x12a4dda0cf6df896723de4a562293db3d3c399d85fde9306a3a2de3372718b42c6fcbfc896c9ee19bbebfdc4d2e3821cab4a48e1c9cece2dada3125cff246e52b399944cc771aaacfcb27f1dd9ef62d8ca8c57bd83ac5487740945a0dbb9949e35292beec35c9c536720c35b3f1965c4b6d9e080ba291bbe5d39bed0941a06b6a1d5a4f6fd6723cf87bcf81ba30df8cdf7fc5e7f63)
(br 183
(pk 9 32 0x9b444d59a75ce38dbe763b82914d7abf71344275943e1145bd64173c9340f8871e321a2970d794797252d9cc5e91f71980ba2a75d77cab419b8427b974b6819a59e52ef5fe339ace0e536de42914ae24d79a8834d1c9cc948a35621c6cba1aa36f1aa133b07b6f65e891d678265c6538cbb44e36bdc4bf3e14177c6e6e4a2970518f8c8c2acc684ae72e94e9a379b518d44295047725e7649b137a0ea473fcc39739c917523f232e736e48d46ec39312d041a171476baf01a3a4b8dc224772338d977f8cc567793f09504fc1a93326d173a7346ac564637397a28b7131b713fbe0b4bbb7f273558299457d171b3c139f97a2232e1d1bbdcc76f844efdc85046eefd3d512e38b7e5ce371109cf4bbbe959474d57e08d90559cfccb909e3ce8979182356378b285367e23aae9c378be3a42f279c07bb5ea4565c6eaa6a2fd3e121b11cf29730d39bc4cc3a83ae5e49060fe56a7619da1d88630ae2034dcaa8ee37b28152ea74390e7e61b255ab3d4c653cd9b97143b138ced6f95815f9cc27715dc492ea7cfa20eac9658b8937263bb9f)
(br 99
(pk 8 29 0x25acdd88e5b2bc3adf902c4f3994330e95b7710e159d3745c4625fe2dc909d6739b89912fd8957cd435f259ce6b15911e09443551cf4dbc94788daa4cf77aff6ee0a13aceb22f3f309882a0ace5b15c2705aec51e37b2f5c50eb698a9336516e4f9dbc627b713891f855959dda97061a2b6b7a13f1c8c794f68155717129b6fcde0b4130c8c475925d3ccf1b8745ee69b976a7abfdbba89612da6c812da6e49bca4ca37f14ad2324a5cf3b199f4e1f8bf4e81289324d91c63228ce4b4c66a6ca2c63c5255d8cb0ec6aa2846f6716e40b5119646351f8dd0ecf3ada33f18bd04506a4e825f6fd8b2bcc6edcf372816ee19e33b8f3a9d03640f7888e9e8fc74e239bc7be970b708ecf97)
(pk 8 25 0x18d8cbe6e9b37c72f4593be2328e752510c11dca20598c2741e26519cb964fc9e08496c6c9c3a4abb67a08fc2fbe73168968354334909b26c86af129e9ee413926de7262cff25a8cab0d9369127fc4d4613bd89e3b91c4d52b8cf0ebdbbd221392c6784671c9396ede8b382c824dcabf3139a8b1ece6889e82bfcaf3782d4642846ef20952628c4853fbe6a278fd9e7377a6c9a4b1a9ec5785a11f917a09d843dabc722f9b02d9c4b23f19ccd7bbe86cc6f21cdb4e6dbaca287b6bd3ba7184d47221adf676cf25d4e13b2e3f27abc9b2b8175f8724777df9d6ef323)))))))
(br 125
(br 151
(pk 7 23 0x154843a87768eeba9cc6e2f379ff8ccab502c110f7c737f4361e96aa47f923f83fc4cafd5ac76408ac93ae35d48ee7b1cd76ec3f8081e716f109fd2e6793d2dbcd5ef0c866ec972a55eb015deeb1f45352ea110d97e8dd1af74177ab4e6b543bfe550fbfbbe7992553fdd84953aa1d79150d9fcbc55bf9c8ba7737e5c3b93cfe8f)
(pk 9 37 0xa23e811bf694892d0ed134956a99233b07ded66174e30646c0c89c5fe0905d7de7b83909df0fe84c4645e213f15d5f8ce3e0731b5e0a744c627da9fca2cf22a349e4bf7d08c8c6ecaadf0ba3e32c5a1b56f79481dfa5dad4fef722bd4aadf4f5e5222d22f9b89f86a3f4b145befd2981c9e848c9fe08ba0173c7d6684bfaec932bcfcdf468c9054c9603fe8a654a64f903fc631755fbe53b57e4533c6fe3097e3a2651944e4b19612d75913d47befd07c8afe1ff9dbb2c951650b3ccabb4896dfa7ebb3e3f5cd05cf5d92ee3b638c6587150fa05566221d752e73afe7683be60ff156cf8d3aeb34ed3b48e0756b6d661a2e96877e93190d12e7ce49f052a3bccff6a5b5d8aad7159a7e07e8f8d6502afc19a537a9898d767f558767c9ec588ef737ab35d62af98fc0ead13fa4131c808e6353fffd6e0094cfe4b98dc61f2939de49453e1f1bf258a2d7125c0e4f5b98c0225f197a3d97))
(br 117
(br 151
(br 118
(pk 8 25 0x3d5df41e30252d759a89c51e37bf87c6f0fa6a5667991a52e1992389ee7cef3d8092e48d17ba6d2b678d79dccf1f0cb3ccbaee60fbe33e810eae87dc6f7292064e5c015d8734282f606ce397718675c529728ffee93935cd715f3ddf35d94810107c03449b7f3ece91922c728257a6ddef77ff88fe92765e46197d8e5249776b8bbe7d29bdc67c772bcbe076ed4f4b951bdd6a40b9b164b90dd7748958fa8d020adeaa29592f3e13945bc0ecf8083f8b2b89740805af7635d74ca46253784eef0ad1348d3ab14be3906c0f974773cec5fb21b26f73a7bc7383df7185)
(pk 8 23 0x27c47b9d11e3a5f1d2f8fd55ce379b32ae897ed1cd03df13f029a5240f483fde8686e552fefca847a7afaa3737b14a5de73fb12f24e25ac0aad0d1742a499e9aed4a1979d77d0d558dd279a059189b2549b7d4257567a1b26a48effdae43378434ba29beef9955fae8959bc4e92fe3b8cbc625cf6157f2955d51bd3e6e1fd773c01a237aa8362772b00b8a88dc768ea052b052569b0641d272ac2b37dd695c247c6f2e9927dc43f231756a6f77c4fe96d94995ff48d25472ed701b3ce9324bd9077e451347426bdcd89fd65d8760457e5c733da6dbc6bddf55628e5d79395546f72fb5d8a9352050097618deef94c5d7f229be870d9544be4e86a497d05d73f73a1))
(br 155
(br 103
(pk 8 19 0x1250d7fd466bc0fc35df3d99c42ba116217bafbfe324be4e7fc66a8671bf3fbc5b2aafabc579f906870e8efc4cc9bd097a3a25a67c492de7e53f12e1a2d9bd473e4f8ffbc85894667a14f0f2847585031ca752f96d55ff25fd8e23d07a6f1165dd1aff2af4a7aef338aac43f751f947259efb6ef221be7ab3d74231ddea95bebc1f6ffb2ff877347b3be3f3e247effe29c121dc7bcfb42578e3f6d793e4b1caf93e9e47)
(br 95
(pk 8 25 0x192e833b7ddf42311e2aef0c7efe37aba2fb494cbb37a1e100e5e90e4877233a3f99aff9ff848e6c9ef97d04bd78e56c7bd72487ddf46c5efff717ccdee334d1647facd19d24b7aefa7682bb7797dae09b274127da7acc409e6db2463ff20d6dc443930d276f76f2db3e16e7b46490990db301b5f21afff79f69eaf0fb51bd904f92935ee9151a7dc57c24533c9c62dafaa0fd9811987be39b93aaa7925030ec6f33c7e1a64e13d75d2d206dee62876be8437ca7028491e4b9fd49daefb11f8b19074c4963f851f5d924e3f60d9af0e21ef9df0ff78babe47)
(pk 9 28 0x849e7ffec6463767df78fd2486bd8747b21a7e117d255e2e93dd6e94951ad926960fec4960ea41f154094bbc89a1a1f95627fd27bf0a87cff9fbf854f6deb8c4ba26d244e48c53c2aff9bd5794b8ccd0c48bbb3d661d7fcbe68b29b8d93becd24f6feda2784d4605197901e6525c327e19fb07e0576d75101a2d6061989135d189551a104e2d88703bf1fbbdf32122746c5cd19d27af7cf15fb5f3e4d6609f8fac2ebacfe868ba545d5af12269e57a8d8b3c4befb8c2ae6b3df724651f547dd51558f5b6caf2d948c3e7bd49c15f30d1c92d5fb8cf6673ac969d6088e2a93c87167f1fdcef18e3560464f384e37b229bcef88f28c7c1d034d74279a257f83ede3f4f03fdec2337e5b53778537f5fea2485ecbfe0601a9635d3df6ef598aeb6b276137ef64b01a33bcb4ae8a25a49eb6bd48e51954817b621d598a6de40db45323bc90c91098985bc67ae8f903e4868f5d83eff0d9f)))
(br 159
(pk 9 31 0x7e25f19f37ea64fcf566a30fe16e63167ecf4097d66b74b8979239954347fef27cdea5095effe28d2457a8e7c5dd8a27f48af537fea8f3a4b16c527c16af3b9ff5f1fcaf2a27d6cdcba41cff9f95ccf66e5aebfd2a087b4f5456d4edff07a4f7f41abbf13e770ebde553153fad0c77792284e8155a7956ecdf21da9c475f303b13be2fe4f83aff5b45b7b51a4bff2635ff47b2bc167727902975a8a8b5c4dfa242dd5f72ed2c3f75876dc714f5b9bef992d0e731f623ee7cdc8a8973bb8de5ff25779944bb987dafbb89727c3b8fadc0363b9e5a25161d5ee519e9a58a9337a4ea3e44e8ce266a9ec9357b16da91ec944bae52ef71a4deec507bcf32aebbe7f35cee6bc352544d773206da6252873771f9f14df67f43ad5ef3b03e95760d9c49e92e90593ef6b52db0282f70fefd6e47)
(pk 8 24 0x2885779ec8e2bb793ecb8f4c38b5d5df51c9f7f07247491163a2382e15d50406adc33e5c9fa2411f3f5cd77f48f88b323877328ff01d516f0de1d7b0aefb2e9f2ce6d048e86b7a3a52323ffc7b3bf97f98be86d583d4d07b5bb7a918509985d035bd3e9182b3f8815355e0bafef6b777d44b164b0ac6f0aa3b8b13fec5814fef69f513f3273d8baed2682e7cfefba32cc19b274967aff03b7bb9d19ce6ef1ca0acd46f67bcd988fc829f64e392998accba4d152fbfeb715f36f2e91d7e777d08421164740e119753eaa62717dc889dcf105c2059193e620359748df3452570d02d184214c5340b436ac239df83322460b0a5b02c34ba11cca456eaa61e27162a32e67a20b13f4f))))
(pk 9 32 0x25091a1cb84367c87eb726a9d0d74a284e77c8e53518447d0d823f18291e8684f66bb44c23c31687b7904c22863ead51ada2d12b7ac9cf25e23d0d395785efb5205c985e5dbbeb5592db27679745d8587586c4937f759f3bbeb2292d3f17f9d27fa4e34bb77c6fbad26b2e209875f22d2ef3f7e795dcf8c8f516aed8a49c1d52e16bf88316b1578e23aaeebf11222ccaefb3f5c6ba1b11f0445abb2bddea0c3a81ddc34b109d6a9f0fa35de9bebd18a7c3e6f9dc2d25ecdc68f14b9a76cb90d506b87c755aaacb493ddc87768df233a04edea1ba576cf51a90aabc8ff5fe098bbdf97a1ac9d66b7229ec47632460b7c4971b85b4bbf995aeb2076b35d2ba6fbd72e15e42239befe9476a12e828f823a46b2aa978c299f8681f75b7e15fc52e3259e9176461dcb8560fc37c9e4ba2eaa845f5e6f420fe2ccbb7c54868a65c1d956cd3ec97579d2673987b6923a1a65fd523531cd1e9326c6c3dd996dbf552bc42a3fb55e11e4c48447b7dea224543aa72f593a35c641bf96c2f1fde50b89433c8bd1eba0fa2954528f7310c13f43479c8e216377cfbe910a56101)))))
(br 136
(br 127
(br 165
(br 160
(pk 7 29 0x28e4f25f135eefbefb37c2e7f5ab04acc63e68970ec1fe3fe64272581b3fbddc70bf294701e6e19dd30b7f1d88b377773edae6577dbbacf164131a7c8a86dddf9566c59dfe94777523bed1854ef51dcece86aeb1d79adf4024eb8ed3437435fe3b80f62c2257acddb6e0ce10765d9f93ee5)
(br 167
(pk 8 22 0x4fb5ca26b477a850ee614d6500ebb4e26b7c9f1ddda012efa9d6ffa29f7d86ca9bbf25b16b709fd74dc23289cece91ce6be797d977fd2523cd3dce69ac128bdd856f1d86798d37dd6a3b9f60b1d8a8cbd6035df33c04bfe92b7417f16c03e8b777dbfe92d36782c6c5d176142b769bf0cb7d74f89efe24854cdc5ab54e6e4f84ea215bd4e741d6e33ab5eeffa36e53ace5054927a0addff3f)
(br 209
(pk 8 24 0xc2cf74addda8d8fcbaad41829ca32931ab7405632b45d33845d6502fd8fc7ae1e261810ce5c4b72cf8d331a98bddeb7394a815b7a9c6ec5bbe2a5aaebfee956adc0a7ebe69a49ad343565c6e211e9c9538045eb7778fc1c6eb1a793fd66992789a6bab7825a9ba65b6c5bf42b7696a9a81715394ec68496d33865dd058d8d7d23e77123b934c776036e506fc49353c0a53ee95e2ab375ba4efb5ef2d32780807e5c4f8226dba1)
(pk 9 31 0x574c5b9f7d93fba4f21fb817a50962d75768fd0a8aff816499fc4b55d3f545764500aeb0eca228b059f81374649f4d34ca93c8a5d47394eb51050f12ef7c013eedf896c0ecd382b31506a87fe05d742619ee43b79231f7c00e9a0d47f4dd416f01d4df7fb7e850965d67da41a7029146eba5b975fc5338b180deb8abdc96013f99c3919c448ed0546be4303b778a7264c6f08a31cfa99acf535157ce49ee92c43378ec5d4aef3f6b4fb422f5fbdf374853cdd43f732053e5517e52e8ce397786eed7aa8ad4576ee5e8048b1d8a80f24c986e2299a47706cbaccbf8b17d01e2a4b4f8866b37ada370aff94cd09498ac91c86e22a72fbbd66cbb3d5e12cc62f29b759e6b5d00b5d0962ddf71196512cefffdca418ed036eff348e7418abdc876692c07a66887feddecc2103c44936983a8cc9e2665b5ee5335bb8a995ff5dbf906af0cefa0a033036bea7f92ddf239d082bb4b65780fdf88487661ab7a8d8b76bbd7c37e323a82c183b218bab36ea06359f35d292e48de5120dfe19f29adea4b19cf4dc23f))))
(br 117
(br 160
(pk 9 25 0xea616539a95dfe5fede2eeb966a66e930efc378edbab7769cd1d10eeff4d0bae5758ddfcdfa0874df68e57bfec4c22edfe4d03cc24d6b9948f51cdf7ff7755b8e10b944c92dd277e93bd55f82ef99b9075cc3bb8e57f197b4dedd03afe9a37dae7f62e2ab007f58edc2e53119244fe8704b3ab18eea998fee2c26b15b7692d4d6d72689f6e6f316db749649f5974b32a21578841c073cf94495b0ae8a9577e410760717a0cdad0b4862baa6348a94d1e1968e16e17cd7627d745af9d566f34f5d6e21414f0ef49c6fdb37235a063bfa9d69fafdbb8a3b5d75baed1503a3de50c50a3455d607519075dcfb9f2098b951db7720875e27147dfe2b007884aec10e493aa2a84626787be4b1afa53b1775d0c4151fbe64e2f62e9b83a3701eebed37ec4629a512abfb0a08c8ddc63b31484f7bb4e14f042e75b281dd511b57ff2ac76c5b749b1b2a92d568675a7d0daea3df715ba3b6e95ec5976ca2bd88a326ff953f)
(br 167
(br 151
(pk 5 13 0x2ab5d6d442884dce65df493fba65e9c33a785f656795492d7fe6fc8609b66ff7)
(br 173
(pk 6 20 0x3b5ba92ab1f9ac64ba516e321372866bcc2516dbef8baf56dda9ea7290a3b3135e7b678fdc6865df991e09cdcf51de8912d1)
(br 96
(pk 7 13 0x3ffd0fdacfef53a5bc6bb71ccb4c232f12db3492adcfdefae8d6c2c40a6521d975be89adcd67323e752a9af05a22e98ad34fb59bc0e6974b7494aa84cbfbfe12f92c024d73d9976a89940ecc51db7d4d)
(pk 9 27 0x1bd1fadea51f81c647f194232f5b492ad5be8dce565d24af1740ed2474e63fd592588de96884fcfb32a6615c6ea15331cea96dd221a32bcbe4dff8964d2d828aee9496e9756a7b5195e67b98867f9e571b78df3ec7ba303a4bacf7739e8e73fc732a7da4bac578eff17526085333ca619ff3d1f9bc43c64d7ecfbbe3ff549ed1b4dfa6f210d2c4de3f328ddb70c8637512aae91e2189f7c42863b92acf9eaf296e81eb837d36b92c69ff9bd3ca869f2ee35d0d29da5dc2ee8451ebeee6bf7c549fef9cfdfe08c42d6499131fe7a94b742a32f4aa429a557aaf96e6e1cc11fdccaa5a4316ea9917aca3493defae885ea5787304e6de7abf46284df3e6b1745b73518ba7705137aca36259953f5af21c11777723c62ef985dfb59f0e47a858662bb32ad5fc2139269ad3e62eb49157ba0f1dfe2137a08af555d558c9af2fa7cd744f989a1cdb8df3efe9d5b6379b8c96e43030ddad8b23ce36da8e7f4ac4d7ce3344f99fcdbef9acfc326b65c96f981da613b775ba8ebaf2c3b))))
(br 174
(br 112
(pk 6 21 0x14e7f928974cd606c4bbf62daeb7515522665e4fcb1a6fc64a6c582b08aa68c2af5d6669ae2b2269839ff29c114ca3efe4c1f91eaf9f)
(pk 9 24 0x9e8e9394ea5129e1953e68f074864d3b21c6fcc57551bb882a349a93ebdf87495dfb5884955e13bdf8eaa25ba79bdff0764c5feb35b0a3574e935b9842499e55fdfa9cd164a578be3d48a7af39eec48841d46719a65d3151e69c0d4e5343b15ddfa35fe217b39bac3d174cf044d075bddff4e98ce7b55424789aba9129ce94f1396f4629d7d2d3b3987bd3072dce9d38221795197293bfca36b11fd60ec1adbc5aa76eadd563b699c6ba41429e95e93ef20cf954836e6985bbf5d62dda4d3e7df11ed69e9cf5c824241aaa703a7d2221ef39b74965ca7a57e39c2fbbd66db8edeb1691e9e975f943daa717fe446be7ce25d7a8e447b5a59563f5eb078b5d83fc16186bd7ef891d723da4f9ee90622f7a443d2dca9720f7f29ec95aee99a25b94dd46a56af107de2aef82b16433d219e4e4ef6b40d7f87f9545593397ac2725b76af8c25ade7a931d65739d50755f0f5e211d175a41d7be24da6122d60c6e21b7169bc834782bbf0ecb70ff24cd2edab10a4eff057aab76b913ef955a6d64cd7fdec0ae7de2521dd6f944bafe75c13f))
(br 188
(pk 8 31 0x422f6dd269f40c2b6d06b31549380d62d4e53b8ffce26ecf712f527ce6a76f864377c39a20d8390aa78ec437af1d33eeaca23eedd4556db37599354e99aefc0881e9bbf04578625a6cf77ad4772f4e6f9bbedb53af9ca6502934c8ce00fa24995c070a65559ca9f1b80da1997ccdfae191cb446eab2d13e95add051db789a15030af023baa92b6bdf377dae39a9b4e37a19b8729db4dc4a7dc6f98dc74ca72bf80b0241bbe1bfe6799629c4b4dfa848eecfe22b9c7be51bca19cce9c65bc34ff77dfa393f67e2615df813993e50567bbec593315adf3329ae4fa707a37f8f7d38f693b19055db9427f6c68e21997edc77dba69cac57eabc83051be774ed3e65394d7445336b9adc4a7c149619d5dcb55dc93bb4beb76789afede5b83a772d5d)
(pk 8 28 0x372af11ae8b3d8b3b4ed426ea4d127c878ca237caef94e3092af1651ef89f0aff8ddbf3d8a9cae2ba15fc45635eddbfcbfdc702270dcde931b0fcbeab478b428946d42aec8a22cde7f4ad9759a04e27e21a7ff122b9d46acd76729bc7e6e84bd15c8f2edb854846e5d4ee9c5cea7514292cf4d08f0a9c7a61ebd75b6693fb94b6cf457d186f0e1afb04bbf6f29722b9a431299a9eb1633a89f1107894cd665df8e55bd106fa7cd12d387ea75f2dcbb6593389cae6a3b6da8c67413fa1d590d45f30a516e87f6ec594e0b0d08a7dfa68e5052d0291406ae715d760543373e5476c591eed55934caefad54526a7811c50c6c745bf126eb803f5c7e82ef59a7a15aeddf5a9d2ef9c9bce6a76e99)))))
(br 159
(br 109
(pk 7 17 0xca46b8aebadff20eadeaa71f8ba0b5774d8837f4d7cc5dea746a58d362648d4fc98b6d70bd1377ab6bb844c53d4fe98b726a72b45c83f62dbee1b34cce93e63464976e2252fc4dae86176ef6e55ba4645d62838f)
(br 93
(pk 8 25 0x1df2bc6a7faab1653b1a26934adb69f5da363f20615e276512d89be99d44c659367aed756402863177fdc933bee313acb8804c91a5d2cf1ee26b55568fc03a608bf8c5b69da9cefc6a36c58043f86325d9fd9755a9ec98f53f138d1ac677c1d5778f31e2fa91a4fbdcbba681a9cdfb118e28cea264b0200a4c4f4fce6d92c99d30967e7f7fd0d3ec5a498cfbe2af2062a82b21532c55d1ec95b949454aa642baea4a9d762d27d2b8d34e0b1fd16cbe1d4955ba4bb62a72ec5771413116e7b54c7fdac9ba2f156b39a32e3c04622bc08be620177a08ac198f72d1)
(br 89
(pk 8 20 0x7b87ea38f3171006c866d737f04e295aed56d75ce8340fd94492fb2dc4d5a643cbeee9d359d32df3bf5ef54f4934e8b7d8b2d38f24abc59a3f7c92813fa31e69c4af4b31ce3f28afb567c25b12a8ebdedc37e9d8cadaff79c7acd7385d556ba1f1b777ecf93f65a6b77fdf7d64fbed642f62920bdcaa757a0c65d6e96b34fbcaa315caf93e2ae4b12ae3c93a627eaf5ac98b22b349f4b1681b7fcdf74a9cbeb793)
(pk 8 27 0x1ea75d10045ca3652625abda613873fa9d9bf0b8cbbe7953aacba4af69eb8667f9e4553fd132bc22934eda68dbfea3c5319265b92cab4dac4b249386c40862ed31fe95efb1722363dac93a269315578d6d519ebba8d9578966267ee9865c4a2c6491b31e8dacc0dfa92d377dfe7cb2be5bba44bf6d38265d3ecbfab165b15749ca076394518eac8ca1fea7a94e989a48cbcfb195404494a0d9d2f618d1b5944f740227d310ecd13d5ff3d77402abe4b3df376b456ada8dda11599a4c4e517bac54f9fabfe2dacea9edd2d3097caad1b318a9ec270778f0e273ac52e9ab45417efb718f31aaeb3ef88451b418a9574cbe6349df8e36ec784eb2626975804c6ffa4c11f95298a8df6f26359ab44b242725863df97abc3f0477524540db7eb793f7))))
(br 177
(br 81
(pk 9 29 0x37c95adc95d5095e3fad465784ee92b88b31f1330a696e6bc28df9cfd9c64d9f3ee4bf81182bf190b160a6f3ef1e5ca263719dd2aadd02835582bd51b2bd676d3a9ec9f04d394a493ec643aa3b3c0deecf81d5484b727afabd64ec72f9c3940dbfbe872ab4909d466bc85ecb91293eb3326feaadd8f9e9135981ca31937ab281a754a2a8233a78ba34498de170b1e95b3d05d6371f807b7e265559bf39a15898f3244d3edd2bd86c8dd2b9664d6e4d116ed4eb02430c9f112e4e5679edf67951a33acd34bfe6f5d37f93e5e4ff7c55d64fd995e3167d095a43bf279d627cf443ba5b0b636a9c6ab044159b7e4d8163ce51d2353edd037258cdfb752657acc5e3f150f6860c0eef7aaa97cc7b759422252ab498fac01f55052b7ff9a3bf56aa2e3bfba14dd7aa1b79561391bc649d2e501)
(br 99
(pk 8 22 0x846fcf40fdb1f1a7d992da39819891a35e6bb3aa7d9678e79e83ab3e33477aaa10739df8a190cacd2754cf0a3705e04271371eb262e3d617d8d40d3355a1ebac0e78224e34c78c9cae75026fb341592bd6c42be1af5c9898d432d8b62763cfc4a2ef8cb53f6ba05c4671bf0a0a371a25171bc924d1a55c97176924ce037556d1355e3f3f8af5b589f7032ec9b8f16e7a55d91be36a62da9a223fb4f5641c34e13163d6522e25326bbcd2e334d16836d24dfa69ab1a2bfbd7859e3a38dcaf19cfe31c27292629e3c6732f296d758384b6aa250338da5265b6a9547a59abfbd0bae811553eeb67a3cb64b3a5f0c8e56d1bdd)
(br 75
(pk 8 27 0x1e71e6b2fab4a66331f5675212fa5c93af485fff26897753d227f621ef13ae3fac9d4259d53c845c4a421e839ce9dc2e3744ceb0765c98d3c4ab77298f5b56acd1731a75b59041c42be03b2f01d4d56558c937fe5698f53dd1996a61aab7627597df65b2eba5baaaef1083c9853215c87aaa9eb9d2d9345ca556ba59ea303b188e4d66af07b8d4d05d1b6e9e887a4ba388d0d50369d98f44d29f64a42a64335838856ef54ed5aaa910f4a663d6d378b48a3ffb01d81e4d3c4a63fbedf98c0753229acbe29c9bbd1ab67dbbd5e0ba365f13de5dd692dc11aa41a9ba53d2decc6714d8c728b8c71e1bfaa9e7b74ab4d7bfe6b039729e95c11c25bf789f132dd7c5e4a5795)
(pk 9 24 0x38e0a26d295aeeffa489ec46be7518f45ad49863d2b4f587e569740ed2448bc19f7aaa0675a117392b4808aa4fad0088d01312092237359f0d1b2cd74436101b2493aca04bec627955080780d5f7c6977c5e92a356aa96d036b234ed5ba12527aecdf8bc0eed77cec42d7a4ab443546b63facdc3590edc8602aa845fba37572ef5196d66f515cba2f376dc5cadd6d19d8a94fe6356aa97c5aaf108b3aa252eabc146318eacdc7b2132effb2e46977d3c4f45113ffa4934d233a4caf40d1b8d05fe4173f7df37bbc9fc4fb578af655d169d4ffba524231a0a0e9f808e901729658f26828b4de8109cab84671924c120a48c916e7499058c9e075b1345ec219975de77e34fb925b2341c6143bad6a66fdd2537fd642e899729e81c0ffcd54f5ceadaef4de91fe81ba56e89a135fbc4f338bcb353bad7c94af3595))))
(br 183
(br 81
(pk 8 19 0xb690c869e94de49b3374e4f52d63c6f55db11db8f7624fdd22ad7c09f8aae0c3a3f38f5804e5cdb728c3558fef84f86371160cd56bad8f15ce5710edb954aa83d62e7759e1d32acc0775e5d2444c29f39b4d549e10a7d245c44b917ce494eb6275f94d13dd65dee897a43f837fcbbe2568ae37139bb84b23fcb9c6ed813bcb6a54d18534b63395ede2693e260bf2e4ab356c905e9e6f72cef758fb5f321b1759bb8f15dd06559b93ee52acb3021767851d60a2e6281392078894c79bd3cdfb2fba931520d7cc642ffa4f18633d2ce493c6e6f34badff8999e278baff05d3f66eb4d0e41781b8949bac399e925041de5ba3e7436e40a1263f8c9b1b10815030ed06729ba436ec24d168c30ef1e8df7f9d)
(pk 9 24 0x16eade340c274232db74577abf50d9cc5b6e9cd0f9a2e56e3f0b4e4628a76c3655ef8737721cd0c096e87cd0cc2d63f0a7acc1534d569a8921bb75d12b4ccecf3d4de59924dc81edbbcc74cdd26a1a10c5348457398ddff6e9c8e97fd3fcdc443915ef892ef56a7aef5ebc64d34cec111dff4154f256eab4e624e15211fbbe279c84424e5b5687e4ff50afea77554c390629eb21d4940c27d343663d2629a69767f85e1bf4e6f1226a110b5e43b72f53b070ba9efd0cec5cd038aecf09e54ed376d8d2592ade0efa8734485d3756935567640fea9b185c9ca7ea26139e57153934a90a9a7aad29d5bbaef109cda6fd4a53adadd5e10490b13981d0db3f5c6f0a6de9aefb898bcb2e823771f544f50bacc4e35504b613c080a227e21568ce81b747e9e9ccb70d9ae69074ec0bb4b747ee755aeffa873b550ab46729fe9664acb9ce486f535d9f))
(br 99
(pk 9 25 0x772c8bd9273f626aad756a362e9de34fdc5236181cad1703a2f5d0967745aae89c3394dfa5731e6ebb5d672b2e95b1f649a0bc3f72d4ca5af3a5acff23343732fdc9ef6467212378bf4f715c06a69a51b6f2da863f45c770845cfc86e0433a5aa557eadac832b2a4e408ae3649fae65a9a50b5b8a0d765b65d3a8e45739915225ac6b8d2c023b531ab4fd15a989a3b82e3ffd4092ca673c5218eee2535aaed84b673318738a271f7647ee3ba14f1e815a8be94c650cd6eb62b244da5ba3ca965f2334c7bf7b467415bf64cc56e89caf234fc2eba1cecaa90bedba51eed85c477419151a7eb1937dc7e8dc5e37df18d85560acf7493a68fdbcc2b26f2f8fdc7ae3789c61596fed1da6233f579c51b8f188fea8747cf5c7e3909c97df1da31c96797f5cabdf22926d4329a1d617ba3b09eb4818571cbe66324fefb9ac1fa5d68f2d50294cd8f7cda6cfc524b7903bdc9118966e624d2b52262a69bf5c3f63c6296d3599de6eb286e52b5a459f6a4ab4d66941436c563c644493555ae3767e11704bf71762935f6e259338fc83627b995aa4caf223dd0dfba37b2eb3199284b161be4c9b1ea39669a33bbeaaa663c6e931bf5)
(br 189
(br 93
(pk 8 27 0xb527ada2bab4ba2ebec7e6b71b6c45a1bfe7231912ac867a0e53c4e09cd7ba5aa59ccb6212d5cf144f05e9f55c686db65a2d8c69efce4a453bd5d2af18ba962d836312d6d9cff41c8736aba434480eef2da8c8ac9a4aa4ee37ea180d27c69c66bf50af652ad5b16cf7115d0c157398e3612e3556e365c271ca85845bb56e9e559a4fb246d5567dc2799c4e62331bca09ca6501e5cb7e1d5a90e04337619ab0520d94229f3d2407875024f5d96e4c0c83765271a028371b04eaf075f39c6448d04f5632655927e3c3257b1eba2c99f501)
(pk 8 30 0x45d9d732924f0eb74af6d9883366187f55464d6101a4b38da865747cc2b554f569cdf45b8c1d7ce4b48e3c00dc6b5d9569be692fa092886193d56048d8d90fdcb26b1389e7210d4755b0c0988d9f6467aec1b173bf427fecd24b23a19932ceb9661d7ce7117a0a4b3e4413e3ccf40ae95e02210753c6ba78fdc78f40b749613bdd1bc51aec4933227e3d8487da13bdc728dfa81445a1286ddd02b51bef109d6aaa396eef52bc86840f00f83613e68abb3af2e412f828e85738c89bec23739414e22776f3421866b5921f1d9a2135bdd5bb6314d59db9bf17a4c54af778c58f7319c96f72d))
(pk 8 23 0x2ee2156a494ead2eb49ccadd345329774977a5b7a9749fd248f11c49dbb6ca1a125dc73ee29ca71d165dce6bb62599d4cba9cdc77b5a5dc78866f46d1453a2d94eae25d10f882a34e563ee71b8ee4925d2d972473a4d763763d46af125a65d1d16542b64e9a765d51969bf1695a8da724fdb3cba5b5da6856a92b55a9d048d924d2bc5e0e4a96ea85f976e94eed26a115e02497e8dddaaa4df71d196451aba92ab0524f7af211771ef746c62912d24808c7162ae4d927a53d598a0ce51bb7e5c83b249162e84e07179093cdf13172cb989cd22c797442654e076199239dd3743a093d5a323525bf3bfec14ca9b0ecc79ee00c680a225e7be5d6619e09278b24fbaa554f13ca8d7ba57))))))))
(br 117
(br 134
(br 115
(br 175
(pk 8 28 0x7b40c23c68ed4b40c674391e23877e77144b7db4c9d5b31c8f78a6f77a0fcef4c91fec2bc8e1dd3468c58eb119f76eff817a47489ce748e1d6577cfb2587ad2ed14e2751c64c4619c7adcd8b6c5913bd315ec5c9585fac4f8af8d3f0fc756fd475fedf584b974a8d8868b8d62a8fc84b9f0d29f239ae2ff67dc3867328768cb5d30471db716d893eaf3b4af5bcd8af6234a075a7fa139bd0ea281bad1a54aa8d0734c14d16076df851e1cba1d9e0a1eabdae0e81e2ee61aa25c881597fb03a9f5782a34dcfb07e8de5550eddf0ea13b1ce07664dfb091a1e80e964734c3147871e57e54df83a96c48d0e83d02fdae464c5aee2a913f06fe250d2315f08f88c4ccf2bbe53befbd258e53e699b07ec7fe163c95e19affa766f27d46d23385cc5ba4835b8462be343ed32573)
(pk 8 27 0x613163e4786c56fcc3970ac078dc0ad73f329e437158ea344b0e029ae648e1d6175a34b744f2ab735066505ed1df3f46a8a1c94b6876a3b0a9c3a8ed46c4abfa05b6dceb0b9a338f129a5141f10d9fc66597e93c87e4635dedbc6df7cb686d66a34fdc59bdcc3f2535c277358b41b1e87db433be1db543b7edb88776e33a8caf3ca1f0cd13a508c74cfb40c3942473effe02dbf58a87efb75d52a83847557fdcc0fdfe23cf885bc5cef87f55ae695115fff15e29e3dbe1fd390fa459bd294fb699724b190b0563e6d8a7fb6e8f))
(br 169
(pk 0 0 0x0)
(br 159
(pk 8 31 0xfe477bb11ba447ea74390635bf7fcaf31ff69e816e65b299ceba4a8baa37b8b76d26238873b5da4d4e8d1fbdca65b28e0b288655b6d34f44763ff5de1549bebd47d628eeb5dc599e93778a99218a85bee2e317fedea8bab75119d6fd262395ec577d98773f457e288e5ea1ca6796a9fb6d175a4d79d9fb44aad35aa461f2361d45cd55bbe86532bc7e4b0bf1905a7033f82e7c62b1258dd9e77e99957388e731fcbff8d4e16f731f0e2e8ac1ddb075fb561b994c416cf718fcc8679a19474638f6b87dc663ccd18f64b6994771bf48e7316e1cbb43b7ca23f0cc5a062e511ba1b9adb0bdba5)
(pk 9 31 0x15e4f69ba5f5e6f57fbdddf6dbd56e2eb13b4fc16b9c37eff76b09dbde470fcba0e77d760ce1da3424d36faeaddb6ed1777762dbf2bc0e2b005e15b4a6b31faafd91d2b768aa8dd25796c4f9e8af81bbe5ac39037f77ade18f991e9cefab09e775528dfbda7eb8e19a4a359d10b3c5a35feab311b8fd0c3eef34c4c23f7cfe2cd1fedc4753c37e8df9d4bd19cab3e27bcad2e95b9fd5f8bbfaa72f44fc78ee07513f9487de2dff53e4f819fa96175032db8d3d86794e9bfc6759a5e8bfd3e45daef25fccf9a7f14dbf735c652d98aac15fbdb44395ab5c9686517b7e87d3fdeeef34bec5daa0edbd198b77df941d7a06a377c31fb6d6e5e957f5c7ea944ab712a9d46bac5578b72cd74efd28ceef37ffa31e946ecf734ca0a076f774bbdc78a0782779517a9f27ce50876fcc7eb725847fd03aac64abdef74a51e29846eed55e3c391bf6e84d3a6ff8b80bc351a528e06255ea269d81cd3b684e87468df0b02cfdfa05ba5ae3f7bbf419afe25c7954badb51b4bfe42e62d))))
(br 113
(br 151
(pk 8 30 0x7185735beabf2f59e65bb51378cb9746b5c749b9d66bb49cc6751908ee86516f245252acff3d9bbcfb7594dfa187dae4dcf0ae5d3e7ae371768851729e0c0b856eee32e8bd37e2ee367a6b9a7f32e177cc57409758b3741dce3984eebe228b35d0a35c573c105d45bea3b74a1bec86d390de237156bf8b0e3f71dee94487bea6e3d7684a9c0db2ed763d6d628ce94d78dfd5654f44ac503b3ec2972be8b99b3a54dee9327e268d1768c5d9195588c4a6bf4a05eea37d9728d5f13f575dc4fc8d0947049da8e062a9ec9ebf3fa4bdcb287af72994f6603b5f3a68cd79b07b0597469473ee647)
(br 169
(pk 6 16 0x85234221737b8aec798f0b0fd89975b1a49dcfcd9362fba2385719b327e7f89bae59a34a62d39ada1f2139)
(br 119
(pk 8 24 0x2d9edeeaad307e8d6d41bb43a657163cfb7f316fc695f1131cd5df8cb3d2a1b62175fe89b1e91acd9b35e59ad27dc0ca3f705fc9269f5f1132ba473b0e54c7db9a95cc7b0b12db4fb2f9a416dfe98dffd9ec91c9a8c81993998906beb728e2686186714172f8be5eb1790968e7c63c462e60ba3fca6319b09cdfa8cbe9f2982cbeb3e669f6df99c87261f935c47a2f59e645b18afe3c5f0f464e601e3312fd8157d298673d9731c2ba1c908bb866fb4ea914f5e4430332fa64dda936e6c521d190cc954854c861655315d14df31f97d4e2b96d971f2d)
(pk 9 32 0x6619e571bb41447317e74c4c357e0c96fa7e674d98643786c38b065754ea27f6fff4ab1d8fc5dddc7e8527c8ecae69f68ec7eed6ff1e38c28e8875466ac1d37ac5298f9331fd619822a10eaa5559bd538cef75f03f0a72c7a8db922e95529391cc448aec176add4ef74997dd74613e6575f60aab4f4c54e1ce9dd75135598d1ba7144aa727cc98ba58f499fabeeb154d2a96e93749ca06a7422a8dc4753a512a6949da4395eb167f88a3a4ca3f3f98acce777e47554f484876e945d4d34e99540a3e67187f6473eccbc9bf623396c62cf86a08bacf2daf9229f436fcb95ba0a1a8196deef37f9a61d2fb4611ecd56314d3e74e432191d03268b9c56e1d55988cacc86b7392f8fd0a51f05577cc2ba2f0ced6505d880d3e7c56d19c1f2ee984347cd30d082eb62ed1839e922fe8d223e3c0a11cc916945d4f6260ba9c0edfa628d5dbe6835fe9ae62d))))
(br 169
(br 119
(pk 7 19 0x13ec30d9f7de9f3bf2e7babccbf485dedd082e57b4c7a5b17dc736cf0e9d77422bc57ccd9f4dc90a685c662cf9857c2fe28f5669cc2d5eb3c7724f9aefc71b32e2ee721fc7a1f1cb89947771bbd1b3117e7cae0f83e8d85312f4165d258871472d374a6cd162b96dec3205afb3c2eef46ccf42197b2fffb31a3)
(br 228
(pk 8 29 0x11b6505311941aeb2e15a494cd564259a4935f6831baac161a927438fe7c5a610746a9c651742e9df082aac378dd16ee872ae9c5d11f2e3f6b134ba91914fda23f168ba0e46d4d5faef6c174ca07a4bec1485ad5faedea89aad6d16c3029951b2f8caba731fb2e438fe4a9cdfa68d6c7b432b592b0a8761398b47e86310532abf168fe1b21cff2ac9a811f9cd0cca2b97d04c46e9eabf1726e3576df0ce0ac7ad4caef6981d565f3141219d8c42c4367dfc625db7)
(pk 9 33 0x25817fd2eb8cae9206da78a8d2af2e44dcc0e9d8d3c56a4246b885cbbe32eecf438fc173e05dc51722aea831b82a49ccacf05a1c7f3e074ec9df1d7538276f9afb621b8546fb4f549d7606c5dde9a4963f65c3af493981c23f19f4682c5ab353b7badd6d6dfe735c146e5b1f433b43bb298aadfa37438284ff17c3f9c1746cd9f9edc07722f86d4d30f6770bade11ad5eb0c8ec3bdef0c231f02ed78467e1aeedf7ec232118bb9984c308f7707a22975e2f08e9cb73d85dea0cbdbd506b753bf4147fae6fff3ad4e31f2ee2685d2502ddd4ee38d884785dee95bbb4845dcc3023f4195e376eeebcb93e32f1b1097743997c211f5eebccbdce62b5e23166d4e8ec7eb3758aa93a8c0d96681b7ab987c0e318d0e7843ede98b3e0b8ff8c734daddde833491549d4e5bb7d4cd71bb0eee077175b8fd56b5516d7036b34674694d0d1339fe8a765718dca6738d9251b0fc7c07b5f88ba7113b8cfb1f6bb9aeb0be5cae0ccfbbca6932bc9a651335277ab4c0d8772423734dbad1a43c1829a51b6ff3dac16e7e362d6981c577f)))
(br 95
(pk 9 28 0x94d647bfa1b1fd1e6b1470daec48d7df13e2e96ff937f47fb346b13a9d6d1ae76ba8fea71b8145c7fc7b2f1b1a70dd518968818d89ec90a843b9fda63f4ec174ae273a9db09949a1ecee675cd7a703a1c77cfffa8f11b7ff71ff6c9fba8b57a0d7f64a23bfe828d8ddb6138ba1c9f75a08ee4adb4ed550e81a3c6bbaacd3092a116eee4f9ed4e161f8846eb6b2f96d13039854c16333ed3539a6fe14dae767ea9d0f545a3f5ed28eeba0b93e433fb89711ddaf1b2754a6bedfebbe0bfaacd2afb9542d8486079d96a9fe13bd5de0a9da1b2155d327e1eec1267e37fa6953c693e3f8d73e0e0bc977d545a42a708e051753c6c7ff708e17aee12986772aa2b9153e3f67a9c277b03b4d035994c4a9ff5169750e4fb591e3e0f8b50eff85daee86d1309d551b193121dd)
(br 99
(br 151
(pk 7 22 0x8e919c6ab9d5a877f566ddc6e45217abb5cea8e3ca22e92dd26a562a8b850dd8fab1df59bd5ce85d248e4d0f90c08748e46c140cf655ef0faac2ed774f4aaab33e1bf62099d6c8d4350967da054d2358f2df58842f976ea4d1caabe7d97cbb2de3cfb2389a85ae1f7f)
(br 115
(pk 8 26 0x1fbed664748c2765c9a1d1350385566bf1309740bc47ce3eb38d9e3f3207fec277ccc545231fa128d43a12460eb2fc6421f55bac2bf1b50238532ad427cf55a12812d87566eb311965e8e310a655592bd5233f67b2e42455ce1d614340a1dcea1bfa639d678f1affaa4e2e7ec4c8f3bc59c9bbd3343d5191c51acdc597498d4899236aca3818ba143f5b10dab198643ecbb1e99a637b91896dfaab518b8aab6a3d7738cb621e1a206dae91a8e0ebf2e02cca135f1e77cfc81d58dec688ff532873f1039c51a8f2afefd82e5d1f9fa86e3dc4e2849bd67704e3ee4d47c491b29f68f38c761e90def176ff599aee07847c7887ad0207c8e2e7d9d78fab05d343f2ea45c42685fec5dde73d268d23caf3eecc4cc752423e5f77)
(pk 9 22 0x258ba2fbfaf99ee0686c274d9f3aa7ec2320accbfc8e5797cc7f593fdbd3f66cc7d51ec29a6aa5fa3c5135037f0f69a75d549422177c55bdbf87a0a2b9fbea9b2ec321a1a4351c630e6b9efe6a33e7c4a3a690d42435fd29c4b67f7cd0c4b8b54f989c7c6f5a64b2f98987777690aad46168d11aed69a1cc4bbc7aea93887aa7ce9197477d299fd12d58f9c3e252ed742fc60fc3f98bb5d7696de4a669495531eb6bbd7fe2839f5ea2fd48f888689fe83342b69a06a253b1dd1b0d871b89dd750d0e273147bfb4ec9631eb24d7c2cc791fed8a8d6bba7a2ee92ef08eaf5985cca0eb2e650f9146ec78fd764b5d31fcd39d8205f5eee28974ee9febb5b5550d84e874695473b76ba256bddf25a4feaf44370e7d85a7aa228fd84ef621e067ce1b5b7f4788ec644a2e266f253bfda657a4d547f2e832ba88f3d0662177ec64fcaa57c915e5dcc23f5f03f3d1c8844224e7ce3915d6d7b23fcba43d57a8f616312665f2dc316c0cd08bb8af0d3b05b145b5f5506c5f27a2f97dd)))
(br 71
(pk 9 26 0xdb174175455049da6245db719da60b377e64294dd2db4fc8a38647ffc86471556e2ee5348de76caba20e255b9c8975c527e2ab48c7e1389574629a3e2103e97ec5bab1b2ddae5d154d8e447d52aa12681c19bfa2dadc9a7d7fda6c19a138fde5440e2e44df63ed3552bc37faf08f6d678741f2570e89dbcd28a625b6e6b3cdf1fb8bf8bb8a7143d7519d330ae362dfec88dcea26a30acd2868aee8da12890af443f3236d71fa8c64bab755fd3ed7f9f6847262ab73a33bebcbffa41daa16941715c17d74083a2b8f82e876e28c8e919362b7eaa902175bbec72275d03abaab2138913994fc57b101b08f0ec2732212bc4b06d268edd25dc2b975541c1f2d506c3f6621390702322bdbf9348d6e1a43bf684190ad766ce38d0b6b05c8585dac46b5c3ed373ad69ebc0ecb7ef42e91aeaa7a4b2da8d366bca6f7f20e98bbc6344277ccb7425ea361af1772e47e851b51919bf494351b3c7e1d49a1b09d74a2438a612177874c4666c579a6861277cd6ae75e50a4d8a5d077a53617ba40cbaa29181db9d1ca3417e92d8ce46e8c424583a0d82c7e624b09c1e91e085)
(pk 7 23 0x1c5baabd3476c24d31137bb3b02f5dfa6ef9050b87ca78d88f7fbebd6d53a8ca7ab2df8934093a3d746721ae6e3c1799a0b97710dd3198a60bafaa9c88f4ec5b86faf6126b105c9bae4f566e25f1f0baf11f0b91cdd7cd6efd6b9766c6be3d0623c6d298f17d6e8f71510cc5affa3654c788e396146c338bc1)))))))
(br 102
(pk 0 0 0x0)
(br 115
(br 152
(pk 9 38 0x2d8846850c7e95aad223976974b6bfc5e1ecf9dd6e55c9fb124c88e435a59eb419f6af2e5dee927afb3067e2921777915aee836995eeb2e5d23abfe25efc4b37146b37d95eed058dd9fad176467722866ac3325bf7fc6ee99d89f46c84b6d7fb735ba177885a185cfb6343640c9228b95793b49039091ce6e85889679147f066e9ccb67dc903a6c473ed0887bc3905f49907a4f87c16832efd9b92223a0f7e612ec8cab4198475b302ebbd6de15a9d914eeb76fd25d243f63a2764717eee2e8bd55ba47acd565305ba5a6372bdbf41967bbb2bc9061f432edd4e355816baa3b3d4edb46bf5451b0df1bba7b56a87515ce23a8e8f6b98c39d51ae9f2ac9cd363a537971a35fad75131e130f343f4f8ba461fb8edc59e119d9eb546b6dea452e56ee351dfa8daacb6636b9845f160df47a7d739ba8b0c19234202cfd8b02c0b2e51a62d7d0ee43aabc51abc6fd22d8e9cc91b181d7491a1eb94e9b398bdc6538d80edf95e33a762e27d2ea809cdfa50b2816de1fb3ec2d701ea398d64ca95aeae75694d55d6737902c67a32d85c8417e932e5)
(br 112
(pk 9 24 0x77c3ff60fb11baccfb630893403653a119c167b14c6f0b1fcf2d98b5cc87a80e797575eed064060c6e8138efa1945004ef231887f1a67a52c99612d850298484de64cf48c272358c2d1b03c05611f40bbe635383ef5011d33cf51f80a3c1f0537ec41f23d5ea72f1cd8d669f42353ada4b40d74d2f5253d9083e0a9f2bd269b538bd1a162dc2f7c0b7aeb8219f32a7179ef743f58dbc5d15aff2557eef9b60b1b92bbe147753c8c4687c331fadc3d0a2f236dafd2510e9bfeb32998f918902a3cfa3c48cde6fb8e13d6c8fd5677c4e7d8e92322efda64780c326c23eb7ecf6235095ede1edbc2c6f2a1dd073e7da0c44e28d5b8e8adc2a74d0df4ab71f884031a615d3184eb23db78c6866428af00acb5d0dff46cdf51e6234886e2702b1833e18ed4e5e255691e6b91e2beacbdd26fa148323cc9bd8d12a8f26509e5ba2a733d8dcaf59b77439f179673626a7c232323d6ea717)
(br 167
(pk 8 28 0x395d686a36737d934fd5ce4b6eeaa7292cf6a21ec36e33af167c9f372bc3dd680f3e5566b4c06d29bfe4c51f3bedc9f6e81ce42dd1223153191bd73dbfee93956e733b8b70a7281536463c93e7e932e425f267ad69a9c772f4df0fc0c6ecf9ccdf395d21f51a9da63395e4b259d839a5cfb78f66f268b7466c5b4defcb335d443f72f9097ca9d5e066eeeac48e538c6f6e6fa9e463957a397088aa6679591f808c52384886af3b85dcdd435551b1f808747c72a8bbd6686934773d92d6e9187ca9a609dfa321451daefbef9ff191cb4cf7fa2e68ab7c8e55e8ce1ce128a998efc3848650cee2e6cca21f010ce1fa7112acd5dc772998161a6ef09fb758fc4b72b767c1ca5935bade845b7792978ed7284b5b3c96755f6d372a1bfaa76fc5eb7314ec0e868f)
(pk 9 32 0x28638e341d7889bbb0241feaa8035f91b6fa1c8d1bc8cf38f31190a6034e40a3486dea75508b060a0262770feea1adaaa3712a5b5dc5526397fd5a8d3ef7e6ee3c2203d666526a0c7b00c8c010fd39bade629bc275bb4ca7eb1b1e71a6988c4730c8c239937e16a731d707c72d7737ad77fc9ac5298451aeb37cc566e3b72881f00508db6fd055abffc6f66faca14383fae436b62ea0d56396bacd37c472dbbdc5ff8d01fd5360090a9893436e6b81d0a1eb77f3df1e406cc02f9a2b57a92914a64b6ed69bab76f14e9c1f29c4ec7c8c20fceebd5af3b2dcd7795587cf23a6214adba8a8c8967c2a721742c6a9c2cfcaaddc01fd4783e1d00a341a7ec62eb195902a9f7d6f44cf0b02deda6841d4791a59a55d07caf5b02dda5d9d8173e2eb98693b63612757efd3dd19b0531f05a46efb1e69a3d9e866507ead5a0111d650ea7599fa5807299082fc9cc43b67e89cba0111d1a5f54f5585ca16eff568dcaf02d7f8f5a6ef2f))))
(br 112
(pk 9 28 0x9f2260daa9af40dd24fa5b14fb533a5ccbae3085fcdf7aa9ca65d39977d233af72f24f8dda6f25d919d2ddd56bdcbec7eda0884cc0d997a8af26088c54f6d6233bd7d9991989fda6a719dd2b2ad2ea365b6a8858c438a0f9bfdd45ec9f06efe7dc8edaf70ba8bbf360854cdd3abd55a9db4c43577e27e18ce3f5a8b4025d797fd232f27d4e4fa993bbb0361715a0eaa62fc2f2b69f7bf29e1212724f5dc7b62373a9f2fa0a7849a88cf6222ecca4c1b7fd0856cf4c91c4cc66178455e1bdf6a25d748fde5ff4316990cee69da36b6aabebcaf698bdbf5b1ecb611fdcb29fad6fc2f8da3cb28647a6c9b6e1bffe4f91d6d0cc6411df5228edcd56822736bbbb556aafaf2bcfeb6baa6c321ba1e908fbf0e8bf2e1bf530a4cd9f3a404dea7a7b96d3f0c635af995a2e8d95a85a64f4dea06e615b3e3387cb6733118f11a773d19d4ea9fe31d337f221e91e31aa99a5e4337a27bce97d40dd29f56b14e6843d3dcbce2bafaf3de3646d355e559b02f0a0557904a7f9e50f8161c849a3283005ec7b2382f5beeaa40dee4b3d8563dbbd42c52cd6a99553fc3d5917db9cee9fda5)
(br 152
(pk 9 31 0x3fa1f11691eb748d4e5d4f87d2b0b9454eca6bbd90c7c5663b34c6608e7b89fde45a5d43831873a7af3b3aef4f9951d9293c5e99a7cab2170ccdce27e5ce631be9775dc3a8debc5d99a9f2bd1daec5ed951d957b9196ebcfefca5d8bd5ddce7f5c39cf9422a74ee5f5e579b94e57c18675067ebe1760cfe671fc34d2c167f0f8bde57eadbba7a2e88b8aff19433ef20cce41b8a12fb84869f6eedf51b21a3d3d3e67eb70891f4366f2587a554fae93c8e716111f161bc61a39f3da1169742d08ede164f52894675b4d8df5a28d77668e256dea3f48cf42a3bdd221e995545aad2982d365c92aebc7ee2c24ec86ace30699a22623d1ae90cbab674c369e29bbe6fa73235dc9e835f19c5ca1317cd476ab39a5d3710a7e363f96adc833f7115e4723b1f6ee11e7a3a1b8bd31d38bdb27368ec226d7d6caf1c7f8debdbb89f0641dd4837f10a0cfc4f4ed74ad25f112dbc4710afbbf)
(br 80
(pk 5 17 0x9b9f318e50cba1f6995e0765326d3f57ca8c9b5f629bd1b25)
(br 97
(br 157
(pk 6 14 0x37eb96fcbd19cd23e2f34c7eddd0f6ea7553cdb5dead017bfe334d5503b6b6c275a915df5155a1d54dc65dead53)
(br 202
(pk 7 25 0x2ede5c4f6530582f2091faacbe9f2beeca306a31ee1a505c8b8fc29bbf13e50fd89da2230e74f5e5d847a5cd37006da713897fb7016de4c435b60e9c83cf27c5d020b0f9efec6744cdf5e0b97703b6fdda514d77ccac7b882f4ef9b6cbe1149e1)
(br 167
(pk 7 21 0x1fc4f7bf3c6477d29de92895118940fa33de46a26f4999e32ffbeccf86d5bdf84620f836df7188eeac657b9a71fd72e30a62c24d2f95e84aa8b903c4b3fdc466949b3c5f69d0d967cefcdf432c2bfe7a67ebb9bfddcddd724cc2e619bedc05192133f767f3f)
(pk 9 31 0x117dd02fcef2022f27a6e1a06aa872f55a25b2bba28487e8ec4763d2b22a06933f05734c5567386c2a326a04defe3ffcc7f09ec18dc64fd0f467c27e0ccf41e16fa84c3918fe07e83846a337a054e4d7f00646f69ebc919bed5876c8312e1ef81506811dcc465c46e616f5dad5658c83015550eb207bbe4d3108ab6898edc5d7814c466ed54d79f957df38e15ba9c7c631e3ffbc22866f9bf3d8f53c6c1385311dc5df0fae495cf564fd8409cfe9c5f84addbb9330bd061b9fa9c676bb94633b108923b526849ca227f119cc86fd13fac851cd26c3b70299e33c5561984934c54e3e01fb21528bd4e05e749a629308e10bba127f49a7dce866c22f4f4ffe7844efe921db81e1c499ddc6eff0dd1b1ec6f3de46b9178bed3c30919be0d1b19c9a65315c97d53abc33006ec71239347c7da9d7326aa016c5ee0148e0ddf552181e2e47c11ddd654e7e317da0c475feab0929f080a954f9fbf))))
(pk 7 28 0x4d86f9c90c5e3f2ff955aecb4e632a738d1e91b4c17ced7289aac4cd854e325aad77a3937a461bd2c8f29bec4751b14f6ad5d56e5eaee8bbe164df79a6ad29aac6546455539bbc4ccee6300847179dec4d6d5ba9dde3e00fb87ea317a79567c16d68b94f2b66cba266795dba54eb7df9bc5d1b25)))))))))
(br 140
(br 125
(br 151
(pk 8 36 0x2cce278bfe1169a56450df8d66b23e08d586b256a1d1be050e16b1a114c69f7de7928e3e91821a90287f43dcb5da350eb89484e85de1e856cf5abf4f6876f86a1f0b5026344c287a115d20faab4557bc1208f82bf85d8f9bd0a69243aad41ef83ef8dd71c8a4d0d5fdeb8f0d4aa4d09d2233bdcc6958aef55586a471f63cded34f04f0a3e16c0bedcd77d8f2f34dba4d27a0c8c056b37d55de450f55a110acc651cdf1f48dea6f17a08b8bad35db5ca68d7b844b613a0d650ead6788ade4f7a86b02209abdca6f5ef20bfaacc669c8c5eca0891a4f491aab5ae639ca45c691b760974477da3c178895)
(br 119
(pk 8 28 0x359baff0a937fc4726988f97443e43aad4ed5407aac2f0222f3748dea1d4de22dff11cc556b963e09046639aa94de4d64d63d26f756bbce448e082f3c82fe0f90bccfa49250eef791e4b4bb04de1d436ad217ba7d23b68842e9f17ab55fa761d43a39379e5fc82425abfd247f1eb142b26b1f96212963a447942526932d4dcd35ec7a469dfd866659bc6f7b63e0a1b0f49d90b98dec5ee55ef108b8e44d0f53b37cf85afe6a37cd69f7196594ba8f)
(br 183
(pk 5 12 0x104b4adb2831a8cabacb057eaa80edee21f)
(br 83
(pk 7 26 0x35fbb53efc8451d934476da475c5e7b55409e455f67b591ed6b96ef1f1f747089ecc6651791eba620f65b3991eba2f65aa98d6a397ab58e93c0e82f70586f21437f67debb9896cfbdfa7aab46a4c0e57844f6822a2f05bde4a469f)
(pk 9 31 0x2f45f35565e7bbec717ada8d1a86a84f26e37e13105ca9ea2af24f2995ef9bf43d11cc75e7c45b6d8f41a1d8aab5935cb43e0fa0c3adf710cb7929f5597117fd9968471fbcf3c968ab1a2228d1c29df6e515d0dff22dc2b1dcd5d7a9b9ea470bb6e793bf3eb5cb16a43443acf15c8e7b10b78fb268771e3767a0dde8a2d67f8c37a2ed9f608b43aeb7926bffc5b11e047b2a6a2894d3fae7b174dc4751ca302c6114d4b6112a976894d88a4353938cf605a2119f1a572b22d3ef2c2d4b10f7c846b62b877f528b9865a1353484435b3922902cf8b4b699a19a4cfb835539f79de5477852f0d588f8fd5139faa1b37c3ec577c5e922a4228fe81b37c3e2f62bc81c845a723ec0dcff78877d3effe0523988533e37b034365c8a4e4e3339896ce6ff9be4f836219243693911be19ae905bf7de269bf1454d45c1668851177dc47b198d5ff01aafdb6169bd3e7b05830ea05cd63eac11e885cc55fa0ddecf0d575245a8f6b)))))
(br 119
(br 188
(br 117
(pk 8 27 0x1c602861a66a1ddf07e8907d4cbd63b3ccbc4c77f76a9c99a376094382b12af34abf315e3310e293e1d3db1c274897a7f269959ee693cc407ae8c609dadb173ecd3831350ada8ed27230169b4ec729f21c518c4cc5e934ccb578f4c5911266d341eb28864c93ef6f0861a083d5d005bd564dc7832d0c1fda097a1721aaa6c289a0a45791c9f396ddfe683d21e323b911bd45fc1ec982dde4f2d)
(pk 9 27 0xe262b5c137534fa7601434f4bee906ced593ee4fd68c7bf6d3158ce344922e5b43d8cd9736e92f8a719a1c107fdd2c5f4f176cb05371ddc6f76797d0c4501424907a4db6c8c2996a46430f8dea13132a897e9eaccb44c89a12076b69e562cdb9d74907dcab3b2ad685a5f11d3d699edee3d279c9d21eab42c4d9c83d0b2da0a4908738a91b1e4df22993f242d39552105c980ec439617734813f64d7498f26621d58e70be0bb7bcb220e0951c7d3ee697c471652c841ca0c7c1f0b1b97e1b1c2e45066ab41e245ba3bbc2bbe0eb2300adf24fea722bfe5f05bbe1d48fb482abc782e51ece787fc7b28531f48d746f11d5fbe6e6bb506425f35a6c8aefaa85d8805c8c730ddf31055a8de424b1095e21590ad57ef7e05199d2c462420dbb4471f21a4cec91bd40f3be3a29ae847cf7797f886b9f16e467f2fa6a5))
(br 197
(br 213
(pk 7 25 0x1ef471685d26df4af0f5c41713934c40bed8ce7316e282e7237b18fbd55f8ab0543b88e47c2763cc71b05c72773f8845a4f863a4c47cbfce45bc787a5f0e45d28847b3521a9792d97c1f2f3186afe41ef0d5283e9e08e5884b6a8c7b8d52ac918f5b51d29bc35db02dfe378ac82be2ef9013dcaa174a4192012381aaeb17d8bcbea22ec111c5a8f)
(br 203
(pk 8 26 0x2d8940513f7514f45b62829ac915eb915fd2491708847822d88ea4359314f79250644fb292f04482f62f4f1485833a54f82eb4c12841ba11767c33251788efb16ffe2dc105e461ac893411297482d048522db877f87b8988e42be6590d08b30cc65daa551f48c2e0b6291e1ce3fc8f3060d5966f1d31ac91d8b82fec924721a92f8cb0486170a7ab1e42450598ddf510ba1c3e1bb7a4d64158814f2c67a418bac59782405627f65bbe2398d651b116c7a8877f28ba8fdf80bdfbbcb4ff9080abe5355822e55e9f20afa1e86b2638ae4bcb6412d95f24832249478b4ad1af7933)
(pk 9 24 0x59fec8e51d8cb058f43b14a68165a63c392d4f02eee11d1e3fae88f5346c91b7882be0a627bab3bd64aaef7fa214d3fc5f326b6c246949bea15c32ea1b08edef29109d445b241f7494a4d3eaa2d3cf7a103f271409cc6b2831cbbf8a049c596c45a578af1ea0b0485cddc43e9107f7d40b1d88f7f95ff6090f5b68d9bffb18bc474248ef14cd19d26bfd22898b6afd88a6e6abf0ee283f1b60905835ce3cbf8fec7dbc79561d87be2f206d23bb955342e826a5ce214a631fc3e0fa5736c8b71b09996d3491d582f0cef9324ce4437b2391e1332d9a84cd2484b47b79735f9c4593c8f372871688e65adbb71e0b816081f42e6a0fbc1f238664a92efa7c37919b78f23cc79a815043396b8866c7e5822ff908d4338d83607cdc0b02a165a53f8cf17e689ae31d99706a23ca13f92a05225b20c6cd47fcd64d230be95048e2362e255d3901726aa5a1cb186b8f23f7f47)))
(br 206
(pk 9 35 0x21861ffb25a6d22aab683a05813ebd6c3e6a6596c1534424cc251b85b9d56658897c353904d2e9bd3b2781d8ce4b4a6b5fe5f1ca04b156cb90ea112174b12187a6b719fce64f4fa4536f555aaa4b18c51e56f7809f7e1f5fec748cd45b924797c07c6c659bd1daabfe57a127ab56d089952363aac6e631c91e5f3fbbf3caaed0dd08297d27ca10fb3c3d63bdc9ee948cfb0b7fc72ad4d80f0897d6d2231333f95e6315deaab23dde9326108df05fd96cffbf821cbcbdd265b32dc50975562e96cdfd53fa4443260766aef0d51e6fe36236b6fb2bd236589998d27274c4963658d402a2134a2165f4c70d9e414a26c983a81a4cf9a6975137fcd44def07c943a650ddbf2c832331d0c9e7d8dd8c9407f1420ea3c5f4979515565bf8f9c166332dfc929a209cf4997c1ded5789354cb4d1b87c8f63804a32b1358c0126e09559958bd8cb0593cde1a8f99fc6ed10f1df9fc420b870d49981672ab07d4737c725b13b1d2247a6dde5a7fdee4939b2ea98a85e59e491aa69246b1b16c28b747189c66a1e937e5a3a50c98f62d5f18fbc0f805bc7faa63048f06cff81f02b7c148c9ae21ea4caf24724ba0373e1c96c31951e47)
(br 215
(pk 9 26 0x7102336ab7da9790ce6e55a3dde434a11e094e861f5b494a6f56291e6fb102a0ab4472bc8f250b1bcba55a20b112e688b0fa36db31ff682cf352a97d3c0885897dcabf66343633a4f3784bc71e5982c5cb289ac392faf28b11aff19ddeed32a4c395f620a43e686be45fcf2488924661aa8a1cbe65fb226117cdb6f2cf7dc7663e098f5fe6c488b40bb4ca937fd1d866cf33a63c3a03db619a3b32a8ecf00828441124b157a0e5ad85fe292f23519cf949acb476820a5a317ed1d98a299f65b14998c47b5ac9264a9e9fcaf0b32d3e8d91e57d684ac7949a98d1b590594ccbad4f18a1486d898caf18a93dcddff23e4855cb62059257889248f252387223bdd558f2791ebe0970ec969f62d054faa816da936fac789f1d9283ea3248f2f1bc012982caabf64a2ba63cd46324aa81496d8a42cbcdb632cc6c0a5a237eeaa4783bf)
(pk 9 28 0x3bc4dc1569ac963af294937c59f74a0ebcb937dc5b6532780894e4df4c51b35a3c4a6a568225f529235899c40a3e318108ab5f7542d1ab2cba0123df6651e93e9a510b98c63251f2e91f8a32904d45dc78665cbbc82c6b24347c384537fba6ca61f2bcc6b220a99680ec236fcf2cd18dbf2c4239dfa853f76bc8733bbe49ad1f7dfe4f712c91797d04670ac8f17103365f41a2313dc5cc6479755b8a2f9454ab40a9596354fe332c39c9fb05d8aac92de379a8def7a2409e3b1583e11521ad10bc5abe63cde8d97609644a65629ec3d386bcb2782ccb3fa531e651b996b6f23749b192ffd51770b7263b21bd47a4905d1d8a628f537e9ee6c351cab96b66a1a87d0851397651435c3218fa468176a6886161f4390ed924a4ed42221ecd6362684f866aba592d895b12350bba103a6b8a375582713f87c414905a1ddeddf2ccae364ba4d0d7b4d326c76711d443279e32bcb3d1dbdddac7a08d51b2e8b9cd33e0969a61716af8c48f09)))))
(br 117
(br 151
(br 194
(pk 5 12 0x37bdd8f1ce6d1a860badde75c985ffd6bb421ea6caf2913966833e63c276b31e33)
(br 154
(pk 7 23 0xdebd513799ee6a737d2279eb288fbf454eb4fc09ae738ed362e0bc24fb831336ec45915e43d27b7e934d866271958e1d2e55e10fdc682eeb0ea3bc79d7738de0ee38e5b6aaed71bf4539e867f27cd67381206493c398d14c983e35e5cc0a4c33579025cc89f73627f4945378f238d67de7a0dd7ff)
(br 178
(pk 8 27 0x2a97fb997d48d3e7fc276b424779e1efd9f6af0cc9eb7e6f0cd3e93922afda5278166c21553937b5a06862e604bfe4aaa1b1fe1240f5c4ee19fd8f48d9ed793f47ec73498d11a9dfd968a55714423bffdcc535a1b29e918f4ac748d1300a752e51a99a1987a534fa78a46bdaf24fb8d1af99a8340abc929da2603dbf5535b1472f727a3644533653b143e83133490cd02915fe9b2aa6fedeee9932381d57ad8a887bc49d57b97d6d972ffa44aaa69b398abed3d77a3beb)
(pk 9 25 0xeb39bebc45b7d44c3d629d62a039e091e1e96ea9373e44d55670263ceb8ecfb849cd368d15007a5de6bb79d6272db589b03d1adb10b3ca663fc45b1ebfc272da0537f6ef931be0c1e5fba39f3a0c9e00a13785694aaaf38c5759bec018485cc7ebcf84ed67f5d9ccb9748fb9f5dc094737d2320635aee33fc1bdc62daff6f7246b962a51db02529e2fa59c1c8966c55793e5304b30e94becb922320e1229df66c8e2e9faf52d97413f1b5cfda26beda6c5d1a09e0c7ea0f1deaa25a7eb5d8e2b8dd26f54f9fb136f2ab7c426f8df117ae2ba0cb63e3f5ae2e6f0366f87dbb9afc68deb129442ee653552fa8984e1ebd48140d8b3e07ded3cfb51933dc84d7d22eb5d449ffa37cfd6b6f12f18e7045221df968d640cfaa8b63437c697b96f92b8e6c8e0f9bdaefe15ff))))
(br 157
(pk 8 27 0x8eef9159e8dfb40bb5d36feb84c22efd2281b2d9c71a0b87f5c931985751c1681690a0bc76ff829a16feb0d72387269037f6a4b62e87af50fbadbf891a29fbef09bfb5b8a50ada914693755751305987bcb586eea49926071ef91d6b9fc829f6d27595dde8d0ea6f2c207aff6e93a54a44de2ba1b21336266ef75a34b6e6ab23dac11c5b2ebc909140e0b5ae132ee707eadbf07a3a077ec398f5bd9637daa26212ee14cbef23dacb9facaf833f9a704eb4f)
(br 115
(br 154
(pk 8 28 0x217ccbaf515d471dc8a13fdaaa04a3e3c5cd3997c67dc8bb51d8c732ae91c5429ae9cdeaed439bd22cb77cc7a2a4c7f590d8522469aef6a5890c19dd7fb76b0833fd8e909df48391476510a2aaaebdb2cdf684bac14a51a711dbcd9843a52a207575bc47cf3b427ef23b31ca38576dcea70f4a47b6221ff91d89c63225bcdbac55deb31f094eb9fb3157fc3d4db7d29488d767b7de5be84eb7173df35cdff52dfac0a3e4f9edbf61a209e13f615dd60b21425451dd38a59ec2813987ddf14e3a6d22295cbfe471ec3d2e525ae2a7314e9badff61627fdf66bbdfe25df915ae393099d759871e65f9e917)
(br 160
(pk 8 24 0x1f637e4c2722ae75d54efcaddd22b77e80f23493d7e27dd16fa8e55a762d753ef8a128d5b9f73e07a95461ca5fa4ad097e501ec26bcc2f5177116baae701e75d1f2d8bd78ec655d0de2e03ceb117aea70070a56194d7cb0addffbc744f9a0b90f5d22fca7ac768723ba72ea013ef0a458e3285c1c650ba234c040f16f4574b5e691c6fbf5752ef69476ee5523a3c6e4df81ddfc363975fca8777ddadf16ff40eaa2df53a7d7fa453b21d772d33933d5fa424757b903f12f720f77fd224f7e2a076bffac47620b88e627b176dd97361bca61a8edb22a6d85cd4cd0ccb6b3ab)
(br 159
(pk 4 6 0xe475bb7d4f83b4e76b1)
(br 169
(pk 8 33 0x3d72d44458dc8407a05da456397573aebc7cae6fb897203debc4bf39748ae37e98688b9ddc284702fdefa7dccd1161d8d7cb712ee21c2e7945c4914671d0aed70770addeacb085768a262ec3116ca27c288ed3151981d5d11dafff13e4739a261996c23a1ca66d3c2520fa19b07527563b566470cd25bf44da68eca573847861f913b7bc1df0b893b1d6fca487a699a1f6d915de42f567a26ab1396bd64303a896a1d15b2dea452765b7b398ba944720d6fdec4228575bd4b53d81d896bbb8df9102c08c69cb35d459a54ffd98bad824156aef6ee22d9461655143b5dde1582f11f947415873cc2e23e02610ae77e162cf6d9fa149b451f78526b759b049bf62eb6bbf415946de1b517)
(pk 9 29 0x32c87ae62c57cb21259ce93be6a7317796c6ffe97af577f08deb7e7b7dbad568dd327c4e43076315c70744630d9af9e431bffb59ac7394c27628fa8a6dff34a1b3981d9891c5d5890c8ea4f24b0e3ad881e810e86714a12f5ae0fd50390ddf511596a1d09d8477872528a191c73a70872c3a86139bfb63d9ce34a21595c047b299f60b71bb5751f24cda3484debbd0da89484eeb310edb90910dabf0bba5de5b759495c2741b0855b82edf05e88df1968b8977d0677206ea0515c04a29f1f0947dc66f9487402eb7e85e18476fabfca5aec127d94b1c2761dfbb4b74e0e85d8e3294cff43b89c2b196dc53a10131e0f9aff86fd471dfb76823d7ea506ef8756eea20058e3a13addda03cb702372dc285344147cc76b847c39eebe216fbf524ed6c0191148a5ee669bfeb4dbfe7ffbc470fb15d)))))
(br 155
(br 169
(pk 7 29 0x8e6f7ed2acd054e1eb08cec79f6af27a35ff16e767de9baca4e2a711dc6b6cf8fbe2d36fc6775acd8f911313139320b1e1394bacafab1c4cf9cd75621dd6b0e250540fb9ee1bef7bfd0257b1d2b4d269122a88f89193ef3fe39b12a2fa157312cf93d1a7b2d475dea769a1da1)
(pk 9 28 0x6302f2e3864a4342c7289a3a5625ff83a956eedb28b2a9c0b9e1f01c2f6aa04a6736239d12433b8ce2e8b5818684814f95caa31f7679ec43f69407a71c4a1db17685eefb05678f954427353b4c3d19d57ed26399a649487c8e4393c843fae259193e43a5217b8c4abbd26cf578c46fd8aabfe430cfbdb639bf5d04366b6c3fc4e3153678ba3ed748fcf12041f47b8df6ddd8ecf51ee70147cf2df49b170d0e420701ae24a65e9446fc30eb1c573bbbedb29d456aef1501ef2bb6548974a265239c6a2628ec9e3e0387ddf11ca7ae217b81df3919b79fc5070842210777ccb4a918849fe5d65de2450272111cbbc4bdbb1e5080f27b04a8eab2bd06839e552503ae7599518850568f7af34a22e6fc3fc3fb3ed6d334337fca63b9f6e62ade6aefac1232d1c5de6927d6173d56fd2b865d2aa16151caf37f24337fdcd2a10caf5d988daa5ac3ed816e0607558efec8743f72e9093cf6942ac8f12385b07838f))
(br 160
(pk 6 25 0x4a0ea1c3a1be6df3e78e7ca4af7d3f2f347711222dbb85d8b6dd5478864770e8f61fb0b7b6c7cb1948e13df69f4ed668f11d05cc9feb3790886df9b71)
(br 67
(pk 7 28 0x389ccd7adb17497d7fc471bfedde533eeccc39e312789f7684c7821bdefb461bbb9c84947833c95c4cdded759a691e944d212daad84fe8a3ea2138740e1da3ba3d8b9addd756997a13b0b1c14629e316f268afe267a130f790f36ba18b2375828e4fef9985cd739350334d55d6914d85bc8deba3e935109c3ad77db)
(br 188
(pk 8 31 0x2eb4c85ae3b9bd8e8705b8d664567a7e0d041fc124f0eb9a07dbd0566a39af43a0c9f86473bc1df32ed74e3da0fbfbf5289bfb4d1beac3794d55ae8771955749e94bd7cdfa077349a9362108c9b432b827efe772ba5fe772ee5af1f3a89db2ed4c5de31771c2e3e0f93d1417d70ea52681c280a2bcbfc8efb2285d9e3ed7639af154a658eb9a6533eac051f6267a685fede3e9b82790773)
(pk 9 26 0x40839fa439bf4967bed669311f9d512bfc6293d8b3c816291c779f479341575ff0ee89b7881e7509fb8b39d10a68fb890ebb0f6853cdf89b42f674a78fe0da9d66b72dc31ee62f69f7193d8a2bd0857cf1df887b62877687559914629ecf05f9aace772c621142b8cfe874f87a22d9ec71bf3aab712db785b7b554d87ac5adccf1f029b83ec477b7950fe5d7e9d29ac58521425f34113594c604e74bb6f69a12b7550fbe65b41cb171f7f5e9f2d9c4bca8e82c71baad54c59e3e0fe2f5caa314f077ed9ec777bfe8f4a32a048f77bad04c5426bc459be2a9b43bc956da8631837fd960a1f55b8d10caaab34a472d908dd1dbfef2cb0f79704450aeb1741aacfee20b8056f7cdff1371d96374a73a85c455ece26f151b8f5de5b498e2cf23b7d65b7eaf55bc8f811d35e44dcb1738c2aad067f711d2909daefb631550384bab0dff8d))))))))
(br 157
(pk 8 24 0x178531e42d711c3a1eab46e055987ac21d5d26f7c8d5277edceff796e299e68fdf179cdfaad03a3bcb11b2b9756e1d6f1bcadb3ea15e9c6f57e2ba4dde817e9e72c229bdaacb1eef5340b3ddaad3984eb2c79bdc7ace31b11cf3eae31cd1ba72c90d5d135cd2eb1792c34ae9becb3911c0d9cda66353bd618f5eb1705c8b98cd30cb5375585821e3889cccfd74256e49f1a14d8b30a2b85cb6737ae121a908e6fe2431ea4884a9a65bae42c1871d64961743fb1c82e161997c33cd85759b8521585da3762dc58edf4be8314b7acfbce275e5d3813b0c187a63056fa0b476b2ef16d4d58b915614e50c17a777b2cbc7c932aa4f1d068f)
(br 162
(pk 9 28 0x1edded33bd8984c31dbe6c757ea3d9937d66140d900da1d36c6624539928df84f6b2528447785669ccf714fae740cc5ea8710b7acc3128446759539e485645731a9c67fb4985875c27881c7d9c47face3cd71bd7cbf2f7c2ba8e16c8e4c7f9484cc4b130b10c763739b8e1bb1ee73bffa2120885baecc308ae36f259f10d116cfbf2f5515fe9349089f2bbec722acb5df089276303e95ea21927e2a24518ea8450c927b9e0c01f6494b285448ac120a92c46d917088ac62babf10c318faceb0ee7bcef52116c36495b0d38a71ea4acb14d10cdbc2afddf2378a8ec75a8a3cfbbe944a024874ff67ca3db114ebb9f7f945a9a64faf1fae7e84de6bac3d9133ecab535fbe79ff9456d6e81288502a8e135f3c6e39be5d764e34d816cb0a3b1f39ac2cf057e9be7a9df440ece5ff75add25bc051f5549b0bbe817ea8b1170a764b3453e51c575696c961d427c8eff1db37c8a29fa852730376554f6454fc68161c9ffd1e70ac9be4586298390cdf5381dea5aa988d9f730bb6c949fefe3ca4e2b8567b0bad4df4338829be4563fc967f79a124fdfa38750ea2eb8301)
(br 167
(pk 8 31 0xb328fd82b7b5c07c575abf51c94bae31af66c2c629dbdc64a5d31a2a19ea672cf1e46d9e7b61433192f1605efa073e228dc7b8df9144a3c6cc684895b940b1f3e6fadd08d7eb77951673e375b90cd86fb7828580b372140bea5e81514f385faa7b26ba7c965b758aef55ba19482c7c15dbc8502c4b302cf82e48cff5612b5de7b294342517195cc50727e6c2701ed1d28e53692164f857b30f90d389f654097d3a866ad59316109c67790fc24df5f6f2b61cbcdb94e2a4aeb0aeb775f7d66dddde638383f365b0cdbe29e7d73bac9f422fcd9bed32505a4b7a68f26bfd98bad6ea7656ee8f)
(pk 8 23 0x6f10ecc818d0a46f1268674a2e9bdf607d8ecc974c19cbb027b5a9143ad77eb0d933c3e1661e68176e735df33e7e9c0b2344526c49f02ca65b1f5b423d397407d735d890edcb7ef29e34df94ca8166e939f1baccca7e852911bc4de6f4e6b2027dc6cdf0dd4dde46e9c4d46f5c9b5ae11746f6e538587251c4761b33f3c76cf30f12d58f6e5bf19bd53948f8730fb784e1bee7d76100604c54eb35684b3498bb1a4d3114c04d7a720e365bd905c9a247646becad46804a97a94c39b1a76ee29308094ec5bb90e3b3290fd77d2352c3db5d867c6fb491c933291bc7ac4fb1c8ec21d2ebf2baecc625d9344a24a167d8cd578f18f0574eb77e543a2fd55b6d023759995d68db9a23acb771ae4731b4c3e811b975cda3a0d9e8f)))))))
(br 127
(br 161
(pk 9 29 0x154a9ac961381c47d9c6b0a214b843cd27aeabb22b048d6150e461978d975541df4918b88e2aa3c47b5b13f76c0a4be3865a26715eb39232ab649eff4ea951ec8ff6b04e96258f4b3a30ad11ad48d71a498af5956668aa3b3a842d77f8176c1d15e552b270ac88559705ef02926556c62173f50bbc1d04d45537cd42255ad517d92e56d9c1506eb1eceb6b698aa6b672ec7445fd2899c35d73af14db17088a30fbe2e72e154365c8ce30ff421acbe341d213cd14a3491c2a6b1a843265f4b948ab54593f591a5e154ac41a8e509896c94d2b385c1cdb211ac13f2898b6fb6d5f9296dbbb9a074119c45a46c7c786249acc5463db0623f048ee0ee390963bb76c4763d7443f214863bc8dae22dfc2d76c19a6dad594c46e1111f3a9b6771964663c8689f944292e7ff735d6a5d6393c1d1d3461d5f30b047e6b0d7be578d72e9a9fd5fb6d6af9bbca9e4bc310ebfb8c393538dae8855072cb43771929a62e968aa4ca51a070ffb70cef899119bd359b67f2e8dd137b87509a8546bdb4ea2d1be6b399fe69d1215338458ade23c47d5278b508c7fefa1a7519c85aea27eb5d9)
(br 175
(br 117
(br 91
(pk 7 26 0x57beaf1771a9d0a66a751cecd0d78b8d0a85e44516c597af4f729f4f7f43219c5f123585316c41d4fe3c2a7e1b8c4aa5c154bb6d843a9ee5df831adfa4a820e95479de47b3eecef6767785d46734f92b1eb3ad827027c547bca27fa134948a92d3e5b4ed84f292b1fe4f2fe266c6968c5dfb3d9732f063f2fa934f5f667a53cc8886cd1a5b56dd69da8ce62bcb58f4f)
(pk 9 29 0x6b8bf7c8f49fe94a44de6905b38da40e71c6b5a084e41d310f78d6578ce914ec73ff3f9a694ee28b583b378853d66bcbca34ff56683345722339944eb8e4bd4ec026b539a5be3bff4a8173b93d3b37ce6dfa0c67152bcfe9163de42731c9c48a7fc103b896b9bcaf35acd157fde4e65ae9308731da235b10ef671e5c78d3f25b05417189c15bc8ab4da4c9cc291cf4f226de1dcb479e32537d847f7304fa6196baf44a73194f13d674b8afc78b689b680259d519be5279fb43615b68722b2625ef1c7e676d73891dfe504e9837d04a44472977f9b3fc77ecd6e477ffe6697d39d0e92e5283660395e8d4369fe5b39a76b35d62a916b1ad4ed362cf9de37c5ca3c2ddd2337b1ca395ca38e9f74ec9cfb3fcf3beef5d54e6fbfe5b6a35b15c6cf431cacd436819be9fe73156992bf5e4de96511a6cc6741a5d66ad523638662a49bfe91f931d26ff9ffc9ca523fb1ad5e62ca69d0947f49e48bff9ea30af2a94b30576988c27317262be9cb38311c15439d160725d7fb2e6b51a479d4ec1d2bdf62af2b3ad8d6ffb154689a76918d315e4971dc474ed06a36795e96213fe95cc252a7327a8d1bd267b1c0ef2679531ef19ec7adc17b))
(br 159
(pk 7 24 0x1de7d8a5cbada6d66fa7f9ed6d59a52e9348d7450435d9dd229aad319758d29593e790495262f63db6fb94ff3198bf557c93e271899efce8d512d3539b911d6709dae6363d0d8eeb6acabcf3053caaef9693fde07e4ebbf53d534ba56715e0eda69efd67aff7fcd6b2a29fe524a9f2a29dad8ae33492b3c5ad31509de5034b)
(pk 9 29 0x434a9e3a48ff2a012011af64e21db53d137e551a355e4a2ffc9f14e3ef0dddf7945e8442ffb98b40e21da138d88d22ad68d02b6b6db777e95fdf4ff2cf5444cce7864941c89e138c740afbe338f0d7df6db3d8e4bb19df2df21f87f9e051b8a989943a55679ff90de44bb5e9e76ddf32e5ab2fe3d8d64b8a92b6cc682ef46875a487477fc021ff18d3da3499c69657ebd8026be97e75db08b68aca28a2f28a7aa4bb8dc4ada8992ba215c69143f7f237c9cda6557ec0c271503849b5eef9dfa76b0cffa557f17bbde4aa536740c4c66d58d64e9e928574c51cf09d464bbc8aada3626aa06c9da64138a847ce7340da607719fd446e515118e3a2315a76665678dc95bf2bd0a7a0bf7b274896d032ce795b719a23b7f1a629a495a60e82358e989871e3bed74e7f1081c3a579d9f035f7ff5a6c548bccf96d3ab8cfd59339e5251cacd436111acf7c8aef0ac5ee325348e46e4ef1a46db40e6fb6c5a7b37a596701d2cfd519f32e8279db327cf11c967d9d614971b91181dacd153ed4b59fd099e6b6f108f6b5f3ff12c55fa7f2dbcb4d8aff99c329ad0907ec64a4974ec96912dbacf6efe933c67bd8ca55df7da149a44b67945e9f23)))
(br 189
(br 91
(pk 9 35 0x10d3acf1a13aebc864488b3f73a1d4a61fed94eb38cecb6bcb32223c27ddc1dc5075c737c3732feb083f42375ce6fa9d875c55e3b1b162101219a8f7210eb9e225b66f8d42b170d67ee7584c60153b105c2a0c7effced534f8561856da1ccd508bc172105e1b6c0253d27597a8875ce62f00634534fba472867ce73cb23dfad6643f6794c2b64e6f98bd06a35392a79b639779b6b68d3155ace916141bf88f3f8e4d64b31997670563b099603e453991bb2c54c6318084eb2c7249fc885fcc54798e331a63fb909178d91a28ee91c8fc638d42f56d91e51d49475b31ecd436117a610cff598a5e730279f17d7e05eac64e7beb896b5d8d7e43f792f56684e5b259e54691fc65dc891a4fc249504e6d5dd658e0763be13f988eba73100b5cfe479cd1a86d5f94a66aed225b411792b7c5bf727e3c46d4c3f312ad706af29e47fcd6427a9b1948278219e346bb1fe886d4cffde0aa7d68dc8d3a39a8cee6156b2d)
(br 70
(pk 8 28 0x3a0e9f85d8e792bd88a6b61d59748ccb9911d66a30b7bc2f5598bcd9d968367ab4539fa36f71967b2cf35a31fdcd6a23975aff9314d4456546b69b1402c9df68d432bcfe238a65ac7a8cd44eabd02e636404d7a9d0cb68068944e4c79a66714a22b33f5d0694392a37539fc227311d4df657bbd7fa8a1b4359a8cb3f95680506cf31545adf5eeb11e6b539fd0d93bed660163d46579a89c9338c5526b33ed9ed6f264d7639ddf324c7735a1a7f85c6adfacceceb16c9ff495b08ea19fb419f397054ca7f9f8bccf33cc94e7f561533d6694f4cc601007c849c67f736c3f2a39359fb06f9b0bb4022f62d0c0f0fc2e3a3584b1fc980d4f5edfbc950e9b93fb114c6453cb71217516daff35e68bb251c7a1)
(pk 9 29 0x8464e64595132b6b8cfe4798a47669668dcfeb2ed0e85d4e5cc6cb251ecd7923ca6a75254b37144ab627fd696be610d9ad619d70cd10ba9cdf4317214af62bdd09e5ccf29e7f35eb22d2dfda8c62939128da64bd610d9bde46c5af99adf6a31e9bf21d9a479954e1ec11275632cb315d96d93bdc9e4b8f1adee0a9ca4cb35ae8acea33de4621352cfa8d71a76e3ca287e49196ad6d323dd648fdd3ff1432145a53bfed89317929be2e76854dc8a391166f9accb6d4ec790a34a61b943f54782bd38ab6dfa0ac2770fc3f17c70f7173245051dd8f62a35898f71f91c68f2d0ab188df529de55b5ee023f45c023183ffd76a49d8b23fc7746cfb721fb2dfacb91651c45a3c0acfc731cd6e321db1c6dcb6d9711633a34020a95eee23cb453c3652cef13ccf0ad3d9a916296c5a59b6661d70a8f42ddb65cc8a6ca61918858a655b52ca79f289459ecb96de584cb9ad37cd3e91bf7dc23a3c537f19ea3b0993faacca1d539b839c6fa45a0171995ae7f0ac783)))
(br 165
(pk 0 0 0x0)
(br 91
(pk 9 27 0x5ce3f955908b3cb9c75112371f85d1a40f5c2e630508a37ea6b91635f12b518a163d3b62a34bafb2c28330bf8c7ccf864fead40c2e8d1ffd76c1fed87512e651b0cb19b7e45a15620dcfdbe75b6f1e2985deecf6dbf9ea5e8eed7278b454afa7479ae4b875567e993fb6df9c13e10d65b4e35a3c7f538af0c3216d3efa1f85d9437b9e6e196bb3eec9f21c782beb9ffc9a81716fbb1efd1fa194d85aea73cb1e84f79d87514c2a2df70ee4d79913eb40221db2cb58c4b659634346c031a41c51ad6d51a0cb6f21d1162b828b4e249fae32fccfddb2db6685af57f189fe3423c30975ab7d4e797f4221013510df321a8b0ea2f3e7b67e6325667b19946862fe5a1691cf7c782e028fe3638d7352cb182df76231c30b71c874e31aca127c32858e391586aa716b6d85aeb2bd29c5a638d0a65acf4f0cc0c311baec3b967b5cd4f52dc52c8d6cf59d763b6f8910b1c6522625e91bea2f40d764f8bbdc5a4f3992e3c320bcfc6c40d4c3246e9c8dcf2af1e63c1cfbbc5af727d893cd3eb29d9e951e40dfa2a42b518fad6db3c14c62d639eb1bd7719a43849fa02f7f38b)
(pk 9 24 0x3eca285ee33a7629dbc07dd939bcaf19deafb3d9c8656cdb00f915a94875c6f7b851ee858c00a11bc965b46bcdfea41563b2378de55fc32f20bada4cc7deeb1bcc5cf8229bbc7f35b14d78e42ea7431b3acc452551e5393e59d7da4c5e06456dacd46b8c8d6319487264a81a9fa8540e4a8d7b218cacf4f52b3f1ba3ca7b688d9f0dc8f3f59b9d0bb3c233e17a939bacf6076b18cab0d90bdb2847192e479518dbc479ffb88f051b86efd7cc14852b3f37adb8a25cf61928e2e79c7267bb982e1435910af0c15d769a76a63ee89892d5a913d885bd3fdac42f78d8534995598e58c2532fb49a3c5c929bce642a3642b9cca68d84eb39498caf358756c35eb0b611d952908dd84c4c693efe93dd85b68188ea3598dff6937f0bffa526f75ced34face5249d9b3d9761323ff3da558ab9f1b8c85df9c0681c479dd8a35399edac4ade42f7793b4a27b6fcfb1d6b317aa448f257b97fad9493d07a4a3967fc781ac156a26c73bc9af0ccd2d77db2749bffc638fafbce9732bcd612d93a99fdee74a3c6af9bbca854d6a431d93785ce60a5e072d))))))
(br 125
(br 105
(pk 5 14 0x15426f5a622cdf41bfec563d0edb1698a5e6f)
(br 115
(br 161
(pk 7 24 0x7de98baf65b259a97a6305de68ab4a6ef83fc919ee3b1495c72910e4bc6253478ba171f9458aecbb2d653a844bd31d511eaa6ff50a65e3e25c1c34ae887c85d26f50f91f660ba465315eb)
(br 106
(pk 4 10 0x165743e3977c2eaa7eb8e7d5a014b)
(pk 9 43 0x1735c16daf4acc6eb2e23fb42f54ff0f96d1a792146a587f220087c779f06a3b94acba52c2ecb8b5ff479d2e627fb6da6582ff62d23d978d9f60e0e46a7ecfa34a287b402b548d1b7b115447b258773d8defed140e7c594b9d44bafca2c686cafc427e0cc362919428340c15868a89a8dd3aa49d49c06bca1b7121e972a34b168fb339728b195e6221514b84bd15275b37b4949de567be1c69fe6a32d2df0d26a19a1a91496e74238a2907673a9ff66946c746ffcb6bc899a8cc6b32946f48c70fd14d46e4b088b5975b74c6bd3e86c23c6b4c0ed668fca5d24b918877fd3a844c61ea37ecde86d64b6e96292dcc9315fd1718dcc5a644109bb2e6fa44de81acd7fd1a846fb5948e8839e402bca07a33e3e51c579fac88427930fc3e3a191720f3c529192e2b0a4d5e4d166e39a7e449f6316951fb3e0adc66f62b498d231a5bd37c5ad333886e7d1e218dae8e34688442b20732c79bd37bf49fe75a62a258b9232323c3eba09ead66867fe2d65c9a8dd3d60ffbe5d0b949e531acd02e5a6390fafdf0082ecf168cae85acb31e24efb19aea64fd9148a7bedf8dcaf009f8a71b65d0806c5cdf71ad5b6014398c5bea211cc69ff733c8f9030f83d5)))
(pk 8 31 0x3be10991fac8bc0e024f9504fcf516d8b80acd4f7df3fbf4d7a0c1809e6898c6eb2cf65d08a24ba758369b89b69e5bec7a462f19d741f8022e355abcd52e8f98f3c8bf49cca3a3c13e2944b41dea4cb73e96aa038f9fc5c3f4c875562e3f21cb8ce3963c459be8369bfedb628b42de9298d42a81f3da6c55b574fed74188b37dd21f16856537fd8f6df9ed378d73f4df2c3a0ab2c763cde36ea8b9d61b9c797058e3e5500a0d65aed30fe2c82f2e63787fb41bb3cfe1f2909c2bf2ba0dc7c14bc32e910a462e541f2790bfe035dac7154242b62c65965a3a53cd28f8d865c6c7c3ad77eb6cbac2c73105174cbd576b3dfa91b6d64c9c78f379df2a23cb4969f51038d47f0eb7)))
(br 117
(br 115
(br 101
(br 171
(pk 7 19 0x2d5beba818b5833718eba1c1d77aa291e1558a2ba4ba06df5850e146396ef837db22c4c89c33577075d3c6a4ec729388dbe74e5857a1d751323adc1ea5c0bf6de74ccdf52757ecb04fb6f57ccde64df54c37bd263a1a44964bb4dd2ba3281a51750337b9945c65aa7)
(pk 9 30 0x3ebdd20fed4deb8c57aa28fd2943308f0328e167121feddb96e5a6507a31c512b8cd62dfe4fd9aa9de9f97f92b171e1f98f10e77b315083bcd38cdc581d83ade93ff9c429497a707f4e6f8ceaadb2d89c74a1058c461eb1e4bbb43d79882abc270cd075e1e8c34ef64b81d9deb10527e11ace9267b5567e98db539fb7d7e777c163adb67a1ba566ef8ad452316adc1d2d89c9da10fcc82886ff2cf08c7160fd8a5e0c453bd42b537c16c78968967427794ef4ef52c168d2234ed558a59d4368613a7e1ca241b115c1665c745a5537f089751c8487c5309938cddb0dc1d8af3fa701d8fc1567230dcbfd8db8a2ce751545fa91a1e3f88c99a53b1566ab3e39469119660ed22299fe29698f4856693fedc1e859f7ff21d2867496188d7d7b17d52498cd8f2cc7a6382f3a409cf17dd307a941e92f9757bbe4721d26c5188754e370763f07bf674ffc33d56387f3e06762b733433a507e8ae94221eb2ab1cf3fcc54b314b67dc998a96ffa7cc50d82dd73b3a417a6d2ba748ce57847b36995422ffe8486d8f5b732cc3a7e72d331d16b2c5d46c31772e34daa470e3b575ec4ac2762b1e25d8bb46ec2ba6381a7312d99f3a998ba0a0ff4eca42cd7b7065975bb2d73aad0c1ded8fdbd13))
(br 71
(br 175
(br 213
(pk 8 27 0x3efef4d2bf58a175c86686c3d3fe7357a4cbe947d25bf935e4442d163798b0343ab76ba1b1cb3d488aff89cb32cdcda61eacd53bf4be8e5f60e51f3a14e312a4956ea34b08bf6f21395ee96999c42e7526d32fa91297492e3439bec143af4a86c275b95ec553bcad8af28852da1b4d5f98a06b509d6e3e39d53a43f57a4526d324cce2141d533a2cd2b6748b9869c13e3951ae3d34e19a2c639e0c2b578ceff93fd0869d701e33bbd7a4455280e962be767fe34d30f8a69cd2b71946d50b)
(pk 9 33 0xb62e28e5bcf01ed7437e9fb1c86a38519edf8446d12afd6b4e1473c8ec7f88aa7c59fb8f36d5fd53f44e7edb9b605852d8ab1eafd3ea7919b6bd783705678fd09513b64270be61d167189ca6611ff55fa9cc92e621089c474ff37b141da3691cbcacd4897d0f51bf657adc0e2bd2c4354aac54ec847203d33496162bf45fd00f622bfa42587a95fda7dd2b7215198a5129527611c852ec225dbcc589d553ee65baa84e915b1095eb311529c4f1bf56e07d33082e47061167cff90e9c650966332d944b1d75fd108b98f8f20d84fd1d6f276164ecdcfd228578b3f4287e9703aca1710ec5cc9fa6e0ee3dbb8292b4bb0d10fd8f25cb754a23f62c658e57e6e651974c5ba7016bf2d95e61e32237fdd22a4b37a2aa9cc228efe89c711f18cbfb6e01e3710d1c653f67b090ecca0c9763e46448194adb7943a25292749847319f6990fe69183acf15dd24e6252de08e16b351b6d0da62712db95f82ca8150d9767b4599eb6aa11dccd3071f))
(pk 9 28 0xbe8de291f2fa9d8ce1bde253fdc46af0b12b7d40d47039883b59a4c2bf4c674995518239fa8d23614ed0817ce8cab61485ad4c855235b81cb6a36fa62934b0749648a8d0dfa4b4a52b540d27d2056167681da56f8f39d76b08ca46fd9f0ab1566a1a76c2e75ff40cfb6b85ba4642a87c8b5628709314a43af37a446076db03a46e74d2ffb4d6a86194a28fb5bdfa81b1e428a8d07c95ccaaa25132cba1d92d9e1d5be2c9f6d8449e7b513431e5070f42dfaff90b3c5b6f5b96ebd029bc7e43c636fee54eb51dca2d8e6745c33b4e4bd517eb5c37b71e539b786fc6df34ca33e42cb198877dadb63a1a06294f95e861e859097acf7fd6f8b29c4718f7958b9f00d4262f2eb77931f97543f0565c8d4415aee315cc46e57a756103b152f5e63fc0a7ec7897b625f3a6fb4ce6ffa0643da8a37c07323e2e03bd29f21e301))
(br 91
(pk 9 23 0x57fd92f6c550d98a4467148d772bb726b304eb605cf82fd67343908044788f631a189e230b4996c74ef67dd6073992e6921008678d10c62469c583a7e37de5008e7df21c7d88e31d7ee5c52d328c2c0ee95992ce6cb91c87c21bf8ae90fce4670087a57a191a96eb2d92e13d38f281647175d189c4bbebacb34dcc862732e9c3e898a5def902c35eb6933f479bebbe8777391a4366436b87f0843df539df238ba8f2de79d39702c9f13bd496479af5270fbf4fdf2cb8b884d22381d0e77b3e0b44c6724ce51a7325a44860373e8d2581ce7f611d268f0a94a440e9f25b110d9977321b98eab62d0d1e37d898b5311fd64f808ba0e73075085d5a8ebcaf55b9a6c53be856e0bd70034e2e53988dddf32749ae2e3f23815f7d09431be02fdcb0a55644875e3fd8a737d966efc439691c38f08fc5a9c39e2da4c59519c72e3074ef69c7e837196615d6ba29c2e7b921b5b174e60e01bd7f223cbd795ea3f41b53b4c5c47a980e0b1f2d)
(br 76
(pk 8 23 0xf207759458a8d5d0bbfe8ba6076b35746fdbb9d3c8b8d38a2ed9817b386cff99cffa9a8c05df82e0ed96b759f485d40cd7b4a8d2329a90abfe5a80a895b8cf1a845d0b8bb6eb6acdc6efba5f6a375a5855a66f40c4753a8dd6171f314a5ff29abc611f0bbad6f1316ec4af5388e1774b1e74969751e3ca17628421de8a1bef42759a191e59d1a40d12ff42eba11c15df29b15fa871a34d121ffaa261f88f0bb2f14d2a251359f900efdef4036a5b5af9f)
(br 105
(pk 8 29 0x5b845b48852abf3bebae3fddebcd9d48cb734a8b77dc4a7c91cff2dcae48d6e338fc85df28dbe2e25177bd5b9a4246f29dcca159bf5c0d2dc2e6cea7fbfe4b1e8a27769a353e6f712efa1c574ff2559d17494b7d70f42b7cc5a8da24397fdae422d86250f43bd19875d0eb7f50475d4b894d3a31750a343db53e67feff34b7ec78b4ffa125d470ad6ab37c96edb1a7fe33a5f4af53a7de42db54783d1722e420e31f3fd71feef53dc9dea466f496bad723f1477a6f71b5d29484e2ee28ae051728e7c173385dc50babcd3b501b77aff211d1e79071f)
(pk 8 28 0x6f10cceba46c729518669fe57adc4551696385de536756e57ada9fe07388ecc39b485c2759bfee9338af91ae93fc03e4c77fd6e7e8423b42655fa34729165e3cb6f50f9ea961bdd3aef52d95e4b0fa991e73ad77962ada9d8c88edec50f42b62de5470de65478d0943b1fd20ff7cc53f1229703211ada844efa58a81b496f4674ae4391f92c858a69b346f0135d8f478e96f62a8e818fd6fff015d211fb52de4e674e9ada0542c712e0a1d572258e9660a3d0cb22c461f97d578734663e3d7407b8f4b5b9f3995ce98fe90acb3a3bebc57efc22c28978a74ffc5da348ada51e50fa34046b6bbe967ef18965b5195f2b0390cf81d7fda4670f4b65f5d2173feaf298caad963910a0d9efd6129ba4af558c856cb296bf97a87c8f2d))))))
(br 155
(pk 8 25 0x4246a1d854ef70bae73f956bd5413786f556dbbe23996b9fd4437ad850e8fd287e5587519f10b99f308ede378ac271be1cc344e63f75a7c7cdbc78a72186918a85c171f6167875471627c5788f8777b0b3e8aaa50ba4c7948edb6984e0c889c23622ee23a08760c7fdb3cc382f9ea742176bd23c2f559e2b87419a8466f544a06d33dc36311c6c61a8d3b37ab363d04f60a1d4faff11d45e6346790a53111d1aa2de1bc8e57b4c54c4a505034fa4d54273f8faeaabf9ec859e2b9af05797e75270bb54776789d0339da28466f4a62ee98dbaad3321f379669bc2e43e3da684a503e4755211590ed30fcf8dff707)
(br 160
(pk 7 24 0xf7db0e8c4695b6985a06bfdda32532dbfe9311cb4a72df59556a23cfa3cde2e839093e0e8dcc5fb5587140b4c5ae53599be8faa07214fe2c6dc3b0388faa794727b2990b4dae6daa823399ee5be4058fd44d58cb4d2b1bada6faed04ba45512a8ee3a62f6c3187867b159572d6e9b)
(br 159
(pk 9 30 0x2920bbd0e57beddf6d85d3d8620eab6fa41fc39d874d34387416550fe2619fd74b1ce8777a50abcabcab976fffe0b9ae7f7f87f2612be662ffbbc7d1a57a8ec70e994a526473c8c93dd7663bc8e02c3bf37584e8dd337a2ba468744dbf2bd278a27a1c3f21c8e57b7ec74a7e8eacd05276d33db7cd1f3f2058f8970e5b734d26feff9f3be7e8bd18955fdb8238ca8becaaafcf4392dda3ee31ba8995b67f6ba1d3351a4b430b16cff9d2b6af11c964b8cb5d0e94aaa4c782eb64e62f783ae633deeff3b41ec383d867ce8ebfc8ac9cf64f9f98b4623a8b107eaf15474625d25569b4a7a8d0a6625cd4eef5fe5437e5464690b75a0a7d2223a1ea9d7662710ca9fd44ca23acd7fa1db6ffadafb0ac6bbca64c238fce1d630e315790fb65546e990e2727e4e76518a3e2c65148e8ea233676db1934d5227de0f99d2de4c4b663dd12d712e99cfcae91305687669434f506c58c58fcffd58cfcce9ed0b1bd5243a98c5ffef0c93c4fd3b683bcd05c52c68ea9d7660bba75506bfe081632afdcd5b4a4a6472d)
(br 157
(pk 0 0 0x0)
(br 95
(pk 7 24 0x1f13d5d5786462bb1369817aaa359a6c178982e7a1cc2d78c454fc534b8de3f2e92fae25cc2aaba6709659a899cf65874bbd257a6685dbfffe87551be6cb91f1bd6bc7e4703eefba45da6aa89a1c6fabd6cdb421b82909debb474a3fe454bfaf219e239ed7487aa03dcb0aacc417da43ef94c7c8419aa28d7f)
(br 183
(pk 6 20 0x8e6bc2add0973ad333d2eab37611be1d764ecfda6f54256ecb538e8ba6f40d0ea77aadc51f1add45997ceb1175b681b1d0e035ce8ddea0aedf984723b634485c7c5defa8a521)
(br 166
(pk 8 22 0xbbb14860ea39f9daf317f4bd27d7575be9f23f1fe718a58c7be25dbd18db45dff8927fb86a303b93791c23fcd031ba0d575f9f77388a0776f4257423859a667fce39439a7df3138da6b33e71ce5e108b85ec11c2d44676bc05b5f4e07f0d479e81bbdee7b1dc6f3d87aa3d3288dc0b8596a73e746ef1f206514b37ad8c9e1bdcdefd40d225b77950aaf4d3628e454967b5d1457416a381c9fffb3e2e0f9741f0b07d3dcd08f0c1ff705e8cfd43c4ea837c7cdea38b9a64bb3d73c34394c5f45fe5f4729e9c64bfd8fe787aa380f311f9948e0b950ab27425dd28d305fbe69b5e0f9772f50e1c82d550343239233677d75290a4f5c02e1a548bdc9fef5988e529321d1896a93f8a1505b7c3b)
(pk 9 29 0x425444bef2893f37a2ed565aaf3cd7bed0cc5217dacd54a66876cb34f9498fdc5a8a4d6c7938c2993c348aebe637539d337e5c5194a887e46f2b8e1773c516575c238abbd462e8577de56e88cc9dff36cf6c515bfc8685ee3bb5d227e156bbecf66f6f4ef0e8296c5ddb7aa8ea90daf16aa25447e3b88ec2915d7cc5d86aaf505cf8572cdb1fd58ffae8e50d666bd04a6a31faff13b3f0fd75daddc0b4bb8c5de94fa8fec3f76afff71e7eedcc502feee73a5ff5f4de1e9a2da6474cd7944cb94135e2a5351a58de5799c3f910575d5b17fb7e4e1f82b719c7da2dd1b2c474c481db6f9bddea3ab9ea9da17fd9b3c2aef79da769bd0cc0edebfeac0a2ea71f09270aba3f2276e5b74bfe05b9d96ab3a41fc1897c6babfd965b1d31c3b0e2eb0f91ed8606a79b05d5daebf8cd3a30ea4bb1d56ef85c5d860ea5161fe51d120ea870577f08fa9d476b9475e96ea6fd03eaab6822aa3bf4fd8a5)))))))))
(br 152
(br 175
(pk 8 30 0x15e371fb6d4759552dd0e9f1f19ef2ab850d4415c8cc6a3946c95f8ce7e16538566351da6cf555917146521ee1238a71c9bc75145b48cd31f07164ddff51b0ba58a2d699bde56e91c68c2674fa1b7ea36cc79457a77233187ed8928e2c4b0eaf4bfd8a3f7e7793728741cfabf27f8cdd6ff8f7461a2d96aacd085253f6973e27d8e7f986da31d9236365f4e69103b59a4aeb14859441633cd8cf073d52e5ff04e4fd127d8cdf5539027c27d94858f9465e05f496cc3e467a1178fdb66f9441c5c5d78fe9993f40f595faaf43b51da6afc2702e0cdf19d11d1e05a88aafbafd1a769917accb6c127e76efa46efcedb2d725605d903a1a34dc1f0cd1556b99c3fdb7e89fed1baeadb0fb186e3257e983f57f9017640b3f47a4697)
(pk 8 27 0x472bc19fa4749c9d2a7669d8da5b9b0da7e37f1897d643673aaf20707c945c4d94ea686d6af2ff997b55ae346dae5e25d9438cbecca8681a892bcb8c226b56a25fe98cb5d7ed16e365f5473e518d0561793e3713e96af43764e6b9cc6d30fc5ca39eeb1a4a7544bc6c47ed16a3c4fd128c6d0d64aa9fd73edbe9b378fd088da9c8c9d4ab918175265d2d3318612ba56f9b8cf63a87516baacc631b09919c07238f84bfb79cb00e2e18c7d3fd0343a467b89b78ed5a9f87d0d544bf9319b842de793f1492ccb49966bbda1b1780f168ce9f28d1332a8a595e5355213498ec8191f0b9bfed2a342f1469d473f28fa6cf790fea8b44762d1e3288eb3361613745fa55b20fc32132885fa2ed73f62cb3962db7))
(br 157
(pk 9 25 0x7fd36a743638fc198baa55ad3469ca751c7363f53abdd62a0716736e691178647ec7aa170643a8556c74ea0236916ca9dfd32bca4e677cbd1a34ae81fc87ea3ea3f4fcb92eac9bd4e6926e8a58f50a5d51b70a9df5bae554ba349745e720557a345da70bddf5946a7722199b0b3c8a5d60729952bd3b24c24e969d417454685eba3cd58996e71aed1235cc32aad205cdb12aa36313235f8e1d8415da81c163186849e6dc9663c6a9deb9638fc8f2ef74c472bd4e53efc81b118ce69b48973b2e859e6da552e82e6c9beb0a3c7376675db8f81f952af95ffda1f00d8cf9ef9e5a453e96785e34d5522bcd2aa913a66c5e43e592f0b316a3a1b01aefe382f0b77d75060ba887eef8e9758b41eee77d54313f8d51dd25d3488edf29e7617a35cc3f1fb554e965deb2ad27668f)
(br 162
(pk 9 30 0x1c65a897df21dba46c79b20667758a5cd3b3afc9e4a8677b12e7cc54f88ea31fbc833e4a50353a8fdaaac95e338581c113ac0e9fc7936164aff9c64af671fcc632d53652850cc8299befa298f29a46937fd549b325b228a47c337598f6ceb3bf55ce9081d36db5a87f47f43912f1b7884176425325690e3c476d83f64f66f03d987e4a86b9d6625b36e07e6d55cceb3dcef5c4ffa914c643f3437a2d7380f27ff19be3b914c6644f5e16f349c32efaf44b441c873ea169d915e43bd12dbd9bc07f9bf7942c94566191866eb10d98864c43fa38e7ec865e47c320eb717288a6c7ad5e50dfa5ac69cc4b4a63e8f7c0941b43dfffa46511f3d8fc04d72a9f67dc3a98ab4c47ef84accf7e4cefa29d31a6f3ee89e7d433090f9ccf294f675a7caa3e6534cda760dfbe534da92a9d336f546b1d3e1f379c9fae943996471b)
(br 167
(br 97
(pk 7 22 0x227ed232ffe7493b32ffeb3ec24f6697ff49cc9652112795ffdf0b02eb12b2258b375f3a4482e7cb30cc9467cf2dc0d98de4f24bf6af28d1295d5ceab1ba8dc4625cff5693ff6b35b686c3229393185817e40bb7250c616b7d313e6fa9de68a468a737b0f652afdd73e795d277a1cb18595e6fd5)
(pk 9 28 0xc7a669b8d3b3206caa2b34ca3b8d8cbc0cd1db6bfd9e54e37b390b228baaf59a9017f6cf11d1b31a4c3337a57d12d84eaca05859a2cceba5548f2a36a069359a902fec179cabc520e5b0cd475afd39bac00afb5ec6e9183bf3a7fbeddfb31c8bcdca06960b0566356d52b555bd3ef8e7c9f4a038a472345ae4af0b7e98f6dd11ee443185f7c0bff8a4079f9302f9d02fa42ff7b0b31b3d66eb39bf392d747b01c892bce69f7eba4db4b2db3cc7f639c6c2a9f7d81d8a56f5acea82ebac625c6bfcaf2540ddf46c5669feb7215f5a03d66eb76b9a71852e98d8e0762d44c4dcae71b937b7f21ec64c51539194dc655785dcda1605d149acdfa4edbc1c85a8c0befa881da76e75d24b499748b031e55b7fdd60c859158f593784e86159752359a0761d088dca3660e74a531a7053ea5e84ea2c5bbeeb2da8dff39aab4d2623996ee4a3f14aa88ea725f1a3662d9adc7c522bc86f232a74ff51488a72a72fb29ca75d378cb4f1491aa40f1ea415a50b23cab465b0cdd6b339b7c7fdcdd667))
(br 172
(br 155
(pk 5 21 0x3c337d226f68bec94ffc6aaae83fd1d8caad4e84ab4a691bd48f)
(br 97
(pk 7 22 0x391be8ff12c2dec37b7594ff0d2d325c3b6896671ed286e4cd8e59f598ec7c8c4a379b0cb23a71ede58fd702ea92fd89538e486af01d118dc22d7058f71a6b9c686ddda5faa755a3497ed24e1253c8dd6292a898bbe47b4a6bd59f05d6921cfb8de40bda65a2fd63aad0ea7379e76c23cff0cc8cd7b2b54502cb79353)
(pk 9 27 0x1a5668d436b53675095d176aa9c7eaef7dae2bd261d63d56a77ab5cf6aa72898bda6b34a614575fab34cabfe6d56dc8d2a51ad05991d758f4267c1cbfcd25fe698644d44e422aa69992d6b43aa735f1e8d0b31f230b35d4245dc8ec781d9bd66a446e1ea26d356972e65534e752aa5abf7eb3c97328ab3ab6ec8971273be8a21d562cf8534b931720b0f40ecb69f49abc6be995e54711d5691b949bf5ea224ca77aafb712e64fb2391a5311d885e3e1794d4e6911dbe29b9a3c15aff22a46698f2988ac0796d1e311f19c1f5327caf831464c1fd30700e0b2fd7032a49762537d9cda44382d8d68c5ea867355b6d8e33ab56aafd235b8af1f7b13e0e299752df60b049d5e0e8519d7fab44e0bd7446ae8eb5c718e85a3b6eeabc784beb2d9482caf2eacc11c7b6eaf91361d1943b25cd7cdd153aea2617216f6d302cbc1f478164792ecd02e123d93746344bad398960b070af0b530bcf7e4c7c8c8e73624690762bfff3b)))
(pk 9 37 0x37a9d234fbc812cdc4e2a01f7fa6d2b59311a5d8f769f64fa58e4b36915592566e9b3248f086565471ba46ca7d859231a4ca6f3c2a2e52c830760b6251a4df6238aac8af9b468eae8c58f77cdfae3a4c9bcf68d53a8d8e918d33e2b1b2ac7b4b9d38f730290dc663375963d73bbe536da3bb706566bac794d4691add8eab53b5c023703b476cfeb0e73642434cd59212bed52b12f49e7dda51b7c86320ec927ddc3ba1f18040759c3947730df08576f26d0c7c692118848ff69436731ccb78b3e6f9660e965c87b9f8d0f6d366834c9839cfc88d9ffd5d5387791b5d5a215995e628d5683d7b5911cd162ee5ca44e691f49662cfbe425b4ecb98d8045dc11263fe266948bebd466231cacfed2674b9bca7c0ea614cf29759e395b52d1e12d087c8f29bbedf95004ba074d9bd654e533ca5e0acdf02a5c473123d64a6c7db88403d5f82a1d6e5c8bddf15d74331323c3d31558bade31dfb086eaf11f64578f839194ecde81a1c57617aad51355b495e1f07e45648f17c31b673363135cc81cb9a72cc685a9)))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3.result
