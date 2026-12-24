import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3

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

private def cellTable : Nat := 0x10005a8004d4003a4f9be5000878007ec0042200217000103daf6400410f5bd47b9e93def41f079e001e3000fb3caf21e678cf8bc5000aa3c2f01f477e000cb0007e3baee1de76e000f9000983b2ec40015cebbad00074800611d474ceaba4769d18003940036e00064739cd800671cc72ce7b9500059800494002f0e3b8c721c5392e24001c60009f000d5382e01c26fe0017f000238000e400058ddb746f1b9800161b86de001b86d9b537ada4001e6001a66c9b1366d81be6bce1b5c741ad80032400342001110001780083c00414d3b4c6a1a58007e1a468cd4b45000ee342d0400398cfb3c6a99d356ce4002a600089000cf332cc19a65ccdb2d00061800284001e200137000288001299063cc8b1c6498d326c619462e000a5000d780073c00388c3b0c62185312c218a60ccab05000c98005040025cbfafc6017d8003597c5ee000d1000d28001bc003e60001b000078008ac00014b9ae45d1718008a1705bcbaadd001138000316c5ae0001c5a9692dab417659e001fc599658001d16458cbbac45e1612f2b017a57e0015b0009f8006895c56caeab5000b8800794003a0abaad000302aaaa40038ca9aa5000ca2a2a815853caca9c5794d302a61ac52e00143000c5292a440014e000ee5194528ea240013a00096509418007ac00052002050001d27a9e13e4ec9fa75000c32729c40009e001ec4d935800429344cc9ba65000dd2629840015097a5c5012d28696400146000804a9298003b12849e00073000df24a924001cc91a450005c2429012647e0016d0005523a8e4003b2000370000a8008011845e00214459152328a11a44e000630001e8007f91043c88a1c4490d8007bc0040485a15000f82128410c41e00084419058005890440c8da0447901256804001d6000fb0003c1fa7e0fe3ee001490003d1f27c4002ac7b9ec3e8f580062400264799e5000471e2784002f4779dd000ae800230ec3ac769d43d0e980033c001620013c398e51ce724000ba000570001180009c0001200002378dd800878dc36e0021b0010c1b26c0da35c6f9ac380d5800830d434e0003500003800000d033e00224338cd800870cc32e0001f0000c192640ca31c6898c348c51c2620e230e00180308c18005b8c02fe00199000a517a5e0be2ec719743a0b91fe5c14a2de0006d000f08007a400244599642d0b116a58400366000922b8ad15e564003060006900029152544000fc5394d0002f8001140018051944290a114a500aa27c5593d000b98005989c26c4e9350003b8006a09825e000ba258958002d89424e001910002a8000fc0040e000322388d11e4640009045914240898006d08821e00164218851224240031e0017c20881106400921fc4c8fd000bb8006f40017a001de1e879800198781dc3d8ed000480ea3a07c1ce00087000630e2384001b4378dc1c86d80038400062001f41a8698004e06819e001ca1986580075c003b4318c4190610d6304001582f8bd000358002085c16e001ac168598005d05815c2e8ac1b0550fa2a40031a0015e148518003305013e000c50006a09a2604e12e001b1000e48001084811e0004d0002008a2240023c2188411841092204003341f87d0006f07a1e4001a6001580e839800658380dc1d86c128358001c4000b600017000150621840000a002220b82d80009400024158540b0298008482809c1784c0c8258007082408c198450003e04210400382001d50008b8007981c06c0e8340781903e0c40017c0b82d000a68005a01404c0a825000a38002601003e000940380d8003dc0011405814030098005ac001340380c020050220203400c298042d801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x40010000300000000000000000000000000000000, 0x2069fa9c04000000000000000000000000000000) ∧
    ClosedState 279 (0x110004300040000000000000000000000000000, 0x42069421c04000000000000000000000000000000) ∧
    ClosedState 279 (0x110200300040000000000000000000000000000, 0x42069425c04000000000000000000000000000000) :=
⟨(br 136
(br 151
(br 125
(br 146
(br 118
(pk 8 28 0x3f9b069b93d3855749c7615c3d39888d34c1c6d07d6992fee236a1ea536eec328a04d762b2d7ddfb6c769f49c7f0bf0f514dbf653536ca895b6fc426026d2d313838ca4feb008a829839be6dafaac6b99053ace155d5ffd17c6b9e07d7f187587c26025a6d4a8b0d46251ebf6439f987d9d00e0e37e2211cdd59a643319fc5f62db2d369a57a7903415aedb1cd6596561fe5d6e2d8179974f39e131b)
(br 116
(pk 8 25 0x3dfe4648b43d08b83cb0ee60eaf4e2278ee76550a4e6e9f8b12f96eb063cd780c7f3ce1a49e6e12ff30edf15db6d4cb379e683230f73d2f23baaecd8743d29a9c46f6d52722e8e0c9183492f0c56cd49c763fb2d5730722ce1451a8b5574bba947b6a37be4561dd9a93bdc8b2fc347c87b22848aaf09321f55ce179aedae5f06948a916cf11ff4a3b6dae831cd570832194885571d8e8d6ff2dd34dafc456b202032491678b5e5cc1dd60353719db61)
(pk 9 36 0x25d48e9be3609c1fbaece12d2d9b5ae5d9bf6e03e69a4c349d041b0dc6d49b57e5957eb5df27f51d5e74d791d2ded9f25675bfa3ddf30eda80ef0dfd32dd62b5c5561e70e7f3c924c3115fa60e3a5b3adfd5c50655868af79e58de0d769b655ac983bfa45b083b0f3706fdb30dd2dc37d1d1e8174dceb30bfa45b5c070696ca3912d2a3cbc3111d1f22805b66f9688b6db6a02617f5e180e0d5b9be5b55bd643959b52e942af315e30455697636baeb6cc2bf25355089725d0e7f4dd746a8d819d52ef26a9d06c97cbbb01b9722d4c3d176263eaf02d72c6f18a4341bd70d35845364b76d36d57ee45251a9d82f9f27912eb0e0a3a9babdeca55fbae9371f309d62affa26d89676a3c90928e60309fe7dde65b30ae80d3f494c5b53af6d43fe250e6362d5277d9841a55968b49e21cf11832ce6fecb8cba1d7294dfabfc46251d453fc170e8759652ff8367924f25eebd7839ff493b512e87a735e8733a79658f883cb22c65080574460e8e1eeabcbbfa9b9d80d9ea111369fef2d9b5a3e2e7f5473fa955e509bceb9687a6128f15292b0f9fef508c7c4b3730b6c93d1c23ff18489a99)))
(br 126
(br 152
(pk 5 19 0x8b3455eb5df282a09a52729578841a31f28356e2103366da8731156c6565f)
(br 158
(pk 7 25 0x6d87f6cb75eead7720e2d790dc963cea9a4db6d3846a1cf3d76358d97c5f4a190ee0daa709289edb2fb6af099aab5df5c2fbc89b2735ca9ca5f0135d1cf09856fe616bc25b97258a96f385270daecbea4398ea6e6b55cd27386ab0ee799b8c55765d5df5c94be93bccb7b1)
(br 161
(pk 7 25 0xa97d4786c88842fd1ffa72ea8bfe6db36fb92c2b371a8ad4f4b9e7d4c26996cd61eeab6d92e8e3a85d96211589efc4d6a78d5d52e6db23b16c04cb3c30c83d57ccf4586d74755f6b069c24b04aab12f2affb81a6a2ff99eeda0691d27128eec8c974959e24a2cac7b9d11774842781e3)
(pk 9 29 0xba16d268e6d0696b5c0341134f21b51ebc5bdbc3b2d3c9b41a3997c37d40186569d96f14c9dae5f36aec372e3ac13cae9d4c9562aebdaeb706fb83dd952d71d8a80c79cdbef2e338cb7413c97c92132de55aecda0d17f19f8d96b0832aea6b10686ca39d98a4b0eebcafdbc795a4beba6fee31c67b8f96fcc9725d8ce65f79e78bb5e0a699849b679d608b65a6455ae027b9342ac779380cd749e52ae6a221f3130b5c36abbd65a4b0517f6ce12af2e4b9936c9f641b239b775376a862f6215f1d7bf126d577ac14af26ccb6dac7575e8713505d34834708cb96870afe311697ea23bc2d75d19f7073170ebd474df6cc885765b3ac52bb51fdc9bb586c23e33191e6355834946a76290de787620d1c1f28f0a22dfaa49b02d7887372511774f727b5cd56b1eea4842fe315f8faaee79d4f593c8b85659e4c86151fb65603e8295965342ebe7be32d1aae96d6447192a36d8456eac26fc44f6a92dee559361b5d9d57cb79ee441f113db5e2df77ae2afeebb2e0faed1c22d73580e5b4babd29ee793dc8950ce78be5f5eef615a15ebc22c4a90491c7b91e23b5d97041f213add1a96f1f29d))))
(br 118
(br 78
(pk 8 31 0x7839d5296f7d909c0d18d78caae5dc49ab21af5e19d30f349b156d2594fb5ec5cbf5981bc2714c2847c15d49d7eb6b96b70ee2a0dd1de61d7ca6d7f57e82436f874654e55bcd27f08df0301cc773c65cc8775c82971cde93b4c56f01c36a72fd1d09aae9f0d29d5637ca83b834266d011905ffd98c4f499538070ee9c04be3af9464e0ebd49c5fcd2f42b2c6bd4d94f31cb0bafa7949c24c596cd06f54e2fe8ac8f14e76fb49d96e57f46b7717597b36f8427a72bd6669bcc3bed3689ea7968d8b7c2659376cf94377653bcd562a7f)
(br 159
(pk 7 25 0x1b4be1b784ab17cffeabb7854f2d9563b0998a9c66bc23e63c8363e83790efcbc20a49c65d7ac8a7cab366da27abf62318b874c85662233b08d397537aa3494e75c1cdf1b72e8f9c63af25b1d84deb4f9567fdfa9c6a4a7f990dfe26cdfe2b2deab877b2636f84923938246c5ddf9209e4461b61966dcaba4f8ffb)
(br 87
(pk 8 26 0x957e04efebfda0e22b74798a9c044ada1b1896a7b5cb9e2a07dd709b2cda1b1d6f35e0e2d990d9e2aab156aff31d645bff183635ce80db322c979456022afeb1bfcd7b37607436bd9a02f33daf2c6460d9d4bf50cfedaa0ca6c7b2ce980e4e0ffca2abf0110eedbe0d44bca13af74d31017158c547321e8dad97e86c4ffb2d971d41314c1c977588b7096f4ddfd1a8e6ab9a6bb31a080e9baecb32dabc6a7d8848834066fa510f4d6fcbb9683bf7d37fc979f06c793b7a16e35f813a1e9589e8b77eda2bd3d623670406a77feb84b7e2de56261fdf6658fed735c89d32d92ecfbd3a11c9c0641b7ca7d983fb661f071c6fe896bd3ef334c157af201d79b7f958ea55cd4e9280c75fdba69be6ca236cd4f7e7b5f6bb6de5d5)
(br 72
(pk 7 26 0x1ccbef290889d4e60d159d085757eb33fe6e76843966a9fcb62a0dfad643fb6afd157fd7d847b53fd0f5fd6f8fb1fdb5654783b0f4b59e2a51e1b592adaeea21ec1b7d5e2d4b6ba43f92e466ff4d1273988439b69da9f2ac04565fa6d5e2ab2eb)
(br 186
(pk 7 19 0x1e1cf174ec67f1b22d79b35eae4e905f162bf19596cd804c7cbfe195faea9fd63ac5ce9b2d771fc5dd98fea782065ea1dc464379c9774f35e629a4906048bbf1b707766aebfc0dc1c3f86dfeab9596ef3756a956c620f044423796d)
(br 81
(pk 7 19 0x88df1972cd3731384945673087fcd9b0783011fd7655928abfdae6d15ac8d84f41ddc159cc83ff65874e0e369bb6a3e2fffc564a45b7c55b57cc32b2df1fe87310acfe20869c566d2dafd65fdaf)
(br 89
(pk 4 9 0x18eae6236ff5fb5e0cdf1fdfd)
(br 84
(pk 8 23 0xd76aa5de44a741a06eb90db51ec880f18ac09c19c1e9c62d74d8e0e54839384ffb1fc419d6cd4e93beccf3f84256b30c42d75dfebb06210760de1968fff20cb56d444063f9b359929c2fee3166a74d9be25679b1aafc45a6cf5ce62bc6022af8d4fe67ccb9754f15e792ed7622d2a3c24377c273545a21598e5c6ff799e6c5760201eb8b64f063c95807b535d3615b5cac2e6cef64a7168fc7ca25d75d80936f0c832af315acf4d)
(pk 9 28 0x79831cbfebf3c306627ff9b2dd50754e0e2ad70191fc874f3c3877fd65c069b9b31e4a7b7c744706b8b1e48487a06dabecbbfe9d7fe7d89275dfb84d7045b60d6c1f8ad832acc576fb7290ffc1fdab2dae5b85c3693c3e564a2a731b57610ff956cf05bff2e65fd75154dac86f8df1daed3e830f46e91f3f9d6737f423da8a9fe6483cb09e53fb1bee159938698e53a42f094cb6133edcab5ae9b9277db5c5a424f4b77e34c42eadf6f396dab3e02299e5f6ea65fd31aaffc5a8ebcaf0dcf469a7880b55e62d5fd6b85bff7f5ab8cab678d9ffbfa559e265b439a53677b2ba413ffca67073c8ed9678808c7ff2e2d42dbf7e23a456cd9ef0cc502716a2ad74dc27ca1cd2bfac1c24a0ba88848eb2e0ced67a6e7886dc6ea4f20c08a9cbae31cbf9864756c5aac8ac97a6a9c29a1d5da1393bc18fbfa75a6e37f6afb78384246319cd898d57fe79ad8c67d9e2d5d35963acb84dfd113ac9762559cb57799bebb6d384d98869ca74a2ab28b)))))))))
(br 152
(pk 5 13 0x3fa1f5dc1436c661834e5f943a0df64584dbf)
(br 106
(br 158
(pk 8 22 0x1e54e5da392486b7020f9fcd71e4a4da55d7ecd9309cafb478535e011fab943f62eb5ebf2c51f6d579f28fd34af60e1b55eab6cda9e5a125261bc2435ea083ea625fd8ebcffe0feb643413c9a89f3b369d82bf983af5eb34b37ce1330a9cc487bb8f39e7fa92f575474f9a5163076dae9a72cbd20edcf6d99250475374f8f9e74f87cfe6ccf48b7fc7df63b35970f26acb579b59e5588f25cef18d70d5b4beaae13ff7ac7c55cd426cb05d98c1ff131af69c05ff6d4b5aea7af18ffd47521d51c47909c799c48a61add2ed9ed95ec6491425a6a3e3a6babcd1ecf1fd9a60eb8fc97a6d3cea39aa8fe5)
(br 164
(pk 8 23 0xedb78e914399fd9623d063e89e43117e2f6c27b6997d37a8d9b5fbb6219b80a6f6789e6d22ff465f5350feab08b74799bbfa9c57ef767d0817fc26a1e8e27fd94ea1dc5d795a3d3b6cbf381005e2fe9c3863ffb8ffdd21fd17ca4b8092d47352e8f2bab4d5b8a21627a5da1ae7fc8274936f3c2e76b3c1dea4ff93081e76e17f953ee91cc8a4bc18763e223d174afe45786fea17349427f1ae59f347bb9d49babcec545ba131d710796691bdeb7f956fe915ae0a5b51ceb04925e9fc7ccb1ae3)
(pk 9 30 0x115e15e9366f239da42b96e5975e78f4f6a8f4392f3292fc53c487b675278dbcd3c447a2eb8d1c833c7e41f76c964f442cf55dcaf3914c2afd50fb1865b17854a6ef076332de223cd2b25b5d229851622cac1bc26d5af0fbfa5b3947652d530c86f3ace5be47293e6e1be8eabbdccb2bf59fd11e442a57a6e77ae2965b6cf13529ccb3988a1ca3ac2a1bdea6caf4b6ab75d1d5ee03458738a3b5df3947ed9e1751567a9e6d108ac4f6ba87fa174e796278280ecd24bd2b89b2cb95f68f1178ca1353fbf21ba67e983b350e1def47cb21d976ba846a4485c5a3572f524b5df21f4bcf9fc187cbb639a5c13354a7285b631ff94a5ae9f0150ae24fbc4b50ff23c46139fd0f8ee2ddaa9ca7fe7f873ea458b76d68f175e763dd68e3ca590db36769a6a7b3c54b4a19b80c134921cfe044a2b3b36c5a3b4e2b8aaecf3b48b20d47cfa9d64c2399423b378ff2e1fced35166dee3525fcef591186491155d0eb21dcc23f91670749c42378e697c619eb65c540f42e753b3ad3888d5fd1580ddb69c65cb7d445570e695eb7b4a6355bd090eabcbfb)))
(br 98
(pk 9 24 0xa74f835e73ac76824feb9e1f2d794f8c93a6c01ebb105dd561acb2d79d157cc6f090815d6e8b6131f319b7ca2a55bdc3e4f2e9114b6edcf0c7a4dfb65a6ca35110fcb8bfe75dd97ca6dbc41a314babe7c94d944b98bacc26a57a2c2dafae92d77fd04fea2962a78b8a44f221b35cf3af889ee4f45c56ab1e797578ac1acb6b889d8a84acb4f36e1393f5e41a22be3e2cc26e5834ff82238ec557718abdfa9729ad71d8ab2b25f94db6106db70e6b9536d881b74a71f0a745f374f28d5b510a4e006eedbab5c3e5dca7d77281f55899e2a7bdd7cf38512d166d5ae375e7293c453aa9c34762a62f0f18f102ee9973aa1c54f2c62687c17d3b30de9f2ac54dbe50ecbb69dcdb870deb3602269243b05b55b877a3836ff1bcc2f0d3e350984a3791603aac7505b353d4fb61bafdd4db3b4b884f76d985b3249fd6184c9dcea6f4b91675cb366071a380cc2ba21c7ca6d95fb)
(pk 8 25 0x521a6b6d70cd330bc374f61f219a6db7e2ab0688492045d35e1d6aecd83cc5c0d097cb707d560d5d79cbefb1d8300aab96f30ae903712eaae9a38f0f54c5bb1ec23ead0832a2edaaee3d065eac75aff2e33c2268355779cf29753d04b4f0ea8b48e53bacbd5b14dbf9a7c5a08fe6a3a9d74a1e9d61b63bf0d40f06a9e4b6debb2ad3e79dfb69f67f5f6ba49dc4ef04366cc2bc2b75e9b1774e56d3c81383426025a478fc4827c56fca014ee2e9f3134472716b414360d21e5f5c79ad636bb11694e05e717f18abf309aae3986ce153c9629aefd9b46a8b)))))))
(br 115
(br 146
(br 117
(pk 6 23 0xd537a462d067dc38e65a29b5aaef77ca8e3ee0edc53af0ff1730c7d899e2443e0abd0fe03349c1c9b55d277b828c6dd47017433dc89af5e8baf71e1b79b6e239633)
(br 152
(pk 6 18 0x32c663ab7419840d4e283beae2398b449963bf60ed99f3efe45ab3de5b81b3cef3b1bc1d909495456598e62fbbca876b703369389986a7f6b)
(pk 9 30 0x1760fe2d8960fec6f22253b1a8737d99022cfbc22743b0b3bb251cdf270a8fbdeeff1281d76d9ecc43e5960dfc54c212f442f2759a35859d39853ea764d84eda1e5775379c9b468120c1954da4bd054188dd0f6f2ba119d1abbcd2a15df563d80ea942b485cfe2988f51b66c3ebac796df255536f896885763f9d2cadbcef28eca598f03ae3bf5cec0acb79daa59414cef147f3682bced50d3c9a57576a133196660a225f1271fb51f64429af92af71e113787b226ab886fdbdaad73d67676aeb6df23317de48a075e14e1f112916adaa84ed054388d76bc24f6c796d4cc4b28764f36844feb78b83caf8ecb496f0cda709e2eacc53e610da5502731ad7a8c173c0542e3a3fbce4b34a2e29dd0f9ff423c81b6b5ecf312b046e9f6be831994ea33b0f9ee7487594dacb0ff1aafbd9ac3282b6f0f80de4d38c0ac191dfe48bf70eb2da9ac1337af51a039e71f0dc79369d90e660f8ec283b0211ed89e2a8b9ac9588f63bc7896fb3a3c9a90e439388f40a0d4e1f63d5e62bd4680e4d9b4157cfb12812347)))
(br 118
(br 152
(pk 8 23 0x1b69544ef94a253528f4fbd940439971758fd472b31f5663cf0ad49d1eaa2a80dcb2b7b2bc32d1fc1381f2b15fe8d99f8e6e149c263b03095c41a939dff6cb2a9d593c76623a1a950d7a6948aa2b09d216be0ff79f816ef55f34da11f0db351ec862ba278edf6109d19adc073c6c9d590d8c074f87e715c5471cdf28343d28f38516237edae2eeebfa62fb374f79d6a3b6764ef52831dff)
(pk 9 28 0x1d87403f6c78fb5f551d9115b545bd7291967989ec831547f0b3e58f67ecc4a9b1d8486cdb5aa7bf3dd36cd9c1b6a6182b6f1abbcccc794eb86dc791087c23c9aebb7b678652d1dbc2ba743ae99e702ba9dbe2e2b6f6ccf23a79e1777fd9f6c78ed9ebad5296baccb294e99b4eeac9216a46791e58977021ded43bbf4f085a4e02cee3c3a0d69366cb3d87ee9b40dfb06996e9c7ebeeac0488e1717bd4ebc3ec0912787d8d976ca0d5736bbc649475ae44f6622b6cca9b3366c4941c4b2b5424d7fd95e3f9abda7d9892dd87fcf08ed422761fcc75cc7958146cb1a079867b66b3ddeb729a0ee818aa076caf846aa3b7cd7bda628f77669b7c44f32d88beda1f8edaa278e6bb312b125b33d8183af6d9e7836af94c34fea4bbcb28be75b33cbf1fbc60f2f6f09686501de73a60b5daebc33a15fb1d9e1b6b67470045946c455ef6fd84db61f2d8cb09fd8ac361f3ecfe232d9b2b1d39f6a6bc25aff6b948db758a6366be59b34906cac4465ed86cfe1ffbd881a3f81a06e5fd9f7ed0f89b3aca694db345d9a0d785afe73567dbb475b12d55f3))
(br 113
(pk 5 19 0x32bed992d74b4c5eee9966026e999631fdb37cf2808d4df11aed42108d9c255)
(br 153
(pk 8 35 0x3ec5925a8c89e4479071f146b357d5ef14a7279d33d5d884544308890351c3a7e5bcdabeeac8f7da5795a2e51ee94736ea85f22259d08dd21b7c59612ebc1a4228f5e566d34d6ef61f9e5968b884a6c4a3aee8b90d6ecbd986e1ec2ef0b94ae98f15ed53337e4aa08acda63d9087ffd2d8ad32aec862a279d36adc07ae0f95f051fa99d13776d50dd7d12c544a2e5944f076bc247ef945decda938ef43a35b7bd2f3a4e126d6d446bc356e692bde43ab63e6d8fc3e2bf3)
(br 202
(pk 9 27 0x226d92bcc0bfa57f0b0223cc328e93f6330f8490dd98df6214eeeb81b8f034532bf5c8f35ca8ac5923f94e11e27ba72cb49479d0bbed834eb1ed99be6f0c790bddf38e98aee70947ed8ec23eec3a6f2ca2c216f87c458cfe2ce32dbc3174ffbce8c6ceea0fe43ac34be5d885146f34b6a437f8348f578cc32e7bb34a66e74897c31ff5ecd0d81b775ded8f9d751e637c9be7f1f3aee114cdb51e1fa729cc7cc109be948812df6d59d269117fbc30dbecbef3a3ef1285b74a61f79b346faf12f867f868edf270889bed75528e9f2e39a6149c421b1b7a7c64f62a816b8f8817772f8283fb3ff1b6335e6d02728f2100ce2f94ff4a628d3762a0099620d384431d14f1e62a301bfe8f4421b19e69ff74b47fd78faec0a49135388e89e2af32fb1e63470352d38ec8c6d8f61a2a6945ce849ca3ea395e05e66f88a90cd0e2f83175e7148a6555c860bd710da45bd51c5a3c674d5fb79894db5d3ca55d1628f2c869585988aeec8adcaa4058e86e3c110b13506f094d7af363c3e3b5788466d7021bec7ca460e8ed8411d7eda8ce13125027595518993f)
(br 106
(pk 7 18 0x3fcaa227e53fa8ca4be2bcbed5bd3b35353697a4945602b88c16bed513ca75d1d99e92bdb7c4e8aad312d138fe299115fd8bda729c881895894e54da009af2322b2eeaeec792d395e447308fd9473b3fed1e9f0235)
(br 119
(pk 5 21 0x7fe9d72531d3ea9c1ca66d7cbf1592da34034afb1af78df398c6bc3f2b6da8e2301)
(br 111
(pk 8 23 0x2bc620f8be1fe292caf220b536ad470d35ebe90bce6fadc54d751f5c7c3675b1090ee4f48764356c432b6a0d0eef751912def383a2203337bcfd3ee57bbe59d2df3c4a380d5715bdde73c496226fff9b3f37f44b28ef3634e3578cd737dfd0fa8d27068a6d3a7c7f3143f4b63108a91bd821ef05fb45934909de54628b3c5271ec492c7b258a9f897b6658eef911bfccb0203bb)
(pk 9 28 0x89c365d95e6cd2f29e3de09f9c06f7e35195472d786cef611857deb2534cabae1d01ea8162cfec09f63fe589422ff15fb4583a968e2b0be869e289fecfb03f30d234f7dd8a94de6036ca57b104c0df30d36c967ce026222dd6586c9437d1cd976c0d0357efd8ac1d7acf5f2d3954daa33efcdee398d45661af1f9f6f30184ade7d810e8de5bd6e7b6f964fe84dca7842a74fc278949f5cc551df7748b2bc34d7ed96abd62b49d769ffc6f874fd76938ac8b7fb3a466799fd47633cb178601b77a72de0251ee88b27397ec0df330c7fb60fee8cd6e1f36cfe797fecc3fb94dbbbf3e9024ea75e123fb348713ca6433cc2d8c923bf63cb1ebb0db1189467484b4cd3efd23b47a736ff83dd1c0b564588f06be4c25b5e70aae62a8c4f09bf6027db2edbe7daa94ec4a651d28e5a7c66dba9f1523)))))))))
(br 165
(br 152
(br 90
(pk 7 18 0x97ac8a6ba0586971fb6cc227f0a6c44b585f554b519f6396bf321db3f741316b29bc261828cc44c283357cd0f8cf319ae84c42b2bb251b0e65f427999b1763aade02b762dd2be85e669b6afbe51ad6e3fa6eaf4105a1ded19b7288e5fdda9)
(br 85
(pk 7 25 0x734f5eb95b52988e4566b660d6d8e5caaa0921a17298517625ae1319b72a52edde0d4fd93840a55116a9f9eee5384560d1559632a9fc97bbc477d8edaa1b97c956c3f87109de72b74f8ac5a809a4f6af1ece42bcfbb0ec37328cdb94a65b4390d7ea409820931f0489af74da91d9a2ced9ffc24fbc297949ec2c52979c8979153a1)
(pk 9 25 0x13889eda84c4b35aea14fa5d8f35ca5f3ca396eb0927d99da873954d6437809b2b719a1f6d486f973b25e3b72be59e971cefc2fe7813aea12add0260caa8763e0a8ca65d635fa859e87058fe04f5e6138472e5359f8c624d65372a92eb94cd856458fcc276a850e0ac6a37b9d822246b1fdd2fd900ae50e216bc1519c2788ecaf6b15bdd665c597b9d8d7765f571ac7f3720a8497e7a7c265b17dad647e95de0ec2b3f822a77f9977e1b350e09cf07f045bc890c0a6651e7be419b12e4dbbf520cdacc113366d7594fa53cceb04ab8f0cd9de7e53036cdd14bdd3e29337083d3d54eda0b54aa337cbcd9e9763158de7f0fc556ba52fa0c3f330139d8067cea7f1d6562fabc66fc577069869fb2d677b6c77c19868d4f94ca57ee59a3added60ee9423b50efe479913360d015de76591b3f8d68b2f621ac6b5dc17a434754522876d43cf3dcc18d6426196ddea1fb)))
(br 146
(pk 9 24 0x3fc6baf7da9ce5e93ecc8a8a4be9f2539154dfdc11c35f2f49c8ec9719ae1fc2c5c0b9e00bd7e4fe9f2535cb98d8f05578ce0c091986b34b2af52e23adca60b745799a0cbe3ee3c5fbf77abdb7a7d9e6d99b6319a0fa9d6eadca6433abcb12bce5da08ff67b63cba7612792996c8ac333c3bc6bb2d87f557daeadd2cff1f6ba3b1ad8a2a5d3880936db6de9b88a6f5393e4f99b1d94c18c39e509ecc49b63df679af1ec1aa7d496926b896e58db5036c7060ad75382c43ee590d25d6cef5f55c83ff3bd4c7daea51bce554c60f15176f6099da918f5dabbbd4e3f9765db1b231b73c957755326eaafb6b10677df89835b5166d28fe397faed9e2bf6a73cd09116c337d58c165f6d9db3d5ec6625f2de0b1b06fbc565fff94c1dfb92cf79777fd809fd9115a2e618292486b7315e83cef75630d94dec36fdcfe7b7dabc0f228abfc5609c7e19ae3bfe824dbea06bc67c0deb3db0efdcc48abf67aa83afee0d0bbbdf20a76b54f6527d89315fb90bd3fbbcec530d33107570d8cd9e556bf3)
(br 161
(pk 8 28 0xd9882239f42f59778cc636750d6d8be02f96d95229c2bfe55089ee5d37ac3659b6caf7f5e29f15834af67b58d737384d6be6ac1c53281e8b8894ce15082ccf8343e30e9e781b8ce15fb6fdc4a022b38422d656ae1af191caf115b03bd5cd764cf3f0d63fea763597fccbb194b050d79ca83274cbc1151d359b9592d81b3e3b1f95e47799c26b550aae5e6a1358cb1d38c65f12f3ef1ca95b7babda85c1672992588d6b3a623d798e0db621319a64eeda84db60d4b96f7b6841caaf2b6c55328f4d588425ee046ac26db5dbabdc966e17c4bb505889b3ba02556b0ddf9d4af734e635b318214a336db46936be759711fbc0d03448b7dfe65082c429bb6ddeb259b2775f834d6da96c479fff)
(br 164
(pk 9 29 0x1173d9c97d4eff11caa29866f65f06a0e3076537c90c7e27b96ee9953e2aef2cb8f5f906e8bf825f8ec3fb58a94b1eabb94be29f7392fca6f72fd0eef8cabaeeb2906e89024c70433872addd4ef72cabb9e0f2258f21a1d764919aef8d3e020f043ef3916a216df8c13aa3ca0e1ef1885abca025f29eea58e5cacf4f8aa8deebabb1da6e25334245d774384dba35aee69abd0272fd770d47a63095f2840ad8be55efcaa12c7bca6bfd745c7f8d462abfc6a6542599f1ac1389794041671ed75e63bae41feaf388b7abd48c415776dbfaba4dbd81b051cdac7e3f9b513384c5cf0af62e67e904536224dd63dd335d8c7fa71647f6b67aea7cb3508edfdf486429c1297274fdc7bb972b8a3d9f8a73c8357384abd93c494cf3bd25d303ba7d8aced4734e779fcab8730a55fe5ac4270efff2e1ac49bfabae8343bb23a66f0d61bde5d3f3e528774e7292ef23fa1c9e2f1e9fa47be90efdd6c7286fdb310a3a7f25b3bc4d0ef71354eff9bf516f0bf6b5bff7b92c6a96dadae755319b6263d073bf3c1242f5633f026fc7e09cff695e63cf2e47eaa7143f3c98d4de97b2ab950e5b015efdcccf714b5c48cd9ebf7ca7dcaa73bf3)
(pk 8 24 0x45759e2a32d58ce9d7a52194305896141b6df535e1cdbf70d5f78caf5b6eaf10676eae11a47bd7a0b0419b0a471abff2bc25e7f7fc9df8cb20914f52a8cf5c66d751af71550b3c053e1a22bfab8acbbc7555cec432e08ec46cbf31ff3fc75dff29717f8370d3d8a9552ef911ee8c73ce52967a9d7e322b2abfe6e26fde238ac22893d94b3c2b9416972cafa9f1b599e0691c62d6f77f82d2e938094bd25519bf3)))))
(br 170
(br 90
(br 118
(pk 8 28 0x3e219bbc450b36642f08d205eb2be7db7740b698aa64ef62199e7eaf6315f395775bb6c9b34cda03ae6327811dca6288adeea343f0405d34b65f63c4f123ca90aac7ccf318bd975e5710d97c165995527729b56ae2dec4add688ebb7e24bc4e6cc084d0f45a09cb66f888b7abc22d5baec26c65269410697fda2f9be029f15b6764d9bcd370f9ed0f51406bcd78b206ecde5545b3dacbda1279579c283271b37959ab85ff0b66421109baefc02c2f053e32194f2525f3d88d7126c5f625f9175d5f87f18c8b7ae10aee6e4b9e58f79aa3cdf93c6252d789c5f6a966aa72afcf6160fbabce226badac97c161b37dcab4e89f3683554eb04f6278846d012fad6deef31f99e67b6d80ac892bdde2b6de5508fcc437e0d9d7bd2e213d91fb)
(pk 9 29 0x12d49545bd71e6331def5387de77f57604bc719aef3313aebcaa6b96c372a876ed4964098cac5f6b86fee09316f868a4c8b28a6d2ded74b8c954068848e0394b5d2e9fa6fb6604b7626b8fcf9e6579de5057b0a9d54c464eb0eef6bed9e29b8287cdf7f478e311ba16d68b5ae0252557b9be1b420f84aebc54f34cbe5d3cb566d50becb4b798803f5db35e5fde63f39dffd286ae19b63bb00e978cde77f55e04565dbefdcea333e3c84df799b7d95577017b86863dedf0b53f7ec6f7f302664a58cb78ad77cbf27991750e307ccaecdf6b8cdae95e1d5de32f6ee57c4eda977db13c975dc4797ceb6d8503eba44874c8769cda2ae3cb41f025da1037f26345fb209f66d5d60753a497afbf311bf79a02aed797f5f94bb5ebcefc3ac46e911e497979afa93b5c8a6f90e66cafe53cfedfd9f23))
(br 85
(br 146
(pk 7 18 0x213fb9854e678dafc454e27de0d9cc051389c65d0efea9f2d7677d090e1b55285ee569f2bc971bb21e7ef1b06fcd3e2b7ba8434daac84df22aa1439851676774ea797c41f362bb1ed49d59d5f8a6bc3b3237ca9973e0dd92bc13e7de65dd01237dff2a1db)
(pk 9 26 0x6fdb578887d8cc53e2f98fe41f51e41db36969546bedd796ce52ef5ecfa712ec4d7fe8aa765b52394d94bb9db3d3e60f5e3589c352a9132708db551d82884da621f631115159e3763c46ca70d798df06e431d20aeea3cbe23d9a0a039e2098af7a69c47a8f368d56457ce5d910a5479b5be6f06b18a3c57cc52c7ae9a66236f55b33b5c46a890d1b7cab88d4e14bdd847fe95e13b20b14799b174aedaa336b781bed50eb81a14782de61aa17875cd723c640d5f674bc337d76e511f07bf0ba73cbec45e65f1536a858cb4a706ade53d916e7487c23b16792e1b509b2b349275835716d5e0e6d11ee55951e2906acf861bccebe228f5d974249d2f6ed8ba43e252af136229cf508c484bf5a16f6fabde22d6d15069afe645f1835135080e9f2dad1eb8b5f163326bb8433fdf9394df313c8cd97c3ef37d88c4fde0ec7b52d7311537d3e49eef6c3e22399b7425f1a834c1de67086c09f2213e4a445c7c8c732b55c35d99b4aa1ab0714fb8523e0732cdd2a5ee6f889b4ab0e07d4bec46270ced8aa7de619e53ac3661385768b))
(br 95
(pk 9 26 0x97fb83571229d6871ab3c562a320ec3999d7068657d570d52f1a6d93845629f725f9e16fbe9cef9b9d4368b8eccf239667b5dbe16f7f989a7ca73a82b2be84964cdaef5caa53df8a7dcf35b2f71e0cc120df94ef66d3cccdacaecb26a025b3c9d92ef3279a47b89b7148cdbac33740d1bd9a5fbad377c9167c0d49c075d3093f648a973dcdef96f90e1b2b06c335bbe5741b3e4cc497c8675a6ebb2d8d4af41b3ae5ea08ee5c829b9936905e7bc1b3bec904f6ba75cf8ad4e32792bb607d4814ed8c8c82a71ec7641cb5e85112fe4ec786ce170fa35eceb26d050c6f82a0afc8420e58d96f0163d7c820a456ca051d8ebcbd86d4ecf63cda212a8eaee82221f57b1bccb6535a41d3cf6f0af93cdb875f49b29257110b1c2e430fdd19682369f191996f5c679b0280bd4561f0cfa4ec0da70ecd34a760e9b9b6b479f363110d93c975c47585d4e9384b1e7cdf89e8d2299774795f152f7cccb2bdb36646edc129edc456cac66f88dfa3a795c596add8f5d2184c92cd7c87c44372ec629a13e62fef5be41bb1e57de1ae25bfbc2a5d02938d72d8dd787cdf2fd96b)
(pk 8 28 0xa714e6f05b6a95fc1484e435d6782d6eb236132ecfd29c2fa538aef2f6cc09db53a28a7fa37e1c4bf6ca7bf7db3c56af321645fad8abe44eda97dae90f3e9bb959ea157b1dd92ef91972b66c645b07167d2979646de61dc397ec1cb3fd5dabf5c45398731f36df297c10be733cc66cbd0e243b590279fd8a4a96484db135d67b946c3bfe8f39d9925ea722be5777f574642d43960cd455dbc2f0d42d58776be587c6d72c97f0c8a0b7289ef4a08da1c88b2cf379b66584526fae8e629fcdf67910bfa2b015d3b630fabd9ea10d))))
(br 175
(br 95
(br 146
(pk 7 18 0xa7eabb91f2c2b2d7a4472cb1b32edccb322df7130847cf25d970e32ca76b0a2112ade3e2d95149a9d4cc0f851cc12dbfdd46a2bc65d2f8bebf153bde30d27195e88e379ac1a1f5faef9f0cb6e7cd3f26159538da5f6b0d8de352fd497474a8be9482619adc8d572829f2df780454d66747)
(br 158
(pk 7 20 0x190af706938260da717d4b595e767fade419983da9c1a8f189435cb99cf0ccbe42633516cd60e2525667975aceb722d953fc552db5cf89e67a9c5513cbeb76b28c49694e3f5b33c667b823bf312f4e524b1f8ced83ad635af96ea46b3b251f85654ff2902359294b91ec77e61d0f83c5858347)
(pk 9 31 0x97b750f957a38678aa43da92d1563b21df7afc9fabf8279aa964a6b62d804ef1e1d6e41a79adff9c510e79052865f29b9ecd58858c3e4a2a3b678fd9651e0dd03565c23d97de911d715929a5b678ecf9c78492442c61f45c1f25f54a6520d79a9c36f93ccb52fabc4a8bed9e7966db557711e0d0110abc362d4569e5dc1e298daf35f94e5f1c19fe3d9cc37de2dea7190da7c0dc629cbaee4ab24f0772fa08edf9a387bd579826eb5786d6483cb32f6d7772d67157ca6a7145d640bb341a51dc9860aa70db2dac3933de2dfb9b37798436af43a9d17195c5cdc9b9a8a68c74ca569aae2bdd64535e96393367f8deb20d20a5097668b99087bcb73e579d341cf17d05643f5b2a51cd60a7620d484d9e086bc1bbd2d8aa2e0d6b02d91f8afcf9473b27eebbc7c5316efd6e690ca519a8e69caf4b149519b26f9e3b220d85bdadcbff197e5df34aadf10fb1a8d57117ba7c5274d3e72cb32635b1b676610f9748b52da08e61b6315a7ccd85266c0aea7b23da08ecfc74c5fbfcf0eb529f708a7fc725f2ffbd289547e28132924a7c84e556f88eefcfffc4a3bd888fa7fd794c15648396213edb5cb9d)))
(br 90
(br 161
(pk 8 25 0x12fb31290f7e32a3ef3e6e97e564bb6bdc5f72778376cb6a79544621d7d068bbbd74aaa792cf862b5b62db69ff38ab6e6cdddc12636b11cc7b35b96c26db2d15524463d937947cf50688c5574d77113660d5bb588408aaefa703444c30d98f411561c550d2308c5fdee1d6aae475ad0b35b92db7d397d0e6d095b106254fd411d6fbfcc396d5d32237b58f669d311e1c5c5dfbfaa7c3d3adca612f954dbaf77897c3986c7baa0e30e48fb35b887618c59663529aaf66984f9d9ddc876321b6605d2777ba9269c1244ef0da1)
(pk 9 28 0x63e508f1e4a6d556a8cda09b7d5ee213d80b55a709366e8e69a9e2aaf8c553ba88aee78b6c26f4966c9dc1af7a11aec9d3284bf2f318cf79482fc11cce442413f162ea9ca6719d320de98cfa0d0953843de397e566f73952cea1f7798e09ec96a4e5314cd8aabb3e1092d6ce80a0b55f3af03b955ac42c6353d97c6b194b886d274389be91afc309806c9e24a3597dc9b7c108f423ace436af2a9d7da068fa91c97c972a8aa95b609758a6a904ecc0e27b2add0496b96b31869e0e124ab628e8bcbba83494aa4703ebfc53197109b5959d0a5cd38146b1f13486f92588ea316c767c421901a1013abd54af0d0248eb43a530e1547c87f92b01453f287a3a8caa4ae46b7ce33ac361d0ed1d38257104bdf9919f229593e5eca7a4e6dd293bdd9a1f9f8702c6c23a707c28a6ee2d869377583b9106f192827df2fbf))
(pk 8 28 0x6db319bf11742bae5578a3c1721119551ce33198a332a96c362387d4e52b2542afd9f8a182551d5b88e1f6cc97525aa7cf09655970ccbf7294ce88abcda5550c10ee7b1e19fb165d4b329b184c8b97a725069d99657b91bc3b996552982a70e63e2ab94fcac29325506ae88e4a2ae54f8e62afd9cabd9e04458fdc265bee5e1cf6378e41bcbc6a714ed8138172171312e14cb5285cf653ea4b82ddcdbbf4c6db1bc9e36cec374732ce47476443a12f89dd904f873221caf739e7300bcb3d8df2ea38f8757ca72a51c6f09df6fd260eaf59399f0ed9ec214ed86c343b39194b2f1b3093f29f3)))
(br 180
(br 95
(pk 9 28 0x5db5d6e5b157f882435f8294dca5cb60d7551a9658e5ac6b5501c113a586d767e1312d0dd57e7a5ceba348b2abdc66d9e032fa4c586ff4891f9f1229a43f03a655920ddeb237a98a6be36f44f0ae422980ebde292e2f9fa2cb26fa18071cded1c37d6ce435481a337fe1bcbd734e16d49a51a336ba5301c64aaf0d4e352a14c5f53c513d1a723e6cff54d54bdf8a3c4adcd21b147211d84badd836d72a5f8aaab58536b11a5b6ad2e41a9a95f8a7d466d7a43cb04aa7de5f86dadee65b91549e51ad2fd6c3529b225d1c39a399b1ec846bcf35caba674726b778297d8f1ee8e43f3025484fba3b63c070208fef04dd843d590f9d52615386c491cdfadc77de396f9bc2fb959b1d56ea40baee696321aea9f2c3b39820137d8c76b78e5978f5e876ef37d963b849baab838949a6af45daa5f14772ef0d916b73497e4275270ee3daccb0d606dca875963259b0eef77f8d4e5283b6f8dfb50d66bf78abdd4e211d82876ef279a4eb1a08695e1227bbcd3cf32cd665aaa8eff26c86c78355eebe72f)
(pk 8 33 0x396de45fa848df5b2f10a9ca4173cb607a8e24e990c8b632d3087d9a9bb8aba5b29bed5ea72aafce92f320a783cb10af5b51913e5e877f5057661369141a4a761deb8d70163d5efb5d369692e5b18c84c1b64724580af8a68bf7ffe0e5d33a0b291ca50fa0db532e9f94379545a16ebe614a350e89dd49b5dbb57adc9bb5cec95e6021dcfc7d8e7a8ab957f04fbbb29ec9f6aa212fd496cb40f6b88383fe4d2c8bec67e4a1dce991682ff2e8e96632e46fe780bcfc20b7cf72e52772f82c1a9c7ec8a1f2d1db2ca54ed7a1))
(pk 9 34 0x3188326834765b2099017941a7fb33a670884543e1368ef080a22f572a393f7e3b1b7f2f58e9b9321f069ca553f3843f3d9502b761fe5c6740c5e50d93675f61f1dc1cf28e8602a8ed7d99860d3336e9c19eaf0d8fdcbd58d27d9a35f2769868720f044239609988bbd85150ce9d643ef0e583e3a3fb706c26a2b3c3e4a67ecd0e32e0cf8568e70b7c7b27ce8fdf6cf630b7db2d06533a6e46f0681694cfa7afcb632395a62254b9dac81a311d99ac8753b3325b5d7e74d650be58de4270ded8766f90984eb4e1973e74ca684f5539cdfa33c66cf6b30e0dc64308e8737e080dcf3d93c05b1e7853a9cbd61b53b1829d33d27299d37ac147ccf390532e7edcc67d85adca607b5d6475b654330584c8a32b20ac62af59cd1e5e3905828e5be9b88bc6cd4396afc550d3c43e7f6c84ce54a39325feba9ffc187ca3304b66f8dff4976b4838dc5314a63974d7e41cf0f83f4e3ba1)))))))
(br 153
(br 115
(br 179
(br 152
(pk 8 21 0x9eabdf6f73fcbf2f2a87f472cf2bbc7512ce5db1c5bd9e2e2fa92c99e82b4caf596b31c66fda78652a397cd6ef157564b4fd62a15f290d843de2934cabfc625663acc7bbe8a32ad74b18ea58a596bdd95fcafb3da62aa5931c6c57dcc706b38ce592b7f9665e66f3425c70ab5bbcef4b32dec0dead4225ff8b3966b5d211addf2659336e5227fbbc0d12d57c8cd8bff62c8695a4caa9f2bcc5ac1b7dfb9dfca29f0818cd2a3f31cf)
(br 159
(pk 7 19 0x895ff629ab880e87aeebe81e0a49e506f25b23b47b7587249fb95f39a5df0974fb1fdcd365ce2ec729c6bb99ca64f3e398eb62fb14a7714ed2da8c32560fb9bed9a76894fd75cab25bf707cd4b9fb4b45f63b3af479ee685cb407fd9503e7e5abd35a91d54b17907c793793867b6a8a99ac47959b2777f8d41ff926dde45498899b)
(br 75
(pk 9 33 0x14634e9daaf700eedae6700ebc53322cade7e4b36ca95f9e14f57b5b3438a4d3a7468d3790074f5e5931de5da3cbc346b6fce3232dff4e4465991f5d0fd5e037af3c28af792d43cd36b8cd98ecedb2117ded36c7ef6bd78ebb7faaeba593368711b64737ac96336af4acf0fd9c6701bd6bacf294f92de25392d743e22f3a2eaf2d4f8e6677aee61f952bd54e5d50bf5e3ce388b2223c7317f3cce3f19eea655ccc98e39abc557301a2e1b8cd94a7dfe6a191f6bf4e30a55d9798e675dd783148698fa2a5996afb3c2aa71c96b994fb6d6b2cf2a8adb4d47a62be4a6497850ef8b58b19b6abdc8399e3e4f5e7579f7170ca2ff544e673ce5f29f1cf3f518aa698fb798eed49bc253b38c7427468cdadef234f5c43da67901b8acf1b9b6af0dc07b16e62bfcf749e3df3c3ed77fbda528575dae6afa1)
(br 185
(pk 5 15 0xe579d8f579299ec96a17d93607a3513bd622d7af)
(br 89
(pk 8 35 0x39aa8abb6f2c7109ecf59c2bb6583557f34c0f6a87c65fcd61b75365598d56493c701d0e5dc34057078b363a5ff3427a1fe2c7931d66a694033a8c87d030577859e98e7e34e5566962dda3fc1b1a9b1e6f4250d14f347c03213d8f2bdb987840d66c7d7095e50baf5ae53a9f9c5348f12a7c731960d03d293693c7309a6f0c5c339ebe0d9528843e64ffef24d161b35855a751d917cd49601eb96836b22faa88f5192da635e78cd911d617f685326d9a210b35f85d734ad53d81ebd1f466cb5ed67c4e1bfeb95464f62b6d97c1b5924d9a0d0d84f969ce54b5200db17d4db6fe55469e466daa62968bed3626398b38730189ecf34c9442458a57ac457b79ca397fdf89de44d3a73165a8c8b4f955ee5a2ba1)
(pk 8 29 0x593e99eafdfa1bbce53f78a69b38ad590d6e8d00e1e33b2c07dcc3286ef0d3e35f58d32109eb98f9b687bdd57f1151ba80c975ca71fbbd49d50f1f4a573e1383734ca787997eb5b8563f577bd6abfa343293627b6f5094d43d7d258cd8b231d2fb936550553afaf513bc2dbd4285c97731b7738f423434928bdfabd78513a182ba7521131de5423e5977dd967ab3d63707fbc81897c1c8d2a19407248d513a1f8e53ddbab2a87c96d31a7aeb339411e521a8301dd51eadcf38fed17c7e6999d42bb25942b5ee55cf31))))))
(br 163
(pk 3 4 0xfda6c8440d6ecf)
(br 113
(pk 7 22 0x4bc0641b2c321927a9c171dee7dd095402bafd794374494983597caf23cacc2a077e5c73f11746ea4526deb018299150d955768b9667b5d7b91310074ee574d55c3716a2126d17055d77f3d98a7d46f7a27d8fd2f2d676ccdf)
(br 159
(pk 8 34 0x20c2b4ace3b6de9efedbdfe2796fe75f4f683cc7434398e94d661be4e506f74be673107d287f0e77b37e542f27999e4e668c3c77282c6977a964b256881fc77b2e3260add63915e99a2af7590a82dcd8efb6f98e358fa8be4a6a4d271fa4823dec749ce5b22a1ba84c415266b0faf69c4937d74157aefe93bb1732b2fae2beaf49b539ec265399fecfbbb3eec96588f36e6f862171cfbf3978eafb7c9da877b92af5a527218bbcb27b3)
(br 152
(pk 6 22 0x579a9f62f6a4e8b9da67043b50d0faf5b35d2ec2e5da22d33b344545ca1b6ded9927ef73034291aba3f057b4aab9818cd01ae68bae88a5fb055b5938708ae66389b743)
(br 164
(pk 7 33 0x492d5916f7f7a5e70bf94d2cabb92a0df29372a1e336beaf51e9665331ee603bed0ecb173f3b710c7c10c496f4934ae68b85fcb294d257a5e70faed06bbbe4f69301d7a875b83c691b807a7c6a598cd929ed7662bd434994ca6bd2218f887f2248dc0743b2d1ea0eea4e5b)
(br 175
(pk 9 27 0x11539296c279fd41c755f120fc2d7a8c22618c8ac0c1f4901e598dc5cd2c5c125a2dea58a395e765d7a8c569cb987c963d2e61ff314e9f096aaf94e06539914ebe1ba529d6464b4a896bc5f5386f1ea9e591942bf36994e249f9b55e9f4bc65fece0cf0764ed4bdaaff6da9cd62a0325f694e1f2482bda6d751d6ce53bfcb31b95fcbdf8e79c2d672a15d52cdd53e20d6637384e1b966ea49ef016be5ebd50a17ba1dea2ce7b97ec8cef73f29f66cb304d64ac41b39bd3e2fed867b233f9f2c3f2de5037b2095bddef772a9d49654e949f2cd7bdad78e0544a5050ac7c3ff32934caa57d3bda675e8154e5579c5c2a4a22a2aceef6a2eba6772bcd7b9685d437319d07cd1fc19ad44418186964883be590caf3523ddbc73779ab74b2b79dfe653bccda32034f8d5768c21a0d171165af8468da61913d6596ef4fc390632542bd7efd79db7ae84ff32b13f06f3b985be0cf9a71590daa9f671746faf3588f4d3af0d21be4afa31ab2ccb9f107a241ade799545d7329d9e17394c2b8b6f6a9065407ed00e846580c6a01d95f49601b340313ca942ba377bda67128ac24a9efe65199c56e8f7b98ad0f7ffb173af34c6994f9b1)
(pk 9 31 0xf72651b98977f0d986cb117980c77b3acdfa0962ae61ab4d88bd5880d05d1743c1483889867b3d3d56510f5f22fb55332ded3536a3e15110fc9893133f8e34c35ee45a8c83827a8cb55de1bc777f0f9ed0e85d7ae54a658d25f715ed315ca6d7acb5b7ba94de7c742eef59894b3bb4347aaf07c62e33baa7de62fd128a7c6a31faacc5608d3f9bda0675dbd0c517b86aed733ad2766945361dcce8f5e6af3b7bf85fc8ba9a83348870e49fb012938cd8894d26efea783df63bfed17f32ccefed2bd65a198a3d57dd12f5f5b1734bcc7628abe977efef979d0663a981a928731c7d7a63bda15c629f3157335bbd4e58b31fa98e92be9ede75ea0ca65350f9a938b7966ea62efe63f994d5ea0d0e93031fd29e3b95060a451eaecb6af5200f186d225eb8e8663bda0c0749af50e0d5d8498a3d2d8dc29c0c17c0ccbcd30c65a78e2b3be68dc929329c899a3e77dd24d2f5d6229fcc84ba150c0331577955e8f4b71a2e66691777f7f857787c92354f88e398f450ba1a3d5d80cb67bb7))))))))
(br 125
(br 123
(pk 8 33 0x1d5b64abbcdc756b2c066917b2624f1e44527456f275296d90734c067bd512e493dbd63b2f1f4261baf4a7fa1d8b990b5e79433c94c8b46e3e2a7ea69bd6bbfb3a98b6ca46acd5dc06e50a48b34eb551734ad9d7c219a397c6dbfd26f093d34cc92a8e45bf0aa97afdeb2d9967062645d2f26da9786fe929c2e551fa8fa4b9f28efb33fb8b4565f72bdca9d7661d1aaaa4a5f158b7fde4b63395157c2a71e7dcbfa38bdba8b99d47669a47fc9a0d74946f67b2cce2ca6af255fc2f72f89977663e7fd7835440cbc98f2a1ba8e4d848ab9ef5aed7e8733bfcb6d9fd94cc4f6af0f8292d7af0a4fbf87925f2c3b88f26cca656d48b6da9e3e2d51596ca67b0ac0cd2cd5151edceadf)
(pk 9 34 0x1bf733db4aa22a27bf98aa9c33feb2938165e32979685248a92d5e1b2852b1ab945a8556553a7dc531d4f018a99ec8bf8f037f7714553e4b72ae2a719bf413534aa9313e332e2fdb72da9c328b228529d66f45483e50fcd4973a9faf87e1a153c92df297ff45f9317cb6bf15b954eaf59133a0f9d57eb3a506621f5b9d72f77f78669188994f9319ff19c1ba9eff22a1c5b2f0abf4961575a4d0ce5d99bea4d64a05396790a131cdfe4a747965b58f3743a86698cf4f10bcfc21ee1b16a1def64c7ffbc2a506efe4b79bc96794c71572a1c04fc9732a7253daebedb33dcf74fad784af624d9eba72a92e965b952aef099255d3a016bdb29e32fb597ac06beaf5b34bdcf4d69f25823e13a2a5993c03da813641f07d9d0ef2153f0a9d0ffccd61d3153cd2f33da583f671d5101255df2836df1ef2f37c7e694fbcc796bea0cfaa9f53d65fe140fefe2592f2b270ce56e8f2f37cfd85f4ea96680ae92bccd7e1092576747))
(br 165
(br 183
(pk 5 18 0x1bc46b7c7f6e63c3de15381af0dda7d17526d99b3aa2ea53de4957442fb)
(br 117
(pk 5 19 0x2ac7f85ca94bafa938cd98e7edbdd5dfcf6ba556cdf6978e6ef)
(br 123
(pk 8 25 0xa33c8ea5e535e9ba7d6e87804f680f7aed3fae392b27d544bcf3ed37a7152fc87fb1d32396bc96cff081df95465fa901778775c979bc97950092f7ddf990ea5ef64bc3bff371ce7832752c88337ea70172b66d75dabd6c87abc4bcf396eded6cd4e5b4dd7e76fb83b04579d795b87d63d4fea7579e1d7b43d89b341107d7eee85344df6661c143f5499af6fdfc7dbb4eb9e1ddaea726c51bc91589ed75e1a22bfa8e4aa1e5df08a6dc5375cf14df41397823d41ab8b1f4d22df6e0abd7bb3d750f1d621aef0a1e2a1372bf43aef1f2710f3bf6df)
(br 161
(pk 0 0 0x0)
(br 166
(pk 6 27 0x5fc76ab3db513dde5186d262357729554bdd4e978e663edb6a27bbd056e33687b5fa92b6f26d767b5d)
(pk 9 34 0xed113dd8f299fe5192ca63f088dfca3267a2a156f8cdbdad7121c8feec440aed726fdd8eaf2dc18bd71aed8de6b498c84cb2336f91ac288e87973abbf54396f9f85309d715c706c5bcfcad761a354f81729a2384aee2d4a68bb1c0d6688e450a37865ac6f9ac6b06130fd07270b87e414baf62a48d27854962bd4eb9470f7f53e93193593d1beafe528dae87ff896f089af8567847fde19b4bcbcb677ff844aa7c6ff2823df4e293214f86bc49f5c70c4ab5e9f538fdad0f371ca1e784fddeb7190371d4e1f954fbe46adaa07be5eed7336ed3a4a1daa4087e2bc3f0db126d0e8d1c1c3f9bf84136e2a21cfdbe7b9f2e6ec2a7175de15fd914cff6fbb43926f6ccda90ead6b78deb262b1fca279d13604122a9bb949bc73c33e4b572dc6f846dc6453d55e75eec7a4eefe97b1dcb9e0892e3dfe3f579ee1bacb5c4d3ce54124dd0afea1bc64372bdad37298377698a3f3953807fc0dcfa32534b8fc56728d638e63b4c121b91c75c7bf2fd5e9311fbcaaf0a90b2f5cf012be88eab954e4faa771513966e50dc56bf7854962cad452ed25678be54ea31666ce8243120e2931644e0eb719b6c5962c0ae2b253b4ea3d7561b9654b79))))))
(br 175
(br 100
(pk 8 26 0xb76752bf0a58afe8d4e293261117aab32a4b314b44f3f2fe84523f1579cc293db0cd92f7e67a39b653f21950d39d2a8a7c21d4fd2eefea7784aa615089e505742945fd0b97fcdb154dd4702992502658cd788332498f984a6b343ba8997667c51d3ec73a51e4c362ae5012711ddc8eff7e9c87fcc72c73ad0bc2eff9e394679f6d966d53a0251e9e33ad3692caacf7854374db16b919009f4da550c951c8d8e79432f30ab93f19f3d4e153ae7afdfe5a1353996653e1b011fa513ee4ba65b64a66c9633d9fb1058f475fa0a6d802b60df2d8e1f33bfc284c9f594a69ca8a8e9303bb74f7ea90cf8e6d5a4b9aab6aa32e1d376393c94bf07d6dd19d97f61cc66ebc43a9e5c3e61498354426fb2d578e6324a2b9f2f)
(br 90
(pk 8 24 0x1461a94993597c3a5206afe38269e0eb598f3e1d27b1eb40572da116d42962fe87c229d4a2719b53dabca2d2d92a7ce409e750dd01eda64737793c59b4af499e3067080a8c93e574797cc2c7bbfaca9e2de3b8538e5a1aa1670ce50d7d3d1a336399f0351bde2fd6eda6e51c4528b5b467b27b69caf3e92cd7f61c851caeba98d1cbedb037bc3e8314b58d6a696cb34faf526f0f985f4bb95f6740d670ca092ddfe846b9bbcd545f50866ce8bed379ca1bf14d78327452cf475924c67af51a6eb3de49897470fcf8a5269f2fac9554277a5ff452ef2ca6941509daf1148acc52fb62856888e59fec25d39f7de1a4f8c4b2992ccd26fe2b5957a2ea78cdbce0dba28d4adcb71c19a13136984feb92db1d641aa74b2f)
(pk 9 26 0x96d5837d1d04971f32cb22215386c56a3b6d2737150cb392f6e307149933651ec87d19b4fad8a48266c54ce533f1df425b98a325aa4be67ea50868966ac54a6555bb580dfbd9c5a3a7e0d099ac2ceea70d9cbbc958f413ac4ba8be77d1a5c036e821569049916e8e2f9689856fc1aa71cc718f6e5acf9e0a4a7c5015e9f442d528e09a4da55508a52c8266d9f5e51d466bf315e97320267513694caac7b2cd59a5e62fe8ca8cddd064b7bcd74f1480684a6b49564aae28d2a71e3a6b142a655194b14db8439e4fd0df1c53aa6d28cce4a3a2b2f8c9516cbe66c33d0d3c34add4fc7a8c73368d5570e949900cf86ecf47ad527f1ca1ef28c66d7e6e25c9bafa91cc4235ad92b6cb5444f6992e11322b04753362a1f63bbc945b5a328f5454fbf1686f74bf284dfc372d99cc9b419bf5a522aa78a5a4738ea26a96a9ed611b709e3bd68f2f)))
(br 190
(pk 6 17 0x1be38ac7aa9189addf7a292a2ff28e4d70f14d54ea4e313362fceb1dcace1dfb4116badd1be86f3)
(br 100
(pk 9 33 0x4526fe99c559ef3bfdb6f8b7c8cd9499e0898b3d772cced090f5f047c35e290219b6708bc2531702b3fcc3bb6e4d75f8abfaaf1599c47be466dfe523e1d8239d9859bc2026d415fa1ef333b6a443e7a766337d48bfd9751475e763d7701df205ced7d9664b15124a327dcfa2e878b79493d9866db382b7a3876d1de1415bb6ad9a1bc2598c8cdb5ca6bb4397c54aa11a143dd53ecf7267c70d2e0f6f30ee531a6e3c36bf50bbce4373965239db410fbee4e28ecea14387cf662b70eedab6df25d51dd4865b2f94bf1010f8cdc9becaad21ecce33269f155f4a431bf0299b14b398464544f5d57be4ebec2d554d2824acf9785d5a2a9f41978b34165d0997e15b97596861f29a20bf3b9632e557aebfc899c2345f69f6cc63b7643c2a1225b8eb3d4209e53dafa298498adf1e97a2a1728e66c2286e4337f6a7418287c09b3dd1fec897d7d53a17290fb6c168897ba87d7ea172982d1b20ba9b228bb7de181722fe7250dc8685db6fb5143e583af0916d8c342bf7da0d4e1f59ff1473bf24bf6b9a678296e4b47c731fbf94724c759cc3517db1daecb3f)
(pk 8 29 0x14772df1535ad34a0891bebaa675cb3ae78f78e3db1c6cc7497154e85e0edf12d92a8d4e325bae5f634bf878a6bdaa3e853bd43a344f7e2324f435dea356a5b1d9e47ac732efc4fb716f8f64324231c4d1cd72a743cedcf624550f410d8eb38979ec96bb4734a8d04a6cb678a9ae822a43326b599386965a8d9f2731ea744b775155524c11ea9a3797aba5173aa7d1de941709c731089eaf2a99dca5ecb1516f9a8ae99b)))))))
(br 159
(br 125
(br 146
(pk 8 23 0x25976d2ad7e187f6574263adbf157b6cfb118108c1897db633b142f269108496d8edb0141b10eedc2b57faca1157ff236396d8deb1e58a90a588620687240264b12a253c96e3d8bbf24b3b05c3ed96f922fc11b6ab616333bccc9312faec45448a1f30ad1e67252a20bcc9cdb3e4ea8fd82afe4ea4ffc23ebf72e28308b0dfe4a51e0a87b23352c3b35542047b81525f5fbc824472720a9e454f43cedaf25b5dbd6526f8eb1cbe63b155815aad05278705b1cc212bb2f9b7eea1fb1b6a504c543923276d761172656fe8139e2fb2298446f596ca8c33b68accf83b313e4a8e987b6616d4948a6712ffce7b8c462b1b3ec44ec53d0c9d847198d165b7ad645f1b37c139231f36b)
(br 126
(br 118
(pk 7 18 0x2ae525a9e923ad9b1c462a22ba62f0839886ed2e31605c6306a78d46ca293ade35b9e70acc57c2b9396f2d9c2af55deb6daacdb7289854be63921524d9318ad654f2ad922a2336d899)
(br 112
(pk 8 24 0x15ade9ba0848c9d44e3ea9e356dbcc5b95a90d7d60e89a09c4513b346a1f2a1dc91497e3e29970dbedebf70ac13bf7d9852c5599cf7f5add9d2324b29ac930fb4158fb2455271aa48cd89c8cd98108c32ab5daf0847907f34e84db8844b647bec7d89534df08fd9a4e73d79dd085138ee5784d9719231165469b8c31f5416f75f9d7e297118d4c6b61355c09c42f598cadb61ae4a5)
(pk 9 32 0x62ce33dcd3a9b98ac816b7a4eab9aa9656633ea0adce15f92707cc6ca917557f641f58d254b34f0d44dd9805b6654ceeaab1cdeb293daddaa620af08ed5e043155afd8dbe316305754389abf24befcc0589aab415b8faa7bec2537015f8858e26016ccdf6a8d4478e61379ed8d53aaf1f5b6612de3553c960223d57117ac55261337d282694bcf192cb9f6d5c9075492bdabaeafb0cd268abbfbd69452c526d9a4ef68373163c09b64981ba09a048a883e22db43bab662ffd82ca5ed5d05795585608752c3ee48376e0aa52922d5eb2251b3164ae8ef18559d1db5527110da0d8ff0904f5a09d15685c378e15791d948c7f5f84636e2e9d06ca8546ff6c96716f8e753a6909b35eb2cae286e02fb255d53c739718bc29343b1eba024b53c9b2cdd40bb3f3f71195e338ecf29b9d19d8a9ec6636398ec548b63b8f149e4abd985b52461195feb021dfd95e055fac9d984e70d88d4abdb06a5768f2bc62b6d9e485d6282bfab92c74a99)))
(br 118
(pk 8 25 0x1d69e2afd414df3b442c717544e67282a0bef54bafb225c33b54ee0e751f1f4955f575d3b724af356ea292ec4e82facce91845119dac7ae86fecdf93e31a47945a098951d41111e16d55f8acea9e622fa63d546ee31f51749d6c7525cebcbecc9044c5f632da5adc119d5254f1f707545f2a7d9be442393988d224be42277ecdf15138c26b7bb127eb647da50eb0d2622c7bcc9293bda2305310f8361fc73188de74f8ca177b0ac94c6cadc2a3af5a8a4c443b87c260aaf3698a9d8e231aacdd1fef29f45c2632b3b337d56633af288db611f9adc2663d931dbe32a75fa7debf081d31098dafd6ed9f553976da1d5b04fd611159e4c87556c91e4b2ab5f394932724edf3b)
(br 106
(br 158
(pk 8 24 0xc919249a95fd087d3a29f0bc9925441b17da3d309865b5587935c6f58ab4a2adab5e0e9b7ab746342078fa52c76496df6c6b72acec294986e3e8ab1aea8505f67d90afde468f28f7acb63b671e733bcb258d2ef9b25a0b6bceab9499c09c74860387d7eb1c9afc636d3574d36e5c3551e2687360ecd36d84934aa7127e93e416ee491754fe9348f8d21f6182bf98c3e796d91e25cdffe5)
(pk 9 27 0x1aaadb62249313c829e12ac456e6f04d4a08ab1855cb261244d9c7f4ac97347a9c15fb2f83984962acf2a125cfa1ccede10d4b6c6af3792c5529f2b364ee4b90b9ac4e0f9e5779476a7d7c44b57099d4de6145c68f44e22624b15930898856261f65d9c4fff8d4532e2a4b7888a5c4de93db08f5c4459ae551e1bec9d015c9bd6268d5062674f1327341f9736bbf856c209bbfa2b6adb5945808970963edc79c08ac9556da9b66f366c4cb3308fa66fad04db4b156744b7acec9f01c936ca8daf902e87673e437491420476db1584d161248a3b9a92e0b09a4b424949f186d39914548fd8da2ca16eb263ea1d75e4b6a718fb828e92704793effeaebf7acffaf3ed167fa852d6402559d9fe3689ac9268b30f28f23782b941ddd40f349e79380ec993638ea9e82b3b60100dd1db25ca2ae4d370fa283ebc93f4f9724c79ffc631592bb3))
(br 104
(pk 8 29 0xd211aad42b708fec55d58f7b888de7ae88472e1182f91f612f392859da37a4cf6098f8abb71175728abdd058f1d830ce1180aade141ff1163c3bf6f78b8022685bed052edb02fe46f51157b88a1c49eac7c9c43be4ba58de163d26f5acd06f3aac7447ff7b8aba8de7699b44b2022b157da5ced4588dd0356b31a76ef5bc2785f6d9b4b08d2be40763c08e84647631a3ffdd455ee37a8da3c22c8d2e51ef71bd6e85c54451392e3815422690d743bb6afb43b1c6f49a892889251398ba9c22b920ab2313492db43b1e1ddb5057dffa5c6f3cee5f964babdc576605c2fa2d6f)
(pk 9 33 0x752d5e0c4ed97ad56596d5fb1b249251592a398922a626aa10174549dfc36aba1c9223c3e62938d4732b3ed64c7fcb21feab29310fbbf9d625459c3644595784731a9dff1d167c63fb84aefeabb2223550b19483f0b98c8e23cde2ced84855986a204eab92d5e6defe87115fbfd28d53750b1bc4269865f784074105baa4e620a873d87f543acef31fedb2ae3cb0ec99d5651431570e22f584bcc37649254204a27bacf7f9710eb77873592674bb1b95ee1b8de827b0927c7d422682924453731da82ad574a4bf73696c6ac90dc258d421dcbafde62ac542542aba3d10f299fe47b97dfe831a986bb80e7b784dab763afcc762c955cab86f9476e34a25f0db67cc102e1c287dde21478ed44b2e93b7ccd3c9d5c5966a7a082df6938496d92b75d7849667b23980bcc39b7d42610dbfcff973d625fff90e9589805c3edecc37e0dfe93a84ff874e2bb97586799318c41598d2f23c8fb6eba45d2da6ac677d96d275d5f5e6af2197cd26d508119c4c33829e57779abc94bea1368141632dd3c3a0f0059ca7c2413cbc2454b1e45d5d38d57ca2cefc8b3123))))))
(br 175
(br 115
(br 146
(pk 8 27 0x296681e0ec8b36af8478ef6f68be6d29622911a585aaca5eb4adc7b31ba3699a171b58ea72f865113348feca785f8576254bbd459835774c323591bcc346aca3541c7bbe8548ba9744f53d085f1144879f7b11a35d45fca2518f5e7197ec3714e238f6f41466996481ea720e23057567603c7c4f57542bd47a85d260a1f79c37118cda4334f89ec4fbf6846bd79cf385c736cf6a40836b0a7c023e7696f21c8decb345c7b210531166747df79506f1305c767)
(br 118
(pk 7 19 0x635e0f5fc747a31d8f9816b544662ff9d0b8b4677451fb308f5788fec152b17d886e0a1ff915e3d83cb57d7aba7cfd847f86a24b3a31ebd74d4c7f6821a7593164b192cecba7db6f5)
(pk 9 26 0x43918c86c5934c8af2301e53fe1444c336c4db270e3ba852335ee53a16918cee8598cb1dfd1bc7468f28f2367085dab248e918891a8bfb023ba05eeea221ddb694af5182986708770d8d4c4ce1fa202ed9d8867dbcef16c729d9e9e22902ba18b5bdb6d98748f3071cd0ae7d8ee7db854f7ff788b50897de235d71466cda2a9f385e6677b992d47a7687c76d9a7e8771098660e7096f0d8155c9411804ce59dd924315bce9dc530c026a9748ebd46fbf4bc355d3ffe3504de652d99c2a24ac7e45a5297f03deeaba7ca75d7b1d3fcc73da92b0ffaf59a71de52e998a4663bb318b15e71efec6a0c96646ce47ac77bba888e87715a519dc23b29fbc6577f1e61d63c52ca5b3ade13f096743f79c1fea3a37b3a5fc336761d078afe551a9c6d677fbcc04843b42e3ba342b08569c2c417f1d2ebda05cc47e0e23adb255aab86517078ec8c33bbee81e3c4ec49f390bba9f9c25a846a10fdca7549ca4b440129c648ee94d751581eef7b91793924637746bce1f9da1cc33377f93)))
(br 105
(br 146
(pk 8 22 0x4fb571d4ae96e6d622ddecb29b4ec3e8ece89704d21d99b1892f8cdf64592cdac6f72d499516afcf72a3b63eacf073136abde1b8aa317e7c36c62923186666a1d9a57e1315a12dd9a226d89abcb4b7ffa71f605eeef4a4f9b6b4d2fe92d8c266d950d866842b4e4a566dd91eccd3a3350d10cafcda19c741056b31c5b6e19b68b6fcef2bd6623313236af823d9ab50f3e025fa598e8c541b61cc864eafc962aa315abd4e35a17b875c552e4fb2f43e629f3fc8f1cda51ea884f61dc3856df9df0449a9390dfb9467639a167)
(br 158
(pk 8 25 0x56e51f8c7ab3a8350857aa784082c13bf19a918cfa2731dca9f1d41db085286c57942f6870dce90729ec6c5e124c4b34538e31d48518d89998e55c852337b36b1d6bec3282bf3b0479d19010ead82477c2093b7d9296af8759a939899a569c0eee48e1c1728e602f4b38538e3a89c66c135677e1d5f1f46d5a392392c02bf3241af199e184c47258c8eabee9ca2dc7c64dcb4a5c54133929d61b51b1165395478ebf3134d39cbf65b905896abdca43fd84d6700d38a71d0ff9462b08eb405f2cd630d8aa9dc22d29e3699c716df905880b74cc5fd3f94636e0eff63b6b)
(br 161
(pk 7 25 0x12c43135d48ea23786763a125a36094e0db944e829bb6c6aa7a7cb6c7de41f49fee10e69c737153ebeefe33d91f866ea12211d258c3c741084964ad23f6b33b569cb1656a1dd429f5f9a6af55db667a3544e2163195d25259d876a1287fcaca10d35ad654f91cd381)
(br 123
(pk 6 18 0x52bac612c4d276948b3bf11e9daf14b561dcff51b3b90ed3874960af49650ee83ca5f8f874ece11577f)
(pk 9 29 0x72b39c9bd0645d387cb65f19b1515aaeb2a7bbfbdd13b18c8fca7339da7cb203b895feab8a5bb390ccf505c804378ee26a093b8987cf081e7e338fd3e5b150fb1ade097b568e52dec7de1f7baae1dd3e458ccdcb2ef1941391db119c25e17293bbde9d499a3f63151cd3ef753b84a74a092d17de131054dd74c845e16922761addacf0989e152fea9c82ceb2efea30f8e67cf489bbdb64bfe2922705bda7e11f5d549d4a71ea81f3bb8631d7dd69c9441c7ed032dead8f65ee3ad3c2c6d241ba6363b10a4d6d2293226b8aea2d75bf1689b3e63a33da7b56a5bddc84b5229720cb96266c1929d6d057cb4e4a8d27b288fccdae9284d5a35e38af282cdca0afd4a7caf78507bc4263934934ffb8267e7ff2b39d31cde4b23bdc533e39e5150ca5f83c6d333e5ec74f9ba05c526476098be7437f48473381e421cdc21d8f93b9e98706f72dbb253b952874768de93041df7595d77929c88e13794fc9f3ddc92a9cbfe52ee30101398a8d9c497f8b58a8d3fde27cc8cdb18fd4689ce6312a51804c9dc9807b95f8f6afea2fea97fca4b150ec107f1c76d7b3)))))
(br 90
(br 158
(pk 9 30 0x2490ceb7f5046b933093b88f3134a0bc2af32a78659cf4d18644c6299b158876e4143863e124c8cd93b84c563b862d61487a6b258cdc9ca7ddc363d89e9d4fd5c4eb6cc92931586cb5f78c1d196b49c9243367f2336a3723d9ab7c82bececa33afe5e8235a1c3099a466cc1ce46770d916c70e17e67f4a8e4c678319b5c40f19bed8e3a7682934ba0112134ba2763866d8e746793924144d6c59c84d23b6cd6fbe53ef3413195b8ceb4974e0911d2622e935a7dc12ddad5e336e46b49fa482be6ab1d3866fc3258058f97cc5a0256f9b3a0afde12091d5e13718fa10dee9e4b189ab7e66c3a1dbf339af8a71466b28b7bf5399d6cf39460272bf19de16fe621f6bca74f377e9073e419d3b4284d8d6ccf6496321e3a9026ba469bf1ed4bec5df959c89edc8b00a256e2bbf085ecbfbb93e3ea77d9f79a34a09e9bf4bca48f24c1405b3789577da2c8f57e740241a79663af0b399a1)
(br 118
(pk 6 19 0x1c5057396f886f8e31210ea58d4c77edb02674ac57a9e5368cc3c23f7ee55a63f98bac409cb9cbceffa832b55e79e3989a496a7af97e4fbc1ccbcfecfb16b1b7)
(pk 9 28 0x20929da33cfa9c2297a921af4b363ec77438e86ca695a98b0c4fcbee8c3755de52f5f7b33cecd292683b742bc4650ee2bdd42356740f16f1f4827c37f4ef427051db040dce8af6c1d52715894f677211c7707414da7b21a9ea331ef0ee73741dc5d3390c14f69b91de251a9a87419f1b37270a9e2b7b95797637f472cea75bc2b4fbbd28724a77941aba15f8adc50d9cd3bd23b5048e4fb0fec099d1269d74492382a7c7ddfc4dcc81dcc3879f1aa8d8ced7b9fd5277bad4e1d7dae8d97428ce51f78f805f6965ff20ed2d11ea338a04290d4966c74c2b883bc1314bc64371ed2aea7db3c7048ba47c72f8eb520efe14dc5ac5d4c7a704ecc72bd5d0530c9dd04cde93efbdb61ff3174cbe45d72a68cdaee191899beabd3bc0b9d6ee1dc670b79cf07823b29cdd1d94e572a680b97e87a70b9504d2af3153c66ca5e91dca6bc39fd98a6af5e90ee4d395f25ef538b46c304fb394b196f53b960f67ee7a48a1c3252bf72bd32710684561de53fb3e05a483275a45b7a02665d950e1857ee4fc9cf4915b874cd8f8f63aba30d05ee9faf072927716de97e767c7d258cf8c4fb18731848e98ff10118a963e8a56d097476be5e28fd233f377f93)))
(br 95
(br 146
(pk 7 23 0x1697e6b2d3a77cfd17f04ecdfc9f078671f11d0827adeaa78d23393edc7074b7b9273eab9dab2cd4393c1bb5afae297e423ab349f6ec66d34a9e319d82012b743a5b95521d193390c6b0a7154a7c6b0ca3e11a327c8f1c6d6353917828d095e968fa592a6733)
(br 158
(pk 8 27 0x523d2429f41992d208cd9a54f199ed5ea4c1c732af3e33418744876f43e642bf30ce3142e58d9e4c25afe4de6c70563415d1999cb67e30b66191f2d23c5bcd24c525676291b36c32527f460cb94a19417999c86873d9cade5c49a0a8d2ea4763a6779d380933263305411a89af48ac9dde65bc3693a9ca8eca23cb6392f957af321b052aea4698d0e63b83e9293add0ed6358d72ee1)
(pk 9 25 0x2902986d69f2d5b01ef61597f5435ad4ff994e04111dc55b69f350b549adc8322d75a96353c553ece03d28263f8210af568995a5c369faa21177b91da470cd192acbdb8a3bfd2324b8e39194095a63995d43829f86793c63db1c32ae9296ac99ca965c208ff4847a0c1e635bd7aa2d61ed7ad7d4315d442931f58ea42b39d534d8c939f384951e86e2a66c2b5386c7e3b08fef4f9ad8c5266c6b0d9496f3839c2a77b92f5454c75f0cbbc3372f46195dd4ecf04e8ccf48d2a4658e338ec1004c9cd08f9efa314ac99b20b84734f252e9e93a2a43639dabb8b65f150da9e3e4bc3bcd05acf712d8dee6729198660d08a8e7cc321f9f384a1a72852a8c291353f79576b19b092f61f1f10dde95dc0ba0c3ba4e4307c98ef30bcd66f4f73f25393b2965ee350dce1255d9704e4ea14f87eb781742b81e39a1c9bb3)))
(pk 9 31 0x932de157a31f5bbdaeac676398a4aacb94fcf6b1cc83f52ce1dc0a4e8acdce5f68886d4f0dcfdb67847743a4c66a17cc11e11f410ee56a2698e2526f9238a33acd5098436b35e0564c36a17c9d2da50be4a5326498e62a1f3f6da1df2a159d98d9b3893522495c93e4f9db94c1c9f17a6f1dcdfdf1605d174f9ec86d9e39da268cdd5f2da6b91da1d26a55ea204671f9424233f60fd64f31fac90b38092b944d5b9b5d465b60cc13b2d8e568743e470aa0d08947e79934740b98388f0d9da1ab21877cacecd9b7452a14f85655c23ed2d64941dfca4c3efb6392afb8a6136a8456221b635799c3b45caf3a724c2d158e6af04d196f1d750e7e6389984953ea2a17c98f67bf836539dabcda329f12e7624c0ad539da49d182b1c5a57b6b20da519db62b0553d8443b3985c893db2ac72f)))))
(br 180
(br 115
(pk 8 29 0x164263524a8cc37f9ac9b07e92697fa4d1a378fa714bd4f8ebb01e74313b538a949b4d26b0f687ba966f089a02bf65fe1dc9be86ff68042c25ebe7626a517d7b29b70deb2c7ba2c892bd259f9de50a52602c09eccee3b8e3b0def17b4a6b3576be99b0fe99032707e9dde14bd4eba59aed2735f982be943c9b2cb1009d8f7272ef287f9a0a1f9af1e0b0ecb37ae5753a597f9af1c099f9bc313f33659f76f9271f86d658e49eed4e0a3dff92f37b387466c7e0ad993d112964366acdf55cda672af31a92f136a99a97a0c6a6709fac0da5f7729de01a7a128b94e9de8a5c33f04d37adcc855ac1be9d2459cdfffb)
(br 105
(br 152
(pk 8 21 0x253a53de137566d22cabb125e6b7f476f08fec8a409de3635154a938cdabcc47e212955d0f22d681dd196fef7f50f1091677add525e93670e8fdfd33a0bbc97947b5f80948d6c4be63fb7f4ce7f52a4ecd5919bff7b8c75d6b19b1543c87cbde131c125e94ab9f8760c87e6874638e8237a93a9ed750794624afeac827bcbe4b78466d0f1541bd3c204ea61a1e93bed9dc88a228e448ee9e6de901c12cebe8ed2f22c28e43ad25d7b04a2874a8f77e3b7d87c07a1)
(pk 9 27 0x329d5ec54c666c535e16966a88de3db90cdfb45abb2fa50cda1e2a6b6207c2a1e6b26d442c72931aca4748d18b1f3f235072fce7c22935397fc5a0f88ed6156a96a91bcbf588bf46518cd92a4cb6fc4e397ac704affc22a394a1f3135add0fa717d5a378f7ca2a87ac9d58dd1e1af31755f87e84598fc3787e2cdca9c3cdb7c4c5c572a928e4c934ee21c750a1e6d670259c1f339f88eb75d9b57d3daeb1884ec3f8293807348d7d5f8b1c238ee7582215b97eb23a5b87843bace41378a33ddb8cfd4bee29ac55069c39c65f413f19cec7b338486774a2a2be9c8661f29fe6ada90f450addbd343f6519f9cb340ff0ae18669e519f4531388efb14c99fec4f0f28935e86ea799eb94f6fb39c70d950ec5484524349c3ebe8ed1e8861ea24aea26e84fbba6abc287bec34dea2abaf7509f6969d764b0228ec851e6db8d5febdef28d6a1e7f5fe745a645a958cba5415425d50944e9423a13f6bf33916668d59d87975f76e24cea916929493bb8aba0a3b8ee4691d0d4c8b6dc11ccea9496c76d72f))
(br 100
(pk 9 30 0x2c8e41f25b18c4a9d3f0a4e99b31fda5aaf176b7277499fb38be94bd7858e336b7369d98ece975b88ebe8cd92c557eaf39059fac984961e24d9ee8673f82938127e2d9dfd964c7293d84ae88e43df6ce7e08f6772eabb1dc130c41f09bd24c0e3786ecd1d8b68c0dd1bc452571c93ba7e4aa218a33687bef1cd245a5c361b98abdb4d714539a4b5d4392985cba81067723babd7e93ae92beffc5a5bcbae43f933effc2dae9f9d00efba20eeeb0567940da92caba8718ea3d7a1b7b58f4dc971f1506d268a09cd24de160e49dd43d439f926c2ea5d5c37858ffcfb07d1399c54c534b3496ba8701cfc8547cc9300848de935239a6e22a2c336c203ba957b9be9e62624d4a6e6109abde219b9714a4f947255f64a129be0bd21f6d41b038edbe1163bcd6a98af414a254a43bb1c9dc243e15daa4de74e28f98029398be66724ec5463ae57624dca4ea2a41bc6da453640d80e9c474cdfb49e8a4cec72642af5a597812ff43c6489e0b95f8b7e55a529b8258a9c3e3ba1)
(pk 9 34 0x292a7cdbd8b7be4cb660e03885c53486e4a1b0fcaa9e23bcc23b5e39f378c6b1501b2390776b8782b7b7d074fd656e35ba3cc05aa215f98ac67b5a87a9ea31929a4bfe51a4ce4069cb735b1e931078ec78f836541dc170ec3dce18d43ad2be94d07711e37dd4ee15bb31f512ea59a5b7a407848e80ea782b352e5f1f926b61be398e3e1b0cd1b1877fc32557666cc731d6fde4b632f69cbe87928a6b5aecbdeaba19bbe9d867b70fe4d8cc6d61fa4c370f2c9d9264d39e81c3f23c9335d3c04eab884968c930488f0db9ff17d93ea0fe4c7293c71d09bd23b336df19cb2bd57df4d6ff53a846466e0876eabd3a9d0ce379764edc542ad63a2396fd58c4877065e086f4b64aa35f97d6b36b1bbc73746d3525e9dc04be2aa17999c768266dbd124cd61ba84ce7b19b6687c471d8aa5d46a71916d112feb64928327))))
(br 185
(br 115
(br 146
(pk 8 28 0x33f2073f79fa1ec57d58aa34cc98b69ecd0cc9343a4e628d02ea0bfe509bf9a407056353b358576f715469867c8a130ed47a9e78aaecd0d5bfa2e37aca011d96deb53815c4f10b8a1db68adb8a3c9ef1fdc977b7cd65d986c6861bec8d62b3a15f926fac9990c6f9d46b540293b753d282313df24f99b1c38c33a6fbbd646a431bd1a6bfb0ff13cdac70ff7e63dd3e052661ac87cd6ef1ba737ec626aa11da2c7)
(br 118
(pk 5 13 0xaff99e364fd8fc1443fd95976fb5a0ae4f7b1c643f37f624fd91ececf3a7)
(br 98
(pk 6 22 0x4a3f2a616daf4969387d5705668ed16d92b74a0c3ebd43829aba70ef28c32b368d5fe9f311878e51eccdf)
(br 174
(pk 8 22 0x3aef7a4c3e50ca59feef022b799cadf0ce39ff4609b113e3b8adb6fef7f152fa3a3b5bc3b1efbffb8efe95ff0e396f45571159ca75ef570731daf33a9c4b7b339bffe4ee05ca680e8d6cc3fca16ff934b7883439ceae620ee761945919cabb77d0819de8d31a6f8d4c7fc466753b6d1701dee6afd2356e941f290fb88def3a8babbfa1c772709a5ef29ed8d924a7097ad9fb8d274f71d37e8c26f78df2a19873f)
(pk 8 46 0x3e4039cb27598dbf13acfb612d01e9c67741934da7b218e88f7ca8cc51555c663949a038c96aae23c2988fc69eec3ac314ffef35d98aab988aa2cf4a0c330e3a618aa4fb63b4f919da1def29a3ed8398bd6a32de534c2f39f274c5785ba50676b6c660ee644c26be2dee7e11bfe0a2ac7a1c764622cfc3bbbc7c77bce9cde3ffec36fff7cfd8de351cc7e4d6dbc233053fce976c3788e53f29c9af08d4c300e66538a87fbd283f0a1f30d1a430ee7c9346f157bb7c09be911ef95c5f662ea4bfe39aae1189993061f08e1c9dc8a2a9f7b8a753fe4a72315323fd99caf37da3d317b8ec94ed1bddf6e07709b4e32478e5d8fb46d3874ff3447bdc94da78884c53e93987447c8299a8b1fbf85da8d4e13ef55c9477ed8ec915989be9f49c46e1)))))
(br 100
(br 146
(pk 7 24 0x392d57f9e69bfafc7546068fdb5aa33e64850f8fbcd4187d26c25b4ba9d042d519f3109a8c363dd3a08eabc5a96c9229d8f30ee8e5f194e949f27efc14365b1587c955ea764ff8b5f6c74f1a4566f928772e722dc963bb3ece4932d3b649929c64a277648795)
(pk 9 27 0x50b93c43ef09be671768793eb47856b38ce05c8e44c339e6477287e388710d9dc8e6843746b34f97b30d70fecf3efe19dbff1bc012aa33f319d8763f4fd9310ede143d429f0ff949dc3f378776cc666fb1de6f919ccfa403a84547e6770adc2681d216cc3bb3b24fd13a7c3fbb077e53673702add0f755ea8c7c26b090f4a79b10fc74cee530d0e6136be43b9d8e53bdb0c93f15bcc9af0b5576a7a7eafdf29f7088572a4a9f728ed92dbb2318d9e91f77fa24f97ec93b321edfb79b3b97fc3e5776ff626bd64b052ef66c6af5f988ec5bc19bc3ea343040f9063b83fb31d8b6658c3af12516e48e10ee5615a79f9933e15a104b0855866d27f6c67ff05a2df3d99a58ec68d42badd0f19cac1985ba4c307ff161dcc20afea26f723fae79461a7dcadf09a6f872623b1fecd06f454075146bab748df2704907261c33e3f7f9306db695fc2484fe92d0149ce0e4ef643e4add260e833b43bbe5b343a4c45d0bfde6c7a7))
(br 107
(pk 7 29 0x7a609daf389af90909b1a4566a1d7ad9ba8ac47057840739538dea2133665a51b8493ff0f87797bca7d9394fce5a11d83653bc20383bf2a4efb5c59d682b2356695ba15c2693a0ac9d6fc5cb4f2c8d828effafc5611bfae1215d6bbf8fcb70f)
(br 123
(pk 7 18 0x10f12cca9d8c8ca757a0f95b309a93751981a796a8cc61e46e36d511d0cdfbfa4fd784212963670f785f60487b674e05b54e70cc3e5bb08d0f29f664eea2379bebf0ae44b09b0f708bcdbc31ab9258fb47a8e1a8dc572a20743d1af488b8270950a854bb6905a9d4687afdc854c8b589066aaf0a3f70f0234af448e426df21dc52d468eabf1cbc4b3b)
(pk 9 31 0x209ad76df5ba889a3943f66efeda5b90a5e42b950cba9590cabfaf447159ab7b4c577f11e8701d441632878dfeab41361e5d953a75fb7f4b31beb46f79d4416594d2a741518cb94b8c3c75f6b3d4eadfcb321907bf076fcd22ab623d196696b1107a7e38741c3714be9eefe45118296dd5b34dfc4d1f93d7157a215f4758d7854ff878c9de0711c93cbd1a0415b711e0b1d19bce72df88e16ee4df315a3ae5eaaf0102f1c5b7a5bb489025ec54dab74b2ec7b6088bbb3692cb27ee4b61ca4b7ca0cb7b16873a467fd18d6c4838e189d756547297d196b51a27826270becb6729cdd84d21638aea8abb9d9b2ee34136ec75d58e333179c49d5cab4ff6a958d56236f587e307608d5177154637a1e9f752defc5fad7f4d2df0c97eb4854e2d7095f645603e12ecd582bf43d13b356efb53b66ef63a5e6b3b)))))
(pk 8 26 0x74f4f53ed0c7bbd28957987416431d99cf64930cd2bd0394f0f0a852b514f64847a4ef3a28fdd9a70ee4de3c1953fdaddf2870524e0382a1f1e6d9d9c24619f7f136230524b1e3a7e7a46e903be4c745e9fb77f4198623768593b76f35bbfccec4a7058a2a7150b7cd84de77c9d1f02d4e49098039343e465b965435e84d3782bbf8ff1c5e9f8de1348d8edf31e0580e59bd3d8a8c9e96db13a57810ee1ed891adc1dedde109fcd82d1a03915deff5e89a3365bcc331e43b88163e3a21af7da0fd3814261f30c65fedb5eb1c7055ec66e887e877ca89257a1f1182c558d5ea7f35205ffed0f07ce8e603a347b43067f2ef01d1a3997d8f11df5d57ebd2b29387586da8de49c7688070b2f)))))
(br 161
(br 123
(br 146
(pk 9 33 0xc87f11b39e2f0d571a80c9403efc601b85752e77d3d3edb013bdb5a3ff659dea7a5c65964412e3af3fe65c85b79130578c446f65b6c76a7a7d9f3729d0e4506aed3edb3fa57926377d7887ea4373d112551873fe06019d53cbe9f879be1ca28f34f44757cb1f0e75b19479850645068ed9eef01ca6878f20d01d3e871bd96db3f8ad57579bea2b479630dc8a75b1edb51385371596c1a3f9469cc2ef2a2d80dfe36ca286a627afa1daf5d10f5317c0d757d75c798f2ce2e2eebd7425eca32daeda46591e9a17c44c2b3e7a57a888f5641ea9d4ac662fb2db7a2ea2f34e19cf29cf2d519953bdb6ff7b5763321abd44aada11c90acdb8c3ac677accd275984076d8355ea2c93c9a865fe708d4eb41aaef6aecc28b8e9555ecf158cc873e3af7b7d56117f8f2ff169a98576552506f512ef9658350576bf64871383936740133b65598d3e9b958b57c0b6f8a916a373)
(br 125
(pk 9 33 0x3fcc82d275f808cd39e5aae1dcc261954f9353bfa17217b75f9bccbfccebb2df2e36a28fa53d560d2f8320effe2135434d5168591f2977789c20d47f1cf2c23ff08d9cb7cba4f8c1acb88dca027f8997e6e1370265b3d777f494c60af2e65765512eabd5927bf3fd9cbeb2836a6ec655a790d76bf1df52acbe4a0d11ed401315377f9855764992292966bb3f15abf2ac1a5f2acf96e649fe0de5efedf0559e49273365356dffa05b0947958f10830b19c678a6e2b0164859992f9859ffc23cb0ec4d6e6cb4e36b1a9ebf26deb2a96947873974dcc23aa280e835fbfcd50e6749c880f8a5cc929d65b5a4b9da9ca73e98f55aece5c95f834df1597fa88f6ce5a25137ca89bdd7b426610cfa27a6088b7680e750d4182deb29e4defe6125e1e957c65fadd20306986df36d8e1d77114aa7193d50416f597c45e31fd77110689338797566915c509f7f1be95371fd75775388ff90ccb2b169df7)
(br 104
(pk 8 33 0xb16f19a6d51f5467688486e51562afa9e52adc4a4715ff895b28572c1fcda69abfdb3e608de00d7ca6510385fcc6ed4a253e813845fef138459ed84a45d580f767ffa5560191c03467b6088476cf5f845b47e3d4f2b40b6d984fe01135bf7830bcf7add9c72bcb9288f204e88e9a6b37fc4e44f7459ea9469e83bee906f065bad0916a1fd72467779985a666e0c8fa552df95d99c26b74dc7f43db62b2df2e010e5f8ffb2dcf794d327ac9156263f96d3722c56675d384eb4bb55465a87d780195a092425bbf284cf480c9a1fccaec55c1a6e728121ece418ccb907b52d5bff9b29839cb248c5b3cb2d6e2a82331bcb797f7)
(pk 9 35 0x1c874e508a1d9b171286be2c25272cadb08a1c74860d53eeef23f14bd49b3b4579f4795abf5f4087d2d9b9caaf5faecf112ad159363f9da9bfb98c059c733e638783ad2c78fe5ad5010dd7d31a1b4cefe1b62e3486848ebe2cb299242da897a99d7f8cc95a2addfd6c9206aee7f0ccdc2d7226e1e440e10e048e5adab6d3710ef2463cbac79efeba119fceff0f97193d466874f846076fadffcbaeab73cb847287d100dee1925069a63aafbb82bfa1e26a6e3c84db89199d47fe5bd9672fb996c1f18d3be225018981a45c4ef060dc7a6e4d91022e41a25f911bcc4e3199daa7c3391bb0c5aae22bb6cd0c223b744b9bc835b90dcb6acb4ddb35c41a5d879ee3bc7d4b7a2633c8eda24d9d5b5abb3c264333f7f0cfeee106e06f8de5b6efe3cd11d9714dddfd0c7bbb6d4effd4ff673fc42a2feae9119dc392196cc6f4fb2cf15788bdcff0403956e54dc26227088e975ba8c943b48ef2634188e6296d7404267f9122936cf03169e76c22426faec6f513915ef))))
(br 119
(br 125
(pk 8 24 0x19b3fee22a26f99bca32f599d5613477137370cd8355dd2587f106cd21bce7eedb8ea3520eecfbab33d4dde667c796426fac6496b7a736cbebf191d12d554e2d4ce3ec1144be2cacc32ae90c669caa769beab5f8185abe32922f8a7f5f7c910d6e46154c9d72718742367208fabe6fa5de61b96b6c9e2127cd63527efc6473728770d99caa495d0771deabb88864926d6dd38ab1578ef910a5c0c3ac7230844603218aa74cf8c97a9eb23267c9006bea72188eba6724a5de7a2f379)
(br 146
(pk 8 30 0xc32a77b5dec94da4e790ea08c5b1e493cabc457cf64fbbc7d53d8c66eec2fbc96dda2553896f2c61a2fad00fccf37acfe25e9cbfd4f719b09907d48a61b2d8f2daddeb03c923f9e55a8f24af58d47f018be964dbcc7720d939e7991806792d331e54e223fba8cb385f11a06356a6b73c92e8b61381f4e9f3dce63aaf9e5aa3364b36a9ecf5b17dda197ba9e5a3364b2ab54ed4f8e7d5965e2258f403af0e9ab1bda2337d563d63296ae4ff9b6c363ac65acf5f90e5d4e1d4b00c4c8a01b080644034aa336cc9aceb6497feafd1fc9727bbcf3bc874d4ab64dd)
(br 118
(pk 8 27 0x3a6ad4ef3a8b19e43cad1d3279edd2db553d7607882bfd5d343aace9f1c457d03c927900c9223af4f96896aabb5f0bf8f1e896330b8af553563155b564b2df5586ad3acc7d579b5652e2af6dcacf5fa1ec682b709aec74b5006879e52c84a7755d8d952a9ecf4157ac9b57eb7635d1ccf21b4bb97bcef331561674faa078e6f0cda9f59255d0757c8c2ff53cf56bb156aa3c9f4bf2ac3d8d6e33c9)
(pk 9 37 0x1747ef33a80ca2f24d84cbe2cddc979889ef37825d9f2cab50fd76552d198ee1547f0529efca7bad83bb6ab31e788274456ef341a273cb6c83653e5f72983a599227bd6033f976e50a37607677ac7f4f99206795ff7841d2c13689d2284cf6335b969e2ea3fa8bda06279ec9ea2734deb1f40773d0272d110d9e259612a8b2f4aeffb462d89aac1fd65e901d175f6498436194f65a89cef3eadc474143c3775613c700e6e2af182ccfa1f60a6e6d34d8cf130d1968fe63fac42ce0181adb5b94d8c43fd3fbca4b369684fdde62b2ec13b32e2fb192cb4ab098feeadca6cb962881a8d966d7ac26c68b0f5aacf5af896373944fbcf17b8add5a56ad3827b6ddef11b781907250e331f48a26a4ef5b358f2d43d6e132d92cab3d28676dd806473cf7f21c8c03f9e54663e5925f2d59ec463eaae9c26af55d7ca74b00cd43991cea7e25f6d5453f589c4b3181969085f7cb94261dd6e7911d043b2f4e9b8e6b47a7c6bde336499))))
(br 115
(br 171
(pk 9 28 0x1d45dcfe3c924da9e598938d9e3207c7acf98d26e9e73f5dc05a55d79d7d679d28fcc599f3f8a97606a48ab1d3ef91fdb6cf70863c68e924c3387fd38b2506268c9183b8e7bf9a191a1fcbb86e389ef53e7ce7931d6fe6c908d92860aa3e91aed5ea3ffc62d4bb3086cf300e1beb12d18071dc74f967ef0747b79be2c3bffae9e406bb97777c1b6af3869de1dc9a6d7aaddb3438afa58f8e0659575b34394c86bbb66c0709c3025517249d7ce3ae7aeac89ebc35ca7963b34e30c1bda847f226b7c237ade63ac9cb18ee2f9a2e89cdb551f5e77547a63cab5e4f54f0b4a8d496ecc76d29fbc57ff57603b257e794f5390c9e9e4d3678d4c8c785b7c0b0ac8c75b51a80f195e6fb6c6a010327a4315059a67549119e9b729bab29eb3631dc96b034e3c6bd8043f835474e3de4b2ceb1ee7e98399738ed5b7adc750e53f99e74f3c8f321856d34e3b64f4f3a78b6f334ce6791ff4e0d438a987771d3ce2e75d528d65d70b805846a1b764f38d0d30c64f3cb118035901c64a69ed97d5750ef38aa53cefac945e0cb20d676321dbe0d275038d0d7cbce436331f98536352517334feba796deb7335e70e799537cc73bdf2f)
(br 175
(br 146
(pk 8 23 0xc24813396c8d579293cda46ede38ce030e63a362e46e691a43a499dde4a2acb6685677ce2d9108db99a031dea24b6c672aabbdcf1308d48603c0d3eeadd5b78ed1184971866c8d033d9fe957132ccde6c035d26b27ec9b454e8f65a2c747c691becaf3e69c5a794d67a2cb3d6127e9a98eeb6d8063531c07fe3790d4f3dbce595ab3a8e8abcf0b854c606ea870b2ff68fbc59806d5f5621dad3f735f)
(pk 9 25 0x1ab3b93c52dec64586c9659ae22b7cbbc0c025f0de4456418881d1844cec76cdae8e98456329f2875d66b1db7aa01f980d31de663d7dab6698e32a8d6e8d1d10f24b7fc277f49fc8c6963a8d75d406b2222fe2f99c867b0116e35e666dd6ad136c2b3b96236ca88e88daa6779b66cbe546349c57c681ddc03c71ababce222a19eaf8d688be27a1f6f0470e45c2cb7f99922375111a85465b70ff0223018d5d6bc61e3cf88d438179f789faf63b2f6613cbe818aa17510caef5d3ad66de76a4e2eb5c3b34758eef0021ab7061a912ea0cde53919dfe68d0ed11fa4806d6b2a709afae968086cb2b30b2065980bd165afaeff4ce0d43693e35133ae9f8a2be6b4909eda0061a6bc7fe20c0fcc5f41918466d32397180cf3bf49243f9dd42fe4191510b061a7f3252e9ddb02ca75f2a599f0f70d30d7124af9b4dfcd216541cd2d8b278bef495907e70ca11f99dfd9c878f73))
(br 183
(br 146
(pk 8 26 0x3bcc62263ef36b2565ee8717d8546945f51aeacb6685f59e4adefd73d38bd5d38ed67061e3b6f49c7f6684baae6c6be8881bda7b33aca2cece38cbdd8f13c5941e53648fe8398fd412459a46bdafa0603b2d6e870206a4ef979d9a63a4e0376a1e7c0d3bd29ff3e77d943bdded334967b01e4b7c032cd3e22cd27eb7ee98c63d3a7c348c0d31db6a2618ac0d572d00dac7336807ee671189e11e596f17f3)
(pk 9 31 0x17dde1a7b49c4dff2b55109546351743d7d19b13ca64563ba0dbdee5bbf331cfe1ecbe6fff8a9198cc9fe441164aec0cbb632e9d947436b345d976405d767b36f37d62cafd188d5fb9a64639d3357d767b03863d1be7359c5663ea86aec826bd963566540681c0b115fac75145dabf317cf48581386cb494751a46e399a0badd92cb23a71b4068756fef09916f749dab4e15a9d658e547f17c0c5959e4965be354f9e7fe237098f1a4d92c4f30d7d2cab21adbd8f7c849ed27334fef3b6679db587115dc46b1db563c9b093d9b5de76be5d602135964a4edbd776cdbe469be76d13cc5423036e37fa8079d8b97145de72298fd5277b56e877c8ff3e004371c7c48a8ba4ef91fc6fc398c8ab2823bbbe83b1b74445337e8ba971438ff3e070fe669e9592286afa9380d8c6fdd94fe71a6381a460f18ed98d43474df43a4eed035b3ba2201d100c194b3fd426fbc87db511d4f88fdad5b5806f3668febb9282abe4423798064434fc44fc727deb05f513e322330c54db8e3bb65f58ee807bcef5a28a8e92e88876b6f9e76f73))
(br 103
(pk 8 26 0x1923539ca67638689e35ff7b8b6553f1a6eabb1f55e535ac5535b14ffd98ce2b35b2ec9cbeb23576030da8d5e70bd24b35f79fe6bc904f50bb5acdd5815d0f258d77d3496ccedf0cfdf2f3a9ac8d29fab150f18ad5d3b1e8b9a50f533a8922753818ef19597bd3acc617566b5bcaf71479b38b1e8454d384747d7bab9799c979181a5903b246a2206cbc4aa68abd78d5eef1365325acb796ffc29a17f01daca79e6cee3ea8a358f34a1e0bbb334441aff678fa2514d75b5a9c62fb9c1d44cd97945ee4b66e62fdb988a8a58ed2ec9449e923756e5134072599d9edf5f00d03ad88d96f979cff2da0d2fba42eaa05b48169e8880cff2799b)
(pk 9 29 0x11adb0334e561689c44057e502e0c05f2f79ca6ff5605e48550bd5324ef6488d45eb0dd39bebace13d7d5dd8f0cddd0cadbdf16ea43c69b6fcd11e6f8489a6189f8e6979c44a60712ccf259be1613ccd9adaa22ba538b913dcc2ee5e17f3151713c16af1ac2a1aabf9244dc725f778d43a7e91a070ae5bce221f6e64bd4c9629c3d7d01a89c530f882c371e2e5ce175f50f33aec2fe67a4bd0f03ea37c2a07cf2aeb9bce17f0f895af51100f9e32cb29b4897aef1ab998ec342e531f8a8c99d7d232bc656596136dbfcbc5bac76dcc7e6b29d2f197c95459b99ac1e8f50f46873af6798e0733dbfa533d4d3fdbe31c0c8cb9df4f9bbbc795e32434d222491359b8e2a62ac92c97ade6725f7633bdd6444964ddcc9788cf7b9acb378a63ae60376b3c06e38efc95331436bb27ecbd94562acf3656b2ca5f440b67c57d46a1705bfccf2fe0d756b866993d6792ff5e27973037ac15cc71129b1f65eb37f4bfbd20b6de37afa4d888493d1bfddb55d599fa91ac72791a0745c755bb991a46b317606f077ca899346d2116689abf4a92e9dab5f)))))
(br 85
(pk 0 0 0x0)
(br 107
(pk 9 30 0x2e823cf851f7897a547de7b3b58ebb810d0c7fdff7081b574dca3a706ae5ed50d53e487bcfcbd776388b93e446082ff789a5996bbfba94d6ae4b1d11ca0dd2cbbf8cf28a87d0a7c6a1fbe5e2b72aea09b442d513ebae455b32d5bbbf834e153a0fdc673c014116d3b35d443de2b6a92ff755dca2a6f0364bdcfbe59748219bdd2a2cb2482ceb9f2d9c2cd5397c494fabfbd6e5a2be63da12ba54fc2af710655d5ff656e9784d9e59971b4cbcee6f24189b1bb25b57789a979240ef592f5919b6a87936f74f84f37b24864527f2c54fe11af34e1fe1ecb30d7506f3384550ecf3fdcb734bcff43cf98e797205c10c9f9be4523066d8e69418847d5dd8ced5398f0445456463c71f52eeaa3de7fcdc399ff720dd3273c7e7298cfc64ab7329d733908f8cabc9be879d)
(pk 8 29 0x679d4b288d7e928ee4a2715869d5253f4c98706dc1dace5628c8070f3fe0c3ff73dc0b2a7be7b84ebf50bb557d43c03315dfdefd4697515834b9dfc06f765b7ccd33774bb5b0a9adc23240d0f3c5eb51b2d1398a5b191fa5ced11ed4231911b92d6f73f807e6018d4ed3c5e92d314160d416d6fc54635b7c7fc938403f32d8cdf782191969247564e5ee53ff3584a0d0f750591c5a7f8e40387191a8d31b92d67165cef7098a83518cd94683f308d6c7f7bbc99a1683872cab8a35fd44e6288c655701924eb309863511c7f06bfdb5591cf78e90e3fa5c5675b5cbcef41babd63ada883ef0301cef3f9de9421879ff64552f394cb3cd6cba7))))))
(br 163
(br 152
(br 125
(pk 8 22 0x5e84794610a7ea11167c3f50e5afc2534e39729f444a2677fdb7f8aac909985574b8c9e5a163a0b2c36cf07f19189483cb299c2c78aa7efe84c5b922112e7aae97728eb11406eac5274b1e5b8c972ad8f5dac05ff218280e4623bbfbf1658c256bf09f2a88d5e6218adffeb509559cfebd64faa8fc46676486ddfced28d5c44ec23dcaa2221f1fd9aa14f8533fb35968330c8a5523520852b1d420b3c426db05f7)
(br 165
(br 118
(pk 8 26 0x14f2fb1ce1ff5929914976407e4b3cff87a60ee7a9730c61cdc889b558b2ebf487c59145fe9923af19cc136c79491385b62b453f077e52c889d8eb3d38ca47625cbbfa9c44da9956cf4dc7374d30d0be69759a4b1da20ee638e90e8847a2a08d3507711561dd9385b69715bcc09dcacf5f9c8995ebf2eff88d3884b3cab1d90d71385b62b19987273252ea3c63d0dd575057a3529adb13639b6d14fe10f71b9537678fc05fd26c4526c161dd4906a3c9c4ec8a8d5cc90eaef188cbecf1faf45dd9c7904d7356b7c7a99de558eb1e0260e45b6d573b87)
(pk 9 38 0x156878ab72b1e5fa25515604f49f84724eab2a911cf981364ec633fbf25c479f1cc3ebb3c1d06f3dcb242672f7f1561d0f63c3c5cf9894e523ff396c9dfe7c5930cfceceff4608efe7f91ebc7742157fe7f048748e4dd368f409de61ddf8778f10b1ce502635f0ef3c4bba5b0ed0bfcabef36c736401761aaf06efef4a7cc32dbbca62b593b4739a14e14ba371cd77890caa04db3c46f2d8feec66e38fb5e0fc0b141d851e912452c11cdbf044e8729639a31255f1c4b62954e1048fcacb69fcf1d4157d5d907cd2999a75048693d12ae55c8aeaefe93bbcc35b965da05471e55cc7b1c0b3c1f8577f1d9568c720a9399eb1f7e9f15806ca6c33d2c0c399a30c172444e13152743aae2b2acdcbb0171c47a4e835b95456bb21a1c088aac09079bcf1b159da7091659db4bbbfafc76874dfdccf036b773571d9563a23d3e461bcef10e48ebfa788173be5c09c6a55aae22cf3f86601dc6c298624aa53576bf4f88e8293b1e53837f4ed33d596d47f6da7eae2874dceb77f77ffa9))
(br 170
(pk 8 32 0x758bfe535c095629e07db6b217fe8558fbaa4ebd439d9fe44bf135fa3af6a728d275ae43015b83bdd63ff90f7a29fe8cd276b3fc4c132b354898fb522f243a4b2afbc6b2f58e3bfe5fb3eabb6db5cd17d846293b8d971bb827b588916f5985146b2ad7166a0916939b696abaee1330b6a87110d81f9fffb214ffcff03d084611a90a04f2b016b59788cd4d956b39601d74d7976799d8cc2559bc41cbf7)
(pk 9 26 0x2906f3d7ac78e97cb50f2a9af3e1a44f72ce70b6c0ad7bb01c7628d492dca9f0992b6dff64238d3750d6e5bfa50f021b8e9697d8c1bbce1154897faebaaf474469f3871cc7cf3bca6ec7864b7542236d9a61b97c7e055207319771c469f5e80b58ceaa639668dee760776e4f02a95d4bc91c8676952ba3b01db670bbfa6c1981d6ea7946ec3e0b43b2c2ad3c16af5ebd6c790daccf3a26cd31aa157f7aec4225022b2a99dee6d794bb3b06de9b25defe6b851478e12a44a6f0975d6592a3508988b1cf2c55325cbfe479a6680e05b5c9c3940faeb2a331d4b3c0ee072c3f4a17ceb5bdc4bfea122ab023817fabdeb5eb95d004371bc6ac282c9574884447c63993af452c79a5a1d5511a7d42ff149ad772f80f5f9267b854c6b99c567e7202fb811cffb6c556b678efccff3fc7eef08ee4899226a27084476ab9cb1cd252d63254db9ffaf7e1d6e9c1c26b705b5cd5afc23a7a7f247fb2f24263ace08c188c9b324e94dc9a60fafaf464a8c49a57e37218e5b78f029dc1))))
(br 158
(br 125
(br 118
(pk 7 24 0x19e9bbfd3ef59a670aae4a1b9eb975794eb306e085a9e4e931413fe4a03e0ce106da605bc96e33fefc970ff5c265a8227bd78e6698ce67635d571b7ade69f251fce13c96a4b956a72107cd7c6cf499a895fe213567febf28f6539bfd2651ea71096abc8b7ad8e3f55c2655991af8f24218498aaaf310de655c5c94e10cbca9dca43d579d8843bc92d81)
(pk 9 31 0x1a957879024b5d96936ab2bf254f29faebf218ce033b4b54fc657a28b55403372de5c55a2c521fc6696a764f6fb371fd9a6ca61a934ddebc00a3dbbb62db54ba9ab90d4f148dc031736f25d3445b072ae2d57aaefc57adb116a65d540e955f8b94c2a75bcbb6ced4f0dd9e1fd4b2754f5b6efc1335334c349a51563d75e1947c47f419860364a950ff80fe7309bfd9a6941ddebc1676aae3521977a164eb8bd3f9240639b5c05cd5e8dc6ab7348eaead83566bff94765a7924c854e3cb09fe6153abd9e3b1fe5c836baa9fea48345e309eaa8eca4425af5af4ff5b671b6830584cb6abbff5c51e1fc072ea592007b7af5e6bbd6c26babd4e0b0dcd7037fdf8a73c89d9c940355e39909655a97b51712d54ed55d76676b96a9e72e3f314c2d557e3e623ce16db9596c90ccb8a71cc74a3b0ef3e169e71c048b5d86cb723cd2032ad27799af8cd75531a53f))
(br 165
(br 117
(pk 7 30 0x1ae63b1ebdb60b3484b5c36f5d38acc2ab53d46973b53ebf174b91bc02d7a943a4c7377315765fab9ca5598abb058deaa4345c5594ee957439f906bada8e66290c165f45c7e9641957bfc64194e8352933342cbf9e3b)
(pk 9 26 0x1a6aea1668fec953c5df9496c3298fd42c9056695fae648aa3c6630cf2ed4b343c0ce4e37acc57286db6025f3b0ec96260a6875e90725bb936c7c9aac0559305e5af6684cccdcbd30c579debae32e2f794c309956ba0acd4ba84d53f5b013570543b348ab88fe02013b0e8d83a3f99cf3955777518fd4a7c723fa4f4e11472558c3e505a4ebcc77e649e43baf59a83508e5af299171e66ee594e5ba2bcec3cbfda80a7ffc55ca636187ae93e53cb254f3148bae8eb62c3282f3c648fe2ea732649d956bf6b20c93bb8e5521bc92d9c235609eb80f6b5eafffc6b2b31e7a8cc7b498d14c224f947f22a8f6cffa71ae1fd4ced45cc245ff879073e05b1b954e9f97250a586ab8773589e0b5d66829da2929c1a7cc2643f8bba90ee23c0f34aeb37fee229e51ea55e1b539a5e4521be4cfc6b01053cae9d83b5f668328fea634f5c3f84d7747a8394e361de31867a64c6e3fe4c47b353f433a710b3c77ca5e85875277114d29570ee0b053f20cbef2abc7))
(br 115
(pk 9 29 0x6698f1e3a3f98fbd5b8140a399a5ca6452c6c7a1e5f095fffc0b4c6f1d57a8e9cb8858a6c3384f4c9b2f1c1596e39554663d79d857811fc74aa87ff5f5f164bba3d2566ca61983b9ebf11dae853ff1fd9ae7a3478f5b1ed9bff13a711e2faa8c92b1de300e73384c7a30d94ebb6129cbb6ac478f326c930cd94ff03b1aae49c47b099a73e51f002679568fff44e0b5f1f4eb3088f51816362d913d790a4e878ed9643f24b47fd380e3b659d6c9598c7ff09c670aec56ce0f802c7ebcbffe3b4e61aece165a4d28e15d3f0f38ef6a9e43057dd3486d474ffeb700e3e3cc7c9a713b557631bcc52d33f981dc7f30d74863a0bfe63bb1da8d26a7d70a47c7c57d5b90c6f65a1cc31cc16bd5d89e8b92cd24aba07ffc0e1dc3fc9cf801f343c81ba195267ffa47cf12bf5c1fbb1d1af5e2d02649d9e2cf31991d4fa57f009fde0ec7865e49f55d9e3a27bd675bfa1b637838fe565782c747fa7c71af5ecf7ac1f3b4b0eb31f4f5e01c7f36b)
(br 107
(pk 8 32 0x77c7526592435eaeabd271069fca5a8d2be1c164921c9e215f9a4321f931674207e0a8f19460b5d4115a1d8cd213f3ff28c6ce5617931c0e1492e3acfa350b2d3e50997943c0734add26c6e4933f0ff5c14fe57157a4f1096a1c13e0bcb34e50a59a9c1b2df9549cb425dca75ce534c9c72884b389f181fe55bc3c1dcb45ab3c9ff3fd8e758ac479259aa7ae27884d2e8794a4e3b5dd8dca1bbf21fe67f)
(pk 9 30 0x394c6691d1ad544f2d3971c3b7e64afa781746728be667caf1fa1ecf411d85b52291f83f4f4e2db2be0ceb0de3876ff5d45e273853ea72504c65fea76b17d6864bea7aa81f32d2f2678e9166b1ca66e98ebebb3356629a343c7645c60ee3bd7c929e33cbed76b45f247e2d9bc77272ffcc01083fe0b11e938de70abd4e3e537ea7bcb5cd31db6acfa10f3fe4b2dbce67bfce7abf8cc6d711f1edb3097d325ad2e698ba439ebff913e396d4f10bb19953dae1b5f1af54c9cfaf1844de7ad326e8db4b8ad9e36f5ffebcb30ca1baab1c29077a5774998f8f11c86872ca4d885b614a9b1d9f5e8b9a44f065ba5a042aff80c3c57957ffcc0ef2b3d54e54be3bb0abca648aab4f22f9699639d625f2b586efc325bf9b5c267f8bf5e228caee0442f35b92d76bf52cf155ae9c6b096a68bb3c0969ff8e2abc8039ad373afd3ca5797cc8de979f0bf5349dca6bddffd9eb733f25b7421cc566b873af1af2469a57b0725de20d72486b882a1d4991ad8afe8afc91b096be99c664d3bccecfe315062cc0152cf326acaf9753c3289e32d49fe366153e38afc9ba7fcf80555e629bf06f1d57a979d19fe555af2bb31d0b9)))))
(br 173
(br 115
(br 118
(pk 8 33 0x4abe2b34d7e8776d5746a0223c7f55c3fa9cef3a01698453fb34ed1d5de2a98fc3629cef2ca779042069e0842b5fa7d9b45c0152cb13ec9eb629d6e61de78bedb7faae1b16f5d6853b88e879b755d198edeb6585626bcc78240ccfea1b9178c0379f2416319596aebda1bba856760215eb87407920164ff8577339822da67febbd6b98f80d74c9193b6d856ab8be7f1679270865fd7699bae1581996eb16eea4c0835b29d2190fa4d285f3511e599c22df5e7cf892c78e6522de3f30acf2b2210dc69e498ab98567655c79b23f077c9658e9933e011262a92bd571cdeb788579e159ab1865735d67b185bcfc3)
(br 126
(pk 7 21 0x221debac81f6110925eb195fb7307cac299dfb9e976973520ff997343d46c51b281b8575659bc6b916fe611e72292099bfa99571bee28b8103e1e6cad4880855ebe6d8f7577f1dcea742370cc521ed30894cf8ae28b9da072ae1b2d46b197c56efe76bab39ee14d5d172996bdee6b78b9f28af3c1bf5db7b2c3e7680cb2924545d7a8d51dd17ccef379)
(br 114
(pk 8 29 0x3f97141abc15711dcb8a2983be6ce13c43fe906ea6c669bc1f3422c1a48243e730081de6ebf51fce134d2bf81c01d46f3e6a2ec6e523cf4913d27ae9d92b21ad19e234dc29402a3210de23c75453b81444698992b24cd3303017342577bf9e9253cf923fbca9e1ab3840cc334b1a9e125a350d947d6d73c94f467154e491fc249b07737a0c4ca3013256f1f1a453f59136d4ef15228d480cb29229bcd8a778b00b0733d3c409c42708a47cf4d115e3e941367da82981630180548c2137a57d46f34577f3c99ffcea3a709686e02efea379cd307f02a7519b296bd203e3c03530f87fbd45cce1ab030ff7a8b97ace094ee6b9d8e9193)
(pk 9 31 0x1731aef4d16d4173596792901399a070fae8d95074e221f43ef26df7f19b71f48afa28b3bf95b2c2affdcb2d384d37a58cc6ab80eba5fd757d1872d7d3a8c2597b3657a8d8a29c83db5f659d86cb4e6186c071aa536d467c05cfdcc6d76d461f26dc5248375e05d34128b1d00cacc55cd4856070ae7c02f1385ed5d25f0c2b009b63622f6ebb087a49b030ee3579c2444073082a2ae62b4fb9409c3ea33cbbfffd91b63cbbfa9d4f7f5fe4a041634f24bef698a714eec81c54f963faa54f1d2c958ed9ee57ba74ae60de2b1d108882c3ea54596f77b4f15d679286c6be1984737ac4c252981bde4ca77f94f92ce3d6018abd7925fddb0f80e0b02578adef46a476f698436abe8315bfdb6cb00d776d9fc1df2408eae24f89ea31f31417263d61b91169fd8cc9f71582f3c1bd13bbfa2e62a7c42db05ae326cb3b2b352ae83705248de610de9313c940aecb00fac7661db6314c7a0b1599627722378fef488a3f8180e119308859e4cd1fee24930afd383727d694924e5f5dcc752d931fce5ff5977f66ae9eb133ca9c160ace6493f3))))
(br 119
(br 117
(pk 5 20 0x7147315ba80d758cfcf782a7807ae7b9e7bfa4deb309259ae54fa9c7f)
(br 125
(pk 8 33 0x53cbb246dfb9695b180afee68fe22ab84d7730a7d8dcaf76489b87fa7db7b4f74a36fd6af1140c26efe937b87c56f692a7a226de4990196bbfed9142f8838aaef7249d61f49a8abd8dca9f0992985fd60e7f6f166d9ac65eb3f095962d3988f55c56e52de3f806d63fdb24a7c0b44e2e4c1c30d65aa5cb5ca614fabc9ebd66a17495af6cb788f111f55709a0d7727aaf308e69f637bb24c93fd9bd705992edb25771fecd8ca5c02ebfad4e0e2af15bdc7ebf63dbcd9b35ea35d4e4270abb9a62b253c838abd92615f93d7b8d87eeadb7bbbf96f0d9ab7e9f5216a6b80b4ee52d11ef696f1fc6beb7b8ade1a7c2d5d5bdc569f7b46bb3653b6193f1846c1b6d96df85ad781719c54fe4886c9aa52a77ba890b9f86c1c43fc967)
(pk 9 28 0x21e997f4090f46cc25bc9bcbbda4a11e8a8c6b3f02f7f0be4ab8619537323f35c997a5f95e79eb05c65d75395ad2e5fb21640cd55f49a6e5bb6cb0f83e360dd1002035244bec6933f0fd29aec26dcf87e5f0f9cc52bf66a8b1abc4728aff7f36fa3c031fac8364ac26dd1b1abcce9fba5397dca4dd62c52a34bbd223814f9845f3999c3633d979f7779d47fdb7f493ae7168ced679aed353c03571aefcd52fc3c027e11f735d4774abcfbbf822be215d1fc026b17c9b85d7abbfa644fafa51aaabb2c23911aa2732ef5fa9c377700c76f14d31f48b42baee1377f1f8d7577bd10be5204ed6792bdddfd7504435e0a5660619d743d74feaeed80e1fd7c87cdddfd04eb5ecd35d286c7d53958d7ef17c8b387e1301c8b5f9a63553c5396746a505d599d0ae6b894851a8577562bba3f86ad6db3debc01afa2743c362be34685733f15e1d90ad4615eaa4d1af75788e328c6acfcd35f86d654ea7bab579288477f52ce89c5f6b6379c9)))
(br 111
(br 125
(pk 7 23 0x5f5913c88f34b34d5f0c45f14e13d74f5f8f236af0567eaf66a0d440c0bdfc33fe53c36cbdb354f20357a9ecdf30fc039ba0c45d3bfdb6a32e0afd6e5084f3aaa7b8aa7635bc1f9dff6c3606d9c846a10f2fadb516ac905b1d906ea71bc099fcdc8b7fa4864ea95bd63ea9e70bbfa0a0c3f9763c3f855387e92f30dbdd473cff9f)
(br 165
(pk 8 22 0x1da14a2a2dfdc88ad6788fc56129f0201b883bc99658a5c4ce9f07af06d2e35ade7f06c7ebb9da974fcdc93c61478ee499fced5977f3277f0c817ca57bc8ee30c3b9e4ed66924176c09a2d9029fc939b804e4c7bc8e84b6c037ed7fe1e60c7232694fac855c4232605efe014d8eba9b6a60123b19bcb2a71ab3788ef072f4fee549947bf964cc939f005dab7927fe9b8e8ed499ffb823d7bdd8c56391b1fd3efc5260b1fae2efea777e788a114599bc09ad3e240a758cef9b812c323844264ddfc79b896479618ec6824725988ebd035e51af4e0e1d45a736cfe2cd3a6e1f9cadea2933157e0df26be196b9fcd6a64194d26452fce8cd44b866f04ebe26ace4c571453b48f37d401d54f9a6af631d0f36bfcfc9)
(br 170
(pk 7 21 0x6b08adbfff77e499f54b79366ad38f397e2725141bf548a7c423b6d4cd23fdacf48fcf809c99f29d16c9fe3ff27555e530d99d652e35cf937e183e2ef6bf59e25f97f92629ad5ec78094d3f2611cb36d2660efe99c37ee779ad2e65a2debcf)
(pk 9 29 0x1c85bd2e0428e5e201122fd928c2dfd22dca01628e94651d9b26765997c5499a6459accb3bd86e41b9ee8a6966de946feea8a3abab5025c8d811c9d1c80b1424d943cd651ebbddca5bc74c567a59c6395b92392d1a44aca6c33d18cee4ee89c7eef72b8ad528d64f14bfbdf8047c6bc327f46467efa324875ac9b4bcdc649cb3b1e8f5c55f992b557f34cfed798ac6e53261e493253b9169719a70f8837668e81e490cab2419f1c92dff87c592e505af415fc23c49bfa3d314a7698e87e9211efc38b26d4c6694d7e2989916e467cb2d0cffd0265f99467e015f4b9af3c122d5181b29a8fddfd0269afc59d78b5dac6e412cf53f57151116356372968f867016334d5e2b1ad1f7f3946aebcce5abfef0bee65c693556f3f056f7635780e496a7e6e2bc5372cb2d83eff4bebc5916e2d902ed55f9a746e5634bd3805ac1e0e05aa78c19bf88e3b9da01134dc75710fb6ddfdde35cfff946391c9bcd604b5dfc6bff7798a2f8d3ffd5590b383f717d9d4e64578086c3f92a2159fbbfae2973dd7e1b1fba3d4f5790bbc72f73c4d34dcb5dfcc515a5c6432425b55c7ece77cf9ade6195fcf79008a767696794cb7eb))))
(pk 9 30 0x126f3010f88bd65b66ae20396bbc24e10a3ef7bbcd3a1ee56b9a6efe9721775015d7acb62380e69a276b9f9df6479193f80bae5ac9538adeea20b3dfcee63c4c911a73de4c7f195f16a8d75eeb2a7a5ccf3277bc8cd578d03b8fe5b9304990dbbfae2c7a1e0af33b59aba39f75ccf2b3fe09186ff0589339ffaf0510818956c1207048fa08ffef3f9cb7e39ba57e58ff82f27f83e12ff81d795ef21fd68f2d36581f5f6be495ec9720189e6ccf26eb58bb92ed1cfb9ba46af2884932bc92d7aeaef3afcb6458fe1f65a8cb436f480e82be39611e7dc44f27dfcc1cf77e2f13852e1af7e7872d33f3a1dd1a9b8ac92612d9c1d1ebcef596829927f3b54697f3152e5f755d7babe1e7fd38336b0ff05ffe649a1e3fb3c7ece72806227e194aaf79bfc05a9e3601a28b35a4e2ff65afcd3253b75c0313fcc227e210fcc80baeafc93c98f696b2ae3f579d60f8fcad9e788de926bd1065afaaa24e96cdd39d7dc2232347abd454ef77f916c23fdd4292b3597dfc611f86cce516481d9b9e3))))
(br 170
(br 118
(br 172
(pk 8 26 0x1774afd11e2788e11c8a00afaea128a23c6dd1d6e9e57d2f96e7ea7107dc1f25de69754390c375db6ca57d2ffc58398fdc4bacf939938d7a2afcc84e5394f1a3b879c6511de7def8b1aa9acd1aea6692cdb6f2f89ebd20e072edde5db94a7fe2390e328ab9e6e9a71aae209e328771f38a0721ca7535f14d01c4fbd03b81f6cbf67d9b8f0072775dadd0f11cd3e735d142aa984d7832c399203e33cfd59a740fb27fc446aa76680e93dcc2aa580c2ac55f9d4d5707f9473c795eb413d4d2777dd16acb94e86b9e051cee69b)
(br 180
(pk 8 20 0xa67422c6dd5953b3c7614471a9745bc69d11c24a605826a8710e8dd0f49e11ebd11c55ffac8cff58088ef8b5302c1ef02754d223b2ca643b9813d0754a6b2d70b92c78730db955e1353885deab8bff5a91579ec78744373594d9eb2982936cf5cd92c7e69064e2f98f8753b19159a16341baf4bf838b24215d8790f04c9539a4259af4b3e4e1144a915469ff43b344f10a6c7a49ecf29b1e6a324d54e5505bf4c784b3cc78dc4523c6af3507bc1b0159678d476212949d92ab03)
(pk 9 33 0x229a4137309e5f11cd27ff522b1e0ff9cf20a79d3b96eeb733a31c2f261373a93828d3c87c6e09f32ad273a8eb1e0a7af2c0b7e9ebaf136ab09e5949b2ad5f173d7e67af1e683b72a7e83f9a4ee0fc9fa5389e997335d6cb9f11be905f139232cd327fc291e8109a5c4dbfec91ea1392ff9eb7f4877b78cccde52171b88a85e4fd48623a0af4a619e37e97faafe6357deba930318f569a8be683e117353cdb84edbc870c9c313fa9d02e66f999be701c69a7904f1fba750fb1e4f161dd27820fc99eb23d97710aa23b347c8a594c9031173b74a61ddb95f3e64829494c06b67a5758d56db1b73e3b631142b34dd2a600fffac9766db8bab88eb5ebd57e71e99f1d635966b84eef17c0c665d6ba7d9b922afce5f5e70a5e80d27669f173ea7d4bf5cd758f3cf9c38b25f2ccf8fb6dde4fc980d2735)))
(br 182
(pk 7 26 0x1422a9cd920adb29bd0064cbd49e7f51174e53c10e6a667dc40b9a115c7194374c8cd113260f2e7588f0bd93aee5594a9c37096699870d9730df1a5244a612330526e4270766a9cbe29d7ebcc94f049fb74cdb88bb99970891e758bd39c386b8c4b1e24236183a6e649339a1d5715bdc4792f6fd60cee646b3ef3)
(br 117
(pk 4 10 0x29d77ae76494f80c5ace9c59ebf63)
(br 103
(pk 5 14 0xadfd1d9e4e51f3843be09dff3d34219a72180644b462a98070ef7)
(br 180
(pk 8 23 0x5f424749b1e3df770ed7cef61321de787d9d23bcce2537ff508054cff29d38cd5272dc31955cc225ad338edee27a84019326dde5acd0fbce7ac3f7a614dc36be5f99d93fe01f3326be1cffd4c4c132ef5e9d2166af50bce67936295e53b5c39d7bfd7317f264c59b38a7af2ff7aae1bfe9e900d4a1e3b33b6a5f7bbd7645232a713d425d9cccef759970ce324086b9e3b065bf07742131e99e4d64c877c27187959d2976686c932705)
(pk 9 23 0x4dc1d2790c0653ef1ba69d243557dcc3993b98a5f53aee9b95aae5b97a64927935d4f74be0355ca62b9712f73f70765d7adaa1f04bf6c89b1d3c88f7a4150574039241912f390e7ac4d9035df49de4700ee29396e6f01c93d088f0294a4a2f5043ebd15371560af743cab4e7655f97e991e73bfe191be87ae690eba829dce52e80c09d8356b77a52caa83e729ee63ad4f6436195a5ce865c875d348ec1449036d41bdcc878b865e74dcb2b95fe350d8a7bd7e9c1c0ba2eda88fbd01cf2823b814032af370ad9a751407412e32e2fadabd28223a4eb98194f0e5a27ea2de80ea1af00a9c8a761bd053b806f4a344513fab6a330dcf23b807209d6688fe7bbed9e929cbd5cc2dbdafea5ec38ceee290389f87c7977f390c4d8f824cf6e0cf29dea60973fe8ff43a92bc3bd5573568bbce8d53c86875f8b71e6432cf3717a3e41f3a348687012ade4ef530de33509e4070cc387de741299d8645f5d969e4a6b65517d92bb3854f2d7b992ab30a7dca5533a846b5f9e298f4ba9daf2286e75b700f0e035fb7193))))))
(br 165
(br 166
(pk 8 24 0xc794d425f13cded72511e56aba21fa4f4f531e150573359777d42f4ec90dc4f0ed2e5df2fa5174f8171775cd207bab5853a7238a79e29e3c238c5bc9deb223ca6948527e916e79a3bca60a45737c5a6c29910ddf16b98a677852cd81722a5cbb4a23e69368d21a0bd37706f7e24d8ecd63913729c1cbbee90df57530df8f217f49d964c5945c439a09e485fcdef0589e356370d5e6b4897aa5ce5c6b5dab8cf5f34a7c0b89e23c6aee316824333f1e4ddc4d7499f814f2ed)
(br 180
(pk 9 28 0x1cd39281ea14ddf3661b1ebacf3793b813193af651ac7b3c366f39025ca9f499a8bd53f49b03df3659b0eeea710ca4311e874b93bfc5853e950a5fddec7ff94c299bc3b6df741ba6d9e124729de44acd7a4a417136529fa9b9f8648a3f05b24a6e63963daa3b4b94909d3881e3912213bcb587625a11ce78774e278f225064fd8d63e4c3f356cd5d35851acaf2f9ab9777a1ec95095eab1ae84e470fc4c13bb58da92cd9ae529fac9378a4d66aa304966ffcfc50f409cb3664a2ca5fe2913a714fb812d626d2febe0923a858cbf56a66cfd137745f17c1c6c9ab3d1429ba8c1cf4a7ad70a61bbd8f3ca92bdee52aa8789ba13d2940a7e03eeb933c27b5a1e558c973de8326d8f29d46f73b1c9fc9a9a1293f58e4d4e098cb904e5c4b9b855ab54b8485fc9e2c3288f2771ab1aa0c3288f1311d77bc39a86e64997e959e7e6fe5)
(pk 8 21 0x37cdeee41aba9d76bd1a4a25015fd878d1b2663870cf72c6bb18b4dcb6874194dbbfb86f637f92cb80bfeb2d60b3aea32af1b0c8f3dd27f1651956326963d1a0b296ba4cfcef08b2676b1e69569b5e830511e6ac7ef8b0dd4c3b2aea1c478fd1a45d157eb9e956697c59ff8f1bf1dc408ec7c5c61cfdc79a11e3973c9c4fdde411337a7e986cf3f41bbce426f07451c1dde454a1931622bb2be2c45b8bfc2545cd0951504450aaba7ebe2dac29a9b870de6da1f369c320c9bfdd0f358a6eb9c87f8d7155c2a8c91727fcbf464e4d6c7c180bf9bd77bf5ee765e59308a7b9bd864da36ef5)))
(br 125
(br 126
(pk 7 24 0x1be26115ac929c24b55c559ac8b72fe211211a8aab641e30eefd6481cc7f19a57e9daab8583e39d131e11c6558ef8a116f8a8fac23c4ca21b7928ed821695206c94e62b6328aaca4c6332e0fbb7dc1b02c971f64a97b4c24acf3c8456f170ce32db5c26a22b28c1d5)
(br 107
(pk 5 11 0x2ca872c3e6f09f447b4caa8f326a77bb1bfd921b)
(br 118
(pk 8 34 0xbb1772a888884d7c922c2672ed9da4d876659e6bd39fe45b25fdaf25314e15931a48c7ae6a0e676e29665b10b3c26e5318db6e5c192598a535909adc16212dcbb6c9eaedaf7e21cc966bd3564509adc924f5b36708aa2d447098d57a53d7595a354398de305579249b3376cac6682859e91f1b8b32defcc6aa13195964f86635584d9cf1e154ed933e64b1e7e3057e1ccc796aa49690178df8b1edb26df16a249114304554421b516d9a4ab6494c377901fba11cd3344429d9460884cd5d8328a7aff0dcd3eb)
(pk 8 29 0x19a8732077b74e25f356e874126cb6c7e5aaef68a73cdb9bf57c58365cd06c6b672d328f8a64c4dcec14d2558b794ad4d586ecf5b86d925bb954910decb23c659141678deb31703396450c5ecb95629af6486db6f236d4c8627889162164d105559cb52a2930b25c1f6489e83228e6353b6aa8456511bfa96c443774a1668d5573219cb3b3c971975f9d68735f243650a5e9d3e7508cb914163e5b5d8734bad35c763e32636deb2d329705aedcbee7ae891623d9e19558ad2816509d993ca23a4daa72892ad9e64c13369c420ca854cd20b2adaacf550ad4873ba23cd7a2f70de308b2efd4a4b36dbcaa79277053297ff))))
(br 115
(pk 8 30 0x4795faf457765848ca34d2698d3d59e22fd3bbd2d8aca479eee31666ba9ebcb78ac9e36fba6a26c6e9663cf49883aebcba805dda4d7d02b966af6484bd679695f12f7c4af6799f778ab715e359fd3d75f4ed586e3782c88c7b5e79759fee288881d7723c03959c231e56a47fc1f5d75678616d82dd574945fd7713c3e21fef0de88072b1bd8ca7510efbdfec78de14af87bcf9a08b56dbcad4375ddd4c521a5fdeb690926b5f7928c6548cf57be2ca687c6ad76489e13daca5de457143dff2635d8cd6762b752d9a4f27082c377f94a4c65530fc0767)
(br 175
(pk 8 23 0x5fa9c82af0fafcb6693fc45c9d09c8f7939f28719907dff46a2191463ea494fc723b2fff28a33b7292494e53f643253ef3dd3e3b3562397f45df741313d552d6b19d8cb4aabf0de7905ce79e7299f8e48b95aa56a194459cbee3e12ba28e1711d9a221b96bcece20e5f4134d3e551d8a7bccf7a3567693ca3b61a6274a2597c3edb251595425a92d13c94aa5faf1d99def4e19fbdc21558ebffc3e87d8253252595f8ce12abfc1bcfd91a5acaf392bf19aa42636987da12d0ca279557e2f9dae99c9)
(pk 8 27 0x3682f596cfd9cd2cb0f5df937a35dafd339fa8a92fc7687c983ebb9a4bed847da17eca4d5e676dd394e5f1fa5319592ed53494d048b30b35b6c64a3b57f2bfc72d799dc864477a5fea203a1ec6e53952ca504fe9dd0864e67c19597badc32a8efcbfe5348d36a99d496f4ebb1acbe9633908a453a77b576d51fbdc64b5ca8789ee46b4a19a11a4a78c53358fac689c475d88542d50cab73b0d5a993d2945cb6c61b95a82d6ebbd74b55d370d96cb48b6d928e6af3154ed5469a4e10b3533496a099d5e8d5ff7a7c0bcaff3fcc8140a76d663415943d7e8d53b931d0ddc9148a61922772e2a95d50aec56d542f924fd8264a0f282392b4e54ba34a554c93495456829763bf2853611672871e3bcf)))))))))
(br 119
(pk 8 31 0x6db17ad0f6ba9e6bbb54621198ac4557526ca16d89a95574bbca4a25c62a86c9b53d4623ba6bfac6e55d1082d117de24b2ac094511d74951764c73c89b9b363d5c75fd05524a1d55e0904138bf9ebbd4314aa23aebe4776d0cf49cc29c7210fe6675da8c7190489904462af67a08d4aa3dde2bed7419b774379dea2113f063a5dcfe6641e304fbb8889a1ba7c928310a1c47da875e4cc987bed8ffd40d433c5ae3aa2b891400ddc61dbf6cc504afa5c8664eb17557fd17c66af2aa9e55a8ceb5c4f17f48622455130a2c339ec61beeb22c64ab2eff58c3b446764437506a08cd755e61115922bfaa259c61d4b4dc0b9e363a994a79978123b267af5c4b3faeb1ca507bc796b97c568252bb19b6a9f0d9bef323)
(br 77
(pk 8 29 0x3fff8ca174188c161943b97c83979dfd2fd735e7c5233266bf79ed36655ff43544c51933157ee292d4df3bfafa5c96c92ee48b9c8ababea87b556ef4188c330dffd4a4ce5ab4f2fd2afcc3cd0d56d51187737c9526d72f9507fdb6bbbd4469aad2685cb23714f519798839545cea156c0b9e238645251c1a170511dde3b7fc558dc1de9e97386c8a48c95442d5cbcc539ef225d442623307794dde63f396aa27109c2ff26deb37dae93638e1fd546fb3ee8f23cc998d78abbb)
(br 183
(pk 7 21 0x79aac92ef19fb53e9b9e4be6a83f5f1cbea988e26a6e325923441af7151137cc2337e8646e279d2f8f3d455f98eb393cffb10671d285598849edfe9e29b8ab4a738e34d8aeb8cf3ba5541)
(br 185
(pk 6 19 0x2341bd166bdc45f97667597956f322e7f1533324c5799ca5f0f13d1a0bc675c731a0a5ec57f13c15e64d90705e7926c447)
(br 152
(pk 8 27 0x10693177640a9662f5add654625c8c75413ae39973d24bcb2e5890ba9b8aff4156a31ecb4cf739277110b2cf28e5724b7f4ab4b8b5518e589c2d70371c8c56aa34bd10150670a8c3762d76494c96e511897aa9b521c8698a1baddd5a8a1ca682d736c6ac53ee530950355913636e4f951974984c4627b101f1a29a32d8ad8cc29f72c3c289e2f6a94bd943d7c964a606e3a34c31a86ebb82c471551b91cfb81bb330bb4db9b92e05cd22c6af5a892d570dccdfeadcea9b4129e78356450e66b0c4782c76d1412717e91e0e15e90d11a91c8c75daac623679508c9a6e15a6fca279f812e15c3fcb96d4b114952ce375605ffa4dd35372ef947313daec97baa92f4a59af)
(br 95
(pk 7 30 0x717a8972d8fdc549a8deec9ea875b6d8fdee72e70c9b7151392d2fae648dc97326b908f9b5b5f7a3ce84bbab93a69a8f5497cf25eec028d9d3ace4ac3f0cebcdc3578e7297af81bbc9b3bf526463ab1d37084ace88ecf03ca688d265f8d2ad49452eaa16f1fccf3af63)
(pk 9 34 0x17669894c7ff157b5465593047264dbcebd4f17d3bf5cdfd1a2a595b57bba9aeefc743cabc64164bab1d8a4be89af4f25fe641c4b8ad8f9e370ad8d9eb620e0bbc839255af51ad720ef375bb0bb6ce08648cdff1bcd2f756daa85341986877ce335c7731cfe534739e67d17579b6cad4c78d0ffc6755483c9869c6a6cf2662383f3ff5d1aa36788c23e5499640dff5e926af8e22ea35eae6544abcb836e4aa0dcadaebdc71aa0cf116a217adb6a3779cb64e5d52e222607ea3c77fb4caa6b9bddf370699d29a35d5278e553f8f11ce3fb87433b2557bba9ccbc3db64652e4914ef5e90533f571d174382df255757becc0592feb9ec5127fef6babdce67ca296105ca5e9746ac89a9b8e48cefff14d33dbff525dd67152c6ae37163d2c88f947fbadc517f19f8c1af8b38546db932f16cf3b44645cfd6c9704b922052aac86e89dbb01b72a3c97792caa0b7fa7d2f59790c8534ebe41acd49f51153caa679fdde679dae477f5d9b5c22c7499cff92f2f35c8c9b9552d36037c72329a15a3d596aad86536769656d57d1a98fed16fa88a8aac4faae0b7551bdce71fcd48e5deb24a237b837ff43a4caaaf5f))))))))))))
(br 163
(pk 0 0 0x0)
(br 133
(br 151
(br 120
(br 158
(pk 8 29 0xa0371b7c3e3f1fc740ac26998bc36cf19ff9e708be6a05d1d7a056f81c28f9e6a2680e2a36150ab7d280d6ffd9fe040a7607c0f3e15409931bcbbc440d7fc35638c3e9926e548bd5c3e5fddbce9f08810eff4c6263d274fcc6e494238ebc6df03f6fa1c22b674921bad31aa836f48139698dc8b4c9d816631f37c0fae67a7ca65f6b85b9eab81e458b51ccbe533155151f848efcc3a32ff1cd1ccc12438248e6bd19178c72ba35550ff1a43bbd073ced7d98d7c63e1cede096de70e31f15984433af1e9763913fd366665d9afaa3516a31485b53a1996888ec6b471895462fdb5c21053bf31c875a528eb2ec3562abff8eb4a02ffcab9e7cbfe7c1f3f6fc1)
(br 152
(pk 8 24 0x245b743e1a0262519f02f3be645630bd47052dec43a4718a1edf9541dffd76e472f3fe9fe972a9858d575dbdc2f05f935ce5577c86c8a37a6e1f01130e58a5384bb09a1d6f9b8bdbfc3fe33e4ceef3116c227b7687a4ee5f0562555fdce137b8dd8ebbf2a4f837440e02ddb5d572f89eea430e86cbea2e7a709558808889741674bec3414442f0faae1b750b593efcc4b92f040722a8a15ecbc34dcbb392dec42e2eec4365ae03a15c0ba898392e3687a2f2eee7099c38cfc1d0e9093d4728e6f0b2c2e42971f90ed10d9d81f92dcf710f8d4e122d570bc365ce72455507d7c2a07147ad1cbc44bb37b84d8d7effcf)
(br 161
(pk 8 26 0x95e61f80f5f0ca16e7c556397bb2ef543276f91d7447b9502bf0ca7ffde62f4dd9e2a8373e42cbb5f250ca3235369756a7d44eb0f7986abb555f8bc6317bac1d279d894bb17857231ddb3cf79f5f915f2f345c265ae137482b9cf0db8a6296aae43d934cda3b4f8aafc6369a38139e449b887cc79e7a7cd31d96aff6a0ee6e64555db84fea1d471d5d79985b30dacb6bfe67ba84fc99e722a960863ea9bbe4cf5c534d9e1da5195f8a9d6e18d3473fc8c17b5e7512df7947390951756ea4b2e9daf5df851bf729bdd9a6195b0b68e05fe8783b73e679aa8fdd3)
(br 159
(pk 6 21 0xc45dd1bdc74d6d574f928eccf4fad43c3fb26d7f8c5ec16879109aed348a973e309a472d1eb88bc2a627e2525aff3c9bc135445e37933c97fdc90422e5fe4ba5327482bef301)
(br 117
(pk 5 19 0x169d8e55470f5278decf110190c66ff1c853f860ef67ef933c2cbea213)
(br 164
(pk 8 26 0xc61def2a97c7e2a01a1504cf71a7cc7d4fdde85722eedfd2c93cbbf9ba2fff964c98da6051d41bed6d71a716f0efc63674aae612a828a9f9d4cb10ba5f3f01f1afc76ff5bc5b03719e4ba3bea55151903cbb7eff1e7e47cc6132d55c8a32357f5ff3735d4f7f96cbeb232032a8a81a6bf5315ee3f1097dfe6255bb0abbc7cf3b4c55316917efcf2944bf7bfa4a9be78067c8fc5f26dd219e466cf7f81)
(br 113
(pk 7 24 0x1568c3f4a45a7c42ff1fdee1f8210fc2cea35b4d0ecdca3ee29c417851852a88964adbd4f1df78f383415ee954f6de7acecb2a34457f7386ee4a23f1b25d7d467e0aef112770eeda835aa59579b1db8a1ba7c951e9c2b9e1c9b973fba886cb4e145155fe136aafc3fa37b8f8b8cb8118415deff438e76f1987c365ab3)
(br 194
(pk 8 24 0x189370e62197635ce75fe1461a1bf780eec25fbcc42f3bf22a8caee889f2de13c8576c4fca2ef3bd2914ce9f91911dfe59af428f7bb0a9f928777a465fef9ef7b92aeb3a5577f8a974c8da7e2ddbc5bd9b3b4aa179b2eb97647410b027b6bae5bcc704e8abe53eb9ddfcf419bd35eecb7966319f0511c32d78263178668cd32aae77fea85d9d2def20e31512dce63ff05288bd3f7e5f01)
(pk 9 26 0x1d8d949739116cdd98d7cc77e7f913be36e877b798c73f209226996c9ddb55bcbf2365d362fcde9f9b87872ee43b2204ef39320c33753cba44157e109db92d86d88c65f4f98c2b97f44263ef2772db6b0e7788545739c226c472d90c97de5342f18bfa4fa2124afe7e2b55716a3f81ac7a945e2f73b43db7e33de31212cd5f19d574c5ef2fae195925d299b44c4d7b9c2f0a4b82aa9446a0d2c58c5aee76977bcaa62ae70b2c98c0d169a492e75b412d2e852ee328ddbde77c4e3074b55c7884c944b13a1e6d2de1be6e0b97d72abdcb24263765dac989284ffc059a9775538537026f58d4c377468f4b3c528c36d36a98a31485ee4daae4a327e25cfd7ebb985ee324af90162ed293643783a2734cf3dfae634497551ef778cbbd5950c65dfef725bce45096c47f58a2de1e32d28b1badeb25d28e9b1c3caa1f984c8a654fea8f18419b8a29da379d6139b81a4dd7d213b0fcbb8c7193e1c22858ed0f7e2e1ad4b92e4f4f254a38c2d4fcb8c59b8888ec6bf7acecc67f114641aed21f78c7763b778ebb47afca3c3b9bbfcb30e15c9d)))))))))
(br 160
(br 146
(br 119
(pk 7 21 0x212951bd675cbb55e67c928522b2cc2a2fe8d4e80ebf13057a1dc8af943b2c13e098a7f0ebd815e4211d3c88a732565d5cbb5940de748dd798cf4dfcccc532d1e1483f241bd80c4ee2f5c55705ffd65ddd45c81b97da8afd7ef)
(br 117
(pk 5 23 0xdf7f5beaa13018cd447b859ec07c51fbbce73c3e67816a936594eb6baae532196c0f)
(br 113
(pk 7 22 0x247b2fdd1576f3125af4042add2ecca0d9b7b9629c22bef8862e31bcdb69a77fa69d3584dbca44c2c66aa81816dbc89961f6def23927d88358dd3457aa1cc1999ee1f418dea6862f76aa0cbe611bd578a39a273d4a096df727e02d6a88ab6fef)
(pk 9 39 0x154e54f2a352f8165424377ca0dd05419da4adf0afa3cf6c4e153f8758a60edaaeef5a2e5d2226d487c1f0309dd8752cf48747c7e43b936f74afd0527f6af58d5061b0e910fd96dbcf2872191a0f01c6f669a4834d84af43e1123c73aa3fa16793ae7d4805b93aaa0dfdb53770ace44cc21c9a57a82bae29d4ac4620c4aeebab2a398d427df02937c2c7310b13bfe36cdb52ff0596dc577c62aa62ae9d01c3c6d196744f73441be9f0dd771fcb4a9e7526b958741e156d0fa8a1e5f410fc5666efddbd8b613fdf2a72748e18cfb4c9c44780df233411e2547f3698a59bbe5aff292539ef1ec16330dcf1219e4c282d75d1c95714beab8acbbef80c4734d0fc60bbdff9786768be9577ef0f8ea2737c446f65aaedb394dc8b0151a5cc5ee02dd1e46896d8de1f7b2ed07519cbda4d837fdf6c940b72ef9d3be66a40b35fbe894494e4e63bfde4aa272473e41fcb21de20fd1228abbac05febb721d12ef0752ef14dce115afd7a469a45f7ca2673e156daa8761f7e5fb19cb6f1b696b52e77f7cef3f16dda9b809757d0f55caa62f7af))))
(br 152
(br 75
(pk 5 21 0x6b9544f314da37abf9424943b9da0d51cbe5a87bcd0ecb3129)
(br 91
(pk 8 36 0x1d9fc4d51cd70b1ca9ebd57b6acd4184a0e1fffd46c44711676e4563af2d9d2a2788e76ce12179714fda39bb77ca3d4605ff9b4471ccf9a60ec15cd7906267443023e21f10757dd0eb5dbdc361f4dde7527097cf109984daff1da587476db2f85696a301bf2a8f73a3f88ea21f2fafc86ef82d75ff8c7b052f88a8ea36dbce5351058f888e699543e024bf3075b97ca6515bfd46f701d4b5cdac623ae9c21f3097cd3012aafd28ab3d57)
(pk 9 24 0x740de78081e970957f28313af495497fd43bd6031a889d6830da9314e56d06f184c8d1d9557abb823cca624d9ca362e0eec491ab8a0e6dcfd77e0977ce236ebd974dfd7a8a6de130ebf03c454381e3b016edd9340b9655e8975572af96f73dca456cb2ecfaee87bcc1e11f6f1557e7f2585816251f98a1e9f65dd4120ede4b532eafd0c297b5f88e6909a39764ddd88ea3630faaa16b5718a7e5d89bab9ed708e552a2586e890e8b0fc4cbb251359d23f95597ca7b5d605156118c2bd6db36b5d7e45956bc13df035973e878f6d56baf50676658efa2a8bd212a4150625afa67710fcb4ee6a8d90f3b06c7f85cc27ac8b0db2e5c4fcb9f9444c7f5ef13af162b1f4261b65bc1f3cbbb3c0b8329985540fea5ed3e433b5742f5ea5d770909bdbae4bb547e4a0bc6c4eb9)))
(br 179
(br 92
(pk 6 27 0x1efddeb11d0f3dd498abf09a7c362a2fd4a5b3dde10d5c62bacf72ff94799e3b5514773e7014eebc3e43c26cbef96dd34cb7fed97f2e11d7)
(br 126
(pk 7 21 0xd7f708bba15d713cbba3bd65a75b927db4155d976bb3c4b3e33dcd130b12ebdc22c55472b52ec41abbbce5509ba69b5c5112d9d7aa3109a7257193e635e6bb18b6aa5d955ae23ee52294d8d555cfe5154632ed32bc72c4c2699d6c70f3185bbb3b5052e3859eb9eaeedb7149b34cf3ae4a5a52cfef)
(pk 9 26 0x2d8b6e2cb86d294794d1fcb7895e25170df825a64ba978388f394eaf19525e8c51fb60fa770aa2855b55e3d6a2699c2b6512891e9f384ed11cf1bf25cf1c64a25af289deb878a2777c446af07255789a1a6d277034b4c55da2a8ffc4a398a52cb5ae6144e1343a6e63f73b4da9f2efbc0e694455751a5b55aee54dc4b77ddbfd3f7e21838b1f7c78a7c2652614dd576b9b5eec6eb43c7596aec7d4dd0e1b55c25dc50f3e7ac261bf728e9c4261b5fb2e4f8288e79d70285ecb22c96975fa4351c89b69fef984f59fc4b7417d7b1b12e85ab15daa975ee548e19282966c8a58b18b20ee251c5e5303662c2b104a8f329aef72137a7cf12de5c7a3c51c42bd22611350e2645dee13cb18ef88fe08ec5ab8c1be8ebd7909e0be8e874f98c844589b2de97683a66f27723749944222d1cf2ba5bc05ce63f86fcb21e7eae5d5e9db45de76e472cb0cb72955e11bb1396bdc2572f7a328f2aed55501ae42f6596bdc2cc6e54b828d596cd0fff8a2e4ef0b6deff418e7ce5a3d6d5724b2dc6f7016e68e0579f2ddf238e4fe25ed4d5e2ba694dcf)))
(pk 7 29 0xf63ffbce53b35e7ce13cf0fbabb813df9e04f1aedf8cf418944e87058ecb7b50ed882fcfb1a1e09e515778142c12b2b92276217cf8b504a91bcf2c687b9454aa1bf2c4b594557798dd8efbb79b41c66e9ae294d2d92e26cf3c557ef8aa6799a6ecb6d96c87e636ee9e47c39cf46bbe7b7bbcd3718ffb6c16393326c3e552d90f6f))))
(br 165
(br 161
(br 100
(pk 8 31 0x208a4fe497f89aaf43d742f67f541bb3663291a0b8a62e2f8147cf546ae90d9e25165e06e2d73c2cbb1149c4161a82f36cd0f5d0bc9bea2102f328bf3e414bd1af6abd3ef30de1bce512bae469f92d977ffd49b832ec3884502dbe973d706ba4dabc9967c53e6d9f553d070be8bf5326327126d04edbb6cd3e7e63053b074c7997a0892654d8cf53b44dc3c162b5d1553c4b3bdb11401834fcbd1a26b660f136530e057b48e0975dbc74c9e05a0c830e7177e2ed384297294bbdb3ccfcf345d6679c3dca3b4ec722539ff8c904726180ce274ee95e0dc8a6cf35f55)
(pk 9 31 0x4f73c1cb065a91a16ef43ba3d4f729b8f2d5a900a6ebe7ad175d7b4bf1396a12f6984eb2521a9eef3c96c565f77d3ea346cbcbb238a4c624c976425ddc25d878c7e687d92ec5f2dacaea6e69bda25d331d7937dbcf3633b0760b321952c663bb00ae8fd6577caaa390d9afea8c55b34ddf14fb71b3d1a37f58b26c5df9762c253a3e0d5ec5678e6eedab66dde7b4c8a6c936398716437663967c69ca32d8b6ce7cba630d5b0e60b67f7fa8014e1d914b96af984f5cac89482df77dde2532a4d341c3952af79ba6b6a27b668d2d8848db2cf4fbbe9e4bf6db7974af4b0f17c471d3f307827a6df89c2f9b579a69783473e6c65d9ba1e4a06ae5163fb35b30eeda915df06bf134ce102d4e7aaff8a8b28d05abd7d47f21b19d7db0ba9217821d97d8eec97aa8b6d98bce5f977c8d1ccbee233d7f6f0bbe312420bd770e238541e19226793ebbcd0bc47155da3b41e46dd0b33d0e4511ce9a5e9f1d81e4f17c83be5b672b7c7b5b65552ba39cfea19b862aede1ce7d78dfdcaa3109d3384d36deaf6796a11d770d31951167597f98aa979d92f39454de3b386ecf3079cab614b97acfbbf0757))
(br 119
(pk 9 26 0x821f6cc8a4b4f852bb41ea09725522e730e75ba79db1ca08bc73f2a213d2bd6c6d75d8914a0f54dd0e7b8120e79da06ecdca4e23e6aede393132a21cd28652c3f8cdd0a36cf486889fc049b3b4df01a7f6cd142f7ca89289e594b67ed41252d74ca4a198242e26b95d3c9086dd90bd77dc8d72a266258e6ec472dabd8d04aa4aa3678e67cd5210f8e4dac6a6ec6cd11ca6495d2651f1c8987306911c9092fb8551f229916cdb27aec42a7b189556ae7902ae99cbc2ed5dc8772a8e634929f66844225dc120e494382aebddc954fe5d5b6d9047f20e1780ae86ee5113c8f827b30caea50afdb1ce5e17f52bd2f799b3ea4a8a1fdeb5eae22688b6687da83ebaead99ee3f94784cd31157a8d75b3121a1247c327f6cc2f4b35cbb756245d553288ee520e8751a7cb64b6fc187f1b37ae41ca4951b2fef)
(br 185
(pk 8 32 0x6f8873c9dd161dd0e10a50694c8a350f90e36db015be4a452aff9c27ceccd50f82c8ea22a82c6214fcb60ff9fdf3ab670f05e3fd92c904c7667243cfe70eb85f05a0d45be069fc8654d99d4eb06d9c10fe2f02cfc834f150e58b3fbea223cf816bb111341e18f553d440f2abbee99b31cc1999d59e7fe3ef070e7b5d9a459ee33ffd4f71b11506aa752af7c1a7b91c41c1615b61588e7e66d9298f7cf632fa8bbe54788a82d32ad83ed71518f7c4cbd60ca6a223a9eaf9f03544ea441e633acbbd741419cb5486a790711d1a531503fbc03c8301eb3eaf098898ad563ab9458dde672f)
(pk 8 29 0x2d47f9c22f3981496ae426df0710dc4f7f9244d3cb6f3844b340a3e3374d0e611dc8cc8319ae91297a82ea4adf0dc662497daba68730688e450fffbbe1ce7e5e1fcf90fe2f7c583ba2f5438e64ae62e7082f9f512344c5ab54ed22f9a2a1f6de698fc7f87e7088a1377dee3ffb2b7dc5668e7e62e0d512525eba45ab10b0cc37dc894e53f2f3177c3e2789059083c5bea5d349496e50f8aaf8943ffff783e3f86eff1999053e09d4fe61726ca250e550862e493cb3411cfced4fa89b2b342c2b1f385d35c57f8cc66ae578375f77d3e2abb7b835e61b7f95483dfb3))))
(br 170
(br 90
(br 158
(pk 8 22 0x147991b2b3c55ba5a3ebf16b918cf8cf398861caf5f2fdbe0735c3414f206f7889d198ebbf3198b15a9e63bb55ce51a87384bf9f28f22c3a3326ce4329e43af68d44e8753cbf9e45d9e35116d34eb6bb11e59eab0463e667afc83c622dbfec11e09970d7d97bc8b53d0f3125d54cf72636f86409afe615d5c3acf43f942df337d4f7b29167791f3e2ee7455e57784dd91c2596cf9770a411267f9c0b2b5eb6dd346ff29e466fb0747de6336379df62a8511439688f5b31f1408eb72ecfef3bd3e63ae31189d77becca9)
(br 102
(pk 9 29 0x3dccf1b728c8c6e8a6c3cebdf0c73c9bff50f5920e7cc2291b72bccbaf3a082f7c87e31165bf796b88ac071f5aaea614dc8a29c6291b14f7c52b4d9b32294fa198e1e0efe7eca00d3ac51adf5e6c96594ebaec637d55f7b7858eb9e5a02664d99e22d4d2d798cae893dd3708b6109948cc0b766d34facb194b9df0d0b02eb897070d0e984e1072f2f19ab9374fb1a5c874fa5f3c978d26f063a9937dfdab9f7ee8799eaa2a8c2efdd6bf28257e8d5dc16fbdbcbf5abe1850f3e13f072f7e7b4cb54dad7729ae97aa883938cc8a0b6582834e9aee22599b7be6bf999f8c01fbe6143bce5f02dbe278bfae0a550db1ad2e834a69ca754f199aa061e22bbe228793622e8af71141baf32ede6c669720d479be5a8b398dbcc21b44e4f4339797f3deb7da7d0e02a7bbe62d52ead369edd743de64217cb57ea42f8917e1dca1c588f46bbe27f52a8ef859d43c66211cd5ebaeb)
(br 182
(pk 7 23 0x5d25f0140b9e18b0bef99f7128f43cbc55fb6b8b66fb5c2408143207dd0f14a6c7b11dd42474667f6fd29ad99cc20ccdd4cb5dd348674dee0b20f7504475ea1d138fa8d26c44b602ef84995d9896bdc84327f4ae7c4fa2b19d6d9a1c42efd90f890f9e7919b1848aac7cc090ac29936526daea79482ceb9e7588b7667afa7c0bbdf9423cf5ecc39c3a7cd941683db)
(pk 9 27 0x3892f71f4b4c1c6a6ca8323d0f474e1c32e5ce95fa72eb81fb2a4eb1d6ffbcef013cfd5763515cdc8777accfb79fcc77dd2c9ae97873131af781381723c132b1d614afdb78677e5c02647e784cbdaec6df319bfee0fb6af3847b7cda04f3e0b44d5ed7bf6a8e96d8d64b2a43f9d28799e6ff9873593daea7d886835cf13c5204f6f7827ccefb11afded9427e7492f878cc213a834e19640914b13a097bfd847f7869df740264ba699b2a7cdf7be7ff477bdcaa62d70f97d06350d3acefefb9409c3b9ed9702e7b992eb84db7789a6ecfd9805caf59d63e9c2a79694a6e6d2cde6226fa5d76efb1875b7657e78b3eae45897c78cbe52190dbc416fc9786eeccf611773eae5d2faaeb63be64bbdea79a6bb2b0accf33fd18fbceb2d8d47b44afd78ba6409b478aa87475bfba69eb9aeb78bae29d6535ae26c4d75d15bf11f35ce13ac62676c63971597dafee4188f6f86474c7cc22177cba1f6ceeef99ef7ba694d79cdf67b5e7c012b6da7cb78cdef0f1d5057a3341cbd7e8b5be522ad7b6cb69f55cc5b30fb5fcc366f6c56efa1e64f6a7af4666d156e867196f67a7deebbe5f9))))
(br 95
(br 146
(pk 7 19 0x36c0bb2af309df2f9857e87abd74768732290d19664e659c620c45765b016d48ab7bfa35591b2e867fadb2a0ee0f984b9cc35962b32cc80f3eeb0e67cdc9217ae2832f6ee55309d50e83321b137cf05659d6432d1d220d97aba796fe761d235becf525932efc261d8d8cb3cc2b8cb81641cdd0fc636f6a9dd3c3b02dbff9b9)
(pk 9 35 0x55d4740d20edcf8d44337c42787046a219d1152755f1e505b29d1ef0cd9404be22efbcd961615ba4fd3c65f9e3076a5e6aa3df861dd272a8172f8de43438df7c90fa9e41d838234890bc4717f0676bd52ef89e7577c984e0ddd90796b2178512eef9bf2765accf82380e17cf97cb8cbbbe552182dd11605cd720c165f13c869384a1edff4acbbe37f0b77075ab45c3b80e17a1d7a4da08388ec250f1f12fd0ddf5d13c73222edbf4f1497dd336d3e5f057577ebcbbc6017373a7b79afb60a41c24766ffe614cfd27c490b90dbc269e557270ae8ebbec62a356105bab8ad49efb621578aa7316dc2232f9b7742daf2182d75d75c1199a0fcb9876ce90d7404be17c3cfeb91b77a4f41c53290735e0cda25ce9b7d549543a3d917b2916b57e24dd0ed7cdc21418ece130b6cd4ea74cbf3e0ea92a20e1f8c178b67574e7be6425e0c7872e2d6edeeaf753c3456320e1c4f052ec6c425da78cb9028ca5d0f42fcb1c8dfeecec32c2e288ce1cf))
(br 85
(br 146
(pk 8 20 0x1486cbf7202e565ee332e2af7cda29d734c2b397c93a5e719593697fafde4b809bfd7c4a3c47eff68be751d4dc3c3a72556f9de53dce33ddae13c09d833d42c4de1f5e39778dbee11d0e8d49cec86f39df3702c89d5139d67d2e8336bcebe43fbe1d687bf1588ac1d06133086c443923deef9b568730f5517cefbfc611c769fa7dd0b7d7cc0b585cbf742d59ad5a2ecb3c9e1b189e612faee89dee5a6332cd1da5d376d597d42b0dcf)
(pk 8 23 0x36b6db3e577deb38442178497cf17f4365bd5d7df14ad3949f5fbaf39752e294dbfaaa728a449d2edb44201878a48cbfd717ea5e19680b7c27dd6bbefd3c27eecab7e879d3af723a64bf28f9cadb3b2fc0591dd88bba3b0f9c38d3708d2e3b2934d8c3bfb05afcbe0bc843b5a5def9ae526984d8dc29f1caaa52e99904f98178bb17dd29ea436058177e12216f89ee453b797c46792d7147670e797e16f3a2b3e54d4fb3d48f6df9d65d32e3e847138855e27ca4b781dc8b672b4bfb23be3eac924475dde7121f6da5c39efa0efea6eaf74de611c3e2f2fb1113d75e757bcc42c6766d03bcf529bae991c9d4709b2a8f1a68b5147b4c239fbb2e93aa1789c85e9e42e761dede1174c865fb554846d55fd7ef))
(br 146
(pk 8 20 0x17c753b0209c1a1cdf0599bf7b67cbc48a4da91178d5e5f9d5d132812ac3c20fdaf965a1cc1c3a5a4fdb32ec9155f3e06e5df6daafd8c733ac4538a1c8b22b2d6f10ef3db9b86f321765ccc563c5545aaecb48a87cf29f0eecaa78667749cbba7b6f6fe5d5a41806ee4549c2f6df3f41784acd8451b1560cb48322dbcde28f1d7d26f8d8ba58467e40b41a9edbc27da10fe706ba663ab11ba744189b3d2730966c749c4de1db3d1422642417a3c835e888c7070e126793c14766e1120fe414835da6f2e4e1966c78b2ee5d833cbd95ba49b67e5b9)
(pk 8 28 0xd7bf2cc73db1e4edf619f99e6fb21ba6098215ba5daf3c304ec63d7b6bbb66fc58d5722cf1cb0762797d05f88cfd2c6cb7293c5966dae72dd1335dc21d5e6a486fb7ac4fdb41635d6d55e6f0a4de44f33d66d8152c622360575e763da5f15b7e7cb3395d37ac08dd6d9e4ec660b41baa2c6f9500937e679e33ecdbea331d3ed363ad7c16d752e4090eee41aeafeb35b55f96ce1187d222f91f215f89c2458d87c5e5d813063a765b2fb661f209c9d31563290d27cbf5ef58a53e2797d063b6dff60dbc57e13085d047db537fa4e9b2cf1b20b2c8d9309d1c37ac4f2f9839e7836bed805547a4e6fe8dff88a66e709172e185c9ae055766a08adeb36afc9b09384be79c87edcf93f371526e04f6d6d4991065217955eb37d0e439584236e5b52093ce1cf)))))
(br 175
(br 95
(pk 9 31 0xb5cc82ad87433ee32bd593acbd73143e9d3a38dbb2041fadf47964ec5621523da8ee47b1491ee181fd7821aee5966928ea417afb405f6df8d5af885dae23b66833e432fb2d4416eb19ed51f3c161928e08f477282bf1589e39905b43651ffc33b621053a291d924d73f5fad8a4470782cd7410fdd0ee7b1ea904a452e59fdf20c0a27aee23ae1da390777c04be0b63678aca832747e7227ae8ab3c165f553af98c7ae28e729f36de91f41a913d5e15f36307ea3bcc73630791c23a0ef6f68539fbf35cec71476a76f27da43b291f3479f79c127c2c2aaa11c7e83743b9e1d2d9c3df23007ea93ca6b2f72e93e0d27bbebbb37a884ea3bd71fb18a6d7524f952a9d73c57bbea21f298248d719f6de8222bb949557cdb0e93ef430d4acb3c6f57964ec28472ef7abb9621fa8fce58c92cd3db9eb89a6dbc457a52172f)
(br 90
(br 111
(pk 8 23 0x1aacf126ac56cb2082779ddf0172b8af755c64e41cafc8c1ad729bdbdcd5a2e0a32662d8157e893a65379c16339782415b3b20928e0b018b9d329bda0f1e2f7550f63ff2220a74c4711a09072ee7b0f88f548a6debb2c4b72cfbf0978f88e1956d4de70477e5ff7b5dc572bdc660c7d02acaa9d10710736d2bcfd4bb91872a7aae78ab70c658eeb63cf1763acee53dabb1611ba3fcc02cb6283b8bf8751dde7f6ba3ca6835dfb33d99e629d6ef2d9d0fa51dd5e777c737706afd2e191beaba6b6d64b2b65fdc327d0f2f1aabe0a0dd077b5b16461592a7cbfde5f98a74eb9e2df989fb)
(pk 8 32 0x95ed74329b2eab5cbef48acb331b84b64335478ad8c9b2b6c94e12588f590eeb8ac09efca3d13a8c8b177125b2fae835b69b864be4623f6067ed748e497796cf486f535dd67c9f74cd7137ea4f8f8be452f7e5fb965811bf7baffda2e2397e765e6b8f6d7c6ef1f537af71513a8c9604e0d0faff54b6ab9163ef94ace5b274d2f4fb4c35794d3385ae6cb8c443edbce9a5e9fa7864bf659199865cbd7ce475cafbef9df06810ccd9b144715fd58c57b3a5f0f78f66db166ca4b9e72b6874e51c80b95d42ae2efaae34c17ecbb93c22c8e0db310429dcf0e847f66472e55f08c776c119dd71a77e5d74cd956554cf0d374dcf08c092cbfca62abdaa17f3d849b5df753a6d9bbdeeb270a7c66d7f3))
(pk 8 28 0x3f83057cb2d7a23892aa91073a157ee08775e2df996f0762d8b57b449554f53aa0dd04ae928adf8a7d655e57fb75c053b3a683059c22af311c7c049592a91ccbb6679e9e09f336812a57cf6b842a0f1490883bd812a4e473369ecc87dae293b0229006895260e9b877fb29af4e13d847d982d7473149dada0b5d70efc3a65aab9405e66ad9aba7b11c3ed99c39ff647ea3786d9a225333c6f1f19e16e975f60f33c4d641fdb076d75f8359a535edd11279ec39279d073f6db0dc28933ca8854f1152e1d1f5d6b82c4f30abc735b10e7664398a428ab9e223adbbf4ea67a96daf45b7b1d1585c7b7daf85242f32ed9c8e8ed9e6157cf80b2a9f75116b87cfe5e290a68eba0a2b3d9d92fcf33)))
(br 114
(pk 0 0 0x0)
(br 100
(br 185
(br 146
(pk 8 29 0x24a5d37092e47bf3915f20d65805e72b0622938cb85854aa3e0ebcee4557a4f5fbfc79d24492279ccf3c4388e79598d6c4b9d21b2c83333c456bf1fd78e413cec6673059c2379d365ac8ffa8761fdb0a9c2bd5f835d4b7ae12e6f3c57a4a45113b10e233772af658acda0b157f9902d7c16a758caa0a2b2f90d172d1e16bd06b2d770f017b6b28357a5f1dbab53d1a5a7502378f80ffdbd60cb169253f5cc224b90e976921fb07f391405adbac5b872187b76e5dae72a79d660e878202cc243db2485e72560bd0ef16583865e0ccc1f59b57cf81b3a99dc43e5ee92a8591a14545a86821d0686d97b6011311095fadf)
(pk 9 29 0x722d9d658e474e6e82494e21796c6fff88b961bfaec2833079f1986189e17884b30949eb73e59b65bce8786c17661bf65b674d374189ef3fd95435e6e5bea761d45e82765f7f910e83b9cc15f24905b6c6657eccb64f8ec09e76b9557cd9e5990283ba3861db0991996d4f2faec51f7e30a520f9436d98b7ff9beb2cb971d34f88e5f0ee82e5058de6dbfcb492024a5f0d03505be226cf2c7c2d20829d0e96a1ddc8c32e239f61662bf1cc3cbecb0f88adf6cce1c63936a9e1236eca0fce1b07d7cbbc622551995362e65f688855365daf916db0989e0bf1876c97656592ece909e270855c887f38450f07ecfb57ba6634cbb36366be7205713c56af9f0a97ce14f96ce9b14ea0feb8854f2fa089a8f5370988abc161b632a9cb135c23ecdf70f09b9d62eacf139315573a62b327d8ccb360b191584d0f3153731110200adabd6863d98cd0e1f8274f2cfc6f98c5e82af3153c4aaa394191428e4847266cb2d6cce1cf))
(pk 8 29 0x5d9a60c165ab2094513de9356dbc72aa4d8758de93040ffb37d171258b34cfcb00d0b131f19706022f0e42c6fa38f63cd246f0bfaa2eaf6596a35ae1f3f3ecec310b5325f7a430a3b7d496cc2b20b22c2b05a5cbbe53f14ba602d4c3c3fd728e4191417977e393206ad0eaa49b30c8617a1cead25a278c8a8a4344fd9963148ba5f376bb90db6a0d227314f1438acc99e96c96b2179d809a6ee5485a9925cfdb515864e6433a93c17d1c3b16f0bae3914959092e615fb5d47bb6302c561794c2bfe9535ccb314fec93765ac9d4e4c2871099068aba6c41787517a9bb4d4b9d4ec26da8b5ec1ae9a65f173ce82f0ee4cb4726c7c44f04afde730caaff0bd660a1cc51a51ef412865333c2c3f09cd19ee41602623f1cc696d0ef61deb968f324d))
(pk 9 31 0x149d73d2f35c531ec2dbe4d9d32199f2f725b05f977374baaa5dd199e6455878aa545d4bdca8cec5d859543e37ee83c0d5ece41c48a1f5ea1e55750b1d9246f19b23df7c6f8f614b36554bd2fe0e219bb965e84ba2ca665ae11859be874bd4824d1c976fb8a4beba92194c1487d95d309f9b432ba3b550267e1a119cc6b9aedf3f258ded51a8d9ae3f2797697e30166f9f8848674d4702e3513c8b1595077977e1aaeca40b2bef8b265a8e6549beba278e6c621ff0c80b6f8d476a57eef847ff9e16a6de149e94bfc7e5506cbd2d42c87914d41a9ccc8a4172c539e16b762d2b169373b2136f6ba5f8c75d790c323a77a6f82ba885fe07b19a4bd1782c7ecfa382d5d7df72f652e902e6e235e96d495432ab86c6f1daecbc537e1d8176b9cc8d2ecbc2f4385183d1c2d8b53b51c8b6102f18ba6484d56ba5e37c2eec6fa8e1088ccff8766fa297462ca69688f26cf6070af8ebf141fda8146f0d0a5c86d758cfc3953df09bbd9a416ff726fb8aba1bc5ecb1c9fe780399a30d497cb74c5522cac19d0316a456ae436a30fca829ae4210a6c97e31ce79d0f6e5b5299d8a7be02f32fd1))))))))
(br 159
(br 160
(br 152
(pk 8 27 0x36f03c22853a22c20cea93e67c560eff161327736fcf1120c2c17b32df224cf659da78b1cbb4a62abe8c07811ecc75fad057b50b809bccf115269f3a02dbd5fe71699e45a4de75fddaf80a748e2d7b4c99f5daae135a2a55da4529639af3a1dc295a24a36997e51ad5b16d3cbf5f2def32fca7b9cf02968124c05cf57ecf4b88f25e7ca3c0a962a61385b6ab809c8ba31c8db103667cbb92f984eb1f4e153c6254f6d19a6130ad5cb679d788ee5dbcfc0264caeab02792678292c0f3adeb46b94ae698deab9882a74f109b3dca26b2d46abcb8adee5dffbe5e95f96cabc625c8f4bb9f5a6162137833f2bb1b9426a30ed5d9e021d12761960fcedeb1258773474cde1d906749641cd2cdbf79dc837b102f92575b2ae1e1f)
(br 179
(br 115
(pk 2 1 0x563f)
(br 121
(pk 6 20 0x18e1bb1825a20e76d8b5f462d7a0b2f68a4c4422cdcb077aa5ad8b5f50ee549b2d365126d0ccd2fa9b0a1dbab209c5bdd516858178ea4c7e7721f)
(br 119
(pk 6 14 0x5ddd35ae474de21d37294f2e52d92d8d9e3d99883379f3726beaf5b51e72dca0e2f3e088af480e5346f678f2f9b7b668285e8344451f)
(br 126
(pk 8 19 0x9f0da0db6532e61c6cf93668935b1392f06458b57e544b2d3077ad2e62a44a3664bac51c998437ab87b6275a633ee4932d2db18977f58a920efc2dec494a95e4ba27bb2deafdc25cae1b6dbd69f55de2314b9a65b3855e5a2d7b24f1947984c9312a63cf09a3620d7eb9179a896050bdab8fbd8d960a23a2e69a526d13913a584cbbc97b57d196b7ee26e09ab5e15cfe5168c7dcc525b18a68c9faf6784cc6eb87)
(pk 8 36 0x4b01af47dfe4aaef593709a44f059a23c1665ff4dd3df4382b1099f25f5f10de68f1f487f70c2f795d2e8b0c46e83c779c95ccc44f3e2b117ac0f2cc263e8cd7eefa5c4bde12d7c5e71a3eecefa3334ab8ae41f5b325a6e50acfe887627f5163dc120c1a521ccc5be7113b12d4fa6e3379c7d1563b5f11a3dd606d8969dac71179db4d715749def6a6f46157b88f2e96398a333112326084dde03af4459726e42b5b12a9a158f856d318bbe5d483b6fd295a944ead49d5c17ad577152623b963827fcc741438fa5731c608ec92d41059f01c26f0777c4e832cdaf884bcef5913df92e838fa347bdc4a664fa2cc9a3721f15ba6b8a325ce334cc776535fe39e52dd78e46ad047d44ea42ab45a268ad6c7b79132b92d1545efa3919ff882f6c433e5cf)))))
(pk 8 29 0x1e79f2fcaf23d319f44e78b967c13bc4ad20e0de55d2b8c5213bbe2a6f337197f92cf17a7dc84c17ff889d92f60384bcc064c26b48e76cc949ed4cc879105e2b2fbfa613c426db631122ad8446f08a289403d144bfa0dd88128a6f67824c9091f107993e793cb31bb506038ef65de889341d7ba40ba57fcb1bcc2ef188da0f348b86a8ca0fbd79a273480ef39074d87bbd01c1dc1ecd6de41fd232436521dcc2c6f37299b1726c1e1bf3c1ba0e722f7b45a0bd6c17fbb24f369abcc26916f1a4ccc4fb12516cba3d77b94a45b9ec65f20ef6c1025cd07e5a080e62178b64cb2a19f845269f7a506039eb1dfdccb37807178c4ab34027bb13ad964d30802546daa3572bbcfd921ffb42a663b0cf3cf3c6ff15aac451f)))
(br 175
(br 111
(pk 9 31 0xc91e75fa32e38773348f54be192237962db160b7980874ed6570c2b3c5f0e8ff3a46e5597cb242c5e3af8510737b62c9f0b0ea59c57b0ee78ed6c3a617a847927664bbac9c267fa36ae2f842313a15e60b49887b33dfb8d30abda4ad567df9aa561b5192ce449639198fb78f72b1a6eb1a9caae4a6a950d8b72e7432c8cf49c8f89121bdaf458b2fe65ea0ffb4136e2d8eba9075b8520dd33a85827cd89f82689177ffcb3fd860ef9a096ad0e0aea3b330f6663d37e5ff28c928c53b15108c4fa5fe308f66a7eab62deeb863db54b508c2de65f826796c62c328e5db44b21fbcc6a3a9f0e9580b17fbce31d9bbded19a8aac378be25fdc096d460e4092fbcff56de8b800a0e2517f6b18b7e734a34f6f4a8ccc7b20e12ed04dc307e73eec7d1e0ac956f657111635f9da97511bdde3f3160b732fba587d169a715ed76aac010eae4774bfe3acadd342b5b4fb8abf4b8ff541f893933d4ddc56590c45aa54bf12d7faa25ad9d04b4c1dc126ac47bce7f99850653a22871ec4789c0b825e711c746a922a46393b197fe231edf77211fa4963b9e5fc1fb)
(pk 8 31 0x630942f577ff8098f3ef33d8b51bd9e47511fa08bb85311f93e03fe46ec4ceab8a0affd8ab2eacafef7d9fe79f1e792f4606e67be392a4ae725a87166abfd2bdf87fee7fa5d447efb67bdc0afcb04728cbbe3f3167c13964d9bed2fd2f1e8fbc6315193ea743ab3cc3feb2ef4ae756202471fb246f515b27e8a84f41bf37f7bba6109aa5b74d9e0cc1620208dcbcc064c3a63443174c4bda79d2cbbf53b2fce55ba792b85a92c16a9f74f08d6c4d127aa1c95e2ec9055e9ab3252b8966998f70fba63b313db66cf1988d8e6cc0aacf70d37b753f45dfea27ffd8ab0ac7415f))
(br 180
(br 161
(pk 8 30 0x2a7ef58c98474254f4ca430e99ee4dfea1fd912546b61faac731702ea4126fa2c45c4ab52ecab579b455f980be78a61e1ba6c22ce4163a6188e2aa72c83973099664090dc65c86c3b84d57579b4c20187afcb655b3d656fb8a7bc322ed5e87b3dca1cc255acfbbbffc53443f04d561dc54da5f1350ecf51156b7d2678cc13dc4d0cf72f48902e3552099b8244d2e534c2277ff3c31fa1e3b856cb2d05de32a38cc646132a2767b90bc3655acfb92cec827509178124639618de3ac5e394565a1d456904427641692ed572b8524b1563a7e2997f730876b4738cdabf03ff7872b21e08e442137a59d2537941db932ef91706f55814e25aef8d504b79cd90af7854d2431d6319a22d7b7fc0e1efd40bb55c8a8c96c764365a8a2e82692add3)
(br 152
(pk 8 33 0x293922b2c262680e0e2ff1bce9ad18ea429656d4f62af18e316f779e6df328a6fcc9ea4b1c91c036a44d3a69946b658950cf4ca039a5046f0aa7dcbf63f280f5f9abfe2a971bdef2b96576114467888f72bfc1e691bd0e6ac071354bddd42674d562ed328de4352235ebfc311fc6adc3701d7aeaf628cfce59ef488c6f3c5eb2ae54aeaf3a6243db94ae29bb2afe55e6116caedd5561bf3c3f994722d95c96877a557f4cae51326317ba4c52e4375ec3c296243c22def054b9728e6571c8916b0aae5b259567625fd3880e153f49c6655e8a88c0b92ff2605f49d)
(br 158
(pk 7 22 0x2d8abad996339629942932350d93672bf2a5dd7bbe29f3728e53f39cf0b609d98e0f13c479ab34b182cfdfe4ae4726c9337bbee51d891a70f126493f3a1fa4d2c83de0d30aa724c70c98bcc360b29ae552249d43c76ab)
(pk 9 27 0x2fa57022d6988eeac3145d57e6c60e2d56dec9158abe5413f215fa1e6583e15262dee29ee7479d6e2aac0807c98f9c59b8e54683eae2dedebf34cfcab96957923524e0a90c4b54a0cb8a434d75a4dc80deab1534c62cfce40bc4499fe782d0a0f8c93f0a5dda5aaab9e213498d56c765e9a4bd0a23c1e2d2d85a91216d3709afc76dbd0526cf5213de0502de817309259a137c580ab5cbbde9ff148b462314b26c7e78aca90a6d19326e540e2dec7d3b01feee4cff48b23172a4c2ef9e2214af2e3273fbc933203cabe50fd268313c161b7b923d1cb3343f11e0b438ec1e0fd491c9295c499f81c48d5a4d968713c76450dc16038f805bbc9dd777b80e0f752adca7e05cb161b87d9e0a2f01545d4c526d49a57e1b85f0f0c44743ddee545d927e4da57632ad5e6901d9e3b0dc2fc70833f77cea697b8edc99f927a4ac5bde498ccae31558ab7887dec42618285e6f0de492b577de91572a4cf6ef26512874aee9862c478e9e5ff9d))))
(br 120
(pk 9 32 0x1e167f7628c5e873b5ba46f05721f31b7c4f189ac125da633d789d0d7ce1be27ec1979c3e8d5e8fa2a7e4b5186c95de5b4f918bd0fa8c36fb4b96ce8861e0c8671cbb8493254fbbc87b191ff92e310de873a933fd9944d569812ec44e65ca7c5d9faae04e11cc3cf1517dbcf7e1bf268724bfd1e809a64302895c37b50f135469e5d906fcbb3f47a97f26db4d7d87e257a8b9a687bcea2be4982c3e7b5e98c653e0212fb30dde78bfd6d4fc71ca4d8e66189262f8bc0f37e1e2100ed371c3ffb5da8964e8cd5641639064c66eaa3e606429f6e467fe63b1029f88afebbceb3a7f87d8f2e7d817bfe590f63f38e5e24b9bc3aff708147d919cffb7c02ab3be887b3a760ff1bfdeeb2096331d8afcf7cf727dc39febb317f59e044dd133de20e8dd9e03a8af4e2ddafc6676591b1b5fb648c8dec774d59ef1b4332e30e3709f6bb51387ccf3157da9e4b36b1b244bfe017b756d51abbd76a2623b678eaac31ce3f64b9f8ed9e4275f9c21b6f8bc1faf44d397521894cbfcc6f1658170e7da498fde2f32cec26a25d91afe683a55874aa1e021d37a9eb7cd156761d8b87588064ea23293416cdd3)
(br 153
(pk 6 28 0x1da56a619240b9b4ebe57a8d219ed171d8d42f26c3b9146f3165b55e65f5b8aa887e1372bdc76f91bdf6df)
(br 111
(pk 8 24 0x2c9be7f8ec50f3b5e73c5f213026a53f3a311aa1e7596579bcfb6e57f8c817bc665ea34c319414863b5eca3f33ce8ad52487e332a45cde03deb051dc8b859c5638e03fdabb20e042b3137d7646a2314e5f703b97654925dbc5aa137acfc64b5fd0c9a867fc087e46190c91b8a13ef2af8c8705944283be584dfe4320ef3bb40773b40869a66efe54038e5fbd4bb0f374636cd5bfd4f6cee9b215c773da8b1cb367599416699f218f4a3db73c32b77856c509c5de7b251d9eff3ea2cb34aee21934084d817ff86593e81dc0a4bbdb3624a8a2fc57acf5996a88d8ec6f3f680ad2a2195e7259dfb3ce3aab80e1311a88df3f1f)
(pk 8 38 0xff3dc5ff6a21f8e11782fa22dad0ff6c8f72c62c498705edf3ed442c39d795aa1f65ca47a7cff99055ee2f192190718b2b5f49ed1367e420fc5eaf5e90cf66d5110c5c761f36337f8bdc21946dea0789e1b779a45ef58ab62c33be976bed5512cf9cf6e389fb23f0b7282f324303e3e73dfa8bcbe0b41c8f4b4c5b1fd8fbffab866423eded7f8bc83d78058f40f728fcd2ea2f2f82d0ebd30d4486cb00f9c17faf1073165db7cd5bd82b179d8c717bce4b219ed6ea2c951c5c00f9c4f35623d7701d7a7b7b4c53498f5e41df2435dbbf8bc6f755156a94ff3a0acfcc35138442c7190cc83ba8eaec3a213f084de3ecfd3ee13d21bda86417e421a22f0f717f7f058eb95bf9e077dd2435b8d5e91da8af4df63bb4a23e3ccbe2570bfcf6f90fdbe2f1da8b10cc33fefb23)))))))
(br 153
(br 119
(br 160
(pk 6 28 0x65a4c7f4b87337d2e553acb0ee02a7aec284abdeb62130e72baaeef5d79905e437cc5f89169ba7d74a1ee9a2d5265b09a96d4052ad0de607ae8de87af87caf4aa283365)
(br 179
(pk 9 30 0xba837781ae2f580ef396a7d466d668347f5d5f8432b86c6ae515876ddcb34ae0d0184aedfb7acb57e9f722ef9fbebc4fcaf64f380d2bad84de081e039257a8daf0911e2d34c57798b2c1ab299536048199d6532ed433966bb27beeb788d1599594bd5600e7c930186f55c07b6418e6aba6efea2d960579321b1040cb492bb5eb2d9a0d2de057919e9fd9c32ab0c949663f8272ecb19c34f2ead572aec8ab4fbdcac97a5fbc7c5a25cf585519cd8834a5574184c7ac0664b504cde4dc849767a056703de714ad80a9799291bcda610686c7c3787ca4adca22c6a9325dc8add5afdca0799de7b20c49e8790dcbce25cb5525b02f2ade1893c16e97597f633d55977bd2b912ecb2052d1fdcb1756311aed4f7213ddda7a44cb2b65939ab8e49e5504efc5acee50cb06bd6e5f8916bf16a2b2367df2d9b19727e5725707bce559b605b215cf8f89f1fc3655b15fc1996059787c26db15bce9f4ae5b41b6b371dbf6df)
(pk 8 26 0x2a99a7f6588aaa9ea315a7d89b5e506aaa95dfc19626585b2838631e8f29e6d816735cc77c4994fb314ca87a8bcd3faa420cb1629b66db936efd466595bbf94fb26da906a1e5fecd749545681e0fec526c3fc5df69b8f6c44979c15968bafd7edd57bbf95e64324494d9b5d659be228b99db7bbfa17551765ed9a4cb343d04c501bce0a8bb949484220f18ac80c94657e2d1f2cd1722e9322d98455497dd03cdf1f389f705bb6ce79ddfc444922cce5555cb43e9fa2d996f16f6faf864ac4e9e524c3345286d5679c4bc09375796f597b7ec0abf250dd2fba194f892afdcf3627981807fdd10498910076e55aae5f09ae2221b15a8c95647de42bcc8c67cd94457e1bbc956a2d99beeff2b8ab0ff3e2ade4f3fd8aba297867b5ef686c566d2ead675da6ef3ef)))
(br 115
(br 166
(pk 6 22 0x2e8f3d590d9a0d1141f74b31727d295433ca22bdfda4c0fd9d7dbeb72983f0577dd1f0afbaf3d4efea46fb4c1f1b8df62bb)
(pk 9 29 0x790f2d37b6cb54c23666ca32de7ec4906bbf849f6f6f9a4c8396b6697f9cd9b796a80d73f98addfcb51a078d54f67b76bceff7717df6df0ca01df427ed78c926eb35ec2cfb50ca92f3ca9e6980d7737c32efeef123be4cfcd950f1e47f5dfb10cf6978791fbe5dfc075bc565ad9b3dbda5dcbfb09d2f30b870bc8fdab43fcc09798badd9c09fb3c89e837acd94be8d43c64883cbbf9a68bb2ebdeb155dd7c329ed7d5b8ad281396372e8135c445ef658577702fbb6f7912f66b2c95eef2b7fd8f23e092289c795217add261b9bed9a34f7d44fbbf8b4fc2dbbb632865316c6baa2e5249bd95feb10c8a1e6ca8f58aecbb18a7b43e14546445aa7503caa2abf5773b455124a5988b66ca5e5138ff67698ea8f6ee34553501a3e7b19255d7527ad8ce553848b4aef586dfe3e834b46af7594bc0faebcbddf68ba79b5faf5969545b647985db52b02a56de89ebc2dece42396bfbc3ed9d2f4bf81e8d0979c6a2baf254310cb6f59552b9b41f2b72bdded0bb1511315499ecabc67579ed0d1381acb213915061f759787faa140d4aa5365a643768b6e8ff675790814d31a8fd2ba0dca768aa7adf067b32f4f90f7acfca4a63237b6d89d))
(br 120
(pk 0 0 0x0)
(br 111
(br 179
(br 114
(pk 5 16 0xd57caedb6a32d151959397b4ce25834263f972ffabec7159c0c037fa5)
(br 78
(pk 8 28 0x4fbdc3160312143c5a4c031304c1be92c59fe031f25cb52352aae2abdacb3c5ca73ee7f83cb4d71bfa5ecb5ebcaae933da17670faad7a8065ff5250c4fd6f0286b2d771902ebd5b16c9b55d375ddf36238c59ad7791cdfb6a6f0c9d65ce49b3dc11cb8a3547effce0f82afc1fb2979fc03593a9f9c8a96bab79eecf706e3f5975776b307ee713f2e0959676a8adca24d0bfb914973f19e8d57156bb55d1e7bcddca066adf9ca3fa5816e73dc534dd9a97b1658d4c312d2fbf5fa4be4d5772752cae20392f994ab9fb3afcb9d283c672cb1ff2344b73f9dbe0483efb9550f6f96ceb762a47a9606f3fd8060d5cfdf)
(pk 8 24 0x13f2f4dd0f5dc3ef3bbee57bb2cf260ef0cb28b19c2664994fc1ac5c9ed4a595b26f7e768e12b0f9d4fc67f381f97068ab5de4075d2e50f29f27cfd4603255b2a8faf5968bf629ed892ee7dc37d1aba45d2b64ad33fcc9d56ed70cf6e066f966c7f01cb51fe061bb54e42b3fbb0fc7bb172a7cb55da5977df2c8b7b92d966788de06fb40ba6e830f6ba517356b396bb0f8c910a018ba496093c88a2e322ab93af4d2d6586feef38502906f2ed00d5a89633b51cf7fec27cfdb56f8decb7f4455777dfe93098c5288d72efaaee9af3b6a9b34cad4ed0faeee7)))
(pk 8 27 0x2ee491906b39fe5f0dbbe618b70eab9e745c2891930c62ddf4f36875122131fe26e24caeb0b9e71adbc29a055404a288fd54528aa6f3fdee4a329702f7ddbf67d8cefb0b9633f79e625d9fdc5f7df7c3edbcd5ef3f87c996bff932adfdcb37e117be59b63e7baee952653cce7f061fc2fbccc56d8b54dcb78fc2635418900b88a3464484db7ae2aba1d06394a3b87f69fda170b79ffbc5b11e29de4acb1f8fa59e733dce05df2d1a37890d928fc1ab2147f97a0a175179b1))
(pk 8 34 0xaf44e935dd4f2284a2e5f2ffda0249cdcc2a302adff9cb961d0d3944ce46f592ee062a07eae7e24f5059b1f9f72ac83f1389ef5092ffb834fbfced9412449f7bf9821ee9d603059f6d35ca9e2a0d1bcd946a134196c5abf136dc2bbb94ff2bc05d67cc9a627c365f0dc75ca0cbd457dd77658d4fcbf221e32e387cd37effb07f0588eda20f83f0a59b49ae2b73372d5704dfa57ba93c7f319f5dc03de5f912af465e1446ca1a069f0fd5d7e0a5f77ae8fe73df)))))
(br 165
(br 171
(br 119
(pk 9 27 0x36ce3afaf4a0a5e9745c0dd967916af4bd10afdc02673dfcc79fbed4f751954daa5c71cd79b32aaedaf2e5790eb7daa5df264b233dfcdaa5efb511d0d96f5915ae966eddfd56396ee47b659c7b6cf33ae23a3fa9e49e37ac5a87556192bf6d6cdb5dd6512f499cc3637be45e72a5dd76a633ab977f1912fba12bb930778ba53ab19d6e93604e35d2d75cdb07373ee4af58b500bad5cf7d73a80b3d8c962e261555edb97aec36f5b5cd351b66efe6cbe60ffeea3191d00a5522e2e443d77738cb6db29210ce2f2ac4dc9889f6fa9d5b626ebaf71c6723834ae22e8767b6a4a5b33e379b6cd37acf79f1ca9752eeea26e34f6a943b6bf629e39e6c7b33ec7725729efe579f32b8e71cc83744eaab11853cc52099294b1fdcd33657ad0f51c196cab4ae9f72a8b6a2bb9ca29baeb95b553c042ccae94651a4ae071c421dbb678acc6bac70bc0242bb559af045de5763918ab24f5d059a5bea49b38a38ed945585e722b3f8abfb175572f1475ddfc92da9e51aeabb1a7049762b6c42978accf3ef329ef)
(br 107
(br 105
(pk 8 28 0x15ecf77f0db5d463f9cacbbc374fae9ed5d27d669f8e0ff94b34686c5663aada6510af1e6e08c1a17e3a34747e8f5762b31e6f0f049cbe7e9e433bda6a253f5caae555ca31b77f10eca1fdf0fec7516baeac85ed94c7ea0e91b8f2feb74991d199f45572e77082b8d130fb047f03766ff3e58a2126fca11b4c92386ee63f507dc7efe3b61e2d9f8a3c7b204f1dfeb71ffbaec45f1ded11a5fd04ad4740be38e0f0eb3d75d7527791ab7418de26bfd264655bddaeb2a2cd79)
(br 114
(pk 8 31 0x69b2823f316d1ab7978fe255efb7f4fb59565ae7db85b336525e2f5d4df181b3e79ed817c685fcd2ba8b86e708c89aeff8e22f2f7933c1bd46cb73ff9ae7e37a887087f0beee633871c04c7a7a6ed9ff866bcd9cf936ba63f37577d64f2a23f930e1fb05ed958e378e86e4be8cf3935163755d2ec2f3f57974c897ffdce31e9e699581a213a4db5f0d2fe1b7989aba4609795580a0d7533d31f3c21e399eadc08c70dfe99e75763afe4d94238bffa6ea2efa939)
(pk 9 27 0xd412c84c0b6641937b5174380f469d3c80aee50239d90d0bd7b8e49f52cf9967be4fd7a1bfd268757a2ef935e7c2f5ebafb41d97d1855ca60e6ca70a1e67a497ca1d46efaa8c7b3ee7a42f72fd81f8b7b71a10f7f12ea872b162c04ced4db3ddcbfe6e0e1b29f028730777c65ee4bfb456b366da8db87ef6bed0f77c6537c6668758fb6f3393c89ac64613504ef8bc0f3481a2e21a2681e05edc75ea1c6bdc7a9b6b2f24bcf3f6e33d2ea874bd062e7b4832f3a43dff371ee124d80956266472f37526cf293b736672978c91c18bd02f30f190a1d4f7d9b28433e4f869f31775ff51798e15525c645de4d768f5aa5348455c864b53c93f739077e948ff3c04ffc1332417095619932e33e236dc1a890c43bf5738fee9640ee1a56879ff8ce1319c9a6640bc65c9cc6f3bfa1d74fc1f9db71e1ff9389fcbc05f1a7eab1cbe5743f3913739ee821dc055eff5ceefed966892f7906286aee729e6d742fe194c282e5ff1fbbe41d99185)))
(br 175
(pk 6 22 0xa7ccab4bd0fd45944824de970690d7e81e1b8378d10ae2dbdb342e75ef3fd2fefabfed92a2d7)
(br 185
(pk 7 21 0x678e8f98b9b32549f51f9d4de1ffcc77ebc8d9a6cd92375ce22fde7faac56c91577e5e4bc143724c8db325cf2ec1c5de85e0b3437be977ae9306a5eb75ce74728fd0f35fbc372ac54e986cf7579d13bea28601fd4eb17218843715c7c64186e3960eeceaaa4f54f1d26cead581e216deefe8707145fedb62181)
(br 115
(pk 9 30 0xd594f52876c581e691dfb630acf3c601af44e00f9abc65abde77b3d6485fc42d3052c64a24f356a3adbc0f34fda9eb618dfeb28726fcc0f34bdd5e4bf656b763cd4a171bc9b255dca6bd57a34ad5b621194432357abb418bde92980456a42903f160bfab1a9e7aad9bb452830134adcc71a535e918211e6c6e5dee731c98d237f1ba373ccfa23946ef32a964863f15a8bbf86f0d79964372a3d7de7306eaaf710cdac69a43744e3279955e98617f41ed817836c8490db6e138cbfc54841942810ac37c61a7de0d14854194c03e62a4610a0ca62bcf106c35dc551e8a4290ca6f77db8bb16164085e3572a1edbd711588d9e8f6376a61b663aefe3295456b4f7ba0db16530521d784a5612a7bfd6487938e013bc3659816cd916788d415c55b8aec936ff51b54aad8b43db3bbd6a486e8f1964b1992e5cf79f5)
(br 103
(pk 9 32 0x165dad8b0dc2fe3f8de8b85ea226a34558275a1c1a7564d952f03ffa504d975e573bd2817ebf5677f7c561de508e3d46d79ca43e5751bb3bd2bdce3ff1d6c72c1d5c21d9f37b964c710527de594c9281a9753ceb592af2b9ebbe6cb5e7ff9814ac2b5b0ca5eb24af9b5f5ed4ae2af339ab92bae777c7a25f75d86e242684a72ddd0f63adddf4bffca5738a89b8595ce9aab7bda29f98f3627141f2a57291ab5ebb59ef1598ef690821bb4ae57f7a8a340b8e7bc7a32bcd8a26ea50f052bd2fde05f35ce05f5f2b8ee0dc578523d212c8879464d557f7927b1606918bb8df1ce9dea659f30342f1ddbf8d2292cf9b5473084fc2659ab9ed83578943c6473ca1d3548770befa9406f9fa425533701af721251b817f9f798f2b81a0a95c8fec1918a94bea6ee4af7697da2efb1ce8ebd701e11df78a38baef9b3155fed35ce54a52f4a5f1708dca11a9196c591b8eefeef8ab5cac77eba3477c921ec9ea4b86e32831df2f3bd4d5fa522bf3250965e39fba4c5aae755c0bca7f815df6c725e0ddeb755c846d7de3d12a0c978555f544bfaa8aae3f1912ff949aaeac7e8d510521720ea5fc8b918ca5eead98ddf36159c82b94c92758d0977fc9cf)
(pk 9 28 0x3a0a77c7724c9a27bf98aad3596bb6c5b1da365abeb8db06fff7928acd5957f68eebb84e8d123bd2a0e25552e715a7e6e36f5d27e6037fc647e37a8ae749ea9655713035b349a7c4a59934b9d1e356b6934dded7545f5ffdb3b9655715b7f06e5b37f2136b73957320477ad9de7f996b811547a55fbe259b93737f37a5c4bc35d537f30cac92aa805b16426d853bee7830ac65e61b1f4e14bbbe014c8143ddf4bffb8a9f235aa553753d73b140d1aeab86a4c55a61345c374689a629de8d0ee26bd2132aa7110bbe2a564616cce79ed6db90b2ea0a4bb63dbb7eb53d1a04f120d268d299fc2b9f0bceff171d0656b8290ae1fb88f5fe3fbde137f884eff3e5b1588dc5d767b4d1af7397551e4e38c9ea67d159bb0d585969fe6251743a652cb1d716788c96340d696abbc7483326d46e3bf8c8506b6aab954332f395df061789baae994c8d51ea1ed5798de3f5da7c77147fe32f74ba1c7f67a9fe77f7fbcd0ef486c2aae234dc265631cabf51d1342f8312857f4a6bfdc9edef91af739135f24906a1dde0abb21fb)))))))
(br 175
(br 111
(br 161
(pk 9 24 0x20d8d57058de63210856df21d3f3cf6d0e7ff7c2fe5f510713fc7650a22618340b80d97dfa7b7667fcf8e8de45d3e22ea551df7319c8e6ae2539ff31993fc8986b8c19ee16ff7673f1206db6353dd6f108ad9d171d3571817d49439128b8ec62c952f5f38ab6262cba86f7874979aae5df3566ef36318a7422aa25c51da58d31ab1ab06ada5e877ca3408b69659f35171556117fc4b3384b5bd8ebb98b06e47e9f28ec8ec329472559bbfbaa8d6cced5c5a1ddf0da8dc56cd8b52abcc54420e38ceaa2f33cc2c3902267b427d340b76816ef8904afa1cb3611c24be44317db8c978b7adbe495d4be7b719da059fbbe5a9c52a817328ec6983d9b19c853f5731b941535b2e2a7d567fa5c5b366ffa0545df4fa6e21259c8efbc77048e4242c670a5b02fdc05e5e052b74d0c8660d7c678d3ac3827b377c879f01a24fcffef3bce8cf04397b85a0ddf55cf0832225e6670710653a06e38a9e704f3111289ab823de8a45e1c6702a1d6e34c6f30acaaac5b2ae57df23)
(br 115
(pk 6 21 0xef51f7d90995954094de62cb4d7c553f3bcc966ae59831640ff817dcefc60beb9da6540dd770365572ab1bddd5bf803719f0b7ea88f241b8aa0ce883bf4dfc753e32c71db3)
(br 173
(br 99
(pk 5 13 0x230bb6252b5fa15d918b93fd66c2b3f5c46245571aae751)
(br 107
(pk 8 24 0x6dace4857b6494df5cbe8d418b7de28f7bcd57a33559f4f04809573fe511423856ca05230b3928362cf11a9ee5f48ebef9e951cf977b9c1da308c298b90c362bd4182990c95a3d7aabadb5ced0d8b7b13f2fa7db341b3ccf72b9fdc19229da143a72469f5cffe249b624851d5c4adfe32d981bde830776cbd4a307cfe174f3659bf4a8986bf49222110a1b28ec97e856b2495de17b887e8a53cd49725e7fbe7866475a5dc807965ae7dc9ef36cbfd1e1193e6bf4786836e40b2e7bb1497691dff1868d6cb2f)
(pk 8 24 0xd77f8cf5028974788aa3ef17cb5118101bff3ea780ad3d501a158a2f952aea2e4efc64bcb3d4e418b25e56f6962fab6615c690c470de1722e11b27232ef8500f09cebaac40986c95aa321baae05bd0bfad986d9838bbd1a426327d8aaf9e22ae26d9bc1a7306051106bfdb61b1fb66311f109dacf41b1fb964241c5de72f73b2fd01fdf739ae0a1bca61f45464e53e14c31c8ac471b879b627ff78d362897183f1a6bfb817a832c60c41f3c767475327f4423ea27d735ca8eb2b77c2b156ba89d16e7c4601bc52b2f9297702b4b66dc51f41a2ceed8b2fbfc69d50fa2b7feceebd24a9fae6b8e86dfe8d1f54f20ec765a606d6c751af7cfc9)))
(br 179
(pk 9 30 0x1c9d61c8fac54754eb068d410eb2d9aaba557632e39f75914d26b160175b411944be8f74d108970572fb606e7e82ff1f545074641fb8858acba3c15c05972d40e25483679e2e2aaeb2598d555ca1125a887dd505f37ae0af540bae6d9a9ae44dba2e9a6b909af92e569864e53eb9deeb2831bfadb5d045aa34373b1cb243281e97a0acbfdaef6f78a3c503ff4a8afd55ced07be4c546ff1977cf71f465feea971838c58597992b8bfe4cf701e561262933919216fe0365ea247048d7c9bf4c91f222d834ac4d1929a05c9dd46932283eb16b89da1fcdc47396fea28d1c919c422db3dc147dd41babfb49775ced75502992e73c34ad8a36aad856d3757f9479f92975939ef3bc1505df64919df03c460c7586fe0f1946f02c686eef3d3067a5da12cfb76706e5b2ae3)
(pk 8 31 0xaa64915df035bf81e41d6e9308ff93bf5702e6b3819fbdae3e8a8922b24dfc898a7d7120eb749be56db34388e5363231ce7ac806acc316972f4b785fd260b64a2fb7ee15bbc0f32ce49b4c51b3dc41bab8f91bc0b0d671525b25df3e49cdc4988892981e55056230d2e325322bbdaeff2a828af7c129497ff8cb9506ef42e37b25aebba1d9d572981e0d1504c108c99288e460cfee0d29aae332f3b3bc9733b308f192f647c723b4f9b281e7fa09b284ce177dee23b3f980a2479b391cabaa99ad941c41f0786755dee11f5cb3298fa6ea325392aaccbc67ef633f0de0ee654fd5dc9dc8a85d9e1303c924a05378cfde9377d5706b2506b23e6cbd441de91dd1)))))
(br 119
(pk 7 21 0x8ba8c1118097c78fd9771d51978d755224117f79875268d5ebd25f11c4ae759a6fe17f0a3e3ed556c7bcbd9c0a33d19f04ffb5599fd4193a0fcbc49041acbfedb28243e1d41ef419b2dce29a2e12f496de69f75d980ad3c7)
(br 164
(pk 7 27 0x10718bfa0d7a05de66ade977c82465b29986457cba90423b18bfbbebb82bfbac9954320b13cb2aeeef7f9144d43be7c1d7137f09fa7f062e01eff096181b8dd4a6f93a192c685cd33f51be5653e1f756779a0cbeef3780802ce2ccffec0dc725)
(br 158
(pk 8 29 0xab4c24ef0a85c7ec931ebd8d9e1dfb72bcc3f4f9fed7799fe335e438dceb7141fc90e86c1035b2a5ffbcdbf49da7f8513df2bb84f0689056d3ef9c9c2324f95098fc0dab82c85f241f150696a23617bd04874341f0b04efcd11a15056ef933dcf979e955c9791fb2ae4f8faf5068742f2601a0f42e27a4df2abcbcdb3a77fd80d55e5e428713b853fdc22f65e64a798a1c15f62a1b3f79aad9c47)
(br 174
(pk 7 22 0x1951b2bd7b8de1dce454ff41ef3d27c598674e5aeb7759f327ab978af1f3f1860de47839e1060f3ab31864103cfd9e99546ff4385fddaa7b390ba57997c9b86737f11ceba9070712f82d060f0bfb3de605c94480791c083797f)
(br 179
(pk 8 25 0x6392f750dd647e0f7da89da6484f0507e7dde31b9dca6334c44c36deb9c37127e4fb935ffc7fc155cc4ab4f9d688477b96cab37991af3ec93c3057b6629d73e1b591b65613192ab25feb2d3390a9fb1327ab324db62ab01ea37f8b557f785b07b25662883d739c86ec63f1577c112eb605c2f8a35774cad316a82d716c1a475bb84eea0f0e2c238edbc37132f05be5eef89e8325f8e82254455ddc55fa4879bfdb38ce821bbfc82e40de0990bfbae7837197510b253ecf57a8a5)
(pk 9 29 0x2371d064f43705366b572f1084af95fd58d5a592f2f9886c42eac6a541615d512e4b19f79e22b3c2986b3d3e2fedbfc7e32c9c71a6c416560654585dca03fcc07809e569967beef7f9b6b30dce48e61a341de4746c2ed3648884844ed2283c6da170d1aa241e61859792f088917f0c5a7371b6160c0b61bcbffd9abb8d97cc3464e17c94d3cdc8de79bbe0907df08f440af69f89f03e9029b789e25567bbfe6ff63ffedf2723f43b8a43cfe7897c2e2690d06cd18ebbdc0a0f098b869de84a0ee73bdf20f7c5a0a2e0a384de3f4bcbde9155131ccbdc33ca837983f3d946f1cd1755f6c62e69df449261cbdb16821fa9af35bb5e7c4fd11bee717bfd0564b84e328355849d6c2fe25fdb163f5b49db791cd25f38a8611d2fe3706ec305ade5e2ce2e535050728a0be57394d051fe789798619504860f06814878afe3f6de830586e1fa9a24649fd91f670be079a5f2cd0f9dece17f3bf6c673f05ab4d77d3e0cb0b9cb5cc76233e7adc4f29af65e8bf53fc63aac4f0597cc72281314ba6e23993df45e5e1fe797ec13efe4b3443f724bcc58e6463a887e5e6ad714ae32cf4a4bf5cf6e355)))))))
(br 179
(br 119
(br 146
(pk 8 30 0x5c5888a922a4d44d37ad742d49fdbb2ababd467898462f732ead8cd71acdc6236315c4448a935dbd62157ae86dd59858c26b28b25f546ac988573add1abb229aeaa0aa30d834e65584989edae77f59c9f339e2699d6615d55d3722a4dfd51b548b2adeb2d8d58d6f12c13624628cbaedaa558171a5126f9ea05cd0e71a4d8b510825269b915be4317429108dce30c22118342ea67ae6520ee2cd2520e358c437736f756693c3a854ee131fcb3643e4cc366be4cedfcba0adbeac5dc1588c76d7564943751aaebb18facceeaedc22462df45c8f5bad64ab1939ef)
(pk 9 36 0xd543c839287cb552dab19e2672a8db52222d58c8b256add9ee7375633949097687accc64f20c26676aa4db6d9b1aaeebc72672ad18f787a0a5dae3989e567be7894a55e55e50b5f59a6290ac4f6d43e13f6fdd473e1052b933a6e23a7db667a9fb149060c67fdfac733c421279a637e4ceb3ed76d6ae2defb4b015489edb49ad93eab1f6824f6d4ab95c729c98b54aa672ad4639974fed83e14427f9a2513d705ee2a92d49262f3ab49a51064f3c0ac452562a957db36fdc964536e1dfd135453fae631b6c23fc1638898f2fe877d904e6319f5105721cc87411cf5c2622ed427c99ccae64250a6b836aff709884d7cd87bd695d574fb1d46e7113b6dc9286de19d625a3d973c5d5897ae0d9596cd7e51bf3e0d1ccae19fb5d956672325704b2bebb343e62d167b1970cc8e44dcadb2bcd4a2b335daa78966835ce8d2ee7c6ae5f5973843cab6192ee3558ac32ce4ae32b273f66ba9ef))
(br 111
(br 107
(br 199
(pk 8 22 0x7b98a3304326f086171f573a1d887dbb21eb607d363f67a6d9b63f3e18c3c9b9fb95dfc9126eae53f43c3ea318cfa0d6f31c2dfe26f07bc64bbec55b9bee2bdd5751a4f6c4d81eff8780ddb3e8ad425b4d0b13a4c515b61390b17780b1fcbfbe4647c1facef2f193044239efcf26ecf10bbddf2aacfd8a6bbe6f8df3f86f22c720c99fee12d918440885ad8fd64cfea824da70dc2703646313f7f5f6f711d9ef96f8df59871bf3712e7e23bdd4d0c95befef97ebc4a34bbddc8f1668de9b825cb95b639489f932b947eef64f09c6fa9a414dd92efea3141dd607d6cc85)
(br 187
(pk 8 26 0x3147d1bc16ee9f6485ea21bf87eee85d452ff6b5df62a9be0794d114d83890b8caef0490bb1abf8a3172ab5e650560f6b82a6567a03c41c3f70ab78f799469bbcdc6fbbd443f4dbef3ca24dc987f709cb16555bc11777a44a7e917cf048bd32a4c71625e930bca69a6ee9f385b34dc195f3044bdbfa2ef90ca695bb6a831f111bddea2fb3273cf70f8dfeee163717703c4d6cd8a650f88adc24db6feff7da89b72f0dfc9bdb6b8cee1943ec9da8c5cf067661612ff7193f5143d0458b37f64bfcb6268b5621f7edae18cba6ec9445bff6bf7ab5)
(pk 8 23 0xbb8995e96942e1ba5fced06ea2768acebd5178d21bfb8ed9b8ed432e72e74cb13a5c7c4625dbe05220ebd5b9dee86234992f1f7d86e24cd135577bfc986053d23e1bbbef90bdf70e3ec6f4ca76b34470521eaa171be15cbc6fd91f447fa9341b6a1950e3ed9871608eb377c7d116b832e39a4483ec50dfd6577111f6cc16371716fef68656b8de5984b66ad41bf8facc3fc7054d86f05e52e77fbb41e3547fe1e79fecd20eda87dca1bc4e1df9783d9289db33923366b2fb268692f1f2c505afd11065cd0930c1e37c153689c62a1b3c6183f2f1b81b83fdedc1fafd0de5d26726d43fb66b9c85ea33c3b2f972bfc30ffc281a73eedf1ae67beef38a37e2e131f95a8d35980fef511a68b91c70bdc5613e7e4c1)))
(br 113
(pk 8 26 0x460fc2904438dde563e8424b95857045aa4cc9df440b3e0362289c8b1f58856377dbe5525fdc1f43615be61848de6337f57244b5d22dc2c84c99306d46875fa9382059702e3428e5deb25a1714df70a329f02fda4e0ca61906eed4697bc5815540ad5336ee9b98cc8ba68ca65a9c5ef116f58d5570b555e6e5dee22102d544b46f47b34c636ff3bd4d2816a24de094c6ee4f0c632ed50960d92644fb177d06c96f8fa557bb840ccb9bf9c87f9ba4c6a1ba8b356e121f0b30ca637a0d6770471a507668df158dc6f954676a3486f06fbd57fbdca68d97f1aa323f8525fec6f2abdd93b3)
(br 95
(br 102
(pk 8 26 0x8625e363ec3c4a6442f593a462a5bdc4be0c885af7cd7972ae7faed521adc531940f1f5925bff928ac4a3eb15ffda2cda0e6be383623d5eb0a06eee0b44277321302a5bd7d1e314963165d571081e23c692e16adf07159c345c36f58fa6a90a8dd81554d743c96efa5c6e2dc57d5df5c4364a1b8175c4a0d91b7c135c68ed8179865bc3c7faa2fa0f18b513b41a3f2c58547a569a37412670c828342eb386c92fa4bd75e2c8b83c3286ed5817584e5ceaa47b1b2fe0689bc69da15264bc5e05f9114463f29a937c891ae17a81a13df01a0fe8f0363161b442c25faa0b152607ace1b584eab9fdd743bfc3ede2c36f5ba3cf69092f1a555dd9)
(br 152
(pk 8 36 0x573e028f81f2eea5b01f9a70b244227baee2813aae9ba8cf4d9fe81bb327cd3461c3ae73f25edcb3064bc1488942baec1c0ae5cfd92a35ce361fa2c1f96eeb979b3a3114f9a9eb06ac9b2836d8171fde1a6f2f9302b050daee55b265e876cc3497fc4592ffff26dfb9920bd508d348adc4b36835ddf8868d5eb5b8b502722f7c349a99b714bbe4148b30777daa1ba2052318a2b38baeef8abdd2ed57cdc1)
(pk 8 31 0x1e7d27aff411f944b29f7badc14261f2ae472f06e7e32b6f68bcd99d544edf1250ab54b51e1a5e3f21a6e078588bbe4d974dc5944945aa59efeb02c0b1b92daaeb0a26aed1fecab4dc772f888d2f5f50e828f4f6f386f9b4dcfe992e236356325935227f75463d94f8f93706db6332e87414d92fef844c76afdc9626eef991ff142ce4ae7bb9075459c94d9676fff5cab36c787b6531345a8fc26ff5b04d28364b20eab916a377dfeeb6389f9793623c455709be49505feef8fc7f2c5dc5ae25f1407e48e70edc958faa20ceb6bcbfafa875058298feca9f0bc4d109d724fc47fd0162a83daa230530cfc7cf0cd4b8ff83fc9322ee7e324dc392e351b192da828cddc16ded747a6e536d61ea3190597cbfbd64b6ba7ca69c233b92e3247df355d60816eb25e0ded95015c16ab2b)))
(br 161
(pk 9 22 0x315fcad5aa26b343734c860ae3d5da8c676a015cbdc37beb6ae28c98a9634d57f194f7bc58d5211a637714263e82b9ee83954b22b1955847fe6a9c9551ea5d3eb2f73dcab4bbfeec7bdda5ed8f7252de32aa7d76a3046c1df45bd0d0b9a6da9bfc7a554b2d415a86a53b4e5eef8b5dcf698a0fa1ad321ff823c65b8711b0f1702cdc0dcd0c694470d2355486cd45c374df1c23ef888ed66d10d3771216258e63d1ccbbdab22b3fcc9562a83de05a8577894a96e9ad5591904ada1e55aae1aa968755d2aee131fa88342c16a96c6399b95aa1eef838626d9e8ad55455191a9c8884dfeab92cad7d62ecbb62fb8f5ead5c267f5567b9caeef5a5976b7b6779dee426ab93cdb7f3de0a880a4b72326d6fa37eca0a8ed8db12168731627d8a3fa51e1b3ac7e70896ccc7deb2a287b8b7656a0f370441c3590beb5bcbb1c8e52df2f5954492fef18bb62aab51cb676a5df14f6993ef5)
(pk 9 27 0xc6320dd55653e0f8de2384986b62c5bbf5cab96a0bc5b03f5cc3212e783035ae140ac345aa2e9fa1bea907aeb9c650841baac9a5fa76be6c9b12b481f1a12f7861a5689c4b8c6acc9df3e2c58fadb0dec81a89c651d7fe8dc91d1e01fd1ef0d2868feff4188d37112171f3d22f07c2859ca4192f1f6cc7f7c88893485e11b9d0e9306a8a1dcac62d4df4bfb8fa8316f2462dc5178b3f5ddce185e70a88fa82931f12e7ec99f3dffcf715b1426c976ff78bb23141e6dc5c65e2c96cf7f512f03c6f63092b36e5d44f4859e92a373955a8c656ed034ff2d9cadf648fd0e558523104827e24aa2aa256a7688cd4768f71bef91216ff1abbc58502e378a6a6c4b043fe281726058dc16a37c2c46c5f9c3115dc486f2f1db45c9441abbe84a525d45c51f0ca87156cf426f2f2fea41c63a21639f68961edfd1a092173569f729eee50e194cf47d7ad0f64bd3d4839a51a14be86ee283767a8746bb44646fcd8252d4371558b097b5370cad9dd2eb7349bcc9820fce475cbf51329091778961fcaf24ab715371e8e40a3c3628d4362b8221c69783eb94b1c8e6af2e77bac6495aad44c6e58787da32aec92a09b844a231f9bfb3d5bb)))))
(pk 8 22 0x17abd760dc5b3f673efdc865511926fbef6db549ebd633cf95e64fb21ef1ff0299f4605fb99cdbebd0f7d954866daec253efb33db212fdff83f8d23e50b32bd17ac6f7fb13344b55de633786e7ebe9d63eaee95ce1154fbdd0f0fbfc633f6731b9cef31815c3e7e4f4c4648af90988db607958aa4a7342e4347ad5259abedd5aed8cc7921f05157b98c37151a9551adb26cff2796634fed8eaf3ab4307d6eea624adb2dae77f8aea837ef2b05603c35d5bfbdc6fadcd2c71a3496f097505c70fa9b16f431a857ed31d7ac8567fc3c64cf5ee3f6204e3fb670c59d93447bb7c64558fd72f)))
(br 158
(pk 0 0 0x0)
(br 164
(pk 8 30 0x6ad8c31f6a963b2632a990cfcba3c37dc30345e5dce7d42a85c731cb503432a7ec9b9da55d4b1b3dca0dd50954cf83e06a574acf12eddd8144bf6b621209d7efbc37c99d45265de9367324dab4a4e835f56e0b3b4a6cf5eaed5605fd5ae93dd00ccaf0529df37648a5899c05ae41dd387abbe41e38928a1f7ca4c6e3483c1bddec90bd4af574fcc7ff0dad94f87c7f8287aefe6ffd56ec6029e3049f4a61a570d905ab0ca8342e6f14b4c8af91d4c9ab06aec770c90864a7d62960e148514a0f5f49d8673c2549be4ce5b3bef037fc7e55fec4fc12fdea9c43ffd8e13f63356cf77d262f0341e2447)
(br 119
(br 187
(br 146
(pk 9 31 0xa6b7114ddd5a17f743dae5dcb985b51cd96cd9ebbd0fb54f75b2cf98e59d7c9fa4f3df3d8cf74b365149a8615f5582493bafb1862e51e1f7b9925deeb77ad8c26321fe9a1aa5c643eb725ee2a33e668c542e0a32f7417dbcd3294c25b36bb9d58bc228b3650fbe5b506977935f5bc18a43e9944f5784c8b1fdb4d2cc1b06d05b796c7cdf6d35d59066faccf0c9fee4f9eea52dae4a3dd3685cb6cd20d4b6f592de2e64279ef06e9562f83e64bae4a565ae0fb7c4b9a1fee22db39eeab8783e1955c3e24ab25f58996efded83ac925bc25eb29aad7c3e82d5016ba8c0fc99262f2f575e9a245117ec453f990d837cd42f12ade9f62bb0151926244dacdf6e47dcff988b49e78aab2ce0f80df0c45cd8794c7f090243609b7b50885eb2cd0fb6b171c85185e209917ec758a72697dce61b365fbaa34fd901090fb69ad50cfac6a9bb3d8dae52827267ef)
(pk 8 31 0x1fc9b878088a1c5f395962f595429e267314b2b63156acf20e5907cc8918b5cd585615365906b653d694323792d5c874b523656bcf8297214d955ecfbb00d522462e4339f04134154f7f2ae83d340d2289bc7398365c75f17872620d528bb18ca65a23dcc7179e26296cab8781b06e814a7bc2aea76c4bb56795695c72451cfb8af826444730e77f9733d770625da90496caf862a977f2585137724beffb2e94cdfc16fdcdf8e27c982425827dd4851cc85e4c9fd74dcf7cf0f9e9c707c9f14a0b9624b3072d956bb3c61e41efe1363ec7a241178c702890167bd2e55184dcc19050f27852cf73f6df))
(pk 8 28 0x1be25e645a7c5639972a87ca64bde61f5e9492f22821f4baf86c736b89af967f763b19ee4f93cd34115a8deb1349484724bd9e1ea209faa5f624bd6e9957aa79144d31456d5510fa7c28f70dedbfab89158c976a156afca308827f1f3163639b5a20a3dd87ec830e6406e3a8a7fbf8f155c316aa994424bf186b5a6b5d3f6497897a20d25798292ffb5515aca7d8ddfcdf4b039fb1fc3eefeb30556570ab056e26a1d9aa27b8f915750f6d58f7392fef00da2bb87c7f117ec265ebd6337c67c75ceab))
(pk 9 28 0x1f91a7bcd8e5e325f25e58b6c5bfc375c424ceb9c1322f30584f64abcfee897b7e7c1197b4cb9c2a5fdeb29009442b04bd256a4d87cedb204bea44202cfd8944e10988986df01f8de651af28b341adbd5ef375228527d9c25fe359a1794cfc3f7388def516dd9194f8177baee692486e37abd476a20e1b9a5441e03fa94f1793f58651ae73bd663e5fbe616a2deb34bfbcd4c67c90485978c4645a6804285e2133d6334c1bac5857bcbf7ccbe25aff580d05978c997a7c176de1b94c2f1717b914165e1b84f6a37da4161165e020bea4905fdfc67ff1c978eb055fa46ddc742e596f965929f29989a5487cfe07f97a8b1116482c5f3fa356b325eb7b4dd574055f15afdaf166165df3c70fee7174ac164a3567a44ebace1fc861e591597efb8c96f37c4f779dec35c58c45442ca6c02b2877c73fc16df111354469e3520aa5f0d355c57d13dfe0aefe1be05dfd6f4fbe41dc2c4d4a37ceb67165d63e2cd13c157d7c9be0b135dadbc0a57cd333e3be6342416dbcc7ea3f115117862c46e82f87fb)))))))
(br 115
(br 146
(pk 9 30 0x2a82816345daa350144faf7786a5f3252557b99e4ad5c60bfb1c69c27dbc32462af24fed4eb6e1e408d596ba4431853f98ce13f9c32e35d1bcd2cb0a037aecd8149e750555fe2e05c0b771276caf2fede11526e23dc2db8be0a02ba32db25d52ee49233199ebcf1a1fbbc8bc8a95835ba05d7603be495b68b81ecb4f9b6542f752d3488b6a0da22289e557b5de22c6231db6e352ec68f2959e764fb7c46bc85e051140f6d92955de0434547b83538617a4e6ff9c453b52412328860a1780edaa4e127c4cb691188e39748b890d32bf384f8d1d94876092bdbcba8610d74acd4be98eec2e114d975be2913c46431d8e2c679fa1fb6d0fcd03486eaf39a4f6e6ed475f7195977a53a118ecdf2fc19ee0ab28bf99710551b9ebab79c674d804d4aff5b6f19edcad5aa2b1778d76a2e5bc0b758c2b1277974299cb7bddebf310bad82cf867b2f75d0ae9e54877fe789b4fe393e33f7918521a3f9dfe6018f55e57aca79d3dd58926ad533cb2b387eb2ef1912248985a056f29a77e3119df74238b928ee0c4336cade7669d33)
(br 111
(pk 9 24 0xc71245c4b1a2a16f3a895a9360bf3e7f68ecff48b6d84c744fb7cfcac0d37f94b2b46dd922c7fee17fd693aae45ace32c9478dda28fdca3b3e627c66cfd97f408d5aa3ac669ff861e3990343b8c142ab79dbde0ef450c1f897c835e76d8aa89377622e166fb94ad49b6ded2057da0a2d44a897c880763230d53fc6f31f557157ba7dd404221209834f97cf37685528e81dd6d245b0b63b2010acaf783bb1a1c8b21bfa1522ea3a2b3afb80524c883bab6f45d3e0d19633b4bf45e42fd2bfd2cad84c45aaf58b66446bb633f81601de6638547a1324a7c7479868934d90068c753e2dc08eb546a55767e25c632d8ec6147416d54fff8d596f0eef204c09fc72e32319a6af1ddfd0e594c964545656a9949b20c8c74928f4f5df4f2bbef1de1aab95a8fe79158c83ba488b932cf96f169ae13b1c7726c7d728ac161bf70af54b4d55513e058af5b1f533)
(pk 9 29 0x5b1ee6e9b2b6f936869c2fb6230e2daa4abc59d53cbaea1d3b59e1f9584916f977f7af195fb62dfe6669180999d76f1b365b6abe59e4a23c6161e186bab55ee89c3367c65df39b54446efedbcdf6db48ce3b19a7a252a6303492218eb18522cd94eb3f64659e534a78adde614a256f8f8bf777a7d4677a7f6a10c342c264dadcc32497517bf81a365c6d2219de1a058d4f9a57729a6f927e43a66b6b1a47fe1f8ed8c3f49135f206a18c9145446a3273a84621cfff924fe33414ed431930d0ef938443268de696cc9b678fe3f51152488c257c3a45e1c33f6aaaef722c3f612d0fd3d659a6120277a553c3ff5bbf9eb12bbce67afbf98d8432ef1d1fd7634f5d3ffcb2779d658299bdfce2992349e82cfe8c4305873af2d8fc773e2d463cf8482af8da9997c15fe921f950347afbd0fcd0565bdc54de076ec67bcbe5bf7f3bcecdf16bf218f9a04df7505b548d1aa740a667310cf884a73ef0733a43eabb8fa77a48147301798f893d570078d0272771349266f52d44324859f8872718fbfe48d692f854fee10ea573beecb277445e79)))
(br 202
(pk 8 32 0xff0367d716def96e91d9a506662a4524848dd26683873a94a6c722f2fa090cf33dacbbf9146f25195fa178f8a34375d9d8721b866bbdb3c4be2f959764d1fcec7fd44bfe16ae13ccbe491f1469654f908a86cde63b5f62e1d8bc0437330a79859e18ccb28f19f1f9c21f85884159c824f02bcd06330369e3f0ccfe1d2694fff15384be2782fce0545c4fb88b92f3b46b6fdc54efee12fbbc1626a1bbe6fa8dd014cdce9742a9fee05cf55c5a8f89757c4db492dc8fc8712da99e9c42c3a1aef2ea180a891)
(br 119
(pk 9 29 0xbd5b6759f3ccbcea798e53281be72f72c192f6ac7f15f5630ebce15dfc6dcbcc8b525e4bc4d7c55431d49261ac82914e6053a443a974fb2db65b7999cf243740dfce7d4b6a784e5e2d41a27884757e5b9e1d112f907d5dfcb64b1e1ba93ba4ee4860d2fcbc3b6596219fc5e4191c0a72e1384cf68d13cce85d064bded6cc4d5fbbf9bec71921acc12d0e8bd76ed0e62d16a75398344d725b6d90e56214fb94be5b90c5ec74bee2d176e5aa0bfa9a6555f9e216f5b289ddfc653a42781785bac766b6a05e43de778cafa51de0bc2dd2b50ee6fb3de6cf4ba72b78bfed08d77fbbeb37168e6e84365ed63755f9549686634ba888bccf6ef79073d4348655631949c447f37de679238f239213db6f5d79de6432daec057079dfb537c82be93b35db2b8f23cb90bc9b032facbd658c5a884cf0678fb843571ced8d5ca2b2dc3997a484d964ca1ab8b664be1d47e6efe44e640a7f3cdd6d5de66159b64a0520de4bbcf723b67c795f2ecfe1e5c8dfbbbf8edb285db577a9104cb94561b254bb6ddebb01e6fb1d2e2b756f32f9096a0d9af399cb6523323)
(br 181
(pk 8 30 0x19c8dee53477e3a9f371ec46cf43be4557ded45ccf220b31b8eb38cee423326aa2c23c1b86a1c77dcc78d7c8926e3f678b2cb0aa4461186847f2aa1db8fc51eecebf4fe1d2aa508fbd0632378fce596f90ffcc3f2ace11cfe1dcf08cd9e7bbcda0e2519116a2af31fd66f361cb38cbcc7fabb8a8b85216399666d10ba6bcf5472f965a8d9e2a94ff55c60efba7ebc7375df51795d96baa57)
(br 175
(br 120
(pk 0 0 0x0)
(br 185
(pk 2 2 0x10e2aef)
(br 111
(br 90
(br 158
(pk 7 32 0x18c3483916f93902b39ed96dbcc71a2393faa4baa9e7b886415479d94f3fc58166e89de64b99771fe98ce883a4ecd3d849067c5b786f8e190a3cccbb96ee15afcce51ec79fa77aeef33bc17fd4525c1af31cddcbb9d08ef6362a8971cfa44f0e058e9963a7214f687222359c5b0d5f0ce1a1dc74232f38464838749)
(pk 9 27 0x1ae2873e6ba45d38c45c774d6cc1bb2fbe393a4398f2f7a41ab2f3db19fbc949baf897b956774ca0d1d6e9ab2816b6051b92f058cdb3194744bc34834ee26bf122ce11c82e3ab7947b635623b192fbc3ad32fb4b61b8efa475cdc72390d4a0379564646a02f468d7b81ace7f52429abf73b363afbef32d9e93aef6da2891c9b36f6d198dd6015b5a3c6a3a77866ba5b6b7864e52f864b87bd9db3c43ee3ad816db4bf7cc7cb0e44cdc9bf4d714e297fccfea59f06e2dbbe0fa6755777981592c96eb6a7b69ace8576cdba3daab204ed79bbf3e00a170df693f5b341adc010defe9a2cf7898166e20c17460b96594dc832ced86a488dcb02e978febba654dc92d5534a37b5d632cd95775b53daadbcd9998faf9315e6bf632ff149f4a19155aa135d2f684b1c94feaf92cabe377c0b9729e5f1f49651dfbadc8ee798717cdc85b1d374b8156cf6505cb174f7c736e6ac72bed98f165866e4c8e4024b5d26ad8e395f4f94f972dbbf0628f2fa68e97eea0def25cf))
(pk 8 24 0xaa1c8dca302337f4323b766732e79f14974a5fe31120c5528d9d3e6292d0ee492b27b4fcbec6fef51e1a5dfd637236715b4d3ccba57ec61621258aa94b6d9ba68ce673cf32a2d8c9292dd4362221594bcefb80bfb960e78bcd5734d9e53426c62b192dc941a4f8880b7b4acba8dd59e24faf8ad0ef3339f87e2643fc8832a9b9917d3e728acfd8398c07dae8f43b1a9e131151c18cc42676d947932f9b69a5f72314734f0fd9c96db1cafa5c9fb24b8e9502f6633fd3cd8d70cfefb4052e5b00d91bf71239ef16caaf323))
(pk 9 29 0x323f77ce439cf1f86c3fdb0488d9ef308c488d9eeb32b192fcb01b2fd5115b966ee4bfe456be6b608c465ea68db97b55d629ae4cb2da0ce45b9f3bfe08d12b6cf7c9c88a46534e5bb8d95d6f325fabfe3f115c2a2efdfaa788e0227b3ed5728478c2fecb03447d34a6be4e577ff151f81be6a2efb149c48a0348ecb1584adcbe7bb2cbee51997227b232c8e44cf724bddffc2246249d6e50db66bbafdee831959778df8e3e41ad54bcbcd946f658adca7232b22b8c97b847ea2ef8dc63f7a1c2a779878e9c46f6ab2d77391fa1e5eaf265f377d45da097793ee66e34c33c37fcff72195972f1a7ca4bce9329fdaabf2de7fb853711bcc7eef89b39d48d0be2802e7c0bea835dc458d9d3722ccb699cafcbffeb22a758fcff55384ed2cf9b8aefb3eae154a4b))))
(pk 8 27 0x1c5149fe7a5e65b6d429eb9f3bc5e7ace5e929b9a5dcca2b1a4694c38278c876331fc890cb836d98634de234ae7f05e52e29da231fbbc178233f99d2f0ffeb0feb2ad87fe2a8c92720feb6aa1491a467f89c520bee1173f89758ce5958c9b2aa2ef721bbf9da4e1fa4d3fe1a068dc95f166ac42594926703c25b32de57348c893e72de2e4377f11e3319fdb64afde1862ed99ab5c5dfc650f7299ddef38dddfba05a976638b968344a9f726d13906ce430345e69a35f362918a24864d89adb51069a68d994994879789edb26cce89c9e90dde708a7fc339e69a366e233b49417dd3a3491c092d49b21a6e965f))))))))))
(br 151
(br 115
(br 117
(br 171
(pk 0 0 0x0)
(br 125
(pk 8 23 0x1d9164fcd605c921fb713d0659ef33d2de2dca7646bdb8ffdeb4232714e8892b76d00d671873110694d45b61f43a0c3aeca9cb039e5d91fc06833d8acb787dd32c8f7974710ced01bd65f299243178f15948172de83fb2dcf0dd338588adeb2fa2cb72ddacc539be41a24898eb41fdabcaf1f9d6f0c6f7c83426fb031e1e5ff8cb837888aa3d93d968823fec232eddf30e439fec27f16e359a57783cb43d3e61cc25bdae7dc9c1a59ae72dc0c830a3ee0cffb7ee23)
(pk 9 24 0x59a0c5fa757ed96e3fff98622015b9f95ef6f78923f9585943e37ea196ef63f0bfa4e8726c4666a9e5837889e2ff49cd662c1fc085e23c6f5fa61a4e4d9da5fcb57d90b7dbcae36d4c7154e9d6f4417489bf51ab33690cbf56f1bd4c2f3dded963f9be2343a0c3429c1795a4bfc481ef95130caac6af28a19fe05c92af8d1260c17dad4c7eef63220a604c5b190c7f0bec81fdae7013fda0e28d533dfd9bfa8e4d9861f0bd275ce0d349d33155f175e80abedea0d175c5f27b49d68f79ca66196621bcf960d32e88a65781a0c8906ef11872bc17adea269115f46f069690c7f5a3de73daca49e0e4f2f4cbb7a38031a0fe0ca69241a8e32838a4e1782f05cda4314c86070dba759d1124a65bdda1fd070e418140db87f0bf9e77b0cadbd47298f88e6619da5123966d918d5897975e34e2ff78f)))
(br 152
(br 126
(pk 8 23 0x257a432f9141a8e5eb48bb0f8ece9866d66bd85e34f9c7797ebcc43a5407a1bc315ae6cf01ba167c37b57eb97cd2f0c9b5df3455f3862741ec799b7a1df651eced736780b7f1ec3a4bba69b1e1d3b155cd9e0283eac216b80895b45406cf335d778fbaea3b1e432e934876f46989ca3d0f2ca2c2670876aef6512cac061c3aeacdbf66bb1acbda02cf3141b1eba557de5825d7ef679b4e8f51956332cd4e155caa6688985df64278ac5522bafc61c033352b3d572aa352bea8565559438bc2200a5679a4daf0dd584c2f636b439c29f83b7)
(pk 9 25 0x2e8422bdec9b159d13c5496769b43f810f77dc79ae036eb8d9348341547198e92d92eb68adaa5f25964abe5716231f664e09cf1bc57fb9a49eae94954c404627b3490f76c90ba0cdab29067b51f1e46af456c655069476d2ca4b01095d430d4ccba54c67bcf0059f473128e54b61267b494b5c62757e9558f18d2c19067fb7cb177fc7bff84c9d2dbcd3315fd2d92ce1631592b5edcc2ef3bca9ff57b98746b66928eb84edaafadcc227a852bbbccb33a26a9afdeb2763121aebbc3fa2a848d0a37be443a21d9987d7367a0c0c78604fba8381faaeaca4ea34be2ed7ca8be048d7b28477147178961c07e5a0ddf6e0bc7b4376839fb9ac1a0aefb9835b2c5e3161dd272f81e61bce0b38bbd714190d0ec78696b77a0d0f746f22113193d065f1215a577f97f3cb24503fb))
(br 97
(br 90
(pk 7 25 0x180974bf4870a95ee11f061f15a853e0347fbcb3b5af0f20649c61e6bc4beff20eacc068e1ae6a33ac92d35b8976c2e869247d5cdb75ec6b627ebc8c59439e5f2db1fd6ec773098172494c48f366bca6579d2deb9d06236d453cb45c6674d7164f52badc4f010915aea7d885bb9ad)
(br 166
(pk 9 22 0x539d01aae1f32d742e9d98c2ecb3af9b1e597711b67cfbdcc921b936f9b5c58f0ec0d6e3f9a45cdbf6593863decaa32a9a6a73af24f059dc9398b7b29730318db96574743e9f7ba497302099de699b9665ed4868a250d4bf4e3f1bb259696fef2178b8fea5b98b30bb6aa70cfbd897325fb45b1e4763d7b49e2e23553d91327a355180aef22a5a1ccb7dcfbc5faba7cb2d6f728c70d97e295fd38947aaef72ee9f6f97c46dd794fdeb25bcdb2ab99ee7313fd9411efbdd519ad5e599a6c7b6bb604a71cbe294afa30748d3f7895ad3eab8c3ee42eaa7629d89462dba708e8af79deb6256b0195d4c5d8ed4c01bd803316a7de5d534a3a5bc265e9096afbda35b4c35bdcb54d88c52c04ef2f951ac5784e3cb193c5f18ed9defeacbdd2bd7730f649e28534b733b4c4b49621010dcbaf2c68615aa9aec56b9627a76789c218f7ed84bdf73128132c7705eeddaf478f218a9d9152d3dae63b65a7cd6ab87661f709364b4f6bb2fb6a5bd3ecb0fbdd2ba2f5663cbaa689d731527a252be9d685e1ae58b65731fb50d64e9fa1)
(br 95
(pk 7 26 0x124f7597783e424b2d011d86a01bcedb194d7b2c227f03ec65192fbc16bc5374c4b6d9cc32884e8498ca506bc593d10896b993d3b1719826be332d778b56f89d674cc26992ce11ab5f153a1e022131e63d24f2b9c660659535e13770e0fdf6e35977bcf24f15)
(br 103
(pk 6 13 0x683056b2fb2bac8f7de5b83dd59d8fa369d15596353e406f2da806762ff9ebc3c818fcda2bb98a779a1)
(br 89
(pk 9 33 0x1ac577b1753ae83ee98e9acd8f45d29ec7d5dbceb9c535d3dde9365cfda06a58057259ed2b7f36e9c6b79159de46743a2b8701a5edcc0d4379cf2759ad84eba5cd5f116772e82b875d30a656525b5ce03a1d7b171d35942ceef60f164d6f6a9c26f206b7777a0d7a1343ce868bf2701d738a6baf70f82b1e862a94e1f8f9e432a1e77343b0e3be284308cea9acae7d58bedb71496f68f6ef2d92c15173f2cd3bce23da885d733ca1c96b9d175fa2b7b4e82a0cb9918a78f14c8683f3aee583ada9b7a1b1e3b7b7b5d590853db023f109968ecbf0b99eae65dbbc8d7e808f2c7851addf060ea9ed5246dbbde486cb6d49b5ce841f07c1f7b790bc74d36da8928603ee81996dbc9b01a84fe2a94e14b64b011d8857a74db53dc6ab9a1eab9b5a35db677714962b12a6ccf43fba15919df4e6b3a1e734baa6e13ae6030e0be97ddde4b0153c199a7f18f531f8b77474ced06060ac7cd6f73dacf5663c23efa1221185309974af4c29456f708ddf4ef39d2ca791fd0e25baeaccf542030133)
(pk 7 29 0x1018a92d97743e7921acc02c225778de3f8a81384c96b30ae231675751964769c03d67ed00aafc50e80dd1e52c7c7a25777bda2a6d43acd5751ff4560169917565f3d9eca590a8beb33088c0b66e91538d46c273a9476eacfc439a6c6a708ac7f597567b7ca8ce0fde77f47dd8757ee0277b56c464415ad92f79b6e65d8776138b72bb9ed8cb5ba1))))))
(br 77
(br 159
(br 169
(pk 8 25 0x759b6ba218bbe58dfb7647fd5a3459eae5736db4db47a835ddb098e7d58dffd678888a6c9b418bdb3236b0a5705fc4f5bf7678cf5db7f2a0ced8acda954e7b483cb11eb6bc888d496febbeab90ccba729310cecff87fa0ff6be87de7591119a1df23b99429b9a9de710da41c4fe93cb6bd1d98b1e8d078a4daa77fafa5a9941c40f13d64ed7c98bcebd63c8605512decb0bd329daf3b1e23df25a8dfb19ed47592cb5f2c79a486a71ecd2f389e7be59e4149f8784f8d2591ead1b50fec8db89b65409ff897dc6f4fe78fb8d219b442793221a91ebfb259f97d7adfe5232a73cb2c27955c5898f5b3ce3c9da759290efed903cb6dacf153ef1e4b29051f87e69623ad0ee6189f9e48b5122a57308c9282bd6a73bcd)
(pk 9 27 0x127fb79d747b9e5ed576d878bec0f55c899a22d1979e07be68952f16857618cf329b088bc141dad331ed3efbbb32cfb79ff0a9f7eeb9c443e4d80e17a34acfb32df67932309dbbeda5237f511179d3281e0a1b9971a1780e3328ded90071587d977a0a223db565f2c5859337b1e72c46fa4b0717d9426d41cbdf381e5ec6bdb5e2777b7ca0e9fabbafa3cb0c142f03d061f79d7a0386e8d19b6a995a4369c213113acb31c2f7b24a05d5e4b678c841f6ca8c3f39ed523b790bc07b98567e3db354eb9c2f8a1e9392c67a0e54e8f078f7f927bdabb1e5a47e4da652efcebd4688c38f22a5a4dae65e93c2f2e912f72d328fdb57f81e8d62659f62784f4b4e69313b57301c2f77c8a1f1a51b748ddb79df38f1ec0e37d215d4e0abab9cf7f5abc075c59b4f73213e1e4b3dd1380e87b2f3a0e34dd9f71a5f588f77a515a3f43))
(br 124
(pk 8 29 0x3c875ed86bf74e069bc7d06f353c91088bc433cbd826e155ca7098fb963ccf9f6795a7f8932c4689f6c265d186e2d7fdd9b6387fdb40d47ba7cb10b3a5f270ff942f1309fc037fcb7aed3eabfd9f614b47d29a05758b53ee8cf122cd6212f86ea47950884b6f5a8834aa5f5ce03111670f6d8984f11fca9e4a5e95c5f6877acb6350985e22ff6f89149b1fc536ed52b418847351579b487732f4555d87b530dde93b50c7bfba2beae212791e5b510bd2179ae7c79ff2bd441514a2dae58737f8b72ced4f89f6e0689f0e36a45ba41a7fb2287ed7aba7fdb9167f95849c261511e40d466d15cf)
(br 166
(pk 9 30 0x5fa8a5cee2210e75e5a45bd6fc4133536966ae5d55678abc34e2708c3ee59b74ae2348653b22afb9e53896fb621176cb1156793c279176a5930d19ac5ef4799ab99e4b9cc59efb5f0dc76e13b0887b51d1ebe1b9a4677172f88c79c5b8ae7114d57d730dc76cff653fadbb713e9279218a7732e8ca1b839fd8d6dd73b3c9e0bf90c1c4278ca1b8ec838cdb52deac7dff574772b99113893e6a28b9d7ebcc835e1a8c556e52ab9ae1e8bcd92afd02e8577b96cb2ae75ec2e08fd91a3091babe5acf174898bce769a57a6dc2ecf5181ef684f2c7b332e90c87ec86cb07129a2120e1957a6979c1aba1b80e7073b4c1dc2724e3c22f232f6cec5f7ddc476bd229bec880d73ae2792781ae5afa29f6038cc864595cdbb7a70be5b29a5dabc6bb9927f7018bea62a554ae65ad9a6e8927634908be523221213be4d2553c8dd9e27c2ec78f86a7d994ca2121835fd2cdeb2a8cc92252a193992d1a45b6c3e834865adaa4eb9c448b5e3ee9e8c4906984b57a33578671eb6886a42a5aa3bb0ccf8fb3cc7a59916bb2597d5f73a1)
(br 171
(pk 5 16 0xc9d92bfc5653772aaca9d421de79e4860a875d)
(br 180
(pk 8 21 0x5fa2c8694e6a6d6574a4ee418b67593a4a4d4b89cc2545dda576b16de1b083b81b7aa75db3d74c49dd47fe591fc83af5389876a73c9550f7381a79a11adfeb8bd9564f251e5f53a57509e21330a1cc86d1599579bf6ab8afa05c9b35641c0f02a997d4262cf63dfd7d9e4879615f760d760a27a572521af48c2de0d6c94c22b4ae625dd92effa0313d7a435ce7e29a0c59a72770f8773089effba3f834a73b5cd9e0ca835f487f61cc8c2b968710c3b531ee147c6f792350643a0c866115dd5eaae95ca59e7eb3)
(pk 8 31 0x1786ad4fec426d1abbaa100c645fe0d4ef662cf2eca9549f6aee9e9c7b84e5cdee555393d7136d072701eaf2d4ba5d7b1abfd6e42da94f422986ebe4dafa01a0e3e107f39fc7b9b4aabb9a4d355cb41b9dabd9a5bd1abd5ce3e41d7d7f5f687590a1a97d79cfe861eedc8641cc316c83f9f2cf381c4f66febb1a8742ea10bf94c0f03765ad8f8aaca5d8ac480a29a690bfddc1c50e0df7445b9965569a31605cb9cf81e5d622f81ae265c380bfbdd3d0c2e42e3287b3504bba3f0baf4a54c06a9dfa3b21c14066dfb0b161c7cf5e1badc4f09790fb2350d0703c2feb98aa3f5e195061fcf3e713c5f441e3c654393d13d7b7779c864db2d4d763c9d8f380ebee9079e5d1db2c6e522a12b3))))))
(br 119
(pk 0 0 0x0)
(br 87
(br 161
(pk 8 29 0x14e9b2480c419d7bac99e8b32aa489237a0d8f6decda7438a749258bf85246a684a8796dd5b3425464b3a07220454c6f63c372c3af211f39067f1ac464a3a7913f188aaf29a1d6500d6f013eeeb6cdb6ca3c12232cdb6dbdacc2ef2d36ac94c56e653a4bfd66c79b44f2c5be48ac6358196d0e7b2ed8cb67bb8b06a452c49879077d318690d96153f9e479596e97363cb9f9cb4aada888ab6f36a0f3c2181c684f0eb43fbacb3c47733cf760397536c79ed5e6d46d1c194a2a70b6cd695c33eca59157b2f7a8dee7b8c98546b8b385aae8f50b19716035993d13cd3166bb2a5a15492bd76b622cf627954ad4f23ac525d388a8d5cc5496dae79d1ebb7ba8e7cef30b6c65efd5d1)
(br 125
(pk 8 25 0x13e3c9f8a0ebcfd4787a0febdd660e299cc4bb61fc38f257dd5da3d29b6d4751e22c47ade1fa48fe6dd1f76796c2b253077f5571a8d55d67a2dd59c2abbfa2b6b43984f75d38c147fbec2750b6c95b4508f86aa65b419840c5e6fdd7725248c1dd65bc6a4b29985fd6d9496c46cf31ff0afbe2bc26a49ef7894556945df3be3524ae8e6eb11027df631f4759ab6d3a4a2efaeef72d1f59e996a3c7596b08c5dfef00cebb884bbddbcbb47174e8feda96501915e735bdc92bbb1845bacf5711f4c56de2429bac45c62cfdcb6a3b6c7581d4528630bc3d9)
(br 113
(pk 6 18 0xf38dec351aa3a2bd083819f479be8062479ef96526d13a8e515a2d50b6996c4aa192a633f)
(br 91
(pk 0 0 0x0)
(br 95
(pk 7 21 0xa6714279528ee9bbc94ba42491fd3d12c4c1f77bbea3b6bfc14d58b3bf745d3c55e924a5eea6a3afb64c791eaf486efae98f53a217a0c3e3fafa078185d27953f2e90f5e8e1e2962d8f24a98035338a7415c1a9d6a7b502607df026a744cf4033eb84eb1942eba58b7784c06f9b658fe431f4cf5e45975a951c1f54dd300c86bc51d90989)
(pk 9 39 0x53d93cab550b192fec5274936538133b5eefdf4dab8b49ce8f3f7b1646d759d19292ee62a8fb9669cb3df7479254c4a3b839a502e9f5da0c0ca17e20a3f0bd0e4921bb4cb3de888a88b4d7bbe2cb6ff1675eab8ca9a7d7a85d8cf693bab166cf50e77c0aec7908a797644363790274bdcebbb5343d919636d10f019b5df251ae8a8d3f66e2c08d7fbb19652a9f8db470b242595138fe3a3d2d7bd9bfbab2cca7274a9a858b743f29a7cda18f1303538792872c4dec0341c329b166aabb154fc5314f613b6d78420365a74ae2c7c3bd67741f4a54c643e8c7bac7d351931f7a614fd9064ee58314fac7bbd3e2b30a9a6cc7ddd7a8ef58b2ae90832f2cf4709f9df51cb2b197b8f0063f45a270e884eb7b8caf429fb876270ee1082dea531eed4fd90078f67a5d2991ef9af7b07d536da4eeac7f1f80d8d3a453075298abaa37ac9d2cb630fdb6f6effc4647c4a44f4e3fb8b1d6a350b6f14f70cbb3743b4566f9b314cf4f6a3967be3f4f453126e99e9651fd8f29c0c48a63f5bc833687d5366a7d7693aea1eb8b14ef43f5229d38481d6d10a9ebd363cb1af5664f48c29d4ce806aa3212d313cdb12916e8f3f2a4b))))))
(pk 9 26 0x36bbeff28e736d80c13af0ee33ec62f595467c31cc51feee9eca8d1cffc13ca4fc7ffba7a51ccf565cca3c87b6a8c06123f16a52266a8c6e7b6838aff72ab1f4d3fdb6bd538ccf220e928da136ca95eb4f680ec94ca1025e5978d77eced0911a9cd61f63c7e0789e57a9968531b13bf9e47a57a9ed86459aefdd7a76a1e625d1351b1ae7a38795798b1917471f80deb1d6a4f7db3a6ad5929a86e62a7bbbe7bbd6b9c568eb277c0c03af184c99eaf551e20d119ac7f8c5b43d5df457f561481fb446194b368b4f2b24b34deb0194b6ca92b54a3bbe6d15a30fd8a9fbc3f0fcf3470928e2636e35e8abdf31818ef6dbda032addb21fb4c74d735a16c7aa6371deb9a851ac66296dd1934d4e01fd9e474aa4b04ebd6c5322cbb3efbcabfdd5977eed53ddb44a11656edfe25d3c7a0ffdf699c536899f60651cc823477fe78978ccf50bc9766994c5b51e7e12eec45b6d91e4b4264589ee32d98cfc4b77db6efb3730b7766d592ed8deb36ac9177e1e4687dde5a1fe797313259fe324609d394fb653d0852ef8eae82b9addeeade70fb6a0ab9c735cc7ef75936a9896a7d5af7b)))))))
(br 125
(br 123
(br 182
(pk 7 26 0x28b681c4dbb6c7ba9af7f444bdf5452735679a611e945a54f69b5838f947f10d57f570b9e5c7e086a5607d7734c76731593d2581755d7e2a5a52f591147db8708c02d7db3d9754a3a9757e22223dfd49ffca23e9463d154512babfab611cfe3fa6b8cca0c8b)
(br 106
(pk 9 36 0x26259709c5ad073032e4fa493d1f3fa8a69806fd3a86ab5847d1e52e941e568fe79c5014b00ad948f2762a7b4b77f444bbc918bd4fae75dc54e9ad55c7d79b7147d0dc24a49605f63b251e6fcb7b63cf5638557251d8a94b6c965b10cf32ef1004475fa15c8a8f5e46da385faa5d4af8cea07c02464ee05de65df6c65b0bc97fdde11c18a38472ef28b92b1e5b635ce83872ee28815a23c549205cbb068755c974a25c6bf77bfd7a0fed4880fedfca2e234fd5c48386efe985b541ba88c112e3eef308de45152d94c7649033e4474bafd0687633f8f29715410fef107c0ca62217924aca25ce36c86c2355fd177ad26e7d18529fe43fe845e6e2b7fbc81977f69b7328ed3b07c488e05c55040986a734aeff7e2f25c528f25c4db45b6863c9dcb9710f8bc77ae75ed13c87c89060d0e07d3f44447c52e9224ad9271dbe4fe04d449ebc85e2209a4a1cb6837fe331b34f6536d8d51f491123d7)
(pk 7 26 0xb4750944ebc25af75fc4e0e2bfbdc257edbc8ffae6f92576787572fe7c77bc889de920322c9d24a9b9588bf651c442f2a2f4af2cdb60d795feb85e22f5a8e45bed8e8875ef795da0bff5d2bd669abc8b1a8fe4955d3e2b7dafdb4137f406490276dc9c1dbdea2bb019857e4f5b60a04e3f925eb4feb9d85aff11eba0cc2fb7f48b7e2db098ac962b2e021152cf)))
(br 179
(br 97
(br 114
(pk 8 21 0x2e75dd4dd1ec790c6a89afd79f2244bfd2cd7d07cfcdb57dd96e6df5ec7a1de0e791ffce5dec8bab78ba5887d0e7073f1b229aee7b4392557faf124136b5dcdc6b2524bac5bcf679310d26e51f7d14e0f52f45a7d6abceff358d6be435d9a3c0f8dae97a5f7aa089ef23e8fdc536937bb0cff41b598c6cc4e1738e69466bc369947f5db8a2784bd66d5e2cec6b0b53ab59660af3a506cfc59ade75252b7ac7895e56b62ecaffa1bc1ac2355ac7d1a9d6f5985371a3c1b51efc5fd04e31027ff2bcaf4b642336a94c9104bbd439ab2c589286c4bd122b16ade7facc46baf39ec8e13eaf531103d6ec49b5dd7e598f2cd1144c75bf1b22a2cd690ce7a1a949f3ac6a6f2dc863e11ff270973a572592ae22a491174d7b53e5ce9e8d4e13e7f136992cadd1)
(pk 8 22 0x51a2c4aed946ecb2ba489efc7e1d9a97c44971b20acc62b62ccb6238d47615dbf070caeca277f227b5e6d12b8541e316cafdb5d86cbe0abf7b8ffa813b15daae2dc546d66398be6a5bc415d3de34ae1ad11cd2977eb2d298a73731cb83b31399931b69d55eab8edb36a20a5996cbebb3acb792ed84a3e6dbacba5d34db51e5b12cae43d197ad1415777e517ad763f0d9b7ddac5fb59b5aa9b8c89e627ce32b7f86a6d25e576a8b52bcdcb3578731aad8bf764bb12bc8c760f9f873fe873ff9f))
(br 82
(br 187
(pk 7 26 0xc63eb8afdf6871abfd716fe9d6a696db6ef9fec45b1b0fdb4c7640af795c13867ea259aaeaf30fbbd6b8b0986dfe2b2dacafdcf5dfba4f9ff8d6b8a149fa51b5aa524fddb1afdfd1abd65b2d253b0eb16d7df6691fcaf1359bf1d7eb2cf7c563f7f52b9371b6b36c615b1865751c6dae1deafd5e7616bb4d173d1d28f73b3e8b473e9a1df1495f18920fa55214e5ff99)
(br 231
(pk 8 26 0x458a694cf20d66bdac98cc695e3dba2323d4ae64c7c50b55eda94d65ec7d7ac9b091192d76765dff9b3b82af60af70c0f9d88f6f3fdeb295ddf85b13bfdeee2b18fa2d42b70d88641f5295c57da2d4a29418fc7f5d7e2610cedacadbda95dfe321b5d6229f58472115afd5e2e97b52cc63284856e18f92d5ec5313970c96bf22cec1552a3c15521b4afaf898d2b87d9fbb188154f7c631fa95beac1d98a918e357bd64a63ff5d96cf72b2ffbe5a20e31f52baed3ed62538b13bddfe23bdaaf227f58623e4b2b81f0e3fd0f313df4e2f7cc21d95f754799d50abdd5d94d252aa2d52dbfa13359d6615784aba5588277efc4af1b147ad2be273cf642bdf7f8db16beeefa95f)
(pk 8 27 0x63294ae7ee2848a4ed765b255f8fa888c9fcb7dae275996db4aea2b8aec1f62bf15856eb119505f1f09a8fb8ad762351e63febfc7ddf8ed8dfd0777faad615ad148b4a9ac6c9f0c683e68f9ee9433fd30c6bb8906eb0cb08661c2a360d87cac2d41ffc32832d94d3ad498dfe7bcf8ec66573ce2796abd3e2adb08688ca15ad1c831230eeeda9775acb511e47c3246f7f202e31795f4a6ba295a1b11654f96b7df7d649f2ea8f2b92bd66b27ebc75b1a92d8eba227ca4efce2fd32465f9aac7be77ca957f5e9d30c94f7d681af647)))
(br 119
(pk 0 0 0x0)
(br 87
(pk 9 34 0x7c75ff97e3e86f185ad944e1f56afdfd4a5f7da0974c4a9b2cd7a4b298759fbfcff131abfa1b9b9ffeb0fd8dfd25bfc7cc4f7a2a55e1faccf895453e3f8357eed88c5a6db19e2221b29afd45f20d09fbbfcdb4aea212fe9898564a6af0571592813dd17a3ea22794df6826d11938dde28bb95d6c3e97657e7a5dabcc459ed96cc24a2b70bbc7e2af6d8fbde45aaecb2bffc53549c2c623ef8439f957b861b0b55985add837dcc2bf7f4b62e8d8d8b1bbf5dde7ef3e4ac2bef87e51f6cb73e5f85eb4fb7798688479169b93d11aaee7a5afea8bbe614af8ca8f60fa9aef9aadb1b12fd93625b2256a8245fd9afb6da89362357acbac2af909bd6af1fa0aed6405705c7fba15b10add35e9475977cc52cdf6e9a5b3e636d0947c45d54c97f14caad9f2af1f9c25bde0feeb1172c75c1826a65a27175912da7c56a27c828f796598a3d69754c547c4594c553e12179c2e9a95cb4a3ee2027ef8262d09bca8f79ed5d77a8d92ae25d54dcda23fbbf6b)
(pk 7 20 0x97beefea128db584f7798b14cddeb0b7af8d79de0bf5f1ba7ced833af88e62151c369b085b4eb7636a0ae834fc6ddf94cf87e756bf731bdec84a7e1d6a7dd1677c658deec47b3847d11de7308389669b88b185e62f75f5eb16edac953545be8e15ef8547c137eaf36d642f3694ad974ca8f)))))
(br 187
(br 170
(pk 7 24 0xeb6d35b162d764e11593a43b35ade4b4dcd7797df7a5c3122f997cdb61f71acefb23b7fdd88a6177cf83bf3021be173c7fa2a90be4af64385e18dacb5bcc76628a97c60ed6cef9b92bb6d842f11634b9905e85ccdfb415d116fd02edebb88a7c672c45158e613cc9f3f16c6594e0e60e1b0bc47be0061b4577c5f525dd91f1125db167a5db79df73b2c66e25d87)
(br 166
(pk 8 35 0x3e9930c8617bd270ae2d0f47deb312d91695e176d4470c93d71250b47c8b257adf77e1945116c9b7fd1696d8416ed992daecbfdf17d24239144f00bd94d24b1e5b6b80ccb5312feddff32173b0f77945d960d1dabe176d53e17becc32288eefac92548be62459e1d63cad5d17dec790d5d8ec4d912d965275ddf6794becdf79f783eb38c4a0be7d96cf630ccaeb89710fcca63196b25fcc19b8d932c651479ef0cbbfbf47)
(br 165
(pk 8 24 0x16aef12fb82cf0899107beec0d5206a08b5c67d8ec77009c1a970be0b1dc4b66b94810eca65d8f83faa03ea6bb825ab3d8c1b0a2fbd8656c320413f6d608a9b6acd0bd0c0bcec1a1f6329ede6d828e632434e2b89ef2b94882767b2967befbd3e026f024f6354aedb4feb8bbd74f8fb1949f844a6fbef8f61282cdb24512848cafc76d542e27b3db798a5db6109c3bc2e378353e1ccfc372ffbc6413ae3bc6fe46fe04af3b3bf1e3ef21adf706451f8eee862bb2dbedad8c4f6b9e46f319f97e3f9f3dcec5fcf0dea4d72c95f7876379949)
(br 183
(pk 7 25 0x1de3165fa197ee7b0dd7eb8890afb29a7d37578d57bed77d497ead4bf41cad7dc246f25abc1a7b19251f03ea5e734ab3b9bf95a9657dc2e6d02496fc64d21b6b13c6b194bcae77c57de1ed7c044f05d7024b50565973bda3d17fda696be31ef96696b85dd071f34deb17904dd8a69b41)
(br 175
(pk 9 28 0x261f523b228acc22eafb58db5f80d1c92645f2ed1f8a2fde9270dc9444c31a9f957faf0a68e85ca399ff3be367fcae3fe9ebf1cc7d0d92cbd3b2fabd2b85027472fafc3779d7afb45cf6da0df3c5fef1ed7bae18c3afc760adbd7a4f36d7a3227873453dd7c2ca12afba3b0dafa2792b597a522cee91cefa1fec43f7fbc56bae0fb0bb3c257e88e22f6b46b09a389e1f77d73b8a595645b749659af86ba3dc36cee8f452144b1763cb2bf95c35bdeb8da646b6206adfe1779c258f3157e92dfe6a856de23a8f9e06e8edbcda778c7b531373ef1bfa1b596b438b4bfa3986dbde71acf8d7df1d362238ec65fb8bd5f1f63520151f3c1f6928e64624f9f0f80985655e6d02e7b8a759292cc4b5df21d9f744f04f09f7053b0171cae4fb58cba3984879f1a88e1f323d215e71113d74c32fb3426f461dfb2e2f8b2deeb9df2eebf797aa7ed21c6bb14dfbcb377c24d7027e22d324f3be5712e668e1b4c958535f3c5962210b8fcfbce27834452bb59286fdc3db5ac9ae94b37464c5dfc635fbc2879fdc0235fb28f3e5abd12dbcc70b94c97098b83e6497ef83ec5dea4b5)
(pk 7 29 0x7b93ef33dae9b58c6ff7669f72eb17acb67eff30aaf063dfed05fe140dbf1a86a39bff3c9fd70d446c8a7fa2d9d9066413195c5b53a652fb2e9ff781ffdfb88eb262bf2d8ecb4f6ef19532fd0493dd6bae24563d3e579167ecf631d847bd2e29d90bdf659fe9eb7f5de1a96a65acf317d4bbcf3c6cf87))))))
(br 203
(br 67
(pk 9 28 0x36abf0af183f91eaba2e6f9843fa13fb8f3832545cdf7f4c28b35c7e098cc96c04e99ae3b20f188e07b357f74823dae9d30ca3f15bc1d0e3549222fbbc37df093751547318ac96bf057479f2d1a9ee62be1d6f9c69718e8e3b5eb3c7dfd6b27c098fbe003b747115ea0b127a07afc3767b196990478c36cb2592867dccbefff8562cd6f7823e3d779029be7349158c010a44f64a7588b7efb968a6b1f7cff32f243cfa176d506ef523592b6cbeff15afc7eef08ec63fbcc2f34cdafb9d1f7acd7faff5c23a90881023ef7ac605d777b209929e6b8d9d6b8ae2df88093d5dd7ebf4641e7b83e7e9241affec7bef92e22194eb0ddae32b89eddf5fa27bc87f1ac8b6ee87f0171bca2818839e5e622a78fe033cf0b9d9e6a688bc60a6ec772e3720b099687ff27ee904ba229c72dbe7ca8f7e8bf76cd2f932de25343e0fc1249beffda87f2b8a3bacdf5d308ed1475a5c976fa574bee089e4069722d2febbffdf0edfe319f0fe6abf2d3fc886b8c03df0c5e753c09cca3cae644f47e13012d415d0ff0b8a4c80c3651d88e6567b894b4df1a98c1bbe339e4197fe7ae0f9760888fca59e232508f99f899efb7)
(br 91
(pk 8 23 0x49c7f0d82f1dc19ec8a7f43b34f935fdf99773dbeceb2494c36ee36b2a1c83c78341bbd014e24566e598ddff16b9c94831ac78b6f87f35ba65b21eea2e0f692350da5d8f7dbc1c6f55fe0c468706b6f65929121c47791f2cbda9ed7453fe235f97c6b17b6c44a7df12e1e2ddf41633dbcb6a27a17298f83c592ea606c659ffbe42c7a2e5366ae2492298f1f41da875ed75c337ccfe0bfbe75af49277e1ca64a5f80dd1edbe5dcd63519d732c7cbb1736a3f8a8de4927777c4ad68723065d1ecbd4bc1ede1f3b58f43843f2432fe17296df09cf92091e35dbf743f23de1179b7)
(pk 9 29 0x5f229de2a0601a4892cbf3ae2dbc2ae9855de3f659105488c8f864bb9245e27bbd960e2a6383c39e6ef8886ff631438cbbe531ded87f5e8c92d8db66901d0ecb00d254865fe6b590ac676c33de53c21c6c483299653daf485e1d743779c441c75edc117b359478aac8a40b1e6ddd31383d1c430a98d1ccdb2497f8ecffcf2921893b577c967bb59f2436902350ab6bae298d2f6d75dde70f92476528bc2e2915bfabaff10916352d924366b314afd590fdf6e3de5d7cd78241add650e43d1dfe95cf70d11bbe0db580428bfae26d6fde3b221176ef908b5df96456523d8ac9476f759b725797174eb82e32fdaef729631db6c532e74cbb6483b890c8b0df214ae599710f2e9b98456f90daff6cd66b9afbedc0d31ffbe5b6ef35fd9066b11e44fe7ba0c1f6b2fe0a2e5b126c92fd5863d37dfae5df1885c7f9e846f4778fa198d1574bd9c5b6112497ed6c6b36e5b8d7067f1075c05fe52436320dde44b7079079e846713ed07772def41b3f915be077679)))
(br 211
(pk 9 25 0x2a24a4f8d7efb4ae159f5e8561c647b0fa912e92f33b6d8c72d473be0536b9683c6113b0dc69c798e1c6332924cdfb0eee8a4086204adb8b7ef636da8a4e279bfa1c3711bce5eb1b6c37ba6d2eaf8b7bb965bbdeb8547e2af37cc56a81f79f7068703f4923ee7bb6bfc7b9fcfb6c0aa5ef7db540442c744bf127bd8c55f6d53bcac1436f901439be8a12f645442c645a32b83e7ba9a92fcda6d4a94e5887471060153592aa3bf155c6de5ac9be9b8d46cbfead710993f2b97edaff32f18cd2a22531190d75febf0ac192be3fb04427afde0d9efdc46e70d374f8c5aae03312a8bafdd58ac6aff77b1a9318de41cda62bd6bbec064977aeeadb84436bd3a6012891b77d897196c02a4ec59b709ae749c1a35756af2188afd8daa9732d4bffbf7679)
(br 91
(br 219
(pk 8 27 0x77a0eefb543285e22f074381dcbbc8885e4d8ac13562293d0642eef3ca98f24541bbe41fc916218f865c787f22a0fec8241ddf4191e3c9de8b8a89ec7edbc8fe830d6577ac36ffd720a0eefae1bec8e08eb83ebe4db1edaa0c6e25d2e783e74d45947bec94459e565b08e7f8fa0f181fbe8ac85ddfaa8374c229328f8886e2b11a1d050d9ef614d7daa4511dde8bb1e2ac6cf0dd060a87112fa9bc13db7cef26eef3f875984f142e45a0a1a6e8328f0d8ec7efff729631bf9e5e8520e1c0d74c4dac94fec4447e64dd9e35b12508cbbbea24182bfd3e2a321b9ec950fb666a0dbe5e9bfde11644d426d16565e9daa237b6ddebebe58c22f7aa36ac43b936f9b3dbec439bbbd713f98c0bdf7931bbe467c9e617b7)
(pk 8 28 0x2fae815be8332e1d711f97bb510d8f7c88db6d5fb10e7f8224a0d96441b9d90fe64a26f75b6778685e2fdc447ae76688d112743411f45c0fbbe37071196d9df74c25dd0179c2e3a65a8df5f407250dd2eefae8ca1a887f63f1913f79b683248291e35928a8370aa274c86877791b777c6e7b6a8fa431fabd17071664b28d5fe95cda5359e7fa893c0aa577112bc552e94f77581b9b47d4445eeefbfc3695c644fbf116c7be7194f2511ef166c6c7a9e3e9655967bddf894aee43bac04bf2a7bafd3349f44f0722be633b79))
(pk 0 0 0x0)))))))
(br 120
(br 119
(br 103
(pk 8 24 0x3693c970570d7b8f6e4df1185028163d594dbfab750875c3a6a0fdcef8882156609e0b2fd347bb2679ae4296bf1ec0abf82fe84c4645517df98f73f1996682450eadc66eae433f3066f74482466d04efe8e0502bcaed75049c6dc3ff574d09bfab8a8819ee144f5ba8e613f674bfa7955daef30d966455cef951118f82390b54b31a92db09caaea6d41747afc46f30b48b97a3d3905ae7b51018cd7e641ede5ed314da9c5c9e23ddc4061f6d5447b45538348246bf04b7e841fc757ed53c496615d9bea70dc10697ea343ba9b49659bad64261f5c530c1a1f6a9a63a6fd11ca8adef)
(br 106
(pk 8 20 0x19d27da84a3c4c6a3fad518974b1cdeb5fa5185e21bec92fb52cff478bfa1e6846744a751e7cc39426bae51621a8f11f5752a096f791380ae8b76e824608a9d0e5a3555d05460fa8a57d8ff42bf79cb6235516df9694703aa337cb7c50f46117807fa750329bce55cbba5a21177c69d4309dde31a27d21fdc2366fdef909b55ee8f5270bd7179caa87825c4b8b08b4865c033fb9)
(pk 9 28 0x28888ea71438f6bb089eb3a51e3cc19b989f89e5a650f17bc7e97104f343570c3723aab85e231fa1d2f3e12a7cf1efb708852d5d9e73ae423ae4df84ebf50b9d67c768fc96cd0bc746fa389382b91d1bdf20d25a8f018870c27728a21dc98a9e4b5db342f7c83415d625a20867dd1e0aa23e4b966365ba89d7b5f72dd2e3c4e66e6a26fde178b3973b4c424463a0a36d1c59a8e78d4cc439fad826b8a714b9143e098da7cd7a27bb149c3be8ebe68e58a5b27d1622b0944e73c45ab94426967b86844fdbe791d019862e7870a93afd42e4572b888adf30b6a4b8dba687ceb3e1bee446846fff497a24b2daa839a2390e9ec3e09a8f06b8a04e1b2d2ce8f7bdc5aa1970511eb96c97a3d38113a980dc500d8d1259c1cdfef3be08eb9f0b3fc49e970bdefae167de6a1ca89d0dc0f7b406bb2127d6c6da3956c8eb265111887c8a612d80ce6dc1beefe84d3e2d3dbec25f24f35e9c460dd110f992e6125bfacd6d436a71cd0915deb2468696cfe0df7ae88364f34c8f69e0986dc50279b8ebab8e67c5992a6f4ef7d704d570dacb3cba570c8b2a96a58df7b8506fd08854f4f8343604ef7d70259f308d1a8e5bbf)))
(br 161
(br 103
(pk 9 35 0x3d945b18b0b2dbb02ba3d55d9ef58f764bbd541176cf86ea553a8845b0b22d2c9b9eced5da9f8a43a9d7643850852d47ff09776d57ad3730977c50d89ecfeac9c43635d39a8f606539e2ffa13fdb45f80f50bcfed67849773f97eb78f77606aec2944aa285e220c5a4e4311e61a2a1e97f09aafe0b110d5e4b60575c4da4bea258bbbb7ed9b5ddd424e8797b2302f3abb0459afc03ea8217aca2ee0b82c470e2edd9faf875de1b8be0b4e2a2595472ca28be2d5556e0aefba20eed1fe03ba240b156aeb75175019b41e77a6e615a5db4cb2efbcd91734c1564b4ed758d35d750d58b42e4553aa09ed6f4e17f1073faae258fe254423819d54d02c8d9e197cccd214518b0d7f9ace426ebc1c9dc0b94d0364ebb8de5df94ddb550bbc0d619742817dbce2594f34351c13049fa6b779108a8e3b88b7b9ad329ed428b818e6e251ce4bb6eed289df6f9e753b48edf)
(br 123
(pk 8 24 0x7b4ad46f3b424d2f261a28884b44169b916316f58c985572abb08c5d04eb4675973a81a25d63cab8a85c47916f48490ced01702dcc3944e48669618eb17832850ac15dd1c11f46ee2a132511a8c25741a05b49130914ed30c14230e1982435306f30c868a392261098565d574167a8dfe8b92fd40c7b31e7b6931f7d29c35b785ef930dfe0a15872fbd4be5f67ceac20c9166a19fd439d60d45044aa7c0e1e115ca08a9fc20e164705545577f8590ddedf)
(br 99
(pk 8 33 0x209ed5346ddb6f415fa85db55dc756e414681845e4da82e54024f1371721fab167aa4bad83e9d336938cb95a231e169674dff1150fd42cf3c0bad28adc462d91bf1d7dc38b4ca6988d572fbfc44ef18bf9ac8969c599740bbb25c29a423a88ca0ddc99d21ad53b4220bd39e5fd1cc9ba8844aa5dd58d80b112776f8bf13b446ead9ed534df36823fadded59a5ca77279b88035da0d39b4c55f894e7173d68a1c203069b62e1940b97d6e5be61539591130d9efea6edf6b0e4eb1ffbae9e7372d11bfadaaaea337d45667c1b42c0b74d3959ad1e45e8816863b4e6f8e609f4e9b0e69d28a90e51a7bb02e0389bf9579af974e67c5386bb453f9db8fff3238799e0442c1a76b5d38d6df7f87d9f3096ccf30cb92d466a4b8ed110b2f84f9c5d3476d3a1c7f68cf99)
(pk 9 25 0x6ffcdfe874b9d4240623a739259c23e8b70f3dcea8c3a36d39c950faa3ef0e992fc55de5132768488c0bf33dcfc87b9018ff3e538d6e11f985de4b51bfcef323ea5cd425cd69f3ca7a2eb748aabbfc5f4a8730acbbc35320d60b80bfb92c461359569abf47005ad0ee4030ae2f9de62d6ca2733e43c5ca77584a0a9fbf3955dfe12610db7ccd9703475d9391196fcc97393c80bb6aa7a20b1be24698ca67df974160496334ccfbcca975e65b0161c8b227f5a4dcb3145d6d61b57c4a9ba88dfef4e3a3c0ad31401f58573a96c5c74bf75879ee9601fe90f5b1d645384b47e0a4b55cc2ff0db7c034643ce67c5f539c96cb801cdca7a2be615b83a95cf557bf12b7d46113f14e75b46d5a415ba1d4e059122a8b91ca5e8e2fdc805074b2a12b93854e5a8bbf10986dfe4bef045c7a5b7e3f1f48f5ca3868577f4b69f3086d574b92dfea3352885a75df84a8aae6d0db5a15dfd4b98a5b53d9bb))))
(br 113
(pk 8 26 0xbf8c48d88dd3f91466b58d6ef387dded6ff045afdd473dcde157bf86fe9472307e8af3606edd2b8a725d3ddd409a6b425ec23ede30f838d77112dbf8738cb3519a6fc6f366333169457ca8d2c5b4d2e9d37181bd43f8dd4446221f5518c55465f553df14331fe8472a394f420a5f779477e636985569bc151ecccb325dc5d5eea14a01b81cbaa9666d31319fcf39cc246dea4b3dafc42ef51cb543173a96cfbc8b28b44f99fe09834d60df78a8089509550f4e5fd04a2b7c1530b928f71497557e29b9c27ac6c793992faa7f7a6884e29a80bccb48225955f26eda1c536d1cbb10aa3606e5e2e0dfb41bd510a8e7911974cc269bb1e35156ec22da0bd7c6224791f04bd96b58e5be3a3cdf359e546aa12ead551c6a9ba2e7b394a9f3f)
(br 101
(br 203
(pk 8 26 0x2d9e21a808b6d55da0afb5ae2c2db59c8987428f1f438cd6ce61d3c909046cf7b27796e7d463c8be03d4eac4467217ac993dcb70254790a88d6c860326d1a82178ce846b7b4ee37a8487321783f5751bdc6b5b3ddde870a117eeb8a1d66c5b4dde24dffc59a5014e80c34b746b6f51834943eef1dc1948c3bc271afb78fe5b8111ed42cc0376546c16776f749c4f2d6bb244179d1e0546bb597b9eebe2dbd12c756cb31a35ae2c96eb1ad4eb3008b5c950be546e8e1f2f3aaf71bd2751826873250bc4d30ed90e9fc82471ae33abde5933349f20602d9178f36e778dbc3c67b98deeb564bed539f3)
(br 179
(pk 8 27 0x255f34d4632197f92ad03e4a0fa8f6b1323870f45d3ae1f46b7c8f484bbf5a386ff34ce135d6d70c9604d057cc8af782f8fb5977df3743845fef76687dd35ae4f46a3911fbd0f05a76a93737d542577dc5884d94ea275bab3c5de9565175325a6ef0dd4265380a5b7682f92f8a866c48337ef136a2f1d77fa8caa878d9446225a24f3e46d5ed11b55a94f70c27c2e6213f55057c15ef3a63e2d8517d55e4f737f0710ca7073a682316ba87056f89862fea9a44717d8d1cbb2e71ed739abc88eb70bcd7f6ae23d8f9a4a2c4166fe31f20e2f234b8386d1a0b23)
(br 185
(pk 8 27 0x1f2ae0fa2e76c9c1c54217858bea29fd0f4f8bef02d444730c2f994a20f271034123488b47f872c9ef38998eb28f7db82259a8f06d382fdf5ef646c6b142441ab9d4f0454798776437b3b50eb72a816ef392d98ae73328a1c6f789ee1b2df144a322f28cf8aa6bb22a8aa3d53bbc2662bfafd0bc584f765ab335a868809da690bd1a93829c2509511058b47c1a154b1aeae05c3cefb2ff09fee3c67c995459a6186dde8adf5329d422d334386e8e1935916a782954c4be3faaea30d9f1765fe598d62fe30d009d5ade235f862d98a2e9435b0d0e37d1c5e8f83f3e467ca8e35b0dc8ea3da83b3d5f313a965af5c6b55334c33300d09172105fd283f73965cd179)
(pk 8 26 0x5e2af8de4a228bacf94232bc90f8c3fa1c171e5ab73c7a2f5d55aede0c9c9b505ee0d35a9ef22d4b17284b60f168b66e0a015b63331373925635a0aa3a84d20345d070ca850f6b94e66a78b65fa381e0363698be7795011b1cdd91a2fada1ea38ca1d8cedb224e51ef33d0dd904c7d3e2ac6df26e1f4381ea7f33dcb9d9a16beba3d762b58d30c2f438d69b1bf819d32194f50b92d1516bcbdcd611dbcb3b86c04d374781eb2394597694a1f588b1174eb7442207db8a3d4f2939c8aa1705a35ee1780829996eed1140a94a2c30bc1a28f2b50205ad86cea3e50915bb7c5b2316d17f353))))
(br 95
(br 179
(pk 8 27 0x2eb8a4ddacb65aa661674aee4f4654706e5d8ca9ae324225fe8de10a9d3e23a348a3781b8c9b0975b205b486483ae6a594b1ac37e186ac5f8f4b4a7970ab3d16d5c2e9d715fe855577b9adbe53f5167bcd4979f3fa654e882a9465472d985fef0dfd4bb1b68b4696bd5022a7ae46348481e25a9a1e23d6b6d197bb91449ef912ff111d6e235e9ac3e826be337c5c9454e9f630f9cfb854be44ef08d1da45f0da4b5f16f5e8a2e227149e6baf5177c88fc1c3284f33dea7791ce4c3533f15ce15e45d2debb02cd40b04724237f557e96c353875f1936369bf3e26fee612daf8e54caa518d38710afd55cc24a51eec1bda96c5ce95be37f5c61bba7c0d51cdf63756971f1bea399953f)
(br 191
(pk 8 25 0xd7bf5c65ee6b2de8fce194d0da89d66b53957c6636fad29c1e21e6ab61fb1b6805a41b4c9aadc0b96b5fda2df31518dc81654df0102c47cc2aeb4423f7a9c6b3cbbc14beda86cdaf33f8f3c55bc16a24f2aba2e17ae2191f0325c5a6abe97d77438163e2ff3868b87907ae90cdf27bcc14254c11cc28f6c84769aae6f85e4a79ad86a7e02a9cc27692987647e8a00ecf78f23f05c32a60bcb73cad538feb7842669669c6d9fa1653ed4ea145a3e36f7a8f17136ea537795f15145dd1e792fdc5c53bd4e6b2de4aab97c7ef70bff14c270beb26554a23901eb8a8e568b4481adf1ca9a8e439f865540b5b918abe62a9cc3cea13e1fde7c2a226b25018d6e4f654de9c73de29ada1c4a736e218b54115c63596bad1c66a992884d2ef63169501d1bb)
(pk 8 24 0x6b43dae2d4095b27b18a3b349e2325358cd4f5ae28df8205a8e3659031295066160f166dc475146a8e4220e320b925118527cb34e6d191543af93e51a7d4743a09b54f25a34b65b67bc278f816a202e0b11910c307c2e598ba1cbf50c9f330de35836c8cf79de768f816b54cf650172f656e1f1a97d43c9e53c55bed52caf94f2d55586cd13c8a5af0cc21b7fac9d666fb9fd10fca08661cf0c341432d6594a0f918330457bcb2d725f8b8cf490fd5739fde43337c151b7ac8a210f9be5be2aae4a19d90482c838ce7cf7ea059a9d57c8e1aa8a7c3b93f)))
(pk 9 27 0x53c4e2bae6b7f5374b8285e2305a984896f5916ff2510bdd3ee2ad9ae4b8212f5d366ba6e210951c16b45ac5209ef1829913d134cb7bd3ec7ae53f479deb66bc11098aa3c5c536917c5fb2aa7bacc3c049137ca8575cf7c6636b137974dac82a0f4ddc9aec6467e0fe1fedc450af7034b8ea1c54337bc48d5374ba88ead25e343e15a38a3959382a240f2c8190965a40ad7025f4062a1601cefd7a125daea1154b35d42b77ac14be07a7c95de3a977fb68bee355318fea7add0e3b0f4b8bca7b2a205bd8de8742e1103edc8608caac9d008ac3c3785689cc1da7bf4d7398b885c95464597df223ced4385899685369ccc242285a1e5f1d7e2ff09ac86dbe1e25b8990ced3935ac8882973a3861637cb35a87d75384a37bc5a3daaa544b4eabbfca751b943a1f423dd140d614387c46ef9f0678afea3219169f53954d28d4bbdc53e8c2e8786e0287f3a987b3af72d7478a64da5c5f17cecdc5bd737ca8b7ab17c466fcf8166a1502059140d4f07d0c2a6607f353753c053ef719d1c05c394d4f02b09adc87609fddbb))))))
(br 160
(br 119
(br 100
(br 159
(pk 7 18 0x1161b0184f376d07b18b5b405edca1e19acadf11ef8a5b1c809f8740793d664b9e41bead2c1d7b6f826721b6ac106c06fc11259d4def63da6c664bacd9ace5d1e9f714df7b532a9196237a7bf3)
(pk 9 31 0x24afdbc0f9bcd67577250ee4566be403d706a1de60bccc7f12f70cd6bc5913acd676a4e58b098179d9950bb96699a7f05e6687208ee0ded4875d4518a1acb51253983a9b928087766aee0d74d29833f3347566c2207f1f8bce627c1b2d457bed00c392a81845ec3ee9af9438fe0c66af88831f9ac04cf22733c49596a2334e93e47f0bc3e07834952f8c1d22f22fa6d5f9d2e8ca5b0dcbf00f6a079159af94387c496b2cbb9fcd5396f87688094461c66372ba8737ccca3ae2f4ccc5f336f1179210b7aae789b50f63060e6f65a0d3baee5a885373adca9c3ef36b83c5caeb1a772de76530728f4396daef35387d37b478d1e057f39315d3c888eb2d8d774dc3e8753aae61971c9e978b1a6e75a9d0e62c2de84e37a0ca3d373acc2bb8887c2396a7f651cae80d146bfc409c6b04a965968f728b1afa68d61a21ecb8fa34d391c8da5087ac2e422acc6dae78813a5d5e5b7987d7e0e91cb06929cc35914dd8d3883409c728a4a5b165399708a0d388cc8aa47b87799f85))
(br 95
(pk 8 24 0x885ee445fd6d59664a4362fe5c28fc83de1cc15fb7c9739a70649f3e06ce29f8084cb6cb53679554f4625ce61b1097ee5de5fb7c19df9fc11726fef89063fabcdf02208a60f5c33acb5d4db581b971ab057ae4068e2a948dfef4b23d25c9beaef0da9d476d147722380b2c15761e391cf7847b7a769bef966ae86fbf5d0fa25f907bd57259be72314b5354842d7d65b36e31cbbfcc27a354ddd6611178c8a20cea15ac6c83132bd292c2af062f3225633084c7c02521aa30e5bfdea71ae7cea32bb9a2ef587976886f7903)
(pk 8 28 0x617b2c1879d7a15f97e735d862c1b58075f8da89075ee4c6aa75508fe35b7c1acb314da552da8811ca5284a182a3668094afe8e13c7eae35ad6798cc642a1a728e9609eaafea847f3c544f651307ebca21cffbae508c270056c4ba28235611f226a3c1f25a912c0544cf59f713925d8c448339c3896a1a7323fbae5b01a1cf2daa8d96cf51c967e5d318d906bc72941a51ce0e034512aa822e4774687548a1737e394592e45612361c3917955eb469cc523e5a5b678975b4e4b0fe8c286f889ae061d7926d5e52bf7563f9f2644af10346ca1057786963eafa8d314d6725bde1fc33a739f302dd09939799cd3774d196e4c233fd1fbbc4ba335fd255d1660f3e259ac33af0f)))
(br 113
(pk 9 29 0x269f32c9c4d4353c82ee8f34732f69a4aaf637aca4c82b795da8dc537fbc4a51de5b7976fd8dc879ea41151252dbdc51b1e4df939de29c5f50a9c2cc6ab965343e01c312bd18b0ff74eaa7a3f7d4636f235758cbe872d3fe58c58b449903489f21386aa07ccd0cb8ab8c7d32d6826a68a6bdbc816a132d6a28ef966c0b9b5c59749c5a0456f36d4a688f050bc79fe998f237f2dc85a652ff9acbac6dbc3e1302c6d076de21468ac26870fa8f96bd3d85fc13522e85dd87f31dd121ede46f2ab6f0bf98424f141798fe8349d69173c910c3d3576fd1ac7951d2730b91bdb506a0d7d5fa6665b18f2266be28f26b53497dccd3c9280e1788f29a695f51713c73421be6ab45a66b89ef277f5de55a203f8db7a346455aa37fdd9a254223906e914d6a2419e51af37550999541606751a8342f6584bc3014ba7cc6069bb54fc4388ef2551992bbd76178fc7f72dc9c51b0febe5a39778378cbe4a3f058179fafcdaf90f8fe5f7b8adacdbc272c5a5545be1f87f061fb94690f96095f02d1415124f17e674728e7ca0e12c6eacd793a8f87e443530bbc3744238fc45c54fa887c164503ba0fdac6fa0e5f9b1)
(br 179
(br 95
(br 126
(pk 7 20 0x6c8a89c976b6ba1d467b4567c9f6f9850e9b23ae0b7503d1abba8e6911d5e25e335f57bc6b553bc45eb349b52f7a250d985050e6fb93d94d50f12dee2a5b6aa8e43cb8d44229ad243dca9)
(pk 9 33 0x2fd7928cc1ba29b8d1eab8ad4670ebbfa458b7541b3535f1955fe37a1ef71b6d645a1f4e06d4e5c35f7966d7a8d438fe5fa280ea2379b58c4287b93bc567c6b2e917ed6fea98d1e551ae1e459c29f1550f7795184e2daea8cc9de2ab58ca5fbe1953916eaff116e546550ac3ee2c6f842b4dae31bd3e4b7bbbe551943cbe6d34fe207c2b0d6deaf7f43643cca983632758d51ad514d688e6951f79c21943cb69734a8e5369ca715a5d1a0b4b17ed60d1be08d69746a096afa37b8b74759adde1bef904858c4c3da557bf145a8adbe272970904eed0f1f45416a369637c556a983642a45fb58f6df8655c3439cb57dc7d3dda4f74b1ac286bea5615f7c1b3987827462992ff12fffc52aa5f91c5b5fa0a212fbddaf4e1ac4cdf257e2bbb6844d2543ab596cdf6b82bdb520b534f469c63bf0f3590b8fa1c54c85436d709af51a37bfd7ea8f04121f51cb60b9f0654ca782c65b5f904aadcb0acbe278a6d212dd282354baf45f13c27ebbe6dbe26929ac745fe32bf4bd22115eb91fd0ecb06cde0ca29de9a49e81e12a40aa21ff48d71f9f79))
(br 101
(pk 9 27 0x1b67511bab426098b6d6be4527cde2cd2e822af725a8d28baef5adf125a5d8f5c4fadbd37f5d98d76a4d22d7220f6d13bd6d707cc96daeaf37d690cda33dea7519dea4ef294a36a7d162d358ac6f22c9466e8f297b546db35113addd875ad5392d76532e28f0dd5c4b7237d3e1fff28849165bc3678aeca54effef9df396d9ac864a5371635c0d0b25afd0dbfd7c1b7ff7bbe77e8a8cd7a7034ac453698a695f4a40e7799391bc4cef9ad554c5b0c87c6b5b5f519c24b5398aff34ce57161782a7caa2b0f29dee098a82d7d7168b9cb6caaff2587596c4c3dfba5156b9ac0b4f45f531af6c5535b912ddfb8b52539471336eee1e2aa1ddf32538db170dbddb672ff25ad0ac53f682e7f2c220fd10577c1f415ee59de64d5279b5af713c4f4d21485cbe0aa4e45aaad64388727ad9f79)
(pk 8 26 0x43c365394fc56b1adb45fff14f7d4c096b720d90a086f8d92836d687953bef736a1e9635e335e7c4b928acaa6df725d4e159537dacb42da2ed7ae0d5ef1957826da5856158df7ca72fff90e37c6dc93729ae20b9fcb55cb4c55f4e13092957ba9c8b750ac3dc54b8848789a8d3e2d4b63417fdd0a92ca62debf7872a3974892d374b952d855b73eea3931549d718d763f73598a5b5bc4b4328ec7c50548f6d16fbcd7099adee9415a335a2c5df755cb6eac6eaca53eaa151a71c3cfc3243d2cb37b97cbd25eb95477c64bea46b725390fdb4b0e48b6b1cfdc4b14fff7896b44b2fcfa98d76b5d77c9619cfc10be653eef53b69ee416b391977f18a4534b7b8ab83dfe42599b46b829f7918d3e1325114143dd1ad4977bc695b3faf)))
(br 185
(br 95
(pk 8 20 0x1a4079ac1e0a1605cb53630d90fa720c0c43ef13683a08fe2a09e367fc121b546f538ca7c43cb51c49de5314c3bb58de70a7ccc66b5a7c45e941bbfa85513996335d2530a85a8c8b1a8660413470cf5c3e19de89df709de6bea22b4239a44fbbeaa0533f907ef5d49f12f48ea47093f89ff96bb18fe07baa9ca641730e2fe7d4f0963050d94cdfca8279a4f87d966f1057e55f9392553b182aae393fb2ffde4334fbbde945c0f3692c83ea2790ef239532188a0653d07046faa8179602b5bbc88170f3f)
(br 101
(pk 8 28 0x50bbcbedb579150e43255a72358593d02c26df2860a8e1f02910194344ea1f0588a09c9be36779af19de094686d6a7c5b3335955716be9c9072a77ca6c64aa70fec7de299104c2caa962f8253ea7ee50aee1e0ad0976870791e84e354e9f19dc3e13cf686194f999d44f218abe2c0659547121b0219dd040f99dc7f59b2a9ec0b2b052895630c9a8be55374a0ea3b59ba6fd0ffeb374a1c486c87ea23962d9f27cbdd9a6bea0fe582a8ad37f7145baf2a8b52d8c873f87f9c46f3ac5b7b9ad145b7fa869c6b2d5f50571637bfcf14385796efef83fd0953a9eeb414b61f2a8be5b6b1af1875cfd09ee549f379d4fe9e8c66439957b929adba6ae7503c6f659d57c41cba1229df4424aba9e1c4cd70ae31b79)
(pk 8 24 0x2cfc6f99848ad963fa8e141a4e2241b41a9a34053f48a03f2c7f6b006247fd43e15a27b429ee93acc2451f8c37efb9edabbd27bb070fc0e6b9adca8f3e07c886f9501cfc759843e1203cf8674706c4c9f87df43fa1e5503c6fa72ae0de34fa9fbe0506c4483baa0c6aa3abb1ad0ad08df0fa8e974111018cc25dfff006b62b6a9360b51539b46f8aa9a851a829f5f4e4b7bca14f9684cf6d7757784a09427f634b0890c4f859e97b9acac55320388804f243c8dfa5fa060f53c7b41c65a4f8299a0d4727ce4968213632dd081a6b2def0378d43d4051143fdc16132593e8336d5cd7ef3faf)))
(pk 9 35 0x1471982f8fbbc44ed0d63ef965b5c483e8a27a1c0455e578b4ca35bbd7d2e4a33eeaf43de63c813693d1e63d34d1a0d055b7b1e588c6f61f1bd3eaf51d1a8377c5532af16eb0433f6aec2d8a8cc4706a0b2c48d87b19bc87f34df3be2f051c7fa88ef269aec8b447904a1d0b8cc6f36a349f279de86724fbad760d3bc28861f65836894e838f254d782f60a8904c11782529de1f6f97aea6f85e05d06872219f9ad138e5d098cef2ff7c1265ad6316b2dae5958d4fd4b646ac591412f223bd9d4ef1e4cc4de8bd1243ed9ac7b7910e23d7ebd8296f2c772093d3abcd08c704ea861b6d346454a404a68cdaec48223cc59fc85c660de7278a35aaef9141198c9ad3e25426f818a73b4c56b92c9568580437f56773b44f0b14f5090522f7a0336acb391bdd48a35ec5ba25da6c2f016b6471e42412c64f53e02098b96623a1eb74711a23bd99bda01b121a841e15018e7bd3e87895b49e9da1f36aef4308948c9df62ea9f6d90c489e2d84d7d0e2fbc84f99f537c965f51117987cc568f24702f23ed00e0b2c078586742a655bf)))))
(br 165
(br 95
(br 119
(pk 8 26 0x4517515b962cba51e9868285c15e62394daec6bd0fdb6bb354149253c8b902e331a536e8c6bda99b4e36e5db532b29f1241a1eb213741c41fc49be8b88ed77b56ebac6c7a7c6ac141d7a4f2eca36ff78df31f9a5fcaa87ad815e42487db7824ffb626ca7bc4dc1c30feb67386f31fd54137a66aee350dbd2179861f41c5d448d63cdbfbcaa179107d06f76319dc8a5b11ba6787f4f4efe70d070cb65543c6a1ab3caaef1fcc8829eae2d777acb341c545773e11bd16c445b85c49ccf726db62d8fa983e532abcf5362cbbae32a2af63cf25b0ca5fae88e32c79e5455e9bb9210832d71a8a35d40426ba09db51824c945757a136e2ef8cd57100908ea7fef16f8c7f17b768abdd4c6210e211fa3cf3ae7b848275c838cd73f9af7adf33)
(br 113
(pk 6 17 0x17c37959bef320aea275dc928d1f496bb0594d72bd6bb70db911cc237c498fbc49faa58de05b4d3e21519f8f2418597d54555d9501adf09bcd060bf71299)
(br 67
(pk 2 1 0x77dd)
(br 175
(pk 6 22 0x4f9af5f5fdeabf5017b9cae2c61940badc0f0acd4eb3e07e7ca94c0b238dfce98293ed5aa80f715171135ba93f1e5233)
(pk 9 29 0x5401b702ebd636be3c4b8a0bcfd5e098b814fe0bec98f352a8267c16b64d81b5e8913f664e1787e9f1f2aa174e26bdc4ab9aeef1ff1eb79df06be94fa805b5c9c3e878ef153955d8d7ed65bcfafa5224ead7633f14e8dd83f27c79b162fa826f4b35e83c78b6aa0902cfc4c129b5f40a12a7b785b2fd4d257d510590d048e41c01510684e3cf341abcaa07a8be2d274909a2e5d88d29e3c922486dbcaab75f488a7043f0b0d4fe3ad07009bbb20be4e8283c7f5bf45b0133048a954e4644743c6652941f4b29f125b9faed272347e161781704579fa0e7a42f41a88292447ae3c93914fe335340fd76441677a37a824d4aa73d1fc3f3e46d10bd062abac104a98aa6307a18bb43b7c78cdbe061d933630ff78ac96820dac9141a24be8d049535e9d2e32f749caa158120e0a8127d57be08d9ea2d89e59ef6d823763629af98dc1c3fadf62c9237d0710719aa8662fa9d10f967ab58a6b207abc1c58dd40ae85c6629cf89e9e8efcd03c2cea4683d0b98659456313cb26f5ebe43eb74196e1e24a080b76446677f5229073a858df632b16fdc9f553bcd4457205879fdd)))))
(br 100
(br 119
(pk 9 24 0x176eaaf6303705ba49e5b5119b35e97a4252bfdb89eeacf02b93290966d8d8f3187ca3ceb60e13ccee2f09e42fb6920f9d49e496107c1ffd2d7ea49a70cee1233395957b1a8dd01fc6aef6a4239556b9843fb77994c89d47593cb641c49b71c897cae8a7dabcccc278c3048f7e9d5176f79b358f7561b94c05748ab73daf44a11631b29afde62416a456c7b79abccc2d434334cbb613fa8bb72ea6d94d5525a49b66d8919ba8875c551cdd96c1ab70902673d4aa4587c7f06adcf10a3dc83577347cb9b7b50de9619450352895aed65bae999ce0c22f229799e2111b12a2c45d4b58d6459fcf36bdb8aa3fadc957e279ad676c1f6f88d226fec60da6e76c124b92bd8c3e316b729a655eacbc8d70137c6de6523f1fc3fed98f01791e51441eda487ebf359cc453db9e4a796b94caae7a9e67b6b834a6bd469280a5c6bb720faabcb7ba6f9985)
(br 161
(pk 9 26 0xf92278be416b68b88d835241a514b95131a34fc3ca9194c61c4c70f17cc8db878a449520d070656b57904f39e45c16a8bade14bbbcccf3ac8aa4b6f9059052aea1e1be9e0c73148a56fdb0928ba98d149f883526446aded65f822fb57fcd0f5d26d1731858651facfa81629a089239ed354489e6bdbc17c4f9a89c89e32cf358fc83520b9e679814863786f454698b22f0f30917298ca11279d71acc4e2d6c64a1b05cb4792c190757087ed5201323ce0ca9ed31f17cf12834d6f922a8ecee25e2e0692c19d651a71907f74f6ccf012fb918ad553d9efc405af9c314c0b173f550379e533acbac884d63598a14c6eb03c726b2d94ceb2f98aa27330873878149bff08a167e11088c5aaf0675a881e6b1fddc2b35a8d38530f359be53c18ac7e61dbbb2712ec19e4db0b1fc4f45cdf668ac83f905ed63f9f)
(pk 8 31 0x1456405d7176b20b5f4a6af5155cc5b282eb53dfafb6f21f8f16a63d54c784955cb58dbbf336a85fbfa78c22a8a6be1229f5033e59c604acdfafa728b8cc36d52af986baf2cf991c7b4aabeb264bb17fb6b2f322e7ca93ebf0979097c7aaadce4a24753cb786e215e9ec660cce46cbb6d5be25e79e36c3e1b115e2a705e959e298981baed7724df8cc8b2116ad53c9c9d5be241616c04ffbb0b62576377e41cf26d9e5748845ab546ffe225b205720b7b22eaaa4318fbab6c56ebcc4f293f)))
(br 85
(br 123
(pk 7 25 0x10a504ffcd7f6b1e45bfadb27a93aae62954024545b676308994484a4a3dea32eff9aeb64b93dc60d4ed8a644a0574bb1b548b2955db69395406bc3dbcf7c3b6f824f2be011e4ca7cac327b5e5ca1e3d95008ed8da6289b7aeaf3b5c48a1325293acbe45a1eefbfff11295ee6ec5fa4a939c9963c32042f1fd5e2a53574dfcf)
(pk 9 28 0x292ff5d645b16ef16545d7b6f98a42f9e0571cbfc7e27ac812ee7c2acf1f2efab19319db62cfb35cef5477ddfb45f9bea47683876fb29eef6c099a6b602b29f314e59e32be0b6277edb67f7cb25f0139678ab5fcc48a65eeba8d3aec8b251fabd70cb676a797ea4161dcf8a409affe6bbbec92e1cf5c5bb2a235518775eff05992ed8f2d4a2efef8ef52b2565d94dc825dff32fcf2a70faeac8b604b31f4b30f5e8b563de6be1d877f60b25069c8286c7ebb16b9e2e9fb3df6395d384361f06afdfeb866bdd9a97d5751a9c2d4e65c53fdf983f529713c2f05959ffdf25c3e643f0fede0dd935cef1f503bd70129fcc54a4361ddbbd7b6c63ef6c6acec8a64329487aeb54f0cfe329f5c4c7276bac82dd58a7fbc79e5fee4878adf94e0132a3416b90c448b7fbfaa24a33b82c6ffd9cae279631577c9e4b86d8ce4fc399f6a9157106a8c3679037be2d951ca7d5fe64fdd833b6761da527ce4fcf3029deb9cc7b57f0f5f55))
(br 90
(pk 8 25 0x35d4c83285293625335d04e9db63da7a0899025db20ca9cf85da1d753b9bf2861e4b8caa90f4fddbcc25a12deb893d7b4d337d270da5c04e5e6efa8c87d38f38c671e1df3677d75239bc353809c2a314f98f2640d9f0ced833425f72d55ddfb1e24bd07bc624ccaa724a25a129eef3c8a7f0bc44b6bb08e32cdbbd9ada85d8d3f8170bfe422bba530c539979847be0815e40f21eba9f09678ca5cb6ef6d5245388bdf8c9b2ab3d3e632b799e71a970137c342121e277a1723997c75bcfbc09ce12ee34df4b80a7ee21977a9f6f08b4e7084ddef9219d609bef33cc354ca763a31c892641a976dbcc9b014f91c36fa84d5e75a854e2d896333dbeb267dd1541e18b4f94d070f7794fe61bdffb)
(br 161
(pk 8 30 0x334df31d3ccdaf03d4514e1117ccea04531a75533dab6610e72e799fb6c1175a5de6352986efcc7df6de295508a89a6bf6305bda52b888edbde6ef809296ca89e1bee4be4b42229acec2b3e1f4e145d76124a9713d423b4d8c66b451fd041649114bb366e77d765f6326cefcf8ee8caf1dbbe24a2990a808454a64aa39aecf9ba4d84c761d8cd798d161db084a676d3e1b79bbe0d83)
(pk 9 29 0x3245aeeaa6a7a896d777e1f06fd0dfa7afe984bf2b0cf7c338df88e46c2ac764535e1e405eb7f57ca48b5c5804abf1116355dd93e564f202e467ad7058db6f16a013cbbe660bef6f38dacb213ed2855402d3048096daea28b9a62a557b5773e1cf44dd89e0b2deb89e4354a55518cbbe3c8134cbba1c781bbf59f301fbb46adcc522a6f74b79289e6980bcca4fc0bb57c75d70e0caa5d9cdd54612eb5e986452544ef9410bc5259cb9847f46aed08b47cb9155e1dde19046d1a140931d0ebaed65e1a8d1adf72630d0e5bfb6394dd2e0d22db6526f80ae196caa1bbf510f63f85e57817c9d35f906427585c4f2139158dca1eaca8cb678a89295e61db32595fabcaa4df98a4fc8379cf8d725db5191415457645bfa1b1f8347c1116a535b9e5c5d77f5452ee8f5c35789eae906d6cdb09bb27c6b8db92ed48c998f5c1afce65f97fae4f0294d96b3b))))))
(br 170
(br 95
(br 119
(pk 7 20 0x106c79d316dd475de629e58d6f7e0b7d6f4aacd6d45b5bc555ecfb18d431e04896ad7778e9f99be4f0e908eac6af11cb1674aa79dbc7bf9ae9994f0b5cddd06d73353acbbcbfc6c7f9bfa43817ddaedf1693c8f5b79d5d97122f7749c0a92278ef52fc24d6bb7516a44f32daf25c6b99baedae2ef4fb3a477e3fe9de676a08dfaac1)
(br 182
(pk 8 24 0x2e2cbf12326b10e273e0888090c67edef3011f136a8619416dc4db3d546f9e78fe28aab6136f3126911c1c4f2e2ba620895f13623a1711ecd1beaa0bccc2c0cabf46fdb8b162fe0287e3c5af24355fcd2d51988e8399e2397c8a873cf535c114daf5051789d5e9f5de3504f7c782b34f92a4690cc59f224835e7cdeb7cbf15bff8a6bd388d6faa9ae47089935d3e2b7e8695d2b606dbeaf5fa8b1af19f3d4155f137065b053697acd0b879d21c3e21306333aaf829d488d6e990c8d2d0685dd)
(pk 8 22 0xc62a6b3fdeb1ac2b2a41cf95259acb642efad2f84dadda855bf8962aa42a8b12e285c5bbe0add6f99b4191287ae26d3494954546604833bde60224aae989b1cf98a8581a66b5916d66f96aedc8886c87d3836eff7ff54e977150f2daed2775d71ca5dee9625e31adb66482c6326a37d497623916ef5dd8c45ae54ea9f39f33be8729778846feb9c80babcd273320803dda342ce9dc6c9ae79a2e5b06637047c48635b6c2774347bac13c6156922c4ae2156f845fe56db86454d604bb3e569544774c1b0bbf0ef9aa42362e8db34e9adc652c545be65f6d44955c5cf22e3516a5549cbe029c46447ba335ef519f7b7705ffbe11d4f5d5fb3e09dfb73bddf871df12a477cd774e9af50eaf5ba0b6e7cef9579)))
(br 85
(br 113
(pk 7 26 0xe4effc826c68702e8d22a271bc92f0cda50ad05f7d139e4928b996357fcb8cb83f917fede757b1994f9ff4e50925c86dbbf7ba16a13b78f108e5aeedbde72a53cd55f1b3fa1331e048b7acda93bbca53ea77b8a86df66596bc50362b1e3ee9f0afbeebcc34f750b1bceeaef09ae22782c73276f845cbb549732353b)
(br 185
(pk 8 21 0xa121f9661047e59430687cb0bc928393984db195a6db2de67c43d55273c92f4254eaa1788f3fd043bf43d5f96fc53e0defdc5a1e3522943e1a9e6d6ba0925e7597f4c226397fd39ff8c5fa7a5f8cad5d8b4a97f647313f797e04b1dfb57bc6c9f27fa8491433de3bfbe5472ea7b13d4eef19f39dfb7016e71fd97609efa5d65f89360b6dbdcef326d3be54aa9fa77d7a1e74329f5fb2d38a1df24508a9db7061b10828ba4438ddeaf3b)
(pk 9 27 0x3675107db023afd81578ac26239b7fb465ae4ff525ff1e9b3ec04c5b18dff345f2ccb32c0ade1f6b4051736faa6d32fc8ab7127de4065ae9b4fe5bdb1ae2797b462e8410a95da1e7434fd9361a42eea76ef36c1ac6f0cbf77c4c2bcb37cd73b55c8b4b83b972fbecb66bcdc8a61f70cd3bf715f3079f3a92189e39997e65f30b5d4213021dfe8be3b77ddf64f33cc3b6f94bbd7ea12fd6babfd37db9f1437e2a2dc09d98393ffe2df7bfa01c794253371d3ef19912318ec45df152a9499be62b3365cb43a5a89dc299a425f8aaf971747a4e5abb15194b93764de7da7101d770eec8d59a334de97fe8893bae293966c9c32d22ed41319af337afd77db059d1f64f35fcb06d5e5abb191543f9ebfe9c2aa11b7af7eef5794f0f1d5ec25049d2136f98ff33ef1804cb9)))
(br 90
(br 182
(pk 9 34 0x2cd80aea0c1617adfbefea7cb75520d6e44c9770bc448b2b3bed379c5adf00e3c5fc3d4faf2dc83ab8cdb78c5a1c8b6d0df55bb0c88eb93e743a96947ae2d0659b5efc44df63e85fd126dd921e4fc3fb8eb0e8343c13e7115d9bee44ddc4eb0d96f2fc45958d2ba0a04e489cc96bdd04bb6d2a97db74e539046a1bbfc60dceb2d636b97dc5095da8405f7d7722add1a89c74eb5920cdff73935f6c1262ca1fb285b74e2fe3bf526a97c12b4a75516e256c41126602d656916c084ddfb7fcc63355c456fe914da0c58888f1581c40849485fdf43bceaf08fc664bf46a5f1117fdbd463efdd9df4bbcc057e316ba52aa66a1d06b70acbeab3e154df20c16fcbe5d22457f2fed1e786479068760e3cc2b96f3685e9fef94b18a66eb469397ac737147c4b4729709884262e3166290f7405d46cfea2c8d4188b214390e8a797505fb97722e64d2ba874190ae62caa9c5bcdee722fe3a7cf)
(pk 9 28 0x3cc16364bf7c14be7dc1bbceb6f97d2e5b1d579b45611f74eff7bcc3423cb8e7482e67bdddef34dc528b19dc0b9a3c09c3729a5b06bd95375dc8bf977cb4efbac11e1b74ba62c09d145f86d5c79d72ecc627891a9eebe16fcd490f2e09790f39e331d419369b84d86a34488f7cf90cc099ebf7419e7bbc5bf337cc58be0b2b20c24eb4585a5dc623df26e8423cf2f36d17e1b13ae261dff0c8b7d847869df453bf5c48effd98bda97641dfa1c57b67794bede61b26d573ec4916dbfe98ceaef9e5e943b344ceb0271386dbf71386d55a1b110b61be6ef1613d39af3e027fd17778f789c3ef9dfb677eaff22287539917e9f34a0aae6d2a9bec61a06becdb12d7f3149d29fbc06ebbdd4eefddb23cc6445df59634f8c5a9c529f41b1954136dd386fd8e9170f11435ef984eb7ba1ef34fac8a46c3ba9d04921788a1d06dac9c23c62cc25f3ed163e6ee314b1a29b4757ea11498d2f426449fed7109bdc890eb4ea5fa9d71850f3eb22941a7d7130b5c363b0f3ec27cc0905dbe50bac75d3b9))
(br 102
(pk 8 17 0x3ce550b3cfc636f52f8a68855e04dbc46bab83333cba866cb0b3a93e7e98d775a2f8cf87eadbe3a7ca0c480a047b419d9770b849be04da548f6be36859e193c578129e8f04f199e972adff6f2d75093499e54b363a0d9d7963ab3b279e1c3c6d53dd5a0b594f2129ebe5d0b22042af3b1f1059be69cf19e7602665ad7f321c65c3dd1d095e6c3721f5c835a6f892837590ef27ca4e832ec38e84fa4458f162af064275ebaa355ecb1d052337)
(br 106
(pk 4 9 0xec6ff39d4ed7fb622cf7c9ad57)
(br 78
(pk 7 23 0xedaea4b625b782d968224162fe2dad20e5e9989956c0b33024303b12b67c413ced7fc5076b78f19aaa9bac97cb62729f5c8bafd360969f3048dabd3b109fec4bfa6710ee1e2fbad3e7dcdd0fd40eefe5cbe749c45b19957cdeb63d3e3b158be9c69dac14a1fafdb5cd65a013b06e56ec4afe1bdf283f4cf9d69ee824ab8688f49c1b37be43b6b4dcc2df)
(pk 9 32 0x59c1cbafc975f87a3b7acb483271cb51e708acf2b217ecb2c68f53cb4aada8deaf068aa0dd608b58d63b8337c4b9d96f9898124f1e21ab2d84bce6f55ceca23f2e0c0204bc65c34707cf66adc742f470d2bf8349b4fd78ae88f7579fe42acf2d423de18596f1e2cb3ce7ed93cc765a87b08b6614baeeb92eaf5d5f06eba5b1d2d2fb5c378944ebb55cc28789812d6bb7a5065d67899afaa6116a1d0b0e8cd6f2bd7c35954f2997c313cbe6103388591262824c5808e0e788888f02769cb25c347527da84e39b9693be5be361543c73d4f79aee5ef88eb8c4cbe16ac51d43d3e18b067667c4e5d5b16f9ef231aee5cdd64b4c275a2c3c4f36b26c6cf486dbe34799669a798ae1e9e960e010d89925773ce0c0df9e796f06d842dcb45a6e8a09b2c9b82ca458cd74d23dc5c3be5aaef8b8376559037ecabfce21cc4dce3e19e6f0c3bbe2dd58393867920c9e65a138beb3605c27a771129af4cb9968a0b0e3d94561bc6c1b57b5c04898391412330d747ba969ad76263479541b2d4c20a5f6d537a7)))))))
(br 175
(br 95
(br 179
(pk 9 26 0x1169359b505d5cb94c4f0a6d74e6ab2ca57dfe08ebf785a8b77b5c54ac6d2172a8277a99f822bd6b720894c6f30dc2763dde5a279b461dd11ef7a8bd779105c5313ca5057e8aa8c0bbfdde55325e9deea23117154ebcef13c475faf4ae8171cdaa72b73486c5688d78cb70cb6c2befbd155fbdf0224fea58b6c59075f4ef696a827d12171f0957ae9b4d3ce18857e828652be09068ec64129bbc157ef7e2e39088e6fc0fa3bbdaee13afd2a82b19d8db27a087ca55e1b7fac9a40d910996d5eb3de35d6fdf8c4dd2d7e3f5957af8a467be4ba2c85c656eba3f13d8d2fc5369a82bdebf45c3e4b20e747f51af54da65844175f14cfc6b151ffb8d62b472fcecffc651e08d6d21075c45465325f797cda459a8f73b16a6d1ce342b9a504549546399acbeff971c85aa9109b46a295f1af1968b4aa8cb6ffab92e52822a2f91e0798614edfc916a31abff8a5f97ed63f1f4966d3487ce5471097d058dee458a959467fcb9afbeb790b8ea9661af41a531093d44531f2d77ca3a7ec13dc75b58cdf8c325c649e76392ff796ebf25c7d97ae6b89e955df29a8af959f)
(pk 9 24 0x31d799cf0ca67b5bbe7597c04a454b65e9a50ba897c16d7419f2fad720eab09d3f59aaf11cde150780a5b04ec11123b27866a6658ed9a5315b5cbe2a2787f8a33c7fa9c55fa3b34ca634c8c54be32aa0ece98ca5536877050b97c4f15336dc1653ab816cd1bd04efed8d63e113f02caabe2aba6cf5dc410b0cb9620ed2b732d770a3b0aabc82c7ae6d2f9a7bcdbef4b73489e240a21e7c0f2553bbdae4f6377c23de8efae3c3a6ff635dddf756738f08edbef4448685ccd0b03cc7dba8e5f27cd418b77bfced9f24a1c154ca467641519db2f916557f47e15efb1bfc1b7241a709f7a37883471aeb78de4f539d8338253ef028a8b68e3b13c2bde5f09fd6c8a6bf3959715df2a9a92e0acd37f2fa8ebf155b89e122b2dcf28d445f16ebbdd3f4aa1d31ff655b02e0fdf432dbfe9d434596b8ce8951ee8a2aeb1a6bd041f07fdd04a62aa275cb85a3f6e20e30dcba88ebd118decb511cf787e8e7b2baaf5c2710bd25ad71522cfc7fa195056e72a389eb275b59fea7848c965acdb7fcb9fe56cf04204a9b6666d957f11a856b40def41efcfdd))
(br 90
(br 113
(pk 8 26 0x14cb8fa4bbd9d4e644e9f1f79ceb0bba3c66f72cc224282af057425081579664b0d97169ed1c3da4e3ebedc525d091ec110984374f0092eda4b5fbdd5e2109b867d8515ea78fa1f30d8f09697db8a7b4125a8f8c3ef78a1286e92f9a7b0932f72797451e46fb04fdc1504f7452cc444bc65d4bb1a850577111abc41a53459a577ad18e9d3e224b87df747091cc1442ef698b54221015791eb1b6f5e9a6137ebe1b566e8f02744eb8b74d314827d22f4f167f89480bee94f7a3384b46a9f34d7ea12fa9d544b3ec1a7b0922732040dcf6f12e1c9c997ed048b5a25e7dc57070c958f11925d78e0ed353cf6e327c1aaf5f1655fb8a7b0bf968cd1700acc96a4af06a2389bd88dfa4ba9bdf)
(pk 9 26 0x1eed22fa140201fb15fb9241a53eddf97ea65fd7804d4bf7d9072cabe2fa8e4900a5327d8587b53adc1f0b1e3dfbfc615a8c8c6d0cb489e75924462494a2a8d04aa0d309664b94e464a0f9963415de5f2cbaf12286524fb0d22e9677dd61901a33be3275a2747aa3414f6fc5229fb2cdc555c05b6fc4aabe7dd7d087bcb2fc0d9008f625d499777eccacabcc2a73adc8bf3c5f64533a69c5253dfa0e59f6f96df7ce4a74a65ed0d985647bf73ad689b9486efcb6a79697f5711ae2c6026fd57a153de76372551d14fb413675c45c79a608fbf3372cefb6cac4f07ee277d1445f48618f9ef96ea52f383bfa4bfefc383c44fbf0597d7ef7d71008fbce1a3a81c798411d977e17fbe1f0d0f18730c3e8a6134ce833b6a1af06554a7fa1ba61de9ba52535c90ef3919710fa48f12bee9c84604eab4427b49e5df3984bf3a69adf5e7c7097e64565a6d08cbec60cc1b52f651e9fbf7e2b2f6859e33a2ddd075a7b42d5db5b8dbea1b5a632d699b75c2b2ff1b14632d5f368bea7ec9fa30d32bc4d7cda5bdf7dfef))
(br 119
(pk 8 24 0x6de82b7010499ec636324f9f9ac079376d721ec888408d787db04a0ede4f32c665f6e9ed65071620e194373d9693d7e47175574e2534746f5dd7a0a23c924f1ec88176f637df52dc1a750adbdf37e9ae012d8293d140243c1af5112f7e0914ad87d331dadabf7b6d395e2c470ca5b79cd589ed53a612af6797f8ee8f6cd0f161c5827eddf9b5b7a5822e47b8745db784a9c36b47239cb0a2fcbf7b9713fec5d5f9b57af3bd90e4f053a5f88c1a38da4bbd9668e1b6dd1e1565f8a9f3aeba08bd4fb5dd4ab2e747c1171e15743e05db512d84f36f5065023b6f40ba7c667b53)
(pk 9 31 0x45c328904bdb8a599ed314a33eaa2aba86d4e7b07a3d18a20e125718ba55f21953e7412b42ada1583f6530fb5c3b4be26aaf857f6ab93d0ed18a52c945b3075a4f8c1cac940e18f655f8f49f75802a4d376ca2265022bdb2a6d11631b6be598ccf10cc48d87dc390f1712f6f55c0a3eb703c693a5319825be2f60b52091d4f8ad4f1982dc52b2e07f6c74e628a5e6532c09cac21b73c4eb22dd148488bdaa7d702dbdafd1204a5fdbd422754aeae1968e7642f96f6ccdf87e2a81c7856390b027194b8eafd5fa9e5b511098455f0d47af2fc1a0abba71110da89854ec64f3ec7147b450e9172cb78739f02ebe07d688e4a5651d370a3d682c4f36a8e8b93d4dc5b4f257b56f6cfba71162dafea8cc2b27a02b2d7537ec7805546cda7d7c26331f4b4038faf2bcfc6ad78d8da53df9f662caa1d82278aa5633c60d8ed01414dc288b96b18f07d0f96610daa7b54c28b8b8dad6aa053790e59dc3154cd1b1cce12580afc26a79afda12e2ee44a0baf4eaaf9f08387da549ec0dd489109172ed7977829f3d998c667471b46d45adcf))))
(br 180
(br 123
(pk 0 0 0x0)
(br 100
(br 179
(pk 9 33 0x10ebf51abbadd965b3d9d67ea72a16cfc3456189fe30fecb54df14cf64bd70367ec52350ee473443ecfc1abe629beab8adaad73edc8e68a51889969060fded2a94bb121f0fc1b4aa2758858854a6564e3d40baa1feb90f47e2d458e46d372ed4789bd72d87e1b75a582a9b166a6251f51099bed7e2856a34e17c6c8772f6a4310da1cfc2aa66287e1a3987ee544265ada012d75f4a834dcb7afafb37c96ead0ed552a778606d4837465cb2562df4d06ce67b5e20dfac9e969b6fc39fb5961578a42d7b4624183889a9826ba40d87a9d66fca4523665e35f14daa27884f68b989696f57aae552936eb9a487958be34e313cfcbf28f2978853ba131b72d1a7b0937dc99aa7090517c6c5f395ddb41a6ffdb5853a2e5dd59366f928d77b520d9aea54c1b6b0a71eba829474192962d965326d76f6e40dcb9ac4f6316a5539d525cc6a71b35df86d116c27b43d3add1ea35d8eb4ae44b0e4e2df25d88537236daac96c961f399d81a098ac7d6b826beda954b5650e7206a590e0b08f830d9cdd81b4ea55ebbfe1372abedad7544c2af25398de3b20c76e4963952b22aa74399)
(br 169
(pk 8 25 0x170ccb7dddcfb2a65ba66613a2eda92dec8bb2c2507191ecb37996dacf389f9e79b3f6f2fbf63be58c94cc551552190e5fab4d62564fb13f6f6b9456c79ad5108fdbd0eb8697bf1540456695d53cf6daacafc1e38ab204561dcdc9575b53f11737d64ec257588e59e4b4625154ec661e6592bfc26da9adeb2da1ebfbb3ccbf5b5dac95399766241bc5e196cbb678cbcefd3289e72fb5d5108f0785a05acbb879e6315a87b25901313f2112eeca4e192efb5d270cfc97bb2cd9e225da8926f0dbf2dd95f68b8fd776b1ad0e0bdd95c853cc2d80a1c7e25ec29d525a8817368f612b61baea65413b1e6bf135a659c9bf8175122db7e78e4b4039e646209bb2a096b43e8e5d88be7ad2a94d7d0b)
(br 119
(pk 7 24 0x3cc87729c404370ee872cd0f3a617a3415cacb2cb7749472873f4fd0c8f9076a52a722c3606df7d4a7bd2d5d8e661c34e239758e7ce8e7d8fc55dca8a1ce9abee9be1787c5382416b6d517659286c8b55)
(pk 9 27 0x17e67dd15798174b8cbfe0c1a41c38534b583fb55cbe59b12c2a35ae625a6b5788b3f722e9ae0ceb5f8fcc4560938d93ed38b08535bf9edf6cda714d9e0d091f1e61de0fc1c4b9cc187c8304dd393f59293790c26e9dd5710966d4d0ee8d0574d4b8c968a6bf7da8f7f83462c23929d7b341dcfd66fd31fb503f2b8f45c17c377f76c6614b9a4b3d4179fa1eebfc6235954df45c2fbac657c3d2e4a6143b922e7b63cc2aba1d64c863d886d76bf6b45dae2b02743834c20dcb92ffe322b4e0536f7b3158c5315308d3588fc5541c5bea63eca7143855c7bad39a7cca4c7ae91a4906a0a9c962b19255a995d4c287cf106f307b1ef9b136966951daa8b99aa44dede255b3cd6862a5c60ef388c8f6cd5dcf06dac4acf610c5d390797f61628e29d3fd92e31f4e55636b04d494f17458c87c45222e9c0837d59e234eaa5c968bb5d76944ac279b2d89e60db5989cc45853cd1bc65af4e971af198456e802b5ed5d884ab9e13c07baaed4c63b7928a9f6a442cf1d64abac7d1dcd1))))
(br 179
(pk 9 28 0x5eb2c6fa95798a0b66ae9de7e19694b1be45b584f5aff0d6458ec8719d5f7c6b63348fdb56698cad64965f51954c7dea726e65df32ffdb435369add31aea35a5228ee98e61e5b0362547bd156dc73d1e766f97c8313653dea8addadfe2fc3dd1e5edc59686c172d8c121bef8142ccb01626d6d37e26c2ed1f78977d454eb2551cf7bc4dd93157e160dbbc17190d7f365fcb094b61bcb5f84b4965ae6badfd590f22caca97e25991c85159d4d6a3ef5144e0e242704d36fc4df15b7c547de3b7f8fce4b4efbf051d37f415eb37f55c0a96971f4b549c506a3ef14eb37fbec8738796f5c39bbd464b21e64146ada778e7df0b7de320a1791677a936bbe878fc56552a359c92caab216aa4d7783f79468c13ef8d6c51a72c0d356e283c62b2c0ad70635ad2f46a87a0d6574c87d5d8ad96542c36f78fa714c864d49643cacba546b8b7f8efb2a45c5dfa2c32aa3f2bd2e52616b8fa4b197235896bbef3943caa3677c45afdae9c3f145adde15e58d8c955f53)
(pk 9 28 0x1dfce1957bb3f1bdf89df5ea719c785e058fe4e058fd170fdbe8d578de9b16c08f880f75b205c0b3531ed2430aa26e0c4f7785848256f24e0f31e86414a178346f75530abbc3f591537d4dad8cb5d4ef3e2358bc86230f89bd47bb3bc49de7293a9c256f05fdf02cc8173bcd6e8551bfd4b54751906e8a9fbbe351909cf166eb6f3b0ec3b12e9863d6ede63fa9a5f36bf29de8a6cf03c546929dd0712ca6d9a2ddee58c7aec69651a03b6a0bc9e51da493ce2ef5c4cb8bf52c89ebf6785f3294732d3669079e6d75c57e76358a8c89e5d2ed16320f291dbcdd596bd2d531360b2de17b18ded713ceae98d5aa432aafcd3b7d101e430910a3496c62c5a3d023f518aa8eefb5413de5b1de24d65b5a5f8ef5c7783e88aa46c5e1e02815214eae78efcf2a9af7ddbc09721377a3413df1535a8f99966b0bb7))))
(br 119
(pk 8 26 0xde6b9bade7d4e4590f4763ded09928c94c55abad9d56613c42557886c7b75069981dedc677cb1efce1b4c5a394c0f2a86e882abc9f16cfca68bbce7881f4933bb186df24acb132b141b0a66ab88d0a8b09e5507c2db8bf335d83bb68496cb2928fc4fa3819e78d96c946d25ed970c66bf09edacf31dd82a2eb7994db8577b1b57e17af16f92987ba38d954c3465cf91f80a650db2cb2a8b1ee999e2c995d35105d7162c87b5e1c1b90b84ebf4995242185cb368d5eb1e32db6dc097b7c94fea75a3c116602215ba093c1fa48cd7a19db9054f37f4caaf63c4f7a62e8d0a79d0ee981ba3d128a9b906dae23c6f0525e71229d6459e26153d9)
(br 118
(pk 8 22 0x6e941b2c7dd57e3a3eb74e2490103f2705f51bec4f4a2ad2fc92246f917645d97ded669c491582f1d6ffd8567adbf9e539ba57c1678a0c5fc7d789baf9544974d3885e4a759270eb7dd76d172efce3aec82abf5cf494d965fb4e34d5a3df8ba6827df8767c94e13d85e62fb5fa7359a20ecb961f0695f061985a755c4785e82a38d8830f84b2d7d6e2bc6631cc42015f31c11e1e39b83ea6a386cfcc65b84d1c740f2f99f372bc2c05d4a6f49be0dd10fca6923ce15477c5af5d5f2f4a6e6fa2b9)
(br 121
(pk 8 27 0xf61b27d81db7adfe6dbeefd5ed728990a3f6f689f3ebdeafc42a9e803064543bc42a8b17c6cdb27ecb12c8bff694bd131e9a2f39f7d547a71bea2ebaa75721ec2d0e2a06edb55f272f5c9cbb02f6cc58f053951d7ea0debcb08f1bf9672a3beedcfb271a2628ea0d4e1f5b988e46c70f52889e92aa5da8e629ed9678924e565372dadc05f67e3ecc4a84c9703f2dd5aa2b597fa4e6f9ce3)
(br 116
(pk 8 32 0xa6079c8490eed0bd9a0546e268e379d6613c5e95fa094579d2e62bea650bc3e05daf6e452dc1ec79e7695ea35172a93d83189549eaf49cbe107cb0e72c8a59b3d2f141a4e27c38f1fc42f0b32fa9963337cdb13e4e121a28eb6082ffa8360ca6b524db37d171930abd473a15506f90bd5e2151d6e27762b9150e9b0ff2494e293ed83a4e1ed983ad1efc55eab914343e5bf0e837551f2fec65a57fdb1bf388df4524916afb20be551737f3d98a2b2ac3969a42ac40baf3070df3753ca6058bc538d5e8ab9d02fa86b1e04f630659b20f1e59bec69aaf147dfa57bac56920342d0c83cb12e9304831529a6e59b3318db81d8763d88ac2adfcb35b96c875a51e75bed5f473f0cee187e41ba9b1e6f924dbcdbf41acb6e90a3decbb63ad71f374cbacd1)
(pk 8 29 0x2a996c47165deb414dd4fbb14fbb720ef87470e6ed8a2adb80f51c0874cc4bfb466b286f8b57d2546d1d4e45120d79c3e557505abc8728f06055b90e0b49dbe6684cde0dbd834cc3d815a2d63de72aa29c5a7208f85b8fae58da53859c9478de0d13c143ebe9852bf85ebf447bd256250ce5e88bbea058052aa9f22504b772378ab4451c163b8ace442827b2085cbfb1d427ed443e939ebb2fa4e2b3951c04aaf5053f54f2db2d1737d5ed57f87bcfb702faafd44f0d6a9d2c123a315b19a983e368ad375a64971d13d056e63ae6316d8d9)))))))))))))
(br 153
(br 159
(br 125
(br 200
(pk 7 21 0xcf6745c6aaf368ec52c542ef7909bfd7430c5f7903ce9a5f61782b3c2b7444df79aacbe81cba23afa17bad1156a22aecbbc6a6fbccf7979f0cfd5ec2b8f01e7bf54bbd6039a50cb20aa90d86ef6fb928ceb64bcae65ba8fa89cf2a78565734cb6c467cf36d563518b558f5f94d5df98ab4fb68abff1e407bcd52ac52c7b13bb7)
(pk 9 34 0x117ac9cd3ee674b9849b056a8c8d43623b9eabd7e4330cb379595127d6e1bfbcb1ea5bd3c264daecea450d93727524f83cb72249facb63c8f33ebb09af8c4636e6ac0777a272ccb60797dd46e092dc52f91978399647892cde493659107ef913f6a234e3c23763cb1c1e34ad8b76731f76cb3ca27b200d3d7ca9f293517f856c9f73fdf0c5e414ec2abf75259edeb17d7e7d953dbd6afd57b570cb6bb3695a8559c3c84a599d7163e86ec78f37d638f8b6a8bbfd880e4d9d18f623c99152cdfe594d5bbf742a15314b8b52cd2bafde53e3b57d0875623537f0577d4f7934adc62b6a207b58cbe2be9e43e92d8967bcf7c73689b4f82984c57acb6af258fa6d1e7c3253dd895a650f3e1b59ee3179bb9f79e1d4f991e4a80bbad3c93da98e1ee148687117530ddf309ac0bafa7dfe37abde4daef597b4641e2efb90ca444949f8b936bb1531692e81ceadf09e958567eb36e7ac74546962cf671897cce9f5d2cb59a8628a03cad102f98562b42ab))
(br 120
(br 175
(pk 8 21 0x18d33ede65e3ad1683cba02b707f1fdc7bdff51ed5ada2d1dc4e3c332745a826d970337eb40f0fbed2e6d5995e13d9dd4a7b69f45b9e3909e04cf423ed9da4a1174cadd7d5a10733054f34cb2bce6936bed9e962dc3ece7dd08c3c73681e4b0c3ba11fb6399d697e67bd1df4674a94f7daac750249a9c75e95d5a3b79cce1f349567583f2e394baddb4a3822d769a9d47424d21f369bfbce07bec545ad32d956cf6b3bcd58e0f752e238549e30d14a7d945ca14b00898ec2b6e5fb697fd4d2558bf2a746d35cd)
(pk 9 33 0xbd44ab19dab750953d1acf1699c5f89f0e26dcbf43d5e6d25874a81ebef9c51ebf63dfa459b5c64e1fe3ccb618594f7ee86668716553f40b9d6af32e3426b24d9ecda3f7982cb0e1f46bd2b4262ac7fb9da46a0ecf0addc9865ab24e0a5c865f989d0d5e6ab0e9c8090feee87451954b8640a9e41ca7e5dd32e2e7b2ae84827072ca6ac071c09672c90f3de4d88c7a9f92d740f0fd566d0ceabaf156f7bb5f5454241fb693545f94206e9653699de6bead04b1442b99826ac5d138b486f345d441e559d97a0f9d43b2d6ed63390718fbdea07ae2875ba656e90b71e26f6f19f7484d816fe07893a96e69a4eb0473d6c5b2e4ec8abac9bef3356b745d76696a9edef277d21e366b1ed75565b96e9b4105f329072180e6ab7f316de39128711d74738f509dbeccb151d7ee50fd8e7c1c01a732dd2348da4cdd3de339ef7a336487b1ef734e68eab6ec5b5b98f02673b2e9ec9b6b33d5744158226e371c08eb4c8b7abdcead65e81c3b6f81ebb3ac3cab0aa1efb67166e1ce91))
(br 115
(pk 8 23 0x1659af701c0f0dd76f3a88ec5f4d90c49cdbd5aa4ddd136ce8d07717b73dc6dbd5c4f7b2a717c84cf6aca31a0782274577d14489dabacf3b5b8f9a751ba87d9ca5ecd55f5de07adccecd2a2fbdccecf15adcfc7551bad50514ec47e8ba1e5397e626c371f87c957145d9abeadcc5a4cd757fa857d37c145669439d48bcfec20e17fba93abc8617bce61aee039a47e878e9ecce07bec171c619e180f1f2348b51b6c0f0effe0bfd3c471d0b99ff2cd5e85f278ea5a842d6703ca495645f33fd9531c525588a1fb5d31693ecdbd45f3b79)
(br 200
(pk 8 24 0x8ab701d70d8f5122f37e5a69664f3d8f27d12cf6a5e6783bb280e27e9e43779f2df61787e880f87a3136a4407512a19646dd46e19f622d2c788a77dcef5963f9e899445f66979fb81eff1a52cf6c7bbe9e2f4ede601c03d1a2a9c54d3743a6987836db9e54f1f94946b7bf79fbb1e5bbd9a4bdba3d9d25bbc4c1972e1b1a4547c1b5a153a05fdcf7a74fbbc45bf5e50f01c6a8330d45c1c29ea4ce9f7946afac79ed747b3a265f73f799a56eefeaa1)
(br 175
(pk 8 30 0x5b952ccda72ef158aa5dfea70db1678096670718dbbe6d477e59504d26779c0f5094ea13bdad65e7579a65b0434275bf539ac02ffef00e7acabd6826dc5ab28b57c97012fb684f5bb3d1737f5096d9c627d3fc6d8bd3c82d23befca990756f7c2d2aa4a124e4a31623ca6b2c4722db652b47d3b4724417ec151267411ad8643189d1ac880f8df2ca45b6b3bdc8de641374eff3bbe07e383b7eb73b0e988b7522945126931ee184c3b4e23ae8bf62399936bdafb1f55e29e0afcec62fb1db91897dac5fa92f9657dabcdab7ea096381e930f8ab8a625f14fb69e75cf0ec5f822b53dfe109479b7f62cfdaa79d6b22245bfd5e1bbf17e26343ba73ed49ff9eb42a3f5b96a2e3e98ea41feabd0fa742dcfdf8b4ec9faf67f7)
(pk 8 37 0x3382a1e359d395f43bf635b68cbb7c75797be65bdd8979e21b1e7b0ca8ad8d59d3b2dc965f20ed52ed8a6775826a8ceb6bb67951d79becda03b1e12995048b0d82bd67222611c8985665466ac941d11bf196b53aec0575f8760bcc04b29d9e7fe79d3c6b8d06f9e39c75a2b74515d0fafa4526d21d59e1e194b10a9e12bf4118fa3e649f783bd54f79b5b3c19428b265454f5d9532f1c3f37f53cebe6d573d0e990992b3d4eff779eed61b1d48d10267dfea737f153838de6bcb63dd08aec3649b39b5a2d265af50576098d5f57eea0b6e16e6569b57d43ced89d475de12abfbe6d44332fe2133a9e1dc134d0bbe288157b6e5e89358e92c87c17d9150bbf17))))))
(br 123
(br 175
(br 124
(pk 7 18 0x64eb1e37ef0d7162589ae8beb457afffd742604d7db1553826ab36cbf53957fff619673fcffbf1533a9d572fcca7e5c3a12034d4f91be78f1af11e55bec14976ca673f864ab7d9bc55d1)
(br 89
(pk 7 30 0xa731e62d4f4e2632ba52f985b6348850407deab9496c034b3849777cf8443ebbff9564f8c5b3eb8031daae4b29bc5a7d966953a099db612fbdf28d34a0b2d3ea70133c2b9cd18ab2b257bf1765701f7bc0df8eb96aeaf476552594eef95d9682bf33a34c58ad3e2c5b93a2d45874d7627f678bf7304fec47)
(pk 9 27 0x3a94a0806be2fc76821f2ccb29bcc510bfc2b18f59f2fbed6853ead50fa7f3c02ce19d8a7e893e0df765ca46acbe793778ae24a29395d314565f2d30a57ab83eb331e02b6962d12d7e2101cbbec768f4b333a09d044ea9d2bbfac78e0e0e29380ba94969d6bf36e9d88756cbf78977bcc79cafdc51d7b5067cbf59832c4a5de3907e5e7cb6a792d11483e5205cb492659601078c6092bd3846fd75de3080e7ce2ae9d1ab994ecdb19778e1a728b13094402832e2269c7b3eb804ce2a9d8ac524b99ff127a02113b4fb125d2ca73a99c94b61b9a4c56344fb5983bc78759615f18b888aca47e5c2c5b1019b9b62402b30eff96f5c9f6ba9dfe629657d8850569f495c8dc7949571f0ca196719f8f2f93d33d12880ee2cd755eeaf402b495ce951fc2b0a40e3df63f9da3a37acc6a4529b6df23e574c2215dc8ab54f3aea8d4762a4b372ca16655c7ba924dfd1398b2d2efba2658dd170bbb197291d86ed505944c61e592cb895f1eea079268ad31e624aa7ff99637911f03ffece2d1a89eb145d78b2ca1b928a7ab3ab3a8f4ce2a3f9f4255b7e7c888de6caef1a9d64cacc97ee62fbecb5732cc56ab)))
(br 179
(pk 8 24 0x35d372f7377a9c42b4aa192d3d81f7e411b957bb12cb576b9af9a6112ac7a34114bb14f8fe7b0dd2b9a6c78aaee1e6baacc79565f2d5cd66168354dbe2d39539a64f505758faf2572acbf624b166bf25a90ff3e157ae9e8535fa1e7b26cab226453259557e4f434bb2a19b981bcaf072c558ab6daead57f7c131fd9c290d01e03383afb4eab77d572af539338671e8710afd375d2d4131f734ae1bfd8bf15e070574036ac7f2270795a691d72dae68d3b)
(pk 8 25 0x347ca7967b289d80af6572d8481e0aaba1c4aa326ff0ab7d9a3137c496ba696594eb99c472e95222d09c3c009533caebea9e03aae0d41abc4743fd99e2a87befbe510fa4dae69229f6265b31114357a10693221f3838fe4537c7bbbeb96cecaf4b0cf2a3b31579a54cf687c69ffdf0328a4c2a221bde80d7db994e9f5fa653d97dc553c5616dd1118d13d966e2997781962cdcb1a67cbe52310d8797706b394c117b0300c073c6bbda48a6239155ebf43b2c259ebaa2ab96fd8492a80fecc4b574966fb5d5620e788a1d763785e2399d8f5d157f7df053493261385b6abbfc563fd4f30a275d1492d886ecf22d68454c94c7f7a2f2624b2d2bbffec16d8993ad1766cf8c32e0d2f80d7e67b9f5)))
(br 119
(br 179
(br 152
(pk 7 25 0x13ede1e5f0530c24c7c15ddf2216245519660e6358ac9af775f4dafb862daca630d7e6bf79ef3e6bd5ccf043987a296eb61ef5c4818c4a6598fc0e1fca67d2dc29b1369fd681e3691a06ab1563f9b61c6b9fcf61f3dc4db96b4f8499cabbd0fe61aee8d1f52e5a039de44b3ef2b82780ca63e5fde9aeab439b4f79a6b965562ffdcab6b16f67410d)
(pk 9 28 0x7b8daf22ac035feb8d7bad54ae3fafcf7e725718b97f01fb514b5626dca343c80d89ae26599073dbcf06bccd3cbd66d519ad2bb5edc795b28d9cf76d8f3aef59c9ae9c10ebad43cdb00d9c43d9beed75ea7d963e81e6ac1b2e5a53a500cda82d7315bb58c7cbbc885d3e67b7b98553c924068d3da7d2e82bea300ca4f3aebf33d7823e0c3de5c0cc3db362e173657f46a95c4f1f4b479558f373322d2acda95c062aee6415982a34a679ba3d67cdbb34bf2e039250e07af4d592f74a301bc8b7793e84f95c8a1e6bc39cae417b4feb8f2b73720806ab4ae6746f78f872d8bb706af5eb36bfa598c5531ad4ea335c2bdc290d0369e1e393599031eca66283c8797d2dca7321f037ae5e343689b038784a9d7d74bfaf06d5f87ad8f73107d4f5cb66d3909791aeba037655da34b64235edca6f5884da8d5c3ef21ead34fa6b94d7e975b9eeb6abbbd68af3213caf3afbd74aa97d72996c7d95c7ad6eb50e492771f4f237a4c1abaefb99ee9b43924c2af03d1a7b34cb47d369077ad72c91e32f0707e1e19a35f0c96fd61957909c2f5cd5751bdd648b43a356e5b36aaa570355f3cadc0d2689d47de62ab1ab3dd7319cb499cbbc1f55b391))
(br 204
(pk 0 0 0x0)
(br 183
(pk 9 28 0x1699baedf85cc503c36b7d5630e6e878ab0da7b55a1ebe5b44c79897d263e03c019b57d7abf01a2971fee8316354ca2612a75c5e429aafce95c5597a2da2794f86d7c4535accbd33730bb7ab99ae6ae0c2e95fcc558a60601fa4ba07658de2af3472eca795cc880aed60d53d3281ea3094bafc97323182be027bb388e514579824bea1eab36e4cce078ff5cbd3ac0fb9855b125e7cd64aa353888fd6a571b7a286fc6aac22bd931159ca3078935a47212f49b11668d4474920af47f6a37c031aa27cfdc64d6878cf44265a16ed6e65581e79b70b9c39151be700c7c41de76e7bae6795a29c7dacb719de5041e3cd78a79fdbe1bf73559ef0f0a0937cda16b7d7ac40f1f6b5e459b145ad60c75d6907af1475df6126f9ecda5a62b389f3146a217ac373d9b57e6737d6aec36b373145ae06670945cf0f8a2f6bded733ac75b7c33d1b6aacd72eddcdc03f3ef)
(pk 8 22 0xd70f8838480f25d66c7c5d7582a4db6970953b2efd09f1f97b7f71eece5a262916d5ebe5adbd88fe95c338b7f722ea985653e1544655f7319e9e23b3ce4da8d29954b99f41f07fb9736b19e9c673f9d94f7b722abfce514f8b99cc8b01fba572e7b6cf3107e9c53323504b3aac5e992981e6b94c4735bed1a443ffc5827ce79c8749e3c33f623a5fc37299f4b994e2e01e0424459c1102b611558f7bb99ca6bf2ac0f7c59656788e5dfed1445c8db9af749e516b95e0207ae6995f6316b2acbeb45cc7de745f5455fb4af2ad9c5a7f2e62537ef))))
(br 115
(br 179
(br 152
(pk 8 23 0xc413a50dcb00decc557bda65bdc63a6d8ff984daa57fb3ed7d6b097fdf66299f6139aa622ab206b3f860371d3e2b309ac57d9421d7fec1e15eac2fbdbd652557b4ce599b4f9b2b9a6592d8e7f01beefb5bcfb26df3de62b734f1c63de77cae79e2e7f9fdd5879b2ccc53daec9603235765f3390bb17560ab3a6ec8573431b26701b7f234be195d42b766299fec48b49b33abc4f085ec063e46a2e6ad7a1949b13cc517ebcc4373d9b6e8cd6babc62c47d91eee9891a5517369de84e314d9658ea4ba561518e3b38af0d13d8d2fd5243033f)
(br 107
(pk 7 24 0x4f56f65884cb06fe28b85ebd3d94f65a60f9fba9df67a09e83d64a9c1d9aeab99ecdaf76ac2b0b82f2277fd64317c875e2fa6c5cde55e435a1fc3c5bdd42d9f69dfef5abc9b43cdbf63ae3adcf2f747a5a21669b573155eb1)
(br 97
(pk 8 27 0x21109c92b338385e03add4623c03ec834dfca7f3acc4b698ade57adbc66a55a299f9ed1394e863be8d4d78525f0d108fe49439bfa6c6380c2aa50fdecb13d064d82fb4b2dbef80f2fc3cda21abc43efdd8f203d66eabd019b4f66ac54b4449edd06179a75b1e492874ae0d7bba8f23e56aba4dafa3700f29ca454d5edebe85e5369b35757aea256fecc271253aecc21793677fbca53e6b7f8adeeeab790610d4e395f16f8bd6879d52c52878857d5b818d33ebdc4d952d5d43b1)
(br 95
(pk 5 15 0x2f5eb1f54abc9b1f9b57161b57e1e2a21197d7d78ebebab5d2d)
(pk 9 35 0x7b16abd7479fb18b732789df6f1681beeb23f8aa914ae70b8dbafeac0d658f243ed9769ed385af23e2d6990eaf3f29decbb6428a51b7d11b766d6cd81565a63731c373d82a18af7daeed8469c06ff5e259b7c94e2611e22b2d645f7c06b6c4853fbea7dc2e63d906eefdd035290caf77e8caff92c81974ffbc2780c965336a1751bd6ff2ab8a33d79778da54b2d6594d8cf58ab8afacb28ccf4fc3cfb9ecd59368d01ac96607bbebc1be3a1e2d5277b4cc7095f47f26ca6641d61b5e12db42ef3afa6bb289d0e06dd36936fc50f3987ce11f5aaf58d664c234cacb3de5207353747bd75e878b6c56d90ee2ffa1efb8f25439bdc56ed284409222c5e3b34dabaf3a50f775ae2f922bbcc203ee82b955716e2aec4bfa58d31c06250b95e7d79cf753d429a52a468faf5a8d1ea7c56612abbca564dfc557662a1c442492f3a6c9675878f75daf095cdc5157c5b3462ad8d645d592de44ddf7ec71566cb34dee7144906bfc09c656657fb80ae629f7ec03e8f2bc8459a7a12912a63c995e74dc747a3fba3c42032db59f77d77d7a7b0530345de7af3d9a6beaf5df65a8c45b0d93ed692e9c2d7d855a61aee603539294fdd0fc71fd9aba15dd84d6f5f)))))
(br 204
(pk 0 0 0x0)
(br 175
(pk 9 25 0xfb3fc2bed6caa34d69b71c05f84e02b3f7ccb4f90806f7d9d4fdebd14c06e3b3c5c226986e5bd6621fed28c704cc74a3f1f31d1736ade671bc7f7d958b7c7a217b6e63beaa33f79f6efad25884da5b3508395bee1707c0dc742f441f33ae633ea8857a4b5e7784bfc5256af622d0f10a93116ff01a52b19310adb42b3534ca790a571fe7856a628b9a421f385fcb6dbc3727c53579684d8a927a57c7a12186532786fef45d962281a168cb78060a3e35b6515eed0f91e9f38ac5a634caa15ef7bdb87e2dfde6ca354f8b58b3e3b350beb9fe6ddccdbef3154442fae27a2e9f0ac29aeb485fab20e1583d4faf313afddd32df61ba7c7f5d751f69634cad177ca2cebd38b5e03df6da625979cb4d36aa2e3f96f678db9fef98965495e85db6525bee12673bca9de44a29ffbb99e72bd7b73258abefe6c598c3a2eabd49946e662531177c0c3f0486aee1537bbef3883817ef1074386ea678dc29adf3e068514e2e0670f2c7bdccb294139ea72e67f036348b80c57bcef60e248fdde0b94e6f0a6c3a245c4c75b3d4eea121351cb4516f67b391a7552122d4d7af6277929bf9ac7e2cffd9665d3c25c271fc75f)
(pk 9 23 0x66ea9cd7c71aee2670e68a7b82e068b91b3e019fcdbeac9fff3ef2c531ff34b32659491ae29c3c075dcd6f7c75cd89759a495a65af57701d0eea10e533b64d7cc6e6f37d9273dae9da29fd977cb2e62f1275f9fa2cd02fba7afec6fa2e8d62ef9fc5ce4cf66fbed9a7e79db8af35cbf46e936b8afa5d3f5dd73754917c7f799256e26171e63f0fedfd2533fb96339a9fd1abd34425b30ae591facc4a635e79b0729c95e7f62ce38061acb31496234ff69f5e92436ff59c59af427ccbd15f658dccc73372d6f0f9733f5f2bd6e4fe39e67f36e888a8d4eb403315eb7cb9befbe5f4b9b1f2c1a26d8eb41783c37c9c93de9737b17de71a879972fe43b501fa4ddba92af5151777cdf0498669c71240e2b04bee343fe587cb983f7db70a638057b231ec98ebbab2efd50ea65a57f7cbb6fb54b3e60905c64496714c14a4b345cb8b637316534bd825af2eb486bcd0e1f37cf65d318d31fa8d36e5dcd3f1889376f479b1be80f75668887fbe9acb40b9b4ce8b80e870c585fbef))))
(br 185
(pk 0 0 0x0)
(br 111
(br 175
(br 114
(pk 7 26 0x87d79b817be5f25bf1aeafe6afcdbfa3ea9ea363c5ea9d78c8ed011ae75aac409d5257b54f57df88e06594d277c05e72a25e7877ec53315a31673dad54f8df16a9ab0f36675fa6ec40ae32b47a7c7fd72cc0def9aeb49b8495c71894d9a1b2cd4f5fbbe6b2d156781efba26a8b41fd50680c7ee9a563e8557c09f7efc639562154a2dff0acf866897f5eb373)
(br 186
(pk 9 26 0x6d945d76d87c94c73f2cce2b98f11f914952cf735c938ebd72213aafe9c51abb9256402f77587c59d192d734cb4f01b7249d75cc965b0270f888fdb73708bfb5f673f0fa76e5889b6e45b4b1cda3dae78fb977ab83494eb12d91898ee7fb2e0329f834448a724a5bf787126bc1f06c3b3c9c325017fbe596b2758f116cfdb69dc09fdc5dfdd57f06e38f49fcdd5e0fff43f1b392b18e043e6731fae4dee64b4babd697e25fd97ddfd24969d60329b1c1f60e6caaf9f2ae62016ba1d8f5bfbbe47e25b932fda119b92846f44bfbddced32d14cb9f17a9f55cab2e04e6e953d7751b5f2cc3112280f4a37968f806bf5cdb61b3b4c5373dc7caca9eecd2ee457563f2cd9b3f834630ae30ed1e7bf9c11e0d8fe591114eb31f2d4f2dac9686ebcf7137f715f579dae3fac9ccf845a28ad9e4f8f86ffa22dba61cc787ef5ac4a32f365d7a2204efe854347f31e2ab333bfcb4e55f4e19cbddb2d518775ca61a9b87d9ebf3fcd969c09c8a0db5a7c9f37917df)
(pk 9 30 0x1c9edb23f14d8ec75d7169767bec04961240cc8c4067d3ecd7aa7dd38a615e38092c067222d54bfb93e976712fbe31fdd681f0198e032d464372ab545f8fdb8cb158fa59d5109e87cb52587f1d9abd4f9a41fbfd51f54f510b5af2fd5463ed07c371dc07c1a06c526dbdf2f3a1caa69c7f53557e5f1f45f6b53c96a2d335d26695bb344dd8e1bb34d3b6c50e535f95532810de7b9d2cafd3883bb402470be3b8e8c856abf6cf0fa1f41fd7498194fbf55cfeb4866bd9ece6b8bb8687de95fbed9fd46f7c8d968caa7699d0e9fef937315e965258facf57ad85c2f8e54cb61718f85d9cb6cf0934bbe7f007263a536798968f6cfafd64562d41f1897c041a1bea7baaea804be2b5f8340c4b76860e329763cdd68075e6d9dbdf31f4f0fafeafd9d9f0b97ea4dcc5f21765e388eb202fb07f6f32eee594ead698eaabd2cddf2174b79c7f13fdf25229a54f192cee612d6e554caa703df6b784e012fb5ce5eedbcc32dd131cc44804895)))
(br 125
(pk 7 19 0x2c386d7eaf4eb49bec263e917dcdb5ab21fcc8eb3503fc70fe5db8880deb9703d3eb20d2dabddf12ad830fc0d66ad5f19c2b324a3f597df79ee2d3f592def49203c340332c72295)
(pk 9 26 0xf71b298c7a98e6aa72cc65df1888b19c96365ab1c54e437ff743db897f8bbe14624b132fffc12c36c75d0f1577d7c22cab1cb35a75fb25df3623af54e699cbced7258dbd722a36fc64ce5bbdabc2d7be2376c318db763cf609d7248f880f8e04de97ac54c2a6bb12d43d7cfe2d592371d7eb8abc0f753d82dea6f91314b322bbec75d8a81ea63f7df78947e37c97a9abf70fd2c5307fd76d89fece29b9879eee0e19ce61e8a063eea7d43ea75f01b0f29e0db5054681739bb87fcf41f9c8fbeeb3056729f62bf6b10ffb3229fefbe310cc6951b6757bfd96696dab9ea0c262cc558ebb1b17fd7be3267122fa1ad5750a9f83cea1b06a9ccefc40f7fbbe04a5fdf78535f419c99dee132cdfeaf2daae12efb2048254c6f596390c8abb96ac79ab139659c539b97f2fe699ab3a897c557afdaa6990d8819c4bda1e58b63dc5eb328f91f19c4afa6983c9b15d73bc11eef6bb1ef696c7c668f85393f7f8fef95c44405d7f0643daf646287b4c7b9fb3856eddfb703)))
(pk 9 28 0x1851397cab2e65ddd4497ea1ce15c44b7dc27fdf5d4f0dadbbf73055b9e2cb1fc7357b5c25ee7b9f98a5b2b2e6265cc09ef461df0b735a3d172f40c6b64a7b5cb20dee614d95046ac4af3155dc8d95df06f732cad7323fbb69777c0332b21322a9e6dbbf7331cfd6ed727ddf0b7ea9c0af7cf21707d965a17fd2b8639e32b2d71aaf5d4f725cfc97733e19a231224bad3e44963f9ce41a135dcbe23fe1f476eb86c7e13af538b4334e622a29cedb8c61e83e995b83449eea34619ea3fac5fe3f4b9da16e4e31f76a89215fa8c7d3d1d727c7effcf95c517b98e6432cbea2d8f55f3e3509a9dafb631ccdcc8bb6c3b7a9fef93c35257af3c318d79918b5e7c324162b41a99b4796f00d3e19631e8bd7f4633f44a93ec577c2f86c6a33df67a2e62fe8172de2b0d71ca246e631faec7ffef)))))))
(br 159
(br 160
(br 175
(br 182
(br 107
(pk 7 25 0x6d9e9527d8b3c09d42af36a5725de27baac975a6dbac6a7b829b504ebff21cac75a2878636353b4ad9e59404f0ce7df3bea129a70c7dd4695c4c50ff84ddf2dc6228274f7e8550e2cf1b2436e4353ddc9d94eb9844731f1d5dddf5094f042b6d969528c875973c42f79b620ddc991d7dcf723a7c54ab3f)
(br 77
(pk 7 20 0xbf5af77e0b66af44abc6afa97e7b2ccd31f565056af7d61705fd66ceb445a14efb3db452d5b986f02eb9add071efce5b88a1b88b5abf7b79cb2a841e7b9ef3ebd16f7f1c051902e2bbf5c4b36a285d7379d9e5441c1bcfbc1df256a63ea98f7acd750aabee60a7f86fbac4eb9e03ced42ab)
(br 102
(pk 6 13 0x2ea089417536b8a7635e3876a454358d70e245a76b8df90ebf5c6841ada6b5d69d7e24eca55ee28246ef6a131410f160a74a1cf)
(pk 9 27 0x19e03d88a46cb40f2d9b5ac2d39dfabd9e5653ffacd2f8eaee9bbbed6cd7f55eb9b3ca4c81f3dbb6667c62534e259f8ab87569dad6c7151aee69f67fb8d60782b3a545fd7861353b346b374fbabf6d4f1ac45eebf53c7e4b3071cd2a7d1603cbf5a28f2a1e2cf7135cd3e4f8e2ccfeaa7abc66573be7bed86c7e4aaf67bc4a722c56af3ab5fa9e4b2d94baa572d5398a69abdaddf678b31306d88ce3174acb6bf52b98ea7a9df2bd15786cd4a5ac93dcfc639eab07332468c9122a9c5fbf43629f718e34ae2ade2cdff36c5695dfe3f057b6d307ebef117d8a295586413ffcf0cd792d18442273a12ee523a7b411578eb98973d2ba8c7e2fb59df45669a83ff764b35fd029146a1b1ae6ecd4584ca74a55a57147990fe7c334676297528dd6fd8eb98db9e36f869f1cc6ae38b7b997b8e259e5cfa9d6ea0b127c157327f3504dac69627d481fdf33d7e54c73d83e4794e6f11ddf755e80b8493d0e3de6829d0ba6fc558e2b11538d436a327cfdfe3195cda0592fe273c1d5bbf4cfe9a7598ea46b63b3f194e94326baf18a1c944f1ac6ceb539b4ed68ed4387d7e8d444dfc6f5c4b2a9ee2ae63ea57354ecabe3292e6555ea71da197))))
(br 194
(pk 8 32 0x2c5055e5a5f19d84f48270ecc4f9a1972597b9a3a0a09d1909c8b7fa7c3aba137c92a57f2099dc6a1be876c508d4de1b2b067d23a534370d8e6540dfca7c558eb367a495460a1bb9e86c6a2bef3b286770dbdc6f4ee0d8df4e256790684746771505c67cbd24a33b9f29dcf48273b2aac00fb85655bdd712acf1d8d58c355f4aa14f99d1413194149dfd6350909c9dd3e0a2b2b883ae93ef61b93ef38ca5df9b633493e678212ee9527c04b55e5599e842fa9a5ddbfa6577ae66accebd413b441b91097541d2e664e6c5c557aae0dcaa6efc41c58d8374e5cfdd9ec919e5a36eb8c31d55f8d55bdb525cd5663a0bbd759e399d6e620ef655f5628f7b2bfa36aadee9b94b267c527653a2ca78e72b9e93d38e078868a1d6231ba5ed10ec1208246c2af9e975356b)
(br 173
(pk 5 10 0x6f097b2a5581e3b9de0538817678367e094a43)
(br 179
(pk 7 24 0x4b9bcd252f8b7f9bf9d949dcd623c7e1b94d7a4539bc4909c229386abfa177b0482e9c43c5c38c59e70a11d9c0ac402f7487f384f79e8976e6a17f8c67c0aab1a8c944de51a70911cbbd47bdd692933e684f091bd0bbcea7bd02aec1)
(pk 9 32 0x5b0d99ea339234aad01873186d488fbf57b357323d558cc6f2b50cd5eb9973f39689e79c4814a6a138171b7af9bcaf9fa5125dffdf9f0de23cc587bdcc293eb45b420937a2957f09f8b0d2c614546f2befa635948386e5f13cf9b9bcfe93d89f2afbc35a71f9ed051bcd0ccb4d27b5cc6f7a52e5f769aaf61baae8ce18716cd1259bda6d37f1ee2e41c5b8c5aab1cd0abc85ee622b37e2d045359a76b3cab2d41151f999ed5cd3fe787ba438ed07984e46f41054cadbcbe8377b330b55d669ab7e70734c6637ae6522542353b0562485c09563f1988f3b46f6710e3dad077f7cd3583ff4b342b534d2f071be7c123705ea7cc9d7719a8b8777b36bcef9b5f532956dbc12d27699a4f03cc5732fe85d5275dd050c1b8d6438dc48b41e55ba910279677469b48a17f16a430dcdfca1bf0506e66df998176f349f8b12ff8a13ebc23e0dd49d771127cf62412d308f669ec8aa109ab86f579ec67776823ee876ab50c5c0ef44ed67bd169f3171bd1af3ba8cd333b5ecc74251b981e41671ac4aee2247)))))
(br 126
(br 180
(pk 9 31 0x1e0f06b8a8c86ef3bc0e34c385e4ee1ee736b01c3c5962cad7a9c8be038aafb74bb2182e3d9a41e213bbd7703c87b90a0f8dfaee722788e05c2f311775d12d287e3095ed5643cd2ce2f476f44f0dd36b999cbd0a7226c5e54b29ab04fb8bd6fae241cbe5b7d0df0bc0733a6fa8c5078c4fa15258d2f6b9bdde65b8cb98ee634df3c1b9880711e1634878b83bd42f3d91c3a01ef61e09137d46ae1eefba160d37f74de257397b0905076f42d1a37e5805f8da4e96a3462c3b854481b8dcb1579e6719cab0903c08d28639ba238073560e1e7b84b3c546fb164984f7671499d6c2bde41aad76f71c31da93b877631da4e534868734829075cc4bfad7b3398f0f1bdd576082555cabcd897f9207ba9d677bcd9ebb8c05870082fee3c4c2347b3804a5966f985de18fbf9827146044c0dcce95fdba4a3c95460a42755fdc7b875c4b65c79fbc3c75976e9056b04b1c9b04fba1e2d33b259e5403c3878adba4fd65deb9b7)
(br 184
(pk 9 28 0x6e2797a5342f2778349c1562d243c0eb997505ede71468277199c19951200bdd179a69e2d411dc834179d7a8bbb4c79e8d4ee9fa7077a53881eb8afaf366a7d1a12692979c143b99d9e09bd49fa8540b7a0469753a8e8c5bcef79fa5f8ee42f32afa31636fe1d3189078f61bc69e6ef8b89b259a6e8751dfdc8aef31a57f779a506553f9a5ccf77b8203d7a17d3ac5363e9ab0ee76808a7ac3c2c2fa6775563a890ee9391462ced5f4050f2ca3b0edea0a9e55a1816828d04f3b7a46dd2add72c2d5f4f333bacf37daa633b5cc3b637b33f6f28c1e317bb3812c54607ae96a274179f78f71d99c0b258d5601c7b09f7ea51aafe394533569478cab1ccf917b88362f75cb0a6a7e5d0651e89c0bbdc148af36b17e54ab03cc574038dd5700f1706ee5e70e7dc3727729ac6cf1613c18379c41bb3c171aee200e55062f04dcc977b81779c2f9f05049568a04f9f2e173dce52b9a68bb54cf0fb7)
(br 186
(pk 9 32 0x5a357a19dd0abb28c5140bc906d2c86339d237a8f67242703c96eb6e799decefeae8e984be731c9f5f888b3700346674595d7703adf66be2d0ae074dd777f4e7b0f56e95d28741dba8a675de1e4aee13192ca55e87854cee5d63d9476e3aab1563379aee6704e19d5cef9f1c8c46cf3b70919b5a5c18b3ab74bbc1c3a6f13866670713c58bd7766fb843c2cce558e84a2aee51e970bd9b965ebd2a335bfa01c67ba433ef3bfce3934d5dcef178ef3a1d77fa6fd02f2c1db0b2ccef75cddf6e5d8eb3d735f8ecc4b67097cab35bde579c4535b50273b288f3cdacceea87836a3dfd21ec2f39d6bf577827b9575d72ce94e20796e85ca6a29be4e22f114e8377d384b7391d378d678a715fbdd3b90f436f68d375057706c0ebd7ac5b6ea5f19b8c454478fa025f7b424bd099950f2aceb3df541b03bd65aaf64ed884e0dadc478ee4eea3c6b3adee944b6183)
(pk 9 29 0x672a2505e4cae4a8d875a2dd29a1172fdde922eed117737731998522f51e01e17e328d6ffa636128d1a87a0781382fbcc75ba171a44ae6c6f75d03c0e79c73049b356f74dc24167b1a41e5abebd2453a11b978c07430c2d207add7d4121bd2768cfe74e275aee9fa458792b807728d0eecf09199eccb1d5fa1ddf16bbfbf512bc696ea37b5dba8e9a4b7095d8ef9c9c584cb63dd05f0f7a4732713f46ccc9c40e6f054ce72ba3b1c91e5b2e1dca692a4e79c12bbee42713c16bb5f47514ed7a495eee4bff4c21377bbde61b9ec7c4e0eba694baaec97b9cadd274e2550f7c59dabbb1c156fec207bd189460767bce7b18e2f578ed7a3acfc93df18de758bbfba299d5755895d28d4e57adb2d314b8cc84e1daf51a7b22b1cdd217dd3dd29d73cf5cdde91b025cce251e5e857cfbdac13b86e1efbbf11aa15c87be181396956db385b5674aae3dc6c55e19ca4e9c41b4276b0aae80ec97b59ea3cdaa531b0c1822db51b55db69b9ef2e60e4b96b8bfa49fa8f7cb01c7d6e98784be5a8c86372bf9eeeb07651b3de5ced253ad717f5d72d92cf3999e6aba3ae7106ccc02fef0615612aca3ef7a73418bc302703d2721badc7fa45259839d622fb9ace4feee966bd2619f))))
(br 119
(br 169
(pk 8 28 0x1ee02f33180a9c3664accd37ad743ef9b925d84c6da30fb89e1b799ec6f899a6e4a43ecf5399dbe262ab96d6bbc52598931949b4b6c9b98d5f726c24f77e14a0d9e60e69afe5c3662ce953bd6357f4c2132d51a58abfb98dca9d28df0132cda52c95f96c96f9bf78794e4aab1cb34f5ddd2b8e5067cbf2db3878d1afdec7bfe9eb4f90f7c4bd4f827d6967f49f72c40de5ee664726d25ae625df9e25e2f1862a5ae7d5914733e393543cab6b)
(pk 9 27 0xc6dab6f11d7e85ecd07e0c1557f0ee378a69c92b343b8ceecbbbd4bbf27861d747afceaaef0d71836b0c65deff2f3338de05720f85ef9a122e0b97044ee5a8798aafec605d3285e1f223dc9c72da8de0acd11c49145987bba740e411eeeaca354333d82b89e5c47e0bab20afa4e3de5906a78781bc141be61de60203b3424441e03c9407228de87be4320556430baf60fcfd19ad3687cd9d5b57f4cabb829b0e77a99c371bc03a6519ec59061099c10dabeab21edfced16fc8da043917c9c85fcef4cd129376b391423f04827d3a892f40e0fe680f0a74cdf909ebd37f0926f2c36a09d0966be43e472ca2fdcc5f5584a7bb58de3ab5cb89b8275be229e29b4334efbb903cdfc38b16c5c837364bd8f604aff3be97d1361bdec47ea93be4862713b5ba48b966777a6532efd42038de17b345a433a3dfcde97e2d7b078f7021b193ddc9d6fcd6319712aca5e9d332fdee07dcc4bc61adb43ebb219de96cf096edbd6e90f6e488b6845d1be31d82632f47d315ca0f9d1))
(br 105
(br 217
(pk 8 30 0x2eef426ef1ab342fe5ec1b2c7b0a03ad0dcea171f59e43217b746a650aa0e5e83c1aa50cf3c4bb66b55867e70ab48742c2288a35682c8e03e756b4c2adece4d2f69a6f946adc3b5ea47b1d12415f3e4415a759ef387c7d34d1a23a6534add43442eaaccd44160788e126997ca408a4f7b7b99aa7ca8cac94f9323e96f7322d13a89acd8b5f390a815081e8d16e788ec401d77106152276f46fe159a1946b05a8b48750c0589077c98a52f39570f)
(br 224
(pk 7 25 0x136be2b2cacd0904c688e65b95782f37da4bf877c90f431a58d5ef6354add8568a840595dcd9e50a1e8d021501c0780ed8b3b76a4566a1c8687be4d6a2cf558d28d670e455f2cf17998f61f1becb3af3837228719be4f3be6882c3b7327f3c8d0fd08e596f91bd1a7b5387cf9ef67820dc5b3e19b927d47be1995cc72a188de26e6879051a9f6712b1cc71baaccf6bb7)
(pk 9 26 0x2e62f8e8aca72d68adebce03f18a409651b48e5bc6a6567ae97a0b21a9eab8655a6bbf1ed7ea4b7c6312a3d8a9d1698af85b7e0f3bef7022959402f548a355dcbe0a22431d63255373120a82f6d8cd6317205acd4f25abd1a05df80bc2c4a1bce53ef4375d690758ced31cb5b88eef114cacf5d825b829736ecf7faee620a3a24efc14aeb9826c204ad85c45de0993b38b74d80ef386e194b6594d2029940b07c3cc6154d93bb6c0bbce4521a1e67089bc671917ae81d4d8fbdc6f0e8daafe0905c729f156b0dea3c15bda7048ac68750fef90f3953af41c474efddd9f2c5bb10254fcb2af69a41dcb878745ef490c72ceba8385c693b506a787e08cbdb77d06224503f97fea730afd7781f5398a09d6b08b921883622f0e8ace52aead0e87d74861788edb27722a1e07c729c9f3dd329da3e3abb8a9858dde17a0c07c732c77da1d6b1eeec8dba6d9bc2185df25be7aac05e5848a9a5aab980a1702eed088d678b474f6ead1a54b35f892dc0b1cce0de082ad27b57afc2a745a0a3ad68d11c03e3a0ed8744cab3301f82bd26cb288e8d2ad6f9665b3ae62ac0b3d32a845f968bf889cdd19d1)))
(br 182
(br 169
(br 91
(pk 7 21 0x6fb1db2551ddbbe3ceecf93e6b77e5cbf22cab518711a97ffe5dc6520f9927cab8b82b765229e058891ae9c5b6992e1cffdf2227f8dbdcff024bcae5599a6a36fbbe61aa528e9d7ee78bf12798d6244f218288929b7cae1bba0942734d7153b917179e75805ec629563721b39766d310788a0791a37071090df171f10df742a2f06f7a4272ef4e5ebb46212ba861fc7)
(pk 9 29 0x3929ec546bf31d38fa2a3e23da91078b81e29c76a8d52acf0dcd33c46a5b36afc6bc773055884afd8dffdf12f735f92cae5d18dcfcc75f73de8de6b988f0dc562a63a74ae4bf7d9c1bfac3c56e64ff520e3522af51a1b93e6235677adfe2ce5712ea4641e19e57a3056e69467a731dc89e03db4b9f980dc4ea9077b427f531d9c15e66dbf1dfb981eff4aef59b4e4657ef625ae79e26d7f742107c597fa5bdb1a9167ad2a572eff81e315205fc7f1c6d453ddd6ef9c50cfaca69c2d997f9e2cf67558c7f75dde77587811c8f89899e26d7bd5e774131703c5bc718a7562ce7cdcc12ba3e27b03d8c05fecd5cc6e33cae3371a57a32fc0f87898a3c75fa0ae1936f58b57b4bf724b7cd8cfaa33bd97f74338dfa98f345fb1b997345c28cfe6258dbb99895bb16c25760f3c1e1e1889752feed0f6b0b50cfaddf0cb58d49407ae78c3ed3bce786db670ac973cc787aad3d))
(br 166
(pk 7 16 0x72e5292eb676f51a411f107cf05e8611de7ea3e2637acd79c968d5fa5b2cabe3afccab07ee611c0874bf49bea2ad9c5405c540ae61dbe9275ee791a1626d775e87e09d59abd2f488eef63564379c4f755e8377691a4437f7d040de36bddbc8395676ee904f72c6f3ae655a2dd)
(br 185
(pk 6 20 0x62bf1b91be702e435cc4f7c9ec05ede41de7d8b0566837a6c88f77663aca1bef48dbe90fa17541)
(br 77
(pk 6 25 0x56771f1dc6e7ba284deb2506ef60deee468ab624270584cb4cef5dea5cbd738e5edf90c20e0f3e2bb0c42c48838175fa76a5c4f1889059150e3e27287951579e0e2c83a5a844716df57375)
(pk 9 35 0x3ce0a6ad735f49b4f8658bbe8750948a8170bdba57e9159a74dfc6f2ac6313c3722afa5dca504375a078541fb9aace904777b02c3ececf18a857d519c89e2aa72dfc8f38fa1c8a178c7346f3cff36bf4ab87874ce7b2384b16aac3b99d9ef6447b433198af38285fc0f3dc683dec59bfa1c2f11c8a13d5685cce37c63b1686cd05bce379d7984f11e096536fcf3b437bd0e807de904ead43c11ef6a15fa5940b86e37aee442dcf2787b0b433e4f7df20f9c33a360af48e33aad7353e2e7cdafd04274bc62afec57e676793877a629ab5f42c6f2ca0583c7b8b88eb981701fe753c48769e2721311d059c15f7dee6b19116544be2bcdb8a4a41d4f0f98d6cbd878947161955904a4ab1508de88e75889c6f4569704cc914d65ef7c295a878cb92f55641d7106f3e3a27c5c8d23556860be206e07b145db7a9e37de89ec61f11cb29ab218716248ba0f9c558a78b848df7a3ac62a1c5bd82dad7995651b3a17bd2caf388e2790cf6c61bde70fc13e225c65df79d5ea7a9cd367a6e078c71afc4744e17f098d0f91ab63a727b2362e3e23127d9de6cf01e4f79c743f0455c3d3d0e849153f73c7)))))
(br 166
(pk 4 8 0xf8b3d329568b82d9a6243)
(br 91
(pk 9 33 0x46bd8756e077bf0dd2fe43751d3aa7702e6703d177b0622f03c2c0beaf702e432871fc91a9948edf7b8cce0edd2f486e51e759854eef8e60d3894d49d770cce4a6aeeef85339db7a7cba93bdd1202c489a0966c311d37d3f52c42335d53c0f0e90695d7705199be7b6c5f57ca1e9fbf05611cf1272625d29f37d13956878ebe4a9b5e667c105f5ed616fb5753afc895eae2f33d966c279a5d0adbaf57109b344741378d63e06e3eb724ef60d6c57e789d6a330bfe4ed8bbd01c179adc824e49b4185ea30b03f273da770481e83711174bba46b7a4173e4302ce86fbb8e055d03c0bbd3d8ccdaf3415787d0f2aefa0742afd573949d069f219e2ef84cd627be46f66895ba28037f9bf18b7cd87176e6ac3297ce4f9cd02ebe8d6df065668172139ab50a2ebd5ddd3e59c756b13638b02e675f5fe4aa13a5eb35fea37bb189e8a058eafa863e5be8bbdcd65b8bc758ccc5e2ef56e0f22e17c680713bdf87d748957f7cd91438b4bfa2eff679490c166ac97f059abbd5f40f3388b8d7b12f34187)
(pk 8 18 0x311ec160790efc6ff55387c0e20ad3e31aef4629605c11ed28aef8d26f3a0eb195c3dc6af472979e752fd736785fcbf8d7bbd205de70bc6fc774cf2e6a73a7d234690b1d5ebfde711c86137567055731bd4b3dfe2b1e1c39e270aea8fbc3da97295cd67c9c8976a2b35e302b5d0dcafcf7c2d74f133a8cf6da916134aebeaf4866b46a2db8f72ac65ff798867f73c456baef024b2ffa855f3732e68695c15fc973ea23947b597bdf2fd3c05c698eafe37a6508a1ae817c7))))))))
(br 125
(br 175
(br 107
(pk 7 21 0x1dff93fdb63ec1350d5b57eb708cc7185647846f902e61598ecc98c632fd4efbac05d6f3fc56ab17cb3334c5950c5d90c80bacc08b78e9ff8c2b2a05cd3e408057c2a0b8573cc7dc49991771b9651d854fd3fce8b30265efc6564a803f6ab2c8c8e98e684332f93d8482c8aea53423e447ddc048f2c0a3e81736b3c46a131c9)
(br 82
(pk 7 25 0x14f16ebf627bea13013dced5e1daf9668731356026927af0c4251eb88ae7cdaff634b0d584c64603bbfea69a0b13fc8cc976c9d7be31d3cab3c2a5c353cb28afb88c64ebdf52368327d521935bab15f86a95d65eeff2902e34f3d257323b2576111e318f7c32d52a29599d0874e21f6d7a50b8b503c4bd525058d49f5d62599fea451f7e3b2fdfe524a2bc664eb15a1)
(pk 9 28 0xa9846b53d6ec43a2ded6db308d6156e2e92a1a9916f09a2cdb5994f8b8c7bc63923127a3b3faa27fdd8d6592cfb860d78f54fa2fbf24594b4c9f3ffddb6ef13a6c948c39e2a6a93d62ab0c39f77949663545c2592ff5f8e9de53d4afd6f34d478ad3e529943759251cded67f57146aa5bbd9ec9716e9846b23050873ec91f446ef29598d7df0771e39ee15ea950f7290525eab1c4984a3cb2aea2e3e8267e9e4f854c53fcb79d05513c44b57f777c3b5eef308c24b64ef2967a0fb686b3502e1dcb66ace31b48d9eab094e81763948a966a78a7de27097740bb35feb25297f5f5ee03d56c4c62a627555dffdf44e130b5f3550e7b9adaa3b5f8204c9625a7a07907245aafdd4a4c916db3bcad086565e74ae0a9f159b6a104a919287254f4ae543605d5e1f5b42a0b6212995782c17da284ca9ef3a7d3f532f516edb13970da6595f0c9d9e721d969c46f30fd887fb5d252cedc44610a1b8555a87d328cbfb0788e0b15abd86c05ea7621e9aab36ceea790d9eb23213522452c7dc174957b61b77ac95679b592ffef81)))
(br 169
(br 180
(pk 8 26 0x313cc671b36b25f6fff70afbe1532ef32ecb34194a44f9be0e0a89053d80f3fc572d4bbe09670aaad0e6582e59690bf90d742bf604b2326f308f72a5d1d9840906157edbc2b64f715a2c4379aac1503de152ed951e3177c4e7f7741be2de91bfdc2f7a5b5639fa8711e4ee53407779beba97f257bf7838630614f6058277bc45b6177fa99a17992f74402621ba2e4320e826703dd64c4bf56b)
(pk 9 29 0x902fc6f6f387e138f24f1cbb82338515767aab02b1fd8bec9936f39edb780e0a0bfe4260595c78385671178e498f88c6304de00b52240f02bebed8ef072290c62f070adbc1ba897726a3c07c4e1ed57f5fa7efb559f647388236701419883881e7b0587c03fdcb67eb8a88491e0900f3203ece58b67e55fc290c759286fee1509fb2cf7814b7fe29cf0cb6856fc6590d4e498eda1ebfa17ae27b4ae4a5b36914eb3086cd5c911afddeb2763ceea4a5b21aee29626795cb7782aac623f32c13a794a652ee62c860a18ea99eab6496cfc088646f98713ea49695c363df6c363f10e5762cf0ae48c5b4ab3dffc2bdedf1777c9865c6faad926a25e5767b24a46264636495ca9578c3f3dcb6bb31632acf7c8ec62a4d35f9b431cb3215230cf78547eab67076527504dfb163fdcce63b2bb1eec556637bff8fa2377f9e681b5f93f76cf4aeef192edad88c72e7b5b05ab1612fa1462465d9512de676310209ea9d476cf30afa3f11828aa6d921dfd8628f478b6fbb3dde3576ca9bec65b1ef7df30aed3475a7ffc592b0bd06abb58d6cf4179a8ed56753189598ead54ae85cd2c79ed45f7b7bbd0e3223156485e3f4f8ee0dd))
(br 181
(pk 8 23 0x12708d6447348c9f99351673beba493c4e53ee8be673a1a4e8fde69625a2c32761ee93a5a4ddf9f0eccb3c447d339771b82c17aa9e565bcd5a2e89d76af2cc7d34916be8e82cba96354f8ec4592efa10ad9e458283e166979bfc64da2fb38d66a31939fe31646c724cba74170abbe6b11b3c65ff9219499d8ce0b6388f2c3b44251f6496605df6b89d68741867fc8b49d0e3)
(br 173
(pk 0 0 0x0)
(br 187
(pk 9 29 0xc8490cc444ec32cb2d5e6f58361f85dfbbd9eff3edeb3dce8ec36a4bf15ad8c487bef762912b17fb9e850ed2b88abe6979bbc9f52ff11678fabbc989965e841b2965f7cba697f87ea59aef89e610acc8660c3e4aecee289c4e9ac95c7e617b962c62dc50eff6cf5d2e9284828d85876c9aa5d8d8adfe6d33d2de35678c99d899a867d9d97652f318d921d12ee58740f79cce323b295de4c692b511dfe0a6a8db1ef387e8a4308c98f88c962c3b8ed74bb9acf597b28aea650596f419167599e84ba36fb88ad699464f63e94bcefb5de4f8c7e1b6b34b352ba4c0513b6ceb7fa5cf752b2f377b3c731917f767c5fdd05b3c56ff35c9cce35dddeb508fab3185eb7c8fa7d977e4ba7fee17d2b587d459e43076c8dc933ad8893baf96d40f7de5a650c59887d9e021bddcfba127cc5eb63339bf9d9ee7b0a65f9c36b664c3709ed2f072188bed32aee6b938fb3a639aab2e8abb2099f86df623c7d6688bbea1055dcd74f)
(pk 8 33 0x19a151be06dfff27cb592d647f573e49ee7a5951e290201933ee8439a4c7e95e710a918730c863daada596190bd06f3937cd1148c45039ab3d8e858748f5095655771f431c395fb1f10f9860a3bf44884cc902c48fa2350857ec89f188804fc0b9faf3986a205da41222860560245e45873b58b197d42548616458de230f986bb8fa3e23a23261d8b88e0f28d3c55aca04688cba265f8382c7ecc2709508e80e2b2a0f17da21f79c070d8fc25a455fc88f8f0c4363f25ce94474ab4b2cbebfd420e2995e75f916c91d9353cc6247623dd))))))
(br 175
(br 115
(br 107
(pk 8 28 0x1bef568fc4fc7076f4847d3ceaf88b6dc4fde9b1acd21a172b57c86a1536f1dfeb5924300f14cd7f90b55ec3fc7442b71e2e013b1feb5b4d23484602cf538e87f1c76b33ce63855ecc4462fe3b5a68f6334ef9d9e8c7f3bab42e187e77b312d48387577acd7b37f16a0a6241cd259f513e4fe788d8c56f601a379c23769c5a705154398999aa11e39860a30da4667687bd3cb5ab30c7d1076fe54c7dbce138a828ff3cff28bda9a3df500b84e5a8d27886da3a3bfb)
(br 77
(pk 9 26 0x37c76ac7a79d5abaafa85c499862a663ea34cbc715f9a9f5a0ad9778ee7e91ef566799ec3fe19ea87619fb859dd6bbeb28d1515b1dd5a9effa3168a91bd857c574545ac7b422d2783b191553c56efacb25ec1e79c7bbacf4c71550be6c0f1995aaccbad20447c6cef8f96930536abd0eeaf930d9a695f41e838b44f16aea6925afaaf1ab03d651f50bfb47b48c542ac31a42bcebd5202ff8bee13ba83cc7324d9dcae4abc7d29cd2b53096f1abd9b3b88e7cc76fe0b57b7f81f7d0fa11e29da329ee6acb6bb93ccdea7bb68287d63b49fe64bfc61a2828aecee534eb36fbe4b3fd4eaa0e03d686393d2a0ef962feba6913c442acf42a466588ffc594d214233482aeafa5af38ca0a87156a330cb37abab8f432158f459e4d080793de711a847d30d8e53edfb0dfd428d57bab1ee9fe4f7148386507c860f0657529af072f9b4dfc83b8a0796a17f1d94b1)
(pk 8 27 0x31c35bd8887c7d5e969071982e786d25adafa932378a759070cb5919f7d59f2a36d9174e47aa7ea6364b6775e90747a3adb7fbdd28f0c33cf6d7560d75ff6968d2d50dd0dc786af0faf5a469a795f8e2d1bbab5983bb253db40f31cb69dfe5ed788b1178e0ae2fb5ecfc663b8a3a3b79d5e07e487d9d02f5eea8f564c2a32debda736b34b7a3d5930a8d7aeabe96556ac945c9662968ecfa29fec766df71b46daf2d4c75388c375f5d4b287696b313f5ea57c67a693154ec96dbe6deecf2caa17565a0785fd8e638dca7da1b4673d4221756ef64b6daa523f592a06e33dd5157b9d643053491aa57eaf4c3357c353cb71d0bb35f263dd75368da66cf1db1)))
(br 120
(br 103
(pk 8 25 0xbf5a55cebda76a9d644730904476209cf15712c71d7892e4588ef69a60bd53a695b8c966ab9575a82c730a9dc542e62b223dd20b3cccbf31ea08c231dbf5f1534c47066ff54c25fd38273c3f3375fb188ed08f6fb6386aa365dd3b5c5198e1a167988a69f48a0991d78e28cacd1abc3b13c98167b419696d25fd95ebaf73a755943b04bb262a620b57bc767b932cb7b246a826feeac7b595b79b49636f520acd6ebf3b17483eda1a3d437e0175bdec7254eac59e310fc11ce38eb2dc6c8c2d231c815f2daa383897533e5ce2db855b423f6868f099d96fc351f593da5a64a2357095e8d0d9b45415fce177a5cc22f165504dab43166ab759194fb29ef6bf415936bdaea660911c66f76346714f6fb0910b1c756e0a2a23a767)
(br 118
(pk 6 20 0xe5d41472afbaabba68abdfb119896973a823e86c943ee297eda312ac711edf92ded7cd8d35941442826ad4f714555ec75f18829655b9a496af17cab1d6c57b1cf)
(br 109
(pk 8 24 0x12e62189ca4e59b25ee246625990241cf17158e3db383da13df9456a081ef386ed55da78ce3379d75f6cdd613824ce6d64ae9cbec96f366997efb339b4fb28decd5a9eb54ec95da128cce6adaa32c93a13d288db385b323f27a1b07eb72ea24ac41fb386fdc677ba8f18aef14214b44e5fd08184ece62dac90676e8b0044ae8fca7df916c91d34d8ef7714da4b2dd4fcf73e192e1d28d699cb353c44d5a13af8e546b7ec7e5b29ccb257e22dc25fd5d3e67cbbdc366d33e9e2fc0b116a8d75e741356a79f7b7af96fc518b3da65d41cd9df1c7896c230f997f4daef3094f72394ba9a39e292e2de367ea2ce13dde0dfbae2231f8c754eee9)
(pk 9 27 0xf659b922cf1254163acafce12d8b2dc30d87c3f394dc952dfe2d39cf33c138f65874e237bfd44be1b97104ec757e9f87a6916f9ebfa783f5a03921ecfabf00544ed7e4ab4eb9ea7ac8988a3a21d4622040338985269f721b32e5cff1f16d131d89c234989ed8e7e16ffdf8599bd7e3f1d51b2ce09826c34e1f49689c5192813b7da0862772e25d2dec3e896c5b4393b369a57e5b64d78b325b4c7b885fe6d30bfa5b2503cd37e2b23ea0a5d8d3c838e1ee069e3e9feb660e3a6124ecabc3eb69261f7d98b3569c936224cfb043ea09d87d518094f2cc599f4c3e1afcda3b2367046a7311d36b398e0f6abdc963b34df6c95fa275f0d41952c8f44b7f054e1f1d5477e23d7c10efdcbd816fbc90ed44c34987d4e3a7b1f49eb4c3ac45fa78ad50e3163ea0a3446a7a9c3e5baf1ec5f64fdaca9c7542b86fc52ea7b68463b27c43cf91dfadc1da188eb77b2fe9e698fab8611db5655e13cb29efec09b7e384f0b323014b8945c74f77b638351ba1d9a3e4bb683761006fcec1e2e08069cc59d699))))
(br 105
(br 107
(pk 7 22 0xb5eeb386592cd9c31efdc3e5fccb267be3904f6f75bb3466691b927716f7db1abfa131fbbce4461b5798ec507037e1acbdd5e635a68b8606eb3b7098886d4feeefd53dd7eb6412d53433e2926ef3a7563f2d384fa1f4ecdaa1)
(br 102
(pk 8 26 0x749677e316998944adc134f04b1b4c9f5f14d19dabc5b8a1db863e866349d5f866ed4684b55777153ff63f09568771e38fb9ff753926043aba53e09deff5386c4be2b43aa4c25f7147ec42d3334d711a8fadb2cf7a9cbe221b2587d3ac757b69a0dc1e5bf14a5ac3329e5d22b5a541bc8ea79ef3ccf411d4f96afca68c57e942a3faa25528f79eba3a82bf7b7edc5094c8a9ec978d4eafa10f78daa4de0904e98d04a3d3ebae2abcdb42bf3b)
(pk 9 26 0x169d633ecb160b4b578da83aafe3e4e84b55e95bcfb3c5fafad948758cb45ac6245a3afb20fdf12cd5f757b3c42c66b2d522f9488ddf632db861dae190753eddec7b8919467ae8ead015bae19845ffb6a99f055e25e30756b6874ec329a9a4525b331fe7d25afd467871a3b715755ea7a1035dfad5f00549a4490738b8cc209cf047ad9fc70e7a0f31542337564b6aaf54f5b36ae968ea3d632a53c2a3b078a57d0570cba663550bdac65ac49efd9bf8dfef4867b714da2dc7293bebe1cebc32efbf7f8c5f6bf29b714fb8552c627d149f8a453478c095aaf16cfe79ee63ad0cdf99ec4f0fbe6d1f56c525a67fbb54f7415f1f5b6b225cf988aa2c8d08d8e52af67ad7bac9d947e6feff1689a8f074a3ccffb259953896fe8451b0989489ee79665b357dded2f812b)))
(br 95
(br 173
(pk 8 21 0xf02e8d2902e45cb4f8371bc553eaf1f01eed04d7d6cf0745c0bfb40a192274d209290153c037ec318704ab99eef1babc053e4b82e77dd62572b48613e4f89bf0f808de372fabc74d26fee2de85e8dc4f2182ad1bc5a837822daf9a51a41ca762c2d32e0b3c6922120a3716ffce47e2d4a59c123bc4d3c7504ef15a33ffd211f7c8d16fef9104636dc12d2229860b8cbc66b7e8d539595aaf37f012fdd)
(br 181
(pk 7 22 0x13f3f6e99ccb23be4ff53c7c5d33423bf76fccf1ad87711cc8ec66b77928655f454d2bfbb99e1619e2ebf155d2324e3fe8c6e2378382a348d0b339a5f30e2ecfea99ebaad4ba2355d65de0b6aa7c54d20291d9d073dc64ec320f2f8470caee76b2ef1f97ddf3bece55caa7ca17fc38476b0fa1f692fd11e9ff73a0f8ce471d91)
(br 119
(pk 5 20 0x10c9d0d9ca5fc8e459d77e4b96fb896d63eb8a5fdb8b45fc5a666d57ac81e525f)
(pk 9 33 0x29e1bbab2deae2393d63bf5092cb16d8b0e875a4c51f58faae2753784507002bdf8df7a24dfc472c5b62c86c66341fe6d17715655ebe8f91bccdfe19a56f45a98ae2bfc8619899f1a970dc98d0745d5ea1258eba84fad77c36a775601ef3bea3756131d02e1bd08ca50fcd8969eb556e5e9537f0329dc6430b6a14695a5f8a1f9a4df7f74126937f7cd962d70c9e90c7d6320e065bf2abeb4ccb07874348cbaa5a8b962db1641d7d520c8ca1b77a9ce5ee6b7fb34258a899c369bf1a7e2ce52fe518577c695234d097ffe0652311752188eb883c48fac65d6fe15e2abd57f590b0b755da4554243632545d64742fe4bba2d41607b697e07af8bd0ff3449481683a4d171a652dfd5ee2bfc86a175368748ece34cbf9eaba7d2753bdee9166b15be6c547d33d7143728408bedd56a0b0e91c83a2eb7469bfbfc77c64cd55c0a2f75ee01211535adcdfdfe3eb8a59dc1965fca1cf349b46b28416f484cfa89bfb18aa3386f0727ee2093bd86cb5dc44de05b4cf4b351ac697f34dd577112393e4badcf3aa5ff8a25c3886fbd5dc557161b1863711cbd3f1afdcbe76fc2a7fad67016b88433e05ca3194bebeba8fa37ac986241e4f))))
(br 100
(br 119
(pk 7 26 0x33adbf7dbab4bb54758c7dad5f30869ae47d1b746a3dd1e1b2daaeb5649b96de2af6f887d6775601295f162c84332ee296eebaa113a10a8d2f8cc6b7bf4f82cee053e96f63dbd29397a226f076f6ee769e7fb28c47341b93ba5d46057f935facdf91b496bf06f2fe7075d5ea6e3839b5cba978b3293229accf3b6ee49cfe593cf6968b6fc73e18d583d8c331b1133c1)
(pk 9 33 0x3fffd1504f63a4dcc84d6ec7635a8e1aeea324e880edd21a0cfad49aeecd251f22c9f21064beb5fe3f6cee4af6ad97a45c5bf1ac9f3f2ca82690a2d950a8d9845f9753845f8697053c462dc54cadbc9456011b005ec4fea41c6f0ccaa2f9e358ed79576786cb31f928a808ca7dc8cf6138a3a55f2c7f0e3db3d963ec987a5eced751d5dd9a3e9a46e3e1a69eb62cf19b6cf17c08fca887cf499127ded658e6bba884d4622b2ff758da69f9d65b7b4b4046c1ba7670d6db227b70988b3d4ec6ff22cc21b5a2b578d6c61b7fabcea5c5434d72da1c5677b1edc57b5abf61f27d6c3eaf80568285b6716c0238b1207b8b8e53c0baaff6e904c428aa34caf68457be2b3efd07d673a7d832e3e31680a258df3659596e296fda58e48a3b265e8172d3e43757ca1c17f1f6aafd29fc549b34758c960b59833638e893ec28c1d072df2c3e5f51966c6937157a54db3d32e43d5b21e9a68896601b2153a514be33edac7551895bb8a332d9263e4a21d2cb9f8cb3a26498ea7ffc2d59e1f2d8e8d8b2b32db3dfa9))
(br 124
(pk 7 20 0x4bbf7b875dd05172fc02f6c31133c86a781f9667fdad12cac76a5d9ea49365d382984cb3a0bfbabe8afd2f3bfacb419f1d3082af93f645fa90530b3ddf8db61959635dd4e1dcc202d5c7)
(pk 9 28 0xb7730433f6bc34ca6182aae6157b346727b54b6ba124b99ee40badf1c74d2ea4b20d0846da3d8e9b4463e84ae92c958fde779de5b8ea1450be2670b3d32b66d464592fc525bf14916bf679c23e8c1e5cac787de04b6218d1a4b39753aee60e08e7b53d177dad15e78cebe4a01ba08c214fe5b381f8e08aee7e2a3cf30d9d7438b03c96085e6d9e9ee467a778184ebb32824f77a0f91d1ab7678c3833ea755d68aefc7794f6192a9d692eba862d23adc56da41af170c235b33b1c8b9e4dddeb5d4dad5c6414fae847bf392515abce88bcf93ead4b641c9f3a4aa755cd363abd6ea78235f88fb79ec56afe82f2d26af2520f9e333989c9f4dce153a08e8e6d539519b55e4f846735e8d4c3519ca0e7928ad4f4b1c88c04fa63822b633232531ce8477ea1db3651b4867234ca3a31726092572a4a790c024391cf97e965ffb54e4a1ef3de24fea97e93725f95896a41679f0452cf3077b672e96a5c459a5d236598b19d4ef6e3057173e9175d00948faf7572fce81b96c95865fbfd32c88448c45ba1a68c7eca6a60f4e112deffba132255fd9)))))))
(br 180
(br 120
(br 169
(pk 9 25 0x9215cda692db3afac90c92b54da7b3b4bfd18070a7ba8cfc1b7dd372e04b3e317e64ab639a592c60f37c61f3190936b34d2bf7b80e37f862e99fe8ab3f0ee889b63cb9e1a5f1802b59c5ac75d4bb187f7fe61fb1cd2bf648501e9588371fae21f8222cdf6b008ce3f2532c1ec45b615fba91a1f05ad07c0e32d8e6b561e1bc14c9194fdcd43aee2503da4bb8d4e126bfb31ccb169d992fe9ea70c8facecf31c6732c57d2ee32edd89dd8c0e4ca26e4d743705afabb669d6fb120eb05c0711ebbad1f38a7eafa4270dc1dc677253c4c50484e05e1c7fee5d7bbbcea0b03d0f8c29d574eb22dadc8644b2e65aad7e4bb132cf132cc80ece4baec95b44a5adf0672d0f5f64ca293ef30bcc87bedac62a35d67aae315592cb46294df35bccfcc7315de4824049956b259eba4b1683dc95)
(br 166
(pk 8 34 0xab873e6eb7a1ba09b495172ccd59ecb74ee2d921ec62639a78668cbb38bbc6335bc36a9efa8d893f5b8832c59c32b37e19a118a0bbd715fcbfb3ca1c90c9506b0f64aee7557deafce8c462a35c40bcdaacf1d50aac7b178558c916bf6343d28f4afe9baf4b4eb7b12b3472a1ea669ecc97137d38f661a139d54f74199385e59657ed5253a92cc8972e2d821972c631b9a100b389bf33b093ba619eefa56a82bf0db1ef32daf54f4b99cab2e971c7c9c55a443de7d59ec920e5b03d766b7b8bae719925b671d19ce5aad2357c528d563dd56c6cf5f4a8d2ea75b8aee430bc84e7b12a9cc95600adef10f699c482ce29e5f182fec3a1fb)
(br 173
(pk 8 20 0x4d5865bfe5a2eb21074db6f67064df2724e236c5ac85e618670c071ab153f168585993b5603cffd2bf10fc9691b7b5662691234e3c8789b096adc8ce0fe2e5df2c248c07152dcbf85464e433265182c15c361911e6c5c99861b18847bd8f97767cb0c9ada45581c4a65d19c99cd2975d3f28c879683c1c4cb23fe6c079ecc301ccb5f3a150b56ccbfd4f5d0656b11681f2e2d3eaee6963c4de86459437b78fc38b5c49493b485ac5056320e2a69fb042cf9207c1)
(br 177
(pk 8 21 0x1975270dde4eece918a2c2f18b13b91e11f3f4879398f66af4b36c90921ed5d397509c5368c12191dee234817fd992f86d64c50f57601a37b916134a339778de2090dcf6dd21f356c6753a31821a7a8524f1a1a58a4f7a2d2ad617cce7207b3415e633b489324cf8d0f09dd6c9c33e4a1c1608f6cd11c3711e1ddb563d2703c67ec8ce7a2dbb2faf59217e1e6b1351b3c5d90b1e87afde65f3cfaa08830f92610f8bef31b18bc67997cb4a372672a7e21e9b53bec0f0bd9ac60a427277cb)
(pk 9 21 0x96ab3c1caa1e196b7512d2fb50170ca4f04865349bc7d8ca3791c1dcfd2cd9565f02e42711dd109ceabe9f81c7b26cab3118b6e59922d3921ee5992facbea1d9f8650f715ab25d96bb2139e2af09d09ee3254a759649e2f7156a8bec4cf46fc3d562d2ad0f1fb38a12ad37b9e4b0efa913e331b4c8d07966633975316d19fd5be37d65923f878ab5943dd1a1e43f5bf1cb25a4ea5f988847f7a87b38ab3dd68ecd2a75963f301713f404e7f4f1326ac17939863dddc3f7a6fe63da4ea24723b51bc1df366929ab88fdeec943d27870207b3ddc74c7899e9f71d96fa6acd21d339f866cb3ef57116891d91b8c8e12f1e3a1225c3aee07974afcbf20e12871bd715f65fd928792fed25423190f8e30dc553b87602e49e1d564ee24e2acb55c690e8387c558ab87c790f692fb3294624b26f5f80b9d06f49e7e9e19edee9c53b94d12e843798b1d65f51a48f745dea32bd51b2432b29d6fc13cf3ab19d90f87a194a11dd8ce5a54bbfbc193)))))
(br 115
(br 169
(pk 8 24 0xec6a4ad515bfc6777b5f4cfc94bfa1e5207bccc4cdea69146143f7bc70f6cf3f2a4316ac9be649f8aeeaf4055e9692d6409ee37b19be6b596d799eb2a01cd0139fa2e197f9be01b2499fa88ed883d65a6408aa2e73312c9f9470f672f43e75bbea72592afa3b35b24d405cc57d6366ba90cdf525d08f1ba0c7645a8aee37a2e6b03eec51ad7add51394f7fb24091622ca9ac7f9f966de66854140e837b3589bbb8f666b6f53a816ef98a24da0ebbd3815b7ab5107d6652e9acba05a400957b678d5ed539ac17a6f1ca3278f6c7078a303c5c02f343fb)
(br 173
(pk 8 21 0xf028f7c32d49d4eff3142aa41fe1e58653560cd2357ac07c3c6f6231cf0bfb1e8b86797f03c0fd8ee90bfb243eba8793bb1edfdffd1eaf19c26c23ffcce5864de2fc5cf0cade90170780f6203d967ec79ff272aed646250b4467301efff0cc2832932e2e3563cc4cbbe3dd919fbe9e313dc09881ffec929c2807be2b9653e7996ce7f9a96d1b25b1646b0c7454d26de1b99cd2f8b63de91f5dd06a7322d6139e92a7e8c3d8bb20993864681e65328a985e605c8dde07c347c1fbb3cc24ab2ef02e7e0fd16cf37ddeb23519dc56d77a5e96557679e261f751a9c65de33b8d47414940efb)
(br 166
(pk 7 21 0x17d7596b8bec9625d394e55ed5dc55977a17996f69c59a59a71ed85923b5c5de22d32fd864f74204a7316485efbcf0751b71678d54262ba03dd5ee3aa315fb4a63c0b90d921baf5174699b747571690a98a357124f4eabb540bbd6cbf32e2a76b)
(pk 9 28 0x7fbd8de9391a374ca2793f5fd93a1e648b77ca3a715309fe95de5799c959e7e1e961c39fa1794d73d1f98456c8afbacfc91e98d07700afa34bbe6c90c953abb32721907e18f165f4cf32de90f7718f1bfab6587baf9693f5eef5069946f308a6caef2746f518f3f19078b7fd3d92d232c0777b26c567e9074ca0a815f417938df8f3ab498fb20967b5388cd37a2b8f871c584663d1a17a1eeb2455de20ee86e7ebba77189d9e0e658f6abfbc1cdf22e4e17a6564bd2ef59bd3d29dc3bbb8ce7b0bd775fa41c6f4693bf534ed4518f6c7817998fb37a31bb9eed237ca9470e63d0c7b232770783de5ffb24950e8baae67b16a9beaf34bbe84c7dc426c6b10e485e52f713ef58d4e13dd52c4a6fd912d8a1aebee9920708d7494fc66e58de3f292d75665958650dc07626907e96bba770567e6d783c39984e53f5b89ee7b0be9607929b53675774ec622343d9cb26d7a8fc0f65bdc6f41b34be27a9ccff627765989698ab8bec3713d7564ce690bca9d))))
(br 105
(pk 9 29 0x439892cdaba311d7b9a6bb7d9be6d5abf1ca35f68721da45b8ea2d629ef8d31cdfb8a62a8ca57d5798aed7c5eafc96cd5b9e3b1df25ad517d88e07a9cda3169a1010df625a6995737d64749b16b58a4df1d6218b3f148e81c2d83c9b41dc51ed8b8e29bb1ce307ec61c87a128688f6078f8828debb88f6586e179ab30d4f63bbff62b53163896ec26e953becf6714293051070b7245bbe62bf24cfb739e6f9df8ef71f8b5ac7d83d7c32763ec474f05508ec7e72cf05138a9d292fa9ec67cdb7f4992d177b88e6ac3b44bd430ca594637ec700e1fbbeff51bd5fb386902ceafaa1bd7d88ef76301c1e0fdc510afd42ceefb18cafa0782d4608c54374c71f9296d9abac65dbea840483f607b2c2f41cc759513931da4d63f15259ab7e4a5b4bf8cafa07aec69ee2b02b807fb108a92cc493bf77cd6b43a770f1465d72257e159f98f3dee6aa2c044d81ebd4ca430ca62beb3c138d488b3ed4852068cc2a3df1bed65e8c40acb357f0f1ac56355d67936bf0141c12824b3b0b71cbb3b67aebec28c73dfb86f1282a71d8fd9e46b114ad7797bdf67b7)
(br 100
(br 169
(pk 9 23 0x5901ee463a95f86e131d8375e928db343bda8a6c967cc72544a89ad0f17a5a43c701c5b1f0cea5ec5eb18b9ad8c3dde9d83e7b1b8ce3b3de68765c701ef6dbcd614f315ba16ae9ddf4fcba315d125d095ea6c123705ea292feec8d3d8f1cf1205ba05cbf2fd483c3da92a6e904be6c0f7b2feee31aa292ab78e756b00f13e63129c3b87c16b2c60f878371eced7e1f050eccaafeba539cede79e79ac17b561e516dea749f55a010990ce57a4d81714b10abc1c48374e20f447b0e231eacf963e2524beabf3496d460dfd447a1ea3010ca7edbc179502b067ea328dcb38360b966c123b07a2e0dfd4d207afd6447a8eec017b8b3c484e45b943afd9eb54e26d760ad61d81e02522a673d74e458c5a2e4351d17f8724dad5d632b545c8341c37358b4ec8783c1b03c47d180f2a7567cbfb)
(br 187
(pk 8 19 0x7e5c5b92ed48c6fd46611c996799c12d2a70fd28d20bb53ccf0d2c76672f4c8de1b878de9ce78a527879a48363e08f69dc33664c7985e16dab1e1b8d2d639ba378ecf78ca72ed9b466249c0bd3652f074ca4b67a4ff6bea358f257f9366b91f1727783b3d9a9730719dc2d7b721d948d8b6ae6737f0bef689770a7a32724f1ebbde86c6f11e1bfa6eeb189bfb06f35060b96116d6975fbf190cc3c32876df3921ecb668c9977d6d1ac2c87fd90f697f976c6727e3900e7e37bec8b7f959f67b07f463296315c8d30f2d525fb39d)
(pk 8 26 0x1993786024aaba71cb3598bcef43287b91c9529d162f61f642a72361acc81c51c9a1f0e5f7ec678c94d1d10c4a9f8c787b3cc7186b339982393cc595481733af4fd04826f1674452965932291f87e9e0109abd4e3287bcc87b3a71930738ceb5b48ce1535b34750ebb9f80a8a9d38a27bb0e60afd9e4f4252e4ba596ca4ce7631d9c0ed75cbfd68cbd6df12963a9ebb3cd9cd37a150b31dac3b4b14fd80993359cdeb3476a2fbcf148abcd9ec71de318ece3a259d80802ced2638ed0732cc8741e4dc87cd6587705b1dfe07a0c142ffb879466736fcf6aaecdbcec3f8b90721e7b7983ca2a3c63395348d29705ab)))
(br 169
(pk 8 24 0x6e37297983fba4481701c26694121a1d170272db792de9e7d4c6e54467d5fdac63cbcd01ecf0a75152aeb3df02b5a8a085f74cd058281ed5012af1a4d949a77d10c1c5ae92c68287dd4eb9a0b878b575de29c72e944e07a8c12041ba0e5d0654df521e2baa04d8ddf8eea23cabd96719c16096b669077788f5181f173f04817b953f56abbd4625a925ccaec6dc602f33b)
(br 124
(pk 7 18 0xc98f262a615bdec60b16c6c4b9ac6c64048ceac1c13fd24dde6a7998e34de338dea10bc27a857e17f51da231de6734b8d61e59ff21e1aad90fff169d2f52d7564547f9939855acbb8c4fdbdea591967a9c742f1ad1cb2e816252659c7690498f0b16f551b881539d93bfcdfe2b4b85e1b35c1)
(pk 9 26 0x173f0950b5504ce3793bae2875f45a67d9b0ee33bd6f0d9644b9577bd6bf3f2efcc26ff539c91aff6717a87bda4eebbe7ad643c8d1950643b8887ddbe8e7a879d4b0ad3c5385ac81ef31bdeb11cce3502e4363d26c7c663ac88f0542d219ec8569f2cbb2fa93cbfb3d425b447631dd368939ad9878299d7721aaf05425226d45ac82baa14b5fb3c1ba6526c159a6f04fbadf31b349b06ed63551508bc4b5fb19d1298f0bc0f5de4cd6a27612727ae9ac071dc3cad4dfcdf7799d9e51cd21e179bf828fc8ebb9659a833a5defc6b69bd1365dde0e9c4375d03c470511ecd09e3a17b3cdfd9a38bbdcb0ebbf3486c2f5943d5c309f8c6fe7a8c6f65a4c0be63e99c0449647ebbb2c93b58284d3fa964162dba3a5b5fbbc945933ad5f427acf512d362e98b8900dc4da7b4ce3b0f096bf5f57744e6d1d878253a674d91b8e3b2aef8f02e26d8eb54f5fb3ef497f75c66b51cb24d644617bbd8e679ac11689770caf629575f12ec96507fa5f8caef633b32ca92e6735b499)))))))
(br 120
(br 185
(br 115
(pk 8 20 0x499ee4fd65a4cb775f5611ff9e90fc69e1a5022d65e39fec33ece8027e51cb2bf160a3311b2d1c314747fa1f8f84f3a65f3d3dcebd51140b7d7894634879a0bc6693cf6b4da33348278e2d3acf6364ad1ef0cd4499f8ab1adc6d6246d917a071c63afbad1c30aa4fe2ccba23b464d48f4f6ef67b9ebab0fca96d9285d5e355b4f04cc332e4dfeef67897258c14ea7449fb9e24b3698bbd572adf0c755ac37f22ce1623f186c21335a7ebec53ff918a87f4f126c68f98b454c4a2658dd59e23a01efa1)
(br 103
(pk 8 25 0x98721dede704c680e8a3350828f39982a365c0a479bedbc4f79d2721aca23a1e326943baa4c5e230a8dcb70bcd43f968729a37914071693c3779d2721ec690d0b87d4223a1e19f5cd2dc2f2cb8e66b2e892609870bc159a82be4990ed2748d12779c070fe6f505f0f23725ba4a3ee2a0be5cd612753f0a88dbb19bccf62ae54239233ae798afcbb5f2be1f0e0bdd64c8d7523c1f6f88b28526631a23c3e23a1e6f85eed334290ba1ef3b1e3321ff796164104f5618fbd5169521e8c97b26293967cd421f21e148d5b919664c93358e8a8286dbe5d8280bdb8d5265b919d4e814c58bf8e7e25edd26238ea8ced93e9)
(br 123
(pk 7 21 0x1f2f4b7c303260b1a80e4f8c4cc3c5bf8a9c277d49d76cf5384dde99424f603f50cba30ffb132956932cb50c62349565998b4a32a2d131ae485464e82bf617a4d4f4fbbc9612eb12dc55fabd763afb098d54608a702354b9d9d47466df)
(br 119
(pk 6 20 0xbf1ef6ebf516de7b9d0cc14b27eafaba6f59a6198a5bafcb28924fcc426adb78e8656e179b7d1434100b6b3c3a121bbb5a5f932b6bcdde1b1ab3d2e667bb7f)
(pk 9 30 0x392d57661510da592a0b3d4e7b5acb7e7aa30b53267a51952dd6de6f6bfa6fabd7e9baae7e75984364ba55c5855adcf4a7d193d7fbbc03654ebe8d464ccea087deddc55dbbd4e129995579eff885e65b5ea8a33321d6ed68dc9208fc6612bf3a2fbd44f6a8fd96b72db8a4363a361e390f3bd19ae93cee182d88eb24f36ac02f3122f8ca193f71cc77553ac82c7507fc62c7752f9ec86c5025cdd8665ef50f9cb6f510994cf54fd279b7e39d5ef0416093a27b6e1d4304dbebbbf2dd7ef35f4163a09ebf636f5bbab1cc8e7cd76976d04f617312d97c361e2e1c623eef195398f922f9d36857b97c597e1d44df3b4c311e23829aa3e4a351cf79de462f9db4f7ed6128131cf2f45b857a53f44f49cc35381d961f2dc0787468d585a4c03d100e56b047b7dede265121b12f78ba34fd2176b64916a7f86374815f9f68b451276e961f9d2a29fa9d66ef328e5bfc3ac51b60a4cb873e06d4f7ec7db97f8e5e9976ec4bf2a1539a318e9715f343a4d469f7f97d669e5f988ff249f7d8187ad)))))
(br 200
(br 169
(pk 9 24 0x15a6211993c46a1f79dfbce7b198bf129b715922780557961686c4989567e3d992ab0fdc406f96243ec91f918d2d5798c5c686349edc55fa8e2e26cde26fab385594e64972e8996157d27deec6324b36baa89c87eeace4a0bfd918b7c1f8cd8f14bf56544b7ccb29ef1e04e58242b961611ed8b5f4049b53c3fe70dc5ba2638732cceab157d4f9b0a1599471529ce48c58f1e36bcd7163d7e3f64c5f3c17f5e8b6fc32974b156da75f30ce3cc7e311623f484fbe8b5ec1b9eccc17b2e8866c95384f72bb92acaec4adabf1ce3f38f363be9ee074ca55853b146b38d7a5b0f3199cab2d9691712691a4cc478b2936194b655a8fa938bd82fc789611aaf8a8d2c9bd7133956c686870db3d4e219196d7d096ab339176df384da2cce32f63cd16661995cb1174439455f53ea7154ca8b96ca7330e72de7d53f5de12c798b0667bb381e4311fe70934a8a34b7244313c27919e77b4ca21f53484bbd8fda887e90cf9276afaa7751b8259fb2c87a597539561b7785fb)
(pk 9 28 0x1892c3a1b793ef57e81719e5d10cfd2121b81262994ea8b0c3be70ef37de84b6a27bce4b658bc26545cd5bbc25699d3d8c1d09f9693877bd1197a5ee5d120e8bae182a678f79aac2accc7c43a2acccc313f2c46210963feced06acab2c3f1dcccbfeac64b14df30cd0729c9e5948a13dec3711c382f05ff655986d24b9b165599c9ecf49c4726c05e612ea3e7b90b98693b6a2f3ad3b1ae24b22946fa594336913c3e1ba1c0e0b36d27b9701c2837514bbdc07197b32da66fec7864545e19d574f5782f8df8f78cfb691a596bf630a1223bcc17dea2e626645c9e4b8d32c3e860c4ab3493ce9274ca3f310f98687ea0a43879641f09f9625659912a9f6a3391894fc4cb7ac9597d94da2b413f3348eb44d21f8bc3e1143bb9218cc388d69233ef2c973485a6bda7e96503cdaeab6098491a46f304cfcb3658d2c4fa235a59f92259b474f679b496d454e6261f7c63ec4612b13f6e965b24961fb9a3114461f0bc17c72cc8be72a72d86c975acb512550b55e6028b2894725665425bed68fd7ec92372c57df5f6c93a7da8936236de7655091c2783cd231338ebefa83e14b88bcdd2cb469f765e64d80e4b45c8d5a630f0f0b))
(pk 9 23 0x49d9c0f75539c24b0996cb7c90ebdb900ece5f5e205d457f8c671b0e44fb92944e65c315f9992dd4942664891187cc6367b5db598cd68787dfe63ef254b92f5459c618fb2c446d56b43fcc05bdc074382a7ec81e05d2e7b1984aec33e4dbafa043987d087542b70ee32d94f670f9904867358962a12a188878e6b25b2be82b551705f6e31e7bb29f0f828aadd9c755604db99daa23c04475e8c75b12dbc3c675e9d10f67ea5fb1e9619b1d8c163abf3918b395354ceea3a6faefb53543623c861f28d6c74bdeaf6cdc0b0125bccdfd1726de733b1f760110c496e667696e15761f7557bce23d3c430bc961c5a8c0f01c360a1f5d88f7519a1c164b04a31a6742f1f54f19b1e5b5e98fa8752d8e0251dbac92bd883a2e4b5db5402f0def8f18d3d8c31b2ce49f98ce7495567e0ab90ab396cc98d1b6ddd426bb1cfb8c92c6721e758ceb7af36e5b51cc4ec909dc291946235b53e30090e46ab1da5b8bdbe0bc1b3f1184c646e2dc288b42123a17a50cc337502a7119bc4ca82171cc775618e4df1cc362a6d25786daafdac3a61d1fb)))
(br 185
(br 115
(br 60
(pk 9 28 0x113bed8f4ca2780e8725ba8f744750f5f4ff6d893693c3c725b3c87320397a2f3be14b47685e871f8d3becfeac8d02e3b2ef2688ef05198d21e696e0aa2932196cca53ccc080279f023363bfc75d6cbb749916a7a8cbe4aff1f8ccb3de13f8a2d211d2ce38171db559ec40be352753d967698687756765198e94f25ad312b0ef815ad56d2c9643ec73128f2b6b0f6b4c44f63a4cbeb2ffcda2d2b3593f4f67b55be359660aff2d43ccb2d1fdbb1fcc02014984ffcaff0d1c300ad8056653cb3786af49acb6884e8573308f7892744012b578eded13cba570d9e4f8f16e2815ca3a79e2217f83ec26db16af567fbd2178de4531358296e0fe5b7f63b7c2281746af4458701cc217a88e11f052181cd02fb702815fec3fc759f324d8e3b7d98af8561f37cefb88d93511d3116e4d08a25f72cd589e5db7f2efd65d9f96bab19026dac8c9accba2ab9c24a67a5a45b1368b7b26d19bbfcccb1b69e93916565f09e81932ee84a17d9d0c5e77997d8f6ff8e0bdf63f7be795)
(br 216
(pk 8 23 0x4389b243f4990f3f466c91667ed7fb82f19b58bf9e649d14f93098eaddf203dfa7b9acf71d3f23c133d927f78d065640193b276e7e9b538b78649fccbe60eef1f8ead2c9ee7e93e69465fa21ec9edab277ac8749e7cc3936682adc94933a23ff0873f46bf5a8d1737fa219648abbd8cc47684dfc3c5be40b80b8bc6d6b1bedc17e683ff72772de071a88bd5274fd3fc4cc9619d684ea15b49d114eca05c0709a4e6ac4f30cf6863340d128affd8339a00adf6c02dbee37f3f06569a9acec61b24a7c6a652ca83499fe2f354cee6924ec80e4ee0ab7c7)
(pk 9 34 0x198285ecd0072d9a324518b0af4333f09c18d63f2a0be4c53b132c632669a6b0d34ce7e9e6fb1dbb7443ac08c96e548cbf7bcb73cccd8385446f109fa4f935f1d660edf3fd8655c5fcd3a118e958b54e137f8263f1d93cdad626b3529c645684f7114f607dc2f2cd5e7580e232d26c4f2582e6b19b43254d5a78bbf77f987e18a7fb155df79acff43d1a5aeabd649595f260afda9e846fb11eff623d5eaba8c6773842f77bc315a229c57ece877fdabc26353681498e98bfec85ee69bf9989e4349b3d8cc4746a7e1d5f565fe7fc9af8b4d67694a7815a517c8deb2cd87c6f21a4f1af39ab055ee5804fc2f12b0cd203e39fef58034e595aa17b3ecf633e2815cb242994ff05c02f10ad653e21356793ecd598b49e6924dbe15b68fc931599a0724b7c61abec562119990691ec2dda7cdf22c0815c423da18037643e2a8b18073cfb27805b7dccf1aa8b58bb93199beeacbb3f0cfeca9fe05f72d5946a4cdabd0cd2657cccd219ef26eacfb2a3f055f002b660e5dc2b90d8cb3f730c51cd5a3500fac46279acec018f44db3d0763f1d65)))
(br 100
(br 119
(pk 8 17 0x869b99f9cd17efc4b7b0cbac12fafbeac66ad727414bdcb011c805ec14cc6d1090c14667282597197a63eadfc5a2d7b16af8e5470413b22fc3d8c02dfe4c9332c6619ccab44f0e2d7e6fe7512c6434105f3136b567a97afb3a431364b879653af982b2ced0f674b2bcc1404879a63bb0ec1096acdb3689ebf4143d9236829edc8db8c4f999efcc13d6d0716dbf8ebb61b3919dd3290d920baa2dbccb6c8484b026dbbb7)
(br 91
(pk 8 27 0x7f6ea7b550544d73e3a7fb7d70c26a3250e19f3c49f5c32b1d3d828168cbf707357b6f596e2bc936d843dedbfcc916358ea656de6ad1e8fc38b66a34864a12ea27808d63296c72ddb5ca9c13e0fe5ffafcffa3387c3053fde2050592a2314a6bcf29e36750d64f5e90cda6ad7d3aff46916a3057ace49ba8c7a0b27f1c949b815386d7c39620ab7591ac6c7e617fb35478c6dadc07bf2f916b2ff35b3c597e265bea8f1617acdb5949a4e45a22ca9314516dc6dbf33ebc12c7a8567b5783bdc3724f8596e120fe5e385fbf1cfdac86c66617ad6667af4d596f0b8fc861219e3b343e0b0a5b9e2a2bfc67fadcebf64f58c39e38da38b027ff9e5bbab183e6336dc0baf314be026d26ff65bdea0b1d261b829aa75fe36b2c39dbcf9e9a33ef24034f0f)
(pk 8 30 0x28d762dc361f4391526a21346bd84b727b737a82cebd5e790e74f6e499eff7d958eaa33daee5e9d65aa12c217b36b1d04b2b96b288ea0b1d4ebe390afd8574ec963c3c33753931439cd359173d44d2b23f4149b1c57cc22c37d576a32d8337c8ac96dcaa6e6d8ae9ecf12dc9644d7e1b5be1cc25b7cf86d8c45b593f7cceb4432165fe385479dbd3d8e679679a4e69518ca343775630bcbe2a9f82593a9954f2a56f7cce45653e4d5e66bea34477aded13c965eafc4fea4f4bfc62597f8dac25c704863367c2c022b76c70de2627fa9d16c66155fa33f2dd7e5ba6cb7b8b49d4ec6fc49e96e2661413597e8a70929a5467509a9cc8eea83f66a4e820b32c653f7e3bd43f89d1a66ea996f6cdc65f55b87b1)))
(pk 9 28 0xead1b58d7c25457d37f66af4d2098d153a3d9f42a78ff19adcb6f49e90d8d9e51909bf8b684a115636d44e6b5966a9ec49f092dc736c755a68389a5328fcd641df60b63a8926256e3344ea7acdf98ebc709bf95228e656a7756356798426a325bfc2bef591f8bf8cd6cd44ebf53eec827606f0454743db58a87bb712c75157afa5e9d05e7eff2bf1ad18a3fa62997147ebf22c94b42f0dfdac2998d76475898e62bb0b08f35af8fb0fc2d7e9f63893179d054634e2b197b7f0f31a34c76f9e29e8d43d96237148a934192ca8eafc2a65ed20b11f68d2a1615c6af28e7d094219db9db911e17aae61a4ed6af383985261b229a45641cb619a7f559e16817fc8a6953c83eab3d64d7df0837d25159d952701cc2abad396691483ac9a4d496315fbe4e5f62d3f3a411d0901c35b76a9aa55e915e32099ab61e1d0966bfc2cbd0ec15f2f40736fbf42df00bfb515e86d65a5263f65b1d1aef9f70f67bbc3499df5ed098bd33b7286fc96f39665f1d81)))
(pk 9 33 0x7b409f962a151f6492c673160f9dde97a3b25d143c2bf674b2944dbd41f690fc5e0dc097b1a33afabd03fbd5165bedf22f32d9d7d32c7f9e3b28d69c524676bd996b332db5e70bbc6e5b62db795a91b8f1971a3291adf1bc7e5e9dafaf398be4c32cfa9f23568d021bbac3a2e31690c59d331f6b266872b520ef685ec787cc4b2f7bd45c4f349eb597cc3d29b3d9653498623038532df61f43064cb3adfe6163538471736b380ebe92c53993532ef483ea52ef29fcc39d13e61ccbb20dc336720ec689c540f5ea1ca4b724df3b5ed8f1284f4d966c662351ae2a702e331a17e5a650cc1e4aff0e6d9dbe77a417f779650e2d1eb3c964a3223c4f0bfe427fb42792bce03bda769f15145c3f11b6af48de8d517c8d71e7cb489b7a5f26d2cbd479e5c3feccf1f064279efe69fcb37df202f0e6591bd3f6c945c3e69430df77ba929f86eb889ef95165a9daa75b10321ef2d47df6c08fddec61f9dacf1975a32537d64ec2ca533cfc463b0385b7)))))))
(br 123
(br 115
(br 152
(pk 4 10 0x1b7be74664501c4544219d64cae2a75ef)
(br 77
(pk 8 27 0x5320c0324bbcf2469c8a708a75f16bbd4e8aae51a33a8a6d59a40f7fc4e6a95a3d53d3e6d0b492cd5347a3f9a4baf21289c194a65a43252cbd53e1256e0c5b25870b68cca4382ebe990fe695f40f51155e48b00c4cc275bbfbe1a67f3acb4c783547457d0bf4e922285fc06ef517914e6bd469cf199c32ce3d1d73ea79b6bc351e56cd32d74d41888f3de26a36a8fa6dd10fa669c5b0bfc39c5bea7c22792d43a0fbe14e9d0e863cbaca68bbd17e20a8355d7d3ad0e2b31ef28f5286aefbc34396f4f817419d5257d1f44a916f1172c92123f90e4455832a3cbbe22bb34c83843871253418241f9214da66d30bbd4f33)
(pk 8 33 0x3577248db79be89b3a2be9d0e32bbea25dbce2b1ea66df565a6de532a00ffdb79246447544963b98699d3a6d78af116db59b57d4d3658b3a34e5bcaf2336ab294e7d42e24e3d4c56ba4fe7a1e3ade429ff92b6c259ebaaa5dbd9761ab3a63eec496989b75d39d73c563f17f813b9ed3835759e6177a7c575fc50fa0a77174e5943baae9f159dbc543c9b095214f5e8303be8ef1c34e078c628cad1458c7b7932db5db6944b328dd955cd7c5983a1a1d1fdeb51533d9e50f4ef0c236d1b554ea64d5c908b62aed5eb57343318e8867b5333)))
(br 121
(pk 9 33 0xd22905ea65913a858d24f2eecb3ad0c7fe5a98d5c1975e263cbbf51b9d76adb087bbffa7d57f0dd32817155b3afc8de7f21ce8747f8be084c533f88966cea3b8c3079ffb5118de1f51466ffa192eb62a06ead521a0bab15984eb1ccff9f348a99d9d223c6f3f8d4bea36337ded319d110e919da016b63f87726d7d413d94dd5386a7afd37d3e433fee97ded03250d06f3f843b2ebc4ce94c94041d872263d6c4bb5518674b928aa7d9217b6a7434af5984504d2da8598d2e1cc3e3cba455f2ea6cbf4a4fa9f51d71b1e20e3a71d4e91192754c9775bb876711b93edf95c3f9b62b0d038456941213966c9dd1398a975f5b781e788afc7819dac6da96cea1a3788c75247210e57068163d764ae4329634fd53dd59a1dd750f495d9a8a134adb3190cb546c2768c6693d80cae616d98cc804bb928ad533a8dd69c75a7130cf895d5fd6357a9e5f28f30a7c0676b6d6cdbefd1)
(br 109
(pk 8 29 0x3ab9b3574ed7a4f6f93d216618a6b99114f8f5f40c61c2e62895c8a2b07ae8680e831ce480f12ab8fe4af0e0cdcd92920d582e5732ee78f02f18b4fec9821920f254977094c9c1ca48b6d96d8ee74f14fc927a5a62afc3e2669868f44b73a204ce257a23fa9e614dd7c562553cc38c316c6628fea7808ad0fdedb02d445662a8e5c3269369163998a42777914e0edb0350e32f90dcf7924704a8a5cbe7b18b8db6a495c64748a1951d1779480c7f6da9eb619dc894cb724461993838e91575b7577921c1adf10f2b85e7b05808ac75064929ae80edb30835dea7196d4cc21f6f254eba616de454194c070dcb6c63ce3d054474f1111ccce3fbbd2fdf)
(br 103
(br 175
(pk 8 23 0x4a326597ee295eb33e4237ce7499a7116e45f4aba1668aeb0cf4eafef30c59b097eb7fccb22dcc53837fc6f55cce72cb5d3f98aa722b2dd4c1de918b30c1bfe3f8da0e3de53a4f773838e6bcff524bfa2e1c72763ff2c1a55c45d78997c195f2310ed2971d19714b476e43691d0e72b9f50c916b9afee88bdd5c68c6a8e6bd735f99e1cc293bf11abb42319ffc9bb908db4bbd397fde3b227aba7e957995e1977750d17eea8c72b5165729d5e9b98a5b34a6522cc2a7a8ce49688c2cb1848986a2ba3a5a4943837243b464ac3ba1d375d118dea25bdf)
(pk 8 23 0x12316231d035f34e4aa79ff063b035131e7f144edd06a95c8e3a5a550cc386a56d55122cbf7377cf930ddf5d032e9919b2ffc1dbaa719b2c3296533cae0f3659b90ec3cdafe5c3be07feefe292bc387b198ecaeda06aec10b3033da0aaea7225397f2b9e2ab9c91cff7c9cc185f4e8ec66433e21f1bbbf141514ba512f2b945297cce5bee7d40b0fee7247f4abbac462499b240c534fe64dd12d7afcffef8cfdea264ba8fe975d250d0b09ccf4e0865cda57f788ca720ff990373ae4aa41a304a9d066e19df97776a8876e8e5fedf95cff4ae3522a0c464906a89d6c9339da459bf7369))
(pk 8 25 0x1ff4f4ae9706699a0e1d698622496d8fa55c0d97d5df1543403693be226f41aeeab90f965990c762ffaf7d697e1a19a721dc82e6b7affea98f693bef903198e406573f9df17c06bbd48a132496e8c0bc90b6efaea9cc9b442bb5f924d32197c0f069d1fecf0234a9187b7984463780cce3aef18f238b8e58a723fe721d30c0bcae619721c46ae1bcfe30d754e3a2bef8470302ddf658e918b3c97c9901a5bfe8a6784a7fcbc3b2dfd3fa13a7779b7df1fc06a79923d2b08ee6f91df6588f3b59a493205d17450fa4553be47724bf3719e67ff094fb2b8457c320402c37be2b6ddfb256de4c92daf37c017919e9cb6973354daafe98495d0c45079a54f0183b93292bcdccc94916a9e0bbe0f32e17aee82f6924ed324aa3293480ccfb7d1)))))
(br 119
(br 175
(pk 8 28 0x822a96b6df734c30981ec7a35c8b4846ca64b64f1aa140c0bd58b2f5157ce1ef0e75a9d04aa5a450a21bf055322127873b7165ea96394fbd90e33733dd04c379cf6bf099ee4213e5c0e37319afd6b0727484d45cd7e4bf3bab2555d04f6032d578d57eed84441f1e49560894e75563d9f45b595b7ae6822ac3a45665792c8aaa53e6e678fa6d4fafc6574457343f51b486cf3d96c392cd7e8a0bd5686b22a7bacb8ab3d92cb6357c8d22b6f1ad688eb751884bf59e4332758b990de76de0d7151a82be9e6c44475bb3cc3ee258db1a5e88b312c0664f68ee3368be4f1cdfa08e5ad73ef0c84f55d93ed2ad6ebf5788c5bdf82f9ca73e8be1b2db9ba92b956a76d67)
(br 171
(pk 7 25 0x1e63cedc3995c7f018ba7aa1d4e171862dd399cba86ebf2557dd1d709cb60d5fa3995d698dd41e63a31931f9c8d755d06f786d16bcfafbed8ab81b7c036b12fe0642da8c6e7242cd9c46ab)
(br 179
(pk 8 27 0x5389e220607bce3ea6c222f8d5897ee06834e419f57e6d77f529f242f9c88ff72da53dc03399c8c58fac9669917eae193ad3afc26ef64a8c4f95cbf3be5764db806ce01472a7ee459ab4328325bbc970a238c22d16d9557e70710cc9050f3de9c6432f51d57dacb38c97110a25d2c97879681e6d5b0ccae63ef0376ac648a4f25c22054197f719756d8d545df6e368d5afa0e481a45533af9ee8efea033a97d8c4f0564bbee87d4533dccba875dd4eb9a7d5730a8c1aa7bab8b1f46ca941e5dd547a97f09b5faf2581a06994a78d0ca2553df56e2c8a60d019285359a7a831c56ae15e9c9fba5d2675f0cab9968bb65463af8af72d25ddabcbada55ea7af1aacbe8356957d4603afa324946aad0495c55b3e33ab9725ee6b779c8c2221fde1edf)
(br 187
(pk 9 37 0x36c8bb2d0e7b79c7e15747c6dd0b883cf0300d2d7e432ecf8aa642e99752147cb94d46bf3086c176c4e91b42ad1286fb96e4b2296b5894cf0321e3047dd3eb20d35b7cdb3500738d102a0b198ab287968cafd1a9b6614b3f83fbd94c06f5a892445465a3c7196f0e694399912d5d375fab64192ed432054a4920ee80d8ee633cc3ee4501a0836570bb17e3296cb411f56ece9e28abebdb30a8c948b5d3997110fed62a9a9b4b58d2bd383c4e482735fe799737029f8d5bbb65baa90d8fdcbb731979f2b907657600fb74e127dd694fb5f32ac41ed956ce1040dab2e258b01eafe8b849037c85e87c190f22798715f8ab11cf08a9f7b8fd246f39417ca9975b4bb3e8ab5a4dc46e616705297e936864195d9600c2201dbf94dcd5314c6ee139970b8960ae8cbf74508a4b3c0343c929bb3ce5e6837624cf8c2bb73a22ad73870ab06f6ac89140d9643678525c339e6155d2b9c8faa7a7d762cd56879b40b041124915ee039cd3a999f5eb9bccfebe2f865660b35f419284d646b4e5a01dd36bdaab1aee6af67a6eb700f18c775c836df1d61336a1ea6e3ff3ef)
(pk 7 18 0x6295f9285d2f461eb9883452de73ddbef300e9e8729cfe20ec9c646b183e8ae2f680eeac6a9f22b3596579fd7d6343a9d561db050f29d56abae6876717397154b3be29f7adb55cdf3e6a26d5be0dc880fef08aee494ece33aaedc3201e323)))))
(br 115
(br 171
(br 114
(pk 8 33 0x2bc21dd984cf4c55db313abfcc945ba31f5b36122b0eba769853818653580e5ad3c7337ce34b1d3d15e564f5b65ba795ef279c5c4ca048d0a6b4be7aa0cf20605cd65abebce57a498a57fad175279a276d00604af00e3966355f5771e57c7a629a6124da2e640acb7ccd2d8b4aecd2df1ab75f464f26d5d2a01af78e4626c7b2309bfc8652ea3557f7c8d01add4f43a15c5637be4a4b7a2e95c26ff2cdd6f805fca71e3506f6b737d0f922bec96f2553e30ace8062d9fe04daa7f31d14e6fc716ebcf205ef8f153e305b05ef9a4c30d0bfb6af966bcd6e493c91846a6865656e8751924da5a8573c8eb1bbe51d389856eac6af3add9f87edf67)
(br 105
(pk 6 25 0x7919c77ded6c046911bfd4607a7c2fece7b15594742f6ae38cf9e47bc50ad29c58b94d79e34673ca49be21bbf6e36c391abb41e3)
(br 186
(pk 8 30 0x37f5dd7d67e3db7906cecb29a19538936f5f51d5ba1c7689dc1bd4eaf27552f8b6910deccf5d1bd96eaa7349efbe36c09e9c924273b293badcda9c76a3dc5cefa71418b55bb2c8b251fa1f190edf1a4f646b7d740e08d9caa7901292da9ca88723d5d81eaa606fc78afa9bf8e1838163cf17cbfd96f5add8ddf3dd6f0fcac2b233ff3c03a5106cb470c7337fdddf87a7fff42ba32ccafe19b68730d2b94c758eba8b8e6efb1b581fe340a1c5f40869eb15f545ddf3ab5799d3ff4e43ede7a4830d039ffb50d5d38b363eed2b81ab79d4fe23d8e8b9b54c877686ba7c635db889efa53356c78a92426e8b7ff23f3)
(br 152
(pk 2 2 0x9fbaff)
(pk 9 37 0xcbb2ba36a7bd4c5150a984d3f30279df43486ddcf3eac00ade3cd37acb52953853647bddbcc24b309eff96e39fd69a1c09b4e28ea064daed65af1a6b781f69c34accb5facd230af5d81524f40153ed71c756e875f529d5ecd8c752493077e204e59bdcb47330c193d7f571438119251d119e26d15c7a013f982765b368f4aaa3251f465ee17f753ae170e115e9aab9696f36bdc3e853ed455ef8fc703cb334d7d31fccda2ddba1c3ec2e5bdd94eb74f408e8033deec7d20db409365796a9192de3a232ac7a57f5636984eb00d9292dfcf466e3de656ae8f3596f7b8ea3d314aa79baa3d52698fef189cb8a9cb8b85d7d01caf9f2cc4636b4eb29f21388cdaf70d5ba1c750c032efcc867b368a98a4274e2f8bbbb63cc5395635eef3c7db42ebb579b475775415e071daaa31d315750baef6c5aa272d906d336884e863216c1b09a82a81157c5aae5b8316a6b193dcad646a4329a78066d27ffc647f538b201ff098355c7d7acb5463a0118be62a3e93a5577acb4c7a38d3cdeeb79b4a72b177e70b89ec7a63d3c0d2314f138acdb5e1d7b553a1ed94d6701be71716de4119e74ea336a6d4ad9cb434f2ba6d419b68b1e74ffe39b3c2a3a2bb3df63)))))
(br 179
(br 152
(pk 7 23 0x3dcc55da170ca831ccaab2f6b250f0d5f59a79db7b4b8a08a95fe14af5f4186bdea209c90316f1ad2a574f96a8d9a837bb2564a81a95db4da90e8313ddffe07b247bd7a1e4b368aafa6c5bdd7ab31806865f1b61e31dda5896aac95b96807a0ebc9ea6cbeb1403194c6d22b743f0caef67)
(br 107
(pk 7 24 0x2ed4e13d4f8ecb03283286d5fe9d927fcbfb1c0c1159b564bfe3c12c71f117c4a7b8b1670f29c4f63b6f13867c4bb9124b2f8bceb7162c67a255edbd766ad8f695b29cc7115b512a2deefa9a77c5615bcdccb9a19b45b38394622f2dbdf285c0730cff2bc3506f95d9860657e31865358cb160d6d6343373219180603448888f0bcc37c88646495bdfa6d79cefdccdab4a8bda9b)
(br 221
(pk 7 29 0x2273e436bdab24a0db542e06c5d2b8faa6be4b27a25d179c54eb1a53422a406bfe535f0bf94d75653f5511f4975e4f4a4dfc0cb7862af89046be6ca95c1d6f7bf50f20c4f45c7c48d4311649b40720cc3535179d2af94d78a9d44adc835bc32e39d58fed07f52bbc966d222a525bd7ee63fdab2180e0a27801d4dab41d6e2a518d41bce196e8af52d277b6c7586ae6bbdf)
(br 87
(pk 9 31 0xa27aebc245b3ab1452e302e9f1666456553ab3d117bb26e8c6b34fb2570cb66b7b94d5a87c4fa067914da6274b1459bdc0577f71a7cc2747b1455f5964fa7bd10faa7733a3cd955eea29aca53c80af8db4634ab9fcd97163e7a3cf77fb6b734a5da25d878a29573533188909d2fe05d3ec909512eef2065145f8a1969946349e0498b8c6b7baedccd35bc59116db25454632ff0194eeaae69a595e5c5dd8bb9c506a9d79c26fe7b2d1092ce333d6a8d40369accbef562ce5fd746f2b566b6777cd962dab45cf28d1f1756d9b4bfae1b1bcea3309684ad8a79222ef3f55f51a79096302b9f441ac594c237d6593c522d992b509257ad8a2fa452e9c4abaa2bea34da54c9056591ad31bceab9a34f58d597753af16da66fe3e21a06fb29b295f1e8d5bcbcead40d2be9ca461b9c5c6ad1a495dc0717f14cc306a9d1ea34a448617f403ef1e5b2bdd2b8a06b2e9c5bf6567a03c6cbd4a6c51e441e9c2f291bd0f092c591c703479c7a0c220f30d0eeac237d2eff20384f3566381b7f0a4354c09ed3c71557c691bb508dd23)
(pk 8 17 0xf6bbe0195f1e884e46c78ab1a1d6155eb9a92e9cefa5d5b3269c53f7cb7b6634a63f3b1cff2ddd84d924315bada6843bf573521164a7a5cc9624f775846733da64efa9a20e220af6b6cfc0d2e2f6c731f84cb69754c7a35b6299dec546e39b49f5d8194e6bef8b613af21cafa7c63c94bddc51cee6778b33552cb1776c71ccc762b8a6d0bcfed7ae6eb04949b42f46abd4d36eef5)))))
(br 204
(pk 0 0 0x0)
(br 183
(br 152
(pk 5 18 0xcb4f98e1a267d7cf6bbbdc9fa2f5d3ffbc6f01c5ff965b34efb78d2ef249f8705)
(br 184
(pk 5 12 0xf9bb3bf3ec9118e6619c53bf3ef24a2cc76cfaf99a45aa3ddec9c326cbe6da3)
(br 229
(pk 9 30 0x2bde5d47f7a58f2eec365b3575e701c1d435f205ceb35818b369af82aed7d65aec69d5f7c5f26d96dbd9aef89eb9a58469a6becd7caec0d4ccd7b17ded9f3adb98e66a0e66bd8f214d35dd8f1da079d71c0c3f81d764fbbd923b5e4140db53be2f01cdfdf2019fc05dd61678e0b3eba25f9d968389b53bbca4c3ea7b07fbb9ec4f03c0b9da79107e8fcd5dc693e46e3c3caf1481df4bbb1edc08768078e61b6f63d75b55ba2e0a83afaf966b18f2f6463354db788c88be2cae2a78d0313dba5d5bce038073293e8a3bd4e83fad9246ec588d4f8176de5541c8a5af7a305ec7ea5d7b2cb27beb7a2068c72fbe40c4f00c8c25de7b8d18e1acd078cf5d358ec6f222361381d13bec7b700c0d76846c3093db3447244506dd8beefdcd9c74d3580fd6ba05c0703cc20d372c8b01c26b26118b1fbbe34e2b2c34eacb451ccc314c05e3688bb6e1276a4e8d06985d61fc5ccb23177036691f3)
(br 240
(pk 9 29 0x7510f0d8d5cdfe17aee279f2263463317d57329c1c53657c3cb2ef7fe38245e05ef9fc3bfa9ffda46bb46b3b76f00da782b1e27819bf8f89edfe948783c2781d1718f1aeabe81e2791af6dbd177918f1adab1e12be9ec142f36b3496dbc0731fabe5768bd187f2ecb313c34d6f90ffed1cc2f6de6181e7684a2fe60f5b1e9eef1aad35735c41a8b83881af95c4f6be85fd72d7401e317e977aee53d13b0e344ad61790e19de0b91bee01c96de67a2222cc1a683b1e56b716c905f118b02e325564b1e69835ed1bfd5fd664689235da0638b1abba8a5846e9b6c95398a0227c3cea07533ccf7db36ae194d0f3b495736480729daddec6a364928563a89376e0371c07a999b6e4617d2fe187761e5bc5bdf7b68849d6cb7a4147f1588d769362cc4e38b2eb517b447b51e6fa22c5c00f64abe930db794ded195165ba6f53bf6e26f34a3679f)
(pk 8 29 0x4ae25fe350f5dc34f64b5d97529667b6c5ac8975ed57baee350fa228c6ede63f56328f7c0c5153f33a91a1a37be5d611ab32c5ae6bb45c13d46a7b5d4a46829bfbbe8b81ec379de63792bfca4e8a03b2c2f986eaca7467c31c6e380e46cd5f4f8b29889fc09f8ea2baf3a2ecb114abe97429e92300c16e666f51291a1445dfdbc46e6a8a9ccbe29c5b788bbe5a6a3dafb3ef23e58f26d1a153e22dabcebbba8478ea36e67)))))
(br 169
(pk 7 21 0x10e8d02b38de2a01cd5d53ca424038f7c98fd40a4467ef6cda2e13d771fde91f11070a87157caee49e713cf69faa781e6caf48158f8f0291090ac391b749feaf92b1bf89eef992ea2b9f0b8228dcd3517d42e524b0a27b35de8d35e3)
(br 214
(pk 9 27 0x1ef1c51bdbab5d4384e4896c70a85c0a0322fbe75613c8d74da5d23f92f7855ef95e4fbe8469f03fe40ac7018d41c52729592debaa7ea658f6690711f4c9cf1a61949eeb5e64d3815d601f799eeab301e2fe7b04854a3f92413379ac4a4613d927c5b4d125d69f567732754c905e297e89e328d39605ea1f7cf8e279bc92ccb4030a543982a8c2d86ff993decf0b7934e46dd324de7791f7c09e183f2946b7f7facb2c2883cfd1283d4e0691815b2e30ebff1660357f7b2daa65ede3aee66d16654ea647557a9eef637ba1d96f3a7c4623cad73368a9fb38279db9af9047adfc773b4081ebaa794b6f038c2e1f7ab67b0c01c9cb0cea807ad102324957faf8b7ccbf828b6bf45f109f7d33d2c1efcf3e124b5f577594c7bcebbdcc7b79fa98fab3cf9a047c5c7dbc8b88e173346b1677730cd9b37b34c590e1be2cc285df213eb4d31f240d64a3428197ea9e542d9932ce624dd157b94e952bd10fcc627e392c550300fa806a4da67005f8b569d3e5a13368a5299d6cc7c9029532d8c25d592131196924cb6528d4574044b01fe8054ae602e548d5981a4651f5ef5f)
(pk 9 28 0x12ce03887f8eff66b0d07165153081ea7118fecd7caee0a8baf80434c76fecb5d19fce3576fcf3bf7d0a71d45eca2295f6788c1acb5dc6292f99c12067b3e22bc0c255345df338079f0b89e1242435459a20e28d97f8c9acd4b78bf3e045b673bfbe0481b1cd26bc928a9a77dd617c010dc70329a12947e638091893e3bbe6f09ff234945863fddc022fe3e581aa766aeecb42ecf2d7c9e2dbdaa670ad8f65f7ca77f57ca893e71e75dc0855d1ef1b3d17cb33c53e0a8f57311e49681724bdcda9f22c6426db250e6d6cb025dd50bf478c7beac0aaa0295ede2494d35b6c95961923469ed3e6ac55ef93c27a56c6cf13d3e5b4fd7f817ab24c2e11fc9966b2ff5374888c9ad96dbc469f1575cd046ef93c23c979d17169a25ecd9fd03e7dd4eae8cc9709e9e3ff54beda0fb47de7f85146f62790730705fc2b1a2eea22dbf36bc13f54db2ab23f9d72d923f6787)))))))
(br 111
(br 171
(pk 8 27 0x632fc171d1dfb84e9f715b62a7a6eedbfdc2a597243ed7969773191dec7b8ab2425e7c67bb731f7843df7937c9b6d4038e77ce98ea68306ac34cd8d14fa82fdc64c7921563abcd73e7b976553615a70f23706abca64dba89856ffef9fccf14f17ebe67baae3241bb53faab8146d7d3af183783579b7e655cd6ffef83b92260bddf32012df799e3483779ac26329246b1aee970cfdf0a53c0817dde43e202f3530154e9c46f7be33bc953f5389655d26b195c4ce3f390995a80936db29f503)
(br 175
(br 105
(pk 7 18 0x2a83b54a315147993da9efeadc8cc6ed6ac44c664f6bf3569e2fb83856348d1d69034eacee38576e1b2b1c34e47b871a90ca6a2890aa8e9c122bdf107af0362befa9c7efebfd64e47d3bf46ce3c31589676dbfce68d138fa1132f38d1e5f19f3cfff77142294d6af02068888ecd1f54e77ced1)
(pk 9 28 0x1df513b4925b53a8c03c65f6d8e8be656e2142ed5450543a34c674093b57f7cd9d5655b91b467695455ef9df2d91c5c4a69abd8cd55b519247405a4efcf856552a0905c75a7c3588d46ef8b7958538aefaa80b6c6b5f1502e7577e7c3b0b818d635b277ccd5c7592a9c64542b53abc9feab7de3de59d76f1d6b429cd496654f1c855b8668cd9bdb0aa1bdf21705c2aa58be772cf0db37de74d6dbbd68cda31181708d2456b21ab93542813beb77788db78e8fa02db5bc7cfb4463a4a09afb6f012aaddde72dbbf02cb67ffc65ffb384a76af96d2e158725c6c74244568f0843add34ad6f2fd2d46e297caa67013a97cce3bb2c3a54b4450db1e9be39388b7c398d14c581bb47ad852e18c834920351817112f99645ade5fb44274e1150ebf35bfd46556596c5ccea774dcf0bfd5c6a2725b2a97cf6024b46b6f1904b3996b4922a163916c3adc13b621d6d09d3f4457a7ce76a88d367fdc8b8adc52f9142a6fee0b09b6ceb7f88a062a82ea22ad91a96924b8ba9167c53c267eb886d9eb71525a7ffa055b9a4e836ce249931918cfde091bd3725a1710b3c8aef09937bf0adaace53544552363057a6990af17bf73))
(pk 9 27 0x1365a56638afb546365c6877ada5df20d9b6e3ce1bdb8ca15a9541c64dbb1bd7fe4b1ee729b6377eeca7698cd0b1244be25098d57875c3d9c6f88f1413136136e8790665fee297efa539693625b156ec7d4af2357c8c5b9078da4b232845aca6419521a35cf5df11df93735bdfa8d4aa430dcd3122556aaf590ad397cf7ff17cc862cbfa6e25465b53a0cb8bd51a8c8c51953a3d5f17fd6ef0c5f14335fd457194f9229c544abd3eef14e54efd5cac2a5f56ab225d18157759ff17f249b02a8c2f26fdc348925a9c4c5f538a998d162d9217e35d4a662ab5a251bdc65df4fac99e8975ea2274896bec9a712f8a4bb4cfa059ab96fa8909bdd4632ef515397d5e21714ab95c609c926fda3357e7655dc8a67a787ed29a6e05c4936c95128997f84d4ee4c60d053584c2bef9199c5128d1992ff5934a0c369c7256a4da51fe1bdf056c90d2312af94e216719b1bcf461a0c44c815eec7962c260b2d8aaa7bb26ebe833555a99c0e3ed12aef1f5878181b25975909718280d6513bd64d8a8552cfcb39231caed96ffe31cacf836b5de77929931a5cd544c6697b7be3d7ee9f595f2dd9c4773)))
(br 85
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(br 171
(br 105
(pk 7 22 0xfcab3c6a392135bbc74b7ba679fd06469a45606da82f1ff1c3f0d16502d174ae17f2cabb954b6d30eef8188e3a128379df25aef30c2f01c9287234f61acd1fd2b94faf29ace63439ed1726d3e1b954070534c06df01)
(br 124
(pk 4 9 0x3c88d75d434030038d0df3ff35968deb7)
(br 114
(pk 6 16 0x3a86701cae53f51a52b8680378ed49487ba7b4ae301637f9a54e530d45db63f39253580f8e2ce35bbfc36a78ab6d464a0203a1dbe1f31a07e62b)
(pk 9 35 0x14672da7b24a359e53efde667a5719b1a490696533a9d775d2357e6063dcdf638ebfa61368fd1398aa73396d4615e6438ccf0e71aaeb2056b0e71aab4a5c95e8c05cae6b2d4cf39827cd66183a57c6ab909d4e7b010d94c4af8c1a4f20d21eee3012e2aa4b2ba9e8ca634cbf8586b8d6f98fcca86788e72976912fd359e6fafc07464690e31cd3ef3ff043c5d1bee33caed2c78346b97f35602532371cc67f37de626124371ff1895f197e2e9ff3398dbf8653185954375f58e7b01f3d572b526c28937109719248e439cdb794d3fd451ba8f6f25526c965731e787c40ae8e94c63ebe69f153dce6a788568871fcabcf6c02446c7caec77cd85aeece0df3c67bf49443afd2555cb2b1c2cc203215d35990b32a678557fad9ab01d7d047f316a0675ba01b9f71180694ff629d416c81f8c5939c62b570a9f8567cc655330635b1e039ab0a1bbe2deb668ea8cba3d91e8d95ccf8cf30e2126ef5315328f880805bf251f133e36d26ca61ca570ad21e64975254afee6bbb7ea7c546b19da6ee5fa34328a92b8a9686535ddc05e4f3399be32f3b6edc3395383a9c65d4a7cf5b98d6836d7b5))))
(br 64
(pk 7 18 0xa7bbc2aa2b2f75984d46ea631ee256609b7166ed578b306e39efd42b7700d95195fdac7015ddb6b27bdcd5e3a22a2ea2bcb166ef7b9cadc26a37fba9de463b9eeff6748ad38b9b2ecf7ca22aee4b604ea36dfb88c06efcf92b9cbbd4edb5153c7f2480a7cf65ff35)
(pk 9 26 0x1b977f473467b9599365d4f79f77bbe4ae46357fe7ac9939950272ef55d3e150353cb9af9b4d2b0d9df7f436dba30b3bcd8996eef22ff8569777db65f55dfe6a4ae7277f7d45577fade0acaea34e6d907bd9ea75df242a0a77f7dfeb45163b6d38b2c0d7692fed06ce847223165bb4d36e9fdc328d5bbfc452b8fa497c918dcd52cc7daf3541649118d4e47ea3538f0fffbd65ef8c592fe8f186a645a731592b8cd5db653f253e77d0fb785a9514f2a53c0aa80695d735f31adc466387ff25709b269c1d32eef2b8feb98294e55576d8fd3e1661bdf16e48efc69c1d8677c46a7779c1c241664a7221da07446e2a856a78cc6a7ddf64e7846a302715aca7d2e0dd177d92a681a05c62df2a21b67b259625e1d44a6cf81b13a7f7e9a150744662d7e18b2ab3510d8ffa34fba8286f2c2a04a3328ac327f0cd3c03b663b24f818fc1d158732e573b58e224fb092bce2a2439f86fdc61779b4e1150da8ac816c60b2bb6e9c31d1a880bacae77ffa9d6f17f8cffef1cc7e9f015b9a87f920b78c95456bbd3c0d5e3fb3d4e026d4b836556fdf5b))))))))))))))),
(br 115
(br 98
(br 180
(br 165
(pk 7 23 0x1320d8936c79d4489de3420e0f26eec9c1fbf89472b1894ed56e4997b9409cba1dc2926944efe18ea491287a8a098266adaadd38bc30271d68a5de51d784979dc1ac4e4ed7f2930d0e2b2774e24db9436fc409d748a3fb880b1af09256e8726c948a7387e22a90271abfcd6131f24ea3b6a618e70271d11c950e45fb)
(br 161
(pk 7 21 0x14722807aa277e21b1d251ceba5346a61c3277099ac478479470e6a4363528e668b96e4395bc25981e835d1a952181109fa9ed293a0b6a5e703d2f368eaea9e552975e139c0e1d45854024952a389eb084a06271ce45ae93412117026607bc2f363c865474c2471cee61291ce073acbc2727)
(pk 9 29 0x25f6e493a011ecccbed70d82c7a7470bd7124ce2213d39796e8651c66744591ec4458906ec6736535e71343ee773d8fd18b4c1fae776725e3a4a472ed7847c796e7602a4e8bae212055e4ee1ddb52289a216b9a623ca4764ac790c74938e5d02fa3ad639a61f0925151d90c75e743b1e53260fd276bb12596652f3914144d45c4705b1e2cd9c93f69290c7651ce84f50e77039fbf122d7623a49936e698d44189c9af4b734d0e2b7a477978495b81c750e13da9ae8a0b2dc924d16e04937b13416a45d492187e8937a26bd20bf6854c4731f3d3ca313b25e87b89ceebd059ef1e5d125140705b1d7be722e35157b4e7054480b94dac71f97d8f4a228531e4e3d2f8b5aff66823c8bf39784de771ee4e63fc1c165d238437a30851d004841659bf10515b25754f2a248a93d109a64326d8f2748ebce015aaf7e2ff0d8d54f72a90a9ce09498f65d2073fa9ddf886dca8f4739160a3f4a31011fb947392bfd26da1340327710089abd5786dfe5eb0a342b771cce2b8c3afe098427ff10f5c7669b0892d6bb0e6a4f4a2d8f2e9d0ee2bce61b7e2f4bd373b8f8bb3992c3e012b2a295c47e9402bbea258a9cfe1)))
(br 200
(pk 9 33 0x17afb3985e39cf615f38739387eaf36baf4dcee73612fffd8a9485e56a1fa39cc47da170903e362b80d0f4ed0ef5fd7403213302f39b033a146179998ae9cd9cc9a15ae6b005e6079782f00406a4e6cd7f616450f809aba73939467e51b39277535331dbd37d86aa339dc0f1ded14a2b74823dd4fd3edac2c351f029d05ed730f280ab7bed29ca0223c4d73386c71530c457f6173b8d1e87a4be900cf339aee1fa4daeb9dce7bae9fa2de4a2f1ba25d84af4e6de11cefb4e26772b1dd57486da8ed0aef4cb79467edd21f6b82515dba4c30b35a5effb71287d39a1ebc30589abb6e95e6cff5d61962c1b1dcbb0ae0099c0615cf4365f5d62394e6f4dda7dcbcf3453cc7c6b4712a5e51f37565f1cee57a61f0ecb44d416c7784eb6bb748c322c0c61f3d00fb535bfc4c7c5c6c184bc26f09993bcafe45bd3251178ee77228e71f87d6e0300f7482c4d8703e335172b9e84f6ad73594bc373bbaa5e431a689a0b5d49)
(br 210
(pk 9 33 0x115c8ae19b1131cefc4361cf9ebad10ce8e6b5dd06358bc167e2a48301cfc3f03784bbfb145694a8e3f0bc4d61977cee0c27518b50605d8f153ae4c2f15cbc5e81cbd037dbc2ea39df8987fe19a8fa622b9cd263f73b915e17a6ff0bc7c25f15c6770bc9d267af0ae9cc0de5f2626bf17a63161b74915b328f5fc16030fb9dc73c3875a5ed715915ff3a50f4360324c730bcc205766d159984bce79d251f3d15c3d28c6c9d219b15a3cc36ccfdf8a386fe8664d2282c00f0f44d7564f51c30dbfce6a405bacd1e1f07ea8d1aea621f22bfad1efb0eebb30dfd43d785e9a21d6668b00733e51d7cee199ce1428f26870dbec0ed982c7394bd2fc5e98d1efe9162687c266b73bce2c3980e4986607ba2d5d269b3125230f9dc01c9c190626a2c97c388bf4c5a39bced7f63bc2037da5e41eb850e7f886aeb0b58b1c4d25faece6bfa4d7aff4182bd343a8e01b38f83367bca4bdf6561ce9324c072963ecc0bf098e479e1ea7860cbbf649907d4d7fc721bc25d870771f6cc0fdb0ae1b575a8c73850075a52d7f5d22d0f5e9a2169485a39e905b9dc7c398d43e75ff86ad63664582e8829d60fda328e8e51039300739c39467f850e606e2e3887a1b2285215c3744fd6f)
(br 220
(pk 7 25 0x2f7d9ad10067ec72524ae27a47ce69c584d389712481d75777a653439a9024363cf6bcda71715d7ea15d444dfd97d1fa493b5e99cd99934f4ecc0f81eb8c36b09207ff1b3335d8318622c7cd6b88492bed8e8a1ccda9985e75bd2f4dff2f)
(br 165
(pk 8 24 0x517da5e3abb804ff05ceca769fe2f08eed30c1705eeca0dede736661f21ce94639c1afd12d12fafb41f860bc3f65e3ac37770a02f4bceb784a6a0c7739a77099ac0277685e6183b9aa0d7ea5e9fa057fbb9fe87598734a5faf0d2f4ee7f8eafd1fa2cc944cff0bd711da1dd5ca75b9e8ae3cd61f8d68917261da8718b1cebd468530c267361f6d57506f30fe5ed735adc746a8a1d94fca473addd7660549)
(pk 9 31 0x83d9986fb3328e024afb31a3ecc7eaea1eb9dd5e59bfa518dbf128eeb2fd736522b7d9299851b4e71cda8e2b5dc2f1a69ac9dca695e3f426925d978923ffe452ec9a6bd128e07ea3ffa389a09a522efd5109754be4c5188e49f09ac9dca68ccc26205a39cdbed261619bd293b70073ad265bc139b5ae4b47a758573b984d61318e7e63c989e1783f766f09276e05fb258eb4c05632f00a918473598a547f6bf124d28eca167e23e6cce7ff02fa91645511362b88322b8c68ef0827308e75dc3e199d248505ea30b17704f26b76cc499343e26455143861346bfb0286e16d18038ebe9a4b336ae95d294b7ae98a3506619662da33695359cc1a71a145a98a269666df339dd0af4f21cc44df88a46c1ba0cd40bcd32a3527aa78fcaccc3f15c3f0e6663b7a6e50d82c3f689460388e6b5d94add0e8afe102a887e98a29f6e774e26189ae6c5f6b8ac7339c17bfd76bd3d8aa5e6189a93290fdd7f073dd0bca576430f82cbb261fc571dbc2fb783b5fd8e23d1c77))))))
(br 92
(br 107
(pk 7 26 0x19eae73d31fcbdd34b9d737b4c2243f60e30eba4d765ce93b347c5dad23089159d261ba68d6f361891436b9c6646716786fecdc1fa3db2f3ff0d37034388c1633315d714c549b1d739b4bb2ace925ec228fe1aea1d270586d8eb9d9d2ea12610fd784f0e6f73398fe9faea6ece9519897dd361e89a2e763ad04e21cfcd5038486c4969bd30fde9bd66611f851c30fdff)
(br 90
(pk 6 27 0x457e8e0b7ca1cfd738cd76f4c0b85f038fd0188f24d6b9badeb0ffc228e9223fb1d67398fafe1f310274bc9781)
(br 109
(pk 8 31 0x1e74bc5da3d2e979b1ea785e26bab7ac46b9c11a7be9db88e020a5f6eaf40bccf1c3a432f8fd5a0a7c25a87a353dae986430bc0ebf92f9396e129abcc03eb330cf7c4332d5d58ebc2199ce5f17c2c5713d054925e09b1315ccd42f3af4923a23050fd9313d5b8580c1e9cd1d2699b74b6af4df22300cdc86f3b6f43bda05725038a7e48a27b1e915e9edf11ceba31d49186b0f58f798e9e15f3d37842c0138147aa41631e4a733697d762b9478e77c934890e0630bfa921f224b3253480e87a2d5be2ba8ae4d88be1226d5190c06f5afd30730c7346850d6667b13486035d7a60b118d64e3d204f3a3d4a5f12f8443f68be7384494da46059d0db6f2f5192f9380ee7fb0a573adfec3714ef88053d1493d7d968faba66a31665a23d7fc9)
(pk 8 27 0x5a63c369786abb714e711a5ae6335256e3a9792aeef4cb68e7a639dfd13407739e9c9c0b1cef4c9e8086cb428f39de98738187e1d85508e7f0809de9919fd1fa35223e52dce089ce8af2f14c9eb835eba5e0a45a8e73a2bb6bec118aeba3b34c02374be5267ea472f150f5488ce67369308dd6036a913070530aea4a4e24ddde98fa25ad6b8763f4249ce716b9c30874277524303f8645aea30ee51e4e24ce2c11491d033ecfa28edc3f5fdb9e5f9235c930378639cfd74b47363ae7578072f2951f5fc3b4576aae87e94762af519267473a9ef58a7ce5a598b71c1262b86ea3e4a354f31d6beceb978bb4bf25b409be8273c4d6f333))))
(br 88
(br 105
(pk 9 26 0x5a3b11a2d377d913b38087da19711fa3545c08fa7367dd1c26f4c16ea457be8e886b483e5634a4bcc339b0bc945122bc9d6e665dd1df6730ce0cd9fc9765fbcd9271322b858350fd5bbd3134e6c074dccc16c6f95e6c84ba4a5b261290ce2f9dc03059f25aa8eb894966731cb5d7f16f0f411b3adff0e63321cbd38b6bf82d472f407760497a1d4442cf451c3f5d4860b5b8e9ce275e6c0139f28138aed7f04e8e4a619335615c03f620c03c9b55f63a7330a1c8b5d3ac96e7116b401347866062aa7884964bf5fd13892eb127ecd413356716d7f619aa174fe207fc07a1df60ce2bbec291406050b1d3e6dde988c736458ed5e8574909977ca05019738fd7db95e9d10926689c7d7a6875bb5fc75f6a3cbcd349782f7f578b7a6a20b498059ea2722c75f601612db9c39f288f5e6d3730d0afcf4fb51cb457ab31c938aeba237d82cb57cd7fd73f)
(br 161
(pk 4 12 0x31d1fab0274bcbee7a1b018d404b476af)
(br 107
(pk 7 28 0x7fbd363add13b5f9dc5a88cb75eb9de2bae70904df86e9ff9ab74571d155ce3b115ede5e51d15c93a4ee88c76138e66150ede673605a649a5e17ba89e691d7a6c75b9cdae6d7a26cc2d97813817ac6a66457fc5f23a1f2773684ffc4d24826dc97dce87ab9915cec3bd71197573ae6d75bbc23a1b7a7447e9e61208fff1f5fcf4cf4c2fff0b28ebb6bae7ca013a275fadb315d73103)
(pk 9 35 0x16ea201867a46037a6496687da6135beb806745abce9bae2cc53faff0502a7a1af417999f8d7431984facd763ebc62da49f5005d7493f1dbc37a601bac666d1f4075ce8d39c1fa218070da65bc09f5c67ca1ce930596f24c4d7d24cd5e9b9dcc3418e694c66381aea4e7368d755ea1cda6bd1199739ce0a39bd39781d9d613d71aaec0ce771b5793d0dc95feb9c3f4da4be4de645a347e338ae24cf0ce7b277388e0e66149b5d88bc62ed79d2f5e6cbe5cf38b67487515c46b76e930d38bfe8e7073623e8e71d7acb6061ce3b58886e6c735d15c05e661af36f3af4bf7611e09cf36d3f2a24c86731e61fa66f3dce5bd76c7bab00af15c5beebab674c9d2f6b9cd97c8af73086bcd7c7751d84c333af4c3fe57f88c73ad19a612de0589ebbce3a178a9af73bfc0719abcb7c21d80cf080c046a399f83f6e94415768d1f49239cbc3be5176bce77f873ad198ab1f5fc63988c3f34bf186c7747))))
(br 90
(br 84
(pk 7 22 0x3151c0513babc2121426f93088c236e009c170a065dee7672dd28eb520fd3adec57851d30d1c330bf134d6ec60b01a4ef90bca7666a9ce0fd316bf9e139d15cce1f3f175928456b66131d7cefae355d792fb)
(br 64
(pk 7 28 0x19885ff088d738e82c9eae66d24c171cf6899cee3f56ebb947978b5e7affecaead55dccf4423553d7d28f09a386b86f5be5f88039ff3ba5f15cf653d6153711e5b53df206feb38c4e708f4a5253ce778aebb22bbe40ce771fa51f5fc8aea447925d51d6e4ac945750937491ce6bdccbb819acf4d885e109d6c9c67b9c04e4697ce25b8d6167b0fd1ceba638c736f34bd75ed1a81396ae66dfb)
(pk 9 38 0x1376aaeef48023f5c55e6e5ed9b26e03b3b1e5af5af46a73643750fd74d2deb71d1a3f5435bb0fac494b542f5bfa789849bb1c2475fd7acb4c2ceb88f6c94ee0923f9227cee51db3f4c671aebf833d1aa15deb01d75ba4fc9e87c46129796b38fa1fa60e7882707c1335f080673827f60d7244577dcdc95ba59a61e775e6de95c5277a6c7bd639cb5ac639f84de98ced52f9ee2764e3097804d5e6bb4692f8a0b2f89b198a85eb2d7c8171ce87a232919c13a386a3c0387c468e193b8171ce97915fc94159e2db430d0e938840469a357dbd6617a6a785e4ee6d114bf9dc265a04e098f8e711fe22e18143e0fd1d9c467e0cc260380deb04e8575c357bda614dd270ff851c37e23e87e814428f425388d1e08542c7c3d34e9e04e3a6100fac01c75a4ee3e87c960fb6627cee127240ba9e4b7ac04670fc2ad5cf2f06acf45bf8bd8d989a512fc96d04cb8604ec953c963ebc27fafe01521eb6728eb57605a79f8487e8fa4ac409f3ba4ffd03e4ad9ae2ba61757923fb15c0a4ef37ac46fc4daf0b1ed639cd53104dd59c3f5afe5239f184a0700f3bfd9cc3501bd68749a4e8ae218925f8aeb9cb51763c90ff66523e4071d309f9ce010a237a61af8413091ce23057a6c9d7fd7)))
(br 84
(pk 8 30 0x3cc7ebb09ba89a3a279a404a3aedb40344c7f0b382cf12583fb9d778cc6b32ed928b18ece13785eb0125b1b4caf33a8e4b2cc04d350b257c8afcee34d8cb9ebde163d15d29458c36dce66bb51ceb2525b9dc26c46980a8576f596fd8c6be1f6e725a271a969ce39dcb702bb92c7b8d62c7a8ef38faf0b1df663d7966c92ed6b5fd48b77858f63a90999295e6d7f1d7acce579ce259fbecf10328e8aec73684dca3e82c3f5e17dbcf730e96e618e87d42784e70bc2ceb457135eb73b9afe1fbb3173669f8507ec2f5877afe73bbc43ea92e74a39e90db9ca7461b344c0aeb288276481969cee1497c4738b30f85afe218475ce5ff09e10b5b98847e773f00ec711d69739ce3d809c2b9dcbec927725032e7268062ff840339c61250b12c570e7b763c4d31d48079df3c5806f08991d7)
(pk 9 30 0x6ae389e75d4c7fb357d625bdae84f40be13f1ce0375a5e52446a13a7946a2691ed99ca3511b9c75ade051cec1c0a1ce9ecdc4dfd626a88d5b31309a05ffa2e7e5210147ea5e1ab9b7550a3d45d15c08759aebfeb97308fc724e2b973019162601a939484933551cc531dcbf602be17679ee68aee774bc8b66a21103307288980485affae6198a3ae3fd8d7f139421f0baa1db31358e0297a8a4cd7511fad7f51c8b2da2b8cdf6f5d7915c8af7322bc998a51af51ce5fb394ccfe816d0e778515d45b3050e7e56bfad0da5b91fd8b62b80c5bcf44b351474b2fa272d6305af38bae2d066878e6d0dcc7c63f402afd7fc90ccbbd7115da6bb44e9c5ae719e497dba628f0bac088aea26ab45be19eb3589afe82a8a6f7300a2ba5e62ae6f08e77ac665be7a36fd950047ea34eb358e89ead5da8bc239d8f7d8b549e2b98a805b4e60b9e4f9e8de0b229861f351153d9a1a888cd475a9b973af8b7d309b1b1))))))
(br 118
(br 155
(br 111
(pk 8 20 0x394e280ffaec95b3607a971cc18db82d263aa6517d8576e76d7249af92e535fc29612b1b9cd7648eb622b5d9281ea5c660f1f6b7033fecb2573d3c4ba8b1a2e7726de721bedcafc46a07a330259b66d8ef0a9ed75a66d3c95f22397d2eb8b1e448a594911e357270b604925f6da5dcad26cd95844a6c94b0b4ad712fbf16ba4ee521dce05f845321bc3f65441a485fb2e50aad6b9121967fdf67cecd44e7)
(pk 9 29 0x590c24b3fcbe92e2eb9b416b9d6e031684dca9b88e023998a4b7fdd96ff2459143b94b4a659b74dc8ae90d2708f858efc404161797c39c3ae72a248b4afcc0456ae72b01ac8e72a4972abfec24fcae8eafa1fa9394c0763adc5ffb4bd67245b9256d1c22155a6d79845d36a9f675476383d0e71ef24cc0e7f95f1990eb7660196b248625ba74446bab256eb40649930236e22de696111699924f63ad987c4c93116cc926151a7b1e3aca9d57c73d97cb6daa7ccb869baeff25e94458cceb2cbaa1e5e49f6c5b2eff25d2964e73fc975c39bb54c024596a7a2dc4e6e590f85919cbc8be5d62da251e60ed9b54ff9b8e64951f9dc5f155c36d34cf5e1b54048b592d1f295d792c404d81adc1e989edcac7d701249848ae76cd44e9a8e4bcc5e739dc9239ba90c2f438171f63b66a36456330cf2526fb3b))
(br 151
(pk 8 31 0x3b9c1f0079f2e2153c7d3b6331b69c54f4199da0c97459d64f57604f7e7a7ae5307ee725c4cc229a52fb11885bc278447918d45bb12a2d01ae7ff2e7fb0e7ca4431f4bed8f5fa5f1ab74b6abb8de62adc070f924c32182e89cbb3124970192aec4d9508f233dae97cf0f52fe8e11e9e85692ff24ff62dcf36856c404add744efb07d2ef945db911f645d58601ecc61d1b989c544d79781d9)
(pk 9 34 0x3c2c908a59887476dd7381eea5363a5e736399eb37a0925aa1f22d983e20fcfd8185e67f84b6048e88ec721bfd06331bc0f7c27b5b924c43e46a208acf84c5d64e78401f85d488cdf215c90b00e877e2db03d15a5d7d05bd37adb311a3496a2c682c3173ad933d6fb6373d2cc63656efc4b6f4c9e96e3d4862677433130ff3557e4afcf4c8de672b697c32569d7282392a75423b74b8ac0f5eb3245a973d307a9b8ac4652451d22d982cbec422b701df2ead9a4ff63256a4ac8e53afdc15b97c0c03f0d1c5f288cdbf6aa5ded309984f2a6e62a78ad5ec95e8af33114987d7a04ef3a0a5e5f531180cc575011fab997e1118847042b0c5979d4e9cd88c1e81b661149a387634bfbd00f2a88061f51f08069363d2f93831a39143b664972bc2b9c4c3c32e079a96c70eba610a1897b6316d0ed08e0df9cab53701248ad2f2daec24e6ee66101ea8ae7ae2e77865f192f317dd9354f9eaf398573887034980644e80e0eaf40f39b0fb19aa248ae7978078e1dd988c74e882275b35ceeab76388ce990c2639f847e836cb85ab7bf74cd27363a6a4a65b81b130966e56d8c4fab2fb784cc625fc93b)))
(br 136
(br 145
(br 155
(pk 8 28 0x84198677a85c845b2f2a8ba34967366b9d8446aced7a2682a89d1ec97fe28b6b3836d21d8849e44fd43b096be39afe107c8a977c80e0aff16fc2a26913546a64bc426d11d2e311529910c4cf258e3b0fbc286299feb4be95d992f4dc2c419df28d73b7f8e65ef11244d82f5cc486c74bd457c434188e6d0207a11d9c2be46ac7c2d93eccb30cc4d2e7253228575c75d56e5bc38c52c8721edcf653122de528e38f6ea9394d8e8d226cc3ebe1d25f85d3)
(pk 9 37 0x3cffd8ee51f4b659a8b3adce4424bbcc49e88ffa30a61be44492877504db8160a34838d8e36d1a6e83b3634e2c4780e722a5bc2622cdf4c4d0ac9983a5ece6cd28c7017fd693d44ea260e13672510f84f33f18a9946c766adca64a2a21c919d6794cc0cc286d92bf56ee57c84c4dd98a81688b48ba92ce945ca5a5378592ea22ff25d786ab11d3301430299f5cf635c8df80c6a81897829149a088f1f58ceaf4ed35d25ed25c08143be383a06e6c2327007aee557b1a5cb4cebdc780e268d70349a4e24e0603b1cbd0c432133447d100e5351a4ea23990fc21aadc499749d9a8260e9786dd47c1d93d99d8479e122134bc239a5a021d4313493b35e10ee5a26d1075e111e9b10b34878e7847c958ce9bfd7cd72e8fa354505f226adc865f018265e930b))
(br 155
(br 109
(pk 8 31 0x4430283e86875d1d2f9d5aca22e9970e3d6260e628027f765dad9e223801e96c099b197802a687aa7a902c475cda04222871d6bade6d2f96c9275813b16728ff11887396d6f018b6a45dd3cb302268073c5a5e08adebbfa2dfc45bc1e9b5eb01ea530b6cd71a687d8eb7059268d38b18a5d916f0048bc3714bee7a83255b30716f6c5b398052cda78b5422cf9a2d3a6b2e46674c8f30773d34c335bb66497cc4eb8b050594780d2f2c91deb314422da9747ba68c27efc449c7363b67892daa729bc2b8b2b65bf614816d99d743e5f25419478d34c1cf14dcd76d1cce99cf290ae5d214f23654bf13697c52e4d7314a9b9774697803462139806862dd2adc9)
(pk 9 36 0x64a88cc8f6f4a49b7e261134955e398a6e4620f58e050ae51133c4bed564813589ab42e3f3151757b1ea7bedeca4b65f2128eb3189dad16acb698e1f755b8ecb69b98aface6493c74da46297818ce162d1df845a1ab5a032fb139c51b384d76732e0a76e495db100c1da775a3cb783562598db6c025bc1edb96fb35149c3bf0897f08596f765b889fa909a94b729dea8c62b7b231132dcb5b5fe39e811bc757ae284d443e6d254ddaa3551892b7244bdc82a8a1c923f3c4dafb785fe3b8d4b0b6caedeb30a5ce400b952966d3384c76789d3e502804c7d4fc22c89cbce415fe8705917838448ea31ec9a05b0c11ea6c4f0908075d51af71c117bf900e0bd4315da5b1cb6db4bbfd7ea0cc1cb26a9c49dd3751be50bae2922f4ed0bbe496ff6380eb8a4e0abb6d045488e85c071d97cc7ea0aa3c914b497af90f82b1d0d44cd3368829464e00a254a2910882ff876857971867522ff39b43898442f25e50316ffe23ca69389bb33e50e8349d756431b79790cd99d01c098ff845e9108f8428060b440ad225f2b1dd3d7))
(br 166
(pk 5 24 0x3bd70f80e9799ea4dab296bd135e930d8e2ab77521a4c6674ca1625a6763)
(pk 9 40 0x14979ab9e23813b95fe45b30bc1b72875925014b6debf03d7467814ec0f5ea1d8f22490bc068473265bba633edce90c66508e7ea2a438f9b736195fe4f57d03c9b1f16ded5014ca41c0f799cb6fb75f8b6e80e83476b82fa59ce0612e8fed2204925ae05dfe0614a66b80ca844736d7155d497a603a1c4d295be3c05c074ba8e86049ce52b6026dc064684f935c2d1872f939f662d01ba62dc60e9dba0d1d9c031fbd302727a1359011356e5bad0f80e01856cfa96ed73d374d8c0651da4c6f4dcd85eba2a2dc7ec97a4902709b348a1b2f8d4cec6a35d3f4102e530a851d3d989a039d3a9d33385ea380696f4d1aa3632d0f80e7372700db6356aa0a9e4333aeb6609928138ea9e5fb96dd1d462b262d7a626ae29381743d01c2601c07645a0384cfc765351873ecd2e66c4cf290b638531fe78ede6c75f88baebae5f080b7f9cff6076e98afc2f49929abb622b1cd44d5f40f2d8faa78c4630389a135e8edd8260e31bb2f927ca523972aedbe2bf1a9499c26bd19e8da4b27292209136b944d3394af4838f9a498898a8edc62068e2f819467628e8e7dc12f9684dba01f66962ad7c9))))
(br 109
(br 160
(br 112
(pk 8 22 0x1e1c65f8e600723d28e6a5743ff939229114c86bd01f6616ccc9a2d1fb39e18219ccd27a25f8f8cf26218eba63390d924b7da344a5651519d35f3254927ae19b909a1715c52784cc0c0bf9299a689cda0b4575d911ef6608cce88b47a55d616ba8ce504f90315946e6018f9e14339c5b04b39056b1ca482e4220b39cd707effc20f94c73949ae962b94645763a0bc239d68b64b7e3a66218ee48f17b58e12a3c600fe48a39c0bb6a1f1cc1ff4a4d272bd7f)
(br 88
(pk 8 33 0x6ae99edb334bf163a192666253add2dab356e17d15d0580cb98bf56b34334b15c9ea9894486bf245733c1827191a69fb35ffce2da107fc25c5f636b243499dd8bc2675099f863110973d7f67aec565f0185616739f2fb25b24731d784ce938208ae07330fd7cadc064db1deb368bcf3930d608c5a1daef3b1bec8739c6bfc571ce3b9d201fc27e20c024a66074ba34d7fa2b74120c2c2f1187fd322b8e6a17d99d45e98e7411d0fb6b2f)
(br 92
(pk 8 24 0xf94143a522b935d35485ebf27a675098b5fd26648c4c9d7f4af5beccc3e786db8ae22b73a6bcdb6cf10f9484547915fc05e7499e1bac227b46b35f3f670e1fa5d35684d11310f80ce749cf4863afeb9a0aeaedf64697ca45266fb5c3058077658ae3a13715c7cb767509102e451ce030eb43fcb07978f0887f6b75d07e099cc239d2f7c9f2163325e3f401f0cc239c9589108b5ff2425271662051a4ee1ddb57f52e6111ca687c8862a50466e9b6c16f9674fa527f4c3ed4b5ff249ebd6bf1ce975d3d3297c41f115d2e9a0386a16dbd36be3e18c515b55a3193867265f928e7239f6071c3)
(br 105
(pk 6 18 0x25d7f0d4d1eb865d26d6aa8baca3e2b86bcf47e6bffa6f3a084a6a5f4575d41fb1f6e71a5e07e962ba5e3a89d0453f651fb603)
(pk 9 30 0x1f9711d393928a58b5fdba5e903bce4a4b1d957128b3ae9411ce1d3a39a876ccfc7ad9d7ff88f6989fae89af58e72594d3d05cbbcccf115e5db56bfb1d061690db6bf33d9bc2822322a4cfc4a25c887c4d4576df87e91f27e9e895b36d87c16199139c3117c9c0e9ad2e911b3c739ec32c9ca6dd32e0b49d107ee9f4d04b5d4252531ce5bc5ad7fbf2f96ff135073499fba6a8ae2e27144d5b349a1c45e103115c2d62bf33018b64e4b2ffc249c7d2633d9c343d168918b08d48a699cd423163a92fb5c08f08cc73a2b9838d4fd45389dabb847d201c860b1994d097ce68b6be178449a01673a298cbe7b5d6b844e70908ff481ced415dd9a17867f2a226873c574ae9a16eba7a1f915f5fd9c1aa9be5e193d620d75c336696de101c7e0122877cad6792cc42f93bac1980f5fd15c73bf1978c2295cdafed75082c6639c8983b345cc3f5764b63222ff3d4a2574c69a14be41687a4b7f5d34e9917e239d44c1c9774873b11e997db0bfd309a250b5ba35b674c8617c882c6be1128198ceb6db3ccde6258130a2bfd84a3f4962f9ce4f43fdb1a3d1398b68d9a50ccd7f5a93168fd269f32f25fa6826a5a4c66673090de16bfa7a499d344e033141749cf488fa612d291b9)))))
(br 180
(br 165
(pk 8 22 0x1f0149896fc47caa112af8732997c13a4e2541fb1afea72f3c3fc48aeb76bf90f4f07a67013a5f5cc439c2dfe18d7d7f976783d2fd48ceeb0edd85365d386e5308139f8318ae9df240fa5e347b5d3ba4ef0bec7383fca3515d926e0deecafb2b43d469a4c5f8a4e531fb24c2789281e8514dec5fc2830cabb2f99c2adc3f43f8ae595d9ce1d6e7a7ff225095da2bafa31521f30d6e2f1490fafee991a6163d7e6f508b9f3d11e61b1c474bfb1ebf02dd03c6f67a79b533c25246295925b90ff24078e7fb45)
(br 209
(pk 7 31 0xfb33173174dcd741e94b3cfc037e1fad27a41612ff946bafe2b3931ec99e74d71fa1a6438d8f198d3f7e10ce5e29493ec6662bcdaec7b3c477693149afe7b3e6fa93a343f4b78a66e13536ba01978fccc3ff08a514a62dfb1275e2b97319ba633c5a0f4fcda89ce5647407ab674c032f72b1afdafece78486c7bd310aecb6f39ed751a179d36baf492933ee5e3a33a1)
(br 77
(pk 8 25 0x7d8072bf082c123eb86599cac925ae3396a2731564967e26be526c719c7e998d6c8d56985ca31972ca50ccac528a2d5d82a9ff6259d303d598b826d97ae34b99d37daeee191a52b325c3fb2ce135f63f294316ff6498fd72d78aebf1662d0fd013a989dd8862730fdb36e1996ee85bb7c734973fb7a72f022bdb95f860af38d35f8915c0f1f52a97a6691faf4c21fa015d662f4d13a92cd4f34af4c2355d0fdb243c919226c5725e9262be0fd2301e4b85629a79a71c63a98aecf14f2d3f298ac6b73168d52fc263cbcc77b10dd314934c7199d31fa125ab5979cd274e4f5fc9713515c565a6292d7ad7249cafd2633a1)
(br 198
(pk 8 38 0x412189ec5cdaf5909d32a0a273155a6a1ebed7e07aecb67385abb0cb7350a6503daea45ae550998fcb983d25b548f636dce58f05b18073a39490bcce1bcbf53cd8651980ef656a3ddcc14b289e4b8fa4eb8a0c326dc489a0b0e435d63c745ba90b2dd733f334745ebd2f4671a63c1514c9d725d262b8338d59e24d2bd45d13db92d758f22a85f6e981fb9e92a773b29d35d3921c571bd8f13492695eb95058d423b2619918d50fc1ea5edc6a72695e915e763c144d33afc97497a623728fd115ccc33c573fd7f)
(pk 9 34 0x1a859b76a97c3f5923f4af6a4e3ae5e1f7a60763d9e9bb940383d391f689eed73b78ae4333915d8bcecf14e4ebd0bc5d23d8e7356695f99cb7bd6272f3bd367999f774b9a271f18c13d318a5159ca5ccfae1cf8f17339ca50453fb79d9e73e135d6e7b79de999d731fa7a60bd7a53b763d05d33ec66f3aea087cbd43c906ace733db87e8fd7aa10677d21ae85ec913ca6bd03daf15d8f00fe13a0ce2be3915c37b10ba62b8fd1748273a65f22bb38dd2269e7db56938e98f8b789ef58e8244faef4d8f2dcb64b159cea19791e0a6e662f3b3d8f3dae929bf127abac74bce4f0d90fd3a6c91375fc1f0b003f843f8ae1ffdb24d58e72097585f764e44be52291e34d1a89a925e924296f26229e10fd5d63925923dfd91e07a932305f6bbf1f0adcda4b633150a2b9d30f85ac58f3692d27349cc2d62f4d48e77da5e1a6232945750bec9625fb46a5f5dad312b0ade99d6f0b1c0749c9297bec4687ae7afc53d23c3f9b9afe8aec69be4a8f)))))
(br 200
(br 60
(pk 8 30 0x1a4e877c26113592a145700f1d7149c6f05ca6bd27701c8a975b9afebb1252c721a176de598d6d5069382f3797dc93d37102f294df63d9ce3f18ba715de15d19ce9ae2533d98639e099906e6395f6b9a09356e1fabf784063f0b19d2b57e62fb228424d637841682b99ca4576e95cdcb469730c959253d7f22b915dd3b716d08a5afea341019d0e876c5718ad5099de1337dbce0bbb0cc1546039cf4449e89ab35fd156efb28a928b08e9af425cf529e2d5508e7399789385175f7cf40e8239c3e032982c4d251613b6a454b8067e835b8df0e5101c2f7843f46ab9b5fc68f7f46f21b9ea1e9e261391589a9749)
(pk 8 28 0x147fecae7a31e479abc375914f0c0e1a8bd2f7c87cf16d88dca4a490e7294bdeb5d9e2c66d392298592621f51249a6a0c72c1c2361947807288cdf6bb4bc2be44649cd4a3e99445e058324d18dbdd23a607870f4a98ae97bd35d0f87e9d36dc4659d7f3a601fc228c0d10e7115d8387ebd3337856e4536cdb4af382cc34445da973230cc0e1f2861d103073b185119299ca5e990dafe1f1a3d0f4b7bd2789d67e4941a1e7169714792730c0741a23af92181f837ca4975d31069269a2cb0c73a711bc7e14f128b0707c14ac01c942f3d001c8d60e666febbb1c4676578403983f86159bd4429464e83bf403f95ba5c161f20d27946182cbca2eb7a687857))
(br 210
(br 50
(pk 8 24 0x12f1fac87e66f5bed921aad11526164bf5cd7fcf16059cef4c39ed88cc239c7f44a50ae6173d27702e7a51506511f28f01a1e9e2f90bc47ca25e0f52687118e66d5d96a8a15cc368f14acbc22322bec73a5e0a8705a8b24dabb42b9e268f0e9aec6a01cb65e457ac1659fb8aec6f4c4600e5fafef08e733c6a1abb52f7a61f366a3c4319b0c5a67399652f030e60f4330b1878d422dfb069be9f84d7059ce1991f468c28ddae7a142f144070becfa6877c8cf2f11a6e61759afe1a3e5e03d1ac3d6cc036bbd311b66f08fd02f2b9)
(pk 8 27 0x3e4697a66fc46773b43ebbbd3218171923f50ebd106aa65d9e51bb0a68e38a40705019af47b300c8c0384b188d1a3f5865174c3b429a686a1aad5e8ad9ebf4bd8ca54326518a38ae4b0fd50b5c86f4d2e032b8736c74d2746e9a78bf130d0e3787c6a729711a5f0616bfa143e5198744e0ed99842f28cb91a1793ba5f9eb18aefb2903374db32985e70721af40715d2f0e0b29eb322915fc2c6457a125e43b101d74e73c2a215c9a1c7398dcc7b4a62baee382d2910999157a39c03fec2c967decce62b9346cc4d930ce97c985e8701daa5a9728c842d21269745b15e9e6610e325f7e1342c8a18d90302d47c2017892663731fa6349aede721af513915c7eb669782d7301914d39273))
(br 220
(pk 9 39 0x1ed863b80e59b35659538a171bd8e2f1ce7a4054c3f49a295357132567f139c5772bed1a0c35ea2efb1d36b94a6a139c571bc7390edd05e11fb6a97ae999d30187de9822b0c219b9479fae2b980edb518c30fd892d8e82f09687f757353c738da8bc0e0bf5fc8a35fc067e618f906e2d51bce621934a34a19b5fe5c00d6715c9682b9942e9b5fc01a8586d7f63a318e8f6a199ce01eb9e64d5300c519cdaffe1b6a22bd19fb5daa5f635e6f240318687f60103d07cfd46fb6d671603799c573dbc2da9d353d4639c067322b1e76aee0380e1ae2fb19dd38b6e9758e9fa74401c9bba6a5e4ee78ed452834403533b48a730d5047deca9c5a489430d0c0d757350b5fd3700e67a3417da5de11d07d25771bde99d36ce15c25e66b9aea0bec940f58e61bd303c1874920762b924cc876e457ba8d00e739b31faf4d2f126e645410f987f223)
(pk 8 22 0x1afe6aa36da5e4a520619dcad7625f09b3b713403db99ce726d00cd7fe54b1e10e7a29330cf7afe335a30d38afca47b3c2979866274da40722aeadf9e969665f9ce26aeec873fd9b333a2749e33ee8592438863a6257124da416ba0917a5c875081c8746cbc26de99859435d36ef56e453a77d53d2f44b27380bbd226f28d25b01c2f2292d730584de56480797802254548510e0313e11e7460e75ae404dbb30cc14e980c0339d43f649938c1afa01af45e4eedd20be8ae2f4becb3e10f82c37dba5c93d99e146add14739fc57))))))
(br 112
(br 160
(br 166
(pk 7 24 0x335d02d75e739bf4a4eb98ecbeaf5b6b90c9673886e986715c0e797bf632dec96b86f5fc93a2b8f8a5eb930330293939dadd282da88c0c74c3f59a0d35d31d393dd20b01927334e2136fd31ed5f639c938d88e8c03198678dafe6bf8135d05388e7db35ff2460e39c9b080b90c5e0cee8b6cd7eb74b6a235180dcf473a5)
(pk 9 26 0x128750391633a6338378c3bafea31fa128081d476e5e99fe4bdf097e06257ca9336b883f073d3f2bd4bbd3826bfa2b82e5f25b6af393868b4b966db37c5a71367e9b90497a054d2fcf4ef4e64ecd1838b9aec13480ef4c1751af4745f40e44979394d1cd1c3183fe22f3e514f9128099ca57e629992daeba4d0cd048cdaa0c3351915062962e37c8173e7667e24584d4603b662b3b457fb0760adc4641f0af44d51a2b8f825d9fc8b48bec169fa4504df901e345fa089bf2038ad9a7694d392cdcb88c061cf49d2074be1470d2709be90a6999f68ae827b0b0188bd36d527366da915271589784b7a2cf913446fb785060305c257a48b226d1340b8f9b308fcb34a68b363e4505f8673802cedb368e7a8aebaf5bec62ce9a52f99c246de47c27411e179169e6c8bc1d38fc874170ea9a4e3466d5da3260c4a740622bd33c988af7a220393946031cf3473d039ce115bc11fc2c97dbe5389dadb51b348cf90185fb33f))
(br 135
(br 180
(pk 8 22 0x3f529ce82128ae413b2fc845bb997f8e15a497ebe1fe480ef3134335a67632ec3b26258180b1c83730e9ce15a4976ce4149b9a3882ea9312fc97e3f45f49032d13407d702afa972ec174de98f3b2d743d41a6e4a1b2770ec4c0aa697e7e3b29989c361c304e4e5cd7e26d7e66dcca46f39c732c8fb1c24b27641813a9eb0256f317d240e0070a7e0311c769bacb08743e05bad524a6e6109c6413a65cce72919a3869b8adb367372e3ad3773e1)
(br 200
(pk 8 30 0x1079eb5ca4280bc578374e9bc23c266240625812882d7634672eeff3c59e959015180b8ee9c320a9850ea9a05a28162b6d57486821dc7ce61cf417516339309299cbe15ae9760e19873b251e9701ce911e3c301b24ceb990c168ae739c45a2b5e85e03bd31ce5f636b84a8d2e4a1f00e713f0140e6f04b45043ac703977c23791641788500d0c8b0ae3c5469202c2bfc8bf209982e97228fc784281ce9d1c0b17fed51291cef925330f9249a013e90392de70a5f6d5ae450d368a8c34d4a0324ce2c2f968cf9e9e2f59c89a758f185730a5c5617c9c291ce7361678ae6829c5b50bc074573a643097ca8e361cde183)
(pk 8 34 0x12624db7e913010bcbd93f4fade14b92d8d46c9135ed2fce71300ad4e209ed6894826933f09be9927b328d24e4d9b1c8e7018b3f5edb18b6ec5b46788504b39eda8e7167a4e467c737014e5465d9cea3b663bbd35bc450bc6f2b03b89ad98985e331b2cc2b8258551b1ed70342bb3a474077a63324f66498301f4951c06179d339597e27323df2499e9a6edb836e905bd29c59141fc98987c56970d563adfba4b2739b667710ced0fa79b0182e8d3731f7ea5c43f5976666128e4d0ae9c5d1073b5d0cc2510b2951c0633391b16ff904d1a7074e2c0447bd30e7f493487a2f9389351631dcbbdfa49c2bbc25a52334e2c07228e701c30d947d3134e5f21782a5)))
(br 145
(pk 7 20 0x1ed16e662f3c2227672c9338487604013b258e86775d34dc0eced1d7147c3732e99db30ee0b63c3e03753aa1c1001bfa276be785048c335bc22f0a544e67a2b9b5de1755b8e9242d33cd159cb24478898382cf18ae2d31d7bc2d7019d35cdb62b013f)
(br 103
(pk 3 5 0x2ed7544b58e7d9d)
(br 125
(pk 8 26 0x356f38e70e71081be426db1268c3b4b57873919f3b31358e7ac73d13a69322c49d9b44a61b5d3c2444d638ce56494106ce76cc46b4f0858063ea3416c74b8ac76be5186c072474cf0917b4b7b662688d05260b1eb5ae296f8ae5f258e757a913723d3f7844602f58b4d7e234d3b4bece6d1ceafa3873873adeed75442304b723c39fce1789a6dedac71184c169351ce9884a528738dbc889215b7e179c2626a8947768921bf6b667871c96ea0b28f6e111097c3e23c2f089358e135105bce9439de1ba78388f6a98a7b63c477c89a78516492f8ed92d9b638ad68964ca3ba77e129ab7f7a81e3e846764b326dc24e6cfc7c25bc2674c16a316c57fb)
(pk 9 37 0x29fb0faf41f3a2d4a6711b1c2f6b811bf45d270ff55ba8bfaf5b664939b091ce9b88cb7a90ee4a5896c50e91c69a04e111cca6078174dcc56cc8637b5c73bc2231db90152d445e49e4d646667030ed39c4c19e4dd0b2a7c28d2485efb4b8a5cb661252d2e4d05294881c2326053984b52bb5a5bf98a46af3688e473b142dd76d24c92c71347447af4d7224351df672629d84a032482d27ae1bebca2daa786e11f4a352ef0c8b79bec4c4e3459c5b3f14929984bbb0180893f64debc1240d8e02a4b3219598426a316b38b41e5f6a99e893ae05cb7bbaf4526792128ec0baecb7aef0de6fb1a6bf122cc51f8cc26f18ae3c239daea476b2f480e178098a132dbcc4d36b1d7e5aba674990c66423dae977f601f1c965d73651d0d467d91e1276bce216b84c741dc441473813bccbbd75131fe1049d84cbbb2335d3381c11d548ecce457a2436396803a9315758e931da8e6734bd35eadc8a08cdd3))))))
(br 97
(br 135
(br 151
(pk 9 28 0x4f8403044071bc1f434e92ec2fc251abf846faa6784fa05c538211f92082c7728b0c06c4d4d0d757e87711ecd1da24a83750900e0be6ee1bc16f603dfe807870a7449a10d767684ae741531f49506877cbfcb780fb30517c221515c4763cf6a37c986269884d2501cc34387c159aff2de22861776df7379cbab32528c2b550c425f66d15a2e8982c25e9988fa1b1d3ac943e9d6f4bc215045be1cd984c9a01b03a5f087de9a5efc44d31222bb23c2a6bbbfa23d46f943986f4c2414864602914905a1f9382a7167589e03249ed0c4603d5bdfed5124cdb9c13670e75225d969cdb4c0481a4b6d77419868bb6f11de72d7a603baa892db35b08a0dce5d11a8bce0387d67c22287ca30a2334d5e9428dd87daaf384afabd784475d02b89e8674530f9280d05e15d0b3f)
(br 145
(pk 8 23 0x34da35d315ffac5611a083d5a3c49d124a6e237f9a876f5810c6fcb7c5c94623aa641831d30196de1753d8aee702d7ef0be5fe2274c06365fbc23a74423a1ad3fc4b243e85b97288d9c5a303d5904819845c36212d3124ace9d3056e281f52e85e94bf0241188188df881e9a659bd62396f540bdebbf34db364b756a985460345c472de5309f08742301927c20270a1d74c3a1fa211933b3c2491d7362e7eb5e115fa8d44959ad57ad8f314149ad3f0ef54187c2f0351bfd9a1d7579ee704a2be4077a6872e71d510b3ac98935ce06e45b0933b247524ff0a1dba7507ce84ae80ef4d0ee998f5b2f)
(br 155
(pk 7 16 0x1c9c4a144326a4e89e10b248a6a3275dc2f66a182a1c1605499792707a00f50c749492272e04d0c8f0e92fbd24e3cc788fd98317e149a2e356489abe849ea8764a717980e5b2f2214e8a4ee7)
(br 153
(pk 8 30 0x2607777a6c782977a25dc15c53ba5105c3ebaade1f7662e7a2b409ffc269787729adabd23b0da8c0f5e985e872e7f906ca66f01ce6c479681393a25cee475851060ba8a1f360867a209037569106f5b32d438ebe65c933d813aac80e1303d1f5aa13624d8bea727b6a80f04e6cb5e991004b275a5c25485e3788745173b2d158760f898ac96ff49e6e4a75bf0ea8a0dd127a35fe1)
(pk 9 22 0x1e0a221b1f40bb24befd2fe532524c921cddc932f7c9149b9142892527d08a5ea0f8444929863edd81e83f4949c1b226f124bd5dd76227e53c78b47a490f4772705c4bc48fc7d3a112e67ca4f5098ecd2231d971865dd9d73b55d44305c433b28d2476887e5cd283e12b99ab03d9eba8ce0f4e2d3c9769827260aff33889f8ac42759a6c4679b83eb2d98ebe46c0f9f8e8ed37a20fe9e7567ba2c59b33b356bb5ebe6d7487aa19c3eb1e29a69ba2ebe8c44a90ce9bade3389048e949a6945d2cf5e6ba4702f7693a4431de28493652725db175531d4c54f6debde28277633ecc76b877f0413044ee0b66720b10ce924758517e4943052083d5a512301e84c3b93ade2501efa60a872488cdc0501d11e9a216220402e143b4504164aa43a0ec7e08917ed50fa4e07ae7a3b0a23c475d9757339eae94bf1418500e7401ce91c23ea85e6c1e86e5c7c89cf49447a8c5e05088fb547409d65b6a37fc3b667e25d9591407053076d86d46355ea7166f16fa21d2ef742505fe872fc8869de9e2f4c7707d7cb7b66114a2649c070de739b30b6cc1d0603bfc36dbd771aa0b6617dce7fe1)))))
(br 153
(pk 8 21 0x115d77785b30edf81ef8542b734c86bd16f5f5da9a5c53a22f68ad39b28dd1aaa60814121f01527e4570fd4a86e728cf6f949d8fe99e1113b0ea5eb9db341515d2539057528c571fa00b8aa57eb9ca14bc4bdad534ce6d74260dd3de9aecbeb21fa960fd08ad2e73d3225cfb3498a65e74bf1d49d06930e81badc30e8740d4f37f5787e96fb4b7691739fde87f760188d087609033790445265a1401eddcd85a820a761788f1ab343f5d689055ebd349cd87e96ae75121bd31080b3ae8b797927a221c98bb9d6b9d492c5af53ccd2030fd056cc48965e2bb1)
(br 145
(pk 8 26 0x6cdcf42622ff22b34f6458f7a6ea82876d8ace546c77f9865f2282cbc624422765f36b262b8776e825ba981739b7c844292f6763b66bf490eb2425edc65fdce047b9daa07a22a79cc9a511bc212f432499d8eb86a2f095f12cad99d9881e31e8f5b33b1d03c5af53c3138c5270a0921e496dfe4a060d9f2234e2f38def4d8f30c3e751dc8a23c927c80e2b1bd26c739b0f8088d8f226384a4fda10b1e4e1100c7c07c2248888cb58e3ab9f341f219865a01d1d104a4c4429d96cfc63bf51090fd47bab25f2c78bf2f01808d364b1410b)
(br 151
(pk 9 30 0xfd7e9381e8ad372dfe96d47d4bc469fac79ed32a0d043ef0a1df2b2b70c40e4579faabfa4e3796ff2ea0265f59b8ab2a60b293567361dc4f10f850466f844797df902779d73a5fd8f5d75b9973a583d3bedcd06dc68f1d0272dc077a5e981387d884d27757b3e7fa591d189294d39159b163e47a4ef91e0e071bc570f5fd28f27ead92dd4bf2f07591e72f6feac96ef4c69ac409c5a263da8f2fba93411fe123220fcf07b98447715d7aa2a3b7592f8175dd27618f0f542e23be5462690c28b22b098d65e05d06f088db6971fa8d4524093563b1f92c0b043ffe8372f0de9381389913c2be310b08a44e6c23e102f640bbb87605629796f590273344d24b7149f40bb0c130fb35d41f89cbbc20a5bc965b1f40a9249c2c93ce2053ba224ef99781751289ddce11089fac87e2611939c813ae787030280e85d7102eeebf0e9e103a9b34c37ca4e1fcbbd30fe1cb430ad2fa4e87a8ae6190c16e600e1e8c5a1b4ee2300c95f2a32710bb9c313f05c221f81a6e97a480bb9c97819e13a11b718ad00d242203b0d7313ff07ff211e93b3)
(pk 8 29 0x1fa5c47fe355c552361fa99fe965f5d818ec47ae72e7e966bce669bc350cffe4b0afea6e610287f734110bce56dbcbe1fdce7225d92200cfc4c24dcc0e14d4d0815dce44be435d052e19730b1d09bfad9acb39cb1e9ba8fd3007529421dc35fb1e0aba724ab2132fa85684d01c0bb1c0a920d80cc79171dd9218e54c5b7396fd5f25edc5272fa1649c0c88175de5e142a63b49cea8a7ad6ce59a140725f0973d18072f15c4577f4e496a11d292ff84265083e7697be4463e8fdfe06457b76cc4d07a11050989a5b9200cbb96bac5f5949057f5fa3b08c9cb7c764cbc140f5b35cf261e19392ceac30bd6e3e924750449e2b9892429d64d92067a616b9e8845d7c8e3)))))
(br 135
(br 105
(pk 5 22 0x1d38a7f04944d7e213476d34862d55e2163b66232ed6876894d75d4b329)
(pk 9 25 0x332d115ff8e2681e80f4e88c5d330a1a48aeec8f7d49619baa0c98665a23bf2ecf67adff8eba2770b2fafc961f118d5a3597fc9926f123514b9c472e7e31d9a974dcfc44e52433750a5325a9e235d30bfd7e9702c0719a0dce492ee8cfcff4f4bf5ab24bd7f8478416937a66199c3649dce51c39fac8bb93978a3a081ca68775c703d2cae73d9980f49a26055dce56548133f7857e09d911e4bc9c07bf251c166e198d8249a055329d98a5763a4357d13ab28c82bf977854483756973c7a452f97385bfc7b41ccf2f83b85905cabd8f3c5272d095d17e66ff10bab2992d765f5dc3ef67faed059e12a380ea25fd98d8c41b0ce8e235cebb82c1bf089ea241fd3d50ff495cef60a51cf5a1c3e0a45d8af704865ce470e89d217e11ec9e5ce255e41ba3daf87bf9d9973d1042178f1e15da09ec2cb424bbc792fb33675e6182a59fe03bc302bafa1b3acb47d29412de1db9d748af0a98be8baccfcf0d939c1992744844d96dce87a5fb070758a9973b3a6e7897eb9c37fe78463641e82682fa704f3366c448f65a1207a87499c95f8eb20a499797e462bc849651bf2fc2cd55ce6611bc5e10758fe2985eb51afac9f8fd))
(br 105
(pk 7 20 0xa3bda9f0c2f49a1eb92bc971c3ecf7f8b35f0990589472f91b9e96e3f43f3b3663b7564b460da7e3b34c075dc7d0fea876365a57e3b3c943accdc867f619918e4d35dc3eaf11a9b9c978e52bec9653135260b5dc7ea20790d6e2124dd)
(br 145
(pk 8 30 0x69ae9cd848c75b9ec898a6ecd24aca8ced455e7e37b1e72670fc2ca30e9d850d2743a1d6adce7ec787f8e3789a5cf270957874c739bd5212fd74d24da6e1311ce6cc518b73f99e98f3ff5ace5cea666a882c94e6d5e5363d91445e92090d1ffe0b3494cc7f08518f057cb66495cfe623b1d372eea928e94e4cf08d3b9d6ef12e7256cdc99874e4f4f6f2530cb16d8b1f142e4e94186c15776cce8c44889cd8e6d0f5433194a6b22cdba8afca66288e737e62daf164cc25b3055111b3bab3db1e0b82036912ef9b17fa8d46dd5e6606e66ba4b5fb1d45d5867e77392763a882d9c11b72541b1ec807490f986198ec9aee1d7b19c33a2e6c5913a46dfe7bf341111d25aeeaf63a0f1ef4c14bf2f)
(br 174
(pk 6 21 0x3b739fbdb1d9e121fdc34bd8f1c9d92c1609ba6abc43b0eece1fdddb3590e7e57755fc4751b66c7ac85fe65f05)
(pk 9 31 0x122ff55ff6e22d6f2eaf49c76ea0c5ba3b36a5ce4cd8f1d134974925826ec334197f125e6ff05f9e4bb9124e82dee8e25faa038e41ebfc84073a5ad36cb8f58e6a387c738da5ea2516d0cc2cb3a3bc25f6cc3e26947baa8473a8a5e977e25dd847e61fb3d2f5105b8baa1cea15bcd997d44dace2749e35e098a3a5978b517c9ced527a6afad4236998467667b2ef345976a2b7059666d3158e3308cedaa6761076cf2ece75b7561fd1d2f30976bed525eceaf1a6d190c784b781d0e0e7970897de103b34398bc1cf3c2746bb9f92e4181d0e820bd98a122f0b3a4749c36cc23ce64ee135185ff89e11f07e5ffe638e611ffe23258449682fc43b8e73ec9a1f05be5465c4bc1d18be8694f96cc97f0a8ee4b7410765d043f073fca84748b6612f4d1c268d330ce1c1b0b02c8cb7451f244172707b79ede8d3499ae82c9a1f3cc87b04131abbcbc2ecb9992e8b1b9c0cf228e722bfe17c8cc97d98662f1688b3c74864d09a23e62f8f81744e40b82199ca0bab1ec2d747d51b106eef7386622f95dedd4cb700f2fb202dfe17a5f472285))))))))))),
(br 120
(br 118
(br 77
(pk 5 22 0x326e76693d63c3e22b99b4d357b55449253f3deb0594f0328fd92c3f446d7)
(pk 9 36 0x357d999839da9bb3c3e231ccf583d73d7e38dfebf756db2518dad4d37ae89ce594b2ece873a7a119268e471935ccfb6d2d976bf03d115b8eb9e9517edb3514463bafbb2db353e4aa8e89eec51eec8df897ec52c87b5ce1788a5e93bf334a5fb4c4a0e772543751ce97f8e298d54787347af176fd263fb1df6614716360e7b79e9b57367839c0b4a726a936384bd6db5786b470d7eccf8e2bb0e7b3ad44bfe22c1ead03547aeaf19a662b936a9e3eae65b25f7efe99e96f0f859b5a815ccd7e6d2daf73ca3b08b638869b91cc961f471b2393a31b97589d28e3b619cdc2a235da1e8476e943ff3dc900e14fba7f729331fe21f3ac35d6a67aff5cc0f57e9b9738e74a51d3d05bded7207aead6929516f2de7a3a47a62ed8ce734d04768add8eb9bed684854748dac267a4a22a3a6f2e0b4b296892444f4edd7380ce708c944b1e97a4d3763abf5c2324835252249b28e2f10bb5ebf67bec8b66b92573d3fc7cf11cc716bbd33092473a5c4c03d7f90d2edb2d92ded5ea3547308b4d3698a5ce39c7499b927a77e6b5e7a3ad75a67a2db9a6e058975a8d33155ce5b09391dcf53c4be7ae71c4729753d1c57333d6b87e82c73a6ef4d9e264a03d5))
(br 109
(br 161
(pk 6 24 0xd37ba29f3163893d13d9b84d2385e61115fb6c7294d9bc7816746b5c776b71a6c74250a191c68e0319d424663173b9331d02703d63c45cf54797846f1)
(pk 9 31 0x94123a41dd703b46ed04e75ce0cce712ba19e30cf6644e6984c711ad48e4b9e08cd4d99cef1047a2ce058cca6d6a4a3f4f070cd0b9863f88ce8a313dfae8892db91c724355b8e91b08d920e9935f82a5e07a78d1c510e94a235d91e0b9c74a53353d2f47aeac3f504da4b309a6c6bbf90678d99d151dfd3c4c92306f6cbb1fc749857e5107aa1499288f7cea8a637cb942a39ad5473075b42b81396f786931d3510a3d0e71fc16934bfab1a3c1ce6a39885739ad76e270d489cd5bb10bdbab4aa791ea8f6ec435251fdd35cf58435f6913b3a409c63ad5a6238b9dad4d442a3a5e9349efc215ce9cec90fd34d4f0b673974a4c7f73d63ae1f3458968f3f9b64747ace93e54f114a6998547973541e9ad4941273a9e1b0e7bb11a840f4d6aa3d2f44e1ad1f3c3303d0fd5b88f4bbe4a3c7167129848aba212e73f9ad6ec7b53c7f6db54752710c9894437e0dcbc0f493671d2b4013d173d41889e26609232292826852e4b03d074eb5289cef9498468e063c31d775ed3db2e7b34d696e335d9a63aa1471517ad288c96d70cd7609d8f3d3bf7f41ce0cd68e94a7896f76820b2875c460fd04ec7a38b1bd6a65d8749d6230275ff4d0d75a92e0f53767b9))
(br 103
(br 158
(pk 7 30 0x78601dce3316ffb3d7e7d947f868339b5dcc373d0fbc1c47be7d2b9ceca451a3d765d82e37a89a84d9342b8b7117f693411d999f747756c7aecd539c2e9bb1221d6a756ffa11fe25769383d16f508cd473c3ff6719d5e3acc2764b35abc576e435173c4fad5e19ce48cebf3c55e82c739d7)
(br 166
(pk 8 30 0xc22797d798998b5d61689dd9777eeac7a6669ba4d05f2c71ab3bec49a6d9e1b3072d99cb48b0eeeac9687abb3b33daa0f47db24772fe7a174999cbab6394cb9cd5f7ad4d6a7ac0d74169394c7c4bce4cec99d20324a0839dce769b8cf46c3e5da17dcb9e994dad4cf722d699364f43adcb10febb0db343eb72ef54ec73657e738b4031cea1f5bedad5649eb7c4843d8e7621f50eb8f4dcb5ab8a23bda6afc5d35716a7966b8dd3d93d176379eea67899b40f419b109b1dd65cbac727af586dcf5ad4d3b2391acdceac92394bdda87ec1b59052498b392e7b33b3c7cfb25ccf76c7369a67de78eb25b12c8dc9c312eddb90d87f24c933ebc71)
(pk 9 38 0x8e2bb0d3473b1d1388447508748ed040f466d991c4b7bb4dc8a7f08476fbf0c35618c3472ef25c8891c46cbb033d6331aaeec80f56407b47038f8b679fee70b9dd64d57b7c4b24219dda1e850e49bae5b8e76cd7381e8f9f2f10b6ec411b4b8e638b16782afd5e050e76d5774694d4705b1f3d5e1a9f28b7a60dcbb118e7f5ba29cdce086dec83521030ec03df178973936b786243ae471fbd6a3ee38aea8ebb6b816e70cc1e8bcd6a6d406337c9fd1e99eabd273e54c5bf1605c970f98394c299ea3c97fb7b4b7984ce9b8d340f5ae67bc567fc284af29e0f40c4c68f42ba1e8176d4c48829377daec0ba1e98635727c8bc228bd0f50ae221f0501ee76b817244be7a09ffaccbd5e4dae2f490cc30bc4d30a271f43f5473b48abb7275b201e81a8e5b53c6a9b9b5aeb787d74eb6b51fcf967a3d6e73c9e83397adf24453f1c9308760f49eb10fe1fa238b902c74a2b3d68eb53dad4c225fac2803821fab3b30a389f0ffc5a62af33b6742366e4c43f445f2f582d423f81ec9c5b936e532a08282cf61facf63a98f130abced315d258f1b2bb19ffceb07c79e856b8d4f0f243bd6a03d534935a99214e6e793)))
(br 143
(pk 0 0 0x0)
(br 139
(br 91
(pk 9 35 0x6db1de764afa4f46f7c94c6aee80e368f8c5868b9e1cbedc2f116b80fa5ce58dba509ab3098e5aeb999d271fcf6f96dd3c231a0951c9ebd6c746a84f6823a6bae60b4699dfef5a840c98ce11ee98a0b1d1fdad494b7c950806e6f6a199ad33fc29731fa06ea601ba93a48a66188a8e3a4949c477b4c534cf60a0b39cb72864cf66649926499176c69ac41fc73137d21798576e462140593a381735a9ad409c2f729709ae68b36c267b5cd76d7678b01c09c3e22ff9792e0909a8b626d5cc26d6a9473422985362f612629b43e73dce2480f64f3c621c867656ec494b235458e9aea3cb9d3dc779d04475d2183a1f03df4deb670fa3729eda1f6fa6b50fa943f44736e49738377b6b52cc265d31c93688e6734eecf4c9b5f43ba4e5984d739274f79c3e435d0fd3168431b712e3dcc3e99d420a1790d738e92cb311d75057d0fae71a199e986dad58e78b70fa66ebab3b9749860af6c57447219b54221dccc502727cf39e8867491d6b5256784dc919fd6a1fb)
(pk 8 26 0xe4eb11470dfe5b257e24f436c5643e94408b7639222259302c48e7259a9e21dd52c8ffeb0053e4a04e51ee7afc49eb10ddcebb2ccf4ca3939e6d126e6971c83d1cb1eb98fe1f596a84851c712d3d640be5aabd69853c0a986deb50b5426dc9f672e7765da89d10c1714f024ac7aecb60176998535911ef9251dbb86d88330db13daf4156433a2670fd11dd41fa877d0fe62b9ae739c218fd116398f26a23a39c4c638c702c57af39da238489a132e686099ce0fdc78ea999e5c85c748601b70988e136e61fb9224e7c00e388e5981ea9afaeb44ed0e7b989a437b444ce3782b25275cf4d052ebed1c72c9fb))
(br 159
(pk 0 0 0x0)
(pk 9 33 0x7500fd13a4312afee75328dcd8f09b0444923f8b5d4131230c4d1b1fd452f3fe7d17b716e6f07627a223817417ca7dfdf4c0d9d5f83d1284da62e91fec818b6d6a99ce2282eaf949bfa9f093c4269b9a6b3cf4233102e789a64a751275b249d6a6d9668be449ff03d93826a25939df282064f8fd006275e09516710c1b0303ae01e38516207a858f39d7a69d76cc247f4bc2f4149babd80d1acf5d2e73b0267387ebd68297a4c066d67ba6abc7674d74b18d9168dc5b8e677275c90629780c7f3b4d584a657cbaceab74beee29ff8c64c6983d0eb03b23382e0de49fe07a920d9f4c9820da847d230498b90b7a1623d90c49a6a7abd8e994b6c90fd417511c26b4a263f55ceb7079b623e98f04d311c5c1dc45738fe0380c378e6c13ba80e88d347d02ffb3a41bf6bfa789a6f942b8741e9da24e09dca7c02a9bda0c06940c54dec8dfd3b4f14fa6ef90934f9e876c83b444ce7048758eb5d7469985b732de8537578cd74c58e011d3f80c0110d4c47249a62539f5cb9c9c374687c879b1d39d5e0780ad5b873dcd370199cd282c4038ebb443abb4b1427f18e3a661ba3506889e9ce699846c57a51fccf4dae9ab8b4dd74058f6399dcb3c772efb)))))))
(br 145
(br 139
(br 169
(pk 8 38 0x1aebb845b2d6acd1371fe95c31646ef5b901d73a1d8e17928de59a22362a17506ece2cd13379cb226b9b02c7714d0d2fe12c2ce97761824a65a87217618242fc745d4453baf39cd81666ea43dbc30c673f92cd63788c48cd4243628a61b90d8ff9368365a8314c3643bb9affe5dffa63d8627483d5c34bf86e629b6e65dbf14fb86c794db7b19698a7a405fea37539b29d910cde1d6b04968eb1ec667230c6e198ea6b262916eaa31b3fccd3a6616adec3f4c091bb19ad46cd644bb8c75d664c11c9b1fca1dc9)
(pk 9 33 0xc577669fde9a4e1ab7c5c97ad306f0e16318b81e178a6942694e35e712b9b01c02e4d225dd1b2601a7927d57e7a686e50fe5a62aee2a226d75a94d01c93c985ee53306ebb96c6685cf4e3542939b47bd745d2646dcd4f75218c4ab94475ffc82a670481368cdaeea430b3949c0b016ba9ea605c9a2ee511d7e143e117335a7a6c9e98153c4f007a35899e38c369bce2eb3b9b06e3e24e16f64a468cd8d2e06ec5c917a175659bd601d73e52c5a554f0f9cda998c8e24a1804f4c3943b24a8dbad73387de73ddf804535b73a20f8a635cb436a6f60ad5469e98dc0b9ae6607ab25993368a99d8afc86758f036091158cecb470e736bd19d27b9cdb8e5ce3b44b314da4c7d3d7e28d8f1dfe8745cc7535e98f7462048bd3c23cfe11f1e63c2ef9f4c24f8f1cc6afcffc66aede3a356c623a9eb71c1373934a7b1f2601f8e6d02fa6d544e62a843b7ec6f9258aa18ce375f410de996f1d8f156322bb98e15f289c370f9a794a24fc9d7d492309ad6a00aed59b58d111339cd986f3a4d7a42e9223ba8cf24c745ce54f79d06f963c371fcb52685d926190c920dd4c26b2ea0b19c1))
(br 123
(pk 8 38 0xf48365b823818d84d11e2249018288c2f5cd79377c2f4bc62724aa32180e736312302e4c2307a34d7978ac098c6659f2e3cc502d6ef5884d52bc2c331ba35ca7b118178f3676f8cc54f8ace777281ba28ae7af6d08c3de3727a7ae0f4c7f5003fa6a29f3fa1d9a4919847a182c456e336883cb7194a22f28d18372f498a31b6914c5a1717626cc1b2566889a447b1c7837ed01927ca7291f5c63c5314e5699b40f437753a2a39dffd6ed70071fe989a118d9c8768836a32f751c9aec7e987c444d11a4c33e5b9d9c07a97884564b31019261197ae70dca78cec49baeb87f134566db739b0d88c62b75a5b83d35e89a68d0dd747773)
(br 164
(pk 8 24 0x1cb73b2404c373b92426d4f5d7a3a664b166e94c74a973c2b974744c1bdb9cb05730280b6d9cb2c57e920319ca8171c53b9c6782efa9ebd1d0ee48ec3b82e4c2431c6136b936c798e4c6f2e75131dd63d26e4f4c092de777cfe1cdbd301c47b9d2682ff5cdd59edae511d1fc3b057af388e736b9b3809f2c6254f2881363739e2a7b6cce379280bfce6ddf29986b98dc5cf4406dd68c49a1f)
(br 119
(pk 8 33 0xe497a4d7aa31105248880b6c73d50da8cd52b03d45c0dd1e72dc3137a9d4eb6eb4b7019fc750224115a4667a6b55bcbf09bbfb77f4a65bce6d2c5bb23a96f4dcd5bce63b588a5fad42fc90fe93e770fde903d175c327a536386f44eaaf048192dceee502ba2e19564f70404e4eb5578e62115ae697358b7957e5a9263faca096ae189ebd63a6ee7731c2bd626b39d497b3afc9b00dace6c478f0fe1f19c3e4daccbd8e493d20a73444d12c8497d18d7ca63a8c99927a77eaf756399333918ce11c9ad289adda358bce844e127755ceef59847b022b3565c979f54f0ea58271d70c0f564d55b01c2f10b1eb9b10a6370f87bc7124befa5dedc8392f197ec7314bc0846e2483e372973ad12d6cce4963de713527ed)
(pk 8 23 0x63b545d1fd89074bf34621493be87ebaa23714d24511b81ae73f80e611bd1a4a6185e226b1f94cba144d591220ed7239aef4f1e0eda2b9d467a528fc450e0dd8806a3979449a35c0e4c821b82ca6171da60fe5e269684a4dab6e73d0fe6a932a2882f1cb454928343be493cbc4993134ba7f35f1e6ab96defc1197a350e17be58ea20980e4ca27c892d3a0960e46e3c468943a8df4a293c4e64f506e4d0275c1c4dfd1ae29b58f630d8b75a9ca4edc5162121ba358f3935cffe980649ebb1fca3957ac78feb327740d989c87ff95789a050227acf53e24ed7b575e99e99771afa628da2638b5ae03a3d13922d9324d7796e767)))))
(br 125
(br 139
(br 161
(pk 7 21 0x49a399d0661b6f126dc45425a7361876e49d1a4d112d2342e9794c299354712547b7337a8a60aeab722db5f42f1b63426e9ee6c22d62488cbc6e28ff22253698ce22e505252d8fa6b7565a53c70cff21643c5c8d1341689d740f26e9eb25d688e50b8f)
(br 159
(pk 7 30 0x395f8f9c14452649e4b3a274f928faf596d762b0ac139931e80b89b7e02f2cb9262647a93627284a5c2f66adde986fdf0fab746a5de9dce3e68d260a49eb55fbd675a358f2f0c6dc46a37289a9713c4746813fd765b15aee1f36829e21334deb315fa5cbeeb5491257493d6a8d63a5de9e798e0f4d6ae5091cef4d8ef5a5ed64b)
(pk 9 33 0x2346ac691b66d1ea9e4f4075dc141b97a4c973f8fa23c45a2493591a10c459d1e9ec94a6460928dcdb118b4f14c294f0928b391c23ad4622db6f03d4f2991df91a3159d1e82c1e8151a9221849fd685a0f421df9cd93d09228b08673676ae94cf71a078fa6b5dd7a0b01c2f53c4d253d31347dd742e4922f95d40ddcdae19b40f425ae0d5a98c31138389c9258452513a5cc928ddd69b7b38246c0f58837e518df8a6af8970fd30a637628cfd4338b48d7ec529ba976fa50eb824175e99253b8622047937d72ff4dbd7ed64bcf9937724a1db9ca9789d2378f04693673130c62a62207abd669462f248a745aa094f96e07a46cd85c2d22f4a0d7a9f24c699370c14f619fd3cf18858c71f043d727a23fcb98a5bd686c7cffdb96eba22945bdf14dacb7f4c25a2b7a3259e98ca5d41c9386c15f24ab9de98dc1b2dd6a128df5610cfeb7789e9addb426959758893dfea8b73f8905a4612b7d7311583d16f7fcac7947ab3d04e7)))
(br 161
(pk 4 10 0x2590c25ed2d03d1f5b35da85df)
(br 124
(pk 7 18 0x3d31cebab439f9462d70b1eb1cf4429cd947660e76bad3f97e39dae3602eb8135c16241f103f5d8e4341750314ca3d79351d9e1684bfedc4d39b05411fcf149a4ec7b954775523564cc235589ed748661a279784d766b05c9)
(br 118
(pk 7 31 0x5fd1c5b6e18683dcfaeb5ad4479a574e5bf66a18adfec7a0820e46b45607a4b3c25aa5b912d84d472fceccf03046b573a884daa037a67f39ceb8e021f5af925ce513240ce6f0dad56ee283fcabf29839e8addfe02535c34bfa08fe628ad845a92f5b5d08c3873606bbaa1865f8e5ce5f818ad37253155ebac71d94c07d67cd9db26a38e935cb4d7bb0b)
(br 85
(pk 6 28 0xe5b7a1531fabd765dc7a50f562182ea31f4e5be97705aa1bae9ca163adf8d9ae561fb95b497f07ad6a8d14d68ec04a547)
(br 73
(pk 7 26 0x1694473bfc411d2f9d99a52724896847f5ce35adb8fe441d32f2841d3d58f017294e4f5cb72308209cf6c7adc443e8f4e763af5d4fc23a125e2675e525ec7b940eb803766297eb52f72442065b8dca35229a3b3d1a3b)
(br 177
(pk 6 27 0x5b8927a036b50d944d5fd7f8eb44e6cfc2f02c39449a2d931cd89a823fa4f6641223a41d25dedc471e63d4d7388f5c31d7c7678059cd7490dd1a6aa9)
(pk 9 37 0x51cbf2dc82497f93d5c3639d6a302c98d6a148e8f4f0fc0885eb08d6b389ed10ed6e3395a92def55e339ab6eda4189cba51436abab7acda3b51d0406127365ff539c5b218880c15278f2fd6e3a4672ee4580b661b9edb7a3d5c36396dd40a934f5a3d7d03c3a5e1af42426ad18688b7a381a27c9508b57d20e5b439daf4c63b33d8173d3bba4e5b89729249e8287f0206a4f56b111de77f81e8989ea8f6d05fd3b4f163dad53743255b84dcd00e24d9850b78d50cfe1fc6c26911ab0307dd59760f07d360a7883e3b9b35bdfe82871bdaac7bab34b64a310f818e6edc0a2444fc1344b459ab424b60363cebe539c035b93693be4442f3ac871700cbc5dd0e4d8e2dcb5ed4335623a4e0adbcd23f90e43122d2224c0e4d3d83f3d85ed54981d10482b95b365b0401e156e380277a67ebe848ff058ee6c3f09b6e63ecdca7378f173db8fe22827360bd41fc0cdb72928d4e6c06121b25cb4eb7fa1c259a7e093fa180b9102a1c4573adc4d0fc4c107ee54dde7a3d4e71d25ba8b959c09a3f1268bd302f2a19e98d87f97f30ca607977fd5b9ce24ddd174999c06b86c723d7))))))))
(br 160
(br 105
(br 119
(pk 6 23 0x1d4759a9cb134cdaaf2d8f6d61d21af5c639f0c1b1ee0c4ebd08edcc67d15e6dc6c751cb6bd758f457b5adcc205d7ebdead7d0cc092cce2b)
(br 161
(pk 6 18 0x292522471335f80c146e85c5dafd4638b560a9379426959a6471670f6eace6f1b480b1c86ea6b)
(br 143
(pk 8 31 0x639afd486bebd30934a8be414769375dc9749696631c716c497d8f41bbb824e42855076b55fde86e4ff50a695ac73742a562d6700c9f7205f361da54d7388bbd4249e2ca6be6d38a3d3b40602691f46b2a836cf942a25ead59984d0a895adedbd753380d1c6de547c5f42f1149ca65ee69981e6b98e387c72d73575603c08b5ed122d5b39b08b3cbc438a99ba88e6ade74994d7463ebabd687cfe0182a476b84abcc463470d65ed999a1ca3c99d4fe5306f8f8c41c335e72ab6fa5d078d6a6226e4c83ad5c31fc48fa7386c7d70153c616bf52fa6b5b1885b9789c62d98968cc4577d312a4d7a036b52dafd75d53e36811f1fe059c0fa5e5b7)
(br 111
(pk 5 19 0x16c71b72534d76af25b18fa6b6cc8e2f63fa88a94d0406c7)
(br 165
(pk 5 20 0x177c622a335b3d7a6382499515b940493ea673aa596e46a2d72091d7e63c7)
(pk 9 38 0x5149b6c3e5d0a19e8ea27b4fd672281e42736b1cf6ea1dee97718d47f15f8dc87d2f5a57b3d0156eb520b144a5663efa7cc6465db73bec70dcc56dadc95e1af53e2bbb98dd62d3e8a83af1845a3eaadd442ac6698f43feacff3f89546462b33dd31f50f8fb7606ddfa3df87b331d64db9107692288d7d4f8ad7b9e024bc89cab198da4d5b62d4f2dd26450f8fe2351d50d4650283c511fd264505118b4d28e5718ed59493bea3d298677a2d2b356f6411b3efd1ca79e5edf8199477b838f1c2e9ec2626b1f1bc35eb5a99bfa5372670162392d0934c052c63c126c0f4f88eeabeadcb4ad47d1518de80eb804e53968eefa8dae4f4a33eb18bd26b62cbd0bc446e1f1fcd5a1d77624cac6a61112f626d9c9f2db71475a3f8a69424d5951b64f58aec06fd584c567b6aae2eec734702b966499ab7a6dbc1b9fc4e9435bde843f90a3da7a29afd8ab428eb4cf3c4e951d9c3398eb5026b5ea3d926b7a390c335bddba97d670153de989b46171bb7f6ee965dcf78c5c57d332a51d6fca1f2f4edd688a4c2f3db3c04144d151374bf3db4f0151d0e1f134258c5453cf23c711ec0ae8f59eeab70dcff4be8e67bac532ae7a57f5651f957ed7016b))))))
(br 75
(br 139
(pk 8 29 0x1f5175362f63d37bba9f1ef1d4f166a4cf788477128f54da4bb1e4e19898ac1eef496b4a64b7e0ddd91a335c593d158f43ea8fab753d3a388bb14bfb3cb35192c160431169534bd8bf6aeea8e5f91ce6dd4177d2fd8f6e2fe4c15e988dbf53c8f946ac7b4bc692f45d5815cd8cf8d528f404a37d53c26f500cbc5257f61e9a4eee39b515a39b8f4bd51e4f71c4e9a7ba9276e05c85efa3e8aaedca0ac62387f5c5eb5ccc7f34c1358de9998365d5a16c5ed18d74cdcb1702d8a5d23ba9ae622bbb51ce7)
(br 161
(pk 6 24 0x472e8bbda11b3928519e5e178cf0a838f60f6cf18ed7d33fa8cf6e2b47a02661af7d4252a24b)
(br 151
(pk 8 35 0x50850ad530b39b0b6ff96ea1c5fddd50a777661f2e935d4a5ae62b5d1e2b7a6e291409d7a07bbe8335baa1dca2994446b4d2e50add4f8a6942c3e2d2224e667f18b3d0e55a53336de279ab348ac7a00aeb58a1c3ed30ed530fa1c4575cd98aaf01ea41bbb1dbcef602b0aefa1d8998c4ed7a6b2975126cdae453e61cd6b0672b9b358ec3e228d79ca4a63a4bed1ca20533031ab0ed278b469e2355780ee57b334388eea3b3f)
(br 177
(pk 6 22 0x51235ad226e697faae53d372bf16725fc1e2df91ad4ab598eecbb3e8b7a91b7d09a7ccd7a0263ebadc960329)
(pk 9 38 0x31c46aeef6ea6adc5e786beb356d27ae5fcda599ac7b019504b5415ceaa64ba4dfe6990727a87134a6d57699e532cc8cbc58c75484cf18776e6310f2a3d7562b5f4c723489c287e46f2bc36db5a9884c764688ed9a7ea4d3a44d39b4f80c8d2287693157d0f0f3d8a5c1bbf5d89a67d19b4d6bca54dbf1ccfea66ce2eb111d7eb7bd0cf7b72babc67d0ec096e17e6362cf7b1f58e7368729c6baae8ad6e66af47aead7d6e90153c8abd5a01d08c59edb6b5298fea7a5c5669aed1ebab5eadd7d5780f7c3a98e3335eafa6b1539b19f1c33b77295a87c055e5bae2ff198e3e5e9ad4ca8e1a71668b5da9788ef680c0bca9f33d70fa76096ac945a131a531da0cf5ddf35984a63b630950adea728f8ce62535f57a3ac0cd774d749bd33ae3511d9e9e51fce5feb676e3a431a998c0ce6c7488cd6a78ec0f155211d752c0cef4bd9344e548387ed252668aae241c3e279a5cb8cc6e6c040f335cbd4963678cecbf6b318173d38bbe06151d99edccf2dc719e14332a355bb1fd32bcf4cd43f06cab38ecd55ac707f6ef9054516b596e7bef8b4ac065f47)))))
(br 95
(br 139
(pk 8 29 0xb1742c3ddd35c297408138542ccc9b3384f4175dc16bdc731ffa7f44fd30b48afa2a9f02edb7ac3766be4151a248d19c39280e119785e21c44e42f6301c7d02efeaee2466bf63db87c2e859ec361b87dafe98099c0a2f5bd131cc73d8cc13a2b44f34ae87c9a1aae8f60b37f7a697f7b0fae57ab4cc85c6cbbd5947347b2b0464d0513f5c33873b4f949d06bd17bc1c8bb5e5e35604f908e2f6e1f0dc39c88f915ba057b293f96e246bad2889a3fbda0c443eb1453fd3d3bba5f1d4c870bc446663c9c14f7472ee51af48a0af599c13470f98abb92d68441712bf85369a43eb86bb82ccf7d5d128172b546a8e19c5c27e4babf33db80b5305f0724e1f27aeadaa85d4652cf3382d4789cbaa39593)
(br 124
(pk 7 28 0x2854cf621c6c53b71d2c70194a5c133e92d47074849524d1a0a29a3b6693a5c2687668e90bc4799a2a83f20551e4512bf24f3d8e074895d63a0b5a8094d2682b2f1986ed7055321c7c6b853f8331d344c6e6c1cdd67d109a1104cd138aa4edb756976a8ad26d75f4057ab7290b5a5d0f82a5c29d15d4b9dabba0dc9f224568751d049e80ce7)
(br 109
(pk 8 28 0x33cf6435117fad71833095d24a223a41d24d28e228a2ff19183a54ca40b39c132e8f4411144e6fe4d94ce706673b6775448ba19e9e7af4136e939329a5e17b5444867b0524e089a0e249d9c337c7d3469b67392f4485749d18e922725c57d5815daa19a5d9d670f5a97a2ee2ed7219ce163550ae24f626aea08965d13d1c0939d6e938f475aecd32599de984ac1e5c97251b108956f5198718437b51c167a64aa36ea568660d9ce19b3c8d26a3c9dfd0cf0aa2fc58c7351aeafd4f3d94ccc948b945ec94d9e36b50922a0cd40a373671e807475b9ad547266de67eac5eae9271a3a8add13ea839c49dbae1470a455b80e877c9859daf2f3f)
(br 97
(pk 8 26 0x889b3d8257a3a412d2633f333e4446651051e9d11f7cb340f059b33f22a1cd982c9a22f643819ce0cc749681058b5abd43112285e8745d8c4d4989e690587383c97037e073b668707113445ed6928081efea4cce6952498e95a2203bfa7b254fa5d9a231fc4d13c067360b45c860e9f4c258f1c09a513311a1dec1416227387b5139c3e3fa0d270b98c1e8b9483f775c37b404d282a6049982f6687d8d0d04458ed98fe0b4988c4e93f39b29db824a2662226a4c12b4465363a1)
(pk 9 27 0xf6bb6b535aea9189a450ce8a5e939444ca2e47b89c94cf3da0a992d6e3641e8f1ad497331b04ea8e919e7b16ad52549c8f54c6d3d084260f72ed5109986b075a83713915f21d29314d29eb10ddfe24bcd300feb2188d9c353ea8e19a7f053fe4c07511357e664119a9c70cb7984077c866948a1f390ce4c7b433d36714e8a5e89ce6d756f1a3d30f82bd83ea6bf0e95d6cd44e70e71ee368e2551119054c0af4620e9693ad0241774f5b3d088d1c8dc72152f49bda23331cd81867760df5542413d907a39044547019ce20e1ba846510fab05e1f1fd8ed8b0ca9329a1d47114151db9d9263fc8c3619e08180af9a051bafc692d34da015e08cf5ff2ee2b9ed18b414c21aa549846a768f1b52eb28ce0b6ac4e664b0cd75d599edc33cbc5baa9744f4729e532d25aeed980c5b4441db329c139c5135250bcc2975b82a8e7d3f)))))
(br 97
(pk 6 20 0x49867bd33636745d4f0a0b118f71c4c7523381823c7f4c1d297af0ce7cf4e84332dbf25ff85de38985eb3590f1d4c6cc27fc7f119cebb1b312af3092b1cf61344e5a02a2bb3f)
(br 92
(pk 6 23 0xa48caaeee54b39b0f8fe932182854e7016fb5ad5729a6a794dfa0896065fd1c665f9d874b1d9e2d6b3e56ece7b)
(br 85
(pk 8 32 0x1442c4d0e7eadb35302fd31fd26beaf5041bdb80c24e6dd5caa397f4f1f93d09e85d7dd35805d1bf6eac2d431356e228d471298a616a9849cea3751b8372a750302fddd7d8dc8641de984d177fa8cd21b57ba8a777289f88c06b735a0a342cebca05bedca4311c245abd61b0ca1d59cf760b7ad2741d70dd5cd97e1223a13eda78c2dbf410dc16729cea34f9284ea8e45548013ff7edc8a3dfa180d7aaf509ac0839cbec71157f6ebec0673669eb53edb4230edea39d476cc7f4993d5b8d497a1bf369f6c2d6a02a3293b)
(pk 9 33 0x142191ec6a5d8a85c9e86e23a2704fc8ba152602669f08ebb7ab861182ddc93d9b3805ec0b34ded72aed1736adfec2facf1c7a9286763c68fe0b25cf07eea7b5db3c287d6e5c3073e543aeecf51853d8d56f269f25a3833b70335af7c5aef88e8414e5c450eea2692b666603059ce118867f6b0e7338e91ad2f5e18e8622cd75134a6a382df605d2f7c886153f1c4f603410e97f495df358e7523e8f7e9afd5e8f424b4c2bb06f5538b33b3c5918d34f10180e05c26da929f6a397b942f1279701c2f1a947673f08c949a1ad6ee7e617ad46524329a3887496c98477433dde843d6d2a302d1b9e664bf83f69331fc8d0b04a1a27670259c33cf5790e0873666bf0587d7eae90c3f82f90ce4c2f0799e67ea525fd092f1c47597754bba7b5a8fa6b551c8605c07091347d416998497af39c3e99e16a6091d216918fc01b39edd48382e34a5d5817fb77c233c47d0e92d2dfca6a96a50a498cc1ceba4a14b5f25bc6a615dcfc3a47f50adf661f88cb43f8fce730bd6d55d0e97db5e3)))))))
(br 165
(br 105
(pk 9 34 0x97cbc460a699ee8e1b25e44940beeff8f7f6c7c65bad98cb4d31c1e5de783b357db1d7edb218fe0a1dd186d47a8bad9e34b18c7a5963051fd443752415b8fea21d9af3b863aa2d895781e4acf259daffd6a4bfbe5fadc358dc4565d59a5d4ec8669897df3d989d18c36a33dbabd33b30db34385ea29331a58e9f3cee93828627417bee4350f4cd589d18dd2a218bb2a492d8fd8eeaffa39580a4505747ec75bbff947505097fae86c377a6b73a9fcbb44a24649f3d08b55263fb1c247d0d82892f6a330e5e7d951c9a6af21a5e62bafb7a6125945be68fa69abced02b9bfdf414543717978b23e314526f9b2511e33173d169a6acbcad486238498a0298e3cf06e83bbe3e8a9a63b0469f28accc736519c9d812e8a8cd8ee525de875051763eb96eea221bbc314fb775887040a3fa38ed9c0d585f6f4483ddb668721cfec72f17265eadcfcd712ff0f4c8eba17a3d49d1438ac8394f023f9ae626ba516decd71205768c444275a9662b51ae825a791d74ade8546e02b976dc455e87c611e53317a3d8085e93be97b7703c862db5ebb9b1da3b5ca5beb5bbae88bc3673c34dc26a36681ebf57bfdad425d598a4c7e3b2d90715b94e8e9)
(br 95
(br 77
(pk 6 22 0x7363377cba4b6137a0e9d50bd1d37d6ac09511d20f0fc265c129b0cd7733e383a5eca1c794eb92496a3b9dd1a093b)
(br 126
(pk 8 32 0x2782b86235116abb2da2743a2e41f9b07d3644f6e8f443491cde3c832f1daf9b45d13b1ece1cf7a44f7ec716e93757f360570bc0f49d2b2b7349daa3826a925eca79f449d719e27210cc2414f9b82ba49978370cefad70cefc0ae5b249edab04f1c8d356f4d6f8f2dd2f4325e3d999d86797afd6ef5d1cba120b06624f63b5d44e0b8dcf0a31a1b3344e497b526eadaebb8f4125dcd7494167815d744941355bb9b2d814cc83cf5d59ce0cccf09bb11b9b4144ea38ed6e1d32f8c1d22bf6b04e98c73af56e8d49b5a8ea584bd6fda83697b569e4563d1396e7497b54f6870581ec63be99ab026e8fabc592c9416ead8f1d8229faa4ab37685705e861ce8d2ed71ce54ba2ea1f1a0add8e663b51c6ad9ec7adc2604ef9b1dbab930ece87637e77)
(pk 9 34 0xa89198dfad494e42f24829165ef91195e5d959308c7f2de4e172cff893b7525f570cfa89c2b2e0d94a584dabcaf1b15127b2488d7e875eb1f5c60e1ec4eba5c96a3be6e21184446152611ffbe68d4f03a4cd4725a1d1a592b2716e1d27364b21630e0b66d51bc861f4ba1c19b9b0fa4ebd63d0e493f9274719cebe4962605a10cf9dc118d0d522af5dce6f1c982873179270e756b7bb2587f9735608e8ad7a52762085150290c742f51d1a978760d909948d50ef9ef9043333dd07c6e8d0cd0ca58e6349af504ec76889c5ae430d581e8a8f8bd6eac6e0927b209520df7cfe0782dfe738140dc329ed7d2cd93bb6d44fe66da9464e6187c8289d47978c3fe8979fd1a05db6451bdb5150f9a8bb4f5fa85b7b320bd70e0fe669391897508e7053fa92c8a88cb704a8f2f118ee0d83c7542450aa97f579b226311411ce194f63a52762ff1bab0ca53f22348c73a8e9784db37f5275094b6df3fe0d8bfd3)))
(br 85
(pk 8 25 0xe53ad09d39dcd6af07b70c56f5aee03da105728749bdb8fe97a84470bdcef7e397aeb52ffda7657a0a9ec694432902053d3ea3aa3bfa49f2e3ceaa7a5c04e57e51edd8f057fabdae135092f8eec6b1fdeb4447f62bcd416d50120e629cd8eb5a8bbf572dfbfa2b6b9f87ea38fe02e57decce5395ed3bb25798fadd1caa3bece951ace6dae15d9bd06e3b579077550b556456d6a4df5ddf72afc54a4e7)
(pk 9 30 0xba0ccfc3a4952f1fedc7d59509ad5ee7763afc430fa9735a1c6388f7a97977931f4bd6b3f07f94953724fda3a492a1287d30cf43d41b595209af126660a8b9a6bebe6c243ac243e613f1fd651734ca59d377a6eb04c791ebaed9efb08b1e0b0bc67a6f1acfed09a6e63852567f50d79dcbbacb5927fb03ceb2e055dc448cebae7da90892c6849cdae2dbd065df5a847235d77dae6613058d82f11248165e6b430cf6633eeeef9cd9ac9426ea8bb748b216ea0c44a58f821a42babab7839e29711a0b54d54a9b8333f751b1d494fd0c266b77ca61c7b236399c1615b326d388362f6baca5edd2833592f22523509fa606726f639dcfdad42a716de7d91893a3dddb329f90cf276e4bb54f15d0bdb3755b84d0efba124c456ef92541118843f97b1e43296ab5a9addf6b8f84e246af3c53b95e95069709ac9ac33c777f945d9320919fc4dc14695bc4bb33d87d258751ae9f896c937599380a979d63eafa85743d4ba8cfcd69c51ebbe93fb41fa5e51acfe3a719aee5417ac26330dc9743394749adad40f47e8d51df6cf35efd767424e870921adc7c0b0409d6456e56a8a78e9d733dab2d8148975acfcd73fa84e7))))
(br 170
(br 105
(pk 9 33 0x314d86ebb35ad35c08e9074f157e235d39b06a934bd9a26a1c74e33d2f97535a8906d0dae21b3a9e85de9c712e82d438e2ba2a69b189d516e3db9b57ca4d04a6f4c55d4eabc1d8077a71c6dc531b338ed112626918edae53155d4f9363146e835e8e84682bd4e2c5afe98decd01cbd56a1dc9b3d37cdd1ec9a239ad73c1b846f74f2fd0c1b53d760cd7938e25fb5d9e050e3ff19c937b30d3ae6b29bfc050687498e90e86e695111b5574e50ece7a49bea4712b33043a2e49e98ffc249218999343e4716bf543847172ea66d998e869f1573d73b9243734a9bab0466605260cd0fae49671a4ec57270a2c4a2738cd5efb9dcba54a2d328ecd8e63d7159aece1d2665f5f22b7fb5aa181387e9919991c486eb44e81d25a6624979d914296e5a670e9596381d2553621988ecd667051563b5c0e38dd49bd520d791c4d64ef27220ef53380b54b74324bd31d7ae26a9e4b19da493225bf3b88c031c4b7736ef82a881be3c11da9)
(br 189
(pk 8 30 0x62c716de23d7f8ebb1aef9b7c78c46e5bdf45a472fd8eeabc33cf35dfd69238858feff94a1a096f7a249aec78f67af6845bb14bafa23aeb1cd29341d985eeccb7c682db6b57f482c5627adac7491c58e8212efb1e1b83a5a46216e7750914921463f66960e9049c7b101c9dc4526ff0ddb78ebba12e7700874ad21db9ac4bbf18a911ec89223bd9e9af5f270727aef88f2280e6b0e94134ac84c92a13a19883afa5b0e939bb73b18e599fab767afa521b8e96e7d0e638f7c0b5f64e0cfd30a4b6219b5da4863b2fa7b05b62cbec2eb70dc86523b2ed1c4a5a447c64935867057b444710b074907b711ca812c7b71df5)
(br 95
(br 169
(pk 7 26 0x1ce074fa4137c88d0d26bd35a910e94343af44576ff1192c0f48b01d8c6c87a1d2c50ec135dcd8736867398ee8904f3bb1c138f1e96d8088acbe5cee3788d0ec72eef99312bf5d8e20e912f77c749071a1f5a9ffb6fe9c83a6176de8b816738e54ae8450b736c73d38f1ae3a58f020de888fd335c2dd7128e222c6bae775f99d8f49926846da9513b)
(pk 9 31 0x238e39ae02d75ceebd3a1ab9b1cdfafd341ae2493d7271cd9350e039ce151b86f12ff0e7c78d237a38aeafa5958c55b78d3b301cce7bf4db50b28501d7193d11cde38078363c378900e39bd715094fd66b6f1bc7306dab5aa38de97a03ff8749a49e1cb32f330ff9394ae20b419a57a739ab4bc0743b5a86e67508e8cd8e8609b9dd424b05c9826e26a2669fa2680fb37f5b6876e90fa4c36be1aeb1ee53e0a2a677f41d3452689fd27a67c5fe24c4a9074bd33ad6af9471822d0d2972ca85c7d02bbdb1d7a26a5e2b333b39dc2d93438b3b30b4bf5d1c433d6a523b25811102be30b8efa67a757f33073fa64b826299ca4544139c827a682736bd1566b5d2e7c851363899ccc3312b4d71343e87229cd8a4155abd679487139d8f1feb58e755e1364e43d459118a19c1aee87510f914924b0210448f8ea1d8ebd432f58d042d4293209d91c444cf3dc135add2389d2192455f223c16936923))
(pk 8 30 0xabdff1dbb866d75a93238b5d42bb498e90cc54f4330b35a1c926367c10cd9c633333ad91c5485a66c669d99162a01777198dfe7f8974bbb7eb44b613ab2a00f4e9857637ae17f7653f2d76d504f7b308c15c84bf4d05778f4f8b4166b2772b08c56dabbefe9e222939ac279e73ba81667096a4ce0599c8cf4d3685daebf274ba84cbabf49d096d6847e3db8567511fff641aec894ddf23a422eb72df1e4bff49c71238858b75effa1ac94fea338e95080a435bffecc08bab49edf9cd99a2e69578fa12822ead1e39ec7970e38e32cd6e2d4308f5cc7a908d270b15f15c3672388999ffd1df05add690f6619c9baac9657acd1d24bbe847139fd312e9e8d5ae9bdda175c5048602bed10476ee77593b))))
(br 105
(br 180
(br 159
(pk 8 23 0x752495fd593dbade877358f6542a7b8f42bf366925b1a081f5a9215b326170ef4375acd0fa087524963b631263a4ab569c59e5d19f26c66962134aaddfd35b5a88ef4cb70e31c41dcb41bb147e2a4935ac82f26deceb74bd3a66155b88ec682cf1da4ece97a6cd7f5486772ffac86c56028e23acf250a12417aae9cd90d6ed6a24e79ec54747ff67fa4ccf48a9c59ea7adcd63b8e29338d58e226b1d7e471677dad0fcc6b52433c7115e79fe43fa6d63591c48f7c9145b9f1e9caa7976d589ad52a47a0ad21f49204c68e2134ce710a9d232dc94569312874bab53ca98cfc2dd5132dfec838e6b24ce926ce032f)
(pk 8 30 0x6a98eb5d53569ecd0dc266be333c5f13301c3e533565e131c402d64d8b5f88e9ae4d1d225151d0ca2f05bae3a736d5b73f0249bb75db5c75652f0bd9c1526cc4cd24b73587d7a1d20267158eb9dcec3a97e380462b5e75e92d177562a3b6bb9424ce2b0f94c8b270cebc2a8e269416799cb73a493da90941c63884d5202471736471b76b514cbcce248996f173598cec864713ac71ffd8af6a99c2f33248ec740f0e90a10c660e92b6e5b9d94924131c474bd7b04666bd4bfac9ee0c996e7da4aea2e52436bb55057a1d23a24c9f5))
(br 139
(pk 8 36 0xee188dcbead6b52edcb5436a362a7bd33311cebba4a34512f01efa1ba986604459315a206b4673442f7a69f4372a0c257a1890ccd4f7a64539b5ebce830929a4c8c30edfec39b3437871c1d6e0e24dff837511277d97a48434945ce6dd5f26293069c6e54f5c59662a4ba212e543c9c4349a1c7c298dc924d2f437219140724866d5317cbaba21226853d32f4c60aee5315d4ce08a3255e96639aec49c8d264ab894e9e53fa8953d7f8086bf6662b091373c514313506bbb950e824904c9a4e0ace2faabf9a4cd77412280e49e5eea49e1c9604935ba4c3b709a2f0e7ef9dcdbc25fe5fa4d3dbd37a44cfb2a5f50c3e6b35aa7cd6a042f255900a7a6721e8c5493bfcac6b513619c97a4d89a453aa7eee1798a2a6a5fa8f964e8e08ee223ba924a6fb259d)
(pk 9 35 0x3546339b54b227263dad3576f24ef41d23729ece530107a734cf19ad27448a9f24cab55f37d28a9849ab0e499598cfc3e5d93426b15fee5010cd9d7e49a4db85433b73a5115729fe4adb09aee4c07662d5bb9dc920ad990c03278e04c9a1c77c4c771588f0cdf327126335a877f5c893e77ff39de9e199276e3a45a356b2dc93d573b9ada493e539dc0b1c723dc9e30e8f9ca722687c756e1bb35e9a7fa80bef4564d6ee56386ecd7a6027e3e45a73261fbd729278c076611d4659b354f390e97280b185126cf1dbd4fba9a5fd595d97746cf4716baa597d33827caf4cc6a33f1511e1525cf81e311202d1c6e49b59f24d37489b6e198fcce877a5ba40f42eb8849ad066187f3417a49fe675b8483891623c6f4bf1cc60ad9a2e3f02b97ebd84797a4dcb4411f1a4c3e26f50ff5b474bd3703c549326b343e49515b9d820e4b43782bd5135a3d333d24d24966313949bfdfd316dc5663e51aefc5bb5e3808b5f267a60e3e2c779d9c67219d233182a888c4d75fb)))
(br 159
(pk 8 29 0x339f39ee7a87a67ab38c1d27a63f2a45837c77f564d5a3065139796454d4933b0fd26f649947aa7a72f356deec12938f45aa43b63b3ce6cce9219e14fcff155a521f098ed38a3d0adbb1e5c2d52d543d33d414e2ccefe925276b52b0131cc711e0205c4d5af9b25b62cd32763c25389184cc74e901c3e63cbc12c770cf4fe4127b933d3be8b493c9a716529763cabfa178b52826dc7b498e24997e4a136a8aa274bad008d8ce02f0c9a6b5b23b16ce253cee7a66c5855ed2e4bbd248e7639d)
(pk 9 24 0x35c776d5268e28d934105bfcc54715d85e52296ba547a244529c5c8e2138e4682c4f17e9fc862a28a9f8e88d1d212a4c7496ca909d8e198bc1d374f93a0e90b39b074a182638926d75249a9cbc20b5d9cccba2f5f948e7471be8451bc7faef924a35424b5d1d2909a57fa594bca4ec39b3f39b439346bdb1ebd1d5d2e1c7133839c756848fdaa1fc998fd74e2544712a933484926ce736af2388db14cc11c7309d269c4e6c84e95fded8f332682689066927e162eada11178e2041162d3383d62c71170d2733999276291ebd2fc0b5c7b3a3fc719e67fd0f78ebe86eaf21aec1682d753783fa693ae18e8f891c46dfd7cb1e1b90d76a113c164925afa53523b230ce4d6bb5aad3541e82ba26e4c2f31c681295482a3a4a6bb4bcbb521b85e876e736a173b97638b3c15b7074ebb9dd2e137f571299d0e73b3d96e11ee6cceb2268ed4293014963c7c31bdc6a4e26b1e39dae9c5423b39b0fa1ca48e274a604c68585)))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3.result
