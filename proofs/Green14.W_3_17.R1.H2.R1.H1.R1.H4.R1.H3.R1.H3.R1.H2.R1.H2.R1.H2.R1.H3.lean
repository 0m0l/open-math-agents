import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3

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

private def cellTable : Nat := 0x4001ee00188799e58005dc002c8f1bc4791e1800304000e2001bb000f13baee4003d8edbb4779d98005c1d875cefbad0005b80027c00052002030000f3a2e84003fce7b9d000f039ae61d272e001aa729c93a6e44002e4e3b8c751c53aae21e070e000a3000e8382e040014cdfb7d0007d37ade40033e001cf000e9372dc400384dbb6c6e9b5800574000fcd9b646d1b1800501b06bcddb5d00097800371ac6ae0003d0001a800131a869cd4b4d00010800119a468e0021c689a18006f9a067cd2b3d000d433ace4003b2001a2669998005999865ccdb2c6a99535aca1c264e0011300071322c840019200067000138000418c62e002246298980088400000c3b0c6218531ac24000a2001e660981306c04001f0bfafc6397d8004397c5ecc7af50004e8006e4002bcbbaec5e1758005a1745ccbcae5000f4800699705be0006c5b96d8004f96c5ae00059000278000e16859cb4acd000d62cab24003ba001ae589618006396057cb1abc5a95d80043400128adab50006a2b2ac40001a00219000fb2aaaa15654e001f3000152a2a815253e0006e5394d8006514c52e00096529498001a400380a3a8c521452aea215c50cb8a84649418003b40018c9fa7d000a98005693c4ec9ea7500045800631384de000884d935800329344ce000550008f2629840011897a5d000b525a961324ac9ca55000c58005292849e0020d000f524a924001ca002270010d2429040002a0003b001038000391c46c8ea344791923e8c40006c8ba2c489152468a40040889a25000482228840037a001c84390d21e864002dc85a1449909800564001d483a0c421052528240034200077000128001a9003fe0005700017800070fc3ec7e9f43f8f92027c1023de001863d8f5800614002ea0019a3c8f1800730f03bc799dc3d0ed8003cc003320005b0002f1d2740ea39e0004500108800728e438c729c50006c1c2700e637c759bd0005d800658dc36c6e9b43b0d98002d4002d86b9ad000578005e8d434e00157000558002b0d033c6899c348cd1aa660d832c81994500c98003fc002c20007b000f88001040000a0022d0000b182600c22fe001ee2f8bd800778bc2ec61974310b918a5c4003885b96c318b518e5a4001c2000610003c1625840029c5795d0005f15a560b22ac59955000a1800264001645394c2a0a580060c00092001d4288a114650400126002150000c13a4e4000c44d935000411324c09e25c4f92d0007a12a4a0a424c54925000548004d89023e001162388d80023c003f2001d70002180085c0001600006218858008a88420e0001300004102400821fc438fd001090fa3e0881ec448f422879800218781dc458ed000ce0ea3a400266000a41c8710e63808c1be0017f000bc0da3640010200201000ed0d2344000b8338cc1a8650d63240017a00073000328000cc003f6002281785d0be2e4000582d8b4180598007905815c308ac188550c62a40029200146148510a62806e13c4889d000688003384c12e00181000428006cc003602388c120450922204a10e000e9000a6082204001a600193000d28002c03c0ec1e8740f83907e1c0420de000b900062800640340ce001100c83106a184002c6000da0b82d05e164000ea000300a8298007f02809e000cc098258002682408e000a10003e0421002207e000c3000be80071c003e80d8350002980083c000940b82d0001f80082c00444098240501102a084004100781c0600d0320601c02e001b5000db0120400a01c0e80c078050560203600c2680432001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x4020200500000000000000000000000000000000, 0x4105d540a01000000000000000000000000000000) ∧
    ClosedState 279 (0x10020200501000000000000000000000000000000, 0x4505d540a00000000000000000000000000000000) ∧
    ClosedState 279 (0x10020200500040000000000000000000000000000, 0x4505d540a01000000000000000000000000000000) ∧
    ClosedState 279 (0x10020200500001000000000000000000000000000, 0x4505d540a01040000000000000000000000000000) :=
⟨(br 114
(br 137
(br 112
(br 127
(pk 8 26 0x2af2d0aaec76935e6a6b18af354bb1d8742bc41b720af5b9159c013ce0ee79ad7a5296397a845ea7ee37e398a60bccbfb63a0d90aaee754d4b0be3318a62216f17dab4283a0669be4d7509fd44d598e22ed6e73aecad024a6eb863d686dce49d0d9449428ad6568a59c3e35eaf4b794a4d6027cafd2ac60f99d55712af534e4abf19f92626647a24360fafeaf96a9762e96523f0658d2a54c796af5f80e527399d8121e956307d4379836674a8a64aaec5463d7f9d7b)
(pk 8 29 0x9255e1679cfe9307c27736f30fc285d659d624f142acaf6af2280cf53387dc814320862c1c6bf42444b2cda13f9ffd8fea4fc14195e9fc037102503479b0252933ce139f6469a1abed957d697f2a110514c39abc70e3aad5b041e2afd2dc91c29d7c80b0a755578e96cd523c93429a9a7f7341d0a917322888ec03297b604bef75e819140329605d783258af57e17f50a6e40860f158ca7025e55ae296ea55e31b98a0f832f6d2509ca5cea84eda3883b9a6854fe3655b8a9854ea8b4541cfe6b3ab26059aa092384e75830888a63213186e5bab0211e86fc3f7f04cb8035255fd6ee5060df90a6a6e7a06dcafc197ccb122de60a72d7a83820e6cbc8555e398bbb0fb7f0a68a7dc13d71917c836f6e5ce83ae676c7b79415f96ce6f6cb83b067dc9a4aadcf))
(br 105
(pk 8 24 0x6a8abefdf60190f7255ef69304d04ab4b5ecec63b713f09e56e22a8ab2d9c679535af4274a110fe7ee5a98bab52a0c9cde44e1c9de0435422cf1410fbf3709c19098277314c16caad8ef831484e3a21e965538a95ec01c0ceb73319acf68e8f338a29cbaf09c1918f2d85315a9566b025a19cb6b48352a4e24e72443543566a96888e8727e7b318530ea0cb6e2b2a3cce7a251108d6f545bf26897ec28eb45119eb641259ea8855a14da25479957a3857123d2cfe3613e0d2ae390e6b1daf3290dc1)
(br 84
(pk 9 27 0xcfd04e7337032e57e2d7ddb0f6f954c4af2a4ea065f55729478efe22bedf714141dc75dfd954aba0864867d734193c833e6ef5b0b7577df2017e62150aec06556fea652824779859e757def6dc45a0493cb62c3fabc43c43c8d68195d8a626064360533858dcf98e4dd64b60b5790f1302b9821fadf052af2db951221bc1829ca9720d05f5031d9ed8555e222350baa556355e479faed2a3a1cd1829ad5786c7a7cc2128d2bf37959aca080cd6066ae04a6412b0f0091b0ca3d08d68a25aeaa9001abca52a9339a0c73e429a09d46ead20fdeb04e9388720e7e1652aa1128c6c6e21ce4ef3f01c9395409118a9d6f987aaba3cabec85b2d55d45066721d071ba54959921eb3522aeaa53d3849fccb6730a6a53f4167854aac2ab2cfd7cd63715a64841b3ea3ad13118e60f8643ab3771418ff2391ffd85705e53e9d87ee614fd1d33c027714df8ce44bf95357eaf157affe8e4eceead52280486365b19d5796de54a90e679d8b06c16bbcace6bf24e24ed6e3aafbb04f77111d5dc18ce2127f06f28e7765dfd20c4e419d8ef131e5bbd5f04d65096b0af9a1d86ac1df9065c07dca087514b650c1832c4a551771d48772a115f84eaf377f)
(pk 9 31 0x832fd2d57a299e5d2a0f90c1d3b28548459c9e60a6a1fa07107e8d84c3b41a592fe8adc26432dbca82f650aaf1610f968aabd05e5c8577606be5d0951f0ebf0885f33eac33790d832735e8b6736042df629af8a62c42fdb3025c2855ef315ed851af3fa4a934109a439cca69cde4f6588e67e09c1630fe943544ff429859f4e57614c826a9b81b7f1755e3fbf2546f2cf6de58c74b44b2feedfdf6e68f87176017cfca35c104e7e338986d579b89919c8a9af5ec873ceebc73bb291559cd032c7c385a1b4bbcc27176f679c8c551b098ffca3913252abdfdc4f432bd94a8729608f65a3fbffa229271fe58d535fd3d9486c6edfea836abdf6730a228fc273f8d52d0a6953d8e7420f8dcf3a899c74553935942156c1bb39ed90bbcc67f07ded9273bcbb37514a8b4580a2c27831f68277b97343683432086dd58437796f91dc526ea9de1d3d957f354d5d84d56853634aa09d4e61b418296f8eeb))))
(br 127
(br 161
(br 108
(pk 7 21 0x952a82f3e4fca8b266ba670bdcab54a6a00fff9fa68f1eef6b0aa65e1529e21348f0af1536a1655c54e242b0535a114b3ab4e40f220af05547c7cf9afc85f7fc426a654a7393cc2f6cef6530be0e0a07ab59ebca7e06479b785e03dcd1ad25bf2e5fbadcfc578a44c272f3a27a8fe7c6bbd1e704efcac5f97955d82e5c1)
(pk 9 37 0xbcbbdb21dfe79c87bedacb13f8f0e137aa4f45af286607e8a3cc07d7ad689536942f2cfb6703e564babdcb881e0af0f84c5089a94a7756fc3597a89e709948a8fbdaaaaaf02fbf9955e07dde5a23aaf078ac96ce17438032afa5178ac277244992a9ce15481604c775b9b6839077201b3d387057181281f933d15aaf21d4ade0d4a98b4fe3ef2d77b027bd4207876d48ac0f5eaaf50cf87c092afa54f03e47c4b2325e9f5d0243e2c154b832f56a35bf24d827945655e1f09d052eec2e1423cb804f6a88f97822f55e07a2456677f89a212fe13466bd2fd3cf509a8cf511cba649ea155ece8fe2389a19bde11e269ab41f48abe4752cb077b93715afc77fd8d7bfd8cd46372aa73e357420a33b7a394653c13c10b9ad3e43d34a7eb1c9d65ee9d6160acaf2e35e8933aebff89fe012957e1de5e81816af2790e476af9cb5f2e528061908fabcef21cb435f4204dfe5f442ebd3fafcac0acbd28580609bc5eb0407b3913f))
(br 112
(br 108
(pk 8 23 0x13ea174e4fba7509544f31b7b754cf5af82911279e9099e8640f04db2755ce1098435b0bdd68f6fbc2ad49371c67b614b553363d204d6cf5035347b223f057558d7981ece33d7b03d79ab503754ced7c8ec6c724d5a6c79ac63c87a9a8182bfcc723926d52a616d85367f8821619503cc75909a2bce1c59ea2cd96b28a818565e5247a136dc884d0b794d4aaf576238dbca2f0b2ccf82cac7b615c9ed26378583cbb6a40ce60fa8a9a4b95179d82681ee26174ea105cab9d397ae31d)
(br 164
(pk 8 28 0x2ac0be470e04f92d73a9f0abef3db2b4b5ecfbe4c1bcf487858037256f9446c96689e4f9976706c2d2e560d8fd815532124e54b2f531d4d099842d5a2217727b73b799e48e462b00cbc1d293dd082a398ac04da773aebec967d526473ce6720fe5bcf2d611c74e1c2688a9a3f0825d510fde81ab42fea0f45ef9f9734172c7f5e60aeb7352d4d1daadcde638584d36dd57a88eb8e61fa5a3c5f261740e7c1b494d5809fbdcd110bd2b3e81ab42fea2a99fc81658ff5e65af2bd4db754de23af54eaf28aaf098cd7cd3ec0acb9a50cb293d4fcff35e17970bb39d78525aa722d5e9ad330749f2effcf3d4030bc5557a545784c5b5cb28381b7f4b5ed5e10d69ac7ef709)
(pk 8 27 0xabc21f5799dfc5e674a49673d9a0c92ecbac2692e5472a4c6d6fe07c7a5910b5d540cd5c1570941c067a9eafe76d3e049add39785e2b676843f7b0cad7c675428e2ee4dfe2bcb11099d4ab18bc19514b15a4a0184e9fad02ae59fd766b2904eedb5f56d08197b24ecaaf223d684d62b4983a2587dfc7ee74d766aaf0b51c32807c4e37a3d5547b134de471588b897791c856ddb99a828b99e8b54409051dbbbf2723949faa4a223df578fe3fddcb25aedbec88cbc96bb2ec1e25978ec7fc0aeda9767f59177333d2cbfa933d03d9c3e1f7dd8285a01cb3509a55ed66f0e83b25b216226dc7982f0f9e52e96abd766b24d9ce4151c4b6a2af7f35a5ac806fbc2f891c472cdc6e2a25c01fa80ad4885d44bcde7f4d)))
(br 182
(br 63
(pk 9 25 0x755ccd456e82d4ced9a040fbaae67607ffc01e8499ca81f79cb2261bddafcb3443f04eecac4559a59ae4b5b87fc49e2914e84bc21e84ce76c6a948a5ece5e5065942ad4555645a26705f42190ecced7c36bb7f211a972feaf14a4576157a399146d9e2b1f99c7fabc679617523f99d1755e537e529a9d0b0214a6aeeaa29159d12297fa3cdb3b6d4c9558a4d5792a54d2c7355e3d029586e2be2047367bf8364552c0876de707c365ed4d9e67591cc292d505bb135af294db1f99cfe2a6962bbd0bd2dd5665105f0d294a5c95757534643e1c7feac53c9ed2ce4ce2b5f812bcd067ca145cf4821552bcb899d08fb6d7ec6ef094b42065daaed8155c5247c6bc848d85ace4cc23f579cd441e19d815115b3dd51ee8577152c03cef52452eeaa3ccc26714cbb511590ebcc5a2eabd0562450a67e410a7ea1f0955b63dec0ff21fa4c061f85341bd053c6174b4179459f19c14c1e9527d3467534298b2c856f)
(br 77
(pk 9 24 0xad389fcb492ddb185adb240ac4b258d5e6a6abc84a19607cbca52e5916bc5af55e36bb2d16bd9cf2978a417dec67e06cb5e5055f99c7fd506ccebb3b60dd914c14cf6bcdacf216b94135a97ec7309c3b1b05453de961adccbc0b5794b8c138e629a2ca8e6590a7e09c2f025cc7e1f1d523e4b1d8a60f8fefc50a2ca82aaf471fca727a28533de048fc8e819c829dece0eda05cd950d912d60c828fceaa259c1f2b5afd09afe3340a39de756af210388f55e2e7fd9bd1fcf784df6e6b02424ed8bb329cefc8a965ef2942c0acb50e7195203f2cdc0b554d75e8209adb7def2b9afb636b2253e8ab21309d2c6eabe45178502afc2613bca167fd614db1e49a5f89afbd4d1690ee6aec2731b5494153d90ee65d8ea28f60ee0542675f8508ef67e363dcd5da78ef2edec597e1b9f295ea97f659821f8b87ed8f1df253de3547b67056b6f)
(br 91
(pk 9 29 0x563f098bbac3615e30be7a8bed7e6f4b2541f673adf7579cd9eeaaccb1129b5317a251eb158299da9564538114b38ad52c6e2a52afbac56fe37df876d42fabca19609a7ffdec67236148a70423d13025ce41b673533c8e822ea452b1710192f21297aa71abca17f0bdf94a5142684a1b2763ffd82c6c7b3cb2b4a13bc7a3e559e44507c4cef4bff03ee5427fa9a3a0ec9497c48e71a503eb2a156ac4a304b43b078561b03c5a3b7915b8dcedb198cba55448ade0da66abd2ca1278748be5f78434d053929450ec63f2f02af614de55781f7e0fe2b922a4c93d1707baa7245f2e26f63cf60617ab4fb01f76cbcb4366f355f82f3b6b1952fcb12e254764a0a637ea9f672168da4ace0781f2297b8d5e510a62f8c6f7d8b41f3923b53411bcad57cbbccad3f9093f93c7e0a7ffd68195aded4c33aafeb529a8bd032e51094172c3f56c50edf99294a0a8a6bcf18735af3bbd)
(pk 8 22 0x5faec2e82a50903e5a6f2663f948667339556a15db536b510bd5e175de786c14fe14d4b3dcd3ce078127ded61b266abc3f95635e4cd4a0f85dd957b7976c0ac4525cbb0a5299c0f55e8227985790cd902342fe2d0d9cd441937829852c414cfea4fc58bca00cfbc4e8223eb37957e29950f414de00dad5b093f844b8a15af5d80e2e1f226af2f33c0fcb54520f6048c9f957fb509cc2f2ada9913578374a302a6c9810bd6013d3ca55b9052f0bdcc0aebc6c0efb69ead2afa50b3fe54299bc2e6d957d54c998530a9fc0975ba4c87f221e08deef0dcabe839ed8520f42ffeb3fd04b5e93032db3ce3f33e7c5))))
(br 91
(br 210
(pk 9 25 0x7f3ace629acc56c6f9dfb5360557829825bd0ee94bf7bc2fa68953ba10b8562955b893ca4767e00c178aa53c8a6a1153ce50e30078a6eb7cd4d52debdec0acc2fe2758bd6237b47d14fce357d107e957f5981e895f94a89db14453bd053b2917532f5622b6f5a9acc57c48a37c128b92f0fd16af0fc29a2974787633c19929c84e6c79eceadf8dbacf21b75a86ab71229706de5054dc08f39ece29d6279c61e073f33e89e45ae6947aa67d34ef29b031fd4dfb19c6c7ba133ce7142d099e782759f9f6728379a90fc1e3cede291fb5b268101af4c77106faefc2680279cd40f4519e87c3607e5512e69fc5d145676ad09c67a1f452d33da68675ed446e8a933509c567e0ec531d0298997b7fe7ae690f0b37dfa9a1d455251438fb7b55e49afbc5a9509c87a2b38ad67a505744f6cb4ff675f7903169f9e59ca34d7209a59a690e2914e0cb)
(pk 9 26 0x1ae8a3da3c032950b56a53b6675f387eec79ff9e6a2b0e3eadc0955f6467d97faaf5284a0016ac52f2a5b35755ecca3288f04b65156ed593364530eda97bc595259cf176a6b2b02048a85cbff983744328250a9173c3d3dec09a908abec99ffe173f0f40320a388543c4bfad07e1ccfecd1569558db02ff338379e953b66a07ad789383e454cda9b023b3503d2a1b79ccf33afc299a802f988fa547e0f8ac568b9d8ad4a14ce600acaf9a54f781c3674ede3c357946856255f8c2ef57cda993311f3de79d8cb1148da28ac55656f9baacf0d9a9973780e8c93cfc3fbf353b30fdc48f5797e73598fcec2e2b6a623eabc76128cca8e170c87a732fd49db4797867d903c6ec6f2731cc361e9631e65914c567841f3b1191bbf31f588786c7f142e5e590c87ef78593f3b75b50ee5424a1fb21d8a655479bd581064f9971ccfc67eb0bb78d4e60f2cbec0fa133cce3f8a75caa90ac36596703ce6a55fd5e2c83c5caa23efbc0787dcd2921e95082776401226552676d4aabefcbf7203da912b28745228e6854a14d7a1656591bafc878ba542f578fc175558b3cb7f))
(br 196
(br 84
(pk 8 22 0x5d559714d480f3f0b90ab42e2af281fcf3af730b958d65ec0a94e6caa29558d82992aa4ce3f45173b3af294560446ecaac2b17358d79faeeaf1146c93819732af2f794d59ee6b57c0f35afd810371449959f99c21abcabf88bc441d4f849abe1381e7335dd8d607a9228aa3c3f04d1a9bbc94debd5a932fc533b3af67117de0c8de7fbbe28fb3b1613ce542275f8820f1ccb4aac66128ab6937819928c0ad7aabd5f1abe3303d87853552ab03cde7e165f826c10b007eeec8c9f33b065abe5c413f79c1b8530b75e7635973ce713f1afac2ecea557d9)
(pk 8 21 0x3f6d5b279cef0eefc6eeb7de2f1e41ba584d5e44bcb2c7fd97580279cb37e27027821db9bcabf75b52fca5e555fcd0e652e6b5e92d9794ef4b355f9b6c62f2c493dd95784ef098109cb11552709bde2845b64268a3f14dd967ca177946a9e7967bc79f0206efc54c6e35579874ef2cf94a4f38fe121dc486e277587cbccd5f79c40d2afc5ea124f7eeb465033ead12c09ef1aa1394d721f05e5dde8a1bbaf09eec597beaf1a6efca755c409fb5889964b3725f5af3604f7876974a3d88f2e8417523ab7f2d76299e50a62cf6e09818a0dafeaf952fdde896f3959ae7ab1b9542da55aaa11d84e509c836ef0372a89593ef3f535ec2f4098c298269f84e735290e4f79710240156c0c73d53aa5a0d9d61f509e453710b5e6bd56a9409713d1ef1a4a6d84e00a4e1faaf79c95791367))
(pk 9 29 0x5bf177422d1a83c73e41d83e086a7fa4de7cca4dea107c195dfdd90fcce07f5876f9c57c3fd2bb4787a09a0a6a7329571fa087e1554520f81ef21b1e6c9dab57021bc33ab8320799c3d6657586c7e5643a92af8c7a649e3b3cebf21ea11aaff07c21d4f9209f9bd8c374467a0d90048f75a888aef5300fb2a51d9de00bad8cde1b05b31f3bc9a8aec9076f2ae76ccaf99570ab1104b13cf64141249b88d4ec16ca75ca87cc6cba0ec682557354576d7793505424b2b12cd287b5787e8200e0e1fd2b9abb05332a90f58159baf11e83571c8a877a9b241950a63bc15ffe629fe8279cb12c96aaf3035aafb63ad0328214df35f8ed42d7c7e07c3d722cd4244bf7282a55a1af06426aec761e948e62accb139b1b8ab504066f0849372a68b432b185338a3d67a46381201a796647b530a642548a8eb2fe42914c252f))))))
(br 117
(br 151
(pk 9 26 0x16bcfcfe2e0a7a0403d93fe2915cc0f1a9a1e175b074b3799d3afd0e21d9d07506e1c93496a9c39ab041d48f8a978e4871aa830254b651cc5f4d0bc294d1d887b9130fee40317826c12190ee22dfb0062f118ab7d67ffd48282c0c1b9a355762f3aaca93d09a674ce0782fabec9354d75e135f93dbede2d87e1564f4939454d90520de9eade58fcca31e614cf5c64149487156a696c825b3c3a24b844f4fc3f4642740acd879fc2a23e2d972f1f643df79bc7782411383448b5cd3a98120a9a23a7a50a77a7d8510da98b8577a0a5e7d9dd7acfd60acbc15a38239c4bdb23cebe69d652879bc7ce0a320b64b28cba887b38ee2cf829f5179d51da4b1909a0fe12b3cd2cdda893f0474599f057dad942b3122dda75f88cf34eb827a9685a2abb510bc57f8f27e24179f0a17da723364de2998d147dfde0a5e82e41dc9415b2ed81dc64fd141b5d651aa3d6f38205bb09bce8e4aa73ffe50b9d2dbddd)
(br 163
(pk 9 26 0x2942df2c917bfc2a49a1def62f2249deada1799c03495eafbc19bacf477926af05eaf4b11479bef5e1efc0f7359e9d693cf8ce9f0af33a9aeb7f9f9b1e43a28532d9530ee224f0a8133e55f24354bcdf7790e5dad8af592b0bc172f7bebc15f6c929f6f27dd45d2339bca2b3546f46c66abdb4252cceba83a661524978ec2f897de37ddb9a593bd1237c9177945e3b73576838c892f56935696838bd9e9aa89424d7eeb9abb7df57857a18c7152532338b9f94e14dc42ae69bf2d9e8a72f9f24892dee6ba8382a5e14c86e724965debb223a12e4cf9d43339d42339175e6d9622f2d90ed4de50895ff675a94c3c27155714e1aa2a562feaf83259331338aced207f330914ce3954939c3bdb75ec6d2f9971333ca877de17f342f49c8b0775e2667dbb8ef57df85e9683d3757cdf7d83364a421bbbab9)
(br 169
(pk 8 21 0x49abdd7a8faaaf692316d9179ea43a49585ee700ff9499d5e579818a6f36816abf9e15eb9926092709646e60c74b23ce82ebd06bf464babcf2de9de21e738a0b4f57dd9228a17cb75e1e755e5a8a8dfc7f3d6af5910ff60aff80404a0873248c9e85592d2b22bc56e52a31e639da6e2fd64dcb2e66f29b5786e8c83a241ed3ec4d842f7daaf11ba5d7f88eaf15ef615e1d953ed7abf18f098d5379ed752a0f)
(br 109
(pk 9 31 0xb67c15ff67f4913e6ee1c87ae9f6e4cf7e14cf511d2b4b7dc542751879b9de0783e5399ce7095103e2649ba497b0a6bfabc9e49bd2c98f064677321c73e503c96b5e41bd9d4f29af3ec3e7dc487db98333dfbc268af43c419ba34ccfc6fd5f070299f957a0cde0814c3783826707ce474131cbf867f509a2d713dfd90705af8abcdcf6a25787f8355cef07c29b530c8f5fb55e8c837379c5fa5b3ed27c3a753bd04879197f25b512a20f84cd9cae5470e1ccb17bf0e93ced832bd21e15d9a7b0ae55a702413aa2564abe0c8374191d656292c479b3cf8754487a093fae52caa29ded7d815eb6f34e2373aaf532a6a487e299c7aa7b4b21e8a0a71e676c5c2be0a24bfa24385799d420f8e816dfbaa77a3247b6a9a1d45673cee6a8ca86e7f5e6bd449d5d3b95255eba7f4811ffd40f16bca3f9093300ca2193bc8db57a8ac08ef7329ff0e6bf3bce5fe56464592f29ea1d4975b409cc494aaf4a8eb8794e4ff35191187f7f4473da1cdf913d39b9a1f1af2f)
(br 103
(pk 9 36 0x1d631023f8f543fad33604bf8c92de724ff7064cdd6df2af9e746612d214c6bde52196276c5deacea6a24990fbfc97b544761e5599921e58f283f2fa76040fb6d123b133f525bcff37b611fd6bf61ed2df0d57de1ab1e630d53965913396f3a243c3d34bfff1d893d16d3487d7b578fb55e99b020fa8955b4f3aaebd69198fe3f15b4084c3fc086f7fcd144eeb32c29bd41f60497f6ea12e65b57a6d96221e8f10be73cee692cc7c243365325c1c2990ed4cedb48b81327a25dfb6b1b9a76c33690a6e71f33fbfc1f15b9d557a66738645eba8fbbf373e6558a229bb63ae917e6e75f507c19534bf41d331a4feaf172f157a48be5985742641c648f21baf6048c5c19535647631cb677fa8c50674190eb283e7e46bd1da8afc5ff65b3ec2707258bdcd5121bdb6d065121315604af59d20dd429bfced8ba2a93ac5e3b3ab7cb65522ebe2ddd29bd5690bf6906f5735b517021d9eb0676d4525b54c1)
(pk 8 26 0x2968b693303d7aeb7399de15a33aa0dd518f4b35f14c93aea4af34567fb8f3158a5fd8ce6d5e71f881e148a77aa25ff58e60087724f3aaf2f05e331fff86e9397e92672e17acba957acbac0f604eaa2837f9272d8bfe6597b0fe28479e3528ec578cefdaeb9acf5ff7e5b6f925ec777539a925e6f459615afc8715355ea204ee2bc76527b03cb6832fca4c717b6bc938ec0f3dc79be70423cceb2c558eb5783e9293c298fe8beace5b7f85d4e04a8b02822f959f092c25bebd7b6fbcfd45042a33a937a55071e7296bea2d0207a0ec0e7a39979ec74a50a6ba2bd798ed14f68303faf25a2aea55067b4975f9423415903dd73efb55e7b4a86f2d74269bce1c828724e29cbdd7bcb4d))))))
(br 112
(br 101
(pk 6 31 0xe3885b54207b5ce6f6de5f69517ab51576960ef139d26818af1acf8bf22351aabcd4d0e855cc186abda0948ec5a6175ea2cf)
(br 123
(pk 9 27 0x106a3d6bcdc9cc5e6f1cc0d2a2bc727f07e03bcc8846b483a204d59c59fae39638545a3916e3185c5ec2e3fbef73e4c62d39aa667abb24d1c75faaa991c030ab1af45e47a593cc337cdca063a9f2595af655ee43aab87a2f25a39adead7c191579eb6688c32b273b953d59ea3a4245421ad0b5edae0aebe477f088ef8d08e74d6abd06355d7bd6edd6617de6d9277ccd41382bd4b85a6b260eb873ad26a4051d796062af171d7aa4cf66b3e0a8bd9e8b52652448947118525c2f57f5baf23d7a1e1e58e1fd46b9e8831b29a2387350a9108dd9425ee69a4f8f61576537c906f2baf3d2917107f39e0fd4d09cb4a45d0744cf5db6c2d2202d5ec0a59ab593d42ec255f8c6ca4abd2fc95783e2e5e7915d106c06bb7255e3aeaf1b0bd1294b5da3c5212712282bbd2d4b9f53484a170e6140c6a3a759ea56fbc87ed92dbc964b2f2a5f8a6b91d714b309dbc61fe7cbd150af185c88d5c82aa51856084ad67092906457986b439052f399bcd59eab5ac1b725351d394727c848ef3a359857e72f627cb4f2a4a2b3ac746dce9c3a3ccad613780ae7eb5cca982ad4ebd7e6172351344f96910d465e36453)
(br 99
(pk 6 24 0x7101c93b39caed06a6af36beeab5c5fd08a854facbfcf42699ebac748bca08eb44c22d75ecf)
(pk 9 32 0x1eb7e96fbdc8533efb29f15bcb8b5c6aab4aa6ad0847d968af7342b28ebae15362050701b2d14dce8e5cea2c0d77d536c05a13f832155f9db175d9aa594502970184d0eae6f3029b5efc6ac91d6ea0a0191e629a555ae758e3383c759292a1f8a62ecf50f315e0bc59ecb2155e1b55bb38557a8a722f6ba0e90250f54268b9b62d1aa39bcd76e32628454936d95797f26e525a8170acf5ca59db7de9556b5c2a14d2540dc4e6078e64e9a53400fef1aa92a683ee4d8f7115e39671cc8103eea13577063a99c4fb3ca85faf92a03595e906a5760a55e63a85191db6d85e2ad47401a7c134acdb0acb57f048b3c1533d36c5b9e0a475085340dd7a499cfbc3f2245b1429a0c2d298216c79e7baf17aaf4b2c90d0303dd6ab9b696138530ab9d7aa128f34f93cc5640dea14cdb75e87a0c29ea9f4111f448c7a4c568307c0f921b653240f15367a1540c5a9307d12834d0c2a79a0541dd8cf5f3498284e5d76a112cbbd5b6d52a3a3ccf93f05d4179f0a60a69f837ede03a00cfbe843aabc19724fca910241d82178ab3d12ea3b170fc5d7abb714b5a773a3b83295340f23d1))))
(br 97
(br 172
(pk 8 28 0x4615e01aaf40c52fedfb2928c90d57cf8ed2af28ab5dafcf6ebcdf1d958033af523f463f94c1c934a09f682195e77b5e0cf6951dbcaa5610ed035b0af72d40780f55e8aeb18f3fa8c2455957b917b9a11bb1dd57b9d29568abda0bed929b45320dd6bb756c957ca8f22bd6df663b7e7cbb0aa7ceeeb4524e72567b092f55e5b67267429acc9370df831d81e95139c9dc5635e49a81a49de794de770567db5d79c98544af1cbd8a99c3a2c980e83c42298fd142b6f1bfaa494dd5790e7b75)
(br 125
(pk 6 21 0x353837a87e56218ffa993e5c71e6f94d9cf4a42b4f1691de5d521c71ec715779e27baac0c1c77351ad37af20c2e3bb9af2a6bd62e78e9d506dde922999e7790f4a09d8519d5da7b)
(pk 9 30 0x13cb670e2e1342d9544dc7678e62bd6cbd81535578fd9e4341856a6aaf5575cfa5aa1755ea6a2ca9dc5be69b8bdcf0793e71c5eb71e609c42c216be77983f0fc44536faccd6abd14f39848775ef2a9612137533cd51d652978530ab027cd49ea14dd45a6ebcc6c7e78d57233c445e7c26a063627c9f2f7715826e781e612d888e93e292fda3bbdaec148a7ac027d5c45ebd1d04d3b1ea3a4f38735e739ce7aaf6d2666b21ddceaac965811d7341d431562f3b6756fc56abc73bd05e9abf5e62c83dcd199249f2813a1dd5da0ab6ad8d581e5af04fb52d5153156eb17aaf1589f7a5903d578e9ead644830e8ec56bfcf2487e93b4b66d85372d4f52d0379e2bd24422d8a1af540f38735bad3e61117b228b85d330bc4ee6b029501c3d23b7cfe835f8fed48b030ba48ff14c2e6f54730786aabe2de790c2e4259fda89cd037345b64f9857e287adf593fafcab05b2bcb48710c1e43cf6e685590c0735625734ee14fd4c27292bf4aa917e7b2d49bd0beaf106fe5b0a62ad145c55ed5979de7b240b5755037357ad60832bdfc8a280fb277baabd55e7b49bb1ace6f2a7d7a35f345aa22f5489d4a922b418fd76abf69ba3)))
(br 161
(pk 6 22 0xcf46a870048ea2671af5b7c5a9306dcb41faa44673fd71b9ccd643a7d54c99957c0109aca6eb25f548e70ebd29057afff3fc5c286f762b)
(br 172
(pk 8 31 0x2061b9e52f7556cea6773414ef7d8b52608ad78766e6a2b0897f2a1b55e0fbca4c873d99dcda0c2214d60eeb464c80652ee0b48bfcfc2a6fbca63aac29341a83c14422d21c1f75926a37940f3d056fe8acc8c764cdf79fc1f4a8a99d42e7545796c59d4d19373abeefcbf79cc72d055c7e69fe8c8d82ffe1437111d16c1e833aceae3b5088532d81e1596a0ddc75ff9f86ea414c3f22ce11df1c386a4475ed985f7a9a9509a8183e37513a829f921f3d089dcd5fe16e537b9f0ce959f17bc93f57b533fcdc2d5b79414d2a0f16e0c9f0a933aa386e2b24e3b09a00a4cd4097fc87515924dbb11c951aa9f59370de0c671d1f9dd8c37f24f8ed031b1d6e3a9b3e37779578519d0f206a56a5f9a86c3aa4f60514b552a1c27cddd52d7597c9)
(pk 8 33 0x2bffce1c139f07c2eaacb13b77ee75252f50cff773fcec0167a44e7a4cbc67ada1c2bde75988764d6abc1333c7324ef6c54c57af37d9b9ad266797eb7d516bcd527ddcb42342b333c5b372d781364cf267fd0c795b3ba1c756ff8e11894d433fd6a43b15784df958ee0f07353650949812bf83086225e3a2553e6e4a9159a4c56bd35aaf24de682fff3f1ea76c8d9e0cb3d0e979b6b36f9fe5d64434260c3fabc6c0d88e467dfe377359eea15e37117340f41d9e8123f33ddc36830ebaf794eaf60262bc14cb7fefc3a460df946aa9a8367a048fcea7b49b0816ffa25181e1d3db4927bb))))))))
(br 108
(br 180
(br 153
(br 139
(pk 8 28 0x119bf46b211f53986e96938f552277345f0d873618d43149780f77bca232b18c686d2c0f8311c516c5a8a15ba4b1072ddceaa31d046eb0c6e82f64b076e9ec34ec830aa597740a0cfb7c892fc66b1a121523fd4f51b6a6538872cbf92a7c9774ea8e975129f74e5391dea0f0ff2cf9d4b6832538bd648e8de50ef193b14e4717fc1a0d529e05addfefd6563f50eaab23ca7266754be03a32238db9af28bc2f3b232fe5844891bb4529e10958e7bbf473a939684a65149e5324437d11179dc761d8ebd426eaa2e9)
(br 135
(pk 7 29 0x4d030c229dc752df38ad93e5b7ea6ff94475264bd229f5bf595983e53ad3b5f4b4491a6526f7227d825ff9446562183c4b1a4b8324713e8dbf179def2a664b293f97c4d84548f745dc9629face7d8a4b693b0872f9a4f28ed)
(pk 9 30 0x494eb27c3ecf493a06e39bc5ac7dc70c2677b4c9f161140c693fd527e89193fb4c7cc2f213712d86dd5236d3f85ae3dafb1fa8fe26652da115559464362f1a64fb0aa9494e6a666881cbdb09054d4b7913263fe9bf0be9630b9c5ec61a4be2db74bf176fd549f07d648c3b1239c64bf4f89dcd1cc6fd4848cd09da98add12da939645e7629234cbadd5424f08cd27f53598765f6d690651e7aacfb6179ebb6885e825d938a11e294efdf3aab2399a13a929d667f235901c1b5ff59a256f14903ff07d644253ae9620384ec6b33797da49313da7d574bb128a465e4ffb63b13fa61b1f3c783ec7dbe735d0b1d8659f0e91e0ceacf98513d58f8715bb40875765bac7ffa6afa19183ead57348f4529cbf2f887ea730997e04ec9c72cbaf7e1b2f3fa964749cf9d67f1693323baa992ab8ef64fa7853fd1a5fa4d193e86818b3f5bc9fd352075655dffaed3e9db388f2eff84ec7d05a6437bb9a160fa491b68cd44a899c2a77e83f2813956ca24512b32b9343d12792b491c57c994ef4187526d3417341e1f5545a0c91cb6777545503b7c9e1371c1f17cf82dcc35ee24c51d0b5190c733b27c1eda832b)))
(br 164
(br 116
(pk 5 15 0xfaeb1f9ec579364752b18f744d598412aadd0643)
(br 112
(pk 8 24 0x211ede9092f517d73489d7c8e831ee01fadf46d04d7dcc55bf5b78378c472f14ef7f1e5602a26f48f2d503a9236c20ab6f9382f29da99d07260abd8639794ee6b0f39cc284f3a10fd7f51ce5ea32848db9a9333b9d0a9cec82d7b24a73a56b22d635a7d7c8ed41e8d8c74ca6be558d64a6dbd49b074d73c55c62397a0905ccd77b70e2ca6d8cae75f38ab07ce6673b8abafcb548091ce71561eaca15637ae1e0523b09ea153083e6739ae3e4d44be1d62719a2a958694ee69f56c9da91af426777950684beb586a31d1c47cf07fad879ec550a670b0d51157ebd4fc737f99e4cd3e477348c28df061bdafd975e46fa53bd53e3f5109937090eaeca7ef4217b28b3cbc13c102c4a9)
(pk 8 22 0x2921e991f954d373bb78485a9e16a3bc94719d5a5109522a31edd3cc52a25391c7eaa6ac473ff6e22c6157b87abd2a90852e669c1173e28b0f10c24aa7ba88370f2f9ab4d8a436108a71a5f24fe7cca759ebf4a2bd01dd7b1833097b9ab23d94d31fbfdd61673290de8a19fe168904329aac5b4dff0923979d62f3df3c528dfafe85bfe3594acda991ec653df0e04f3f9a17beb51e50f4b564a48e14351821beac2773512776bec6474146ccadb8be17c8ec86c7ea2de0575e4dbc9ab30bdc0a7e6f1ccde6ad86f27b2384e1b1d178b22dc8a5ef0611370de09ac9)))
(br 109
(br 139
(pk 9 33 0x148db3ea9467ac12aaf46dd298e474cb5c82159f6dc990daf414d60c968fe46260a6fc1f0eaefc1e96460a8325ed79cc6b49de50a9fdffe81a653e2d49a0ed291af26623e5890f756d73b6449ac4ce67a9acb1eb1ad6bc7f03b9a3f1596428af9e6581413a92072d189b1b093bfdd6e7307c63cefea9f4b8c87e1af97093afca27fd4968de55fc19ea16c9e60a6adc70cea95e153fbcc7ab91c15f5799267ca2da06c3eb73b957bcc5b849326b2d2267d265afda34eb035b41ef2fd734362f5e82614ff0fc2dffdae690f17af4377e3de895069f03efb2c894b4fb0d18e1ddc567f9b9ea3b9e8ea9269e5a684e1bfafbcc716a7c0f95b91f7edc2dd7c361d26cf6937a9eb069f1b62dd717b885f959ebf5acea9686d3e1d1944fb6db70a0af619ab2d0ea7c0acb5ac3a9f19506e4538286ef4bd5994e2d713b8add075ae9f065e3249fdf2fcbf30f5cdb759df684edf16e9)
(pk 9 29 0xf2737943ad33b8831b398fe7e778fff5e5ff158196b5e8e2353e07a4a2d69bfc3a770a7d39f713e15d672bf7d18f418acd6bd69b491ece01f1cc4d659f01c561d18f419fc0f67695e9c9ae49f5cd5e81ef707428b3f87ca5ae2d41a0630d277727dde934c9fef61fda9cfa648edbb5cf67398e3467d3794ff079090af70eb49fe2b4c99c15a5c85becb017c9f5ff2c73673ac3247b48ce2c8e3fda2ae1d3986d4c10285153865be4ca05737bf91fc07a9cd6c3671fe58fef6473d609fee5184607a7e0a59b8bf1f9fc5f14854101c194a60c63de843af9fefa93619db5e9c835c3aa8bf21387465eea2929db49b0cb40bc71b2d8740fba3936944d6bd6d05ba8217f57998ef22d3bd8616d451254cc76ba06a5619e501f5289bf2d7f10b23ff8e3f7dc6d8923a4cf72c16ff9e5476a31cc14740bff3db0c0bc4ef4b2f7ca0bddd6934c8767c9fd32f4297b0eaceea591dee82eb69773409f447452c8ffe0b7328bd82d46ee09aa8f7d651d26e7b82e5aec92f))
(br 197
(br 139
(pk 8 35 0xbeda774992d070482f6535c8a7d4de0c9acdec77fd7d56ee74ce87a9339cf6ff5947b24b8d26d63fb6cd59d5f50c76f0c8e42acbcf60c595dd3636c32eb8f5779f1acbc5fb5a0d05267fcbda178a8d7c6e974057054aba8ccb35b7bca4081bba5a730be19234f9ddebafb8c935c13b590db5b7294727e642b4fb6ef873274932df1f91dd5397f9edb77a9b7d7d3e6b619b93c17db463a9770ddc39e5a6b9a3f2ff0cf28d89384e135d787c3be3e0fbd8d7ddc1f63ec32b36ed634f2bf3db0c9e6f4907c0f449aca48f2a98edbb4bfd65c70d8cdbd24c17dac6bfc87a3213395e8bc9ed23f794826bda0f89e3a0be1f9f20cb08e084d204ac891b3e75d6f39fd)
(pk 9 32 0xa50f4f8691bca8c97f120fb6a65a5267b960472bff9f6d77491b5c8b1be9a0c976f5eea21fb5837a603609bbef51fcf9de0cbdb63e6bff338374d25ee338b1cb7c1b9a734dc132f0dc513716773d8326f290db4e091921b69ec5f53565d78fde52337a88bc3a82f71bb984113a2bd5fb9aebde501cfe46790597a08ab5175e0ced28fb6138137f2309c8e4cc1bbf19af6dcd7bb18ab6d671b9b4ac8905cc9e3cacda5f6937912f6a2679614b6ae91df8ddedbaf3384e43dafe8033ea4684a9481635dfa373983c2f9fc3b83ce68c9331ec3e1fd1909dedfdff390bc590da6a439a93f1f68e327cac528207aedf9f59c8cbfdd5398754d09cc2467782fa9fa822b1fb79f45f1b175eb04523f731bffcbf41378d9c43e3bbd9de37f906c7773f70dfedbcb96982cf5bac23783cf))
(br 195
(pk 0 0 0x0)
(br 87
(br 241
(pk 9 27 0x175bc838221794933d0afa5d6a46356d79f20e9e653db93e2a411081ee29b0dec217be0b30e906c156f8434a4f9f2193677926080afaa2835e98f6783dc7127490d6a4b6f0d39fd18de6a82dbb8dd0c29bd20a64b501659484cfffe05fa350792c14fcbf49053be324949dd3eedb4c5ebd0b7b8dc0b9ea214e0f4713ceb685e770692dddb5c575f58c7877b73e635b3c796da8d51cfadae46a72a52796c8e1d38763e5a6d826bf2407e99a62d0e91a096ce5b77c822f7d678b0150c2fc97dd23b83ecf75e76c34ce1d692d8d6493da616824b2f7d19f697efb7a33b3db51f3a44fb9588c1a7e81bddcd2a8bdf46d37a23f97cf2ced711e781e690d0b5d0a691e9e41a897f16d0db4c24643c362f0e9f5c9ff75241aee67a9e67a0c5a9f501ad41f15bdc3a1b33be9bee3c5ecf5a544fae59e0d9ade904d45e1d67a89c91854b64f5d37a913c6fdaf7df9308c274937b55954d711fb4b1f391066adf74ee5d0a231b9788e899da655e2463d66c6fea235daf9c078648794e4ccce138ac6a5efbda67abd873b7fcbfe686ec23f3db3d81f740785fa05f76b)
(br 263
(pk 9 32 0x2b266fb3e0be4e1ce43a6b0ffdbff40c5a1dd03ffa2e699c77bacf03bd516a4cee7d0a3621f241bd27fbbc9e3ab2da74c89163f9b8ef07c3a7b7dea6a49dcfa3f40dd7ff8b4866df29f68b9ad3148d84e35958a73c46146b1591b3ef4ff084ac6e0b2cfb265e11d0f6f8fc1967b4ae92d485f1c31e4f053bb3c1e4981eff36b935874e6bd8d7ea5f80ffb4524dacf498333ddc09fd3de9b7840d4df3f414211b3cc9b7cb8fc7d066731c135ecee7791c5a9216d31b8d31a586c864da06fbcb6f521ee693c2ffd7fd2de5aec64d8b62ac7c8c2dba345640c32535f7a5cf97475262324cc36932d6d6f1ac9b0f49e7796c6e935fbef727fa7f88e51d7a03dfe16f695b9271af0d9ace4f61d1fe4c0fa1e03dbc9ffbcda8ff46d49a7e5ef9ea133d6ff485a6d94d6b297de46f54993c8e9f1bc96a7d3bbaa2f71da6bdf7)
(pk 9 29 0x962a1afad7dbe21eed875249fa540c6172294f31ce71dc7797ed8a981524e7519683393b8ac142677ffaf49eba1d04cb50325e98e7dc10dfae84c17e8efa46c34ffd7a16aad1971e7cef09b691e5d15316a06f25b09baf535a7e3cbae43af704fea8bdbc679293d9de921d3b86e09641e3dbba430981e77b4c8c2d8c92fd7be79f42352fff2d610f77194fcfd93149ed9ea9a299f40ce4529e475eb3c43ddda5fe07a59b8fa84aabb8f17eaa8097f09523f7b8572cfba4bf3fbd97afaf74b0a471b4abea7f133fcbffa0af76b0de4cbc23cf5f99f061531b40c3ad3358a507047344f601fb7e8e64b78b2a4b32db5cd21e5b01e1b21ee69ffb6fc1ada6e465d4ca3d5bc07d9826be5637c9887850694d5d67afee2d613ffe341a0f4f148de5693725f91de91cbf369fdfe0f5d4f8fc26fbded84e2b0fd2f9a6d6f39a366d0a6ba3fd06d191b7748ceb77a9693693712d8dc9e47921272f6ef8152c07b5a48b74b5)))
(br 117
(pk 5 14 0x56d07dee4785f7ea25f9bb9ab267535067d82d3)
(br 54
(pk 8 26 0x1dbb8566b6ab20d7aa152933bb8653d4eab96f33c54c740eb55b1ae7a40cb6c408df2c52721d633faf7fc9367bfd86e8b69edf1ad1345323fcffeab5d8da9badc32a65036adf1bf5edae69ddb5e31ea23b24e58fc6a5635138280eb6498640edabba0607bd82dcb359b948321b49f901436ee52df30bc81f067992671ad241d303ad50740cf6d7c363d9e69a34a6b7b3d1939184136f0f8df446b4b1fb3c5ea2bd82791fe02bd6b9856536ea70eb3c82ba335bd48fe469e3d5ff48261adfd32265b4e19a5ef243efc5fccd100e42607cd0fcaf68938fe13da0a07bdb01f12cf63e7ac0d2d4a7b5d18474362bff1181e6fd3fa1fc87df8323dc1b40a485a263b86c269214f6cee82778e8e5078e37f7)
(pk 9 34 0x6af426f2e3ff863cb5cd07cd617c0cef696d4993281f7e6131f1bbd9d51d23c191fe36c9b40f8201e07460de7e48db856d6f10c82a68544352eeda924f24e90988c35de5ddb8c7ca98b4b615f54966ea6ab57fc1b3e5f9132c8dbc43378501e9f7fa489c4196baf2897aa4c75a87b0eb51b1dd049fee05d30a5ad0483b4364706cf8ada5a67cf744f83dd541309189fb4f5d203ee9bc079ded37fa7db71527c6c078996fc8c4e066d0a14a25a8290f23af47e82052946962f0d9409e5bc56292ac52a542556eeaae8875f2e9db4caa9b61537f828dd841a82078bdfecf54a779bc9fb60e36df8d4276b7f9ed2c6a0f2093c2ad349a911b78263629ba3d9b614af1a5332da6b25d2b34a7854c24b0a692f7b97a8cefe81b97a25753edba59a66565ee416fbf03c2f6b264375b59359ecfcfa3a4b09fe71f44e193eaff9a930da0e89f496fada77bd49e931bf9693b86c620474def767)))))))))
(br 210
(br 192
(br 112
(br 139
(pk 7 21 0x112dbf8ab2cb8f39c1f8a41f118f7a31f0f72ad2303c7ed7f9dfefd1449bfee2fbc76e7cf6cf40706db7535f7a7f8e3b9cfa04cf7e9f56c49fd72765697e5393392a4dce9cd99f3a2bd499b9a6f30fb34b2a9c8a8ee96bd71c8f29df39873fb9acf1f863c1b9311270c8fee6854e5acc7ce472999874b2cd5ae22af51f85)
(br 125
(pk 8 25 0x1d5f567a961b8217ef40ce613405fe0e8b7ab1c0b7dec7313589282c7c30283c8349bf03b4d4a83ea26b09afce7f57a3982bfd24d6bfad18ecfe395a61f6e41d70d67773aeb759a610bc350af55af503c15feea3ab0dfe390a078f7b0e15ebbef33c639e8e7db8b31d61d691417d524b472392d153aa568a8b4eb772fbe4c1c3b3d535ed81ec77558f8e1ed3a0eb35052550ab5ae5a39f57de9321)
(pk 9 30 0x1037f3b0e8837f49d86751dcf631fe874b1ad188775764e960a4cca4639f95a4452b3bf569ecad772dbebdb51525503c075f95b661d1fba70ef5afab3716bb1c457ce49ffcf6317d55ca7eb7b84216e3e3f22ab77308f1c215697ae2933abaa22ad71cb6cf54a6c9292667bebd83bfa3a7deb1583a9e75a0ee187707e7a23c85c706e0ca6926ba8ef8f852361d67a4433c6eb5037b96d8f96b9c33c078a135c73b61c40c46b6499e9c3817dd4d27c3ef6c3a81a493693619f7fd0ab90b0ec1eddf3e0c731b05f94398b1f959066bd2c9984d40c8bee6b11063d0b5f0cee1ac3631eeeea9685b3e11730d089092c5856bfcf1cd22f639c2d7b3b7b86ba115372ea0d6ea5a160f49822aa85fec3c2c5a79c9988b9a1cff58fa7c8f5119ac3deb7eeb0645384e63ff41b43127bf1190a90ed7e0f0a58ef5794561603a0cc423c795)))
(br 105
(pk 6 24 0xdf2d3e77a7d335f8891ee49e467335bdc3461c1e20c6a645a0f9dc0f27a29b84e3b209bfc8bf1b5a16ca8146c03e592e0c36d4734138859cc1a7c6ea44be23fd23941d3)
(br 91
(pk 9 33 0x13de54b6ed4c999e709e9884fbd6c31880abba4e5575a8566a57d966989ff628362b6a12cedd5f41e15a18d56c527e1d9f54a30fe13ba8ac8c3b065f8752a6a58f912847790c2a4675d3723a93fdc6a078572f3d0e6a57e6e3c91c1451d4ec99e7b7c791509b9670ef5515092c848a7681b91f87293b506566454f25a2d697a8c15cf0ab2cd45531526feacdae1530a9f130c8729a54fb9ebd46181ba73ea327a91fd32d72794e52cf47ecf06542b374e46733bcd77ffc34e5ba93dd5230e9173cf65b3ad8fb7c8ffce4966e2fffd8497ee5a1fafc9ecf58fb3c3a4ccd4e6461fafc3a4cd8fb3ce63b2967a464f43cee143537f68faae1367a4deab3587b9df21f49bf20a6a1bad71509436680276d7c8ccf586751bb3d5bbe3feb98fb3fa7136bf61e9e1bf9e25367a1340f5e677278ecd5fc070501ec38551596f76988c189e7e2fd55d6a110b5daf94e4f3cefd115a7f6796c5064682b03ff65bfcfa3a49deadf3994a624137390fcc3e7832419092f9a6f966aa5eb9a5548bf953b3ac28b031bf1683c7)
(br 84
(pk 8 25 0x2afaf382f26a13ab5661b058d279cc198740deefa3481e3f5697ed23669cf2afd1030db3dfdafab4adc7cfac394f76e3347e34faa4fa2c777df7004ec528341a23f97e7e2249cf61386d66f751692916a0675357d3102dcf0ed25fa2279dfc46a5ee5b0ef1f3a93341acc522d0546299e3b2906cdbd1777b87237833a832ff160a84e0786c83a2de0d3fb54317ff40f09c444f528a463fb7b6ef71887f45acfaf70d094c324f61e49caa520bbf30e14d237fd5564ae9293b39854de220c82c28160cd614fda256f92b46bdc0c94a657faf844bb771eae36e2c53f4d415eead8387e564cbca8345679f74b5f6ddc7065873e7556aa378e60c6e6b693113)
(br 77
(pk 8 24 0x95bf4105b78fdd6f29cdcd20f3c3b41fbb16a9fe4b5f98f29dc7678d8368f35854da60db90b2798fe97598fb78e6b5e3fced2c735217f399eb67fb59e70ecffe99e3984c2721e14762d20e0bca54cf7f8dbca0b371cead528b5e51b9fbad18df730dcc96bcf3a4a82eb7f3ab0cef278fe7ea26b418297f265b09858d19a0525b785f953e2508d23dedff8f66e9296cd3d27534fdc535bc6fe6b4d7a49d441f3a8ede51b8b43)
(pk 8 41 0x33dad03ca444e40a23d48a8a4b46fdf74ee2f714828b0ad522a998a39d5a6a56c506436e24fa1020b78af7c13d2dcb1ba186e628a8ca54ee1bafc13d2668b2e0cb677955d6b35d784e463f71c6f720fb5dcd39af50352055dc2de4de9939a062ba2351b072862cff9e413bba87286f2731f877a96bb561a061b3af111898d488a5ac779576f31d7e1521e1353514c386de55a81888514815ef79404809896c45a9af5c46ff41591b51bab426819ca286df4ecbf0da0c6e50fd279836fa0f11d6b49fd3c77118bf73e8e5f563103c4463c669dd7e7f3a8622f4c1dc2a545bc8ec99511161baa7577f8a2ab4192aa4a6b7dff4d87616b35d3855c532eaa89ac15261fb7c2c1974e217545a61db724ebf4b285fcc7112bd14e9d55878d))))))
(br 164
(br 172
(pk 8 22 0x3d93351b83e13a9691a84efe4ccc384727a9b4c0abaa4919cc49ef32266462c4cef47e51e69067286353b7d1072531f50baa49df4a4aa3f23990a2ede98678f7b8b72775c974a3fef73b1e3d05ca1824d7375ee22770d1de7ecd1ce9807c27bd178fc999e72191216e969f5a61d856ed686a635fe2d9f7bcc86b125e8aa6519ee0b6eb4cdf12370d1dc90bd04de67ab4a8b692b)
(pk 9 23 0xea3679da9b1f411bb9ab329493f933698a60c83cf3505059a5b5e7f0a86b76f4ac53a78158720d272f5061f0bd7aa5cd4a85ed60b3cf445dbd67aab0ad7a7e61c49e0da6951b0aa3653a54d64307ce62f2951b3eb0ac75e764f7f5ea9a35ed34640acfaab3cef28a7ba2fa2032a4fe1f056fe139a80e132667bd8ff344fcf28ea60db0e17945d656735e9fcfc1b23d84143f75ed7f45569b0f5d5c91916758aef4164a681a09ac2f3b059ac1f1ba4e67ada4836440d97d98eba63986e0c17dd59b3fe8bae4c22d09a7c7661dcd0bee0654a64d8a3eaac2c1b218edf5cd4a85a41956a692370b147c1f3de93913d50dc568083e6a22f2c19adfc071a6797a0c86d2a17b5a8bde2504bae5060dfd0507ecf51bd1605517d1b9e779427735f3a8457c2520eab06ca1a237c19ef2ef59479abd053fd0c826f4a8bc594625483f2d05556a50b4cf82d37b947e86b18a71616b6c174b2505ad3b92b7d4d6596675f1367bc57d4ac60a292f6a64cecc0b8320dcc5a431faab03a3))
(br 160
(br 153
(pk 8 27 0x1ad69dafc2eaec3c1918b68dcc74c89c63cf393324ebf44859f54e3341766d32fc6cdee6a9692cd55a98bf5d39927219dbfbac3b757b9873acebcb11bb686da66f0deeb5d6bd68dcd7e876ea49c7a4489cc3b9a21d995b669f445a6374f8b5261b0b4ad242b6abafe3b9d5f512229f69989a9847dfc58d37b8fe36e642cdff6fd66b9a370e9aa4baf5d550dc62dabb44b310da9d74cb)
(br 165
(pk 6 13 0xf77bc0f878ab3aef5f3dd6a65ed12fd488cdcbf391da6456d369923cb476975fd7e8c5255af49388fca5f958aba9b36a65ebf912f71568a09d8e5122bd32f74fd)
(br 194
(pk 3 5 0x37ef73b0534fd)
(br 177
(pk 8 32 0x5f8dcbf5d7584ef28ad5a7e0b5209fa6b9aa111008b0b4ddd6e67d7b00acfe7b98ac365d1684d75b8de86ef6c3117706f7e43964139d25f8993ebf09ed0b4cf7d6d786c2763064cff55688cfaf44a6727b5d6d094e9426f289463da0b782149df4f65b619dd137a13168fcdb57bf2d7a84de4ca4aaaf9cfa365fbb667802865ef94e2fa8c92864db5a3c8aa89405b5d784efb7a1b37df90e5846a4aacfd7e1530ed4fd4f5294b7ce6f50dd1275d7d09a84abed7ce4dbd47e57fe0f777e927734ee0084c367b89d8669292d8b6fc7b22134561d4b6d37c98bd9f2f5044a6737951916eb37a4dfe53b9a29ee9e77ce55f0f7a975ea2b714c90cfc260c8c44de975)
(pk 8 20 0x1cffccb4cb3bb0cde1339bcacf1e513e779f320de6768e70549eb8badc97bae2c996a3fcde58cc9db7ce1b05755d1b753156d3ea1dc130f3f86ceabf5205074ec770b0dbab6a48d65bdc0052c2a77b1f09a2dd6da6a826e0de969c943b2647a75a94a5da6f1bc5a5f8b4613fe4e42bf4a749c49cec46860b9275a7cea0afabfbb7a1315744bede962dadaa76c2709be73f864771b454e34a46f5162239d3353a84cc4bd7dd25e8d9a5f6ab186e4b63bdf8882986d3754c8dc0acfab7fc23f3f49f2ca43caf1627ffcea36169dd3f2631eeb4cb2b)))))
(br 176
(br 165
(pk 5 11 0x7e0f3a927731cc28ac73f2817c87fb41da38203c7efe39d1)
(br 183
(pk 8 33 0x18fd11810fffbff22b70e81e61cd46efa733e22536de4fbffaa23930af25331e58ffbfa20ff31e76dd68907c3a07a067f3af930f2cd41bcb71694d807cffd49cff38cf9dc2dfed0ac324e7f03c19691683e737f874ea373ba8b4c9990c8f3549a0d3c2531b5bcdae6d327d0fd4cc701f674cd25fb66d8239a324e2c22f3240b83cf02a7f8e1c8d78e81933490a967f4124e93ba26dc47e61cde2d3fa48e7e894d05a49ebae38d8e4ef679d46ef24341b8fee3797e8d4e031e6a93955f43a7273f996cf0d946ebdc49dde393c2cbf39a3691cc93b)
(pk 9 42 0x598808e1b3d75e1390e88ab13e7fd8f9e7ea064f8b206e5d692d37e779a5ab4e5897b5bc97046aed94e4cc1904ec3821d1f2125a22281933f3b504ef10dbd24fe47b8e76d4889e8d7832539f8d47fbeb57c47cef3d9defcc3a094e2b71299db6993331e92372886431efe24d3f079f6e8ebce46fb42c4a60c94e76c7661df5197e7d20df955a463cd35d433b75b0f3c3fd0efcfebae3bdd059e3644f94cf2aff5c730ed4c0f1b9a97fb5cc7314bb8886de530b6a5c98364307aa40da95a706444d427794e775d4140a9f3563e4cc7e6935824bd333dbce49e394f81e7312efd2775e751b8744505a66a79e4627ce718dcef1516234b699312622d46a23fe138fcc292720a27a369b0f6785e18f61298746e2d265af4161e4f1dfb8160ac3f1c164fdfdd83)))
(br 165
(pk 6 18 0x24ff41e8f07c560383bfa6a61b9cd198df88e89127f43c558ff571cc32ebc11dfa8ea6ba2afa9399db157d61d8d0fc19f71bc29f41fb3)
(br 216
(pk 6 13 0x952ea90558bac528c37b344988a27e4649da4edbff6862a23f05679db49fd20fdc340f)
(br 172
(br 183
(pk 8 24 0xff3549b488dbd243737b9511bc8303dc3c124bfce488c346ee074e6488c6968d4367293413b24a2477ee02b91bdcd0ea18dd04582c77f4bf49d382fa5b490f0e6e69910a9c0c07ebe674c7ffd45d601c5fa6ca28915f2b352a6a67554fae34a479bacd504b44d87531e43cc3875066a0aebc7ddcfa56b193681f97161e53154c461ffe7a4a92a89e8b055e3c5785a063b720d52c98996b9de1ac617ffbf3e0b392ca153139c2370f5a0c4f719187a2130e3f56c4863ceced831824cc7e57d668edbfdd)
(br 153
(pk 8 27 0x9936b8911869b7140d6ca54cebe7f969d51b2fd8438df8b42a79c0f2a8a9acffe7c774f8ee4cff1d06c930f4bdcbfba6f088b14a674c31e5279d35e6778ffcd11f5e36c6db43abda443a4f9d8a5aae85fd1853efa1b69b9a4cc43526a1d497b089a94b4c0f31d2575867b59c19a46f047f8defcc3a0d66ba7bd06887661b082c747fc4dd1ba8ba9873e96abaf11c0cceaebaa933bdb579bdefc34f387486d263e2d9b9ff861d2e968a4880f9f6a21f343bdf90c36ebd330a5de089f77753793fa631fd316755a6d4cdeba221d41511bb49276d0bfb25)
(pk 9 31 0x3c63c276a7f984e1c2740d32143a03c87a6544d788cb575e43c6bdfd240a2c76db41f513db79ffa60b72f74310f37b6bcf38dc6ace9f89283fe80f75e36089a21b0c4f5270de67fcf624e54d79cf8aa1b033bc43cd71f3cbac29d6e477921be9037f2d4dbf3ee69c8c5799eda566440ba6496e82a2c61ff9edbc61b549005d622d33d8286c2c1e09a3740c0f3918b4859bd77aa0dbc869bce42c76e6b4fd1cfbdf8173e3175046ec9836495b4543879f0e93ed5a993e2aa2da992fc7f4c836a67db7c9d686c7fe71921b98f5081ebccf7feebc99bdb594c73bd24ee1b11619d4df6a345f8d9330c6fa47b49fb893b335ba30fff4c11696361a4f13af4d75c9869326699309ecea0a6d72de3db056f5d63ea53b81e9f3ab4d86375988bdc585117329303c8cf8594de587831a9440f36c9e1986ef04e8c7f431bcea4cdcd09f1f493ab2d5007a4d254d1f8d7c1b6b53728968a4de3a353b1d45985a61bbd8d5cbec1)))
(pk 8 35 0x1e0ff5bca3ac0f3783f062c1cdfc584eadf73535303b9adaebc41a91298f7d4cfd192707ee39754a94e0c07189bd26f2ad09c450594e0da67b07c4215d4cd5fe7503c36fc31891e53f2944861c5ea614187837f0c381e53b9a6f01e143d2a9cc5ea6757f9a85574831aebc939595a71d49d8b176cd4ca48375e37465fecc39bfca8dfa416706da0f8872a6a37448cd23bf520a558d4cfc7fbfa93b7f413f87be7156ebdbf42af29db5991ae86ebf832fddc3f2b05e7b481e75a20fda9a24e6bf7f159a84e1afae6829db20d1a8d5c1315baa6742a9375eba76ce6953e9b6fc0fa2b33a8a429a9e7bdc3f3b47841baeea892a8f2fcab69bdc5662078ec35a5571b))))))))
(br 198
(br 165
(pk 8 24 0xce1ddfbcbf4ea8302faec1e794e74217f5945bdcd30fd3b857c12fcbf1693dfd42eb6f91c767330bca0c8d1fe0cce8c188dd1888cd59af4ce539054a8ebe2fd19bc5e138c5a5a652260f68feb4cee673afb9fefe17c1e03e245226357d8c91f7e1a81ead0991f7e62d02f280f499ece5191eeeca6c9f473078ede57542673d7badee17e88e3d9831d6d4f72f39a0ef43d9788ed4de2d1a91d65c84c3fff95bca834656bb97623d1bdb50bdc5e7b515e8ecee53047767ba2303c5f3e91df9f51e75fd65e7442f9b9dc00f6a1edf984eef6cbe47af4de512f11b975ff80f130bfca29730be22462923ebde5099cdde7f85e8cac52ce83da1762dc7c8cd94e1cbed6ea06a6baabccf6df178ec9e22d277b4cee521a69b3c9)
(br 183
(br 161
(pk 5 17 0x17bf45e5eff832e6f9693edd905bdd50be35742ca2187a22530d49ce6eb13499770667)
(pk 9 28 0x1d54b699bc8f3116a837b9ee151d8bce6b2e78de3a5fb91cb38fbdcafd763b7d0dcee47ab83223b308ddfee4b58861c99a36a79e5388d9c18cb2665f3ac3e1b3a9cc6a49c2538303cea73bd510545f5983ed33ab3c16a28df4365e9b1129b47999d9e722d1bd3cef2633ce5fea2d4c628923c6e730ecbc4cad46fbf75a317c362696162d21e8246129a8bcea894d7a939e59d2973c4b47d6a1093b0eeb55c1f233983c0da1e778307a7f231a18f5e90f2abac0f754471a7325b5329e78d497d68c1647d38364f532f5f54e6a6bf287e81ee681c9607dff8e0dd984ccd4c38bd0d7a1b7d03c071298897c830c8bf2f8bc7346261785e8e8cf87639ddab5e4270bb61c5893df9632c97a4ee4b6f01ef3a625b38d9a42cbc8221e929c269f110daccee4f6b246a0edaac40f3f90da04c38bbfa9383e7dbd1633e733e978d4b64356b9a921b61a0a7cee4cd9e5d97df9644435cd5fb3979fb9b5fd62fdabdc36c61b06399274797e61c6ffa1d962d4266672f8daecfe39dafc70ee09c78317cb33cde733e97bfd7b447f15f3ba7cc3aca47064e6588ab23cde597e7758c40f33a8af52d1dd))
(br 93
(pk 8 19 0x3e7ca29774bf03d4d7b9d9cd2969cf27cdc6b2449dbe896c9e0f86889fc6e92d3761f43635a45aa364decf5d4961174be1d16b7c9ee6bdcee616a6bd1db9876966a1b83cbf73292e8d849c4f7a290f9768c1904d46ebd16b9a8917ca7699f7a1b1fe5bba06da3b308dc4fe3f72ea0dc95a449e55f4827fa4b238d2327f41b893c34ef4b1cf6bc8e648e4df7e1352ce5f8bdfa137545ad2777b6a696616d379784f27c699c0137b8b4baf7f75)
(br 201
(pk 9 25 0x13f2d747f07bca0f83630e86766971cff7e7b81c264606cec375f86dd6462243ceb2dee6f01ff42619a521b3aa32bd4b04a6f30f44f22f97ea5d537b1f239fd7a079de4cdcdda3a88676ab9192180ee3bfb48bdb4deebda87607c90377e7f5e8c3ed1fd0f7b60392d0c2609be9d834f75a098ccde46cf321fd1932fabf0e9cb4c0f7b85d9479b0dd6a26fcf0d6c80f3b27cdc436f0b3eb08bc169681bab4cfbee1da3036fa34e779e11e78dc0f0dd9ea52ceb443507c916c6e4f353447d24ee7788b9bb42ac6ddd0e59877943321e039d496fe0f87f3abad7f2c1e1306c4796133b38e2facc62da1369c60d864fa7725f13ade94293ee61b4dbc7bd1845f4df743bcf67e74521a9d9d65bdc3b0de784677f4430399e0794dd3fc8c5bc66f1bbc9d6883707c91aaff6c94f29f5621381ecf133ff1104e6a8c2637979276dbb)
(br 192
(br 39
(pk 8 21 0x640f040f7910f3b3386236eb01e5abd037b1e5af5d6d22f9181e5f9da6c1f4330e20e59d4d3f73e8d01c2c263b5d81f4650b8e33493e7893c13e9b92c277d0d61d840f966a219dd9cb672371dd7e0fff8d60b3c761fc6a9cf77581d660d133df8e41165eaaff42f8ed1cf834ee7241bb25b5098ee49065db78b59e67491af7942667b7304c38a59e9381e1273b5fa4aa9aeda8d46dd)
(pk 9 24 0x36bf17c348352a222bb2f4b1fa23079e4c2466e23b306cea7621b0e1d97ef283523fde9446c3b473e127432c4eafa73a0237ad6e1b2fecc5f71cc3cb0ec63b39484c1b7b5f86837c4b69fba0db4ca57585cf81ebb2ee086e2737c93ac14cb828646bb116918e5324e2cf6eb501e18f9626dfcfb1ff27fb904dbb67927a21e9bfc13648d8620712d54c3b8e07b4af4a63cc52311334c35ce27ffda4ee8cd11763b7f51068d81e639ced3f41b09f585a2c038f37a0f8bebb0d7f2921eeb510985be9105f1b5da882575af51853a91defc0f0a9d5fe130da0613a8bc8b4f63fa36f39a4327dd6138cafcd3249fd7c070ed1aedd7b51cef292a53ef59bda6b6644b0dc68b5033bd0c774186d7f3e21e78efa5ee4fa5bfcea2c7579d31a81e0fb4d45bc129cb2220bf80f377f9bcd40e0ec1fcf46230d698885a5dd8d7696a161b246abf03c44bf00b0d2ca7e8e2c316b56afa8948c76f1118e2c5bad2f6483a3b0dc11a8dbb25))
(pk 7 17 0x1e52186d7e0384cbd4b463ab7bfc5e7f94ea4bb6a0bdafa6d735e55f97a8cea0f9f46d9c46349790f0dcb3a9a9d97e2f19f3cf6819d4d436bb08fd73063c372d0321bebfd9e53906d41f1d9cd76038d))))))
(br 192
(br 78
(br 189
(pk 8 23 0x2ebac2693d0369308972af2b1f15ff9feef20d2c69a7cd1af09bba07a58525477fddcecaa53acc9ec37aaf5064cc1dbba4dd292db5389496d4a1d4940dbe0b25096d7fd74ce1f0ef3c078b05a0c0f6f2283a76079de7b2da064cd2436d34b8213e37fe6f07e899fee148af795124f339de5dc7cba9b7730a06ff14e14ffcf0df0503679ab49df7e1d27c14585ff75175)
(br 112
(pk 9 25 0x620c483dfbfcb40abb4b1db9cbe61c9f61e533e8b0a8bf9f19dec651ce353d969ddfe9fad2496cf61953fe3c67a6b5541a08aa760f99e297e921667064f6613598fdd96f8e0aa847667028645a21f52064a9877e4576cf15e3d94c13fc2123d530bdb3d57e22ea81ff4dbbef7557acf165d94b796d24b59e884ce7a8b78f0a486a992af50fa064cc95417b5ebdb3096c2145ff256481bf6fecf915042d3b909bdb7492dbed699e8765a1ddf8ea5667a87aed064cda82d5ea9c763aa941be74533b5bf8cf82bb358c5d520d68a70c22d4c233b0decb6f72fe48d4286b05bc4fb54a9330b37fd13145f548286cc25135968de8376bd4b353d4d52abd493b38a08b4524443d7af6cd52b3e6b30be8d56c9f7d16416f49928b667a42dbb8a066dfac8a5a70e6124b7a0ca2c5b739bc546b7d07d7e3b4b5eb3c64cf3d58f8a9eae70eef79ebe984d60aab4d6fab6f727cf6faa163e446b8639cc31152612dbdcd704532482de7548f322e7843fef6e7c8386710ac7d2d51ddec3bf5b0c7b82bf05b4e11134c214ed5ac2b5b14b7bdc5fe3e8c84e2b07dd6961b3b8a9985ee22ea948ee49689786fa67cf8b1ec9f2167daf)
(pk 9 32 0x5f8d6199c2d9e1f061cedc7d41933a4e0a5db78db8c6edcc823b3382b099f064127ce676835220c9f96e684c2f0c55f2b48a57e09c51df769679d5a5af7581ff41b9e56e992a5629672edbc2d79f628d9bc1b6705e782d48a78e27a257e165f33c1e187fa678d112944a8461d04655e68198416ff6f13c35ec2d6b765ddeb984ab9dd9de7abe8d9f5a84e079eb044487d499f06e3af52cd79b713ff4ed0115a0d043bbf06d04c7357fecb295146f1b5527c2d4e4185f1c0edafd33a7ce679d7e0c8849b03cbe279fe7606ffd07142da645410655aeb757e9ff2c69c6f49641b5415293bf86f7d71c6bd2af2bf8fefac386649c9f1b22c48c5be7bc899620cf7ea7324e1b6f8572cef3544aaacca727d4af57e0a9981658ac83b73ce3b29c0f4657a0cb0c27734622f8293d8f9ec16ee1b9f2fd855a6ad21de28f69f3b4b051a3fb7ba82ee02fc3ab43329fe9dceafed67d3d60fdc2cefc15a61b673ac730db3bbda4f655bab52a7f1abb38b537a0c92ede509bf520ddfd3de6b3ad1)))
(br 66
(br 137
(pk 7 22 0x112f5dc24ecebd1af26609cdd2cd6750d7f1ecee9e2ae9b8e27ddd0cd3793bc862171d84b61bb4c365a69a7f7c9f0d9a6c2431bbd5c8ee1ec685933e1a3b07c93baf794564abaa0ecf545b7535ed8cfcd5d90c6e72d3678b)
(br 127
(pk 9 22 0x2ec765db5ea93307c563f18b4c72ef2786c7a92c4b63f6993e855a3ef2fca53cffc73030ac7726499ebff423fd3ce021d9f9d681a79fe52555b2849e615220d61c523b5d9ce67ea97e2b4a9de3f40c521fd37f01f67055d8a52d772a588af05aaa249c589f895d9eae61b05aa0f87f4fdbb3d33a4c445b114f80e7799cd60a9634f3443bd30b07976bf0b07c160a0f0d82d545516f2548a6f538becf31ccee2a437bb7b6bd3fce46c134fcd65b7f1d59f0edccb1794d6bb7aa4cf6bd710e96fc99e3f0d96273eb050fef60af28ec360b55a65b0d09d429fad176a57af2a320a61c7e0396cb105aa1b77b095586c56f2baaa535681ec7c7e03c4f2f8fcf383f125de7a39a25dde99c67cf0c45828d67a9f91e58ab5e46f53913d6a4733586962a2520faf4ed18d69515ead450eaf52d260ca36c7cf51163e4f0e85b98292af6a23d87545bc16ae9)
(br 117
(pk 7 28 0x248776e2ef6e4317d2ffdce8e5fee6b3cee1570e4d83a8c5dedfdb6988a7dcd0a35e928907dd54b1be0db721b6bd7eebc878eda6bb11e783a23df724f90a91cb9ad35f81e1367bfc9b117aa7d871cca45f75bca8a96ebc861340f10f8324b78d79271db4f57c52ff1aa23bd3e2fb6e96435f9c8e73dd45f83a56a6b381eebc93bca3b517f8ff7675e8c7529d39527ca5bb37)
(pk 9 30 0x3f3c88d104c0a9ca8990d9ea47e4fbf9762ffb609d450f14b988c84c3897e6f44db515fff0fd7643c3c7fa1bbc30b9d32ee482ff58af977c9a4da02ec7aadc07149eb7e3b794ad16e3e9526cd69619eb5f513e7d766e456815685576579ea5fcfbbc970309b6a45be33e321dc64b54baceaa69ac56078a658c4089c3bcfbca962d1b31f5fdd9a05c4b70304ebf22291d93d0335e710556c5a96d7e54f29531dd64fd34b7bffe3c9b76a7546c27f53ab7c77933bd2faf13ca52d763b353794bbf7b1e4ec36eaaab19ffef2baacf5b7833bcd67549b9abb4ab089fc7f4dfc4fdf9cccf462bd2a75754ce352b3af078a60c37a275e2b1d81ebf6f9add82a644cf261b88bd99fa63517cc385130a99b74f99c5797e1b7b3d655dd030cf3ec7f4cf54973c9f620492f5a8893b0876a243c53063fdf97fb740c532aa6a281e5fcb1a85288dffa180784f76254de5bacee03c6c61d31ecef0a18f95321baf56bad9dd38ec0f49985252d9fd035d9ce0a9b92341ca1d5613d26f))))
(br 222
(br 30
(br 70
(pk 9 27 0x5bebdda61a150983b668e5278819df1b99e373abe986086f822175566b4f9d34ddc7f078df261842df4ea9272de8939d2a2103c2a229ef6fc371ba3782a6f4138b9daf1d9874798b7861c38da91bc377e0ef530dae98743cc3c3ce637c519c2c44aef13cdd509ad4ce600a3cd8661eafea21e707492c2c7582390b8333fdc0f1bb4905dc97fe717acff1c161ad20edd15e773d7aa5b2eff9afa308e09b8ce1b2414bbf4e296e429161b59b534b45493386954e5a6c3c193bb8e63bbcffdf223f834eb223deaa96773add0c36e3a94937acc2da94f88a486efee4e2770c826ea0556ee87715055bcc4f5d273bbed4699da0a7efd572330a4bd5034496d264a9dbad1469d43edfbde49d482a7a6bb1b81e19511865837dc82ee1c925eaa95da58ecce0a83d8783229d314bb88c84b7c46a7533be988c3c70ee7305bc6f28ffeff9)
(br 82
(pk 8 23 0x8601ff5194078dd1518de2cce09a76954b7f06ef8732f9bc426ad5739ca77ae8f93ecf42c26af33db08df2af5407b1c26f63c73aff747f19e54ffd8622827dd337858872c7f21a302e262895893796ee86f6131da7f38d48d9eee09a55085273720e8f3a710b9d736ab739d2f844bea795adcaa169d5225452a9e5d5356f7f269d511e21c39085beb8b9b75426b0cfa91017f5121933040b12b53714b09c355730b0f5d61d1c1c307ce6d33a99c760a37fd5d9fdc52c21ba2eb7be8dc36f2eab8804bb4b29551864f4ea8dcd5ca9f4de2d232afd5134fa164f69cf8831b29eb31042abfae9)
(br 91
(pk 7 25 0x3c8be8a3b3959af509af70b05c105d5338d3483a63ad9a6acd3badcc386c2d4f56d4d04193dea68d08aa7d4ab7496ef06f6e61b0909c7c4a249dec4a135f79c3b4de556e4371eec78fef56dd8975f6f865)
(br 50
(pk 7 30 0x7d639d4867a8b1959ea8b0c8941bf0f5f5f9ec9e7741727ae38c7e9dceacd309afe1e963e85a0d8773a97b7044ac773918c38651a71a379081983869cde93d4997465ec78278caba53b9d74e7388435fdab0427576e46ec7aea5bfdc78726b277c21e27ae9)
(pk 9 32 0x1a882c729167924bfdf4e58fa669bbb49040f70eb3413a19ddfe4f15eeaaa9a4a4f7d5256f9e5262d516f9ab4969a960bf7714a84d18fa641463287d6f7f8caf76990d2d2571696f9184d15e61818c71842d6f98781b89bf04328279269c68e2a4087d5fc8c6a9eac1ad59e6aed7dcd9ef069fc5aa2c37bb5f3b85a4a9eac9305a67bd8e04d8e44ad234faa4bea066240e59f7ef9112c37fa9ea2d2634e9641e29286acd1be06d31941ac241e758e20c9df23ec79fe34e11e5a929ab03dfe411bdc889d6d5d6e3a0ebd8d6a9904e48415382934832403dc3e18ff61418182d03e758e4113461b3463948d1eb041ad4e77adda3e387d7c42b34d5d3475fde07b0d9e610d0cbc405e1875d5f42d6aff076ee54215bba20f15d0d61e5567ad7ce76fd5b8ba162ef1fbc83e485cdb4b4d030cadf20b567afd4b838e3892dd67a956a6c39deb3415361c89527a15f1a1df9efb841b7bd587160dd878273b1c3563a941dce8ee727a85b79d5ff4a9eaef355348f3925b69908c29e7dfbfb7)))))
(br 42
(br 93
(pk 7 25 0x3b99e223bcfb38d608e7fa55510826f7fa161e0fbdb4ddd3091a4a7cb631721afcf4e24fbb96cc2779c83e2230b78a942925b233d985ee772d12dfc3bb3cf96c4db95106fe85a26cf3bca16f309f519c5a89b92a477117d6382fa91ef8abb350d7e7a534ecfab692343f84dc74952751684e839c8c42a96226e0d0565ef8bf774f28e9)
(br 39
(pk 8 28 0xcfc3eb1b6f2d8a67c2a6a1fd49121daf63bc8e1fd452fab03f93b8e43ff6a65f9aaae37969748bde29df19cc41942a073fd8426290dc107492e53ecf33e0bd4ba45be61d7cbf370b477521b464149d3693ac366af231dbc6e4ccb16a607b4fd33fdd8949f16a78078b18305357d96c9dd6e9d7e4cc8786bf6bc43414969377a876263f96357399a7ee1363a0a6acf7f9f7b92da7ceb77bafcd4840b2470e73363c56e8862fa79d62d05338d78dcc27207bfcde29fa4f20efa4a313821355fdd1dcd488a4e70ded9def2d36f9eec25dff3fc4c866f1bb493dd44fbf8e1cb419548327bc52eb16f138b3842414dd085b24cf543af9421945a77b0cb6f24db9cd3df20a7d3d89439e84d5d5b8d)
(br 92
(pk 8 34 0x2e99ce476cf5f8cd23065f71bb0d8f909dc75a6cead421f6c4dc1fd5a6291a4fca85f2be6ac770a8ddfe3533d35ba7df07d46b24c2112fb621cab4d8e06ea44117c4317daa95d8ee76a7a6703c57fe741c4df63cabf2685b4a661fd527a95698ac66f4e350dd4c53878c7b3063dd23526acc3b53598ecce951dc54f5eab4cc4eb297b6cf06ffd2a67e386beba4cf42a7a912acc0f30eaadcffe386a4f3a0a86bdd2dc739779254b758c444197d065ff3969f93c88f4c377c35d20a96ec78895ce98e676f86e25)
(pk 9 26 0x8d42a518ca2be4ccb139b535982a3b31fad2756bedf7b942426bec73dd0c4dbdc42fa29a103cc6163acc5f6bed32c7b057bc933d3b1e9b278d1bc8c1345291c9dfd3b87f729e6a6833e5f908a28ca566a7cbe3fa1a48ef39f70b7ca4a0a9a2faeccf5575fb5136440f30edce59bd8f064c77d27b5f63efe344f83fa9ea0272be7bfe8a82ffab7c57b1c4296923d5b5b8d64d27ca11a0d38df5110e92a1ac734d3f2c63ef92cd649bfee63e7ac17ba4968a8f89bc33cfd39954fd4540fd10fe9b068b4369e4517ce6cf5267ef8b6827d52df05151bc851c94df33b3d5137b48dee52c0d4d9c9bd0731c9f04dfab70277f3b9d4861bcb1fd1bfc544fd7f1289f9643497a99ce5be41a213e390470e1941b5231158567582eb71d31fbf1d6feb860ef3a49648daf71cf7a4b9d6a731ca93d41de38d9ce9423ab36f1bd9d36679ea194f7beb57b6f69f0af8ce53c74f9ef6ac2d844bea57cde2a63e4983af87b2d20a9338d10482e5fcf6a29f0ab3d0dc4a7a8192d290657b339ebce8137d7fc29f518a0a9af6cd5cf9bc8421f2524b862d1096d3e927b33854d5cadd))))
(br 18
(br 70
(pk 8 25 0xbb67bfc760f3ede6d28a0dffb3cd44e9f1c93e0cbbcf43cfbebece41e18e6f7df20f885416fcfd03cce81b7d158754cd7c5828d3417bcf539c5b8e335481444d5e514363103d261d8bf3eea18832133d6ecaa7d52e388e2b4d113fe4de739a9872668a253961cc53f386dc9a032ea677d1ded7bfcd4763dcee3836337fa173a71351a86c277f0b22c167bea084d7d5c7311c38c70f30cb62a064e427515f866c3cf53173a963b0ad5c157d0d96d05ceb0f7161ba2fcf7a4eaa69f127524cda62916f7209d9ea61d6233a7e58de14ba6f411bc59d71f259c87c0a09e5a0859599ed392896a554c9ed4a2f7208b693743)
(br 82
(pk 8 28 0x73af3d52d81e35771e794f31a705fa8f6fa7ba3b9dede2d0b4344586825b5e677c0cf5db8eafae8fb88173f27a0c6eb9d412e8d3d56cef714b49e87bee9b5ba938f9046f7a91da0d2df7a08ef8fcf909ceb88efe9eadc1de7fa70db8b6e0f339d2ea8a0c76bb4573a32accb6079886843ba38382f9ed81d16e9def23abc9ade7aa4d763c347a98bdb502357bc6bd6e4359a02e71fca4d4c390f0e77f25328a1a284c2cdec3cb8f96a8ee16fa0f9d4c44d18f9da0634fa67b6135e4f2d5ef9150621d1d273a6ac2d05426a0a314f14a84e710b53169ca0e5b284aa6a74c95168b052fe214b5d23d27a44adeb30eadef8a0386f26148b551cbee93fcde17ea4f61)
(pk 8 29 0xe20205fc2c44973e3b15b12f1dce82dba6a227b3be287fdb9be4cb8fd4cba4569bf95f1c9bc70c82d3eaad34249a04d49b6f3e8a3298ff4ef20b7c8e60b3d0b27d4b8ed2316ad07212eb9cba1677b0c43cfe7791afe7cc9a21ee472c38eb447ff704df208dd457ba88c46c16bade17cbae1ca4321d6e9c977dcdef637b08de5261ce51905113d83243de4d436aa06dedb76be5509a5b3bd86f20be3fe3fe9278b63fc0db74fb4fd0e6094bdc311630f3e3b2eb51d4293d0fd4526a6689476fe33292d9845374dadce740457c9342cb375f41f563e17def53d5908a7b1ec4a410c853423286afef54f27deaba528c5356ee234794fdf)))
(br 84
(pk 7 23 0x75108b3d9de514639b8709a499c1477fb9842dc1ba7b82e0b933cea1b07cceb35afe19045407fd058eb758682a241830658ade3782e0cfa37a4dba782a3b9d845f525042a3b72c307d9e949b74f696a1dbdcce819cbe9869fe4c3cf25b149af54072cdec79de218dbf8a4323febe291ddd0a8d)
(br 116
(pk 5 14 0xc7dc9d59e3705353d8b52445262106661157d)
(pk 9 26 0x7a0cfa371d0dd0c5a412120bbc2bfcb6e14c13b93c35ee377b64310b6e166f3bc43f2ea678777c2f31d0a8b4e6dff6c35a6225b108c2ef0a1bafc42f3242d1d5828d8fa063a918eb6e295b0af4327b7d25a8fa8d2cc711b3d7b051cde56c5b11bda1845a7be20a1ba87beaa0dd16f6e1ef3aebee3a882bfafb8ea461a10be8d9e96cc7f7c9ef2db8e823829b31db75fa5aeb7da80f0759cee211896c81f96de4f3a3bd4be9dec340cb16a0c874f675679759c35ef77267a9e6125b7b0f1886bf45b73309d4de2a06d0baac3d2c62db9b9f47f1a7716b0d2c43e45b92230ddf1bceec7930ec24d9faa2769b0cf65b2a9b9118ddefbe0d160cac9a5d09d54c96622a6f9427f1acf4b657b799da6479dc44e60e85679fc6e950dc69a977e87f0f9cd5717d19a6464371fc86f4db4c34939537d19ede6cd520648ce60dbd9de0a372d258c22d75d4a13d9ab9d0aedc6ac63a6c15b7794f0a4dee4f6ea8c3a6167792cdd8649baa31b348496a986348222b7a0dd26d66b1cb641db87bba4230bbc6ac829bf26998fbe4f1758e5d8257ebe258decec71ba5477909aa3cde41b064da7))))))
(br 54
(br 234
(pk 8 32 0xe55a8a0a25d69cebe314b0b6f46b5a3df9e8173d8e7b259cfdc16b1d9c22b63d99cd6ee39fa1881c930326ae57e314d9ea0a311775a633afc2d878d1d9b74f0334a10f311da5a84bb5abd69b097607bbc2b1de904d672adf058d667050fdbd76a2fa1a9538e2774f7aae779aa5a979136c31a72c6f0a377b9aa56d39a7251c9d92c6e755d824b162145a88dfea8a05e3e43c6eab7528601c264321ef20caf4624f7b86e2c960f1f9dd74777b850a6dd0aded302acd5d832d2d3116fa949b3da5bdc63d12778ddc863d6b0c32976084cb67752b7ca5a5ac9)
(br 246
(pk 9 24 0x1a7d93412d8be52721d34cb41a2cadd7c83beb306a7836282e94770b295096c535a4252a848221adf73fc19af8d0a86db706c51feb43f86beb6e330db8ea441bf98828ee1680a18673f0dfb8d1289b785d9f8b2b30f21d987fbb2c433451d90c9982a78271d8df768a2d0b5fc16a437078535701ff42cad2937279832d7dd393cf635428c27828efee9f529c63e7309d25fa529c8b71c165a05433a8277f0282a1b7b1a71d6c43d23bcb13ae9b08de0afa95960eaec5304c37b209eb5ac7c156aeb70eb1d3da0b1faa20d699f0ddc3d8afd06d2d760afd4195255661b5da0b3df70a74163bd4638cc8c071fb8e763dbec9827610741b820f918fd9ecf40bf40e90f4a83ec767449f64d7ade01cd56c1d0573c15f458520cbd5768abd2c5bc63fd3dbdc6391418b7a3eca6e430ebe22bd3dab4ee4b3d8a907ea1cdecec3b5b0ee088244eea41b2f5be285908446b0533bbb5f22a97a8ce0702864b636e81574fe1392530dd93d4a111d691cc581f81e1475bda63782b90e4363b83824945d6395303c6e7740dea5b6f9193da5ac9)
(br 182
(pk 7 22 0x290d9159c890f9d7f403ed50dce6a5fd76a56fa020393ce4f663eceb5e07f5306d064a6266166744b780cc50a44988677316beed1e4120ea6131cda9d8d4d3722d6ea43b2fbca6706856b20be9f4f38bed46e0f1a9d6936f550832039bca54ab1)
(br 218
(pk 7 22 0x4b01f9609ef584a75dbd55703d445f6dc44539fc6c5af3ce0780f33af5cfe9a413fab520c0fdd898777f417d1b8a79ca05455706e0cbdbb20efc75f519d6241865c717cfa2d2ee915763707dbe1626e349e398b2f7dcc7d279246407fd6b)
(pk 9 28 0x15bc6f241a36491317d9e07be9a8deea6b0c4dee4d2c43696b346380f87af6e8c3c0e64fa9baca57adaf52b99fb4a9ebc81b968733b0dcd633b9a1e160724bbd7af2907ac73078a50cfa436a7e49d2a17fcb4bf817b7507271d84458ea5898b7d8e7e6df532ae532cdf03b4f1c7216ad7d3b8e77473ea9be29d62f3fa7b61076938dbf90c7e22a21dca9ad76310643b7596bd499e1d33decb4b67d177420dd1b20a1efae4432ec6858fcdc617df22ede94a8a2aedf4e61d3db4b536f0ce2374d6fa5fddb7da5a983e37078bd437780c5c3a096ce527abba76d4c6b8a0c9e75283e37dd93dbed252d4a6b6e07bc9bda61b390b5aa941b2216d2317bc92ae14af5bc5855386b1eeeefa1a16766f312ebe1dd6b272b53c6bbf076e66a6b927d3bd9c3ba24332761e1a1435b79a86d0576a53510b278b432527e16a8416de49dd6bf794360f82744a5bb31291ef283e3b5124f87a8179148ec12b5f6a6ab9762f8e10c569f5)))))
(br 42
(br 246
(br 182
(pk 6 16 0x336689294ec4f676f9d5f7291ef55b98684cea952c25b1f7cf89c7bd4c8f6af89fea22553d33b8f257e18a87767293de423b8dd129207984ce0aff69968cea84d352c16ff10d)
(br 110
(pk 3 2 0x3ea0bfa9)
(pk 9 31 0x208150cfaaad24121cf967abe1f3fd638c743520cfd47add8ec3b19954144c7f1a9f8ec93b9d3568a47af482953b1137b1ce4b8fa16afaadcd5a4dcebd5546224ebd2a99d06571e316be71ead04ac9c055d68f367ac71eeb4a0593a2a586f52e26adb5b95647962556bf6637854b69f5e94b89ab4156f8f01ee84482c3cd590d71ef5759f9755412b7d56e9f59f1c638523ab3b08b9284555a41b373a67a2d0ac94b3e2c704a3e70ab1dc59e0c9fd7aadc9ee8fcf33eab76f9f69465209c8dd8677985abe430996df556edf67a16e9a7fdc1fc7f3f49b7d4aae0c91ff3b27763c32ab471e893381e7ceaad4c2d8a343556a58fc6f21e82a473674add20b081e3b6fbca94f79f55b974d6d36916bdc15153e5518e5f07c0f1db7d56e264b039571a668ee1dee472a415bc761ab1cb5e42dad2b7d4c2225de2df6969a3cd3ef75d8141e1a4137920fcd4eb121f829ec3ff7670988b71e34f7e216c1348fd26f572379ddfef539111f8c466b88666756dd0325d219141f49cb3e73ba7c164835ab20de927d39d55df53e71b06f89f3d2983256a3c11ba5f19b272ec762fa08fd2ccd52420a9eb4a6149174fca987e7f963fba92c842a7ee1fefb3d0ec6e25)))
(pk 8 30 0x146e397122d6c955ad7cb12aafc6296730cce23f524120c94897d397164d03ef475e39b5ecec72ed2c72a57a8a674d8de722d18f070f154a6adcc7d190b5ab0d3ef571cf4a1569378952b7437611a855bb191a395689bba0713e34ec51522d453582aadc0f3382d2b2850f2578966d42bad38e25ba7d613fd167c6a553b01443eba5a639f72addc452c77fb4d5a9243c0f1a2606b1f7c2fb12b53494f1763b72920aab74b33b7d9e8b53e92af5ef4a1ba89bc8a52ea535e7fcd39ef71272941d3258fca5a80794dd0a7ba7904527634e2960af7a543))
(pk 9 27 0x356196bd8d4742a6e4ce07b1c6a878d4ac529b7138d5bdd7b92dde7bd98eccf5b759977d4ef160fcf6d6ad33e88adf46e07acd763b8205dd0becf2a7bf92325fcabc81e6a0c8d0d7e337442ad67a1a9f69c4a26d56edb8eed36906471f5abab30cac4a0718710458be43d8e61e5243ce2b774533e10f6fd7c61f6ef21869b266cf5d9c9de3fab91eba6aca7fe03eb4baaad369107e21b9892b75af80e5898756b4da415012aa2bdda9908294dcfb6eadab71032d3085b88b4e2d9d5af71da0b48dda72437356799cc3afd56e5515828ec0f1a2617626f73592a21ae9f7c6389219f5349bd053e03a2d68e3d3c1de78eed33aa90bece1d83c672930f2c1d39921af3f1bc3e5f9d4de9989b41679d5b77a98ef737c5a2accac5d3f1db0d2c56d4c286f07e5a0682079d59eef0c77f9ddabe61c7edb8857658e4eca5a9939afefbd5157587b8ed38941dfba78aa5152808d43))))))
(br 66
(br 137
(pk 7 18 0xc2777f04cbb33fdf56f8b4867230e98f69e3bc7430ee458860bf52f31be86b4cee8339a4d25cadfb3cb1512193cea2f8fc9949712461d8d28978cff41614891fe9cf93e2d5693c3af284e1a43358ac5e819cc9)
(br 127
(pk 8 24 0xc49fbd178dab7a61cd63b2b052fc668c79ab44936bd30f7617c61f57dd72a5d95b80e5888a3b35bf9f8aa3f5563137bca8b4449ce68f0765fddbfa89872c40726cc295338d2320edcc4ea23121e5db54a945ac078d33c6b0797c1381f7e1ae2547acfbc2a306df9bf03c6bd9ea4c36dfc689388b39bc6772d2308b51965f8be3fbf09de503c8c6297446bc9983fff6b0506b540c519f4f3bca3a4c6ce0887cb62c1515a8a599cc24f288ddb8dbb94b479802ad63efbdbcff4f85caed)
(pk 9 26 0x3da8896d5abd49983e61ce77e136d4197f9e3ad15d8d6f874139e5190c264bdaf517efe17ce776355141aec3b4663f2b2c237f00912578771469769e7a9f906569d8545f127bf11804b15e8fc5f9ffe7f9273a8519e374c699b46a548c6bd8cea81cb75ef5398759c46dacf5e67b7362bcef0535419fceaf53390dc8341a2f4a9de2bf4ce65fd134f1f5d889ffcf0e93dea5b6d49b0827cc79dc69cd03189cb3829a98648d44749bc3996bd39afd45cd14626ec623f00f43cf1d71296ebc0f0cc8cde730a114ca1db6e1a754ab38ebff2ed87111dece134db8e9ca8954c350f1873bc1e112bc730a259790f750fc1768e6262edcb6eda135bc3bd9c3476079bc26bb1781476484b314567952b0fc7596313d6557aa2738308f57d2cc38693eff31c9f0d8a1339f837f1cd84721abb31e4888ced5f39779fe5a1d08e0dff444619e5cfca9fe0ad5f2f19c6249dd7aec145ef2ed07feaea011604e5f0bd774414cec7da5a66f496b)))
(br 90
(br 165
(pk 6 23 0x27bf6a15734ffbb75eeb3937acc17d7e34dedbacfe877157a5ed12ffdc7f313ee905179dc0ba61faf4feebdd6df1691b8a4d067d0aa4d031ad2673bed49)
(br 183
(pk 9 32 0x79cdfe3f3aa7dd66a1fc190f3385f3b11c7f14ebd620a3f97876673ff8b3db493828e5fff415db892d53496dc67962d39163bbade97623d5c7ddb7acf3ad11ca06822bdf4cf77f77f23a0ce5fe43cde6716292d5ea5398710f3f24de8ff5725dd8fee601c2817693336e621db6bd7e82cf7978cefba416eaf72074443c5e3f6d4044c83b306e76bd37b69628efc0b1cea98dceb3e0afa8ea774784316c397e264fa58be3479abb0cd4ce1d2c4eef9cbf96bd1682a320c98ea18fa89b1bc4f5d23b8ce34af0ab7f44678bf70ff7e43230999c1a271883e49c5e07b0cee0e8535920b18b6e13a7c5a2bd25ee476faf5869693721f82d1a8bac5e17d54624769055efd70e31f9616df1e1cfe0a8339d04c7f3dc5b77b6928effa753c78983b9f6ff906c922b906b1dee2dd3)
(pk 8 31 0x3f2d8d7fb0c3fcab2a1a75977ecf1d59c5a1d2fe48ce610a71d25fb7861c367cffdbaae10efd0f1633b988eece41d1cdff3ff44601efffaa6ed455d9c9d689798b63e7741266f2b9a2be00ed1d85fff7ba486b3d143b7f19db5d6861d87fda733f0785e3b452ac67bf8328c8217fd0bd8723950fe9f3bdf5d53872c45a8a35a81601448ab7b851cdf4b10be7f44a33fcbc467e92db77ea01e86218b0dc93a4bb4ce0b356dcef63e613f9bc3bf4e60abb39bd36e1ad28b0620bdd0724b62f19f9a2fc5476d41865cafd19eccbfd21d0ce1577cf1a9683b4467753e985bce64c219b57ebae7d14145e7398ee2cf3bdfe5fca85a4a1659f7ff3a8a339f828bc1f099bdedb3f0d25762d39d3)))
(br 222
(br 183
(br 30
(pk 7 30 0x154ff86471db88bd046e417510f3793c190f9cd57094d8727f9a618567aedea5384dd60d219f83f8bf47add97c2f87ff769f5e52d1688074128ed5893ea366793bfb8fa73aa64aef90f257dc9f0c8b47be2803bf8d0c68a3)
(br 54
(pk 7 21 0x1eae1c73fa665e9d7e4a8abfb6e235d988fa8cecb11ccbe1885062fe5e18ef8de26f7e58622f8f4161a46df433d74815ff419e7e8699f68469bd30687f37bb40c1614cec3699ac9)
(pk 9 25 0x7f7b82aa2539ef2c5152d190c6739da5f85f23451f9874b19487912f121379defbd8f9ab0eb6e620ca3f908f458089bfd0b197fc1947f2f8d2fdee9670e478946ac82a11536c9f75517bb6e0a8d6254f2ca230d7bfab8864f21610baa3179f57b9b71a53926d9a0a8225173fbe179bdc4d504274b790642135770dc6832efc9014be413f59a593f48345e460ca5f4711c5fe38509086aedfcdeb35948c2acf09a291f4c1fcffd4594fcce62836f8edc738d989e46daf053df140baa65f044a1fdffd387598bf69c51f2e3b49bd16592db45393355cf7a30ec9455347a621e62728fd930beea1bea9962754334ce354e4a6c13867e987bb06c19cc733b7f21ea20f6ca231da0cc5cd1cc28fe61f69763bbf24e726ac47f30ebb6d2f1445fb4ef03d9e6af70d36dd8297cdf22bf9be5817ea3b22cb6fb49bdcd17c15d427d51f7f057ea0c1435ee4489899e7e981a678b6939376d05699bd0ce20b672784ed2c341bc9ddee1d37a09ee14aa6d5a673279b)))
(pk 8 28 0x6dc9b3398e34d9cf66faa63b39d6130c54e46e07dd44643f796cf0cfce853dcce7e4abdcb5d65f85a6f09a18b02561e627e7467aa6172d66131fbad9ef281e0bf40ae61b9ecd6ece747e3424bb7eb4acc0f30b9a7203c4ceacf5dd102ae8dfaa99ded5f2797f69b44edb86e76920bcfce61e962261bf9443cf69132a242aea1fd9869a9121416136d0145dfbadf42a588691b39cd237d005d6f2afc55bf86f7f079f6efd4463f518320cceeb67b882beee69cc760fbeaec9e5d8fc687f3787e28de5e5fa0d14f613679cdeba41a07a5b3e88fed241cb7593))
(br 54
(pk 9 27 0x339d858282e4876348b7649bd17f25abe79d7a2fbca3f3523379d658cfb46d0b31694b5ed1219e4315ea5a33eb4fa9d6fe37a192e49a6a2431a30f6828eda92da65e493916398c793307cf394e6709c45e53683c26d30fec37617fa90d165624f51e77f1f91c10ea360cfa7d3ba317e8d123b55cea671a6109a4a0c2538a417bde8d5f46de5d86d11f5a894c1a458f9dda6a272211cc13788d5b7e9237b39f82944bdac4325bc8c72d38b9256a2fa6915904ff682f8ffe936d6084be2f2c5668a92263590d8451db2649f70d4de167ec9cd5ee954790dd8f790cc5e194c587a02b35693693d690862fa8d5bebdd26357ea0b929e4989395158f4a74521b3cd634cd1ee0f8cd0cc7e5f3564f2186a8243cec4a68909589bb4cc6ae6df461ff582b4614939420ed0663eab13d6cc6f0867e0ab2b6ebbf50f48f29cf7927698a6f855ac77219785b7a378ae59f497fe6f41734ff3f178285e83f53e97c977a3fe921837dda63a92bbe2d8482953937888bc266459c4f0a35e9817dcee4b6b246f094e54e66b17bc912e472ce7d138cf94d030ad765a4f1ac161e49c679313cd637695f)
(pk 9 21 0x16bd418150d04e56649d26dbd66f676f69b6ce27649cfedf1bc59d4df1a3f8a867bdda49b32541f21a0d86582c2a47acd5bea55306cf9cc2c2a4af5e3d4beb37589a33f4bd3afe86a797a0bff7af6b3d4770d9f5d8ad047b3a8a8eac272fa17e9876bd4f24b5fb8bbaa66f568899fa61a3fc51f53d56edf41717a988df2d894966f473d4d613b38282b1525d9435ea6b7734cde4b6721143f5ee3b6f987a64b1a827e0b609bd2a2c0abde2c658fecd189b3799da4e226776993c1788fb4fcbfbd4a99c5f4bfa4981c26cadc4eed330b0f27a1887ee1b72da6c3dbe824f35bd649e5362b21cb35678e3d89457c9ec3cd5884c3a2bd419238d224f74315adbda69a8ca82946eca12ac2272477d054fb4d44eb2c9f6734c2d44931bbe10e5a4e28894303cd52d3e0b920a67b30edbe1a0abb4f27c86fb7a28a297e7e92d3132185feb10d875e8f25e179f82a4f68bf17be18e6a1dc3238db8237187e293513abecb24fb843cea6b2d768aa2faf56d1a5601ebf3539ed0f593b6bc073a8b5148f59bdcda346f136be6ccd)))))))))
(br 174
(br 90
(br 112
(br 159
(pk 8 28 0x795ea629f3b6e69fe7c2bee5ae1fbde76c58feb17133a39db92c1e15a39eb5a3f9cd96ee29b15bc8a8c723fa5ab4e5dc62364b266753591ce6dbb89ef7adf8fe4cdf386519a0abf6be23ea536191c7fe74be45bd0e74cc36191145f0b3f2285478143a31d2238967efed2bd29c5f2e690f95a311a0ac72157fee460fa3cd5a61716d6903d2a79c5f73436c38189f6bedb8c3a3afc7f6dc34e7967e95758fe57c32979e979568f62f828fdeebf01d4a6ad077b55ae07a9afbd034817baf334f554a6b37ce63ab79d1cb8bccb24d9d18e7f6ac3ff10c989b7bd3e7170ffd)
(br 117
(pk 8 26 0x2a98fd422f81e76d334b07cf387f7e099b90561d09ee0e857562827b705fafbaa079af3ce39098d7a4bfef355284ff761337f17710c9768cbdb7a9e75107c939268ad06bf09e9038f0a3a4cd7eea988f6ea9db3875d81e05c3a684cc7be75eef50257aa124d7fa9a2afe18787721489e9e707d76266f7834f9ff7e92e3e3a914fd4e22aa8c53fcd3ef7b63f30d8453ebbd874d5936f6c0f1edfce62115f30af7498e7ff54fc21598fa9b79f74e690770dd516f130cc370e93475f172389af5121e2b5f83edb9ee585a05d296f57569bf496bb1fc1)
(br 103
(pk 8 24 0x119d6763e8462fb66bf8fe32faaca06283b348d44aa2ad662bfea196be7bc8e2f5e83f73973ac3e2a9f4c414eaff1f6f3008621f1fe1f02989db23d08b5b9668e2beb29dba687e4764d1e528f8acfa622be73afdfc3139d1e7e3c286fc3a49cc7eb557063f97961f8c5f7b5f5f8ac316a757e98e833bedcbd2cd6dc09358be36e67471e5a08115f2e4bbccdb8bd7e77bd5c78675368eaa738323f0edd799366aceefe78f79314185d8ea1c330deeff3b83e0b83247b1f33a172fe193cc55ba71d88503508c51f8947d4d1563b24e8329ade43d0379024c70d59e72d0740aef4d10dfc76833dbf20498e78702865a1087a8d9a895ea120fff9fe8393054fa7024f682d453bdcb9fe978639bee6205e5fc786541075e5428e461c7de9a735b6e3acc5669fc63c18ab171791fac5)
(br 155
(pk 5 12 0x96ee2bbf2d75a060dff97e6af60fa7d061af7)
(br 89
(pk 9 28 0x1defd7a6f2b7298ad1437b726c5e1d074fc1a766df88f7f646d44b1d35b8afc777b38763e6f098506956ec6a49cff1d7d9c38ad4d67ad21f07414c43b6ee93471fefbc28c4ee70fe40aa63c70e56c7d1e7864aa24c4c34b2bcf65e615e19ad126a85fe198576eb49cc7fca47c964cd19158bd76b30d87c3f937a856f284d266b7ac50e3c70e36bcd76931d22a36a1b2544354f7ee3da4c0c6bb8e93a739ef4b10b131ad30cbc55f9c8f389f81b49a9a078bf66b88ae59669cd7af840d51b7ba063b7b0741e931f8ace65c7b35c9397668fe6234e7c20cab5c51c29ae77b55bb3a1584d7e4ba699d6f070e95bcd4d59554c1959d7bbdab5f7babea619860f25988afc95a757d447998d5315efbd8f926ce9f09bc5f6e2cd16b7f5cf401188af61a58af9ef59493e2c7c567324c93f563e2b399ab0f6e39fef568d07bf1f2db73c7e97156bef1efd57a1a6f0a3d5e5fd204e6194f25d263f8e83ed7c961dc37131f31debb7154c3f79b7499fdc6f47badff0d4c493bc8bb0c152a2bc56498283d7f25fa235f9adea7b1ec6c1)
(pk 7 29 0x5083a7efa2ebd07d1462d253446f2979cb6afb1883a8797f191843b860f9ac26dbb6915bd44451b2b0d44d5352c85c5a5861b5131dedd57b6fbc3b1d498c456da6ffa17035065ffc568a7d6f18b69dfc8fa6a343a4b8356b4a84191f8c57a0f0ef9a18a9b7649fbe7a1dc149))))))
(br 117
(br 105
(pk 8 24 0x7e2284db71091c1bac6771d8ed37172d02227a99a4dd4d9c763dca8125b19c3e2665f37d1e6dce4b6134baf5137e3963e9382fb4e7f0c69b38e8ef731de7b1dee4c2f29d630bd9c8c744ae25b19cb49fc31de04984b62d15c482ddf711d31f09afbd4d2d9de1d618b5c5dc8a0b4876e2e7dfb9a9a6dc6f462076850f78f8741f153259fafc1dc324d2ffaa7f4183c61c1d47a59fdc52a2a7761cfbb68ad86e23129cbc7a81c78e81fd6130d561dec281fbf19fca49a3df545683153d27db98d6deeccf7e3f07c7306135d6c3329cf876b62a6779d575802f71af1cb39ce0074b0d337125d344cc321896c5a0c91a9ae2d25889a281e6e2ecdd7984d6981e7b710ec1)
(br 103
(pk 8 30 0xf50a719c17dd462afc5f1934df2e9483da3fb9c058ada8c9f1bdabd4c5c50bf90d4d517d07d0667479b568221fb7ecc384cdf5abea8a6b56de7a90af435635699fdbbc639ab4b418a179702a3118ef5824d63cfaa9827ea43b1f7dea6854ddc96f5739b4b9462edc3574a3bed3bd438659abd71c095941f1ab2e195a9a6536231b6c36dc5e7cb673a0aec9bdf1fc39ceea69bfd41f5296fec478cc6dacaa16bed4e5af49f534ef2da85afef94a5c772da870c7da9a35ea20bd667755a9b0f36d7a836faf31083ef1fd39653afd45d45a9af5866ded0cf068c077d4e71715f3bcf7d29ea62d7d7a75b6c8d8687e6c2ffedcd69aec8cb6faff10fb73c3f1)
(pk 9 31 0xc20a009fbeac7d2d9c5a7502682a9a25506a2260a75025e563e5fbfb090849cfe75619610f1844c9f0ace753f87ffef28264f33709a3444855e9fd2dcd4306e92f35fe4cc0f7d3aa0d2d548127e5426befea821faa68871e696df63e5a10a5e90c788141585d8614b4bd71ff0b41ee6bd5f78573ff4610f92dcd07d3e6e83028c4fed4dc4692e8ed0b46eda52b6baa957a8c7e9fe144cffbd462a68ddc71f41befbbdb9de681619bc0f3db8b488f90d4d5e6a152a0cea2f4582338e9f4fe26431fefd1e078fe62bd3de0fc62f56a6ff2136d877d8bc61f0f36e5dbe03cf5bf1ccd55d90c87d28a41e239a7e09e94d2664331e6d91ee28a2ec3c6a8b5e56d5d8d10e2fa081e79d760fb7e5874bb4fbd9f53ef54b27dec2837da5db990c0f35e05835b02fb863e14f38ed065390d445f158126199c577e7f22ba8fe43f71796e7de51b93e3ae2d24fc125ed77013fac36fad9f4845dc58f8d2b705ee2d852ee0c61ffcd599cea9b010cf83ff4eaeb03c561f8d22bdb4edde57118705acec290263b8e190c159e8bd76df4163e4d9deff0ee986bdf61316f886a5bdc1ddf33a3)))
(br 122
(pk 8 34 0x1f5668123f5d99d170556b89b646f57d8d363e8f3535d7259e9b6757b643bef2fe5cbd4c552e92a2a3249deefbd37abe91815b637fab5a49eb9f711eddece79818f65a4304fdfb3bd4867f419ccea77f97db082e9724ef025b756bd5f68c90cfe75f29264c35f63e8f36727efe49848d5a8190cdb21d9e8127f6fbee197e3b5b410ef055967f2ca629939b6c33127157e061303cb6c3424b4313f3ca9f0f8e7658fdc55ad4d330c59efc199279df59ea290ee69b9aa85b5fe4f8831599e7cb63bbf5347ddf9c38af451593f2cbf46509454bdb96da854e48d7677123092aa8a7f1dcfbda08d8ad2367d33ed245a8a46430a595669fcb682ad0c8142d4126653919871f96daed77)
(br 137
(pk 8 29 0x13e4b5286d244b67d3f26db7df67d9d5de355422d15924423107c0facde515802e6dc75fb408b542551f9ceea52831535653c3a95ab3ac787963fb0e2bc6ad360fa7fecfb46e492f23a0cf3e2a6df40c3724b919dce6f28ac1f0da9aa2aa681a4dea93e4f2eabb508b64a3edcc108c2a4a0ab43aea9d4db508b427867af107f728aeaf2861dd4ab2fa9b693d10a5b0f0643abd619183ead714197ef324f681aecdc7239b38e42b8886ea131dd18ff42df36cf62d470fece819cca1755fbaabb49a09ec6ec21fcdb19a96d020faf45dc88fb8bc98442313d9cfe89f727d2d5b)
(br 105
(pk 6 24 0xd98f9bc56ce77aec146e9f5293e2f9331bbb96572150619462ad1b9bcd457a067798e739b6354d59859d49cb796f8f611dc724e84a4dd56fcb72dad22d1b9a5a96c1f36f88ecbffb)
(pk 9 29 0x13614d433711f41945bc762e13037068c83dadb8c60b7c75d2bb076cdab7c4de7b52b7e5b517e6e6a99c1473e402a0c02a3b9daeab329159cabe1b4103d5ad32c3aee1340cea7b6fb6e6b8608fc4c7f69aa9436818b4f62be5bd4e3b7ff30cc7c17fd765b1bbed8467696cd21b69479a21d337fbb8ceada06396f67b863ba31aa611d966ef8746ee9cdb56bd41f7e186cea6d9de354ce6137a3cbdbbecd67c0da391875d54241df2354d59d40f15becee7b41392095e1326f4c03cb6fe1318baa6f0fc8f3560ca5b1a77dab409f56baf4716b885fc7f6acc430ef744f563e2d3d4fe321fc622ff530eaa15fd7c1b6c2c3acd168bd28d596c74557b7065c4d5a387f4257ac38c5366de5e901bd2fe6d90e6f16875070c30e6ad666752963ea2e961d7f955a387c9904c0a17f291d45d65ba59e85cedaf545cd2383cef7f99d3e16a1c939bcd5ed3d45340f96fd9b6594bb717eb39c00ad866210eb89b70c62e416bdb39d65db9ab31dc5d6e317da9aff15829de0783e1d3d9ce99fe699b77f5350973630e19b66acdf3edaa25b7af92cce4abe47875d503cdebd170b9fdf607e5e9a0807cb7eca7390981ef2daa199ce2eb623e1bd5451fd))))))
(br 72
(br 135
(pk 9 37 0x3c7a9472111641fbf3bd2bdb16778ea9fc396397dc1cce9cd2ead2964dae21a49de463b03ce679cead756a4d1c39fb6a5fc0c163a4f9ddecd7cfb3b71c8f64e93568b9efd40910d2e897e6d77f21b45cbfa3e832a89d426fa79dcf17de23d0b5c0f913d8e4445954920902dc9fd2527eba451314f1dc8e238c507515946dabd79309ecf32493faad025ea4f8205d2c51c67c9e6a7dbb8d00b61db5ff699bef35b12bf832b2ba8c55a04b0d2cc2936d493dee69a92efc7ffa1139219aab5cd5fa5bc27dbd9f656e45a20642caa965131d4c165c9f1a61be889ec77928e0d5b5d649bebf4ee3141208b0db7f3dec3d15b6955a7d4704e4cf7927d1a9e10888d51698670ee68ac2d8f8883e079cc42a3f5f6339fdec8e967d9305c956e93f17e23c7fef4a7b4915b5333a61d5a9616a5988f6174473b41c8ba518b0926f394a8cfb4b6a7c49309baa7579b8649b6a4a38f74ce29328be47b6a04fefe9792446925a833d75f0b584f7aa639da3b3d53c6a875ae048e525ea4f690b769de2c18a3325cc93e422f6796891c7dd2b8919f7e4090b5ec9ea16d1a309ede41f15bd48e227313c6fdbb)
(br 117
(br 127
(pk 7 15 0x3f7f2295ba894e5287ecee3b473d51f84e3e0874731881e0a9603b5df60b56ce181ef6df6c7cfe210240aa23a09b4d075cbef756e8bb05308b8993c82fb2d3f9ef20ebaeb1f49a28f129658b8bc5a079ccf6d7419f)
(br 155
(pk 7 21 0x1fd76fe0b5c354a0497e99136f975e7534ef3b83fa7c7ff29f92eea6676c47df812e4b2a594b3e3a2589995afdff4c961fdcdfa2b08f6bf69a7af4529337f45717db4c9e5e3f855bf794a7464f3b0f2f431eae49eba7b349c7b8b7cef0ffdcd23ad4c2f0ebace607cf91996bd18f1585)
(pk 9 28 0x99eafb4d146a9625fb4dd53091b4b6aecb35f6afbce5f95b9f67f5969bb1276afe1e25a665cdf78f0f9abe26127aad24d9bd7699b0f24e25a66bd61e43a2ebe6f9707de1d4dafa5a28fd662ebf596f8c7b5cf79ec9e22390253e0ebdf7473eeaa64fb69ef6f9aa18f464b42668aa6bde35e717205ab863de2d9f24d1ef49ca76d920649edf1672d14deda731698aca0d19a453b4b89ef49724f7aae9588cf9b91324bca4634289346d9190c260edd6d5e9c783cd224dfbca63ebaa5727b1581e52e99e79653b9a0b90725d6ebf30b48e6ecb7a9cdfc72090d0993c7210cf8733f420480f0d3ff12295b8e48b274c0fbde734d12c907c56fa48f32948b4d4d4813ce04bdb61b4969197727844749f610d534eaf964c43a2dba7e295628c491a27bd863f618dd0b749a77ca59601c747b49778072b7133175971721566fb6d87acd01e47b0f49d0764ee2e6832f785c195f9cd19744f4ccf6557cc0f15afce6d4da453954bde8525ed67)))
(br 105
(pk 9 30 0x9f568ec87391595a3a96d4c0ceb9777bdb40f4736c4f2263e7546d28f68be5be3be9068b52cef6bb0d847bc37ec2987a66fbc2169d7a649dd50fc6b6b8ed2d736f88e2ee77bef57c33a349b025dd14b12356a3835b65df53bc23e5a9845fc471d06cef051693396239aa11d2df03a453c6afdd1aae4721ad4fec2d69819861d7927e9836babf2ecb39311a4fc691d471dd36f20d7787ef604f130d848a1ec8e7e596fc693fe49f77accc281912e456ea60df5fb2948f2c439caa9926b57dae6bcb00ef6ee034b8c6fca987e314f20c1f15340c470c4718bd49e47b53174b71db5e78444740a0646a3340afdffdd9c4bd34958f8a9aedd87a8e852fc8e04b7dc8f7978e6ec0a0f3db5da6de6afc11186ddf91930c5a09012e69e537ecf1ee416c56382d4f31cab012796297063b949a06dcaf36196863c749faa59a55a7b3bbef30c5786cc7126f6b730db619444565a31cd55353faf754adf348b4e41f36cf791f8b5)
(br 99
(br 112
(pk 9 28 0x733fee83bef31c41f5c899d24d1de477ad5d877720faedf65a6bb1f3082bed7647d21dc962d35d0ba88b9abb188bc113d42720f91c355c3b5228eecebed5ad2090ab19d6bbba9aea9845a2af91de598fd681227b567a41dce111a47c3093a172674762e838c48e390acf45aad618453c0f7d86812e75af0309a13c88123a169a5b5e2ca5b4d2ad9a2f7b68a26a7c54c63ff33135f697398fae16fe13974e70e1d11fc94dfb02d67a16aa9c8e61cd37e7bc8a8f7354d29b762f1fa78bf39a28122f1deb92d1cd287bede42ff5cb5f75b442dc9c2d792398e42108b4685c5a0e85a9f1442ad63e63ec735df84d8f16b1f33e185cce8d19d9f2b7ec27d60425a2b727bec0e7847ec9cf786af5441e35cc7793988fbc2358a0d8d068b4b8f78eab5ffe8e4ce0afa7d2e2a97966ec216a0f94df713e2a8811b54859eab45c3aea9109fb8f23d766aa2049ea2c9df62efa0a57d8e118395b650778e3b98f8631dc7311f86cd278df5)
(pk 8 29 0x18b38d16bc8374c5e476903d764f9b1e9efbd5a04b4ce457b491dfcf38bc4f16b88840969239f870fa4c44fbb3ce3e7bdaff41fa7d7eeaee13cdca18ad4f71d8f87542d333a04b8bc91da4ee141169d7cee75827a89e44e93ded7fae3b1f3d5dd0486476fb504d0d5771531695542d7c076b8d7e67ca08ffbead540cf3f41f3505238ef872c39297ec3416f95e8c4f7bdb4156a95afa78841a8e69d77e1254ce81cfb1ffaeaa85c741829d486c2018fa95b89aca581230a382d53dff58fa0ceae39a50c15a6776f01bf507cb1178137d7efeb8ef76fbc9f6861a47285a4893eeec9cc21d03d2e880bee69969e77c09717d836311a15e3a4f06b5239bc7ab98237b0a8a3))
(br 122
(pk 6 24 0xead0b531dc4c204a9579a0dee7711e873bdf6037f4bafd75d550bedea833b81374e8e776756cf8134cf3fe4228db5bf265d1175175b48bcbea78c26b760ad3)
(pk 9 36 0xf51437514ed812e48be41f1885a1d1af3b6bd025e59c2dd4d76da43231fe0cf25c23040c67df46ac9b12bf098e76d191721d048c3a9921cb3ed298475d32ebd463c957519f9a4cd761b24df7ef410ea0c33cfe99068c87ee7d851f669b8e63a08af223f5d8d5df37d0e7d851ced2193f45f7bebd54bc49f7d0ebbc5d96d4deafa8a2e04b1f699cc0f1d7c9759df7874ef056f1bf2deea228b791e2e3545e3f03d4d5db9b74357eb6a393edafbae0feea44ced721d440f05699defa3aa0df417dd3ccf5d54d1533384d17465cd1889e3aeadd63eda4661025ee72477975b90e77a0d4a4bd311854fa09bdc70c7d89e27afd7aad6ba55d514e6311d51c19476e8e776616f90f2639e23ac1187757e3f46426e3064d8e6c9ed1ca1b4c17488e278b8edf68cb1f2859ecfdd4ca947f3afb9dee25dda463177010968ec09391ca388e9f744756be9dd268a12d2795e23cf87fb5bf26d4c3bbedd960fa9415bba94e49e49e18b43afb04bad7610fe97749e7707da9a97ec6dfbe2430470f4b5))))))
(br 96
(br 137
(pk 7 28 0x8492cb5ea6b9ac37b6f2048b63ef23117535f7bdb41d86048540d26610ff3e04aff4c4fcb1d673bc0fa8bca2b5e8be137500905d31b03ac28e821d74c3d850da78d06816988ba0c1f9f793bc359cc21d40c561b7123a0c908b8eb613e2c28c32c447505159ce07fd7ed8f8172d3647015df242bda6363ecc519a705c81d39477643)
(br 117
(br 163
(pk 8 25 0x3d84fee7d7ab20496c494b67c54d9cb61ddb9360ea5a325e193ffe5d893b874972075c39196c7324f6e3b0804bdc810c7e4812131692c75c739f4e0793cb6ef04c736cb3afc465c3b9abb59b270f5273534cc2ad7e728c9de62594684fa82fa3e0e3d9c8e1e4f127dd43f1ece44f49866dc74f2b916296b35f84fadfe0e89a79789cda4f2ba8ad0c35e0494e47b449478e526c8bf84accb2189376965193c56de25c24e49b63e1d36e8619c4c861d39f55e893ed1ca3712d8b6563d89bed8f6e3b496475b5fee27221aa90724c309ab63d94e61a6604a3cda6d9f3bc68998e64df826b789e7cd86f6e22b7fb496de53be4f4135b53e39ad5379cc71431d49159f8897)
(pk 9 28 0x9383e131c863cac3cebf49969397e1f8329c6bc11831d03e5f084c1afdcbd413311123516d159e717d2be5734b249cf60acc4b11d9bd5aa5f49157d1893c193e13378ada05d677970b9fc8c1792232c26df86d8fcc5d61f5eb3839597388c8c1a257e7149c8f511af4a88c93888edd897241f0f0e924f3d97e479c65bda4812bd1684d7127bbfece3cebdb248d03f86397b64f4db390763ede391d13e93d63e8373a7b39d9c26a40bcac30e9dfa6159dffe08cb4924df8ffcd79471e4f69951e5f5bb0b2e60d0c7db94a91e2d37a34cc849fc936506bd24ef290db544e68eaab23c8d76e623491798c59c92938133e11d2435e83c924937ebee2f6e08f555f19c56821945fb92fe7cd3078ad046be590519f57f0c7d107c961fe997ec213795441f848f3e90d1e57f697cd094115a7811bf1d863cacfc2b96a83e038ab24e5f3ca86bd75))
(pk 9 30 0xa239b545c43b73e24e89da792bcfec9c135ec2b39794d51c39730e54893e3b2c231b4aab5e51a0dbbc9fd336ddff84946b0db7238774d9c224daf341c7e4384c9359f88af5091e933bdb544b641b96dfec24efb41f10d75015f7b69cc1f794e5a61d5116a3bed253a96c57a18d397a47faee8befd42132d196d234945aea93604bec28359d8fc93ef5341b0f93f2a1306c74ff3abdb1d5c8c7e99fe5ae38e7b5cd754c30d6736ab68aedb77db496d8450c1baa134f8681ee696d76daf523698218663db5e2f9e74648a7d243df139f28d2454a04b6e3de19dfd649610ebec2305ea1324c568ed413ea29316b6e18157e5602ed38f591dff814af0ad6c8cc3353bdcd025769f6102baa08d7d88b499c3a00f0fcb59c938d3fb9b41ccebacef26d2486d2f2875ffa69e17c136867f3eac13d7560df85f7a062d31d8f8f6ce922b3bcebfb03d3e92a8905d48f2c3a0aff236f)))
(br 84
(br 117
(br 163
(pk 9 27 0xe574867df291b990e7b1cc97138d2becfb78431396f0996fcf693aedabe1a263e81d9ebe6c9c6aa32133f5eda0506e2a5509b1e134b67d222663c47fe1c3fd0b44de5d2493cbb74f10e722bdffed94afb16b57c358fbbc13459f0b6e1c8702642bb1af72544ae638790224e63c5b049512fb65ff3a5291acaeb6e6a60141bef398b457b7868eebb7d79445748ffcfbf60b70f37bed3d2691587bec3426bfcc27793d4a70ea6b8b0cc32d06463c4472f6ea2b0e8f60bef725195f83d2e1564bca79c197354b65862c8f8723d4a3b92b2b9a1a498c82431e26dee877922dd25fb9ac238bdae8e9657e7b694f2322e77b0d662b03d4d59529cafc9e09f37e80946ce0d52191b92f1433e75a3168b916e84cdcbca47b8eb65d18f129524620c987ec6759d4c991d1d732fb4ff7)
(br 169
(pk 7 26 0x44be39bfae9b7513bfca47a94b6daad4c61d543d11efe93d39dccb21f1fefcde5175527055b9a4d6d3ca8fe9b724e8f32c87dc822c38b6ec7fd2324e314907c3abf2b0b12304f6c893dfc197e1ff6efb412d7d902458aaf92730e08b99de6bc18c93bc57d65009c8bf49cc3a4d0d7a3003c49223a422dba79d5daa26e754bc7ff7)
(br 160
(pk 6 19 0x7b88e89de7b4a8c3aa8edc5c87e8b7457cbfd20c875d4f2889af735b41f1d4acbfff27a09e7)
(br 178
(br 127
(pk 7 24 0x5547b9a77875053e7b03c1f39812d22c6882619d2becd3cd807bb1f79dd1e755f1a98baa957c13f2899bcec9c0fbf11ebcd3e5e74ad387847aa887bfb6b38763c3a98dc6bd057ea21597cd2670f987ac4588f87da39b7349a10e251edf64f22d957f0961cbf4f90eff04d7b36b385a44ef1ffef882eabebcc9982d5157e8d9)
(pk 9 26 0xc42fa3d66ba849c79acca5885c2ee4625946ae3c0f6d495d7f9b799550e5c44c751a1d63e4f6d49d4c75976a658acb88ca1cea6190c39b84d75ac8ec0f6afbf8da934588641379d4abae2f291e2e1d3d8ae09ef14f9fdb38b4342d0ddb9dc7fba21e191fd3c9f5b19c749f7b3dd7eea189d6561f01f728c8c4362a0872ff64455fb6e9f16ba9cc63dcd07c5d8f8c50c9936fcd794fab64e8c83e33c97cc13bf0e5d40e159ce00be730e0fb1f3d8ba2a19f6ebe27131194bf078e7fd330423120b87bf63e33c92cbce2b119188d541597299874a2f64f3981fa41877f0cdabe3b7590c57cf384c93a4e71ffef61e3bba97f05c9621a0c8d4d3e7f5d0d4cc76133998b6bde0c1edcd6721a0dc8ed51281eff02544c24fa68c9ce587494490f7f83eda3ad17587c3fb85f1701efc266fee69ccac5f966a668f21ee6aa975c49e1a2d07c0f18bef21eb2daa26bc7576e18df90f63ec3734e49e9f11e61e9504dc21295cb8826bda0e93ad197d8f7a40f2ab6c19d533a4bdc4f778e91))
(pk 8 26 0x3ce46fa7b09855c1cf2e7a267cd308492d9ec902e7b1e49a6d899f7aa7cc5fbaf707ad7d9c3773232ca1855a6639e3df807112e90fe6ccaf7281230f60c78426566e1d59bdc7367759f7ca3546bcef3d8e6bd8ac5a9985f0e9de35e89074dcb5eb321e444ffd0eca8e68c86da2eede0c0f0d7f3530d78f7d52b5d655d712ef1da61218f26633bd945e77349b5886ebf1af3d8750607c145)))))
(br 135
(br 127
(pk 8 33 0x4c1eda6756cfc5587ee5ee49c393feb3ac3e3fbadec16bfc515f0f55a1fdfa7baa55188bc6d212e4854a3545a7f0870ada888981eea8e4ece6c3842ce111fbef2da9a40cb467a563ef673604ab4ce729e0c44ece9033cca9a6b7b15b1283ec339f4b5c7f07936ff52b9a8c98e3dad9de6b260ecc4132f23d8f8b9627f1fec90e6d86f1077a40f7f8e85a7f1097eaa43c55a21eb9a77bef4a87fb55ac7c63b72c874dbb7bb1fd76bf188bdd57146452307dc564621be504b2098787e6354abe00b6ab5323f49f86ab5095d89e591adb9b61949b41ca55929b0717d7ee5fdc4da8c3d8df239822ffb1fc3fa78ec4c4f6713cac5be691afd05e5c442eaab4622f9f)
(pk 8 37 0xe50525b47bafd32c3c3d56a3c47d904375359fafdfc55a0c1ffb61bc8c45cbf17a12a22ac8f45173083e83461dd44f2b2c7c5f1af0ea4dd53d99c0f22625f956c30f58796c1f23c5d069299e2218637fa45f9108c1510e9cdb526ecdbb70db27cb42d24e5fe3e0cbad0930e621dac4bf4cdf34133a2a9a2f24ee3427ec8d549fb61b9b23172da0c1f0d4f119bf1de9e5b49a097e62848b5cd758af96bd15650b70f344a5d4d2cb3aee24dda4634bfeaa7c2675be185f6136d243a2f5db4889cb512776f9bacb6b306dfb1f0eb0c3d40cc272f2222fff))
(br 123
(br 92
(pk 6 19 0x18723c32a50ea88afbe632936d4d8f8fc3fc3d7e1a773272c86dd219368306fcacded9dd4a3aab36eb90eb8e2f7f174e4b4ec87)
(br 127
(pk 8 19 0x2944cfee40f4998e6bfe55a6de64a56d9f7a32547f516a8d296ccb33e1c952cdf8b9685cbcf617113668af7defe03cadd094c8d4079fc6c5e0aa2bb7b032daa2bd864f3590da957e2b050d03eb42d0b6cd464578b9641e6686ddaa321d52cca1249d145c5e09f9487ca82bc3217c8cba576a784d93daea227bdd9afbc57c3d6dc8c85e7f958a3d91656b455450f85f0ca1fc5b2847d9a6393d5a15f7f0bc3e1908943dbfa55d6eeabef1fcbac8dbfc23f93f5d5a61d16cd5946dd)
(pk 9 30 0x2e1a7706cfae3ee8e4af9660639c31782aec7f61c3f9722a210b975685144d977e13baf315f31c22771a16dc78b8f756ee188741ebed755312e1e594321d85c5fd0c1868bc9b20c2f3f9723742fa223dd6a21906d8f2608f2ebb234a1d94abf1a2fad2fe64eb6dd7e2f0f4e4db8191aeb1cc19ce3b7de1ddf8eb1b2e2261ebe6dbb17bf987d14f0650fe171d9df6e36342dbb0f45f4f8be542a968653cb26ad63ec23b9866ac3d3d938ec157611550269f7969dda81ea215e8a1354242618f4550f8a12143cc3e74c395145c86cf9f793dc385ac3ad06e3f75ec2e15f2fecbe549586615b27cad1ed8dbf865ba5d912cd27ebe758f41b939f3a25f979876a6e3f90ba2906171afe7713fc87f4f4d8ff325356cbb30f4a0bbfa28bd7e45894bbd4d4519d61949f722ebb6dd0930e26e889f651d)))
(br 105
(pk 9 29 0x1f67ef71aa610caad1690cded24f3f8126af6e2188114f0531f0da809a68d41e0c48985798b4ee1ace23c5a6abf08977171da4fc2d56a6cf7c7ce38b60615330d3df85c5c783ba40cec5b6d8347dbda4a616dc93a95a5f785755c49b6181287028f6d5197e2e6d95862059c9ec33fbdd6692984def23549b02456e2ef2e8f3744f4c8ec6974289ef204a32194fec343844c4da4df167219bcc36a15b759d14671a3119a4d90cb4677bca97e8e7c39cad5953df7baa5b188654fb1f26c44a848d78f744df12eb8a34cb5f52b5c745f9660c7b71453116985861cf06de0d97c1534da25c5f858f98442a6bec2d3131d3ed5ef748a2f8c51a65af9f7d286131db9a4c31f88462d4dc5325aa56dc8683024bb090ae429bafa43296dee39d5f79529eff605e27da32f0ff067b598edc444873bc3b761ca7c876ddaa9aa50d7dc1)
(br 99
(br 127
(br 112
(pk 8 26 0xc7534dadc846c6a9abcd54dce8a99ce16b76bb6e1341bb2bdc84b4d71e837c842e60a7e1fb33deb706d9cb8f7de9e5f9abca2a554d0f586670658fcf9f78e8378d9a452296966b5ecd69768a3c2fedb8757e328426a03ceb56c713f068dbe75941f17078b8f1f0eceb32f3bf39568ffd385a0f0e9883601e5b648b442d550859d4999c4245ae9cc3d9a2156af3510f8fc8a2d953fbc2799f5f44a3573a7f0d8fcce35624594e7c39516c650d75d147e7247d3416f1317de9)
(pk 8 31 0x4784fd7cfc2d8a312a81ed4c4fb21944204b89760f8845a10b888a9a6721d054a15bb084254cfc1b4f0fec94a47826908e765b1e763c5a73ac885c56cb20f06647c27483d37ab76e172a8c468378af9272663b17cca796d6256a89e26684e93f449648f58a0ee269194552f03fec2d0fe64b40773649d5a6b52aed1487b9afbd3c0da79b7bb6f1aa24ce312a6217103631e9ee6a545af3b3ce439acaa211a33912b4784ff4861f4ad884e906aa3dae9edb8c55a7348bade45d041e590d2d9accfee6dc5cce1b7d8ed2a07df85db7064b6a53eca2579195fc363cbe1e8bc7e5b37887f082f67a9e0dbf9c89e3fbf05a9ece79078651453c0f39bef416f3cf12d8867cb20d0d99cde72785fc3d07c5b8a0dc4a37a8d286541025c44ff2fc2211116c1e314635f4bca7f1f))
(pk 8 30 0xce36efb3f61a55ee26e22aac40c8fd3c939e58221cbf757f5db1f231a7244c22d0ebc836675faec32b3d7dafdf7b39d449e5505762f351709a4f10aca39ce39e9c93d762f09a1db3420ee1d06fb7e117aedaeaa7c50465223b1fc629f2d1063291e8a14450a1ad098e134881efb6b875544fadba7de8633d4f93d06fbc76363c0a6b1dbc8bea996505d5868ae43bad0c71f1ca3089a8e94d2f7424eea0a3558621faa311686c9e3ce578d2b4eb7f6be992ab38397f5d7513fca1343a8ae6acc5c54dc7755d6733586a0c7f438ec0ace1897ece8c2a93c42e55a1e8c45ce63b0e8c7b9a87eeee4f8aafb52a281299157dd05cd10887de39d6577a12167a2ea684d1d9d55ffd8468826a798730cb43b74c3a422696a16fbad9f6836f))
(pk 9 30 0x11e772fdd454cf38febf67127065034ac64bb647f46206756fc8f941be4832cda17241e91ca6c2f8aa0bbf8d15e8393636d26b27dd2a8cd6dd4a99568fd06e3df8efe4674626dce185f4fe3e30ccefe11bf7969233136ae824115512b7eea465e08e1af3534f3baa50b90d026883b7736e094427b5189d46a8b4836763e2fa88ea9f33b0caf17befba953bdbc179f1865d8fbcafb6a9518fb5db9bda9b4a8f34755a5af75452afbc6a9de67610623873bbc7a8426a06fe1b75f69969517debccef41e2349d567a9b56bef21ea27277badbb1f024c23a20efd045e7deebee39bb0756c890bb891b669acc730acc761d075bc095281348e90bada08fbcded5cbc9b7793986fd88f670aa5bb35a4b35fcc74ca94225b3fa8b6e2d89127132ea3bf340916ea0bca24b6089aa34c73786afd95301a425d4a79d7682f2d22bfdb06c5c1e1af1fcbbbcdb8c54a0c81e04b0d0532fbcef2dcffd))))))
(br 105
(pk 9 31 0x5d52b6e1302431e24f3085c6d8d1c3d299d711576e0b26514855a8f33cab6819848a5a1af66d9ed1457eeda4303c8f794b6616dd5a43a382d3606b3b0c2dde7b85baa3a13f159de50e9846ab6a069e1463e70ef28b16a121d23e93f8e2c3528b47677bdcf6ee5d7386b4a066d8d93e13ebf9503c159c58479b3dfbd8baf61d1b34e3e03d1ce2c3213bc2fc8eb2cee33e34881d27cf64f33a61049de157e473fb0dbc5fb39364f1fc748ec7c09295874c3885df99d9663875ee5b45569de61529dc9e04a7c34dc1ceee15c447c9e6f0982ee888462814acf71b05e983e5e025c4499b91e1a8c91c893da66f6d33a796c84c1776ec6d84aa4e70e2b4813b5bd10278ffbc2f61c557f71c30253e49ad92be52335a178a61063b74f8950796856b66195e8af2b6d4d30e0c56e1bd97e7f186ce9703cc32bc5e61c523cdb49bca9f4f018e3e902ceab51924a578f7c4c25abb41a9a6bef28c7b8bef04a4c31eb63553edbd9ba6dd0e370ea95a8354a27b511058ea2bdd645e438eda61b3dc1)
(br 161
(pk 8 23 0xa70eaa5ffe77a844ce0cc3ab42f9f6dc88124f12ffeedcd09ffe2ee18fbc41b4ac327b6ffe44091c3bb9b7c7da85e089e2d97370dd9cde3788985741f02c182ac176e6252969b7bb25bbc5e30e25edfe8b51979586953bd6c372cddb8249f33bb84270e345dedd3c4bfa7dbb17c11630cdc1de5bfa932797ff0bad78459d1c238bc9e2f86257f688079f50e0a4f338b3791c136a7739a0d0349e9)
(br 112
(br 123
(pk 8 24 0x17aeef4fe55379865aec78ecc2819b7a130d3c328c30fa295964323f83235af99ea29b68e1ada9870339a89e71db1f714f92c59864b2d39c44e1d8f85d3db70b6b5c4962c777e3bbca96e2c7dd530cb42c28267fbb13c962d071032e9f675b7568ec42c7dc79d7b0ee5cc32d5691c8f3bb1f0e17915fc8e9e27edcc7fdb0bb1f7b2ecee4c4a9761279fce1d2cd71426828ac960f5f8e1c5b1f016c2f60f56ca65a079c3ab70c25585ec5559432ac9684d568d1114d6196c99158e6d82c7f7b0f41f1df111ee2d7c2d67aa45dbfd00f1b0f87966f30f6e0aea9f7fb605f29d5e2bb83)
(br 125
(pk 5 11 0x1b4fa85030250639da8bc16c9a78570493bb05)
(br 117
(pk 7 22 0x70e059f735064b5e60a8aa103d06446709a2574989dc14fac727d8470e5a118303cc7c849f05a17b3ef1682fb66dcd255950506442ea04dd2a10487bc31efe978eb23d4295bf03cea7f26ded81f2f27fef0253c256cbdb3d5f9277de0f8d515a0cfb8fdd8c7f6e4f928db909fcb123d154e35e1af7348103d2c5d6414267b7cefd4aa0d86b65fc1)
(br 101
(pk 7 22 0x2d78f313fbe62f454bad0bd543b7de9f4b6a2e1a9685f13734761418f81f3a6b3490fd2d391258283dc750baa352fc5dcd45b5e2a6352d4b2fc4d07c960f3e9ce56bcc2df74fa852a4f930bcd52a82ab77e14f954567771d42ea8a9a5828f65b863583)
(br 183
(pk 6 18 0x8bf4bbaabb06badc8846f318a069f27d159c1f03c0d220fba8ec0913e628a9e36e08eb06f7)
(br 110
(pk 8 27 0x1d462476979454cceaec6a9863875f9fc31ad2ccaa9bf4c3691fdd7e55f978367fe69a4be2ad7991e896dc5f40c6d3ee68ecfe079cc34b88f3fdd8b2e77e9a4c576dbab40f0d4f8509e7642f9890f0d67411cffe3d5a5a3c7a57edf9f6066b2f3e74c2ce1877582ad38d53586dcd5fb0d762263fd177f41bf2afdb73f9d4869e6d50667aee3fb491daf99d41d7681d09798b64decc3821034f37bf7)
(br 97
(pk 3 2 0xdb1d8db75)
(br 106
(pk 6 22 0x5a22e7a2cbafbf0b87c320e340cc9e8fe13439ebe3697155a5959d2d0079969fd27a0c99db34c5cebd9dc2dab73a9b6069ddae3e33ac741a06a1)
(pk 9 32 0xe2eab39ed99c954b314555375954c3134eb1b9eb9a6b5340f517b06b98cf56e7de1bd50cef5b1fe8228a9f30e197a846b061ed9d0631e355457ec31784d2666b7718693479b5f22758a9cfbaa6140dd40d33baaf6317de18e3ea1419d45ea276339c72cb386a0c63c46763a8476610246ae2311aa4cce66b535dc19d61509d5ee07e524eecaa6fa1a1404b3d30fb8d413526127a44d3b56bd845d6310d517731c22c35d8298fb71ee84938180fbdba85d2fddce155a9a1cc6cb9ef7cdc4b117d2d76170a078ad674c4bb1342acaae5df85e2e1b4f812bb03d2d7e51f05f316be0705f310c966a2bf9760a2adf81e3fafd1207987ca5d899e3d8f644cd9e9e596048c39792c3ebf818e207954c7591b0c59d47984d7e15349765055d8f0e9f22908aa091bf41e3efd272b46da2539a24130f8293329a2689e65794d9f2b6a9fd0ce87d8478735b550bd86b26f73bad399d54cce82a4a9fea8f6ea099854aa883e07efc2680fbdb504d1af07fd3b9366b3a85c026e1c57a1e689b340f34b63dec5efc2ad30fd3b82a4e0d82afc1f7146556ea126cd67567c363e5a3e66b869f5d89517c30d3099d451537b69ffadb)))))))))
(br 91
(pk 9 25 0x7f9a8b4ea670e9ec8b6533ab2db803ecbfe03dedcd8696a7a087447db97e1bb217c9833ac38d86c25d5fa36e58368414a10d770fafe8e2d6de9436c5a9330f3d63e35043a3722278ba5b1f0e8dfdc2586d5a5b1bfee68289e7b6dddcea1d7ba186aee670533a1304834c7c3aeedbf101b5f8bd42f69e6da0cd4154aeab1f7f87456de0d411693f4c7da5296fcead319c9e14131080f3084c48f4ab4ecd4b3117d19418c7842558baca7515f218c3134255664098742a664b4a98ffb61350a29bc423d2c8ca4530f7a25e9863cb21d7bcd2184ce63b256fc966e69ba9bd9ebf9149765662f076e1b6e75afb3d1b1f1e72dd53bc279d2ac9cf9a038be134563e0a2141223b8ffc4321b74ae2772da08d0176e82f7754ea67098dc190d048f7c33895a094a3a3710bebaa04978b)
(pk 7 29 0xdcea0db7ffd3da3a9abb73a27a196ceab2ea99d09716dc10bdbdb9269c3bef07d064d8d50d169deff3a96c58f70305be9b837294b6e6a26c9cc422ac95bb4b17db8f7f7887e24da9a528245bf5fc47a3a0c174b089eee4ba2f704f77716dc26fa6e7b0d49c114abf36cd6a2824f07d154d75542049b7933eb39d5060aff616f0ffb726c5a30ffbdc34ee827bd311)))))))))
(br 202
(pk 0 0 0x0)
(br 198
(br 96
(br 117
(pk 7 22 0xe693e1db2ce46dac3736546eff2d9653c39967f735ce8dc9ebf3a9585b2b732eca43241e7896928691ed37110fd20ce384879d76cf43da5262569c2e963923bb339062bdae74bb63e2fb9d6051207c92ef9a92b78479e88f1f6d7fb4a8807cb7541d7689220ef3ce75490724cfbb24cb4a9cc2b64d0eaa525767870df693f253dc1)
(pk 9 31 0xd33aa58d21ec6bb6786c3a475127e09e5c85fda4f91399a95a1c3984372cdb31c3a8e0ca060572d1c0331c1b1ab27be20dc8120e2a2b564e1e5a7caf06b994ab67781b529e6d4bbb06cc2930ab0d645f3c4bda23b1f9f5d9ad7ab2156a2905547f32ce731d4a4b5b590a832bb7de0fb9297185a9fd3ff12a4a822db2fc86cfe791d5998e3be2d3ff3fc1f424d6b25b61080d15e6a168facce731ce1ffc54e6827533b3cdad49e9b097e67c76bb513591e47278b9a634e5a1e77b38ac8d9e95398dcb7ee3026243007bbb2674f9b955d6f99765f21cf62e681055954f9bdfa0677cb0dc0f4b21eeb279bca92ef69ac731d6c219baf1db6df976879de0ca555b06d31a4d8121f3dd8ba596bda25449ad069f698d21c3777accc2c68e1b0e889a9cc9125e659653db43a67357f855bc30dbcb6493f9bd8120e0b59663ea23a4f20d250703c097b358d6ec19e986f72ce22130545f4144b53514a88fb47c1939b193d241fda7567e9))
(br 76
(pk 0 0 0x0)
(br 189
(pk 0 0 0x0)
(br 180
(br 90
(pk 9 23 0x1741f2d9ddee8186bc8374cd392b6ff0986c76bd2351175a83c5b77258d01fa60dc1bdce2461b670c29fa56f20c582b1a16bb244d12775c8611357ef739418ef3ebb9e34c24e64b1a164fffbe81ea2132311e788e01b4dd06c3e6d2f81f2f295077a00f2fafda61f6054a1ad7d63b99d076eb48df9e7f36cf65d6133ef4ba37a0dcd92b50ac0f36e481709395dda1b687ff1ee560bba39da0f97a0f494ba354788c7db49b15f1dce4f68c98f233cbfcb5e90e04b3c8e538bece34d76fd9e0c4f7fcacdb693f9ff7a1303cbae7435256a07e4c48de2d3d8554a079fc81f13fd6d05248d06c09b6d30d7b9dcced7867d06c9a65040f1b46bb81a4700d8604bb84de5321b8320cacbbee7d6f69858db2d06d32da8e92ec9036eebad20491c832be23e078eca5e683e4c8d05ed29c5f6795)
(br 160
(pk 7 21 0x175877f26519f4124dec3abd1d85e775a6f7690f987457b9e7f88b98763b9bdfe224f75c9b5127f6640fbfc5925510d84e5d14e79ac9a65ff0927d0e5f9fd9f4a3e82a7867bbf379f7cb750545eed33ba95ac5fb596c76a54b2b0b7a49fa53739a4b553ead92e9505a42c5b371ab98af68a5963737b4c363b3585c9)
(br 48
(pk 7 21 0x77cf846e81e13378a52c529e4709c47e8eed29b3e8e816df9e5b13e2cf704937dda7d0d3724d2a29fa370b21dcc1b06e52cfcb7bae8ec0f9537a0c94073d0d63e156d2393d9e778a989ea523e18ceebe67a5cf874e2a523fd259b8ee23a4d22d9bb09c72ee93b875057a52a5925d4194b7b5)
(pk 9 28 0x3ac8e135864c93cee9f13e4e5466906dee2e39f695a6278b27c8e3a5b24e092cdc0db4ca6540f4192678adccd6154686b6636c1be34b2c7b1acb639eeb281c5a71f98fe491be386a63c1e03cc29315f3492a712c6aec10ec4c2cad5a6137bc1a5e04931262bbb2c873bcbe4b25dda241de871e0c3afa365bcf107d6f70d510b17c4487731079ede2eb1d9e47399a9bcdb2cf4e9321d486e46524fc3bfa121341af4a5aa8b5fce7d33ed13c5f23cb115e94e7f29497f9ab37bdb39a086c6f673eb6c1c6b9e298320e930482af97cbf53af5d6d4ced7744fe9c521f1fc97f4de82174a404a70da127353504ef23c1732bde22d78964fc96a7b7b77493a51065a1c81a95c52579bdb3ba8a0a0da6f76b1ae9a5d49bfcd6b2b022b3f8bea6a792ec8d6645af5d15b992d329321dcd604a43af6c6e7367893bbf5646a9ea2f73b85ad9248ee26adde0db01c9117141d32b2a2d31b9edfe17c79adc22529216bfdd567dd2d92a8e0b06e95de7d8207925fe7b0b513fa65cda94db6f0b775cc6ff3e53))))
(pk 0 0 0x0)))))
(br 204
(br 72
(pk 9 24 0x591120c0f08ec3f27949e3ff31b3932d5b424dd311d2496f3188bcc10b8a845d4e3f72cff79378bd76699671fb3ff6d108faa0d266acf23457f8dc44f66b490a8e32cd59e550aa2a0f92e738c542fb772785fb9d55a7eca6586e69d5e5fe473cb53b8c0b52235c68acf1ae57e73279e1114115b9ef65305f3db444f6374bd2379882ede1482dfe241750645992772784deada468a82c0bfe54e3f62349bb033b296e6d8d15b577442ebf1a1af2f16511dc8c8bea5c2f25d50fcb4df1d508832e2cf2ea1775a7976fb2225fdaecf68ac31f8bceec6f26e3b9c8893d1c59d31bee33c09daa558f487415fe2f0470fc873a43af2ffaa60fd3d1926c2715cc9a4ff269630a39d3cf8f6de5c15393793ce74f8b6981fcffd4b8d7dfd)
(br 66
(br 127
(pk 7 26 0x212b61375a54e66f5fcb5e8ec143a4f2d8b65e733bd2a2c6ad6694b03ce6bd35b3c2a0a778bce49ef63bc89ea271a7d4b72609b4c51ff4c13a334d9e4f2df925b691a398c07911a5df6ff)
(br 160
(pk 3 3 0x1ffd5eed3)
(br 177
(pk 5 13 0x1d5bd2a47df637db6b78b84ef70d13ffcb39e04965192f684c8ebb83)
(pk 9 30 0xdbd920c008df6f83172c260bf29e709c350303ce639756d24b51331fdabb8d4d316621cd9c03e5e309f3474f64882ffc67f524843f1972393ceead03de5f67340c726ddbed26f8498dccb25a1d26bd2ef2737d92dd503670425c2a952d93de40ff53d488df6723c8e93448b40f1137a068c97fe493b03d4b64e13278d7d9c8fda57a3b309bd25a8ff6a7f6bbf37d8cce61cabedfe73231faf4be1b7ff27fab9d09df6f29296ad309ab4dd84606309b20aeddcd9b67dcb3db134477d94c4216e9631249f091d618b0ccd287ab49ff20bda0b75357f85136bb1ce99a78dfe05e5b6f2a2c166a7e048e51c41a59cb4c442cba7ceaff770b8fc15cf88ee4b0eb4fca06470b31b98c7888be4f56bec7220fed2cf2348ceb2e1d398124f6723ef906ea5f92c88ee5d165421e96ebc67ebbf70dbb79b643ef8b2e4345f4510b1fa96da64f239dd26ad793bcad7dfb9abfc2cb78b0d05b97f91e7c3ec879ccf65b39f7d8c5869ead36327b491e76638b091bec6750d0517862edbc6ffb36cd48e8a8c1cd96f7de8a21569def2c6f72db4a4ceeff619a95e37a6c56fbf1cf))))
(br 60
(br 210
(pk 8 25 0x2e140bdf961a5fe99274ec815bc8d860bc6ff31ed3cbb80359f534c6b4e3e63ca605cb5eab49ed2f77dc799a6ea051be5a6c3917453eac8f5096cf3b6e1a77234f81f2e0815817310564832ce6751637efe8a0641fd904ea271ca30d05bef4c37d94b7d9184ec3568531fb9f85b279769fa2ca7d45f64d8fbb2a20b7bdfee4ff1a5b05e927ef9e5cc317da37d45cf25ca8c7f5f61ad4d32f)
(br 105
(pk 6 25 0xe75db9b7a8fc6af409377100c9b27857cbb4efb19bcee3de992dc8bcf73df1851d6b3be1a05fb02ddb4cc704c7061be7990e95178b0552b39961a823778fc335)
(br 217
(pk 7 26 0x27cb6fb6f829f06442e3ea00b0c8d8cd6e526f2962efd4d6937941f7239be9e591a33d1bb8e49b41679d401358685e98fb5db18b56b4a5a55e48e2d8d11bb8bcdc516373b4631ad4c30edb415768a2f18ab5e437d48ed37dfd24da6430a859f48dad1434e74948705fa8e74f59ff)
(br 224
(pk 7 20 0x5c8c8e4d9ed153e39961853e2fbfa6da416f06ff91dee5b534b88f14c6b1e637566d3346a855e3c9efb1886bb809e36997fa63d26f89687e30f5a59e460ca5446e75d92cc4f5fb34a1c58473be32f)
(br 77
(pk 7 20 0x3acdea16dc9ff764b66ac36ddf63691cdfabec669d5b71cb9b156f5431ced494871602b69ac8cd3b74b792ff48e0b7d1a39c6bc6fa8191ff9e5ee2f23a08ab26c3525d334d8cdfe6c9e465b0b9f)
(br 63
(pk 7 23 0x55c44fd49b1a7d4de2f09e890dee4f2e4663edd3c82e52a7bc8f56b1b9cc9a0b156d3571df4b0593f9b05d3c68e7fc6f0bfb6985e7c174f71f20bfb98e0869e769a5b9b0b77)
(br 49
(pk 7 20 0x3793f7d8606a8cdf5df21db71793c591c2e34738c96d49672161af57713fbfa602bcd9cfbe4aa7b191cefee2d98d1ceea10a86ab49e73ff98d6cdb26c8750806ad63edbe923a7c9e9646f21ad37dfd)
(br 35
(pk 7 21 0x1713f7c83df4fb1ff527d3d7639ed3e69b4a8c4f798f6efb178b0b7bfe3c6dc5cb0c62cbbd5b45e470531cb05ff93fa7860cf05f5d22f63e3f7fa4d2de4b8d68ed37db6ff4fb17ab442f2473b93f8df5a7ee56bec3d064aab34328c5b5152df4eec6d3238d)
(pk 9 27 0xe282cf5f9ac566f025be2f6ddee5fd5e46ffb7f91da61ca8e93bed1de584f7da896c8ed24bffdf227192f6a190545eefafb46630cdf51a16d36679de8a4607a8868c5f6638330376630ddbea0df4fe6dc4bcf9772a08f63d25db739c9e46df4fbed9347d4f9727b6f2520a1c5e2ce26da2d33fda76467cf93c5bee17967dc4c77517bbed19ea34bb1c86f768a67e3f539b9f33ce38c8d2cf3aed934c7b4c72534a1da62f1636a7cd49e462f4b792e1a234769befebeac0bcf0519e2d2c15a4bbc78df9fd302a5ba8e4df2fee417bc981768680ae92e1ad37d90e4f78ffa792784da4f5fafb6a3d4bb8a59d414d5ee2f796dc8ef1e1a9f3bb4c161a2f419d5a41467d33ba1e18d2a6b1f71f5514b7bab42cf5829f79178e487f667bbb191cdc23a5a7c5a5da62be4392f7c2a6dc59ce4f0b8dff3c39ea302b3235694e96e6dcef226f4dc7508fcf55b7f8bb1ef88ef778f7dbb8196fa78fbdf2791d8c69a7)))))))))
(br 54
(br 105
(pk 7 25 0xfb058bd6ecb5e49dd7646b4ef8858dee8a7d8c5c9d6bb6d5eb0247be216317c266e0cbc9dcde276990e412edc90e5b081d935a0f7d8c6bd820ef8d375944403690b05da737907ca4a43cb0e66f7a91baaf6d2e6c421990f0655a92bc850de2c74c697862f2cb5)
(pk 9 33 0xdb9d58ee748c03692556c6fbe4f0591653064d5f441d242ad3ee313f687ffe1d77d9efac635220cab5031a1aedddc5e0d4198e3b5167a2aec62ad40c142adf27f91062dfe774306f04d5b5263e62c15650645e936d117231fafd69bfcee13fd5bfe4f5278d1ea45b6ad4d842171a17ee6f85869bde6585c27a9b27adb8894426915508c587ea0b967d0c9665446d439dfda7d634b3706fbec6345ead2cf90c68cbe989ffe37c428318a87d434881beabd18b0d6550ab42de5a5dcdf025f58c2fdcaf0895ee68946907445d9cbcfa9d9eed61128556af5a4d52fec17d369015c62f15e3f5eb4c092e4ffa63773dfec3f27a2b3d763159542ad7d8d0b88bee585f3601787ebbec677aed261a2f0225c6b53d4db0a3937a4d9c3a8ba20fdaed0356c88fa93deebb3b87a1addc42a1024e42df6bb7f6d37c06c62f5ea29b6ad693709ed7fc26ce45643b6ef73bda6ff4323963f87e9e968a9337b4d42315eab5f649b18c55aa1d217f526869162d7bb4cea639b6ad79df0f216e5cddf5d90e819d688fb1b9fd0356efb4d3c42c6109185befe98c6823c6fa4b86bed6cc60a6fda39ff61))
(br 48
(br 122
(pk 6 16 0x7f3f2e09cc63df9d6124fe317d7605bad56da6a31de7ff7c4931f7c5f5564937f4d9cb6757f9dc15fb1167aa85f0c85f47)
(br 92
(pk 6 15 0xa1fb3cff9c75b21984f3a6dbbec66ddb97e2f5dc918f5a69a386bb5eacf42dd3af37da85dc6fcb0b4a9f87e9ea031ad9542fb56e9)
(pk 9 28 0x1d61795064d2b2de778ef4f17bec4fbd64f55a211ae382a120b7d9340eb64863f0fb73bcb64f84a28bc5b4fa91cdb4b2251a77c2c177b509bc2e8ab49fcda0a4ccfea954b69b198dbf3e0a7725a38326a2f11fc9ea9f8618c037362da75591c476917e5ab54241f2fb278de7a8b693ccbdf094b269beda4ee377fcb1ea5cf526b79fdf1655608bee7dff2c9e36e5c6e962e3234884d46ee27ae6fd4ef21d26c6260be7fb2d35d829abc7a32bf6318ef25b7f9de6ad2771091e5f51f2082f1ab4c7792791e4f41622d3693bd7e1ffab18bc142f9e416bd61b71649bccb2e4f2b4d3eac7be1298c9fdf355268f38c160b1eabb166a956999373cd5a4fcb13cd5736f2d3658f7c511642579bed2f247117a93f682559e5e35691de5f68188bc78bd766a35824f9219f8cb2145aecb63740d5a2f413513f4dfef2fb610f5cf36316ad3ccf8cf316019369f78f736de6ddddf64f152092c59abedc779697bc5b61a488b4c194a8bc9e4ad937c96ee1467fb3ec5e966e0b7975f71bebb678b4b796325e98df448e6a20f7e0863f6426b518018ffa4d32cda8e462337a2f9088a971fc2a9ea17dfd)))
(br 42
(pk 8 26 0x791de5b485a54b889bc9e631bf4cb64779254893f7c391ff11abf64b2f1feecf775072477c8e2f5dd10b9d40f34e7d143a17f517aee08e66f22a8e93bd25499dcf79f37d3c8efbcf19e5ca182c33dd2d5aee4f31bd45a30c293a6c64f8b0249e472d9dd057627ba8d1448dd796bd664db4d925c192613efdc63936a296d27e1550b0d9e4151725b3d4591c9fbe27bbb18bcdc0c63b1a3f7f6191ee3ea1cc77eb669c9bd2cc215696faf48e925df6d413c4f1fed4526d66919cc76cf17faa5af48e4fe99ea34b87f4ff27119fa50949d56d35ea5a7c8de48f655098ead7dfd)
(br 36
(pk 9 29 0x5841912127e11949bcf35dfa8e748df895d38b31d5a699695353efcd930c8c8e4f37c985e492f6ef82c4da3e3016669bdb72196cfb8498e9556969e585f6af2232e9338c9df238474da7de5a68a938cf5da561a5446a85a6c8cded34fbc82fd514b85c7fcbe2fb23279bf7d0e098bb5861ef91d42ad17cb7d93de5ea12f1970bd13537fff89fe477946213be44b25026f0d1cd509694515e373797114918c38fdb82b888a545e5c591bcb4df6424f98c47b3fd459ad1544fc3d925f8f5696cb26e47179a8f5a2b3fe6fa3793d53d84113bb29aca194428a3f23636a16314b49286eda6fb6786eff59447c91d5a347aa5cf86631e0c88b4c349e2bc22a696c3ac30d3db4ded93dc7065a1064db2398fbe39d682f3e373a8623443b4c9f9fe4d311f1b09e57e22ad6fbee482c5e54f52ff707f23ff5e65c44a226f4502542ad4b6998e4d87e126c47fcbb4c62a115e9fe27a8d073b5146204874b7ea97a46f4f7dfd)
(br 246
(br 105
(pk 5 9 0x119f8bc7ee0bd31b98c685cc6cf2c5e4b6abb)
(br 91
(pk 7 18 0xc345c62c9e10fa89e73655a4b220b1520f919e7be17c48a8e55650c27ec3737c88bc2e2fcf6da23d60c9897beff351123b3c688a953d5b7772e377d85d3c772263d328ba9be37dc29bfe04af3424de15278ecbb4d7a1ae2ad7da2fd)
(pk 9 26 0xec15261684a8fd1bcfdfecf219fc161dc26c9b5dc452e47889abe8beda35e2df05508c7ac0eec8b46170aa7955dd8bceb3b91b1f92ab05c27ec797727b1be85e128aad188be2797aec66befdc7f084fd76fb1a592b7c9142a826f4f6331b4c16de1a37357d499af6e279aed2ca6dc37d5c750bcab56c963f8ddb7eb7cfb266b312d91be893f49bed2a2f72786a3832fdb0809e89fcba592d193c2df61df18d06f35f579111feece2db35b68c32c0d054b6327e79a3aacc7df569ea0291fe10d0458efb63e9cd461966defbc79bfb43f67beceadb44f296957dfb844be127e101485446d2e7e2f5d80327acb154d22a9abb6d0a91bcb0ff08c7d434f3a6fb5098eadfa5798c822f7d93dee1b9e1f9673f7c6fcf6810d7f9717c6296e6aed2a2f438020b7316577fe0f1bf9eef3ff69646f9746964bda1434cb0d2edf0bb7985a9648c9e473bdeefb114986b39eaea0c209a2d6c7ae9c32337b4d4d279ebe4da8e7ac988e286975098eadfa308a2f72fea2279fa1ffeb55d823ea8c5e236996c66e1a8d06fb3ea735ebec58bd06da449f6ff612315cb33cde59834495178c793339fba1a4d)))
(br 24
(pk 8 23 0x1fdf5c4fea69f96c2acf05d263b6e517727acbec2197231cfd7d9bda64f03378d137b19cb4f7d361a971a0d00df58d76317dfb8f2c677412ea137a2ba70d961728fdbd4f239df826df0da64159d2234f31b4c9e347a88a55152d42dbe92dbc93c3462bd7db4fe821f53919a96b29b68a1a17d3f72bc5937cfdb4c6146af9721279be37d57a315da5832b12aadd2db4ee4f36d6510b1a6cd129be1a5d7a8cf7928bc5845a4de77698cf2e8c478db4f56a67ff86f3b9fe9b2e2246d37bcb0b65c2149b1a5e927b4fe92cfc26d93d2afae2438bc42b2b19676e75aac598de535b8cd3a86523b7c6a4d02c29878d046e591a7963962f06dd92dac9)
(br 258
(br 105
(pk 6 22 0x6f1dc722f18897ee6952fe5a48efb27b7c57a0622d35a74190ef64b46f1e26dea35043f31c1373129898cbc37bb25b5)
(br 91
(pk 8 24 0x169b0caffdfcf300c0fc16cefb1ce26682d9e6420b82c87d593484b6f4483a60cb2c224bd37bf8f3d718212ff4f53cef85b3c44687a80d7ae25ddcaad897ecfa1a8e27bce345024c736da696c4ab291e150ca4f1ddea73451a69ef9706b7c8becf5e210a3909ad43827e9ef834171a89d477cf0952fea1adf3a8bc589ff4c4bf610a39b7625508126dab5c5e4445e96fb23bc79bc946359586eea131f4eff6f9b6455122726f25fd7d909ad93)
(br 77
(pk 7 22 0x177eacf63e81a4c3a6af1e826fa066a82fe0b6dbe92e4f5daf7e80b452feaf75da0c9b1793dc85e88df172c1c8b7fff7d9c9a6da2a9ead8d182c68fe73a67a936216306a3f21f64f18690ef74531d6519aa28e0bff8fbb2172c9fc245af5d79a48e7facc4bec818d2cb5962f6ca30540327bc8e3c8d7a63ab4ab33cea6b04c74459d30b8bf743)
(br 49
(pk 8 23 0x147ffd49eb2af4968c8e8305e798f49ffbe5c7fd5da471e46eb741da708b3826ea119fd06df714b17976d11005c8461a47c6df5a76a20fa854c74a8bcea0af19c79e3c8410919784a856556e183ffeed0981e672e1abb0541b7dee1746756b0fa42f21ac09717aec2f7e1dfba8a59f68d8cdc694abea297119131c1aeda6110a677facacf3ac944b350541678dcb68a5c41c17dbfda7be4b46279677c8ea118a0efc4fa2699dc69ea73f73c79568616cbbcafc8efb3b93c3576df0ba336cb93)
(pk 8 27 0x16791ffc50949527a1520b0d06ee6916931fc6b4f188975682c444ca19bb4fb145e7f1d9abed65fa19c59e1744227ff23fa7b7c5fbaf51450f6e3c6970b29fcfcb87ac0a28fed46bd3ab4620a2f848e6efd400cb869dd76fbf73d5a622cca4f56a12315e820a6dd69541b0dee4faac71ec4b64db0d6d63df4633cf50fdb74fd0d6f97144bca87dc34a888fcba85895fc24f4be86b4c44bcb1b6df467a86a852cdb69befdcd2df59594c71e2c7a9364b6dbddfe16f24277da64f2e5c7912374e310b8d625318ca2f87aab8bdb4ffeaf1e0cbf5ee9669150650652cdb469536f8cb3c741ba73d468c6ab11d95439e6136479e6c08cc099723698a26eb4af)))))
(br 270
(pk 8 25 0x1e4871ef67f092f49f84ab499b6593dd2e7cdb259fc8ee9f887fb21315f1e26c5b69e5a6c0b3c9e63afcfbf70b936230426cc36441b2c7160bda6dc24d6043b7454a8bd656916b8f2db88b11354aa08cd7b82f128322f56e79b2982100c9b7e1fa832db8bfd4d18be7568bfc79a5dc77f278f4253df7ea066f8f18e0bfc3097def91c42b2a293634aacd310911b2158259953780638f06484fd9ea9e966db1291f7d18591a6fdf0bfb9dd867a8b17b4c0bdf178537dac963)
(br 105
(pk 6 20 0x38f9d37bbad7e8184f8c4446f3ea02e79a25c9ea5e7b35975dbc798dbe34cf38209bf1e22f715e639b6d2ad0bdf633720b5)
(br 91
(pk 8 26 0xfe4f08fd51211379064789bc26a9a45b731dfe4f37c27d4c2c356a59aa544d93e4b648725b4fc91f7c6f90ecf178c461360cf3cc452a2c11fb7ff138f923ef92f192c16df2797438bf2e96426185c596c97448e4f3bb6c946afb7918a29b6ad152b0b29e6f238beda97bec6d335821d5f7064c7f91975fa5b4c55f20bfb0598ab48e22cf1a7af35d61391c9e130a4ca198c78320f9d55a82fb5e8b3e504ec8497a5544c68482f7f3c0543c4fb25916633f0059f067e139a555a4f17179b9bef51d8be962f3a8cd3993f702dcb230aa13fe5c2c9e8aad710d7dfd)
(br 77
(pk 7 21 0x36fa67a851baec669a8178dbd04e4169ead34cad0cafeda4f1bc9b16c62db6cc671e1fece251c44ccddf3193c627f36a3ab7e9fe16d31a42466fd89b5082a94db52eab42419793c7b1cf1e55956f5a37c94f271e56f4e6256def837198d1d0c7f7d3efa8f6d4c6d663827243590bc9a88fac331cb452ea2de4a9ad267344b3d2d456576ad7d9be9)
(br 49
(pk 8 29 0x4381916cf4a8bcded3793b93cd3470d6f973a81beb260b8b37a198cc08c78191f97117dc19de1bcb8539abfda10fc6df7db39d550b888bc829de96d37bba9f726349bd4d454b3bcb91befeb97afdb0deda4cb677a545eb28128af277108cd637d279b696daad2382f4869b92c821a4bd2df27976a06fbeb582b6e834561d56b8f22432e7a8b28c257ad36336eee2336fd4756837d365f89a7f57aad96631bfe6ddbed237d93eadbc91c45032cf1350d4ed06c6fb179b9de1558b37c8fabdb56b191ffcd2631677becf5ff3f82eab21c482d470c2f350523b1a0f6b4c7fefb59a48ed37d93dbe228718f491c9edadf7dc984333fd4b8e77c620b75319b9ac43bf17cfbb45ebb0bb5820589ff7ebee6fb18d13)
(br 63
(pk 8 26 0x1ea46ee167a9af49ea34bb4df678f4f127bea3117c2e882aec092cedc335b651ab73d5fdd3b682df72c9ed313c68b39e0dbb0518b6a852cdb475598eaddf028314bfb0a9d49ec6ff69df3ef024bda56bece4fda60dceaf50bdf827db4b507fbe6388b4d7eeb755cdb1c7aca8af1e4da5b1b68d165f6bd161ac64dab4fe8a59a39e2f848212e1afb0fb21f6416239e7eac4a6d9f69e96d3df0bf8ff703afd2fe7b1caf32d806162645337d4167222c35ef1065ff233dd3cdbb74b2efb6986fd)
(pk 9 31 0xd2951c85dbcfb37b4c24b6951785459bfe3de4df1895a6c88c1874ea21178de00df6ad49efbce7b69ac1212a2dbbb82c1417b7c600c5d9764586f2bf05338ff7d2a6adbf840949eb299bd895995650655a213bb1a32129e6fbed5a771167b19d42e6daca31116a34427f080633527a43b20bdb9ed86f6f7cb69517bcb29b129b6b28858c2eee114785e2a05a6355afc7e8cfb4f5699e37dc7f00dd38034f065c409c760a8a5b424b98d141576264f0cf485b22a6aa99bfc86a846263ab5f7f40b4b758fd14d6ff69919ce3278cd34f8f05ef91c17646f972253a7637984ab4169535b68bcef49bfcd5f433443fbf53fc3a9335168891a388f4cc317ab52ad3113577097fefa5da7e78863a26a370a88b4a29e43537d22dfa5c2cded37d9081dd93591c9efb4b0ab8ab4f5d223d3df34e33ced0dc74ef3531fd31c9c1126195a64f7123971a9b)))))))))))))))))
(br 210
(br 84
(br 196
(pk 9 38 0x2cd535a579b0c1f556891b2660dc647b22391da32d022730fc09817840c84f4c0f942b056c3ff1b3d8f09f96cf9cb5a0524690c3b0787cf02d493bcaaadacb8ff59398ad3cf0bef7c71ec8b3a837b91171266c7d4adf21c1a0679cf09ad8d9c8cf341c89e0cef3ce373ab9a3f398ec0f7da0a907e3768593f6a52953381ebcc3f3b3fc6cf3802d0273156787e8eec08c7be68c821f0682df52b497556e2e3b516854ff7d1a954485cecfaeb03d9c867d03cd476a477da75b6a99db4778c2dcdebc6f313e9f6c83e373990f219c9bcb3fe7fe1964fd811f6ea97db7c343b418bcf1d774b65e016dd13b537a08b6e45e07fe834dceb6716d2a835241e914f1c865c1b17b7c373c0f0bf6a8462a5107c7163bbf1994cf759ebccb153d2da951903c2c77661de0c83ba31e1afb3ecede50a431e7764d66e3f633e71ffd15a94f09ccb2365db31899e5e75f70d4ec0f1108b59bda57e8f45)
(br 178
(br 182
(pk 2 1 0xa407)
(br 122
(pk 6 19 0xa8277be637d7dbe172a8aa45a8599d0f40c9b41a09abe85e30b5ccc3fedc4e75e11abed8c1958acaba41ad3e73145)
(pk 9 40 0x6de7cc84b6f6c191d8033782a9a6199a137cef9bca3b2d9ad93bcbfc620f4f12fc364483597cc66a063b7b68cbe73bd3dafa9532df2e02be63b2e1773433df66537c325510fd222733ee32f7160bcdbcaa9f116ddee8cc1b3cb8ddafc11042cba32e2335f381e779cdf6abbdd48260ddd2aa25197100ea5f673fa0786e8d8ba5dbcd4aa1990e0df5f60a73eb08337aaf9650f18f296fa32f9a49fe19052e81af33bdf3bdce6fb6b6d1e17149a09bc2de5734d456da056b1d8ddfea52f003158bca7ae281b412e170bf140dee22e4e641efbe90549ac00ee97845d4fb146e2b7db6d1080b6b72da0f745244ae7526266fab1dffc44c26df0cef0e6029305cd8dc0e8ca8b89d7577ce4f6f85af3b8dfcceb1636e366a16abbe6e24f69b25cf9cccaf098f0ff1b0b2ee2f99aa2b4aed3d0cc0e703885b56eb9a31e8cb4aaea7af9df4bb7c775df982715bed16d456f02b9bec130b734bd4a75580ba20a133bcc3e3bfc44d43669fa225293ea7b7d64b981407ecd3c416d38dee29450ccb1178b7c7279e17ddd47ab47d8b31)))
(br 182
(pk 7 21 0x7d41019cf178b1a8329eba77cf1bcbcce33bd8dcba166b242ffa3567ff90457d81220beee30272fe26799ed53c067d02dd3ce78bd483d05295dc2db4ef2e97a542df22e8bc0e9207a90434accb32c614b32806074fbf0a50cb51a2911057b86ef970d99f5a31)
(br 190
(pk 8 37 0x8315887dfb5d8fa56e8841293d268c8548f6be12a2121eaa7ffd09aae0793efd4845de41b792b24ba5d0ab6a56d04d291641ef8797b0afa348382372e0fb4814ecc310644691e891d802ad55df369133fa27a96a5d00d24e73940d1903d0476d25fb5c606c6d836a5c2d12732185c1e0ff58098d6eaa8dcef7cdfe772781406823da07a5be5d8c924f7dacdf375aaf8c3ff7d4941a855739bed48d364ec1f6b2e83e8273794d6079d476daf9a9e8375aa1a2ba21b703cb6836917df0d9aaae9f37bfde47345853bd97d635955b9e31907634cd06e855af85949f73c67a837564f390cef7f8dab41f0d8a5131)
(br 136
(pk 3 3 0x39ddb8b0d)
(br 122
(pk 6 22 0x225496dca3577ce2bec7c9b550d4f2f6c7df6ae370b9931f0c8177de54cdee039272c41f09d14f7c7c76eb4ab9aa279bff99706e0acac9d5acf)
(br 194
(pk 6 26 0x83836780cf7748f03d197fb5f1bbaf02717e9759a58be6df3599e7d1bf73ce03f9a163e85fee16df2e55f190c0f7dbac2afd5a0aa9)
(br 206
(pk 8 27 0xf6de44d9e3efc2fe03e5483766b48a71fba778ff55cd5069933b6df96e54ff2eaedfbd874873bcd5fff429f2995357991e3b24f3eda432f0bcdcbb04ffc6006ffbade33ca4537e3db935dd6d219a8dcceee1ec3775065af1af452ed91590db470f193bcd4de13b18501fba6f2fe0d2a33efd2aa45314503645b829905f7748dd3312af22f2d99ed475e420daffe8b6d77721e72f774112ddfc26bb1cbade085e54d73a6d8ecd652bcee8464d9e6032ec10bdf4546e99691e83da56f81bbabf1ee0c262b3bc864507cb78d2a6761807376ffb9eeeb18ed47639b2b285bbf21f6e17b7977cb7c0a0f415299c6f24b82f029245e0b7ef7bac6294cbc555597fa5141f592edf3997e955897e6fdb907e69e716fb)
(br 137
(pk 6 20 0x8397e5e3982c34fbd8f7757e3bad8f65a0593e4fb2a372e82bea0ec300c88776652d80f199e67f96371992fc831b1f54caa785e95165d4aad6fa84521bfb)
(br 163
(pk 7 26 0x2c9270ee9ec061516364c349cb5ee3be6d0374260788f9e489aaae77a950a94b20ca32da8915ae8543d50b0dc5e51d9cc58b253fe920c9dd426f0b8a5fb1a3cba165e049e49eddc35489a859de5d6f1d84c56f2b5f632e436d8309eb28309cb68ac371179a977911290dbfdf732ad00fb3beeb)
(pk 9 29 0xf984cb0634dfb57ce43ceb3ad062721ee2890a8f4836707b2a431af341910fbaff595b741ca04b3a58d062b8afd4f4bf6310603b3fadf406631533ec9a57ee6bcb79a0757528d92732479a75f0b03c7b758133c8cdbb8692775e6758bbf2d81beb3ad275e62ae0c1693f6c8382279b84f0ce782ce5fe83c717e4331e478588bac1e03c2dc5de2fd3daa919e095cd23c192b7f90c4ae1df8dde55354a5e0bfebc9bdcd3da06f9dd61e4ca39dbba4ee778277d2f635e77e5fc153d3ec56be9952853f49e43c0f1b9dd57495e6779becb59a40b522fbfda14c1ef975a413979dc861692df3b2e7ccbf71d4d6813b836cf09e0de51f6fc2cf65e69713b859b85e7617a19705b3f185d9e2279cde16fb0f8a5acfa2fda0db1be837e58a2b0bff26f2e820f18649dabe777958d065c8f6d0b03d42a57cc0b0ddf9dc45146e07bca2b21e63d32733785f3c5eadff3ad10362545a27fcc7e185be9ff4d2d819cf20e0dd1f6ed9549f0a9e8cd3ccc9076f14b51afcc8f6d5299e79373fc6df54a6f6da20d9d8a77cbb18bd5ab1)))))))))))
(br 66
(pk 9 33 0x31841f7cee4793dbe0f94d9057a765320c840b8c579bf24e7594bd3fdba84b236f654ee3b3a5fb6c93a4057ce5e285e88e74db7b686f2eff3a9fec7b71167a1e6923c6e5e20cbf10bca8fff62299c6e1303d06ad533a22f987ae243ca49e952e8c59a434f1b497391cef8be9414d7529362f693916577c7c463eeed3f27534a94dc23fe007671b82976f966a55ae6692bc4f09de3910f31cf9dded9de11b7b93ce0aceff1b9d694e7178b295e48418f6e893f8dc59ddbed26a5c8cc3739aa4f874e6dcf985a4d40339e94cf74c2ff25cdf4d918a8929fa5fb459625b48c67fd2bd6786c146f4a4fe994ae4a5e28a7ce9e03fc974988918a3e63bfdf7f4319ece2e42a1d7715a4cc2f6c26338b19dfc86779cd952e198893c63c176705df3986717f6797514af2a13d96e5b893cee9563398fcdc2e16aacdb56a2884ee1527b5f3c968df45fee6f831e0adbbfc2cc7b263e87acd3b88b8cb12f1ac88e7a956b9ccc6d43f9abff7d4e6fc1c29cd54415f4bb7c6c69f927a6cf39e8ab28d)
(br 60
(br 116
(pk 6 18 0xb79e2dfd21c0f419ada69224b585476fad505be5c2f41a0b7cc26b21d03379d56744e4b2c6df16da0b3f2cc5)
(pk 9 36 0xef8169a9a729353d517d59be4a70a88386973c82d3ff6491a1b1c829e7637351292855bc93820b751ce19e7fc435b3596dbbe63461f3df2e1912dc5dc36ae67a795a1a3f7d6533901dc70b7db89543d3deabb6a5aca8f2ca019ef4b2a8c55bae2f0e73fd8e05b867740d9e5385b4d1acbc1f7b05c124b1b79264a20a94f14c1f5c4f3dc98d6e46b497c9afa594e340c9f9653b85a0a4d6c9217bd96c29f3dce6a821a3d042a7e614ebb8e2a490b41e25d42adba0f78631ddc32d5e68383e6741985fe77a4d8e465df9ba759453c71dfdc53ad853dd150a7bae42ee1bac0f33bdd8e820a832dbe6b2f130fe8060776b37a4acacf71f0f1806212d98fdd05077cd67c892eb8b24e9975685d3537bea9dceb6a0db555700c8c2af25d3d2ef41682fad3630a806ab9c8fdbe0b1adb1bda66fe30e6c8c45bec9234c6630a1b742e1a4f7d9335f8c5a83768ef6fc1c1df5db4b85c593da6cf3979ff7d3193dbe16f2737da4ad85d6f34e4bdcb6594b2e3165dc7353939c42156d0d278c70f6e03797d74aedce5657d55c622c1bf7736838bc9b511f9ef4b2369bc86c5))
(br 54
(pk 9 32 0x6efb961d2d95a9e496a5fedc444b671bb6986d59e63fa5fa0c267b67a4ad9f6888c6efa9e2dbe8a9bed2e4f3fe113b47e63bccb230d4122772e0d1b658845eb2f29263fa5c1a195991ee3a2bf84d9dc82346e5c92fee3a84df221bfdbefb87241932dd3b6e479192c6bc947cd2053acb137f67791e538327f71d25161a7e866e32e6f09a0646927d4b1aa2b292eb5f624efb1fb86efbf2077c9bd8fbed05a58c679275d30353ffcfb1ae97234cb16c20b5149301a8a06f7007f4fa1b5220ed45a95223d978d46807fd3badb5f3adb792534b66a16c924b3e9106b29e922f7d6f00337a4b58203623f5729e29ad8136f7ea2f71256b250306ceca6a2b934de669fa7d7b850068a7e1b8ce746ad6822b494deab700dafa4847ca6bdf6f8d7986b1da415ee9503c757e7f35bebc9ece445ce96d65fe639335fb1e5201868a82a67392090603168776ed5f590d87a34e5b249dbc9fca5031f9676698e2813f8845634e3b0a98f7986cb20c4f6f17a54ce828a1ad7c1525b65dd3a855a1628fdd)
(br 48
(br 112
(pk 8 32 0x838b3d7db8c2f60b5236ef373600ff0874955b26c01a78fc3786c5e6b0e3ded2504d4b7ae294d93e2868f66b87a032a8fcfebf3e13590aae1a80e5906058a9b7e1acd6371dd51093640d2ae3b6c4524039faae638a065a96c3b6520e82c71496c5e6a7f0e9ed3e2a22e7be5267b415fb3c1f338bc9f1e96f5ca73f8f7c71530a905b64f0e8db63aae96f23f0dec79651f80e2f5e6821d3db47cc706514ff0b0aaadc782caa9669c9571d8cd5653aeae2f412afe4b61a3fe21c799e80cf6bf0d108bc9b6b9b65fe4e5267d90cfb70b110e96c9b411f8bd64db96cca7f22a9c1971cc71a7d7c7b632cfd2d93c45571f912c6c0bf08066ab2c526d0467926bf1288ee92ead)
(br 91
(pk 8 23 0xee5f7d42c34a8876e2c6dc59df4cdf086cb08ff2ecfa21535f8ab4dba78338b92b2a8442610aab58e6fa88fc62eaa84b677278062138d6912598ec6315e6a1568882c3723bed38216cee5d198fe8ee83e4aac157ad7d573dea5189fc5e3f23517d56a852e28db86d2abcc445e5cebd3279a6ea3750befb9b73cbac3633e99dcd49e225cf78d6ae49e24bad064628acf39aca34a1fb)
(pk 9 28 0x6bd2b7c2bfc93603cb4534fdcb9bc9e59d2fb248b304dfbeb283adb24d37f9b41c370515ec7f88858c2a59460bcbff88f9a7531e78b05d1d105bd38fe8c76bbdc6a854226925ef8b51231085423fe7727bcbdcb8c65d4555edc0bdbf462238aadd7d421651615232e31d9e95136ff5fe49d37136bb82f8e63b7db77b6211a73dac9759a83a8bfc033ba2ab5a4dbf5c69446a53ba855a154d85fc88d3c93ef867118d0f24e98fd05f422d4365d5a314567aca340fc68d769be8c534436cf36fee79fa5da4fa5ead188986f679de5c2c8b0af21b960b826f8a82da789d440dbe5cdc93f67fed1b5248e5b502c1614ba0bff4cc3c3b850da09a973deb2a2ab462cf1a6f89bcf0d9d7dd0cfac60bcaa48bd8f8b44ab4db8aa841de5c59a7ea4dbc922635da357d63373ec105a29fd25053c81d1297ede4fbee6346790b417d8164e98165da6ad4bff0ddf5fed30b595f6ad508d61)))
(br 42
(br 216
(pk 7 21 0xf79f2e925217beda3f18aae174f2ce902e32af7a211795a9249a5478e235ef208bc7e8c5983290d10a882af49ec0a0e630d9a9673c0a5e496f31586ae3c6234ec756bc8fd437459dd517d7cd57178fde48dc54b652c91c5)
(pk 9 31 0x37189b36d5a82343a726b247ea6af301f0750b69a6de5b6183ef89ac5ac331c5fcd9223697219a9ccef37b5d8c6a98587fe1663379f7a7c706bfcdefb41c5d1fbe1f32fbe9e0bb8ec647efab442d70b1fa845eabbe8681c0b96839b6464f633f9dc5f6663ca619e4b5f0a8bd9358dcf6a24db0f7cde6f9108ff9f6e54277278ab7d630b71a538d940a9b69279a517a574c1b8db4722c2e6e6a79ff5134d2a1a2f792211e99c98e931b873df922126db437163aeba84d6082dbcf2eefb27c8c2a3155d3fa73e97b8e298c2e3542ad7d9a64971fec44a5f26ab361ef98dbcc7f404d0f4a72956f8b0371c537d3ecd10759aa4db605254996c102b2c51f0bf8af8f7c738e3da9e2fc39ae5bec78d6928f4604b71594c42607185adb7171ef43a1a0b60e9e3da099cd59e20f1b29f0b35cace43a4f7e1d8e1c7a7daff935c54606f4d3971627b6693771e3174ea156dd07b0b50d2efbedf84426dab45ee2fa03ba7495eacaca633d655994a5e529c7975156867ae1c7956e380759bec9b2785556e83966b2f11fab542e9ee98d262e9))
(br 36
(br 30
(pk 7 30 0x2d8c0b2fb741cb29eb282f17c712bb7318b1793fdc6533f97fa0842cbb4b69cc5e6a69c6ad49189ef5385e2918ee1747e4d3f66faca25973342fe46823afc57b6534f9f5b67f55b8af5cb66b8b0bcb61d019bc61928efe4e41ffce31fedc348a9e213ea6ce3d92e96e228fab525d3dd)
(pk 9 30 0x535dcb96df3bee5b8ea50d4bb8fa4389b60a3743bc9749495be5b5951438ffb3ab3c69f61a92911be170e868f0ef6da4e5165af59c5e753db3cd74fa49bab42292d4df4663f2174fc337818fbf3e214a9ccb6936483bb93e95c6174d89f9e7507584e3a9514b6f2cf398fc5e613d9b86f12c33c907df1bee06e359fa0e45e0799c171a0edf1cb7dbc44d79535d3c3564b8c7b4e737d8b0b925be342ecfd36901a5c9ecebd179d4d5a70cc6dedafa31c7267c62f36fae6fa788a54e6fb164ba216a48fe2e734d85ddc9516757df72b0dbe324b540cdee6a5aa611377e498914f9e4f9119ec96ccf5ec1dfa524f390cf1d2d88be9c84cf715c759166d97ba3f8770bcd4cef22d397bbada6d3706ef857e99748970bf1fb6e72a6b53ba0d79a94ce5c35e55afb31b7b4e4b589f0d31f0efc6eaca46d544dbfba9a819b63769165bb9ef241cb62bc3607afd4a4d874fef23f619198c6fd2e72fc3b7cba4f10ba77950ab54a63936da46965371b7beccf5a8d41e354d966febcdf7b1f3390e7b41a849ef73b874ea376d4febbf0e1a2bce6ad797d9193))
(br 30
(br 216
(pk 6 25 0xa5fc2f757a3141f8b0f156d7c71eeb6c792e3594c3f7bc1bb4528cfc35701d66632cefe906db26eb8fde6ca1aeb97974623f233fb6a0edf5951e698a0d6992ad)
(br 24
(pk 7 26 0x8bae5d0abd7b237736dd39b7f2df2289a063bb92e2ea2919f74972e899b7af975fcaba6c726e3d98eda4d9de2179232205bb721cbf72bcd7a222f74e6d94a0e5b6f976dff0d5070e8af74eb2465dbed25df2a272957d3d936de631a5974c3bf11cffbc8ab74e6d8de73b72e9dc68376a4a59d28622bc974f1a8fe4835e4a3e4bfb)
(br 12
(pk 8 38 0x1bef452cb4d3bf6e49a616d5e674fc71914e3cb6ec7bf09fc8f0de2aff9ddf557c65b7e169b4b691f7ab215067e1ddb2dc7896738db68392a446da92559e1b27ddd04d52df4db91392116da5c747cd741d15b4bc1ca9a8a77beedc8717855d3d94c25b109b6d3f2494d6f73bd7efad3111f889527aa698507412dac90e7247b6885d3bcebe5d0afc5464541c8f6dd3cf234b8c7df497d926b451f)
(br 0
(pk 7 28 0x96166f15ed330bddae4793d14ee17aecf053bcc2ff3986cd4dade41d34b0a93ce445a3ef2c7b719fae4d9ca888a0b7f485fe85c6bec31dfeec7868c5a3e5b49b4eba28ab72e6d8549b69c3cf64583aae34ef2e9ee91ab451f)
(pk 9 39 0x221fe9b0cd79253b6e698dc87ee5b279c5076dc59e5f7c702d2609ab3c076bbec68dbb1dafa3c15d20b5533db6ba9a08f80d258a221d3d8bd05d6e9368f9b6595947fc5d8f30f4b8f746159acab66369350072f697e727737beaab10a58bda3eda5de2d32df91b753586e2bf698c7827b179ca4cb62d71c0600c8976e3c61ddf33e18e1653a9ee35959843c71fbf97a59a6f4e5d1261622fbe9a8a42ec79d3d942a01b69b65b2fcbc49916785a09ef29b47da6a472ff29c2c26ad38bc3a8374b67b35b69ddf85a6d1f1a71103ccc771f0c42037d6ff0d3e18bc16e9eda681a89c8dcef1151025b7d8a4b6dba759112a9baf9a663ba34e3f38e5bd28adab29f4d8c775a67f417165331f1c6bd3a7ce4c7bcc610b78785b2658aca6f417585bc3c5b027fba96d3839d3883e1e47e534f1e415f3351f96d14450727ebe344d9878c2696c3641c9bf2dad220fe48845aef97001b54b01cd32f03d2a4f0d293797665598a3e3156a3)))))
(br 24
(pk 9 26 0x14bc9678c44439111b8d579921571319a7be823731e937979617a2083b6f64a427678bd126737b197d715dd0d727afc6a854bedcf6d7c7ea12d8749b3952bc8871adfff1a444b98ee9a5ffbe7b35c6b4c5d6a819ec6e4f0d3993863da0889fcea72376986e73be26fefdc10371ffd721da4b8dd7ad30e9ece5f6f3f434d2c9e87be60ca54d401bb888bcbaaeb2a2bed75183d9b7f70a63fae6975c8df7e7f29116d3ec1149b9fe5e5da4627fc517f771ac9de81a94b6374926ca4e4bff243b7df3679970d36aea797414a45e823f391bbe912f51bedab585d5eb5511fbdc8c6b2c7f8ddf2fcbc3a6197ed52c7e1a82df15e2f3bcfe366fb385fa4ba52f6117236f75a556e49a213f98e6dba7cf2e0b96c5e4d94ae3c34620cbcaf54377e925aff8793)
(br 216
(pk 8 32 0x3e67f0520f06fe63a882a7fdf7cd69264d318d6536bebd179ef61e2ad57288bf493edb083a6c03f727c6b1acc45b54ee7bd576949653cf31046c9e6acf653630ba95e8c4f7ab5a45fae351fed35d67e8606ae29e25d19c6ca6371211a41ad3ae5c6dcfa4be73de313deb46b7f478d7318f7070b0529deec75941f1af6517c9b3cc6ab667f1c1b17b3c9e01b8e92ca71c3ab8fc823406dedaf99d8eb30b7d4f9bdf34949d924f7c9c4d39750ab6e85e47acc5)
(br 12
(br 182
(pk 4 11 0x7934f7b8cdb0d8fc3d2918a0ead4b)
(br 112
(pk 7 29 0x18fc26bc3b2814d6280f18696f6e00e0e4f1ef47c2aec79fcdbdc79054849414371ad3c527acf5f0d65a5e3f0e396594abd98fca788b692db1afe371d2353df1c83b2998f645f80d3ecf17b47c2a1be40ec0693d6371d768f9b6b8f6979932ee9c51f)
(br 189
(pk 8 21 0x17a085a0f4fb7df4535fd277b202f7e59582c8410cb7dbc8bd5b24cfc66985bed14427727a8f5e21e242f3c8759d9ea275351bc9421f3c14d5e4ab13335da0be09dc43df62c14f382f4cd5b7ac9613e090749aef82f18d76bc8d26a5da672ff0a93de4ee69db86ad0c25c5e72ad797db48ae0f7e52a0b4bef881ba5790bc9156890ba788364dc56773afb8fea10f4076d2d9dc426db5f7dbca0e3faaab462b2a28d)
(br 93
(pk 4 9 0xfe5dffc5a4e5e49fb524b24f1afafb)
(br 57
(pk 7 20 0x9f4b6fbc8ab6937b8a094a82f23a79fada75035ddc5f5a93e9e4fff888616f4a8c436c31793e2f414596da753503ac2770d9d4d58682ad714fd28df17fe17226534f1fc6eb81d5f888693cb9cc5efb31e7befb82e2f79ffa26ba4a0888580aebfaf4a1a28f9cdf64f7937)
(pk 9 30 0x6d98fb752b4a5aa1a5ed975b925ac490d4ba1d4a312d9a6476e6b37c693c1793a4a5eb7d724bf0e358e1500c9e6df299b7da5b3c26b3fe2b4accc22f7d93f8cc7a3e21db7f840ce7c877dd089e96f3653f0d69d6eb2ad838c736f3e24fe1df10fb594de5d6e28faca839a71aedb2adc77210d27f1beda3e109a70a9eddb81ad3ae6d9a71f4e59f227fa7a124b58a49f65569660ed8f1475d42ad36c2c61e3aca896d7918f6edf417d85e5bc925b6b2ab42f07439aec6ad41c42b28ab6d1a6379fa52f5b9f42ec2a2d6934f249057498e598ecf00d15075949eb29f5a72eadd7c16a21a3d8688f4b27c688ef8d71bfe83842610cc5d922a9546249fc663fa63357d11dac30d415c672777969971fc4468284dacd70d7d93c1ba12afb95e02d8ee3cf88594d66fb6be83b4ab5e515f44a9a719bc5b6a35772e6ddc8efe4449e28fbec6bcfef85c6a1cd71b71dab75d0ee216aa637449cb1c912c59e4c62cb4f2cba0e18f10e7be6afb0da55068af2c634dfebc9744ac27a49fce5e47e776997248d6f8284dac17927f0b8299d9e198bce6fb43925ac57ee787))))))
(br 0
(pk 7 26 0x347cd45b69059bc6fb7087ffa269c305bd9252293087f9f7c169fae06fe735b4e4bf219e545e1b49fb9b5acb9bec6f2345297278688b6ad39cbecc779fa3e7be968c457710bdb2addb64db8ebf9336f26825c357993cb725604b136efe36e8258970b63a5816497fcbf1188d5f455e9d7006b258a59b62ad71e7f2918beecc69d42ad74ef2b4f7451f)
(br 180
(br 78
(pk 9 31 0x114abfe0e5b7b66f41b4f74dbcf969fdcfffa370d18fbe1635e936c279b777b24d9bd94da42fa730c5b35b4e051a821d1bc90d4f0f123fe304fc9ba2d3db5f0ab47da6d38586a24db638a2ea0ed6ca1abdbeaadd6536c2a13b1a8987fee9c6e5e5d22b0dee1a373df7ed3b1924bc2da4ac7cf646ac77f86b7e5a940f0ff435ac5fb4d2a26910e94c73fa7e582ef4018525fb8d53cfb9e17c119fb705909a9defa154b179b6a4d2de4b10ebedf13c6a1c927fb6e6db8b48decefa7d952d914036ac77441d66824db49b67f36eb1ba9e75948ddfe7f5fa4bdd2c01d998eb2ba72f25ed34d2b7c1b1b261b60fb7528df24966de95dc4f1a2976e4f5b16db727aca4e90fc3a97e75386b5f6d01c2a965b279366db4fccca64fd1f068db95220b329ff86a4a7da4b6fa03dd0ee934d7584d1168f81e603b29aadcdb6196c34845b6911294aab29c036531098e83b8888b774bc9f7b924746ea2ff35e3974bf92d31a6e912d85b3cbe1fe64beb1792c55d3a9e88f16d3e4dcba52e8d3776ea5fa329c1d3eca16cee93b7734998de2cbb049e55b9b7a3e3adcdbe1df394b0231f652f54e75979275f74ec64fa5507ee4fd29e5a2d2430d8b25)
(pk 8 24 0xa529a1be463cb64f9103cf6cf1b82332f892f0fcacdc727ff9a6de67bcb1c1ad437378b33d18fa7d9ea0dd7bbec94db21cf73889a92eb35e997ebd24a14590579a95be7b69bce78345eb61bf0c16dba1dc97496f253a2a4b39ee5587b721c5e8abcc35d39b6a521b6a7c3a96df0b2da5437fe535650d931b7eb12bafa1c14ebb29efe48c832576e0306dd2886b5957c92e1b3c35929de1d393d9efe4d65b61a950544362971f26ef8c45ba5b1123ce46e7b34d8461fa7dda329cb921afd6b5a73ec984c63166dfab2aedf9f68ace9))
(pk 7 29 0x13eead7c140f67a0e714de99a8dc265bf27bbee49258ec30de89f6deff1f73ed7c6bc034152a0e7fe79911246a79f8749459a6839abeecc25a185a6f482c16fe526b00f8e49357fa84de33463a78062296fb01cf7397f9274c442c6ad29d3d9b0c7dfbf1c2ad200e0fb724859aacda3e38f5680e6f7da842a21c1c45a5c74799e82497f4b3538e9d723))))))))))))))
(br 216
(br 84
(br 54
(pk 9 36 0x7b290f615bec0834fc3f1d2ebf88f16bb6788f750b874e576cf3a9a9770f59a924fed91780f795067dcf1cbb9fec2171afb15aec2ceb44520a2b64e80976047eb37940f33845fc7bfa3dbb9e4855a0d779cdf7645ea2751affb58722617dfd5ac30dbc9aed534e31e5a3b40b39355102c186d96d17bfd0c63ba1b6782b5f56b6a86948c42fbfaec5eda5885d5c7d3e853ea92edaa114a493d5a34b2c0c1b7c04d1148b5d955e78a4cd05d98c4790d5231605573f85ac4fa03a9ea4be6b32febcfad21693140272fb8efe33d77391b6be67127752a779843ac300d48d78f98104907a4de09cbd4429a5f03d93a3203acc56ed61b681099cc7f03c5e334e6a7e86a2f99dd500ee97548be4b7ca34a5c41973fa846247a945f29605f6df0dcf3ec50b0685eb0ead559e1379cc299c3ff9521704b7c9e1701f3ccfa2b30d8fd763124d454a6b2f06c517c6f168c721fded7577a486da5d467787525f622158b20dd42e341a7591c93bb4beaedac11030a921772c7c455a82955124cbc1f5293cbad6052b5d8160db55f6051679670cdc6a12184fcf1785dcbeaecd6fe0d8a75f7)
(br 222
(br 30
(pk 9 25 0xc9a2782edb21514b35dca5a99f45ed8cf93f710835de132978b0837b35ba778acd38fad40f05339ddac77678d5c806fb040d3b50b4f237ba8a09b9f5b4d65d521ab34fe2908171fc89e6b4551416f3e91505dcb67234e5d17f585b8f8c83be5cf7fb1745e61c1906079ce8804e1c10bef326c861bed056f97492c8b16f185a0fa890cee927f8a31d231cc9b1223d04d4ba5d22933ea8e7a08a557c1a6e2af963b483118c98686df157df544145973ee35d8165d578a13d8d04b93ccabe92df21fb8266289c3c7d20be62c0f359a8dc5b1a4980f7b7deee5dd505f1d8d24412ecf0537c6dae6a33e318e937c9e6210b23da4a25e92da1786a30b7dc8aec16f723fec51c320eebdc392f4d497d85efb16c617ed2cb3cf66b418d0518f5f1)
(br 165
(pk 7 22 0x3cbeb8a063d979de730bde5760bec625d7b9ccef7d853cbec14e634135f7185e2849735f78289c1f057de3559edd1272d07ec9cdc16f973ef5e8a5d468322e3080b7dd797cb8ddf4aada13448d0fe59cf32e7e3ac4eb3e41aa5f6d4ffbb)
(br 201
(pk 2 2 0x1442df3)
(br 183
(pk 6 22 0x1270c7e0fa0bc96cba35f4eb1eaae79136d3f9717915cda780a5c351887dd2e1ab572c5f6c61e9d7d7b485fdc2c62490a178a4307db42e8e0c0fac8fdb41e0bbb51)
(br 93
(pk 7 25 0xf709b5234defad22f7d80f9bd8cb86c0f794d6e9d4837403350fd36638369eb292412df2e75d5c2bf481a37ae8aebc2feec679db4fb46313dceeb2baf69416f8779f692a3eb315feb534628a2946c6fbcf831f4b81eff178772e5282f77de79f629d5b6881fbb)
(br 264
(pk 4 8 0x11e5f27812c346593a0df3)
(br 246
(pk 7 22 0x8f0d948251323c1593b934ba5f3ead663782f48693d06737e59382f8eb30dc3607c1b22afa2835481d8c3d0297907b4b9641a0727b6acc5eabac417970d734a51841a90d868a44e2fbebca7503d16ca84622f7f0077d7b94976f858bd15f61ada467e11bb)
(pk 9 30 0x1b0dd742dfea4defb413ce0597cf2cf958c0d976a6797b6835248d09d66133bec813d9d25d6f456d2e5916597b617ee37ef8e6eca37d8bdd614ea11bad65e4ce1b27a65078fff6de4876d77279bdbe598b14a32e7bae9e722fb1ed9fecaca3473b24eeda8cbec3782cf1381a36725246823f6a14d97cc27350a069b5e3d02407465b48c63d9e6334b828ff93ac5b545d3fd91f9e129ab957292c486dadaa198ea9bd656d2f9e78799e6275e32cc52cb3c14274658c2d15f631d3060bbb75e41858a7fc6e757d23c3f298a79c13e68a562175981e750def85d180f2f9be86315d8bdb688994377da49fd485cbb473cb2d41bf294768fa52f2a29def7b21afb176c8db185b69651bac29743649c341f7ba88dc9e86751f415fee6b3cb9ed424f0d9cc86f98fc1e1bddb0c44083404ef9856191d97348783e0db39bc5eeb413ac1e7f3af6b7cb2f299ce7ee7ff902e327815a629704e7f859a93df76416ba8c26c096bbcd92367bec685fdd8c3ba3243dc9a838c797412810f47eb32c5248c6c2262298ada05bbbdd25d6da160d76ebd51f))))))))
(br 258
(pk 9 29 0x55592e154bccd2c43301381794fb14f3d13f9e41e7514b38ba5e082ffbb47d2e34620354bca479fd812ed42f1890c0f5d2c4f39fd9ec095855a24f339621e94b270cc0f604fe92360fd5ed4786f67c48ae8802669f816517d0d99dd7b2752da2a91e5e291799c8f3f1168e33f81a03eea91e807a9c087e565f9b0668b7f8886c09859cc44be594301da04fa438cb3c2764e39b9b3f04e3d604b8df0cd1a5d48abfb4fb8cba5e29eb0a0ac1e87e66b575ef28896d6a17d4bcac083ea51fa33f4fa6e605fc1fd013d91eebde5b4bed46e771f8d338b63fc6518a5cb2ff7d464e6c08bdd614352ec0b89fce5054a3107c7e8a2f78f33c96b055fbaf2492b7941f21bad2a82795ac6e5dcf51632549e5e6bc52e457ff705b023f4919b7601aa412f9d9944407bfa0eba5c623f35899a8978be8c49b9bfa0a8adf2c91ffe7d01a9413514529825df72ea19fe3752bb81768ef8df61fb1b7c3d5d867c4b2fe2db0e4b6a98cfedf188fc5f78f4615f635d7917ca5f615f4f678d06bd944a581219627f379dc592de1dd2efb82a4b6a8aa34f6bbd7cf3)
(br 18
(pk 8 30 0x126e2c34f94874ce376fb3cffa23bb93c912866a797034896c43ae7b3086e47f62c9be931b79d7247f3897508b5ae1fb3d8c6874ea7bf7832dff4abca06c7dc43a826afc24d806771c39bd8f8656971754efae3f1cde19079341179cd030e9113daece0ac617e4926a98c5425b1f3cf636bfb89e52348cf77435c6e9ecf1f9c469fe4fa51081dff77847c78a64c75dd2f410aff937b19700fdacf0d8661e95581599cd767f456d55d05d263467b7dfd)
(br 270
(pk 8 26 0x283c52d7bb3f9ac363f7362789ec0c18dd9e079b5de6a0a66a914bf8a7c8e5cdbdf7c594de90a4c76d34dd335afa0ff08377bbea9759a80c20c0fe79aa940566c0a291e668296de107aab9e1ebcd7c854a053eb3c5e1ea7844cef6d246ad63fc1a08d56c6a0f1a9868f75e14418bfade1ba1bc582a0ef80a2e94d2fb175cb8867f2894160799e33d760d4a290c53cd14fd23cfe7dda2f1f5190999ad65cd411161577abe23c13044bed4b347c3a4bdce6778cd23d1915f7cd71e1557451e3ce69b977e99a21f81133ad54963e670dbaf52302df7ccafacd17dae3d2e173f05e78d1153c2e35182d06ff7963e6b0d9fdaef77563)
(br 137
(pk 7 28 0x6ded850cdf24330cad045e0fa55d693279e4f7442c6e296b8fd9c232a8cd6bbb8fc9fba1706037af74033ff540d3faaf99c5f8cb8731683be19af20a3117d4aea9cc8cfe4f6f8bdac0bbb8d8a33c1586a6970b52b1f1d766f816e957832327bac2f44fe8abb221ff9bfb39ba1)
(br 122
(pk 8 27 0x1e2d9cd162221f58e6d4dd016e8ddd79ab1f8313f7c79c7e48d4535af5fb40494fd24bec10bf8cb829591c3f5b91e6163335d786c14df1ea94b8a562199bfafc41d62bfcda92ead64e198f08f4e6e54ce2b5d18963571be35cf49e079721c2ca593b9a199d5b46247be8befe0d77f55c9b025aa0ae3dafb7cb83ee687a55296d6adf413dbaf1b9e7794e6753397c37137d9dc620242a4b580254b193df5d799a927f6bc506c555d7f90f6d2f442afb1949365d014605a03976d452be7ecf)
(br 182
(pk 6 24 0x3fc18bc5b69ad24f985790bfe88b0c17c42f419e13ba0b8b02220be3c030bc16e9cdb533d8c03055d2b73022f41d6414b4fa4cd4976faec7efb)
(br 177
(pk 7 23 0x1e58cffdd6fb4becde82daf0cdf1e41bce43208b9b85f8c13e681e7fdd8ac692add6d7b18dc5643d76fbcf043f3c6f640f005126f7db9b15aedfe2f16605d5b4399782f972a89be6a53ce310d847979bbcb9ab3604eb279b6a90bb59b41e8abb2339e2b7dfd)
(br 234
(pk 8 25 0x3ca920f3d2a8917cfa1f735e523c0f3ad92c4860c76b7444267509c1b7754a5d1eabbec2811ba8267bb90f21bed255752a1528acb105eb75e1562b0fc82cf522207b9a5d7d853c7c920e955c0fcad97d1675e3188565e2ee0415f527ae3f0fc84e6e09278e77977c9dce6d3daf9d60320be9de37f1e413bf13ea92325ec6a52ed605417913d48bcd6ebc7e09628a52b760afe9482ed)
(pk 9 32 0x164a46ad786539eb487d3e4ab986c1b831abb9bc2fc920df6a99036d8a59cb37985b8cc0b91d6433f8dbe8bcaf9af9e41d5ee8ba5d53f486da2be7741a55e56c69d77fa7c3a433baae6f09ce5244506f2140b4a5dbe20c6f0242d93ad67e9cb3df6052f1aff768b1ae6b9b5e6b35f684cfe43eb3ef694f64eabdd10b19ab076f3528283d5b3881e4d3ad9e078c790dcd05b31f4be1b293090d66df64ea527aae7fb22cc1b685949571ee04b852aa19b276043d17b69ad42a5189fd8d1fcd964d3f4330f4d60f94bc86cff143af61eb974bbaf64fe7dda7374a05eb8ab8305b565dc9cd7c085e6f496b2cef8ffe4fa83c65c523594eb9760cfa5ef1ec9c33e31924f52b760b02cb94ebaaef2fb116923c5f451b917e97718bcebda7531b5aee085d520aabb4a4888bd76da6b30a2bec2f9b3f)))))))))))
(br 72
(br 164
(pk 5 24 0x11a0940b2709c36523f35a4d5588acbe6ff1dfdc9ea21a5d42d2f2fa7f)
(br 116
(pk 5 15 0xfac6c9ee84cb37f29c86bd06e8907c7289f9afb4baecbb055149df)
(br 176
(pk 6 27 0x1073cd581057f9c87453a781201a0c4401aca6aeb41c1d0164f7429d814652571eeb2763907df10e944cc176be977c8f094e8c46dfe25d5a3f)
(br 200
(pk 6 23 0x53dd598d3b5fad66ebdfcb8ff93be8cd06e36d0294a314f87907a23f9fb6a9746695629b2856b28f5d87f5ac0aae2f)
(pk 9 35 0xdb935f0ee39336fb9a418debaae2f23c93faf20aa51fb1889d7224bd4a436d63a241cc657ee09c7bfaa2bcc2677bdd05254a5d830579393b8fd8da6d66fa97e663529a9494eb2aebe673a31fca531db6a2ba52739e718fca755c69f5ee4f37d24685a1c05536eacc7b8364eab9f5fc7ea5392379b381051aecb9a67795533783e4f0d9498fdc77a6a7d9e63928fd075a7511b8b4f77e852cf503169cbcbe6739b6e6df78fd3f77fcfa67a4f3d9a8b432bea9a3fba7263bcc9b4cb22cf2ab91c69e4566bdf3e687674126dbbe1c27326dd368d0b1b67dbb4467f720cd64acaae41c290734e463f225c636d113591a882efaca7bc47abbec2ec63f55c6a8483a5294126f99abb6d511f0f188313fd90d51219191cf7b6acaa54788c272fe23df4d05fee35a035fd66f72ec08cd219742b2729cf7aae4791aca052f35f698df379595939ef3ce53aaedb446b7cf7c62175d52170ebc094e1bdc360a2fba61f367bac87cc3fa2cdd27b9b21d04e5f7799ef2ed5c2c8cc6342f6db7df3508c59d2b6ec6797510ba19cdb5aedb48f88ba1b1fc2df544a7eb6d504a59e78691e0a31c8a975cf78c57629cbd57795691c1cab)))))
(br 60
(br 164
(pk 3 5 0x4746631ab24f7d)
(br 234
(pk 7 26 0x9b419bd9e37a97b99c5e590a95ba3f2db68dc372effd13ad9e770521a7dcb4c1adec935bba7253acb4c9e29d3614af315b4f5e7c031ed8da7c47ff436a54155ab7544be83f985af723b8b185bd6a6a093ca46ed31fc9027c094ea3e4ff6ddf2e13cb925ba92d2e6d8cebda63e3987b9c0113d0eab8b34bdead1ac15c58c8f51678c55af98d)
(pk 9 40 0x2be04ad701d0720a7885f4b3e6ce734c90d1d6154c7a24b5ee683ed7acee725384d81c36b3ed10d9f549279ebccfab62af8b7b9660785a4af5e53986ec8a436ce0f5132a30ecbdde428cfd73955c6ad6b3060b3f0298129f5de3c7e738d03d6d930523282fbc879dd12e68d568140dee0fbca676d099ec15accfa2830df98aa7862f7de957d0d0530f19f4588fff2517ac0b6be9ae170c262ac19d635ee951f95dd07f8df324b9f7ce2ba16891783ee6ac93c0a048d78f294abe68cbb6a8161558141b50f7879e2662cb629ec8abea4ce2af851cfb81eb58294e55f79736bd6d55ca4abf6e8abe8c28153b03f320cbbae46f98d4a97164bed2e3bec6283ef9561c7294049ee2b3051fe19aeb65df76f9872a71e8919af64b9ef7ce06b2933aaf884e61b678bc8e0ac0e7769b3c6e8c86cce922105c33bcbb052a4a8b257dd4455f6051909dee1682477590e2b534c3496b0f6d6a36617ca93f5fd724f3605432ea4a5bc65c5b51dabb1f9197c2812edfbd0afd086a3cb3ad)))
(br 54
(pk 8 31 0x1848cb8890e8ac65b4983649ab6a88360bfe356f0b86bb89ed3fafb06b2d9dc44cecf1edab5f00cdec65c0149456820195ac1cf65d0363e178228e1979d47f670ba3cb39ea1189fea4fab6bb930e1cbc9d7790e9cb6a8d3dd06d5c1ae48294faee686cde7767a018bcce0f6d6e7525115e62bd7fa9367876e814d6c643a4d9f4d2cdea0b7c0997a0e8a2a94bb69c98d459ed339004874341f497646428b)
(br 48
(pk 8 37 0x838db0d379a986c9a2a61af6d8fc999c4f7b208b05492cad945ff3f741ed2707ba2ded594ffd3afdc6df546bc73ae942fefeb8859e649c60b4641fc98d652abcc52f5a7572e0d716f77fb3cdcdb4c8cd7476d889f43a8216929f6bef759a9e8a5d1094be726ca71a5df23e1b2df2ef1fa3edaa6f9a75083e85e2c45075eeb4de5be538d39dc0b247e5105179623fda5d35c88a4596c7eb2b8ef2d301853ddc9c6ff946a524a3971ae6b0f4865397496d239b5c75246bb2acabde8593084e1d416f96cbbaab37febbf086d06e3a4b4c3bd4ae8bc5bcbecb3ee4720f18fd7646fe0f6bcdf4b643f5c44dbba3f529093f43c43ed99fd241564865b21ca7528fcc62d7a17d155cb9653c7fdf3eed4559748c7ad)
(br 42
(br 164
(pk 5 12 0x18ecd1634e69fb98c6972cfd10f4bca855a7f)
(br 196
(pk 7 26 0x35c6bfaa152bc9ef64e1987ab363419f518346caacbc52c657c8f1f4c783b486b0275339c8c506e39491ea179ba36fdc462ce3b5338ddcd03d9e43b68bc2f6b0d6446e72472fbcb7da63aadb753e2d21ce48e2179fac9cb91e170dfb85836528c1ba5e2595d3f18f5abb)
(br 222
(pk 8 27 0x86cf526440d2ffd1ac91ef8e04aca0516723f05efb4cee2cb74267794a0c45c769bfcb61a214734d0e5d7b85f5d1a5da224dafeb6c6b610adc76d29059f1b5f750524c272049dd5764e3f6986d90ba5fe3e45deb0242cd7f76fbc8681ca23598c5e2bc3410ea4c7e831aad9cdd6f85e93ac6bb20beed131293cb62dd97d31e4c872e8b1a828d16d84ebdf79838df2e97ecacde45e865cf279c68c92f789)
(pk 8 33 0x714952bc80e460d1261e94ebaf4ff8933cbc2cb774f9851c54fd0bd0e6320d7a92ddf71f8c0954c721ef2b8ef2b3418fee86d12f4a42c15f453447fb42e954be43a94c3076988acd3e1af9a4d93885b6a4cde4f0d4bef22b591f8d36824e38f7caa2f025f7baf2d9dcdef28272c0bca67ba7b09a894a0cc6154a3fcf6f222d54564265234c235923f6f977ddac92590bc225a0a166da4f0d44e59e675ea0c6ab63fbaa528b083ddba4df794a8887a52f9a94c7c519718f5a1f813e7d2548297d661ac7a5505605939c4cea6e9d6c765175c75c8e5e39513f07b4a0987fbf64b8116dd7392393c2aebad9e13adee3d6059380eb352974bcb9847f0730d44142f67481b26b469b2bd17a8a1831df468f))))
(br 76
(pk 1 0 0x7f)
(br 93
(pk 8 30 0x1fecb53e979cd2a41d9ceb6da7d0436303d706537dd7996c70e81e78aa83e3dd6fa94539760e1b1a5d378f613fadf5286d133ef75c75dd1f91e1aa52d9bcee04a3cd3e938c2f17c7ea2dfda5ccf46308cf31a3fcd6fa95351796ee9078292f76f8698ee3eb8fc29ba2f8fc2be5ef203dace6882f8bfaf1970baca8c1863583cb7749e9f38c198ee3a4b7c4ff7d71f89b1ac9cba1a938cbb6a85d35f0c3ddaf4f98e4f2d86974785e8ecd0bc6bbfb4fbbbaac6b8d7d598a0bdf4ea078fd6535a0eeaed4283b6e9)
(br 165
(pk 8 23 0x3fdecb506eb68dc26bdd8d4bae46186e5f4faf7754a37e23db198e77a0bc918d02bfc8ddc6dfccd7df698b2aeff8dde564f64644f7233dc90be2971fc823563eb028d517d230a7c76520eba92de5de5761a8d506ebca6729053c9abd9b4dcbb7c7ebb0bd11ac90bfb9197cc716ab0eb67a5fbae3b6bdb52a2a0f5c2621178fcd3c65d446e6d673ec13a9ce9)
(br 75
(pk 7 15 0xd318459ae8382fa6fed4f85f1facaae7f791a3b8e459174e305c9015b62f4a88be67f35295941d19706974971d42dbbec6ff2c8b31e904e882d8c66aedb552a559ee011c91a7fef1)
(br 36
(pk 8 26 0xc7250b41c4213769f5c0dc7f449d7ba6fd1064d47256b86bcc502a2e1e3f8f774e53e4692a5790d0bb25c6f0d72b5a70a3f5e9b689662a95652e83e918f65fdf35d8bd7ad71be56466f8bc8d7769d7a5f1490846bb2fc498c3694d42158ff69767907cd47ebd24aa45e5d42eb53b6a8194b91c3d0cd93976fe46785f68f0b25c2a257abb23f485d2515aec92ed3342b02df69b636d23f7c147ed221d16d5e3878f6799ad9df5eb18bafe2f8bd760aa256174671e320fcaf6a6505f71f7d252abb179494ef28cb1b6e1e2cb7c0f4652aeb2341973fd986ba95e975105652f997833c7e4ebb49236d2ad4bc4e27f41d4a1af24601)
(pk 9 25 0xdf31c942d74565b7d7fdd23b1b7d4d528faf72b6302469fc1a36ee99e2db60c2ddd5238810b87eb82b1afaf1e4f41d9393604aab798a05ab9eeaad74d3a89be51ba723f1159a0c35bac7451a752bc86a7d26c892e306b7db6fa1e88a322adf33f9a94aca32e008b23291df5ee8c8571dd6a27ce0c92a92325db21b3e0529132ab10d44269b0ddf148298fe88ed01434ad44a54a833e7b28cc793971660c18f07648346a129cce2d7dd977c77b8e3c1acd24558be67cf3df1776625f431ec9f9afb4478c5efe169d4925ba4959c56c9cb8fc5e33d44b81eaae25d780f99d063f5997638caaedabb3340f86c8acb21453061a3f23dd0bfbe59a32edaa053af65c759a254f54a3f6d2e6d9647e354207bebdc5e46fe57c12b74ce3150866f9d6641f6aaef5ec91b18525f509fc6bec92a3976caa54788f1defe1a01e20fcbe7f71d4a41b3d12169517a2be8832bc615bf8fa57b45db344fb04be9))))))))))))
(br 222
(br 84
(br 137
(pk 8 33 0x79416f3534142ce5557e2ab5ac98cacc787826a4ce6383bad7d323ee3dbb0c0e55429788b0d3252676de4b7cb8c7866515d8afec8af219b9a00a24567541beca50c2e736ddde0517e5e3d593bc8f17d76df7d8fca46219a30baeca43d18aae3f63451a18d543d41dd114c90c6ee6b0d6455fae200e5c692771de42f41a90bd3c37fb3a88f3d76171343c0c3f6e4271127d94196d243a7b618c574eefac63f1785dacce75457f073b911fba11065c3b9735b7d766efa7582124567e0bdf6e9cd049384f15d622d7d327d4f2e17836f9fc3c27379b6ef26fcca8e78c49386634918f3baed05e55141802138ad9edf1a464350a24eafb1b)
(br 122
(pk 9 29 0x499771110c7bf936f6c5591e04a4a0c99a91faed0420c90d5bb7b6ebdafbe1716e693df4dcee7d778797edec45edb0d3e1565028bf8c2edfa9235299e101d9387a3997c7c390f3bc733f40c5591e4ca19aeffcea7de79fe13c45fc0f21954227b04ed7d64787b528d7e293ff5e3aa7366eeed76182438ff91735d78ec6fe410e25ba11e74c2c67f9b7770b5e5f7ce45863723149f3bfbd8aa7b633347f02664cf57e3bf24fb3404a07be5c62d41cc0f0b5f9e5fd48d6f0a9e9e70f3e70ac65c297f6181259f1e1116f99cf324f028f48f73a550cc102fb18962b2d5c2914fd3505632ecf5d8c4ff14ff249edd6f6c53fec6f22fc7e43d49fe264447b5794563394ae97f25aeaadf042eefe29a2822900f75e7e8ce3daefd3b0f64ddd21bfd8d2506297231b)
(br 117
(pk 8 26 0x15051d9e7051af2f0cc87fd4944856861791a08fefc2b0f9de1dfdaec315da08bcdc3fdd8b99e0a861dc64d717055d634785feb8eebd170f0ff6882cf0dced57b243759f615b587beaebaf054bd48939cc1e154bc6bd77fe39ba82a46411ffedfeb355c9e308bedcdfcf695d6b9d6c9d662c6638aebe0c1116f4877f60f92703c5216c8c43b20f3cdf0ae621fb4cfbb6305fae28987e835da85d796d86eb1894a28bdfe63fa07b6965de75ea98c7ece053af1f8787eb2ee68ff76172f9fe2681e97c30f0e8309a43dd62b67630bfd07c3fda2f02f932970a2f07c8c623f449fd77143f5d83c2fbab78fa5c552f07c6233cbc1baa6f0dfed8c2f8a17ed1cde714c4802bb15d1)
(br 110
(pk 7 24 0xd5bf3cb6221d397b63f4646ad649673c969e628ec92143fb5da41d6518d6f62cc065e3c969f871b759bc19a038a1d8065e7f8bf6fd6f973db7d67b68bc8f0be640f5d855f745420387fa6a5eb375becf4181e674997356a2066dd7568923cd5b9d5150a0dbc6e5df6c2af9c337de9)
(br 123
(pk 8 25 0xc6636ddbf9d359b747ccf7b1e41e4ce6031f7b955cc2ec79cc3afe0edfdec16d9a7ba2047201b191de638bf955148451452f8ca3eaa8af87a2b235f978c3cf75b6afcc30a593f41a9adb9ac0f520a9074d1681e2fb88f1e83d952da15f2f1d9076b14d52e6c3d67a2f3f8e1db72151026dd9be6e96daf826713bb6e527e1cb5447f21ba5b175155452d62aac4bb6413b88afa2b1f14d101974d7dac36ffe439dfacd1414525e43c6a03467dea6bbc8972ef7d4299)
(br 100
(pk 6 24 0x3f67dc79cbf87e0327f1a06498a43318ca10a48fcec8397ecf72a4b214bf67d130c32fd15525ae82155b2ea118dd4c8ddbefb)
(br 196
(pk 7 23 0xa863c0ffa31e276ba7cce33bbb9a09cbe2d9ef3c139ac1e492d1af68b2f9bb9db57c7317a902f7b0f9a9bded86db7e9d65360f182ff5acdf442f9b57ca4e6039fdd6f970bcdc23f675)
(pk 9 25 0x599d887c53592767487a529f464528c866196d068a6ba0d26362d83dabe24e0c579e0d9d9f79c7bf7b68cb57c273785056ae45c6633f357daf6463e9306da8a222ae48ac361faab5d15a8d7cd04e5e6183c76463be7915f324df96d64285b936ba0ec35e60ada73f40619dec5fe786fe91e0dc91332acd61f911ad86cf2f415235a28ec557b2fcfd4d41954c84abe32282c04154787bfa22b610807e76c97eb2e2eb2dfcf4dd05fa43fda526edf2e0e6b364d65a4fab3db524cf81e1ee29cb3849aa91e038fd07553735adf90c0b54f649bf0a2cd6a763b9159d48935505da1cda629adabe69671d8281ec3f185ead518f36bdcc14499af6a03f489ffbd0f0ff9a4fc642ff6c07b7b1b6fdbadf2e750b9b97c53f63d8dcde0498fca117144a85c71bbed677ebb0b88c12d966117e979146c6226fb378be39830ff7f48c777c8a6973d8547647a0b8bed14b73e5d77159f60f05eb77532a681e0fac8edbe83410d971b86631e72bb21efbcf16c5d0c2fda0dbad1))))))))
(br 72
(br 116
(pk 7 19 0x5396559be967747e43a6496fa4daee302b5972cbb40df677ceafabb2c766b6d05353c27d538c5657386a6792daa118f1c53977d110b0e9ca090c62552813dec9d573fdd4b1fc5)
(pk 9 32 0xd37fa8b12b5dcd9f0936a14955b8c54a6163343f1b451f3786a3b7c1b077953965c9cb2a93c273a02148d230b637d069d9aef76b1fbf9b69e80ff93b859ce4f2f18c5ea76b9ce80baccd0f2a5d59ab3c7e34e0aab719aab885ced911c44ce0acf1b874e525a6826f7d3b8588e423f597e65c23971a701be4db0b3c2fe048ff7c66aaea118a0e2f639269f219bdae52fe53ac9714f07491befe8cf2d453994f9d16d1fd8e0a29dc4124193eca79334f7aec5eabac463618db35d349eb25d070b6fa8462fbb318cb82df3c4f2d3039bf666a1ffe77deea16d3b9137d19e454e77d9f704b2de23fd00eb33c24391b69dd65172c96b318a0e4f17aca19becfe8f043e1977131e99ef242a23b6d05423141c442c478c4db23812da83eff1c92558a1ac9eb8f0ca6da08069f390e9071497b9a67de6bf5968fbe6c659b2dc7931acfd54c926ac6827b390e93c826a2a60afaf9a5a06927b7398e290485571f864127bfc3b250d6f6777fb3c2d3e22739bd252780682721d0aebe2a95f0aa6daae032b0d714d398cc77f0d18e31c9f651a77cdc747007e4bba7508c40144dd))
(br 66
(br 105
(pk 7 25 0xd2df024a4c25db7d70b0cce62f5d9bc5affb7969918aa161b8c163a16445862cd6476f970cdf62f35c686c29a5be3f37c6b1f11bfc5a8df166dec8bcd5c8157eb217730cc63c2e364f79089b8bdf7ee6911c9e4539cc71f9191c35ec3a8306ef9731f1c6367b2bc8dbb39de210d44bede48c898f8aecd79d)
(br 91
(pk 7 24 0x112578b189647c9bfeeb2acd2d9dcf26da792dc51cf26dfd1dc44a4b6b2bc8d13de62bec225cfb2d333aaeb286de4178cc634e32d44ea6a3738fd05ad9ef266372ff2393df7b7)
(br 203
(pk 6 16 0x164e77d93c45b42fe48f6908cbd1013719db6aeca4c7fa7929d861bdb98eca30989b4bc1716d30d1885da86c6f0ada2f430bc5)
(br 217
(pk 7 20 0x6b4cde167318f19a77074db8567b786cef0bed5fe4f0d34fc82fece9dc7dc2e8c477d16c8870dda309a9bc2c86cf33e30bb0da61afb2798ef233542359ba2a25fe23f4c6df6d36e349e6ffbbec447fff93)
(br 56
(pk 7 18 0x461a678292dd3b481e2bf677d142fae79dac61afe72fb278888c5a24c745fa33c3622db97673a92afb21e8a2f6323373accd028dd8deefb31f170517da67317bec582c027b8ea2caf37d1964146b6a186b2e227e79ff)
(pk 9 24 0x34db4d7221bbb81a5d19ca8becdeff0d71b4d12e6c066d414ef637997be7b27becdeff4320c1dee3a577dfdf7642e1444df46b299c47cdb68b1a58db42b161ad306a359112e0d73b273cd94c7fa79390bc599c146efa30a389b77117dfb89b3ca35169bcefbef3d88544d6ca4c2e35f6237724dbfb42e44de34d267b0d23c66829c889723faff08433185cc5e2230ed7369539df6466bd945816c27536fa49e4da4cb6477d9ddfe678d1110da9cdfd3e85ede776bc61638a614b7d93c422dae77024448ea136dcd8833af18dfbec2467c27385e5bfaca31fddaf215ac8d564ff73b6f2cc7f447e38db466bd95e70c730d8bc8e4f3bbefdcc60bdf4185fc936bb594698e281c1bf6efb4b0516f71179510d71c669b4d31a158b5109e5ffa11460b634d9f7c823e48e4f75fb82def6518e292fbcedcb82ede73179a6166f96fb509dd65792cfb9ee4deb8d3611a03eb24defa30adb679ff1ced4308f1c56c78c2466939ac6bb399fd12cf164f239fe45f7be396737da92e4c6fda17aca5445e5f64f7b9dcdc16d37db68772ed44468c726c31bc5bece45788bffea4d))))))
(br 54
(br 165
(pk 7 23 0x6d49e197eb85af68277338d60cdb851dd6ce6ea9ea48033f7bb7cc6df1a6ff92e17460065ceed339099fd763f8a596ae06687b75e541ac975bd057997516fb699cea17373918e9)
(br 116
(pk 7 23 0xf6f7f40f356988afc154f43adf2e5fc9d741a08d4157e5b41a8e30366ac3024337da0d918a85662f457f06169efd91ac95d63499266e49acfd4596054ab3c58dec3008925d0e0b896d)
(pk 9 28 0x7d883ae27b6edf7f1b9e3ee86b7cee8b8c830719979dd71b95ba72e69b6c618c98d7435eea097771b87e7fff37e8967dcd36107e5e5bed0cfac7b44182cb3fb3c0f3bd2a730991e2cd341dbe4f0d1bd96374e5cdb55cab93d19676e598ada7d22f5afda7fe4bc31fc2bfb162204418ecccb152d049b1b86bdcdf4619375de4034bb2c3c39df6135d4970b547cd730bc8c6feda1e91eaba5a84c7142c625657c03de65d299077f0f4263780c8de5be6bfd11ad8bfbae4df1a11f9d31075c898d365c7f8c9bedb6d3ecdc2dfe994fb10d360139d7911098691f12368fb07344adb40cde4f149113ffc3a59b2c57c2a11279bdf43a8ac32dedee9c9715edf2ef90ba318bee4c9337113bb4dce884033bcde1b27a09be35e5573fd9339b7c319eea29b6171d24f1969dc88a5d2c44a5f600a248dac906a7fc6525dbe3be798d9ceafa3bffb68dc962c03daaae3f590d2e7f5096d86b8f74e31339d43b7566b7df635922d88a09de2bdf6f3f4df4726350092c2e264a22a7bcb6e87)))
(br 48
(br 42
(pk 8 27 0x8394dd6d3588f6530a4aca7cbea7a2f2ed21511f19645f0d0a98e785ee463f630409ef529b2683b97869496517ca4351d3e3f34a6c2a17f7cb81c2fe469d57318eed2174d0d795d18f4ea10dfff476985ae9f7492403bfaeb4959e6c9bec70cc01968905375042da6431f96c345791b1bc9dcb984df6bc97d9ae426347163b4d7d2a15978974f67790e1d37b4dee638af7d91de49b6fbdb44a84ff610b05c9e39af8d3918c4fe1aa17905f75674c5)
(br 93
(pk 8 25 0x4f86c270a88a3247fe6b93ffee223f5249e12db67b27b6eaba0d147f7496bf4648c7e4f7d5b51bc4454d443a827b7fde66d3dc1c2e914fa4bad1504bb475c8deeee3be798cfa4d71a5d420d3530b69bcb692f769df3a8c2ff2ca89ef55dee465b7f94be8bc76bb2cb4baf75a0e7f238ac9c7e31badf7de78d3f59eff0e98e4775eeb6f94de24f1de094d9641d365df70d2e35dbaefc3b3cc8c57fb689)
(br 183
(pk 8 27 0x3badf67caa6f99daedb8e85e8cc6fe838156c119f1af6cb80279c260ab2c1d0a132e1aa2bb15e2c2f0637bece63f4183c9f0ee8b8df5a5072d90cc30762a0c593da65f3c0d4669c919c598febbcbb8c85c7759bd9d072788a0bdb796f9196c1677735a647cf33c1e7d1a5c43e0c9f7d77a4d1f4fa63c8c4931e140acf07bdb3cb4b6eee497786975087e1a920d6d84c8c62637f1dbe8bd575115415428345973faf86be186be9755cb634e8318a85071ae5f480b86bb18ba745510dcf4d82d2dd4f27d17b42e9dd573593f0c1715c426fa7d21e1f38c1cf3b42f224fe992f7cb976f32ea325d0a8836dbacaaba291c6ff8df9f7d9bd25a4fe6f8ef8df72c4ffa13e5f5db74111792db8ef6d123b679856eb5)
(pk 9 28 0x1a8de1b3bd86ff3567a0e15410d710980516866dd3df66bc93ee0e00ec393845a9b7712de79274ef9a4ff71e5ba7794d807f1466dca78a353155ec8371853b8822ea6f2794e41cf7d9a937bed20be399fee30dd8d64d935a2bf96471d79ffa1ee137b37a08a761ef714037134d9d933dab71bc585f967f93c822d8e5967a0c14d53291648f765631af1de4cf6ddfec6f21d4f80634e2acf306cee2201a7d2c558fd9e6f0b23bc8759cb9f7b6c0144dd09e4aeba2bca63bc889c5a8878f8ef37dac93c93f0ecb3cd8c6a35d79aff5446a59ff467d2bc7f86c5e9539a94f5d04b6ebd25ed90d9e750e80289ba31888fc9e1b0e9191de4bb3c946bbfbac87b9a81bef37a0b1b49764bcaf6cee67da0d111c5dc77f2f737b4cc657bdb309b53c2feb09fbf644f07835be44bbec23a54d41aee5c476e29594a90f178af26c8df600a2459d385d37a47735fe91a0dee2f6b30c5ebb4119fdc2c7e46f1f24dbb191a7cfe4f8a87))))
(br 42
(br 165
(pk 7 22 0x36b0cbc07e341dd53d7cc6b646d81cc259a9e5db28efc71451fa72efbb7c6d492f8d3ef92e5985e5d182f5980ef730869af247e465d652ee339a3c0bcb774be77098fd42612327bcaecfed38a1f56da9bcee1aeb9118dee49cdf6d31ee09ce9)
(br 228
(pk 8 20 0x18c4f37d1dae510d22fb0b1fe8e4f3b9f11c9efb610ac35645ebb7935920bd0e21f1ed1bef25e0e37c349ffe9227b7a0efb9331bb93f42498931a4de5f334ec88fae2490cfe83be6b25ddd126fa30b7da865a28feab7216341c2fb6c6d81c2beb3444b146d9785e9e20e27b6c5ae3f3d998e10d9433d700512e9de543745d2e35ee857598e28262cb306438936f97a2daa144e9)
(br 93
(pk 7 22 0x1bc82fa366f8d7345f1af06461ad463eb3f0ff698c4fa697aee33bc57cc22f410a97789bcb35ddd3a0e63907f32c210cd71eea915423be46522921b25cbafa3be35086aefdc55508c48cfe4f36c36290771d248f027ecfa06cbb0d4d410edd396d3ae9)
(br 75
(pk 6 17 0xef2d1cba0e616d37d3c44014492a2c4dfec592fa4377bbe91b6c2e59d26fc1db55ec96c64726500513fe6316209ad93385c931c5)
(br 237
(pk 7 25 0xf261b7df4b85a32069706eb859aaee483294b19b77413a2248bf1c3c2e8c2fd5c7d98f65669fd768f1f68e0e5fed04375063f59985458db7493ef70086ed2f789014fcbc71934a67d9b7742cc73bb4d570f42fd2f28077f1f88376c9738e4e839c7b342f191fc0279895152991b6cb319674bc9fc0144c5)
(br 12
(pk 6 14 0x13c344fb28a6bb0beca22e315991f8a0ee22f0cf5d4234ee9d4a774f77d9e46c48024935df54d51109ecbe90cf2df4fef7b34df461788f3f39ed)
(br 24
(pk 7 22 0x4b109ddc731c341be56517970ba3df675e30bdd1a7449f6166f8d3bacca146c6595a7ba0ddaa5d476de20d7dd29976ae30d256d6d550959ed4a6df7cefb44867a459ba312936d427f794491c51360ea349b34d201)
(br 246
(pk 7 23 0x689f645e23d94c25cd78adafb5d0bf9508c21a16c7f9cb6313c27706b1f96d10ae8bdf6470fecadabc4e9cdfb3c70dfb2b371d74b8d39e5b627c530a8747cb4e97121da5d29856610ac04c9631891c5faeb2b6a2543a401)
(pk 9 30 0x409a62216fbdf3acc43fdaa16d510f12a8351c92b7caadb68fbc8124f630f4bb6b5f50ae954df6d91c5e7bccd1b6073e737d865b508c544a58cdf3fa8463c576dac3cbe2f59bae23d5c11fae173ff12b3de71b354d18b0f55d43666371b282e8cf3b57566aaeb298efb8396574eb2a2833eacd9b6ae928b4804fb51694ac492694c74eba5f31cdf4910ae98f64692fd2988ed3b55f6249896d87e461f9c9c9249df8c8c3f2010e3f765aefe17112c97ecd37eccf292c491b6cb3ec5c2cb3748ea1174bb19255d9261509ef488692d76d98cf7b3669ef127b805b54a7c706d5d2c3c5fae525c349e467f50a94c0144acd798a590669873e77e261a3a4f9529b491e0ec5d0717aedfc8c46e647529baf36d44be1fc07996c7e7b464be5ee85fda74e1106c90b3ba878b68845efb41d8d758e6938e3b2975e5b43442c6e21331a369daa5d34d92ca36d596cd2eb7db78e6bad3874c28c9fd256680246f3147f1b91eb319a953793da62551f)))))))))
(br 36
(br 165
(pk 7 33 0x7e59718d5734abe7b24f47d9e93f0c7e72836dda986b68187f45f3bad32933828dc39ba7b1b6b64f698f6446df91ee2fd08455f9ec976f98d1868fb18849edb94a2bc91972cefb5699dd243359469cdf66b85f8cea73f7)
(br 93
(pk 7 23 0xa6a2accdb5947eebccff72db0cbf2f05e36cf5f85ea5c71ff5bcdd165216dcb64d9751cdee9da58c7ff4b8997276fb6919aeff797d85fe8c42f0652228adb8d5d8ea99ebf418effe45c30eac93eebca2946079727dc88caf37f69d68816daa0c87b0cb2cadd2eff8fcb86659979674899727045329ced37b7df6176391a2cb)
(br 75
(pk 7 18 0xe204255cfac9193dbe5cdf839c40271891fc2c9f470cda48df72c1697b45391dbff872e4f2336ca51565110ccb3e5f634b261790d27bec45a51513f44f25efa7c4222477d6d0d4d85c96cebb78f0d0e9bed48ce5f619bcc9)
(pk 9 23 0x4b6a4937d25b7f9c424a86dd6ed2cf49eb32ddd1be5d0533d6a426127977b2efb63519eb975bc16d1f7e14992945a3e96931934fd85f4674fe4226feb93df68c91bc9c52df68ca7c06ba2145cf3b2098a717c3fda5a71311dc9a5e78fd230eebe8596e4a7f8f416dbbe0509a2f5e5d7935179771c92ed914e8cdf11e34afb8ff2fb8f2cb92c1b3f59962f5983e53b684c76eb24ad3148de4b8158683451a4b7bc83f74302c34b88397f9c1b9e7ce8cf9cb3c7e9cf0accb33f38f749553833352f8bdb5768afe08e5e0a3b419747ab27df722a30d792e6650f562313de0b9f8e79eba79ccebb6d17bf9156506a2553dfa4b2635de39e10cdf68b2ca3e4946af6dd616df25e3248d53d17853eb8be0e27b49562896aafee93d070d5a70775f5f2e15449bac7150646a7a2a8d2e37eccb0ee8cf817695618e0c16bb14bbe8030078d69db5f5756cc7cc4b4e92340d0b2eb4e090ba286a0e316393f420bfe8b5ff8c8ba6450f81e902452125c1836fe05da636f7ba48de920f84da91970cc83f2a3867872b))))
(br 228
(br 116
(pk 6 17 0x148a30e303e7f2a91eb2fd1d6dc454d393da4cd41d2f2d98f8aadcdbba5db26335391ba0a4c87923fef97)
(br 164
(pk 5 20 0x527b351aad859bc6f8375258f5dd3bdc4f7d7baccf970d64e9646a179)
(br 24
(pk 7 19 0x3c7b1c92164f3895723c23fb7c774476d907d386e7b114190d2db7838d747439a617be10907df59519bef9de4365292347f2f98e5394098f71d9380e77278dde48c8fb25c9312a108e796bb3f7c6bc6b25c93666d9285d8fc7bed651f3d9baa1448baf1e5df692edf5f)
(br 112
(pk 6 21 0x595b4a414d60e2f29795f36b41817aeabebe9635c0eaa41c47e3662c4c32fb6c290b2fe799250061948e56cff241d6c63b5fb21ee0fc72ee9d4289)
(pk 9 27 0x105d8f23d9e631f6e17ceb630d8d594a7a424186d5c23e35518d0f2c6fe3279edd9445aa06c6ebe53dc3043b3dfc878f6e11f1a4c99e6c8bcb8c7c42c441aee964f00d6747c7db0bf0ec300dc702a47691c9e0a8d839f7426fb4c449e1086c6803ab9074637fc88c9b6c059221843b45e7f6316d86db054a7a43b71a3f26c9d3a49b6211a5c699dc2c425d66a1e21df6fc7d708e2f279c41b7f7b85a5badf3df36a5807a7a2f55d077b656b25d8c616fb1edcd727acc86c68f20e8c2eee89508d6eb5edb93d263e1d89412b272375954defb01c2b2cc9835b679df2355c2a1e6cd5bb6f12e03cde7b1e3eecb5f539e747ccf4023cf131e24db9f85e3cdbb7c07d7b217b6c22559f23cacc18be57d394d7155cb6fb18b6f666bb1f1cdbb8b5e84248ddf069552dc5645adfdb8c3df7d8545e968379639d3d5c6227d085fb1e6bb7db617b337f8e8710e4f0aa43b771b2cf85c23e33df5f6e7df137f2731ed50bebe7bb6c2efb8383769be03cf6a88f8c2fc5f74474e839c85fe55759599737becc7a64ffa595d3a364d)))))
(br 24
(br 240
(pk 8 25 0x7f10ac972ccfedba1866c638e33f18ef269ce3bcfcc7f47b6a9aedfe9c29ba171a16478d7c7c933ccc6e9d072e8c2e46fb0cdb5562233131b6c1bb597842c66b21a85e4fe4714dbd5cd72e85e2cbf3b812d3c6472491ef907da74fe434ba5dc64211d1b7c42db2e55c8edf2c5077ce313f8668f37c0329c863135c283676a2bb23d571fb6f12b0145804f31221e6b7d8893db7d7c2ae3afc03710250774eb287a8955d423141dd6dd231cb15982192bb65f331f1c92d28735cbcbfda4600a25f619a2cb)
(br 264
(pk 4 7 0x716dc264791b47daefb)
(br 112
(pk 8 32 0x167278daf260a1d392faa98688a4f58605fc3926d3f101daf8f62cb878cb7b731b4c5055aed2ab701ca5c76be8ba3e11d934d386bc649bd98e965e3d87b9321416dcb664d24c8c1c41dc5b793cf30421964c15b724cbe4a6b8b1c5ed867f2a94e64d6dc2c5661b8b4a4ce37986a0f19c7329072f00714c3359491cdeb4e2f0eb1cfb2571fc784afeac87e61ec8447f1599935b70bb2f25dd380289)
(pk 9 32 0x1815c1da61a87be59d72e198bdf61550bcf4e59087be9b7df10bd1e36cd5c58657c97b71be07d220b5547cf2f617ed1b4aa9bc637c152ca4d45eda6daca1a5d19b6ae0586ebc50bb7c35d6daf73d855c4d76fb69eceacf1626fea0d45938df0d35592e8c8b194ca11a7b8b6e2377239be45f6d226e898c6beb688d866e176d16497b4383b249c5b7dfb25cdb24c5188bda5576d131243497a43746f72efb2631de40206970998d1bc9cc5e8afb696b3ee242ca1ef9bcb692226dddda4b23469928937eb86fdf4aa2457b1a58bc58b5e1bbb0ad8f688dacfb79fa8afe4b08e9b3a7690bdf14d94d7b25d5735d1e638adb86e5a7df79594873d9ade3cd648340269896c78578d77cc7a622162cec9b86e6ad2c3055144eb9246ecf23929aece75258874978fdf44b96d02f6fd0d26e23e33bb4cba49d5ac26fc8040d1b9731a367a89d5f64d269a4473ee33d89657be0af68a9ae9e5951a9a1a24efd937c6fe4b9a62802892cedf5f))))
(br 240
(pk 9 28 0x74e3ff1ce9cffa587837c9e518561fcae0c5e49c519feebf7d050f5f35541cc7454d3dc8c53c5050afeb57d45f3734af8fe34d6230d525f9ad148a2cba6db2fd10fdda456daa92e9c0f326d067727acde58a5ffbb9a6b636d3fc991929de559afdcd21d11abebe68a375c0dae82e318f6d2eb79cc5e22f9832c5359f8f3be224f0873ccd7ff5d450d1bbe9aa49beb30aab8fda4cf64b8091ac85e46ffcfc5426fb6c2f8785d1e3130cbc69cd759d214d4190b6a80e6d865d735f0d421a317d8fd66f2c7b755cd7117d598be4ca4be1ec9edb55571a774f740a8718b5f0be90d279ad76a1791f9fc8e2802891adc35f6a28fd267f7b93d24860a78a1957ed76923812589fd79e3ba55b9d3d5de4669af89d68a152786500c86836de0e734151ac8476a34b80289348cdf6c9a598d58da5573f91e7847edf1fd8fe71feccb8fff334ed17918b141ecafb005128a19cb)
(br 12
(pk 9 32 0x93bed24f1dc9ed7c04b4c9e9c2636e5d478e7fdd37d8eb32ec57d907f20d4765b5b5425ab16eb491dc569c8727becb61a1320e9888c7d75a83e2f71d7451fbad06778684c765c3a43b7d04e5e3e4873743586d77d9d7dcd3f4491a6e3edd33ed1b5c443a0d15afa59b6e9d79e322ae8d6997259b85e215e65b75eaa6376d450cde64bfea25951519582d8887af996204b6eb359457743442c60d368998ef7475c78d771cb774067fe4eb25c2f4f7d8c5be36caf17514be902f64ed422bc7ebb6d419e16331fba5acdc71798db6fb457f0b85c6965ba8272bb78f925951c9839badb8a3769a92b2779bdd3a0884a6bbbe636c8bdda64f5e636d8c69d68c2ab52791c52ef92e74fbe0847f2f6985c8eb852fb878791e1aaba29cdf6f2daa47070c2c6dadf2f85e2b6aa4b8e199cdf683a5acd2d1fa53)
(br 0
(pk 8 33 0xd675afd448d27a3fbe0d7e1ee9b541235ba7639be8709235b697e47cfbfc46b37f8fcc019491cbc31eeb8e422920fc701c9e195afba7b25d570039acb6194170601db5575d8f2ec1c03210be563d88e19768f85dc761cbd759bec337963db8923db1622567b30a4c2f75b544d603cd67ea875db55bfa4089b65b41024fab696d53d84c3652539767a0e7b025a5b55772617432c8bdaee90ee9cb28381c934d9f85d3a78c443d7f5c35423f4b3f91bcc552980289)
(br 180
(br 96
(pk 7 19 0xfc3fe8e6a1527a4ba72f83414fa3e37a73f0eb66f41eb84f2fa1ce9d45ef269adc1af1e354f00fc82c4fe9c8f6627858ad266da5b5d258e3e717c71fe567fd921c363f053d93cd6f72ce0913fcfff2078df9e7b490535e9b49ee9f49512328a598e9f49bcd4d4a8692dae3)
(br 90
(pk 8 32 0x7fedc2dc3e18126f1ac930ddda6195b5425b6bdc267f234940f8e1a0c09470594afdd0269a6f493bc982db61b5c75d1f84d06b3c32bd23e9dcc39f0b7b8af2b30a1c2ae19ab4a0c76a2ff953ffa703a069ea9a5aa2f2a9e92bebba09c5f4330d32a32824391a8a9b14351947f3b5136cdbaf82a2b0f1a2fdf47f03fb5ab4dd24c50be88d609dc47b39f429e60cff515b2ae4774e6f46d334fdc43cd46b584d958651aaa24692a7a3bc952d574e7b4fd95ae8eb8f49a4f4de167f2aa3cdaf8126d9b54e390f37e1a89ed27a4c745388d0eed656f3)
(pk 8 25 0x8adaad7c143ae9c9e5d471d38dd93f949a48f2cb636e08f6d3c725437c4ef3a71a296b35f24abe1dfe7b2f932b32c1c01a9d06f9906582f0f2cf12cbf815bee925e9ce23404ae96c345a8e41d0e0580cc70f486b2ba721c0f33f91f6e2eb5410249ee20547516b1c7b259db8afbaf595266a6f53f382240decdeb2923dcf9045bfee8f6c774e21e04afcdb74e2dd950761b48b66e7b20e9f93db804d941dfcf77b6b2e9cef1bb0c2dfec278f41d251cbf594c247378ffa50e20ddd7c2bda356b0372641ee8d2134b8ec32955b8653f80671e0e61b1c3db4b5bdc2d5455438fe9e69b28db471acafba70b67bfa1d41495174e4f7b9f5ac2c8721c52f)))
(pk 7 20 0x2581ea1d3511b9bc3586db8f1ed72f96c59d3a792a832227a3c05cfbfdc7e74b618d392c89ec224f199cb1d663f9d5f23c7b1f6e038987f1683b12b5f790591e6388fb9af8e0b3f80f396b37de9347d2cf6953538e934ebbede649d386fe52414e40359a3))))))))))))))
(br 228
(br 84
(br 66
(pk 8 26 0x55d24f7f9ddf61990d25be0bcdefa8c8be0fac82521e950bdb752eb512e418cdf610e30b9d8b02f79447dd66a5f2e0a6b6d535608f850da3c6213a0c09565e5f679c270db4aa96499ac6020bfeafc526ffcc5b1ab436fb17d19f39f724ef3537ab6ecd6d5d677ab52a921517889ddf6ff3a99db506310bf167d7797524a8bf120f186c79656edfcebdaafc5f3bc56a2eb08855ac53063871bbe909f3aa99c831d9dc6c7f92c61bf936e92fa46352fb1852edf0b8b05dd82d77f6cf1a09cfa1434f383d2f9ac2e761b0bd4a8aee28361af2149b8ec5d07be8a3937fca2ab5f6158c3997cf0b4bcea0eca5ed971117fdf7)
(br 258
(pk 9 27 0x1742c624cd196782eecbb1a19a6ddae4fb2fb5d1d8afa91ee7fd71e8a768b30114aa8cd7bb58a409d54be81202552f21e6ac9c14def295095ba66d935cbcdb87b01529af84e1ebf9ae29ba3fb5ac97cb9c6ecba362a9ddf82fb582e3164a4765f3ddf457d9942d938ac66aaaee28aa295549ec9da62ac82a84405be5caac7d5acf64e346a6685f58fa1390f1b70d88aadf973ce31159d576cfa217501203a71948cd625112b8e4f2e80db5419a5fe2c9c336c87a5eae2e97b32940b6ec3c5f6f85eda13c042e341ec50be88e397e4ebb18ab51e17cba3d5286b6a8525d541e99a173b0ba3d939fd5aabaec622f588a5ee33055bb6447fd2c4feda104b9fec83eda57cd38c2be5d1b6deb16c4913b2abb32ab5a43d4517c6bd63b1883eebcb16f99a170dd15de043fac9bdb544150735afd4a647a2f362f17c0356a3)
(br 18
(pk 9 32 0x77ba61836f971cc91760885c4ea59778bc581764dcd26bb1f0ea8dd18a854ade2d92a2d7999f445ea156a953c4939baf2dba7caaa505c620ee9fdd683acb5619e2fd741cd5884baa4b2ce67c1051bb7cba94bbc41b6d17b3e8e180a5c2e43730daec5e592abc7bffb9c7ec3b0bdd792782badc42ed6358be89c76aec354ef529ac57dfd06d6ea417a4d6f77c22161e2bef775acdd7134a7b7cb8a4aadb44551b07a76bb2ef1c212fa84625127c50be1ed285d6240702b356866fb1571a3c162fdf76aa8bdcda218f51ef99c9a7f0f554176423e03813494afcc0b1fead64d6e977d82c6671c83597cd8123d5aa257c62bb45297dd98a8032cdfde50761b5f4049e22418f4a5bea17da313c9365373af2431d7b5375d49338285918d5078cbb3d768a31568d)
(br 6
(pk 8 28 0x52154cd41aae6f75eeb04a55c0603fae3d59a28fbd8e01aaff80353648d5656ee8a609459e496ba54a35c671df389b8a5a5c4ba9e01b1f37a7c00eeb69ecb66ac8f2a987b72e908a789cdf9ff13ef30d5aca0b1f4f99a6ea50a7fcf6fe2d83f8fe8d735cf682738659a69062bb1ea2537ef36f9e27adb1dd5e66752bb971cfd85f99a82a563149fecd17c2be3615f0a291ff1ebe7369e5f8f4ce29376f97318cd568c43d1bf90158dee480dbddd278dd4a773bd25f31ff5f56b1f415118ebb3d76298afb1a148a649cb0cee43339fc7fc620f75af84d4d61e79f40637066ca8bd3c93be5c73f60f5be3ddd5d9fc8fb81a0abf2e01acc3d10a022f94df2df7da3)
(br 182
(pk 6 21 0x18ce6636a1a01b688a894b7c879735857c2a2aca83836fc52f25e15f0b55c349e2f45595075d7dafd5a01ac78bebb)
(br 177
(pk 8 30 0x19ff31b5499b7ed282833ab3d4f4262b7daaeaa5d178ba9e6aada273e6f38a4c4558a0997c04cbfbacf524f37a9463d87b7da42f432efb479c717d409b719622ff7ceaff5691e6f7d5d63b30b86a0c6c29b27d5f82df64f0d17da77de4d62f55d14de66b6b1c64d769358cc03e58ace32e2a57cef2894c341b0564aa17a28da0d5722e32e17d0cf384f011b4b9bd0462ad57de04ffbb)
(br 137
(pk 6 16 0x6ecf0501a0a549552497d218d9ae9eb8f0a53f5f792ae55eee314a09de5d2f21acde58f9b39ddf2e05593b9cdf6d60365cafbf85cbbae3342f92174f2ee35f8586652760bbb)
(br 169
(pk 3 6 0x7f8dc36f26a726f)
(br 122
(pk 7 35 0x1655d155b71b829aaae92d1f6fb885a9e5df39c4beebd48ad8fa94b1790cdf60ccec3d334dfb8f37db7b34296af2d6025c0bf81fee9dd65b3445f363e82d47f6faca83ebfaead1a9890628fed7f180ab8f3b93c3d49338b5be159dbe94970860e828a360bcf)
(br 212
(pk 7 23 0x17469d7fa355d18fe93999a29557b62be29b277a0a556dff75a4e682372eb56786c56433382976cacc4e2917d342fa50cd087fd61f762817f71976f866b02b30f462ad295fb7cecc66186d5415afb7c2c8617c14adb55a31eb)
(br 82
(pk 7 20 0x59d7ba05ad88874e4529ea579fa22c05aff58a5fd6617aef1c130b71c867f112a943ab2b33975e92ea7b5d576be2fbf8bd4a5d0adbb48dcd7cfe3b4abac59f76880fd5275e32be05fae2c2de3d2f3042213483eb29597cde507e25975ef97)
(pk 9 30 0xc781319790de56a5b4199eeb3cb161eb25d520c6d49e225298317df45e67ba3194dd495e6d6a5bf14b6b3dd798cdf06a5338b22d98b299be6daf46486da92daac7c5ee237b194a95c6fc29fc8a22e3bada5d522f177c78bc2a94fe57c3d2e29df2c9d8f65dadb43a92774f88bace6daa75338dc862da8462a56ddd6146f112952c52efb609476830553eb3d10e909cdb00cb33eff19e0327c9dd0e89fb76fa94b94b513dde6920374765219962b3493bf156976088a8307c45b487a09fc4f521af2f712e413b17ae0cefa6d9bc9e22fd580652937163464bf3f8ff660207f2722a0c7ab3ba33c9993ce57e1d17be99eef5b7c2f927d82a52e360ab65e41ec5529644e0ca5f6d3582857cba212de9fa653b342af5978aad58d70945f67858287ac3f023021edd59a96e3cb2e2b36fcc0a9566962c3c5f2d975f5ff18bb815999a2eb4aaf1cd5fd7c5fb3ee8bcfe10e3e0592610b0cd6ad05c549afbe5f9b))))))))))))
(br 72
(br 116
(pk 5 17 0x3e844d78da9c9868bf48f3aeca160dd12cbcd979dfb8f75be992ebb6d)
(br 212
(pk 7 26 0x59afa3bfb98c597a8cd7675b42a6bc5339ad7eda92a9dcd9b6ccac0b277cc67454559774ba5d7b0e91d2c2b071bc1397a78aa334e627aec9855494ac634c7be036a7604a4de1a8374c723598549ea5b263e25c92475a028bd1565338dd9eb252f986a0e225c9ead99)
(br 234
(pk 7 30 0x115457ed6c9ca52601bee1bacdb59963745d53f319d11b217a7a953235ee8d2cf329cdef9bfd3b8971745e03bebdc86eb5286ac9764e997959becb1839ef18981ab9d3d6aec6371596f85b4dfe6bdd2e6f9f0e17b1aae8ac9de50f31f199aea443d99bed4c7fec3ef7d93a64f207b2b317a1cb)
(pk 9 33 0x1076b9b663834ec8e922217bec65adc1af08eaf0259bf61a84795d4046ab5cbc1b69ac6353a4af5beba1991b502faea752bb7f3de7d29d9e0b57189e4bc3ea0db4de826a0b8dfea2b25c5e1a22167bd7542f98c463c1df794c07ee8af8bd5773658be6b34c764e997923b285d3eff203c50524f09bc47fa71775d0b7dcb00531eeb4dad250c7477d0a9cbcc98790fdd0b0ab5fa6b893cd71a43ac981466198e7879b7cc4be6f7cbb3a0d0b64bfcf722a2c362506a7bec2a6f41755af5a08e019b774ccaa7a83cb1fd63c57c82fa7dba224333cde431b9de6bc34aaa9751854d3df592e5d4f37f8a8462fb35eb6cc1a3567b5c831617d10535fe66bd94bbdc0a6b5dfd35d3236c6bbf8b00dbe3ce3439264cc73235fa5c935a239dc2d1cb0996137acd66bdb50b03bf0724f1a5053dd5941412b272c56696f9b9b6043ddd491bbfc4555065db4ceaae02cb477925cc98f8bec83efab78e1188ff3155d7a32c60d9d5faa72315fba502c9cb2d5c5debdd616e6dabe78457c12940b277cde48d4a5e2efba927906377d23a27b62d109bcef04ed556e15528076409664b98c6a5c5))))
(br 66
(br 105
(pk 7 23 0x3bc3427057db39bde5a55a1bdf36e7b2125e53225c80a56158bc63923f10df2ee22d182cbc957d91d1e6819cc36c63986c63dd6fb0a2ff706dd8eacbdf56a298816d759c889dda71f495c442c365347991c5ed73738b5)
(br 189
(pk 7 26 0x3acb9b79f07c34e6fb418b1645a6613a0663726a1b05e9861fb639656ff89e2fa2ab518cecf350e9c9bdffe40c25fccbe20bda0d4733c14e564ea83d212dab4c8ea54539c6591667419d5feee3eeca54e62f0d9c85e2d8c56473b9d7dc376367b49dcdeff3ab6d1)
(br 56
(pk 7 19 0x75663150da9ca45e0997c6688c0bb469bff323e36f98e52aba32e4d4054a138ac5f9611f231bd8c4cc7be8f05f1ad629ec9705749befb379ddfe5219a0241c22541f6e2150aec9e466d8b05ed1ad9a0bc5eb967486a5d42ca64f7d88bc8d318eae5acd5ea0ed2a15d9485cbe63fd7f)
(br 49
(pk 7 20 0x637702bbb3d4444ce4f17974ae1beda4de11e33961af3052788b6fd30dd4e2d4df1b777c6fb3ab3c689ffe11feab5f62217d2ff371c8ba558cc7f5a42e159e52a789e5e39770b915d8b)
(br 35
(pk 7 25 0xdb84ffa6d5fa552c5e0a2cc68de4df4f85e99aef2c65786f6986c8f8c6e2f3527b91ae26fa440bdaee5d5a0ae905b6e27c44ef178b36de49e4fe998ddcb9b7a141d5ad27ddb97509d4d46e930574cb394c96c736ea15b16f0c16e5e48d5a56fb91cd3f6ff6130c2f686b8c69f97db191f7db4698c0b2fbfc77f)
(br 217
(pk 7 22 0x71c35fc30ef97051798d1e99ef9e6a5b4993eee3bed34cefae67d11cfdb49bcd302a3b68661e94bec9e23f417fa96777d9b9c49f23fe0ffd6405bca59391afc478764138a220bf64632a67f3639bed2a2bd0e05dabb178b)
(pk 9 29 0x46c33ccfa574cd46fbe6f34fe88c7f15c619d6ddcd97773dd64e66a217d16baaa16b8dc44b693e217f49f7684fbf9723918d32d49a85d56ddf1a6dffc539ae5d9f44dba589f0a3eb7dfdbc097198e58e9f7d197033a9b23163736dbbf2abb1b65e3ffd8b29423b3e54223c60b1e91ed231de10ccb2638c48f7cc5ead5388dc7299e694c83be13ced12cbf1ce3a92b4cd59517270f9f7cded2fa6f8b17c6fcb34b09f0b6949654e6bad94bc4d7639621b7afc7237934fdc211afe35c6b49dd93bc919be4c37ef99a8a5dfec635b8344f8ddf6335f69c91cded20b9cb7a58fe5e79d2a4f910502ed5d8b1ae0aacb4bf8b7b435939706f3672b2a29198eff7911fa63455688b5c9f950d8bc4ffbee0f3022df37b4ceedbcf9b489df166d2102cb3691dd6c9c5ed302cbc6589bf64b27568cbab415d2616327d29aff50750ab5a5f667179ac76c9c16a75d8a75215f1991cc6968c0bb394cdf7c217f69a6db9bc449edab2c3f21ae5fa756b4bef36593cf4e2f82eecf8415da52a136c69652f8efe07)))))))
(br 60
(br 165
(pk 7 29 0xc7f4073fcb25517acdaeb82bdb413b90f679b9b295179c33385b3de1fd0bc3d19a72777d30fc8be0f91366b267ebba2dfb8d4698defbe2ea9de55f87ac09deda5541a6b709bc8bcbb65f99f5fe4f3fdedeee277a0869dda6720ab379737e3c53a306c52ebb)
(br 234
(pk 9 25 0x1c69b1cb5103cc2cc7796927b882fb8e2f7129e4c35d77ddaf998ef295ba1a0071bb40369517b91ec679e2162b67a0fbe1aae81df3b25c16d06eb18582d8d07e869ffbe736873e764c7cdb3bca487795bf24ce17cdda617f3cbc940bf742ddd4b6dd1d7a23f3649f930c5af2ff6d976c88ec73180da64f36ef970af8ab67d742ed7ceb21e8f8632ca6e9d574abe6737924f1b3cb8c37ccb91e5f20fac2ebb666d5d24f185cadf62f963ac4b7c3c741b7d642ff2e6cb85fa72ed9e79ed518e5d2e959f59f8c92efa9a31ca71aa20d8c85ff32485f2d0e187af1900ec9718ef799f5709242db8c7c65c59972b65350a3c6bdd2a8edd68359acaecf7a874ab75f2cc513fcd974cf820d6ae3badbe68ff3651f25d8c6a563111cd7ba2b1d8282569bc9789f2f15762625ebe6d88efb23f9b56b6e73647e2d2c67362d74411582b3c6a873bda6165d4b2f3e6e667c5632e511590e836fd743)
(br 105
(pk 6 25 0x6aba2d49ac8870c03716f96cee472373643948d7ba612c82f0decf7438506d7ece372ec134c506d8c69739b72f1ebb)
(br 258
(pk 7 20 0x4b14f7434bb645383ccc33af481c71eede97a29f4ed527e29ae0338ef847c7cd85bba6bf1ce613a0c9eb28254560435575234dd595e515b47a0d952e218ccc363bae4d41806daa5d594b61ebe4185fc71336fb496bbcdb2986ba0e1dd39736c718777c9872a5d3ccb1a23c539bdf2eaa6fa3)
(pk 9 27 0xff3fdf42d6a53507269503fcd9cdd15b7c870c6cf894649ed30f90e09d5c14d76383159af667c933dac8dd04e49e9f25efa3243de65d604bb65418bc3d7923f98c0c1c1c83104b7ae6bc499cf6e6ee97e8c27c9584bb4417be7b5ef37a638c9ffaed34640327b6e2febe231355ca71787a5d4731e95ef3a2cdd109c91d2523525d5ea0c420198ef282e2f74b4a91c99afa1f0c462dbfcf6daaa691a5526521edd6fa9e975850739db2f985bbb69cd74395e7d2257e0f9334f89a0565e639de4f16b8eb86f257940c4fc4e33900e43c2a08d64ccf8604c3e7379544ce72834d35cb68710e7cdac1ed3e701de449aa919df1b4c538db29948d08e7e2971ae6bcb51692ed33798cd6085fdcf70d1e839d239bdb7ff2ef705af6ee825b71df356eb80273747733c94d244ed37164b215bc3322979cb4df62c0a8a968318be652bfb343)))))
(br 258
(br 18
(pk 9 29 0x5d729f7366721c1771b6c18bdee67732c45054434a550b480765241d19e7d475c77b1c94f7174ac9ed2d323d647346a25c373c189ee1b9b0990cacbb2574e8383ea523b8b496c9e2235eec92ea291da71548d863564bb508ba88e0be5f488bec09caee9493d1569fe9249ed2fb233705ea54fb484c43c193cbbb70d0878343cdbd91de45c422525b218d75b498ae64fef975a70cd2afb16105ddd39262a949f672ea2f2d24671c6511d1bbdcea618c5422bcb682f247f47711d255bae751a7b1bdae9e25ae86b563e0db38746e9515e7b3a91913939bfb9302a2f0efe5dc09754e9333e28691554463b8d644569ded99c6e5c9efbe74d736fd0ccdefb3984f3ce33ae294a025507d65cea95be5c346e5e1d1b5339d4f61f71b539948bcef618b48de49e673a9ed2576fb39616b)
(br 112
(pk 9 30 0x18e050d97c2db23bf1c5b31c84b2f73b8bde55109df4b66da4b142f0b5c58fb536dd5923dac96f3cce18e5b595c741ceed46b14cecf6d7bbe9584702cfb56f05b153e1536c9e019bc276ddc4155b15fb66dc2fb8e927f2f1606dee09af9a9fec7162de7840739b8e674167c188ca02a3159e1394e72dabf3f826c953ea296ca6b2b3d4101d9e78f8086c8f1ad4ed7c36d54aedcb12294e5f33f47c494d71749a6f331dc7188b4d1a42fd9a47c310bdb39b3c5e7d23836b2d581534eb925223e7c519f160809c8b872967a0a5b02da7f27b6e1357ff7966954ee73297dfc703714a43d4b604febf67b8ef6c63b9abfd65831bdf59c217b62d27a4adeb85f71cb6b1799305f2135c8a5aeb515fa0baa831b78f0573623f3ab236d552d94c556be63f9291a5cc0a3)
(br 105
(pk 5 15 0x146dc511068deb9192531fdfc6232f692ebb31aef8bc78db725937089435cdc135)
(br 189
(pk 8 22 0x10e06adb53969ff859c86c169ecf353c9bb4837ec5a716e75bd84df06e18732e43c5e2df62a185f6e394e7b2def8dda4d3c6771cc5f1184d46e6f6935c59dcaf1f6698d61820b30ce42f4fdc13ccbd8d81794a8c79bcee721b2f441d3df4d04d4ee0b37928ac6f3c9c9483e616f81458549e553acbf4bdf1a8a6367d135c5fb20b3bf12e6367b7fdc1a2fcb8b359288af72e82f2830d33e9bee7c17df56a3)
(br 56
(pk 8 22 0x1e6597a476db0253884ee777f00cdadc6b815e91f6e479a68f193c45651b714db070dd86d7088b16c54dbb71ac131fb98d1e3a7c68f7c7fd26b91b4d92e084a48d64837f2ea28398c7ce5dfd6571df72c97ee8ad36685c2e47f4c6e9c69a434f78c55751e74dbb70bfb8cd56a2b5843caa7f35aaec9cdaaa735c8eb2a9055a48f8cb85d1ec0817b033e5d9e1b78f75ebf35aedeea25641bde0b15f46fb13)
(br 49
(pk 8 27 0x1ae6336c34fe1b1ab984e6d831582c2ad3ba7db86a893c71f1b6da677114552acff847dbe4c663ff2bc7f99bbecf34d18ef652e009f59cea63721a9763393db6fff85fa733834b0977f3b88b6c98a1fa2c67f1e8ac35955a0095f02cb4e63fed957f6a29731958af2361b3cea67857d19aab77c011f5fd9f9d04f636d8377cc6fad79611b26062897be5b71da3ef74159699c93cee1601856d388f6506b381b8cffe4b8b3bfc4f6d18eb36c8e6ba7b0c3bebda735f89aece5c012be23ad9f0682fd711ff35cdb16777dbc85f4a8565568776927a55f6f201ab4dbdab6691b2737)
(br 35
(pk 8 18 0xd35f8684d20917d91ed20d3e91f19ddd6342a5b3beb8df154b1627bc85d969254af0d468582ab69541bced259f7aa937927b499a632f5bfe519a5b733ac86d656f91452e36c17b75298fcb9b0be950a2aca4bad2ca5b7d42d28aad595e6cd06daead6d1b86236fbed4aa16dd156541c66ab7dc1ae07809aeb2ff9ebf350d84e0a43ef9ad440b9f2b2e1543d4799a3fbdead539b4639b31c425daea15955adb888d39bfb13)
(br 217
(pk 8 21 0xfed70b617dda46117d1a231383e0cd6b0639bc37219ace30e78feabe3386a87dafa13eb0591d92e23ad4508ac85acaa23345fcb5137d4828ce76872af98cc3d7e7495198c66a1b831782f585e2866d6cf811d730a1dd79ccbf4533bcb12bb07d44f1e78727f2723373db38eb98f68e6d1c44a468dbaedf21d64585dfc0ec19d41476bb5156a28d78ddb52a6d0bc4d57453faed0e794131b1da4408dcf2caaed06a223e57ef0ffe3781bae3fcb39338df2acf45692e2bcc68c77f713e465fec982243ce45f36a3b1b4bc98cbcce0a5c3356a2b58a719a01)
(br 224
(pk 7 20 0x37dd7a038c2fae2f9ad76d219a855a52fe17c9cc6668758d2fbced36efb19bf3efea141c03188bca4d3c756aca75c536e3364e2a5920dfd763b0cd62174788f05d97950acaeb0d56a2a9cc66da3)
(br 21
(pk 8 26 0x173af9644a283e3b2e679f75e4769d730393836cfc61703f8d198e88f6f1ca814d78ff06370fe3b51895da2a5407ec8ed14ce834aa8cfb8e23a535a715e2ce744cd6c44e46fb4e26683b1c9a837eb7f684e41e79eda3594b9be6e17237b06b3809c8799db6e38be30e194e7589973b8dd428ab2ab4af97e178318e0cf384e37679d4cefe230a17a33e8734c7d1fc365a0858bd7a0a638a6ff131d94ba89cd99b3e7362fed1b958fe9f00877112ecf01bbea25e7c477237378353ce2228c9ff7187e98caf1ff49cdfdc98c6da47f50635d1da67739bec68c3ee376b)
(br 93
(pk 6 20 0x1a960d6dac8061518e9e83b8aca72529dfc9ae3547398061564ef7413937ef98e54d78a38b51784e1b7d595be44b8b29727a315e3fe939bfb)
(pk 9 30 0xc60bf679d258e2ad9f61976119f164ffd633c3ae0df2fe12c8f712e2256fb693d8595e69a313d8c37ec91a5a8971bab67cfb56b0b48b2df0523d4565459f2336d762f163182f977362c8efb9f710772b2e57b4a855bed9ce958bd4458dcf69571d15e416c247918eb9fdf6950ab46b72be23a53302669cd8341bbf3e6fcb517d6939b1615f1adc8ed398c5ec093ff41bbee6c6682baf36f2dee35d3d4a72a1110b4abede5155a01a4b65a6cd35c6f04c57be96a19f512311e31c58c8cc25cf64259e3b4beac7d0a17c5ed066b4f3793871e7581026ad83e226115b493dbe1b888b1cef3637684e518a6fa336f64b8b2961a16e2d3cd9cdf26aec47159394e57c1d975dbadb4ce960d175d9491a9dfe24461db697e2ded69e32336bb93cd76dd23d986db839fe4430cb7bb5c44f28c9ed3be8ab2971be30f941d016b8be61a9327539be448cba2acaadf1e05fc6f1e6df2755c5e5cc6fea1569bec6777dab5e543cd9e4db59542db885fe376d0be74c6df150fe47255dc45652e19aae6a2f3abee586a465f8cfa1c25d2bfaede48c020d119f78a0c26b2df0d06a9052e30fba298ccd31d16b))))))))))))
(br 18
(br 165
(pk 7 26 0x725dbf3ec9b9d2d854fa45066042b05654a4f231af2635a873242949b4dc6bbe5cce753d9f5bed449d38c6ee222f284ceed32e7780279ce6673a97429ecda34dff7511888f5257c61bb)
(br 48
(pk 6 21 0x1a4a50bcf3e16d050c3128b748e923fe92eb5055864385a8bb8eebb264505550dc6b2372e34dcdaea2868dd64be04cf19805b252935fa0cea373c2fd5866f1e5add814077d63c3d)
(pk 9 27 0x1c5b7df9f379c9ddf46eca6d28a1769c416d0f1f86538be59a726051c5ba5b0b6830bb54a1ad3c61dec7dac902b38d6d388d277cb9d44935232e6e78f18774cf163ba0c5a92b2a52d88b9338dcd35dfa631a5cb3ad519f2b1ae19bf769d84131106fba69d33b9ce3294509ac9731d13e9dd7e1321b4c9efb379654a8aef3d2431dd5e91dc48ceee9da446158a83a949e5dfa5cf6d4ea3bb4bec8cdc2e5b23ae9ec45246975aecf494d7a533e29c9204dcef6f86aca55f67b0ccea2e244abc92f7d15eeb3a6a2da7b98f6bb8dcf6494f1ff4866fd95ad70bedf2de311491a4f9f719b4bdaf8af3bc8c349e6f0cd2afb4916870c3777135c6de1b3d0a8d53c6b05035907c92b661b386fd76dfe876ea95e46e5dbe3b9d3a28d71ab75d76751a5d7d63d27b0bd04ee1b15f0aa94bbef09b6be86b563e6fb38746e9515e753d9191390cdfb930169725448c77c649236a63fa6b8d718d592e5e63188b6e5b592e924fd70b0574e75390e9eeebe1)))
(br 112
(pk 9 30 0x28913db115f8dc98549f6733d3c14220afa157d67c52c57e832289af73b9f48b0d94c9331cbc6c1b96f63efff92844358fb3c9341a3a3cc63c15b64b33a0cc3ff24ddc14accf1088f10434ddb9b724e29ff4d7d6f3e9cebdad8f7249f67be8a72abad9e5e2cbf16fe8aded8c37b0ad2db8843525c506676b31f20ef70483aca49b62d5e64796d7ee394e2fbe6891ce96c577e43d7a5fc18bc3d599c717d66c0f5b59cebace6433fa9af283e2f17f698f853fcec2fb0203b9d6d50b59e1385fcf6c854aa6db2025f14c33f86dd67de43e283ebf2fec81f2b6dfa24d2ca822f9f08cd937f9ed4d156c97fc4b376f2c0862a0afd866b471adfcc71ad4d7c5f95a09ed4526cf41edc76639b71a1586f1034e37ecf50323a09dcb45e836b0378e8f82b6ddbb47cee1d7144b1f754c736e05bf6b10b906bb76b53454c318766d7a407cb4c70d24f3d39bcc92b486b04e567b6a0aff412d1d85545ee721b14007b73face59ab3da3e2f35a4c7667b4d0d59a8ad26382f3a3ecb17a283a147b9282bcce45e32ead)
(br 105
(pk 6 17 0x19c6859bda46e17dfac8b3384785f70ad198c6bc89516eb110d903f7df11fa4c7c4226e5de3c17767bb90ddae1a1d63826fb5)
(br 189
(pk 9 27 0xf1e2cee4727b4b7db79f40d5aa21b39b1969caf238dfa4d75cdf11f1bec9ed3cd8f3642f4c35c5bede6c8df63509cc5f8bda65f9d16f2477dab67db1e5913e2d2d8f7cd5a608ff2e4fe991cb22cee1746a11a2fdaf9ea7c16fbcf4a9180412f4f7cde3582c2d2370b3b92c3be1a2a09d6b26a34cfa25cd3ad1c82ecf139bfb0067cf0e7f84797be6f8b3b843d64b86da48e778572f5c2ed446169672d304166e6b8b7cd91ceec66f8b10a8468d30addcde833a99cb22d05459e379f3c3866a7d9e0149a4b0e6cf27704c5b3cd7193cad69e7cb9cdb0ab5a4e6e882b279dc5e212ed3ae31de4973e01d7c6df3c17163ad24710f5b35ddc1ad4eaa23792819be49ec315a4a2f0de9859ccb26e75f702ed27d6409a5d0369b3c68f21ba6c2179b9bcb4ee4d775a291a79cdfdb480f954346e5ccf43cea19b6bec59a61b06f3fde24616f8965d07c9bcd4d3fb39b4f11f5c47376938bb9a6377fa7d8caf16f681ff1b53393ddc8e239aefb3df64ae98d0a59e7543ce62f0dd3fdc179ed075cc7b73916f691866fb1687)
(br 56
(pk 8 18 0x4b796dc6d6d5452f52d285b48fa26ad8db6dda70c43c53cf8f0a076a3f19b6d393ef631f364f05ebb49b71531f923d07df36e16e9d4d41c44822bdf27b494e668df6a37f9bf2d73697d146ddf0b3d9de1b0a523411e37f6d1b7ae1a5997c5e36db7793d9dc44d747159e41a8e6d7706919f968ad3ce820fae80bfefd92e05b688806151a68c57c2d0ea511e36cbc43ae10fb748f9dafbf64b83377e0e31b6a97db9b731f937d3c8e2f456906ed7df3aad130d4b2a331bf971d65f7cc7ee6fc1cdbb73499aad456b)
(br 49
(pk 8 20 0x145b486cee238af3f1a4d6434cf05ed0d7bb4c57a29dc45be83d72e7d6700bcfc64f3b889ca94cf3b423be7d23b4e7d672e0b3379b3a89e2cb79e73ed8693c8e77596f888e6d38e61b672e0099e98c17f5e46fdf2e56e799a177d6fc982dd67c595be6186e337d3cb9c9bc8da871d70fe1fe7f1cb14e8f0ac4c61cbe3919bd1d14daee5c22f3a64f13e19a6a8e5cee951a7b65b1112b8d0ebb41802b4e9285cac578bc5ff80aa7c8e1afeed514b113beba55e564b9e3f272337)
(br 35
(br 217
(pk 8 22 0xdb27dede7c1b20a2f15e2f5dd793f2a75e32cb91bf64cd2c8582c4877c6d48333ed115d6225d2bf4160a050de799c66b4837683e832b5a5f6c9d70c09cb6eb4535c68cd23c23161adf759bfb50e0f9be838cdb25d5a794bc3d92375ea537b633443ed5197fe78f2275d14d759835d83ea2c9c57bec8cdc0d4730c8a0bec6f9515e4677630bfbb482efff64c4b9f008fa1ac6d32d9a6e4c3d25cdf228aad6b)
(pk 9 25 0x1af2c3bb0c638b11db8066de95657366d4f1afb7a234e5f905749b7838448bdbbe11e7cd3f22bc9e83963d199e1b09ce445a6f2157d23b25c0b27cfe9eb27211a500c8cc68ef20b737be4fe982ba4b8982e0bc647499de7d5afb2b4cdf704ccf11e0bda0b468711d92e16f9b36f8d5bce9e5c843e9a39ad2623f498c6bfd67b4cf7aec5a591bcbdce4968e6b56bf9646da3a0e36d3cb31542adff7db087f630fe8e4f31eddf1b72a3fedc8cbbec736c68388444bf964ea1455947fad1a11c8c440317a0e6dd731b5c546d9088eca31cfedc6df7ec970f38c4617db7be3bedc472100c668c62a36c85afb48c8f9270d93375e0f97eaa2f806334879588fa3e232ad9564b9b60efb966f8ab79f470365d4acc62a1478db27f1c511d69f749ae02edc9edaf2724711fad14bab4b3a4c72a593344bd769830db8b69b7ce49e6bfccd3c32e6bc574e0bd2bb43802177f86aedef261b69ed6737f6c207))
(br 217
(pk 8 28 0x597511d19a1337867d32c99deda55123345e2d4467460bc66334f7d2c2cfb7ccebb0d8adc6bdd782a5ebbdb635156a54c7063349f752bc9f1877dc8e7681ad2e38da88aeb112e52cafd05e8a5d2c1b5fbac28890b9e6f87c6b2a750fe1646472be335b59cdb4405352ef2198c786c57c1e18f2918377e5ca514ea590a0f83bc7ed8fec6e63e9721c4c66aecbf31a3a211318e1f7c44683fb406cfeb84c2d15e60ffc4f8ef0619bed0e17950bb3baf398f29789515d85f2707c8cdc11dab0c360df2a22f416327ddd9e11d049e73d6f988a335dbd149ff731fd2e37ca8af1ff4866fdc993e010dadf6a13b19c9cde9793798cbcce0a5cc7442feefb6980d6afa2f84e673197829756a295f6b)
(br 224
(pk 8 24 0x6b8d3f5ce8063f8abc79c9ae44ee1bcda175c5e2de46d16772382ba4a57fc673a6b6dd8cc7e4a514699e2f462cf3a01be61517bca0eb283484d77deb1aee389fb967d79668f2358f2e6dc6a53f858894a4328060b15109b777084af116252c78d42fa1e2b179df5cc091d9411d875e0eb25df72c7fad0a5b4138bd1bad0623e2ac9713faec6355a3028c3564156b86aeca77d42605af5afe36e31f9318b6d8db2385eb9af65894030ef8c85652e8aad7dcb05567495f)
(br 21
(pk 9 30 0x1e44f7df3ad24b35c7fe7444dfbe10f2e2d132fe08b2d758b8e5bf72cfd9f17e06f17d30b4bfbdd9391a097fc39f48e888da78c2e0d7f4b0d6e46a2672bc634625ef91df6d27f9daedfc77117327c57e8f8f12e7cadc06d937efbea0aed465496138305e5a298dbef2afcecc656ebb053a9edca9f086f2ecea283928dc6346822f1bc732e7c2f2aed06677f7dad38b0b99a05aa4cd862665a6f02d516223739da02ffade3bf37835cc2652a5594509c8d2a3bc188c74c3724191bd8157fbe3711e79703a1984d3da296d84ee7630dd88db46eface045ab3cdf735f8cd0999cb8dc7f7531acca86f2e167c790985e8cbbec1379d77450e4faec8cd39e0134c7f9a78c342cb82d1a5441a592faceb134aa292f6e6382736ce416b8b2ead2be37ecafccd519f3e85a0ed1bbdcac0b2fd9f473951417b8ddd51afb7773e99a6bf1cc68cd7222d1af7e77da27b7973195e63d2737f726318fffaf2ed1aa32e731a958cd053a99c4626830b9ae8ead450cda6777d9cc68c3ee376b)
(br 93
(pk 6 17 0x6d84f2473e1a8e0d4f09a8ec300c2a957ba091986477cc372236f06a091b8bcbb971b7195e31bfe939bfb)
(br 165
(pk 6 15 0xd71afec63de9699dc6be46ade6bd935db5482975d9af4447ee061fa5dfcc68cd763451a6f851feecfa6688e895f)
(br 219
(pk 4 8 0x669a8286d4476bb4b23)
(br 75
(pk 7 20 0x7963278cd2395f17e993faea219e7d9e73352d8d39bfb690d7191bb9d695297def98bd6514e4be9bec45a49ec3fa1cbbb4beed27c5b4f39117d9dc8cdc0cdf263e21527ddd6514b84c9f2238a846696d45af2f7c2e5793c3b91ce6d8c27be5d9391a54446ff8132cb8c7f43ca5939b4bcb86695237d8b)
(pk 9 34 0x6f82f6e0bd2f272e38de8c563734f18c3938cd259721e5891e49ca7598adc3d2a86cac2f7a52633b3ce7b19a351ae165febdc4cb224e2f3c4bd73735c26ea3dec918ddfefb2a34cb9dc2d2c56e33429c52cc6770b057106f3ad735c2ec970aefdef061a613df23b216377d3bb39c55a63460beb3b88e54b37e2dfb81f59fae639bb2181b2a136d69c58bc36ad7f2331acfd0cd6bb18d05dfe5b268f3cde4e2cb888ed3df450567973398e546b958b19a3764f250eb659e17e6e8cf81445d679fa0fed17e267d0d736c6960d773925828bc591acc2b139b73db15e36f93cf66136d9566b61db7e95156423ce7f9d0ad812af36c9c8c5e265c1b1db6858ddeeebcd76109b3d64b2a717c3314e5e4605e317def7a6d5205a9734a99d76fe3e91b5c5f59a942729c33566a509dbe1a53bdcf68e8ab23767970b25d5718f36fb29c4d5adbb482e1f0d6c919d8577a17370beeada67b992dd6ebc8c6ccebb7f0b8a7a3dd97b869cd77b76936cf84cefef22aef98769cda66a55142f9391a855a35b95f89))))))))))))))))))))
(br 234
(br 84
(br 203
(pk 9 34 0x697375fd07d9e37497f9bc86953a92b061710f838c84507c46205588ac5e693b20c7705f6ebc0a75b79240bf68913343c17cf8222fae69de0f85d05481be782bff7ceec8df742f2a41cc45813f5e31aa4d06e693281e0a4cf6964b2d45e52d66dc15e53bc57760287b0b7493a322292a537972198c583ee2225bdc49390c0f61bca4f69bf9e372eb5187ecea3b151f8230feb6bedf318b49d4b12181f2aebc16560fcbbfceaebc62fb15b59ff76b3bf14817a9478df6437f9b328af887e1e71733e91eb2abf942943f5f368e2a54bf4de6b6301b7c6f3e97cc92a6f55c4e5f83c3fe687766588b1832a971888ffb159ff7675a208fac812daa3f735193bc63cb32a47a0974c9062b16bb1ccbc29b2879f4a46e75418acf3aee8baf8a0bca59e8277b0d063761e952e43dc70b6f85bf673743ee35843fe9aac91f7e4cc6abf23f8b7c6e73024bb04bbf397484ba28376aa219885e4aa8a04bfe6548ec222c56831add8e724ea10ffa22161417f623eb415edcc447e7b19621e8d)
(br 189
(pk 8 34 0x4cf6b025287acdf309c8f1f85bca19bec13b52fde52f8524e9539964dc23c7e173dc4ea0fbaf02c5eca54e60f0678b0556efa54d4a5fed364ec33ceceb6609a40f6d0050457d634b3c580ead09de4d4a5c4ab060b3120c5fdc2e315d75b18ac3d17dd7b6ac4557bbe682a69277954a0f8d78afacc765e19e5287becde95b2c6552c462da2fa210fb295178fdd6733aa0dd786a8c5)
(br 200
(pk 6 24 0x20d54e6fc6bc47cfc0bee058087e57c83b2b3ba1a5cdb3259df2651eebc6797a2ad1d8c5815d8bd57)
(br 178
(pk 8 28 0x6971eea9414e69f15f60566eb2ee32e80c35f04bf9224dd15f6a6d1f4842170ea6b02b355df84dabae3a6f4a7c83a788fdb806ce974d6c8c777dc679798c2feae96056403b346a75ed7e65369a90123cb4ef71f0f1cdda6d893984e8aeb67a0dbc35ea2eb41d3edbacbdca5018ca21e21e8a0babe809a60c8087c76b32ef63cba8f2fcbdee694f52b6e5d525f9d5e1e691940e7fa8ebe05fd1bac84e7327a8b8b3cd664e247ef97)
(br 190
(pk 7 26 0xa3452d493b9a738cbca2b084a60c5f2fcde830a0b41e8fb5d4d14bab7cec6297d1a75c5114874dd05505398f876fdfc48d7a4dcd4111f7940f1b8d60c552bda1ceda25d76316782faf)
(pk 9 32 0x698679faa5c5c77349991e0d73404cfa243efd058da557795144adf82dff6b19eab4557734bc8cfcc07d137ef9b3da914aee9e5378e6fcbf34d92fc516ad9552cfb9328580301df3bdb21e4cb8671de56b2c959bd8c36e8cfbf0ebdb6337927dcd44e3d94f342889357ceaa1a31bcb5fd2894fccdaf49dcd1af11f22435ea5734bc2815cc7342958df685e0559bae6a8d9970de6a13831f7e1cefde54ca5f8a7cb88aa038569406c967e70a7fc68acf357ba1bfb8aabfa25fed599704f8c63061bde53bdcd2eda4cc8f1b88f802e289412e82b68dca5cd6afb398ad2a5916c659b367a0dd79b688c41e2917a29d993dd823d04583e351a4f0585ff54bcd52b8661e1f633aa36e889eac522688ba8939fd0d6d7acd79c4ff636d5007f32d80e2b55c3dbbe435f662917f75f38dd05e55540457c564ca9f4a9ccff8a29cf2e955143504deaba0345672659a01b57cf6a2950aa9e64a81d48d74b8acec8c3052d85a0375146900cb42dbe13d930c15c8e60acca4731ae26d37924abca2b39a89afdcb834ec17765f))))))
(br 72
(pk 9 29 0x18c5e2fcf05490befcb14102b97cee854dde5d7f9ece415bc5d378751d7e8273fd1f6e916981d2b465454d1655c2751411f8bd8622516dd288e5e91cdb203f361e6ba9eea64a4b16a22d15fbadd3a65a658a97c8bb04466eb574e77d905ea74f24f10ab8cef1a24e32886fcc04c1cf9ed3555bb8ef9775ead3fc16e2377d7f8fd57604ff3685a1efa378946526228263ba21f6637d92e49ad2ccaa6d15c99786f081199bec6d4b3791bc9b40c153e19a0a19ab8fdcb12cc6470c3af2692a5699b4590cfa8734e645395979b5252704c7c42f4f31ef915de63179f98c69af64b86639d68c6a53de315deba59164948274f11f7c3356b785dfabf7152976d0d5d8fc625296ad6a00f5a9ffb47815b559513acfc8bf57e966355bf1c6afae725cc98f6b7cb82d2c66ad1f0fde9)
(br 66
(br 122
(pk 6 19 0xc70afb56b9a3ddd9244c7b5b24e982dd59e6a4bffdf26c17b4966a13a0cd62b0b0572d9df3bee30e65db702e337da9b5ac77a3c33154d7ecbe1aed5be47492fc5572cc5)
(br 212
(pk 7 23 0x1cde531637e309d7ed3111b90f35fe977ce71198862f2a26596ad10d2d4426fa6b2f0e6524767971782f1ab4331fa0e07028abeebfa95da2ffb2aa5098427dc604e927b9b41c0f3792d9c779367b88177cd633f5ec9756be70cf0c96179523b3d4a6fa78bdf55bee69fb)
(pk 9 28 0x3884ad96790c5e2c566b49970562f2efb3984c0e4b05f193532cb17b3de467cfd12f86388596286e6a59cda6223715b3d2a2c5ef221d1279793d1bcb243404b149a891e59de0b69b11b24ac979357dab403edf7c02c0f265e344f41b9dc9214d59e693ba1972127c86550449ecf9f6918ab44392fb05edc424b03d927e2855978ce3fabd0219fa47e552c4ea8652db87ecf79108dc9f6a5c438aab82e4369cb353582a2b3d5703f58161392fbebc166be0511759c8dc5e2c9ee2df6797736ebd44d50c42fc417dbef2566af9ac8ddd7819bef7c5e1e85cbe58a1a4e59a688212e2605cfb180e224bcb35557bf35dc4a535711993e2d477cef25b786aa5d222d37249770ba7bcab5f62a9bc33569cdf6f2d7c27b738f363521b24bff451571aae0bf5cdec6b3266b8c82dfed37dc1c1a6e525bcea5b1b8336b64b2e63ad117ab442179be7de48e1741d3c0b8c97f6ff499ad84963bca92a454a4f33fcab45e5694fda2aafee27fd18fe8dc5e6a67790dcce83353bf13eb5912de2b27ed)))
(br 60
(br 112
(pk 8 24 0x1f5acee6f634943db598efd65ad54de513e9b25072cbbb51afc79675dafe184e4d9b64f717de3da3a7de7fcd7161696c2d23b1b559a7d037b62af1de504d77b9312765fe16f751417dbcc01c3dc0a02abbe66bcb290b8327cd616c6f2ce302bf6afa6730c2a59261f7224f0c2c63d65c49e727b3996de4d4173c3197ad60ad4ceda131ae797e5f860b75c592c3e30da80e0fbace69510a5bfec8d52d6dee0b4996fe959a52521ec0accc7399f821470b718d2ead)
(br 217
(pk 7 22 0x4b37f4c6eff0ddff44150c269334b4f9b399a92ddec821dcab463ce6952d9c792754561d93bfb821f7d26c8d10edf16068b93cc5a2137b0ceed3690b053592e7637d06aff69cd88e2d8d0dc5b4ce59e5c264b933aaec72ce39699dc2fdc1ae71c8dd2535927be31e67d2e89b437ec482dfd3ec10d7b976b)
(br 77
(pk 9 32 0x69c971ce38ffed42495b6dd86ff034b53daf64ded24937dee3735248d2dd9698235da356b34e318f6fd1cef6ce3fda5458d67b9d59e3734f6e8a6a72fb55ecb49bc63dbf4f6df62c029f0fbe779d5a042d7ea5e540462c3cdf7dbca139d50fb2bd55c3d2ab1b6bc8e4788fb6cb11020b4e6f24e4d5e496deff35d3c6fd27db8884963339a5459aefb797373f64d651dafa34b5e3a531f5ac3405fb278c47ec35eb49bd26928abb3535bfdf6c85dc51576734aa48b06f4350ef91ec6da555e87aff23cb547cfb6996cfbf723885b5fe17724ddfed355db7451ad27d8b711ab59278df437d3ecbec8edb3e0d07cea734fbfc0900c9e597f9710aae0bd913456dda42df410d94b248d17eb8d769adc76a88f31df6a161b8edb8b885f5b48734e57c10d1e50cbfb27859bda4027d499bee6ecc94727bfd96cf623ff8f6d33ed0e34d3670de8b49bcfb218b33e4a49931ffe49fb58cea63fa176b89)
(pk 9 24 0x3beb8422d45e41cc90e7e3c339f16fb569abcb9bb24f8d247699dd24baae9b3e7cdf1258ded32db3da44dfce19b6a8afdf0de48d39ec074521c59dcd6cc117ef3126ae6c9fb433cfe30efb4272624bbea16dcb62156a09ed862f792791cfb79d324c985eeec7ee0428f2facbc79c9ce63802937dbcb9b4bfa3890749dc9fb5ac538dad4b32ca4b853658df303b298fc2471a741d5ac7bfe4628aab8d015edecf33980e43ef9bf86e6d5a04f7fdc97e44b6f39491b9bf69e09ad9499be827567bfdf66a930046be95aae6ed1645f5eb4ef8879a9bc5f2d8c1bb4d3d79b4e62c6acf3a99e4a6d21caa898fb1fd8902b93526e59679b398bd073de4be28a756925e355d261afa71da0590f79566eb09d64263f7d1576b7ce65d0724b1c55086a3c93eea2561fff4070d7bac976bdaf))))
(br 54
(br 240
(pk 8 27 0x1754b2987a048bc8f5e98f68d46f054af2df2eab964d38585edbacc8f1a755c7e315efd0bf4e1c4f77dbd2a897d004d526ff224ff3545d70043318dd6d508bdf72cbf596f8bc3d1325ae9771b274640d70e48dcba08578e4a5d93288990eda009ac4b59ba3b5efd2d38bd200752b32c57b26376f9703cdfed311d750a94db2ea3d5726d2c2da5e5f70734bde36ea5b22126c3d50bcaea2b18d)
(br 70
(pk 7 23 0x37d8765254930ee92f1802f1efaa141f4ba70adb67d05cb466cd01769f48982def25ed2e949cb6889bdfe4f7da85e4f78c5be972617ca7ab92d0e597f9c98efb50a95e5573ded649ad0d)
(pk 9 35 0x14441ec94a09abad8141b687af9dd3adb6f72c42f03c99650d8cbbafba714acb3cd47e5b1b75fe9750dafedde54a1a3cd9df2e7dbde59438dba43a5dff2190e692f7b9de821a199bce5e4d38c83a616fb96690b00944596059eb317c623b5d9622f27887d11efde4c863c390fae16ab9646b19ef005f6261272c5e04f812c4b6838d7a607e9814329d66131f8eaeca95be5deeebd44f78685959e6b40b7d93d4af364df92ab5a42fc330f186e427bd043bcbbad33b4cdb4977de58c6926b4ee40dc7741a87226ae2582d534f7afa462f1e73755a43b59217f81164a729ebbc8847ea52e7cd64e6fb790cd013df66baf0bd17b868bdb555ad60cf6311992b5eb050f6e93d445ef231acddf76986973de16ebd2e282f54e1ee196c07599d7154a0bc27d2b30f7e8c3ba861fe5ea7a22f6efb8a3011331ef868fc2deb985d6aba290e3f59024e5a61aa4b866fb28d685c4b09c2653ac948fd4a5da8d474d7677d9878d0369aecc6e4722c6a6e1bc15695abb59a6b055d4561b18d928f)))
(br 36
(br 112
(pk 8 28 0x2fc23fe8359a065b7d33a7d2d9e26dcb5acd3ecf5e82a593e2b599ae4a1bcfd9c2dd7047e7cce53bde28651ac849291e977982fa3d45ee80962974d1ae0c3718e28a7872d874c724459e3f290f581405f379679bef4b7c222ff925ada713c2d93644314ef2d6f635c1d2d2b1124f367b59160bdec6b278e179c7e28394e1a049ae4767a2253b69ec7d5b2f399f44cce17a9258d084fce4539e5f164be80955ee8c874e4f60fa8b2768109bfcfaa59ef9a0d811fc529be64cbba7)
(pk 9 25 0x51c7b78887ae5d1524359200dc5b76f880c9e32564a4a87a567ffd24b7977dcb1fe449dda71b4c44579c6498f7c63fad651b28a5c9efb479c5ef35c1fa582972b0939725b5df345194abe75050ce2413008ff43979132c2607a8badc564a6b78164971ef4d06752ce78abb4010cce686fb5a7161725b4ceec67da322d9cc62f56bd93f9e4fba85fe84b17b292b0c561d679d5edefbc95e8bee01458124ca6b597bbe973d93da635771b64423eff931c924d6927ec6893a61af4737cd52469c9bc479f2cfd1cbeed38d106b4fdc6bb6b4d9eb2952e92b4e4f391627b5c1725b40bc617d259d3394935278662f4382def7912f4c2e2f882c9fee10c5e54d46d298144b16214abc986d4add37bd9248d2cffbe9f4c62dafb551f0f2ed69512ef76b34d25ee6f0b009fe4f699361))
(br 24
(br 18
(pk 6 17 0xf79283886ffe238eba5b7c582c4cdf0e5be92df8bda0af1fd319cb7e89aed61b9cb7cdf6acf7d9308455c63479dfb25cd128591d252c71ec7aed2e25cf6e38d3bcba750dd)
(br 203
(pk 7 26 0x18df5b4fae2d2831d974fc5f267d43b7cb974af5dbade58a29de5d824d8df5d12198bc86f2fb0b00487b4e127f4d46ed31db7c2c14bc64df5a749c91ab1b582ed60a3b5d9487a310af488fdaadf1ae48d769c179793bf2d3f5e31dd0b1141be8027d3ab1c9aedf62ba25d7d35bc92a2fc659d37da87dc6d5d15974967aecdaa43d188d)
(pk 9 29 0x3fd3f40a73001f16b4182af5a8a654b3b200dbc2104882a79b17e19ad66a696df842f97ac9c93c0355b812c4a5388507a46bc724dc7c85e61d9b6a0e0e6dd190e9cbe9affe837cca5811f828428f1acd38bcfb45e62dd1fecf35f1e827b3fed3a49e42a4a3769a1976f9f414760fa95061eb0222929290e26ec9a5742fe3d0726dd39b6c61749e20afeedd710f572ca4ab4f14d201166b8e78d2aa5790cc63c5e0beea3919225d4f35f5910aaea10388f6d8f6c7f5a6fbf7112555d1575dee1e91d254564db26525c43588c4685b3ff69c926ee61a1913251115459758d5700e4df8f52ba72c4ac71f1acf49c5ec47521addb204625a76efb4cbbec06aa949bd8155cc0f1d6663a9489df11fc9ecbb64baf5a6fbe6c5fb38fb37df35c2926df6a7de4e05e6fae0af26a072ff6aeb18d3bef1ee648d4d31900cb)))
(br 12
(br 240
(pk 7 22 0x2c28dc63966b24b3c4c62605c9f7510acd526a3b497f5e4c634bb7c2d7ae9dafa4d640923994c68893c5e5df6f2a125efb8cf925ac6bed75fa8a5b881217b6c5be3ac970cdf6f2e9c01ba11caabd692eebe2174e3f329d90d2ea7a9469c0331b6de434fc4ba85bf9e6126632bba41a4c0741efc1288463a3cc72c3421b25dc9cba480249b5f8f)
(pk 9 24 0x1f64f0bdf792cbdc0a2272b22d04d64873be1745260b597b815edc5bddf68635611673c6efb79265358279c9cf78562617e26b8dc574413939f2cfd0ac5ea24cc146e6bb4d7165f59fae4bc6f2e27533c949f13058bb6bcda7499f6db44fb6782d842f3734df615f457ef1227a49258c9f0b966bacfbbc966092f272e41ed0bd11ae2fe871772f2619f648ed25d2618e7cbd141cf78992c0293cfc67793cd43a827b5934c935dbce48e6b99d9fa6f25c19ef802737f6c2872498fea2b59ae96da4798db6a1303b7712387a3124a925d6aae49638a347735cdff7379be43166fe799f0544fb3735cdf267537da99e36f3fbe276497b58c2ff44317258bf59aec657c929949f2150b68d0aa6d255ae30e9ccda6e3b3ed1678938986bb64c43b25c17be398b9bcd649cdfd815f4331f8ecce6dfec63fde247d1b97396b8c86b98f8b49b61786838696d06f98d7d6419af5a724b2c5fbaf188a55197cd9c73ee14f7e43dec6ba27d3dd902dd71791c6ade6bf364f2f8bcd8f889ef5ecd7a653599bd8c6514d5b8dbd26ba0fb7329825c739930e76fe4bdd))
(br 112
(pk 8 25 0x425f6dc2d638c22cdbc55eb3cb20cb26de71279781236f87a44535fa8188a556c22019496d7e31e049dc93db98ed2670537b59f75f179ffb1f618b4b6776be63a39c48ad60926dbf1c6d97f2ce6bd40d046b8ac0948d428bdd59249893fa5e0a025a91c1393d5ea585ecf1adae96dc866de0bd99fe702d6671fb488097d4eeaebe1c7a39256531a75ec9e8d7667b7a3e67a92f10bfae71e6c72c7156fc5048e9b1ec12159ff866df3ceb8ca0cce0a0efb9c937140ffac09734ced60a17febdd2e9a4a85f968a04de623b4c98328dc65c01)
(br 0
(pk 6 14 0x23a0926db00cd32911e21bb89593c090984b23e49ed3df10f098bde49fee061e9c875ca5642ff91a5c0dd76b0db227b23ad39bd26d339797db4fd)
(pk 9 25 0x711aff37bec0798b0c7adc9cd7e9c0779087e3c0718f4a19859495463f5acf443e9fe71ce79919bb1fb6e01844d75d432c0370f74fe3fe771d4acf350866f2d1f6bebe494d86f61137f678ff26b0720ba705f1c93aea509e9bc349e925a49e524692dc6c92d65361b7e565844f59acc1c24936db59f207692549e0dd1f19fa7e4a2f9d1ce245a7c7834569244a7a8b49bd07680392f9b26fcc9809479fa5a0d7ad3025d3b7de429d1e4a9a7865e9dda51e13a1c0bfb25891a70c2b17cd9f609b46df0cfd0613f11e65aaf8963f430fd2f6f5887ee7f84e88ff21a570c2739b3cabe6deb8c8ef2661b4b7cf68272e21724551df684d2526341aa3171847fd1490c58ad9e0b8398f88ef1a0d27b508e865e710d963df6e47516186ad3a0a0eee2aaca29bc57a42fe585ca9cc730a4b2f1de6e596a6f0992e4d040a3648a516bd23a49ddcd81749f68bdb5b5ea06a6ba7109bcee9223afb7cd4fbc449625cd0f93d047d89051a5fc199cfa57b75cb81a3969c6f2c9cde79a2520a7b01c2f13592e39f76b)))))))))))
(br 240
(br 84
(br 246
(br 30
(pk 8 27 0x5213417b04ac67f758db7437021db9a80c9976f97444a5f6e2436f8db3c5e315d98e29063b20c6d8dbe6f8518a2b3ceb2f3ad0d77191fdd7acb02b11142374be4e31868ec0ee3be6f9df4998ae2df17becfc2f66922ca18fc35d7aea49fc621752478525c1edafb1d8abf761743c679517964f0aec628bf458eb3f4518f1793c170692fb0bbbacc2fae594186c8f1dacd4aefdc7fb490d065c2e262b03cea7de7b69e75dd1171e29baa7ae76be4f7ce059959a026f013be01b88bc2f8a1729605be2f21e1b9e2e974786d763f18a3)
(br 18
(pk 8 30 0x166f4a9ab0f5db9d0cc95078af935a436fb5c782c333f067c77945264d3aae31b2411fd13af22d911f2c5eebb297ccb62f508c43323ee8f9d9293f956cc31899e12e8a5259dd11fb5e5f619fd1623d0abb52e0a4ccb101ceacdf1ea89bea436bb28978664788f8c47e594511f7ce58a0d761b1f91e313f949ec9ea0519bfc4bab246f9c527ccbe288fa0cf3883592e3623d3331d9b7cb12eaae08161ef9c5e8a7e5518aee023c9dd4955817cec69239eea88ec823f6062a94df63490cc8c2e69d815285189329e35d705ddb3df6b28d)
(br 6
(pk 8 27 0x1571322ca49efb64057db2de329ccb563e94cc9088cbdc40ed2a522dc544d567675cf9caa7f16cbd1e6df194405b22ddcb8f05fb24a462f67962fd58587ab3517d00ef84aa3f633aa86e93262b21ea949f81735012a91e312933e6444fa2cea18fd717a89e70daecfa7e7f8a132914b45647a944cb44bbb71cf64bb7cea4ca90999194978085f898c9ff4b3ae0afbeb049f3654426465dbed77123cd763ba27acfd52901fbf7166e8fcb3b72cfbbc9eee726484bad596688a51e17e23fbe7df2ea493e8812658ef31fe8462fb7d6380ac65c52acbb82b5188b21586463f39c44f6ce264bc51ce2b11827513ca4446282937dfd0e737bb678d)
(pk 9 26 0x174ba765d5233a64fd66d73eaa9f47a0fd061d8fd6658ddb2df0d0f4a40e0f4aafa588fdc76966432f28962d38cb85d6b97b2995d8687ea4c0d12abec01630cdf3c3df3c09190a03aaedac9d0159964fc332c5c5be0d1e932a576d22ff9c352e7cf3d661e8694a89665ebb13ccfe2800e0d643f8ae6b481e3733974e4cea5be169936be8944bc3f3386c998bcb1604a40f51cf2efd2e410bd94305eb0aa10fcc3d22f913dab09b0c2aabb7c12a65c40a34995d3f3e86974bc99e32fee024df991100d14ab9a73deca08549bdb4b10dba452f00f44802676d040887e6f9d14e7010daec7e6fd985fc4bb8c3346154abe10a914fcc78748aa5e2aa2a810bf3cbb7c5559b30ec662ea9466058d62606ed1e00e3359b8ef9de5f6622ecd5fe1510aebcd907f7634f7db964360df5b401d325c763f520d17a5034edd4d2fb2810f78e0a4be0527a63962e387a1ae20b19eb87f8c1299db3d87962f99276b86c7ef088ecc2341b5d8df5a88dbd666720d0f0f4330bca8c4bac6313a91a646df7d65da3c5b2f457f))))
(br 177
(pk 6 19 0x157522f1b9d486cf0cd66a106f7d4a6bb7e0c261a3190cb9faec22621ed32aca0c6e75159e75dc523)
(br 137
(pk 7 26 0x52f6190d64a4cedf2e0543c2f21f7e39c1aec2f3b20a30bf885d8dde99528737ccfe5c7e3473198c7876036fd06a4bca964b1230f486827f4a86631e3111e7b7c76f98ee5ebbf21720d4b3df3598bd763f4f0fb8ee9fdbe5992bb2ea94a90cb3065d490e90f5cdf5d2246751b30ffb)
(br 122
(pk 7 21 0x4a81210f0a1eb7d2a7f1fb025c22785bec0afcb919895fc459ebb5947ec091e071feeb53e7f9b7dceb0f5298adc59ebf23c42ba7857619b5d7124dcc40aacbe9acb88a49d59ebb298201664a040e7847ec9df3605c4627f36fbe19aec8f7ceb10ffec40444ea3b7fbab716058c6e92f9aed9e31f24cb19d5c5)
(pk 9 26 0xefe5a9e079542f23cf7a4d214675223da768f6fff210e322b79ed64077bd71581edbf4ee6f491675cc0bf88f2f6d0adc7a01b51675f3cfa526043d2abab3f90db40feb338aa8a6dbc8bc56fbffc527e758571718a43d55c15f31791e55154b7aed37e1598159a036463c56ed5f2ca90e99ce47e01ca6fd9f0774606e870e5e836f93cb65fb6d4bae5d6ba0f69327e5d6bb78d5af2473a91bdf429f46fed9feef35ddcbbe5ac16d4e045b7f59ac8f29f32ccaf991e29abb7d068ca69275c478daf94979b0e0c92c7b752855e43f225b1bb7c39f4fd825c1fdd23110cdf30f54adf18a64ebc5f61750613bf4520cc7914fdb4ba8ada47a08067f758ffe986a4430e7810b64b9ceba9d6ce02816cb78fca41e198a50f11eb2762945338ad063103dd7ca92b763fa37d8aa7cd1edf0ab887e1285dfc62052f31a31328f576407ec3335cec2d9717a905e5c8f219186652bb3fc52ed9e463b450acbd8d0f992f33a8073b37a0c757c724e64e152ad2b3738b)))))
(br 72
(br 172
(pk 6 19 0x1a43b6fa32632948f9ced903be65c80cc8e9e95a466636fb1c03d5c891fed31d943ab3a81e84b3b2e758c5643c0e7bdf321803d28cc8700e016d7dc188eb3c737d18073135de145)
(pk 9 36 0x23e316be6499268ea22bed37d8a8216c305b2769cbb8dfefbd9380e7741378afb6b3cc464c0663bb2714bd995c741962c9d817cd575347edb19d268c2a4534e0488b25f21a702f1be672f2dba53194e01a8be893ba6169b271faae92db7e1d9e61529519751cbbe4b1e7416516dcc8222d0a9de4c3a7b0b024ba6766564e8301c096dc6454353d0996e9f86d99dba56ab8db34e9923f1e7f85a1c2f4f1ab18d11ca75286f131ef83916936b8098263f709492344746224f2c5f32921de417be1fb5cdf34fc7a73e6674a04c700cce3f64e4603acc2a4f52bcb88d3aae04d9174175cde6aa522fd7b884347e46f2d65c0a7185542f019aa0c5a049268e837483da45d7c3aa50d6f975e85e474d9ef0ba474131cf615e7435d3af8716874096fa9457b5f2f81d733afb7955c8e0e0f77445a672f24f52977d1785a4b6af5d3868fc6234e469955dce29ccf295e6f483be8d9ac53b891de5aa65be41b7d4bdcc634c6ba73593f2e8afe05b182dd73195be6598323d7e89358ecc615c7ba16c14c9f68b7cbb6e9))
(br 246
(br 116
(pk 7 29 0x3ad1255f2a827ae204be68a53c91b87a6b099c87fba45ab7c2cb8310a835d0d4bc53de5947884722a6b03dbd76fb1bf66545e20e5c133d76885c39db3ae9517a8a599d18a86eaec0f5efd31ed)
(br 100
(pk 9 30 0x4b19e0b3e926b6497242b384c6e3fff9074c7f4f3505af7eca51a1b71ec92f1ef8de738fe344a373bf7cff246a09a7133672705b1869092def3192a2daec9f0cdf150171f101565f631e3141921b3f9aca461bd5d8ffdcc7f4161582bcbecd40f0dbea0963ca4b306959f068ab89ef0bcb0bb3ae4d39c0a13618c57a3f1129415d834dc366b24e752f27daf02c39e497bf64f0a88efd91a8d37d9d1ffc78feebf19642d0e639335826520abb499f09cee74ce9afe95e3ecefb26ac61b7f82f0d26e28ad7415da547f633df066f9278d0e1a63fa0d6b00632a205014b814627f2944b1efbec7e7bc0cdd655f4531f2ce62dc47f2581e3fdf1a4b05d943a0c7defa0cc3ee1ff7c996396e28345c9cd7e8802866330255159bce4477c42a2e205831fed04f25e3513fe0c3a726724af9e780cf67f6d052ca9359ae3296c5b9318e3480acc7a2d9e70d9d2ea118dd)
(pk 8 29 0x27fe986890b499442b83675ee5b228db5b3f877edd53d3acced5cff5d4619edb174a2e86555151f863c95c7b28faf24c27b393fc89dda616f755c8cce8250a8fd4a0334c121beeaca2a7833f5906cedd2d8fc9e29025f3b2c9cc62619dcf1fb2711a25dda16f5fe975fc8fc781ea2eb9fda622a5125f75db6e720defe4518313cc365b47e47e9c239f907571135a95f323c7fb3c41e80974e14fe92e2052eb5c605f273948d31acb3d8606f4ee771319fef971f49e461ada523f34f7cd7926bb79706f2f6473151086643c731ae2bb319787f14017d8b99039c5b7aed920db60db1a5d262463f133a3feca24e403e32349339e703cea360df1cb2c65d1adf35f7bcdf3f5db50fcbdf600a2cb)))
(br 60
(pk 8 34 0xfa631a6acf4f828a7e39cae3c42b2aa98c6beb62510bc7b8e8e71e54db0d6f62b3915165d719423ea4340d0b49d730c28d60c83cf1f854ce72c77cee88e1a871571b320a76393df4b6808282561e03dd2817cc3286a656764030ee349e0911d7788758d554500fc8a7025f363df11ca735050f4d647ac94bc7be658f465cd73ce3457dbd042839642c3d6be47a68c62d6c0bd7991f8b663613bc5ae3884037923b4f0cc6ff9335e08bbaff4166bdd152ef11a8d3f0e0dc7be0d5d6b2fb7107748b8ce4d7a2df0d4bdfa0beb6e91afb7187d9797cf7da4b25396c5e63b8ef2b37cd4f43542ab8fc63748de3dce1ae83c0868fcd749d9ac972300532f9a2cb)
(br 48
(br 183
(pk 9 38 0x12a27dbc5efa931f86dc6f5d8170e694f8a636aab81e7f0bdadb4ebc29b7fc39660d9e629de6fcce3f0edd1fde120ae91d18bfc669fad31b95b85b11098b6d1f91cc8d38d0110c7b2c466bcbdf2e1f98c752d762a93d9e6997d91b52cef8d60c9255ef1fdd44febaae6bfb75d45231a1b9199e867f33a84ebee36e1ff159a2bdc8df50711adb7cdbb5c031aa2a71b2631a965d27c782dc9a0281b182b021d29c8c2af2a526d2cc724bbee3f1ba65f493b263df0d2e1621769ef0cdce173e7794b7d91f57cea1acca313dedb9e789e117aca0be788c2af4363f358c5762f5386dddc968e4f791139d04c68cb88ff576f771a5087492c6f3bec9ef098848d06171a1bfbbc85f04d6492c36ae156cac61d1791b89fde4ce1536dd390763dd05a58bf8e34dd6d780efabd0f48d995577586a64627bc5ebb1fa59fe29748dae8199c6e22827f39bacfa5fb5d582387a52e9038c42eaa36d8eb28ffc72cc527af75c5e5975ee69ad7679deec0afecc1ef16d1f9ef0cd572358f51)
(br 201
(pk 8 24 0x76bb4f8bc363dcb8501ebbbf31b7cb3fe99960b3786c86ff758bd144c59df46631b85aee54df6b11d107ffeab95769642a466f7d8c7df6a303aeea4b6702ff1a9d81dbb328d7691936471f87a5283b5c0a6b2cf26e5d9e340563596a0a34ef7235f81c45ff63e2046be51171e7b89860abf2c4fee2db1037b5b11c68e3ebace592d5051d1f973ce7533dd06deb87a9923b8a4f560dd29658e5acaab868fc1bb41be4b91fd)
(pk 8 32 0x3fce6b5d7511f883d75fbf84fb78b71c839e39855d8b516be960bba09ca8682fdcfba627ba9f575aeb9f56c9ffb34fc89f6adf22053f975ab0c935afbb86794f757e133fba72da943423be7bc1b2d426ff1d7679bcff9a5c5b72bc166e0d6e97749734bde2d9bbcb9c7920efe0b9623be9b388fbdba54670ea9a7f6f690db89aefb0c73c11add92abd91fcffbbb443d65c544352d1b18eed2c64635fb7f85c26bb1a154a49f2f3c31fa6563e6b0efaffe5cd79525b38ffb26b7ba0622677b0e9d6e98c739bde575a59b66b295f918fccebb03eefd06b74a72a3fae3f3ff7d8f91a069f33b9bb43fcbeb98163fa1d33d8cde1d30b0de51135ed79660d93baf3a91b7d33441a960193)))
(br 36
(br 182
(pk 5 21 0x17b14adeee23bc66fad9629645935131c185efe1a521ebe66b592c797)
(br 189
(pk 7 20 0x5b7d74b87eb3e3f0255793f85d6217a9cf787a19959841673c6e0a5c58572cce79e24ba59b30cc428ab298e53afdf6f29285da73e7008ceb3ee31ff9ec334aa0d25339d46e00b3ce6fb1a7b98d128a37eb9ef9e5cf7008dcbbfeda636f8d1d58b7384bd72f44e24494e0b3f450852ec9af9e636739bc9725567dccfa287)
(pk 9 31 0x55daa73c2b371dd68a29cc715c759dd0f776c97e4daef12fc95fb2505615f5ac8ed4d2d81e671f9498e0dc7796dba5dc9cbb7e99933eb020abf1ba95ac1dacaaa94b5b82561e756993c2f2c9ca51e94a6b538fdb41edfbf974653938087a452f2cdfb1a9410d952af51e9973b7cb875bf84c15547f52178f5f32ec082503dba42598085e32bd0144c5893ba8082537af5a42d367d17f1d737efc336d7dbcb1ac78da1cfe84d64c77e5b03d07745bcf04a591ff1186646edf2e098b14ded10e43a9f39d193da0cfac6bf799359359fee93dbe63d34cbefdcd77bc356d0f4febf1a9fbca54a4b8a7ba303af15f6347e1fe765317ae9bdf62c7186600a2cb1f62d255986df3bcb89a847caaba8304c556724ad5078c77373dcbb8ce64cc7be14b56f9bec87fd7439aec3056b2e4cbcbec68d7c7c9)))
(br 116
(pk 7 21 0x58e584e7160dfce217d92e0d908a565ee861964b0b2e751bc9433c59713259edf08c65d0e166e9737c997e965db263166335df265c8d60c90b92d0e8964c65b5950ddfa15ed174b3479d7bfbac1b8a0dc921974563b2660782aa9754a436d156cb7e3ab4b5db2df2efb0cc5d2f46240cc5a5acc025d456043d7140566bd515dbe70cce6fb416b)
(br 100
(br 112
(pk 7 21 0xa731c50d77d7160cbfe673e192b8e7d2cfafe731bf915eea2833bb0f30a9be4c7249683113ff25b4e159fdce495247a2a80764f6356b085127b5231bf94c997056bf593deda96abb329d580c15763f005266b296beb1e31)
(br 189
(pk 8 30 0x1af0652b3735047e39960782b79de1b4a9abfda66bd130c2b0530933f39cc59af44e7792e7cce72597d7cc36bbe125bde6bc1c722a171accf1077fd8852af2773ad9f73ed27a1b1bbfcef49354a85417867380433cb05fb9a8dd440161c94c66aff591a4a9a8cf8d449e739842de4010cdf67343828507991facded8b39c19cb3b885e6cb19326afb3bbe12c9a8d3c835a859cd0e150858f895e318d510b33ed)
(br 217
(pk 8 22 0xff279677c9f867564cfb6fe7349e88a29ce06fbf32d7359231850d87a3f7fa0d767f13166668966541b25b506b1bdcde1b6188c90e9c93f9efb266f8586beb6a7d9c160246f2426951171c021cf32222ceb9c796157949970996468e7198e8967e95e590b0bb1cfaec14ebda73a4964dc0183bec2a1d3abcbfc4249d735710d0fd76bdfb32497fbeaf42efe0ddae66bd131aca48358df5cf2a27eca4803062586dd5b39e1c75cc8a74b71f5cc714c65788925599535df09659c99009ce3593e3c956fb192a83931af64af225f0837c9b4fee66725b9d2433005f6871ced76b)
(br 63
(pk 7 24 0x1fd240a6ad392c3378fea70abfc9ee3acc36c88ef8ffe3c7fc635d043532b4e0729c19836e7630a81fbe0b785e5677e3ee585a1c550dda59a2266cc9855d71fec9f086673bc869cbec4527f40ddf6b)
(br 49
(pk 7 21 0x9916ff3b9c99de434bcf964dcd7c311f8ce725b7c370c7733365c50434d6481a59637f6fcf9ce1c9792751493364dccf1263a271357c20b05fd1ab1eb99f685dac0bc67c283a0663731ddc93cc7f3b7cc6e711790cdf692870d7965c47c6fa93262640516f741719f30ac9a98cd7ecfe8fed65df69273f8f)
(br 35
(pk 7 20 0xca267f30bbe78b5114fd2385ffc0b2ec223ae0b008d3b2704f5f0638bd91669fd24ebea2173afefdd6579990b62dce6ba5bde0d67cc38cfbb2342f0702cac35e7680516f70ee5a0e1acf35d66fe4973970cc5917bef27be24df15)
(br 30
(pk 6 21 0x71d73f5935b0a4ce3fe0b5b184d3b5f393e7df36a786bc98ddcf3f331b9c1b1444ba49c7fb)
(br 93
(pk 5 13 0x27c342aa2137d37985ae4f2eff1646a89c8548eff6ddf11)
(br 75
(pk 5 18 0x21e152cf67f0ae548977be7791dda99e9764d65dbe7c2738d64866fb)
(br 165
(pk 2 1 0xb2fb)
(br 21
(pk 8 20 0x497d0d791a7133769516fb7f453bb8eb311793e139c0a00c04cca4ad735df9364478e64e31f764591ac692c90abea88875f035075110b8cca5507939afed37cc61a3f590cce77f493efb99d44df13797d892df2e029716e29630fd836630a1d79456376fa9463c333abefdcffa279ccf3206d2e4be18937c13f7cfb16fee388bc9f09ce71c3f996b9ac905ffd91fc0b2719643abb4f242aff7d5110ebe27d25c6650695c9c1bb41b33c14d5e46e5d14e75da48fa5c680724976dbf510fcfb8d16581ac725f0c4a65)
(pk 8 30 0x12f5d24997d93c3fa794a95173e7771d15662202f7e64d64867b4e1ab3207b0cd594c42e779b21098129dfc26bd0ae31bd8cb3aef84d32de3309d414e4f6c34a81e61331cc8b792385c887fc6ee7b9a705ebe0cc027bb9d4435f6ff1a98dfc99130aa080220efe9282112f4e7bd27ac601e5855c7df0dc2da61b053561b9cb2347f59faa2eac1b14d97f8fdc9aa2130d005af924922d3e82e3a88685566c7be4fed7ac78b2968af20391d6571994ae4e1acc99cb3aef85328ce4cbac5ed3023f5e81e1b71d66a20ff3e1bd7450a9ece4260b05b7a2cca89b5dc9e22f20b1a73836482bbe5c7b099fc6eb2a2957d6bbed69cea6715fb8fb157199e4be189))))))))))))
(br 172
(pk 7 20 0x7e756334045cdb3bbec8e466f80e47ac86fe355d012efb0cdc694acb375b403d0aca595d0d6350bedc64cd5f59b30688e92726f6d8dcd4b3e21b1668e5e55eeac85f077dc49e12e91d33c745)
(br 212
(pk 7 30 0x896b9dd8d56e156799ee294b8eb2a9a63bf0e3f3e108e92c5f1ee204dd18775ac47327d054aa2e9480955d6c0a4cd6a2771171025f6f4ca7646db9c349e5d427f0667f3791c9edafb39f7c2eafc095501422422f09acd7aaa5886a9c53c046261962e6acb7d015eaccdb5210e04f7eb9bfc5f39fc8df707)
(pk 9 34 0x35f0bcada6e9db6daa0949e53812990a8342add0d3dfcebe1786ccb68364e323125021ba6f8b651aad75fa8bfda682faf204e331b6d321a8e318aa5e1b1fb6d3274e2a47261154ec0a3498893ef42117b598ccca2f477269e14cb8e144be52a22a50d35be6bd0f789752548035ea9409234c85469de5ce630ddf086c9708b266b03bd96249c1987642f5b24e0915add3c205e382f5fb9a0a832c566e8983db30a7ba2f0f4568601c12df2ec0a94471a1537f89afde82a9b3dfaefb792355e0e016a9e11b11cd7ebc2c477a589b555455eb085f47a567ce3267d117525f355b2499f9044536c074fb9a07b03764d4926346aff3d84d4a03868ddac16957941379a86c7e23c62646a1d44f2d66d8364f7cb803f38492f635e80deb8aaffa2c08feeb6afe4d4a5df263152fde50e6d571991076d936057eabbc962831f90ea54cb9dbeb25c1f976f8d114bc53df90773a0283604342a52b23f7cd576b0070f1a7326fb3cd444de0dbbbfdae5c37976d37d4b8eb31f8bd76738b1ac5efb27af5e48d7653f4f7841c1cd62f2dbebdd7e5217b9d5735c69afe3cb91aec7ee9de6e9ae01457f)))))))))))
(br 246
(br 84
(br 54
(pk 9 30 0x2ae7fa4cfe633b10ad8fd17e85bfacf338fc4abdd36cb6a96280af31fb8e8ad47b836d1af59440bed53162a696cc7725347e5244fb8c836f227fc834163e3f2dac80c6f3eff8c7a2445d647aa995dd0548bf415fe594f1fd2823f506462f81ed22f2967d13193e643fa78bc4506523f28bb9b837b9350be285e142f1ad9d23daddd4c81e37925c0b39232da4beec8ef413733facce7d8502a786d5af202ddb79ab6bff7c1f803833039ea2d7cfc3f46e3680d06210a91e7717ff975fd32df2e1f87f159cfc21fdd3bbac2a84512e0f08cbb5c4204aae823150a6549445e18b27efae6aae5d590da0ceea101c833703d6552ad3a9648d9d8791e17a206cb9d8c40b03dd87f8cdbab462df61e14824692b3159e341ec090a44fd2264c0b8c8f4106ca93c953706c3dcf2e16fb5d99e7db9050e9ecea15df0fcbc792a9dd412e315e6c32d8b42e35f54a7f0b8a23a1f7)
(br 30
(pk 9 34 0x1661bb3a99c760ae2cf73a6a72f2826f1fc146a36dc0a5a8d476593846a5ccb2aa11f229ff5982f0272236f17c22991b678bc1b04f3c46f3f2e3f9c88c90ecebcb22cbaec12b8948bf5c4045fd89599d24ae30195540320c8b27632e52293f2cd5d242cb3016d065462f5ddd0aa5ca48c2f9eb355c5e92bb1f9fe28cf3ba3f08ae8d27accbbc73b919c66fa30bf55242f37d9d9e75497f7dfb80b133e67667c5291f8bc994675e80bf9afa6452cf4f00c16a7ae8b73aea933a6ae2a91ed25437197fa1321adf3f0fd4b3c8c465e21e861bed2ebba213c22951667a1b69a8a7e9325e82233eccb68d4fc5e431575213b3860b356226a3f7d8a39b61aaa9a677f94b1b022aed2308c05c4b120c7e279d3407748320a914c0446f0a2b7c6970449ec652d2990b3797794ea3736fd7b99d6619d4a33e83c2e1bae348593cba673c0f97a2bf8c417acba2b04a8292c9d573f85e0217eec757812c4f0b8e2ed57e77dab4fb8ce398baccf1cc2befdc80b1c5013b4c7445d552f09e642f9d5a58a49fcb5bb272817da92edeefb6612a3b9961a0ef94b89dd15b594c5e215d63468f)
(br 18
(pk 9 27 0x5d29711881e3f4c86655406c8290dd69223c83b20a176f1d964fdf62c3f8a2efdc65d3e8dfacbcba2afd23f6814fa0b291ff8fdd45b241a78a51e2f6d490ef16994ba7de6c8f75c997638c815ff5428a92431d9dd49335d378d41e8318b889956428be1b1fa30fb755739b419dfacb90f4c90c6ee27b0fe7fc56f0bfeb88eca4878b6318c58bcd43643cf6f2ba19a37de792b7619df48e644cde49ef9c27a37f0da9604f276e23f5d6b8434a1fc2dcda79e11fbcbed277c7fc6cf18a28d1dd8c371621faedba4bc9bc17a4c2fb24dd08f9b596d17a2aeca5be617db91676bc76f2df61ab515766121e1afbcf3a9ee08a4bad2df7345f7d03c3f52693727a64b9fe5e0bbb39b67a36da20b1ccf214734c9f974bc139533c6cb8a51b7927aecce198c7b93a85d77e9b705fbf7)
(br 6
(pk 9 28 0xad7e9fd325d521b39b3f34d28fe0f2ef5af3508c44ca3bc2ab797297d9fc3321e7507ec9f6762c5e72b761de32e8291fb45d5b2f1fe6fb22b709d572ae170b87d9f326f5da853d8cd5b8884eeba8cb20ab2de6aebdfe37112ebdb6bc88f80293a696c4ca94643356bcd4259a518c1837854a86cd5fef213c13f4cf3de3e927d2f0bc17322163eba8cebc65cba7ebb3fc509eff5284cfb746bffd905ebe05d207cdc172401a6789fc05fbb4520f2c85bcc182cfc6fdf2f862c9ca55b476bb178b35117d0fdecfb8c2e6e171b2ef9237da4ceb0492a50cf53db737d4984b68caeb50247e673af169d50a55779be927b1b14c12e7ce170943d5d47925c4c4bb0bfb63044902d4e6639cd9b971882b3dafd61fc5237058599632e2982c08fe7efb6bb0f1db3d7647a9542abac44f4c88fd1edfe376356b7df6bb67948c7c81ea4aeacb197528c55a464f3fc51a04ca5c4baeb3c2e5276c604cbc1918994aa432f01fb413bb3ad10590ae6370ea06ba3bca9246cb8e6f2a22b0d8df7c83823bae8dd8c3318f4172fb1cdd9e5643318f21efb0bcf05ba85bba439753d42937dfdf7)
(br 137
(pk 8 26 0x3b24c6e3f0d8c793349736333948a60c80dd88320dfc9975b9970bcf871cd6c73fa2b76b86631e43c35f79e07c13506eb45290d2ebb0b8fd9c2127fd2eb3f5c2f4543a04cf63338c45f51396faecac52f3802751e49e1abb248b8c17730d8662f464917ebbedc775853ffd517b69f09d06c31599d04eacf0cc6e0dbecab1975c8c78cf052e2c87947ecfbe38a6857626170d85cec5673004ea8343)
(br 177
(pk 5 17 0xdd327e7dc62f8aa5edf11e1352373ea303cb3231197e78a50c07ed2efb5d8265675)
(br 122
(pk 8 27 0x1492a0a1391b3d23cdbe3e04a973575bed46aca7c9f35519ea7812f381302dfa505b7c5704b85333765d85fd8a4c4c089377bfae1afe05ddfe7fdd85aa4ecc0e30d47f15ffbca1173338cf3281976f81e173b23495d8c5046d9e20db476df338288704b81bb1f368097117155d4a3b6fb5568c5f646db9f80b5923e646e4641c6437818a5cc52a0453041b671fffc993b3cef9d67ec65d5acf1888fbb50ac40ac63c3cd98ecf415dbedaff4992e8f5248c7ecf5db0f5293c62ad3fc5)
(pk 9 35 0xb16959b57ec87ac0bda320ca1fa99f013250545e3a0ab7842e5b6e8060b6c8ac0f37b6a4a79247b7ff24abff6e03d4fe6cdc2de9a50a4dc7f321dc6cd4ef37bfcbae4c700c53b779492e9fa654a2f27b6c99758f96d4a07acd141b7f1f9104f8331c5f39beb48abf14033e90dd3494e3e7d2f3fdae6bfd6073cbbe40f2e9fa654bd61d87b5b14f58a516c8a70db557ba4f6dd4ad7d328f1d732ff4937a3127068a2111de645725376e418a9ddc723d325b52e335f690d64803776911ba52db96c6ef305be5c1fe96fb68763d2caae030fba5e5016f81e772ec3112f8c53275b5cbc59fa14ba2fff101baa78bec33cace635e4346512d707dc5b48c5e4cc554647edf448502b7cb11121e7fb26d525c2f492199c87b7db4a5648d04fe313aa3c592ee26ac8c622f77831e14fe8f30058622da523f0781f59449273ceebd05e53a8ac0f6d950be3f591cd0f4a9e7004edf61de37efd944bca22c3157e290cfe0f8cf2a31179d4fbb405b27efb08cbcfb8dbe76758df64a52b060082ee64cc5e313f9e71ccbe3783cb2878ed2afb2b99162f31b8bbb))))))))
(br 219
(pk 0 0 0x0)
(br 72
(br 116
(pk 5 14 0x12d660f775a8145d9b8e5391e0b8ceb82da9918ece58e67e63a235df1aca97)
(br 165
(pk 6 14 0x7fa8978442868151b7cda833f35cdcb8ff5a178a7535c699d29c45bbf504a47edf2ed92e41e2fb56b5)
(br 183
(pk 8 20 0x826f8b23becdfe253aae111305850da0bacb9a8ddf724df63509fd1e4bad0b91c51c8dfdc16ff3b8893dd78d12f7d32f719dc6e27bfd9be34378bce4b8b2bd4497f436d2c4767435648b7a589fcb9cea118ab6e87d295c835df1ae99d25ef973a8ee6e3baea64df1a4f51ff104b974bc622cc634e1a7bd2c627f8a0ddfe5c2ed48ccea89ef18aec4d5baf834551fbafeed)
(pk 9 25 0x3ce9bec46ca7f4c452a733b82fb8725c449e7dcb1606bffd3198e647f1a4f0b7cdb6239e6ccc85a5ef9ef0cd4ab30bf37c41dbfd5c0d06bbe3da3fc36cfdf35056d55d2d185d5767bed12cc61e30d2ead4780abb21c371ae33236f0d2a6a83249fd70fba61622777b8d3b8807464bb2594f0d2eade7406a8973ca94ebee47129682fa7f27c52cdd39d5d8337c2c8b0a753f9bcdb4141a88e88ff417b59e3713d3e47ff0cfdf2e8c0e89e8ead3ac4a09cf74f2df43c94078c61b2429bc96776a0bfbe79d497fe0dda3fb6924285d0f1623b6fd05c4e884101d1ec6f27fbfa5efa306e5c261a057b5d835a9673c4744ea6897fcd7fadae631b50691a8efbfcea17fb2a33ab374bb06994676e8cee78ec0f0991a947e8a2bd8dc4e46e5d5afb174bb7d2469be73ee1843a827b11d7fa11d74342baef2c6923fbbbed2aad11f9f1aff5065d133ed6a88c1e6131e7b8ab5f675a27f93cdf1afb3235418d75c6e53a8ed93))))
(br 66
(br 105
(pk 7 30 0xe47d8a5bc42928536ef6150310a29fc44c7e54ef39672309d5af24f9efdc360bbbb219dce30582d59165c362f79568e8671b05790d1f948bf0c06ef851fa0d841f83b2cb85c699c8c0f893dcdf964709d0646051a3f5d9ca1c0531b3a9445e40f592ed70d02788e64c1a5247279dda442928be3f75a7c448cfb16f761bcb18bcdcb2d43f6b)
(br 189
(pk 6 16 0x6859be31c9ee22e2ec92f18d4adc2e75319bfb9cc5d9ec828b399d5066a4a9b817edfe7f858d6323b08e42cde77a231972393d5aff17d14ee8c890fdaed)
(br 60
(pk 5 11 0x1b91cd4e4b2159f793bb8869723063cd4bcb)
(br 48
(pk 7 22 0xb3acdfb5e48ed3234993cee5c136dd573bb1f156a2b48c21696f24f5def96cef6467833527dae6e714bff3fe4d8ce242714b461bed1b76ef2ff7d8893c3d202a7ebf869232ff5ac232edb4431f6bcb3d5a3155d65455d8d)
(br 252
(pk 7 18 0x8c52961b7d02b9e32f94ed1b9b501d7892273c23e7df3b935d79b4af7b959ad646f6346692f2e27c471b594b23224bc135adcb949ad77af8660ac17680e737bac919f893da3d02ec9cc8cfa76e21da96d05be94f123e979306d8df6fbee30dda2a0c756b31b7dfe75679ad0630dd8c71e9f0b6a28d7f)
(pk 9 29 0x7d9f692e0d461fc6b496f7c469fe230b58392eff0633ec88c648a56e7d7311e94cc6df1333c8f81bbed73713ffc47443fbac331af6796ce6957d8dd16c91c567561a0df4eefbc9fc7ee69be11c8ad47684f9497130be794ebb6934cb215b988fcf8c4dfcf451ceec2e8dfc46d7a53187ecf85b4ea978b0286f3935133b93df6bb296b5e4a7b22f11e59bed6aba2b481f948ef7ec86c5ebb45419a9acc7f4632e8abb1aff099ac8bc3d2e46bb96fe0ff7df082d3e6bb53281b640f1faed9e83358bce66a5b11239b7fb3b9c75da4dea215fd1bf685df66e27ff85e0573769bdf62d0e6793fe99e2d5a6a138fd7a2b17a28278cea0a679f2c9af15bbaf0fc17698c17be3438ac899b73ead694517aed7a3f75f4a63ac5be106a330da4342f166e0bff0362744770d6f88b4c2e2cc67f7b7faec7efb97121a8686c5ecf45512e1336d5ad2613927becdeff34fd93))))))
(br 60
(br 54
(pk 7 26 0x7d8fb1a2117a0cde6ac30b926b3b8064f25bed77e4968d05f683359234e5b37a8bfdf5864f3b859ad94de44215dba2877bdc61440d97588fa9c35814b0cc8c3d59a9e8fd42f1e3156dd34d76ae0d6e8bd4f557412e8a35c7a4d287)
(br 76
(pk 0 0 0x0)
(br 165
(pk 7 25 0xfa5f734bb810bc4e7d520a4663831de08fc92d901f45ee6d1a0ddf0ffd73798579bca7797d65397bbc91fccba265c5d6afa9e8ad3165aa0cc6ce6f41452781e1ad35dc939bec1af25add74eda5d137cee3a2e9)
(br 183
(pk 7 20 0x41bac1358eea7cb87a463694e5cdaffa1e868aab2abcb7ba898d1e1a2875976599f0d572331c52e171a0ddaa1479ef41b1aaec09de3717b69751979b1fd2ebac7a0d80c7edf2e0ba9cf78c56555c692575f6433ce75f71be699cbee196c7ec0919576ae9c5e5d16581cb28322fd0d7b9651a8aedb44c9633)
(pk 9 26 0x6382d8f0d8117aa9f09251bb1c91f98f7c92271ad3d24d5c27768814386cdee9cef24c94cf1629e2df791faaf6475ee6ed56055703fd7b477279b56ebcaaeabe37b9b27de6166eb0d7993f5df38bd651fa0de7e646633dbe9de784fa47f2b2ca634b924660847724b25eed37d0bb21393c2143a6b75986e16e27b2f23632e35ab88f8698ecaa1479f5440bd7bab2a0e901764b2375c69d05f4f791b9b4b798a2f32903d44e46efa1327bfdcd869814617f7cb8666be1859ba1a5c8d8d1e1f9ff74cea3b45d2f49d2179251cee35da1a19bee585e29d639c6df7f8c542c33e9ba288fbee7e4c4335f16f1acb4c9e61c130d8c5f24967e0ca448bd8fa0cb680a95ed34d767aa6a3977c82bcd82c9fbe41b6e47439014627de61552f1be721d571a2d8557986b0dbe5d4f932e181d75100c7e1eb9b416fbe90eab97d2036c6e6cb8beef11645f292798ef243a4c3d5955778f678d3b9b231f8bcbc50cf9d)))))
(br 48
(br 164
(pk 6 27 0x34be9efdc6fb21946f64d55c3d31b0ca7ada3e179a87ba403a78d398f742ca9c3d7d6bfb559398ee9c69c844ad97ba0a183d2af36a5792ebed12e1a7bd42967f23)
(br 252
(br 183
(pk 7 22 0xb85c1557231f8bd762c342fb716469245855421f807550b75edb18e7f6e75e8cebea25156aebd9623b5fe88393ee0bd23fc1a3a0b3f5c9e2f1d96de4b2e729c34bba755cd6bb1fdd3afda7ba5d6857d1)
(br 93
(pk 6 17 0x37c6ab544df9649f7034bff837e9be4496c239fecfba5afaed43aff0d9acce0fb0d570d4f9774ead1fdd3af4b41ed)
(pk 9 34 0x1f894195557ba34e3f795c7af48ea56bee9d9e65d6b0ff68af02d877c5234b9ee5d6dc342fee8311fd71a7679cf82d646d7ed3f984cebb4186647db88fa8658ba963703cbbc4265cd74407fdbcb808bca4d75396db4078f504aa3f36eba3489f72e6bd1431c5e49eab729359717b273de19a843d1adc542f77f5de6c59d771dd3aec7e1bedf65c5f5747e7dc682c23eb095e17d114fb4dad7a41ffea8bdda61af24f06a3b3d7625b611ad2585c19cb55ca42669bf8a63cc1f0db0c0a7f64b26e31eec678302b59ac920296c68cd207c586b8b3abfd9ef76192f9bb247df27fe965ee47cf32590817183b160a67e21a9737e0aee5453066b19f6415055a472ca955d798c47ebb7f9aee85f3ef5ed1b4fdc48ecf630f492d6d75d55c69b4c77506757f9ae89be8d328ebfe816ba1a5c299ef38141e3bb5418bbb77d5081e1aa2d7c57b271a7679b9b36c0756932ff9d788614e7b4df462e9bed4bc9174ee22832ee6d25fed64b751b45e7f495d91c49acdc0b1de49c7c9fd7df7db26b2cdd1bb3db48ecf2504e34df7bef73bbcbfcdfdbaae1764b2dfe2224bfd28ed28b58c65d9e6b1a4687)))
(br 264
(pk 8 30 0x36e05d0bb769b2ebccfa24752b5f7361e974f9d3909ef25454db0dd76d04dc660518664a846e9246d7aa967132a6f96c8e830d226b91f75e0711c5d2e2f55588077bc5903b9c44aaed37d48f79f92a8c1ab31e8672cba1a9529c8d0169ab8db8bd446ef9f5d24f7868d3aae69c617f723157db619b587db392d333aaa4cd6f9c9744265d2f948fca2a700fee210ef538bef9d7a9f6bea54b31ec86bb3010d65e4e35f4f36153ea8ed258f48092e24d75736e34bb7cd2b29f34e478635db506a57361ac9c5e5d5723a58655e9ef0f453a96f86646a1e20e707cbad)
(br 276
(pk 8 34 0x6bc92acb2ef9d66a10cdc4f7bf563f60414102c3c62fb690fc726fcee3a02ff2cb1b26dc4bb2fe69c0b0e70129c879cefe138fcba1cdbe4e2c833e6dafeffb801856c81cd64b25971a23fd1d68aaec6101c65d19a46782949278b19c5ecb3a42fb4b59d6db0d2eadd71fa891dd07ed4ce0794b9a4339d44b14f9cd2c176831d7035c7ca6cba70f75dcda9eb3291c5e405fcd7d02e26d8a5f4522c3e00fae0fb275990caa2702b87ee17d2aae3f2ebadef8cdf1a0ffaf69b6885e8cbab4a7ac60408f593987ef8c3b41ee9b328ab573de46bd966919c48df46f73bb89c649842e35f6ad61e1487a53b8954baec7ea296abba75691dd0bd2f48d5d6ff40cce2253b4a8a5ed93)
(br 183
(pk 7 20 0x599f4dbcdb167727bc9734d7a3dbb2738af75e2f6ead05c77492d5adbbc94eb37bc23c6421aedb2ef2df7db6e2a2594b011facaae53b497e26bfd0df21aa2555e5aed9e071a1b5e007c6ceb887d64f3ed5dcd8a735d263399b6ff59bacb1739a4fc3d230d2f74c646dff711807cf693de35ecb52c46255cbe15f76260d1fbeed51)
(br 165
(pk 6 17 0x23bca945563d26da25ca2db6f9ef0d0bfb85dce1a9746230d55d879dd75a7a71a86bdcdb92590d58c14bdd15e1a3592df797d9cd476e23198c7ad)
(br 93
(pk 7 19 0x249ee5cbb4f8d1d3974649e2710d6131e911fd691eaf0d9efaf7759aed2db9b74d34b9c3d29b570d2e460d3f74ead5ddd08e67b6db703dd3972364ebd6fb4ab4ea97446a1a3f17cce227340f9653b4a8ed)
(br 75
(pk 7 26 0xd7b26ba0fdc69cdb412e2aacd011fbcabb051bb0f7ec85dabec0a5e1e9e46673a0e5967e887d1003efd90d13295675a591c6cbecdf2c3d0cca73de136be2bd05f5458f48275737c8e4f49111b96daea3b413aca3)
(br 57
(pk 7 22 0xd7db82a6b260b0eeb3c0a5e1bae2bc75ebb08e7c9c0a6bb54199df59e994b924d3975f4d71683a4fb8ceb63da1ff64ce07a8b7da4b9132e54431992eb470ec63f0cdbe17e6db4c6a70be4fc48c6be4b7f82d84d49f8256b0fdf7d768367bed92ca31bb19fe6711f419e13de757d5d9cea7a311fdd6d7f255b5d61b57)
(pk 9 33 0x13fb7007522c406d1f73764761e8bb64ba1476a7afbd7a957a01f7c5e472975fd71f82c53dda2154d6eed2c908bb65d6bd41b2766553d0f47ea56dd234e0170eee32e13e432cdd2791f5d8c7e5c5ea1f716eae0ab85511d9e10f4a48f12f9dae5c69aed2f78b23f23b32b7d572c42fc04d71e97e21c45d48c57469ccfd229fabb1fd92cfbb1b6bf8892e8c7dbfd6904d5122f02aecd436221bfdbfc16672ce97dbf9ae8fbe4900e8607e306c7517957fbebec5fa637b88ea2df44fbfff96549ef1bc66f2791a4117d301e8e737f62c9aef954fc1a3ddaf34bec8e0dec913b9ae0e85185a867249f0297166d7e30f46a0a12c64830500ed45ec774daf05da736d280de92495db5737d1cb0dc0683f7c766d93c8c8b9236e344c7fcf0fffc23b4ea2253e1305464b967af15ead0cc45fe23ff4cf3d9d4038509fb92d8d240f6d6faeceb2a11179fd5a05f755dcc1617cf6738c188ec6695974ec9d5af6597384b2ecfd75e6facca7bd76a7a311fbfbe755cea1d7fdd1644cc7746bd06757fd10ff652d1a65))))))))))
(br 252
(br 24
(pk 7 19 0xd238f27c78a4a8a03a5b6f1236f25fc20878b6efb640f78f3635e4dce632f796be34e6b03428876a0799d063524e2f1531599d872617b5a8ed3c93c44d45e8a473ba32e399ecd7630eb0d251785412cb92cc18e64cd7bb38b7c478dac9)
(br 12
(pk 8 23 0x4040755c7f2cc375c640bee4781f1f9d88fe275e17c291fb57a4601ff6888ee39c7a52d89cf76be161336dd390ea24714038dc636e47c6e9cc7a515c41fe33b9cbec449e4771457f24c3649e5c519e6e9ed439e61b62124e90ba1aa85cfd4269199485d1a2ae9e789ce1ef3614edae9c8ed7cda30a28af5fd2e26dce755bbe66391daf871fc566e8fad2baaa47a0283156286b6c3dd4e422f520681c5f69598db8aa55d1e97058cc2392f1948ce425dbee282198d4bc9673078cf061a7b1baee4eb85c07ed1894aec152426f70d0ba3516b39b237e13fd69a42136fc7d71ff299e159a2b271a705c097d6dd769508fd668a34e6d81d740bd96d3fae86d884baa8685fe231025afa875cea2f9adcd6fb5691bcda7)
(br 93
(pk 8 25 0x1a47f920690b188eab76df299de5f1ee86bdc6e07bf8d3af245e7aee380cbd5d2bcba8a090aa1a4f6d9a412e2c4a523fe6c6de4e495df24b5d150464b1ca2f7df2e634630d0834a5fbad1b6c6db8c55a1a2ec6ef85fea84c65b509cbcbed8496bac7a4b3446da3738370d5d9c8758646833b99e48558c754cec3d73bae3df8773673bcba7ba56e90522febdd6dfea840e11c4947528691ae3de44fbd3f948123f6d99e61c7a9dbac9e4cfbe5d4223e0dad9f1aed42fefb4a0d44a2e7686af70bfd113b8c48e1aa52782f7412295d3d98ee9d4a55278c5a76fae460ddf50ab46b7)
(br 75
(pk 7 18 0x164dbcbb2837d338dd84fa4769391bc10d71ed059b68f36b9cc30b9244acfb9efbe5c171321d107edf2eb8f45189ef23ab5c59e52c9c698df5acc6473b93c5f494556a31a828872cb2fe6faca25f79e23bb04e7b859205da6b97893b3c666fb8a935c7a63739a4445f237d3b91c5e38f7db29b8e16f74539cff9b)
(br 183
(pk 8 23 0x3198f1786c13429ccd78a3f7590c11f39cfd95d89f63236f96cbe799ef3a0cd77513e5396df5a5649e225dac942e6e132b42f3ed77db4e0b27c1bbe16c64613b384d765d6a6b2d3b90bfb96609bed216e22f63353741c90cfb2cefa01f9f8cba963a72630a90ce49e1a46d54402e373434271fbdd64e4b99dac262491b886973bce33e13359c9edfd37d9cf0e754185e180b8cd63fda0dbeba26e8fc5e9601faf69bef7902efb6975137d1ab4e7ff)
(br 237
(pk 8 23 0x6b035ad9e3fef9ae929ac29711f1fcbacf054f842f364b93e47c357f56b9f9b24a0f01e0a2ceaff1beb4ef2fb5d859edfefe2f03d8cdc3de4a141f186bb256abb02b5c91d76407168bc0f20b79abfd574b454635faccf1baec0f7bc93b88a2b3c69ada4de0d6a5d1764eaff6318cf65fe82e37df75aae8a8dcc494265d2d768c9bed675a249952ce0c2335d2a2d2cf236cbe9ed8c37ebdd23b387f4b050799d06132c544e635f5ed)
(pk 9 26 0xc7b707ffa3f39bad9e679ac533e311e6e3596ff6fc946bd1f73646404e3dd39cc7529fca503eeda61d390d82be7529ac911e8c173e24ae7f2351bbfc6bf622d6d7c5dc7df55c5d218b641a025a7e64a35b735df37a88344c8c6f65b5f67d9bc44d5acdfff55c04c5105adff8c2271c9567e801c9e2f2e155db6eba59ce34ecf37364622a15a716bbd38d7520cd1b0f64e53a0231d1e0a6f94b275e8fc8de46bdd2db4d0607b6a0b8ea24183e2c8cc67e1a63f3251747e133382e36b5297e231b518c1624d5fe73868893df3c94c617dad864f115df2db1a8c36fbde4a6d86919cc91cb59ae6efb0df64620a8a6d9de43d763f4b4a8bc8dcd866fb167b6337cd3a855a35b86196157928edaa290f09d063f1ac284cf6df4a9ccba8f10e8896a2fbaf64b81763d7414a99cf3a0cea73c945e9)))))))
(br 24
(pk 8 24 0x366a6ffd580e553e7be1cc9a7ce0c5ec6739b701c68fda3eab88784dab58890e35a3d2a6f1782f1f932a0bcfd3937b6c3f1673514b3e9492c29cc4bc6bad4c65e7968c4803c685f2c7e5b396a2bc56675137c9ed1fec7750c77238dfbe16b2acc45751853ae1672a527a6b77939dafb6f6435b7ce68199c15f42c0a57b4da578bc9e22b4e92ac9a71f3b18687abd59499491c5ef2e6c0968fdd8a2d82b0213af353455228339d668a928fd570578cd769f50eb2dfd25c6b8d24a8a8321db71086ad38b7135411add1ae31a85c68ac275da0b58099ec0f0b114141f5b4dee4b0ab234e1a46e2932f867b9278dcc9)
(br 12
(br 78
(pk 8 31 0x12c67a0bc6034986521c2a1e9491ca7acb141bfc3afa5b513e7cd91cba5596d3116d86b769a049b77d0be9c0953c6a6f5987a53b18540925f4fa4522daa94ef9855652f1b700fa5d5d90dbd24745478b296c081c44357d534be04e90f416a725c198ee39b78a69155e64202dff2cc749eb47ceeaac3025a496b3f4d6a34a5d29f88f9c51a5c3dca706e8acdd04a43025d39b752150879b2e5d36c2bf36f914696788077ccbca3b4333dfc9a3aceb6dee9d3cb2e24b3c67be2eede4c6ad629c9764e9d497769e15998ff4c36d92cc4174201cdb1a8afe08b26e9ed04d28e0493cc0d28445487295a49e8f2583e8bf31084364a4c63416da9f417b93c421ab2f4e7ba8948bc8f53973a719ebead)
(pk 9 35 0x16c7ecf75ea20f9742607f584e55f016ec52302beae8d05835868a3fc9409ba79d32e89975c96c3fda7d2ecb3c39f52d0e71462aa2de94e6dd1e4f9c6ea395807fd25b569b3c77e9cf7a4730d5342d06230a61417bc93e8e7ba779ddee46bccffa50d930d3b6ea4885d39de0a4791bdda6a241351ad65d5a4486b4a291ee9cf7ae844e1a94b66d8848f0d92edcbbc42e261add261731a4d253dcb793de771127a29246837e85c4cdbdd0381a426da29ef715d7f0bbcaeb8a32e8376803dbbed3e175de4d3d9764a4c2623f4889da9f7b86a292592ba070ff88d2426da4a29ef715d7f31bcaeb8a33c3ad3869d657ccba0761e7f6be5d8a6dd26d6d88d75f64f513abdce5846792373db5bdbe28a1953e13444a17967bdf323c35a5f842eef49eb12ba71085d0e152938c04aa4500db75f3cb6c2e53bfacce2f28cf2175b45239ece49ebafb5958527c7a855b9e63fd1c8f2db0c2e3542da6f3cbb88f040d935a69917d93c6d8b1fdce177d416dd2026e8feb352aef10f79b))
(br 264
(pk 9 30 0x1cdbc8ad37790cc96ce7335920cc4c49adf9c5295ae7928f15b253ee3e8f81f49d252a339b11fc779e235db96c0f1bbfdc9aa24767b9b6befa1613b47d799093c4b3521d268fa5b6c4788e67e921c336ff39a3edbbed285940eaa2fbe61e8aca4a7404092f1b63440566a7a138be1eb0d4b56ee9f8893fa01ff8f2bbbf4ef4650493a7865d6b3b977dcc3161775f31d57c6927a73a730ef518db1aedd0e3bbe9191c96ce4bff950fa034929f6ef77362121d26770a91a948f0d74ee70ab2f4e32e05693594fb194eb80e5d36d8d859387a925df704292f74731c095293c0747aae34e597b812abba71a764ed7d24a048e3f51db8ff490568fa3948d11d1981f25d5aa14b8a1ee96fa3721d879ec8a495b5364dc9a36f4a942f039a3ed6e9c211a25ba721b2590dd7cd1f1782435bbc4bebab469d9391b7c6b7)
(br 0
(pk 7 25 0x585403109edbe6ff17935871e9e933b8df03a3ccc76531faaea7af9812e23439f47cd3aca2875bf91efa47d74b792786edc6d86b8a31132c1294e139555723c96864ad94530e49aee66bbeb7a88fd0749714ddba2504159e4720beadb49a8ca7278624dab4c90d13efa6a830d6db29b4ace8f8aa16c504956e6dbeb597127b267f7bd7791a750ba75a7baad)
(br 180
(br 90
(pk 8 22 0x1f4cf438268a140bb40f25ca92aba726f4b36da957cf2ba1f85a550506d3453bbdf6e795d231a2a9e5c717e02d5f75eab91f2c5d457bedc062db6fbe2e91c5eb3537b40baf0a9def76182edde416db6d7d928eeba7ffd69bdd1cac05fa079aa2a0ce6952f5158103dbe674beb3da8e9114ce560df5a0bde48771a09ffb49a5651fc6dd2393125ba430ad4e4796c8720c7ea29693da15ca8e587247f1ae6cf28f8817e97f82fd49699ddee2e851a619f8be17d10add784e1a462f493bb4dee49cc0c1bca0799fac6f734ced3512317c56b)
(pk 9 31 0x5b8be6049bdc749fced2150bedb2cb03f3949f3fd59b8e9addfdee404256dd15b544db91c3485879bf2c9658bdd44a5815998e8ae9d87b6c0b04acca56da2a8bdf29914354adf55ba3c976519efe2cbfb1d865b1a3e6b7fa52c962f984e4780794dc737d49a6cf88435574e1e93cb68a5253a02e25e18564e38b7f7bacada2fe4d07369e9c366ac30db2528a82bb41adb5948f1dc2da62b2db48fe360d9ac930aadd65be1b2cd2472f0385965aa91234c771c82934a0a9fdacb38a25747cef41357d2db0c42ffb3af87d7f8884d9ef7758db3b513d97d4d6beaa5f0e3549b3cf67329c366f53555065210e04038f6ca02aab59b7b271d04d788448f662f3ca6b255bf12d9b5f656043df9c65334854b557f9fabe25e44b0dc4e3658e24c94cf517b8b7f4cf2604981d2758b0c37c3d924dec75b56b8a36c6ddd70688f1f48f9321d12772190123fac077bc53f8552c69bb654f4dbd2ba71272f6b7c375c69dce03b6a0a2d1a5b537fd2493eeb272018544483a6cf3fe89bfc803cb0a8e9fcb9cf082bc48f59a3))
(pk 7 29 0x356b53e56fced329c6829d42acf02403508375c3a6f516184975f6e2c820786cde0ab317dc72d38b4796c06f4e584d3ec368fb90df89a92c6716444f91ff1fce7494f06e1b8d33d69cb89ab8ff64b410b0fe4e9)))))))))))))
(br 252
(br 84
(br 201
(pk 9 31 0xd734b0f3f962502f982a3fdd1e8421559165511e5905117cc5b4787adf5516efc7876a94ffaef25c55c629218aefce6671590cd65279d190bfcc29ae479784e1b2c42ec67ebb189fe02529f74aea5565e7880b0a5c3de38a628662eb3cfe5ecc39d641f64e554a9bcd714c04aa27ccb48ac3616bfc2fd5299386c272a90d4a67e05e397789b4cf522c5315665f0c1a9939fbab0d94b89157e07eb8a66486370fc580feb94e7973ec2f598c9e3fef82e9ee746356329568c42eb49ab2eabf42d9e07cbde4f082afe2969631bac8ecff141ee4e2945462905df3e82f135cfa5ec9d573f9aca48ecc55e3aec7845ed7d5a31292ab7d15c77cdf6b3233f0cf9b2658c2cea6b1bb7c735543675338ac0f4bfd0bf58e7b480b5a298f156ec478cd938628c149764e479d51576eadfcdf63713f678d015740a49dd23019fdbe178b7d027fa34d7eb02f1c2f370342a9068ddacbf952e407ecce75f70ba021b36a917b2703d1566bb1585f3c33233ad1)
(br 183
(pk 8 25 0x17cd72cc1281da0532e4d5fb6b9ad27f07f6a3414076902b9a2c21478fe5e3dd54fe1db9c150774ff0bb30abae35cc9fe07fa734e7b47a01d620b7c665af940806b3ab8fee38c6b9fd56c85e7f00d6658aae1ae6963d197ebe0efc8f07db426e685d57c8b04d64679c2731bfbe766539a1b2f2c42fb32ae0f18c042fdd8a520374e38894e7479a79b7131ac455b30d3f933640977cb919f8fe3351)
(br 237
(br 177
(pk 5 17 0x23c447bd71b73e4f7d80217ac9b9e75d81ecf236fa0db4eaff)
(br 195
(pk 7 16 0x597d72333e65b4d7ba67bdc6c4645dd83fbb3ce13234f9bd9678d0b9bdee2f5f84ebb6d08f3c5850b85c58bd7637411d02e333dd475e37464fe5d69b292bf2eda06bba4bec9e8dbe6b6a6dffc1b3ad65421f2d790f0265fdcf70a1dcf877042f7e2c9dbf81ebb35fd)
(br 219
(pk 4 8 0xa4febb0d83e5f83f25eeb323)
(br 207
(pk 7 20 0x3e6467f0072f9fc7f6f0d97d571aa9792678eaa4ce4e4c8bc2d19d66bae8f48fe65c5540718552e478bd01589f302bfce51967afd577cec8bcec47763acbec6c9d5707c5e75c048d767f8a5dca853012eebb3caa7f4abec2e2c2e35b5ee6346ce29198bbb22fb3)
(br 213
(pk 7 19 0x107ac5d6ad6b30bfbbfdf52a5c1f24e2f17c330f566833b0edd4f383d599483c6b923ea935679d5f30ba4b5a0d677e14aee5c342cf3bfd188f683797139d4f3a02f9badb5062f59afc28376bbb17ea5158c763f418df9e5fa1e46da0afb67)
(pk 9 34 0xfbe626b205baa7aad52ebf8ecef291facc1e9796224ee8d8fed5bc817180f59478d4dbf50f2e05e146e5e4aec1aafeeeb8fcea07829dd25f7a0cb10b3af1aecd5b6b9c7d09c6524878583e0aa141f1bbe97406fc0fed3ce756f836b2dbd65f83c9376eac1d976785b6a0ceafb35f7d7704537e8fcef22e315b8dc2e2cfe178335f0c59757e5b5f6ce3ac6a7607eb8fc0b8ceb7568302ab550679d32fb7f8daec2e8ada2f1da0aedbe37926bc2d91e0da905ccac976faec170619f11a4761db3fd415989e6e7d16dac679dfe7503cbb06bb95165327f4183ebf24e557cc265dac02aa8ecba285f325de38aaa4d5a0b8acd93b7c0f566c9c87a32da0ac65d1e0bf645e58b7d7eda37d554aedd588f6fb5964aaba1747b8eb3419f867cd813afdf32e79cd6837da33e880970cc763fc18fe3d0b9fb53a99c147b33c93af183776da2edd5b181e830546cf1a0146d570ccf3d9599620faecfe31e6fe79265e163706fec2f2ac61fa0df6ce75f7))))))
(br 93
(pk 7 24 0x1246aa7d86ff01e048875df380eabb27404d6018fec8d6a48c162eadf5fe64fa5e5c7d2efb6d178ff8839c6beaec8d2aeaceb041fcba03af0649008345f8c5280b4a94aa406c8ed76834cacc8dbe00df8df6793d74eeb3294ad9209fb18bfdc2eb9afd062b775e5c5e752c89b6d1)
(br 207
(pk 7 24 0x1f30a4072ed70cc5523478dff9c0576c8c3c6f0a5f5ceafb399ad77645db3cd9e1625717ccbe2cccd5c991eb18bca200e908f140ebb8b934d7199c9bc7b2ab80279c62f3c2f987afe2cb5cbec4a19a021eb48c5575d9fc0117c53277cdbe785c9a80866da2f17d573f85dceb11878bb494d9b3)
(br 213
(pk 8 26 0x2fd328095566e682bdc8c3aaa49c2f3213aae0959386680acc351a6f5d3f118ff888ca477043f5dcf33c5cf38ffdc31f16c9eeea09f196445b52aa532a3e9f27f5d9c0bc272ebab37fb59e70986fb2e6852fe543f1663bec6fcf35d8df69f676dfa30b6ed21bb5dd82fbe67ce47aaebb7f0fc0e2a82c056603c1518aaf3d9630f5b5cc3f23cfe0783e49c13751bf48042eb5cba64d71680d903c3ff7450f48c5eda8683)
(pk 9 32 0xe76335e5ca8f8bdb4eacf05eb3ad8d879d43324e1e9e767948bdcd5d84e589fd668f0d9651afc7589c80899775679c332caa9625d52f997551f599651e21e1358f0df6974adc0ab292fb2a3ee26399467507e2a85290f5cd2edf7d86d9e7501eb1e340db26137963df3866fb2a3ee239feb38277346e677ccb13db7e94c3add59e724ec7c07bb99df4ea376b5d86cd7ed7a54eb830c3c0735e6f2ec93baa86680eb8b6ff7d80400f0ae6b78ed152a0faec31ea6c977041d8ff7c6bd9e953abe99dcdb6a2b1a1e2f15b8b1be832543e35eba4aa35981f5fb3d668788cbe3f2ea48dd91d5978eacadc2fc7ee037b226babb0d9e703f6bcbb9e5935e00a0db4b3be75a21491855525c7567e35008a5d5666bc04405bd66198ab74282c5f4a2d92c87c3d178add0c7ce0cd7655756ab812866aba920d4a7010c4b325d8d0defa7cd417c4539e68363ed7050dd9c927f67bcb49dc7493cda0beaeac7a2d93e6522f23b30f456e6b73)))))))
(br 72
(br 194
(pk 7 22 0x16d7c3e76eb89cec939db4ecf320e4b67259781e3b41c988aa71fbacac6b975dd1dc49e6be9e6c15dd5293dce2651584cb01678582515ebaae53baf7f08f75ac8a871ef1296863ad1d1883ddb223ef97007412e5567b891e7f235dafcf3948fd93aaef9b7d63df6ad)
(br 134
(pk 5 18 0x1742e355411b9aed4f9e784e522f318d6ea9cbb06df31b5971a75d3216e70cc7ead)
(pk 9 40 0x26461eb2a4760ada19d523b03b5f59a7f2aa4adf238fe35c75c42248dc617b1be121c0d8d2b388bd0761ac8893e64d6a71ee2f5380e5541d057435f3f2832e796d9ae331fed753d68c65e58171682fa7c2dabaa763d201df3179ef6b94a633508c5a5573c2b1e25f90172cea130cc961f05df7d4fae9e4a7c3b26fa35114fb4bb6b1cea4173cbee5b4efc18b25e94c73978f25dc575f3179fd0613be11e562f98bda4d6c36329de101e6b056d513c2cca17f994b273de34626359bd09b553fd5e0239d8cb1e7e30ca48cb156a9c87358bd7a9936c7e2358f509fcf0a3c248fecb329625dc3d073de2f35aaea763814dd0b59a2b31d8d4e5de5c453cc8664647418c542fb0d2cac7b9bca600e01f7f96f21afd582bea891940b277cd9ebd2e6b6372680659a8e01cd3812cca2f18a94e027bc8f0b9f94a75700bc6d73bac9759b2c86f991ea2cf358c4f7aecabde9669f85f9b7daa8666ba9c36b0fc6df5ebc8bc345addfcd7f9a4cc6d60d466d493090e47047fb25c4b6b977394a633e9cfb0d4cd6b8d2873a01ee86e321cd6638c8bcbaa5640128be0e47ba5dd244e1ec61aa3aea71a45f743aa5738166415aaa197230cd939ef4b3fc5)))
(br 60
(br 116
(pk 5 12 0x3bdb44aa6b0a7bbc759aca0cba7edf452ebd)
(br 100
(pk 8 26 0x47d931cdf6654d5b4d60d0a5d7eeb27fe96729b0cb617739ef1f3d9f988f3f53837c87fc70bd9aae0dc377b393531ed219498cfc3d3cacc1e65cb2870042f26997ce592c006ee00d322f5c43c993c21cb470575f05ef98cfcc6e72e1129a73597c620a75d2a0fa0d44e75d8b6be1527b4c7e7bdf4352c8f141054ea4c7d741a586387b5f0e3dacf7aae2afcc823d35dce19acd763f56dd)
(pk 9 42 0xeac86590ff551e1c2c5e1e8f6d5068c84e0aaa2f0da06fa1ea4bce9bd8f5c6d94c98ac17ed625b47683552949ac99d039229cf30566a5b550f52704529f746be52d30b2f90e831fa0209009538d0a72fa4cc9c8b3f3de967cd80610e59bca77d6d186b6bcc89a684dba4b59a1c7f9ae1b1d060b4db7cefc384e8094f94c031f884b693c60bf2e643429c6f4e653e6cf7e3a385b24ca5a9bcbeff69859de82833e7b2438064f4045e051bf301554a730d751c92357be41ddf6ea4ebb5f71c7ed3599cbc8064f7388e8cc605cc97de42251a17c12739a7f32664c2fa7ef9710c02070f25cd405666fc35eb7d799ecb78cee5d0a5f8997688548cbbee82b299248d6993df36b18c165f5d3fd8cbc2fca975bf663691f26b8f5737d0e6d0991c8d752a832b1c9b8d87f366bd92e5979f98c57bc41d6581ca7ad03d2900cb91d2dcdbc91c5)))
(br 48
(br 183
(br 270
(pk 6 21 0xd5f5f97c7a5d927847f80b885f4b1afa4505b30bfee1fd55f3b57d9eb3b25cf385e8313d76d3deab8fc3323)
(br 258
(pk 8 25 0x14e1beffaf8995d796bdee07bacbe5c5d80cb1b5e5d5717badc412bcaec5f7bfce17a7a21bde20d2cb8ed762f17cf7aaeb173617d2c35150127fcb4aae538f4ba7e4b19a886f75973de8a8c1427433a86649cf386d7e732385391cbe199d6e9626b418fd767bc5ead0be1e8dd147e75178250ce5901ab81c75ebf03837012318962831f8a7095573de19aed443d131762cd4d70a8ac35d1dfdd8c9634760685cf84c0f00512cf243edf851fed)
(pk 9 27 0xb67f81de47e8310e296ee94e5d631a39fb8ffbb644075fe88af6f5dc7791fc9817b7415e6779a91c870e93d4a80fe1cbabfcf31dda6d25782f7cf28c0a619d7f71ed368869b110b99259b9709e160a5b3b91cb919f7cb8b68bc13f5c5e7bd067f8a3b7e1d577974ecf3ba1d9654e1eedceb3f5681647411b9d4d45faefb5d793deab901468b2d467c2181ef5b480e07dd239742b7d063f3faae6b2e26d181dbbee2bcf7afd46cc9f19805d76f9b76fb383aeb165c333deab8bad74ab4352e8936e289616640abb0633f105a31b81b69bcbaf234caae3f2e3416c704052fef24150bf2e5f1577cbea7a3d5d8c4267f5ea2a845e59ace91fde1716d2c75ce35751233de3f0cd5bcd80f4ebb329d66e8af492efbbca95be5c2a990b0d23511259953247010f45f96497bc97571f98f6866e7)))
(br 201
(pk 8 24 0x374f875fe6f179b4351b2fd0c7f2f961306cff6ab329c7e0f01e6f867f9a8bf2e0f05eb1ab5def01eb3c4b27f698584cc23b5d9ef719525ba86e130e9d7dc6f9746171cc5e2f3c08fed31cf9182d6c0ba47eb25c45f6054ffa7d236b25b388d14aa199ef3ab4aae967ddb446b9ae8eaa46c9c3303d2f0108eaaa25246c9c3340694c80bc2a108e5fcb88eadef0c7d5faf597d3a99cd64da0ec3cd47e52daa27bc62eb2353aed5a8acf1abf31d8de4362f59874765b0bcb6e66b8b77efc39ec9ed4a39e67ad63af5e289e526dbdb35e2bc8530c994fc92220a7b14ec6bf2f962b21d2d86bae52cf7f2c87ac9dd59afaf9640726c4524159387a7f36f4aae3f7388e34168b9e66b8be52cf2c5f43af22f35cb766e27f1fb2755f9b2e7533dd)
(br 93
(pk 8 28 0x27c67bacfb2bf69075ff2df4dfe6977dc6db7d3e9b23256e2eb3df6c9af7de4fbd975846febc01d70eb1d8d92473d96dfed2fa6e5d1a83da5f45e3f5da28dc0137c68994a1a476f93d05e5f6ff004fa96dfed83719be99460dda69a1007b3f5cb622c6ff2e7fc1875d7802755091d117673179edf563cb2eacd5ac7b9717e5af514b7b9efcd0f46ab68f364e1a5ee8d768026b2377)
(pk 9 37 0x437bbeacc03098693c448e4db4bcb89e139c14d9539b6f28c84a2bc5e960f7154e1a6396c2a4f30dc548145a0b18a7589e13186c5e7f2c6ccd2e775dd53d05263ee90c129ce78589422a9db82ba75293da4e77909a9d9e2f2381c1565bff5ce6ebd4a60180efd59620acf1146d4ebd2393613297ce2f809773ccbae3cd8e3d92c4168667a4d1a773659d7c5793637992ed5ce233b8aea581e1a82477b06e4a3782c196664270eaae2f1b9ac936ee23dbd7611ba7cd7824bb323b3c5eaba1cfbb45db340bc4fc81a334e4e1e970041a4c87bd2fb2786accd3f7187edda41f3bdc45c5bfd0cd7679d4dbe90dbecd46eff56b89f6b6f20b7dcb7f34df64fe6cad1ff8910eac5bed034f86da66f4c8378b7b0a3eefc36e3fb92c74ade6c37e20ee93593641bb42ecf01c8e79d9957ebb0d8fdcd8661e9ef188beb34b56a3df))))
(br 36
(br 75
(pk 7 28 0x1fff514f6cf1b9ac49329bd327708495db8b3e9131e9278fe95b20b1145e351433eb9c8a8ce3e4e3be0ffc71b597087aec6d30cd5a2f7dfb8fa16da7d2b569bf5df6f26b499195e0f4219616a27bdc4965e19ab5eefb79236358f1862f23c9e6f792ee216bb2339920eed4ba555a92faf27bc448efb678d)
(br 117
(pk 6 23 0xcf0541a0e2f450df8f3219faf322b1c799e943f1790827cd916e815bc7f464f0d14a16c8377d69cb82ef98bf32521eb271f86646b36fad3ac7bece3b9c01)
(br 172
(pk 7 24 0x1aeba80aabbebf74371b4a94cf09ce2ce027fa7a3f909a4bc862afccd2ba3f92b75b463c57ae4341cf0acc5e1285f52599fb7cbbf3805996fc490cb1ef9bee4e7cedf5d6dc7a6dd4a62facec970aada7f219e17ce1e9ce4731cda433fb4a032a3f1feccde2f64e5d16d39ae0123)
(pk 9 33 0x39c5e8d48099c2540486a75eacecb0f29a3d20d15c72d94e56598524c272f2c94f19631ed27efaef27bb5dd6988e3d80787d1456b2c35e8fe4cd6c9eeb6fd148baa64c8e4f158298ef23f358b7ee2dc1a96fc6ae2a52d99c3afad392886773ed9991b47a217cdd3b5f31d4a49f179494d63f64fcdb7cb9c519ef0c65f7d23ac87a5c05e9f5dd68367aecc67ec9c333de29d620ff1e1e6bbae0e79ad18f5c8ecf5d9ef64e198fdb752a8789498c8e523f3fc514ed231a3fc01ec7f57af9a0dfe1180c9dd38e4e72da370fdac93df2e6d9299e8646008ae886dfa02e1a021eaf4a45e210f0e7e16addd31d4a92974cb4c9e36ebd52a64bb9dbe0215ebfe4ca444de059375afa8b19ad939450d325cc752a8628471ab6e42e6c87976d39c9edf4ca4842c6552c5bf2acf5d98cfd94d93866f9ca469fc8c43cba5e839b64946c45a64f0bd0c2f292c566e390c6e759507ae2ba6dbe70cf9b17a4f4c977392bbea13f91fbbec935a8f087446393ba832ccfdf3a9462bd080d950a0eeb09a9c42a7a19940be75eb271f87b14f7e9))))
(br 42
(br 194
(pk 7 31 0x23dd2782b3dbe43a258792f192cfcfe15ac593aae36d1e6b00e8cd7ec89bc4a28d5d8787bc4b9d3a0e0387a5e6bb9d42171272f1b8a898ee9ce4787af9e91736cf3b9a8abb291f90efc3b2755df323cfe63fce0bfaf94ce7448bd4ac4ae2a12cef8026b2358f3dead)
(br 178
(pk 4 12 0xd28a638895895c72c79fd64bbe64625d999)
(br 242
(pk 7 25 0x18c9ea53182564d65ceac1ad75f8ad2cd7b216756fb63df2f6ae14ebdd508ead57d20b63c9c9910f13ac0ead1b6d22f55c35452de542c9c073fc50b4541c42babd53d692ea531887af994bedf38bd93a85c55a7f4780745738a5c4664ca3)
(pk 9 32 0x2ae81edaeb2fbe7451bff3bc2e4d6534b592e639cef201b41cc82a58bd7a8aba463d592e79638d6e775601faff311ea5c70eaf5c5ebaf9ba75918b935a55ae381cd7c3c7fab9627bc99133bec6bd71c99479bf4a74e0902d2f7c57071b7747f4cd903719a72ec535d94c4255f1e92e7bd5499009c9a56cb2abdc664b38e653109f6eac924ddfe21e3d715486ff67ef807a7a5dab92c14cefae696283b45e6bbf8b20735eeaf44a65ebfaaeda2f735c4a519f9c33e275fe64cb1b8b9357a2f29c3c8af9cdf9979784b98dacaba31be528331cfe2fa2b5f2c564bbcaf587ab5c755dce69009ef38b4b5dee33929d57bb186de317ebb488f8a6be25569afc423eae8cf794aad2b548cc4b556ff1cf2f098dce87318ca6c65c3d3fe94efae17f2068fbfd1f5d559e2f3dbdcde5ce4daeefb79502024db92e39af7449df739076fbc26fa30d7ba79dcd52aa9ef5d8bd2ce7793f91c5509f586dfd211cbe21025c74c98e15278691bed492c66174bebb4f156c98abbe72e96ad1794963c333def99e1450f727))))
(br 18
(br 93
(pk 7 25 0x14e771a5c2f44ce51cf0e9beff0e8af49227539697d92dbc67b7cbfb81ad25c8fe844de7728eba0bdd42faf840dc53e10f51c83edf5c1ee8f93659bd0aae3c6201b4b88dbe38dbb31fbcba756a8433ba7b)
(br 24
(pk 7 26 0x319a4ff7d050d69c610ac791ad398f7f68978e4a4a6bdd14b8fe72eb9c7febd92e496ccd71e866219c45be925ba4ca4641dac891ea843310f571a74535e59ce9b31b88541a2a082fc686b4eeb0d281591271cb495743d37c2cff23dd17b4b19542f7dda29e4eb853c04fc7dd737d3766332a9cfe78566222f0f519fefad66b9264ae72e19959ece201)
(br 183
(br 270
(pk 6 19 0x963d25c04921bb37354f4b85e27643d17be8ed76314517c8f7f075f58733aeda6b55cf78fc3323)
(br 258
(pk 8 35 0xbbf85c0e313a863c3e139e724e79cf39b32be7808ec3fa9e9da9c928f55c6fd9130ecbd76a28a38e73a9ec94637483da2c4dfb37a2c5ef22a58f4920f6eb6b881e973b3a8bdf3962abaed452cf0af4f79fcbe357faeb58c6b2fecca3137d1e589ef45464b1574b6d8bd077122f4e478b1a55a71fdce1540eabb8a5a297cd71e975025da591e555eb49ce73198cf2eca64f52a2aae7bc3d79236f85d060a46966aa21a757d990377dce37cbff9242fc752bfc2f8f42f324f4539de48e4a17ba17ed0bb586635b89357238c55ad28abb179e10ccfe3ecc8bc9ebb51110b8b539f48e7117fe7d05daba1e9b74541d2dafab5a57a17458085dfc0bb46219eb835ce7bd934550cd45ee1a50273a29ef235d3f)
(pk 8 25 0x1324f7797fedb6dc5a282aa710fc92cfcdb0720d25e24fd9368d7b97ed7ba5d3fa0cb2877bd987e2f133c91c351892afee903dad65d4b178be3d30cbad5a677a0859ac3af7419cc91ff757abf4b6d74ee3a0bdc36d392deeda6a1a636d6945790f437ea0c9fcf23993492c5acad3bcbdc348fdf2e2ebd2791da4b3745b21954ff142e264fccab4929102ed1ac91267c876d673df7f5c7e19802f26b5a7231adc0be027917d159948f3cf1c9f472306f15ee341c61f9d7d6649d2455971c5f36d57ba5dbe1e9ef0cd93469c36f866dae7)))
(pk 9 29 0x1fc6bbfedcdb6945791f83769b7b4e11d4e3f0bba63b30ededa31cb3932ba865c010ccf673835ee279a66f4381ae3b8f92db6eff06a787f53b8e808b059bf5c16447563abe28c9674eeacfe65a4f767b0cd4e5f6308d2d8885b6e71f4acdcf658c6bb77cba1b243eb50e82a0c8767a7cd7ffcb8fd6643004331dd1a49cf250f43f359bcd4152d3eda21ffce719eeeef988a293cb802675a739c21cb678b96cd5fe6f696ddf0d3f5325d9f44c7743f91dbe5c68ba21e4fd73bb4cb9b5cbdd44c66323a8ab5c5b5e4d62f6fffa54e6fc2e6a1987a69efcc8fa773cff874c774e72ef735853fdf435473c4f751cb3e18bf0ffe8e79e5c5e4f1108ef98f8e0e851bdd57569ce733fec584f8bdb9e5afc52da566f60dbbb251aa216fb8a94c2f769858178dc9186c989))))
(br 93
(pk 8 32 0x1f53e0799c8d06523f1a1b7affecf0aa09c9ce6f3a7772e0d2bcd722ad7d82ff749bef849939bafb469632e634ffd233950bc85ddd5afb27df82fae77694b23a23fc6e5cee392bcc7f5f877df13ecc2fa2f33ddfdc221b41ab576e2820d174aa7da41a07cc99dc436226fdf0e9ac912c343a372d977f98fe9c8348a0e7fa7a855a6f25fda6c33cb445030869a64d2da96d59901d1f158ecd423d9c182faacb2f3e3967484283dbb186eb84cbaec35964e808acd5061a3f239ae2fb3e2535ad7a537c970c31edfd63e7b475344544035939b7a3be9d73e88ed43a72ff35c642b53624cf9f1f9714edcfef31542e9d5afc3dd)
(br 183
(br 270
(pk 6 32 0x14d42af70d7d006364d81282cf07b6601c583de690e45478bc67472cbf801e4adb025d3ebe71cceb321c2df7485e7f3599069150cdccf179fc4cb85fdbae6b55cf78663f23)
(br 258
(br 12
(pk 7 23 0x673af3d2c59252ddd24fb8173e34cf832e1980724a9dc7797bef90175127264bb93198eefd2e92deefb327e3ee3179ced0d4db67b6be8db6ddb574d27e36f3c47e38c77f283976f86786eb5975e752c5be5f55ce741af5762f514b4c9577f1f8667bc3dff369afdd6b3ca3)
(pk 9 25 0x29caae38b4179568c7da7325b7f99c36cf1a6b2313327dd07133c53671f48d5d6341f378145b4e32644c6b068a3533c926515eee4f26e3511bdc2f1ca888a52fafd65148f29c270d8ce34d426f7d72591fd27c2c34d38d0739ba35f5a7ba4309a63eb31cb2f519afbe108f5d7ff98df575eed65c3eade3496fa08dce41f75a0f692c0be8ebf25f5e3112e199ef232813f254d236e58d797066384d7a6b45792317aae67a28e5abe91925b6553ff1a82b587723ecf8c6db3d745eff0d3fe1da4091e9760e2ae1463f68bae38cfcb98c86630a2b724e953a8026717863dc92dd927b8a72e867b89975042a3d0b8d2eff925acd743b6a898fe8fe968c2e4f37b486a8bebfcc774d2dfb4e0ddb864b166dc930119847be7ee719e0862e7f5ce702cce8baf25572ca9c73da724fb82c4c10eb8d2e45fa173f510cc112e968c46d61245f590aebbebfc2fb9cea1d92ba771de4331f84cd77447b46b7))
(br 54
(pk 5 18 0x186f78b8d077fa95324058e5acb7c35b4bbf4b92d19d67e7bc330b)
(br 135
(pk 5 13 0x1d8bc2f2cf39fd7a17df5141aec7e6b236d)
(br 24
(pk 7 23 0x18c9eff792d925bfba0b58683ae6b33bb9de1d01fa672e26ba5936ff166785a33186b265cc932463443d245f3f87a9682c32786c352a830bf70ee3616d2442269b4e31ffd3fc2c44de2f4a9cdd6469283da237f8593c83926a22dbbe5c33)
(br 12
(pk 7 23 0x28e8bb3e362f27f3c2f4b6a5dfa9f161d06da976cc34b6438373253927dca5fa4c899b5efad78c1a8c475d5ef912c3b257a3d2545397bc815bd0444348ce683da12c0e479fe6b711c8477c6d7cdbe4e28d64bbd7af4eb6991b5ff973de19833496beb36935df)
(pk 9 29 0xb61302d9c1429c5b4e32ca788bc82c4c3ba34a86c449fee791a08c6b4e36a5c30d9deed27221f1318d3f975d9aed5042633a1e482c9fcf835113ef24711691fa297fa21ba82c4391de4342c8a260bbd0dba1e7df48f5f31ef972652a9805d7a8ff9f4d5ac057d22b0cc34bd729cce758e8ce1f0fc5bdcdbb1fd591c7c3839298c69b78396cb86613ba178e9fe859bda4cf8ce6951141ed1d6fac34b3db37bdc34e64caebda46c4b92fad505be5c92331feb48b2a7dda2fb4e05b885c8eca6823a4b7f2ce783e6797a0df4497d6197ba75174bb517a5d255d00daf937fe1da02830dafd76a27bc3d5d1302ed05efab75c331f9ad69c8c6b710cc6c37d5987a20df67c145e462c774710cfe341645a4b9254b2ab7cfe2f1dbadc8d073ef72e819c84ebb0983a1732826b2412d65037143cf91baf5e8898f7cbff81a8dac16964ebc1288e3d59c507b060b5b0d9297391f84c33ba7d2abac8c55d7419ced2586bdd45f4df1eadd7b69b60d2b69cbadb87a9e0a5e241ee88e92bbb76be5ca5d24f34d98a71787aba2605daad25efeb8663f35ad3918d6ff87)))))))
(br 201
(br 75
(pk 7 22 0xfe0a4b960b8c5e6b39df8141e4fe792dbc4bdad4fae7114bd0c8a8dbe39c157a5b3b90cf6b24f1145f26bc92e7533dbe953abefdcd70531efb3d2468d7961990f1fa28ed766b6d510d35fdcb28df66e4b67)
(pk 9 29 0x5903c4cfd6a35df933454a727f9c88a0673da7d4611fd5dcf219332cc615be05118a7d371ac92e31b7c424f203e4b9d59e6737d766e3598d1b6be12c911ec6f24ead28d7998a347d0d39cc85c2887f67dba9537cdc0a732496ea67f70d5ac5a5b0e9dd14db40cde961b09b4c97271a7c0a86cf348893d756627c9b24cef897aea2f2ff3b9b9722a335c938c330bf945568d3c9dd8d2afa673afbe183b594b5fbac1f5d2302ed31b92e43515d81e5eb786631f0bf61cf193d745f9e4cca8dbccff833750861544ea957daef1d662cfb56a5a0e05cb25dd8fd7b01115133d2db7f71d5a371da56605491b835dda4deff2e3c8dda636d23fa20e5dff75ce3fdfc939ce1ff5dccf85c57a2c83f7dee0b0a7f889f474f84d65bba5992430dbba70e855c5f435d59f58642d21d7d7dd0d5fbe9751f19738ef91b508b39fe63badf7d9751c3576a27c2466fa7e79ae4f750d4b8d64bfd76221643cf843317ab5f6f2466f25))
(pk 9 26 0x5a71ec928bdba08fff49b043a404c929d7c05170710cf79e4a99ef683745d494fa32430b55d38b42737bea4a1a52d429ba3bc1c449b098b5af85af64f2d86a97fc7cfc9a50247a9e8060ef8e12868be1352b0f41af788dbaeaab0fb334a48d516eb8e5d0abdc66dd04dbc9028b0d71678d74acd8c92de6ddcef22f4381518672efdbf03f687a5c010eafc9bc06ebe9bfd865b0a936bf396911513793e0cc5c6f4b7f71cd1f838bf324d88b89332a2c22cf824fb7a55764d866d24ca18b3556b888a0acde473244cf258f465280e523f2c4a7236917de7ec1a92d633c3a6aa1756371335b25863ab4f062ead1e3ab05db8375d4445a4038663f71cdba9c19c81124dee3bab70e4cfb635e0f83ae6b33bc8c5b9c47ab4961bd686e64fbbd71c5d2a41d735f8888f2ea46164f23d42673cb9c35ff60a826bd3f7b205c65feddf)))))))))))
(br 84
(br 264
(br 42
(pk 7 28 0x349e58b277106cabae1e9cd4f5b4ef0ca0390b5f4d6e0d6abaff383d7cea4195afc11323d6f3b1fe5ce81ecc9786fe74ef795dc3cd27e2ad5c58b9c9955dc5f3c9c347d55879754ebbce04b925ee33167e72ce929b300d456047a82e2f25df62fbab17acc3355d18ba1a8c8bc32b4aae3)
(br 30
(pk 8 30 0x51896203812a1b0204a55cc6096e85b3c2147a9e80e6bfcd549e7cf48bc478b36eaab02b24f7ce1a7e5c17821551f84af2f9cbb575161e01dd5812b9d4f4bab4622aef963c9a06852c47e836dd4576f99af155aaa7adad20d59997d8072f1d5988ab57fd58eac8f55de112a2c341781925943cead2a221a5c36a2bb41b7d4f5f3bc9623f55d5aafb568c515254096575570d0a90df360727711646bbfee85a64291ee25ffb8aa47afce76d1a822ab58552fa205c65d5a61fbe176321a8be709d058183140dd80a5d62636f9fb3288f31808952e2f10be9626ac038d7cd048f3905bba279ff9c8ee34d7165da3eaddb8e4d2e03b329e128117ac7aae11f2c9c80b9c9e1325ec9f82fbabe2fb495223c55692e9273beecc14dd2e17f9aaec63f17acc5f144aad18a3)
(br 212
(pk 8 26 0xa42c7732da0cd573a9f8a78895757f4178105c13585c212493c07406caca342127fd0cc2ea41998ab75c131d5b3cbb6d117651521b21d91ffb887660685359cf8c2aa886d87976186ab4623f29ba71c264f5d37a8aed576d1facdf6f9d5a19b026070f5885daec3c1e8d29598c4335693e28091e81efc3a080e215d756c6957dacc332817cef9aae6a1b5d8fc5f144a524c98a3)
(br 182
(pk 5 23 0x4977953d04a29ba809bd8171756f9d763f55c3619bec5eb363568be31)
(br 164
(pk 6 22 0xba75426eaeb9beea9ea959387aabf3a4f35d674966645a05d9155b7f7210a5d5b56218b468b2eafc8fc1ffda26b97966ebf197)
(pk 9 30 0x181791786510b5f0242a1fa90f5d59760acdf32a8582c5ec0acdfe502cca1ea0d287e55f714d770dbfc277d4984d05244480dd02e657428d7e6a51fb02340f5995ee048beb31782573be69e0f4ba68fa4be677a08d5501c67dd5241bf14d10ab685552823b0caa50d1aede7439dbad5ed9dcef279bdac058d556d3c250249a7a03be6b2acf5f36949097492aa1e9f098ffcef9a9ea659e2141018faaa5fae1cf0216b375e5fa0deeabaccb11f9750566990189a26580e32e202d4846b3dae724f990b06a03f3b2760527a10dd26577eacc7e007808be6b67bea954f5938fd8155c12bab73873d91faccbaaa83528b11bce94f593aae07a0d9f444c8dcca157c08be2d7cef981e5d55520d0b6782be732b3152e86e32edf188204557b9f676c30d9ac991a8351598fc160bfae405579d0a6cf92ae7e832034a6b8ab5f056643f265f3c04696458a9952e06b9d33b41b8f0fdb9ce8be3590bec62ad35cbc61f65ce6ac59757570cc2fb33e9f87ff392b8c2ec707480f42cc8d7a476a2490b115fb1f5952b292b742cadb8ed29bab8879e69b3415d8c480b5cbc80e4e19b1f1))))))
(br 165
(pk 8 31 0x2ca78eb4f4604b6e6ac8f6a0a13dd65500c0923fe979bcb247e96f84d24478296d640afa7d5569c31560c037cdcd0502e0403c51fecb5d711ee4ebb31bcfc70ea4d273909f7db1aed2d6088f46f3741cb573533d6bf5e6a52d99df5c74041718c09fd077e557cd15640baeeb5299d3237772e2eb1ac97264fcba5e6bc05f3b8e17d99dea5790cf89cdf6631014f9913dfe2ae5ca5f38ac56eebd939180e1e9553201d3c6e7fefbab6ac091e24d74bc11fe93347dfc8f6f97109de315dab46fae19a49dd14e6fb1a178299d4a4f03780972af92ea0ebb7c63c331cfd9d4e7ee7f9e56dfafb398ac0f5983ddf8dc8797528246bb3ad1)
(br 183
(pk 9 40 0x18c2c58e0c55b217f1b499fad057996dfec3265736d02e4d0f4fab75e2f596062dd52b5f05cc9fe0f42a1880dd09deefe01da43d52a65ce1ae33c2ebd6495831324bdc5e7216764a82a2fd30c5e3f9fed2e0b3faec5d8bf9c8f605b55bbe01ca250ccc63b10c2ab43d39ddf0cc7eabb6aede5145128d0077f60518265558c03378575b7c0f7ce09564b381692e1304e761d50a55f4104a452d7581e6adab25c76ad46052f3ce3108f3fd545d55498adf6d22e302e651a84ad2452f2c9d8556a2f13604b91247bac1e5f02aeb4bad8c24e92e937fc510f3c2f041edf97ec7f41ab160447898c48a5e3619811e074162553d040c53c243726b886b7d81595f977ce312c5b45e46199f8aac0dd97e230b5fbdcabe76e2808fcf08bd15f5d6abb687afeeac00ec0c530c5521c5479e78817dd6607915d79d83e01d3273b57dc9ab3b27d2a9f8b2077f1a8fc15818320cd7553ddd68f5928159b02710f6cd11faff3621b5c8a071a5c2e7568c3358f51)
(br 201
(br 159
(pk 2 1 0xfbf7)
(br 177
(pk 5 22 0xfaeacb17cd93954bb5c276fbcaebdc7349bb0f5985cec138abb0be781e4675)
(br 153
(pk 6 21 0x2d7436eafe9dc7560f4bffe23d271f6cbdd8f919d8c35281f9d01f1e95479fa07404bc0f9abfc75c73eafc45d6d26eb311e331f07e2877e52e3f83ceabb)
(pk 9 26 0x23cec6a36c60dbb836de7d2f112ec3496f82f6813352ef2926e59079337e750abf9566c08fd65cd03fea4bc9f46c2f2cdd09de58cea07dfb7df6eb0a13d64b81bba5e926d1619ab5e5577da95d829b23f3efd3f94b53bdb5feb61b1d5d29bcbb8df33ae2976f9f60a2c038a6021ecc8fa5c0f357f9d57e0a59527ddabb150360792704d7429dc93e4eb8a6f6f974c8dc2f0dce1b4bd8103a8462a51fbedbe6f0cd762f86d668a8c37791afeb9188cd6658c80bf857ef98e498129370feeacaa7e5c2c03fd8d2ae052f8bcfe3b0253f64e1985f1646fb04dc605b335f8ebbe203dc561eb8d7bc85231f974c93c1f1efe8e4fefb8c036f614b83ef28ed9edf1a0516198c78766e0dfd9d7dc6042a02b31b9fdee2f17c1f236794b7c8a7e59678adc6c06f3cbf59d40f2eb191df811b2bf7585178ec8c0f0f0a9404070cda58787c2fee37fa29dabb731ae0b4b8d0ada7507cfe1707acc6e0d3f069d837141ab23f59bcf12ce92ff1bec3f6f0cc1d81e8b64587e5e069717866bfeb03514ba65185ccf2ff743))))
(br 237
(br 177
(pk 5 20 0x6340574a42f5555c2913bf59b03f4b98f270b83cc706df5db3c8db4eaff)
(br 195
(pk 8 28 0x5e7de52ca2e78b09c360bbb40cf26baec1f03c59117e35be2f40cb6f2fb69e217439642d768ad27711179b99f040d33c59ddec345f2dd9279dcce2252eb17a284d069967b49b8ce87739be3bc5598fd3e3bc1b5d76164f267efdc7b49c633ed067224941f981eeb2e6fba7bbad74ebc682078ed031b64f1681ee26740da5048c6c4493aedf5d8e845d44fbb985c49ebf1d522135d278add15e46bd046b3cb643baf08f457597235d84dec467f09889bbec77d2754f6de75b69ff18b215b576f994afe4b536ffe0d8edb5eeb4fba8fa9a06c507aa43e5af21e1dc11ed8fdd7e177b85164edfc0f5dfd)
(br 159
(pk 7 22 0xbf0ade81bacb9fc629f7d3eed3ea9110ccb2ba5c3d6d7acefc8d031af005b5148f795d781e1a3b950ee5c47dd1bdd5b88690f0cf3c9920e02e3f617c954506ebdd3f9e71af6f97fd60e9d8adc7f833ef5e00918d8448c1506cf18f56933f63f63f7)
(br 153
(pk 7 21 0x115d7591bfb8c12ea43607fca1d1af7d3bb4bca1b2e3ddd4906c117b50d2d5be465c6e92bf0b3b2ff69e737d760c3700877d788eec3120dbed5d61b6d0793e4fff11be8bd662fb6a2bdcde178c3b75)
(br 207
(pk 7 21 0xdb3cb974b933f2b1afc33604de16b30ba30a2fcb89c8a92b26feb7f8dc3f9194b3c26df692e02b784d4643a31e1a52fb16daf77fc181b3eacde5c2f1427188a4bccf2fa8566c087cea1ddabe94f768abe1f569bd06c6168241eb00462fb0d83c1a8ab2b303d7e524600b7ceaad0cdfe43df67671d3258b5c1f69bb)
(pk 9 25 0x1af0d81e935f83eda6f633ba0c467bfbae520ddf81e29f25fe321eda30dde0c7711ec7f53ecf2da0c1f721ff19075dbee88f1dd32f6461475b0283157e463fac9f815487e1f1183c76a54cc96f973abfc2cbc88899ffeb1bac0f07cea35ebb41afcdc2ccecbaee920a52f2df2e199f48c89d46eff7df100f7b35fd73ab3dfe279b8a565fdbe3682a325cc77edf7fc19158d068c3d83d77451ed4b7c14bb8bfc44c7801ea5e50f506fe131d5a3056f9756b1cc85d8e498d3209c88ddbeff49f22c7ec686bc19f677beda8aff7d2fcbd8ceb09ac8bc7e73bca3b0edd5bec6bf3cfb2cdf948edb42f06147f678d57f81ef6cef7ceb36941bb160d9e435758df6eb230a0f98de505fa1d8b9baecf38772f0675f70286bfcea0f8341e156194b89aa0dee1b23791ee1f67858f161b06fe01))))))
(pk 9 35 0x3f93311fb292ec2f9333792348705bbc3a9f0a96c4403a906f97561b265d4179ec305f13537847fc1639e02b32ab88501ecf05297beb823aecf3935797dc1843d76734a8b7bbcbec1646084f05ac7cc9327683264fcebf02f9dc75993e0bae6b9070127acfdc83220b6bb0d3e1b7bbecd4df076e218160d2ba41b8d7db4835af32ff59f366d794d105f80b2771c1edbe14ee342df40f04acf37c2cde7f3205ccc53ee96af84e1dd10bea04cf461de04039e4c4aee4f55cd5f4039fccb8ebae211ff994091ec0a905c1acc0c7851db93475e63c4a6eb46540a9e8252661d8db57d7eaa588f9815a46cbea7a50207863fcad5f418080b4a03e04c0b6bd87957dfc551ff6bcc0c05670667d10d554551b6fb8812b6bfe6a75cb97445ba808c507ceb89742842ee432ec12e8d2ea3c2fee1fcb8b2c5f356be70cd44227fbb1408d425712c5f30cd48ff0ce02a7ac9c129f6763a9fa0dc72b5f7eef221c533e8cc88f2e97b30f62c6e6dcbbdd861b1add1f9cacd064812837df00e1602f217eccd314baa5938fdce1f93346ab9afb2da2f))))))
(br 72
(br 264
(pk 8 26 0x59e9faf72aa4a9336a592d575c09488a799155628091357025f99b53e80f10256b39cc6349fb25c3abd2b35a3ef70d1127ef82f05e12e32e33ac82bc3c617437cdc4336d066e796596937012f785da86f043dd5c6c901af0e971967a5ee5c349edf0bb9df619b8a3c39d64f6ff21cd61a7fed79392797004fb248b0d27ef82f16179639d37fbede48e4f3efdcd2870de085c6a1b082ae186b64d63ee33ab49e191d256746758cacc0c18c7ab863b3a7e2224c53e1eb9cecf23d0115b2755cd6831fe92ca639a7155b6f98ce8d2ee9ee986e241cb2580c7568f3de0086622f98bcdb296f4b1e523139d18340f0a9ed0586e2ff599274dd388bcd689211f8eebe610d930fb31670f1a73526d9e3f39f9d79112aa5e1aa2a7a502c9c55ab974b4c91c5)
(br 276
(br 42
(pk 7 27 0x1575e98f023591c0e31a1f0f6900e7eb25cc6b12c78acc0da73de5991bca280ef74fbeaec9949be8a75652317156b48bd2cf7940eb95b32f9a4cb9740e58948c76da9e86b4b7ca052c03bfbe6ab9a72700e873afdaf2fb2eb6f1c011ce972b187971799d53d281696fbe63f4b3fb690e1afb7955d63d327bd543fbdc0ed233)
(br 172
(pk 5 14 0x27dbe8f53d7938eaa1144bf9af64e395966ebe6ab9731a30660145)
(br 116
(pk 6 23 0x1140454f74bbe9aaecea3703e0477430cca04b37ae387566e2df31beb0c87a55b5762d42313dfae7d829951)
(br 76
(pk 5 17 0x3f679d59e66af1ec33ec8bfbab3da0b5dfe6f5159b0f)
(br 165
(pk 6 27 0x187f501675813fba7c6e3acdee3541c51f9760888c723bcbdefc6b6447e25d52a50bd3c3fa233cc98f4cc60a34605a8bcb1e99236f6f97)
(br 219
(pk 2 1 0x6bb599)
(br 201
(pk 8 28 0xe758ccf05160df223a229fab26ba2dd2ae5e02566559ac81d5753d28164e46a510b9cb80a17aebce1be8ab8c76633f59ac970765e54da56598a1fc53e303b272817155d66162b1786695ebcf797518342df557457397e46df3afb9b68c9eacf399c2e0545178c5b4a40e17e2291af98667bd0c6d2abdd7ea5d70d0b117d4c81732bad938171aae071fb0239b3db476c6b12e502461fd3d0ed810d98f32b3c622f2812c54f453bc26385e02abaec7e8afe1a7199ef756179817565026db88663164e7bdf32c40f5d8fd572ff19b7e9b68a670f00259d6d03aae9900edb3ddd6fa081513c27ba197b3c7ef994094b93b8907df2e36d4803bab66553d28104a7bd0155ca5938fc42e2c6b1e6b885ce634619becf39fcce8f)
(pk 8 30 0x8e29dd594971f98e58fdf7f33a3abc9dc759aca3166517be671cfe8f0a77f19b19016da29ef37f0f0e3acbae0191c62128bca5878fdf353d3de19b27233c2f375570d48c23c8e7876bcb1665604fe83aaef3745e63c3c7f17b9cfb44bab1e3f162f9b32a9eb891ea477996f973c9654e311fb328bcdb0a7291fa4af8723d74baca6d9f56a7a1296628667bd87836aee3bab2ce4f2610699476f70b1c9cefa6a1a8a3fba1da1bcb7d324663cf319782971016f9742eb9628a31178667bd575d8fc8cac0d0ced97eac3549705635f0e5dcca3b5d9ef64e173f188bcc7145d6f82974567aec7e2f63550ba32ce1e38ece919b67bc62bb154bd1eab866eac0e0ef8cba1cf293266526a8243a8beed))))))))
(br 116
(pk 7 21 0xde954b7d8f6302f7ae49829aa0c9127aefe2269b252f50c870d6cec86b865dc6a72c8ba76bf5e6f6cf7392e679d1594e377d3930e4d4f4a0593a08fd5705c921d33143facdab58736bb417be5cdf63679cd1)
(br 212
(pk 8 31 0x467ee31b8eac4d7eaaf996263cca6b81a7c77545f62926eaef48722a182add55d2c26a51784a5623d3d6d2290db5e1012c55229347e96c8db33ae71b79394b326d37a31d5acd3c551a6656331d2f7cb8938ca5f7c46afe3e6aa2f4b404f797566f5424f09b3286901785f66bee7711f866312964eda46996f9fd63c538738d717366f35935a0937da521e582869b5aca53f78f594bafb142f52739ae638a4f52a0e6b23e6d64bab4d73106bf8b297990384b52e30b6f9adee2add35ec972eb9d42311f97565c5be3123ac7bed5bc7)
(br 165
(pk 7 25 0x6197ec7f40a82ee4523740abf39f75298e88ee8c2f33da690f3ba9eaf367434f14fe6de352ff80301daf94812213bd4f5017397563c47a67bcc98cd76a34ba47f982f470bfc9af139db23193d016a527b528291a6545bdbe5ce6ad)
(br 164
(pk 7 30 0xbaf67bb4c45f78ddfe83250ef74cf890eaeed9107bb064cc744a55d1623887e841b2a24f09aca3fc3dd5351b8753ec7aefa784128842ea9fd59e1eb6be3f03af54ac9d577953de74bd2c98c0eaa560b6f58144a32950e2acc8697509fc01)
(br 134
(pk 6 18 0x41aacb74eee528b69b1856828e449ab3d445e9329e6447e2f2225af2d4567fcbbf338a4c6e45be5cdf73802ad)
(br 194
(pk 7 22 0x923e958db8961a3912922c77439e3c877238c48ac88d75c9bc31869a539267e9290488473cc03f36051f97aaf74834f2ed92ea0d4a2f0cae711f7cb80fa8880b0f8996b2592b2950eb965ce07d3dc48c8764ef9aaedf58f005f6ad)
(br 196
(pk 9 28 0x12cd33efdcdfbe698d15a0737af4aa012c845a6c3679ed42720741db5fee71fec616b9d86312abad426f6d5eefa9c6192cf35a074963716d37efacd36cf0a84623f15ac78235ab35c445aa7982fa162658fcb1d7414ee7404aa7bcdb3c30759a1aad23b18378eb83ef9c65d747e00803f97dae8672df088c352d99445f301c69c7e83ac9cf94c1af20346c73f94b357560d2165317973c80467ccb5c371a1537a0d6b9b0a70fe3508c40c7e0216eaf7e65af06406ce9bfcd49e37736c09bc44eefb417d0b18a84e74398db659e74117f8d37bebee4c07e643b1a1de78bcd7bb0afa118b6958fcdf6363aef4e7d811b6c0ef2933a7fb8c6d8aa2f5c4075ecd3c8d0ee23ae1579230d838ce2f67a9cd735e5bed92e7925869721df5ce790096789ae827b3793dfe99ada5)
(pk 8 26 0x132b3c25294bf496c32ae33cfb858549e79ba2e93cb1ef381018c38927a93a743816aa9399039e58e26718d00e8c5dc0b9c5364b802ad0964693a6472ab0f7fbecc62c0920ef7868c4333ce040ebd31cc9ca0412b0f55bbc2f99245cf64fd7df18cbf118cdb122f18e4ee9188d2ab110e4adf2ae95332e18205be562ea947ef70d23c32af81718ec0e0175e0e441a9adfe608c9bab0715beb6b7f5dee1af9b5f4955c7e46991a774ee70bdf343842ba24ee9cc1dc44532f9bc91aaec9ec970055aa7))))))))))
(br 264
(br 60
(br 182
(pk 5 26 0x5db4de038fc5e16008667bca43d189b6bd3ab23df3450bb9c5f4b7d93d42f1ead)
(br 165
(pk 6 26 0x8ed5245eb221fee6f2fe4cbf938647be62133dc6e68deee82818aae4ce52632d80f7bfa6191cfc55837b8d46dd2ed12e19802ad0bc5)
(br 258
(pk 8 27 0x12cf9ce38d41e76e8bd2c2fe353d2ed5c8f0f471f9d4d94f5663209ca9ce81cc0ed25565a5a6771871216b683251770d2be41ab314bae72e23da402052eda6d22e82720085b6da710b8a4ac6ba9531b7daa0e485c138876654d75adc6197614907b147ec08d3ab4330050e319493c34c335e5423d4ec084ce59e80bfdceab8fc35e6e975686644b985e28ffbfda59830064c2d92cbb8cde21e2c5e0f8176af565ef865d8331afc4c4d8d01bf71ca9662896d565f874190ed3390b690d92595eb9cb9a77d44acf2ba23d745e3179e204abfce2afb6cf094080e19b4ab514f794b887bcd9012906ca45f2e29c6aae1e8bc2ed76d9617bd7131967487a6bcb0d0cd5a9b7364b3f99)
(br 183
(pk 7 27 0x495d2e9dd571a093fa62dfd27ac859bc472f2ce92edebdf0cba7624b57d7b9cc2cceb32a36bf0cfc72bf83157c4c435d1a2f5a4aa1a738ce7b41d90b1a5b9cc66347c52edf51)
(pk 9 31 0x2c98c6075d064bb3726868fc8fc3c89ab913012247a2aa036447bc214f652a09e89964a8f3418684d604c380963c3d55fe704c93f9fe774bf08f2f71e1c49127e83318d1f7193ce48f99513989bf9ed0135555fe6c2f0d4fa1cb866ad450e3d92c949330daec5e8a2643a0b0d7563cb20a89178dd7683ae1772da25afd058c8ea69c9dc26e6d149e43a64bb525c1c93c8040b0e384a47dd45b26bfb8fc6bdd7cf011b6f09ee3d21d0459d71a5c3335fdf1c38042f448bcd83d6fcb3de865d5909b0f00d1421d2d32786b1b9b73802ebdd431d82a2566c3d8d4e784f9d40963c61f13011f9254787aa7a1afab925f9897650e592a898d72d84d61dd418fc364c95225f3132a9dc741d72af9ced058c72605b375a682f70d7547b4392ace3537419cc930dce92b879a704de3896be4790e29ec963c93e389bf33204a1a29ecb1b9cc6fa47c51b4e7934561f365c01daf1863b679cdb42a156581e21598d719c98febdd9e6185894ca02538a7ebc4ce347967642fecb742d05ee80b02474b28123c4721528314954a043d7d55c5f145529c692d86ba1bcd917e624d48bd9e724f79739706a59f80207)))))
(br 48
(br 182
(pk 5 21 0x1c4db475e86e359a61c04bbd57e1cc3e6de3c2ee72c7888028a7bc330f55aa1)
(pk 9 34 0x1877545320d0947ec9cba925b27bc91c7e11e246975ce01e670f203577b88405927737bfc8e4f0b7d51028932882aae18a7e865d702b1b9d4d303063f7b86dd2e91db81626f5c6f4e1540e01f0f53d7ce1aa57369936f3e4daf5afd91754ebcd8678593a024f528691c3d4c81edaa2abaccaaf22f36c565fc1ca8a714ff4551eba7635141a0b2710a9ea654ada3f55f497099db868c5e4075998e1526dcde1fbe1762c5f1fa886a7dcde1ef79675a2185bba1aa53486b9c0d73a18d6c970b955d58b1da2eb1c4be7498fd812339386beae6741a88ac86df3de3025d33836b5baaa32b3592e2aaca1cd76993319a7039c40edc30bc1e80edaabe17430ff881157eaf3206aba07550bd9a32c0a081fda675107ab349978e6cbc58dcf7ebaae4423b5c1af1eb699d54867386becd64bbaf3de6befca9d5ad1544317dd5bc8ccd23f59806587bafdfab5286a9d2dcd8b15d1e94a89760259ca97488a7b25dbe7bc33e2101b29f14c04f0eb8bdf39ec566b7e1d9956609bb2cf29358bf0f37aa901a21ef5fc7803e04deb3517380334f75cd98c84347ec9c00fe8f4b3326bd293de41ee934d5cb9ef4b50c5))
(br 36
(pk 9 26 0x93b4da2f16154370fba7bc4a97f71a4bbe761e950f4f7866f980286a24998db48fc3c5604a8622009e13def98661ecb2c7842378b369da90ef6d2bb5ee6d32da2f0ccdb8cda52978857566c65a76d2b0ce24bf008bf2ed9b4e16c661a1c3b992276a54a41bf714d10cc0107a1b7cc330bd9cb2597a1833dd0d86e6b241bbd292ebfdf3bebe6372f14e04ba737bfca49bb230df3dd29d66c0a02f72b14e797930b83575a5aaec62bd517b8bce6d7ae6d5d69517ccf7b8e4e2020dc614c48b39c04d97cc53be6c3c5fc415aa8bd8d063f795939eeb272edf1335eb461aa84ca075f11f013c2b32c445f30f412be764e1a7e2f2935915455157dad278d6421e3847eccbff263cf30e4a832d86dd2e1bc569321d257ce6135929f23f7c3f0dd550cdf6ad31de4e77153d6d7a854a83188fc35b5bec9d63cd7d938ae676e2aa88b5017cc56b2c0bf0f7404a1ba72cebec6a53dcd7cdbba8f0d2c86cc8ffba729f44a89cef9a9532e9daf9082fd753dd27bf92e7bd93a5c522a9e963d3209434625023f71293c2c9c5f3de588661e93273a9df350ab52dcda3)
(br 42
(pk 8 36 0x632197db476a6a0cc75954aaaf9acd45810caf2319b7751dee631a6934e23f4e7cd57e26bb9d6447b021ede8b6c352239f9734884d1fe2dac3df6f22f2955d938fe64010cc2a906550f5f32da386a94da4415ebe2fba699903df9a085e44de8735f5d73bc948d3ae0f5f30d7964f13c4b3b25c01155afbf2cfb16c6bcd684759b19ad65e459bba4b96644f7962a22f1894b88661e9a77ce707f26b44c127f6e86843d390e2b1aa3c55a2699914d92ef29634ea156c5157dc9a962f9623f00444f08253de19be652310f55a739d5a3)
(br 164
(pk 7 24 0x20b6db71ee565b11393dbfd1924f7449e4c6d847dd2bfa44d13ea891b023f6b11fa709242db631a605aede24f4f64b849eebdd21a88fd04f7a5e90e6bd2a949ad6776f873e9780ee9c86b3ae36e6545afaaef2c9d2c8d63d5aa1)
(br 30
(pk 8 32 0x35aaf8c714da7cdb27b0255792c5570bef2370cc3b2295195162446bf67e65dbe054bb9cf78aba4cbcb3484da3f2453d2e8f0a72ed39392d66f736c9e6d1a6973bedbe313697a481c03b485b4c9e9309e1a0cb62d6e342ae26bf9392fe61547f8c5f9935ac97059a7112f5cef9d25be3abd1f1cff62a8bac798cc0cb7929598bed7c7e310d6fb47df6f876e1c45528104af9ca714ed78d45262fc32556ca4e3c734d925e4e631c7d7e30111da4d3986c6c74185faa9584d7b9872549f918141d5dce6be5b6d869a4b29ceabe7e5dd3dd11ed7ad3caae966da3)
(br 172
(pk 8 31 0xb0af0c34141d4ae3411b6e4f6176a0b109e4c5b93557343412b8e07598abf3b0f24eae52fc38fcd2e77cc6bc55b263c09a7272f74126eac42b374c771d8159866ad2e97a675d0769c41d759a1d44bfda108f41f3bcb10d98e7854f54a3ab4dacb0f5db2b5f49155b6993c2b2a508bab74e1a0940e06aafe3257c8aa038ef02176ca9974e0958103be678435654a6d2fac78d549f32c4a49b17bcaae1a995973981c9cc3b32e3f36fbea267891f62c02176256682d37341f1d9329707ed707de57917b19bcc9b67c3a6d490a1bb9136ba92225646bf5c5e58acc36ebe5576009338da964a5cd3c25020943d59ae964175d9cea592c9487aeae0cbb46322c56532d235ead61ef988ed2f9ac84f12527bdc9a00b270cc7e1d581cb1e2fbe7beb3431b6e247a3)
(pk 9 26 0x2137a097ed6e83d9932680e52be7e9cd1f4f2394ae234f98ef64a75f178006d77ebd109df0cc31a0d9906af45826c3f706a1cbb267b987751c09437a7c6619c51c6bbd404351871baa52a91c375de536cd73b1b9a81e2b230d532c1ca8c7b72aeb203294cbc91b9cbb7d5a55f5d39b7cf7aa9aedb31a3b89188f2af9df6711e8667159526b804df738c73135d8c3358f249bdf3a02e2a2b331eb40ccdbd771231facc69df6adf985d6200950153dd2e466befdea3c710b16671edbdfb3cce3b0b4aa0d4d7be3ba04a872eb8a3cd71a35d4d4196d2a47bdd445e521b75ce38e3e9c2f22318d0a91f326dec970cd5a1ee17253fb74c9547eb335eb493dc9de49bdf35d324d8070f07dc62fba2116cecc33f21cbb654a834c9731884496fdf178b1cf04354ae32af88be683339ca48dd2673da495ef1f0aae4d9d5a65f38665963fa34edf06257c3ae5d1ec9f88cf2e37418fdb68e9))))))))
(br 60
(br 258
(br 182
(pk 2 1 0x1763)
(br 66
(pk 7 19 0x1bc36df37e0cbb19a97ef717f7da4a516ca88022f4300e33007dfa7aab81af9cb8bc62c3c53d5c330f44c55d4fb4c3d5717a59648e07478a43d4b17c8fbd31b8e2faae8aa2faf73f7365e82c932c476f4a8932ddde526596d1a0b8a6b2efb2ca4e955)
(br 165
(pk 6 21 0x12fd01dfab09bdd64e3b19d6476a927221e15ede1c9bad816d7b6723ffa5f4135d647ee70bec6727b01ca4125e1d879ec102f9c07f26383ba631a0ddf2e19802ad45)
(pk 9 30 0x38e3a81c598097df06aab687a5397b5705f973e23dd71697ce8a694790e165556500ea70d2af994ca70daff3a7381247a0c36e88ec705b4b1b8b6fc714ef088207502024e9dc7699862d57e71f3bfc6e878125403f3bb403a547a4ad3d11e2aa9a83039e153d7ce1bd673a14da7b282470d07c2741a322de7b1a9e8dd3285b5529c73d94d80740564a71791e1a26055d41a0936eb25b5921ee14d5040efa1b14beb86be198d6c34618ab2d34133c5bef2250e154f0d8c6e779dc8745416b24bb7c01928daf36e1957cbc38ab8d06b216b4f74b8038597538c6da5ef4ba55569f81af5e34fbc7bdc3d07c27592fed85e29b700823ff9bd05a49e5d92d367bc83e72376f9ce01c6a5514b92d9e0ab22f1641fba188633033b2a7b810aacf17868fcb85e0d7edabb51132b09e30cbeff15acae39c9a8ed7a8379ba2eb5da4b419c9de48e71a2af869f836297036cef853976d5e9c9d506e9dc779c080326047e04da01eea4a15ca86aaa29c5250d92738070d43c6b25de3c2f69c96a4870f79b))))
(br 183
(pk 8 37 0x11c23871ed693d7baaa53b024f59ab3c320e0e06b240fae4f7955df56c039f9ae2ae21a8a13cb65ff1e4b4338cc87dc68f3ea581d5741868fc2535c35f38409c77c0deb6046b47afc4cf9c823935416797dfe16c08fca759a2be84c0e4f019665e7840fa0ccfc6df4aa2e9016ecb746eff418bc0e7842e81cbff3976cdd398e4b4302043e21c50dd77955c7a0f55729df5bef7bd0bc1f419f4aa5387a08141bf349fbc7a65be1a6f39a57685ec6df2784c5dfba5ce0b3398f693de435ee05156fb8ace9e849dd4b09b3dfe992f76e0193f5d4f47eabbc9ce7dd364774b6fa32e0435d35f268fdd781c26daeb27812838854f4c70a86a2976ccf0b4b88bc2ae37b86a2a3cdf73af564b88abd5923cba3144a7bc330f79b)
(br 182
(pk 5 21 0x1d653d3483c32d9132a990b0d00fbe605bee7592ef9a29ef290cc621eab401)
(br 66
(pk 8 21 0x1cd7357d968a454dc482bbe6d3e6fb12342ff1377d0b3c25255679c84c102d24f6fa3c3dbde485b3df6c8b30129c2c3d2ca79af2634edf23dc67c79808a7b26d1baf915c4fcbb9b0b966ffba8beb5f0d3dc04aabd396785a18bdc48a5547aae05c28df932e025dfcebd2598aaf6423e02bd716971c66590d710cd5a47f362a8364df4176802172247aa4967ec6b1e0d06fd6b)
(pk 9 35 0x6dc730dbd9aa09cecb7db2e27cc4ca29fe760549a91eb324807b2592d3b8db5b5519d9e47be6bd1e9cee9026e8c7c92b537a0af403c1bfee92a2cc761908d41f2f30cd4c75351c26541357d03be717812e273a9e474386e1b05ff9bcd59ea223fd710b62d88f97c9967fd24de0a4abe9ab49bc5e7879d67dd1ad3d891a8ff0de5a39776e4a8b08fe927847d7425894138f07b42d8159e96be1ca4e6eb39d6647be68086cdf66e82aff3a6f7ce502aad247e1e1c7bc2a7a16a388e8708406825d4fd7c3505eb2d46b7e52c0e1afdaa4db75963efbca5814189d54d072fd6c96aa9c5beabcae6bdeea063dc13bb4cef338dcdb96cef1abda093fe9768b5847dbbe9f5371444c568f9ce7852d87a9eac936195f38f7af8d054b36b1e10a7239fe5f8603fe82b59a48e7f74da92bafaa699ea3cb39d7fb89f6e9cb3ccf0116cd247404baa75eacdc75131f0dee77a49934268f0c3bb571fb4c3c3e97383fba73b69bc03491ef49de4cd26b7dbcc75dd36fd6799e4a391ab5c182724ee2b37594e47bcaf77d49b4a8a0e54ff8a44a4912a71b8c73b2c090d5e812d3d7ce4fa6523ce48993be5c01)))))
(br 48
(br 276
(br 112
(pk 8 26 0x4a81ec9af29cd0403b56d34b58bcf097f995f39d7a24079ad97b9052a1b7e44ed1a8d6fde57bb59fe5f8798780e53062c97c1b554b41b8e785994c77cefe7d4056214ffe3be26d3ecb693e9d99ec54198ebccdb8d1545e31abadc4d6f76651adfb9a0de05f396216962f2b2fdd610cfe5fc31d8ada52c0386b52d273bf21858ab2f0f0be83be131c471a29837ce2ac505f11e8fa9712bcc2a83711d0b5baa85fb2e3bc83566298dce3f35d620d8bdf3b8958476b27156ae4614930ac6fb23616c6ab829ad93918747ece0a554a7b28315b3287a7f64eab80e3f0a45ef9c3681eba29ae43c3c56c9d5701c7e630b86a2479e5c01)
(pk 9 32 0x5e2c8d0711d155c0a462a6d934111fd118aadf55d25a6b2b38996056d1dbac7e528af9d45074b35e4d65c4df46343681f5d65a67764e6f0aa88d51bdc5ed65c047fcd6abbe75175e3775aa918ad25663cb02342f460731c500f64ba85c4f7866ade6c01cda344f462f248576e01ec9711b6cf7802abab5ce6dd22965a7c593dfe4049724bb32a280e6dab48fae492bdf64173a0e412125e79829eceb885f64736de55ac9d5715fe3c177562fbc8e3d661b09de3d05192f1871ec64f2978f350beb8bcb30659827398e4857c98028b864b6b85514db56866abebe20f2c426da2ab53633dbd2c376984e1b399ce5cea6aff0553cd3f2932cc161225ae35e4cd2641c7b41696f79acd306df617167dcbdf3de77f71643ddf353a8d3962a14556a0b89ae3355cf7f3629d2a59d74b34eae1e86617739653cf788befebf9b71d5b9cbd6ba5bce1e6901ca4d4a7790813ccf9a79b5698630e5aceb9a5ce67c13c9dfdcbb1834ec6e6cb9efe21d5a5ef96dfe6f3b9d66f19cb9cc5e2d8cbfdafe63462c93c3d79692e4714b3441121768ed451453d663212ee207aca31569ef004448f587b6cb508d43))
(br 165
(pk 7 29 0x933fffd26d4425b0bfdb24c1e0cb814194dd1a84d1941a296c7ebfc66377977c9a4f64f3bdbceed331ac9bd190a054649bebc8bded96cef233b9eda7043bbdfb8d4db71413bc8c8769c91eef6d311237b6ce13fecc973a85cddbe175f85fea657675a21758c8e5f6f91aaed4ef79494556866fb398d)
(br 183
(br 177
(pk 0 0 0x0)
(br 270
(pk 6 21 0x296c9b8590d64ff0b7d7f34b9cfa772c9e218aaccb297c40384703aab3c5eb33f807b2a7a4fba5913d72cc56d569ef0cd5723)
(br 258
(pk 8 23 0xfe071d92729c9e02e31793c5bd735f6e473c96c34430d4731bb9cf2cd7225c4f1989b6ddef10eb479df1675dfc9fa171cf7b1f13dc831f971331bcb6f147bf485e0d1decfbead0ffafc49f1319c84b3142e8c1dc67dc192e098f0c82d4fbf7920d4bab95514b13f9ced2ccaf9c69c763481c861a7f31ce7962f55c553f203810078aebc260788962433f8fc5eccaa72798639e0c35812794e8ad27f1e9f7dcb80346bbba0fc87dfa4c1f4940cce8221e348cde73111bed)
(br 54
(pk 6 21 0x4b2fc2555d0159ba3ba353d1b8ced792152efb9ef7a699934ef88a075994e4daf42a7f6fa947a25b193de6efd0d2e06e3da497bc33)
(pk 9 30 0x5b3198f85bfc75e7edd03279a96ee8b657b4cff225d0b82218d09bc6bbee2d8dec777e88e30dfe1327b3ce3c1acd14a7d723ba3f5ec98f29b993ff7c7dc6934ced1f3b3dff75bf64b8a511cebbb995140e8af2223b31cb33b4d575525cc82c4c8bf57a5ea5a0258a331ef812b3284c76f2468a785be354f403d90bc7e47b4bab5c436e5871e15c6ad7117af437ebb0df6f24fdf31dd2ed9978746da3f457f9f0040102e6c9be70bba619366abcdf54a1b8cf0a9e876bd463523993eed31b6ef973af5e1fcb85d2d0deeebc99456e008af236d370ce6d893c32c9dece3b21e59729c8c31b3971633acc50ccba17572c85ae908cef793fc4166e404c69556b8eb8d0dd8e098fde493e09ad702521b88fc2ad201dfdeeb320364a75ee18bb06264fbc261d3d1dc2d046fb4d75b233198ebcf7c7cfc60e6f98ef2342af5a9ebe86acba78a5c1af78d64f8f0a51e86ae8bc5f455eb4a6b72307afb66081163fab319a65aa84d64b8abb4e27e52869b611f5ff560813c2a14ca0eda8a12d75eeb25d76da8ae4dd7551a71f964b32f4869d1ab40e3fbde3f8cf9b)))))
(br 201
(pk 9 25 0x5f713f2c5f1faf45e8a3b5d9d59e7bdfce28c796fc0f67828b176cf16f2899a42d3e759b82ed05ffe81a286cd48c850ffda37029ac927f7ce73fd84c7a65cd3abcb3de63463fba8173f0c051a68e6d5bc61b09c47e40f31b792b64e71e16dd24fa78897fa7d9265b38098503ca4b807c996daad1afb5d7ab5b72c48dbed433157df4d6ae4b6725fd88e551468b2bf451b6afaa684c139d81ff28767e2afa90fd03da4518eff0d6428553505c307803c5058383d01d25577939c68613d90f40d57d2a8a58ad8c207490b590289aaf98e5407d0f2230c649e7d057fdf82a1b259d81e6f7975640c17692cfcb314d7f7c3cab80f05c33fe7973a99ee80470fba5c34fe370f47fbf6d56eb91802198140beead6650be377c8b57116e8286b6f5964447ebb235eab4010cfe9eecee61b75c09c28d1f8742c1f1b9773cd7952e4a83cdf4a9d803baeee6505bde4fde91ab47f75c049981d66f28d43e3117918fc3d5e83564be6701f59df6318ac5994d77be58a5038c30bdfb22f04e3d5e9e129c96f7e9058cc01c346e5dd64714cf171b85fba18fa17e34bbf399b5be443a8a17370b83d76cf3a91d1)
(br 161
(pk 4 8 0x6bafcce35952fe3222d2a2df)
(br 93
(pk 9 28 0x20ac9a9d5f6ff2ccf98658462f258cd4f6777f8d18e7c2e8c4c6116c6b3cee49d73afb88fe83b0834ca7f6a471b683e79d57b63e67178ec67f70072da4375cb6754d6a2541d767a9f63ed21d79238849b6dc342a355b7713f64d27607baefab3af32afc7e6196e581ff4404fb2f5c761e8ff89a6ae2c566470d60564424db1f0a8db557cec9de5c5571ff365ee80d9a84d8c5e3f5faae1e964b1967faa967aeea64ba8cb86b9abfcb635e818747f759e5c6e2cddfac34cbdcba8dfc821b96608373fbe6ac33ab758c47772449f70a74186dd40c8e3f178edbebf5ea64dff72e19c77ae52bdfa1746e61a9dec30ea0d66d27567bff7ce6dd3dbe927199c22bb466bb3c8cd783d8dd329d57b512badf69923771fe84c60dd77d2cdd0cd8637c54956cf91f0691a595b888126423cb7b9a4cf14fd2d9dd812a837fe27afc0f6a2af9d8a7e6ebaaf74ba34739f8dfbe5c1c718dd3297463899e65ae733bc366a6f2392a8f8923445a4de460111c45a5817fb18025d593093df600e7baf3ad1)
(pk 8 30 0x14cf0535c37d05fcea2f74136eb64fbb9b70524d5167afa8245fe1fd8545ee9e2d8a816ff07087cbe24bd7c9b0d02c9167786cd55a4b1a1561b3d9e81b260905a7eea2ff1d5961be492b649fb3cc1c161a83a782252575d7673a4f461018b59a0e5b3ee0987a0a78e6fbf725455c7327a250815ce1578f528d11db892159e6a3abc37151d241da46f7dcb350591790a8d46f048344c74fa6f7c069bcb683efab75c7efb5993ceef2717dd3cd817b73dd0e28c3dbc1025893c838ffb71b19e494e61e61fb731d48a72a855a9866ba4150b5b1ee09ed855d658be70ca9529e3742e3dee746abd9)))))))
(br 36
(br 172
(pk 8 30 0xabf38eaa6695656523df330b8e2f37accbb2737c9366e386cdefb8c85eb3ba9287fe3b7f182b0d0bee884a539cb6950dc65df9901b23fcc8358edf2f2615a306ed30f7f2c42fb36047e1386b3286af6d25c3d54a7a12901992cf270d9fede03e540a3d0ec2761e0958159bc2df597ccb85025ef987ac08250d593c26f6fac785d74848d5afb8937c466c969eea4cf7aeda8d3a4a2aa338c24f6bc866bd97f975986692baf1a763952eb784337fe7b2ca634e6f6343b68d7126ff055375c377564de431a729726b021bcc976f9775f599ef89175193ce7515a7c99bfc86169969b02bb59ca9278c63cf9da9ef3e63324dbcc725e6df6465f2ccfe0145)
(br 212
(pk 9 33 0x24f5ae1aeac6d7c97d71d66132d876fa55494cb14e735ef4a495bf0ec1eff27d9c4cbb417f6bc76da3f2b9318e4f6e04a69c52bde25eebe5dc9d4a3ee4e1b3230efdd6338f42cf0bdd328623a3327df2fce77ba6514c68d459e377f88fe868a74531e4ef731e1eb3d7cb1f25017e4e6a1382c499f1a4c8ce7117b93c991adf15e928710740581025bfaeca63f0d2794b48d38a7e26aa7ac3cc752b8eb323b25c18d5581161ea4c2713e291c048d01a3d2a96cd581d7ba239f85689511facc35a5ce10d934ef98c569adc42bd178894be6a7ab21ec948c1793971d57b96c7e1b590843d606e89f321a5d6ac9cba4afb236358f0d2472fb29918fd64bb8edf31df3a95f619f1e6cb369008c9c6bb53ec53d84d81051b6b66bb9ca47e63094dbe4f75be995923318d31aefb87ece5c24db4bc267b517b86eba65f3884331af64e46c6b1e127f5647ea56f9764e46993d84dbc6a6e736b02dd5869acdee6d07237f35dcd88acdf69fad)
(br 164
(pk 8 29 0x24d657a6fbab30249ec0e1e27fe90cde925e187d9ba52c0b5f75c04f087a1dcdafb374f77d8c9ee3d75964de09688d602592b1ed0c8774ff38b247f9deec374e42465126b05351090f32a942188f94ec3ee985cd884b6a275ff90e8937b4da7185646b22c173231e1e432359791a23a7a5c2ca890d25ba1b878fcf0940bad9943d53d2358f64e19889be1d8fac8590ed7cf09ad4f45ff33de7f)
(br 76
(pk 5 16 0x124dc87053a963df39a9ec453e4dbfcdea2e2b3)
(pk 9 38 0x3eac853b8eca65b2020df1d676581d71ff071e80dbfc841efcebd665605662f63d71c78d3be1012a0367e641eca6bc1987e6ccb6bcd4d75eeb4f9934c34705678d6f6e399fa45bb224d65ac938f06c6448d5aca76e7261f955202a27f7417c8e1d4f85f23ff96cdb595af8ddd3b8e3592c7aef2a51fa9e9573cc19faeea564a0ffea1c75ff5d6bd5e678412a0259c1a94ebc6cca07a040c05e6e9e1098fefd4f4ac49e227bfcc81e8f6c60bfae219341c3aaa5b1facdd1590ee9d4a6105fafc5254c93cc77964fcd9fe921abe94b02f6cde7bba5b499302edc9371c8417e1ea2094def9a02d68321d8d4f47ea54cb9dbe5c0c30be5e7f29535f4bf1ee1e784b4f662b606e8bb8784a165541290ee3acf0ff9cb30671f32a95d6a7a5c4259f9ba72cc3d74e4398ea504aa3c75d32fb7964e19b1ac780acfeeac82be695292ee6df60d5fb26da3ee73edf38042b2f161fd2a2def35c618848e5b256eeb9072f3fbc8a7c65c7f992eb6cf7fb8f9c7b6365f61eca64939c169387e337fc9d791214a54e2efce992ee302f9496b012e2ca63f2975b9b2c532dbbcd92ec9cd7199ef1a2021cdfc7f99597e714f660d58aca543d73658f7ccba3)))))
(br 276
(br 42
(pk 8 34 0x3a77171ca56fbe77cd570f0ef8f43f97d98eac7ce963da7ad7cdb5ea6b7594c710b8e3f55c5e563e7dfb25c3f2a8ad05266b025f3590cd577d0f749668c756e2e3b19ef55fc85511c3d7cdf3eb9fd64c0a78845e0df25cf38c93ab80d0ad3499acb9ac912c1297d23f3deb3232f863bfd69ee67e37cd32a16956bcc5027c1d1ee9cb335a65182c84632fb7de469ee1a23e38a6bbebcd92e0bd27d9bdfec3de6b40e1ae8a589ace731d7c394bab1fde1347d408aa12a886b7fa4d9e502aa8f7ce35dd78442aaaf46dac5eea27390f0f4b55c1efcd811f914d3acb897017c3cdb3a8697cc77562b7269b5eb212a9eebbe6691e9ef30fe3af4f8542aa2acb3f9cec0aaee9dc55a3f58f64ef219dd)
(br 30
(pk 9 35 0x7d0d0bf12784fbc42c559663b2814d78e9311ee65149fce29cbc63e4e3bb9cd72b2331858efa3f211e2c42f26b1b718d6dda5ee0745592eb34911221fa6b2d72e222bc4daccc9a6de7b86a784f0dd734f189eb663720d2200cf82fb7418adc72d8885dcd140139c5e2c97f6716b86c97f02d175c0946bdc27cf8e76ba5b492eb77cee0bff15468ead1d935df08176b18def206b5c0e0b6db2737977116247cb0ba33c94e5e7dbde1775b3fde24d2dba598eb32356804fb0fe64820935921a6cbef7e8a18653db875eddf5ac2691d3e1d024396b8b8cd252ebd04e5ec3da0a1f645e6b29f0b69572997d27ac0b47d158d2f5c5bd21571c424dc98c3f6e825b6d801d576bdb403e656be47697d6044247be72b3198cf63f63f110729404becca3f605f37ce96e27cec77f36eeb398bd2da5f3e4e0d7149f91a9ecdb95bdcb6728629a17f0f5cc7156571ca47e2ce28cbba7569a5afbc962833daf33f86a0bfce5ce00a4dd)
(br 18
(br 24
(pk 7 20 0xdaa7b12926d6b29e8d11d7a8f38fa5141a36dff5cda561e88f7ccfee2e391bcaaf7421d2f1efac972029246ccab341d743d039657435b51246038fc01430b87a8a502c0acd7410dd7ce038bd8f5d572358f20296db80e34ee9d57237dbcb9c4633)
(br 219
(pk 5 15 0x1c747dd9cbfca444de078fd7a529ce2dc77f51693e796b3)
(br 165
(pk 7 29 0xdef6d6680955eedfc3410d2ee9699dc0b24461a92f2c533e32e63373d9cc7f1749117cda4a043d605156682fabab1e597fbe717badab1b02809542f5277b49dda66d1beeb8a945ed24ffa5dbe604a60cdb853a8fe6e59714d85f926759bdce67bd7)
(br 201
(pk 7 23 0x28b23847f5f6a2bdd64fe7146f25cce7bc62e54e4362b3537b0f23bede55ad2dbbe176b82aed5769456d11feda73ec9856efa67ddce23c8e882c6a6f24538ef8df61988a85c42ff959483b9c7575a7958f36d5cd78a923446d2937bc630d62b1e1868d3b89c60e41ec9f56cb866467bba7cdbe479e555994a05570865f1e8fef098ee91a2cb)
(pk 9 28 0x1a8fe9874e67b01db74f9cb4bab37bfdc44449f90ac7729dff5cb9affd0b511b7378b49834173e61d37f96caadb88bec39f12f76e2c7e4060e27eb807794d87ff9e5b4d951df1fc7b3221965963ff123e4a0d136df06f12b3901e482f643317ab4994349917cdb977f7908e5f5f35c3d9617cd3967e9ef0d7b2fefb6915f26a2c9a0dc61718cf6fec08cf7f739ef18bab17aae96b28beb345495188ed2fb058bcde773db493c4f4d80e4749bdf5c5b6b8d38fd513edc51823be372b739c67923fe343842961094fc45e479e41e6cb0f757a732039aa4c82deff6b88807231620e5d1e3fedcf9f48a7fb25b5df3b8e73b48340ec3c8c6614efe6a038dc4fff49b6e27cfacc46b77c7f4989f2590dd5ef807217d807ca63f59d910cd391a29ce7bde59349f1ff6ef72391eb2b5f450d13d37251df1a4aa3e1dc6a35c4ced21625318f266994161545f7685917d7a1a5cb2a9da55ae29614ec3c5e5d653c2178f542ad4b3fc520fc71f5ff0752c09ef5c7e1991bcdd)))))
(br 112
(pk 8 28 0x4f0a91c762d6a0acf1796c932dfd55327ac96d033b9bd2a820adbc1f0cca714c39f003dba08b05ebe7d048432cfa6a03e905a4f887127bcb255a768fb56be33ede485f2f875ec9a0df3b0f23b8e29f5f00ed63597893be1d87c9e8d6c7329d952d14937d35fb3a4194d6930f78bd892d48bfe1e859fe5667678bd0c29abd157c2eddc5aceb9671931360903ec3739872a3fdad446b2714d7c71e8a73bce8f8e4159e16a2bf4b83388cfaf8d06a35e78c3bb57d6787e6ad6724b9217efc92a3aca36b7e258a0c34d39251865f930d2d8ab242f8f423e4cfe925e418b093c32d82bdcce5f496b605c5b65c01)
(br 189
(pk 8 22 0x4923fae16f74a8bde4e2520b05ebbcef9e5f61bf71ac1012ebcb0594a5d982cfec8d26f93d66d364df164cb3dbc43fb8d654165fafb5e7be9985a49b41c97efbe69211dc549305fe4c8b34a1dce7337dee56e10964a459e45bcbec99dba0f65a49bdf1aefb41a56cfb964ea37820376ec30a925841a5da77c42e70ce34adc7ce405365ca47ec9c3323e59cc6bdd59afb40afcbab46c63ce1b3a8ce5f9b9d59e8aff2385f5cd4c6ee345297e2d26fb18bc14e77d8b3ecc6342d366f8371ed0ba31be2f970becdc745971267d13eccf1a378b2326d45a56696294bf201)
(br 77
(pk 8 30 0x173e82c2e65035d86d9e6a82f296c5abbe0b27a48d25e045bfafb45b23db27ebb580d4bb3bee7126cbecb22c87494d6ff7d3269b92db7717bc713b604a47ebd71d1efed269c65fa4bfc9e17b40ba5ccb8ef9c8add26fb2da0c38f652569bfd42fedf59569dafa29b693d723cfa88f237df6796cdb359a9bdf5feab9ca891df61664d454b4605b69705ffcda14f61646bb1bdf817ca7d8bda514173c96ea7d6d0d6b0dcb3f4eaf2b3c15a5b4d6e60dcbb6b9a63faf28e676bb9534d130f4b6789)
(br 70
(pk 7 18 0x1a646829663acd45879ce3eed113b469e447e2d7d93cb24b9cff0bdf35d8dac35e31acbcccb125887a58f7cd1835e3462dbe1a82f9a545fb4449e69c37f8ebd90bd8f489f6d7b91d2f5da557232b0bdbea258be710bc91c1cb81a46895941dae5c2fc3c1b24f781cfbad11c5)
(br 56
(pk 7 17 0x2f1877c6346a2417657cccf8a58f460db4e0d2b24d92e10c1c6d318ecd66a354564c68a8cb8663f990166ab3c6d72fa55a1b4c65f1f9e117963df36bc4ac979606c906b1973de596de59934470714eb292479ef59867ae630d6d8c7ae199ef23c2af718aec5ed68aad7f1d3cb2676e01)
(br 49
(pk 8 20 0x35d242df4e6f715b8e51834675a74b9f27f29eb8ddfc6bc6f464ca7d06b3ad073a617befff6c1cefc973a2b4d935f6b19aec663da7b7fe17921cfb414e62b514a8351963cea338585dce97beff992546e92013dc232e1bb9f7df42ed3c4834e7c6e726fdf7fbef0b6339c6bdfcff7d225ce6717ed08e169258f2e8c991b8050e7db49246847417f379d49ed2cfd73ff885d9c1a01517d932497e36bbbf85e1a0b7dc6950d963dee6d17d2a784372de4dbbf1269b7d246eff462664d92e08e5d94c5fae5600be10d24677c692b23491cee6fdab4fae5c7c344d70b8d58f1f51fb85d9c016b)
(br 35
(pk 8 27 0x23d644fb1edd070abfacaf25c69cf76b64e0d46a2347e6439c6b0d7ac0a85fc8c2aeac99964bf9d879e4b9ef07b24cb6c552c91f49d75124b59271b4ef92446569656e35927af6d7a542bdaa59cf688f3dc346ea263920d77116931cb318b2c86ebbe9700a92b213aef5d5a071a74b236343839c6c94199d86cf41c6df5ce74937c69706e31277d3fee63fa3b859337dda17496b7f4ca0d2c9afb47746a23fb68d3ff7cb93e6f393592d235c952cfd239f1b82973e10de49ce198bd69c584f9d7b711da63465c475a8a1be902c9c3890173e1afe038559e8361ec341da5ae01)
(br 21
(pk 8 25 0x14a96293bf1238cf24d6fe7d6d8bd07595a44636c090abfa85f649ad3dc17173edba48fc937641cdb0a491c78591becf08bf2d46642bdeed64b2791c7f93ae59c3da77c1b8c6bfd1b9cdcd1adc82ed0bb37338d3bb0cc73e3f9d59ef7d7513906910bff9240239feda46bb5f64c1a248d0bcd51ac9738e5df32a9ef23c337da877d63c0b6dc8e631aa57dbff155c2f87a0e61f5a1a60affdf1a16e706c56905e2c1b378bdc4d64eb81b8d927f7d8d3aaed23ee48b7c211f1fd31d1047cabaedf514abadcd1bed0b8f0ef9afb5c733a2cb89)
(br 93
(pk 6 26 0x13e1ad5eecf00e9edf2e7539eb4c73b91875e49e473ce13b3dcd356d179ecb66e0b8d56ff93edf2272416f3dd07fb6931d111fd)
(br 75
(pk 7 21 0x36faf2d14f782f8b7d42ad0042e367cd647a4842fa1ac6ad41c0103bdc1ac6f77398cfe69d441b719b613b8c4aca497c9c36e34571492e8c4ab4efb18fe46c677117f8d1a62277499f6be189ec7f40d7d63691b9716390167f18dccfb4528b5934e17a26f86b5834f60199)
(br 57
(pk 7 21 0x346de48685badd66fe23825d7a0eb2b481ad7d1f08f807921746cfb2fbc2d7bfc188cadc2f6649ebc1ad4957569df05cd5ffbee71bb182ffef70bfd59b3c5e8b3e757f33baf39d44739be5d2d14d5f518c68cadc5e1dfcde24156250683ae4ae3227c99f68fee2d2010af7f99cea376b)
(br 201
(pk 7 18 0x56834b85d26c8d6a6fe7bfe64374cb9c37757f2c87f3e8c02d2cbbfbdc3356ebb2689f6af26f7fed1a9f6213935997c225ccb38f74bb22b452395510364b3f1896d77f8697238fe9e675115bedc55ab3fa176b06e2d2c1ad7058bb6edaf2ad99690bcbdf25e30ce8dad444b49df26518ac14ea8a67e3f709e16d27c297aeb31a764e46f3f4af)
(br 237
(pk 7 18 0x75658b2686c964ee38fc5e5c012498f5a59c3dc5576906c54b19c563724834951659973259d70fc36ebcb5ebf71eef7c264bcb6a07f3f33fe13fae2cd504ff678d39dee3759a2b269aeff833fdaed6fafe3028f186e72eb4f9bc8da5452c2cb13982ed)
(br 63
(pk 9 24 0x4911b2685cadf5a52cebc598e892563d3e2b5a5c77cdf2cbaf7f2cfbb49dc145b88a984409dc42c3920d371af756379271b598f69a7ea8cc82c81db77e6716a9243b86b7c5ec6fe4bebda4922c168f2ef7d7119c499493785efb0f55c7fdb8ad14756d6d365f5458db5cc13ac8dc2d2a35e96172b4f86b63d37db49ddfe160b1af0da5b0cb1921589cc3fb32a237ecb18ac2f3ed235fd7beb84926519248c6b0fdf45697db2dae72204771ffdcd71aff7d35c587f9f34e3fe4e177946490d6bb9c0a6bd25afbe47329f3ceff1fb4a2d96d7b02b358f3af6d7ca8dcd7836331a4beb5a88d7b6f0e01c5a7376782dd5fd66c3da40dd77b918d72b7f1dbe60d8a2f2e0de8e65f4eece08f7d2e6576374939d05f493b4a2ca8abf06c62cb5cd46927ddf5ac7d2bda0691b6974b2cb6b5c8f457f2cb9df091f118d63473da9f39d2cadc4ad90b230ea37a5a3df2c9b9ce7c28ad2db32a206ef85dfdac2e6bc7f2335926923c61ce64add51f)
(pk 7 17 0x8f1b61a5c474971d66594b49e8b9667bc59f657683ef82e93bebb351b3201299b28379569934425d8d73967e9adfc27c295ed06e3511fc297f2eca67c21fcbb9c5eaba856517d6683a5a2a3))))))))))))))))))
(br 42
(br 112
(pk 8 36 0x485a5ebef9305c123893148e820f53cfedb02a0d34b14192ab62791fa3e16bfcc759cb10b18b67b33b3d062dbf9b6bccf08adc7194df59e2f2fa29e13fe19afb1d9e9036f0df456eb2fa9a228ac6d1f7ceaa108f4b30384a08f6de5303dd243f30dd755c8a69c7e3489b4741d065b11b30f42f52f9af5c7e224aad938e4e109b78110729d76be58be64f025c764eb31fac855572cf4b9de4b84bca72e490b6cc7763cd6d1f553c21abd598bcfeb23debeab77ce5c0950a0ea7a2c912db050f45e5f82aedcd09bdce6836b71c44eaaab37cf0fd73dec9c6de0400f2c2aab727eb87a5b68f868c57ae39ce8a63bca854f4a593b02f9be10baf5939ef7cf8aae3f0cd63c0174ead)
(br 105
(pk 7 17 0x96158115a55d5ef85e6f43b49ad263dc19bef7388db213376eb7bbec477c2f166e49bdf180af77b0deed8416e41bab4d7bee2f1e9290e9f6bc10d78c1eb1f13956e1863ece2f966f36bc585de40f3791c4a4c17d31b5d8dee42e6e823a3bb1b5)
(br 189
(pk 7 26 0x792ab493c0946bc2a7fd70bf7ef21589d811ea29d647c663c3cd75204a7e4bb364e3e77e44eba2aa808468f5175cdf3f22aa82b8104f93a3c1ecb63dd7793cb185ef8c38164e75d9f5e2da551436092ceee725457ee6913c6d92e7f9cd11f30f4ba338ead79232aacc9e01)
(br 70
(pk 7 18 0xee172c341a3d599668d64b91dc4b9bdf64f110cc3d7cc342cd39bf0725b9cc715a55a690f47e36c47df7950cb108662cdb68c41cb812f247328a79ad03fc6f222b258a64ba5b7df30cf892def318d7f)
(br 219
(pk 3 6 0x3a77bb8a7c45664f)
(br 201
(pk 7 23 0x2fed61eb2aaec9cfe3f60416420dc6b311fa45e4c82f5d5759f13ed94505a30682af51587e4b9be6985cf99c56bd1f9ac9e839dc8cc715f7ee01eb4137f91718667bd5775ead691b9d688079fc5e599b78cdf6a71770fdce31edd235465cf9d133cb)
(br 93
(pk 6 18 0xbcb11f7ce4de150bc10bd11dfdc308dfa13fae5c88c64f2edf3b91ea2ebdee839589e5796629b788c65d1ab499fb0bb681e771115e9)
(br 237
(pk 8 27 0x1338d2cb123dc4177ac9c9e4718ef5ce611bb49eca587a32b2f98aa46b1eb30f4b964c735acc3d3de19b0f464c2968a7769d7092b4efa6585c4ee719f34c6835bfae4ffd1cc8c59f08d61bb5fc476f9c71ad384fda4619ccaae37d185a3247968aad691c9a765453e6f6d0b61c311ffe38cf9171b68adc6bd862331fd7b9cd44ea2b76b0893efbd3379ddf7becc86bd71af11230d7d9b9c7fcd71687)
(br 255
(pk 7 20 0x891beda49eb300f0434db456f91e454711f164ec3da40ac38c1ae2c9c8f997cc2b231e8feb1e07abf9f23c5fb582ed2959be7ae27b5cb6ff15489dd146bc7eb369b25c199c58de48ed25c5eac974881511afff1b9bef72ca3379dc7e71ff7d61bef9931b9c2c2ef840bb4da56e87)
(br 75
(pk 6 19 0x476f7defbdb679cfbfd2a717b3ecdc2e278d417d7f95e1635ed21fec91c6bda4a433d717874656e637385df087fb41afa17d711cc86617a2f77d9ae5e736b)
(pk 9 31 0x1186d2b11e8f18bd0711719f8f37ae74b71155624fd99ef9388ec252c3df30f43586ed292c5f330be761e97aed22ab5ec970b235a8edd72ead4b25a3630d7ae56e35eb1e7b872f2226f69dfb26bcaacd8c1aff2b02eeadefbe8c9f178b1a6cf117f93e57be30e313fdb27c58de4a096aa1a46c9d8788eafb5ef98757bf6446b1e5c6e93411793c203769dd5958c26bc8efb692cd292d4ab1fbee3a2acc838c308df7fdc2e0cd71c75eed79ad0761e612c7ac8c3aec9df32e8ad2add7cc7d7aea10a866954556b0e7ce759963dd7ed78d79bec2d259e227ecc134b1b7dac2a8b9af7fdc2c1a6fd9599188eae7bc336923d155bafe2d51a46f65ccb23cd97db4a4a7337beb0a55fe2b0b4f93e590ba7beda48e4c914a93e4795ef857f4e3fe4f8b2c7ed7826b2615988ed7af22046b1a7646a586e5637b1cf85622d3ae2796584f791fd0e443d9d9fbefb7d3b8dd2a2bf70bbc39e4473b83d37d558cde78587accd6cf17ebb49711fb94a2667c8c8f6950b027877c9fc6592f9573de1eb1d15d58ce2c8f85df09aec66346994b39ed7f)))))))))))
(br 30
(br 165
(pk 8 33 0x611b4839b77514bbc456c9ce73ec05665ed3414199cbae4d2f73f9f974e7ad321f8d5934d1518dc5d2f52057bef9749165631688b02bdc341a9a63b8e638a3f79ba7f90976c88ebbc4bb0445d76be22137955c8b811f948d2eb9cdb326d373ff7ca6beb92e714692d4d3f63fcf620f75799eda65eedf0ceb8a46e9cbab5324da4b788deee60ee0b8ca774e4078919760be622b2157eebe6d7c87a0812f5a02a7af9c9b5971d70bfdcb98daeba340d7be38a5d4515e2f7ce1a739cdf6fa7eb32664be117fb48de42fc6078adf6733ad1)
(br 183
(br 270
(pk 6 29 0xc3ba8237038123b41a2a9eaf45e5c2efe1323c8e5b27accb2bde3aedaad3deab8fd248ce7)
(br 258
(pk 9 30 0x3e714f5f38be132eebc870166539d24964bc32fc55fb5d64db41cb774b880e367bf56cca9634624b7b85aea2b1bf87f2ee75d9b70d926fbc2070fe3fe335c1380ac9feeaf4b907738c5408ad57ce591fe7d76585d27099d524e6aba2aec2f7accb01094965e75ea7ab2177fc080a863b33c3e314917976aebb4509a9c037181c477b9b62f8a80886e3ae5cb1604f0a9e8b724620d7f0d3fce8f259817f7bd443a753a28fe0723cba3154b129c8f31ad9fc1f0d4175888175f68bf23dd4b74e8388943589532da63a9e8204b13c2e3be77117f8d4ee4d6049fb27f49233de7e069762523b8b4af54f4622f1f91e2bc17b4f094e502c0ae85c864051e0393ca725efb02dbae17462373ab42f1524f7aae35b82a8691e7df5ee9635ca71faae6bc56beaae200f8f934abde807d27fba4fbc209e07166a1afaf7990694ee71771e0403a32e79df26649ef64d)
(pk 9 33 0x3e73acda7946d28b8caa37a339c8f8607b68ec15811fafcdb41d7987e8a43605ee1608139cbed28338bf96d267ceb1ba6dda42c34f74f2bbc455a7a9f05ef8a886bb643af5f3692705dfe1ba736de718dd265df72d8853222541c8d65be0707779c67f2f919e16654aaae3b39c45148e34ba8811f5d40aca65bed25cfe63e38baabe4c74f417ce38d656faae631a5c010949f784d2e74500e7e01d1cb0861d6abc55536ce5c72d98f75b45e73b7c449e3df186a02a7adf470d3e9712eb3233fbe747800f1861a2825552c409715ee32db5f590befee3dd1dc84ba44f091518bc2ae772c540aaf9279f4eb5f828122fb8e96c0bc98e7fba8e332eddd3a0b4cb61ae7025d20fcbc55f24e61f9233985da25e655923daf82049e1ad2f26d7847e47325dbec9a1c7691eb296631a73a4c6be5e80c8ee3bcb47c69c5f8617e0e1a01d6cc7a4721d73dd0be7b85868dd0c7f3269b6ef9bf66699dcb68c53a029904a1a472dba724d26c57b7c3a3709b024423d0160442f2f9ca04fab0990ee86ba7238a5df085f7bc1d33c9)))
(br 201
(pk 9 28 0x3ccb114640e135d98ee247af6023f2317caa53acda447759776ee9cbadba453b0209567073e6534c7d7c3553d9e1598638dc3efe43604433f96619dfdcba9e34b1fd7f927756c7ddb99e67e305995d5993d69c58260bd76d2dbdc0a7e4f439ee01de5d7058a26c8b75ce03f74ee5b45f2464b790bdf3e8f6965f238448e4224f1ff8dca47e8a343b2909940b02552034f55761e73b271facc8ec9717e6b857940f350d2e370b82de93e7e09a9f569d81719c4bc3b14975e9a8bd74368c7fbb2eac91869fe282cdf7d9bc0f30d0f351d81cdb17815e714fc4593bf7076ea187723973af498eeab4353631c9768056d75e379112ff42ca9179a8ec5391fd6d39dbe5cea07aee542fc44e4b774b876c7f43b1a3f39cbdda460ddf5dc9855499037b6b4fb4c6273d9ceb27f2e1fcba1855df5259c0844c5938d519817847e8b2c964b05218a73f3daca28ffee73bc889a77c16b65c8cc63f291d8028a22c9df6350eeac1adb8872da59c990d7156b49bcd64829fe609aaf98fac443af2b7dcd09dc74559976798d19fedf79795c759b1ac785c1e63373ad1)
(br 161
(pk 4 7 0x1aeb912d83f6aee375169)
(br 93
(pk 8 33 0x6f3bbe6c3452c79849ed2221ab2b30e5ff32d26f413e115efabafe69187812951283f0c096dd4d7b68a771b73e457b63c3df3605328b394c5ff3bfee801b51dd9c6ed2071ffa70ec682f96da6ef119dfe47604fe1a63cb2e4bb3d718cbb9cd24ffd974ee6f29b3ec65b2efb974c3e2afc53652d66ff1f9cb4bcfd3ecc88e341bbe19ea71fbac273b9c962f99bd06aba650e8a740456e1df9e896545464472731b9cb975a4af11027d86e3649befb3d9bd05f5a4ee596e9f081ed3e5f79506cf33bfcb9ef3c2c08ce07baad74e05f2d97ba4b61605fc4f6383db0dfe9fba5e2852c3bad217a2e9d5adf01c83b1c55da9c7fb3d737dce5d692bcf70dc6c9547c4f692b7dd440223aeb19dc6e00ab525364c844ba3)
(pk 8 28 0x5f1af97ffda43a7b27a65be0253f7f5fa755c8f1c75f6eca6834b5d9f302f845d13f7fe726d8e31dbe68fbab9adcdf7cebac0bff8e10f7eccff3d8693ca7694cc527cdbe536f88b4a1cc324b74844fe9b0c349fe4e71c52c358123cf65bdf6913e75d7055d9339e739197796ce458f6cf2135163f44f39ff3feeb08b622398b37254e3e8f9aa09ce4bf2f7920b1d5a0e5c8f5986cde8c2f812018c57a15297cec094eb3234fb88e76171da7ec34d85fc263f3dd1be72da48ddd523ceafdbfcc75159d6d9))))))
(br 165
(pk 9 34 0x8c473e61a5aebf5e22f277159c99de541ed34d9099ffbe63460a5c0d630d789fa2de9da23e466df235df3ed92e0bf6acb7dc759ac7866fb39df82e3649ae232cb1b5399bd15e447eb7da672ff495e8fe6417e306ed6fb488db45eab9b88db563d5a8a929b125dce6473fb4df7ee07cbfe8284c6bdcd7b21e2d3b52203faf40c7f5b14d7b4ca6bfb9bc6bffbb87bd7295a77543503926d7202e339712da0622696331969af2456e1a5b007076af84ff5a708bb9cbe9f0a065bcf31b73903cf0ef731bba065b37fb61171bfcf0e0f707d72f1ddbce5ce7fb8b6c93f798c0f4270b555ab0252bd1542e197f06619f926297eb645221a714629fe67df75964d3fceb59378add07230d23be96dfed5f7c947ce5b4953586b25f94e46b2ead7ad4ee222141b023ead9f43ec33b97a063f399319eb79b63d912d9cc114e8a3fe048c5fe48a3f672efb39dd1f42fffd74c9e7734e4f646f2fb0bf18ace6bb3ad1)
(br 183
(br 177
(pk 0 0 0x0)
(br 270
(pk 7 39 0x25506e8dbddcca47544ae6a944a699699e16048084a0796a7ae4d00ef77359e670553ddaf00796fe604ed7a01c2f9ce4208107c34f0a94c75e8f4baa51ae9726b328ed7aa7bc71a455965f71fa7178860953201b9ad29addc9a7841024da9e8aa078a01d144c920a17d1fc4be1ecc3f8bfad66437bb5f23b02131d7aacb59f9cb807daadd755cf78fc3323)
(br 258
(br 12
(pk 8 27 0x38b3fb8bddf4340bb4c0a300d7ad20072c5f791e4b650cad7c09690dba5c281abcb0d3b8c5a476bb6d1794e0088ab5149e070bbf925ba084b9f85d1b039e6b4e1982e4045be81dc5149f17ca7457d6d7f3c20ccd5571118aca476653c28afa3477f725a3990f4922c4a70099f0167c58fff45eda071dfdcc306fe88a548ad5061a160dc6f7025eb162d27f9629f328038d812e2923d17dd11f812e4919eb925ef)
(br 0
(pk 7 22 0x7138cb203a428b71960b71606fc444bc31ea294fae497382c87ee1d94e2638eb8d35caa80b023f45715ea3cb85fe85c0941d94d8126c2ee7178c55a8a8c05f148a5f4b05b1c865d5bae4be385c4de48d35bad3a9edd37f68667bd57)
(br 54
(pk 6 24 0x1271a3f6049e1509bc9de1b230567b4cd4eac3391137b4896f7df3b86e35fe7f9124e955c8ac359490d0e8fc8cbe1c7a7374b907688ab2721dba991f91fd20da52ceae38b)
(br 93
(pk 6 19 0x2faedf1aad37d651964c635ee83926bfd4040733c7a53806d2ab84c83e23f604fef25c8d76fc3dd27c34021fed)
(pk 9 26 0x830d455e91da59e6a0d0d6fb23ff4ee38b0aa0f32d2ad112b5d4d77c2674dc77d96cef2c99160b23c4928367e082c5dc4e48e22fb693ba4a826e0e81f452d93c26832eebc1ad59e0d3737b492c14de822f5da0c26cf3a93e6e2f5c0a96551fab42663918924310c6eb8341a86cf05cf82f4c36c0e8c55f53e30fcce265d360d5ea291c8fe82cc65fb434cea37171a16e3b6efbeda71be3724cbb23f0d98df6e57631a30a757df718cc68ad492b3bdb228e84eb23f41cb663fa725ee87f7b84cde5c49df1faecb6342304c6e477cf6d7d1143a8396cbbe9cdd16dbec655f5d490876dcb8e932e4331100569c5954dd4df697d0b21c016d37fbc8a965dfa992ec48dc0126575e06cb8d27c5c591b6b1ff85d6f0536de5c4b64b5fc931e98d48acb7c8c21e494e8af2cf09b691ccbdc9234417169c6ee5cd277727527802493b8886c266bcabddf5b512008add9c6b83644ee4bf21ab25c8ce49e4ca00baf6fa67fc4ceb93f8d2426079d5063ffd05428af2319f68660fc5e6f494524eff2e3c382b4c4504c78add2a00ae8bc3)))))
(br 54
(pk 7 26 0x696d231ddf7181261c11f9fc3d74e6dab4f84464a83a84624f79392ddd001cffaf747e6a47acbc974b7b9d43a722bc874cb7c8e4c2ee37f971a372e8bad4a76fa65a78ccef721cf791869cc90b)
(br 24
(pk 8 29 0x6a0d51be8fc472c3d2aaca6cf714e47c50649bcc62c9e491a6335db8c72f49f38a7c63f53d1c7c61a377d99d7c6396538d6c8548de4348f61ef855094347e47b7cde734a91ed0dc36822f357d222396c035f84e7f6d1dc9a0c9303829ffb73e7e2678b6052cc3d261c914e5ec7aeab874e5e6e970e32dee4cb96be3b8e84c6e02e3164f0d7d30c9ffe759f557d2bb40b921ac9d244f9c0bd9375da40e34e479f3f15eaaeb2f374926abd6191de5feda4f1169df2e00c0433)
(br 18
(pk 8 27 0x27c9e35de43fdbbfac8dba4bcb8e31a5391e2640f57132348f9344bc60d7fcca0b0193c9f71471fc2dee152791e3d2fc1af32c8f59ac91806224727ebe140a321b9343d71c449ef37a0bd217c4724e99601fc8fce36679539f38f4f22a83ac93d3614eb369c6839651e96dc7790dba14b2f185ff72325f9318d23d27be1d791f878d26bd792068cce836f97ede734abaf68ebba460bbd694cbc88ff72aac86c52e166e3ba71fe59d38f47b62d05f57eda5034a1a5d8cf7866add71b5e5523c072e78532ab8665027bd2cff15e569c8c6b703bae88820515d3aca949e7fca60716937d7b84d27ada210d2306f10408a05c6e88fa78c47ae979ae80bc25dbd085d3b1e92f4abe446631f81de66496435d1e976f9ef0cd9349601)
(br 12
(pk 8 25 0x552385532bd04ad29608138b328be3f6d4b0ec7e961026358bf98caa58820566daf04abd478ebdfd0d646da0edbc93fe35284c722a04be9246ac9ae920d777b87e2c1baf9094a8c21221fa67693c6396fba40948c9e5e2af90381afe9215715293da42c0bb5ee3d1b7b28250b60729dd7a2bac4981ca731d668aebc30d17eb80970c35afa580f572cab1228f403a330fcacdd2e198334959ef925ef)
(br 6
(pk 8 24 0x22923368f96d07697bb9349b5681d0d5d7169920dbfbe9a82cdcbaf6ffcf70bdf36e476fbdd075948381daf86b4a1c1b451304ca72f1ee4b167d1a7745e9c1a8f24e92a9dd1ab3df404aab748733287f2dfc265e86cc8abf3edc234da4bac8087d251fe0c2f8d5d23f8e32e388ffae41eea94bbebecfab3a4f7afd5b667f99cde771684c03dd410d2ed9ab5ef69c0c7ad6eebc60555f2333b7cde734a88ed14f45e962e2df5eed7c8ed297f394f51e7ce2659039efbeadd76d0ccf791ad3ae3c6b71c5b70ff01c6631a17ed41c260db26bdd3e74601c3d4b5291e65259f9731acd9926b4bafab21a971455d20867e53af43d41dc4b84c102ad3f91be759a3c7f7bc4319d5b817b3f3ab53c6f93)
(pk 9 30 0xc30d3899d4a15c31783eb25bbaeb48b543d5bef457d4aa08ddee1b250dfdb6f82f7f39842075d110bc10be5456e008b07bc95debc6a47ce60f4360a6afa7fdaf3fd7484965e3fe040390ecc7f539c9a059901c53a8175bacec976923fe70589954c2c6ee4d0985e9b11fe9275f0b95ef7338021a8712c5bdda435c4969b198fbd15eec321deda0c6eebc26eb70bc73629c72d8be5dd27c4c7637c18f56925cfb2d507ab19c9926b4ffda27cf70ace056f11901439638b383e8a132d9bd9f78725c199f0493a4779325b51787d3fa0985ff87f4939cf886d52a8afa46343bbca327c68352dee86478a52dbdf6bdb70d162bda7db206eb2324857902beaaf99cde734aed3ac6779c34936e9fbf7f9c85bdc8cdbcb30f88fee236ee317a5ed907d04b8ec015d9662917ac261dca9ff065d0798af1b93fafbdc93494f8ddf426554d9ffd39ef3a71a19964420715594df3ac9ef25483241290c5d2e3610a48f5d381c0386cf7a55810f5fcba5e19a2cb02ed56da70a57f9bda6d24f2e910de0c2c35d2474187477259ebd3e9270c76ce5d218525ae979b7690d7f82eefb65cb22619859ba784b91e97140bb55baedf00569c8c6b7)))))))))
(br 201
(br 57
(pk 8 25 0x1bff4a81e779fde4dee6b4d32692e91e4dfed30bc893de7e9f7ddbe5c3eedff7baa9875f08c7f5f6f2bb3b8887532dfa2174bb6aecdffe7385e14337db18b2fd8d196649650c6b9ceebcde47a6ce10ee8df8c2c4f3b5d86a8954d1c8f3c7d1fa29f30a5db229f890d4a529d78e58ee430a7d7bacfbf1f3499be5cc948423addf18d2ea286f922a32e49df6a4f93dd41ada9f0bfd0b8b27a4bede445eebb512337)
(br 93
(pk 8 29 0x44da7727cef1af2461d0d5c62bcc26ba7b497379766b24f66fb93ab3ccebd0ba49c9d7dc7f8ff2ca4579ce9979592e1a6f7daf576726711fa61aaa32819bce68394bca9a7d953fdce2d9d8b6f6ab9c7b22653f0ec6837143a45cf2e4a95e72bb3a99ee8c65b6d451756c7ed48d4a990ab8c6ac97b8692179b847dce499cf2e03358f99df3a8ebe4b3be13e8de8ac0acd8ce6eb6b7df66d990cf2f7593b6b7d574579563c0f233ad1)
(br 21
(pk 8 24 0x3b4b7f792e1663c3bfdae20784eb2cf1d974fbdcb1e31cb15e178b1af568666f37dcc0a6af6171af7d7438965d15ee8c166e11becd4152f7df7af06b38cf4b1d975e8762d76da6df29b42c282ede0f27c2a137d6d6a3fba858a36725ff9c42c5ce6c32ca9356d45338bdf4de641a351acb297946e5c97b569cb21a2f03cb32ffc294b2e59557dd79d5e539c58d731ed6997132ffbaf96a82cfa5fdd1447772a35da48eb379110d232e593eedff5db3ce72c9b9d688b21614341f0371b53382dbcea13c2e64dc2e0d23cb0bc5b69ce47fe69866752db0c2c878fc5e1b3ef3fdd0c2ec166444de1bdf265c98da8c614b22f5cb2d33935738df0e9c970bda7713f9183fee7167920edab3d866f38ffdd)
(pk 9 31 0x35c112179379759a29f08d7bfd7e15d78cc635eee682fe67b1bac9184ecf03c76f28a5cf3be6bb1b7866fb438fb0d9d4de079a82a5efbef5e1fdcece17353685059b9b46fdf0b0dcb05ba93ffe0dcba334ceeda6d17c4f2c6fb05f71a5b43b05166f7934d198c68ead3c6e225dfff4f74b6799119007726a14fe0f93cde3b09970b1b8df7637ed043b500f65a6fb960f233386ebb050b711718fb199f7fcb0c6c90b81e3b058b86cd41df792591ee76bbdf7f06b39760b7fbf05f0d99454605da4fb1fd7303f13fa7b59985cd233eff957d14442703c36b2cf3ad10f612acd86c3c0737dd06cfa7d1ec6f3e4732f25d8c49f683fdfeb9a78dee79cb2261ba4e872cb6baf27e5b57949f7525b39ff74438daf2efe35e1355c36733a99c93b683cb31447772a1a45ab77c1adf0b0cc7e876d257185c29ec8b09caa631eda91e407ec7b950db3dfe1634cf6f9f82c673211fbe8cc6198fd5ac3de5759fdb5e48c1f1bb49bd2a052f2fc3f17851cb504f4993796cf3a8d5a61b3ab3c7e0f36de99f0c0c7e9a32e6866bf0daf77d2a75178ffdc03dd3198c0e199fcf7a5ae91c543))))
(br 161
(pk 4 12 0x823f2da7d4d35cdd7437922267396951)
(br 93
(pk 9 29 0x424122f708fd5296cee1a4f49e883deb03a3ee9cba096febb4bc9764e2e85f83a94c70d7d4cb8b48af792ef7181baff27ab48f509cbc8ddee1a2dfdb0bf8820dbb03daee24f4fb499c3622bc38b874dfbe6abb241a7dcca32498e7bb3dce1b350ab0dd3bfc9efbcded2e20101a00af321c5d787df713bd86830d93da43a6b2444de777d5d3aca8d59e9675391b866c9c57acc34d79249f72cfe8fc8cd789e59dd16eb435574574e9bb217725c445050737b4bef756d705e6e4fb5379dcb84c8d92d2ebcde57b184f2e22ff4635f3d761a75f70c7a5648f03ce5e444bfd05ffd2d06c89d94a5b6bd79afc0f9501f0311ece0fa085bed8d67c22e2d2f6c0923948fe0c83fb96c9f92356dcb6e2c37720e387c340c1f4fbdc8c7e5bcf2e1d395d9d5ff7446712dbca949e36c6a64cf4636e48dd3e0d3bf4e72df2e74f155a9b4ca1aff40fbd86b4096c0f3093cde2283397f899664b8d22f4139de49e1a079bd93919706e330bfc4c13009d5d7d1)
(br 192
(br 96
(pk 9 27 0xf9d2c363792bc402ebedfb769278886c6f2492d419e55ed9d3bbc2293a6bb391b93e739eb4e2c366afe69438331bc588b88bee3e19862e4fa2066038bee39ff2ae227e64ea72ef598b10d4749a89880e9f91d58be8c16d34b2da9493e5fe7f8d9a8d1aec32d8ddfe349b513cac79bd4ab3ad037a52a0d74cc9ae72e3b7933fe4ce9b09ae733e4ca79188ab497e44f1723cb6a51bb6e16373cc22cf8236e370da0d7a58a891f017cca47e53ab42a224d91b482fcb7c2f3f617603ddccc92ee08d41a0e2ef25da7a4ad733829d43a6a722261e90a99e308d3a8774c61a2691bd04f68305927db4d29278e4683acc582d3cb2fe97971c967e53acc8c5d36e706ff61b25b9410bb9dc5e48d5a7d9ca54e6e24f0d9f60941924f8b9119c63c364cfd9de7b38eea27e644c1b0a6bc1d3f7)
(pk 7 18 0x38a9c5f4b01c9e350486d2a6f756823fda728e78fff43dda7ba5dff295ae8f9752a6a03edc96928713cdb85a093d24a07e712b75ec8f523fb47cf6227fdd694921f022ad98fe6dd9e2c447195493d9add2649fd38928ba50d53d250e49388b4d8de9271025ed774e5324b48ab79f3fded158101eeb0c95051601c2cde01f4cc9f3bff5f0d21))
(pk 0 0 0x0)))))))))))))))))))))))))))))),
(br 143
(br 127
(br 174
(pk 9 25 0x1c57998416127bcfebd22937db5d5ab3631fd1c0941749adb663d7d7ab025b118457a1c23a608b6db1708459e802ff3628e709ef07cf38e8d8ff8867ff270a0621919fc5679cc39cd6c84df9d8f5e2c7c8cc2739ab7e15698efb0258d7ab23b62f6cd88e9c279cd502bac430ea0649cd32bebe21c4d1e60e857133542bf5b9d6e1f3e61abd6465565f4b07c63f68577cd7ebd175532ecadc63cedbbc21ebe0fbca2b95463c2676c021ef05d7db44315db4addc512d4d6691da426bf3b6f3826fe6d794879d6d30a1b1b1e8621fef10e331b1f54cdb0312731e09c48f38ae3a15c33008157e77097210fe4f314fefbcf25b21d0c6a8dbfb2cdf35fa06fb26d2abb07e58db41d14d58b8af0255ae2fbe4c7df2643610edb11d0ecb60facd666b31aa93f50d544ed11e386588f8dea38f41ded875b117457146025e6f5623c4770ab4db356e2957b6c6bd5bd4578ac5cefbcc26d0ec7c430faa9a4c3a63b62dab309a4604a065bff12d14ae63bef35611f7fc463c4dc488f7ffa9c4b97fe407e25ffb488ef10c1f03f7e36eecc2011d8c7856e268930da8f86af0d8cd506bc2e895030eb92d)
(br 182
(pk 8 27 0x35b33133ebd99ad39685aeb72a62b9f7b5a4c8713ac217d1dc8c30311e6dbd5f78a77ab1f452156ad9265b14cbd5ff8f572ea94e2bcc609087ef5e6c7d030a7a65eac5b14c47449c96a06447f1eafbc54bd596b1f6530250359ad321c7666647b92fd6c9b215689be9f882f9eb12b2a2ab488531947dfea9604b1f16d2cb7ec5b2380c4744afd668a01e18c7dce0491d7ab00c447409954fe138ef1b02e66ad51b6573b64e96c43b09d6ef3815adc814531d827122dc99762b84c430accd7ab1584eeb008b6e6ff0123a01fb6450a85371d897ab34ce8205b546a90e990e8062d15c1915653b334b333d7c97b48f6533332ab4dc52cc761d15ef56e2e1)
(pk 9 22 0x19a5b5eac8e38f3914e9b0cd125f91f0931f8c82ae7225c2962aa5753156ab34fec0debe96bd7f89356ca76956986962bab4c76c4191c3ae8e258d7a4d0eeab1599a1c28ebf0d91ef556a5bef5306c4c7dee5a454d25cbd591c47617a8e88ed301a19ac539557e72d88ab672c7314e50e628a9678c7229b84430a71259b08e14b0986c5f599e556ab0b673c457218ab1cace9c6cd5985507fb16c5b71fb2bc4eaecfb2bfa8b65cf522481b855a5ad88544e91064892e03cccd77db62ff569ae8e225d6a71c7865cccf5794540484fb43843fdd9a737f0154310c873b5eaec72b5886e6424b82efeb3bf2ec4c2d3bc72df845cd2c47930b56cae2193a6b31e9b0c28ec7ce156a250321b4d86448e88eb8866113679d7eea86c26ccdc8d595e155eafec13308c2e6ff15e3875df66a861b315af45c44e41539fb47887384063f8cceca4dcb74e384ce85788bb49a7ae44a39c58e01ec4b456819c2d72d790c5f0e12d6b93bfed8bec2d018e70c2ed6534ae3979cc6d88bb7796954ffc0335ad8552e1101b6d7a08c48ef2bb62bb4b008e140d0fb5db)))
(br 167
(br 121
(pk 8 29 0x18724010552bec00fb6e4e20323927c987b1026e18850323cf492c30b91ea8e586b35edacc36daf75eed804b6cc37246d585708692e57e1472d8f448addb5e008994a578bf6d9599e85e4af315ef6ce1c2697ff794a42b330cad03eb70db30dcdfbed84223875fb9354e70d552b622221a95cbdb670ce33f1db1529269dbc3c7cbf4915bce11731c9d8c366615f8474cf447fc338cf798eda1df8287456355fee1)
(pk 9 37 0x3330a712b15e2bacd7ab10acaefbf0d8c79ad1e6135299c26ddb1added723acdea46a5791adc23859c378633b99878f986fbffc8838488e6cd34e7bb4c3acc095eac8ed12b199cd524c942b48ed7ce51aa73bbc2e0309bef22b361a06cf135b1224747643870913ff88ece721d251af465256c76cc3acc59a4476c8f8acd7ab025b12e7339c871d8e1676321a3c397f911b639ccdde04b1b62715b333178185c7566738ec87bb136bcc54ce677bfdeafb0a9a36b91c096322bcb8473a25218e6cc2e0339ce2ced8844747643b5601d2e75f12c346709b4bf395c2e26dd128ce95e1d76c52c48a624d619ce726ad5a63b4bca4abb0ef3638476f8bef69794d81346bf399cb0e672ed136644112a7ea436c45470fe133fdb0fbc3ac7f880272b191db1462b845c2133ce11736190e77bdb38ad90db4dcbb61))
(br 172
(pk 9 24 0x1b4dbf6a50b7c8ae50249a8c8af498bbbc44c7cb6e39149b4bc85311b9254aee69b8e74c72934953098f2f34a8543643df78c7a1b69defc37e5282eabdaea522f281b4c765a433087487ff1d795eda14fb636bbef21d26195a429ec41cdfbaa01854ae8186db45615cafb6fddb6b80615599876664615cdc8874d35f88a061d0d985fe8e19adaff0ea1c7215c8f91ace5f790f21b1f15b9a8190e5f9bad9a604dbf4643de43ace3963fed8578ccca99acce464486140db9792d99c6e4d855b417f085fd5e0ba6f279a526dae3542a31e0191d26d24396f63861699c2d7100d9984481f163ed72a65bbf0060f30e9af9de8730eb542734c284744a5f9cbed67f84bf3b1cbce73c95f8af1fe4dbf4db5355601b33095bfc7e49f7baf35676c01666e426c54ced8f1cb8fb48b1999885e7157df9c9e7630ca0199f89d6865db085a0a81b1f0a6838cfd6e30f11aaf3a611df9d8d3a50ab1f7b63b6bb0aa9be45fe99693677b6a4d0e24851d12a37358ac76bb5990cb481a1d4d308d7a4d5aa79d256c5f96b4c877922910a8ccefc1f6a66b55e4323edff0caeb775bdb6bfa6a68e7aa699d875f7876152616c0c9b7d8d539c2a019de4396f62e1)
(pk 8 22 0xb3ccd578db49b28d541c1ab2d4a9df24e50733912d8c26e150dacc6e432cef5e566b5f6daf870cc76dcadaa0812afc4a15b908436db8e1e83a6c72b330cac7cc255239363705a44260daf4e6c2698504f33064570ae0b26282d927280c34f0c2b14270c315c9159d3cef98ef371daff5f03714447295cab06ce49214744d92a378ab68c3541469def12a865498065b6a6f3b10abc8a31b6862347ff07586c7c75519a6575ea4efc2acf759de712211671de677226c28a67fb8b530a68182a48db556e3a55651ca8c7dee396806fb40f8a29caaf222af3948f5ed))))
(br 164
(br 166
(br 137
(pk 6 18 0x219b89b1f5da060ee98af309fdb11d7c91c70e786eb61ca6ef2f3857461aabb09d26823700809f94e99c4557a88dcabc6a90cae951ca7613fd49)
(br 127
(pk 9 27 0x6c5ea611c217aada9473355eb35e8aa708d8cd333139c2779e74650db13f8a399ad795597d66abd7a6e28d5776145c226f55ea12553fe4e053ccc07356d02612ae860f9cc192aaf4ab12a1baad66bd8083090f2f89b4d66f7826952ef691f1fca25d7aabd66bb0942f9e6c4863543643b38d4267f3de5706d9eda2baedca3fcdd579fc7f13745cd9e2b9d886099d55b3940ce504a1d3841339454be6c6ec2fd99360ade847cae670544113214246ab409ab626adfe2b97232a2769d093736700fb3c644a6ef3ead76ff6d3510f3f9b1437583e2b81f6705b5aa43730dc8f8ff761567333deac4c139a86ee6eb23bc83e5c477912644dc119959a4da6e10bdd80e49b383e09f68e169ba7309fc8e6a6717d8ca82982999cdc952223e2e1b8b0079941f7591ca3e60214e2715db4f39fc36e51c2399b86c5aeb355d99c1f08fe9827db99a3)
(pk 9 37 0x70b6226891c25f37755261c89911775e41c36c4fed463c2d8f8741343493bc99b4c361bb63fe0faec575e8ec47dcd598e6ce7283ba4e8b6272b50136c5d5a235eeb13c140c861d042875b75e4cd24ef07d8f809ff0be41733facdd6729277b332660f88f9ca2bc3a44139ca13bb10d9da61e870b99044c6c5ec1099cb4d44ae3ae886c136704d0cef863985767160d99c1f5d8d68837fe33865d3945fe095eb4d011789074572d9e7175141e6a310dd473cf05c1287214c4dd796c2c44d447c23e275d886f52f558eef3b945f5e90f04dd5238481572a6656a84e46e6219186472d980f321af42facf217ca8951d56ea92704a84af5fc7295c30b9410b95abaa430b39c904c8c8e5ff4331e0d38946daf6d5266e509955f58bebd599ef04a666939fc7295c2ee617010577730877a7212eba204f3304a0db946e167bcfe15d89a6770dbace6376710dfe769d19c571bbfcd41170898eeaf)))
(br 174
(pk 9 28 0x6985a15e7fcea0e95c2d6d85b2430b85a88cd48875c339b38562b86c093708cb60857444bc31d4adc63dd661c57338323729a7089809ea9b046c46dc22bd1144872ccfcd1d413372228134dc27744a4408572126f4878ae6102404e9a0b4baa3a5b5344b2bc2bc848db1116372099b94921b1f41115eb691f18f2355028670a3bcd511b8b1ca4caaeb09845abc849c2b3bfc3647692e05513b23b995c36a68adcfe617aa4dcd7924bb8af2aa550311c8857752d90db5e0b31e3a82130886cdc77ee7b8253594e7ff2049332a9a8f3e904dc26b30e6104c3e1586cf7a598eeb3fb49874310c5cc383e63c04ebd5609f94136d6813def73cea221cb288d98749c16fca2657464eb15c5766168ba327f1af2186d45cc2b03ed58e65c6ece399c22c1300951e5c1f2b8732e5628139fde1599dc215d0c723f89aabda0aee6222c8f9192b551943147ca6bda41f1cb518f15e67158d6f46a35ea71ccb85c6c2cec82475eace1115533c9c2d8e987409b3804f22ffe172a7ba596cd8968c3b935ff6cd891fa985f6919ea328ce2d7ab206e11d6e7330c791c89b1396dbd0b88ef46bd2be42fd)
(br 182
(br 180
(pk 8 23 0x11698500dd6d028241344a45d6e682b524b085544e5098535eacb6275c8864711e084c03394aa395b3d48ff23dbf2328889b14c1e91e61de435479eda380614c455473094479c84c2908f285da3923f58abb1fa050e7c9367b77ab23b6b63f4fa29889b16adcdff19994d018577a0c9552404ed6a677b9e4e5242b0dfeee00c826b6a612f56ef7b9f5b545ee26c329ca01b40c12655593a27e44d9ddf5ea0c84e1d14e12b3794c38530ca2bebd580613a6599b690cc34ad88866a4ccdadb63ee4439ac7795c9d36d6cf3762a84ebb29cd5a97fcdc35394c3b629d7fa554d56a94ebb73427122da9403398d7bddd51cb394b66bac0aee1aa2b0a66e52bdb21dcd6c4298b61465448b)
(br 222
(pk 8 24 0x119a279c014b266355764e82517c13ae73316be90e1e9262700dca21facfad6da04d5ab443913bb4b2897c894cc16d13944e3b8ca27576031ca0889d10f44a64cd1909facccd0ed43844c3e0d5370eaed3292394eb4dfe4cc7f39c3a4cdd7f45dfd2265b693a195d63d00c35ccdc20c958139de79dc8ac5f11f1ca7403465a686098adcc666e62c6a730dca82b5d89d190d8652662be0c8062fbad2a730a75827730dfaf21a5aec128ac9db30e10e8e172c34052c6c79cac0fb584c9d67)
(pk 9 25 0x5dd986f1215ca8e6365995cfad61cc58e52447c56573591c9d0d88e14c6ff4457ab672cc2b35845664ed6a865024c28cbe91dc3fe0b276882d1b027ae5d6274ac4a6398de548916158e6274498717d190dde95479df768d8b8445269279459e527ed8150321ee421debb8e1038015544847cdcd8a7447e684d9c3ce770b5c84cc292d308f8d7a1d9c299204aa2c671cff4eed32d853075f459841b7344a614d8cee79c55049d732b8133cee68aefae68c240544865f4ee7315c559669d394025c215a296d4cf25b5b1499ca2b73512555d8174cb64e8142b33bbd66e4d8bdd862a339119c1459ee5786e43b4c14729d131ee708eb4c6bc8796bcaa890983eda728adcd35b982a14d86c6d891cc7cfbece4985a81b894b22762da2b110509d09c572da670e1b024170c2b19473ebfe391cec4d4072ab6a8b9a72c10168b70ad79cbad3203955668a99840ace0e763666e72885eadbf733)))
(br 194
(pk 9 33 0x16c77c60329608ff419d7e6d87449dcf51ca571d90ecf0e9d4ffeefc215f5325612cccb8f209a8d5498774b331519c873b9c85457bd45ad59ee75679a985d796deaffc6aa69631619ce505564af564e8d57ab0aeaad0922612396c0b2c16d315c9d7e17ba065b30a0c9018f7a5bfc2c9614c546d913923a4af564e9c782a7d2d9558b238ae0373872ab07136427e8545b14c732415167393bb10d5a58ba3a3c753aceace07648e5d4ef16f50be9d233d389d82274c271e158d9264c9683d525a0e90ac762f8989e60efa888062a42599ec461d4e1d99c2c875d83644140949d926bf70ec43e68190a2b5eac9d2b8aadd50acf42492265566e55357f97a54169a196c6e777fb334483e2223c6cd8f3467ea9ca7d138592dd4e6f5bdcd43b4e8779ebb17c6c4ec14442db5eebc9990f09c1f7559994eeb17cccc877abb7300ffd430b09bfb7a352acb17c0b76395b14ec6461238332a1db3306cc39ca2faecb44c8485bacac1dc65ac4339461dcdcd359d4d483852f54e0c84c0c9595c5af1dbace66b2189d75b933a54a71c8b029cbee355592e1)
(pk 8 20 0x1b46d163589018ac43a27d1741f70b8298bd89b46a16aaf785b3e8dcea030a7558be2b6c4f78992c160319823ea1516c5a74130aeab673f82c04fd0530122f627d7f362cea70ce2dee965509a0c93909d3621459edff9a89d229244fb912f7836aa19f632cf6c2f69ed84c2e882e086beacf497bbfcf52abd2f764e673d45a5a742ea7771b5766d6a47db129c36a2209ad11333bdc44de941692b9461373bc4e91f67a19b16710dfe0708fb6cd4172472fd113ebdc9d5d9b1216be6daab238be72198504317b10ddc8a89d2b36267734674334cc22c567d218a8881b0dd8e8ec5559b123ecf338be92bd066566c4288b9849f440dcb51d77a14567d466ec5f0ae89cf68376c413ed11f129a2456779dda60ae47325f4ce26e1)))))
(br 108
(br 166
(br 127
(br 139
(pk 8 26 0x3fed5e919cdae76ca7759ca902b3e270b0db139cc31358f91c4f3ad4988c79d129ca07ea822b999b85866d23ab85546a71c7acc7f63efbd26e2c37fbd76220631ec7fcbf0bef6662bb5d67d3f5437153099c27595c86da6afa75fe23221195224f53718f2e0f86f8623fb6275866b7972ef264c7dafb11d31f30ddef6d32ad40c57bef7f8ed9c23a7ab9218e76d9461b6d4d09a392311f1b955f87aa15377bdb0cac7c08f90fac9847ef0550ce76b9ea81bc954ef599cc76dcaeb8235dcae135c748e5f)
(pk 8 26 0xb8265599d7af2733f908f25dca04a71e669799161a4cb34ce63c31f6504c760f9ace5199b624ccecc89eb2cf6259442d883766930990cdefc728c2b290833404fe550baec9daacccdab59fa9761b4f313b090bf541aca9dfed1540f9ef2a6571b7d426fd48ead666b2b95666e1b9ab71d8bbcbcc573c275b90b62eb7ce1d29e897e890539b97556ccd12556d7eac2bc25d617bf23acdde054c1989bf098afa12472fa30ef4247295c19653716d10a6cbfb2875998ef1577792b09479847f331dc1c778408b626d1f7cfb115679334e6dc4bee11d5619acf7bef7b6b6bb274c3755f79140c7211667ea818e54eb317d56fc58fab4f39e8f546a2e738eb8e5b5f7984e7151c5ce991c725976b8439aa8e83acf5a7b1ff))
(pk 9 32 0x552f81bbb9ada9c97e6d7fa19adc22bbca3104b5eb6655673bf97eabacc19890ab76c1bedccccf4139b91cb855373fd183e5fed498428901f2f91280915976986333caa9c50da8ae715386e6aee1ddead42d723b2d9860d1211119a2ad558bbe6ccced8af39bd40fc04eec7cbf55413515cfeb349c5faede52a17dc5e5c26b15c372e8c66accedb9467aeabdb26cc2fbc8e1b7affa0ec473356c474363ff442ad177cf0234512ebc01ea872a3709c383e79ca386c7c36386fc70b921874c2d8f5a48228c5a7f15e92f53bdd62be98e49b6703a371777867c7efc1f17ece0fbadf33b78672b685eec765e744bfcf163944316cccce0bbd0dba9c54484825ab8db45db19a425570cce7bd384f28d651d8098b90af57eab89c333bc3a809cc3721a33b670b941396b717c8cefcccf53f90c8ecc61bd5c6ae82150bd88ee49d9c493a937e4c25b0b1bbfce46b798572208bbdce791d1ca19d9415ddd761709df85f3755ca4139da1731e10ddfac46cf5d8ec3389f50bf665942bb13391f1de6dccc33510eaf3363febd3a819a5c8d12277e6c5ccf50cdf293903430d85fe731fb33627655c128ab3fa0277391119a2ea2ed9b167d029d))
(br 182
(br 135
(pk 9 22 0x3aa59504eab0cb46dfd5b52979a08ac59f7ac5996b902feec5277e0daf3770e85a735c9caaacb32e631b156ec72a742b17848aa76ef484b9ab5c84cad2b99c2a16e6aec76d9d1cb8439b95b10ea4d5aa5bc7c210c8e694721754c72bb91f12a2add3ab53216570aece3ac4cb8b6d6e692b77a05de08495c5f5b3586cce43d2cbceeefc9d0e802eb224a926725b4bbccee09e8e7ca00b0c261d6d534f385595c4e4b391d876361d81c95fa394ac15d8bd403beb4086d3a39da11169674dbbff027075e4c22d52aa91c2dd8b6ff85d11c9e664137ebaa619138d12743a71770af0a85adbd509ce556c116bc5f598ec9d63ec37d39544274c95cc30e6abe2a549a08542e3d20c255a0cfa9cdbcb847184a64f3456639aa611ff0eddceab6c553f22aad4d91c1dfdd8b5)
(pk 9 35 0xff0e573f5d50d8845f15c0a2c7289ce61cfaa7615c8ea517d54681e21d6a09ecc17b10a76b446dff2d3692676c4555b1637cd669dfe57a4706599beffa39e208dfd94bd5385f0a39a51ca73865ffb87387fe15ce75b14bfe2f9fee58f8edd693412396c577b9682fdeb3316d9986d8e98e49d4115d8fb4cb6c22ab62e2da2d308be2c611d708613ced6c4e63b77e26ecc1b3b708f9b8476573f8b87cd8bdda692220c82aa98e11d6709d2205fcc0d662f94e35e130daefe85bff1341364cbbd304d23e7d950e5bf333ff3fdc84c729d6813ced62ab63442de8129c2623e1575aa93207a6564b1587c72a276207fe5db9111d4912ddfee0a38e9a7af1721c272f16352ab48f031c9df86c7c77fb635c99c4aa7789a75b0c741dd889d92d41aefc472ff46a443a35bfcecef69a4b984e8740139bbc1f162fce61349983e2b5d86c270ca1d0cef57626d5b3895eadff7aa4b4dee165a114b0b40ffd778ed9e2429a2ae3b544765b4984e7fb8b94aa8213a7096d9eb4f18ae9315e29455dfd5104ac138be2b5976bef6990c363b513ffca6b053872d1fe9df5259c24de3e417a8ebdc42414e126cd8f5138722c7da6822be1858ef674977))
(br 198
(br 102
(pk 7 22 0x3aea893a79acc76bd1c955cbadf53ccdaf1d5989e766a089e6ee2a95f0ca0b5b6989e68e13ae432bf43155449d3cec9da60c9e15e9cdf4ef13cdc80ed6059b969f483b9c0a9abef356c33bfcaa855c2457c190980eb3d88a3f4b6bc3a4cd895cca6b8f16a54c91c5f59a751f6d8eae7330bf154d8ff49a2b92ddee407333bb226f449a09e58b4d407f992d842b161c7a74150bd8ed)
(br 70
(pk 8 22 0xef442c37fb04bce4d4a925b3c93ccb661721b9df0c155e7ee1ddca392dd5323ab594daeef02a2db149b4cee22ea3622a44b90ca370409de0c8768eb35ef31b0ffc01c2fed7f6951064aac17b8f19a2d555a36a9877f17bd1c798e1bfbbfc156bfd155a76cc150bd89b149b0cc22a60cab57ad5c1c9d7d59a2bfabeeb0f4db7639d235377de8ae397bcbf528be15d73639e2af7e731feadd66b944cfd5e9cc3e0ed26eb7bf138bccbcdfefe88e41942a2cdb59b4dd47790cbd410656639d259a4586c7fe9b69304e2a7d56c4ee92d4da3fccfff12fcbd151cafa4e9b7cacdd62b88eef38ccaf5c855cf5d6151566526775e9034359acd56b5054bf721b2de91799afd3b93cdfe7659a946bc5886095a04ac394acaaea399263e6affd8cb)
(pk 8 20 0xaeb6c7d449d353a8747640ffc23ab5ce5b7de779877161fd0b4894d415fbdc9344579b622c30c1dc5b618444ae61a0ec4545b0bc116965166adb14bda054ad821d04fee5531f1657a8bb80e4e8b41b37ff154ae7fe7bef1a45a1bf5b0b68b33f6281a4c8ca59d4778bd3061757231db7fd5a5539d65b34c33626f041df72893a372206ca6bab3dd6e61c765fff95eee0577782ebd94db5eff3ff0cd8f389130db105769ca7545d6d694275aa0c9)))
(br 194
(pk 9 30 0x24c3a16ec4d5fe26f3d0475e08c39075db67366749a08efc6e42eaad2c44d58b319d8f23ebacd09a0e71e1ca6d71eccdfe6bec45466607c15d7b99e1e0c8545fe26961c6a2b9842a0f954902e68277bfcb9c7e7032ebdaa05aacccdfcd582b5baeb354e0aff58616779d4b8f838e5cccd66afd41d339cc9274d32f33ef7517160abbce60a16c9351a8df62168ec2a61ec7fc490c8271b55b8ec1b25339db11fc5833154e8223aa712e122b39b0f07c19053f8b89d61db55c4177e571dcef40c14440b24d6bf69fb8998e6475fb3315d561597d25b1349d8b40cb5aeca715c375513a51542b2d03ccc86426f4b1e5ed298250f4c3999a9cccccd14e51f17c072cd0d93ad886426ecd729d8fd1f13657cb2b6db54ec7aed9394e1f0b33d888b6ab2765352de9ca7840719b570aff38b2af4cf729ec419308ac86fc3be736f533e9b1ccc4cb34fb998be6c747c664baacff13cd368ee1)
(pk 9 27 0x17a2ac5f53b9b64ef52f4b9f85ea785d615595ca808c38cc43bf2ec0e358be481bb7bc2fed3d57ebbaac9d4b0eb7a15be6134e9ad765505d136289966a05bafb9ee449668948b8a4d042f682cda726695c3fc4cea1d717bb4c7567f555d7ac3d2cfbcd7692ce3b4b4a77725861ff41daf7113b8582cc2dac4ae249a576c4de947ba895d7e9602b2cc25719af2fbdf407f985aa9cd77b49d758bf3e7e7270ab0f75de8865f0c3aa843b58942aeab0aef2afceb2c8f8778b5384be6ed0b5ab3ceaa26701c36331cd7e5641ce6146a643c84bf611554a2fb0f40ffcef33bddd64e82be8544e8d933131f32a8aad4ea53a4dd6f7410e80e5a7d670bd886acb414aae6be859854aaac5f36d71e2b625ab98de43305acbb1154546a6aa5755c44f9334b2a9dcae102b511997fb423e5f026c2361e14edc7833c9c5c97b15d9454e6b15e94e69c79cafe07429ac9)))))
(br 101
(br 123
(pk 9 32 0x17e087a309faa1d2fcdc565db943575d8cbb1370b53274091d887615989d6a6f2049c3b6a1b3ca4fee9cdb5a23973c91db66340c8741cc204b91195be4af1cfa896a69ca4e8be3b72ad25c0c5a194157607d76e38286555e52d756812cf2bc2d5d9cc262b735459e0b7ab3b89b7549d2216a9a21cd533ad74655abd588bf09cc7652133b812cf23e1170844e461b96bab4af1187de3ca40917ce6611cd1387688ca3b5aeb338557b6c819c827296bbaabba2cf0515723b484f1cead9a4d57faf1186e63cc579d572620554dd6e96af94813b639bcc96ab873d64cf5434942697637f6c4d9aab294437226b30e39ccca70b6af1caaaccedbf0d346d27476f2a40f9535843a7782d26ca4f5f6da9b3355fe42a7f85675a29fbc16fabef81826d1aaf1d8be72b0f598ed89bf505b66d5efe07a54dce170c88c57de8b36afccc212cbf787ab73af6f5f1ea8d881369aa15edb86e4c38c3b79185f79fc3a77acae51cb5adac3471b78a063bd713626d1af55accc71ee22bcf6cedae0901fdad717c8eb340ded8123b21b1bcb87e8e2c323dcbdb3088f2c7fe3aadcf573b5c72090ca6bef52743294986cacf529c3b1)
(br 185
(pk 7 21 0x616d398ae54c2d79ddec359ae5510bb9b3d87ab545704f122379cd50bfe124e1cca99cd9842e24689520ae36dde04b625ae2e11cc56a2138d51169eb71db30e7088423e8d662b857abc76f48e76244969eed8b6987b3af523bcc52abc270e70e8979f5e8913bf0fe70df918d78ac5c862b84cec2b8ad76bf17f439fd1d49)
(br 135
(br 187
(pk 8 21 0x76ce559a584e1dd5e38585a5c7089c4aea42948f540940d8f969f58f84ee43abe5b67d3b1c3ee7152618be267ad5e4b09d12fae5185a4739d890482fbcf7c7f0f5298458ae57f70ae9d159eb4472b8403221641e23b3e6e461fe51dacd26721da327493cb08be70325876aa7172c241c2e2b4a8ed19c2a20cf8a5d5c8c88fa54077a84da5449d108beb28ae55433df3c8cb33333964b461140dc29367b0c2c4e63e931c303d8a1cfa11f73ebdcae7df56797ab7ad1107f7d7cfb25057fba7463ed4d3649afbc0940dc23effbb13eb0857735f7985b13ef23e2d2770c56fd163df3e4c160896fd2965a4cc2e436dc781886614ae3e09e95b102493d473b85ae4e2f7839f5ee4452f730e4e8bb53b28866db844e9188cb49d5ef3)
(pk 8 26 0x387155b50443abde57de43fea25cd0ae564b951e7abaf59e41c223909c8e6745f467aeda2ad0e3c7f666adf2d79609d5e7aaf56a447662b65bbd7a870aec3c5f0994aaf5eb6292813977cd20512d885f09bd5b173448ce3e55f3d27c42b8ac2773503678888647ef308715e584c77b6dc5b17088246507e95c56f9b3c4427715173047faabcc204b8b9a571c3d1113859f864143b1f75e81be9f373385559276788d4af52dcd09d55127388f9b6abfb9559f3598f3f95a05cd40d19c23865a2456cf6b05d79fd3ce21c8a5a742944e23e555691d0343baf5952df59e4e9d8c3c271f3c7fdc63caee6987ed05743a955e7cdcc2bfd08fa339e15ef42b9714e5ebbcac77b1f4eaf31d8b))
(br 105
(pk 2 1 0x3b8bf7)
(br 127
(br 220
(pk 7 17 0x26dc25692efc83ed7117c8f76ce67f0510ce531bffd8e1172ab0e4b7101907f52b58fc9c8128f00c43fb239c23938b84709d954db7553636ce5843bde711e1768e48fb1074145a30bcefc45e42f886ab9bdb0d546779c2a42242ed30e2ab6a31ffaad263fb13edc8a4cd1fc8e0e7db8733)
(br 213
(pk 8 25 0xbf63f76f709afbd66d8a9bd6e534563b16363d6e3b7959a9afe15c4cf382b8aeaf4c8b9e709a70e2bcb486098adf7984abfd5862bc709130f1609bcea6de60bccc158b1d98f0d52a8b42c355b1e79c77125f9c2430b52169d6e43efdf79e718f21a9ae439f51495c83e486d3f842f8aca49dda274abc8f29fc2bd3b6b30b05cb36f5452e530e7ba3168730258d665a26db6e105a594b870ebbcd73ec866c6325989bf0887b42d97578db019a256c5f7b6a305bb16d7091921b6918b1e521b331dc64e12b85)
(pk 9 29 0x2b2d344bb10e92721e72aab35b9a5a893af2bd40b4bb9a336249dfa95e615ed218169769354b3d892740c2bd486ab0bd4667445729da3695ba74a286daf130aca65aa0b54ebcc58226a94857d8b3cc2eb70b35b6bd49b21bcb4d1b10b5e643cc3acc86477e761af0e91303358bf76c9d15d9981261c8deda9af5a2513b027032b21b914d354e54456f387de1d7cd13edacde53ca54c21fc215de767bbd2cd6a23b1ef63f2470ef4b6b62fb47957d988fc3c55b33404ed8f52a7071b6da63c6d6b5d8c7c4854f5308a4f44a172372847898ec668c799d6a6d209c9e9ca75bc1d6676cbcce3df6689762e42af5d9ca42f2e7f0874e77e3732efc39a5bbcfc266661f0fbf16225f6f3559e7f099d7b693d3d60e3bf3db115d482c7f6d85c8ff285f674aaf5308748d12ec60e6b4b679aa36c2cf537de9b6dbf0b59a33b2cd4dcd0704f6252e15505)))
(pk 8 28 0x50d577233bbd4ceafdd54143aaf295da066b0295cfeda131e50ec7c3d5812eb7236d7b6b2bef04cede1baa2923528d78b02ec53a553ec894e84e8b904e5fe7b08161474cf028b730153ad8a9a2bce6818ae8c88fec42ad3d73c5a612abbc637dead6b806a53bd3a1b42a88aced919e772d8913d1af55ead6b8062c394ea3386818b4aa9396028eb8421c173c16cf3bcaed88b7dc3936f139df79cd3a23f73bd44aa827091))))))
(br 94
(br 213
(br 135
(pk 8 32 0x666aacc39e782c7cea2b111ac2600658ae6b22c7d86d493730d5da006f320bbd18be15d0e1b5de09e70cb7ab24e11892399c49cc34675098bf09b8a36d2e4beb12d1f1c5f721d136dbfe2319ddeda730990e752abfd0c0aa324e01ab4bf1abc6ec7276410eed455d6e755e6fbc6aef63e4daec6d15ff20deac8e4385c7476674e8775fcb11d2126c1110e8ecce4115f50272090f7ec7c01b559a8c463acf0b6ec86e9c2e9643724bff08a395473a477667aec4e229a5aea874ce152757ab410cb2df6f556832931c89b62d201b3d84114eaeda7dc15aec6bd9e2e15d9db5c8ecf2910f3be721985a4aed89275987579aedccea4e8b041d550923109d49dccd7eeb71d66953390c56ca72c12b3c262f8c219186aee1)
(br 113
(pk 8 30 0x6c78b8ab6aca0490c9b31d8cd58320a9de22d53a35e22d5e63bfadcb317730154eb549e3e20b916aaf15c269cfac1d5bf3877931fe22b72bbadc015536a79e582a259a8fb51aa2fc17abef75badc5615dcc741513a47fc0ed95cef233564f372fbdb5d500d5a8cb1f4e80d791ff15a309a01a08af2c3b86618574eba875274ef7222ce0efb876d3a7afd8acce4da339e29ae5f7badcf56bbaddf78af56bbc6a8065e79e2d6d398b0aa2b9acb0e9afba9ccdbfe0955709832cf70986e2f716a585c9)
(pk 9 28 0x3a308edbab91db6a4bff1ffc775b4c15a43a1686bd58428e7fb8ed1dbf22a8ce2d39828babc2229a2d720af4644477abe20aec58f9de0aab2f68beeb5fa32e683ea690ee2f5c3692f41f274ae7fc99b51c4e82643f1052a9cd579ce3b921c72ba4bd5664e911af39926a4c76153bc2227044eba99c5f8bb48ae43339de473ff0e5aca0aa688bd5241909e996697e7138ba8d50567029af15875c9db398e454268b5b449b2505b13bc582da79e8f2cd1149f76660b049a2d2aeabb7f117b82a4d7ab2382def24d8b39270c728c26da4b30a4d7e0abd5b4c44e7634a832cf09bd5b123ff986924eb3ca709aa983273b1a5526d62436f95d784e435d87414572cce392bbad049d13645ee137c43a21169ccaa2c666572ac6726d8791dafd5c7249cb920745511727849d2bba82bb334996666555faae2ace62b598ec861527447fc8ed43b77a128934bd47bdc3210a644d9ee1)))
(br 199
(br 182
(pk 8 23 0x2588b5722ba4c5f39d24823a09a75c4717273da277d496aaee094d3b12136d5b130a4c8e893b38846084cc2f6c2a87105dce476e9dea616c48e1d21cf3d10e428db998ac1486a24e8ec8f23acd6ae113b8f97e393ef2de2771df0d7ab333223b81cbd708fee73897c70c991c72abfef71c82214e799ba7568067f7b8b10e756fdd3bdc0a459c3552d86438742bb90d857fe35110cac68915dc77fd11ca64e749a257e01fa8d7dcdd86aa0ed6c4399622ad470e65b841196ce6c4ecbff710ea222708b37)
(br 186
(pk 8 28 0xf5717553ae6a9a0f8ad76962d218aef204f444740bb130a0817dc96b3556ebdd6d8afcfe130e2e5ddd575a74237aea1143a88a312553d5fffd9e0aeee9692b348730ba76a35016ab7d9cc722609bb69d1685ed02bda131afa875dce63bba90e6767985ee21f62277fc8fed872d4f39cc8e7517dd61b1599c5d6661d76c7d7e352b9b45875fed8bdc44dc187965535ff9ae3c55bdb342b0583b129afd98ab570980ee1)
(pk 8 31 0x3bb626115c3a86eb7755fe6d7910ca557e5240b2bdebdce10af2c929603568ed2abb55689064879e72b2abca0f9ccd64ea8afce3fe35363fe864b3629d2e032a21d7f6c4ea9340d7ab23b4aed045761678c22b8eda5865f8b21e756c4dc61bbbfc4c2221b925a752a2baec262b07ce7b42e955d86c7616133983e2b5ec910dc5b4d5242c4798715692bf83aae0393acf09825065c23afb9a4c2ff40cda751ac5d3abd75e71ff755cbdcbf22cf239c2925f76c55490bf50a6b96724ca909d897abf4665888eb041d394e8eaed89d6b13a71e49db2a91cfe82eb2e3be78e69fcbafc1f4492e4a54e62b6a0b9761917dee1b4eb3c5abf1cb39d52a61c87158dc4c4e8efebfe5345576c76e55559251c12b3ce62b06426e1b3)))
(br 167
(pk 0 0 0x0)
(br 206
(br 116
(pk 7 23 0x2f4a695ddc361d82ebdd60b96eab1f1dd9c8769a25ee15d2c8875161b7bec475732885857f71d87486d891cdc21e19799bb4c4cf71c8bcf208dd2a3b29c8e133b90dead496f98b5d549b4cc4086559437670ea9a8c86dee733561)
(br 151
(pk 4 8 0xccc59abfc864709b332eb3)
(br 172
(pk 9 28 0xb9db4155322eb66bdd2afb256fc94deea6a4cf39b8e11d1acecb422ce43b47c8e186ea2ea2e9c6eeed1f4ca4dd530c890ee42a08b0dd458224a6ef077726af7b348e228c1aae4377553565238722c1f412b90e95734ef1c8e9a855d549bdd841dfaab2b0cc2156bb46a4391a27c857d31842d384f2a306de730c5abdbf3c7f54761d72779dc6190eabdcdb348836ea84bc857fc957f9e70b1ced0e8576a751d53aad526c7df7b85ee37599d43a66661c5a36b6b77f919a9afe66ed9d43aeed33ef333377f9d5c82a957345882d4ee724684bfcaf0d4dceeff2e55e46ce4a63930d7ee38ccd7e952533fe02930b09bb47540cf3b1c3a43d76edd11442dc86bc6e1b76cef0cafb755030ea4c2a3982957bb082b8e16b33bca7f30929a88ba09dc1c0d5bb96c1556da15d1c063a9abfdefb11c2396a2ea6baa3b0b61c9)
(pk 7 29 0x166b4aaed4487448069375476b33622a1185df9711aec761b009eae63905d5eb31da9ac7dd43bacdc8ee165fa7036e4741bf217e8c035985af33aaaf3719a31e177723ce4ef6d223bcefeed32af3bbec55af359ba71d877b90e9e7699cc5ad89d4034a8ec5b330d9ade5575eb385a8e5fc9074bd199c1c8b47dd3acd1de9a1b8ca3b2e335ed945c91d2566d430f447787bfce1))))
(pk 7 32 0x6bc4e7fc8679e89cdf61b5d9de7515db17a8ec2a81b487457b1f49b4d661ede19cb1f15e5fe530af8ffed33ab624a95e588ee71859d9e362ebee0ae44187c5eb4d15e6715afdd443547df7b9175db1f064e60191b68b1ca5c9)))))
(br 185
(br 73
(br 105
(pk 2 1 0x1757cb)
(br 127
(pk 8 29 0x2ae93308e68e55f698c2bdcf8857c799c2928e6f386aec4c33926696f29e7678ec57d311c7486c7c70f5b85bc8572af3b6c6f285bef722ebb398012231e891c8b42d9cf2ed19c5761aab449cc4c7e12b9ca73d30773dde7926c260bf9518122b7caedb5cd7dc230a395b665da891d485ae5698e62d930eb3ffcbb1fdc5cdf5ef293663ed7ab62728d59c3af9e5bb1ca2aabcbb23e3b070a93b6639d3a36c689debb33dabc7626e4f2e3efbd5a048066c4763a55fa4d8b9986570e54bd5a6f56448a4b8cd23d8661da988dc244e66b311cb55e09ce126c8d57bb60afe2f29cde6f476cae928748b5)
(pk 8 41 0x353da46436accd57d10d88d2c30b5266abd7a86e10d5c9ce2a16fb663b5d1e6fbc08f10ca8f367a79e8a06d7cc33509c7679e5f91ade63ff69aa1ae185436578c2ea7cd2c93acc8ce12b8dad4db09bacc73ce4330a067577875352d598eeb438ff9d65e3e30888e82bb55991af316b1f0e80ce22bd57933735761b17599d4c38c0908c982bbae98d5cc23f66704df12671b930bef0245ac7ce6462c1fee46ad13bd26fbe2d308daaaf09ad315e779163fea1cbabd4361356b5c0369acc269840939b187527a4779b48c328bb1812bcc6a9deeb709bef15e7f49ab5ea4948ffdeac4b3a86c571d9dee133a381db2baf58c274b72ebd1909b9af26a2bc5ac7c364749875d7621c722f52799c2e9cc2778123b632baf36921a06bb6c4f39cc75d3f71c2f2f7cf)))
(br 105
(pk 6 21 0x1dfb1385c4b5ead794ef30e4a6d4363f2cd4db67386538a96a3bc582d2c7496f383ae661e98eff7)
(br 87
(pk 8 26 0x12c86d4cfe2e2f98e6dff92c57f1720d89badcef7a8ae7f8b3768b3aa6b3536fbc8c57a064816172c7c032cbb17a89972c6674942acf426b1f00d033bfc877a923a5a64c726d85c85566d700c2b4f33852509bf87e97ea39e23be9c2cf457c998ffb9ea3a4b753ef1cba62c16661fc27e1992375b98fef38b87e855a2fbe585a2a67b12751c2ef7201ab424d2d2a613481fb616a38ae3ffc8eb502a6d42a7fe47f13ab5f00cef199ed966d930eb5c2a7d470a7eb1f599de75f50be968cce1db75f71a7c5c26d4b363de503713afde0a9ba8b369fe23f254ce226f7339de930ab5c3a57911c46ae6cd1cfd7b9b51cfe2af15c5ae50cbfd3678558c3ad8e9)
(pk 8 38 0x709b5ea44096988f1f7db491c7aa35562acf52a6a57a61d99b533b681ab52cb57999d2b6f56fbd45ae16bc9b084a495462bda3b693917590c23a7c4c70b406fb0242fb4d5a3571b48442d468e169c243c7ce2c2119ded4cc3b33511595308c6522d2539db3d75ce100c77e82ffe91b8eed8ad2deaccc70bbc8985edb1f2b9feea0e9a9b84578b026bf2d5e6430258d030b3859ce215c74e53a85fb9f73c7a9114afc5344c3bef15c33a3cf2eb19c0e5cfe6376c2ffde8c292d23ccd013d3b63b156a4f531c5f40d558c8661c8f31e39ff0b4fd1f753674a22ca2ea3fe8f1ca22b98e4788984e540d7ff605b3a1b7d99d8df43a6d52fb8936839872923708e28c477ab31ceafb2abe3cb67b9))))
(br 102
(pk 8 26 0x4b41c0a8df58fb1bfd0317da9877fc36f9d8fb8e01bc9defbc3ad4c571b472574ccb0245f08f90d9ff44ffd4c27376784db8edb2cdba9b1f2936f931f721d6a1dcaece1df0f1af73a677543affc611517bb5375551545626ab8037dfc4e3bcaa9bef69b083fdcaaa4ac7c9d0ebef2976c87711b99d8c03d89999c7277ef6a6666ceaaf21ccf242a91dee135af9de018ab25e59d0e9dd8df79e60e79e23b697c759aaf69a18b355e6a799dc79a9e1e55e8f69aae46e3a64c2b282701acd6bedb)
(br 105
(pk 7 37 0x2fcd659afbce48709b49b6437a949db310215333431e45011cde90f15c872ab47a24732d66d76c5998069d479a4d4d413331ccbda71d05186d97696c4e575a9a725529d26d6359689d57b5259586c72ce19c562b94e35edaabd1243b91623110a0bd31c5ea556662bcd59491bf0b97deeaab5aef2019deee05f7)
(br 199
(br 113
(pk 7 19 0x27417d0e0b374646aa8df9adc4563d5e53a2b114b7511c99d53a67168ab2c2dd6a237231ff8e6b7abaa5718d36f26be8d190a510ae78d7823a4b2929c8c2d44576b8065549a9abcc560088c2ed1ea4d91ff)
(pk 9 31 0x84394163e6746b2ab4dd26fc2055b7c784d413aa52e216bffd42dad210d5d6c99feed88c269854d498cd3b6eb7d8b1f7dff4a29d148b0c3f7824b3718216755a8e639c6ccc6ff08e5a6110b6fd0af045f274a71ca3290b454db0b653025c5ea135d54d8296a16468cd44ae20456e67678c78ad8f93a9321de57e0a54c29ae4d5ea9b0993ae2c6820a93667a5d454d8f8acd667363c147535933465cd4f315d8d79baa392d2ff698ecf56855030d4a6f1a2e6afcce7515d9e33e3e04bef35ab4dcf275339ac56bd4659e550515d7eda81a598eeaab42a04fe131ec4268d57ee68ae13409359d456cf7555a4eb4c149f1c7df20af5694115c2c7482037b91237368d6937de66bdf8ec7cebd7cf84ea9d6fc7d452d8f38ec74138e3a71d263e8e6d4646b120a469d0ae210ddc70ea3479c71b8ed8d5195ef578f3dd498e71c749b1aed498a86e135e684874873a82b1f274c76d0186e2dff2fc3b654d7aeb099ca4f37343a37158bacda98f2238e4526824ebdcea160aff153d7))
(br 123
(pk 6 20 0x17ef2a686f9e90b62a6936c255e9e6799935b923bdb144558cb2d9a23ec5af2c514bd8c0c96738f8125fe98a4741b9eb66f949b5c9b2211773ce79b175)
(pk 9 30 0x1c71aa8c8e0ae86abd8d55bad12bd6d31a8b4957d56d700c77b4c16c4a44c72d6219dfe7e857f711ce64c00c73e44d8fb6bb874a68e5a599aaf5355aa81894c63d19449ade5734ee26ce0ddb6e3874e48e92b1f2233cb0d3ee279e390afe5a2674e5372900db5f7f98202ba1fcaaf31cdc9b6bcb5e615d074812233928b6cc38c4613168d85763354f504d46776d932cd8da51c15fcb1b491c5e1e5b9499871f0e45a57170d93323a3255f09a8190f30be84c38f2d19dc3652335a6259ca2da613b9199d0c3d7e8b5cec4025c76323fe177821a0b1f72aad8ff09df4c3ffd6984cef9f7e19cee7afd756fc2bfb630e7b1f1682a77d2019a48874585345e94480928e37deeb77731f35190db3d8fb5c2601817a58c10e93b696ee0bb363e10e66d725a880e0809932920fb984228e289b8ae8caf5cd0da4ac6c7defb175077b68ae8db1370888c43f26efc22972abdae3b78ded8127aec58f887a7e98fa0a3855ebd1772f2c7daff60e38e2a779c98e7f38eceb1985aed2abdb1960dc8984759e21bab5))))))))))),
(br 127
(br 108
(br 166
(pk 9 35 0x81bfa367b6aa0e33587a2af4d5b9b26cc75d04a389de17d50cef588e4ae2ba49e84ccd9b3891075bc27b78c2e7715d19d66dece27bf1e27ca14f755d627d5dfabccc9b5e98e5fdd9912a3f4ca3da7591b962438f071e7bcccf6abce2a2393d23baa83875e5cdb88fc19388ca4d87e4774a219574250558f2681ccd0bfc2c4493af33924dccd075121baa1d5d7de4779356e2195ae4d98e76c558256d4fd564993229cbd931523a32e7b60acfab50331e09fe3f2d79e724d186c78fd84e52d7bff3318e935fa3cce445030cc55baaa1bad62c49f413385dc3a063f6d791949b6b9274259c57cce42cd62ac2a49e664f3ad264d9133ebcce6818dd423b156aad1926e5f518e1c79575d95a21339357a573363367621baccd8d823f7af78c776cbf06cde87665fb58e70ccfc51e223e3f156aba2e663d4250cc2af9b3318f16ab027157f9db3f84d74b89d358aee2333fbd123b359c3b36156e67de8621c654d51044572c5fe131ba24f3b6a91d1536153339f285855ae23bfc78d6cd9ceb5e4f9be099fe4a23f27d0ce48ef20ac11735ed0d6f3befeb4709)
(br 84
(pk 7 19 0x57d10ea85e45d32a118d121e610e7a3184acca22a671fc192ac7333854e507331327261166f0ed532893fd640e84f7bca7926823b1140d8cef26eb450e66e5463ae88b8ca0661dccf5302175cf91a7aeb1b89cad27eca6d7)
(br 110
(pk 7 25 0x5544d5f3efad09d857a134f6fbc5c07e8426bb62a93d43cc7ef6c50f3a9909a09d2778f2864a4d82ba98ec5c8476f9b054cc2137ad0361e92b0e75f93373e7582a578244bbc3aca610854ccded05e3c2b2fae04ec2d6055e3d54d2556b5c7e16ff9f4810051941cc735ed)
(br 62
(pk 8 25 0xef4c9acf69339c3ba13946239471de6124e84e73d0c7c82cefad2126b2fc4458ce50526265844e516f7540ff900eef387289ba849f01eb4f38af8ef313945519cea4d9c23152658446cecf456d2eabc926b1a4a30a38999323b3d41c6eea9102a7b2bd9ef11de2c17470433e8a338de98446e6178a3f4b2a99ed9c37733e054e5129a0e677cd195c41499cd859ee222d799b53)
(br 178
(pk 5 18 0x5ea84a3d63161e0c9bce50b2cf4bc788d4e59ea663b8f716662e6ad01)
(br 78
(pk 6 20 0x27d043a71e0c8cc72dd0aeab4b1db84a28eb99e2779ca2b8f6d692a12c67391c6b82eab4989475db8098e0c6591da532ad3b1ac9b6350bfd124702e4a3a9f5d20913d87f7b67b3)
(br 222
(pk 8 25 0x1ca26d0f3727341dc4d589b49a7d145472db9990f3cf576d4dc48ed2bf7283e9515bc79cc162446879b4b88b208168d369307c6643cc651eee3cc390f3638578a1461d634d9d515213e3c32ae3cf6bf3adb6026f35661cc76971a23952de3c170939b31842b0c56649a39433218f55362addb11e1231d8769453b1d6f8d3ee2ce11a1332895c78651cf937b4b332123af1e220ebd9877131c55d53)
(br 230
(pk 7 25 0x1ce9c78ac12bfd75422ab3239267b4f9de1d2f7c91257c51f2fd7b09056cc30c49def9afdf78753e849889bcf0e77976ce5189d8320ec74a19f16471568c3ba272b6bef755042bc4a2228fa128a2ac1946d293d4f93e2c32d687cd1f949eb4a5455b3329d895871ce73a2ac7154d367b67154ecdab71)
(br 194
(pk 7 18 0x81b33138edabe6af97064c9a1370f303ccc9b091ce7b2bd1954e7caa6329ca0ab18f7261d1731d3f75c42bae874879a335661dc4a04acfbd03509fce541cc3b330e6a99ca2a194d598ee271e3a74d9bfc788d74c390f356639c9fdc4a0727)
(pk 9 30 0x3c214257985c8b8e4a13b395448e5e91f18329b1cdd0d6a30e7a11141163bd5a9963f1e499c91c5dd3b2690393d0f7a6e0e1278c2d3e8cf6ce19482058ee8a0a7cc27791239eca4f30b39755f7a0a7de3cfee515f319ede6a9a30cad4c5477dc78892064db191c55b94649e9733b2986578f427271ce1ce84d08c2a10aab71927a51f1560ca36a62ef1eb8f4fdd356e2232f4bab5f361e19457c4dbe68ac3c5f89e88f2719a2ada983293d6971666c38e454cc26b495034141d7a73ab53650dd19c5940bb605936f28d075d4f940b94233da7d07ad28f8f9aadde133478556ed58ad46a715624d197357d14e529d878bb0e3c2c724d5b998657178fc4a04ec21d1320f32f35ea361e01e6ed988afb530648ed29b312bc226f2718c2ae7ad0546508e7d4426a1273b334141cded21d16136c68d459984d076923ed0e9d1bb6ad78f64e0ca4f455b5361c6742ac71261d3dab53e8d4456194c7ba396adc602308c326ccc1350733b12fc2416b19d471582bf7a64deb28fe47156d4ca75c7b0f631ce6742d205556e973e0ac0c1dc6ccfc84763479393e3284661d37894156acc77138f))))))))))
(br 143
(br 174
(pk 9 26 0x13e79bd1711279caec87bca1307c5759b5f6b83c2ad2d1fe12c2da22456972392b705be5053c570ae6a88a5722bf8b1e215e5e7d873d5660f84d48c3b8a29cc86aadf68cbd5ef0ec3fb321af7f08b331f070aed7c197cec3cedbeca5076d7089ead6b916cd0933ac68901f61d662be910963fa8d5885097f2ab35661efc89731c83a9ee11c2a44143f12247f31e5ce29330a08ae18f7b6d838f57ffbeb1f38a598b93e0889ec4372892feca27bf87bd3deb5a41612397b8c2e5890f8bed182d471dbef499078821ad71291c7b5c3a15e0b0b187e5c46091e77088c95e4435657a798cc2e4425aaaca41d38f27bace5667c2cf43b8a5695a0971f1e796c78578ecfc2acad8ccf4762acbbef9f0843b2e2b93f5315b66bc90e72528480c9690e53c5af836436adfc2e7850727e9148ba09077223b438f3fa0ff603e4208c1f3d312c648d54c2bdab598a5cc2d4303e76218e90e4fa786ae0eaa6e43921e0e829f0f432b8470a0fd8a4e69f1c25afb2193c3a723ffbc21c7ea8f)
(br 186
(pk 9 26 0x17613004f3ab4fe2ac6018bbcc4acc465a44fe12f50c157e056257e43ff8fe2d47042fe0491df666846f6f282334748a49bfb8b5c86048fd7efb0ed09047b61424e69507ca12d0ab61c56508cd937924ef98c37e59fd95c334886a8746b2e9e275ca464d662be84afc3df3ac7c5328a3d971db43a4afc28de46695a50926ce84d5f8a8f68749409611195bef3ca787395d2684a0e6adf85d791c12bc838fe5d83eeb3fb95d78122750cd5962d4c01e930e3f6120f15c89d708a41ab0722c60a2b358b8fcfbc5d8cefbb0ebdcc1d3c9311912bcbb3347286717d93de4e48657087a9ae53a38512fc2a17daa993c86c643c6493cf225f7bdb50b3c0939498e854cf6d0e3360fa90470becff7e7aa7badd423860e21df7baf07d76bd233594b92293d5ad4c8e8cb18ae72b8850ab112795e1565c43afe244385e0f93ef16b8987005207db1c215e77914811562304bdb30bef23b1ffed05746414e8f61b6a6fbd7e2e3190f09823d9fa842bc995e15e864af582e8c3e2757e561f80e4676d42eb7dfb44629c8cafbd0e91c717b708562b90455fa88eae394fcabde857d4d43f609d524f2662b2be288c7f0dbef4eb5306cfd7a232b3fc561fcf00243b99f)
(br 198
(pk 9 27 0x76fb6ba3da98ff5e95802e503ebd00486fe723f91ab54f38014172a742bda448983b479f8434edf83a46413bbb2b40fa1a7d7afb1fd9886dba43b5993ae62188eb53c9f713bdf3279777e1d2fc8b49766a9c8b32d7b3995ca4221cac376733f87dd64e8fca14601bd845268fe0191a3847aa709fe9b5e63dbbcad438fff7975c8ae0eeb4a47e43b89c3049e309ced36e96b01546f2a022ac337f04c61cffebcd3869efc573afa692670a915b66e4ee5758a5c451f1cf5a7f6b8ce8cd010aa3c0ca01c99c2d71598e1918e1b6acb35ced9955acf5320937a447b4a781f23db2a21c297bbac64e93256e44ed2eff88c577783b2510e7231f7e05780c1d362b12774036338a745649c1494cf50e3dfb6ff2bc6743b3e72be7aeb9f10eba4f41cf044af995bb98d593c4db3ba985588f2bf9423cafa4e2d2da895564793cfc3af1d8af5aa827213b40b0926bc93d9e4db688b597)
(br 166
(pk 7 24 0x1fc01d1c25b5760fb5cab0e9072d07dd622778d8f7310e5799e9cd07e215c8d75ecbf9f04c46e60f99e95e826bbd90e9f0abff930d7aee7971128e323f8cc39d9a278d83e38f20be13560e8cd6204a01803f50551b6a2489e22bb94453946f9d089c94e8923d74fc1b639761bb307bba5ce47c38adc9b6d7dead7a9e7413942768100566736b)
(br 182
(pk 8 28 0xf712f6c563d1890fd57505d7afce476893328c5ca49b58f3bd9afe31ccc9652f0900fd391228f8e517398ecc457c8cc56741e96714f53881312e18824c3962395e763e6c04bd4622be7099d4786b35eda2fe128783d23fed2abbfbc7def6c3dfde84812a1991e80e0f4a25202ce9c22be5599e28fa32b2912761db9b191ee75751c10772e7a4721c6abef01a84f5708e1b347b2399d47bec57f885cd64344de813fa812e2f2bfab4f290c09a1c1c0156accfe1f93c15cc6d2e82bb16a1caace6f785586d76709aa17890ab79c892773c43c9f4e8ae956d5d9583a7b4ac644371fb0c8012feec7e2b9cc76174309cd61f)
(pk 8 26 0x760323c1ca1d5615dc23b849cc9ed2448640653d12564253a36a18eefc4f10f820f9adb5126947972e934481f0a9d82b9eb9b00774ba7ea131c83aef3a00dab1fc03275f30073c1d8032ecf55cc3d567bc8e2b9fc0123e285d75408d599a2785aa739424321ab1b07ce48761e930aae8fc765389fa4af80328119884c50acae3f2741f5db847315c7f191c23fdd6b1ea9f5a556018e15d1d90c66baf2b5fa54d618b94f52e16a383afe38587287a756ea76633a13709199ab14e19693f8ab398bde886439667f6d2b75e891562cf5f70b0f0f4e61fb5966b10fc73eae54cb88877a065ece2a779fb))))))
(br 136
(br 161
(pk 9 25 0x8de643a06e6c70a6cc241e9a8f375b827a79c4f6aad0aa7c5798e2e29b07bf1b9f56335ed8af9eb3e578a5e595149565f9334ab533fbca61f0f7586f204957089390e561ab52c7148573f5793e04cb9b9c2ef087bf14bbdac2b1c2ef2981955b533945de53bc9392b7e24e26abdac123276c2befd205127798f8c2b38472bb615b188d5e77af52dd78ae15c3e15a78eda93593a1db3f006d8f4b75e21f193a5c76c9e21cba27ca0af15bb696417097a5c2bd0dd629f1e63a023b6330af61c42694fbf1e527427a2b8d77e778ad18425ce57904ab0ab75e4307d7bd677a7d8c84b1cebabceb31e4f4728bc0c3ffbc3570740c89578072c3b6e511f3ce61cb107c27064868955e967f4f812f5479bad1b57255e2d1c7acaf2739363f50b1812891db019c2468e0b45c9b6bab612eb00470d5e77a249e9514095912c71c956f28c9e7185)
(br 175
(pk 8 30 0x2a617b7591cce70936c6f524d1086e03084c2708567c89e86c6bc7b16537c82faa757db3adde51229284757957f926c030aa847ec631d1c39dae01bdc2476424bf4fd5e5152514655e1f1db9012f2c60f575a129a39849b24d438ef265c91157b91759ab42a15f521949b6b81217ea928478a22a25af0553e22d4e64d4cec902e5eae11e67c9342bd57b900663a39c2d2928893756e5a7920e1f4b1d8bbaa3a7a8ceed9fc0323666d4c426b00661c42b3232e0ae93e62eb311f15e0fd5e70c98d646e501f930e98e3b237b61d8b39958ed9425672b336a66a75789d2e0ae90749d2c41200f1dd9015991cb301936f23b644228c47d511fa9267608968f732a4abd3cf6cac464233854584dcb7081d3b30859ec5a1994a4a22e595)
(br 182
(pk 8 24 0x1d682721609407054af67faba74489d211d8e757803e74354e6cd208887476b362501e0e76c6c78b4ed8ad8b54fab44a4a5c39f5384768393c8e7b3b7421683e4aa9425491de5d47c56ef2d104a02413a203a5501aacfe39929a4c1af17579ac5633a1b84f415c82b1c34219794f1d686424acf5abecc27d082ba1721af16d7c51f75445043af247032097a9ea4330e4756a4c8416fa854c384c8793d7a99025c3999d628941f2f140c8f1f09f52840e2b359db254070a8ed84217f17478861da4a23eed8026b3e63b65ce68935afe12425126b612ec569d2fcfcb11cc2773658948204d60086c073ce89384ed9ef01366a94c8e41e86ab149ad55903890045799876fee506bd2742ccc019c2818af4f8e115f4a680987675661c25a51f55e473aa39cb7c9559702f5cb)
(br 189
(pk 8 25 0x2ab00c9e70baca4abd9a0ec3c7ebd3d83e81bd6af290aa090e2118684563d8280c55e8749ce139c526415f55e970bbd51e59845b3f5aacf6e9cce93ca7d4ced8f6479eb06b459bb605abcabc86581487a4ae500f89d6bc5c999a9e704dca04f40ed025155f191dbcf338ac76c2796791d212216ba3cabcabceefca127a742d33e0aa99cb6605b149d598ed273b6bd2c407395489e5ec5289f98e89390e8b97e7fabcabcad2fae7c424177b896121c55b331088782474945616bd6af333d7184589e3ba40ddf89f45cd93cce51cae12741deb213f8482d2c720742c619d83f90ba38d5bc8b88fa49e6eb5087658c727ab5e54215394036a6429b)
(pk 8 28 0x4b12ddb4531dae4e866e522d5eccd66aac76e84b8f59aafad23c636745447a91db55e5247acd2cb82a67b87d479498fc032d17d4d0159a12557421dbae09876b9485fabea4f93e3aeaf217375593ca4ea93d666665aa170c5167ea7a95a89665eae76ca1187675ca1ca894a2faa24f7a850129ce753ced962ab984e5e9c17ccd4215b94e9ecc675db630ca2a42470f6680afcb14175c1c76ca4e541cb126cd5884a711187abeb48a2ef541d1e3941d2262280e376af8ad453f99af52c5027a8b57e10e9024e63d68b1eab1ab4f7945d2c03955f590f5ebca512d5e278a8bd76e024b8483372883b957a61cb153816df81355a59876909df30a93c5d016af907848cd29d42729ce1289e6ac4dfad99ae8f7f)))))
(br 164
(br 174
(br 59
(pk 7 27 0xd4e090e6131cdef523d76f0ed7212e10ae8e1fcb4d782bc190266643da3bc27e50be1e39354ba4404801709b9ebd504d9c2c6752a2eda2bdeaf6c2698e613bc8e384885bef56ff9fe226d72146f35f2d024c39193d5af63bc145649cba63b5ef0e9f4248ef51d1871be9)
(br 45
(pk 7 19 0x778b07e363a2bc733b4a83a470a675684c07cb4ef72da7b67321db43b3729598322bc5ce5f791c722ffcce8e2bdcea0e46724f3bc2dad3843a3bc1216f90b5744d04c570e8fc6ef28ece6888fa5ecbd279ece457aeb4b6911ab1c2090251d0b7d55a72d269fbc70cb1ed9c13f209ed1ab03)
(pk 9 28 0x129884c756bd49b6d754567304de575493ffd9ac4a43bf83e2e3f3aaf5b311eb319459a3cfea52c025eb9e875e575b809f22b754e62cdeeb48c7fd656851e7d45c7ac10c8abd7c2ebda9709ea0e89353d66e11156a5e663d9ae6ad3cd71d075c239ea8428e048930eca83e04bbc933df91ec5c1f512790352de754379f30bfc2c476849a71e18738f709fe35526d73859990936ad085ecc70c3b1d1d2cf51ca6d0338518129c91c8809109c89b708288b698f7a56919077098e53d7956fab5d3cb6644f41c8e8238f0252f4867493451139f2d690b7d4de2b54ef1317da2533d7aa30bab7479c27e49509a8c9919b4f398723e09a1219accfebc39bc8fe63ce3f6deb1e51359bace6355334b3cad60321f0fcb949fc13b31c27b4f790ba18595c0eca8577b2d7bd4442dda7216fbc287b0987c192e95d2d090b4edf3495d56667f03f2a0a465e718707cfcdecf4d)))
(br 166
(pk 8 26 0x7f9f35d2d2d79bdb54205dd7fa8e775f3aac5772836f3827d600cfcc4a4ae667bc76135e8fc8fab8f5736d274264cae11421baaccebb6d5100847ce509932d98ebabb6a88fcaf89d678ddb5451f7f1c20b5cd18e65701cf9f5873461bcccb31396663c954788cb843d3e7ba11687ab24e2e03898878ae994f51189bf88c9b23c2730be67f33a7c5c87558031cd09c3263331c2862bad79bc5c8f3f04ca257da193d8aecf1f0e47d0321e09e880e21e10dcd18f7e6619baa1391e7e2328c196f0065c01a4e3c7f58b9cc252e8f63f5d174121f19bd166a324e23247dcd7a2e558433f638e663dd78276604afe2844ce6eb1b02d46e61304f46bc47dabe79cc721e6f511b80eb33f8bbae5456ab3dd7b4089c076af9275ebac678c803733d6ccfff3055acdc40a19d9073fb3323db09)
(br 182
(pk 9 21 0x9f21b3c56fbfe62534aa0e16a8894ce56d21e995ec0c13d2cdccb3daa6b1ecd0277947c56136d513ecea1e22b373a0dca8e1f5672f41eaf4bdeb01803ea97adeda728ce5e87bf31428f321573a422f59e02839f3f52ac156cef98b4867ad16d59b919c2247599fdd74241ea894cebf510cf61600ecc23fd6ff2d1cede5982a54262acf661d32a12e3c123ce2ae1395b4b337ccc34e20e35b87d4849c3ce8e136b7210578b1ba5c073307b743de6634e1682e7024df094b7ce0df332acfab38599532bada04d9a066f3a5aec7e8c86e27359cdca479ea677f083fa80d360a3e3df9d561562b0ab952567c47c266657f1c24a661c0727f6a79ea933844342386ab15651674732b1ece1c255e968e17380e50a4d66936fc2374fb38e1279a84034987507666731c283bd8247083eccd667f75aab39c5661338b026eb754fff3556b33380ee4478de2d73673bf08ae4d80383b84cf2b2ae558e59d7a9e498ef827b0b27d686bf686479438268395886ebc27398ac26426e91e6555826849cc15251abea1aa8484c569d3cbd7ca00655a648089bca0933282730ee72630e4cc952b15d764ea4ada6e10937fe424077aa3cb375b597)
(pk 9 26 0x356849664fb9ba152ccd5cb25a4e3aded82dd410a88493970d3b94d4d2c7a2870f405261e99e8498f839261fa650c9ea4ccfa128ca4ded93ef66b0e8860911ccc4339d2098ac441576961635e3915da394b41fc9998190332d51dd9b6bcf08858787e218430743d999de67487509cc0609496aa3974126a73e1fb3362537bc874ef115d806f6424723bd4d0723df35c7b12825992cdac61d443f09c5ed0a8fa1843093c25d2be2ade4ce91e59095d79bd10750d985a8e6b7933af54f85a4204b6a6536e12ccd6675db6a8a59ca838ab066192b9fc709584d4d5090773ea00e08558787a15d68c3e93d6643f1d01f2b7f309677a5dca99c168062673465053e432e21ed002f66a6dad6f22ac2b794f399d9e13acce615bf90c617386161f0f14270fa9aa7a90ea12bc130067c2b265790eb6a8ab0a987359eae102b7a74a29f11f1fa54994f52b6d15f359ffaf334f))))
(br 178
(br 59
(pk 9 25 0xd4dc2224ff14cb18465a031eae18c8a50f10f1d0bbd835fea0cbc6088f315fe76a661d6509c2b88ae8446508d5f8ad7944330aeb12773335328f12be17472ab6a6479012e9915f00e465fa3c331a75200dce7dd091dfe3d5c8b207746388f4721ce4033899a440185b876800ad78ae3557426baa22bf666d4d661d35de927a039ac2d2e55e6b396a670ed27e1feb0970bec9b0246aae98e7aa3d204e750a64cec3d7a5206e7d3cedba7239edbc1d80d4d3941df66ac9b3337da188af574c700670af76857d7afb671f6a39959998f42281abc43a6544d62e64ee159aafc3ce27ce851e58a71d8ccd9d4bf9b271c355ae918768e33a3b928ceb268cebe138f3a35dfacc5fb337df174fa98b8f9b857e3b1723f53d4d638f23c8d664352e5285c472030e9037b358424d8061d2b904f68e21f9d0069e26cacabc32b1aca048d526c3bea27e7e9)
(br 73
(pk 9 25 0xe501949e52ebd0cf6bde56a60f8122d598ec8f0bbb623bcaebabc9e59b85570ec150c5229e27ab533b652e45cc6abc046de3fe3b27d11db29064674e52e7093dec4c15c5560355ef5722af43984e5ea0193e08985874f7a463842ccc33404e5173d4064f38b85571344b0e14d121b3d3ef2828a769753a61c19d5e7155e8f279c44fdba459f14c812d7d74cea849b27b870f1450c1f1d80e138a3e76d662be6b448868f462cc5f499d6a647b883331eaf0246a1d5edd20cf9ec01b9c6d519806a484b5328b5b940f56f7f62af838853cbd3ef6beaadca739c94aaeb35093d076d5d26dc21cf8a251a9c003cceab51c3cce83e79de559b533b661eb3abc8e58268b8f6708b95cbae5666356b18ed8f1db17e9c2e9b0aff528ff857a1d3e7ad085c876f06a886afd2286ecb3d52ce50651c993296ea90d0939b0f7a9abf5708857f5054798ec9d219c5cc43c3ce75af25b792f3311ff78deea9767)
(pk 9 31 0x197d748e45c067385d49ec47cf9a70f0c721473d403ba109ce3d80dab2ab14a7d7a28f90d03357c48f2386539eae14407c75317406093d45d3601ce57aaac8f967a92777ece2694945a7b4f8ae031d0e5a6ab1875393fc4e741e639e4c1c95301fde33b1c8f19a17372e824fb7b0063323c0472f991eb35eaaac72eb39a4cf6a48e04a3076d8723c3a77bef727b32698e9f10af48d3c01acd14b6bef61e01874f693239d523c4719f6f36b63cd4cae59b749b6be4f7095591a94df63ece1e745a677ccb115f33598ceea66a68f2cd9936a95f74e7df12cdc5ab0e5ccfec57d57599362b918037098ee4ef37bfc3a9f329dd40d26e22247fa9879a980799a9c2cd45b65ed533a47a94cc715f76cb300d5711fb5fe6f0b11e6aa069333a9f39c9b11384ed8127b61e470c8eb7283a6b719a6ac73559ea3a709328f5d040803cccedb0f239ece552132e43b559ed26f5714bd20478660e00dc29f231d9db3bdc8127b4fa141)))
(br 97
(pk 0 0 0x0)
(br 185
(br 73
(pk 9 26 0x36bc2a2199620088f9acdb7aceeb3ac0e6f3ce4cc27795b49533d6be89b6f5182e8e0236a3d666697ac3b48d6e519d7afd85eecbbd4c72cb086194a9ab1a4a47790e9ec52a326d2967295c14e13e2936a61935a5b84fb55c2795f533f94aab75b68957ceaebd7945746d219a5c79cd57b123ced67abace50aee249e7c8c73b49fff3ff3e88e1bb0cd4f9a9e6ab0b97999a9a598733af2671094ed249c5584c8cec8900352b3ab8785493c1941c00d9a3c0651e8c066891bf89fe2996ace2add4c52897286f16dd1feab5a76813bdfe6ad25c44a7c5799da33393bb19e93ce5ed12bcc8de56937bef24d3bc44ebf68c22726c732a60edce4d9e0d5ba2eced64985dca179f110b6d928e51db3d26bd28b8b999de513fc4ae4db85db264bae6da2b962b3352f59c260ca09f13b6f99c93c327aebe7a95f238e667156bb356be1eccc2127b888f83bd587d68b321bd9cc27a4167aa78ed75b4e57b44ccc49dd66b3217da7359ea60b96ab415d7abb385e52d2ac4cfac2fb51871e156c3deb077bc7269cc4ac1c71f668f52254af2eaf)
(br 80
(pk 8 27 0x1fc22ff4f93677b0f55d9ec98848f5a297d88fcef15d8647f2ac3ad4cff4f39033a4e1057523b5da89acfe33a5375ca5d31d122b59ad2aadf0853c4e16ac1de432d3cbf78572b6d40dcb8874f2c98ce363b5d9ad32d272fa9a47a899b54ae4f55c89da3eeab7f27f0fa20399ccf3fa90ae363b7665115f59c584e6636b1eb127aa9279cac4f49986cabb84e2574615918a4abbbccc351ee7f3327fed7e1afaacc71dcb)
(pk 9 31 0x1ec8e13c7b5a33b7a22519de2151141c3a72c3c6691d1e0cd75e5723f5311f5711bf82be6615757b5655ee2d4eab2ecaadec28964a5c5fd5e7fd25a130bdd1ca7dd67f75e39bb15cd48ebf09ed1edac4633a0311207c48e639ce1621d5616fdae8ee58c38d6ab00ccceae0cbc400a193621972f6e9f7f842bcb226af333d2697d58737f31e3ce6be573faebd51e333893d6af174639351bc5713da61e58a02aaefc76c0bdaf5abce713f5d749b36a30ea5ffd111b88baecd639dafc25e8de9fa98e399bfd271bc9e3b24ebb35b6fa85facd4c5dea217d5999e910c5dfe03afcbbd798f118de4261cd6d72c5d6d28f1acb139ae6d219cd895f7afc8d204031d9b45f13895c2a4f6be83936e10b8ab3ad2a7311f16999b3f3d5fc489ee236c4bfac41789fc27cdf563b07a63c00e1e7cef401974bbb6334e131c4f31733abada1eaab2347aaf1fce25767baf11f5fae9f5631e3b7cc8f19a9)))
(pk 8 27 0x33108ec1298e47acc2a59c1ca76972470fc33f999fc19d7332e75c54a63948f1d90fea425e62c83b8bd549eb8d18a43214659a8871aae51caa5c8aae652deba4ccc57290cb19bc728b3986d9672b99f5680c41c063a4fbd45730a543b26126996125912b974e4792ecda41956b9c838845a155298ace53561a8e885f6eb74fb4ba77f9cbea9b0034749eb81935fd4030aecd2dd39cb745d1591290d99b0f33ada2ad264ccb3945738a37089341dc4e1ccc125d15c72ed6b096e7427f673b6936a2e4dae10a9ab25dd23c57ca453c4e263b3ce61321dd394a38e4470060f372bfc8f1138509736bae223e647291ea4e2d5b3a38432113db73a55aed8d246c3ced855c1c133f933ab91e3b7216e9d5a9e15c8684a24a3e56d5d8edd6ba96479ff53))))))))
(br 117
(br 159
(br 103
(pk 8 23 0x753b9f79dc4eea61c85d510f1d1d4d797fce93e61921dcead2abe35e2531aa612b8893e929986af593ebf0f932f6493d9eaef4d1dcea21a1e79e4087f9f3bf34abc2adddc7598fce69d85285d54953718998ae920ae3bbc09ddd8c9b5eae9c70183b3f03252751daaf47fa975ea2b92c63d394d49674ebd650aae1f24a9b071e5314941da057e3574a0f9edfcf566643f621e7b15bef681693ce3b855f8d5cf)
(br 91
(br 167
(pk 5 14 0x8bad14624623e433cea11af1d9272ffef535c7)
(br 197
(pk 7 24 0x77f8f0a757545d57113b6bf8c90f7de1739cab9a2337e4cd4d7343e0afea23ebdfb1d493f62729aee2af9939f10b5e5a612782a554d3ba49c2ed6f4a38fdd08571d3d4994ed8a607c11739296138b9dc29958737753401232b33b85cf)
(pk 9 29 0x21c64762b1ec01bd48d5787fc4c2cf4ea5e6ef24d734ee4fbf0ae3a230aa69c3c726488572af2ccc471221f11f1fdec3170df88c1f730779a171386ad34142b09c1628f79e07cef9a70afd24f679d5791476e60a4cced8ce96e0c9ebc7713a9622ac5c47d9c243fc3c0e11fa8a6534a69ab4a0444e3987c7e8c0cc500146edbec14cec032440e8a3b27a3cbfabc3ba53d78e4511734eef67a8acba3a8acf55ea511fda9a3b3b9fe13422291f09d4d3ce4cced962e23123c168eb890f23c634218f1c5b8231396baa4790f67a5c2dcec43508a64c84e0a194033b63b71ce118916af23c0e1292706211f3628baf43f3b3ba5443efcebd52134a14c1f0b13f3f88f330ae99957a4e15c863f23cb9d40c8e1eafb316bc5c29de8ac1f00f7e3a89987c3c65cd7e49c88579b1f2a1faaf07ced9d8f649cb5e492239d28ed9dafd9e2f0e429914eb4b43f2af310bc2431f53878ec38abcae79d7a43cb13fb9a3b5f8579109cabc45db7db881d22934a16936b2b848accca176d9d232a155e3ab335e8efaa7e3d9c2927d8078e18970b54229cb)))
(pk 8 26 0x19aa1529aa610a50bbd9e8b709afbcee5d7090dcd5e63b2af157d29845a142b8242a0af09224e88f2295df62bda05571d8fd194d16a1805a56133ae12cc4c85681274abfaa49e9a452374462b56af2af46570fbd99e8e6c2575ef3c029f0948ecc255b9d3567f3b60c8b90f07c269aa270fc0aba2bd5ecf278b73bbef09d69c01386fc73b747e10b2ac67701325c44a936152dc4ef709841f5357f252e8a628574e12d057859521e773bc1f09a05fbc2d6108c933faa523b2754d5ffa85715e3b21812e69de7721ebac614c2324bcf8874dc3acd59559b57c8c7e23e4339bef73426b3d3b90f07c9d1d815de564a8ae7b75)))
(br 214
(br 167
(pk 8 27 0x15856d28118f2c56652ba729fceda08b8569985639733bb08f591f1d6e50c0b3e0d7851736dd9ddd6e6053b2ec17ec11f9f219cc8f3c1af84832b375829bb6bc3a4a2eda11f6d75ace949fa102ad0e728536d4948fbb95c49da6881421e6545fe3b13384812916a9dd8dcad39c27f913a9460bec43cf1c277730a6ada1d9e3b78f5a718f424299c33e33e1275415d88827afb39828321568d67ce8ee2dff84d1118f0a65c4e4c94749ca2dc849d91e667f62e4cc732b6d3f08766ccca4e51f90946373bc1daaf8517b094cc3b852b0b9104ec230dd8447e13803b45db3adae131)
(br 177
(pk 8 21 0x1e507e577504a6eb9994918e7cd0871d287fda042683a9f5d73333752e8c457a122ef604ae261c5c8f404b15d49c427ac129ecae5e877489b70e78e22b3a874f6708aebb9e52918211465cdabc73bb6d10eb1bd84baa72bec2b739f1cd04e58c8e4eb34096cf88782e39ca2e8c7320cf9aa3ab3e675c23ce3f2971cb5e72dd3ef169cd15b990ef29127e249f1e7114652e6ae8b7c7394893fff04f765db0843bcaeb6668f33854a7383b416e8104fb5d6e2042fe5395d52b8331fd5e2039ebd7537)
(br 197
(pk 7 22 0x10c3f2b9ca008ab2327c867f27e1277a32897d9eef42bbce2182b98ef1567f235ed3428fde539a49edb55939e76bea15564301cff9984f9f85750e74b5323cff578561591de919433fb5f308ff57988147eabc443183b42233b3e1f10ce6cf5295)
(pk 9 31 0x13f9e056579699f3e72aecef393e7c77d853aa737fc14ecf2bd99e3b02b9311fc0a574267c48424b85da11732906f71c297029591972ab49f14dd53bcf67f2b813ad85cae667e5448272b188637a71fb2f50d9e678ac47c62e39caebce6bb3915cecdc2b18ab47672807733f075ff2a5d829c85cf67263579cd5d87c33d0cfc8d6672bca73391db6795c5ccfccc3b31112e5dca7371c07159d50124e890aef5e52c5666a63f73466390087fa4ccce515649cae1f9117a5ca8945cfcec282b87e466f0a3bcf39444eab948114c3b0f9a47e23b4ad0a6db760e9998b724e5749076ed054d0a6ba7f6d7541f1dca83a75391715eaf03e354e1cb65d72614f8fc2bcf2ee9a2afbaea6d3339f2315a5576abc0ede9716f5f0bfe1596d4d56a8287504b32b8c40ae4feef0ac860acb493e7b682d363d25b4e57343feacf9c8a9bca5700115e732bbbc9f10e86ff666fbcefa685644b379c5884e14eec3b7534d5e6ec395a466f48c61f3c235b528ae7b2eb3290baaf693f11bfeae33f5331556ebd428f))))
(br 225
(br 135
(pk 7 26 0xb59d4177bd5d6abc627a4fbee1e63983a3cc3cf99bd48696578fab7315316faaebcccc47c7e6a95c354ccddf762275e7af31cc6a9d99ffe45751fe5af13b9a735e71e72a631e21b691967cf9ca8a939e53ce49d51f027bcfaf093b8ef3c13cb760ab4395dd53993e4c984849ffb75515205763995c9f82e11d59f5dd5e169056bcc272e3bad753e3b754e5354f575a239d9f75599802bb1dbfd129d)
(br 123
(pk 7 24 0x3ca84bd4610ae4048049e773bc5ac60f89f19713d8bb73122ec7ee544ef2679e8a1720fb844ecf8439f3b3ca4eb9827057502f3414ce139b9a4796c269d48cd12896be85d79ece43bea8073ba74bd399094ebaf49cfbc5b7473666ff9e0e74efa52bc2daa60fae9efca9f27dc84d3a9c391)
(br 151
(pk 7 16 0x5d384772bc3d2c4ccc31f7a75087d6a4eb2ba2acc5276514e9998b9cccebb9090a2185afb384ed806e6c244ea6c572c4ee7f3e86a282ea8b7188535e8875b1d748b942f60ae75f57705721273b890c4fe3dd5cb138515ea0a4d85309cb6127eb4e70827ae75048739bd5449c8873b274f502504f670e5b779f0bb7a3)
(pk 9 32 0x4cc31169c79921ae93a18af39f0b9f92ae152855d8579107d455782330e66fb138b8fc6216e008bd4ce6614f39ec13dd8e53bd1333087c24af3f10e3f5dbacba741893f99999d28fc9757907d214f70f313eee494eaaf51bcc094d0e4cc2aec6ab53117345711973b6abc1701bba88a50ba51b4855f6335d790d2c8f6a67f734da62abacceda8d084cc28feb542799ec030ae68d53b91f118baaf449409870677622fb73566a276cfe3f3cfa04bb00843a9445d7e66008d524bdb9aa379f94051f90cfebb3b6a555ff6ef029de299764cca8f932a24ef1721baf5b0ee1557a4aecec1f720b64343802e476bb17398f6e124d4fc118709de575eeb07c1695d0d04964e89d430a6eb07dca242b81f7b9513ae64b223922cbabc0a09c7e0182743d12611def37214c44e69549a110afa0579aae0fa28ece745d4666a23ac5173995d5718aecb6bcc7513b9bd5))))
(br 236
(br 49
(pk 8 25 0x10c9d4acf96c872fe8974c7a9a2e82e68b60fe7c439da1baa1d970edfd45a73c2773344a327ce8b9a951fe5df7a55cd0a3b49de50b6869b5d8277aa2dff611f7999362ed2e385d457693945cd04e276b54ea0ae6af367a0a1c9f1fb8e99899ada1966ccca5f64cdfdc8f2ff92dd49e2d46445c504e6bbabc13944af10e55afdc75533ead197d84d379cca5047fb4397333330abb55e2f249fe748756dfbece62d295c38d516eaf67a39d347324922dbb2480416d28a60cef3b3ee127e09748614dd475eb2ed3316d04e14e8ccd578b84d44a0ed24ddf906e93a4404a76387ac93b4e78e6cfaaf795fe52eb515ded37)
(pk 8 23 0x877e76cce12bb07c8ccb0f9b3399849b69688bd5287295ab2f477f64fa79090534f61c9b053ba3fb6a12a2ba4d8033bd4cd4d7ad296754af1c20333096d3fce4253f8b7c7448e766294f794b90716ed4dc7709fe8c88c85dccfc8944ed9ea9aabc4fa8b6a327e6e21c9d3dc11cdff8a15699a54174eb69126f761b9cd266956a7096d312e8336673229974cce55e530aaf3975ea88724a5d19795cd3ec297e7604d2e9b13e87a23f22b873c0cce50567ace1230a907c773e4e9ca890e4e19f848291e8623caf1ca9b01c84b33da1cb99fd89d96666c3944fbccf533ec995983ea6e9ff2a007092e2fdca4b9ada7544cd3b3e373fd6d7610dc8516e4a054f8fdc23acaf1d9d))
(br 247
(pk 9 25 0x5a8cbaef5f3395423b2f45f3c8a15a78baed2c43bd13a4f2b819bd694ea14f48a26fb4f9a93947c221b566a71542da03284332930bd59e454f70e663fc94c6e70a649d50bd4de0c587a22dcb3af1c1f333390c5cabd2db9d35677a5b8ff62955d9e888534507ee8924563419f5d5e6e21d3727f9aa12293a39d5e15805d7b9a953bc8999b927d77fe33315c5cf1766e3b406ae4ff1c1d3337292822b89c15cd47ce1c62f284ebd4b39cf6a273c750a5459b09ccc4fff9aa7f8d5bb7dad91557ba99e4ff34ee27eec10b9d99f197949f139de3ab3dc905ec71dc21d39ff2e8dd1916b086fb42dd11d856ee756d27ee8b704ae13b3e3b55e43a09de7b927e39b094a8b8a7d533343666211da9e9cac4a1ca7e330f4055d734239599ba8f6729561f8641ffb04a47920629206f4ccd8717056275cac3a8a3296954c8b8aecf415d0c2814d534ba8e7a107c4577c70fc715d23c9d3ffb450a62f9e5e87e1fde87acf4095d88a878ffe1145d3b094642f44479b8199fe665eb33754a8ec1f2fdcaa59d)
(br 82
(br 269
(br 186
(pk 7 20 0x29139f14f62ecf4ee57949fc3be7a74cf237ad127d19453b93a1d2d9b9251cf9f047aa85d6929c28cb677d3437515fa32448ca7d849f3f94ca837466fbb07c950a6a282520fb3dd4770567816323b9b8ac4e96de51aa220acf24e47c7bbb4a8443e1be92b8157e2bed)
(pk 9 26 0x370e493876125f9b8134ec27b355f119a9d98dc94cf60ec642bcf479e9a05465cc1b9ee1304b33bdd56d7957e61c5a1d41274ae0af09223952e540eefd0c4e95cf3a248f7588a90aeff148acdd1422e6950aee50e8f3bd8578cafd2e8aec2be788c143afbd448dcf1c55f2752ab62dc6431d767abb27a09eae623cf33d48bf5b371133c532f4a57623fe1b5c9ed1bfe947b15a121d6a6d727a24bd52378a5cd4c3e2b694a10fb3d44274530eea1565fad8ae7788fbacbf4e9ab495a98272b0dcb90911f7316c5b73fe218ab00847c46ff59b5313bace52915cd58e544f39debf15a749f4215c5dec09e95d4a2ea8b5a5d62be793e6d15c4489cf5d9a5cbab32b3213253bd69c732e6784e7715db57ebb39692b1254323e298375b00cf675113953401d09489d7fb95c227f3ccf794cf477e890de3227e7a171d5350470bd94d616d5d9de621189e541595ce54d5d87ddb))
(pk 9 27 0xb8ecb95de521aab0f615cabb1117ee552eb21229872b0f2a00e28c395f0ab198bb1bde9ca75a2294f117af3c2f010afcb3d5c27f50a95f601cf9f9520423ee5240b3cac7617aac22fe73855d0badf391255f05168c45b354e7394deda8cbac2ae844e09c563b67bace53f9ee88298562700aecbf0dced192873c3b465b7fc4cc97190a0509dca0dc4e4cc1463a050c31fb1fcde2be36c24c5434a13cade575e52708add04f6896d2742f5aa056d43511b99e013fc508b3c5cff728ec4edf99e571d6ee14fee6177f909ea8033fa08eca86a87d189f3fd0e21f3c4e11967282752973bc891d1fe134bb3c8fb5333d2ccfd03ce823f9e232533d328bd50e79c88b6aecac14c14c47fc82e4021fcbbd843174e9cd4d2651aa7785e4a2b3d95c525b67b84d22e01d1a84c4ad07bc7ab884a7d6d76a68c451f21a846dff4f93651d75a714cbfe74ef11b99ceb3d7657c2768bce42532847b3a2d9755cac3b75a87532f4a5396d4c022d9f72dc200d49b92c13b9456ea171c39d44f2a5db6888ae7dcf87ddb))
(pk 8 26 0x3782b5e55f0abeee37bf7de0977e9993a2533fb3d2b896d16eec834d2fcbf824415ce1412b778abeeeda355d63b46ebda99db7f948fc56e7796bd4d3feedc88a571cffa5bad775789d1896dd78aef28ed19173bc6aa08578a5fed534356ec8709e48e615e7aec571d0c49d1d96bdfe7375a32896d0e531bb209c89ca40226cf1e38f52d71f8a600cbf4e9c2bb50bd87e1f95ba82984e04806c68a5b1f91a9a11bb27d3a134de3b88a1d047fa75c8747085324eebdd6138b8757e5f98f1595c2baebd97e46f9bfdd7578033ed192bba8e606519495775177fafc2ba4ed39f4414db4fe467096d24f63195)))))))
(br 112
(br 123
(br 182
(pk 8 22 0x728ab024d588e19168557a7f7a8edcb02afc8ea11560c8b709d3f5a0ced69fd33429f2256a5a120cca85a064fd48f5522ae28f62d49426bef23912848e9321d4948e39c62b76c15523d917a8ab4f8a616ab49b4c9c9bce5f1e3942bc42acaa63f1114c47cbd7308f8fdaca1a250a3c471fb94de1166c3f3910d9b0511f07e29910c8bd2b0f95a475ec50b457c19519521136d7c2ac614dc484ca8e3077f1ad1cb85cb35eb142be4f51705569fc6ee2bf1da86af)
(pk 8 31 0xb304a0a6226131e7cf6a48e16b79b4fce726d8d26724ab8549c2daea8acd60a61d7696bd40cf672d7c4a1ac8f499c2edd985d7abb30e19f9bf07b14cab1efc70d9966c38c7839acb32e4cacd1e08b3614ee3eab0fef35343858efcbfb3568329527d9ba11aca463971db8cb409621fea65fd985c321d219871587cb331db4f287eaf15b67145da914bb67a9753517af29c8a168ff158e50b9c63a9c8ade3f12737a918e31efd2d1527b4d729c4a1fb8414daee5a20c7a249453625336ed845cae3d14bfb3808de0a8186d7611fa6a886bccbb6b3513844e226d35a8d0814d0d877a9a04cd9585b9f8e11ccfe76d486401d4b5cb82ea62a743cb7e36c49a9a4e61d7f4447d5597e1f2597abce709ca70a666c2d2ddd793a1521))
(br 135
(br 103
(pk 8 30 0x387a17d8999f451f7c5751db89145d65aad128aec2c64f8ebf7c0c50cf9113330ed3efeb709f49b44ea04baf1aafb637b7798a9861e38d575c911dd83f18f167e9a5fb365fc1463f74ebcdb52401f3a2bc5711c52cdab0a99d1755e4f8f461bd2380323b1d8c8b4d7b6832c517aaf4fd120c855d6e52b355e675e676c5c8deda9a66d8e409250474535ed8767c5313ccc2bff22fe7d4d115b05e9a154b2843a2ad7a5b2293d0fc3f6b008c3d60e8a6abda84ffdf42155d8b8bba114c8e04b18e5f27595322576cda4829c17b)
(pk 9 33 0xe73ce1ec5bdf9e796150ae0ab9a8955ef6fbc5bd342bfd8b69343a39a929da2454e6920ab9ad74b9545534e6d10e5bf4b3f1ccb381bce0af192bc154aa89192bd0345534e1525fa66494ead803670b7eb054740e96e362fc55ed57cf97e1352436e68752d539c4e1c3bd9d51c38acfe780adfc0dd66204577da9a54ca6dd9033ae2a7c3a6a9d42120a72535a9a2a2b08c57d5c4035b0e65b9f94227258b69d754f6cf399d5d6bb511d15eabc6ab50b6468a953870d93f4d5175a0e66cd65b9d6f7e45355579d4f7059e8cd92a1349d5da40ab4d6a692056c9b3845b818cd8e9c79b7de4acb3ae88a8cd864823543377f2a6b09a709366ad2d5aa6bef51cf4cf55ad7758a4554d514b55bb1c7a8a9a0e6a5d2d4406109d6cd9ace5149aa270061d212a4e18a3aa2a1d31ccd9d46abef00dce14406a4eda0e6755a7b3d56d7a9614cfc154b2e3dc4cea31facc0359a6adea0c93f9e876844acf86ab99ac264e9d4e11c3f79f78edcabd866f8c924e336e6a4bd6ce0a82a76d24b6a10182bc77d9c3a98eb1c314cd9c387406ad0a803f515e134904f885350889bf5b35cb6494063b6328039911fa91e6e12fd483ace3b6a1959f2dca11c314b75791))
(br 99
(pk 8 25 0x675088e5426954c84530534a9af6a9aed58ce51f15611b36338a75582bb39d5ae1b5daf5ce8641571a22939cfc25b3953abc66c2999c26acdd51d0afa9814d3e2ab350735bef55e3f4b54d5a0673b5f2e11e8cd54d50b5c1f1fa584cdf78a828aebf1faed3aabd456ca12933b846aeb356ad6b99df7a9a824fd10ae0fdf8ceea70e7a0ba32adeaf055c263b5367b1488ec6a3ac0c2a43515e666c096341722d)
(br 101
(pk 6 28 0xa03bf4813d4151a7ca73ef4eb5ce12064eb531aa6a0f8a84eb976d6635fda327a95e235e96e2b9d57329a9f0a615e567366c0a15351d0ba582ca8266b5792aa4890c76a2cf)
(br 125
(pk 7 23 0x209c216a2986321696e8200caf7db36455e8ab682a829d0bd342b87ca685b9fb50fe593270d10bca933433eabcce5eb3c5a2387e5b8928d9d57873c52e23950a4949f2d5daaf4ad085ba74cf890b87c4e85ba1b503e3fa23a28cf8867e4f96eea0cef54c8ba31d14c33dd68ca0ad38fd14c21d2e433ef00cf9e710dd41deaaaf0a66b5133a9)
(br 151
(pk 0 0 0x0)
(br 109
(pk 9 26 0x1c3856c25183e838320ed5e5fbab3af3228192f3fbe7cd7660768514b722f540c874bf754125ab5db759acfc0edf5b9b8b384d7e5cbfa224a2b382a740aa1a684eb8e4631cfc0159bd5ce954fad267ac642f14e10b7ec472b3e0bcf8575e169eb042ae3a55ccd6cd82d76d2a6b51074bb5311c2450ebd98ce14ea3f39c9b14ce21d02a3a537aa6b8a79e9c2481a15fb5254179f4676ce6eb3a8ea76c8a054e4efe867c2d9245ea97a00a845a49d6693490991946d027366c2dcd58bb409d515f79f9c2ce33d342e4fbac5d9cc714c2f798cdf5e1f6cd8af394ea1521efbdb67dd79cc47d054d50af33853a6b51521687e8480d7a8c5c28545787ec70af9614c1f0a9c0c032561e9ac5c57af4283e2bdf94d6d5d83e1aae73ecd6639872d0a6cd854c677daf42a2ac579ab260026b3380d3a00cd5b9d7de2bda985c2e197de14c867c1c39aa030ac97f73e1aa66e4c67455ce853385db0b86a80fb3f587ab31c9d135085315e178185b1e670b534b49c8109d1695a4d4266ef31421f45abc534bbaabd6a69f4b508532664094326d44e9ac6a92707c57a2450068194a12930b783a40a2d08537514d6a14d151e6eb7158ae66ccebcc6a94aaf50b3d16a069f3a8eb9)
(pk 5 14 0x27ce1e0e0372902276f35f89b14c0f9568c9cc268d57179))))))))
(br 102
(br 167
(br 216
(pk 8 21 0x2636bd18f39c13fcc6fcf33e24573e63aa7d10513c2744bfcdeb33f09f760a1b2b10dd61393e09c6d7679cf661ccd7a42527598ef9e66dcc53b6bf0577eeb456d571cb12813b6e28499d39c93b0f23276ecc3fbd1db528f13ea6c4903bb19b8215bfd1489fee5246670767a068921b511d124882d595999ed513f20b36f290cf393cf336d5da292775af43600cfd125946aa7cac8b033a9d744dcb7)
(br 210
(pk 8 24 0x50a0608b363f19b72a2828184e1131674727b7f93e4524938fd93966d563b8a4fb386172a1fbc72f903b669b803598ec871cc933af2189db336ff40c7e377299c7314a2f70727c22cdf10ab089bd9d1bb69db5229037464304a594a6cf9b30eca67dff84cea3dae213e60315615fccdc719be259afd15995cbea33a674e51aa439de1d055e62ba09ed14fccd96de5af87e317714b780cf2b2acd41c072c587bef4b6be9b1cb4259b4a147d1ee7)
(pk 8 22 0x19d10e575d86ce4a696e16e8c7297e7b66dc60e588872c4b019f8e52d9cbd4b2b510cd9f883b36e3a325ccb6af542d583796e66c2aeab68e3d076ae947289f46dacd8ad454a5585b90d4859b566759bc5af8549e206d5bacb69f0abaa7296e3572cbdda394ab19d4a0e8f1666ad42ce80696f6d0486ea9dd9d724f84087272c959c1c33aa5356e7686e8a729cb0b47c1de49248b94d591bfca2c2cfb3419b7db95cfa8cd9abe2003508fcedb3a379ddfe7239a11f9ec36fb838ce988e5431467516cc66fd5caa496754fd159c7288e28c54af2a12d6eb2b5c10275a854f451f61eb345838e5f5150cd9569e4f9db754ff5b7593ede6727d9b24b3a721f93cc2bb36448399b395c4e61d04dbf5da061b3ae2888fc5b3695c066e3563546ad9bf508f90fcf2df33)))
(br 187
(br 124
(pk 7 25 0xea91a58afaafbceae782af576a2b6824313f2a21679d4b4ce112b9c8ef109c90f413f0fd3cc399bf583f27d6ce4dc873bc96d41648513f37355e94918ab053a979b909c15adc9729246afff687ecf6d4915ccede1c88a4cca5af5b56646a52d8b6190f8953711255cc23b41f10c4d0eeec01c1df787e423bc6f049f673fd65933fd0e26d3ede0a15c360f8ef3ce59b)
(br 92
(pk 8 25 0x11e6761e72acd8967c0319e480fd5e336977a72acc3d3b61942d475090e21d2afb5b19b01b3a11cb5af558ac76cf517fcfb32865508cd15d6646aac13a38edcb6ac9f67e7a337b4356ff1fbb6a5327cb766dac3d5590d7a8491962a44340cef6d7f8ff3327c83a9e74a50cd94bfcb67d9e96c23070de06753514e78d5acc7e772da1c3fbd3fe843228436aac875152676d530eabc230c9fa959e80659a1b33f507efb3fc45654c9ab1dc64df3ebb13e7e16ada841f8188da8d5232d1fcf24a07ce8b651f3ed4284a1c2d29356c3c3d5ea3c509b8df9e66dce8a3e774308f9fcf42d111fa0640e859ea94376716c7a51cf00c77ea07cb666c934f6ff83d5c16aaf21ee6aec262bbef7db360abe333ecdb7a067b5e69310eb6772323f0537c9265a85b4267e7a1fed0887f53)
(br 84
(pk 8 25 0x3d08eab52e3be661c298486ecd9f9ab089df2a425a83e35d287e328233faaca1524fd9845de50b53ab0327d3c77cf0c8624f4abaf67844549f21c9e19599deb619b598653e40eaf6f19b07603666eb7d9f9e104a19aaad6284819fd8ee842a0f82baac2a621db0e1dcac571f8b6d60fd98763721b8e0fa123d2ab064de225b23c9ef223e2b83e737defbabf530cd9496889dcc2818370ca556d4bfe0f7b363f2da8733099999128dc5954bad0cb7193f01c3d461b3c2596cceaf284e5adcc3a96125e1d4389473666bb30e0a62110fb5319b1bbacac3fe385e66ef2b5384b9a0faed25998cd6b333a22cca5f352c24627757199612f2155107cb6e5)
(pk 8 25 0x1c73b3786f9f156f28e53e37465995c1f55ecebac677ec81becde9b2860e37f9062edbed3e4305da00c7540643b3a779aa94b60faaf6bc90ae0183e6f4912766abf8eda00c3b40ecaa14668f8a846f9b3b3273a675c7a7a18a3cb3c3cd4fc9a7057661588c366e56589e70a957d04ae778cecf903a111ff845d5b4e40dced0737cab366d4f86f5376c21c6b15b3ad53e4bff59a750b4dc2b7266c362300d246e7276bd6a70908398b692c6513e63c735bb63b63b6d46e0ab6bd3fd4962271ac3e6d3f16c1f1faf55771e8b9449c62a55088f68ce7ebd79cccccdb48c7fa847f99b53139668fd849b36a3886762b83ebd2488936b35c76d316ac19))))
(br 177
(pk 9 28 0x1cad38c28a11f94e5293b6ccc6c46447ffe3ca3ae6089cbedd7e5354735d427464e68711dd83cfffeadaf7de56827952dec4f16e8a571491b78e5fe2bcf872270fb682227c06893b9372dc8ee22953e7f7faa32731ca018c4eceb6d527fa9a9e4b6f0768d87b69db23d578fe944f2b8438e65753c4ff0ae1f2dda80c90ffd7a76df79edc73ccf11159dce77de7b71c5730b6ad85b09401b6acd44a95324733a2ac3f0c82ada225ba304e93819c4a2abf51993eda3fccc3fea999ea6abc2def4ccc7fd600e58ff21e7e16ad8ecf69955e49d7accdc48430cb5ef1c6a6222bbed99a64fdca7f90e2dc3a82522d46732db0a7c49c88c793e560da6c43bd2ab96218b5f330ee50a46ceb139f882874b5e9ccb7b4614c95c1fa7dca326dc3ce6bd21ca6af2ab55e2862505e4091298ff33d4d763b8a11ec2065a9aaf79464eb1b04c8baa5b294f9d422e6bb8a30ac47aa3ab915271dc54d4ef440dce660122d79dca3b1cbb639425b4570acb3137)
(br 182
(br 216
(pk 8 19 0x3ec8f55615cd4add88f2acd495730d5cf149bbadb4ccd9b66c6d48cda188e144372219484f4b31fb9966bb43836ff4f06c3e391b94e7c510ccf67416f45895c1303e410c513d052653f8a30e0b761bb3faf75846f459851baf606557f65e9565676cccc59e661b67de9db44a54377fa26edb457e25ea7ce6a326e33636336de30b9184ab1361bcf1bcea8dc9351cc14de9f5e98466c94d661d24dab3cae7f83e373b65b3552acaa686d1376336378dbacccda88a7d1249e78aea4b72cc8199b0ab370ae33a5b19207558ee25309eaf42af6a813d898a4518a7af877d967c4d6af)
(br 174
(pk 7 20 0x1cb53ca6e133ecae48147156f9bfc6a1f339cccdaf5bc6e9f15bfc470a736668904f4ccd66eb3362bb91c8dcab0f3b63d2567187cca7fa3c6721bfd4b7b144b6745599ccd8f4a53147ccee74fbdaaf50decf8830f99a85f33dc518a788f6d53b)
(br 210
(pk 9 33 0x59a01a91891e2a94d56e0577bd9b83bf08549b20f654c9ce6b22de8372a73aed9af91d4a676d2a1ea069900d42070d6e58892837a1e8c4ed91d4a69540d3201a86ae34e1b99b33828aedaa17df1147c136d60e6f598ecb29031d851bdad9a2dc873bdff2c2afc8cf4375e5b114b14854d7fee38e6ca2199b9f2a985ba6da92e645b19b7fc571e54ff159db33b3c57a119dfe4a9690fc4966ae2352decd674e271293af154b67473d29666e5532dd1e7135390eeca822dfef0cdd9556e931d8b451f5ea592c8e535d5956748a870070711e942dfef19d19dd7c5a772c6cd3fc03f223acb3233ab285bed35147cee16cb7fa0ef22a16ea529479ff42e3be111477a96b0d8ed2aebd668d6d53eff2066b730530e3595867548f4773acdd0c27c6c767ded6a5fe6fab8ef353b9bc372229f9d2a299f10962033ed034fb3de2358f7c5ccca12d884deeb6d3de8a23cae0a2b14e652cb66a94b37332ac221ad6c2aa682677b94937378a7fd4a5b883a3f8fea07f2dbc23d09ce299fafb8e7c24522455b1addc728bfe3df077b16573a0a7c239fb91e11519bcccfb0a9889b43b5f19d2d7971dea0dccd969038973bc4b2b3315cb716c23e66cecab0e59d8ae5)
(pk 9 25 0x55e07c503493584d3e5b674dc377f95876e2d47359c204e3f6731ac1ca14d8aa62a2dda41c138c59d2b86b6137b6a4a7df667b3461d9b07a55b5f0a166c6307163c4caf08ab1db3aff23aae556e77885761dcacf19b11dacde3bf3c6f433aad5fe33a3d11cace510c56eb15d2cab2dca50ce9682b9f49bd556b8f0eecf8854dab425eed209a76be3565b8c42dcab39507478de9229e759e437f8a466c6bb60e31055aae6af38acd625375e199872652eddb674141ba939357f90c560a6bf9b9492d5af46f7fbc785ab62ded7d9b4548983886721d15724cf2c4941bff966b15ca11b80ed027b55db1e7c25b1899b0a827dad7e947f90d253586d77c4c22ac72d4576beda1f39d0284cef3d80ec4a477f88a7d7ad59ca0cd66039dd9d125b54e447c13d1575581366957cf6d054d5b0f149f15c117fed839fec273bc466c3761ab813376a10f3c57356f2af2416b566f112d8d5cfb6af5d7957039ca59a83b3c071447491ab67a4a7dbd2616b92dd296e169573cef7962fb39b680e2ad3ef999ce5026ff5090e6a81261412da4a061d3ba91ddfee47737f58de862b1fe61e2bec565b71cf2eda8cd8ff0e8ace535356ed9e5b81aa45ab75b59d795fd733))))
(pk 8 22 0xf95c81b79c90f5ebfc2bb93585ace6e00b5320614ea0abcbfe16bfeaf0b788576ac200ee40b3e3b6d46a870ffec3b245d9ac57c9d5591d320b606032dc6afb4923a7f9b39d1ca3111cb526cd790859d16e994d9057a72aae0352803e230d9c0c5b2ac5755e3923ef2206030a8d398967f68a2d8dc57a10ce8672a657a61ced99d1fa6e125562ddc41f71c722b07d0c312b854e3f6666559c6951415f24df8f199acdc64a08de01bca842aeab50d5c91d3ab9b62510fc77f9ee0e0dc7ea51e70199d728ca7caa62a353c9fcafb04e225a726ff87fc7114b6af15f686eff1a8ae59a32ed806214318457e3a08cf249256416b3b)))))
(br 97
(br 167
(br 103
(pk 7 20 0x33aa68312bc438a8120271945d4ef356178a424022315df672baf330c45cd782aed989c3a9a4399d4b23754e70a94b8ce53bcedf3a21c43faf5b8e7063d6d592763695fb58a69acaeeb700dec15d0e753bce534c53d91b8e863947ef53db6b159de75bfded77)
(br 124
(pk 6 14 0x52802cd8fc3f2b6f0a6778ef4f913d5ccb62d9ca15c061ca29c95294b69b8372ba20dc4c14cb6d45621fd5035fa48ece6d615bb83a7775)
(br 173
(pk 5 18 0x93a6f49cb0918a28fc6bd4415f50c5d4a49e0c5af1ce67b35bb99b)
(br 110
(pk 6 13 0x22bb919133679d76566149351df8eda15674ed4b8474863cf8cd959eccf6b0bb552b78d453)
(br 113
(pk 7 19 0x4529066df977583799a90c5ed4a2f7338a29e7612453d9ca8675b9582a2710e9f1d3e6ccceb7461fdf33daf61243a910e1928d2909293f6a189ec7ecccaf8a5d411f2921c439fc24779562d89c92cf82b9e2be7b76ceb73bdac438dc020ae6e79c47d7e457b3b6a52d8fc1b1b95915ac270ac34a18a9484e12138fd4a2bb50c45dd571da47e7bcfb3)
(pk 9 26 0xccc173f39aab7db58d6558df14439885c77b5b36336437da28fcea92da56a5043d299b5e977a948c44714a52be3362b00a3cb32cc55913a8a50c438d6d64d89e93e054ac55b19cd9b3d8011586cfd4a31bf08633655889de2b3508d2844afa1c43d98646d439ac26150ab66c867a9ccf39ca6a5615dd443bd8ed8d5accdbaf0e9cc364315c9c5aa0a66b199b36e2a27d958d5b5bc806f511bcc508d0ea26b158aa945229b79a454c2a7310eef19b0e8c5147ea52b075d4030a9bdacd239947544454e6cf3abd466e7c2bbd8ab61e0c8d54923beac43bd456b620e2b219d7c6443bf15f0e9cd6cbf9f1cbea09d116c2a559c40275064f55221cd5493d9b8b34395c560189388df98f7e131588becc740f89cef20093ee66e6f1aa117b08a94862b1bc91481566c890dde2dafca2def38567a9b8d87366cde3a11f46456e73bd444d635a3cccc02ebcf396ce6272897e265af75149d57e14c5f3c14c47de521e2b7055ac23d63bd0c76c7f44eb315f8153713089a56cacf61f83fa6a1e482bc8afca69532910f2426276b0921209c1fdb))))))
(br 177
(br 135
(pk 8 29 0x5b465a24f9e232dd76e68b6e53d6fc23142d91cb4aeea85709d8472baa049857e7e15871e4dab415abb5ccebd42e55efef0e6ba38b5ea443f54c2c616884b75b9f16c742dbd55a262d7bcec6bde380198a29aa737ac1d6a1aa1275b43d287e3ef5246271720eed9cae2052a09cad03757693e2d8b65a5f959ce4dc25d6616d52a5aa6b14dc721155b26d57b332af8a21cfcd58d58e188258d4d186946bcf42171d271ebc7bf31bd5ca04d0fd6470c4063d4c5d654c613540aa1d4d1d3c8a62d72288171cfd999db158d5755194faaf7514d20ec201b95102a509aeab88537b0fc3a919c396bacc4734d0c76887522d7b195ce62d8e82d462b9aa10e52570d9d6287f722e70ebd0e8fcbd6b75a28d4d5529cd7e27368a67cdc77b77)
(pk 8 31 0x6975d5e72ea872b527cea6a5eb339295949180213794d740a5aaf6d2672bbb490c75f535a29c8a63bb3dec1d09ed489e75fb3df638772430746d2c427ac869679c368abf158b414dd5440cf8577959f1908a7c9fa6b3ce52c36f671c453e728b739467e3d9aaaf93e8cafcc77140d074b21bca1d2917759cafb23148a67ac56f0d571d6c0a73e839ad4a0a615d0e15f8e3b5f8014314bc807ea1fcfb510ee4b68a270af1cacf55e84949f56e386d7e35ef539359c3927085d5dc92968efa419df5729f4950c75f6c67a37b2d9895786f3f438b74f8ab8993da58c432ddea27062ef2a21e94e5d7ed229c3ad39adea5af0e94a2761))
(br 182
(br 135
(pk 9 24 0xb4530b42d77a7cac45494accd970ab21d482e57cd167998af9d053712dc2b8d53b8d79def2f2fa86216b37579c4cf33de72910b8eeec6818b76b3d5578d85a2e86bb062a52d21dc525394cd80319d2d55f3e16e3621de7632195bc7007e6fc1fa94ae1b7b308d4ef3cfb475489ebc970ef296a2a66cbb33308fdcd1316a061a95fe616ef385c5a528a13433e757909951092d9f0d7d993efbd664355e7350e43efc55f7e5af27e54999cc84bcef29d54fb89ccfe570adce77827da578f29d786657734db03187738492575f20443b9c87190b914af9e1e1e69cdbf363de515c55884cfd7c6aabe21c27ab29a5b827ead0216ecd887735e70ab7956a588f1c6bb57ad621cf38ead81b15ccdc25763bcac2738ea53553e7b5faaf926be2e0090c09eb51aaaf356157152c29a9454cacf30300c79cd5d6d61d1add8562bbaefc31cf1697e09e9aa67a592045414e0631778d641c032bbd81d2acef1b04ccebc8fc867972832336ed8ff57fdb9)
(pk 9 36 0x5b8c89775e2536afbec298b45788f9f5643cb77a79ce56d3d4b70ad330fd48d78529f2236963beec1d3b1ce542b1dafd4ab3636bee3a4c8f1aa1d4527cccd62731fb8e35e495db27e4c8baf0885375b985d788f84d7ec6965c13138eae7932ad95c3f72818b63b9db0a6eb777baf7dec6da6116ed63b92ae3c9bd90c2d711c7b44b5785cf724871ea365fe7919bb6d4b0ef66cae15f5782b66d2d578d79578d94916ab0337e336276d71e7c2921e32f65ea29f8fbf3cedb5887a5155b36e6b6aed2cf61d2e0d8ef16e78a63d8ad579f56fc2774b6d15c3720409dd9add7a28536d3eacee961b15c2ef707157a3ce555cd67b2909cee3f4bfb0577a863be06de2af3aa14c43910abf08b72ba4a7c8f97e62ab847eec93d790c110a611f2bcae3a496b157f54ec7e394734b2fcaeabc9ebd771dc43b99ac573bc57b8f1d031c7438b79218b8e7e21ce7d627b7958ea8fd7eee7598e78e53aa8490c573b2d7baceb956d0872bfd41373c3a356ad49b1863ea3f5378e3acaeda72afca52b247deb6da15d56e38fdd7910ac7ede2710eda92cf24a66abc7e14c3b49d35766b25c0dcb5))
(pk 8 23 0x75524d6ebcc2abc26ddcc26e1baaf721aa84be64790926f30ef219880c37490a8b42700d03158ee9475958e90eda92471aa0a6ef55ebf68100da45aed9c95c1f9adc8ed26f64957e13aab3da49107629b686c42018567e7b5fcf8623f0ac4eaadd4611ecea9f1115d24dc038a35f68edf3599ec573f9c9ca2d30a49d78e1dc5ebb62b9ba6c6a8edcf8d75c3b35d997a423f6664f9a80c465ad8461a527db45716a2d5e1b8ead88e3aad5b695c753429a2b78862ba4bc83137771db68633e6f5e65bfb))))
(br 92
(br 167
(br 143
(pk 7 33 0x5b6d9f17f1215ed3efbb26677a321d1ffb5cc112ed3fa7c8ce1c7e5c88877b3fd845b6d4329afbc36de4253eeb77b63b3090c873d8d53795cbf18e44097e100507239cd5aa50a9d35ea431b8ac77245fbc7c915ab5493cfa4aa139d370a989dea443d59ec2a1352d516e1d534f3badd798269aa1ee246c6bc8721e6137b386e673d8aed6449c72e17463b2185e4851e45bc4befcf)
(br 216
(pk 8 17 0x5290e5b1b9ea3a432ecae35da16d0f09308a76a8aed6c8e4245647005dcb5ee393e3bfe52b788e6f6718e21ca4016b8574aeb6a3708fbb61bb9887ccc37679229005ecd02462994a29cb73ab3d4d36a4bfc92dee3b4accfc7f14c2b3acb7512be29c89ea9486b33f80423ea38787ece1b928d41519534fe14c0a87292f5b43d053994df90c3f1385bdd86c13d10ff3c52da43bac7ee39789)
(br 199
(pk 7 24 0x21287792642ab31f8456c5b53a5bdb2e890ab1802a15143afc7616d0e04afc9f4310eb115b802ee7a91cb7212112fd56a17732488e661dc57848d50530a063b16e39bb622ea1bc5323e7942ea91c24e298b8a87ea44652e50e5892dc728fe938d54ca845bfa94ade21f8ffe1531db4cbd45dd644e1c898187ab3afadd4d30af31aa6f21d9c927f8537d99d9f036b)
(pk 9 30 0x9f159ab23b1bef30b57f9485e88ad59fda00ffeb6ccce66d8c9d43a16e1784850879257248bfabec3637e782dc892ea489fea2763da7d4a79c362dc8771c87b3892a90ca00885f65359d2336959ab1dba53599ddc3f0a87fa7ddb15da6719e48a54815e8662a4214e2a566d6b2947fea12069768847b6f3959e8c673b0a9cb54530f5439fb4a59fd660151bca1364ec4adaa5396219b4b0fd0272acc5be661d10d49c776dae16f4b421aa2449b4b25ea6109af25b6d1f7adff9b5eaf241d6e9a172b9cdf63b0195acfbd40341c097dbb94b7637bce78d4573baecdc5537e1467fbd56d9e2b8467c2b8b6ad09bffb44f31ca75d2cf9a806ad696d771d766ea33314e84de2a0bed0cd663f2fdbc2e4566b9d0bb56357f5d8af802556198a6cf50814dddb5250d49999fe75b58915c57c0124b59d4146ade44e7924ea86172d959ea3a9f911db6b947cb703f1bbbdfb391f))))
(br 143
(pk 0 0 0x0)
(br 172
(pk 9 34 0x11220712d771d87fcce2ee24883a570feaf3ca013fdac610f8464c8728bb814ace68af4a778a986d44ce82b3d73a63b8e7d95b531f9119ef32969a338e8ec76c8ccf4aceeeb15cf61db38a62dc1f21cdf3e27c2d81b383bfe14c5719cec1f473ca6b55e774991c8707f6814e67c8446d3ab090a514ab409276d75e17674d64361ef37e232dcea953333abc151d4987e57fe4fbd8aeb6110b4449f99498ee87353abc773bca9c649f6385b032065b8ecf247dc707cb7242e223788829a1b18a856b6a11187c467e2da1ca5612f5661954bfe52c90b65c227fc7006173f0eddb59af75316ca592281235788d24b76a0b1795d74b011c7884884df968d50b4a99caeb995a7630b64acf45b94ace5295856a6d5d198e69b31b5db15d2469d57194212eda4a2be03b2730e3b6570104f662131f5da98b6929280c27d6e9576f26ada98b642019dd0e493fe066778f0532b6b806529d94ad599d31c876a60139d1b518a74211fb0b73e22926af8e3ff6bef7359e9de3544576fb3bb5aaf3705307e9294a29c2487007133e6104e6ec6e383eff75)
(pk 9 35 0x2b004f3a4da46aafc9393e728022b498fc7a88caf2ea109cb155e074ae13bef75ea4930af1c88568e69bf6af2534eecf7de9335bd96c09f3cb727cec14d1249d4d3596852468194a9a2119bec762b7399e715c1eace1e32639682a3acf4e575cf8b152bca6a846b7d529a1cd7e132dcf91890537713e298ece57916ed4424b5ecd6abcdc1567a9340e5bf734dc2bd4ad7f51e768139d348495df63556c37470dded57a4d76e6c9347e1fb54399997e3715cb48767a4cd5e43a4fbd87e5b93f123b71dd46a139270d88e3a5b27c9f138ae4f8a6750b5ed9eb9b356786cdc0124d07d0c40da85415313aaf24e2ecf67c5b925931683efb15ed1cae394d2bb08f62b44bd42a4c8af2381f1d1ee84f514d7e29ea8993f43b50daedf6de13e46009ac56212d5084a61d9988c9f1385a93a86949f6f33c3e293f0b75c8486ccf24e8ca946e5b0e84d0916f9a226b3e615af11b94bb3d8891f8e1acb4a493b530643af2195ae61c7e72b8fea0bd9f2315c25c4f45313f2509c872e235b73a93333a11bd4a49fd40fb942bc1fe39af5a71f53153d45a9327986cc388b5c5ca493884e51f96e499d51f8ac5b91da1f8b5b6afff))))
(br 210
(br 113
(pk 9 28 0x344a62048fcf8c433af7f62233514ad33321bef9f233791ea411f2139c43a9359727c52299deedb48cef1c2fe7cd6f6222e76dedb4bef019fe9342914d42a6a0e8ad29b17a76c53695376814e7c4e3e17df66aa683b3a675122a310b69367f2cf4b330c5ac46558f74d290cec569599ca7f39ca6847bddb36a854d755a4ef5b7b6e4239f3945056789ba684ee9d5a2130e76df615f395955a8ab61197e385c2995f9029b69bd1ba76939443b593f14d26e2bcfed73cf1c6aa9afbf536a85d509c875567b74ef5569fc76d55ebbcbedc769c6508c45cde2b3bdf784d534e1d7ad2929db348bbd56c747784d3872dacced90cfe8a15b334b00d14ed9bd420a6ffe9e7dce9d4ce371aa0dda9d5fe019dee75a46bb4899e2bc74f56b3d57e47806966b236d3b6405fd7ad2e417cf0e9c8dcae0ab6b7ba5)
(pk 8 22 0x1425b53492b3611f04e7cdcce7567b19ece46664427a263d21456c8ccd8af31c88d7b1fde35f2f509aa6a32a3d5395a04526668c8cdf80211f0a19ed16d9b31c8cb186de5de41d99a89db28cf9de6391053517b0298af9ed0709c8f4742337c7ff3ef1b84e72a6bca8b480c0798033dcfbdb23da4613750872171399b50d95a5ce9f7d9ab56c613e6a2223f9badbefd69435896d5115cc406c8899d414ef4f90d8c22f635e1ba1ef6c9f1bfde00c86cf633bc57928ef134c2f3148a7b6f16c13488468b18a6adff942f61772d27f9efef1d))
(br 180
(pk 8 23 0x11f519b1d395ed985035112048885ed9844e353702443bd8bb7b15efbd4d15db5eadec600c8fc8c44f917ab18a6529ea438034fa068db48b908919edfe49ccd9ca30fae02c4d99fee4214f3d5b4eaa3395a9205b5e10d7d6ab5b2cc729fc86138ae47c43de855a253c355ea52b79ca8cb3086252da49fae1a4ab24d39c0359a256ed3846559368927c5295b403225198bb8018a503a337b691f279db074adc298edeb8e5311dbeb099fcdd631e4f6b86c2714ac7a95c2653820599bac07219fc44a14d55a28068906a9bc29bc9ce275fb69cc66c4c2adfc43b9519ebaea4f23b8ebdb636900c5727decc23740d326f1ec8f1c297d48fa28c4cd9ea276794a571c8aeee0a6ef08c4c27355565fed5e9840600fc8ee3104847ce59e2ba2b48c4cde308f2bbdb8e6f6b)
(br 186
(br 84
(pk 5 13 0x1d467f6b9f7a796cbc3a193e29bba060a63548847ec770abeb6d599bdf7fab1cb3639ff)
(br 56
(pk 7 16 0x3db3a2dd324519d2bcd4e68cc5678af378ceb95f6ef3e50c1c995299b2b8e56b0b7da45c3c8a72a7dfcc23948a44de16e7b1896ddd878e515e8a9911159bcc2379f0abda0ab467280aab7f7df3a52e9)
(pk 9 29 0x5634e01a324345309c88c496c87bef3b9d65659b56378a67e28b7690acfed2936ab0ee5735b8df76bd13e031ab80ace59ce9cebff8f1fc7f3408dcfaecde232515bcea894ad5a0ed2bd5da1c556271cafd2dff68558e584f6d6675fab114ac6776bde2865bf564b3710ec38d669d44ae4f8dc9f773d872a5a25f638f4ccf943b4e7e74b29cacf68f81283be125e8116ffc723766c30b36de30e9e56a02fe0065596e1563af2186b4ee214c9c8ae83acb4a04ece872ab44ec6929ec568a2175b8a3eeab699be742dcdc66cceb786fad99792bc96a52f6294b5a1166cadff074b737bc9adab1ca28f9887294d0b3d76a6932e45bea8e57786fe5f793eee286253c7701ce515e2bbda94779026b378a68c16e7ce59fe841350c52f515ca6f066cd86afde0a6728a13dafddc467c573fcdc7262d244b363db795e448ee077de09e5e1e05715f78b70a6ee0a644f2de37336011c8def7204d627d03796f3bc81ff874a1726ac21addc9eebdf78dcde34e2dda46b3914c45fab33af215ebf35bc3ede4d)))
(pk 8 18 0x67dfa89ada43ba044fa06566b221cc889c7b790e80409c48dd9c9f1189c8f75b49caee4b0a65b1df6aec8f813b59ab08093d829d12b87b893684e1d9911f697decf758cfff66c5751430da29a32433515cce355d73e23e15c7466f181325294c433db948f0ab2dc7fa2f233ba41d6accf66c568707429b78966ad4a623f5a3fdc9dc7792a7dd6298fe070abf9c97667fa3c470733c266f40c3a994b2dc6ac066d2b69a5)))))))))),
(br 186
(br 102
(br 161
(pk 9 27 0x20e20e577afd017e97c599b79499330577793363e2b0046c507e8b0bf3e44fa1f359b1739fe6b9949ade530861d2c5894cae9367aa69cbaca6a745b4cc165f5da8be9b8c7dcd4d75eeb71b9cc812fc77b1f1583e8a112a6f535aec0130a4a4ea0b36a58189d2913619f417c55aeeb0b274935067c9f4cf93c80416145a93398b74f00b03722b30b0c016c5f79f60bca4dbc2d7bbddc27b93ba4c5707abeab18e4b723b1f359cd8935ce18e6dbca579a85033d6fd8ff5e30dc93d0f126a4e64fbb1169af3e0aec6ef5e6eab1f35a58b45bad88dcc43dcda8b0d3e76ce5f4dcea916a3942dc5eaab0cd77fdadcc3ddadc582abb4e88b54d48fc84a7e586e23736a37d17d391af3e36c554a056163168ab7e5276cdaba9b897cc305afc2d2dca6122f9cb1282a9e5290c1c5f8aa7ebb2f9cc57c8aa4a56f2307fd4094cb71539d9f0b55b9bc9ec31ce669dade28aad5884ec7ebb8b1909f56a6a1d892cebefcbf2537354d2384c5ba893a7236354ce54847e9c44d7b66f1de2cc25fbbc81ff)
(br 91
(br 151
(pk 7 25 0x49e894af4ddd16a8fc17fc1f3bca29d27a4c4f7afd03ecd85af62748fbac49a2dbf06c37a223e6aebe697ff78395c96e2d10fb88cae823637a2b4490f2f519cd673b631de80ec3efc3f752fcd3be817ac39485494d4e85a72a9b442b5ec11d6039a8f90aa98aed885587a78b)
(br 93
(pk 5 14 0x953704e444f52eb413acbe757dce513dca89a9ec4275)
(pk 9 33 0x30bc8b74cd3eb71b96d9b088a8b637134499c27218451d04971416cb753d9c884cb3f0e82257f72fce53ddea88ea6a3e671633a8fd3506e3659dfaf7fc7f8a9b69e2fc5b0b37734e50995c878cf7a338e8e50a33f590975410d9db3d86254cce5c3c5649dd7a62f458ae1573a7b790dfd154869507df4367282e2ff88c67eb15d487e59762157b874f65b0996787bfd19339b62dced6fcea091a7476b7ff16a3842e75e4d47cdb4f3fdab9bd42a8ea4244bb623e0ae2aa695158b0596e135e4218b1d085ed0484adacc4e8844e81faa3d53c4c756123bc5911146da99ef735193da5499b5d7e754fdf42152e2294f3186f74c09f549d2913b664f21ff84216e6e7b353a9a69d05fd1553cd3057dd54f53156895c2b8dcd3bd04dff34d6bcea4a99c14563a95c5948260b6bd953cbd7b9f0e16f661561b16e49c55b30397aa273d65a5f1d5e26167a135798a999ded9ecd5e52a779492a52a213874d4f6929de37392d05a53a61d3d8dc778ab365956c722d3bde4ce232a6443abfe5a15d891cc34a83cfa6cdbfc6d7e7334ef41b3f61e1317c1b8b7fe8bef0e9a61323670ddc826a3ee17d3a13b32d46ac8d496e231a6f6c9e62a61354d7df65e75e5ea9f03)))
(br 98
(br 117
(pk 5 16 0x17e41fabb22114e9e708855e6f7168b77781523fe67ace5f8df3ccf757de75474ffd3)
(pk 9 36 0xcfea6ad4d3bd94c13134e749fd7b7b6138ae2b05428a2f79e7b6cd9d44249a19eb5defeb50f6f6c2682b9e9268854d67b7b299885359eb56f40cead709a617b666e0904d44267e7a5a0a9ecd5f91ecd58d423a0573db290307aba6a0ad83a5b8dca6f5493c7c3b63f40c99a55d8f7364cb7e0f98f854b7de67515359e9106d7a9535aec46570b74e9ca16f87a842de4c37cf08b39d56a0a751894d7b0eb98b6fbc5716a0b3d61b89d5d53bc6fee0a984de1b292547adf9881267d58188fadc4267a934ea91b50c3d5a206cb70f02b0763e9038641d0303d59694b5d7695eaa408652dceab1f3aaa50f310bd90338d17341fcf097d53be06d710bdb5b04d0510a122dc3a9d055d5fa4a949de902c7c9e692af304dcf442ed6ee209b562754473ad8b41577909bd61ee27575cd588579c1c7d2758ff55cc21e5531510f559e9de3b6d59d5e2f507e3209af610b5c5ba2cf5f4f6527d9026aceae3e279b63cea0ff5b85b56e3aa2af5356d7481c4a44156b8ad56e21237a9ab4f032a8f559e9ed71e1da1ff0ce22d4de45ac65e65303bf30c4d4d12e409f44ea352aa6728b5ec2d79cc3255ec289d6196e25f9456cf274a576266360a49a16f2a40fe9037b50ff8d7c34f30df608f6526775d3))
(br 84
(br 175
(pk 7 20 0xbf69bdc2c58bca5f13a57d0720f66395cc72a920e394270272de13b5457c9ec4a06420469c2dd3cde566be1d428c679d6fc9e08113ccd39877ba89cd54bfd3cf27545ee166f7d0e9ecb12a85f07984d0bf89423e9e62a9199ca58960e17d3cab2cda9f1)
(pk 9 22 0x1f7fd5f9bca29d13b120d96e35773a89d0a228d9f89d161f93ace0ffe8369d16e4cc5a17a61edc859dda7ee3793a737582858fcc4aa64f52275f47eb61d5ff45ee1f087a749e6f16ed4ce6f7b30b45c7d5384aca4ebc8e7887b66d488589459a6f84af0e7d53032cd6571625a11a94b4facf9d11896ae03bac8c91f357b803c240bd66afbfaa01fc8d6e613a842dca27429a181956698a7fc776aa6859c9bc52729a84e2b0abdde58fdd9e5a20d8a59b7cc0730e2b378559bc853b2046a7282a84f09fe66c5bdd99d54336677b3b84e2b1bda858e45a162b394a5f85e4c3ff966221409a45df146b63e1af0390f37858a7e8c47bc5427218a59c672ad15ee5946cf99ca4f109f35235ef70579378e5e22dcef4e8ff92d11ace51e5aeae89156674530e1395e7a309e8a1e6b79ca37e66cce40c50fd43d3ae6944df19087afe06ad507cef3aa408d82dd1a66285c9ce2d3de299d193592053df48414d32d7a90420737b532920ee5425d67e3593a5b7d2910fbf1cbef9e27456467bc15eeeb6a7660ab522b731150f067660cd62a7a2dda997caa0a88852e57231511cb7b534a9a7f437bda78cdad8d4b720673fe0f31acffa266ca49d3999d4a2ff113))
(pk 8 27 0x753bcf65b0f9b906fa8fa568836737eb303ebf964b66c66ce53a3954ff90302a4d495205e575ba9a1639527fe79669d028e8e5de4b9561bef6f0de9d82537dc73085bc1f67bdc2d052ba611c28c7fe4b7f96c0d8f8850481a574cd3731090b7a0b606ed6ece63f7616fee398b20a7481d1206826f39278b7790b5202ffad82dce559576eaa86066e1ed3a0f827a49a1399d0314df8dfe5618ceaa3763e93206670aca9fe0fe989ee6412dc52ef7b96cd317204ff339d47c283e1cffa4ad6930e97bee07d6c271b978716699bd3a3bdfe375facaa472d10e5a6bde7a33e77e9646e5edbcb18e64c00c134fadcb2a5e3e76b77b0aa543a3916058be47dadc282d7e95f72585b3dde3d8be4e99b7bd996567b4d3c9517d9ebf0aa4d04265b8f66e1bb999eb6398b75257)))))
(br 182
(br 110
(pk 9 35 0xab4345b54c2736af99c360abb15ccd954dfc5d4e62d5316ad18a33a25adcf57f52473a67d59a6ee1dd4e594897be8415c555e8836136c4ee5b337ea453fb57d6b71cfe4fbb53a2a9883b51582b3dbef0e5533677875fe9fa5224f795744a75ee2f663eb5a24fe2e1b3b81cfaa3d62a9d09ceeb39a409473ca5ff16699b11677285bdb5d6448f65596653a2501362f66c5acfbdb0a7fbcb6cd966de2bedbf4b3595ac45fbe5482cb7a539e4f95de5618b0985efca6bba25252da89de921b5db3d3d99b3540ce4d6679199f40d4af6cee66d13a6ff2d0b4776ad5f59b4d24e569c72b3336d61b7d29823366f2845a67f70b6089d6b28ff93e89525b9d615a24b2afce68665cea49bded85614d8ff8e7f27b96e73aee5088b3e734496d439e926f5facd072860675bc8100ffe15791bd425bfa8e704eb351f356038a3e827317528b4fab0ebc8b74924f3d59dc2bff6a271dca59e726f93)
(br 54
(br 151
(pk 7 16 0x28beff8f6c6a57939d349917dc6e158a6fdfea22ffcae2c16a4e6b7913f4ff139ee6e933583e7b059cd1611fe0a2cb469ec42df544f704eb0b01c58b945a596fcde41d335aaeee15c2c84c521e6214e91624837a30ddda6d60b2b1ed9b21e7f41f228bf77414eaf456fa27208dff46b7716e16a4777bc99fe166b44af)
(br 85
(pk 7 23 0xe55116c0fb55f8299bc349a0d16bb14ca84c2bf7f99b0533b7944e5b3409ffe543564d499bcdb33a65ea934bb3d60a91fe9d24daa67fb62f522362a52f4c82d58e45d14153759afc3bdbe64ce4552f2826c74c33a5716a8b9ca49af25b51449cd5319bf6d8fe986d30511393d9cb2416f0768ce22faf29ec14623944fee1bd4222997d5a246eff2d)
(br 195
(pk 7 23 0x24aa69ecde4a997352b0973a770afb4c20af529a11162ffe3dc48ff156b238f7ee5364c4eb38a46cf7d3362a149448dc5acd9d50b338bbdd2607deeb6822848a09ef4fe9048e15e2df4747aed169ec448e1d4c83eb30535bfd12d8a4b5)
(br 217
(pk 8 19 0x41274848e83ab62dfa99d0b70592054b7223368244bde9872ffd102b4fdc416f2dc986f494ebb8d6225f9b89dff17f09d324a5a35b38d6146bf709c8916e777ba87d44e88d130d8f9dea175b8b54a1d636c5a8571dc8a9a416f932bc3715cce0a2c161d0999ccd9bcf66af6cd5b4def321ef1bc0e539fe242bcdd14896702a645fd0eedb09826b362b6d43637dd99c142dd9b0d66e446bd31765bfb8c2893541755e4260a778896db58fe9f5a7321699b5096cf6473567dd8943b41f378f0e99ff1acff37a09dd3a615dbdc6f0a3bd107fd4bb3382bd5f45c81)
(pk 8 22 0x69a089d7713bee3bcdd256d3dc2a884ebbb51db794b109cd5a246ffe3d85505eead96275ee44ffb08d8971c9b99d7e1597e85b8d60c98bdff992d39492d817dc4ee1a4a511d339de61b36130174deca2bb7cce1d8f99b3386c577b84c9d370b76a495fe670e8b5a6f77705bb5821b9a9dc2caca107c998ae4c9b96d15eda0fd17ff49d0b74c26822afbbbdc15ac1bc1336f77d9331bdc2de0b3d36cc25269a9b426c50459eae422671be085d69559fe7775484328a82cee7b968162d29054a35ffb4cde2ddf86cd0922dee421d05ad94cc8fc38634d4bd96c6e6c4272656fb68269e3faa04af)))))
(br 46
(pk 9 28 0x4040e3d87b2d99b797bd3a01e8789ab79adf85427bdd399b2d888b93a9267e9a4e090757c4e9aa91bc53062882de3a104b4a4ceee9250c0e7c8215f6a49b9b1054a53a71d375a7c2bb9b57c4e8e9c4282acd8decc99678011d358dd25261e76b75e5b2743a92cf0046e937bf7070f3e2b44acc82d470ea415dc0acd8d4dd32271bc774eb3c772b9d52e7122d896c6e1d7bd12880ed31709c93521bd4888bd99b18a2b854e7db46ff445cf3c2929edbd428171f3ba95121512c53c22bf3cef52888ea8965678affa45373aecc8bdadd204a133d9c57958b3886bc58cf162d55328ed396848e0b7c27a85d2b3d790aff869dea05717eb8c90216e4097b0469cade45448182162720cb0837a99a027286c5fac7316c5a59a96250cf8eff543cce579490e86fd7124fbaa6f7fbcb9d2752505d536ac2d0ba50f7f3af500217dc1ac3cc2b011b16a5b0e99b72b3c5a0eb3c999e6d8276ad1c63e4eb53399b49056b0566e6b3785bfe8892c13d59b594d6a4b7)
(br 62
(br 164
(pk 8 27 0x11c889a4b724cd24d66c5aa4c390d9a956de170b35a4e32009e71ca267785a2bdeccd82c1657a4cb6222a7fcf8d32770ca116ce0b17449a9accd92059d54ff17730b5cd266bd0d99c569307cd79e0d93a92ebc2739856e145c2e890daec2692ebc9d8c9eb86e74d693f71ff764e99d2cdc6f1ca2c66f4ccf3399b3d9abfdcc221778710feb058048e93520578bffa227d0f3bc2661336474813cea293353d8f6de6b82059dea4aa50b3a40a0bc96c8e1562bff11f6215e0fb916c94c84970adea44de6b49fd)
(br 104
(pk 7 20 0xee02bbe79bc5694c24e515a74aa652ce1bed38a7d4e56a35b4fdb111ba96b96c6a51a73f8b9c83e55356fc3acd71ff1014e9ad762bb129254e672d6ec7c14d46e6a3f3248130912e3fec6d339b1a7f541fa15e01ffce53d5dd9e01c4e3107cab3e3b9ace5ea39d3511dc2888dfac4116b5213fe9929264620ff17b85feb4e4a1c3cf9ed4d11f49114b04fe8dcd41f93)
(pk 9 25 0x1e1e6e995cd6bd265ce7856b64cb3cd6e2bf0a4fc919c89eee9d558adc57667816129290f481758b038fc3eaf635c49b1028b05e79a6e56d23a740553856e566cd49933d0f5eafcce6e1bd127e58d33366767cfa409fcd63367f4818933facbb372668d29867237240a9cf592bacce5cbf33bdb15d8b54f5a12662a6731de377a9ea552b90952bcd764fde8a70a2c676b51fa93126d4896723912cda40acd0981b01c15848b5452d258712f6362a47bf5fc22773c3c30975a091c369309ca4b5bdf82ccf4e850d3d0b7944aa66d374cd29ca7c2d8ba7226b489bd2930ce23fccd2acd15369b1f1b75b204f5fa36d1c84fe109d14e2ce523985f5c612c4a7a89a0f97abf0d9fc5dce7cf53f9a7126d0ff8c6bf49a585457a535288b60857bd4e5399a82a4d0bb8b3d387556bf75b9b9ebee7b3d512371b1ec6e49a7adf9ab498b52caaf7b29cea9cf54152679ec5ace7bc924acf7a8b3d5127bc98ac14627a9464a2b449ca4cf3c6a47c2dd39f77)))
(br 127
(pk 5 12 0xd899b3593fa663ededa72bacf0bc89f53bfe24728e3593)
(br 94
(br 153
(pk 5 18 0xff5fc24573399b7591c266a373d9c689cdea8255333667d31de4c3751f7)
(pk 9 27 0xb59ed8fba089d20b3696e6be7090aeb348e96dadc0596e7f58159682f7839a624d6f8192d244245b98f0ee7ab7ead7876c449b0723959042cce24bee16c36d9ab62559532d47c2b1cd537b93bce85a734d61259a2b82c95b141c2aebd5f3aaaa6f7f53fdb5d6839ecd68882f78798ddb10a9ecce92222d932b53216e1672474c90f3f727facf7931385ba127b110b8219344f8c2b97369d649ea9d5ff0b7da22c4a1af170f36d8442c575da4c5413a0e710b64d67a1bb6cd6ee494ef113bb4dfe4be264d308ee6bc69f1ab162072d2066437c13bb3cce61717fa660e1acdfdc77473de4cb5b53bd57724d7930ba73563bc94fb4dc5b11690913eee2b2d324811dda9cb3caa77b78016d6c4a7356674fbd4586d81bb309c55320af94516e1613848894d5ff82bdb6f5275b4ded89eb5a2b31029f27f88eed59842da8f8cecf15cd49d6dc67b85f58de2dda69285bfdef894c4a8f54c2776261717b909ff3ac58a737bd85bed1be4c9947a3010299e56008573d5d637cc8af0f32d7986cd8ee2a7ce246b046f4b2b21e6f5db0911292b6a661e68e6b06f8f9ee3ac3336da72e26b24b0422d46fff2d259ee140096bdd63707d7635e2c16563dc49fed67fa39ffa66b54d33))
(pk 6 24 0x212a15af619ef5999b6c400c95a63dffe7c29020b7333fad4e4702cdcce2773c8e66e29ffe4ff784d896e16f7e2fe25a9d391d42bf36de60844ef2641356b)))))))
(br 110
(br 202
(pk 8 28 0x19466d27f15f2fbc9e16a6ab83e553ae2853d2a957d6f2d4cb80f8ba2969a75d8262ad15d7bca6a67e2bbfc9d7ce89d645a2013d46d0084c00bf80e512f99b0be57179f0997ef933ccd9a9bd24f6727d5bfe94d593eeb5eeb801139153a17fac5da9b2730bdc1f351f6651699b9f3eaced94e5515c072ae64cf16d3b2042ab2f8558994aeb349d199ef0be57c01f55e99a396199b3bdfe929ab2dd0456aaa2518be6aba75b10629d02633678bff45b787051f8aebb368beeb6b99ef4fa073e65b95b0f1f42683ea5553398d796c2c5bb4ce369fa18b6a521893973997c83a062fc910fdc4eb9abb11f15bf9140f12679457a1d7deee8abb6d6c4ef159a99b3566f93)
(br 222
(pk 9 29 0x3dfd759cc5a1d69858fc5b9ee0d947ac772fa74aab304e280e0a3f5d84f9562af3b41f8ca758aaefe89d2dc75bf8b73a8be2be27769a704cfe0104d20684588558aa8943f37342ac2a4f5663f4339fd4f70eefbef0e13aeeb2e79ce618042a7035db68b7394c98743ea316acf5171b5a69d3d45aec66baf05d1f6cf52ddf84ef0726507028b928354da6ab94eebcf39db3abe67cd0f1c96cee2d52b9a1d7fd12a9b9c1529c2673a84d5c119b4509c5bf5944809ce57947cad56d90241cf0ffeb07599627a17d3a5c7c1168d9d6da7e274eb137301c14db7626613b9ad301d76f505678747e73338b0b43724aca26dbf64e1d7584d1930accce5386cda1327cacfb76f986d3a30b6a7c589d0a59b98d789d11f5dc505c92883e7317c72ea0a8c944c527dc3ffd03915f50c55fd45f7cc21a164e7f1233cd4ef5d99b49826793)
(pk 8 27 0x144e451f2a1226ca517b7b7f46d44d13a9cc07598b705453b85cf97ea2573e8afee494fb7e15f5e6ad26f16e777faec57defea4f9eae5b4ef61c997afbd6449db7b9fca72909829cd4203acd0457433e9dc6c433130f93abb7aa28afbe67fdeacc54db073eb39f49d5395a320a89f7abc93a722f8ac57e8b6ff39bac5a77db1216fe9b53ad624dc9cda3f0393e6b4f31b5ea2a7d35ecf3a874a7338b2f42c5724d8a4fb82ac55122764a182fdf85f2a9634401351f30f738b73dddc2bd30afaf0553a61f2451f5165751098023329cceebcfab01c19df8a72ac1457cfaa57a7dbb64e6c5eabb8c8270482d6f7055d1430aa5f162e7398f59102130539a9efb8fabd21eadd7b625705c92240cf36f5457b85429caf627ac04f54315df34e909b53e399d7dd264def)))
(br 166
(pk 9 27 0xbffe0ddfa29dc8907fbf58b0f6d07fe8b9cbc423ed63f0fe2c76b626b16e6bb55878d43e43d1535bb3e8884d1452acfa334020be84acc1dbb389426ae9adc84eb8b8f5fd59cd35b8e3dcac3c80ccb36774d6ecca0813b6f9855f84f08cd005b55761e72f92254fc5145b8ab4e82c4e8b95717c1bdabea539acdaa7e4068f106c022dfac33df68ed54fb6a488baf16f260eb481e237c9b0f1c78af91d66fed70bdaa05d990c017ab68af91d879628086519a225ab9ea5c558b7456ac4ebe819a7586f991cb117e25cd1628682598e647dcd8484218d113224b159f11ff12e51453bd67a87cfa449dc8ca274d512a1276db53a3dd15fb0f55c8e7e0b758acc4eb958795cbf15dac75fd599cadaebc445bc9bde02fd515b4da45759cf090878b3099b3d86c6aeea3ea818e1c4cdade2a7af3a920848a9567f66561e5f21e0fbada672a484cf5335127ac537cc8b7265ab23c047b274a73c2c33cf14134f934162e3f13a0beb8a13423eee69f90bff87ef08d16ad94a7726cf879c66893568080272943142fbc217f8f3a14e9d6ba2a6649b470e337c42a17c59ddb53a387fa1f86e842e0cc7b7284d7613d2ed4084ca5efc729567fc5134da8a0f9429d17dcd67aa9d1f5211a9bdf64eab)
(br 94
(br 137
(pk 8 22 0xde59123977828b4994246770e2d9f02e1a485af51d1649ea99fb1058923a778b42baa1b5dbcac31bc949930c5e93ad9e0ad2156c4ebcea060b45912157e7793a7aba84dce82f62447782b5a08bf617b1cbd409ebcb124eb493fd575baf19dcc2bc5bbbcd3864fbd85bec41fc4e7909928576bd30dc372dcf681b6277b3c464cc3055d52c152733dcd862bb3d16eb309a75b38268e1c85aeab3e6b8ce57eaa48cf407ac74133f5157b1ef49266e516b77)
(br 117
(pk 8 27 0xe6d10563ebb07de502b3e9d27f8b493e45ff51da5533f83e49da5b5c82a212bca2cf70e3dbff0f56de134cf4fe252e3c61c2a70e424ccab76f09a39f12a5a18741b80242556252ba48576702bf367b1f0e9de23e30e14d899d443a77bfd120fafcfca3b467388a874ae7fdd8eaf9bfc3a77b620ab343cdd8f64eb347e734efa8571d42f95fd576aac84a9e54da73bac5f33a48aeed9445f8abfaae43da62be0abd1f90953aed2ced8cf240f95caad14e768ce2be251ffb5e13fecc23b12b1c7837150b7622b85e8ac242b97c563f2767cc7c577789d5fba8740cdb11bbfc9361217f289d7f4a9b1bb0fd0c1f33cae274eb84a257aea92a731f29bff2caa7eb25)
(br 167
(pk 9 24 0x1cf11db6d8b72b60e01e615fc5dc66a241122544c1c7719d569f16e3de7f03cc5bb6ab571e2b8afa9b5db3d76204d1455b4c152dc84cf955be6f785bc96c457f5fd58daa2f9ce6accd9c768b77eac576c7d4af820f8651e355fae4e6d240b7cb0f08bf11b176c5456310d9c4edfeac37bb635a27632c7f4f8aed8bd5fab2be714b848d5e4e3b8ed97eeede35923ffb60a96e74f3e2bc1528ffed21e6cdd57cec040a9d5336156d0e78bcb79a6cf558e6482a2fbf56ed8ed9bc44af9d9a01f271dbdaa0a9b9ab80b48b79939d16ec39b41127d9b3ad56eb15c3a5f93eedbbb626f0ed96f24cf7fe989355bd60c0471e7138bd52d657773693d696c48a443a61c156acc2879b4d24c4b8638f19c941bd5701db17cf6a9ad2569e219dc45ba08e3d8d650af3af9a4a2b90def4242dd8717556a70e767c5449cdee43bdc866db93b9b1fdac6b2b9c648c9abff98570421f55987187892e0a82bffb10f784fce9d59c48141dc9cd9e9b62e673bc57351117c9f2bc6e6ad25a5a73202b5588b4e245f339ceff38cf9ed97410dbaadf7a49ab39caaf0c67c7c7b2be0ae7a518241d335bb8337899d0727f521)
(pk 8 24 0x368896fe26c5b4e2b370c2ada90276cd59cfb671474ccb0b44c19a250ffcf29fed899d7eb3e26e0891e595c376c64c0effb3d3fea38bdbfcea2d3959a719fd30dd3f250476c2ab6c24db159ebca2b3b61bc8196691565b128be96a8cc9f9333fd4159d46e3895e899efadf87609b5c487a2af4fe43425ea51aacb8db053ee3d6678dcd5b5ce3fcafb30af670de4bb81bed6c40eb6cd64bfd3e2e3f0dab96997a96e7f87fe2eb2a968bb49bce5558b753880c81387379d6ea9515c0589359db3f97eea9f7915c9f3db3635b38556b199fe6e1501e619cccb112ce4b37d216ed392407d493267ac161))))
(br 78
(br 206
(pk 8 27 0x5102e885f8b090bc906ecc2fa29cd44a716e6707d873cafb8651c9ca3b13de0e9b1fb7651823d8aa7c3a2d69fb82be899d20458b76c4a3b49f51fa0562baf5fbefe1ca2331ef2be518933dfe0ac383e2fdb545012e2dcbe6dbb2aba1f523217f682b09bd177ee84909168394eb3338362abd0082e2c2af76ac424ab30e2f95c84899fa757543a66c366dc3265274cf6497dc6e77038cd339eefa1b33679769a6662a0817b467762926a13bca672dc5e65e7cd394f79ee1231794668b95e58b645da538bef50cf2fe8f7246f8222cba2136b)
(pk 8 24 0xb72ec361a66bdc4cf2dee1530beb59467c87196d0b7b4e17f25715a74f98723bac1f7bc490c5c0e131de6a2e729ec8ee2734042a0395c5a713544a156dabf545cd0b4952cac2b7f3e89d929ac892e5f00bdaa588cc075d8b9d7f49d2fa59ae640acf8b7490e3c02e7c54e3fa74949e82b1416ff7d7b6712fb4d7ac39ca44f5cf82af617d9c9320542423945faac4efcc039713e2b6516e36af180cc883a74d5d98c4aa6b08ac21efa66cec7de96c5451ec7bdf885b426ae7c4242565598b739eb5a4f6ce9c0b89698ce7c577ccbd2e818756516f32168b764e00a40bf570113e0a778b93250ae2745b89d9264f45fef7b58ef44817257d353bdfe6f3d8a8b5ee7fd13fc2e7c732e61b389d0b336e9ce730b0c44af7763cb73dc9d6b50ec54ef5))
(pk 0 0 0x0)))))))
(br 198
(br 165
(br 139
(pk 9 27 0x7ab26ffded8464adafbd267b279a9b96187fa31f92759c48ac2704627627b27bef00edafbd0f4e933c4abb5c25eb56c3ff66506e8dfc62471ca6c13522aa78e3b17b56bef49d1363d783d5e9b1556d3ef72313fecd26789fff394afe6c5ecd89af49cb15dd6259139c3f6d9e7631ca74a3b11cfb64bc7cd8bda4a4fd229a6e527f26db4e4ef3d93e088d2dc4f67794f244e8b9c9ab43cc5a4f20d9a79c824ea33893bed8e7fc462ba093af9d11f9b5c24488c9de247225b5f3728216a4e9252976b84ee7a9e0648e5bfce4b2742aff6ba88fc3170df8575ea0a4bace559a96f1bd449e7b630aff6c8e465a4fe2b8ddfe97b17de39456bf7959a6ace107c5f1fa58a99b62e7f2216c57f937a31e536e45b5f8b7031a5c9163e717785bffc62961f55f7b621bc115c412b76fda26c8db13993fa7131cd5aa9bef0c7da6fc30b7d8986fbf9b3638ce23e11563389ecb504ff6f7de37d68b73ae498cf6adfbae1ef5e644ca816305ecdce15f5e83e5b82a9b0b7d0216e268c378896c65397d0ab12a65c21c3927f5362d236ba3dd)
(br 123
(pk 9 28 0x1d5be8b69d1495566c34252d4abd25bf8c70afd026329fd3a29ad23ec413716ace25238762ea936336b616c6455131c3763874fc8f2cb33dc2133364eacdfab1f8be0f9af3de3bfcac7fa09e927384e2f2f963309bc59be5cdf9e4dccd8eadd54e8fc89bd2fcacbfe680f6fc9d96523f5e83ea2a6b3d5945cc4bf29af25bce7d717546e66cf39cc565fb9c7c2ea227b442484b4c2539762b34190f4bd5269d9826cc9ef539fab394b8f7f0fe5f6b6a9ef5681c7949d30b3ce1cd8fd5358f9b6a126e408c7e25d88cc855ed98670b92fd190caa273b62e9cc7717d2749bc60e6fcb545b16f05445dc2dd8f8b496f75a2fc4e96d897e9d7d47ba0337e994654d17a453a3dedbcd3ce35e1c22af9e797f7629ae10ad1319c946060abdfd18fe84e9afc3d31d593c2a729a6765296d698de45a0cae15693cbbf6d43b12f0e0ccbe0f99b2ec5fbd424e16994a196c43de2274e113258bd9709168bb57d668bef9ecc7f4c8ab3564db6203b0c998320cb8c2f7a4bb3426adba5ea59b1ba4eab4bba27296e7d1bdb61e653689ca2fa3a3)
(pk 9 27 0x76573ea34b3f1116e0aab4c2966e0ae90ece5ee9d05f373ed0bf95ad2c3c6057bc39b949fcd584c70aafa8b4d05eeee3934fba4da67716ef3df9f7698c54e485bb363eb96799b3ee182bb13cad8b526417730e599c2ec30a9b9044c637716b84c27d1c99bf267ab1af71064cebaa933984d2c6e2dda63e0098e363f60927eda94a5708f3cb2ff4087f862d2fc01d320899ddb5bc2d33beaffdc66e497efad89177ae93dae72942d7d88b88efc79d844ff2fd09b0c6f1be09b1d3514e839763a7ee4c89d4f23b925b627e6c427625be94f77d3793f482a7bce55116e78ce6f7bc90fdb541281fb35e9ca134952698a71f7b6f263e135d6f77dece63e5727426a204ef415291c2a7269b7a65c27de6b9c30426a9524ce3b24a78b4a59b35c9d3843f5246a229cf4d32a666d042a445353c8d2c5ae292b627416a88aa30fd9dee4f384a5dc966e39a7773ae2fbc503d398e2abb43cd6699b410aebf0aa91dcec5bcf0ddc85b16d469a2a4f335663945c4c7992644d0e75b4ceb91cb346e70afd769304d66dede7a712a630fde385cfd09e6fbcefae75a923336ce3bc9169b1055ce3b7de475da49ddd5394116fbdd7b)))
(br 183
(br 102
(pk 8 24 0x11b3aeb365ff56caf22ad4b327504e5a1508e773e49c46de7ceb36d78abeb11c6c4743057697e0f5d68e0f855b4cdbeb9475f572f8ce2c6f1cacd9753ebbab93db48d3a55c47461529de5a982054f41f19ad02cca595cadb4449a36a60e3c9fc4a8e331be95d6728550779965d88cb7627d0372da98eefbb5e46f3fe4d8be0add193a2ba8b98cdbfdca6817507a7fa330e1f2cac62fa948c2a6d9560b62769c25f49d0ae26e13b13ab9e7d93212e505bfcd1e6cd89399d9fd62fcf80139bff6de8b14b0ccc4bf38b72790303940acc132cd1d7a993797cf9e0e353eb23aaea2e66a7b4fc37a6ccd99c5759413fadd9e8776326732dbcbaa67bb91d4ac7c6e23160b22727d0edca66c6e82134988a5bccf9b1750ecce1dcf85a1273a63ef91bed31)
(br 70
(br 127
(pk 7 20 0x19ecf859d84df7b0c755a9f0658d86fbc45e7fc5384cde22fbd8657bc78761dc14fb518e364fb382aef2fc43d26f6d3bc3ad31ab9f0544e974b230647fff030b8fceb2ba8af4ce17bf1a99d19446c5fb96edcc175397a76670991e7912bb1da7c44e62bc98929d9a0419353953abf75966571fcc78a7a24fad3c798779e994bd7)
(pk 9 30 0xff056584f57a639865f1b70f48266e1d34c908cc8c3ff6d49720ab56732ec869366103155299d3a8c724fb3a4ba612f4a870cee3c3a6525790eb62decf0662a63b0c92bb83efe513124b9eacd23af4cfd236eccde1d49047c7a48ae3737b9092ff9109aeb15cde1d4967aa5991ca46b31c89e986f7f692d3bbb3ce6bd1bdde2b9184e0faf367e27904ce28e5f9ae91cb9594c7335bd2cc36787357c8ed59a7329d3fc4ecf2e19ff340f8b49cab4574927f4cd59d8fe99350647ead356d2d34f20e22d277233db66c3a5b1de7cf39865f3534da44c7673678df9d147892c2ade72da37491d93e4cbf390e9dc86372fc6e9d6d4f99b1dd3d2466cb8ec77cf145dce53946274eba704340de8e566f0cd347356132f432930f41f4c96e0746c0eb87222b836cda085be78e63d264544246cfef9c66cb057db5eb1f06f7e66d7aa3266184e09efc2a1e9272cffd8b53fc36826a765e6cf74f1e398a717cf3ce2f8fdcdb6cfbaf2ed3a2db90dceb2754e1d77a5880a6613b3dd44e9debcd9e777349f2b91a5b393e7628baa4d0eea2bb69b6ab59eac3d0647e412d98df84ccdafbb5153ff8b))
(br 110
(pk 7 22 0x14e9fad5237f6ba8acd3e61902a4e8ffe77a5ef927e48cded015f98b4909cc832fce0ae9058f73d448cded36d336bf5dbca066a92721369b2986cf3ab68be270aed882d19883b678af3e7281b3844f97b7b4e66d7585fd7653599a8f8d38a2bd15737653c98f5e6a11f9acf8576727ca365792d9e60a336b56568e97e9f171f9fc8ce735d8fd28a48ae363593)
(br 94
(pk 8 25 0x2be494b67f8b9d7599c928eb3ccd8eaff16e984f33bcfb3c3a5e6445b861259fe26e35619a69d2bc962bcae4fb9073a637354e99b92258321d3904ddf0cb705bc44effcca4c689762a2f6cefa472266d45b8aecf17cef0ab7861cf8c513c526eb338ae2dc129e1e99dc67920cb3c6e9345da75f3b9a2b84fb4236acf7599b1a91075bc6f753e7a42ba1bdb6d3935e4c136211ff3914e13355c56133e4274c2bf3d0564095abd4629d7bce8e27ad898f19453cc9a6e704e5f27cee0f9d43a9963e72ce7ce2207c57ac37da3ae7cce73a408af3120b78eba43727d9e48b)
(pk 9 26 0x5dae8c4193f82782470ddfebb3faa9898fc2ddc6582a0704e0f8ec7ed0266d9c7bd3a3f91dd5a263e9f679bc3a77c9813498aa84ce8fc8ff41397e2ece13065a62d7d4b7ce4751797f9ff19206645696e9372926ad5f8b73cae905b12dce45477beed05be58f9b6a10e9cff85b89807b8f0afb359a1c8ab4c2cc422191caad9216e3b274ceb325dd7d7fb628e499bc2cf3b4cce137fa89a8b665ce5f8ee2ae213598bb6991c763739b9cb61d11fa16f45799333e4f8bb29b15387d559620bc4ae2199b1b29c40e826382cbe4113033a37e09eec0f970ec6cda170f81f3b0dbe7f4eb30ece31e5853f5eebb32747106ffd677a6f556038ec9d219870dffe5c2efebf0b71d46e597a594bd2df62199de639621b699bd7f9e226e9870aa5fd362cf0eb386e9f92da1fefc4e8d8edb5444f408362e0da741f5d9fd12bcc5733beb684cde2d49759cc4eb0db525fefa6f778ec4f87a13b9b1e6964313bb524577d1ddf9778b3614ff4070b31d7)))))
(br 159
(br 201
(pk 8 26 0x384f624f3f2cca7cd5536b8be09c3e038f67743357d7e9d0b49f437792c8d26d22fbce4b7f17486e13f802ad573470dfa90b13f2307c4c437ba59fda4ee1375007ba49abd24e66caa524f0989e23f5a452f6111343da96f3cbcd02775ee1f0e50dd4297096cc89f771b933f5a4ecf2234e97e9f6c658f77a7b93a13752f43659a19fd4e98d26f99619ddee4b275df247b55c99bacfed5f154d1df97a86202eb3853a559555aacf736fdd6e25af24e7f6c4f673ae94ac7692fdbca5d37d362e1156ce58f61f27c6c5f04ecf7d2cf4086dd6e6af84f94cec1d91d5313362f38b3f9d5716e8084cfe2f9193f7357e555221896369d13af7d884dd79d)
(pk 9 28 0x1c4fe3f1872baeb57c1f2ea93cb7a465cc8c8b129bf04ee612955a780e1f898a5bcc09ecae2ea99b5d3fcf97ee73bd2dd6bd27fca305772ea5e97a24d614b3ce57df473d89b17b0eef77407c273a95f4b73436b33ce66e7c3dcb0b399d444ef73449a360f82cec2ad3cc45ea7ce61657cd74f232129d4594abd8b57c61c4e0abdaf3b0aff47a26cc3ae8253e7d893a993f0bf7e13aeb6c54f4af8205577347e73bc97a862dcf08255fa91ee3f734e62dde50dbaf353bd1332f88655984934afaaeaac75956fb2ca57eaa68117dcd2c53208116e3b678fc55bca1e86d7422042bef6aac754e87ef2d299875f81dd791fbf3b874bf9f73493ae9ef2b9872742bb9d42eb794bf07c9d618b713aa54266df43a336de7727eec649fd5f13f1913b3c139d81b276f4aae637b62370ae3aea5d06cae070087eeb2757ef2acc4c5d5980e2fdf93a3b5ea7cef3d8b76d7a3708bf2b9bc5dbf9615d3e96daf0abd5f3dfb89be2c304ebf7945c4c8799f994fe8775fdd5e692a53619fc26aac7e7d58a90377e3cf2dde492975b57c7b2d61de93e6f751b19f1c2ee15716798574cd97ee5d5089692474d5f7797eb3523ba78e7a429bf6f2fcfbddff4ea0193))
(br 177
(br 201
(pk 9 32 0x8f40be962cca0f8fc5f679e7353add50cafc3355d2ce50d5190f4259ebf393fdd5daba13dccf86d7aaa2751c4e9e75fb63ee21e1f97d576c5e45baece52add544c7b4f9c989d54fba9cf94f8be7f89aeab3c9d3fdc4cd405d6ad39c9e2a9bc80a4d39c54c673fd38be93ab6f72b46fff1630a7c26bf37ab6ca17c9f277c93e168cb6f738fd508748816eb79ff6c6a09fdd21c2135e55bfe75fd0a8de5a22f7697b184dec70558cd5030e85a7c63b9c455b745517cd5e550ae3cc75f93ffe4f3796e07d3eeb321bcc7794ea2fcca8480916961be6eb424f086fb153823fa37a06e45a6c548dfe56a1b07c0fdf93c93b3cc2774fbdcead2350e96e1a8e910756e4c753b8d02bf8493a0da1e539fd767c8c69cf15e1b5fb627527bd8275fad8bf3769404a71883e49ceaf2898c24eb786f760aa266ee6baf79458dfa94d022c4e8eb483e44ba3dec4335f9cabd231884ff49fda5d1d9cb624f162a738cf93e5bb482a26ee9c2eed79d08855ffbf153499fc7ff954d1d9fdf560f9dcfade1149db5e6813953a5d1d03e8cf383ac3692ef54938192693a9f6a17e6f3ec23503ffe1bcfed1aab55a5d61d274ee49cfaf3e782d9f52a066aeb25)
(br 210
(pk 9 33 0x7731dd0aa7cc2379ce1975edee523d8e73e61619d4d5b1cf1ed6c17ee888df7ff4d8e906f6114cff90b595cda0e04a5f05bad542ffb9c749c415ff56be62b984b16d5a509be2332cae3ae4f96e5e9caabb0e1be95fe2dd8e16ee72e3c2b8dc5ec0462d371f4a404662deb90c6f638669c79cefb2c74eaa2ab1ee8bdf98ec8e6f7bae894d421d97d1cca9436597c8b7147dd6f9c75e6aaab55c4267321ef290d741953d04a351394e5c78e3cbe5c7bc85f38f5e90c8788e66b894ee51b6ff4097bf30c4fc1a89c4a7f3463916e21aa9cb5711d42553b076f99d5c4c386c5bdea5ec406476eb1bcbeaa43da0462f98cd5eab54a77155d4b841cd9f15c9fcf2dc62681e2eb75ef2847aa5fe185bc12ff493fe4e68d975a9ba4c1872b96e0844b71ce76f9857134f9f5b95a63c9399ea40af05a9b86a57965fb4088fb8d788a575c2757699e4321e461dc37739a1d0d8c5d7b483b79bce17c82c7791718fd1e52e522dcfb7ede057b78eda9dd3e9d3e63b90efc4a63b92756a9acf3575e992b875a49f3b754c2ea1d9ca11384eaaa39762f2be619ab48cfa537a75e49cb6f2a1e6810d9abe7735f54e293f1ca8fff25)
(br 102
(pk 9 30 0x395fab72ff97a2d4f4e76816d79220694f7be729c2d3e721d297ba98d3a84e7334b2898d4db152aabab1a8dff5b13112ffc885abf1d96c262bbb8869e4f8ece555ce49e168c4ca59abd37a309a652c572dcda8caae1315df38ab2f8ebaad572d8a3e7bca70be6c57a5b88a64575565399a738aa8cbd19dd39b04ca5baa9c7ae3df32ee4e16e69c9b2362513e7526d55f4ee335a99275f927b426129f33b18a385f01e6aa790ae5b8be3b0b71313298a9e8bf55589e466daf334bb7a0cd0c2f9a71b5361293f3284627996e4f0b7124ed4ca75f90c2acbe3109432132b9b2c4ca1293db117594d4a55de84bdaaaeac2fb6ed78994b70abab812a3044be462bb128ab7cc4ca128c42db1f9c4358ad6e2aeaa24d7296c102235886616f9385bfcdf52c6694e2aea616f994312b8aa190c2f29271da388afcbb89447cca4f353960c8250c76255873dd16e31157fc2cbade233211eaf94ecca2ba7c5588f890f27aab1d962d88e531131fe22313b855b549df9193c474af985ed5022f48e1f09c479699278250b7462cae54b3161c4708cb75d50b5311c6554626f4b1a9898883e4eed04cec3bc4a7d2b863b10ccfc1a96e8cb6aab3c9d15c43ab94e1577a73a9)
(pk 6 17 0x53bdacaf23bb8b531c7b69b6f14ed284ee44c267a7f62394636bbd289fa5750ab618b4e7dcc33a9ec935b130874b6729e0aba5d211bbb62130e975bd04b7))))
(br 180
(br 110
(pk 5 13 0x235ea74538b7ceff168fc57294104aaac1339b5c57f7)
(pk 9 26 0xf9b6249c47c2d75b453f7fcda5775b9a274e2a47e2acb5d0ddf8e55d6bb4c7ee6be62be797ebd75b0e2757e8c6c48ffe765e96bd9ee68fcb6222cddc62574f97eeb524713ba5f4dbfe92412dd7431caea71db50ec9f1169a744e95d24097dc17cdf01690b29d6552b5d2f892deec735cf64ddd18ec397ff313e2a13357947321b8e46b4a154eb4c3716277dcc2d8874bffa17d9b03123a6d9d9f09d479e2a8984fbf8cb7469a51f96cce98e6adeefaba425cebb7b16d185dda953ee6b3de51f83e24e76daeb2757a61c556389d4b0b5a8abefe5d6afa12bd66c6a93bca0f845f768cdafe7cfa2d1367c043b5e8cd16e5386c7ff3997f85effec44e88f8751b9a0f8ec47e53eed493e9f34eaec9b1db53e9bd9b1d5bf06511ffba275b7ac7fa754d351699b17e7c61d011fbac8f3e4a0be7f96e31d3a53bedd3ff684e8b780be6b2b62fa53bcb56a7a73b7a5d9f154a716779aa98939821e69b7131cae399d9bd4a5fdda388f2c73bd88262d4c366c6a72aede82dfdcba6e6f31dc6644637aeb952c9b2e9ee5bc3cc6513643cce5356e7fa16d36e2da96771891cdf94c3799b46cf1bbdcb65a156fdd66c4b7355261e993))
(br 102
(br 219
(pk 8 28 0x784314c95d1956aa757e0946698447ccdaab4d6ef28d02d88dcb39d99b54e530e070323367bac72a305b95cfc97abe5991aa8570f9fe7fb95f9a9a6f6313b0f6f6c5b9bdf57e8e16eaa6a153ad4a64a7ba4c8b73789d4659ffe7525fd3999e8b7f71567b988f7a6277ef07709463df5de876232396ee683e1b793503e4effafd04f659dd2fd9b0b4570de9949e42bb37f42759bd5f0b53c72be73521e0f8fd5581d3b09a3336aa212f75f98f156d5f2a8a4d38c762277ae7c4e903963f09ed)
(pk 9 27 0x138fda9832f290f7ce589a647667b8adcf66adaf5d7d4cf58f72beb879caef2bacd4df2c9609cb4e63604e8d2c26eaf8b318cb7f8325539b3dee938271da74f7275d42af9dbacbe5894e49c13d1da6b73c228f9efd02f987a23e3109c668be094102f23f52699bd74617b6a64d94955b17d4f9d5ee39b534beb17ef56d6693acf794992dc337c536794cd425e8c5e54371e308f4b34b671e6999b1cbfe163175cf8de162faffe966a86e8f796676db064cca1e13b275e52beeb064ea1ed5c2d7baeaea42b948c60e3ddd76672918ae962931d883bd7bef19233ded026d8fca57ed8aa89d290cd9a9d4e59e62138665705aeaaa64128be3f0b747f3c24faf73994af5fe2f9187c463597b44b1ebdcc3afcaa16b622ab3625ec6f46a737283da1393b758be751d4bd3b30e064b70b74f3dfe6555f95c5fbe6bd3b7584a5faf48f697aff36e817599b55d3a5ea92ac728368c4672a5a74cd9b4fcaa0f8be3cef709a593a6c548a5ee31739d4269d8d8a74cd89d75bd118b637138273b55c7ef29a8be79c2661d7ecf0d78ec7e8e17c271e8270f919751caaad497a3b55ff89))
(br 201
(pk 8 25 0x4e8db689d3d9de4f6f232a72fdd41f2a8be3b0b7693713a2c7e0aa5a4d39b674264b5eb496cc3a323f67a0f8eda6677dca69bf3c6ada63b4afcf6f71874c3684a59cbf42f9ceb3ba6afa7769c65cd391899b233e556a8fcf3afc9fda0f84c4eba8be551c9a9a7f4ec4e91e7a6c1b3ab5e84e1e8c41f17c7eaacaabf520544ed5f2aa3258bc84cfbee2d6b9fcf772bad7ebd293a86c1568c462ddca6393c63a95fbad3a6d0d8ed42eb394632e64638376666c0ad6a30f41925ed3f8b41b728c5746b9e79c6aa45f389b4cd9bdee53be69bbd2a8fcda26ceda7e53ca1f3dc3a16eb25)
(pk 8 22 0x7599e9d0af7e61c5f2cd7e8c3bcaeeb63e3bcdde71f8b5e5d3796349b85d29f5a6cd8eebccec1b7b8e85f2ffdca57aeb0ee586ef7ba4e8a7e86de4cd9f74c1db9519de7c49a5ea916e693b734aafa74f7525a8962a522dda0cd7a290ab952de453d609e941b5513638f2aa85d7ee52bddd65a7d7175eb812a94c77387e58af53c7ce3d0254715b9bd55afc625507db4c39f4fd7aeb462ca17aef2f1e3f16e3fa914b1cf7a50cd31c1e65fbac5731daeaa5d739e571e73971f4b2c5504df9dd66f6d295f38fd9e3b50fccbd1b15672a384cc81520a74aa29bf173e819ab1f61875d70938b905baeab10963e9b6c4efa4f76ac169e7b0570d88f8fd7a819845aaac879ab92b78d5956ff75))))))))
(br 180
(br 166
(br 112
(pk 9 28 0x6ac2d2d8371bb9eb7bf0b490d99c66d449d7d7586ccf3fea6f3d5dc16d56d585c7fadfe18370472bcd8e4780af4f51d213b1109639ce97990936776198e13ff3c0665f87397d587b9b5e94ed8f12fd9e4f86c9391454dd121d38af31c8a874b6cd881a7e022253564d9ce1329dd7877e8e3c15bd23b620575f8b79f17dc44c1961e8c9fdd7af6127da3267a97a619f112b66e4f33385f07c102c3d9e895e94fc4de679699e85b3ecd85a0b48471eb66f3ba0b8b937aa713dc32f3639f7ec75c934fbacaf9d607efd7a0c866c25879096399d0d99c33c053a01bf5bdfa7e03ea4fc51375e5fa128c5e6fe84b9c89337f393e557591be77de67147c1f2dca7d026b16c395175c0afa8efd50579d33a0e6749953c057a7ab56824721082ee81b3fd4e58e225ce3a01f75fa99c6699d754102c3d7a539ea997b6a2cf1baf58f0118ee5e22124292784a709a83b8af457dd6670e99d356773591d185b3930909ce6aceeab70a99d40c3a479306cb43720714c75fbdbd8bd81f0ab1c3ebfa8b729c8e84b9d1120fc05ce44de947625fb5884b9c1f7135a302784a2629ea7f4245f29ce6c952a3f3595f3d51426476d396abff)
(br 182
(pk 8 28 0x85eddd034c87483c46b22923be19c5c984cd99c89710efd1ef4c37fd1ca0fa8ee42ef1defc556d7599d7a7ab0cefa73e3d4f5e26b6afae6d110526ee8913b32d335b5639853fd7eada732934f12635f515ddded9c625d79eb9e72356b4c874ce3db1533fd3aa7deb16e993fc97ee24e9acce39d4e6e5f84e55404f5f27f395cd3983e6ac4339b9a6fa2213ea5593cd7fe2757e4254e0f9329ab15c57c21c2457dcd07f4097fd629eca4f0272762cc99c897316425787759ce824f5135a4cb7105ab35a38ff34d05ce81fa8cea1325213d6416b17870fa9c7103cd940cf91cf6e4c73a4d9cf50b412dc84a4de45bfdfb1)
(pk 9 31 0x17bf5f5c59e3716e4cc7f7e66c273386ad6267310d33d79c57bd692d89655ef3635b9c80af5ab3af3adacaf84a8a0f9ca0b3fcd4cd99c4cada1643157fcd7f484b1db115f094e705b94738a0ffa82ce55eeb9c9a75c0624e255c2644cdf7ed7155da88afbaf7cc2f8ef09eb448995ca17dcc6f33b9ceb2b8b78083ffcdd62de4b7a3f9bd4e78fc3db11ac508fbe6eb6ac3f8be66dc512bd84b273562dca7e7484a24ce5384e7361e8a4f6c4fd3a3d5fd15f34f82d091ea17dfefd761b39b0f4522b1c63fc7b9a13be62a924364ed8b9b0409145f7342765265cabd239561ddb5d78b70964c10f80f92fcbe17c864cdcdda5382b142fdcd2fc0417179d3ac732d7a8be6ebc368c8ee67eb1694554426ff6b9b012096e2a8997ac582eca7d7587cff05f5e2be4ebac43848be0cc51d7f3856abba742df532f1f51d7012a86e24ebf1886c5b8128bfd64309d3a0817341ff54cb1c24bba7ce5d7985f53a2dcaaff3c7f11de2dca36bb9f5be4eab)))
(br 182
(br 210
(br 188
(pk 6 24 0x3e9337357ed330e2b0b55f1852d6e23e4e8dccd94e310c76280862f663ff265a880a6c3d7d10b1f907bc46ff5)
(br 136
(pk 6 22 0xa54f8ae72cf354c85437d5375b9a9515ded261d2d84e922d412248a88dc5567bd49b3d53abd7e11aed1370f32f68bb8d8a6c3bee1bbe9bd9e5b7ce675ee1d7546f53acc58db47)
(br 89
(pk 6 16 0xbf9f4163e7b5d065248e459920ae8326db9c3af28216cfbd0e9c84c35e14e733696471bd292c2a77bddfee2162dc770b7f9097acde32648e3716f26f5)
(pk 9 23 0x7fafc267b794fe99d65b92d4bb1362eb2ca5b96ee3c823a39d14db63ba40d4a930383d2ef5cc94afbb479528b74d85bfba098eeaa8279a381e64ea7de527a82fc38d4ab2b88eddc40f8beb78aa9f1b93aa5f50dea71663363dfeda8a2a899258416f71e133bf54f6717f9de948b263dfa94e7fb361ddc5eb4adef216fb12105bbfd15f4d5c51de4a73ac8613a037af5a26d29ebfc5bbdc5585de8d896e8e7bbe9ce6bd602789bd6f2e82ef5fe6e2f7684315a5055b16d4d8cfa56f0ac0e8084ceae2b066cc26098d79bd1df567971f52ca4cb3e9486137b88e5b9e5ff0b7ba2dfa986de1d550def767a8a38ef16fa528ab62f249585ea0b1edc8fab9f9911d8cde83bd4db71ba427130d1c0bee4e8562c070a752dc7bdd6579929ffb5eaef54c66c425ebb1ed34fc4b62a53fca994bc5ee3e6422c3d8abfd4a5588e214c89de2a2528b7bfb60b529bae88ef72dcc652f17711cf1f7ae9db11d99b156784ab571b6bafa6f0b36b77b9322a13352cd6c44a4cf96c421e271e52af4de16ea6889ec261529cde73a485bd29c7d485b1b8f64d))))
(br 66
(pk 7 18 0x698d616903ea35b3c9d35058d5be899b891787a27b96a7c2c7d69c4f5fe105ade27da9ee895b9453e4fe999b0527532889eb05969586211557284eb785bdb110e84cfb3e733eb9c4e5171933d514bc38d5ca45a2038afc05895c57b74a5353798fe9ac453e8e3881ccf6f0ecf458abfab39c63ea5393f26225544c73778b6d49034a6b3d9caf24737)
(pk 9 20 0x954716a27ad89f3672b1572bbc392dac2df244bc20ac32f98e6d7acfa4e8192b35eaf912712df51ac5639866cc39c4b0c33de95984f5f74b2251c476b24abd0ea2bd4f7f6a99d66abc3ab54d67b63e929ebfe737f04ebc3827b335310b5f64c1acb4cd83eebbd01c867328c491277336fe10dbcee6218862eb7f5e8b7fe0babe2596e986214f137a0aeb139e5159664ccb5d6373993288e271fe8e0cc4bd42d09cc4f5065ec730b7fdfc1396e4c2d3d7e60cb52bee73e696bf45051ddeefabae3263e6760bf870ab0edfee3c7f2af3d58326984fd60328ae40bf90c56e31065cd39c2beb09ea986213289dfd267339c19390efe93aff29e88de378b64dd66da28f5585e1cac1035580e2adfab35b12a25d6d8b891dca0b1ac29d6903abe6affd3e97ed6164811cf57e2554f5e25134cb5ce7abac4e4f958b726158152b2f0f125a5e1fe8a79f09dcf565d357d16c98d6e6d1bd2f0e7fe7874e4fffa6af8b3994d75b52f5467ceb138e61964cd88b74dfc0a93728d6c36b49bbb6a484d15a0986d43a3bfa736dc4c239517fcf741d324e4a36b9fea3e3)))
(br 194
(pk 9 32 0x2247a853383f197d61cd5bad2cf703eb925b5b91938f2abb8f6a6313ddf51c3d79b359213557ce9d7a1af49f7f27c254115c6bf5e1b7589bf735d1d7a73b13090c39204e67b449f7f57a45f7baadf5cd738f2130735609571e315380b7f098ae8c8add87351f1a53a9f21ae3eab1884e55f57c89c9c4ee1e33bfd544e84a14ed24cd93a74abd78aa2be740ad3b55a27ac8e1fceb9f30832d71bef5242db14e91c572ac2477925a8b4f7041b06e4b2e943efa8dc47ff2f59b354b15c75ff52cf6138488e2bf3a0df5aa93a2bba7b82b0c50784bac196afd2d56e703d7eddebcf6059616ee9b99cfba66f3b866c4fac2d7d696a49a5550fffce70dc5b9dd5aa4dbfd127284cef4e8baff6816c5f6f78b585dfb855c4dc5666cd52ca77d37b48b4e73dc98c390c15aacf56a66682a9d3fa4a19b94d9e630c55a7ae7389d6ac9f2d13b070b5d662168aef47d556095d6724ea2532fb9a5ead6934f)
(pk 8 27 0x10139bf784e9168b737bfc85d8f06ee3d12aa424d2f2aab1d83ed8aabdcd4cf2d072ab6acff24d2b59ea9320b58ca2b4c90936a12678534a5d2aa9259c577f8ac5905ce04cb33ee334e7067d586826b15b629e13db6ab239ee329ad32894e8c38ab4a7380eaad4e31c48328aac4db457996c59e69ec3c0723a592dac970939c566c54e93fa3c20ca02922ba7c32a891db135a2587f131aab42526e53c7b183b33743d532a12966ac2d126b5561e476c4a71698739c66a658ce531))))
(br 204
(br 194
(br 238
(pk 8 27 0x15c16ca8637a384d75c26da8470a6c16e549bd514736b3a8af5d98e4246a008d799b3a90c1504ae490f9ca163390fdc129092ec5a1fba890c7b997e9636aa4b166bce63b38cd6d780ae18926d94ce53abac72b58f7bde135d4956ab59e70dcb4364fba8593280216c98d7127318f0b4c77e6f26d54df59c7596aa7e1c3ee4d85913d61e88f034575e33cb1c2eabb15e63b9ca10ae1953ed02317150bd5741f48110cab2dc235f5963c579874498e330758c9cdd79caf75f83e8abb70d5625c245afe3562dad2122fe123637b3ae9add65026397eaa72bdcb2f1569ab30e24d1df7e19457bad3e825fdd04d1661c5d6dfb8e10dc9470c98dbc6927f5698e5b7a4b0d866f75d9ca73aab30e2d95)
(br 165
(pk 7 21 0x9684afc5d6f5d70bd4eed89ab0a82a32dfb57cceaa0c9e56537f329884aab87ac67156efb994cd89db9cfa9ead176060c877c330943032d9ecc76c5ee194771ba126aff151ef6755278384299c2a377d356abea27bd5cead0ec57464ce73baf3d84deefee354cbd7f832734647a9668fee9e77ced8b84777f8ca4bd32ea38e15b34fdd555a927f2d)
(pk 9 27 0x212d33ba0b85eead3b0da194080221ba9f5ca7f30eeb15e63a540af2c4315efd761b36bea99b5f7421eafaffe836eb731d4025535b708134e695cecb5e750986e1203612dfa4f5e5356fa7bc8ebb2183ed5f75e1965495728aa6849cdd692a8fbaf0ca0a008e15e90df3ba9ca9695f7550ae0ae30e760ae6b8470aa9f4550ceb0faec7e3399b7552b2c96ea42486360fdd44f3dec4d35dfa75b91b89e15d54aba7f719c18b3a7ae9432d252a7f7395f0e65519e5869aab39dd091d9cc1f5ddf8ce260ed9fddc230bdd2dea218cd5a009ab30e738af31c2f0c385d608aa2b8fd764cc765b40ee86f4375f1493fa54b40cd197082e5524febafa33eaf857969292e1272a651ee7eba96154470d85759ab84eabf3f84d0c1f1d443f53de1209b7e73156286cece5171e2b2abbaad9cc3a49ee9e7f5d50a123e1cde49dfe6a66de507ce5028b0d9d4f7bd19fac11dd6f2af59dc32c07d372abb8905ad88e7753e92ce84aecd5f4675d5eeaf9ca2de4c7dee111c2649deab4fe760a1dc50eeec7e0a95f0ec597e4f67174ec62927f15e36087dfd56e615facc72b)))
(br 165
(pk 8 29 0x5f8b75ea25f3338edc2e4d31d2d0909c13dc2138e123b92adc7089908e11942bccdfb57d2ceb35e2f35d7a9de930ca995eb8457d94cbcecd0569a4dfa4cef24d1d035eb29a6d044a635e5f8de586bcedabedb2fd9d542add1b15d6799c57551c219bf56a6457c5692639697e378e4c444dbf435f2d543b27a5bd99ead5897cc5bd11f5c23874c5b97ecea27729a6e9277a5fb8c7808bd3de63a484d014b45c9cbf34e32da92ba1afff1c32c6eaa2aeaf8adab03984dd61e5de6c12975ef1699c9657d55b1318ca31356daa73bdc66bc2384992cdba67529aaa0275de9ef5a84a4a9c2bf1)
(br 246
(pk 6 19 0x218e68bf1904a2aec5c9a5b94e46625b587b12be64c9d81bc53bd86eb07fdeab055f721310ecce6998ec42dc6d0cd885fbd61c07d556296e111cad01)
(br 176
(pk 6 17 0x1ee84b7b622b96bc670a3edb5530e21a9ce533fadfe0a6c514e50afd6f9a25cdb5c21698729c02193b3b86589ef08e12b)
(br 183
(pk 4 7 0xaac4db486eb338aebf4f)
(br 102
(pk 9 32 0x156e2dc76d89fab58a5afd55a28eaf52bb89ea2b0cf622ea8c2425b3b8f7df0e04f7e1b16edf442bae85945bd4d1c910563e8cab5447dd47cb65a08ab551945547fdc36c43f0f55ca74307cf600940932f582bf51f7336cb0f55fa2b57c46889a5859452f694632ea3e7dee6ad56d7d563ae8a28af45f78eeea502d32895d3223e1ee8b797e1484bf498d7f51f0277e56e28dfc64006abc3c10d156aa282fb9f7ab55cc26d9d19d210f56daf24d1367332ff6d3bc3a26faa2c49a1b7ba85cda8f13d0dc3a477d68100427452c5d72e122edf9cd9e1d3a8ae8c92991414368cbea588f8a8f95cec51bf16a4f41514017f940894cff3b4b6d56a847cb72651947b9b8268e35990ea3243c866dc7c329b6b5447ce6cf058902f18f53bd5696d365315c84c42196ec3f62aa1cdcad8e2514e3110c8c9c9d8b73d6fcbf008a04269939c4aa86266932c3886db55a78576afb9343bf7189193ef596cceb1293307dc9a3370f7cd5586db52cc381cda1ced0b72a9328ab558993216ea3ce3a1aed13d106521b0d8fbeec59eba22a184cb101cec16146c48745d8f455d5384a7b8f72b54b1117b9ef197563e990b2191c1f2b55f39365f0dbe84e43ce6a8fa241554128aa7605aac7baac501fbf0081290f6c58767)
(pk 8 28 0x1ef087971f3206db7eb74c70ca094d5d127b62aa9b7b8cd027445d930043a6137a2519278dc2d3744c701d25ee2ca420990bac1f04a8c93d1366a0673751f004329ab4d9eecfeaab5581315cf7b628483344d5a9c40665875681956a0b9c932c44f6330f4493f7424c441bf4cbadb1470da3b0ddf909995501c1f394ce0943294e24d1b62d8929ce504bd6f739cc3a1893849b6daf01d24141f44b6cb71)))))))
(br 166
(br 153
(pk 9 26 0x8ceed899b449fe559637ee699b5fbaf68131c6c3b5b6d561f741b925da68d8a319bbac3c3a2ea32ac9391187dd820989399b0ddfe98a0762ba8df30274712aacf78ab3ce1c542daad346e679d621b88dccbe0ab2f9d5b32c6fc23e2c46f0f043588da4ff417cec3758bef2dc1b8f6cdaea31f5ccbe1f7fdcfef3ce3b24e23e138a3eafced87a2832f9962891f0e5af3ceebc554497d2493b530d12de2321531fe761e69d983a86f99b5eee49cde064cdbd8eed4385cc5b8c4de5595c355fbaf71734049390f0990d034937beed0ae3eb9df8b06d7eb3eb0334eefd122f889ab9adafe04e77ad5163c422b6ebcd895dcd2a8b1bf077ef02d2f9b96e5f8be5e6d5b5cd077eb626810abf879df463c9384c273faea6d57fcfa2b8b0dc46d4c4bf6fa23b8ae77b9a223775ef9876fe2f9bdfe1d75)
(br 165
(pk 7 17 0x46bf098ff46e63109c7bf99c27309fe71daaebf5d3f1cc5f35ebcbf16e827375e5524e55e3213d995cb5e0948792711f4059e157cc55e1e066553b6d7f3af09da62bde83ce5af63e7f5eb7b551eb1fe5ee7b85a6ebdde11b84ebcc3ff22b28c4273fb3634cfc36344effc2fa4e1d98f11c04de69acc8f947e611f09cf53feb2259b04ef9ed1dfd7fd)
(br 189
(br 81
(pk 8 26 0x2351598549e6d889d708b5d66f09dd3bf388de87dd1cef4fe2fe89f8154e9c21d3b17e9d23e37b538f3463fffb47096e9278f385257471eeb2e95ec37707693bad86ea1d4268a913d5eb40b0f29da6e6b0c3a778fc9275266e6b0d2699d1656ae83a6ffaf27d1b1d946284d1fe2fcf88f842b61d08fbd8ed3a75289cfacbac71cd69a0626f199208fdd78b4de40fe6a23b9d83ffba67cf6b9b25)
(br 68
(pk 8 25 0x127babf04a63bcd10dcb5b437891274e89d6f3fc74ef3fdd43afabb97e4ee3e2a95c5b1be78a2dfd627649c74c464e96d2545b5d6ec7bc8559f044cc6e10a6cbfda5fe99b53a69d08b62685bc10dc747795ccf6f34fac3715ddc77275d5c22746e1d40c155b75eeb0573ccebca4b4e4a0ef2b93ee619b7fa630f971512d9c5a7feb30e94d4f331c3874d47ad12384ef6f04f6fd)
(pk 9 24 0x758cd09d47142d1b16375ae15671e05a35d0e9bcbe10aeb1c67457064f689698c4f53fe217cebf1f5738de945fcf9f0f1158ffaec45fdd1268b4496e448ec5aeb23b313a7b1aa40f11d7ad7542d8932de75bc11511da67cc4ce58f91567f4b3674668b704d2f83a2d6d09a6f93d037799ed7ac7c4de7a676e3c2dc4e33a2d26db4d67c2dc2dc6c1bf9c47c2fb3a33496aaf4ce9ee29088a8e64b30db626275b62468a4db68cd4c8bea1378ab841b38df9f3fa0b2b8439e73eaff7940c627b717d5d043fe93874ef441de78ae721d2d33dbcfad4f575093bf82746c3d7a312c447ceeb34e8722cd5f4def991a9af6c5b9dfac997d279a0b8bc7f3a3aa886dcd3b82a1bbf1429b189ba4beb4c4653ad64a0270973c9f5af0e8f7f4ee779bc3610ff857eb3eb52fdd4135253e5b535ea774ef102e1c6abf7346ecf7cc1982697c4c939f47e138a09f59f4ae44d99446c13955e59e2b71db408fc47ce641027ea7da8968858dea723d5d6637827da5f28c50d8ab9ddf8e6395514ed5febf1ab79139e55a30dc7e2fbaf0ea2bfdd5e7)))
(pk 9 28 0x9f0055aa04e5bdfbe93a6a0259f2d79543b2d04efc551d96e5f2fc76538cd27412bf97e2fab5cc132a8b4c243cf64eafc6c09f9a570252c740826de29cc404fcd61e7f58fcce6f58ad51127587be8023345744b408c5f375a7ce627b45f957cfec32f9ce891c79cd8786dd7570f6737fdd556094e104d542dd47c7f1b954e1399d8ae6f75be714e6ec48970ffcc85be936ba4e85bd098435fb5b10d957c375d551be4d121bbafdaf139ce9ab99f32b8efd609d0f3ad5737b6a8ab7b154e5d66f2afa28c79a05d6aa039e7d0e51916475d16e772a89c5afe68be768c5e67545b894efaff7316e6d2a832538be79d0349ae9a8b77f89cda2dcaafaab89846d5bcf9dec1dd5efc455f93b3e6f1b1ccab87979826aa0cb6a8b74537f34fa9feb0e6f69f16e6a29ffd01189bc19f1033cd5fec4fc0677e933b8596bc3a464c9bbe67f1385f4e9bc13b50abda7b1fd547d17ca73b5882f9dc49e6027f8dbac7716ecf3573bd))))
(br 182
(br 177
(pk 8 25 0x33c192f47716e5e8bcf9f40cf3b0c73faf28197b0b45b8d8893d9bb9aaace5129802fa442d0644c9f6d3696ee4895e63b0db9aa1394f384c2d6d73323ce6aff34131b17cfa76d02228c986271edd47e2413929af5e55511caa8cb9ade033f32bbe68cb3cd89d859bcf9c05f5b4aa2fdeb9a11f9cf399f5585f72894c0eb911471e50eaa9dde501358adb5b116bef50bd42c2a5b8db448e685ea2530c9f33aac30cae8ec2de848e0b2d379cb5a1d8e51debc7fc0dcf9dcc5716139f1ddec17f4c4bd20742996f7debcd054d1b88a95c5d53cde9f7cf9e494c76e4931d9bd7a3a5eec41d11ffcb71c388b8be6ee5eb0d65395f37d11ad3b1e9956889bc4ea2c494bc5f39ca70a85558a8770caf4d6c316e0ab788bfc47e2992d0e5bca52d4a98b5)
(br 165
(br 45
(pk 8 32 0x226f4cdb9ac6cf051db88a96d0330a65f5a675b9508b705bdedd2f47a52b8d9a132b7dcd3015fe9b2dc320b70cdf8a5961b9efddf51c7796cded8a94ee75deaa8ee17d7b12e6832e22acb132ab7e71729ee8e44aec53d40bee5b908de222b40d8f985a6ff5d17a42e421e21166cf59967968934ad630d7a3dd2e8657e5e8f46dccb6ab4df477da5d5696e1ee2fb883e191d7e5bd888ead7295a2dfd5ce3ce99dc7715313ef029f7fd6d4a7b2978bd5b167a4ce99a97be4ef14d6dbb8149d336f71bbe9ccd4f6baf536cef2d88966bb9cf421cffcbd22893bcd542b35ee7767985ead34c9685a466cd127b3d4b76f3fcde81932142fbbb3cd5f4e4993b2d9546dff37beb3caa8a6bd8f2f624bdb284dcd395f3afc54d34485aee62e1)
(pk 9 26 0x34c10e99de3735754b6f210f172716f110768ffe7711eb419b2111474b595eaf1e7080e5b85b85bd6fcc99108a8ff71218086f39c54c41af6f22409ec6445ab68bb9eee37c11cd9b1dc8e6e1acb7abbc83a62aead09ac689bd2ec5156557ce8096dc42672b4d7e97fe2f415c3325fb3da637312eb4c76818ae932da44093cd328292ad18a24e6497bf72d11caa3b44b6222f27706bffcb7398555a314d9ee630aff69bc9ecef7a9fed316ef239f734e0b89e6f4ffda9b1abfcb42d26dbc477b85bcb595f5c76269a25251c7a4a4d75e3d0316b8cc8e499bf553fd042bff4135525de8e53a5ef10b7dc69b98f67335893b2fd2ce5ba6344bdcb70be7b84cb72ab3c76b2b88d7a4d1c2d5d1d9b90bdc2bad26822bae889cdf5e4d42da13d9f664ef1ec729b6f225543951d2cf7aba640759df85bc481b0d074cc7b17ab845d7a82bfcb45bb8bdc9d770b472de630f3))
(br 153
(pk 8 28 0x1a774de7574dfe6af9cba272b7d4a72fcbe3d09857da62d550766e154eefcd51c2e89cec99bac53a184d9b0777e2395baf1544c3b7b37d9ab31aeaf97fcd19b1b680aa25bf098d86b7ee69ceebccdbeacc36d331794099d9a95c190762b7ba4c96876d519794fb125f8afa0bdde544acd738abd68ab17c54472255ecda65f8647731730ae55448be7d15e654af2a58d7bdc58577d40c5f1298ac2f68ff96fa1630b98505575fefa550b39c5)
(br 189
(br 45
(pk 8 22 0x1df9d3379dc2a7d7737a6db11577aba15d5656d9a3bd84fa6aff796d37b4e64f209b33c45dbd2d1332c772677b4a55c5a275c8642b0aee96e34e64ee5ea77dc371dc3774ded327d4a77b4cb706d1def252b40f336c5bb0c7e7bdb5c5e3c9d067d4ba5b7d36c5a5ebe96c76e5b554357efffda647225b6370d6fddcfa773b0377e190ed544eab7d4d34c969a64efb9fe7afb96e71239ce3f5e9ca8a1b4fa5afcf52dcef7409cd784dc54a5392fc9f629159feeda4ed564244a7c55722d7b9889f67ba61b84d34ffdd6d896e1d7ab6942d8af5f7bfee8372dd6c727b96e71d37ab6b6c7247710eb797a6dbb92dfe5ea592d9b45238d9ea5692bdc6e393b6d3b9edad9692c8cb798971e16cc8b7b5f7977dc26acaa10b5bdf39dc622ae1)
(pk 9 30 0x37bfc9d7bcc92c76038d79cdb17ba39ff5a39ddc7b8f4599ee22a3b9122db13133caac294e7b89c13959b6395ee9d14f7a09e58dee34a0582a9419f991c56898a09c729f8994b7e39514fae7c84737b4dc5caf55acf5b11b17a2c265ebba5a29b11ca3d73a0639ee9ec62ea3e450bfa3d9cb78e47b89156fd33710c694559341db3672ff6d354b1583692827f76d15af5e3d075d52bd4352db6a3828ad7aba1dfad9a15296b4138b64d064b75992c7e23eea3e66c99b7b6249a779cd8fa7dc2ad49574538b2daf41d3b491c3bb9a705eeda19bbf39372fc89cf6991cee4b0a132b17a569f7ce0aca990987b1064d8aa8e1610acee2c1b8aa697fb4795c21455f5ff2d06a269d9655d39c6bd122b5ef1cb6533676d882decd70b691473e4d46e77417f8ed742dee2de58f54a0b3e7b34f79facc0d8fdf372820f459572dcad2640e55353b258ecac557092f695f01436daa7b596b4e1336abafc32227a49ef92aff30986f882b0c99d11f0d84ce5336723b4e82aefc2c7700769ece6465b4e6b323e29cfcff1b96e396a2773c5529c53b36763fcb574d4377f96e16ea70b5995de82c66f4ca572277d4a56da4bdcd4bf371c3f4b6385dcf5d8936630f3))
(br 45
(pk 8 22 0x7797d1cea77fa2b68558b7943f0652c3b4e83b70e452bf743f4bbf3effa5287ffe44f74eb49b5d16bcb739bb9cacc7367ab1d84d0b4d625032242adbe485ba60abef16a9415fe7fe9ec489227acd86eff7dda350ed3a3bb84e59ed334fe813d40ce7c7c822baee79d305ed7d3ccb34e0661c973de95a4e877a6265f8e196e2a569b68e4aeb31dbea382a6a892799cae2c7c3a2292dafa72d33366f6c50331)
(pk 9 25 0xeca759af299b1e95a5b913d0982c549d02c54c50122477da924e91c47ba5d456d813c49bc3a5af598277767a1323a2b9a72dbfe39d32e88ee12dc7ab86941393ebd7f9dea57354e2d9344514e2cdaeebb7a5fa382fa70ddc39cae2f9cbdab93ebacd8142e48577ae98cd9abca79d9eaaca73bacc76ad5f9c85842f1ee1da6138205afc896a109bbaef48e2c59b3ce1b9de4e5986d37fb3c6ef9d574cb6b88e1ca782130b3f24a25fe22771ba84f570912ad3bbd45470ed14e2cbd05116df28bd173256b95ce0b5e43042ccda4dc5325691c27a610c497a99709fe17b470a2bd6e88b33558f4b52e7efd663b78fba24d1f3db4cda24771170896ceff927c5a6529c3324c8afacd16e6be4961d1f99bc30de21417f96e3bfcda634f3dc20b5ac48159edb34d9b0ddffb42de2386cc094eef482eb3870b722b29cc75f7a15c555acd12a70afa743b5dfa15e4fe79cc925705167268fc7626394e131879837dfb3ef4f391cbd6a451fb98ab05fe7827ac3bd2ddc5f3496d0a7595c89b31d652a27ae263385b6ba5fb9d277a15d1d665fc49682bc3cd66260b09a74598bfa5df9c6219))))))
(br 194
(br 102
(pk 8 24 0x5f9a6cd9d795f11f7bbca5fb9899ba84e4b8917c14fa7b97cde6a66c8b7abf17f66cb55171ee55f86fac1b1ef43aacba56466eaaa19befd12ebc2622f29a876d3fa0a09c5259af1d7dcfad64f97c43eb05bee6124de5bf1b72dd6571c9848658aae8948140d77274712bcd15f39a8e0afa139e755c63df340d1215cbe5f90c6c8195864bac9da62ba323ae3286aace6890f3bca130d8cc1b2b39833d33b0b228abd5b14e97e0aa59eaee7b33681837a686722b31040d0d3af713ad77a895562bbac190ee9433686daaf9ce58c80e79ca049f2fa54e6a7)
(pk 8 28 0x18ecd4b0b394ea1b5560d988571db98d641ba8e24a2aba471af0986d15d6863fa321d3509d3eeb5f99b3a86ef416aaa59b6fa4ea7ce56d56985b48b73e8ac5479555ccf7c9c4ed566943348d8a735928d6f7159d8fe221bde6d8ba2b15a4ccb2c43735fb6ade87bd3afa2dc2d93d0b1cf070af48ebef5a1597e772a0b52deed61b5569547d709bb34d7bf0afd659b0718fa86a66cea1b1dcb932fdf38ac8ca182a0e73b3d09a06998be2b349d9843b8798e6cd056026db6a88c8d93e5faac7f55643d192664361e73bf1a5d656bf378b4e8a74f8d6e4ea1dc482fb873c457c9c0ec5436bd43550ae431dca86e43556954f8cd8d8866b73b132c35cb93a5))
(br 183
(pk 6 14 0xd2bd45393c22ddf3a585813dd24252ec55a17db14dbac70e78cc19b6374c71c22fa5aae8afa16538c6ab)
(br 214
(pk 4 10 0x38d2ed5556f9d1484a2bdd895ad6315d)
(br 54
(pk 5 23 0xe12fcb711cbeeb4b11cedb115ecf508cc4ba56c6f4e64272aae83b0f5d03ccc726d71e31)
(br 124
(pk 7 26 0xe860a937aa0e2b9b66f7de818758fa39268a28e8a2bbaca0485c4f42c4d6f46cd3fee9f3cb3e7f515f70aab62b8f2fef4c387eae7cd575b130e96220af570aabc9d010195e955aabb1e4cb1e95d3aebf099d59542f51983d69485878cdacf7ad)
(br 103
(pk 8 26 0x9f8088958790c07794e52c5fab7268326b264daaae8c5288b3a8abe571d8f7df828f7fb8888fa6e11c30717ee16b0be59a4374aaee3c72ae925ae585f45fd59eec718795dd615c0e2f82f0c1d223b5d04de53ce2b90ce1051db0f44b94a5961efb35869282f74b49c525a88be729def755bb588efba69b1f688ecd62b9ef4aa9a4aa3ac09d55d746abf9c756954a61b734e549e91ce18a52b1c638275596556d32639b63e1e2aa5badeae263b585f809a43228419213495ff3198c4554b3945f45bd15584ebd4361ee69559d9625c7f95d5498872c96eb794d59e79cb1890da024e95f)
(pk 9 28 0x13a26bf3bfd2d14a205495799d459be9c95a5b149619ec17dc4bbf8269187bf59436adf503a2d01990ee4e94d8a74cf52dac3b21affe8e54b4504dac3ac3ca9899ab741569470f5957a495042ca3ee44a61c9968f51601caae28be58a024eb634afabd3955761ebf6d535b982b9d90dea995ffeac0b964b10da53631aad5ad89878385fa1a25ea502b13d399ae9496db4caabc9c96bf0b7ab63749616ccebaa2cd6d84efdb11acecfb14bb87a6c72a5aefb92cb554c3f8f00719a025565f39b272c4db5e833c45574abaf54539858321d8b34ee7745a63de77f714b66df80e512fc852df42d6f7fa7d751cfbc6ef293ff4de1d7f88b3e2f9d4ef7f82b4d7eaba180e2cabdeaa8c5b170816fb9d814a07998ad242d88c3f29a6d7a2c0555726b6c896b0d8761b3acb275012be3c203bcaa543715f84eb4e934cbd59e21c48c4b109bada493387e7187c3c3baad0305c04664b6b22b942db8f399b7f3)))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3.result
