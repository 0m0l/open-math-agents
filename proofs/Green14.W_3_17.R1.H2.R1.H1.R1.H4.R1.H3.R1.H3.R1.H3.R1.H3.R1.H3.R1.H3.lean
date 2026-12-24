import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3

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

private def cellTable : Nat := 0x4002ae0015e7c9f18003cc003720002f0000080004c000060022a7a9e93d6f41ec79e0002a799e53daf24003f8f1bc5000ed800119e077cf0bbc7b9dd8006a1dc76cf7bb50006b3b2ec1f075e0015b0009f3aaea40015e000d3000d03a2e81d273e00148739cd3a6e61d672e00199000b8392e44001cce3b8d000ea800114003c8e1b84711c1800241c06fe001326f9bd8003b1bc6ece2b7500092800431b86de000c5000d7800209b46ce0009c6c9b136ad81b66bcdcb5c729ad80037c000c20016c6a9a98003dc0045200216699a5800851a468e0020900103342d01a267e001de6799d800074004160021f0010d332cc19a65ccdb2d0001632aca4003e6001c264991326c819c63cd3b1c6a18d8006918c62cd5b15000be8002940037e000986198530ec218860cc4b0500067800611805fe000f1000da8006c17c5ecbeaf5000652f2bc17e5dcc0aed0007c8001f400328b9ae45d17180017400096000190000a8000116c5ae0021c5a9692dab416e59e001fa599658001416458cb7ac50004f2c2b040011cafabc5c15d8004640017cadab457159800734000c8abaad000358007840039ca9aa4551512aaa84001f4a7a9d000bc8005f94c52ca6a94561492eaa41ac51e000a7000c428aa24002aa000b3000bb800721404fca0a7c5093d2869e400182000e84e93980030c002d09ba6c4e1352769a4001720007b0003a262981324be00167000c525a9612e4ae0016f0005e2529412a49e000b1000518001cc0004600202489218000dc000488fa3c4811d2468e40008200030469192368c4003888ba2d000368007291444c8aa244911124a88400192000e44390d21e8612642c99a1500088800384000f083a0c42105800344003360019240901206801043fe00175000c1800330fc3ec7e9f43f8f98006b4003ba001d83d8f58001c400090799e43d0f1800844003dc779dd0002c1da764000b4759d5000eb1d2740f039c7b9cd000871ca724002c0719c50006a800218e037e0008c378dd800528dc36c709b43e0d92126c14635e000ef000f38007c0d434e001e90002180006c0044600006338cd800890cc32c67995001071926440007600026318c518e620d030c68984348c180019c003a6001ed0010617a5e4003d45d9742f8b917e5c0c02de001a22d8b51aa5a40018e000ac2c8b18004e0b02bc5995d000a68007040035455955000d31525440032c5394c2b0a515a52400102001bc288a18002e8a027e0019f0002a80078c003ee001f8268991364c09c25e000762589513a4a09e24e00152248918004f4002f60008b0004911a4608e22c47914240891464440028e0018e218858005008420e000db0005b102400821fe0009b0004b8004587c1ec3e8f50009b0f23c4003220003d000140ea3a4000c4398e5000340e238400364378dd0008d80015c00072000321a8698001386819c358cc1b0650da3207618e00164188610ee3007e17c438bd000718003f05c16e0015c1685980050c002682b8ac160558006040040200213000070a22840001a000081384d09e2605212e00204128498000f84811e001f4118450a6224000dc2188500044082204002b20005f0001a8008b4004401d87500010800078380dc1c86d000ff06a1a03c0cc1e865000e30621840009a001d00b82d8001482c0ac178540f82907e144002441384d000b580028400318118440902104a1005407e0012f000558006181c06c0e835000b98002540010a0019c0581502e0a01804c0c825000858004781003e000b50003f8006d80c02e001ba028098002a00801c0680c038050220201e00c2e80435801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x1000000000010000300200000000000000000000000000000, 0x8421004216d421c04000000000000000000000000000000) ∧
    ClosedState 279 (0x10000300200000000000000000000000000000, 0x1084210042169421c04000000000000000000000000000000) ∧
    ClosedState 279 (0x200000010000340010000000000000000000000000000, 0x42169421c04200000000000000000000000000000) ∧
    ClosedState 279 (0x200000010000300050000000000000000000000000000, 0x42169421c44200000000000000000000000000000) :=
⟨(br 134
(br 135
(br 155
(pk 7 20 0x7206fdc069dafb9b5a0a1f67cbe511897c0d1acfbbba9dd2df709bf4548efb1f97c86a3b639031dd6e3958bb99d1f68a66164dbdeac8683ab99cbb6409d29a3f4efdc26430591f7c0b750f4ac054cc8f7b1af72155a39b9d73aa35eea396190d2d0b191ecb4817ecdc56fb21ff8baa277d158fc730cc26df0397dfeb47a02397d90c56135b41)
(br 159
(pk 9 27 0x93537a475fb35c8f52cae7233fd826d72af92e66bdb62e09b810bb15332182c4e8f3f926da3c4efd03b7d687274ae6917cb7d44dbb9f5c7230c4ff413171c8e973992dafe8c1b48464fe31510e82ffa2704cfca2b1d34844e893a2874867bdb35e1d4827ddc7b47a6e1d3f8cecb153ec4d62195f49f7fa0209d12ca4730086d370e937fbb6b15269aa70d0374575350e5db99584e06f59865ce49af158ce1f9c82f2d1c05519fc3e275886ddb3ec2c2659d75e8f7af5c863ac46133da970e30f90c75a4ffd370b4f68c5bff34137233c1299687f6c36874cd2259ce45a91571c100eb8f7f213a921854d73273347bf191e27930a9b7f3758f9db3389994eb8e91e0cfe7cdccbc0e83a7f47aeb3f20ff88d8afffb29fac012bd71aeb6681a4c673d0e4413f7de5a68739d816022f52ca81b787d8acf7731d671c4c16db41395b)
(pk 9 30 0x136d9254ff8a4bca7441253df5b51a5b1fd24f43d14ff96c8d1b74ff4e973ab3aa4c53439b71e851af735e3f9674dd75ca7a7b89acab98ad52b90c569b28eb9af5955606e58bc865559cdbf5bec3ba9a090de35b5657e954fd8a35a92b9761d623ecbdfaf92395d0ecb5890d37bac0bf6d372badd8af5d533957dc7fc92b3fd54aa6d73326f054d11a545ee18a88fde35b47d0e8f3aae67f26d5898fb66bc4f9ed2b9066804677daacc937fa23470c8fe43f1ee94d357343bdc0e1305bf48689d7e78e49657050c72349acbb90dafc57be5d53c502d4d6c37c6a1d0d7c9edfa150add66f19dee3dc5e734dd129baafe6dfd947fcf691a6748dfa86cd3dd6cf568b6098296d25edfab9aea3cff7f720877d757315b3e46f6a639c84c620b1b0f72d589e93b1e527bea8de7e1b2979f7caeb33e2e0b9596c008bbdcb6a7730038bfda6cdaaa086d3f82ffe1d2dac4c337858b9d32d034c376752d375882c2b5b55132a8b397a3d63954b3b7c0e71d1eb6fb96d1d23963fd88e42a274557d219fe6c9bfd58ed83)))
(br 155
(br 121
(br 98
(pk 8 23 0x10d077dc863ade3aa5f4805c0bec671cd8bca3f379cb2248b96c9603872a97d8b44378db3637bec869bcb1cbee57434ed4d818047321ede8fd64b578725f702a5a6c6d5cc86c4cb82209544b7a06ca8da43c144cfb6d97c141e86eda5f3cfb887045af6558f887441b2fadc3e35e0dc8045f2bf2d626d8af036bc0f1ea8d5057ee6c1506e6ed7bb389944ae323d55fbc9b937f77d81a2443db4de7b7a2a45638150cb6b90e675a98f6be7b80a8a08afcbff27)
(pk 9 30 0xf489b8980c87ac76d6d5d03ccb09b8152ee4de84d6d5e65b7b0482524ee461a6dab90d0a55b28b7f643210330f4b56cbf04ff2055e6fbecef559d40dbaf03c2601a6c11b04c43e687df7ca15a61dee84385c907d64126ef66bd74777da98084e3deda6eb1e44836510d9b84e86aa06bece94d24b5940f01b4de441035553db571b7f614fcdb26c1320442fa4af552a086b12faae6a240337139d2f65b4b4c956c84f6cb363aca09fd67ae1aab00bde8941791e699b6e7ddecb679044af6f413a649627d0e7f84c92c4fa44f23e751eae836140d06cf70b6241fb20b904c3672797daea9396aaca892182ab21b13610081e39a6e89218f7d657193acfa285b272a8906dbebaf5908cf8565218cbee6ccb7bb78261cef535364489c8827ee1f1d214a264ae03e6e433dce67b826731b26d09eebf73))
(br 115
(pk 9 40 0xcb139fc1f8ef756692fb3e7685bdd72c521a773b59f1b3aac7dd555e11dcff746bc86117d154cd21d76693ecd9c72d15e352e161cfb38e6463c1e8f6b9bb3623cf6b8c7da6ce40dcba60cbbdd7f809ece92a0ce7b123ec2ce41eb9c1e836b76bdbe1f489cc7986b9e08827b34478e6548619a0dd63914fed04f7d65ba1c0d12eaa0c65c1de9360daddcae7b988f21ae953947144f65573b2224f4ba033d597fb7def559fcbe096bc15e3e26991fd9c83bd5ce5cd741e0a03d4cf60229d503cf6b14d8bf06959a48627f5904c9d29bee00e0236b9ac751729dedf0f9cbfcbe07a7667e25eb209f9edee32b34b33e0103cac4363deb23fed5c64383ce923deb82410615baca71201e554d33195d607ee390691e68b639d9dda23c9ec43d20dde865050d1d734b1d8630fb73960bc6c502c19fff6ab05035eb5ce47293b4641a4e94dcb2240b0d99d7bdc8fc73bd52d9f7775718d7c381eb9ce9aa0ea0b7afb3daac0c0f5b8651cac3989219c723beced0581f7379)
(br 133
(br 126
(pk 7 27 0xdf83374340f6d90c7381a03cd67d1aa6a5a24fe270fd346d6217e3f938fc544c0bcb16c62db3effea90426527f438aaca8955de8e96584f55fe895940d23c27bd32d0996aa1605e7c895b0a9f90dc8871b4121a827aff2b1c90dccffab0bae3b6cabb72765b147f89274331e9d5640c0fd55a3fff96543c57430b47e08ab1ee5622bfdbd61389ae6af)
(pk 9 30 0x1c7449fc368f0bffe721b5baacff044ddfe06ad851332d0c2a673f6e8f42bfed94390d82dbe0a540cff73904265b421ce5e7c8714cf433ef9decf9fc62ab2dc1c1029f40fe5c78059d2b6551e060aa6e4ab1310c1a729fd44e58a9aa4ae391e9388fff031b1b627cb1cada6e011cd0eb2aacb73dba03462567e09c1826e43e198ce7f594363d1e9fd67ec40ce16b6014dc6415564d1b3a456f5a3c2a7a7b2ebf8b63e8913cd8cb7238e8f1fcf4ef1de0fad821b29b97ac5b27ccb2b0300e3d3715aad878c4363d3fa9bd76e5d2d9d64783441db748547a1b570e6267eb14dabc099507d3d571b6cf609194de09d22b7e95e2fcb764448128f65bde4ef59de55adabc7b4eb6f9b7fe43c8fb2a9637db67a6d95211d7364783c1bfb01f4c521487b9c449565b9190563d36f581c43f6c2cdb03cac8903c1643c89cfd905513fe27541baa55a27b2ac7c1d8668778d8a013bcfeaf2e947ff2cf583dbe7fcd53191d60a6db936ec956ca9b1584d63bd155cbfcb773))
(br 109
(br 145
(pk 7 20 0xcba607a258a3b95d5e1ca4216911cf6ee4ef0b76c6c7b6595d8a0b3ccdc57a9959134b2ac37f615bec3f8db90a6da6e3ad4b21e2b03fd60fa24844c7907c732d578eb5ccef05ad9740b733646cd19)
(pk 9 27 0x1da1b4ef05037f91e671af15ef29a7e67fec791b2e7739f616a58fb33b9a456a2a5cd8fe0a35e73f701ea26581efb67f94ae74b90f4e77a1e55edb52e310f9de132eb1b2cbee6dcd26e758feae4d32ee8f698e3a6e2b5a2d80f29c886cedb9b6cdb71c26bae4079b65573098ae6c5a2d1b0f9deb2ff5b9ed567f09df71d659d4076e54d969135e39953d142779574f74087cea2bbaf0ad11ec36ef63e249b9fdbd0e8b46c7a3146e619d56544567c8115039da4286887d11c8da0d9330d86d189d40eb5455e2bec81474b9058f4311bfb0e568f66d887b6fef1e2a0d2eee3dbd243cc3db0ac34e907383e98d16447589b81eb61c2bf67be6c0795feb1fe3d2a86aac0ce96d8588fdb0a4d3fcf4161b0374536cb47ab635e562bdfeab534d0dbdc142b7493703caf4354d6cfb6d85bc8bb1eb74ccf20ab25bbb9a2b3e7b532c4d176c0b74bd60796dc8e4ba7216891cc562bcf42b74503c3982defa1f0ea34ef054d1e9ec77db7ac67fed6c86b14b6725dd7e1f0e8ee79870f66f2c0aedff9927))
(pk 8 29 0x5cc7229793a8e62b914df7a77a96db0da089b1f5586c4c5b0adf2ba69735f030fd5f26dcadb940cb9ffaca15ba575a4d9394cc9738f0a865deadfab6ae655d1216db940e36999fc92c9bcb2d81dd7670b6e699d4f25f09bfc2c132eabec81cebacf6bd65b2a430d81b3e998fa42fb7bc2c56b73d81a7a09ac402b1d65391d6433a59f4ec395a0627d6ebabad878720e1b18b3eb76bc135b26cde6c5344b8f3d04c4fbd0b737eb0aa6e06ed8a6b556b1d4b16a1c119f736cdb47413f)))))
(br 143
(br 161
(pk 5 18 0x3dd556261130585d731f43abac862f2c51a41431b2836bb7e7b)
(br 173
(pk 5 11 0x1caea9bc128d52b9fc19810181a8cbe7b05)
(br 165
(pk 8 24 0x461bb9a6e5ce25542e5cf9499fba3c1649233bc36ae1d247621b5b93a143cfda894a35bd6d85dee4e7d973935f42744a4cfe7557d1d04db66bc0f2b82d1ae547b93f4274dc4d5487b951a1e66e3ca452c3a4e3d2d90f5d606ae70b23fb38da21c284ee53c804c33fbf72c13d559ffc390e4bf575158cda1818b0ca5377903db6f70985d1f040dcd8291aebb38fef481ab1478f5f6de9d5fef7b29122191b951af18b8afee23e37013dec441db52d67119ca349ebb99789bac554afa7589ae69b4495c5ce25fadeb3e1d8f21aca826d8b3c10b3ec167a04c293616b9ad9b65b439b73709825eb4983a154d04ef26cf4571b3d7655b8151e8c0b732ac3ec91f01d07ffdf080b1d66d971bd78053b7ad6513aaa3dee1f546dc0fdbbce1234b9a4522665f8c0d3f)
(pk 8 33 0x1e5042ed74ddfa61b68f937a2414321cf6c375cd22ff6c1f0cc12f14e29ae7a13c781239c6ffc8252b6f70e7131ae3dd362a896ffdef120fa26e65ceac147f726b90d00226435d0ea1d8af5eb82f730277307866082d4836e4dfc796c4dc862743a90e87ce4d7a247581e3d65a3dbf49a082d73c2f704e53db05a084e2ea4e4bd7c2d9639c91a66c2a47d44526436ab78c15ef6e1e38eed709adced1fff1fbd6046896c36ab0323b8f93aa61b7f0a25e87ff3d6fc397af951235b81515586d8549390ea21b5596ee752df6f705aa610da88ce8714efd4b3fd6c53f61ec68b7730529b97bd943d6f66cc209c9827457316e08e5fec47d9cdd57))))
(br 159
(br 145
(br 158
(pk 8 28 0x82f633b63df9bd7b0846651235b140eb475873cddeb2d9f6834b95c462eb9925730e8fafd3d8e7a67e94c051c2a3f188e69b863843a234721854987e1ddf90478ffaece0782773611d601f5e0c90e8f9f6189f83248d826053f10ff40b84aee4de0b859ae052b2b8574dcd2dfae6890c8fc5c2fd12b9e59b6153f9b87e7588e171515c3491159384392b6157db5e6f05dd05c07272f)
(pk 9 31 0x1f41f8d87389b3ecb3f8816d875191147fbf20ad8db820a993f62ac48226893db7f4e89248128b441121a6675613da308deb21ee52bf6cc93a05519931359fe5e4133840bdfd9bd730c8e70e87183b0444fb15b6935b54b8f1e88abdf4ca2360d9d62e6d86c028e0620d161722b8f5c5632a5d0e7217798132b3911e5ae6c511c05134ca60c75fe8c3439fe6e0d8e70ea9b6dfe16266265a4337b2dfeb1cb65182e745f87183b62ada068744822723f5448e3f3917eab46871dc3b4c734b8eb05a6e0e0303c2c6e7920bc34271ffe83f2b1dd5e39cf66bdbf17d129b788d6c161ce7b43b92982ee7749b801dfb944d963d85873fe9cb09bc17b98bde32242224ffc240cff7f1277eb617a6e5b05dd20a99bc5e8c7c15ed87b4971c4c73219b6b66bcde1419179fe894609c87573168db7e5b030557))
(br 125
(pk 8 25 0xea1f490c8eb4c3334fc2d9a9d1b73544e6e9223682ec3449f7648fc536c650d1f93eb94cdf267fa7f2d2181bb607986e692335e436f86caca335ca7206194d72bd7b7c0ce72c2fec81b04dbf586d3ecbfcc166bdcc7230f5deb13fb85e8f6282d733f8ad46c43f248bc3ff3db728c9aec30cbfd230372ed81f75eb0fe3c6de5d9734a24d7f75cc1662005f688aafacf86d3eec9e95889f6cb3bddca320b6281ae7f24112fa8dc196acb7cf71ecb058ac7ede7cae74b)
(br 115
(pk 8 23 0x46e5122f1af827491fee76b7d75bd61fcd1049c5edf7b9eac94404c32ceb9eee5434e42f597b80d2c1be0d04b52e7a289d75c7a372fa403ee0c058f53b0f689ed64b2f450081e54e55f5eb5ce76b5f2c410b03c0cf749b7deb03c0d96fe32b3e6059bee402a5dcc1e9360a76a581e54eaece7a5645eb9b5cac44c3504273d07a75037678f6fe5828c91e0276b5d65ddd7386fc7d8e0a01499efdc3afd7bf)
(pk 9 31 0x3219d778e79849ec21c3bae2ceafa24d2c3cf453dd30d662579ed18c4092b9ad1bbc63ad370f4db466bd26f596c26a5e1d1e511ac9d67c674dc163d4985f0f8220eb95d0cd72bd0f74142afd25ae96cae8f72118f67a1812a1d4df5c2b7462afa4e339c90f2f1efdc13acf3b10f4467055d392ce6d97b0f0a8b84e86937b84cb7f224426baf1d65b7ca4caf3903c870d7bfe81a1593324c26cfcd7af6281c7b8f37f7401a6d1ec497b137af076c505a3124bfe4dff8cae750d609d15a49ae9cc39b64ccb6daf1a6a4d372bdeffa6b96717bf93a3700428d8d782e18639d10dbae51df93bddf7120e617a09ceb96dee4e3e20b153b09be438d0e60526490a9b8da2416ff0fe1197ae131887cb7646bbcd3584fe5b2752dbf1fa8fdc3eb209c7475c861b53b19dcaf708c9cb62bf924cd0be1c0e5f49e3fd5d68dd84140d9382b0b923ec9ae3e51df95b10b6a8f9d377190cb6f1a4d3717b087f7c58ff606b2cc30e8d632461f593fb7c077086d44a476ff4f78f3cc2c0b64e2784ad440759df85be62e493f23deecf84fbf593f97830e5fbef73))))
(br 125
(pk 7 24 0x83bd7d86cfbf735eda65d8aca4895b2872cb5e6a669b018f6494c0cc823c1b7ac4f765ee620c9ead0c6962749800dcdb7faafdb55ada1d18a0b7c0f1ccc37b9de066db5a8cdf3d05a3c154b496ba6819f8de3e0fb9)
(br 171
(br 119
(pk 5 15 0xba1b47838903c2ba6868e74882c1465e62ad7)
(br 145
(pk 8 27 0x1742ba22991990cefc9264b4ef7bcb69b9ed7ad5e5619fb6284c0e137db01d371391ad8fa93826143d6520add227301fec7cfc874121bcd8afb3c8c53709c34192719db65e0655ea65abac53f17a1a89596aae63c996565b09ae63ac86cdc820e2f1728918bd732d1847edc86e4a20735dca40a4e08e45c5eb9858826fe8b09fbece4fb462f7ad73099e5e62a3fad87f8a415d6291c385d13bd02c5e72897adbd799e58a46b9b786c2b0a0e88f090c14f28d191f573491783)
(pk 9 28 0x16da2f9438f58af7d038bcf93dd249c86096a20d120c8f4fc627b2d0da33b143f463f83becf6d51e6fe3e8d774aacb2cfbeb984dcff050e43c9a37b91e82ef87a9a865b9bc25a48b3abc926f5b829c90d639d7ec8f03a300eeaab1d7ed87a495eb2cec24b5befa682595ea5d25f69dc49bf7419ec30f59c1b9a512868afaba2358ae1118cc2d512703449bdbe390b4d055d1b6b8f723c18ac79aa74b791a439ded2045fbc752eeaf781d1aab7bee294d6ada7b1d20637992f7c8aa5ec50bc1bf879168f91b7a240e61e3a0fbdbe56d3f988c56f195b5b65b198555e3df6cf68972bd127b1ce7a18adc096b47d35e346fab52e37a628d1581ded6d0ce68827f6f18b6cb689ee143a47a77ba82ef82b1ea7682de76805737c85dbd6ba256d09b6cb7a58ef063686d9)))
(pk 9 39 0xabaacb52c3eb941d92b828820c7a0746591f2a9ce5b5cd0d6d84cab9b0bbe4b1926fc389c613d173de8feb9f2a6e596a9865f4a97179bd5b2c72bed83b36137349b66b0bf43d62137db2da9b3eb2e158ef3f90da7ac9d3b0b964de8747aa712b98c86d79fe91e9d7d83f737c3dc8c1866f7dde95d0e93698107b077cb47530220d3df73a5a572971b438e9de41323f5348ca4da8698167ccedd2c98bf8623e414e967ed5e58ef79a5530832db6c2686836af0b9fd65497cb7e882e1bd0627130b95c36a240f56778a8af5a4d1b157e75a1a39c9a5a7f204ae79ba6f1fa0c2c5e8237bfa6419fd870db533cd5a17733a18e5718a4a6aa8bc1774b6888c7d487dd962b7b2c3e177c89c26fdd72995df2310e9841b906dbcc562be3b7acfbcb5d4b6fc9d2712e3fc38f431d650586eed14be8d640b0f1f573bf419db1dc6b302063ad376b86ddddeb0584d87a90e9d46f822daaf5a0a39df6f707f0706136fdae3e07dfc1dd5e432bb5d37155b54b9de39c1c65fa0a9272a2fb52dbf7b9881357b5dbf034ef5549a49ec114dc3e39d6e0a72bafddf4d3f)))))))
(br 126
(br 143
(br 165
(br 114
(pk 9 28 0x471441b476ddea78c3e8cf5432caae47d385fa91199c937f926e51bb8a886d2dcf1c6fea4105295ccae3bcd27fbd4b71b53a13b2473ea1b0539a69d33fb9b1f87582412fca7014da96b2a66e2734a9658e99baebd418c13b3c7bed46dc2fcfa93ae26f3b0bbf4829d02fd94e8605f5e4ddbb8bd544e972937d8f5d6590f1f9d6391033659d3782b1cc34ec1b90f219fceb6e51f5e4ddd1d674b945346618b8fb9b06875ed94f88b7218ba92080522465bfdaeeb95cbc0dad70351ba961d7361d71efb6588457490fca57820fc287cef03d75968f23f5e4dcec83eb35caee54ec672ce9bdb35ee6e69c25b91deaf5a51054b296e45fae012da4c7593487415be873fc36bc964dcce464326e493fbd252ecaa2e2c229d67fb08ab28758626ffff6231d69d2dcbc3bfae6c0aa4ae4a3f27)
(br 96
(pk 8 35 0x1f61d41da4b65ca7e38dd31c7d21d72659673454d91a47d34bb89ec8dd0ca6113bc360be82441876f8503721dd20ab8860d20faebb8bba24d7295d71770e9f6c35172ac5c44eececb00a44373737ab64dd07082e53b93abb3a35eaf1a259de913a5743689d627594b94b81a0dd4b2ce98e2772baf3da52d04e39d7b9d00557e009dd740f2344b0066e1f0440aae2eabc4c59336101bebb9a4f7241417d4988df5c1bba85ff11aff50353755b8bb96c75a263c8b24cdc7592709164e6bc78b3bd4e49beba77042bc5f1773ecb397191712913f1aea6e516518f4dc8cae5e14dcb8e18eff1dd56f535c040d29c166d96088a5b2e270e4b35faeab8f125ae97824bb372ec88e573c5924e5268f1f13)
(pk 9 25 0x46921c6df3fbd44f948a5d5eb12bd47e31f1800eba6d0e4dcdfd796d733a573957e14b77788d5c5720cdcbf0a7ecf5fa928ff810fceb0be24133a838890712227ae47ba4128aebf5936d70453d9a2817c96ae33a5854e7fe5c822e5b3fcfcc3c091dc8f19aef6bb1e6b9187cee2891fd83778c775dc25b8449ba91cb2fd6eee47b90ec5e3f3d9dee26b8f91f85370bee84f1217f034cba0c44dcb81297770da9d6521a241b9d617bd69bb0ac596430dfb9eb172d83e59c86132324b1dce3ae75d8b0485fa6e892ef178c8bb9af570758e63d96b9cc4876b92c6e18928e94bbda462fca79b9de570a4493b912b86deb702b29eb05f74591c9b8b8ebb9d7d45bc6bb1e9d9194f364326e24fb172ce47d887722e3d6cf1fad9729658f59b4dd177305cede6e2e31f0883d66ee875847e2771d9747a2d964dc9b9863dc765d96627b4ef23571785eba7584692f5a34ea1d729d373118f974bc9b5753b2e272da3e445cd4c7d960fdbb2e65ada3c7e6f41f578b22d9c704120f)))
(br 156
(pk 7 21 0x5cf7d979f47b7ef76b8fc535f4cf979be4e23b3f4b204bb8a23bda6fad9eadfa524bd4fe52c528dbfbcf5e24100b8b149512d2209195d230dff90574a2b747a0828a41c8c37fe7fe17dbf91a1a07629da27478d68d290cc151cae2bef887273f11b7ccbf5b99ffc4c2942c297852d9)
(br 171
(pk 9 29 0x10e7223590483b03d4e33494cc6b46902271f43e93bbbf88c26b6bdc7ecb81b97db9973b9db3efd75c90b9261be8fce965c92b39afea5bbdab293038bc8d34ca635e9d396e62f53f9ed7b6101c76efeb6b99b65d74f16179cb7e3b9076c247cdf23051ce0790227cb0b3b5c7ee98715447246a7053027b4816289c7d1b175fc16824086674b94f71d1f473b15eaa61b05e21072dc50e618eb1313e7f2d8b60dd0d23c9e2c0f01be11fd3308f8a60b06e6711fb8e1f9c89c83bd91116147efb5cc871f3fb0cdc4e87c7d28ab28df738ae61694931484f6d5cd7688ef2302598bf86284548d6b98ee8bc691fd28c508d3396084ad72711bf9d789304ba27b05492571c096513af2e6b90d524acbf6732e4ce2d26237f61865b9767629974cefa2b998671c75e8d8dc0b45a98f8b9825d11ad261f65dbd4d8fc964428ebd34ec0f7290c2e2946937bb14537336d2a2cb8c5391298ff34873448c7f930f8cc4623a6cb9971f12548584f9ce1ce75e0fb0cdea528e2bdedc2cf4c16c99)
(pk 8 31 0x2da11f8c9049023e88f13a235aac01fd7c677d91c70ebf9ebbe3c764ef0a14f8d569274902a70e8d63ea976f9de090593166ea49d44731cf6a0aac167f6fa4caf8a24b276590dee94f6c3c0e069bfb13bc12c5e923a2cdb5ce96f42b8fbf905673a87fa7930b86b1d290937f5b5f63f25611f1ff5c861b51297ad961605a74026528e4d1b81dbf049336dae8f1e03adb2e04e2ce396d282313524765e44516485e167f22d365b29bf91ccb4a1b57299182dcaf6231df505722da5fbc6a7204f684dc414cbbec5e6754f644ea2c54919ddf231c59d5755863bdf1a7a89d26640f))))
(br 133
(br 155
(br 153
(pk 7 21 0x2eabc5c59fa6e3b8181995e29bc013ad6e1f0db4c398b6de58e4e71755f2e2d23302cf9d5cea970441239de3390fad8b7d63916a33fa6e751ce265915d4cfcde0f93bd613822badcf453ab730677f1c95d973f8385b8a468b0f93a088ded21a7ab2515339ff04c665be1e3fba9eb1fe7c7b48d6fac551ab8f)
(br 174
(pk 8 24 0x4133b6d595f65b54cab1e8219ff9bd9a2bd7d26c690d4b2daa60c3f5b1d6e64355f78151188221d5a8b274ea462dbbf4c3af12e1b02ee313591b9f465335b9b6a4074aaeade1a46fa738dbd189377f44ecea2b74087c09f4ec786d6d1d4291eae326dc1066f6349c631ede902089187d347d2f7d20ef836e95d23d5c2732b9a35ef0cdfe97705609a2a96fb30c879d23a96dfb4d3b54b4edbc1b94ac486f91892eeb98ac2ca2badf2773e55298e72929d505ba44ba94c620a2782432094aa859ceab8a62c09a1c8c877534ea363bea88fdbd2754d62eece9c0b7aa2b6bdf4aecf87c7df78738146dec1c9d87e2744a76f1ef4b7ba1db1f54de89875e7cb6848ceb8e47858159f5b208f9fea67fb3f75e97f)
(pk 8 27 0x3c64e2fd160b3a8071f5ce8bfba078d6f7a3467044aea7f6095ba6aadbedf533d8acfaf799d4cc4ec69486635aca890d0dad298389a4e6253e2079be9a5751188adc40ea79f01d5c102b0f5d320389d1899c1038b4280e6235b7cb28d455605b6e34078962b0e755bc746e3d7348372983fbffc3e7f06771ff0e948f4b497778e7f82ee817c09f283650b2d30a52088e77bc9cf7874b6aa9ec341235f855704e7704412a65758efe1f0d9d18164342814e7237152e08824ae05831b0e3853b4ae3a9380f8153fb19d0d8c5ef21b4c17442b9e96d0412e27f15c361462a5d654c3e6fd1cf98789f3203ab87)))
(pk 9 35 0xb6518e38f45f82d36936e16cf7de6051a572d1ac060e12e871895d565a19a374944a8efbf8a29b62b5d1b84d6e3f97e0c068dca3dba0305cb8deef15c5bb7b2e829b490f6dfbe5b563e2dee997d873992d14cc58677aac12de38662adbeaada5b09d90fa3720a99817bc12c51ce9b96845acf550526f5bdc3f2aec83322c993108cfca8b4d67557a6c6b839255a49d61cb74395efe0f838a23f9710f650d3d02fe9bec1682d7e3d871dd331f4bdf587a57e7b5975ba6c652462148717e469b5378e8dcef018fa1a92a23d18ef924a2af895dff12463fe3bdfc1d87515d2b8d94c26fa161c86a259924e8fa3157d038321c73a881cae7a2abab1192307c6473a4e5fe4ba5d209be3afddfc7b47c1bdecfa1a091fd683e8d9b80dde39c6f9defe140a57e5c4664363d2706c0725743318a4d1a3596e77bde8d47a99ec6b7f37bfe9b29ab89c547a57f1208413d20ed720fc8acdb897d9675101c4f8f8176d23dfffc750a7ffb8fa0cae53322767dc8499eccae87c7214c0a347cc192390721771b4da2473bde107e41a256b8a1bfe033d5889e68db139fe8a9))
(br 151
(pk 5 15 0xbf23a6b3ef781e0b039fd0e277aa995dfe3d)
(br 145
(br 155
(pk 9 33 0x1fe2c5319270cc627572a9d682c59bd91417d94c27ea41055737a6f568aa4587b78ce3973e47594671693a45f6311f41dc8f5c5bf44e8c5a6f6f4677ddcc675eb1a7a82ae9ed189044ccfdcc6c6dc6ae64647408ba362da647c522c23ba56b645b7adb19c4fbf04337828cc58622646de9eaf686399dbb5609e2cb61d19d562e76f39a62e09efc536c4c2719e1a16c9d16af04cb7f615f5d557bd099fee63d263fe46b3e5aba1ce7ee7342b8548deb58e33acacf89c869ba37379ec12e3bfd5e3ba0904cbed6e5dde883739152d341e4d6299d052e6de7a0aad2e7fe16d72b4449d7adffc1123276f45796cdc13bfe1a36310114396ed96d1d1acce90fefa9b8638c5657d8572e576f5733390e33ae63453ba7b431ccebde5705ab076ad7f9391b0f1ac1436fe3ffa83629fab95bb0f3a9ec6b3f8ce8d1390e773d4e706e6e5dab05cf9f62b2d053d32dfe8d138f4bab5ef2e738e156ef55b1c829686396d371eaad7669fe7f55ae99aa06ce56e1395b0f3a8e73e913f96deb5455115c08c472ed36ee706d8a7aab7ebd647410b)
(pk 8 26 0x7216abcc3dcd3490d9deba3ad3705829023e8d620bedcfe829cbfd042bfca6e573823ae7f84a34dcf5858eb0236e7ead9de02eb8d9ea0f5d0e69fd05faf5744833fcf4afa277bd9f03d75fe40a0ef449fe9901b785cffe65e35d73af7a48d6197204f4ce56eba4084de346675ef67dce8d7ae9b82cef0d8f51257a22da4cab57a96b6b144e3d4651bf9de0a3d48a6e0b495d471dc2fa8ddf6130cc4695a7255dd2ae24bb9f3d51a99121b0703c811f4620b8bcfd723e91902826f060a15fd40e4081e3e8751a890551c3c06175b04c3ecd8bf0381ee50b8e717a0b3e8915338b648d61bc193cd))
(br 140
(br 119
(pk 6 19 0x55929fc123e720a2d3906e1cbf96866e4998f91a1af751034b163deaf49d58b6c698e645e6a586c169ad7)
(br 158
(pk 6 21 0x2d5b55c8c4abbea2fb0faad2955ee0c8e829b89f79a6dae77a4d246f590e34cc0d369349ff)
(pk 9 34 0x2a8df65050e073fd681b7ad7ff57a31ad44f686627c99c9819abd6bed9f588abde8dd256edf2cb7b5cf69b9fe724ea0be4272211abcff5a72cb84d0526921981c7c47bda600e0abc246f0357058e70ea3ea482c18500614178783f6e091ce1be34277f2d21828e7723dadd9f0580dd486091ceab7b44f81487a63e863b0f5bacb3eab7b9fd8a399981ef8f69ed6e11173d3513d822b7048e752c166f5cd9a400ea27f731e9d469ed62a1af703c86ab2bd5caa037ac0f2d1beeb8f459fc1445c7ff90d182dab1aae44e82d362ad5922ffcf5d58b5b60c86d94557246b1157f90debfb0e56d2c1fcf85b540c2dc72a8f67f2d13e19d3469d9d8781b92aabb15eb21c88b4af01a5782d6e13aafb218e767c566e37ab40a5609c08e4731efb3fc7c9cfff720565440a313d969ef1b89f28cdc195f714274678c1e869eedf0303e962bc5ae64468a5a014dc2d27df168a85298fbddf6b7595d6a3540a7f8fd5efd29ee01c7d6e5bfe136db3efb519b00974c7d0e8c5654431daef7824160bfe7f778db726f3dacfbd69ba0bdcdbdf8ff644a6239c3c4a0e03fb236dcb3561c81a6e06a53bffcb226931b)))
(pk 9 32 0x3a03a61ca38e71567d56ff9a6f98bedbd247f443f91343657a3ab8af0d9ffa82bd3f57c8e755c388fafc927700c63eab12d0ddd5b8720c8e4e2bbf8ae39f14ff3583f9a9277b7ab12d7ea1cae2762a2d6e721b3fd11bc2c7f61eb68663af78ea5cf6be41133a470383aae06f1824e59f30f37936885f80f3982fd218308ee422039167c0616f9288cc1917e2f3034d4bbe5fc6f32d5eafea322fcfef930235d352d54810981caef1825fa0b3aa4a35340cee0af4dfcff327b71482f190d24ea6047d4695c4ec52d7ebff7c4701abee85799188194debebcff7f0482a0fba5767d8adf4d0999dab29b3e9b5cd96930bbdc6b7c91c114939031f5e3b711d267b5f27f0301dd1b463d61a1b059fcf41443b79d4628684d6d1ce5a16e6287065aaaf922cfc0f4340a27fe1ce0e659e86db7c12f490cfe95645fed88a2fe461b47168e76f8f50d497eac48e77cd1ff37d44d03c19fc26f5ba117557361ede074dd25ea2cf6ecb57d9))))))
(br 154
(br 114
(br 136
(pk 7 22 0x8cabfba313fa9d2608ae72084a6e07af8aca68746a6e92b119dfe0ad704ed86b9b118b6962e1fe110e72c60c0363f921cdb723d7f8e69bb2d6ebbfa32cfdf2b9a6e078ac2edb29eaac47a0dcab7f832abfa1a1fc97ed90e57c71ffccba5c12078f56e06db4dc564e3fe8a4d6d03f5)
(br 135
(br 101
(pk 6 13 0x3e7d4720c063ebac51674d9381829de47239b399a6b95925490e0fffbd50d14d445478377bd9f46aac3e4dfa950020cece8ee67f)
(pk 9 28 0x3ecfd8f21e26e3c9c5e1b5ca9da6e6f7c8fdae1e4b9b3fe49681c7967293c96026f72a763f7ca6a6f44ff4d1ca5aa04ad7ff42515b8a7243558ce471dc25b76291c4e3ba3037c99735c718a8ee625218716f45563e4d72a1c77497ca76567a89689ca76925d67e35bf585557c811f4bad281b92f7716939ea3a7ae7cea1787dba72c57aade4a4c4b1a7e9ea96ad18b7bacf8f9de7eaebfbde2f852eb1193735688e3c9ba62726fbb937deaa411f1fb73b2d549a3fea2363e76479f435b0f0a11cd555d204ef5330d12ebf598b730e985d4a3563ea5ff1ea8c23a6b54e2746a383ea4abc6b45e8fd51e2339dce936971ccfeee32ac227b5afc3311a09457be993529de178f9eb6e52238d048acb7289287d4cee9a8d2d6bf43dd2de9c7f0a0fa8830622f9a43c75ee5144e39f8ebc0e08e68f23c9c86b76bf17d054d567f0f83704a3c8d6f4e1f49706b311f5ebfa2d4df91188cbd74867389aa695fa3776706e4d3f7c82473e11390c563ebce940fdb8ebd738d60a3e90c122b49aec912918150d08425e0fc94dd5ffdb))
(br 140
(pk 8 33 0xc8607825caf90ba969dae67fa2c512e39d1e471f46b3a8b4a9d2e518eb8fa99cdcd7bad3b5d79677acd1475ac48f342b732e7f381e431457f5f1375dde0d7fefb588753349a34ef2726d5828be09871e70794b13b9297851934fb4619a358414670eb5d1e9b3f91dbc177f87f98a3729bae677a1ca2120a8404e84dec282060fff238c473918247c11cda98fd842a3591b9ff33a7e9f5451af9035898a47e7558e7439846b628194ac5374d5f1fee67f8cd285a9a06176baf82593a8d438fa2e646d75f927c84928e73bcea1f0514cc41b829de4e9d413fe6bbfd91de09c422ff6713b3fb693469d28dc80556198eb0f9266936259266f54077fd494ba2fb0546b14c3347d1ce4723492e684f653b2ab55b7)
(pk 9 31 0x1566b9fe4f74e54a0add8a477daca73a7f18a18d33588689fc7dff28dbbfdcb14fe86bd674a091c143ab9a6d48bff202239baa49cbb1a0ebeebc6c53a8d68d23c29fdf7560ebfe3eed831056ea40c9b27217794d8a82778cd28a7fef60c4be9b52f0acab113aadfa29ba7f97d291e68413f616ba49868a3df69d968d6fd14a114979041a6be7fc7c5f4962c3803d757304b9508bdaffe8d052d0fc1be5e362a880d76693afb1526b9218b9ffea314f55f5b50aaa9a8be5625a2a0e7fc73facf87f08b57d731cd5468fa87239339b3fa089dea94733415ffab461268527fde33abd5f60ff450acac3d6d3a93ab9b3e338d63f4714af8f5470e29aa2ac2b105159bcb40cf44120b7825a977e88f4aaa1bbe57d65510fa1a8d5b9de1bc77bdf4c46faaabc25509288311a9cdff05119bc06151a77a6aabfcfa1682e1870e73d497a905fc2e2f23d9))))
(br 118
(pk 9 34 0xdbff124f61c215f1cea4b5bf10dd67b36eac33298b93b451a1b76d7c85d164eab92b2a4d8a7f24cdb45a15ccd7a445f893528b5cd227b825a63314f56d1c71e975b1a46abe7fc6d8897174b35e71d8a6db5eaa3cf982b9b1b7e17f51f24e0bfa81e8e8c49d55b5de086893ae6d778d1a874ccb4fe1fe75ea699af7aaa98dc9263fbec93f50e7fe2fd3b4785d7342a67fbd4d78c4b42e07e298a8ef9ba18c63a617db2d296fd8aae0b8a44324cefeaba415a779ceda48c6f933b7e0ba3cd0dba2cf9ed1965273aa4d36e5395ca2c674edddcd78e6ba7f552a35c71c9d04dfcd3b5229b158f71ef9a23e42374baae9d91c5f339fc1b8b45c99c58ae5c65e9d936c7a5d4152e77a4aad22a50e72cba2c8e3d4f557ae53b2df8abe4ae5a9bbd21c2aa3fb1effbb1c87bd5758ab948b9db7b44673f91d65bc4929531d7a4573887ed266bef4e5b99371e35a69bcdb1ad6ff90e5421ffab4edf236c869aeadaf19bd5607a3526dfa6fa955fc8e478bac8f9feaf07ccd4ccea71c3a6f55ff55899cdb9ca517b68f3bc7acfa481e313f97c8ede9ca1dbf59268b830a6928b428cef3961e3e87c4e314d2bcbeb27f2d03f7)
(br 98
(br 140
(pk 8 25 0xf086922ffbebdecfa9edb14fe8d2709d8d73a09cd2db78cf6b5c75bce633d830951c89deaa0a2d6fff277b59f6bada0cfbfc3c12c8dc66930b58e89bf8718e4861fbf4a2fc7d3a8258669247ee22d2aa95297ae6f458b5ed4682b99de27649739343bdc0d7c6f1381abca62743bf9ee8e495178dbd3bd16f73da0a7502ee19a34fe519325426ba96df908bb9104f6476fdee7f211f4af044ef07d90de0f10cbe7f49b0ac536929172171cebe5c4a579fd73413790a447ccb92b3e173ab5c01f76d895bcb2fe13c6831ff496f47e6f51c2f19843f266bd59fe27578ff54ff63b7)
(pk 9 27 0x2bcdb00edc7c1bd5957bf52cba4e55c38afcf831ffd71ff757c865115fcaef2df16ad1bb0f5d2741ff97d330cd268d1f44e574396fba483aab188536c28b5debdbffb75d52c015f49a31472ffa52d972b00c8de8a355528d66743691a752a65d7dfa5a0dd4b01b91a359619b3ea2962ccb82876ba496eaf7bb9156ca8bf57524f47b9efb695ea72934911c951a8c236dfaaadca358b94dea932383724b3bcf60fc90090c62aba22339f196efe24c15f11c388d695c555ba57f8874a4398e1f47cbe4745b16e8920c62f50b9fd26fd238d625a28b392f8e6e9695d0ec5088b5b6c26f219c97c394a5467298ba4f2e2ee5cac932d7f9eb18bb6e7b47d468d6ab29bdffe5f18817f55cd1cba46315d6ab3fc4b7bb7e77905ee941250cf6aa8e746a64b31daff6c5362fa7b58df455b47d3bc6b46a097d5c27555cc2e0f0f6c88e2cdb11c1f18868b10ece5c3d526dffd568d37f26aadb3fbc6ba3e5946e310a6132fbf28c5adc5f4623ba6311fb8291d1a49fa863931709dfdca1))
(br 90
(br 158
(pk 9 34 0xc7e61895c7aeb58dcab10d784ef050ea768d035b86b3e86637aaec8b64cc3f203de96f276d36053fc1b96e60fdaee55b8666277a6d73497cfa80dea922e0b4ae99bd1aa2b70f82be5bd0ccef19c2fcd70606ac51a93054db7ab70ce4a38be319af6f48cdeb9a4867e6f57236f5c18ad7a9cb09f8fa9b6f42eb7597c8c68e92541faf863659f0f81a763ea491ced139240784c63e9870f558a6f18e75a0ab281d923eb863bd3b38ba6e9c72b22fcae469b538d62fe11f5ca3385c4fbf05f3e8fe9cef7982ac70b8661f17e576289d655b98cb53646f517d1cdfee7f8fc7bf77c8ac39d365f6f40ce467c246f54a054fc2ddb92558b82b9d248336f0f37927d6c21fefd7329a3af866de9bd4a1f523b3af984f937e7e768ad7c1d17596e7139677a9b0fd29bc17253967c37b08cffebe5277828ab19ff8be82feb97)
(br 194
(pk 4 12 0x5f46a21f613bdea920f3d4acc63d21)
(br 74
(pk 7 22 0x235242f3ae60f28828fbfe1f453447c29b7b294e53360adcc7eaf2dfd403c14f6a6dfd38322d64372c91a1f2ffed818ce4706e2724c4b3fbe5732f96a9c5a14850ef1b1843eab27a4ec0c8e7f91c4f8f6ddea27f309c8cacdf9fe75e35c7e7fa915bce989c6393467c92f3a233ff7e5f8dfafabc98f1a23922543bfbd48b439268dea84a77fa1c1b9)
(br 62
(br 242
(pk 7 20 0x16ec6472f92a3266b736d2d32976423618fa923d6da4d64ac93f188eb8cb62de75965db623f31ea43b779fd9e6563974e59164bf20df66dce708ff252d463ea918b97ce9b67fd978c7a47491acb7f329061b60dee8d2bc3379a49fd265ae4874e5b9ca39ffc7cdb2514ee57de68d5585dea19a49087c497647ac587)
(pk 9 29 0x72496ee33da45f5b68773a5787d8a03fc67f91645a3a30f8058472846707e9df49d28c872cfb6da2ce67eb4a86d13ecf91cf6ac71cdbd19c61eda6dee946db99d88fe5eb186ffcb996cba2c5e99fe5390f8ec828f8d183dfedb3953f98f6a18592af3a6872b149cae649f9dce965de1d84a74e2b7996f64b7c517d73f1d2c0a79e584853edbb8c8e17d12fc8ee7b42e35816cb143e43b194cffe318b85e635db814db1ff38b3b656520c2b7f8e6a65924b0ff57fb6ca6dcf47fb6d1acb2e62958b4f3298b498972d72cb8acf6af9eb362d6f3bc52fef917f0a482be32dab14b4642c621b71e87db0cece84f38b2d4633845a361b0cedf3fe15a8e29972974e4364b77dac90be5eb53b6ce74ca2722bce4c56346e77ac8afd584a2a536075490944e730d911f9a6ffcfff9126be7cfac39645f98d6b9dcb03a238e4b43b0f02ee674fe17d1b8ee51a531980ff70aec902398428b31d3b728fa925a51ca1c247b5feb77994e253fb2e1dcbb3812ef29ddf4b7c51ebd4a41b977))
(pk 8 28 0xe545885862ac2f97d147e1bbcc465612b9748058a3d0330d95719654c2e0ec4eb79b80cf694919b6f3b2e7f13a1078a590e078bf52e9b9a722c7cf39ccb7cb085647feef3236285daecbb5e36d19080e2cffe33dc56d74ddcc4a3fe9bc6a447247fa37f24fa9e3ab09d0c53ffc516bff082eff4ec7e9bb2d733da4bd4ac6f578f4b731a4df86c884f5725f619316f65247a35831e35ba30339f302a17767571a96f3c6903729bae6cbb6d8a2b630f1b907d383f29ff338ce95396918f9d7827532fcef78de63d16f8d2f31874d7329acbcf3e8c736d96e77f3a2915bcd84858adb1cd65f2cb873da9c3e9b67)))))
(pk 9 30 0x7ffe62fd58969ca76f9db175fa62729daae5c0efa8b9fe0f2ea38db630091ceff323709f0a1aab150cd632453ff1f41524636e492e90ce49123e5d55735f4d9bcdb3965d374b5b862c61987548ab6f138734d6e578d687494d5d087b6fe4d530ab917ecb35e431c93b157d48af4705402be9b3da6b0f98e7d51977fce5eb67c736f54ef46aac33037461ca2f0d302e28e67631c381d633e82b57ec51318fa5f46b170fc9ffbd5cc272fb79fc5f558ae15462fd6e3ebd74dafcb7fb1cb5e39cb1ca964e0c57cee1fa18bf8a6d8abf557975255fa861ebeff36d8fed8a9d90e690e13b45fe317aed83002a66c9b3fa3a52997c92f69e8de4dcb98ab77eac47d558a2ada62fa50230e92234d7ca4b7ab9a34eab2add16a37492142bceab2bf50e8b588fa5fc2f93bd245f8292837a9fc2e3d23d9)))))
(br 158
(br 114
(br 135
(pk 9 34 0xcfc4b55c6cfaeb52c0c878ad45053b55bf47d1889f4cd114335103956940d0d6b43efad63ff8b725277e85f3b4677871b34b9d292a1446ff1b039b0aebbe41ff3b4be822f1c981dc09deab0fcd904294b7c8c5c4dbf7d44bc59625339e3ad290ab7be408d56b8aee8047f4b7fc17a26f30c3690f11a5004d6df00267277c85477a57abe42e2b3d7f4df3b41db0f65e9d8ce5a6f7e9485f9458e59467ff4ae5033bc3e467ffadaedf292f96aabe708a7fe27d6eab16a53f1ff84de0446b1d791bf56adcef5585f2fa68d1ae37dcefd46d125f528929ea189549dd09746532f12d2c0e778291ab45a7b35cd87faca71c973d81aab9b499bcbe2f33973833081b4a0a2b5597dff745e276b945bcfa24cfa2ff60fff95ba9a1aba71dbe2983b5a7e4662ab85c51a06ab7a8b54ad83e96b829189f551793b2b35eca1767c2654252b1a1025151a57d60abd85e8d8be897771b9da5b813a4fffd530aadb900aa6ab468ebc38c9b08ad032f8b41a35ee44ee4cfa6db78636e4d8bffaad38f513ea63eaca198d6f78aa34a23f36779c828ce275894d68b528f7a4e6c6b2de24d95be4bedf2da9c7ee547)
(pk 8 37 0x185aedf3bca8fc8d698d92546ebe9980dca1afd13e935ba6c0fcbf0564c4a6b4c27e18efd09f4a6f4da66622fefa348be8fa4360b4e37a9c1f952fbd2d72321e99b9038d683431b71f4c3260e5dc11591f48d4c3e6273b60c5b65094ab6d3757fc82ffab0be94debac67ba67dfa7a1847321e7f80cd166e3e967d75f2c9faaa6d75e0b4eb717ead6246bb2426d24aaebd1a93055b81ff938052aa2199edeb498956c13fedc27d672c7f40d28c917c4d55656cb23ebf4e45dea308187d7392b286d742d92e1ac4f93a19ada95f8d96767d879ecef5318a48620c2ed70fcd8fd0dcdfa817615cd7c95c975bd48233bc364bc681c3fc46f2f0b9afd10ea1ab723528942b0f498c41715ab3bc5ab62d1987f25f237d90fb7c5b72062f237147))
(br 118
(pk 9 33 0x2ae36e86c71d19227a7c9cbb7046333b7e1700648b448b1a08748fea33a4b7e176f77c727ac68b47ae76f973bea31b5f0482e385c6193a486fdcf5b220b6d1ac631c89879cede94dbc111becb2e1bff155eeab0393afb13a9635a4d3b3d75cf59b19c1ae9aace55552e895d6b185c79b185d2467527aef4927afca39eb666e18c4e02474edfe593d58ca4b5548fe613fb9e652def90bb7e575f11a7bd22310fbdb2e1b1cffe19bd40e572991d6aea485d67887b7a8f7445bae7aa389c0723f12f975bfafc09bd32604de99b09ce5a754df1d1c43a4eaf9f491004ee828d8c63556f1688fe6ba6f7c85dbd4edbf4957592a4717ebe3d0cd1a932d2499dcaaa76bd62b09b156e1b6fd3b0bbe5beb22394ac95c182f8cef7f36facadcb437ae6223b953b6fd643617ab2df4c3d4839677a3adfe2ae373)
(br 102
(br 135
(br 90
(pk 7 21 0x55a00e6e7b70b08a8966756c3ef51decb1ef5a339cc5b36722d7fc9a443e15f5a626ffe3deab6ffff9a18b6567a9e673d752cf5171ff4f881545560739cf0ad521d6a6b68dca5dc9df84df3b87b035e787fca74e1f9cebac025899d445bc41535eb8b7ea2d1edca92ebc77175f004f335d3b015f46a3)
(pk 9 26 0x2e9febaa68d0d7950da2486cb72df03c253b729dd789f7a918ce910b855ea488ab90a9cbd5be73aeaebc0a7396392b46f98e415ea913ed228c7daf81b7d77cca7bafd73082f99cce75be86b0a916ba98ad6eab46bd44bff8ce3e9b774ba361f0b81cdccba9eab8815fa25a27786b46239d89cff155591d9a4271ed8b9c59d1ebb63673aaa1fba13e05358141f98c3cf68258d7fe0ef13ff09d15c08acee34677ae9756873d39b7134c65e9a25ccd893ff0344fadc93a28d12eaa49a914cdf4523eab05d3b53e212e4da247cab8df503aa207235b929f5744f87d54a49d7a831ed1b6f9dcaac231153cd68e73fe9c89018b66c4ed51f96d84292679ad612dae9d60301d6816abdf4b8b4e70fb8e0eb05e6c29287ce60042a2436467787c2fc4e3ae00abe86dfa3cc281e971ed134dae79afa4ef3fe6c3e534a12edd59b926177cb7cdf5bf502eafbc5e6076b9fe0d848c36df0043fea77f7))
(br 151
(pk 4 10 0x4a96081c836574ef0f96bd522ab)
(br 145
(pk 8 30 0x2895ea250a7b2ef3aa282f39b530b8fcef7bc03d5ad18783a5c3e05727e929ce232dae8ef0d3cdae3591ad33a2b46e933bc3630c2aad0d24422f58d6547d44867270e7173ce9ce53ce9dc82ebac3dea89b99070839ee8fa088fce5289438fae1ff989d8497ec3f17db1743ff60152cef0d86283e7373d4075cdcefc0a0154cef615a548c7d1dd740c3e62b64885b35cfcabd6270e7b6cb5d787c1fb99cfd85ff57c0ba56e75332758165819dde6b9aebc296096778adb7f7475c87a9d846707ca777f4b9c719c86185cac116c3bfea690ce5ce54e726e06468235bccc421eb614318936c5575e412b073fedcef36fd4e7ebe03dec9)
(pk 9 31 0x9cb3ae727bdcc2fc97bbd7bde933baaa451a3ece4b5ee5cdee6b03ac856c4115d7d1188190f588e77c89d6537045b72492088f7675c2a09b7deaaf855ee41f3430c32799d3b7e9b0ee23676175183ea7aac536df1ce73bd1042fc9049e9d749938d3b0381e4ea66baf0bbdd569cfd6e26ebe52f046c4df6d0448afdcd62c5f4115ba6e245ad7fd05d672e28aaa9478e9b9caebe9cb6a5c56ba43588e05fa9b9c7a60cf7a6e5ac55d38e73a247e8d1ee03275f12e3e8747b29db77d360316e9b91ce9db7a3f46c12326e82095d03c7779d1107df6e6fa6d87adadea971effdff16af8b66fcf74d6fae48d28a5c0dbf5f20a51b37cfb923d873061d7bd6e6225c7d231de36a226f4e7e57dde8e77ed9c25d2f91a6c33498fd51438c2e35b7e7206836f4c27ed730fb8ff2fa6e59dbd33a9b1f53379bdf0a34336bbf41c076eaa07e954b4ec6bc225b70d96bdc1b9346e0755df01d917dbefd3025a075cd646b46add6324b3222fd585))))
(br 90
(br 135
(pk 8 26 0x3ba9ae70cc7a230e8f5c47d2ad1c2fb65b1d6baf254ec6758bdc2f8e5695717aab8c0d0afb9cab388fae71b9d629df98dfa60c407f7a67259c0d588e4ad6874a67ed7e7239a2c55adf0342bb74ecb3ff8fb29ff969de73ee0c395af7d7029deb718a4d4b035e79f0e71f43e722df349b0f0ea9712fe10bad4c38c897b62d87d8bee5307373bc39edc7d3912f1c246177afc9866cc25887dfb23a764efcc94f79b0b95f6cd7cf9fef92d85cacf515e516dcb16342feb8f5363e8080bc43335cc3b7fe527cd31fe5cff0ffcd5691034bef54edca46392a8d714db78ffdb034d91d26189f8e730fb85cef39a73ccf9c26f019f85d36469153bfce403eb)
(br 120
(pk 6 21 0x6de153b0bc6baf05218075c3a068a8dbc215a71676e9ac725c4e4ef7ebe30afa9f17d4d85fc2de1bf0a530ad9fe1fe2f5)
(br 151
(pk 4 7 0x173f32cad7f85c3ef925)
(br 145
(pk 7 26 0x5ce7e57338d9f2a895f1e8fa9237a3b0a35361ebccf628fda4bd607b9a9d851bae15de87a9b1f43f72b73bd29ea4636235387467468d649d7df87392b7a92b66da9c5f2b1707b15afa492add1a8cee1f8be0e359bc776149a354e14124a9f9dea700b085d7cd7b9adcb47c3f0badcb66f063ed19ea2e3ea4b7a4a9b03ab)
(pk 9 32 0xdb37ab77fa24e4a2db52887fb8f6720e25a20f7ee73beb3e115799de1bdf74d86d7ad3bdf9323490aee743349231d7a8b0f9d96c57d419d2a9cb3ad173612cedb1eef5eff6237251e8aa9cb3ae69387e42e7ffe6c364a2f9397a8f59f150cbf9597af090c576f5c0a1ae7d7bd9ff2ba6d3b25ab36c0692e149237a8f46c1f7afffb64a5b7a958b3eea749237ade6a21269c4ffd81aa697d1e9ff168da467b9e857e60124969506df5a66539acf36fd73de765b6fcf94a491c95297f7057ac7a999bc8cb3e6dfa4d8796dca9d92dcdea76af80361b7ebe2dfa8ad6e2a2e3dc0ab95bbdf086c1459e25b5deb48ac8affd57b6f31e94ebe2fc92300e0acf99fa2778ad6ef3c2618752659c0e8f7dbace61fffbbd618d9495597d6dea7e3ec94c2d796717f7e9d90f6c3d3918a49f85c2de1f736d37f32312a9f94dbab3dde6f90b87ca7d7ff37843c31a9b00894ac9c2d17d4eb29201499f8f573033b5bdf313be42e9b37cf392725cfea2f835370b94fb65cd4fee5ab7218aeb9eeb61b2547)))))
(pk 9 28 0x1b62a2faac95444ea5be890b57deadf559d62fa6dfab6b27a8bb88071e5fecde06897177731ff1562e0bffb5c14ffdc767cb7f61c96e2aa62df04b18cb8bdd78c661145c71fa76572ddb0e4b716f96c8662baf2ee5d661a2908798cffc2de85fecef2d03d65be2dd8edcdc6d9dc6cdb65dbe4ac246b9b5e2a85d0d3eb8b5cde1f58deacf9e9ae522dfe9fa7e9d887b7a2e79c68dbe2965cf69b55b7d6ac9ffc45b7138e4eb17ac903eb97ef6dddd1a6bd731e89721b2e7e8fe4acb8c881afeca6c69b299f6037396d65c74881e6bc63430f4869127f30ffdb0a6f7a9198cb65cec28923a6f372434881a769b0bb7df2deadf6c5f9ba25ddcde4ae27a96b3ef304bf5f2eee8969b630958e342ddb23e51fbb6d78f537a4cf6e206df3b95c62923610f6c1e05f2f75eb980cfb46ebe61b7a2a3f2537b8866f921937634480892e39296de6e49bd947)))))
(br 118
(br 166
(br 161
(pk 5 10 0xa20dca176f4268d16604738bf5105a17cb2ef5)
(br 143
(pk 8 30 0x1fcf6311657d93822b173a6dfa97c2f9ee3e8bfc0880dc9e3ce5ce81dc085d0e7d0628afab8d4d0edf604467396fa3e23c1804beae3d5330346beabda4d622766c6706e13a72b78f06ef25d71817ee4ea1f2ba672fae8a7af024d91ef639ddf4928a87f51afe0526f6adf40bc51e8073998ea2934ac475866df49a6c26aa8919cf6b2c7bdcd7f9d7596704ec7d17291be8a9bbd795c04275d43ea2933962aca317f6311ee354aaf6570f9c81e6bd656b85c2713de83d2fb3e1b233944b6c6bf5cfb069fd631e719bb7a595264e07b951cf5ee747f0b298f918e72ba936d75c58572fa3c5c7af704c7ce2028b48a8b7f73)
(pk 8 28 0x1dc75e97d06273e57c0bf543838e75bbe8a8b38e19a37fa4c551387d268ce49d468f58a27526f5068917fd7bfe88aa724636ffc8f6f7b8363204752fc479bc81035258d0f1efe516cb87c4e33ef85c037a8ad164595637cb94fe7ad165c7ade9bcbe1f03d1c059dcd618dbdebc0b1f0d9c80ffe5f1ad68fef33d63c638d152d3e47c816f5ee5f710b8bf1aceb0c61b5444e5a1fdf2040b3e957c47b5f0d8d6879b80c48ae6f319c558f7c4e5a0942ee675c40b5f0f81e72ae15c0d8a4e97d0e1f71f2faa28af731be3e2de8a8a7f13145271efe45a7ac623f11ae988c7757872a65704688ee7fa349cfe0b23a9)))
(br 174
(pk 8 26 0x237cc3ce37d5b7be92e042e7f298922e35e3d18301d523d9d1ee4c073e94cd628a237bf7248cc57235223d188fd7fc0b7a94ba0bd516cbadccec79fdebc739eaaf1a533c67f15e9b9d070e468195c46a727be843ff2c882e79ef81e9da251e8b19dee527fb987b428f13efc12fcaf3635ba1f7c0e19b9d28a67525bd0769dbec2e7f7c846c726548d1181d4d4ba1cae515cefa875686379c18c6547d2894585fe5cde79ad4983612e1d6fc2e1b2a8b0ac8ef95d0e9988f4ec2e8bdfb994be4febe1bf317da1595bd6f8be9247fe9b4cd6e172d153788c558ca4ff448f23d239737e260b10c123fdcde2a074ab3e8d2971e0b6308e5475a4dbd6fc0f2fdcc7c077b97dbe1f2ba3cfeaf)
(br 153
(pk 5 10 0x2df37f9bcf3b98f447ee488eb1cd6e9bbfca9de8f59)
(br 164
(pk 8 23 0xb7e2f68e72fbd409dee3e48667fd137a2c97d2a72efc8f1f412ce972a1d97ff2fb1a4d3b3bcd62047fefded16e046b5201a14994a318c0c54168b71b9807fe0e10a8a070cd26478337b7ae52924ee68e7f91fc8ae8f23173d406f64737b2e9b085effcbe6f648052648efc2fbe057fd246745b1b89164e5cfe47b061703dbd6fdeedf00ad1021d2ce19bce496f18e7235bd9)
(pk 9 29 0xe408666046b1fe89eb3d508ac8f6f4672f85d54aa54de6d832ca4ef930f13a3fddfc7c8bf1598fd6e7be6f9f418f7c4f8e4b1ce3e99d1d1eafea413e920c998eba90fc43fb1ad28a8ab70d9cb997337f118dd1463df03c63e52e6544226748fea4420239457cea28fe9b78fcc2fa3b7af937a76db571ae6561bfce7f03d5c6a5ca7fe08f3bd652baf3d14022b136d885b6078377b9bc5fae6f9150373a58c2b5c651f31d256319cf04f30ab1ff9dcf19e6beff79c82a569ae8f438e742934db7a2fdf22b7b9bc7d2d57198cf181be4c773822a3cf076cf44afdd4067b5878d67aefa57e517c61f5ea3a2b20f986bffb70dff19e89c7547973f18fa0cf3afac41ce86dc7f389fc18fffe03b9aeb6315cbe757103c02358f4a9657117eff00dfc9c827a86be4335b8aa8a6f81bccbe3391c4e5147ae2016f11c637f1e8e7234ad0b01ba444ec62adb00bfc56178b4617e4942f628a36fc73aad247d6fbd56d302ff3dd965cef)))))
(br 114
(br 166
(br 143
(br 125
(pk 7 20 0xe251477f50340f06e0a179b274ea92381929307d920c365f3afd945fc30fd597739b4ed5f575b08a5b21e338d6a5b3e76986b2bed6715e6e717d8728cb7a3ea6fa536c1b8ce9171cab07986b98b75cfd495c4333b4b3a1b96b2fe91fca1ca55227)
(pk 9 30 0x14b28a4c5f9f4e544df93b709e6ebadb736e526c8cae496badc5cbfa610dd640dfb385c9b9f8573f5c8f54c36db00cda6ee559f530a1e06eea59c65cdeb81a06dece066ea83107245952c39b65b92b96290e7ab22bf13147b44b2dd612e1b873fe922e39f515d1bf81b9aee4ab84769e986494b5728a1ac51cc3e9b8044c670fd6c2e5106d0509a4aac4a3604524bfd7fb0cd936724352cae5b1dc7d490da39c9d484dab99deae5b9895ae6de5bce138d9ae92aa02e530d75a6e479ff3784ff33984370b967035eab2fd5cfec26e96ff3101bbff5c8c92514734ed225746e0d29339d6519c469252d5c3f36551b49b7d938f62fc1b1e871af4b557a95dc91ea272ab254dcb3f0213a90ae2e1f7f0ee274dc26b652c0df6cabea9d8b38b9484df69b8efca390301ab8ce0755bfc7d28a50ffe954ff338943e5f274675d688a27fed651b7ca0d03759c1f9b8e6765966c234a92df3f97ce462ae0c51a8a6fae36e1c874aab18bfd3b792ce4fc8f52c6dc27f9817aa9b3f7363))
(br 135
(br 155
(pk 8 26 0x8d3fc3989772871a8af9532dad7a8551a7b4810393a2b1f47e3396dfe0a753b8578d1586d79dfe2fd330cd4ccebe4b686b9de2439ea55f18f1fbe4b60c15e6f891bea8e7f986f973af5727a969cef833becf1d6952189f5b9eaea1b4155ae4e2569b963d56fdcc24b18fa822874dcea2451eeb0da43dca9d8fc4ef96f96dfe7ab6caff68ada0ddb640bb39d9fecaa4f8bf5890c872b035cc39a889855ff36338b50d572a83655c82672368ab1eb618937561b7677d9c8b6868c1f16c3ee436c5236f8c6dc5772a8cdc8d2bf107fb6130e37143fce1)
(pk 8 31 0x16e475ccc0ada6f15df2b9fa395f92a61f91c3881c2038d1e7477f1ca1e1a7ea1eac1dc5ffb1f5264e86c0bbb09edbe8d0d21b561195471fe9a34aa06ae734403615cc5426e5afc77629812de347d1ceab13a4ff88e72ff5b8ee1b28ac27f1faac5f9024d23e988a3ea3b9ed856d378ce06866b746aa89c813918a4cd87b3fa35a520fa8eabe2befb189455cd2fa3af0d9bd653d9d51a7f01cd862b43bbf688275f39dce98d30e0f6f8e0ab9a373a18e29f677594df12d4cfd21b900ce5be7f46e75455c9b71154746e39ff11c2286948392fa615bae7e38248cab6f81dfc5aa2b69884c814688ee2f90b8ce271fbf426072d902771f4a6a4a70e388044ed755f1c6cebe2891cee36728cd9bc332d6146adcb7f67ab91f))
(br 125
(pk 5 15 0xb699fcd7a352640a496c36ab2f8e4ac2e2751)
(br 95
(pk 6 27 0x7eaacab8d3fbccb6ff33b3676a4cf6db36cd7895bdc85d49ffae3fc94ec527e5f478c40dc5be4615fb)
(pk 9 35 0x36d2676b786d1ced70c4df735951a176f8f5fefd07e130f63c738ce435b90295645a31ff0d80c47d074b47edc4be798ce39ca290c547ea2070d886fb4a06aca43bfbf56e8d714784fb1f07d027d37434aa5a4c6c46673023d11bf8577c9dff80eca59c47f785ae6f0fa442e5af59b00784334685dbe7b3083a3499d43eff3f82503dc706e436fdb80c6cfd4659c4a0e79ad0bb5cbf4522f57216a895432da990f438b544b7623d33e0cf659c23d2afa896c0d375bd9634e133f0d468be3edf4985b40e27d3721ea6940f087ffc15c23b8c50d5b91ffe1f6f8e643cb3b6c2754ea6118d5896ca479cbf85c21856b23d6f3fcc43ee0487838dff09673aaac3d06912f9f85cde97de1437f4b3ebca251e93a03432afd9fab58a39dae75712aa33f80dc9fa7239d0ed71f85dafd457cdff50faba483da9544ed03d63bcc43dbe510d0f1bc5645ae872b839a259a47cb5267fe2bd4147a570fb0e7e7fc9030dc1fa486e369feb61ea559f4ab99bd2436b5e1a438b9fa721b436f5495585fff81967595ae6f9b520fd7a5c0804be868861b87e56134aff2c5fd65c27549b8bd5242ed7f9)))))
(br 156
(pk 5 12 0x104940dc48e6dc5878667f49bfedcb3242b520347798e7)
(br 174
(br 155
(pk 8 30 0xd6539f4fb0ffb3a3ced7fbf5737cbceb51b4e55634cc8db70ac146056719fc1b6d837309fd5c623db46d397383ca7adb6121bc56b2ffae6b12dd4d6d6303de3cb04bffadd63a187ade746b70b76dbd1a091ae9d962b3f9388c0974e81d1a1db683b5ce9d333bc14fe21a2d462f9e905db0763e953f90f58e11196ddb55b778c5a55138af6cff4c4ca72a9bd36b713e477a44e0c5546847f0397c336fa34ea588adf6f91f84d75b8130c55fac613b6e088284df69b1fb3658f963da565b8e3ff20ad024c65bc127cb7233e84dfeb3e19db8e8f4d882fc71951d5f22a4171d7c635cf570ad86341057fd25ac59f53c26f30a361e2736e9c1d42b984cff7f038f9e710a311effa83dadbe5c22b48a3484feb2a6c424eb9a9)
(br 159
(pk 9 31 0x7b2d6b87e1d248ba4caa7679f3af92a35a4c1b8f19d0456cf81986a6d70c56d33c26fabb19048fd720e5a10575cdf5a9242067a49cc2df218702ac68d2606e7486a88647c1b98dff32ba1db6272ae1036f11ae6934498ef310938a9bdf2a28c6492ac23e6596c4626f91fb0f510bae6a60dc0deadb0f90b5ff41887456f1a9a35ccf306aaf911eda4d45ea516fb109c2e1b61526d96dfcdb52c261d439b6b4fe36c57fb67daf3455ce912086e52f1eb8f9d72ce172948a09a2d318cb38375719d3e6037ebe4a40d72a4f0a761fe85be2735e4349969fd3b0b86ddb1f9a2c781e7d81beb1075ee6499266fe103bed0e1f131bf863cf368a07ab8c91824886e6dbccdbc227293450bd31ed048ee6f59be21a3510381bd343f9c463161e77a4d0ef96fbce09dcdeb478a45cffe32a150adcec4f323ca9f64ede4be8de43ee7799493ab1139e6f484e3f5fdae7569cf394bec3ae04c372ac51e5b7abf596a5ae6426347)
(br 169
(pk 5 14 0x8f7ef9bd519453e69c3aa27f1f8b785ae1ff4f876cff5217)
(br 185
(pk 6 20 0xc28f63209fad9bfe60efe9fe56b9886a91caa9b27589fe43ae3ce483897779b79fe2e0c55331ce7f)
(br 133
(pk 7 25 0x3f87eb631884b63f03df3fe03fdb3e2379eb8f3ffae62fc11551f40f5961772ddde496188d5c92f3fd1b6434f0e5ba48f9fe92f37eae6079880fffd396d9607acab77fff928475e8f30d4d73a76a58ad367ceb9bf4e03c381a37d6f3e1f8ad8de6575ce0833f6c4445ff5558bcd4b2747d0dab298c6b2ba90d706fb03c5676aa90f01e77fea586d2bb947d1acc6a76f15)
(pk 9 34 0x4785c493fa3d6e23509ff5c7e2906bf7fca61b8a696df67d6514989258e9c931d72b2ce55b588c7548d7303f4e9d83707fb38b90d08d6b703deb7c9195c6497f9b6fe272388705260bea76f9a703deb3f0a69d1a7b03be54b537aeca494da4fec438d6572305f43e856ea67457c91cc4218348cea3a2370b84dffaf1e14ebadf2c431f902875b10f294e523f595fe17fd11b951e574394526935c747efd3b3d382efe520bfacc36581ac621df5884606b5d878fa35b7c3621ff0e96d1bb6b2ac4c613c7a6df7543f2b14919afd9ee60c3e952e6a76f03b36478b7368705d36fe1b424d89884635b59c9bcb23ee63f43a8ca99f47ed8ad543fd8c1eb8fc1743a34b75b3c973b415cc8e61956ca231305ff47e21d76da6f7c2b6f588571752f9f537d05aeb988646b99864ebfc6240bece5f919d0e3eac44e9b1ac9b21ac5655cc2f4e07378fd8c6fb737ea88e49beae0b6c7ea43d656bb6d4ffa7f29f3))))))
(pk 9 27 0xdf5cc560db856204c4c4e7e1d1ac428e613132e1d196e83be6f958308e4951096e8c8efe0c68c1aa8a8c50edf570c62101fd849fc54568eac3302403df4dbe58c46898fa09467f18cd604d9475b7ff046173ebf562f18ad1b8b9d951c620f88db6303098d6b4c21fad0bb8bc6870da1d7f8c2aac6d7df138396e5bb8b189d3639c8ede0352026628746a0a30e8256e475cc8d9b5583a830cf855454738c58f88e2874dc1ae6188e758f544bd944df12fa9a1ff42de11ad731f5654da35560e0312dcdf11fa1c196f4d557303a1379fca4219b1ed234e704e6f85beb99bd54270760a93c73b69886521b8a5c431632b04d04738737edffd281ad2ff8669257152d1fe2647df5bb15e3027fe4b8d85a8d4b8ff118ea1cfa74b951bbe58524625f0603ab0c5fc0636036f292bf985606b5355c22bfb06efd5ccdee2956e1fb5dfe8f12c3adc3eadd4bae64687426f82211fc900c2525fa1371f320bf91ec8921acae4a7d24b0ccf6074d9bc4bfe12a678cabcc06fe8dc738c50edf292da7))))
(br 98
(br 133
(br 155
(pk 9 29 0x1ba1cc636e99b6a66fe53c739c71d2ee532baacee1eb5e01abc1e72e5c3e89db4b68d8c636853571fd5f5573b285783b7dfe1373a1f7b06b2bb7e0796b7cfea7ca1f35e73b6e8706eb2580b54aeb765fc72db90afe8e487d5097131dc11db67c720cfb5b42ee18e2d559c9880caab70e39573c97be26f2fa1f2bd3055686cff8a72887edb2e89594728657ece6d95eb8caab159575efb37886fe5b67c31d57758365b643f0ad5595facf98aaadf0d1b677219af6296c371cdcc3ea98af573d108e41f7f44cb9e71367c02a581e09d92dbf3da33cd96eab3196a356fa0a1cd2587caecf8ce2b06e0621826576ca5dcc5ba1a1e6dadc5672b6e27f0772b62de867aa31aa809547f650ee76b7a33ce3ea98af03c777ea6d5c9b130dbc644bcb9af5b87afb010f954ac5ba4b438a8ac0c4fb3e0ade1519d4d540caedf90c144f855af72099fd6d30206b2aadbd711e863a6d9f15a1cdf1a2ddc8d17cef19ce9e8ac3ecb8375b27)
(pk 8 28 0x37fdf9d52caf2752436aca1b069da6c0744db6bdf63189f04b37dedf65153715494da9a8838d60293fe80cc6b4df0c7567d469812d1558899c87c09c919d554cd781e43d6257b95563592439de3378db149d267e833fa257c7f035331f118cbe5bcb80df95eefd17dbc3e2ddbd18bfb2511f8aa96b290c7382a9945bdae6058a1b3f98c6b2d2fb8ff8572363014fa4603afae6f395c31fd04e6c79f6dcac41872bed784e3f0785b7b98c1a6ce6a8e54edc31b28aeb2f109deedf2bef472575135efe7bd93026fff827db03cbe3e84df37cbf25e70cd26b71ac7da1a260536b15951a872d3f8a8fede152b7f937c4af3d))
(br 143
(br 100
(pk 5 18 0x1181e275152c31dd9ca29fd641b96c3e728b8fa473ae65705)
(pk 9 30 0x92aa0a33bdd7ca252c9c3652f7c93b61ce327f706206c4af9d42728a7f0d90dce8223592fb45c926c84f6509ce53618d128fad88ab12e2bacab63ca589e7729b46171549c7362aca9b0da984d642912f7139cab83224f6a377b8d675729edbeb28af360a14648371273f8e75b9e9f7bf5578c0c364ee5629180d7c44d55143e28a8ae489f52aab8ab46eb288cc39a2df1c603068ce95c15beab06e8a666b06dea73627f9c8f66b274140dbd8dc06deb7c0662ea7f87d065703b7af579c73867c435a8fe81b9eb56c8e5fce2df5158b7b654a7d89407ee268695ee62b806a292defd9392fd42e2313bdab2b175d265b15e6cd76bc4bc4f525b9a9635e3d0dae219aadca274986fdc0f470eef6cf8e70cd0d28aa2475940d7db8e3674981ddc7cb92557a2a24a253d7499cc913c7448c158a1b1cd6d68a7da1bf46ffadcc2aceecfed8ce5b0b9ed1ed7a9ccf6b291ca2f5fb0cf73f3893a61b005ed9b1fbb63d1fbfc36fe395eb5545f63ee89ec3e0377f5d269b39db9894ce7f3d56c2e263f64bd6c41b3fc0d652f9f4dbf53f8266ce2bd59edaf289ec0dbda8a455c689aa67e6cabceac5fa7f2db963))
(pk 8 34 0x7f3d8de7f204268d594ae0cc0a88de7d67c73a48a2773f9b7be7b439dec514ec6877ab5951a6c6f2f9fcb54d0d72515b5639af1f4ae72626d8ee18ffe0c56aca3f559d54d262b037ffe9cb97119ca7723b2e726dd3469eedb1277d1c0224b86a88adfa9b5704eaca3f7ea063fabb387bcbad3da27231ed9233a8112689f4ffdf04d17fa04d7edf45f7f02ff6f5b986bcdebe65c4dc96d8d1f0b48c1c81378adfe19bd52606a7c45fa27b55054dd563e866068d6fa66755ba24812965a0d1358bd4ceb8873272b85f6fc4b3d3dc0477156259577e1a00d1323863ad7aaad1a0dc0cae3d717bcd89bf571cf973159c87e983b87344ade25a9676d567cf72a751fac47b31517e9efeaa61323827f7b63d68e5c9b3923ac555c48971af706e46b9c5a5)))
(br 82
(pk 8 22 0x51b7d2afdebdddcfe25dee39c57d587da3848de44bf2271c0889f0b89ce1ce5f03e74ea515a7f3ec284ee542f74a2515d33944efd1ac84275a08aad977b9fc7c022812468a10fb2e2b87073a982a35243e8b40d901fb7d0b6af07e8bd54819dcabf5924b2dd99a5ddd0e0a18a244ba2d24acbf21afbf9027d0929f4c0a49fdea5a8b3a87cafdf0e7531d7a497c8439c11011f2a7ee9b3f8f924f71f4d811f9629229ba21d792e48d33dc04560f823be776307f64af7da6d625227f3)
(br 133
(pk 7 20 0x2973ab24c71d78c724e4f19cd32dcd625b2e38172e3953492721397eb7c6b0d92acb2e156e92c2fd4fd7802537f86cebca4af65ce75caebce70bfa20940a5fb7cebc12d64e5c72e7cba88028dc5de1c0a7c97397e25e744b65c70ebeebd451a467718a9484be0093bd7bc672db17ebaf05fdcf6eabf1c72517ef19c8cb71cad6597b3482289)
(br 95
(pk 6 17 0x148a42b6deee27f3af00557edfbce948d0e0542258d073bd9127f720a010ef250efb07ea6960ad39b3fe349be2516329b6ff6443b9fd4f7ca67ff3)
(pk 9 24 0x5890cbf20536b34973c4a53fc0a1f2e72bcb67b077772197ec52b3bdce2a39c55f9f85715bf0b95e5b03d11cf3aa40ab23690e43dce361afe9bd78ebc51fd727f628e571c0508879d14d09dc185ce258a0d2ee0311684739ec5f4a6753675e8d4626d738f82a34ff971ca515ce0c74a79e1db6217fa66bcf3a30bf430ebdfa0215f3a5cce72e6f75b8ab6c7c448fadd45ed1a1738fd33b944eb71d8c7f6bbf573f9173a64645d9f3044b7d249ce0a7b0eff6df710f9f69416d0b8dcc3edb0fbfa7f05468a8bf9b36c9512e44afd5910e29df475e1f17ef939a6230f8fae2050faf8e64a03f2526be4a1b712d3111c3924ff1f233a9ce0ff2945f64bf2df0febee412d1b9bf5be723eee6a2909fe989dcdb3ac65122ecabc72abdb60d223313dbf43e86d8a237daf89f2c50f318bffe28a54088c4aaf3ab5cc627c1cfb8d39c51b7db2581b39c637a92a30e7baf4681873d5857fcfee3873873fea111c928d3136314a065aff492fc2bd1857f2ff96a243f63469fc7c2f9cef536ff47e42358bf3fb91f7fa8d73a2fd3617ee42a991))))))))))),
(br 202
(br 135
(br 159
(br 134
(br 118
(pk 7 31 0x4f1239b3fae3d8f397da9dbbbb4535fd69b81e6bc8fcda7da0ddd1407f026b808ce004a49eccb31558c980f4314f5d86bac0159c345463d35fe329974f66864f5932cecf9da9dacdc09ae4ff215b993b6f)
(pk 9 30 0x8f6d8f43b88c5179574ae54f632d73b573babf1c7db4ddf3966ba90ee01059af4ddfac3002d141bbbb9da7b5c0bdecb2183a462e31cddddef3d049a82d0464e49cd7f588fdbb3071e89530e4ce391a3c1d39b2cfc3e8921afb3527057e878e3ef9098bf230d9b6ccf79a987c09450ccdaa66400dda2950b5ce7e433b5bc758fbdbf1975af2ec9bd74b0ce9f80b6dd133a9990c3fae93baccb1f69254948e6a9b85986f5be4ed04aeb59806e62194b6d8d5f602f5a0acc0bb994cc90f5d267d8da2732caaeb1729949962e672447235d1a76936dfd89caaebc3def9a61bfb39008b80292d7216fa764a8705d45be72339af1f296d90f13aebc2c399d63e64ae633a4c462e35e48f9fea4878524a881f23fbd70bb7c2ae4349738b9fda4be4b3bd2890b90fa583f373efbb82a8c1475aeb19c92d269bb53eecc7239c10a844dbb1133d6a590ced35e890ea363da330c92163da8a24ea6f3b8f6d43f153d2470b90ef80dc05129bb6ee87a865333ae1593cf0dba63d054df5c26573949cd))
(br 146
(br 119
(pk 6 27 0x7682adf1a49490de4b30c0df4ef03c0d2228089a24cdb1e6a55f2174ed9f128a93937b18b1e82d4b4d)
(br 166
(pk 6 17 0x16374404d1a7039bdc4ff237125539dca7f5e23f1944ca6832a7a39773a5724a8b15c4d40f03a4dfe0b65cf6c38a4de0d98106eb6ad0241d26cb95c2ef60380ecbbd85)
(pk 9 37 0x927c898d63af7b234a049a4469c5275e3379d4b4f9e23a92e8c3b86d282fb6088f62f51451698135b3446ae1d4b52533515beb154b8a65f51838358dfbc2fcb962ee9a59d333a93a18e3f7dbe48ea2076bf4978c86d706bd72d06e09d506e3db600c5a32b892261136dbe9c2d1dd4c4dc4009ddec3bbbc117be1c12bd898526f3a1ec6d248130d22751fbc6c52ba1dce82ae74d1ddca6f3d257e3e86d34f64758ac5dc816b93a358cbb96cea6d5b4ceb8a663d1d28c98622ccf66b5b6991cea09498ee0ad4b680b6d1d0bc93357b499a3219ef9a0e9eb5c0e2662615ec131721c8e4da04cee152f750c4461f8d85c0f1ebdc90b44de624cb3a7626f32a928b5be9bc2f4fbe1f3638df44164584d3493c7f68ebd4b84fdb402513d0bca6f19af3bbc77af12e7b4625a8cf6c532e019a5721a4cef320ab89bcb51a4da5309c7a974dc1128a28c6e49a937dde927cf11bf1ba66be923dbc135a51025c784531c6dce9a80e499ed53711d0a145de7762bdecb822e74a2a4da0f0b4142e5668866fb1c4a14d3152d4ed1e530ba247c98f69ac05d3fb402a5d8a4322cf6a31e99ff)))
(br 118
(pk 9 27 0xf67786c5c613a65a0e8dadf4ae87248f8e8ae4734b83b8d74c7a574918e09378e43e162d4a4dba5416fda6b8804a9bd62aa43c38e0b3bac72716a51cc13d6768c1396aeb2b87d74a92c583f660e9ecdf6da4a3757e8dd331d52857c6f521d6a2c1325ba28dde74aaf1a8a2eed8a928f9eb3b3edbc1dd269f11cabc78a68dbe619295d3412728e4d25f900fdd03b0d92d3fb58e39d10b4cfbe253d28b8ef5a2c4b54a6f30fa2ecc3d52d1ca584fe435f10cf262557b9824ffdea3d49488ce8913957acded745be566e41bae60171430a2f6756f8d624ddf3c79464c4631c9374506e1d3bd0e3ec95ea13488f74b8f1fe0f8771ec22b36874ef2318e555cc0d30c57e47ba2a6fa07d323fc6092b90dc0aeb2ce842a1e94cabed52e6b5b40bb902514cea76471f43a52426f7a8a51e13a6a9639eb81e0165c120b5d29a15cc13ff9862b54522be30e6de5330d2d1085f69d82d1ef9a2b9a1cb64ca2ef2b846ff5ce8a1cb4a68e2af94995e499)
(br 114
(pk 9 29 0x4c2fbe1f41238d67f87e1c136af1a9c94b40772a6a094889a975be85044de25d558a6ab177737b0b7cb47359a08970a08a9dce0dc09f329ff9023586d1bd42a2730c235cd62f389f6bc87a983b1304c7c915149053bc4fa9bedf30df4f665ce2af58374785e08d784c83e796098df131adf28c40b7ca285c159f5b7cc6c1ad1b50ef2d51f185cde0dd0414d1566b9a187992e2fc1118a8a96131de99ead782437fe2180f4ea21b35933ed084b83e1d2047d13a34a47929ed63857e59dddc6ce4e335048cae643deb659e9589089eab90412a8f728d7304412eee6a9314d1e54d79aa4d0ef1c1177762ff9252608929dea6a226153983b1180accb98b9083c2765aa8f1a3044a5544c0bfe4083b02d30bbcd4e1f7aed9e665c9aab6dafde3b15e35728842815109ffd28ccc4e49328de33d8754cd1fa924fa1fb794886a9469947fc10b8e67649bc3ba91fa760a139af36755045afc7cab2662ab9b6d7e1b8710ff693eee49b50cad1f6b412570d856e65cc4ce418ad9d4d54817f81cae42cfb9d58ba8ee18b3a43b57ca76271f529ea8f74239235f1)
(br 151
(pk 5 18 0x185665aaa475d9a6f7aa4c1d0a573bc1b9aa1c823e1b49)
(br 154
(pk 7 27 0x16ae61d46e13683b3d8c5ef1389746f789f3fd2bd4f679db555c90bc70448623d18e67b5e3b5fb6d55fe7b3d6286bd31e88f6e83dff79c9804db0911b0a76f19af297a8eb0ba4c3ff39a3fc13b63d9b94dde14e8a4cef9aa73d92968e63c7aab9700f46a6823bbfdef3da09921eab8474c854e0987)
(br 194
(pk 5 21 0x4d6f9ebd6078aae68b550ba9c85ea1f1cc935439de46db3da1b)
(br 158
(pk 8 29 0xf30f815289d1d5390d7589f7da72523f5123b30aa319df6a24878bf7259d377bc14df2d1ef39f3935891a2483f6d3055187548b596b1b3510f8993b7e8e4afa8a7b7f20e8411f01271bd83593e17a984226fd3eb94c30dce55cd50049de16f3940546a6932ab3f383fa60af5046e9ae2a3f0f84d4efd00aee5c37a9d860a24df9b9688f1486cbbbc725304a2575fef6932d65c2a7fb7cb3f99664e46bb847e29b9aa1fb788d750cfbfd0083cd75396749bce4e34edfa79dd1732ea747)
(pk 9 35 0x288319259c86f1d393498133a5f9bdea51ff1c92ed7e09bd94554cea6659d623e85d7352459e78f78e91926f2ceff026e3a913e8b3bbe4398f2178ef90bdcc1dc4cde8be74a25bea6697d13e399ed8fa722ca4971af7b04c62147c023ed1321be5160dcdeab972daa67a22c85494649258480792ff45b6c02fd33a25c130a113cea78a3d8869df25146c1f62bfc120980fb6853b33a1bc20377d9675ce893329d10dd3c99a8e776c021b3dac6935e3f5469c7e6f7a81dfe6a26d0503c923e53e5cf6523d873d462a2629fa380bba8b5f91d6872923ebd48e674ee8b1ccb40dd5493da471f4ce89fa77e863a1c39a23e89f33a60431cfb0924902625cff440e17a96d5a0c78735133c78a23cee0dcd4b38fa0225f5ead78971ccd596873ef6c02c5078311b04bd82a304e8381b9891ec5a6f923a8ad1ce9737207bc706ecb89db60123fceb47e3b9ec3103a8d523e2c7dd128838bf0e37f9971ee2a8a9d951ca0428a8b555ab10e39991ece8fa9436f5d16aa7989ae63eb7d10c991f8a4a65d68243606e026b37)))))))))
(br 155
(br 133
(br 146
(pk 9 30 0x3bcb718b1a25dc7fc2d0d67db667477cccae55ba026ad1157fd18665dcdc78fb6f1ada1534db3bc16b45d95df0f1d59ad1af92056d2d89d3317e0719514d02ef968373db6d6e5743fbc1cc39919ded144c9bef04ee713e3208bc6090c96b9edc34532df7bd669107873ece0cff84cc34db6d66160596b7d56f25be5660aecef1a3ceb314b56c7bc0b68a26cf8660a9bb501e1bd316b6d76bb620089a40bef702273daa5d2298e9b230cc4c27e8accae056983c4e64f7ef8b4f6aaf8c46eddba3e2c5daa894786bb71f8d69bd7812ef0062dbef795c4e71431c42fc80be2d796db32978a15aa621c6f7b8902b6919810b4aa9824ef750a834d43a767df075f4eb7d9b8f76271ab439be7d0ac68b6adbacb6a96330acd975a98d688aac59fe2d0bb6153ff154c810cd3744914dd36468098155ba263604a9a6946dde33d)
(br 114
(pk 8 28 0x1ac1104b61e3fd3626157326ea8371d79ef0795c06e8cd15c90d767fb95eb13a7e869fff61ac1d2fa1f792d04ce8fa1af6d6d4083b0e6ec67c61ada9448c770d95de3558fa8dc511ee5e4b43acd05734dd8a0bbe353906e9b8c8cc0794d1ae556c509a1c36df01e3e573503be56796a646674a94c372191f4b09837e355863be06f55ce9810f944fa570861b5b8fa54b7df2bb3e9db904ec46dd59994c26ab7fbbb89f5b8cccb09aa8577da996130f4fded95e6eb988cb6a3de328a1b4dc644fd106e33b15566c27636a6f4471c67db5db7cd5f31b7435e230dee82191a99ed8fbaff2747d247cc7069588bf0373f053a96b94391f043965ff82537218e973b51022373760f9fe27f22d20d3db2afad6c0ec6aec25cb61f5335f1)
(pk 9 29 0x6d954f556078ff0c40dc0f1ed5ba18adac5f618dcd063d9f5db910e7b8a399a1df34140e016d9aa1d1aab0daa837f7838d763212cb9fe9b96e27c5a4ecceda3c8bb83755c1629a280faa8896e7af5ac57301e8c1436cbd337dca0bed9f33a313bcea1d235dbdecb86d571e358665b0489d369603e77edcd67d3b0dab2bd6a589dbe6a870578c1baed733921fc88dba4619824869ba686c7b363fdbe7a432d188244fab57e5f4a8ac4ef65ce6cc13d57cacc6b55f10b9ca9ed0cc8c87fea5c58b51a1d7faccef11f7487a6d661d302998ee075b9dedf1556b7d45c97485afc131a2edcb7d333bc1518e56e779d4360ac5ab313ec8ce623cc0bd79df48d56aa5a37b61881cd61c81e912acb4c745a6e82b36de5c52ed7eb7ef16c15546381435fbdbea216cf79aca8f6f6a6d31d448dc9deb75d9a35674cb244144b82a735565fafba6a4ded975e73ef1ca32ddde1582ece47dcc2be3598f78d7fe3eb7d115586e6e8b3ad31ec3a9a9b6da668d535d1391f113)))
(br 169
(br 156
(pk 8 24 0x9eccff3de690cf1def4449c8cbd226181535ebb6a3c31c06cd71db3da6dff91801db09390bfde27a3d87ae91a69ad30676754530ea88daa889cbdc86f7e58a745e3bdee745f804e517e7b05db6599eae6dcd2acd9caa2b2e4654722a97dd52c2fe29a39072b9182b2fce09e693caea2468882b2d0d4dc133c9e46b61c91e9f54fc4101f92a945763dafdf246b3b99effd)
(br 174
(pk 7 18 0x1164653aecc8297fe7198919561a0913e3af138b67a623337423ea951786ef791117cd22c7e270ca382533d826f5bd6a827169b15794149f7304d17fa3949e3cf78494d11cb1af4611988d88faaa688a2e1a5d99f71aa9d1ff6eee358bd551bbde0ec463655768246ffef97a8589e0b47a2d73235b)
(br 171
(pk 7 23 0x50f8970768f5cfdf4f6acc4e3af3bc8d0e0690e4d76f29738dc8db1c9ab670d88dc6c6b03a1c8d33413b534f6e74651a07e28bbf6161edf6acaa5ad9d1b89c7eb309d1a1961cd8b67b1dfa2ec689cc35cc651b82fb1646fc48dead338bec5bb98fc4e0b2e6c3f9)
(pk 9 29 0x5d898136dfb9efafdec72e280daae24eada16ce0698f9c66bf871d7be479c74636e805f1bb5d19974ba27fa459ca5e3af275be358660beb8aa9541575866f7bec2fe206ac5164ea6cd7f444eabbe634317bc312f2ba8bde785ce8a36e9ec337e9572ef7b7c6b7c95d66f7cb289ec243dc782c17d3a8662f78db68c47ae6676e8ebd971ad66aa075f54544d26d0cdef21e795e9cbad587ae70add8b247ec270b19c8b0dc27f93d68b357cd2c4589d88168b06e33b7df247cb30f3f598bb16f559a3fdc3ac68502c277301e09350db1518ef7bc14ba8f9105d39ef34f7444154e0b5ce0975ee9e2c5deeae6b65cf88f79b67a9cb67505ee316c65ec0780f8f659eecf4f45836b324b1634e4609279d5eb87b8946e89826a733ccfbc78ea7439189aeb50d44ee60c746b6c554e7bf7dea161cd6c2a8683735049ec65654d89d165b65aee5ea84ebd93df6aaa63a44f74689b15440f316e9ee82648f11f1a0dde3e3972e89e2d664d0ae5c1b8cf025db9975731ac12778582619cba2c179e67b6d66bae20b1b315197d3))))
(br 85
(pk 6 17 0xe37672f54ceabde779cead9eaf63d4d9ea361503aed1be87bc4f74d8d78cc7cf57155a62ed5cf8d23)
(br 151
(pk 8 28 0x16130af1b36825593a32ee95fb0f2f2ad55679eb68ed5d9891a7d7bdf21ae68638242f1d35ffa97699347ccf72ae8bf7ca699d0c70f8c412a6331db333bc07cdf42c1dcf6591a9b9aa5c02b280450f1a3a0b88a27475ab1f51a2fc35cd2f235024d052050426310da9b948d8f769ef1da1597189d4d5f6add653bc36860f93634662344dec55ddf9cbb05a34f73da6c7436dcc2f2ad1ac3cb661867366600aac17639369a0d21d97baf7d46ef9ff0af565cc777dab2ac767b9d5b9de6b7bea37035f2999ec3a0e36ee88d40bc78f73a43fbc86f18faf92ba6607053d23)
(br 163
(pk 8 28 0xb5378ef917e872058b748cf1aebdcbd1b826f66a279edde02cf71aa288dab674ba4f99b2e53db2ae96f7878e6cdb7b4391981ba575b9c85e4ff71768bdeacd46c556dbe431d1f1af79e826b6393da6e017bcb63d9a2d8553d22cf82d35e37c85f666a9d8f694ba6f7adcf7125dd32e35c9de5b230bc2699cd0a85b2e178d816d43d01aa52d0c5b8bdf0463b85a36887c8625d04e5f28b3bd1b9ed977bcc88c5b5d237bbb)
(br 109
(br 205
(pk 8 26 0x14d34f6321d65c7b27db1facac5ff07d0909f2f74163d288ae4a61d1881cae7b53804ef43e78e55d61f4ce5ef43a5f4cea74aba591eb65d7f9e865024604fff1147e675d5f91ab6b92b8287f57444f3ff3c16a7236a3fd440a02a7db33ab99a8c4ffcf034b6c3064028f53ae63d16c7de72bada676882aac67189abde371ca889de465b2b9c9b7eef6b705678052265b6c7345804ed36fdc4c1659a1d6e7784ce75c828aed796fef61e5b0ee161df3e3cf79eee69c1c622ffc16371ddf)
(pk 8 29 0x5d99ffedb52cb65151baade73baed0e05dc31c0e95f8bf5369a902afa0691a1a5fe5b39452b90dd39d52ee63fc31ebe8bc02f395d44d6530c76748f46134d13e94dab70ac68e688bf5999e02571b7ca1565e7d02054673b7323c279dcaa88f696051ddf3ce59dcc7a2f6788d0e4095d16b30c728a3d67b5618e59e0ba728b6d4b67804648d6519c54ef2d9c53a22e41465ef09b6d0eb3679d4ef1ca376a377b8746b0421438e341631044816efa4a2817f1a3acf04534a2b950f6ef7b14a5c35853e91a02ba7786b3979d8a640b211e9811f4f60587f7d0fa72ea468dc00a3f6d655d672179e96c87f3a6c76dcd9e2a26c452228c76282c768ff9356d204efab704b1adef97d08d4f1b6741af3db9ba0e9d))
(pk 0 0 0x0)))))))
(br 151
(pk 9 33 0x5bde936d9dab7410261b7caddef0b174be99d10f19b2e33a7627269048fa1f4f6ecd40effcd4ccf9a6e511ad02d3709eb1a5da68380f560580cd79d22773ab0f2b875730fb94f6a5df6a1cab2f2d16c6955956e1b0f734f47b4ebe46a729234de749b0f20812c5ecdac3d3676899502597178089f0cd6f34bb92234bcd61c49cd5dfc94cd6e6494d3d0d83b95268b87518a627841f3db08c56e922f04436754696a985ff89d9793a55cd05838ff2f02eec9d18a4ceaf195c333bd1aab0d91c79bcd6351ae1d177c94be1ffcf07d3793495df2998384e6255c693a61aca1f2048c3646d37abfee8235d0b4143d58f6ab0c71acc300b9d5a6d8be69ea467a2d8d02a3ec082987fac9124ea812691acd4156e8d1b23cf60746abebdecb86dca0da3d6e78629d126ed563a06d6846b43a2d9b4d9f6547)
(br 163
(br 134
(br 116
(pk 5 17 0x6fbde4223b111fcaad459f0bdccaecb218273705a76db41)
(br 156
(pk 7 23 0x26d048c21b6e5a7672ff2d23a35ca239a2a479790fef7e8fda5fb8f68e7dfbe3dfb6619c77bb8146a6b9566fda606935e6986fd39861eda685c759af4ed12fd65acfe48f3da9b19536bb79f23dfaf45bee05ca434dc026dcd35f2c4747952ce6bdeb49c882a7bdf19237028935493965acdae9b1bedbe54dc7d5)
(br 186
(pk 8 27 0xf9f7a4a6ca51a4dfea8b3689a4504f7a8c78bc7c83afd66c50a85e69e71c38267303a2f67d22bac7dbe84a2b468ab9d73091fd2adf7c85de389a308f1f2382cb5986e7acc9bf748f2e6134d8268c1d974de734ecbb54ab5c2e0add0b86ef959a0bd6164882e48a3493d28d0b5d5991df242f726e246cd765a44a4179b30cd77ac64a9af35ee38ffae55982e263d66443e44f7f790e7d3541799f9db)
(pk 9 33 0x173ff0fdccea46f5ac4f6a1af94ed9f17aea4c9b7b04d863667ecc0db3eb1d76e60983654a696198c4c37ad66239b28d59dc06c4d7464ae1f03e6deb7faceeb02636462fdb02f4b4d95cef0fa443b03605877ab2930d18039f2d17a25eb59cd8c4879de1f6f8362fdbf18469105f7c17f92129774a28ddb40ee5f261b8ff175591c1343ae72b79fedb49216f87d75f2d759adb965d66d840ff952b875759aa6c2c269243d563354556592e5b38ebc38c1dbc6b6a4d6657239083fb6211b7cb3f1a4da3c1bf1d1a43c4fb3e779a87c1b83b194885466a91f6d55bc7ef0b9cee8cd51a321f59a493db821cc5d9ffef1328a9d85d371b2bb3691df28690d235d06e471dd5486963bc1e728faad07dc7cbdcd3dcba1303d1acfa4dae93be9da6937fa4eecc40e1e7b8e9ee8e0ef737ebdc3a9137aaaeb7774d2e626d759a339484134704f7f91f6bde75e0dc35f3796bac5471c87be44d1a52d776772a68bb9))))
(br 118
(br 143
(pk 7 23 0x1b6b3ac40f4db3e88ed81e8b478e3eb8e3fbb7d63d2c8e4dc4bed3b3dd3626103ee3de046bc7bddd14298f23ea86926ecca6c31670f7d51eeda2566b14edec59c4d1659e2977e37bf2836a77336cffbace4f59eac5374495d66b2b5dc0a0a76b994504e3d171a52dae05a2c26b9dd9122d7346b8bb86d087b91343)
(pk 9 28 0x5d1e3a345bd7acd7336c7c47759453da3699de5acbbde534594f0f5db6deb2d00951329dd0442a8c64190fb5d674c2c4ecac791e9da34370f6cbdd8767785717fc2ce9ffc9187ff88e76ab493bcae8d5df98fba6bb3bcae7dc9a35971b3de478cd33d551edfeba3d296de9a37d987fa1cad52b91aec8f1edd30caa156f30d04b3ba2acca7169a555d3d2f19ca767b1303d6f1effc8dd5faca15fd52ec741bc4504d0f9459f2f98a67a9ab5277cdf37ee95cdf9a6f8f8c9efbb37f0f57d11a74e4b39da494dbe40a48ea1e390d8742cfcb4c13156b9d487bd2057e9a635252657444a69da316c5fb9ae5d4689bd6599ea09caf18776cdb5a49ae8f4c93b8b2993bdf4d19f702209b90da4d0fe4b9b94023990f48a220dde6d76f861a38b14e960b29775638e6d78f2694bdfdb26c68db9249f378c8dbe3e4d5a4dab1c94b1bbb47))
(br 114
(pk 8 26 0xfb78ebace3a3a5a880f1b53b1ec3ba3357ad3b39132ed059f5123b1794bb53f37c813399b7c91d05bf6609a6e6e03fcff45b459f06eb688d5d0e9b9776e1f7ca9b7e442372b74791ec48f01f45bc1028c3e390f8e933b72e7e60b8da53e52d4eca6def9a5992dc2fae03c17134ec1a5caf959b5d0c598987c99db926def3db0e59f48bfd63a7613468704f7d45aeb37cb6f2c4d8e6fb63deb5d659dfab3294cceadf2cee68d6db953765a10cb726a5749dfaa29897045ce9d41dbc626ffc4d8adf298dd1315cade0deb9ae9b1706c1fb9a3aac559dd18363ba44a2aad4d1a1f1036e9d91dceb910d218faa6b87fe442af74ba1547b95b)
(pk 9 30 0x43288f6a32b86d559cdb8f7db9a0bcedca23fd119b74ee872db49e5b6def3a9edfe8d533d65cbb463c36b9509448c019bbe296bacbc783c8f62a4deb0ea454847b6cbaeb06e3d7ba969ade0a31f97337611cdf93948e01b300366dff308fb9db6f921a4d8a6402ab2b822426f922827b41dbbbbdf73bd6577316232dd1a0ba112e3b8c4f65aab24cb7465741731e1f7bd764362806e616eb9ffb5de665be3e92349ec026a4329dd0051e7a5d570f4225aab5dcdcb990823a66525128e729daedbeb3618d7adc4d2b4d117adb6bb65d6cbb2968b49b5e71adf518d891721f49a8a491a2c029b196dbdebb5586d8787567540da040da30c73bd25ee7ba10bdd9763e10dd876348d5cfe4a3ef1cae863947dec5ff1f3ae7283d6683be11b9b71efff5d3989bbb970ab6cef5d36fdf341f0dc5976c3c3a77a1d45975ba6ad82fdcae6c50450efb61e0fa13a9bfe341357bcef2d59874a24edc969470f59a4a257347a1c866c360ea3a67ba224292237dee8876c9d4db2ea3542377f2d6277a1c8d45f63977def3d9d4ef1dc2ef19c95495cc021bf317744bb467b5dab13))))
(br 169
(br 156
(pk 8 25 0x2a8fd4cf68bdfaf95cd0d04dd3937f0918734e68122f30a69cf1e9153ec9a5375c19d7d394e301293b67a54c79f369f91fb9345de144a6943fbcb99811f93ccf158d3dbf6ca02e167bce33b8d1a8a749aba8f36dec5eb2ae618e73efa67a884f17939c772992dbdd6627634f1c5fb020273d1f845323981db3959aa8970d866090399d465ddccba2698ddf2e7faea4dcd74f6f96d66b9b0c5307235130c659edb4c70c752d35ef36cdf1f98646b9d38223f94bcceb799e26e783bdb19390f699463af21f143dcd36f3f0f24fdefdff)
(br 154
(pk 8 26 0x29a31348d04823e8f3c74f17a9e99c9ac470ebb5b4cfab29e4882dba672bb55b3c9caeba231c954999d0c70c4ba2757586d734ed975a690593f5c6be793eadca13c599eabaa5db999f6502593d24fc1afed247ca588d1eb6fda2c3188b0f57d6fa667aafde2e93c24db22ee701e7e1f848d60fdcc9b17c7ae84e9f4c04b46e7fe8922bb4d9647939178abadcaf1ada97d3fc249e8713dd409aba2575d935c8669233c687feda0bf54b117b60933b46989f74e56d5cfe44f729fff2abee2302ccfa2920d797315387c9e7243dda65ccce67c6906696df747)
(br 160
(pk 7 24 0x3fd168c46367fc6b14ae04e695ead97268f9263df34515efc2aa52fd3580f08bc73c746b6a2d7355d31193dd50ea737d5635bdf7627a3bf44c7ef1d6661a96aa270d9368d76b695d35563de2a2645d35506e09a6a19f6fd9bada2755e106c115523771b9d65cdfbe37c4c1e4f06d56f66ba38ef0591c034f9e2377d9739d1362a693a097fa1c5bcf0da9dd)
(br 180
(pk 0 0 0x0)
(br 199
(pk 0 0 0x0)
(br 198
(pk 7 24 0x308a25cf6ee366d702b378eb69df4c8916e0b2f3524ba149a8d76008ae79ae8bf91ed0c7b7222c7ce49d65d2574b67fe78fff40d6e47344ef9acbb3db6b6bc69b9adafcf65b3a359e496aa52b6931cc49d3bd16474d241444cdba8755e114d975d2d89f00bf66a394c2ce75748de35b40373)
(pk 9 32 0x18531c1daa898e625cbb119edfe3991c4bbf49e62605e3b15affdd371cd98473093ee427b165bed4dca4c0bc755aaad87c02444135bcb88d0ac39f343bf2e32f37fd250e4f23db3f526c5f531de3a2c0f0767b524ef439193c639976744d2b9ce5eea3c160f91ea29ed0e08b0f0c6dab30513e92722c78f36c2b752fa72871ed1a9f4436e6ff81cd63dfacdb0dc9caa0b5d5b01cd7e7b8d6047bf71258924e074592598bdfbe397bd8794505bfdbc3e93d98781c7b5bdf7d99c3db1e77d2dbc745bdddc6df598826b0cdbef7295b669f80b36f5fedef5b587a6937dce4b68e178fd97cf12fa088d66756d18e9d2342f1ff90cec3c6b4927bdc898b59a220b14e7b95f23f396ffe81f8d52dbec3def7b9cf025b6d89f03526496fd16c1fdb771839afc177189beef16c3fe3906458aaaf3945962e332c4fff923eb444671d2d74f79affceb6b316c73b9db627350ef1996111fe13e26df555d9b9728b9058fbbaf78f4945e11fb44838a0881eac09e17bb6c4f897445afc0f78d84536f3d1e4f3917a2d05191282f7adab37c9196ee62cf3c06bcf9a624d3f1337ae7558ebd160fcc08c4260e931e87233905d3d3)))))))
(br 158
(pk 0 0 0x0)
(br 183
(pk 7 27 0x67a12994d49d47d0cd188794f65329c510fbcbbcba95b8a2fbd1a19b9d049caeccf6b9bc3b3d9ca93aa269c5a2118d74d76c5414f00f5cd093da94bfd3df2c46b662c3893a28f0e35327a1c1165cea728d17f740e4cf7ffcce8c45b0d6466fa438d87b143597e276f9d7fcf73f33e993aa743b5c544cbb62c9)
(br 180
(pk 6 20 0x3d3ff0efa48773de33fe983b4b89f3ca2a45e35b5243a8f870f55cffc537dcbe46a0b46046ec0fa85ed6dbc66754cbd4ea21f545f275ba8d)
(br 189
(pk 7 30 0x11f4c11678bc67027dea94edd0b2ca2b62d8a93c4cde7529c916dc85f0e191efa261329b3da9379d6ec0c718dd17e4f7290886667b3783954a6cc4e9acf7c536e760a553de5eba720a1d4ed8a7a0f8e32eff4bb278c89f535d932ecaac39e6f6b94fdc6b148f8aaeb535d164f678b8bbc3bef9ff)
(br 146
(pk 7 37 0x3d82e599be4d54db0793c479e9f817a28745acc8797298583aef08fd6b3b0add7383730d2276bed595f69d9af32558f1f85cdb1e85cdba6f73a2cd87a868910c7b3730a3f5cc3668b0ca9e5cf79de1ea30e35d90c0edfe543a1037d1a6471e07189de8744a2d678a048524dd0a5995d45cdfe8a56ca6f78fa752789cde8b65c55aff8234287189d4efff13)
(br 118
(pk 7 27 0xf62091a991ef76d9ec7d662add9e86be53de1fb7116650c06d924665de24cf61ccbe2a1008079945adcef392789ba60f1cd1e25d1123aab73bd0e8b3942c50ca9b159705806e88dbc47d31f0f50cdb135ce892619df6a6930eae6a46b7b9bd8a7521839731ec9fccc549a9efa76f9ff15)
(br 178
(pk 5 18 0x2db4eb9981a66ab2a2f7d767f84f09d4b69e87bf635524e87508fdffc551)
(br 191
(pk 7 27 0x11e314ccc08536a6685674d3619ed948747eb36bbc969b00d51f4a744c29777c8d614c79e96e4e46e42fd232eb95b14dd81dbd8a536c2ef04e3e7b530ea09760b19c3a87536db9de464f2ac5ff13caea292b294ac53601230ea08ac98a60b3f6f37dd49d)
(pk 9 35 0x5545bc65361a890cb68dd331fb957305bb70b5de1209542caa0b1c8624bb902fbba270e816b9a2426984b844b9dde04edcef729bd85746504f7765d3af1f075e73db0a0ad8823a99981008973da3b8665327c727d52e7b2d825180f872a868bb672b30090cfc26b98a63e2e5b49a785f84bc924c1d097283b296a247edd3324cd81144cfbcdbb304fdca66b0f74f7ca70e05bbc328cc2ba0cd4919ef24c3b218ee911ad1664aaef517207ca4caec9d21f5c8659db6e561826109ee84cef235cd6c0b49b2c1f66d5ceb37ad6e89a61305ee6820bb97e90d3d08c2168714dcc4337309ac47ee2182294f10b7c3b008ab505b1f8f3d9de92badef529178e2fdfa277c837599671ac9da60b9089df20dd1627e0aaa1dbe935d90cd72e0fadf0f64e4913d2dee172ead94b65f291f169b5cdfa2df946b3da4e11f2e93e1c4f499302ca4ef43ae64fb342f91c602d1a4aea1d441db7d97c5ff1185dbe0b497c95d454eea612dc4f7bd3744ea6a067de85c893db46513591f0e24d3f7ffcbb144ca1826dadbc66fe299d67d4cf43d3a985c87a935153dd1cb545917657eae76d))))))))))))))
(br 159
(br 134
(br 145
(br 102
(pk 8 31 0x118c3fb061f9953c9c8d77bff4783aea30c2938e45ca2b47217f503539a454bd767b0c2b04b4e42e59cea8f21e079f9f620a1517938eb34d0fbd4ed7023f5d617baf1ec47fe7553050fdc861938abc905fe84d7f55d6516a0b805ea0ac13f1cf027fa1449a8f87e279bbf0a8445ff513967aad6703d1e06a6e35052af5dfbecb7941521a6dfa96f35d67b59a687ce56373729aa8ae686aacb672a98eb1c87a242b4b1a2edaeb3b46b3aa664d23ff7f370348427b10a9d5b66a1b7f99de37d8f2b59e944903a8a2468ae5efd71d606bd6a5bd4fb21f114d5ca3d9507e6ebac2aa2b42a2e1cc1e4bfa3ce69df5878fab372bde08b143a1b767057f5333a9caccc34921ee5189f68518d15287b5a7585496ad37498e7fc46d479b9e1)
(br 112
(pk 5 13 0x55291deb0b7994b175991a6854a29a6a47ae0259efc17225f735e476a1)
(br 158
(pk 5 12 0x35cdfa44ee43d710e0ac464fdc2059bed8f7661fb78dba61d2f)
(br 95
(pk 8 29 0x6ebbfee63c1103802f632a5b785708547c8f45dcb3ac5370a87f5de606f044390f446b252a0bdb1ae16c5171768a1ecc073bb44aeabc5350f8250464e4bf0fc164397e848cdb06cf206ddb62eb82c031e3ac2f4c15a2171f82d8497d604a990e5737aebde6bc099b8d9375df303c433259b529a316d884603bfcf1af58b5c12c511c2ca7eb4124c6def1ae16d4db1ff18024378c3e46a6093922ee1703c65044beb2f23c02079860dde659dbf72ac4db2ac2097bc1b9b9af048f6f2523daf1af21793589)
(pk 8 37 0x91d71860a9272ba5a74918b39ecb4372a07eda3cd15c0855b6df809af0e7eb11ef68794cc9e6dfe2926dfe79f821d791790afe8734a1e75c8c8792e11c70da468f471ca1923120ee479f91c8b8121b0b5de66bcdf80a248e32fb28929d2f5bd4b45414ae46f2de6b82c5c35e3deba76205cdd667e9b7e6890bbec6121e490b7ed304ac4bb127f8d90c35a8e788dc95ce9336c129a1125bc8e9f781a66e00d9eb907d62e71cd8a82433fdf962d7855aefb1939413cb784bb0b51740f1abd8746b47b3c0efd1959909f9e42f274b14b8f0de8903d349bc9bff5836861bdeba60f1ebeb826a52daf298b837ef118486bae0df9bd6092161050bf191e2475cb1f57db8137d333d1c86b3252f)))))
(br 125
(pk 9 28 0x270bf3f46e4e9d564b59f478e74fed35e4861ddc935f67a7d8086d9e4dd1e4e47acc49374d13c120a6e8f0089cbc5cf4d35bee05459f3b6be84f8a7dfacd5664cd0ec50d84e8ca765449b0566479f94f7c08a438ffde24b1d351b46d969c7336c7bd6b3a665a2649a9071403ea59bece42e6abacf2c3d705996891a93ac90d62e0453b9e096707b3b90d87aebe4969b64e59e6acd8ae5194eced67cd782fe433f3401a6f272b366d38e3ac79914eccbf59da6b8d81e0b47dcc30cf335663ac08a43350da66cf8c382b1cea271fbd68ff70b38fd1fea2f1ad64d56d3ab3e27a59283d4118647dd607274b5e468a4f4c79f32cd984eb2891e9e6961c93fb97589c5a6bd758faab1ad38cd4aea22d4d22d3d78c0241f30d84f12870eaa2163711b2fd714b9976ce68f207b6973237b34781f7c47ad591935056fbd6bad75e647fbb5d4bcf6f)
(br 155
(pk 9 34 0x5447945cba81acf27475ff0f83639790354d684f3306bde72f7d759867da0b2e961259457900aeb417b18a6a559e1b47927f58cbe5b21dcd7bd69996b9d3d8bf2b8f4c313a96ed1338f2d03565bfee23f3ca598b97656db33dc0291b99fea5996f09d04677bcd4dc7953136d8b1c549d043eeee016da1ded375d7b3cab7a5759af284eea6fd2c2a141f43c30dc0d1150399d3c75606e09aef96fa4968703a3709dd54d69f9e36fa6e843f06904873b2885bfe6a4e06b7ecc5aed1ee241d1ca9ad20473be3dd2d37dc2ab32bcd45147c07f71d6e90d88e54c1473560683bbe5b3308fa70486273207c4d668209ad4452106ebad74869165d91d52244c7826e486f5acee6598d789c6bdd689da998f6b59b5646be08cae723d96b3f584ec32ce96f707ef3341bb9b7efc09d68b69898f485638e5ec674387bfefd67c5a1321eff410b2cee96d62b504eac3e2d13902a61c69985168f48787c15759f7f90d120d3c75995c4ea5c2fdc8af6d4cdbc72b78eb661344ef8b435b96fcd2e9e5bfb994c8f53448de4e408d95ce5566a9a1f27c67086439950f95d0e1b702a24378d639dab2750f63cb315b68dec34882d732f)
(br 160
(pk 7 21 0x274124f7c1fa227c84512bae4e85c1f957dbe44ef27fcde0822ece1513e7926144cb36f289443f3738e68a27413f1ef2c5fb3ced4edbd73996a2bd600d98f214b3fe5df30c3e658f4bf13b3e4c35d888c7acf3c9af73bd7e333c4c2c312126f0e514ea0afb3789c8c543f8409f5ac24edffd1e5ae13b98361af3c116165becde2af59c8375595d758a3d89)
(br 115
(br 185
(pk 8 26 0x5cd9b47338e3d48837153b4435af00ddaf87131daf03dc90e8bbbb39ec9c6be377a8d7d9b36817735d71e47ae60247fac7923d0eab16a37f917753270f9ed75a96f579c111f96b9bd640babf32c2c8450da43ddb39bf9998659cb4ed52c0fbe0d9c87349eaebdaf11bc8e41e68b0e07b3e82431d6baf395d6fb59b61aecf1e39f30560a1c759da538ddfe52cf5742be67adecc33cd0475a1cf79616151cc78f8d7d987b71c861d704c365b7e04bb347809f8278f320d7b941278901b9451dd7435e54ed0b23dedeb277982b1fbe0a3261e780e46ff3b4b436863229b64152752d222db29a5e4794ecacc025d78e6619db9b44ba24b373bd67af3c8df7d73d7)
(pk 8 30 0x53df06f94cfdf415d6f71b051e8638c9c759c78bf2baad7447efbb8e1ce5b99be3e4cd18a7878d6f7a4d74af96610701b8c8bd9ebadeebb1e35f8c82079a1ef7dfe3b9453e80131d7134ba468dd9f4cea7b499ad0e3efd88f1a2bdbd67af7480f2bbe1f17e5737d188c9cf55a15e74f507118d7965b7b8c31c231b78d451e668c9f80179676fd989eb47978f37306ece98b42599d1f49d24daea0f83a9705b21cd27ba61b1aecaac7a9996a4c65d92a5ccb3e691529c787fafbe4102d9bee1a892c82c7a5f94d3526896bfa836ae449ca3774052fd263d3c8390416868971e47ed79045696b991e36479e80f017b8163f0da3ecc1e97ea5a6617f6647fdaf55cdef3b0efb1eb37bf349673519ca1b798f5aef71e6970e22698f4164e4780b07532744ae705cfc5))
(pk 8 25 0x3fcdfb5ea31e59cfb910b8172ab157847faf6bf1e85c87f6c10528d99245584d7bdc2eb34113e93868920ab5ded1aebcea8720bc923844c1577cc2d04d6773490d051acc2cdf8b51e2675827eb133139b9ae9ba1a518f13ec2844623f5eae2cef5805371d65e0982c75a0829e52617cdd87e46bbe7fdee753e6ea9b5e32d7db0c48b6a3186b556c53aa891a993a42938a5147d17bd61c6a6d07640bde3b9675b5777e4ce4c6fc028971c9d59bedae2f0e3076bab6a4d4def7adec3defd7428af57cf))))))
(br 146
(br 166
(br 120
(pk 6 21 0xdfa4ed8bd16431dd1e134d989a4c6c8fff73af18375632515728a387de29a099463c282635827ae18f14dfd09cb5f2a7205556d62fa0ed35afd4525fe2dc50703626ab87)
(pk 9 29 0x3da88967e8a4348ac41259c259ba4f7ee22a6bccc12e756724095aa2ab7f8526afd55625487937100494e62d49803450e0759145ece2cc8c6d67ed2df4a8f6931f48e6d7febc31c4bceefc51010ec4ca2424a074905237f8373f54e09d729c63b9d4d71db2aa4c65dc97c65911a5331373af1897517ff98a4c8ff5111f8d6fa92e744c072056d498c545b6f1d344bbfd2465ce80b148f79d9b89dc5279aa9ddc41e5936c8c35a8a8759076f5e369ae2325e55b5d269ba1c6b3f46383b73a233bb15c59f06e3980355122ac2a36ff13e535e9c4bb536d1c874886dbcae2ac7b5deef93b4aab2dee2172391e4ef5e51fa2912126db5ee7464f643599af9c170d7a30442e4e2516bd93a13955e74aa28d86bdbca6adc4f7d0317b1b1de8822325b26232d5137b52ad5c3b86f3ba3070ee49b688c864bf23c6381dc5ce9aff9554b5584ec8d61c3b948cc91c46bc9e3c5e0938d9471259affe0dcc56a58f17d8e69366d2523fe8594b0136d910130e4982b9d4cc04096ac51306c03546b4e35f18861b0c404e7564a8267321ded1a83cf7463518e207fc2ac3138367706e458aaa25d4ff6a3d6657198b))
(br 169
(br 126
(br 115
(pk 7 18 0x8b36ee744b5ce930ff58bc16a2f735e0fc0f271957bb5db71eb1df4d6ba254b35e3f03cc37ba2cef15ffef7939544ea582cdfdb1aff581d625781aff4a2dad79ee08a8e22d55be0ae2e5f7a3deb7fd935)
(br 121
(pk 7 24 0x371fef0543a9919ef9a51c5038c0c98363a12fbcef23310afac52e54b1d2e1e0989c5c154a270eb0cf5a244b556217628950d26675d62332e15af04e360718a8ebb89caf5a8ace4591662f589d62072fa7dc2778ea2d4171fd9)
(pk 9 31 0x21d9732e31a6757da0dcf7d2c2bf0590c6be9c136a4beac70b90c6b0981d35b0d4bd60afc934d881ba2cb81c3a35a7186b03f121deb473fc1fa30d636c3c4c4b4b315259622ad76fb5063fbc5cffadf58e8f757e9985cb3b5e88d54b4451ef59b67e1f89b5fd395c135386e4c137494b0bbf5eb321f8b3d2c2e51ff10c73444e90e8994a1c47fd1ac48c34a8f58944a93c5997098c3533406b5c19e50e954dc2ef59fb62937c95d4b9ec8e277147a6fb8946d8dcdc0f23d17752ca2b393703dafc0267183702e9ce92ac537cc32cf7384ed427cb895ca06b9a575ac54b8b37c4cb1f368551f126f9ac0119d22252709de8aa584f125b4941654cbafa44a46a78f3f01b1e73757ebaf04a4d24ef053552d9707f1eea65c4d624e303ce94d512ceb1c018b32faff684495271a1e3d977b3fecb8844a3c4c1a4ae274bef547ca51264e36754be8d6df52c4389be573aaa246b02cce0d81debd72a6d84d0c0f3e7dc47167bd91972745a25345c2709e8a91346d47063f12f)))
(br 118
(pk 7 27 0x197238f0765b381365be4365dbf7c91d4b0b967111238f09bd60961e572afc113d9394cf7ee0ec2ee04c98ebc46c4b344befa2365d1a453048dc38360defca4a291cdedb1284a1cfb7dc7ba63af298c702696cc481e175d91b0ba4d1ef189e2dce91e00c5855f2fb769afb6174981ea5aabdcf665c9c126bdeb0590cae36e98f5199)
(pk 9 35 0x1e2744916360526d14d7c945038bf23bce910905a6573bc8c871b771813e3ed94ded353dbb39166a1bb312d39ae8b0373749828495ea73d8c8a2b506e57234308c04d77e3de6b17d0ebf5bf1ac59ed399afc116f02535af14c5fa1cef598487543c549b895ca68cd42c0669874efb9c248fc636c150e6ab3376fd54def19e80cd155bedc5342217079bc5525dc6c559bc729bda077bdd9d4e433bcf63d056ba1de30de5c1d78dbd67b134d300a1c8dc5547a7b5ef058f0c4ab1d58e8f1861dfd1de0ea253df07546dae2f71186c1b1adfe43c98e83b3c74c0bef3ed156a23a711a990ffaff04436ef06c7e9a41b06d26c51d145a6b1def3c6f7d3808ef7bf9d8b1be72a4cd4f48dbde54c37fa8acca2358963d75e0689477ecb382512cbac74581b1d08c6e9def11b54491612b33f712c7dea872d54a172c7e431df6fd6ba243f1d59a3c253af4490c7f4e7ea9e8b8d918625b10eacbf5ee3673de864d246a23989d979a251f9ed771a668f5889c62467b1ef2e890fd62251d13a4ee29309dec7b1711e9a72e3626755a9ef5918e253dcd024f6f3bbf13)))
(br 171
(br 126
(pk 8 24 0x6f91f440f330977a2aa35899d524c9da92664210dd1551f8bf931605350eb14af1ad65f29d2489daeea51911246c87aadf37c361491430c9ac0e3d1ae265cf55a877ebc7e5c07096a243d1e1d035f6cb9868d29984e51d709e66134243f2963d369339100ad149ea814a8116a5509c6ea499ac8d645b5497e8a8f624fde21793b139a3a9bfee89294ec6b155105826f7537ca76fb05b5299922d0d229a94890e51baa0a72bbcb2a2578d6068691f48db607c7b5d1630e76539a43931d38fd63a4641b936bc8815af716f)
(pk 9 28 0x486f89a88e8262a531b8a5451485887e71ac4589877434ae23604f3a0c53b644347b783699a8fe8ebd544b9ed096a5d26d1890a1d8a4cd5eb6bcedf2674436fd711acde8c3f4a96705599de75136f9452979cde719bb5118d4a9bd269223a2f7a3dfa0883c1b1ad45ca7eb559a2cb3a4c1af5df3c407a904ee700833b88d829670081d26866fcb926093d0bf14554554dafd7b98adf4c16f33da3b83dd9ca31e4379c8c7a6436cc85d8a896bd30549a48f566fd594de694cef299de3591f2649a11b1443a36cbbb8c75ed7049de4b0e138eef1ddc6514940e46359c765cf493291acea6f58ee8a077151b8f9224d118e3bdeb04a446b459221cfd627288bbe48b461cc0f06e9db5c2e1637c7933010cfe70c4d600bdb4c7a641b24db260123430363356c835eba4d2564944c37d32ae5dae890ba6eb321ac84e68cbfcf12f))
(br 173
(br 207
(pk 8 29 0x1ec4cc9ea9b79779058d41e1ddd47b4310f06a4c9c63c8afcbaf271857e4607c7bcde74d3f07ecb80ace4703f934cea57234382cc8df84bcccfd2465ccbb834999d5351c4733ae0cbbbc8ca74352752c7ba6b7d4d5565caf1e8a163254c3c623207449ed66754db225f4166261d1154a955ae274e09c264e82aabd676acf7e2bd4e55878aa26088293ab36a0ebcc30d91a98179d449de76efd4f1615f912ab640a75068f20bcf935332f37fe723a5173bc811512071dc1b0503bde4e08955a865dcbc864cdaf298f2360895c164c3f9ab306d973515e9415669af67021999a3934ea4e90d6659e9dbc511811b46f26aa06b5c8791b989291c92c8cef1d)
(pk 9 25 0x3253fb4861329a1c810a3d0395c05fb46cdf9bffb668f26bc2eb3058d6074386c26276baaccc3c8da6bce0e85933bc3c8579d3648ea13fda8e24da1e64d567744bd6b33bd37fb40f1383b4cda93531cd50e3a8995cefa730f2aa664eb30586b35e316f2cdc72a83c86a5877233c6d789933d70762b9de6f9a65c363e8d6074d35f2bf35d1c379af7909d380b9989da8131b53918ebc6b238970e95cef03aad25975e7901a62f38bc0f21a691e4840988d607238d4311b2bbce3bcbd354e47998f2def1fbc138f5971b3c759c651e05a2fa175384bbda5721827130a07439abc60782253cd937b01161a442919de897c82d4b79cf6aa3a93954cd0e03b0597d3da1d26d534a259a45a4cb3be4f69985d978dc136a1e64e9c76799a4c6a3354336fab31d69c799a4cdec05dd6722de30ade13be75ce691ce480e8e67d6faaad74cd0d1))
(br 193
(pk 0 0 0x0)
(br 195
(pk 7 23 0x2bdfa4e90934b7e77d6281635a9b7ec3c12570729854afcc56bc1ae9b5064d7349ace9d4074044c6534773dbce6f478bd8a00a691664d522a58db1f48ee6f40bbc0eed9de413f3012c8ede1744476fc0f6d11f44aaf27b5e7178a2db46b4c672bd4daf7275331b0de0fc4098d7ae058f42ee21b6b0f09ea827bf37e0f178128ef3836f10128f3471e2e4a365def)
(br 158
(pk 5 18 0x3f46179ade755006c5b60d68c9a4df444e04c90d607a38a6ccae233d7bd3744a9d97)
(br 151
(pk 5 14 0x3a3b5fa57ec3dfa8c113c84d12cb86bc53549)
(br 115
(pk 7 24 0xa733b691c0e0b44c0944970c9e93a8d663583da6b3118ee0e0ed4bada5b3a372bdd40ace95c3ee882bca983b1adde1dded2962728829f6ef1d7812cc95d0e51c3cf661bc87192583bab29844a3ef1e5a87dd1052bcf68cb9d2590c98fef1ac796a6bc647a1c60ed6d4484b2e5362ae743a374cc9d293da08bde573bd54d46b1b)
(pk 9 25 0x8e4979c86497e89755c584913c3c8b1089b0c130e9fbceb324a4b554afc7aa4922b6d1243af6570fedab9c16aaa6f39d46c7947074a4bd1bde0278f52173d86c5e32eeb6a33a957c91c27420ec751b871a4d165c3e9021d46f878529bbccea9655ccc64675d4ab440fdd51b93b4e57e510b2893b2e03a4b0bcf4211f81d1e8913e0ec4b8f3ee3ddf95d0e32cb82de76bca252751b28fbc6b4a5128a911b0d33274ae24b00d1b1e822cb91c127e1c64e83b92295394fe319458248ecb871a1c1dd584bbbc07a61f91c0a54d78a5c9a744b2f75bdfae11e99a51fb5c7321e4327556358d148f6bbc8377990c5e1dc6b53848120f01fe704f6c42a2408b8f27a315ec6c40d99e67ea42a4edb4a28e8c0ce53a047a8d12b1d701eda5b51c0a55370440f79cf397aaa8b2e0ed4e4fd809bad58264aa23d0d95d66751fa979c815b459d1df89a6ab5))))))))))
(br 140
(br 126
(br 166
(pk 8 32 0x27151cf9b9d4dd353b458990c1b827967da7617589496acd29aa5c0e359d68973a277e899f7ae9b9e36bc04896f66d24d1645f3a018889b89dbe9f7f22689a1c8746888376589778febca7f6802ae04eab5f2e32cde9259d84579c89684d322f937adf5e349822a2491799c898fc2e293ad54863edca494837218eb498fd12f33785d6fa876bcb6a1d255643498fc2e48d55713acb25154dce5aaf90ba4c7f7594ce46247777192c8646cda578bdb288c43ed5908d63d8391ba38030e53fb4ae0a454f7ae26574609dbe8ae55a287e74cb14968d754aea6932a92ee74de157b10a744b1b85dc8d15962b2465dcf1653511c9f95c48d16f25f6aaca1d8a5fc78b9e2c8b88b5)
(br 161
(pk 4 10 0xebe3253bc7e6f1be693a8735ef3)
(br 198
(pk 6 20 0x4eadeb1ad4cce37da8b00b5c92def20bbd26230978dd220717e7ba23cdcc928a4da91ba4c2d0e1c8d642264af1d0e3623f9)
(br 174
(pk 8 25 0xb4a9d68f217b85d3b52d9f2b8c332c112a7a49a47d11d443bf6275087db4b829a7e2d230442f5cfb72827fa7da126e7c31a582c2ea453910dc3a9f8c512e52bb2d3b7d9aea42e3ad117b8aace6b82ab52d889d1af55a31f53316748c911fd81ba90ebc8e995c3ecd04d2ac46bd093a5f77c811aca47bf758a6661a2c8796767dae0d816d7919673a59706e1af6d164e3dfd9a88dde9216a5149383840956bd111ae72d9cfea9167bcfa42520ecd93095ec4a6fbd86df6475b5ce8c54ba741139d575119d24daf7d1893adf738d4b934902b6a668ceeeef499b6919a076f0a9eb1d7d8fc628b3a863254b822888f2ee0e4903ab8f7ebca7444c7134ccaea68b77749465104d576c6c4eca8df261606eeff3)
(pk 8 28 0x15e35fda1d7d91c7d4cc4a6211e5f44faac3a6f4afc1d188f36957e79febde1b3d956ae5309ef8a5dd7e4df7c94a2c0e4694cc75bcc27241b04eac98625379b5c3a313bd1675df6bf0c755c6e42175ba8956d30dbdedf1aa04ab267b0b5ab785c6f071a877e46ff3493be887acdfeea2bad05f63642077ca2e2412e235ac50974a0dde6671a2c8f98e3ac46169b90d329efb6d970763b9af7bd27ebcc3d4c8e311fbdcdeaafb9a1fa55b793a6056b368740e7ba66756d0e32058a932986de675397703857f5ce9ef7ca724773be1c35e98f34bf)))))
(br 154
(pk 8 36 0x1b6ab211f411498bf3d9af0bbde3d05be9247a30d7854a9d5224e95648c42b568b20fcdce4313bd7886eced7b36ed9e31a293f77466da63a22a775970358177468deacb56d0e3204f623924b91ea21d9779d1463d57de2fc99a495e4335e53aa6f73aa5cea08973a35d3dfb973478b83a49a326e4a623828b00a8b1555de495709ddb871276e68a7766e2991b808bf7af35e77bdf1e829adfb27ba6849343ac1a639a277a458ab246f5e2fd372b82287495df3)
(br 114
(pk 8 24 0x13db139b6136bc93879ae0d35186b446f45e6751387522265a0ddf6eb95e5721fda4cfb174ec1379b7df28f0da9de110cf66a59d269da488f0862a47e6dbcc1bc13cfed34535c5ca588d864e3f3bd6542ce4ee53d2fb36fcdbf54611d49a9aad8945e653df59bf5eb67c86291723dcc468dc153f58e43c75a37aa472191e4e2fdbc0dc60f541bbed3aad1d78a2569bce749025378cae9d5cd332ab5222ef16fca0a5)
(br 158
(pk 8 26 0x49987838fb264ea2290f67c5f8f72277b7c75e415b3b924c1de669382f3aad59045c934304402077ad9cc43e7c84ca4ce309b4867eb358aa9977379c7d726042a2e019236e0aab0e5d64910cf2545e6010f8eb3dac5ba3de26d7ebab4b3370c455f65ce4cb2b4b327197565a7e6152092e8fcdb0f45cb77d1f0229d593081c62a2b4fd0f9cdafc0ec04baa20893e490767da08eefd4edee08b0f03aad4663e28c2b5de169f944afbc931d1afe4cd7f2279a890f2694ccfa3af7c8e7dfbe261fae85f2e7ba5a66f)
(br 102
(pk 9 33 0x4448f9235ee44e21591f59a7659f911bdff4a32651236a35e0e4dcb34d565233ac50e60533296a62fc1143a66b129559574509249c0dd90fa1c4e93f71850bdfdf442b27d13be6175d62102645370441c59317777be85cc0ac575a2233ad0f3c7b6d849a5ae59d4c3e84ed2d4cd629d8624ef30b8fae4f71d69358ae69bfc80e434dc87c246a206fefd8039adc83983a6e1c69330287fd3f405626bfa21714406c84933bc687009af5ce175d607b2912cd113f9c07048f952ccd772ab971699c6bac3e460fa0e3dd309d1912fbbadc80d00d8f2aaa33a4c75e6ddd627438d9e76dd994c5c71dabdcf1807cc0123ece6e1390cfb44ebb2e0159bdc2ec54dd0fefa037e47249018b1aacc24fcb9b9049868dc7d33ae05110353716c88d6430da9d95257f161acb533f395509e7273ce0fa0ee53b0c4d68dcce82533214df09348044afd686e1c9baad987ea3fa03bed6609217e89cce99c517246d4aa338d79ad0efb59d598478de9439a90c7e9d8faa286b2c0d00952e7371cc58b7ce35515cd374356606a2484878cf54523f4b3eca2ac704b58a2cce8fa35adaa63f5d63b8b6881d57645335fba5)
(pk 8 29 0xfa6e4454de30fdce6bc49f259bcfd1692075b6744447e766d2ad6cef74487e86a81f17e77db9e99a2b92a83f4ca6a5e7fb2e75306fc66bd17707a68a4876b69da9dac5f6a2d121f8cd2b7d290e4674456373a2516fb4d153b2a63487ce6073b7450e39dceab0da2df6a24d17c6151cf9d6267194a45668b448e6869a2a234b15f956e6172abda52cf3e5aa8086f725a27c5f91773d95d0e37a93da3ab5e438dae69d85e4c1510d572013da78ce62cdb8c0e3e8ebc3e1d7b9a63947d9ca6f3bdd57147b86c1ba96b1d8a87c691cd4de722eefb01bb91bcbf79f6c9c12e98e935cc8d16f3b9d17e91728609f5d73996df97))))))
(br 133
(br 126
(br 155
(pk 9 40 0x1e9131c8eb671898e6f1aca6e8943aebc64e8a5711e570709d50091e83220ab9552da59bf038e44dcd2157a5371cc645b4b1dd220101ea8f2eea566da45916e46d0563d0436bd6f66fccf945b5d7abf00227620e7ca4348b9a5121a4e509f027ac0ea5d8e5343c2fc8b4441a512baf417ac6523e358e579d9ca9db2d05864795cce0eb01c8c116bc15ca6e01192db0e572446c734cdf634b504c72d62ca5dbeab0dbc7458d7d5533537e1fdef5938099d5620ed6d2906ea6badb1883a25c8a519a8c95deb2be8d82a66cfacfd94d6224b7d93a13c6a65726e02cf9166714db0aae71317e9d8269d855d232bbd73472e5a24024c4a8bf1cd5934899ff75340245f02f5827b63956b7e1cae72d519e37054b10721ecf86cd7948c369869b90ce917e165ce0dca58aefbd6b1204b9cfa675c09abed67e4130daf944a695ce53b19cb317730ab334db67b4395de3223129109daf00bd6fb32e094b9bf4d64abba671804f1ab90ea6b4163ca64132012be284ef78394d548d4b2b81c5f9d21b42d35736f)
(pk 9 30 0x641663b7ef9676f04b6b8aff9349eeb4f64bb8ef0d93a9706d5cff3943599317205fb0efc5070bfba734814bf2d3aa975b4541b7292138384e268c671968b0da486d702618cecfefaebed4ba3729765737109cec7fefacb0f66d1d06f4ecc40e4d2c3c7bc51be377adafbe3e9866f89bec670eccc7f89a1013db5bf7c6766d0da9d8d6bafb52e6fa33d875332c899081c5fc381537a6e82a5df6aeff098d81d0e091beec491e5b46cae9309d0d88db31415ce6836fc89bae271af353372aa556f5595e17e0ad7551ce98938cb0f09717f4de38f444d59a55ab9feef19df2412daef2be28544f277c4120ab826e77c6b04b52efb1b37c561c9349bb970721b4e9812713403f7741d5a33868a8e3c23134dd2662398924c87d788ee66bab9b754168b1341c6d0af46de449be1c9bb5ffd1ba917304573805f2022622613ebefa6e0b04b3d8245b754de3bed4bb5))
(br 114
(pk 8 27 0x93952e7b7e91822ba2cd2a3ce5042a0ea5cf61fb1167048f41cb43ae643c2b6259c5d4bfa58b0eda1f643d654f2eda0a1e9ba9be2a0824a7738d859edd3628240f59056994c3e5fdd0afaf1c992cd86de378c8df775c2cac4720e01d6854a5b61cf600ff80f4dbe55ae99ae91804aac415f2df4cd653759a1d4daf4b21e27c0d2ce4226920d84c0efd2193108b9d34a01ee89967ae2532a4056ef2babf52d663ce96fbd66a3384c3a42d7aa6f976c87c26fdf371)
(pk 9 33 0xc44a0db93590dc56d4cc4a7d62897f52692530703cb313a10a97e26390292e4aa6b5bea1a39a1d66e2c5008c51973f38054a970c733a4d299ada3e8288f58e62230441d334ed28a648a6cdc5ee3c6360903475acd7365a6e43c17f43b90c36fdab022ab6a13d31182a4b14370e0386d0e60556dfa961ad2a1498a40ffe254889e2421804ad91309fe4ae2d534cc2bfe2fcce8fa93493d003b7ae6d700934bf56618e426054ac91a4bfcee3e129ca26d74ec67009513e99a1d26f9294dd2555fa09d9e5c2a139f7e6263171555cdee6f38fc85cdbe0cec52dffd026e87c35826b43595cdeaa779c954a1971335acdc5ae6bfc8b41ef732ffa5308826f77ec9ff8359ca94ec11460507e9a4cae41df44bf5766e3beccd458e4a67b7d8d677bde53cbc7b6c4e55dd7e8e75c4a8401466dd51ea4a4cae5d9ba1c8709094250eab4dd2411b229f39979a3fd2fc99)))
(br 113
(pk 0 0 0x0)
(br 145
(br 158
(pk 9 28 0x46017a9c81a186f5f37bf5d75c0ac44d9f553794ce46b2ce3cc1e177ab9d496fc111ec148605f787772073f130d61feba71839fddd01d5627d9f1ac025a9baea537ede10c1feb28d51cc4953d785dbf3208ce644a85cf43e5a7ef50ea223d034627a5759f3edfb255887fcaaa156f36ee70082289cb9974726eb179cde92baaacfb5d8acb8f6cc10fec262a7681e937ac0eb382414adf9e754642f730747264b5ea1f598043d4a6f0f6e8ba02260ba4e5cbc27039dea20ac3c62b9d1b894ab3e03b7813edb962d54481e1efeee601ce5193aa22e09c4d736b85d68564c5a4e8c648135cd4462e52d379ad2fa5cd55282dd0225a73ea017ed22b9ebac54b490081ee5449ae4e4a8ef2054fc2ea58995d111d6e558827371967c4e6bfac7997d03d8791c93e6b3fd)
(br 143
(pk 9 29 0x219548fff7207886722997e68ae486fb40d131e91d24c50dc1399c791e0f39d728eb4395c1bcddebc3d09d9946371671e0dc8e6ae691d6f5e07a6ee50b02d6724ee629dccb3bfc5ee80de3fce5ce2c7f99d4cdb52ce923d1a2cc351452d4527299ed12d7ecba2cc318e0f4cee8a5d0dca3e32e7c081bb6eeb04d0c1259cae5cc5cbcb10bc7eff03cf1dcecfa1a78f5c9c60da6913499c1bc7837732cfbf23cf60a3a11f4c26272f352ce570504c10225317e7277ada4378e89bfab2acd6c51ebe9a307ba3fe17a3f38e526ba7b048d682605e32694dc9d0ea99e94c5c79c9d23243d571e7470e642f13b9d77bd0efb4ef197fada1767cff9303d12570cdd013fbd70db1e39f506e09cdcd749b7f62099c8632639f5230dabae2c077f9af441ba6ee567d62513919d9f03efc3a7beadea93194395e44d70698dc6ba668d1292f7a3735ccae9e3058f11b912b5ded75d33fc4e8b2565cc309e285f8d149c2ccf887af7379)
(br 155
(br 126
(pk 8 23 0x30dbf131ac6795669069449506b13439384e670ad2e15912b854af37015cbc75d6872322e995cb63c11fc0b94dd744cbca584793d172870d8d7ad2309ffc0e06b78559b5eb65c6a26570ac8e28de2706e4330d372b8c82b14626ab152fec270b2228e539899cb625723701cac78bc8f0b23d0f757e6da243d225cc799d7d8291f8a2d1b35008bf2726e8f11e4efb8900a371884ec72262ea8fb4ce3135558e5723bd689b98af62bc62f417ac55c5d33de4efb2881e3c1655b985416d4ba379f)
(pk 8 27 0x86553d3fce5b9a660a5cddacf86d2ba24059c86c7d71cafbad0e474351ba67ca5d79f13c7b2e5cecc132bd0fb64786e43ba01c540e675333ac78d6f5e2fd66b9dd3b84f565cc4eb3a5969456f095fae7e31cdb6c500863c7a379d160ff57c789bbb84f542b73973b55cd16510380854d4638af8684f6655cdcde87df856082ab9235163c4089bc618e3bceea6092b9787356a25a53ff1e95c153f1ac1f899da676aae6178845139546ecbc7861efd0c8f1fdd61fb50bf3e448a81c7e07b7ecbacdebc5f9a986a5ae6df74db82f6151eb7e3a598913f55a3c6752c4c8cae0a0dc4e1dfd22c12f1dafc66d11efc16b9bc746e358769bfd6d8223c6b272f1ca1857142fc5edbcb99))
(br 178
(pk 7 26 0x7d89c54670bbf51bada1c66a6047e799190c75e910905dc83f7ec78fa987182631c18f6d23c2d620889c2f448f6048e79ba08119fed6774f1bc90c79c3c2b04fb1fa0b92ce2cba1123bce0e0c5ebde5d41f82c7cf2c3c09c9a57ef7b0f3d9e5f71e4779e491e6047ec3c1bbce6ab348a4e288d5c795118862de33bf48f4730f6a093dd598ab4a2f1c38efff)
(pk 9 29 0x104fde337b7efb01d7582d738fcf71e7744bc73545b2e35e3dea1fbd8985424728b170c74dc5f74ba020a9ca2ed7e6a39822168b189464bec8f0111e7723dbc9103bd847a44fd26d2660e8b19c5785bc70b9de98a71f121fc91782377fc131541059bee64794e4bcc128e04c1b81e09c5bcc4ee537fd00ef6cb84e5f0e008e9feef077d27490d8faf518a2dc8bd4c31dfa0104b14153021b1e3fb3545ae65bfac5491889a6880fea18f74fbff61e7dd30b8985fc10e85e8e393d24467353bc0f008d141b3d74c1149d7219aa0938bc27e69729045d16b982735aea99ae39b963c0733874df8b916204d62a33a1775d61d04b0f53fd130028893a38a71e5ce47140135eb9a2db613aaf2099c73dbf45a09d1491b06fd786be3dfa7b078970c7049f8724e874f687f190eaaf25a922391e4e0a98d117831a225c7d2fdfe1d1e66620b93f7ed31248b27550d602f2bb8a6409e3c3d534132912f0485c7eb9b17ce8c8f1e9d436f518a4c16a2925a7afc51957)))))
(br 160
(pk 5 19 0xf76fc0f5cef1d4b8227786c8c9d3a95c142ecb8f5be82f5)
(br 143
(br 155
(pk 8 30 0xc5f3ae6cb87d0e093bcae1d345aaff3d91f33057ea6eb2a62fcfb45bdc4e09eebd27b9adfa260773f754cc36892b8d7dd7f9ec677928975c9f65eb1bac04ecae6722fdfb0cb2bad96ff4ccef79c3e3395d73823a8341ace4ae6748c153345b96aa74026b9f95e42bf02cccef550bcefa7bf0fdd15c0b2d657379d9f7eef9bf3c9d4866fcbf5cd05759041acb5d591acdfd8990aef7a45f69ec44d1ba1f0141128a7b1f436874aef2e5577e4e9de37f4cc9be671ac5e76bed62fd8dc8f0b)
(pk 9 31 0x13723c68bdf8df7227d3745a1d96262fca2aef5e49c6ef249990f8368dfd47a8dbfc8c623d0fccc4ccc9d4b387e3218d3a228c789cbc930dd59bf3383609b99219618e463f613bbca2204130978de8b929cccd73dff28d9966722e6fa4c1bf1ab83c7bf3c6ff32e6894fd4a2f609d885fb90dd10c5dccebd49a4b6753690233a6662b30b9deab1d1ffae4345902932b9ac49bfc7d2a6d0ba2dbef27b2b9de35a660e29fabfe1c7b1fcb841dfc6e2fcea3d44ac526b21fab9168dea1304fc78ab985f548dd24dfb1566272e755248d27b7dd17add36c3458fbbe72e60ebc8f223a677bde1f048f236df21ae4866fdb513ae2899f39eb4b28bce33a961703d377b87d568b6f938f5ef21705e96515b49c0eab3d77cbd1c86893797be2c123d5310fff048e09834471e62cee913ff2c79b110dcbbd9864965d1bfd944742898bc87cae18efbf43193275fee48dd743bef95c137b7af1b0f3af7328d91efce45d50a04f5dfa3206bd573590b))
(br 125
(pk 7 17 0x1dee45e0b3332cc5aff7c123bac85e3cdcc1477b9599336bf1dfd7946ccd12429739b8a49e2266f58ddca757334bd7824e415c44e367aa9bc97ee52056d1395d347751588f72537049910537d7acc021b49462699fb9bc91dd)
(pk 9 31 0x4624dc54d049c460897a9762a6e574382ae71b5cc0efd46e06e8d917e3f48dcae3a3178f264ea66868d9ee8788dfde99ebef9af04e0a72a5de38da37ff0e5163724df83413bac0044e2caf59ca65fae836bb641f87f662d9f488a9875499fd94417dff5717af7929a2dfa0d8c5e6c472275881ebaf34504ee825c47b129a191c8bcef9a17d1702870d82c2fc5e8cabca51b326d92882c288d6436a699a4c7e0deddd0e69c59357714ff513de932372bb0fc536e68bf1e8c5a2ef5587ef645b902a893815afdf175facee6fb94e47755fa8ffa2aa57559de5173f6534d073ed045e358c6c9ef289eaadea61bfc0e359de7b412f5ed7e3bc39f627ba0fca2d10771ade5ddd400bae29be9d03acaab5ca65fa668c03e6812e0a1c7af75989276233f33a999ed12875588e89451dcb9fdebac8364d7fb09e4c6de49da451241b25db3391cb0479b33491070cdb41469aadea2fc368783672659f1b9b781acf616016facbbbc702f6c730fe25afd16de134904c7e9a89bab2592f4dc3afd1f))))))))))
(br 171
(br 145
(br 143
(br 154
(pk 9 25 0x53178221d45b3c2f024a5c9dd96d737ac2c048fb0f0749eb6532f219764f04937493ab3c867bca0ccc3bde61af5ef393aa5aab5c333da326c8cf40ec99d25bcb84bbddb0f4356d7bc62a621b764ee42e7278bd4b827b47d31ea359e535b39552fc30e496d22b98c5e3ae93d16ab532ade714c20b01e4ebadf83ae67b64c5dcc4f65cde54b02dbd8d79c2fdc866534603a913033302c9dca4bb9cbde79a64ddcc3e97ea6d4afd16a58259450ce374a2cfb6cbd5279e97da2db0d6523cfcf24347e1630f5c2fb98b38671622d6e090c5b2a8cc9e41a67933e2f09ae7dd57b0b67b371382ce1609b9daefb13be8a5ce1b8168606e0f17a2ce4912993933fb434ed1abf792add7361860d2fbaa8b36cfdbf36d3caadb2f2a8cc5b791bd7972dcc3f0b21a0dcb39ca4dbd65c827e2d8591e8b72eeafa078676526e8b47a0a6c7fae9c65513acafb1fb5d174b0777b13ef790c9e41b723f2e6def4ba7a6f5e42f4db90bfce3cdcd1639bb1efa5dde75d1)
(br 155
(pk 8 29 0x99e79ecf3b9411446d3cdbbb1da163ddd458e54eb53ce149983a7d9b33d1ee8a6191f6504c9baca16ba3a5f61b43ab34490d654f3933e34aa7a5999c4ed2f089d6fcf60b790fc6613b1e1d29bd9868b3c867317716c7a7905a2d377330bce9b0cc2641b9ef40b99a2c860759825974249eaacf0d9f56e3023af3a1c3e8f9a87d0a0fba2b0b94c2aa0a79459edc83ee57b4aa1f5ccc4272dfbc1b515b4671b911137bddb178f48fdfb154b4128ad8fa17bca2cfbb32661d74d0e4e3de26863bcf213c7acce43687338d4e5bb733de99a9bc719c9771f54b04b03db40dd15db140e606ac5b199bf5989c11629e47a724bb86d0ef68a2858e3)
(pk 8 30 0xe64ca2a9a8bd966a2a7330eb150e2674d76c08e79d145edde4ce6c5db98d236371cdd13d6c1d29613e52ce8b61554691ebad147581a9bd33085937e506e089125e72f8e8220e1178fa1759cc2727791a3504248955224bc8f39899ca99dda2cbbf3a6f6c875307629bdaec7b135bc7a0a2de7df8c33305e4c814146ba28f627e145bce9b47ad8a71f973edbdb98fb3c14c21677284f0e7a2c14f586e12f8a61a6089446caaf6463e9547c27e153ba720a7ca75bd627bf118b84fc3044f5ddccfbcbb504e271ed90cbc7374c30e96ccfc2b9976f685f0e8243a8ae6f2514684f55848d5b052ec390ef2468e96555076bae61617adc8dcfc5233d)))
(br 155
(br 95
(br 186
(pk 8 23 0x1781df61d7ac64876faadf83863a66ab3796c55f687c64e3a445e721d8b33c291626153f07f22f65509b6d56fb6f4c306e9e0584cfb5b17cd99e2f3d84c5416a6693ee6d166f8f33cf27b5d4681b0b01e8c7955fc7836338d57fbd1e4176382816b60711e773d8747cef01dc81d9b17899eb234bd74b673126d804c9bd7ac8fdb23d558af583d6552c3af7e5b23cbcdb326fc04269e3b475cf354381399bd9fb45)
(pk 9 25 0x461fada3282778496c09a20a7503a370eee51a1d0d83457331c8d760aba9b9e6aea8af4c72d90d04fd660fb45561f3bcab578367a736d4596d1e96fd6468eef38bc4f6caaa30e02a1ea82f3db6bd63f12e3c8da2c26734d9ca0f9f4ea1d5cdd8df91be871b92055e0880472f61dbb71a27a0ad814740af23ca3119cc792da7d3d1e49eb7237d17854261c1de7ddb438d899bbc0eb5ed07b9e0484eec794f1e46c1b8dc3e438504c1379722d8f486722d89fd8e5561b51439ec9e5e393bc3e67de2dcf432ba0f07625c261bc52340ed546e72a219b1d1a2da6eed4091f4b28a1c36345b1c77c68d1486ed2899c511b360066c745e26350d81c156391eb62dd2d74e6ac9b8aaac261ddb0022adeb323cbc37e7991f84caa99a69077ce4ce6d4b088c7b7d8e190ead93a15e7776db4b68c33a866aca3332d06c7414e6aa09377690deb790b))
(br 71
(pk 8 28 0x1e41d0f21dab999daf785f47579d6e9b0cd221361e2fd33409855676875a6f121cee682f1f945cdda3941ce53a46439a22f29bb2e5f968f3e3d50fa32ab30df607a266c57c79f62fd0d2acede579d044c1df1b541457d5b14516da4eb0f18b9c7768d1f57309a24a280e127b65caaf272ad0f20f1b8f436029f6ac64c361e3a542fc1d2b6558e43ca6c2578c4b53667b14a9450cd63902bb1793a8c150b00e8f3ce4aa9e0384ee81a432e9e80f2272bd80b073a4bf0ccc2b63223f39f87a06a343a2f4dae6c2abb32ad2c2063dbd72abea1adb58e0b2967e075ca3d67837f5a2407c261b6a6d6395e6f584f2ea4493e963d68fece5617d95e2a43ce380d50bc8fcfb36f)
(pk 9 36 0x4ca2a34b6a6643c59450cd1bbd4dbed6686ac71747d3dbc7237d21143b0451a0b438af4dce5a27b2e6aa3944c9ff6bacb83700e1445128d5cc1699cab994598e30d51b42fe1ca9b6dfaeb17e04f0cdde73dd8e1f54eace517f0d21c8100bb4c20d0703ad56544c9a40d79c162f5cc9c6e911e3f0728f28fb8a1f429d58042fa3fa25b3a57e5a31396660690f15e81b68aa0b0709cd855517abf534d9dadfb0c7bc9e13a2c56d90f2ac7bc73dbbd19e792a39de8c8bd1955bfb37a4de9ef17e460764ddcd8a409477a9b9361606e514090c08a6bdbf4de3c2bf5b42633e6dd2516196bc967452a47f348650f26c34854fcb6c35e958e1d0356c05f403d14d83484d115e923536a57e5b3b096d5a8b3a40d0e8663f2b4b2745991ac7034b5e94354b0eada408b794c3750abe50e47e00fd8f20f01f9e889031e43d976d95e7517f54ab63856240d21c0bab7683487ee923e6cab17c130cab4b6f4e54ddccab66f4875bc0db0be53c87ee95cd363c95073a90f0cf03a31fd35b4fa1f5563698615de9bd206cc43cb56de90ccb31c78796765)))
(br 107
(br 185
(pk 9 28 0x5b40fa370ecb57e30b546e0762858c4dba627c7a4bec1165c365d85d5e97704e9ebb2bcc8bb0d85d374584d67f50ee7a191395e3e2bc1c653c5dacf7390df6b30b38fa37131e937fa89eb4ef1ec4bb93b509c6d9702cf4bb0884ea5f3493348c29e87d713c2ea58b645975ce1346e8b0190b0daefc747862ee977492042659c8a66515efa4ef53b5f61663e770c70b2e059e83864b1e3f5ee8b612d5fe16fc7d759bd3cdb13990250c6ff5005e6cda077ae9a2c27ace075a13c7b5c5379a7898977cb9de1b0269e0b0ba968b6a3d82077469479bd853304d317ef3adc3312e6a0c7bb0d8f51859d16a65143bb7bce436fc61098fc78f4d4273219c3cb52ee09b0f46d711d572012e9d97749b4f6c3c31def65cb3824b61384e2776870d94e08b739328c13f504f76d4f79ebcc6130951f2d01ef3f535d563c27323923c375d8c8975cec5baf590cd56609b6d6c8f6f0da7f92c1b187ebd346e0782d972bc7a729d23ced5d6172da0803caf379d167d8982785ebbd)
(pk 9 30 0x1124e6a98ef39c9022fc1167b5fd3492da14361381e6a46979e1d8b26fb0cc9d08df64eb9efa57e1e27aed4bacce48167a4d8a04b0f460a1b998ee99bcecbbb8cf6a2d73a1c2609397db5cd4e961e08d3598664086c7a32c5058dc1b490f477350546872ceea21c77add24242f6d1d784e439860adc4fdb5f689ef61389d32da1d83e921746e998c4f643d72dab42de5f5204ea1253cea7703e336d09bb0ce283e863d36bf1dc627da8162b5d4b9ed76f5467a9d46c66d839719fb6b6b144e05822272ddd9e8110a3a1c9e7219bc127561390b62a96059c89923677600d33c97ae792c8127025ad5d65cba4cc1f5c97e090092ee72b79dde38259d21f475e71ce123ecc4f7b2da3314cee1d0bb95977be1c39930cd669983b792d7427761df69ad077bb0ad377877463e0a39678bf62a96275d2ddef87233d07))
(br 116
(pk 1 0 0x17)
(br 203
(pk 7 27 0x7cbc1f5796e0f23e982bd65d9959a2c329e4ef56f09dd822c2e748165c4b824c36e3d302753da1b3bc153343a34c50721c64110483b3bc156977ea13824e8ac22a3bb2e5307191f09c0ba6e3e8d3a808a8c82f0486c25a0a0b8d84ef29e0cebb1f13d71b74464f2cf1e84cf69d46729ebef4d731)
(br 215
(pk 7 24 0x8dcaf2d0b8e47703cc8656a1c32721613b55cd167d8a9a9ed874ca65a329e67ada2628a95f8b96e7a0ffa8b985c7c64d7cfde89995e4f767dc90c8df9e57e1a235cd555ea178faec172a3d2bc9ff6b6864cf5d9447dbde74d9ae1b84cd5e62a176f49c171982831e49d5020f49c813af0ee4085ccec5)
(br 227
(pk 7 30 0x3c957550e51b6a4dd9de722a4eaacb47d3a297664861ee78736a7957d272a8442fae5db3ded1af76878724ecf3387be89a85f5cab31c0bcf0b40e0b09acdea17d7558c709ded19d3c43c7b8a55463103dca93)
(br 170
(pk 6 20 0x1759e61136b9ed204f2ee8b411e9528e7aacaf1bccb7a0fa349999b705f47ce1b102264e6dfa85c8dc5)
(br 239
(pk 7 25 0x5d278bda2a6c12c7cb51a43e7bd67945aac3e9e1b7ad12ab6d9e59e278446be1cdf9e5a90eaf19f0e7a738dea36c7d8481278381f6d93f3b44fb0450a88cd7c7bde4f4690cb4f2cf338de99f1217a7866075cf451633a96b3b79d42e13)
(pk 9 29 0x224ab1e3ecf0c71446d42743c14640b3daf50f84487233af3143ee694f09db607b6eb800dd3cae6c2cf558871f46b0817438ffdadc044ce783e27614f05d0e4e90ff5a23ee885dd3af4c073e82ea28ebd7380fcd279c698127426749df45f8c5241f33e881463a4fd8650e8c33d76f4f5ab07c4e0b03b3dbd4084f6d2ce55264383bd304adc111f0796d844c85e7a0c7891e5abd4e487ba1a2938f88caa3e59d4b07a249b4f3046dc79de7b05559c90d05ef3c9d78d15479d10e6be890c7a479901f9d204a2ce37ac2c0581d4b21acc5e1b7ac9cd4f29ede0649c15ba8259cf6c2171973a433c9afd83e91757e6a13d50cc9c6c29ef524dac30adb47a0c9381c626b9faea5a4c6d0548d29a1c5e778293e3d56def59da4ec2435ccd77901e8c622dfb09f14af0999c39d277239b154c14f27bf3d1a0685e7967b6d73fda4573615595e2a926fb3df5618e8906e6ab302c7c4ff34593bd4461f076f23cc5b617a25589d8613a1d16045734a3e9613e5))))))))))
(br 143
(br 155
(br 133
(pk 8 25 0x460594537fb9b3c83765deb4ec4db7e71c79cb52fec8d3b06e1d03752c9f8f1063d972696fd0e0dd36bacfa626e17db3b2e26cb076c55321e8d2367607b7d4b3b43ae5069737d99c9b89f73de827b629a784d759f662191a83652e7f5b6c0d6fc0b9bb3c9e07a44f2cb99076ad994341576cf0d9024e871a76db52c271604f3c89bb47adc1574645f4c5a982ea883b627cdb068f3376780df3a25165b96efb828913e8b035eb2367ad917660f73ea945bf279e416c5534dc4cfc4689ae8d7c4132d8869b9f8ce6587c666c1b872268f8b32cb78a395369d5f48c09db4b4450d6cbe209a6ee63b57345d94db52e7605d36f597fd)
(pk 9 26 0x19d9e6d8bd9eb75d1ce660b01bea1e87266037da2f493a8dc5e07ab57ef782cafa99d11ca8a4e2751833a741646ea2a1f1e17a8bec57e390171e7aa5bddd14de8980b3a2a75ee0696d4b099ce36f4746d93b0c138b2973d9cbceb7395869b6f47efb13a6b36eac8f6bca60ba2a59904f1a7b390c978f54b2db2f2e2e8986c64ed7da882ee63dd906555963e909acc364f35a60fbb659d3ba5de7413f4dc817d1ab9311e61c2798bbc99933a7ef2e62eadde7353bc368dc3a13aa8b21ae6794d87612c32e649b1f35a63cb9298d8284e9f71433444f5562a8a28b0e6b3949a475a1c869b5cc3bee5d84ef6320c93d50da0bded868b0d14fde4139cd3415b517ee1396d536f2a37236d8fa75e3df450c8f5b3ce7bb9538f1472d503457e27c3866e69b1eb5cf95668b4d91be296eca2a991c67ac5bb293c4f3f29bcba2ef80af2a6aa7beecfb2f192dd9df8f28d178262f4cf3d747a468f91a8109c6d6e057791aef896e8d0da6677a37596f933a2463db6d2041633))
(br 120
(pk 8 21 0x38a350e6dfa9782704a5d0dfa17e877936cf41b5172e583e0f1e62c79c22d8b7845bdf81e45c9a99ec725bde9bf1728ae73097e51ecea58ce430ccefd729b084307efc2e8bc535d336145849bf0cc868b493d88d2e4126b066b7bb35dbf458f8f5a6c52f326f443c4c7a5b3b516cb7a8cd5052ceaa35b14b6ece5ddce656e890b3d5078b3bca1dfa1b0509b8acd1f9e1af9e26c267c5a0b5)
(br 186
(pk 6 23 0x3f5969b490559a0b7ef39de08bd58573594e45e30dd497bd1af5595ba09fae426cf1782216914793db67919)
(pk 9 30 0x647730dbf045de3946091388edaaad7eba27d8ab712e87174e4a29e1f73e3d0462b9bf584ef07d0b39791b098c2c53364193c7b9d4b5989d738b5503c5e6bc268d1acf68702636736e0a4f0581c7bef0f89b9310c0f66c2def411ebabb6d736fce49b9324e4980b93394899439de1b0cd1b6509c9bf9d8a1bdf81204938f8283d058673305e526ef67284e7b1279d6e7b131b755360ac55b84e2c728c82d1a4f64199fa9e72781e1f5946bc785acd127b0986deb74130ffe8260c91902c57ac8c1b99e7b213cf5654b18b3d121f5d55c3767bc0b1f559def567918d68de24ccb6f50b3da0eca5b5e7abd81e4dc25ca9ef784f0b930443616def96de85d76f589f7ab7ee4a5f9c5b9b21a26e22791b764e72dd0f5372ee3574e4287b0baa412ef1b99445fb146b4dae68704acbed5bbc73b39c89d3d96f59375b1cc3682f38371ec4835f128a4e96ce526131c42d66bbc24dfd537fa1d9f0bf56e9bc4981469af17e4677bceb3139373d2cae2179e0361239bc73dab33bc1d89d6fef5d822205cbf575732db2d3762c5b5))))
(br 133
(br 155
(br 119
(pk 9 32 0x10cbb36f96f47edb7bc120ece487361d4ed45f27b4348c7edeacaeb3a5eb008ef438291a6c230b5d7274bd654151ed3f2d4cc38cea0edca1d3bdb004a5d9b6caf5bcdc4ce29b034e5370dc18a1744ab2e0a33a22a59d43a068469bc7aebde9ddd9daf59d2b9ad8165a7787c8c7a3f2e8db6d0ea5addef6f5f20dd7339833adaa2872dbb4e5b657a1a0dc7ef943ccb82d56870fada19c40ada543eb9add110341db7a98ee5c72c23dcdd8904e98e39d2e57c9da059fd940dcf7c7b2eb9d112960f26ce60921ef5a6ea60ac7d9522f96f4c8b6331628814c43618ba9ed46aeb134c71ebd7589d326ff23504c62888ce98e360dd368d35ee740f5dae9cc0c50ca9dc1ac4c1db8ada538722ded5baed1fef176ef03d22bab63209d993715434737c81e8f21e0dd4e96b28f44de28ce5b103b6b6b886bb73020dce91913e0374309b6cf68053b3aaec78fdf2b35321e179e0279e553672b37ac4343d961f5cc66682a86859cb3c5bdb7ad351e09530da961c6136f44dc4e25734f)
(br 75
(pk 6 24 0x3cb2dbd06e434dced2da771e9b29dccf588f2cfc3fb1cabef03b6e5f9bde2a587486635a6e8dcffec369be35aacd338c545f28b)
(br 151
(pk 6 16 0x5b8e8581e72e7a9acdf20d76e330751a2fc7b12cfe547be554f6dea2467bb233dede86646d39a4d0d62677a9b0c3e65ee96d9990f)
(br 158
(pk 7 23 0x1077e98b5bc143d1e41a3f3c902f39adc8e46209cba1a1e76d816786b9b89f1e505efa639bb1bd18e6899767dd5b96ea23e031de918adc25b0f3daba9b90c7a6982a78cbb91e9a6999edef8dc3307)
(br 71
(pk 8 27 0x336c35b6de8881e2fc1a5f79671de74ddeb3b4b226f04829b858d6c55903d772d9e2d7979deb3f4d8df734890f04fb3dbce537662ceda9d9ed115dbd619a44758cb3e965cc6d32f2e65c496665b3c7adbe54dc8959dd1bc554c165a8d22434933f1c7ea59dab9bed669e55991e3aae3dbeb29bae60eed95ef222795665f91eb6a1e9b1e4f585acd734ddd24d8da15fcb97aa07c67b3a76cb3933f6c7a55276758f7ade40b7670dcfb618176653b9a968cdb66d394dabe8e60ecb683d9e793daf7a181574c1550ea76f59183fdb4311c790f65d735b)
(pk 9 29 0xb61d235d6e53dac70af2d95b68563c3f0dce562a66320106ea59dacbb0d0d4d83a2fd0d62a6caf5130d749e0b4ce9acc679d698c94547866db4693f7ab990f04d1651b689e04b22e99efa3e39f90439827e5f933513ae2a3429cecfd33434e381be8749f9d615b9ca287a1d1a8f5b3940b3f4646cd80e3a2a28dab988b1874699d454a2a3d1bbd1456d6d89236960e625e49e46a582ce9aa6fcbb828bb329974af2b9723c14029b1e4f4f68702d303cb7d46057787b8a1f3dee533eadd82fde53b47bce869567e1f3daa6cfba4ec06c104d4d736fc6d43a78a396659f8587e8bb30fce4044ab7eb73926f6c2fee9e5971310247761fa7a19cab69028d2300d2c22e8873431b53b2edd2099ac3ad69d55440a89f875c497797037d4391ad83bd20b531d7aeca3541167a1caf593021f9ad12052fd639233b13f7a8d0ed67aed646b65c72168d237eeaa99ed0817974853720abb8f8247a7194e1c00d14f072ac59a6df207970f37a27d16187919e52e8b41bed1c51020143b14ab2da6b6ba94cabb68c9d48146278e6a82d9766489e6e667aa90f458c9ec073da79cac71d74b7a4336f))))))
(br 120
(pk 5 17 0xbb8aaf039d28d391e902321f4d410afc9e544b5be6f)
(br 151
(pk 4 10 0xf82aac0f6a3d4386c8d9e79)
(br 161
(br 115
(pk 8 25 0x621b196670119c8f5ce913c3720ace888f20f167de904f3166bdcd4b59d303922146dbce7aec7a316dccb6b9231ecda2aea65b5e658afacd7ed9cd7f3193b4b38cf913d9f94b535d967b98f3b61627bcc7acf29bcb0c791eb328b2bd7306e6a1ba6a581db652f3c7abb5987629e587d663d6d9ed7632f95ef6d825866a599204a69e43d4bfb8b9c04acfeb65b942beae3c75cf038580fdb36fdc8f3d4580739abea4512757bc7ecda0782d5659c59e88b3bb4e933f6c33ef5e5675404b5a3b81c4bb9d30f51f7b7c2d0cfbe98076cc09ef6a1cecaa5cf63dde51aec15731ecd)
(pk 8 25 0x22c7a608f556c3c31ca5bdaf7b6c3dddbe44cb291f174c130378b48bc9653e4e979478fc3b97ae188387920d962c0f0e37d82c3e45a0dd93c556732c817c996b996c82cf136a052fc3ab3336a31e63c09c14f3d87c29713f79d6eccb3d6dfb90e3108b3f28ab5a8f522bb35ca826b2e781c3e65a7d11aef46c0251910e33aaed658b5be791acc3e7b4d793c7a0b02f2d4b03ff42adaf44533c9de7e12df0e30cc8fc3c7cb968ef4eaf78b27bf47a0b3222de57330d22cb412daec9ecf35315581d0e3be89ecf74f6fde62056d7993defbd1cc6ab6c53de09ee0f0d53edccdaf22dadc8bcf3f133de7a55db0fc482d6baef7629ed274330ebd7c152e7b78e19bcd5487a24c5ce9816790dbe0a460727adc7adb197ecd))
(pk 7 26 0xb3aec6b2194f14128c369300bd639a76db46435d8d69365858e56ae61cdd86f3213cf0fde4fd5b162322eef7a18ba873fbee0fdbe1ccb3d026737679892aee88972d459c7cfd1fa783f1f0d85526f7bb379d60849a2cfdee22dc89b7a059e8178a7555bb07)))))
(br 134
(br 155
(br 119
(pk 1 0 0x5b)
(br 121
(pk 8 24 0x4d3f0544de91e94359410e76f4dcd551e150abd2e394c7a66fd87eb4a23693a75298fd13ca55d9815ab1cc0db99da6bc7a1b022b2deb47b78ea3a2719e544b47f4f6c7a010cb5e17e290d34ab826a7bdebfb005051e47b5f661eb6c63372aef4a235bb4393cace9b786e395f825938c87b7ab3439450c9f5efb6882556c7db56261451d69ba66793ed3703f2ea8d6c536d6caa7a4de08047bf5854b6ad1316db609f2c452084da91fbd21abc9c225a289ded04b9b79aa6ebac1435a191e9a46f4d6905b6072ae689eda1ec275b1e015cd1156e9baed05759a90def578b4666fa694d3757aeb052256898f23c9bc14b4afa65147b8a1f89c75426198cc34db2089d9f7)
(br 115
(pk 8 24 0x66df79e4ba31c799157d029ccaa363ce298639cb3a41f820952c72f7d9a6bd6b984cc9fdd963f266751cd0427790dbd71ede9cd2ed46e3d6f799ef83699d11ca3ee655b352c1bcf16616c8ed7badab9828bf513c81d6d31be1d86954bcf452d4b75aa9d96638c7306787a4537d3397d26196608a02e2d59674b8eb638dfe53f3d6e937c81598660943adca2bec0f6d025d1296ed0d79d6011ea9b3c7e0eb455993b52cce0ead5b4fbb1cb1e373b49c266f4e5a44edb991e27e690b)
(br 90
(pk 1 0 0xf7)
(br 70
(pk 3 3 0x7b8fcb6cb)
(br 67
(pk 6 21 0x3ca24af39345275152c554d3b3d8bb2a994dc14164e0595db0cf6408ab35cc5a2606805cd2cb)
(br 88
(pk 8 39 0x54ce19d6ed7bc96fb1d6b2a1a779edc96917778e53d7e874d23c29b6579e4e6c51e5a80af2db9b812cb7793e921a578dc71ea21d15f7d3b405b92d3d812e1cf402eac7e2ad78f47a58aea4e9ed0e76a9dd01a5a2a1ae8a15f591e649dbe2df6cb60ebcbd6a276acbbd0d617f563f5cc0d61eb2df46e8790d1ce241d3de097906eab1d67b21e9ab9c0bf5a9648ed83b939e69854fdbd36ccaca24e5b983d67540213)
(pk 8 29 0x531e935bbd4543adc514282592ee072c7a23a2bb481289f4535b1a06c2fa5b3abc9c27511f48104b035be1db68791ea25449bed828d68d222b953a06edb7a4b6facdb324edf99867c3cdb1e9e4df89de8a3123fbac3391b8773b4f4a3feca28749c72812bc7d6fac9b7bd751d56d43c7a44cc38d1ba1f6c163a95ef21b275d6b2a58ad5d5008b5b7661309c1e98f729a03d30d81d5a4e2d5f4acc31b28b42d517d2068e309d0f2ebfde5986b273d31147a44c894d204f243d8a87531693a96155b09ecc8f88a138509fde19c4c022d329d19fb60ebdf1e4228fd63acc65bd0084d4b2048786775fb8ea8f35e9bbd64782e3aa756283e2473438b46c154433fbc99d59eb43c02b33dd758982ee6395eb31a4b635feb67a1a71d120dc9cf4933f7aa06acc027bae6264eb5))))))))
(br 119
(pk 5 20 0x3a85a1af7bddbd09aaca286cb6a2f549a3c0f6da9a4bccaf)
(br 186
(pk 8 35 0xf7b3820b05e4eecd63bd60b1f8750e0e4152fdfd41cd077a64dfb68f585d50fd44de83986cb793b472bab321e1d72ada28838f8115cd2f586c663c05d5338f51f45c60a7b9967b719ed3a51af79ca4c36875d03ba83a02599a28705a4c0e604ef3da3e8eb8a0a35aaaea66513f6f9cd589dbd24b9bd67932b1c46673bcc0bde8d173b27919e69bf3e82922878b74616cf3d47c1f7a828386b1b438fdbc2ef95d03f33eabb44f5df274df999ca4eb8090eb640ef7fb053eddaab49a1c76d10c54b5cd668d44bdd64259eab31b13b7a66ba177cad6d84caf)
(pk 9 35 0x16ea768514971e829dea21b30def8a3b425ef040d5fb41793de1db7b7eb68b2b0f18aadef756f544a29ee6b98d52cced5cdae61a76f76f41dbdeb9d05bcf7b177ed46f2d9a41555dc343bc2d440ebb0f85d12b6b7a13079556caa3d43a0906ec82168f16e5da21f6f51b8c4eac3d6d7a54b0229377cc090f0f7dc9a3a3943f26df302f75cd6702ea817ae02ead96f0e692d3bd1a605bdeb6b997042e1688ab987b1edebdc87a2714f31e907dd6cbac5bbb32cf2606082de6263d887b56294b6f04ea9542d1e37ea167f54cf6c4e37e43bb188ce2d9f8bf6efa5258a8705f49a56e0d8e831cc5878719e5bd03a3c2e1cc7cea8df7e4e1784e257581a0264ededd86d8a79590bbe4815956737eb54409baace8a999455d79fedadeed1b969a8eb270fe3c5e897db7d64f2f509d5226e6cb36ccb5db6c38ca9e4ed478d6df4edf2170980565f643c86b98587be6af))))
(br 146
(br 151
(pk 8 31 0xf9479acba5a6b9aed4d63bd5ef3fd1def379d5474d7791e5fa628544902921d235bcd0d62dfd8d1273635b0f79bcf3b02fbf6875656d82d671a8f2351213234abde4ef29453943a6b237dcb28348d77ada9b16fe9fb3b022359ed4081d77ccc35a37ce72a3074ef533e8ed198622fde8998ec6e1e46b46fa13adb1ccb8d62e939790f2341646864dd8e4cc66151d37af2b6d596396c14ef7ea67f29402de5563590c8d8f2301ecbf286623c2ecd2a376ba4caf6f)
(br 153
(pk 9 26 0x586d227481c6b6da662d13169ed0c71dc7d7bccb977ef0916dd32e649996adac9763cf3165db6fdc65def6dc5ef44ce2e99b63288a45eb231eae709a982d1e795d65a1b59aa0f77e3710f97489e48c7a1b629371edebe462a63e90584c7da2187c959c62a606bdd6e8ddd49b2f0e5463c85f5f235ad30299936c373af78f438c815b8873bd6546b28dcea4d8dd526eecb6168ddd2373ea522fccdb1e90fce03ca6641e9b3a563a8bed3b1670c9527db0c9dc0b6bcbb930c9e922139535ee8a48e5c59c75a892722aa74bc9763d7bdbd531dc375d29a1def3bcb4115d1ad26a24e9e5231e01e4e59cf3ee533c84f1f120f5eb276f9d46b0da8bdd1e4e9d28612e6d179e573bde2c2304a2d74775da8b2e6bc7a0b7d992183749a2586553ad9048b457da16eafe3c8fa213c49772eb271ce9c56f)
(br 181
(pk 0 0 0x0)
(br 193
(pk 0 0 0x0)
(br 155
(pk 9 26 0x9cdedb6228e81d0d3a8114abd68dcf593c584e169a05f5129a3599d663f37a8f13f9c8ba594b46e32f5874679b0666cb67b1c3c938671d09fceb2c304c5ef3fcad0a259e6d8fb2a6d1a5946b46a66b670b72e545a3a5b77c33a8a729d53af586716c6e4e9d4d624dea1e53026ec8c7451b72a894e3d8d23d11f670f5e45b3166f3446cdd1b8243a14f582da8f25b47828f28c911b28fd8b436df192f1d6edefa779f63bd6ca363aec142432091e94e34f36ed143d052375a3b9d14b682ef9eb6aed1db749c1da5141da3568f3be9b271ad640d0ec5d522c8bf91e91efab53ab1d1b865dc0b1bef9165a6b076245956b7cc91ad566a8022703c67ce7d8e336d0c728d617cd0767cd3298d67eb47d6f9513a8f2d237de068c9af6dbf48737eeab076d505b6c799a4ce98cb0f5929ba94b5b3945123658b1bada53df7a5eb01c914ce99651bfda53c52cafa4333628b63866df01df6b4db4db0c46f554bb7c2c190ba59bf6d3383ab6a9a743def354865d69b157ded9cb16b352fdc0b6bc7aea8f5efdb477d2e61a6d22fb487a23459d854f31219cb94ecd161af0b6286c2a5e17e5d45160dc14073d0440b798f0d796859dadf0483b3ca6a19bfef276f)
(pk 8 26 0x2a858867bbe4c55676b946cf489a3c5af21e3e2ad514132f06ca81e58fb659db90f1904eec131c7160d6363504b0c75946b03a1e9a3c8b04b7a486778f417441abf36c635567ae8f5bbce2f0581efb1519d56754e8aac57482d7602dd7940b5dd2ca5aa8d836aa1d8d46415c73168836a29d35e6283b6d9eb78260b0fde56c3de8da6436fb14d47ade0b3404e894c6cf6b6c625b3bedf2a582c0f59a6adfd))))))
(pk 8 33 0xafa8d7a27245a343866ec0f044e178087ef7093d4f5fa1ed911a9a1c3e8d4ec7b6e74b1a4515784b9522bb498bd735987eea0727659d56533f59f56f209bf5dfa1635cbcf572fd458d90413370359763ef7a349cbf896428361fd93d8ebd221f8327e7546779868d0d81c35fdaaa4ca6f519d8a09550386d268d74a1cab4b9467603f28fbab65bc6f0a39436f5bd526de7ae2f27aaecbbb2cb1ea2cb71239d1c735e8b5ce915cc6265eade058ee3ebb59be4b649a2cd624dbe35370dbf6e801de8e6d5ccf6c103c75edfa6f762fa825ce9811f51a35ae9d9edd76de27050db6fb27a923ca347d2f7d37189f2692058786646921f7bdf3c41ef6f31495590f72c13cb90f66e5b9a7b9191a5367b051782d35c4d71f13))))))
(br 153
(br 151
(pk 8 30 0x1d35a1d1c6c3332f656f4639e9d85ff2fd06e488e0e23d91e309b16e86cee269593e8ba5e0b03a3c8eae59b711bbdef4123c36db7e997f936d1cde06cefcfb2b98fd1deab1f4ce9ef0938022ef979d644c1b825711cab1ed1ef1adcef00b6d1dfa9254276f05c4eb9b0f7e8da74bde4da04752056d03a4bf6c963f2572cc10bbb2ec165743a4d976a3f568718750524d698f40b1f7a81ba7e679)
(br 155
(br 134
(pk 9 37 0x147d6a81cf5b680eb6a667431c7f451ef5e096e75e3804ae530b6fcc096ceaf1ac8cef718879db47a6eb6a6c5e43d31cf68971ee5fbc7a6b990c5b15eaa9858043647abba7a912674f685fd323dd33e62b233bdd0239531d1bd076167b7e0978e40ac8c5e351748ab84f28f0e8bcf61b5978d4c676fdee7a136e4396be3c6bc6c727578c3652437ea9b6c02162bcdeea08bdeb0e93944533f29f8c31cea6049d20566ebdc62073a56e1b0e95cd63d59e378a0f64e1b0e74d8b56f78ee091e8761c7ad581c4c298dfaa8b3c0eef04e136fc125d1b594106e01c4d6db619d5957ea0da04ae3d071b9bb2988935abee3df7e430dadcfd2278f5678e38c1555d5751d427c089d7acea9b41219a81b9f1a8f5750eb615a2fddf2cbdd4d8412271ad44017b745c9ec8dd9d6fdee18e7b46b77712e3980463750e3e1de09efc6de325dd7361e7b43827fa6dfb81675e18e78c25965b3c8bf3f47e7eb0939ec6730f1f3c7f762aeba60ebf77cc2ba7b27431d0ec3dbe797eb2c27f7573c7244f747a6fc73cd32b8cc2fcef07298f65f9c08cd2f7d04b904e0ec53bca6efa47275ee1995c1ddfb6ad)
(br 146
(pk 8 23 0x4fadbc65d25cf630dd3dc3d586c812ef149bb71bf7c0586c25be6f04dd6caa9e45b5d9e831c161b2056ec53c74519be3a8db3a147c627ee9e58a1b23312ed6ea20dd9f78eabaae188b7569b8bc08a2703831f2ef5e46a20937fdeef530ea313d8d862752743bdc0f03ada093151b8d6db02dde5704863ada070ede36f837ef0cc273d1deb6118f69483b7d12359d407277b8989f01c1e7b7bc5e3d2dd32c5ee6bc4e496f794f7c6b3a83b2dbcad)
(br 161
(pk 6 28 0x11f8c6291550761c67b0e8c7c66059f5cc4f902c54dc6bbb85b655e58160e2eb170dbbdea6a23d41176ade4baa5cf6f7416f2ae372ec7c314ebd45edf)
(br 111
(pk 0 0 0x0)
(br 140
(pk 6 21 0x6f81d68d6ab16efa0aad452205d56dbc8f20ee745fb900eb28cf4d1155a6efb04efc78da988e556ae039d61c395a860391bf59f18a8aadec9dbbc71edc3e1b)
(br 173
(pk 0 0 0x0)
(br 145
(pk 9 38 0x9aec254c674dd1eb6a1d4da04efeeb14113d90e8f5d809e3cb878d1e162fd1777c737eea1d2ed1837ab2eb020c41677d3a87537ab67d4c6ca6a21bf5036a66f6fdf6bb4ceacc0a6c3af5233dbcecf8c76cf53d0fdba1609a3117749d87adab42e75660576e7477ba7b65c7a4e9d2cf9d47ba2f52043a460ef7956ef00eb4161d5b5bf7bd97439dea23e02d46eab8abb68ebea1f233bdef53b733e0a956d7ae6db0b02d6b7e7b0236d2aded0bfcf96d674b68fadfaad174c8f57ba099ed565755f52acb475ea26751807465a3d2bddb909d6e0b823d9180e7a5d5daac9d161309f7eb997839644260173495397bc08a6a76b0faae04eaf5a2c3509dd45bde465b2709eca0d777ec45d5811137ad653a96dcc3c756a6c5ba6056529aafd6fa6756d3abd7997728b21c2c62b77be3ca27a09b6c8f6f2daafa8d43a4362bd6094dc8d11fd22c877db96ab9d00a089d3705bd6158f09fdec51ee7c6f2ad377dadc811f546abd505eb5779)
(pk 8 30 0x3be8faa2c55303516c3c0b0175775a8f2ae8dd3333a4093a14527475e27c8153468dcc08ccbb23276dc46ef33eab6d8d82b56573587d3d7bc0b7e89cfd5595db65bdb4277b6e975ecef0256f7605aed372231d0aa27bac509b7adfa1de90bf2baec8d9f3a58a54204af748edcf1d353692fb1b85f9e8e53a06a2c9b77bde0e535dba89d5cd763d7bceb3702cbbab43b6d8aa607822df7c6f78b6ef3ab1545b64e902b6a99198813838f5bf5ccde738eec1381cadd4595c4f976a9fb370c701f0f01f6d045b7511c38e4174c073df4cd446e4eaf2058168dde03ae9cb9d29e288d2ee72ab9bc3a77bf6dab446230595cc0a1d76cfdd1f))))))))
(br 111
(pk 6 20 0x5d98a3756b2323d79aaac45ecb41116cf46b2f21f6f875e7947aa8cb2c5e1f33f7d05bcc2d479a733ce5735d6facbd7f49ec51ccf356458d9b7621f413533af313)
(br 173
(pk 6 23 0x3cde5afba77b79190c77449ca2def0cad410db2ede899b943a6e5718b7a82c50db3d6f4e0cef79cadd8aaade85c0e3f27bb2eda84cb6924f)
(br 181
(pk 7 28 0x14a6ff5bd076c57c82ce4e3a076d8e5ef8b1ac3605e2812728eac039509cc64c720b5714dcc720ba73dfeacbe6ec7a6794a45334158b0a9cea311ad69047c6f6ed02cb1ef07a211e13612bddfe9c8f4abba7e9fa09e45e40be5443f975355)
(br 163
(pk 7 26 0xb02cfc2630f46f328a35d93393fd1197e1eab9fb9f46e6f5d6e8e6da5d9bb14b66f69a0916f2531d156ba8dceb45bd488e76167525e047171e0b37aed48bcab913ab2d1c72793223f937e5cca65b16e6c160dc87fa5b4fc437901f7ea45e0e67f553b113fad407b165be41705ee6f5aeccbdb5b51d3c5cd1c5eb681dbf5509aecde8b3cd9)
(br 161
(pk 6 31 0xa2df77090f0b62bd68923de423c2873bf6c6f8dca6a285c868b3c636bb3a9777e53de91cf1d3a6e61a08bd6d2d94c4d9e4f)
(br 99
(pk 5 20 0x144b6a6f7ac5165db50e81d972d196db7e4753bcc03ad13a9e7a082e7e2f)
(br 119
(pk 9 29 0x2881d34849e49e5b74cf1c6751814724c6caeb762bdea624b2ba3c8d4d8a5d4f0dadc67313bc235b2d5b93e1c3a499814ccf6b143a33cef2ba6e61b3ef7a2574ae119058058b6263a5724b230dbde3032654e59b9d59f52016544d3c461654110ea256e8f7bdb604bcf2d444ea0dc2b97148694cc4893cea889de2784364e230279e8b0cc8d12cb91c1344a78c0c9b3e54ea2f76093063a37ad970cca9dedb19d6d0b89ddd384f5d6f79d4b65aa4654ec21db991604d19de574be8cbdeb9add9f02fb45490f4487b6ee5d8a1b61ea74cc3a9d2e9181d4619ddb90e6ec13279ec3649a33921ecb2385b2e237906376570ba6f1643ad6a13b3c8e2254ce9130e9de572ed689def0ab9193ca965ceacb53fd81896ce70837628c82d1ecbdd83ab48791d9633917742e4f3f)
(pk 7 32 0x54e95118e23e78fca99fb60136f0855e43ff323cbd05eb45939770e7787b271b4c5dce4046a6e93c78f39fbf24c12e9b427b69221bc533c8e7945b0f022bde33dd6199765b526c517d1aa09d542e9ca22711bc86d975cda8a492d3a1e573474c6793ad2ec3643c7d1ad4ce42746f34ed457593a3a2ee11887193adb1af8d737d87fe6df86d8791c1db154d6e51321d2d41cb))))))))))
(br 156
(br 136
(pk 6 29 0x6cc34d5da6cb49b9465c088fee9b9e41603866b69fef936c413e36770db3ba3b929e7dc7d437974077deb37c1c64f38a0dd96101d4adc4e0a6f4af7626b8b15660bf5fd)
(br 143
(br 163
(pk 8 27 0x3d86eeadd551ab10eb7e823db7c91554ae292432f0758dc38cdef04431ca2875265b04b73a7565a6d2486b72bd126ce4bb4d12b17146fe931d7447df2d83357b987b4d90dc50524bcaf372ab50bd18c58fcbac88e03928694965dc52671749e3fbc5b1b575ca7be899f52f220d33528a6fc6ac5aeb2875b87451a6aa36592f2364c515181cf2929e512365d64ae875b85fc967ca257f7a34336d9caa99)
(pk 9 36 0x14b299e4341435b6a659c64754f3f79c1627d51b7bd2f5cf7d756e13adacb82d655cd04b3bf5ba9609651533bb2e62f075891cb38f1afaa9bdd61ef79756c12872cec4b3fd23edc8ef713decb36abb5979caa0962bc6b72de78430a720e1b7be9eb15da660af3a22438d113960defd3303a6ebb82460fdefdf792adcc517b5941235baeb814ccab1e795cc865e1ae12ed940de087edb7e9d586b9816ccab33138d635762f0b4a01657414a46795bb3e893c651a05aab92cdcca2b29bf9c414ac323b2e068438dbb14ee9862765c8eb1416793c6431cc0a1d734682c6e65cbcbb3305e795967d9e3345764d2cbefc6ab3a4fec4dd65415cdee95bf289190e3cdfcf589bf2f1ef8f512737eecaa0edea4c64f2479b20aa9aaec2762aa9a8d53c12b75344ae81cfd623aa3977f7ae24b357bc5b5c94c771b67bd6c541a27b26ff4b6795cc8d488ecb95cb6b2797bc7e4f0588ecbaec13045f96d19629c7598374c86460a1b4df59ae6c35d0482c9e9d09cf39e238bc8d754b55075bac5f65324614ad7499c94a48e85ce497f1))
(br 181
(pk 7 31 0x3d4f56fd31921824f2b729b93d51ae889c3d6f64d79eab698668d2b86cf546ba71cd785f266bd91f9ccdb23fb2d945650fef1b7eab7395d591f839ea3f590b67de75cd1dee888294aec4e7561)
(br 151
(pk 3 6 0x1111f4541b81cae79)
(br 114
(br 103
(pk 4 12 0x565664358a786d1efd7ca4596fb)
(br 155
(br 133
(pk 8 27 0x1116f1acb68dcb292894c28e3a9237bce05c8731b76b702a9d9070fd0f23ec45abb821fef9867aeca659971a7901bb698161eae1fa7d52350218e478cc3cd5cf038b37517e1d2335a629a7d91cdd8f29b852977387e86531537eaa962fc36dd1d4a68d6cbb5db719d0398146874d6671cb7d6ce1dd573a089f31ac229be7715c6bbeb33af1d2b60a73bafcdf46468ef236d2af8cba5b77f144f5b9c91d30e8dfb6b0232e88c7314d605b202dd072eb7eecb282e1e5dacd4e7ca65dcb13c1153722c56ad8b42bd61fd940ab95a8c0de2dd89f649b35205e37ad0ef91facd7353dffd)
(pk 8 27 0x16e038379f5635f2463f0c746e19d52462911a1d2df2a28e7d43a3ed4b8f7abc837648fdf37c776185d8dcf81ce43a33acb7e999e466a1b5ce57051f90d6e1d3cbd5c0acf0f29829c9e56c558f1facc71cbdf29b7d8a6ecbb125dd0c73b835ad1d2323cb617faf7c9d973672b7438d46d7617ef8fae51aca65762bc6b73519c638e79d1afd6b956edf538dccf9dcf22d5158784eea61a66b21cc68f3f607532373b68bd56576df3d2cdb549bb30ee7e0e3ef8ef1eb732dcaec3610fbef561ebb0dcafdef53357d8091ecfd5075867699fb30cf04f52d7d83996270348fa76a370c7aab31dccb8ff58a5d31fbd773b7a78a2559fb99363b4cebe63433056f918702a66e884f96b75914b4f21af483765b6cf2b732dca22e57c8fd6647ea75fd))
(pk 7 25 0x59cba8efddf1bd0cdf7913649693a23637d8bec644772b70b3b7a3411970ea28889e36465b5b90cf217536a7d9791e176d96d6db237c37d31fa3a7ac863ac504867943adccda8cdf720e1faab2dbc38d330afc31df617597eadc867a53c93c3d740ea24ebe5639f4dd73)))
(br 204
(pk 8 36 0x3ef89f52ef1d0d43a66aa0ddf69b0ccea8f21f3cf6bc6b9c6fe5cbca6a465efab8774321c24618dbb1e5ee891dd76e42f293cb5f8ee7b35e0e1ca9b98f2d4a7eab74a9316d0520596d7e3e87199ed4aef2f1c7909531d4bd26539a7b16d3a8d60ed7387190219a52191cd47e31c46cd2bb9d67c8e3ba4cf6df072ced761eb75dd17e8c8b6721bc0e43a3acf7c6f71cb6fd46a24869ad7e7b1bedb82325b479c71cd622097a3dbc5fd3f55b89c41df6a55bb4f0173c7b4f194d5bd9)
(br 155
(br 134
(pk 9 28 0x1061c0cf3ee4db1b32ecc1bb25d2730dd937555a5b97667e0b99a6f91ee4370d11b77e337ae513a6b2c2b75331ac5f81d6f8a7ac1b2e9381d646fa21d3d77d87c79ef9b48f13c1133f7db1656bd45fa69ed9f516fd505acf9cd656e278f414960ee5e8f045c8aad1596f5a0a6e4452f36a3ecc39ad8011d704dfc8dcf4c1f5b6b68d9bf9f4cde3169d575ae7297643a2df51f699beae090cd34b60ddd94dc8e41d6ef6a88259811f4ae3ba1c6b4964bbadc360dba91ed7ebb1a199e383aea1cde77c5375511afb2b7defa65dc1bbac43516fad955a8df641cdd4755b761cc53df33e1e1ffa9330bd4cf292d6e8710e57e16cafcf2433d8d8364e1df0f352dacfb83665b916f7c65f2d986f8d8f13b44df5b4fc6f198df646b2ce104e7c2bface8a7afc4fa09ed3cb9d29bd9230e53557ddd625ca6126bd8794c661c640bc651b6956c94d6c77629755cd56ecf8c7)
(pk 9 30 0x1c94c4e1ac4faa83cafc0d112f48670582aa8721fdadc550a19822095bcdc8d138d898e8f95fef84e3f5b7024ddf67b04adc8f2db978d573e62976995c1143adc2bc7adc8bb874df492ee98ee4f6824f692c535b879a9d40a72cf9ec334386c159d3a95e8875f2de8d619db6c68b7be3ae1efb0e6e838b463887017b472d4728276dcde422373d996ff4752d354dacdb6a68c0c7cfb0f044b4ea46b7049c9ed0daadd92364aa0771b8d46e19824ae67c5ee5e3ba5b5758db399ffb11b75e317e1da60bc6ded16cd0bd7631c18e8c153de7fd4d4b6e1e1cb6d1e871fa6ea636ce0e550a5b0b4db0767c3a46b71cc680f7667fd669231e4966a5b822ab3acf8638040e0a95fb0f3b48deacbbc69af5ae605de802d4275b7926d73fd5223d6919bde32bac835c7c35f6071f6b413ad33abad87ac8ef541b71cd79865e53154bc6c332b81d1af64342427bb2a81c12bbcf94f2e33a8667c07a64dc9cae46f19af52ecc13e4e2fd0eb2618fae7438c8116ef918ebd4b2ba476c7b587aede730c12b36da45e31af78d4c9c294ee72e726fbef1a98f31eb6219e5aadc6dd367c12892ba6e0a5b5bcdcf))
(pk 8 26 0x55594d44b2d732dbf56e72db4445ce8e59c7cb6f3697bd68901d1aa42eb6fa66bd13ee295b5ce0843e1af2166de9eaa88ae6fd71c556b979909e75a6e565a4c4f3f1935fe4b6b32195cf2b7276df7246ab2235f7d4e6e01ce63bbf4e4ea834c3346a6ecda9eb757d1bedf5436932cfb9bfb629a596e3cdf21e575b87436a763f37d196c234f9a321758be5fa07cf8b4f60b51cbcc58f16c988e7d28913e9b9af29ed86647d52da790cf224d3d1a9130cb6e773e5715499d32d4f7eb146d6f446298b0edeb9c5e3288a4535375ccb6fb0bbe5fa513962a1df6b996d1d62b70ddd2cc4dc1cf9e4b3aa88ae6a6d47397))))))))
(br 180
(br 155
(br 134
(pk 9 33 0x3af8c6235bf5845e72e78132bf26ebb76f599fee4343f5b6e939de570e96d4093a0a3ad10b2979f2e662423ad5b7a67fbe28ab86bd8ab37858eed45a3aff50e627dfb7c3330b3f640b725982615cd125b49de4f75d3d9e76d878f7ef0a87e74a24f74b1730191395470b7e821d7b9eefb2d793146bc3c7bf799f23fdf7c7ebd42dbd37bdec91ede8fd362f7ebdf6c18a3411517e9e585693d32c4df96fb8ea545b04dfa967b08ab2978d43eec15df94ed9ef3637f8a154121b27b3c977ef6da6d6e6b2dceb4c3121edfbde4dfba9adcf2ab27308b77ee4f790709c7df1e415a99ebb4dacbdcb3eab341b9c53589ae79627305396fadc87bd5375cc2c4c723d5e389acacfdcae3d8aa454d0e2d1d21fb66ddd2ee12377a392d75224fa0298a3584c33a9aceefbea25d6fd1bbec8d42a49b3dd5884fc39a6e9158e7c47dd4dd2bf679ed4c9ccf592c94fab7d36c227f788951cf6a6f2e76536df69cbeb7a9d237d9513d237bd61d048fce9ab4dcab7daca76b3e7455da57ef79d26a1d534ddeb272edcccf1309d095c2c5a2d09fbbd409adbac0695aeafb37eacf5ba0fd02d409b5a24793bcd5)
(br 146
(br 169
(br 151
(pk 7 27 0x2245e77822577bd66a58c537381095d237d35fc6e09f28edb2ac47bdf85fbd055bd2f790d61d28ae505f566a91fe715c75ab638262ade8341d4be8c5ca47f7074d7a3ced6f2340b5778e13d9ac458f57ce59db479df8d78e9676413198d7b78de573580d0c7952fa27db60e9ad1bfbbf59d1bd57d2f0afcc09dafd05f9)
(br 207
(pk 8 26 0x1e54b0f21f85aebeea9cade53b352c2f9b2399c8679cef7bcaef91f90d67ee2cfb874de2a2f66d48c58911199e9fac3c99d865bebdeb344513e77a6c332a85a884879892952d4eba46fb074248e8b21ed9654ff4f76bc86bf72e28a5f47b3ffd597d83a6717825ee5be9df16604b219bdc5fbd1d54befc77876246dfee5c55fadf4a584a2a34127b3bdef59a8b2e8baa2613459529e1728174da5368693b4be9309f8266779c5b397b7a22e3fdca6c3125bec5ede52c86797bc3ff96048f230bdb68b7ad22889817bbca748f3bc2fa6430e9af3defcfd08c4dbf8f3ddd83f797ac9f05197df7bca982debaa0ea8849b6a73ce5c18a4b7b8cea75d8ed39c697d8d444ea6aaa093ddd27)
(pk 8 21 0x1655d6da9cae3117d34b9eb274da8ae73d7bce792b9de5db330caab39135e35e4e00fe8b7df708dfdc559dfb48f273dfec313aaad98bb39fe9bd7bbda77898fd9b3f5f6312a5df39bc13aa3ec9cbcf2b2163ce32d9c6be519cc09dc7bf593d8c0c691b7a3ecc7dd259c08869398e5f147bd526ff48ca7b1c13790448e577ce1e19bde21154b3b7f477f02b1c4cc32d9cf68f3819b6fcdeaa09fb89f3817b979fb970bcf60b7e8eb4e4e02c55b6aa8d2ca4e7bf7aea09fe9eff718bcd3)))
(pk 9 26 0x7dbb02a176d33a75a21d0cdebc089259093af5e094be825b3e0a8102eaadcf6559ac5d35f12dac08267b37bdcc5f4f682eaa6c33ab379cf66b6d2cf89b6b6866fd40b14e3f68a4f69b1ae171178f6fd9af011c59d21b6cd4df970ed6f6133a02275fc4c3fa61a2aa16058d6da3599fb302e8d596df9ba04c8bcf803b6f937dd04c866b66f3858d3f5aa76da0b19caa85ee35adcc3c4e38af3c6d994aed1e4e9c4d659b02017bb0f46e432f6fc12ab0cc3a46625b43cbbf71c6bbc09ba88785bf67cde04da939deb7df1bf6d1ee09db6ee343343825c46b53a8fbcdf96d43822a3541d948d6e2f23cd31ee26099f556db21ac412ca2b8b147b4f2f78510d104c22718d79c0aab713dbd7bce77acd8abb35ede5db88580bc4621246db96d5bb897954dec2f1df2a2dfddb257))
(br 133
(pk 9 29 0x86ae7710446b2cc08dbe98857ec869cc47367b52e8d10d275519c331ad651ac552c8433d3235568dd6289076257f57b3becb33927263e5804abe7db2e779ce600fe8276db5e8613e5c2aade355354dcb4c08f68c548634b2373586636eae343da6aa2e3811557fa52cb5b72bf1b76d1ed86dd67ef027e9fb0f4caa7cfed9168aef4a2a67206bc6aadea11088dcc4ab811fb7a7025a8dafab219aebfb1329659ede7c38e4dc3826d7b14118d434d4b3ab78e46f9e37439ab2d46c116accb3ab3a90f44232b36821ac55a95d6e2372293aadd734dc665d0e6ab2ea18243af92a55db95d072c3794dd2d3bc6b2bed98a35ac94f54ea811fb7426f79de198fa42c3c113aadc3b4c46575ba99542f118acb52f66822adb0ad17d8757395d6e72bb3a90c6858f6245c84d7617be3a82bc74795c7354b6c3adc75016ead4f60a408fadfa6356043a1cbded481358d6346a627bfed8a21d46da13f8dc0ae60b0cc6bba2b826a657f78256e19dcaeb3bebee088dba3f044f63119d6e60472eaf7a08d655df0e95c4ec5cf833adc3c5319edb64728741ab3c6b2df13e8b2cdb9d4ae8d4246f179)
(br 140
(pk 8 33 0x1389dabb66f0ccb5ebc6b78d8a47e7cc53143a4da270338fa60f2674f68c5d4b63e1a5cee38f2bad4b55cbdd1becbe423ee74efb848ad18b6dd44e42ab5bbdc013cd905af31e757b90a8974d7d5b2e71eaefc8dc4e3bf9caa32d1bc7acbdc331ac79ab7afba1e5ef8f5a2e78fc52ba9be413110f3db5ca18b487151f46b517b80bb9d48691157e89d3a19a375900daab6e9def7898b7d63dc4c154d9fb98575cfee6e438ae8c5b4c847d0cc1204d14684d56b70b09d4cc3035737bbe56ef390cf6c54dc33658243f53634ac5bd4444ef713b31b646dead21550e9ecef2badcde0adf9bf150eade3c97d8d7bd87b3ef79b12598789db6b7e0ed3713e1c640b1415e536a66bd6671d6fbe1e56c1)
(pk 9 25 0x6fd4d963eefde7552ebd825b74475f79de78e356e572eb9065d351793dee7d54da71d55e735e573a89f7c3cc5850efb2912ba963db1597df4dc7d0cd0438c12c4ea6d055d23bb0594cbacef38f65ef78e752356ecbd98667bd5d744e47c42f5d863766c17d933a09658fafd1395d6e7b5123393caea6dbf562ed937fbe6b0f1d9ba7b6a2ed1bf56e310546a985e10d3dfbf51bea189eaa2f67b477289ac188ad10cc6b3aaad9d2977336cdeab138671a257e0226e89a899cca5e7c00c78ef4c125c78d6319b7e84f1a235af721e9e54dc86e64ded8db8f1ace4630d397d48e511ac8dc50cd73b30b28a34276f5597dd09d752da7da96f793bd49d0cd455ccf646ffaee30ead11bd608f1a2ca227aa2113ba0d613ba12728cca3ea74822f78f1ba9ef09dd54569ec0be96db475cf944c435b6c691a8110f6d7a8da139f4c5748f1e7cb4224dff4f1a116bc616991a35db8110115544df6f7954d609faaadc975968e892dea4e90219bed5c1bd5b2bf302df902aa276db3e57218c4deea09b555add1bca9)))))
(br 163
(br 120
(pk 7 28 0x14c8f18b0f52cf68dde349a124c5c36becde3f570875d366f7d85cefa2a5d55e58a51bb2edc728bc6894454ba4cae9b39fd0bc2f10bcadf5ebceff1d8a877121adc4c6f51661aca6f55b3ed7e88adc8e17714397a095ecc022af95d)
(br 134
(pk 9 30 0x2a6f2ce15cf8f6333a5247e91eb73a51cd90f4ec79b3e167f4b0551e896f7ef2be4b9a6f7a48be48e5ef5956a58bdf7bf3ed9fb32969b618efbae1185d510d550566897c9fa834b3f6c5afb63f537262e4100a3db7ee23c7e8dd660b6bbed6d2ba1d36a4aad7b1505be558d490bbdd73425cd547bdb29682de4e34ec916190c015b643f1b68faef9378de5952ce93dbe6451e176fdb65e7bf811e65baef90bac573febdcdb46a11bdbe9d9b68e74be47ef7589efeb2168a6b9becc913dedefb5985def7305c015ceb9ebf7adb65b38ebc155cdbd199fb242162105d5a66f4c3e0bcd6555b7adb493bc869bd13f0fff4479b5cc91d71d446e54db7ef9faaef737ea9262e23fd8471fb7a256217295db686f4746edb2d55b202e96d742f90fc8586f220ac5190f79a2477469623f7ed135f7e3acec470e92ab11fb9070f1b62b62badbf2d12f64d7f96f8981be968c2d54b99bf566ef5accab64aa847596472bcef91be7dc46ae04c738279dfb5)
(pk 9 27 0x4784fc613fd7d9026f1f9fbe6f96b83b8a205251def763db5d5d87b7c55abbf4df917ca370458790f15d4bc9ae1f85e8e05ae6b346238bf33cff53714b7c4cd77ec7aed302e525efb5cec3cde471f8df7bc9822408ae92d758de3346e6ffc88c4ce5f7bec87bca3d76da30fbb6f556fd46867c478f16c83ac2688b8a8b7a917e90fb66f5d5905bedf2f2b3cb144b3fd46791fa375b50c13fbe6f89b2ccf94823faf923d1cdf43dc85580b6c17442673556e11e8dc8eedf4cdc0b15450e92e27bc7331609bf1cc91db0bc5d0e9b13594df94c4955c7dcf7e04134ce2eec7130cb3a6ef5e8dd97056e7b0b0bca7c51c45bdeeff41324ce5226756d52a69ba665b4c09c88c667745a4a1ee8446c576ec8e824657b9845c6937255d2643d30ee3310d474678ee91744237debac62930469b948c7b17459de575249bdeb76fa444c67d18ee1d2ba34f68dc2652e5e441107c6f791b6cf689f13167ef6bd741677dd9e54d6f6508116fb5)))
(pk 8 28 0x6f8ab1adf45988719815947e08a6f84134fcf00ae66ffe8a9bd4c125a32e8e239d4777bbf5f21c63f378c54cd640a8bc68d1f49f74f2a70ea4bcc798485e79ab46b7cb46f4347966e2fd23dd02da8f3ee396edf24d21d2747d46b7cb48d45f62f5d1338db8f7dd9c5e56e05dd51022bafd075e5ef599c42d456d5a0abd898e366d46f3eb7f3c47d53f1bd9eab160e8bcdf4c0b5d67d380946bc7044f21566f39ede3058f607bf1fdef3a344c131d131c4c2e4bc776778bb1346e291796055505c6e13f4d6e2ed47c635967259e0bba33c4cb3dfa99decb78d6e78eea0b50abefbb49531ad1ab73caef122d1882a2dbbb46e5e84b32e8bea844d50456e921d133ca448c86ba0b6da17eacaa6474fb27223a9)))
(br 155
(br 133
(br 126
(pk 8 27 0x288116594bdd18db446db5ec7b98e5d1316edc26eda0b2e6f538d4795c335b838ae84b7ab09fe7544810e312e6e33a4eef19be94c76f8777b2ba98c82a08f6a71acb97e0c4ceaae8a57efb28a19d2a621df4675075d32d826a6155498f116a4d5105448372ba3fde09f3673521a09d2b9c2c1d79f28d35ba0973a97b6aac8e2c153110d0723052195c0721a3cd4ced7d46ac5bf45a99388d11f7d3e4368fd7582762e5de94d86b290d03b78674972313c9f7bc7e5775058f7938fdf20be04330330733ad1da6a82131be2cb41773)
(br 121
(pk 7 21 0x23c8c75bd13abef8c812151132b827223c96276d192ed332e310a09e5956a77327407821f14d736d84c0bb8246b33a4bb95d4608541e681b9af2d8b79619d0f59562894d9bd666d9a2b2d1e264783482bb7501ea7734f)
(br 158
(pk 6 26 0xdb4340f46e33ae713e1f535956df2891d68895291920e7c2087d1acba76b6553796aa6f6f49bb994ff56691)
(br 116
(pk 8 32 0x1eed9706ecb45822b9aa89f3dadb67c9d33a0ab72ec6665c17745a64ba1d8f2ed58b55613465d16a3b680a6bee8d156e0aa5c2c8f2704597445128b41a204c5fddb9c5ceed310f050d616cbb3e0dd9682d4a2b9cf9ecebb36c1ba0a2242aacba2d76278f1f035765b1e093570288a4446165da61f13e09ba9860dc234ec2c4ffa33aa8268784e848fcbacacf8167e891ed8b65ae645ba5041e3d96866314c721eab6f9d2432ca912181a7b13f74d5761b562890d62a9b531333f734f)
(pk 8 28 0x15446b9c99a4460e6be9cd149fb66d83c87c7ac536b29862aead2df21a2c79bd97663b381f1f126a4301c78cbf35897098e7b18a6e3cad5a9b4d46d957e81f4cfd06997125ba11af46a6d63909da1b56606986895348d5005dc1de953fb0af026faad0f6f44c3167ee6056ac4c810facc6767c2ade32f92b9a83713efdcbdd1a93a04ba1a046706e8d0235611a4f71d258fa6da13f31c3f4784d4b5944bbe698b6aad15321fb06d04f95f2574eda89db5e088bff1826f1b2ecccb5553b9dd04e9c36e9a319d5596b42c1dc33a7b63edaece36e3e98fa48f98ea779dddd1122ee430aa2213691ea4426b0ad31304976ddbcb19d149ed0f9567d4d97e30e389e5caa66ea57ef794c9ed5164e2dbb41)))))
(br 143
(pk 8 26 0x53dd2893a4edd8b1ad451928d88281c9737fce81aa627def3be3cbaf613e7b5b11bdd558ca082e6c13f74ef2ad182bce78dec24bbb6d29e9a90e88f7790c9ebaa5dce866dc0b5b5d8ef089452b8741307f52daba5d72d35d95d5605a71f4a2ac43a07f70274e4f5db5117ea53d358874ae0a6a755daaff43baec5f84cae27c12d4da5154ecba0adc860a6a0b3abce1994a2e347a89a99edf68d2dfde2dfd4bc8d5b011f51fbde7b29bac1416f22a8be35e74d82c8d7438ca28fa0aa71f)
(br 140
(pk 9 27 0x5126cf68f688cf6edaac1dae61faa98e0fd31ede74867b0a7441c0eeac5bbe8d29938a2a502de9565a40feaaad6f8d640866a6d46e2fde716a751a8b2975132da25d31dcea987cf7bf1ec26aa12f4f2e097b691990cbb9f6f3e37ea2a6070f8a518efb5f63dbe5395fa2c135323cc644138d052ac62a6640a1b8cef7767cd7c77534a7ef07c1339d1f6fd546e5144e9acdf2fc8c6ff190cdfdf888bdcd61ef78c91a331c76bee53191893549bfee0dde745b3e1f46a3cea1311ad82274a6db056da0e77bf569021f559fb330b0b1e9875d10ebe44ae1c64b8c409fbd4c1167d1a0e04518af562d551f438d1688902ab46e6d7ac31139ef510ceda3b4437df1b81a1d077d89dcfbdc25eacbaab0395e346d9b8c97138f16df7f3a2aed956eb0ff7e8b444bf410c4fba61409b7a9da3e4435b7e4bdb8070edbe19b2e35e463af2bad1ac86f8caab6e7c07f79022da6f5a0bd82d6ff6ceb3f55627912b90c0beb417cbdcab1322506233404e2d4c220982bf46752d56e722d57e82dfacd2a5d35a8d44e83703d50b79)
(br 145
(br 126
(pk 7 20 0x33efd6d8111f5cedb5878674625fd586744d4c117ac9c6755cb9858efa0e73a6a577b28a9fbcaa08a309ccea3426fd1ad3034828c0b575a22d551147e7dbd09b811d568e779445d346b682eac5bfa57f5e5ab1313e86b3e19968d607189b667f2f5489270259bc8e0689f36704da85e865517fda13aab5e6f7d6189bda6ab737ecd)
(pk 9 27 0x4e2fd31cae4bb9d50d0cc6e2db1bd3034f62dbefaf696ce13cbe94c17707db68a8c8bf231f8ee7b0cc2b1bb3a469ac1f918bc64eaf4989c08afadd5d87f358788f0984e16cb866b98c412f1e6a02e3f9d0448e554f2ac4b2e8b2a5b4efbb608e772fe98de5f74db3527a9b5f627de8f6ddb0f0a2265464de2f9af7d58dea25367587817773a51315d8bc6b193d8ce0fa478a8efb749d87867b653cdaf56f4d5c0bec6bc9ede8b1b7541bbce4336e08668b32150cf54c433e30d609e6db9975973511a6898d14d5769a436f49d165cc278fb309e4ede4d29dce0976aa9a64272f078ba268b58e43caeaa8958bec5ee697ad670dabdf8f60bfba0bfba3ef7bd74c9b273c6868b02da954bd7623ee8bcc9466b2e15839f027c9ee97456aa0a6a3ddc6e7464bb4d685346a256d194795eea889cce95035139b65c644f74d7bde3fa591e1baecdb4f4dfd))
(pk 9 27 0x1764daab7e660a5a430775d837352ebdbaa19bde55df2244ea5a3d4d735a559b26952ec24e5437b1ea5e1347c107cfa1eeed4ca5c129ad395ed35ef791ab9aad6e0a6bf7ca6110cdbcb696e378f8a297e1d817ceacbb8fa4897b0eab70b3da4bbbb9567517e19b7c8e3e93da276c5bc6fa85f9cb4c27d4c9e639683f175b5f55bd5cf968959bdcf60ad4cb43ba4d80fbb53052d0ab12b5ea2d44cd829eb6a5489e05049b05a188787c4d6c2e74cebc122def47d2e63b9ae5829d556358b68fe8cbaa91139966b5122669ef759334e309dd42747ad32d733ac140b6a43410a7131e5ae757394e08777b17e5bfaca773219eb9af79ab7826311be98cde435d373a4e8ebc330e33bae6793dacc268257204db51352729db46dbd8f6ae7b4f2088897ba64eada27cef9a4153051dc9d46eb689f1d19c82b720955cc82d42a144dab91478f2ebbe531ecd61993a1d06e75479de0e139456d8f97303dd862f79eeeff52ed31cea27c1da2e53c86613f34ce8ebc3dc1a6538f35055bbf)))))
(br 133
(pk 6 21 0x1f6f71fa8863bf2796c145b822a75536a8f4917685eecb1389a77c5f8fa35902cbdd156fde692f1b5e5b7cbf4c875340e79)
(br 140
(pk 6 24 0x35065ddef76463eba841b836c7b7eb29bde662cba09d405f98b7b1e85fa64920efb153c827347e1d)
(br 163
(br 143
(pk 8 23 0x47268d5d3c926265dbd9dea5a9bd7974bf2b904661e51cfa41185f5660fa3c4c8961dd88fd7a9ae9e42f2fc463305dcbb0b8c90cf2cb17e57cb84113925dbc71ae56591c1d7923cbf2b9364704e2d19de3c8bf045ef4c2fee9885e798dc470c84e2d6c2f17eb35d23098668d7bb5d16e5196fd776e58a3d74163e90cdbe8dd6e9b45d52ec21ddbd82da8478391e8d6f2610e3c4d1baa9a88605aa83b5d3677bd88d16bbfd00bb8397ed536779ce37be92ee0ec38de32695b51b926ea4eb8121ae974bf5bb3a4981d5c2fd6617d51e44e34a6075b9aada77bf516d74d8ba9)
(br 120
(pk 3 5 0x14c0edfaaa440779)
(br 113
(pk 5 18 0x176472f598f7e67967cb3a789ed782cb6cb7ac65737e84c825b6a8b)
(br 134
(pk 8 25 0xaa3d4f7c5f95d5653559f94d19dedeece43c3f11b040e2a07a4ae7be03c7982b99af310fa67345ab67bb5c6fdec49638f6545cf5bbb8a67f057359a24796bdb6172ddb88d27b619eb3c82d56fb0391d509bf443c3da819302d06999d3f6ac3fb6973e56f423fd728aacc4cbb1aaaa4bb08eecf7b9b5ff5054b5509d88b616dec1e133aa4c3e6bd6e79058bf1de98e571ee4d1aac116a2766f8167edebd65ce63a24d4ab7856696de67ade5aefd0156f6bcfd66d7824117099fb62dbcb36cf327c3afb9973cb5d20a37ac1f2f08ce527e4c2cde9cbb6f202ef3aee0512f77e9ee07dcc5ee51e7b661ef44766f5d30d783b2607a0b5d4d1acdb6e56f522f78f47)
(pk 8 24 0x11b7b5cc30f3345d1adf83f75bd0ba666f3951c475335749adb328b1bc3246f7a3aea2c11a6fb7ad968b03a251c83be5711e2208bc82f5cd1d7516bb1f1bd2cd734717c10388f9623a907f983253049a799337f2c3e4da61ff33bcaeab2d03a4a3877435d03d667e2764d3f827907cdeaae6a4a2c651cb345e5c88f36e2e8fc79be8f5cc439bfa6f47ee567d16b6aa0d7a30acd17a22b9916f2de9fb76df8545c9bb346a94958a76df1301c1f2bacd87b5c113ca96f8c9072d54b61321859fa23bcb5)))))
(pk 6 27 0x27921f7ea340e79c4e7b932dc4eec8e8dd08845c1fb2bec9d02da9bc6a8c429e355b5ccf22a11daeaa3cc5a117a972b93cde1f03b2f743ce5cf6ab343af3)))))))))))
(br 112
(br 114
(br 136
(pk 8 36 0x2618d7d3674eb8f45f09a6e0117a371f46274967275333a8ce0d20cbb05189ca6693565767c0ec27f990e9cb3e572749e0b368d493a81c36ab21eb115168fae8f564bffa57b89fced3884d9f3f9db3b6f8b4b259fb67cbe86aeb781a2cc1d701bf8df4e41b108d8c02cf81d747b361fef4b5c1fe8c6878c37695ee22f90c6fe2c292397f00a9d379d9f6276652cc661a8964972cc6e01276fe870ebed434b53758882dff62f2ce579da17957ef28fd632b12736e292a72bc5cfd4db5cc6a4fb31d5)
(br 126
(pk 6 34 0x520df6afacf9da9981ce93aa3545561f492f94a147396f8c4b4af7f9aa6b8acac4fbd7379ae5f213fb8b7f0aa9852987953b)
(br 101
(pk 7 24 0x5261abc8dbe3d055d57d2759f2d21a9611f4ee4736b8bd740d7d6452846a9e1863a8e2d6b94a97651ff4e4f5db3e391d23bf82abf347fd97880fec7db262b7ac0f061f13f3692df2fb3e04952b85456e57ad9f720c7b1c5fa594bb294b3a8e69baad45bec50f8aa497c9fae43dd80c6bfe5778c56072f93bc46b9fc19910a963)
(br 91
(pk 8 34 0x1360e64a75ff57826fe1ed4ffd377ad7ca69c65fedd0b44c15eb3b573d88a53c3f94a5b2894bfbe2b14d504c4f2bd654afd15d904b4f1f0427a1a5f41914d2952ced15b79fa5153ae515db94f458a54d5d9a84daeabf6250c34a7fbadf53a96c57aced12cd491591a3c79ddc824362f7f8cee54693cf7d4a7b37a22b81355546e67423fd9355adc140a3a7f0cd395c32abbb3fcff73be39070220928a3b89f2baed6e0aab393fada5f1f02a394b18a61d0fa3f1)
(pk 9 34 0x108fd086c57a54c737673a6962de9661abea6d44a2b144fa6f6252e691f1126ff62b2e8990e126d669e9554b39fea59ca88c409bb58eb9654b03038bc64629aaa72b11fb854b3951038ad8a066196aaa527d94fb3f92ac4625a8e5798cb293767740f7ac56769d2941257a0814b2dd6aa597d24b4354b761318ea816c40911eed747cb32cee987844218d1eca8c33909da250bfe59c83ae4daecc3748d2609b50fa6e072bcb5247fb12f81fe8178d82296c89669669b9df12e8d455a35cbde0893c64be1f0eb95454f2d04e97ac1a4ab0757d06c7b341bc53f8ad299f4213550f75ca5b3e421f18a8d94c6a482925b4e065a7a0ffaeac6ca897545052829bad989f4fab291ed1ccb5b94a45c8a66cb39309b4ed297d3d65f6ac4672cef38eb416b8326fadc69659d381a32768acc68f6f)))))
(br 126
(br 143
(pk 8 27 0x14d976d46b14da25167b72a4d11438c46c080e7a82ab5ba343a0a7101da68c75b8916166d31dca7129269274635f4e921eda297b1e86257ba08f5fed7c525969a220f2e97d27560c5f2ac360ec8514c43a4eaac7a0a4703a2410c41ae91d1aa2fe2f9657fdf0bff6170c51d24ed11c5b947c058b395f626df3b43e295f191ea5129efc4fe7ad12a336063e895caf7fb0c97c3efb9201c5a98b94dc47dd7ff)
(pk 9 40 0x252d13e914cd2686874ea7f2b8f725eb17adc8e87594568b296dea42d4a64458aa53fbe525a86584cb4aaca91528c7adf592ce03dd10355f464e49d1552218b8ce15ab4dfecc3438d7ad05dfdef14b54581deb6fafacbe75c4614729584c2a8d123396829dab2927f21e8baa2f8f9f25f4890f379ca481aaa7681e2b72a76892545ff8720baf9160eb7493aacaa59f59499670fb7dfeaf1be6cb29295fc41d15f165a595ebe51eb5cde72355f2c838ce574dfb9f60c14b2c477dcdd703c9312df51597294bf77ac47b14ec171335035f5940344b5ff552764d5552e4e8054c553bf766d30c75b2d2209a903c8647192bacacfa512b3eed04c2e5614c8bfc75adc1464d43e5adf03d2606897292a762a76b7a6d3c23af9fc0e17c363d47e203f917c5d44026ea93ae06b3eff4edeb15a2526aa2a435ffb28e101a2ec93b038296a6a4447fb7f90f19cfe4ed5e0ff11160d35c6c965da44624df2a9b6f14b378ab090c568b30d7c6703969fc2bca9c8b81a9f3))
(br 102
(br 155
(pk 8 28 0x4f02abeff8ce33681e7b63bb18c40f1179cc5586eec1c8906dfeb74cd8fec89df80bef6472a2b6189cfe8c67ef16ff0862fbba155f16e682a9a3639dfa0aecbbf7a92dd74f61f3f81eff2fb8a10a963228fba4f0faed1a721d6fc5b33a921eb2b37f89feea58f71c79a9f1219d53fa2f056ec59ef04f1f89fb8433af6394e8559646f130dfe8b5a2d9b3fcbf1635429776e0d9aacd332f81c0df60a72ea3aa05846ab62dd163a653154f69ba643b5f74b4bae39d45f7f07a57eebddfa57acc6cb3c3cfd3f8f94b4d6a53429ba0ac98defa7)
(pk 9 26 0xbe0d83a0d22a27f42171fe9ca4af1ab182ee505f2bb4ec170754e5b44625220a8b3dd8ca58afbb489ca9fd0b1daf05625b48a885d7d7653346bbf14818a5745d3b52c063e1d7ca89128ffd3ddc968914672f7616b96a8b18c6a2d7f318c2875076423f38229ad8180d4aeb0a1ab376299a233f57d5ff616b194d343e1b5d6f9c871ee9cbf69c5d9272f7b0f1881b3b0e63a5df70ae08b4f76253b54583e5ebe0a1fd4dd855dd4d04afaede625def7d8bcd506c82e1addfe8bd055e541f037765f03150fb0de6152f7eae9750f153f7499196d6e177d8fbf715bb29ad0f94f745dc3fa2fbf48d34b6dfbee881ff7999fa41f719c2e745275bf557da879ef0a598b29dae46f79690f7cbec156e1b3ff99ee21ac8638ad3bcd44befb18a096abc5e394d064d5d0bf122c1fa76b9d2fb0ea8a35ef230541422bc7bbb4f222e5278e7e4878ce17a1150a8b8b6d41fe216c18a5f17caab0b7e9a88c6ec06145a6a42069b61fd63ff))
(br 156
(pk 8 26 0x20af91ebb3020955635b81d3a6e5540e7f17eb349034985daf744a860e850b6ee6ef702ebe08a0a8b7e92f1a350e0930cd48c3a7f4257897885f2133fe25df59087aeafa06e549aaae81c2a96694c147d3b4e40e694c17da8be5be1b5ba1caf7eac9d4b20e3fdd7f98fccba17fb599aa4d626bc4535ebea76f59da2b2cc7aaafb88a686ca3addb7e11a36727f1587544b54b7c0d29e6fba588e54e2467ff77f82ae3227da3274f683a1288976e4c36f9457dfe523a8b78bfd2adc0ed3713f9e34eb7dfe4a0c5a03bb325159f9897dcbb29efa345fa4cfe9259aedc92ee7fa04ffb712b8e09190aa351aa1942c65e17dfdc48ceaa2071131e39a6c72b68ddafc7d01d7ca31126fdaa95edfa512a13dffcd4c6f7e1)
(br 143
(pk 6 24 0x69eff0372b5cbc670bf7c0f0bd1abe9f75c69b85ee3666fee9da0bd660283113ec5cbab2ce9beff2b00f8a382d3137063cb62f99)
(br 174
(br 72
(pk 8 40 0xa5fbb7e5a199ec860edd9cc348bdeff57d03d296712b7a4919dab36b91c6fedaaaa5f69d85fbb26f97e904958ca75d1701894c959fef752e310552c92c110b91cd1f704fb3243057e9bd77cc2f997f81dbf7b92abcf32937dd976035124d1aefcd650b935492b7e25f72bcbcd779bdf08656c4895d114a5dd98c6cb37bcc55fdfec2fd15c5c8948abc88852cc75bdc940eff79af84bfe52c195c33490aaaacee9cb967b8b817554db7eff06935ba38f4f)
(pk 9 29 0x7bb953b7ad16b349a485fb5230f97dbf5d0b93b3b59f353dd6ac524fe37f7736937985c8921af94c178887c0ef37f9fc3b2ccc67d95aa44c8a78bb632b18cafddc5f0bd8cdedfaa89e95162b5218d1bfde6df9918c914ab62cd28d7dd248cb6ff197997e6a9c4f26a52daa94a2cc6fdc2fb23b94a4aecb03a76937c94e8d66be6a79bf966ed4d8cb46c62b5d846be9335559fd3b7c949792967bf37f8461df2d594548d1643d767f7bdf6472531fb9eeb7042791ccebd60ee9bbbac76fc865b03a4516b3255d1594d22525e416f57893159744a2b45cc72e313ca49419fc5225f7aa171b183c1f694af2e32f89e0cc6820f0776d9c43f79638b825bac2fd039fd55ae637bc9707722cb5d86f8bbfe9563b3f4cfed73191c5c62325cba716f8efd5b9bf57975bf7bd4aece50615aa17320c694af0aafd32f2dc787b299ac2f31b))
(pk 9 30 0x513dd1a7652ff30463920fefae71ccd4114d31f1251cd668b5baaa6a4d253335bb6fcbcde0aba41c2257ba785dfaa70a751558c39253ff8bc8e6be4d7c3041f4f13eebf4b6238b8aca72a59a524b1aa88e2cd57c6ba781e1af356fff05fa922b550ba2dc6c88eb22fcd4edeb3b56e2f99d11158b66c5e2fa7aeb7e27a52d85d55fa640baf934ac5e43c6772aca6f0e327417473a81c3aa71fbae935ba2d045eb288ede8c94b6bb6fcc6a42f95257fb7ef37b997668b6113cad373cc5abe5e416f2db8a9d5e26e96172533ef70eebe0c5f7689fae79d5658f5e9789c4be339daf7550bd32cd4f087ffb8fea40c2a953c67719a29ffca77f21984ee579681893355ced1ef894c29fea72da59c6ec5412b737192591948bbd7f3821f62b4d6682632cfdc04f3e24335c2aec43f594b1765aac45164d717985c4a6f154f13d8cac6c08c0f633da5790f58e070323bdd9625e2df4ed66a7592db086c160d38f)))))))
(br 102
(br 171
(br 135
(br 158
(pk 9 30 0x1d7a66bb12eb34118b3dee0961fbe42efe3f85353df5ee073cefe46530a1397ad3ccd77f1d298f6a71b0519c8ce43e4edfd45f65a7d959b3edbe172053b0556ba2c68376e297157e59cd4628da617fbb3c16b4360adf0eaad6fca2ccd56ebb053f008573c010fdec1938c8121e9b7ba36abdd3acf3da720973a2fca7ef0e6a38a930c54db6cbb9a428660afd9c94552c1cfe0582a308dc93e5f118ab3da8f4c6aaaec8786c733b6fa6d6f847bc5b3c6ad09d1c850d89d056a059b7aca87e25ea8310bb604ba2046ec79ca9cbd856df08549c5b3a3554ce15df55825c87b6b72d139ccccf7824c2b4f6a6ab5bad82ab40e1b6bf04bce617b6da661d46aac4e33ade9c5bee94152f0be467bc6cbc0f05bd82f230d89ded1aed6582f2be7076a836fe30c3313e7f04b79ced052346aa8ae130f0a93eb8f69993a27cfe5a1f49918be9274699ebe07adcab49b4fb49c2c04b71382b3de63e918052602caa7756b33fcd94c3f959b52eb726ded1a2b3b4bef9728bf1)
(br 146
(pk 8 24 0x28ccc0247c91aee4a73f7dad05ca8b428bffa558d03a150816ec720a5aee30c71dd760d96d13de3a61a35566cf9e2c23de1fbae14690dc4c3f633802c3c22fc568d7bbf4e5f6a2d540a552fdda87715a015f8daec0ef7a1f0f2a35365417f84e4ee1d4aa983b1d35f945a201c2b8a88bf2d998860153408395a569c1d2f4a26dc85f4c1daa2d8d15215d82b8b0a330a3431c437eb08a9ed11f6745854bd129ba084b2e0050f84b39b17fef13a934cceacba4b883c87a72be9ca7bd9e145986e2aaf5b5c8d4e558fa42cfd2a7297d33de7ea354ef58ad35beb9d3b3e6d0093dbe1102cf7fda7323566a6f92327825b88a805e38c429fabe096cf0ddb5)
(pk 9 32 0xf7027e4c188dfd8554b64a204ab144bc4354a621f136e649e65e160bd2a4a4c0de68b0764b82b5b6d86d8af74dc1db887d68972e156289f4ccfe9343a8bcc8c3e4279a9c775548830ba6ef76db8a484825c2c542ab6e7537008171a6058a0ec091b0c7711887c7365edd04752d230f81a4bdab707d69863ba0a5f49d6349d4e40744728d4a3db50a92838f73b49be5be5e17a11ae2a9c2e728538b94b5f2076bb7d33498c524e8a5148d4e6a36fd0b7721b4b86989b4791fc418a2f28c49b7b425a5ea9ef0962add4a9e38c70894247bb749309248dec2ed54e10294d44edf7c85ca2c680d376da9d4b2db9412cd586c716c7dfd26e88309d643234a0ba9a8cef779c5eb313a50bb5c25d970bb5edc6292e492057fc63c547b4a0955395146a9dfa071f07dfeec6a61931023161e4e92a89189f24c2596cf6538ea2ca9683f5493174165def3f8543b249ca5f59699bccb4a2a0825caa77eb096c2f4dc58abe32d282acd8a82f7030ab52114e8a2b4935d691e4d2be217f1080a4cb3bf4b6174f)))
(br 140
(br 133
(pk 8 36 0x5d0ba9699d526924de1c37faa2c3c2fdd13e09499d41cc3145ab2dafe1ecd5268d3fb94dacd2669fbaeb253828b75439a29d1563b0f517c90f4ed4b3b42a9d034ab9b863825afd3316b530c4fa4a4c2b74bb369a3aebe78bec3cfea29b678fdb6b3836a693469d51e875df72cf9875fd03524d5169bb14c0bccc32ced77b97636dc2d14c16074a379e27d26927b5b90f79d96094dbcd8798659d6462a21d7b52fbdd5e092d7d45ca3298a863abe8c54b6b8f7ef29cd5d469feec27c7e9b514dc956ee74c0a0a2c8def46aca1)
(pk 9 25 0x490be4716b445ad5f728f045337e93a6e2d1f5b856eccf7bd7652dca35a8098bba07e9db918a22df3aabd744fe713b0b417f127ce5abaf5d1f90d9eb39a5d175042e2a4657af9f9a9e5fa8f5be594d965f4d30f4cd967b5ef30c4fe75d189fd1ecff70b504a8a67552c4ee4d5053b04ade2ca6cf3a8256e769fbdd2974f2827f424599e2fd8a7b13e0b0d822888ce1765ad22d2bcc180c1792068c41736eed1679034dc7c927d07e964386d4ee80b429d1cbf8e47216d5c9181c31ce90d9ed62a0a3c672754cf254795a39458a986605be9be7927de8d57d0e4fec55345827f5ee7b4ecc313b7c856e94279af39b06b34f2fe0fdffcec904399249a2274dcf6f39247d7cfd7a4fe4901a53924cf3cf6498724a7427753fafa36e94e6c7921fee533f83087b8d9e8ccf73af39caacfe8d41036a351ae7d914b5f0090858999189d4d44f4a45beb2be3cb0d9688a7b4d81f991ea67a44e6a5d9b9d2f701b04122cad3ae787ca9334935b71a9fc12eec536a8a998a805af5f26e3e18e05bfa6cb4d49c613dd79d765da607558ff879bfee8d5b81cdd7))
(br 143
(pk 9 30 0x184d5337b8cf6a3d2616b46246b66d7493fa6e235450a5ba6e16514f1fd4473360af3902b36b831f4b37b99e8d479fd6f13c4df9a8f8fe35c7e24747ae9912a6b71b4905ae8fa0a7301d067bb0b53c8fb129ba341126e15220b10dfc897b0fba45113daa459efd893c87566be0f3bf4a6b9e47cbe47c93942c2f6a0da3d0c49b94dbf9360590f89afc1b14060ba64d8da8a4849010b72bdc0f6fd4da91e7201f39ae3c86d29aa8b026bafdd1aa78a2a6ce2d70b43525be6a6fd3c2939366a532f01b92fa313c1bb75305b2558ab39bc87d0a5b00fdf9e7de12329b95112a79efb2679ef399374da8f3a58699f244f390517bf8d57e09ca0ec9a661bf794a3ba6cd5673903a6e9b3b54b6b96f0985ae9b9afe809554a7b836fdaf1a71f59367d78e146b44f7c903c6bbcaf8ed7f1e6e82579234185271ca333c9db201fbc7d39076933f89cbe4722488f94ba34f6a46dc5f355d391387d64be2c3a75d24e4958456aadf924bc0f21d7c065f9302d9075fcfbb70925f794ccbd1edf81e4aeee8b46b9d52cfe0a4cdcbf64e3949a23f73d12d96273d8ac3eb7390be9b503fc47f6797)
(br 136
(pk 7 23 0x9c467b3972827b13cfd8a0b0dbf81d960dc590d7c4f179c8301dbae94dca435518a4d36bab72787f7d1ac26b8fec9ae142d1b614d82be5ae060dd946e78513b9258975d7b8c40c8325ebc0eab46bfb0adc159ea6fb9a029b6f2b34943a6caf0583f4c9ca5e2cbecf0df1)
(br 114
(pk 7 40 0x1f95ab00a54ea4ea6688a57a46728cdd967b4ecaadd1144e67bb4e9275330abaaac628dadd44d55e17087e15b2dc289f1acdc1ddf3d81ce8bfa4dbf821f87f47e7b13eb73f958159e5a3e9ecaf0bbe4fe43c6765f133ec9f7e70ac07139519c27e2f39fc4f9ed456dbb389791a180e4ae11b13e7b17acb7c8dc4fea286bea6069349034b3aa93cfb35d7)
(br 134
(pk 8 26 0x30bdf84e7044e871882593a5a721f4cd2692068033f11b53a8bb2a06792eda9d4b49c0d44ac9da17dfa1aaf30d1112f615c21a95271a89d3a092e9efcc3050d28ab1d68ab2a5ac330a1e15fb4a1fbf837fa7d9a291be5d9db6a7ae13a243e872058a0ece5226a7dfb9bf846b45d9d1ea64a394a9d6cf5f209aebe4963f2bcfb4aa60ac1bb3e7f4821b44aebd4b3a9a9381958f9d747bf4fb4a3f530bb6dbf03cb36dae3507543a955985)
(br 95
(pk 0 0 0x0)
(br 146
(br 120
(pk 7 21 0x12beca97c81fd55a4aecaf49ae856881df79ccd8b6345ff94d137fbaa26d283164b9b8f07f54f79f6b75d77647526d6d98752a2529cd86614af222be154bb894bf395aa3c07d9aea68af17557cf10af1b2ce5f354d4cd2692896bab32f)
(br 100
(pk 8 28 0x7ae313d20dad07f8412d560bcb64c28c59e483a7524daa4af986768d5d0d57d64a8b258fead878c4c32faa8660700a350e438a97e1d5d4a01aed332bc750d57d72ae9daa5c057b9daaac2895d93a99804335de54a72cef893b9b1697e8b56b879182a458a9339d9987d060375026ea3433009c9f2b42d86d8a5a91afa72934cdda352315f836af127c4eaba6a8dbb10ff70b622cd84e8bf21e86a76af3f08de3f14917e07a229d5561d2bd269b2a0e36bd1177ef536b81dceb6ce43af95103cb7082fd5f544f486d563b50d5b3ac7e51d41e059b8ed6a893967699804332762d8350d9b185e8a7e3a5cbee15fcb752814b47d037b8fc5f90f28953ad9fd)
(pk 8 29 0xabba024a851dcf22d16951b43bed29c925a9bdcb38d426ba563a1acd443a9996886a25a09b7deb1ce5eeba8636ab437f458e861d5daad3333becf6a9a515f2647364d8193e44a1e02ed9ed43bdc8ce54cb3baa48540cc3c42e6157a4894fc2bd9c4bf686a8c136d74369a6a99a8b7df29da1c8d36fb49a49ed2ce2be9afe9cb6e24fb43c7ea53f12d3434ac076278aed263e91ae9d5452454bc219510c6a74513eabf70c7c3c35c26243c56a259fe8153a8d1f40ec80c75087c360b9db2592fcb207f2ba61719a3e919cb6f5c51822f255f1656929ae811aaf9d21d4db8d5)))
(pk 9 31 0x52f8fcf6baf27f4959a6d1a7299adcaf512d57d7d9e915105c829565fbaa29b3d8f4d9adcfe43ca31294077b355f302f789f3aa4cb5ddd253603abd1a1c6c3c9c6a27a412ab055bace5c31391cc786231cc08e6355a5f534381c97717ef77cfe80a74bc96a8a96929b7ea24e75c415378e8f5b953aa2487bd6a59e959f110ed4b613f6482f61b0549a481d03d97a6927ad5e1b0f757d35929fbd24d44bc511399cafe417dd98fd6b86c4b95a443a7dd9a4d7d7514f95f60ec4fa49ed26618fd12998af5b412ce03fdd66090db5cfee41ffdf67e47fa22dc15292eea27f7b84fd9310a9031abb76014a8156a53da9925aa89f5994c9721edf2cebb357cb5c150a7f2740ab4f6ab640bc4312d5d16deeff12930fed5b6bab34d9cd137e4adc714a7b44aec4fb1566df7c9677b9ac6cd2c95e4303b5debcfe9b5db8a3)))))))))
(br 155
(br 135
(br 151
(pk 7 19 0x5ecea997863a2ceae7415cd29d90f30c4eed1dc3a1661416059bbb7da87678bccda61baa667bab5b80215e3458e95f78122ce6058f2740f4ccbbb73a9de13adc5e166db0cb4180b76d4cf444b6b313e1)
(br 146
(pk 9 30 0xaded1a8f61e5f03856d14d54461d3aec5f4d512ab1c99bb4b1e6ea90c729d47f4dafd4ea586ffbd87d3067c3f5fd529a6ea5d8e6ffb937c084db0f59bdd125f4fec2a17c458894e867d959e3f3a0c7198554d7c33a36a282b4dbdea5d553b2e3f4121945702fb72178494efb0653a6e2b00b0c6194e54b63f4dc59c09daa59451f99d3a8a80a5433e5fd5a7dbed1555204e43a752cc3a5e3da6e69361dbbb1559370975361ebb17e72a886c629ae43a54810cc2bf29d8e42e6921e155db94b688a5f49e97da19f024c75da960143acd4e1983a76204b15a9a430afd37d3b41a487866702433758e5f4a76db7db1a102731b36629c9e3bdabb4ccf69b53618bb2a8f4d445122b73481d3676b0f2121e8daa1505a6f56058b1eca8da1d4512bb47b6cb6c3c56999dea6d17e18e0a8d59874330ad5a6d3b207f42d8e5ed61e438d8542568b8c31c332053b5994f6cfc0dd2ce555952da1c628d17e0ad439535ed3daad76778f69cd2fa4d0a1d2a19efe1)
(pk 7 29 0x134a60b62acd694da94f7d0e29ad5b4777ebdd0edf5b2a738dafc3b76ab0f818615b343e06ab5d852eedc9ecb00f1afb4bc361cadaa27b0ccc1ccdc2156995588193c856e72df658751b94553aacab33f72fbd8f74ce9a8aaccb1b598acc330fd97f6c351f5e396ddb7c0c9e61baa2c8d2d9b)))
(br 153
(br 111
(pk 5 20 0x33aa79e87038051e77d0f8540e5149de7179bfb37dad5916bcadc1b6a2dbaa7)
(br 119
(pk 6 19 0x166721b205560ce5f90278e8acc8f3d981158fa2fcb467745b77adc5a3e09d496aed6e4f22de5a99eba270ead3b4ab2cf65f493c810fa8af8ef53cccc2eadf0359)
(pk 9 46 0x39795d27699e9059de1b0add854d57640866772e90de72d8f0bbdfb965c770cd7452d436f38bdec1dce4ac7e2fc3a1b01e2de7439debe2d9e7ec24bba3da9ad5a9bddbd64329bd145a362b45939773316ba8e3ce4b09e224e866baf4177d049cbe38e5a69e39cda78eab1258dba4ef438ba01ee4efbb275b0e5abba5f974df8addb51747b5c83b0f3a93a1986fec47dd4dc3640ed8546a2fde92d9de750b1ca0349520575e4e06bd62fe9bede410236ab3d9aa76757774143bc72a09d2282549e7496c6b4c16e4ef5f1f654742993efcd5f6520697ecf08c20717e5f0cd337dd58bcea24b1f9ef7eb31e3b810ad7f943abab30cd6e78baf39abbb8a50d661d2f82c36c5206ac9d092ce92a52b5f6675b878d5656e93b44bb53511f00d5da7a2df6338310c7e6ab72fb2c56f3a2d3b13ef822316e43e2719d8a089ecef0dad61a70fc1b1f6dd0e9d6af0977f62057c67278187d66a2a7b22ed7478c6758b2cefa18e8900866fbbaa45f564f2ac6db64eadd9e138b69eba4e866530761eb4295b511f09f7c0d66a79b)))
(br 159
(br 134
(pk 5 19 0x6c772ae4720d78d33435666aab4dcc2fea2cb6facb3c0dee1f)
(pk 9 37 0xe51efd11e872d2af49ca3c7d17e6193a5a313add1c8e6ed3439394dd2061f6f85d7b9c2cb030fc11c8e9de3558f44722b9a20e17f1ca274ec02558a7f65d38f49ad5075561a7e94d98ed338b4fe514eaaa9b94f9c4dd4c0d0ab904a694d391eab4d072d974ad22827e612975508554d47b16ea91228fba7490a6e159859745ab3550778cf6753a477410e905a9a1c5f9ef0a08f735ca666a1d0fa8aac05fb907ba999e479a2ab7bc2b75168abd975a8367b3caae6e3982f3acc3a1f52617781fd84eba1e4b5eba6e40d0e1d0faab7c368890c8483848337489de7f8b149743618efb53350f8c481039681b7d0e7793a89788713af61b629d28dc3adf13af25b54ef4d79d0454ffee0a2bf46ceb747e53ad7b9fc3a74a0b7cef0fd90a836cba09e47eb15d59a9d1e72b565be998a76a03874730e8f5d29e994ee51b58ea2b4e51fd916b7c3a7a436889d20c7fb51595d7b06d3b5475060e8dfa73b5cd2b1ce958a88742a0eb62c1f60dbea355ed33422d4450e5ed4e77a6866971be857ebaf5bed89a957ed1cb566e823c75b1643f71160e8da89e3873d29ba9acd392dee33ac75ab23e9ec0ff46afdabcf))
(br 165
(pk 8 33 0x3dce5394ddd1c7e3176282a59e9448e3a048b88a4322f7e68a7db67ee55ba37f6206aa91a849d4459b9caaae90a2d9cec5a7145dd4d22011d1cdb607a767299a1d57fadfaaaecd90eab6193b2b26eaa4965b4451596a2cff3cef2edba88364e7106d6acd336faadbf4dadd753b30d443e779c979ca21ba792d8ce9dac5e76f9bfbf751ee5a7a4c355e79a2b81218051e33a6c3a2b6d96cf22765fd83a4497ac76fa8bed5b5c0aacc321a662b4db7f342fcb544ef5581d4d1ab2e54ec9d439c92590f7da6e75551789c2c5ae5702075bb7cc33c8a64e5bbf559de75212d9bfb2139fb2c56fd4f035f753a1d43a3728aab0f9567e619ee9b35fb65b5522fd414ed620782cef7bc33cdcf7f3956ea27a7)
(br 180
(br 222
(pk 8 29 0xbb6fd1bb5f8250ec573ab312e8d710ebc566d5b5fa9b14e76daa6d02b08e30fa9d2cd9e40f146e2975ba2adc708cef79d4baa51b9d3fa21f09f9e5ee025725a10817512fe3865dc2b72c3c92de3a9bd976c2e24e8e985de29b708d619a776bf5b8973bcf68733c225d7ed980a115b9de62f7a09674ce978ed418e1357ba37710e859fbd0ea64ea970e85cf38c69ec3edd17d91d54d1a9e3f6e94aad360b3cbdd87bde77d38c284eaf76fd4fbe3c89e2e4bbaa68b5de1179d41624da4edd521f99c2b45967fa2f58a6d1b9e2770f33c9d0acdd3966a7b23beaea6fdc0905293d8e912293d9df574e9338eb4edfd52c459dbef57e82ba0b19f8ad)
(br 242
(pk 9 24 0x3da1cf2088668d29b53c7df3f8ce077d9661db21e3bcdb556e473fa076ca1077d8d7e90e15594d49fee85a9e2da67f65bce8b5df704f66f7559fde39de5a3ffbf888dfdc7efd150ea6ca4ea6a3df666750d237a5cb68e94ca8a686f2f15a2db9c78e1d0ac29b3d9a9cb6d4c7171d59ef7255dd3c7dfcf13d84f1c14ef79d367bbb5d46e7bdc8cea942ee5dd3409740a7f12e8df09deab1f9ca1a534f1e7dcbbbf1ae794f7e683f70a6d6ace7bce35e4e42095b9fd56df4d0ceab7926fde9c139feeb7ccf7113cd6fccf61b267b0257d7e8ac9ecf21592c9fd98445b3fd9b16774e51b9d5761d19d37f6125b95959a6cbb350e3b83b6faec27e2fbab13d7627bfb3fdf6ce53a902db7daac0e2d5904dd93dbe71cd5356e2ca06e8b6ccb2846ddd7f2ef9cbbc442ab78ef79defb3f9aa1dbe4f270b)
(br 252
(pk 9 27 0x3ca68fe430d2745e6e31efb2a2fb7e825945cf33c849d7ea0482a49a40b0dd9ee4dbfd7d0ee1d80e79e6bef3fa1cf277d78e15fa4ef11e5d40884e8e9ca78f6d5368fc92fde72ae4b38d983b51cf43b2d4eb48690d7155a359edf9af61e4ff0d02efc9ebb3a90d408ebbe0cdab91ce9cc112d21ba04ef139badfb5f8e9493a49667f8ea22f53ad1f484220441cef2ed902d58177c088fa2fbb11ae5452c9eee227617eaec92d6aeb368494b9afc22a74d6f876396a5b4161cc4cf3dedfa37b24382417cc708dd2ca7976f685dcf7bf9eedf82925a1776bf28a4e9df4ea7d0229a0a621dd77be279efa4579e7ed165ae99e4f276cd4e7b43ad1473d1e1d80976fab9c62a202373b7eb40af67f65bbf6c16cde789d878bd540e28dd2d5daabed6384ea5d9ae267a136dfdbe4f16d399e4fb21633eda19cd5362f5206acd87a35c4810ee6ab3ba5d9a1d09f7c0e421fa173ec856b2aa9adf03bdebb02f674f14b27293c85f67ec2d0a4e9a89d66cb4d27aefb91a753bd659ef7d3d3)
(br 272
(br 114
(pk 6 23 0x15a1e7aad0e77bdedf52e0ab711a12ee6eadd62815d9fccf5d8bd1a424fb20fecc1cb151aa58d310dd22d588ea69369c5a4dd9f12ddc4bad5b6fb439ca222f6f8754e7f27)
(pk 9 27 0x1c51b738e30cd6b7f5f81d64ef3d8b43a769aa889dbfbf28a3eb09bf3452f85fc0473d767f522d03b937d0804bb6a6844a5dfd9b40e122df5e46a04551efdd6b7c5b7385bbf550ebabf45e3f56f130a10f2b5497734c26a87593a90dd38bdc240a0f4cb6aecfe7209146372742adcf675204b70ec3aad0cfbeb2fd1aa9a60740e7bcf205669a27353ff1006e79fa3a275adf38dce727f79fdc1cd350e09cf30aad33f8bb04aae781cf6b74d599a9ff893c51391f4aa9cda4215dd2c827f73dc7569fc35e054bcefd16f186b3a434f702f1bb6f90d7526b938bfae9e41d9eeac4dcf5926d33cd388dba26d4ad1750d57b8115b38b5de29f5e29a646a9b9d205443aa70eca29665bc4ba7d0220e7103a99df34bb565b411b2715519cd5ee42e74c09de091f4bd6824f6fc0e0a536e2deaef93477aef1bb31015e5faf5e0243ecdb330a3503742d729e174a98a1777bc9e752dfb1cada842e3df0765d29a659d93ece4861cbab355a6cd885bf37f37dc3d7a9aadc7ba79a71096aacbc42752d05e22cb88e9afe897502a616ad9fc72e7df3de854e059b9e599d414f69a1552ba27bbdb))
(br 114
(pk 6 18 0x16207fd5dbc762d593d6e74954756642513f0269dbe7f33ec89d5ab39e25d4edf17bde6a0721393fadc150c2d3543e22ec68bc85fa72436f8754e7f27)
(pk 9 26 0x5abb52e7e93ca5dd039094d99636475439e59f85f67b21ee8738dd4b43412b4330ad939a2211f9e6a9446693f867b7e4f73b6d139bfb7d65ad5929a15b8141c3349ffc72ec743579393024e9dedfadd45f6bb01cf27b46f7669767bab2e9aa690a1ab21d42ee057f2de267b94845a3a6aab4d2e7df393fb2d77dc4df3c844e077b824fe727935eab79e9cb9ca6b4d5562db7d7bc8455d19f34fc1d8b5129939fcba6a822f0ae7b7eb3520762ff47f357ea121a423ae7a183a9b96f3966039a9d4cffda642727f55e12359e7f2121ab7890d79d75eef7acd38607083b9e7ed12933da8fa7be581c75ab5b84f74fe359af38a5ca5e5d4279cb69c7927a9f7ce6ce934fe2b4590c7ecb13bce1fa9511e5c9377e0ec0b765d751ef5568b49b7709765a7fb267a6f11c6ca138b09eeb7f48d2d594df41dbceab5da6ce7eccf0ebc721779a2d98e26822c681d560ed126ef931dbeefa67ae958159ed7931fec3c8502bffbc520ee7b8dd8fe7713d9f64795d0674509375b9fc77a70b73c4fb24213e137e6b2c87baa7a76ddb))))))
(br 146
(pk 8 20 0xdfa1d4ea6998ac3add05532ed12838534f2a7ab2eea861bb2a3f5381e2cbb3ac6975366ca70abafe8f1fc6aa4e902a69a7ac29ed333a8fd4846a6cebc1d333afd9bf14d9a104ba1c9d2adfbecea0ed4c3af7a6677d119728a551b9d4b92cdf9fa2c2b4d79395c09868d58a253709563cb10266c08a61b08adf68b44b2ee04742bb30a9c0f2d3a8a9c5b0f5159a44d781a8f13a5643048b774a5b940d52276244ecd8ce44fbfe8df8fe2cfd520719ad)
(br 143
(pk 6 22 0x6a51272930d0e3cd1a59a82a2cdb3dadd0caa796fa6e9c75fd136a45eaa6714eaa37f70c7bb9dddfeebd64f09cfe5b2efe8587e72bf838baa555eb1881deff68d)
(br 111
(pk 6 18 0xaa9dbf78c3eb71eeecd4aaf253f670514d6aec335ba0aadbfb11ca9e82fe2772c47d2ee90c4ec5bce2f)
(br 83
(pk 6 29 0x3dd28a3e824b92c9d17eb3510e9aa682c88bac6a3716d2a095acb15f634ea61b36b2de4332e9fe161e1526ae93a90abcf5606944bc2b5467)
(pk 9 29 0x16d102b6dd21eb1cbb1ba2cf274ae709d9565d0f76ad668928902089681e7b3bdef8f2add40abd94ee9de89ab36de4eacda2aca81b0d09e3c8f1f1c0b3a06b0ad2dcab3d902b6a6c55349c3be6d0aae83c3e0e51afa5b988a633b95c0a3c9bab278d521564e5ab73aefc0d65aaa78537da8b5ba3cd49d9b40d48a2573e119d6c44a95d16f08663c99dfc7dbbf30b7e4f0447d598569fcc32181a889d5626a8b3c91f545d2a6779c7a40e8b21bd6e0477cb1fc7c33cd04a0d39c0b6e1d4c7752dce8bf48948777b45916145679bac3def0f87f796a5d15868177cdf94aae6807aa7f219aa6824773a4a4ce61826fcdf93a787741489fc56c3de75b3f0a811a726d16baf0eedaddef19c18dd4896a3cb9fde3f0cd4879a755a3d6fbe77936f61390d6c8f6199815d45b7f0f93ff43de87c2749455b8fe7d074cdbf1698b0f2dedadf298ea4fdf877dc20e536a2f46aa9feacc30b8deca7fa86b6c59c7a919eec30fea375596ee857cef18a6661399c430a613673bcfd7f16f84fceadf78e5a9a616a3aa7986ec5eaaa70b))))))))))
(br 107
(br 121
(pk 2 2 0x1bfef39)
(br 135
(pk 9 35 0x6da3d166a092974e7796c579e207f4336118934a7cf067847db354ecb45988f636097ead08b6ab40d1ecb6bb90051efd21b2cce2303a279c7c721986d16fe20a69ed69c81c3ab72787cfe07ee13724b0cc67008eb21bbbbde62857be87e6a8bdc8d2d7ec505937cf5d9afcc4a7961f6dcd538e519eedb0a18fbeb2e6d8493d1e0ee75fa396a8729ba811391b3fa2d6adc3a543fa9170b6d45db546070ebdc2edb3fa2c13243109172862a4c375eaa7acac8cabfa60ae740334f67f5a8b6ba1d256e750e86fcc1d16bced7552da2c85c8e77c3101497e88458f0ab50a8b863b606538879ae12dd5fa761729277166afd26062b5d7975f54bafe529f9a443d05cd2438f29ca68ce61522d6fe8aad749ba8e8f6171eda874865bbf9e554d1f02d05fc3a4d59e618e643d1e912d3faebf5c2e5b4f5f083ae934583ab)
(br 143
(pk 8 30 0x5567a6ebe820a0d966aba60a0c076e3e967de4e99fbe053db90cf5f4dd4aad2565ef59a1adf65d044f1e291f14859764c72277db7cd5220a9b81be7289674cf3d44199f554e537b43bce8697472fe838b0cc4764aa1d4351e070a33d485966ac43b306c59d4a4d4d9e1d3d93a0b248b2701ef8aa0d6797059e2516be3fb601bd70f81afeda782b0579d4ad80e1b2cc4e8f490cd449ee56504d5fc72068193711c14784ed152223cf167cbadca7be4cc192429247c069d01bfeb99e92f676765fec0b563fc9bc974233f81c7d41061d186bea5bed1e7b5387d4b2edf59170f7bc8d93d9ebb844f59f7)
(br 133
(pk 6 21 0x2e75994f6504f2cf2d8a81e578ff16a60939448e6070696b86ccebdf560b3daea0abea6b7cb6ecea27)
(br 159
(br 124
(pk 5 16 0x2e90c12538581925acbd601154da715bdf73becba7311c89256c4ef735)
(br 136
(pk 8 23 0x29bd9fe0bdcea29e5125fdc9eef23d9fca8827246a2b33ba4ead5492a6b49252efeef0389f0e3fdd14ba7ae8f34c6c7f410dc482d46cb29a71653df126baa4238b1d49cf33ce48cfe1f6f8591764090fa6e77875d2e870d918e48e994c72f759ee82b3768a43276e50b21cd7bd67354bad752e7281a76b0f4edeb727aea8b5a2912f65d9b8a574ef61eb2ab3a951aee487b5e4ce4f3c539a1f2bc1287230d8220ea0dceb3cba7)
(br 145
(pk 8 22 0xcf33dec43fd168b8a68c744fe51b7af964d15b2e6e67c79043ba306d4d6a8d3a4c03a374b06972e781ecb27a4cef0b8309c928667831cd9616237eade7a9d1ee5151382c2b347365c46fd5385c6c720cf64da657acd2774822b0bbfbaa9c12893a4b6277285c759ed669ba08567bdd9d4e9d372d8aacdca39e79aeef05857340f0736c4df6c59e962bcf1c9523ccea4c3a8dce652eccff54cb8e62703493bc9bcd279fd042e5b1f1de7565def49974b25c9499dea6e475a6e1b6599e233de08b9a71d6915d7a0ad3a44e151d33d6d44fe1f8b)
(pk 9 33 0x3aca6bca1cb7d921f0bbdc8cece9bdd133233af411cf8f165d0fbc76a5d7a18066fa1f372ec9416d8069d655f47307573abeb8171c0103f916d8e6bf44c35fae54ee2c1c78b7be666bb56fac9ec3a062bf1ce3074b317aecbbf4ed7b85d3b4ddcbf68ea52c0d69ec2bf5d4949999de1b65c17d06934521925d407374d599d7925ca46d575e39b0c0746d6574e5fb16173b534225cc59ecea3385ced3454dcd69cd7f9772ba283a22f5de4ac29c959df3878ab2ce84578d9719deb1f5ca55b52a2cf2600cceb38e58bece7dd7d3d9da3db6459db15f856fb3d9dabb8a29fb391b96962b573c7674df5d749c8b28953aca5a245b64f69322e08aa4c8905fc21e6b8323296e4e8a3adcb4e27417b85cd7390fb94a94f26417f8f36cab9e6a2a5b0bbed5d4dc56164d09c114909395d783b6da3dd9c73534f175cb12fd1eb7930c0f4387c75aea7647cdced0ebdb06ce5afa711f134b00d3b49cf6a008f45db8b168845a765ca91efe35f3c2c237ec58d4a874f6ece564f7b83439bab34d4595efb2eb521b2e8926d91585dee0bcb))))
(pk 7 37 0x1dc4fe64f03d3b78d56fe06a4d4b0ba663ebce1ca0cd489811f5ef4782c90faaa250e7965c0b59a72d2da2c8c0572cba1a2da74d05beee9d424d4d9a0bed0e0cd5eea65782aaf29bb16ef8afcf))))))
(br 91
(br 135
(pk 8 29 0xbb236dbdde607269274ea5b27b3df68d397ea891a7b44f8a6f343a690733af7d0cc1ce1e0fbe27b7cf6c089d09511f63bc9d78c163461c88dfc3dc64799b70a8a13becac6709e9ce4bbfd45973b5a6f79889a5f6f1118dad1a8b88d35fc9b3b1489c3bb086cebbe0d9de3b8748cc42f9218cec121d793a096a0d948b9261dfd248f84e1d21c5dcafd2902ee296baab973c1d311d475e97ddf07da88e89fab5c8d545fc2b354f5f0f1b021d468704bf79a9b8d1e5b5b47c3326911c989f3a81f2773a1d7db2417cda5d8d977ca29b52f1186dec444369a5fc6b9e52a727bed45fadf39ab)
(br 211
(pk 8 24 0x14e4d7f07f0bf327a3dc88d37f3aa94edf61ee050e738439b7da84e5e3c7e653bf9c0e129daacdd1e61cf0939c8bd54fe0d94f4f7d3b26d9353137d4eb27f488be2cdf3cdfd3427a76116cbe95eb23a5d53b7cd45e7f3d3971693b04b53989c87382d729dd5267b0ee78c3facf7282bf3399ff682f34993c1a1abf23c1a86b9cf60b3bff4918b2e7a6237a50407272081b340344ee58505f61b9309d3c5b56a48c5851bb2de755499cccf1cc4f06b50ef5a3a4d7f52be0a8d51)
(br 159
(pk 9 29 0x53891fd598b05b8bcf922779cd79a057f4f54a70d86693caca6e8b41269cc12c02f1a1c8cd416fdc22f1afc4fb5c9d4535f7e61cd24e3639a78c31c91e7a3c936d14d2ce3393d4846274d1be222c59fef3c0d438b3c8b0bcc67139e7488d73e9c473b30d301f88c3972469ecdd125625b72a7627ba9adf4593c5ef3711f26a9c1653dd35d569e6ba947bf85b2faf361278367146df79c82aba73f939becf8b10ee4fea2df678afc4f7bd882e2d468b611dc47faa67f525127d90f74e520979dc5163e13e1ce50d1cabca7f3aab3c7f23523ffba76234c5ace2d3f978e9aea292581e23a653f78758d82d1ea44693bbceaaf749b89572e67ba8f784298db0ad3dc389ecffd2462c4f3f73da88dfa1b7db2e92670ce798b9d5fb648b9d93743bc66ae23e352f07e84ba28b33e4549a82c0e87069479e44ea6cb8abf679188fa0713bce2f7bcd33fccf31f19d3b33ec84f84a2b685c4e7b7ebdcd4ab233dacb96813e37af1dcf6399259ae7d3dd3cc2eaac526d3b093f7d81)
(pk 8 31 0x57ee78ef6a61821726979f13f9d4b28ccf59ba7236a72794bec9a4e3bca60e7b73a1b19c7d0a518620746b6b3ccebc70924d33ddd8c0a6c6cf4b2e74fe8cb86d24ceac5bf49bbc7474ae8bf6fd24fd4764465e5d7924db9e33d81336b29e6781c9eea03875cbcc61534e4130b89777504ceadde64efbf7578ab578bd9753aea6b5d64151a3e06d620ed9069554d98117e9a33bccffc49e6ac2a7293913ad24cbac086692ca9ccea370c77bce65d7b28a61756b9fdefa0a5d3905315b8743e5a93444fdf))))
(br 83
(br 135
(pk 8 32 0x1af4b7b1ed45530e326946a6e6dc455f5962b007cc19c9673558bf44ee109d4de691a5ca53526193d767cd2dfaf38bd0e014786cc4423e612949add0ee05fa16bab57981d1e461f5890ad88fd714a31d36de6093023d8054b2dcf1af9e3a3cc2dd9c13f998146eece42753543874374d37c215a7987f4fd1f5f21dfa33109699c02e13147984f68f274980dd5fab70e90fb85ea35626e58b8db10e799ffa61e095b93dfa0bc79e7b69b2633d4d7d6b96831816a2d8d3cd56534584633667831cc0a362a4c0e8704871a9aed361f5b93c149b97d37faab0ec9)
(br 170
(pk 5 13 0x1ef53522ea99b5119c3a0a6af70f8c59759)
(br 203
(pk 6 30 0xcf1de20ad3d8ee40a9288a49cbda290c16b33bce4b63385d0e39f327ba8fd073716e58275ab381a6bd89afee39930e75c57975f79c07cd8a6a8be3e2fabd841bb2b749)
(br 153
(pk 5 15 0x10cb3866f5a3c4ecb4d8ce17522fd10facbcef3)
(br 161
(pk 6 21 0x8534c438cc082c5e778b73d6e0a4f3aa887d1a466b831aebe06fd46a1d6ea31218fbbccb1ab)
(br 181
(pk 7 30 0x3967a10ebc1db3ff5e659c5e821752096f3ac5543bdb4168c7977be43ce7bde72d4470e33d4ac568cf439733e98e5e7102390969379d4aa9aa1de65d39a99685e88d44083b523e2921d1bd8517952310f37482e4671b058a73c2e9dcd1ed343feebeb705)
(pk 9 29 0x145abce177984e8f53302790359efd51467e8f24debe923b6fd2fa467baf1ccb66a068ef310b4ad139e2de69067dd7a6ef2823bbccf661a3c03ae5b442ea43979cb85b35759f2652d1f549beecf31ba18d17bcb10952d1b9864c7d33daa94482c9e43d0597040a4c4fa0a74eae692cef39aa921eb155510a46691abf05f4d412d6d18ac46dc8a56cf38bbdc470e29274265c0e3e01ca2272f391ed4bd75229f310e5dee21aa1fab5f05468514ea66270be928aeb620949b4750504adcef13fbe8f60699cb479f9d7267fa1c64d221310ce3e9aab2d85c9e93289264e31399b007cffd7bd054d1e933bcb56e0aa5ce4fd273f566ea52e34baf1c62f3d98bc852b05fd0e333d349869b9fb568f06958b637d22fa2f3d80e5f1b394071ba5c3546e4baf02b8e670b87b461b01dc99e38c9a66d080e5f1095b5d1a6a18e4784e21a1722fbdadc7303d969b46214da7846e536cf4ccc4277796a743d93cd268fa90465ea596b14ed0ea20b0343e4f26918b3fcc1e5093d1a894efb827512873ccf58a6cef2d058f2ed582c74a787d3597799e6a83)))))))
(br 203
(pk 9 25 0x2783b25a8b65c5e0b79b3d4c4e726bbdc279a1f46e316784e0c3dfb87772fe67d910f7bac6a905662c41f3173ce764dcba882c7935f3c9ffa19de652efe5ebe4db0b3df2a2df18b9d5b99d79ac526dfac9686c3eaf0288bf70a17498acb4674483cf3bd335b9182c0afe55cd17d6708f7ada1f78c4f918ceb7b277a4cb53b493faaccff9bb3081967cb9343e7f9b1ae569b7da0124b00536140d23614902ee0b5b89cfe1ffde21d475173bd0d2f99ef6f35368b92e48660d3562fd12d05e6a4c09dec62befeb717c7dbf521163efef646ab78e25c5e4313b5c62051f2799e67fb93d4e79048d83f6e23539ee1c5375b26dbf8abee3ca748118b9064da2d6c4eb0948665b3f9cbf6887b4672c2399351590f8c412bedf8752c42b5c1acc4e7f10e147c7b460be209c2c8e4a1)
(pk 9 32 0x36338a54dcab305a1d76f767b081bfac3c4e595db3cb5745f9184e3fc452e407be5b03735842bbaa59bfee13bdcd479a717d329d90273b8cd2e69034b6bab32213858b40dcf09c87f110da752c0d659ab88acb6b35972b7d845a7ff7fd58efe97d33a76aac166a8765b7c0206a9633a2c5e59c27790f8180da75967cec0d8250e4093bdd96cf6f9aa981a781b23531cf6d162b0354af92405e16794e335bfe93a5a7eef81834bcc675894b7eb2af157fa522d17d4b0eb828193adfd1029fc7ebf8d964ff2432ffa6bcb676b2cf233f158b095eb5be3fc4ac713a89c93d4ff20bc92cce0ed8a463df5db733557bc9ee74ce82d4b610d9fb9e2cf44531bb23c8e51a92cefc727f62c9249849c7999bdd556613f2985a8d53c79520b2cf3c1cc3e875361d733dafeaf88dbe0b24a9053fad87f06fd78ef7b3d8525641647c5093414ef5da4a6c868b1dc5ef193c3e0fb70ada69b39885fd3b0e68b4eff544df4917a8a761f7e93cfebe137798ce8b7ed35a0da8a1f73a4300bc6a227d333f9190219a1d24771793c971fcb75605db8136bff110a963)))))))
(br 92
(br 126
(br 171
(pk 9 31 0x67b6f3d045799ced2ce8d44d34dcb6fb3086cf6c5511896749cd494586bdbf2c9afe23dbfdc932f0674a59d5688a745590661f9018b85a0e6c5792efcb22fe78aa1a3d0b9341be4ffaefd13876cd21a32877dbdc76a55b93acac28f17f2ccb4db213c996c3f060789bc16b8ced8272fb7859ef122f8b9bf57a785343487ac755b6ced4a339674dcf3781e5797d363d1382f8864bedf7d8aa4b0866868f4564375dfa6bd949a259623f74da6e6b83053df888e2df3e60fe0dca48631a3e88c6272643dcb29c49ae0d7b872fe3316e56fc5b4c406d32040cb60b15bed294ec87e49d75f0162cff84e50741f142378939e393ba3d7c0b652642078b3aed7ec54ddbf1cc034c5ff33162cf5f363d917776721abcee35beac95e8c57862e6dc0dd36b70ba7)
(br 159
(pk 9 32 0x29a8a903416a5b3d125b7ca4c3911bda946ec5188a64cea278b21b15caf7d0e8c56233938d12933abddf2b4d7f32a13a967e076c57f1487efeab39415882cb6077ba79247ef335cab0f49968545cb60b09fdc0f4edf3348bb22788fe7be08f2c4fae84cb6b8fc2a91f311e55af01b75e9b86e9c03f2371b445512754eebd9cb50e9158e31d7cf2971677b9a5267f65a2418842752290617596f96a2cfe5ee229c2458467255260372bbe2d154ed1ba66933ffb80d06397dc4f99f63679d93dc553c2a16459594c9e731e45a96b80c0621bc6f677836552bf01959f90f3a5ca8b196f8c3e980e0d69160dd2c31cef2045fc99494ba24ed3af700d4640a8a963986ca5333edfb61e2d320380fdc876bd6d13e2f61e32f677a38b6c8d747e39e6f9fc8f1f9112723e44e5a59aea5c84ed784e7f0ddd7ac84e61fcd271d8a8e9dbc018d8b7d1393a075394b7b9752dac84e13955113cfc31d64670394ba75a2bacbf8de218bcb1d9ccf2b8f26665372dbd917ee0319db0a8de0cbc727a0196a8b7a9cd0f70a5)
(pk 9 36 0x71d8a619ab717b5c8e1c75a2f594b225b4e3d2c624dcf9677c85dae9b26fb8de0ecb1c72712b3dae7a3612e16bd2467db6310aa68425a591c4e5662987cdab09ff410c5a127e273a9ef1e47e594f1642944a7a2b5b8bdae9b497eb904e7aa25af97295c6277a9aad356c27930477b8ce0b0ae3d692ee59d9f6b9029b4edfa07498f534fe271b217caad278847854bf64d59321faca2d9e6f5596a9d4d351bcc459bc38f0d270c70cc671881d4e5b679674d5a25db2367dae937d85d2484726548e05ee94a6df91e45bdc6f8b7df617299f83f4a623dd58de64aba22d078f73c6da50342f3455b78596e4e1fd38af36fd233f85e59754cc0753b963d113eccea59ae4e5b2cbee171d47d3948acb9e1c97fb613958ff16930580e85d949d45816ff363fc496463c4274a3f83d087fb3e604eac97f6605cd227444de8c81084c5d257ddb01ded6ff5c422e5b27b944216a7448ff16574d55a97c831262fd1b9d49419687b378bf218bd9e522b13eab43a509edc415a16323d3bc8cb69b67d4526e4a7b2e2c292af)))
(br 114
(br 232
(br 174
(pk 8 22 0xee7a65c69ede7498c42e6bc6bc180f6caafe3fc914d582a9b4a92069573db7fe0bbfd5e7f98cbc679913accbb8f2bc151a7f33d3cd5bc378fc8ecb031fd289cc6156a4f47bf4eebe1c76bc2eeee78f6cd4563d2bd1865fe354a7f239fa0d087b0224ba23341ba44b32bc95364e7d17c63ab3c199e4452d50f6deefa67f3a68a6d8526da9de498c7540d1d384e4a6f0bc1)
(pk 9 25 0x164ad1b769a06f1864bc945b52422bcf69ae2b208e796893579fc0c959eae0ef7675190cc624a31bfa496876178af2b4d778b384a4934e144d6a05bb51067ebc11679ec84c60ecf69de9e193ba4e7a97044848ec2b24a52399695d4ec51c72b037e93cff6abe11c2bff67bb8dce8bc770ea8b19375d835388e6f578af4f18ff4578196a893d29fea730d90a29c282f33493278c951ab22f55193fd3d089e63779fe7fc93b3a35f0915e3aff968180dfc5be3164251a4c01371e285e730fe658a6abe04b3dde0b0e118a8fcbe2ae7b51399ea5fa6f0255524ef78c84a4bf84f1cff09212301fe30445e644a9e023fcbc85649e467313c749594851364d8c8bd8c2e739a251673464b671d258c06bbcf009761d18e0a4c25649a323be111a11492909cc1eeecbd3c034f0a27feedd3234c3fe2f2fa8954be52cb030ea4c53853524bb3fa613a300e9a12ecfe9b3278e43dd8d9c11415991a4819091c730a0524e1e259442a4fbb1fd3d))
(br 222
(br 97
(pk 8 27 0x59cdb0be7a3d3b3bc0e4e90b193c06a6e77abed38305da91eb67f9ea34627ff1378655e0cff93ff467acee38401ff9bdf6c6cf27b811e96dbec334ff195dabeb8c90d73c0e068f52585fa57829cb7c9ea72a03217ea93fc2e4f5381cfd06df4d291eb8ad046ada6c60aab06ec50cefbaafd1396c5aa427293d14b5a0c4ce229bf8509f64f6798cb60a595f7853a03bfe8dcd4558795e065267558293c4ede7799e2a7fe147bf78a5)
(br 217
(pk 8 32 0x548eb2acb3e6783395fb49464cfb2ff06f4b159f95e7693dbc3d95db4dc63b12965e13696b12bd2606016f6d9491a6f6609566eee25d263f6f4dcf12edaca9bd8e09a54fd4ee519232f9da88b6dbce65923cb129e853e75b1297cb64e31c926eff170af177f98c59e791b7f10e0465bc87a6e778ad247a7e8f716596caf0682ffa257142318ffe4ff53897951a57490ad69082b6d370493cd4e92365856681a2531b7963f27fb2d347a524a7f8c51a77a498c8f152657b8d987ab2bf840fdd5faf94a1dca0abb19db60341967fdbd62271c713a1d7674a9db632066f67c87ac4b9d354f4b06ee517b1b88e4be3571ff427d99f31e799d559de13ad82908b664ffc213d8e7f97c4ede2d5706e9c0a40a9ec82763e267cf52d5)
(br 52
(pk 9 30 0x2a4e2ab73182e565b52ab2bc1576df590ced857fd3b05ff4ff592da514ea5655f5fe296a52c780dfe0d1ccf396ec4172f03a2f173bcf6b10559e2138bd63f20353c5b0fd8d4b26a958b8be708a72c323f138b1cf2a279ecbe01ff712ed34b692573a4b38329488bffca1fd8e7299c87938cfb6c4325b252d49272ec2a8733f111b72250ef163033b19cc87b812ce7fa12d1f828371eb8bbbe10ad9395639671f90f1cd2667b5558372113d3d50a66eb3660e8538de7836bf5473777033fc0cbc2a9e9d8678f15c3713eccaf1fe07aa67832bcbf644a2f6280556eee7b593219778a6398c83b13e09cf17c946d56520ce7d93feecef9a0faa7159ddd27ca2ec3b3272c7e799e1b80e762519db179a9feaf037b3722f81a381a41bacf2c2a4e5959a76572389c0277f16f)
(br 119
(pk 5 15 0x2bd1cb6fb2b716da2fab9ce97ca9d665b8ad960614e49e27)
(br 82
(pk 6 16 0x154aa493351a3d592cd3be49e592f58886cc420d3b3e588788b27e1ea53eecc85c709fe2a2506e6ac61acd438f40414a42a3f7de1195953d5)
(br 22
(pk 8 29 0xfc4e29c4eb27ebbf3a4cb4272b01a38e61fe109c8e545b1506b2c932f0bd6632a7037fcbbe255fb134ab88bd84ff14e956854c8b57c5f925df10ced41397ace35face86a84e3f7c9edc4b68f0b958cfaa5b71062ce5ce55b6471cdf20688a152f36710f1586e27e58010667ad46aad4b18b3c10d669ec641b93465c8ac810973c740de7dd9de57828366a936d95e7b39192f8058aa70527ff956ac063f395717caf5946268d8e623b71b3bc79e933bc14758376dd546e253eaacf63252825f2bf09762b835927c798564a4c6a700b15b7664d13ece58a49ccf47f16f)
(pk 8 31 0xea0dfee54689defa5b0ccef490bbe41d522f03aac07be3d0673d1e011544b33cbc127784e9ebe1bffc9eaf1bc6fece06b12955aa8269cf7d467fd91aaecde270565acf114a489c63ab3237db8a1275348f1c81e783995417d96733d0568bd8c2a8e52c0d6f4e167635b16d5e19421c9f8adca1d46adc4e77aac85481bd94722f1733c2fc406d983c67b7acb88fc3f63538258280cc7e7499d816bc66b9e352fd1b8cf280f64af547e7782a9c9d2acd1e855b6ab46a91ff549caab667a3cef053790f129d65c47a01b34a07f54b6c6b2325f2bd05621f81c94651e825f2bdbc47f2a789fb6a717ecc63cb3ff8be4ff09f4ab23282925f7178e69c4c76526bfc2e1)))))))
(br 212
(br 156
(pk 7 19 0x309f896a9fb36df23191fc1966aa43d247e9e257f9b2d3da4b94bedf23192bc9c27d561fb09ffc8e0fb8608aa5499f2b7c8ca51e32b29791e525941a4b149e61823f938bc8d7fa9692cf53236147acbec7f545b293226d2a3a112f1)
(pk 9 27 0x1093eca4d2556578876a5791e7873889ec7f85192315ad89ebe46828444f571282a2252b292555f33dbe689bb7152f8ac2aa4af03c9e2f172698c0a9ecf2b97f6c46a7318c5259e05b20796e4a5a92136cd1795d0e5797cc26bc9eab13d8cae27afa9c46579a57b509118c96bf4333f92a4c9e575949558767799eb70e8ee17c94e66544f64d31c926ddf42b172dc1ca7fd27aac140685c5646d9f524be4d3218e697b89bd56078ac124f43ff81d8b9c257d35660ddc49e2f05c53fc623e8bcd7f9efd01eb732598dc49af6f1a3c1d94e0b245731c0ec7337edd0e09158bc6fb2e28c2f5babe98dfcf1dcf6573bca52411278c967f6d8c65a4ab7291fac825c59688a48ef7f24b520a39a3557a1c972df3ea90a996c8c65041dbe51eb34da9677d0b6cb1533e9c1e117dcf11e0dfb6e43738c68d1132581dbbb8443be349ddc54645c4214df2503a6bfd628f235352c6a4b8c8673cde352a3b958635b1541378ee9e0223ad6f9ecb212dc656c325a79051a226a53a0e34904289b925a2e3d14adaf08ca9780c25dddf3c9182b7355279c3f2733d4ede37cd150529d29ff6ee5178953c7f9b7eedb9))
(br 242
(br 97
(pk 8 25 0xb28ab3c64b2d3469c6acb619e870d83478b8aff99ee42b547a030d93a3d2ae7b8b8133daa13fe4855bc43fa2129cdc0d5ba355455269c069e0ca3c2213fa907f2ac63d715a0c8e69ffcfebb27abe95c3a9a2a5bbe67aecb584a5c55e2da3dbadac755a94784ffadf03204aeb34857090acc9bb6779bdc42bfe36afc77a6c629323452b86e5b8c935c8dfbe0dd225b5d8190e78aa6737a68fa9db6cfefd13908cd3a5)
(br 217
(pk 9 39 0x14f4b319f9298c0e9aab06ec4ef78d764d2a8729dc8ea078d0fe4db79e32768cf7201a4f3d8adb2b8dc7b7a6e06e562f81adc5ea746034dc8d62471592bf8f5259653a68ab9a94fea40da9623d39ab14cf067f491e8ad96be0d14c8ede3d04b2f8bf42f427fa4b8938feb6151712964522a5a4ee7af8b29fbaac40722cb0a938cf5f93492d894b4ceb812963269769b4e52fe3fa118c85345c6f1531f1f38c61395f92cbfd569349319267e1fad81afd1352aad1a937eb15652795129e94966be7fa17cb884734f677936ddfa4fdbc22d019683697ed1f412d5611e7a3557fe079f6bfd3c641bbb3f81b5dbff3cfe5b2be6d33c3729f1211c7ed272c731857f6c38a7fe062721232f1188e9d62bb921bec89d5f138bc9e67a906f89fe85ec4a7a3181cae2dcd5d9d21b12a7a9c3fcf09feca49c965f46eab6f1bd18f5cd5)
(br 247
(pk 9 33 0xfc6fa52afdc25a069099ebeb15b87e9e72067d9697985da1fb6294c7661f8ac0dfa2b643f58ed8b62ab3984c2554e4d9b94e0d6581ff8b1b367f100cfe5a4ea9717f8b8b38a4aac49cb3159673913875fae23ff91085e2ebb16d25488dfebb3fda9529d5e0fe4d92d2c81fc463fb17c5285c443073c0da11ab181d1a57b897d043ff9c23931d880e4dcf4be70657c8c9e5a06a772afadcef24b7da68fc93ff5d969a8ce033966a529ce92555acd5e4781d88a40d677022ae6991ec3708cc8669e979e2529bad907ffe328f2791a4cbef1e130acbf87e0dc0d62e5194ec5f2ac60daec8f14b247e7958e4ff4f29cb29f113b782bfe465b29b181b6c7a2793a4987897c842f3792b0990f5480cbee53a89c8494669c751567c0efb0aa506cb46584e5b21d37d8ccda8f190617dd5ecfb7fba49b4ede269fa90c7f6d8b8847fe84b13dcf04a3380f636fcf3fa4887a106e5b70272fd89cd4427a2f98cd5347a8dd25267f53951bc3d4aa5cd5)
(br 52
(pk 9 28 0x19422152ab2bcb4275f14a516ec564731e84fb6cb2e703f093c2a2ce522e5e150681763256126e7f10bc4eb9c1b9aaac87a4b096703077fc873bbb93f8b6399fda963b7f3c279225062750f63163cde239299e9da888ac0f5ce0dd4b7127b3ca5084ee3c08b61b491e94b3f3e4db20ad9a7aa5db0fe977f25d92668955c3d6a2a659cd0d18dd2394235f936cc64e139a94a7936c852b2cdcf2bc29613f81a2be73d89c1b8e667d5a729a39f9377e8fc0d2906f661ff6f65544d25f4e54f468dd5fb5c0b08a25dddd223acefb35d9672cede78db5f0689548b9d373c3fff445b6572a5d83c0abc96e0794feb9ea96759596060152d3b2b33e1cdf03252794a765e2bb6c372cabccf3227a9e3c0da9c9b669153cf33f6d9626c6a9cbe1face5257aa72a79ab923d1c2a4e59896af16f)
(br 82
(pk 7 18 0xafcec6ab019358d495e4d4aa730ed8af06ac41729fcebe1ed99f3c4c3fa3f9f7e719272ccbcc284423f294f1c45e3ddd8d64b185e858406a4ff87195ce21e1b84ff6b22fd3d5)
(br 22
(pk 8 27 0xa9fb1a066909aa91d6db06eafa353fffa762397bf5f6f90bcff1e31f12789a87e1388a89d285b522a0d09ce72c0b8a9681eb1d8484951e888ebf383748d385ef9399fe3195253ce5a5e72e791ad431f71b9d66d195b33d48b4d4f49bc5645bf7540de0acce561299caecd79d9c6c3f252f96715992c4756db41cf30b8e15a90d7f28fa53cff3ed4dcfb333dddc373fcbe932bdbe079866bcec5318ac67d524b6fb53da765552476dc4463570aa64b4d767cf26ebf03caf33da91d674e292733f88a7cf198f6f)
(pk 8 26 0x3c754aa07a30e6642dcf52fa2b1a41278dc77677d15ceb197cef12e826a578b39fd099e363d09c7ea5c88d5c6bc5b721cf3c8eec4ae23d139c938c9d499fcf6679959410fe4cd2c5c4556526761f81e253a9083762819ffce76aa95567e8a552758d38aa3ad6efd1ddc8ca76637111a0bec8ee2b232decfdb02a96aac948f4bb0da09a8ebcf6da78b4fe2167a94d4457127a762e2f8eff206e7db65c59646632900b6ecca64132bb2ed3d346ae49d9e8b38b856ca18d1f1291fd1e5b6ec08b92ba52f1969e06cfc0d2fa48f66a3c64cf2b24950fc2bf398c7ddc0de45c41998c9556573f9096dc47306d4a9c640f492f8f6a8b6e3f24159ede1)))))))
(br 262
(br 133
(pk 8 30 0x6a1a9ceecc66a74be524a73caf7eb888d5d84ff909fc57a32ddceab1d611dce3e851d5767a571dec512e0ec54927f3d0df8e3fee73bc8d647a64bb1774ee70dfd14d7eb75905f19e3552d3bc671a425038daacabfe3d3f9099e77997c918b6ab647fb1cd95e38f9655e215f7762561ad359b89fcef232bc1e2bd7c236aa5cc081dbe7b7af1a92add64647d3bc8cb3d367cb35f3ff8948c7767fbf82a48de3798d2bed76b2be493fe523f1b128fdc48cf668deff03a4d35763f6dac5040d4dd960dcb6925a3d2ce37bf90a6dfa57836a4b35f4f)
(br 155
(pk 8 24 0x196061cc7a7b6ca7a5b796c5b527495c325b9a297f4dccb2d9380cbc395c0c699e2fa7d96d94b780596fd4dcfe27b31a9e967c49a723d6587a9e090cede072ac043d7f0af11aa1389bc19f6ab21ff1f6558c633f94b8c7863fb45254ff4e67999b7f99cbeab3555a895633ff6c0ce5072ac051b86f66d03e798d699e878bb4f3519c9c15cf55f13144bc796213953d050ab6dfc2f3567a6d4b7100a117c6ab44ea4271e8ee5242cdacf1cb8e13d121eb6350ea3b9e0a408fc7d21b2396799168ef7275048c8e5aa6eb706e9b559af3f82d3d5)
(br 89
(pk 7 29 0x57d38381a348ca78f1cd76ab5b80d5e2bcf196f29c29a8f42e5b65aca59d248fe2711bfffcef901e6c4d833b3d89670bb2cb69b934a85e6f6af96fb194ffa4d08456fb24f2bcb6cb595fa71beb1a08ad37493f)
(br 78
(pk 7 20 0x2f91cdf32bed73d56c68219c53fedcffb20ca335a705e8c84ef16425a837e89b322e5b33ccf2afd47f10ca9df6cb2dbf4d4be27578b549fc55f84fc5cab30e9bcfe92df2fa0ac8bf4e00a98324a90abfa66668773bd4d3c06152457e9d96aa9afb278de7775f2903bb7cf02fddda825daad9e7823b94e155f65aa8bc46645627ccf7fdba0a682ed4b6d7b9)
(pk 9 24 0x1ca37af14ada4aacb463a603b73f8de5264aa3653e20a5783f7b3ffce3b9c63504a47ff295ee25f6f0aac6b12906e25f8f1bdce9199cf1e8f3c7805f684e2423db23f84ffe5900d9a3db6171e95e429e5dfe864b04492cae7791addfafa290b1a4d512c271705067c8afaedc81bd7f8c089dc653759a718c01445ca33e796df21751151692e070aef944cf631aa796c670fd485d7c4f3d1bd5e3188e578bf43fd50fd4a100c07d9d22e4dbaa328974e291787e524f0fd8c39d3d56587e561677fb29541a57bed62fd10cd872efa994e799e7e324f23829fc4e46de2937953bf57e9a02e2b240c92a5265b2ad31ebf5643abee260415761977355d818644ede0afd5971ffaaf39bd4e9b17aec8e036a323fa37c83f5fdf05590fcc653242fe79260c17ec235f1be9c9c5f17d49e8492f3fadd675ce4f034abf62dd94a50891cf29030e30ea6d5e3f94fe9dc631bd69a854de8f5f3f8d77ce54f17d9f642ab748d39049e31d55993966af2a9e9578bf472175946727b8875655f508b2de55273fcce59e2b2be4271721292f754e3)))))
(br 97
(pk 8 29 0x2743ff8f64c6301049c83757d19c9dc79fe4c4e3d26d3830cad93b19bb0e45cb63d03ff45958f880cc4e227aa71196f33c14e4c0874ef2b82246bb4d445924d2a1c7ffc24f109fc816103cdea415ff0e8c6fe1b03b6c0c9ea72da685c7ae2b45393b3c8e82bb2d4d3793f7c2ee9ffd9eaf3fc33e795cc63e987894ee2141b3e5b09e9c508cf2a82524f3be95e72fd1594f899e7a0a715b513f84e847f7eacc373fe9da9b642a77e8bdc4180d34c0895053f95e0ddb6ef21cca5)
(br 217
(pk 8 24 0x9b9e1d5a751e9345ebe59e594d5e2db2932996dc8b6140d30f12ca138a30abf82ac6fd3b4e8a7f658fc6315b2ff9c59f7d830ab8938545e2e15212561034120bf109fe44aff29232bc840c63176791150f0358565653f18c96c7ce33f9e8dc33734b093ca7235d9a8295037702db8f19ebea586688d98ce037f289f6a9cfd3562c627a6e58be8e33c1a52225615272cf16f0c79e8d052327b09fff631a1ee2514a205448c6a17ed12d88c6fb48d449c77815aa10a2c65fa6a4355f03a71bdfe2729052790d8e1898ccf5f3a919c76d8e67f4928d38b61a3ed4a5e703638c6f62512fdd89354b89fee223db271b1298c847e27074095f292a345a729cc91b914929ed5)
(br 247
(pk 9 27 0x109f96c73235db7caf27bf505115c459c5ec66dd8acbedfe17a514ac569372d4e25d8c56751dd44a4d576072699ec65a3615579fa7a1fd981a31a3050f5fc844bc463152bcd49ecb1fff894567578c85c47aa73fbe4129a6a83652696d96e26327acf844d2a2f58be49c5f15e7e597882ac96509c459d1f3c63c2594bd042ae24e614a158b2e3951d6fb596071e4106e470a97ed8b397d9e5792a9128556cb294e7b92d10f3fd0b8834252a2704b8d8f9ce52968f033fecd7393cd73c14cf462339894bced1282819d4b39498d12f6c034b64615f29318ce4a88ac6696535fc1b1e4b9a54ac324f2347e599fc44ede1fd7646734e58952d7f86b84e47797cbb3212ea764773fda9ed279e7f1c9fcb53c6a0dbc29b7fd2936c93c8dcf9fcf6378349df2d9fe43f889c725b422d309f9fcea5b0fffc0632b394be049c6b1139be4a2719c3ac25446e6958ac72ce4e93d1a1d21ee50ee0dbc4ac3c58c1fe792969fd48fe327b6f91a4b0bfcbe42fb679ed5)
(pk 9 31 0xeee2b395b0086d655f48e3399e8e57a22874d5f69c93ae552b2fd172d1ab080d49c71dd4d4b4886e034a15c78c7c459cbc09db067ce7b1eb895e292f44495b64e0b9cc0ba91c75b21af3938f412b28afe2db09cbc73617cac9501bfcffb2834678b90f23a220dced478e60b93bed2ca0da703f2b3d0d8e7962d9674f1fa56b9d84fe6aa75944b27a68244f6217a681b6617dfe12e51177b31924e225919c18041b833345fb62f9c8cea48f2ee69c772a9cd4a5ad0ea8b199e9a7301acbf8572cb3e2276f0d4ceff2f829ed1ba4cea7f33f096c37afaed486a4e8525c40da5292b9de06f762db53fd7d247f42067f990730ef297d269206049f90f7f81c7b42324e30ad11c7748e3cdcf37c0cbe32a27f6f26f163055493d9ec2baf035c4f419f3d247a7f7172d882d1b031dd24ef35cf395c0a78de4f43c7a0a43646a998e56aed260dcea0a92273f90d3d505524fe3d3f1aaf8c7fefd5911c6508732106937893bb318cbd627faca613f1385fe4019fcd59d3819acaffc2b171771381a1a3acc69e152ec9e77a68190f7297bbb82a22a58fd4464b621f0d43ae7291e85f620dd64b34efbab37)))))))))
(br 156
(br 134
(pk 8 37 0x7febabe8375f702cfbed1ae5478c7960b8fd62569ac55f7dadceacf78d762fd32ce43589a84e8edf47b2dca9d950ac9a964d2f8fd1e3efb89aff64b6138c7ff544735fd1b6c60c1dd057c8eaa07e66b8fc1a1ae4e1d3f8fdca9aa596c2eb40deefdb29b7bf21a2b3620ffe11fdfa8d3daca6759f593fc180f3c827f7206c1c78c9f6074c7f5977d080c79ed9a9fabc7b0ceb7eb56e7f0ad3f73ab0856454b3b44dc22f7daa76661069673646b521b9629e14da3596b1035356cc39f2965633f1ab26fbf96857e9b611fcab36997f629f2a2564cea1e3f0bc18eb4d7a27dc7ff28181cbb7f1eec666658aadf5330daed8ea9eec2be133aac2fbe51fc7a5)
(br 146
(pk 8 21 0x1a809aa433f4cd456edfa0a6d84af134fd622b4d98456aa887f66518f20e7c18edfa94bd9d66723206a4a4df217552ce2b448fca45256ec5929060450199224656f543f588388654b3eec2bbd71bf154a25f7b28951c6f9ca537ea8f6a48cb12f23a4dfe479caa48cd7b285e9475b2df7f87d9b0684492b0ac56aac4b38b66d9b4e523e2244bab4c5f432a90d1b66555b137cdb84aa3db373984bbe9aa2925f0339232ce43cf8369ab717e064daa52f18c927cea1c8f6ca29aa5be525be4a6fd5488e38aff99fb29b68f350da4a44546699ebdf27b43a32732f3b3911c28f295bc163)
(pk 8 25 0xa25223d8d681bcd84af23d37035f20ef80ba35f11a195d6e0ab2968b6edbe069b2bcac0764c65a5159f2f89f2cf04e42eb281aaa3ec9d55ae3f37ee548c73630afc90c787dc31ad3ed7fcc4afb0136cbe31f983107085f882bf317c970ff87edfbfec84aff721f92dce5668598da4c8e99694e6a495e5f26bfb894d343b04863fff9ffe64d2a557dbdc55fea2df032beecffb27af7b9cbfcb56455771e2d55035d8a9fcc875d72ec553569a8578aa977242bbe16cd7f11991d5c8fb275213867ed66be5342212311cd03711c97c6d8a39a1c126ab7297bbff2997755364328ae74754ccee2d82398f0ea5632f)))
(br 174
(br 96
(pk 8 29 0xbe027fca482df6f555b81990cdd8365295ee5b3fd05089ade167330406edec22acdf34b0ea489bae08a37d88963536f726d087ed7913fd4b3787556530391217bac63cb63786f320f58a6b3f55ca29d7fcc2a83dbd4e4d9121ac5f2472ab7dae59c14b69349eafd4b9529c071ef372a4a6c3f7c9558bdd5f9e00e3d7cb6dfbdd548f42e5155b9045555297e0fcde0dc0d18bceaa2abe870396c9485fcff52ef967d0e076fdee46a699969d14aebb4d17dbde6578a97bf40dea82ae77d90d6e2f2acd52d225282b30359f67a6cb694b38b3a14788f4a7e3ff9922be1f8bbf4ff4dd74f)
(br 72
(pk 9 33 0x11e429a2a937b89d55966a2f0bd3cfffd2dbcc8f1599e5535966a4f15c64bd8c29196f06d71be354463070b9090f3c5e2aab65aa9a89c639a2147fb96dbf7e9fc07e6939f0fca4ff325b0ea8b7d56fd1ef9e4786e5b3a948bd29fccf1ed4a861a3dd69540f178d73e95fa27938f6ad814d50b7d227bdcaab6464d9788fae27efcdfe7bcd24defd12a95585b35fc5b0beda84aa6ff3cb39abf48dae527f37bcc198832decf57d2da1a9116c4e944ffd5787e2b03b7df22f47aec64a7aa53b50fd6c2757a6c2ed77ea4c8de62dbf90b3a4133cad62445bc7ff70c8adf2f758d2c5e159524e44064696bbdcfe92170197c788d39615270c8bea8772348bd3ccf5b1fd0e4652477e8573c65ee078193c4f5b41539bfcc9a0acf67eb31231e323ad98fca5bdf203d7cf6589d54fe2f064afccaab61517a7bf5ce300f158abdd227b9231eded7cf351780d3d9627550cf9855556d455f)
(br 90
(pk 8 26 0x14845bfcc79eece0c0685563110cbded022a44ce992c19ec6431e25a767ca47e33cc960f06674ed558034bc189477990cc585c8697992c6783f303c8494c96671aebdca88a24758bc1bed5faac3b33c632ce64b6b908371f8cbcca64698a4a7325cc70df16b36b94e7e1be97fe0dc538343490fc5cfebe0871a0cbe1686ed721a6e3d3c59d36b6a221729fdd9f33aab57884c6f306e59ca47ed75997caf538c9385ed400f6f2f8bd0cfbb12ce7bebaebdf6a6c14c9633342d192f94fe323f2790d6c194245a53dbe40b66d72bcc698e6a2dbceb35f13967345e2f8b93cffddc59e7a2dae21c789c84e558a96914f14978977e6fdfe624d9b1b)
(pk 9 26 0x59958b4a5299a4cb380d16655659775f0cd3864bea7f39d9d2652865bb45cf0c9783246567b18cbc7bff79a9eec2fd6c46e7bcc654f345be78a79e6456675fa7f9b0fc6f3e93aadc92e9c5601b8ef67fcdbecb9ca83ae9e4cdf97d6c2a3952ba2a6754496a77d15d9e687d2879e2931979354e998fdbf4d9673a290c55565996cf685ed15369a9526ec5f2b92bfbf497057ca4688cc8bcc967f53a119e5b29c1d301bdacfaac1fc8af91656436589dfa52af14b50cf43e5211b3a25225f152256cfe3b8b6d5fa9e2bcb62f8c9cb55263f0fc06b38cecfd387eaab2950caacd0ca10fd6f3c9afe458ba6caa5e0c9fa9cde6affdfbf4b34feee16aef3cf18322e6caea75bbce0dcaa01a553b79fdfa29170afb97c2a4b1221e86b814da9d12d1101cc75d95ce3c59bf5b12bfd4e5f44b29579368b4267a18869e64b8f))))
(br 180
(br 96
(pk 9 22 0xa79b9e4d060a7f17f0b7e9b33d499ede319360dbbf483c46f294db0abc0684e20acd034d9087ec66bd45f65f67dee6fcf294a2639d79ffcb1e26e94de06635a21a694eb36fa448e2737bf4fe1484a58d2ece6bca69b6e1119e08cdca51f767f92b8b7e75492d0ad304adc3addbfc8ce57f8312ad52ca73ce20609cab194afa08862fffa10a9ffae6f2f85d463ce2ff155793b7f1de6f493f9ed6f64bcf7617e9fc2f2aa5a445a7e6f81efd368f26ebac85cb2bb4da49690818c6a8be09b66826d064a12a44b40c9c292787fc6fcfe9454fbb25ba660cc3d66374d967080e4c98ea406af0fe6303299abe75e5d8195e2cffe3f31b5c88cd7ea6c57c897d0698c3d9c0cf72f5548a3c2f177e814fc8336d78f76fc5a552a6659c8ea5b3e252737e2e479fb5c9b84dfa901fe925088f3da697a0a234c5a3f930192abded4f)
(pk 9 37 0xfa2b1b3dca5a59ca50d67c0cfe46fd2121e7dd2d625791c6adeb1c4e318af10afc82be718e690f4b1dc4e67a95d8b88c17cf9b2b056596c7cf4ec94deece3f430ac88869a676fc43f70190c9a125fb300f3e46b5592f94c24aeb73de6858fef1259d956255632cb4b2c95239c457e452ea9590d2c74b379e6fd5549793466dc278e84ad9f48acc12147dbfd6354ff2738dda691365ae7f35d49bdf2730e60885e18cbfdc563f6ff3c75e23174efa566905e8a22570538ea78f37e6ffddae9a59d649b6229fbcd8ac2b172985d9f1cd350db28533ad1feede0b82ebeb24a6f4d897ddbf1cd9ecf9ff22553c062d49af92bfd0d18b144e17bfc8dbe5795d24a29a97cb412b27b615dacd4f4cfe7ba96768c4fec53d8fc736fc6f2758a6e59dae9b0df4d1e5e47c8a780d1e144317be56584febb2f9bccf8f2e7464693acf88be6fb7f84b7b24deacff922f232cd49fc5f7fa6ed77bf12769b8b94e6e6c1))
(br 186
(br 96
(pk 9 35 0x4a32dfb7cb3b5d540d4d91d12b402a743ac9d4df61253aaaacafbf5c55692710abb1504bac8288be9f512f69b493719668d2b9debde75d8c402d7e0917e87ff26a3136dd49088c2201b7c06b48d2ee3059a1cd1776bf5ce7fadeec5db1bbd0e03320316ed166a32ec8c6408bbe3f3c4619095b8bf713bc17c60c94a9c1b880d1abc327b8776f5f3aaac822a325a8c33256e2dbb15726af11aef88c6fb16f373d28c63239804bbf32bc942ffe197da12ecdf64bc41327672273c834f342fc224717d48175f95e42871e707a6a333dff765996f04129ba4aecb68752ec667f8c23cf2699b9e443fea98ccf3294cfd99fe7e077d8f7ff03efc7bab16ace933de3c0292177981a31cdb5dfa0ba95961169767e8f6103b3e77bf55e03423ff5d7c58d55b4f)
(pk 9 38 0x595b966b33584635231f116d1916af2c9785b322f538fe3cf37fa780d09d9c07c593c5e9426bc60d76f5f9e72b5491666827fc062348a12f0b61b9677da9b4f0197fcc2f479297cf6adc124f5ce9ac60b6c66ab576a252b76fc85c565245bcdff7af78cff4f55bce8fc20c97369c97050a5b7b5cc8bc85c5d9df22744432b678ddef71fe5e13fddd9ca5b4f09da8296669aef7171bf5b279fa9ce601a3b651dd3328ab2dfa0e7a24f6a2ab556f8d406a2fbcf28d9ff588cf9ed473d29bf3f492ec95688dde5ce1452c5cac6af72711cc84a5ed701994f1a952080f6b8427ff9c71cc152677919ab88adbc47e29de7fb5a71fe9b58fb9a9af9e13ec8af09ff5556259991a4d242e17f13be68ff07e6074fcf6ab353789d4e778ca68bcb576dfa90b1bb3bf3c2a9e2b7c91ce3e65dc79ff4e32526f355780dfffa0bcee379e6b5ed2642fd61491f79e171fbcd222f324d8279ff9369c2f37a9eccff109781bf5854ed441b34f0c87f4b8f5f01))
(pk 7 17 0xfe5ae2067e8199f260ef1592d252ad65fc5b1b76423edc58cbc3a3b81bfe922a57aca9d85fa428c67a32533c197e3f91bbc9ac212c17f0ee8d26ff7ea9d7c29cbf8258a7b089feee267a3a48c5767785)))))))
(br 82
(br 222
(br 171
(br 126
(pk 8 25 0x1c505ee159547e94b65797c729fa6ced6bf12f96d37fac2578bf8b0bf3dcf1297cb6cb17efd538929990960cd5d12a19163e5507ceeeaa76a7688a57b2c87cb165b0590669375c2e9b2ca5e06d44e714d83e3a4ac504b0e32de6605df91a860702ba56584be61324d9e8be3692843f17dc5b6618bc8627d7f900e5a40a51967ac95e0b21a096761498966a484393db58a71d12f961593a525becf49a097d35a9eefd2bd26922b2f90adb2c1b4ccd56e0d3cf9594df32d877bc7d13e08a2c3eb762b3dfa7b13ae90666930177e94bef31516abc2ad443362fcda7)
(br 156
(pk 7 18 0xb721d3d8af61d4a09595db7d363ce89b39e9235d335db3d969b1b9a0773c773d82c28cb88db3f23ccee242d77ba48c97f08bfe63da664a7567969ab7d6e0e8533f0817de5b9963)
(br 114
(pk 8 24 0x5b5b6a1b52f095ecb2fa4c852417270fcb6cb034b39edfa9349db13c14114cd756e1f213150db7ae412b26f9c4dc3c442719a5a57cd984c935fad712f138fc94ca5bad9435e713dd83e93cbd64180ce24e5ff30b2b41495e7558fb35333aa4c1badd3642194329abd0ebb15e0de74e13db68431325f0d9d2a5a6aed64a5e14341b81a4ad503ef792e499f4861f69dfa534215df46a57e0727929d4ab7627897b701e626d86c95efac2fd1fbe5c5e64f5a16cd29cfaa6093de6526df2126c1be4861d3dadc287b05537dcd0db0aeca6e2ece015b986cd290c17e51ec3727908577c17f90e61fe15b29d3bf5a89e3204ddc963)
(pk 9 33 0x5e3ec68b16e663de62b59984045141c430e22d2dd12d900f6e19db3197cb5e759044af79d3d314f4eec458cbcef3a615ddc1963f79af1ae99864856412e9615f1538864c5f87193a92399aeb24a57b8db8ea0e3ac69b6b9c28566db1825bce892cb4e09711cd66b6989f3e432fd0a4bbbcef1c5fa2567ef0bb2b592517ea7a6b7870e6be0cc5dd17e79042df92f8fa4bb94572a228d52c12078820366a72dbce032fcf2c8f8021575a9762d1f4f1856533058262d39a8740d0fd98fa61e2359231af94e54b3272529f7e8933ecafb4096641f799cc3336aa3cc0e3e5e6df9c4ab74def27cd2cc929eece0aaadf968be9b9ef32dd0bf5844f7d144f1e211093d30aec84e5fa726a9c19c495841d8ee06ecef5e6e324b79add4d760a268e9a937dc39e6fe9d36678853d854cfe0904172b4df393653828f02b189e2e41f97e91f4ebb35e732ee582ce4206b280adcc35552c09c28f3a73c7721c5abe91eb2bb6153be5e6619a8b1fbc41d31ad1ca970a3c83665da721592c9f41d1f42431dcef1d4eb3f78bc0ab23ecdcf01a696bf5aeb2f5ec2bb4fdb1b))))
(br 155
(br 180
(pk 9 27 0xcf616bf7bb7e0fe9ec95cb212a62713e4f3bc4eb53dadc7a2f16609aafd17a2c85e3a9b94354f75236c84f4e2766c4e9f51b8eaa28b3c38a30c451e71cefa79152105bdde39efca09e255aab8efee87dd993cf2ab61ef772c68bc9d2b98d1bbce3f2eefdef413be6820d9e155bdc7bdfcd0bec82cdfbbc9a4f966eac51d6ed165545b3d65aadf7c8f4595c5e437bb3cef79c7ba6b15f2be93952cf3c9d01ded0d7af5b9de13babce5d897d8bb6d8f46efd212aaf9762c2f83e280ea73bcae8ba6613d1f9377ea4bb532249c7ab9ce91cbe3bcac95417663cc4478f9e496bb138f575642447159debb573ceb3f70f24e3a022816f34e678cef779d36fb5db1a4ab67bf09c6afb0b4333c8e399df54e277bb199e576fca29df57416b3292f131cc7cab34d8ae12bb21aeb7e77d1382f88514f1c9f14cfeee78e3a13bca7ad155eecf9e958bcefd13b3607cf0589c815383b349b4f076c912cf7bbde4fdf8c3fdc1db6a6c9e073a834a731a1816551b65f9eba9d58902fd5393c86794233f95fa339cb1e2729a2eccabbb218cfe7dd3bc444ac5fef1fa4e16df957ce7e82de7883)
(pk 9 29 0xc93318ccacc16e25b15d32744f81605abda8650c797b1b60ba7345acf870acf43d679789a060105ad357bd0e525144f9e634712da2d8dde55d91deb29e2d05bdd55163c958bf178c8162945d302cee61bb0442fc2465c6ac4202cf09f2e9a153d53a36e8e20edc29cdb18f4f605ad5953bddbf1ef43832dcb4ae5bdd9ea9d373cf7c594e3c3d4302d54c664079716d3714696c122ff3c8742435591d3564ceb3e0b612943455ef790129a7a17f6e795d9ecea77a3556a718839349b84f2f765d76b2dfa9ca50e323e14c2d8d9ed4dfa3d651a8b6153b3c3e2b74291ecb954795a76819a5ad8b1e708b63d66536e7c538583bdc275b0f776cd316a2c19547c86778f5e75f03d570a2f5ba9a69dea71e4cf0677efccff7866274c443d2fafd139e9234a9e341ed55388a3ad5954d151e3d53bf666472a8587a77a348e9e13abca7432ab502a1d8a317e89cef46a9d69542d45a974def13eab4cf3d7ca62b2d8f58c4d3d09e1d9719279e5ef18a2c18995f1e59f568d5be1df))
(br 135
(pk 9 41 0x741d1b0387e4f4d21f52e6a096936ac5fac2515efae2be198c4df779c59f254e095baca1a85dd81615f64e8c882db65c6732fb49aec75f9eb1c15f2b352c12e98e61eb547b2c4e0b0f80f07218bca7be35048d93c2b45bdedf0dbe4122f27b2c4e0b03af8d69c36c3f84f6334cd7805ef058f669be323f7bc33538249e9a0b050fd948b7bbbc7b2695e2b403bd8f40a3e84314bcd5afd769b7e934a9d55e6cf0d82d1e2b27bde8b5a75192d875978d09b73aaa7b03c2e74acf8858bd1a0915b0bf54ecf478c93c7f5626b14612b3da3c0e27058be99de0da6dd87d6a356e5b499085c3aab523a99e0099e7a2edb33cce0d92e47179023a295f3f41c5debada5f215387cd59607a4c860779cb9c6d34164f19cfc9b8d0a5ae0717fdd587eef0ff7c5ce4f03c1bb7cef55a98ac7d059fd506c0a3e90de73f47a69de2f194ed3a01f3d768d33c0ea7757be8287cef19d68321b6faec02a73f2fa69deab7e8a53c67058bc2ffb6183d1d039deab4693cd7824021b6dbde3f7dfb8aaf60727a3d56fb6f8f56cfd0e87a65ae0146a9dbfe60daef883)
(br 75
(pk 8 30 0x42731894d4968bf7bd9f5981c8621ba0ca64e1fef8f1c1bbc2cd095c6cb5a81e2dcbbe4bb4ec2388a61c0bf63f274420e0c0b65f2e501d3ac5e715552d610b14d9ee519c4eaadfae8d81df64e9de52cb96be454bc069e1e71d4794f3dbe0cd584dfbaf90380f649e2a4ebde5a7a329a1e78bec0bee25c12b2778fdef14fe81eaa329aa727b7e072d1f10407adc073d973bcae27058f6ec173bd66af)
(br 151
(pk 7 29 0x2ed914c062cad25ef04a7615b26bc0e0baedca15b5caa768b8244bcb9ee060f179162b7418d9152ba2c0f568d075ae8b03c0c020715f568f46a4a38c301fe91d3bafa018c32b5d1b47af8cbebaa91dee038b492bcb68f4681d3b55acbc80a62151b6b9e270185ebe3e30dd818af2fae91c7c2c0af367cd2ec54f4459335718831f4ef356159491ea1)
(br 143
(pk 8 25 0x11c1b552666a8dd4830f2c32e8310e0c2815de8d310c345fed58f22bc78bd9e7a5529db8bccfbadfb0aad648ec08d41c63612ecb3cb6cb7b82c1b17d501dd02a3a4cd4b2e505af9af62f38bf840975613a696fd25ec3db5590224cd552647a9b702c1a55df36c97060eaf20d966b970afbf2412d5609f7d7c0f0374e44aa8329059a9b79f74399e5de7e49a4ac5b6199deb703a0a3564aa2b3506493d04a78cf35e9adc56f68b591b1dc1214e791ff452dd5336bb020b3f61ca756b691ba78304b18b7e8d491d29cef05320751631038365bce5b55aa94e493d756584651adf8f8f217055d9b)
(pk 9 34 0x659dd1af9edf5d0581b31f32d96767de733dafee53968b83aa7870568b5896f3d0eea13c9aa9565a43968ea4cfd9259cfdcfa926bbc820dc113bcd40f1e96d2412326bcd6783a560bf9c8f2f7b84f54a9972c72b7e8e67789d96f396d745e8f5505fd924a4a72a1d1f0d5e436303749dcd05a9d17840db5035d1385e470319412dbde090e95dbf346f858fa787ebcebab46af20b03b2f4c9aef798b4f477478748f16a9b5e62c81798a9ed4e0020dc71f4d795b2e074923eebe4cbd9e789de76590d345a1636001cfa6a5a3c67155565d4ef3b2c862749ad0e9de0b32058f836cf4f29d3504ae322b79c9a8b58e398258c95d0ec52dbcd4de7cf5506e4d594cd49e2d32cb81c86cb2ce5b3bc3ef71e8ee6bcd1505bf4274982d34559fe7be7ebe108afb4d8e8501475bf764587f24ef0d97613858bdddc9e79308fbdc8e611b30e5b7f560df9879f34db7ecfdf17e9c33835783265de57d04129a0b0fa495e3d031e4123d035d3a8ad24b3b0e7bce032f29fcc1b0a4f30ddadc06d483eedfd9)))))))
(br 212
(br 156
(pk 9 34 0x1669566868e6c69b7b81a5f1791c9af625d68ee05b2a2051d4780e25c2c5f32752abc896e8ba15a85eaf0775232f70e95e7b59059215aebcc130e31ada068d67def7baca78178806b2165771158751a8f2ce79a99d29af8cf0a1223991793d084d4c71585cf194905985e4796a2125225e7c394d34bc439d5352dd0158c7421ba9af79b18fcf7c36c2d933e34a4d44a037546b5c2cae322f12cd02f133a4f2bedc1d079b20ed2784b555e679c1949ef9a034f3f13d37dcf75bb1544d49e6d836307789be095f314090582cd028fa0882430dee7db702c6856c26747f36dae20e342199850fef21d7d2bf81f5095ee2df5961eb2a0a342c3a85a3f08d50e92ba605c4af36c1a1a436e278ee122d8120f3c4f8921c172e71f333cb47d3d93d8c3eac9e4333f9ede60ec771793d8a0912eba9334b264069adfadad7139fdc4774782c0b0e3ea66f31912e92a25781d8a2f27fbc13bfbce5b715561e1d61679289f129ab2df31b2e32075fff)
(br 126
(pk 9 33 0x52095b8c87d4527fa7defdee4cc523a25c0f14d58c47e4a84420e5940a97882b4138cd988f6b27e12e3a326a9af77f0d4c4a67eef2dd4d44a59e3f194d0ec4a05b54d0249c6a7fcbb7c4fa6625f5e868141cabc5499b60c9be6a21aa78f8176e4d138a9029b62a66930fd385e84f7995d1aa1d741e715b8d61cc4f62509ea858b785e68b02e9d1e140736c53d8226d8481e5bdd71511a8f8d565c66977c726978cbdc6fdba666235190512ede5c4f102d54ec54d8bde38c40ea2930ffbcee36c180e6d5516322f4d67b096e2b25538ce5def30d979d3389af4d34ea5bb50effc53b2e85ce83b275ddc86c50494e8b3c149e604eaf343bde9a6b2418a696c568b5162bf83e5eff24d3728c9e668af745efb2cea3dc38247fc243a507c0dfe4a841f19aa3f87cf69e7bd0c0bc62ef9aa44a19dfcf1fd8788c30e77b508f568b1554bf52fac57fa5536bdd1e25427d8a89d443ef9359261b22103239f825e48968935ec0e874f15c1b895fc86ab1868eb9d8a6b4f757cff53b7efd2db093c7fe158a50977e0cab5277b8b7d9eaf)
(br 120
(pk 8 32 0x235674db7e25aad753949a29ed96f1dbec252d096c5564c9fe8689607713fe1cef0caf863824a3e11a496981d44b3a0b9d0e95ca4beb2c56f9de872f33eacfe263a1b7e4219a6cd4fedf0f92a094aaa9d840ca184b8a220dc92d1e5b3d866926a0721539fdbe1f631cd0d5333a14050facd4ba1cae52ab35828f2f9dc59a62d9d7d3652573f819deab43b6dc4d4ac32af)
(br 114
(br 186
(pk 7 19 0x10a9c25294fd896328225b9c065671473083de66d8483b07c12df12e4e9297cae310cffb19fe29065797cb4220c8fbc70ad2fbcc364f78177999ffa7137b6fb3fc27634ec7eab2a889b60c2c763315b0b91c4aa4ffba3fcb4ae5f4458f88c2f457fbec3ab7076e2fb64cd2aa76f92bca566473bc2e5f702bad74921592f)
(pk 9 29 0x35e0feadfd6ec50502d9251fe8a1def0cd1aa70c31f83df03e14f6b70363043365287065f13da967d7b0ad80dde5df32698b764968b2fe643107d1f031d69e09b5aa9d0ef31a8d455ae9e2b5390e9bdb13ecc3bc95b852dc223cee9796e632dcc4c81dd3c2faf13d37bb81f493b828578a096e94938a5d3e8772f2de1c31f5ef353cc7ff0af75feb753b7de6f5e7b43b6cb4ef715789e5726fbc9d2f8762101497fd64befe053218d11fe689708b3ba9b4682a926c917974be8e030287d84b556931951047fde62f2fa4b18c294ab1f578eef061c429a6fa47d21f5bae778ea5c5ea20dcae0a8d3193def6a125d515f3db52effa4534206aa578e0890c7ba73fd7484c6fe2fdb4b6ad076f35926838bfbe27ad83fef248c705fa42f7866f32195e6aef022ba644dff0650ddb737c53571a0f63e43ff2bd256fc45f512ebda9c9a6412f796c0eabc51ebee95e1c97))
(pk 9 30 0x7ff31642bf5e6051f2de974d907097d3cb7472d11e89fe5a16ffc681c625f55e79228b0cc4f93a171897de7e203573fcbd250e2345ec6a726e1459669459c7ccf1701a907dde4229f3d7cb7fd01d99116f1ccdce3197aacbea73de4687556a71de3f1f5bedb7e0ab2a6c634a3dd8cbca7062f99590be95f8f82adc6527fdf6cd821efb63f6fdfe1f4d9a29d2fb5c5e79a17d51cd160b8fccacc1e57185ac65e5f538469833d8c249427b77b90bf40ee216ccaf96eef07e641ea7558220c58793ac63bac95ca5246453b0c17cb5d545eb232fb57c5294836e29f396fc58b36990d441f2bbdefe55b5e0fa7a1c9729832a70469ffabc2dfea2477530f8193dc4068534f6c2b7056f8a5fd4e1466fa6bd84fe9a12f759ffdd08ed725cf0ce13bc5e98edb8233cc8c4be896c60783b0481d5608b89f23f33d1c320c3faa17710ac485b042eab7144bf3490747ea5666bf412e650d33fdfc0a4d834f02f7712b5e26a927b3d16077435e6b6c550e07559de2f51597e92b89082d37777d14d7bb8c1127ae81f112b29c5a0dc584a4af5b8228d3bcc603cf8f35)))))
(br 232
(br 156
(br 166
(pk 7 21 0x30a1f0a5352395e549bc48116d9bfc4ac28751354919bdc48a6e1128cde4fb86937cc4713ef8fe64c3f22f3150e2da3b866944bff44811fe4c6b25763adf2df238195e9e03254392689a9657f53149972a1)
(pk 9 28 0x628481afc387bdee9831bdcd190c958961f14ea257f710ead298740ecf3a909fd1ef5e3279df59129fffca673052b6a612d405bdecf00a259ac12d82ab40d269a1c4179532b591e42464851e1463214681cceb7d64f7a51cd4b82c0d5fb181cd26a52bc8e013a908cd33f844ba64a45f456073ccd19217b02b54793f5f9ae4386425e4d51e8963ca1d1ea656b3cb8ffcf03acb7c094a426a98e3e93bea3c16a5cf6867f3effbce7927cd05a8acb2e425f0359771ef7f039d484be3ea3a3c64df5945f44b95e6ac51d79b8c127707d0a3f21597b8972bc12327bf3c9ac65f29ef8b797478ac0d5fe795a6e28c63eb2e98ffe158058a5f79c86b36a4f089976bf13e31e29edc47b2afc3ab34b9259a90a49e49e3b9648425fe5e29ad517f80e4dbf4cde60a8749023c4cf090ea0cee579254548567e497f8599e07b2022c60b2cd2e1145d4c8b30b31825e6fe7f856945545f2f3818bdbe04a8ad3cc5e8ea661238bc2d2566684afec2f5e139d61d2db0ef967a4d2407633fd5e0603a21ad9d74fbb))
(br 126
(br 159
(pk 8 28 0x1ca45b52050ea2629aa6640eb81cf992e39e3be682edf2f0a5473df2e2073bc2b7b06ab24bf93708074fcd4e424967a78ee65dafe9bd957be87462e20ecfd06a5d12f5ef9499deb457e12793688eeab14bf90a9d5c28e79903799093df2a744d92ac19a456481cef4be92b7d850e4f53351f0f9cf51592117a269b7c3aeee9a7b2181c4e7f279347de6a7ff1ee94d73f126da09611795030ad586bca9e67e8f6171536bdd6382fa4e9dc87097ab7b05c7eaac2759aff2049ec97fc92ab070c43e4aff1fbce9dd33c0fa393d972db089e4929d48faaab4993549ff64ef03fb)
(pk 8 33 0x3bb84eba6c7d1893adf9f2b44ad7e20746a4a4c4fb7cc2e23a78e774cc1642c2b513f34a63e7bdfc4af635ba3df553ca744a6842a9af73517a6c0f45b8b7d977ca99399eb34e590cc4f90c0edf45a9d4484f61d89e8dc167b050768712e051f16d302f8812896dc59de18b51d4aedbd735c5f349b27b14110495cef4d6fcb5c4d41e713f8fd65f9060172e614a27ff46e9b4ccfe4f4d13e9203ba7f8f8973d95c4b0e7791cc94e2c85194d5d07e67f9ab3e59cea935951558bd25161d6581a6c2e577bb2e473bdfa32df712af3df25df33fe9d5e02fe90aea9))
(br 120
(pk 8 27 0xbe875959f17cfcba94e2af152ea96fcaad72b8ccd88b07b18df83fc7cf2cf082765a6dfaf9597af55ba8d5d95e63a7211773cafdf0eefe009ae57949fd84c90c10f783ccbbcbadf06e7f43aebcb390a9677a6dc4128d5d84baeff95e52561aebe5d57c798c7c7facc5425540f6a67894cac85014244f9ec7703c4b95e5f4117dde633f5aa182da69313e6a2ceec641e57039ec310c426e9fa7b2953a45061dbe04ae852eeff3c560c6309d67c4868f1ec7ccff907e88961c63889c6c9083f25bf0b3ffed8c6ef07d7ca45374af2f)
(br 114
(br 204
(pk 8 26 0x4f039d4562d93e99a1af3a56b8d6a9ed27fe7f938d536fe92175891c259b4e278315e4aa49bc45fae9b552d2683c86056af1cff2f1ff341121aadece20c6b3309727c23959682ba80c1de32646a4c1c5b0ebbc5ba21ed1b761d1fa66e5517e87c5c012cd43e9a6ad1bc56518aabf47ea2072d9341bf89b4a1f3d9760cc9481fe324932683a73fd3d8c328205a759f3)
(br 198
(pk 7 22 0x15f8a5fc292272383b73a27cba840cc618c0e6bbc6357179fec214054b644b0ef327974be2ecdff2117ac90eff4f2db51e74a57853fa177fa36ade6d7710307524e2521d3023257ab5363bb)
(pk 9 33 0x25490cd26e22b3d98c644f87313be40cff32472930f6318ec4b67fd93553e298668c6ae58abc088bd37ce558765dae8f8fe5786bc49bc2312bc57ebf2ca1190ea8a9ffcab0ecc2424f27c5dff0447c4f57022bb2bb5df2e2ba0c5705f36bc79d5bfcbb25640ca3f22f03b0f0a6ebd83b318cbcebe38851795cbe7699d01a383b73aab49db17c1f4d0578e5da4bdb1a1d749b849a633261469de0a088cae742125dd011c6ecbbba82f1c64639ab318f083cc2f9550b81b890b14c2022552152f6a7e94a372f8c41575c5afd0e4a42215de2976d43f6de12b389a9b6bb9a5d830ecc24adb5786bff640617b195c7e5797c641457e74dddc07327524bc574d8c524a2f578ca4c58e1096ad4dd1298d0887654e0656d35d8ee19aac8e48a51f4ae61e2b2ba27d254f349316cd2b92bf9248d52125cde2a2a72159779fe9f855563bceb6bb8cb48e7f6dbc752e912db881d73bfdf26329cd3bcc256f3210a9796d4f3e8a522b17c3ac9750c1f6179a1d648522ba4f7b1266bfe9d7c97)))
(br 153
(pk 7 22 0x1d28aebb2b3c752ab7b928b425ff4f3c75b21953a21953921fab40e6747349a65f590347bbc5dc924ad613bd267f8c91c074a1d771a8acd347fbc52f72f0c9dc5fdf0bc7cff6f99f04b6b25306e23bf9a9c934f35)
(br 186
(br 96
(pk 8 26 0x43814b6e72c7c7f7e781e0325cce81d34773d8e65105f34489c5e26874f6ab17afa914a392788a5082b4252c2012c4cacc6cf74f35929bb12a259ebb8f0bd9ebb6fbbc7becc8e19499d42ed7f9e598518832ff828b2918b5f9343ab348b8a4ca73c1424cfab0cc90974279c7b2bdf0ad6632cf7799e4d990633cc92fe85f03254d3bf3c22293da36ec3dfc77b8962efdd9e42b9cbed749599491bfe5e198f63)
(pk 9 32 0xc22dc12ec1f85c54c6640f717eac958029478ffe5f66d44b4daa80385a8f608d98bfe717d6f3c3e03044285ff31ec2d516ffbcf7afe15948eab49b34db7e2ce5f5b0b57c181c78528f7c25f16fcdae9b49076bb2a899a37e173212af83b4dac735d7e931527425bce6e36fc1c65f998cf5f921d3bc6e306ab8216c146dd973fe80e1d1d33596f3f10c928bb5a0631353719de87510ce79352b8bce0ec3b073680200af9defd31c4b094c81de6b3350a0c82874ef498b59aedc40ec866121962a348bb85c2f8caec2e272b86716b309056c24b34b3cfb7e7f98cae6b161f234c77616e7a6b8838203191383de733d356e22112f35959f06e4ef982411f6fc019b250bb3d545fb301f02b25e4582894cc798565ba0f7ab994d7981d768d3dad07ebe9a0c3e2f20d58121493fa4a8f0448fbaa4c25f1eee2c6aa5e17a579c0cc24aa41465968f045fab28b17ee9cc01678c8028e5d520fb7d741e5d0619030a1967b19741ccea1))
(pk 7 24 0xab4cc1bddc4bbfe2731a4c51cf31a52ea4cbc31998d01bf844dd2b1531857fe5773a439a7f92819497e0887843221ff98d087f03617e90a35ff0e9e18d66681bbc063bc18ed59df73a4acd2603a282c2f1dceb5fa25e79fc0e03b25dc69080d3cae19ae85)))))))
(br 252
(br 126
(br 159
(pk 8 29 0x45bcca586fd1752c629db3e06863628dc23a4587ae6bf10f6c314c6cae32778c5be84d735ffff53b58b3f9e21e27718f108c3f36bfb8c30b613ddb68dc12cf47ac8cb2c560751716bd513fe4f33501b5d4b0be46b9e13d53bcffb3f64d7f8d9ee0d333bd65becfa765b479fe647d55e787cfe2cf75245aff5382cb69a2e2d0589cfebadf510fb514f7c12a2b21f4d2cfe647bd85b4cb693039d41227558ca4aa9fd7544ac2b3d24a13cd353cfccf899c59f90c84524f2146efbcb1782dee678320cd26e14a5d29d39566fa25e53bc7a299a257b2b8c8f69e292b32ea72904e78627f3e87e861face2926bfa9c57e626ebb95e63e2ae5cd47b271f4b3be53b0fe11ab0f109d1ecb9795)
(pk 9 32 0x1aca6a7f139dfc574ea32df14a8d599e8b7e9df46730d22cb5a522f152786a4ecfbdea8b5fa2727ef81cbb560ce8a684e16409ee0c6d28e2e51b1f4ef3a82c65742ed716a781df27f06e6d9149852fd895ae6ab22a9b4e593d99f5534ea41060dc644a99d5817ecc3ee4749a4967f415a6cf1fe6a9da9de25615355a69814923bf516df192bdd3f0f8fd4d7db0ca4547fe66781685dc57a64acf99d0cd56361f01988fd0d6fa881f06fe257ddd2cc9194233e94559e474913bdc2b4db7ed73aa4c3526f32eb7d2685c46167a5715a255221067a09da67e06a76f8bd452677a485d3632f73f5482dc5f2f3678f55e1399eaa5b6593deefd1383a55684ef74d7f1293c18150ed7e0ec7a27c11190ea9ba9fa0d10c0de9f7e93491163e3d0446574124f57894bccf5383a147a27dae1b999654fe60fbce6c43a5357b076c596a6d1f9ed7557c8fa9a7b3a89c3e0b1eaef1165ef16df2115115ae618ce2a058feca430cecf4acbbe4cfe38409c2d38333205f2a8b3c4a9e891ea1ff))
(br 114
(br 134
(pk 7 32 0xd746b09beae615b5d886083993d55883b9b512baec87bcc86b141353da4866df076b2c29d9d2b30ba963f7e8d8c2955e4715ea5f255495b58c2f0f9ed1bb08af965b4d424c60ed7c59baaabb250fffec60c7f1ae5eff1b30a5352d9ff546b361f831ecb58cef3feccd)
(br 158
(pk 8 25 0x415f15aa96709fa76f3bde778fab11b6f8549d741576e2b2a3494a692179b1672cf094f37fe1ffd82b85c59f30ad411394b51f67583128f4a70bafa385555266a92fb71868f66a050f7fe36a6e05842a77a3733a2b702b179d281cff5fe2a2df26d4c3e40874c35892832cdc569b6930e6b7ec61e3046a0c4ff0ad81f954997c0d449dbe7490f5ce86a96e50975b6dd5169fd1c9b3552c60d9ff4dbed7e06e53bc2eba92b23d2f)
(pk 9 30 0x2d4ab326e4cea7ea38a9fc4aef3da4895a8126432ff1f439ca598c84e103e0d48941e2a84d90ea77f8e844a5d8321ab86564970a52abc7f5f16b8928749d3bc630a9225798052464ad0e5785b4a192b7159e10fb64061f2bd48957c753bcf60ec4b8ebd225f2b87d08e74dbea71e89376a27f3fc29ec5aef7be89f2b80fdf07d0bcca4255d9f5be1f0605e99edf23f3fb7d4e0a43294711df6a2752d445d9daef3b7cffc2a72979a48d94f64637fb8d99365225d667a297fabc0921af84406eec12c6534a3def9de5738c90ba1cff710b9d5094cf4af10a93e5c096af9fefeb25e1d62a096da367b4949a9a912990f8a6a6ec3d5955cfd2bc1fff2712a39cb6457e2351097b0af8c294553b2385dca2746ed76f87d66343fa17e8ca351bac83036ffe62ccc536d70371b11afcdd)))
(br 120
(pk 8 31 0x1516d48c64a42ba5f3bcff1f239855e0664b68db887a5dd5a764a8d128725a446cdf1f38fc976fe57a1cbe77ac90979ff1717c4fd5b46a1adf967e5667fd549848b7ebcbb652e759cbbf6192a6b8020c94099b6fcf6a277a4b7d1e5b1955a19bf2d496b92eef90ea4cb39f80e1b2d5210c3f1571badf849de88abc7bc43e20aaabb2d84736805066baedfa44bb1639bb3a3cb6aab3e39fa9b3f529ffc4cec4b38c101b066a328667509c457dd0781f928346b8c5b5cf68f44b49193bc54b6aadf5d8ef07b19ae7a71595fe4a2a769335ddb3bc6393394ef429b127671e553997808aefaf03d24641d873bd057f3c446e926777af7bc0fa7)
(br 156
(pk 9 25 0x308fa8d12e27c9ea21b0280729cdcf5a4368ac807aa0ca29e4d52941d99a4cd5240a8749bf94dd446b7e9a121a2d09322110d429486fb8841c86271d6f9ba035d29ad4926e13ff10420cf3bf9fbdcc3108e8eb4c06531a2a3fd92bc43c432bb46ac95ff60daec9b4d74ab0e5141203d933c1a6635e259a95126852cfb935eee2421d051fbfa5cfbfc956a3c87908360c6321257b8fa4291d65be7b43812327543dda638ee2771108a91dbe875dbe5e77404569d48dba18eed9ebb1e24aafca4841b671b5d7b592f10b94c671e24b313be5447e0afe2c848973dbeb9cff04e2535a31bf8743ee15912a9209f87dff3fe49855ce754f3e6803dfa509dfd44ea92f333f09ef65ae2da12ebc3f63aa9fb62b87b5a6744bb8bdf4c0877531d4959259a2bc3a89844fb88ee6a922ab21203320d7e5f344fbe4f6613ea48fdbe877af1b1912e4d4966afe16d3c4f513dbf925bd78973544b67a3c67fca6f5e99a8b093c772d9af7f9fefe27dc4ae754981d12c4b8c844aa2f21a1cfe249dd3de64dc247997cdd5f)
(br 180
(br 96
(pk 9 30 0x4d2923a442e0212934197b7fca00dd14fd974fc1c9625a71e3fc381253766fdc486344ae25453447f8218d765eb42d2f2fef95e2efffcca7fa1297d9208fdfe414a2fefbf536a24db2428b4395e5b8461e24a06437ea896acb7c85ebde6094385309674daecb48688bdef395debe9c076060021198e02331defee37be92b9deb34c08bcf227bf89583f5ad78b38ebb49fd05ec8c3f25acc0d18762274a8874b0ac9885c4ef2face237fd2d4392a99dea44afb71159b26fce2fd52ae1091860549903faf3b9455851a39e6d0b57dfebb2bc9b06038d592f29ac82a34735cf054e4dbfc7d7113a9306b3348b6bf215517c194a22476147a9c88c6911712b2366ddcf09cfef3434ae876f87b7f0ef74ea5f04e17fc7ec29b4a25822058c1dd297d1263522fbfc4fb7e9995cef0937ea5ca6ec5d275a28af9687642048eebb2b82ae8b58c185364b3bc551ec2396abe4e655912fa4a0e787b7f10b5ead93fd5e0e8b7655dd7f8253340faf4f)
(pk 9 29 0xb361a1a15a5bb389e62dfbccff258882bafc4cf1fc9a442b4d8ad53cdf455db7e8ddee3ac15112714a6bfc84948bb825856227236ed330d3936090ba18566a06089fabe15a55988b4d86ecee741a4943a9b5950d67cae3a267e22936138eaa2b48dce538d3fc62b299d52ef1d9f5146dd8b0fc2f9dc5fce05cff9beab8c4f8889d9b4ac8610f8848ba864b67ebcba731be3a138e39fcf4a213e75d9ffe717f2cec9af4b59463592a768e967be564acb39b09e4e618aacae719de66367b5fdcbc01d3469ab7e9b617b90c12b9f3c4edf13d29254dbf345f2f1cc9a4aa4c34e1793d080d34b2c2496e2f37b7f19fc5ee9b59f9c2b4d030a29bc7010ae96c2748e68d8b8261cb2ecb3a657052edceece2b571a2c23d31710dba392c2f3b84e1deefb83b856bf74fc3fdf8774f8f))
(br 186
(br 96
(pk 8 30 0x37ef1d7d12910fbde07711860cdfa524b5a3baca9d560fc90c7fe690a3c5212e534e1999d79ac536f72381c0df29a8bba29eec380c636bf16c10e313be4cebcd343e6531c8e890904ab51a496577bd12010eaad666b7dde0e929d40ee292317eb5fac90937fd750e8f0a47844e2524a3f7b82525afd0e15ff87dfab376044940eaf30b5cff02e6497597b8fc0e4ab425f8a258bea755a93092aac1d94cd3fc3b24525f779377c194a1d7159217fc68094d21e3e91dee4a9994b895e7792e4ddf49034e84c76e33bc98e1147dcef5ee239b7d4ba9de3898fef9a145b0f9e33e344ee24e9ec772ce8213f991c63f90095e17290aafae8823e7b44a116a6d92f)
(pk 8 24 0x2d2ec2495e67b0e8e606521892a4d6dae174db18b78cd1692d112d5894b5ae5eb21fc9168ad641229c239a2c0c3aab53afa4b3c5f3258377cb7e177da4ba1d4ea204fbceab2578e6f39deab32421781b7eab4cc2e4ea48c8f7f31792a2de712e15f592bc877c15b3fde14420bc192dd0cd1657b0be4548e6bf3fda8115a4a8d2748525be2d158e674a89ec29de57cf15e53e607eed397390de304062b33e9562472921138aa0bce64ff596179cef5891d4ecb4114fff673433cca1d6937fc8f4d097abba5d2a4d0ec4af62d77acb7c9a5e7fb7c7cfd5387dfed4034d2ff175f01))
(pk 7 23 0xbbe287592ed0e0c06a4e2be5dc91657c0ee975285e92ae019977897f406ff43a12ee10cabc4390a34ae64bbab7ff92d2830e35b5620964eb0a48956c0d23dd1fb772624ee9d7936c624fc95f89243b4d3bf3c01ad4cd2a4ce2af9e67e101d1296fd25e7ef039fc7721410f89d6574280457dfcbb92448d9d764eff86709fe7c830a037fcd15eef4f)))))))
(br 171
(br 114
(pk 8 35 0x4346bf659b5cbe7e430421b3b29659b2cbfa411fb5cfe54be920dd3b15a225a39b6f0ae8c85cc31fbec0e436f830385ad9178fa877ea34aff90b382153ca50ccb3bb4ec1ba22a59076ced15967c2f946967fa5f0342fca5d27830fea967e6037d95ee25f0b8fe8536e903febc488fdb90cbe092ad6e929ef3128384cc18f509a928aef96e641b6bcd06cd7e49bbb12abc9c9a33e71e7a60449c78fae5a4ab35979d37358a35b72cabc869143936ede74e79ca6ab25610f9feec6a9e27844a6b4be421b5395603388d8b3edbfaddbe5f5304fc45ef39504e5e3a71538d018bcbf54bb3546ade9dcac2615312e944ab47f5b9a02f357736c2aa4362adde64a647b49b0875f63f7e86d4ec56f90968cc963)
(br 159
(pk 7 36 0x249a2accc6abae59de3a76ba073aa4debc92dee5a4a25c257b7c85e64d2d7918f3c8279a713da9fbc4a7f39679659e5c3bc78d8fe3e2f1e54f0e30bc85d4e1e69cd5059ef96165f5de71a978f3e667b194e3f0ac9c922e2f557b92cda63d9369dbeb24a57b2e3d3f99)
(br 204
(pk 8 39 0xfa0b96d66fb0e89779c734edf2c74c7e072e4b190313ef7d0cdbe6d8d856947b343ed92c8b69a358aee34db7c829401b2a247aabc21358cfa1431b5088368631e5d247b11bc566f34cceac502528069be525be171e8c6fe432f12c78655e870196695e72ed6cea5a612b06eca3524d4651e1afe686cb609aae724fdf482957ec500422bb1b77384a3e9886730160966951e326ad78d4e2932d35412da3c651a8797186ec641e5da69e94d1a5e728261f3c9a999fd1ecf7e8ad266379b5c4b851a2f191e84f25961cda81e1f4f0ea0c0dd9a5267be4db253ee31e767e39347c82d4b3bb490cabd0f4e15094fdaf847d4987efe7287f899f35bf7e93dee9b16979974e2793a4bcc35a6af79)
(pk 9 29 0x139c6cc84b3c2f379cc6171afcbce9b3a5851e8704494ac4eafab30f81f4374ba068931b2ecfcda21c7c9574af592d0e9799e3221ba630dbce730cf98ece9374af596786c1131be42ecdaf5ef379d069c42b779964bd9ef1c1e004bd1ab2c239bce5b185e6ea6b04abf0fa9d76ec6a1f03bf585e6871f48286c12d7564240f978eeba7b7eb0aed4f112cb096a9caa9b53e5dbe6ba15d29c7ce507138f1e3c0e6a1b39b2c42b60f9799e641ff379a61a8ac71012492e031f0c8c96b64b04e5590b9784fe7209cd743679a734c54f1e934bb921dd346dbe15e4a3692f60fa9edcb721048978d104367d2c28d6bf044f6ba27eac5bbcc383e578fd663d0d8971f4872e29cee2f03c7a6379debe3cba5584a1c8db749cf24c7d439ed65e3a4bd7b88519f7498f6e49682208d8352e0527dd81e8d591783b1ddd453cd2c909798c87df21f3c1f4d925d08a3c9987af69e17a4a1d9f6e31ba8f6146396e0a1ec932105ee68abf5bdd09731be9e7be4df39b8cc3f3c9ab779d1e3679f5f82fcff5e539139f2267b5f81c36f3790fa12f3438c4e795b9b8d75e692579918d4e08825856e5794f2576539263ee9e60e0bc98fd3db))))
(br 155
(br 180
(pk 9 27 0x554d1fd1eecea58e66a5a5ff77af6294b88562f80b6d3698e09ba6d8e6f7a67bc447563004be0918c9b8487b655525adf9af7ba6f3ca6cf2f8cec552c0def049a53bb4e39d8fcb29c6925a37baf5e0a6a095580f64fe67f12ecd19f344f11658e27a5dcf59479a965844e9e5638e10befeb79b04cff7166eefc2f84aea3d6955bf6d9578a0a683b30b701234f1eca3cf71d59b7ec243e5cf38e77d2b89e2c15e7888e7a0aecf67f7deda6c4e3f0f4ee04faf65a3fce0371445f6cf949fcf7cd8a97d4d859604d53be984ee2b0e89d04af9722d748b5a6a914edf65278f54dfa7b08df8f713fa1d75964323804d597412a3576974afb65562b09a829fcfc45a96d47edb47bec5bee4e2fb3c5f6a8138aa832e969ec0d069d35e429aa350fd02a5bf5f7840abfaed4c9def033bcb66caa3a1fc342d3d5720d9308d56f1af79753caebb3bcb54cea0766097c28dcf2b206472d5df126f9cc6a70b)
(pk 9 34 0x14c5a53024289f079e5bef9c72b89ccf716a6d8f8571e679913a5ae334b3df81374b74d1c7bb4e710b136dbbb53b2eaf1ab7c9d4382465643edf95eba7737c14af4f14e2b061f5d67def05b2c5e6a7bd3dc5e46285059e50e25c3346b7ecb8c9a9de1f420589a5b0451f9e795d5baca963c858ca6d54c5aba627ed9377d97c2351f83381c9dcaa73c85acd49fc17e3a9cf68952e4333ae744f86695beacb14bb6d27411417bbde4f2eab98d9e678efbe2aeecd79cab530929bbc35149f82d9e9ab317d333a093f99ec6f72794cf6ef5a6f969de8b06592ee1072df4877f1f5f1ed1a26b1b15bfdf15d093428a5e43db9dba25c4f8ee06420eb229a366e78790adf872690eb474f74f0a56b7c849e16002174c9e27d0e574db709b76e74b425eee109e4e9b0356676b897bdc9af773a25c131b93429c51c4f6a17c396684f78e97dfc88a5d93c5f66f70593a3f30d1bb7ee206813d))
(br 107
(br 159
(pk 8 22 0x26ebcc2d87bdde70768f417bceff7d2d6f8123b95cb56416367f33d543e62d39ae84d5e41df5c0e5719555d493d19f740dbe7f4f33d0e9ab2074953812631f07548fe6493764da06c1a6d32679f75be4f4d19658f5e605e66f3526fc6e5d1f33d4cbb0e538fbde5704c97b91b89ca7ba5403cf19f381c1f77926c80d0e170e90c0f7b8f504162b29efa69df4790727824ef595ac085b3564364d2181edbcf3ce0c123d86dfc523e1a95acb3eeb2e531933cacd43e7f8b4788b59de47db2513562915e48243eba14c99a7f7cb2c1a67bcd3ccf33c6c5b4ccf8f3cc2ccf7926b7d3cab6a18f3f14cf42b221fe47ccffdd70f31237f973c120b79cc667d999f36aa69)
(pk 8 27 0x2c87b340f65cf28b356fdeedf2c87a03cdf78d56a3d122745a9c0fc2604ef2b87c55be5fc560cc29ea613cf43d439e51659d53544bdc187b243a0fa8bba79b203ab13ddef3a1029691def7ea9bed84ef55990f53465eea7e60fa0799d2043a329277a17ca696b7f3c3c832ce3c1837b6df46e893bc31d973c816fecb33fce8b4340f2ad5bdd85bf4933a3285d47f67aecf7ad0838456b4ea8f5bb6c3b4c1632728caaa9dbe3393a572aa7a683a7a779fc0e3aad79c1615adbdc189b4c7c1f04a6bdde62a675764f05d5b1916af))
(br 91
(pk 8 30 0x1cb9e5a07aad1a570448e8f0535179e4bb9a67dd15fe63d1387f89769e27aed56571979d361f46aabf8f7b3be05d5ea54e538cae9de092c73de73dcb668bc6fd3bdfcc2753bf9247c4d1b4f13568b43bae51467728b5deab2bebdaa9a9fd48f23cb562b2e27c32ef2eed8f4fe3bdefdf57cba53299a43d93bc778495e59fd3514bdd550f9e5d075baca470cd1a0a9d1c6686c0386db734166afd192fbf83a1de686f7c4d3d6dfb94dbe14e2604b6493534f1204110ccf61d26d365db65b55679760df5efafb7ea482bdd1e0727b7c66ac5fa705c5dd585cbfc51a0ab7478c94b2e3e3bcbe9d63)
(br 83
(pk 8 32 0x7967a349d06f94d23d8de632e502cf3635adf88e2fadf709dcf6a02735192fd30db1adc203055596c38611b46be5ef2d604ef054f02d747cab210f82cb67933dd2e51393df22d630cdeec3fa3c91fb60b1e8be0ec5353db0adc9a360116057caef7a79d48dd087182c906d6e07646b8dba93a8d49837e81e095b8f5ee872796d96f3a6dbf6155179de92195a0b1395c238da34ef4959059a3a0e8c0fe8c9aae8f5eeaadfb0a4acdd8beb2af)
(pk 8 37 0x14cfa63287612953bf415a0a1ceac25267555769aa71b055ba998c851a594e256d70aff5f2b37bb2e3ca19c6dde703c0df8f762f84b0c07c698c527b9e10508daba6c71bb0b26d3cf72f2ecc8365205bb9a2f86eab7e0d856beb418e8b58648ead406388db2e0b478bcc64f190317c4bbcd368f3c8bcc6320a7af919d5afd211e61c792fd3a48e9a81dfc0db091debc0f1dc9e8f65d6e63058bd1a01a769954288e65765adfa4a6c74d40e43beba1f009e279594e31a4e99eb5be92c2322f4d1e97cc25f17c84f4ef1979aedfc3f90c14f0ef1b5d9fcbf563a21a73503bf6c801aca366751e5a4ef113b2e3a0b29197993d4e7933d7c5fdf1e9a87d740eaf))))))))))
(br 72
(br 222
(br 67
(br 114
(pk 9 29 0xc91ae8b61f46d7528b7882479eed5e6f8f88423fdcf389781e9a71436f99f4eaaba1f94bf48df2aa6f2d25790639e4abae446637cf9884a45e3c9f9812d79de62e320fce0b181ab28041ba7699b3db643c9ec2a58c3362f26eda94565b074636f2bc57f98c784632b034fc6f25750fc0ce90da969a5b179d414c68759c63f924c59f0d50641eb977242e5d84e542bc2614a17e21ae13ca9c64b6714a00d543fe412e8ceb81a9ce92b8a7d77927b3c92b62f59b8967340f3cf2624e08bde72cee2fd171088c7f9e430eb08c9d2562ee5805345ea729ecc56e2c223fe9853c9ab3171b3ec01570dd55f0b69473552618e6ffd24abbe2f2a92a0bf7ec75292a7eabc9b6f3ff5c13955f1549d0f01d27f315210cc1ba96cf6d95879856ec9c845f369990fe22f857fa2f9510ffb88b9244bc4dec2ece752fa9e760313a4d3575962b1bd8d549e5b7985c331d4c6576587c3a469a544b84ff4235219279fe9f8c5c225e29a2710ff42e2fb3ab)
(br 126
(pk 7 21 0xf8c9b685246fcb8f4d4cb3ac830e6de79240417a19b32e5791db9ff55f241f736ff47bf6c423ef1a4d24d4b585f23d4d557b80429f6aa88a2504af70242cfbf4be3d62b2e94034205d1ae8aafbfd64de23819faab2e89351094850a49cb4be7580ca5eb8ff3c0a8242cf23a9695f25665df24755a6c94def7e21552edb2e47415b)
(pk 9 35 0x7f95e065f01ef8c6849565972b1e652c26352c94ad55bf590f95c1e1fbcd6c72e3a9c13ebaaa9cc6fd2519df69dc44d72531ed85d9e90adc0dbe88a96ab2559239d2cf95808945bcbcd79cf315b7bddf25d94ee6cc0df76d7ab5b818ae14427a65c4be46128715d665236237fb6c847b749b0364a6f7d83214edc47e6bd9bce0a2580fdb045f2413944acd265615f020d9e8d77cbde3139495597c0f628aa2406522e6a57fa01f3708ab2b2fbfc9464e3bce6bd90f715c5971566d05e9c73343f3ad134b00c8dcb2f7452d12d9767f5c04a737965fb66fb44a6b2ef78882eb2db19051d6896baf91ead9fe0c83ca5ddd595cd48d1178c14be011e86c273c012ee7dae093a4878f5f26323aca1d5bb7d0d1d60259bb456877f91a2536f70b81e15a6ca837b79e4332e65049a32e4f3aa5e7e90936cacc88808af4dc2cb2cd64bccda0f36c95fabb59b3c0dc8958c6f15af8be1fa55b2ed24c80c94012ab32eecbddfacb238658cf35f0c9097cbcdb195b3d4f)))
(br 217
(br 174
(pk 9 39 0x3c960b2747a521ddbfab2d65c8f1e1d0ccd42edb658ac7be3191020727519bf6f17fddfaf317d0879d50b0ed6e0f7ab1e963433245d4bfe79ab8170419a73523935d8275e4b53a09eca5020ecae925af1950bbdc7ac603b6fde63d12e87b74daeca48d96926a932d2b90d053c05817765d99932d5d250fabc5f7bee7863ff1763cc21623eacda0a530afb2e05e59368e2ff989e17dfad80b4a215d439191de365ca63c6504af7c97905fef7798f45ecb95dbf2db6c8c361d559040755efc7f850b2adbf32aa2f279eeb36a95269215291e95d25eef320e79853cb5545e32be412b97d972dc4cd03642b7afa524e88f6315b6d9606aa817754cd34d49ecb7987c0d777ff26d6d3b10dd230b7026dfb9fe23c5ef684431a3297d0ea9c9bfd46ee05ee0683d6209ffd6936af3df7e31b7975ca2b1782c7e43a78c94f1a7bb3d8dfa3da350a529ca57438caf49b51bbdd2fabb194cdfa757992895bdbfcf90ef79a8a51aed3312ffbccde6237a37278bdae67c78f6954e32312d88eeaf83)
(br 180
(pk 9 25 0x5beade37616f71f5241da4dbf17d1e12bc610b0764097ec8949d550ef36d85c9d6fdaeab23baa40bcb32e084a16b36e235d065dab83e8581775f27108bd79d2f795d9732f66293b3b7894de16d727654a58b94bf91f959640bba736ff3c5d9d9f3d251e67f17c959c733d77663988e4e254365d96c61f3073c250bc20708f3d8513fe71432b89c4aa40b5f0be16b2aed36a5c1526277bb8bfcb6eb2d6e121ca015906df80ccbf2b5c6f46f912ff85c12b2dff1cf4129552f0d4f6c63dc118a4ae924fa8d17d18c28dbaa463256fdfe2f06291eab8bf6461bb7605a37497b8f4f6bacf4c70a31a1cd10d765779892f3c8c114cddc64c702e68547976ea5a1390eeadd961facdf45aacbd38163d679671a6fd02093a5f21d1cd6e2f3f5a95c528caf0260b6c63499e6de52173ff7e37a33f51ebe0c25a596bdd24af5baaf091b81b7e5a39d92acffc249b197e683dfb26fdc8c0c5ac66f13d54f)
(br 156
(pk 6 17 0x3cff98a94840db60c438f1eccbc60721d6a4acbe4f7aea1d6c28878a6935769e25212f38bfd1847c97fa35f)
(br 126
(pk 8 28 0x1746ba37bc161c61d57d2ba93ab2e9335250508518fc6534759aa37552fae87d12756fc18bb560b0e258d17cd58ab2de37f129076aadf89f6292ee6a8dcde0dc4f6258712e674ea8d157ca9c3303aedb80b5f5a6179a1c3ae2420ab79211948349968aa25f2a727a6866f7b3e07b29c5e6824206272dd3df29302d380f3c1d8d70b9a7147e28f664872f2a8196eaf192fb3d35185f249b555bff)
(pk 9 26 0xbb67b2e5a4a63593aa358a7b0c8ac8d34299ed479f3d97ba65cbc2bc648425c4c76e7f9193e1c578bcee5d2e858f2dc562f2d0115e2bf2f241392853789f499d5f6bf45e4f194390b3c05ab55fbc9d6a751852c69fa3e4d7b1791ac83f6e2d92c388c7e8d594f69b6bacc4ede5da6646f15d3ae288442150f264d21a7ff0259eb138f99bd4e4f25266c6750291aae1c1f0bd8d0e4f2af3c8771cabba79dd2a74d2b815188c3b3b8318c95560a7b070c50905713dffad1091fc48d35e359438eb8a7f9881cab7b11db95cb49701aea902b88bcaeb704a6ac48e46bab32437ff88f3cb6cb27ae95c46064f0cccd7495e32ec39d4cf572ebd84e49f1030cde6cb439abed1795cf7efab315ef5a7192af0b0a98c940d9732e4a5d3f49118cc17e93c3b567dc988d5cde01d1ad29ffdef5f)))))
(br 97
(br 155
(pk 8 28 0x478dbdee8554e06b094a1a13d9dd8f2cc3b2e9e8adc9bf571c9bd8454a50d1ee7963c104bce53ed8bb1be20e6971e839733ce65d37accbc3903ee974f59f7bc12f38bd976d976af5413a9c3a575b9e331037be3d04e28639b6c29042ff76dae967760b342195e3c56db52cc81be2034d17e2b4ec73551f71aff2730f1ba26e1db3a43bab814736e3a1d384a4c9fee21b966c5fd2b8db74e0db88184fad2ddcbc671ab1929297336fe785935f6aa9d2ba471eb2e43448164e52f75b)
(br 173
(pk 5 19 0x5d39586c9c1706b317a17e96c92af3feed97238ab99b786f063a53955557d4d2d)
(pk 9 32 0x153163093179dc3a5b2acba374456fce4a51e8d3c8c9ed335dab0e49d129d98dbc23c5dfa634ef89bca4f39e24cdf76473c9483a9c02f15d3c93d33397dbf6ac7c79c2420b0fbde5a0b654ed340f1393d766f7982d1097e7b8aec2cde230dd540bf303d8ce262076ca6f2da937fc09c48424434e31990873d96312d96fe83e37b5d4aab7e5a89717918c478de7a687c1c70edfa37355d2d38857bca465fa8918826be8a48fcf13aea9d1aaa5b2d799bdbf7e8c5c833f6295babe96bc9ca9dc76c07188e50fb88fcf2dae9e54e3171cb9faaf0667a1af79edb6575db08c9e431830a2b392bcf4ab1fa0b2aaf445051e9caabdd66d727484fb5a9abb242dc2d126063c7d0f60dc56e89fd53904bc2f2a434f467c991b2c625b322cb9f1a7115448aeab7e0c8f504b79ebb9213a8767a4b1a24b62f1eaaf98c6e23e53dd02c65f6091ea2407666af7038bc3ebaaa175a10403c40daea70b04aea4bccb62f1ecd225e40cb1a1415547a250e1b1e87cb6ba05d39e5357784a73f73dc5f6c2af07c47d3abd66636d8bd4b556fff)))
(br 52
(br 114
(pk 9 29 0x3fc472be06fbe2f05f3c279d9369ca7f929d5e5d472eec9cab2338c8a9e5b65a4713a9c27578f2a4bbaa39f32aa3f8adc4ef3d8dbc59e267b954ecb5d3cac8c4196eca24afa9dbedb5ba34641576ab592bd660663fd05f668409eeb7d56843a2a4f53aed543ec25a679b6de3105190cde76165aa87d8de63ad9148f6de17658ac3e92f3ac8caabcd7c6303aacd18d6c5f7e9263d6ef2798196a48dea5e72d8ad5e7e14d98bc562a618f13aa95664bb343e5721de48fb723c0c2956c60dabc2a09e3c1d333a283758b08662f557239615b03766b703213085e29456e4156eb2aec2b13a52cb740c3fb2f93a427f3178deaf213e73c6321e213b2ce52b613a6966ba1987f4b6434af1bd289ec638e1ba6987e42b9e252fdb21be967617caca2f9d8cb2738e0d2bb4d4ece9079d9e9c27db8c828ad76b2bae20681be10e5bd0c27d72de9c92f253abc6353e7832c65f1e678558caf06e6bd3886b4d78f2d93c0f1736d759e71c24f72aca2f1bd116766bcd2be8bbedb3ff)
(br 126
(pk 7 18 0x2e799b6cd26719d2889aa9d971df4aab0b5d116796e1d99ed5c4fff929735ece05749599e5f9a2b8172e339615c483f252132d705448f4be88b2ee395627ef8ae8d4ef5e2df1924dedf8f9fe5a2f4919d6faa037f85019bc554f9e61e31e55295b)
(pk 9 38 0x5c319e966f9a581e6784ea4def1b5d55c8b39aec659b79b7556474a10637b092aca75e20b82e7f9b43dcb959e75b539ae21bfd9f238bff6dbbab72cc86cba11cb181e53b1529bf3d197cbc23d27fefe4cbb76292b2eb2ca95c572961320aee833b7edb720d8a398960795d764a4331b78548de3598cb2e2bba1f3aa4803ae0dd7dbf46b7db60db1456db1930e5d28a418367376571bedcdf193d33e140e4b73fefd3183ae96432380236cba1271579706f3ce65b0a8379fc45f1e818c726ac79e72e97d5664244735e6211cc7af923b2e6af76fd24b5fedf59454af3fc7a39aea50cfc79e81ecb8e6f959b6d8c3d9ab2e265cdea5bb3bed36f5d12592b1e81e17296546ff71bcb5c43adb7af78e3cf3b2ef93982e673c57f32f36d6636c2a1db90b706fa1dd501da367c9492dbc73bf0373ac732564c3742afb4725866018f37e573982e566d9cdd91f0e5de285f37e0c7f4b2c76f357eb0e7836444ac25e32254b23d0c56f36118d873cc3fa67d930dd9e80c0fc7b93780564d413961e98c95be641b5dcd36c8fba320f01e435b4f)))
(br 232
(br 174
(pk 8 23 0xa70b195f0669d5e3d17d1c46d45f232da8548cb0b13e8959b2e5705351f119a82867c752e5715c7d1acb9077fb38ff57dd8cb3123a3576429e21e4c658594a37b8f49eab6fb18ab465f17ee8287fc6174fa0eece3d79d04f62dff2136f7e941dd7f3c3d2f1293c163199438a51a4ce695da1c14f44a2b4219cb8558512d40ec7c632965c8f2cf7a1d973505f18161f44ace9ea91adb7baeb7edf13aae0a324a03c17b6b8cb6c941627c8dbf7f8c73ce53793abb9311a074c7d7592c9566b16fd55e74e1d6fd291f8c5e679d38ca3472588fc605e591a574988c9f4f17d1a4b0e4cc7c184eff6b81a2259a193c0f14efd9667f9d55e64697925562f3289148bd760782c9e4693496bedcd)
(br 156
(pk 6 19 0x461d3c69e757bde32b7fb896d96b347896e8261c15c3d921a699e792f33d7c1d3b80b0ef6321fbfc32c66fafb8a68bcff05234dcf3dc9)
(pk 9 31 0xcb7faabcc9e8dd4baca4e949092a340e2ee4ccf4130a9cba642c6a53fa592fab0e816ff8d52e035701cd092ed8c24eed59aaf84cf8d5a9c9e9a061c608a4c94ae524eaca97594578d267fe770b35646a7090ebf51a5714b57187174ee3e5d67a69495d4ef60ae1d8aea7f90e04c69487c95767f8381858c9ed68499dc1f236a25d56321d33d5ebb18424c6872b875699b44e4263e2b243bd8be8e17248233fe6f354cde3038ee43293fff54e1c73cb663bb03c6b6d7e8af52a733d260eade6358d211bdfe09b2162f3881ab9fe9e0447c0b9a7fad022f6b297fde1d5e68dc8c468524f78551b50395764ff9aba53bd8587dee8767856f86f7b2978721412b956ecc617b5218bf3461871f37d35697534285f1b971c5fef3870447702d3a4d330380c7c320975627de3b147b850921c0ee80dec7fc3abcdf05570d7fd3c3261ba576796c0e05068cf3fd12a90294b15564adf93d74b61f19617142059c76ca6699e53242977af87ba9208a08b69e57036f83f35fa32058c88216550d678e606aa2f4d6596cba2b17c7a35f79)))
(br 22
(br 155
(pk 7 22 0x37856c28f293c9034b58e5737feedb3a54e1f055dc78f5663ced8f256f736f7e61ece0527f8cdf83014fcc867ce4e27ac72115a9c8fc5068dff672f19778f3c3ddf99fe7218ac16c3c43f36d3c167302c027965dc5bf1780db39a1e4a82d1edfad8bb87392ba69ef0a212953805f68f319a859afccd5)
(br 107
(pk 8 28 0x5243abc46df2bee885aaec2a8deac275de104684860cdec20e29927f8f8d7c60303ad23c4fee65d93094ad859c1fe84e89292d23aecf452cf195d93deefd3c81d562af3593791cb69629353c96aca9d1235036f65eaa68f65a3d6596d240685be67b50f8b4653c4f9a01a3f3c56f799e7a19bcc3e929aa49361ab631581fe3a970458af19a9080596b25d4f2ed5aa8e668e56c01877bc12cb8f4f25d8f0f8b43d8f463215c12010b47a68caeac9e49e65f9c95f)
(br 115
(pk 7 23 0xb32d3a43e1d6119eeb8a2755195d8655c5ff301c682adc752c93c66aada398ea0ce5bf7996a7627ff2c81c6e6fb082209558bcf2572043a475b8291aecc29f263cb3e9ca702cbe4eb3578e5b34787cf2aaff13f10b4af461d3a87d9717a0a35bf6dacc159e06bb524ed8a2f5b82aec673501c1beca465977163)
(pk 9 21 0xe22cc9d8cd7c27cb08afce3197887d93cec2840d04e877e9d90d179e565663906bb35aa538c9e5bf4793cd5fa21a17962f610cd9e0adcacce52f32e3cb6870cf9e4f2ab8b3c1e3a8bbf58c639dd7d2093cf22f7efb8e24f67bf4f22e27fb8576605c78bc0d15f84e7e87ce54ac8bc274dcb8a56c5244cd4e81b5ff906f6c2f9394d509fdd6e479e56e1b055da6bdd9edba729c79d7de64ee3fe15e36ba3d4704e82160f994d279be5e2df730fe8be9a1d52710fa383f56c654b22f32bab2790f20d0bcd8a1e418773c53e30be68f35f590bd726fb847ae1f62b3d6e0a1d46aef080e4c5f39316ea087d26f96dbdd1ab72382aeca91e47a38c82aed1a277e93cd7c2f320f9c5fcb0facad5a327903c2edb4787190f5b84e8504b66b830356577fe09d0efc05a115798cac8f2a576cbd53cedfbcdfaaffb))))
(br 155
(pk 8 20 0x2193b78df75d9c85c4aebb1598c1b23d6679056d8041ac4579e3959a349e3fc2388d9e3720dd62167bacdbf6102f8f9c726fc199016b3c25702fce3334479cce4c6420df9e36630596a3f89782fe21fb7b0d585a4e57438bd6eab469e5bf520a9faad1ec2b62e838e5761d9f6d8bcbea5ca7ab65c128d16ab8af342b27aca9d6e3647852ed6e1b0ac9d4e0ded9fe33b92b84fc4790a5b0b0e42ccd5)
(br 171
(pk 8 25 0x1644e1f4d17b080d3c1b33de49e9aba0a4d72936fc4286aa2f6a13f9984af35478379e4f39bb1b7e68f33fced732f0d388c2e9c0ea5cd50e2b19df61f0cd924d3c5e53acdb74b0bfccb305760a6de7867bad90605f16f32c8f7a5054e05d9aea1c4e3e8bdee721957806ca1382a3d645ecf613d00f06495f552db150e03b7053513c047300e9ab524cf42f32d8369a46be1606f3d376cd7bb06c0f0bf1388f99ec232e29abb053d63)
(pk 9 30 0x13dd2ac7d1eb743aecbb2fab95e3cd3927f49d91c4e57ef82f5f2af8b2ef39c75c8edf8bea51a0bc6d68e8f247f105a35ee7bb9278bd12abaa6b9ca36fdb223aedaff218e6a1c8c563d6d8294e531ecf2db7df213fbadc8e8d2bd653a5585f8f5383a967686d66d701d8101ad17ea88d66b3879579a4b6a1e1c63380c7465c7abccb524793bb37287cf3c40737c1bcc3aab291921ee2c629c4ea3ba57410e30ea34156e32bb276f06b8379d56bb070e9d4de5b6309e49a8c63eba579cb67ec3965aac14180eea13decb9ca9dfacf0f75cd71b04b24e37152d79987efc395b8443ee03205bc6f536825a316c918c6609109cd580c3e8dd906d7524560da7a3d971e95668ea93562ac7b06f772873ce48ac0b6af78f49e438ebf564ba3e035a09f7d2091cc99e0b195586d1af83da1065a6f7eaeaca742d5f5579b7eb705216179169972692f70e36fc0c9d579f8d71bcf550515538c8666fb90b1fa096d0eba096fdeecb8f45a9e674272da687c8d1a2f52058ca9d3b757ebaf702c050597cf9e5fa39c20305d906d5f65)))))))))
(br 212
(br 156
(pk 9 23 0x30fdfc52ae031d153a81caf14a533ca58de6e2192f33c8e68fe4a9e79cfd3d7cd2b178cfb717c799e0a878d0eeae47ebf1fd1a089817ebd7ac8feea924247dd2d16f3cae9e034d18c288f6e17dd2bc4a12e25d92120ed4b92586657a489c1127bd7a899f0e468f17aeffc2efb667adc15244e8f3d8bd35c9fe3fd3d280ab62bcf030150bf8e4f31e67a38f3ae392107018fee4cbcc6aa44aaf711a8cbe7852bb8ad1c8c978d4859e08bc70393ec91a071ff267704aca266b17de1f9be65d95bbf8b78886e95e55679e7f71785f665d597ba7a50aecf1783b4a25c549b8b521d6e755d55444bb22b32b894ac5efd1947b3dae4617a110ef8a2bc746e40adad723a3ceab72367bf484af6f83b9674038bde40dc4fe39323fcd5d0e8a688554a4e89f46e1d2d9cfef1b97b4988d3c72d44d92aef30248f20ab8cbc87703354f59872a72e392f01e78775b71875f)
(br 174
(br 165
(pk 9 35 0x1563d44f60a85dee96765cb64c775410e91e9e8522b17bd332d4d04f552b7ef391e525627b789ffa47b7efdcf8054374423f792d4ec8ef92d85cfff7bf5ee6f4d7f1083c6fd3ca55e23ea89f5b9491b18de4aff30cb3ac4b6170eb2e9996a0a6c0bef14d38a7cf8af5cf23d3fa310a4ad75fe8d0e93a7b4241dfe790e8d5b9fca4c8173aa8a9b038634da3fc6e7d8fd3afd678ca665ab126d288f3246796b81a313fb78078ac1b81d4b426f353cd507b3f30c1536aa8596b11b387f049e277bcd54e9a1f37a9133ff1bcf92b1b39496fae71c45f4f70475a7263ad15fdf9ef3b2cfeaa65a3d6d8c2c37bd8f6b16b90ea413efa6b8527fefa1f2153a5f535879dc4bea9ba3cb0c753227cd43de791a6ad35ff51b8ea5aaa7b1d1bd555c5a074a03bc6321d0448cd49d310b73e88ea5aa29453c3f7f5f)
(br 158
(pk 7 26 0x32c1255ff18c91f85d2fab12329fce1893aa4b6fb0ce5cf7dab1793c1fc96793cb68e1d5f350557c9d18874d44f8cb184793ee1fc7723489f2d9edefabeae7f91d9edfb09fdf29db7c2edb33aab0ec68a428e381ec21d6cb0b2d78c150b8227c27d0cf1cc9a84e83971e549bfcf04fbf13e7f553cfb80f67f9cdb292f0be243de795a5)
(br 109
(pk 8 33 0xa71842c84c6469129e5f4d566892ea74e915b2ebe2f0de462f0faf8c9750b2e0ab7351582cc6a5eedf8c6b61971e0b6f9aaf9d2cba348df65b17adc1456322fa3f0bfde47f2d4f0f29e3ce178e078eb38e1d3a53d9b55c6c6952d84279b36cfc03b8e1bae72e83c86fa03a92b01c3b0afc6421dd6cff630442c05a22775719edbf13f6cf3223080b270eaebd11353a53ceef76fcf6e5367163bcf771e47a2959902d6879272b81e5bcb9b65e52db76665c7f4e17c4a5)
(pk 8 25 0x1bc2dbe3279291e73f7f2d7c8322a21ba4cf7c57aef39bede53fc82c0b4bea08f8aed4328c6f354f5f0670eec37484e90ebf51a1688b2ea76fcf294bbee21c07157949558577d449ef391afadd493c7b3f0ea356e92fd3f90bfc2a5ba7c179d663e2fa9d687f4f6a7f8537c840bfe17321f80f6652cbbce9b4a0ceb8ab2d624f5bbc6514569b2bc3f0387d49682af2948c3fdb4af07c947ea4293c9ecfe436d6af95985db637ebbce98f742c9c351385a2481278669b03bcecbacc56a73f87c84a495fe3c616322ec6cf05dcbc232cf30a0aca7f2a65bfd4b3da35be74b3d0432b66d29eecf3a9da92464362255f7c85c9b2fa387ec259ced3fbe56ecf7bb19e4638f44b2e10b3cff7eb62f))))
(br 126
(pk 8 28 0x1282291e675d7774d734bdd9e9302f8bf4b29a6a82bbae25498bc3e8921f2ee2840a46936fdee9a6ad74965db68f71272c92d39c507ccf71be3c7efd2df5d4e7b1e67d0a18a12383f3627b502e695cd71fe3deeaa6f798347f327982f88848c173c19fa7f02a110d9443f6a40ff71bc6496c521b2e2f1582c2761c3b9dc8eaf561de480b39bcfc710979266389f29c245157430f7b7afcb6252b2222f8926e29450ffe249dc1ee9e38227bfc54947ef196d345e068264a707eaf7c97d0ec87f7856d457cf20b6c3f5d0ef8a1fe7825f25615e13eea8861110e69856c5e0e77596831e049fcf64e81fc68d7c1beed5a48168d975ba9c0b413aff93d644f290603cf0120ee0a6cc96dfa49e2f789ed43f614aaf)
(br 114
(br 216
(pk 7 22 0x1344aa2ab7c89f1a07591fc7de6f798c272c994d26f1410fa353ff83eae872911a4b14641152e930c8261cf65735145564677613f8739ab1dc56d12d91ffd7926641104f2acba2ae35297b43dd5f0cdba4cae92752d28af93d8943e5a925176c6566e8b72389f2d18af222f11f773c2eb333f8b7cb6af)
(br 198
(pk 7 20 0xcffb203cf78c5e13b75291a6ddde2212b5380d75c66934c88548515a94e7d5d55151979b096948538c959b2eadfe172389c0c3ff3292b875fa154f12ad17a4a9c655e4d10e7f6f2ce1159a9280ddfd485c6a4e47ba49979083e9e4d0f8ea9dfa67995f)
(br 228
(pk 5 21 0x26dbe79e7562f9793422a2525b8fbc749b438caf1fcc9e3e2a4c472495ef3b95de32d)
(br 153
(pk 6 17 0xbe461f27957360feea50cf661bcefe61712ad8772726ff5e307d9eae5d2f11f883eb732db)
(br 240
(pk 8 23 0x470eb2f30ae22ddae78ff4fc3de70cddc67fc9292ddfc0bbe279b8de7711d6ee33d81e3e235f2d8c0aac5f1ab796c4ee235c2428c4f1f7719ff6e33c1b177d249216e9dc2b5b9682928bf74ff05ee317d48a41877a752f34238c4cedd1f46f23a319b67420f37d26afd3da6d85250519296f3de611af97a9c0ac61bee8bde69a8227cd4153c6b4b88e1cb56fe38319aba1dfc759a49750cb423924323adf495bebe5be7a9c142203f18baf1c7d3b99ef64a5aa5c150ef1faf)
(pk 8 25 0x6f464a7f0ef0e49b7538fea4f78cc2b6355957c4df4a9778c46d455afab8b6a9ca4c61c67749b8ed96e319eead254e579a3507b3bcdff8d0b6aabc75f49b7d650464337fbde770ef0ec546bc62fcd53faf1fc18e6ac9f51e428727ff9576606bcd6ef1822389f6ea373df2464a429687717ee88dabd7975ec7b32089ef0a8dc8e3e6f8bec5ab52ea75b929574565e304da5ba378d1ef5e645b919dda96e330e1de34b4c467c78b7634627a39299eb3b21f7f47f29871773d8aee35f0fa896523e23595d6a6794c696ebaa2e2623fc2acb896b7fde11aad44fe8746bfcf6770f83c2f98ca4eecf08a9c5dcf295387d1e6451ba47034c6fd46a1cde4f5b9293aa70fb3d5c6e3047c63d82b7c94be464f3fe9d66683))))))
(pk 7 32 0xff59489691d4e9329215590c142525c4089926b18140b97cf33a00e6db83c9b8a197b15c8397713d8cad904ffcf6137a3119e69ebe27c3935fed4cff38464f2f9a84b8bde870fd994e6f5948969190b09fd4b9482dd0cc7847ba3fb52f1773d4e1f4165c9eaf)))))
(br 242
(br 114
(br 174
(br 155
(pk 8 24 0xc374972348ca040df29a9b8cb657b6adc9d0b7e3c3bdecb1b8f5bbf4b7c22f4f4bea6c25e34b687ff2dab71d12595c3a514812d5d81c660f8760451fe318c8419fec2136b78d23258e81c11a85eff342ab7dba43caa5cdc6570ea5f49d06e469415d9abde0ede331a6958fb596aac456cb2d35410a6aa1c536e4e9a3789cfc862f0321791bd546f8f0358866f3a6e9c4690dd4db3036de4ea66f18cb0948aaac8d225d0e59cdcf)
(br 159
(pk 8 20 0xdf981b1d2dd70345706c55349dd7a70ad51334ee121dfcf955b12cd1c8752319ae2a8c37242ad43e1555ab18c4179e5a935c18b47433e726bf996d4d703a710c1a2d03b7cefa038f9ae8cfe3f8d9a95135feaca731d52e8ad1cfc872929fcc0be8388d546daeb311dd0cbf33f6321d1de72447edb52d66618ca1d054f9e1503acdbe67a048e4fab6f68b07cec2cb05d8de64f2124a047a48424f3b08bc85ae098735cc6f3a1e31d52da409be36de49a19bed41b1bc9d4ceda8c0bb19e48587ae969d463f3550729d348d87bcf9e12eee3195d5bff)
(pk 8 31 0x1f4d12e1b4381770385c1f4d03d0f9f032748e045702f7d594f25a9dbe4d574b61d1bc5bdb7cc9ec29da1c0c0e8d0baaa69fffc52ea138195e33fa22228a2e339f6d2c1715f6726fcc645e41f395c1b0aa8a9fc3267ad9a59a6a93fc7cb7cb0cc903e8da99e076fa4b6c637bccd47e792daa81a2f15659866b6d2574649d0fd5e9b7eef8616f57bcdfa5d87c334935610bd3b3dbea596d5535ae7f31d582693f7f674d701bfe072747e0359d1a30cb3bfaadbe3ff9c9b9201cdadb2c6d8fd50193aabf63f9780c07ff743fe6cb38b8fda94f847f31991fd25be8e19e0cfc64d54a1)))
(br 180
(pk 9 30 0x3f832f9495e5a6f468a8292a07e39453bea530ddbe6eb7cc65d95fe6498aee724e9d6410d2de7469fdae5f1589ee8af43954924d925dce97cb7c8d7398d4f8a5df12c9f27b06318f92b0565e26f4d928b9c57f28d4d90f7da4c94a4f9171d3e42fca18a5795ae826f1ccbbc63c153f073e517ece1b60d3b6125430ac9d3856619bdf6a5ba4571a3d0dc4953b23565c51edefb5ca594c66ffb315c4df859f01c105ceb58d99f6acd62f3aec028222fb6e41f33a54e6b8af6791cf0ad25366b54156320562cb4ec4e824ac27f834c09ff556e3e99f748dbea716ec61d53a3418fcc3644d8244fa5f49cceac721ec2605b6cf238185c7ea524a761711398c4d2a4b11d0fd1c63cb11e5f495557cb29b26fed3b3d3985a29ae0d4112d8d9cd07fe335e6ae13852c9d8404fe955c64757d2dba0347362190876cca5835d9c33eccc3616f9fd22df1112d8974de330af9b9215ff2c77dbfc0ddb1bec975670ac17c907cc9321adcc2af3559a481a69f936422e01c7d54f)
(br 159
(pk 8 25 0x1b615bc6cda9221c25a96ddc79e6fcf2c78703b89aeb5fecda7f7910cd5e62aff4907789785e074f1e75f88c9e92cab0888c0e9287612911a11bec9f363bfc094b74ffa5c0371d761fd064ff0f2624dac54cd263e8bdafdfb561967c3faf06a8d0e123e025a3717d599f24a6d5ad7efb4fef5eee307d258928c22a5d261d87f469334d724edaae1195091c501a75c524b79eb2933f948225398cc9355dfe598f80c8e6a57211beadff74ee1d7b156a4fe5df320e10490cbac2d433faf931a9d4b98a9e62844df7fe78477dbd825f68bc7327b3cc7340e2389c076f3f98cba5b87539c7f4ae8c97)
(br 153
(pk 7 19 0x4e5a32de79c1937fa527e9496c913da8d72c5206ae14bcc0cb49d596fba032ddf2eba88e520e7ead9360a55ca99f0e2fba5a074a2367a4874bb327b596f93a5a750ec4a236f0cc3abb4970225fd67dbe8dc0e520eceb6e239bd622779f1)
(pk 9 27 0x754b764960887d4efd3d81c8de3a1de6923f678948cfec37d9bc9e32df212dc942f46f1c2fbb30d9798eb4e234f1add11adcca4cbab743a112aed6e9a46b242234f21c9566931f4847c27c949cb3e60fd3848fe9a6a752d07eee485ecf0444f93c8cd45a7f6326823c4bb6e318e4de72ef7c1f923ddd01d8a9a1d53a5314961c97024aa9b61711967b15e679ab29d25a972d157c5ec09871ec22934921f7ff895347f1d378c9087615522dd09e41d1f95cd7799bde5fe5a8c471f26c5e9ea74d1916a4eec6bbe04a53183e7f2128a31a34aa13ed6dd1b1435cfab1e74e848ff26237fa17713be43afd595be8fa1f3c9ff886b3309f7f04aea9e68f6ae33e63c38bb31c46f68749a67764c743a5190abb2deb289c7e9a1f49bf447e662a5439fd4e21f5cb2bf8caece5196f58896a96c5dd5adf8b18cf468446635d9296dc55cfb1f92a66f312f1baf2ee3f8fdb77528a1f2dec8ff263e88e1cdf4a0ff121eec6423cf1fe1cae7bab18e77156dfbb78c0ec527acb0f3719259ecb4fea735268fbcc110490b895fde37908fd483)))))
(br 159
(br 146
(pk 8 27 0x7660178d64547324f3c9ff8a9523176d9d4de6dd8eb23292561cc125154937d5856d4729b743ce4cadf2b11b3a9daf22411ee28d4439a1239966db4f1263246b33da446cea7720aecdb6b26f538d85724b36be282696082f62ae41def5393648ce1714d58e7cd8a0f056de933175c5562f904a48f495fe9a6af7792cc379700d1978f7118bb6c18f34e1fd2d8a79fe5973fcbe1c302b1c58e0d296f1818dc1b88a394e8d161cb1d23ca72ba280d3acb337ad0e8f4fb42e1d2b09d37fd8f456f49ca72df43a519538306d9e41fc72054edf26921bcfc7af70ba490dae460d21d2a2f8f019a9ae1178d1e0da35d2740f0ae5c7b2f3cf12c495563f5b)
(br 154
(pk 7 25 0x1fa99adf592da84828e4383319e74e31d8937080d34bc94393f6f0a49c57541f88d86772adedf6ff10e9d84c64a5b5bc79ab963c85cfed7e472674e0639df319687f25ebc7ab2fff78f2aa171e4ae29ae3f5538ea74d0121fce62b08fc8ef3ad8f29e1f9eca4c6ff37ac9281a4c3d871bc1e27c7d241c58f11b7c46fe6303254d53a3d5cc25397)
(br 98
(pk 8 25 0x18bcb6e2b2ff3db2ea72da0ebaaa77dacb29e376b94f0d52e559215a9d5dc85a1d6f6db0fb5caee44f94eeaff1ca7b8a48f4a8bde465d396a971dc5607acb7c864f7f628f28749611592590c7a2f4652e0636599022dafe151ba72232661c5214912ac8191a4f2f1a1d8a0e3943d590e2e36c6d8a9e2f00e4081a4c8d2e412ef30e4f2d9678aa48753948f81b72b330c3a49e87702faf1d5617628bc1d654e8dd0ef61bc1c36e4b49e2f491f9812af70b804177b8ac5ed7791e714fe39471e56dc40d187925721f23491cd59276d1eabdd0f58cfb2385d6655fb96d265a4ebfc0897acb8b14863da30dfaf)
(pk 9 31 0x76fbe575c81bfca289f799d5c4b655ab049fd247e42c500acc6dd383d79f3318e52509aaccb6ae3cd9225974be825332d036f81edb318f44fb5f8047353adb341b3bb3ed8f8e54e47629a98c92d669a430aef29a568c0aed9cbe6b9c8bb8d9df690c758f42e2f79658a77909629ab2e9af3976cdc70bc12c559d2e7c8fcf2173559b14023d1c9d6a5d3c3d27bcd96b2e2f7617d9bd977fae738ef3a975d13f6c6c4209fcca51bfcc66bd380f9714bcc3adb3d9eb0ac9289ede61f90ad2636f7599e6d72b831ae57f329611ccf3917da39cbb2c7c1bc530ad8f2cbb579c932f712487d59a906e4df6b2df1ef088e7b53a745294d7ff35d8c720eee5481b7c0d49589b7ae159eb089ff304f8d9193bebdc455f8c07c23e5a7f9846c0e5143e6325032d78e970ee30d18555c94be682dae7cd6484940d975881a922f37bddf27ce11c8f81f7f7984842462f72067af2f3accd436c52db8c3c1))))
(br 204
(br 126
(pk 7 22 0x539fc2c3a6c82d44bbc71791d223b86f4b9e933d8d7ff421ec91fd481c3e054923949aa6a799eaf07c7aaefe87217f90c8e3d6b8bc567f990387721a7bcc57e7897c6555b07cb4e94cc81490cdeef97faae103e973e2bda8aab4fea4c23252577cbcd36936b8be6b9)
(br 134
(pk 7 25 0x1229bb24b0cde6148361cf0f9bf0a2f2db2ccf8f30e280d5c07b6a681d77fe051f2ba4c52ffdbf06fd12aae10b8fe330dfc783cf290ffcc1f4a5055b2ed5ee43a8d82c68cb1dc7e484afd1bb22cdcb533e9b6fd1e0232039a96d26926fb9798c9255e06573d)
(br 146
(pk 8 26 0xee29c20d4ad034a5661df43894a90e649b5637abc63f936e9d25c80b37d791126d2c9404732cca5c92bce6f6fdbeab0632b28d1cd4e0a019165c391bc6c19263a392b13e0fd0a343a4aa454ab321d46db6cb869493c70e03296fd23ca39acc7843cb8c9aa1d778a0ae4bd791c7365c958a6a55fa1de3468220a9a7a030902e2a7743aec15e304b6f891e9a3d65d6c5b16d0accb30491bb6748e4ac61aafc60c42634d8adae619bd6609868134e01ede8f156fd853694b3f2612d2918f5d66687c8e84b94ff9a5bc47382008e5873d2f)
(pk 8 36 0x24cac4f87486078faff2dbdc65fc8e9130b894d5882bb008e49728a1d238ccd5ac51fcb5fa88a45b6f1dbf57128ae1c3f2d9202a8a09649627c86e207c68ff9bbe3db51c8f91a053d43b7c0e1f7e9296dee6f6fdc41871cbcdee301f89f4981eff766043af5e4738d5b7ea5c92dbe1f032ac29a8ccd43f8c9b6452ee50833fee2926a3d08956af1c87b07059a57f304b761d1c61ffca43d0671ab3883cdf92c688822291572571ecae84af26f9979fee271b28d6f81aacbb632b8d8862ad866aed25f26343b90dacde7a72c8b92d2b2ef181a4d66210746b14ae19870f86e3c2f71592ef09e6c26f2bdfab28d2b4386c3e9149052109))))
(br 213
(br 153
(pk 4 12 0xa5e63baec8d26cf5927addfa3207)
(br 75
(pk 7 27 0x4498c3755e74a2f47a6d3b2385df2d76fc3ff7233e4abf4cf42617cb5c74de0fd298d37be0d90b8d907e7b261e63c9e9378d73a4536f3a243e6abb318ca6b3c5e732cc4af3884bdfc5615fe8042bb26f7119e2f190fe7d8cc9665ad)
(br 156
(pk 7 21 0x36933cd3526df0398cb4361f9f43ea17f3023fc68b43bc47f4d72db55c28dcb6037c27e59c791d0edf17bddbf1ff884faae2d4875a296fcb7c2149a5b9e3d7c7bce2f7e9ccdfa3ca5be5a2f792ceca5)
(pk 9 38 0x2e81f837d47d5158bc9e552897c6751ed5cdf8afc2512fb6c36b89fee6fab67842573ad58763dd7d1e34b0e0974a2912ed8bcde42f6f1d6e0ed4b8961d9e9369d4429a41c4bfa21eea093d3a1d1fc9e1fbb017dd7bdb12e827bcd30ad8941f4083b12e9a7505afa30f4b6e3cbdcdec3df2176bbf4869cf1c3aec9b9e25321d6fe341741d349fc9b9129bd3653a9598bd9ebb6ff2e0f625cf2872b854aee957345efd27bcdc9373c29d0f56e504aeb7050f996bf13e3f876090a6e9029acf5b43337824c09d41d8a935dc347b5d62add0e0a090bb7e9367b51cc9bc48d641e4b36dfe3cc22b1ae20923bd798b9f747f82948d12bce4687e3649ab728a86bf48526c0bccc66159216a2ee78fc3a2b05752b8cfb3763991e0ac5371897412b98d761723a6c566acf7991aca4d3c599fc8407cfa526a9d8a7bab302471faecae9b410e9373cd5aefd0bbcc8d2663523611aaa496077b43b2cae322f27b930c10488dc23e7bddb5fb144f89db71c89e95e7378ade62f197f232ef89e5641e3ce4d6dd5158fc9a363942b2c52db3d2a6dfa633fef81bba46f329350f8c89f1acf2da690e1b573df7090ef239b5d26fd31b8ad))))
(br 96
(br 231
(pk 7 22 0x1924464ae88a4dd2bc46ddcf076031dd64ff32e2a591d3518af7146dd98c7f09e639b763ddd0fb224627b02088955c46d73dc784fe791acf8735c8d54c9e90fe63ebc822f759a96476f9ecb78f539186648f24bae81334a4c6bb1f26b3d1ea721a6387c9eab3c85)
(pk 9 22 0x1e64d71cf3a95ef1935c8564643679bc8548572214852e50b896425e3cf3f830247c09057fb5f88627dafedc844a1129704c178cfd25c92c5db912e7767a7934fe7505a70294ae60bcc92de70fbc606e2f6439c95e2c9fce426e9788c2506aa03e9cde0de12e7cb30abd6dba10c6c3e474f07fd7ac8e73ccf5b78cbbc63c03a969526522106f9492ef15923d24a5e6af15e068c464f2912ea7045e313e939e41259a045356d302b2e2f5ea5de36bf67a1c2bc80c88cd2378b184f3883090f3feaf3a90aeb3c9a64f6713b8855c25d0edf52d2843ff2409f5e0a631be9411fc24f33bbcedf0fa14f6bb490fa2b34cb67a6d92ca6faf26ab99fc46d082a1cf6b70dadadf153795f5540ecf4d8a885fd2937fa0de101997999ed75561208f86f8fba4f30bf8aa361123d180c28af7b3ccbc67fcaa61217f0e8abf464af79e7c57c912a9cff760db09fe6b9057359e3257909c90ecf4a79d76366fab88e275d8bee8feb7234d8ff244ae43ed978c653cf6177))
(br 231
(pk 9 25 0x1ec11354cdc4bbba5d57799e87c01dfc1fff25c1e0f4181e4cff3b87a03325aa5ddc6ff01ec374cbe78670e79c8d0e7fdd849feed9ee2096634cc774988cc81e3e9d43e5a678effe269e83b0ccd43e5a46ff7b4f233ca9c3e9abb3a83b0ccdef329713f968255f369fecb8c83b23350ccc6cb01cf5348f2f79d767fad9ccb252e3242df4f5fde3b3cc09a9be95d4395d31c12073a87dbe3fca5c565e596b346824c23e9abb3183c4a330f64db87967b2d660f11993fee866ed34d40f99e52f3ba292f0698efd0beec64b0eb08a69a8a93d8a460925c3cc3b148cd5769acb179ceacb68247d0f9bdbf3a937fc436e9318e4969ffc4a61a2b8120e6b9952de6434d3a93c3ec54c755850f75603575dada0908efd19ab93355b8f30e6ff7c0792250eccbf11e8f3e6235aaf)
(pk 8 32 0x181ca47b3f06dfaed4e61bf44ee555ee1f153f9e4cfc2f32db2c4304330e41cd19e0cb6cb0907e849e0968d3a8a9812db2d34f21fba2dbdc9e7901e7b5f9a89f6291dbe03873180edc06557967b7c3a55cd2ceed04fe2a5b8d4a4d92178e5281abccb90d9197cf052795e022ee5f886f250baac3adf83493f8aacb89816faa9aaed341d495c8ff3cfe9239ba5783a8564ac8d33e3d57e23ee91b5f8976113edf355da6b1455648f015515a79661241cb1ffcc9be71b)))))))
(br 156
(br 159
(pk 8 27 0x92c244f9df5ef0766e33ab7cb6f1b8819ddafd8a1d1673456f1b0a308dc99591cb5c7edf59302061d7fbd7a11b6e45ef18228f6bf302c50e819352d2e3cdc918bd3c230aa94cdfe4aaacb822bae41c063ccd3aa3cb6cbbcf9e08f35c822425a7f2afd648124b67b5fbd7a970362a8b8875ec5152f051e795d1fd3cff4215e7819810ec999ef1822935d52ed478ecbbc8567d236738ef77cacc5e0679a780f3d754b2daab899e4f6fe2904e667b587)
(pk 9 29 0x1752ac9a948180eecbbfd798658c524a5e35dd73c3fddcd1d64caf1d4df43249bc4c24219b3c46322f6323a3d749acf0a3fb91edafd2895fee28f398723c8ce621d298c4b76619a4246392f2ef8935e6143206479f0431b7c94643346e57a442f52f615a304acaeb09085e1deec796463bb194792a7877cf0f34f17dd82c38c7db33d372f044f90dfeafaf38acdc6011f48227b19478ee46eefa12a9616f9695eb347bcc4a7d249e78c9fe84d5c81ccd3ba34f65b051e08957e36704ed8ff3b978074d8232cf4f269e75f96d2040e5b03590e8bc875132cf24b3decd7c71fc671455f93c11479cc2b12cd1fd3c7f1f83a3dfa156ba4a3ffde77cbdc4b9e15c98955e2f030604ae68bc159a08a97451a1d3d7a50bde3bc6cdb0e26a5ff16c927b18178ddfbc0ebfbc76291d44827e4e9c51a1d1e752a993c9aaebf49ecf2ea1168ff7ccbd92bc8f3c986095e47357ba1a636f9090e09038550e19bfa7944877ef390ee2820903979473d2904a27afc2cb0cde717b7e6fd540d2a46fb96d8723b3d284eaf6b91ffa4225df13b26e59d))
(br 174
(br 165
(pk 8 25 0x16331d0b95eedfaa9bc0b0345e95e68d0669523ce358c29fd079bf2aa5213181e9b4e7fb3c8dc2ee88d98edfa4f3e0a33e85a8c60cd2162d475b467e63a57b18dbe644227caef75d3c8c9bd34a5fee9fc9d7f81c4e999bdeedf968caec1db7c576a274dfc3a523a8bcc8df262189fd31c7c29f5ffc076f4995e3124d080efe6bfba6aa8bc6f6b8c8bcfe9a31f31fd3c7ea15225278bf7fef21cf383a8bec9e2f799ae3f6f01cad661fa8a4092bdc4bfa6a2b8ac168dd9eb3ba04b877523e83fbe945205ef07edafd46e4af620a04c9047b2b19170b7ec796f189453513e32576ba746f7f5f)
(br 158
(pk 8 24 0x3ffbccae8d3cb7e4661bedb6675259f19f02ee4e9f82a34f2ff7f0548e2693f53c90fbde19e8c1c65ec79cb8f6320bb9e653c9308be0b2f260aa758c04493e6467f442ce7efeb524562efe05c987cf3bd9e433e5cc3c1c07068f325d3a2f55611fd3c8ffc2a09f25349ecfd5d7c1ee4a917b7ecf3ca35fe38c3b8c6f6572391a377c616b925ac587aabce3f17af99d7bcd4f2cf5d82a34139dc2e8d279e438c0bbbec15767f07f70521fc9a73faf99d6fbdcd41438cc75603e0e17631961513f9e5bf33adf7bd9409eab2cd59f792aff866cf07e0e7b6fcbe7f13ac7098c3f769072e65f9c47419b37fee2f02c52cf9aaacff045f66153c9b7ef1a67aa9b69e6af3b2f12290fca95a5)
(br 109
(pk 8 34 0xcc6ce0bbadfa4b7c8bba258c825524ab4f68977433497bdbf12fb8bfae52d09da0b8f22ef4e2ff6736fcc0b4894b7cc358bdd650517f0996db67d62273b46fc7ac73b40d0dc0df08ed1f7777ba515c17e625fb36ccbc996f74987cd72d050cdbe1f0668417748bba2583e1d973f9bd14463c6a5c782bec7e53eb8cb0bcb7ef70ebba6be7c3bf989f3c63e43f45118fe87fc468f0781f0b631df4a471d2a789487ce7fdd8ba9f660aed94b6b96c797922155fcb9764a792b1e48fe51f5bf7fb2ef3319091a3e07aec9e28a52f8918ca45e42a77bb7e4f44b5)
(br 118
(pk 2 1 0x7915)
(br 193
(pk 8 35 0x11e57acdbf42ee29f79d4d49d3cc9ffedb7b803a9c9ddddd9ced79986de6acb85d6614ede437b939e69e7e37834a727ace9212ecb4e89f856213f9d7c142702cf23e845f2b0fa5fe8c0723ef8ff57ddb3ca7598d9cb39e90fb2c2c849d5f7c85deefd5956205c92cdb60f6fd367fe1448be9e2fc78ac46d597052eb6f7c8ebba58fe99a8bddfa2b0489f3579c9e3fe10c3cfd7fccf6df9182aed68db3f21799182abe42c216515adf238df4efd29ecdf2bb58b7e9b910be16cf59a3c42a5ee4d21c67f236591d7665ad63)
(pk 9 24 0x14e20ed9fa6c7705bdc9e944a844b9718a1df2f30861c2e26d292ea44a8e192d46196311edf21d779ca76f16ab8110714a394fe621b1e0d20fc8f22b7f8b9b67c9dcc69ebe052d55a8b2e6749e7f5581ffc9733aa2b462b17b9049f4df5e71ee6c24bbb845605a167c25d054a512b189479877bc4f90fbe322697af4615632118e89453c320b85a89198c9e2b44f984babaf8613f02c8f796f4a1fef91897d7896cde77cb5dfa29c071fa921d3a0dd4b6f118ab2e7f26918b7f5c4adf1f95bce15f90fe8af94e2e47fb863bf36c777af52eba877c89f4682a88ac8fcc2332c7e329c8f21a8dbd45beb28c4d7f33ccca35fa177b8a9e6fe79b188d3c851c9cba0a52658cba7318114f052a250593e53f6723f2e65c1a05a44cebde31597765d49960be76d0a63c9ef38905fce78ecc7c525151adf2d3fbdd12f5e6379daec2f30f8af31bfc2e4a66ec6f0acabfc8d5249ecef18ce4686ec26bbcbddbf44bcecbb5))))))
(br 126
(pk 9 31 0x18cf853fc24f695e6c29a79f12d02d909b842da89e4b8ba32130e63661d4ed76fa6627c0d55bf5e6e29b49909ec645e92075178fef108c828f80c9535e313e3b9ec4be79e6a77e89703a1a828f6799e84b45465189a068c121d82ecf0f8ca253415f2ae028c7189a8c89d1ba6ae96a2442feaaa4ce8ae78d0efe0c495485c3e2bdbe9093a4f07d4ec24e9096c12d56b6c9ba2bcbe96db24d071fc43dd315a21c622b0392ef32178c0c9e5b31c36d4e4bdd21adaf1c565a8289278330fafc4f84833aff3686bdd249de881d9b504f6f5eabc501345045e87ff2ad8bbe6bfe87708812cb044773db2e2f47fbc4384b521dbf9e058df1e1d83f8a4abd7b09dc17d4bea666531c924b832542c0e7ba78929e12f935c7e2f6d9fe124d92f7cf065f20be9ad166d3dbdf4aac3bfaf0ee137478ef1dd17c780de3573c63995d4e36761ef37f8acd61d1af985e69b290ab465a164a1993ab20649d0f6dff290875a4f1ede5dc50a73f575d62b0b2e47296187e9e0614938bbe44f61f713da8be53244ab6479afeb887b479eaf)
(br 120
(pk 7 18 0x2e525b197af058f3ffde826a78c55ab8294cd6301f0e5d15b0abc9a12190c6ed0ebacf8302a1157664301dd4396c646b0415ae6bcdcf2edfe2ab22ceed58c4b495fe8962a1d3688830ab5194dcf33c24af212f)
(br 114
(br 204
(pk 8 29 0x9e1d70aae2a0b2c4e62d38ff34f1d8c63320542069349f30ccd265a1f16bd90e5ffe18d2815ab46b19ec3361eb32d0481a2f13f35640fc4e3e652147fd0ef191c3ec6424da789fe66ab25df10614dd82c92ec5175378c48e8dc0d04830236522e29329210380d6bccff927b4dcf136496fe0a61aa9ec0dfaa23f189bd8c84945e27ead0e4378e0953a4bcc9ecf570cb889cf65714c96153969293de6cb29da8f63eaf)
(br 216
(pk 7 21 0x176325d87b68bcbbc4120fc98af0ec933a9ed44d494650f9e026ed6c0c6ec1299aaa9d26296ab27fab594b7c65d8cc68b4fe3f238666a55bd825649525754f347f14dd4d2567ab8de633c70e9f9e424f16d94d2db8977fd248e632cbf8775b465fe7f61798ac92cc692f6a5c925b4e687278f813054efd07da81c6a271466b190a9d9e577ea35f)
(pk 9 25 0x27e2815a89f0fb8ffbc64cc025f163ab9a039798a6b749b2623473fc973ce2ae2ee2d10c7fe42f6559fd359e6a18853fd75ec27c7c6326383aad35267fc3c1ff3814c9755c1f1f4f61f64c0e3da6d58c7065d18c2a9137882c911bcd367513b443e92fd2ef094a9ca76a5da512a7abcd75579ac7634ae75978e4315bc62f031962867b0d58d9dec527f92ff252ad5c60e03a7925add7e8624755a9cc62f0386fc5cf1bf8856479a61fd13d5d1af99ec24f0e8b4a8d6c855fcbb17ab965744f54c2cf06a9cb2bbe628a5323552194dbc6170cc9d03b3d96c2514a1d30feac987899eae5a6a65a7abc57948fd74fe43244652512ba59a4775fcaa376b90acd8443b1d04d5f22f710a91a1cd73c8e278e90f4b886c3fa592121f3cc887e70c95d274e67cd5f10b0a1a9b5594ac80da8258663ea48509)))
(pk 6 16 0x2cac83bb7138a5610ca148a9c925b04874f13dfcbb262baec96680cbe14952781cd6fcde2f46ac857854e8c8755b7e0749b097724877f17cbc85c537de678c85)))))))))
(br 62
(br 222
(br 67
(br 114
(br 104
(pk 6 17 0xf3f36fa7291e9e7fa79d89af240f629fbc48dca9a12d362aed34bee26a3d12d88a7b6e3e11bd4d3c2e2f)
(pk 9 38 0xfb9a2f21b1adcf21d5da9df6ada59ffd56d7492bc0ca5659b37b7c2a2c7d77dbcd25854c42e4c33b0340695db2962a432176bed2ceb29f93b7daf8e96bfe85ba5fb7da38ffa7697ca46315252bcbe59c0d0abb471c373f33894e3f114ad8ecfb67daed394440d36d4e5263150dcdbb1cb3acacfa6cb75431ed90c0d7990f2103552cefb5653797f94e2068e7101b895eb1f6fe45d87c0cd4f252f3fd2d95ee537a767691956e5657da47152faad880cdb12e796a495e3d01f9b8ac6ec632fcbb528735d0985187db9487fe93b63d5891834bcefb4a6b29518e2223a580fe4f9e25b71c323f3a48e0158af88ca45b6337bf5240d629b716bbe5a9582b424e866f35b9de0a87151e91a4b7cb4435f710f9a93df29aff3c8b874574a6d4b53683483b1d3e7711507ca56d5c635f0f430080d9be80a011931908ac54fcf31779ca5cd96cf3e28c19d6d37d76758e43d3b1d27f840099ef2c22adb3f23b896c253ae6c2f34fb563aca4e33b52615c2db67c0d6f9291d36f3d3874bbb8ce5f3f37949e54e1f9cc020696758e23b2bcfcab1824dbf4f3aa95eafa06a596c2e7e0f))
(br 126
(pk 8 25 0x6bb2c79d933a56f15493f4db953b7e90c2e7ea958ed87eaf7c9f3c5ee889aebe65ad8195f7bd0ea5c63e60ae25b3952806150bfc3af5378e5fa70853bff2c57c078353a994cc96c1ddf0197e032946188c97def2d8bf11f188dfeafcf8b07ea778e7793c5fbe5ab36b2d35972d99e27a14ddb44624db2103e92be42cb2d9f68fca9f6d5c59b73585361675f37b0bec875c5f35d6a6d872e0eb3f88be062bf3c9eb29bef0419cb3d)
(br 134
(pk 7 25 0xd767a6c85bf7ba68f72f91e9928ac17ebe5ddcf920d9d2c53b317e8906ecf7ebe42e0c2bf78f9a71120c4b552d8e92dbde1b7241678ee097bc1e399764a9b1294d5acd5562f96b967df6c017cacce390c54d48e4af781e5e7e9cacd4df2c679b5cdb52aa9b232da76a5dfabb0baca4318d1c5e6f58be5ef327f94d2802d4fdbb0ab19ae64db5b18f2c2f473d)
(br 118
(pk 6 16 0x1bc973c0172a111cf5f267a2fdc55e63e40789f68915af8eff79272e10ff88cf58ccf06ff7ca4809ab9d33f7ce3aeb2e4324d93bc6cb2f3b3)
(br 146
(pk 9 30 0xd7db2ab196558a3495215b1a7659dae36744b7ea5aca7ecda6dc444ded8b87a6a5f88daede37fb83a07856b5363a4a82b5f5598c0c84b3a6c15742e9da31d25f9cb8453501e778b1cbf7e42a056db060b16d717ffa6adfb0aca6d742e6f7bf10471602123e5aec24aaa0117d487b65239bcadeefa28d9c1312c7ced894f7ce222876bf2304edbdec52ce671a2587e8b22d6aab5c8eeeef780d5642637218f6c6cfbcf97cacd771f90ffed17fce298aedc482b89b2e392679d300d39ca731c71d6bae53d1562895ba9c026b972c8f575f26af323b2e8b5b08f6c3fab5896d76b3eb2a4b8a6cbefb42f342b729680215e717e079cb6cd47124d31d17f643bad814a602b2126dcd06d372e37968df1600db8b16fdb117ef1cc0214a68ccba4cd2da6de70b9f6bbb8e6012afdecbaf9911c7e1fc5bddbf4da766b4e1f8758b657b6a779f0c1)
(pk 8 38 0x2ac5657ed81a64b39b6f3b2df18d08c61b8de02e20352acab107a2b97453383f2b4307e8cf443110fd1cfbf74daa9e6422e6d8062c2b20b18f5c6768909a7eab3aed935485d26426defc2b5f710afb9bd5482023de537d764bfa7ffc8db2fe1397db6616d99495ecf97cdb6fd2ac48eb25b402b2bed2cecfa24beb324b239a9de122ffba1c8c869c21db53acc117bb88047ab3e73fd65c4af2f904970bf47ab63bc64e66fc2eb77eaec7ae2b2a73190a1f2e7f9e71645ddbed7dbceb3352d83c5f53928d8ab85e6f9239491dd))))))
(br 97
(br 155
(pk 8 23 0xc28916dd27fd99fab41d522af3dbdbf03aecf09096bed679bf88338ec101bfeb3e2fddddb607dd23cab665e16b88e8bc023a6ab7eba9da247a546f7ed8e2dac963a4caaaec599e7493fdc17f6e4e89f7bd0e5a5b1e90c36779a82bc75d14c74bce784026f15391eac42b6558ebadfbdc0d293dc1e4327b2e15aa05ad9ef04fb899a1cd66dfbdd97378175455b66a74a691e639d90624b3fda7)
(pk 8 36 0x705c289f478bd262b01c1f14ceac8f92269a81f115f80ebeae9c8f464f267ad4456b9ae07417d706c6679522fdcdeaa31b293b892d82ac62b493cf99c55e2d4f6103bc7f41cc75b6b1c55fa2b6588e35566f492bcb64d315561fb02be93a2ec60b063a9abaaa8d18a49691cb66f5200d1c2edb2918b1bcd24af617ed98b69dbe2ccd7712ce43275742fde49e8d165946c9372748174eaadf7e83559f6d46525083a017e87d16532f11e0e085e860fc68a885fa5b0fa4aab7e2a9db7d76647d99397bbf56521a2d12316f86f080bfd57864425e7a6fb78718d462ad4320342f265bdcf2d759454dec2b752e9c17216153a2c0f3955658ad1f6632c0fa7ba0c96763153cbcd4ec2079a02ff463a73f78adff))
(br 217
(br 174
(pk 8 27 0x18dbf03821ff9919e68ba70b7376c32170782e32dba679b7ea4ff4225aa37902bb40b7eff1fbdd2aac977292349075683af6e6b81074b5e3413cf34a9e71583b16be6152ff45dadf916fe765c07c5d3e799e3a83578649b4e1b616d956a43f5790508abf50f9614e932db5d025f65cb73cd43eb36582a990df24774cb2d9e966f7807fe7fa149aed24af7ded80c6fcfcb88db61f5718de956704ba030fffe59967a45aaadc78525bb6176b906cd1a2dd35d03d545bcf10ff4aa0cba7a613ad3c6a355f3fd6c5a5f79a48743e88d52aba535b603803d55bbec9ffe4252813a5e30eeb66a43037a74ec3f82198b67a94325a083c2b4d6dfc85c521779a4cdb6fb303b2342e364f7e948a509ff4cdb5b3ffbb8de8de60c064aaf0b)
(br 119
(pk 7 27 0x561fff0d8add23cb5318b54837e6c277adc52d7532d4f0390d0e1e5d294f7b2ba6171bb1d20f1e56f1e2524eec840eb21f5ba34ef490ad6a1c15c48e5dbbe9abcc2c0a531d458194bcd0ebbe38e905d3f2c22c97fcb73ce20c0e678590d84ff02dd4203f1c3e71bb01a78574b588672f946322f8fc87e0657d8b7ba4c659765d38a584940f4598c4b62f3b3)
(br 218
(pk 8 24 0x1c43ea64e9d4338a520677d164743e141fb71fee91b03a34ef1fe0442ba56e8f4a0d46d24147d74f8e0504aed961f493a83b5a8729a15d06d0e936298ab45a1d95ecb02ad8b41584d50e3eaef1177e393cf1d8e99ef32779fe840a3e8d3dc0c0bc4941d1b5d193bcba46d33bd09fe0e934086a1dcf1e9df464843e77aff285ac6351e856ef8a341891caac55e5dd9597f221c19247caf2538e5f355515924d4365e27a9dd0f54cc6932f87cfb42caf58e7ff1c2cbb303b7bc864e81b9d308d88f1a0713e2f49ae9fe64c5f30ca780ebabe3cebec27ff19230ad7786259afa93de98e6a5a3d0389f62825121f5d3bd2cd)
(br 75
(pk 7 20 0x14cf5c5774cf2b29adf93c9d18d6928329d39c4258c7971c6ec2e93298329d3a6ac8941c6c594aef7c831068c4aaf379ee751d6aa68eb878163d4d632da4c0bb1a76936fcdeb20c3116a50729d5e4c76fcb6844a45e121e20d9849e9a0663a60a31fbdc435a68432f79e89a7525c95c40d38a12db085f542d17dff)
(br 64
(br 240
(pk 8 25 0x32cf4bc61f734b79e574ff9a5b032a9e42e9eb107cea06ba79417bd3d906cb6af0cfaa1d07606b3411b4d2da5117744a4f079f0f75a755db3ae18a3695480e0aa6d73d65d1a9c8ef7d459d40d965b0f39ed447922df189f1dc467a2d4a1782d66cb1dcb6461114d6cd24c788eac9b26351f23d9e0dd3a4c9e5b17a4be535660923777ba55b0e5d7c0d96a342e0dd128745a3c173de682f744b20d31eb2c896b607b2e921f63)
(pk 9 27 0x23a6a70b8bf643e08a6ad07ebe4d4724e31a33f8c380d4d253ce3331c569bc749a2923a30d8ee8d07388110ead7505abf4cea5789f7bcb6468d322d230f8f3e20d3428be53c786c9e0de78360c651a87051edd29ce2149e2d9a5b55190fa5001a699a1dbd160a1d6c8304bd3044774589f00bce1f5f1d5aa346bc4940ae98ee07050b6322ee8f208b1412f757d2f81e1f192fde920596a49aaebdc5e7695e4a05d9814adc4d71730c7803163ce585e9a4f631b33c95127bfe9afb29ecaac7765cfb1b19250f8941b2b7477fbcd57c77ad8b55e1d5ba4c4b1a3d11a57ad79f138ba9c4d648b2314a5a932d9187d24281fa61b051587554b6ab495b9d5266ac63ca3d841b0eadc15340f43a0a53df88c62eb3298f9e68c659f81dd2e9ce2af38b0cec9aa6070761c68f65bdeafa19e1a07b9a4a6be55f71e96ecff84b))
(pk 9 28 0x1563e95e088cb149d06eeaddbf2906dd49ab37c85d4b275971a467bc0ecb4d5ad77ba9877ad3538d5b196ce27a03c98b6482e4ab7292bc7c468417a97f6cb539092878eb5bc96cbce0ca3205563b90b8e27536e8ef1f1dfef06ea997495b1bdaa4ceae2be06d8d549d3a96d847aba0a875baec38dc49abb039e412f7192da34cf478c4f7fb8fab31dc287ccfba7bdb81e0da79ca1d8753a516d5e31a68b8147d1bd695e37b529ba8956ec90eba0ae2842f8dadc7a9232ba0a87235d87185dc64ffc064a8f615b81d54f2cbaeb154cb63d01a17c91996af498848c94de275aa4d7c204b696349a794159be42e8d43aec15685a0eba72ba92eeb31bd7d4e069aa2cc27e59768965f46145bd25f353b6761735fe44a1f4589fab12ada4ca7578def76b8329c3f6a06847bfebabef77dacc3e1fcd233b5ae2fa952c84c25f65d756cabf19ee7a5dc517e9886af82facfbdc0bb871c9884df1a256bad3fd5e0347f3b0b8f7ff3aabeb7e21ec09297de36296c9d2d1e95e422305decbe42581b4aff5985df3c6c7))))))
(br 52
(br 114
(pk 8 30 0x544a9a39a96e52565bebb5598ea81aff3a45e7fd8e58faee221cec5b71fd2c7e76ca5b88192a4fed352c5f2ed12a39af650fc1e35d254b67cb3a3464b7ae363211659aa5ca769d22f4ede65b03c5c724dcf2bcbe06f3596b81e03dda39acab1d1ab14edc5bc611cbed63591aad8b6cb54869d8d45dfa03d72dcdfc4b6fcac43f471b63de52d90cef490516dda90cf88f29ddcab6d625243238f54b711d2b6fd4ed295823f2d2c2172ff37acbc672bcb3c5e63db36ec703d5c60105797ed0c2ab7036d034be424352f95e317834b5ce625394a4aad85fc42db9fd8f0c7fe3381a4a9252fcdc42ead5faca768b3652979b08fc9404f3b105fed2c7f6cc3c9cd6391e02cf8732a092bcd534350073eaa97f68de8e58ff2f34ed657e9aeb7b33bbb9a7)
(br 98
(pk 8 23 0x1c995ded96db70ca18ad96274de2f012d884e63919079638da63843b774b1de407f146393ca50cd2e38e2301fb597185bca4c6430d957ce2b36d96aae41bfb4f3b09e8de5ba96fd0d0cde7178f4f7cf58836c6023edbdc72e7b98d6c79d098c5f9427c46061b057f91de5972bc0178f3cbaffb72eb907eec86393258e0fa77e9bf25037f9c80ca5ffb66f3f5ffc5f6aa94b63b3)
(pk 9 28 0xf8b1d54a76de62f3b5e4aa561d5dd329bd1417a044277610eae85f353b7cbdc0f2db2e220fdbacafb5fa7222256cb0e936340f16bfcfb06472bc2a46fb854fd28b4776cdb1ea9758976f45b221a576524fda6dfe96391de443d12e403d113baca896c228c96ae31ccf2b6159d69e01d50aa91cd657f8f4cbb1a48b45dbf3cbccaf23be5e705cc6f92f07fb6de728fd4b8e69d8f56387ef276be42e477dab28099539aec6f977744b52e47589bc01b287a1b0eabea1a7e0bbd14ad125d9a749af977b8e60ce2fd28a5fe7e6f1e669ae7a5787f56177c89fee01db584dec61585655ffc76c7f97d62631e9e59b67257280a6be8acbbdde73a7ed1e5aee2f91cde6cbfe81fed874db42ab3197dae56e4aae2925f7c9b60de64729355d7bb2e0dd356c1c7aa0159033c90ac765c9a7583758bf5c76d9f0fe761707a9f3c4f17be56385675ac4e380376e744fb21d1facafb54efdb32963c864acff5b01b91cd34362fdb714300d74125667b89298d765f48caeac778e2fc8d3479437fed99ee5e70b6c6b2ff79b7ef38b6d4948eb121b2d7473714d3d538c7f2f75985)))
(br 232
(br 174
(pk 8 27 0x658cb33973183b99460ed128b3a4930b32ff26aa703c7f99439a97caf826da79331f32e53c7a1fde31dd8940a7b9e47b2c7abbf1bbb99e165a7cf820b1dc9d58929bcef3fe354deedf84b4e52f7210694e8cd737d994b4733ccf83970aee9e69e798fb2c18859e0ebaa68d1dc0d21595eecfa2dfe2b4afb03448641e6301ebe6a65a787d66cbd50f59e4f55a4d25e6176bb2e5f12a91497cb38a9674ef382416320c49fecbe5cd)
(br 119
(pk 7 28 0x3e0eb3d774c9d03a35265a1e5d2144f8bb5392073d6f80d265a1f4f13da9ef1eb2cb6f321590382227c9e6a6bfa7e3b14ef43ae83f528d2d715899f16cbbdc8b07ad1cc3e896290c0ef1c7e1752d1acb96d5677b2d26df279094aebc82b3f0be52966debb88af8b5d1965cf2cbf935df2f73bd8a6dc5b2e9c14dd498f65bfcd54e633bde60780fbb2ca12068bb3)
(br 207
(br 75
(pk 7 23 0x5217187353aae828850fe3a6acdf24f11838164b9ddd2639dd9bd4e0ec0902d3fbffc0b96c2d8cc253428749acbe49303877fca4170671cfa1a2979d6d34f44d3dcb80cf2ef01aecde2a52dfbdd75654ef79e4cba18d1e4dee2af)
(br 42
(pk 8 22 0xa6889b6560b4da778758787c8c8e437774683b326de7895c46325324604b512d90f96734bb57812339e4d5f10d3c2c0b2193ce66ddd2994cee79ff88b3212b25e2945a9d760af78acc6831e025754e9a5b73af3e7a097c1d8ee6da7bbba3c1e1792a2d96435d8c6568f18dbcaf23cfcc54395e07072e02c399e321227d8a0ecc5cb94eef3ee342feb8fe680be918757d9edb057cd317d3cdff79eecf4d52ec533e1d74ba649e1f493143f4c1dffbc9ae5a0657acb7e03df613aaeca4145a9453741d8732c0f2e25e2ff3d)
(pk 9 24 0x18d286fe6923837146ac8eeeee1967ae85dc4b6b2be6d92cd07e6576875d15f5647fdac4431a47c9cb82b6d99209cdef77759538bca8842da69534a7e6f921aedddc0d4ef7acff8475f599a81e9a4a5781acbde9e1f9491f9eba78e943376062f0be6b8bfcf4354a37a379a687e2ae690cd57aeb2172795548a5085f8f0365cafa732ff247be78bc8154f02494c8641e5ddd02f3a258d32de79bb64d4322cbc2f39b6d352a4949a8191c851af93e7884a7eaf15e2e078585e2b0f81ebb1e7f8281d91042c4b9de874695eaacb5d47d3825d4e0af81653ed819dccfb5d75240c636f2bc6f479fe5c2d0396fc7498e3c9298752ee4940b5c5ff902cd230316f17f9ebd1472fb99f52c86068afc8c165b2ce3192a3dc4879daa5b7b5ce5553dd0fd894cbb33465dbeccfb7b8b84bca4621065f1bcbe797fad17d49966de7cd32e4fb32e8874b2ce8b3ca3d55974e7e31bfd85c7e6c7)))
(br 75
(pk 7 19 0x2d19f52841649b41789e70787763062dcb997df7bcdf252d3ce0c99a31681b183ab621e2f94d3d02dbcbaa6322b4d27acc2fa198280d3dc5e711e7ae967e5660249b8a983b4d1ceece20e9768d6682f93b69a692e05a6b7fde048bdef3a81e8b196308c2c6535ef3d0a9e69ffc7106a765c64f2ef1bcb6a6e2af)
(br 53
(pk 8 23 0x12819e7e23d318c896341ed374816cc3e5d27c8334632d77894c3feaf2350873007fc3ebe5324d1a983253529d929e4ca774a75f25ca63e01809283ffef204e280c3e9a750a048763562919489f274ee04948348905478668dc0c8bf93c64b0427b6e9b1976ac4fbb79ce616edb2c8f6f2fabc5a6bf8752e43c98220585629d7bb8f24a7b31def1025a19bb4d0becdf2a721cb8c629b02a70f8177188ee9321181ab7bd7ceae24d4a558518eec4a3b9e8b6345a316bf118502fde25bb71109dc3f25216a0592d9029aaad96e243c9a8de46321930ee7a4da7ff16fc84b)
(pk 8 25 0xff33cf2b28d293bc39cd1483a6e2eee57974c94c7ccf6ddd909fe14a68f492fb14d43e3b8040776c67f9cb0e59a66a433d14908fc972e2d18f09e50e77aa96cea71491dcef278c9d4b6af0553949a8951e791e47eace364abba4216fd88e4a9c46d43e292a67d932f747a1d119a87d747716de597439d499bbca67a1d3f16a57bd7c2da58d0feec2d0e1f1cd74cf04698c68c57cec5f1730aec1c63427bd0ca71216ccc58eb64314383f4c8de446710a771c4040f22de5ef6a253df766a9344aaae87d0fddc6367a3c64f40aba8f459d50f4ffe5312833bca6be29af8f99ebb0bd29decb011e72e531ea4dd09f4c144fc683a0ec9579ca77a10282243dd8f38a44dd02f7719316694c7cf7d23a6293e439e83edfff4be6d))))))
(br 119
(pk 6 16 0x14f29f8185d9716be5ffaee24af703ce2061b3921b7d7576f1e2c05db6b99fc5d23c8af2c2b8f23ecccf15a7)
(br 174
(pk 7 27 0x107e5bf06e6f0a8c8ee78df1608905d26a1f22eec0fede135de73d36d0c324a3f21e5c3fa717fb38074b543d034611e7a1c3e08bc7554441e534f5d29e6906cc29c1a69f94e6f0f9d5aef336d0a49a97dff540dd8c2b1718d6ca5fc8b64a2506a75dc135d4f6679c1e161561cb)
(br 53
(pk 7 19 0x17a3cb48fdf82dc0a08a72ced33e564494eb911457f2448ad670c7fe891c7522e679ff4c65768f65e2c6357d03ecf099465f2d11d50db2e4a74acdf26fc83b74e459cc334b6599f34c2829e6bb7eaa9af27e598198d543e46a74d46e931f87e9ab4075232f4d9e1b0588182b32ce6af96596af1e4b39fc48b6dbfd4b0315b8a56f)
(br 64
(pk 8 18 0xb9ef2366a05a78221f29dd1e72e17ace687e2a6f27e58cf0fc19be9c10df4b1f995f2688cb5bf4b0059723cad50fb2d8c79036fc14645f2ab616d7c164f5786ade469a0b16b187d75878836319da175385acd963cc78de8f658acaf2d81a2cc74d9e168f7bcde1f158c81ef33a49eb3777827c82ec7c4896327bff6e6a779687a141676817e38ad754b02c0cfd6615a78ed1505d38c8e95b2266a5)
(pk 9 28 0x53ba6abb209c76c6def1053fc72eeccb33d0502a98acef0fa25a0bdf1e5d9de64f26d9481cc6bb59bce5f59191af4cbd9f3461ef92a5793a19cf2de7521e7f8365d5661e2e52d098564848fecf903e27f9e949c4c6428e3180f7d34f2ff22d1e5b65bce4f15bfd7c2b579969a7921a095eff11831e69c14a71fc5dc526353556fceaff6129684fa45bfd9779c560af72bd6701d91bd9fbb3f2998ca6b48e06f7a08e64345bdc3605b310212679e8569ccf792cc03342f31b3cf3c4ff4d5b4a2b2a8f459e4659e23af976af0aa784f2bee31a75745fdf1d41aaac95508c642f9c23a5a85b0b530d9aff8f28206ab4e2fa9394aa72f9c5e8b238af6cc3f6168ec491f4e0590c0f41398b78f3d2da6a50bd96aa428bcb895f68f1cd26578a41b2c1d473189789168d4e9ade29bc91bce2d032b2180d6494281e158440b1e67db956ec83e39ca463e91caf1e99394643f746da34f16cc7f23c93dd21e76e9d9603c64f2920697ced1d667196765d9734fde8b6d))))))))))
(br 180
(pk 0 0 0x0)
(br 232
(br 156
(br 155
(pk 7 22 0x1d9d361c85a69594b8f30984ff94a79665834cb9e482b7bf0869aa44d3fc2cb58a3c9a1247dd0342b4f6ff6c0a5a3a4d91fb7ee26b95df9c3a16870502e0804ed72902a2e2069ab2c84ea8f5d319e63431dda44a71e5e2ee121a0a882cb4fe37e9eeaece3f9f948db2b6fc6771058be68568f6301a53faf7b3)
(br 171
(pk 7 21 0xad779d1adf9d40a64e45576415da79695e058f2d70997ee21c0e5adf678aaee0c3417e5d7c238334bbe26b96909aa349a150e615b21f140a0c6576e2c61f93456c6e20b2bd64f22ff35d)
(pk 9 40 0xfef733a29a62cca4cffd4689f79d445e634d2783798cb7ec2235f10ec35a3fd965caf1d3502f5fcf11a796c16073c8b634d70af39aed5262ffba6de603194982a14d6fd8442a3fa65ec95ff616809328f3c875fb9eb3f60749a68295e7f925321350397f7c2d02ea5878ebe566c6f76fb082caf59bb3cc1db29a97c1dc3c421fbba1e3d7533ba4c5ff70ccce82d1ac3dbf354dacd44fe49a96f95ee40932be2f3c90c111dd8a33b95e313e9311baacab10e335269392751a07055d83afebae22d4d679a9e57416528e2fceccff76117dc7f47f23a79e67ff91aec69b0e35d91c9a77d64af2a318469ebe088bf3401aa76c641b957e46e42d631dcb3a4f3c3fa96583752c025fb31359ec5045c08e6a5a95b072a5afd66fe3e8c918579e1615f70c9ca15d30908749e3fafae8cef82fe795b7daebb27fe8b49afe9119d4b7b9af6765296295b6a57ac80e7ee7aeacd349e0c2d6301d7c651c72911cc0bbb5d23f9c41d71caefce39b14425fba6595c780ed3339735c0de473bf3f)))
(br 174
(br 120
(pk 7 21 0x7e076f45b7e618bf5db3c0d12b30fe68ad55287fcd0ce7a9cd737c7ac76cb3af8655e33d7d34568d594fe4dff8b864cf069ac66d90cd40d0837394cffd19d657d9bcd7ece21a5a44fb9aaa6dc49965f1735e9c53366bfc8f9cf3f29c4d3fcf0bbf4842ce875c3ef9c3caa55d7b1296d72387cb4534e71caf8f79)
(br 96
(pk 9 28 0x1fedf927f8aa854e47313f8feff3c9f8f3bedf8c9bc19fa3f53abc3b817fe3c19d5eb4a7bb10a794fee2499d532d0bbed4cd35c524744fd883f6b5e68b6fa9cb69495055481a661749d113a533458e06a6a40d538f31699a4d126b9f5ee294d92149f4a94ca51c9326d1ab3f0a93c86c4a7c21fa48c5fc5580ddf4fdbf543f3c91a975d4443f32078ad2289530fe0944eea6d2681aaa9b5c1c3fdf7b93a3c94cfdee8eb32444ed3adf63c9afec2de15b0f510380ede198f2093e516be78dfbe3fc39194e628b28d50b9850833174c9ffebe23e59537b7e894ed1efb1f8ac7953a212ea77406a8f3a27cef1fcbf28e78a6961b3905861661e9e3fc2e6ce5bb0973de3f0555b0f1e4bf43d391e6ce2b1cab62ce5ff5d99f1244a799e7919d11488ab7eba4f05f77aa21fb80ba5d9974f27dad37bdc9edf833082a668d3fbde53b0efc0d3ed12430366d6667d5290bf6fc32fe99bc8b577e73de2a5612e4c78d27e6a5)
(br 48
(pk 6 21 0x4188afac62c321605fbcb1f3e194441e33862bb0bb3eb8c83e70cbfb7e19aa68aba038917c2a17342ba586f189290c16fd76ccf303d3cb391)
(br 36
(pk 8 30 0x11116767c7e2a6a0f1e4de63156bd31f908b77e6479932c7f7018b8790647798ad4bf670cc780c9f0ae63c1108fea855eff20cf9c4b12ba407f9c55157ca768f8b79b5d12cd5761f4889721bce2b0dc79ba41a583c8353045f2192b592d4e897164589b415a6baf2199d498224b87cd576aa8f5d52eb8c30af81ba51ab1355da9c82fe63253783b1b3be5eeaa9103e694ed142918cbef1d12fcc95bf702a79b662d28a52bcbe5d8303746421e75f2b0f8569484af05c182e64758282e1f550760a2fd35a29ddf45119b39e7478aa183f2267d39e5e63a54c6ce0a933cbccce34d478abb383b48c103c3f53ac51e91254db30b0ac037903d12d74e94dcf89)
(pk 9 32 0x17cb5112440c33053b1e567225c7ac7055e5ff9653bb23c045cbcfc5906962462ea80f65bd1467195a63b08a18dfe77a4929687cd5774d0d187a4c77517978e078226aa752e58eaaabcf5f4c776752dd2658fc748bcd0f31f5c647b452986eba41f39045766414f395115d806e179ef33190d51562c1e44555a9fff21fd38cf0b6d5fbe5e67f37829aa9dbf06458c616f3195381e88d7190c152d2a6f49b7ef716bc8f33b0ff5c3e4316c303bcc74d3be453618590c79ece7f338d1f04ece258f7997d4e327941a5926190787c820dae2b7ca96aaae3059e644cf0cc7f9c17e9c8462f1d258ce34352bcde31f49fa644b4df23b803afbfc65e4abf7ca998c5b67c692d78d2688a1adf8f29fce091f54b6a18c6dfa9e44f32b03de73cc187f2c1585dd27903de79a15c48163a42f6d9eccf314b1582169fef)))))
(br 126
(br 153
(pk 6 23 0x3c6f7d3473a96a4a1d44cb55aea4a332fd1fe7e0d1e5b65c37a35253f73f41c530396a30349bbc9452d5c4325a3b918fbe54e35254f)
(br 159
(pk 9 34 0x1685e08a34984da33e9876cb8673d6fae75e33161e12ea4954e27c02397323ee2a4eda060b6ef00db424a7567f37cb6a3048196a4dff0e0ced83b9106797db51cc736c2c7f9932cde2ce16f953bfd19f76265ac62c46b653c3d26532d06197fa20c4cbcc5a08be5dcea27d25be931f51288e7aac32ef3ffbca2c201a99a98e19f353b3d2598a0581a2ccbf19bd65cebde19ffa2df713f825267733d9700bfcfe8204c3d2e28a0e791c1b96d3b0b87e9d81c5a254e534a7f29f7c77616a45a49fc7722f0a9c7c2a43589fd9e23ed9b64344a4d8a1f9af78c8a7b70ef72da79e319b5182c2aeaff712d62a9749a71e071f6fed4e619aeb92bfdca894ecd72a6dd50c8b8eb1fa6faf744597629ca7fd3b09e3471e36cee12555bba0de8c85488d3bc2e691d6197487d344bee21d3b328f611f51b9d2931dc1bbdd04f31f8b11a1e9c016a412da7917121ae0316f72d8bd3b44987bed5677ed85cfb528f71cf0b4ffe6c7197153272c5b3cb61d28bbc7ef744be4020b479a2a4dc54e67bfdbe4f5d6a1ffd)
(pk 8 25 0x1681d0e94fe8d058ee7bda8de9ef312a120fc9369c281e2aa5ba251bc973c82d455fd10386669349788977d749e8d2179d30fc3b8dc74cb3e781d62fd02f1469fc4fae867ccef27a6ccf5246e2fd9e77a245e84185e011e61418975df700b4f9522cb974eea31e61e4dff3501c258bf7ca4bcd2619b89de1d933045ef49a492684fe27c330bd160c07e677a9c7c8b16d4ac59f554718a35bf2955eb9dea749434097f0f866ba9a6a5a6f0c82d4ec917851e1083f77c8aa3)))
(br 120
(pk 8 23 0x18d84d477438187549ff84dffdb3bc1bb7d687cdb920f8b8c642b661df866c925a864b6a698c294e20d0d2d4926c1590bdd97d1ee34c75a1dbeab4690d0d4481e2f0b81825f2bb1fdd12b0abc829abb4e239febb73a93009297a082431d16bbf47e17fca9c3adf49b8ad2aee9760e7fae90c926cb5c55e2e97c394c8f2f5bebc606df5599d73aeee9303b8a0a1d7c5f7790c7f9903a4d2477eb92a9c86910eb82e2ba5b9a0bc1b5cf)
(br 114
(br 186
(pk 8 30 0x15584b394559967b23381aacb3b2b7a6c4ff185df28dc069d2ac5f81cb5661f4d46ef9230bcccb2ef49894ff6f579fe3a995503a343e46173bd260a5953d8acf84b12d8a4984940f88f7ff8e606016a613edbd056293ae1b8e0a13fff45785fc51c5583f3118cc17052d21521481d159563a6d220785cc36615b08966ff46e3148f82c7871cacc91e7310669b8c3af193c777eaecea933bc2e27850641d5814661781a301a12ed4a4b88963f6d8c36f3cc8e687559de04a68bd1ac52692421f279447566514700963e11b73549343b4b9851bbc67787ec864b5e3559de5294320c2bfd30b55f)
(pk 9 26 0x11f10f9d5e6871787f9a74acd1ec2b1cc30752bdf587bceecbbcf7ea63a88c850bc48c9e99815d40d029949816489f17b3c0a55a513e9996d249eb2a3ef79811a7268f815e3c390eb53d3576fd79c8699976c682cf4981a9225e202a56e313e62f9894c6640b4e13fe0a84b250ec4aaa9293438b6cf6a77a45c43eb2a72383b4215520740987cf3de4f2324c24b6ecfe79dde1f29c64e3e6b2149b0b8bc0d552783c053b9e613660559db712ec5ca7e740f2db71bdf5afcbbc517e77966ccf78f83b4c73f91844439de47878289f2b1efc3c1103d042e27c959f3408a69fb9ea41924ef58e6f11c12556332c223bf8554877a7251df64461cdafe6a63ad4994e320c78cfe4695fb0f24b330e2d4da5ccdad40ef8adb469a0625cfe934f019de924f629fc4f3bc2475b1c9466d46b54e236aa5d261d877fd0faf82a2e074952eb14dacc0cbea25b197e87c1f52f3539283e9e6aaf))
(br 186
(br 96
(pk 8 21 0x7fa6bcc0c75252ed681ffac9299489fe9d4101853bcfd378ab09de3246096dff18ffc3df292df590bbdd6277cdcf0ccc3744a82b2b17e8fde6d7614f3cccfe28e195d8f00e0d480c5ecf2319427fa69d505e32530a0ad17b3c5a8df28b7bcef1d4749bbe7e835907e9dacaeb78cfa205f56a6a97eac44acf8b3bc5b24d7e8b8dca3e64ddf7c8a41995f1282a940c85c634774594bc6157538e7a662d9326853341178e9159ad78f0984775f1769ffa92417f8cbd746ab0e30304425e689e730e65e554a2d25238b2691b3a41f332198f63)
(pk 9 26 0x6fc74865cb6d9c7e2d5b4d95bdc4dcb5dbdfe612998961efcb328d7178c3b7671b387ce7bc735cb45f98b450e3e979bc7f7b7cc919a87d77163c72b78c9e1f3fdbe4adf9491b8a4c3e2495a4c75cd5ddb671b381e0a77448c63fdd2f3710bbe5d9e6856241d90b3c0f78cb8c9af3b30b659971bcc6cf35d9d9687492afc12cf4dbdc2e38b067ffc707d3c9a142e3abc233d625615afa2576dfae93c2ade55e201afae9bfcc42216a15a57133d1cc5ab2c57c65e65e27976259efd1f828cc885619e5bcd25f242be06936fdeeece8d3bc143e6abb10e792b8c10ac470cafe79fe063e95a03fd186ef0f8116a6f07528339e9d3c6f1d22151b162f93c94c35d81e42e29120d9e1168cf328b46933bd75120735612efe8287c95768d520216aec942f3ba25bdc1103d63e7b2c2d014f5d4d85a1f5d1780f989f664103d17842d09279aad966cf07591693ff55e5d084047d12fd59355d829c717e46f96131b2cb63674d1da9e733dc2e40a4828ab7c11596799f766797b8904742b4641f186615aeabc5facc0138e2b714daca0a0881e36742638f))
(pk 7 20 0x3fc199252f8ff26b25a5b24b18c0dde3bf09340ee83fc15d98d4b0a303cb249b197974867791a126d39e6af0b6ecffba4e8bf2492bbc4bbf1919765f6178def933ce472249a18546608320c11406b2325d2ffb2ead88c66688ddf9e251498ccac851180e0b3d1ac22342fd2395e4aa5d6407769301acb5f85208ae69de894f)))))))
(br 97
(pk 9 30 0x20995bb182a7687ff27b2e5b610cbfaaca7c49d91c654efb41619adf0856d12c21f65909fd47fc0ddb02dbc05ffd58877dbf03ccff7555996e7f2f3ef2e5bc3815de4f4a5295b64e8c4ef37b7c0ef77024329cd2355a3df6fd1373f2e7f3f54909b69e05d194a6b6d3b5987d4ef330cde3fa38c5be2d554a5b1676e4353a13f53c2c09119fd1e144ff1067bd9e9a74b2d128b1cc469da6c10183cdea71533a310445e4f6a2473dc586e85305d86071f5093adf0fbfe317b833bdef493fccb2e05e22a6f469ab09ff4535e4778f37479ff01f17bd4e32cb9aabc7f8f23e5b51239fd0aad5f5f64e885ab2e039e59f5153235d67b7d3b7e8cbed330c548c7eedf8311e68c6ff5a01eb5fa549db78b41617237b81ca49eaf1fef496922124206eee32896f722c1e6a1f4559f4d53819bcc61f16fb93b2dc8c10afd91796aa893f4865aa59bd6e6a55fda45125653efcab973deeacd2b90f7d951a8f1f41a98cae9c94d681c5ac08873c5b442ae3fa210efdb7caf00edb0b2bfc159b8a3c0df61684b4af79aeff945662d522cc2c7dfb53563becc6ba06907dc5e1485aea88bcaa53d)
(br 217
(br 114
(br 104
(pk 6 19 0xb2141243d72bcbe3d2901f9ac4b771c1d9286f069e2305c511171c17c63797e4c59a65e616a79f1)
(br 78
(pk 5 16 0x79c186e395b30c8ffb43ee279153a42e3acd49e7db345ef3)
(pk 9 32 0x2a9ca48beb2d459a6479e25b71bc19fde6523185ced0348d65f684868256471ebf53b119bc35635948d560749239bce5232ad29528d7181bf9c5b748a60986c8c321151721a74bed651e85de8a0bb3c5564e923430cf99581a2311af949096e967e31f1538bff20df0584c74b444f2768a90aa9fde6de874cd24156e06acac27f2131aa8373f588554a9c3ed06525a3d2f90d2c86f93f9b38e9eee2968a3e6980e6a9d64b55ae32098fce2967e67296748a586768a8b80ff463e3ae590a9196cfcf28d03562437ca9cc5f3b96443f07f5ce661395496e03729287559de06e8c065a1de7babf1094b8e8212e0ee9c793ed3bf3fde21235385c76e2f36708e0a8f894b2d9ef030a3d17b8d90c80c28f4fe523bd8cbe592f28fe969cc72f3b898565c4294a08c8bc7c67add44e5653f90a33194bdf5c71e169888cb4139e03872c9783f6e434917d1cb1d5e2d3d58956a4c237d55887ea45e94a5f89fe7f8517e99441b181406cd076f18c64ab65f3bc8c3bf17f129489e3e57b891cf3fa52c84a4fe2a3fcd48adc5b8452f3bf56eff3d1bc0d5e03154a38e4a79494880ffd62367aa23b0adb9db)))
(br 126
(pk 8 32 0x1bf3f6fa66fd0d44eab165a4ed87e1bacbf484a40c3ed82912ad1afbf416ade6433bd040d489f7975947edfbfc180dfc53ffb3ae3bf143f21769b7c4065790c9871cfca575efb4fe0dd223276b8b5ea8f25e5ce92346b14fe77bed04641e29a0edbccdbab127f8876c5deec2286783537981dce87c0739ff9496237d3c2288e0b834490dc73ff0849afe7ced65d53fd9fc62c6f153b5c4ffcb0ba24d162267829669cb52d342eaaf944b533c33fe5e48a09e87f6f3ff2c9306fd29ec9fe147de5a101d9d10d2c42a594f55c70c4a54708e3f18f2c40b9f595744a459fe17d8a9fc8d1e25f7238bef77f9daa5bec7e8467c3485ee070465eacd3dd3df2175b)
(br 156
(pk 7 23 0x542e47494ed85666bf50e8f3fd0a891eb295e2aff03038fa7f46e211d32f1058cd48e7f5b95ee287511791fcbdc3e9b6cbff88d7c5f2a41f717d1c5b72619a032d1ccea1d2fb2e5b511b3a228f17cbd8c6bedbfd87f73c9a32a374cf169fd1ac52fbdf352857e61f91d98be724642b293076c5e657b7e4ac25b03354f)
(br 120
(pk 7 26 0x1fe6321254696dbf3beb2d5456e4cf77aad26925794e3e2f26f10ac970bf45b64722dc17f05cffb206528d1657d8569d4fe4a3f81bbcffdf95e2db099e5f2da2e09bc08efc424a093ea34cf68aaa2d958b6efae4c856b76a0eb72a635b787)
(br 118
(pk 4 14 0x7c91d7dc484a44bac77bcaf5d25593f9c7)
(br 174
(pk 8 26 0x774a7da2291529aff3780edc6f47458b62da52149235bd6eaa67d378e21add74b69384fe564d892e9c7a752c1996fc55873d2556615b2bc0ecb0ccfe4f06652f3d299d0cee7a991a25113f93d68b7cf0cc8db62a072bd567f2ff8c2fe79f2b5bf212544b2e9c15ad90addae466f2953a3d24fe0a57cc7350f8ef31b7eab0fd28ee7f4919350b8beb73608db2b378198549377ef1c3f32a5a9c33f241f38675c8baa6db5d3cd57512b3eee3180d299d01a30caf968656f4e1f598a7a64745dd11fffef14e65b7e3125cd6595584fe9a6f4f11d16b744a0bc69ab66a0f)
(pk 8 28 0xa62b1dc0317c8e540764d7fd61db37a253c0a8611bc74c1ee20fb3d282202ed82a2663929fe0a982592aca9de3dbb75beb9d07f4c7ccdbf6812c0604bff2fa4d35be87cee2d49539281aacfe1dbbb8b759712fb3c92d23b67339d78c7583cffb2cd05f469eaf00e096a9d65779a8c66bff90828e66433c26985c7e31cca6336eeee43350462c894d2d5125495bbfd22437ca2cfea723ba2330dd78cb4867f1587c154bf9c4a2d6dd9b30197d5454af594a5e3984298d166f717da77ac884c96e8c1115c796402e784857369a66753bdee190794d3c33249462578f1a78f8b7dc6f3acc1102c39fd1e6bef)))))))
(br 67
(br 104
(pk 6 17 0x3d219c962161f044f3590641059ca2f94f3a711a4e440605856f6fc8e066315bddca2de74d5459a60f1bd66e96fc47f2f35ff597)
(br 114
(pk 8 28 0x79b086584ed23323ad5c661db6f594c2d494a44330ff32a398796f0dcfc0fcaed8cf9c7f3cb0929da845e19252183767dca9d9da2f9be80d489bcc3dda06cfd50e5f683b67696706eaaf35b034a3b880ca4af352396717b8837170a8773fad8be2ef32152dc54c8c7fa09298cfd1152dc4bf84f3230621a081bcc1db0963a5239bcc9e63252e24323cdf470387b5d65378deed0359f52df637a3aa561c9481bb7a76922aa29167d076cb2eb91e9c6d8b8a98d4ee24aa5b3e9dbecc3cc64725538e633956550d52cfce23e91fd0191db61d179e5faf3a9c7ab29da2a172bfe47dd57ed88de0f)
(br 90
(pk 9 26 0xb8841d72ff4d2d12951ca569ccb6c325f14a152c6710efc8b3fd08f564d72e6fe9b47fdb17ce519b7567e0f919b62b9ac66f0c8b6995f3ab7eb7036b949bc92d4bac90ca615567f269ef98a5181eb76b9aec63197cacc867fc5b64b2ffa6d30f31c6e294245cccd76a31864ad672c8fcee15239167f4e29ff8557c87e659538aefc88ac83490c88b919d4b6da4dbf3c15e788e453bb133c2ac63fd921f705256b42bb657908eeb29990ce494d7dfac443f70cace6a6f4f0524b4e6fa1f3f8a6d3d318b54909296f6c0ecc9b6de1f96949fd64d5561fc3cab57967dc3f078e6cf937d2daf8bf9758e1085ae1ffed6f6143b6f2ecb05035e66b8bb08a1673f6ba18a8e5181556cb53b5c84a62d6205f722d4d287eb1150aa948adbc82e42c5499de579a87d64c6679ebdc336e4a6f03c57e7)
(pk 9 31 0x7ffbc0f43a2277b940c8de4d72e312ecba25888e7f7702f99694e53bcbe473ba05391f5b8e64487160bcd278fd633f916e54e7db79cef8e0273c175f8e655cbbdea5c2c62cb16f0ebcbb929c7c21a75e5d9b5de467f9cca65372477467e5eebcd729fd22dc4a7cc9e5d6792589eab0a3acffafc7ce5d9722f23c8fc2e8b1896caf65dee8627b2f112abf452fe605beb2b11503c53845f4af71cefc4fff02d38158c438b02f11d20ade77db04ed39a285cb6b239b2ebaf445aefd2ce2ae34d6e431e72cd624d73194bcc15973d79c8b19ef34c54c6679ea44bcd71c8845f5b2ceff2bc0cdef31672b1a45f2aa03cfc9e37978f5e7320fcc6293d16e7f345f16b1eb87e3ae206b118fe45ba917db33ec985bc8e552f3e5a8e4a56edf1c957f90b8bccc66f0491c59b60a4f7f1c966981a2c2efd512143e5ccb997424a8b391f87ec6b12337992b))))
(br 52
(br 80
(pk 5 18 0xf9e58a779a824db9a078b8dca15b8e3d7772da9d12c7365996db4f)
(br 96
(pk 8 26 0x84470a11f257d645e5ae244529e323f8eff235bc71ecc0af1b191f6e179e4eb07a5f7f8bd3d12e69de165c70331b7dfee26f1d62f3b95d302fe8c27979c0d1d692df3b9aeaaa484527e9a279b39620f7f86ce06de292b721596de723894f4325bc83b12e6f4303b9c95ee39e56524be5a9e6f52e3d21aea68bc2495c87d65ae3179aab8a99af665784b4dc707ce62f019e91c7f6f184d9d5524e3bc60915cd0e50c8e39fe8a2e49f0ef0e0377894316329496f8bc8e6f2bcf9e218edac2df590481cdb70b1de1f1f8e3a13d26321adcb2538f2fcb80d6e2375f9e83b12e27adceec21ed929ef9be5b518296cd2dc14af2faac4bbcdc4f3fa5377ae8e90ba37051e93ac25796a6a494b9125caa9df97cf)
(pk 9 25 0x65c72fca2af39becf4d79c5ccb97828120a888bc9173ddce9235d0c8d7b28ab3ea5624a6a7a6798c55f65274a7646ba32de33f94b712cc3f2297cf6facd23d1d609193792a6a448d750c31ad9675941b8a8b8cde4716d0c16d0df22e33791c2fbb8e39beffb73950d560bd8e0af9cf235d65a44fcacd77919e5a15a2df37b8ac859bf33dbf2e78e221e97864e5e32d6bf870ee1fe5c7c445bd31e9ca667a9dde871ebc8a7210b263bcb8850f47925d11ba471e1e4c61bac4bee2166f4447f2f2d78cb732cb2882a1886ef14a9dfe3fba29f8d18e3fec7a6aca730ad3c2985e16fd62e23ef2e0b52dc526bade5b7981667b965ea9a91ecf3b84be282534b39d22f0b93c1e678badf4eb2ac4c64a3f17be4e979c12434d27fb96206e9e25c0b72f715b7ee2aacb235db3)))
(br 156
(pk 8 22 0x72be5f4ea340e3ba4d182add7438dbe1d1198ca9fc7f5329064de257ac8464972dffdadd1a0a1759a4c38dbe1d033fb8a12c98c3384f3bf8841b88c73406f2615ba796f121cebacdc565cbb7e3197913e6bbfe6fca65e94419a4dcf31a3c9b8a069311990cd118d3ca3bf0b6e5a91e3375e62926a57ea3c84d443259e63149902231c0c18e126745ba247dd23de4299e0b1fd499d5d2bc9457a7bccf1cdb71ae0cbe294a25ba4f17fcccbdfd33f)
(br 126
(pk 8 32 0x72b3e59cfe3274a4c58fffafb01aceb884fc6b9e53c880e96459535db735f23bc5cb26f0b3fe4c9e1ddf962db7547f03555b14c1c788bcfe226fae5341526c5490152d31ca15d3bcff46b110c6be4b31ef771c22f01acf98470bc590a932ce46f06f780f4c4a9e52925b7eb8956ef0babc219fbed0c81b7dfee27fd336d1eb9fd54dbf32ebc7cf348aabe4eb02c1e036d8bbdcb678c474dce81d262377aacfe0637bfc071fd54ec0cfee4998eb9e94d5c43f165348916734ecf3dbba6d979ee03e5997c2a591c0c2e23526142c51ce78bdc63d7c6dd33cf885ccb59df6b08decb82c22a22433589)
(br 114
(pk 9 24 0xb1fb69606f3a4c8d8d21f2c851ca9a78eb2d99e06e432d907ce5a88b9309cc14523e41b22d8fa77d4445e19b21f5392f1e38e592f9f897f30aab8cc3d6fbb8e4b6e901a08a8249ef31716f9fc461b2cf6bf35dd23996e6854b652943252dbc8e527dac21369fd6531c5ed4fb429ae1b80a72b66feee1910a9f78c2b6c62da518ca562064755aebd3b4455c60aa91735dbc9668de67b5e26780ce959197da9a25d11473dddc72d097c9662cd296a39f7b8d51181d837111d9051c7f7c7958b70fc7aca68a9ef0377704a69926a9cc699969081a59d84d4b67e3ac2e4f17bcc1e18e9813e62cd2d3c4bb09cd98c606aadf5910806a337837d96ffedfb69ff241fa65318edc865e66d0ecdf037bd9b4139e3ce992e66d6799b526496ab0fa9cff35e31d6be12ef7bc7778ab64be1f0c568dfc4a4aa96c72dc79830a03cf179df444f5780a0ff467ba9de0ac20346059ab1150f9fcc3242ab61e92a5294493ac565baa10d296edcc27f8357b9db)
(br 120
(pk 7 25 0x3fce5bf1f85d3352eab49a4cd3fa895e06cf33edca4e25a4a7f1dd6635fa33e0d38dedfb5e3c08a11266b88f99e632f9ff24fe1f1bcbcb74316f09e352d64b68d036fa69fd69ffbf2bcff31837616fc4a85c991de724117dbb5)
(br 118
(pk 4 9 0x9699495eb2535af390c4fba7f)
(br 174
(pk 8 30 0x3b80c6f3b877baab49cf01d3974b57c5642b10ea349517b74c13a0f58c8abc3ba9fc718cafb71fd63a19670ad55d24591cc833eb857569621250a128be0c08d3b0949ff6d4bbed7770501993a7ce3ce5ac259c14c68966dc473d6c523e03d229e0a54f748e067713dfb6e27a1bc60783b7bcb60a8b1915e594d97126a15829254bce3389eb6dfbdc5fcf19e778898cd4654f347fa153a2dbf252bc3e6acb15a46cc2d5b6b948b5fea74a7f19c759fff6a25e716f2c2b67d2d662dfb894c6b31585fcf8f2321291d67f061901ffefcc29e2964b9ea71545bc65b6fc56c27f65ed9a87c3f4912afb09fcd7f97bb7e290629633dd6e6c1)
(pk 8 30 0xb60618c7c5606b2c2cf1fe9e4bbcc7590dc4ae3319694857846fb20696e46d306a703c83e307ceb21cddb353ccc66467b7c0e07bc6b70ca57eb8bde9b9d3bc079cc32770e63e089ac588fce1dd66cc209592aabdc327759497e9e31f5387795b6c1104c5ace990cd57c230fa78cabc5f2bc529e06a71d67f21dd05f1fba37ff99d52cabf037b378e5d0a8881efb516467798c3adfe641115c785df390daee2aaf3cf1594ba7f773fc64247312e3e95e07a6649645f5be04f334a977b8ee77957ef1cff4f71044cf7bcda627aa8f8a7f5e7599fd1e6bef))))))))))))))
(br 212
(br 52
(br 114
(br 96
(pk 8 30 0x28ea950d1eb32bc629312e2f3cf8e14b927ce3945ec8f875313d1c7b4ff479fe8698f30e2b13e7f3d9d205432e84ebf128f55c4a47df096c6c8a565bde62504a98975faacae8d7143e78e52584333cb3d96df71799259bd556526a6f1bbcb3049e47cc69a3c79af304acd221e9e5dcf1ce348fe5e3cebe7f2cded2484bb6412749377d1a3facd247c9a5e2916dd51a7f13c85ec5e1fc90e9253425c9ca424acfff71caa532f6b8fcdefd4d8de1b99f845f52730ad24fe1f42b185fab4ccb67f4d8bc5f928d23944182814ea93fe2563129e8c7be2db8bd816c8810ed0c3fb97f9bd9edf5904c39dc721f0337a4d2432dca35bc3ffed7713fc17cc57929380d1c5d59a5035233c192b185665cdcdb7)
(br 104
(pk 7 20 0x17720fb3d642e34a58b8b7b1a45f742bcefbb94e7a28c963674960bb8a1d6f878a5accc74f30d352d6492debd0f74e42e7a2a9d9e57192c136d9c06f9e930ecef2eb1a5e352e7b4ae2f6785c86096a531dcf68258d2a730b52185)
(br 98
(pk 7 21 0x7c57fccb06c69dacaeb8116c5e7f272bca7298f84b84ba74624f72ba06beb118f88739ee21d9af9f07d481f52cf0557d3184b996f90b8ac8c60ff47a52d54f286b3ced592ad3857ed613edcf8e39e8e3e5954ac4e579f8c63f712f9081a389e27d9018f8ce0fabc1f522fd3926ef019ce78544e06642dff63716f)
(br 88
(pk 8 24 0x1092ad949fe9a7aba0956cde792aa9595c47593a76fd187ada68a9bd4b59055d09e6fa7ed4b7b10fd8c790349fa7673799ae4f0b8d37d0765d3989e7a7e1eba4371284e84a46ba12d3a535656256e22db1a2298635cceb2540764ede1e92acc884fe69dc3472675d16c7a9e9dac71ccde943e92d75581bfdc44ae29ac67913fcc4bbe09cce866c79612ea927abc3d3f49ea52639a4a887cbe76b7c0dc44e79212bcc68e613195e47f9)
(pk 8 25 0x37cae72964b7138e1ba105e6a7606e71f08a48563be4c6b15d711a93986769a5c677710bce3482125dc752ec69711acd256bf2195eb8c25d74149bc7ce3bbe1b203097aa1fbfcc62ee261166bceae30b3f770ba1e7eeb93464d40cf27264b1c79b05fe42e39de796e72bafa2ac58a5bf7704bd579c25c42e40a1572873c89b41df776a29394318c847e1703d9e474ecb8ce50fdcad4b3aebcbe0dca53b46ac708618fc7593a0ab762d50b91ceeea41bdb677c984a4424f36b612ec57152e21e7a695dafc777493d9794654c1524b4beae324b3ce415495d3b2ce3ade716571df21b8a6e3ba47f9283b469683715194986557e12c4bb3d0c4a520c536c3d919e7f34c6921b5f8e897888652b2a6e2570515d75c45772d525f212dd271a89fce599a3aedc9b71b13d)))))
(br 126
(pk 9 26 0xa30b90535dfe88c891f2e5782f36398ab973265c1e48bb4cbb529fe439f1c04f8e7a17c3d1d529b188e3ae96507ae6fd510f12affac56452cced503d748e946bae91b8e5598e876f3b8cffb4c9619eee25076d723948a484195c57eee67cf4aa1723e799ea63d25ccfe36e3fdc72dd29bd1aab0303c8613cd91c62cb43a63a9ebf01acbfcb6b17281dbec23115713789cb354c29537970955c21734e24cf2fa4c4f06fd2af166d394489d363ac5e1702a96a278bf840fe4ac3f37e75add124f6bb8ac91a689e869b238150884187591874ef3793c1535fa534aa4f9269d712caf019497de33f93cae8778eb3e67d8eb2bc0d23a6c2e0f07de65e1d4acb74310a6c2b0a4c732472ef1182cd712ad93e4e64dabc9a0f1197e7edbdc2c8fff8fc26d489d12afa85640f498adbf3faa84ffe6f06034710bfcf5c454ce83156fbf5443e5b0ba963f7bbec1cf5d3d84fbcb94eef1c93a7b6a8ac7ab213bfc7e6ba942292f32ea39e13d4ce62f3967a35f37d564e871a4ac96c3e06ff0183bf47ae2af8f)
(br 120
(pk 8 28 0x1fe5b2932db17cc6cfcd16e45fa48ebadc91e231cd9fede4df92b0bc650cdb4d4d83caf298c830f6c8e56575ef1be5ae3d7ee787a2f21559fdae679bdaedf95e2f217221271cbbc9b5b2bb8c79c43aff03a45b6f91f837516f8e52ac9473c28632fb7e61a4d54124b9e889fcef59711fd0d98ae0c58cada9fe723fab8c94a68ee0a3e2aa103dfa1c9582f36c6d70facbe47e2a6f6ff2c6303559fc84be1f2506e895504a6b7eb34e16a48aac894376f8280f427f712b2ae349f712436db5cd7f95987cd55657e1)
(br 156
(pk 8 27 0xcf4a7f395d19219669d77cc45365636735fce679791c3f7cb94ed138cef36bbdd7475bce4fb74d857b95e7ba329c9439ff6e27c4b0adc9113672224e06bcccf5bac90cbc4a759622fba178fc3f435d52397f0bd1f6c222642e0cdfe5a4a9bcf1f9591f1415d7cac464b9f5d7cbdce42e0a3f6a5d17bfdbef18eb7daf39fc14647e7329c489d18a17b1d33aad4499e0cae1c61d36c8e7e03435b8642912c771fb91691bf95e0bd8f7d6406520adf17dfeeb8827af8cb6dc58c86855d448be06ffff1e0bce61795a68398bd26f3035f612bd64124a74a69ca79659e4f4d3921e6d5b8aa5eba4a9be7112d3e242b5b3fe6c5b6be5be46cf221112b3a73c2b9a634faf0adc9b675925aea972dcc83378c12cdabb8a3670c978e68948f77)
(br 96
(br 174
(pk 8 22 0xc8f1ec22a03210f8c549bc273acff0ec6f07bc65b2c48f539e610513a226f65a50deff250731c6b855bbc63adbe5f01b796d5095fe77478973cb7476f8a48536df832da647add5e1540f4a526f3bcd1fa433badcde7b1697ccf6fc27f1c798e562daf194c7b0aa9d26196c9534571223d4bfdca42df2530cb48fa5a690cbc25534f1d73d256e49034eb052224e4d891081c78847cf7212f0eb5799e9d2d57)
(pk 9 34 0x3980fafd317d5efd3f8af3fff83bafbf536ab3f9281b1a781fa7c5dde72b93cb57de37eb88af8f49a8acb7c8dfe6f3f8296c0ee85f5c6179d604f0dd7c0e9e3481bbfedc0bd8caf13c19287747af9680bfe4a5adf8d13ec89f8699e73ac0fb26872afc1524c606e536ef32da64af5f8d331c532f0f92e2dc87398eb5966d2bbc609a66f253f89717bf6258030a634f2ba97717712ebaf6348eb7496201b8ef195c8e069fd3c7583c7f8511dbacaee79de0bcc6f32d7af38e7b0863cc65f798be5e9e2de3ecc063a47e12ce7d33c6e929777f8e13c92ff6f91dd053187cee03edcff344687b2f5d24a98f0ed37eb0acadc9463df439de9a7f89146e91acd0c2dffcaa0d65e33fd19096d355a24ef29dd4901a90b7ff21492da64b80906ae27a2531dfa7f1d625cc6473bd7c9a5e432b))
(pk 6 21 0x425bc798c0ef1cb6076e71d22035b615dcf2d01abc3e2da511e63898e4b90e681b9b382fddcbb964d8908fbb31c71d25adb395d9e3adddd3c98e334e252f35))))))
(br 97
(br 156
(pk 7 27 0x191d18fecfe554f65d8454e524d47f5ae2318194cd2d8c8facf0382b33da59df6631790df710eda2574553b36e68878bf5972d79ff8ff07be715782baa2d2df0a762d9ff34aacd8a06e219ce942ba4df3887ec4256596a8598c4ff7108a97a5)
(br 174
(pk 8 26 0x1656355bdc3edfa4aa96c63cf6f8ff1f00ffc0f3feea48bdfdbf20b53fcc8c35b0f20d4d4b6f8c56db28fd315203fb420a45c8ea591b1bde68ff354263197db2e9da6e119ec6b447292a4eca5bc01feb7eba2bfe5b1961658bca49eaf194d10e59aa63ad984cb9b3b10e2581eb70332dbc7f4732fed4ca55407bfc16cb29b301acfbba240b6d959572e2f02c57742bbf00e0ccf477bbf5756667acdfa0f5544c5a5)
(pk 8 26 0x67834729539de6afb18bcc551a321667e12d3780bfeb34a10c2be8a71cef0adaf123cbc420f05517bcae4a7b3fbed0e07830f8bc536ea621a78ab09dfb603d4cfd4a522ac2328fba0fa1f0b0e82bde7be89d2a7191d2cf178171e8b44ffb09cc4a2f47e5c7f825299f5b7d9decb91a4aadc42e7f6b91e69ee177da449555c596b379cdb2b1783f1e6a7f919de634cd112c1418950edcb32f01c7944ac23069e1601add558a160781668bd1e2d4f7b452c5d9e078bde73f918a99298bc867302ee20f59934ac5e7f2ce9c171f47e5d8c11a15386da943f6211d468623edfaabdd5f48bff062afc44ed1062a716f7bd84a264d535e41729256788c71d5ee8f2d4e91e53d6603d3b2e32af)))
(br 217
(br 156
(pk 8 32 0x67918c95d3b7baf9c9ec334682823d37baf85d3b2b8eefd46b02875b9aaea4c61bf8b471aa8b418ff6526fbe856c89d2fbceaa99a4a376fcfe848d16a75260778e5759029dd74ce9c9fdd4af2cbc45bbfb7ec22a929a7bf8969c95e535f08e9c99656317c8fec743f93a09530ebdc33425f24f3c0e2fad16871cd4933c8cb5351364d77935d3c5ff36fd84af0adb6cf2789f1ef779d8cfccb8c6b335445e4f01dbb149a061689156dda8d4c67f7231c34af26f133d357d744f3547fe1c96fce0ddbf0343b15451a27d9b8817542af2552acd715d2d62819fcaa9ac5438fef2a56605f9cc61dd3cac7f5997a5)
(br 126
(pk 8 29 0x9a0acf232f830e31781cf6871497e999d0cc096092b8bffa2fa967b080d0b894c2d594c12af1ed84de32e74ae7546829fe89441883a6ef17c09461f0cc47a60a1d9214d343b0b95354f9701a34af4a26affbc711171a97dea749b150d26d92bc0d440f18adc821d81782aae2071f15e328cbe7b29b6e815e6599a064f2104b13c1cd7a73edf7439ef76988da657b2e7b057172b9d7be3ccf41278bde68d7eb890b2c9a47aef90b9af4e8f5d0bff21cd05190fa89fd4edf9dab77b85c1b8df545e30adc58b712558f17cac3a57cfe0a8f5b85c8e4796fd30a15d269da8b7e919fd4ed4458aeaa917c77a9279ed4e4c7bab717c7c1698be4aaf35cea2152417f17e767dd56596cd47f11a92b6fc1b9)
(br 114
(pk 9 25 0x467be8a681c071a873d9b76eb37773bc71232927bcdebd7418513a5f7137d90ccbab72ba6a9746b0f31119fc8f24b446253e87cde3109b59e3da1cbd4e556aeee0882ef78bcf664b2ddff0d429cca412d0e3ebcedb17a358a35cf0291dd11ad956be9324c0c578781411f79dc2f0ef0456ba52a76167a4cd08f759e2f43faf98e5b93d755e4d2f929fcae1d88657798879eb716e443e52cbccf32419ae2ba38ebb54b357808fbd372cc25203cf3eee8bdc49471ea83ec65d5bcd26d38574bed848062a834f291d6fa295e5f63495d759ef78bcee17faf11876a73bc571e1f919b60ca49e2f7caa9563cdb67dba480c8f74db0eb7db8d34eb31e70647179fc552406a45c51c241f3ad8af2d88548ab098c9e1bcfd2a9d0c9a15aaada22f78eb15f2d745e4359be5ab9)
(br 120
(pk 8 29 0x1066ac90a4d8a0ed66471fe943de15f49f8e15d1444436e6fd48a5fd56e20636cac2eb7033db8a4a890b18db9b4e4d0adcc4b35c64a42205e683caf4385b4116ca85d24a7d701d980d4b93fd571a8882239df83b49b141ddbf49034fcff592dd74983b4685cb73555c73c2b3df9ed41fcd6d8f85477e790b8a1ccf6a5e244bdaea74990acb095c14cf896cb159c78f)
(pk 9 36 0x8dfe077c8fcffb79a7489e3e0dcb2e2142b172cc91bc1fb600e9cd714987c3b15fbb88217de49aa058732fdc47dc611fc70cd258b1c94ad75e030ddbf55634b8b2def03c92cde8988912c0dd3d373ccf57814eda4b7eaaf7a734156c05064dff497ca9d112bc3e759a8c642642de698e987ca614d5dc633e70280bb69e2b35b3263bf544af2f95cb4b659a343123b6054f6bbed24b1979ce62510a394be54524fe46a7ba678150d31ddddc494fe89639a22779a87c1120dbaec586ffec576cc66f7129ffd667787746cf2c9b60caf71b713c3b019495e5a8895dc4bf8796def33c222b8f0c323df2be8d55710aade690ae90548c9b7669929a9fcbc0305b5b046f07162d9549297bc1112850cbb40ee25e780d3c5a2e01ffefc0319cf153fa63bec9fae01a1837f3905a87c59a196e22894d16d372c5be7d509f44b2b9aaabce4641c252565d799e6fc1c155052db2c5688c787f15828b35296fcbcf38c9e8fba117856daedf91adecb2311a924b598a6258bf4c5b5787c7daf92835d78c286cb1d69c55dc6df83d6e2961ba47d51179ffa7f1131e65ffa11bcbcdf8bd4de391354dfadadc0c8e9e17d49095edb9)))))
(br 67
(br 126
(pk 9 24 0x134ea0635fff89c80d2b3e03aafd290e75cd5c526c29d96c0f3a4ae89550e993162b5f1c5af167f178fde66b916de0c93170c549b7549d98453ac5e03cf53a1ce3a2238e566a53babef4532e0b1787e5615d571658a45cf4778ef3f995ba63bf55629493bcfe326dcd411de0d31cdf2567dbb97124895fcf4ab0dc705cb502dfe9349238cbed350bb7ecb8bc5b4fc8417047c3b33c0c2bdb4580e9857bec237d92bcc2b604850560edcab9302c57e78ab090ff99ed482322f7fbf80c0bff2fb3cf5f28d4d965727eb87506a4af152fbcd845e596f2cd51bd28dec3ca3780d0c98ff6f9a1377fb60b1903cc3547a6a350679c4b5c57032b01a13f3ffe4d703e255094fcadf2fd715b0c918672cdeb2b72ddab88db7252326748e6acfa1af7a4850eb1f0e73d547f32a7fe2bc629287f38bc3cb292f33f82a6819ffbf712799685f6d732d045d847aaa2ff7)
(br 114
(pk 8 29 0x15a697c0ad4822b873bc733f3924d523934fdcf1fcae85beb291c94b61987c5e41f333dbdc49137d50ec36d8ce4de777f825847f31ad499856c42f306353d0ab5ff4cb57b891d181cd8d18adb62f1e95e47f90b4befb5947e1d85e8ee22e65b08ac16b8ce1ea191934e64730d950d12cecfcc3266bbb40cb2d537bcc9b9e2f1fd3dc4f36b8b857f22d0fa4a89fc84e4d715a92f818c754aa5e578af6f710bc5df3b67e8750a92778bd0cdb724fb3c3ca58860d55369c394316d8d8a5781a934d1780da9bd55c5f2470b87fb7512f9deab4387d48879e6baea68e6f93221d382bd783e7)
(br 134
(pk 8 22 0x1ced91282434e31cc3b7e749bc725e0306548190ec6567206e5e0ac374720b78b457111bdd34c2e3439cfdaaad76337bed1785d3b2da259aaca473a48764b29985cd98a4dbc27b23add660a4337acf982f15aaa234ceb1aeaa47b6f3378bc75828cacdfc1f3935c56f7852b8eb1959f7711bfcfe259a578ff6574b3065a438eb6a318d4bca3658881a2f928e8947f2b01f9c49653de0ad91cf461593fbdfb63ac14de73)
(pk 9 31 0x30a520d900cbe0e32b25525b919ed8c73702b2a96df9ff650d3f1675cfa232db50fd1c1fcad7c5c290b4e2ceaa6db191d4e0f18fe46dbfa9c0cc6312984b8812deaaf95be966ebd1103c8e5b23f321cba98cea5a44ed67c55e6799ebf452c6c2036fde65f209eeb8226b867cbcd3cdbcff0fb7d348ba7798b84dcbeba2e221054a6a259582257bcd84c68c396dce949e1eb2469a091590b083df239491d6873f81a2c5b526303de7547332216ba76571d68968898d22e24a8937be47eaa07b6fce31adcb674559035ae470bfbacc3ac86cb94e43af83b5b8c42e31bf2ec228d9df6bdde7598ee7b71777bd85f457d91e9b9086a26f07b629d0c15979330f379ec95cac206918ab7ef79a44bf32dc5b83497261f4cef24b0c3e9a6fa4642fd4cc86eef16659f29bff2e45d538fda23fb00edeccd4db599d62aeddd783c10dbf72f73b47e079abcc75c17c9066aaade78cf392da494ed9fd448b463ad4ba25960a39a98f466e9c4a4be1d394e5ff4221ba53f329d932e3dcf19ef7664d2971557f2f))))
(br 232
(br 156
(pk 8 24 0x4d1dc4e85530e9e59e72ba4dc22ddf4f99a365a68a5cb091e2b9735daaa8f7267dfb9660c2b23b2e607f43bef94d0e3a397f11eeaf8a79f64af15419cb7e7f1665b55057bfece5487189db23f8eb7d088cffc44f23c648cd4e55508fe542b34416bee65c0ff47f5a13dad92bc9bc5e641278adef629342935cb0b88cb181442e5ed77fc0a930e66a933ccf72be17d081d128949902cf30ef31aa78e4d6e91e9af3a38235f8215c7d332c5646754906eb3045549e32f3a3d8cfc72b51ab95310e6b2e47149798c2f4f0bf3c52433fc120efc6283f9cdf8bd5597ee530bf3caa9e0b65d9a5)
(br 120
(pk 9 31 0x1554e55c253fc85c5e55630bf896c43160be687d9e4d828b350ec0166399d792db8acc6817de5f3fcc65f5918a4d30f95f963c94a9d547e3cc585ec67a281e05dc8bcac7fc6a1678db38144b04be579dc3185dc43284df948c5e44b84576b1aa76784531c2a1c75eb21f35371b896c4fb15ce8e677822078c8e4c431c1d90fef18d5cbe57b3fb8de3888a4b7af52e7b1dd64b6e29333c22c52355c7265990c9d6c2067b07ef454a67d90ca118f7cff8da64d6a191f438949a56e201ebff82244b1d1f8519f4c3b1c668c90b3cbc3da37fdbe527f3fe1c57538766a1f13419f7554e4df7e48d1772f34da31b5ce256226ab7e95642f424df91f334d70a9c91416ff3c21f1c3219067f65b9618b36ca6ef0ec3982aaf96b85d16579ed5ca65f30cd293fa9c1d95c37bfec74d19716945e1d75474517c8935df512292b0f9ab915d5ef387964f60a8762a341d8ad4c3f6632dc8ff912f8f)
(br 96
(pk 9 26 0x7bd379ee935180677210a238c7d797789773ca68d3d97a9c0a8b219d45e998c54e92a3ef11a26c8159e7bdd53acd163e9d5e73fa8a35288c3e8512a9dd26c6d594cc606ae0346bd781e5f7ea256516a76f9fc75aadc5dc65714dd873fc8c3b14d19fe061462baf1050cbf9e1485ee300c2ab8be0f02c8ef39240cad4ef753ba0add2f2e82e1c2479f3c5eaf19e46776bf6f95eb2634153bd7bde0b1e5e436fc85c5247d2ab5951189fc0c9ef779d1a8f20a32bbd7a25160edde3dec209290a7797c461d8a49e1b99fc4a7b23117e48bc57ba5357bc86581de13f7e9096a99491ccbba44d36a34dfa79966ff7458bd66945d23218f29c2d040f1591f4caa79cf11a181633d17d82252b10de669165e17a7af9855e679aef22e9faaa2516a534af0ac0d4adf99ede078853c1b9)
(pk 9 33 0x19822f721f350ae6a249ab60a179bdbeff0e8643f260bcd2609057eacd3771822410ec8617c4555ee01e39a6f5e08ac9abc717c5e785e1b94e251bef32c57e70862f722b05b30bce60c9cc12d3f8291aaa7905162f5512599eee14b4f78f4d54af2da222b7159044aecf058f0b8ee8c523050fcc7350495c641d98d31e170ee5e04e78122fbcc16e82232572b0be734d076578196d3c0dd31dddd4e67cd720767366798220943bce571795ecf4780e92aa7f8bb9f785975e0f81d96cc9cc9e43679c9aa6829977439978e4d4ac4d727b592103c628762a4cb63e90e642b2c28d0f83b27d332d5e3a42d9e0764fcc73cd9fc45f23cef0c64b91cbf8627f1c81cfef3b6ff96c77d949b89ab14b267b50fa985438155c2f2dcd15c3b38c6fbc0ed965b1cc726554a6572b29f98326877ab877ddcf782a4d4c72a69a5bf74881e89158183b13e5743857747f058d230979))))
(br 247
(br 156
(pk 8 29 0xb5eeaabe931dcd44e969f774f6cb9cc916d11812357d2933a3bbdefd03baadd1a0a02e5ec88471874606ca7f249ec14e5748e070e30e9690ef95e31f135cc6b31593d75bf550610fbd3544634624b1ad33ecb14f644db8842c2ceb85a2454b6aad40b57b89241db8a6b15267b0481d7c57f9aeff82fdb1695b3c8d823fdecb5976667b57138db954ed213caebf856160a942b52eb79afb4481a52f22472bf6c92caea6ba616fc3716f3d55f681447bb1e5d24cd7b91cd50d2faaa718c304af3551592d8a50e591e7f2daeb7e670ad65fe4ff30ac527f8264cff389e27eb8aecc8f194dcb90597478191de6f20aa516a9175aeb967030194958846630a129157f17c1a6ba78a6a8fe8e41f30b3f)
(br 126
(pk 8 23 0x4e794ba6b2140b1b9fc3e8fbc77d94cc4053d8facb3fa57baca4dc668844ae20ee8bc6f4702c4bef076d47f4d779ee6f0491d194d764904b20fcc611f191ec1b89a93c95742efd5788d483e496f82e65ae5b3bcca698af45640d56f73f82432a68c57230b019191c1698e7f52e577bc12e27b252b13e3cd415d37cbd7a682c64aea2477773f9a91dd5f0a9443fa72da090cfb92c253cd2791cd57c6796cede0ccf61df94efe224a5cec8f16062a917d955879f9556ccb610b0aaabf867df912dfa788644e5fba522d4c46a535aa5653fe8bc9a06a75519f5c0767f5f4961e3257a351ecf2ab5234d035253539d4ff7f12db40ca45edf87d0b9)
(br 120
(pk 7 20 0x1ae171fcd512cd2ac92583b5b909ee6b5c5b8b59aaca42ea2b705d0818ff9b65c4d4ac722da989610e6d38427e8b26d55983c5a0303c71cfdf2d7155501f6603527fabc3ad057dcb89a82ad7833435e44b704117135447e8a3502b5e0c4bcf09ac632534ce4e284bc5a398227f2f8aacb894c7d85962b8f)
(br 114
(pk 9 25 0xaaa82e2523db5f27565378fe921eee99f6e290ac3f6cd5ef7773f13c0ecc4a9279ead87a355566b2a97513bcc41cc28176cbaae2f3da88eb38f773bfd79740fccdf199241f230ac0774a527564a55852de4937de77046562f3b82adf16638eefe2f957eac90cea0fb520585967bcc96f8ab296f4e4a2b7af36ee83acc77bc9e82d42ff8b346af0ca09490a974681adc95be5a570ec15a6f7710f3c82be777b3278bdef02992bcb31f05eeb8976a8172ccf234d2374f0a853ff080d4a491cf39195cd7e3e82be5d578ffb7a7db0911871ba7b3be78bccfb2576f9687debc5f165bc18eb2bcb53d4e0ecef8f13c4faa5b81a95948e63096dcaa48948eb67fb5c3e464f09b531c5ef98221553f92bf456632196c6de1493f98c92a49eaab7117dcf36d6cfcdbf916eb67d709b6da6b9f68eb3f0cd59a1197196de72bada9ad4aa2948aaed9b65b820fe0cdeee08ebe7f5bed96dfa6a2df3d287606e01a6edf9d3b7db4e6dd9b9)
(pk 9 28 0x278f85e7f876645619bccc627a963ad965b98e67853fd449fef0bc7bd7ca4b5240c94ae0ecad4f341f4fbc956531d6ed7e1f23050909efd06b2570aca4a6c639a9cfeee37bb3c6ce18ffede6937889a534d286292c5f61458ee1d5990a35faff595b9d64d5597c8d0ccf058f23c529e037a67713fd7b9d5bebbb91d9e048adefe733d1dd298acef1f4bb8c92cea7f4790d27de5323ffc758bf246f637bc06156647458f8a7fe2a5f16aebdbde5d53cf59219fcbf6c2ea78bf6c61479ecb1dc64d55e3f97c4c7038b2d80cb632920f44b01dc167f7e6103fdf9e1fecd3c2d83ca8b6071122ea967ae892094c0f3cb60a88c791eb34443e6a8921f9cffcb16cac16e09295cd23c64b64fba094b8d360aeaaaccbd1e065a3d2a4eb6fdae20af9fe87a356e0b31c3319c37c1154a25ab23ec962953e596c3f67adea94eaf23ff48f01ffa11bdd22503558b33cb61f4d8884365b79352b7ed77ea2c578ce4442fe4d2f37ec252552f0ccaf5bb5c0c8e9e0fd49095edb9)))))
(br 156
(pk 8 19 0x73f2c6cb7bae9e70631bf518bf849afe2d3f8e30c6be066bbeb2578929d42df8578aa8db0a42e202ed9a8c77bc7cc165c38e689ae2a635f2dce6278bd19ae9ae20616bbfe617e91cfe4371054d7b93609e5965985a50af6ec221a7aa89fe631f9d1221e581a48f5374820acbbc8ae0b496393facb3cbef744bce394f24b5d3ccd13cf2b7f91072e43324147be5be9a46b32b3f)
(br 120
(pk 8 22 0x4245b8e5b4d826fc5d25c443d70fe25e7a2443964d2b248e4c6b40caf559ec1da34fea42b44d51675cf67787cd4e3a4dc5542e5e4d032d98c57f21ce7d9864fe52d7fd1ca6856b6dbc20fe083b57d20a559822b75537d38a65f17b881f9f1e1d41bfc8525267f268770be40ef8935495e6f9ca4be5454ebe210326efcde52aa2f0b96cf92b45814e523470f01418811f158eb8f79)
(br 126
(pk 7 21 0x293f8af72117843a4ee9c9d2253dc996af7e87fee52940657bf5188b4a3f4203f91bf88936f539d1412ca4b63791d0f968dcd71d076a8df85c4cf6a551f80d9da5289dec08d64afd14d3f9875dbf21b2c8d26177e9857c59d08187f720aba6a469a32174f07eaff31c72ab9751470fca49ae92cb489a9971e0b37d38e3a6f1ff)
(pk 9 26 0xac448336e0c883767bed65ff97c0a06b60fd9a224964395d3037eee8b02aacfe2b2343352454c8d16cb051d62bba48a69783e4ab0d324f3d4fb6753f9a9dc46cb3bc1d9a8ee1f17abca24a640a4f3daee304492ca6568b445be7f598828ba65e75219afbc7f96cff166a5779d662df3c136fc9e381de7d1599ef3af33e9cb70598e57350fc10570668b754831259a794f749a552a5e24d383f06a583df4533d7c0712cf68887f83f3d0c9a545642fd33d6d74cfaa254f3f8bf6c9a75492692a90fadc1da226a896575dcb721076e68ca882a2512d16cb0eb06a7445fadf235d399743fe9c26fb4e92caf23b92dbec8ee8a98c0f0e7fedc474fdb1cb6c5a3f040f892d5ee43b0176fe8a14fb7762205f79b6725e2b8f13d4b0bceaa5b1ccb43eba8dd56143b8e6d5ebc468e23991776c9f9e128582209f48f343b978473b9588d5e2dc5693559dc3b2e9776c6ce4307646dba895ea703b82321f26e596f66f780d226ddb85091feaf233dae271c8e1dd8ccb5f0eeae65d9be8a5d2f289583b3bd4f1e06744079e2fab9a96d1f1bee806de8c07f221d38a482bf343f4d2d8aa501c862b35234d2db087667d9b90b))))))))))
(br 114
(br 140
(pk 7 27 0x19e0dd31d9b4f606b3571837e61cde48ffb41b618f354ffeee9a1ce2274809cf26af992660d0d0dbcd643e42753b3bc91e9866ad76f19fe07dbacc3279432230e43bbc43ff8501263a3f08a1e687667da7da36a5bc9d29a08a2ccde86b29298619925b3c541bbc6aaa69a7481ee405d67d9de321a6eee57558f3be7b438cf01cdb38f2156ebb44b219cb5)
(br 104
(pk 8 25 0x79ac92a1c43ba1f2ef8b3c06d367c151ec21bbe4a42e423f30eb986474d937fa76b940692b3622709715f767fa5597143db2cbf5ca2f6bb0b3fddce59afb4b762e58e5a81fff256f9de43d35766f2d10fb237e14967ac46783f32393549e67b2ae69de0a1f632ea48eecf4d3bd4d7c049b36dbcdbecec2619a272ea6ac75cfd92b2b28de633a45e432ea1e26b90cde9b58b510e5861e12cbfa4a21cd9c56edee5004bcdb0edf69b6e91f3772c71dc556431a3790d936d11cf0f4a55db2cbedf6791d6562068be3e967e808abecf5965f981d7fa1b3e2f1d9ffc05cab2f3171b)
(br 98
(pk 8 25 0x2d92581a55565a3526313daac06c6255b0f6481c52f225408c64a5f008f8310684a6657407641f0daed840dff71cff2798d759e1b6f33c56572195e37b1b090a1a3798c33444f21746aecaf55b3e4aa42ba58c6476114de2b7fa4ca80cbc55b090f035261d03ff1caf8811f68db790fcf33de4064a9e19d0894c229f9de0aab0f976815237ab8f41ea5b1aa7fb0adf2984940d5f415fe6f17b3d744743c4424daa855561d524dff90ef25b4a16cbf54b58d263194c918c0caa94b4577c2a8e7f9e5b6de78eaa6f1537d2072b969e5245fc45a25baff26f891eecba4f188fcae327b7e9e456b73bcb692e2df36eedfeaf27)
(br 96
(pk 7 21 0x33cde5b238cf9a547957876ecb43e2f3c9029a6f52032d3a9bdf2646326e79f8b708b41f57dd18d3c631fef9767a2bc3e9ae43f33f95be63427ed9087f29d23f003549c61cf632384e5e3967b78df3b710c7866c74fea52ec4350b8bcc2f5793ac8df8443e738fca683ebb5bb7c14365dc38b5ae9e7192c617837346f2b3c93c7aba72f9cfff)
(br 84
(pk 8 23 0xbff276a1a3284d46ac6bb3ce49e6bb1e952ed68aa8537be5da380d49fe635f0f734a7ed1498ff4632fa79381a427ff6fcec438326d0e13a126b510e7ffbf4d74f2397c632f87dbe54b4e364425f52f31709ce335bc9b716167bf5878ab38e0781c9dffcdb0f158ce541b9c51d65113c9da947142924f0359f2aa921b0ac48e9dbf47f8bb19bd0f129bccf177558c844e59caccf5d5f5891dfa9dbe4ede50de63c20631a101a90e643d56eee66d6f5f15d640cfa152913dbd654a35430546cf23d21bbb9bd34b5643e0a3a31fc8f22a4e31965cf1ea965261e2eb2bb0e2d05c3ac62759920e62ef39be99e526f4702fcad7fd3f)
(pk 8 25 0x59a4ab1867d71e53d841dbcdbe0cbcb8a126ad936ed14909e89e631cc631b17f7d84841bd51bcbe63e559174a84fe62fa7909ff6510a92dc18b6c6473f09cc6b123fc8635b2d7f8373a45e0a1cbbbaca9b5b425d9905d5e7e94a502f12ec86e843ddde477737d5dc5ab5caf5d4de1163ddec8e39aaec7713ec56d5f8de7b17daac81ca4b5e7588818d164c9756872edcb892e2d9cab8375dcf1af87e42a22eef1c748e938fedcf21aa59daee2b123bf5369dbe4d71718c549c62fda8655bb11b7414f2170e81a49095d76a4ba88a9f9c6c15d6cfc1b875254b2ce2a2f8ba6d3b6b8845b792730b3c2e59dae921b7492789cb62f93d2b))))))
(br 126
(br 98
(pk 8 28 0x25f1d3c4b8d8ffbaf1a377e470b698f8bd36128de14981fff578b549ee13eeb7a4ca45eab5629caf5aae72b0ace780ccea965a1b4692778ac3aacf6cf90f13bed9723a4a4d75e3159de461f61290a2794add9723a4b3eb2cb23033d0b80ca50dd729d84ab1f2ef8c27294f7da06b29307f7c2baa0fc97af1287d0eae6fa9dde59293d3c6875d46252f08e9bc63dcf5f007f7aeb29344b7ec2ff0377fd391cb3627fcd9852a10575d24b5beb75967a4c2e3f7f92fe84aa42eb6031390f1)
(pk 9 30 0x88e5e5d0e461b539aadc15fa4aff537b96de381f2f32f09d60eb217fe5cd93c7debe781f7daf193cef76766d65e995e24f76ba1864b60a43769c71f99e448bb2e4735492d3eca419690d973bf5c5b2417ba88adf3f4aaf80eca533f5917ffd6208e986d0e77aeb2c4ebe2f296f0a8fcc9245ecf7f91d972d37ac5bf26138fd5e0761b4a0373f2bd4b2f94c9d2689c253056b93c659efb597469ab09bd24b5be57cd85f466acf6fa356e0a06317fac92ad86227e233c4b8de25f7d7d646414811bd184b9e3a4684b33edc069e61ab7f80f5c58e9548b4de27e354e23f7f89c9ff25625678adfacb91c8c06832480dd509ce82a99189c2eb46783f38c06d7e233f9dcda67faf38f8c9aef108f875a6f999e4703d3c420612f9e647e9196ae9de8dd6e325b039bd349d18836b92a901e43189deb77e8cb896a487caa955c67886659f3f23b2cb6754db2e077eac5c4a4955e139c72bb2e23cf61f9db))
(br 134
(br 156
(pk 7 25 0x2b354a929b17b5cc2022542f912e797665ee1916ff954552a6c1d06fd2db184ec2f309cbd7cdb551295d8802552b3ac2f97a382b6b90bfcf7b6cf8eb392fa258e6cb8931adc7e1d0e6552a4d2463cf0ca303489736c215b218d6b3a318fc4eff423185564c619eda6d0cf7fd37f9f0b9be47ae6118d183895640ec48884ea5ebaf827d7478f)
(pk 9 32 0xba062f97aca6f17f7c2b09a5adc069488e7c06465d7bc79380eec6fb2253dd36cb32d74fc8f15176bbe43ad74ffb7b3fa287ebb67bcdee0f05cf1e3e242f9392b7eff0335e6c9b15b785f27078540d0f96e384e6b854fcad862f81ba509caac71bec91c56f92911c4fae325e2d29216ba4be5965f5d8fd335d664ab2bacf911276a175bd258562d78f1fb1e2feb9381b9f8df3b04f7525b2d64ba8ca6aef3678abe42e6335195d9cc1af9f17c9d3b254d97d35d8fc2e6a71cc632cb04cd2487b5f05eda9a4aaec515cc5655bae8e6a5d0c04e4b626d1a7ea9065a04992ec0c567ed7614d5901f1e78f4d76998c938e601034853b52d9f2270bf4cf527ba1e09dc77fd996e618c9f9fe861783687879125aaa068303729fb94a2467ec435b2ccac439b4a2dab565265b678aa6aedfa32f96b91a48843a57acbf5e6f9186a41d885e8e4d2a86d2818966d76750867ea42e922dd7168b6256e923b948fb1ed8564adf8fd545e5dffb5c88fb856de2b83602274205c057c592e227344b3dc1b8957d6fc3e77a1de3022ac96aa39837444b6758cf77))
(br 158
(pk 7 33 0x6bbb54b7b9496758bce9d8f525f27ceb8ff3c3aca8a61b4ec55f23f17f5de75594a4b88f73d5ccbd919e5e3ac77449abce27cf663230f95f369ee8617012cc3eba8d59f338e31993bd84127214aee5c571b3fe4bc627c6346297b29d932e079921865cb0824efdb2da9d760acb)
(br 118
(pk 9 25 0x6fa12d7f88624f75f1537b5df223d9966e8e6221b03e1c83ff42292d4af189427ff7b95e8d592d2fdd10c8f5f4272d49e5debc066406de2b1e7f8963f883e120ff010fb2f1e3b85c8c8f0dce48685ebdb76e0b9483c6ffb8243346b7e1ca1ab10f5c62579bd24bee2b7152d195731a40eb77da4c85f218fb6ab1d7a497e980d1864464b1e47db824e3bfcf43d6a0f66665d2b9112cb91add36fb63cabf04accd4e47c57190785657b28058c6d9764d36fc8dff38e32037203cb80e7a2a6f712bc527b379ffbf71351ce5c42862a32943d5ab34b875e1d6ae4303c8c77f30b43fea8d80be5aec6170051c72d54955a359f6b8183766f1c78014a46541259b788494c80d5e7db5c8eb3492bc9548f71b1547acce9379c7048caf96f64e51111bb3777239bdee2144bd7048e6173a565a8be6df2c48db598dbfdf2b28371374b2db190789485c4af296c3eacc3c8f06cdb66f96da49685fed65276545d01b223fefed24fb3927be74a24db71c6c3af4960ddb9668885daed47b97cf)
(br 146
(pk 9 29 0x467ede525b11b185d628943a221cab9d603bbb66a148eaca25c891ca9e571006c4bb6319d6a064b726bca1d82e58d2d18a62e06e22ae54707e0347b6de004748f5c2312ed7e0c25cc855a82ab96e72ddd9807f64a444c3297eb18c7542ff6e5156126918bfd551955d20bd9452e4dbb14ecaa7be9a7120bb6d3b393a66c2a17c501b8111354ab959f58eb29c9f965bce55529b31b3880d8fe4bb5bbb8de36bf3db15f45350fd54540513ddc58f123b3bdb195efd4d80c5c575b7da05d8e220398c7f651b755d215225d3ae757eff7e9ca7e579116ca6b8ec4b01886ca8cb2e5b118fe4f4ad4e379ca6f2e39801fb76e8c87b14ff79c04758dff69fe497125dc44b121e4735dcac7449bcacc55bf8c7283bc6e743a5a47379ccdbba1e72b0121befd155c6367589bd12b7394e6cda725ddb1b2c403663fc069c01e25b8dfcaa580e9f2e155db8b2e52175b8f)
(pk 8 23 0x1b7fb7d24b42ef75952d4deecba7379cbed25622b156102e3f970ad9235f1e8d75253e1493936c9c0f6fc067a00a9e6cb36253d7d23a12241b5203f0b2e3dfd2cc61b69d49c3f2a13e5c21dc86c9d8aa465cfe9c6f0046ce636dbec732fe303603ee37c9c567a3abfdb63d1d6e57d8ad6e5a0d2824b9b6fd28aceafb526d7152337f110ad87e13aadbe5564b73d0e54b3a5db7c8566490d36295b0c6a452845cc229033deee0330af98dfa6f4de5c6f2ad4abca68e444158b80a25b7eb2db2dd2b2e0975bd359f198485fe3dba0373fa72abfc944eb6156dbfcaf6f12bf5fe472fa9d97033180c5c63cb09c1ba6d9684b66dd536e22e63c63f932f3))))))))))))))),
(br 145
(br 143
(br 154
(pk 9 30 0x299cdf6926e32348d9d125ee589f2de4473927ce8ca8ec3a821dd751b5f839c39ccb4debcf6a638bf65a3718a9701cf575ceada93fe53f7824247fe981ff49fe94cb26d5dfc15f7f2d4dafe1c0975723a48d66040e871864aa7d96bd4c71866735febbfe9ae8756a2cb9d228ec12ced5158e86b7e472638bb5c71c8e27c738913d3da39e08254dbe4f43917766c8ec48c145cd8d9c916baed14dc2fd0d999fa58d5c8ecf5ef48e8682585fb39164afdaeece096fb4878ad16ff7ae0917bd3b54f85d63ad33e83c33fcfbd73a40f3b5c353edea7643fac2f960258ae307cdebf65877f97728c4417ee5dc73812d455c8bec10bf2bd30b5cec8fda4894fabdb4f7b9d98e2325514d96c38aef7c5bd793ce76937a2d293066d4b857b4f8c566f5ed3b4fe8b12e19881a66bf2d4a0713c0e1d52e93fe6f5fe121699b825e94ffcb44b8ac5ec5a33940e7e52afdeb21151a19a46087b1244bb524afbd35e86ccc532adedb8df15ef596869bd93740f66c5ebb4aa66afa31471da476f45cff5d491ad0d35e2a17238bd76a6e870391707ec4dad5bbfc568885c1b69f1963b05c17fb5f5b)
(br 156
(pk 9 30 0x41b5b8646a2df866408718188e4dcebc6df21c46dac6505e4fd41743c77df1c87f18d66fcc5242b7d86d4da01492df7a888915eb0fd735c1d3721d3717060cc8f864dad693194a877003ae07a6de38cfea310aa1eda8e2d68749fa91de381c196d6933b40e471b18a4e7cf5194f5194636b6eeae21d1d3b3b4628ecea4ddbbd60c77e9f490e62e5aff49ae0c2c3d4191a53b3dc38a8af6b2d68d245e6bada8e03f1af96efe027d2286db9810ba57ee1d2f6b4761c67f02e4c77ff16e11d9f6bcdc130ef50d26dda195f74f936544d8c40f78c56a7e453b21edebef2cdecdccb23f0cfbdf8fb9b70e4ab8b6ab8bbd6b9ed22afcf1d4f99cb1f95f61715572afdcebc62fd64b6349ed1d61cd6e0f15dcecdd117daf5da573a972f5fe7fc3a24ddce70af6b0af6ecb7e915cee622b92e15933c616449ce1b387e3ada069062b96931927db7a6ee07058abdf56d37be32fbff949997dd14fb7d74bd3c656eb65857d62b38e7691c2ab77da2bc88561a2bef4ddc27f7cb5ff96ec0ac967f0e7ba76bee6cde8fedde222b8b9bd89638f375b)
(br 155
(pk 7 21 0x72fdadb75a1c5e893d9fc333dffe29c15a0beebb1de8a3eb1a72ad20e59da892f5eba60b0ca19aba3b3d9e97d951aca61acca4312e5b4655a197bb86b198651cf6e67cbc35c442f7b103f62c4aaf91bfe41066650ba7cf50cdfe6248a24071557e18beb4c5846f52a7b67deb4ecbeb7470e74f)
(br 159
(pk 9 28 0x13b1ef2f5e33dc3d321a24879ba220b0d75b0f0407afc773da220921a363e921a346e1ce4b81d8aae35d269dbfc6cd78180e9f03dd9c02398368ee09794de30e746232f26e0d1105fac31bec6cac1b78c77516282c9e8ecf62bcb3fe494ff0c3c97f70d03b3e23928972aeb35caada9315b86f59866529b5d3748bd649cfb953b0596b822b70d1ca7df62ab60b836f67549b153b7fa48cae1efc98e13e1fd4b68393be1906370affc57328af24924ffb4e184bb48412da378c0ec549a6eb4a48b76d51571d7163dea7ce70eb95bf5170c1b11a8fd8ac034c465e4ccca2624d378e359ff4fb867fc126917924ca751974fd4cb0ba39242fbf0d647b59eb9f49b7711c2f1459bad22bcf84cd79d9180488d3e3ecbd962b917286d244a7fc6894584bf3a4f3155ce711c2c2f0acbfff267bf2eb2ae1a4dd)
(br 163
(br 166
(pk 6 16 0x6311fb3ba4d6eb48aa2d5ca76b73a17cdc9b4dd0c57489453dae8b09b94ea7396b244bc2cb9f2c9b0555d9633bdf45f8b8c5696ba38548e895acebc3)
(br 182
(pk 7 25 0x2f748c371c2f0bbecf608e574dc7188e7570574d6cb5864765b3ee7412ca7be3993704546a4c17cdab91beac738fca05f2f7e5369fe2232cf6aee57ac9e2be1806dedbfe3ac704b49a37944c009d6e756e88a6e132d9af1cebd3d79f6fbcf7ab8aa99a4f49ef2b04b3ab9d29a9b48eb7b5931f7e7b5ddca7fa4a6fd3266bcbf03b4cb5ce97bfe42ee2395a20b969c71ce135b94cbc627b70d112da3)
(pk 9 30 0x19ca33150b82f268b6f5691b2da8e2698227dfa55dfec3c257e9353689f7b4dc738ad050eb48def9694f0996c5fb86a23c77b2dbbe77d05e0167c6d04efafd2f5e17c48639ca331506d4f994b4ee4b6fc3451bd76f44fb86aec3c7bd1cbf386a2738ae9e12337ef2f5451b818abfb4833cb0e7ebdc317efd24d84fda55c8d27b8718c5779774c709a089f6fd6ef793c73a3b0bd6bad300d5cbd44bd6cb2190f0ae2221cdc4f8b82f7bb121d3c3684bba4172b9ce2674c4bef85689bd53f1a3d93d0f1b9aea7d36651377be740115c5d1c6c572afcefa0ce9723934b9d822bc5827e986557415be8e743dbb862fed61565886316f4ceb5c12cce4dc761dc675eb6317e134348f33063ad61d476b4deba867438ae06919982aae7b43981df52f4f933395bd571994b96ff963bf1caafc309770d3c15d1cb4360109b36a9fa6de8bc5c0afc705474331b49b5fadd223b99d3a8be9b86534f5be9eceb394810efbef59d56b537dac77af0ae817da6ec42bfaf70d1c4f1739c35c5c8123817a7c8ed70312e18e5151d9d5ebdbd13f6b29f0cc562c2bb496d5dc388a3)))
(pk 8 28 0x5f9623b365ac3d56756fd37af0b4ae7b17f368cdefac475f44626498b1bd57d737a40d3e17e9a46f66d3c57205efaabb70656ba3fb26edf5a45c0e2995c1d56b69fd1b9f7697af298e94cca82c08fd28735edd5cf6627d88ca66b06c0f6f361964da09f78cc09456f4eab7d7a6e98e195bd7af4ddf6ab53681e1d6d01b2f1950eaef68dc636b13cb4cd9ef8653081572f1dc31c0e2bc953e3388607310ae073bb8692b6ebdd276630b))))))
(br 155
(br 139
(pk 8 22 0x13b7691f3efb1eb7e33b86de91a660c71ede3ab19ff555db41df2cc99f88a55ccced45d51fc8e466f4cde9076d59fed23591dc34cf81394678d091cff28a7e1d8abd33ee5443a46b9ce5dc39cb5a3073f8e4633a39e1cb74caa16555b9da8f562ae98e7e1957e066471ac73e7ce43a467b53f4bb51168eb4b1c37da56e3de55507073134599d2d86d4170c079dd345918758a3b8e7476e196d573d916640e829da38dfeb0cc0d0c3aa1ad034f9c3dfaf853f1ce4bd0eb865719abdf)
(br 115
(pk 8 23 0xdf0d71b90299a2cc315a57fca0cf5775c138143c1a50df446ecf97a8b55ef9be034e7f9d702618d6913c65adeb9d6ac3cdea7f284fcfce4b1377d0fb685435e7d75af8ce361e33c6956012d97a619d14ab9d833bd6ad6d30d23ca4ed7c568e1537afd24edabed2f4f7aadc99c8b4746dce38615f2b7a676fd3329f04571be9865f4e4b03575a341a538c728577eac02e040d113c34ece5bace9cf893e55f2da478d222de959865ebd21af45f28acb6674f4a35fe0ee565bfcd7908a8890c08abac87867c30359f00bd6891e9de8acbd4596dda17c72b4ac5dd871604511d6d112719da3d11dabd5fe0704b65a6a44f48ce8dfb)
(br 191
(pk 5 14 0x169aa5ae079522fb5b8b44c0beffbd6555f2acd26cec562f)
(br 99
(pk 8 24 0x726a37c41e54bedb69a7646a1e39aa670df9dbd32239504ce3d2d7fa261cab82729be81a8da6aa437d399d29144b5145ac57d20ccd5b26bf8f48b499e0a5f5453b57d7f96c87912fedf90236907d637d6d2c96ed5adeb2a95f863bb672c97bf7f8ed338ed99883bf758b17746ea7ced44d5825ac487bff948281e049d93b3565a44ceb5857e4f3a5627f10312f5aae7c13f95cea2ccea8a5f56b0da43cbafd619d35695baddb435e5396449ef5e7cf4a764e30d224e69eb3d0229a9573b5ce3dc38b9deb5146f3333a5f4a4562b58cc76f024ee3b2d0ceb655efcab21ef48677f1fffcbcab2041a56258efced2accefffb)
(pk 9 35 0xd49be9d247629ac3e9f338c6596df807ecce86d0d7c094fdd6b69577d451a55bb49143c5f245ab0f7025e80462b6b7d4487c48be6a135b1f74fcedeb3ecac3b5ac58dc96fba7c4fb0f4486bb6b2d162defa6e4afeeb46a88ac87c120bf9be1a43815afef582d1cdf8e6e703d16fb7ac167691f947025a4b4f2a4cd6adeb44483b92c6a9d3a474bf926655f4568e1c0a39fc563356b6c9b52bf01155662238dc968fc09af5b507bb8022f2db55f5c0ad61a4ed2f84f8617c5ec5b7c7a9af55b912ed3ec4d622fbdd5156590cb4c765b89aa5c5e8766d151597b5698e73944416d44791268cefb29b505a4575e099b38674d5a4bfcacb0da2b4f87353feb0bced2f9fe7658a699d158f4fe99bd569199962aa22b7aca7e2c8c7a9dad25f0d2e1824d867fbad62e5274e38d619a449a5b6d20d27f76ce19969b13670d6be5e97595a7c9d95bed37839f1a8261943d690da03ced472273e54132f11fecb5fab81144a8cebad7c24da975da47b54ac1326f0dfca7fe3b77e358223cede9)))))
(br 173
(br 135
(pk 8 28 0x731139c91b779862174345f7407c337b0406ba160bab8d5bc17a627ffad6237949e5e9d22f0e91a08776ee03e1a986557175aa451a31377438bf3ce339c6a8caea6fd2e4ce2d6d4575c1db48463518ee1ae70999d4da40a2c6bbd1ab868788c39da99f19d4f8adc8d77aa2012257a21b0ee38d42cf59cbbd15b9c72ded9a470e982c0f0097a5b748dde6e2e2056d0c5dde6a6d5a4b6a275312affef5ca4625c87b9d00a6e6a0b1dc2bf4393484d6390d16e186d5adfe650e74ad6b99a6e39d16de9a90d6390f476f59798786d5ac33d34340d63c137a2d2549a5eb237d0e3030199d12c1675659cf2a9f6f0075fd46f07)
(br 139
(pk 7 25 0x1bd7533f12d47d2b1c87b5c236eea2fd218e4d33b43874b6233a81b14f6a36e0ec76551b433dac6b9ceef555d5263143a3b205366bd5cb58f61df7aea1b4f4a6cf5eb8b68fd4066a3b7942ccf96b7aeba38b7890323d3122b5b55ce035e8776ee1d7bdc37e92ba9d59aeab23da43575ff21cae46768ab3ed73207)
(br 115
(pk 8 32 0x1f493e35b0f3b574d4c08799cebb34f79ee7c57205375c338da53f112dad767deb7021b473a221603996551c9b4c7399bac8c9a51b86d269503975e7cb7c3cdabf2b3d88e1cddc624e39b6fc7be1a2c4ed3e768193381d369ec9b26e6a749a060e03c3b3e19dd5bfe57bc25c4fa1cf68b4117eb77bcd7ad6e4752da381de04a6d0fa43a9d2ecd236fcce19d9f7a47a58132c7b3ba3b513b9b03b3e7a4bd239d154febd58d4de804b73433e7cbd13baef5ad29368f50e55a39da192b45b948143c05b52ba98c81c765b58a43d0e03adbde5bdacba7a21eea604ddffc3973e670e96ced9d9f49b2dd5fa22b8df77a04570286fa6f77e3506745271a1a7a56b4599fa7c33484de53396c9c78796d43c39ffcff0ef4daea536eb86747f5)
(pk 9 29 0x4d82c5cff44b13e86a7c54a7e44ff0ba1e7afac6b073a9bc733a7515db402cb12e6a88a6e6726d5dae8bf5de8174590f7fb7baf0e17a5b49b39d448c4b8bd6ef5ef4ea43351abf30288bea35c13156b539d8c85ef295d4dafd2a2e1a1d6e7a77ac3d120bccea7c87873c496c2bf751543416607d56b0f67665991acc4f5b868884cbe95b9d50d35e2b21a2c44b969a22c10ebbd7a4a7d7a44a9c8a2b9117adaf05550d35e879bd72a245c916ba1a6bc26824619d7ae546e54a7c2dc93643658b67f78e7245af2f4d5c34705c8c1ecb7bd448e7435bf750822b65bbe95c87ef4079dd22b7ef314c3bbdff38e9b8ffdec88669269b69e92f417ea323582296b8ec61e72a699c671912e46717de94fd502633ad688b38c026f55c56aa543ad066ce3937228696b44b953c87b1c2bf13a9a4defacbd05e7ca60eab))))
(br 179
(br 125
(pk 9 26 0x444b4c1499f7ea5ab1d627aa0860404abc968b659e4b5e86a9d3ec66bacbcf8b50f245bdef2346863e7d74b4ddcbd792dea2d2a1a75ccf8056396ad2759aecf8acec1ac8b5d04ae8dd69246ebd5be6cafa2acfd50aa76bad692d65ae825112da25f6754767afae6e186be561c91774570c79b8fbabea4df3686bf67e1a02464f44570272ba43d36cda0965d3d74763ac5c2bc35d79f49875229ba08d5fa76e184dbac9df0cae5f5b8c505beacea3d7adea0d2afa914b562aa17078a682e195768879af0d7b57a59f44486869d20d25f7ac7a15f53a8ad22ac4c3550b8590d57d7d9af54b65ea2401f587a08a3777a4e482de15079866bcec07b5d04c3477362b3b46bd315919ebead9627ca71b8d5ca4d1da228b7acaaddc5fa09eb49abe7c9b034e7c2c1aeaf8655aaa455d6ea0932974baae875b82cb4c6e6eea6722a75498aeb41b5ea3b07)
(br 101
(pk 9 29 0x7ba6b76a024321e009116bb9d5d35eb9c0f0e8436a02fb45633cdc8ce46f49e46078adaac735e6f4ceba43437863922f5d5c61af410daaebc05c71af372d70cae8dc560beaeaac40b948a57d40e11808e70335ebac2cb0495c07f8d74939b93d33617d95d1d80937cb26feb0e76bce65e816afc04671c46242a67dac5873a19ae43cda071b5130d6234f8551689721e90ae9b51ac439ca766ee1d5103cac3426b9c0f86be17a7dba7d45f3773aa228bf67ddb387b5f1b73a43da9ea3a513d0386aabf2f5111ea328a78c30e6bf3721ad2531cffe0ddb96819d60ddcafbd219bd6a467271fd47a2fdd037f97a6ca20d831c87b5d73d6dc39cda224f1ab910fcf9af691ac76ba093d41858471141a5739d51d97a5370c574344a2c9b1b026e4b25cd8bf6b97a05ba73fea4e4b09d86e7d1dac4020b6baf8f539d44e3a6d6e062bb91c703e99d3f6439eae5bb87398a8c0ce39bbdd02673ff87ac3fdaddeb1cfbd3d66e136560b6b8047473adc2b5e8e9cf8bd7202edce4bf1020639d4ee873ae99fe1adce381e1b00a36ac66b87af1ce73ae4d2e75a94dbb8f45f8d7ed261cf36b489f7e91cab96d3aa4dfa4aefb1b37a5e395f21facd)
(br 158
(pk 7 23 0x29f03b7e40b7a8d0741ac522833024e81cd75d5f103ea0795c79f29fdeaebfb1c837f654a7cd79d819888698b8e21befa9786a073b9b01d758ab3ee05da5d7a898bed7e6a7a83469db638bf54c2aaa6df9dade8c403371bd6219abeaeb154dd22aa8c56d3b5228799b4998d6e051a76b9031558e91537c3019c9ab3eb148a2f0b)
(br 89
(pk 8 27 0x1aeab2be97437e5b52a06bed76f03c369e915a2d561371bea9fed9c6eeba72a21b5879e88c1c07362fccc02da83bac56afc555f46afd75a4d1da249d37af9040cd60761e99a6d022fefc274561aed9d7595f463b7e4095c0e930195eacca0761b692897a74ac5bf0db6384ce4e1a03ebe7c329d55633b7eed04f8c3a6f25ad25339c8dfb67d71aaf9bbae86382536badbf1521ade07ff01b5f7a37c6a45)
(br 156
(pk 6 20 0x6b863eb981f558a3b6fc56e0536c3c7283bd03872aebe43487b79da5bb526e3d272ae769bd36ddc5718dd0cb759bdff)
(pk 9 27 0x6d4cdf93a7b32a1c9e2bb915f75cc0aab7e3146e43839d5bdb71d6ac575b8480f1d86273766c9d57d0cc9b19a5bd61ee04a7c189f3aa668ed1b9bdbf2666386936c08eee6732f81aa034c35364df6c7cf80697da6198a9bb9ca88e728d5abf5244571b459d271c7591b06d243432d50303aea22ad28ed75b0cddfe246c4e5331bc34a2d450d1ec6e4bb139cddd8569266e75c5604c816165bfe9f459c715ba4d7066b89188af68ecbc99e7c35a22b5c5e5e8ace58516cfd5162f25eb8f70d21b9f658aa3b1581f37298e748a6eab444f60d2b1c5ea5c556213bad7ced24446a5c7a48c6f6baa94b9951602de98d120d9ed87f199c644e2a6e073a322999d21d2459c62f4121c8c5c978ad7e8225c7188ce7f5f4c7a6df5ce8bf0ce32f69b771afc637da66ba97a2532761cdf4b9d218bf1cfef0c32a8d90dc76f49b674ddce9581ef5f80a4da85dc26d439b8ca26e3f5ef517b31c6b808eb49b5ea98e7b371bd792f4d756fa0e32b0ae6e7aff78bfbaf18c8cde23d74f0e93acdf488dcec88bf5d7203312ee909b5afdef515b677af39c022b371b149e9ba1cf690c3646a973777bd758adbd033029d7f873dd88b5))))))
(br 158
(pk 8 34 0x1ce5f6007873899b0af742df68ae025ea0a3a9b6ac0c81499364da76da01151cc5eb2897c1dbc9b76956c32ad5d261d0597d20d2afa465f6f48ab1c0c0d055bd07945f8680f4f4dcd780562f5b3ea3ea37b0f1ad63ac45e1b524d798676bd5f7bf0191dd47d9ad161e2d3f62190f2df54450b9a29ebda924ca6dc34730ff59042ea33b09ff60ba386d70d878c4d4573e0bf67d1deaafade3093c86b12690e8bc335f0d6d7b0f073d42cedd70abd49161f24c335449da9b18898164dcbebac6cec57da386d21ecf88ef481c0f3b536e544d50769f1120e8e53c5fd77a2accea7c2e5f03ad80075fd51c1272316281c6b497f)
(pk 9 31 0x2f93b1fed4be6bc0f15b3f96b117f951665cdac7a27f18a3b05fd4670986beac64dfec6f9326df647aa37b0cff077d77a2f9aad9fede9c98ed223ad17dfe2fd325f44bb9948b5f3ab142744dfa8c76378debea7d6c22ead1ab17c41d79db7714e88480eff494f1bd5c922fd1ba1504ccf9968a4c628ed6ee43dde87d9c994deff629ce2acb66533aff6f4be0d69d8bc04e587ebd329f0cd71ce25c627515a3b7af2d8993da8bec65a17fd79556d69f50998efdaac1113593fec2673a8a762bc38b4c3d321acff0cf1a9a2dc94d6d7c73362f298e3f8ce435f0ca656d4155f49395a4b6641d3ff5c9e5b3953e7517a3b4d9daf55a055bb9ce632692795dea4d99499865bba103ae49b49e85bf517a1ce4ae3d67d3bde8b899eb9ecb562e5aa079ca97d2b5f395596c6200fa8bae98adcab14ed9f826bdb9ea3275a3b19f7afd9cb5d965ade14fd56950434eb5563902cda399ca769ba6656b8554daae9a76655bb0f277c68ecde1972cd796da90786204d7329e82baa073796e4c2bd5188bf476cdab72da9e29ea32ab2fda4196fba1947aed4746530c74fd4758bd24e522e1a08bedea7cc36f4623283))))))
(br 103
(br 135
(br 143
(br 166
(pk 7 25 0x57d67d6b476a677d039bb857ec54454586d53e312fbfdbd30c260ba6d9f0da2a777f504c162c87fd9691fc19f9693c75723320cfd8ae2e674fb2fdbe7dfb92337960eee90ee260b052ba985c7c65fdb3e2a675be7da3b0d1)
(br 154
(pk 7 23 0x560b868682deecfb7a88a6c1f9b96906847eb619af20a6d9f3f1861447b72c78b2d3f60106d3c7f5ad2ff2d592ce9cb0b4c768efb51169acfe8d18adfc620b3e571e1146ce48fda2e305bdd12d37a674a226bc028b5e898f6917)
(pk 9 37 0x3d40536cf8d6f18f51706fded60709fde8bf15189c34d2771bc61b874761620d7ab467de3a31aff48d7ef9fcfb0ba4da461bedeededd6a7def01bd56d1f377570366eeaecb39c23b5e29be1f1307c26337f84d8f97ab5bd48dfe25c739bbc1068b220bf51b3d48e178fb7ab4827370c2e1ec7c8ecddc6d692d9bb16989bab84d4dc365bfde329b7751628253c23b581a4b14dd8e1b50d2451c878162e5af9df5299d4774da35e3829b8d67f17e7dda4b5e104a89efff377b704d4d6e7512e7b377039df56925ddf6de8747365b7d8aa2ff2d0a1f641f7d4585d375705064d28ec9ba658f9f20989bb94ffc55c31ce7e2dd87c14afd96cfa9f4dd6faa5c73b9d27a22e196b6ee017ffac61fb0fa89f7ea0a8ec3a413f3a4579265af4b59f483739be7d82d8898b69d5440eb5ab8fa0deb02784b525bb81a5fe7afd51d97922c25d6b11ac264e344b3a57ab1d4439ac69f67d37131e0c34df03493f70cfbcb3bbb861cc973a53738e3e9e31b49f585e996b7a97a1991969173d7edeb37705475f)))
(br 125
(pk 9 28 0xb4802651561eaa8b235ac7e74ad1f1cdeb62b2dee2d6aa2177d8889d5fb2e0fd8286532e19f63f0ecdc7dfba1e5ae4482fb70c14d54487fc94d7a7bbed0ec31a8e3c130e6cb58cbbe8ec18b5bb8915acba7cfb2c5f6735a4d78a98626fef9665a6f55362bd3e7bc17c888d565a6d4f8057a535ae44ab249ba094e4569391f21d4df69b70d440d2267d4f77da1dc305191ac7ef9489197acb4d81ce58aa21f6faa9234fa79c30365be47e9b0ac8dd1047c0dfc43d75e7c3d6a986fb31435c1352f72c39d3209f904026aa271d0cfb009d23665f0d1a443f47613ea5d754ce38248ed5ce37df78af69cf9ebe195404afbea1cdbb954bda7c33f697daa5cbd517acccf6431acd54f81d97f76b01d755570d756946f54760a6a5a920c5d6cfb0d3758be5445b67f79af9155050b95404016a7d833ee9f1f33e61ad667ccaf5df5f)
(br 113
(pk 9 27 0x104180e496905d25ef35f52d23e0a013f9240a3e070b831eb4c063e661c478a2d30e07ce9bec30040d7586d03b7a9b99f5faa497028685cfeb1d8aa2df58818fd3318986aa6b03feaddc7a8be8ca60ce3c39ea8ece729788a6e47631e190e145fe74ddd744c07e1e1a6ee43cbd32fec87135a4c3ff05707869caeb09973d89aa9f7ab7a6ee61ad14e0a6e5e986fb57d29a9773af78e7468c4120713628049232f58711e7c6b01d13ec5c01ff1036e0a00dd173fabfdbb90d4dcff0f7109b5413be9ed17ec517ffc39c0d2fb7d5bb873809ea6a8caa46ae2ff8ce2c31bb84955c6d27aef81258c15a3132cb12972f1fe7cf1d32bdd5b8d43358b904c0e0c515546b3776fbed7acbd59a42bf3d622b9c879caebfc0d622e488665a074dc43f8bef7a35410f7b8ed545beff2d43bf4d3218fdac06ad6fb713f8d4d686ae9c56219e7c5f0705077131f2ec68b1136ee2d6d59faa009938d13d77c5f197dff8f59b8ca4a9aa8b924df6bbd4f)
(br 107
(pk 7 22 0xdf91492188ed2172d316236194fd635ff6a26ee9b118fa092ba4adcf482c046a8ed6928a6eedf5b90f4d96dac398053cb59251de7d44629b6fdd1375f18691825ad19685d36011f33e49821f5b804c9697f3ecb56921e74a8bd61703555362fae8c9368101ff2c717013530d2512c776fab8d7590f5ce7210dbacc346076fc1175c10b8f828c871c062dc31c79b817017483)
(pk 9 32 0xdc976b536b8919d49d1ed6ee74142459c74ce4ae4f67c4fdac4fe227b3eb9c151b9d44fb9d154be8c6ec34879b034e26a5d60d76c4329d5c457e10eeb03414337127ac6c701991eeb139536866573a29865887d4f725a6ce363a9f67ed63b8348abffd48681a7182fa74a7ee19977fcae2d3778dac638471530693a46e3baed6ff2eb09271b08751b8ee463235c6a48bacfdac3e359c9d50eb73510db587fd457df5b14923056ee2c40c6bb59025f30a7412ca2a35368ddfe87194ba3e3b82938d24640d0701a8866bacb5e146e8d1adfe35e24f492e838cb3f87a1aaeba929b459c9bba971cef5b2cb5e7c9e39a370691afe19d205dce13d75a9bb8acdc99ad66b2be8501993f8d7804cbfb15dc77acf53aa2d0cbd5ce2797aa2575d9b9be1464556a1602808c9c97a0c35c95f137cb459fc0cbd4dbd6df27a1e98f5cb3a5eb034dd243edf5cf6924bd4644f9fd4d11486b4803f7fe5515ce5739190da6320a3b8022bf29cd832783480ed219cb4453effc1f7f1adbe1b7dc5c4e9c4d4a280dd14ea3298630d0bbdd630ee834dacba5acf71c61f3aa371dc650e831af096bff054901b3eb11703432bd4c83efe7aefa450f2d)))))
(br 143
(br 125
(pk 9 28 0x5f6f8cbf7336b2e0807d4422f8c574ed5defa55e443b4ccb465b4e7049ea6465d35d67b2fc867a8e30b69f8e1a04faf0cc6e531919864289b9dc64f7e1dd0bd4d89f21eba68a4373a6efea7aefbc76e03881f53aa3ba23c7748c650cb0d6fe28878577df65e9e83207b6a4988c32d67c829db3e76bc6f7d7acbd2dcb476317f19f99a6ced4ed4f91b86823e2fa9a3b0d15f6a446c99b7745a89cedb9228788d0d12d37ea093ed06e448d1774916bfe19ee017acd79bbad119d23e5d0f989741b577bd0e09377c5b58579ba4515e882a6cb34b1a5f7047dabaf857b6a454dbdeabf3def7208fdce517694c5ae0db4d790d6e33aea45514d9dae38ae4345d3e0fad0e9f7f50af04a2e3abe9057c0e925be7d753720b5e16db671b42acf90d367333ee92dd76d7222456ba7d8a434dd629b32dda83c339d289929af8abf0ab5faed21d201fb5ac654afc3a467dc13f9683e05013ed2bf5726f6e4458241910bf9b5d71c927afb822865063c10cb4da3bead5d26fa14fbf761e927fbac917a8b50d33aeba7c4157232f573b5e11c1e183)
(br 105
(pk 9 32 0x16eb10a0539c8c4ecb86198cede8a9ec46ea23bac154ee1bfe5bface1a66ddcae3eecbdf5fe675365146515cb2dc131b37770cc4137684fb251b7231570d37690f7ffb73023117a6cae75156f5477c5be5b0f048eefd24774c32ff95cc9ef840116666746bb257157f1ecddd16c2b4dac6fbd64e3476068d8376239b8670cb6e5993770cfd88d6e31ddc34344c48dbbdee195ed3ea58b7cbe9d94465b48cbfb39c9d9dc83eb23b320db7726c2b867f3d043c6e458ab484d6962b4824144fb7b337dbf632068aa3b45b3eed9cceb7c5e7dd8ebacf75143dc25af519d367f3b5c3ba5a47c1955c3e2f43adc268b4da093b0cff6f77da1f05a9a305efb67687034771ac6215f90f415b5360a3a3ad114cca0b64f5b86820bbd7a81b536abe99ca65af1fb90c7d0e8bc0b313ec7c153b2bea6df6652bedd60b8e25d95e83)
(pk 9 26 0x17a5adf68dbeb4975d165c10bd463f5ae27af1ffab867b494dcb5db96e5f808af55b858651fda45e8fc7c1f17b047e87491956926fd7ee9816863a8eed78029b97a6bcdef57e71c5baf50d534ed879d5f96ebd4ed968cc3c6b1b074fbb75adbddc96e19fa4bf0fcd78fc1571f704757ec358af432dd619c74833b57d1fb7a14b2581371feee8bd1869ad29ba1a88af5835f699daeb050cd33774894d7a36a8862573f150fa1330235a354ba487ffc51a7ea5a0da7a59517ff13d462bac2688adea1a3f0617eb48295dc4b457159705fcfb7ab7ae93d5ee5afec5cff513881c6ff0a3621bc5fc1b1d1453ed364b49dc924ff5162173fa3bf5571c55ed63774626eaef705ba098154bd13fae95d6bb704cb58b8fd689bfd8747e896b14edbd15e8ad6b75d64688bd62b8d70444b46bd0289bed060e3ab91ac5f6bd5ef4461aba4f37752e5e8a9e303135ac7c7f1d31d998b)))
(br 139
(br 125
(pk 9 28 0xa6cb19b265b7717a14cb3d2187ee48d169dbd6198b7af13e9da6c36868d62b4c7a6ee458c8e73d81a329e2975f3717a8b7ae2243137daa8d0a5a2359cb0128b3ec573a062977afa652f376a5a18848bf3d51bed11a1e4335e888e386d6ee3d39b58cbb2a60a46dfb48792e4487d30506d7677e94765a43e6e069b17e036bc674ec7c4dd7cfbcb190c757d495b8aa455ad22aee196958e2114b4c3402e3a6c479f16c89be547aabdacb38a5d6592cfd9eb6b257ee190f67d1b8f4ccf8d7962443db67ecd7919ea55c765b869be2ee70e761abf17e4487b3e2a431ac157a511cfde65b771be3df695f1bbe59dcb56b590ff865e8db04b214c6dc37aec8f5692dccbd4543d5739558d72267d1babf24457e6ee0cc5e9e4b99d902d7d15fb4da7653694570d059659aabacfb9b490615c558b6b377052f9aad0d7c88fd3e2d7ad4f9bb9aa98047a5657a33a76ed)
(br 115
(pk 8 27 0x299a8ccec7ec2dea3644369bb8a7e45fefb5afd64db8e0a8b3d7ee7ae227f859af022838eabb5fd843644cebacbafec0e3d3773f147ed7cff5176cedf7ac6b6f6c9641a0e606908aab03bfd0d2fa306ddf9dc103496bbac91ed9d1a5943d179f00dbd9133fbe6bf862881992d6a29bb8f49dbabd6b26b96488b5c8ef81a6c0d5ce039d9db38228b8c9c6bd0030d5a59768769ce530a8b2d1e938d0d2b9af1)
(pk 9 34 0x346bd6b7ab865a88aae3b1cd573874260c3699c08acfa1a9ba2d556920f1658f5ad66a670da3bbfe4406730693d6e917b44e210f8b4890df5345156aaa923c96dc9704773a418878afc82f49b92d38c2a536832b8ef7586af501d94586d1de0975c6a4b7a4e3615543b3e8cbac141a9bfb05b83c228d6e19759dca270ed678e570cebaf7cc22dadc306e38dfb5951236b1b4377b595d69cf90d5a4679b8206aa9da7e22c19cc0c14dbc71ad12edcd79d243c31068ab55a413034a36b494882cdc7a5722d2788c83b95c6b44b66d21edebd68cb5af415ffbbec26e2ece41398c829d20c1b786cb9d8aeb487c8b723396b916590f711af46e3b83bdb95d0d44575899a512d184dc33a4e3830543009466a7da769258e6b1324e59e353035da21aeb3b416d365eb244f4a66ee65fd99d1dabd67c6b3a2a9b4a2ac74db0ad36b3fc7ce4ff32570b1fee8934857e5767c0d2f58569495f2d692f5a6cceb86cb5a7d4353906ba2ab6f454295d6b1b8fd4cb3b99fa61dccfd8c40b7da2a3b8e72b8f5eaa6336e2b9c8f5846454d5e4b5d6cb912725835175471c9dbd6e1c8923bd1d20d28cda2c9153054de58b1c977036ca4a6c26f75adeabd2769b536bdd5c196d3e3770f95cbe325a5ea3b07)))
(br 136
(br 125
(pk 9 31 0xc55bad2ba33819fdbec8de14654f8ee57533ed58a6b8158e43c674353730c2e2a1cd111b385da2934836be19f67af876909b2239c0c3a87422b7d25448df6ad65fc12f512d64b022bec735d37770c373626af69f01c5fa98a3459a41a65a4ae1cdafd08a7f512f44ecd2442e013f19944334dc9d19c0ee1ae9dd164104b140e9bbdd3b061b0bacfc7a7f593dc11184bd360453fb4ebddea1ff0c71c71fecd791168a3d0153e00c588c6c0e2eb03b7871a9f25dc671bfd4fe0e1a2083e034dbe0db64bdf78f66bff53d49e538ec6c88b371c7278f8f447733f5e0d8271439c8ed2589379da47869abb6b1af186869f664ae888d67f0fbbb96380a9f3d8010dd339c6359fdc726fda1cb7aeb476d79639f0698202815860455acae38ec1a609ee76008b98ae970cb8d7c444040abd02994886d1f8bd7f58a228c456a8deed)
(pk 9 30 0x1048681c7bb596b749057a0ed11c78ed5f49aa235d8ebe316f58782fc119b2c3d224f17aea995cddce5eefe5af7cb58b82e7ddac33476dff52c9041f115016c96788fbb3fe317a8ee377571bbb7a76d115e09c91d95d18177c3fafbd47cb264011904d7a3bb7af5062f623163fa2dc563229c7e4a28ecf69206aeb3fdfc87be462f51d2d147ad88af0d9f2c9ff340cc37c8bf6b458c676037aef883f6573a44f7a95d7af970cfe3653419b03397b6b5fc27a8160cddc62df037de9f0bd0426076e5a4f59a173b5858a4db206a449e6ee46fb0da6dbeb748a61b5aa9f9221f418c43103f5339af5d6f70cc9d459dacfef963458a7aaf43f458e606b14bd7fb7c1151d9447f56073ed867f1ad3b1f744577aa3b049cbd76b33a1f6129ef8810f91da4fe393ee09d20c71cb581d4fbfc0d27d67cc30358af73fc19a119c73ee693b06c1444e92e30049b62df617bc6d01b1545eb35e7497e44407062c58dad7abe58a1e0679f00b7bf27db7edc0b5883eb7186147e1b47391923691fe6c1144b733044f0b4398b862c60fad92767da57534382bd633962de9cd64d798691827afb94e6cce87a9a74bd5371a1fec57a4e326dda00fc81f16f))
(br 141
(pk 9 36 0x2320cd07ca9a8bf70cbd4717a2fd1d64b44b1ccd7c882c3370c02139b67c0d5537ffc41009fbfdbd65a718afa33cd922bd0cc5426cf906c9a2aa968afc5347659041b7a06bfd9f550cc26c51d11cb5969120b50cd5426deb3f639d229d91fcec0fa22c170c20cd5b8197beb376288f96de84ced554ecc4c3c626b01b828c0d44412720aba74c7605fa3cdd580252f3b2f62c138e1a2fd640de3559cd3188d5fa25b2c6b6f59f0da19a77eb055eb01416f59f09b2d551623f3ab481d880b11e6f34bd2df2d1688801b1aae1bfd1da76b49864de7ced1732c54f5135a87d38c0d70218bfcfd6d5a608d63b37c185457e29b7b87a25ac963f2f53709986f4b3ff21a919349f4ed6436ba0a02f182ced44562a2c9a6b5a59f5586b1311dfe3e865337723b863776a1f1bba5dc6ee6b059ea1b218d6471d1dc14c0a35e32d393d6e95c0dfc6a9ab496efedeb2c361995d743faa2a8edbe3167cea72b12381aae880b6544ae726ee46df5596ac5348e060e7c8672f497af1)
(br 133
(br 169
(pk 5 16 0x20819aaaa4bdcf9ff3b5bd458c55643c3ec3c39869f9f36b)
(br 107
(pk 6 20 0x10d21b66da31533024de05fc75ff061ffd9bae08ffb2f591b8119d0f1266bb43d15fd6b3b5beb1ce6d25ae3b1db564d5a73e172090d07169b55)
(pk 9 29 0x6f7d9f682df0e9fcbda7cff1c67de7d3326f62238ecc3553e41ac75f5b8c4065a5bc369a6ee3e834a4aaac757d5b857ede86d1ac620ec3c8795c1a3b316d26ee72bab701d523735bdf5fe06de198d66ee9b8df695d3a96ee55487fc8bdc3cbab49cadcb143c43d55693ab86a5d627d7f8e70ce6629fd8f8ba0d04337f9ccd3e48798875f71cef96a53eb1f7a76a6c1f19c4186bddeb066ee35ff4d8c487efdac6aa7eacfba2033cd82d40f88f70657513725af8ee39dfe6ee460b163522fec5c7ac0c74ee39a21eb758af45eba48b4619c0cd7e47affe884ffc58fa0969227c0ee22f5e37f20bda3d4764645a0a88d9379a5f389abffe69714bc13b5963d63491adf4d79d2896b9c0deb2f534b74fcda03ba16bff828645a08751d97c38c7aee32187d548de35d888bee2ff1fed7ed6917a8edeb5b83019afc83f24f7d10a29bc6ece35b782ba9bc88a7c4be3e95a486274294e3b5d1adbaacfbff3b59f20bf8581f83c30d5ebff3a467476a27bc6767d7ae182c0e917caacbe0e3e2927385d76e7530c6b0fc15102d0f1e9cf905eff6946d2036c12f4e967fed008cef9439f744d6c433ef4071665a99d2b4a6bb5bc35b1517f8bd9)))
(br 151
(pk 7 17 0x390d45b7938d6394eafdbd67f49033aa6f06cdebd7ad24de87f0a056ef3737a98062ec85efdab84dd62c3dacee880905b17da7db9f4ed3721ed292defc9eb656b6a6ee0128a27df681d693f9dadebd69d99c6f9b)
(br 159
(pk 8 26 0x4cdbc38de38742bf2f486d929f3ecdfee198051762ed9cf55881c6d33a4ef7c9c63d46e1c073bac73f8ff4437d1724dc99fdb53ed3b921cb7becf56a9b81b5ac93f8d59df9009fdd8b7e9f3399f26809f969589fc654dc305a68ce88b2c5c0fb3f4c5edacc32b80215371b3b1461c58150cddcfb5ac6730e9f0cfac3779b8faf1919ca9f6a67c9175008c9a293464285fa1aece33ad6f5345baf2f45c79665f0c1bdbbe587ce3b3e74997f6917acbd53e1b70c662248931e6e263fbf2dc32d7ada49b8ff6929b8e6ee4ded6463d6d311191eb34ee1ced5c3f747)
(pk 9 32 0x19f02b7b0c16de80400bf9cc76f67007fc6ef111bfd62f69f006c73d6a7691fede649bf0cab6f5113f8d69dac488d3ef5ac75a537435c3911db391dbd75fa4ddd354ca2b86b48cada67fed63a6e86e59bd922999d0d47495d7c90ccbb17673770121e3f0b996732baebd9b45b535acdc6f377f5937192bc45c30fd961605da4868df64b3be3f7dac74d93717cf89101395d235d7a229a43d4d9b49b3271dc35a5867cef7d42f511b2ba7ba2282e6eab2b828ca440e35188d688aa274bb6730c87ffb7a7696be47f541ce65bf854880525372cfa8ee3d6ca6cede19eb44cfef81d565a263f88e23b7faad2539a35ff098134f96bf48f802513a4021f390d9bb8874bfabc635133fbd6b491a7688a71d75828556b65be7f06fd67dced4f9daa2055e8048ffc6a7e1f9dcde052f4735509aebd75a4a1ce47f4c8ed5c9b8cad8b)))))))))
(br 89
(br 143
(br 125
(pk 7 27 0x2eab9860450e8c556f1d12d24fe74b3ee5935a51da98547d163f9045fda42bc987dc31cf6b23b2447e987f3d5a72c3a47744b4f297b36004aad29403cad89da2ee5ad3eec50caf75f0673283)
(br 155
(pk 8 28 0x16227c3688a44a1e32713d65918667b37bfe6743e5f6fa3b70cbd218e582e2434690f163f0df60fc6d8963bd15f71da6f78c58ac41b12d24f2f4f61f4450546eff596ffbb7a76d3e3ded39f00b6930c1a5f6bd62a8b3d90df7bf3a40d3f06760ef4fb5da7a4bd151fbf85658ef752e998ad6b67cbd71825a4ce1ffac43e187f121fa1e1fc591255f61fbb4fb49a2f7a5b9da7a057f026b4c121a456b1f1da2bbdc3f75becbe0a88a422ad62b4f9947153e06ab8654105f77da0ca16e70fe441942adc63649e09af41bb10ae657d97ac310cce0b0383)
(pk 9 26 0xde8bac1a9151a6bdfe5e8da26e3fb282513228bfa277a329691f5ae2c248da0103cbd05a45123ea3361917e6ee7a01ab9c5efe533297aa2b591a1e4d99d5c36a69165a25c4ea934356b4765e91a8b7e338f49bddb1146c8b304b3697f65db85dee448acd7a44160a6189177b05240246e24566bd75220b5a415d326922f3d2afa88a1d5d66bcdefda1ab7158ce6056bb11758ca6f411795163e87cc09af5ad25f7360bf7a868cafe19536b4ae82a49fc08a619ca8207054def4f490d44565a436ece869d5ee3290d7382ae93cfc32a6fed161a40fc32dbc117e135adf73621ad76245a349242c823b9d527dcb14f2c6eb2cf65ad07868c03cca895e8e92f45c185706fb5c09e94119cc30da5e85d1da97517fad6c3d9f04c65dfaf8643275952be8abdd0d7f86756f262e2bbfb949132963bb4b7514989815c0875e59bbad63d05b8632bacaeb49fd22deb3e338fe6617a6eebfbe0990c1416e199d3b5bee55d6f7ba411da651f1cb0419481bad0d09a37448c56b7d90e45c31c357f705278157a0b5d0b8ce0e9f)))
(br 136
(br 151
(pk 6 21 0x9a6f1adc349194551d86d0ef74760ced21a2409da47d7bcd7f9f7f22a0b1ac0393e19ff1a94092b2f4b1e2d363787a6bb58bd278df36c9c36ee5f)
(pk 9 30 0xfe3d9adbe9990dbf5f67d05ee9103187624724dc3395117c0e3bb1402b5cd151efec5fb484d88ab59af82fb434f60db0cfe7e435eb04b3946ac55f56e6bc54fefb4bd03e447b434e73e2fc59be625ad1c7f4df7075df5899d5f4581d1da440d7ca4c627f0e8319ced6f05df4f0c8cf62705eb37bed26d3feef93b5163b68a443b5ed862b37dca8b3781cf63db0ced3f81a7e37e7c3783fb137866f03439197c88bbf0daa2f9458ff4fd89f6b13126979f67f7b951bd7a2f4bef729ffb51d28417f4481dc35ad4fb94a23fd8e3ff03621efddbcc34a37e7c067b2f3a8a9c8ff7a7fc94d8af8d25c68748babf514da66060fbdfc3129cec506fa7220657464895ff485fa6079da9b3ed194c1dee6bcff7392253b9c4c1f238a8e744cdc6fd35a4b4dcefb4556fafd2314d8d80c4773849be7f0da171aba6edc5f15d284c0fdcfc30a5ce1fb58cf9da157a2fff9e395cc34db86752f4e5fe5f3d07dbb814ddd6b5a6c887e51dccfb9238e77bc12fd20a2f8da5346b71871625a7c7aff17ec80d7a1eab993281fdf1fc19bbac455753645))
(br 179
(pk 7 23 0xbd6fa9737716fbf646b370d8e47569512307e4507ffc39c1dc46ee5e9d51da446b5a5448ce4f4b28b7109031447c9ba2da98b22b707cbf06d18068dd4757bd2e559d5bb83e0e48afb55f106ffe99c0a6d128b239da1b6fa6e19a3748aab67dc40e2f5c33d377573282d625f)
(br 85
(pk 8 37 0x3ded8e06a7df697a53e641b7b5d066d48ee6670dbc7bb737723f73a8c53c7b97ab1cbe32fb53ec94f9ac1984d6ec3cd4621d4cc817daf5a9f1ad74e4e1833772330e4d0d178e9fb17b24163a53781fbbed2f5253c64f7722f434c33abedebdf8ac6b165d3549936c89418f66b2f467378af896425a7fdd0d171858df362f8b8069536320b0ba9f3797e88f79a8e53ff282ab15)
(br 91
(pk 6 22 0x1a91dbf057ac878b67e359115b7a65231e8bf4f94fda57432ff84c4d8c994bf169a48bc4de0b)
(br 139
(br 155
(pk 8 26 0x11ddce0f8253f2235a667b0f9ad320e3497a48e585fe29beb66f8996967cdfef8bdf77e93fdb87ba3be52fb3afd239999ca7a48b53f9ed230cfd799653df48cdc312dad21472d319db7a5c04ee782893db2d9f5ba97052f5da29bb533e24dca7041391395af712d214bd459268c18ed1ccb606cb46e9b82863becab6f03a38e537e189bdce078e5c696fde382917e9050e682cf8ad1647a637e5923122740e98f2648ad96544183e5f5e9bd7da065f1597a671c303d8e1996c3a721b4bdf72c9fcb6abb724e97322d2330668b4772b7ef70fdca0e3b71473be0f8b8dec8b25cb4a322c1833396d2473d0d7831cc7394dc904f5227f0cc91cf81d8b1217181bde91558f6dc9b8ac3d894ccfee1f157)
(br 161
(pk 7 14 0xfee1e7dbed5c4b9cddf7e22f7a8dcfe8790c14a5cfefb7dc3f459937a826bd16460ab70619dcb223de0af4a6c37f2fad29165857e063b40fedbd7b8cba5d225ea48ed3e204b6839f8b6f77c0dfb596a5ce5037ba2dc301991d37d7a445a20319fece1bb4def16f)
(pk 9 33 0xce20abb87be3135476e54516b9c127a5cea9a241a972f4576f298e739ab0ce1423ab393500a2d4fa8a39bdff156a60cc86d11d6e738c31ce5eb5a4368e752e33f6033d37c1c3951821b352397a52e060da37a3d33da48e703425c1e0de2875061b3dab94fe594f7eb4a31180a6e01b2c36ef9864ce9f29f474999386142633af86a4717d862ddbccc5fb7d050c77e952e925132193d108a262fda522e7c5ce0d6142327d5c5ba7be0c82d46f8701cdcb9d361b4bd5a5c31886643cca481c6fff019ea9f52fee531aefa66311a898bef6b71d428d66e6fb7f4524cb914827a077fb773f83960d3edfb7d7cf484d3676957bd1bc89067e2b9197cce16c8e93df313865b00dd9dfa77c8caea61997d4fa6e921c61b4b707dc7773f23bf80cff229bffe2397c915fc1c29f1b4fd361f9926e446f8dcbd29fcf9d9d1c473f99c61bb5370fdce86de199fde9c30f4f2c1592c879d26f232f7dc6f4ff041cd9c5f3f8fe8ecf8fe1b66c0d378b0b9d7e2dee8edfedf6a05fe50beb636ab8eb8245f670feae8b03fd7963af57385e8ba5cb4854499f910090d9b9da03e192226ff431f71)))
(pk 9 34 0x1c083fa51d5a96d9f197ad969145c4894c46750f30c3ffba18ce871585c8b3f9fbe4ed53e471fed4940b399d564368ceb4a25f0cb6f259f683cb77dbcaa5cf66bcbdf733e0e44a380f3f0094cb672cdab48d69f8b14faffc99f2b32ddade70c0d4564ddcc3439a9da70c3adc32f569f71e970dab2c027da7b39f58fd738e62c3f768c4f74711cadbeac5d7ee6a0607499bf35897f8e558e0a6bee0706a6ea7cea1aa57f875f25737bf9bf3fde90e7f517b92ee1d036fc87a2437cfcc35f61f9f7fadc45b7b57023391c6f4391c26cb0718c3417c1834b7ac733e8e8d3b4257691eadd5f8df35f22fffb8119c2e1312ef5eff6075f60e4a7935ee7bb7ae9a963f2bed2f50d4912975a9c36f159bd1a857da5e9be2ec9fef60d9a9fdbb9ca065ebed435758d6571581c7b1337fc9ca27d24563b8e77c95d229bb870e6f4dec5a340c9a40e432513eb4d1059bd917883e77a43c6b67c3b348c0c627a4c3476b2df035567f6b042781f19b)))))))
(br 82
(br 135
(br 143
(pk 8 36 0x7bef96bd40c2a377de986abf1c5f8757d23d17d64345818045af6fb5222d1318907d456cbe537a3f9337b638fa1f96b146b039eeaf241f77afe1fa718b25b7a5f7ad758aa228af9436d88547e9119c8eec5e901a1f2b804fe9158e33b2d6b18bd5630d1ebbd2c62c35a229ffd9ea098f81b2d7a249fe7c1bbf2aeb15ad6ff1ad6a49fc87a3b2da24e397a437db3e5e7bae9ee643e869af03c02b597c0cfecfa451c12e23b39dd58e19fa9bb97a3d2268682bfd75b8632476be15cb2c41826067ae7df67abff2cbaf7a3f70e48b87e2b15fed7596e184c675883a8055fdd4b9bba0ef4dedac2bfbad6b51dbfd9f0b97cf75e8e718e123b23d1)
(br 155
(br 154
(pk 7 28 0xde8d6a21d0351ab17b81c5b5522cb2d3c320852c401aabe1ac8e5a0c535a238fe1e29fbdfa49f019f4b49ce5a4c4a678eb54b89f7e92f47392e0f81f99ee1959f3f7c8d615aa9d186cf8d6916587c6617ed21ffb7f865550fbe473867eab7)
(pk 9 27 0xf50e81bb765d56f47e352ae2a22fd8a3532a08361662aafaf3fff48199ce32a0da45e832f87c030a9fa2c6bb4881930e5b4f1aa7a92e0dbd8368ef7d6e45b881a19bdcb571eb0fed22a3dd57cb2dbd13e46e1f075706c4cd569625a4fc2a8ef97fa24d7866bbd552fa8b2df26f46cae1a8ddad691acb67da391d9f85d7ef56b513f328e56a2dc76552dfbb8b2ca9ee32f0c06d5fdc5eb5ae703fd65e8d5f2f1c3a5ebfc0d445fb7caeb48bcac3f7bdf691d22cb7ab3ee18adf3c09ca72a8ab97a2b550b05b1f8ec1f5a6f4acd596f97170c5f25e08b419dad1b8ca39de383e6b77716b1b2b23b1cc6391dad9125f8364bb2dbe32ea86df6beb4898ae8ecbd2748ee975ad87931f7cf63ea4cf1f5f8bf62adc4f8971cffa69807bd15ac723a08fdf65b7cad2a22aab9acf32fc839f2363b0d6d5be17e158dd322c3aa271574774b91d8caa2a6f91f51a3597a0e6f8aff85ba64e8f9caaa5a5ebed6203a3be5961327af85))
(br 154
(pk 4 10 0x45c15afe5bbd0bbfdea3e5f49b86cb)
(br 164
(pk 8 33 0x377a6359f93a077f9ef94194fcdddf697e3c75a8e012043a71d45eb0438fcb54e944be403f1cf66faba8b9d5d52e6eef916fa8774fde87e1b4b5f25f493f91deab62db59fa5ef468d69991d24fb5bd32fd8f5de8aa7ebe01cf8fb897e9910c34719c07ef62195af2f41af943fdf5516a3a897afb7f902f52a086be35aeb6f9fc0dfe30d6a48c7e4328537d3cb5dd33f44920632fd802defb9be6a544c471ef7b82c7d3d3eaab46b7a6bdabf488f1dad2476b58ee3ea1a3f23831a8aef8aef5432c704fd6e8be14cf957d45648d5ebfe2c7d5fe6f5758244fec5ee117)
(pk 9 45 0x1bd351867bef40b65d561e2db5f537b84750733edeb946d06d358ec2078fdb0a9b4ce874672f4e70bae744b21ecb05805eb15a2d9f413ee340d0d70c09f105a2d6e0617eb7f5036f4ef5a82e5eb8a0ae71f584aee040c6ac38ec449b8da94c4cc31860d1754f50d7d6aef8f51b10dfbba6a7da1e8ed12d54433543436834b2d75b09bb8bb87ee2bb887386d1776d27b8d4b1abf2636b0d5bec2b4fcabe96b1718b94d6551622e0d2c51ad04ddc674450dbeef90cd7596b5f2d79f03b951c7da1ae1fc85d848e826ee35b940e8a48172d908a0967451584dbdf55517a3b077dd75873b52a2f8515d6b21b54be2afb411d5bb9bf1d9bf6952e39c074462927e7f039d7c0f05fdbd5eee18a9fcbab752e6ef556903a88fc17fc29bd41794cb2a8ef7ce56a093d6dce543caee18279f0fe89c31f97d1c19ef4fe02cae40a8b15568edcead67535e93355bef81a0c18e0ee20dfd994de91d16f72f5695d04818fdc5685af7a8b3f96bdf881af58742e7b83af92d84cf9e2ddd968ec470bdd03527d41fec7e48ebe5ac2417ed4b59ce0b490cc77b706cbe6b2d7fefd22b833ec1c5a7e05be56af965b860bab82d748fea3f4765fdf11cfd3ee93691bb9a85514f)))))
(br 125
(br 139
(pk 8 38 0x2c70357cfafaad2219b7c0b63bb390f7ad52aafa45fa24e31b3a240af4bc9639975f02052d756ebd110fc0ae90b1ab5e150d21b51d8be7a5c0f283d2df6ae54767e02557dad26fb77192b97e2ccfa2d7a1f765bee3ac715381e54446199ce5ece999bb975dacb704e043eb42a5ace6b1d64fe7a4be07c333e86596f8aa24b5c30397a5a5fdda19dcb960e94a2a6ee93590693ff58b6f0dea3d7da1)
(pk 9 36 0x1d3c3510d82ca996a27ac53d56c2a3e917020baf8643e575a5e8c30665fd8c508fb2f7de2c7a9d2c51acaec319dc306509537748facf5ab061fb82d4436a443e85051615fb03856ac2bc0dad344d0af29072cd40fe1bec38e57d6fb563bc965e97d284315f77981e5f702fb45a4467037a470df6a44a82e1682065f45bf854045d2da987fdd6915c3e017486d3df94fba29a16e2c36bed3da52f48b7d9ed450d0db0563a4467059ad880aee39d254be85f61b544d4bd17cf81ff572b1534f48e925628ce7b5172a697b62b1dc348b2d3cbaf2d2b04df7dfd4a92775bb3a3b513d5e9038c35f159eb16b1c024f4912bf9ea2e0b0576b0782bfb0679c8975e7cfc4a7bad6cf8d99fdf5d0cd9754e05040cbff20bb1596a23158e2b49a2d565b3fb3e152dd8a68b6d6df3527854fdda05177d36b728b5fbc7658aaa5008f7aa8453d50c673dd7d7589e5667fe4b1f5b86cb413b546c8fe3947ed7e315b8b6ac7b173547655627ff5592d8197acb15be40e8b10e7e45))
(br 155
(br 113
(pk 2 2 0x2c7edbd)
(br 139
(pk 8 27 0xe21f831d6cf8a9692bef5863381af58ab7a5eb5f9fd9f0ffdcedbacdec694f7c71c76c5b96ebc0dad3d2d2914311d8ed036fab9fb3e2adedb9163ad22e2df7ac73addbd9991274e581fe567d221ea9c4f0ccf8c358eb77acb606b3e2adec1066aea5c73488af9615d86b4bb575e5e80d8b325a46b0ff95be3215d6832f48be20cc7d968792251de874bd5d6df29fbb52243e07f94b646d2ede9d239cbdf7219e3a44ed6a26353b5567f1f90f3da075a565331adb89f2277c3e038e70c72049d12eb23d5a57c1f33541d615573f3b564b397758ea5cb6e2cb15b86aa5e81c74b8985)
(br 143
(pk 8 25 0x30c7e1fdba240df775b8630ca96d961d0db04267f7119c49828c8976fadc6239e09fc5a8d5ac26cb1f5ea7f2a8bde9759bd2be4b0ff3e6f4b4e915bbb908a88abacfe769ed1d9e91f834de887de87d04d78ac9a5ddc0288a7f2d19d9f3d2aee1a3b2fd897a107977ab74454763d67cbc824119b7c0d0f2d63f4308edbde57addb38fcb6bacbe143378e3c71365bd62f6f5c54b8be151a27c36150ba6cda5a49fbe0587fd40a1f0672db9c47e5bef4e20ce95ac3319ce1c49cb961f5737a15b4bd4b664ed9c87917cabdf7)
(pk 9 29 0xdfba2c38fa0b00f286d38734baed63b4c51a06138206ac482f59e9448f464fb59f1c620a1fcdde8b1d34e9338d677a5e3b73e4d5894e24e5e2b58866f6c575c69ca6b26b87be7ac18e5dcaf165d6dfcda717b7da0cefd34d12e75695ac73913344fdcbd0e26207b810cd1d8eddfb2cd4161ffb388693eee738b0d6e0682ba250e27eaa25f1de9fcaa6f9fe7cbe729bdaa67027c4f49fd9f43c3f43028d9697a7a43e88a6a749ebe1adcb78eec4644f95c338f94e3f6893552e5ce0df2a24d44fd50f873331622f897a8d3f86907d34f5aa0d2df84ff12b908a44f0cf457acfe7a77a3d28b5f157c43e5f4768d5ba69ecd4aa0d7025a7a402f5a229fc6d3948b09fdb36819fc02e1bd6fb6eb0265f2d353a575d88c804aee1b7a67157d4bd4d44570f7c35818ee8d6fbd61b5556ce5430c86d2a86d1adc34d18f9f117ca2b833ff74f))))
(br 91
(pk 6 22 0xdf53917d609f8adf61709865aa41de9fd1dbdda83f1f422d5365a6ab83f4265747f5f5896be2f3)
(br 100
(br 107
(pk 7 20 0x2d006d61f0e661b51035458e369e1cd081bcfc8a61b7186aa3286c32af90f29738c93ed20b68575e64f7f16fa8c908ab748aa6df5ad8aaefd22fd5cbe35aa969fc653515c5fb7a3e0bf0b7389e75a249143e0bebc2b9969922dac6564181f32ad2326a4229e95d5ac32af9d9c18654766bea7abfccfbf97ead1)
(pk 9 34 0xa5ca5da8fae04fba2b481e3ba98fb27d587476618052507895c6522968cfd941f50f8f4a899404b51956c4f06f589fca3d7c733e20789e9b22fc6442f59fff674d11e92d033284493e8465573d4847c53b27de129d2e1d48aff702d4f5037f7c40cb4e2d6d7bd0e50fef5082b8335de9950ddf065b593d0f3ec857cb597c89e240a371f554b51d8043357308f874e26b1cea621b703bc70da6eeffb680d8666e34f3be8bf6f43e154c035e8e8c5693775d00873f8f645f21df1906ca61b5e8c9940a0faf45eb8a7ae8eed40dab8ae865ab7188043af7924e7377555901ef96edf444026ee7a40d05a87d4c67d47771ad6b23bb2df061b7368210a091dd6e6ee35ba9e2157194ce3009687d84669737fcfdc531b4e3a8a0973a12f8ca5755434b65e865ee1b05476de90834a097caf9f7f05706df5ade3a972f557ddfe39cd45a585626fd521e42fff70080ed69e2d1b455394aebaff53a5117980575fb97a1b584563676a455117))
(br 109
(pk 7 29 0x7c1e1592c36bd50d35e0b2f81e71c02cfaebcbd5d65d61943edf6a39d4bae899ecb41457cb0fdda1950f37bf25d22473bf49ed61e5f13eb4a975db207058ee0a57e258f34b22e2c78962093946d740f3eceef716231c5c7cf1226c87df2eeb5ef4e214f50b2d60a0da9ea4f9c55c6bbe615a3f4f0a6d624891fef5f243dc645)
(br 160
(pk 8 27 0xf73fb861f5315a451f9ea79c67707706b95446c09f78e73df4cb56b245cf8ca531fde97a194f4d787e914011b0ea481a5a069a1f6f806fc9c71ffa8670da65057c40d032d3887cca0db7fd794034cae58ee0826cf8656fc15f01b329fcb689489681a7e1f70cbd0044c2b4f04f2d750f308b5f29a1f1eef45cc0a25d90f8d643d4d6397689fc0c67050cebd2d2f8ee0b05fb5a25bd5b937d7dc5c17e19c4ac4df52fa1a9115b879f4133ec3f22dc8b62712c94e8a6bfc0227fc85f7a1f3fb3e5adf2d6ff3f7687f7be16582e265a44fa97c3f9146543)
(pk 9 32 0x15ca2e528d942df7b9fbd6e19bb8ce1fad39f4d26dacbad7dfef501b0633a977a81cdddbe1f3f2d816f730dea33becb7caf596976ad66507e85681a1fefe09efc407960afca841b5c4b4ae30deb1fc1aeafc1be54272efa6c1799c5121ffb6fcb20f569191fade0ae707ea5b979120360e250ad21f59039ca75a8829bb866650860bd6d7bd2f421891bd41e548b7e0c4c1cf7a929e65acac73a29e917bedea7bc45798b82de09fbfa8ac9671ce919d96915adbee50855d3564b3a4e3bcdc522cbfb2f41f175d278e7430e52f438f0eb2c3c62b3496dd5fac96fb1303bd67ac77ee44886dc3fbd028eec570deb1581d046b2bf1225d20bf98622f1f4020b70c1464e397a8ec9e5f415ce7a43f442ffbcd0aef58845fdd056416f3b59c0b8efc175acf56fe1dc3039e95ce7a85a087c6209d93fb08adc4ce3ec0288a26f5189d25786830da76b3f6213467cfa8a1c7d0f8e72d82fb7ab7d6b2f9c53fe42f1947e0a019082a3b515d65bf2ef46538e5b017ca15c2a1492d4487d337c9f9bdb5c13e50c1bff0bee865df80d13c4b19a0dbb645))))))))
(br 61
(br 159
(br 136
(pk 9 34 0x14ffbb867547699969bd4406f78b49714894f88d8d451754fb4f3eec73ee68f7df37a88693ec6d01efd621cefac722f7eaa5cec62b5899fa7c4cd8deef58fa82a7dbf186916f6149ac58796b88652a8ec3b0e390ea7f286553ee364bafe2f4e519cac33957da2c86f5a3b3794fc10cb738dfc32d3f8e1b7d886d6fc891d6468b14c4e0913eb058c9bf9afb3c74d5cf5454a64fe19573695fdd2825a79f37d558d751d8e7050da19609562d0d007a52b5d391ce0a1ffb5ce55f75101b78c34f11755042b575e9551ddac8bb12c4f5fbf0c5b35228e0751c16a7c36b7dbf18f0969ef1d8c65465343d8ebfac9f62fa23eeab7e7f4765a0c8ef862eb5a3a1ae05f69347a1b8920e7c163909623f0d2649987be0da7d2d30eb259059d1874f8114e9186727b04b33aa2e1a66657b912d7844b0c73299977ca8670d9ca8efcdf5ae2c5332958df46f690cd3516fb61ea26759f7ad6bb1cfb1711c2efe23922329a55a4cd16df068445fb99b7d24b4fe6bdbf03456f5c884b9f45d53f)
(br 134
(pk 7 27 0x611f6fd82cb5ad25bcfb86a7dbc03d1d696b48b52d76245b3e9130d7a1ab7efca7f2c3f173ed850886487585d35225a06a4bd6df82f9f011bc2ff22d67dbf0c363a7c4c926bc5bf03529c9ec14258b03e52da1a33b08362e25ff30c88dad9b4013ac03c3f692e230c677f12b501e0122f95bcb1378de75a229aa7d1cf585cfccf81e00d88596b44b3fc3f7)
(br 143
(pk 8 26 0x55e2c2bf15c765a7da65115046770cc64a1b6c47e910b7ee42ee7f9287502cb499971db7c5ec60bbd2b582f62545a47255adf68ee667b8b45c182b24941a01fb9f6c7842a263d3192ba1a3381a2afb54b86d824e33d2cb00bd66ee4732962bd018652b443f186b499d702890da7a486b165ad6338bcbd00a5df8b6821b5c0bdd96b2738cf4b3e410d2b1cb4efc1b63b3ff94ea152f45c87253f0fdee0d39689feb5e1031f6835a464f486d52e91253772f50d3d60d67d96c2650bd1e9f)
(br 133
(pk 7 19 0xf7171f4cb7b9e955fb2c4187accfef4f817f78edbf2dfd8e61b5e39d5226181ab153e757fc36f33689d339d4df6f0084f8b9c9aa4aafc806934fcd3edbf9f1628bb5bdc7d0367f88e563379945b4d7f019625eb7d9)
(br 135
(pk 8 32 0x29cccb4a4d2fa67554368cf6b3546ef9035628ec55c4b45e7d994ff157da3b0328a8dc174ebe526b11d4905ba7cafb55f60a2b1d30d638c36742e556ee928dcb5f28e7f154aad45d222f1948e82a7c6744c4ee1e6181af97d8659223dac2a518b6f1f21decd414e4d79190c5a79609f865998f66a754d2197fd125e80511112653d226cb0afacb4f0caa7a62c93a7d6b0eab49fa668dcb6749bfd6b61ede0d233e651b4ab638bc32a3867f91ddca9e93a8bef81a95bff94bd224268b3517e7c33836a8c382e18c3f59175f42b7a45a33f021956d33aaa7e72950ab947ea7c068cf7d6b0ca2b44a615df19069930c3e533b1d83f274b465eb4120794185b4f8da11c0d9f61eb5bfcf651516069ffd85ac50da991ad6810333a99bed9fb17ca5)
(pk 9 45 0x67ceb8272a5d1243053d95c99efb5fa4a1c89c50da4cddc0da2796a82fa4e33d25a51b81a4a4d543657a7ca7d56df70206b9e89beb24711eaad82d95e7d08a08cfd2473a273e330cf0d29f7f0fc1a72c899f11dcae069ff58e53f44a89bbb7ddb39e949f0c83bf047d9cfca755a85b4899d53e7e062dd13951c88b640d435bc197ad669f37b86df356fdc40d1b419eaaf44e4b890103b4f86d5a4c31959a4a7d5c0dbeb9d225eb8796590836d472da97a6933d88ef5ab905c82817d1b081461d3921aae88b81069a6d1eb445228f0e233a9ec360a5717bfdc6888eddc47033468deae7c8dc04f4874a3b51055d0ca6cf9ce3a546248dd7acb0dbf6226a899caaacf9fcdfee09919c88e934beb9d1781a0ac86d30d12b4d3e8896ce523fb48827e9f11c167c0f3f1f71ba248219aa81aa27eae1c91a4ed2c5516fc028952e39cbd4316982910595c8450cc75804bd7b81ade5a504477b96c677d8d9cf499d6f90d33009bd073e14b4a9ff5b860e7a6065b49a1c3aaa15e5912ae461ffb8e603e189df58666528826ee772b82a9b8655c90ffec02aa3e169df0f9fa1c672f4ddc8deb3d2137daa955fd4f95))))))
(br 166
(pk 9 34 0x2ac726a93635378e43cc085d87a4d547dfb6fceab20cab39cddc51631f473c76cfa6be4fe4d51591553dbd5ad4da86ac67f7da27d6935e5721a22b1f93ec4c9b0b1ae1e259923eed65e513967fcc0ba6c73b876b099118b37767de6a7cdee53ffb87e3e2a05ec76b3b47eab4581a6c2ef7613fad11a6c89e507c2c2ee1a2d440d349e15751695937622db5927ecc09bd9f47144739da338fa2a2f4df11bfe5242ffe6137ac617035f21b47e39ccb72f317b7e76a6d9f157fef9be8b91431c48257f4d697bbed478eced6f5bf7f9dc9bdf1f531c3f7d91e889130233a3bf9220ba44d7c4ad27688fc37771f0bc3b8fad857a609516589f5a48cd7959448ed02473d1691f2d94fd14316d49990171d8be9f1fb7dfeb48aefe78f4cddedc2a7bdb8e753b59969301024777e93f4cc752e6eeb712e01055ae2d8a5ac6c3bbec75b5893bd1ce3b5ab9fc1f4acfd160a4defa8830e749b27dbdc0f8a1)
(br 173
(br 143
(pk 7 22 0xae752da4d255bf47632a6531effaacdfd9136ae39d4d69b580cae3e592397acfa8a24ed15498e73774761b7f8cad66506d64ca067e1b4670ff7e6181a7bb9c7a749c70ccf63987ab7577f81807dc1ff2b3ecb9987e4132bb43b4fc331543c0fe0dbae753e27d0c72d3e5e7accf9977a2daf42b1653e89030c70cd332f5168e940a29a555da56e25d6b2d60c739d4ddd3363)
(br 141
(pk 5 19 0x67414d833f01efd1b81a238f8059f5accfd909be4ed6f5356d61e8b)
(br 139
(pk 8 31 0x70228adac91d332f46a15eb3b5c324f2c2637da405e5230ef6e0dd46a071d8999ce9bb587c0dc4aabcc4badd6915204335ac8eae0da8d30e041a2544559f7532355b84cbd7e96296e16e1ad2060eeefab59c8e762addefa62dc19d4331ce461b4c8b59ceddc3babd59bd1b98676a639ec36727e6a1b487956540d00b2cabf5b7e2b81ef4e7180f865eaaa249772382aca50b72bb7b053769004e500cd82d0e755adc31d43ea67e41430fd0f592c1a596195afd674aa9e3a1d6ef595f7a0cd439756ee2bee395bffc1eeddabf4905188f7a1b1edbb87ef343a3b0a4763e23b0675572ad1dda49102cfd1c476ae2ba31edc96e331ec2a51020686807041e2a151f07f3e44e59bb80c4cbd5b9bc2a8f4c4a6b6b0af0c35e5ff63)
(pk 9 31 0xe42e3f47643c475631926f72a5e9eede8918c6d878b79f3d69e5a51c6f3d0bcae3e825a376f46ff79a39d634d72232799f3020b6ed528a694331e87b1ddac032ada7dd3a53e70f95540d00b2cbd1e916d77e2dc9fee5b48ad2015515b2cc32f49b9f6f4545e72646f1f8f853e738ce7df2559f85dbd055358e0695756c9563f159adfa66768adbd45854bd8a13659ed54b68ed0e70cde518ed0e15e6754a2772d90e146f60476efc579a3e8cda43d2048d8a7b1ddbd2b83394a23bb4dac998f8e5a9bfb26ee4edb4413da44bd3193d286d43be4ed0b8de633f2db878fae0401dfa1a3d25ede93aa28effc632bbd65eb8682769bb8cecf8e74d1947602a0818cd96f498f455d40f912dedac56cb5a41d61e3a9fb1a4c0b6a1f834147bb1ad6a7c0bbd8ed0d592f554186d7c85c7affc29b))))
(br 180
(br 161
(pk 7 32 0x4b5563b2eda828ed333b48791cc35aca712f5a48cf4f9278617297de94dbb8653f45ac4b5b78df87a6e7c8ef09123ea45eb3799f3f70dbd617ca68de9e05f37f028e7351afc8bcde32917546f9a0be23f8ca379fff99f3fc8a02a491bfc0219a24ca23b72f51d9dacb0b96948efcb1c28b279bb8bd5a415fc0cf7a39f8a1)
(br 160
(pk 8 36 0x2332b81458a86754ed6fd36de85ff6253f379454933e232461df6c63f44db94d4bfb8bd7502c5dfef92d6c3dbd4d85c8e8ddee7b5b40ced00ad1d4fa5b41da5de3e112273922953c75a21f36b05b96a8aa49d4a744aa65205cef1118eeb7092de089e0e9df1a5112992f0caae2254f3789ea2addee171f81be5fe40a4b08fa750a5527bf863a64682328fa1d1dcfeddcc27fbacd268ad450e5eb86aa7f37745a2645)
(br 182
(pk 2 1 0x24521)
(br 141
(pk 5 14 0x7fbd1d68682c8eb5a158aabe4ed1567cfeff)
(br 158
(pk 5 15 0x2ad8fcacdafb4eaf949249f97a171537a88bc8e9b)
(br 202
(pk 7 23 0xaa4f11bada2758c654a92e2f9128ea34122bdba9da4ab0e75025bfc65ab8282d0eb9dc5127a844fa5c4a4f5e8654646b958d5516b10ca15043a4769e65a9ad28432efd2887a6b595d57812af10abb5362990a5f4ed6fc3ab5aaa505de8b163f90b8c6f74d9da421d3f3aad10e1)
(br 171
(pk 5 15 0x2d630b54de86a0a663f4d85d846503b9edba2dc58a5a4f5342a20949)
(br 176
(pk 7 24 0xa95657e4e98694427d23f4348d32be42e9b4929a38aeb69efc74593c12b6bdbecdeee3511f46f0b0036d32874b58b8afbf16a798128a1593c3a9d09d6326d0e1e53e183a329dd2418a65a57551084b516fcb76f062bbd963c3476ea5b416515c36bf3da9bc704b1f42ef951c209f2a2f55497b9453d875eb2a9f85df28ec26c209a5d9f)
(pk 9 25 0x33b8a5323ada6395f9264bbc67b8ead298fcca17a117b6b4a237a6125acfa0e9dd24bd4e85c4fa660a928ed36408ee0917a0cd6a117b6d8705cb5a768855fdad25d59f2880b45297a408256be20e8bd4afe12e87b729fc806b787517c8fa5c348bc73d094fd6bf723db412cb5f10b897e44a3a5bea10f3e532b2df2422f823fc3a2ccb197368c632af50d6127a49d5367b865b58fa871ea49fc7bc21f889176f5ecbd42494f18cfe4f5523a4b7afb37b947ae1cd886882f4bc41ab84729b1ad6757e95715c2817ed4d832a5a27f05682f73a9fdfa5afd2fa9b5357715109f9b08a6944fa35fa4a62b6f42e7f4d8198dfa48de2d5c17b596b5a842bf10cc8e5a1953a3ea6f143184d2a45f2251d5ac4bc53c5ad5c85cedb82526d20333d95d8d294d0b7a3f12dbe8165557c52375144ab7d1df4b861e9557ade8fc810a5ac9f128e9ee9e1712fca4b082697)))))))))
(pk 8 25 0xad68d68259f7f9bc655102cde8885dbf5893d16ded92ce11dc32c8a59ab28a1084cafe35e23f8cae292b4a45211fffc64e455ee630a08d6be4ed6f59f1dcdefb194c89a6d6ae0691323e9ec8dc65723b8e709f42392f0ca07c08e53ced7dac8c506f483299cf8474d6bf301d58de72423285713dd65fc573c715c65d7f4cd796d3b826df311bfbfed0ef31c9e1de8bf49e3a2dc8e4568b4329bb4e38a67d458ab23bae70b690895b3d338e8880414ed3f8a2a78e76a945e95c43115cef1c9e2e352efd2e1a256b0e3a55ac17477c8fcbd7f8267590ac8e39945e44f0e98062e164594d696197a013215910b7de7f7fa22b2010bf0a4f6a70daf1f)))))
(br 68
(br 159
(br 135
(pk 9 38 0xd4a638e1b1b393da89f24a67321899f773ac4aa170104cd6e924d5af1efcb1973682e0186974170125c0a9375e2baab34aebd64b022bb38e6745035695addddf6b9c6ce4e335e0661ac766d3ec5cfcaa3f195ddd6316f583b9f84e440a7d986328982f4cfa0fdbe39a2d73bd74d752562b590bed9b4bd0b8049e4307867108ba25eb1949e07c440791754f4bd622cca4f2f562f5215ae1af91f596013ec5d5c49570393d12a24a0acb321fb7c916ade0bf0c2a9f8c829585df6915adc596e19bce1835621655151948b7c020783482deb217d81a5e274653a908a7a4e8a92e04cfc58043696bb17a9bec322d0c17fb065cfa4464c37ae5a3b05dfcb43ff587ff2e1a386fb52f44f3b89bd63f4495c05cf8155d123b96b6afe2cf79904cae3f6bce50c9fb78fb0bdddc305b90bc268b65bd6fb2ab7deb76ce4254869f9e97cac737c34b09f62f7a87e4b947d952d784f4a8a3b3f8b9242fa6131fb95eb0bb860b65828d87f8a11a9fc91da537770c1f17444f5b58956b7da954b5251c4772a8b3e4a1f957f9969f)
(br 101
(pk 6 24 0x2c51213658eb37762a9f2d177d4f30b1d7eeafaff0da3f4599f19d12fbc2588c3c2fe3452d35e0b09ac4565ea2597540ad4c21b5eb111334265c36fc7f2a23d1)
(br 139
(pk 8 27 0xfa7c64ad1122ceb7100f447ec66a94fa2d55c6246a1b629c91c8ae752e6bc861d66bd4f8594f83473828debd289bc940e474e4b30caaa68686d5a6cb7c672dbf394bdf703e725ba7c0ffdc5b7c56891300f6f3fd86f7e18de3d354732186d48b7e39dee0214fc37efd6350eb1b395c71b39113996c650d45b890d6f6fc57f7244ae3aa6ee39c02398b8cb67e45a18ddc75c48aea7c286bcac6b19390ada86c6be37435bf06dbca7dbbbdc02890fd2e051f68d9ce6a016fa2d122623faf3e4494bf2bdd968687e425b44bb6725192d70c36d3ee20a927f2a01e6ae19195d4b81a3acad1135e39c140132720d90d31d63ad26181ae2367cf9572d7397a39b7ef72a89bd66ee67)
(pk 9 34 0x64477a86c16995ccfe1fb58ef59ea7e23992c89a231622d3da9af0580596f92d27c986d6ed9d126adf435ca258b128348b1b544fbb2459f8cb784c8ef5a7ce511cfdfe892b8cac82c4fa7cac3206c2477f0f585d3ec2a20723a45f22bb11780d22ec58648474f397d6cb0997ab15a16b86c595c0ea2f91ce9acb15f11bd850d031fac4aef5a4524645fbf0d48edef7e184af523facd7804bd2da259f3dc4d96e2f91799c7dd3f54549a7177151cdace62e37770d8ace19f856d796363804e1c887ef5a199f151b38e6c2920a72f7aa06d6fd3e0dbeeb2011fb3e86ac74923c480b557a70c1b885705f72d603ee70eb03ce6c52bd33ec146545bee05116fc56aa895972ac4191325c62fcccfb7d0d7d938d44cf8a9ea2b6225b1cb12f0ad1a7c5b3f2c59686b3a17b2cd619c15ca0b0aa5271ac75a67c02cbc2e186770d16c2013ec4c18acfb06915b86ff1fc916bb148834abe86692e1a3a1))))
(br 166
(pk 9 34 0x1186a7cac0d3f94f9509ac4438b22ce73fea5ae202be4ed44f16284c0c7770d4d340d4915230fad61753e476f96b53ef08f53f1dacfa9f1fa7b7a7a9c8301e11d5a9f6def12d6f0ce27f1459fc0ffe589782e0a09e25c1f4cd7a229a012352ee38578b556f4739fc6b03aebd9f7f8fcb403e62f21b2cc3c30982fdc8b7b9fa55d4c02fdc44266f4ac18130acb0b8ad0c0794d5f36922458dbdce72231229ff7e18b42c4589b4c916445a7cb4368ce0b2186d9676bf80d9f87225b5a4a9ebee315ac861b458294fe582c8b1912e1b7d8c73e1976b14fb065a8e2d9f60cfc8901427261968bc1ac40d0584dc31599784f98ed16a7c2be50da3f7d996fb619217d13e5bede310fd1c54de8a990ee2b1cc47e52181762098f8040b85a25738ca97e741f98e6f6883ff66fc896cf77ca7889736b2223316278168c6fd433a98670b1927a4e7c1f628551b7da94cb462072d8fdc36ee35168fbf9ea1f7dbdc67fc222afea23c8913bd21a2cf753ec509b7bc30f5067745b154e4813a63e5cef770dfeb41f0a0b0e39dc2e5389459901a2af73f3ddca8687f09eb45096b1ad3058a84dc37bf163)
(br 187
(br 154
(pk 8 29 0xd3030d4ffbd1de627c6fa4be98c4739af7e9510cae62565dc5b460ab49c08ed4237e7cfd26501d5ca7127020c1f2a0db3bf9697230d9f0bacf98a21757032797a6f632cd2e318bc73908c76923392db3994a6731ffcd13e3c59c391054028e6f6f59f7d9cbf48caff03055a565df2cb490fabed5ce3e875bd448fc73d3274ed0ba2dbe7984b0552eff512d93c0e0623b788e49fc637277)
(br 186
(br 155
(pk 8 26 0x1ebb9ce54f5a4bd2d82d8b3feef316963d8b7e5ec5973b0c8d1b406e2137abb8fec632a79ac9ce7b84d1a27d69422b3ed629c63de2dcaf5b7a4e30da7f1515b78b4f29c9f9ee0a153b98c568962ac938f7cb4fc9c376962e181bd6cb159865e9c307a441665bb5f21503d08045a6187feab25e93cff4fa38ed239ed6b11d5d64bd4cd1aa5c8bdf62a240ce4b49688c6ca7c2c9f01f0c140acf818fdbd0097a3ad22e18f994ee376770c2a39bed9f47053d454ac7382b631b3b402d49104c545e95d3e0780512f59f6cfc5bcc16b12f)
(pk 8 33 0x5af86c305ca8577cb62b11cbd258c631b7d804b14f6fc0d37a636f05d167e3dc5d247edfe07d4f531d58021b72829a91c5e8fbecea0c6303fea542606b7ae04ed0bad1f5fe3d56b636f87c027691df62bf20cb5722996b58acbd1f4739dab10cc2ef9492d48a46ffc26f9a86c2ec29148f9f1eac3658ad221346eb48bc0d4c75aced1fb0b7e5a1598c6c39ef88ce71f41f921863f121f7fc146542318cb8a4491c7323051cefb3948a328eec50d8396be27f00fecf73aad28b30bf80f0703329690ab111c7f8dfb88efe9e11f3e077b82cbc0b038f88f247f23d58c27f229efea0df111bc717e847af3287c459951dad9))
(pk 9 26 0x2d60b18cee177e9068b72a5cc0ac9646cfe06ec8a8ca121cedc639098ca3e1cfc44a075adbee2b21b45da4b3fe914b4a16299f1fcd5f29e0d92b2c0d69458cfa54f33fc4f9b11a2bcdfec832fbef925eecfe11548a7112994fec6629fd4da4fff128fe8e720e67dee3f194cfa5155898c62473fa109fef1da2a8b5e957e31d2e3e14f7095aa4dc82d183a468b1ce176290ad61f0d8d425682adef0dee2785817fa5e605ef9626a0b53e134585dfa4e706eca8ad20391446f687c87d42d7eb6904aac657e90337c973f49ca8b0a451ddbe0e3fbdb0f22d3d247258a39e625ed66f995852293d185a58d6b46013fa4a12d271cc322c18f88cf54727a89ecc0ad67f01c1a4e58948428357eb25b3e39c1622f19fc3bc8ad9ea1f497e978c9c60fbf48338ef300c480a956be20977e94aa291414f69289c557)))
(br 173
(pk 9 37 0x4cd73b4505b2dddd220690d16c6e19c36a6f4e7073f2a9f0595dbc2a73b4fbd23da9f70c268b0343395869eb3ff5050676929cd1cbd6cb2f418cf99d3a458c5c3055a4ed5503f33d5e66ee0aa2b487d8ae190c36a7c73a68a9a8b9bd31828a9bbff8d5c3df8a61f99d58c78493071229e0b643f91468a1705f7e841353e6f6f414aa947381a893777f87cd535647edf86f7a80bb6743486aa134f10e2c058342ebd09517ea45b7aaa6b143e6a17cf889635ad16cf99f6f0fa69ae106c0dca0b80f9886e5a9fe1916aab494d8d961b477057f916e542188f9a95f70fcc865ee37acad3e6e04f6556a49b19d142e1f3a848956303d113a919af39772f4550af0d8c868b574d275641639c31b0c54d4ea6719224fc9e6f0a80fa81c7b3b6ac4345c1a4524ca6d2d8bad2cf92a8a6615f73b58a4345828c40d0a38c63182d5c2b6f008e455569457f1829ce8981e1fa34898ab61ffac13432f47ad8f3e0d8abf0a3190deaae0bb485753f539ccfa3931dda5329b7d91bffc5eb8688a44147c255733f4e2c17f4c76a3917690f9c9560c14c81488b1b7717a6f645127b37184ba37bd8a7b436011d463aade9bb9bc2bc76a65)
(br 158
(pk 5 14 0x2c528169fdeb0a1a3f6f30bb4a7d7a71923b624c22621e2e2a9142a8e2f)
(br 155
(br 186
(pk 8 24 0xf74ff53951cbd631f9bc6b1635cf9afed2013b46a54d7e4f9969170c168c7f7ba9f67dbd45f99e78a52e47352f59b544af1204fdc16cf97a91236291ce72c48edf82cfee2c53b4568913e8409b8e3acde893533e57f6205bf713f90a344f4bbbe54454b58a6af30a13beeb69fc27ecb816590819a98cfa0acbd7d9fe9f0eb8b025b1997afc8e6f4ed3398b6b11c04065ade9dacf9bd69f322e6fa5562852c719c9775134526d9d96b34ad65e908044d9b4a7f8631a9f0590ad64715911f6ed1f8cc79c67596b14ed2bc49945ea44b9c4c13cda5762bd67ac2c02b1247cd16892f)
(pk 8 26 0xf77d84c65f59e8b114ac2b01004a9dade91162ca7d0cbd449114fc7ac45798a857c7862d7115f28903a4dc418c7878f38fd625c8885a2d3cf50fed2fe389580b2b7c9fcc37b8ac4544805bd2f5eb21978c635b0f79ad66f7ed164f7cd71975ee1b9d15009c34f1fefc88a2d12fb5a47e855ce51c72b658185e02e194f8585e7718cfe422b67d1d642722459d648ff9a82afed23a5a5ee096a5dfedea4cb58c1331a5ddeb1f8c0b9d42628c5ca6b878e53d9fc8e5a6f0081ac5eb1d514f0eb098c4e2d48e0636704ed255fb2c542b8a813c7e6357dfc85c65a58c328391cf66f3f8738cafb2adfab85))
(br 161
(pk 7 23 0xf73d4dee196273b5615a45e921f489f1adfa58a46e75856b0667dfcd50d5a45e92ff05dcab17dbd7ef4cf7e18d4ce1977a27fbe8fd87d3e065a7132280fcc1bbfae5a13dd0c194ddfde2b18bd52281cfecda896095bebcc9ee74862c37e7c8dfa545878c56b03ac5ea45fbbcd1c2f4f5994e5dc1993e970ca263ae2194df446ff91bdee471fada8133e3f195f6a7d085)
(br 198
(pk 6 22 0xfd0b7ab5e62db59bd914de7b35516fc888d6e187f37d46e13513288428301dfca7ed2a5c73885478866ff377)
(br 178
(pk 3 4 0x3f7d8ca4735)
(br 202
(pk 6 20 0x1eea7d1142aa3f3edb148ae1b7a034cb67c863f42b10b4494c05e66f5bc266f53c8893e2c91536bea51c227f1)
(pk 9 30 0x3dcce8051825a24f6f7903bd88994566f7c86547fb216f4de6304ccb6b37a172f3953a556107119cb37d3ac32a6fa13910ebee5a5eb7e47c3c13e84ee004bd57924890a2221a7c7584d1ba24de12c4749e182e096d4180cdea19147bd37c8afbd2382ced0990cf66f48b869e319ca42653b456896b7c85e9716ba6ddd9f188a5cdc601154597ad5eef1c62e7524814458a0b2d2b81f88328ccf918dab866f9be8d70f05fdd24a5c67470a7cca56de84cd152287580a451665b1b866f27a308e8fcc911787e650556b196b430cb9623b79dc61951f0c93f1c8b4f26fa622317fc9967d2663f67e48b6373ef882b5a151718c05bd22312cb01a1a2dc50954de25d8bea371f462f1c9f4471c02debd6e2f72f45eee370cde4f21a2425c9e6ff323592c432270396f6ae3181a8a2c6746ee24f44aaa98fa6f70c4fa970c7e43f6a12c6370cf74f18b2d228ca658258ee463e8c522b894f0f42ddc618c6e19862399417b1ef416196a802893f10e7caa63a265b7737b166f5715f88ae6271924f099afbefa83f0b91ced151ad555c0e6f7bb86a5dc4d5f2fe3ddc47584d169285c3059176b2d633b486529979b8cde314973a4df4f38d1b5ff)))))))))))
(br 83
(pk 0 0 0x0)
(br 54
(br 159
(pk 9 33 0x472b03c6cf542b068c7c080db18753565116ab0c135acb1cd1d93d85c5bf7ca4436909bc8603699c941a5bfdf0eac744bcd444beef590db22f2cac7328276b4913cf5a24ce8e7be106df9309f681a2b3388f96869f1eb099cd226aeee3d0dac9af19c6f2b2181eb598df2b9d248fc32a8672b01163bd60f01a75aa9ece50b14f961a398ae8621a248e7d0c91c866bc16de30e49ca148972e1a45bf7bae73f0fe2c338ed34ae18667f387ea88acb3775535f74917a1ab5a24ae32910581e0ce89f70674beb03d9661a445e92726a7a69f224894316a265a38846d3d65ef0203b1155f527ebf27cf129f6f04733b1867f90afd63a891acb09095d8871df2c66bc2bf589869acb391b383490c6ade925b1cc36a448512f72d6f5a24d78de1a4329597a7bbd2c29239f906692f7612f5a9ca0d2f72e318d84cf4f9eb379aefc06aa9f8b1aaf73d239a25226f70e1a53e5e2f4d584b6b121887eb3d671d5c67316e24a7c62c33837eeba3b815e9588348ad96f92da24865d914d10c34892f10fd79c974850d7b9bbaebd96728545923125b398898b488ac86739b4458dc4417a9d3e17fca1b4b9cab24af743786279f)
(br 173
(br 154
(pk 7 25 0x4ddd42f58bf0f91a1c56f9458ffd46f65bd694f54e81c6fab26ffc12f0e4aff23055bf989ef5b7a2b3b5e76422d0cdd126cbcf326fd51c9b3cd2d53d4f4cfa9f720e9ee1f45c48ce1b48943ccb5723beeeff1dad789709717e0a5387039c9657a1f7f86d6f3d564bd0e9d40e8e67cea4247a265)
(br 194
(pk 8 20 0x1159ee650cb36a206ab4a06ba5b7ca1aab4d4f0caea15b2d0d1940c061b25f742252d26576aa9c3211977a7ac560167d1bbe43321c20374f8c3f73e77a4337bc32dfa8fc00959af061f6318dee9b0703f9b26f7a6fe9f008be44bd3b51115c480dea7aa1659eade8898caa9ba7d1d99ff770d1c6191d693b5bd0669488ad86d6fc88c4ae87a4336348d5fb8e073f8b0866c8781a01c1e65514d05b951170c32bb5f245ef645)
(br 186
(pk 8 28 0x6fe5f7f56137ac6a27afe456033f629ea031b615162bc60a4e81e1c6f4373e4d96c5fb14560725ced3dde6f19ea164f21a7cbb5621fd6d2ff0ee3e3dd4fe1159cb0d5d3b53619b7e8edfe7d2d6a20755bfc154fcd036fac596b3796ffe3f37b84e1fad9225eb228477ee9e07ae744805e32170c7ef37c9bc4fde80ff5a44162b3b528de83251e3a562a34dddc33dfd56b0cdfec676a8aac891f2897b16468380e8c369ea84ca44899e7d8d1644cd2f186aa48b3642a7c32fab86f747)
(pk 9 30 0x48a3d1502464a06a277d17ec57775e8bd6bc737e91fad36e1f1e885ee3f3966ca7ea8dfa517a84ea619af15899fec60ca0d228fcc6e425dfa5f2fb4a7daf00bd603471f9bcb39629f4bb87487aa4098c6d691cded1e87cc50dcd0a058ad6690fbc672078966a18d4de4f3b5652290857847b5fa4d7897328d5ea1fa19b1e87fc729f3d4df364f0f8f644435ba63b14d47ab59c91cb6f909804ed7fa451eab59f4b0b7e130098d0dd0eb31aab7719f255e98cde063f8b13d169a76bd6cbde8096ab0898cabd659bced04fcc1bf96f5eb5a44f4333f16195bb8548c447e91ae7c286ce7868909e868bd37ea07559bf4db0a104c7cb4994427a37865f580512cb159da474af744435e5e1922cbb9c0fb3e9e1471c744243da4c6abf224947e239287cca70c3e6f1faed5bdc0ec26313c28b8c7ae45bfa91c758f43e889c8fc910347643238fd3cceb810525039dbf221a9f059a23a69bdbb91223cd5d55b86420ae505c8a77))))
(pk 8 26 0x2750fd58d0d0cc0e53cfb082804fe6f4771ad45c327f1386ed19155aad1ebbd26903973ad6143456768d727e405b0b509a2c0e33bcec9554fa396b238c9da1f45ac978619ea6f1599dc33b436a3cd83bb5ff22d85c7dce32280a0d6b5322fd4b59596b89592ce7ccfa2e450479a46e59b3959911bf86769f82bc2f529b1a6dc56c0eecfcd83d574791227dc8d75e889ee7e30cae567b91dbd2d4911e246bc1f8915b199051ea47cb159367ee2164887ec64367c14e58880807fb91c7fc3017dca65e3e9fd25444cfb54f8cb898643c866365b3e4da3ad88eed0cc5a1)))
(br 135
(br 204
(pk 8 24 0x1ac82512a0da04d4fc3af909ad6b101e13aa1f8ca64f96ff0c5a92846181e8e09a2c0f07ca8b8cff0d22aa0784f2c01f3ee3548642cb0da0a826bcaa54de338caf421a61710952520f9ad26a530a5a4c88115ed2725332479111d3bbe42328b2d51251f9bdcacb3f8a8be9b117ad5542e4719466924ccc32bad22f3548922860e3b591d542e3e46e87194d48e173d9cbd790cb59ce0a62a7447e18ca4b2c269f196de3f4f)
(pk 9 32 0xf65be5eb4135ffa9ca2efb4f38e8b9d3d69e13e6a1727b92cbbc39c5bb88c0fca89b55f7c55127b0fa8b86b5d3e39d8a7ce58ae5e2c55d1cd42b74570a35170ae2b4fb2c8d2f19a85dc8726bb9c82477f16c6760b7729f4f6bc4483c1948a9953f65a9faa557165a9f7c8e19dce38b9bb8770fb14dde093d8be98b4cb8c0360ae77da3ac9f1653ecb5e85b2aaa5e9239f27be44c1206b4c7c1f6e335fbdbe465c31ce35872788d2ae26d37735e53c521fd61cc4fbb8103cb052239cb1e890d0deee1bc7d8a7f3772388e5c6bd3da3b90624b4fcaa8e43eb5ae729f6eed78bd172472c6ee73eb20854d79f9c77c82b2c2e7778b3258a7e478653338d96b4b14f6a1cc5913980925873278c73bbee5224a0a258705d08994f9f2de3f4f98e02e9b866ee8b050b885542e92ae32e9ff9395bc8933feb30dca4353e4777745ae7053f2c53c5391278cacb131b))
(br 139
(pk 8 28 0x4b0d8b1cd440cd14f4b810348683c8efb795110cc6f0ebb4e7c5b30cde475e98789cb2201eae863776bc16cb07ecf86d48f28b6c37ac8452718669272aac851c1bc27b87fcb0d033cfa4b94c3435eb46effe048b659bb81a5e95c8c17d271866c28686d6fa7ca7d4453f9fcb196b2df43795c5bc335ce91239bf3fe18e548bed3d215f9c74369f5ce72b3ebd30ea8f48e68b1cdce6a4344a1d965b394856935556f9290ee4879f16cbd9113027ca0acb0d6674f4bdda8b62cf7e18d61a35a7d2486bfaa950f7338d63857f05c5f6f2b2d840c3303d0d397d60b489fc6eee1e7d541d7eef487e860697a67)
(br 109
(pk 4 7 0x25f3cfa2d45f22a6acb)
(br 143
(pk 8 29 0xd96219b1fdc4bbea20694f8ce54b1b9c828b2f2ebd9d0ce7b57d3ab8167d63a89ac0d7cb04fc2e4585cf5b7eecee55a5ee172d958684a7e869e93453d90d9617618ddc7bf7e185fd40f038ce0b3a29af2c72dc0962f4a2296bafac3d8a4a1b545cae199f82199bba9f48a39ca06ac708bd45a4dbf48bfc777ad8a8681a198ab8724a7ce184abd6599c74d77dcfb4a90f222f648bc2a2e2605209fb2cf4a9f0aec370d228b05a9f3d78342688abaa3ea60494bb1bad630f083)
(pk 8 31 0x1a78bb7ea7dfeb9ce57a50d449ddc26f32114868b67d8672835117dd45c08fe1b252a1d1796096b6a075a9b0d114953c6185ad282a7dc0a38bd53ede3dc542a8bdf4cd27cc16278a898a7e0da42e368f767f956b3f9a91d2565bf0bf0c2d05fde681e15dfad6278d94fda4bd03353382ee5449bc67355b0ac88a70dcb38bb80d2cf0dfee51dc5e07ae714fb796958fee7a91f329feee1b209c767cb9eebe2c3d151705fac45fb9c83481aa7d623394f8eabebfc062653e2e32e9f7f4905daac70ce066b6bc23df9788de4f1791c0d250bfc8094360b3fb0df6d367ce59116bed7bb7e579b07cc8691fd60694f8b8b9d86898b10d8239c7d19c6416b9cfe91244abed7ac2e06a1ed241921cc1e5b03353f))))))))))))),
(br 135
(br 136
(br 155
(pk 7 22 0x1760b65035b9663603ea84e6c32ef8e9b1dc30e99b1adbebd0ca8786d1af15a3b0da822a130aef97b4f965599cbbe74fb8936fd57677021b563b890cb2c138d897a1303d9f8f298142bbb1cc26f753e2a37f64cc18e2bbeaa7e11f542af8beaa2f833278f37)
(pk 9 31 0xc9f0ccbea73a40f53ee4ae9b86dfe5d80d69e54ddafbe187be38e57488ceb7825e6b89b8635eec3697cae53b78f35c26017f9d2929bbdee8e55f35d761b6fa3b06f503d7402e1a6e13a22b0df72badea7dae6184ca813ab1eea9fed668f44b0fb5d25c37b94a3b07366f9aeb12049a49d1ac65293f81e9170c028ec56cfb95741a1e03bca562a5faa2dcbea7d367491f77ec878ce5749aa8b581b96b9ca5f1886d7fb16aef9446debd7a6fa3c2609fbb86a7ce95da6d6e4e8c51d8d67f7fa6ed704ae8535cc852b5b90a6d77537497b8749b2a94a3b6bac56b387d9eca35dcc3accb1fd426920c72f5069293996b2f49d23b70bd72baaa3688f5dacd4952cd73a6e012f51ec3d7ca701dd5ba9925ae93bb6114771ce1fb0180eeca7035f3591d97dea643989d068ec28b92bf12ea7caef55a67cb5b7d7ce38c3a76bf2d776f1c36460f91a6e1b53825774d742e8f2effc39b4ad6f1805262b5ac55516aa9911a6e014da3d5456b5aecca539fdafd8a1b0559555376b9cd6e7e3eeec5ec3c670da5ebfcb4beb5f1))
(br 111
(br 155
(pk 8 22 0x3f48311d83727719e706aa19dd9e7896130bc7365aa84dd25565850ee73690bd723e556a04eed96fb4996ab8cd56e3617a37fe23b4783aa97a1b47e43d4fb95f69e1f9692a32cb030cd59b8abffbe2bb7c73e762ad213033a437ea02776b9dea5719c5f372d3be5a1b6ab8158e5e9aa3b659c8cfeb4104ce7863d775d3e65cd826d7a671b39493b4aaacec5961977d370dae932c6474cd9c9fa3c2db101dd7f62c66c07e5bfccb1b6f975ad2ff6fbb3ac7f5a6e2f4d786fb32cfd6765a60993c133d53fec5e8f5513c6d17b36f3f1)
(br 143
(pk 8 28 0x645bfab0a971f4e94de981c6b0fb7cae2b836912f947e5e968fb9627d878bf1e3e58f9e3a4c1ccbf185ee87e1fb9c8703d66f58974dc6b2b91add74248f3abbbb86d71f53700bec2f8a01d9deea183e5e3d473bb6b07d744c755ac3a3a44cb47d4695d2bf73a365bb94b4860a078eee1a9f62acd1efb0b8e6f5aeb4f11d899672505856e515eb3abc6c549dda6617b28d7db40df4811f46b46eab039d524b92c12dbe7a8bccbfbd71efde278e87d761455a7e2dc3c3585c3b265aeeb186f7b0f0e9d4878246b5d61f5d81c7efb4d21eb4df8e38c7b1d4946e870987cbdc23daeb7c26d72f4283)
(br 125
(pk 7 20 0x155a40d56310a8f987b0cfbb5ad2692ca3a7a4fbb10ac767faaba932694760652f6b07c8e99623a79e1cba7396646f1d0e33db86cf5aea4b951e9e53f12c4f9b8ba8cc8728d6b49a7f51681c9e570fbed76b5aa9fc9a43a17bacf501fad4f87dc359a3c62823f4765995df)
(pk 9 32 0x29f2c70669371a60eed690f9cb8a660d2f25eba1bea3c03d786b2c8689f627257f53d635e7002136e30fa668f2c58686dd38ff8c31c96f775dfe5a6a39b3019c8346b0fad384f5037660fd63558d3ff6aa9bb596b01963b0faecaaabadf2a96b2d7768ec734906028f157d408b370b2d88f4d5022835e80f8ead60d1e398d60456179fec0639b7d763596bbaa6d488a267abf8f524ee8ee8fb2a6e3ac9a5e39025acbd58a6e923ace8bf65963b0d7667f3d6d204aba2281f113cbbe209ff1729f0d68f7ac5cb7352f7ec55ff4e1e30cc1701baa7c0d65a0add6939b58740e1f7ac6d1eb58a78bd4f9bed4b299417196eb0ca6a897ce89ee90e77cdfa64e9ac6f834774e9b9ea3a53d69ff01d7bdf476ff09ad21b3a43e19dd80debe730b2c6be3dfe2b74bb1b46fd970f3d7ec6f073f96f284dc74262ee18970ccc33780cca314937ffd75f62a5a070a43aed748cc9763287d12d73a3d6eba21be968d62acca88ae1a4f7c9d1cc024607494dc130cdd0d7d96539197d6395a56eb59c7cb26e3c8969b068e59b70c87bedbe74dd065399169510e0dfdfe187369e173f))))
(br 151
(pk 8 29 0x13a368c4f8cef39d29ba495c5d86c33975cd936ae9b8b9c3674fbb1164b25c9a5d262ccc592c5e1a3ab52d2878d6add7dcd8d69999f7ab54dc6a87a971199d691d55c12bb1ad53a53cf529bd436889ce572d78ecdafc6541188d7bacbed62f875468d39ca2a6eb4b5f9fcfbbb2690d8970346e3117a0a4aa968ca0e00e9e1ea73a797c122e3e82bbc673b2cc31f51ff774f1d52e99ed6328c525046d0ac5141f6e89f3ba9a304cda6eb33abd6b9cbe359fc3e831721a5e27da5765d61a09f68796b5dbd6b9c6b3d53c0c5f2f194571105765e18b5ddab44175d8d66a5403175d0a47ac70ac5e1acbf357a93c7d0cc815718aaaa8ac72982af557363a50f17b1d86d4dde74a5ad622a359a81c9c60a5d836f)
(br 106
(br 107
(pk 8 27 0x535ce07a22a2590dfe2b24cc9af0a4e386d82324343c919274904bacaa39e78687256cc30e0cdc2a6a433a537069651cb0d23ae39cf82ce991dd60cd4878664a33a6e9241253539cf9af3a52243036c71c9a8a9d247ba5d0a83d694dce667c5c4763217434d5663672344b79ca55c6b583cbb22196bc158f365947e9077652ecac4b8e61bb9c398ccf619ff0ca5634a25a49a8a8d66ecffac9272b4a4d9f21ae91cd76a4a03cda7975b7c826a254674b913e4b0ae9751c82640dcb)
(pk 8 27 0x6c84f382bfd6b350daf5745d2f66d66b1137eae596f7824445cb7d750e1b44b5ada813371a850557586b1d96869af03de7322eca81c116255040f192b2fa39741a01a15acf6671aed773e47617ac33d6c51c84d40d294359f4f098677ad242a8e8286a6d6223ae8d93c424b9f06dbb10a92ef9c4ae917aba927481a4287867334fbc7b28a9fd454edf434e9218541ef1824569b97acf8262a47745aeca52f1d758e7d6c2923581cbdb1c2a844214cf8e54d48888eee6c4560dcdc6a33dd26e26920a0c3513ff16203476a456c27f157fd942776074197a4ebfc8dea645ccfa1af553ede2c53701d98e57a2e92917f8ca8681a9b2eb0c5433059613d7))
(br 101
(br 109
(pk 8 30 0x3f38e498fc9d32b49ce30f8eb5cd45ebd28defa00a6907e6d44395f05a7396ac935141dc76ed84f39625ea30cd440ea30cc0e4e8973d6e49ea27e1cd35b84c33a72ca73ba9265406ba724f03c54bd588ce2335c91c8a9d5114dc6c2293c0a5f3f5daeaacba9a5efbbe274be4cd22ec5474ea749651f491f93a5717e881d6e4f558be6637097537f0da3d8562787d1d845ba92d75ce15b4507c8d4ee4df13c7dafa80c726b0d6bd5db0b7d261b49bf5b588d0e6bfe0f8a6d50e125eb1562398126b0d94c975b9c947d473be5318e0e709b580eff357be9348d6b5bd23d5c94ed63f3506357febf0746b5f2ecca9)
(pk 9 26 0x3c3d4d6e9c9ccbaf55a519773f6b5394c7cfe1cf7c536667e4975084f808acbd3d91dad7764d92485dce6cfdd4dc475e936d5eb59a1c47737739fc39a91a8e69b3d2432cabd0e9ebf67f0bdfbd77223b9b17aba92a49337233fa78ac521adac7d28ab3a63b9fd246b1e3a69b8ed89ea5743a8a9c7d23acc3a0123490dc6071aec7ec73ae6b887250e4d3765963b3f86b7281ef591d0e6a7fd9c4769bb29cabd01ff66b9f87f37137f7245256537f04506392a2e93724190874fe1b562c22b1503852d7fe0754945750e6a1df53d518283639f59213c0ed6df3aa1c3a0a9ba13d46aa7fc3394bf8e95ad771d8bbea52be2fad24e8750ea7052effadcfea2df29476bbc2476ff03a887dfa49d52753f86e99bf75254e2fd9a1df64647a1c67f5137e7295ceb34228ddcdc7da10a541524fec677239a2749ebbe9badc9eb597708a0d2ff05615d8da264d8abd5feb71dcb4dd9199))
(br 91
(pk 9 26 0x1540a933aa3b0daa7c816b84f7cb45f42a2bb299912fd8bf24aa25b7353f1a8487e2fefd385fea46a4aa8fcdc61f991dc266bc02cb1f248d7690be32f8ead5df25194901aaab44a3e79fd4bad25ea9b478d6f3c1725549f8eff29f59a446703863a1c6b511f8cdb8be1237d7cbc79d1cc229b57f375461e589d35a8bfcabbe6faf8bedf656289b2fb494c5a32d96ec53f75bcebb131c97d1acb5bbfdea575da45693d648bfec1349b5e70a7ecdbe5e13a6362abedceb85e992ca3223fa96825be1f2fd3428c79d657da317adc3e9bb5c36c5492102bd69aeccb3f1c8d9cdc69ba486d96d4a46ab5ec1563cdfbe61ad29ba4faa9f30f9b21e7f039685a8e9b804bd03944fd691f0ee640912e1b1f546ecdfd71aff88e1f5dfd86713046656d3a96e59caae1f26cd9dfe07e49faec3672e29490d9b997ae49ef997e3159be26a7d088d44d4ceafdd)
(pk 8 27 0x54a1f4844fb09fc653389fea27a6d1937f655394293d7cfb093ef5c4f04a6c7c315afbb59f74596cf9fca4be2b0ae67098bf514249839cb1dbfc8786d1091d55cb4faca17a9f2381f7c896b5acadf23c78fb5f7ab7c7ddd60f5cf1d6b1fba17e9f7ad1eb9dea07eecd9ea0aa6d5049b47194bb652e9a8bdea0693c87b7d54e75c946662adcfe06f54dd8803b590f350fa9d73a1c3a3582fd9777dbc073dd1ad04175c82be574991c0d0a9f3553c911835a337b5f2c120a0672a5dcebc70fa9d0e4af1aa99)))))))
(br 171
(br 140
(pk 8 27 0x2ed45bef7099ee8ec130ca16bba3c2e3f395be76902f76f61b27bc98c34a7d9efa68f0b9ed5e8a49b049377692a7d092b86a5d1eb26479d77192b14518a1d254ba3dbe07302751594daa4f14048d86674b869144fa6e52174381e2b510991da42a15f0ed60c4cad09d949af350959771dd91ad28f48a4bf497a3e23f50ad7c8d535f593a8276e6abb7e94dc5615827b8da0a43f7ce1cccfd27026b3f7d85f3f768932a077b8b8fe1f9b0d6b472fb8acd4df33a6e6bc2682b2a9f0abb46f92e7b9bc156fca8d5ae4cf73107d6f8dca2969fa54c367e2ffd8de3fcdccd2815e7353ddbc826f9b4ddf633969ee547f5dc3b4d72459f73867e0953e9b2dc22767f22cd)
(br 145
(pk 9 26 0x3da7b66c53f85ca2846bca8ecb5bcd564d113deb5a3511aee51a60b8f86a544ce907f5df8619c9773f90a485d8a24f86a632a490f12ef31fad681553a94fa49d4156b654115bccfe43099bd5dc7426ec5d8384f825690dbf48fd020fdac7a3a92e37e6d661edaf9d0ee6259e280eb30d64566175d8c58a074475c8688bb9b658c4b31f8f1af665e93742d6552f3d70cf7d362fa092d744b30bc75447ca7c4c171fba6ed2296d2e1da3ec29287555aca22e1d415f11b8136c8b53f49dd4d245f74b5da50eb9d4b97e350bec5b59a87bbe6b8fdd1ac3a971957a7e95b90e9b551ce435b9791a7561f8a6ab4fa88d3d1da548d6f24f7caee36b2c1daa355b9dc425f039ce5dc45c33a45fa897a9419c72cda4f0c827f5dc5ee596e94bb329974415658744fbdee1d3df0ca2f52d504bcd8b954bc9369325d9c35ac73aed11024ce3d326176a5bc92517a17b324bd6d259923ae5e21ac337a4f984c2d5ed54f)
(br 115
(pk 8 34 0x1bef33d7ee9ebaced37ced9d8741cd3b4f1586d75c2ee0453dd02bb48a1cb3d720f99775dec9662f53daef3702a7ca7dda04c443599c9b768d15fd9af443a8f79af7a7b87650e7bdd874a2a88ada945763ef38b3356e7a2f952bb992777423c34fd9ab867b9eb0cedf5ea7902f3b2358aced3ccd4eab76fa08cf4f9bf1a2abbb5969798ad6b4d3b47a32fb32c759b64d454fcb6aca4ccb4d13ecf7c655dfd53613cce7f3abdca27f0d298aee2f7ed97654b8c8517b1e0d9e8fe6a3d872ca32deecfba2b59941fa7ad09e76dacd53632938dea2a0bc479a7879d35f65a6f289f468c8677c56f3a5)
(br 105
(pk 8 25 0x515b322fbd72df6da27ca2837269b37ed62354d3b934a24c6c7a46be3f87b22137285c56e8beb4bb84f75985cbd65928f9748d443fea840ad77da9a7661b5f992207b09f85e9524fdcc9e769177cdc37ad3b0b82a97488bd861904f5ea87a052f9d28ec363d5a566a364b2641bf30ca30add81786618f5b22f50f28cb42d7f72eed62ff9cca2f909ebaa557da1a2f0f8fbaa551b48639b2dc3616a5968aeeb969f694c3169f9845d253c6a35ecfba4a6c7af515308bcd)
(br 134
(pk 6 20 0xce9a5bae8ecbe26e2fc4e3962f7867138af5da6badd864a17b6487c88cb0baeb5717f187ca7d92fac4b3b47894fe7e4365)
(pk 9 41 0x126f323bb70dc5960da3491df1cef3a6e7f4337ea9c7b8cb743d692d0997a4d91be6fb1f4879fdc4b4b71b2f854d122a98fe450db9417fb35f815b4a281e0687eed7bacc56f58fae1cd4769b1526bf9654fde26eb97b747b61c5be2adafb4d9949a3e0b918f4335b5362ae190d1dae986b3bb3964cb4d70dfa9efe25d537bd0e39deb5d9d49a8c3a06add647e5a2ab3b5817babe2477cbd3b25b2b505991456f5b953b4d9455b5f64ad44db5bd7a971dcfef58e7598fa9151e9df138ddbde2f05cab7eca42072fa3b7a8caaef44df79bdcc86a198c5ef3d97de77e90d90239d69b28d1f51da1d6b513dae2461f1c37146964f70a3c3f7619cad3b491519166467b510fa489f1dd4c3607ddadebb968b41528bc53711f46525451d8243ed761f39b7a87fbb61599da0aa20d65e76a52d2fbd564a65eeb83e4beeee3712dd6b7b45ed77165fc2425aee640b96712b1e7aee5f7aad6a24a3d1cd97c3421570c7a151ea4c09f386eec7ff71fd7a6181eb4b2dc4565a595f7a9f65e5d996f994658bdd9c73189ed5a436aee3eeb9377c56f5a3c87a6dca70c149b333f017d3f61ef52f51ef7a1c5fc093688d4ca07712d0f90ad722c1))))))
(br 180
(br 134
(br 111
(br 63
(pk 7 29 0x236d66a71571adae1d3d98686a1d25548ce246de23171f8977c39a7661b7d1cb4963c42a9f1c5acd1bd6b4d6bb0f3e96391df1230b8fc8edfbb1bc1c5bcd2d0346b0e81c2e5b3aa986d71fa1de6f535493dbf8d70835a34782bc70cdeb74358494fa1)
(br 36
(pk 6 16 0x3a47303439da6967c36f1f93ba7c3990de3ae67ec7164b4b362d6dec323d1c8f5db49af545f17086d66bfd9867f2513)
(br 27
(pk 9 27 0x238b90c4b1e0711ecc7ee1968b15952cd81ad75d93554bd5d054451d9fdab080d5f0bdb170c2ed74d968fcb143612f822965362f6ab09857e9f11e736f5a6cbccd43aaa998fdc30bae9ed245963c2e6af33d8fdc37afd46aea25072de3b2ceb9691f846f47af96588f6717c8e43d625afb47653e2ed75d9fd8626e9f427ac87885723013a495f60682ee3758fde4b00e7d031d65957afd2cffac3f3881a1da1e7ac031117a748d9daf0c3b1712d06937875be3dbd66beeb26fb11634975a18bd068d9c21e02e9b329718497717b28fc6ce74a6d35eb3d44f81a9b5eb7d27aea91d85edbfac5ecd95d115521c4b2c726c97d643034f5986755e91c7fc311cbd3b3b7c7867fd6c5c40bfaa38ce1b5764a2523f0cb5be2f6aa3c0d3d5bc93a7cb19b61129fb3a38d51d6069d23f59bccae3cfa25b8658bd3373d686d62c8e73aa4ed653b4a6c7f6b83a49ec9b46aabb712d352109)
(pk 8 24 0x256f986b71d6031cc5ecd6f4344bc4b3f51f8b488adedf491fbd5551c67dbccfa53d66ad68ec8c12c24ef899faa239b1fc98076b26f3414127f2f92a6da8944ca65f3d81a9a6a467517bae7f495d01a6f3fb5c88b545e9364b45ea38fc3fc23a66c874f88c4dcb3b5ac36986432c45c17b291cdf4b3e2c6cb7d6b13bb1d669b291c43d9f17049299f88d9826238bcdc9bd526eb291c87ac718712d9f3f9d29daf4094ecb4f676f3d5667e37aca4a74f0c43555d63f72b081a5d79f38d8e0a138f1654a6f53e7f619b2eb610bb8928bc759c63c8f6f1c774963d3e39896a8bd53f363f0fc36963d951130c04df239bc947fc314f99c4c7481b37675af0e606bb3ac733f8401bb2762675494ddae61a1))))
(pk 9 29 0x5ad6766064aa7dc09ae6b74be11f86a7cd576d66bc5ebb5bd1eaa531da8e9d9f819b5c6aed6f1cd7590d1eaa3f2e311c0f0e35c0eb347b7a31a9190ceb098d7231ffac345e0fdcbc30481a4d0d53e6a466bd1e1300ac4b5b7cd87ef503c91bc8f5ffb04c8e4a8f233b45e92bafb55888bd3d453ed644ed615a4a4be07439868f4db7a3b387ca599a9f8bf63966c4917ad1ee5889368e30d3694e18988f573e5ad65084767fd5695321aed85ef26d0d59902cfa893a19aa91dc35a534d5ef52070fe4c479223cffec7aa9d735ec87e878b342c34f94f89956c45cf52513b0170d372f562c317d4feb8956bb9c2f00bd4b5c33ad6e6bd923c095ac95eb662f488329f1727673492d667c8d074a5ad79b07edf30d242eb3ea070d35c4cb3546181aa85c7e92ffe60b1476b2718b8d8a2e11dfa8bd9479af3b1af626b2b8b2b5090b293a2ed50f1d676805e38296ad2577aaed34e93504fda1a43435c475deb2ce8b869b3ee76de3025db5cfb3595d451e7a56567ec6a86246ba8ec5e5f071abf857aa21c76945db784dfa41243d8a46aab22f2b85d24190f1))
(br 158
(br 151
(pk 5 21 0x4eb74eab4aad8a6e094165dacfb233d22f4e82f9f26932d817aabb8a9fcbd37929af3b)
(br 141
(pk 7 20 0x73a7b9f94c7d6a2a8d01d39e9f557702ec20a921b476c425c12a5c158afd27bd3d9309ad44a73101a1e03ab599dc3f546875d7faea2931ad480ca5641cb12ab33a4063fb2abbfa8c43f9378d334ecf7172c72b5d62bc9054d9da2f47)
(pk 9 31 0x17d6be5f5a52f576065b82d96f099af0cc35d3594dec51a9981b080f266bdfc61e0ae1eb1c675d86775d9ad675aee37bb4560de569d3e1525aa37eebd7166d70d30897027eeb4a662b53f67ec6f590adfcf42c6c93a9baefdee8a7b2617f5d312bbad69359866bb5a545be499567cde316bbed766c5e5d6a386de37fba380627c7f7503e12b8debeaa4a04955775d3f0bf643a07054ed769b2bb5d1a31922cbee9d763f5ce8691c5f06b5b5dbed7e2f4d8fed45c37b14faa23f5acbe754d89f0b8ee57f50477511d5d4fac4c0a48bc26f5aeb2f6985ebecfb943f06ae303acc0395dfc57928d01ebb97d4446f116d2b5a1adf7a94cea5f3fa387e0cf546b524d3fc30d698d5d462de5ad1ad73a9bcbe659fc671decc47930d70d5d8620e5acac5f17490fd6b062fa1afd2d7a7c5e73ad6e88e6f0b6a3a52fc98bf4f96b750386b2381dfc6f24caa9ff511cffe38fe4a07379896b53f0d12bf4b363d63a99cc4ac659fc924cbc6f06d75773d521bec9a8740ea29b46b7d26921fbaa3)))
(br 166
(pk 9 26 0x17c8f2fad649a36f53f6693e6615afdc3bba984c4f386846be5e9b315eefe3cec9c730dad5dd1e7e2afd1fce968f48dc7d30dca756ba8c8a61e22afde3b9d1f52566b748a40b951d9fca35dd4f9bda9c5eee193485cb92de39029db947e15b78add9ebc7528a73a9adde39eca7cee7f73bea1c36a75e756691404faf33a1a72ee8885d4c7381d76e515dc0ec51fdac18c4fe2f523a8cb2f826d68d19c62e562a92d764b4b58316e1e7f03a38bbb585e25c7391c62a4295b456313add8fa35b0f148ee0ed73d1d3ea0569f71c86bb65a451856c80dea0688e55367aa6f94a7f9d2ee6e07f711c8d763f7bc796b73b229ea521378ca7d7d653303a2e23d51c2e5e8e7537d2674a24fdadfa475b70afc63a94833c76d49e74a7c4cc3c0ebb88ea7fc723b07119cee27ad92c85535e8a4b583c20fb4f94bfa1)
(br 170
(br 156
(pk 8 25 0xb37da48fab206754765ab13b4653ed67e69db943459b7ba08ca012a2129170cb692d754429b29a221e2212d49439caf612f2895181b080d56cb7c2ade3da10bf8c1721e988de332a4bda21eeb2a9f525020311b0d2462f1c069562210133e866f006bbab86703865b580e942a87b399f799eb329795dcece6521a2798ca6f4941e2798cb693949b4341235a6765609f345f590cd9c0accbca71b39b9c485ee1758eb94fa6c2ea7e7)
(pk 8 24 0x1342b9c32d3e35fba3b02b6b95aee0670d7589865aa217ba774f9ef86c9545626fc353e0cfca606e1aa8aeca53e033297882eaaa1978613179036b10a9c32d9df087dc5ea71ad683aceaa9fe549a49d536a2910bd6bd7478653f0cd3b2cef96b0f9966c432b8633e652b6f98699a4c33476b596a76b14da39bef349521d4b37ac8cca9d902b6865520d22798cde7150cab5bca2328a28efc69361e1b46bf33cd3b0711a128ba93b5759ad65bc4b685e476337af3c649d52a17c6ad65d65b4ceabff301fb8c32d9378285eb4328bd578854712ab34ded3899f8f35efb4ddebf70cb110aaca6dc50857ce0a9944c0717a90263f196da29577378ca0e1f70f7159bdf869426e9cb2a95953e29b59b8c2b3f70c1a3b5a562aa2af3612cf117))
(br 178
(br 143
(pk 7 29 0xf43d594a573dada5b644ca198c40ea723db9ae39cdca7d7ced17b962f4ac2ec516f854f229af1d9ee47765228e6a75ce470bb14a891b24709019db5dc7b9b2997a06311fa6c8e4a172b9d5fc1c606b4aee2f54e0d1a752d2b97d1112e171e96e8e3103c90ffaedf3a4be5a755103a6e9226493af1)
(br 198
(pk 6 18 0xf31592b72d9c9d19d1d81de653da4ca197c601f9d78dc3531efdef37f0aa4aaaf8f7b169f21ae757761130ca09f9f1b25a57)
(pk 9 38 0x16459a506aa86a6e927f62a4ddc6b77da6dbeb387397741218942535fadc0d0d439ee9f6296edebd17b738bd431ed606c9d527e3853fe719ae4baf4866fa5cdf5701aab8692576281c7a4a93e74ca01cdb5e76553725d3e06b1d1e434ecde2e35f1bde744255eb5c4b8667b49128bad7a76b5df64e319cca39d903ae7478979d2ca1e5325a5c4c3286779bdec9f826153f9284c78e65b752e92ab64af5dc5771316e94197b620edb71db2bf7d97c7ee1d9470b9ee4179b2d24276789e68f712afcf695d4b94e22e18f6d210ebd1d1ad1aa5ce57f711e95dafd96b41ffddae175e902751881ce95155498f5692b96b8c8a7b8f45b47d35fc70cd44810373a604328e93ab15e8bd133c78eec85c914fd879655789e3b79675dc5b39880cb569a3bb2e2e1b0f4ec8e171facc865b3a6e35bf8bd5f245df3a945496a2543a975a4b544bee191d253b11ce1aaf290f61e5a474915d201cbe433faf4a2ad2674111e4912fd651fb0342bc5626f4ec927f648107a0647438970ccf692914caae728985d1e561e96937b5ce962beced2faaac4d6ca9f0b84d45c4b7094caa52f4c40b155dd626f3d8fa3d20eee352e913f9cbba9af6c87b57be6533db69610b8ff22a2215ada7)))
(pk 8 32 0x30fd453fea5f5894fe7d75c8ae74ddeb15cad1e1310936f34a752f84c56b321ea7c19beed29f2ebfbd712d5108f76b5a01fb9afd1af4a7c274b9362a8e923d51d4461efa481d1daeb2f96aab5c262e2a965f74bc56923b25b27a85d65eeb49697dfca5d655e986b5918eb7d9e3c8807c688a35a1c7362a259da1ead3a53717bae53ed7036fccc76c765d6aef329f5d7047fe21317bee653ddca0317a014ddca91022b0f5b49b1ccafaa3a8b5ced3dec555c406feb4975d9914729375753e398568f0395d4fa3b5ea4426848119f9b4a215a7aeb82f452522a9145192b5))))))
(br 189
(br 90
(pk 8 32 0x17add36c2d70adce2f3d12297cd3779eed245deb90c5ea74ed6276d92cb78897657a7b4bb0912fb8adc306bfdd4e2abade62bb29db0b87690cb9605914937f0bc15c348a9bbddaeb4ad16fa922bdc4af5379ae653f9e82bf4894bf03a887b692f524bb465baefcd843d5a5ae9dc976f5390524528cb73ee3e6f9229db0f37a93abed654e5ac292599144afe65fab1448a92f6a03c56e197653693259056cdd88ecca42f3db9181e27cae7f3946579cca9d6b2507e6c9b2b3ce8ed3b5ac95a9c966073f492f0c65eb3cd7ad7493da6ab75203b72217f2cb59146ab58e4afd6bb8fe054bc419a64ed36a48e92d75b96b6f81e4524ceaf523b789b1da35dba961e5df0dae3fd3e7aef996777b8fa7afb37ec91b8b0cd)
(br 63
(pk 9 31 0x19c3eb4b14f76bbe7a8b8e51c72ea5acf48cdfbb05cbc140ce8feaf7d33acc2e473a91a3b055d63d15aecd77ee8bb62dac1c329ebbe646a471515a9f11d48d6bb19049181e688e32ad06522efa1ec3c7bfa8cafe4d0528abac296bae924f1ad879d4f57f5d81e763d5488e073293c8d22b0fa230f3391c6fb5aeb0391a4a3b3fa7617cf8650be11654f4da9f354893a9b8cabb1ad453b67d87aeb4923038ab0bce3dfb0bb1f17b34e456f793bbac670261d24ee3d7e32a5666a7aaebd65e8ad8ab72ce9d34b5564513b476b8caefdd1d8d464ca46fbaee0f4730a87d1cb5ee768ac27765ea456582bd4f19911c5ca7d3d8a8404fbb6537a3b7bc8dadacfed7e3d79a45195fa40ef55a4b484afc4076ee9839dddac0eda9b8d12d372dc2996bd1c958c87a5e9794ded2447727c1d3791c5e6b34f1add766be71974f1429157da7a5ef588ca01a64328a2f055ba6efb79c4cb70996f766a9e6290f109f33e7a35f5025a13dcca2913df26c9d355bacdf69ba76e35dc3579cca7489f589bc3eaee134d6fa76e28c3203fbaddeb4e5d8bd6e5bdacdf137ab88cf9a5)
(br 54
(pk 9 29 0x9148dc49e4a7b617983e5f9dc6bf5f8d79956448a4f1dcb5ca5facc2443d34d2b865532fdbe4bddc5e9da9d8ee8f598b8c86e18e62b1d74e3c6d5afed6c50988cb36b195bef52547db98a0fbccee17a95773da49a98bc32bb84812648cf5a72d24aba2f5b5340e752752465e6f5577b2295d799fd6894d78b086fd3b2650ec4f71298532cca12dc7be2fb4ef306d929145e7b23149bee936d62efbf10cadcca2f48dc75ffe902a1194944b55738bd269259475ad36b111a7db832d9c52bb0b86527f14addee7f19494854ba1daffd4b48f04d396645711bfea32771af653b6f99f6f1cc772451d6cfb81cb4146fdba53ddfc8cb3c58669ea5226fac8a49a70489429fd84b26527647c5a92e077cfa5052cbd4ca19dbc649afe14b7dd12f111d08debaf5cba866faeb53d)
(br 72
(br 210
(pk 7 20 0x2bbdd87d284fcd66475b9cb7c84328d693dda88e681ecd1eb73a9cbd48cf48bcd51d93d844ff7ba0390c90dea46a95e6f532ccb5d692bbdde194e1542b4a8b08cabaaeff6239ede62ad75d9fc369181d845cba195af1)
(br 216
(pk 8 25 0x4a46075126f7d54b42ebb7d93d64472ac2328f4a6d0cb15de226cd6de420baef5c7b9ad4e8de3ce19cbe6915374930242d747a93cd648e072148a5a5b94cd25195afd0e250a1cdc95566a2c55d2d2313de764bb342ec3762910a537bf96eb2599abb0bd398bc459f70d7229fdea4ae25d4652d6ca3a92b5c0bc51d9ae0e7f6bf129beec6fa735d089564b5eabae2f3a3b13e5b50f3f81509e7af5dd38c27d91bee8978665a1499fcb3240be6134d0b96484e1a57a9fc4be6091915e6aeb0fbd3e19c8c09b2a7cf7b59fc0e870525212c6ecde5dac9958459f71581d11194de4a87232f4869caee46e9b4e52ba645aeefcc4edaf10c96ebf31)
(pk 8 27 0x174479a4f71254398bec6ea729fccb70a0529f47afcbaf612e2bd537861f355395ddbcea35b2c267dd54ec0ec504d0d907d49189f1795cbb03b148d651db095de774b29e5baeed6294953e47353fcd065aee42b46f1bee82f1091e6d765aaa4cfe888504c56ecb42e0cddf0d6b10a79c3c55a429cea8ed5dd6d0b6432ddb86b59fcb5a82e5dd97b6115fd44f522ad3c8a27f1f796948a52f35f6f5ec242328bd6e87196bf0beb8de60aa7350cdd9cc6a7b1cd87a89fd6e26d3fe929fccdee1aec8c1951a53d6eb9)))
(br 36
(pk 8 34 0x37fccfebac5e8ed246b25c8eaeef7ba175a41213e9f1cde75d69aaee47b22bb92305190f9967a073dcfe07914b44fe2c26f94f9bec9d207713f9699459b71ea12dc9e3d29f327f52e5748a1ea389f79ce929712d0ffbc32bce0bfb752f3279687ce4e94a0cfa87df6920a6f1bd3de6b4918e74f48e685d847f299143d0fa114dd2e92f13b8b34f85d3b2388f5dc39f994fda48edbcf3995512cd58b0894aefca8ec3e011e95dd08ca218f2bbd5097130dc612b70099525acfedf18a3b7d8ee3d61bb761fdeadeaee27a5712cf9c2ec29141759b126a384adf3d92e1369d48ef78e601218ceb9c9eb30bf3d48a92a5a8f5f7799ef229ea2e250704b095dd54269b64b4f3824ca3879f522ca529339ee19fd4b499486399eede19f781f7cb5a1a7)
(pk 8 29 0xde933aaeb0c758ea5e64f2320525f60551dfdf66f328de1bdeae3839547e1a3c07ba5779da92bbf9855d452feb10ca3d4ca6aaee54e95daa577131be9f7d962aee9dd38a5ea9e67612bbc8a194df9daed4feb8940e476bd101ec895aec2dff38f552c292068cab2fb594eb0b80e58d12bad2f36bf4765af5592aa519789c33d74fa4a4504abb87ced0e66565ea29f2aaee32f59d864b43ec5cb0be3c2648bae4f0bb8a1))))))
(br 207
(br 63
(br 156
(pk 9 32 0x17906ccded7589da8f0855d691fdb87f5dd543fa219518b1bebc7171f285dc6ecfe5e96e1446beb7d1f40fc2f45ca2399d5dd4b5deef32f453beb361720abf8ca5f73af358993dd542e324605426f2f4be554720f9c33ea1bfcdcb0fd8955dd376f9d4febb2f8076fad6753f85c82bef3dd69b9fb86d7598bdee920a3e91bd5c5228d734f50ff3eb7067eae52286875be48c76d71ce39aee4d395ba3b925ae1d4becd72f1f4644a15ee4623ba692f54223bd4b5be8ed250e432f562868bedeaeed7231ceb37d884c82bdf2c52bbaa17f114e126c8b878b5b7deaa6e291584fe2fcfa4f69e7e3969b71297909be64a6e39ae2195df9488f8d242e42a4b5f9c32d9a6e212f6fb8ddfbc52b5b7d767dd8dd32c7a596434900a6eae379918a79487a1a88a069966530d84fc33a1444bd2cb5dd22896c49be248a1fa97147ac4a9ca99b7d6b1521efb47b8ac585bcfb6fd52dd0d491791b7d852290f7db890ca6845cac9b97c56cb0caa7c30cabd077d4e1f2acdae1f92d770ffdc4abb33bec5f176f8b5a9aa928711e171038d2b7c2894bc537522b5)
(br 204
(pk 7 29 0x5d91db8682129201479ed279fc4f1317a91f0ccdcaef39bfae55b7b156e396a5e82642651482e7eb75772748e6f2f454653fa9fd494f529d6e850e53bb07d76b77b07d3c4214a7690f7ead4432483376bfb96b195692505628bc9eb7f31fd69c22d5a5e617613da3b7af137e45)
(br 216
(br 160
(pk 7 33 0x14e2f0ce587bc639d6e5ac5dae3bbce2fc3373a295f1f43adf29c767aa32e91d5936bb9fc252fd35ba3b6fabbd39ea4724f62af86514771f544ead778cf639d6e7f0cdbe4f235dbb175a33da9fb828bf8417e2292f866b773a533f29a5053db89945a46e27ad3b7e45)
(pk 9 32 0xc9cabbaaa4aac9e32bdcfe99b5f9ed8ab5b88ac52e54455dc7e4671477ee422b1caa7d9f194bc31489a1a92292aab7615bce258b428a51c4a13715772394aa8ae6e7123f3b5d443ce3b054bbe2f4a6e85c4a25467a53373a25322b2746f47119955455329513c5c42f692e2f32d6725ace5077cabca32a1c948e1d17a93f82eaa7f19628555d2209f99e79252e1a6f4feac23791c8562822f19256b894a948a69eb5b90febb82f5423a8a332962ab2584fe30c196aad674a25ae746e1954ad22aeec521d38ae3bb861703c862b1cefa3cbd3da7f1793d8a5aee9be64b5a56bff3715f16bbb229878be6f9beb5bd46b78e721fa3acae528aa42e752095f0dae70d3e98197f0cd4dd8b5fadd05fec524727566a73bea9f7daddbc5f29070fdae145f5af088e82b70baec549519ca2fa38a7d4264ad7599df47d7dd773d7dc4bc4df14fd5ae075322cd))
(br 174
(br 72
(pk 7 20 0x13ca48e37d38bdf35d96b8623b2a2fc4cbafe23d7cca0f84da5aba6f415baec1c131fc93ccc82ad5043999c6b5b94bde190d6f966584d6bf72b8c0edf62fa94775714d15b8a5ed048e6fd396b29f335d4e26799947b0faead682b7073ccc86a3efe03ad13d6bf71be8d28be1f09c90ece19281d81daff9da47f7acd)
(pk 9 30 0x17d44e6521cca6aa3b13f2c5fb49e76b2eb7f11875c36b93cfeb477d239a15aee13ce694a7f09ebee7b88d8d34fad6f52f4ca2eb08d4e8bed3ee7414e5f339d3d7dddf4e67b32594fb0f7771b3bed59a2274bd65ee1142511d3992de613e74acac29a57a25e82a227bfb1c34a32a7cefa46f30b9eeed4e2e32eeebb3792a6dbe03d4b94f3fbbcd113a5ae76b86cf9c3cb5997a7b6114b8c25bb2b0654d11a53c4a8c5227a5bb6173a03fcc3b92fa896dcf3234d396f693997be719e6823e1f85cdecb5a505566ffa83fc31330fd3a970b81ed60f8777517f86c5f5049d5a6894ec3d1c61e0eb4aee644734fe11d184fcd0fbd648fe7db0fa75d7ee6bdb80eb75a42fd7c6b1ce27dbe52943b2893dbe0073b8763e5eaddbef5195229c25b742fc73965496b85d34738b34a34f0ecbd79c335d2ee109e5edd5252fddceee329edeb6d5f8665d2e31cd241497861ce9b5))
(br 186
(pk 9 30 0x1f523f97e21bb19252691a584bef56f95f860fb71922995c4df5dbd84bc302af412570cb71aa8e7a70aed22f45f2b5a4aedf7aa45872eee85e2b5d345f3278d5489f2fcd6f829df51efb19426b717c5dc45e7ba148a35fcd13fea14b519417bb039095d5c68d2194be8c927aa35baed3c3f23f3119926d248d2bb7d9add35fa9c8f692691d9f574652f85ca52522887897e2d25e259a43fa8e7157e64bbf1c149eba03aff34f1eea08b7ec924f97e5da451943a2f6a79c8e8c475ad229ad389b4e65d82f1e03eeabb928ca5cfe6df44b23fced701ee93b4bb960ca73e24d914078fd97c33157426f3b5c3e6e33db5026ba92bb78d693334f9c61f13e6e33d8bd73fcbbb3e88accbb2b2f4b8c237b990f9e78a3fd15ba4b8937595be13556bbce93765bcd3ceeb09e69b195482e3e55990f1579daebac253622917f0f172ec8a0fa685ea4949eaa32bce325f4707fea5f7d8ca197892b501)
(pk 9 25 0x3207b4bcd6e87051feec52d46a8c0ec52d6e81da6ad722bdcb13bbd1e219328e21d8ca13ec527ee24247194e22a5a47194a5eed4044f24a910886bb9fc86c2d732cfcdfc32efcd6e05a71354bcd6efb053950c1350c9945f2790a33ec4d22fc4538f8cbee5d2d736456bd451bdd56927b2badcb72962fa9fc0e144e7ba92f71f37da88d753ccb4a2f13c4c4bc446234f4729c4fe3342a2e361217179a9c5c52f59140a296abb11a548a27f985f4f8704d76d2b709e8cd56e87f52ecbc61e25291668f76f51714129fb49c5a91d4e4ab7798762dd768d7534a5376b91dc3327313c466524be9a6f0b864be652df094a45051a8d54b7c86e9ea4f0b8fd6fe6020f93c2513bb386d44bc4238cd19577cf32f07cbee3690ace1848bc4754f1da4c864e373fa87f5a7cceadf0397deaae7bdb8523ef64787ca52443ea4f1917dabdc6bc6e9ee6abb41539291e6b5e77))))))
(br 72
(br 216
(pk 9 39 0x4317b6e4f0a3fd16af18e7371834aac0e71c7318a1d046b17ec48f65c317d68ee0592f55ac2f85fd7a305c944f5f571bdec6a5e52a73dc653a4aadf239d2be6fad7e6557f17f865bb2d3c4f0aafa3b6f8d6199fd28e9133cf5c5703f9ce1e10bfe6a4172927bd64b90145c0a97886535798eeaee133f937e2df51159ed242ea7137aee13551adbf64799975c72f9a3d4456d7213d84d4dd8cb03edde69b9d25a5f70dbe3d61c655e937a73cc55c35d9585fa779b91794990555ddee82c36e7b5c32fb7cf3a39c51969c89f0389f764a038eea40aaf349af5629d2f789f79cb5be572317a3b1ce7f195c484f68791410e5d3eaac25bdacbe3790d116b5f6aaee78efe3fcd10ad5d8269df437d544d4beaee09a11feec9b322f0fe493554d55661b5d6b1779a91a85f89eb22dd)
(br 204
(pk 8 25 0x147f15cefa3284fddbdad26bee03a792897883e6409a3b5d674b5fb15be14647387d112dcf6b0f6590d8a093de2fae201ac4739fd6ebdd70695a57764a7159ec7b092f4f3db9bc943ec24ebd5c51d976aedc6108335710fc8a0bbd5490838f6654764e9fd450eaee5d8f8655dd9658f76b07c4cbb6a192113e173796ad6df039ec3ebd5a403995c806170806f6ae39f51aaef896b592ef8a4a798adf3fc8bc301215ea0372527b5b9b8cae5a4f0fa6d219051f716bff3)
(br 174
(pk 9 22 0x1eca415d50fc18aea56965a6af817e19d29e2903e1073fd8bf78d4b8fed6352bb7d6913e1cf6bba0b67baa5be4f53833f33d622773d48e4da73505dfc46b45f8d63f5d60779c13ee3fdd85f5123a30ffcc076b7bad2653ddea88ab5b7d1bbce1993d2efaebec8d27f196863e474952e5e8fa56e17f6b4d02d38ca17ea8ae0d758cad70c44c325fa3b4d61559e3b5a317d1d8d9d8bebce1987ce1c456f94a50ca0fad619b7c2e7fe1bceec53a3b46badf79ca56ed417f75e769f38c53a33d902f3558de8e92359fc6a650388d6a6865a21eed64727a4da4e902a2bac0eabdf09feaa72d3f8d6a29a920755aeb170589dd879bcab868daec27f2896ba71fe22b7fcc3f925aee91e9e1951d7c7f1bd74d6d6515ac5c3f0facbb93ca29fcd5663ba9fd46407921fcd1bd1cf332a90ce9bf548e546b03f65f7278e7294a0e792ba53bdf9c3b)
(br 210
(pk 8 23 0x1770e70c529e5f658fa9c06651e70e2fd284b76254f3abc60ece70ebc3c51e77643c40bbe495db505cbc32b7c3e17ebe4a8d220de31579b88bf2357703c739fdbe14dd8f9a83b7b17632bce0cfe199497c5f87d5c158bc0fcc8dbf691a87fd421467b25b71088443c876692ab0c5fcf56f57710d7d4548a5a937846a5e3d536173fa6e07066bee0fd4bd63c171ac3ebb4da3c0ea22a5f57735fb0187debe67aa8d882fc6e8552b46f36580f71c07e2faa5cf38968895c76e2f5d321aa97113fd42b5c682475772553cd)
(br 228
(pk 6 23 0x27d743ee28a6bb91ce304def1cbe234f26ab88ed2d7e2ecd23278fa498a4f26b5a5cf1fcc914bc739e664652dcf5e0cc54f4248b4e7b)
(pk 9 24 0x164198ff34b23e27c8d3765e966dce2d4b2b0a311aca1119253d7c5f2ce2a8ad2f30fa9c8428bbf32f09f2f5e61f325ac85c6451fd8a3dedf0ac9c5a8c8bdf348b745f1fd22bcec9e3a1438e9294f0af114a6d77314ca6f61065f5179b885508bd250e516aa7197ec1f4399118cd2e292f8ca3854b3426184de74d5396948a6eac4fbf33ec8363c4577601b89bd6f8576914a46517a849e2f5742865612919c849e23cd9bf87225da6969187d4e48a2e5f29238bd3242274a6e88eb320d97dd772780dbcba3edacd62f4f6e195c7e66a9148d74a2a5c8dd49a59bb470cb0d10a92ca78bedfca592ed1967cc9b7470e6b8e14b0a25b3fc32f8d6ed985465912ec8a20e2852ed36973869e1a91cd2ebeee582bbb5d7b3ff97700cd43e145edd52ef35394f356913e5726b7191a4f641875acba8c325e0caa7f3066bb8caaaf35276742211f8314b787f0ff6703d554ef18bc8d756979fb9545c2a32dac2ab3226bf13f34fb4121e37601bf99f425f714f1368b4a4546564bd3fbcdc4de5f314f61479dbace138acb50bd66e579cbee247292f464ca09fba473421bb35294f01))))))
(br 54
(br 156
(pk 8 29 0x564dbbedbaaa579cb4fe55b25f2cabd01eb8bac1992c8ad550f0ac7ed7df209cc4b626fb79bea41952a396e2b079bf74436b23085ee473face9a1c536ed75d2f2dcf1d30326ee95cb5b7b89fcb1b2f72571c6f16b2eb3f59dbaea4a98bcb4a3a95901e457bb8b5e68f5064142b5884a529755c4a8c8e5d91419d75bea54564fe064a460a25615eb8bde6e1e128ca1584576fb8a3b7aabb97d0919be6419bf8954ae83f5715bdced179d46248a6b236fa481cbee3364c199d526df4906d25b717a3a25a2f5e053b86ba633949ec8d6b17b5)
(br 216
(pk 9 25 0x25bb7597d3c30cc5f07552bbd92cc924b0d6653db97518bd74a3c329bca75cba672ccd35ce9611bc953cb265479fc4f4758a9fdcbab347f9934bb96d7479daa62b2ef0d54fcb59eaa4dfba4132908be4510f108549fcdeb5866c8e3a9a52e94a78651c5e53e5a5f0a25e29a26a390dc415627f599144d14fac8ae28753e4647a6992f8178605f3822459b4e729284dc327ad6d7716a64b394e190dd5ce472ed89da7ba7b5d223394fd6914f5c10fc8ea753e7f253797daf34b2bb1e5d4d6ba3cbc4f37acf1165097dae769d29b94a9d3574c8ed09a0f99cc91418faaca6ac5229c347c549b894cbf045ea69978c4d3fb8ee2ae2f49ef5711795c0f4d4a4d0cb4fb5deaba49a79eadec25d52f3b7016caddc50c7f3794bd832a3b4d27d92c64523bce525f4970cf7df716a78cf3b703dee15e284d6b48a5727c396e7bc8a57219ed0eaae1d3f77)
(pk 8 35 0x4d4fb5d1eb48c8d7c6e190c0f8cc28eb5ad66976744565ddc3eee55f83c7657a932d290bdeee52df0ff0d22d32456ac5f4bf07d1a56fa77d0cb87ce94edc6042a7a6061ff1c6af6a47bb8c96915be6e31d6b5c381369218bd0789f1dc1bfd55dd6699297daeb4cd3df4ab89b4f75ceb489fb726a33d80a2b2f44dbe62d2e1994987cd4bd03b149a1fb27b2b87605fd959f7773a075a51e6f2189f629ec8cae3b8e643c4329148eb59ec3e426a9a460ecbc9b91a1ca7344fad2b70f864b092dd7a6bacb51abd93792048e7e63790f1016c9e76fddd3cc501da9f79cd9bdc46f65a4532d0add6fa1303fba6eb13b97aeee716a0e6c52f4561f5a4dc627fce3a6352f59dd)))
(br 90
(br 158
(pk 8 36 0x6111c74becfbc6d7e7517e57097a2e749d1adfcde071887c27c3b5a49249a38745ef5aec7f2b2f5360703189e81d84adcd54a9f024be07612f6d61fd4eb95deac5a54efbec5f1ff0d91360f51d22cf9f866b1559e903529bb5f8af695953e5eabbb5cd56e3ebec3ec549f50660ced6a7d3627dcabacae3d039bcb5264757755bd7dc9b833d35bad2e18d67504aaced52b1515ac33eb81987fba4cf56b228560cd3c3dce83b5a4a65770d622f5b98d2e19da3158a396f665d7367a155e87c25da873a7c27ebb96b356f83b18ad20b4e597dc7d034a6ba330f1)
(br 154
(pk 7 20 0x6cfc3b284bf9bde2f9ebdc3e1fb860c3dc6917d7a0cc843672a2f2f40d0d6de75007a5a62ff991deb1797b27be38e2f3980dc39b90dbb17ab711b0f5c5ba1f3885267b9ca7e15e197a931d8ce1fcdc9b25f387fae1ffdd770934a39a48f5ef04a9d45bfc30f98603bb521eda41e833cc54ca0ecf6bce42a72312e731e10f8d65aefb049c8a456651c7e180537cb)
(br 174
(pk 8 30 0x394be17d1c954f8ac53e2b4bca0952fb2ca47460e71ee1bd7e71df6cc2b577a7054f5759f9bd762fd4e39ced53ea5451dbce75559a866072fef9f7ae15830f4bf843d0a29ed647fa91e656bfb85ad4e348280f0bbb816bbb86bd14e8e48a5d495dd5d56f5250ccf6bbb965a72379d225f1f3d45267232f8a688eda77b819ad67ef5aee5d6c3f653a7d6e0f97dfca732835bfdd9eab43db48df7d9f483f3)
(pk 9 30 0x7a25caec53519c0503b3ae27cdc67b7677adbad66ba30f8557c2f218175fcc4bc4f33cc1a1cb569713552e57239083b5ac8c2442f7f0c2a70c7eb4bcd7d6b38ee256478ad877c3f0481b948e2b914e187fb9c3f4d695acaedf25634bb3854ac32b59b809f7d394c062b3df39caa42a9146579b8bedee0f15ddaee1d91376ba13d3783dbaf7389721bddc3329377f08c278843ccd25e2ddca84434c8e3f5a4fe078020c9f23b9353e031efbc3290ad07a0a84fe5aa27b54c55c304ab809423e155ada8542a8eccae21db65f3171b8694e51681909f9580c930bd46eb420a1eda4f649baaac3e6ab29bb5f7c5d61fbc77f11d268ec7e85c310833d53e5adbdae7b4b4897478c343a4cf4f3b587b2249fbdc34a21aee19dc36a0321091aad63e351ec93ccbd488c12e1f9c090caeeeb17da3b4dc77237983596f8e74f761bc8ec0c3a65388cd5dc5f4717d5c0e5a618543bd4e3852286500f9c23730c6b06151eecee2aeef54215cf5e762bd4d77c436b2cb4e35463daaee424a86b7dd9d6b79c1d8f8c352bd))))
(pk 8 23 0xfc1533bd619c3b5d1ad777f02295df5df6156bb876291c64d22f51d69a70faea98a668f68e46596a9f81da7b089e0ea953fae0eabbbccb2649f115f0be1dad01c8c9b07acbcd11065d85d64fe33abb8af100e1dc8a392997aa28705395d8fe0cb491596a26d28a348ad7713289ba677706d73b4be4f53eb7628c91abb826dba1348ae284426bf5f0845eedae5eac984a5a82e865d90cca591ff98d6c4fb59e2021510839025a069227cb3e6c2338845c210727a1c5e31109962adcd432fe3281bcd480ea6ae194a467ce5a577c432bce52a7917de2f91de61d617bc0cb5ae33abbb886723956f)))))
(br 198
(br 63
(pk 9 33 0x1f94f76baaeeb2ab8e6a9f7be8bdfc9e7b07f5dc7c4757727a9f30f3e054fd3a01e973953e2f4daca868e37be9ec810999d110ffcd6b0fe9bc39107ea7d651917aea1a131c6f7d67c546723ad73b087757a3875dd6b0b94f952f431d87a1a7b1ce2f278e8475779a8698682915509a9f1ce2f2f5d4aef1d88e70caef76fb1dd4f84c3ed38b7dc7c61e12bbc92bbad6a7745aea577b7510caea9a9f09bf95dd77e362a101fa6856b4dab1c33f1527ad61d4350e39d222f0fe497a1753eabd7231c31faabb8d371ce7b0555902a65a3e2d35ded6462f2aee94e858ab74772285771f43bfb5056419af7b3f6243274555dd245e0a5a914849e5770bb5e20fc4d47e1a9f1930d4975d7779daeb12379a3b6172bdcfede352d6b95d96135a5e6b5b8919941cdd523ce54855dcf74e32955754e8e53f04476f11c5c6d767d62e54ec2e91278a88ceec2328a50907ce0fe6d390c2b23da4171311c2f4f88ed7ea7b5f0c53aab90fad66baf4aee86f19bd4f86ce2653da45e71d4d758a0a4ff3711768b151da4828fc2b4e4f7143b55f)
(br 45
(br 159
(pk 7 23 0xf38279d39a955fc0d69b23b98a9e0fa90bd191c8ee9ce534d41f1dee97e590fa8f0cb303c5c2e329f868441f321808a2b297fc476b866f2380562f581d3b592f45ea9719cb3ec7f543f538b964d53c5ebee452611d054f9fcd1bf88a48ea7d08cc3794a4b959071dd1948c46a76ac52ea1711a978fe1f0a497dabb9be6952bb86b4e7e46d737aeb0b88cbe7)
(pk 9 32 0x91407395d8ce17195512e199f9180776914ca212a018228c5683f4c3ff3019187dbc1fbf908a8ceab6418e21032f48d65f62a473137dd1bd74f39fb5ca42ed43961317be866a65aa2b2179a2ee89da18e18c1590b9f6d454b2de4132f1111314db86e5536aeb0c719c9a56ea71e9520cea45d64e2332c8e96407e2de2a914b2652d02e3e5a329d4623381d8ae1a0807e18329e45235971424763eba2f12eb76297a18e19a148a724f2324cc5f6b1c643a769d56965aa9aac9bd347e8f6508e4133a454d075b8fa1d12e03d30501cc887450e751fe9c2891d6e0e48a5c6a7527e01d4c9127c32763f7f03bb018208fcec5f8741dfa44ba4a99d54a6d77cc7f5a19d19a8673288e9163b29d348c811fbd2e24ed4ff6394defe5d7a5c6c807a6e5407c8a970ce5c620a3af4bbf3a88bd7b4cd245e8307e76b723b23c8a46f5865b223a72efd8820bc3539f84dc50d77))
(br 72
(br 143
(pk 8 26 0x53d91f53e074ffb91d8b8750433133535dd44469a72ed92bb986472a0fd0f3fb3ef793760fd2e4d98af3f0c3e175ac33155703edd575f01aeb14bc03bb7bc5fa1d4b82db96b5d92e2387fc352e888ce2b3a5654e9d993860aa3dd53f221042a46c9695d4b87ce39491d0e2f5ac0eccaf41d4c6eaca2fc57b5abb8bd4e912f433152f87d187f570fa3b09ae88ede4517bc423f74f)
(br 139
(pk 7 28 0x1cd3af966dc264362ad26a367371a45713da38a3bf1d25fa50d5106135a4b7c50cd545f7f3a54f646b29c1c2964bcb4597496e2baf765d87e0c9f29c5522aed1c595a9af773714e06914fd5cbbf38914fd48bbf779c3303a45295a5c4068f6b)
(br 151
(pk 6 14 0x176aeee193782798528b52b9566957dc55b14f2c45c549b229342ecfaabb8c9f6b21a4f0daba2b6f)
(pk 9 33 0x177dd96a2871793c8ea7df665b7a4aad913e5779cb59fd3b0ba9fd716537adc26a747764817da4da8ffe65a3b85deb8fd34decf9eefe067fb3feb83a4975776709d2619bbcea2172d69e4708e176bfbc8a0fe455dcecb27fa71bde75da89470851fd5c5d7f3b8300d32ec81c7753ebb7dfb9bca83675da1a4f0eac42e2a1358ea7d37c353a8a22f3019bd0e1d798c5347c08a4d752481eb8679d97a07cdeb2a9c4ba22fb4eb265eac747559aa455214863261d61e27dfc08af38668ec5325f6ae3032d6bac755444bd7bbccc8e1a9bb2b8c49d3d8bf43bf4874b505563e16e4d9deea91fcd13af49c3922ef0c18f3cd9b8a3c3756b8b63b2edac9d851c3823f53aa84cea574dad65a1f5df30cee1b5230fbee0d9e691c3e43355b8a69ddc67b5979c5947ba2d774b63b03f754eff228bb1e99be1a3b39466874453b55a9c3f53b9554335db2a5dee646ffbaee16b0aab2c1d9bee476c26fb237eb816098abb6b2d7e70bd729da4accf725d0e7f2195d693718acdf4eaee553d951ca1cc87e2a2fd0e9d9345d6b629a8d5ec7ba71793d48263ddac2e7f553718bf49b5f87d23e076772b8fd5dcb5da564e38bc430aba4ff35f))))
(br 101
(pk 0 0 0x0)
(br 90
(br 216
(pk 7 26 0x3242f370d85fa45ec8aa5c6b4398659a73511d95df5c5765c36130eecb25fe23faed68e532a4325e5da3019add25f6bd67b4896acdfa522d777107512327c07932b867ce2b919ab9065b3962f8d6436b0adfa47d39494da9f67c5f8ff3b189bd0d1d6d629d77bbecd56e617e9b2239e91572a76a76b8eec549a8adc626ab32298d28c9178cd)
(br 204
(pk 7 27 0x17657293dccb761ace75d245f9fd0e6bdb93a2b852d6bd02c8a5d97a3b00fc3320c5a5433e653916580ed2393fb9d26e0e5ad7ab48bc073253a72d6f665a98bf48a86a6e2f52039ed3700a99fc5e32fbf31f28a456a21e20fb8b14854d85d9d2294522a377670fc76a7d0e17e6115e6915c38ec85c4191db8ecb004bd912e786ad2a5cf653bb5aec89df775348bed96e2536be7)
(pk 9 33 0xf321aeec2b595dcc87f8ee760a5deba6e7f3d84fa1a1c868f9ae84560217e64ae0c3679165966d20300b52bb89bd94254060343c30a60cf7762fdca925ea1ae186632052e3355a2f4f3015a56be200a98cf9c912cacd22c3c6b038ac1bb395dc48d28717a7f034dcaef317a3e3589f43bce02b4b866ab5af8fe06aee329097cd4bd520fb914c7d6645177ee914652383f65c544d465693938e5e355373b4e5ba6e2b70ca43f23a76fb13ed75b8b8cc965ae4553aad5de68a7fdccb2917ab26453345772b219230e1a59b59669fe187e6535fed26392dd0e869c83499495d6b2df302bd8fe07c7f496b1945c6f317e6af3ab8cbd70c3e5f5381d06e45f2f48a8c7e923a91553ed74ec33628a47df678ec8fef5ed7ec5192d643f228e714a772603b7194dfa58b6e48a390648a8e92b448a53c3035bda4f65adae7b5c30cd19fa4a75ddeefb499ed86ac525bd96a0fc7624bdf8664a2b59b8c5fb14aeb4bed00adcb48c7eb29ba9aafcc46b5ac994b232522a914bce1ad647c4b25332528472573df9c3b)))
(pk 9 27 0xa70df64661f30c91b493b8701a78339a23d10b3422d9d719ccfa77ca4edae526f869ae3293cdfc432875d714227ab8c3e7b7673f17ade475d51a7c3a5a95f8acf33f2ef0d0d498be87c2378fd4a45244a5c3425110a9e3b13136dfc4135b997f49fa465356fe7299e67bfd2bb6b135a8295d4d692e307cb25f21194bb6949b887ff4bce2e353ad6b352e2f4311c61d72385f9b661353ef3b25a7993cfd5dc64912e87c1a1314ca7990bc7195a4d43ea42eb5b3c421eefc3315fa4eef34d48e88b89eca5c3d7e10fbac51165bccba8e772c97391d662f195e74d5b9dcd5c4c960f9c31958a1fa6b581cd456f35984d227b232b936de9c2e311179f77c53334adc71dab8a187635c8ea7c23b6a14ab229940a9e5b99b23b9088eb593c84fe32a5c335f9a8c886ead60af3af8e3f989ab584cd48d6e4d19d979d39346432b50579ad165af10a4af750c97))))))
(br 216
(br 63
(br 158
(pk 9 26 0x534ed1c513f157dafb5c3f1989e0eaee4ef8858f13ea66f3866922a1d039fdafcb4be3f29d1c5cbaa74daa89e2e7f0cc0ebb4ed5df94177a9929bdcd56e0a61902515c5ea474ccbe6f4a12a79d4be07194cc566bbe752b8667207b5bf48d5e965a897ae1a4add9f53ea73f9bdca3f2dc23d08e177f0022fea387eb747a472658abe2f19c6d42fbd2bd01beb13b3f03aac5e82474df28758fccfdd17b36de5d1987e252a7282bacbafe06919a1a70f5cbe5d73678e0ef5e581cd29a91d56b1cdeb5bf4f0c772cd3ead72fadc3317ebf2761d3f4adcc9c3cb67dafcbd01eae487e2f507948ebb7ad55ae9dd77067f54ecbd7ad4f97c9524fed735c9b3f7aebb82d3e95715cee7b468bc32f5dc6f18bf78ee4d72f3d5209ff53517e137103aede73ce6127d562fdfa6d665db8aabba092a32663535eaa27d332961e2b2ab7cd4f7473ff514eba49ee6b0b6bb83835daeadc54645)
(br 166
(pk 8 34 0x1d4d73aa8a1f53b93a1dcd699ac56b2f43bf9873f7476f19b8c860a53e8b7b9d08f6b108b93d626f4972bc71dedcb1461096be1fa9bc4f5e8a75c21471ad626f2a53fee1accef99442e288f5dc4751aa0a4848113e4ea661452fcfa6d61c6e669597761e35bc71cf6e3b8fa7a1eac59b524f3150cf5910df8ab5a396b055d64eb0f37fb831fcc431daacf5abbe62ad61071c8e1762a9b59251bc7552d056fabbbdda96b14f7c4da3dacb5d7729d8aafa8ad451db5cd6450dea5e65f3214faa4b9d17e3ebc6358f4538afe14dadbe8ed251bac5ae6f3f936f7204de46fb4775dde60a4f62b0aa9aaaeec42a2bb79abb8989e05c8c31ed7628ed5dcde42359117a3cfef51548a9df1)
(br 160
(pk 7 30 0x5acfd6e4e8666565a45f65ea76f53f92aacbe5bef84d8a2ed4ad67f7a97cdc6a34c23b7dcaca5ead68c5dfbe117c5d2414bbe22396e7e5bfbb7cbd4454415372dded25764a529e7aa9b892c4b27652e24a5e0d74c164516691cdd65ea3291ed9145efba49b8d8a8969bb874e0a6bda5ed646b9ce3a45bec54948ae3e7)
(br 141
(pk 5 16 0x5394b5f8eec3ed6523ea9de39cd9653d77556fb5c84ffeac55171)
(pk 9 34 0x4893cd7ee51464de7f152768efcc674ca999c3470edf3523f8e86523a34896fca9457765d8654977e6b58a918cae35dc2bcb5513e6e2171392785108ba884705732d945603d0dace1abbbd61f95ab8d112bb9553e8f0ba905d3b869651095f10576b9b9eee27f2d1cd45ca51525e1f91ce4b2d7791bb2762a6401ccac3c8171145b58fb762f0fcc85deea7c5f8a5fc148eab2cf42d57737a9f233dd73dcb4969c39a7f39ca0bbf7b58aa5512f5ef15bf4a1d6f1d8ce070b8664eb5cf6750555196591ef9c708a54e28a448ed19bdbed715d30569bce199ecca41aee4edbe03d77513fbc7e611abbd3c911e8f2caee7ac2e4a6847b75f856e385c6f38a8645cae3d65af492398511c2e9e4309e154de78a799787aa25761ee1b5fdadc57c7b88e4a654617490ccf67f5890cde23dcd38e6bb9ee9e9129104a5ca449e17492121a9f860ba6e9db5c33279ec86525e53f35108ee5be7b70c2e4f20a96bf0bd0987f9a8dac6f65abbbdf522cf8ad046570c954ea7f1429b76bf1dcb5a31f4943a7f51213d71f52ed4e074dd84a7df2ed49ee5e7bbd85ca7f3490512f113)))))
(br 72
(br 158
(pk 8 22 0x4ef14ed6b53956bb89f7e9392b9fa57cf7a7c53f64fc3efcea36eb59ed1dce4aebb2adf17d6965ee4f3fb0f3da72571dc4f97daee2ba47ea2cd7c7e7f2c93fd5968e29fdc4f95cb48dc6080ef3a51ab892f0c0fee7865ddd3f7a946762fd5874f52fa397a0bef9eb6b251c32f58aa29d9aad7740f5dd4911487aeb474dac47d4ed6b5399c70fd7dc6b3d77d6544f5d708c7db76a3dfd4d5ae7a5469729c1c15c645)
(br 166
(pk 8 26 0x1ab56b845c179d86d2ba3f8adcb2deab7284f6abe51590bd3e37a38fdbe2a2ff98c8decb7111d64562ad70baad884d4ffa813b2cb154995c8e6f7abfabb9be055e94dd3b3a7d4fe8e2b6131689457c2e6184cc5b2aee19bb2ca1e5eb8a108e85683f5774710285e30b8d6b221b5b5d4426aa0a357f71914c5211e96591cde2f5a9974f85cb34da16118dacdf8888fca37f8e2fd517b5dcfebb3c7326b89a9)
(pk 9 29 0x3f11ad7eea24a82329fcf631432dbd55eabb8656bac44cab848473410a46171adac6bb255f3539489b6a0a7be189e077aad2dc23dad3c56ae65829ede67702c91a978b29948f16bb2d3fb9d2f3a76d70be8f862fb78bfe308dae10bf4e2e2ad38389347222d6ab4fe611afad0655fa2557f2d643dc361e35b081d44b4fe263dedd3cb588ea96bce9db2de317cd51d84de70ccca7f4a2d62b8c7f352204c20e299392e470d19ec652bbcc84b45e7f02a541e2108d6df15bb8d443b6b12cece9053a9fcb31590a1bc45bd94e4e903c262b5891d443323aa25aee7b496bb095dc32f138a7b091fe623d530bcd56ca2071432ef9c434d91ab091c8eed62e594569b84dc42ed7e18b2fe329d4e4ae59df5ae9cf33a54f9bcfb27fb8fc8524f6a70bb08adaeb418e6aaa753f9084daea27b53763fa3b49bd45f91d994b4be4247e5b86170ca59239fd0d79c4f98639dfa7c6f53796af42f5e7b74dd054f85dd9e9c9b5d96a3b37828e9e1b2cac19456f1a9f499bcfee1afaedaef3722ee1cbef3a1a176f8bf7e93949525d9799093df2b9ef6b78d5452f48d697516b8281dc9fd8a55098fec906bb8c472b485c645)))
(br 158
(pk 8 29 0xfc7f0758ecb7e90ce8e3129bd5276b19527aefbdf86199eb258a1f4926a40eb1e99d606ac4ed3dca97ac50cca79253df6bbeca7c22fd6b5f5b8339e3b3fea073f85e28abb95f1bd7a61faea5f63ebdcf4146b97d4e37bfa8e11f8dffa48e19eec3f7694fbe9d8ad562aa7deb6411d7d9f52ab3dc1d456e2a7a56b3529fab5d3b7d8fab35dca6cb6108f4d69a8d65bd95108edf33863a9123ea57d70388e164506703ac70d7ebd4a9f6fb1433169ead6fb14c987bea7afb9aadcb7bb299f41528d7f503ad6df467df1)
(pk 9 32 0x15dcb7196de3b44b61e39bce0ff1daec6baefae8fb23fa97e9539e346a7cea2b1dcc32d1ed5f3894b517b7c35b2a767553b0b8691512cbd6b814aee6f251940bae39db885ed712dd1aec477760fb21782cdc079a8bd8670d48acb4f1909c4bc5f81ec2a779af889767cf4c5f2ec36ce55fa4522fa9bb86aee2ba6ae0152ad359307f15ac456cc8b960ae997d960ec948ec09646be171ddacf8c9b399e6e553ebb4dbdedc4dd772d52a7478bcc865bdd1ea5d8a915171424af3a6aee5737a9ca4d522fa93b6b9bdca3f23929aa25a6ef3a45297e92fbd565be875b97a327a0567b57711f48c84462b6e353598e715e4da13f4bb5c5ba1a25159f719673737da84be370c3af6ddabba9d84bef55948acbb586507761bd69d6e7a8f518f6b5229d70a57dbccb0729e4447f194f44a2fe2914feb6b3fa516b469152415bed44a2fa379b5cd568192d296bccca53765394991188ea34e35527f3d52522b94b67f32d3ccc9e77615e9b1a4153b234b5dc13ef1d488e66b73ced544b5762ba53f829eb9))))
(br 234
(br 158
(pk 7 27 0x1afeab227dddc5fbf49229675c5f8bed66bbf965a70bf3fb1454644fa763f23bd5445ebe3f481fc3534cd78ee3aa937a8867eaf5b3e3587f6b53e2ba4561ea766d73de76bb2dc6b7f591f4560a2f8ff0bec5e7a1fe987abeab7e919538bcd4623e81a52994d5c62ab250e6fd2a461a67e9522af97778c5e1f055f35e6e37b4f56ba329f1)
(pk 9 32 0x85c4f33d1dd1aca3b79d376b8abdcf68ca2b83c3df7b0865a279a9bb7ac5789615c8afd22fc915e63d5b977c4bc9df0c2bfb96451916769b95e983d573394cd20f0842c35d9cf7bb2edecf52e33dc7ab2542abe2faca77c30f80f4648be70567a91549222f47948ac025ff3e50f75ad967b3fbccf4777e953396c81ea36e5a6452dded0fbd4bec6970dc4546d01e2b1f48ce5da92ecb7b28eb7aaba4570cbef3a2587dc70bb29213f9776596873d3de944f81e6bcf68eea60eedc9df1512fbd43e46c6948a2ae1d98169c122d919536753dd777e92dfccb27a61854986504363853eebba76a7d6365367db791cf1bcebe591d077149478e1edb9ec297189f434198a86bce27dce9ed47880b4d69490f6b3cf4e21031f1ec7aecee1ad6ae72fa91af44a212f79b1477189bc86c24883d2294add6b539a9195ce7225b5cbe4391bd57a39cf30790fdc63b82b1a47e92b7b4731c7cb03d329e3fbd0efd2a27b5e77acdc63fb2592d25516ba128a31cd97e32c97cb5ea7b544331e8e6e7454848e3c5a4aa43dbb0f80cbc47693f4d399))
(pk 9 38 0xf35e851cc0f47ad672eef1dd9d2364b4f30a399d48ec232d9496590c0f4da9753b7dea239eb666a8ad623fcedff48e7137f481ab9643b0140c533527c31ce051ce57f35b8385e9ed498578fdf485f299ac232bd486ee31ce7beded23fc8a2c856e317dea5e8f8657b351e3e187c956b1ceec5e24527cdebb19355d6b12d3b467fccd58783e32060f5dcf3ab610fcca1fbd54e5eaac54528e32c92adbe48a0e07362ed35e6a5eafe291bfcc4fa49fcd54eaee473d97a03dac5c62fd7caefe70cb1e1fb3e2b19fb13b528ed5686bd42f418e7f32bbce296f21e0fbfadc5576c232eb88e358e743a57223c567b6ca6c95691ce577ad6b0762f4de20e4ffd5be5f6ba9f2bb83245f18a281dbf6e1fb78e7865ba51abd4f69ebae5a1faf994f1d90ca5e157cbbdd83e84aee02c55a535c51804b32a9735d5d44b7f1eec8c0b65be2d67e4be60ca7f06de1970865325f7ab2c4a7f6bad65f2d6f9afea3797ecc8d85c84703493fa1c73bc7bb52e0a849b6b908c9796b212d665914250a46324279dad1e10f8c657a91949c9fcd54b8e70cb6fae769bd7a2337f116e95fa56b1cfa8fd2473fd2ebe0a3e91b8a452bcd3d)))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3.result
