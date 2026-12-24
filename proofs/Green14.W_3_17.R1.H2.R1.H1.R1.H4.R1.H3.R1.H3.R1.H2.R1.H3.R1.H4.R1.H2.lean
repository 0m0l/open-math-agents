import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2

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

private def cellTable : Nat := 0x1000668003e400372001d07c9f13e6f81f47be000e30009b800639ec7acf6bd47b9e98002dc0015a00059000e380084400060f1bc4791e13caf0400290efbbc799dd3ceee4001820015d000388001b9d875cecbac769d53b6ea1e874e001b3000e08006f1d073ce8b9d000a739ae64001ca001ae729c9800311c871ce5b8d000b9800561c470e0016900065382e01c26fce2b7c749bd8007b4000720003500110800021b86de002150009236ada40005e000246c9b1366d81b66be0020c6b9ad372d61ba6acddb55000ee8007dc00058d3b4d0000c800071a468e00200689a134ad01a867cd4b3d0009a33ace400102001a866999336cc4002c6000c66599532eca40025e0013d000ec322c819263e000b46398d80070c003c60006262989316c440033cc3b0d0005930ac218c60cc9b050004b8001cc00082002045f97d8000cc00452000145e979800861785de0020b0000f2eaba1765ccbdae45f1718007bc00394b7adc5c16d2feb61805ae0009e5a96980058400298b3acc5a1658002240036e00049000338007996057cb0abc5895d2c6ae4001a8adab5000758002715855cacaac59155302aa1bc54e00185000d32a2a8400314a7a9d000708002614c52ca6a950003e8006494851e000dc5194580055c00174a1a8451141292a04002d6001fb0001b8000ec0040c9da744f13927a9c4000d49ba6d0003a26a9a40023099a65000c82629813e4be000ff0004d25a9612e4ae0017b0004a8005012849c94a4d000458001a12448e001424892124a9012a47c9fa3d000bb800324001508da34471198004c4003ea001e04591522e8a4000be00056449112268840021887a1d0005121a864001de0017c429092168411841e0017f000bc20a82400162000f440901206804001220006c3f8fd800618fc3ee001ab0003d1f27c4002b47b9ec3e8f51fe7a1063cc8e9e4548f180036c003320004d000f58007c0ec3ae00213000131d27440008c739cc3a8e51da724003ae00050388e11c6704003586f9bc3b8dd1de6e40031200084368d9800348d835c6d9ad000ea800180d434e000a0348d1800548d033e0008d000b319a660ce32e000b9000c18007a4004060002a318c58003b0c430e001fc308c1800768c02fc6397d0003c17a5e0c82ec64974328b91aa5c40033a000a42d8b58003cc0032a00053000ef162584000960021d0010715a5640007c559542b8a98007fc003e45394c2a0a58006e8a428c579442c8a1166500b427e001a5000d013a4e4002ea000be268991364c09e25e001230004712a4a40019c49925000b680068c0037c4791d0004911a4609022c489142588916e444001ce00147000c610a4208620e000d9000d8800720801fe0011f0008b0fa3e07e1ec408f42087980066c0029600055000e90ea3a4000b60000100111800068701be00017000090da3606e1ae0000f000050d23440000e00002198650ce3206a18c388c5001158008986017e0021f000060ba2e05e16e0021b0010b0b22c05a15c308ad000210aa2a40009c298a41c8510e62807613c3b89d0005709a264002e2000a6128498002f4001060003d0002208a22400398218841184108e200480fc2587c1e03d8003ec0036a00111000fc0721c03a0de000860d8350761a40039e0005c0c8318001f8300be000aa0b82d066164001e2000e9000108008b4000441384d0000280004400448118440902104a1002807e002090001403a0e01e06c148350003b0320c4000ca001e4058158007101404c0b8240a8118005b81003c1581d0009d8006580c02e000d002809800594003000380c0200501a0203c00c438043c001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x40020000508000000000000000000000000000000, 0x92596c8a00000000000000000000000000000000) ∧
    ClosedState 279 (0x20000508000000000000000000000000000000, 0x49259648a00000000000000000000000000000000) ∧
    ClosedState 279 (0x8024000500200000000000000000000000000000, 0x1259648a08000000000000000000000000000000) :=
⟨(br 140
(br 121
(br 108
(br 166
(br 174
(pk 7 19 0x4dc64a77c2e0e1bc257e6fb3be84b3b59940f8dc53db4a15988e88fd5568962d4346b2d7a6e30d79b1f4d70f73cd652c5db51042e1a6b5cb98d8c799eba9b5304ba59ccd0c431a5d59be2beaca452956c05a329a65072da6cc6fa4d0243c5dd8c67bd573b8c965787f359bf568f422d98deaa590cf8520e9f3da1cb6ebb3)
(pk 9 27 0xef174df042d03679ed4798b6336b228f3ef924de530d7fa6d734946e70c5c6f5b33d14c6ea21c78bb56846310a2d1dcf6859e4b80c5b9536bd47b8f53fda10bcab55499319d58b4a986bdf59770e4d796a215575e4f6f709621969b4f68a7562c7b6384bc6a9b0d66f2085c9649215d65ceb6b314dcf445e0930d22e96b35d304fda4ca7f10e9ce62d6590aeb4fdd868e49449279c0492c4f56655678f69fe285d047a12caa52dbc72e6cf75bd41cdc42685c866b2d1550ab3a58856c2df50ce5aa7df62eee2d90a024ee75a0a32c1b3c3f46b2c858f3ac860761a9b2143f46b2ccef3908eef7d5042e1afb43d71d5a072643fa7f4d2964b25599bca492bba9ec729687733d96c74569a41425d0b9484b53f9cb9c2ecf71d86a092e7bbbd47737ce66e85d48240e21e18eaee6fd58df0e5ce832d8a656e383d49108b928936671ca652d0ceab3f39e7524dcf35eaa546f8dd564a4929b1d8fb612a9fe68e5eae64b1d078eeb34f9ee1bd59d40585b4b430b87e9b3183d7bb9a483d39cd4a1dd3e1d4dc9a95f48312d54741e56a493fcc2ee1a1024f18b70d0fd0ab9d0e52e383eee71f69))
(br 110
(pk 7 20 0x1540d5dc534b14beb172e82e0e15dc81f2ccc4eb0501cea87df1bc6f750ba966df26729617820391f42ad2e392b1a92c53ef9d05cce7b9b5044b2090be3a69fb6a2b9c7b9543eab4217509210855e9fd8b4d61f29df2485f362a58c53fad1774207c3fafc4b5689e9b1248e8c4dfc3154f37ee2989ea119d5107f8f8c566179f)
(br 174
(pk 7 24 0x10f82e944f5739745d43e845703007be6fa162d4b1d29694ac03256c41fc933e62d4b1b949285ecc258e8c61e02f2414a6d7d0b8f79f05ecc35c5f872e4a5f3d35c3d0121451472ad3620ba7ee524aeddebad7792c7782c25b6a6c87c35044f53e03341715c2efb7249369eb0e8a429a829f8f)
(pk 9 37 0x14ead2aae58d5d27d9243f5cee60e3af5b2f9ee7b5851ac1ae7b955724ab33a87e494fa3e9dcd5be7297aa03816d453f729c07eb87c11eb718d61f7218f4a723331c4346b749ee1fa35cdaa87d851cafb82d36eb1d60e9fc093f739ed1453501d8c9ffee3dd7402da1b4aae192a3c3f734facd353a8f4f77597404d8afdd372a155ee849f3bc6d7588a7c04a4e61745175ddca1ac348b0fefb41c2987cf6bd2559b86873aa7d2a9a8f41ef3d1c90e177594a9c94960785d3ead5fbdc5d5dcac53de887c1eefdb11e55ad3a916491b85c4b4aa1f51ee2f8ae75598042ef30125bd0f51e2155f532f892f795378de2f9cc0610818171dc64a53d62557eeba4b2566972e6eb70cf66d2971c1e2d1895146597d34ce31a48dc2e6d6b32bcf8eddc806f7a71d43d5ea1fd58a6f9740653438dc6237d0cf85d824575a5b127fac65fabb33d93f4e56f0d362e8867c62c12a72b2cd491668469627e2810efd54ac1))))
(br 110
(br 127
(br 96
(pk 8 19 0x124553e892aa5a2b4203efad53b5d2c5d0b057ac155f5fbb86f380b34888da922e2e8e2412b480bf4f737f1a9ed1f885d72aa33adf551163be8845e0a7f111747e7b569618ba6d33a6384c83519ee767d0595e1f9ee07298c476a36f0842e26a73a639510f1089ffd7e924028673d719d886aa2a8198636ca9c78505974dbc228f81f13bce7b663867b9c38c7c63bf1902cad339684dbe1751a9)
(pk 9 25 0x922321732e23e2a04ce7624ba80f8d4dfc285af6847c5c3c962545b77416654e02e343b7807838bf584b0794b327db3c2f8edc6a775f1c17c59cf68c41cf469424ad453f75a433d65f03e6f069d66f47d283ac5f176a90cec0a7b449756fb3d040d52d8b12ddac0f759d2de67a48a41f52cceb4bce75f0c2c059744b0f0b6bff406f6c67acbee7ac122241a1298e130897722c359389d06c74d4996354a92d745d7ee093c38202bb8ce765d371c655f3b627e70ad1a77c823b24dceb488b70c6d3bc5805c97c347ca81c5745fadc6c337d8b57e9605c16b1625854141a786df4a70daaea4668c018bb19170350fb3d8b52dc66192a8d5b9a42485fe1bda0f424657aaf853c5885040ff9c7679f98a79e0ba2ceb070543c62ba2141853eb522e9d7041ee5d69467a41d8bb16218c9bc92a5ae45a7b50408baeaa3b3))
(br 117
(pk 7 28 0x2cc6f02dcef2e30aa63816565457b047b9f877eb3e79e627e0b28a485c74d7723e0256b78382ea5cd4ea03cfa348d50fa7ec6afa168aacc6707c463e05e15c757cf70bee5cea1fa78449f57e0857be4f28e6abb9485c1a00fca085f4d82d3551accb3176d0ed68f9515a67deabbd4624b3aee172701a76b0be2cf5678eca496291b4f727a0b1652163ba7ca88961e294128c1bdb)
(pk 9 26 0xbbab4ce74345d960b9895fb9c31df37c1f1d51875aa4c85f7958e1735786161763eee381abf92e38be8eb86afae95103ea60a94ded1ec1d8b19fb657c3c43e0d23a945c8942d0a7ec5f9c1bf369fe34fdd6311747fea4595109e8c1e4bbb6925ce07becf8160ede09e840b8e272485f90dd3151ed9c6f114905b3c178cf0d8b07b288de9b07399d8562ddb1c4f60507386620881de7138ab16eb5ce0f131d0d26e55ce71da7f5ea9c040a5dcf65305a3cb9d0bb6a7bf8cb82aa8b165d3a5bdaa318be19254b33a8d9456979dbef20faf8178c8141ff47b9745dbfd98de0d13623c379c05db4aea5cef2fa3103ec5b3c75be673792a8c15070792c3b1bc2b3b15b4beb2a21065a03ecf738c67c067b3f05721fd1b86753869f150efd4a35ce921ddfc4f2ee2c8fb16bfa8c936600a7cecea5d62c5c0af3214b17920c0a675fd0952c56c6a87c160e4fe27279cf59c2e0751b7c269a8cb9d58b24904f724a7f03e37e2c3c17158c82a0a83ad24b1c322c5a3e25a500e7debb379d8b20c7cb3df0ba8de55a75248966752dc3eda9)))
(br 124
(pk 9 33 0x1da1c4ef24a4909dea4cb54dacca1751a16515f8049c3a59ec2e7b477a9c9448fb932d511014fdc27dc669693a1748696f5c12296ad9f618c3b3045e7019f1307626c0bcb788b3ca66726a4854ebd4c60147734567b67c624fe5f12d4617295f8381c810779cbab1c2ebf7d25079ed7a84d79ce8ac1d94563cf89c3ac6b482e3a4b19586c5b621753e7b6b4a5f5464f4aa9d944d88ed8b4d59986a59bc6516183d6626ea04e76b9a0f410bff5e4944b62c0b80576b75bd4467c2f8e984b27ad65f30d08777e3a43d9b8ea332c51d84c71fee9ab3d8fbaf425f1744e25e6531cfb3da5505acc9e17d364af2637a9349acaad113da6f2c4947159a101c5138746a72681a56926d696f01a52566531893574b13392a8c442fbd4e8bab37d31bd514564b0e619d7b63ceb9dc66f2b2993faab48883c17c05364cb5444260f76f7c623a49293aa8d7e0706966438636c7d4ad171de6191f7058c6943d3e5983c3d27bad2a0b9a5f83b862b00ec1924096947c530c6187b867420c3fa9bd3527badcf4c31d17c3187bad72258ef0be954127b8ea5b862b30d35663aba00d685f4fa54c327e2a157)
(br 104
(br 127
(br 192
(pk 7 21 0x1f4e42e73d1fb9289c60495fe1b1637197ce750b40b14e7824269f2d5c80b7ee0f0beb49d4cf07b68aa2679d1f459ccabd6c582e6e27ab93f17d49f950e5190795c2f84d140cf395c076657dc322d96cf3aba444066d732795c1eeb59a51ea9e051b95c85410be27a755f70f5151f8f)
(br 143
(pk 8 23 0x47b9abefef05549fcf548f9ce6b139ee696796393d5caff0fd4e7b82441b791e10d11f56d3a89f557b88f87b0c3979f3215b863b13045f68b4de07d9e63afa7e5479f99d4da41bea8fb611030baf3fa92c53de61e896554147ab4da950542d17278c36d3da5970f598139f7caf27e3f63938c2dce9ab86224fc692b8145a0f30c43525cdfe92193ff597c6110fcda2d1599c92573783c33d03f8b)
(pk 9 24 0x51aef65a549c9647ef49e7509cc39f20bb6f697b14275553d3b735209bfe7665c34f9d4e3a3387f6be1c51f6d0d69f1049606b324e032ad6876a371ab4da575f93d9912ceb6933ced89f694a0bcfc86b9de733d96c5a8c2ee18584b6f05c96374fa349ebb93b32bd51ae9d43b2093dc80b9f0ad2854ca6f519d42e43452c5fbc1e1b3275274fea9e70aeb53576d8b1b94b06a8d7aaa2aabee19354f5dcdeb9ceb1e0a386bacf379d494066347b9a29072c9f80cde6321ac5a8cda12c15fda4263f1740699398af9f12d151f664ea0322175cfceb4b3cafa556a5406c7c170362c178a8f17c3b98dbe115a4ba3b30e7d8b05c1722b937815c66e30d3ee7b1f27d465cf5a4a750ec4c2c7518ed23a68f9b55ac5acc4b2722b2878b1d742f8ba0b8dee9a638ad739b589e8f02b87e731d7c928a8f86e7657e962ed1acc5d0be2a0bf8b3a8ba1e8b)))
(br 92
(pk 9 28 0x76c4b4c73da650b84c05824725551a3d4b12be73273b6a279e63afdce192d46ca2375dc32f9c4f5944990147dcfe4af9d82ef2dac278a4ae69332028b1147cb357078ca2b0554aac75dedf74cca824e020f678f38aa8c77cf4792a93896c183c05059e1f83e0b03c5c1722ba2795f5d66445c79f66d6a58960e7868fabe954128e3c4349ecf39a991f6d271e4e2176a80490cf68ea3e4f79c5c55f2a939f6061ae6c8f23ebe4f417578c80d7c35d07d8e04fe7666c74f6b12c2e7d886b3dd65d06919223b3860427c5907349ccde031147995d7148b1f2ba6eb4276f8146e42b16e95ce22c12b499c04aabd0f59a426ad47ba8af871ad46976b0595a06a556a8ef07dd2a791363ee41304a1a3d8fd3f154ea65d69395ada0ed75aa7384dccf3ae7f2152493d55cf44f8c8ed1f2d13c7582bcd69e49e3a8cbed7c451f1d93d3c83fad29b86cf286c5371179f)
(br 62
(pk 6 20 0x32ae8ca2e56069c33af91d55417389bc75571d5f9e57e1711370ec8bba65e8ad061385d8671bcf66791d9177d1956afc4eb362d1f70c26068ecd82737053cee1a515f5da3)
(br 90
(pk 5 12 0x28cce3a750b89746750b93d2aaf878153eb35ddc325)
(pk 9 32 0xdf74ccbc32c4921503e3b9b5be8e26713d055066f9d9bebbf9c1e2eb7c7627a672498630c5d375a56e2cad55518afb86cb5685c443f933ea70d9e6f16a6e5535386061e84f14c309cda676f85d2a1fab59e8c86ece8bc31e9d7cf7b1c8b5a27aa31d98c3d3952e489aa28861d7d3d74e1abfe7229eef54c9ac1bb1da4071af9b587abf7f5e6144f6afdfdd7dd668a040ef3580bd7867722aa83bebef5bd753ce84bad9eb4be80a0b32950be8b1e03fcda0d7cce258e44e1779d28f385c1e58814766faf8548330d1e4a9b33cc702ebaca28f254c743e9559a8c6f9a401f52324b5f2bec305cec0a672483d460d04fc301519d0cbeaa5db9cb956889738174b99b49e9434161fb3c1e7d8c95f37e2958f6d971639621fad0357ee6d6e7bea7db944619d8e5c318c2daf8ecdad854f06edf57dd4dad944e23cb19753f70b8e67e98f3e09faa4e09e97869f3a8eaee37af89faf87b348b9cc3753881f944ca28aeb22261745df3a7eb531d8b099b58ea3d471f027df5303ef21336b2c40a8f2562cce9f1d249d42b036e71e67ebe6796acd4630cdc06a2c156f88bafa7c728217c4b5a407860a80d53466b47521a58b1d70ce270d5b3f7116cb4b)))))
(br 96
(pk 9 28 0x5a039140f97d3f7671875f1880f876826693fcd6f8e263a58c3492c5c64b928c5e7f24de19d559d48fa908fb7a6398627a5bda24a3ef22690770d5a75293b5fa83c14939dadbc457a4a0ecf64d84a8c1e6fdce4bf92905467a2933b7ced6c63881a4aab8f82a2981e69d00f97d240f4b4eab48881acf2507b0c01f2671c59e52c290c9ea307d7cdc02bc91f67368c5462252cecec6457d741dcd5c81ae1a8c15562b3a9ed2907ab5e75710e02ab924261ef3a96af8b85455f0b86eaf0ee60b99729695190794a8c936600f1f2993ee4973d57d46e19d30d2ab1c44f6ab4ea0f29eb1518f84d1cec61e9069d2a2ef58f74d2bd175862ea1dec15ae81f0ace26d613bbc47cefd53f765f0ac2dc7078b42e411c4ba60b2b298ba6dac5c3b6779eacaf9d75a530b9060a1b6beb493f86058c66510b1881e77ad2be8502f7c8ff584c07cb4ce47c5d495f2b43cafc65ea275e99dd4eb33ce33b05c7c679fd7a568b8ad8fc51751f270ed3e6fd)
(pk 8 25 0x415e9674aa8279ef4272495f9808dceb34057b48330c3b47dcd07e91f150be2b81d7e1e0a74b5d3afe83c0f56214f7413aa9062e098b6d29eeeae07af7410bede5448bf6be01a594b2710489e681ebba9665e089d9e6185f53a8d7a8a7b962ab110f4c652363eb1f0df5f4d13a96ea1315d46df2918eee52c9cea65072be4d8f95f634f0cb832ef683936eaa5a8d04561ce61942274ca55c1afeb1f3aa9c9e07bde1dd655a2df94b550990e4e49170a634a960f0ba5))))))
(br 161
(br 169
(br 96
(pk 8 26 0x248851ed7a8ffc4276873ffac0f929e7c4ff544276c4ae07b78cfe3bf8c26f250998c47cf3242984c632ee30845f3cf69ed8530be738d56710cbb799e17468cbb990c2417052ade7063a81fe41f4380a1747a190eaef1107ea99191bb1cff25212bcd8bbc53d9fd8df61d7a6ff46977f375a322327f953eebd64b62ea121e0842271e0d6c6137b91e823d2204ec6231ae3bd7a9b10efba8690e9e3631e2c76c6c9ec8f3791e4613719ff3671c3e4791b2e08c3ba59dd99595ecd04c22ec487c29dcf746546ab10c5c878f30a1e1870f0f9676449ff544b71f)
(br 76
(pk 7 20 0xe6558b846cd46570881a5d24a8cfab6742d8350a69040e951e80e9bdb0efa6b31908ea8e3e2110adabe4195cebc305ce1cd30c468757c1ea32ec1a078391f3a4e46576bc74857e768ee17177192bbae639c65a434d4ca0685f27a6c446cad212d80ec77f)
(pk 9 25 0xd8fd593397449b32516c95238b01d5dd22dbce5d13a69d0d62bf490de75e997e4935d346f014d64e1de2e0a2ccc7823fb1905eac9a89366b71f26d1e5b38c9c756f0be33a8e320da54209c278c8d9bc4baea1c1b7199dd64a6f5b3c5d68f379092eab2d0b637739e439c25f3d3f9284d1fccf39e7fb6643836973a319bd7a130be8f3392e86183439e4be7bce3ac19512f66a2d8f398be73437595de20e8b508739f5da18f8e1c0e7d780a94de31af5cc4e47fe0d90ae73dd46c597492b30299cb68c9d5ce6c5b615191950b9a8c9487c59bde23ea1636bcae07ce67d1ed9895673431f37b88f17dc69a98fac37c644336ea2cf3ce5c5f31d58fa138f4a9191af90e6f731ff197d8f678c272ee9fa5767a5c51ff8ef13d592af3c123cde95c19fec1bc84d9ee64bbad0c4313f8c6f8cff723236017fe6c1b2ba508cb67fa14d1ed7516f160739dc3896c757e6c5998f592be5b4a75ebcb1d2a17efe79c95061d54d56235905fffe911744b66ab26ab6b2d7be909da11cd09e320125b9b213ff1f0f)))
(br 154
(br 127
(pk 7 19 0x449238e2e8c4603d6c1f3a87a07f93ccf89f7911ac92b7a3ff41eba54ee6c2adcbbc7c8b27bda27e3ece62c5c23ed89fecabafc6f5958e495fbe85d697974abf7616c3d1f2babea35fbce17d7607c39d8b68f98cdfb26ff0c63579a8395d13fce4fd692963939ed0b489f5bc293911b480d4fc7ce6799f3d66a4cb195c52fe96ec8854d4262fa1)
(pk 9 26 0x15b1a4366ca114c38448682377d537f314df8f39103e1dc6e9d79ce8c87c5a965fa1c8c730f591717fcd9c6bd644eb311f351b9727c64bb1cfd6c88d542b119ce1e7cb2875d9d05f17fd6a4072339879e71fc2364bee52eb53acea9cd9c034ebcc856e734f235197d96e8302bad5a8fdce2363e8cf4ad85aeb1b04c9e6533975c3438b4de76bb65d8389c577f0455e3abd7490c72afbc5af71ab66f7c233a9099daa952790a15d3f9814970b8d58d119da175a4c644a7718be08f3b257c1e7b7de79c465a23eb6bb5ef5b9708ce9ef11a9c5a361c446bd6a93d4e7b66c29aff8a51d60f45f3ac895f5d13a3ead4287174e8a46ced30ced9186511f30be22bd4386ecc2df0e7f39ebc0696fc62347c271e8784611d9b799467c3a1b3796dc61339a9c883fc7e323aa96b32b67d2af1b205f5b4fdffe9d657c27fa15f9d7f3ceb6bf56a12fe8d0e79ce8ba3a879f01daf2de321e098d67bfcede07b541ebcedf4e2e8a7ceb1ced3a9bd0ebf96d4e496bfb6214a1d6a5be0f32e32923637975cc9f360784e842e4a3bd64ed43964473f1f175e7149d77cd884d5a493b5739868fa1c0eb2d7f8f9))
(br 166
(br 127
(pk 8 27 0xdfe36795e8deb7da6752c3d2c8867c941eb30f63e954fe2bd54eb2bdc34ff04e6973ac1f42442da442df27c1fd6afa1207d698f11fd62ecca9cf2e6c6c585d42bc9fdc955cf77acd4ee3eb0d6b3412a2a721a5dc1446632527df5be078f8c7695907af224cfb32528492c382f8b23e793b5a4c6077fdf9683be32be52e684e6921eb16a75b9cd1f53add2fe73fcff25d3fe78ad4b18fe965e566824b84d73adccf1f03cc7c62dacb9a99cd1be71f60fb4b17191f6f9ca7a8577b970f4f3cf94b21f27946a7c1f1f03c0fabc0fff6f)
(br 115
(pk 8 19 0x1c6eb78aed646375bce87fa07e64eb43175ccb442851d534862e3d83e056e35d70d1e4f4275fd59536399ca596d7ebbc1e6185a2adbbac2af1c110bcc57b990a8cc7a137c85465f6a3d3fa9de364e3bfea9191f6c62df58d9e273293daffe7594a1d6aab747973f4eaa8ccbe6bfb78230683b8d42bb749835251b0c5b0729c61749de7c52fc7f58eb5274e0d04c68d439d2de5a37c7f6d454b22dd6bbb24b1f)
(pk 9 27 0x8cac8eaddcc8d0afc1b7a3221a0afd54a873f3298fc645ae36787f57bc54763a11471f4c91ffb4423d0e85a87973988d6f47d197357b86ada59d6c652d648ff5d387504e1d2db107b8d2375563b7e2c7d9cec7173ce653fdbefe05a870616c7c46632910d67df25cdf2ee3e6fd923ffe5dd7cb33e0df9c23e6788767ed25947c3c67c698359f3bc5cbad2530e9414c78e5c3df0fe9fd4e358e27db998c974650c422e88c5d8f86db8954e6a51a9710da5e26fd908d5ced21b46bae09ed6e034bb544759f67625f16fcf9e282ce2da64ebe65db62735a4728fb191ee9264cf8d2a98c835fff83b5d233a48febe187d9ac997fbed789cbf49556937d8dcec81e837fe3169e93188c8ff5a354e864fe235fd1f177d70442bbcc21ef3438e63d5fd1f2925fce3ab76f11f21a9d2a8f4d670778f8f48f9d32ec570433a1a93a52e3190f329d05bc1e8cf1e8fe6446da5c33794c63e909b7dcc36838cfd)))
(br 172
(br 143
(pk 8 23 0x3fd363e7d8acca9a4ba15da545c363a2df311aab748eefe14f2a88ffe63bc7709a9d2a1b61ae5cc2ad2f271aef03e7b734286c471ff45b47d761b71d345d753b446b303ddc8f11fc69b0992f1ffb447e152a9abb71cfaea1710b996dcb8ee854fa48424ac7b0acc8fa5dc73523e7a885e18b8a6a7b477427681dc7598be793ffeb18c6e67fcf88d965b6142f887c9573530a637a9320366b77aa81e531d4db3cf61b3a92e8fe2cbb57)
(br 171
(pk 5 13 0x23f3e94856647d6caec2bc5febf8dfd50877c92ce17d964bcc8778b0b6916c946c97)
(br 179
(pk 7 23 0x135e1bfbae73da8f78abea43685341b3a6fffacc2e21cf0d1e5beafd08fcffa970c58bae8cf53fe7fcd5667fb1b8e87ab23de41387fb4fb5928966ff1d7d5b759d79643b2bb125e3e26f9bf8434f3e733ffd1f4a47c8c768aa761757c1bf15981c923a0e6bef52bd561b1d427aff88465143cbad963a3f0f906fe05e3eab25239f)
(pk 9 22 0x3875a530be84f58f3fc2fa1ded1d8855c4377185ab7782fe584ba1673afc9d613b9c42fff112e55e142ff9c429569f43486a2390a26c54ec61d642dba9d784bb3dfc1d4efea5474af07da46bc86d23a17ca65b05fff2bfd6bfb7cf3b5e1ef2946318dccafd7a3cb617c63bf9f7b65de025af0edbbcb2c73d675bfeac24b1b391a8f0e7add29f55ab8bfa7d1e4bfa8aa8f0c711bce3bd83098e43fff7166fa59bd59e1dfe4975a3c3bebcf5ed874f3770da7cdf675b8f863fa47fa55f2b8c63947afece7de76939ba4b625fe9ed2efb48a75e5ffce39da43dc32ae7c3fbca52d204bea472e9906ad96ef6905e43658c786beddd3859515cf3efa092d23af9db87f650ff5bdf7987c8fb86ce3299d35e6fe7d07a5132751dec6795a5fe3a70cc2a3e77fa5b20ca8a70f98c5bcb3cdfd367c8f96ecd082f8853eb3253ff7fd4368fa09cbf59ebd246bacaa0a4fa1dcfc9cde58502ad2678ff1e3))))
(br 181
(br 127
(pk 7 25 0x37d5a0755298eeff67ae89789ce4a7d9cd84ff8f3ef2e16acf4e9e339717c1ce0b5cb92b16b68d597194d7eaf33c55a74cadc2e878aa2da55742f98d081f1e2ea645d7b567c853e5f4a62ee795dd276b4f85c9472a78f91f2fdf4a6bac58ac941f2961560aeb79cf0a03cbf0f4edc581cae3ba3cbf42af7fa7d6492df7d0b91)
(br 115
(pk 6 27 0x10ef75555354a90d63839dcd4352d5b973b2b713fb9c8869322be3e17cc68d3ec5257b097392b97318ef62bfa3c1e20ce7f429bf1246d6d641e3a57e685d5575176fe4bc6175554e8f6f)
(pk 9 27 0x5b5bbb47ac9cc1c5f1c91f34c6f122e92cd69e2831594eea28c8342ba6217556b8e0691d41f7752d8b10f8a90b6f1538e8ad359eb2831ee98f8b64aa99345e7c9f00fabc46b647bab161d651b0b6365a5381cbb2d8bf7f23e47d322daff558b0b9945a3ab10c591acc73233a5daa27698c883d3ed78b76483cb977e2e9678bbf11d51ba57f318e5cf8c1b2db996a50b616f9ae906ad520762c2ebf886995cb92842a5cd042e4a390f5cbafe44df62c8c079af137ce986299f174bf89504a56d99222d5698605bb3d4842e631c9064ac5ba505e365544a38ea32d913a4109b323b98d089f07911eafe6febcd7f8b792a17211621ec59281faf20dd26bfc46fc7d4f9e252d3b4df9f15e553b5960d8be3ab707bb10515f4a46bf05c96c9bffcb7410be1d7c4afcfa68e88d64f1ad079101f5b163f3cf27f09986754f974234ebd6aa18ca5a71f480d25b29d6575bc9f0b6bad7b3c1fbe9b7f1824ea537d7f1d53bb13860f59599da23224b88baf95bd24199fe215a9c0ab2ad3a94a529e7c236f5fff83b76ce8b439431b07a5ec18ffd)))
(br 127
(pk 7 25 0x1cb91173783ebe3b8d74ab16a5aed46857e70de76a90ac2aecd8a9cf6efa1ca64d4854b14dc3a379d24ed1182ed6b17beb4a9d4bb221b329661a3c10d3f55565e5be843ba4a9c27b7b3e2bf0e2543acfd48f6197b6930b3e17212b6fd5cb4976f3d7c2b519f1321f7b5652aa76333c2d2cf8c8d579ac358990ed88ef6597aa317d0f98c33f8d8b5a597eb1f1f)
(pk 9 25 0x11e876abfb9ca326f294d0bb0d35f5f1975dd8e318d986a1f2bfaa2bfcd4f694a5db7d7e710375f4ab0c133a13d23f7e7c5d5a7a44a0a07a75f16ac75ec38955758e9abbe632e42e92e8d70dafd66cc5789f3592738ed46b3029085f5e8ef8d1d2963cf53a7adf9bf764787dc35ff78f8df7f12ac716394acd0f312becce309cd0b9761a44223621b49197aacc26a34f91917d0faef479f6520fbc7d6c9f62c43eb37bc6b4fe4a0243d263c97f7d3e619bfaab489bbe4931bc6c84f981e0a1b5533d1f2dd63a3274c8fbee95236d211f1292be78ca885beee3254ed1dbb1110ba1c46d7acfce08caa495f632fbc64bef5bcc7d9e36ee1bb147928aa44ee0393587369952544cc6d529efbf356b3ee3ba3eb76f11f692fbf331bc51f1bd4c7771f49ea2b6d3e22aaeb546f224fa14aa9ec8d5210d8e51fc6ec48d442b72211f133e327b2918ed3cbfd1085d195dafe4d4e36bc57f8d7c57f8d8ccfe739a523257c5d7f42a6c79ebee6de439bca564953eb64d1c83d3e6f78dce4d11e38a4a3496bef11b03bd5068b61b9f130d62b0ba3271ad97a77378ec35899193bdfdd3617cc6cb27d471e4fa58ff9)))))))
(br 166
(br 96
(br 125
(pk 8 28 0x172dcb7b49690a3a0f4acfb266d14ae969871885a5d2149e8d36f914bb4a4c0d2877a8c4a5d6f25d3b84c8729df2dc635dfb40f59c837a98536e68757ca528ea597929733547f13da5f9c16addd661acc761347d2d36fb5434e34d81f0b8c4ce528cbc8d8b9c8f16fd2a9f45ca61dce84c4a36c379deb7783d0b8e8cb8156630cc572df20dea9b43ffdb8cba120546ae5690b8ac65afb288dd2630d4d342b4123ab6969676f92884a5368ad69f38a52627cd07f4afd651209493d1b45b69e7a5a476cb65124d6929b7c95543fb864f4dd6926550ba34176fc67fc6d1b296b9298ade741338ec369b3a2e7b49b5d69b29b863ed27bcf6ca11b42bfae6b975bd4624a52eccb303ab43fff90e1ffc94f351e60cf36eb4ae5369f1f)
(br 104
(pk 8 26 0x4d33856de5fccea429b9c5c179ffd3e9f60949077eac175305ed216d74835797cb2ebfb28a63395995e737bab32568691685ca6cf70cde5a50febcedf5b8cea4df57c64434b2d2429176f8a88fdf3714ca5293471fd8c93ca4537f2986b21a73c564677c84a537d5ecb1b37c671c35672aff83b95c1fa7f99db4ffbf9d2e4a7360a6f394a1a7e9f73caf658b1bfb2f9d4946e2985d9432fdb72feda3a1e18c7f3dbd51e46554fa9b048ccd9194f6595e29ef8a6a5dfcb767a91952c982e0bc7c6e6752c920bea8caa5c30a6df8c8fbda4a5cf1e25d18e4ae7be723ed58d0d6da848ed61dc649e5579ccb3456cd57c921e1dacd63bb3d194a906bbcfa9e6f47a1242ba8ea6d3ed5b191957cef90ea429b472657aa081ab4e1a6343eda8a965508769ad47dc30bd9)
(br 167
(pk 8 27 0xa7414651ae68a6fa09ac85098efaaa3569196d2347a2ef5d29a5426af1563c3d9d7df3924296c34eeaadc94f68c43af7415de21aad519b4b40ab6a1d8c8d8c9ac1e87cc23b84d1ea359929482b0e21fc94b18b49203f64f237592330d1dd4632e2b03566a75b0d663255986b6d76b26b39c55919fbcf5364df905529253f8e78f85d57cea05f25de1dc7cb1dee950fd37e9f566dc72f92ac95b14adf388c07c6fab4a546b34dae73b8f975e757ca647d3fbda23a587525948fa6dab2607a32df158149446872d955463a9b5bff83dbfedb7f)
(pk 9 25 0x27e31a1f0191b8e11814ce56413bac96454b3cbe33a965a0ed187884b3ad88f6d58e4356a8d1a151c41e5b8c8751adf0d83c71f225097a5974941eadf334a5d596653cd0fe87fa3b581eab75e7a93c9944f715b9e8525617bf9b587a65fa07ea8540e0ad98cbeba6e7d9a2e9d3c835b68c5beeb3a4630c369d0b8ad346c2b370ddcf4771ad73ea90ed8836d57b55b4b2fe07a1d8caab33ebdd561e93cea07214da1891da44feeb3dc274b05c5ceabd68ae7a3bea969cbe2e9acd5f5464a1a4f5deb6295fcb7e70bacf39c644bb39b4abf28229b3cdab716f1fd3620bfa8bb663a0b99436b3bcb0d3f4c729874c5d62b07aaca48c1cbed19c8d04b9a58aceebbd997aad82e5ca9151ea2e0e0dace93ca55a0f0df933c10794b32f26d74a7eb975b9b557784c9e53f1fd39e8381e2a179a08f8cdacf16ead1a829b732acac9a41e16b3d4856c6558b8859fc3c7cedfe232da29a1b98758ca4ea1d12fc7e41e3cc7ec8363b36134f9d53cf9c6d2c78f90ffc0296865eadc65b29b49e4b1d571f0f4c409b1a3f2621ffc377f02b1f9f8d8918f1f3dd7f1594d268ddf0b75621b0c363a0bef9ee932c76d14ff81f7feb49))))
(br 101
(br 143
(pk 7 23 0x3d8d5d0badd37cc259c435a3d1f6d57c62e3ffe039d4ef30c53479b5651f4212f3255b970f536b4896e929a9519ea535a5361bc256e566f96edf348d37ffe4cb2525355956858c5b12d0c5b558964331a6c560a3682e21388aed2df18643738da6e10d8481f209dacc2eb6a6a98b384a6a3e29989094e8621ade53f4df15a4ce9349aaf8345b3b519b40e750df9)
(pk 9 29 0x1267d4229b35dcb37fdfc7b4545621f2097e1d747608dfebbbda3b51e5f478025f93ad5dff28ebe49299b4622eba8ad56fa29b3257917fff8728d1f797d569ed233eb2f8c47763eea3bb8ee9e8b387073fcaffd10f90ef871d81ccf750696607213ad90b952840e0518a1de4420771c367559d58b65d4394ad2cc9b5356716732dad294068c3ff43e52e390afe231636546b3491bf56fa762e2c42e9305db5e42a6f3a054759a84f70d9fe0d2b50495a9f714d28b349b10fc2eb775ad2bf14db6f6b6693627b9be2966ee59e7a4fde3e7f81f2326f1cff53d1d66e2c93a31264fdfe9b51a50854d8b9e90d2f20341f2ad1f8726f9c62e3885366a83eea3aaee6c55a47c8d15ed39e90dfd745d117acda426fff1566d24ad24d7f438ad74a607d8b3a9838f38ebb91e5107a1dcad5780cda9b012cc9ed0d44a1a859a4bb91bed098bb8b22a7dd7f6513bcb2bf9eeca2424d953a7d213ab9e8ef618ec42633eb78df0e172ce2c12fcd519241eba8eecc59e510765))
(br 91
(br 102
(pk 8 21 0x1deb788dc620549a1df43d3c54bc4afe31f54bc4b4b9c6372c19e33687109d1db0504e7469424a53f767231eaf3c2e8ed6579eeb3b77f378b5376e5c9c33abf8c50e67fd0f557fdc43b9aff9ea72ae5f19d562e0b50ac765f1596cf7b78b63b6e09687fb9cdf64cb79b8c9db12c531f4d9bc75cba8d282b8f8de84ce31d39c927ac243f1c33ab06848cc7c9f720d6649758545ccbe6218e2c174a65f4d56c38424a2e0a9bb212d4e87d46ad7db992652a12c7aab62f3cdee1a6d1978acaef9fc6f31abea4d0e71eca1271db13e9d0d8f1ded43e1aece3e3629247cc5c323)
(br 66
(br 105
(pk 8 23 0x26d6ed516db88dd8a6cf695e33ad0cebbf38c6c43506be6ce60c87d21966bc492a7af4341ce8c86dd221abb1fa2ecb7d5749278f9708c0d67a6ce2793579767bc61c5d825fda2112fcd1d9328cdb98c92096eb216dcce9b21f2e1ef97bbce6cf389e7160d918fce5d6e2a177f5b8f55c74551887ce9531afee6de2c41ff379c2e650aae73188cde8fdc85a0d77b75be8ee3e5d34262fce3ec6d31c429fd3547f68bb42e7c319efe16a2b3d2a631278c46097eee3f2ed361b75dde26d330fef)
(br 219
(pk 8 25 0x468dd0e0779dc3415fd5a4976c070b48c4f5e74156afe069db164d0514d095b14fc45b465563631bc6be11abe2e75133462657f7daa597feb2ff9951d986eb37b8f3f194b3c53428e332a4fd6fe6f2123f11bf632ab04bc35e5d4edcd44fab62a8d6cf31ba43d30330b162d3789f72ab0fde55e2e9c9949192d558d88cf92c4a65b232af5c8b8b61749d9a116c43e4bb8716d266f735dec5ba465c06b93a85d4c54b93627543932a774973f6b8e61bc30ad8b41221f243839c73107335d6b94117598849b4fcca77bd9)
(pk 9 28 0x1fdceb55dd87e313a8dc993aecc42b623465468d790b4fb6defe46e2c6c2e154d2e479e1b1f75e993c8d67add0a1c8350973d6793174b9837c709fc375aef4d189dc5b8fd76e607109c8c5c75de4b3c8f727a28abed4c81fbde9c2d2127884e4b6b96640f7f02e2d5c93eecc84bedbed420757d3fa9dc729efe248edd6e9734febfad82e2af468d6a7553dd0c5dcf75fdd6f684be5545b3d50deeb1c84b9b869773ba7f18a9dc703932b330d7b7dabf74a98ec8fb5049f6e6c4a6b974ab5466762c6ebb886ae62ef35bad2a8721a4f3cb975fbc4cdfd64de639b01d726f7bbb75afdd7756ba5ccb304bb664e4b29912c5b5259848bb12e6fd2682ee1aad855d60aa18b606763c9acb6461aeef1484b9a772696d3c7935cd80e8d291db18eb5b1b1fdefcc6faf2eb27dcdac4f40d2e6356ead097d9e034964f3da9a8aca106f7643461d9ec84875c9acbb6353874ec9d6a5fdd46cca13671f)))
(br 122
(pk 5 15 0x17189ad1eeb70c8fe0912cd8924c67bab4b76437a3)
(br 108
(pk 8 31 0x2c75ca3c4348658fef1d5f8757d436e2514127dd9ee7a1bc5a8f1eaff2f914e194c434833aaf4d36cf3ed57869c367b8c0d23ff6d824d6e9730e94e3c853b68a3bf58419a2b29bd55675455bb99ac968475bdecf1d4963da71c8fa31757a84be412f3f1c23e35ef1d0a90c5a9abf24b3c723d072eeb7aa7dac614edd9e671d5faac33dfa91be1c2907d0f639242588d25236ee467dfdb75e1ae62b1273d3aec733462d5e84adeb41fc4b5594a130d568e5ea63fa2aeee25aecc44b51f54db631f39758e72faa9b156dd5af7092bb2907b3)
(pk 8 33 0xd80497719014e90ff901fbf26d54b9cecb9f869506dd41c5f9e5d6f6b65136b1d58e9552d5a84f26f5f87ee385c755aa5afff4af86d77048d16fc8561c1b3c86eed04868c94467e929d6b637298b63b8fa919e9ba5bc5196e28aca26d679edbeabead0b9d49531d775fe6846cd279bd4b78a3d6389e9b58af87aa3162d3f9d7c8e2f785526875186df49947cb6524be70a776fa1b0ddd46f0757dc719c36f282a31d91ffa3af5836b9c0a8caad0ad85241a17d03c99f45b3752e1cf2218f8b85b29a94a29686fe2ac2e6701a8c620716815c35cf93a929f54f9c47d6c84e879ce9db174251a5087eeb2962ca6bb8ebba7263123ff4e5e6c0ae39d50e79d291f4ccd0690e55c64bba9b3)))))
(br 86
(br 104
(pk 8 22 0x78ae4c7f546172c46e4ab4b8c4b361c36d053cece74bb823862e21333bfcd64af3ad2b656a0ad2a38f1b43a599b88e5aabbeed760bfc95968f3d3105f4f4d995505a67b2e034d9ed67adca68f263f0c7fb87f443569498e46e3512ee29c7b69f53caf8c8ce7d3994d0d31936a08f4d5a4646d993e9d95ecb70d36a3250682e3281f6642e4663eeccef38aca63706e4dd649f88373679d29360d1191778a7874cf3b39d71e9a4f0d9d458eb10de2434fd79c9569174d9f43617cf10726530a629b385c5b9e82e19060bda5e7b9524246d6f38e98b82f9e7d7b452ce36b21a1305f1679e34da493ecd51856946e70cef9)
(pk 9 29 0x7da0775ea85ba5a8c6d6910dd7fe490da8c6e53b8ecc76532cc1c8fb4e790487704aa6f7a9fe4fff436151b9ccdaf541b329a638ee3255f923c37b309ef0d76a31dad2460dcd0e8a45495662336b4fe554d37ddc7a166c323339b50e5282f2c35e29a5bf38132821b789af0d2a85d46b34c7a5ae8672303e757d5dd4e9b412e8093daf23b61a9a5b16c743b37329f5bc943d78d2c1a4f176b375beaee3ba58551e52ded4c7099281aff0db18b66adce6d173eabcf8954c66aa321b29097d31d74eb58f46794d90d10df48cf23ade519b7ce01a1b5b03bc474dcbb2da50c2c5919d4a49453d61ae6ecc2301a9f697b9262322ee0be26f416d3ff993caa51dc92671293c59cffab0543682520f924760e26df137f0eec3ac8ff1ff295dc8361bd40fa089e766ffa4d8ff9b56ba43d52fa7f5c95583f13799d46f52981f0dbce829462c6fc8635599ccabb80962d8630d0494cc58b8c7995cef38ed46b49199e035b4aaa3371551eb63ac94997da12fb1776cc84c1b6379d69378ba465528c1a957b823fb36ef))
(br 174
(pk 9 23 0x1b85d1920c760e36cd2e50ae8ee5d3363f4f50dc1c85723b82442631d15b17944435a4d33f6cdac73d9a464d898070ae09362e7aedab417231b4ec382a2906f3cdaed62cc8c6fab8c8f6c1099eb4e03f6c59ae84ddb7d5c9086c5c756c5da323252cb61775926cccca15686b03ae505d642eda9e688566f69663d12f8fa46a71dc9e2b297320f5876e45dab518460bddc3846daccf13619f4237a98eec9e5b5caac031dc1c1a11973762b43aac2a52fb1e5c936856eeb7d0975d6d177062e4d7045991bb66198eac4b53a3efca585c4694ab02a6b29b3158e85c62fa2308c835d30cb763a62a2b43862a4258b8fb56232978b3d2c377ded8c635aaeb476e9612c5c741776f16f52b4ee76db4c59b8c5e74a297d5f896845cb38d8dd9b5cdd631464465392e6d9)
(br 171
(pk 5 14 0xe1afe4cb6badd2e619c6dcefc67b2c7213d54f250356442aab71d)
(pk 9 31 0x4d2155906051c426b1c764a3124d3f75928d88d4608fce2590adb160ab6b16efe56dd8b2419b5dc97701577a58acdad947ebce6c50e6d2d8e252cc57f559aabfa1d7e6d61b3b05686b4462dd1dce38fad6e76ee413e68c9bd5615520d76ee6030b81f5cbac6364a5779eecf2784d1476f52dea855464a2d8d8f39bc8531dca4d190b855d66d56a8c950b16ea379824b61e99ee7b31ab4b7486dd67505eef51964de5791b19086adac5b2d09d6f7196fe2df8d49f4eb9374854de52cb5190b3f14a4d46424f678dc2a8c9bcdac853398cdbcc41cb45678879b323bbad1a59e910d3dc73d5a756afe67a7a8cc77251acc8c8212dc64b95e42e78c5d2b23710d197fb33d56cfa2e32b69726d153e9b48c36fd3dc87191b46d62d5b646d38a8d2652e5d195cb7842934644675592ff37e8df98b3fa5b12c92f15185c2b0f63815b2523b0b82ab6b37586ead742922c8324a342e3760d5ab30a9b50aacedbaa3cbb4c85dfb7f2ff0e21bf33d7f54442b30bd1a7f24ca462ab8c81a52c8c947487119d7cec32c854cea35de5252c56ab293dd6c6d8730cb31eafe935f8e9d6b70df3c2e259737e59dfd263a5ce25afe17bb2e57f9a1bd507)))))))
(br 171
(br 91
(br 163
(pk 8 23 0xaf6a9b62c1274ad5d6a8560e1dfdb35e26298e93d14ee99851d5557c3aa329964e9ab53e67e38f5838b0ddc7b9c930384caad7bcabef7a7dd43bfe250f1c7f7a121de7818eab2520f418a40eff33c3c0fd7877cdfc4c916fe41b8eed8f752caab2faa0695ce4542030ee3e3af8df86e5fb3d08437e84909cf4f92acc3f523a9c43b8d2c58babfbb11bde0557564ebfc5629876b537ebb1ec54e32b798f83d6c630a82dea8554d65094be065cfef1d0ba067c534a5fd3e4a3bc755f571288a1ce3b7f62caf3d41d5f2dbac897fff0b78512ea95897c797)
(br 181
(pk 8 23 0x41add9e1b02a8d7e4d119d04d8dfe67c98a63be27a98f162df91d201bf5bada3e1314e78e8451f7fab68ce9298ea512ab58c2aa14c29f47c4527ea012aafbabecf23e06632f7d42629f880f260f10d0b676fdfe09dbf3579fe224a9cbd476019f0e7713a8ebe4224acf16bc90a9e74a7d85178615ea64c761a0aad9d14ecc5b6bd277e5ea868d55bb727d8e0a96ad4f91afc0d2f12e96daf07aec56050ee791f9314bbf70d05db1c494462b63549a7def0283d0610dff5ceb73a4851dc5877cb6210f83dd948a621f53db278e52a632ba16bd664a9f10bb6ea14c0a7d6ec58ec52deb4ad3a8d85be1a9ed5b9955ad7ff95a49ff9496cca1f7f)
(pk 9 26 0x3771d8b0ac7dfeb37da29adf5e6beb41317c32e87c29c7a70bb1f7fb0ae976c769553ab535af27a231ce814a55ae7a1b6bdfe9553cf9af5521f6abc92566c5ad8e323ebbabd6d08520f421b318fcbf1d23598c92438aa98af7fcc36a7425cbb8e0562d066bd5f14eee935d33a57e8376cb7e3ab40ac590f89afe196ef12a86ca603ddafdc77dad796c3f7514c5739c7cb6438553b86e5dfe614ebc43694e930af6a3e9f03490985f16a98c35c5997408d6137a965f555f579ebaf2507dc442dabe5406908ecff3088d7a723f86857cb86c47d6d31c36d7a7fc85bd55eacbc4ae956bd65d3f6e0de752adde53e79ad5ff0e08a50e9a736abfd8b67b9702ba4e6ff427fad8c7e53c39430893c4d993cb78634f0f33c6efe00a3f65c3f4521b0a225312aa7b2ecc8952253c5c28ade24308c8e7036fc32e6b965c0c87fb586ba0c32f851597e85e63e5f94caf9ea7522ae4adc4aa8c7158102f88a555f4521a1f0a110bef63930a060f159ab8323e4350e7008e401119d70ab2e0f1c91218ac0611c1fa1a0691d2bf533a40fa7d083c75e50907390d18f73f31e3cedce9e5c36f7)))
(br 110
(pk 6 20 0x1d624c10d73b431175afedab727de47652848732fbdf30cf1bf2af2be6762e322b1b528d542150d867aa3539c7119e7d7f62d4c12d7c75dade6e41e07b7afddb)
(br 96
(pk 8 26 0x2982cd4e3eb498f0acf06eed56ab9261e1b2116bfcca94923b1352ab4855f1181c263b24bfd26ce02dce0da1fc8a456ff2aacc0a8742504197cf4be2debf98ca89868c854a6f12b908927bb39363e22b2935986d6904cac758dacafef2954649ff9043b8f87ebf81c2622ff873a0277de3e52cf70d965c5d1952b0c3602d9c7deb0e1b878ea23af01c138fc24118ed970278f0c8f99e69af3de5423d61864bbac36e1a69d49015b30fe1d46e7a755cb869a0f6bd5a765989628e9740e03e281427afbf805bf99ce697fc755fd09151fb2718052e1b1de3588c9af1214a011ff921c338aac929ec0a38ae63e9ae19d492459fc0ff9ff9cd1f026bfac848a8ffa8cb8904c72a3aa103c57870dbcdfef5b4a59e50bc5ccd53b56a8d6657b7)
(br 86
(pk 9 29 0xf235e572e9b9dd88d2897c897fd8b6d35e6d2ead2ffe912f0d56e370d25d8571b2983c2695fe4921b16635f2da0fe130e0aabc25532e86c5a8a397fadde58beb19fd67b818438b483e46ae458e7ffe2f2940e2b29846362986eec7fa5a324b16423b2eeba748494c744629dda8cbab37f8e9b163b2cc1eea38dc81b9db3fd0ceb6a130e490efc595e2b5c885d4ff030ef971d9c1d14ecd7617ca4859ee73cb8e3affde242947f9d872eee76bc713a9ef70d5d76eaa2eeff5dab83d4b4a9315c55466703e59a9877e2cf1e3871752ed25d6da578a7726f3c508dbcb90eaab7792dc0d065d95b0e13079090faf2d2871d309ea81d739744bfe2bdee2b8d8ceb9755180477909f10ca0f3bd85c72542a0f1d21a8c6ceac5874ec2d42da21f27ff588742b5a88545a3aa35999d72137f81d54ffb705)
(pk 8 33 0x7ad681dd51f166f2c66f8735fc72ccde0a6bca4deb351a68049eab98aae068e4277f1494cae1b4d36a54ea1351acd282bc5bf9d40e5d59aef2bc710ebaf1321e3ef24223618ea10941b1816e4dffe24946bfa1cae537e2bffab50573b077f11426b2c607dd4831ac43930a88ae41f84c6b0a8ef362c4dbfa12ffd659c7c8ff1c47ce2eb4ba1260c5f2ffe5b45caff7eaf21cbfe64962d4c23f0e754d6d75a9c564294de3cbfc0e5456446dbcb8ffbf0315edd9519)))))
(br 176
(br 101
(pk 9 28 0x18c22a50eab5bb0a2b91f63076cfdf63503e618e2ab7d5996ce99245befa0c17ffe7727badc0a31252981f53d614ae3a5cc9accdad353f46097171f3dc87cbe438f5cc9e7b40f8ecdad16218f763fb47593ffcf71cf198b31f90e5bc8f8c38a4ae7abbb289fe573d6c838956cd79d8c65b2bbc8ea4e8cd7b6b07abd3dabbb712995e1a8b2fb28b5e3b4a2299a4b1ef7e1d625ff9731feabb81c7659ca27a9768cca2a31cb19773a6bc8f49173fcea5d25619ea572becde4ff03bc9ee63298e80ff6cf857a3e45a8c25f2aa7c096e2bbbed2519a7abfd3d945b57cbdb30445f5e6d69f7da1e8e456654d5fc100caeb351b8d969f114162cde932bcfa01b8cdee7beaf8ec8b59a7c2b82b4a8e3446cfaee57ad2c5b7eac9e12c9ee6df15f93c828e7afb73fcea3e3204634a56ecf5181446b2dc9af17ff5996c0fa7c52760fc6531896cf22154928c5b18feff81f1d95c369a47af3dc29aa33ee9994ae4bae45c6b86c5b5781f02854ff9318bffe7a12d8de50c2bffce42bb1b28f18b9637d61821ac6df7f)
(br 96
(pk 8 26 0x164df5b825b9d4b75e3ab316e966bd29042dd78f4a5d594b2db38eb97c412dac2d7585ab62162a32367aa4ea4bcd86415ed18249bd6dea1ec16bc832be36f3ad21db3846295f8c94e1a01529077df57a034547954a5d185bcc5bb201c663451a0e3e59070ec055585a0f8922fd6637887a75016be4d3ab70b705bc020fe49a20d49740a3af2bee076f8ab648af16c43d75e76b6149dacd868ea8cbefe63f722191a1fe3e826343a69d57aaf8093c8f4b9f1086b63f3c83927ed1152683d6637aacc95af4394dfc1ca8fac10deb022ffd79ffe1254a0afb80935ec618f5ec3791dbed33b2f975193c83a78a4ce6d65d7d6fa8d268f914456ea32be32072dfc90e2d3a31bc9295c743f6142eeb0323f6424a9399d89364dea3795b01efef7)
(br 163
(pk 8 27 0xa6b67531814692a687a1fb5ef7abe5fcebfde2278b967cbbea8cf52feb63a4a298f4d7f75dd5f1ee29fde96498f453af3ffc4ed81e785b6787a1f98c5a9aaf99574d0952f1469103b370fcaea5e2e5efc5d295fc3d256bcae29afa6b862e8b97fb9c0704fad794f9c3d70a0759a6bceb9c4357d52ff1d0185d1af7c7c8f9482eb62b6355dbfce655157d4948fff96cea6325b8676eccff47d66e1bda3a80d0960c755b1d70d664d4a0f9ccbbbf572ee5b0b9d535ff1e75a695cedebcb6c59aa0647e3cdf1506c91ae5d147476ec5ea75e798d1f2fd0d837885cc1a7f9)
(br 154
(pk 8 20 0x3cf8ae9d7580c6e1df21bbb0efd2971f15fbd33abcebf5708bcc5fb32967557d482fa521cde4a0a0f507013cf9e9242e0f555153f770c96c96617798be8cbe9d41bf23aa3ed8e63d2ba3203d935c5d83bc928a6cefe1d9c73add8f765fdc0489eaf4caeed919018a35c0745550edfcbfa56c48dbf6d8b5e9b711d063a342e08f58be2d0d8d72a82fa4983f20392c3a2d05f06bcb788facddac4bb279035b)
(br 108
(pk 8 26 0x57b9931facba35c25ea80bce377d3624a12d97dc7ff07aff6700eaa35daabf72bc94eb5d7f9c931cd8a869e71c88b5f773d5ff1e0f5fff69190ae4b097379b3c6539129acf65f85d06631c7e60e73676cf6f4861fc28a2b3c723598c0e025d267439ee348c9289ae43f6602096af465353d9bdcc7a20e3e3e2fdd5e2d7f73187e6f6a932319cbd5d68f70cea03e437ddc22f39ed424a58d40aff0b92d8b1b8eace5fba86bed31766b6051718f51f450fd63adc865b17eb355e62f8578a2d7abed0f4c6e1c1)
(pk 9 28 0xefdabad50bebd0dad92c38e2ab158b617d7b76a302b06adf6cf3cd03dafd982daf85c45e7f1176fe2e8862fc52ef86633a57ad557c2fa4beb35533d6e01d4c0d552dc077f94cea3b2ba4ccb7f0d8368314b1b59a6d1a93fd1f1a51df894e9738b8a63a57b16172aa3c2b1b24e8cdeb765f20c14e38af0e85dffcd6c83d20ead99f677f2ba68555b0ab2faee0ea30cb9eb7f9324d36fc2d2dbd5e2af85d042a5fd067276c5b3ab331d2c73bd8a14dfdd57452e185c5b1500dbb9a7dd7f9eb16d1e26ab70ba37d488e63e559cd7f397f2355d6ba1b6143fa19e6acae597c1abc8fb1adc440c9a8237f61a0c755a6a1757f22a7a9aa3556cf61bd60396fa80e0ae32dce3bf9c873e41bebcecb75fc067df202566c63ac5f6bc2dafff71fe05f5598092ef882496bade3fe0315c1efb8ff03aacea87d772fe9211c5f58740e76b67fafff6a7883766f4579cea0747d1eff8c8f5e6558ebcf3cbbaa8093e8f49435c1514b729bc51f16b3fac5bdc4e33939c69765dc363b51ada29f6fe0aa6aab862df9c75abe45796dfe8d28a4d4a2062fcc6a48895e5bc104fffd269d4ae2d47f5e019b9fe2a9305c0fc779c36ab37bc8ec641e9f6c5d5b824b))))))
(br 101
(br 186
(br 143
(pk 8 26 0x74d7d3e7693eec12e7a6c49f61b98eeac9f9a8a57c030546565b80d46ea01adcc331622c6930be9e4d3a8988dd7ab9d364570ef5ea3794d072ac6ce7fe2342fcc0ae3258d7c18f16c4b0edab4d828a93b493436932d84dfe746140c2ea15a436597ff593992c6a235c25bfdb110828b746597f988626c67c756bd5c749c40a3151a4de474031b39d8e13ebf34aeb335109776f2b93e3c03117bd77636d)
(br 71
(pk 8 30 0xda36afeb2529a456c44655223dc0c8a8617c851e12c7a9a9e76f08abc6dbbc0711898118391eb09a48aadc6555de57b28b987adc446048a6d1eec312c8577aee57a8d7f5d17f630f44c92c2f90a6a13f5186072297a6c6430fdee1e98311b8c3f7a9b1391b6ef213795e8fb480e11b1a78496d9f750ba1f1b8e53f8ac2a1b3b564428b3ef1c0e21572377c631d5b78c6d9a3a21828ed5fcc40ddb6ef3b56e8d6f00dc62339b7aa9c6ab0b84d09378c53f4649a1cda7697b464dfa750127a98caf7b4a32355ac92cab12cdf8bff41)
(pk 9 24 0x1c9c53c7d223b7f047fdb51e1b6be778876d5baad7a5546c509ebf915a4951eafb08da936f00ce3bf92a1ca556b2f70db97c6d286bd472dfbfa347795e8f2aabe861df917f5711bd4d89092bfd649671b7e0803eb1b857ff6bd663ac998db4fa9e57aee7f93c4c3159a4daf071b40643d9e2d04df27bc9b4ea438c3abff75a092c3fd8c05778ef4f8ed46130ec7ab30be049ee82796c5bc4fc57343eab1c566b2a35dd35ea574a00c05757fb17af49aad0ef259e8ef03974957a038e9aba8d66186def22aebdfe8771d7a4f9faf863378d8bdc869a30ca496f21b75c50f4e6573795ebbc7151a6bd4e4bb7f7696c5d3ba69a84368d224121fb8e07071ba6fa1f9d83f5890eafcc8f5961a98d9f70e28d5d892ef7a346b86cae86294187129368dc3f2c52436f34d211578466221db71605792ef73019ff350d8eb9e2beff6d01a7d0d1e12cba59e86d5e0da7cef10c4b070ba4f8da1f90ed5c577fbcb1d58aec5aca517)))
(br 71
(pk 8 27 0x7bcdabf62d4f47f919d086bda6091d53399fe76dca7a3a3aa5df4a6e71fe3bc7cb96475bd639f474ffbf81f3da9fc8b66d7908767c08076bef6b0b9d8ae9f1d8d93fa08e40499917d1f05f593fd0acdaf1c81dc611cffa93fcf4fa8f6f148c6fe7d4a3da0618c63fff51d81d643f75222147c957f2513a85c9371a086e281e6885fe9f631cbca094c742fcdc701246c7c9212c8c2f8ea2585dc70126c4c31c925540ec58858b74896e7a751c9b50cf5b927f28892e96a8961b5bb9723e867562e293ede0a26c461e5173d5dcf7038063e65117c0c757fb289bca1a6c4c3012e7b7f5d)
(pk 9 33 0x27833dff1c44b249880c27c69fd74c840fb3c9f5788d7eb2f22912e435b938f1a85410dfd66ba5fb3ffc0e21af9ff99316834fc98b16795e07c2a735faee079359794121fbfea93e6d1b39ac71f9990da7eac392dffdbc150e9c98a6a43f1495aeb7e7fd5ac9ebf41f9c88c88562aff9d02625e1528e76e45826d67a357e3ac282799119147e39619c71c733cdf738baafa9f320c316794c0fe9fe22c29494d34aadfd79af26a9a1a429bda941890d29c986c31b6b3cd7b7934bd5643fe5cd7e599f8b00e345308694ee76595d46df0d8f688a6a562d56af10c1b21aa82847cc67d142fac896a35582fddc31f347c2fa6fdb71ed6bc0ebbb1603f230c7501ffaade54601d9a6df8047b67d26c7dcc3035e40d24c84daaa35995c365dbfbb4b65d323482f9be0651c10f50c625789657ab450965ce7d8d2ba7d5333d349b45b1fb2c456e5795f98458cdfb22ebdecf46395e4238956b3d2bbfdbe67a9b90d8b694255888cd08ebcab22b9abe1f95162d7572d7f908a69d17)))
(br 192
(pk 9 31 0x47c7216cfe2b78814a6e9614233a8a6af187ee5d2a738271bda7e073b0ade72e950f495fe9fa7f25d9fb893f16a79d2cc85163468c298c27cc88446ce1b9b8ca89da6516bc50c0f6f43b3292a4d64471f2ef6f1bc975e0ba110be9daaf88cea419ed03ee33792854621b1df245630094f0314f2c0eead6ced2a2d79491f2b50f932daf6fa0c3b6f35e621b0eded3abfc9417b32cd5de2539d3fd92cc3b064c10b35142031351f5d781d05fe8fa7abce3118f2c8b70417077ad4ae15375e2db625ce9a46bc4ef40e21ff46872c29aaa6b223038f40f4775bb512e77f948b3d0f7de14ca4896dd2b2e42951034bfd9785118ab175d02a0d26209213a2b5155f9abd1c4af87a74b60ed4b4fd728d038bd5949b16bfc846038f4bac298c3bea52f2f9b12d82ffed7f3550ad526d26b287ff44596d79284ccf933627d46b7accff49298e9e41caf7f)
(pk 9 24 0x559145cff40e8d029b49fd6cf74980ec75d2b55c3604c8c74b3d7a8ad35af26c1297d56bc967e31f047cc83ff2b4b613012fa750a2ff45425ce9310ffb5e57bf8b6ff1d0dd19140fec7256ef78add7f5d0387a5b8996ea62ec691b850b7739d05cba465fd85f5bf9294dc61e8955661c11d15b0a07c3b9f97f1d38f5f133ca48924679568181c2b5b518d9462bea4b64a3a71d5c105c8d1a03223d50bc447feaa0fde5fe0ba935e56074983f6f0b72ca63fd4963bfd76dc53678a4daec4af37b3fcdce7f9d16e5352032206fcd58743ada0bf92309ea2d9126fa561df5577b5ebfacc1bab4a9b111c16308fc1578e5aa41292bd66ff9f877e932d29b4d512f9e7b3543ee1ff31eaaf8d1aa840ce316bdc8f83f7ab9c1bbc077f86e546be08e458eaff5221ef54da0250586a7e0e7209e98ee39dc47bbd5af3da1b7f9aff19fc6bd5e3cabc06ad423a4ae78a64d04ff6188c3a0ebbd8c2e8b777f911298e9af2ad09b17f71d6aa6abe4959c135eed2bfe207119e3feaa7d56dfd3c827fa914dfcdee617fff5254754ffad18552440e00f73eaf933d4b7ac7c82f3461d37a3e57231ed32fa105d256cf52d89ed98f))))))))
(br 143
(br 166
(br 188
(br 64
(br 165
(pk 7 21 0x1b8f55d3bb1b79d64b115f7b30ae9bd4e9475ada3daede772ec5a8c71e910c2ccf2395892a471858b8360b4181607d9e178d1b7fa6a8c65c4345652b9d0957c760da388d1ab25dabe2e05eb8bbc13faff0b36b163a2d0f0ebfc2dfa620fd9e05fdab)
(pk 9 28 0x11c470b1f40dcdd71f616c91683f16985b44cb3ccf0b2985df7063618bbbeb84df5cb8b66c57e359e55a383ca6174c70ee432975dd2e6ab06d0a16b502f6a47f380ba7733787206822d06db118a4be4c79539a9f33be6f81b06fd75e4ec71b4dffa535aa8c1ed7897c42369cc2c1e3615598362e8d5ac795f4d6f8c48461fd4980dfa692f8365698e6f91ad425f76ce847a3ee0f5fba8d0bd470ee27425f1364ded264c26f01621ca337e9d7bb6bc8ecebb02863e22ada874c87ea548e1a888b215d3cc8aa25f238696f10c97c438b3e815bfaf1097ef263da16f19a0353c74ee24f4785109a7f7aa650fd7cd1fb91e6ddc4de4c88fbdde47cbe7a92cdf1d2332f97a71fdb28cce2b23b7c4b2781af103ab663acffce129d1acf05d0a29cdaf77b478f6c22d2b65a88a7db17697638ebfe21c34ffc6a70ebc8e05e48eaffbb269d4dd93983a5b6a6137c8c8dd7a0965c06daa398321fd37f8c618f38574d836bd1ab5cf236ac2d3dec73e8c33dab25af9c468e23a0c473a5ade985cb511d199fbe23d5841a381b5a290d8ebe99ecb8871e55c10b2349721ac818179a1d235a8167108c75bc3590d33fb146b8c62ab6d1ef59b560de2370a86ca6233690ca5af7d08d87371f))
(br 77
(br 165
(pk 7 27 0xce9f1a16b9dc63a61d3b1feacba8cfb7671f8b16079b90a238d86ea35d90af10786c1ceebf9234c421aebc240f2781647f1fd3a032bc2be9ffa747e3dff4ebc264c0121a46bdbde1ff2e58e3385d58828f9256385a4c6ed7ac93d56f1188c3f4773c1b9b)
(br 174
(pk 8 24 0x3df98869d3784b9d0daafde05398bbd0d67dc18e5a8980bec853d886a1b27bc831d65d5621b9e25c3c4bf19cc0657c691ab500bdcdef2e34311dc6432bd4642815e5566fec4e66f6100fbfd8bb520c27363df26e1762a7188142e8ddf0978d33fdef3906428142eab5975abcd8e25e3c8d09e97e155acb8ce10f05ed4f21bf38a7f4e3214e8b54bb788692c7544471b151f20dd3886886d4b523bce0de701ae1a3430b)
(pk 9 26 0x1e530da6565c0ae13ce038d3db3246f35a9fe53cf1ef0066f79fde3f5f7762523b7d2354cd38068443d7039c8d5f6bfc2ce9006998b2a3dd769ab262ffc95429e820d8dcd7a6ffacb8d2afb1e0d9642c627b80d0c06eefebb976f8eb5e42b59b2c90b3da6709f6e62be6ce7566f8283ca64db094b7339a1412ab8fae67b9806867d9a6c1c691b14f78fc6be2bfd7642a5a6dcd56bbc0ade1368406077f8c546f28a75ccbbdbcf6bb6c5b2fb7ed446b7ad5ee041b78937d7235bf247547817bee326a7b3cc31bf5e1302c146f85ff9af8a1f8dd7639710d3fe536f81f0b60d1e135cff47b8135e299aef27fddb3c0cf253028d977ad4de7b30b3cc4435603c2c435597297bca886d4b5a8c42e02954130b8d146fd71ee6f81b9bcb4c01cf79dcbb1649789ed09028c64ec7)))
(br 207
(pk 9 26 0x6cb5033ed016bab555ae7cf3087f63977e40beb83a3629e7bae520b5975aa34c2e93df0976863848642160355aaec0f983a1b0b8f06c3bd8f15923ae75c2c6d92b5428b5b1dbc3ebca1386ec0ccfeb9851e6f1af6f8a46bd472950d85def27b9bdc083b6afb361ee9967a3dc29b1319e3d34f965f85141ee921a75295a9ef7b81bcfa1aaace5c1bf7b3d6a2e5b263a25a125458b248546e177346927c21b308ad43f446473ec502f5e5a91c4bab59599f4c43102aac051a752785c0397d66b2fb77fe52d268d0a83c5a5501acb5e07c23966f7a149e74b1b505c7f2d4e20d62d09dd37ffd0e2435910ed42e152bc62a49a7d11e4cabc28d26e692c42e4649a0c610b5ff3e0f2fba98071a168b906b50edc377a1f11ff6b47129e62951bdc476790dceac593ab51c365c8cde8df31f)
(br 220
(pk 8 21 0x58e58e7b6d3eb5e733ed36743a037e83e4c6f698e1d79ec626f1d59a7e29c3778dab2e17b8101f638f7170b16383586c937c6d47597264afe793599519af07cfb1658ea59216679b89909bdcfa9f478083ecc0f9327c8e3b3a0babe4900a767c6e25ab58b4d51b248c6c9b3065a45b1c856798b312bcec50c7b30f91342fae56ebcebc98741eeb8fc4316a4c26a55769268db270f9d43b5f02b2f81e2e4abecf6b3cfb36b1c9f4f014dbbc93eb82fbeedacd67fc4db2023ced3599d12c8ec9b5)
(br 154
(pk 7 15 0x59a70581eda4f1323b37d18f6381917320ff971d2da0395b1c1ee15a8547592f1433a5cc856fa8dbc3b5f11ac90aadb4cee173278115e232167c9f2d231d46f2270d274860f14d48e2d798321859576b1f1ed6b3)
(br 51
(pk 9 27 0x3976489b60c4b47bb64f5dec2699063e619d46993142656da42ac7d1bfe0869ef97d7ad4f2b49ed6ad78fbfab2e6163abfd1f4db5e4de112e4cb56bc5d30c7a68a9f47a30ea767d0762d1a619be6e151d0b93c25f7facddbec7421a3f00b095e3893206a0f0073db51e6f3d8063467f0c98dea60ffce16819af10d55bde133d98714f7c7906756483db4af4a9d7cf0ebd99e713ed5841dd9d76d07dce5526819f4058b20dd75595ef1ec4a6264a8c515e031b8304cf7ef83c3a4249185273fd1c55655469071f1ef30e79ef4c90a388a6136d1b628746a27d5447b36c998b36f5cdf3660d74c2ddf2cc500ddbcbae2e296051f37bae2d4dda9c260df68fad51aab7623efae554a9bdcd1e16678ff0b3eddb16b575de4ba6ba423152db40b6bdbde71b5d7020589fce3435b4ccf1246b7b8f99e46fbd84950333c1727638c2310b82c0bfaec432f368a5d34d9d05ec702d1b73976af07f562db48f6b)
(pk 8 27 0x163ef896c5ae751a3c2a3a078ab29f7ec7f390fa4d74df01bee23ee65c93b2e015888b7b457d69be75094b76c4c742ba47cbe010737c76c8f15d0dd08c6ec6facb0b4c9f8a1e74348085d6a3a853607bbc475d90b0c02f17d137cf46ab5debc8a2caeddad5738db267d0785915a679ce8d39b4cb241f93c3a42bb09896526981ca8fd6bcbb75479775602df3c576d88e103578a5bc51d260f254e937ea641f9d49e0f6494b5e8a1d42935ceab9f1b32ab446f1215ce0fb8dc1e671c5261fce6a49ff42a3102ed4163cd5d2356b06523178bce930a86118e7a9e7c710790efa3d465aabc9baf37eac271f15ec59840be94691d265d8fd31c9efa5de640f2390898da5a3b69)))))))
(br 125
(br 172
(pk 7 23 0x937bedc729547b54045b9ad841ce71f2e3a7b5de0533bebb13ec70ef8edf404fb4a8c3d8b068dcf748dfc19d2e63df86bece6586a8564ea91be72ef21471ee478f8ec5bf31b2d0434298fd970172ee9fab72148b20e6c67f93de3fa4d1b69)
(br 108
(pk 7 23 0x6e3a42b49951e1de6e971cf8cae66174b8e69bd361d2d27ca64920ceab4c249ab4c68f59f6d0acc7e93e2e1d298a9c2e6a42e8bf5d66ff0c4177f977af7673338b56ee17936ba576f7)
(br 180
(pk 7 21 0x5a8d06a02358acca61498c29fb485a7b7490a38f2e431b5bcbbb7055fe17338ddf4b662cf09bf4ea999e76377c511cff78c678bb9b84de050994d3e589b4afc9f5c07ceaeb93ff7c86aa1097ff1a09b3f99ffd70156636ec4eb813863e6fdf)
(br 100
(pk 7 19 0xff0a85c363bbb1ac774fe534f90a3e47136dab718887af263ed6936a6d92fee73531bd34adce9fe8ff0885090a85cb6fa3b8dce6a68f8eb3e3a0f7fc08ea7f0bb8c8d06bfba7e9cd893fc5354f71ad97cc24ff148a25f52d3275ded16e3d21397ebc117785361347d924d81df)
(pk 9 33 0x2e9bcf77218b4aa3b84d6e757da7f8f4399f4abc96c849a930206fe519a84ef4e00cf87a2d09a5577896a77fa0930c9326bfdcdc30352a439fc35161a98e2d5693f92d6936ebc13fe7efcd5b99c62b9de4a67f9bad2afbce5d4c70a86fcd2aabe539fcba312a267498dc268e6bc53ffbceb4cfe934c79f1d2dc53c87771995f684cc2536ffd1891f248a21799a3a3637e4cdfed94c56d7bcc7c0eea5add1bbe8e173a91f6493fcf8078673b2e8dfa79748ad09c327aa2291cdbf42a1b79c479335ffe7fee223f6cfa6e6ff900d6e5f1fe3b81d3ec5ac74aa12523b52c2e3733bc88faf9a5b45856bb9c36bd922e202372147ca75d03cd7f9ae45399bd6e3a6d5a5365b9bfce7fb0854cf07b6eb49bd36239d7da95fa623d2cea499b9af179a7da4b6496d321d1048f6ddc3bcf8d65390b34962ad7181c824c2134af6dc312892c25b248f1f0d74b9af56bcb7c716daf7b8a5ba9bff4c8e6fe485dd7bb)))))
(br 160
(br 108
(pk 8 32 0x1bf1ae10182f6936b9767ad563935be2377c39f7eaa55e736ba8df07c5ad2c7ab26ee20bbeda435d6245f52d24615cbe523addc7a37c37c95ddebaa25f1aa23ef92ea6c55b7632576e39b1df5dd049bee3a38cf35c7c46c7c5643649bcc95336b3d094a96c8fb0ad20ee1835e3e766fbde2b06b16cdfa5dd552a0ae3e7623da4b4c570d767414e6fd368c5e70fde51e1d614fe4cad2b1c764911c546eab3a94baf4b22a3e56da75e10caa3de75479ae6fdaacb94f1a345c754df58ec20e96b3f0d4a8e42dc95a5084780fd42de367aef7c9fc8cda9545ff)
(pk 9 26 0x3fc29e7c99b5c6c901b15c722d69d45a64c61cf35f14b49be5aca70a99bc8adb1e185e7df2287831936d06d4dab3f8de35f34c38a21d543e41855d779d6936f0c47a3472033dac92918a28adc24ba7f21eada86f8f30b3cc33da1b4fe6d5a7c8fef156c9a75c5def5a838e5fea54c31890c971581c47cc33bb252ae638c06777321eada89a8b6b4618c99aaa65aa4e7f38eb6b49d0e7268bfe52f5e55749bc6ed51d0b83d6a5ab6b8d694c836b5a48b519d49bae61794c771cea85741b8540ed7adbce3a35d4b30d1f0d9d4f6a7f0345642767d1343bf0feb277c8f9337d322dc516e8dd70877fc9191be70da3e6d01b3dcceda3f9906be9bc3492525f354366146b8c7295497dafe1926f6bfc0375eff2eab628186741a431c909ddaf2efe19ed469d88fe666a212f8c907c866381bba797cc947d178e1d5ddaf47d328e23c847573a96c971ef906358e4866f0182f691d92eb2e4d2f79b4ba47bb))
(br 167
(br 180
(pk 7 25 0x5ac1063886adc54642baef6c901762b2e4d24bb0657db474bd8b485519321360c41e925eef36adcea546ae0f981f8eefb9a990c2d2ec6de960c7e431b8876e136be28abb771df4ec475b4048bd70ea99f4ad843db6b9b5453c190e3e7fad5befa6107381f214740f6d298db1f649e71dd53a7caac42ae7748eb71e60992eb9d32355ed76c90f5e4c243b70b)
(br 108
(pk 9 32 0x1ee77294fe9f0a955565aee2f21dce89b921ddee3f2d4d67d613a4546342cf6e1ea8077c1880beeadd966cbeb57f71d4c181226e7dc093fbdaf3b7f24e97b8636ed7c50067f9b077e91d6d35798b57623b8abb4d8193fca895c935cf21ade7ae3ab54fef7ba5cb8066ce9e664b68ec0664caa64568aa026fa64d537ebbde1e91cdfe792f2bb3a4e8434d9ef56d406af1928d6e2470f4db8696e9930b9b8fdcce71ae034a8ec7739399b6c722ff82b707be312b6df24163b23bebcb67a43324f7058edeffb4f38b15f6a559dcc96d7f8b63e2dc7e0fd75f41f9d01ad4c98d2350621a90ae5c29bdd3f811e7b721a0fd1c21bfe013900c7c9fd92f67bcf763806ff1d797d1d9ecaa390146aed0cc921969836fbfc6b58e024ff6a0b46f30470b74baf1a2cbeab711ac99e621d8ebb35409cc8d8f80da887fcd7a7)
(pk 9 22 0xdba9cb58f8990b0094ba6c068230f2e2d00ca847cc8fa1ac79a539638d36bc0cd74abe232d877ff8a53bdc3ab1eec70daf21add63ad40eff22a97bc1734b6475d8983e8128392458dc69a17f804c7cc9bbbb67fe2ceebb307ccabaa173d7c034b23bb6bb84c9932f927fc026b11fce457562e688cb73f89b009ff7736986767f0ea64465b6bc3b765ad8e79deff4c58e75fa4c84dbe2eea6b61dcb60f0abcedf8a05ddfc9415b177ebda79c3dfe96d7446fa60d193aaa5a2a38badfbb11c8b519b4b57d0fdcd46044674119d452d7fb9491c1dafdd9f4a37f73a5b2394aec1a0d27d211d5d9b45d5dd8e1303b0c8d0588e134db99092e7b3991be986431f668356a53925abdcfa063e12ebb3e52c037ceb679ce877e9873f8d5e6b7469ce090c042a45bd31b4171fffb3)))
(br 174
(br 172
(pk 8 28 0x523b1c954f665098d76e7d85ae6231bb8c86c725dd8acb9c635a9871a16ddee4685956710281605d598565d9d2625fe83afa3929f316984f7362bd36d50f3060ef33dacbaccab3618a2c834682cf758f6a237eda44267e12dcfa098d7c28dcf33c3609fd188ef18a59e5533da956fb924d0e919682a1d2de667ad4fbbf3606c1eaf0a94ad4264f9d03ad86721f8d0da685a4d6f6947057acbf190a1330831c0a21acf239edf436e10b10a8db70c7b10d6f75a83b2be633f9bb13a37c469ac2d51d2d13697cf6b755b176905b348e490a85d1ab54bf9)
(br 154
(pk 6 23 0x53d929ea956b840446d564955367d8f7c2611c80d91ad26af3696fe4a7ed8467100ebc0770ad8760f188b56e8d0f5cdc2865b8aa026d3b64d5a8c02269f)
(br 180
(pk 7 22 0x11b6a7d2e3250c9771a341e2e208dfe5b26942aa82655f25aa91b4c3562187bf42c679842f546d4fa364c2d567c6a32d5490c36e125c0fdd551ce6d06dec2c2763b8fcad5fec586ca65271f9d094985474b1cc39e0c72a8c54eec77c6104f06df53b8c87cc4d21ce9676d565ca51aab2d1b41769)
(pk 9 29 0x1f4376693230983c2a6dfa05d9a8d1ae63886dc2671893fe49f930a93e1e609476bc1dfe91eccd55966a42311df55b34a5cc724db526f927eef09aac9f49ac812cbfd5abbcb59a6259fa8b52421724263ee4ac924ee4cbd4b4b0bfd56e101adc5aaa01b35f4ce7bec90ae6b51b58aa5aa19b556770b1c882e73566045a566433bc980d130efa9656e6d4d86a202d9e83b85f621df8ebbcd68405d9265092a96634c1b092e79b74da4cb552e613d50827668dac236d9b551a3385bcaaf1626dabe99c71299490617792d88c57db0cf61024ce1a4d6e3884bec2c3dcd8b7b17a806ef0b56eaa71adcaaec5f45a7db84ee310c4c363ef8c587da0fd79213b95426e6df20f0bce75568d3b26955923bacb84759b5f7adc7112eb1de784e13b012955a3459428b2868e21a2c8df29f6643d1f7aa46a0cc9579ead56f8e4c9b53b8b2b3474d4b83b3b899b3a312f6e1603fea932740798844bd9b9ea7dfe267d58b93a7))))
(br 228
(pk 0 0 0x0)
(br 104
(br 223
(pk 9 34 0x478eb85e56906de534f252eef7cbbe3b85366d2e8aae739b41f730c3fcf9d41adbe9a05793ac7f5c8e1d532ee5570bc8e557657ee4d56b9a3cc2bbd5f4d84cf6ea80ef9ed6970bfc175b0d91ca4e3bc9ed70ab48f760bb273875866f91d4d3c0497fd73dd2169ebabb26ce817693696382daf9a8277c302c01739c74c86b1dce3f865db52d26dc90fb71b7d3c169b286ba56a6d1ae4309b25ee93017fecf01267e488fe3b9c8286527b11f760b6f8e99c6b1b3548696e67eaf311e37c26793c099e3ab59b004f705b853cec3a55ddda55e13c4f5d26f54756a8264a938586018f02ed25dcd6af58e4bd9875fe1db500bdc9a55d53c8e9d986524702c6ce1a4be03763af77660dbda6791c04ebeaa9882167bebc75eec3a7be6770bc8ead47da16f606cf6e9763d74faca93554c1dbb031e3af76473a8e252df00a993cce41a356993a7)
(br 172
(pk 0 0 0x0)
(br 195
(pk 8 24 0x23c169509a08d623fae0a246c783faa859f4ec0b708b50426479dc6bb3b1c82fffee2ce4dcc86963f0c4685b8c5aab413edd3692fb82ce8b485b068f43f92306397a8d6e34ab86b514c6b9b842616ffbf70afb1d43564beba63d1a16cf4d80c5a821faac723bad04d550b64a1f71addcc769d362d5aaadc2132cffab7de0b66bd5fe75292a8d6e1a6d6ead3242cc1f5d1a821df0d5584f54eba3526f7aadc23ac249ad4fb518edef2555556ebb85928d30a0a3c08ff70c264781af886b240d1c91fc7238eeecebad446b24b655568e52a77b2029b1adc2e6f7)
(pk 9 24 0x23d38bb022d4d9b4c28255b309976d5c9325b88da020b46aed06682d3bea804f34aac71d955ea39016f2773da87c39d52bf7657e4e9d740779edf73b649a687cc311cf8b3a735b06764bba4726183ee5b0fe134a99eda2d5dd6e359ee476ab8fc31b75e22ffc57eef24c45dd96ffd0f9ff6a5de130f169ff3a09a68133cc36d5d70787e5def84caa61b27556664966df5ae7a7b5a1f0b767c7248174b15e098af1f88eefa31cd5f26309691adc69c678d8edd9be6fdd81426b571f8676d541a1273a6aed6a83fea5acefb81b07be8b4c3d51d2a992a359b08afc183f75ed207c98ab4e5a83e1f2ef7dcebdd83e3feedc722ce1a379d78fbc30130d4687c2ab51d06ecd7dd73934abaf5324c7db5fc971d4b3577d7dcaa2ad3b8687e7e3c7ae79856e950057724cfb1c72539acc9476a8024a66aacf774a55835796cc31d73bacb9434aadc5ea35d99ed37e6cfbfed7971))))
(pk 8 21 0x1afe102132a8d752c69b5faf7935ff475d2770b3af6604e96b129f2f804d31f87439c3bbeb0c5a35e17772be3acbe3d35ea5d69e7e9810dd7acc0b09f4d4f767d73597080bdc1acc80f669f7f84c5454e530264da96995006d5f66c29cd927d7825ab3d76e3468d7fa61df23f795ab5e757fa1f29569ed469eebb2d35e0be19f5d70d77d0093bad58685a553653bdc5229a72d5d9d7ffb236b7f84c05e463cc168d82dd7ff9ff26031e592d3765a4ac5a7bd5874b1df5c646a1f8e8f7c546aee46a1f8eda69d560df37d320dd84cab2d39bdcfb367603cb1c6d6a031e0d80b879e47ddbde2d02d2e0f6ee47989773ad54134cf7e149))))))))
(br 151
(br 152
(pk 9 32 0x19daf0f1d8517bd5f70ca5aa670f53e650130b8e07ba95eb46e36f9119968e07cd0decc29d981117d367b59ea63101ecd7aff47097145b3733e3c53d7b1635ede1e427de679af9b6aa344632a3ac7050996f118ee228f2d8eedcb1fc8468bede67b9ccf65bdee3add668a2fbe5684712c76bddf4dcf2690beb49ff6e6d1b19d770b9b5676a2d9e71db7bc42e6d2ea7c46b512caee38dbe5ee0dd8b09c526f7c9a76a7c26fb46ffeb311b18df7be6c6307c115edc8d17cb76f3fed446c585d1e7b958ad47d10142886559a55346d17c92ae5ba1b2dcd04059b1b5846e1ea3ae72e767479d443d78c636f10c76fbe41730dcd4b746a09b4ce75011dc621b478dc2fbc54cd7e2c8a4b932291af1ff648ad73b9a6c5724b8f5f18d74f15b105cb91df06c5b173b2092d352f4df63470aedb266fe1482de378d74fe32ea352dc736b6bcf68ad7a8f15ffc8f6e0dacc2f349ad7f93321da7617c779ed0f4dec37a8ba147fcdacb3df06d6d345cfbf1e4737bb)
(br 110
(pk 9 32 0x12b64d50a631b34ab7d59c735c42a4d5bd1089965da0b36f415dab4295a34e2da4363af8837765b8ee494122591111edcde82139a8e3a1425d2cf197249da394509ad235de42e460fdf4235bd4ed66718f9d6a1771a348506f3c42e17fc11bfb102d6b738536786d31d0f6c7b059105eecd52d5bcaf9149089fe2284770fdb4ff718887edf65dde67885b49a911bd4c62c203d0b711dc36adb489fcf2af88ded7c58f354d50dcd37fc7b785c8f7ff8905e23652d936636de8df854d8d73f81afe70da150d49761abd76d77bde952ea7f10d30b54f3bfdbd762259b4a6c8f7af1c8f379dc495a563c52286fc50c7626b5f3b4da2105ebf5a18dd97644bbc291e263cc14783d6a5398e21c9108a22eebe310d8dd666b8990d975696c48214a12181d47c347086095486ad02e3fb610c7e6452f23159aec6e766f355ee5dcd91e05ad4a69b2e9ffc3421f9be540f23c5d851bc52eca5e7c4c1b9993855ce8f05924bd3ff1d8882397e2248d80ffbc138a78dd8445d37be2f91e2eb79c38246a961767b844486c906f4bdbb28dee4b)
(br 180
(br 112
(pk 7 28 0xe2f6535e34ea330cea1f95dc2bd34137ad26fc24da2b5ba7b5b3cdf7090932e27aba66195cea360bb7cc478efa364ffc8a831dea583d333fe573790d999e753c78eb77920d34566f2ad66846207ebe24ffd36b4bbc75cf37)
(pk 9 28 0x379341e0794dd5e5565255e8bfcafb7f8e07bcac5e267188dc5be895e582ec21edaaa7ae373df2930b8e21ad68e79690c4530f0b9b179b7005a3353190c4b78ad39e6505e7c6f61b2790a2f109ad217dbe33c2faf2584b0f2cb19be28e9172ad04b2e2f97779e2b2da3974218f2c3f591372dbc1ce06a6987a35c66d22e799c8a2e65915cec194c87d4da88607d96a8e2e1a960557d7799de5696790acc966698c790fd1518614d6cb8e1b51b326bd0d5fff4f81f069a1bca8cf51356906ed98d5f678bb7cf6b4498e4affab4d1af99922a31b5d4a361886d30f10f24cd2d51a76aad52d5f1e7b507d9ef27b9a89f57fcda4b524ad28503d6549467fef8da10d568d7d6a84945c32d7fdc72a2dc40e8a69a965245b2d7b79646498d0f9c0eaf8de1e743546d15ce1b530b1561661bb6df4fa9638915d48509abe1a66f0fd11a79905ffd3436f1b311a7fc2c65c0be710cac05738170902686340fb48aeda2ee84866d4278671d86215b9b5340f5775038ae439e5195d6970d09d781fa2491c7ff6703d062490cf9fedf57eccb49b9ea099b8843cc32bfc32481d153e4d67533fd9e4b06dffe23193))
(br 187
(pk 9 27 0x430c6ea36e3ba73da24d2c283d14f72acd916d46885af58578e58844d2a31c102c43821325d17ce1a7aa1321aed6a8b638762e5a9130a2c8b2a6840e76f9d8c5d3f57518f441f8daedaf18da64fb44d3ff0afe71d93745f69ee4189b8e37d761b6309bb6ff1730b2b6e265857bd73ad4de95309ee8d33f24c9bb708885c086be282c0b23e75904def189bde2433dc0e8b2a6bd06c926405a2935db8e119b17c1746b3c638a4b3851d66f4b26bbed4fe9351b44841e82b9ad7c862f97757c85060fd8c43b355a6835cc69a0eb33450ba95f15b627882f82d3566b76bc85678f762e9a14d59ad4d5b22e05bc4861712cf542dacd9e9bd86592cacc5c31d15ab4c69acdc2074d7898dbe9323cf8cfdf2185f32497142acea37ef59774b7c626898de30907b2cc1f0916d4f1f39be44f1216f14b8ed79474f4751b4d26d99afdf112af2c2cdf4991daf65a6acc437631b7ffa7)
(pk 9 27 0x2d5c91a76ea34fe3472566b40bb4a6c2b827903d08dd4edf0dcd1a6c3017921b1ba8d3fb5f5f09bb543fe31afb9bd3682021e9d905fe9bf11a634f256536c2189be846eaf967cbdcf107bfc864c637fb5efeebee950f47271e9cb510f918a4c6e756bdbf3443645a629d83bc53581b6fa9b5e849642d056ae3bfda6017e5c3117fad49942a71c94dc71dba764bd4f25227a76a68c5a7647bebcb4c517086d2a714d695385b322f9fe319ff4e359a6844317cb718d6fff6426d7cd5656b15be2368bfc3ba16bc43572e935dbdee3113266dc27971a4e084c9b434d42f81038ffa7c5d04f749b7cf6e33fc5f23b0a2c414a6296f4db87c555f69f4d52ddb57cf1e38ef79dbe050794d6a7b86da224c991cd30381ede3255f34da29b37aaa4dd4ae4213b32b4b13dc564b)))))
(br 161
(br 180
(br 157
(pk 8 24 0x3190d1aad7624ba8c72657d940e721fd1b55cf58f89e8fda931d49e747d9c3aff6a98c1ef9cea9346c3e0f69c42535aa0c7b218ab9629c699cc69fc4babaae7c6d65acca7b65c71561a484d5924c61e6893d4fd2822a93f6fe5be3456be711a281ca643eb62e73a94c3d47af5dac892df57ce8afaa3a96a3a8428acd26496bccffe7fb7c435ffa362a7055befea42e096aabe29a48eac6c28d8b2ae6650be90e7f9976a743ecf2a86b8f80e67d991f35a1f5699f99eb55ce6a2cbcd72cff5a8eaed65f41ed56780d4d67a8d69aa5d8c0e74fe4967cf91ce29426fa29486d67cdcbbe8513abd8f63da6abbf557c9ff3d9f733f3259f309c13e846851ce7dcf8d154551ea191)
(br 195
(pk 0 0 0x0)
(br 176
(pk 0 0 0x0)
(br 169
(pk 8 22 0x1ec9aa346bab3971b1d730a2b52c7ab2a2c6ae19d5cd9f77fb97619f306b1c31ce5fb161a72ec18e86cf6a5f42a54f292098c2433507a29358d29e8479e138f8d60846f3c1e5a9de64d65435cfa5c3ce24bd91b738e297a7accf563a6ae96cf5cbe1430d5a6a1452abee15f9fa924ab4fffa2963c7d8c53d4ba356385f5dedc4c28a3092e8dcf648d623e6b25e7c9aae73a1acd9ecd79853170786d3ecf630e2e6abc29112e359fe74c2530d6715d84bbd87a8ac9098d61941a91fa1d951ec140ff39f6f96f)
(pk 9 29 0x16f9ac86c262adb99d560e760dcba7fdf3a5870abb29ce74561725c0a39e17e9579f715f0d791d28d1ae87d26387691ae53171d0a24fa5c6b6595ee685739f77c792dbe84d1a6c6acf64ba68ec7cf236850e7960c71c4a5f4ff4b84dd8b97c299d9f761a1767b0607de6d47aefe2c03ffd1ac21b6aad46b9a83acf3daf257c44263621b74af3029350e77f711ce45e52b1a37c892716088ef36f06d8c9566565caf2da9e90a1b1d62dea6fb48fb3eb333aed469ab5ec585cae57a3596df55b8dcfa403f9ba58b615af5584c4509cdbc42466fd9924c607c9ad2793a211bf391a7488a686c1ce8d79d7a65589ab49a0a674fa124acc2da14f7f739c99bc7456732d2e5fa51a952a26c4c649fa0babff9565b2c71eed2463adb091a44363a4ff938fd4df1f00fcb42cf110ba6a65c7d6674f2e21a81f3a5bc03fe7f237a97d08573114aacd081f2ba3e74cfc5dac1)))))
(br 110
(br 167
(pk 3 6 0x37eca0ba5e47569)
(br 220
(pk 3 5 0x4aa7a29b56e9f)
(br 195
(pk 3 2 0x1cd4c7c5f)
(br 209
(pk 8 19 0x7f87ab6d546675b9ffcca6fb4ed0af4f14c55a179d3d8d6ee30c24d5492eeff47cebfbef86c553ef843d36aa5577b9b32b37f745112a898b57f8a7077c971261242b862be8c4ba932d1f1b1d3fc36e14150d4434c223cc5f10da44255bfcdf7f9d50ddc4f4d2fee27a5c84f0a2fd74a356afa490739ec75929b3ed0426e69e18342533a94a786c44f77092eaf265fdcd607f424f649ffd2b23b6d)
(pk 9 31 0x679542f8884c15fbf043a32f16b74db8c147b676904edf77d6a7f87a78b2773e16574766baf46b4939e83daf7df41e3bd6655525de2607977df24a38b4b0d1865f0a78d89f0ff31f32c921af8d5f4aa8c451426f70f24348bc7d2a8a22da3eca32acd74f8ba6171a96ad5186c0919d4a28a5ee09bdb1f175d5768217f2402feac13dc6b43e6d8fe6464cdf313c57cd563ac8ed3e474f6b0cf4fb4d92e0f295194c0fabd6436fa3b1f1111bbe9527f25ee27addea217c8ebfcc95ba6abbe3e739b1171ea997c24d474af3dca5cbb85e5eab77b1e7e155ad5f4b3e413e5cbb7d8e5d3d05f78c21a5bf9f996ad53a299b17c8fb684d584f69e27f18cb4f9b4a9c77a7b92ee6e136f49f5e5ff691aa9e1fce3bbc5dcb3ff8e58f64ff5cf364b8e52a1b26f99576e10bfeb1cd72aed227de9fe1b6d1d8afe1112adf5feb57086c4f3bd4b56bca8c3bd46b36d8fe78e34f2925cfb4db9b3c86927f856e6d27e082f35175d5767b4e1e18b2bae1bd716134c737ecc44994a9ac5782ff343ee5dc69574ad27b678e49909992f770a7c76bbc6bcca1)))))
(br 187
(br 195
(pk 5 13 0x29de5eea7457b8bec934d34f36417e6c6b9c2ea9fcdeb5)
(br 104
(pk 8 25 0x167c242d3b8d851de2f80ff386c74f3355585c4cc34fac96f9e3dce41d10d5eb1b68c75a53e582fcd94faa3ddbc0aaab17cdf63a86acb4fabcc6d53544c5bab81a3a5543ecb0be35ecd3661488e608ccde897e1171688d74a932c29bd65969b09ab7a412e75631dfc21e9bc726d0e932ad0f45c4de82ff2bc895af771c63b2cb4da54d61132c477f24e126b63b4444e14c9d5fe6f369066b4c76dffaa79cd632e215a60f086abd615c65a9aeacdf299d41e0dcdaae9e8b1ca7be4b897b567abd2a3a83cdac97308ac2ea7a429fed55e8d79e70d4e9a76e56abfe49b6aaf497e91e7ff749c874c616beb7792cf47783ee39d13b77dc6bbfc534712f2ae3898ffbbced62b0b94cb53a69bd0d1c985ab79cb4f)
(pk 8 30 0xe917b4e35d67552a539ace1ff1b53213136269ff7a6a7db32b35eb7c491730e79ee0df9c9b3a4b9af0744f86dc6dff1e7b1d36555e8ad1a4b9b18ad504c77a34aa617a8e56eed8ed7ba796e58e8a4f396af926d9f921d96ab77fcfc13fc72bd267a4e1279ee9b2f754453fbfe9d8c0bb18be0456fe74158eff4d8a1b3ee9630be27eab8e4de495f853272c7f8786dc34d11b44479334cdfd79be56159c484a14f394e2f88a081fe16798664ba836ce23b2505c7b55d81e47f2709d2d45ca7af279d351b6d3c935ff29ce84f3264cf8b7d789f659207eaabe17d15053ea599d262687a4ca5aa67471351c6cd7cda9c47cf24c2ea585fb322f482f765a85d9ebb3aff9bee13ac6ae2c9aeb3457f84c8239635a8c6bb84dbebb59cfe58ec96d796f)))
(pk 9 30 0x1be05db591de5094c53df1d7f9e4750a1b49a7b8f1f114a9c69b25d6e225ac694c378551a7f2d4f7b30f69e56a15a4452a69d91d29e07a71a6423bacdbcc295655bedef25c4f8d0e6fb9c77a215ee1b8fa7f7487a2295379a676087fbe5aef53af46b58ec1adc3d4fe2274a5f848279c910f0e64c94332ce3f7842b1bedfe42793bb865babcea2bcc7be318eeb54da7f25fa4c9415a6ac8aff4d47e9dc703df6c904d67f7b315a35bfbc7c3babcadb24d23932c450b32c2a7f5eba7845699f84d35a472e3114aa6d921e8f7f2359bc8e863c83f85aac923ad26f8d004afba1f70acad7288855791f723fe5cb9d48e709f6494d8e4f647e352bea9fdaa0d91b7107f216be18c4695429b648e7a4534fefb8511aaf6c53c3a3edd2c6cca6aa5f2968aec6b073bdeb2397d25d1a7bdbe21e32925c8dfa6fbec1069f968b7176ced59aed5fcbab0abf396e95a5c79232d1f42a7f23e394fe492e9255a366a9e31a0ca83a97a72c91ffa4baed468671c518d694691086ad46b4a543d1ca2a9d92cb25c44860e759bfd763b6e2eaa3dd6ed15a44c2d396b742a7456494c97110786d6647fe89e5d51bfe34f274ffb246a18be6d))))
(br 121
(br 154
(pk 8 26 0xf38e1a7cf8f563ad0384c3bf6c0ba14913cef12cf2ae8a4fc7c743a5617cad6f02d42b2ad17791d0bee13795f44da05e3e8abf7bf72b5745635688d64f0f30c710c6561dba85da3f5db70d4b0ad64ea5968906a590cec4f13c5f8627ab8d31dcf8f392d4c07fe95a69a7c2e8f87a1098de63950ac8fcf9d075288a842262f8ae6f863ba6f516b7f5457221304d32950ae638ec174ff0d0af6be065e8068fb168a0f24d90be6d9b09e4dd6cfabe6f522157c74dbe428e8e229fdb31be846d43f652a24cda7c1c5ab354df0c9b64a182fe641764a2a6d0a1d807a49ea47095e047da7b321359a6e3e2bc03d2de169b4444f9545378e8549605dd42ff95b18c741da1ad85f325bc06f225fd3)
(br 105
(br 102
(pk 8 23 0x61a693e463f35dc8b15be906b5c727ee4fa781456bbb3935068c4f6180622e96150f815078d095a5dd2bcd055c552eee3a7f849e8f81d6621e3319a34e958f067afcfcd8ae4f1081b6869abc5107cea715a54c32b98f1676c5d4c762daae38e1f3c3ee185a0a27cf9beed641bd186da0fe54df70d574d8b02ac41371c5433a785f9b420718ad88f829f6f0df8bfa67181f7c0a432df9cbb98be8ac8516d9c8ecc8868c1afce47d181d094568f1ca32dbeca3619aa031529d9e4f5d31892e6f11369f606e2ce3ab8bd2d319b44514b72a478b51504da15fa64b)
(pk 8 31 0xf392c31fbc4b47b16492b9ec2b3dead7cc67db7d352195c265d56e58c617e29eb0784e100fce9e15c69a14503e0724b1656134112f3c12d5fe161821aa9ec0ea7abd25c859f735dd4e4f30e3e2b94fc2a3ed9773560f18259082ba3ea5a2b89e8488ae47e7ecacd9227d1e072190ae38f9a601d3f4fcc8fbed5f0fd925388acd8b82130ba4be38f781b9896c2a3e9f709f6077d62d3c9f418b341311018039a9e8a61ca8820617d2bf4c9afa64d25b2c44264cacc8ba28fb7803e3b9a87c5d424f826d6012127d7c9fa320ab85f5923e0e72e8e74358249968b16ed90586b30988b8f362be84de57027e73ece3fd52df4cfa73735db59b68b9d0f8aabec58c54625b8d36953841cded55b))
(br 182
(pk 7 31 0x159d94b9bce8d7d343ee1fabb6e388b25a69d42617d5f0aa8c259b55a75b212cc68f2c457c633b8c052585426ae27fec13e9feda57b33ce17df4d4e47c968e3c92c7dc7d6c36d92c92de46db34d15be9e2c9a25b79c6df65954eb920147c7780df4ceb363183f6f95)
(br 169
(pk 0 0 0x0)
(br 184
(pk 6 22 0x4157a71c4a4ea448562c9721b45ef67be85562d0cd84c750fe388b5056de4de6f96c9609a39073295)
(br 187
(pk 8 30 0xaa1f84f542d3d4d5e121a90d2535ce134905462ad428929e5391f65ba4846b4d44b46ea95e1322791896d1acb37d0b639bea7b8d4cb01e69d5f43f59bd0d011c98c9efa64d2bbc567b21a1895e32ed9eafbaf4042658be98458f0a3d55e4918a7f0996de4fb0b81a8be538259590d1684d356141d3f53cb2df4caa6ad392cffe13556c710befac6bbe062abc809d5668f0a21f93c0d5d2131116a5c5392d7a8f43135429a5b0fc44358d5424407be635982fa383f4332cb5f608b683990b757d49224d2fbd0d6e25781a8d6c6a1ae857d33d8089958ec617ccb824b84d8520ddea7acc90fde01183f516a3e9f9e614872a12ca7cb6f15e8484c8537a6a359857d2657a9fcaa47099bc856654e2bd8d3556be9ea8529eb6439b0962de3)
(pk 9 35 0xb5c623c9ffead6655f70c73d212dc6fb3a4084255479749635c1ce17d990157e6a75679ed3e12e34e91f84c7fb8c882e1ec58869f4b48f12caa63e5cfb822e79a2bf25398c1e25a0bcf09e7b313c3159c1215e56cde2d9f4b7042fcd9c22596cb53e0217d854d51f38d0a57805f63ec869ec5be138dd5544f71e79c3e474b19589e2b3bc55588e37d84349e1449701ca779f7c69a7fbc05df60725b1808fb1e8542f9e6bea34f95815f935c45b3d33828eaa7f1ac2aafcd4f2ea6fbce1547eacb6c290c0c27ef8fc7aef81cf68fbc96cdf9f1555ec28850c9721423c621ac46fb8e45fad7c2f9be3f2780c0d63c7bc079a4b29110be752da3e342b6f13c6f2def87f2a23fd44ce99b23ecc4686abed2a85e74fe31f784c5a430fcc303355be139b10aac5f29f8442e18f05c889e17c769b71ad8b7665304eda0abecf215c26f09bfd1c79c0319ec639412bc7792c25f57d7ae18d60217c5cf6018aa17905c89eb64c371ce31dad823c73e3185fe13a91f03a08098d1cea5f71c2e1af6395ed525c45c64285f590181aa363c036ab8c851f93e02e94fe525b9b37d6e582d2da3c96b3096926f4dbefd3)))))))
(br 171
(br 169
(pk 7 22 0x177f40fa3e71cea47fdfcc676119743e735895f652bf2649b19c32dc52d28311c546e737b84275e231c52b854c27b8de7c8b8b0e9d49f2d919eea67f86ca675238286b1698d15261e1b8c6b37bcebf405bb3fd9c2a41977455deb33a8d9f57b5ae9b080b8b2dc59817de9a755cbb27fe9c40a2fad1cf011acbb5b9a892a631935570f0164cfa70ce83d922f9e2577bfd3)
(pk 9 30 0x818ee5d5608acff1fc5be39d3a90a3e954c71de7d397f8567c26af91c5f7f5538d62e71d2bab527eaafeaf6cf79094f2c9f618bee699dab37ffd1191daf65c10aef7abe131daeef14fb735f15762cccf09afbacd091ad5f23291650eaaeccbf14f455b24cb229fd7bddb7f843f56f73ef855c35659a6ebcc3a37cb6756e61f303010ba8b6d7a97d24efabe2b53635099621521a573bdebb453ec9f32695a506109ab1f34c3ace43f262672c723588f1c04239d33b296eea659be749a59e9356949d54d14c32199722b3c24be9e76f8e9552cd36bf7c069f33a290f98dce22d8b271eedc35385f07b5a9010a9e2ebbe4b8eaae768a73e13218af982f819aaa7b72690ef2e5dfbdee4167acca638b8e9ab248309a4ceabb0739ee0a4100ce9bef56bda2029a9fd14ce5e85f25daa9fd3593852697bc8e632cfff98c7cb8156921b3fe99764f119ee78ad9d5af20c24e78cbad24372e034fa09927d361b8e03213fdc703a79f4c85cc8e436488cf71bad9d2cd3e476ffa37cfa9e8bcc0641d962c4f039ee418e232e057d32be9165fed79fe74cb3aa4d14f720c710147e12e92990f98fb0520d1b972690f))
(br 176
(br 96
(pk 8 24 0x8219c41acefba546599de111b1f470b91f312cb7c62709d0bad28521bc4df55f9cb11f68acadc2ed7b8c71f790dfeb355a34ea0639c1fa3ff7cea1d6711fbf9e57d167fd98ea0e21731f97ddccec63fe94e4c15adc3b26056791caf927a4a5c1e1387c906ac3f21d50891b1f23edfe601a18e201fbc0a158bad2b77187f147ffbdcba35bc9a63c9086c6d572e171d18d63809bcd8b86750f4078fd9688eb26a31d7c9e75e5eb86285a036bcde1ebccfe2c8e94d8cae846bd8c74f5fa1df26faf805756fd9bdcafbe87501fabda554d5b814eae378ff9f5065795fab5905fc91d08752a80f550fe5f0ac1c3dd5e03286ff71eed89f586215e2d103e4920d64f72bbcdf715f923b4f)
(br 106
(pk 8 27 0x5e83635ecb96f2661bc99f55f43fe17488fcdf79f616a69306e121adf3dc61e7fff54f0854b6bfd6be709bc629a12fcea67bd061c712efbc9c689aab8afaa4f52c84863b3797ddaa4a23e9ded81c6e4b1abc703e2bf6cde07849f4361507aad6e4f6196e2b8ef0a984b27dd861fbce7267a8e754866faf8e7aa4b9f6e94ab8dd88969337a0c21c99f63e7dff4256913d4d56f31a063559fcc7a278e4e66f857e4e8a54c3bc2424b0c5c29a4f3cb806c3384736e73ab2af3c3d02e58d5e66aa1f4fe61b0d1c43f25af5c6b70bf142d2beedaf57dd140c01f9c7a46fa8f781aa99646083dc9)
(br 91
(br 178
(pk 6 14 0x8ad516d8e3acf237fde21ff2ed794c9afa9a68a2e6f23489cbc9976d7a4c440a113a7b29559259ee1cb)
(br 173
(pk 8 26 0x10d7d6e32e6c5d8afb9263d76d960c73d6ffe709d2cc75f565af3a95f8d7b94c5d9a674ffb988694d3c63b2d787a2e3c967cebe763ddd2ec5efa30ad760abaa6bfc1c630ae9ad7dfe1fd3ce1699c91ade8a73e638b8583117621b33a8d96af1bacdfe9a8a29c98d6fa73cf33d96fb2c8ba3c75ef8f8635b20f5591f35c5dfe1d67a3563fd72e751173c628f59707b973886c7df7ac7d51f41d64f565acff9288f78a33d1799f6a361a3ba3d5667918f8c6bfed3e38e5f5446f3d039aeabf3875cb9d4ae034e4cbcf469ab140ebb0d9edf2298363152f3e4c658bbb13dc171dfbcf69ff1a22f2e23e749aec37af1d3ef32e358d436531d7d62c434de6e4b)
(br 167
(pk 5 16 0xb2e1e87e35abe9fcc6b35db5515ef4d47ac7e6ff)
(br 68
(pk 8 21 0xb23c787993cf7719cc3ffa17453ab9d56214070b92cbbb32b84b9a90862f157d9642b379c222e577bc684b1dff46bfbabea59a61e9ce3ec972ee12df784b051679934e86de26aa12c8ebdd4cd53db9b2c6b9f6e36493c2e3edd8b2cb73c422379896c6a42d957c07b302b5436830d501dee9fd1e35b3d76f7d9789769fcc728aa5db9fe25d18ffb703b3d4b18be88a2873b752f859e317d3983b8c858f384155f649ee7aa794def93)
(pk 9 30 0x2d7a98d34679aa78ac7166917298d70f5c28f23f3ce6cf1d81d1e41db88f75c58ff7557399eb1e7bb625f716e8483114d5c2cbe65326a3d4799ef681efa3a0f91eaf74c17cc8f7089d7fdc27fc786cf567f113cf7f315add9a59e0c71c4a6bd33a95d668f6bfb670b4cf2721ce49c31401af3718e4fb7d7bd071f3fccb4508b1aaf5c66c3490a35c5d9247e4cb1def1ad50e322bd1aecb17e5c361eafeffe27abd31ae4187a6986cb51ff79ef1d0c70fb2d0522bb13ed7dc75efcf258447fc9f31887e1b02bc8f727db82e6eb2ebee79d55991e13c0eb34790647d7edf98143625dd84b762bd47c6e8d718ed66c9279f693cf1d42e7b97efea3934ec8ffe7ef00bc9d5781ff0a355f4571a8c44e3933849a756e1ea28853cd30b7426999c753fff98b29e2e47bb14d5cbbde0e485ff1a1b0292f5e12cab9201d4b454fe3b78db96ea40aa328d4c5ae18a6ea1b1d72ef705d1f67e7)))))
(pk 8 24 0xe39d45675bb8dcc4aaed8e4378b642b9aaf8e2a30aef75181d1be40a177cac8b8b2d52b8f0dc21e1d105d8b249ee050395d47e4e8f71d028e275b30ea8ffc1782658afdbbdc4b412dde6e771cc363529814b10bebc213ab47840a076bc3125bfc86539303d47c92529af7bfd92b4a3cde3dc968af249c18d0b9ccb4259ee4902a0bca2f088d15f30181433d5a51e9a47bdee93d53de0358fd))))
(br 157
(pk 0 0 0x0)
(br 106
(br 191
(pk 9 23 0x1344206ccba40d7d04206569b3e3b614788be57222ee75bf6630b553e5bd9a35267daef1ca2ba7993ef20a3e9b9b196877cf0363af133f372e68a3e8d4d4ff937f0a05298afdbe5b3cb7ab14fb100c893e1d0347fe9576939b0a7907240f186ee37c3d09fdcc476fa733a27f890df4d156cfbfebb00e35e3cc86e5d928272fe779450b56cc2cb38ebd1f52e066176282e5c86cb0fc73f3f964a283f5b3a4691614f3693eb98b4c6e920caa0f7bde7ab0ee0a4116a2b2445fdc99fa64b08c725ce87eb73c4c74b3c7c84b37387352ad5fe98259d6484c2faef19731ac7e608cebfe1f0c7ef7d036bc8417c13bd31aa7897e67d3ab593fd8cec40c05570dd077606ce80de7791b9f586014ceb4b44e81fdde9225fd308ce3ddc3e0edd985560579fb1037f4f1a8858d51f79ced59a8d6c055320eee1d35ffe1e0f41117cfa76e2639414ab24851f3992cf3a784b1848b39fdcaf3e7fe7843cbb3ce5c967629747c0c6505936d)
(pk 8 26 0x2febcce42bbaf5d2359546ff3258c2c60730c8b1d8069a6112cdf57fe98e2412322c0fe46fb21bfcde40d3c12c5bcdaf02f1c3a0709897929f00c03bbb68a4df4f36ad85bb76785b33d3dfe63df4f8b5844f01dde2dc3e458ecdb563e9e78ff59e67d8ad6909abe8217cc67d30339a7a7c3ef86b67d3533a8dfa368dbfefa3d99917d3521f320ca4ff9f00d544f491ac79ebf9278fd3119fe4b9335e6301c5))
(pk 8 27 0x564d23d97afdf68aadc77d33ccf805e444864f37f30eb0c0e4dff2dce275519e4c46f13eac82928d3a91655f921ad9cec8b9d08d6e3be9a7cea4198d46b490ca63a059320a37e884836e6f1d56c5b928a7937ffc055a635043679d10b569fa5a6aca67d46910ea796993258840f85c831d4158b249bc6f7f9d0be3b1cce2311d45a311fcbad20757cea43f4ffb236225bfd0f87f5eac85f22c77af1bdaf21f233eed8d58623ab6db644b2bc26e657da60730d462acdb64b9c5f0182fb0d6cae3af949964c7af5e8b242ab5df79af0bebd79fa655e0900dcc22daf79c479009dbaacf9c4f7d3558d8da42d787663752bf6c76eaf44ab27846354850d31c69593e744259df0f475af7d372e9fc17fc98cdb6ef7)))))))))
(br 154
(br 108
(br 127
(pk 7 23 0x6493bcab476e91c95d35116157a032553c5f93b1b7b0a9f254d44f918d3190ce76e5313eba1e6515b1be45b58a6c28156fe715c093e530798dc72727f86298a676bfa5bcd384ec295ccf6913df5b4df12f31dd5a3b29d9cda43f95ea29e74f27ed2162498b37cddbc456ef2bf29d097f7a0383d8cda29abbcfd7)
(br 117
(pk 8 26 0x4937e7c16bafa524a2e8959c0ee389429e148a577c7bdfa74a99c0b3511a442d3f324ce5450cdaf2ae02335df0a814ce4a655729f9c22fad88fa0f9442493515df3682d3f5cbcbe83c0a57dce2182db584bbe15fd5dc4b8b36b789a9bf7d6c5f8bade4f21beae715d266c4f0f58e63ad13e6d01a58d5cdefaf2c5d2cfa0fb48a726c098c52925b9f19d0de5774d49ec5bda37daae107219ed36bebc9aace0aa90b9e74a9fad20f273542ffbe45c26752c925d13a7c8d43a719d3cdf6f09db417fa1ae8e772ee120d5a61424da9f0b1bc864f9b09ed276f1)
(br 96
(pk 8 19 0x149894c630283cdf3156928e94d5cad29dce2bbebed3625d2e9d2c5a59bb4b6377b45d33dce56572dad276854b9d691718c88c66256f9cecda37854a6371d0b888b41e37ada2c1d8095f0e358518fac636f1d12db82d3622c764b4e6fa971cba6df79d96a731e495af3ad8ca445de1b288b508eb82dc3454d81efe6714f7d693b45a226d1db669229862a42336b1df486e182ba710d58e42f3a28e536433b3a5b4d50be1)
(pk 9 26 0x172b715cc5e778a123a4292ef2fa670bb8e6f29929da9b15c2c6e539ccd71de5505bea6c0af2672503dda9fb8afc71921f5a14ee3dfcd54aae071bf5c5fc94a61705b8486458781f5af137bcabc6327b2405667b4049b5966def12cc2dc7252701f2881976513ba725569da61795a49e02b6733cf7f33995e4aafa2736b42a431a9150bbcbe906e62d369380dd6014a0692b88b4416b4acc74cb4b01e62535fc85614274a75fc4de9b01fd72985c06ae253a3ae2e16ba0bbd72a29a9ed0181f62cdeca2ad2495a6ca54b03af4eb9b9d7311de1856c285653addce27ae887c26a819d74da9f98a6942bdfb164a03f38068de18026f296a8bae60327b844f1df0c0d2bfad71c6bceb327095745c74306574e2e9a99492a35d6de7d8e4f3f3354b5c339f0963a79c336e30b15c1ee9424aa4a5d0a96d7390ca6fa53a1215079d8bfab809549e6d606afab9cbaad42497595ac63a170191df))))
(br 124
(br 110
(pk 7 17 0xa314a9a96b33b4e1f09bff4c76bda75dc30b125d44c70237d9be99ed4adaa4ae76f9d63ade9b1bfb51224d7ce7d30b5a4df1b127ae37cc743e0e2ced58621fa725811a75276211179c6bacdeabd6644ead3b49e110df58e807f4d690f)
(br 100
(pk 7 22 0x1e07811ae92eb29fd03e4be3d36659a407277d31d0e3839c57b2a29574d43f75a342a578ed3ad21b0583c14ed15c036ff547174a96ccb1627338547785be53cfdc010798e3ac3e7d4a9f21)
(br 78
(pk 4 7 0xe13aabbe9f4adf4c4b29)
(br 80
(pk 4 8 0x14afc7625badf44f4fbebab862b)
(br 105
(pk 7 22 0xac1aae2ef0de7b55ceb489f84ca6f36bac2b055a48462fa5379c9be1cf9285c3626a531585e1c8444621e05fd303c162b7d356b8c944fdb02c36c5bb642f2010356e9b5ce422d05bc8c436b49621efa6e313badc3a30440f02e3254255c36f3ae775a7f7ca752dc64b)
(br 72
(pk 6 22 0x1eafa33cf8a95ec188e1a2ef93c85c451bbe79eb93298e84080654621b52c5bfd523b12d7afa6a3)
(br 152
(pk 6 25 0x21e6ccbd716b69377e1e5ff33397e625fef92bc61c46c63753b580d1721f2f9377729bb64952c5625159d42c2a7b5c7)
(br 103
(pk 6 22 0x136c5abaef09114697979d353389ea7e6f3da1552e1dd687dc77d27d15c72644536a7114adf40a10849bc16af79d4b15c38c43617a3)
(br 54
(pk 5 13 0x9ce8712e9dc2518461d5a2763758ac87b50f27bca9637fd)
(br 48
(pk 7 40 0x156a8d1594cde035b88b9ae4da187ecdcf87e2b6d784679524a1f790573e4e29ccaeeca298e6d630d15572641685d708698b8eed94f4b14cec154f00c386c15eaee5c87fa49eedb858b79c4e0b7d56916b9c7103436b4a1bf27ef44b)
(br 104
(pk 8 29 0x1e4040f8af778baa6539381e434fcde2d139b5932b4a29dcaa26cc188d3b34a7e436515a40ba86c5203f42981b530dad0e20bf56e412cd287c0d1db2895c7501119b079243f3ef085c4ecc86d2b3e1489d74016aa137e13a98ec86e12ad3ab56afbdb0e29b6d02202aea66a14ee53f309f5bd6e550186c37d3ae9d7ad2b1ea2d6651569b50db985c714d49f6d27f857ea31743ce470879d6220ac146d0f6519f76d996094c7b50ba569febb34a54363cdba905752b54fa9805d5c61b792fbaf4caaf2bbbb7aa9ad38ba07dabcbb6a35fb849c236dfae032de551532c600b7eb770ad26d0bbac1638abbead53f2d457020254f442577972d76a2cd29fba1f5a56e150ba7e0b750da78bbc1a263dfabad55a4b)
(pk 8 28 0x1c33eeb3782dd76fa6cdaceac5bb62593c3f795185426b4e29632780dcbe0b12ce73f928e5531d770ba7d5c29bf4d444da9b616dca74305469efd36270590f848b163abb16554a888ece2495ce2b0b4073ad572c6df3a81a5ab7e9c88cb8b2d66a6d611edaf4229e1d92c968480a55853195ee6eda9eaef0ee6aa329adc9af086d69524fd684f5715ca5734f365899912d7736b278a89c170e5f83a6ea9f015d29876364f12c8b6095ce95eb7d0f))))))))))))
(br 100
(pk 8 27 0x7607d7d4664897019b078cb838859f7f703eee4ad10ee864dab82a0f73a98eefc6222f38b6364d7449b653c41b9bfa1709c0dcca30b3b60d81ccb80691c5a12fa12fa1f0f3c413cddf9ce9c1b1f93cf3b1b0c0f4a3de7b05fabada2e6b5572d40a4a0f732dbe8ed08218343c05a2eb3381e4e788a8da85f41653f3e10dcfbe7af8fb74e7dd49fcf15bdf27f730ab7cceeb8ebdd316b16df70ae485db733ae075a5be9f3b5b1d4f15b36b30c2e94430f5dc9faf8eba54f82c2ee157129d75bb5385cd6a0775d3e4fad9d70f5dd164fad41e07630b6968d49f55f065efc9bfa0ba1b17f4ddb07b84ea3b018b714299fde2d576d7e3bb0d7aeb2527bb4df07afc9ba59d)
(br 120
(pk 5 20 0x7f312dd6b54d41eae310a9953f3a89d280caa217853d4b131d3dda9fdc77d351bae9f)
(br 110
(pk 7 23 0x6a81f7b4e7697a0e07da4bd25b244405c329215e563b7d09281c6e29939da719d2846b0f0077fc474bea7e4a9523d64fc6cf1b48362331cc300779a758e4b31dc756984eab4bac84ed25a7860cec1a95309546b79759da25b24953fb86221beb82a3b7b498e8aeb9f)
(br 80
(pk 0 0 0x0)
(br 117
(pk 6 19 0x1258ca30f295680d7561402b1a14de7b5be73fac66d29f840a373395aa463575a4ab273d70ac187e6f215be7614b1815282c437d9b)
(br 88
(pk 6 30 0x75277086d2a41b7c1ea73aad18f7e79177595d8c7795586b2f8840c563afa64ae39860770d36bd)
(br 78
(pk 3 6 0x76bd2b87e9b1ae49)
(br 86
(pk 8 28 0x1f6ad3e15a92986dbefa12f89e9fe663f73edfbb3279e182770d3de1a5994f87ec7dd8b6f8b93e0622cc69b4c9c31a895c0f7914bc86cabb4aee3b6a938dfd6eb8c63729da84f41f3e339d1f693f0d360d02ec601f9c6327bf0c900a78ed16bf77d0f5aa4e2e93f99e56bc3116064f9e98e18098d3515b7d6a9e997501fe416b54da52a8f20d17e4ea4ae3b3ae1e7b4057d9f3ed4a5598e84fbf4cfb3fb8ebd)
(pk 9 38 0x17f995d65f36b12c99097d9202e69b7904e9e6fe5f796a84be4c8f4d7eeea4a030a5d5ed4213c7227a276aa6aad454d9d4ede5f4c1a3a7083ceb7d035ab70188b24aae6955394ca436f09d8a43d095636568a8de743bfa60af01b076b8683ee55648963b932f118b7c764fbe8794b16170dba81c24e06d49965f4c701a162c623b7b4e15aaac74365201b99da78fa62975014ecf8966e03dc285db19c5cda037d3291f8ea1bda8ef91ce7de4ea94b57087e556494b7d18e950daad5b7e1493ad55a2b327c955f4cb54bd7630acea0f24de81727daddc664f6a12564be98963aade390901afd2af396a997301be5c74d89ea4031b0a89e9402771d7d35e8ed5c2b173974de57f696384ed862c7f22279e1010b502d54fb8e849cdf259486c1da7b8e4337baca8b0d0344f271d10f0af48b0881bc9be4b1ba97f5f4f862d2c6d57588924360257250eb78b67f)))))))))))
(br 161
(br 152
(pk 8 31 0x479671e9fd9ecb33b9874891eb7e27fdfb8614c7ebc42da9ff8b151ab2ec109582d520cd23ebfe23bb06076797725693e8d7b70e968ff665469a91f5f1d9e7e62259d5954e33b8e51a47b9ca875760ad2d16f3c53212ebfc8b6c96656e8a6d25d562d794fee6d7b449c9be3936b33b53f88be89ceac185ca61b5a515ead5678dfe6fe411db5e1e124b4da8d4d47271e495eb74da3cc9226f4303d777fb257f0eecd5c61966b641ff3b62b22d4617cf2e89fecd49ff8b2d36ad781fe45b9ab8e1ddfc5fc3d5cd7cd2d385166b6d7b16948f13e88af6e3978f73649b56e4ba6a8d65932e921b06bfad2d16feb8aab7bd)
(br 172
(br 171
(pk 7 21 0x944a95361de564b607cb1f11d509d2b579099ff795694d056d48f14b8b39bc6e71d9fe92615e36912af53df1dfc25f16152e1c476536fa34acc0ece15e4a0f5aff96e779e57f573fc1c77351d3c6e1368760f21f2291fc5b6703d5d35664b9ea0f1ae650d9f61c4acdab54d43a58f8a494e65357d1)
(br 179
(pk 8 22 0x2afa6cbfd7ab3689ff04364a329d70f599c19ea906e127d09fad3ff92feeb3ada2b1c9757e1a46e79639f744d659c78ae5fedc0e50d4fe678efad1e499a9c659b324f9c0f1d0d9d897564766a3d0facce9b503d281e21f23f8078391a4fe427e97d1d0e529eb1e25cf59ad77cf5ff0b65927c1ba5f5d88ebfc94aeb347b384987e0c7c41abe8d287569b5e5f534ce1b16c9cdfb338cedd8b992eb7f1)
(pk 9 25 0x19eff5b13afe7fa650e67252563c5d5716c6c5d75e89289cbb078504307fc1e745baf7ad922ef624c8e925d24a954786fc855f583c74769a84eac1bca1c0e572499ca6d47216d095d85248ec72b1de66a10ffbb63b0fe497da1b68885666a6d7960fce174aef3d8ed125cda4a3950d5fdd6a6b0850e6be85f69dacf5fc1f6909cf3695a8dfb2bd5d16bd30f80e3f99ef30e5dc0f8725cec87393a4df1d8e2b5f2677d25c0f1b251d3b7662959421ace56c6707ff8724bb6964873b831f3fc83f45b5992eb71c5f472a4295bf246be8e474ae87256721db4fa762dda453b3e20feb21c92e68e783697acce25d0a8733ce87563b3d66dc7fadf0aed8ed6a9fda2cf524fe74f5ad5f68ec851dcb0e342769ed03e52b31dd8eb71d32d299e096392e4299ce984a495f1489923d2e1e7aff963d2f9ec83966132fa509bf3f9da49f38156c7e365f5a551e4a75e899ca49979fc9f44bfecb06fcbad6453bfe27d1c6850ad15fced2dacc4365fe13d595c1eb5b4f3)))
(br 176
(br 151
(pk 9 24 0x5f96c3b5793f04e6554f8789cde573d4e14f84f690bbce76220bda82b82b6844107b5f7b3f8a5af4a51a2da2295a83c524ba2bd345692186cbd039ae3b85efc4aeb2bd7f3f90fa7e0904b7fe4fbfc9484afbf66139c32943e4f21aaa657bea5bc4eda5249beae0b99c991affe117fdf8b69f2979e115c76274f8797e298b83ecc307d257ea95dfe225fda5e779abb23a81eb37b5ad207d8e4d243657e4ae7a8d2459515abb59969a829969910cb4d90f50a5dcb2abe4b765d58b2ed7d627a7913d218d03ffcb2ce06fed7368bfdaaeb659e47b9e14ef83c8d75559673cce21d9967c4abeb659110cab6bc78b22e670288974239e7b54f5831ea9a8baaa8647f365967a4d7ac5d8d0ecb6443ccf37eca99fe940f11e1385e4f346b32a2654f8ecae3615e0c7b1d7a8f2ab9b25c2388886d6621b5b5c4306ecc5d42b4df8940f9a88a7f70a8d3f703ed729e14df7f)
(br 157
(pk 8 25 0x4feaeb33acec6acfeb64ff65c8b22b76592e1fcbf7a31650a990e5aaeb35c3d21fc9969fe92cc3d75236f47583c8b2efe1492f67361ae2874526fd9f886da259912dd32411108aaacd0828ab897115af7f089f5d4237f65af69e93511eb1e2abd2d7f30cebf917326b6b957d20ff05d79e2ccb4a35b27eacfb453db0a3df375afe18e35e6bb9b0d0f515ea4c966ac775fcf6eb27)
(pk 9 32 0x15fcb591c476fa3b90a8fb32b1fac59e6cb75bfc992ba3f563a82897c807f9a932f9732f06b49eb6e2514f39b3ae2876eb73cf136948525caaf630ab1d997b7da955a5a24ca3eb725d8316a2b2dbc8f8aa876f1acfb7325e347b3786d1f67aae3c8d237068fb556ecb4d997cc6b26724f12379885ab3ed3fbacd14ba3ea3085414a9fc77a4993c96635bc8d3079ef53b8aa3af5597059e7d92ef6234aefe4e7f904a6c74dad24c88396ab5e9a6ab7299cf3de46b3d93fcdb8ec1a3cebbf935c9d51cd0aeb8a2fbc18d39a5cae8fde85a6f1bd4b7fb0aeb4d92af59257b21725dc7264e43b8d69aa5472bd10d08392e65aab615175443693d8af9b7f8afbf85a553dc790524972bb3810bbf1a3afaeb2725d66b55183d7abf9f69a8d18de6ff5ae394da18fb55badcc867571c3af5be8e2953d88766fe332aaa42bfaf0d2d706591dd0e555a5140ebf90e34990a61e9aaae3cbfe7986cd91)))
(br 76
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 184
(br 151
(pk 7 21 0x3078342e7a13fdb4dfb2e212bd98f2da5521a36a506c940910c88876e21e2cf207dc3c3676e8887852ad6e559a849f3d62f56d69f1149e3e5699fc6fc7b795f68bfcce5d0bb9a8ced5fd677e0ac9ad5834b5ff2e8ad43360841955bb3d096eae6d2dd3ff59bed57fb797f0b8a2291d35ce95273ce4d4be20a2276153537acca53e537b12e8d9)
(pk 9 25 0x354fa7d9af3e29a8ee5bb7e3d7f3fec8bd9b7fae894ff52cbec478a9b48851e8dc59cd24fee57d6686ac35d86c7dd66a93575fea32d9f4b7e2e66ac39ff7f03bbecb68f42ab57d0ee718e7f9ab18e8f47d6a78cfa4bad7a4cb4569e305af62f62fece35e5567ff191baa5a51fcc4fbd9857f9fc73046a92a3eb75596e7cb49aebfbcacc0effb24c96745bc1b59f9db8bc44feaefb32c59e4b63c0e21a2135cb579379dc06a643bad556e7c72346b65b9932ba004eaa1bf9cbadfaceb7365878427067da7f67b983c6b1685a526f5ce84f3f8eab46c9e2e93d9545ac5da459cb7d5aa97c3590e8f5968e0cdff1e33ce656f1f271bc72d167add5c6f8af8d2cfd15ad40f93994533f965bd7a09f8efee69b7fa19c639468df4f5642e29fc6b1c89ff33bfcc95ff16ecc218dc58e71e611c8d75f1556629fab765f8935f62bdccafc7d591e7fd7e6a2d4ee8f5593f6687e3eeb3a8512221c8929bd1f415908d593e95ff166ae1271bd966693492eb67ac8dad0836ea07ffbc4436f19a797abfa60c451e6f26f9e88bff1f9208b48f22e6eb08a6d7f9aa34727b10e450cdef36a269121b3cf67d8737bcb449be3b8c23575f6d))
(br 151
(pk 8 23 0x4d6d516ea9571d992d6eebfacd08860e0ef0feb043b5433e167aa5bcb39a27d0bad283d5fbfccedf4f92ab82b0f25d10df3e2ddfcfe2d40f8221744862da9429fc6deb2ffbf9e4aa08df5b5dd3e82a4ae9be25fbfca5511357521b444569665be9fde26f759cd5ab4aad3fc1d7814c9dbf7c1e29dfcffcf14d0c9ab397f7b49f4a412225d1236d24df1b22d886d120f58788528876a6bfc4ae5fdb40ba15e2bfda45a50b78aa1bbf2d25bab37de24ada6cf9)
(br 166
(pk 8 18 0x10c1e8366bf788ee2143eef2c1a3ec34f3907acc3db212959a6c7c8617f83b5d13ed1b097ebe63b956fa46c7ed3c601ec3ce7f3986c9be70ad25677f3a4ab429a3d61b03e4a52594bb328faab16214aa7b48dc34f1b9c559a873eda4f3a22bc3ccca5c0f4910b64b57933ac9b50c525ae7afc750eb20f7d8f88442855992d596857bcefa6d47ded993547ab725d14e3c18ab2a47f2cd5e67d47d0cb2b5d16f)
(pk 9 31 0x113d6dc6c742ec356611f102bde5a452450ee5d2bf56e664b36179d5842b32aabfde8435f339fcad4fa2efc3ab490ef4859c28d72483ee9559f3cb3d5ec87f161d72ee9156452b968d3d815e7acff57c259f07d2a4a21e9aa2aff736287dd635c3d27f95bbce79960cabb71ecccee244953bb7885046ee8566ebcf3548d358b8adcaabd659ec6bbd52ae979d4e08c2ae1fed55990f8360a7faf8ee37caac9ccd72afd5c70848b2d8362d1a61264ae95cf9a96e970f68d15c10eb46d6c1ab7bc05b52efe925de63e2d12e4f97ee619843da2c293eafbc40d4d64435d97bdd607a34c2eb215e2cfe616cabc9bc6f417b6d1f475e6e1b32d1594d6e28d60d0e35cf6dabee9574bde42954af5b8972d37b7ca50cb72c83c94df5b5df048397c73833e736739baefe378f4eb53129d675e25dd49d4ceab2ba3efb486c1e14eb3cf560f25439d4a45bf2c281c5bd8ad23ac95e4a5f3b040e754392e526f732195ed4f51e3f754ffb2f25b679545bc1a54996895c97218b5cd69e93a56597c836a5b4ab995da24bad2558de3)))))))))
(br 105
(br 121
(br 224
(br 124
(pk 9 37 0x5dc196d3c6cf70a6dd60725386e6c956b06cb7080d159e849ed694d9369503eeb6f2506d3bdfbb2435113d5702159a2bc7822e6a8d75db47986b4a121c1a5b09fb82a1518859c0e3125479b43b705744f5c75dc5d15a52551662f3d1f342b0399cae8492c82a88856c1c57484aa84ae9916a362c0a9b0f15c5425f0ff9c62590fce2573c86554124896e11587efa68f79dabea386b66f1c346861f05fbae9d3c32bd2acf0237e2c49f3b0603e6f678550896b480f1f346f4c8856cc30349c06a2702a4bad14720327b3498ccc83acb8e9bfcaa955e95ecf47cd2657771c4b3394d6979c1e6181ac596db11080ad547a49510780fc2f3bfc6f2b924ac426f70955e707e7c8762c83d66f019b4aa07319465c34867a33da463cf7a807841758c0a7815ff00f0954c3e19c64b4791)
(pk 9 28 0x21c56e637fd329f40c0e7438fcfa8643e6927c1c44e7e7255dcc309f862589e9b11e382a424329ab57ee0f51b7d3eb622c0a4f792b88c78e179cca4a31f583c62565712d69264777a93cb615c78889e2be180662c9486be0f18bce5b37a7d1ffe0d0eb4af3d7cff0f3ae7c7b5703ce207896bebd4f95ecb88f4257e189c8f5b10ca85460d3c451e39e394e7492af1936ff251b8544b27e8c9976c7770dc7d138dc70968bfa6014fa736de8f9051f733292b17d61971527d5c9256b7df406bba8cca8f36b8e842b15f9908c40a9e079c39b7d34790e0a9f2a89243078cedbac1e493edc6e97357c6e4f5ddb1095c7ed98beb4f9b5ab49276d3d5120bac1e4b38fc9092a80ccae393d0fc22543ab4eb6c4f63bdc72567c0af2e1424c99b316420702b8602258efa37d3cc8f7dd36f3293493d7770c4b81b8e840f81fb1cd9364ba144da1e10eedacba64b26f16319d257896de1ff6db88afa1c1807e703932b49549c1dc85eb6783c6d63f7f937f431cdbad46550562cf388f0e8cd))
(br 217
(pk 9 30 0x43bfd048671a6a5d83ed92bbee381c6e07d9856ae15d2e855f6526f2e7b3ad0f96428b6ed828038fcf1ffdb4ab45cde77abc9edf4d0e5b15a51cd5c549a054962c0f9c6f282ce278fdc213c08bff0b251e7b4f8275ff5455a257f3de738fc8aed14a09f447e4f8afb17d69565d1e7b1ade74244fafe0a84a3de7156787e4f0a204435fda227959a278c682545836d45929fc85748fb2590cd5cf27dfd1f28cae953e3d52e062de2d1e70d79ff8ca5718b160730d46492d879044d0f6792fe98924ff3e5fd5d8b0f6aec6ac5ffa561cb4821f83f27b4821b05993cd387e5fdfecd32a0fc9c9909e3ee389745bc28c4b5f57b980ffc3f7083c0e1526ab81f248ef00fdd360c9dc337cdff4cd16185193ee9939bc9933a112484887ea54fb0fc06e8907258c4d3697f9d7cceb57347a4dfa39f1fe9fc7128c99f9ae3bc9059c995a433ffa7be9de9c75b00b06494fa9eb54a8b9ab56b99fc6fa6c900c9cd571c10566973f585771b544e820a5881f2a2df52d469f0aa55a4eb6fbf89203f34b12be945fd2f58de841ee1b39b)
(br 100
(pk 7 21 0x1965ce57cccea93cd06b169f824143f46034ad2f39860f95c79e6ad2837f1bd09db412bc51bc9bcb252bffe3d83e759c5148fe795c87245453c8a4bcc38f566878ae82da79cd59bc23ce1e4592a7c92443549cdf34c35a49e824dd17f90df7)
(br 210
(pk 8 24 0x76d8c4b2170da24ff587beb12d1e4af3937a2555e87e432b27c0d11e13278e41fa64da083ebd01ba5cd1e4971c1fd624f090492e7be64abb1662caa9fb87e57649c72bf5a7ffcebbb83df5a1305cd350a2556f80d7771d09057a35cfb2646b7d31e83bf192c25f99a38e3dcd3f90d0e2b10a3eb2e68aab7b8eb49066dc207019324e23fadc22723f9ad8ae4261c027fcebc962d65c15557d12c87df27c4b427f81fd615e320fd31285a11648e9c1254db85695ebe9ae86b92c051526ecb8bbf590b1625aaa13346ff5ab54b07b856c018adea2d457d364a9d1ea5b29299c2a07034c33ae7cb64f7f)
(pk 9 27 0x13697d7e697a24fb84e33d0789496bd26c16780c8f9686fd1e326ddc57d2a780fb478602f9d692e9bacf60ff99bffc0701f1bc0bcec6b34f3ad96249df0c7fe27a5cde44bfab40a4dcde13860349774faea175856b64f96c1cc34a93fa215a52ff4623effe7fafe9f4aab95b5f15004b4ebe31f7c352690187e75bcb976f09de5edea118226a5c3f018893cde944224f5fddb7af09e57f2b1bd0c49ceafa6f308f1d5455378aa4ff4c4fcd2510ef93d0f9b95f12cd0fc4e2b23d25cc8626d283c93c612d622bb7c92a31b8a89e47c7d6de402df0e27cba6e3932b4938de57349f3133935a34603e0615a5438f29b5a5cd8c86a3fa613b6b30c42ae70baef4ad2d24f1e19cac1e438280c62157d34fa3ffc3ef6c0f89c92ad27d0cd479c7577d3df23d6ce37ab7d5a2580b4e7fb86e3aa9c35b2d24e951552a2b3189d5bd62ba68090ff0c4fdbbfc5)))))
(br 166
(pk 9 29 0x67732788401f9f0afad420d6303e3c7370a145b165b0a8eebfb8e10fd5dcdaca88ce6eedb16f2170ad91a35f47c2ade33f89f54cad6659b45db795fdc30afd32cbe9ef93e5a5fd3e2d26566a35a4566fd9164b43cb30be89bf5f299cc84bf8b67c9f82579cfc9e485c21e7942aee7bc3fb25339afe0fb3398962ddf653d8420b417e87f5f1dcdaca645896bb8e2b3519a2627d3e3b1603f7f2ffe73cacbdeda794c859eb0fcb3aa9fe5dcc6efa5302ef8faa62d65a6de5cdbf1f6f1cec81c6daf909ad159a1e2e679c6ff118ba6c9b53645cf9b5afe18f6d8b9a52d4c3629e893ef1fa637d7c4b51accb2b6f2944f83a7be03d6d926436f393f5f9a59310090f7ca64c86d6efa64f02a3d9f36feb33eda4df0f398a9cd64ba7f53e15d1538c746bf06d0daf9976be5447151dd310dfc65c6efa672fbe179a7da59860759f26715f9a940fcee6887b3c0f8f0a99c95c73468d4b30c0e3d3264962eac99d5f5ff896f8c4f8128e3e73157912a31f0a4a8d3e0367ef937ce6fe2c8fa539b84a7e22583f23ea615397df1b96d466ff3796f1c73efaf3693c5475f87)
(br 171
(pk 9 35 0xe12781dc32b94d46a583d74c0aeb5fab77de47f8f20525cd2b3531c990795dc703ef9e7adc2ba24dce4d4b9e54ba3162a67d31bad74d9e6d709130b6910d9c36c5854dfbf0f2de38ae95c1e6d3cf0c36157aa1f7094d7ea733a1bf9f4ae947d12ba5abe24939fd30177cfbc20362c87fc0e0545261cda15632571d9c67a311643d6e18da437e3861e1f1be4a61b841abf70183df4c56e1a681f758155d5af35f3ac63fa7a23afe9f79a9caf01ae9a966f1166e71f854687ca68f90b161b2bafe3899d7edfb305713d277c0a4376de26f26fd4258b6a94cb2efbc2b4c392bac85c3159b54b59d9067bf887f9f1df4dffeb227d69c2a64aa5be99f4db456e1ad8825fc54716592e22ff7d31a7fe138c7f009beafc137c51e6387f50eda5fcc657378bfa1fab23f0c359d5a5721df6fedf4fef139c7f85c77a2b9f59c57690dbe257fa63c67f24ac8ce565743b7f244322d6947cdee3d19fe057c5b4a6e3ac8e22b4a158df37feaeafe499a619f7fd47d62dabea34fe8f9246c1fd3f9299dc764e88cfffb39f)
(pk 9 26 0x39c12b8b61f4e459b4870500a0b297fbf209b6cab4bfa7c0d3137cbb87a081f465771c94c665eb59863a211591893d664b9163892b3810bc59cca6f18a2ae925640aa5d3ab567f48743e73eb18bb6a3569b41e18df81fa35f37c25d3f0c9f7d0cf3e5565b86228203a7ec8af4594678a6b6471e66a8190e1e598b4e43ad8116592e5b2a34ffe4b0ff11dfa770d3cb2866fd990f7fe1318964f2bb8d1ec956915b815466d18929bdd6af90acda28fa98cb7deb0d12ead73d98fad5a3f0a994f1fa3ed9c31c9e61882928fbccdad8b2bbfd7a952518b46be6892c5895d3cfaa656fa6368da8f8aa9fc2b0d47c406e1b2caf189bc6fbf9063ca895c920f9f3ea985567fd411b95101aee6d6c5b84c9e3a8d66dfaf93c47c2d25f1210b924ae16caa63b847434bac9df15bbe467c2132fc492574a9b67c27a2ed15dd8c9e53b3d625a1e68256fe8485de7e62d57c71ca9045d4f75b54eb554258d40fbb62586cd8dfd1f9a01e88574e1e073389365c337be992f9))))
(br 91
(br 189
(br 121
(pk 8 36 0xbabf9324f47a31dfe4962cdadc647abb865681218b5db03e588ae035629aac0ce182a4abb341567dd8d58b6140fa34aac5be72feea319328fbff849a0170b249927afd751eabe6034bf056f13e3a82fc628a12baf553a3c8a10ba2270a511da54060689d08569405e324806b162c4356070f2aecc588ace7565d2789478e9f14f56766f0ec25f258defffa6159c60f365fdd40503eacdee39d63d6c197035661dcfe1ddfcde70813aad865d5d35775215eacde07c92a5b16ad70df4cea13b873476e381ca6be2be53423b59814eafa69f2937174c561e0562cb126a6c2a944e7fba9bc76e12924a7c4f0ec1a1571d3e6f5b03d3e152493eb6e10383e62ebe07b166f0e0ec54e1a13abce2d8178d5f0340737cd1b94f9)
(br 113
(pk 8 29 0xe1ac8881daa039dd7a9fcf3ab85b25c3964541df0c7c43c7298ae2207249620571c2be241171558c2d5d3318156bdfcf78451f6159357c611211f91a86298f08842b670c3afe4331bc548544f5fd0786fa7365593c451a067189356532a796f3c9090aeaba4869fde295479bee476b86cc37d96bc5d01709c3b28fa152c4f4112c6b7d33a86ced5f518365bbf9c7eec61daccfeb3271d4e738dc76b6d786364419d371ca682173b40a2df082ed947c36a359aab9938ab1752d5f3b40aa32b855af5fc6e49e18773695eb)
(br 185
(pk 8 28 0x1d29e1531a7a6a05aa7dcd9efa73863f34e84a7df4d1e952189682c6aff3c52aac250514be9ab5d28f1de82b1d65eacbfff9ecf242c241975b18e7ceaff43f0808f7a7cd8372a297d35fdd8a6d0f8d4b49b47d4cab031c6063f04ec6c94fb8c4ccd937fe25a3ee4b907a7c051f10eac5c6309d745dbf96c861fae43bc105cb7fe9a84e77be990572e32194d09798f12c2daea3c07c4275e90a095d56e15998c7636017f897afeb90eab3b564ab1dfd713677dc8c2b97b20f091)
(pk 9 29 0x9f3de15d381f55d9029ed09169bca5c29b0df4e0aceee54c7d35c33acd9551e437d310eaca76f3ae7cc2a675ca857e20373c28a5727b75bfcfb0fd569f78b9b84886f55e17ce29cac0a755fc5b0af5b535d248a7091defa62981f5ee6172ff36617c41759f782e3bcc6f175aadcc8817b2d7b84de22b94dff8e5cf653178feb82a7bd56035df20560d4f47a545d98ecbebfacc479590c5a037372f64e73405d780aeb06915fc201a57cbce52221e23e09574acb175c93642b0697d33abc9cbd58b8b4de9b7094939c2614146c057deff558b83c27cda3d2a0373c28b4df0e539e24a252c7156abe99d51e47c854f1972710bfe5a87268ac0c8fdc8945c2747eac7db094c3f00cb95316bfd0c4b2a139aaa73b486b2e9a8e63ede10b4e70969aade1beb16d0915b25f4d0eab7374a3c6b0187ef50d7c24249cc216d754c2ec28117f05106c89dc23b4a94aeacd1eff78a12e6e39aaff5b6bce147a12631b11adcf5c8a16e12170961ee147dd659f88a7574efa66f16918d))))
(br 210
(br 121
(pk 8 27 0x7dff648960752ccee18cf7727dc4f597dc73aab4ad3ec7c1f3ac2e2b3b1ff0414927fabbca693f9eb46fed86ec602faa6c534a01be70f0dc77cd29aa1f5395b7ee159d97aea16276c9028c60d7353cf9091dd5875cbeae03534771767c5725a9d3675ff00dff159d534ce99097c74247d8b21f259244e3bbc8ef84bd2edf9925e9dbacce1d815cc867de43b0710f1efa797dc77f975c2b6078ec3bab1c4ae9a1d3bfb31d63acdbce4fc160927c9d1e57163c318c051a4ac5d06a153be99d6228480d3621b915e9dcbb164bfeb35f948af0e294d1dafc963ac08ad7e0771d9252299b45018849c5d4a10c107c87497d3148892d1ea7fa12d05eaa74784be2743ecd2bf034b64d42b9c429b0affacceaeb0f21dc69a213b2e71529f37f)
(br 151
(pk 9 34 0xa6371d6a62980b246f630ef97b9c4695aad24cb654b3a8a60356ecc551d910b6eb53057bc0ee86bac94798c6311eb7d6fa67572eadb9c67add98087896731487ab9652abe01ad5fd4e5bb28c771c6e53baacd1ee65772ec6a2ea9028b2a644533a9c55f4fb8602d5865fde84cf1899e8db9ffc435fd666330815c2e5c45c6e62747bffce03c76b642c198302afbcfe4590f20ca6252b71c92a5abefa67579f165399eff4236125e75ce3b6145d535b62c94626f57d66e198c4b2bc242e73ced1ef791f1a2202e1abe29b32b91ebdff62c8f2103480bcee1b855f2bacdffcb98fc409d74527541225902840fcbe7685d571d8ba0d479da11b287d18e2bf58e2e181c4f7f0eca49b64ac94aea7f37ad8b265ee752c37d92ca137076b7c25fc3b370131b86e3fd357cbfa97677e67965ff4e38766e4f38b1157c671171e3cb24eb32531a92423d653a1acc8d3e2219d9054e43478d39c874f256ccf595cea671d1e9f33d1eb641ab1c94e3475bf17)
(br 171
(pk 8 24 0x29afeb5d5a7b2e7f267f481a9288c7d672e3f1e6e798e3cffa732730a5c973cc0622e1a9f3d666be6c972e1af8524bc4de1f8e222cc8d6596357ca742e186ce1f5acefcfa59dfb0af2115b0dbffe999206af7b3c3fa6ab31ac5ab5ca54e04214d6632e5ec5a4925789bd1f1ca6a749101ebfb9e678ff992360309165f994e04c6f2fa273aabe9a1b4f8a6cc67ff11e105b2ea98ed0efab5d3557cb3fa629cd470a0eecacc86fcb2ff4de19665988b99064b657f7273aee9f57dfee1d3c1)
(br 166
(pk 9 31 0x20abdcc3f74984628fe4b32eb013247f70f3d097d3029544b1ae5c9926f293afea3f648aaa873da6a25cc7964c436fa625c69569aaf90bac83b323ccfb3a71d79f3f88fa3e34e1f112d3247c86feef112d7ee9fc70e3d0a96af957677e01f71c8599bf0ef9ef13aabe29b37d302ab51a70c969a7633972679a4962d0e25886b276594a7190d2e6fc4fe8606b310eac5c2585a33ee69d0c0612c6c43f38a6fc92027bfac2d8fbf8eba710d3286d739ef3590a7daac47e7a3e5a1f956c2029ec4346bbdec18f4c3f8d7c675a197f870bb72615338eef70886064687eaa157adcd668481f62c92044301fd32340fe35c7424b37d8e1bdedc65d01271fd1ed55ea61108fc5fdc6875da70acec6f5faca914cbbe64d62dfd3174530ba15f92d6612d92b34687692c5abe84948d6610ad0878abb2b301a7c95f45ac583c6b14f3217f382e4d71932e3aef889b64618f55a9def5fc2ecf2340d3f99c097ef1758db8797)
(pk 9 29 0x7d27f3c7ea367dea753177715725c71071e0ac2ff6b566739c2f0f8b9ec973a155a6acd4c8d3a64688aaca6762c816495d1e2e87dfcff1b92c171bcac145d55f908f3a765667b71cea7fdfcb9dd0d7d1d8af1da9ad846be0a877577e5985de32c77d7a1b7397a65c718bae7788a85694b5c7e5ff9753d2c7c29563605eb62cabc18861202a98061de0b79cbe48ebbfb9969f4a65b521d8ee430bbfdcd5f870ab05852215e4a0390d1f8757d6671ffc712cf0c3f1704aa7670a6143ccd2ea1c6a629abf0aa4b3e4bf9487ee67b664679a964e3f1ac759856e726ac6571761c3b71ac7f106b4221abad0c053162e598757ce35b01f93a4af239f7205d4c94cedc742a59495cfb8525807f53e5d5efa5555ac719c8896e7c21af72e14fe1e9066f870342d450171a7f5b0ee962e504ecde3752c0d1e26a76e324a0a96f131a3c37cd97c21dca977f27dd92438cace71efe43e48dc04368f571bc9e823c3660df59057f389d6b94210e5f15cecbfa3cc60d78ba8aebfb8e1b5ce38be8553fa1d05c2a592cb2792586d05c23b89ef0d5fbfa7)))))
(br 203
(pk 9 30 0xeb2923c1452298a73d2994532275d199e63870fe6c1fbacb4ce3ad2a1bfb7e0af43cdbb153d00b9e853aac74f2abe981e067da3c3f79dd7e41760bad8b7f87814a75612bac75add58794d0e67159ed7e2e1ec86037e2d01b3f84bf2fc08eec190d1e4cac77fa3ef7bceab6f13e62eafae34c1f31c79e8d0292c08f2d31a54a61f808280ec78d21865c6f564f762b2c9253db0633cd8f6055e877d0c349d7c61974de350acc403c30840dfc0f7195eab2ad0c56e10101d8e718ff3c431c71feb3d8b8790578cda6412c5f99cbf9c0df3d3a91fab015fc03c300f083b9b31a6407e31ce3e646f5df88f01ec8ecc6b3bf463aee2b25737588f8ee4ca9c6896b1dbc9cff2ff8308878c5d600aea9859fd382bf932119b5b164cbbe9e2c02fa7e4bd21c6844239f1e26936c812ff065fa9856953e5febd66f796dc2e68f27208aefa77eff47815e48fd7ac723fac8f2260f98d985f38f6f78f7d6274796395bcee62fd7)
(br 121
(pk 8 23 0x62e690fc70a8c5c309aba0f01dc8bbc30143e570971e9523e9d08049ca44222eb18b254e9b2b4095b1f3a99d46ff9fe1a8d72154fe4a4372ecd2fa0f3254eae9f011d287aced938a5d6fe4d268ab8e22e18ee5225aacafc25ca7c4b33a9dc32ba3c940a5cb8675ff7d29189b83b57bf09abff0de73a1a858b439491f3bf207d980fff71d5a35925925d149d9328fbe98968f6695b)
(br 185
(pk 7 22 0xeb1087e5711b9bfa3d7a0fdceb1b0fe76bd4bbc610e9e540ff859b15c5d42f27b416bfae29f091e4e23477435588b8d0e8f02fa610b9a0bac624afa7fef2534381f1391ac1a08de481b19e8045c4406294a87c589971a1dd7138867708d95fc23f4c2a766640f2903febcd3a8ced417589c765d3af349675ceb814d97a76a71ee3ca723e2730efd71f)
(pk 9 22 0x16dc6096ba1de8772950c686e34a9384b769c65b59024ca3c21a818cf1f03eac0fe9d04064479c4a85ff729fca75cfd7cc35b8d1e0a2e0c6454c1adf4d4c86bfbffae8f9d7e1227b71bae022a8fd92e143831d7f21d39663cfad7b8534964d87b993e539d57f530787e1b7d1bc0d360e773eb0466e570a5582b7212d73d779c9947a3e0373f24fe5737bc5c2e312cff11169da4285a36774d7d317406c6114c875a70d95de263028b599793dc784ec92653f8d60f70954f68f03e22044122e131896e3f51db2a35e12cab4e44c6272c8c5bc5bf123c1436f229c8f0f5c2aec72c7a74325719bcf6632ae57ac5574a3e3f1a47c8270aa86b03789bc82874e1ae549b4adfce1026bfe990724e187699271db2bd5d981fdca098f8c1b0d6aead3da54aab38f23e1b6bc372282a37d0a96dc27698c96749551ae347936b2769487e63073887c48937667d38247d58c7c24d9384ebf96dbcab8c7eb84b2f69d7f318ea53e9ebbf))))))
(br 182
(br 63
(br 151
(pk 8 24 0x71886c6779374cc6e6553da4ff09dac581f7f2b8eb67aa2dfd30bb6a4b39c78949a1e175a963a1a7f30b9b84926ff381e17d78635d79f1184e5c3f71d8eda0fa676b6175d31a3d7f034ae1bd959b5e7b6fc10c9df4e6d6381727cb3e9ca8a439dc66f0c6db1e392a8abd60438eb61770b16eb2b8e567aa3c5d65771c942fab656ad7a573c317338d0d77b3cb5259c6c65dff4c436781a80b2d6e6330c782fe736a68b3bff129cb6940f28e6ebffcf229210f62cae0bd9249c6c622c420a751d7c94b8eb3b50c5e6689f376f324c6da2d83d7fc29660bd9f10c686390ee08876e9b36814f253c77f69)
(br 121
(pk 8 30 0x9f1d46e22ee9a14865d3fa3bcf949cbc3896c687d31cb6539d5cf50fb0ddb0efc721c868c5bf25ef0cba63ba8d7ee98eeda7f1de1713be9b86e3e8972259bc861fa63c78374fa12da3f2f8df8b386dac1da1bf38e0f27ced5c10dd36889652e3a2cb6a347d8b36b2baf5293ee1a3e25a8d9247a10138f7aeb18f85040bfe79c043b47c058b5232ff81e42da5703fac60f9f08faa47a518293fc1b3136ea2b208b946a5c251c38852afcff0f08f6fffb310b855c751281f37f)
(pk 9 29 0x788963b5fda3f566ad2d924fa174d249b57f56a151935e30e70acefc6bd0ac9af43a55fc5431affd6824d80ad85bc200a996c6e062d8bb3cbfd3906d253ebc03d13861cf153af4f798ee4ed1dc7a69fdeac2b845aaa67a9cd6539d62fcc5bfdfa62120e3ca767ca9364a031885dcd7f71a1d1eb4b68ba6788bad2875b9dc925d3ab0cff5d442a4dee6592d175696d2d331d7f3ecd99fa22175e31f080a0bdd34d8873d31d7f3781279f17fe3649c74e87797d319e860601896c931affcc58eaf1e1f4f3ee65473034adf9d6778b9eb47b692a67f1f2e5394fc7690968f90de736ad2cf1ad1ec938dd74f6e38fac35a3cb3d6d2d0b44be17d9a259e72d790fdcc2a315fd6679f850f9d6dad7e87558ac92569a3c276ca26182dd170afe4287a30ed699f2d93e16e886356cdb24df2a343afcccad999ab5d0ef5e4e5f8083feb1279b8c2a6aa502b3d1f51b44d12cc55657f6d26be997ec7e4635c9de7f85784e7699b0f)))
(br 100
(pk 0 0 0x0)
(br 77
(br 151
(pk 8 26 0xec4b559d6c667387af380a3dfe6f62c315771c71210ecb65730809bd8b24b86ff1c407d0bcf7f03cbaea2dbce570ecdd4c179a1df88f131926d24b859f13195c5d7f0fceaff24cfb858b61536ce07bfe8c028c6cbfc5d4fe780aa58b1da9a020530ca55a2e6c546849d4a6f3a53fc04766337ac753d2183ff39513288784cb4918ae729b52c82e5b2a9065284add1e7579d5a85f4d7f248b6624d0f19e86d5460eefeae16380aead6696d2f911fc710dfd8b2b896f165f31a68ed56651b)
(pk 9 23 0x772daff721dd96bcdeb751bced10d8c73639f094c972fef79f4ee76b8443c29aa666c78d7fdc876d5da42729b0aff250fdbc29dcad276bfdc28fe799e7694e5442904c756a317529daff3087e020146b79ab7f0d88f8bf338747ac76db9044bd2eb13b4546214ecad7f9e3d3f4cf6729f84bde7373e21baca7759aa4e030d80a0ad2e1124c68fa3d6918fad2b5675a3e945361255fe1b538fda31a3a47e159b38556f2bf89def12d6953a3f970546ad3d594fc2612acb93b273ad2ed112f2a13a512eec66f3c82f36e1e0ee6cae8f955c21542ff4abad1f2bb18c54e53dfcf24b29d1f64896991d737c7469d79e5fc1fffb840c27d2896c6432bbfc84633b09efe2ad3a54996f1d7cc4b014dad8833f561390dd6bd47d837a83dc282cf3b81f80a3ec295dfe03762956f8f2c74287e85c2a327d371f36b0545c1ec39e738b1654462520b94fd07ede0ba2a8573f905475f395efe299e51f576511e2a312937ff93e62d09bca6525b51bca5b9b5))
(br 151
(pk 7 22 0x2d87928777f35f1e2fe76ae78cf81b5be193ec63d9571ea32a84261f75bfb8e5d1da10167f2db3df388a8de23b4276ae762cce492a22ef0c3631035d66c4a6680f3b03eade4b94ae1d9)
(br 121
(pk 8 27 0x57c9ed29929d4ae6c50f916213b71c6270e8cc35fbe981ea413896e37590cd43e213b28efc3bb623126f0dc3a2ab151029b4fddf4c8334496bde1a31c28a3e215d79c9a94fb362eb18aacf6986f5299d7e9730e148a97546e384b3b5b09bc6229b65a105eac1e5fded518baae7d07e89f61ca63110e9ac6a40f79c850136279efe5282949aabeb0a4ce3587ae3fd54423ee50c7c2723e84a6de02937cee1b84e18d44a631519ed14dc345a639e7e384e6c46282e39759ca898652439d85c543b5b9f)
(pk 8 25 0x3187e975e9edc2b726896bf7087faa3b18eac2d1b47c6d47d6f923aa9965bc8d16afca604b9cf3ef0cb28631aff996cb90fceaeb14a15c2c599c0f03cde49547e8639fd7993e463bf17f72849afabf2b9ec870d2d8a890f8958ee56ed101bfbd93eb3cda044398df4e7db13ef0e6c42ebe3843f4a69fb9b11bddb0db16494fddc34fe572c3527f84d88ea5c66ceb7b2dcfa1e7674acaa9370fbe98977f479e2425d5fc76b24fe25f15a4e337ad25379d1ee388fab43f4ab1b4c710e8867f1873c56c43c203f7f1833bafeb729916e3bad9ee10ab5e42b2773e5fc85368c4a3aa17588668c70e6d6bf10a6d93ebe9dfc2d47e881ddcc6b974d8eb7eb767a939b478425d12155afe4b0f27))))))
(br 100
(pk 0 0 0x0)
(br 70
(br 151
(pk 8 31 0x4784e9f17706d1974dd4773b4f6885574af5789255f29b2fa085d7a3b03ee3b81ab1cf3ddcae4792d7a02d165f2aa8c9f251d3463dab86a5a7ce227b249bd8d3f0fd6ee66d61713e9b249a38b70ed49d47349f13f082fe207a996af2761b4214b2fc7b0a9f518a52ebc4fabe1fc7a6f8e13627420789769b5468ecde3175adcb74789d3571bac949236479115d494efe17fc92abd53f939bc7ac792c6f9f27e0be997a76139adc2b60a6ae9457ed9081f14989db6f3b67611ab24bc8a7e2e1d9)
(br 121
(pk 9 32 0x4fa6c3f37ae9ed559b176c9a56a35dd4b29b8e87c222e4927d6cb90fd3512c6b4147d7755b8e8ff5015d49b61bad5f163bad1f47a5f231df84e0ee1974c57e6ab8110f9b3e37df823345c175888b530af372f82fc376c2545a3e172981f65f7970cae56e123eac9fe3a1096aca4639f15cee754febd27e1de5f4c237f0ea4e047b7d8c6579b09f8e05c1e22494da19a21bf18f84b1cc329438892c423a611e18859f649865b5ef5834290f1c735369f03d36fa6021701aeeeb316ea1f909398b6f732989b9ae6564a2e3bd46364aee1701889bd4b3abaca64287cf56795c0feb9f8f0ad368d2b8670efdc3a2413857f4126a1096b61e21afbc9d8633b37809d492f21ddfc072580bc316e8c8f92ab8ae7b57f70d1ee385d5eba90979e69861723f86ab71c773e84bfa3c05e1976fd5f15)
(pk 9 27 0x96e5929ae17589453eb0db3dc27526a19f1891e43a225f20ada20a47c8294ec463578120af32dfacede88371ce5bf1cd8ea9701fc6a4f8fc016de6a12cf5888948eb572102ac757c36d7bced112dc22ff36ea43519364462a61e591bf457f70d1ef31a6bde45c221537b4462b2e194df8b927b994dd736fa6764f84a74ecd58f22587b8ca687df4dea3adfddb70ca546079d8c40b8a64b51a7c3dcc86d54fe9f9bce86d5b8e8f5b27cb39eb7519d5af14d6ea34d7881dcc631f27fceb48f1871b249af21af831b275e1087637310d6aad364ec0da3e7d7231248ed5f59d114c845c70d8b4d24a1f25d07e3e1fb8d567b479e6bb62d42c95a40e4324b86c8ec3bbfabe7527e8c2e21f2318c4637543b8f5e6bc962e5cdc6589db314fbce179a43248ed5f70b5e4225f21fe88785303ceecb4436172ad089eeaa3bf17402a61b188b531c4f5c2593b054a6fe1dd2c98ef390f0d469f5b27)))
(br 121
(pk 8 27 0x25936de940fb86072b94c2e1bd2a8c54a35ca6cde41aee1770c0e7562fc8a3f28607d7c532bf59e5240fc04067553bad46eba59f03c9a45baafe2b3e2bc3ee38badac0fc593fc3005bf8aff9d717175a28f70a1f0fc9e17e668bfeee0315de4c3689741a3ad58dea629a7c234aeb8ebf713d4781a4133e98ecd23a66d607e6a53cf6c4d75cea942af217f3870a2e7d8b5ddc336b2b8eba24f9241affaf9fef3d1a11a33e01f94394be985cec4a0bcf95c972480ade4326d18422a7625522bf92e4df571f3ae62210a81a12f3dc29b0138525d6796f23c863e02a8e7c259d71f3b5b)
(pk 9 30 0x50096eeb4dc7c3642ff2d93c87af9650ecf27d391fe625822ecb3ceab947cff8a52be7667a8dd225b99650756679d5464ab276bfc5ca305e7efe14e6f4441ac896e6bf876b7c27082bd6bf92877d79b59dad12fffe621f69b423b2495c17eb68b84371bf20fc956979c7092b1ba66ccf33d1a8af61417a906315ba9e3e4915f8518fac4b0962fe4e25f276bfcae1398b86dc4b2ab4a6a6166c920ba2a65faca7ec573cceb4ad5827313b4eaff411b9f6e15cb3cc698eec48d48f29d59e66c773df2a70f5a18b7c2b844353511f8db9237ac3f3098d50c53ab67a5c3c3b07d3954729f9859eb95a4b7274d52a6f4da097ffa65e9b8750f8f1ac3b3aeae7ce127c62bbc75b0127d8cae0786e693e5885dcd928f36b5ca5463b0a3a7e2f39064fab9483157bf81fdb26e2cde493ac926e2e8dd9ee3a9627732b9b59da2edfda2765a492c6ae641a6b45e746adc1f33c6e43566885d4ecabe2e96c85830ae5881f2576d8362efe2b99710938afa25b03bce1eb2250d9496fc4575fd650633c6b5d175051a8b8421e370bd7c0f49f3d7))))))))))),
(br 165
(br 146
(br 122
(br 172
(br 108
(pk 8 26 0x823a67baee023b4653a62705c7c4b15d0630ce6657b45be862838f807973fbc783761de93e8244be3128f6ea3be7adc465bf04f351c8a7baed9ee51d07c4a24b719b3612c8e1bcfa683827fab99f80e4f83c19310dd1c17e500dca688eb9bf11f710863edc4ea024e9fa900af47e4530d77015d911ec61fd4fc0ecb4aa3c161f8329fdcb8ae45b8b786f312387e0b1d1ee45764f85d285630eed3f570112a14dd508e378f95fb6186b117e474dfa4d4a6f30c842cae30cc42b2c72c043f11ff)
(br 102
(pk 8 29 0x1d113d906490795e031ebf3eced8962d3f398fc3aa893e573b55f424f6bd2a20f3954cdaee47dd30d8c7c98dcde0d98b3a4fe4c627695c2e374a5f8631e2cf51e3472c52d7cb83f0dd12a4b9935d337e587172a24b5b2c16ad0281d7e3a0f20c0f5dee492078ba3e1c221908a114b8c4542f34680cfd8fd12dc4843a0b453098c4f36728fe452d7cb87b9b0e71becbfba64380dc85632c795f9b43eed906948f43b78073f11d04835baf5775f9bfd)
(br 166
(pk 4 8 0x1291e3e18b0c6e5d3c8ec09d55f)
(br 96
(pk 8 19 0x7ec797b5de741ee622739d1625848f4c8247b61997cc301e4c3a1d0df8fc87e419480f95d28948a7f132a26e5065ea5222e7a4a5ad5f30b26256251f048941244f30220c1d37f21d898337a15c7657b974143e61a28ca459712374245217aa39097b80e24e6ca40a0f3b624e6361d07bec9bbd2261ce3171b59da171d410348e6e794383dbcf2191491c94fb0b9941ebd310ecd1e7a67f1f)
(pk 9 33 0x18d5bd72032bd0ee330cf2ea012203c9af424d5c3cc42b59492055747f29ca3b458ea65068321d07122fda3e72de862f647d5ebf3a814195773438b801e57901ab80d8f87ca430c79ed248c4fb3ab9715a1c048f0ffa0ae1e17132bdc67daf5069f81e4db163bc7d1a22b972e630998603224c4049247bcb5ea388fa39f48e028711ff474fb4fe3f120f14f91b1e55eee3290e5dfc8ea1f06512ae6e0de3f760796b01e319543e8fc9aec6e520232fdd8b862752871fe8dc1d7a310344406171da7ee7545568b14abb768ca2b9f63caf01dbd7ae512d04062274ed36b3a8c4fa0d01b14fa6ebf23e19432fa0e1e47eec948257723d7b5a479a71d3447f90680ab50f8748a7e845722a51d286afb9d5f6be9eebbaec051247af8572107be92af5369f8ee3e2203439da219a5eba90491625997eb55f5d)))))
(br 160
(pk 9 27 0x3557efa7565a8ced71e52df41dfe0fd0aeefdfaa35726581965ee5dead4a9271ea590b5a8b61a83f75c9435b8c10176476dc40ebb1dcb58ef3dc06ddbee594abec4a11f7a37fa5acfb5f7ff375cc3f1d6e27d83bae2f7fc7526619d654f7b707e44954fe3bc95075de4c8eedd1da08127fbeafc446e3b596e8f41d8f13452b25de0e570b6581eec64e3d773dc3ff3162fb07e8603115cdae2574445bc3ae892b7203439a3fb7d0a23d446bcf4431f7a6a2fee18c69f5fe147970fba284327d7fa8d0630fc8dc75e1c78145fb02e8906f798cfd977bd4c68f3768becaad7b2c3459b97bdea3b98d1faa68ae51c03c777798febc82c95eba0b0d25406871ded1b923bd6fc2bb44579523b0cb244773fe6b0d3978f7ae64f78a08ff5268a0c9287e23ffc78ec8f0fc88c63f915f65ae2445fd87ab70ea0591f6fba70e2b2c6e6e367441f818ed048e1ea152d772647727)
(br 180
(br 145
(br 220
(pk 8 23 0x7d24db10c2ca63cdd2cfbac89f31309b12ba1c364cb6ce765c06a8dcb1d21d6e94319b165f32530858ea2123aca7c67a3a62b2e3afb5b7435157d16738961449f3ca24f9389fca3d20265123cd11ffb83f651e5c8919abecb61477014d7f76e9a36b89f710f7cc8f7e6695dedd4d399981a5713e324c89477d8239ffa7da2331690d18c26d98c0d2116bce9f0d85c6616859cdf548736dad7931ed840a17658fc935710b65c47b219)
(pk 8 28 0x28c1ec4c9a4621b7f9d2951a8b0151afcfa834383a85b726bfd4b7da8747db8af4ed627a5721e6519165027135f0677efa4aafa90e98272b099476e940fbf302c07a3522122098fcc36b4a3cb4723e57198e616ca5ac756eb241c10651ffd189864a521b42034abf6051d249d40e331d31941f2beb1111298afc42a7454687ce68a7b7d291972fa6a3895cdef298f88768a521571a3f48e831d496cee83a0652f48856e8a8e459b0330487e6bd28c748cf86ed3d38fa4618d7b0f7baa5f4484d04db3b595a54dd521246222f6ba66e89c83099dad04db2b3754a14e32388a39ec71ed04eef79ba132143bfc75ef03541b73d48b09dec658d5ae3b8f7044763110351f8dd7182c851657e60c4957ff1a53fd48937e420ba393))
(br 139
(pk 8 27 0xbb9ee83cf395af3ee93fbfd29cfa5e48ff47d70c2dfe9f459cdd88c6164feaf3b5a9eb0a71f3e4c61c3425dd0f1b90acbcba5123bd5aff454fb0ac1cfe036f24c7d1d3e69a68f91baccfeea0583e6c4730d01f7567e86e131c6fdd5af222dd49e852fa57acb9e5d42cb7a7a05e1a07b7586b06288c3855ce3124f3c1f02c1efa2b051102e9ff9bb119fcdb622e5d850cedc56c340a09b79ed363f0d8f32bd65dd89cdd5868143f118d113f494841c313cbe1743eae333ccddd187fd3e09be815fe9a8b04e6c31b26ebeaca7f470c3f5cd3617659b82e44b24f6080a2175a30a4b12d68af3fd5905a1f05cdcb2833446d3e0fffde5261301b6116927446620d487e87c9fffd3e84930f2387df7bdb9c7c1702d1866cf9b27)
(pk 9 27 0x7490474f1cfe9330bdadc478a425063a49c717bca514b2ea335ea144a0fa243452abe3f0981d3e07c77453a8cd128b7dd104db69f47dfe3710a579245c177d310ef9e09db82619cfe3747cb5b2d9f047b1089a384e0991dba2bf44ea892148bfa57bf1bbf43afdb2afb86259f7f91d077117e1266fd7f9ba849f597fa52704d3f4b238b5c48fc135fb91d5acb4fdef30cf7b4a444a759b06eb291c9d3e38ba57e9fd36bd1fe1a328b56ec295e4287b376dc9d8b6e284a55f5ef4aba67f78a07ce352bd052be891991d3ee6ff5fb8263be7f1baf66dafe3ede1891f82175f81c66ff0d909d68c4a5deff4d1b8b443fe666e5c273f80a850ce8d36c345138c7d650dabe9f07ba87ebd110ef9fc9fc4e3407cae05112123bfc2eb23b9cdd3f4dd8d3a8515193d074b4053607d1a0fdbc3165fbc9f5ea352adde614427cf450f684c37510fd03f9)))
(br 140
(pk 9 40 0x42a6c5b053f3ec82dd74afc6b86f963e47e34456e6f06aa0dba3bd0e06b18ec72f67d88a6f3127cb99087bba363e1d359e5bd3757789106578937814a59a4f6b750eb252d28ef2cbb4176d6bb8272834b9f517fca7272c69cbcc0882e5b23b44888964c3245912b3d72cae85102e94294a329bbb57e3a1b448ec8b7b97e3f0af0418d2cfe72bb22c0d1db74babbd7c0cb0462e383245a351293f7c7d5f0fdd70c48357dc7b92e8ecf7ed8946287ad27cbb8a41896648b6a95fdde18630f57d3ee6891dab41c5dec9133f8c61f8e41946b9bae76afab50e665dd19b0d4ce70124aed86df6a8d5f4494be3d1deea2fd3f1c8cb35c61ebd4377686eba5eba8979e87f655a1b1dabe89fa2e516bf7014fd7bfe251caafba9a335fa7e73afbaee191f3b4f9169fc9f393962a8c0eff3aca87fd93aa7c7f095fe9f51aee1ba1c7dd70fc8fe786f36af9d45af647e6bfbb7172eb770d3f4527)
(br 188
(br 183
(pk 4 8 0xb77edcc3db2afa2546bb)
(br 154
(pk 7 19 0xe661d9795d87e270eac81a8d12b2419ba1c743945a4c1e5eaa213790de8c3a79139f8f9640576755eabe1b06f66280c3f7b55a0b9742ec547c3f80c831d374f87e0f4a455bf2e47cb4a31ba0ebd7487e1e9eec92a2771)
(br 166
(pk 8 23 0x137ef3ff98ee18b2e29323eabe66a34fbcbfc8e4a2281497c3f8e47a72ffb26c3fcf5df447b130733efacf04e6e1cbb52c72fb4a4033764fa93455db74775952d9e4587b990cd76937192aefb939d977183d3907b960dc7b3e034cb831ae028d92619306b2cb1e9a18cb0e15f904d84faf3367336f3decb202776dde6c199b96fca30febb7d61a3af2063e1edef395fb957dd6597b88e71f21d64b98f935feeba6c7a63bd5f51a50ce4dca257fabe61accf9fe3f7b6e3042bfeae5caf24a472cb85b2d763ae32d)
(pk 9 37 0x1761fbd8cdfeec493bf65dcba43d666083ff180d7a292d07e5fdc82c07ccff8d23e1939976e329762cf4dbd9c77e1fbfd960b72f643ba217f046eb9e6d1f512706dc3114b4b3431e3199823d03c7ead4495bea7f82d368d4ffe5d2679efc8e5d03b47e9d436d99748eb8d76f6bd23f1af52c91f9904b4069b07b6e1fb97059855aaff290ef2bbd3e8911cef5fb9572935d9763ff5c825cb326d9857a44f28cc77b3d6e9b7b2caf477b32336882f9ab55f14a4d5a315186297fc7be5c4bea591fbaf7dce5c4d33597b9fc4d1dee51890caf1d014fbaf7a5e99a4d13b89cc93b91d07bb16782f54821d728195cbae4d0b65a8e09cb26f620bdaf59efd8326175d5f00f2a6cec5a595f716cfe037a9d7b79513fca725916a34b9e5d7e72f1b4447f97a47b872340c41fbcc8fdf74fe36dcaccac7eb9d6285101968c7c0f48fc61b218b514c3ca21ca85172edc4ea1fbafba394ae3b2393e720f0ee19127998237151fd875cb361c8bb166a819cab98724f3e3e15dcf5260f76e3e955f0fdd74513))))
(br 196
(br 108
(pk 8 26 0x2c48534fa2e9bbe885e341b1647d162e7ded814ae950f81f078ec8e7bc412372d74af77291d4a7e0a528ddeede72fec169c9bcbf0dded6e6c42e2d8f8082b53db3955e08f7227196bf337a35db30dfb75004c1731fbae328d13ddb874e3eb5e6924841296b8c15ccf75fa2ce66e2587c76471ec70d283261371d92466477d4187ddba34b15f8ec9206a0320c1f0b47ec7fcc3c4a9a47e53981e7b03d73064a296a7a433971b076e1c814fc39eb872cc80a7e0b8d5aea4e347f2c0ef44ea374fce40302fde79ef0b4c37b82018a4e3edca2b3a8887eeb8e5cc194595)
(pk 9 35 0x38e1c858a1035b9ed990cde4ea3137176289a85961b46390731d0f82f5a1303eeb94a1729b58e2362ea1b1bafc63c31c34a930db2d7e311d4582c5750ab4ec9c3b22768f50f161a4dac8b2648fb8ef0170c263719d197e4bdb38ebe0890daef546b99bd6eeb84d15cf4bb6c44f5c73a932af9435f6ab83876e71ca6b51423f72775d47a27b188ef5fa7e22cbe1326dae871babe3d0e4ade537add1ae63775c2650d7d3ab8efb55f3dc4f4b12a386712fd80f0da29395e9305c8eed9da95963775dfb378895d8609b97542e2b5c6c5051aeb84ddb3bc8efa217573665f6986fdb8e393def40e7909f998dc9c066f3b4f3c4fd0dd1227790c93529c68e0dfe83c8e0e09ca4de8d5efd792509c32ba04d2ab83b19bde1c5af76a310fd0c52afc2d73295fbe908ce6947960728c0e8e7d87e50b419019f61d34a079bfcb960c7c36c75e24cc0704bfe1b8e073ef37ec5751f29c74a3ed74fb744e58a7595))
(pk 9 26 0xbf03fcb94170638d71ca3e769b37c168abe743b4219ba91ffa1441dcedee1d938ddfe2b41e41abefa1dffe66751384e845fb8ecae431275799f2d71dae8cb5895cb737168326f75d2ba20b4cdef3f8bf3ab944e9f3b832312e4bfe5111685ffde68c3cae549db8d36030fcde22eb8511387f3a5473fa64944ff72e64fe32ab41ebd0fffc849ffc97a75c3824135c5ce8ae93f8ce7c7d8a5787e757365bae45f2799f2fdd283301f19d2701fd6cfe9a8a6c9fd5c7ee7f35dc303b4432cff6bb0d1fc1d7da3917439d4ba2703a253e7619ca85396330ce0c7c9f6895e7b4a95c0e8907e3bb5cf33f8cd3247e8c575ceacd0e524b2cd49948e986d0fb28ae74fc62af9047687c06afb94e8777a418654266bf0ccddf4ba7b86e4f763068acb7f7749843fbb603172e37b00d5e5bb2a0d365dfa8335d4d443f8f73536724e2d11229856ebf67b2c0ac348a4a5bbdd977ee20eec1929110fdcb6b833cbff0397e9a42ff0395c1e9f09cc466106f707a7dca3f9779668c58fa5426ed458537cfe4a6c5db13d196ec4608a73a5110fdca9f2093a210bb8c453e3dd17ae825776c66189d5d9dd9)))))))
(br 117
(br 108
(br 134
(pk 8 25 0x13cce4f8bcebfd343a8bfa5703e6f4483f1366ceafc2f042b8d0bd067d5202e58cc7d8599eb947a080adcc632a903e278fc30dde31d3d76dc3789d8ca9f70ddb2e8095d137f5f8cd97cc2f44ba572f17bb0b0a01a7b3d1a44f1a1f3b5cc761739817de670ed5c67d51bf2c6f3396315721d32bdc3b5217a0cf51d9ccbd1f23fde5d66472d53ecf75e8e91e4e17e4478bc5c0b523b0eb19f69daacb1985ef75f8155e220f)
(br 155
(pk 8 33 0x4f02e4ef7f930a1229cf3c8f445828892935744f5ae5744dfc665abedc909cb2d63cf195caf3dbe9aa538123e9e95651f47ea4444f4a01dafba7fb7889f501b8ea58e51f6350f5e75fcae8d28489c65d6bbc4562b8296a2eb9297d7b85a8ec56052f7de52069d367beb82e0bf5d4e751dcde07c9e17fd679296b9f02e2747c0af4de22f5332b924c35ae58a26d4a5e5fe2f5caee23e5e760bdce1f47e52d288da8aca573090cc779e47d3c179f3af9647d7a4affbb4dc11fff45ae7c19afef20a7b9b630d4a529129feb912fa7602f9c6fb9f0a75ceb9ddf8f7b28c7d7b7)
(br 113
(pk 7 25 0xe85ee58d51a52fae0b14998a5d4b1032eaece58a9cb5aec5d043f3081a44574dbabb3a00abd2d7719ccc897b5d424171d71d092a206a3c89ff050efce4507c3399743e2703b049540d1d634b2830ccd4e75ce1982a08eaf7539623b05f5c3c3b5c80d3c8f07db912759a02b780b6749)
(br 176
(pk 9 31 0x22d3963d6e4f1ec5db6b2ec2b759e8d3eba906b72dc74ce4b5a857ca7da2b72a4aee13a782e33fdff0cf724f72c4bf60101d3d5ce51791e30bc835b89eb9fa394172abc2f33a3cb5050edd4b9caf8923eee7bedfae75de56e75ffd123be212425c4a09795dfe9f47d4b75dbc00aeb744b138515bad4eb94bfcfaef6b83a1a0e8fa093cbde2039c99df476bb454f96b23ef2b57d5c99c9c89b5d4817b28b8ec0e6f47d7731adc9e1e15a2ae444def3aeca4af16b75fe8907a523e09d15951f728ca77b6391d41d720ff3e4f1d7f632bae412755cbc93c8fc5178eaeebbc1207e32ad68fae45d6e4f65889bc0f8caa53e2b95b288e9245e07c6aff3c9280bf4de4f2a28acbe13ddc0eff3aae8942275d70b924f2b13ec73857cba4be5cc7dfb0147948925e673ac496aa5a3ef22edd94b7501a4bbf685747c14e91fbb87624652f6c4755a87cd)
(br 183
(pk 8 25 0x1097ac780905c961e84b8a3a80499c483f87c769f20c9aa40fccc1f01ee4b903e749b4b1041f492e6d71ec92b732bdcb54f20a3dbaf50f4b598c764f01ceaf71c884cd27a901e7f94e50eab53c7ae0e57521712c0260bb61ea6a2a7ced8f70703eca29b9114ecebfcbc175ab759ef54d809282ef727a087a5cdae3aeca1fae6fe453ae0e765ae923a1e0baee7b7ecebb3b3c74de4f03e849240743e32eb97f81e663a4d67b519d356b87ab975c5ef3b9b750796e71956b8bd72d50b8edca490ca94e4e5ffbb)
(br 76
(pk 2 1 0x7f7e3)
(br 92
(br 211
(pk 7 22 0x3f27b73d8093c74c860e9b2fd02e09097d5ce892bced6f207e602b38410ffea35945c0b89ff78f1a8941f2084e94b5af66c07d8d537720280aca1f8cb6e614d80dcc390b5cfd730485c2771fd33ad79f04a8b5d4a93d12e61fa6dd77de53fd1f71b95cc4b27973156bda8f24ef7904916435ae8fa7dca07d36829216b4a1f91f178102ed7175624f0f)
(pk 9 24 0x5ae5a9b24a3c72f20b5c14a490bc96bb3af31b13b89f78a5239a2c7d6eff47b8c4bed96a650718cbaff012e3034ea615ae0b47a6d6fca194e4945ab97f70f47e149d6d577795d91528758bdb013d701c49ff3a99d3c278387eebcf93e95d2434d93a34de8a2933f6c9f7336be3195c6e6cf468fc250fd955c9f27dcd881f7527c1c3299c1c3ad8a7861a8bee4673aaee32a5eb8e3277347c9e8ab5d9975c3a8484e660b79d7727a55d0ccb582d7715ec68f658bc924f5cff89e6f75cf3c3893de425e416b71d719f6edd7652dc1f5cbce02cfe35172ebb9b1aae7425f5745ad9c0ff28c27316ad6cb44a29f42caf03e2ee332776b11e2d334a87a3f0cced7d709ee7194bcff02be94bb61e8bde484ba81d1f448b83f6f5ae47d12ff79c0a8a4a677ed3cf2072498486138fc1fb79d0cee6d5ec33250cdd49eb97f8e8bcb1290f))
(pk 6 16 0x171baeaa427fa71a787e8df572c4f189cd8ba5ca054fc7dfe5d194e816ff199c6759cf3e27b9c62f75ee47bb989c3b1e9b5bdae74bf68d1cbae956f))))))))
(br 102
(br 151
(pk 8 32 0x3d9560fbd724d99c0532a7e8d5fafddca1f95596e51bae72e87f9a1fa7f6b043345866cb5fa7ec20f4bcb993023ecc7cc19c10bb2c17770060dd866ea016f4b11590638a4c83158522c16074dafc3cde016083edc335e9101a65cd37a2d382e4d4522deceb1273d5185ccdee52a8ad260b2269c9b8a759512f1c9b0789d6b03d4e8a9a3720b3929bcbd37daa249673017a909370cc9cb58237808acf63f2d794bb80a503cbc2712f30787f362ee1eaa678f)
(br 145
(pk 7 19 0x83051e3d9b81117aafcfb208346b8466c45828fafceabbaeef471bdd3adc03aaa7f5dd747b01577bf6588ddea056e932709609167f768f57b5ba7f5fae43d4d1caf5151f4df1c8222093132644df8dc5e1157fa8453e957a60df999fde5c82899eb8d4e9ac6ac13360138c8962bf2ef26a745a784430fedc68f88a7a356b)
(br 163
(pk 8 19 0x8fbd8021ba5825a8cbb8e3e0f3300c527c7a550cb9967bd05284b3ece041f343bcf4337507a019a8b4e0120a28ee41b3ad5760f29e4c1a412565926cb8faed14ebcc20e9c880d20d6a45b970f496253a0a04ed455d7ed6a6592a2c138c5d3b127acd99683078ed0797feb26267ab52222a0900c49d4830792cf92669a2c8acb7bd269f20fc4895db2d15c65899e3e9e5e97a6b9a68972e72f148b35768f87a72e67c7)
(br 121
(pk 7 24 0xb867e6417b329bc9a942c743f20d7c96bee3a24ed0b8e9867acd232e41896074fc143aae4137078e616ea451cc3e1b83c4a9a17825e4792bce750107a243f02c684a8ae66f47c12c4ea235a1ef9f85c1e8b002960ab5aa395ea3e7f5ddc6227553d0a2663d94f9ef527995cc02a7822f0ce7e0f27)
(br 101
(pk 0 0 0x0)
(br 61
(pk 6 19 0x19cde739b4992a631b9552b971b66326d9d97ef39e3530b7389639110d3fb1a0282a6cc69f732125e2d37a2a565a4c44231a53834e78d573c105ae6376d938d3410b)
(pk 9 31 0x13ebba7ee63a4dd3f5ddcb86d1a9e00a664d4f1f839c9b1a5dc89067e370149b826172e7d8ee1d7b355bc7b9fafdd771100c6b9f49772780b824b5b9a1a594829f8e9339acf469775d178dc36e64e411119dc3579c560526ddc144cd944e65c73f796b4fbd42ce6334a89e259b37b99db344f8a1dfd44db2b4c31bd9a656db96b168cc723f165c144f1e16b673702f1f9f9cdc71a30ae7340285218b466492547e931ba7e8fcf11627a727e5d73498f402928cc16bb1c42eca1b02c66491d5db383f25269d278942d167c4d05bce17655d8b4d8a31eee33d9cdc2fa71a6b74505a9dbcb70bbce49679767e93820b9daa70bd261f19c8b3da7ee6b9d959e173395121a9c61aadc16bb455d3169cdbe089c1fb99da7202ad612c14517a1f735d88b332d60476a0c68ed22e4c3a31c113a282c7143e6f5dd265ad76be05eca3f02e08dd268a34dbcbdd547a1f25fd096afa7d9e33138dc161b8bb4e0534c028b199cc3f259373e49d696f3ffaea379352a4c713aa1f124de4f82d28e99963f1c4ea25b9a78cd1e6789)))))))
(br 96
(br 109
(br 192
(br 41
(pk 7 24 0x9b2757d127685dcba7e3f6145ae52904f34d305e7e3b80aa60876073b5124f59736c0a2b294fc4cb2e371398799c714e3ba626a91db91a6f7394741f3964c82bf86e127349e780ae315a56a5f169d6f)
(pk 9 27 0x5636d95056e8d1cbbed6e8f4684d0a3ecb469f309d1aa73ec825eb943208eae59e9b21a6f0d5e35c9626f3b65c331b5d7c4f5945e41732e06a1f292c51a5d3b9449da61a86f82f57373d5ac8a1bb19ece65a0fd6b53f28ca7293c1e4c675cd6847ee757338df61f974ad394ab715391f70e83cd01e4c65038980e5d56f3d1d4ed179b905bc71d38de24ec37d695134c544dc956bbdc19e8ca339591f72ea4d0a698cf97c1334dda848bc77a0c30f1a6882609069cd3379ebaa53c98fb431bc6a284adc9b7b819a09828903b947e7631a1ef65c4f0a410ac668934c7e1df21b2946399d9e679a7cc8d4196ba690edc0fe6d4fca0f87db8d6f340a3bd6ba121325309ee6f499c63edeef22f49e159eb99f83703e5f231cbca42faf9373f09c5e9f94abe71a7e9319e9f6e868c350bd9455f42506251313f4f728dc0a67199d5156ba0bb437aa272bb4b43a2f9a6a8bcf2073391674834e0cc1efe57ceab58ed9304e295f13bdcf5ad1ee47decfb53c68adb79fad76501cea8967949da8d731797f7bb4ded))
(pk 8 27 0xbce99e087eca89614a40fa7e4a26179ba797f9a1ea28b403cd4525a719895ee0fda6185ef4f7289d1ae35c926e3e62bcee31b8c8546b9af46669fa8b44fd8edd4be2344e9e9373cf209163d2e49f154e719f6a746ad747380d04aa71b1f98f89e03e0e3757c3513d9ed16a7e698f6db89ce66627b8efe34ef56b96ef7453bce6a72a88d4fb4984dd8c51cb4ef67b56b9ee27cc836e0a34a53c9b0b39aaa29eeb719b32de1963e41e647d491f3bc996ab976e21ea7f664aa8d5ea9cf71387e1df5f5ac4295e9fb8cc61fadcf5e522d366f3dce4a738d3de5fdd723bd4f4669a1a89299d5ab5cb589dd439cd5204e6cdbd59e04d3c1ce66e41b5c7589255a61a704ea0b736f0eb8fc9cabd7ac5104b1a9689fc4c67bc8fded6e8a3749929d49c27a78f))
(br 103
(pk 9 27 0x116330cf96be45ad2bf7a5d47c03e668f817ca07d72661381fbfd6866267294b272f3c51f717fad5443d8fd72132a284b940675af819bde097b4ad198f685b3874b9ad2260907e4ee63bb970188a2a3e755ae682656dff9e93657c4dee4d57d1f4f2fe23ea5d68bc26bfcd1c5265fc897f72a93a9c77bab8bf83f7b0cc9c082c3a9e13b38bc029985a33024e8d75dcdc3517906124f65f2a2679a13bddcf4444f0b0cdd7e5657d8198981441275143d7ec1322936515c93ff29e5ef5f03e759508b6337addc72e9dae18c7043a8980b7f569ed13a7b0c3b5ad62e9ca825d22d263b5f5b93c130f2093877cb284f1fa70cc573a4d0b49907c4f7b5d122e414059ae36d444467849bc7bf30173d6e33abe74e516b985152c8365db517189d9e13cff1e2e815067299883bf727f448cced4123f6a213d1fc61aaf5c332d6ea02f9373ae2d7040f955ea09f4a3eb5c9e272d72b53c42409ec9c618907fea13ba9d7f16dbcae59f3f)
(pk 9 28 0xafa28ad72e33a1d9a4af5d1269a7e028ce744e6eb5c2bc26cf1f0c63b8d703e2bf9467f14d0b4d332dfce8c67252418c7d7a738c4e1fc7827568ee8207c0fd78d1c622b97ec6e0799719e3e06a3c6503dfce5ad0fd34e94a7e8d20d3c025e05b780a4e61a2402c6ad1152faf518e9fca4ed7a82e356b823d77b93cd31b926db24b3c0271751d4af83c920acf0b8773701ee40f09ceac48d02ecaaf9d3a906ad2486f361b07a253c650ef8c6ef798505968d56b39d73ec2c0b8dcbc65d481e3775d1e2d56a68769dbc544c67d82d5ab5c9ef709e3f267ae3614c2cb449065881f3a8147737cffc8653182c442e890f20c133727949daf567a0db8050146e0081f8c459f9437414d3b2e7decf4d8ce0f9bcc2053b2d97e326936d9e4305015bd127bbdec6ab9f274f22e7520d1a1bf5c07c6ca5ec52386a5e2eb7424362b2bc666f498890600fdb93635d7ae3aa48dc375ca349252173dc49a66772f3)))
(br 90
(br 124
(pk 8 26 0x4a46607ced3dc4c6523ebe0571c0576a2a500bb6744b23c949e25d382895f8f791b19411bbf6dc73b4761e228791e01afa297529db7505c660a45cbe27dd8e9db25cd14f34af97b2d26331d73413dee48f1da260e6181eeb87e3bde8bdc320e3cce7b3ed5f27fbba7e014d81f3dc452ae43d5f7012bb27d688f3b534de2b2f4db32d567b8d1b5a0f05bce419d7c9e5321d05218ecce1b52d72d303e24650759a8d43c196d4130baf98c658a4db74a13ebe5c40223cf49b4e0786cced311a9d0291e69a9c04ba821faee34ed72f9e42597ae41c0f8995003d7ad30d2a4f4d03975127b34c16f385c36bb57efc02afd956e82ad47a31d1a4ba1ead4eabb7320de75dd5f3b43689e5)
(pk 9 25 0x2b51f79ced19a4d4b0134348781e76cd4d93c0b5ad94769b909cf539c197ad4a895da06809ee256180d397ced65dcf7718969ae1a3cccada5926d4ad1701f12ce93597c765dd3cc35e8931f2ee9a4f1c54816532a5ddbcbbe789e7452e6abef394a501c76b9258a42ecf1c5d70a2dd30d97c723a34cec8fad0ec963f18d2a1375d723922d6bdfc807d5abf5d379edc630537877143cedebbc92674eb8b924793a19dfb38eb82bca0cbf1ba09eee6dd468ccdf1f0761e3a76da88f2584dcd6b8ee333dcc33d8ed1f27ae78e521d4ba87d5a52446e9f81f26a5a5890225e9b42474d2a02054a5d0d924a43a1b3aa6994926e1dbf7320f94af829499494b9186775d0dadc8346c7c41979bc1bb8c080cde4188995cc2715aa390edee0e608349a76ad6413a62f5ceb8e48fa2dcaef4e2519ae6d70143f678ec02ad703e4d8a34eabf73dd008142d6eb9ba90fcede50f7c7c6fe4e7aad053386cb59774d5e88a9dc349a50054a29dbca0357d3c4bbb))
(br 66
(pk 7 38 0xf730ab946b9a0fd21427b924bed2667376556adc415a123b1971c4cf1f24a4d6a757e2271b77940e6ed7c1de067f2ddbcbf1f897ae69a289fa556b75ee17331bd549ae3a7827bde3e0685c3d2abae76abe8a27d520f0c9afb7f0935cc4929987861b74cc04afbbd586a7f2ab94f7110fdd70f4d30b93d5f0383ef4dd1ec9de5d70b83c0eaf9cad72d63e9b92d4e75)
(br 60
(pk 6 20 0x5df8cf35a2d4dabe17f225ad59ff458f0c0bad5360ea40d27907caf01dbd26222963307eb80fca8a2d7c96a1e19f5c172987d9a40f8ae1b955f75412f)
(br 84
(pk 9 29 0x76a34a5343dcdad1c677121ddc6e6fb00926d49f8dee41deee8d5ca28e9329a3b20e1a7d978c66b85e05f3f0d951058b56e96090c0e2733a4dc65237c6913cc03cbba5acd33e9940fb94777189b97116781ceaf3a2a35ba209d544bcfb6a0ed7c7124be86c062f890ca3923531b71249bd1b349b820a87c3ab2a0c84937ca6e269de39178dfae112584b69c78613a0b3a87e8d75ccb7e04f984e1d31b8bfae059589617a52b5496b098f1d806e4f723e0a1e47a28084dfa3a67653dc941b41bb776bfad73e92d5f75ef4113ae2588b184d7f3bc7723c4b3904fd40491f7a0bc9714632262bdced896de455acfa1260be83e24377546b957f03a6b980492c89bee039ca3ccf8bba7d268a886f122230cd0785c9a631b3be096b70c4b149a3a635d3f9b58edc30781514eaf4f75cd7c1ba6a7e4d25fa0fdd7b044a87cea65f11d936fe78c5227940ef5718116f3fa2a3dba0b5fcf77a85c33d78bce84996fc82b969912dd15ef7376dcdee65ad7b1f95)
(pk 8 28 0x11e894f3dc65cbc567191f2f47b787726a74f0bdee3a9b877344e47d97e877a6d6ead016e8dd37947babc0a269bc931f3a79448fc0b474de72c44b3a15962f3f94638bd128d679d5ce6dfc448fb389f81669ee57ae9b3c6e76a2444ce2e4999c6bb9b8e76913f6e41702f0b32e328bf94996b3dc76371ef8d50922414ce71ee5caa420f9a6de59e179d8e27d8f7e5028dcce2236178ca2e1beb936fc1a6222f89329d7525dedddb010ea5eebcd2264c41bae4e4d058f3dd72793b0f09e374989c74ca5adca5f5f07))))))))
(br 112
(br 108
(br 174
(pk 9 29 0x736e85ebf6724b8e3a293129d0617f907bfb60b60d940607cb127a6c6ebf1d18b04add5f3430f985e76331c8ba35cc67374d270efec27ff13f276c47d17589d27da1f6ea354befd8ebfc14022727a7ee29ba9bc7196dcfa83268b12659631173b48318646a0cb12f297ef4ffe3a79e535c713d20ced2bbfd740dee798197717765a5a3465f231a786edac4f5d0eabb8e5bcfdefc60bcae62bf7f9da9a33f1d1c739a03238ea9c3273065bc19e9633174527b8ee6313b6573b6bb343a1a2e5d98e339b862a7419bc52c5d34ac18c242e418ae759e9b62c311173414328b9b9bdb100a2e3187c3718a1f2b85dda52188c3519c5c8367a6ca4e3d38dffc71cc5fe2b78a39342e3338c9cf70b4a0c52afca48e23835cc922f38c5c527617885472bd74cb15fa69f65d3726c1fe5)
(br 198
(pk 8 25 0x5b041716c6954b5b74078c9c279b02f06f41918ceb8b92c13f1f28f77782e743d95925fe8e0b8f6ebe212cc67d3d93f30c3028ebf5c772ff9055c7b171dbf1ed04884efab73a896e64a3b43ffae569577b8e651688924ff25bcafcc47466f15d3aef1189824c3297329dd53698efee6c4ba47e33b062474aa76f175cc5afeebbb2c06f131bdc571f661888c77a5dfd2f71d7fc4ae90518cb5fbcbff11dd1a37812ab74577ee9c8e2fefa9b4a02ebbf62bdde2306281906e054e7325939cf94e68e0dc96478a05a277d9b88bdc5fe9deed71ba1f98c4b53b8ccbee69f73391f775ca49d7e22730cb2895c8b5165fc122f3168e6f04bfdc5415ecd)
(br 210
(pk 9 28 0x25a3aef1dc04c6bd60915d3caafb146e4971ced199c350329ef17191c73d3b5948e57294a32fd19dcc9e32ec1287c8324aefc738f943124afcca06949fbbb9381fc9667fe3388e73d175ff8652333193f75713ddaddbee15ffcf63f7febbcffb71127dd3cc68addf506ec36693b1eca4f2eb8ecbbb2876745c07ccc474978d2c6523b6b13caea58c5f4fa2efcf4ae25a29b0d5862ecabfb049ffe2cf29f948e3b2f030d3ffc76e395cc40a13f29ff772e7f229cc6fc27249d5fc6199bc5744a7b7d2785d779a1d78afbb86f571d4b1dbe9da3708a7ebf5dc8b72f2c6a46b98880caacf1dc3f5dcf7c6eb809ffea2e1d99b945d9add0eca71b8cf34174aca9b24bae71a0c1eff9f534bc2fbf8928e65ddc9e4fdb175ee2b94b194ef18c4e9111bb38047e72a912c036e7d5fe2839b2ab8bb86e394a505c95da5feee3339b757336d7)
(br 182
(pk 7 21 0xc65717a9ce306a75f04a6b7425652abec1199634d5d38d3cbf4d12ae811ec161bdf8e91089076b8cabd02e94838230c453cfb8d4e6d897441835ff0c353924172b71c9ee6fd87fbd3622f5fd6b9d9e2e33fd2bfbafefd93832abb863b170fe3303571d7f254d13a93787b813de4e836e2a89c7bfee1f2e48d34e4f47)
(pk 9 33 0xb5dca3fb8124e6c42241b9a0fecfee28af57f0207a5df057aff02befdb3f611bef1e8cbfbff36220f2dba4cad7a707a275ac65bd2bbb6bbd34757e172ab5a893ee87c1fbafe50d821077a75065ca3d362e30a22275cd8a1f20c4ee55fd4b4da726476c612abbdcbf4710488fcc962f7f65d018ec5e145824412bf9ee7d82c74762f024ae4ca691c45db4f0cbe3b1baf5c33a8bcaeff02fdd395413bae056b907042741e62252cb4837dc1b91a83294d6ea1f0669c9a1717c10dcecae52ed70edfc7a7b8ba4b3f6bfa78339a4199e697f8ec9d77af428948b40954444f4b5d4ffb017a58b4ed189740f3d71c9aa7751fbb5d5ca7bee2dd4b5e9063129111685c0807fc191e84be2edfcfd92c2d7b84e9e2f6512b951fed20b994ef6145fdd72e53620f51dc7198ed4f61827169eee66d68d5ebfc0936aa30db5dfebded8ee7bd1a1f88db8bc32dea7e3b932a5aee87ddb1db327b88b197ab584fba1293ae91c17dddfb097d0f9b58ec8ecd27ed5dfdcf776c9931a78311141bb67b83ea416f)))))
(br 174
(pk 9 26 0x1f40a52e55897702d29f736019f89abb7e0cc814b3775460050965fa2e3e81293d986bd421966ce8423b3676cb0ca054a030656efdb984f9e213b12a0c2e2e75d76b942739586a4dc631c582574b5bd8bb1a40cdba1f20cf161837ccf19f8ec625c95924e3bf186849aa44a8d2b51065cc6ec12031d310b8cce4ac5b2c62c7dd82437e50f9c60c9e7a5cd1a3141895da329d678b81b8b986a40f9f64a519d5dc3a621dbf0addbcaae32f8efc832b90da68f530d04524a6302316e96b1d86c5d940676819b767a6c61f2978844e1b20c9fa571e4c419a76a4dca4cf44f4863b0348330c068e30c1d4aae4f3ccfcaade04ef60ca348be91979937722f4089f94aa1b8184f0f8f65ad74b9473793615cdd0f91c9bad7b11dcaed4f71ce330b7252fa03659bd36b79f87b4a0505b8d1b9e72b990483659c62e9e4fc9c375551b3c3127eed51925749fa2c4b8b38d1c7681b8e337d9cae3a8d770bdcfbd699d7dd832b51518ccc613c126f160365239befc025d5f93ffa6f0657227e735ad497494726180cbb938c345b29548e1e981a9e23e7b8e77ff0f2ae4181098ee5ac574a61955c701974a327679cbba6fa7)
(br 106
(pk 5 14 0x2639da523112c1975c826f597c6aa7f287a4598c7b27)
(br 102
(pk 9 25 0x528d114fc314f37832e609edd141909e6c062d00d3889bca44fe62d63d29f8eca8ae6311bba4317684beace4d8fc0629e5cd5cb4f2d61fc721e8ccc77a03302f52729efca79fb8e228d529fd7a291f9b1463f5c7ef993c27de86d831b82d7385dc776a289cdea7258ea355ed3f2c406a774dea8dd71c8c64b0963d0714f8a65f273949e275ad74631887a5eb0d770e49ce684b5e781fdf97f7743e5d3edc36784eb59da9fdc71153a2c4f5f8c59ee187accbae390e5d721a709eb5a0c4f9fc5ac6a227dfb9fb6abb54645872bd6326ccebe2909f72ae6679b861062f962937386b18e2187c17cbe20d160b9c9ed06e654f70d8fb86a2cc8e4768ddce776d5f1971d333eaee39cbe329132fd3867d713e1f05a50154e4f735f82e6c2565f4d9ec16cb27f77a9d157ef7a3b9087acc8e40d5d17eafa7e42eda1f70c5e1e9554ecbe05772e93c1)
(pk 8 27 0x17a7215fcdfe413e546a125fd2a1f730edda2fe22418dcb5a1f736c5ee74b196b9ee8ab701b9536bf1d343e729d3b462e649af8f757d092f29efe4a1373429acd29fbbc546633b4653da7b96ba58bcea87c0d188dc76a40956bb6b1718a1faf8946c74c062f3b4763a1d9bc10e9833b5fd1a9f8bc43d70d8dfd28c41ded7e66e94bb5f2ff3d0eafebf0d90657f9442a474c6ef53dc76755d026946e17f05015b6ca76bd46dae917950f95e4ddaef64d2f2fe9b5f229996b971ed8f252418b833b5c069b2e8e5eaeba28c474d286c289d405e51d8bd7fad2fe3b6bee37a8155a56a1107962e27afda04dee6c1357cebf65fc854a1f17b97cd8a9d35db415d1d8dcf74f)))))
(br 102
(br 172
(br 180
(pk 9 29 0x3fb2b707b3d051232bda1f57d5a3dadd1d3e5ac0f1bdef4fbd56e0fdece330f31bc0d1a34c63146e05df914077aca39add9492bdad73a97def1c4831a69a3a9f6f078dd6245151e3ba614bea88096516611880f8d9c1879a14dec1a0adc2e1f90d2a4429bd7ee60f1bad7f41363f6533add9e8c77320c1eba652269521779d3e9b749ec3daccfcd18ecf36c2cd58d0e81bc40be31b8a156bfacb5782b4d7de6b7748afcd9d399b86e2e4d9ae750eaf4c404fd8fc7b6f26ad64d97a50a5f8a5ac05ea0701adcc3c61f95ecb37f2e252dcf653c65f91f99f42b525717a259cbf0f3eb78de4c3146804c26fe6e32239e67acfbb16471d748a5cc89c7732523b79c79647d9c177a8e87381fb7818de224b0e662225f1a1bdaa1760c068d4d2f658f7048efee71cebb1451bd289602e5d7a67f7da9260b0b89389229565a7f1940abeb701bf61551cf6667bcc045e59bd112c91c1a0345cbfba62d76eaff19c6228a277ed84588e80ba6d4670c51d6528351718e8dc05fb38f710bd288cd96eb25ed76a10bc6611c6fc14ccf418f0794399bd5f452a2954da344bfa6514c10b2be943bad61fb2c532607911a61b6716b59311275a74fa6e19)
(br 174
(pk 8 22 0x1ec2f7daa4371de30de4c52c20c972b59f9f42c5db269a949fad5bc7b5aa0a4f2c17058eb2c83e76988549de94f28a798dcc2e9658bcae2593009392b343a60d1ed3f49c3e71d36241e4982cd34197e8d4631cef5721ffd4aa8b5165a38040d4fd6b9b0c42f3d7e804c21fd73addca63c605cbcdd3f19efc1e33b95f41687d7e3a601b54fcca895219d3f57c11cbc68e79dbc0b20c8e947b1622e0f2523a7e8bb20148ff5ca6f29256591a669f623eeb1210b8e892c31f73f1888e779f)
(br 186
(pk 8 27 0x1285a2816e56722cb13ec6e033a67feb3c056fc67195ecf5f917727d521cbb3bede3b5136e3e9b2e308fd3f064447d675f8de4cb9cb378f60afc649b20f0b4da28b19a719b808b171dbce33ed3795d97c04d32f311ebf5ca421b017da6f17107a6cac2d4bcdf657e0f031bcf175cb0bdc63f2d5ca75224d117da2f0fd3603014a9f1cb7e3720d969b931962e258967a69abeb778a4be7697a6c61187d42c953e028be6730640afab5895720c8cfcab5378c41ecb3a2ee32ab80d2814253711e50ba7c3a8b18b9700c2f64030b8dda673cb128e90da9e74d0b1361693bf8229f8c56490d83c6e053abdeec4fdc50fce345310c4326f0c4896b0332644a4c1694744505d9fa4b)
(br 103
(pk 7 26 0x2f54faae6cfb29a9f88b8c5e1fa0808eb2fa4c77861c2564931b0595a7444f7abe528e71f2cd84dbd44b9628bc18ee3015b85cb59b89b058639ee346acdec4e72ca6c9b3a95d66f7ed1396512f7abee31d4f8cb2649fd27cef26e7e9a5e9b825f1d5aff6591782ed4cf3b12bee5fb33f8c194fc3f1137bed015b84be30c2cb5f2e3de8e4dc980c4e458c51377)
(pk 9 32 0x5aefd9c53a1fa17d902357ec6964f4cfa4264d0661886ee4118ecdde1becab4752622193edf719e29964fd09de7d26fde38b4c0b2cfd228199d05ea370dab4b58e8ef1c4e1ba83cfdbcf261d9f890899f20de770c2e577a9a6b20515963bc14379aa5e8a75b222e3568ef5f889e188aef1b9bd6b1d4f98809f8c077e8462fdbb6174d3b564023141a7c83f5179452d51d5dd121fdfb0ec14505da82b894772ee6e33a8fc5c4f7fda5757c714da7dca41908e62f140aad0d95b7e12c61e6164530d4738a6e7371abcb28a44228e0b9083241fa74e90589657bded5414fdd32e9e5836ec8dcbc755a56dfa6c3a8e2c42d3e3da1b0bbb42f2b09f7b53a353f2f7ec168bf49f051f4fddcad46ee58a3a03178087e9fb2f8d9cb2ad07a7e5d5dc855f1123a34af0fce3be95916fd6a4d89b82af5a8afe3452a2cb0b165d40ed5416354c71ced795e74d57c7156979cc8f3e32f941946a0bdef5fda93e91c44758d5c35fa34221918562f3a7eb711ce205e58a7940f3793bd)))))
(br 167
(pk 8 30 0x251076abf1a6f786439037ed868886e1793e0fdece907f41e0fc18e46ab36a1dbf72e30db83f47398e4faf7ad5ec1ebf72e167d930ccd3fab51b8bca883ca7b640b8d2b70bc1aa4e3d7e2391ff49f9fd7eb2026687fb888935667f04b53ae1e9be387bebafdf5d4bee499c8a21e819418a61b1a3ae4b653e751ae1c4eb8ed50be3d274e0f56b2fc064ea615538f547428be92a2d1f873cc0b69c78d18f3eb4dcba340d56f148a3d29d969307feced2fc3f33306444734c456aa7822248eb5699d7bf53b4444a74b34413ae3f698291205735ac9607ad43de930c702ecc1fabf6887a9fa35c70a25ad4f1f)
(br 177
(pk 9 30 0x8f184fb3d88a343d51909c60a12c323f1d744f10fd282c74ebc9bf60ca95d70657dc061e9ec7f7a308116b5f8b5c984f169c258f4747c471f6c3040b63165280bae02becd19323c9cb591eea75c831c55afeef10d9ce6a8c96698751d64d3e37eb86da26d8c44f4e1b9a21942452d63720d2631891122b07c7a3ea72901a7c4e3718a383f3a9ffbc0fc82371c92c05a98f3bd2612fc44f6f43d4a934bf336a8c46e3f81695d123f717ef985a4ec287282377ed0cbd8f80627023a8a5972345ec22d5967dc61a90c4120c9f30b24c664e13a098482747e05a0c6e1913f87ef786486c35f60ba724b4a88541abe472547a73631870a7ac54f80c86fda3e7d80f1872458d0198c1f4e730724bbd6e27b3ed1ea72156b1f73ffa3452909268abd17fd115385f644af5dcd6b3468ca747009de5)
(br 187
(br 160
(pk 8 27 0x173decf2e988acbf2551416b3d708865a2215d2fce275d9dd4752fe3e2443460fe31cbf44c3e6888a9ebc5061b5a8224d11415cecefd8cd0915976c96624710fc750f56a8c3604e17d70b86c6e67bf17b349b1ebf07e45c6ad31bb9d71461f7f26083157d48616370189c3fbbbf65ec9a28c51c592d61fb3dd4d1110b20c5e8c743e1b2383f935aa52fe3cc6e35fa31c9a4942c6230bb48f27194adfb0187e0183d6b16b3738da3141babd0613a280c3f0b4c5744d0b473562423f3c6b8b43faf4ba7685a243f6983bc789443fb2952113a2978235bf0f14e8c98c32f43f8b91de714a0c1fe54314a8a9383f45ada2377d4685e0689214a91d7e6ab46292a632266505a693b9)
(br 180
(br 174
(pk 6 15 0xfb77597b03516f2906fc557dd14d97a1ea56a7d5797744a5061bb91fde9b273eb4ce5e3)
(br 223
(pk 8 30 0x9a41666cb7bc95f6a39c368d3620c93fee21df3c9ffea2405467d554983bd542880a2f284e5506508af8fd14aa1c87ebffa9f9a05cd9ea0ffed473951ac1a6c4f4d55539628ef7a23a8c845eaa8ccaf6447cf468a794e5b50be7f3ec98165a8b89efe080b0643fb2930849c169ae539555968a145480b3f44bb81752411ffd0328e895fad489ceea1e4565afb80fb9555ecb82b53de3f6981765af5aa55e5010798d14b58c4e50c91)
(pk 9 24 0x3ff7bea2bd8e217063a6c1e4d2023962acaee1df121b7b0b75d7eb50db4d9e219b078096bf5551d8a511ecebb0cfe03aa3ae95615f73962b939d1b7a1de3de58c32a02e316af7712f515eb83231cd30158ebd0782c89c306387e2f23a7f49984bb835822a8c43af77b23bcbcb580e379307f34bf7392ee4f447a35f93fe8964c2d312c502c8b19f5772cf5347791d77a4c048472cb0d347386c86eefa4a0c91d15973f88d74468faf2bed6228b186698673fa4d7e22ea0b87e9368afc6e55293456a023096bc3012d6afdf83f470d904dcbd9b0ae4f9494556587e930c93f87e0ba50be4dd40c91c32e3f5ff88163082cead55e8c4b598d1419552263505c7eb9d7eb50f2c91c1905a2afb82e3f71afd6ad3ccf49f7a87e221c8869bf68ac88a39c0512d5eb8c4bd5ad96066297a7b1cb71fa60f94510bbfd52b518d41924be99d92ee1e667ac6a0bac864c603a24727)))
(pk 8 29 0x1357ab25acf79867f3d997fb1f68b1171baed5498d19fc9cb2ea0fb9260346b3da2fb58b4b585a8b53d0a25f9377a3918ad44e831f5187e3b954447f2f6282d772297cddcc7d46568fe252b7187e25612391fbf75c14408e4b9d13a91f270b50fbc7c3f018b5360f014524e70fe754fe6623744b98f97e3f92c988f93a2bae821f8096201baa2cfa2bcbdc6a34491c612b3a8c23f698aab94691a9a6e319ad57730aff5422e3ea35ac9333c9da2bf2d62d6aee2592cfd0a2750b744aed50b11630663fbd43f56b8cb592746458ee46a7d91da222d53d83eebb83bb8c0aa8bc168bca0196b34d7efd87f75c3f7197a8fb0889edaacb05a2ca9cbc7)))
(br 178
(pk 8 26 0x25cbe4d891dcd32f69c8e268d3b2070d1c9f44f49b224a4d3b24d424dd69641a0474eb98efc7be526ce216a6ce44a8e1caca2477a7552f4ce54a26999bea6d3eafb863a472b90dead43393d4494d94689b733f97a6663b53fb33ca4fe13d6375cef09e9c8eea71fc555fac90c8e9f1c8cc8826dabc7ae06ac862b1318bc091df6fdc13b9474315501a7cb117b2f9a605ef0ea123928ae8c11a393058accfe04a73b9d7bf49877e52e495ca61e644a44d373d23a2c4b)
(br 174
(pk 5 19 0xf6aa5ad1a935f91c1e4242937ca2d74e38f94eecb12d919dd247fd85c40ee59e8f)
(pk 9 27 0x55614e58d28c0b0d1c9a6729c354d9d5ed2a38a4be520f0121de97a49973c69b9fd869a7fb0371a470326a2cdb1cbd77180526b228c787a1bd77ecebc6808e49ff2ce5e93964d367ed36866da3e9cc22df787ec4f6e472f1a359e9b1dc3fa55548b019b63947d3fd045bd8cf050794cd017e986d910b31c6e66d12a8044fecee92a80f75598f6a91f6ac9ce748ee8d3eef4c55fa842aac8a7441f71dd093d1cb7eb571d97d3484862d5cb468c3af5daa3bbea8d734e75d26e3fd9fb2cb32f51de7f5de2d1de61b8e3f8217b8f5ac8e17d965bd6e54f428bdefa1fd7793732751e9a34aa2c9d409294afc8259958ea721c3408b7ba7d5e3804ef0dcee6116a4c7a4e75cfb1640a6c669474778963d268d4a9a6471c8eebd39488641eccc083ccbe3fbd4339b23a24457a69b187d390aaa71bfdd52ce65fb3d48d2141cf4be69c791b830ac8e94f5388435f63ed6be3033960309dd2a73ed0c2b5fad53f91d1ce93eb8536a5a10783224690c944e21a0f7ae75df6239e29e91065122b238ea4c86d109df6b57d16878957d94eea29d116fbc4fec2b9746bde4734f54716797e779c7a226943255d4d5033192beac343bcef724b)))))))
(br 167
(br 92
(br 139
(pk 8 26 0x16e5acb11c466c6ad14f8596b0fcba2534e0a293c4b538c4925ba6f445b9b6657ee7c961247a24b1051940c25ba91e15f33ab7406fd8384b12d117b1a8ec8f7b591f039d515aa699491d8d53f67eb16028269f038587f01f97592be8fa28ae9c443c4da575d4642f26e6e8dc92f2ebbb10782c848ed5b9c4dc7984728209f9cf318e478fd4e3b20abcb591fba09b741a89f9b2781357b13cac878e99b41fd80a490c35f2f3ae996e1fb746364a70f6d80f8f1134d8b5b9067efe0c63c96098ef44e80afab9d6e699edc32cb2b44070b8d)
(br 151
(pk 6 16 0xbed6cadc72afab4f2afe8896074f96ad3071f2a78a2083c0565296a268934ca5a28479b5490144fccda2455aed4dc07c7a6c050433751891fdb1b80d4f7e7904c3d6abf47)
(br 160
(pk 7 17 0xa7b245bf2dccc5a76862448e53affdb1e63cef15e75168bd4b27f55d114afc8e4f029da5d70c0f5a76d16092aedb455a578bc394a76acaee075701c4ba2b2bf1de2d76c7eb5071c9d45e33195093c765d79c6e470eab9da82d31ab12823bd7f1cab4063d)
(pk 9 33 0x9f02b9f44c7ac96b1fa3e4fcfd6e8d11eca391fa3e9f6e29f949dbf4aa5d0cd5f424a5db47c5e04055707f646dad68a36e341f8bc1a8473a5a94fa9f370766cdb5d34547dd8e350ec638c2a3567e8791e06a1615f4a75f4b3e73cf1f452fe1617a7f3fe43a892d6fb5990ecad39f438cfa3e69bce035ce37590102c3de51a06a1fa2f30677fbf23c2354a045fbf6265fd14d3f7949987f0e258e3f030e26e01ba66ec7c1fd912c693deb2059f97f45a72caa80fccd1a52a7e491883c446e06974aee68ab5845acab529540d25d18ae75381aba6434a34fdb503cf3644b6a0b2b6fc69ac9d11fe5aa8245a91e8ee3ab9757e891b9c45aa12cea96b129fdd30bf89b2ea0e91fe71bafc0b120e226c91e8ad323e3ead411d91c6e1357c97e80322d18ec59d2d6588f2520e7572e8c72c59642e195a3504ed79d7e29312d52ab438c502d742f0f22a396b137f2fe3779d962f7bd3f9167515a0924a4ed07b99282616421deb51a312b628851c7bb33e9ed1))))
(br 105
(pk 0 0 0x0)
(br 87
(pk 9 29 0x47810fd644747c197ed051aa71db8edd4501215fd3e059a28e0f8857f5dc8f64a7750f70d526026b78f5946b440e4a165b9a64b15e3f20812d61a616f75388d6515e1e769a658a3c5b738268337f4699642d3e2205a3975cbb2dc32b81f094fc3f11d2a7847689a6e18cd8d50f9755f3290c242216688c4f669f5d2689c5857e7ceadb34dc69fa6c7e4f5913e344b16b59a72363e059a6dac0b4bf5d776ced6849652546e191c0e5705128329b498cd8370d40a420292becfaddc618817ae6e4fc8f428911ec9daa7039120b4795a8c5ecb70cae372562fc80b0384d471e47a29e5640e7bb2c8db74992dd4755d114d9d747811634ead47c76cf7b2ad2b8dd3d5f4110dcfce2115dee824f1c5f4af76d5a33bf8bbfe95e5fccb8784799a0a340d70c65c72a5b2974768fbcead1755de546d1313cbeacbae0b47bf0cc3ae97463df48e8fa09e55c2f3a834765ac57e38ea8f279cb80a9cf78aed94e3d52d1f413b43b7b6bb814ea1fa252d90271e22d9755393d048f7e0bd4f64394751a24b2a89cf8c65c2f7685f5f03ccd7e5f83d625ac47ad2e96786794afb7fb5)
(pk 8 30 0x14e599f19bed7356a7f1169d7edc43f2bc455a6992c5925fece4f2ed44afdf5ef0fde45631518b45e4aa71b95496933b4f635c7713f7b80c5a769ec47740fce7455f29c662675e7e541fcd81bbdfae9f568c45e2b248325fc992a0ca37e9a294956ebed6e2fd8090fdcc3d76ec813982d8abbb711dd3f19ca81d6b15c168d7dae5d96e180b9f17f904cedb50c6fcbf8a07e0736ddb05a12bf954fc1e76d934d5a9e0162669a28e5e70ccdfae4498a6caa109283d5c3f4f2d61943cac56a144f0cf237615e7454d8ad095b8964a5e9312adddc4f6395b92a290a9c0227f55f01fa794357381a9a60711135bcf80757c942c668a8949adcd3110c9e445dae88dc7740f25d98f))))
(br 172
(br 92
(br 108
(pk 8 35 0x4a75178a3130b0ab9c0b12458d22ff726ff6b765255b644a3ee578bc2f676582c025484be3636a7da22ca80c25f6e98d3f6e377f185e8248e0f4f81dd5424727357b63db544edc40f1e13ddc5b8c4e8ca6d6570395b94893722f3167abbaf4dc75d0ac1f197658ca5e23b380f3e33f8c96d41e47a0addba550b065d3e943271df82b7b07f895233b8d6e9f9fc7c7b23c3b7261738f82e04bf69b039cc2eaf02edd964127d2b4fc8a5ebb87f7a1956a3abd024bafee5707a7c94856e4452058172a32c57ef9a08a55e7d0f03ee90199c3f03f2cfa8e3a22d3)
(pk 9 32 0x38d7f0286d74d962e5c6269b673b6a42f8aed9d4bdaaf103832614d80c622b0d8163cb122d683b5a9483939755f7ec2b84f1eca8aaf97f6981f07e2b1da5465e6dca4f864e86997ddc1bf18ad3605728331271abc719384f363bcaf2c4ed65f3f60b912270134f8c9b57b3d5f018331e2be27ba077fdb1f7a3b4fc3a6e194ad48397a0d5a936bbf41d39c7bed1fabedd1a7125ac168ae5c3b96370f0afc6568fcaf1d1789d128e2bef2457d5fd74ae3b3acf875b13391caf2bf6a7182cea5899c190d95ead5ab4d1284f20e8c4eae3f95b9512957c1e024ed239775ac069f573b6af8e91cb5be8ae6c57d16fe425ac562fe193eba2bd6884049df6a25285e5a9d5ba240e44572c43f034ba024b5ab44e89bf02e5e8a7185b2c2106406b45e178b8365676a567ce35d0acdd1217838955e0dcd9622c53e1734d12376581caf0f03157e3b5017c622d5e820f76c2e4aad44ad4848e0333f1e17ea9c7f68160d5e99748fdd4518fd15bf56b27c9ffa4fabb3d04195a83d12cb5b8ae8e742bb3885537f1f))
(br 108
(pk 9 27 0xbd2f48a312de3e56bfe6210523654048baa739b38ce3cf239eee4f78c41e61468569b30a3507969f8840246312b91f91f5e8641723cdf946ea383ced2ba538ed4af1106e0df8caf110650687c1ce57078ea0d176781f2386f0933d094799fe4c40fb700e7e3418dd36ce7a91f9447a0caf03ef791fe55cbc915d43f53afe9fc22492efc67a8fd1f89b533c05720cb0647d1d4e1f9c6d323ea701065ba1e9fd3f4db9484ea4e2378fc4bcf53864adfb2f99da47cd932d51a6af38e3e2fe2794cb72ab842d30caf44e7d09fca386cf45cebc6e52c4a8a12c5832614d994bc8f3a8321e113c7ccc64c89d1f6a83defb51da942c72f3217d536f787e4d91895f739409189f53226cf712221930c170d3f204bc4df1c51ba03136a1d5ca89026e34c36fd4c26e8aec4160baba6c3f5ade862940c9287895fdc9c08dfb8e2b252fcc46eb589079b59cc9d7a76ea9c6554d98379bf5a8063596618f9ef9fbdca70ae257a5787e222298bdd7dc05ea5b9b81f961bc7c899f8ea4e1d95c9276a391f0b9f)
(pk 9 35 0xf7fabd568b5a4cbaf576e5465c93130fd774fc951ac5a12053e9886dc37da17658057ba2962adf27185885a62222dfcb59cee476bd5682c637e1b95cd30f2fed44f93ebb8c46ecf98ed55a93e0d22d360bf2fb44e892d60f499797f3b4b13a81a5ac769371dca0e4701a38ce3419791a6e77ed9e0e58a7d368971add96cf3dbf6c6a671b4f95c3f1ba3a12c59e414c2037c4af49869f30fc4e73bf85fe461a988aebfdf95f0fcd378bb6bbafc92371585c23cfaf6b896efd04707e30bd5e71ac46ebf457db51cfe879156ae31bb3c2e0f22238f50584d1d7e177d5ac48f69fbd1eefe05b4d14667be5cabf99cd3286a2999eab995361f89a6d4af4983cbc2f222385d3e551bafdf693cc715b3ef28a191ccad6a0f0bbea524c071334d7a220f70d7fc711c171b91c57e44447110d8de4d77226fcf2e3b4d081e4a1bfd17ad71e01c1a0b5aa2407bbae4ed1d8179602dcb771bb7514cf933b53ecb03ffdb728e34d265c4170c8e5479b2d6e38939f5ab98321fddb789257276962dd27cdc262e269fd1f6fd5a9a6570f11d6a2f0ba25c74a1ecdcd3079295d741b3987a6c4e58b8e0bfd2d65d1bdf8834f8aeec7c93f26fa8446ae35fa4e7f1f)))
(br 109
(pk 8 26 0x1877477814a4f6fd84da2950fe13ad63a02058cd65d4c11293a3ec1bf6024305a977442fdac5ec1131293fa1427aa16216898c704b59752db2244e5e16bf609d139d845a1ebf36d6b8fcbd23c7eb5f304e9634376cf3614f68d09a551436bd2143f7d94e290fe3d156794e616f29b84e9f184f623dee0bf6ca2a241594a270b0721342b1894836629669c235652392cb231f38f8e68f8e56c60d947ab4362c67ca54e259a64757f324f93f1e478fe31cb257e3c1cb236c7ea72a28a2b679f603eba3a8c74f8ecedd11643d0982d3e274521436ca053b51f02d65d4c738e55ceca6e190721d32e93ad74f8e91647b21cad713c78b581ca6349838a2c5f61323c8f89056ba47b3ca329b84e650be31f73f)
(pk 9 26 0x4783304a4d35dc16f13b5120baea0bcb5b99ec2fc1b2ad72a23f1d6e9865c89d70b4f8b81f06ecabb8326176cd886205dba6312cc5951f44bc4cc3d8bad7743473f7859efeb9e33e9412f1baeba07635448bd1eb5cc3ca0fc7be35ed606896578882cca745dc5c9549c6e6228d4517bae1de547b232f8950b12bdbce2e3a69d903e388ea7b4175de7448eb955a2b2b864653702d484d5f1da7d081347c112d77728eb8c446ceb87275dcc9c2589e29063e3af2a0a3734cbba3d91d67c0b2d68f53a290c051f1146a5476841f9c48a26071d0f149ba8a2f719486c75940b998c49d6bb98ba56e547ec8197691e397312dc3ad0e5023a663711730dc6386ea40fd1631cdbcf17a512899ce7d5f1644b4a1e0bc6694edeb84e0b8640f8e859d73b1941f47a20fcea171b86c62d507f1a611dbf))))))))
(br 140
(br 151
(br 154
(pk 9 29 0x3130d2a06ad0be1e5211f1c0f2f79c379f18eccce2bc4862449bb78bf03369eb144bb500c6e75362f55faa96fca56a2a57896e03251700cda4f6436af82a20e3b06eaf140a8c399f07b9f12b1813a88df68eebe7a95e177317d7787207f100e7607a0eae7881ec64355c518c048ad3f646e6f5dee1865574a36dea07cbcbfa7d64e4b25b839de5422ab8122cde2be48eee188ddb78d68773862bdfc088d65e3aa0ce55e24e4dac9641ebf03bf621b622b05feda9601af8dc42cfb86ae2b9debf97f7898ce4477a19ad4ce1b5fcf6bc476ed8dc5e4b8706d95038e5cd9257a7e2b338dcf6edb8636cd896f1871888d13261b100ba85f8ab3518bc0fad2914c4a6ddb009bdcabf80d5c89d51643eddc3257886c2e2b09ebe93420ddd45e8a1e949285e9c5115bb9b32bee040487a1ae727afed7f1b13bdaa032cb1ab9642b838e46252b2eb1caa635dfd40487ae183eecc8ef59c3e1bb0c2ec5ed8ca4b10c9c631ae777603c0f6f1dabf2a9f3b77e12ef436170966f7f75deb21b56c39148d76b6450e6ecde255dd7c9fc29248a1912c87b2f11d6fc5dc54245058788b0e235a18a1d6d13af)
(br 160
(pk 9 29 0x45ab22e4b99857781e876f0f405bf92a24679300734466a89deb1401e48627267ab1d4271f9155439ab7a873efa722aecabff2d82f0ea5f4d11df8178a7aa25bbab6a2ae79c635c16dc4de61457aae4aa895de4c8c95bb8c2e37392544ae732cfe65c87a552217cf7adca7ab13b1d94642f8ea1efee07dfc8487f105f4a5fe6a4c256191c51161ed4a7115b2d73c3ac5e18a717d75770387ec909931a9c36dd0fdd43759ab18936ee36f24e37db0e49a1ceb7f11db8b25dd6cdbab2915f4e18dfc02ffa53086e8526df2a0ab43b282e1ecf953fd6de24a2895dc5fd9145f91b861b1c8bd5cec1442dffa1d26ed90b716a9d4ff233d583b2dd39b19577664d6db8ef5a9287afdde96e5b25576a71de4ab791314e419938bd4e6f118e513aa2d8d7257f70f477a9d36f476b98209c3c0f8ad52e85f1558c6b8515c9d4dec93b8cb0fffc316f01a09063b568deb789227f64c82e89d506eee7fc39fe94951be9d6e4ae0d34ffcf44ba87200919ffcaab5ba3bc2f8517ec943d1def4391bdd9ab73af)
(br 166
(pk 9 24 0xf6abff15ef52dba4a9faee312fc7bab20c3ca8ab8a7b3092b0477932553b9e3766a864ab228648c952ca1064c2ffe620a7dece49a064a82fb2853ea5a6a8d7f05c8dfb07e72935da1edc4df8aac772a80cb293b70739adc06612517a90abbc4aa1b32827735629281e190cb918f72630fec035b9c8867d0e66072b64578ade1e7d7ebb3b17757d965dd6a669f1ed061cff4388e28379e71a2ae9e24febfc52167c990e0e2acfc72459b15e072a1fcabbb73630c97dbe3aacf286b0d7ecd5ff2ed8c1e4ca96a5f5baad7f1d8334e1190daad0ffa1c62820520a50f6a5908bfc57381f1b8c5568a5d349b25b0c643ff7e14b9515357205ff559577f8b1ff145942a1deb564add4d18a9c3c27cdf3edc8a15d58c577732543999fe9a07c36ed8c54e3707b1624d596d6e0e1856c49b20f03a9dcd3e1901f27c7b319ba1b58f)
(pk 9 26 0x87f1ff6bc92c5832c37f61ea0fffc0887af6eb0dfd96cbaafdd8ff02bd33009dcb37f9283f0a423c60c7ac82f02ff233ffde3df287ab2da3dc68aca4445b4300c38951a6df8846f11447b43ea8f17d90f24590dffbc4a41edd8c8b30e0f895ca43af0c37bcc59b5f0e892d92419211588e09cb1e08925cacaa35aabe0f4796c6e316145fffd08ecf1d7aac5228c1b77550b8ec5967ce7ac78ec0efd8c40687ab0143d4794f15fecc8081cd5450380d5b791a8a6d6eb244557218dde2b22f2d889af3b01c380a3dc525231853d6361c0e5b2483208c07ed614697c1af8536cb6578ef10d21bd9ff363330e3f374e24552039ed8453c6b78da0122a77f729c960c6f0321b302e463da361eee1b65b6f06564363b90bd5e3045de8771b0661b30fc1e36cc48d2207c07f10590516fcff43cc2346985baa70da1d0487c28eca45e8f596bc1b5b18ad4979445331780bb6e19da59ff8de06013116ebe3783bce1b0de1cbf3bab95))))
(br 121
(br 127
(br 108
(br 160
(pk 6 21 0x35f9eab5baa74a85bfb09e97c2736db139ebf60d4e6048be69daed92bea8e772e1e96c5257338dd34db248cc8d22703d2747cc32dd58a456a8e58c1aece952ebb6bb8dc0a3107)
(pk 9 29 0x18c84664a4c83d669f189d5352a31b692b14636a8e5543b818bdad86ae719a09b5bae1b321fb9a18f254862f83b8ce425d45e5b0be96849dfb0398c72cd28a3144e480b4e51e9f273ba25fb70dcd34ea0311e51cd055a86e449bd11508122d395c7b18b18bdb2b9ea9c06e3197194bd9e0b1baf667a1ae406e320995832d23c7a60d042c07bd1259ec67720975aabd6ebda1975c82cc982e7a06ab81ee64371a7fea2fd48944779a6d1983d4907a038939dc8c79e4da7ed82b775779a8f5ce2f19916c944b384ab2cd297baf54fa2528c61e0bcee8f79d3e5b44afd25081e90faa3cdb7ed35ab14413979f6c5f0458fe5b87d66491257e0e4380e7e2edc973141e679ec0e72812fda2cd333d5997827acec6063e4d0119a546e06a6c4db127b624c4b868a1e9da5b53b79127ed5cad009cb558c16b1838045f4a8bba4915d56c6aa1270b40cc91b625e36e8b4080cc9b98fee89caac34b64ae64af749320248510d4fd12dc445a29ca342f885c93ec2d1fae48b7a4a98f54b92d8b4fb71a24bbf2bce877f74fcae4a5c818f86e31ba80f45c7c0cee10e542ff0c38e29c81c7b5b1ae6ec7c1618d072adef7))
(br 164
(pk 6 23 0x1cfd51e5562ccd3f110fd924f36a9dba0063fcc84f73693d15ba8f951cd3f45018fa14624a92c828fb787a2d8ecf72e8346d75f23e248aed)
(pk 9 30 0xce07f2a57c3bcfa255abf63257066527f32428da861ee55cb25c307ca8458dfb1686e0f8a434d0dd9c8b0de24fa425bad13d744fe185787070c6f743f28ae4fbf25798ae5d36c0e4fb913d14dafd80921a572408279dcf8775aa362ddb03acd349f877689eb303e7d49ce3cafe78929f1882cb68f27ce4c7049f086f65d1ec0f759f1d7988b0687b8f8a21f9d091e43e181e0e03e2c9f5442f5231f6c9e4e2da29da52199781c964a8969fbd27d134e20ab8870fb362ca5a115d24435a218f2cc9c49f39e70503d6c425d4fdfb13986cf4396d9cbf311db5dd9ee69aa739b5094ab46e02e2d4e87de751acd28ce0f17924946e5282f396e24e55fb3d1e4a9a459515389ca4b63179c1afa66901f7b589607d4b24a8c028fba2cce194ef03b16a58decc3776b2b974b3bf296e52d89de75ea116c654314278e7134a29bd3f4796c04cabf66979c6287292b828948f5b8922487b65fbe9512907a1c525f34cc052518d4b33bce0b2b548ccbbf4ae895994b014b508840a5289492cddac5c9682ca32f3790ad89566312a2fa2f2d9054c739722f00ad9289f7f50dd0a0a8c7b3f1f)))
(br 104
(pk 5 25 0xb29a8f5187ec91ca08f7574fcb6fa3ade3abdb32f527f1f3ed7abf3696496330be27)
(br 113
(pk 2 1 0x47c4b)
(br 117
(pk 9 28 0x1b47308dfd3f953187af5215997ec8601eef57c1e7b5ee3ddca9f8bf2f89e027bb9b68442d5aae0119c103d01292f0299ceaad454d27a4831ab85f02a34d2db98e506f42f22dfc965692886dabbb9a68de0bb54c714964d03f6c675b728db04ad9f80ef7644aa790c4f2589e0e2d2dd392a20d3ccea336b3c6729253db8ff64af31efcaad00d90def74a90ce442de95f829a1b90d053628c74f3e22b18964e3787ec35ef4690accb957aa736c79f55ced19bce0f734a254db32d80b64e7b9449a57bb82179a94dded639c14d9975ce20d907966cc028d5f685e2fb28d559c1733dc4b7d8f601370be61431f6b10ddb24d0576d94573c1139940f896bb9eea31d2496d9cb314cd0732c962842f36d15e1781ca8a3c1e17372e9b51a492da785b4e0fb4f6d59b3c66c93ec68773617c9b64a40a31bdb94034e3da9cc2722493934961845eda496a81ab24f62553b189639bd01f186141331519f2353dc76a78b3829f27abc9f2b91a8f6855dc6641c92e9ee27055181cb11d96c2e499f86e27cf89f4b3f07b927307590cdee5b2483d4edf1f)
(pk 7 21 0x258b3151207278087ee5cf617c4ab62256dee0195cdc7ba681e7c29890f52aad0fdcba9d144f5b8f4fdbc4ebd4d4fa7e4f9667ff60a8c830f73e9e4ded89e0e490b83c4f5b15e28cefb538ccdabd8f8375de5b2a29fa9dbd5aa333b99b53494aef57ed7a8f75)))))
(br 101
(br 166
(pk 9 24 0x1b8dab90fd7f342483fa1fafee4ab6a8cdc6e40a1b50955fb17db8c69e02e2ffc21ff2b2fcff6de5c4f47c8fb9b2965d40fa2b32177d86d4d38cd96f4e1649607c3f1ca7c768ffd5bc64b26d67a4dcbbe87ea70c88f9b40faccea93371666579b163b4fa3dcb9eac5a6c527a6c370c8654905b32578ec0f832fb07fb92311fb23331b8c4b1c46593214a36a3cb33ee3e4327ade1cbbb167fba90994c6058be3d34c311acc949f1dcad01774ce562032168cb8d778f033cb80a3b2e92484dd3370eff6afc2f4790ab55f36ca58d471632692c18f31946b87aa70960a72af806b741b970ddb4ea7f78f0cff7fff4e62fcb09eb6ff4f8c71e9a0e0330923edaa72bcd5cf0c6fc27ac62a2726e9c6636e31a11d56e7ac50529d190b0c662dd2162caa8b5a2efcd4eccb751485fdd195bc78a7395bfc8f97efd92d995c9fb0cb284b0b00d0a321dd5443a709714757f78f23e9563fa1c6660a312cf50902e69491f71d462dad8b4b64bd2afb5ba8d4102975ea3bd66ad2681f8f81a19e64b31f80d4957c25ad8ba7219cf8c71eff87ab)
(br 161
(pk 8 27 0xe6de145ef1c5d2f55991af75cebf4da3cbf39ebd3d1f1cfebec2590de9c6226f4d47edc12dbc4a8f4f05038395b598eced24abe1d9191f9ae3a242583a9c9b3e0dff51f3188c4b62ce57e9e12c7d5c8f88fb79ae2259e5c3d4fc38b6e77a278429eb71916dd46f4395d7e7562c456599539063e0731c793e8f66596a32b8cd8b110a5464b5b59439d7feace5cdfe730774b3cea23063bed664ff259ee53c7c5b8cb970df57965729d1f0bef567a081d191bcef645b7d9ccf7bd0b3f63f347407d78df363ed848619)
(br 171
(pk 7 27 0x1132c262a7acc7607d35fb2c59e6121438f188a0a97db42317c212ca1b932157c66388ad283f0518e9c8fd91b66d02bdc232f106b613cc6711185f2bdf815e55b58d1e1c4b3278154e84909822b4a52375f8ee3e36bdc5717c754900a1c3845ff0bedb1905e9ee5dd2e67fb19da3abdc451f6f)
(br 186
(br 154
(pk 7 22 0x44bbc95bc0e244c6db0e3b0397974714fb8c779d4623906e5ff40a4a4f862b64b6433597d6506e2b16362571d954c6af80aee331de4f22d65d462f6581dda4398efc63594356112517)
(br 160
(pk 8 22 0xeade6f0c91211d49af57e82a7046dcff6f4127b5ff4faa78f91f3b1e73af39a0668cf79ebcd196d0ef05f1f197fcb6308bf33798c8c067fc6ecb1d8e5ea5783d37b4729e3351fece617adbf68fa68e49f5637b993d8d47607d1f46c385e33215f9b5772b9d50e768eefe1b63e949a630cd7f6654641b981aadde72fec7fe7fa91b6de2308fd4d7acb2c74856e235fdcc5ca355c38c6ab4a3d7982f198f97f0badc5)
(pk 9 32 0xf3b6886b8c945682522536b8e3e1c71f73b2423bd7effab1b5056c65e5c46c7c74b6de075b3b2bccae3111d292f16fd58b51afca3237f814aa6e47f2d5f007566f768e4652541399b63e55b7c3843cc7ee3e43569a46d55a1dc60330aee4abfb0aafa096e3c8f87d224a2fb68dca51e9a2e014d60daf718881dfb749b57f1d0b9543f47bfe322ba3271c7c5957f31c8873255b723cab32a3d3428b75b5198a0fcff8cb269c0f5b51a8abd74832612378d8cea07faf0df99f63a1c83a1dea9a1bf9d58fac6171d11e918efc6f737d8f84d5784aac0a9f30c830ba51bb56d782fcd6cfa4f9c90bed2bb8e73753fbc7a1c63e5d7ffe36e9cd78bdf48463372552f8498722718127dbf6c18b88d746514b63ed571f06437e68f6d1fec68c9af0c94edefa5b47afefe7d254799462bf35eb66d2be8fd593e4647e6c14f)))
(pk 7 24 0x39ab2dcdbc64d7fb785d1e55bf6dc53f87a1745499f61f811c9bdbaf55ea7c92ab47cc602c957ca7e8e91fb747c648a948a6d0961f809498dbc3200afcb6afa8eaee44645f820c38a89d57538c4ae35cb19bd5f224bcffcb1d72f85c39870e51304d7ad973149a03194f)))))
(br 96
(br 166
(pk 9 30 0x1f4b77b3e9f7cc4f23019dd46bf7990466ec62fe7b9a860641c7da489f4e729f9d44319dcc2b0365a1933e329f9ec06fda9c9ee331819ff1050b3a341ddf68673f4b2462da4d58ce33fe9496d65fe72234d9ed2527c390e27a6c5ab73387ea3393a89ffe27d381d73e221c53683d9690cdb20eadd2932521cf7640f58f8c6d1f9166c87a3115b7c44555b1919570416f8db87be34f1576446317fa0f312734777f2517bc56667519748436bbc779ee2b03abfba11ad9d574cdac236319d3dfe3abfa4c320ef560fd26a5f18b685c465527cfe54ad43b9a2bfd779861e836f74197f8ee755fbb8c4f7ea1eac6221cdd241dfba637fb69ba4630c3ee1b47b46319fe8546c3446663d6ef1ba79f6fe5fe9e3c118ed8d655a674d7d5196cfb08cda6173146463dc987f3147385c66597eee8fbcc761873488d1e770bc386d3a877d1f596acdb3bce64a5b0690e1dc9419ab0396c746c6d55a4846fbfe43817c4559dc11bd83f3f3756509f40c74651ece6d91961184329533d0fcc31230dc46ab7d418c396b919e6c9be905d9f3f4f209f66d7d21eacddf13eb3d0873fe18d1db9349b6f4f1f)
(br 154
(pk 6 18 0xe319ca1d64928f96ead8311a6c0e168a12c39b887151379b71a24e80b3f23e950e275b42e31)
(br 174
(pk 8 34 0x1ca253acf028ed739ba7e01a75b85c4a9e1d7b13cbc76849824147df8846428e3044b839b6bcb68cadc93248bcce1bff0bb689fa7b79198d29c94e5825602b959eff4996ccaa70da9188a54e3dff86472add590ff46d27cd0dfba2b61d562b0645e82526f2cf9a340963c521c9e89247647ff2818ee38dcdb46dc180c37822b3780e46524137b3d196bc74073436a59f8ce767fd19ca5aa71b634ff317d30aae5467421566f0dbdbfc770bcd20d6ebee224a4fbab74985e21b33c32cb72885295c2e3a9b6bd3c9a46b351ae709e190753858744f931b8ee310bbeac8948ca3abb90dd03ca3d91a29bc35d1eda61219ff72e63d)
(pk 8 26 0xdd4bc75e03918dae96a9b6d7a9c850b86f5f8718fe8ee13512fa05b7fcb331bf62f569d40e171d44b5f7f0db46bea081fbf9571256c56f19d0ec3443b6ebcded51cb95569236a9cdd4a3a1735f346f4dfa44d588c32157cba6fd11b5e1625432028905ad8dabf8391bab86ffb7d8712958454914199a310576d7fc3cfc2b4fe24376f3ed59de0329a945e0739ff8750a673fefe5522b796c167dab8f0dd3f059377f038ed8690a41f5449fffb095876e8ee77beaad8cff6f2ff34952da2505569a04bfbdde29ce57f5124a72950b329d4c676b25197ca284ae772925e23adc59602932b889b4938a9f8ddaf0ba1))))
(br 108
(pk 0 0 0x0)
(br 86
(br 154
(pk 6 22 0x6d0e4ab6b98ac0e892d9d46636f88da8736293708a35bc751b86572fa7db718aac4627)
(pk 9 34 0xc91095db62a4e6ca46ed79ccac2e219b61c4ab685c0a46b73789b0c8d79b88f288a19017187e0fc88d9b44da4c74cee92dadc845785950f6164345b5da69b43b260484494e5394980d161c05af5ce412c6a7b4ba0724877d9b25770e4a9d029ec878a2ff37fe1b95836ff0cb19cc748e8321fbdee5c173695bc4d391d9d4da955980b2502b54db0fe42a3c72bb9bff4499fc46e8e61e7e1d1726c950c9b4397ff2bc42f4e9e0e53e346fab13495ab4f309f6bb90c5accaf5ca23f49522c388d56d7b5512fab737ab51a662feb3214a9b53f0654e8a17c72b987e8d67814442e6d4baf4f26d74b637fd5b91f56bd108326623820147dc8c4fa3ea19af118eed364f3a9ca1b83fe6191ecfa193ee698c064dc0eb9f110662bb23239c7cdb6a7ea73e906e7561b6ed72abc592a8c9f6ed261b0f466a749ff071ff39a6d261c70d0c10ccab2e4dc62e7a75c921db461834c94f5ddc34fd4b6e919f42331b9ffaed0ea724b86dd430cc42332a9ed198f01fbf89a85e28d189b43f9329ff3c8fe397f4f2ec3de19f6432eb754ec98a453b27))
(pk 7 19 0x278fc7decb6f78ee0cb3243308b48795af0dfc326c399cb1667e97e66106ff5fcc1724be9af0cbec8f88d76a34d0cefd125703d59127b59954d7bdc88678f8adc33ab994aacae420d)))))))
(br 134
(br 152
(br 125
(pk 7 24 0x8e8f5993e679e0bcfe0de0c8a04de326fe6cc296c7fd70cc769a4b3aebf05ebc9e870afd72c404de1ff927ee44705938dcd7bfc279ffa7d23d69d73a96636474d808dd7e0bcb0b666f711ff5ef379d)
(br 160
(pk 7 25 0xbf8e4e7fe2f649bd56728f70cff0e66e66d4b605145b5331f42c5e0e067ea146d5c33b5e5357baa576bc6b8ae3ef5e228e23b5f6b89ef70bdfe6c48e47abb5e47d585ade23fb1ef07c7ad43d60cc2753a56caa35c2881cbf4547afe9fd34ae727685fe4f3a223ebc475d3dfae7ecccc7be93d6b9ee3f32c9b14ec9a796bdc675d127)
(br 167
(pk 7 30 0xf713fde3762ca4bc5ba2ad1cf450f9db55ba8cbac91755d7e18dffc814331d658bd35565257b30f79b070f36a66b65ac3b5e2dccc5ffe16d7f2a7baccec70fc8bd1c871dcc60fc0a2b4768b5e319d9f08d224abf94f307d7158587fa3e6ce40ff9ca91daf4f87accb551a1327c0877cfd)
(pk 9 30 0x2c478a2233011b87e1c4cee1af4a4925ead2574495ab4f97baf0da1c71c669a24cdb44db5aa54ffbfc5154ebab91d7ad1249797ac25e85a191a1fb3c443dcc9556e1303ae416c357f64bfcae9fda28647b31d00afe38d0c0481c6b81f3dac5bb63b5a8dcb6bf9568be88766f71fe9abfb5e614fb470ab523b688e7b82ed72ccb60f4fa7f61a3a876491daf5fd9e4e10e5495271123ae5d7659dce31d8f05e0f9b4523b2c47ab031d66161cbc9d018c2629e7332e6c5ef78acff1f949a3f556368be1c874dad67c6d27a3936ebc783a177bf44a556872e9d4af87a8d7efa47f223b2f5e2fee6e34d688ad3e876be29d747659969fd37721ca553c75d724f145a236cfeb74fa12ff2f3444c4f3a2f7ff245fca92a5e87c9ef51d4fa1deeae01edcc389dcc3d9e17a6cf756abff42e43cc32ab513bef93457fd712b7f661595d1ceceb85aa4f6270ce6da25fe591e6d0993d575f4d7bc56cf3fc2b8a8e23f93c9b966f711e26553dc9eb35c8b4ed67533a681caf117f978af3b8b63))))
(br 154
(pk 9 38 0x5b9f18c0a222d56bd4771ba9ebdec61980c571c76fa5bb5255f67ef0af18715d2bc621ed40c31c3bd8a6ccf37ab5c6fc90ccdfc3730b56f21bc96d6637babc4196e2e6bd64815ae3b9b0ef4443979d476d10de256642af5f5e25b1a2eaafa10653c0f03d3cac01956893844877d4d879f5bec84e63b715f0e4194aba50ecb3b7952b522cf80ca7acdd44466161d8062a6d923714f9cb69f01b47ae087edaadcda1f8ac02067e87631b2ed8ef0f1f40f30dbcafc772caffce0dabbc3f4f80ca8899d5ac631e14aa06af57e7dbeac9be1cb2bd5b03cc68a3b135ae1dc21a4909f68d5deb5caacb22f18116b55cc33b776c02193b676032706ef3d71dcb687228ee4e84964b77ee739f734a8c779d55f22dae4964878e2b80c193789d7ac290a9e279831bd3c19307aa22bdb2330bab1f5d42e4b)
(br 158
(pk 7 28 0x96870884e1f1e3bdc32b9c77a733911e8fc7664443bc7c4bab0d9f45d7f0cdaf2c5c3117515d9cab870b0109ad12747caec92c444176e7b15832673a00b26682d1f78832b99f02c273b365b89cec2ac9c1974a6c8616afa7c3f5c9b69c8fe59cc0f87b5)
(br 166
(br 127
(pk 9 28 0x14acd8b464ea4f158dd6de5f4199dd5f0fe12dd5db0cc091eb3d0329e01fa03bed99e5f6687806fcb50143c56b71dc36fa4f425d11eb320d5a630fe052efbcf7815f81e0ca121fc6ec59740abf76dc3d5214d7933bebb1b20debc0f2791fcb0af5e8e23ee471f67b719b6b7fa5b439f509f486d4131d4c63bd1f56b1aa63b6c1b4759e596b74c1b67f2f61a1fd6655538148fb70bcdaf606724b4319dcea760994ff927bd51dc05c74a9b4663af9eb536c26e3a7f3d8b54e3360c926d1dfbd6675dd88b46e7b0355ab8d74c266db1b5e873e0361db0d3e1d9780caaef4381a7556bd58c0392cb39b8de40fbd4063c1d8ce7d8b6aebc6bcee9c9e10bc66abd4b1b923cdc5a2f8f4fef51b8e2523b1799cf62df206a08560fb2027d93f98f997a6590286362ba1780e49668fa727857af420bd3492371899cdb643207bd5f4d52f664fb7ec863b2397497149f2284d925aafbce52bf2bcb52c879757712c7621a0249efa64a3c1ef233098971fe32c958f2b34d79cfb53b24db3d975c303efd3e8477d71ed1e2d9511c56b3af096cc867656a134a932b31db7127f30261ee68ca55af79ccec18ac322781e4b870b)
(pk 8 21 0x38675e28850b0645897acdf40c9d0e82d5e7d3727c198c80663e7d1c0c91de5d776c1f6453e278be8bba2476bd2abbacf1818b8e7ec91d1970df6abe68f5c8baf05a180fb29f8f8ec32bdade5c715be9658b0fcf386493357e5b1dabe3d4ce134ab09e63eb53ec2c18cd1d82d1c3bc71a9178ef62c36161f808ead55f4231ba89501d12cc7d742be19d1e18790b428098c3fd7853643f1d22c79663eb93a80f8a78560321eafa122382a35ccadbf15426429d82d480eafba8a6d453e39613c33650f0cccf633ab1a8c6f68bd1f4d5fc650f9f1e78cec6507c491d86c9eaf96c6ecb05ebc0fddb20c763317b6d90f18a7be327dc95f47c16a4e331a3e3bf466922c458fc0d23dd5140f93d34ca92edb86bf9c64bb587))
(br 151
(pk 8 26 0x66030430faaa245b6c7d5198afee35c55a70fde46da39bc5ae5c103c78ea3a83f0f22fbc1f83f971b998ad4e73cb0d9746f472291d5cff19d5bc9c8558fb703c422fed41e898f0d96a0dff2e97e8e9fc89f20e519678d7ff2ea1247575fc2c82cb0a2dc43d5d371dfb017ff1447ab379d42e37792c40f347623ffd721f9547603539bd56311bbf7af09a0f8f472d85cd799d686603ccd0fff883f2654d211d91cbc5bff8cc841e792fd1)
(br 121
(pk 8 32 0x1e70ce1c6c5fb71a08e4cd1f2bc5c5fdcc30361f5f8d70bf86a77d03d09c7478f76c8f90a791f15f877a4543308e89eab9a4123ae85e0ee1d3d344f4d3b4bb56bfa9d120e1dea72391229ea7ef99155f8c02c1ff78ce43947ddc8f7362d72032198d1f7ed545bf7866af11f8a0f8722c13d43b7a8f7bd9667ddb61d35cc6b1207a3a9c8f9cdcb9c85b16829e0597a9e44fa8279efdc720cd1b1cf3975b23d347a02a102dc75d23de747abff33282a72085b78e305ca42d7a0690cc7fe299acb178b40622ad198ebc9776fd1)
(pk 8 22 0x8ad7914e6bd8f96d7f1eab7424deaf1e47d7447b6beb8ef7b2c834683252b955ffa3a1c5d5881c47afe4f1b9843d995e909da29eacc2423a8a87068edccde9ae1978aa4dff2c66908af567355838eafdaf51bc8780bc78d74fe4cfd30d4ea34588bff16957d4446ba2535af21975d4e355a3e2908b0f1d65a37fd363cf3b398d75e47c653cf3b86576f19ffe8ca97c711ffe6744a8d9937b86e3ad89a6f39357977a954ce58aad992b9d847ffbf9f40f392a8e22d478e36bce6acde22bf8ea25fe8267870b03d6e16e3e8f6654bab33b5e6f3329c22a947dfe21c642dea1d962a3568bd963bc63136ae43f338b915d4667d6f163c72e40dfbd1)))))))
(br 139
(br 154
(br 151
(pk 7 26 0x7971d665bb74503ec82d1a3730c54f8ec5ea357d120f210988aecb62e467b4176c8b80eef01f64cc4aae9505fe41eb33c85fd1212d96f64b7ad16e139dec168d5db78df830c4f653af4d80fe26485f1b)
(pk 9 32 0x15604d28119ceee8999f2d796d660d92e5ac8466e13edfe964a45e7d14ab0771180a293d73b06f3925b63de773087e4f3a886a97c14abe5c2d0ba2a9b2f2936bcd789878a467653ee97333a8d122f72e8d216c4e9f0573fa598486dafab14de965cd96bd4993daf8d15765145e752255beac49f1836f1793c3cdc6f558dce2559571a079b9ecb12b27f945445da32a25468c5af1c444262b2151a4de55c55cf9fb0233790b5e7ce48d147768f0c6888df4062d3a9bdb616f29af8a36fc409b5edb0f08c88462fcd8e8734a2d3095ecb2c4bae18cd658b028ac7d794f5b84d2a56e482677224b4dd596be297a4b35fdb5217f445952cb648b426f151bcb5e5b59924560e68853a2258e998dcb9ed0962cec56f396de495835cebbb784607af8e992234aa3ebd0be8a1e68becce129d4e52aa327a246f5448aae7bdcb9dab1d8536ed75e86bc7c49045c12676599468e21331a543c639f27ef475390f3b5aaccaf51f22c46d12da960779c9258e482bcb6ca24b163546994993dadca8a917bcd3c5546f0c527dba797fa251396f161696c9e74cf95d12a35e84cfbc199c73fa564ad7c2fb96ac2c6bd1f0be5b12c95921613bb))
(br 160
(br 151
(pk 8 26 0xba17577555b82ffc8a773fcbd65f7965ef232f69c6dadc7e0dffcacb71b3251ebd9b6e1f8acc2cb6a8bd2a1b1dfc9fe2318c98bdffd78e66311ffa4d4e8f87c115eb2d26235b82ffdb8a9d0606ffcb723d10c47aa09f64afd89ced64ff80cdb0fc5e84888176f77454708de5149b641f11ffe22089f6ea8491e282c7d8283f15bca4da24703e756ebf6f7cd23cee0b8da9c51269643cec4553b5ecf0fd340e2375412c9eb154e82cf52f91ce475b7bb10565143f0bf308ba8ed4e05f103d64468f5d816a458a3c14a74903cac2b3736ca73118edc665dffcb7d16f)
(br 112
(pk 4 9 0x7e57473a94f64b3f41be185c66ff)
(br 106
(pk 8 26 0x16e1dff00b9b6e5b8585f23e57def12540912e1aa7afd9263f01efdfbdbd67fc6e37bde3772e8488b3f2c9a379da71bcbeee316e8563159658dc7518e41a541e0f9c73fc2d096ea9cb63bad747cdacf1446f8a52bd0fe3c846e3a3b6e8bc62f386db8a69fffb3b4bde38c3cb8880d4e5bfa1cd3447e89e3dcb914930bb717b2d771ba3e2505d900747dfb11fb1e7712627e60fe55cba3e7d8dc44943c2f596f3edce6d2318336c2caf6ea9dcb9bdc31165817c70d700ead1c87a952dc74d72e2b21270bc6d85016547edb8562703339f4db56f9c8f5b22ab5eab74a2125e6e344bdb6acabb9)
(pk 9 29 0xe1a90af394153ad73b44e03d59867510e32f3fd339cdbd1f518bc13a937aaeca4c9a3333a3236cb14ab8a75e37f8afe55ad872559bc2fbb65e6ade8df9943e935ae17065c931bdce2b678143f27ff81d9684928664a5b7fb24c2cb29c145ade46ee8dedb1aa666db995eac7fc9918ab3a986c8c266236595623cc895bc6d372f0e5f4e68b645e541b538a6cbc89faf1ca6a4e3e22d5b3d267ff346ae42b4f319845a2332dba23169b66dbd0b88a6c7ab48ca124a5219ac91ecf8a67a127db321fa3e312cf46dee8ecdad34945ad52f65d58598b566d2510d1ca3e072bc3f0514a322e36ebd4e4e09f64578f6bd262b47d9e7dd384e2c93b1638a8c46531e73ff2e84f39071cce63486fc9cb066de630f5832aba59ea3950ee630cf74aa825a4aab91e22d9315fe6eca8724faa6a8b5f67d8fd58e75639d5a5473937a11b6c238a632bcfb1ca8cfbff568d39e5a247516a242f9f6b62b9de2eddc51c7839fe7722c7c828f4a8e51fbd05f4f465e527ea7bd8486161e0ae54de58beac8df4e3713b86b7689d))))
(br 164
(br 151
(pk 8 30 0x1b78b9ff95c8e078f70d92dd23e091a3f0ce0779c9326cf2c4662f0b898ae5da28ce3d2656253702f322ee281017268a1795176af90637018f524506d146e0bff0994906cc8eef15b1fe7ff31b424a42eba1b6efe48a17916ec5ec88f5707c55590507eb32d98904ecf2376f3991d5ab2a324eee2f293799e3f0175405024a07d66f21e098ff2b8bbdeda452f4c6fda545d99613f61e5786213e6d500b5724e60fb065dac91014acb30339ddc316f0147e397312537a2816082667c266c8c03378031bffd1)
(br 161
(pk 8 24 0x95925b218f1d762ff4a8e7a2954a36ca545e276925f7fdcba3906c747d99593ec4a2a2463a5760d9edd593edd8b0a8fa54f7365d91cc286264134a1e47826e736e5d9943e5d6ea088a83ccc1cd8ef2a3d955ba8d410c71e234af3689fea5cba3847638651b5990dca09fdbb256dd1f93332933b1cdec82c29b57a9c8d0f715a226b764c64f2076896c9be192a9407bb4101e3e0bd9538261e9e03def52f81a9ec7787a1368abe2b1f7d57acf073a343bc3e3f991f6392a7620c781da2dd278ed4ed5579f562b747d8b02b97ab)
(pk 9 25 0x1663699bd5fb2797f73256652a2b06d6ca46efa236a9f797fc031d79292ef955cff7d07e23e50193f44234aa8caeff6f04ed71feda7339a7a6c0af78f7c9b6ca88ca55d9945038466c49cafec33b9d1eb5d1f0215c8c2e057abfc9bfaf226118bcdc9324ffce225499362656212262f0dc88adbc072ba4e9c6dad17793189d0f0b5c8cda5b56a4c6e2b0f70c6ff2a71d5d9dadc5dce9c3fa5759874c43a1e1dc91944626463a4c1ebbb68943bc31bff3331f2df9711e7fe64df264a8f99eaea6543a6e04e3cdf76ad254bcccee8837292a23fff95eab759747c0d5925767c99b45e7ff1c4a8f1b30cff375691e77443eb25e2f544ca97aeec919134ab5509598e8448d16c2af5fb036fbccbb13f519fccacc12a47bc8cafba32a180eb64514dd8e99cda8cf29cb4b04dca3f33c3f031198b921d197296f9b4722862e60681f3297ae7028b68af7955fb73519b4ddc72ca3895cba28f5dab4b1ab)))
(br 192
(pk 5 17 0x4fbefda3742b222d56582f14b6768b4f636f92efab6bc754ebb)
(br 204
(pk 7 30 0x8f196291c5664823d90f038cc04974b324b62f3b8650d15b563c3d3a93357cc0faf965ec73c9666288fc12576101e859b2af1a8af86c2f1eaf219623b2cc967cce2fbf35dd8b1d90c7764c9858574e6e8f6163136aacc31f01657af1d)
(pk 9 32 0x65028995e821fb0a3772e2336cf7285c9a256bc4c5a299323a9c2c7711ddae63cba238dc4764a77349c7c6d82c3cda058451d1b88c7b97796166c7b456bc8e578ef0b23f3c7653f28d7f30fce4ed1dce71f23e47765d39b3c3c22734753d9023c7a6888deec7631457b53a3e21ab20f1ddcaccc103dcadbba792084f987e31599f0cc1e474991ee60f5dcfb21b32168a6d2707e4d238dd761f8ea4cda024868bcd1f07f4eaf88e48db0bbdaf61acfb95f1e47bd91414864e3b9173237dd1b792c29b40785b649ce42b3b2c457ce79272d570d8560cf61358e555994be1e230f4b67526a492f31de36c6df356ac71c9ddaf70ce75f1c5e7339d38b60cdd2b614cf7b8f1955e6482d39e6672c566557d84ed7a6ac760d99729ed8b15932763ed1414cf3ebd84d4b2c40a8a7d955baccc15385864a296b86af8cc26fd90c06221f9cb323bc64f3098ad5f615ca056bcaf3d8dd72221fc79b436ae2cfedd9731fab))))))
(br 145
(br 152
(br 188
(pk 9 25 0x19817a2a35fc46f381f1c9486c17a4a28778bccc2f273446cd12947cd2d4dc33579a2498cfd2d5747ef443dc2e549b6a7aabc339da324e743313acc470e0fe03e1ab36ea7f27a54013afaf7479434871eb267c9f38c6d3b279304de880f1f66ad43dfaf4f681f1c8bfae4f84903fec531e98ead52c2f84c5277e891f7a5687b1409c7ea92aba9a8e1cbae1edd929ba944617dea6146386d26226d9b44bd7d11d20cd13b13c338bf1e234715f457a88a549e17f440e258d2c19b57eba3ae8f17c044e61169b85b768c867378b052364a76a685f028a6fc628e02394642faf1999b1993cb3234642f9ed726d03421a42bdeb90fdbab7733696fd74d851037d57a7ac795f020175e7f01c5e2b1d059065e9daece4afcf82f936499c6a436bb17d668e0bea1a2d1369e8d739f5e87276e90628f190e5a2bd6d1da368be6623b9a7ca472bdeb817d1c3f88693dbaad5ee1a257749eb97336a7f5edfcd7a7c0c51a22f8cd0e3a9f1787e235d82fee9da8c93c4c76e48bbb36bd3ef757)
(br 195
(pk 9 27 0x17eab95689fbff23a35ccc9ad3744dc64d858ab9f2d744e30b56aecd159a3a4c6111e7fae469360246caf5cc185b8d86ffc511ed72cc9bca2d51ca7c8c9d49a1d7659ad8679259ff914091dc9c0ff4526872e96b3e335d91daa7fdead75de69a216baee3099f67b19ff62b559d4628d05f47951349c9937ab5c1c8c83f4701225585bc62264f5c2fb688e39cdbd5193747eb91de548b7a689c9af9f21f8cc18e42c2b45298d5b9b40e5728cd7d157b37924fb5ef71b41605c5133a830ffacc5e05f6595464eb14af22e487e30ee9ea44bb7ba7c2664db82fe8992dbd72cc611db17fcb3dd3fd5f7a812d16bd3e7b8e8102ed7573741b8f72b5b01c8e7c0252768bc3f61b6a2df3d5ddfb16c5f2cebe4fabe6b8767f0edfc5b1f7677e1d934d1677e464eab84e9f4d9f6161996a749f2752dfb61a930e85bae9a3be88b53b7a16c9ed7611ae3b8514fe551116aeec35f69a2267b54b257f69f4d76d6e6d56ad722de96c4e8ebb3b)
(pk 8 31 0x2397e870dfa81a9b6c1a97d3e7d9843f3680c04611d52d29253e375eb71129c92abf9dacebf0be4f9dbb659a7c1c23fe07dea011aea422170ec180c3b7b593e5645479b1368e701b29d5ef1c6e43a4a053a8c5465d9dae48c0da3c640bab0da8d87016bd264998a7c8e43874e6c3f1891c4617cbb527b80d577e5e809ee1bca8da0ac184c95f526c5f22ebc6d2315ef6d1239364d8b01a5eb8e3f5010fed7)))
(br 154
(br 151
(pk 7 22 0x2cb1b68c64463b73b0bb373b2d9b5855f85c9463147697f0ec62366522f594fb98ac8918e34fb6e87ec1db8944c21c3ebc33aeef7b2c3637738709cdab82fa2a118c0cc2acabe635e8e4264dcaad53e3b9671792592ca10be9536adc865fc386c2fbb108df5e14a1c2d585fab85f8a2f1dcb6e6b2952ac9c8b3692592daed36c2a1c957e46115b80d6abfd1)
(pk 9 35 0xfba2223100987e4a9f024faf802ddc28ac9252bf0be55648b426378a2be3f36633dc393e37278ac36bf25ab2ad1f03f6e2de2cd783719d4b8756faa3598ee4e61008fd124dd92fdd42f8b5cd08e30e5249e93299f43be9289508ee25bd5f81d642f87b9f65b32bf63558748bb6c59184a4317cd8d785f9b43760c6b30feac19564655838559d9941c943661214f254262f9166c436157703ac8b488e3631c57a7db326111168b298ecc95d0d588c452d8f8a66efce30a415f1c7ced3c74cea07cfb4990c3d309364fe647d548f898772ac593fa4914b5464a1d91559655c2fe8827a136b593b556559688cf8eec5e489242cc90c442609c7c2fb26ec2c2d088dd1f026506e9364268a3300a5425f696b8e652c94ababea5f092867f5e89725832c8fc6287149788aa56cb1efc169963e4a1fb8e00365968f84d14cb7eafb869f2d431231b24638a44338bc62dd1dd83b25b7edc6526527eb5150eacb243031492afcb6ed38c5f2fc7b226af8c55916717fc685ef1c54be7da1dc330a7852e38f90c8737119b10e9f7fb5))
(br 164
(br 151
(pk 9 32 0x2c82dfb5ea6d5a8a47158ff36dfb0a4523655cc958207872fd49839b2fc16cb2bd83b530b649360e9cb25e4517a524d1d5c3fd0d5a2f252dc50955c8d832a87e8207591dd0a45ab0369336a1ebc23d10665fa08ee2906acb3964717ad4b5d12adb4161b9ff05c65454e2f03b44dacb18c9a1a480c2350e2aacf63b8ef10e329b2ab061f8aec1d3acb980eed1e44b25ba8223003572adc5ef5e87a5deae521ddd916d4955d15fd6cc264488d5a1b0b8c4a576dd2e8cd2843c58f6e97427cc57472ff4483658c558abcefd0628ef329b17b2c17372d91c8f931588a87d66570bc14291eda36dd929cd049536a45dc5d79563f6e9cf24bd0247ac7899ff850cd8c8a2ed942e5d5a8b8ff95baf73d60dcc564a520418e3eac0466b549afc9744abb20b91a1)
(br 121
(pk 8 23 0x4381bc3b459602254f3ec86294391c94fb27abc3727cdf6e3e1fea55e871484c750f1fff2c78c948b36439c48374cba606b5c1969ea4b1e347ab474856339a2bed5c71c3f0c870119b32431c437429f6674918d0e0f8634fc59cc95840bd7e8d572498c775380d0c7e0094784cd1458090d7701a3e0fe9fc682098fc6e844aa3e1329bf2dbb62939a7bb764e5d1cb3a2370dc4fb2423b3b5994bc8f1f95f2ca4c39a221b3c31c616b343e58ac72bcfb1894b16433b43f17a1ffc57d0a5ab)
(br 106
(pk 9 30 0x16fc63ad538c7abd3ec954ec58f6268cacc7d04166d1178cd7b8dd89557a3a2f3ec1671e5c7c95635914f2e7193285aa5e9dad4b98c7bae38bfd4f56518d9c63dc5192a8c7fb70ce6e38a7d9eb8504f2cc29d9b1c71f6a8531f9b70d16034f3087e1b79b0660d042715af71a19371e529e6370d4068d5b9ecda8f028a55efd9846217bcc6c840a24df9ecb7525ea7f18aefb23e8f3a5fa4c36dd4c721186acb70e31c6335f36b701a35fb3ecc2311d3283e4db0a3f1b8568f15dec5742e18842dfb03ec5843c6c21fa511fe34987e42035b93cdb4e71d901603279b5ba1fdea9d6e31598c9ba6d0fc276bdd8107834db7195214db47b2f988fc6f19848d8c9543f107073223d37ccfb308c2a131a55c372e9b219cf740621b7368e9b2ccb4f10bef8c423f3ed923e0552d6ecca12f397565fe3a313087eafa524cec1fe2c8c05f30fd4e79c45130ef96360752cdaced2eefcbaff2edff8d4d79d836f5cc9afe1f1996862498ec919371f78bab)
(pk 8 20 0x2bd7b6962ad1d27a8c945e370e894bc565f91ab831b6ae72902bf518beec4f3687e032ab5e0113ff10a952bf98e34640a100d38aa0ebeb5e55e64226c94abf60a3858f047f4e6fbfed79150e8b8cc607efd85099f60ee59c52be1cb6764dd915f24d7bfd7f1e4dd38fffba2347fdaf5942319464221d7bfc954e26c92eacdd87be3057e34281f1c6fd4e55498ee7d90d198f88ff1a25fe8f30a543d51b990929190e237fac91e86085adc21afa551f25ab))))
(pk 8 36 0x38c7dbb15b8e82395944a15eb4474c28a9f0f7c6033aab5c32b9843f55a08ea97d0b161716c781c66f78868092eac8f6764611d3fc67723ee445dd4308f5da17d0b8eaf56633658ed14ed4488da237594f8ee85e623d768ebd117336a0db88f42b71dc458b20aba9d7641ab73c923d043dcd64d9b5043b2118f7b11bdeb955adddb735ab5f0e3d8162308d6af687375da293bd1ce11cfa9f8cad8908e2954f54329db4c9fb4c9a5f2ed6b721488de75981f33a3a4c668a89658dcaac94fa1f996ae7056f1f021ab42b32b959271681d8fcfa4d77b2cc22d568cddb873b416d57bb5a822709ae4b11d9d4c21f88da9bb851af43767191b981))))
(br 152
(br 151
(pk 8 28 0xc7e5a2616ab0a220765b258d4f69bddb0985f16c4514c67910c8e625b8da69bca85f8b036226f952392c32e17309b4c6055e83f470df440ead293aab8d8814b62f1c8cffd660996e3c47ff85f1ef1725b2486dd18c9cb74fdcce5225b2456dd139065b2e91e6e6612fcb0a471d9beec2b8dda2860347973815bcc6041f89c666d5ba3dba1187c832dabec2a7cdfaf12a9f4798b4465ff6bc4b931bc3b2b84c439504dbfc81d969b115e8475e6bd56bd5692c315fcdee3a695d37fe5b85e3cc28bf4456c54738c57b768a6c470547a7cac8a9f09bfd969b47b19fe2b98d1566c965a6d1e4c58e1fdba97da2f7b5e5b6d0f057db6ed2a332dff9768e6715fc9fe479f11c4c394fee826474f87f967fc99776609a93791a4191f1)
(pk 9 31 0x1f466157e4f3a24b2dbfc2bd7c50b4ea4d96035b86e0efd01b2ffce19c6ae3aaf8bcad636587ba212c95573b06e4b0fc3d2d8bd77e41d2bcaea9c336bcf892bba3cc56e80d4b039b527af47013e9b655eab75263ab78f1e654d7f8cf85b8f49aec758b794fab404da8af1c90e41739fe77e86fc48ef601c962c853efbcf7b388e0ddd3572be7fdd99c5e473c7e9c41cfd0385f57c6645d13b6d748fac5c50f33cac0595299b14be2bd115e5596390119aac4c559a24749ba42e2f2d9d57f1d958aff1101a18add78569a1fa54ca2bfa370da4d6fe2a36be7cfbd25228d8d3ed54a90692131c31dcaa388e9f0bcdfc8dd35f17e96c853c56fe4f1cc87ebb49c69e27ee287e4f018b4f1953c7cbed6aa6c26ce3de74dc7eaedaf09999151a035ba19ffdb3ff1659700b68b59e528d219f66236be8272a474d9f61e7f88faf2583b3b14315cf96d8b2124b59b5e24ea91d76e1d59386d91add4f4781f92468cc14c206a07cfb2d372a0e72156ee96f))
(br 96
(pk 0 0 0x0)
(br 160
(br 151
(pk 8 22 0x4462078cdbd7703e658fe3436cf0068f1b07acd58056f1380d05af5ea3cc2ea866d13b987c8373179595891a425bc8e5e3fd151ec5ace7dd95a5589d075ebd64b451edb2fec61f1e476ec503877392ad6cc2cf229103fd50435f159e8d15815131ea4b2ab2733aecdb0b3c9180fff9303c625da69764462ca551d56de476dc4b29a89115d96dfe462e53a3db8aee1f81d7a220bd9f1)
(pk 9 41 0x9e7bc17b6b16fdd947ced018890d965b04e6693144936ff8c5c53702d5c36a3ab0b4ff6d47c852bc8661659f607d46573bc226d089846ef790cfb79c76a34d8a710167d33ff44829564340178e2bcea344afe820330af4ac36fd174695695d11ef6d9323d96840b559b444069e333d36d961ed6a7af790c5afdd585d1a275202ebc8a743c22d12313d1a3ad10b8fc099e316a28bd97568e710d7ec066121bde8d0fd7a038ce5471e3d1a61218b43f7ef443daf5913f8668918d11dc0f566fe4ce0956d46d2f886917dffeab6594be747749bc949883682d3c2b74aadef3ec8d0b279c6da1b8aa302d5cd1f24205a6e59feab5244ee89e032bc4e8f90c1726793a7fa6838e3fbaf0fa718d126594e577501a8cb3340a4dd7b8ef39f6fe47d6909e62453a8eadcbbce6165a37fc0b5b3c9f5b6ab27b2c3ac6bcd39b8164401c5427443c0b2da3dfb4a815497f5396cc5e2079d6f2cdd81c807c6360fab1d0c5b4ff9520c03232ac777f939149e71c9e68278aa400ce6ad995e95ced4d29614da07cce494688c7462b24193eec5ce6d03e056bc367d95e2b2c5ebbbf862f2de5fc2c395b47))
(pk 8 28 0x16cdeb66559ab3da9c958f5fde73395c37e195636f1061c6d586cacdb1d13c5c8f68e488e76024781e9e6f5204f0f956efd62c76f2e18e88ea54e573101647c1abb7086dd563a5b308edc378b75b43ec2cdaf24fbb0bf98eec74bb8f788c21eda5203159be6c42ff2ef6bcaeb2d16f4798c8349aec3622d5b6837e27ec0a0478e1564f16d49f9c6162a34577f01ebfc6a3d490978976b6034a87e8d37bcb6c0f04cc71e1614b7629b4625b15a5505af3de3f5ce1303bc90aee2fd7)))))))))
(br 174
(br 146
(br 157
(br 180
(br 183
(pk 9 30 0x559f53b984d155aa3178cc2a52bbad4e55d33294c8213fd891ad53c4f1440d4c625d5423e7a03e26a33a5a85e0b4fa3594655319a916ae7aa4d3a2a11cef8c7391ce134dd111c467111c661e11c8e4c4f23dfaacdd6f862ff0ce253406ad20dfa8da274dda70a9fe5ee636d4833128cd11eea082adb2ef4d4f9d7f913966f85d9056ac51a9039c8cff1440b1337799bb4e4f470d53a3894acaff940bcb2ca781a95f6bd65958e2b6d4e99ce528a47397a4d7e38a61a41f0e1be75158b1c7744746ec5991dc0d53d44ab586a2851539b11c535bee609cfaee57470eaa80605a3ff9ff266a84c42aab76ac470eee855fe9e01f0f538e42a9a07ef885ff8714b2362caead5dc6611c38477e1517c11b0cd3e10e8d0407fe5de289168a7629e2b987ba2ee0d6b4bbe891a47115d9d15774fa8e69feb2bb93c5e11c3f126fe58ceb56fa1f44b2d3f565f94a3a1)
(br 167
(pk 9 27 0x1d4f9d323f257198460d179289779ae01aa192ecb3b8571ce2a813a4b54336c7782169467534867388672af59725d32fd89acbfc1dd3e1183b2d1ce8976c38ab89a3999734287706238e916d10774facb285605a2a588b2ffa0e9dcbbd06cbf635d47349f4d44b9b2d46df23006c96596fc3ab3cf435c064cba613b7c62525defcdf8c7b2a32ca388ec31544c3a9ba213c12fd5cfa3b3e239186283f2239c9c9937df6080565558bff01c271d6579013df35bf6af660cb2aa0afdd2702688bc0d3ba288b7d44919a3775187b55ff3ea38832359f4200b54074dbdeb1eef06394349a0d4773c91898aa977ed140c38874fa0caee8941ec43aa6493ee14a526298eae9bcfbe4f899e417839d4a21d8b6d54c4c6a31bf3de27b57b154b53c6eb6de5e704e1d7e05e5be85465313ca647d53c196a11f2effed6659f562655dc66f78c7fb8ae7b4310df505ffdb027aa063fb858ccaefda8c040bdd8a5a8f6c33ce86028a9f4396a06cb2f2d4725b562a8db2f12ec1bfc9442891dfb74bd9e4e53601d5e06016589841aa89ccab1c72a301155b6033b85e2bc0d5543bdddfefdb77546db7597ccdd10f6aaa1df7b9969f41e87154ec9828c5a7)
(br 171
(pk 8 22 0x9dcdd65faa87bbf36c4fbdbfc861617a140be92cbf32fe9d5e05e88231308dec862f3a17855e9099d15af41e32fbce86d7e23617c8ce8303f73a53c945fe0233e8d683a4f44fc18737701a389e1589afcaa02eb79523c90aab4e2af34b9357eff3309c239ca9c06022623f2b0a02bef6205ddcbba4e711facc360b98ce4b8d6f515a79aa854589eb314e3afdc6727af24722c4eeb15609cc4ca45e29c04ea6bca5c667fddc9e2a4d5fbb11383d0f80dcdd655017f90bc84e741315214ffa70562d18362f6578551c5e5501a651ec4fa4e9bf08ef7d636d4a1ce92ad397e23557f393)
(br 139
(pk 8 22 0x3ea8f98cd6394dba1b72636f2dec6b1baf7d6fd82b31f3a72ffde6a83dd6f253cf218f6ff658c54e9a741567ef80d689d656026567962ff36c66fb567d1d67bcba48e057bdbeab61a4f46b7628a30689955ba8d432f54c9a41ce29f48e96225de73c53a20da39da2dd9313c4a2279623d58396aa351ccaddeb0a4268693c188609c9bc9941ebd55b6f75d2824288e0d362cb10d5ee7a8e76fa2465de4d869762fb59948d6c70b3e8540c6ea18973385aac0bc1b2dcd9e23d182674dfa72d)
(br 179
(pk 9 25 0x28dcd6aec5be1de7327c2c72b5132d4cd657aa4529e8a25c0a73df3c8a855bdad22c0779892cddc8956a784965235e922a38274734dd4b91c4d7a665f9157b10ee893c5aaf52fccb5cf0ef49bb6b90e06748638551adf670cf966227c3df4f2360c76591a394760c4703d5ed40daba112e42665ac3d5956bd0e55423235dd51a1c8acbb518daaaf34799564e2355e8a97b8309707d3d0a0c53e15cb0057751a972854bc8b00a5c9a4751b7d9ecb60c9a4b8a9da729cce60f9887a47bd55cc06895f7239f6ad2e5dd165390af51c92ee64e53d193ffc11f2a9d43524bca8dd2cb6794842a9b514e0d1a7dab788c4360defbd8f2a4ca1440f07c55df214396ed58724bbd5ef748353d887553cba44c8eff4531da99eb51d11ac5597f8a88546f6212fba762aacf46aacb5e937ffd5a4d4745bd43)
(pk 8 21 0xbc87df174d0a5782b8325c78f1e4c04cce599fea761a59649df75aac8bde21b75bd80e18ff927ea3bc93234f809267724e2ad41aaa7d65938af5fc105114c2f52413b64e7f97e0aaae9ab2ac559f7156d72c51b2ffbf5af474168a8673235051abad4e15058e883329b62746c984e973afde8b0ab4e4cb0623524d5628f7ea823975934f6cb7aa2b544693b5c4da711a5c6b7ec17ba53a5d967711aef6ebde0210d37993498c04977b264933924fac31c9c17ec751a0b1315e8a2f0361a4f))))))
(br 172
(br 145
(pk 9 24 0x17f365ce5a0aac833f27e869110c4ce58bd0d44b86a9adf7d5d3b15ff48ed2ea7edf4d74da9d3e265f19d7458cd6fb1a9261d768f824449fc988fd57211c47d422a69f84d09826d4cbec1274bbbfc74ca1355c3844f6dd05df9fe1d7fa5d9c870ef04c117fea931d0c88f34495fe58933a30db911169514724ef405125d97aacc45eb5704bf7364499c2326ab5bb3ceb7fcfcf54256c3b74f52d19f27ef08ad4a6876eaac132d4b97e65d6cde352ed6e1d2349ad53f75ac55c5706cdf5f8c72f931cad1c89b54d06ced2f097eb93085ff872b4ce5f71b23ad5d8a4c63f4fa9acb264ed7fbceb56f8c4832bb7408ca7bad45e0c765aad7e8719597ffd2568ae2b0897bfd1dd223d58088d34360d0710a5ca9a6cb1410ad5d963ec533f87748881dc89d098ce0e1dcc487d04b04a7e4614a4cb16fc3ee9ff19462ff1519eacff41882c2dcbac139b762cf0864f2c9a45562d479f106f415b94fc3f82a57ee9722d473ec24ee8d647225ab7d1a8f60b16a7e84cb32ee5361fc8d4fb26910bd0cf8ce0158a1c022d4d8aaec8eb5e919c194fd367db741522338ad1c9feb4bd9)
(br 117
(pk 8 25 0x4fbe8995712bb5dc619a56de98168d57af534d641b2211bf5b99f72348adf74b104d1bef0237e944de589486d3e22d9535e5f40f4fafeac4a223766f8b157b4d74ad41ff05e5db77bd65fe1565f09bf6f2b93792ee936c5a233f67846ade10b3f9b3ded35e9afccbe924f3c799b7d9ef17db9d2cf4c86b9bdef5e9ee8aece356ddbacf5ffa846a271b85112f50b7c85ade5e1bc4528a2aacae13cb0297423be1d378580ff4b2b10bffcab826e9177a6097dd60d7a61fdd282057d7fb7c794bbecb7de5967b506f978555ed515f641c0f5703cd644919f67c9ff49d37710a8941857cfb38e874ae7bec99efc67bb05e16b5f2f7)
(br 166
(pk 8 26 0x18bcbc4671f7edf7838c41af14d63ee3b01a8b2119ded0efa962563e95a99d2f73c83e12f80eba7d4a2559089be7ebf635ba4f2264d428c46774c99f462059f93f5311ce560550f95cd94c7724e7eab378b51e7c799faad3485f56ebf29aec08d52f15a6ee9e458ffda874652b078bcb10fe7d98c358a8dea56ecf1699ebb9f8a67b1d5b83e1594d9c6f53d7b8f665b7da8f6f79e7ad6f7e1d2edc75ceb76e8e98afc47533dc3ace9f214282a3396f8d9)
(pk 9 24 0x614d515f856f7aa7e49db96e191eaf76a2d3a493cb0eba46b290790fa3cdadd9e2d4fc2bab12e0f0de5f237c874d5984a57dfb15e831cec4cbb9d52089b3cd50c8b9135588a511bf0a17cfcbee134fdd26f1121338761f9b6d81e749d7d7b88eb93798c981f0648311d9ca6df3b484a41e36fc88886acf25e219aae3c51c84742f0166c4742565d16889ee2a29225bdbe0f118bc9b670642acf168db9f908880f36c97a3cee94bcd378f6f7499d2442bcf1be0b0a2c9149bc949ac9afab27d539f8973dcf21756aa33912133a9f88886ac3bb04979482f4b81737f41dec53726ff13f41ec5f5570f90faad1c07c84540b4da08632687c0bab24e7e29dbbad9ecb21f6fc2861652905bc41e2f214fc192d733cd44d90f622eb2141e464218f956be8a73f3ed5855eeaf9f))))
(br 188
(br 117
(br 108
(pk 8 24 0xbb6fa259e671ac0d5fb3085e0beef34c25302a5c99658cf727314f4bd7e3d339c046b8a8bbbf00d47abdd52ef7b93e837bd96116107fdd5791a11419840acbc196a6507a7c8854972eaf669eee64dc19066f8397a6b97204b4b5824d37d7eb7010eccd17994d72d31a644a5cdf1d3b59fc8029705120ddeaf138d6399b134ca7bb3916222f53d60c533b5a8ceb960d4f5ef1ae617b4556982a22551d8bd6a9a07079a777136cedd658ecd30502afb118917b34f73efc8ce7b88cfb1d1dbfc9233448bfea147327d57062d1cdba65c0a6eb2cd14fd3cb07ef3981199d5b926b39cc3fcd9e5cf3e9c5359732b3cc2e925cdb1f60a9b197c85f6a2d516467e3762576225d5ca697e2234cbced1990d34541549457fa7c740a5974f9a6524241aa2889b60b67f1)
(br 52
(pk 8 25 0xdd0b79fd7d4a2e96140f7ba7e84a96198ed35120dd6ba4bd4f5621f895cc9906f38fb569fa90f3cfeac330f5388da883150280ecf30bcec6acb424b9b50594f9017359c6703a7eba4d93fef2c41ea5ae5124f8aa4ca5913eb4c1f70cf504e9f4e917a69a6651c89c0a153399ddc9a0799489185e19fd65904e956164d8953874e4c4d1e99436e647fce60d965c279a2a3b27fdb3352cfa74f71ed4fb9f44c5ea7bb)
(pk 9 35 0x1cc09562939fd0db7cbc3d74b2ca630b56890f1d110aa0976685f7ee6730c1d0203f426a729a09242a0565b7dfb3ed595cf282766b2f88a4c6987a267c15f31c26670a888eb34a09ed2ecddd05f5a8933a4dcf4c32ebb400aac4b753ee3bc8933934d52f577d71fbc501de7b63288bea6383d2676918dd4fbc94979ee61b349621565f111de3b975273f13f0787c0776eee0a8ea087a9334cce849861b43ebb994a6fc9a73d106f6b9ce87c351791562dbec7dd7ee4dcbeedaee1b4989e8bc77dd86552f384c7799c4e61b7d563a734934c0e22a595de293005ef2eeba7bdd806ceb90981cd31ef56df5a8a96a5e55a4c2a5732986698ef1d9ae0cbbbae4a4f70fe022a13bb30827bb54515db4d02df81b890a8ef454d42458a0d26b902b7ca489021e24e248c4fcecceab7d4d9f330550aa1cd4da1f4f887852e906e64d6985fbe4d156d55639579f49b6a5d0addc17da87dc5dbf07f9f8832ee1a65d396a2aefa247120cba87ced5dcc3cbe5fdd843552293ff)))
(br 145
(br 108
(pk 8 22 0x3df9911063bdb30c86447a17e783de926ac5045df7cf687f1de3a53671777d42a2c2f5dbef3d1da6fdf9199e04492352b4fc7d84e857bd85035011599edb60d362a67380addc8302a68f7b51eafc4181009d0bd359c2b234b9f44b8f407c47b8d8ddb7c748937c5415272259ced1e805df3b49752c0453f477b60ae0c290776c9ace0d1db1e9187652bbb7c0d76d6a0f624cefa3adde7aaf04f4e7b37ce6f702d15e9f6290ef159f8d59a4d2746a0aa253ee06b9e88cd7)
(pk 9 26 0xb7ad334a5d8312f35e2115332cfab54b4d410e46533a5d1cba4fa6a0998466229d197282ae5881e915b833261123a49d00d1b60c723b8652b9f62c62532b9da9aa4471ee23d2d35cd46463bd090e549daf1578363a9aed8e23b19a8cce572f11c5e9a3bdf0061da6a4e7ced362894711c1c5735dcf4ba3315054bb8ec0ed11d4705665470ab38e6ae6ba24ba4d331c5be58da9be9f2f42cf71d14cbc58e89ab1526329cceda9bdec28cab12e8ecd1de338f49f4d474493f5aa248ea4f72264d2e0eea4e49a896f99c8fe8663b69aae8e8abbcba1b11c8c574d3a1578b46fcd145219f60dc488e2a76c1c162fc1b6a5fa7e682a2f2d05c66b745e7b9623925135cbf231893e5716ef8ceac15109e9215db2b9eca534cce67b961a84c7789d5652c581a362b4557430d9475be27fa552b43a5776caac2948d897e66595c865532ee7a30fe8331b5d53ee82a5d4d0368c3a3d2eefb51c1da3d5cabc98c32fbb2694d77bb6891d518e4f6a727e31571ee282b9629073de8b6a0662b761e9ecaa823a06976fc53a227f99ec62fb51a3acb25de2cf930a67c563ace5fd581))
(br 166
(br 54
(pk 8 25 0x239e45e1b470283de67ccecb14d1a2dba551177eecbe237d2e9f4467b47536cb3b13ff4ccfba2bf1833bc775f955f4ce29f1b2558c4754e2f68afcbfbb9578326fc428977fa78d92092746bf55aa977fc07f3dc54e73ff9988d8fb932199d65f52c5e12f93eea70f68a7062b642f611e23b4bf2068c1d2d1c33933fe8c2776518cce1aaaffd0faee7b433230ca67760ebda03aa2533619ae847a23468c3652763294d914be947fea5accfdc3b5db454652a7db)
(pk 9 26 0x151fe8e8d8d27f809ed6fdf937441e5aac4ff3afa739326ae9beab51a6a34ba55a383458be999354c51ac556cb29a4c8ccb37799fe5a358e82dd234d4c7bdca7e23854acdf2378d92acab00b9ace9723bfdcca7ea8c4bacbc43623f209cd8ce33abd4ee92984d9e820c8cf7232919d26c133ad11533c9bf7aaf7cab1a764a49a8e23cb3fc3bfa660abcbdc9b15b72db1ddcd9e8d939f5d8af0afcb47198677ebb14d905e61065bebb05d9469a7a0dafe7e2c44c198aaa2468557e731794dd88d4cbf163e4bb47592a2ce3c856fdbe2f292ee130294db62b739b0662f4fb9dde4b977b6c628d9304c15c1f8a0c5cd683aca19a99f20d776fad5461d09dd9765da9bf082dd57ba6690a3b22de868ca0115bb37fc9060af8d93160356696544f14dbb84df50f9975a6f9d68aed1ce7f7b6f20b3dd2d458d56a545465da386d3e3a2b26e89748d2bbad1bf64ba33519eebb1a73ea4b3e2ce6e8e82cf76f962bf389a20b3ce5afd7756238ac53f5763b264d299b12a24fb3aac33d10ceef2e91dd3))
(br 75
(pk 8 25 0x1ee0f08623b3be25f1aa8c2fd10d8af012cdf86cdb3119d6a8b056963c41f67e9a226469bf7e8a0f5af93efa80e8a8e25c15d50995889fb267d25c8d2f0c62a4ffc30488a12e908d94b1dfb24d110d815be6199ce8e2ad2cbc95847f43b26a30ed65be06a38774dcd2006ccd1537eac673da7e55051cb1125c563ad51564c3ffffecff0ce83f417569a223a238a9ee23ef948a61e9eeff2a9490663963967d0f0e918f77d6fc99091d05f911d5c07179a652e68aeccfdf8540e9f078e287d5a3322de5f4ab2b2cac59a47785515774ad357e9702b3444e82ad925f57fc3abbb7d729f8ca2a3bd4c1fc081e91198a6748c2f37ec85f56ae15eac1b2314ab0a95c1e5597957e564457ef703)
(br 96
(pk 9 32 0x1324815156415b9fd9a97017f54882732419ee4d8db2c9aa645058282ffa7d99fb514d8155eaa0fb88c25d57fcff1588efdc5517988ce4a2390987f0f5967b8add2824188c92310dbff0d0a6ad78cd7fb9e95c27af106a29245623df268f29703eaa572486d965698adc0ac34a61e2989156ad27a06a38d3a3135e427a7fb3834672344a8d2e74ad14cc34ebfc9e83d4689221a765a2bf71509e874ee232388f461dc1f1567e7b84c1ec13260574674289eead55a694be962661542c3605014556b7d824ed0e959ee15558ab1b111d0aa28acbc895587846662348db4cf2a400e6949a6334bb7c168926a99860fe05559c9ee55c5fa2388df64c22ba6f20f448540497297d307ce74fcd3b27606d128a32b4d1c1e3884c460b33bfcf63308dfe6991d342a222386457829d116e798d356b9e97512ff43e58bc4ce330583d48740fb86aff930ee25fde17b0a0948ce74168a5cc98afcc8c3391ec93131de0269a9c932f2bdfe011ff98a41ea5ec99e82619ffd04df5568911b2c673a290bf212e560991bc9e6adee8b)
(pk 8 31 0x3e85ea7a8215ab15667120bb7f65c65fa315fb9b163551b2f9545e1e81a87eede48e5fb16b9cba0722ddb4483cec4241e072b8ed12ed92ef2fb4f4ab644b87d84b6ead367b84cad07f597f998ed8d48497a8c8e13bbbbc5f91eecb9676784de573bb60f7d3a2b6ecba76b7caa3b51c0e2f1b65f8d9be8ffe23e8977e45541b25cece5dc69ff6a830ec7d1997bca6d9e8ac31d3b4e21d26da5c36c1b9b0c192350d6e132de7eb52ef3cac21ae6acc19116918729b1defda28ac9713d5d35391caa2ab97d73d034badf519f4e8bc2366ec65071c40f3e8d918c335cbb0211d1534d))))))
(br 176
(br 108
(br 102
(pk 6 13 0xdf7365aa9c71fe68dfe1aa0cdf4738ecb1399ded3068b1561f788ec7c50e62c9c066773bb1326f01c5)
(br 112
(pk 7 21 0x72f1d9dd63ae91588afc8e363e40533afd8b1d7ed4b4920c29cd2ea348e9070e7294cec1d32399e69e4ef7c21cbcbacf6c54f49f70f4ce20d945476b52062a74b5d35fbf6e39edf475be32a7e313d949d8b79e897238c456521538e65a5dae0cb0f35cdca31159742a5241f88ceb5c74f606bb64761865873f641f291c748f50fddcf79eef16700c5eb916f58050f3f7957)
(pk 9 29 0x1e2f20f3394cbcae16c49bb9630c634b22f9dfb1567cd53b6cb2736def01af48e2a8ea7e4702f9c3acb052760cdb1dc45cc067313a5120937fad6e9fee877123f78976f8f770b50d219c3f88d79ef8450a4f6b58908ce42a5aee74f9452f381a0732bc978e5dd3ac0dcca4cebba2c3be205e0fe5cd7a3b91c8b9f234b562cd224f1edb7c3ee758f714ec6da2bdc729ec5d2734de26d9e72f0c4e9e70304fbbdb7ed5e37f4a7d9e358071409f406949a6b77eccaa64d246b9bcb32b91aeeb65af5fb7b46f9a0b8e5b06393ed728d75a290af6379acceb5c7bae7c44de66ac59b1bbd2138feb70217f29173cfa429bc9467e561ef12e52aaeefa358142fed996cecf107be7d698771eecbaaf783b03fdc0537fb76b83f8ee69ad7f208b4e2876c76251665454fbc963e20bc7f2d14bce493cf7729b165752cdf62c3bddcbcfa8b1be74c149f6778a2cd87)))
(pk 9 31 0x8e87570390ee9ba458e975128a6989d0e9f3b8b45e02057c1979748489459bba23de7c090ed30f383877d034c35fa9ea8d126692b2993e8e4fb4cfb5611c675446bd5307ef36b29659ec0d2ca232b0d12b5c792f07459c35423296b9580c577be893eba1a6559f8a771697ad103cafb6762399ffc8711fffc41dd5732a25343a9ce588ca8b078acd58933afcd52ba393e84f7e8a8c27cb0dfa247ed8774fb7cd73a487074ba6dd8f9189b5bb6c5a24f2cf4fc62b5cb32fceb701c1a35ceda1d5cf3e8aee4db3b9546472f21c079ff1354753e475def41fccfc353f143d9d3e95fbe589bd969f9d25e6af3356effe43969a2224ea1dbc3643a975aac448943f3339a22a37cbfe83ba28745e3857ca1d571f4be7e6fdf8ae848e38f12bbbb343b168b1ff2f53f037d212097923a8c9fbf6edbc99d1a4a668edc97cee7fa6bd90e73d3b2a9791627bb))
(br 196
(br 108
(br 167
(pk 7 20 0x227b2bc9ab5a5b44e69ad32389aaf16a28d7f4df15ff40921d167edcde4db310d387bbc579be440c822d212fcd60a3f7be6d889040fa4158c5c3569b9ea18db126d67e10e6513aa9d31880c314184463be20c878e01a2c654730dac34b9ea991577afc050e2b15ef606a1df54d53d91a7ef712e21bdc0ae91143bf67d9faec43df1adaaf682d5fcd3dbc906c1b45968bef)
(pk 9 34 0xbb2bb39348f611abcd15995d6b1c2c757badecb5de70ab2d779ecb4168a35a9394f6db1639693873524ec24534c865af7e35c390e2d75cfceb15e5a3df3f132c3dabc2bcf0605a2db9768a2b078556e671ae6136c57da8af0c88ff65aee527e7dbb26975abc562bd0e8b8310da66111adc0c522dfab51d0abca248ebf1dd8536c2dfd8bc47e518634650242dbb3d873d21ccfe68a5a2a6168645f819a655e1a8f202ab9607f21f3c19837b93f4d05f880f2d6ab2c6b3dd83b7399efac21f30782cf6eb3ebae6959353f1583cfb5fbf6e64775dae39fd20dd6675f83c8d2e0eacf41f716806aa8d057ea8bd6e231ef29b675999b5decdf473bdc62fac5af39b6165af14433947b8300fa472dae6b16b819bf0e556126a7e0f0ab67ae9218cb81a912553dad736c3fb32af15eed1ad0e651990f1ce297ba29e7295ba1d8447699d616a6018d6118d69714cfcdfe539a39f9e9cbd7779d63edcc67cbe24d6fa288d08ebe6579846bfd91))
(br 84
(br 117
(pk 7 31 0x13f5b9565a93379ca4415393385158f76768435d52fb5bf6e635cc2131c4f7028e503e971ad8fb96f3f49814de130ed532f12ece249dbce169d7efe865fb6a2eef8e5bb55b7cce051cab81c0713bb6618ec8c76aac6f491186cfb78a4cce154520c4624d30ca2afd94a7e35cc2e605bf04d569329af6b0ab7c2f1b01424ab57328144e7ec977bd0923290f)
(pk 9 30 0x2115fe73cff456d544909bb0729bf4c4df5d8abc4b5c97432dd5cbfebe6299d16ecaa32c4421e316f81c7512215726a980fe73aa06a32cfc834d6fdd976159dcbe231ab777e13f4bb0cfb562d6fa695d1565fb67d68ad512ed60ce3776ed37d7ed30306f2dead140fe86c2ad12a257291d78a6a4cbcf390e58435d4fcad153e878dac1e4625c2aa594c0ab776c16cb618365d4183bfd9379d6a7bb7d4655a7e675a8affa2b7495af729b7c45899a2dacd14fc26a5a8d35be468430dda6909765a74458e9793926ab3b5831d194b518eeb5f84c562abbd6b82de24fd4d639ec65459a0def8ca9fafc2a5225c9d35be6fe594dcd6e86ec9ace058e9962b464d5693f45da847db0388556544ed49a8ca463a25aa6a4cbc3a6bf2997fcc0a0c916ed8e25dcd2ee4dbe0733aac86b51ae2368ac43288cce36311781da235c05be9a33a9fde5))
(br 66
(pk 6 20 0x5a4391158c404ab03b561e240cbcfe526bd0f26bda87d46769beab1aeec234271e7e7b05abf151d5aef15a8c44334ce1d92ee6bb4fd5676afc8d47ca0aa6a2c43a7f37e9a627)
(br 120
(pk 8 19 0x560f8a534755f2a15abc81cb15f8ab0fa30de5674ed2adca62018a836470a8e83fce3cefa4e0df2ad4061589d4cfa0e6662854cb16253ba6f383276685342b5158c57e152b43d061db943ba3ab956217d16274eda988d14fa43790b9a117a1a0f29a30a81eae7680313d58c446a32a24ba39567303fd00d1c743abf49963ca55859da454da33ea911d5f07c7063e72f)
(pk 9 31 0x23dae58b32fd9c7530785606bbc8cf30e52151998755b944f42a52031de8b149dac0801558723b94bc38ec347ed88e2f7b4239deed04b9dc3b2c3b3a050e91b7cdf7d8c70ea99f67e25df518e523a1eeb0b7fa03e75570e230308ff60795817a5cb4f6bd36c8713110264387e6cc84f4e53f298adfb75da9e4540af901f870d948e55667ba63b582efc3bcb349b46059ed2cec0c030cb1687c560b1d36b3b66aec067ade8e401bce769951b7d1c1c66da977e4778ed6b518acc976f3db0ec09ca47038e2f38ee1979acc809eedf79e64d79cbcbb23c985e1e1cc54722f3b0ef91c4f70dad4d366531d97cb70f02b7d26678700c485dbc99ef4f69faad835f9d919db2ae29d6a323789e79a44adf99269aab439ed84935cdec4706eac991ae7b5bea5a1cede522a6bd4d3425e22a53c7572dd34013b7aa7eb5874991c9aa4f395931fed00c3ecc82bc751938d3109e3818b4167b1acaf36d3f362cb27e295f82e6f281af37972f8a671f948cbf87cadbb17a1)))))
(br 108
(pk 8 22 0x5cb99f4a6bf43b95147bdf1d3dc57b3d1a6ec34e1e1f1a6567ec06bd68a290c0e428b56b86bf315cd904d6ceb7826109e6d7a1da181d7687228fe2bcb56e4fa0c4baef94bf7ef98aa3d93b98c48346a16b9e79e716b974417aab4d4972653dccb735e81a8ce4e3107abfa42f33bc92e79cf728cf6a1ddfcfce565b3c565dcd43e274481cbbc5b3f2257e74c2afc4e06a8d2a8eef710b149f4397915e7d137c7515a62a0ab04860c703bd8d32d5de658f46b5c9973f2ec7f32dee34e284fa230f36f)
(pk 9 31 0x1daf452c876e13296c367eae1dd18ef7889e954549fbc3e7b06ce75a4e13af4995ae3b4243bb433cbe198347ec6fe8132745dd8b5d96766b84e1e1e5cf55b0eed9dae7265ad4477916e606954f631139783b2ff397e41fa1ebc8ea8c84ab1201b4ccb03bfd3b7e61c3fb981acd276948acbc1c213b5ea8f44893e8cb3f9319e8b2f24ded3f75ae532b9dc2adf6885f960bef7c9ee5ae68a2ce8b443de9bd36d18a769da1f34c1dfd21cd21de5f0c2334566596bd2979789dd365709cea1f34c1a1dd1885f4623a1dfcb0d0fea334d324fbcf93e30dcff61d573e43dbb349ed0e41a9b2f50ea6018fe2f50b6a43ab978545ecf984e9f50afc42fabf44dd327f943b8ce2b762bc04b3c3d74b983c84cf3d9dc53be7dab5a8543b74d7e9f93fbbec43b8e855cc4fa209985bc9f0ef90ffe7136432afa6f48b678b8b0d3785115ce2cc8e62819338c5fb735fbdeed9a642e55d93f3fcb15a10eca4e7776dbf768acb09cead41e8917bce9f1ae7d33a270d333468c07ad7a49f3b1615969b2f758de7489b5f25de3d5b88b178fe8abf15d083f9984f76a34ccd05e8a3a17a645efbc9b8aaa454593fcb156fde6a4c65bb27e837319c9cb5a3ff)))))))
(br 163
(br 140
(br 127
(pk 8 22 0x3eab45df41e41a9eff9fe067fbec495ae36580f8e7f88c9cfae37ec9ec302eb1c182e2a3fd62054a0781e954673fa8d22bb0ca6d4a31effc1cfa30ca4951a596072bbceb12f0a416979f0cb172bc06274267424951a5f698631171118bdf609127d82233385d466e19ca888307951cb4d62de72e908a88acdc5c9f32e05d96319f21050170a1bfd2c41df2c2c0f51c249b7fe4ad03cbc0e8976c8b2ead596a32ba982f36229a55d3217fab80c6e5d71de44627bb)
(br 122
(pk 9 33 0x38c56769afdb389de771d35940d2e9d29324dcde937d19ffc0294c92b8f4c9bf7208773b299f177f18b53fb27587dd868ce18f6cc309976ec521bcfb8e6181a5d7d5d92f939488677712ef24a17459ff46648c97b4fd7ffe72ab9f52bcaca7dd2bb7ef3204d2e8a529f9ec8b2625f8e29c19ed09ea50cf248b5dcf3461dff06e67f43bbb02ea8b96fc5dec18452bd8628b0ef8a022bb7eeec9462bbfdede494199d03bfc832951809baec92ffd0ea098bd41d37b20cf3e271d3657282a378c09fd5da8d2617122cebcb79ac7181332f62de607a9719b32e68202cb2c4c957519483c1e80d903eee2511bb0895e9b25c8607738e737fe8bb12b6d856f934a4dec8338cce9b58e2d65bf6031dc9f4351ba5260ff7a282e45cc175d81370e3331d52c1e3b2707bca729109c3d545fb2ec081a033999c5efc1d0bcff9057a5c8d5769a8b2444748b01fc8efb2e311ddeafb5175452d94627680cbf0783aec66fa26c61048340bcf94bce0ee380d41aee79d3e0f41138d73b22cbfe676895ce686e0dded8546b9ac7293b4522f3e378792a7fe437fa209dbb4f)
(br 112
(pk 9 25 0xae73651885df6b062b85cebe629834bf030d6de8c726b39cba18d5dd2024df0f874c9c069ed2eb9a7c139a0905c944fbe52fba7fc1ba514d68ad53e52b4ad4a175ceca41229499bc741a56ff9cd7426047dad0e9df85c6505ad1595bfe3a3757197b6c7dc299d33bc3a7be734127ff1c71f9ae89c57415697fa82a0555d9432f2afcb2bf3fc546e0bfd37b6d851d3a6056e986ee62e9ba739cc822fbe728edff4122ebfd7e3aa584f349e964449737a6fa44115eb5962fd64d8e8c43a76482bac32ca6f1d0a09c01a5a1f171d2e8a7caeb195352b8ef5054d6ffb273768bb5a134584d4aca5d01a08766c2f6188b2dbe2771d9c0fffb6484c771adeb467301a6a7ea718682d5270dcd63b5bdfb4512e04a5a5f230c535a057586b82a3179d93628c2e4f5dd353f09f2a94139529360627a271dbca1)
(pk 9 31 0x1f42e18b7cb2895ef36153f03f57ee44ac83c3eec34e69e1cf7c7f718d6895fbb0d53fbc841b80f2c9934dbad017011ff9b249e93a5f1126e4498cbabf7b2c30bd1ac63a7b23fa4c9f1aa3ff27dca4f36c14749bfda1883d121b8bf9058a405306376d8cd3ffa2c508db60d12df13d07ffa1aeee8ac36c8f68df78f7260b6f16213d93ecff8a38af445f6bd4c351a4ce934de317da3376c8526ff453ecffe506ff334e86244e7ea13cff2c4dfae50b80b6526cb113ed7b04a300cd27da8e5e6673b6033494c3457aa4c0e5d1d518576a6499af54ce913acb99c854101b9534b3cc260b29bccd89fa8c74c1ffe41bce030ba7c5ebb8a6cbac76ae2b93652849360bd6e4bc5e71889e0a01028f58687f3c5ea173dd1843366e2b59c06f689ea89933437fbfe0ff644f450aa97c057794d1203590f4179bf))))
(br 172
(br 108
(br 115
(pk 7 23 0x1342c05fb25cc60ac2c672f0128df78d625dec0f82e6e25f0a0b8bd0ea47b15da8c44a8e4d2d5d8a933936972c4db2342f54870d6f7964d0b929d3546b268b8ec17e3a1cb17f7bb0547be339ea95e4e306f6e6477624dcb26a1f54526b455db78e352890598d668c4bb1539a5c4bb79853b7e290db050ec5c4f769537ad57f3f)
(pk 9 25 0x1743b0b763a4d4fb8d63c12f4bde99b09c7d9dbf37a344d95ecec1ac725cde025ec41267891ec9776207c5ab51d83c62151ac4e2f7f99d16209419d899defe6133d2311dee60248d435a0b9f2e5807d77caa7a9fa1c56f795e310e673227aa5f54af069aa8b7bcd34fc068ad3f828a410b521daa456e311a282d0e831abcc4e4c8ea1def416f15ee3058ea1cded9ea9e9f60744a7e479f2f4d5013cd6235904543a943fc73846552371d7ebd3a7195e2e87c23d526938464db39e549f2f4685edf0d30b58ff9c6de71a34f66f8a6fb55fffb05c891ce5788a9e8318e72f52339e7e2538d9ce18a398d49c74c67e9317c711bb0ace32ec7394b0a07cde4b91ce5a2bc090ae9ea286b221afa4679fb8e8522aec4ee3762f115a9ea688d053636daa4da356739aa67381217da9777e15b4f98bb6727c46740b287b37c8c568b349bfe1d93806ff95da62987c525e17a688c89d20bbf1862bcd3a9fa1))
(br 102
(pk 8 25 0x49afc8ea7a6189735c4ba6f949b1ae16239bafb8fb2ff972ccb1da04d69f931ce69b0685dc7bb4507bfabf0b9167d82cfb3e119888e6bb7d6a55879eacef106ba495121ff54e557decdf326cd72ecdc74e3a397a1e2c7ed2f4f6572c4b88ce76715e08ce72147b608d7359067e49f4883ef3d3448ae068f4c8c631196299254fa6ab39e6c92fb94db5efaa095e4a9ae359833b936b10aa7f3e32f9d26c46ba1a67b459b47733c34978a64d6a8b2ecc4ab03afd6afa9326fed4f82e6e1b979ef4fa5c8b4d02ca338e992ae34d622f6f8553f79cfa9b56b2cac72b2c99cdca27568bc2a2bbb05c749bfac31636a4d2d55cdd08af0bd9604cb059acbde6934fc6e5edd9cf8e8a73d587)
(br 78
(pk 9 27 0x7bd96c29ed3f7623e99734cf6f7a4cd7058c4743a01ab39fd6fa4c62535a017db50eab9f5966e00916745e529ace4c73e8ebb605c76a82d7b7e3e9783472a1f71889da6e576584f363a6737b8e234719c5b3e23f2a353f114d231385c8308c3d5aab178777dcc9a02e6475308dbc2ab52927e4c0b23df83db39d23ab8671583c8c8329be89dcdcab50114e4c5e3b5fa69bb2934b2f122f0ec3bd0d10d4e3bd27f0a8d26da90ece19e6a1fde6a8a8c4311bc54cf3f0dd771d8153689520bce8addb189da89614461746a7e53f42f14cffb116afb5bd4be237629b3278dd2178ae589925d832c536bd188543c5e9ef3d38713bced3197c2f41b6d18e657181f2e8dcb16144605ab2242f7e71c5edf5593e751c1795974873ae92f7b11bdc635ba5d8e5b0a37da9f512136fbcec2962b5328790ed30bd5487098ad6a52069390f36bf2385f9)
(br 96
(pk 8 22 0xbf54115f7c4bc51ebf6ad963d8cb9a5f9f75f723bde35c50be5b0afb5f43f85816261dd6218e2f78be8c48e76a0ae7bd32f7d3ff23ca3b94293b8bfd534cb826e5e84ce85209d06692fd3ef0499c441f362e8af3c85d588a6a7e3b2a11a6ae253f17b2c47829b1d87c65a55567d92ee54fc273409be0785929b64bb953687cfb394ac44e381a44f922de7224ec67314d18613270ac0d791ae6f1684de76f8c596c129a8e753f230ad35094db94a6212c549283c74546719c4a2e757e48907c6d9b8acab027d8046e0bf9339d355144a216ca2388ac6e3b7a1bcfc461c4d9d788c5f4de5365884520d471da233717876be8107c393687ad93)
(pk 9 26 0x460223e56718804bcbb4a0f224e97a5e817dacb1de0992bd3870080d21326442a17adde98fad44672ef83fb1b6cb729de7bcf6c63de7a90b381359067e0b8bc5d9aab43e934fc9fdfb9485aa23da888702ab296aa63916685e6c5db18c98fe269d18a24778bc33a51db95ea01e7766090bdf9bcbb73ab0cfeb0fd239484a5733df0ecb1790fcddd8c927a841e89ad2ed3623618043a76be72b78e0c4435ae5bb44aac8526c3bce439d310f1c5db290c3e5d834bf2b45e578dc74c16ec48457a943ee56add85f6a2e438fe306e51b94eec867e0dd0e4af3c12326639c372141806a91895133814568d276b2d368232a51953f9a29d589506f390ff1d1c371299f2f83d31c1d974623a2eca6a8949e8ef7ecf6a6d96879a1b8e85536fc9a12f8d6c68918d1c98ebd23b4c26a521cecf661bc4bc049905d08fe3b65e315f90a25063291c179a4d4203e705cca36cbc835fb25e74521d9216c2963560b9487f43f1cfdaed31c74841b1bb7b4a1df99361c8c36cce589d976ca2344909748e419bc02dda55fb0ae3cfc6495a6827cc77b0af12e8dc437efd82e1edf238e8e9ad4b106f9)))))
(br 188
(br 122
(br 103
(pk 7 21 0x23c69b67dbb6a88d94988e743b3e52c479e964cbafdd46d11d3342c825947e5229ef31c3db7def01ac7b2efb40536e6820b49a8cd715eac6551975cc3b3e3dc9a28cbaad7687458ae2668f9)
(pk 9 29 0x762b1984dfe3764aecae74832907a1d561ae434da4ca50e2bc8965c4d5104cee3ef2f31495132e290acf6528a77e47b5969382132271ed1ae37519985d941fe2b0d1dcb2e3d1510cc62434f8fed123573038111df6ac4ba6d044ee9734527eac267b0686e3a1de523936cb2703e7c33870eaed7715a7c8e7d82ef764031786a0b8979f13a1ca887ff3778b125c133a872ebeaecf623d912ffe2a31423cc54463264f866caa591ced7b5160cb760b4bb9a1ccecb0082eac03140b762df2bc75768a7dea9cc135265cb2e443a9b2c46ea31ab65c04772c66e60bdda28342725173456a84cb4e95d90caf822c59652a595d05cdca25d0daa131ecd0089759e902f625eee21a159923a39cae7db928af51ef9a345d863ba5ea3bb991abb149b33046191d3f563ed432bc7b7ba2b9b951af5068e5b20311c752eb2efb24c4e4bb25ce6c9a7b738700e58cbaa1952ee90146b9a295d26bb9f7a236c7515aa2b43b2ccb992e9222384b91e7d9658831dbe033b01bfe7fdfb32e68721c757f34e687fa5de5f7cb3975465c277b80d0ee68a58d91e89720a1decb2e873b80cf7197131d89d1b8acb16f977810aeadcd14faf75df9e3))
(br 127
(pk 8 20 0x5fbe9c7760f546589c6ae3714dd8bc274700a52250ecb1791d1610d43a7e0300e5ba44551f51ea43115f9ed1de3d0f009f7fcf705afc767b35cad14dda24c2afc1d946ef1dcbc873bc08ad1b9658b0a848f70528c2cae3711673578abf01d1c5dc8e0e8a7b55a8951f6c099dddf92249f8ad527d1ddb0286bc388eae0bdf93fcb058af76a61984b76ae10e1ca7140e89197fce9cb9a5a95c651288d62d01b0a315719631d0fa1eeca69f3f64fc0e582c0b4385f6a057d5f8d6335de79bb2993f96f704022681452f73d0aad5fe36d2a1f29beb54660bd1)
(br 117
(pk 9 28 0x17a43e37db32f51686e073593f5210afb7b82152e46a2d3dfbd541ace8f4060ac686bcb020f528f61e83d7e372baec672612e820dcbd0cce932ee9d1a05638db4692e2f10e256383dee06e3ffbc28a0916c99b5f7579369eb54262ef061aed452e25df65e9f69fa9db64487977ef85dbbec703cdb7abf69fe5954933db2d3f1bbc5ee07a41d8a767b244ad4cc3f95c5e053635c373bc9f00a2c16b3059a40145ffa0c14a1ac725cc349caa057dc077b87b8cfef61ab2e04db5aac7473d90188b0f00c1058fda6f4ad4d321e5a9eb54261fcee0e3b2ff5a92b2c3d7b164ecbaff19e7e9c0ab5057eebb2b54f67ec92b7d577099a7cf453886e9b27bdbf7a0715e5eb5022feef4d235e523639d7dc01a75f9aef50090d12f707b4f4d30cbea83d132fdef98ad04a2ce151de8d431b80c94aab1d973409060ad0ec977cf5cc679b6a9a714861507916b1c5a3a7a1bc7ef65acb9ee0b1adaa4b965a6e9235468894fb7dfb2b928ddec0bbda248d4f76aaefb7f68d3f527dc7149f37ec89cb3764d890541db3d1ad967b811ab34867bc3d73e3468f7f1a70edaa1ddd899c60a827c6db2ca5419ff92291)
(pk 9 27 0x8680a7d8b7ec948de97daa71136cf5bf1d314dbd10dd1c17fad970ef0b39c99c674f5cb354d71f79afdfb01cd936f6592724d7f042f46afd5e23529ad3f027369f8a609ebca7322030ea1f1b6d5b24d8cc5c4a6bbdcce69726416e9272093d4686e2bf98b9ce28e6ce70312a6c068aae2380f947b13b985d8546e64e93b853cc8a3b650472f3673bf6274ffd5941289c8e7b2f636cee5fa5d1ae96aa7ecae5129173d08e47d48d32ea7fb44a3f814cc7790c333a4fb87bad259a52df3da3703419a528d85e53de96fa1b92be817b656b2dbefa519b8e8b8e734f75d3b65e73a714c5d9c663bc620346b0a27a76a7e7621959c5c6334171505f7ce6ba5225d77bb1453ddbe311ec9c679b58e5294737bfb64316c11289cafca293397d912828cd1d8c42a522f78b94d8aa84e4fdcf785e9627a3bcbf57b2e50ceb4255772b34a8d5a7b53ee5d358469671746bc4b2953f53b0a3a5eae8ba8b2fe6d97fe0418d95f80c1530d34946ec122e0ec5ee7658cb8b129d0987434ae82069da314d73034875ed6565935744ea37b208582e4b144a2778ab4ed1784f366c2e93ef8139db0d5a5d52736f814163a2c7314aad3981a3f9bb))))
(br 176
(br 119
(pk 4 6 0x21c0402dea307aec872f)
(br 108
(pk 8 26 0xe313b6c866f3edd689ce1e8d60f6f46f2e24beabc9830ee47795ab0a2d7594d7a5e22aa4c852fdef4b5629fe60ca5f35de4bd1615eaa746ab79832f7b37c77ed356fdc8a76457b8f71ecec081440f7b367914be7678aac533877fb5360b9ae020bbdc3383a2c3b87dcedbfc8bbb8a4bbcd7d1d854de5e6f9105e1ea2c053dcec5a4aaa9e4e9934d7154cf15e2761c2abf6f62a9e5ee619f677234cee3738a43f361dcb887efb1453ddca992e8bdcc08a5ff26501728d77a0ce9902bd17afb91caa233f17fccbd36c5e65dca03239db7dae5018b8986ff4dfbc530e0a25a16a1514971b6de359e7a5fb08a64fbd50c6a2e2357bdecdb72817898636cbcce76a80798cffb473bfc8e55169cb1a4e009324e2f239557a8ad5ebbb)
(pk 8 21 0x7a1c21c5e28ae09967b0e5eedb443b9bca637c511169d3b22ff97a1d22fc8de7515e75aaee2bf267473c390e45ff91ae92bc3d3a7953f09af4085e454cb54a5f6f2e25584e05fe798a6f7284f0d1e59923e0dd64b908dc0624664df83011d35e685e7d87ad11ac1e5203f6878c5bd22c38740915a64d2f21c7f09cd85d028ab50f577035e546bf3ee8928cf3e1fc85ee007ca64773cf330c824ce4726de547cf41fb97aba45bedbb)))
(br 68
(pk 8 24 0x1e4477d4392afeac0d7fa6d7635bd4e67973499eef3c388f56790719b448a55f90f3feeef5f69e409f912faae54fc44ee8a4309c3d2bd86a4c8323e0df6a6c33d65f1adea76b9e9183eaeca737060f6653f098d6fb4973bb7844f3ff7bc33231d1da8e68f9224ae3d08fed0ae46f6730f4fb34c37db560ef35bcab536526c44773db2c265d0e91a7e4708d5cd326e24de267c89bffd12f4d3619e466bb2ee682f96fb512bfab2ed4d083b91997ea9b1562f599a72deff24751bfd12ad72a7eec4861dcaf36dca89665d8e0c6b08ccdeafb4c1f321e4c337b846c329a6cd7)
(br 192
(br 108
(pk 9 28 0x2d5fb8c07b58721f9bb121e28de56273de8a459f66743e27762d11ddcc877ba184e87efdcc3417fd9556a8736c0e27413a7995ebfff1f7960febd762311b831c2ed1293ef94070b89c62d1199a28941459ac3b64a37f0e761b7e43f90abf7d379945e17da8c494cf3f7bc863b9da2b291387a4af68adf1ec84a53e873b466ed8ac1edf3b19cdd343b67b93d46a54666513b3df8ce1d451fd85729d31ee824670397127f6a22fdcb86aa8d70d7e6729f646a0b93b6a255cb0dd7ecb15b7cfb1aee51ac669a3a43bf706ecb7b3ec8704bf9f9193f290ba35961ed9db6430185b7a0a3d67bdd24e76d545de9608f6cb4505dee144152933fbcee0f70acfd344b934b2c5a55473f625237172eb0a8513f8267870f682cb291adfe2e3105d0c82060a9ef0e76e7e4143de9befc197b66c4c13be2e5d1ed2f575293f87f210a46a1bad8536d362dbd2ea1f1189f983fb982f7a55e5bb)
(br 92
(pk 9 25 0xcde2c2b99f6848f7829487d8b9edef57616edfe2300f3e25d6380c9d46f7bb13a73d11c64352148d72c56855f6ed855fa25db03bced17fa7d6af19f9fb1e271e91e980961a43aab26282e1b8cf0ebf19fbc5dbb2f5683da25da12ef048bbad4a5af9c778573eb5c4a42710bb77db2d4ba38ffab8c58bef9e4e95a339797e3af78fec92ae0b98bb767be7e1d389d22b0a256ddb7cbb3a874a97119d4b2e8b896ac2b24aa58974f6df468ed6b9ad70263490e8aa63de5e431980979d3f2abb17307bd2edcc2a8d22c7ea7d6ad11d13b7cbb376643b0e0711b2c2b94ddcff94874f81c56dd9c5042fe73625c5592e9fb0a8d2ff7b67ab5dfb32fb11388d77b94bd3a6f35cbb1b18a3376c9f38a24673b474de257ffaef19c9cf20e7fd19c6e9cb21c89175a9173f4c836277574fad45e8903b67a1dccb13bdb79771a6d999c285de6707cb178ccd712e880f7a2d13)
(pk 9 38 0x1765f9762ee6339586ea5e71eded2a84ef45afa0f3c83cbc0d6515ce3127c7119c5e76b7d46ad57e0f66917ab2acd72ea1f138753e4655c48cead2c56a311d264d8bcedf0783d23099ee27a9b60921f897d2a89d2635c5eca4fb787edcb762a1de1d12234fcfc2ecdccaaeed08c9ff3465588d0bb621c678ae64ff9ceedaef3def45e9af4e092e8d748fe3bbd592024289ee1bf3bd1513ac344ace56a090d73632a92b4ecbbd758fbb5a88edde9de2ea66ed0f80a4e45a8d12231cb768a1515aca2e3b54c76bdc5e43c49fe460f03d0a3482ad51a2da86eff2ed2906f3a253e2f07ad4c4ab73215cabd5afd15c2a8a1744a1f0788c3bbdc824e55a9df9166c1450446413d3648d6e79731c11a29ee6e78e59163a9b29877877327e83561ff2883fbb6522308c77c4b04996ded6a29f0e938b44ccc1c6462e371c47bb28b4de338e8dd36c28e2cd25eed9d93e875e9ab724052b06f7f467d5213fce73bcbe7685ebd0694625d97921fffc5199de4b1172ad9456526f76c3bffb2fbc4ed09c1a1fcae99071288cf2de1dab62847db27f2c5a768bc7536ffd1)))
(pk 9 25 0x5df3ff3348dcab1877645a129108755d46132308e7c8e739a1589ce286b1d6f224c19b90abd2a23787a97dea2e252446728d5d0c172ec46ca32b0d2e578ea4c5c4562f72c14fc26d52192e8a895328f2c11affe0c440e932ac9dca9f8eafda25deecde13069dc7ff303e2bc4167b197bd309c49cece9922f5816b2e232a86ecb13234260632c8cf6db174d5cb2715cb8847fe1bc8d6279bd097d507f323628576591f28579ddce0817cb419f8776a967a3ab5c164a28ae51bc9745737591af45c50c826f0ba98ae837734e52683f9a8c4ebbcaa73f54ab2cdb22c16eb61af2131ac4736037f2468aa5f7dac072b17117ab43bc4ad5fe27fcf30af9f8227ef6e339bfcee4ba284c877a36e6c673576e7b0e0ee871ed65dbe4c9bc0bc1bb15af34f77375abc264973ddee7e266347bc7f71fb928b9af43b92e1e919ef59e8b8a4d435762fb577a1a6c57bfc751bea00e33518bc8e9b0187b372cf75de4336d7a3d9bf444cfb556826f4d9acd7)))))))
(br 161
(br 172
(br 139
(pk 7 23 0xb7facb1d362ca64b90add448ae47349f07be8398240e4d3a797c2b88e6ae9a64d2541b237ecff85d9a6ab78ae564b84dba07cce74fb262b84dcb7633d5de765975ba25e7eac2772ac84d269b379f63c97bf0bd561b4d8f4d4f4049f6931ac4679bf078e928af76f7)
(br 167
(pk 6 13 0x77ca3c82f22acdb542b135df491a7df246295dbde0f27d1f0627fe95cfa24cff913bfd77562b974f7bf154f397a7fcd59a6fa614da09044d7e3b0e25b5)
(br 119
(pk 5 15 0x1c695e2713bc63df5bce4df49f6b7079c7738af77855f80ef703e87)
(br 171
(pk 7 20 0x3d9d27d9f9a21f474a159367c4c238da91129ab2e3f30e118369ff20d0a4a8cd411ef8d12c5aee46a675d5f8a5a62511908e84c56524db233b4c9f475fab9ef74896cdd9f669da572103a7d966df486def2483ce9df4394afffce9257bcd35ead74ab8d835d9857e13296150e9732c35b1b8c264d6704dc6cb825ed919cd715ee3bfe5)
(br 191
(br 108
(pk 7 20 0x1d68d0fe0244735bdbc4db08ef7ca21a4573e2be68cf9e3df498358fef15e35ba4652772bec4fbd4fb57a4be35aed9ee55d0ba678776227698d3438f6af4f9498c8e11e144e75f28f71e2bd856d82e2731daa517bd67fa0becdb7498dcab5589ca47daadcdb4d11a1efc5fb6c4a43caf7)
(pk 9 38 0x173cbe85d0e53bbb8e3b3ccd3cbb4f2b12511d34cce7923e5f3e83ba3e148c4791c4e7db2dd7e476e574815e71d4db508f1e47bebd4c6e97b099625325d9e119d4ac488f7e47d5bd5e729a6adcc6544acaf3ec92cf30bc436eb3b5be4a11f29caf3853ca69d19c0a76839a64d7628e7967bcef11d91dbe4aa43ab15f85e25cbedd8711c87698c6cee921018f8331cd2c6d442b59e4747b51e255c1de0e73dfbdca3db6c58d8eab65874856b5fade08bd497d775642f7108994a676598c4e870e92afc8c4a7a625699da82fa25895d1d229f546a7b3d48d63c67bd208fe0c1fac7ba47a6f611de9f61fd6e27239fed20e59b68e411868e8707f6736da633a0ca91ecf23e24d37a9acbf63ff12e04c8dfefaf50704df4ad9e527491e4bb95d77a87159cafb0eef2839e0fe7798c07139a175099d12617f92e53159296e4b9d257f447560bd0e5dab87c7286d86f1178a54cabcb14fe996db10fe155e1deb5d7a8d410776191904d6138f4719756f79f))
(pk 7 17 0x574a06cdb8d524b9358d9615ed38712e2631af56209ad61492f367d1aaf4c6b215da7deae9592f7de6d9aaba5adce9449706dd659efb5592c4ca21a295d14ad597e1dd2673efed6251b73dcf23de7dd64b93fd207ab9968443092d7fcffe52129576133e83e5ac797a5747ab))))))
(br 140
(br 127
(pk 7 20 0x1c6bf3194c1e4591ff56e27178ca33872f67cfabf438887a3f97eeb2fc9ffc43ad73d125a1c7cbfe3b6f8b41e4add4f91827ff07bac1c4ff1f921c4ead6f87ae95ab74ae9f27fcbfc46df129ac19757ac93e8fe2317906cb6e81dbe1e99c13fdff5195c321c495d6b77fb7d8b2481a6771c857e32918527282cbe2b518145c4e5d797dbb)
(pk 9 30 0x23dcacec1addeca3795263468ec5767bb0a76a2546b579159649c845eb77b2c494e95baeffd3fc66fb94f7376c83d129f4799c1d322c66670da3596a37b37efc765d36d773dd3e0f208dbddb2467dad489366c7d1cb2c8d9eb529112103494c29b7930c1e2f5dafc4c32f28dd5b99c36f66d9108c32e9159842352479dd3e9b1783de56a6f938397b592918e4434db13831d63bfc83651db6af79f6b209f93972d9e35c823636feadc0f795ff7e1adcaf704e137967bda198483370e033643a1d671cabb87f654d4f98def20dd2134a0c8cf7e4f9d9d31259faa32308ffc0fe1eacf19c7ba072710e268f5698485febb9b2edfe226b3d6d49a0cdba5c1e9af4889d1e637bd6af235a096edd1aebbd1e35ad4849576265a119770e11b25d0883bfc139f019821ea8d76ff04fa583249483c9c894fa1d64875d5dd77e42b91b56f))
(br 180
(br 182
(pk 4 10 0xeab9f4cdfe9f5f71685114fa8ab9e9b)
(br 167
(pk 7 24 0x1ed0a5522c779f25c85e4dbe95dd4689ce1448226dd04e963d98336fa4abe30a25255efa3504d3279cb3ca19f45609abd7e1293b7de58521987a7de4390f041ed17f709be90d37927d20cd15b2c2883d56891366c4c74a6b24e48c297b6484d54471deb21341dd3068223598e713f35f49ba26994f91c6a63b46193a4876a5591)
(br 171
(pk 5 19 0x4ba3b44953e0f105efa44c0adf7d3a6c9d3fe87d7704d0eb3e4d35f70a2c9)
(br 195
(pk 6 15 0x8529e93b74cafb5865542607df5ba851efad1a216f4546f4c653df48c24a3922bfc919a66491)
(br 127
(pk 8 25 0x273288c4e1364b76fc948406a985c0b91e89c664c4da8957e6efa954150fca25dd6af17eb510d563a1caac9e536c0a35dd7ef0321e1184887e507969d67b60cdb64f480d1690b8c473c75da8a1b7ee96795e9f11c8c197d1ae878265b8dd6bd3214f68d7da82c90b7dea5f3ac88c1865ef5aa1c5a22c9cf74b09d222c0ce4996bf3076a877d58e613ed74f427078c6dbfbb94289ed0eb1f3ccf35ccf0f03caf67f580f51899d6aa97132415788d63857835544c898461ce44cf8869ebcecf439848866419f7f91a84c4630aa83c9cee439d6f623208ee11939a62e75b0886fcbf471bac1b0aa3e3d107f9)
(pk 8 24 0x3c9ef8222e565b3ca7a3269ebdebd0660847aca7a472586ac702bcbde0c89c39cc1a8d8543fba3079f70644d9e64bc9ef0cabc87c77611c6dbfa14e1f8d165f7461a7a4189c56c34af08efb0a390284defc588b6e83239664dd27b211f95fddf5e485039fac5657bdeaae9032a35e308fc6261c96ee9cb7a66ef4bfb9a24e8911dbaeb3090ae946832f7a1fa31c6c18320f198980ce8a3413e5270b4b8b2ce3eb4d4563a24ce8b678e946b77940cf5985ec7b1dc4ff43adec327f7264e4638d5f994c2aa19c0e74759753d296aa16cf8ab12519c4c1c97ca3c2f2b3c8a5c8c6579b5))))))
(br 184
(pk 9 39 0xeb08d05767bb3d1aeb064c215eec8e8d7d5fbad4caa5b93d582382b7679a66146bacc7fe2572bad1a6360c56e37d9d6cf3903366585679dd4c7f0af30ab839c4e55063bb146bafde55ac422b77d795d8b71aef7d5b3ccd1a2387082ebab1adba6da1c266107bc9ee772a956191ae2749e584e86165c8a39c28a3473cacb2648e1b1ae022afca9452a1477408f9774db51af4d6aab13831d940d0d99b2c995e8d71c9543d0246e90f0428a9e9ee45f5560c71cad4990e71b7ef134364596fb5f4db4295689359bbea5ef9306277d8771319f7e36375ba4a5f31bdeeb74ad5122f2147235caf2a8c78313a19d76e616784308c5d5d3e633772caa0bafeace58d255938876e197b05e5ae7733b0d5193272b18c71a4291c87dd33fd4c186daa2f0c8dbf3c6eb5b831f28f43dacd375a348e42bce58e4ab143943b2cf27771adc8604d2467b33dd2d41cf33e35bfc775b9388847120738357ba4aa2148c16f11529c7ca225781a9f30a08d7799b)
(br 196
(pk 9 24 0x1155926b55974f59eefb4f3d9d1792cdd98c1301f0f33306597b8260cd72347b22aa943bd8e55ac8af55956084def78bcb561c55a5dc79621dd60c8d677986dc228d6d964131d4aa1abed788d6b75aa1d6388a34db79412d21d6e8621b0674a543c516e190f54bec19b64226a57bd6a36fe8f61965c690767a072af828711d598379d6236d0fe40c9d072264bf490dbc2b4cc5611cd1782776a30d705e2525de30e4b27bd83e32e8d6977dad1adf43039561e11a09ee0f87046af26a1ba51a825a38eaed411bdacf93a5c6f79c7f43dc8d45661d13478e97ce91cc10e8ee4b94cb3049b0ed3032f226790cc8d06accbb56f270ca30499a6912eefc4ba20c84ca5fe89751fa9f41c0df1c769a8e10fa5f8fde33ac48c5d08c3191a5d108eec92df17a1d7e68a381eac3448edf58ecb74f59187f2351ed099d0ef79620cd90d895d83238a2ca5c57590df1847962bf6ced1eba24c8f4a30c96557760f56669c6b106fde559284cb1329b621a0a598712f146bbecbb0ae744aab7bd994aa1fd17d65a1c0e03a391936ca09684ab0a46d1009654b9c6777dac657db2d0e57a4dd66886c772b95ecb43fa8744c39222f43e5)
(pk 9 30 0x3a4e53ede929a1c2523c19834ce0d65d0ebb590dbef18ccf1d3d5a88db2faa9736c67499eca50f962c7fc307d243968d736c8ce9a7a5503ebd1ee34fb425e3ef11a60f8df50e975e8869b6b5762b1dfecb7da7781fdd27da1923073b552ef79f66dbc597c6ff5aac72a9dc8d610b43c6b08c0c84c1ce1443672bb49a356aec73cd5f50e574a5f8c6b8ee551c6bfc1898739e08e279e7b5fbd5d2c267879c6fb2c4f5570b2f9e4e5a13b3e1c27cb129d3ea0f7bd58aafa38cf6a33ec53832343af423748982f1a9701927cf5aa19568d21cb15d90d1a265774bde2d7af91c64b95795e50e2d0b497359edab1409f1a9e8c19debbc3d2aa557aff762cb7b28f3c5ab1d646b822381ce0cbd40d56391a90acb2bbdecf836e679291d6e443912be9ca8e9730bc94635c10a28aff9b))))))
(br 158
(br 127
(pk 9 27 0x16ed07741efa21391ca85058641876e8edbead4d324deec82057e15079dcddfd9f4dd426bb3c0721bd1dbdd358bf431e76c5108dee664f20b741971cedbdd6aeb2788c763999b3d34dd82eb377b64d171693fe99c8624df71c6fe40ad4d9eb716f1d1c21330698536c2e23e7adc436a23b3f94df5bc102f6b0f9be0f588b78a17bf2eedd1db97548a44ef9b9d6df2311d285a81a52f29ecd285ee03f8f0e2143a0999cc173f7e454154f00e7b7d97cdd4227829ec4334335dc7773d43ead33a7e2e1598e1fd4e0b98876a6e6cf0cc1a9adb0662a27cd87186232b5ba0a1b998ee1d8dc0d65f0d8154e3310cd188b81502235442153832b73f944f1773365f4d8227fa8061f39a982fcf4f58d2cf2654e2791a51773d34d299321199a9c0ded80a52f28f76ae3dc95e48e45ebd1)
(br 122
(br 172
(pk 9 27 0x75e4197d33bd46232a683cb1018915fb675c9874d35e52889220f5eb0c3580f12f68747b5eab9f6fa7611459c7421b19b7dc897d87c5d21de668c4dcbdbb9f4fa56ed3c90a692cfc32b386f91673a3398877f238fe70486e84304aef99a0ba0c87c1c4a8b0ee11171687822eb939fcf84f8c56e5329cfbbdb94bd227d9b682cb3ce2d0f9e5ee0c83dcd260d3940ef2fa9b1ba1efc87c0ee7526431e3a647eefaa080901f2c9f733efed00f0fb2ded39a7e6c9f3721f4d4a1273e0f824eb794527caa7da7e2de506974c6f8b470c7dc093294ce27a7b40d6f8ec857e3a9b76732f515bacbe30b5ec57b3874cf364d9f77e71a5ce657afc327332a6dbae320b6d1e35b7d0e459e9f83a9a177bddb27d1d6ecae52dc04a48e62cf00cfd28b7011695fcc8edd39fbd1e358e79fd21b644325b82894e9d33f6102e363ee8b59e9b762c29846b5bb2cdb376fba28db47b94a5157ddfdc195f9dc41812ef7d86e974fc3b7746b1d450136c774120c8b4788f3e574a6e9da6d9845a4b95e9abf4fcfb01eef20c6bd5eb27c8b3dcb115815f53f4d30d0d9)
(br 184
(pk 7 23 0x8f299d0e553ecc2f7b3c11676d97f831d308a18472dcce6df159624a19dd9c79311ce9d7ef3ac32cf76b450cc617bb70948fcc192a2cfba7e0615f184252e7cad15fb3cbb0c9c7f58b7914bcf593529cedc5cf51d36f75738ee7ae2cb2eb3d1efed5d87584a50e5ebdc89bf047dfbd8311fc69f8108c97ce38a72db8fa66e5e6ca1bbe8bdfa664ad143eed)
(pk 9 36 0x827b9b6873af948d4062d679067f6403552c9043d59728b7ae69a3cc82bbcf7bd20b98fe61a66006197b8bf31219b7cc11bff3807851d00fc88eeb553ac07d23d88c387babdd2bd239cc8a5097acdb7bd5c7b66585827586dd949b8c452cfc42213312e1891b25dcfcb3ccfa4236cb096cf58753ee2caf4d9a486030b9d341169da4fb8573a6dfa590491627a551d9b5cd17a7d814fc4423d645a4cb297268d838a6cca292e423a4a9a8fcbba6eaca2b0d7bc0b88b4a419ca97b20768b0d1cbc9f621c1eb186dceb9f3761c3f8777bb3d361dde954d6732a9d6f5658877bba7375a5cc2b7005853f65bd60b3c0feca5567adcd66b8b20f448dc75e48ec2846c73aefd04e5f780f7586814e7f47712eaa0261a6f838ebde458e2054fb99c366d92ef2892ca3b9908ccc259618472c94e32b2b86677ec95cc2370c9ca6af5f3d37f0626d982018bba3b9cd559e5f9566dec7b37d15545a233ed18f)))
(br 120
(pk 1 0 0x73)
(br 104
(pk 7 22 0x5eed7a8979e69bbca0ff64aa359ee8f1f6b474c2be4a56a1d5aae88b6d6b738e1feca24cb479a3dddbd4bbbb8ba362b55d91c3fabac9b96e1df5df914b312e7a6c4c336b1c4fb748e91d76ad26ae876d489d28256a523be9753ef2bd2a9f64d6b3f4f09bba673dd04c35b80dcc6b7f7bb33)
(br 117
(pk 9 25 0x4d0afc6a2b7b264ce58a78d64590c07653f45498574f0fe145c743e5520dbf76015d998b5257d36b5fb9753d774787a144aa9abd37072332d03b064ba2b9af48603dd2ee53d3d53d84bb8fe7a8a24599ce1b56a4c668abb0f489cc1e8a02cf21adde406144aa5ba7e43fabdc90b4029b9b61715ff4fa25fc9d3dfc6934f13cd6279f76e010319eb74f599f926737921fd1d4574e48427a52919f224014fb37ea738e0122cd85486e6035b9cc8d90ad3f5aa508ddc935aaee1e2bc077e07e692dceeed96a4f3da4c447701b25cd6e1b458dc4a4fbb06bf337f74cc893ecaf14c980d77f5ee5e87da9dc7ef4539ea8e7653e5525d1697cb4e783375ee49a1aef74b242d5df89bbea16c107a4ba39caf219bad573e37b3996774668f27b240e829f4491225777e16976a5057e2276b285ac1a7caa5ba2c49814f30b05d2cf29eb772d6b3fe5)
(br 112
(br 68
(pk 5 20 0x12bd48f4b0efb69bbafb5993dd6ecf3b69e27bb4a5b320d0953e6c365536b56877c9)
(br 184
(pk 4 10 0x27773793b44a9ec34f5e5239540b514ddd)
(br 208
(pk 0 0 0x0)
(br 54
(pk 6 18 0xf4c66bbbec12659922c0d1b6114aa5afc6764e6061fca5fa713e6c4ce784bba152647a6068cd997689ea6398aaeefb466571d2527b3f941d57034edad)
(br 40
(pk 6 20 0x1955dd635a7e2ec12526c6c8dac548e4d15d826ca12cd20694a2272a2c394940cda59ba17a70bba7abafd4b2381a832c91c6b7b402064d6efd)
(pk 9 31 0x31c97eb00f95ddbefa393ac6e588eee1a8e2c28c56e9e52df5dc18adca53e693f1892e220fb543f87a25f755c56394a2787702fa47497c3ff3377320ec0bc90d36dd116f932cc8ccd6264ae0600a1f5dc3f8555c769fb80dee7b44fdca4943d023bdcc8e7b9ea74b99ec0aee229ecc9ba7b4fd5ab773115dccce725f1af940ef99eeccde9d384f1db57173756b99f61b9123a9c1a75b6a23da3a638ee11e96fa5206c3e3273d38f6562962e7645aeedf1980669fdd3c07ee9e8a4c9cc8e4c96e9fa2ce6174f396ee4127a7e476d9cd3f033bc221d8192f82edda7ed8e66e824eb39774eda7805ee3a5dc579e94b252394b7cdd3b497d991ad04574f296ed4d199167b577c7dc459ba8eed9ca1541bc99df475be398830215a594b3588a6382a8b53a51ca4a676fee8b56e06b0d497c02770ef473daa79a23a090b9fed2c0d7703bc44f7db76a7a7dc6e9de9b6788994c2f28a06798f277a1f4f15f0d5b8062ba79dca727c97c3bc9a8eef59e44bd6e66ed2d6e1fd99471cb621efadcc288eecc8d6b71b162c765267249957efee2b1adaa174f41fdd9))))))
(pk 9 29 0x1f4043dfe8fb3eb59a0f2680e56d51dc946ef54f90f98ba46b2e9f7647d7ddb88ffa01def65bb7a290b5857ab9d366fee9f68e01dee4d9b19df6dd0977ed48e3f8a46ef58afdf4d748db98692386bcb35586c9975a1b224d095ef3e710228e892bb2bc64c37374ace57d7b926711837bf914b0bce0e7214fb74ad67e4fd6e8f658881a3dbccd5683c65471ee3707c98e29bbf4f03b534954a393f15e4abf338c299e9b12c5c675ee85cb52229cb3af977cdbb229ad1c7b2d536caa1715834b2c32cae8e22bc99ee9fdb0f638d94aaf3b3c97c85596dd37488714701c8f120adf9976e9e06724e89baa024ed67985d635ba4b12348fe458eec9864126ac3e389e48e87e7cb2fb0779f7d07afeb4fa2cf6cae887cac3f8542e9abf894f0d6f726ee80c51168abee3a6659a7)))))))
(br 155
(br 166
(pk 9 23 0x3c9e59f0e14c25bbfb9ef121f48c40a6dfe823953b54b59ee2fe56e87b59bb1ed9f2c2bf94973384cc22f659b6f20615774b44df28059f76ff1699cc2a41281813080557ac01fa194365a019b1339ecb32e4f94374d11ecf5877f2465d8a73cdb75996eb6794c0e9f2e99df5a2f25dbac06fadd72d92edd73408b9e45d81e51e6c9ca47963b8abd607688040ceb532123df8b3ca8718eec9ffa679d2c7fe2edfec6ba1f7ded5b2e52eb255aaa238b5f90718c2df27ae4bdcf3ba33ffc472659bf09b9f67f48c48eb260d7fe4f7b39efdde333c43e7857e4e9e34af7afdba524bb082f6aa4d4a682f7625ff0bcef05d325d8171f5a782a30bc9748e9edd2c999ee03b50676a69a97d834d8bca69f2ca7e1dfe36c8c79b5c91d2db0e712fd2d4ab05965f92b8d92824365839cc49b4f4b3ef296f2ec419f8717bcb2cb593e461dd099ebb2e88ffc9f7f99777ca6650ecbbf3c8bd7ebb33a7884cb01dd8bf74cf4fbe87acb33b954c4d64cf93df57e235da08eedd4713c3b2791d34b1f2057bcba3bbe8cd7eff071ba66534381ed42f21118468eb5759bd3eff7dd1ab)
(br 167
(pk 8 30 0x1d2fb0e019f2ac111b45fe42475971d2637291f54cc41dfc6034a9b044ab04fd9ed65c0a55c2bb12ca1bfc97b50070b4e61486cbc9157d29a4875a94a7db65a84184c38c7a5f7c841b0655157b10a2046b8eefdb75aa134a8c4e9b1c874b82d70f832bdaadd5a95426db1b69a41854c856bd2c18ec0e491894acb914f08b2cdb2245e848d6ff53b27ef9c223d89955fb4ab55d8bfd924b90cf704f87e90555b0660c4fab116d80c39ce953a6d2a617188b2c1ce2782b074f4014f9788c2a69db8722301b250474e17ea6c4a4f3ded583f790ebbbf)
(br 173
(pk 5 15 0x1ef4afa4b9b6bf3959c448ef27d9554e6343992f7)
(br 115
(pk 8 32 0x7bdd67b897e953b25c77d10eca14abc4b9484d922b53d3ec5c62db26b385cf7028c4b58ac712bfdec953d3edba5de321f8e4706db1a90d9c66dc38e2239f3de05cdcdd7b80bb11dd2e57a5592fd8ad54cf0baa50ecf53d718e22b6d90694552bdc6f60a45cb54f4cfbb7edf4567d5d23d598d469f1a641dfc629719695eab823ecdb42584151b75667f1906656e8ca32f63ef1d8e7bd95e1773d29ee851b6719f669e35c286d928eebd1ac9915f8c56c93dbb130c0df785faa17abc15825d7ec5af742d553080eb121239ef6a292eca529bbc65786e46abeb0141d979763762c15130e3ec6c30e1d6b0834f95ee33dc0a89872383becda790f96bf)
(br 172
(br 127
(pk 6 20 0x3ff3c955e090f3eb530682b5309599e8b339d8a38ae5ebbc5d23ea88ea457892ef74876ebdcfa2b3dd7e0e5d9190e6736d6ae96e9090f048e5a1873d54294a174fa257e2feb)
(br 145
(pk 8 27 0x1eecf87037069b17908e2c9ad1b8e3fa93e91d318ad57eb264b3cac2347377ac57b3d364ba39c7171a926d9c4a5792e5a19eae4c8bc2e7688f0652b241241807742631648b474c6df5dd82b24a6a4c6e8529593de9316ad51d7e23dd99fd21afbac64fa4c31232fd6b3a5756a9a23ba41bcf11dd8eb2fb2129181d5af72fc9b65761b21dd0a6b5bb0e44cf2aaf4af7fb0ae93d405ecb7f78b423b2910d81a33aead5d6b2362b261937b6ad11ee9f564f55756cdc1)
(pk 8 26 0x9f7f8550e0a2d114d188bc063c9cfbed2dfde298368f9eb27b976ba29936df7459b7174a4db392e7f8ce9a4a5d71aef3c92b23133cdc1b578b4a405eb2c9970e3879f5321c4a562e0be1d3446bb035fb1885cbab2522e243ee8179fad25c8e53b7fa75df82a6ea533a6c59bb47377ed1e9a7c18f4adca64d7e1bc393e0d25db6065d5ac5a6cafeb78818ee910d49b4d217e7a99e2ce944a6b8eb4a1ce6324dd2255915a39d674d0931b6c4afb042b6eec5ab731b8e7b8c53e2b25c1424f59062b7622d424c69b25c2bef005eb1ddd8b88f835fab86e8fbcf9371c3857349ace22151b9b6bf292383830ec90603fd2cb3967ac84bc42b5845eefd91ed416f0e57bf6557499df7f57e6d8885b6be7)))
(pk 6 19 0xb3ca2f7dfd20426235f955cb0546594cb8e20984aa1517a4c09eea39f327fc12ad69f02397f98447ac72b38f75db0623d29723a9c728163))))))
(br 166
(br 167
(br 134
(pk 7 21 0xe92b1c4192379fd0ad3f75773744d3e0ae3584b20a0dc192644a47b33484716881ce316b24264f31518f392462471590ecb47c9d0db9a9b01b06e6738d2b61c872c4389999e400a1c68072c9e3bb8d1f653eb1d37be306831a3a0c8e20ec793c6bcdfbc17c6b56dc59c1a6d046e5d1c404848e33bf3c93745ef6fbb6bb9165d210291c9f6a424833e2133ab)
(br 197
(pk 9 26 0x106af07390a06ae343d9748a42f51d2cb5a3c94bb37035f26496b1ac6e8fdf2fd34ac7659d2865f988aa2d6ab74b581aafb8c56390a61719d1e4e81a994320c6341974ff8188653c1df3f41cebb9ee0bfcaa8aa6b10a262b0c6eca68750d486db0b5b557e3a3121d9b7033ef398857bcdd18c696b1eedb578afb70322637d2f49cd0c393a4ff92313c8e533088f1e23e7cb5b8c5dec2025aa1d55219094345befe91b61ce0e63f9cd8ff2490a6b16bf6da3431b70cd3e77219f6d3d3e8dd7fef17d5852019b645e29d16f99266e6ab00b93fe20cc4b36396b7bc5ad0ed44796b9f6e93e4636fc9bf46bf2aeec23012196b47917db28d1cf7aa9e51add559780b6a5db74dde34f9ef46ad6e9732188e45a6c7bf7645ba343db3771774f916438f5d8db555ba343d1affc8f1dc75e56ae921e4c1)
(pk 9 27 0x3aa31189be6c80666b77bcb31a74b9b09669629e6a3974a768834dd824dab2ca8c8ef21353dd8034e52bb96b118f4130eedd1d02477da36d54f2065974ffbc35b8ce98fc1856529708da216b6d8e83aee6cbb28f46fc8f827f75d17604fb63c1ce550196f837ec976fb2486e65394f340fab3e918a626476f977e634030988d1e745ad56df73219491ed409b6fde08e233bd2bb59739b18446bba8f23bfbc13e8321579dc718aadbe8f56974b21e55aed08e93cb20e47bf57b28b589774b2db238876e330cf442e31e3ccd064e8b7dd1d2d6461d1316b60cc25579bb11a139f4f135764f3af2b3365dc12cb45046b27da968ca592d47b257e4f5de19d5ad474c2328111a6d07fca59e4df22c858d29d9872151832aba714cdc53558348d525979619288dab9f2ed576e749d26f94f8ee05db29934adc857703495cd4661a4d7626468c3ab332683fde5d83d35568e19bde6d93dbf367f7822cadde51ce612390ee8a63c0ff78066c7744e65bef8324a9b411d27aaffc2501e1c3c85e4b5885b25dd164f7f98647b52f)))
(br 171
(br 172
(pk 8 27 0x8e9a94db5567bd4b5a5c063e7a14cfc912ff6b1ec974d2cb06447e50af4a4bfbcff7d9324c97bf3c92e231309ff2aae5523dff72c80bf62b1fc2d23aedfddd2522a609e312ee5499494dc67b5fa35185d2eb4cb989f119162609a3b95fdd76b2762f24bb9832617d7d89738f9bd9c70ae6aca50b59235aee0c3cc3d973257ec8e136981df7bd9fe67cd1ec6fe47a61b9ad7e0641cbb4a2fb3f66db8ca6bbd4f5831e99ef98f7979842f57b4c47e5116e7a231363)
(pk 8 24 0x3ad2a68553e24def634b83261bd6fb299a63efa5caa3009767b7499eca8d277e421eecb8e3aa3065ca74cdff1551c5d81215191c4cf7aed6b395d6a47d6f908d7659eeeb0e3bb6365d9bf18cfa972cf4851c83eea7aebcf01231bdea7a024db5fe65d2d513e9ac6260169f317728d7fffccc2f2470126aab0d8f07f18f3cb59ee4f8ccfb73410231a395487131af24fba21d3dc33abd4f4f7498ebedd6f241e5135cac6e6f2ebd11f7d23299737245798d92df75ad60763f90a8d5e9bfdc1d6fb19bf268e147db239858c06026c46b898aa09e8c788f75a50cb7e1923bf6f52ef7d873990d755032bf6760ceb23ba577afbb06f5fa33c32c61d19a869d25fabcf7286f316b52ce3ffb620672c31a977dd8b65f97b23))
(br 179
(br 172
(pk 8 26 0x1e47df192855db7a87de78b8c39fea4f284fa62dd3c855fe5e43a6879e6d4ff1f7351c2f6db16e3ab5ccc68df2424a7f879e51c42c5834520ffadd097f2f719c85fe4add7d5d07f3ebc8397123c948f6b561839f75ba4855a91fc9e980d18d4dd82fe4e72385eb3d215d93e8b1338e4fcd177c84c76dd5d91ce3c7919e5a6357cbfd0e236cf4d59a307e7a4f2c61f7ab9e32e6ab3c1a735787daaf58f6848773155ed8407cec5cdfb9a4a267c38afdd17474dc37e91ac2f3b69d9)
(br 177
(pk 6 15 0x1074e4585e8e4ad11da8c66ab35cbb214f63b1e8d5bbf521909ef6443abdd3748cdd13375840fcf)
(pk 9 28 0xe908cca2f56847fe0f426a58c0ea3156c6a32133cbd77e49aec5462f5da1d54f26b8271e47aaf74eb7db203486d4593b03a69eec1a8c3be59ecb5a936b45e186473e7dffd12964fd9210a948d747bfc392f5a81d468e65b4c3300ec19de8d1cd58ecb59a3349b0e5d1ea9b1f3e26ba4ef118edd890c3d1c956c8bbf07c62afec06556e972c79998d1e987a469c90d2884665d90cce4318d7934ccfb5439ac25d547a6137da36dba4bb32b590d831fc4392e523391c63571e17f4a8c3d2347fff154551cb066b7fddbd8f221fc98352ff1b3cbb52b591d464f9d897551abe63cff27d6b1d9eebbab3a57452ff9dd7b3fd8e9c0ff6a390997421fbf74ad552ac327d8d6a7591d51877a5d61e08cdd31358667287286bf6fb5345e35d77b063bcaacb7f90e0be83ee1e92ea7cf5a85dd6df1b7b3d1b71ae3234fadb1fcf625ff65d9c8c6f7658b3ddd2ad3495d6b5f21670657bed797abf6428fe8d25d991c98754633d312b3c0f69d6b411de0f30b2daaebe93de30e793eb58999e8d60cdb347a4b3d1e99ed96463184c13b57936cf6d5bbc30677a681f7b5bbbeb75e4fa46a709c7f3)))
(br 173
(pk 9 26 0x4bb19f613759369dfdce5c18476e75b940a08862d7922d76efd84d77bd4ff0269894862f6315eb725f740de7a0b7404469f7490d7e6709b7df61c2367f903fff248ef57976d65c048ec636ac6bf625ceea71de130ee634318c8c09b0812d72c2330c5e8723bcee81711ed56eec7746323d1abe61984b642899404cf8258ff6b2388ccba7a11bdc60c8f652ef212d3f599e236ed5f315e27760ceac67999040b54970f5d2ba00fdb259073ac6fee9ef679807fc57ad665dde03d128f3bb196691d0e67b269aad86d390556c613135cc5cc602dd37ed47597e4637fe88afec5d2df7bc9936ca6877ec723bac710d2fd0c7f12dbbac23eeaedbe025ff5672aec1fd777ecb75811962ffdcabcf18c4cfad101213c91e58cff4fd5ad647c639f189bf46e5bd97dbb12bd461353894c657b2f44e6cb673fc54df5947079090bb25cab7538081cffbf6e9753482cf6eb7c5eb118f2da356f219)
(br 188
(pk 0 0 0x0)
(pk 9 30 0x15653214862d671b3eadeb92cb1de04c9a3bf3eadfe12e462f7aacbab5e47443e37b8f38cfaf233ab020aa3580a4d0cba4a3a3d5571f63bdb2cfb820d7c6432ab2c8f6471ad683760a5ef308772349bd8083e3c8f9a1ccd4461b2fb592ecb7ec7636df6bbe603955a639b08d65258fc6cb7f94bf7ef5011cdb630f62e925c851ac7a602f69e7f957e4b5a8dcda2070669c8f157c672b24f1acaa02c5bf66da9d971a19ed52511579df48d5e2932355e2bcfbf51890d07993235813da6bb4995efb9e84bb66514f8992b5877cc94d7fcc6b6eb458465e5187acc9733284c6b539c9054ef61774e4b8ddcc7a1fc1fce4f753d013ba728347726a1b2235f4d646118d7560d7ca7d810b34e47689c936ac3f88f1aaf0f4c03ba35c1374fb6f907ebfbbf64c92738d6863d898a7391af3ca36e91a6b61004f6c344682f530d9eb057c1679adea429f6ed35562f7306bb242a3dd30ad623984699ad1a3d47f53d1e9afba37987a7ba4f89a7f18f6ad2ce0d9e60fe839ddd126df9ba8e718d63f8465d297ef99cc850e7750c4f918988e27d96989472cd27d95f95bfe5fd18c3260a7d0117847bad12b51eac6107a864fd5b3d2649ff9a6e704b34e19b7))))))
(br 188
(pk 0 0 0x0)
(br 89
(pk 0 0 0x0)
(br 167
(pk 9 27 0x8ced819da7b5de2d3c97a6c9e3a27b7528e6af76551ec948f743d22d142abb14b235ac77109b8e8f77eb512f913fa45acacdd43018bec946f26b0897be635b242622e97dba2d468af1457edd38ddab59730cc4cb34e2b2aa8c744604b271de4c5918e8dc524ae91dc5645d915e07ba9b08c6604525fa22fd06b9c0a5339e97e47be0376c2aab08c0b1229ad12d18a4bc4bf484352535b9597e17d5f91df38a62ef551ae02db30a4bfd66453c916b2b13c46356e793a358069da2011319a8e7ca737c66a7a09b6d3649294241160e5ea6b7fa1500ce9ceb4a70f5dcfa6e2232df8addf76c7a2cfd26efc0b763d8279d07118546fd22d627e446f31b641a9b740f05539c8255a3af2374a1094197a242ffa02f95dafeaca7215d244d58d6d56484c4577b587)
(pk 8 33 0x1e40765f4ed17856ec8b4af31c955129f17a55b2ce70d909858680d45edd8ec956b43e2e2c36295a55308100838779ae43a645dad6a7358b5f58b5898e6420235c0eaefaf22f568b8b0d22c9944a7f2408ab9e57ea457420215ea6c8fe5d3982a6b16835f2913978c1c57ed855372b15ee950d5d894db028e8db7d832f2e575b259643df90a13ece44d7aa3c928f4c0418ee36d8894cbfe9614f68864bb40a3b3dddb448487b24594a255a6639c3a7c74b3ca1127f999e24c273eb27d121b30bac6b20c26949f424ed73f27325bb2ecbd5ac0c4f4271d145a3590e8919cc23e5a3))))))))))
(br 140
(br 121
(br 127
(br 108
(br 52
(pk 8 27 0xed5306f5e60b16e3203b692c4b9ca1f46accc662c8503db484a6372503fa346bcf6e90cb42fb30287798939c60be52243fb25ee3dc1e92cc2b322118241eb1c621965f3caf189694c82da4ecb394fa84c22146a4b859cbd209f8f2413948c4db2dc58da2d05c651e729109fac42e57d8a647e7baf99dc27178ac0aa581ca642eda6bed74a246e4a0b6f0b5398dbae97346b2445d6f3a2429eb02a1dccce56071483e05a11dacdcf736817f425275305aa4c4376f7b03fb681374da6d92ec19d64ecf1698dea2997acc337d490ac9284fa4b0399c633f224b642a72e8ca63a58a512e7db038afb327e5e62cc49aa62250a68bd1ea737fd00e5ec19b8af36a7e82e68f02292da240d4d298dd0ee47ba242d9ab347c5)
(br 62
(pk 9 29 0x6f89e8676663039066736bce8702d94fa19a59f9b6414d40c4d5b6ee092ca226dc103ee2fb78ce21a33afc1f1585aa42b4a37086ef80ff3d0ee9b9e29d0af5eb272683412cff7403fba4ecf4d4ddbd37c5f2e72f269b897e8cd09dc9db40614512cb0bebbd993ecc7eee95e92e658b4dbba0beb39512f1a226eb7877cd5049a526315af5be448be9a95cde8331c2759d38f4f50be1282cda0be0687824de5209dd36d66cc81a43e3d19ccac5a68926e6f8381a16b3d48cc9c0f49ca5ef2b85f379f69ab969c7f05f75a6a0ff4e956eb540e63169b534dfcd14268f5eb5a826d5996c17c9e967cee49a3315924a45e57138c2c188632e94b887cc35e783f89cba3752d097379d359f1a49a0e4deb3ecfc967d09eb4bbadae40e6719ee995de720bae2427418dc44d2d2827ebe553)
(pk 8 26 0x192083b92e5b40acd3ee2f7da6ec641f71b70d678a58cd3ee2f93f8259a2ae45e06ab66a2b8febb9041fd6772dd3ddd260e7e87225b49a85f67e7385abbba492076eab45ee508c64f76799d4966571b6ee162ee07e738afaa4b1382f259392976b486913d03a353e13eeb24f6ba6f3807ca0949cb67e2ee5eda1496889b48be78c84ee54fdd26d6e929dafad12b90da030965ac58f6970660f55146179c979e8969ce8912dc81c74cceeb5d3650bc13ddd275cb289ed7336b1981a8f1b1c91b15d4aa6a25b54dd898246962cf3a0901dab0e8f250964e67bd99445e8f4fbe9b44b8c896e42c52c9c3f9b58ccbacca554eb964a240e8abbb78eb12ee99dfb18afe7ee54640cd)))
(br 96
(pk 8 31 0x15a3dc5c3bfd298c49205be37892f57597cb92f27dc5ac3566544ce0551807d4c0a10dc878e51eb62d909241ee517a55cd46778f3fd52012bc13cf1915d299a61cb92da0951078bcdd8c8d674ae62a3d0e10a05d20182a7a8fe738f79500d385b0287456651eda44f351b79d79e0b23494d1a89678b6da8f1b8daae3687ac71b5b633e58da9fc3bac44e96f226e4f544f30775d21e7e024dacae5c8fe226d8bd31c2704574a9e02d08bca42e53198dc05b93989edd1bc1290dc3c8519fa079a212919a968721494daad4110a3c5e530bcdd962a30e52177ec0f344ff533d2433248c43dd64647ab327)
(br 84
(br 113
(pk 6 15 0x66959cc71254c43f1f7382fac4b99f98602ab972f702d12da60d7bdb22492eda910cd2693884ae4b)
(br 92
(pk 4 11 0xae0515d74278f5694d7779ca45461c0e89)
(pk 9 32 0x11e2199dcdd62fa7e9ab7c6bcf73410be396594c9267158c5744ac15440a7d52108be2a2cc5f6f1b9197b805828f18855fb2a2526db92cc00cdbf4768b4d4bc3ce52cd7573141bb7de74fc3f99d09ee2f4640aae1163fd68ed8bab406152910878edd61dec36650efd92c2e87781ae41617cce64f2a3d0885968cb323d968442569679e82cb66929f6c438b0a8b8a5a13710897c1de0aa217988bbbe0aa902830d75161e4e1b68b0c3db4fc264fbb34a6a7b8df92bb9b59f0ee912de756a2a8c0ac586e050a92e8f64a8c1ea5a6acd2842f52598e22f574a03d3f3ddb17ede7729061ce673fa87338be21db15cab85f1e040b12c1c6d5694de724c48424b3324358912a6069196f0bee509fa292f3213063a6a026deb0daa71a2324b034112e2f12c06fa9862d0be824372718618b92cf682f51ae076a917246b20813540ceb169ee079537e588cf5a6abd64a345a13728d70141394ac125c28b327db2d1a1336dc6495dccead51814a5be0f7311168edca1aede297b8970e1061d84843bd865c8bedf2c4de39035d6161745e76b29ef6cce25420694ceecb27dd9a49c6d29e93ba5cc82de17cf6a2a8c0426498f5b)))
(pk 8 27 0x19eb10295a728f43eb600f8ee32175b1551b165d0285486cb3dd144649602dca7ea337b6c8cc782bcf401f3ef82e8a6359b7d1e026d37f32e44b03232c3174bdf547b8c052a6d734501a7ea5e7a1571d62a029facd9eb90358b79d04c40a919b34fcaea307014d5728a45a0a98820b012671ae4947a96e7a842a6f18b7c4e5317cd05c18a7acc927b56d5a24855160e56c162f3da032a261909da8c24ad8ad1e06ab485479a4179a91f15343c078081f3da8f6facd6ccebba6a905c268f4880cbb96db5043d3f1090f4fc9cde4fc082e2a07d1a966702c38214167854063b579f83c79d5d06e4170b298828f0be529378bcb71212c5e2b8c5ee459512959a24dc5dd9e0af51d2e66d42d881a743546da894de753931e250facd285f7d))))
(br 94
(pk 6 20 0x79178e9dbd4f715986418633e8f36a1f5dced0be254f9ee18ad81cba4f4fcda3a036f1bd5c2ea97280c2ef3f6c844b)
(br 84
(br 181
(pk 0 0 0x0)
(br 182
(pk 4 14 0xcae6c94d874fae4a4b68e77972afc844b)
(br 104
(pk 2 1 0x14bc9)
(br 60
(pk 4 14 0x8b6485f4a31519625729906072f30c765b)
(br 96
(pk 5 16 0x9a598107b6bde0efce782c7dc453407d3ee8d7282dcc4f0ea3)
(br 77
(pk 6 19 0x21c5e9b2f7d0283deee53ead948f77225e65733a8c76bd0be3b63b9e5359f978de0572670ef993ee9a071326ac988b6e64b)
(pk 9 32 0x9be90f7e90be8db282a31345edf7b1df92b8ea7e6d018656fb173432b625e618d8e690aa1f51accb69420b7b08f7eac59860aee6d65d7485ef68158247b072da2c03a2fde3096d3ee36a499d5a1de8c1b4bd17e4b35dcce4b64a73b349d9caae648f69fa2d1ebd3ecf3360b46bde1372a5c0fe821dfd739cb6170abdef2cf9f9ef2d4686c4bcb6739dee26410327fca5703eb42f8119413271b6cdcbcc27325bdfb4a8bce62664816fb9669befa4b872080566cf0284d46574d27dd642fb9817ca2cc5eda17dbea333a684dcd8435dee3624b05eda820564a8fc825cfc02da3b7d72b7c0a130beb70e533504e263b2ea3222822d94ac8544ca95e46ee5396ee5b29bea8c02765f0e3d9ee9a808056ef4139792c6559de985d4957060f32611129b330dca8d56b7ccf0ee60b4fdcf7795c95c4b768ca3dc8b7d3f175f8b24b0d64ee55c80cded93417d7722ccead74af535164892c23ca7b96c05e0db40e20b789e7e05a7fea27edf370e26a7abdc2f81f13a0a6e1dcc0adf5cf914842c38a9293675be4ffe95c139a14565ef72b985f5c815f997)))))))
(br 117
(br 108
(pk 8 25 0x25a6a0b26b344e5a63308eec93d80f7c2782b3239d4f489b40f8edf32080c772232b689c650f69c0b117b03ff4bbcbaa5a9d6632e63308e477038284e4bcd813b6a551a9b2b90e088aeee6a7aa7796f19e4fca26a4d7d48a6dee3789a45a4b59c508a0b9a6cde3bbc9844e2f95dbc92633b4a5bec90a2f785ccec18e4fb5eb95059e037371a68617b9b66c08298adbdcb35e70be270396c00b6b532f1bf167bfc87716962e511490094deeb3088b8973f)
(pk 9 32 0x83b7bb99ed0f1394a96ed948387a8aedb7d35bacf731512762c616f01c099415370b9360d980eed2ee014f17c2bbceed85c6e8a8217c17d942b66bd3b4bac31b6b49a0a3dd66ad029b534e61e94cefa1783cdfb30b854a56c0f0be051d9165b4d01d74b3719bc9d168c3b46d9a6ef3b165dd289d5a618ac4f172d9242fbecfc6f278ed3f4d0b83ce3588139a0427dddef3dc54ce4d3a52f9a8fc934571d810b8de3b5b69066e491d02f056c017190cb14245a41a9c9736d1ade22df0bfd518959c8232e6d0b05ede4e3b444764fe089e161fd5aa3cf268924ea449e6018a51a082c3ca5827ac70192e279f9bb7c1f0bd49bef7369be2a0f6856fc6a672c74a9865276a6a480a497bdbeade3124ed56a7e5a4d14b79242c27b68142a3a0f46b7ca4ec49e6368ba8d17c8de20b7ab49dcaf5598086d4fbbddcd463d9f16c039db7cce5d115dd31d3d469a9289f340afa8a4b))
(pk 9 37 0x753e67257d034564207854263b3b48481c76328d237250a8c5d2436583cda13792702d1911217336ae407f2894c6ed2c824d89b5ac8c456537b492768ee7c275684f644476bba9e6c592709db40e69db4193c5366de3782d6f9a4f83810db1da0fb165314c9d4f4b286984064229b293cb377967b6e579c2e2d2517ed673f27d5a45b0c9b4659bdc9f2121c47613d1d925bf4b9f36b51916038e20d2c5771bd07e55a13b0c53db13dee0b95acd8b15a312759b7cdaa74fd90073899c4ee1a9166e22a356bad66bbbb66562c923129b942f3f0ad4793ca6a79f6696f3dae6eb0358367b9429cfa9c4ec90ad3d771c79e994ce4976c2ff484bc296ad286d90b4013ba4f7b9f79c2f354673db33eaca511bd3f225936bce4920c763133bea8c845617ed80efb7aafd7aba1d94bb201a74faf56cf29a6d02e0cd452c859e529fcd3681d1efd85c1ea3569864180ced00ec90592bb8853d7aa7368e261a519d677e257bab8b64b0427b6036505bde45f2685752eb3ec2f9b53d9e25c5)))))
(br 101
(br 161
(br 127
(pk 9 28 0x19e5d5994b6ca7f4334a1dc97a476a34495ccf9a13c691ebf78e2517cd56e74bfc092791a466cb1136adc5e0729a684f15adfea0a9f3cae4951cf8727b8bc56336f89df4baff2c92d1a40e3b4fa8c3d2319ea70c819578192336adccf2242849ee8c8b884c78a312c266d254be791a72c4bf48722481d2e3332e6bc64263256ae9a31c0a3b2781c8f38dc86b2bd9eb112433cf53108853cad52499f0bbbe2f4f8ad5a07299290d9096067c68d24b22c26a364e7dbad83bdf5990a695cc1a536d122d998a65bfa9f2349caf6f146c9cf13adcf710612aeccf543527b9e9bc4b6cf4af3fc7ac59961ceb2638ee6a6d60452a7ccf4f535b9628d3f422845b15e448c2b047ea354d1ecb24b792acb75b571615e662bc892e36e793dcf43d8706b97ab8a62327b2ee41f0b94699a91a7fdd6578273b24236193fa53477115b89d0f7e24be95115b7dc7234c4aee4f9996eb6248b8af27dc807ee43bf1c791fef23e6a6f8cd358705ebb9752a8b0cd6c853e17cd4d4cfbb7c0e465defbb7f9)
(pk 9 27 0xcd649e388ac467cbec971bc891e13110cae486228f13595bc0a8929cfb8ef385c6da5fa27fc889d38dbe3b59a242e388892e0e4f928ebc2522ff0b89d49fe0489f36ffad9345e171c40e22b73ec0496eee0bdbc51b78960f63ffcb79a89adef23f85cf33e22d28db0269c6d96ef42df18892f7e6f831b7899c69fe4ae37cd5e91a9762c6da7295f8259ac69108ff85ddb5eff28611389356bd9643112dbec37a59b1f76e178723cda7f93e1cebb7792fc3236a53aef519538afd41304d3d72255be7c4e5d110ba6a43ab8fbff3cf59c77a4b89a4e8ffa522ba502e4b1122c4b0536419bec87625bc80ede61b1607d12fa4ab62c5122dc795c05f2194e30e172526a05b216ce2b903b3dfe33592218ccfeb691e7d5225c88e8149a9c42703e773eac4230eb779bf23))
(br 166
(br 143
(pk 7 20 0xc24b31a3d466fbebfd66136f3fd1621a8fac6f9b13e766f0ec4d676e5ba6cb69f66dffc92c58ad1e53097f4b36d028dfbe3b174eccd0d935067c9f7fe690625d3b8e4179be44d47998ec6e1b057fd3e84f21fdf6b75aafb591a9f613479bd3eacb70b95764de36c32374da9)
(br 71
(pk 9 28 0x3bc875bafd1a9f759cf4c4192539fd02fe7b3477a8cd8b288adc722c47e4e38ed669f03eb70be7b9ff46f2dac066685d264afa17c47ba19a10ed8626827ffaab4ba4d189befbfe03e4675b9cf9d61acaf74f1a7805f2bf9b24d361927d2936e5f63ff98924642c58324ab3439bec877398716f0bd863136246427dae7b34e75a7a8384642a3ff20818ff73fa4a155bbf64d209cef50de0c59b786493718d73610a97176d2fc850e09dbaca91167198c856645fa8edbafb43b0773d39a7bc8fbcf67dfb5689eff388562f95b041c99ac8bc769f23bbefd5e5217099660fa3d8b5dc76537dacbdace4f71590a7c9e87039bbe4fa2304fca09b5aee5e7d7927a36bfd642ebac31fe462f43847e42efd9f4e243344d331bab0a3ff73d319cc1cf2de61b28e0deab30be5da7)
(pk 8 27 0x27eef27fdff337929f4f33f5643d98da79cbe1dd99189fbaee2b03a1fd5cf5366f7ed7e23b2328e5f03ae948873301d0ef2559db7d4607c0d109459594cee559bffcff9f11806ff87647f41d60e6d4594cdaeac46c5b7d0f648d759be537fb7a79460cae462379b9f61b759d11694eb5937ae549783b36b758ac26772788c4f9f6f957f5647b7fc87536e1bcbe9c1da7c66eb410b666463174f5fb2494fd7fe279ea2f8d6a729db44b414fdd74364f8cc76b35dd3f722d0847ba5bc38a6430656e578c40eb93dcef234071752485c7e6a77f71b50d07cd592ac8bfd73d6586d360c8dca6bba8dbe070ec1917294fdd6617ff80e82a35684be8f4dacd3f703e520519c38549f4ac5837f2b36f854ea4d7e79d3e1762cde0bfd75a6c0a4b6411d5ae90cd)))
(br 154
(pk 8 27 0x37919b4772694d49f37e1d564a5e11fa93e9b359ea3697d38b3958bbac946a7d15ea0c84605967d984ab229fb84c9557b9b18f30e6f9110ead96450329f8c539a956b6f38452956771940aaf19e82f53e0cfb5e956064d2390eec68af51d19467a565faad8526d4c6d97a929d354579c8d2b97dc94e15ea72fab7ab348de713d78c06422b451194db8222f265aa2b459b0f2af7f730ca88b781ab74f0062327b292c36d46fac2b796466bba8d120710f901d3d3571d5ae312c9f57ab1b737191b422014329c97568c7252bcc2b9118b8222bd95c6465b1b5722ea7467ac4a175cbac268aed)
(br 160
(pk 9 25 0xbe1cab179a73526b80e36118c88c8d96cd88c4578bd566b9b44917fd02ff895353fd6c9447a38ee7fe892ba4c7546bf6bcb6fd948ec950e055bc52acffe7ea3983f90c215ab38ced2afeb2477a28d6dd7f73ed9f7a7a820ba7b9addf6bf65bfda7a3105fed6a33ec176aadeac8b1a05e28f4ab4a558d85c53c328d8bcab1ec3910a25589feac2a28d64d57a35a293d8435c1f784d56e2e4417bbc9e8a76bf79e13cbf2c768b2dbab7f8c5e7253ed4f2320a38ffd32519289e5f0e45307566db3d0e38b8c5110c976793d26b718b8fdedb2a4d18365ff65f797a82f16e4a30196e7f8bb8c2a39455f8ac1718a905dda29afee4f5088b9b6da0aee69d048a173281bcf308c2acbe8ab2b62d9b421ab2ca7cdbe222b36de63211178cd4e4ba505c30df60e29c8c911701a5ffe0b83b175b8a2d8ed05c665179ed0a9486c5c59efa429e799a0ba6f1c1730c8ca629add2acf17d90bd28955c03bfabeb)
(br 80
(pk 6 22 0x6ef301814864acf5f70a29a8ac3d09e044cfabf0c8dd4612c3c121c7f7904dd67d8ad1afaf37227bcebf9a796d05fbd)
(pk 9 25 0x16c8b3bd599b75463b0ed5e09269ed785bb76ab3d46bd0a2dd0713ffc114f9b08efd1e12e0319a6e554630e0a3c4c063c1064971ba29ab3536c05c61fde5fdc950f4caa36e8eb98990c2282068f6f04f8d2579915ebfc857bc3fafc4f2d8ee9a88c8502bdeb351aadfe270e59a71973cb14126b1a11a982e84944bfd5906d96adaf2b826cb6da6c2336cca43225e81f71304c7bfe2ad05feb62bdbbcedc46add5e829afa956dd6ac515ed56e9ba826dbf6056bde72d369e10f9df846130104ffe3c33d27fcae034fd675ae70efeb16f3934a6de55f908929184674cd245b1a28462c4bc966c5b4f212847acd80c765ed79915a3444a63a3d47647c72ad74e3a79839a01119371e4f9f3acdaf24f4a4dc52c98bff4d928081daf3262bcd385e51ffb7936024f0ec8c4f9f29b1805e7ceca1cefc435654258365bce5b614953e2f38e4f1d92867a0656c53e318dbde711b6d48cb2c35151f243ab67dca67965538dcaeb2f38b3d657ff235046666f83814eb310160c76372b94de757b5e733a08ff88df59f7211d31c516ca6f38e23165a6acb5ee63a2358965f5485bab4a4f17b9))))))
(br 96
(br 161
(br 122
(pk 8 32 0x5c4aa5c0e5881a610f5ba5302a6899dbade4e58c9d2951935290f1e0ea5ef43aae07f414de52575a3d1a44089dced983be6dc79a585c66a320c0f825fe279caceb62d82e5ebeeff598ac325ca1dbc43b2bfd1e4187456b70f81912ecf643184c2f2b9b6ba68cf19d3b5341b4ab9376c8321737488968c056f7f937e4cfb9e474eeb31e064bdca23b5b6d035c5c4bca94d72cb595b318ee9a6517bfcde5779ab)
(pk 9 33 0x1bdf60c38ad9e8946416eed037e9e45c073a7d4a729494c926d5381cad461c104d6fd43e092f2b9746642d790e6f11e8725feb32a7dd4d9c69b37aac3ee31c6b5e9dadd4127a1dd082695725bf5f91f7775f1a5be1d96e55c9b4a64ba6d196657a5cd39ba8246f92fafb99c03eddfb5679659da193cebc7f16e5b89fea1d565372ee99ecd2c5e9d76e8f3b50e569381c9e99d827288de871133924a42eab299348acae4b88d356179630494458f97283b88f70d30ff483af3b10eb75595cee0fdcbaa76bd7b2b340adf60c381229a31efd56609ead968f4d8ea8c42de37c3ff86b5ead934e333934ce17f20de771fcce0fb92eed4d9097814ba5721f5e6bffc3e97add2b342e02484565759c6512098265ea4253ec642734aed7949bcc3012894a2328778cbfbfa8130bb8cedf2025ea6d25d666f448ac9bff070ca32adab64da251937908aca4b70f8974a9b59b6ba6545c77facc0a6515afb8ee25e3d35f69059e952b477179f69509906ff2e87f578ad0fe1357ae624cf6d0a8c663492a4bf4adc53e4cff403a2456675b4902f1fbe21f1709f288f5bcb1cf456653b37bfc930e067adb36bce5445e874a57ab4f))
(br 166
(br 122
(pk 9 27 0x464c59e8d3b5b7c92b6a58ac67177294cf687b673da1b729d75bfc8c8bc2e4dbc8ce8cac51e6f4b83acea652c2e2f519bb688f31521b8ec3af61352c836fa8e4c72a4cfc1df28494ca49e1aecc76b5b728ac2e369bb7e1c1bf919b8e826d6e8db4b05cac3b533da8f319862f7f86eac49988ea512b7cce49478621bd2d569f74fc0d0ff648c86274a4661702f6432374382e8cf92509edac311d0d94cecde871b8ccbe68ff25d24313dd8d43b130289e93c9f73da5347b7d34e9fe190170481937076752a3736a3825cf41943976cceb4da50ec3e064fb0df9ed906674a68752d65bd562527893e5fe939fb289a95bee3974764933aac2979a58157795ef5248bc66068b4dc622b0ec6c32988b572f23779ca6eb0286fa5a33be5fbb194b029d93c6673d46462ce19979d296416d70f98247704fcc78369d4d671bb8edf125b11781aebb23d4c6da4a7b464a492b2ab1894bdf0e969be132bced6a73a322d59e7a98e24b6bb30db9449e36dce3d9b8ed73f176ad6c1f)
(br 102
(pk 7 18 0x13f13eacb3175d6618c5353c3220d49cbe24a654f7880d3f5395133acdd26dfa23d6e8c1b4d619b72b56eccb2d363ab31999d460a097c193192a8cbccf33b9495f4670e7d32b788ca6d3dbe9a8f17bd4263336a1)
(br 172
(pk 8 21 0xe490d9944af35afa720252a130b8e7aca28d0bf9679b95bce68fd83b0c056d66518c807f25e21ffb58252a1509acc846ea40fdc6eb60edb62868bf3c6df59bc9bf7985733f15a7700e6729f27d9f9b592c3bad0f95a2f310dee4939b01c14318cfa93f0a8a95b31b748c8c471290245b071edbc2da9012154a2439d01fd5745d352b9736f8dc84de65464fb2b6685e26071d232824ac520cb9886e2fe467ac6b44917b0cf2cf8f09262150bc69d68f05c19b737c647a8b8ddf699457508639629679589fb2fca32367967b391cfca2de32a623283b3250ecce1759928546db78aca6493cb3d4b953f87ab)
(pk 9 33 0x3e9b4fa3a4b81afb5966a8ee826d3e9d25dbc39ad4a82edac032f3f76537e5267dbbdcc9e8c495990433686d826b4ad8d3f4b2ba396585e2e531b9e22dd56e7f49497659b42617f22b0db94fa74df41253a586b664842e1b18974a5aac5a4b9284c8fbf9539cccfdabbcef1be7436e5209558391956c98dff337ba0e2b7296de52c4dca9bdd188cc0d6510726f15b9fd78a4d375a52d776a21ac03e0a5217728b143bacf249b582e0ece378eeeb7ec0e1a5f6ac2d0ee8ca31d9696ca2e32efd7285c2a37a93cd58ad4e721339b86f9e7d37814a52a1519519729dcce2b1f7040eb1097a7e6026e6a5f467cb3cce7703a9c2b9903f73b5e588cf3d531ed19933ccd9d9869288ef6518f9aa301f7d378dac37d36cf1df0d417ed945eca8aef6d455ab26d60f407651793f6d7ba0f8b42f49198775d398bcd2dcde93028ef88a40ead0510a765559dadcf5092c55b4b23eebbd9441fb9560e6d65397b9cdf2795440b7ccd5d1bdce6c52c63dfa9d8e53b463968c2975af21b39fee69866d29bd54687f752c399e37a95b0c70e5bb3))))
(br 186
(pk 7 27 0x13c9fb189e9a38867e61e7e3b7ac6d43e7bde3a13e1f9421fccfdcaeb7bc754e260c93f67169ca56df38f9cd8040c74b7e1e2927463cc3926a62b2d9b62d02937cab2463b93687ff1b6dd1a67baeac7927bdc1ce1e88d0515ef6f)
(br 171
(pk 8 31 0x83728ea8d5a730ca750e46d78cb90fe460c8cb4bbc098262a3261bee4388c8965cad530f9e70a1e47b41fbb0498253cae4689161a40761a2df7519d29110bd4c03ef6530faf6e4f203df71b678099ac048d193b40ae30ec8ce92bd4ae41ae9894e2ad44a8d665b43e76815afb9213ca4846363da1cc715b46fc396dd608c39d7915074377b9188a6b3c3665030ee9cd7a4ffc494d1b423129c55aa35cef2ca27a99e549462503ca51a4c399c232b14f58ae3b72bd4c6b33cbb4b62b51a24ceeb0501f1149b5e5b3396692363cc3b9454f284e50310ffcfc222372846da15ef8dbaf27ea48772c100f9d3739668a7ac2bb90651243647f92bd8bde7c4870079bdc00bdf7426a367dded4e74c54d411282bde29865fef16f)
(pk 8 30 0x1b5e51a2203732adfe1dfd7895daf4d1d00d5617f252e3ee453648bba5c9b4fa2e1b29cfc575ca7f4e71f5e5be2d1885deaff2bd58b9f27687c56524a93596e8eb3983005bdef6e1f6ad67721b1d61add5bbc864432be32cf2e53fe53cd195aa5350526ab7d9f8e84cf5b211bdc4ff22b8f4b90fb80b9dee47211e52c44f7b885f54c74ec215ea5752f9ca4c445b233cb6cafb70081b99677aa710ee973823dd9ada5caae28217d02592b91af6e5ba1181b95195bb3d2e0ee2eacc86aee4f77aa1f11596e984728cb3f328f04b72463b461180924c31ca32cf2784fffac01b25b248bc76a31ee7d9b6e394cf39ecd2a3457fb9b6b8c5a52391187)))))
(br 91
(br 161
(br 127
(pk 9 37 0xcebb8772b329ee0c8e4bcae6f4116e3203e2cf335354240a232108ca56e17d0e535389de534b77e6662429abc5f05ba8d2b2e4c8e4c606b6a25621a6ea090ad065d9132984edb7632013d2f229c244b136ee191680d3b69a845bf2656489656f5963bade70c8b6c23ec9ca77e073b959cf39c7ca719ae19ea1246c64fb2fce542f6cf12de48d2d328af0673d6f11e44de42652bc33d034ae716bcf8b3b64d4b41ce798d15f762db0ac2c90b73c8d1158e0e76f3ddcb0e3b77753a5484f3d3d31b74f764b3d1937a120cbacaf6f643dab6b32c99485d23b1112d46b33955c82b138edca6611dbb3e6fced8e5b12cc258b0bbf9edc39ca872c93a26699887b2535d88c9e06909574a198459ffc2f5d8ed352a6db1679425d79c560b6c7ff5faccbb15afde7533fbc38220f772517)
(br 167
(pk 6 14 0x1663fca24aed7a6b4e3dc389b4e941df20cae48f82b74644cd78af1e9e439f69ffc599aff0394c8cf2b28ca08ead97246c1232823d1d3091)
(br 172
(pk 7 22 0x13495133951faf0e49c52f70b8b15b35eba1696c1f3b6294238a1de446bb2ee75662165bf3fde6324d9377e8d169f68c91eff13898ac8d7fc3877e5caba621a7f732e8724bfc1cc25d3cbeced21328af8c8cbfe68077b4d7d06b38bf7b478bc7b875726a5)
(br 177
(pk 6 17 0x106a645f44e2d79c530ca1d349c4b16c325781a42ff26953bacc6b113425f5832bd4a9eeccf188b281913a1db675c6453c389c39133efde15e45f4192c50e2e57)
(pk 9 36 0x72844e21c9c71de2f7a95d6488777e411dc1f0974611c29859e7b8fbf217e1ce35943b5eb97581f5b0aeeb67b5e457eff2ddd8fb43fbc872b164ae531ad9e9522948721e68477ef7bc832615c96d48592225c3bde43a91ae73d5d15847340d26ebdce708dd8e4edaecec28ddc4db3191648daf362bb15ae5190a243b2bfe3c1d91a3295133d7acdb7bc72c90b8d66333dda34bb75b5f05f4bba52373d12f2e921df664a19c6896e9f6e946bdced9390e8f21411323495c3208a925794684c4ec2719597f7210f99a3b56666394e5c67bbca1c8f43e14072b3b6b62da521b212dd90fe57223362bac84f1e875cba5365d8992a255bfe0b9cb0e3ad5c2e5b7d44df8bbe5251e8cffe5935c118d1b10d84834d84cbf0c867ff03e4add9a19f8d9ee92185c3dcafcc9cb7661229b05ee441f59ff460e4df92ee11827fd184584bb8fee94d937724df94d396121733230e51efa75d9794dc65ec9aac87a17c4e1125bc97e17d727dba40af7883b2cf4d89432592d1efc9e4963dd7225b38949eed19a7)))))
(br 166
(br 108
(br 127
(pk 7 20 0x4d9aad0c87a872dacc31ff5da137e7b538cbb3dca9ae3f6ccbe8c9dad4c5b371ef160698b2b134c5242307b349a496176c6611b2b780e035b8dc67e4168436dd8b37b3d5e84ed97e6662e69244b7f83243d600c5a4903f29956eff11a68b662290c863091b9bca6672f)
(pk 9 27 0x753728834933d6f0e79c93f44d6fe3bd49b7f4e43ad85f6662c542e423321eb4c6a72f6c2d4903e4a20cae5f60fe17cd293bc1fc3ef8f990ea5d60cae51e6f3b857924876f0de68974ead0a8ef1dd8b0b90958fb7190948bc8d55a156738cb7a71b832b92120abed9ca4dffe16e3392cc7c6fb2314e76e688c855bcd28b77facc67cca48312ca7672130857e55a3bc7711bae320eb237da1c3717d1e6f7ff39b3dffdc8d0b86d6c5918d71c9842f9b79719c70f34b64dff2e83b7e43d30b394a36ede77296d0e170703dbb7f8a9db8c88d074d748dbf78b6748df2de7f8de5387ad08c3d0ba1d9282f39e791db2303bf6ca665d9e66b8dfeadeb19f043d6e9066a9c0ead0c935ba5d2d90617f6d4ebb26f971c37378393454538c85f97c11c131fbb3215797eccdfe17b70c4c68d4659e739b196e437b729bacedc114d48ed81fbf665d6530b928bc8eccff37a17b))
(br 102
(pk 8 18 0x134b54e52333cca44ce7d61682806861ba9c5fa77a94fcd2afa419842f82b377da1c3723b739a8c471e7a9cc8ee43ef9827caf13c64ce70f3611b99462f949758329e32b70f5bd5a0a9bc6ff10bf3dd2434d836af2681c19438b546313a37a334e029b772170838d3d64694387a1ca19471a8cb07ca2146e87b77b0ba3717c31b319ab48c8dc2f835c74d250d8b684bb5223ab)
(pk 9 30 0x5585e298acdd6dce72566d993da2987cab38b8eb3538ef51a68a6fe6cdfcae772bac65d77188e21bf35b97f562da943e29acc3707cc74b248ac9b9a2fccf74d73b06b720c9258a3c65d56e3a6b28a7c4abc582b17de5bc12dbacc8e536b637a6ca62580d4b41bcae733b165e790b4dd722f7611e17332312f759b64fbd58e56d469a9b53c64312782fa98add6b737b8e1b79d199305f151cd1a47bf237d8ebb8140494beb1d31dddb95e70b855193a19272cc94c2f94a3d72132aced0aee5fd9a8c6f59ae464f333ae732655dc0da0ad9b87f06f7f463ad6fc9779a4d6d646106fb293dba4195cb8ef2050d8747f7285494855a073633666732ec86cc8becf0f49bf25b3cd3a3c5a27932b36f26d9ef274b79d07af261525d8d93454e51845f4dae737ab4a64d1762c2a5e16d36c235c360579334118c351232587)))
(br 171
(pk 9 34 0x3ac8a7b54eb0c90cbfe54783291e0c9e06a3c4c1b2b011ba26229506e048c0c5b0854cf375c5047fc271928d85e45b196ec522f59298ddef209452e91a9f615e5251ed0638827fe3dd682affa32efc97fe2590397fc72d9d38c653a46ac2bfcf6e3f1f360c0fbade546372e9f62f2949a12c596d1e4a2b23394ed292eefc2ab25db39c5bff11bac8dc8ed1d9ffdb425151ef11789e9ec96681308f8caf29b3c8d494134fc19861c5b05e01209e5597bee546051962805ec96ed0e03fdda2a25868a5f3168a3cabf74b2494f60ca0c671b004f7768bba7f9ae59f2d7d389e7ecf663788af98b6e5d7af47bb2132ec097536080153d6bb21c11524c88d3d76ad15e8c5613e528c53ba945b08efc77c8bb5bb90925bbd2978a542dddfa977db1ed3d147b791129298bdbb0e21dd22f225dabc56432fce47bccb95325eb750a3d96e325ea2e49e23b2ddc90e2603ccbb0d723030c1ac92476b9e64ad7dd96d140635cb9570144a334ef70cba8c2884de54e42815fe0c84f53a3263e657976f10c9d20adb6486b90b24c23702e15ef4d416f)
(br 160
(pk 8 30 0x4a90acf473b7593837ecaf46bb1499569457a378c1944ae4ff1e74a57d92b94c21abde8d3328587218af0301a57bc971498a6bf43a92feac197ff43e7f3199a5f1b6f50c7eb1289c82e1e83d871711c95e673bac36f10bf3c8833ffdd7644d218e37792900c28c39fe1fbb7798e7ff56f117c6be1c06fa932ed86a6b0a7d9b6f7b546b64b3c359cfc8191bfeaf05f2bc0686329c9f5764430d87449f62fbcf89ea7371e0dba221b2d0ca445ce7d659793cdda256c5b0c86ee3afd4b7f9d62e5babb701a223715e642ae349afc740abb0f45c59406871cbad565b51b5e1ac3dcf0d949aff25c90d260c9f6bd3298e50fea3b21d5e2871c2fcd9e1e95eeb031c0c5652ba765af7da7f9c86cae3702a4de4a63a36d0719)
(pk 8 24 0xdb6f47a328d60c759eff00777ca10c0c04a3cdb290c7e660c74c4c61507d237ee82f86429222d3185e065d55a334637a3d1916983e7e49ae48ddeb8a9a4245b15f994726d7be89effafccca98e8b2172994f30dd64a5c73a6209eb39f489e94694b605bb00d37d1fda4d5fe197985fbb3ffac6b826063c37d978a8c6e172560cb2d7bce8a6f41251c7816685e1d5dd94693190658ac70bf9b909a8cb7637e56e81afb4445f0d84d92ab7582ff94db7083b229828e9803ca72b284c366355dba8cabf51bc88b4e7e4068a79c94d7f9f6cf873982ee33280dc701c2facf30f51271c50aa4ce6446bdc8755d0ece39)))))
(br 102
(pk 0 0 0x0)
(br 192
(pk 0 0 0x0)
(br 182
(pk 0 0 0x0)
(br 161
(br 76
(pk 8 25 0x3a2329df88331e1c75df9d570afca0d0e99cbc2f2715e32b721dbc598ba327b6ac3a562ec5d6ced05f43a480f465d9975605379869b51a1fc89ac59da178752039769e30c748c5751aed9c0ab713a3213a1fc948d8466dc4be843bb6ad5fbce5bfabbcc8ee6f2790e8965a6cf4c990395c0dd7908266d2374938477a6559796705d645919f29fb88b119ae13db85f3556977575185611b2c48b32352d7861fd4d508ebf2bf2b86daf1d25846174a566896a84d2bdb11d581cdab66786d6e5451913542a536576bd126b20a6daf2ba2474465b6f33)
(br 114
(pk 6 21 0x1c35439bcba6c419279084c56a7248ccbb0502f0e0cae5c354654eb26f1594fd5ce016ed2aca2f39bd0f349b127db721d6c0e4dbf)
(br 108
(pk 8 22 0xbb3afcc2650648c678721eac35ee4ed93d59ba191584674ed789245e17f9c06f286b8eb8e1c3341fd38d5613b6b1175a325bb710ee3fd1795cab419d2f72db7891fbfd6513b58b75ae703a6a52b75dd69c71bc9c4f4412712ee98cced03b94ce41ab4b60a0bbe88c8b9f5245e4eca22b83948dbcf4175b0f7d7cb664d55c484b15db4232bd58a4d75d34384b2b0aeb54e0ba2cca2ed79cab5989d5aa715b28cceb32c4a521)
(pk 9 28 0xfabf28e1d4b5681576338b81b235b0b636ba05c337d872258bc5c649b31943243db82f670ba785f72329580cd9a3dc7034cee55196d1a55a19c5eec0abfab01c455652ecd0423fb349a326cc8d46a76e87aad5da6dbc8fed8e918ac92a743ee39da0537b757751975e70bd6c36b756807fe96dca0cadc3f86c929b664f4d632032c137625a1f029bc46a5aeea4ab664b6a58512e9da4927afc36dd5394a685e242f559b42f891386c2e054a0bee367a6c95e221c71b36147232a6385eec1920c8cbb08d94654ae3a967a8385178ddc5da7151176779668ac2f03d2ee0911ae610399466f3ae45dc7565d84bbbbb519151599da921862e06984db4799dd6e9065729a0ba503a9046da76aed351e11aec2fa32829af2afdc672f06456360ea6e1c1919e3efcb35d8da94140358b3699cbd0fd690e2f033763b4638e1edc55a1dc751bce33295dced4ade47c4ab84a52175744a323daeae737a5426f389c565b7d5ba1))))
(br 104
(pk 3 3 0xe519dbcd)
(br 108
(pk 9 34 0x39497154fcde8765b3d6e7b6d4466bb966ca0ee5fcf49ed75a52c152d46ade25b309db3a492b7eafc2e2cdc702d5a6cdead7d5fa90cb5652295b4a01d063ae519bce62558e33db2865fc4ab9f87a8cfd3e8dd0ebf0bbc58b67032e65bb6b97b6328197f729b0cb56e6b94d838466966d17fd03bb6876f9a2572924742ab7128eb165d871985c425b589ecd03958e6e3fd20d8b56928dc4bdb2d85c0e670688b3251ea70be52492dab45e25bb75602bb7f57e3a17eb21d4b0b81c4b239c15a5b38dbca41928c452c54a492177edc703d9ab4fa310aa968762cbce9469c64b730182f053676e7e6deb2965d1750636a0b8c833ddea638717ab42e4ac24d04bfa3761759ea2a1701f4a25adc125f9ecde3a2b62cda491bbd4f729569063a1abb9483937ac67171898be50a929c7b3174e7eed80cde6d189b6493b62e569789637f8b174b1edd982492fa520e81a9b3daeeaf19e3276b18b1abce7de5438dd7e2e8b919492338b9a4fc6e6c58b79d28daccc1d31b16d338653f3d8660f82f8b1b5f1cfa92536619aee3a25a2d443f85c92b61d1992536e3b97b636206aed66312f23)
(pk 9 29 0x1b2d91a6695b152b549b462e3bb52c2a8705fb30658b2f09f677e0ec6fb62ec6c2a0ccd841b165e563393c5e7452bba33b65b8be59cd8b7462b330e88dab876f13f7b4680c194dae5cd7eb737ab5d63151814570429158c830a943f31d99669007ccda0be2fab5cdd8ac676547814b99b0b9bb17d56b736b783bedc64173a330b777665ddf91f466e07607cca67bb12c710737a3217d5a0541188e8768c9b1b36b62d9a41a518dc0be1900f9ddfb6199d191759454b7ec9971ad9944b7990eb78df0f662df6c5b8f2ccbc5b30cec65249670ea35f8321716eacdeed83ade674fcfb3d8c51aab22cdcd64636b94922318c98376713f941955972a56e1701efd2615189bd051911cd2ccbb88cb6a7e035b9bc65dcdd2651651d09707ce9a1f0bf6603ece1fc8c8e9cd23131c8cbcd88467586ced99319b51e6c537b60292d5bf4368ee4c7612f1ca8d7756b3c369302a5)))))))))))
(br 134
(br 158
(br 127
(pk 8 25 0x6eafc9eb7eb12dd66c59459a4bb4e33279b5ab4c2cf0bef9654dc752c1fc9ee1412ea7e6122c7659f5a968e23cd3afe8bfed9b59e9faddaa3b71c061722c05375e209669e9b1e5221365afcf26f1cb92b2c91fe8dfd78b88fe453ae8e4b4b33b10aa85965fb1bb9acc1703070441e4a87dea8481f53a96165302efc8649730b85404363715bec38f5472e8c42a3b2a9b6fdb980de70159b7ca6bf2ff846efa8741b5)
(br 117
(pk 7 20 0x38d3e0a4f9d5f95c29f2cfd79ef0b30d099b19fcdd233719e4143cb1db41b505aa84d90da6cdb5ea6c912c9fa72a8cb35cda3326a6ff91125c2ee44f14886449eb91ae5301b238814c3424aa4292e6fb39be9b9fe119fbeb9029b4885cda650db0a2b2564b3dc6b74d44b4780fa78593659e127896370b9d173dba7fa38482066b995cdab9b5)
(pk 9 35 0xe659eb410129a518afc92151b8e9661e022b212b66c6b26ebcc32aa3c10f85d952f2d79c603fbe0b4d4da8e599d03cad5c3a0bb74fcd789416491899d74c75c7470a2f38acaa619c43ceeb5f1e0e3d59ecb649b436163ba21488fbfc658bd4c320cf54fcac0e6f8af8ffb0edb74fc0e5307f5935d69b1c4b70b43e9fae82be6763246222cf36dfb734779d340e589e73a4dd130ed465ad4713dadc97339494e68ea1f7a8ac9a393d63ce35a8eb7d289b65e432550b174f155933e0799817aaa73b61bf679eabde031d0589bbe0b26914dbad4b035fa1fc6bb2c360f189652e59156bc848e87e7ce7db3eb0c8326f9c5acd65f4acc23cf83c66d5159860508f9d66552c5af749c44699f2b93e4ffd593bbb64b91673b30e20a79e6a2bfa549d6b59fee9be3133955e57eccbe9cdd76566f3ad4ef05945eaaf4d36cb3adb7ba550acb8bb60fdd350fecf35876334d14f1c164b01899c8eb59ae91ae611df3e03dd0cbbbe71968e97fd9be15a7ea76fb9eeb2c665514d9bac45863349fb52920d663315024fe1)))
(br 166
(br 127
(br 84
(br 192
(pk 8 28 0x1e3dda9cc6dabcc19b6559f80255e067db84b5f55b9990189836b709a1c3f7487fd9658c6d2c358f19d6b9e35b29b6c59086c2ebf15e196fb06f3b8426f78de86358dfc68d2d40ce1671354d65b4e37d96a6d0be796798360309a3dccdab30f10b5e9ab22ff2c237ad41eeb7a80dfb31a0b8c538f4fd9e35865fce58a566e121339c29fb9a3259ad949c39a6d45332d08d6bf75d384c4ca29df0d8c225ddd7afde42c4033709ce535fa1dcc3eef)
(pk 9 32 0x4ab30ee6187b541dab5aa7db666d678783bddb2840f6738c2b3218e718c1a1df591967a09ed96eb248ac8fb9dac2ebf33c7966366eac9961c213b8b75acb264c68f329b5afdcf63899c779486d67cf6daf17a7c179dc4baf1ac35d90bcaf02ec8ca62670ec578561ee62f03e5b98d95de772e9cfc260aebcb59f21c841e3eecb084b64df74a58bc2f6617a1cb242151715deb42625d7c79f68610f5a8c30e3160f749952c5eb95b0c7ee0c8dc6205dd5dd1e13308975ecfcb0bc8f6bc76841a1ac310f41eb021da9dca8a5c2acb338dc991887f2996c5e87258308c60501b84625b62f752e1dfac560b0f5fb9ed963899daf59f2354843dd68f539d3f1c5e73b5a12f20796c5cb203529599c8f3103de61c3b372cd6a25a1cce316507f53eda2c39df86e1e4acf39f910da9750ea58c4670346b73678b5e4531fd6c3bf5f6c3bafdc8f42cb0e27786ca68725b5e9fdf2ceeaef5a458139d2b34a638dc056c4ad6324b162b12cd5b52d5b582f7ee7b79dc73396e620737e1d4b2d5e4bcb53886cdf5300fc3855e71899e7c5379d7cd))
(br 114
(pk 8 26 0x534fa372c0afae6f21b23972796f01b9cd1dbde170ef3cacdd418078c4b75a9c6d857969e11cb98d6795c781b9f42028df3594053b81c4f5691ecb21024c817f2771bc7f3ad0627a3977e64135a9c3b92c9baa04ca63b27b797fc687d1ef785f7462d19175cebf00d94240ccd21dc380c86f7b548ecc81aa5a7c3643cd2ddf17e9e2b43896f7b8efa172552d3e2bdc701fcf43948ecdff391e876ff90b8b1429f9a4385de516a70b)
(br 108
(pk 9 39 0x338dbcb5343a3c866c5ef36b1ac081af2fa3763ee650785645aeaeee38cba5a39ba842b07425660c72c070f32d4e68fb0c54d620121b70148f03ce7084af3c7611cac311587acdea9e424a67705a79cc4144fb9c312b13cce75cd533c99e770e1b19a423b56a183b62d5ee7a87d668f56c24bf75dc0d56ea88c8649e8fbe6d13e8b14c534f239b4a5d0d1edb30559de42bfa5dc6d6677b55b349aa58ad9ec7dd1e6d6ccbf6a71db9ce4f310a585e46e1532b74dacb06921fce5993d5a47378ec07def4f6b27b3cee1df9cef243738dd5323c3c0d36b0de688387790c44f53793ecfd68133c9a1921df2f0af2e9e5acd1e474f52dab7e0bf71d5fbe8e731986429ef7596210519767adcda1db3c57ef10a9034950e9afaa5acca6eb1abbef24ab32ea969a61b29be5ff9c53cf01a7e3193f2cbfe61b77eeb3df95b9b5848e721793da544951e6d75a9653a70dc539ab347ed81926a9b7cb6bf21078edea02566529f14c1e06b2dc64f210cf4f3a930bacbff29f579e53ee24899df07909ba8d42df79be0489f66ebed9beeda1dd642f2bf2383d3e5b8f08f192e83d0e75e48af3cdf59d381e2392a917a96070cf4ce4943bcbce8b0b)
(pk 9 29 0x7c7ad8ec069b977957ed9627aa85faacc8d6278a9923f8b64b13d8c4fdd01fe42f3407c8f06b280f0aa7a6a9898e9e531b01a7780f5b020e86a1e68ecbc034bd3c62036e70ef34a1f2916de4ade723236bbfd2ef7e29e384745816da83f3415a56f0a734ec0e671885c3b8dab59a1eeb11cdc732ea5378121e1f2b49562178140d03a96171896202b54919e8ca9c3fbce6732975c71da3858cb478bc8ef392856d46e1b71c765284296671b4ed04bdc72e992dd0b06399ff699f0e03e6e11cbc1a02856a73f37508ba6337e8adb5011b962ca287cfb0d94d4b03b8e3b66943ef8476ea2ca627a5563eedf52c3f91f97dc72e4ed6e7c1dd2a1f07bac76bb81a5d739c362e24a242fabf27bcb0c0f037b613c1575adc6262c3cda3bb3d6dc217a976c5b6ab38a59e429ba1e1603cbd1625cef1b8381f7e9a4a424741b3))))
(br 117
(br 108
(pk 8 26 0x4d25429be9ce2f03b6a2469d339928789fc6a58bfdfad16d548b12a36ee6f81f653a415bf419db378977c14431bc954b17a6f4a987be62b52d3ece250b0b59643011ac1ecf4fdcf8414fa528bdcd2e27cb60ada17825e6c1f9a171bc65df49128b3856a42f0af7f99db03e94df0bdbe9c65fe9c645be9bd4e6d1ae6ff6ced7205c741647b79349ec580cf6b03e76f3f7c3b0a8bd4a7e4b92f9)
(br 62
(pk 4 7 0x1d8d8dc1e6f71aeeb933)
(br 114
(pk 7 23 0x9f2b6f82e68560ab736b2ca6de1b3ca149af2cb02896135c98f8d0f8c7775f83d5a1dafc3b4b999bebf1523d6c9ab94fd19e46e145728b27e152e43c6fe622eee37539bac622e8c4b4a03e69947b4edea530ddbc2a4aad4f)
(pk 9 27 0x8b328ede4ce12f92aa099492e65e38b8455ad1aed4ba2a92cf372050eea65c9d99ccc5aa543e4197477965dcde5b709e5c331c6637b299c4f1b8157ec599476a4071b0ee1f1979a574977cbb85345adcdee73b84aa49333bc3c8999dea35b74dac0e665502a96ad0db7d992ed18dd524a1516a0720c1f22dd28f0ceef6f37c8b65117cc9b3f16a66922ab7d8c9e19f1937c43756ccc3ba2df49ea622d74083cda94dea8279b970b9ce5e258ec0a6601fa670beb4baf68df2f250be3c674f13ced4e184be8cba16184cd6a2595597cb3d27a084bead7d619f49a94a596a0f3ec85250a94dbecfad20c9ada6717467fa0f6aa3f99f4b73f519c2052946b98dc8326d9c5ea31284d162e916cd21fc6b5b39879983e02f18951a17678dd6e137303895162f2db87c407ccea596f2f89b6d7317be8b5c63631a963b8bc0e9a8f730cf7c362de5f491bc5684a7e15678cd96379061567979cdb546a722cb676b99f))))
(br 157
(br 77
(pk 9 27 0x2d99a6c8b0aaeea35e9b3cdd5899dabc55a1df5efadf23866a62b6d49233293293e5e8d298c4361d0983c36bb9725ecb52d9947117e443be008fff58c21332586d645815f4088b075dd5ba20091d8c5b3b95572fadf3581bdd6bdce72d88b29999d812e26df2e81f7466772168b2caa5be383bcf936530aa8ce8b133a6c74c855ad1fa35d5a0722c0d51cdb168d24fac436152eb2e638cde728df417af35edf18ad5e70f3e8661e5d3b5f22c407dd3d7a645df3e0fdc6b6a8ee332ba27a06a9a39d6cf46b99cf2c9639eeb2c264c93e8fc79a0ed4dccb15190876dd45b45974e0db45e4620f38faf3cac4f2faca18a14d13b3de8407fb406a399d194f0e96a84521e8c975f5be4727f6c18f75ef1bf2d3f1ac6dcd93e47079d1ddc7237ed734fb9e039f74c2fd8be32659bc068d4a200edd9f74fbcef0766f37580f8148336cf26cfb33a32c26e988621e07e588661e64da2ccbeb2e7f204150ef2de23a0f299628cbad9e9fa791927db84382cb731de7bd523237ee859ba02c1d38a6fa52f24752de23a67edd9)
(br 92
(pk 9 29 0x22da2df6586c2f51a9a638de8fbe7dae722cb10193a9ead11d0d2b903c148ca9b44662f37f2f9ba0f9488f6e6d059bece03fe5cec8a76a10e0ba43a472096bdef5fb8db64bb868670709ed6a96e61b1fc5de751618ec9ac1ff326fa6453331d9648efb5928b9e5b5416194d54ba327b1c44b814fc65fe854021e6fa119c4cad03e89bfaf3eb984def470041a90da8072c5bfd1bdd9f00fd92cc642d8d65acc996645dbbdfb518df58f3177a53f1759635d7781c0d7484d3f8e71ccb5338fa24b04f4049267c355a52fb58cc5c49900a2c944bae631e5b323b5dd46b31aed503f80c6661019f213be3b2937c8edb078daa6a309458531ed4d10db3e6327f9fd79238b8aca8daf27a5aa1567ba4f9b1e2856601ed4e886639368e1db7fe9ba84b163ab38c99c5899875a2df375bfaf51acc6505744b1078edd61b2933839af5d0bbaf68a112c66a60751c65c16b702f9c475311d243a0ea5b16464191683d9e24ef94ae5cdaad14ffe8dfec519673de15249ed0658b0294a9645ae5d66614fdf231b77c6cdd3)
(pk 8 21 0x2396c85af3b9bb6459d92f334d6826c19996b363c8991d640aad0efb95fbeb7d8c4b827bb966eff70bd54426fa9a96b52ea8ca30f0d8a60e21b323887445b23b7eb7b61547721635982a3f964bc945c733f543b85ddc479f99919fec33c7dd36f1214256bbe4b9be265316e7c63069be0a59e7a5a84d16fa1066d6c0e5314ecbed9843df4faef5af9d3f0219877ed92c2d83ec854ca0690a670d81e5e2c46b3284be0f7a9ed014206bdd077db30bf4406da85e8e1ee6c8e42b2315cf480d5d16c4d3f4f)))
(br 92
(br 167
(br 96
(pk 8 23 0x5337cdf3ab736ad4b3966fcd80a52ecb6c7d0cac4df7d2aa34878d4623b1b232ea5b259673ba7e212d9218cd961547b7e63936767dd1ad1bf64a6311dacc13bb983f718b0fd3257418a9a9306dd428162f4bb2cfa619b0c6c2ce73eb6c3b2dcee65cb278ef8c51925ca63b651750a38ce7308c7191bb066acdba43bc78512d1f6bdd61af79547481b27ecb42d434fdaa215326ac7a0908eb2023356a52e983e3896634a63106476d7a2cc18db8fb93ed11d163b71c9952f8ee6d13)
(pk 8 28 0x1d15a93f482627d6d0ac557364a465d1d1a46e5890ee9ac9627de92142a7d6d5ca4be3b1b8e23151a984a766c3a530584caab90a948cbb754637cb118e2b3289e94da2e4ee7b476a35de16134702d49666d1a46fe43de4f47795cd9294c76692c465c2aa3f396509af188159937a2056a8aee53e72f2cc1cb3464aa1315a8de4a49b1bab5280fd2c62b95dc0afa4247412eda802d14da52156bde4581572bbb5e3171de759330a69ed6fb581f073857e713fde07029f6358bb2039b8199b5183b67cacc5ef132cd55358e8f3c4a6436a9f6c815725df1e4f6d925f0b1f5e6e9c658314e6f5e39d9424b25652f27bd754b0291de2595351aefe386eb973793323475e5af310c4333a9433b5df))
(pk 9 24 0xc954af2188eb3193444c5a0f032668d11f988cb9b8f77c9efbb8abd664897dd1d83c5a37fa03d9816fd9f2abcea32903aeeb3098cc470f68bc826765e2aa32f7919b2fa2d75859af75bed413accdcd964b0bcc5f5d6f2bd32e746ab94fd6e163be1637cc4bc5cefa64ce17a2c2d0b79ae4165d4ff1a9ef235298be6cdf4646e5d0b928a6ce01e79203e2b65a6c62f10b52a7eb90ef195a9256f1c759d2523533f6c3b8afdde67bc9964bed0b2b4bd1c0cae48ec196fcd3656b9e79e73a6f9b993192e4162e6485aeb05a2fa40c9787d90fa8fef3756237d63e407f9459be625c82c0e02eb7185c19298e2314bebcf386e53d783cec5d3459499de6d4f39376a29072c48565f46273196d7b622d4c761502f5e17b380481e020f8966c3bc65576267add14f))
(pk 9 29 0x238a61df7c2ab9b259b33328f2cf608bc4a5b19ebda2419f3c94ddac458dd3b7971c5e5b5dd66073be69105d21df951a7ceeaa0b3be15255af9689ef458f6c1dd17a7c7f32c5b4feeae8b277334e0d36f39229764cd2b77bd6a532e995af3bd388e7959f6cb545f39c5a9dcf7b9b08ddaf59184328d8c82f659675466bf6f9de5553a0b39c17a9bb6336fa10b136d3663336bd1e42d10877ec833b5038e2f10640d731ded114ecd98df8dfa9f861336fa7d4e3ba3276b6bc4c57db842677e040f76cca6f9d854af0b18b2dfb43e45bc4ca53d0f0a8bc2f66124bfc9db179b81ef6a7e0d83d8b0bbc4ca537d5fb9ed338ecad7701f33a5032e6f2df7d0d8557706f8e65ad0eefcc32385e3285a171ce6726c560b3a4cff47b33f30328b256100ddf023b7be2ff20acec624af2376facd1c1da2c2f4776cce4b5a9fd906eb615238dd2b59e9dac94b3be0dddda23bdc7d7871df94c1ef14fdf5c74792b26c8091c0d6bd083b0dc1a42b6475d4f)))))
(br 121
(br 127
(pk 8 30 0x390190f983170f01bcc39418bd082b1979dc2fd85f1ecc9993ca65203e6a0ee76a6dbdd2c50a0bc3e184ee3bf063b719bf74d4b9054782e8ff5316df38949ba53e10c27743e38863998673f077dbbd3772f9963f931cc35ea788f4f35d6d342b63d0b7425429e27f9c2fe112cd1d94ab8cf01b2cce8f333704f6522cb64903e15518cc3c0a3767c39ea43eb7044589e0d6ab34bb6052e82c6e9abf4c729fa0283d0ebf0bf071719c3e43ef69cd0fc131aa910feb3f776cae7ed9998e037854643cd3e931d093258aeea343ef52d81a9fae85706d3ff82b87859246e15143775340c78cb3c8a3f818e0366956aea7e2f4147)
(pk 9 26 0x8b0b63237c5c17ff5f91c163a4d7fa54f1b133045a7a7ec242eb1591d4eccbd5f694de597d6c2ecd031487dafd5cc459698e9e35def215ea68cc0a9affa9de447dd8f0037d58485344cbd475753dfdd991989ed88ae8e68f95380f3c25332d90a8d5a4c75726a3bc931c66f2baa715f7597e285ed13b39ce5b23c9e5eba6b9e303e30d2f1b9b4662a3a6725f222e8cdf07cd0d7ad76c76fcae86bff8145d01c573c2f19a8d48d5f3147fb7d940d276ae574cf22a6ea543e98e1dcd2eb3cce220529570cbf1e3b95c0afa3a0ea376d144fff3325d9a02b339fcf61c4f4d26b62334fc334c747ab5464f876aa7ee27c3e5b2109e528703511e69f9ea16ba6f9dc101c0ccefc994b66122cbdd6736f8bcac5b3afa4fd0876f3cd0344f470bb7a0b665ea5b53baffc4503d1e1))
(br 161
(pk 9 29 0x789a52e37592e573b546672ec526a3a088e334a35d7bfe531d8b63d5b6535bb3c3c5b3b6bd96571c734ce57f24796ce31ca35346bff8b66d959fff68b796532bef8ae8e238854d345629dcbc8a4528b2387a54f0d721f98ecbe45b249aa287a32b9588b68b33158b6a4bd4b872ca6705fe81aa582e3b1981ff504a48514bc07e7bea986e99b2ca68d2b62fa30a45df57fe71be0e4334848ed4b665059653d782fc70f39bb1e665d0feb6e3be93d35288f6f9743d095eb166533bce4ae3a69be66d7afffc5325473d4b2e94f37ee3bce070ba963b17abd58cb55bfe63b0d0cd86470a48a98d7e10ee375775b5192e5ac92180e331da08efc66f9102e9e3ba2c15777f21e4b9b4a71e19b38a5c23b55ae6fc432796c8bfa2933f1c4337df78c97708ba5a199138d5622ad51a2d92679a3a19a512a39d34ceb97a8b73b0ec3c8698e1b3392f91d2eab9359e7699c57fdff87)
(pk 9 35 0x539192782e5b51b8e0333d288b32a7eb3ac03faf8e3cdfe394ece4a27aea8d04eb76f316daf331051edc0353f0ff94e76530f4c99664665b33ee838f639be9e8eaeff52d0900cecf2663111cac3699a3d9e3893c5df40e196764b8e5ce75b96f14cc18e87cf6bfd1ec9238e21e1d8aa67be19e1a35c417a99de9fe9eb1df7ac56d7b8eb61fe0e330cf745abd2794dbe5701f5bce4a8207f0909785ea38c45653250bab96c109df7ca65b7d2543ebd5d37ffc0697b2f87f5b847571d879174f561be2b4251d9f1a57b59f66d85cb13af5e1cf08dc5e071db74a61d963f59627699c5e4aae330778e372c40e1701ccdbfe6694e33f8ca78f4fd6eff795fab9c7ba58b843b5b15f8e07839169a17178cd499a5af518e95d97dfe70bcf1e1c231cc7fc8ccd5cbc8adc241862a756bea2c78cc95e7d1)))))
(br 139
(br 154
(br 127
(pk 9 25 0x45b2025f9149615ecd3878054f1a078ed4ca79f0061e76f5ec603ec96c712ef071bccc4fb6f8e53b19cd34805283787b6dc2a631c6b8c47ba1d80dafb5c5b056353ca75fbe8b912a32992a7f9418c3bd3973c67b153948c8496d937d6d837bc2ca9b94b6db6fbde6e0339406565c8b8946c37d917133a9c6b76c6b85c174fd102f3ff42d29f305401b22d70efa964bb985efc1e8b42e7aa982dddfa29f0846430310f066eab72c3965acf318615bf0f273545b1d93c977404d7a24aed13b82e86bd319c617fa4fcaafc9f013948c43e6bf4d514f54fb2a312edc0f4a6af79ccab71ad2bba7af496fe8967d58912ce4fd18b1d7b2dca13c66af2154611f2896172da52255c53df08d15f4944b2dd9184ce2703ef392e570f546657d1845efc2dc242e396581f2b833d9f250f0b02c630702c0764b63373bb)
(br 122
(pk 9 29 0xe6453e6f83c4351bb4f4881f2693accbd2439b08efa97c864a8ae325dcc56539b5afca10db6f62ff75bc0f37fbc4f8124b9ed7799474c0e4de2c771316ba28d6e62d6db8c624379c9fe5025fdc8b5ded720a2d76dacbdebf6f8b80e0f729953e2b25c8bcc37f793e6213395ed725aef2bf27b945cbf6fc904f9b4a1bc254b518cc76b3708c40ab90385f44c618a1252bbcf68bc95462d8c67b5661ed6b2db2a24aeb2667d65c5b4d22b2cfbc4bc9aee3b7d02e261e09a981eb2e30ddec260d9da961ed5e35aeeeb07d98269714d658693bf06f64a63583d7ef29e1b64f32a5218daec97e76fa19f9d1271bc68cf84df5e58330997744302e12781d7e22bd4531b56dce18d1f403f2c642f41b17ba71e48a6de6ea905ff47a02ea7a2bb954c6bfb20cd9289bf673464d465f86c3d51dd836ba74a325fb39bd2619d987a20eed47be1bce97b7d21acd3613df44ad8c9e3ac81a633d97529a2c95990dd21731accf807bf0f01e0ed1f2163ed7a2f219741e17ac5964b)
(br 157
(pk 8 25 0x2bebc51f28599c621df2df01d6c9a80e59a703fb6459be764bad975773294c7ab6f99645eed939666592eb79a427d13b77a079ec4426df669499ca27fac6f2a42714dae75e882c04accf8b3be5b18c0ce55719bcb9dd8e52dbc987a457bf53d1990cc63ef462831057453e0311dd1caf4c619aebcafcae6b03ce52b29d65673e4fd3abc7a6358acb125d835b90c26389f7738a707a9bd3ace97a3181aa8d6e358ed3a98e61fdb377441e34edb6bd49848636d96f6424bcfb14e8bb6f23a0f1b63bef5b93aed7e27ca6276db94757f3604dd659f5ba1b17ac8574566597311eda2578e56eb3eb14b3aec1e339dd63130a9ebceb71d22bf794f)
(pk 9 34 0x6105e4e291da955a2238afc777dbc36254d82c4e8ca25665dadd18162e538b2b64aad18bde3abf1100abb7ad71e9bb3e0de163dcf89d2ec93190de2db5201f39954e714f9e8ee1b1d3a7947b8c776d77114d42e8a8b1be8d6588d95c80a6cbace729a2165b3767c2e271d2b29c960dc2e3116a3416e519ccbdd45328358596e883657915225a78ca177d5ae435ea9d37e4026eb966c266e9ec2cdfa713d3e41a25db464775380a29dae41705d18163d791b64fd602e9c9a4629b04d3553d251dedb135a7f7a8d5a2594f72bd758316f0dbac890c4b142e1e590307a93b4754430b5e88a92ecad46592fc2c96e50989f122902f2ebb711a3569cc263797ab24ba676d94e446dcd9ed481e56bd01bad6b85c3d888b4fb15eab451a9e8ae55f8e90d6e25f3))))
(br 160
(br 161
(br 166
(pk 7 19 0xb21197a8dfe39166de6935ffbe8f1afab2affcee0c36592cbab0f05e47cff533d85aa5503e0f65592dd79ead96432af441c932c91df96455ab7968a334e03672cb1d4bb06f247109ab613751a8fb4319e6d8e6af7cca6be4c538f4360f2a8c365ef6ec642356183c21843dc2f28c8948d92956d)
(pk 9 27 0x5eb6c97338bd143f8ad468936cd1b6ede4bba71b61e2ed4dbe7d23ab1654f44f37e464e81e3eec8eaed7ed12bffacba545ec95b86d263af217d5ca5944ed449be8e59a715776661643eacdfb77d52e68469ab5d4689552ef5e2b269e28e6dff3749e89199ea2fbc95607d4ac95672a77fa6e8a5345468aa71c8ab6e8629d4d568a173553c376cd5faa8cdd3edf9182fa207c4893a73a07ff829fdbd1877c2fa2bd48cd394ed7b7d7667ab6c46fd581a6738cd1ce6133a4d763a4368912a70f8741eda2788c2307d5995fe7ddf08caca7d53572d28d565a4f8599e861df2f41f2308dc68acb53831df6ac4ba288dc69932d35c929e9611b447515e436da8f1e1b51d6475122f2507909231ca4cba96b9c611705d626f82b1607c9af496639cce234efdf82fe75192d5a297faf28c0eb1c727dae4863891e9c32c1eac8f52768ed122f1d0b9299cb12b1350f5b8ed7e8a1fde4cca72e8e929b49737d1d577607fe13687661d58e43bbb451e80f46901e93f7c722e4bace7bcf566dff5b))
(br 166
(pk 8 30 0x6ffa8d7c642b25ba43658e505f6531855497791c4372b4984bbe4bbde9329919af3b689bff6dc1e17adc46d165a3d26dde623a3c0a536d269cd6eed86b2db2bf6bcb63b65e8e198bc2f9625d5bff82fa68e4c2764d1d9186629fd33adc95aa150dafcfb348e5888daf3b8037fec8ee308bb751e9a470d83cb37e669d7ef9ef2bab0df6dbb159760de70abf65790c977337c5e1f561715a4ca630e5a91badf16cd1dde42fb983c2f8c91693a711e3f757672c8d406156cbcb74bccfa7185b42397db96223958aa74dd11d5af12e8e8cec99731c774692c42d8f32fbccf16987e9f64c410feaf295b936320d7762654d1ca33648ca64772ff5f562c96d38a760c726dd5c7a4f7cd16ef3e1)
(br 89
(pk 6 23 0xd55d8515c99c2a57bde3b45b28cbc86c110f3fcdca72a389355cb29a97479be662b255484b9994c462b03436b74d2baed7f56d1)
(pk 9 35 0x332792b263894dfb2fceb2c27cae783db915a6878a4dd65a2adafc579a597de679d4c0bc24a8e8cdb40be544ab0cba9a577fb8dfbcf11afdbe1ed115faf15867f4956d034366529847ced5ab1563db705fbb05dabef85bafa715c8cda3b93c97731599e66d17fa51765ecf65bdee307bd5195c88cea8db2f1c4b151aecb60c733fde6d5bbeb46ad2637f5e5655f379030b556b7498ac4657b2c8c915dae4b7678ea5156fbc7612ddce717ae77c1b2cdf81e3be589992f86eb22f846625324d57f4ab7dd10e5f59e0f0a2311dc5621b0a4c377a55dc8197a1792a4c8c561b8448c5f36ae4730751d58aee3e5f0ca57f38aca4ee54768ec720de58e87776b638fef9708d59a4ba968d3694d73a27ceb720c724fba2d930d463b43e9312a971c74b72b22a6ab8b337c97e6578b9948edd8b3ba930a6cf365b54b5d28eece7113bed78d8e3bb1daee52b9070dd6c59abd1a74705bbe8cac72995772039152d12239aa45728d9a5dc997697732edaa74117325cdbe11d0f0a7aa5605f5916bcbc40afb76d119a4c751add1aa2d474b8462d8bc67080d768ab1c44a6b946927cd434da4f8f))))
(br 164
(br 106
(br 102
(pk 8 20 0x23ee779cd563521b8794e14681acc7da564bb85cedcb7615f86c0d0606562acf788ed4cf476d194857be23cacdc7281a539a4852973b71add84cea8cb9aaaf270aece5f8aadc47f8ae7df25ce54a75e2c95521970f234fd02b7f37267283c36b73b46e61a2c25d544e6dafc8b5959989c61da5682459cb97eec47abbec99fbd533d84620f45786857be2cf2aadc2317d6fa28fe0ff193d574bb93d6b8fccb34588be50357b5899ec485636b76f8e737193955c151264d1257118b5108986dfc6a6fa6dbcc6ace5f919273116f8d4626359326d5122dbe5733a50ac37e73a3d89ac6926aa3d93e35413b1294cf40fab0985628f1ab391f126355249618492ae8e3c2676a2cd1fbaea5449b21ecafed1e7b31909d66dc454322cba8ccd9c35570b)
(br 120
(pk 8 21 0x2bd2adeadf42be3894c413e101a3c196acaf6e70f58c406fa8f3b42b375ca6c93ca1dcfa529b5c925d7ca1672863d6537d4dc98db05bf67130e250fb75f6b329b249260e069f40d52f21d6974d98ccee101959360d248dac8af37226ee8a18d982b3941c926536b4258b1ba2a2d6606aeeb25e46759d07bdba367985cdd66f09a3dfb665aaf555be83193b306c1c755a1527)
(br 108
(pk 8 23 0x1536d4cab0f179e3e73df9e7bdea4e38ea76e3b11556bcbce8913985663717d2cab384bced451278ff4edaed1e7bd4b78b38f52c1e02512f3b7efc2927e7388494f9e3730de6ec158f07819cc940e373aeb3b556b71d0181c5e5331ae40ac6ae4c62fe325bb44937be250b14c1a5d82c0d17a91afca311cbbe5d8aa96edbc45ef3be8dcbb6195c1e3139576a4ab273c4e82d0d0c92b76789d25f1972bd0f9dade776df4655dfdac7653294573212cf299bfca525e1785928174b23)
(br 167
(pk 5 13 0x2b88c4358b788ad73afd562979c52625d55afd4d14f130dd9767427b7)
(br 99
(pk 6 14 0x394ee459caa6e32f11d58a63966395bc996ec2308edc63990c372a13771e479daaeb9c5b3a72c525)
(br 90
(pk 7 25 0xbbe16e84d72cfbb73387acca037da5e839763f88a979a97337ca06392ef65190fdda6a8a5deac785799394a5260b5dc83068f781b7cf68a3a0b3889746444cfe643664c20b45b7598861fcdd03e39db4547accc42b0ae3c3f8e3e7133d01a5)
(pk 9 31 0x1353b605c7cc75deb323c8f0b6a9862fab3b4e1e6dd23cf4d0fb9a9ccf1e6530c92f254425f151a3291d52ced1784eec6b98c71e3d25f1e9b9adc9f7097c536671eeced6ee3ee04c6e6c2f3b65f2acab0da6a31448544d7d64cf52229a5999edaf1e5d81bbb29e52ac5e4e220353026cf4642ae64e00c6eecbb934d431ce5119b3eddd45b9ce6fb991e545be5d792917b94ed62eec8f2edc7c6a6d977eab5dfbe138e1dd771f2d440f3863de47434bf1f7076eedcb32907a7dd2a151eb1f824df0aacd1a6303007cd733626eef9ce4798de9db3163609d2e25c15b714f846d9f31cb7f20f4cb9ca0d81cd8d7328fe3546197f6c5de8f3b8ad1a3a6a34d432e16d2e5e3a8be1569570f8b7ce72ac0d360d384ed52dba1fd26296188b2f18b9ce9bcc84c70b8f17bbb363c85a2cc6b99248c40b618891ea330c9245c994b548f6e94799890f71e12f92431df296eb32f380cc387c9b0580cb676bb85687ca41a03e226708b2b98468cc6cf263c9924a47684bcdd80672aeca46d8249b27acc81a597de72f23)))))))
(br 101
(pk 9 23 0x311f4479a3d4647f084e27fe5f8e84f5423be0abcd2abb917feb2a3f78b29b23ba279b9097bdc60501a3d263a8d0e93b85bc6f291894c8fe12b04fc216115fbceb24f214de4a4aa908e782d1edd8a33ffc86bf479166c261ccbe553daa19ae8e8a3ff2993107be452dee9367618a524eccb2177a13f90a649ab807655e8f098ae8f665bedd2b1e44d1fef1949709a3f3ee328976da5137465e69a4656fbdf3647c52558c656f95d465347a2806c66e1988645728a032517128445de710e3453134d9e4dcbc7d2db6c9c5b47858627313a1b551e5b37c0ce663227582c1fbf230777de129a4c2e3a8a4abf33c17651267f921d38b5f9a0919ebdf426b4628d289519d66e1b8b8c29702e6e434365ae5cfbbf45b6aab6286e5605dba32e5cf1a8f1398c0d32bfc36bf3361946679381d4c433fc5633307cd479e0ba986c832f0be9c6ea5c3d46903be974c1364a6bf0b0cdcd66dd18bd48901291593c46b36fb1684abc2a19b2a8c2e2f0da5ab)
(br 91
(pk 9 29 0xcc0dd620c5b233da3d724a2575d19baa40d12b740638ab9d667b20fedd8a6eac938db08ca59c953e6c621e9d704836e18afd6e3a574686dcd89b7964531fc21b89cadc662666f4d84dc72e93d66bbc9c0e4db3937ef45498e8f71ebb13ef47d8195c27a320aed46b1ff007ba6722593c415bf590d97ee5fa0ccecf218ed7465bb85cd8ae707a1b28f941cb3c7bb3862471eeecc67dd8a784740d5b8e2a315a2add38853fd3dba9342471378e94ddb4da288d688f275bab58b25177ff333ba4f1dacd122309fb162c86622b0d94c6531a33aa9adbafdc20c74795eec4bfc195a8613b787a8900d9d77b1618fbc58e0e7b767b9577acbbdeddeb46d911455da8eac3dad9742332df81f01cacc12135791f26718f49309f0929368f7d15c645b8a4684d3658a559edd21a334eb714a6ddb267aa59624a8b5a5fc11cb7e8c85d66a316ffd4e2bab0b)
(pk 9 34 0x176332e64e8c93cba89346c81dc2a609d4d26bb19d6efc4403e22fd84e2f72e8aed9e8217d97321a999cb619ecc0b53bf04ba5172ea96492dafe8c62178dd58944ee1465ccaf76c71188e55314d854658ae576250da8d5e03730cd0eacf62213aec4d947637e0bbda2526f2edb44bfe1255702e55b954c4e3896c2dcde69c2f151288dbc2c9191615331d93daa11dbb942e075192afcdc0b7d09a9c04a3bb2b9576526e6226f1b8563c5d2d8b7762728f459e4a22199b8473556badccf66f0abccd9a293094edd1248ede70bc1ed38a7562e51ace4c2c27f1111465e62370a86de548f21b2eb3929d395d8badf6ac7d14da6a554790c27e8938677a29696dced09f8476a7730d9560e6f2aca47776371bce87609742f57530aa4de4b656ff))))
(br 161
(pk 9 33 0x6fa0ace3dbaf66d1d8c7f19e57613f1ff48fb2bb1d59cd2cdf9b53c67bdb7c7436f22d4db5f4e71b3d624d47a7c8e52cf2ea9e4c0bcd5d9351c5694338dbbb2c4712ca9170d81f449283c565e9caf7f49ff27d5514a7e4cfa1da2567caec41f7e6e9652a388523ba495364baf417821e8cfba5159dd5c9353c4f0f298477bbf3762c791853348b279b61b636ebdd7487af250d063b547711aa0c7115ae7a714f27163c9a23158fe6101e973087f27bed79e29618976ef9c29c3d49d35f8579697e9775f29d26e8a4b55ea7aec563bce616527c39dd15985d8bd4db451ad9e8671c856f897e553d74a2b3df4e9431d7b14ef33e67c9becdbc20ed9d76523a038db5e299f01cac1e4a1190fa9538d69aaf58b25454708d62b66784fcfc9758edba58fd28af39e716e3dd62b26f62dd16ced1a4073f9cb6f783cdaa5d8e1dfa78d4e67aa9ba4f479691e1af6592b37620516b3c2e71b256ca653ca59718b79ef3a9d727b23b5e940f44815092933a695c0f298baedaf38e528e6783e037ce2cc5d5e6ef294b15c3daf23a515c8ef697ab)
(br 171
(pk 8 21 0xdf23b8e29d1cb622033eeec3bf4f7bb587b47f511fc4ed32948ad0d83705e3be334991ee4aa9a93ced789be725b73bb13e28e1df71c539f12cd653c4473a5beb0a5377c7632c1051f6a735db614b290c740a4d2f2e916878479d4727959cd3e52e91aea7115e8a68f9e23aedb423bda0809b5ef4d4972d8b22d839b53497bb30f74dde620e297671598d75e93efc6d99f2603a39dabb3d9623286d3e6729bac9a77ccf0dfbc9f6d03ca69f36a4c088e5a2395823be93079864f79bf23)
(br 176
(pk 8 31 0x72bace507c5f28cf4b1ba3b8e174519c091ff69d79e23a530eec1758d91586c711268e593b0ba906d166fde9beb601c8f649722cdae7660aead513ac2d5cabb3c14cf11f7e6a253e076697ed5bb37d6ce9d9e91052440f8eabcdf65ec4dff10ea14da6fe7809627d2ceec74dacf4d932ec54238d90a525b67beba46253ab37dbaab49becbb3c475d6e9d5b90a7cc759e5676cbb8f15b3d2e24f99b673bbbee3c52fef1edd2cf1d2d1af1ed5d1e2823917316faeec05148b18a6954b14fa4ce67b2bcbe12fc75e2657d15962056a85fc8566ed5a7d269a8a170f)
(pk 8 27 0x19225d353dee8eb3cab6d2ef9976825a3ddc861931dfab323d9ec98a08ccc2191afccdd2c925c8b3c942a38b09b57e650aa6bed66e8b9b5be66154dfee1996b3c6df79fdc022f16aced0f32444970a2f51aed57370bec23257b2adc2e53948a294d486dab793ed927bad2c4116536a6c9846e578bb6f7bce591ee52d8b8ac85d9ef79f66d55a2831c0f4b9624f94bdf96bf794f08b84e8e17b119944bf5e526ab2b5d8bf4f918df94b6f116ee8adccbb3b4d44f5fb5afb80eaa17f762b62c8631e52da7c6ef616efc47247bcf33d84e571d3e2b0a929d0eb757fef12bec5ff08ac61e6f17bc759f263db9566cf14eadb464966729181afaafc88ec8635bde2b788b4ab9601895edca5b2ac547eb)))))))
(br 145
(br 154
(br 121
(br 127
(pk 7 18 0x4d53eb5cdb0ce7af4d90690c6322151ba1c940b5976c8b339688906dd376329e4a151b9649c86842ba1652c8f44f022196b819f8b36b8181a63428929ab4a40ed10cd6c4fb23394a9e7c422a17a2c2d8712e7ae58df2d578af7b21ba40886ca05edd45d90be1c2a3de1)
(pk 9 28 0x1d33395a9f84da233178d12c8383e335dccaa42f293b0cc5463bf3e8cea624029b2198ce8a53d67c26e8675b5f92a91d569c40103f4ead52652ee742617e8f08542e1d891b9c37e4a12e4f2d218884c62bb80d3f5eb8d6c339596dbebbafccc3a71598fe3384f2d80afe39c3a7d6a4fa5b568cce26527dc3d1de906e33ddd1259a599548cd5a5d232757e3881f162eebf44a7cdd4aad32a90f466b31c4755cd114e07110aaeea784cabf419a2344ac57bfe18a6582c1dccc67b2b331968053c15814a25ad18c8935e90de280233e12b82c263725339ed1a5d2965870548ce8a7e843b00bea7afc0d1996c8409c649bdd1c5d2eb2b508979f8b4450e278cd6d7fc213d4b454e9f90a3b7854b21b3cd210e9f8b4065320f859cebf066b6bf1885c5604175f96e24d14243ae8cebf572fc9477ac0d239c89657199cb3719d2bbad7e43d2598f4535bdb))
(br 96
(br 90
(pk 6 12 0x70aa7a4cdab368929cce8928a2b1decd24f871eb0ea72121c8a320359cd9640d1d9784c7eb27e569e53de94eda05f1aced7)
(br 122
(pk 7 23 0xd8e89b3ad6f7509032927a1c4f75df700cbc676fd91945cbef2624c3e75b7d098c0bd909b453f1b6da319b5d2136f906eb2101bee0d9959203664fe1c5b87cb3116750eb382407e8c9c6d09df71688a1f19b38ad564121e81a52eb04d06458762e1b14b7d6704a8d66160348489e384eceb2b318a5)
(br 104
(pk 7 23 0x7082b29d15907f9fadc6e5afcd3c3d0ad8ce1a7385d62d15b98dd36319ac9bc921adc054f146665a348a54c87ee70109adc2a033eda71b9839f94e7127ed511538de6f740cf66acbafa9e3b4c714e5132956fb0bf4426a727f4b199d27170a7a63b44b2d88d69b1b9484cc655f1c711980d824baa5a9f74023d09e04ac84c06c953928cedc9c0b6d)
(br 108
(pk 8 18 0x3ac623ad3d482d36374386e44eb05548df86a1160b8127dd4a1cfb250ad0a75dbcfcda250ac4e620ba2d3dac0e03c39b42737bdaceb4d93f52370590f4ec929d3670c6445c67d53cfc6fba278dc054e950198dc7cc4e9b110126303a78d75387a14f5a9f84eb0b4a24da7e2d11018576ee3058fe116db9c33d38a67e35c166ef583b0206a96d7f09c2440e37055b79ce0c548629f80c16ce4ae309fd644da65c6729e1c3be34a82cdf37449294e9f98804d7ab)
(pk 8 24 0xda4f8715cdaddcc15c3d384e154da2c23c601950bc6c2b1890e2b14fa0d0580c02c3a6d242901afba546eb33bd11b46e158e4466d194980f5e05c5a3a77d6539c563f8230e77aacccaad14dd0ddd69fb99b53c4f188386f142605834ec13811bbda70a269c4904e76061c0b02eaef433599de75a1cf50227835199b0067e8c889b465d4e6e8546ba2af6ac1653f5ab5101a1f5b250bc4f870185235a7b98062a9ce3b284c5a0680e6ceb44dba323684d4b44af516ac87330ecfa9e1151b984d7b36151996f146eada33af2f5169c27ada2d580f84e113b19ba21f8c95ae75f7558586e8aab4dfd49a9d990f40aa324aac6f0f8e90e2a0dc165d4fd795a0d2254efac67d36b06b5c63a7fb44f76856063866d6bb2882d92669509a2c1f)))))
(br 91
(br 161
(pk 8 26 0xee2d23332654909952a3b95c2393251586757ba7aa9ef4a595c0ec601d9923e33d6247598dea9a913c722e903724652b8b628e1198ad0b8ced44ebc225fd58ee4cb840d56a9c5687b2318c645c6c911aca6b76021b20d17164faa1ead2aeb2ce596774e97b1e9af4994f0bfab59034265a55f0bac4fc1ac4c92fc364265dd10a9e11bec9aa9ef47129e8cc927c5250af11df9954635b578c4f21466b311f480e56135dcd887dd098ee35847259631bd9bb4e53d93866c8b5a862cb8c8c234d5564265dd2acee03d68c6a856e8f60e9e76c7a7d8a49d389f3719)
(pk 9 35 0x8ae2359426cb216699b16add480c57153dabc57930f157b184c6b60c093542859bbe6595e812ab2406cd36b89bbb21015b8b50c2cf0f49ed2154be0f6d75bb9ce1eb96cc9cf66eecbd2e229b185d6e43e7179f999d1244b35f9c376425b028b513db0b3b5d67985404a5dd9542663649c206433b97e708398e8c969c9a808ac6e0e736d831c585730b42d590dc3a6caa6326d0c852510e36441e978ae869c9b21cd2035bee80527190088ca94e59e397a2ee990184c5a5ae7744a4f9a8c7278c648635f08b6c5eeab593d601d785e9ddd3a551221c3808b4774646b31c52f4223580af5d68bea2bf31586bc92653c2f08d95da248566bb994835192a2918448711a2809ac04a32b2665dd4e650f46b859f51c91cf351c5146b5f75385407377e9501159f613189ed6eeb2c9dcc7c62d7b22cc485576a5975ba8a3776c2e650d909d844bd1951d58674f6e884f5318b6c8cd9a5db5dd5857f181649640c6596b86fdd607f27dfaee6c7d90c04c6c18e2cb15a1dc2297181c56870acd80fa4236590c56527b50e3bc3faedd221f08bcb707035d69b01133a5c74e6e964b4e30271d680632ed9678e3d27))
(br 187
(pk 0 0 0x0)
(br 161
(pk 9 26 0x9e3df486d25c8d0ae114abc7d9682d2313518b37ed796eace111acdd8474b19d322ecce763bd15e4bba554f525cda95359470ea72c826c623223a44cda2148a189e6721a54467d9b57622a309cd89e6deb3b63e8e86cedd10991ab5265d2496cb332b840f962437e21671781335c1c9b14912daca4e1daf21d5cd12b16c868cd16bcb658a1c0e5759abdd05e4a4d6ccba70ab8cced6490f6488dd167764a170dfab2489da33fb477886260ffa23bb478c364181aa33385e0e51b1974778ccc9bb80ec99a946770ee21998991831f091012d7b26284207dd4f01c4fd13df49eae936d4352eaf40a76827db4560d763590d4eda3448c36119143c48bb234492a29590e4a21231aee3034e308c3b286b4571e4947767192e3bdaa1b3ecdb2bd96c92653e6c68f1b5e449dae9924ce11dd916544ba0559439c71eb86ac3b7ba8514d1347e81512ca573ed685e0d114096d7584726a318dc23d01d6c11e8acd46672d8d8374eab3875f1953)
(pk 7 21 0x3b12cba4c1db872078cb33655a7bac23033ef09670e36aad8c1b872bde21702c92a8aca457b8c942fab009988d61cabc18aa77e5867db3d66c59cb232cb8d562364954a4ee7a983e34f0c69703387ae7e5589ef63598cfb217d33a9dc21181a6c231898c997a80dd6a7596d08e8d26d7c6455949664da7cffd44f6e9ac625bc68e3234304df68184777956fbc2a7d1))))))
(br 164
(br 121
(br 127
(pk 8 24 0x6621cd4dd0325edbf6ffb2cca1d1e018edfff34d42fe131e59d6876581278cbe6f559f7886e1762cb7b165ef235438d05dcca48558e7b6ab8744c19ba028d4329badf637fad964a42cc9f68760c073ccb8a0b0f64fb1cfb6889e7ae58ec266552d0e1ee0cdfb5d9e2bd0ecf7acd4876301031cfb033754b67dc18ea660d0ccb8ae7c6212cb2f8cca1eb44b11ba21e7961ea0a3ccbffeb32cdd43e11ba2e0bf303e3132d0c0c19a1151d6e6a4766503e42033ecba4498c3fb9accb65d33995150d1e3233d4d64ca02431545fd73f)
(br 155
(pk 4 9 0x59e321f3dc2ad3390dd69b01)
(br 103
(pk 6 19 0xeb529b75a3b74b61711f8d3ce31e8e3ff024d83e1ee2bed4b0a9374e28ee61c847b43bac56ca03)
(pk 9 31 0x386a1748f19ad3b6f6807d88263bc665479c772cf2efeb5982607dbee602372e4d71d212e59471a9211385cd18c9163132b39977eeb232fb4f084333bcd195f82ce22946471762cf58e4d95a34fb75ea88e4648657a0bb15ca3d9ed57bd4e0bff9a85eb9758f4b2ebdd3ded552dea7d91a90d196e8af0b3380a3d9ef6066a4cf36eb719950a29d0afc333add1d8a9d65c9ab966d90cdf9b1b854670aa1166ae553dc79738bff6ec51f4c64f8c84c0af9e880f744eeb6791910eca3ca6cc9a3ea270123fad9ef611e324f0132a280d9e3a8f09de965242b21831d05aaf7bb175ad72ab3db6159cda25b210189e3238d8e5965a965b3b4920c703517acdd638bec2ba1bd405ccb7721f745d68afa029abfd1ebb95a1acd095c9cee9914ed491907ca891ecc9625d1999ced6514a4847e6b9bd39becb668a142860975ab80d4b22d73948bd1c55be518cbe7fe5324accb6fa2bd976442e8b3c2b183cb57b3cca8af7b5416faa4e671a715c33155d35ce290579df484926709b7c71bfe1148a48b51a2855fe4db3d3892662bd949b0b87))))
(br 106
(br 127
(pk 9 32 0x13f59b750d356cf42ae32ee5cf13be27bedcd6eb34ffade7339aa6b85e463b7d6942552df068df4327aef166fc24adbf14c0d05119536f924375fa199ceb9fa128e70280c6bb1606bdf7b59d603519df0b054c6b351a9667448f5ed98cdd190af8c1b15b3267dd09e9db532f43e1ea9e2b5a178dc374959a0d090dc142f65ca82b1b069764fc596385501f5a259e63e61ed0acb6e8edf581a34e36e8f4c651caa18bd031fce34f1d6fb8c807832976e75834eb13f8d6ecca3c9cb705df2edbf7e093bf65f699ca8a251e3b25d8b0b0704f1e89651c66770a24f60e5db2904b1a8ed8b3ad24e332e9f93c7743e29ac8355a5d2969519058557ec321450c6df2b79c3bb84c6f387f458c9515b99546890ae7e15a542443050ad4b1da8ccb894567adc0bc63d9dac538c909951e0571b7c543bbf0ddbebbc59ce7455fbb72a2538d0afc2f5e44bad1a1371c063759603ea6564669c2b32e1dd1a31b8c774652e5e09ca8caad0362c6cc34c627738f0ef6606dc29f95d1997641dfacc6b327a2a8d6e6e2d731b98da32924565828956b98c0e657099d3f87c65f6c2f44eb2b67e56f6dbe0bff)
(br 122
(pk 8 22 0xca52b2bb1db07e39658b3387f3ec8266ccbe45b164b94c9986b32ca498b894fc3ab35fa2a4c1a07dcda1f6c8b249d6276f82e4c93c6a9f983248ac0d279db60eef4151aefc65181ff8076732a8ca4925e6744814f6535d9246206e6ceafdbe98eb74988f9301f5898f77520f6c8383e71c0b594d95ec12458c4ba561b299e7a581f3196c5e948976cc32e89236eb52cf0d2ca2b2da8d665276422900f9d8949936b94aff452f476f8d4b03e4375c6a7e9b2b297c73740ca5d99c63ab9596589d14c47b492fdc0d52c9edd4aacb0d59b18ca6752c625212a9c9a7eb94c7a33b6a333acd0fa9ce2b4c736b0343b775924912365e478c4a78bd1)
(br 112
(pk 8 24 0x3ac8b099dbaf0594a8c4eff30c745e070daee9b22e2c26d7e58aa97718ecc36e8b886c7883f9e9daedd573ac9c53fe3af8e34eb0b62c370306ce6267dcdcc7319afb910fafcc3099c33f01b16a313955c71dcc742031c786907652fba91dc2bcc077b453af846ea2f1db9c60306a26f07aa15f984cc376d6ee151afdd8c034c771cb88ca65fd78c474a5777f81c6e32f1cd5c7dd31ee6f4e69b17df9a1f0aa9facc6d50589ce607e1252fddd6cf71f8c9b538d94ee38a5e84c5ed531986a591684557aaf4c64a4bb544e034d47b1e1b0d4a5f62d792fd665a9edf998ddb250546edbf1b551ecf6bc6ebf8d2c771bd5ecbba7815ebe104aafeb0128e77bdaa4bb06a765add9e639f8e33b598d4a18b7e327059ce6d8b5cd9)
(br 102
(pk 9 24 0x96a3d726635e3b2f99cca76928546ebb97771ce97f664267ee759d7cc671dae4cac32ee13a718a899ecd8dd3f490ba5676afc43672b514fd36e1194e9aeeb20d23cdfb3f4e300941c6a849da61a35834fd771b92854876e328dd16248dc06efafc94b22a9f9da621d0ab8e9fbb7c8f4967892162bf0a7e361884aeb4cf62b2f875169367b1a994cb9fa37162b876fc0e5b959da2ce33c2ca20612ddc9fe58e80d97d641eb398b069c7f3a12758380695acb8eae2bd982b3ac591f14169b018de8ce3912ca4a71e59c764ce15858ab364782b857238e032b63502b06d7ae9a7ef190ae12635c58eef9d64f51b16f799dc2b3328ea7e924fd26a34c702a2cfa4af3916375980c0a8924a7ee577686e15a5570d26747a8d09186a41995be45acc9fa49887715b164badc4cf414bb9d3233be1d0313dcc0eb367254fc6237db1f665f193d0406dca3c26658ebcb8cae798e6b9dfbd31c7be8d48c81bdb9f719df4d473b771886ac5b0a1b8d4784d835c856953271baf3c833f39a2cd87dc650c4662f08924f6350b0c4928b15d72e33980b19eb3ea1b3c1651cfc42404b3c2bcd3f13ccbae7b793f1)
(pk 9 23 0x344b601d7b364de8fbc76de997406bd80d689b98626426a621572f405e8abc151b6bdaa8d3dfa9c668e5b3daa6ddb87a617e888b936bcd14b9325d2bcfc17e09b2157d4d5bd6eb2facb92e78d96cf11abd8f6993adea46a6db7799f57246a2649cff1a98527fd65d0584cb77e499af1ba7e89eb0eccbafdbe8a75e58aeca1362c072bdc9963662018b36e1fc0c79af3319d6cb217d248bc373f278064eeb2b9951e2abd2357bc0693188bc743fb9bea5ca732e4ee446b2e9d9e0326b3f672dcb7eb5cc509ceb8ca2b7d0c6fbec97224e99df51e79ec925042c6f8ba7be631e90b326547a4c42e588454150ad945e97b909f3d6e2e4eedf2bc0d535e639d3c5228d88bcd97d665acee9d60b355d8bde32e8482c2aae3450a362739cf6493fa0db39d7be21c58ca9e1)))))
(br 91
(br 161
(pk 8 27 0x1361320cce7dacb9256387aeb3da35052621abc82a33b907048cc3bd2dfe870f58d6acb1d3575839837d9ea7ae0d3c8d0f5d64f4c9351ddd660d3ef40cf75404bd525f0fec61ec9635d714a326af6db30647d1899ea1dc997b665357bc56a7aca09cd98313a1d65fe3a623c4d9d7add4d50c133ed3531ac78caa3766e9ce101f7d1d11a4c8fbf1e8af06a297e9e38efc8d55a388cd26843a2bf8594573293dc2828a5632ddbfc4f70ac4654b72708b28d2dfa8cc3d35f4b7fbde58907aeacca1b1d36d26faa73ae289f3719)
(br 166
(pk 8 27 0x15bbbc20207cab537bce17d9952642a186eab7b7c69314d081f78996dcbba338e1c87bf38c4d99478dc0189cd8e3bf63013e32bfdecf7ed7a64cbd4aa3155add3ce333bd976e35decf18bde7d966b5fe235f84cf63da0cad4f016646ea347c68265bf1f580edd9e1436bf3c23536695dedd1bd5a1cca3b7568711b348552665188ade207edc76bf51c12dcb7ab1710638bc06d7bea4c75991bbad371910e0e65d9178b37b2e90a3a93253ec87b603dd81abd312ebc58ff91e46013121c3d371629e385eeb4bf11c1b9)
(br 178
(pk 0 0 0x0)
(br 70
(pk 1 0 0x7f)
(br 176
(pk 9 28 0x1e249bb62c73eb01ae486b7019379c2e71df9c7464db3977db19dc3f474f112b0fc6e60324a6c2eb61245f0f1273739dba2a5f994f1e34d854749484afe68acf09b55962e2bd3aff63f7cf74fd818c1a0e6c41bd9cdc31e209b910a188f65f78f3d29924364347761d325ed88fe6cd2b97592b74869b1ae421b33978af007472652d29256bb848474e2ae7d10be874cdd2615bb0b89552b64a672b1261b520d465565ae418af0eddddc6ed77637448bc02ed90d5a3f99288f41bd9efcf339ab720aae784e62e9b135e738f7f0f6d3719b200f8c8cf590d0e2180ee5c24498807367ede2c6a132aa46a06a4a28d21556438f7bc57e78932bd33d53d218bd9eab2c4851db723cc49be30999658b8d4f4ae3ab2ec4cb47faf58637217165a6c0cb2215b7d3c64d15ed134b068d5b8b1ec493e15c80c62139af3ff)
(pk 8 21 0x4c5ce2f52279bbac07ba6ecd4921620d2121924e3219240827fe2b52c06ce7fb5edd0879a96517f4b153757f4621f52a55eaa0331813766a294f75aeea739064928cdd3754899466eca098a9d6826ecff15ed565bad4b8fb137487134a2fd0aeb248544fe32feee287109bec39ff89c646317b16891ae3abbbad66ff212b80157e32541d25f21518e9b16ff6543e5ee65d892ac974fb23))))))
(pk 9 36 0x2260b80818c66e31468ee3eee403eb3451a9734e5ddb972d14f12d6867b93d48746dd1191b6ecf7b2e56e9310c0c6e3d37486b31bb54aa1975a4ba17acad6d61362cc667ab07a6751b778402cf65b54546bbaca8b6a2a73d96692b45c363716dc2c5a0cdd62ecce1fa6583dbb5de1c84dd7098ccc2add9dc1eab7b656e895b2656dc82f4f673b67b23027830dc1dd66745866e1439242e372903d181521bb65ebe7e709c6ebab4da4e325f8bcbf1b2167bac861350baca19ec859ece932c4a48c776bc4b84ddb1dcba0da78f7ba0dddc846752ebe30ce5ed790a2c892b3ec2a8991b7f7621a32e5bb4e19b8d7206a9eb559eeb8a034ca53a1e101ccb5a0395bc3191a2eb7b1dc3b135c99d261b5985c942f59b4495483a3d0d92acd7a6dd9a8237e8e85c8557a4ee5d64325a704dba195ec7ab3766899e6c215ba67e143aee28c6d11460e6ea8f4476eb264b65de313ef4caa46a60c3422f68f18a642895b2275e5fb29628f591952895123d0ee1c870bb3d5858cb2af843d36d1a7f7eb498e82d9a4ca0327f7221d7a991e263dab8477e5cfbcf52bdc3353debf4f1b9c76e1882e32bd82ff73))))
(br 121
(br 127
(pk 8 31 0x6ea091362a710f0899e9dd12bbd35f54d3771a907ac62c9019073cb1fde759d642171db33ba8f748e4306aea7a4a87f5758e53def20e484373c27f1a0ba4cecf2d0b17a64592bbdea64a7b6c477d837f55977dac97bc2a42f3a966501a246de78930e173556d079884b24a1732e8b1281a5d1b8ae8e6db9b54b79a42cb8c3d2532b994a97bbbe2ceecd1885ca6870aa24b647ad0e49bba21ac19ede71accfe359a1c57174b8db60dc71459d53281ce161562cb1d2bde8723b840b4ba2958073f15ce3b24b8ad3f251ba242befa2b9b3d3f03508102dc69a99d34a66d8178370808ad3f188ddcf442b3282c6e4a8ab1)
(pk 9 25 0x3acb444ebe365a69c607f0671e785b0b35c89650cba102daad12b375624d26a38afe605b2cacb11ae7ddc90444e85ab932df6169d478d6677485777bd59e0450d02c7f56b44376ce6a1f3a7d8570bb921f422e54df8742acf2d1ec5bef0638e674a41a8a73a652d9f62ddf876e467d1d51babf9a9944e70b0116e7ca63b454153a5ff6cadf7bd4157d8a6e4a76882cb65643e872c4905bf6cf013ed72292bfa2959afcd167589cc2d0881d915f3e8f211329247b29625fab934e9964ac2bbfc21d1091a4eafda2177a9373c89a256295b33d29378c03a91d212bdde60cafef3888f0350fe4d16a13b4722959a6b2f0873c64a4b85bd60314e19f912e131766458e365291bcd22407e7d29c7f44f5b3554e0b4083aeec1b3ca7e10b5f65385d90ed73d76cca3d4167a2577a39d1e0f407e7c2cb68a1d20a57a8ddbe490aa255c9e453f87))
(br 161
(br 163
(pk 7 18 0xb2f64d35d1484c90f47b0febeeb33e465fa5c76bd26bd8f4fb15ab5857bc864b955d235d2611cb16f09350f46bb2e0a1cbe101c8c2306886c9d3ea65df886c70d6db344b40d7c69a9545a8f045335d0e65c79c77a12ebde36d1b6cb32e368db83c94f)
(br 183
(pk 9 24 0x20e649a8f65b82947af64b8ee39a5f1be4783042ef91a9dd3ea18510f7ba92fb0bea2f5ec97b2332bb25dd297d06ad617ac3947209ef752887acb219bbc661668b4b3ec4233bb0d3ac5119724a8c78db3322dddf5b0611a11766a09d925f26b04d60857b234d62459ee9648d1ce5935af5128f37d1cd50690992763d66ead9877e591c9d9d6424a972092edd0e4ec5eac55f5b251ce653ec3d2387f03776375eec9568e89f53766b453efb69c23cf26a22cfa533e4d424f969ab4b3efa9974e0d92edf4f8b8aacca43660392e6b218370e4f91c84b6d794b231e9564199d091337e75a14fb78a1df6cee8f6cf2ccd41497c6b21a7c77bd3d41e8b3bbdda711a0a7c4767dfb1107b187cbb92f94f6423391de3c6bd4e39592d9be4d9f421d3d5dd35f040d5eb451ce1e8ffc23d887c2c2b2d833071e176a93535a259f141ddeafb486c1812cca6ac8733526a6b44b0acf6d)
(pk 9 29 0x3a4fb9ecb0f4cebb43a0af5ef13e293e1afea523bc1fd5e85868f4c994515e6b10e59837d997353a5ea6d8e4ee11a9335665c9f266f44a363064592d59eaf6f7818e56bb15e1d953c3d12565c6da14d4e97b264763563d3443d43a0e58ba526ddfe48ab210ee0d594f5da1c369a87b638fee1ea6bea7db2d9e35f584feb108d7d2cc87f7bcfb0f52fc62c767b2477a789958fea332c7bd59324d625e97c3b14ba7cd412c7876649ab6db4fee7a88d2e60c3d26d91ed2e59f5136cdf9639df8c29b0658e770f543574b0a4afa1af1ebbe332e27cb594e31b0af262c91d5995f638cb69760dd2ed12e16817ab664b149ef886ff74d4edeb10957638ef2d928a86a21a8b88869c77e650daf6083bab11b6c32ee30d94ccac19ec9f4bc38af1df2433b0a39e312e2bdec7a2932e1b75e58b1cba463596d05b45b16c5dd1146d9a9191724aad17da7b10a1ec847833273c8f35a18d12ccd4b4a69f659b5928acfa71be573d4768aeb218cd6641886b179c3607dbe27962d15974a6abd7bc06a86afbf1d2e77d8ddbf3450dbea76510f3de221fd1ba4f579f66525c85872de1)))
(br 106
(br 176
(pk 8 22 0x3757a7cd726d7d3db8f76b3038ebb7d6bd1d7c75e9db81a5582d07e69ab959c7934d7b2759b5355bbdf9e6501fc53ed12e96f26214dde657acd3f5b8f65deeadcee5d969d2dd5bb3c7f1367dba5dd968966f657cb15ee4e6168b8a3f75991ada23ab95ea4efb839cb01add9eb9f7845cc57939a85a15eeacd6f57c21dacb9bd4ae8f2a81d571226bdaac59bdb45c63b575dc5)
(pk 9 34 0x58e55a18897791afb81f9f8452afd1a4ae435986c39df2c897cf68f4c39cc9c33e1ca1384731ed79566e7095e4ce12cc8a5c3711859ebd8f4eecdaad08c9a7cabcc1b1ee7fe3ba892ac46599fc10891e4aba66523688dd26890a95456745790d3f2d044bbe69a831c6e39f52c35762768ed1ce07c852508d2e29d17890c9a95a68b4ab967d897035fab9acc89553f7eeef1c8b411377623b9558541369c33f30a72e9317566da680f1e49a5c5350d2cd348c5a9f27d081b41ebf7423cb1fddedd8b2c31d3c9fb98e54b019329abeecc8d64349e79c2cf8a73558463b5d967db32a6a7cdf4255ebc1bfbba6fac9246148e6a5df32ecacaf0aa2534e9db4490acc3615ee85474df42b524fdaf9a21ad6780f761dd109377653c8f028edfa9753e4682cc9afbb9309aa62bdd169777e1b3b4671ae1afea650d9050a78f712279d0aef402aed126d4f9311f76cb5ee7ab87b169ba2316f5d94fb4512cfbee3da3e2f18b23de5996afc64bb3eecf269788b53f36d56222e237b7))
(br 179
(pk 7 25 0x1084784724d31012aaf4c2b90bef09e98a40beed952df6955d26588d696fa0265fbce7a73c220e255e2cb337661a045366892ac797a7d60143bd3578f2cf1cdacf6be82a0e20e240c7eb252cd6548ae2179834b3497d74abea6a8b88d70fe039e3d8db43f3b900cf8e7ea3acb16d56b12243be73d2ce19ac6acd24d9f2ce7806e59f7e9c8b56846666ec100c5)
(pk 9 31 0x1ec45919627da6acdbe29ad05437c211930c5353f2a8477f5e7a88dc3a20f7be930b98b8d944ca072124cdd967db45064d268dda34e73a1c92ee6cf410638dd99789dada279abcd96c9b712b8486b78a09454b2bcfaf78512bbadc853576c0556bb0938729927c4fb48f8765bc471299ceec95263a6190e74cbbcf37d4abd98f5bb2a25d2522cb610777660d3e8f68b9a7d328e96d7eedaad76762ce1c9a021d3e62b1b90cb3525d0556cebe32ef3d3e4d6241d3b32d81486e301b38833cfab6fbe0e2120cae377592acd9245e88874d7b598ec47b75daddbbb1b80854564fb96d3e0771b1689297d2ef9ce83375770e43e86106ed7923dcd32f8880aece990ef5cf07a65f6c86c9719eedc5d910e9cd01e111241f6c86e4dd15647d5ef21855c6c92cee46b808eb3efbc6c849bb1cd834fef911c4a89168a054499494ce52ab1721dc6f16da7)))))))
(br 154
(br 127
(pk 9 27 0x2bdb44b7321b6d992bb2c38d3b8e36863b540a36accf8058c3cb253df29dab1a2eedea70986c86bd7ab9db8dfb3e722a785b6de3089ba331dc968d5b98c9e9f171b44bd78d5b26d25d9653012af0802b630f6cb130cba652ef9f71c7796e9e1d9181e843639318db06e1f1a106dea609b692ff436d6eb64f318e4877c7f736c86173325dc703c56846edbe4a9daf12ec63da7f90dcad4f988ee6336c4fbefbde1c604dbdd56b25cdbe1e1d8c48c01e7f453671bd6e9e62c9e42f79b6a707eabc9b6c9393e4f93d351da1057332789d3e458aeda2b4692c7c8ec3c71f936ca54f51a23f446fd33a8cae6db7c2e8d2a60cd4c726362cba52e3bcedf6bcaf09017891867c1e42f258ee81a53d4f5b37c1e652490a7d5af38965744a29b5e6c8587d578c44f6f4505cf84c03d168aedee84d969a81862ae59848869f02c87f5093740d3507f8aed84c84bc9fba6df108b803fab2572589700f4492570050cf94c63e704b21a7ada0cd5c54b20f0bd485daaa5bce891ad9279d18e16c24863133008a88b1ad167c4bddc4b80854b144831c6b4f1e7b2841338407744b168c406432cb7e585e6d6fb553e27abd920d5bb5)
(br 122
(pk 7 25 0xda4e848bd7a22138bb54af79ca5775351a24535b027e6e13bbe375beeb33371166775a8d1a6d7d1c9880e0b90c6e4e41bce76a8d74df930c7c86e79eb468edaabd09d6c22166f0186f3675b6cf8f203dd64b8c05463746b99b53667188dbf744df6a91a2ee670f58832716e2d708dd77925357b5e88b54ce62d136d9077e96dbe4b)
(pk 9 31 0x1eb31875f3022bc0e9c63358ae024bb2d7acc899be0f7ded85eac9de9d4b1af8e12e05d6b77349a8de41e42bb8ef3ec426b0efaa430665e2609a8f5e19f6c9c1af0fe6738da7309546b25c86136580cd47acf98c26ed8596ecb31a78db5bd394e0546ed93908a3a7d786fd3d9f394f3e2bd3f962369e545a7326b4e44ec4453dc64f9be0f2718b0a596f889eedc87d615e4e6e0e3cd418e0269f9de8e1fb2613a7e6cd7a7c2c9f29cbced0bc66e318bacee9a8ed24fd07af444db2b856d40ef4e6d809309ec8603f8edee333f3012796be7d10ae1edf4982cfbaf46ad44c4afd386d5a25751b5e6b5219ce86b501308aae7c24f7901c502c5ceb259be5344986220f7186cdf1d813dd1bdc2773adf48d9a8c4f1b21f1514c3c35d2c2e27db83836b3af3ac276f371c2b57b05a6cdf3e0d73637bd2c8dc96b66d)))
(br 96
(pk 0 0 0x0)
(br 160
(br 127
(br 121
(pk 9 25 0x76c5e4249242051fe84a883c2738ec5c1700ee7310779f4624cd10dd305a664f452ea0c33153fd491c30c5d5a5d27a681c628be705f163b62e0eba642057ec06f3ff91c17210f519e7dd0a94884acff5d62d163485389e3fff7c0aa18afce48fdd064f3cf35081f0573c438d22a828ab8b2482e1efd94ead8f0ccbc625207cb0ec660bffa6a8dbec5b2d74de7cc9348e3b689742af3b7d46335311ef57324a11983c060b97a96fd8eca631296fa2ab98d58b7f89c664207c8e437d26ab8ed4b179148a064f79d86533ce9232bea962b3fcef2794d358b00e29889fbc789dcdd68aa42bd0673f3ac7214fb293ce44da2d09f67a43058fe3f64f9f64f50be263a2ddb7f8bd2a272999877351b4d73da179512992476a58cc55ed928b2477d90eeb23f89a94c63649701fac5d3bc710a85d0fa8c771e82d263ffb0aef1c97535bd0c2774d5eb1e2c88ff6b0283a79fe270544beca1f32e63814f683a8f9e8617aa54cc8e3b0fe4f46913aca10bc119ab87fc1752f78cc2f13ffd2e469fa47088799fd6161980e2a6179ca61997a6a4f1ae1e974171ca126b64072723ee8661fd461523974f693d1e1eacc55b)
(br 106
(pk 7 18 0x1d7cc532709f85ef06d8679dbee175c543e057acac6d3709cb4e3e78562f67818a6f3e585a031175934b0ae3909b43b8acb0f14c14390b37c5e4f1ba96e3ad8564d0b3349785e0617adfd)
(pk 9 28 0x14350bcc3f21e152bc5b00c830f17f2b2427ea3c65c4bf303c4e2a429ba1cef3b6cdd1dcdf6df186d93b081fd88151718d8e1689d0cbd0cd6c46d103dc7e49aae6fa13eb469c2a8f6bfac3130e79f4c26fe7a98bd4259edb2690a79ec2b1d8379c5bc21e7ad8b29bfc9a4fee862efb591a93d1ed9e8543fb8564f2f3b3c864b87f16b84ce3117b45669f2c848b2db07be8c5a34e44df055f26121839c972d6d93217c9ee3a2ab5e7478acdfcf05115352659225c0dc61e35886ac767b061ac6d9390a21aec58301a3d097edfe0bc512f9eb1c3f9980fe6e375b3e5417f9a71179db4e60e3d6225790ad81f36a9e9d7e406df4243f90f0a1fdf8cfbf28d2848af4791e4d4fb6eb6fc81f2c43cf25607d901ec94d22055195daf6fa86ad9eb8d4c5b551b4c9613ec9c07a5c2e8d3d619258ad9e63c3c465562ca607daf59297fe58431a4b16f93d74dc74786d8b89eb65d71daf5316c9e8f4552c664bbac845f64d1618868c7db2fc95dff9e344ed96d7acbfdbfe70b)))
(br 157
(pk 9 25 0x883c2b913a2aa5c03f79fb2d23d062aa932e3447c565e7bae9c0f159d88300dd697b23a87d9e38a638cc76bbd2644a72d11e3490ee70763c5a0a0191c847535a2c292e7d0f37fce4330a999665d38063a7d977fc8f8a331d93d86018df9a3a6dbacaa3ba28fb2ba7269d91c8d75fbc4b88fed85dd1851a3a53bfd1bf585679266dbd4c246ee846adbbd1b69a4fb3ce758529f3f7c0f22e78e2c290c7207cc17fd1d6d0d6cf17bf68a3b00dbe8afdee807fef502bde4737ca456134f3cb168145e01a0ccbfd9bf159e7efdf4e6d2ee19ffbecfda79ba8bd6224afeda89a441152997ab3dd66ea185352c326ff715e8310cac4346a27b6858fb1e612c5159965bf6f38bcebb2f2492b8eb994b7a8b43f9f6317ec07be4607b7ddb0d916679289323bf1c83029c702dc7179b6393c348ff649baf02ffc06c18b5aafdbce36f9877156cee9ba8f93a707747fd5926fbc5e41bd5fb6d23c6dbf6391ac76dda76186b3bc7fbec8c9c3e93c2fa3c7716bf6cf36c47a58e83aee0311d1e466d220c702c8e3f89fea13c2d6afb11cc46d275b)
(br 166
(pk 6 20 0x7bc53ffa3c725a83dfb1aeda0bffe69d62f91a51f7788f2617a91da3c06475186dd74e3b6bc6652bbcc2394d49ef94f98abba0b)
(br 110
(pk 6 15 0x314a91089d6584feb87ffc95370181eeb8a039d86ea60b3ac8c231996a746e7ac796a0b4abc86e2b74a6da097c4c7df71c74cebba79ed6655a3b17a381faf)
(br 122
(pk 7 19 0xcc3e7a2eb32f7c5e52018353403f701eff1d4b29b23705a3884888efd1712e6d4690a28cf65471e2c9c761a38c7fc18712a368f1d34b1498bc85fe37028da2efb05ccb0332974858b1b9628ff23c858b42de301f9c6d57)
(pk 9 33 0x2134fbe312490de22ff386c619d263c9b5e3cf6ba253f58c6a45d6931d8a47fd02b3c3b7adf4049491a44fa53bacce0a96d90be59cb78ab51e5a9996b9e4d6129d6a8f8a7d31aefbc462ad2f6348f31da6e23d976aa77589bf629f61fd1028cc8fb8acb468acd8814864bd3ebc2d3a2e1d0b5f4af216590de21b1d49d3a8c7123f3c47f33b99fd675a5c0ad1e39beb5759b6165a82deb05122fabcffeaa35b8d851d6799f2a47a91d8eb1737cb11c48442f3ff8af236a5a9d67f3345d7fb05d96567fbe9ef3ee695d96e303859e4dd3c955a88b6a0bfd75ff9fe434ffb1cb5179d9fe1602b6c3a0602ff4a1a98817fd63fbdb40f14f588b7d4c2d47bf6eb1bbc42a1b4990a0c9a7fa79c62e71c95f7cdffbfe3894f9ef27fb6876d46deb6e875f462dd9317915d64365b06848ebc5af4d36c712b29f32d5068e4782d35fb155aa0617dfb0daef49b2dead10351d679b66171f31a36a225a450e702bde16a794e85184fda7b68aa8d278596ab2e343e0b7bd4f4554f7dff8e64a2f5ff569b5262b6e82d4b3993c2f9b65315740b3b26a9934da17c62fa4f00c576add05a39fb4185517f335))))))
(br 127
(br 166
(pk 8 30 0x5bad54adeb6cb163899df681462ff3ff3227812593724bce150d85e2e178985e5914ccc3cba17ff96221fd0999c75d9b50858d70f620794c556cb24b85f6e4322c6e824f33bfeccb72cdaa12340fe5af16e130d94cbcb22f8d2eb5eff47235d66f2c49a56ab1eef0372985c18ec1b0b167dbb171aef7580d5ef7ad77c5b007ed7b764ad531bf6509679a4b74f01d16674114d6484edfd3ec696a8b3eff99cccdf04ccfc9bfaf16fdb14e356a5d3b6eb37a7966b485af7fa3ea861eb8f23447595790b5e3bc773db8c2d8bf9d6a427e9628f12fd65bf90b)
(pk 9 27 0x3b7e518e430f7f759a962b1e43d099ccbf3895cb15166b662fd8cb5b5abf62b1716d486c8ffa08fd536bc6bf2d1cf7a34de534d54647370aa3336e0c75de5b82e87fdcfb0a88e10dddb9d6cb7e61e65898590107c022aa5a348c56c8b0bb7d4c560cd8b665967db7cf6c2adb9c50ad6d63d0d57e588597fe2e2fd82e3315b54dcad02417132dec8c213e36643cf7ef1be2f4e37e340c5b539863c66482e6dd11cb0cc4c7147ad9cf45f48e4781ae9da96a0f1d91caab716fca2acbfc2facfd95e059eadf290a91aacdf41c6265997beba6703ffcddb54131aa3ad95a471edb515b8f9967ed11de564dc2da3b74362b298c56afd8982f07abf453c5b22a646879863b2c514c629e584c560c20c705a987af4f61379eb02d3486c61fd91bef02bce0cd65ea0213457bd4f56c16589eb1ed9eda825d6d994255ea5855fe42d16bd4f40a1b6edb8b60abf6a68e05bf74e376c91a97031ab6a20e3dbc03efa3b80d6c2a05efbf62b23806078099beb456398c276a1b18962a77d856e5bfc05af4559eb43e588ad8507a6b602b539efbd8568b5e8a05dd377ce7afda8f43e1))
(br 102
(pk 8 25 0x61f0a38052eadb5eb24732a4dc7eb5982e5b59b8e9e0b9d6b153a4c77e815eb1d09c7826470badc47a711ce9ec9c79c8ecb2a96d67842ceb0d82e6cfa311382d9c3de0327e6cb5b8236fd60b4539ada63e353c697c07275e9956380cde61238cb4c89bde7d96e05f9d5c07a3d911cc784e12d80dcc09007cc5c0b2e9548e4d9387463cd3c3a53cd8f4c048ddaae178add5ab1384163113c4c31272cbd9771d18bebae9c75cc7a33b6cb32fce8e38e8e31018eab8b6cb15d1e08ce415b3757ef94e59eb09b5467734f1d10ab82c8e2bf9d362ba6dd6062139b7c79d71429c8f9ce65747112470f434b443a06fa5be1b5)
(pk 9 22 0x138b25b14cc526d7878aac96de73788a6a17fed996595d1f8453674d92a2736cebcb0295cebc291a23e7023c2052b962af0b16c6c0993f88b68d49c7b8d37be298b6270d93dc682df3288858b64347499069b37fc7e85c2964e22a7b217688b71e836a4dbe86f46abf7ce3271986cc2f78f3d917be96ed425d7a7baf79854f505b636e4c59b5499844ebeee34da363c2f17e611edb7d308096e90cb62191df5d76bc20b0bc51d66bd6d09e116d3ce7e716e0bc40a6a93c9cf7f1843e10b0bdb9be13b6d6a134495ce7af07a6d6ed179c0229d5f1a9341318e90c65c69f650d3190f98eb30f321db94ef653807ce3bb54868bfb11de71d984860c76a9f66d86dfda0663130282690fa71bd96e68abd3d98db6438f165ab4e3779a9d14c2f5d102bebaed4477d6bcc32137dd6d53ac088e868fb2593bc311d039985f6a73b72723c07475aac827ef09f7df4b2aa46a3c27c71e63c0747cd209cd43be8a285f088db267e17d791d5ab8eb719cec9d96bd3b4ae8921731bf45369e7d172b)))))))))))
(br 146
(br 120
(br 122
(pk 9 31 0x1385187b3ccccf4779257fa6866c34e83b353ef2bf74c72523bff241b99aefcc33cbec6b209e6c50ea2dc76a82d2a60c7576cc64e2ac552daa2294cdb5b864660f5f99c6eb2e1f898459380add93ca74f58210b64a9e99ce4b2fca6c475226488b7bb61fbad833184f983f3a79515d6f222c2a96c20e4264b809bc6eafbfdd69a2392f28a67a30c31c8ad6e217b76cc6b24e13a381daa9509fd4eb33451089a96753519d343aad4227a23d2dd24df2930a58cd9ce83c8f3e04e9633af95c33a3e10674288b0a0fbac922720d7e530dac8ddd2e693362572388e164d1493d22feafdc676bbf71e1323db85d723a2acb193a6a1364b9b552b9631a69d3591106534ea9375d967b5bb99bd3f7083ee57d340e289cafb84d7752d352aa282daa95213b0d51ca2f0a4c84c2b31e45e6473a92a5423b99d56476aa73950329455c357a625f27d859c772aef4a92cd5fb75c057dc6b19872e5c90fecb75a7ebbde81fcaa136481d46043635a7c66f7)
(br 184
(pk 8 32 0x3283a0e6dc2cd3ff01009980c3ac23af917874d309bd59fd622678f0ef28476febb2c0d0cde5d20cd5f07b7924946b4ad1c81c97c8e969a646f1fcf2190dff4b45eff273a0654b7fd18dfcc34fce59460a74f29cfae7699e6926c673bd1a7354fc6fa732ee43181d9a45b8ecf2645e67cd2af8c6c9cf3f935d46f7d5c99da6bd33ef97a8dbe64e0b2395d7a398a4530bd2f7)
(br 157
(br 176
(pk 7 20 0x2f4d50fef628e4eaf6197d95eefb857a19a8bf7b76b10978ea23c5b24d3d9d5cc3b034b098f6498ca04e56e47916e213c349f0bdd72c1dbd729d41e134d2f4bfb632ce4856b9683a3b3930d8c9fd352bc061317ac916d31d41e1b1797a06e509a7dee65a2bfd5f15ed3a3)
(br 106
(pk 6 17 0xff32fbb6a352d7715f8eaf9350ea29868be19c327a322cae52af85531d6e0522f1d775905ffc7916d70fe3b)
(br 158
(pk 7 29 0x9f790b0fdd26db980c214eba5cf540a61098ab14ed6593ecf340d10cfeb23ed8f27014ccbf0d83df54b1767d162f78fdb3995586418270255e1aee4d7d20cf2a4ec42a5bed3dc3f87efabd22c79ad35)
(pk 9 28 0x9a7426d31c8cca57e1cff90be893fa8a42ba59615175f68f796845e339d26804ef91168a33a3332c37fcfe0fb8770d228a5d54f583b200999779c9ac61aa3024f4b245b0d75adde75475bb9968aaae3830c5fff4602b719908e2e52984406630dabe1330d86977d18cf3504e961ae4ce9efb21df279527be69e42a1b750e82f18675fe8b5dd9c1faa4d2119aeee60f3a94fd01b7509f31d2983c3909fd0e509273b0d028ebd27fd1b86164d4289ec4e3df374afbbfb84c9933866e67b2bbc87dce919819d2721161f76aa6a440fb93d8a71cfb6689d141eff5de0e9ef0593d9a1d7e99ffdc33ecc714f2f9c705ddd083b4ba30859cbc5df465370c0e50d0aabe98ebb9d485860a82bfe2775c1f65563c31b540e9fbbb6fee5449920965f4d7a815dc3ae6d54d16957ed70d64c334cec27591151951737b8f24fef3167db51212babe53291493d09ecd6732fa0c3b7ee6327fe625de42c2b450a986ff17babd47f85b86134d6ee0a8ebec99aabb8540ae9211d7da3adfb9988bccce3a0f79b23d8b45c4c6f55fbac8cdca41a69d41786c78dbeb91e6b0fe3b2c81bd))))
(pk 8 42 0xd5538f1d23efc47b2de479ac76f508f1fb0ac93227acb018ecfaeaa31e67c923884db88ddfb57c0e75ae8e43f832756e4f9d9d546ebcd11e95fb1dacbe8e91daaa60bddb1c810f26ac937cdf8753923bafef23d3f9ac8f01f617d7952032f2f7cdccb7847b6dbf99146db556ee6ebb33348e217509a8d77c18a5140335fb2646b5527307ca1098a6f67814e39d1d40add6586b2c0d22cd2cfec9d3534ffc47936fc3f8edf5e47515bc8f9fe549a8f0286c75f5145ae573a71ecb34f7224fad2b3f1f50ae76b81b77793bf6cb028eadd4ffeb96303a31c9baecb15b0d5bd3ffad7bd16e724de6635ea55fe2917f29f61fcf70b))))
(br 108
(br 192
(br 158
(pk 9 26 0x57d3f0b7c3a67456271ef614db9f43badec4f4a13ceb862721f7c068fdc620d620f21c55ea43f8df83b3b53ff0db887a7fa37224ea871ee228b19b0d4fe275f9cc9e9851548ae10d961c419b9aaa5f6cdfb70fc1587e84ef88ba88341245a9ce696ec3db38b59ecb5bbae7e19fd386a6a1fc67a5a4be03de8d8fed6eeb279da65aef98f7123b4f68245b34fd939fbdf13c1cba574484f34bb1f94b1553a3ce18a4481df934e8ac211bdfa6984062b1dfa9f2ef3c946fb3925c29ab98f78499ff44e152529034c38657b86f773ff239bebaa293fbe031d478b97d7bc38cc03bb20913ce6f752d2883eb3a4f61fc853f271691833d14e1c08dee8719e89efc8721d5cca3129fe11ed4977cb97f3f087eacb20d3e7bb72ec49df07ced09d29be430f2efc9e57fe24ff3c0ff86a4bebf659da0f4d57b37ae5b8c30ee153b867bd0f93dccbd1bdbabcdf19bb44f2d21fc487bbc4f2322a2548ba4fcb3867f7273b5dc1)
(br 166
(pk 9 31 0xaffdb2dca35a2928934adc762f4ff61fbaef652dcc1ccf7ec86a61bb2dee41544f68f3968ad521adc3ff19063c5d9b95e42b9bae0f0ab8fd49afd9ee07f10c734bb25f06dbdadc1ffbff0afcb75ca63dfec7b1fcf2156d80e4c8dfc5cbfdc9a4dff3983dce1daf2c1fba9283df5ea3b5ce1fd089b9ef790c72d57a8d68ab73dc6375cf75bbd8aaa6330872e087f7346abf80ee1291fb6779737499437f54781e123b59e595ee65f4343b949be207fbb454d6f80e663dd743f36b151d5db0f17704edb3bc9d14b153ecba8707dfc9af51d718759be47b8f42269990ffdf80697b4d47b559eff19afe5e65aedd7797f975ef3f6769f5fc1f979968475fedef3f0af637a909c68f07e6f297fc126bca136dd77b38fc4eb986b3bde0f1d439e455cdc79e78c97c5e1bbdc33bfaddca1ce0a86607439877ca5cc5287bf97fa5874e18a3773673c9f7aa6f819be5e43afee61bea90f048329034fd14a52fc9ef718ff6d3)
(br 154
(pk 7 22 0x25bf22550efebb943ccfcc30fea74a1475ef6e27bcb4076d844d35ff847572bf69fcb3d7ac69bde6db84862afaf3089d25f9187c564aeb1b9497eb5c522b9725732bcdb6146ee37adc8759fce44f7aa25cedc9fd0fbeaf5cb90d6f76439b633a78cca5cdcf4948cbfa297fb9a7)
(pk 9 31 0x8a7bd0fc10a27ffec1fa1fc2a6b0e0372e370fed86afda7def10d58fb9de53b6c8b9e65b550497aa7e621f82de37f581a8878a412a5877dfc1fb95ec35350a2fdb2c459ed51ad8c3be3cbf3aaec764645b7229c91eb90729f94f797f0e0fdd77bfb8e81c46753df3507e990ea15ebf6bd35da7d3cdf6997f0750e0e756517eddb2fe2a9db8c797f024bf8d71fca744cd14f7ffe11412b72feb91ccfe0bdfe9fe9db88d62d1988aef30b2e6a1d4523efeb9732a94e5e3b0febb30b2d8c9fdf61d012e93da9db8804fede57a69f5da7972ffbd1ef4f13c8a7f03497466dc472ff01a28ac7bd3d069f789359aeb73698cb8921dcda6391a61503176290e1543ee5ec4037b48b4e43f88bf87eb976f68f14b948d4ceebb9aed1f3487d0ebf6f1a674a1f3929a3cae3be7c5fc1a9183c25393c89bf89f7a6f76caa2246efddc9de332d669986547d3d94adc6e75dd6e5cb32a7d0f97f34cbcb581fbce157eeb6f014e4894f11897fe096faa4abf6f11698d7b4e2783aee7e074461dfe6f857122f31b7147ea88d765db09fe84d34ff5))))
(br 210
(br 140
(pk 6 20 0x1ec9d7e7ec670ee5759fbbb09edcbbe650d4488aef5e8e68b734e37bf6b79f9ee3de54c67abfc2c8f23)
(br 84
(pk 7 23 0xe522bde1051897a9a6273ad84e6e137db8eb7330cef4db5c4a84471e1ef84844e7d88847948feb1b84ed31bfafb5111cf0ee191ed32edfc8ffd8bf1bc7a69a6e642eb8a75e5476bb0fe9fae4f7)
(br 172
(br 102
(pk 6 14 0x2dfa95e2bf37a28f5fd9383c2b13afc463c278709d7eeb37b9798b1213391e7bf52f6fcba160c309670df954e226fc6a05b985f72274588f3f)
(pk 9 33 0x73255f817ca15f3d5fcc32d73cc49da2658b299da06995fb33cd870c3448eced67b956e41afe42cb5d20966973d2fe9aae0b9f2d75ffa96b9b9ca879f9349c43c56d6451c38922f2bee0b7aaee27212f09c23351c18575e61c226730c76fa1fbaed7478bce1e19cde4ce0699a277ec1c44979ee22dcd4d1625c73b4cac5b2c764a84986bf39bdcce609b5c9a479f16bc4896b95912165af8688e1e36d6b81c1a441f913a90eb7c8eb97a83ce12f3b4dac895d14ea58b1d16bf0959d7ca2f0716b90676ef8bcba618ea7ef42f427f747bf6b5e6815619c770c4a698e289f47c4b79133f3f6073f674c3497de246a2f2711c440bbf078bcba3b7f05307e679bf912c3028ec9fa7cac15672eba4dadee114a98d775fb9e94ced0597e7b3b41e734b8883a697a5e8902dbc53f98b0f7383a07b5d7e9a6f4fc163a67b96bef93f5fbac4376d62c6eebeefd8b97ec1cbbea30d1645472309d6b95c8e5dbb01efabf522b02fd445a39c38246e44a51324b344aba9f97f5af761d9180b525eafe3a6d83caf6bb2c6e5ce5e2b30cbff0a7e6f07047727bc65e253fe506b524fdb))
(br 122
(pk 5 16 0x1fb8f5aedc57ee4abbaec76473ed3f0feb975d2abd)
(pk 9 28 0x17f08e789e10ef1446e3a670348a6d7252d78722beeb7138ad3f82f03ebd0d7d6b5f85d2eb9cedd7761b1275dae551bb3dc63938799a642bfef8753432113d80e724269b78851eefe7bda6424e09dccefe51ef18e297a0ab5dcbc2b70bb9c72bd57dcca8ac1a7fe6eb0fc0f21f7ce3fd2eec375b94bb9cf08f64fff1e37a289ff605caa7eb95d974f703b9aaec7b9741c5f0e74912efae5caefb6196effc9abfcae2d76c5e4b9ee24b5f97064019765f72878a45422d77bdb9357490a29d77b1785474191688b785e8abb0ec490adcde9f9a5d9c805e6bdcf32399775c0d31bb7ca0fe7e395141ffec07cb98c34cbf99e22f550a6fdaef3fa4be074d012550685f4b2fb954c65781c28bae2231fb8127dbf734ce19dde803e5d7255319d0d72fbf2f7626debc6d72edee0bc1a8903dfc73ec5d725c6b0fd1ee5c74f65d0383f8a0fc88b56bcd4e60a8db1fbf7145a73b739cd4e5c3f34c88a5cd5e2dc4741e9f2b8b4bafdbdc7b5ae7bdda7e43b190e44c7b8edfff6506bdfc63699cf093e8939b4ddb20c70dfa94fd6b8321f9357bbae5fdfde205256797ab5eec0ae787674973798c8bc25518b3b1236f048ab9667834b0a37ee597ccc29ca7eebc3f9a7)))))
(br 102
(pk 8 24 0x658bdcd04836e235db1a92afc833f31ac38061fb991d726d9a67bc9dbecb6793d8c01def5ce54fe5487135bbb901986658124ca54b75dcfdfb19da689a713f2a9c9163bd7790a24c6955acbd29d1233bf43e0ab1add9e958a75c8ee92d6de5ebe98ce58265145897c4e5e9395324d5faa8c7141e0398dd44f872f4d622432d6cc8e42c4558b7d05cae6b71832b064726311385f41972afc4608237772e5f1ec445110481c42de88a1f4498de258aa9b68d4f647248adbe4a8711ced3293da6a47391f57bcf7aa9ca85d3cc2cbf7d0313503ee72677ef842f9fcc2825743758a492df07bc4ce4ae5eb9cf3c2b151be16b58f62f4503bc48e5ac0d278f)
(br 201
(pk 9 35 0x1cd3c44578cbe14f255f74fecfb5cb5c7e3dc51371024b78a7483516be7ba40e2bf848c1fa2fa9cf9486eb15ee521b3dd65af9602d3c86a6e403a7bacc22308e2fece832faa7ae960dfddcab92513ec457a6c343f8515f70127bfd5d68a06a6b13c16452317c11ee4aeb728d6cb9f80fe2a7972d303888b8aef17a7f34cfbb75c9aa2ad725728d7390bde98af202428a7f61abbd4b216e2fdb95d6bbbd5346b415ca7e075ac3df927129983325def1ec96fefd91c9c275adeae6b776d3553aef3aefb14aab90593c458d122f48efdba4169af08447e894fe6988dea1cc1758554fe757f19cf149c8a410b571c21670c511dae3ca1c2dc29a82fda28b1fee9fc6e03db87ebee2702da6574f09fae7589d848a334fdb5de5caeb09f17840b233df65c5e27b4c0b614d5d708c9ded01ce4eeb0fd12b5c785ce4e8a1f8720e699c2c2cd4164f8f3da4d890e48873fb13d5c7b23c9cd613ae9ee0fd974e3bd3f6f)
(pk 8 34 0x1141788adf842f115de2895416bb9c20a2ee55e10fd6fbe1d477d257902d4be66126a2b0291abcbc428ae773073b3caa19c3f5c110be58f2d60e5d75ae8a358350fea711c11fba721a9fae4f723cd3270b5bd5148aef1ac6ba7f75adc07e3c16b911a0ca8721cd3ad74d574222ab9c5309efeb4fef2ebaddfb7a84357f03e15451bbae4e699d79fa5469c15ca9d8c539edb880f3531b3c751655724a9193f34dee10d63b6bb2d3c47f0b995ebf73eed76592baeeb72b3d3517bf63dda695411a772438353a67e179caf75ca7ec28ed382c5f8eb3c8f6ba0b95d6eb955357ed2a3bc169f9196ba3e6816b5ce4e13301d6b0cf4f2321614165ae2915d6c6456f7a16b3905904a1f5b89c13b0dc26e2993b4ea4fb99ce471795dcf416eda9d8c9e9fad7bb)))))
(br 102
(br 180
(br 161
(pk 8 21 0x35437b9a38644f294a238288c69bd9bece752139734c7881a92f9d5556e50d5a7ccc6618481ab7c3638909b733836944b34c6233974783f413c5e955e9ec974519a549f48f564afb9a69e83f4e9bee93a88c0b4606f99e3040a64d18e99ca46da7df8aa5ea7c39aaf54aa289fc34390c72a328c4b90aabcd922fe53e8d33d9ebf7a4c65572a649a83987f259f772e4b9bcf669a2839c88aae6c340e7d6ee7aaaacbb0d1d22e951842e5f7de5cbd0298df50f058b614560f71284af5d4a3332f7971d639ca3f7885cfbb163df48398b72f3439aaa0df8ab349b0e5e8d772f352695df727872227b7326486fa5ecfba4f54f47e1)
(br 134
(pk 2 1 0x8a75)
(br 203
(pk 6 22 0x5f87e1e8acf0d93d6e2b1d6fa1db888cbffa4a1d7d25d6ec35d7456fa39d70ef4a691a9b117b97247b65f17937ae849ce53704274a49c86c91971798de2cf72a25fb5ff5b0abd11)
(pk 9 28 0x93438a33abb893736ff8809bc618dd94a1a96aef0eb6cd8e4837877d119989fca3d93df5caeb8ddaae5c7b6f73bf1d74193679b1158b5be849cbf1c37b26427546ef018e4e1f34d512fdc51f5cba0a8c8e159d0ee493b94437efdaee899a5b8bbd92f79b80a291632e3ae521272f15f4ebd1109f148a6d915f5e2561cf2a3997f7127d5447072ddbf4e72910e6fce67afd4215b380caf186ac34448b4703b7c9f219a8901d04c6fd95c32a39581fb3b7d8b4907909066e5f08c30d51caf6f2c4848a9ea01bf6737e3efbd3fd39d1168241bae152903815cdbe6653b97113dba884956294abe47159cbbeeb11d196efae5bb81b9a35c049bfb37e9ce77e755dc670e2b44bf2a097adbfa6f0ab7d6ee962c84a5d751888ccbc051ec84a8fa43f75df905b631de8ac8e709d3ec293d777b470b1e931a7cd8d3805bf07abe2b78ba8db5274978c69f410395472a7439d7e9077c0771d0e57afc36153aa8ca6dc7d849157e220cba9e36e178a99dbfcca306d24f7b3a34a24db238add6df788bd6fd793e106e1ba2d180acee50dc8c37425fa910b246e362f57d3e3fbba8786e56df3961c879a1ba51ece93a9dfb44af4456b))))
(br 161
(pk 7 30 0x8e7ab5592566da1cea955fde996b97b07f4ab4c5f7429f51c1ff8cf669ba70a1ec86b2caa6d91c95d5e61a72a875f88e0a783f9cbb5494719a08eaa56ad443633df7415da4c85cd7e5fae97f2a23e2c82c9874f3a8b98769de89e475f93275449a6e11df838a2bf322bce4e95acc62211728d77f7786915ba4048ef3d9a666a3)
(br 166
(pk 9 24 0x5f9f63ec57dfd97325325fb78b48e23cf8979f8a4029987f7e475df8433074434cc1a8c3b186c856ef6267c4e663309b63a230d76e9f9ef0ff84637bcc8675dad6f1e51b65f98e4daa319d415dfd11c21af67d9e2db11dceef03f6dcfc75c93793fdbb941a74bdeebe18fb43f5d80fbfa338e7e31f33318df62b4cf2f8c6cf7f76a87f35ccbf50adbf6ab2d97fd0d7f71bfec31cfd2887335447333070dd5e32f4b85aa5fcfc848a999c3fddea74f6c65e51ed093f070a37b333a1d5f5cb090db7f2fdde4fdd721b94fb1d5bb3dd6e97abfb92a6467c9789be67b1bc47b848b79fc062ef489e932e7f5ca9f8c64633a132efd47345ba14939fb2ddb789ec7dc972e1fbdee3217dabbc9a4851d3659edd7d24fd4b9a7813253f15b924599d46b9e68e184a1d8d48601cf20cd45630e6ece69e4fd096eb58cbb94bc10e090515868dcdb25131bd837bbbf26d1937ae3193c7f0235b8e2137afd6b1eeef30d776e24755)
(br 157
(pk 8 24 0x755da17d4b116a793fb763508a2cfd9c976c64338e4d45f0fd71d2ce893a5eb0a3f97a0634e8cbd471bf0e2f9a00cc3d54490b2cd3e6186df1d633d49e227d33cd44889028b8782137e8130ca4f622cc814cefef6ec8e06bf69ac289f967a958bc9fa353ad324580c3f21a8dcd990af7bd964a37a2d15aede34e659c90e67ca27bd5ca82cc8e5f7cd22dfb26818e499519ec69f5d121acccf1e601a39350c02c7143bdea45a089e4981b72dce40a13d27ef8fa9e3eded390f29f4412ce024d422f789348e61d684f5a60145a24e97ee66a33f6011df049e50d20df71ac4ff513f5466c62091fe84122f2e80ef47222a76711da67519a254621b1c59f)
(br 198
(pk 6 28 0x3aeb72dfe8bdd284999086c0d0fd4ecb37c15fa8cf6eb9fb7cbf5ac8e235db9a28e99c19)
(br 182
(pk 7 24 0x1e30ffba73a471b94fca76874bc9b2a4d2f522c0ffc6cb07e9a4057b3ef33aa1d1272fed3c72ef6a322cc2fa8080efc471cef69f3c43cd13f95d72fe09d49922dc75191c86ebc906fea2f4a80d089e1dee6d501a1f3da67a80ba4cc11c0a3a1fafd3ef51269a1d05fb664046655264d675d929f22d5a673b534bd3aa3078cd1242f55ac8763379b6b7)
(br 176
(pk 7 19 0x5cb9bf63a279e3cd137dc2f788b794934fc06093f068beef1b90097cd10f3f5ad464ffae012e6017b41018cf0e2d7e2a37dbf21c9e5ad4682c6cb28edc5ac05bcd5472e49af1c9eb741bb21c9ed3)
(pk 9 31 0x11b24eafcbfbb034039619c98b5884c99ceed95db1daf3cbd76b7c74bd71979cd27e264cd472812c5b3d7624cafb8ef212d734bf1be58ea87250fec61bb9b0a4b87e654d5c66365bc57ef63eb3afcbf9372e459063ac1b2e5472813d9169f65a54746b256fe0a78cf4a8ea5acd57bfdb9b2dc659ea78f57b553f66b7593fcb8f6f517ee27ed434c33b165ddc4aa7a16648227fbdd6952180cb5deafb8cfa49f1ed7aec43f4a80f9ebf7f513f2d765eddc4ab9a7a1c5ebb71ca1acca2c5ae6821d54d4b5dee48cdfb00b19113d96d304f8295e965f21c1b014cc4249e561b4f9d48b71e4c4a5f851352e5f248dca7e9eb6e7b26959772e4c948bcb5b542a1f9f50a9e02fbdc74f88f580c1bf4b6c25e9cf5f89582eb0fdfb214840a35b54adbb4488c8b04b05d61f8e9b54a4ef56a5592024095bc72b56b1daefd97ca1f57e5ac5e238536d9e9e32e0f2b383ec10a90d937a7501dd98d7e279b69f6722d352a2156b11a4d767e5db9b968c656489365a7f34d5c6cf0e3fb21bacc603471b62befdccbf43308bc63b71b792df2a997352a1861f97ae1b69e27ba7eafc03d76f))))))))
(br 96
(br 192
(br 117
(br 105
(pk 8 29 0xb2e4e3f9a1fc8574a1f2b7a59e551ca1f41277b7a99cfa2517ffa0a7ddf2480bc24e2f69b710def43bc46a58ed7f1317794ae95175ee2d6635fc884e9e57c7b278f269bc7b65f2175a7cf4699ef4e3dc9f123a5266718d949c2a2d64b857a0309da6130f60253c88f7951769ca6f11ee3c1cc1233b5c0991ec12e90fef687c639fc7d8a80c076719cad5a2eb240601efff5a64e8904cd38adc57a3180c94668f34cdcade511172266356a4c4476024930993937f63dc3e139b992de894f2e44e69809178ec45ae9826b44609120fed3a719c767b72bebc8dc4ef71ec9944a3c6787ed77b40980c4784fb64b8c7b2719ee43315af592372484c7607d7f933854e2d6f24e54b970c13dc55424547d2747b4ee7)
(pk 9 23 0x13afe576e2fdaf54e4d2f7b8512b5c539a7c25b9b66993a093d6b8771202f94a878f694d5a69a9d6b88bdc151ba55aa228b725683cb5a3d6b8ccd34988e799c89df728db33d7f7b7a827ca5ae9e578ed7722e5edcae6f56ab19729bb880ef5bd15f4e33b7ca8a1f292ef8a4bbd526f3c239784b49a1fa55929326ad74f7684ed314f2629a13c2f25e70bcb786ebf9ed855b86fca335c9276b8a74e30b4deff4072e86d4ee16155f78b8d056ba240a066cac27bd857badd6b9054a4d9e49bede7e88497e589e7bad61bf5e7e413c45d6d939853323d8c65bf8cbf6ba7813337b91e458e69caf8f64e3353b9b780b1247a12d304cd35318427df3262b715ea9d2653cf3a488657bbaedfe51caf75ad16ad27b3cdb13c0bef24eef215caf2eb89eb5904dc93d52b47279c97b8c62b279ee4e1ee274e74dae0edfa66b5c9f3407e66c2d333cf775de5ef13cf76dadcbe7e0473e2a4cdb179ee5344b28dca5))
(br 115
(pk 8 37 0x229ee7b09a3c954ea5a8dc30399c927d7b4de2317bf734b5afec94a93caedc51e3b5d68cadf7d0fed72b5622ea55196bb387632fd1bae50fa543f71a8cb133b7113ed70709d164d036cddbe68e49cae2baeae996201f0b8db8ab50fa54954667388771211bec4f7b846898a2b53c77a2a09288ef4c12304cd5d5ea3d5a4d0743e034a8bcf7e18724a27dae89a73a70834973ba84609f08d86eb5c27af9d461a5876b465c4359658bde6743e156144bdc84ead33a1fb9dbe95034a286f4697bd95855ae0693b4cff5d770cf70d8285e5ac4d4f139d4575f3c1393c14fb9ea4fa6f9f86ecff1)
(pk 9 35 0x1cacecaf54246e9a954fdc33d31ad70dc1bdde7b113dea73f1b9465d953433d25b93b58ce5a4af59bc0e979b6c2afdfc8b2abb16159f343f9f6419d5ef065ca9573325eedc47ba157a635ca9c0ebde4eaf9545f7f2b4acea636e2bd04d0a41a9dea374fd127b913cc556e2e6de9e1d6b93d9514fd4b47d6cdb5cad2d756b098cb5ccd25f67dc0687d2ae7a391393f6996bf622e2d9eaef4496e9f9b6deb9738233cbdca6d9da5d7aabe3ab5cf7672dc3befec2b3c729531af5caa73dd731432abd4e13a2577bdc0e296981fd1ea78a3f29d2edf15e186aa61b4692a2329c5be2b21a7e07cbfdba0bc4bc6d98582de0c63901dfcd35bbc456bd16abe45a2ad79a8f098df6f8233d39d1aaa61f9d79f0fd2085ff87e938dcbfd39f5bd1241897e656bdc7d6f0cb3c2a4d34d29ced704c4e9e1eedfd217dca8dd7110f1d47d1d8f410fe06a8cfb1d96e07bd20d38894f7f1090711631954f09f67e47a983a89b28af14fc54ab4bfba41e0e6f29c7488a4db9f96e369e75dbe8f1381c834fced51919beb9370824a6418caceeba8c1e06923539755abf91694eb9da0f0398de2faa71dcf93)))
(br 180
(br 183
(pk 7 21 0xe175914751d26c29c229c9acb96b82e96f8e2870fdc63725064eb953c698588e05d97118e83d263713127c34627afea309e8e741e7543929a65e49994ea4ee727bd58254608ce8392b0a05f345538dce68e069550e2df079d46e8761494d36f12e7b25d7)
(br 201
(pk 8 18 0x1b9c2fa03c0bfaa375074c71ba513869cfad31d239e55f2d6f70fc26f07eeb76649c5ad5592728584e8e1384e8b07a7f698756e6115daf34751c3f4de0e3723c98b5d34749c16186695b8461073d70a09c111cd623a7f27f9a872fb82acbcc7bc2935d46c874d371ab836f4f185c357dc4e87354e1474d4f3555546ca25ae6e73392f69cd38a1387595e413e5c437ac2a8c1e615ea9343e03518e5d68e51b786153f84736b89e6e46ad870d9e43cf28e422b14f2917e8df26179eff274790cb948efa039a7d49dae039cead72d652bdeb19da6a715e7d7b5ea290a7dac2a25fb51a7fa71cfec98841e9a164d4510a9ea74fea349a38aa09878e91f093493e143f5ee7)
(pk 9 25 0x9c271c955b8b248e790b459aa30fdd2eba4d120928e97210ab7d143f5197f9311fae4283dd223f9e124c4ede13d1cc33cbd9543f5181d262a9ece8aa1e950ef49188bd709efe6f27ba4ebf0a24ebdae74ee264f98709cce8a893dad709e7f373a5f5a62ad3819252a94b7ce69e8a8ee51b0743646a557093c383c47420fdc20fceb947b5bf35e990adc5d247fa73f211d3c7b30b8d262627e492bcc7b19c3ba42c70c27c209c38275f22ab4e6bf93c6e6bed21f9ede96e3dc3f5cfa27065d7615d64d4f6f93508ebfa749bb88ac65931ecef70ed711de4025f13891efd7970b11e28e44bf598266a5445f4b9a1f0187e79b5c8cfa8756b9711baede26db80af786ccda61556b8d6eb3edea7adcde93448f7cca49a8e7d1d459c7ca2388b7d132f53ce6aa24f86f2631c47257e694b9bdf08e17b2384d825c66f2980ca56e95065cac9233a4975fd9270db93fa7873cc138714c3e1544e542311d3c0e7137343bd85826e17ecf2a453f413e687c27e31c80d2a13bd88f261544dbe29c2f3d721c276f05b4ee70fb554c2f331f0addfb09915bcd30fe9c8a9ac2b864a3a677923973dae2337d5)))
(pk 9 38 0xff4e893187ba75c954c63bc617a67e796f0593f9a25c363753984de9f89a780b65bd5fb7187e63309ee9e5acdf140993dea898751a9c6e9a0cbaecf3184b0f729fbacc2a121dbc894e1b698fb0e05b948bc8eae4df04c944a290ec6d5333c83a6e44bd038d9fb9aa32e9bdd71989f3f1acbd5ac8c11826afc9133abbca5be099783d36d83b3c43ec43a8d5b884a53139317f06fde267df32e8466ecb05782bebed7edd6cb1e98479edb11e1f15eba437b630eb784721bede26e22693b7270db43a1f737d67b9586935321f938267b70db9bf320bbccdf44d73932cb3ed7f648ea0e64f32eadc9c874fe6e6f359a61c2c6db6159eb711cfc238fa4e75a39bedc048ec5e239a69a7ee575cf6e11af54aae188a557a8a036bd7d556a9ab14552245111fc6bf098d6e61abf9a6930fcde264ff269c164fe5fd3f05b95d65c46baf5c31ac763bc47040cd2be886c3a4c75e5aa6d9a606a2bdc26b7a2f903a54825e0b498de94360d8892e7ba54cee515a4e7e20aa9743a4be59924e8d2adf1d83c0e4645333ca122db95f410390bcde83b136303e9d6b39)))
(br 180
(br 78
(br 157
(pk 9 24 0x1cbaa6dddc9e036fe33a989e9cbbe8e5709e83f236dd436cbcea04f3e222d7f795d3013ab8e9a2a3ea6ab5be89112f72c39be17fd37c550f6e0526b877e70c8c5529815097d0f11dcafa0d25fccd4630d23178de70d9c2a221f9ed0981f3eda78908a9defbd044f647d52b8bd7dd5f11c4d4b138e49e89ffb2696bbda6f0a99c45ea5ce67112f44a1f0e51efe26dfc262b332ff460f77ffadf21dc38915a8d5f09d1c3868e2f0357f5e9debf36c945f466c31865523bbce82b38fbe528e1557c5e872fc1a75010eab9f41a417fd1b2122f5b86c04743ce973332ffae034d1c9b983472fee233cfda9a3aa143bd27db7e03e26ef0349ed50d4990e83c883b1207dcbd16078ea1f5e906df330bd36fe17aff5f2feae2fe7793549ce2371dd26da387b4752d854d68c5504ed74f0b)
(pk 8 26 0x3dfd065e5cd5f75c8e36d49bc45998e63afb6bc3827c4baf6b91619fd1d34c0a8c26a7baee76b83247bf96b14cbc57e4b94fa3e819a535cee507d0f9d5dcbfd7cbfb39f4872fdf0dff4cc2a9302ae69e8e1791f2f9f5d4012f27ad71acc6cf61afb5cb9a61e0f7e4bc3f3e832dfbbc0ae521ce88e3617db8cd86bed49958292d6936da799205c32a9d586bed37399cbcdbf519385af7e2351a6ac92a8bf9b941922297325d26279befa2b2ba683d2646bf8647bc26c1f92f13fa479b9dbc2388c3269afc5e871835ae36bf34c7227b6fde2788f9ea8de666a9d2691d46e5c2391aef5fc9e2609a64e67d23333d727944717910b))
(pk 9 26 0x12b9afe0582eb17e8416a23d86c44992321489e903674dbb2e7a9ed1f84586bfa797fca3266a38191ec191bb70d3f2423a391de8aa374b95be933388978468a3a0483d7354c29a17b6cb5bde4707a282c72224f3248c75bc2293efc161d2308c9f26f10191158bfb28e22d1d02219a1d78f937c550e49878137b5265e05b7def219355e07c46f2eba28545e754385f260f1be13950ee669ca93452a52aaf86d16b2e3adbf2475a32fef45a3a840f8914667362cf03e3a857f7b2fe45f0cbf151097aee4a2b1cc4dcbb957a89072b5c321613827ca0371d86f09c31470df9beb4e6275bbd90622c5ece1383fa4e5709343c0a4d0b01f6500a4edf7ffa14c9b869ae5457d1599c756b9b8843f5fdbee6372917baeb5d35920f25220b2e42ba4de0315a0fd9ae1130a83c11197ef0b24aff287283e0f134a5e73952255c036b80a02fd4aa1f20d353a86dcdbe5705a25ec5dfef3db87ae1dbf3e873c2b5dd7bd2d733913d2e5378701626223a6f44873895699efc4d0b5f9bdc2eb64b989826840f27410e91459ccdc8495c16b2ee54ad19190e1165edf07a1267065d730ca49dd6d333))
(br 166
(pk 0 0 0x0)
(br 106
(pk 0 0 0x0)
(br 78
(pk 7 26 0x53dfccb2b7f1da12ed8e2af81a76810d82c56010f2c53cb594f7a0cae149906eba1253876f8130dca672f2fef2a45fd3dc2fd8155ae39d4d39a110fddc90a6111f564af5355f3784c082c8c2306926b2416635e9d4467256a681a033dd09224ec0d2a5af6d7577d)
(br 186
(pk 8 24 0xf77d09bde059ee500e4804ea299c05df84f730b12917a895a77f0ef95dc3b7ec92fe26796727f0338672f72fca8ba9e67e0ffdb873c95ab88a02c91ca9c277f4fe69e68c754d04d3d4ef50deaed32fe7e84e619b2477bd48609748c1b0b4f3dc5de951817cc0b8a3dc88f7a7218d6c901b321eee54f4c8f79fd6e06cc2230ee68a6631f5ce5bf8059334937bde4aa8aa71ee9e3a0b6f8905fc4c3abeae27aef7f21cadf5464227cd2aa6ac9009194ebbc4c21cdc855c46a31155e6a6a551af865fcc62b88d92e5ebee19088af4f7a7afb886b2c17048aafd205c72645c46b916ccb244fbfb2d354feb9d15f4aa35c48ae5ea3f52fcbf897b8aed3b9)
(br 158
(pk 7 18 0x9a75d2bd894e951268a8f6873732ff9bb01cf0efdc4b986625420494a544933d01227a1321baea5908cd043fcc710aecea4608d3d35fbbd04f3732dda96bd13d07908349a1773fd9784818bf752964fbb3b)
(pk 9 25 0x5fc5fa1792243c94d8856753c0d2bb2fe3dddc522994ccbf86b8aa721e243b5a5f87f6c3bd7f2921af8ca5f89f76a6427b67a89e46b453e48716a9c3cbf8a209df1e113c53e110ea77f2f0a8baf7f2d6de1137e52bb252145b916b279b84d7a4619fea8778dc8b45eaf8e436449984f244a9f5f649d4938915924768a95f2f2ecdcf164f5c76a32093c2a3715b959d7e4144b1846720d70526389ec76a33abf60254e3944aff8489f510afe2f44f90b7f572a797639c91998d5f5f89e86b67e70a7f22fec61b145b7f5bb55ca6ab2c5a262e5caafc52fe38f096b82438837239bfa35072137be09d7982f3bc92c67ec6bd691724ed96b568bd97d926f4f1db4a371794c373b0133f0ef19b2472427545239a5fc9edf4517bad929ae64a3337b4c294f2fda63a1d8713ce988612279797fafaec722d65fd0f7e43729bd926997eeb1b88a98a17b850e663962931e245fff7393b10ebbc9b2e4536daa394fd6ee5737089976426d83c3d92c56517914e237736adc97e234ef7)))))))))))
(br 140
(br 154
(br 114
(pk 8 26 0x37d2637995143ddb72928156f1cb32431bc1edf5d79370d89ea7bbaf49f37cfc0f064a68ab97295f5e9c3c3f4c70feca22b5dcf6b975b323903b94267daf4146fa9f0c1b7b4b236cdc36e5f1395d729b0a76c366f73220d8ac65afacae93fbbbc4c2bc4ba3b59a70e42c375384c1eec5d228546c449e070d73b591b82db45b5fefc7910de77dd70d855092d814b76f249bb0abf2bec2814df762bd91754cb216452dabead2786e7c65450f057b20fc2913d4721b158b46d89a2a58710f3f2921d162b196b5771bfb68921c1e0ebf33)
(br 108
(pk 8 31 0x2554e5d454fb79862dbd9dedd3d9f676afb87eeb2b854753f6e025991c914b6952514c03126e1faee9f8b68b79227c44a72a4cebf368ebafc08e5991d5ab62f51cb765ddba553e17c1d5a788b5b9d3f36c7576de6d452709dbe8a0b13e6ebb01e9cca9f82c2ade0d230ade5385bde3abf7a8bb6d938eb3e74c53c79407b736f309d2a7b058e88998751bad8e40e270f0e9b52b445ec1613b2a9dbcce73f52b94f1407f129db48a75fc41f7f0e21aec56b32978a7e1b7993a8386ec31b56c225b95327ac72d5bd1bc617991097e94525614a5cbadc755fc24860b72864f69f874c9dfeb4f9b40717c552723)
(pk 9 31 0x5fc954b2e948ca2a3a3bc07df06e9c0757fb64503df8deed5c8c959cdbd5a2be964c1eb57909810ef5b228bd6160dfdd9266d5112a9d70555f78d98e92854caafc51aeaeb50795f432ab71025da485ebb03474ba446baee9f83cc20b1850c940480d5efe1d22b0b060351f0cb32cfc44c1de8a66de25ad1bc9c01574fd7ea30989c57c9455dbc4e40201615b195e26d24f9870563c6fd4b15c3f5c9e76c2dbe5a8a8ae1e2ba5790b56c87e196626ad13804978024ae7b49970cba8a032a2f7949aec9edd53ab44e6db7abeea2be6d1ed7f7294b983cdf153f5dc06b5571ec9c265b56a1088deeb122300654021113138ac46de2789ef67d90acc849f24e1b01614453f39255ed08c77ac4f53a509e3bc72cc89f2b0e2b75ab9cc61021ed956f56a249e43a1495c292aae23750086c94ed0ddedd64f09b0a6d8a254a515bc363a6d2da10f21edee5089184eb63a1921c028613bd9f)))
(br 164
(br 186
(pk 9 30 0x1b35e853d4e9f8dd1459adb6929da572e70792419933390ceb30f5cdee62516d9dbea33bfe5bb5fe26bc5b5d5335edc46f613d3019e642bf96c716bc04e6441e0b01adc76dfbf00fe659f5b973ae3642039fef44ee5309da43d7010580c2abfabe5b2517f49ff89e940426031b16ce875bdba3b298bc4bafe196e736f27bad1404d7c65ba5604d6e13e0cc1f364ff80c5e576bc28c7875acdca0376caec5a322b210296d97d7309282c5b05d7d6e51ef9bffc525e1debccc59ff9b5ba7f8794ecbc8c2b2098d8c2f5efc1303116493c743ac18dc86f78040c833af956e84a3c57cc4d21e5970b16c16070d8193bc4e136aee8ca615edb41de57f979d7018665fe48c236a1aac2ffa2aee9fb32238303bd4049fc0536fff8877bd584ebdf71845100805b4462f3b2d823737fa18ef11131b5cd245fc6cca49338ec46b330a042625d7984b69e376be43b5398c3d76f1bc6f61317e24e098dd852786fc9850387)
(br 166
(pk 7 23 0x1c92dd0647b6f0ceddd6b50e60eb9cdb76372ed25991de0c8bb790764b32551dede5dd196eeb1b3b68409b7998bf5530489b864637c506dbfcc13b2e556aafe744b09788cbd74572adcafde996e6f0f3c4dc0f72aff9a4843736e78672175b2dfffc7a7e4f)
(br 182
(pk 8 30 0x7285543df87e4a01132ff9a8dbeb7d75f725664bfeb067d45df13c554eb7b67deafffe329d7bf2278b5ec2b97792e40b2419a72fcb6870f3c46f190a322ffcdc1e397fc7b78b32a7eb83ceb865942895e3ceb9d97ea607a1dbc7597bcc5da3211d0feafafe1bada1ffd4e6f64bcb76e7326dc1d07b949a59e0debd0e7ae4a9ffc4fe750e137b12f89fe0cc79853b29b68ae43758ec8c5b37928461cda5cbae6f119b63ec8df6a4f15c42ebe55ce5b04c9fdb54e2b2db9bcd7c1259795cc53373dbcafe5bed8433afd60c8d9be3237c3819213a25f102684da098658537bc46f1e2bd90c21bebd1964ae55dd61b89b28876cae718573e51d64a1c3be2eb27ff96f7c2eac957d5ba530a2769caaebf9ff1e5bbf35ebfa1c74a6e6e396d73afcc33bbb)
(pk 9 23 0xe565ffe6146f4571979851021cc570377fef2bfdf0577fefa3261029e37ffd9975dc35b37daf4fd466d0196daa0669de6dc6fdb8513dc786f8399573ddb323344a98c18479abc391e39c3e5bff2315f74738733eede43ec0a9daf5995d9e2feb90ea64f3ff54ff89193bf1e1beef89aa0a24f24afb984aa05c71583d12b9cc31988c8cad9d81ebb791961d12f1b227da892b575c7ff897feb07ad45507ffa8d13eaafad63f9892ebe2c28893ba4790dec033b02bea84bf0c9fe36d4f1ede3ff991edef13bc6f47acd92b5758760485720cafe67d50931ee67b6a91edeeb9fe190bc510583eedd231bc6f01e875e0583059bfe22d864a6b511a780407ff8ebcf34c7216bde21450eddbd3ac920da14fd4e37788e7d622a3af96d31c198f16ef4248dab71e7597af4a3e6c37d47b5b1279bde237598387b0711858013b5f7328f941f753856831ec2c429e6c50ebf01fc4afb7ff804ec72a127b939dc3439bde215ddbb13))))
(br 204
(pk 0 0 0x0)
(br 192
(pk 8 23 0x3c42aff29e5df0122593792d8eae7039afbf194ed0f2ed4c9a6bffc76890bcef038e96e7c0f2303d3ef16bddb1d80957c44858cd7ae8adfdbfd7f6bcffbb3d41a4fff12e90a6abeaeb50caeb43afba267c6160ab8513fd8c9fa77f73ffd4632a83b243bc26eb7abf7af9f84dc290b169476674996d7e4ff914ce552f2bfeb27c8ce4d79b5e4f5631dbb6425b5f84e54f24a5aa15dec94496cb5eb18dd653648393fcb873fe956f)
(br 166
(br 180
(br 102
(pk 7 20 0x10b3c9e4a5df328c6f03326bb73bfaca1ca34a425ffae733778bd81ec333dcccceae49e3721e2b78a1cbfada8d090777f997fcbe6fdd875864d5da10ed97032ce2131dc9764a0c86cdc9a651bb976494bde0f21eb899d75919d950fca2ec3a857faf9273e4c88c66b219c384bca8bc3c0ffee36f25b4750ccc670d0b28b47575f25e2ebbf)
(br 84
(pk 7 18 0x9abf96d646d874dd289b44f9d0c8191b0337e72a7c74b1fbef9b4e545a8cce463ed4a9181c758ca32943afd7f3386d241be8d32b277863678dcf6075dcdf77b243964cde67f72fd4362813596f665f68deebe1abf81e1b15bd55f49865144d0ccf819bf06fb7a51075fccebf75ad90e93aa04cef1df2b53aae5ca4a8aebcd568ebcc36e1afcce6d51a1)
(pk 9 31 0xdc128d2d1949b8f3e1bddb981b34eabbc3b771bc74da5dc3adc6edc525f28697b2f96f9260d7e3778bad774f212055fcda8c8bc74fb6d4b68442bb64d927cfb49edee3aee823a45bb629ddafd65860beecb22f37296b60cafe17cd21e188628679a4d9aeb178d6e316b32f52198ed4a6290f1589be41e7d771d64cb9fee295b1ec6f6d8de5ae650d33d93557f31bfbb718a0b5b64ff8aee2f16eef31c383bd61df17da490a908deecf1157ed0eaef77bd57f39b1b3c6b454c84d6f1debbd527b7486cf1adcf2464d95fc9927a290df97625e1db6e72681c07bf96d8b5dd657e251e193e0f2e203dd842de2d8383d7749bc5cabf592cdd9661ee72c9bc0737eed3e8a5ddcedb3561c94dcbb596d0690466ef7199d36ec9e1524a7c19076483c954b21291298e4cbbbf13d6cb72de7e1c43146c7da7b9f27cdac5a6399dfdd7ec323)))
(br 186
(pk 8 25 0x3c514da79235b9fb372ffd611864136f5913cdfb237dbcfb59a7e4f5d62d7f2ef130d9b509bbfdc87bb9cdb8e490f7e21afefb577bc58b5dc19649bc1ceb0f2269f978eb7bf6bf269acfb3941fb7b29b4af9bcb46f8c8cf2190d1def626486eb5fb542f8736f33aeeb7ec5a6d3da1edc2d379ee29d66e2de09dde9f9b42e319086bd8f65e5b1ec094570c36841b03db57e11aff9846f68ad5038e864cc2ef7b5fcdf0eb2fd9097e6f4fd32a1a9d66d1b9bc5e2b07928ea2ac9193d8c8745a325d159258b3a553a906a304c3227b396e0a43dfcc603e6e7992b6733719d1583219fb6303246c96d0192df486b6d6ff29ca3db6cfcdfb22bc8663bf1ec36b1a1a7e57ba5aae5dbe132167b988cc55510dbb94dfd7ff)
(pk 9 34 0x2f01f6e5bb79bbb68a2ccdd76ebc645a5d884924bbd51917bf6fb3ab50fb9be25bc396e65a1dd682758b4dc60b796fcf483772dbd70d3ac67fb7326c53adfbbb7fbd8c9ff3a54c837903243be0f43ad6fc25b51bdeccef516bfd0f3f3c9741dc3bc57492af83fc8df6a2edde072645e3dfec435a9375cf2eb83ca45e667586b6f7eefe670d8b7a59a21de26f178e2adf293078de94b79a41566db96c6c9a25879f9d6519b6de5b33b94f219252308c422f9a09873bf61f9f7cc328cc4d8c75f337a6a1cf1253c7af090329a0a43a4dd7b72df946f9fff9c33f60e37bb1bdbe664855fdd7b71f7cc5c44bcff247587e556f5bb7c4d9fba97c326fecdf2a918bb765bbaffe438aa2d6f73d51fb9f2529f88de6fbd99c3f318bca53f425b846db27edfba6faec95e2e6250f30d0eb51ef9fb793f6f8b4db5393640f12f923dd929b7c5a59b77890ad4761bbf39395be21e1934caf1119bdfe2bd8dd60abf66b729d76a6e2ba57cba6e0daacf82671fbcd98e3fcdc269927c4cdfc0efdbad867ecf4c42f7ad67ebb887257e9e6d)))
(pk 9 32 0x26db42f7b2bb62f08f8b3c46bf109ecc2bde1fc5539e39e4f9d842a62b0c8a6fc9f0f0275f0d73e11831faa024ff1af3dff9fe6fb2e4f91ace3cce892983c9471598eaed08ffd79191cb78a5193394d9237345e024d79d877775a898d79cbc69c7fd3ae81789b29ec048ef617d45dbfd95f61be875e8f795a99c048337e1604debaf3d8725c4394388dfead6519f17629772253dce4c7bf5ab191eff0e5393da9f0ba71bad41ae3c88f60262872de5d5704d7ee94f95d65d7782ef65ff11c7b2d856e25b2b873342d7753975327f95d72d7adc3f3da2b687bff5ab9592e92db0a6d1b46cd79e50b27c41bbb9c67b6321d926f78d38f664faba5ba3930877b642b55716efe543d932e18594c766bdbc5b379e99b56a43aef378dd265b9f0e55c3db24dbb9d12d78f6365706efce3f74aff80ccab68dd86c79af220e4f89f0cea88680943e53e15e476b5fdbacc590a6a1c925996de67c87ff3959c87416d5a8b53907f0e9575bdedebf21dfed7b17fb07b64bac85af4ab51d9c86cce6d27c8577bfd932afdaed7eaf3f))))))
(br 134
(br 152
(br 120
(br 139
(pk 7 21 0xb3dc8bdd016a7664a75209731d4dc4b5a5c9785ffe03465c3674afb682b755d1d4759c03027d339eee38ddaf0e9ee76f35e8e48312afde544a8b599b47bbabfc3acff1f3e2ce1207c86a5b3d7a8f4f948a656e136a6abe3dd9c5ed7f5c4f13bae330aabe75cda754db33b09e5e372b9d4ca055f9b4570b6e27d0315cec2a7ba292f9)
(pk 9 28 0x9aa69b5ae981d26d4af9d0db8572eb8926e57d5c2f150bd061789c861571d35d4afbeb29e5741c4db5b8adc2aeafaee337d228d81cb92f5a9ee52cb1d0f1d46d9d531d5f476fc332180e369d33bea2b2cdb4936b2ba96453dd1e9a95d4b03eea15016be522fb303c5631fdd78ceebff8f70e566e967a3dd72c45ee63dd49b5876b6b0b343c9a968a772757fa505a940a275fb86cceb50e2748645ae7708adfe757d09d14ee7c14a9ab9e535af15b849e1eb57f8f73a3b126fdf42c01737eca4b59560c2aafb5e4eb70595b7e3e9ca78429393feea558c5fdaa18031f9b6371d5fbe88b849fd8c83530736b1e13accf70fcdb0cca6fdfe1ba181feb93e05cd31b2c66eb95c86155984fd2761489c947ba4984065e25150dc861552c06c1d7cb513bae0360cdb3dc6e5605b2935749aaf9d6bd6ebf2bf96f))
(br 114
(pk 9 28 0x634a8198396b771dcd7ab5d1e3a8a637dbad7078fc44db730a3ba65a780f18c9cdf966113d6f846f09c2727a543cdfbab9f20b7e41e9a13baaeeb9337f9731e37eb83636d7775cc3966586c14442b4f5ca3d1c57d3ef6a3c9a192498dc7252394fe80f3323df8f6026161a1983f34f4e1565c14a6e190c6b8213faa6a6583415ec6dbb91bce443eebf63930bc4ae1b03cced75e8db06cde63114d612615c94c784e8f4d2378c63861304debbdb68f5e98573cb8a6f54f213f419a9ca87f8d83db687f7833b900d19865e4c27b789720d24e4f28c8b9972ae5cc3be9e236ffcf01a064ae6670c453ccbe8e1bd1d846e9993dfef805dd0e9a507b86b95ddb41399b7d851170cdb5c8dac63c49dba05c727fbd3c53ce19c93ec589d7aeb89eb8e49d53c4564919c78bde947b750cdd5bb0a4931a937c666d75c86490dcd432e4f02a54da02ae016fdc27a313d22cf1067741fafcf6c629fa23b5489abc711d5c9fc3146d1492c7894a535e3046dde8afe123d0d2a26baa9fcdbb9375355cb16cf07929b4889aea8cdba6da555c337bc442890ceade2dc6c0e5b23a6af1378361e9e7a93cb113f7cbd1fc94ea47b69062a8c1e9f21851ff0b)
(br 102
(pk 9 24 0x453097e4ab50fcea722c7eae45e2b91efe1ca19f592bf255a8324775ca49ec6008a21962fa832e6b53b4a55f33327548a052b0bb150e471ae6536c660cafef4b517ca9fb67ad52bbe309ef3a47279e2722f5a873f456d56f94832958202b3d7f965ce4a1d6ecf4525cb99f20fd36c5993cdb83cd8d484bec4f71b321b3aa8ce4865cac48f6df133871b323336c72678f82c19b572df27cdf5d5b3a4a40a3a1ebf0c80f5facd85251ae1b51afe3ae72a391b61d5cfa78dc910b0e49a67fa5fd6cafd99677e1dbd3c46b74a78874f6fab8b6b3eb876d4b94fe03319849e8fc22cfa4d5f793c35f254647f33b4ba3bcd50b5c92573666be9f0195fa4e463144e5c57b0994054f5472a0bfeadd46151b7e23f0bb0483be955b8cc060b8718cb705c15fc9e193e85476fc8f5ff5c0b5a99295519d75d96e676a38ea5ad98b5821fefa185e4f5fd6a7b5f776222e614596630b75416eb90c8e31fbc3fe16f)
(br 96
(pk 9 33 0x30a0b21addef82eb9b43df3ffd3095c28b6c0ca6487e3af4bd7b8cc2bb0c52f7f6218dfab6a065c2c63683236b5c1b0326fdd733b4164d7d5aa64fa6b89219b7c38c245d71bf36e40b1698ef4c28e924361d865ef2a64bc5d4070ed38a0a3d9830bdcde74bc7ae6f939ba5ab99536c3359866366eeab0d82c90353fad9f40c91126d4c2ebad7219f7c43f3ebda37c32365abae6611ff6390fdf505b4ea3c4ea2fd519dc91475beae789f432573e9596bbe1f8cc5e179b83ceab375c87b901e0ab35cada2b6c636a96c792af19bc2273a4d70864052d293aa54ed19e3aa5cddf0adc20d0dfd3380d5b519bf66bd18403e141339d482b5df3306f82950d89e68cd46145becf339d46b9251ebd2f75c0648516fd4a15ffbe2da368dbf58c8396387e9b42a4aeb9745e953e9d5ac518cb7ef0274170cea1957cdbf40ca2ed7019fab5c6d30adbdc2b20aef479b406b60c87ee1a6ad731bc4ea8614cd59a2b2c74c6a319ad43cae6f849128fe090785bd7a1ee0b19c2fb387c59e70fbcf1b5c496d2692ab86ddd7bc381)
(br 180
(pk 8 28 0x825fe474ebef855bcf7b683ff10ea16191d6e4ae66789be193a8dbbaeb85f7257076f8da9075a928098465ebb24edb687182fd8dab98a0d9d06fe80ed88b6dac52637d2f0ce960cdbb35750b629cc99a63be8bc741a3dabd98bbccd16f15b99d8b4696fdf83c059e57279b6589296a073261c9e45accbc31dfdce2b9d148d9d6be65f2540b668e7d5f8a8a3f1c0700d55cc6d559b99d43f1bbe83e6ab915e1cafda8adbe23c5198e43395377ae6ec11b106cd3eafc1b07e19472cfc456cc8cc8606a0dae11cdaaeccbe96c8b29bc486b9c046636daad73795f4d4fe47eb93f8645b83c3)
(pk 9 38 0xa216e661fdee026f13a09742481f1d1683d0e5e4a1507a6a5ab381e195b7890eae2dc3e8c6c42761df18b2b439971be6994cc13efadd9ef116dee3617add9e0b5ce61814babd4d3b0ac06bd26583059efabbb2ac3592bb81ee1439ee5d086021b19f91c80854ed3da84bae1cdb94d5cf2063b7bafc75dbe5d495b80c72b63cad9830c93b240b25820e93cd16ac2030a876687ec960d0443457c3afdbe56fe26a64194d4b77237ae51c1dbf6491c16e13692b0ecf032f14396ee56ba0911288e78dc8f2961d5d7fc714614d6dbea3bf95c8b1d8766e5fc75beb9bf9508a3b0de19367f0ae2b6f9741e2509fc99404deb76161c27179d1b86c457e5ca3ca9b58c1dbf8341d06c76e6b6788320ac95cca838a5d457831de21fcfb3187e6f74ae53c0f6d800c04c622f0d3d712e1914ee41631da8ce65d9e0e36ac26f8d95ccc2a106a528b61e5a9d06d1e54db03dd5340db37d))))))
(br 102
(pk 0 0 0x0)
(br 154
(br 157
(pk 8 27 0xe9018561e4cd3a7cba431de394facc530acd7aa593229432e967eb7125c0ed57327d0e4f9b6fda7f3d90ecdae04016667dc72b82deab557c725adff8622d7f7a88a78e74e224243758e2ed9d4bf593a8e8bae61e2bac35158b89ec2157e18565af4e7537bad7f43cf872eb795fd6e9aa1c9eedbc7eb712d8157914fbaa362195d6b8d775b98030e25d0d6e38b2dd62b731ae0376dfbdd2bdaa4fba999f444831993caef28713de6d67e35402c201cc8cd0e67736e2b960cde2d01a2d92726396a8aa770dc71dcf8984fafc36bd1d5719961abf6e62bc397f4f8cd0f65c7bf2040619ad9d65c4c3012fadd138ecd601072331dba986bf1d2bb8eccda84f66b201d522818074e17de886167de610a90f1ba038a35d4ebd5ae579fd1)
(br 117
(pk 9 35 0x5fc616a9eac2af5cc26950bfc54e6149afa9104dbcf2862be96b5c0ab803db5f8ac2a652cf44f43f8d7575ab2fbc443af9b58bd77cabf66189d4e2197e155fdd202f11137ca84e29d49e19bdbba5fd7751a241e17835720e316020ff2b90299d7f45be8c2c28e54e21daed503d163093886dd4fe3bc0483a4303995eb86a7955cbe86e7c8927ceafeafafdf78e38e9e4b5106a7f2403d5d6a615ce10c3cce548b76dc333ae5f4ea761e4cf830195060995b529afd6efa6deea7f36b0b86a701ae4eac92781ab6374bf5d1769f7cf68f692474c55cabcf8fa06d70ef019527c041a44fafd092195fcc0afab93681f29dce11335a708f0cec01f2b5c94a66d5c999d2f38b129b5f457f2016f5e8095ba7e9e45378df2a4e0ccc35dc0fa1257f356a7cc26d0281d8b17ae4053b0f78d9)
(pk 9 30 0x2c9641ef78dd1205db0a89efc16c58ac89b52d5296dc303f4442b2275f96d8b0aba54c7679734909d35fa1105be8a7a21907367c43b1b4fc8a45fa27059679211bf792789fa700a7ecc3f2789fe474d5a0c92a8dcc179c92859924e1da6ac903407ae74856152733d12cc943d8142f2333bcb64fc51381c6e2fe9213664f2d8cc53a7a42654fa5375d8b7bc36faea71987e4f4a8290764e90b72e39fd431cfe959f41f3ecfc2a29bae941392a9946db72e60cad8b02854b6330c97e5ffaee62f2d9ed3a9bf4e53ae9064ad7cbf4f1582da24be46ef911648453eb6096cf75c356fd2cc1a45391d82ff37f3cab8b77e09fc83f4a22fa5b4f27c4291a7b5520b34efde0c73aa334570c610236c9c73b392014ff16f368e8dd4a5f9295fd74fcb3eb128a8cbe57f219d7f4b3c302fc4afa7af4741e1bb7)))
(br 166
(br 157
(br 120
(pk 7 23 0x85ba59909be69731461e90afac8a831158cd65a9f6fd459f7a9f69f6ee898363dcd16ea966ea4f0efd6e90b35d233599b546d783f0f75d640ff2328dafc2b37a0c31a11522b380a8ab75aed55aa92699dd701afca5aa65450c8126806845a8ad56e2f5009adc75906477c3004e83c61f9212f)
(pk 9 29 0x266ef0af632fca43fb3962bdf67be7eb77592e1321ba6cb7d77906d4366d7484dd7599d5e57e524f7b18d97fb7a84fcb5def57eed7164b3070d3f73fad406b7fd52dc9ebf9b4e98ea1341b2e2c98e121375acb8c7ef0309fe6f24cad74133afe492d93d6677e811b65ae1f9ab86812ce5967de1adfbb71066ad72d1aa1fbc6cc3806cc263dba93cc7ba148c76a65dfbc482745fcdf3e752dacfe9e36e41030214a1438d8b426eb30c76c214a7daa748183ffa1dfba4fdfd66a3167556c522a7d1f756cc13e9d33ebb6bf854bab3fee5f8e9348543bd8dec089236618ec9f140320636c973deaee8ef75b2c21ee9b7cc37815cbd7323a968057e4b87e3bc5a5f999d5aaeb65b09baf101db8cb02c356e4d21b0990a0301aea8ecbf01aa2c1ae629d69e05127a12faf205cc0286136ea7ec633315b75e1da08b9eb4dac8329793398bdf19a8d66751246cb2840973f0c7b53cc32f))
(br 117
(pk 9 29 0x43f0ef8a5d0ce5436bf67b5e014787ed7b6ae596147af595684c0d8a8f22b6c49015b407ed417daa90cd64a436bf1bb3be928112b151e665b79a41b75e053eea1b654ec9536c4a49797d02af893af1d8923624cfcd630fb1ee19d5252a21a5b0d8f22a6529019789314bfd7b2c959fcc4d2255f45a93e86b5ebf5cb3cdbd512ad573430d9d51e4b926bedd34dac7e2d57d772157f00f8b47ebf82a9e806289d203130f6a5d7853e901f1faee525d4fd64cc4a6dba8752546c58db3b04d14a64bb2dba616300d1ea590d7a6b7f20ef4ef904631df1ed51241fbc9b6428121b7d848fe18c3963a818f6215841f62ed41867cb5df098ef026362c138fc9039ccb61035734792ec180c76b762d73caafdbc4c9af07e9fb1811d96c0486d3c0f125f40a7d53679ceff7c6f4a07da9d43b370dabea3ed82a26d1971781c086dccc312ca9be6f3ebb8e2e1a8cb6bf278edaf0bfc94bb2b9d7253f1)
(br 167
(br 92
(pk 9 26 0x1590fcfa532cc6577bac4161bba41458f4fe7c7eeca7c0c028f630062afe9fcbbc337ccb9ba1f839e2eb6aacd3f612cbba46305cb2c91faa5e2354f6d83f1af52b27b298cbf88ec5e9a4d59511c5ddf1b73fef1842bfba20569f81f9f1d9245e07fac5b46b457cdb36b09fd2e9065546537962d74c6da393fbe4fb7c8efd9bb7388f1e47b45b622d326ff931d93442611ab6feacd74cba7e54651a98100e05a29e039748f7f3a0eba77c2a3737c3256fbd6e4a522f1c53e56e8894ad8b029d5d76bcccd525509458dc14712547b424094d084dbe6e2eaa5cf8ebd725532a32554b47abf7f0e90f91d3290567546533aab4bcdf3a8aca7f40c7f415cd2ad519a3275d701b8ead27f7c49f25231979d5460e038034b815d31ae4241950ea648ff25371d7751f0cdf4abae63b30569407eb44f95fd518c7d603975d4037580627aa1d3afc9294bec78a8d995a24ba97e88e973d14f1d6db47b5)
(pk 8 26 0x4516b757f09882051e45d5056326bf2c1440584e930a7b6c1395032b775cc2157379d12dfde33066b3be21e394c9e73bb833f39621fa21bf9afa30eeb42a6fa3b46fc5b36dcf74cdcba273967aed87f254ef3ca564974f20ecb2558def278dc4a3081cbf448bf57e47b51d7d781ab54b69fde5f5c75cee1932c91779b8daea8d727f8a63228ccdb0349f4ef78b0896dcb5f219fbc2d9b855f55fbf1bf7ef7beebc3bdafe3c79af35fba8adc46b932c95d1289d8bf534532fa7ed5738bd46c96581afa07b31af029e29871d09b5d560c42bae6954629a957c76490666f7e5febc5360c32298a8612f5ce3b25f27956fd185145e2d09bde3b53d7edb8b758363d1751d))
(pk 9 24 0x1749f3a8adbfacb5fd66a323de28e29e18075e78f91d532250794c6c61072bfdb129d54653376b7446d0d91fd6535ddaf5fccc21f24710ebcd1fab32657f388db0d90a8aad3b37592b34170c0e4cafe47255a2cf2bc9965aff3ed7875163ccf3379518dd190510a32b5c06fd8862f5c6a9d012ad7ed6435ac8cd513eebc869355a314038d77ec04eeb625dd178660c8ef2253a134cafe0d7bad7e5836fa06255fd19021900432b25e0940d7c0f6d2bed37e55c3129d57d7399cdff2bfcd5a96d148eb31d966012533b5e8a4ca54199a759d987a2268104a1e52f5648130ec85b73b8ebfad48e8ab33bc47d92157c76f12d9865e4d0648ef50ef45d6e1bc4746cb5dbed135f1e4c96d66618bdd4d1758eab317b457f7974afd5f7d5a8c7d66fa0cb5612d812d71601299537c74a6363b074f))))
(pk 9 30 0x44a9a3b24986e39ed23c1def70c4ac25ce162cb6fc402ba6f8ba975e299a9af2e9f66ba88e751ea19d78d8a6fe9e1757f0a2474f4113c6ce803067c44997daff571d8248b4d5fd5a9e5cf64b2160dad63d994f809813a1b1d36d7d12402dae68605dcc3830faad5344b352cfd6bd3c8b3d5d54b00b682c0bb901bae419f1ebbe3a194fc8804576bced22c995e81dfb57c269a9f5fd6a3971d1f0e751d832ebea84a9abcacaee752bc3ae5d7064766609e41ad42c76fd8cd3e02d5664ce4352ebe881b4f658ccb10fc74c869f1db4406eb88f590e59290abae1f86c27be1049ebadcd99b2ad658e24c949162ebacad04afe94b2c26f50289239f75e759de04daa077f7445c388be19ba6743ae42891c45bf4f3e65b0c9a8235acab5353b37cd799cb5df42f287cb119fe8277e8710d6ba81d6f4ee9c86576653515c461c6b411de43cd0b01f0e3a6186c471d8184cbd4feeb66669d41ab3116387aa1fdd2b72bb2c5a130dd393f0e11d7974eacc8efe3801b9baabeb2e05991ac740ff2870420419758eeecf9865f9d99986acd3f906ebbacf6f519827ba0981805d7f635f3fa23f7af3df648b00ac5a29e1753d4f7fe1)))))
(br 139
(br 152
(br 120
(br 166
(pk 9 29 0x19b5597cb130cf72b52a4cda498d7253a11a641dfa1b253dcda8be5db27d75770be155f875e577076bebf15fd65b9e814364a6e7d16815963a9f0bebb95f67259526974095f159f668381b6743e419b5aee5293329297972af80814e7f7fce3abe069b47170c0e1524a6bca289ffa66589757e6ebdd27af1e46c1b4a49fd5f9af8aea45179ee3febe75f6cc17d8241d836a795af4326461cfb2f9cbc72ee8b357c82b17c0c3b553edc81b2fb30ec9a384a458daecc0ac1865d07ba3b3952632ecf5149fcbd668e7dad034031b3a9cace36c9534ce57be9bb9fcce63775ff6928105574d345674da36d345e56ebce42e9629b146e6f0cf2daf2bce90d855eead498edf9f419eeb19ee4f07f1435a2dbf0a987bdf954726370d5a9a18c928d3669f936594abe471c28e5e4d2b15ffed797fe44b9fd7)
(pk 8 28 0x3a1ca51fb4fff3fc0937cf8dc026cde47609fad4f74bed5dea5bf616b841ce46e3359fd76c3add3de766ea96bd2a87ec615339b467ff3ab2c5e024675f2b4083a7f85f33ec3f6e99c5b2a35fc21c8e95dfb339d63c6eb39a80b95470afcaf311f745e730b0117c4adf7b938417c8fcd31dfe2f8cc0657c8fc2152a81457b3499299c6c5357d9ce11d351bd7ba4afb87c8aff96bc45261fb846e2f6795c2ab325338cba783a7f40acfbbfc862f5999dd24a05ebce1553cb5f350187e0d054ce4a476d15ffaf2ea7d1d23fec7514d96e4062836dd17bffae49a54b38a3b6593c2a3a6f5c92616ad2be7505f93842facd72fd8ddfff6fc9f131e7cd5768cddb49fd52c923a2f33afc2f8546eb33d7aef202f7))
(br 114
(br 183
(pk 8 20 0x7d1bad74fb7c4a337d8483c7adcdf97204fa32efaef7401dfcf374b5c9e8284bc4436ecf7cb85309450cf5e20e77d1b1cb72e7d881eb95f94dcf2c47251b6a64c4f15edb734a8afc29c7198673fca19f48cb3f9ba9fc0bdfea7cae536f96c139dd2a7388fe2eb8377eff1b61e01aeef7074dd467a0dbe83e07afd3f27c24793c0526c583d967bb0a32e4a474a8eae5c0ea6ff6f1771e31c56d)
(br 102
(pk 7 17 0x7bc2fe9d4aaeb9ecda36a78eb9e0711e540b6f827d92e1f92854a40e6dbf67b03db6e537976f8e4ea0680a28ccfb1ae4f2ddec9c6e1c433f107fbe1502c3c7bcf27cac3687adc94e86bed2a377d05065c279fd1e8e4d3727afe012dbca71d463889c47498e2369aaf9620799817f49e37bf)
(br 93
(pk 8 24 0x87a3202cd329ed3edd0cc04bf8a7117ef7f45b72a9250062b764d2b37cdc5af768e10c6b417d8a70b189c04af159769f25f2f576bf251b85365d1c4761977f4571e12b69c37f26295ba4c2c07012972bdcbf3de54b5c359b4e2b70595e073dd2a17e67ba9a2b3a9b49c5e95fef4f268dc436d3ddbe275ff2ff709cda8223cd034fa666641c86dc45781269b8677e038de5406b953c868df753dcfaca3aeea1e7686ee107ce19a0b1d4ac9b263ebda904f7e82dd328dc55e4274a09d1edfbba397b591e7c8aafa6ad7bbd5)
(pk 9 24 0x49298481a079b8546f9b94857c4377511e7cb64d23dda1205159b94c164d29734febd0f1d7a5d70de7c02b166ead0a96cf6bfdd0ddb4af9d465c0d03baf763af1c328e7baa4f340ee3a385bcbf2a0e66aec8f462fc8faa072909eb4da58a8d777f5d027bdd7775d3eba0b6daec0b47268dcad2be49f27d3c1e7b5fd295f1d43fdf5689aa51c8bc739dd9eff51e20ba5baeb95cf6fb37e7de5464a9a4eebb99bc27dd01a4e47791704bd5b89d732f76d7372d8b5f741d2a3766a7d471e3ca2a8c28a6afd98e6de8521e53bf81f5a70d7f6d2fdbe82b70295d65c92dd70d2aa33d8aca4964cf7021b132829d6d747a54ebadabe13d68827b60ab780aebab416c5ef9be0e5e9587b86388aa2bbb2900c4bdfa32df29faa33e96dec0e4eb34a6d73ddea38a3c5efdaf9ed2aad2db7d473e29a533))))
(br 102
(br 186
(pk 8 22 0x165ca3f278e1fbf66f1384e2f8bbe5fd5397cb037bf663c6e5056f26416303efe8ecf37d9e0b5b2dd9e82e5c6a6485f2249827472ee95be0b1b17ba46b8082fad836588cccf5f7d0364f192321e6f3a05f05899c90fd7f41132fef1e66963326f46f228e3927baecf5c9970b636f14fbeb941e0a139264bbf62f8083c2887e7482d5444b36f1c828b9775d7dd14071e64b9de9264199c6f7205c1183936a82c751e82c62e6f72c0f1d4f02c8aca47f1bf)
(br 198
(pk 8 24 0x4c9aa673abc2743c91ad9e151d632091b67c5d82f24d770c04138bf25f5c34f8da055f18ff7344f4d1a889eafab8cf55cc9f68d720957c3f8f11aec60bc92bb32825533006695deacc82cea3db7127bbc27b39f8e03d5fbf0386bcd37cdcdb1e3855166474af65abe35d1e4cde8743ada0772aecf77f15e6d5b8da742a0f3841eae1a889e6d648122fdb11d8a5f887d7114f8dd93aa3d8c375db63c3a65f5fc4bb47f28f623be4d0eb6bc5cabf0b1b)
(pk 8 25 0x3a437fdcaaccae4ce7729fdd0d9f145de8657b3c9e2f89e01dcba416150ff7cb93a98c16c359e4f6fa6a4d7417d9fd72e4da9a556fb3dd7c922ee22feeb9b62b24ce7324e9937215becc60b67a3847b9339dc2e60ddfcc60d8595f734f02dd59faa27f2e678a235c1b0be63bf0f10ecd34ce37658ea2a5ff888c560bfbe4d5275d282fad97e635f1b77297fcf33dd2bd59b9fd04e65cbca34640e6f11178ac7124b7ce8109c82f6e394b2449c13249dd73693ccf34c30591e7c152dfc486e97336c07f564ae4bbe51491679c241fa7449f1c49f1efb93c6e3367b0ce1bd0778517b6d3715f764ae4059e2f8756def0bfe60bfca3db6cfe5eba91cffb4c34b3c04e1e91986e47b92bedf4f8a2eff4f66d5e85f0b8f)))
(br 96
(pk 9 29 0xc92d86e7b0fdc2b5dfb27828be93ce8db6d3dc5e78a9f202997326f4339547381c41233f5ca4f649eedf395ead73862a1f9480c6c7d369c910cc745aca25339e910df2e0e7e958da19cd112b77d66cb7515f7a8e55aa58366d65eb908f09c2279a09f977cf7daff4e30b3e8373456b5dbe94799a22b5c3cdab3653c9b4a6368392918ce0eb3416726f9b6e13b48b075aff495666d93166b66fb549cc68e2b7e88b7d26b31b928726d3a3d7748b51b255f1183807228e52c47c95b0dcca0b36bca4c0e7559af4cc07ff4db7325158e46eeb99dbe573eada4c1fa388f747b4c379119296d3c57b3b5cbd16d1c672b1e09ff635d778cd86932dd22df611b5ccf8f7ab715ea54e57b9ca83fa1fb9a6edaff57af5116799fd27575dec3ace03d18ddfa253be413ad77daf52af55cbf67bb2c75261e6e96ef773d2e8c65e038799d464a03fbcea144a73efb9572cb370144eda13d99e4cfb5c8c37071424dfebc855e25ce848154acc3887822711b2f5f6416e83666da3691866073395ad81)
(br 180
(pk 9 24 0xbfbb8d2531c519078eb7c7bc9ee3ddd46cbe069eb66455d8be3dc9a9657cacea36bfafa680fb28e2419288b7dd7165de66a39d456239b83ded1260f22a4251b43eb5c7b475b6111ec7e8e03437aadf30c1e23a9ad2080e54355ec6ce4ad57d6b9be6e2b231ba723a040d9d0f6990fc060be45d3eae65b1fbb9ce5e6abeebd0344535c2e7aa4d5b67ed3c307c236f1c8565f6e3fb4d378d7019b7ba5dc4c8d93df5bea1aae5fdc2c5d87f3529beb7dc2f520931836ae70eaa6a1f0dc16ca5cede31baa54e4fd812f4e5d779b675e17daeb9ba0f2388ba4ebfb2efe65eddc05736b8388bf49474b637e6dd7bcebe1a1f94cae235eafbdae6eaee6a95044dc5f7282c23722d7eb9d79addc115b82d66e5dbf24029cbaedf4543efa08ebeb67d0f0be08cebdd9c855db5c85f07cd4b5dd4b2ecd3661cacc0b5b57d7a72a2d7bb75c16b90be8a5af66955317673c7bf0597af9cdd81eb6236d0e123761d5f8acdb5bada54de5df5c7b3908c2cdb043a047eef69436fae521a53f72bfc73ea99d46eebcd330dd1b4761a45afba08373fb55e4ea6da8cbbd86ad96bc9807146eadaee3a6d07dc65cea6551a69987204576eafcea05eb83bd1d4c9fc3)
(pk 8 31 0x3fc9ba460bbf67b95e207fd498e94c940d95406b96e26f22badf82c2a75e4cbb9194876b632e1d64c3c7496ccbb8bbd1b94ed6aa31c8ca42a2b650ed3705b94bcfab903d4c747244b302c3b4e2cb1d436e1a91df8376e0df1adb16051d16d47e2530e2d881f26fae1948b6977cf20b5d336b62c0a676f9bebbdf854230f2515837fa5e3877f7f16de2b307089daf8f72553475026cd0fadcb1569befd04dd2302b2e00dfa088decbfad7df1d41e6f3701e1fbdee13d8dd1409eeb5ce42f927c3268a8233bc728a7b8cbdbaf8bc712915926b36f8e274028115aee4f0be7bad71b8bfc8b3bf1185abaec197228a05fe541649bf5f1b333d526f7947))))))
(br 154
(br 122
(pk 8 26 0x1059d73ae769b8ca42484e4f4ef8ca848793c7ed96e13848abc03e68489deb7e45dc54e7232fb11e92fdedb62fcb7be250fc299227915afcb875efc3d3fef2fc2ce76e5b95e0f8e3df1129e50db03e6e8764f2422649958a3071b3cacdba2b2db94d61595a0b76c39dd44b554c9f0580c6e7539528dba546cc9db30dfddfb3b547c71099bcbae44df86e672552ced5f925ca0b6a9863b17d918373d16bb64f7d27b30bd3e03bd0bd3eb20e13bb6266e84f42a6bf0192bc84c6b018ba23943684beae407a2bf0984ae5d12dea9a2040e597b57de45f)
(br 157
(pk 8 25 0xb208cf8e449cf874883b9474fe94e85e457ea067d3571c1b750abc935e6b3a23a8193eb60a7b5c09d67c7b39158454e6505bac072b3abcadd3ca705baf46e71f6d759b444c532ceec502cccfa1b3467d4b2143f1cace2a4906bd133519bb2627f92d9a3661d27bd938a6d1573e94f644e13598e8056f7c1496e12937d04e71c54e70abc90db62d76c564f85814743c7484dd61f954093eec07af8eafa274493d46df13d6d94576425dd93e9101f940f44acaec8546a63b67cb5cccfb3f817175e590a8e9096dcaafb32891de2dfa8e5fb138a7a229b32184e6b1984eee593d49c3635bb63881e9ef289519eb7a05abb8efdb9458ef8ea062c6beddbf)
(br 113
(pk 7 33 0x328b405c64e153daef4d46b09a8d14ae59954488b78dedb00b9fa80793b7fec36dbedcfdde844fd9bec82c26b95b955a34ed78de157956a784f5f7515e13f84d5e76b2a8c76ad44abe8ad7bb6de065900cabb6ad5b9cd3de546af99c36ccaf56cb3ca018be5db4492671d0d83c2faf4e2dd)
(pk 9 27 0xdc299392e89d445bb42a2f12d99bb5f2b81c1e1b89c76bdf29c93f41f649f930dd4eb6688069d2a569145d79f4af9fc65689a35a575e9089cea4ae3acc726b1aa55a730a53b6c164aad5329cd698e3eabf44a705f286c0f57dda394d6479878db83709dd2baca54729fc0a7d57855ec2b27cd6571dba3e4b236f440e4f8dbcb38a7f5cb8bc53931c51914b29242aebbce89baad51a3217de6dc533a5cbbc8cc9ce9757bcdc4274bcbdff42bd4de4dd665b05dce5b92a260bf11b6c2adc53f1c18b9cdcae33c58264af897585590a9654c142bd4adc9527f8b1617dd2f604fbbe24f0e70a17def04de2654240ff4acd786d829b878750b71bf6c2b324ab71b714dd1304c096e9c6ad381819ea12a68aa7ae5cb61314f749a54e715e0f916f07ad7e9c8602e91bdebae132103604a60684d66bb8ac7607195d55c5364998a65befd937fe96ca36bd67944a5b055ce5e8e4f617766f9d))))
(br 164
(br 122
(pk 9 28 0x1760deed1c930f4521448d75989a1f664a3c199c9951b713194c1e36c7b98b6445beb9ccb6b7037933953c8396ccb666c911bf1590b172abb23b0c1ba395f33068af30d8f0588eaa530cdb605f288fc195798b6849503e185b6ea4c565356bae66bb025dfecbf2fe3c6511e1b435ea137fc7117901ab80376935dd28f61bb29b6029321406f255132c6bb8976d2715c0295ca5e498af651b8896c4efdafcda30d7eb321255b9b5f58c2184d1e4192a9e83cce71b96c04459f77c523cc18996c8f72df9b4befccc64a1621afdec6ff2adcdaad01886df93111b1cbf4bffc098395dd71384e1e6db5c36c79ef57bf6012bc9dfe318df3ceb97e4ef6039b42c4a93adc0e73b5c0cd52f2ff9457b956ec8339f75fb33eff6aef2b81f32029ab552a0b06cc613b96fd4f5aa37253d84bab097ec5ef236f3c571427319ba2f13afd2bca251e3a280899665795f23c58f2bf7264910ac13f297afc09eeb181895f4db21986e397546332b96e36b33ed7cb3bf932fc4a5e1fbde2fc9ccc56e39efae7d0da34b54832575c0be53955e2fffd1)
(br 112
(pk 9 27 0xb22b5b807df01d7f654642150aed88ead751c5bf8277a0d9e21b1d51efa50e9b15db5dba6d2aa7f0a263278f4db89bffb7da13199757a767580cbabd5deb467c5792bd7dd6ba396798bf5920c09b5cd5bca619178eaf801a198619713216fb973ee780de88e8343e5d0744d14ba239bafcdacf6493d0fabfca08fa9de7ecf6ad5de87c6e4af535c47b22bfae1ed151c06ebea9d7bfff81398e8ad5368dd6c8a55007b5cb5fae9fcae3311eb7b37adc115501d64aef78eadfd57dc0799aa07632d75b01e6a5f711e2ff914763226b5f5391d7775b68472bc50fca6fee077580b7dabca3180b972a948fff7b2916d775dc8daf1c90830d715bfbff95d7f2d8cf31ebecd23988dde425bd268a8e3b663af916670fc63f26671e9c23889d5983e328afcd4ebeee19bd4c57efe0553bde337299de4a7aa2981138f05dfeae389b86b98f3fcc68e36a99cbe7a1f5381c23ff95f993c65b2c96e8ecbab710d0b)
(br 158
(pk 2 2 0x1450f)
(br 102
(pk 9 26 0x5f89f2667158ddf565a20227a1466162677d1c4057e7565fb16257da20d0d9f5080afe32f27cc57a0c1dbfa4c3a477c7dbf0a9bdcaca07f3680fcce565955fac9cf444ce64138f6498caa165fcdf67016bf91687d7e9e741faa126763dbebf80c94565d67ac96c6efaf15f906652be16e56adb8490a9392a6a03012068752aebb72deb4f1232777d7247b444cfdde8bf7ed18e4a435bae74a80c6e38f599ca483e6138779e78ce4962db48d2df357c594b319773267a6dbe9b4c12264aa187145887fb39df977dfc06418d8eb13789da656155a034d59efd892bf3b4872bca08be392acb251fccaa168e5fb55e3d723c5b8f6a93974850ef3af81ecabf8841e5733b1676e799e04bf372903c545624ebe36078cb7fd700fbfe3c48857f4182a956473bf688dc759ff437df2cafc47c4bf0db44bf675697edaeb2be846d5b015fd7bca3ea3c37cabf06d0facc92eb3a0de2c65369cc2c27b906ce98c4654c1a0c2b4a70c923963e8cedf106c8b20d8b5c8899c1f7f2ff649fc43a359de836aa1d21e4926df15357ae2ae7a3c5)
(pk 7 20 0x3791fe25323af4237f2389f545e5b19bcbc5cc6a93c790ec86e47f78a6fa75c5cf2dd9ebd019305f6794950bcfaff2add4c8e57fe9b9cfb109d62bbc53057bcafb98582753ba63314e4c861522c791fe453e3bafa21b)))))
(br 157
(br 180
(pk 9 21 0xfa7d65594f83c851f5b66147e4b83ccebd31eefe42937ae06e6c50508a26df6d81deaa62f5964c9a2b0dabebb797d07a4ce926196ec6c04b9f7c6729959662997ce93ef2e1a296d65ed75c931d6e87d382aeb949944248d7657292ee6a2909d7b6d1c70ec96247797d07aecb467675976aafe4d9f3a70d43484b28e5fe9946c71eeecc3aeba7d86753e9187bdd5deeb99486a06dcb90a4929c25486746a9a1b30d348743c3ad9eb3eef43443501ba49a64c3a038a44df5fc541b5b2115f7d66ecdf27449648c2bbda383ced96ce82ab2e5def211d0d64e1facc1e04df70c74e25fc76695f13a9dd43316c087e3a0abae3675ec84352220d5e28651f95ff48483daf70c440efa4730d34742a5793bf26b549b3e1d27e4dbefa0e6fc3e49aca0c93038a5b61e591994e0eec534f6ca7d0d92ea66f876be0fbf0ea7c1ef2fa53a94282b7b5f708d2eb974a7f762820c7215261710dc25f565af470b)
(br 114
(pk 7 21 0x2a4de1907be75dd6fc496d81f2fc9bd75886659750709d2e19a9014ad9449b767ac982a9374b6aee36a4d1c9fdba471d77ca57f7d03e44070b1b62bc0c2b9f5fd3f8b5cc7a8196d7f1682d3faa74a4d76442d00b54b6af61a032a81afb5991ae274e1d66afe0727fc8177e22934fe6d4f)
(pk 9 31 0x44bc96c8ec1b7d76cb33b7573b16522b2ec15f4150791df54c5b5e8ad772983dbe475dbb6274d3a1de3878a86bed9f196ef26df70e72c93bd453af76db0eb3efa235f9f64c8ebb0724efe0e8544e9e3b32b2d7abf793aab446473ecd0edfc472b15dba653593f268a01dd8d92609abc2c02116d3dafdd2828a553bc5e84c173ef2e18ea779124603ad804d6bf5dd769aa0a2afe6675d3efa5b4519d98bb41b75673f8b6653688de59647455f8d61ddd82d0c8908fd29328b78520c166d8064c9fb330bcc9ff2298188d775faec9fd660b751b64e79bfea94e9a6f9c3275988493babc47565d39c315bf1629ef2526ffd4f82e767cbf3e27789d37eeca75d887151c2efbf8acb1d23b74ed110b48d354e1e6e8db7571cb6391de331f6cb4f452185d90049c1e9ae388d7657027bacb1b4891deaa71b4b49a6bafe78c9cf88b642cb37b99)))
(br 122
(pk 8 25 0x6dab8a66e9a476e9862513c2e7cb2ed169ec37fa07bef1c9f3a80929127cfa574a250f30cda4d5d5772381cef2cae775d3e7d0b24f16af0ae04ac6d2382dc700a51b2240366fc01b252fa1b1582d6c0273bf07909b2fa8a2d031b6df16a2932a59b57ebb938b621276788a2534c37971cea9f158ea3671fe8b39f593ab68799f2dee8982ccc6d89e1602cf552286faddf9299e821fdb64fc493ff6810b5542735964d705af732399120e751d5efeaf5665fad90929f4f7659e16d9cca4b929b8a7343d816c4f53d910ab779cc162bef774b24bfa807fad88b4dd7b6d97e6697b098e5f68864cc3272cb7ce636bb2145470db421104ded1d645af223e7b7e7c3737c6ca456f20f578f)
(br 112
(pk 9 28 0x3745b0999c1c156574a12e6cf1d61f95cb75fbfbbdbaec41cec2831c97250b7b014dcafd397ee6457219b7c741704052d2fcd52b8986772fd9cdb6375388b231482044bb9bd4051a54e5273071ba9c79babf8a6ce1f14cd42fe3decfd8136b9d907bbf854da4bb9d91c9d894ea298667b6e24aa745837e63c749990d4e229a76809b607de36456788a6af9e016d374b204efae013076ebb64253416f8d80edb25d647b1972d8fcaa5fbc45652531d52c2a374d2125c46e706e28b63d1c52106077d35f4a594bed9368eb256523a68ac36bff5c6516f1c1fb0cdf3911cec25fc56c0732a985a65268388a0d7c02ed0b6266d41539b63b0bcc9be2203883f52c4bb9b8b1652be45ef30ce18edfe3d4e3b1d40a7809a9f31bbdec5b7d64a514f61bbb4af9bf094dfa0690dc38afeca0a0d9695f2b054363b77fc4dd6d036f78acdbcc47c25ed1ccc80f1e16017b4f5056af789d42bbe3b7379059b59e57fde6abda9faf)
(pk 8 22 0x3d94e27757ed5f09d5f6f875ecaadb2be44af8d8fdef8102c3ced2cefe016fb86227613a52be2558ab9f4f275beb26513a4c070b9f23ca73de15fdd5a4790b3c2a4caccb64a1969e7cf1b27d3bdb63c59fbe6e6f81e16848555a7b7d9a894f8ecea1557c0ead7b45b2b0df862dae9291fe48f930733e651b04c052b1949f32e768a4fcd596fafe5ea9a4f5faa2e94d26f2ae17453d7a2c0e41b7cae6fa093399f655af20467a9ab4f1fa22e2865c6c1ee5c8a9)))))))
(br 158
(pk 0 0 0x0)
(br 145
(br 152
(br 125
(br 114
(pk 7 23 0xdd1b708db349f371c48a6db90be36bdc7d9394617cae2b03d682c4de7cf7198a82a1b297fdd8dabb29828da754deb815afa6814a5f5fe33bf3e93e7d857fcb6275f844dd192e7ae1bbdcf513ab4b6e375dfe2fef9fe561fb8c36cb3fc54ccdd93afdb8a6a66799eaa5dea3c138aa793608ca73ff473b2ee40addb692afa0725d7e1605fdfeb80242d764427e147)
(pk 9 23 0x3e85f10e37b9308dd7322c585af4565e85f472f66ca92b0413e0f2a8244ebdf85f52c9ebb91d6c5b7d5fb68233fc23691dc2e1afb8ac22669bf3168e255fb7c8ff4339b149a0f1e3a8db0e3af0be94a6af4ebf0c1b2bfd80e5bad37c3637251c46d877095c56cb0aafce4152514dcd343766dc57af53d41c8e17c0d76eec43335cf5cb16faee635fabbceb91d77f50922fbf7aa0be9e453694b0622bdc923dd76111c87c23eb86f4a67c8f70972db04df1581cfada720e5b456bbb840e82b623973beafafc44669f4164962bbcc32a1cb32555984654fb7a5eef89414ba20d7eee238be164fe016be076e233385b18f23fae62d1c4cea85f02ff5ef4ba05e582fabcb2e5d3f71efb7377fe2fcdcda8cbe8fb4656db89542abb1c9b64f2982dc37b85b93ca65405872dff9342f815faeead369eebb27))
(br 90
(br 209
(pk 8 27 0xd82d3e6d235fd7657f5e1fdb8af46eb3009d839659f20f5c2fc38395dd7efcea5dcd1f7db02d491c8fe168b99a25606c061d7ae1253b4f688d762b1b4fd9bebc4646dc2528e1ee2fb6cb35d254f7d11af17da2bfad3467c8f4ac10ea55a22b70aec6e73ea1d0dc2f0bed51bb295f9587158374ad7efdcc11414fe1fdef218081456e975cfb875dbf7be9ad103f17cdabf4711c57725ca92fc8fc3fe35eb36e2376d29159f61fcd790d5eb5534e64cf57e9a6d294775c6d220beb35d1b67c4717dc8c18be17dc87e14dca1e3c667530a0b24b9eb82fb6ff8662f47a7c7695293902fc38125492d792b7ebb7b8fb19eff8470a1f1974f9dae5c94a51daf5fe8c5)
(br 195
(pk 8 21 0x12a5c985ba57dfa0866da25c3ada0417f545e268ca8f2adf36b5efb475d8cd3561a9fdba631d94daf03a3f7118428de876024e439d10e67cbf1deff3685904afe11beb317dee05febafe9519a4fb025c68cb84a51ecfb307f47a7f0fdba82033b4db70a3836334d5c8b47156bfdc275d1298d517eec238d87ebf29afed5414d3742dc23301d790f3e6f9781451995479b602df24897af81685648bd05c2e33a1bbae9f7bc5)
(pk 9 23 0xafdde4b8e33664bae1391d4d012b30be01f51d91c57c66bf9147acdcb8085f238bfc384c91471582febc46c93ae6b8447f76d1fea23cd5eca84b1ebf75c77974769a471d0bf5a3a572bf018f70b320111f536d779eb9664bdc9e3b5efec8f7ec2f6d5f8092cc0bd44f475fc761c6695f953066e23ebf721fdb8c11fb47d12be4a3abd2c406bf75daf15f17c74068ec91afeddd88f7f14dd43ab37ed7abb3b119251d3733888bd760be8e0b35faa49648378b35f7f054ccafaeb877c476bc2a5d114d1d012d1178eeb6282f807d44406a7b9b75b89866d10edb1ebd1c9cdba3b0129bc252e7cad23ebe9a16c90d7a380a56bf049fdccf5371791edabd11ed9ea17d6e89d1c5350e23ebcd7dda8c065f809e11c85eeddfcea5fc08029517d7feb88ebb1cafed13b2cc05357f2eb74660270d1354711e56f4d782fa38ed662f5fcba031c886ae444077c5d99a557f12ebc2cd7875873ec98ac6ff)))
(br 83
(pk 9 29 0x17ffcb605295fd77336588d3e5f8db7d5a2f15ad41fc391f763a7ff180b1905f736e8db1e8e5fa1c8e8ae682c35ba9fd775fd763b47cd2542c17d16f43af705f3d7743f0cf1417f75fe2d52d668e4502bd3682fc784e7213bdc17a22cccdf4566d239f6b320b1c9b5f4139d7d368bdaa66c340bbd52f44271ccfe22e8f3374dabfc393ed14a81e3cbf822392a4e68f5c4477a3ff63aa1ca456df4d7ed965527e8d057aebb9b557f0219ddb197e2fccd4b5fd3faeefdbd48ec65fff81cf72789f846d0728b1930f2a05119991cb33aa68bdd7d10e5485d3d15f96c0d36c5f36b27d445331a31ebbf5013fb1a22f9f6bd36c665b1c95833b368b7c565b0223a6f08ed7db3f8b61fb84da155d9d48eba47ace08539da22f335dc72757d956f93c77a31d3fbf65d5dbd5ef35)
(pk 8 29 0x5f52a4d3736afd76186cbe4ffb345662b74406f4db778056cfa391ae9625744b6f709cf7bb9148efb35413d53d7f0be0bfdb2b5c9f63894d5a15ef9d4ad4a6d2ec1c830e57c476fc537129c999034727d8362a4e2e4dcda041bbfd7b188d662f1d017e3d1c8fbb5ce5d3b77a4cb320223256cc94bb391d41a3a2f9a96dc3c593eb30e7eb7ced0aa1d7f3e979a37aa32553e237ed92451e0ec8d0eda11439de1b4ebb1b9b0a9a8ef10c2ecd46150eed57abfab51edfbf0953b637b46d08e5456b57d27f441f08a5051bb254ddbf0bebfaf56c279a2557f5e66ff))))
(br 178
(pk 0 0 0x0)
(br 92
(pk 0 0 0x0)
(br 164
(br 122
(pk 9 31 0x732bd9653951be00d7d66ce38ab9d1d86cdfe1ab4a43a60f9bae525315baeef4398cbbdb5972b1221f675dd120e9fa8cdf56a50275fbb12de889affd212ef4a8c19bac72a537ecbea3252109c50dac61562a6afdbe94f7151bb64a98c4c94857b1e5b18c5dbf4fc84af27128b9a6a8e4a91e6d6bb0391eeb1351d7cfb1251d992c57a47ef9f4aeaf15d4bae4a9f97861a10272f424944a6a31ea85647e696091326bfb5ea3876e251df494c72a248389475743a36bfa6725caf2ea8ebe20c63fb7e210aca6265d038cd5f73eb9d757d10bda2bd7ecf76aa6a68a3b7d7e5703d92be2bb7caf5ba18c2735fabb3ef3537d64924bd73eb7e1f238df470192a4d3d75ff5832abc091df99095bf6886ca5f5becfb92bae035f65f0bdb48f14b62bd28977924daeb99c9cdf5d21ff1cecc4ba65ba4295ea32906d665e0ddd8437e9283f928ea9cdb64ae144ba2471aa8f13664aa3bd351da12d8ae73952affac9a2f70b)
(br 117
(br 125
(pk 7 21 0x11eebaef4a9bf15738cc16f7c4349f837fdf97aff6e22b5d8575e6f9d976d79954c955feaac8260460c4d73afee4c93ff9858b609ebc5e4a02a7dd2fd658cb209ff939cd4e719bfd7e419b92a4a02277f93e7e6d)
(pk 9 24 0x1c630636e64a2a724aec7792e1bc526b7a4ae2d6e860aabf1e35e5533acc3624d94347812c836925787e8f17baed792b095f19aec751e12bf4ccbd8b0a92accbaca6f84bbe6bcf54aadc0a2b0b2a243aed61baedda76ef48a1bebc07ae075db9a9760e0516e413112db01265abeb1e60ddb59935b9224ea993559da8a461eb9da5e218436d51b71952570ab96bdcc2c8976ecab8046edd32bb6a317bed195c6d55f8cd3fd79b89b73cca4f29a9689b34fc562f3b776e636a7ebf05ebc4fbbab89e0575eaee60e59aec9c4ac489dbf6436daa035f7edce3c8a61de88f73afb7477898032ad7a7f6eb247bccdb41d0147cacd4c94ab744ffb27e9e64bafaa45bd09cd5d7899d70cc06be9fad426df1b81d5f162bedabf83fb257c9ca39f91e5e52d539de8a3afa2898dd258cbb15892a31b95e768ce333e97a8ced75f06d7d7c75cce4d44c0e5b5f7c1b5eb2bddf00dc86daf935eb80a5146ae6d730b0ddd7b519c75be3b529d7cbe491240806e71671939355955065ccabbe6a8ac122715ff))
(br 112
(br 180
(pk 8 25 0x1b466bd18c4c6edf78b256e45431b8f5c840f9b8c645664a9bc402264e13f596ffb37d73d394e458cbc4173515f212b9d757d962bae273915af0998565d6f5157fd1cbee3bd7784691b53d570ef23ffc519acbac0798ca8cb2495c64b89aff8e2e364ab98d640e039994daa099b40807f623db8049cd523b9f59d3de0fc6e295487fd9a4c3398a273d86a35cc2673bed39ebc1fb97786cdb30a33fdd64666f9ded5398103bad9385)
(pk 9 29 0x3fceb53167c6dc84c6f796cff8a7b84cae22efbdaeb86c47199e927ae21ebc8315d4c75d1dea76b8eb35bafc6fbe6f9d88e24f5d09c3dd7d8a304a3a79158cb7b21de75a7839beb67bde915d73bc5aef6ebe908be293cc614a389acd654b01de9ee7f8388691426fa42bfa962f31b0d6e287ca63b0a2991de2e25b7acd4ebd7c75ef4cc6bc6e29465feafbe458d7ef81e8cc6b9d3f5fab4616d0c60dc65b4ae36e2c6db9d66df2502949f67e2bd397f539d6636d5318d7fbf159738ed7f4630adab9ce8aeeb01b712789d3f36a9caa9aeed7c1b2dd7efbbfe23b7bef1b2327d4aa14478aefff2edf8ec37d7b74615f80d966325c9d3509d49ff3f0dc765d6e958841fabd38ae64c654ef709d7ef1b3d702264265319b74ba630fc570543f1300eaf0fdef25c6ec2818a713beead0556c13cf0efeb98c09fe7ff5e28841ff89fb5703e495b96c766347077fb23d9e6238478a337d3dc656d6e81f5e4f591b74b0b))
(br 102
(br 182
(pk 8 26 0x5ae0c0aeb8086c560ad5c36bfadd9f76115ce867615f9ea748b60c2abbced472d4bc295757c6e335fdd713a3c045f1905ea67aebabb160b5ca3ef84f61735febcbf5b7d23cfdabff48328d5f3a4d70a57c14face71597eae1510a1f8e2c91b0bd192710ef47be33be38cac9a584df6af5c6175d6c4650dc66d6487eeb811852bd6921dbf59aa323a2f187e82c94495b01317af5aaa8a4fae6ca57f448fbfab4da5a9d1b8ce65bf2d454151f97e332d8afae871aae48b64a1238b164b87e589193775d662aa55ce523337feb067d1ba49af15179f46e84da2c572377d60c177e5bf1)
(pk 8 26 0x8cbac92551549523abed79b64ae8f312b7a9e15b7c08aeb27795b8b11c9f2c952bb2827b0649f536d724ba3d9ee30fcaa8e434d407aa12a8fd6cc924ed939db75cd48602c215ebe66592dbc4bc52d12523afdd6272fec36a09a58315a7b32430fec913ca9287eb901954956162c9aa5c1bb7217de7d24f321bde2f2bc713a4a521db52fc4f47016bc972c3b868868bbf3f12be6601428051eb501a57acc1a5cf1c58cf57d50e2c2271332c47f13c41d578c9b6c290ab5e610d5515f54f7b085813cb2b51c573732acafc57daf5c5fcda9eeb82d99357457a8f5ba1))
(pk 7 18 0x23decafe13139fdc5527dd1ef2a8a27b2657d5fcb66edeab54e9fad421594280a56ff54d785826f14aa2b0663e618f55ef47084b68bba4711e54ce45e6bf9bb3f53b24995d0d7a3ea9f6f42fc1ab4046756a512565f6d4ad11d0bd62711c06e40bbfd1113a22df30399d7f02bba7a2c5b068e11f04aa9ea9938f24dff11b)))))
(br 157
(pk 8 24 0x1a26880b5e85db24afcd1a70a88b16c2a6a01575fde2bd75bf678afc7ef124b16871dedf7d0b75fbabd108ef46a7d97eb15984cb39f1187ef55ab7d8b24b5e3bc07745c5869557ab9c893e2a4fdfc034f14c180c7205e8bf622eb5ed90dd3951a175a5c4c8b10211f53c51abde57caf3f17faf37eca2a1154d516915b82d968abd9f0e86b02fdb28048aab74e10a4e00a19f0fee93b5355a95cb5bfd14f)
(br 122
(pk 7 25 0x1d09c72a613cf948d6846bbacc344e896677875f495fb73b200a5eb913aaafb7c8975a29127dd61eafa1b429958516a136889da723a82dd661bfbafb977547681259df57d3c24cf93ef44f4ff167593da20e327af7e13873a2890381ae6d562c4c7ece777126fc86d136d975d661b44abe13459a89ed559a257bdb)
(br 104
(pk 7 23 0x2cada7994af9b87eb70e67e1b2b8b74e05e8acd7f526c453db27daf7329b0a6bcd6a45b3bc5db5eb75cea5f477f1ad51216d94f368b6bba730b440b32332bebb1540c509ab4bb5968a32c198406b74fa284cda43665663327)
(pk 9 27 0xb6c82c2202370da8d4e4d6cc99f56bd3fafe61abe331ac2983ac9bdd8bcc2429b6adf544ab8dbe21b251d7d0ba727887223be78aba6a73953093f2b0dd57d43945bdfaf2c8123c54b5e5d0b0bddb158555f257d01f49b50736a89d11946ccfa79f4aa2f0db2477a1824dce6bc893f3f5200cd69c52366bedcf6b323321ad9af1302d1653e5b252bf714ffad499d3d997bc4fb73684ddb4a9397a4febf95457c0abddae719f44fa922dcfc517a0b4aae9a31c566d7eec86c04df42a292bea15329ba2ccee7c49b25ea7edb2ce2c36caa9c2d52050c76b0595f65d79af4537527b67a861010db754b00a9f5b33b7125fc4c01f50a8dc992142602593140b513af2b7a27f2a86329c95f30a975e116cc92521b9519d2858225d01034ab7d46764652c80fa82c5661cbe376556e4d24293d4e392d1149ea884bee7a8d2df5dc856645469d4b218dc26c95e9b6473a93da5e0093deb8512b859fb242645a71bcfab96675c035f294fc0ee1af456132256cdd550a8e654154f5d9665e0ea9ebd3719916eb9875e75c2a1faec9c955f85ac8b3956bd4c1b01a7f187))))))))
(br 152
(br 169
(pk 8 31 0x1779e87cdb20cba6501411ac9f8a930a8c2569f57382aee754673bb0d8b1389ee56c986e9fd78cb8b60f8668311ff466bb1b9ee931ac36925d8a93ebbe27d530eb38c6bb328bcf7c583aff010aba48378816bed7a4d5c1aceba4ad4992437e2bf8bd76530a96cec22cfdea3926570bee9279efa245574793245a96c92da8cc287ca65899d8b598546e23d25ef453a0395cbcb3f10e408288be47b5f048a760518f633debe6bcd7350f78dddb5e02d11781446e6a23c6e4cc5b394cf7615d3d70ea050aaddcf5e2e217d1e239d4996df4633b23cbc3cb31d4d0796dfe9fb5)
(pk 9 28 0x1243ed8cca74b6daadc52a32eb72547fbdb7535cbbdcf92a8fe21b19bdeed89ac631bda961b49fa4293f6a4362c9d3535e4aafe7fb75aa66bb39fec2fa6a19c123839c53d7bd90a267973e816f12afbc90ea39cc21b07380b5ee5cc6cf339f6444a9d5703c3bd2a4f9c9cf5ebb6f2158b339af1d5739f890dee35e331de6d839d7dc8d4b6cc8514d5b8b7bfb9d3929572efdbd514ce42c79af47a7c8663648aee94d679123893ff7a2cd14990be4e9522c446636c057ad55d8eb1a6ac92393c85614f17b9b81cfd4d40a7dacd7a9ef50be8ad799c6f476790cafa22389c7fb7ad90c66bd37c8edb30b262b04e8e13ff96c6dd2378db4716c8e4ee5c65d7380f7be27891c563331e786e4959bec2db6c89ffa207823af5b15ba5e2b368bdcf10be9aa3d667b90cdec2adeec6f478e405a36bd7))
(br 92
(pk 0 0 0x0)
(br 178
(pk 0 0 0x0)
(br 154
(pk 8 31 0x1a229ab86c2af14fa4c4e3702d09cc13826dbe633d539fe82fbda196b7f518c1a942985df72e225a9ab4e1368f485ab47ef494dcbc6904f6a8a39347a4266536fac13da8abc4e9215ef68acd5f1384c2aa78493e32a12070189d3e05f4fd210a85fd78a66ede0df53655f6bcd7859ceee9f70dbd156c3e99a7de2155395dbede1b3eda20a598bc84ae3ed091b0a8dcdfebbb01cae745784dcd3e2178d38dedc0dd7db4575da7da2131bb166fa49b59c5b83dd23584c66651bfde497570cb52b614db68a4c5329ed4266175ebd68bf65b198d6c58a6db2d4ac0ae952f111369aa59db8df5c4f6489f3a1cbdb970d8d65b815e84f7c866d0b74f451bef84cdae921f5abe2df5c4375887d72723)
(pk 8 22 0xe60f9d78489e8f75b45772dda96a0a1523fc4363aed48ee5d7f45499b6f1fa2180fe2e5c6e9501ff7854364e0bed59c16731b602f5dd64efbd63317b7d091d31a9d8b38fd7b5059143bc723fc405572139fbdb45a89812d4eb93b0afa08f1face675bc3a615d68a9a9555a42b578e6d4f0741c3a156d1b49c6eeb877c4848eea8750d6c31c2445d7568ebeaa556a8e07499cc6c84b98591e156dbf96a7bface6740ffc634d416bd399353bf5920553b0a371778e226fd97466b221a272bb0a6378b69fe8e436a98536b1607c862b59eb013eff8b6d65d607c87d7bb2fe7f9826c933d52daf01a39c78f36a9da24345b7))))))))))))),
(br 180
(br 157
(br 127
(pk 7 24 0x149985d1f4d228abce7ff14ab8663675f44dfad37e7c53e21680c27b3539bcdf8259c7ca653a96e979beff2ba7d5f8910cdf12d15125aec504e982737a34b56e82ec72c4185b6b4be10667169dfd4482658c70661697dafd37c1b6f95d77296e96ad67aba8c99be06a8f9bcdf7d46d97492354e436580ca54bf7e762a76789cba41f9)
(br 120
(pk 6 17 0x14e2f8fa2abe41896eb85ab533b71277514638a91ab50babe67f22d7741558fd0166ccbbf19d367467ff2dd1a22e51d35f99518e051d93)
(br 113
(pk 7 22 0x7a8d8866a83e8a5ac6efaa09db1c21d953be47f9475111efacc0f7791f3796b4521406ce75e6cdf1771a3edd0f6b1124efb0af57285c74cce4bb2ecba97ce52ce3e2737b8db8a9f9a1247cde2702a9c764ce7fef1154dc44fd45e22a9d72ea7164759cae757ed18ebb96b5fc66ca59172915)
(pk 9 33 0xd5e96e844e85c2a4b33a97c86b2e42a296b6eafe061de1548c7c9a4855fc4bea20b4df8f90acb55b317f21967ba25912f0df23ba1fa6a458449642aff641681fd3f62512292376f466ae2021445bcc05bbfffca3b365988a6d7f12d6b09074ea2fdb9917bd9e9b8fafe42896a4e51d275ca9a95e2d38d0c7307dddf215bc37f37fc9847ae0d80d56b1f4db2d5ff2374e423aa934685dd45f5e5eabefb89be128c7d4beec5d77aa9e9246bbd57c03cf719bade38b9a6d12936e2cb823affe8b6e271f4bd9eb559bae9a0aabc851158e0526c5ea4ce1c727cacb72e9a526533a48b5451502b3d63a691832f394b5cdac711b217f039b3aed85511e62e0ab5bfe3a49591d5febfad644fd3ae231ce3062bcc852d0739e16f18d6cb5987b5b3ee026afed4b2924fe9123f3ffae27239caf8f9651fdd3f7367edbb148a8fadc2ecf6e227e7be0b9ce3ee97ed35169c64e6f85e051f0bc0c491526d9ee3fa47cf783d923f7705d74e4cf6f8d85ce5e72bd2ea6dcdfb44b2d7dd67712e75ab0a1b2d63f8378f9a7))))
(br 145
(br 151
(pk 7 22 0x398e445c6cba74fe35bf61f8ab14048ab7dd375676bb251a3bdea59468eea70fd18e8aad14c4bfd267fd7124ce205257eed22c746bde392d7bde637017edc61fadc87042259d59bf7ec1ab8a1f25d1405aa7b49b440a070fc862d6127dfe02431480415662f72e66a5a9c3321d90cd4e5a7fc50fc9c5adfb538b504c20fcab142fd19b)
(br 187
(br 127
(pk 7 23 0x371a70c28fffc48a7266f95aef78965fd4f55443f32afdd452a0358237e0ac7751159ff3e2d3fd25093da1f03b542da25997fab7428b455f4d592698cd5a755a94f129fd041606a1fa31c6e024952b7)
(br 119
(pk 7 23 0x831c6cd04c1d8e3291a97d9e17f6522a437848ad2a32b09c6b13c45438f512991f30ad2571a7fa71e891f8d1be058394c2a8fa7c8b45d202b771a9c0d5b8aa22c74d2ae2bbbc49f9fdeab485404165715c8b45046ebfa4966f50ab4474c9265155c6e194c111df85730b8675f53d6d26f4fbb167ba8addb8a9c0749298e46eff2f)
(br 95
(pk 6 20 0xd36ea3ed343f655f2cf8949fecb294d9f2fcdc675f9512953b296a5e17a6fd29c5f664df51135a72d3d4fb596dae25117c694e6ac4808d6f56159653dae8d0fc894f6e17c1)
(pk 9 30 0xbf7b3d774caae26a91ba40411b27fc35dfa3e34ce5ba34d7e04c1c56f2ccb3bb7a3df512f469eacd8c25ecdca96380f1f7f847369f7510d80fddf68844f68f82d65ef5eb2437d9678b416b5d1a1f92fba0ddf6282e6c8ba264b09980b7a914d9a606a021fbea3f04bd1548e58618275667a02223b5925d2c194ccade26f7f54f5234244d9b37fd355eda22c7b29b424caaf80b45fed5bf184b42fd770b197eef916d15fd4823677597b8adc00cfe6682f5b488fa31e6918e495b95d5c537ff5a30763bfd2a570352536ae254474c04b2dd69962b71bef9be3622848d3af8ed76615d65ec3669925497f4db289fdfa586e34ecb717fdf889df67a6978d38f53a4df5416022cb4dbc9b1bba5ef46ee26f9c4dfb5cc96102e0b2c9a461fadd691435aab378adc3f2c405b89bf974e4de8958467fc7d690fd6e9b2995122d4b5dd654e455947d9334bba96e857df4ddfafeb58b734c6ea5ef9642a3be69c7c360e413880fd4444d9a7ee757d1569113be1b5a7e904d9ea9650d311df493e9986eea5dffd5ad10fc8b2f))))
(br 178
(pk 8 26 0x9a8de47d0da6cf46b2c270b03f6f3b806bc63bbb16e260c9dd20b1de9367a36c71a636f7a1a35ba524accf46e9abf6dc5267db96849943f7d4d440935b3177c7c168d34d6b8e53ef524809108809c411036910950d52ab1d6961b70413fe0d53e4abf76389733d28695d1a46e24e393301a9de34ce221fbc436e2044a3f3f6e30adb8dee32ab24bd1f59cd8c2932c726ac21f9248693bf65addea4608d8e61bd02c570c21605ff5bef9fe6e020deddbc0b6e9be3e05a3f4be1f8df6f138e2f780a19bacb1b06766dd012ba6aa40b65df850dcf7edba677486d96026f218de388895dfb17b3d3fa3ffe17b747e3749ab)
(br 196
(pk 8 37 0x9669ea679381666a5d99163e056cdbf831c935a626b9f5abf1d33efe028719954b4a8faff446e41cd29b2f9ed43e156f810a528179edf0abd78605d16810dace682c0efaf55fe890dc30a99f268b0b58cc9de22b4a957ed7f286b28932f61866a55fb6f0dbd4aea5804542da71a697128de833277aa3e2bd10cda30f91a7234d0c44f7856fca723eb1ded4bea7a4305984de5702b86a7519b44970712d9822b31cefcd4d1b484ef534d4beb4dbd90cf3752f44aeb49bdfb33efe0baf8362547cf57b52611d33cdd353792efab25e256cb55ea550c34a6a2cb1c88af54e4ba9eacd1486b722e78547e269be06c855c3560d66f50fc7109c2d7f5aead5a45c526ab1bf510046f4906a45815ea47c1c3f1c436fa37d9af407b48dcea392f6dc9aace9c37e18df5f56d71)
(pk 9 35 0x4902052d62f2aacafdbce346ae5def5aea77a8dc7a4d63096885393a64c61cb1873c6f234693af444114db78dfa392286a0d5d8808bca6cf58e4c88a343de0d49d9ec2889963e017188a19be6e269179859e228309dc653b48398fd381c9986f6933e3e2368b06218ea4d96040b63eff68a1253671d320ceab352d962fb24e37eb48dae24b63a147100b274acb6f88d9710a1bda596e305d2fbd9d223010ddd28e77b23521a4c8fde9a64d809c4698d86f7e8d4b87b25ec70ce4e5a41a6df46e6f5246a97cdc7245406669e7a5272359c4ba0c6eea2bf33d1f05d9a7f449bc47f27a6ac1ed694db3dfb4ab0ac74ac196b1caad7aa7110257b7ed65dfdd7a2f67b0bea253692856590c7e198d355218517d449be495ebe9bd128fa9c6e5516a6d9c46938a29f7c8d2db7005bc3f4ddfc0bf713dbb0d2e5d6ebd559273af4d13921f82d4ed15f71de69a2ac90b35)))))
(br 151
(br 113
(pk 7 25 0x4f66d71390a9abd43f2ac52cf5138d84e71a0562db94faa2c95cc2954d7aefd9827b2b597b044322ad2ce4ce652430b19d67a213a9de29427424e7040bfe254e5d86caac95fea5f68815094103184848d68243f54d40d5921f95efd80c5ae9d6e6ff510ef2692520d65d43513bd8b5f8cd8ea5249c1590287f69)
(pk 9 30 0x2c74f94ad708d02af99cdf9a21ab9daa468d80f6638adc9decbd3d955660513b2d7f5d339325af136416b172bfbc5e8901b06e6675716f8d9e6e72ce1215eae36ee92180a9d38b24ebdea2218b239018bd395c4e2f14494f6e16c27fcb3820ad77234bfcda4df53c988d6eadd15cb8bcb5cc86825320b99396e8d4495dbea48df2415389d3514a49613f51ab0b40684b06ae2028261731c489ea5bd97949e88064144c254e5bda5d243010e566835c48253d717360c0fae74486c44a77de4ce6e0549d057af26881a9d5c4b7b48e241df3094c45295601376e2bd110ab985e5381c4ad201c12245fd441395d92bba080cbd17c85265a74d1133d92ad84bd116e22d15a0acd351385f4e96d455a6c11de397f9e29ae5dba654a8d499641c4e1772f5aec1bdabe894125f23cbdef8ffab9a965e74413f34b9ea5572e4c90ab5c729aa348df3144266db9f6a19a2ab2d0b05effb77aaef751688b5e2f24330ba4b77b9b))
(br 160
(br 115
(pk 7 16 0x106f7a9c1a85d8d46e3a2f8d0bb2cc2977de249d571346be3de728d5711a080cfadfc63de34c0cba39762dc5ea83351a62f10b662992de7bf9ab8da99e0544912d59a575a9aa745d3726a7b21a03a6504c96fdf37daafa17ab)
(pk 9 28 0xcfefbc46c294f9e894565ad26f37edcbd8267b8d04e89b64fb12ae2824c99dea458a94e597f9ffaa6ffac926466737b53d52fad2823f03fa716819fed3092ba23d102bc673df34d05965717a914ff64c44019a67b67ef8cf7b2733ad24588a4da31a06ee3fab3d25367dca43f0529eff7c71789ceddcbb3cbfc6a73a7a0e72b8a2c5784889e65e4c8a59e2f49028b13a3db3dcdebd21d2d2ff2504cf59265fedf2baef1187e828b1a0fd7785b1a065fb3dbe3ab70cf45f40a8d9329e9c7cd091d372b8924b73702be99e3f089d415de738a5fa4e31c06428b697d297a1c80d8334c36c283567dda222bf0739f64c9ac68dc0a01f1a183b4efa2f29ecb8cddcf089e68d1cea9dce69732e09ffea7fac939be37526aa2564aebbd05280646291988da46ed716580d608748c5e2d6f0b4a737290a253e88d3437329ec9be44460afd8b6a60cb5e65365a0816a4f7dfb39c54a9d294ce76397feea25229fd688169782b4506d73c34cbb9e82ea2d15533c89856f1282edf21a0916b7ff03575168b543f328b40caf88549eaa08864456036e924934b5c4ffbfab))
(br 166
(br 127
(pk 8 24 0x10c8ff364886f664db9ceeecb468944d615aee86c5e57ffc388b6ee5aa1883377624f8f7928f8a551538bf99cc6719e95fb315ab4e69417374d75117b777f3ca73909522f1f8162903e21987bffe6f10efb321b068d7512a94b9b7c36855bb0643469ecd8be809d44ab964b924688559b3c7c37fdffecb2a9853e37a4a4c5652afd6d713972556be885a7a8d01bbc67cfba889797424ea3be433381da6bf3fc7bae27fbb110aa616da9a79ebf78828777a830ac7f7886bee7f2e493fba3725bacb52f9bc69b279996863781821bed306fbe0b7d0737c5cbcba15a2e8f9)
(br 121
(pk 7 20 0x374f33554c2332686e669417f9751bc5267d44fb6bed37fac88b8347e9d6b85e721795c4ce08f2d38d3de429a65a41347cab8ee21ba9d777d2e87eae2b347d6469b251a021453511a7e5661fe8f3109ff23)
(br 115
(pk 8 26 0x2c865c7b051d28d7b290d8babf73ac9755a9f1c4cee1926fe67fd3783a288c34c69d9170f65f7391bb88dfcf0557e68548f91f71e7a2aff4e463b3d28050ada675454f88d3f91f2a334dec6bbe1525c293f0914e7bf8aad35a5928fb9e8ad5f1192e8a2f1a694e895f4cfe673df37075f42ac2a3ee68d158bd5fe3d11853a23ebf9a6f6ae2fa754121583e9235327711a7a2b28b3610a8d33b86699d5ecde230a9280b64b58cf9f370bc925534c6abdcd7f7649631f30a8dd133c3dd903b45f635cd4f7748d8a46a13cb9f4cb98374d3a0c074d1a7cce65e4d8a2339e8ae737b971d0b)
(br 109
(pk 8 23 0x16fcccf2696e28ab71cd385f7f0bc7ee5c168d3b14d9d20f1f61a50d0aefe7db4f64b2a75529eb89648ca4b2b75381d9e3f231c149a3629906051ad6f832feb233a961b4ab496b294fc687fa4a6e6a1a45df7cbce6531d4f9bd3765c4f9d7317b75868d6432b8f2efb586d83373062f425691d02ba6e715c799ef614688e4dec4a4685c76cb9ccaca1a0ecd80ac88c2fd214f30b26ca1b26469bd15323da6c2e4326583468fce9a7d139c1)
(pk 9 31 0x2ee078d1940faeb4c1bdc4f69d4f7998e6f71f1ef9701f45a73245e9b4d5972e83fe7fadcdc8fb24b58cd4ecb2a2234d17a0d689fae29aa5a0b757f03e6994e511650d5a235fd5f0fefc8d065d7e8d30f37b6a9646cbfff7411efb22d71afee6f5b932d5dc48d1fb67a5fd399fd447be5ce7d2378d20e9bd8bdd25718d030d3cc3f5ce46afeee5c6f9e836633dc6bf7b552348f978d3a7151d06ef1427a461688dda68a07c9767dd690dc07c8f82b7caaf55714d4505b8b4c72ff5a47be6fa58474dbe38b0adc592dd2aad2e31c8ddece8d307e769e81a6715a40b0a351be97cf7b44d35a5ba391ef8cb449571a7047d7f9b7b1adc6dc47b2ab06d3e91eda22d71afe466fa354541cf1bd9e7bc5bc632e828c720f971d8e79ef5a469e7acbb8c65c33ae2c216aa22b8b2b3ec72134f5063422cf802f68a66750db4c463aaeb86b37fa98f6ae2163097f217ed6757da18696788d653517f71ca0bfd9246d8e46aa5f59ab8b976e2a76f8b6dc3757d7f75159a9eb7d377e2d7459b05a3405a354d9b89d3718dca8e78a5c996b45233c5a3f6b11a8111ad359d917f365991995f6b0159144ff8205a135c41785ef969678fc1aede9c41a3585e929d4f9a5)))))
(br 182
(pk 0 0 0x0)
(br 178
(pk 9 28 0xb5bd1ef06f69614a84a17fec2ac74d8165ecb7a8d77a154996901ff7b7c86cb0feff980b9aad7fb8e9375fa348621e591ac23baef5aef50333e3e05ad43fe5c375aa4dd45ba0b1cadd661fb78cbe604b502d851c8ef21ba56b895bc618f9fe5e1565f310ac97305a35ebbe2bc5e73f546cd430da42a8fad475ba7100d5555c408162e1f9123eb5c5715737a3e6fe4e63a634836f203646e9f7302c86889ced24fb98745edd5efbc7705c7c3a556f0bc21fbdcce1d7133b506a178e9e43581b29f170b53a22cb78a12358ee49734d9bd69212160d44a0a0b9bff80be76e0e9fdc05778c33556a7e6d1acf00a7f7d35152f9252b2dbafb5855cb895fdd36de3b807cb988ad23f69802bfbabed585f6b72e06b3293a77ca6bf0b9354300ed7658d67f7257de8c720ca6ccbb16eadf3c44e9424862148b78456ef7d8e0da3f1a0ba499e06bcc46c7e4c2f37c5b9c8d6851eb6f66c21fec39e07d857dac547c5f527ccffbf15105f3e97ce7966f3c59efb59115e67ffc69cdef7d67b7cde8d398ba48f79de3e1647c166f7df23e81b3d4f4a68c718697de563b7492e5d6e22e63fab)
(pk 8 27 0x5a47b5a45afdbd40ac29bcdc95cb96922b5356adfdc0b6999201551ccc37a429b9d267df9bd9c67b931ece8d5c9f21ef9913c859a71f06e934db0acb29f33782d667f26d69b719eaac19663f4ebee3bd4e220b67985b88b8add56d50ccdc8995e6faad57c75665a5e5fb34dd4699c91f0139b780f691d56bef5123fd3ba65984b5b246f64adc2ccf5bfd1d599ffd2f27fd3bdefeebeef59a8396fd5bf62d7fdd2aad4d85565d1f79031bcbd3a75a474f5031f8e75647da63582dfb4a9d2b4bda6a34d57e56e038d))))))))
(br 174
(br 136
(br 140
(pk 9 28 0x14e955a487cc661b1bbcce98ecff023a7f9946e9af782cfb1d4a051ac9add6709fa49906e6b010a21ea9cc35daeee3b327681dba721c9183d22031f64581d6622d66bb412c357dc0ffcc7a41b973d957ba5e91028d71a4d5d99e53117882c57ab4a2b82d742a0a82c22f9d5867be5b91ff1bf660e3ec07f7d5e1b9d199bbdd06e426adbffff43eeadce9f2442433ff1b85d6e27e6c34ffbee25dd3fc14528b0d8ec77861be6b3fc08add35674de80c449b1566415c952ced2b8edba5293ad386c9f27facc03f5993c9b9ed868515f762dcb80c44992bc6b9f006a5e8b94e6f31aca76f2909c54c20314c8addbb642bdbbf4363ac9599fb679b883209bb1acf1a71becac5ae9bc509298b5d22b1d21a47164815ec3b7067b158e34e70f7cc6ea41c5f68b30637930cd294b167baad739a1b0a8edf46b499d31ec9c59eea64490dcaf76151da34b3f4953e23391ed4ece378d64ddd5d8df638af67d9733ee2beeb24e6a6b2e21f482dec526e968a8836fdb8ec156fd691e5)
(br 196
(pk 9 31 0x10544ce692419dbb0a6e1736b1c4ce6ad695d260bef94e866fd9f372e4d71fa4022e21571d66a7aa5f1c92e9306f34cd4eaf2dce9663bd163eef929d3563bcd370fb65ae435a43a633017bd6e3946b9b544ac3c939b394fc3186176fb0a6e55d682ed3bb37c5ab5b2199ace1869d91d021b3b526571b805288d296d22b40fd1ac5796bd2447172e01ab3b7662eeaede08ae015db7cde7bb20b648e2abf21d10c55ef0bbe809be6f80d1afb5c4807a88c28dfa32dd96b56b32d49b0a0eefdb857168ab8643e7c212cd0889b7a695fb41338d71c9982b4e34c832094122c25f33a9f8e2bbdafae19862e9db15105cd424727b4c370ca4aef5338d6b494d241aa97d2a1f1588936dc69f31a62ab3b22ba18bb6593306b5cc31c954ed2eecd6a82673704f5c7599ce6925c322d6b646fbb6b3b3f42326670d8cc971b8e838651543eb73da9dc3ade5)
(br 204
(pk 9 31 0x430d5969617d2d1f76ec351ce30d9706bb090d0a9b027d930d7c91f61cecf24c5bca226f85c16a8513252af790a02e51de67248b5c6b5218f47fa180bdf0a90d27cb1a7ec025855493397c97b2544605e4f907788d268d4fdde2d11539f6ab71b557dfa47480fbd567d87f1daef5f705a5c015de5b928c31a59f34ff1782beebbacc0e22a70592e7bb27bc59f22b9bf3e2ad9425eaff159d7b37d3e0d4f7f51598df67333ce49ef7d83bbf0495415f703564acdab3672b977bd2e7fa0c554125dd2a6798d104de4c42b094f561db5b90cdd44463ffa6f867b34cba575b94b34c2a32ee94d7d055b13a51a7b67adca6abad02a3d7d5d0e9ff815ffb32f4f26ec4bdb0b4096a46126ac6eed9a67db8ccf0af7c6f6a2496b09d2f791ab8d853d9fed34242eb546bd4c2837789aff159f037b533b49bee96149a505ca02b4ca83a6aed5329ca464ae1b8ca6769069f7d569926726168510b88acd4b3ed36e3269a6c207b3cc3a1f672c18090fa4d53559c8a6d7256ba405eab23d03d67a75b8b91ea907b1a60d1a55198e572b555a0ca5977fb4f934bd5656ab767f310685234d32158402ab93e1)
(pk 9 31 0xce68cc98556957b0f446b77f976fb3a89d794cb9bd47daccb64b91d2cbf6bbc9fa42de1177f4e48c99a69cd445dee15ca97347a4d3b27e0b9ab49a27177bf6b567a36687f34d33e495ab1561d5bb67af7bef243720d56b546ab6e4b909fa4b88377dc13a4152582578e24c86e3ace12f6cbb765769b84bb1e86f6167f31693ae641c29ee6a3d4408b54c9112a1ea65776633de2439a7b3a89d3dacbee38b8916f5119722bb09f66e392a8549b64953e237fa6a3044b924d46a34dec434cb843f85be4b3cae632585cf3c0936ccd72ace5672196f05e42d7dc1c9be708af49486ced12a151a577fadd3ed3649726e1ecdd855aacaddc28d20ecc1d673087f223d859139cb30b7aa553e03565de57599740ae1ab7b30437d5c17d447a12a2dfe1bd98c3564c9ae34eb40113bda0f93581d19b3c17346b1da64c937f51234ef7bcea36e1fcd33d835a66e4c9ad2cf85c373d52c9343a0ec9c0e06c8dd56b7387aa3a6cf94cab5ce9cb9208055c419dfd443fa248b731ae1b919575a55f0cb35d87f551333ea793))))
(br 145
(br 140
(pk 9 29 0x176a4948b1d7d2e81c0a2f39d98cd35fe3d56ec2911982ace19817d25b2134b4f6b3dda71826ce1a29359c68a06a7b6e8a27aaccb2fff920e59202b7e6c348cb733993eafd93846dd1ac768b7dce7367a992f6358fb022d1390aa700eeb8d57d27a94be027bb2954d88d153227e7b115599c363b7d61a721e976a4854fafb9764e01dd4dad093ff3b4e46ee613919cd92b77d2f37ec83fa149959a6e7964070141aac71bf6c2974afbadf2c81528a7abe8cd35fb7fa288d680724c9cf33cb7026e64cd9ea2f54b41d926fd7f9bf5a4f99b325dc999e153b9eacfc933cdc7b5d1bebbc95f79b0dc76dd9ed5af15f8a27d3ea9dd13408bc776e9d966545762f3b5fe9b568ed160bd9ea6af9935640eb7248d664ff8149a4e1b1d9291e0deab3be2b2195e59ebed3a4d63b5db3cbd9a19810f76476ed2482cb32d2ccfab42b119bf268492445648b3b577fe2cf32f0e7663bdf2ce7c8b5682c56768b534a6bb17b286c2f7aafc547ff356b975a4bac92b4e9fd22b7c5a947fb3b3c5e0b7374d58737b52c9730ec889bf2a651d928bdf526abdd8d)
(br 196
(pk 9 28 0x2f5c3db1db52376656bab8ce66198049146b977bc35db8b5c2bd8366492aeecbbe196649463a7ec28ac754e373845a2f1ba29dbd40e59da99c5413cfdc68d3ec97734534c5e493d8ecaef5769be8c716a09a63370c563a379a1832230a66e952f9a7c68d16af4d7af58216ac2978b5692eb7cd3ec973da2aed282a0253f5ae42814867b10a3de0cdc52390dd8694aa04f515f8467c71bc057a4fd5e4c967eae3b973edc2a7fa2b82d4a4d9f8dd0fa4c760444b3bf009d179f787445b35bc453f059dae31077a6b73def8bcdf1523559b0660c057fef18277cdf5896e9900a192e2b15c14b5e7eb35abed4f4c2b8c43c1a9dfb3d8b569e6709078b05697cbb730567e0afd4588d60c92bf41892ca27688afda2570d9eddb3b0aecc7416055ad2c6fbb6533f0ada6bf68fa834c56c5f6c5ee5cc59170c66fd95c33bf598efbeb752deb04e64376d4e5fac49759916a58ac2d9aa5f1982da27b671cbf18b48d48244777bdea6f8b6dc972edecedd981b2b4d0ac5474a41619a966988a34b8e05425db30d18ee1a1f29495a951458d35700e88059d2d9)
(br 176
(pk 8 21 0x19270dd99314bb7096f16699fa24d2e270979c2c19d85fa0f870d05f834fb25c3124d7499d7699132579bce9f116cdb9f0ad74abf6392915a6c992141df9fd25649ae5da6dc2e399c28a2c5ef086b3b9d1ede22f44c9935c64e3a44f72d9ead71c813a59e3db3f99945a7368979cf841afce6ce17378ba45ace3a2e8ed72525c9d32648bbb0ee4f665c9832f5547b1fc2890f98e4bbe138572994fcf14584197ad499523a71b3ad72e57694e66bd9)
(pk 8 25 0x269c62344b557ebb41949c6236733fc467b3859d23bdde4d33d9cd733d3fad14fa97a37f4cd8df04df5c8ace99b67ad5056eab3de935acfc7dae4de7abdb3d366f6633a345de5dc6a15d37a338871724dfb212aacfb49fbd16499ae2cfbde2f53d8d75ba4c9ce30cf2472e1455b9dc1fd8525d6e3a2d8aad9a8d3edc21511573348346b86f43b7797ab37659bf55a7e272ed16931e89b16deb06e35ba35929faace33bc1024fcf646a7d889957799246698bdea39709347aeae49543d64d153725e2335df6ccf7b34c5e67f48a4f7565cddee1bd2f577d917a8dc90355b9ed4f47a645cf33eaccf9fad27af4accd44bd4980c138cb45ae06acfc9614defd8b56535aa6b87759169dafbf3))))
(br 157
(pk 9 25 0x21cd24b0ae732ef8ffdf335c9d20e458c27621856fd261e905cdd23fb4467fd5bbfd7f560b41aad56e03294992e414368b3ce985f226b46d42d435fa6c61c286b16c69323b9853eedc3b9325525d63a6ce417da8e4c23093e788d473d3ef2359e611f6f7a1851184eeb78a0a9a601f95b9cefd146b1bf656ee7fb1d0749466adcc36157e26f6c0ee6b7b25447117f5109bc7eeea2f269c6394c4ddf74b55f6a73948eae8d34d78adc75d2c2bf6f2d53f6ea2b76a83f763a8f3539c8b415d8bd14a4bb664301a356e53251df5f974dfe62f59a9ce391c4926616a5c2d7345d12fdce4ced9669ad10b8bde86acdaadd7ea73aed265d73248e488b260efd662ddf79571a65fa181d4be38adc5afa4bb4414432d4e2e5c722ba4886a62becb8bbd25aef9bf857885fe56ebfabdd2e5cb9e39e03615d201f925d36fd96a5a79679ae6f8bc9c2d1ac4e4c9bc770f406392988d95b97ab76792fcc018e57bef15e3d60cde2d3ed26b773027bdcb8eb7d7ec194d14042db708a49bfe4f1e62bd3203dda7)
(br 163
(pk 9 26 0x1cf54773ca2983bde339a19ef9b12e06221ac775ebcb9bd859b38cc8d6abd57983ea25ad586b825e9ec1d377922e894ed2e659134a36f6fdb3d2d26b8f643019dc17ea20708c4ec214ed3263da4c615d9543fa0df93480c618d578f31a03ab2fc1fe29ace64330e0c133c61fd7a03171b2e4d27515ec17355f48bf1fc8d4032d4866e6146de99d86bd4973081ef43d13a35c66b569161f704ce27ea27968d90877a075d10c377d959c61fc092f4fb49acb9762f6910f98d1bde93a5c671bc9e4dc8376b1dafa88766c429c43b90d45ab49e6c86b8d3edec7dacb906f1297974afeafde048a12ac8777af74be223da18459b3a9a4176aa5c37b32cdf97e43e63d9ae12fc6772cdaa037ec2efcbdd9fb4bf533eb0d5e929c3bb3971aecacc9a4fb2bdd241a6f061a7cc6b5eda97f2679ab1c63bb7d767641a6ca6b561a2d05e18eccf6f438fdfe4991399c3b1fcb37734e9e629c981a7)
(br 178
(br 192
(br 217
(pk 9 29 0x3c95c06675ab0afd9843934d6a2344ad24599ce9bea44ddf655dbfc6eef8e4d315b0ae6ff0120517ad22f77c7f331acdd27d6a9b75127d77f53446796e8eba8bf635aec5ef5e23bb8cdd699bfcd6e6e932ecfb0dc9eb8c8b4697a63f88d6e0246b64a503d3ed2aea2bb9ae61aeff44da8fdde9d8091dc9bbaaa0bdf6e31dc1df23babc5aefdbef7c1534e63ba4495a8e916b4b28091aca4e95a5e5296a6f9d34d691d928091ae7b5d9165fa4b277e3dd07f025298bf2309bbf61ead71ac05b493480ad3374b4fa867d150bdbead5517a5fff6a49293a449dd30606bd10df65ada4777ec6b173ccd8b59aff5eacf30545f6e1bba4b2fccfa5e02b4cb74a0baa9e6e705fa8dd98d40b273f0e1dd87f4a9a7be57b0d1ddba931d7fdf894df377f8e43d5975ae02526bb30b32e9614615839f85ec2ff063a97de40cdd3b9cefc4e798d13f0190d52a8d5af6e0fe6bab)
(pk 8 26 0xafb77dad5e20e70bcaa93b490c06c29d45cda61dd3f1cceeabd210b6abdc342bfec6afc5af489cc355e358af8d018b487566f8fb5c76a3d35dbc486abd52fac7e964cfc1ce1d7d87f2965a7d8d30a7d8094307f2d4c28b4ce7e27ab2690c2e3ab2bb5730a9f9b89fb080d8571bc6dd7e0bcc33352dc63bbc9dafb4aad3dd1845eb267e1ebca6c3f839dc660d36fb00d34fd73469a630a543d5e87f58e4d27d8b51b5673bf1ac8d17ad50cab02acbcf97638e16ef))
(pk 9 29 0x6b4688a4db3d00a66df5dbec2e225253216dd4bec1b67a8dab0ef9ee94db8c254df3b56659ba88aeee2f5d8b8e667ebf1cb087f49b0667bd4b57d748f52aa5f4d9f77a8d185f6dae665ea0c76cf565c0d583e3e61ace839ab678590c3eecd351718bdfe2e2395d956559ac853bb9ba5bc3071ae302cee431cb7bde0ef9960d7e3921f308c8986ff70d71feef04a33f058e56a01da4af3ed6862d7d9a6614c36d7a444aebf03b819494deb3f0fe66577bd44bcb886b06a5fc95f9246e0babc447d7d88ad4af749acbf4316d58d33d48ad2050bb970bd6f56f7afe344a87ddb8eafd1af7ad2e9448d89dc8677af4caefdaece37ecc96f27332de6d99852ad1afbbddd1bc171b8eb975ef0c2fe7e43a40c16c2ef91b662d52c9252255bc168d1124bc45a947df2ef2bd3cb4d7ef527fefb270ce190c6b13b972696f49a6c5acf1bb5616f7b98779f376cc46bd55))
(br 140
(pk 7 25 0xabdfcf1ddeccaa7ab2fd9f6b2e0b5a4de1af8c06bd271bc8b495f5571a7bd4adccfe676879fa371de32147ba5f7ecfbccc1d3afc73b2a7bea6fdb9e548f25f5629ecd9ee9357e8d2cfa8a6ad840574b8d1a538bc1d83379f6f2bbc93a5cc9930bf6c2cd8c19ec972476e1a7d1ab2bf7923)
(br 176
(pk 6 12 0x16a0bd349a79ec342fdd387761cf77067b793076e5567d933ceddb0d2d4e5567d99c395b9a67b68ee99e5c44d2698bf67a293af2043b93)
(pk 9 27 0x1e5bc437bf99748d33df6892e6faa9efa5f3d57668f903ba8b34fd14867768d0cf3d7e3a19cd85122cdf5d12828dfe6b51873d7e8d61b6429751330a90a8d15a4c86547442cf4b0aa9836151aea2cf2a81494d32f185ddf204736e816640af356559e5333e6fff88cc183f83f8b561dd1cfbcddc357e7b3a5f60459cf72e4366472fdc69c6e5d9fe4fa7bf9d3d0d34caa82ce7aabb9e59f5616798b3c7f774aa01674daacddbb22d77ea25a8bc16f7984b66cd0a2b23b0f4725237c724b3f5af3058c39e9a899cb57dfee7b3a554cff260c863ac34164bad2fdba40a55378fee5cddbf16584160c72695fbf64295486fb5dcf51cd857eb5027d82cdf565f9848cee7bd1abba9e8f575146bed642ae5c5adf60d56d5fb6e678fb8d1efe93ed6add6133ce56e3d96a9e9bb5659ff2a9ac290d71bea3db3a961ac4b64ce3881516bb3d554ed4db333c3acf7b60d6ee5c19fd60df673d10efaa0b04766c343fb971dc2e155699ca47416c1da87760fc8e43452605dae5d765bbefa8805a27b8d12a36fc613d92ec188541adc7be6811bebaf3ccf2fb1c81603d46ac751d13edcbafc8d43558d65acfcbbdf57472b3ddc9))))))))
(br 160
(br 120
(pk 9 28 0x374d3033a2d05251133876b66adc7daf9983bfc906faea577a88a45277a81dfdcaec9b553a31cf6b771e797a4611df91aad3c8e277842734c69c53a81dea332bafcec30d5e5eae970adc3f46b981a97719816be228ee57b25ea170aaefe6d4ea575faadd7cb0ac74b925698ef3437ed3843bebebd119163b4c95f32c981fe4bf6b4ae4065770f512f4bd19eeabe754d4338a64f512f09577b24c36a9ee283ae1aff6d7a1fb86f553bc81c8b118ee5a8b1f21f7ccfe74dd1f9bb7a6522919f7866856f557117c8cc0e152bafcceb71146ab72c2370c99343bbaf55e9799269f51cc83a32ed5c61b3db9beaddea15251dcf70dea639163bd262745ff1289d8685c75969fbc904b2f9543d7ecc31d999577da1983af46c66aa72eebd2f057fc2d17f5ec817b4937cb244499325bc3f5394f7a452303964c9bdff116caf7d422bdb775195)
(br 173
(pk 8 25 0x58a545765ad9620d5ad59ebf1f636d511a2456539f8cb4514f4cd4e225d11a7e89214879f6a6eb3fe5ac682d5f622d50a2e3bd5711d03bd66a0af0a2592235ba29699e6e157da3899c991dffe8d5fba8be9fe7576532ba24468b72115dacb856ef564aad4e2f1ca2a27ae0bbde82b366a21a894f63b549f96b5de22756a9ddeae3935a63bd12415e999922d7d65bde11d50dc8c0ae7382f4e893ed915fec616f45aff63efde8d3f65abb9655c5059e399a8ee1b918ef44aa90565bce364a2533fe3b032e73fe768728637417a9a6bf76d56b916c5df26a82bf1b907b12eead9ebfa24c95711ba89fede6797a9c3f73564932391dffe3b9bd7eb58bbcd316ff8de2a510f740d9cf9)
(br 186
(br 108
(pk 7 22 0x227985494b582f14f639ff6e28d29dcc4bd72275c6c074c872237e5e9f622bf264cc2d236e9be8d7bdeacb411ca97c03fbefb02873cedc118a45b90387af56e258f1a4c9cce4ae65c1520da2f91567e6e92474b5be83f46a553afcb79f96b96f2de2aa3444eba50f716ee252312b2a089272bd08ffce76e7f83bd57f69)
(pk 9 29 0x5733d6e34347f343361a56515cebf7a8d0d823f678e2497a90c6b1693fdc86704b9b9caa4ddd1ae5ba643607e663af7a0b2d26555cf698907e37d7174bdeeba4d6945297a95d94225ac76b9c3635d3f81abd4d232e4de0e17b63a97c86e6ae2b99a35a4d07e9059f3f20d5897c8de0cee59e61974dee1c4912173b5354ff5c49fcecc9068660e5ade48a4635c992a9b82b8a5221fafd7dc3d7bdea55417d5c96b9645c48e7a8889413320b4355f26c51da0e45f21b1b75a4de8addfa67a7edf1155a28d9785e89a72f433678eb7c2f9a96906ef0cd2e9364a3482de8a4fe3f2eebd231c9321bb3c3765c139cfc5b6e5ba691172b4b8f3f92a2cc297b6e5bc69695bc52f73c76e4bf6b58bd5adaa6aaee1e9bdcdc77ed5505722d65e67c99323a8a1d4a1ab74573115ad777ed862d68b64d384d6f5bb7c759ee91e98f65b3f85a6e358a7053f03a9caa22e18d789ff))
(br 94
(pk 0 0 0x0)
(br 163
(pk 7 24 0xcf7fc1469012dc5ea38f34d5c67f8b48681c2dc9086acd3996740bcb4ffa771966ee6a686bd51a57fee1d933aeec5c7692642359ab9afc74992b90d928d2229ffd2e679fe5a4cafd1a35b8d92dc5ea22537b5de571d5bd)
(br 216
(pk 5 12 0x2f4457f697953af5b10fca77ec1ce44613316dc279f8b5db)
(br 179
(pk 7 28 0xff41087aa7b5dbb12d670b55a1ab587a1c20bff9672739783d5773197c3057675c0d42adf0395c7652434b243b1c0beeffed560cd0d589be7dac77957cf6bb149f787ff5dd8b54fb3434a5e5bfef1b5a4ec489ffcb97dcf674ff733436dccf69d3907d4208f5ab4f92dc5ba8dbd)
(br 115
(pk 4 9 0x74fce5357a9866f17fa78a3bddb)
(br 102
(pk 9 25 0x598a44f641e698e3a6fc98d0d2bea9161cb2dcdaa0d5dce5963a686a0b9afba4f3d351d3ecf6b4ab8de93fcb20c9b547a41498e91606cfe498150f8b8ab89162b1d17b54f6c326a30c05c9719cb55d715c5ef2ccf2267f35ac398a1efb5bd72e3a0aabd159ecfb8c35dd968a3a9a44955f8f0d38bac997c225cd74fe32f1a6a20ab8deb579aef2ca092ab8814753ff11dca78a237a9dacf64fec32d76b1253d8158248b3b5ea8bc769904a67d9277a22ae2d53308dab1a1e34e06a7bbd15c79bec66b1dea19af608338233dcde24b927273b2d558e233f1f64a6af31b95ce38334cf0cbabbd9f9f4dcfa7117b04ea7738ec32c911e9cc72e16ab4c2cbece62a36dc2274adcfa9ab7558eb85352ade916cc134c6b6a9de269050c6b1dcaf9fd0fb246e070deddc317a7e46a7b59110e56b538d76f16e30d962e2c94fdcd6b2ebd4ed32e095c4f4cfdaef4fd3f71796b2df3d927b3327f5ba9dbc495bb98b89973fd9394527356add75abe928d67b678cfab659ec5af8e15391c35534f7c770e724df4e53cfd3545199929fbaea5f34eddea5712b8de9a6b57aa6a76b24de6e3796b8d2ad6e373bc679c9c34e4e99)
(pk 6 17 0x22a2dfcb5932fdaf4fb52fd380fdb98630d6389d7a30efc0e2a2d6f7af59e1b5bf322da4274a725bcfddb))))))))))
(br 158
(br 120
(pk 8 25 0x38d6a22a74d8ab5a27a45b0d75c3fdcba596056e215fb4517eecb0235d992a985eafdabe358f45abbd772709ae533021b0aabea583ee1fd772a8dd7a358ef350ccbd8a27e64ffc71cb16cc27e68dc2eaff90a95f675902fe5c7c344e4fab47f1acda899accca7465930ad8b72fb456eb9844b9387466eb8ac0874ee16dde3b72c441d27b729ecd26f515ecb03c906619dc8eb94a4aa5765ac916056ab3ea2250b)
(br 210
(pk 7 20 0x87cafb6ec52c9ecfcd3434c3397a89d47ae41226cdc95f4ed4d8917772e622bf396dc2d5cd711d01252fa6629772b4ba536657344a7eebaa9162a93811ad350cd1abb8511acaa3b9329ab989d7f8ab3)
(br 108
(pk 9 23 0x8977b766a75e29d49711add36fd8e46b5fde81cf63a8899ce1b5a53e6e9c8f62eeedfcb4b2f323a9eeed6e1c96777097ca1a9f5fe28ea3903b2d76b4b0c8a7bce87f43e075baed5cbd4f87a9a87c7576a58887f25c0ee91ae3bff72ec9b97f69ba394ca269cbd453339cfc24d3adc75f536b4a128d2930c09eb8b777c1dfb52c3674846d294df89115134e53dd8a8e6bbe4dd7b46f5dbf4eea3cc6c6097725f3af86a6cbb171b92967446296ba0e2eafdc72bb52d7a68245fbde97bbac2415e97b356e2e53d998171e89fc5d6b7a7d06a1fd6e3de78e62886457d9049daa737574ce394da4be4e2b8ef1c89c9f7316d2c464fae81fed1b13daf5361c939f641207fd98680dcd4e1e89ea0bf6fb62668cbfbefda356e5393a6c064dae4554b03ddd8927f10c56294e007becf7274eb94ee53a9d352cc3424060ab4df99e1116b0d5defd98466b7e5448a5be5de61fa532efb55f997ca5dabc104fca92fb998466fdaef44b0d759f81)
(pk 8 26 0x14e13fa59afddda4c1eb0c06df37ae24cabebbcada5997ef4c39f297f4df7519f8753ebab94bb8b7cea2455ca4b97b4fdf44e9a99976b9ab10572c355c99452eaf69c5c8a7a89eeec6ba3453caab61a27abdbf0e9d9b3fa353eaefb43d13a6a5711fc4f4aa4d4cbe91803bb7ab7145795f8e87f410def403bbf74ea24d9f7ec660e6869ba6d729aa3494ea30445e556bf27f3a4fe065fbc52644f5baa74d89020dccd5a22e6bd2d7bd14048ee598514440c991726f3f9350cbd652f7a44afb33dec3b9384774e6bb9f8076e00903ab0c33ddcdf8153e481380c0a9df4eecb059f7a8a2c1d2b8cdba2343dbb6e9049864a55ea29a8122938069c9922c6be195c78e11a6efeb3))))
(br 166
(br 120
(br 192
(pk 8 24 0xbfa42a937bdeb92c34761d42bed2a8ab96ebbc8b4b08553f90d84b3d792149773659323bc76de9fbed2aee82a3d0eb4c61219a6c2bd5263b19ba8b98d71a71e7acae40fe69ecaa6534cc20f6c8710f45db90a8dc9a8f96718fdff63b1eeef077954bac99abf309f63b59c189a5e59f72145569ac82e4f5ea35bf63b5de9907a2cb4cef33da1aad5e9b24ce770dea2f5de024aab49779deec5055141f9d447fc93ce58bcc972b85e5721facb2fa4d57aa28d761a49658bc4f43f6980b26ebb9ade6c8a6a9d8e89ebed498bcc312a6b0ddda7)
(pk 9 29 0xb774cf4c9bc73c91f8c98b4be3543f3ae48978ae39fc7633f99efa899e778cedd664779a7e48bc237d908b65e732c340e1fda4c908e2bce58077e799b94cc8f5924ceeb8dfdd85fb70bae931e9b542a37b72288c6bbc89a5321fbedb91ab72e95b9d66c20d33148b71b71c934c3bdaa66e13756ede1f792c2a14c9219ae64f5174bae10e2b3f99bb869aa8b3605fda59ba8968990b8eea6d9623fd8ed67060cdd4586b8d84466aae8bd836e94346b91bc3264eab26799fd44868a5d0d7d559b2cd521e0cef1e9a6dfe4dfda1e9abfbf53c98346845cd4fe3f26d849b869cb561fdebaa35c1fa6eccea2326e7e7b6e8ef08d368d6e96ad3779aa17179f42c17b7e1a2d7513c8f41762dd46b48af6f50f62d9a9bfb49b17135c9bd73a8d34555932ea2bbd837a87fba0d448c76e1550b2ea5976acc7586aefdd65f7ed770ef5d362e19d44ea2ef3bd748a8574bae071e9b866659286a77e655a3e99a7f1ae76bcd7dfdc1de75dd7edaaebba53225c864cab5fb64a28fe9b5c88c769f7f9ac38f3f2f86be65c31d90485c7742fff7084be61ac9a675a7))
(br 108
(br 84
(pk 7 29 0x455ca70a482aeb8d796b5571055bd3f24be9d5fe392a29aeb8e991a905f60474cde64831a34eb892eb4bd416940e34edc0fe7e69f32fee41d02f626dd204161fa35c2b55c8f7173c074e091abae7685df4f6ba9fb98166926421c541599de4dbabfd77038dd036e2681c2eb57f962e6053f5715dd073f7c9a5a4fd6b)
(pk 9 30 0x2686ce175d7e7db2c6b1d3fd6b79119bcc28d218b8a7f1e94fba7f8d69903896d2e616b7d5c40e5ac771aedd868e63d9f865e16eaddce0a6c7b1adcd0499163a2c9979a74fc74a7b498477fd9e4dddf250aa7ced70c464ca7f7fe69fbc90a9fc866772bed26938c0bcefc64d3ef72a7f82551e67f693df723a6f53dec1bd97652f04b16677f8ecd4686b6f61a53b7edc3dd3bed338eae53f9551ac357fcf33dcd366c827fbd77dd72353d936dd841da70714fca8d30ae56af2bf61ae69b1d5bf3e46abfbd4b97b1741cb56f1f76e4d1547bd7cb03d0df181cfaf7da489cfccde76955ca8d751679edeac34e68d52f994c27dafd69b7dd0cb4e9a7fef83d3bc5df253e7bd629ef106317e42e41aea0aff154b12815864130d7ecf9b20f2b999ee5b738c49612aa35be2e246a4365b9bd5fb3db3fed0a52d38aa4a4df2ae2e51777cf6cf06e9d9c454b3e792ab7cbca7076981))
(br 196
(pk 0 0 0x0)
(br 100
(pk 0 0 0x0)
(br 222
(pk 5 19 0xbf70a9bdea1fd9e669fb98122ca1a9b74a09541e9688b0ce093f2d6addefb577)
(br 102
(br 64
(pk 5 18 0x21937f7d4a8d97331685de230bd9d73de5e4ad2b1c7770c3d1e99545ea7)
(br 178
(pk 6 27 0x4d3fb9ce7eabbbd8b5ba4c861515b7c75149fe59d37232df8c23ab73b81184b405f17acfe7ee9c4f4037615102e5db88f4cd600cd378f4d9eb71ad575c44fe045a2f05aef55)
(pk 9 27 0x1960f53e45bdbc4de072eaef1eff6768cc4637f24f6550ff3611c6bae26faf6e5b9ed6921b2d6aab0fdc2b1c3d71bae552df3e7f37cfb6e67bd8b5ba6b8992fb364df5c7b4ddde1bd1b92b76794ef6f1fd85ae9f8669563163f937aeb4a7ecf3a8d71ac8b7dae937bd8b5e955ad21fdd7184d8b0a45cdac7bbc3a3ddc8f48ac1d39becf7bcceb49162e25f11348dee56cf42ecb134cfe45cf1d2b8d3cd5fbd5325f9f55aebcdb70264b3d63a6c037e35992cf4dafc5c5c34faef0f56958eb59ecb59f8f7f682f4e3d35ca351799cb4e7d893569f8ce6b171251d308c2a76d696fd70b94ff45467f733eb6a2664fef6ad61b9bc367b57c2e15118f73f1d05a9ca7bb4fe48f68b27c2ae4d7c6676b86177dd515fc92f33daa5396e6f730abae9b2a392b58a8a9e7dc317b2fcd035c6863be86b53cc3485ec716b12d3a7e9be31cab5da4b4e93d8fb9a396ab976e23dab8d5b3c3f9156e3d0e572f17a9831c99fecb4b3db8afc0d45e601458bb8ae9731f792e5db8aa2326ef5b99d0fafd76e1ae9367e649ad4e77)))
(br 184
(pk 7 27 0x6e936fb087a82f53a897bf73f8b49446b7aaef286beacb99e5bd5a64e416234501cee0351fb35748d55dcb2c6097d1d46cc31dc6fd4417f6957e45717290c09d08f971d4408ccd0d1f7149ffe81de4990dea88b67e558ccee751cb26dc95a33793baa2ac6e99251734ff7109a472f7b979a2d6e21b6782d6f7f0e57f46b99f62b3de436b714f510fdcb8d69f8b5eccba7)
(pk 9 26 0x1346f1eceee1bf62dd5a73da0b179851a753cb546c9a943bda446ea23a8d68faea3bf34ab21a7f26b9155048b9b3ae2f4c8ab0f856dba1572ebba755e4ea2f29ff3268bdaac1bc597d869166992bf74e3a8c1bbc53f941cb26bcbf714b718697b0ab705f7274ba4a834e03a4f04916ef3b5d45ea015c772c18745fe4a6c2a34fb6e52eb825f4a75d95ecc294f9f3f3ca642582b746b2d14ceea2157303b4efe04176697f3a3926d7cd0d65f35514455d3ad330cfa767d9f97f9332fd58b9ad417dea24d37228edde87efddbe3749b9aac2e87daa4db73d96f9eb9264bf9a7141b9d0d9d9343af74e1b9d5561d69a9f2cb9c8a179a4ae619e9bc72453b41f38240afb9435eb3f8fdd383b96e3355bd3fcd468360d45546b2d735b8364653da4775ac822fe8af60fed33a9a1a45bf726c241bbab0c25833f17ee96acbfa3ee25f512d71178ed1d294242e5bbda35c2ebb9ae4bf9795726cb458ec390705ced3d855ce749948ec9bcf2ff15ea67d581c833f0deb8fd021dad62d33))))))))
(br 176
(br 120
(pk 8 30 0x59a69d1dccbe6ade8bafc6e151d19d86752bdcacc8332c52ccbc522f2cd7fc3ccb317fda0bd9186a5c99145fba17f5c686e1a1d070174998697dcde98645baeb3fe07bad8b723c8bdeacb752665fd89f7fb9b2de86bfbb06fdab6f40494651dd969997d15e425f0b8bdcc1ea2b994bc904a4ef4b9b23b82a3769b2e540b82e7d9d2285c7e2fb922c2f229d5fadc141978a9f329160481cb5ff0bc759fd89733675e4d96ddc92dcacab26cdcce8a5d1d499365a4516a914b52f65cb7408ca2d649173c8ac965a6e1e5)
(br 108
(br 198
(pk 8 30 0xe110d5dca0d4f6a2b3c0a2b29a6a1fd6e1b3847ef2708b8dd5d573cb3cdf02e5c92437487e5e7291699c2bb6ed713a9ba024d5ba441c5dd35077de4f6ab8b712d6a4699c3360721b0c074172fd3941721f0541c2eb7df0ff84853ea1917fe6e9bf16d4339d305e59ed31ad6e5acf6f1454a7934c3fb482dff03814ce3d81c4310c54569af1ff5a6f46f8390d1461aa86ad45d21ad37f01fc9e6960883a90b52f5c833f)
(br 186
(pk 7 25 0x698862c79ff7d9eba67912c42a4d03722f5fc063eed233ee5362f5a5562ba5b883fcb26a3610f2f94893a225febeecb38f9fbccb2bdf5d725299957a9fd3f1ad7ecf1b03488ad26f827365839cd06b885d72e4374b715a5f6f5dca4d423cffd6b)
(pk 9 26 0x2d34c55342e67291132d5176c1b491d3856b0946f749f708bd6e178a25fa435a8944185c5fff7207bef3a95dfb3dacb2d62cc2fffc27f8d8ea34b742aa6ee62afe17954412d358ecd29b1d456ea7c37042d7ffca08f3b7df05d9fe49aae4b1f986b42914459e032a815f50c0f6efa45dbfc7bca3a1638bef92acc4a36fae505f849b3b04bbbf8768bba25dc48ab585ad3f1477cae9beb70a90597775f81e8ab0c553d82ab9f12502ad56e03118af3d7209cf7e7e2d5d78275ee4c37f9296b74ab8b943f6e22d5ba7f6917e37f2dba2b1ec48b45ebb055864a4d5ac186b9f1156f9bef6b57d32fa56510937ffe2f8a3d9bffee1228aa96ca15e2536e62d6513aeca4aa42ec4f91bbbe52eec5615f487f14895e7de533ca1b7d3f04df44906b76794c28979c2062570c56981eef8bde26529255d96b9f9766980250ffdb121dff7171112ba53db2fd6b9a8126a5ad9617759a6bfb15ab8ae45ffeebad2ddbd07)))
(br 102
(br 140
(pk 8 28 0x7e2b03abe61d712985d7e8a143445ef75dc64a8abee3de0ef56edc43f5f894443f29a4d7eebf88bf99ca3a79e3f6728b2d2062a828f6037941e8e58bae206ae306a7e9fd8303accae2e6835b9cd25f257d30f54d57f760c7e571216b45de39ce6d16f4036b8a2c7b5b8b472d71497ce5142fd717b5c654ae20672924673a472468683d3545dd74999d2a2fe67d1f95133e7f02bed01a2a6c1f9c810bc618e98ba97c5eefba4fb4d43f80accb4ab1694d160727d81d65c3fb390a535faaa0c0b96f5c3a6f59c06c1932fb5ef3ec3f5f8060485459b05d9fcc1d1690b7ac195f39178148b30d09fa1d3f692df93e1)
(br 52
(pk 5 14 0x1d4b2aab179d50fb8606b8e61aee3934d7693)
(br 186
(pk 7 17 0x7e5e8573e7bdf4d9a6158a26f7f9dc815c59beb85b920232aceb885eb3c7baae3a6c2d34f9bae020d2b885a3b85b5c55406cfcb137e264d980c9996669bee6991f78264951056cf664b9bd6e02ae21565a6a2a4ce832cee0a1fa6c760907aed54573012f)
(br 228
(pk 7 23 0xcb17e49c93fcbe8ab31d9ae571cc334d7366eb9ed3f018d6436587e709edb88e46b659f643677ecf19b1664df5d3f2183d21b71b95de926c512cf56e19c5e4be7e4845d733a145da0925dc21457ddfb4dae245037a5c9142e03d70fe2fbfefa46761b3db8917245c904a7c06f40ab37ec7a2cf5a6ae33f8cf1eb545ebee1fcaa698e4ee89)
(br 210
(pk 8 25 0xfd8ae2d0d25054ae686a0cae23f0550481a8d71ad15b7222cf7d430185472fb8e65ddd9c61f5c3c567bc77b427b3e2a9a1bc21e87e9f0190d3f56f1cbb97755498de6ce141255a6a4c755afb6e493cbe7eeb8cc716900e2aa87273b8fc2e7aae2aa3d75c49bb07b26619a60d0f64f45138e93658eb2fbaead2095dab8cfe731cd6e3dcf75d142e2f571c92d49320955b7f856e5d8f4851ac863b9ec235e73539e78aa3bbeaecd0d1d45c93063387b9ee5c2e05168ce9bf7afd6a3daeeb88f62b16a0c15e133eac41baf26159db933d36e605d9fcc54857d251d1f85acf3af776487aae2441ebae07664fe06f47289)
(br 231
(pk 8 21 0xe605722ed9dfb3273c6712acf3ee4e62d3dcd8097601aad9f840bc526d9fcc7668bc06a039d05e2929ca5e038aa7ebbadbd19f7a02e533f24b4dfb0a128b3ef47730dca0525179d1cef45acfbb3dca17da41780d6cffde171e9b972ab956917de88b7a033536ae20b55c6f4c31c854e817abcb4d237cb4033f4db94bdb92ccdcdf3aaf2b5fdd3e17a7e679a023ab30122d37a398a0d00d3ed3448ad455a45c0d48a0d648beec9bdfb43f805bd9f9a6891de7f8256ace4c2bcae2f61739527d2e1616f512024d788125ef2e78c517ad3d7)
(br 151
(pk 6 14 0x4fe4d9c24d025072cbb7b10596aa7b32e6f8e0bc24e428a7f0121eae4f18203277a49975863d8e7242cd77c4f602789c90725c314cb4ff122f)
(pk 9 25 0x172459fc5ebb49b25c70e5c7a06b715dba40ab4887262f16ad45c6e4720fbe39a62f1e985e678ace4c06a5bc2678558bce6c06a2d15693c28515a72efaec5e9326e35e12c4435693ed2246acf2180f2c451e8155ae907b961f8b88af544856cf4472407b72224f408e6223b8087e3d7091a80c7486b93435b8a6a699737dc5c4735c6f410cce2e49252eda657b7c6e4fc98bb347ee69f1711aefb5b8bf6434dbfb8e53501af0aa8e5e2fd154b43ba297de8097a02e6b33c4b2e945fb8a59c9915862fbde8b8fda698b4de808191725512ceb88b1cfa86e670b984e71e995cc32c77d70d3fb0d455390c3f1932c7849c2af9742eb33a2fcb678b486e66758e9b70acdbe1537d74766ad24f8103dcf5a486fa9b154bdc31449212b317568dc5e2ee5e3a9f9a9327e172b34c072f9960f6eeb8de89a15535c2b1d7717df0ac2e824173705eecdf389cd16cef569013e80acd773f2f6b880934c1bef0438acf5a415df0170de82e7455bb22e48b2efb7a3d3864c68680afbabcfeeb32a968cf55c52bc5a0d1777dfed012362d31de7f44c1))))))))
(pk 9 31 0x3bbebf9bb7fc2429ed26c1a7e1755956df452f2182a06b52ffe45d8fd73b94bbab029377efdf5c65f5fdcb76360892436bf60dcb17b60edfc1cf275eed2914bbeb9b8affecc3ae2043740fe2dfc3f97bf6014bcca5375eec399fafc095f45c34dd6f72aeeae24dab2be6ee3c11ca054b70ab88dca1afdafb81f98bb09b1a4223f0343a7141037f558dc3b1bb0cbb148bc722ddc61fed4bb905de7143f748eeae21b4111b30e7241277f41023bbc4e925db0baee4ae3b32b3890ec7472dd698764126d2daa724ca7f2f7f65ee5f22c1cfdbf9fb9530c0befeabfae3d7c4a9a1b3413d8b048b5ba50bcba7d3b3733dca17f0ade4c023b0e7857f0fcf695cb0f3f4e56b0d0d02f217eb99e7b253559fe56e23ccaf8afbf716e57f0d80c8b411decc06cbbe555b88515a445fb5c9f40bae931b8383de786c5acb228fd040655e403f5c370c497f456997f33916542dad5a4826e4a1dc378a7be507277e4891f77f5e994d0d0fe532557c0e69812e5264a03790b8dd9a4cae3a0cfe41009dd162492b5489df5cbc8fc0f42e68681286afbbf63957cd32e41a5ef0dc7e901d6b0e5c2df65f7284b5b16697fb33a7bd9e3ab90b79439d5c99f))))
(br 192
(br 108
(pk 8 21 0x57914ebdfdca34bde5748fb358090b577b882aca78b96dc8907b7e8ae97d4fb78ddbd3451deb5136e50d4b75c8845293eff14f5c5f691694da34c5f24d83fff9c89479438a39030093097fdb0b986496e9fe2d4a0fdc3d2d4bcb7bb2937f9896d217f930d399f914069a942a1b29cfcfb16895251a2fde2577cf9caf7ac4f7a91786be6252ec5436896e9551a4fc0d969f17d2dca0d436155fa39c853edef0fc75762f457301a186fdf4d80d42af780d04f09139dfb451d30190c6b4ffc9e45c20fca36d2d3)
(br 102
(pk 9 30 0x55b7c8aab7ecef2ad96cb855bf7637eecee2efe9b963a7eb2e3f8bd33bd720bb0f6a25fb8ef230dd56d0d2b6125fbc4963a7f869167c5dcfe8961a9f8eeca25c47d58e9abfbb7cfb2689119de2cbdd8fe30ce93fc34bb3bb2d0917135d2a2f1dac3576fd86b8febbd165fb88677ee25e9f6031ae1f95ee94d53f1ddb8a5724bb0fdc3b19fd767797786b17fd86f362e2379ae47dd124fe9faafc49f8ee1faef5591f71ae9ae488a3fbb45e049925edd9bc88e958e955a46b16de8880976d946b8865cfe7f1683fd59f62f115a4e4014e2c31d355ab893fca9147e3b92a2e848bc3273cfe1ab72ded2d315eb48b5b49f6dca649128aaac69ef96e0495c1aba5c66f8ee27f6e2bbd5622824ae0d5bc37da4af1f8fa45ab8aac3f30a094322dc89ff7d568d5b8b857856123b8773a174eaac862e8a0def6d2bf0315e4ff6919733ab5ca2549254b474379d01ef8de457e46194ed9fde2153eef85cd332e121df7a1e8b5694a83d2f9fcd)
(br 118
(pk 7 20 0x2d2e93ed28884ff6933168edd26e2feff5c72a27ffa0d27f4f8bf7c1ddd2068ee57867f74fdebf6258a4fe69d6b2c116673faf572232090fea739841fb8093734d3e2f25371458b9efc5a035e8dc5654e56ef0c6099f225ada4e882512bdf2bb)
(pk 9 30 0xe9289a46981b8c69cfc091dbf4dd4fe1fd3f019de054e9ac69b753f4ff779132612dff86371891de771a635c3f70d74fffdcfef7a0d7c9018ef5eafedf3b577ae5263b1d035c3179b5f511195fed8bb4aab045944b3f5bafcbfa7fe257986170c3bb4fc2a2d56a1295330ef23173767601bb4f1abaf89a3bafaf5b11dc3a2d892be2d370dc1a64986331de034737f1dcbc1df39d343f558bc7573d44ae2bf8e86646b9d2a1b179da371dc3d035d455a9bdb2e4941aee4bdb4acb88604fbcb49dc7bef70d64a3423e52f5cbbab72fdbcb9ab3b10fdba065cad2462aba549466d3256ef6e21d225a7c469cfc33932ffc36595e1726a557f452949b2cad9fec35066f15a52676a2a50b81212b4d3f70aacbce50695c4fb55b381d17a4d5e619cfd007ef361ac565a4c7a7d5fc5e76254fc5eb4bea4d963b11de85d9b723ecd268bc7446724fbb2faffe44d4a3b37115a7cf4c1260952ca55667658dc66bf769f510332e916c23ac3526225524ae5561ea12e1a57d2bdf6bc95d5aa58665cd6bef510b8ee244d34c41f2bed6e73fb855c42bcdfe917aec35561717f4b3f2ff264506b2de4b9cbc457b5f9f))))
(br 222
(pk 7 25 0x166f5a62577b32cbeea2b259fb49b7f1ccabf6a1abd57a03badccdbe2b4dac726e68eacffad253d5a47732b94c36e95ec2b2d1af552c2ca6f52acc9beb880b75124ca8deaefdbd57a162166f5975dd45c6fdd713fee54b224a9be7e19ffe03bd44aa8df140346acc45cbbdebd61a3bb06e6ab4afd99ae5367fe5aed9905b8e8a9fcaad0d)
(br 196
(pk 7 20 0x5bb0b7c2c67b0cd5920fcd60fe97c9fcb4fb1ba7e432c7168fb46912197fb4b78d34d7de012b49a6064dbee660e488f787ed359a86a161ef6985d8eebb8419ca81bd45ee7acc359144c5128e42e571e9b32ae2f787ee51dc89f295b4914736f645bb4c86d376c434f6b710fec96f5cebd1b80c89b4aadc2e1ab55f3437ed)
(br 167
(pk 6 23 0xb888696e7700e6a211df3bbfb97f3587e7dbc859fde4d76fb45780c3f468e5fdd8321b32e95dcd50d586816ff711bed2bc43477598eff82d999fc7dc5751c91e9b86b1d6959)
(br 157
(pk 0 0 0x0)
(br 204
(pk 9 30 0x297fdc7326aab4df7fd1aeb8b972e6530bae5790ffc7a5cd69ff3e4d48ccb686bd4c31ff9e4aea27d9847a6a7a6521b9774bf6721cab8176e5934c1ccdffb48b1f9a6a21afeea5bb6beebd33435777726a426e446f54999f691d372d53549adc779512b3565a34cb437625730b3d69030c34d2aa13fe3081bf665b9ac75da4ee4e6860ba356adf0ffa5d46ac65884ba40eaffc464300e54cf9a8b421af550d4ab3b8588d5b8e4fbfdffd3532e54cf2d219fea1acd96e47ef1fda85ae70d8ee429f6c1b67a935da3596395bafca1af0d28d27fcfee921a6f99663abf33e6949545a50d4d4a1a8f49a90d30d5f2ceed7f7510eeb79f5d2559ecb3a56e535f8e88d1a9a997fdd9e0601a86afefd88bbff2d33c5bcda1a02d3f6787a95b75caecc35680bcf1dd7ee921a7fcd3e52af923973b1cf7a9cbb3c46b73716ff97206655f97286bfc519ef55683f6772b2c752695ae2698556adf5595e371699f357490c9adc99ed0d6143242fd53e50d0f55a373435d2b93b9fffb4fd148872beef55c8ee162955c8ee27a43ffed8163d11860ee47221a2262c3f4a858b91e9dd3f1dff2bc95b711aeca725d44761cbfb87a3a9bb2bfb866b)
(pk 7 24 0x8ae53509f033b972ae933d4e426d6e66e5d3eab27e072a6b95799135fee2d7967858fb55d0d424bb10b3ed3f46ba46e458693444b3d1ad77a7f2517a88d763bb714feff669fd26155bbe8dc7f859ac86b95da68eee967a7fccbf01c5257a8e492b63b861d5bd92ca54f4d69)))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2.result
