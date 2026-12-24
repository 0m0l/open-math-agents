import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2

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

private def cellTable : Nat := 0x40016e0015d000a03e2f81f27be0015700042800321ec7acf6bd47b9e98007140037cf3bcd0003f3caf2400268f1bc5000ba8001f1e077cf0bbd000b58006f400318edbb4771d93baec1e875e0015b0005f800334000be00041001063a2e81d273e001f1000f339ae61ce72ce9b94751c93aae44001a2001ac719c5800339c470ce3b850006580027c001b0dfb7c701bd800314003ca001c66e9b9800449b86de000926d9b5376da1bc6cce0b64759b180013400396001f70010e800129ac6acd6b546b9a935ed440033cd3b4d000b934ad24003560008c689a1346d04002c20018f0003633ace19e66ccfb35000738003699865e001bb000168000c19464ccab2500033322c84002fcc7b1d0005731ac619662cccb15000fe8007e40000a000070011530ac240044cc1b0461981800079805fe002025f97d8008217c5ecc3af4621798001d9785de001a65d975800601745ce000ff000cb2e2b81725be000950003c2dab64000b2001e1000ed8000340003600016599658000c96458e001ea589612ceb040007e000005795d8007f95c56cafab45a1592d2ac16a55e001c0559552d6aa40017a00111000e68006c15053ca8a9c5494d2a6a616e52cc4a946c149800264000d6001d2519458007b14450ca3a850005c282a0400166001a3000ef8007ec0009c9da75000212729c13c4dc9ea6d0005a26a9a13e4cc9fa650009f800619304be000ef000448006d12c4ac96a544b929262944002fa0013d0009724a9212648e0017b000c52429012247e0008f000cc23a8e4002c6000e0469192368c11e45c93a2d0001e80080400076000150010b2228811243e000204390d2268611442e000650002b2128410a41e00170419058005910440e00055000e1202804003507f9fd000a61fa7e1023ee001910003080078c000887b9ec3e0f51f27a400154799e5000b38003d8f03bc789dc3e8ed8006cc000c60005b0010c800040e839e00221000171ca720e638c749c43a8e18007d4000dc6f9bc380dd1d66e4002446d9b500060800270d835c6c9ad00052800528d434e00176348d11aa680ec33c8a99c520cd80034c001e2001e9000ec192640ca31e00158318c5196624000a20001d0001a182600c22fe001ce2f8bd8006b8bc2ee000a82e8b9800548b82dc6196d0007180022c003ba000290001280008c000060021f0000715a560ae2ae002230009c152540aa29c5794c2c0a58008b40044851944290a1162504003ac4f93c2c89d1664e4002144d9342d0998004dc003104b92d000dc8001cc000b849924250918005389023c4a91c2608d16a4640030a0009a228898001ec00106001f30010210a424004160020f00103102400821fe001ef000150fa3e07e1ec418f42187910e3c4001743b8ec220758005b4001b8398e5000348004e8701be0019c1b86d0e2360741ae00143000b480024400334338cc1a0650d23240022e000f90008f8000e4000a42f8bc1805d0c22e06216e001a1000c10b22c05a15c318ac1a8551162a4001aa000a614851800434001582789c1404d80028c000e20013012849096244002bc2388c130458004cc00092001b61084180006400012002130010d07a1e03e0ee00229000130721c03a0dc1f86d0010806a1a4000ea000470001b800850300bc1885c0c82d066160400ac2185500061052144001ea00080098258003a82408c13844110218005bc0034a001940781d03e0e40018e000a1000e48007401805c0c82c068150360a4001d200192048118002c4001d80781c0400d8005e40010e001d4028098002580801c0580c030050260202000c2980433001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x40100020008500000000000000000000000000000000, 0x41059640a01041000001000000000000000000000) ∧
    ClosedState 279 (0x100020008500000000000000000000000000000000, 0x40041059640a01041000000000000000000000000000) ∧
    ClosedState 279 (0x24008500000000000000000000000000000000, 0x140059640a00000000000000000000000000000000) ∧
    ClosedState 279 (0x801020008500000000000000000000000000000000, 0x14005d640a00000000000000000000000000000000) ∧
    ClosedState 279 (0x1020008500400000000000000000000000000000, 0x94005d640a00000000000000000000000000000000) :=
⟨(br 102
(br 136
(br 113
(br 161
(pk 7 15 0x12eeb18c256dd20a96caa0b2716e2cbd766104f3e97214c955d78ac6128b538bc55c525c5f3eeb2184a9e552765d560a9c4fe0221cc866ecaf2947cc21304415b12f8a19a72aadccc326315b8df84e2acfdd27a163169740e62c1091e943925575aac01e22173)
(pk 9 30 0x19727af86ab7aec538b912456c2f1716c7b054a048bc18d42e9f8701b18c531c892400d593f173cdd977a39569f6fb2595ee2b671e1e035d9b368eb113bd5de3382771b21710eec4ea783094598d3f9614f3cbbd8eb4cefaf004e917a12ec08aaac52fd6d3e6339b472b2453f1f83e60353b1d220d3b8bd250fd4477e1d761dc8c2e53f6692ecf2a1538bd3eab188ac2e7f2a568fe3e6d78bd450ea1da82a774046156dbec5e1787e574391c12b6ec035b9f8e733b08c10e763b9d6453d2cf45be24392242cedc5443f4f84342cf7661fc5c87d7c5991254b7663ba349e724885de354fdd245da62952064b89c65c5b55656f069df916cad32448491e90efde32d49e777bfbc58b6179fed20cd6d4c65d8af2821f9223184a95b22a3b85c32ea554f246125a7a8a7e53d1c92473a58a2177a2f2b46056f13bbc66e9911aa9447412441e79dd6792985e22b5e1665884a7e8e31e84cbb8b3d16d90badeef03cc55318ba3cf8a179045109789fe28fc748cb3ddecb318310c3862c96edb23513afc0f315542e2165825e62282f06ced6e5dd3c2446cf439fca79aa3d63d7fd))
(br 117
(pk 8 28 0x1b481817fe7a9512b695b259199550f662df34977f56f29f0bd66040f47036be631786d24eaa11ddb55f55c92e56806ab655f41a47de0085fa188a7fa9e7577beaec7a9282c762bc882ff5a44fa3b1e7571f8a4352b3cc387dafc9595cc658ff06323f91a4ad50fcbe0d1099e3b15e450e70f3fc1dbc32fb7e23f9404555bc02731549d0ead562cf48d7cf25644b85a45954279522fe21fe954895f8b0211a978c0f3a98c5ebb8b354f268e1f9e61457b15d96292efb73244227249b357c3b7a92e7377ed8efbb05fff555641a3f8939e2f196bbff32bcd08cf5d9df7aa7ebe6ad5962f4908a2a8cd6ecb698655cb4d258721d4b545dffb2c7e5a76fa7)
(pk 9 29 0xa43f588921fac5449cb122d42fec997237ab57fd3e73654493c94b14ee2f0eeae3292b28114bca61dcab4ecb65c6a488b98c512f1bbbc3567bce3c9167992efb3cb89df1aa8d2494cf3c894f2fbbc4ec2f0b877a775bbf14172aad331a2ca44991759b4d17ff660ba2ca69117bbdfe3531bb3cad2df3f3fca7b60a94cf2a217d5455ff1e77dab5369cb7349d522db28b194bfb9182f779d4f3ec96f536585e6a52ecc2e8311423299d59652b78fc795bdd211e2b2cef637f94f5224a98925e53c7ff408cd9a44d44fe445c53b265d55042fe799f960bb65d277d6eea3aed9454c176d978c0bc6aadb5ba9d9fde15c6ef3becb230b96c55869da5590cd2cf7d734a0b2b4a62fff570b3fd4f196529a128b6928a95b86e633aa8d29f963b4383522f3df4ead9550edb4afd44cb4287d78f24690ad24f277f1749d7e8feda8f24aa999507a7d8a01f58fe235a6e30e17dd63f176461fb898c0f74bbe7e3291d08a65e2873daaa7d39f5480eb265a1d4faf16e8e482b215aa79de52281a0ba487effa3c8acd466016d401ff007bb3ee55b48a7220cc8f10d491537d2964bad0e792f3e94c476f177f51117db863bad121)))
(br 101
(br 52
(pk 8 26 0xd045f11f5a2c2ceb3d6299b692b917c4539f9d6c6d7804eb135d9442e5709aa82989cf98c0723ceb1ecde488da84a6665e9922ba9d7c2aa542552b5e2f4af1fcb3628c55f3af24e33ed531a7e154594f28a784742673dc469efa1d1b71eb23fbce63f8f403854c62417e7c7f6a92a739af9159402bf15ed309aec0b553c9484db88dd3c53d6ce61745bac3974962858ab6eaf83ddafade850e5dab8aabbd7994a62606eda85c114f79058cd6e79d5aade24a1c9a7)
(br 36
(pk 8 25 0x491df27c4d944fbbf1653c5c07508c6b62dd127d2cda82bb09a70229e82c7353d42638d8eea35fe15aa20c9f311fc713891cfa3d0694daa51328b8aa87a55ca36e2a881ed7a9e834e297fb5e8b098fea202bb18db2e2a7122a12c152309f8cfa2d57de18f2aac16a6eb09226d931d2252039b3181e87659d65551a1148e6c69fda6298db5229cc0f291e9969e621194f8f5650e82cb656cd393effd7831ff538b6c62453e3d36ae0076936ae75655392224fe31a9d7c6eb55c3cbedc54e491897615b155b29c55411455092f94c2f8c50a08a3bea5957e16062165f02e6c26a10ee3c3194bfc023f88e6e45284245b52c294c17d66577edb7)
(br 44
(pk 8 23 0xc98d94a7abe2315fa1e25094ed3fe8d00466ff47b5496eb859b0ce9d762ed4f330ce84338db8aa94e3baded94892dc5b42d98e8f99d3d246d45d0b2e6d56d5008d5047aa7afa3c4923576ff11e48dacb65a7b25366709ab2910ee7e1de9f6724aad1b65da015da961c75009e522dac962a9c55a7d111794c606a63fe85b6dca26d5b0bf4eeb7348e5dc43bdb9de9645ed4550ac6d3f0b29e62a9a1cdb4271495b82fe96e334fcdad9abe198219e273778b7e295124a788d3f2f99cf2528dd389)
(pk 9 23 0x12e9ce72bd5f0465f2f9c56dc2be4f966e9eb6e66259ee8efe529d92e142581796cb4ee66a9562fd3adc33efe691495fa4b708a734ad39110b6f7609577e588d69cdbe926450b7423749b915776e23abe0ce855f39822852f449a8e4b05822f592285576034fb2892ff36cf80e4b80efddf27d56b7a7192ef5a72dd3fde25d69b2b14af39ad87f3985536caa13fdaaefd7dd7c4e27791a497228bf36551ee8ab4e32fabb6484a44779dc929fb8a45f7696ea7ca24a849619adfbc13762d9965eb39711d3d05925746d8a3bf426def0ca7c0f0b87653362908a2866f896e08edfbd9467fcab26c95197fd0f5850b1cd80689b53e1babe8f517fa9994025752bad6ea2915fe8f491fe7bcda8b24e6eb28d0b689bef5103ce73f7d650dca626bb2b2575babeef7f8be8f5dd39420b98caeff0a8228fea3360bf371b08d245753488eea7330493357e9d4271b72bf951b0cf24b72f89344a322a4477f68a542da7baaac73695c15389c55c92b76833699b2c6c038dd394c8dfd14d1b18ee6c6bb236bb656bfdaf438c724d7ab216653a8915fa74282daf74a45b52287e67325b886695518e5314f6866933bc677e7e0452bd13d))))
(br 91
(br 161
(pk 7 28 0x1962b00e8f78ce73a8c94bf5767318a2cc2c927eaa7119122f45b63198f44af59d6e35f35495138958a0cc493e22d4114423332e3d47cdb14c5fa4909226ec13750c92a523b8278aaa46712f36a215308492bb4fab52ecbc2f2ec4aaba40f6bca42f1fca724121653a7)
(br 166
(pk 8 28 0x631e81856cd95cf4260d3182c953390f7e756a4449b6e82cf390fcb12281c6d5ca18feb4fd25245497d3edbc21bb3ac517783398987e8da85b2b7a9d94be9e7366aa2ef647a4948e2413515311736557792a4d84c2cb11521e0542c180c4943f57603abb702ca662c7a4a7914c8425425e50819167f3b84dc6d3fcb249df77a3d76d917954a613093ec9724151dd6d8eb23079e45e0ac78435f270847bcd8435fe904a6ca115558bc17048fc90bca4c777c41060d1dd6c88b2c879bab7009553f50a3c922e2ba9e6828a389234d4a2f6d4ced92acf54f256ec168dad3551fcb7909e48f3521e5da98179653d487f53cf2034fccea53c94dd890462608922f8b821bbc9a7)
(pk 8 28 0x8e7c850652c8a0896cac5e630f734ef8eeb6cf7091a81d595bd4f38ee312b2793668b15298dd0ad211e5ef0acd0420c49853dcd9f14a9af5b05f6eec288a3b3b3dcefaad5684bdf245088d8a076ab6aabcb8ca515299e7354845b318524515b3e714297db8f7c9fe212bb13a5dd27166c10aa9f0982548a0c5eb7bf50a095e63515394dd35f16f1b20d3e1dcd93642a7179546212fa256c576abb712ad996fc4b7af8c6a7de158c7141185625af4d98caa1701c2a2f3258aac8507e47a9b118ead9679c26dc6ef8c1247034569504dd83f01d7e4511f3e423d7174a08252704b8a5319eb1cebb29e16d785c26570569764b876245ed7a7cd56d55c966bc2c2f1b096428524ad30bfd1f4864531d1e0c41b6d45eadaa966cfe73)))
(pk 9 27 0x791ceb67319a4ef9ef8af05953194d6f1165f2f09c478520f787fda0beae2baaa3fa4b796f1dc17a7c7b6d3b68a95455e9069ee2f8972cccea55b3a823a2638f42bbccaf58114fc47042f31c58aa9211488855e42c6595c5505813cbadb623a3c84495bcda2fa3e9e527929fd3e96226ec8f10ade556d538059a795da4509b72ec3f46f244fed45b476e31a9d596a2cd53ac5938a2d2116a037a4573b18c63348a5973ce0113833495e0c03b701cb7b4c2b463a787ab705ab835a7ed284216cce753cae826e8be8f0b949d7143093a85d21193e72bcf9ef9cc7bad8348fed80c56e69d6066d86d2cd9b421271e40424274a94c3cd7d546a3ca905be94f36e04256eb62575e19cd86056c570a7be2317a9d5f12b22b183307f62a5047698c7f1eb549f8516e092a1727cd4a48b9b3a9ee6d0b21baf17290a153ae0846dd0be44775ef8af1e339396f413d3aec4274fa6c0b2fcd14c8a43d9456e2b7bf))))
(br 72
(br 136
(br 110
(pk 9 35 0x874fdc28b6cadc0fb34fbf6bb38ee36292a79178125c246b7ca6bae0d21c269c6cdb29117d10cab8ecc5cd7a2d6b64b66e36b89526546a2fb79e325cb6e2b735e8adfaa1b45e1ca56f3ab2aa3492230692ae13b8a263657165d3edc608aa792a06752bafc2ea53f79108dad517662f9a86b6e04549125813ab14951dd4f6503dd6b70945f0b8ea73697846f22903d1a5b51dca79223e6c08beae795391ec8a27ce7e51fd9b50ba34925c58153849cdc717ff33476568ef6f0b1bedc3454eb70974d7c1215c8d816b5aeda0d64b8e8b1785a9fbcdab2a7ce7259e5aea16fb2bb8834162f93f353a9bab78032214fec8c134e915c232e5e6b6f984692ef86353cf389cf224ef8f2dabfb7b14bb8728788439eed170f3afe9e079e7243bda60b9796f525bc2c176d64d1284166a7ed6ee2733cb2aa217649345e359ffd)
(br 112
(pk 9 36 0xa22df6c7653cbefe6e909db15ad4fcea07925b2530b8d5b7e95ad11ddf75ebc2793fbe54e10ef8e0be65d819b3ca9ee3b2aa4cb2903dd2a36f36f2b471f6cf7414f85fe9b32d4876462bc7c2bc96abd453ad01f78fef5aed6d9962e88a3dd6568d6876570923e3adfb50aea2e1ef56aa34a7e3bed2e6911d942ec9656adefa3dd3c8ad9571d8da38b7a88319047b652aed729e6611a98ee45f786613b5aa1ee68fc76a8181f0a6dda96f1a68d23b94c3b8bb2b5950ed8c1afdd656a2297e44caa45de29fa3dd759cd0aacbd51a4774fdaa2f863a3a3b2b51146e149fcddf366a8b6d9d5d63e6fa296b81e65d168fbeed3ea99f5e46d155ba445c7ba09e3b551a53f53bd56f8d8cb17df437024d76949e77f84ef2170ec8d38ceab7b2b5a39967bad564fec1b916d6b6d94a62fb8bf9badc28df1d6f1489019a8371777beadc92a72f)
(pk 9 33 0x634fcea231d764231d92a2571429e492a1d85d97513eefb258751d8055aa36857784b6eb835fe439a835652b75b6402a2e39d549925f1f7249506b6a51523b805ffc56e43d38cbb5ae537fa846b5d487da356badc49af76525e0be2ffad7096d79056db124adbc1d71144a84a77cc66e3a78bee2e9874fc1dd12ed8e0ed4f244a9e9b455dff5b4b2a368352a13686b8ea75bf2c7d05d4c0f6ca8d11a235bdb41b36a7388951573e94d44a64501172ce6ef3e837f357d167be07b1b6a7d64abefe607bfeec1a7d126db7805d265e25df793652120d5714c8b0e65ba52d6e2bd394cbbd75f31979252a711b5cbe6494b5ca6ea6da279fd824a14abac657cfeab56d48c669f88d0dca68b1dd3e5de283be1e5bcf409257eaecefbd5b5008cd3ec55f311a1be595a97c3d50ba8a16dfd9b6bb68bd4e35aece878e0d2bf081eb25fb062964dded48a756c9f6949b4a9f788c7445749009f4bc1a6d13aa0911b12aeb79165e7529a8af992dae1791)))
(br 116
(br 112
(br 105
(pk 7 24 0x1df71ffc48cc4af786e0de8a7c57cabf60229aaa8a79abfd3f85748478a0cc8dfe658df5c7f7e3876a635a4e77dd2176d7177b8ed929968ea7727c9562ba596337a8ef6f1786e2f298b40f51adab79e79f605c4c25befcfe653d932d3c2d6d321dc65c4a6cb9df3f01e953f66a5bffca37168417cbdb6b15645a5529a94664973)
(br 99
(pk 8 36 0xbdd21aaaade57a142f9b7ae2f4d7ec3da70969ad78f137bd4a30f59469cc0791a5d6e0d72a0f3abb5a2f9d48dc7dabeeb1bd426d54ccacda44ad7a47af523366cecf77973aa3d9608aa35817fa45424b85cb60786bb68b71f5ca12f21f3e36f5c5e4682e6072af184ab7a440f16cd47cd4f4d91e7548a9e1745eb8dc9f23c1ed77fb8e17637b6a5329e071d381e26d6bb538eae01e6a17655544d6ca9ecb35eb5c6f233bc2e5e6bb5a35a13344655910474d2e6662d92c2edb7145990bcae9117dfea7a84b6f1955ae7fab5e95bf14cb0b98a3303c2edb2ba9e462356fda123b7b4b35fb1422f9fb75cb9fdeb24952cfcd7189b6c5da3b)
(pk 8 34 0x33cd5f8e3459c7c52f1e81e23413fe2f866ea0bd3c0b8be252546893967fcd892cb53d3fef0bffb01eb71d8ef1d8493fd9538bede29ed68955196da06a71cd6d4f47caa278806173e6caa9d5a84ed3ec51dc5aa79548c6d2f43c03dfdc46b8e657f69f9542eda89369dd4f62adeae5395dc7779cee2ffe936b2f5c6b4bd4c2fa4a6ddec081e0e3fda9e3d127343483e6ae9fae323ffb9d47bafba2d7481209d98f6574ed8230babadc954f8b4eab4ddee93f9e05542f9576a23455538ddad3a4d68dc0f1ad6553c8cc208a07b6dd2175539eb8ca88d2303d96a786ed76b644a648ed29dfbb79d2db9f9af4236e6db553c7653dad2f35)))
(br 80
(pk 3 3 0x6bffd11788d)
(br 110
(pk 7 20 0x27e8b89f53e2719516291b3475a71de3e62efee555c7729e9e7d178f16f47d3bed59f7291e6d6ef8e2d09f03c4e13e2fd7124ed2a010cd3d09b50beb80f1d63ceacaa85b65702d47bac28ebb045d74a8462eb7ba4a153fe87a79db207b356f2d513502ea1a72f)
(br 98
(pk 9 28 0x604d59a6bd3bfd4219d7c17c66ae2355893e868062355a8466262c2b89750ec1ad38b813fdf6ca743cfeffcca70c7e9dceb538698dc3997cce3badebb5ba7ce753c87b14bc5ea166a2c1a32af59c02ff5d9afad0edb34a9f995ca1194ffedf740dc548a06b9817fba1b97cbb197aa156e61758d53efa9221e1bba88e8b882f17cc21517ae639a682fb9f5bd4770dc3668d388e2f7d094b1eb19669994e39abaec3b7fb5f6c7d1206b98ee2b5ba2dd4d9739f4ae3b81efd88ceab78d43b19bbe7ca732a6a310efa42b1ce9c0ca7cd29c486e235b85feb16c6b3e19c445cbb008bf145a16c8bc3c4d13b8b642f7328d0892d96548ae202ac887925f4170ce846ae3447180687c599aa12686e24732485f3f5e94e43db25732c4a45716044dfe611421e179f7f95c86127325c28666b8dfa57621e9fd6824764f91886953e9f14cd2d0d4492fbf9b156f18a6c3b6c81eff35c8db61239abb352a06a7cbb4a8c4241725ccef1a7d16af59a122f50999cf2a10fe2178bb65365736734ef1f)
(pk 8 28 0xda4fa1e6bfff5a547b761edacbbe69510762e51fbaac9b79612b46890ee663cfb46bd1adaa2ff0b84b9a40f1ed6a51aa37cc65d3ed328d1b8bb1d9247aa20b512b3f03728f661d88e8492d929ac5591e83bfe7c7fa10fe3978773ad38e38b94dae79d8a73a9e9f8a143e894eea9b118b41a4a8e2a34b7335145834a6712f09016af1b2e9fd0fd3ee5837fd9f4f4be19284252aca3b85d8ada2d289e83b754d9f75d3e66979468ef4e0111a62125c70edd981e1ba7e23654d8b685ae4a8336daed2a675f94d962f7ffd6d12a7a234d4231c7e8ec46a7c66750bba536c53ecfc7ada53538bede57)))))
(br 91
(br 161
(pk 7 27 0x498d69aee3c0bfac5356fedc5ae1e3d648767313ba479148d75c0bfa3bb5e0ee6c719c72ef5e6bf8dcb8d764ab5d7a6d76a6099133b458b5aa27711e92a015da6cfbaf8735e8731aec267e0cc48d43b7535c3b6d8cd772286a6584c7d09424594a1d6e8db6ad7ebab54fdd20794d92bb6cd39af0cf2487751dc77c5b1e9148abe6bb2f)
(br 143
(pk 3 4 0x7d4d86aa45e17)
(br 89
(pk 5 24 0x97fdd1331921e2d291e92a575bdaf0379df398eeb5b64a6cd74b8a445e5bfd)
(pk 9 33 0x21e25229b290adfb77b8e05c6c0690ed22e243c05eb4548c23b7b247582788ed8a570fb87fa1e88c02ced2215325dd2f47f78f716c8d4a5c716bed080b9fcd324bcdb52bbc0c2a63d79b6129236c2e7e2ba547f159b36ab3b4583457a3b643cf252e2b78ae0942c57ad72bc78c52a032b758904fd35d9617d798e05f5e0235d36521da172dc78d8f22bc79786d9ac7b8b642487d38a56f008bccb12fa3bd085e091aa141b1eb788d1dc465238e25ae9575bee8e1a81ea71b487bbfde3c5f5bc2cef1ad09e446944bc0b1d997f40b2b1dd8c538b8765295e28fa952d27f6bb709b92b7b545ea215458ae64a5fb0948a851e016294cfac963049fc95539cc07324a5d2735117a9d36e2135f1d61c72fcd01ed9df366fd847de2412cb21ec9350d5ce8b8f11a9f9b6cd17b5ae3bf6126bd09245beb23e2cb4c5c668917c28a25f9f922512fdcb8aeeb3a9cea171c27cb512328a22bf646bf99afde163b835d72ac97031243ca4ef2f13562db1516db99a23530245ea785e015babeeb0a9354f6497c8bd739c87b14d721f442fd91de3ca6528dd38d921e6326949e56f1e9fa86de65fd33))))
(pk 9 30 0x2938e5e23b2b4955bb020795da38bee2289517ec7f53e3df5de6b72dd229f1ea7c9125934253cee536d02f8f2a94d12d156446301eae6a120ab9b87ba4eebf9b2a32b458153cb734f2ef23edca3c75bc5e51d683d5b98cb62b1611847440f7ecb6632bb2dfcc5ca21dd6ddee3b5aa35966b45d6f6e9240ba8a223ef35ad17bbc8e6da2cdd2dbf6b75bca46aa63c84be542ac923de4ea7b80dcc5be1f4415b79952f0bf8e3031e248fcb29d382e8b7f33a8ee551a96ca5ad1194c26848f23d5d4551c5a2f3f65f5bccaf496f2db75c3c5befeb1226a4fd4f64d171c15b7bad4e5be36fded1fb2fb2c15a1fa169146bdf57e879b74a451398a5ae2299a97fb54592a64999b7b4fb7650b6aa804c08e6a592bb53d22873af8805b4481719b54e745b88058bb424bc0b978950162d3996bb1561cf3924ea4a8b51e5d9575db2e22fd49e455d3adc16a785ccb94eb8abb448131f92299b05b556d45f173cab55da2d1ea340bed52756483f74d92a6db712c97a7369dc2b5b2e3af02faf6cb1542bb31a98a4163b04624dbb6d7892aa6bdb89f4af102c37c532424125b4939a86eca15da98a78efb5d6b70ad29b15b24b8b722b1fdfde5))))
(br 90
(br 136
(br 122
(pk 8 29 0x8f2d76a117c231bbf99248d84ee9037667303c13d3dd2e24943a7ecf3afefeaf9caca6c0cef8c47f699111c3e22bb7aa7ebe7269cd0497f4e5cbbef65683f5f3bbd42876bc4575b1ad673715f3a8d7a88a39dd13aac6594c2dab6ddea138a4b1cdc7c707ff5fdcb6bebc7ac45e339aed421fb5ee3b5c073ac38ffad822b173ca413aedb77997767595b8fb49f4bc04e592c77d8cf2db17bbfeaed95ada54242178c796167d04ec3d43d73ef7976ea5b3eb5e7567b185f36988859af3c8ad3f3bc066cef0d0acdd7ddf617d3650efbe25db3c16e3ea12ce6c69fba4862b06b15aee396a628d24ed8eaf44686ee95a635290bf6a2371db4bb3177aeea1794dd64d3ad654217ff9ae02cf20becdd1)
(pk 9 30 0xc656320782247c63d6915d97c7f3996ee3f79e4758fdb51dc6dcd8498b690c4f982422953ec39d67a18cbeb7d78239b0d1af1cedb13a556e0bf0cdaec6aa670dbc0663027842f8a12f88fae6d2a18824221a709e8958718dcf9e088fc6ad900aad59191cbad34456d2ad47ab746d22fdb29e5c75bccf87e20b6e25f38affebd56e0d5bc7acf29cda45c75da90be927d2f1d5de738bd6fae2932c4b8a6cfbaeb771c920d21046bbfaaf4eeb6950ab28714cd8cb3c022f0fce10d10d13bcd712a32d71a894db8e7924ade636d2d7936637aaa3b8e736ba929f59df7ce04c15bc6a0fdc3c8c2ada4e6564457382313b508b735303db0a7fd2db5c18c5d60a87fafb7315afd2025fa9b12738f4e6329f62922a4c229ad5ea65ed2e38cb076f3c925af29f109c917329b8e1544505b57129a238c895a9394c29bf988769493ce6d5e44b825a7c738dbc3f2f0b))
(br 116
(pk 9 29 0x5d762554c120f4ae5bbd22a87ac2f80f3d2316b15169f6dfd18a9b2b5eb4453e2e672982e954fd225612a24d4136f05fb30ae1c7b82418ca2c7f1e826ec5a9f2ef173c6053f48832ede7095f8050e39994fa1e28dbb6045f5a6357fa1d22a100b6f5c1b90f12c4688b9a403b696b98f1f6d94d771e3bd2a03314442eb59fe7f1d716dc5bfd738cf06bb254123e890fd9576958f8b58a9f5bbd788064d11d56bb78c250f9c78953d8a9f01a9e69f54f21e7d13b4ff2ec0ddeb74f9ceb592e0d6d5b7ae0075c7cd42daa7f3cd7da9b1962d11ebb49f36717bc952fe224fa9825db7f46a8b53c624a8ee3ff79ce2b29adc7bae6d7784ea68881ec518857a4271e7dbb4945affe6bb6e3c637b676cdba2ad66c35117447732e77cefd7da916c85c5bb51d606310af78fe2b1e92aff6d5459b6f04a83192735a56a34f5dab7adc7f6044825ac6d314de727f35b5b496f7d3bed848ad95d64bb980664cd1aaa3a54a8e7a739112b12b6f338b5ae536d51820252a329f628b72c4612a253e2d628dc4ae69dfb5ea9129a8f10b)
(br 161
(pk 8 24 0x21865592723fdff918542d0e19fa9f8a5fb57f3c23d900e24251fd8a9f0fefa2105b1427ff2f09cb4179147be1e8c9f7faca8ebe72da6afdab04c91096b18254cf8b2748aa6526333c5c2615cd82c241265cc2702d4f6cdb14e7fa4059d742c90fc56d50429ae3b6a8739cfd9d896bca673a7c24cf9ce525e2de23983dcf398ad69b189cbf53c484e738ad48fb05cee0ac7c7ef25115094989771609d91f70b9161fba1c24a4bdaf0bc86ab458fe5b19659ccc6167ed3e3996ed8633d193bad9d5317a42f09e3b4eb71b7)
(pk 9 27 0x9c4a09b70fdaf2fe6ce206d7a54034a8f7d4e23f8080fc6297d7380f249b2d62846711264e602d6e5e43dd273299f3692d76fae0c89c487b22867880d845e1289a5ae96292a732459f2ff37acb5917c54d442b5b89f6c0621e4591e154a9ae9f0616ab09a9557aab17bac48dd090d48b6e2d64b14e7de6b91b6db5e7d2290f4174bbd8a5351398ff5f02e1627e9b3a936f3b6a6ca54028df7834a42ed509b719e4539c5a8732f245e9115abe73633bcc96bc468b5b50664a5504018f314afe4b19de77e485f8d91e0d4fb37920c64b744763af8e6d743c4df527e4541eb019f5dfd62dbb06323c9bf09f0be9fc6c077793f5b562f111f5f1dcbc6ab5f5e43edcb721d05d22f50ab3d69f3187ee2a4ff57c5e4bbbcef4784abb3bdccb7d64a9c4975f96c0d6bb7093058c497f92437489daa8b068ca090f0e60c9a3ec6273b1536c7968691920d3f199f5ad4680283ea318b644d5292f18fbc03c32a6fdc56b1fce631916a7be1c6dabbc5e24527732d3e231714db82fafda1e711fdecb411fc7a4798f76d7a7eacb8e4b6a7d375f5b8ca84c64d8bd1cf))))
(br 136
(br 112
(br 180
(pk 8 18 0x555ed680dd262630ca5559388572c2733759d2eb09dbb5682bcd211bd68aac59665cfb835cb18957fbb25fcc57f34aad85387a556d4edb25d7e2a80d2e1e157dc57938f7cc90a66d736925a9cc556857d394a72542ff5b8862f75598fbc25a7c27eb9fb93482bf7dad27d4db67599aad29fde3b8aa0abbcd5c729b6f5c2583588c5c7a4da4e691585e10549fba5417c5054c9d62b630be920adee9c3ccccad64f728b5ca2a78e7dc977c1)
(br 204
(pk 8 30 0x1c769fee5313a9dd279d5a95d95b4f2177d67a8de1f32dbf986a2a77c91210d75a48a91485ff6aa7eccfe97129e480345bebfffbc0e51556315593de827ec3100d5690cee92eddef5b855c536cb3abf64d3b352a7e6c935157e94d04f25f0613b2bc9a3111adb139e72bafc4a8dc3ecc9fdf64d9c551155e42e6295fa4a65f83706ca533ccf8aa65efbfd99f042540cd4f2316c94d3e1f98e5c46b9a63e01f34c88d9a92dca6a212a3ec6657f748c28fc428fc71b30f47df2706b7550bf5680d3484fcd251bc6cd263e2aeb4256b82a37446a9d8de6bd20de08374186e6ac50953e234d77dfbc08e6bde62154d6147709c2a5b0924aad75a08c50a2e09e39f5b553e1)
(br 208
(pk 6 15 0x2f94ad7f66a65d1152c544adc206ffde44035225c2916592a9f71157f31ae7ed2c971d05f43f)
(pk 9 26 0x388950d418a85797c9ccfa7137ac5bb1022e5aad055d617648f2a6e39e8561596f8c440ac9d35c43d4fba4640cc633351395b8a0755ab107a2aa45f64da61a8b64f111926b4e7126abc271af5ed20ddb5716d98dd744cb8c0dcd26bb2d92e384408e555a0eec4455cd2e3fdf1bacbf48897c45ed2b13d2f9e44a2c932c5c6b1f4d25640f98371daed68eeeb55269054ced30554c92db74f080f7be7063d5596dd6fa9f88939888eb731bc3758a2c7726985b582019aa224b90cf70949f31318ccfa269a8c4cbda63199b54ed3417588eb7ef0d5624d0ab2c0a95559888f42e3106618aac44376dbe75b85f4d29f0b8e79293970c46641eb037f32985d9ee38be72360df4d5ad0d58c551755a536d8ced318eb24892acf4fbadcd253318cc2fb48cf121771dad6d9569c7f3553c9c2668271d8dc688251b3c96d163115422eb29c5ceb23a691542b18bac9b6988fd21d2bf3094d3e6b7ce433dcc63309095cd23175f78f277ed36f9509c3749caa1af7a9d9e6d33512a3f09befa454888564e81db4aad77abc15d8e48be6fb3102304475bfeca725464fbf053349f7fa48d955f7cf3c40aa68c89d06c4ef0455e1aa690acef4deb154c4663f))))
(br 110
(br 122
(pk 7 19 0x3aa854f356b492fdb65ff9462b5a3535ac69f3ae5366a41777c3532bfe9ff44b94ffb76758f3fb192fcf279fe91bcf32a48672a74ddd88356da103d4e79c92fbfcce918d77f6be3aaec0f53dff45de508e1e9662d7c6267b1c8e25de4c5e932eb98a2e74dd8fa7aaf4af31df384f4eef5297c15ed2bb21474d)
(pk 9 24 0x1f5b8dd6914efb8833ea68d42bdae357df31dc3c19481fa844b8403a6bfc9cf23539ca41ae1eb757a4decc5dbef5aace753ba97d9447d4e9adb2bd165b3dcecfac4900f69870f5c7d8e75c44eba55ba54eb3ef0d88ecf84efa94f24b6d6b8af4ea33e8532ac61441b6e9c950af2a26ebb28d4a242da637782549c57fe63136d625f5adc4ad8bf6ca94f95b448e9a7659f2d6529f5284a15de0903767d67398cfdc592d45b7e9880399813b3dd64b6b5b482496da6bd98259e2fb6ce75dad6f7d448553cc6da7be0651ff7da3799ea39509c352298b8990d4ee6b94a9cae0493b5ae2df6792bfaed933c5dfcc42b782edf691709aff824259a8adb30aa7d7629a74fdf284e4b6d53b8a8adee14d0a5fe4e48daddf16b17293b8ff5213f4025ca2e2f93819ef8efdac8db691246fb312cee25f09cb86229238d5c42ab794eec4771e74b14fde93295df6453d))
(pk 9 31 0xc4ae509965a76de175c3a368547d6b778d596b79e594571ebfbb8e01a7715bb68914e4aa9fc2dacb811dc236eb57876d1a8eeab67b28b99425481270f53fdd7cd4473c0efcebdd0456b47e6cfda58cf12ab3be329b11bda65fdb2c0656889b694cfac92407fe73c3a9d44eb9223641cf2488ecb32eb229750326a8e487ef24a65b1dd7cd430e77dde31a378622a573f63180ea15adbed97d98e5c9609e1fa33dfffccfb469276db14fc26a6319822525f037e11986672f952880424ea3bbeeb8627ef255971d7bafce156b8e5c63192baded7287fc77da5c2ca908420098d4a5b77ed639b477ce3fe4aaecc607b4729650f768929a88ee517531c129609216b85d95910373a4c69c4b16d4a15c2b59eeef719b652844e06ef7ed4f2db5a7929717ffd20ad6e913bbc654e0633718b38fb27094e6208d102252b6d7ce8b55989fe27e217d96e2d94594abeb7811b70639738e038f7292b0aff4fa95ca8a4f745d3863948509c6a56e1e821adac57a7713203190458c2f99890c994d5c3db29f74ad6ef517dda3f)))
(br 116
(br 112
(br 117
(pk 7 25 0x7cc3582a8e5b26854c2ad4aa914593499833fdb304e3f129ff596b4f53f8afdeda5f887ffe783547991fc1e15cd4d91f8abad054f5c715e3c8f129fe7fa7027ff2bf582e0f2d3e2b71fdb5dff4ff53bebf7423663d4f678cd613dfaccd4b5b94fe203a550b2bebbc2be9e1abbc192cb11280f6901d283fda86b9e58dba44270342a69564b73fa8455fbfe95)
(br 110
(pk 8 19 0x36d2f5268b7d64b8c7ab700ff98976ccbe3e6196cc7711c9c623f98be28629a43e6fbf114b093ba21255c624d21bb3cd6146575caec09682db4c3f0d41b9e9153eb4a2b4c9a45b3bf9e4b9b4d394fd680cb5cd23bf13ef8c5ad5b8add6851a92694e274ebbf9d093ec5734a9e1fa7ecabf6a556a4b8d222592e6bde7ec07d2924774fc17ffdc762a95d23bda61dd3489f4bb76c9c71729f44ebca8f5cd3f4019a80f3ffc0dbf01e69438a19f49feef8cd2709fe8b8b42bd71fe567ff12bbbe94917d6b9e8aecfa7397)
(pk 9 27 0x139d6d9935d6fd8f4cf35e8a9c3f8251778a8e76de399e5b69b3542b73347c615b8ac4f4a05c1a5871e9d2239750b3cd99981e2d38e96cd62f49ea338571294ef2f93e24969d390f3673d1f3329d2a6147a1158f4fbfb29c954b350d4fb963bed99f22198f4cb397678fccf65ab24342ba5fb51a08ac533c7f56a9f74d13be2e5a6ef6db65221ff1c6e6b5b6fada4b3d59efd92c5c5a6caa986e85168e5db78e0bc8f3495cd73ced951564a715a8e3a78ea0d49565ad6281a4a28171e3c365b4cd1f05615cd207b2c4435a8e1716867d2eb1ebb329e962f8eee26294ed735288b867cd21a9af4ab4d598f1dc6e57da462ff0be56ac0855fb50871864a5a7a2034a150381147bf7fa817e8bbaeb3305734d4653ddea0d65ab39e43c38ffc33911dcea56acf25a8d656d2545a1c6749ea999651da7551ae9651cba447e298f54316187d5165eef48b8e9a2da2b9aed86b94fa41a335dd3d53c52ebed1962d16b5b8d469eeca518b6dbfc0f21e2d16981bbccc92caab21f83f71dc62e694592c2eae91fee1994db40f2545a77abbfc3591d92978fb5)))
(br 172
(pk 7 21 0xa3d9aad03d954f5bc7767802afe32981b8bba885c705c3ff51896f150ce44daa54a7cf7136d0fb4c7ec1a3f678ae7f125167ed0b4eb13f4b1515bd54766aab594c53b1bb018719e3357f336b22faa2fda9d83f397ecdb4ad3248eed70953c1fb3ebe2e18adf7618a99f78e78d5f6ba88d4a7e3c378aae72ec84db4a90f4b)
(br 202
(pk 8 31 0x9f26a1deabe726904b2c294d72e1fade17ed69b679d9fd3eb9c49eb0bf22827bcecc4b9b65b74ab68a5ecc9f556563789a269c269ea03f665ac19eae75d917b480de9663a224fc2b6896bfa5758ab2299154bb172d2ace753d9eeb48a0d010aa874787e9526a2d110083457e9196d75817f3c5db49ddf8a7669f2ed2a878aba7036c969f7aeca61a9d9d595a3e55fd48b1bdb550add4f29dce7db7ae5db4dae7a22639fc43c4fb293b026148a9505c044af782732241709cd05c253496b739de26aadbe5477c2b0fd428b3df29f3dd6060d57cfb6f25a4501f48b5550e3f94eca8b3df32ecd169f6d6e97f98f765bf798a32027d0085d0fa3790e22db3699276aa35564e9016d3b3bb21e2692e616d5bb3443f021731cfe21f950cfd4dd1)
(pk 8 31 0x15f1568622e690fc0d6382a03ad65d83f1716beb8a8bbceabb23bd5f7c5ead63bb1d7e611d7e69a50ea123c6a2d29c56835b29b29f29b35e82ff56b8893e2aabc07ca856f557a8316156bee2820125d46f5dad6034a6895514b15e4d3094266a37ad624a143cc52c67d942a0fccd72e21fc54f4a1f715a2caaa52f90f437aa385daaad6daa6bd5c5047711bd568925f00a9487b8e1501c490312da42680f5e8cfb3429f4a701c774290f15a8a950e7f))))
(br 101
(br 112
(br 180
(pk 7 22 0x9fe2272d9c56eff0553f57a141896b73f96e970955b6bb1497138c729c4496e06c665320319bf32dde0d11d7ba9f955c593b4e25b036e321ed713a1596234269cef8247c2a4a94f1ebf21ee9037d3332ebf067dd92f50fcd42cad0951b5f988d6bb2a698b4af4f8fb6d2b7eb)
(pk 9 28 0x66f51894f0a5a60dcd23973dc972f9fbc9fe92d3da02ab74609df222d3db94334118a14486acad92980d46d3e20553f6996653c2a44629a4e2061aa0da6a127c5efc29da616d57f7d6b715dfb29a9ce751758c51e85413adfb4799befa3e758ccf52b8fac2b69b5c62739454f2a0bdba441e890b98dea712547fb73896c184e552d27db5d6a1547488496e6bde65fbe42994e71577bd455e271bf29c4bae3fb48479adb89c6223afc97369dae690ba366d34e53da61ae541776227585331bbc2f457eca35717ec9fbd63646f691bacda617edfe85f26949e42e314782219d38ef3311a153bcb7c4eea2cf51714cf6a38fc064d2994849de2ab71e90f18924114d545f424f2530fc6314e2bdea277ca679124491bea0bdee955cd22389a7115ca05dfe9b51acaa7adcd4755b890d5249fa2791fe3cda72425d1ead769189489b6994d22797d508971f97c065518b2487be9ee1ff4a08faaa51a5f6b9976a43c6a5a625966d2a34aa3b88ee690b8dc35dbaae353c4707eeb4ca7b301a4770bb24aa793dd955a94e3683fb4b))
(br 110
(pk 8 27 0xa73f631cceec33125132855acc6e93a516a19f124d43d0d38a938dfff8ff31e4fd27db48274e3252950268b2b9dd3df4ab14ef98d0ab5a7edc5397d7eda855bad6ca9feef8b8a644c92d29ddefa771aeaf92cbec94fc13a75f87e12538aadca5d4af84d3353c2e5fa72554ad9766b3258c7b48d9a79f0cf878ee0f9b5d4f51a3b81f4e624ff15f89ae23ba9f6e2d0c615d20497d48c5afa7e3f1e4fc3f24bf653f1137250a13bbe6b62c13d3897152d92c6a626b479fded3ad95a95a29c3f9fbf7fcc4449ccc536e78c2e13d384872e66d90442514e4f16b731d7ce25a27f27a72a45)
(pk 9 28 0x14890c9e2a73d18891df69192255f00a45b4cca6d062665ca87fa500394dd65a4550aed4bd64d84e7e1c877398e094b298afe494d1b48abb0d728b58a9f2d3f532694bb7392a7531c97f479c5ceb2f8cd6e5f31e7758cceadab8bbd7e139b008ca8b335f94e7a57d04187bc4c6268c84a6118bd402eb034a8623d8532db8b74af7893adb5b500bbc06924bd4a4eac71f90f4404f28fde53f70462bbeb6d08da5872952d2298e2fa4466b7d70f56e87b589b74948ba9eb78b5dee2d953b6a1d76635121eae7ec07dba9c12657e5a666171dc3729a9e638b544fd8a2674e433f7942fba8621a1fd494e878b4f50309c9004caff5caf8050a0d7fb8add9466a729c538adccba739c951dca6a78b58aa35904adc2e537d290de6c24e55933e215de0fdd16331dc9a2dfd90e2522a8a9d8cff0343adcc60794b64a679048ba9e2d628256e9529ca6c5134f84b123731c7e6564463578f)))
(br 91
(br 161
(pk 8 23 0x254a47e0c8fc3163122d0da891fd39c7d729c1f8916e24a45bae5b8ce6c359163c8f2dc494f5209e39e5a39d45aa748a114092b31c881f8c7fcc4b5e849b48a7a05e4aec562495ece844934d51e128ee099e69e1aeb826e3166b8ee7a05e49ae35522d0d7a452c553abe8f0fc5c53767f39155471556585d229e723f5d22c916aeddf1b50b5315400e247e4235c917698f1ec385f19addf74d6bf6aad1d22aecc98731d421ffd)
(br 166
(pk 8 28 0x47ac31f5e9d6e1f91e0fcabde791225e450484c9d9a1baa7da4c71fb8f2bd7d1b2f934c7275b84e5a3ba948f8512e27195295ca2e7268b4c2857a8a82617f5cf2b7a8de355651b0ffa45731d447751bf2c556bc8a09cd5986c892fa36a37cd8aa0fcbf72e2169daee911a79c776684a0a6ca6b4cf466aac8891555110947d69908ecd542ff4d743c2ad2a3ea2fafda2243c5563d09593f6aca8d8f336363a54bd9a9f9a9cbe23beb8e7941104af3cfdd1f91e27778269c8fcd4d98d46f4153c1579564a64145ed4269254f38fdde8f53cf2ae36bbe94cbe66c6dc7b4c24aa8719cea37a7ecad4db35aeda95ca6e38545f7d5654272e66824f3a2cc63f6ba36ef1d69dc77dcb334a68dc891e06ed21521e062f93497b70b)
(pk 9 30 0xf9fd291ee65fdd76fb009841a138ee213ba876d8043f25cf432bed6f0ba6c857d570d4250fc2fb26ba1e190885712f58252adf6b26f14c95296843cd5421f8556b7d57d6f2a830170a8f35d558ab5ade82da8987b228f1a0a68fb12cc4fbe252a392cbd12dfb2712e842af78f456135f09cb47ed56154a4dc8bd60ae7c0c5acb48a1d1eb7816ae9b0f4499215a536714fbde57dee0901e21866c2734210ac9a4293f17d8c18ae1a739b5128abf4daf162849468488f5a9e7dd73f67f0b5d9c78f124dc6c12ae0150956b10949aaa478d4ac2af677ce05b895f879d9e0576d75bc0bfa058440587f4a9b2bbb36cba8aa754da843f5bc568248488da63b82655a4d3dc494c4262950d7a30a254d455fa4d17d49ae5a290987f228aa9b3f624015202d555c294aeb88f854d1fdf45a2f8b8a431129bb590fb7)))
(pk 9 28 0x3aaa91e25f49147a638fcbbca94cfa528f9df564aeb7092123f34553ba44b7a114968358f0b8f66ca7da43cb4cb4e3ddefe66ea7ea74d981a2ef5bc7ba72a5129751b4da6777348b4c6ed6ab2a60a84a6eb50a48fa29fc478e5a6a2f22d38f570a6e3da6120952b756a572f959da414904ada6ae3037c785ff677827b4f693cb8e547e924aa82609ab85dc753b9a63651a129dd61745bfba88f5b4f28d9547e195753cda6e3a36552991b2997d42b7fa0fc11e091f2ccdd274ff595eda50a41e38ddb746caada15a509257a212caa3d1b6d3ca843f410bc885852c6188911e55136b5228cba94a8249c552973afc9bc523cfe31894c52d14d394c53da1ab6c3aec9b10895128b6282c5519a909d4c962564527f6827d22852bc7e8a7a936848ba7c9279d8a29099b14c78b49b1c6d3648907fb5113514a9879f69a1124a6ec4226c5d595d8d55a9e710a3d8e73493fc4c9eb188f50a1550a38585f3f8ee12ac94b128eeda65a66671213258e91433e92ee87e9b442121f8243fb4e1ff60490ca692b7538ee3d1990fb49b526dcfa4521e84425daaebe5)))))))),
(br 102
(br 186
(br 136
(br 105
(pk 8 29 0x17ed11c27e95585cc65303d3ead443f4e5afc5f293a8a4b73a88dc4a56f065330316cb1e90842a1ff04e78b67394c0f18b6c4e09630456cb3d597f949e71fec7214fb15e431a7e4adb3d62dd25231b11e34944532d37564928b03638a6a7dd96f62cf1d9fe2765556a79e4a563afa785cc607ab517b2cb69f5fbfc13b7967b894925d1c5f01ebcda5b2425a704ea914bbb7d503b6569e533a875cb88ad1c49acb64da684f31e6d5db14f23f05e01dde289c71c5790fdde3cdfed65bfcc56317d1e1d94964c517c1376350bba4db9ed7a3dfe52aa298cba7a0b68cba492e658fca611dcd597794fe903c2394f64e9b6064e65ff874f255e2030fd494f18f766329233687e532f21c5b536bc553a1f949e67f24bb2ec46875fbfc245ee2b711d3f2157)
(br 91
(pk 8 32 0xa1cf51aab6ab65b65b290c7235f303d1eb4c5f3152449a1605b29f80f2fa71aaa9421fdb876cb565254396e1d6c61ae28b0aa0b2de33dcbe715baacead917a6e3b36ede68ef21e64baa53c383b1f8f37608c3fa79eedc6a7e6d90fcdaa53f0c2ff668b5cb876da55944550a92ec84494d16065be966b6dc4c63e635a9e0d5f3164eac95a62f39ab547a45411fd96870ed5950a4b45af01a25459a5356a8f5dac5af57)
(br 100
(pk 6 25 0x15dd992d9546901c2aa531cf3b41a1777c56825a70e6d53aa52e58be36cff242f89508762351)
(br 182
(pk 9 35 0x1b4e7368afd274d38ae2e63369acb625ab2e3106039f18cae79c34eaef806ef97afce25f368da16eec4eddf371aba7ccf9c6a63b2e4456b70d70c84da2bad8bc6aa74954c1652475c5a3a0a7ee151783317a0bbe357aa9c599117c6d51aa71ae3ea7ab2631cb9ee43bb01b88e5c960d318fea729ab85e5617c5063a9f251ad3718aad6e5b2987bd28bbbdae2a73ddd9b642e2fa1d22a0bbe2148a913ee9068d4c60794aecea915df04b0ca40f74a453a2b36db98aa6a78e5c2ea7b78da6dbb3abbe6decc92c6948abe62f9b67e31c6eb7b472ec491161c2e2f7936a61ed2b831bb56a79d6f1aa464acecb6e2d94fd3e48ade13b49b4f98bebe6a34da356c84a7ee315bad32fb714906861e2ed6c8b25bf8f48ad22aa887da1ad4d3e1729538bf241ae45c41b749481ea525a348bea75d954ae79d92c55bb0f3c552bd103fb2e575bbb33dc6ad9291d210a4af222beca34aec62c35552a4a1097d971e10a1cdbb4b24c70dcabaf)
(pk 7 29 0x51176925eb1678a7b322202429f58b0213c954f1fcea52ecc6a031d496455cbb29495b756172d3290bade5715b021f991842d9138a64a570beec75972ef2e3c35638f4591b71ecfc929c8fcf1d11a7ecb29ab23551a1438c62f122ed5cabaf6d)))))
(br 151
(br 113
(pk 7 18 0x3a158c56c5e18aab6cf23cd28a54b93826863305b2ba51fcb215f1079de3273eeeb712c84caad7b6e7c2b53db8c49c42524b20cf8beceb28224bb6ca50618ddf43208cd3e3ec567f5b995ea3ac55f80f2d045e2c8568acc213e2a3aaef)
(br 99
(pk 5 14 0x1094e2aac3f494da4c7d78bffcffac99c8780f552211c10859f1ecb)
(br 117
(pk 8 28 0x11b01ad9ccea4bf590cef807656a99d976a78e5852cef2ce8047b3cb827f8fcc3cffea15645eab3e6650eaee735b0760383bff31a6e1d822fec96fbe66d39a327fd1e4600d38ffe2827dc8799754ff2b389780f3a38e59fb34b77fec87325492fcef7f81aeecdeb2911a954eb7149d3be1d2939e56a99a6549821f9989ff9f98e7b609c76754440d7e0fffcceef52b6d562353c3873e22caad3ba43cfb9d504b7ab52b5425199c56c866760cfff180f6c2dffc5ec3abcd3f9c56e4948b2427ca332df54bb05fff7377d396f7e2df56de659d1c7ff34286ecea92ab8f21)
(pk 8 35 0x148f3969c26494f8fe1d8478a0dbbd042dc8754d455508ac0ccb99ca525165931e29f1f963bf0ea28bb3a4890bacf23e6d90b94b34bc31c4eefa1e6a94997009e6a2d42b4e721b6d250fcb48e40d569c263f8769f24a1c1b77a8a2f4166d581d6c90a1db610e52f5159eea656da3643c0f5dce67978dde7513aad426388d1f5914f9e6784f55b2066715bbc7cc21353aab2cd47b2c87a0ebca60efcb21a7516de5b942c5cf38a9ea41779d6998b3e249a94e79c7e09ed80f8d96f45668859611155c6aacfce9d62d56da8a75308d51e82cbd7a1c29bbb78925e29d928411672ded7a1e53ff))))
(br 101
(br 119
(br 99
(pk 5 13 0x15a81e9f82284aca5696ca13981a1d8c41e06ed58c1f363c1a5047f0f7a407af71)
(br 113
(pk 8 22 0x3f8260c7dc07a6ec3a139baca5b550a1e2288c111fcf346cc7297d4dc1996af8a4f80c13b52eb51a7dc1b8a9b8a6ded932d5cefe8e6c81f941670ccbbad2243434b2831f1b6685af1f374a6eab5b98a06a69e019c71447317bce78d09019fcc52caac25138ae262ba189662b76503cf4a79c40db539b64ae1de281e53e8486b779c39628d56f5b8760780807804069669e25f2f156e432fb6563)
(pk 9 28 0x1453a4bf52ca7ba4523eae0d148383480d24915ff42b714add4337488917fc520c8b614dcf73fd8d4907a3fabd1a031280d0c0d29c503424868b293bfaa1fedd97890690673618fe4584b0d24254dcf33dd8d50b294f1145834d280c07338cb8d91bd7a85348c5cb1baae1c1cc869155c536e6aa2c1b2f119bc68fe2d47f8c20c8b91789ff0690ff6e128276e9c527d1ef76538886593bea50919adead4d506a61bc0618419499f8bc628d11ff9ccc3d93a85c0200c899d4a032cab80d8d48ab7164cee7116d93dd252c677ba22f88342b42466f18c25b77b6af1839f8c746c31e1bf15b28718e460eedc92bdd48a858b50762b42c869df04706965ceb73922cfcb74b631241a1d8be82e951a2bcf92d22c507847f406e21e78aa4638d3125cc75332ba4548a84cb61a452bebc3931286dce2038e2461a09609d63de914ba66e5bbe9fc53574f)))
(br 113
(pk 8 22 0xfa1dbe89c1de583533ebc8c625093f67c1d9e424a9ac5b52cd6407d23e8379c03fb56d783b5219c113faa5dd8c2ca93ce7368ed7cdc2c8492ca1e9ed79e717141a12277175b473192eef18aac0d16134ddafa16185b31addaf7964a8d12ed51ee2b898a295ba858d05c6fc2cbce637a48b67dc7a3f9ccefb894cf90e2653c5c53cc5aa7dc263d009e70ec92823f8945e539d0b471df6be1d061daf75b1a3e6b492419e2bceb7676a79ce7af126e865b459af0d04ab2332989bbc91074ea265a44638757)
(br 117
(pk 7 25 0x29f4e0d2d92ddebf00adc0c16d8de5f4a6848273e250d64d953cfe10d8c039cc6a833fbbe366504eec6e0efbcd3c88d53981b181e433ac35c68a53976f2daa8aacbce6511c39f4bb53ff8453c629a7069e68d1fe636d4181e829125a1d371fc7609d3add5675dfbc6129df1a98e2caec7a8b3dd95372dcfffeef43996cbc4ffc30114fe961fe08eb4f49)
(br 109
(pk 7 23 0x5151b14ba788fe2fa1c461194833ba58ea87f128a58ffcc36594824da631a2f598cf7118bf1e53c46aa0f5481969b1a6e22ec4ff6ee3aa134dd3e86913bac7babe62f9547258c8a3bea68287d794518ccefa63d622fb5e8da1cf71e957c658a22a3d2ceb23f8e2a44877f81f442add949dfa7)
(pk 9 33 0x53631198ebb095371cf5e07ba4f29fa09c44923165d291522aa7138d3ea81a08d57fdd2825bab3e98d22533988d6d2f318c46079e5371f3ac8731e94af2d55551a7dc3b41749e72db2ca601ca39853fa7132fc60106ca79f5ba5053751aab6a94d14a77788c1ae22fdb8aaa74889995563531b2ab785ce67903d4561a44759546a63ba45303caa8345c96bd6f32de53f1c88d427f89fd6a94cf806bf06b5fd64b0980586dabfca464a491ba9fea727c4e889f7100b2ac308e9d76aa1d87baa62ad3d5948a08abd231a98f0cabbe4446495a69f0e622969e1aa8aa26915d2aca851b06d453ff2ca682665142385d4f25c1a1d4a7503cfe0ff4932d0a8d3994fdc74e357d55758058652434dcfba7d7e2ca848f0d29cf4cbaa1ea58194ee673beaa8058e11ba94e26ac9931b32ebcc9e906c3269ed78547f308b201ff48b551b033eec308d4b6559e287515059653c5)))))
(br 91
(br 161
(pk 8 33 0x7d8499745ab500e4fcfe5207a082484becf3b3b1ed3876d91aa7c132f43a8a0ffe821c909842248b335f94f514f4faa2afb04c1230aaa713178368235094f8fe922a9245552d39f73b6d96c1b1af48029fb0d1b30b6d456c8d5f75e3157e8b234fa8d06c3b414dc2539a9ed78fe522f10ba9d7360477f772d25b1fc5f6e11afd9d87682d78cce63f924422f4fb2e453254f30bad76133e9785f4e15894da455bafdabc41c97a8a7553)
(br 166
(pk 8 31 0x56a4790a8412d4c7e92346cce92d155d44c62f6d4a29cb1543d63f81a672a43feaaad6f3c8a57e29e93a7bc1a7ba2c2906d163122f5ba5dea13dd171e5117f643fa7dce6df421509496cf201c7f39a95aaab6da2c5f760444948acad68e0d53e8a8a638bd544f9249d3f508fe6362b545e8f39853466caa9be497e232d89154dd2915576357304afb2ec6998a0d298d53e7913618bd69ab2928a72d9211b0d1e42093fd3842fa2f2b9a3898226c18f5059277cb60d27ce4f9f609d925ce6bb94c5743cdd14d591b1ca4aa16c924b33385d925e17dd8bb21a72de12c95515d1e53e59ba53b1cd)
(pk 8 28 0x1dedb633dccee3d45f45f00ecd2a82dcda3d96c61a31b9d76d7893377589b633ceae2aaad26e070a9e8abbb9ce0d3f80f0695ce6a407aa0306862c722857096c4dd0fcce151e98d06efe226c7a5deaccd120c91596a212a6e8f57188df55c845553d42630ecf26bc77f8c6313c8a9fb8ab9dd14d8aacf21dd148f1190b54033c82552d78867c02da82263509d7240c7250ec60d411208e7c1b04403a0884ee9d59db1aa10996c3d79cdc3d16426d784adab54a5966345a3c0f779d5b20da0b24af8a4f881d56d93d06a124b1a3156a716ccb6ef6287af700848a66e298b3cc0f9b024b60d630267baae29b15a6eefb726e719fcdbf00771e9226dcaa8266cfb1544bc2104a242a888360613713cc071643c29556310fef148bb569ca29c5cc421fbbcc6ab53)))
(br 86
(br 161
(pk 9 27 0x1b63196c86dbd514bac432bc97153807b27157e5b09aa9928b5b804f39e54ea7d08a42a8f4e67d9f70ec86cb24e2dd8a455137526cd4bf6296d9675249362ebb13e189bbea855516dbd7826d51fc4e5b14e4b89e473b714ebc927545aec59a283be3aab8a822f876b71fcbca66aa9c7f33f33ee75d62dcf94227e87166e06f053f5a462a6e9b78d4f6be85cc1fa845ba785c9c633ba6bc47a113b18c9f91c3b011438b1b314f5c4c51ebc96984de4a4ba9d798a9277c75af6a8cd4a174ba8d434ba516abbb18cd7cde9e13f13ee4fa94756c26629e42ee2e950fd1e765549f3cba76ca11df29553ba01d05b68b71bf0c77ee36e538bdd2eb3184d0f6806d43815b90dc47f61a91e9e7063a2dddb51d6fc7a509fd05e492291d85ba78ccf3b8938f2e60117f4f2f0762f1314d389)
(br 127
(pk 5 17 0x1e76ba42ec94fdc1f898d5df35548475339bbc8f826d62954bc79d5cdd51)
(br 171
(pk 8 28 0x148ce9e0c1a7906c750768933e249aadea3596db66adc466d13509e775bbe5727e6d319934f06790bcc6742ce285f04a423750edba4505979a1142592b83557e8172f4890f6cade3546900b0207b0cf252a162c79c4434a95724ec3727f04570d8cad3c9c33dc6ab248af593ce7d1d9d5de2455295f5dedb2bedd785664509522f24b24df7af0ec26e2719f778d798e3c9d563d629568a01cfa455dd04113bea103c3b3c8ae1a48a4ff13c61207a843f2366a4486b7524f89d6cda3535e5170d5c915e42fed48225221abbe48a3e648aeab7037d1dfe2a12456188db5095ddb45522cd521881ad9d00e7fbc3d71043bb949ebc675de719f1b347f58740f7d3dc1a8b6d0d8a5f5165f054dda5123b4d99b7f9a9e753dd16fa56648f6091133c59b)
(pk 9 26 0x11063a6345a7db7b46aef875625e91754f388dd653d5c535353c4c5e3f98c078a62938377936d1a5ddb44fd6248b36225c745e827bbbc5f0b98dd7761d53de729e06bcd0a45008b7603aa8f2a4e9db2bfd18c26d51788caeb1751b203238f4f725d6227bbaac593afbce68206ad87768c779121244c3f55ab2caa847f296da204c78ee698d0339a2d9a79cc73aa84db15a48b356c88d289f397c2923d101a8ff3335ba66c78c72280c9a61bde1df4696386395e23c10d3dd1b185cc0def093a62c610631c0f67019429a4b6c33380fbc03c4512ecd4106b14b6063f3a51a4fddba8f30f5092d522a7fae6c46c756ca7fd2aeda85d76b7b245712a116c12f2df69fa0d20f1aa33cd9d0189655251a66495c0f11fe339adb542ecab7d94d4ac4cec9c538aa798a3f979555745))))
(br 166
(pk 9 33 0x7d5ded1fcf8b978e8757db0cdaf25a642358db471df553696c4ebf62b4706ab948af041f8917ccb9285910f5855238b34260449213c9b7145b27658499c0f68e5531c880dabd1a17b0d220117d2539bbc4eeb50a9976216e94682685231e4dc5e9f29be9f714a45f376c427298e8ae25624614fda4790b14f20d8be65ca42ec939a0b0ddf23d54466e8ab25a73d5ab22813ed6a94d9679478d7142ecec7a5236e28ed384943d624aa8b6b4a45ca1fca348457b4cfb92550b88ccb273cac4a5d48f1491eaff5621dca5362d148f2bd104e68493a016d55a98b225097c243a6a1d6d2ae17f347a2b8bbac24b2c474217635bccb119df1e913c81d104528442fa3bf7cdbed49b55bd44a5f6d32869e5a7862854f1fce6ca2e2cbbd9650ed284ae6a164229f5e5866d2101a907f07228e76f8d817d8d8a356d25207ee633ee9bb346a276d67a161ad30bf1b4fca1a7e8e1d1fc3bd2822739a9f459b)
(pk 8 23 0x4dcfad8622b12b63d32ec33a3c83c3d1e44aaada99bb6d861faec6a4932e130d221302a10ba2d862cb6c2768fba7db62ca2c2efaf39b54c02292736ce63c8951a52a7d38508844bca7c9ffa5de6d22b18a4423ced299781275c4565331adc3feaa2c7a736d538bf0a3879a74d9971794d4fda8a4633a18ca66ea7890c4038866ca5da3c978764567682e37e1e6129cca74b87ea7afcbf9b8595b6a8fe3dda308ea2d4e4253e7653a198d45759d42e21a9c5)))))))
(br 180
(br 166
(br 127
(pk 9 28 0xbe29e5bedb20d367a4ab5206d3c13c79f61763db30aeb3a418b76e391d556594c6a2d99d8fb1d589563cdf6137fcdc3749f2c9bb2e1cbee06b701f5855e926f3ece15e7993946c4b35b81a6eb6f3b70f5bc3647bc8e92897d9e735bcba1a73e4f8984ee9790becb8cbd3c5479850b1b2f2b78e434d962d9a827491a9e4ce15759ef9e0a9e5fe26068f34ece67b85fc578c4775ba47472ab771b6557f97cf267758eb14c715c4ca4bcab6ce48275ddb28b74b2ac31c87e929740c536e3a73551feec27c8d1e39605fe67069e443df71780c4c2c02bb64c107baa94daa6e98d6d042fa9031e76c926b0734faae7ba45e52db6494f294f6c98cb48b776ca67758362719747caea4f71693a037fee65dc59560d8beeb6d9cc180c746b131747f12b8d1d248bc266374782478924723d8c263a670d123142b4ec474133a6e3f84bc596cfb5bbacca16a78e98a2616f553e5d31472739adc19940f6c1df5595484e4ba0a2c341c9384cbb075636de423c57666479ccb793296f14279e1d35ed)
(br 169
(pk 9 25 0x1066e7dc5187a53e6e8c281094617d0d2843f515aace74afcdd4f90282164dc23df834eea2d451b9b036fb9364a3f8d6c5b27de5d07a4cb9dd0358d238c2c50fd1e634ffd30fd55a7751612854b652c5516addc8206670953f7ebb0be498dce320b98dd2da6ef701818698ca45ffa6e9ee9b3a41b249531b3b339e5dd5b0559d984a21a53164de28776ad731458af2e1a4df59ee43d3e2516c3f4f981e912af27300cdc0b7dc775f4b665cf2c930f61a2c87dfaec1fb14fbafd8643c6aa3abb27598a829b4fb08469bd95d9e67b9667dc82ce1184cdd0684ac531fa4e7b50d978c252bd2ab7942ef1b52c5118fe0d47a09905a6160d7e11d371a95ed9d5056719c9b2ce33c5aad13ece011192a1545b2d7eee97e64d982736591467e62d8aba42cba99a4aa5fb7461a2d4cb30afca449f6453c7762d985b532e8b2aa884e48171e2cc91651cc9ee45917d29b9e5229f79f072da8f2a8f996900bba123fafcf208ac5293558a53f457e4baf642546ab6553753e7348a0b008b4b15e72c1c59b68488c1b399542343daa6b)
(br 176
(pk 8 21 0x64ba2eee1c3ccac5977753b36ab482cfe05d1236db1300d49acbb86cebca532eea544ce791e76aad1edb01e7664c23caacaec63584cf726f16b63fd2a06dd156b1169a76538f5109bacb64082436da1a1c94bacce56a128250319fa1a01cf22f5da88c3450cb1a2d95b32285f4290f50954a4f2a2819699f14549162458b55969520d8cb6cc3fe6712a3f9496c321b793643485cf039b)
(br 160
(pk 0 0 0x0)
(br 190
(br 81
(pk 7 21 0x29e4e29f7eb67925c0956c34d5df6308366cd5358a296d5ec7c4721e2f2a82acec99f1042d2a04b6adb27288f0db102cb6038f9073b3eec3339540daf46191d4fb4ca1c93a6ee19c2d5ea0a8baa2bd9fb11ad948792a2e9fa299ea6b796612bf02ca6879f7339e4b60d15c0f3cca6636765b3cb039605b2545d518a391cd8a62a93a45b126f14069f17ed28a5172ebd3572fd)
(br 68
(pk 6 12 0x98d6cbb5228543965858daff57acda621ef3046e5e4aecc915ffc165f02586f0306b6ab336a1)
(br 237
(pk 8 23 0x1b4174d80d23148350e7e603da6593647d257b77185b4b2f3b2ee65cfcd54bba15968f8fcc1489235a6bb9d592acb0caac714978b6daa60bd9665c184bf40d676fb6228ddab14dd139317b332cacb529a6e829f547094ae32ada913e4e0c3be0c4e575884aca15a4951bb93606edc501977172bf49958a339d83f31848e699b4b66b0ae2e0963d140635a547929b14cbb597f40cdde9e43c8342ab20d1a069397752032323ebbf480d51f16a24d7a5dec4bbcd304a6283fa09358a68bd9e79aa55a3d051f17c181794c71f71253cc934d56952086992550592a0665a3ed317c3fecc134307)
(pk 8 27 0x11f032ed5ca783d62a29d22ef1e5f416d4c6915767903717fc9b1fb0c59ba4c643d76fa55a10cb2728466b6d0358a32ab5f8c24e854d323ef219bb853069fe92a381a6e2762a6d96a9f095fbdf14c9bab81e7be264d84c2e57a2c7c25178c97f96a7bee95dc264de29559da6e748a81b9213aee879e5d77670352a3c615a3461e961a6e6dbb89c19771854f13a21381a14f7d51cce915775165c130195d8aa8e914974dd97533927c2ecec834938064e12c7c838a3bff5760315428237d0d914fa09b097d90f54727e9d98c069527c1bc6478c4df5696761514e2e580c077ea24955ddc9f25daac51776107d213977bf7987d985f54ffcc547d44d636e2e52380b82db07))))
(pk 8 25 0x1b511835081ebb458cfcc1a2d84b606a6dd3b250a6d8c57308f9a84c60b13187fe63ab04c5bcfa78b606826399755a7d76399471173682ced34c87a9e83aec0d489b9f79184b3c90ee91cc8c38a358ff0b0997862c106bf58b0c1645a7ca5f586b6c2d553cd557458b6a50ab14d987f48d64132598238327104b6d52bde3618d60eec276a8cd7a6a8b35b7931453d6f245e0b0939948d679ca3089d0f05595e6149cb471914dd9e59f56012c467e08c9f7429496d9dac44e57a3683aacb3619e61bb46d57a035be941c23c1a6df522939b56c3434c246539791af6c17d04f2169b62a2d9259b5576f7))))))
(br 178
(br 136
(br 159
(pk 5 12 0x1aec24327f651656f648174457d7be83497)
(br 81
(pk 7 19 0x18a2e038b14cbeff3681abb88595b05f0b711dfa628451fc1f835c5f5b55453526dc92c5de35aef2cda53858f2567993eaa2bd848f830173e6dfa2a6d67607d62abdcdbde030a80731768354fc406173586b6d43270164e2ed75f769575e05aec6b1e54ac5fe24ff1178a2b3ddc49caa917287735)
(pk 9 24 0x2c98a56ab5af18804c736c5835fe25d8b9232e2ebc89388302d1fa20342c5f02f1403a7c3912ae78cc271155b5f32d96262ab0bed3a82baf7f728b52f9433348f39202db4b3f4b782c7e4e364b2d9eff51633282294bfbade6dd78be491d3aaadfe0253cf27a85e8aae8e8d43f3a95c48a717df6ad097f79f8171fd9816b78179edbd657954fa7d310c5f43fca096e81a026523411bd665624dc2c15b1ce9b5f4aecf3ac5996daca2e2e82d622c8bb92a6ab043da8b1ac9cab062f58ade57069969c643b8584b2e18df43b416175394f011d29ea1353a9b6de6480c05487e8f36cfc5d1e72ccba7eb7ac43f121776abf666d05d114d4e41da6d038b156891f8105c7e24515d58b2c715f923ce79fa2596cc6f19c7e8e89147684f4e5a48635b2425f6c4facb22cb38a3c9253ed79938ac09ba3a915c72e7e728e15eca9f2b8d497a77106c8fecccb923cb28902cc73586b3a71faf7)))
(br 151
(pk 8 21 0x29c53e551172db88e89fb2d38cb4e72aa328b85f5becccf2c8d4e5047f6bc7dbb3438aa596781e164168703dd65e98ca62632e8793f65164070b23f8792782417666479b10ca4a578d487d14fdaf20e2863f147db37605d76f3944b0e42d3f02c5d954e43d4482b6cb90e15e50fe0c11ce42c4f68acd394e2e1cac44d7652951ff4e391d4fc9546c596c91a10f2ccb067f81e7f0194aef4e5394e7fb4ca7131867e3a2443cbb165976a88be12e9c95553689db)
(pk 8 23 0x16283d62c42e88b74e6394eff28ed8b00fad8b36058e48d93bbcb68f4b11bda2c80e6d4dbbc4c132b20dfc49b631c41bd0e83452c5d6aa096af2d2e2635590fa76d51504599b9b4a33792156ff8b227e79134e19e255150cfa729de449540704c15c5da06c177d098ab24875938803ffa4825f3cab4ef328a2f53b254c01c2ac978c23b69646231d3f4e65ac5a2d2e9f037984ea09c56bba61e099479c64e3164624b12f3eb498a2b6e8a722841cb56d239917ee7f4fdf894e5a4c28b71578aaced8a4d3da9f9b6b261056ad228eff18d8f1d3bdc8b648574e86723ca9c27ff2d2531b69dd6432d27b9ba17c50e788ffda4f73cbac9518a591646a45d914ffe132d2cb164970c437b79453b2b309d)))
(br 182
(br 136
(br 113
(pk 8 22 0x3eaa8fcc3729f94e28679c57cfc3553ca6cb492acac3bc1019c84ef7d94d2512dc464b267e79456cb16699c6a22d8d595bb5643929f9f98fccb6fb00a09958e8695db69d780c62cfcd74eb1fc0c6232f76cb068c9387f0b2bb063aabc307651e2c0119eba31ab9df069e45da7e580aaeebd04f3efb0eff56f0d415c30eeaeab2c89c6647f55baf29869f8ffb31d25d298ead3167eb2afd596194994647f75b0c1788ab4ca56f5b06945e45d8b94f5e1f87f1d8b8718bc496bf65219f4eb0c49172de2c8ba34cad197ca85df50faf36a1a35d9)
(pk 8 24 0x14d4ca4272cecbfdb502cbc027d85aaecd7c3a2cc53a24aa9af7b9b2d7db99e45aa8bcba52cb64a1e9c528b365747f191ca1d9344d929c2e5314b5e5393b2f64a77b904e8f78b0b191fd0eae5387554ba197a77be196e67e63b38c92c3a9dd6a2d9351ee23eab4ec70aa0c062eb2f65e30fcd95eb2fe6e531ac17a27d6297877322d94f2465c957b8aa2554d8e8b3a592820162a2d7ea274cb8728e1ca3813e8edf62f8aac74e3439759615411ad38c7f7b305b63974174f15e6380f0d372ea916cd631ce865d4c12484a3b1dd995d4f55ddd592e9fd0e53c0b3250fd5ea51a50e495f8c96e7ffa3fcff162d8689))
(br 151
(pk 8 25 0xbbd7807a7514921511d3f4a3b643f2d984745b2594e3a5b4fc8794d459faf4a38581b514595f9c10e8174714a23a5e09d6eca3aaaa4e27f0d7a9859afb75dade5bdb09d6c56c315216ec3f35f4ecd7da6a73090cac89cfe53c17580edc6bedd2c7475ad87f01c5b658bc16430fedf885b8ba1f2cac93b8b6a5d1d520ab1a9f9644fd6f28310945475950b8a31b6dc43f65389d29cfeeb4dc4c432910c9c7f5b8e85b63a9d59e22498c4ecf61b8ebce279ca6bd37130ab86078fb514fccf9db265f14e7696e1fa6e82310ffd989c16418538898b7453ce8738a490a4ba712bb69f8e89)
(br 201
(pk 8 24 0x8e578f3454d33df5bcb4f5a14d7936122f1fdb7284cae3ca1a5c5a6accb167b83f31868af70f068c4965b1794db43f0675d16d5957e70a156d676a22f0fd8aaf504974e32d8b62575f123d22a37371d1385b630cb637d41eb653e9d1787ce2b2451d3ed37317880ffd164b152483471c5413ca2d4ecb6af407088c28fb5f3ebcb61fa6ebf357a2b48a058ebc8bdc4f7b7bf076fdfe3ef8a35f7e352bd44a63a0c06ca9545a450eb2c11380bb74db02da531d7fb140386806276336a957a8ee9c6af504d7bae8a4db297d3726e067f4b9812fcf9b145e59a6e329dda3fbfd45e764ebe9)
(br 161
(pk 8 24 0xbf2ddb986ab73e1a56f2d9255eb78ccb1316ccbeb4a8b332a57d5a03865ff9ff116559e194adba71bc77cd04a296d2452a65b8ffbb95e8545b249732f184d04fe195bed178f7cff3f9ee82313ffad96633ef4ee90549b6d3d63ecf7159242b3f94f145ffd3a1925c7dafc19a712e169b7d3e9dab43b229fe7f27ef6218ad8165b537493f2a87e795fbf9ed0fe4a9494df4b615e22d8c84dc5567bb5f6e75bf995e755ba457131c57bcba43607f368b07e33b416da9b2cb8cbd14da7f2fc8dbc87e24159c65891c15ddce9ef86723aca58cd7a545bebe8a6dc51798b4e3a6d1335ec700e00f92135915e85db)
(pk 9 24 0x223fea76062b7d00e9bff712d295654e21b6d0c3ca4f7c63ff765dd12ac967be32fc528e313eedb514db690d162a11e6d8affa6e1faedb41b184addfac35e9b1fc55771b01a22f533a6e2fed9b745b5954a3993fc7f2fb516453fd762912a2a294d22a6db5e43f8c60d3753d1e310c4e5450fd956d01bdca62611e7fe20d98c1ff58c45f7229dd25d567ba2d6cdb67be90f67606f45b887eca94caca2e51c7fc7ecb6868e82380708e11fad38d1b3dc59c50ef17f9c875243b37074e4627d9feb6b75f9811ce54859daa291b676da7be122f790c59d9fef25b057ae8d35fc4928232c571485bf307e496bdfee2caa8a9477665b4380e8b07e674c8da11c039d6542eff6d9c9b47524bbdb8914e9f60a8eade6e415b5f9e34da4b325c5fe0c3c79612bcb954862a43d22f582b37245b73df3c3a8b655594fd6e8884afa5b6d85dffb2410d0cb5fa2a33b7a9eeb1310625bbbf5db8eb154b01cfc0a8901d920325cb64b75ed00d8af591d3701a6e78cc4e82a7548aced3f4dc9c5963bf)))))
(br 66
(pk 0 0 0x0)
(br 190
(br 136
(br 81
(pk 7 21 0x53c27fa069f5db68bd4e7d5524a8977fe29573eb28ef480cba1a7d82ca7becb3c8d64eab4c6a34a49506a9c2e2fbff141f974ae0d751563c3cd4859c5254e9164198b94232f996ba388365c06c51d94bfb19f079aa93ad8b61a09545e4ca77c7adea2b12abfb9245f578da45f2b4a73a1182abba3e4909e9d834f2bf444b6723aef82162220c95649541baf)
(br 237
(pk 9 25 0x2c57e016076a16a4a8eb2d74ea5332d38c8bf521629fa0582fa9656d5d5bda38b7762d9643774bc8a1639f24969d128b285f0b550e54e2e97c255c5d13bc96525030fdd2fa490197c370092a6db109caf12a73e97992ea6d57198700c2c64eae947a08eaa386803fab15383769962c858bb9205b6e502df4aa5fc51bed94955386ebac9439247d1f9d099555051e63ebc6d5d649b50e1a6ef17c754e5a6178de6d495bcc90127dd46a65819d56f5b9972b8d49225040b1815d3c891aa8ded1d9282fee4923016c95dd785f1f9b46e1aaa995928218ef224e92c85d12d7e5a8d086548c2e3fb30b79e1ade401ca7dc56bc1caafeaa996fcc5da5815100c491a5114e7ba872cb4e7d570bb9e06c0afc062e08a2cbb311ada5442c510b64c78a45b5bc9282ca25d2c56bcae0b85a3c3bf6b20bc195c4bb6a931a9d94077e5b329e4025317d051ed795f926bddff42ae53580274ca50a90356c4b2e31bc2cdd7d018b37912656ebd1e538dcfbdeb78072f3f3)
(pk 8 26 0x1de91e4c9d5940b8f2ba494951f55beed0306964952ee9dfe509795c1d20617a25310b43d16ac51c75046b656869a84e9055e46211aab6a0147c35ddca10335da3eaebfcaaa141c9ecc79125f356a05d74f2cb4117e4a9d765700ade3cade06355d89525a66d3e6960a72835fe3257872a82c9657ccd2034aa624b63843fd1186495031ad969eb71569cecdd4550da2d4a6495d88f0b5718c36522f092bcbe0fcc967ed32013caed56ac49506a3f0e6d4b67e6757f8235d0b2a816db942e8597c5e19553c6bece8b51719f45ab68545eff2ad39b58e39c529cca87daad4a4a67558924ae650b5da3c73af)))
(br 86
(br 81
(pk 7 23 0x209f714951fccd72897e91275e6513b5110c9c4ab25b45cb71492e3aca0d29bbfea6c02a2c56312a06ced9e5748a13b01cdb02a211aa9969ccb926562d536b14b5140329cf5f95e3e6a28b996de7cc52a9adc48f3c2d92124377a6e5f9d6d3882e6c06cbaf32d3e5e89167ec49fbf32fd2e33c1c127c35440a8351c5314ae123a951afcb6e512a9ad97)
(br 104
(pk 5 11 0x64a9073d62015392c16c318d2e8fcd761f7451732aa8ba6b)
(br 167
(pk 6 13 0x8517c04b1fbf0197f3ff4a113238b6299f2547534906a3847bf323653e45b73ffee5a99f51c972fcac275b62a3d0475847dcb231)
(pk 9 26 0x2923e5b235dd4f62df8462e6d0b9ac52358189d9769f1332a5fb1924956294dde57fd0c8593eefcc4fadaad7777b14952bc86bf309d85d4416a5f824d6df64a987aecbff1997f41543c8fd8b2e2910f78df4c73eef25d8a359c57ef7d7e601dfa07fc034e76e92b2c52b39d8573e3c73fd20d8954d2bfca51cb437b149515b3b11ab2df62c859cf29f96d324a15455082bca3adfa6692feee21b2e2a6e4ff79246b2f83ed59caa116463c5c77e6118b19fcbd23f300efc6b8201df904820e7c5b43c35958a77d86b2c8aa4306f285e84c96bb8b27befb6265cec30cf9952e03bf1af1462d5a6716cfb4f8a6cb629bbbc43bf3411acbe2a99eb115cff4e7e629f28b64dcfa545dd6ce93655c50b74e6b0ac2de55ba5448250f3fccb8b920ad6e9156d8a7bec9bf0269b4d56dfaee2a9b78d0aab13b3d7e6ced76b70667b2ac49fc690d425910caa0643d623a57e98d8c42566c196d3a9ad452badc161f9a6c7d8b72169eb6272180ba7dddbec87b8df8652e60416962d98c952bc4e9fcaa2a40cdb8fb8addca7b185c974d32589dc495414f8aacaba4312a6b51791e479cbf43c98f2e7608617957e3ec951645ebbca66d35e285667a8b167d371de9947))))
(pk 9 27 0x26f2ffccb8a063e667d1a576d4cf63aed6f008bc231328688cf31cfc382ccfa98cf0ba713ea7cf51551d21e8a54ad1205f13cf93f7f1ac73ccf6320dbc753725d846c9f56fcb0662b64acf3338eb7db890fbf0d9073e32a289c81025df6ced6cdf77e37de5251c2db29a60667ed51bb806c5cf53b02bb30f514878489c7deefc40be7b152a514a62c8bc3f0947869b4702de72eaed0e67cd90d3b4bfb7ab53fd9669fd12ae271bf6fb676faae7d2d9dac9364ddf8bc255625427293e2760b01ec9969caaa2a88e8069f09a69b3b53f3c9bca21ef265a28f2248cca3a1fe9a41df83f9a69627f3c572aa943a6c24c63672efb32d149a6951d65c8d08dffb6a24627914ec8b796535104a5833c51bda2f33db4ebc6de33e2db3f14da2e11a26a29ac3fe7c2ebb06cbe2452affbeaec241b516542edaf206d4716c6bbb865377e33bbba6ca2c8acaaad4a51c35848620b7948a4aa7f29775f9760b3201990c8933bbcdd5b08e8b523c348dc8a5d89826aedad94d8272e78a128651db56ca36b15fa8a4a3aaa915968f0641835de9b956c2b11d9b6d24afa4db2d1417c323e453672a1339a63629d5867bb84ca692d88959b85875b4da64d7afb7)))
(br 136
(pk 8 28 0x55a790a9e632552bc0b293a33c2f14573118692b7da45410b47aadb605868ca847688ee8c836dc04b8a170b07ef2a11acc33a3ca982e6a0b995d83f52ab2e977934e0ec7aafa48f9fc9f793ee315382d9e165e716c34aa4ec092e55b770ace9477d9b582bb1e7ef28c59f41bd21dcc75612c9c043b33f965920b5583545ab8be9551664fa325dbf22d4f3be0db89e479fa554a3a4a535bc3f31cb3f36c877618e42d767d57e2972e875db4731c276a12aadc7556a769e3068feda7fa0997104a4e630360d7984ee2b7a12dcd6588f32755a912dfe3f80896337e1978ca4e89)
(pk 9 24 0x1de7f14c2d2250d09a54f7c3f958365bf1ff0953f93757e7bc6271e4915b67f5fa71a1cf75dc03b651130bc6ab0ac9cc432f31e78a8251574355c4ada62f4dbc67f23d548f0d96ee29b7912f24cf1fe9c552b2df4738965b47148a4b635e6fcbfc509dc57e2f15a8a258ac115e095e4b73c84cfea72de8457a297e795bec99f923ccd8da0de78adc7172e7c5dcc4ae9f31464ce9166ce97e9f2dd8d1767ce24eab3dffcbbe545bcfed02c9c79e00edae2635bdf9ee721e73cfe67d38e36ebba08ffbf272556c27f18f2a633e7c1b798c78a0fb0acd9d515219218d90ba22341509c16873dcc2566215e2831da261380e13d65450c9d18a721b0ad2a2548624abe20ad47d77778bd192d8e836f31b41672058a82a771a1c87f43411658d3a9e41b00eaf02ce264264a98c7576ab0926ea6dc3129193cc4ec536f4777aa9ac2df1e9)))))))
(br 204
(br 136
(br 178
(br 159
(pk 6 16 0x29c2ca242752b94eb68b2dc0cbe05ebca396b7817f4312d819668b138914e64eeb65f442ab4af479fca7c90df7760cb69f6767b817b2ab3a8d45bb71eb27340b0ff3ea73cb5e5b53)
(br 165
(pk 8 25 0x35b3d373dde32cc56da94c0655c91ce3a9b876c5610bc8491ecccf636c904c60632cd0ec57398b364aaea489546ab166b24731e179af55629e7ca03cb0fe3558ea45f6bcd7c5876c53dcd92167dd98a57558c71ff68843b3d0bc0bece2884ba7965bb30b043b4a6b762f78ba791e9d442538ff163ab7058906e033fad32a80e087f4917d1ec52ecd57155b69df5350adc7a4232ed523b88242c5079aa64c96d3ec5a6aeea298ecbb00a093721cd15cbbda55a20315f8a1d94d9ea21cebc629793b34d9a0b2c2c791fcea2597)
(pk 9 26 0x1fefaca53a4562a39ed9669373c8f4482a9f7d30b295ade18e27d49f62b5eb33fc4dce5f51eb7bbe5e2aff30ab3764b2cd67f3da8c75326e120247c7afaf52d9fc297dcb5bd3718ffe4fec90992151d00e1ba155565a7298b155da4dc27615b175afb784fea649fc27211ef9a6d0bc84646b1d0101e5b2e3554225458a3fb5e31c24428f04e5ade559fcabc6f6bc73adc6e0c06b336e5a825b76a3d44c29f4f53fd9b35aa32e927ae58e99b3e32ab51216505ed790bea4bfe64ece542cf5389fb9872d55632558cb9cbbfa9f2bd9769fdcaf3dd22a88ca6e1605884647596d7b8b3d4ea17d334a6cfda6cd3b3eada45196420119062b4da09f683668c80c2dc3d976a2851fc50efcfb71a927c9c3755fc4016d23ae2a3af1967e7183bb9d8e39f878c8c5578ad44cbaf4e330bdcca327b966d5cecbdd29f185ff4d95166a9d9456aa8aa151feaa5f15b2d766bc8421011ee15ca2ac8a7a65bea8b194e573a925957679cc3c3b12584c09d131613e70b50b3c0201d945705b5e01a7659af2aed32dd98df45c6e94c275bef)))
(br 182
(pk 9 28 0x14bbed9da3be2eb7be9e32f7f32489c1b15b24eea088465a0ed158efaab16a0c839d9d4a789197b421fa4165cf3a3cae743a011795645062c321b70eeaaaddfe1fb24422b0b8bcead1c5f24b5e82eb1d3596edab601c136e29ee0d615a79fb9b6de2a8580d6632e57966b79ee7becf25522adc0384ac22be7602aaa17f4a6f50cbcdca6b7b3b00e5933b411236aff1416d784e18251979b9669143e62544912f17427e877b7b0cf7213d56e12092cadf115d8aab1795456289393ef7f1abf28c8abb9f4eb69ebc504bf62d88a79f5b149894ef70c674c8a4b6262c35a9d2518e7a6767cc038c66417062f91e0bd3e289263e19b4e8aa2f36b1e48a47cc482484512f164aa636bc2162abc57b666bc42533cac4a70c7733cc922a376299acbb3a2ae48038d63a07b4213caec4b2e3173db4c513b2ec368fa455387e6de2c967612b335e5d24b0de317d8a07e0d92eba723c8491822c8c710a089ecc48a750a638b43)
(br 214
(pk 4 14 0xc20c24b67ddb57691505922c939ceb165)
(br 190
(pk 9 28 0x710bc9fe2daefa9c259d8b19f044c7096bc1fd58a97e4200cc5577e7dc95538b30a5fc126999d9ee0cc8cb3dab42fe6ea4b3ca325df2ee9f21a11ea4b9ee0cb33df5d9f74155ab1652554e2c8f44a193048e129ee3df199ac51ea98333e316bcdd3aaeea70baec3dccc1653584a9920f8d9576742118aec025351414f8be4526ebec1b2daf0084b2afd4f29b2e378d03b3b27c844b510accbf32cf9ac2c78cfdd28e2c92a81cb39a628cfdeac9a5569b30b9ef938da1247178d6d789c62d41bfc7be82c23a2ea3c4f8a30bdcc527c1ecaff8aad02d93e3ef02aaa1db6aed9213afc64167bb65924210a3d4ec955b69186b298ba4533f29762411efddebb3ddb227366ab562cb04358ebbf3b0c86609650c7792a61e2167681e04548a14a9d0e92acaab4f7f642c895e33ee77988efbf4f823df948633ecedaf0a858d6f183194b2e708e4b89db2c648b56bb5b)
(pk 8 27 0x19da3699e2599b33b3ab43ecc40f5d8596301a95178ca6cd3dd56df96c2a551936b8e359273b3cdae29a6b10963e39eacc6ca398c6259bc67bcf93ec6d392a712547b99ef1c4cb1a524abc6a73a53c62c52de453d388ebc6311e8112549d84da5384bbcf7428c5b418f44ae291f58fd0025552127b8f544935663190ef4fdc9c1b15568c464f71ebc629c332cee6ccf7cdb429f7d2100d3e701ee378c2c1921059d04b6924aeb11951cf8b11f9f191d5bac4fe0902d1e42791254f532afbc2b479ee7be2f40e8b488b2153203cd22d9a4e5d8fe63254f75f8f5fefab719589d472ae55649de57a7db)))))
(br 176
(br 178
(pk 8 25 0xd6a7e2af2540d9dbd4bb4dc9a4c655ab1c3c7debd9d98f54552c4fed5ab465791cebbcf26ffe9f245060afd29a977853fa432115c561fc18bd3e4a8ebbc2ec23127eeb7984f721e9b094f8fe2119214fb5b0fa64d62f7dd52984eecd9755132f69fe214fbea847e552b8c7366a9c82c1fc543bb16bcda9b1735e552bc256acb62add063370c5eecb29e507f10dd8eecec163a8ab28c53e0196c49c87f2d8c4a6e69fa1c8993eaaa2d795c2e5f3540c957aa14f2211fe3c0bd58420c86ef2dc8bb61dd36643d37fe43cd)
(pk 9 24 0x1a54ee1e2f92a0d8bfd7bbe01c3f36c84078437e6b0c47618c846417d7dd8cec1a9969b3b09556aec8f214a387e01ead9e5fb2a183ddb5f8a99c30fff5fc580bedff9e4e71ac256794cf96c211ac2a884675e1f8f45f3c84d718767d79c079d95c794cb9e5884ac26cadf100731b6c53312d88ded908049f1b91bbb16d3e26653b228b6358f3765dc5433b43f822f10c7543d2555601d9db3c35b1a84747f0a8ec49207e33e7fc5916d542aad1887f5b0943f6d4ffa11e77953c766c4f8a94c165b572a853cf5c4fe860ed228543ab77e4280efc6462671fc861dfcf1af88f4a6558a8ff8b5fc8aa42ee84a18f8515a51db23d3693fc556cd4590d7e3d03dbee361536cc235b890c9b8b5d8f7f5423fa8f24ddcff338f486069b45afc93de15b7daec92a1188fc6adda2ca6a21f8be4521f5))
(br 86
(br 151
(pk 8 20 0x14d97144d042e2aff80be39e1d5b14d9cc52f40985dfade717fd102d485e8a67e9cef3f85513d799a6210f2f11edd0b54af58922aa13b04dcd448286d78d5731dbb28b5e0ecf2e7b64fb8b384373ca3282dccfe20aec77d9e0f55e36533d54878b2a2a1eb01675a1aef78745d619ead9bbc7f63905cc16218b9b5db25cc9b65f98377aecaaa26731da46c2edf81e13b5273189058679d768621ec9c4fe29f7e75508be079e71887f43232099e26316a955427549023ff3fb2ed89)
(pk 9 35 0x48bd6c947a6ec699c038b2758af101f7836ab42757ac5047a0ef5423894622acb0950ada524baad3e55508490f3c9ee1df850ed4f758e821cfdc879f7c4bbff30943d7107ea4788f31eb5a61d97a0ad3b2221b1dd4280e758b28f15ad8408aac424878c4b68f97c07e33ac2917facf939ea2c8f43b00e313c8bdb2010066e450f487ebc7a808b25b08e2485e22b6682a7609d675f9715cf486822fb35af334c59c32c6877ac43e29f6bc77c073c61977c5501dd683b42508e0cc516403b3b4e300f8aee738bc594336aa87a1b1566e270220682643aea9f154063a3dcb9145482dac55bd527c62946bdfac18bd371f6e3df7e289654cdad566ed80c1dc5b98bf3bea77153d3e6cc3bfcc2513aac5a62a24e2bc6e6aa62a7cebe275b5e81d8a2cbcb9f744462239bd08bf3a182177bfd7a7c4e735f99e9f54c096fc553aea6bd3e677166bd54251ce749f5a47a313a89d83b5fa7c1b095563145ad9b5dd2ec55e322905af291eb0c01c595fcdd92131d74e6e9e75da0bf994f1536411286178f34e275f92e5b196bf6f285922db72b0dde3d1e50cae71123a316d92e7f))
(br 46
(pk 9 24 0xe2cd364236dc7b72f54f77fa89b4c96c2135448c96f854fa88e7fe7f97a6fc41356658d55be2775e355b4e10a7c754e466d06ce6266b0a6e3aaab4dc95389d4fa5c3598a2c733155473d783fd9a43f306d11473854118a6ca6715b5fe53fc6442ab474cbb28b4795d36313f86b16c1676849ad4ec73889a6ccb985161578937b67c5b36aaa080486bb57104d6461cf7e79dffe322c6cf554ebf20503836f1aad1fd04479407a9f44dacaa62953c6b2998e7835a0863c6eaa3c631adef95fad367585a69a718ee0ad3bc2b44236754b77e6765b78fd4d65df14da9f398a5e5fb39d6970615badaa2117a9eab43f07e88a555dc7755aa78845e6b324a8947f533c1652d578d56947eb4e33aead9f32c30f1d53a3f65eecc6ef17911555569dd33eace2264a8a5d98978d1e7f992ba6d7e6e6122afc55730ef3c3f10b145f8d1d8b32dd62d82c4a08112f3fd7e2621cd8d51dc2cf3aec3b62a9e734fe7e508c32c55fe51efffa7ee674a3a2ce33e67fa84884f4214f8b2120b1e8e92e914b61aeacfe2a14ee6d97f954564bafd3e093676ea99cd6a2571ea6c73cad799645db)
(pk 8 24 0x80d1bd7bbd76e61d92e4feaa0848a62601cf0050c01088079f8a71219e98a3d0f54fa9d6ce032178a636bd04073e9c61d8ee0669c53dcf158e8bccfa166df81127d8bd69c6579cca6a20bf3e73654dd9ab7f119f174e75890e7429f8209668195e7345be8bd56cf29a88ece245e5006fd77afff0229b62b5e03d521284630b0933a095ec51b21623210742d42b6039f16d437e71ca4fd58b79d59e1711bb31cd5e162155aab5da0996f553a8b5eaba1ff17742d78be9f62a89ce2f10c85aab109f59ac06ab10a7caeff1652296c2155b09fc108e665febf04d59549735a7cce8f7d2ba6daa3d65db)))))
(br 166
(br 153
(pk 9 21 0x59da6adda8aa27521e8f1a948556a8344e58bafbce73dc4d5c3aa856f510689cd80c4fed4b8b94515d4e16d55df6c6d85c2d36a73d12e825091d6f08fd6a2ef28b771d6ae26bb04d3f552de13494a69ffc0652a16580d765255a764a6c3ddaa28e73a509f71648abb2ee9d424231bce93e72eeee4b86e5529fb581628fb517e80beb64a6d3731769b57dbd4c53ecd98474dceb073e1e6840cf70bbea6eb14ba8a75a9cf26d4eef6a9225dda1364be82c74ee3acdf62ea76763ba9ea289d6c0c7a0b844170d01f783bda6066ae2948be7564a8a9b8b0ae2e9a67be73b154ea7a0847060bb082ef7676bbe6808a9c1ab69fa44a6da948188e45b9c84a729eaa2102f694f7b8f74fea9e447e697d6f27e6f6c39d6d3e7dd9a57a0bace9b4239d2866c07926abc9d4be73e1cfb61a4a1cf3155caa67d14790b7ffdd9)
(pk 9 24 0x27e6b3dceaa2954256cc6ff214da66c15b521eb1c83f452272f82e1a0f38bed7d39e7c5b4f8344c1ad6c0c64843cf962c72daa2f11cf72aecb37ac2118c0c062655eb4dc5e35a0f780603fa5089a4bb46b6aa3c52ea03774c77f8bc2f8a19d85df33663240b542a03c22638b66b70f0e74dadec90f7973a5a65dc91da9b3965aee8b144dec93987fea40b1a6533fc13ed2ae29dcdb42294fa8e78ffc5ef32cc5daef2151271cffe394d9d58af551a136d5470854ddecf4f96c1816c528484b69f2fa8a36484e73dd636e034fdcec5816318bdf49f5b2a8850abf0378c4e33162d8344e853df08ffe3d17f5a0c8a5391e15e8963b5ce032be9c345f62a29c354c3e86dbc8a4dcf8bba785245254220a9aca22daeeb7da53e9c3597b6a9f16c196e63bdc19b71280e452104e1abf3dc5e9fcddb))
(br 151
(pk 8 22 0x165aa031c9920cf872163a1cf78031ded19478be52866da70cb545be2798c5d6efac94f5671a2843d5356fc63af0c83f21c2a097fd613e68274474959f75a7edabfc028fafc5e3a43e26da738d1423d59afef15354437a8bd32efc91aa2db5e3133b5453d7245f77ed8160589db86384c8732fb6fdde3ce7e47a1aacee84fb6a70776e2439cc83d769911c5475056c131e0b55b545bb73c6d501cff2f2dd0c84779ef9da0b1474ead79af629910b65fe170176fb6ab2dcc403a7f77)
(br 159
(pk 5 15 0x53f6fa81a7e30d77631310a5465f421bb4f95fd4aaa2ff9fe5f6bedcf3)
(pk 9 32 0xb742c596eef411382bc739f3e25422d547c0c4fc41f908bd77f5146dd8c85c513f6e7a057d4f52c4662f3d9b5627f3d04bd1376e5b62b34c4b13562de66a859c503ca5fe13588f4163128aab0d4511a7b837d205d50b0db531e592acec72312aaac555a9f5d51f0bb256f3fd64fa15d21fcfc743210f6d0672c1b78d6c7ae1e6e989efd60946218f7dba09d7c473addc76a2b02a2b13a856c7d89f9f976483487e59d47ae1ee2556291c77178128fde55313dfac97713d4bce456c570f3cc03c7c6377911da79b15dd3eb8a09d27ccece8368242ba922f121ee1ed1c1d916dcf3d505cf74fb3b10b88e8c63ada245395b9ea8a43fe831391380eecdc3d8a79ec9626bcebbd6eff3cc42e1f167d6aaac4e82325b3d7878b60b23432cc7f5865515eb32d04f475bbc4aab3dd9d836da134dc0edc0632ebe24fc5e798a5b15aad4dd6e42cfcfc411d5584bea79a7eb771cdbf00323f5a6ef5178f56f7e75e29eb5642a5d44a6094e8cb239e6be711475594d459a3a4ba7e01c953ba855dcc5d2111bf64f5947559a57adccf774d57dc7a42baeac914ecfb081d1e9cb5ef1b659a6bfad3f3cc6413b777df8e7bbaa388516c543)))))))
(br 180
(br 78
(br 158
(pk 7 22 0x14e0d567b93612bc31f7d6d1ca8a174b94ef253b5db4d61fd1f1216cd63f80751525521ac259daec7f27e03acc1fb854ec587628be01d45558484df4565b4a96679218e46b6111fe12ac585552c335f15c23f8e6dc521f8d6e162df8a50f07e390cf87a4cfc9)
(br 166
(br 112
(br 93
(pk 8 31 0x9cdcfe4dead2cceb6cf74d87187ceca32ab25dd64feb43a82f22ee0d3eebb7036eb5dcb41ff649c579acf34281b1ad2ce7fac24b675e50d6657e0311c64e9e5487f0e9846b444af11ca42bf5cdd441b3dca39d9f782599449cf22d42f8cdb65a7d7e83b49f1fec4da3f8a7ad56b73ac9d0a8780d8fe951396c74fb1b544fbd63fc5c9fbbac25596f2d4879e60db63ccb65a49cf285588fbe90af4f84e062a2db66086d37169e93a4641b5980c2a3e735f6925c70ecf5ac4e916c367d93e8f85a7)
(br 201
(pk 8 21 0xff58a8db96e3f413e8b4aac3eb4784c9fed047a259b292a0d74bb33dd07168d68d9557470d15bbaf2b43f8d3208fe0fdd9a896635a36d92f8a71e1a647e5174b412f2744ab2ba57eeb3acb31fd74ebfe6035b0910aeb5d0d45e7944f235b5c23837e9054ca27f07f1b28ec8b45dda4fc7255a1175d6b751a531ff3c068b169d0af0d0b44e13558365e933c69a3d2762086dae5791f86eb6783691556277be139f32b226fa0ceb9b8ff6186d9e8f3f82706daf18909cfb365e64f84eb679c588f3ad74a9d28bb115e3e687944b6d3)
(br 39
(pk 8 24 0x9471de1e4b928ebbf59d6b37f8fb42b6aeac595b6215762c2635872b12d28db6d0f0a4ea545a764d71aca6df61c657098fe2e8ff44e17ff48cbc1656cd39636e1c33fb48e8fb41c5886a3643f3db24a80edc0685414b81b1d0996f6b290abf7034dc975bc5fd03a0dd121e3f9e51b5d51a52bf038d753f1d39653ea54aa51b71762cffa71aca206ff17d1b1756c8d9f653177685da39f982f7afe81b2d0bbd6caf258db8973f9d6a57f9e1e68ec84e228f)
(br 48
(pk 7 27 0x4a3951e08947e9151960e3648a06f30550f2a8497cf62ba069f65881cfc8221e2a531c82a3f291f6cbb40c9a49732e3fae98784902135dcee8150dd59ee359e69ba9d9f71f6b1fbe58c58baeb4a89b9449ec475d6a35069c0364e9b9d62a75d885e9f6bad94fc9526e748e289d13836a8e239e63ec976d294dd5e8f)
(br 30
(pk 7 21 0x3271fc1a3ed42392669cf33f856e2e968bd169ca4fe4533f6a144281ba75d824115e7e743fd1a04b440d04abcf1ca6e9b51a3a5b33f5d421768b3ffca743c5d1320b3f6f48128bd08fb531b5c950e316a36c32baeb9a7ad45)
(br 228
(pk 8 26 0x7d9f94c5a3ec4e238eb8417e8954723ed74a5949fc8a57bd617ff49f9d5d3dd076cbeeab257c132b5161c65557aa77d4fd6ed9708ffb43a13f08d6d948a7f7dd24ab2fbe7bb5a79174be59d157a5781b62a35d6514b7045d2d0d9d670d16b434c2635b6b2db2b71c954a6842f94ed05b29f2bc0c7dd394eaf569291374a384b041a5a4aaaf47d8b5b28df595eac6dc58a5db34819ff3c858f)
(pk 9 31 0xa2277dd61a3612570fd561b2aa7e790ec1d957e35b6651cb1cf2aedc1d5b38473f487add56b10e30feff58bc95434d9e21f5ea1482fb8fa766e4fa540d275a4a2397fadd4803271e75b434a9d904b6ab2a8940dc596728e70cdd6ecbb49fa5cbe7709bec54a3ae358b6af1761a4e18516f2c5a7285dcf0fd62ca1b1d0ec1018bb455e9c0dc7817dc2cb84f7e12552cd864d2b15d21e99a45a8db696cabdeb51406e0a0e51e10d33cd3751a851c81bda70f8b8cae5533d493f4d22d3229455eb129ffc3fdb8a7ad1e1ff3485d414fdd2074e7486c1a678945d03570ea9082bbe7aea8bd62ad040c533b28ea1296509ed0ff6e1fe3c829bb0cb358b2e351a3fa2d454b874821b01ab8a7fcaa4fe6e4ba3d6eeb0ff9a414716edd07774ae8d617a7293c8bb947f2de4529e6e1fcabb45b3a17fac7de3cfb)))))))
(br 116
(pk 8 26 0x970b7acdf65fa70942892aabe75dba504bb3f8fb5d30e8de11f0d41514bec5429547f1ca857602412ba6cf761a2c93b6cba47eb78bbf4132511eff2bf9f4eb793e3f5084955f47d869ba4d4c31fd6f62869ed30c6b1fc3f03ecc508d40d3cc252bd16922e808ca6c018f2a87e5f24a1fa15d98d63fd894f72e616da2b4cca0d0921e827470fc35a76e35aba4f96d8abb97c47f0cfe1ac15a695)
(pk 9 22 0x36d8faecaa8a52429ac353921e6b9d6c94696e6aca9778fb64d7822493b063eb8c7ebff1d41c041aeb98f4e0d4734e9b21f4435095381b442fab94ea29268fd9e78c76c8e40e52a839ac7d47e86569d87aefa06e598d76ca53c59369521a50f3a4e9966b14e079e24491314fcf2a72ba3a81b6f6794f942fff827642e6dfa17cfb1d48fedb123df55ca612a131f4289dfe5a42ec39b12a23f8a3b2c72244d86df8035f6c9366ab79ba41dab4fac21fb4c312c21ca6e880d5a4ae17130070344db81a8b254a63530adc6b7da28fc3ed0717c649fad468d45a75a54bb9f9c3f2984d751645166a7d929c2dd9929b2ceca46a617d16a4503a26507da5cf7651aa5544d916868078529db7ded0354e2d3a539494e929853f67b0ec46bd21dc7daacba063adacad948a6142a4b160a6c5676e3955)))
(br 190
(br 116
(br 139
(pk 7 20 0x15f12abb9d49472b5d5bc3f9474dd5f77b3d76b78b465174ab09443f1c60698d451c94c3f5dade4a8305e1c3a2ed3c0d0f4e53bfd77c4058bec90e1e617564be31cf0ff0c0b86add9544040b08e0b8b5371c85aec4694d0ec27987ec305d94046b51a0e309596c35bc0b2a9d56f2d369ad0e21cc60eba5901627cf0bf868608d39186df25)
(pk 9 28 0x302059a87e3bf5c0b532b87e2ed0981165854561ca39b4b6bfe1ad7ca2d778cf7c2e12a9d5f1d5146171062b01c7c8e2ad062b1adf81c66aca2b6d51abf57c947824f8b2ba251daebf0b51576e3f40b678c448590573e1617c498791c9f515ae31d1a010943c65c550e36d5769b7fed21f9e5c48fb4a99e8f0ff0f5a0e31ffc4be0592725471a51c4aa9d861667e6c26a1664508e2e71a291e557d24ed5911e141ad5f357d516c56f928622c9775d871fea7254759545158c556ac4a2a1e678453194f4685c17d442d46a3db43f43ade1767da73e43d9185f4636d5593a8c2595cb8921fc7872baa728a43c2d857e57b3b1585c5d272fade1c8be8f1656f9299f8628a1fbef9efb5c56825fa348e01218bad7b127d6ed9d69b2bf5b87eb141f508f5f4293e8225cf31f7885c573e9150551d452f936864780abe17e0f1f3e98969969a22630e2e82fae85f2cafc63f586a77f35a65b1760e03c5c57b5ec441e3e8658db8875f3698c740471868638fabefa28d2e97c96a309885fbf3589e65935d369530db6fc61fe624da657c045f9aa397d0e1f9a99e4b0b2d))
(br 136
(br 48
(pk 8 27 0x7e8224315507e1a1aa54438a824368240ac4af258e5952c92492eb8931e0bbf5775477df444af47c3b5caa839217d8e2f74121b8758b7da4531d96e1e6d2f4817df766ca8bebf32bd116b8e49155636415470c64472e54034d477dfd91d486941ca8e32f99ba4d2551f86b953755a4d2fbee39572a32ab095e309d5e5a54690c2e611f991fd982a0251f948ab257cea38b2034a9c92578d9c3de60d4658dbc6af566a39bafe679aad0f9c365d184ceca8e15173e62dcdd596b5568f7fef82b05de31587e8b6615a4d69843646c0da7eea7a8a457f32706fd2e1eab5ad057bd743117436cec351f97eb4a6995e38c0ae2a197a30f1884eb629150325433f69947ab251f8e13f79b4a7cc87df6625424d9063f04ee97787e5594741134ed7c6966d27beca88b50957e0ac442f62e304b044a8355e7dd70fcf3b10b)
(br 62
(pk 8 32 0x24ec25ba4729f12f6a5222d534c757e166a0d42ff9a8d68e04cd8ecd2c4b06164d82c96e3a3ca6396d4aeea0592ac51d5f3a834247186ecda3dd20d170622554134e0b84a18fc4a39ba59ab54795551cb6ecc2c2e68f46eb8ca8d84ab52a9a8ae92cf02fe85dfcd46b47d91385b2bc6b970fcd46f6cd2da54ed721a34bfd76ab21475eea8d25955d9b9a42e12d1f2418858b2535da9c1a127964b9a4cb9ae5286a3472d1e4a639a38ab569d9fda123eb205c72cf4d8fda3a34b2a4923f5d92ac808bf1f9240b354fbbc020fcc5fb3674ab94d5932e0de3ca71a9484eb816c6ff19e17b502f25765da6e851b5d)
(pk 9 32 0x36595fa1f85cd9a35fe160fe8b5371b2b7e65e097e7590d51f6bb24a6ad551d5f514323f9719b2966cf349257674a7c253085ac5f41b25964069502fbc9b0d32b4e29c96baee3c94759847ca38fc040b7f75f306c92c95d94e28e35e3d747dd90929cd576ff5bc1fe7838d2546f00879cdd0b56ab7aee51d44531aed2fceb2d73ee4882c6ef06a88040b2b80551d0dea24b2cc7974e53348a71a7b49b51f53ab2d72ee8e06d8e156c12c966d7a11a3bee9658a392592ab4a5596d25d870b3ece36036c51f25003d9911b124ecc71ab5d545a4acaf9934c0cae8faee86f2b3b525965951b52378580457e3838d0a0d2559d8a449caed740914b3d476ae8e416291c7924d82c0df401527bebb49d85909358c2aa5082f5c3275d763c6365a7cfa2e8949c64f7c6b6bd880dae358bb0e06bdf444aaca836af85c85fa0fe0945ad89f64501f483f63d1a04b63b2016c68752a1778f2654e4a8a4197e06a74dbeabf8a508a2d42d540ba72e84eb9ae126b3531)))
(br 151
(pk 7 18 0x6a2341fae8054b5a871684a89c865d52efd73c6d7a22a899ae53d7dc486a2322d47bc82c87e5273b447f3d0aecc3f6cb690e2704d90b79e24f22f8e48221c7f5eb20d6eedaef16a884cf36e1c945ab696464ac96e2a8a4f94a85b50f)
(br 101
(pk 8 24 0x65c6628e3192b4c9ca9925f46c02bb02c0b9f27c9516cc4fb176f74da4be6be5c65143c9b0610f0b48a63b4700a377e2ac3017953f1e5087dae98e3546d5413091f84b290365095592357ba2fa84aa2efd23786b4368d2cad0b5790416598dc47b186d42ddf04638f23e8cf80443c489611cbd2c83f8d896aa05ea085cf8b2fb2298a7d165ae52a70b29542a884d433e1243c9f8f15128f3e2c92e0d46d229f41aee65761742cf7c6aff09afc0d9391b9a6d70b20fd8e47ca6aff2bb1464a5ae5d09a8a843f251d55b548a2caec554a9f7db278e7ec41f980989c85e81b189641ac94387e555dc4bca0aed35d2a5a2b30e0d0b90f09a9d4691e7252da00892c554bf3c504962263f26d8a875f11ec70fcb6da254485ac625714c204d85b4344a96d8b9453a3816860fd0fb7)
(br 81
(pk 8 24 0x7e179548591f9abbd0eb78354e575116e9506a9d37034e55f3cd46c4bf27329699768c639fad6ba47f859b72a9d4564a8e2824521a95df8c69704df718cb27dc521e04e518a54ff067ff78af1568d0d53b5ae90d5592bbfcbfcd2650fcb715e8d0d539976a85ad74adea3fcc52cab70690f2554efa93b1042a59befafdcfbe5169efa8b0c590321eb1676e90689d8bc415d4836fd0c4785b5a6d0d57c87b245961a84e24eab40b51586a1165d26a872fede521ccd8aa5a09d38a4169b43a9c597157519f)
(br 91
(pk 8 30 0xd7411c6163929bf99276a709a894e878a58d6f5d96ff435c91ae6a8dadf1106777718efb06bbd1f6e2c89d228e40f5daaba40588d1c8e32de369b237e3216ac39c51c1b2de450e60ba68d0171b610f19a805f5447195424b1b0b39254625bd16a2cda67781bad4dd8a012ab256f239f424c25bd1b5f1f75cb4390fc55af943923a471c7824ab6e0d636091c6528f9664452ac51c61310d48e821fa9c2caf83f8d91a254b728aa4442cc2fe6312cc5ac932ec301655008719c9e66316adec364dfa8a857419072af47d2aa774befb0cb35143f16e56292286a8f1193f4a3b4c3946922b6903fa9b31da3adc5aafb0d76fe6299484c79d542a73a40493b512eadf5902ebf06817533ec50b16abe5b8f3b1bbcb33cd5f1889236953ec3aec87b88b2e957)
(pk 8 22 0x7e2438d4e16da9b02c35a2eb83e7ae79c02db92297d05d649476d251feeb49f5144c0e32cf485216db8a51459af825ae534459286f42a6d1f6d5baec6acad17e363e98e7d8247e8265c0b9b4943ee3eafa9c43daa2aec8e071ca398c2418343f0b21e0986f02c4d921d21e13ae1d915b463fa013b17feeb2a4aaf487d470685c6c1fa51e84a2a85aeda528f1483651edc0b0a2858764552d79f21a85de011f42cc9051e07b241a240bcfa1e059b54e2945208ba1a161362a1bdbed4f633e8190f0906a3e2fa3d5f5164a47bf1f4a15263a8a1f974490e313eb83f1246e9cc947c1f9648f94ae653cb71805d2af8b2d79140baf423ddaa91f6f51)))))))
(br 194
(br 214
(pk 8 32 0x368f15788ab9548abb618b2010486ae2120d0d462642c0b3f90f071d157647e1816ab6e57de63a6b8365dd8a74a7e2712705769ba822d57c59358610d256a387e8261ef1a9c3aa8e889a91a76925c2cb4c8de6d278d844acfba4c3ca8e1aafdf398ed1c0dd1bcc32f483422d361538d67da2d62013cc3a0d74969414f9110d989063e1a92b255b92501c0d8fe12a6e4ab6c539a993ccf706afcc0392e59e102c2c8fe6b43)
(pk 9 27 0xd66bb8562b795b88b49be2a6caefa33e6fb43f2543f9dd7d4daad28e4a80e05a586b129e635ce43f859873a4c58bc271fa389ced2583f9c873c73ce179818f0b3d75f4720b24eeb215d7ccfb19f057361a93b8ac4c679df8fbf4e9727cc47dbbc21f59e21f88d3586b390d58cbf327104f4f3f9e314c78427de78a5b09537612ee9524523efaa2e12696d3ba167984a9cb32aeeff7c13f15faad4b8575f27d7ee11ac62c545dba099ea7e906b67afcfb85a9c2487ba595a8f966a14b02694ab6b3b50cfa5b84c28757c2dfc27bf3e8f5dcb357c2556561285632621f74b5dedce15bd14fe2a1c8b60393e7f58aad0fb0b0c5e61c894bf0127f89660e5c2e23b9aac4259287fc321ebe430d83cc79ace95f8626b385e6619fc5a9f3846b097d4fb8ec8a8e1159b3a1681b713cc5ac53192db401ebf9e0b38a5477241aeeee212a1885beb3de309677f7c318f1505afbbed1e4592a636e29eec9da3ba48b27ce645048e56e0386b3a2fcac95679f7711de621a4b8636e1f7162563e62c954e4ff48d7c24f86275c5e61d55b5f55))
(br 214
(pk 8 26 0xb24b48a85a85cc3ca40a3aee82ef25c8781b12d0f287259462c225ad218af9d1f4451643ca6ad090d66e0110718f85aea2b0948491f86c923d2c038c593b2d2ab522830b30d9559da0a182d0dbea8de496545f495865721ea284859e147c627f5884b2c9ac58e796635ade529286d307d71e61a9fd4f3181f0c79c2063f04e25df10f9e26c96d0484701550d6840125c2779e509d623fa7dd2060dcfc2ca6ec92ccf777a1d38e18f008f7c34fd1b04cd94f94658f2ae486b4310f238b4e80dc201d8a4b88de9b90f1ac1bb7)
(pk 9 25 0x10de67ac49f870e785049f2c9890c0e4ad9ec321a0f0a84fe5fa3f24314183872c967a0e358b769922b79872ca74b30feca53b24f38701c1fb85455f31659ec301a4654e69d9279cfd94d536127b95d7e3acf11d565b55a1281a7ee121a8a1fa3c3f80e6511cbe1b1acac96134da9caed727e3ca1630d5491e7435a0e256200e121dfaf4e5395afc7425373ede61d4f836915d279832ad8b13ee92d819592d6e3a8f6120e41d4a19ae3ada708fc250f048569f45b3c5adbc2431d29f4e4b5b8d6cad70ec79ae8f521ad0f23c4cfe1fcc74d87e928263ce4c3291c95c823f7da2862613ccd72b9abe8b536da8b1651b145acc3a853f218c28f83df98a9370d6f3510af5d4529c4a8b6483453cfe7c12bec358c52c31fbe15a9fa462985469692bfa13bef84f56830ac9f0d9140d62f7835e53cd3f0953741c0ddfb470fd2d1773100e59a0ee9309d0026bb755))))))
(br 66
(br 158
(pk 5 15 0x12ae13ff17fb543fd39e5b51643cdbaf5f87ec9314cc33e9)
(br 166
(pk 8 23 0x3ce582aaed1d958abb3a60b6d2530f11c79bf13995b95621b09cfb20e2b0d77b4650a85b262e30065355ed748fc6b7f80e16d179ec574b285d765f15c11c153fbcc15a7318e91f79eae3771474124b6a0e1664e285f3599272bba23c81b2f98edb5f95dad62b28167d9b685a3a4533aecbc1fcb6575dd3afd0592247365031dc2abb1ad54d68f2fa1f873815f8889cc132e167dc96290479fa3265cc71795e8816d6a8b0e4502cfb02cf33c8cade9b0983aec1f83fd6ba28e8349977d6569e4770d302ce7681fade50254e038fb5502d1b7d0dc9548ae3aed6f650fc2684791ad0b656ac1359d)
(pk 9 27 0x53cf98aef96c03bbc27056cfc381b5321cd477f0807a215df9907432c50f0d7bba53cfa09c9ac42ebd052e00e2d86f8797cd448d0039454f3e359e51b8721e83b5e120b2f8d797f1c1c9aca65b00e1abccc72cf881fbb5e8daec6ab7f0e7dee8d6cabb6bcf21c873c2bbb973869e67b286e9c9ffa67b5e8daef2ccbfe29ce55c53836161ae5410e4fe05d08c7e2ff4db2ff99c2cf1acbe70d111a70b2b692546da72f766fa576d99fb58707fa712708598753150a7cf9f41c7e5122f14b6839d2082ccf2f5071b9945647c6b059a701c34d9e153ba8831a70fdb42b486611aca7850a8a78f8543f09068196cc2039c81501d25656f105e85ebc5f0dd54311cdf8490f3ee77cce75d2915b60d1efe789c129878856b6714a8b6a662b6e9d447bffe2a86a4e30db6561fed29b1424418ff11d3594e1ad44b665c52e3df429ee275ddf516cecb69146de22a1c62f835e7e29b58c6347ddf9d1920a986b4b985d3370d6e223e1642eff14a63aa774831c72925375394e24ca0395cfe6282e6b0afe825bb9c56ccb2735f3716c18565f35e35dd8796b5f7d62a7559882cb22df4834244a83576a73f89591400f773b07d5)))
(br 210
(br 127
(pk 9 26 0xf221dcc8b32e9d721f89f70e7245ed90bf6827123f03125c171f3ec96e20d15875cf0aa221370feb11f393bae5db67c0ba2f51968b099e69fcaf501c3af2957aa75965bedde7279bd5542484aaa8bd5d982ffc18b984807db1cdd6392f40b6bccf31a41a4fb23d248792c7f3909287394a82f5c0bd935c07048fc871ced06baf67b6bd7697f90f444f9c9fccc45f00eaa6b3ac732acf917ae6b7efbcb82e9700e1ce7c542aa897cf3358fb0dc249dfb312ecb89f1ace5c497479fc5a73efff53892e1a1af6dd3c262b5e5545ba4a6d6479c3d6d93c8e5953a69eb59d23f62b27645a923dcc53771ac8f3f83ed542c09a89b4858e4fe553c87e25f14f722d9dd66ba922c369d9370359d3ecb651ac2a7bed95675ebaee136da71bc6731936c54039ee3f86ccc1fe3ed7b2a1ca51dd2592cd2daf5641c7950e6ee164e5c1c7ad0fcc39d946facd7835dd315eb165bdaf3b9fcfb324b0ec321ce6626b8076dc9072168b1fc2acabb271ebd1b3dc95148912b922bc391f2592a795dc7ea8d6b9b5e798ac871574ed9ae1b87e0de3c7f02cee6707)
(br 113
(pk 7 20 0x2d8d47d0a71798c47f678d6ca7310fe15acab3310768f9682cf6fb5d8d6cae1167acd1f24821d617c74696a87e01ccc330b9cb2483c3ad643a9a241c39a2b5ebc41e8b5ee14b20e21c359d8bd6c84c6b74f58fe41dcc4901c094e6e94dcacce4bafcf321fac878a9ade11cc8a38e91547daa06cffea3cc7eb5a1859649e733b0d16059cd56676fb5d98ba403f267cf36bc660d55)
(br 99
(pk 8 21 0xe1fa184cd54ccbec3eb037b4858070a9ae7275e48e1d706e163f9ef070f733324362cd564a58d72a85577eb39a2dc2c91ffb318a7d0d0ffacb20e50f0725a93d5c3b64f81b9e266a8a7ad0e6b27c96631ac3f2d22b86b250f0732cf0bac2f85b5592629927219fa75cf8e7168722c342f35c1c396491a7852c83ed9f4974fba403b5586c95509ad65641c0be12590f191fdaab58b4e135f1)
(pk 9 25 0x398375c4ab6a3525cfb0c3f7f9af7ec55bcd75735a79125af5e04a72c54db5dfeecd86cf0be2a161fe17ae8fba5775fb14cc4a834c2e941188ad6f16594961fb25af0ce6cb49f29e66d7b64c6736789824d60f992df73dbec0f71c2cc7aec2c9c8d56f2b8fa1ac51717e1a256b05e1f841f813c3f416a799e5a21efb7ec312b6b2fd97049ac1dfeab8978a29f944c928f3c9870fe4a97fc24b87f3df83886e63580b2743b2e2fc2c1ad6957718e73e1fdd2fbea47fb31d7adc307f13595acfbeb5bd4f31fcaa267080e93c4695a33157a8c51e1b87de16bc96fbe3594854be2541a370d411899cf35bd072974b5e2f2ba6c38db31e3cd072cf59d63598792c331ac9c02228e6bd5d8a3badfaa35b8b6b0be3f05c6b67bfc9b839f4361c87c93fc950696962b3c8794a1d929b387ef133c6b1353))))
(br 54
(br 222
(br 136
(pk 8 26 0x7587e2da2c1ab97d714253ebf59e68d21fa2c73fbaf1afd7255aac54691ca88a47e964dc280d6ab3b4fb64f76dc785f73cad35e35e1f97fbaacad7e73cd4e9b45949cdb6174693eb14d78b949ca15442ccb251d4f8e6bc975fbcbbef896b306a7cf307e5fc935c1677074e6c3d7096b3e16a2c5649982b0b45b7db4748afa330e72b51a4d5c35da89e5c7479785df5b2a9d1b1df5e2c8cf682fb17af8429cd873b4f306b861c1f70a4b1dc667f21c6b1df5)
(pk 8 26 0x6783f3d50fc1e745b26ca917c7a9c923f99ecf824e0dacc972f9478e6742937679661761f5a455bc2ca1ac86a2f5bd96139fcf20d6bed4c9da1fcd6c529d047e660ff59234045290b3b8269b06c387ff50ced6550e62c9ad942fcdce1bde5c9716505f7d2c17f0247c14d9961bcaad78cb51d0df8d35f76ac94f37368fc1bd61ad9c3542f5e522c90f6487ded4e3bf3549ba090f5f996cd69f222c949f0d0ac6bc524ada55510690dcc86fc98513e9b8ea2281e497df7976d439f67f059fbeca99d116350de8b8c26c92a8bd25d7e61fde43ff5122b9817d6ca1b0fe2fb6b24ccd78fe1fdace43ad2d72b56f5d8d5f45e3bb8e5506d420b29c24eba85b553c5ec3538fa1acb9977e3585d97acbe0bc385f2b34e7f038cffea24b8bb4fb6be1))
(br 246
(pk 8 28 0xb394a8c96c1a19e2fa519b35eb206ed48a1aceba435f9cfbe5d3719cb54ecaa10fcd5793ea93eebcb312ec5ac9c44e1cc2df874cb4e1c964952cd9e96ecc1f82c4c70e2b69ac71c742d428f32d398a5925452f235c5c74346b6d069c3c1cca3a2d4d84c97e9eb35e16cc8e9c86ceb629c2164aa9db2f538435422d19f5e1adc28b11cb36a9d74aa8a76b9c8cfc36b07417e6c0b17cb33efe706eb92a87839976959fbe1c9ae1b7e553b37df359944c5bd60db267c598734ecf70f205eae21dfada2c836db259e6134f82dc27f06b42b1a4beb7323daee3b6d96674945e130b9d6160ba8f0b690f649cce12921e4aaad6987e1b02c0beb4790f0fd939e759ace102cbe70a0e136ca4a73649263c5e1f9a3eda733)
(br 234
(pk 8 27 0x709c2309d03254b31668564d39c2cf2ce84361d671ac3b0729c0b0d9c81b4296630e345e3f33258adc5ea41c7d1aadecf1a65085d8d1a8365f17f0aee16e3de5b5d241c7e0b99c0d966d317faea504fbfaf148e4aabf6bc3f4b10a23999f784e1c57df0bf076bc17fa58abf6bc338394dc73e62db080d0cc7cf69c9545935f84f3168c38a2e70f10cadc39471d071cadff338e4682cbcbc1dc29619b86de62ad3c30b3281a6692bbd1ecf1644fac799664b0fe1b2cc6a66cf62afca58d5f9b6496ca2f4862b710b33befb2446a0ef56bcee3a785f7c736b)
(br 110
(pk 5 24 0x1de2715aee8888d6fb17a91438c9774b285892e34be9bf599ce18511ce13590baac927dccb3)
(br 166
(pk 7 17 0xeb23f2b5aaa16deb034e9d8a3f087e823fc294ecbd4e335c8e11c3f64b87a22da0b0996ce816e605a14e9e10fcf71fc8f0be1704ab05beb2b6bcd7ce2d89c3f42e4832e179e8f17895e16c8c9ac934a4a0bfa618f3e1bb8f7ce1e61858b10a07867f0bc73b728e1b29dd6ca92536237a84eb1d71ef36daad17e1bef8e504c9411faf9ce78d)
(pk 9 33 0xc241f8956a58ac4e5b4111d113396665e51c869a66167a22034a7df7d8d3392d862f71ccb2b8f3d954252b785f1f85fda5445a821671d8e6a883e0545370b538ad768241d8e2d6dd78d7c1d9f1e05a9d6f33a4a1fa3d86ac91a06b144ec3168162e8731cce62c28965941e11de6bd6c5b0b9b6558679b8e32c1f6a9c4699fb3eb20efbe32ea22fa3daf17859c5eb1afd5635f7d2c85db3ad2a6b0854b83bef956acd0e672ede5d2c4e7971c6327dfcac36a8730a4fb2d59840b1f9ca38592d0ef0bfaa761c44167ef6619765e36366ab1ce15b356b2871c33ece0dd9477d036a90e0eb30960b83be834b692b0cce2d2575e2596dc26bebd721435f58e8fe7994f8d495c3d3e59898754ef2425b8c1c3fb5e4b24c290b04cf38c2cfefdac437aa3a158d11bd115381a3665c1a52e1f3e2f30c2c9a56f2cc61ab2279f652cd0f9e13ddc59ed0fc260ff547f5acb4c1a79291d655f3966d5034b5e05e486c6bd2dc76515af9d1ee1e1aead3af8538cf3444face0692a9b09b0d9eb311c9f7086c39827df16507876497a019072f4610d1592aac8b235b1a87eb73))))))
(br 222
(br 42
(br 136
(pk 7 21 0xfffccbf9fab0e8d2c30552c2feb803d0b8e6bdf4af1e17c7e43e4803f082c6d3ba5c623c075651b61b5c8f2fb8595779e64b05a480ca5b6013692cb982a01c5b3ada3f924ccda4967329f146addce9ab448749315e6866bc711ac5b9157777f0f4dc4e237aad559afaa330fdc715e3cbea243edeb04e13adfabbd0ac36bce6e3854164b31)
(pk 9 27 0x32d658a8da34b8e7da084a069f3cc62cf02cf321cffb492db2573e79f10627dc786b4b33d492a3a3881a5c3f5479df34e355a1ae147f1b6172846ebc071a592e380e1fc3f8eb280e5f759ae3ad72e2b9f6a8d5cbbf1feb200f45c71d07e77eb9acef20f581ed0f5ebac8eb5ecae39892c1642bc6aa2175455da457ef8ff0936f10d67dda59e2aeb2bc3af9b25af05a34b8e237b999e6c9f7280b73634f2a1cf2abfdaa2ad7b24ee2acd655b58678f00ea705928ebb8b44e1f65de87ac2ad71ac151fa452f8241f9d63ada8597c46b6929d5e08b67d3ad723cd6c30fd4e855a47f0747db172d56274591f4f94570fcc30bb97288c90bcb0aae5c2ff1ffc577d48a2742b5c03a9d8d67738e059ddd7b56b33197c4c30fbf517e9c2bc3ed1cf15c71e60adc4f318ed23ec557cc667713f0e2b168d48608a07b88cf876b8af5afa8d29282d8667b8b0d76fa77490c554d69545f18a58676be1))
(br 18
(br 127
(pk 9 30 0x1af1fd04f33ee3a29eb09c134be2a6e060d169312d9c2873ad043f604e4cb51532554ca263bcf80c069f4b9bed2a823f8ea6e25c568c4c6c096c879e67dde5d118b4b854563a0d1fc0dad1567d372d84c879f779765b249b828e03310fc6a434799c070551ceb9e58109cffa831cbb63ab3ca66ac7a9ec35bc8f67a968e06a16d5b233e1f68f31caa8e63f10f9e55e10c0e35050baeca9e6da1f957acd784cea736c81adea16d0fdc3591af9ed7b0caa166b176e61c97b6b2ac336ea9c30e068909c7e31c7392298f35fd421eb47996f3b0b0e606f7655d8efb6149c8bc3f4792a3a871cf14b6d1c0cf321c5c1c3cb5cbed68bdb5923ce3aeb6b84ccef5a161e7cf3cdb576b78d45fc270b3911492c099cf30bc2d6f29cad01be1384e4af8a09cbe7d8b31d0a81b1793949fc6bc780e663575e0fccd936b)
(pk 9 25 0x2ce16b49f4a97d041a12c35f9861aeafdf30d8ef50b2038e6d543c53ce4161f8cd42cf2b873c2cf6ab6a05d0a3ce1d723eec123feb2f8d90bf5aecaeb7a0f860fc54d501c0d3b995d683a2c6b3c9d7c30e438c616d76545e2e58fb0e13059fca41565d786bb5833e1148bd3f1e6bb84eec31c3d6d5458eed78682e83c38663f38788876a9f633c933c4c3343c33b58cf4a90c3f033184daa6b388a42feb7ac2d4c2b82c72660be3db23f0cceea122cb40bca6aebc1c8bc2c862d48bad0ae730e059ac394f834a592ef05b5fae23e7c728777fd35afa64a6c3f091e51b0ab0d7672ed73ec797c1fb1c6380e3f9abaf7ac1ce8673900eaa3840cfe19859709c98eda595821fcc59403ab27ac1c6541ce4621cdf33cd95d789f43d8a796546612522a6bf0c431c811418356f0efaf5f3fe60c40ce7ad6b15c662bb00e35957071f98a5647e435af24c33850761bd4593bd097e06731ad9e1fc03a1a0854be74262f0b2b0e4f87eeb41c67a3995b4aaed))
(br 136
(pk 7 20 0xf51d62f2fa1dea539fd767bf08e859da55b5dc75a6be49d6d6aed871e6494e25563f2fc0dc5ae3b8ea8b68587f6d17e5288345ed72598ec90587f65f554e17d6d52f87ed7658eb6adea21c80ee394e4686a333b8674206e1c73033ba234fbafc6b71d8615444c485439ff14cb1d1efae0ff69ab595d8cbd55de49924ab688d3111f361a0bd10ae2db7af)
(br 116
(pk 7 21 0xbe82e685058b5c5e5d95b48f35afdad3cc46fd6ae5ccb8bd25c7d85a70fcfc50935c2ef18681b7e235b4830ebbeb194e49f36c3837ea7f3147f06b5acb0b30e770b483bd3ca390dcc430b0fe2fd6a1dc43fed3381b821ade6c302e157e2a4f8fe0ba2c2ceb051cb4a9d92a4a39cc3f93a0d385f929ad67072e7f25714273ec6785fac34836f3312a4fd3925851f679aa8950ff4f6b)
(pk 9 29 0x552b94f9e0b6bd1a51e3cc59055c687ecb17a09e60da701c87afc247f23d7eae4fcd83f42ebcca16468625f09fc90ba88e87192a1333d926e8ad45aa8f65a70d66b73c4bfd365712e121b0ed785f8d2e3d642b8e2162f9e57ecb7a92d42c3cf156bceeeb2fcc2db40d76b7849558a6b06dfe0fcdbd7c4798f04e586b48be5ca72a87e0d8a91e9143435ebd3617b7e0d79f70a6b412dbac2fdf983754a75f80e249cc9f41eb3a33d7eda6257656954972fc07f514e6b0fbd79fc67cfb88072a94f8a5b317543b042a0c53ee6ebda3a93e5e7f3fc3ec2f5e43e5e535cae1fa3cc955a27225400fabaf398feab3ccae12ced8a2d4db26d66d29c25b4d6b8f0556791f9adb7b2b453d735d76a7a22f1fc019c8d61c8be88e7d3839a7df66707e393a13ab906de3ab6adeca9259e3cde57cc2edba2030e4fffe653ed228825f539245a06bf1d5bdb44685c2fa09cb8fd6166d6b426ca9bc533)))))
(br 42
(br 246
(pk 9 28 0x358eaad0d665a71d5feab6a7c50e51e70e131fc3f512ba34b8e3af2a9d91f849aca7ff429e6650b0b78e154be12529b51a575661ce977435d14586bdb234ca97188d29b858114fea747ab22ad0b8e79ed20490fcbbf19fd7b4557f90f9fea217695082c96c6b5e770f387b58a8bfe27e79f64969faa3484dc75cb9dd11adb3c6038d6851dc3592aeb1fd42e3b26d7f7c234234b5b2d3aab68cbeb5ad44923abe68d2e3b25afac8469dcbd01af6c3b3ceb1fb5e0b21e05917b54ddb68d805febb6bcee2ab5b25cca70bf447f63403a15aa75a455546929c24a63c120b1fcd62aa8768ee53dac2d5394a84b33a54e5f478071df240b733a4b6733a662a38a9e7cee3a3dcdad17c0dfbecabf06b67333a6d64be100b2f92b9675d3a2dea658d7aa39834a5ead553871f10bf7cc3a736304eb33338c690ef1d44059df69afa10be3f02a013bf0866715cb8afac5977a3ce6a2f5c9368fe01068ea9d92e18729f6c32417d61f8c4569c696a2da7b9dd7a85fd5708af0e8b199e6e382bb7b50be336a9d492793bce9aa7f4693bf25aecb0cca43f5bdb475ea16e11307)
(pk 7 28 0xfc879d6189c3ace852a90bc22cdcc56317ab5e1f9b888d3842352ed67df2a8a89611aa2120d2aaad8d327e84ca5776188dcf65c2b4b485a74cfa717723a172d4674a8cb9e61fafffc2fc1c03172da14954162b09990cc9b5897af0cd4ee24316728b66b7af58332fa45657115af9d25411650a2f5072cc039cc2af561b84635947a4ad))
(pk 8 21 0x358cf396bc3f0e85bfdae35b6ad6bb415b3cbb3b0d562d0be97c3d61ac0718df53cc971aa8eb165ad497856b2cc7f18b981c6d705475b42d22954e4a61f62cf09668b17a01f287dc95a539cdaf3b84a992726d4c6161891bc0b928164682f4e50de590bf1b090e51b0deb1dc0b733ba8b1fe0e06b2a2e9c039e41dabb2ef7d84ca7ff3acda1302c5686c734445ed5db28b5ae740b0ad9b0c6f0b48ab6134a8721f8e890367516b3d36dabb65b147ddbc5165dbedfeeb069b44d8a74e5aed5c05e085b5cc702f5a5e02e6121e16bf62a14858b5f3922a5436670b536caabeb0364bc200e598fb5533)))))))
(br 90
(br 192
(br 151
(br 159
(pk 6 25 0xffd344aecc2f19ce0d8073dc5eaf8b5373cc62320cf7903daf69deb592bc22554c5dc176e32b62ffbe7c5b4f87faa43ebc6adf9e64fcc92eab033dd1eb5bbc9c536dd7)
(br 165
(pk 8 25 0x1f964eeaec430e3ce4a88ced6783bb60adca3de8f354cfcecf741193ba6a9d5beb864e76589eeecd2ec745e171328d67d14825366b89355f3680e0cfdb3f146d2f033745f2fe0a3c6ac0b2c39cd35688065e260af7a8a10e28dfd70b33f841f9c5763b9619da1a858bccb88fafa936909b36e75e685dda2f8726e06798cbac038b8927e0bed009baa2b5d769bb3c0d0eafbbdd7af)
(br 171
(pk 8 24 0xc9385df966303711b3fe071a938e78c707bbf2c5251bb26a3be3f5c8f67ee7ce87122df2cc22b1d38608778bb33e665b2e75a8d1733c740f1310f2c96e1489e21633c2e87136f33b05b6ac31d00e9f18a0a8ac91dca56b70e68b4712bd82612978c47122d3dcbc6be5ebd3f71508e9e69f1896305de2dd6b344db5818d6893181a44596f8cadc21eb02c2bc921e1093bbc0b82e132c2a8221708c891652c1e79e4d0fcd6b7e3e2d193081badde65d6b174be1c1f90764e76188e3a75989840d6f5bad6b658949aa311216e4b34b665908df910b6085bd631a1eefaf84e2d63fd56d45966bacdf1dd250ba444ccbd7ed)
(pk 8 37 0x98fcb69bac5111594a7ccf3c8d44d50a22738362b2d92e779d10d12937f5c5e65ebcef533cccf17b5f770490f270320e699ad792e062743ed335af295125ddf6e759343f29589bebb89d6ea2bdcda044e8b24d37f542c993de6ea08e5256a8ac5f604ea528f5dca6cd3dd456bcb45b0858153c956abcb8ac97bb5ba6eda40d6c7cd9da1c482d6f30f2ec9ccb9cec53c83aeb035b1dd0e9f137f83a3f649ceecd8a65d3e875209cd3dd44212d087d12f0bc745aa66aebc187d7cb251a96b580e3e649595f64b3b52d55b91f3a0875a6ac7c2c2c89826249fcd018a67c2412756c036faddaa0b138c8f2b687ede20b40d459f0917))))
(br 116
(br 158
(pk 7 26 0xeaa61760538d5ea1d6f5bc5935251e8add6713acd4a87a134eaadb52e807e26178dd66312676fbb6c574806c68b29b145bb486019e8229df00eced16212d8e8d5dedb33b62b6fedf82fae7fd1)
(br 186
(pk 8 29 0x1fe726353c8d27ac081e88a4f81e2e79bfd42a2fd1f4e63c167e9a859758fd6f6182f90fcb0b3473c434f82bde57a0ba4f75fa2e6c4db1891f7ac24374dc87f11c4390d6bafc79a982e7abbf5a2cb40be75cbcf7d5128eb8a6a3fdf141cd8db8fbd67d3ef58fd4526cd412fa2ab7a84f1ebb0c5a533a28f5e6824172fc49c94d42ecd25488d56f67b0f6810f2c7f8614dad51cf756d944ad761d68eb9446a2dc0853a2eb1719f46de4de68e87449d61fed871e76bb88047cdb57fa7d4279b156e3ada2d43a6d6f5121)
(pk 8 27 0x23485b8e5d44547aec0263817fe2ac087aa6170f75c2df6985beabc916454501716b7aec17da4f9b459bf48a0d8eaee3dd5dfd3eed84ba98eb5d36c3e90550c2c82f89dc0b35055b4027548abb53ca60aeb91a51bcf394cc70bb68fcdae2b71e8b23710f0bd136c45b6b1b6c8b915fe9b1377e3f36cd4ef431276a3644bf6d96b885bb50b10f8f28eb887dd8045dc32135c563abb6583fdae2bf05cb4256f87059e2b72bc3f3cc1a1b8676a882a8784e786d123f4d8337e5f8685fe24a90fcf1af1e166d0948b6f02d1ecf5304a45779d26c8643c59195da1ccf1f84b68b843da21f9e9bbb9de2cbfd3ecf21e1718a6e880d82cbcf3e7bf1778f74a945d703cc2750b831dfe5c8a5f9380eee31bbf689fe3561673b02e8fd3e8b7de2da6a8aad77b7eb)))
(br 101
(br 113
(pk 8 29 0x245f0e32096f85212f5d501bb1dfb653f3f65d77e1c3e586fd7ce4618a46faa311485b5f35467acf33b35d0f759718fe9f68577b3fd9e51665e18bca1d909b5f7dd7718fe8c3cb1fb5a47d0eb216cfe1c96da464a9390bc6257f258e296ba1e5fbbc4964c3178b814fec5f0e013085f547ad1dde391928785caf6a8e47beac33b83f64b5425df6b1939626eab0d46ba5c5de121732e7d6b1cbd52e06b54c2ef1790f1e44ad665c593be13910bf5e29b7)
(pk 8 26 0x5222f5c48baf9625448c69b6bdacb589db8efe49f61c3e80ed63cc9c656e43dc5df96916fd56bbf5ba4066183d87068bebf711d7e9be43c6f8926d8cbf09237ace3ab975f07791fa42ee93a8c92a635bf5affe9ef937b264a5847f5dde324ab541a63eb5f9f61691a915163b92e824db178e584e7c2544b5e07a7c64e45e13e6bc3487d679db22faf8eeb74fc9527c7ab728a87b662c6bbadd7e802436a8b9f4723f2be9b5161cd7131d69f24eebeab7aa2c867591ad90dc5e4ba7e3bb5724677fe275d84c5e0109bfb92f5178362854df6a92ab72961f135ed6a6748c77eebe326f8598f3248d3255e61a5c57dd6bbd7d53ea2c97153f67247805763d43cc9e2bb8bb8043725f275e64899f45d6b5bd1))
(br 91
(pk 8 30 0x1e63cb47a8d5bd3f48bd522805b62cb0daf09b15de2b413eadececd99cead51e7bb655f4dd8ad7805861316537c45a092f36c4201b18676d42a252168f18f6ae26c809c4bc0bcd57c3d2971084df396a97736664569b83d1fb18e3b18f7efc753515b0cf2b79483fe36b1789b704c3863125b84c2c5a09522d92e09b342db22d3e607226fe072dddd336ac5ebb80dc53f8f95e26ed8cb1263af997f4773354d0f453e818cb545e658c616fae2efebc9087d1a37d6e01514f38ee4b90f43b5e82a396915de4a94f5c05b272d228c3362c94cb7db6a8165eab169c734e3449b10d7d05af3e12a37c15b5831e85e425bdfba2922ad7ae4d9dc63ab0f495b10255672217796d631e2b14557cdd8a0c42c433e18c4a6842d731d7c9fd5b73cc650f16e9)
(pk 8 25 0x7ed8d4521b6a1fb88594f03cf2351209eb3edadde6fb9f168167d52da8f788ac49ef8c62653de4524e06cea6321807ac02ceb8fd166450a58cd46317077ea9e0d604ea4b6d456e2016d949691e219be275ce36e5bf79f412a51f6f134c4daf2c9b7d3558f5e2f02609be9f6d9452d5adafcd15f43194f85e12df20bba4126e7631a0bd4dfd55b8241993d62b203c7e26d60909f137d8bc2e0265ebc528b6762b78ce71ddb2611aadefa0fc16c9411939cea6ed7a7daf0d26babfb653c161717ad6525a31a47bcc92ced)))))
(br 118
(pk 9 27 0x5e359e5815da1dd986bcb298b51e41fe966310fccb356c804c29fbf60fffc01a8d6aad344456dc6526b2180cbf6b5c5317c786bab35a6a6d9b142cb51bb4b9a595a2361a7ee24d439df1a9489a7f663a370714c46d9ff28d2db89977ea2d1c4fe0e6330a8837f997b61f68dbfcc3de514feefee494f3556e5e1af5ca7ff8526b8723eec39716d6f9aa86878cb3bddd094a6a2d974aed16a16a83487fd618d6010fd6eea184da5ec0bff251e6e874c097fd5b85e863254f2f45a718bd5fb9bab72d2a35fb47eb97eff479876cc0f1185fe2d21add16eb94354d7b5045b0d486e37e35e506bcbff32bc9b6deecc649add41e9d508196c2f5a4c2c081e872925bffe9ad0d622cd0f789d596527377db8219ac076588ccbb694459ab78df5279bb3fc492f0d7763cff5231e2ddaa07a34a8522acafcf22f8f6b48f397f94a9e871189df75c2f38e5a1d6f78c9aab5b8048635295db5d8691838903a0db503d0f5da7d9a0162a1d945aff5bd36a2d7e1)
(br 94
(br 72
(pk 7 29 0x509672819e7517aed32db5c9459b4f4d58d8efd145f48ad300b5e131affb6bc02ea0d21e6f9f57e3d35c35cbaf66a47fca33f5bc28d290ba2c0396db56a9146daf78d3fca5377ade0d9b36db449b45a356b4a545f54509b5d92bb489786351b9264f16daacdf45805fe1d915861727ea612493eddb3475a2b78352307)
(br 48
(pk 9 31 0x2967b54eb362fb5e81febbcfaa67dd738df8bc30e362fcf35d4bf60d14b18877e6f8a4038328d43c2ccfdb67ec5ddfb4da5fb0b3b5aa636dbbc262f0fe89b5fb293a17f3461b2545fe2f9d73c2ecd28a908661da5e6d8fcb171bf3289aee517310f3aa2b5eef358021cf9e590599f9b03d8a63778ac1a18abdc59a3acada2d0ff85d67ed922fa2d454dbe82d2932fb504879f5ab922f2475cea4d97ca3d66bc8aa2e786b170a6ff7ed56bf4586eef178c59ea249fa81d869158bae0e3ae3635855aa1723687b345eda82a2ebc51cf1ac4c0aa7db4b3c311059a2cf3fcd965d206f6cb677d6f77afd945bc2709587bbf51b303c4536ba935d24bdd57b54fa74cfc3668168d73dd66f9645667e56c924d543db6e17dda6bd1443c7e0045cbdaf0983d4589c023bfc44795e3445de165361ec16bce6d73773d459a008b4d67d83e4d47)
(pk 9 27 0x1aa6b32a6d11219d38dbcb7c89e448bc2f8985ccf5273a3e6a87e8f9d724fdd1409ca0990f0351a79628b73ce25e1aeed2209098358b1144fcbc5cfd8d6a76887ebcb11a88dffae354da46fcf41d038eb5ea2a9883a48bdaa915220e9eee56b97612235173d3f7f7579038b2b7a3e57a7eb977f76bf09b454637ef196df4f33eb9903b567c43718b3a97e2e207c923146fd530bf5ccafd9d38ebc521a008d6d743c7de29153f3a90f4d8bffc636dd10ea07839d984adfee32789cc023aa1824e8bedb12688ffd53267ce6b499e1a17d0f38cfcc93157992ef193076a9c73c63529ffd3e898c9ebd738b5d0f12246246a89358c917e0e7483b3cbd9a3ee4d105f9e2d4d8cbcfc95ded1aa71cf0bc6c863594907685bae3ac89df441ea197a86e5e221d7939e41121684f128d5d95a44ea09b7801492f3fc5e2e67cfb3474cf00bea932688df5bdb487b29d42fa26b04924531d66b88bf25594fc2a67c8a45510bc1cef20e0c87b5426cd0bb6d454fc5edbafa8e6d28537478769)))
(br 86
(br 104
(pk 5 21 0x1751443f5d954f3d6ba4ab71a9cdc47544a62d5143f48a8f605fe132f3ffbca26b)
(br 116
(pk 7 24 0x17d362e127ff10480e9f99711472e4306f763f7ec79d4ca37ed445b481bbaddff6d3488264ad70f38fc2e2d628e8fea2bf6bb299b7af1e6baedde636d58a445011d07fb53744533504dbc298b45f7f9f764ad726fd18a17517ffd371ed6b804c7218bfd6a2a349fb6bbfc7f8f3acfa2e3f3e9aadec093f1259)
(br 122
(pk 9 26 0x7e75b56058d0e303c7f3998cef9f33c3a86a7f5847fe0fdd452bb77ce2af7f96b5a47efcea2b4fd038fe4fabce60796261631d293fcd577f42920bbe5f96ed0ef1628fe9f2fd6ce34503dfebbd56691b16576a347a636284c93b293ab551e4300a99ad5164a3a63d762ca08fe2b4fbea3e1e81eda3f9ccf394cd5aacb1dd7389c7e8d4024362b68b2bb6bb34bc2dfd04d7e1794c47693f9d8b6ff1275022a182fda77c2eff009498d9b679d487e306a2763be86cedfe754feb813b492dafc6a67686e3d633f5cff2bfeb6919b5f438d4f3effd1a0d5450b287aefa9f85fc4a2cda9e535aff27ec7a20c25abb9276eb652f51afd9b54aace3fe2962aad450cea6dc7a8a1782b435fb563db5953effd73f629c945ecd010498b469d53f2184b127759ea39d9b65f28cf8047e6b)
(pk 8 24 0x21e3f7699810106a2c43d51aafcb3ae2f1d5b8a63553df4c6a43f8f329eb34dba353f71106fc6b67ed1c7fc5913726bc7aa4dc9c3b059e21e518e96b7044471d294126ea9ac8bbe70c6039b4d6592dc5259730e5cc70d0b26131cc43a4135f78fc01c462ceb92231f5e221d05f49658075c59318d6d9da43fd241b3526b5a6f9e59627068fefa01719286b04544525b34f2078fe79d228d8076d2928928fe06ac8073cbc69286157f3008d4bc5b98bbdd60d657f303009e890e8921d07e5b4478ea9cdde2375890be8de04979e9468767e6265928563ae26a2d355ae3a2621e5235535bc174fdc45a739d40232f46e787ae2355bceaa3796f9e23494a73745))))
(br 78
(br 214
(pk 8 27 0x3fc37e70d21eb4cc3c35a611258fc25cd989865a6f82548968661d8b28d6a25f30ff6da0906ff77a9c263c7803962620ddb8968f5984c21fc3ae1244a0e3fb02750d35bd4487beead348bf6a12917a8dbd49adbb49c28384c86ca31a91adb5b546c87c949292513450c73edb778a6d70667bba1fc49ae74ea1e69e6debb3c8f71ff009aea4ea1d13073bd9e534332e1a84fd8cb3f9fb44feb8b4a4d60073c86793be9b292fb66a08e8ac5ada1a0b53e35d741d3647b1db4476db4761d1c9)
(br 206
(pk 8 31 0x11617d1b14b1dfb3f6cf6b5664dcb22406269f2996e7a166843dc53032561b6a091d159ceb71e84db56d80522a4ac30badf4f21e3faec09fd9fbffa28b4123aa290f41f5c01a267aec6aa6ff3d6d4c61fde7c8659eb022bb638a75914e8a0e511ed3c071a5d99d65f125eb74afd8a01a112d05c59dbea0e6331dd63f0f63e564c7c33fbb3d0f1d0b6c63d676243517c7ac33f82bfa7d615b8eb0ca7d11348fcc45da1efaa2eb834c631e165e7c235d0f1645606c553d6f5139c5a6b011167f6167b3709364704b7d6f5121eac827e8a1fb255eeb5d224f8bed)
(pk 8 28 0x3bcb2bf37c5a79b288fe1532cc746b7f887eb91eeaa10e10bbfd25fb51e8a47c4546f02cf0fd2180446f76675444b306daf038a27ffd2c805ae43d768d97c518f1adfecfb799e63836b4d255bf0c1658aa2822bf51bc02b126f0966b71892dd98eb0c6b1f9aea426008bbb1c7e277787dd638fd2551bdfdc5946e0e67b183f35925a291fae240697c1fff73d0e12cff7da008d45acaa146dd265dada8ea1f39b35e7dfe7998c6b290043f70f4482789b684da51a469687a2d4dddc8d9aec7508d4e5cca8fb4f3ccf168d7642cb2d7663b9a5698adfb47c1c3584c9435164fbb4f3ee81ff8a78de1add8937e1241e8d2ef4538e53eebafdc9)))
(br 182
(pk 9 26 0x11a5d91a52350c50f1673ccfd7b6c47d717992561323edd7e0be597ab6cd61ace875922fa296ea28d624291ac4725c26dab145ac9cf298ebfb8bd47899218f2e781a71bd4fd95855222ced003e48b264a6cc9a35fdd8eb75109b02750690f03c2ea2bfc1ab8dbb2a08c79b93472eda7ece8f4358ef8c4846ebc524de4b02079d48785d4403bfc268da8af517da609be71f8e26b6d6bc139413b66d631641691ad7979af3a64d136fed6f9f807e7835b66317afca475c53f09fa05906bca06248b77c7e915220791a5333b2d44409ca7547a8a63293be530be7ade21faf3681baf9b35ffe07fb5762fade8da442e8f09b5e5e4dfdd91075df43f9ad63618c3944e5df14df6bd23b49f6548a0ada451641fb5cb656347c961d135c8652916bc3f1784c571ea2994df2587ec51ef11be294d93f92c52db5f3c567d3dbf3f62ff27e9d00c2299e5e3d2fce9451d7eff9b5c491e1e98f2a45b7019c6fd4504c4426166894c7f6296c833eb75bce2d92f5a62d0c22f7ab6c0d1b31d59712fd8a5aa3923510cb21225b7c87b695bed32ebcd637)
(pk 9 31 0xe12921e06b29598f7f708f038cf8f4b5dc529728d490fcb20fcc75985337b27d1317b5e0fc79bbc7b9ea378bd6ebf4d20971e598381658e9a48fa8e2f6689096a8e521366c7a8adc3f5f99f9487bf63d6bfb311fae6b3fbe19c21221faf888bfa7c1f2c62cec7cc2e012492c1b693dd373199faecd123d27f5e67a6f0c8fca07ecf09fad72c8ca838f51bd7165f64a35dafcf43c3a3a96f763112c54fa4ad78b4d633f5c8794ed4fa25ebf64352239e81d3e3abb1eb15f426d92f389c4b2308dd167ee79e62b098d647a19ffb519ecbd76d6ec3a9f629484d9aa2a111a6a187ea9ea10694ce906d1ae23a5292969597fe19c6fcd71ea7c77294f7fec9d2ced813cd762351b6bd4fcca57ec3013bc63964f72935c74f730a8d0b2870733d977f875f76431f3f0c2cc943b966ccb3eed3ca6c641daeca00e79799551db53dc860d2ef3d116d224ed46fd494cec74f74446a79bbc1bae3ccbc27312ff344e48c647945074f81ff754279a6e590cbfad72c9ab3c0150a228b80e227d120b4256ec71d29a22ab24d5885c86da804623d5a63f0c7cfc304e6f097ce1296bd8631ffbed)))))))
(pk 0 0 0x0)))),
(br 102
(br 156
(br 172
(br 174
(pk 9 27 0x49b509d8a49b1d3d3e053eb9e4ec7538fd3a39a9f4e328953e63044e63aa63999225ab1b5d27b9ec0ae34f53990da564bb8b3d5663c9d89e0566985d37aa3e4b2d05653564028724e4b3cca8e9cc2e5eb7a9ddd1d4ee1d69ea42f0484dd7fcc93247cd4fe431c4c2ea774815b44f67a445aaea8e63ed489ed6f65a1c9ff19b49d56a7a9cee85a913dc2a3513cbc2f7509e3ecab16af929ffcf9131dc8f89063752227717f8cd8d98e184192e7b93a146412f174c5594af95846735f99763798efb2503c63b8b187508a25f202e2a3af906ab7a95c25f5d303d9eb7e566cfa25b199a26173baf929812a99b39a3ae2dafaf91222e2f966b7b6832f0b26c96da08e6c4f32e11408a3c96b3c1a9f55a9dbc6327b3ad7c75bb36978655c9bf926dee3aa9a9c9b131ee36645b4d99785d1)
(br 134
(pk 7 27 0x10ca433b6ee2af1a1a6e3aa73095f4dddd499ee5389a7c0bcfcbf282f21eeebe57c5d7ea7832bea6092beee99c64265362a7ca7e82a3ce0d5c155f95c4f8d32db2dacff531a62b709f44132ffeba85ba9daef1fcea06797f5ab00f12d93aaec53f56ea70b94d954467fc68ebbfafff9)
(br 194
(br 238
(pk 8 25 0x9e8db47059b36185de6ce90f9ac3299374f00eee7367ab80a3e8e0ff3666832701a3ebec757b01ff89e24d104ddec32fb7d31b3c2f2c6d6ccb49bb719bde07761d3acb21bc66a77cf83b36924d97a4de3439cda140aef4b1493b3c26a2c33662f68e535389e53a8b34bfcad18ebd3dc75110b3dc89e5c5abf119cefa9b5b836db5604fd18d86063ba96ef0b14e268ca24f1eeddd2230c2164b5fa94f6b71393)
(br 222
(pk 8 27 0x184ce7dd9e6133e6a9df27dc76457e24a59e3af423accc5889eebdd18e173970a85abea311a1c66aef2208f773a48a7cdde91f74dc971f67b9dd888f94448e15df62ee74f7749efa48610ae6bcb88c474452c9bba43ae6bec07b3cea1b9b30c135167aee57916d46cf6afa8d9511a1f473471ba7772de5fe944734dca44b0567be71bcfac3cfa741b5dc4ea704ec48550e65aee2726f9fa388cad68c1a7b74c99b6ec527c8594d5f51bbcd9be89e2bed12c541b2d)
(pk 9 28 0x4e0ee345e88f264b9028899c9bbe9f666bdd4a11c433ecf74de6cbba6e5f688815dec689ebe0eb6beea89f6fabb68ec6c3866f8d7f0e239eecf6d5395c0a27bbd265f38d368e4663547fc85668140f09299b74a6e7b92eb7aed26ef68e12053a6688d5ccd13618bc135309d97fe4dd113c515702b14a62f53d373185a9cc553e7bba0ad204865774afc5624a9605095ae92d2bf0944e4726ebebe7429378d09f0cda59c5e817a383069a45f40bc6a89dd7fa8c239b2d02e5dc9722f1aad9e16011199a26daafa8c05c8be42bdaf19df65491ef5dd5f51969376695c74482b43b4f0ab1a1b8563a4b8198f7da8d1df496d33956241b01e6a8cd80b15baff8ff3dc48b54423ed2b90c26f605fbecad8aa7a1cc686977fd2ada3a8d36631db715d92a76d513258c7464dfb99e31257d0cfb8c677c75d27b29bc60c57e6cf64df8f34cf13db4befbc6766b3d110b19edf2c238eba42477a5feb36ee07)))
(br 112
(pk 8 24 0xa22739934bfd9e1a62b8f47069e7b2d8e2f81e2a618b8c42f908630a1ba584702e4bb1bfd9a1d8e4244e06490c58e96ef17b03863f7c3fc92c7122f13c2f170846e40ec69fadc3632e68e2acd03399a397a7eacb0c42ef06ec3347ff1898c0f0ba7ec702e96c349774cd77bcb92e4912f281c8dc62e61204b9a5a2247244544b2f892890d9669f81512f3c8103d3f63a66913d95a5985c938625fe78f815910ec722b61881f47cf03c2e4917a23d7a3980291d95cc2fcad4917a17d6611d953493ff9c73b72044b3a8ad95de3720d3866705c547905ee67be6a6effd1cc0b1847af44c2f2bfd)
(br 218
(pk 8 26 0x4e329f7123ecefcea506985f5d336aad3711a8ca613219e77d14f12ee8eefc83a939221cd88728744925be4fbbff2be897e2326dcd74d6f764fb2446cd7e7028344ee9b259a74e74dd0d2dc6ac9df02a14ceff715590dd3bb0853674cb421532b5fa0dff397cc90dc2d29a6ddd3e50c4257ff38355eba795ba10beadd44ce579306e5610f8abe73374f74945406f114467b0bb252e070b48630ad97c95d9e491581e174b5286e1891bc4b7b7e732c0ea33b8470ac12474b214045f10a96e9e52164c2a19c8e25aad7374c62f913c577f3492ef68472898ce310c5536dd02a96a368e313dab22785a929b7cb08af9cc2a961ba8cc713d3f6305a934a1ce8d4b5e8d3)
(br 94
(br 189
(pk 6 17 0x1f6a346fef1122151992b381c7ba2be4ef6a5146e6ce3b94547f227846afcd903f4df7c2e53b69ee6ea4d4ae9bef8185ead)
(br 206
(pk 8 27 0x16f0965b889d9a79178eed3b3d8d2185c265f93f46f29f76699ddee2c6ed29cee0653b2ff926131dc0aff678bd4e12da06e26721e48755c236d36a472b74c468be5a43b1dd95095ada8de59b5349ee3fc184e6847370ac0796aff318752e9b897bf74ce9a510f7197eb49ee67bf710f2cd86aa73385c264de695db43bf4860f1b54f257121b1aca87668f935e80611c2391d7c1f3a36bf763474ce8607cdb693a849b4b2e11d7acf18c4c5e5353c8823c92b8dc54ea57f99751d7cae2f2ecaeda79177473f212362efa15ad390bea4aee9d4c8861d53a6ebf668cf263211f88657ee0c229fa45026d2944948dfe7903c658e6d2617a21e6be3176e5179d5fe6589ade4f)
(pk 8 25 0x7f9f9d4648e81c9d95f22785cae0fff5f2a713215dfb464af865dd0efd217131214eb0de190cc2830ca18cb5f3aa6ee23afd030eaa789f5f323baad598f22181e590b1b0903ceb3619d379744ca3b4a068c4ceaf447437bf389e81f1a33b889e7b937cbd332b2cc20533a3ff7c0333cdb8a15d317be4f6a25377a9c062618be72c89f9c77437219f77fafd7ce670381d4481ccabd084bd635d31ddf7d4a566d7f8851b77843463ec8d9967e43779ef0a218bb881a882fcaea40e77634a5670764a9f84a36dac6fd28e445f61589295b3a446303a8a94c248bdca52952f569222b8528c8431cb36e67193)))
(br 254
(pk 8 28 0x21bc187bbebe32472bf568471985492048f848dc27bf12545ee05092b32590b363f8926418b3188631f5fbba25fdf498544b0a84f03bbc57d2d86574dd56acc651f7c8eefbe860b4c4ab2389e8daad7d518190293c682ba2037251f204c91b9675f2ad189259513c0dee25dfb1a40f961549ecd224855868f86e5713dd474e709834c73baa2c6afdf7d9a06e2ef0a8ad3e2f8378f91d3693bdd3bc57fbd24277b8ac9bcaa2240f4616a0415cd8dc49321549827289b2047556efaf8c8ee86fa72e7c92ebd0ad276e11e941521)
(br 34
(pk 8 27 0xa96b292455a910ad7e144ea355956db8c896a3d1dd3124c4377789dc5fe06ab1225ab925da7b7c8841567247a64963f713c32621b8963174e1457c925716b6bebe615d313cce8fdc2b95a55b952388de7fa14fa49657f8ee03c8548d3c854912a242fc95f577669627925210de0712463360ad7a1ca453f035168eff57a4918854488a8960f9c544b497d238c4ceaf51fbce3428371cab2caabd86f086dcab6ac46f138d26071266dcc49a5)
(br 222
(pk 7 23 0x32c964dce5cd25fe9f12eea473dca621fcba79449a217cb4a212ff74be59a67037177ba776570b59484258f385d9b96e639a6e7b89ebe51e7835d39b1243bae6675166995a4e2d2393fd329bbe44c6ba6cbf408e62e2935e9964ce2274d8a81518a5beaf9d56ab2a35157c4f01139cbf3125a8dd37d0ae57ca88191c4b2d2b896159bbdd)
(br 226
(pk 3 6 0x31abe71f62f40aa531)
(br 230
(pk 7 23 0x124a8e4952d8d315bba66713937730dc8147ee04a58472b25a66925aaf9e71be5d3654af8dd244927a6c427bbdd19c373931c31236fb2be4f494bb7b271c8ba66710896a8ee989d5621ab51fb91c0dc8f1106f9672e08f5f92b44912b4c96355f06338c9611acc1a2f75cfbcab06e999d1fb91c814d22be37a328c555e8bd)
(pk 9 39 0xc324e7a145646c770f9d38d4472e86f74d0b920785d2c159101a5761b956d58c57ceac84371036569ecb34fa5aac6225d240a55a1a8fddde0dc92e98c49c49455fe7b6553f0b89eab18924ac55b577602b36ef7d1fc1b5f03df2ff654b31ca9462812382362b92915b8c472cf03c2e96f913c5f0dcb42bf5699dd3159028fdc2a47519902b5f13df27b4378bd47ee598ca953eab4fc4231076be939446f254472bf31d0a0785cf692a4406924810c542b5c47ce1b897115f8c84a9fe8e8fddf2c6938d241b9258d1fc1a12be4570acaa94b3238925e8970deb774c4ad1568abbd94a2bf275473be3f702b373ecc94be8e0a82a7d2dd2328555a94ce034b2a9f81e1717a86f2cdd31889e428ebe7564370efd1c42a30dc735f56595494f69fba62498936da2e0ac7eebf13c8123a691222aa310b2492ca9f1955a950de2f4b311ebd3264c5fb9252d8a108559b4f204217d2ad0a93d7d461b9f5944cab4435ea885cab2795df25b857686cc555689c729fab2ca81ec912d242ea331d944f17d22f92d236fba9f5b995245e86eca9028510bea94ab447a333cdb986246f))))))))))))
(br 187
(br 160
(pk 8 26 0xda29973e5d1eae2b4aff77b3c07d243523c555e09df4e73b34efe243abe47c9e1a2efc644054b21d1f00e4b5c8164c57c8ea5219486f925c8c41a0b6787cecd39c965287f1a52cf816ef9b865360ae49370b175374ab930d1f1a9d4c3d8d6484a7d37873a0a89cb480740e8fae4ba6125a7c1f3686b8936b6535584d27d33bce2ba2f13cd9ff4da6eaf9d4ae77cf9374f9d1b7bcc709854961607c0abb17f50354932570a83e13325d44b8f09086ae5b9b3c71f1b5b3de1729190b2ac6416e252f5ff0cae86616a196cb6949df4ee2cd2712debb60bd0e6e9f731b5cd9a2b714994b253643994fd86236d9c4575f0af649a73e4386a6e57ce84724bef9751f2583fd37e72102cb69b9ebdeb94dabe2119b7)
(br 169
(pk 8 26 0x21837e27994f92c1a9908a9ccb129b84f5ba442d86f54fc27abc31873695e59adc358710a7c96135f02d7f8d2fd0b53aa3ea718a8d373dd3e5d634269428e09046a437ec682b4a41f1a44af57cbf2be6e3bec643abf3e0c61def97f7f04304c69f528357fe21f33a6efbde6c137b5df096c995357a9664b76653513aa96beac8eec6975374f8114f86524a70449bfe493e1a9372fd7d04d1d7ec736dd93f10a8c724b7ae197f6e00ade4f20858c77f13f6725e3af802cb9dd47c8144530f4dc08908ee002475bebe33771cbe42b4b326fe0a88684c9a32ee638e547360b5babc278be3c4dba77e6a35161b1aa1912d)
(br 139
(pk 7 31 0xd53665d577e913a9489d1e6196abe535185c527ab9a9586af8a4cb355c9b9b83096dfcf9054b6f36d126d073d2630be44f3ba533aa6ec351558c937e34310ce6f7369795fa7002a3719b138999a30b98597e9b67b68569ba54fa9ce705b1833c8d56b78bc96eea3db28fa6c16318991b5b4f8b6f7bf53abe531395f7f035c54ab78b526bf96c5dda0a19bb)
(br 145
(pk 8 33 0xda86089cd760472f68afde8d546136c8ee752ff1eff5bcafde6d4b0b5c46484cf9309027dff22e8cd3897ea21d5811512e89e16478b465eee99de136d6f5762bcc84885276e0aadd5f49b1a578c5ce719b1b2e6bb8eee2320b3d92e564d89c5aab4f8c92e7ba4d8d6f4434957c62ab57f5b96d4f4a2fcee4b9eec6ba629db9ecbf316c9777717f320a5fcf97f5655b38f724edd56e65dc9c931dc9715a182a322187d7f47aad56a9d7e73a5db)
(br 175
(pk 8 29 0xdacfde90fde6593dd333a3d5cdbc5422d3697949ee6dbf32c85f212f5f738625605e5710ed23a1ccb8022e57a4c5b2b51b89eee65fff84623a4c2a49d7c5652a3219c7fce7c91cc5ec30b0afde40b16aa78bdfe7ba8c57ef4429329b736ae4cefbe0b15b3c34afa8c5b21084056f360bdf2e25b51997517ff785f92cf369cd5ca4ef213bc2c2f4e2e4efed0aa855f398ce2b39b8a1a6dfeb764a9e94bf054228bdc5760b157b5dfbf81154ebf07ce6ff7c99c4ea341602ab97ecb2beaea76495e0899c16733cfb40b7b8856e7977fe7617ba8f79bdb)
(pk 9 27 0x3a642dfcaf57d263086adcd9ef1f76cb6d7273b1a676e374d26b77b9b661f8c05e5abc7de53069dfb26d8db3ba34cef897e822f29ae526b751a0b47a914ae37ef518abe6c95f9b0d77a4cbfbd42d373391cdae261ab02fa4a30b7bc2af189e7384c24428f3bc42578aedca63d55d429f2905cbd4f410585708adc825a65c5fde16abc08d7d57b5267aadf6c2be2057f21525efc2bdb4a26cd9efcede3713baab29cd12e73a9ecf7f8bd268f09098adc4a6ec4b0995c2d08bc6db39d4acd2915b88296e9b179f3e328d2d5db64a4e715a4deeaea7b6afa8c531313c259292817775d99bb4f388d7c85e576d4251b31d5f51aecac6d97b9c9b95dd54a510fdcda4202bc66139cf704c5ed95f995a6e3dc402a9ab432dc827fd5817bd5a8e767ce2f36a5db2615294d3b98da0b47b6dfe753dcda6d90a3d2205fc89e1364978a67be780bda24ef3276a0a4cc34e3de6e9b1ef3ee2e639a3c16912d2ffd25207caf0d27))))))
(br 167
(pk 9 33 0xb4acc2ab25cb6e98072cd0de61ebb99d0a65b3afd1ea7924ac9f7d5defccf59b14f7a7de25de9c2bc550856da989ba11d3f94a7ab47754ec95184d8afa5b36dde15261f09c52c691d4261ebb9cea7bf38c6be57cba8131a2d81c7d3157c642d6755a6c9f9340e91658704d3da9f7fbcbbe99a550be42655e34e37e037fab35f7ee4ef168284719213d4ef57aa36799b73c66496a6c4eca77b699084eeaf0916f2790b557c62ab4afc9511947a44a59b3a6c92127ebd32895b9d026fb3e07f6c642c57deb772bb7a9f94b4e07a44741666891c48d263a0b797096693c051704a9724afc0e3fc490830c9e129b4288ebe137d0b96696e331cc3d224b52bc4eab710f80bb61d64abee9966fae236f2614c6e7cf90e13c3e6432fa1372559770b49fea8f64f785f0c93c568fb73f9937f)
(br 127
(br 161
(pk 8 29 0x7cbe53f716045da107c3b5fc024fc5d93b479db3697a8c82e74dc7962ef5fe5090990982c255618a435f52be5bd0905b24e85264260b67c99b416536ca0cf82a2d2754acf3f81f09d068546db03785737286eccbb0250b9d9d8b3ff049879ce7fb1d46179f8792f36c4858bb0c6beab259974fed20bbe73bfc9f9781bc2ea34df143f97665ce7dac536d5f2f31c43b88fef2a4843cf8c17f20278ded108e7850fa1cceddd67e48a133e1f6bfdb608aa34f8bdf20b3be269373)
(pk 8 27 0xefab3fb6c79097efab12e2625ce816b6e6e985bab25cce5a4d9ab5295dffba43f8473985f11b65b669e5c5fe3a73b9829de39cc357261cedcac05984cbbb311b6c56e9ab23a1df50b948849764b64fefb81fbadebe77b6d29e76d3ca885ba4a5b2c346c732f3be6e399d1185dfea357d4adea1d933ec5145fe174f88dbd6484d5b2d227dc56e2af8eb18db25d26572db3dccf6c531bfd76053ee8757c461764dfc244cf66a45370b7336d2947257f10abede9b59a25d3de5f604b3c99df72c54115938ace483b962ea5c79fbdb673add3fb42b99729decdcb777b2477511a94b38af466dcf7f8ef8756a578d5b65bb9c355188cf279cee24aea7ccb9dffea2399fca4840bbfd46db52e4ae5b7e403f3cce156d5d2da2f1d31858f9c96f42b73bf99))
(br 122
(br 207
(pk 8 31 0x3bc649b49b18245e010940a8518c9c27954b5f74c2bf29d477db0ea5a7cbb59ac9953b094442a2755a7d38d0e52a2bf32bca56dcd97412ea2d778c69f3b7f1275f659b995fbe08f5f1690f950aef258ee5d3126cc6bffa8c67cabcbfc293f111dca45a3af57f351a6efbe2118d7a77a9e2f30f5598c42854dc0a4b2d201099cecd6da4c4f8d0cb6d565d2957ace1943032777667525bcebf90a4694a223155a6ca25b04437a865c6bea5778cfa785c96872d01e5e52cf85a12427f)
(br 197
(pk 9 31 0x650bdf768ce2115cd111cefe13fdf14abc490061cc4ba5184576a7946735b17fffdb11fbf9b94a9f050a8e726494622770f4fc1f850289e1d948ea5ffe5786eda5d16d24852bc62a39f2959c0fc13200a98642973192d95e1349afe7929cf8220527f6d3fca8cae649195db6ba6933381425b6427fd126ef512db6f549430e692617aa95f5562d5149b6ebe05f7f39cb484c961290f28f79f559e44e3cbe4f90bab2fa793dd3e2655ff9ff9d9954ceabf96dcc739ba4dd31dd00a4d34c250441b2bc0a395589d3721ed80a13e472725d7f2da4dcebe21886269b9ee73a4cb6db1900ee9ae81ffbe2bee21730f7dd20442153aaacc29c64742a2201c969b9ce2d34a5b6da7e6209a6d9d9ce5b16bfceafbe3142a7df7d4a5676318d569a6578ee129ba73abecd51605b64b9ee9be3449aee2d3aa6e7740d3fa2d79631a9eebf1cc6351e367ccb21ca73e435d08d82a214e54cafd2113e637d239eb11544f9875648277fba1e58d3f0966a89d45aaf6fe5d85f4524bfca21d373e2d178545bbfaa38d526e9b2a8d28637332742d10f2a6cbb3239c64b6611d11ae29f8241e9b6c73a5127d433fe7f)
(pk 9 28 0x64af98c7537ef0ee6b29b67bbbc59b39df9a18a5c579cb8546765488073be151b51abd0bc38cd2d3f862f932abc74cb98b31fce6514be20c566492be85444b79431323fcf85a9109191b81292ca99c2b57467429247fe1e21c8532e1e054f98f4c676e627445f743b9ec46c6b88eacc2f4077e74283667205d370f0a8afaccc87c19afafdc9665139e426c61285d9d974e74fdb7945aaf44e856e82709544b6e73e1de9b1a3f99c4bb0a8c099d425634f6deb6dd333a14c44b348e0ca7d976b35f2751d328318f86e9ba5c2a7551a7c8f7e29a8c998102265f7c5e9ba1815b7e15445e35194cf749bbc5e598e67449fdbb028735fbbccefa621707c925aaffa89688a23bd55e854ba01e25fea212b8b3b338144e9f2fddefa5e1fc046475650bce84ed0a053c84d446a429fd9643991bd2f27ab4333f288e8c99d5e620e8455e85cdd47ca402121bbd43e29d190e08823f8bb5ebfd0a62f9635bd11c3706e957f)))
(pk 9 29 0xe6a6a7a89d4af22b710bfc5309cfc6ccd482e2da793a92e7bbf9afd6e214327c15865e489fcc72d81aa4b15457f6d3cb0cbd567f33994d467d965b0ff6e2e0a7225e315ddc57ecaa3d96da5b5b8c2749e42add7fb65fc0bed2910975f4bcc97f16d6ef70ab1abbbd4863ac668e0c2aee6d913a846e3dd7dd1ce08b4f1ba4f75589c5bb533ffc23a19de130ba6ee2fa2d3dc9fb72f4d8e6bf78f88504f7fbc8121bd5e5cfb91f4ff8c46f0b42281d5e8a7371eebefae945499ae1e08bcba6e2d2daac4eb75fa3cc4ef78dc4a617158aedb432936c3e31cb41493c331827ef5bb6cc66473c50ab386dcae6bf3366e5fab9ee5fc999aee8eec16da94ca65578af9b1a82c63a6f7e2cd5f31e58afe55944287496189e74fa48b2d7ce67f1cedce2128267d73ef6dba67babea5319de0a5f896afed5b25f97f04f3e5936877789e573ceaf2bf8605afcd4733dd7ecb8ae25bc6afa3cf2c715ecbaed72872ee69d26db6a57109abeb97d7a8147fb7311cd7f560bc365e343516abbbff3b70f57c974998576aedb7d428840a097698dc5cc82cd77d5b399aafbf386749b197f37094225fc11cf6d86ff79752bbd7f564fb9389))))))
(br 160
(br 180
(br 122
(pk 9 34 0x1bd37a06a23aef9f07ce34d623bf5ef5a70769c8e439e60f37acf21e7ccad3a15f37ba1d5088d63077f88b6bcac0c27fcef57c934927640bb32988ebdd51538699af63a7e7a2ed8edec453f3b8ef54e7b7fb884ad7349f72b4a6a37a1c372f9cdb69d7a22813b67e35f7c03e543ac732cdaebcf3d64d78d33f39ffaf9284e9302d7a634ebea49688565de34e5041abe57cd8e7dd78764a87239c5ead7a4ade8741e8646c771794cf73f1ec2bf50aa9e7fc3edea9bd5649ff9721dde8b6f4ef3a531780d2833ebe73bec49b88a6d91c17e5a7197ea9fa1c1e43dee94f4381e88a2f7cbd877fd50f0721cf97bff8f82bd7b3c25b55e854a45f1d33e3640be4461a67ffa93c09efaa6f992b143bd3d5f18bb346c92d896336ff1e82a3ba9d4462b1d78c746f6929f7ba653929de6b4c467b4b10ac717bb423af333)
(br 113
(br 136
(pk 8 21 0x3be767afd53b9f7f0cfbb1f0d577eedd9a489d8e6e8be820a93c4613e1c964589f8b1d196384834bb431ea1f28d5677eb1143d2ef5e9f13a84662f09fa0b96d9dac56e3b943165bb5f56437832055f19786a78bc2e79c0ca7bc807286be64a145fd0564a23ca87b44c537d84f8a5600b1cf215ad99457c4a2742bfa657d77ac556961997ca28b430904e327306bc6563345830cd164377a1bdbed8622d422d40472124632e7d4b398bdea3a49bb5d)
(br 101
(pk 7 22 0x9994b6828b1975e49a766585cf23e64e3232ec3e9c6ae58481f9d8d1474d9cc3e266e9879484a9e9b8be963d3bc0f53ca465c4241bbd1174ec329fbdea71d53c8f264663d79c6544dc50c27458c834c3d94043209daba6ca7ca8529ebe53b2e53f17d1ee281a09e9f4b820c8b16d11024bb73bc651688acec5b16c4eddf329744c13eaa18535dc55135418736e653d097db9)
(pk 9 32 0x187966532f540b1b513c804463b8b556fa33192e49f35ae9af3d3ebd8340615198f958d613116b7753df72dea2f1f6e40f1a06a9ec3c7d8925df0ce8cb5765ccb0681a0e14bb890b63ab957d902b70f888b869176e66e0ec5cf8cb2b5c8b49955a8b8b2be9e8d9558f5377d4109ddc75ee1ca135f1b09d74cb8cd4f55a6f4e88a125ec248543dda4eea12eeb2823cdc8ebec394fa70930f95117e43b97542fba7b2486e8d83586c70cb8310f0215bcae465fddf4e450d3b547a4351288645c571353dc9952c241ac51d5b83c2b6513a6d5625db29b13b6cc29f0cd3b020df435890687a0b9dcefbeae40b93ae80f53992b8a66e2c2f5162e95a1d72431a8860d36fa1589821590e3dd92d0ac5bc432078fb337305615e594b451c77c4ec3bedb0aa6faa1149f871dfc68bb620d577f6a1f63457bd0ee7665b9701a19b519a235e56ca4e51ab30c0fe529987f7d3e9b8f788ef83c45ed59425371d1ea597652a2570ac963a5dc6ddedf6e2359114544797d98276e2bade5a3be33218ac747a2d0690b94642e9bd3c0fa7d0ff24f)))
(br 123
(pk 9 30 0x1ff1635a7c5d43478cd56ca05355b51effde36583e1bf0f7df3be3eaf8c5ea614b71389f621e532aad1f6abd4f4664f15fe46551605712edc8eecb0e0f72a3dc4ea6a03c344b9b0aed7a4b72533d97543f43bc9e614b2cc623d1a8eefa3cf3607be542877ab28cc1a47dcb9813c58d5de3d157155b2a6ef9a71eccb573883eb9ff2e41e15ee6b27d65b2a3c554e24022ac7fd861b9f706bd5264fe59aac2cec9eb9565f29b7db714c57a710e156e5bea83e5b82a88f6639742a2beadc88bffab175fea729a4c610d61a846b55d6a55917fff23abfcd4ab0a8378f06cf8afbd37ab93c975424b55ebc03ab22ddf62f51ec49fe7a0d35faa29ef4cbf96293c27a3c2788b7c37f89e2f48b6ac11a83c45d3b778559d985ea61e6f754153ddc80f2760d712722d040f06cd88296a750a1c0b948b177de619b96f565b04a1a0549a1cf9a115daa86045a22dd5c18ff0529f29d72765db2f11f3971425abadd0e17bfe357cb2b7aa107994b78b62cdddc1213a0a7e2d947a060d4dbe50ea171737dcf)
(pk 9 28 0xf214ea85b32ef53e799fb29f30c1ee24b1d77c3cd5daa770ee5635e776c94c97166bcd49bdbc0aa7eaeea0cdc9799e67d3e51851627650d05e3c07846ddf57bb06ea4c3351df7b3cade2ef5e1be788c33161a624c792c4bca4f027aecf2a75346c79a7e7ab239766db1ab0c775081f565392e009ac0f30f2bc6b17f700cf3d59a85e88c2d394ac05199a95c4b7165b157de3ff14f972ca7159cd0eb96f47459a47cd97165b81974c767ce0d756276031adde82cb65c0302d5ed9071e72e04a7398ea824bb88acb1b706b6597fcba3a522f03e3c3909e11d0f5f3521f6d72078c3f3cf1b2e8bd53fd0e2ffa779cc56bb88e791ab3b716d8144b5cf8d94ca873a1d39fd5b0159e9b8ee09dd394f076f42b27b890c57cd4e9de03cf718f0d6a72e92ca72956dbc9890f6c327a9c72a16d215566881e95de332f77429ce1c4eff4452ebb34ddbd259af438b8d88eaf4434b17d423b8aaac0f7fa9ef5236921b8350e732e8b995cf3283fc4cbfadb196ee156389febc56f5b79b02adeb88ac2e6ced4748752339b0ef4e5308eedb63518f445e37b9edf6730a8ac7526a75dab869a0e2593d727bf9))))
(br 186
(br 119
(pk 7 19 0xe60d0a3106b54caf53d5f9c2e4bda50f1b1d5156569b0c2e2a3bf51cc74453d444827300e888e89fdae23a854b0e83d86ca8f3647b22decdd3f2080266896c80e15c4f53e09078a6227996c53c19083dcdff4fd47248bdb5080696120d50b0d9522e2dea9dadcf347a225bcf)
(br 188
(pk 8 25 0x842f4f9eaca7556e2b77d07df9cae563996e7aa1a8ed24454428886e7a7fb2a9db5e307caf13325ebbd07b94fbb7a8f2db343ce53af55ba4c4864c1caccae64320526154b4463e0f95e2f50a1da73249e0a80a8bfc5aab139f5b5cd62cd12f89944caedeadc64c48f95db5f442de993b498c893448611f7a11f1b7631e0e4dc2be6f1f09bfd0a3d1acb624dab4d5915d527eea71ac8724885951e9f4e9958e570289168c91f444bc5139944f7f8845a328f7d50b6b7a7b2f054268f7d10bf3a85bd635959f8b)
(br 120
(pk 7 22 0xeffaa3caf4df551645a591f3e88b889d6e9f93cf664bcc219aaeb8d4fb8a222b06a3d160513ebc4593cbbba97a3ab24e8934b1ec4f8b42837281aea83457068b5103c5e4f24b2a3d9718699e66559)
(br 172
(pk 8 29 0x3be5d89aac0f2ae2c2f273570c746a67a92b8ad5905f0ea263909e32b9937d8856e27619cd9e5a39d38a62347db22d296bd4ecfca42a199bbbc6195f63a8b4f9abc59eefb34321a888c544e25a030537410dcfaa4ba2d9a0d02e34e61df324e21d963971aea834dd0d320544be714b2edeb56168c8192d9e73b70be5630e5da0bd8593b3ba752b84d8a2747c2f877afd3686106eaddd4e4b08e43e2b710c4d1611ffc8b2b01b75950a877c609d59e37322c14a7ca43e689)
(pk 9 31 0x1cde71b4fd95afba2f5da1a4b42483aef544e2597d961ec4ff8964731ab4ef9ce698f11bdb9472e92428e656d16bd40d072bed20bc72e5753c49da4a51e244e215a72264fd2718b7e694b2147127d5698d30af2d09b3cae0658fd1bab2a136b2beb6daa0d53af9ce6c947a8472ac885074ff5e1ea2496dac916b283ffd4492d920516b6e372b4ff5bb6ef9df7481d93b48965e834c04c98dbd854e625bcc72e1bb0d8e08725b45afa63a0e8f42adce72535e16e4bee541a616da70e888c9af354ff0aa444d57166d23bd4db0a053a73e11c34ffcd11711e27f84dcc8b16c1b6836dc24ff9588b710d3ff223aaca96de32942bd4d5430a88e5fb868960a3db558d6d873fdcc490e572985472e496bc0ae2c5516d3a3d4ec989b9cd2cb645f10bce91686930eea824353e87ca61b5ea780d25fe4997a7300b353e30e5117fe7df6c1a5ba2c4bb16ab281a471d32d48941e3c06b7513aa3dfe7dd16d56d8bcc83a5e9f19326146ab7adca59ed7a1cae5de18351e5a4f)))))
(br 198
(br 159
(pk 8 30 0x14ed94f85d7cc7d88cf64de6a6e39ff8c574e75f38f7479cda2e089ce312072d1159a44f311617dc8aeccb5385dfe575d845f4bbab29b98c4439b9ed74731882c2add05e238d04679b35763df2b708b73ef3cb93a225a406860bf4cee9f71892eb74b157b4ad3f3547b259ef8977716911a8bc571230988e70d779179a444c8e6d59f896da163fe2cac55a5db817f24f1eaf6459994425ea1d8cba6537d733fc9e31445f3073d425cdc46c2c4694d4542caa3c4b1718bd4648691735d1222f45a3daf73131cfe4f688add3fb9)
(br 165
(pk 8 32 0xb6a9ccda23bd59dabd55a9d9ba33b446829b15db33ef9ef1a44e722d2c271ac64e75cb98eb88cb173701ebd74da6126e0cd5f52e5cc66d7a7e41198591efb9c66c745d9142adc6def1ce2d0ac35daad9536b71d4b19f05aa8f42b0f7ac730c152eab88dbd429598d3986813d555b28ac1a5d26fb43bfcbd8063aaee2790578b03cb65dada80e14d545aed6207b14eaf1866e70d6e6ab6505a9e2bed56ee22620a5cdc57009590a5e6bd173f3891f163a522f1595c6446af5977a28bbd6eaea78bd9446793ce012ebee4586896496df927817a5831d0695daa61b3cae262bc13bd6f37124fd22421b5568f77b8f349ecaebe71595eb37ca144211d568f7c9ce3a124095eefc68b3d792cd5092989c3b13c42857cb984fb70c7d5192bc251ec58307)
(br 167
(pk 6 17 0xc69bbd32db545d88aac9e8b7325d3e5b55b1ab31588e32fbf5e57b6eb91ede613e157cef503)
(br 178
(pk 8 25 0x17ee42a59e63130bd4b606b70127106cf59ae8b39f237af7dd2bc9a4028f1b0915aed9db2856155dbc6315596c0e3e9647d0380e2e55eae81807139348c4af6101bcc0aa3ea2ba1bae4af2693cd9d82eca138d6ab5e39a69613c0709ec25b6e91f3bbdeda96067980e440772bb0befddf49faf44b1312d5e05ff73372c6cc7ced7846d2c55b4f33bbde74c3788a02d6795042bac225b1e51c0a892bc5ecedaf0ba3cfb0ddcb175d39118a2e312daf13d22fa9f138bdf22a2ad2eec5f63186f6a97ee40accab2bd2240e541dd2d8e15966d58fc68676815d156bb8d1f6f9338b)
(pk 9 29 0x7dca7ef209d1388f9bea96f3e41dde0c564dcc89734cb71901a5b0f0cf83abf47b13d05f4ef4b4fb2898ef82f318d12c034b1b884f69f15bccb35d57a06efae39e2f04bd8853f046cd7282cb2bb7a41889379f2bc96216bc571f05d12cd2d89e3e4d2ab35fdebf72041a696889ba0606eba57822b4c240381a2395838638dedc4d215f0713c118e2a9f48987a229bfdd057a9783a455679aead32694378bb9e01c59a7e223cfa6b76f4af330494c53da01f05c456169fbe41989ff8661241da9f09ab837658ea7f55af35e4bde8888dedc9e1860e9b1d0e5daf2784f3306681c9e07d32f9a04230ed8eb4cd789faa3102a7c0d7eeaf42e2b1d66987f3a7e6392e35cb9038d2bccadb9977a4b018cc25aaef1599e2b5c5e619c8ae70e2c59813c491a2f0b9e709daac9bf79b59eff77a9cb6050350884cd3f03c6bc2575de217b8b1668109e197b4dd7d1d58d0b656bd362150ae84c58308bc9e333762c81af53f03e224dc4fb70ce445b93d5e0bdc93767bcc77adf3c4f55a7759a09ca9f1d33d668fa152deb1b)))))
(br 228
(pk 8 27 0xc225cc4372ccb69f139e683b259556426e9715f1b158853e5bb702ae463628733d75d31745dce7578bcc2ab4ba4f09f074fb1a323d656096e7a15abd362147d2dbd2cc212be087b9212cf75e1983b87ba679a1d1b194164f9f9763d31df4468dba613b2cc46a9d86215c9e79520aea8788411593dde3970bb2a6d5e368acaede8ca7c9e09e878b48a3df59464bdf36247c2abd09e470d35c9e65d2cc7baa64896af2cc13edd362ee98c41a8741c676c1e8ac0a1a6775d36769f4b3e7545d3ade84f9f8ca850a3115117bd5babd42854b311cf374ccc712ed88cc07)
(br 216
(pk 8 32 0xb319448ad28ee98f3614992e0526d560d444f40e55db8e66215ef37b3696a5ac4cd8f84f3312c7347cb333be9831596df4974fd14ad654f633086c4624e870ca2d6e312dd5e22dcee507439457563c4deabd309cd728fbd50abe70f9cb3d5014c2fbe4b578d074b1ab2761f38bd429d51ee29b15836525caf2edf71d58992656e5892decde869bd8b21debaa0275e93ccc2eb7a2141f54c2c947c1a66aac56e4f258546b4dc43ea5bbee58868e96f1617422bb64add568510b9827eaa6ce6678d43)
(br 159
(pk 7 32 0x8418ae6a07027738be9befac4279bbcb96ef622ead5e37724733582760a374734d8a88efab13dcf83cd5f6ebe778c0a2389df592c72dd2e5b22e4cab44e564dce70a5b855f72ed6e869649c7c93138151f429882ab97f974f62b4dcc27dc9758a7c4ea749be8c4b33cfd49ba3faa013ba7ab4782d37458fa27681cf6f3063ea4f219576e1e79362963cf57bc7a93c3464b133)
(br 166
(pk 6 28 0x16e5baba7c9f16066356cbb0ddea4f78df424c38d4882c5e9f741a54e5b039b9b60e45a04d5be702a16c457c11248e732ccf3)
(br 222
(br 117
(pk 7 20 0xaa5b28ae057306a1449a59eb7a41e98e6566761332b9b0f887b7702ee45761a9d6c4b71f520918c68e6869645c15cb7ac310fd53f3ad589675ff388efd3fe1c0293c27f1619cc7a43d5)
(pk 9 35 0x74cf5ab4288e7a0b1088c7a0c158b1cc8ef198e45bce45c1c4f538f3a0f56c917dcdbe8e65a854f8e7c4ab0c5abc60e2c5a376ad5685edd9ce7757ce5a44749bd5cd37cd02a27bd4f50a239750764a4ec46493e618b5598ebe716bc623b8b9b0d0a5602b888717942f51b21abce22b2bce84973713bfd4c427c0b627abe755af1aad9223a0e3ab915b87be9dd67675652bcbbd34b6f44581a5b28ea15d35b0c69ce7be15adac38b77b5e735dc740dea23a157ce1f38f49faa05e0ce718b9a6e88a9b74dc5deba2341d2de3657d05e110b10f2421aedee8635657b542eb9b27d41762d920b6525a0e157a93ec50e5b12c8b732bd568512789170ea7388310fd46aa1566ecff7a88625d15d32ef4438532c16de830189e6a22c193a7c1513c86de9789627abd0e72e1df374bb902f06c973195e339d2d0712d07b116c5a6df4fba15c46121ea89674e35639fa9f56cb12ea6e05a58b53e83bef78735da71b8ae7b0408ec42765785462ca0b1d7a93c7a59a84e643ca89355b2a58cb8209a596716459695e710d31b4e0868b494bc97d31ab6de8dee340c475f38eb5e8557af5325663d35e86217dd57b))
(br 182
(pk 7 22 0xaf4868530f3cd375b93edeadd0a2bc68ba4bb7a2b30ae4f3495d38d8ae0de309e8260c8b036f53f565b3fd075388534cc3d6e3de2774acf5e37ca7dfe4f3098dab05f2abe76d292abd31aba65d34d074dd73ea31af6b37d)
(br 204
(br 165
(pk 8 29 0xfbaaee6978c25f745683ce37df124bd0dd0ac346c57b90ba29930b03d0a3bea2ebd5f7710cbb9a36f521184e6d7aedbd10ae5371d7c8ac738b1ca0ee2c71ccfb3be0700b04732b1d3ba85579ea12f62488d3741cc22bab0495683c90848dc5db80a39c5e53684807eabbadce6b925c1b895ad7858b10b15a77f1054977aaeceaef098e8bdc56f1b38e49ec4ddcf29b56c909e82af5489df09537428eaad04244115139df428fb65732bdc54ec42b79b)
(pk 9 26 0x3d8f4fa2d13b2d1e1e959df4e5d81cb735b253e932da0884b183805189676eaf20720b2502f30af61289ec88b770f81c0a9341c42824157a466e3ee49d0189e275147b9b28278af8da486985c5a6385777b255e5183b3b8247aaf5e9f20e42270c91277e356e5de3c16af67617798b3162139f6e2115e0ec93ec27b3c9731d074fbc627414dc18169bdc8bb85ca456138b5634744279df4f1e760b5cc6d45e61a6839fe4f150c2f35881bcdd2fb65676ab415822116963c53eb913f4ccf3082d7ba215bb889f8605a4f3ddb89d723927e0b6507189793709f6e0b034dac442e29c61bba6ca1581c159d4930a83b17798e7b5b80d6f1b2719ec96a810ee0b6c8847d87653445511ca4a81c373db28acc7d79af588845615aab3dadd770dc8140f8d619456e62035bdc9e93e27a3d22af58d15a69987a07204ea9b8fb0c70dd45a8ae08b53740eca58939376cc7da7e719970cca623ac6d722141d7463aad17a4793d762bc482a7a56bd329e3605dc973c47d84efba2d47ae47dbe8b82f277d1095e3ed767f89570154fb0939580e6c419471f61b90741738ad3f565ce5738b))
(pk 8 30 0x208579ba4f41d247b051b034dc7da07108543f33bf5eb92ec581673a6e2325d57ea125af74d4e92a6e2b8b0597407faae44326019e86a140aa2c1a4d0a4bba636a182d4e0673ae60aacc82b6f5458d3081aa3ae60988bb3e1902f66ebf730abc5a062bd5aa741c7a9f8b11957ea215cdb83d0f44caf62c9e20727d471bac3d0746c42b92ef120accf541635e63d82f4af158cb8a6e274fb5e8d8c62c9e215b7d)))))))))))
(br 166
(br 174
(br 172
(pk 7 20 0x11bba3bb4739c239f9d20b1dce9db1605ab84a5fb24221914c2cee8b41916243dc5ba82cb4e758985d37f82e4f7aa9d253384a7be12c9cd1dd1e62e32060555b3cf73392e67b9d16a59b0cf9ada83ac4e71184b51c12da1dc1621d3caeff15dd48ba2e712734da2be6cd9fef90ee16173aaed4a7b55831336b2a2d7c94fd)
(br 180
(pk 7 26 0xbf256e8faad29dfc846a56f509bd19538695c7dc1a122355b362869d834ae2f2e94eca69d7e33997ced0153e2f5bdcca7665cba5f675588bcfba3c24ce129ee574d89eb3168b62dd39d0eafcf75b31d7d80d20d539e6e917a0500e23a3ecf09aad62730b99db6270664fd)
(br 188
(pk 8 30 0x1ecda3257a716949cd7e175120e927df694a89d45ad90ad17a0e854fcceffc95646791508cf3616e9f2a1185c7e3269d69bfcaea8e735ffc9f2a75f8ee839d58e2deba09d8af0fa88b7a38f77bf4ea1094fd221fbe42c25d4ea8fdf6e16f4e1216493dceabb3d8bd3f48afc251d5220944ab817f25236abbb47dc8c3f4db173403c3fc915df2ac9242a63d3ef45b096d6f4b37cadd952487e63856a0e23278b6740aa3caecf32a8e47d39ccf705f248f639ba23a3e798b624de97eaecf3999c113ef36531cffe13d36de87cee96d131952d8ba6ceaa1489489ed91d0237e1d0b90c1f9950ed18ff2ff0b369b4e9687b7b938c2d933a9d765d1872ce77f9ed1e12236f4f199cf79bcd0b6176e2b3b44f0918e2785c1c18f63a575bfd)
(pk 9 28 0x598486ebdc0f6701db85cbb83aad921df69b4ca452664e52ffe5bd29e3196c732b5c94596d1e17799b4e6bbcf324d9f78ce241f59b2a02e0d9232cab3a71e7f4cf1ee8580cc2053384459b24e9b42583ae8e60d16d7cd1f6711f4c0b2ba45de157c9ccb742bc615779cd92911222f6be42aa722c4b25e61b72416cd7ff4d23d2444c85c8b06cd9922774bd556bbc18c24b8162e7b64ba688b29956d767be2bf78eadcb4bd465d2b326f7a17b7e3f02c2adaced667ddf536caa7e2e81b474de7abd7c8b36d1f9361fa22e48b30d437addbd79a441772d562cf283ef34440fde6f6912f40d45b27a60fefcbec45bcdfe2d74df2de8cb2dda4e3641ca799d2555a4edc5e88c931233bd91e41e2c1a2309af4e62e8be2f53f08d1b0be3fe98492403966853d9976fb4db1250b19488bdfe2f59c12db9661102d9506e68ceda5a589ee045b59c970642e485ff90f71e236e374c5eda9d5943fde96eaf5922f2cc5a8f3a4f))))
(br 180
(br 176
(pk 0 0 0x0)
(br 169
(pk 7 25 0x1369f0a94d6f17b7aa2575fb68487e8389e7b96d5eb0c4632ed74d5e9ee8265d4678e3c073613e7ca309c9327eae8473a7928389e15653dd5e96cd49f2062cc9fce6d4dade12a706ab574a3cc57324efcbfc322e0ef30cb2395d0616a35458072489e839ee15d5)
(br 117
(pk 7 17 0x5587d9258f9e67081ad50b071268de67c78bb9503d3fa719e839034e12a148d3668eae04ee9ff397fbd09c7f8049c274e9b84a358970603de8ded3ad9bdbf0c3e9dafcde86dee47a9c0e4cdeabbcc79b28bdaa8293034d30fcba655ded094b4b7a577b)
(br 127
(pk 7 24 0x99e60665491910a2642bcd5aa2c2e45994fd9d879f4c18bab632d94a7f49963e657b676ba85628ba6456ba38a9383f19821740fe5136284732b9703d3f2d90418bb0749daa2031bb072da9e131a92e1703d3f3ce49da393dcf68293277cab8f36564ff9f2497e76dd50ee79e3c4933ccf950fcf723de7bd)
(br 92
(pk 6 18 0x3f24813b976c6ff99576ca1ae9798f987cf6d07685fbd17593f4063d205f5bdab4db6f1e6f703688924f0d956a0b7a3d2cc4f4dd5cced5)
(pk 9 29 0x23b25161efcda222f4477df2041ab7b0d96bb07c8bca8f53de626e2efc498f89e01a49f29b06897853bea34450a91c40c58e6f91262ebd4fc5e24ef439d17ca7ea60cfca7e92a8dbd1781b2e345bfd5ea84b3c96d28d85d4b251b61b2c46a8c27679db2355db474fd7e2f29b7a3f41c3259e0585f94da0efce067babd0aac5d33d0f7e81541c7af9a2de91868f37bd31cf7099d33dc8c5aac8f576ca930694df467cd99e933e67950877c92aede49ed2bb1277a7d1ffc8f76f63c4da696f55c9b26f3b5d37acb2991eae83aff0c039b5d9ee3d64acde624abd6493c509978d2bd6eaebee96db4a0efce12eba810ef762489f040dca85142bb11463525425d13c13c316d8df740d8541f47107409190759907fa50902c6c580fd7a35a1bdf750b1b1241a357e74fce6c97d1f8f45b029f40d7e6e80e6f2c9bdf605c36ac4f869685b160325cf485589e5c3d9e7307c83e1a2dd2de81729623d031518cae2f5f8d5b69f1ad9d814fb81a695bc3d5980eec8b1f7063749c1a2f8b595926559f4de7b43606942cabcd9cd1cdb49d5))))))
(br 120
(pk 9 29 0x24ace91375e349ab23b8153632cafce2706d5e807127243f23f9eef435b9ee4089b8fb6d5886ce0fc9e3471fad84349fce0fe222484463d7a47df8af1218e934f0445b38cec60547877a7357c633a044eca1fbd8065786e038fc149a9cf6db06a2d6e5e81b89e324bf06c755a4823059545adc1a45bd87c13cce6363c7717a051383e9b6500eaf11ec4af45419f25116390ccb856b14c20aed9f75589d26175470ff5403ac41f06d6e2f55e23afc1b0a2fc8e67e987b8fe3600c424932338920ca6212bb1c258d823a60a7c75275e827e4c44334eb16541a6ddb8662c0eef6ce1a61b92527aa33f4c01e362b3047fea07c039edde855dc7d902b16493716ca89d1b6d904b1a788834db3bcbb87fb685b12d8072fe4c7b1d3096cf70aba6dac5be40a9b41d503eb15fd7a1162a7b8fd226ea0b3df229ef67747d58f6217c9ba8f414d97a58a6d865dede500d055ca54e1513a361fb2a3d363bd2f3)
(br 100
(pk 4 6 0xbba0e915fbe4b66523)
(br 198
(br 188
(pk 7 22 0x170e7f18f72bcd8239b214dc4dbcd6c3e65a2bc9e06cbd23e7cef26d3f7eba531effe05efd1ec72e96df7eee2db9c2f132bd377f8853e53510b6689c1874c32115d6699dfaa3efcf77795e5351366ceb736b34252bd6f56a70c95c130568b85b34130943ce641ed0370b5b0d53e83a44f72305ac73a53bcd4677fd011679be9)
(br 165
(pk 6 16 0xab9dcfb4cfaa6cf5cd02c67bcdb915f8dd39f1a1910c797ccf64704bdc27dbb39251b65)
(br 208
(pk 5 14 0x36cf8344f6d778ca0e1233abc92b77b0dc79df81bd3)
(br 108
(pk 7 28 0xf6ce757f80716c5a8a451e123a7b8375ebe59aef06a4d6e248ce654936f86be700e5989234d225b57805db9116757a3d7e3715e0df9cbb0917d830cef6ae848a8ce26492de4c468d9261a91f53eee48daf63ec2592088541b24a4df23b8d65)
(pk 9 25 0x1b4ef1d4987b86e2ce95b22eade645891e68b3ec7345a3dd23a2d4db24038448bbf08e2fc8e11673a71f08e8b49b246d8b5347fd1b425e6170371ecd49a3efa3a912fb0d2ec098b4fd38260e7f84f78c81a26ef306e341b7393e0dcd24c21cd3defc7b9d1e613923385779b2c5fd01b2a2d2249f931a7abcc1bb5ecab1e647dff7b28220d81b7b92e3236de62e99e671eefde6c9025db732fce91cf71d21b0de5f8abcdb67b037e731c3724a7ee0d55bbc972050df164d855624dbee0d48c6c675787baeafb0e8b64c03e347ce3cd4ebb7d6519458f3c96d19e85ea47b3d921758934c8b6715fa4abcd06d62cf0bae8ae5a64fd3366c9a68bbf0bb76151383493b49347cb61510beb27a6339f72d38b1efeac51e99a60e196f6e9275da51c15ab8daa3e34be7f92f43dd14e640332639cee1e2dbb6686e9b39b382c0692e01eae0b4db694c588d7474af3ddba0366cf8f71e492ed6c2aca8dacc88b6849245a93b7)))))
(br 222
(pk 8 27 0x222c6a099adb1ba14bb88faa70f7332a839077b0fcdf758621017af5742d72e9fa840d0b7e15e265bef38786b828579702834a65989ee9408c6ae904e6af4e5391e4d38394e0b571022f422e9a85742ee929c6e5f71606bbccd06ab25c25f4f45d1de0d220cf2b155a6d3761a0ebabb0f44a3f34af1f67b648ba77e68f71a57a42860a7cbbe613e2d075d5eeb4704472ebf2bc1b96e0937d22ec0c5eaea0bd8ba08ba69b558af7682acba47da871a57a8259a7c54e9851eed6724836f91d7e7)
(br 192
(br 84
(pk 9 26 0x1dc1eae06caa8d09cb3122d1660a53c249e1dd955bc8fa2a63cdcc278aa84750b17f958220eb3be61f35bc16132214decae0bcf1224f09c912f36fa060523834cb9abdeab1e674e58177d8e7c5a811bb5dcab8b37ded211cc9ea2a6abd57753cdadd93c2390c669d9bed962e31add1cb9b632f1add08849ea2a7dc5e59a7d7cf3b01e11a1133e732e377695f855111cb908e7fa044daddbd83703c2612d557aab219962e9ba7df609968279a2221e35d250ad9d3a382e13bb826ec0bfa37dd121b47676c6c599da9e7b27e093c27a0e7484455b3da0188bd1c4712db8d2cc643392044847bab0a82a736cd22f1c84d1142ecf41d2548d14105d459eab1f6d1c2e9cda40824ef0bcb1031100f11b7eef50bfd4e069f822d20d593eefe91baef095fd890413964f05c0be926f6cf62b93e4473bb0837e263c0881308c115cd)
(pk 9 24 0x2f984f13654318982704650c27e48273659abdd98f44fe69ee8c08ea785b27347abb2d8b874a7d51d5e88ac35652568e3709e267bdafa20e02b346492b98e76e3ded27a1472efa9b57ed8da5dcf46e1259d38111edf8da655606732ef6e0d3dd3e9b16e0bdb6e8af4e5dc8eef1ba3df36fc2cd92dd3a948bd9e17092eedc6e0fbb9c86f6dacd37537d253c869f168e75702c4d51d777d5d8f61356530f793d29b26e884fb753c11a3a89b6bf92a6c2efa3b8454e2a18c2d222f0a822a33ba3266ba66c24420984bd872fb45a13f31eeeedf8af4e0dfe9efa84f7a833ea3dea96e34c24e67aa04da42a3765986a8cfa814e62705afba704f6ec784fe1e1edb747511ca4a59b25368882d425f046d3c88da6d0b094de8ea7153542bc9ef18bdd1ce6153d689661b8b4644efaa12451e164088536c78b17ee742ab8b576bb8f592ab0bbda85f5360b85842a666b6647b3536fa0be9176f6db6586ec3da16b3caf7d648482d36736d1bbdef58b18eda59a2a1d3b53f50a7c5e79d9a88aecdf4269147b15ef2a47b544208af986ecab25b5590aa44174ef3))
(pk 6 19 0x99df03f54794c2e0b3ff2edc932748a7e2d7e0d3151ffeabf3d44c8c1efac1c0381ea19f717aaf51141c1beb0a09aafa45bb2cf50757abf650af4cb75b2bd5d))))))))
(br 172
(br 155
(br 133
(pk 8 22 0x5fc2fe489e1bb5e2b499b261bb2ef0cf7488c901bf7f8ac372bed55947d86bf1e73f12f5e5fbffd4c3b794a448430fb3da5e2bfc8bf9e7b4960d6d46a1b8ad22c313d76d79ee2e12f76bfa0855262b7fa459c57a328f48a36fb712377f5f99cea6151c96bd6f1c91b79d04a32365f30afdd2b7511703c014dcbf4b715174c89ea68e2b87361858e735fc0beff220c5fc5ec5d22fa0bbc4f0b)
(br 119
(pk 9 31 0x654054595c4b1d6e88eb13dd0548dd671eeee8dd3baae15c5de71eb5f3be4b9282f7f46869f0afd18ee0a275fa0aee57dcc628894f47d9c9132aa4efec997638d15c867758a026131a4398dda99cee886f7c2ec56568cf708722053cc61d1f0cd1e7c82afd880bc4d40aa1e4ec35b78a7fc1dcb57edc09d8c386b16571ac9d99c1e4fd110efe013ab68c77094f7ce610fa49de3619464708e97ea15f915f94faa8bfc0f0bb1c7ad1d88bed1d7f750c54371410ad5dc142f93e75bdfe874156b162bbabc67b93e74f50545cd9672370e9472be67b13672a17d91e6e7e74f9cf71d52710b82b49efe259493e70dc7711c7263995a333ab8ca7ed4eaf1984f75dd5a8ea8e498a674139ab57f85c32c150dc548c2f7314a476fe6a0c82c36d5a382edf611e48e948e479c859578d0e0d6ef9da2b9ee671d62c3b30b6b6586b78743a6a47c1b0d480fff3eea3e2b33adedf6ffbb8ae8212d897ba488f981ff749c30cea699f758bc6ca98e7981e27522b4ff6fb3dcd91d916d30cdc3666e315fadd4a2f889)
(pk 9 29 0x38b31d7ee9b895f84a07aeca44702bc6a2d7a9ead5d2f90ba454dfebf0ec5739049ab5e795bc5745a9308974e61ed14f115da3978ea1795c371cb5ee6c315c4a81df2264581caba07061a61c896bd9dc5074dc2553d7e0944df36236aae3f04a2ca7ab80d972e4f2f3b8917623dc4e363150c7b9d71295a40e6ce5e638490de3f509a9e6e922c25ccfcf36bc61e271065624de38d99c3b3cca617892a61f9e7221a6a78cec239dfa7e63b0d05f22e02637535f8a6a46a2495c483b1704f89e48b71c320ed2785883094a59c92d7f4813e33ba29fe32f511970b95c2553a886696bdb49c17a761784bcc912445d255bcf2ff3df5302e5f1105e08752f1304b6a88b4713d1b32e6d136bd4f3380ee427b084b3f09d8e31c27c415e9bf858242f4fbdd4e5223815d2d7a9ea35f3bc26571a9e4a4cb1736e1891132445c13834922a43b2472b5f2b7b69e4bc3652e36cb8ae35123252daf7c85ffcc97b51b2a05c2cf2bfb5eda826e985f2015184b2576c73b976870ea7b2b5873ce9f80fa5049d765f81a362be0e2ca5d2da595b11ff17e303c8b91573257746cf612b7add62bb1dcfba469cc209e230d5c16615dd1122ae2f436d21)))
(br 161
(br 165
(pk 8 28 0x2be6e8bf846d7f684f2b06c6d01b9528e74ba7613b2e65412d8d56efa6e2fdb7e5dbce1929792feb1f94d82c15afc5f4ec1a263bf8a4dee413b42ecf095f2c08ca9592cad302dd6bd482cc22be56320553caf8939be5926e85d8c333679c236795f63bf177b586c93aa446a27a2c165e091b7e52e75459ee82cf5c8982b538a2a0cd29ce615d84d92097cafd8c8fbe4bc9bc56bc2fd8d371372410bf18275f84cad8a8fb54e61285d76cf190dce717b5e09fcd197ec5211851cc3d76233df39f6aa3a6e3b9d42b3b49d37179ce4f604ee8c673c7d166d678585cf3a8c42c553)
(br 231
(pk 8 23 0x1e70ea6efc267b3e9783b4a2f0ac8c48465a4db3c5ebf7c5214266e6c94a6f725304ef213a717efa1d12961355859929b8b26e743b851efd4675868bc5049384c87a724826eccbb90f34f9e4d89409d92f0ebd874b453f24267b53ebca75f294c8743b4f0c6961703d56a509afef241c9e3de78767c640205e28248c23525316ba824a71d09465b8ca6851781ef23afd16a6d76588ce2b64847384fa4119089e0ed3c932f1215bdf2e6add28b3edfc17e4a98276229a2dce64b2af6649dc3be79769ba22173cc0f29ba5af58afec9094769c3aa76784c2c57d765e5b3f)
(pk 8 30 0x2fce74f20aee054dc1aa749ab53a3989ac47d13129f4ee536bc1398c797362a6e0d04b7e2faf8f315ba69f02835373a57d7e3ad79e709c4a6ebb298bfe8bf12815567bee98ea6e831f04ae72bebbaad9205aaec4ca53b8d9aee415a4c863bf13a6e2e23e4e23098f315b1825bb0be6e4dc5c26c768a562b9c5808ea54946ebe232ed8c8f85efe52c5b0ca7ebf68d59ea32d2ad51c244f458590e2f3aa7a1506fd568b3ee3c938343b37678c81e9f62bfcfa2518d48b4a784afa26d78927985d7767a0a2c261613d4dd4754102a6ec357cc208bfca4162d15f482f3a17d3949ec9f896bcc52b30bfc85f29b)))
(br 105
(pk 4 7 0x7526b15fc9f49d2bbc1613)
(br 179
(pk 3 5 0x570d0b16854429f)
(br 165
(br 119
(pk 9 25 0x23d7c96b74299c52faa8d4ec65623190f4656cf7cadc00cace74677e0725f8e58dd15abe5f087bf28f24f38f3e785ce66569f9651faaddf3aa2c72a65ed0afa50b7f0a68cf2326317c26c5df662aad2fceb540c77f68efdfdf30413b89c5aa3a632b9d34f39a158d0ec7ebe29e770c5f6cf46f95fe4544791a82b3a915133a95468eee58bf91fdd1bb1f525f6019d572be033b4f17f2bf909d7e129efb1a8f966b133b550a73121d82cff18a552051c0657f141984bf2b353ee4ba6ee93a3252d1048a8cad491a1bd1f2714b67020908d25259cc17a256c65297a2ff2c8de485f5e4898d9c51870ed4f3dc02735fb2a79d052202ba4f71d09a092ea2c33504f0e1292bca6e1b8d498d47471dd8153cb305b0c7cdb50ebce965f81b15059f88872ef7e74139189d99d5c6378c16bf95d166102a6ec31199dea0d9ef9e658ac4ea27930d2ef2e65949e52533df996c29b9eaa2743ca92b98477543567890eb2e0102f961d84ca7c94f2f2e4952e65b75bed8c790bec97f83b4bf9eabf8052518e1cae79d05224e2694dcf3a152d46477e4540112e3ad7b8d190f8623646d7b0d95d95b99c3a5f516d21)
(br 112
(pk 8 23 0x6d7a94ac45e0abd44c2f735b82fa217e058acbe8e32e92628559eb4c5d4f36476299c8d4f2d7944a7de6abbd816391667b1c5f860b98e3f1e5b2f567b0c2b6385c721fbbf68e758b6a17e05c40f25d7e9b89a5826354fd966319d5c4bc30a8ae34c9fed6793c1fb157ed9094f2a26fb197dac09cd0492750fcf25ed78979e39a08eeda81417c8a9b2daf67c58c7f25f9dbf938de30bd4f15099d22efe61af78f3f25fdb916136bc72172b10c6c8b36b220789e795fc257c9cc1fb94922cb94f3993f53c1c6c4fc2b6d3cf22c6317d91db9033482b814b09924aef18a7a9bf876fe625bc84e4209f789)
(br 175
(pk 8 25 0x3d457871cb2c92176bd9e56695725703c5e790680cf9925535f0b9aa0abbee22b55d28151f3aca7ec705ca73c074f7c82315589dccb01a5ea382f07160cf597aa2c777c8ab9cafae4f7df2a52eeb22f41ef018afc3cfc8415a3b4658f9924bf77deaa8e8b7792e4fd8cf3be4153be8b7783d448de7ed17b6aa7bc64f0ee15f07b5eaa7663528bcf677516ef8ade336d1656fe19c85d421a3)
(br 118
(pk 6 18 0x2f2ba1c63a9b14137612f545ec0f8c4b17bd85f621795c9c575ba912eee1bb5e35e8777b0dea2b5deaed04b38af4412468b)
(br 210
(pk 7 21 0x5f8a60c06824e57c265e65d18265dab8b81be3d52ee2f0a828c2ef028af2f6add566e99776a227b1a6e2be2836657c9f6eaa9012a984f272953d57aab712fe4b75f69b9ba6ac109e458b9e369b49c5607ea88de30295c03d5135fb8e544eacf629a877c2b352b857557653f2cdaa5371491add16241dc4cbd0ee136484e4f37461e39bb1abb54afdd45468bd78567567)
(pk 9 36 0xda961351b3d055f13d728fa88254472cf6d06c50544ec69760dd2bf62814f7319779e73105d5727302b0ca47408a3aef2961b719cc2ab94b5bb887694487357bb806aea51709c27835f9ce16a0904f2f0298db3438eb979225a9576bf46c4b155dd86caed2be1fb651b2b8e4f6bb6e3619efaee0c0f51a828718c5ca7df80c06c779cbb9d14de463e076b1409ea60cf65de35d225c1ec95dcf75fb142be5b1976e6c0a9e2995f6ab71c8996f4618e2e72d56c0a9e835f67ed1ca8d48c25caecae96872e7d55613dfd05465a4c3413a0689c4c07811213b68e5044b89cc3de306d7c572785c57136cc1757cae3909da8c3a24267b5b97bbe00c5ce741019d3ee2b398774b0ef7767b6473b4a54629e3a8777c277578cf395fbf1cca472ae823bf7f778928cbcda5729b71a3eafadd72266482215410515f1544d75412eae7799e5d89c4b9daf99709bbeab0285c57b4bb39519d593aa12c1835d21739814f7159d4268bbfa8ebcbf827bf82a962b216b3f72ff95d512db37f34dc6aa5f788d46bf745fc80c63f2e9bb151f2ff92a367))))))
(pk 7 25 0x3a5be9d222d0d30a2d1b211915ba61747c4f967384d453733a2d568ded0b5ba168a85bf2118ea8be4f74dd966e855c66c1630a4456c93741615278b1913755f7f857bc57f55167389f761aa0ceea3ee99661a036ea451632c561a1316bfd3675f50a85b767bdfcafc1))))))
(br 174
(br 161
(br 136
(pk 7 19 0x6a82f4b31e48653f5912c2cba17a85195db66366ab448c5da258584aedcc2f1cd2ca59e6300aedb6be7314bd2b26300aef6959ba6117a52cf53bc6da896c6016dd4ad1766d7b03f8ad99dd4188a95e62e82f6cd05e69f198b0f3da6336993081474af0586852ed1f82cbaced5ab2a913ed0be4a5cf6bfa619034ea7ce68b05b6c5e4f)
(pk 9 30 0x1cc2fff5f9ce0531b6cb601f24ac7fb14b4afd56ae5274a77cb70afbe088ded294a56afa7dfee9b6df8b5fe051e7c90149e230bebe495485f111396c8147c295e7b9ccc83084755f7ce94a42b1e786f45cf72b3934a73a4dfe52e790414c9d1c83d31d286be2ad3661f57d2cafea8e7af37b9d84f3fa71c5cd4e8894db65b7df0d27d950a95e0894ab60d1d7dc32768bdfea7993f25d9ff92e6b9a52dbe995278e7d33be648695e08b544c16c2b4c9dfc927dee5d069ab7e06b98e95e7382252a5873a5e99b357e6c279cc2c05410574a74fb94baac9068914a267392ca704ca7a1e27574a09c4e6e729f6d660176d0baa39ce6171e5dd3228566fa173df14092b09d7cc905792af9933f03d3fb4ea55a91cf5e17968d473133ddfefa124e4283f6ea3df4731232631efb616090ac8109c95b096126359815c55f0096f3c6485cda5bd1d8b7b47e0f90263974399878ed2b2e7d7b07e129257f3cea1a6289c2f2b6bcb6f90084d7625896d4fca7a537b9e0db920ae42d6cce6e2af85b4a2f44f7ef31d3a705d62b9acdf25b2696f4c73147e3bbcc6457bda2204f4ee2bb57dcc2b4f61f90cea614b36e7c492d13d1f8b))
(br 159
(br 136
(pk 6 20 0x7999d22a74599c0c777c8af9616ef57d2c57d78caed6f17a24b92572e88fe83f2ada55bd2267059cc490aa5b71f4494c5e3cc79835d2ee9d456ea16bd3e32f97b15c27124f)
(br 145
(pk 8 28 0x3fde6a52944adacaa8452bce6c06ea8f7d058f35d1e667fbe7a9eeb355a2587e1599cc2af45ebd54ed113dd230abec7b99c165d9f3effc8f73559c96f7c73ae4d9822f90fd4ec7b5b4d3059e6647992d4aa71949b980a190358a4c9a5aab97a92eb7d29114b151eccbde9e652c451eff6c8488df20b2eae6fc3ee499263a1db3aa9117c289a61705aff82bc3c7983cba11115a52ea44dd9b26dcc738b296fc171b1cc32737ce4835aa398a8f79f05811bf2981167e982e8dbfdf2caa7e324f985640accf35bd5694e24e609b933d28a68f3dc2612ae9105afc3e0176a2f3fc1be4739f93c07de6039f04c7bea6ca6ca99c4fb7)
(pk 9 25 0xc9ce14b34d94c4f2bb5477cba9b6aafcaeef7a92fb403734b3ee3982857bb45426ca81e27bbc0bf7c241a0ac2bcb4d3855c92cf77c815de53de83c72216ae1dcc8145e81666e56bd37a13f742f888e74e7df2eee694fa2e8bb4e578141173a101e576f5ec7be0b0bdcc444c844252941473831cf817f81139c0a2b4d30337511c93fd11d1db24b850730b8b287ef88b737dfcd3cb837dd53a154ac9177e8baf68f0efaa6d543bd2966e7d9c4b32d2ef3acd75f24d246ccb7311a5825128b15a9daa9627195097c0f89cb3fce2a12c7fbd08d6729d3e9fb1c2709a99bd6a94d3f33bd8ba1fa7d3f07c97029ec56dd1926ebe5b29a73e4b856a1bc8130f53e2201acc7cddeb7896e74a035f4253392ee632d5175f4d996cc2323096c7eb315dec6496e7caca7399bda56e91c45cf8bca60b514fd11197c9ecd5dec88e688bfc1f6f5d2ef0292c2612fb764d84b6465fe0b8f07e1efeaa58354b7ef309e3bb55f2a14d8181e8bb7)))
(br 181
(pk 4 10 0x3c77eb113aad368bcd41d6e03a5)
(br 155
(pk 8 23 0x628123f13c16751b7794c26398e84aafac57e674797841cb8f0fca688966775bd62ba6da31cef4118e742e410645f4dcd8a8d85ac404c1150ae221d3df1383ec55b9b570e9680d16615889d5653169ed8a0597aecceef17af30747f923987ef378d1b2bcf607aad6688a3c5aab5f7d7ee9abd7a9840b278681a063dcf6affe1cdb4743496153dd62ab116e62f6bcce130b85b269cbf0e96a4cf6e2ffb7)
(br 195
(pk 0 0 0x0)
(br 105
(pk 0 0 0x0)
(br 184
(pk 3 3 0x57c26828b)
(br 123
(pk 7 27 0x11e0b17b9a7ebf67be5629b558732b493d92ed5085a5573c6a7d2b6aae12874dbe556e6a109e73633382ca5125ced319ca5637b0f7055e0e6aebb82110152e05be55a978c65d7383430c68b3dd0a7b25c1ad543354bc1ea77fba6b7)
(br 176
(pk 3 4 0x1a7b82a0a4e0ebf)
(br 228
(pk 2 2 0x754aef)
(br 173
(pk 6 23 0x10705831381716057c907c910706c53db240b052d5f22d5f1202ef4672f56222e0c7aad0c4625d2b8a9dfe2d1d)
(pk 9 30 0x7df3a6d83bfc150126ebe67059071efea852a5ea89e0b20cfdd564d885a5de82ce7c53641673accdedc883823aa9b508463f028bdd2741815a532258e8942a641b240f559e40a738ef93ed1b419794afbbc60fe6c2b83c50ae62eac11d4d89c858def47df152b2085bba158689ba5649ba6147cfb8482e1b4ecda27288c89e08bd06d7c6495f574455082f0715e94ca3e4b05a6c4b12ce8626c229b42a672ea3d36de8ac9c74a9fb9afac8efd5a52dc84f46cf611060ae94e732018ac166e84a7dc1b0ab30960b4ec06c90455f559194a758cc92095f57248222f0673a4c6d0673a9456648d8583fa762ea4cea12af82e0e5286b983aa52cdaa73ba41f4789daf192bc4f338cfbd058bca512860d3e5cc130774ce9afe54da2581406f18bb921280d8e17c99ce0d31b9aed1ede88507aa2300e09d0afbdc5432bfd353a989b1d15dbd4d8e83430bf1432190b83a3641c75aa254e13d8c01a18569ba8f16a6cf709821f99879ce416a8153696037dc4bd7b884402b18e9844e13b9a36138971af441c9e4cbb18a4e378d5f5da88bd1ec57349a180def05af31a367bab4637a86ba6ff8b))))))))))))
(br 180
(br 159
(br 151
(pk 8 25 0xef15aec0baaa760799d260daee6da75b803d5da0dadcf741c254dce68677dbc5fed8b02607b56eef1cb5ea760526794a3adea354cbb7505e8806bfda1f90c0a8399c3bd3ade2f4f9e673513a9a8eb5665de82789c788b279cd7751aad46abfff3473698cc40d56bb369ed0cff0d9e6218290f94e665029696a89cb6074e55977ab6e53c797fbd12354119adf9aace7c93c3f3d84ed8b52b34ddd0e0ad8b22de60373daff3a99)
(br 145
(pk 8 35 0xbf1521fe43f259751fc9173f316199327edc1518b38650c270550bf29bafd6eb925ea8c94d3328ba132434f98382b0dc69b57ea15bd4526d95590d4e7b89e5741c96b74dd8d098369e3ee0d128641f095e6094f2c096d375ba69afc49462426dade8056f5f88ec5ab2a9c6752de34d52342b9b12db5971beeaee2a13a982a3f4940d2983e6263685760bc784f26ab2ee1895990cc594251dcdb833af0862abb870ac9e4d8681ace9309e266f69c6d33924b5ba6e4dbdc1547dfc2897498ac1413070c82b7ef3067d53c4f259e4ea495bc86ab4b333834bad7848cb4eab21a7dea5b5f99c97258184e1a25fd01b4e3fda06a99b688f206120d3ab0206f45bfee48b5729e3c0da36da5d6543f9b73)
(pk 9 26 0x22c9d1f4eca899e4b61f92e2402e545ed26faf13d442f1ee05ca4be48244a17a9d9c8bbf218180c252daded789ea76f1868cedbf413cbbde97a8b5e329e69c5b0aafd560f03158d4bf6a8560d3733d3c2ba26551bbda0365c4fc737953cb62b031768ed29e4f6072c07ff8bb0adf22a3dfd549b2a730ff2597e86774e657332d3d37356fca7afc1e65d122feed7f84b7251753219f6b6a27bfc253683b71fe1b6049606b715cd8e679706bb604962b1a92d37313defc4717dfe7298eeb7407265fec9f3fe39a1a69bea3ca7130ac862525d6e538684ab8561e739b2a261a06b914f6a3c4f5b8670dab22cbc07bd53917949b368355a894dbd42a9c55d20504db7bc152d264a76ca6c35ff09b5e75047feeffa4d86bf227b7ada07c7cbf7797e4cf956175cc6413774e2b3f3f4ea5faba7c4f6bd6f514794d6f07)))
(br 161
(br 122
(pk 8 23 0x7fa9df2fce15a4d39f318fb41d38c3f03f0a33b2f5cc79ebc3aea87092198a1da13aa7e0f8bd16c75f7f5e189392cf3559e33df0ad8b1e6260ad4f427525bfc0ff11e646f02836e61392ed79f74359a7d952b4d88d7dd438e9f758b54733110d95598f99fba0edeecd24fdff390253ebc39ebe842eb997d9024b3eeff2d82877efc7c128c48b034ebcd0a15b2a318f90af662d38db0a37046f34b1e7af2698ac74d787f7a02d8897ab5f1a39743fcb1b58d26137fbe45e01a132de709d0c8721f2e369f90eea3932aa10f86265fdf409fe42fd53a0faf214a7d78dc06b2e6d0d8ac0f81fc52da0e7b94cf93f4e750917bccf935e758bab5913f9501f0ade8e848bdf24b05c7e4f)
(br 117
(pk 7 20 0x22c359e30093d3b0cf23bb26751a98dc4b67ddaa1ce9c3473bf1887e18c13c8d65665cf38040fbccfb8352613d3f55a15aa706d0e1ae0d7dc4c38f1690fdcc27ef4e84e13bfe7e6309cd61307cfba4cb6d5050566b43)
(pk 9 31 0x5094ae4f36c90f76713503f79ef46dd504fb5e7e34d3094a657d724b3a138d5bd29f938ff9b58c6ac3a6fe99509dfdf0c9f4ec1cde9b462faf91adfb15077f9789b3af72e4f3499abbd7fbef9ee8384ac5cf1e332a37f98cb6fbe0a3c63a8398c5e89dc3df7da3ed17bfc9e0c5770bd0f8b4a62c6a12a140a5a40f9d17875e402937f89cf7358563a27752fdccf8394cf81f938a70725d726cffa7c6b730e7e3618d44e39ff82b5e65b17afdc54f49befa1425318144c29def40a0d99158d59bc5139eea141ce66d13430c3f684f35f0706c8397aabc5458b5c53e6d0b5e5cc17aa7e5463c8ad562e39fd2e5e618a0ed507ca6f929e4f3cd6c9f3cce79e29ef41596836cf7d11b3b30ae54642b19edbd2dbe479896fcbf6f4e70b5498c52e58cb978c1f444a542655653d6c2bbf22e7c87b4a7f1270acf34fff8e667cf89869b519e6457de75d95983b99970f383868799ce841e29e4fabf8a7b7745ec0b561c73604f388b578c026e9f7314cafdcc59f748d6cf8b22d9e13b98b996cf1cbe54f619f71259e051acfbddc0d9f13da07d9fbd015851d3cc6b07ee7b4d789d8e3ce0e398ba8cc53df5fba698d7173f37af70ca2c764cdaff8673ba7)))
(br 165
(br 178
(pk 7 25 0x2edcb896942a0abe15258ba64a08984abe8571064e6d09e0e6dcb6bccec52917a6e57192cb4b12d95f8341346afa2cacca56e580581575fb654623b894734c6b1798c0f53d5652d7a0ea18f1d7c916079970b87e9babeab4077206fd5e3779921a3a77aba3dc546646e88e7c98cc20f95d568cbc623993b4acf90fe099c9286a3c0da245a89d9b)
(br 220
(pk 8 26 0x531d4569b09686f6fb9b37baa674fd0e2794fcfc5136c61fa2d765257a213cc6ba47daade87ef91ddec3d98d5ee464ea93656ab1209daaf697e5e04ed5da2a7551c1cdaab6abe45ea60cde89eb9148903c5e531dc05129bb1eb733d2c250ab2762794be54ed7285aa899f545d134dcdd1f60dadc1313ead1e09ef4d58b35826cf49aec57b126dba8b4d364a6eb747a0e12ab7b80fccba8efcf702a8974c363b251e5f89459b4d7aa096e80ccb9e4253df30f3740a613ee4b0921f02c5648f79ba2c5f7449bb1cd9d)
(pk 9 32 0x6a9d2050ced5b86b7cdc9771333aad26124b355b41532719b06c2631b68492cac5782376ac5e0aa9956528225ca3aee8f193599c27c9833dc358a4f707df2da9b073765a3652795d8155f8725a6e2f6bcceb9517794cefa698d67b13f140ee2e096be6732ab47cf709a69be49604fd511bdc3c816bc1f0a992fce3d56318c959e5f898a969b83f9b0c98cce9bdf976f70613c497232af99c966bde90ed7835ed6bf5433373aa3e0f0a095d07975c9977d46bf8520e25957794d8a130d06b1275eac90c70c95ea8368f82cd2b7d502a3e232584c85a98c96e20f0cf730e6e2ee480cc653628bc4f2bb7a19d542add9cda4b0ba2ece492ba8cea8f8387a89eaa6e8f6f4966b0ce26f549b7ab7259e4879b3d4b348935451eae180e3e4b78ccbb7a6ae49d08e4dd19364624a581e6d3698f545c31f549e15aad5ea3e7b9024b09de8efbb8990de2aa11260e57ace43a0e4b0ff24d405324c82b36c57c80c6e03359371e1909de80b4ec4de4b3adc32ef37434bdfbe6d8b)))
(pk 7 35 0x2381f673ef9eb9203c6bcb98402750c35ddb44065aa31e7e8677a16bc73e192d9931b53c1a9bcda3cea9e0d1185cce2b635628b25f6a6e3155bbcea053cb3d1e9f7d839ab0a1593865aae21715aad42bbcce8b034dc0adab3e4dfe0349b3de7d22d9af0d4dc622f56f42d53e271aa8aacdace7517b3df28f7d7f9ef724b09849cd6ebf))))
(br 153
(pk 0 0 0x0)
(br 161
(pk 9 25 0x214179384cd5c539d268662b74367aaa35c856fc0fd3886ea51bea3d36132cd4e254b29cc35f6da3657c272b3c934a4cba0ac9d271b4a3825366e27dabd190bd0f9aaf75fa0bcc387a7c6b0fb14c215a61e75134dce86da9b4b09afd5f04c4dccee9c6b2bc2b52c8fafb744bbf4162bcc662c29e0e8b4b094c64983e07efd95798c9766140eb9049f60fd7c6313cf7e220e8b4b67612b89d50a9fa850ecaabf1f310eaba1702afdb4623892c7d8fc7b87de6714304c11755a8c8c40a83aa1b52d745d8f05c7eb97140ec27145e5457dba59c6c0f98c26c957d1b17a4f1e682afc280e26e02ed96967a5b884b799378b5f93abe612d2633c81526bf2f4d5db12d79c66c0bf926f2a928249e1e6150fed03e038b32103e2625c118f4c7fb19baac8b4ee95f01c2ec907f16854a39695f84db612aa39024330a3eaf44f0d)
(br 176
(br 159
(pk 9 25 0x4f8dd3586735c588fd55f658c9834799580f31030b12ee57fe791795c48971f0727fe88512caddef31eebba4cae0d72dad500f577a4fe7c7e18c1ebf6340c926f47e8382f2a3dcff1fb6afc0d07059907216afb55f4c710ab2caa7e0d1951b9857361ee458584cea57060783e2b655bd7d0ae6caf990d69f7dcbf0d2e4d6214f8195ee997d8229b2ba7ee68880f636bc07bcc03cdedc96d2c35e34ae16dcd247306f56bcf32fd8e6e58e547b323debfab1b0d50b2361ba2c621f95c1e55c1d2dbd03e65366f63c0fe543101c1c1fb9ac6be033cd9557c6416572b0c9e6068386eb939cfcceb31bd32ff7d50926bb82c18bb7bda2fd3717bebfcf288b1bdf1ab72cb17c1b558c4655f5d9ac799ec3e02cac0b939f41c604921d8eecd2b9ab769f29be546314b49b9a3c2b9b35ef5671718cb78262c77e34867bea9ac062520ed56718d173e1cc4d4f41c3f57e8be461dd9780db55cac9903fb907c9b86b2b0d6e4e6ee927568f03eab1207d5c29a5a2cb60cb907fb4c85813359aa677a4f)
(pk 8 36 0x31ac8fcc2ab54f7fac66cea598d65f62fa3dde930ba0e7dd4e0d3391616279ec53569f09ebf2d1070d2bf8e6aed722b7d6a8c9ea06b67128daee1717b9a149bb180b676687e59828ce1f06b518498d4426e60fd5c97d512c560b41d04d5097df06caf66bbb5684b25c4bbfd53a230743f164dcbfd5de9aa599ab8d17a8267429cebe0fd16cacd9b4138bb126e673341467d549a6df71cc3413f6bd5de6a8fcf5dea8c420febd4da09943))
(br 192
(br 108
(pk 8 23 0x13f0bab8afb567a1b69b5522d32d0a6b2ee641a78d2e3136916baaf9d5b547877070260fc4cd9f36b19b5c92b25e17917debb57ccddae2c94f96e88241a056785c26856d4c632ef17ff8064717984624b80b437ac1c43daa7cc653f2443e2ff32e8f96d5f5327ccd1bb16aeb794f7509cd62b978d50a6dbb3566e03d7e91498d4c9b6ad1e55b68927ebb631d724635d8bc26a23217e4ff8af07db)
(br 186
(pk 2 2 0x19a8509)
(br 175
(pk 5 14 0x17373b5b6a32dbe8fb7f8db74d66a342b9c560d53b892ebf)
(pk 9 36 0x9fa1e3e9374c0e55c5757873070b518daa7aa29ba817450e2bb56e4d523483c7a19aabbbd6148fcfa9d922bc96872990bfc5a5fcdbe848595ca6cf5da3df5162d6a8ee2351155e81626798ea7f95f6cc62d45e35926dcd86b36fbf68c6bb931b773422122d9a1f3699b722b11bdaa83887a66d8300de6c0e06738b51e0fa3ed549ae4342d1aca6635dae6accd04a29b6b3d76ab47e349703ef57ae9d39813cc5ae988eef25818ad66058d6c974c4283bfdb53a65f64e2398c5e30c9bc6bb159df1e9b16aae881a128b6fb03684b374c2383499161f5d9b71e374c3e34d8b4b9d536c268c81eac560a47dc3d262d03dd33ac10492d17c4126551613b534c83af9b3de309c0ea21ba81dea78cad262bc15599a263e35b3c66c5b3d8a1349a8a3f7ef0b04e3c838144bef05eaf05b55d8afb6a309d52f98562f6bd090f825aa136302d051f42354a216110118fe69aa46a075d9e747aac1b03e241298f6b7dabdc682bdacd6350ea3415178dafc931a2bbbeab78d42a2d59b2842b83f13540f1489b92070978d1df83a08ae0381bd8a9322dce0dafcc78f88397848f9ed48b2378e7e20f98da321435d))))
(br 167
(pk 5 24 0x1681bcf350ae232fabbaad07ebe11cdd5d2fb49a51cb4902a8e01cc2b947c868f)
(br 175
(pk 2 1 0x1e75f)
(br 212
(pk 7 33 0x4dd77b45eb6a03ab17aebc62b89bee8aec715c7e09babe4da3b859771e05faa6ccd13c83ed5c8919713e4a03517c8544f6320d1a58276c8f4581d7d0cf300e0b544ea309b6d4e9f25d5f07ef31def20e54116ba0b4313d3e617aa5ae5768f654c7e2e9a151b)
(br 171
(pk 8 25 0x2755902d7beb68543a9d35556518ec1437d35505b3d56289cdd4f8177ee73e760961e6684ade6697abeb96df18d51d7ac1278c7b9715fbcd555be894c65b74d2c17acd4b648d6f57d4287d1b3cc9f27cdd15aad3617892da580709fd49baf4829b3a0903e9b6eb5fd33c68393ddf1625bbc3f0945a9f4a396913d1f57c878d22c1303fb416ced9212b972d29627ae76c1581fa3c25279a5a7472bf041f6a98572ef94b635723a2798843369acdd7fa7ca5e36766309ff26aaad22152fb47ae5e3ef45b1a5b46dd34b1683)
(pk 9 36 0x8b1579b6a6985cb4b8797d88e9347be4e75ca3fb60263e080739d076d7f8b5f51b74d4f5f032d8c40b3cc5afa5d6a9d0ed7a8522d36934dcb49dd16b241f08d2ba8d9264a98ba57032ec10ff69d5af7c9047526243e6150f80c3f73825eeb97ab6f54531302ebadb31c2c0b09cbecc6f1831dc2bc91f60f8cf308d70546d7d5a416cd72dd02c2463cf0489227960991a6ae4be5b64f05607b546132505682cb628162e4edb668d6029eee709e4a228e79cd59a716af80cd505a6f9ec53d4241627562b825b51fcd85306d505b6cc61f9a698bce76c99a5304529511a9e48397abe79c85371e8641798269caf9896d1b7d0a66d4842f41da6d0b2ae898ac21389430d6f310ee40519d93a1c59f31b06b775b2c94dcf31f65a45affcd26e8b6774e17a623cd06be9f2d8ef7873c1e9a58147aa5b3751e7bc1c272b5d5384f16857fabefa9b169853ef518a36e9a5f1)))))))))))))))
(br 156
(br 127
(br 112
(pk 9 30 0xd92cdcf3d8a9f31e51d0baf23b3d8d4ce259eb5ce38f53f6f0f58e19577c9dd1f1d56f7edc2cb2ba8b3cc6398c8e8497c936711ad7eb0bc173b8f44cb675e18a7b631bac3b9db70cfd61a104d439dbd9e67b181f81d74af3367e0997b0c137b104d56c67fa9ccfe39c94b78edb639fc8c73d35edceeff5147fbc0f81e9135a74b6099a9ec3b92d701283dfad0c5221f40e06d9cf0d4c99e1a1aab865262e67f581b97b149aeb53cf6d6b0cba6333df7498e834a7943524cc65e2b06b2ed8937a8dcf40b84cbcf6ff5bdde636b9ded7318bd951cd24d47aeb0bedb9b87b9e91f900f0e692cd17711d2f268e66709eb3acbecb7fb5c86903edeac85f9291928ef2f1d5de9fb3b74c8bac39f7c95c73672c13ad411582e12cf1e94cf6d6e50bcad4afdeeb5d07a26c6c32ded69d0ead86fbef2fdb8f9c835dae127c7573db7f73a54c810a8ee6d8cddadf6caff4994f2477508a6ba17f845d0b8a876884ca1751d4d4bcefb78412f9e42fb55a94c07baeb85edb570b6e6a117e783b0b83407b63d589befdb5c4992ef7b06bf25d11a7b1dd42b7a8b1dfc07c2f191d5d735096cc70d4eb44c6fd9b6f66d97724c9c321)
(br 106
(pk 9 29 0x2ee9296663b7a1ba4a6473bf8748d3e5addd0686a7bae67b19ae961a8c8661caf37badc95bc5e1e9ef8478d23bd5231dbde38a4f6ab71d0ea7adec949402cb9bd31d5ce38e6a543afedadad9a3f8b8f665d96ad44692a7c19d73571c4e911fcc62f14a6725c3b66ba45253dd1b642600946f7a44c6877dd6799e3f837c66b91813736b81e320ddb2c71a1ecdcd956a07b3f2409cd5564ba7dc5b6916cb1822b8e1d85dafb5125352f0f50f461909f4832e93debb26ec0151a9ff6d08c13c96d804132f32a4b5fdc7de9d99ed93a3872793d88d3708a9287609d19bd445e362a8d48279d946793ce52cf0ed77fe118bd0edef0843d18648712e0b4a1ed592c4bdfd6631cc4a5de947d987693bb33d4a73a0afe27615cb8461da4ba3bfc1adb677ae32bd9811595259ce92b6d1b55a7c747a2706ebb14ca8084fc73b30b898e1e3b6e3d1c1dc456ced50e5)
(br 109
(br 196
(pk 7 21 0x321d5d187b48e1cd7a26f5d462bf8bbb7cba356d33bd9ccafa447f618904b69e86f9e83d0dbb8559a9ba7d86731d27bde0f7bd276b6d99c7f133de97537d7f6342a6739b353e5d61977b6d96d59e911fc5c207af8ea6544269f04e4db632e1e89a8b6f794b59055741519bfc3996e61d5edbd1dc2ab9c348cfc1537e8de1dfb3)
(pk 9 29 0xbf9ae4386af6bf3afabd7ecaf82bb348afe7462671ecce055d9f72cc622b5fedca3823f85c3551a88ad2386af4f66f5be57b8e1f40e1520b388d5b82e1da3b90af0d03eb295236b187dfce651b0caf088140f1dc62eb39a7fc21dff6b5a8ae5d5e85c67a52d65e295d9af6b410d31dce70abf986f70e6bb84e7367b630e8cc3de8119b8ac8771cc4a367398bce465aec0fd762bbcc7766013d8bd9fb4c867a30a8c41f4174814ef06ad643d2a88f7bd1c8f704db38fbd310c59cdedb839de9fcc86fbddfec41ae673aadee3b7ca423e935ebe4b1d66a95de2a9bbfb86eeba35fc37f2a1927c5c2612a22375eb8677183225750136f99767a89d4c22a530ddb2159845d3eef0551f49a7ddecd75d18335c3956abb6d091ab64278b5089777be4fcf9864e391a913f57dbe222645cc30de28f5ce813d7097b87054658e733d0c82aa51cc3eb5baccfc212a35fcdd298ce1a135d))
(br 113
(pk 8 31 0x343b35aecb02abf9ccb603c93caeadc7b9e679a99f5f0a542ba672970c0c6a856bbbcf2e3cb5aa5c2efb0264618235dcf3c8d61d815bb7d5f648ec6282b7339cdc76d5953cb5acd03d1f7aa154aa1ac863da8d48431c39df2ec9432d76d4a6caab3da956ea10e3766e263a9e7966886ec653d1910bd56e3aa5398085dc933abe3d01b7c7f5b9cd7282da89987b2db21c7a3aa7854ce7b77a4acd39b2d810098ed95d99e6a6b4764b6db8448874f9914a872b847f1a96ce15d3db35b6b7171591c55fc901ca0ed75810915a8770e676784fb2ae329805253d975e48770b3c875d0621c5cba3aaf94c02b7634cedf072cf3ce54b0cbbd6e3d57d922737cce42778ee69781a3ab777b3581564cf82bb6fb32dcdc21703cf76f)
(br 103
(br 120
(pk 6 16 0x6524ad6db1be496d97ccb25b205c171de56ddfcb5f78f6bf9d1ec678e19e13870c3bd187b82f537d472221)
(pk 9 29 0x499b8c4ee62b541a72bcad6356d8e63dbfbbd9a061ebdb0c65873ab71fc57e1d3f731ce8576173db0cfba4f2b3db606b17782e7351819b5354f976cb9e64b9139fc8748a075ca7d6b4e377adebb298d40d25513d9e8753219cf32e7390e7a616c8a8dbca82cd32dd8e93faf92c0f67ac47a1b9eeffc22fe7151b9baf284a1ea681b0cf69b8feb77789994dc67ac31fc0d6eef3d8e8ec873a84ef2b787a827243bd8feb76f8cb9cecf4f97772193d1747a4d11a92bd8e1636d5b60f758e44d6109b64a36f94876b5add9cca8719678e1d1cdf33e8546ba39619777b364199c193b819e98d1eafe4d1cb0cf76986fe55fe7e43a0afe261913a7d370967a0b353f099340fbc871dc053e63b1fc619deed6ffec90dbbb5bdc206e61ccbf1b01e7f17608f56eafa88e496c33bc3261db29096c9beb71eb38cb9551bc3b86ecd1a504775b94cef6719f85fe33f3caae86f9eb2b1b5be8c439921f2b8e6fb0d6e920f45def677b15f15c7a3d1c38eb45bec37ce59ca2f239f1c961addbb305f87d68bb87c31cf84ff5b8cbd89619675d92944a36fb643f9ff466a82491dca37b65c921))
(br 95
(pk 5 18 0x33c77e1ab26ab27556a4983c7f0981adf10ba57667ef48752b71d)
(br 101
(br 115
(pk 8 26 0x12063b86419a306b7c0a7ac30d6d602d2bac063dff28c1b3e1e8a68ddf0b332e68206a8edc3d70b7a7f0249d27039be2392d4a8f814f6ecc770f454af07d068c27f19038ee0d95e8507c9ac902afea50d10e054107dd9aee8f84139f618fe3cea532325277a0931ca3093e2653f7a1dbd5ad076a4488689750e6a208f3b3fb5aa35fd720f5da3e930cb3834753d0e63d25bd57f374a60d13b1acecee756cc0c320a08f259d84ff9379fef)
(pk 9 33 0x2075c943d664bb9895c73e43973dece31bdf3ae9e6341aca7718c19feeb33cdceb2ea8a4d948125b1a5335acf6b2c46332fdfebc2438ee396f935d72651b7d38d11778cb14a6b91abfc5f512585db52e476093b80a9a7a936d6708cbfd777b124be746917edfe7b31c3b3924d49e80664e179d45568f9e44ec51cbac81269bf04eb018f61c6251ae9adff3bc3eb5859947966e06f5412d90ea1310cb3aeca3ca881e1d77562ef663bcc58a061fe12be9ae60f4e65d14b0e5d5caecafc44f387aa5b5ba664c2d9e10b664063d677dea26e9e5ea93e219822eccd5946df21c7b94fda68a807c20dde85dab565bb976b607c2616cb8a7cef099ba4cf53d3fc247a77e762730b28a81f733bce4a4fe21cf42a06ef1393562de9ec876fbf6a1118ca7c1b7f21ccae6f52070d07cfdf5ad318a8de82a57662f93fbfad6173a81e63bbc8717d75861bf0e829b81b65b503c1aad4c7619c9ec7f133bc1b6ec9))
(pk 8 29 0xeb4627e44df6a5056e7b5ad7f3a8427f3a694a5ad4c3ae079f5fffa7bce900d1a30b0cd680549e70ba8f3b0005bfae9f6b4d5d5593adb1466fb56aa151f7eb884c3aca4ca38690bb6dc73ce870790e33a7c75b6eac60b9d57405683eb5a4db6c6c0afe6155a8de12928ce4e11e9d730b137c18fedb3eeb7499e31b34b97d82287603dbe77d1b6a09ded991ad16ccf7ba832d99d3bd26c3ae708b972947d73ee738aca4caac0c751085fa4e1616298dd61cafb49add6b269bece093c2fdb5adb7539b6aa1353ff89255dbb146616d8349f64f24381adf1fd3e261c885c56b5fd8a634f8df3a0ea925bd70ab8e6fa8c73ed9c3e5ccb98d3e6420ba9cad7221fc5db3bd))))))))
(br 122
(br 172
(br 158
(pk 9 31 0xa5fa313ee67af440a949a7dccf45773ef10326938e2e0d9ce1d9b6788e289d49e37126441dfaff6d23e6a342ecf1213f34fabb8bf685e12236d565c3ccefceca31429347768eab42b863e903622788d7e608a0770f43784ad445f9cb3429348813167836ab49af60768d9e235dc6fae248999e25c68d22fa3656b69119c73b8ab23179f4ee0d8c7473eda62c634b8e5191bd9451b234e39ed36067da3fd91b35e228ee72e7ec3b17e19fea3226b91b7b514d9d5c742a482d7b65da967ec47258d30a34b06c8103d1d4a59ba6fbe09a4b1a1a627fc825a3b6ba6276ba7e1198eda9fbd84ec271a51779e0c0ecfc96f65e6bab34416a584a48c7363dc88e1ec9d9dd13a8fd0b8140c9e3db5c27831300d38c6cdeee24bc0ea5178f681f9bf82fa36185e37211964eff338bdaec6924a677f105ee3474423130308dce511b85c49719b09669362f7dda7dcf28c84775c3d4651ff708e075121475eea229de7747ee26a95a3b2b4ad70f4b508cfb5a6c69cc81f987)
(br 118
(pk 8 27 0x144ab446870340edf0a9cd5f7661b9f5fb31d1b7f3618bc4f95b8948199c8d263a98bcf61192d5c5633f08ef9a076f8cee22434c4b3a667258975686d9a7b655fb695a81dfdd86810e948bd8612be6cd870bc640a9f036b99cf652cd55f662d1d296b902ca9e7e9631b7f7766cd1cb819ec245e63b0d3faf962288abdc0a81d3eabfce28c3b999abb3aa6c244637a308f8e1198e25bd8545e73da7d0b)
(br 70
(pk 6 32 0x2c4cb5ffd318b537269d493fd99ca5fe050ebdd36323b71218190f9e38f1c2d9a2a1b837f935dbe6ba4a440bc33da7e39)
(br 112
(pk 6 24 0x1327c4c93172f4db5dd9bf6cb7f9dd7cc8bf985e1727bfbdfc27da667b1cd77b18e7bfa0bc1731a89d5fdd2c2ab1bf9fbe6917a17b6a490dfee98e0deb23b5dddec3)
(br 174
(pk 9 33 0x3cc65db2bfd593092e7afd2fc63fd3bac63b3eec8ee99e0c5c07699f5be0ed246375127f5aee34a38fd13111d7a20fbda0fdd45c752b642602511ba44169aa9e49489945c6380c8e6db248d126cc977fe5289cecd8ff431c71a8da6fe62c68beb690a3a22bf663f1fe46c8365669be75098d545f5fef92f06e9100819d41de7b5cdf1270f3bacf1ddf914e44ca269f244ea1313eb40106f2344da133aa8a45f42344e58cf1bbeaad1f6b9701c74f275f38eaed5691876497f33ed645646e46c6c230309c4c5e174f8d5be1182eca7d236df9565b5e3853230ed9eda2f71ffb93ca27eebe079e424269f5a6631d28fd528bc23e383e735092ab6beb10298e158bb8ee98547671d4b7ce7efbae9f030089d4a1d92dc76d4a4475894c9aa7b5a873eb1c2e1194cc713a954f031310a46897a9f688df3a93c237f98bffa27650337c81d340b5766a7846d1cb3ea1f644b7dcf08c1463fc8d92343a8aec0acf6bb3496f9ff7b)
(pk 9 35 0x17cc0791b8ecf0974cdfa36d6d27d14c9bf9cce4d2afb8a8fd096783dd7f308ae5df9f68cbfcfb484769946461ccb4993cfafba511d59679d77f5c59a134688a3f7463977f325c6cd3dd489465e4706cb151191364c87da7d5dc2607c411d1da64b99d03b7cc704744496aafa949e63b5d86cd40e39768f3f151c7e8d303a876d91aaad778aabd00b0c0d764640fb569c39be9f98e2f23423bd8fa2fce874b5860efdd70264f4394ed4526fed36ec8a9f5ecfb5643ff8fadb0f36cf233684dfe8749a6f341bf52c544e423fee17a485ecf091b9363ed8bbcb35f37ec668c3765249edc4e7f206f0e7c89e1b8c4f7c75f340815abff5fb5f35da459a1a612e2d7a367b68faa549a6d1a57e4367b6faa4451bf674932728f2ad328d4dfe321d75103c3d9ae2194335c65de133cb0e88f51da888f3c93669785f230e53c9e15b6a1df57e9b877d45e12711330d02676f8a82393cea52d768e3565687691eccac9c8645e37288bffb8fa73a3f9347639f2e2a2925dbd9f62c50261031cbb1475cb959af53f510d311cdf4898e5f1be3f6239d68d7ba4d37fe98eda914b))))))
(br 167
(pk 9 29 0xac0f9d13f76b4acdb36079ba3a32cb3eef0901e18cf93c01e64771ba1f5c15fa91a1749ecf0984a1dae3b84feaabc31ad7106c230ffc89e12d7ff07d9534b6bf20403ba6b10fcd115f7446f4e3188fb65c6bf317c0fc2b1a619dcb44faeac427a7ce83136373d9379e510eb0a95b6ef3683029b4ddcf87185de6ea48c6f8c937fcffa8533e7da50324b0cac21126565aee2358d2049f5f125ea2d197fa4a130e68bebf610e182c4f0ec397d6782c644f579f4ee3e7d55f3d5ec4f0ed8646517cbead367849256e8764f9d3ea964c64a5ca7d2123e6dfd6523ec3c8c0993108be3165376ad1f4ae07871b70e0605084490f0382534dd207cf0589ef97df18836b171c77207f540bbcfe43b6b7d8ee9b6f416278498a3abdbe35db4971d6f8971349f1f2e8760b7ca8be96c3bd3308df490df67a8be41be8761f16cb55f24cc81e42d2bd5b6efbf87465f277cdf0ffb227974771682c2644498c8224d02b47778489f5f3882c810441b8e5d07c85f548abd7df37c7767)
(br 207
(br 174
(pk 8 28 0xb6ab15b2a42828540a3fca1bc242a1da1caf5599f3627974350b604eac62bdb6f1894191ab1bdc6d9ce6557b50154807edeb8f7652d3694a4576353d96d5913cdd11aa26d8e3558bcf76b9744e2d3642c185784c1f6353b4445a059a60f63d9aabef90bef95b6779415327758c2516b3544630631be50e27a8e5a16a276ba689718ec631adb5aafba492053a08d271f1924c5cc7034da892dae510b2d84dbe02c5ec62d09b6c2545aeab13f782b6d899ee2721688caba734e4c75ae52ad81bbc479f)
(pk 9 33 0x27c7502a7f19ef438676bf6cb29d7766193b81ba535fd40b61fbd96e3bd6b217b18664c7b1fc2cef5d02e6cd7a3090d457993ca885db5d9aacdbea529b1fd03fc83525bd42b5f52a1cdd1598db4578ec4607d3477d187afab2e1e10a1c4647288a80ec2a1b02bbc675d4a7f7ed225a124844663b2deaacbf6911fc3bd932d762ba30bf7a1952ecca551cd946de8d7e52643ae8af3b80f0b093a36a05cf84cebde6306ce715b2d366bd2b3424a59c439951a4c92637c876210977a440ed60a9b41dc2c635d01968160f28c455601ebba8668d8213decb5ac32f911e973c3adf01f52fc8ac2a2bcdf2d29f17ed51b6c7f7140e3ab592c2bd4a64df25a6abe1d2139c67abe6547361213ca7c8640c9a152f2ea6c33de03e89262586294bc2aa27a83cf5c37df119fc09d8e976905ea328739db75c1552a0761b6d8d259359cda06ccb1b6b07fa2da4239c2f6f41f936f9ee499374a32750c7796b32078fb7cb1a31030c86e94cb82af9de5a8f81f3aab503886c3492d6810efa8fe368e8025a3103634c74a822f987377ec5e234ceaf8aa7cdf2bc164f))
(br 187
(br 169
(pk 7 23 0x8c8d9fd48843b778cb0f68ee75209697ff93e6ee634bcbfa0bb331945485816a2f99b12ed62989b457f08fe5376345f4a2ee8b0cdf10a6d6c638908db4a4df05aee350953c9e411c82227ad6c6d181f3bcc8ef24d107cd92f0beee5a17828bbd709ea6dbd213c5ad9dc61913ddf087b3288868c4d6ba91df299318e6c75135f)
(br 165
(pk 7 19 0x424725b1a198257cdcf75d81642cb09f65b417323ad7dcc495db65b5c47ff502cf6cd57dfb670ca68afc992cf729a6e5d7782f0c52499b1cde3bf3d443f7cef1cfe44f618acea7c89a8ca4420b60526291239904237e57dcec638b1bc6c084a8a8ca4771784f754db5df207f7a6f71a15f1e942f39c1507ca6de884e77e755a81d1f5892cf75f93422df)
(br 171
(pk 7 23 0xf99b2b7792c5e873667f6896a5cc87fbe159dcdb4f3a85a4fa95d2948c6e8d42fad5cede847e216c43b4a42229ff294544fb76ac39a154bb449deb3dd328f8a44ce00a8e09932d57f7b8563749e232d9eedf1ec797bf87652875658667f792ef5da2108fc54613092093c27afecf058a90e29dae70dfbfaaf7a5fe94f99163)
(pk 9 31 0x7b8e7b2da5596a5a1cba40b74270884f6358872910b1ce4c39c9fa99a9a4982cfe33de19de86d73258fec367f7bd44f0c91ad666cddd225c999ec619de8969a2ae995fcb02b5f2d91c43d7dce6f5f2dbb677bcb89d36916cb2ce730befa6ecd4fba7c4175cc636585a59ed0e0593cdae76f4a556e92ad3612f951139488deaaf8bf88137fb5c5e616d4b55b7a9b3dce72965cf89a05ec98425b7346366b2dd227b8a7cb46d659ced755a8be5c77fdacb6277157cf7337f0c65dd6c40b8993dcdd4dc4b909b57f6f7cbbfc4dd9085f3623dd379f12e4fbc242e4ff4984e7824147d9d9840abb40e3b9ee0fad66d41668c9b3226140e0faedeae623854dbc5266d63293893d9673b383b3fc2d327b2eb6426632d6ea19de9fe631231858173e9b18d4dfd463fa08855f61a6e561269b6592ead4ac2b4d31b3cb5b2eafa2e3116a64ea15b982a623fa6e9f63694df))))
(br 197
(br 169
(pk 8 22 0x93519ad0b52abe2d2eb28afad21cdd38d1fe4c4be98e76cba6bbbdc4bdac9bc10f337a55ffea6cdd519cc4737d7663c08e4a33efc98ef2072f2c08fee9fb4f24b7a2bef2421971a64f2367cd867d0b5b10eaf8e58df27b6c8763537d861270f279d32f4f94ed14fd6d4bac0cf90e5aa7aa38493eb5cdccbca0b0bc84bff4c2f097d3dc221f313c24d5866fdf85b52b185b637341320bd345a9bcd17651cf81fc3109ce5a4f8afa5e8fe83fb7586df0be4c820f859f766cbfd28cd1)
(br 175
(pk 8 32 0xfd282fde8b4770abfd86912bc2ee9bd2a8fec38e614bf9fcf6d464f214b66236c2b9afea513c3f3168d4a576a281c3188a49fe707d570afbe9f1ce6e76646fc9b65fcbf2a5d8bc2f734936e6c0725e5b295ef8e6d525fe1cb1a33dd570a18e547b4389ea300ff7cdebe66cbf844df2e8096fe23a6e7bfc822c355a6f6c17dfd26fc731ffb7f7f61ee3de7d7ee24b856feab5dc5eb0c770b3fcb5c295e9f61a6944844de950c65691bf69161b7a27be53e491c884af269be9fba61d9fca56703e858224d4adb37da7fffeb6a0156a2d3a9ce52aaf6842fdb5822db499d56ccaa694bbd2d6425fdff367fb6c2c4d431ed9c57c163)
(br 160
(pk 5 15 0x9cbffdea9b528482c52f2e6a2db6696c9bc989e23)
(pk 9 42 0x718a311feafe6b76ce63bc2b2afddf9d42d27974af6367c621bb6aab5ac28ffcb6db9fcaa782c02bb09e3babf0b18505a09ce7c77e3b1bf2da411b7f7b2ff6d4f5d97827bd026e636dadf91f30a8237e51b9cda98abea78066c13f9795cd34730b12e822f1b299c5b0f7ee9abe158fad657b1a4d6dcdc24273c97e2fc9c3f763694af0a96c249a135da9e015adb7b41e3db7f3ec5aa1dc55f18aad94ba1353c4f53b0085ffe9b5d848266e5b4904f2fe5e15293dff9e403ba667668e7850510a12978225d00aec2a5b4daaca49ae22da2429cd5f1dd4ab5b6a49559340a5d0902d4c9838c16496d43368bc16a2ca233db6c8432f1ff4dc0d7fdcd2e39cd88744f2132d8879a17faa4d4c27e182652f907c1c6e609826237cff7529b45f3e85ab719f2c717ac301bf2f28fae7367d791c72d59944d4ba19ee35a5efa521094ed3c8e736ff3a9b67cf97b938e627cdc1226fd17c997f4fb9c935b0bd3ea78ee752e987a8df4b6935589ccefbec68c537db0a6fe6da7d8d42b0d2eab7a86e7ba4c4e5b108e4629b99c2d8c275f935d225e7cc212ab1897f268c4f2bb84cb612f174d26394dd86a2a37a99c86df))))
(br 174
(pk 0 0 0x0)
(br 192
(pk 8 28 0x6d2bf6a7dc609ce39fcba0707c27dacf774c27a0a196b4d0cf4fa5f79485c257f26181dbde430961eb9269f3bd816760f9d5cdd39b92621c174d038ddb591c29c9886dd2d829ae210925c132ded74887c4e73deec0b3d937c4257f224f9c3c860782ca5fe9f5d89e2d7302e58730b5b484738726a0707c87b5b8f7b0c2f4439e89b7e9df3fb63bc8404507be1cb610ff815c4e74dd375f3bc9a4b439eedb7a8a90ae20558789d225f6934a3f79d442f8dce6d1738a92090efcc886851923f0eb5d282473da9b0585734df)
(br 158
(pk 4 11 0x1f390b2a52cf5ee85a487f9a070baeb8ef9)
(br 178
(pk 8 25 0x3bf45eef7a92dc705af98be82058f8d4a59e196b95dffcc74650386a77084145187cf32a2aba7e714f1c67725516fb5d9247babdd5f377b8f1f058be81d07e45dfd8f9669cf0f0a7e55e9117ee2915107e3e4b7c8a45d877c9d4248fa49f303ab291ad546f7a9ea81c427da141605f8704ae9042e3e85175f4162f213903eaf0e7f61c99d2b42f5f75df6983a4d42c947f3e84dfee395de42fed6980bf2a59c3bbe4aaf25a457cc1f2967d7c4f)
(pk 8 27 0xef190743e5b6344fca676217784aab65084c847251cc62bd485cc9ba5fb08047bdd87c0fd2848f66d6347fe84aeb7af917872af0efae4913c23a2760846131763e170913d0a236443afdac4020b23ec61717b7a854b208072bc471d050e88447d311f20f79cfa874cdf52bc4725d0385c969adb13720f78c869a14e4fe0e4ad45e42e9ab2914945d494d36f5b63f85e3e27b0cbe1048ebd2045d211fc472bd9ade8a8779c994e88d491a94be89e233eb2a58699021552d7c16d4492f7a6cc676be77c120ca3948af9d125d0ff5657ec44dd7e6b4c811f6743a7fa56d823821d757aa07bf0b9f5256b924ea7b1d0068b3c5e81c7f0ed28475794a9a177c99870bbb9dae7dd5a57eea23f9ba4b7ac11380562c342a3e5b30aad7edf))))))))))
(br 117
(br 145
(br 172
(pk 8 23 0x9f8f613f2b845fc7717ec7127e1a44cf58a8d569ba6cce75ade5cf2fd61dca91870aeeb428ac2eda47cd5f11a117974889e87150ec9321afdc6dc5f93c02e206d1c3b75b8597b4eaddfb61ade357fb8b29498e9f8bd9e917971bef61db69c84f17a9fa443b3d9b321ec6fe75afe1643bfb95fc32481e6770a4dfe37f898ea31bf966dbfa440b6d13c5c3af70e6deb23a95c0f0ba44c7618d45eda4d925db0eff1be924d3adc42cb5db9962f6ff81)
(br 202
(pk 8 26 0x638b709f5f73987a94cbbac0c9663be9cce8a5792709ffc2e09fb44c876f76cbbc4eabb042ac30c7eb7b82b2574c21670d4e73f558734a06445bee17a89e7127e1d409be06ab70ed8702ce2933723ea5087758ff59be677b03e6584a4281cee259bfbd1036f7e7089e7b3eeab6d99c1f5bdac4b268fb559be0557d6bf2e2dc973389d0b7e032584b054adeb6c56ab2bc9a0557d6bb1)
(pk 9 33 0x1cf6b1ce2eaffadf4a4c23bad6ab38b9c9bd4c6f4c6fdb9ee3ded96e0a4980aedc9a1e14a58d07d774dc4231ceabecb339cc4eeb6d2dc2abfaad07de317c9c7b4eeaac4b2111d2273bf09e0be26d8c70b39f08723bb6d262bdba1d6b39a6c0ae2ab13d18f7438dfa349e78eb670aab29bb02f50ee1139c267be057138b994a746fed1082cebbf430619e9496fa797f9ce6e93416af93713cd98363ade9cee2fb26478eb9aeebf997c778c4f43885463dff985ad53b06d9dd8a9e9c623a4d376f5c474e6fa27bf214df0286e4d2bcf26e80dcdfe73abe215fd66ab444bfb70ebde094abf9d6bfdaca33a3deee33cdd5f08747c49333c109beeca39dfdc57898195cba390594b7a8f15f22dc6ff3d96b931ce932f427e19874a5ddee7d639b49cfb9613edc03bfa4c5ec0abe0f815bd48a6eab6513b2f6c49ed81595d61361827b45cce1790ecaf6c6b2d6ede9378f0bf849b885c28747d1854a473ed1ec182c3a52dacae373415b83e4f432b)))
(br 154
(br 169
(pk 8 21 0x27f7751b695cbf1efc7e9c534933f93fb728d724f5fc3cc389f5f0f34613ebe0a57cd6c38089357cac4f0f84f3de081095a4ebebfadc86e99ee5d8283e8257b2c160c0b291f6fe9eda835bf5757d76dac73d57f389ea58395c88503abe7a4d30f2cd7f7583e820f2ee5deb21a28fd403acb3b0aaec3d9b8d401e984a3c7779323c0f035f12c0b07049bf58361c872bb1a92c0d3f214e326ebba76888376ebf8bbb9dee0167a0fddc6e83bfd7)
(br 115
(pk 8 22 0x499d606446fe1a43a92bf7649fa80d25771ecfe5fd2d94625fcf41cb9cf7d37248fef1854423b8c4961b10cbb3d3ad9c3d31565817b813c98767a93c1a7a57eacab312aefd1e7be2906bb139ea6e139092c9a7dc3b0333b7a3df7b58aed1ef727ee9855ea1b07cbf068c5113beafb2f58559e90e4c96314783e7fb919e08ceb97aabe3f926de869d59e0b13d861d8610393578431ebb037ad7f41b7)
(pk 9 25 0x172fcbf060524d0c050d5fc7b9e3533ede9f8850e0b805caa790d51d7e83724f0767b10a1d9462796b768522e4fb917727db884c24347c9610858a6fc43de80f683e82ee80c65713d0f76ba6de9ee82ff47a933e4d6e030d10d7c3ddfea56ebf6f546b6afe4e30d0784f03130356eff33efc7adea3e8c0c76b5a82af8ee7bb8a930b2a4d46dea1f021eae4affa2dc1576e2e72fdbd1ee7a4930861eb086c27a036d5c5ef5abfc3dd91847a4fc84af49db8f6b95b86995edebad62060a71499b3029fc57cf4a7df83e7bfd10c1e1ef592dc1e56b7e56b817d2bc5cc39fdce5c82b2657ba60fbadc57f9403bbbc6032b3ee739e47f71da18c138addb8c6a7bbf9796e4981ab1b7b904d5e49c38b1062b03c9373a07366e9bc6129ef5f0cef63dc9a192c7f1d45493eb0377a3dc3ebf8c20faeebfbd5f59d8257b812bdc1af1b3b0083e06e704be5c7386c030fb38253de4efc7bc157)))
(br 160
(pk 8 28 0x6f4e42ab92ae1c253c66bedb6b7b4bde7adb816e73121c9e48f1108879bbea3c2a78d2e8507cbb90815fea56dac5575f21e4cdb31cae7392d0c056db5c5c051ca1c2a7dc0f00935d33cabe1294e79dedae62ba0886be1517934d74b6c925878f21ceee124ddf9eda57d9a4f7a8ae165d2976cb9498b99a65ffc21e277bd6acafcd9b5ccd75cdb830541ccdf5c26ab42885fe73a4ce7946b4937fb2ac497a557d56da5fb957c3c199ae655bef18704f57c0fd77b65887ca060d876bbbbdfee2d68eeabc33fd5f0ec2afbc2495b53f5bcae17beb6b66360d9cd963b90892575cb6b3c3b390842cc702e373db3c2ab9084ee967a15b89e5596d05be9691d39cbb8323ca5ad39c7595ea10fd6782f5c05498b8793aef8871dae336d893c8703cd0d)
(br 169
(br 161
(pk 8 35 0x49412ef765f605d72d29171db25d3d8adbd1087631d22d7529f9375fc38bf8f2fb1abc6c302bf638db52fe9e0c6fcbf735fdce3bfad02f8b8431eff69375fb89cd4f6b5c287012bec327839d730d05c75a15b9dbd27f5f0379784bebba682eb3dd7f52acc73bee930bd3704fd7afafe013eea512f6b3ae4cfa1657c1479ca52cbb639e9810f2565e932fdc9e8f713ef4611e113da440252a5d70d)
(pk 9 28 0x2b8af0e7326eaf1ab2cdd7125d35261d8738c4974d27996ba6b6fc2fe11ad57e3c0235178ee9f8f75db44384739415da3cf65ffef5db2495c724a721de58d74ba4db310f810f6d69a2bae99678c27e59ecaf7e7ba6e5649b5d5e077e33666ffdc7ec9bcff5d6649f1fa2b8567bbd5e3d77a9eeeb2bd86354b84961b663e6e2fd378f7b48b88059a629f8f1abf0b7a1db68f58e0ada38bcaf29fc743ae507e9487a87ca90e4f23fac31d97f5d4d75983f703c1ef88e7a8777b645eb9fa59abb8b3586488d586bb46177751aa691f9a932e98e7bb6a8df72ed47ae24d7dd62131c57d2e78d857f3571c4bc3c7804d752a7b6ad92e85f7eb794635e3d6f53d96eeb6ad900997570e67e5ff095f279464b5b8c47a9fa1ceeda0c6b98dacb36be4b815c56ebf9754aeb0d195bf0f7bf042c7cd3110d9a47072560ffabbc0a0afea5dc4f51cf5b266b6fe5f8afac7948a68f726e1d98e357315a4425e68a9f6fe7a0acb4b35eefb82bdfa5833e93cd69f4e52606155ff5cd70d0b37197eaeda0b48a1d37712bcd98af5f369a94f0136bee0d368307b7e07badc4d995eb5b68d55f6386a2f5772ccf2b7abefa6cc0756a1c9af79b))
(br 115
(pk 8 34 0x5cafe7b0cae916b434c0f1b8e1c9cf6f506c62bfbb329496e4961bac41df598e7a0b5b817963dd184dee61c161539c42aca0d5825c1acabf06d26eb65b02cfb927ef6fdbd4eba33d07dd98f6eb417660fda62e61e8d087b93d3131c871dafe0eedc1a617f440e054debe3106a946a3defcfbde3ad7195ff2e26f3f7b01ee1f7613831e64c77eac43fffadc8b9bbbf8f7774cec9dba6435581bbd52b47ba86939afe6ea4e1dfdc1bbe604e3bb9cb5ba8cf47d3d2e7f63ced40dff47d221db2ccbd987a0c8d07cb7b59946e0b469618be4f3c6ca4d57a4088e87058c63dbd)
(br 172
(pk 9 30 0x3ac19cc4e278542d0ecf715c9de4b1590d26b771052e48e017fd73e305ef73d98ebb9dc778190d7f25badc4bcb90505a4d969a38e16d698eb957d9eb72e49ea429f723b8e4a405b1ffbb3348721815c5261da6816cf7127add84527f8282eac3b82cf6420193c5ed92fe1d86e1661e104c2abfed51827a939a49ba4ceb595f84ce724978f6161089fb47ba339b039412216a4181eb5985c203cf6543cd82f1f993f0bcf6e3aed6e7527b86e47bda17c1a57cdfb371c9546a8cc765fd3646e387fa6e37560596a3158a461c47d9dec7b3b9cd96f55fd6b1c8d534b961f08fa4d9f9eec34dce6feebf8efd989fe6859f484cda33eb2d2c6c8bafeb589eafb850e03eed7261518dcc72c4a378efd72afa4c1a432d69abff58ebb110db8e7292fb7d5fd373dc1a8706ea3296fbcd9b2c41663972b7cb0557)
(pk 7 21 0x3347bf7eeeaecc2ab5d64b935b6ae272ff8b6aac2b0515efe1b2af9a6153d7693037a140bde5f89bbcefbf0edad5dcf2176dcd3dc975585e4e5fd3ccdff0176cdb7ff18ae6766cd3f5bdfe295f6a37092576316dbbc435fadd460b29573df340b37daeb10a8d1e6d2950fc6cecc2050bef73364dfe0bf36fe6d05ed887c4e33736f79deebb73beecff77afeac182f0575e5)))))))
(br 167
(br 112
(pk 6 24 0x31bbd5254992d41c89db8760bbbad6bbf0c775dceb77997d03fb63a9135d867f3bd86911ee8ee3f97c173d288fe063d2113d7f)
(br 97
(pk 9 34 0x2ffafbd4d81ea10ecf557cd73a6bf59879af8d3eb3937c467cd35d36a67d4ddb8562e6b8ca7d6fbda317c2711c48a1ceb47d26b9f31d77a17158ce0f3cb8974919ba2494172eec310833d99cc76b4f2a256df6d70081e4def7689717068fa148761ec692567077b8d4f71cae395bcf6ecc37285593def5ad1ddb251752ef46ff2ebe9770794646e4ebca0846e578f29d90f4653f935a9b16801deab85cba65edcf05cefa7d56b7bfd1ea7b0c235333974af439775ca8adcb977d8d338053fb401e3956de82b871b61f2d7e5dc3ee3b7df2ff2efa8b9dbad3c7e5d9a6fb4390e0cb42300e79863d2f847463dfd279ea1585a1f55b293d44c721e6d427b2ffe8678fd187287d71dc17e6df9cb361934f6a2af9af959fd62ff2d5a16637758be27ef4da8beda27aad07d7404bd6b71d29aad9faeca3bbe5c72ec991f03e4f7cbe975371e21d62652321d5de5c9eb7b719bd39514f99c87c335dec7730e3cf1ff84f5d27feb65f2a3b935c27b64f427fd7c98e8f3af7a3b7fa5)
(br 92
(br 171
(pk 6 24 0x3ea145adab6a36d72055675c397221f5fa8a59f064f91c113e80e2119dcfb3804abb7297290efa216f8c3877595772e25b969b41884f4130f75c0d1e6f96c4f7f6d862b17dfef)
(br 213
(pk 8 25 0x1d8721cf4ba6dfa323ec77056a15feef7d5780303809f4a06490ee360533b0f5cf28f009ae2e5db935ce1af95ef92ed19aedae3ef4cf2ba4c873d5cb8973bd6f8875cb695ffaa3669e899aedaaf8936bab997f5430e779f6b784f8f7c89fc3e7a073690f9e0263827e1abc877cbe975c7778c41b1f65f3e9c8dfde90e776bfd37caf1883e0663b5a795bd1e92876deb8522176cb6a01b93f8afb607dbd47b8e2f8adf2da13b70ceae5d21)
(pk 9 37 0x57c9fb4192bc5afded2984c771cae5d6c0adf86d92e5b4daf0ab8ce2e2b975976ce1fa6dfc8c3cb1b0cfb72233c78136732b0ca6c0bb337c56eb1ced0127d0e3bab57fadd7f65028194d9673a058a3aeb56afd9e53e5cab532edb03ffc92ba8ae2ec098e0ed2e51dc75238d972ce102a661e796040f118c9d76a6f8054fa1f6f4736c7613e9e19493fcae73add7f498ae81676c51ebac0c4ee91d19489bf4423c310ffe02374db24e5da36c384f231cbacc73bfebe594b40633e1b6d4aa2b605b0f86db7d01b7e3f5c37c40ab8ae77d75bdb277f7a0466dbff0b295feb61e17d9c728730e3c675b7d004012789811f9f3a1c7386faf7d22f915ed78d839a7ef73ce113e3ac5fa8f68eff2cddea5d715f37caf61e6771c9e9f9ae3f335e44e1173d73c0f9dceb4f8e8ca3dc7215bf6e7d70a446595feecc7737cf4bafdbe5bda311e39c7df5cf3836cd571d15b2bad734651ec925c743b7a2b91a36db00947c25d6d21)))
(br 174
(pk 5 11 0xfbf2dafa8f2996f5cc5168768f7d07efc0102b7c08e78c3d5edb)
(br 82
(br 108
(pk 6 25 0xa6669e4a6a53bf1f1bf5abf62ef0b8e88bb556326ba9ee38fe748b96875d61d226bc7bfcda134f95ceaff49a3ca6bfcf02d4da23a23be1dc71e84cef9d5fea2cf2faddbd)
(pk 9 32 0x2df588f68cb5b0e43a9865b3509c20fabd2675f974881bf5d19b41fbb81bf5c7e781f3b84d596041b39c56cd5b8eae4722110ece2959dd6497f816a63c1a526f1a446f8b5d20d90fb57711a473c1304e0d2723b8266d670f8df0ee2d834adeffbf368fe431dc72ff309be0eedf135dc0f748ef451c676d5fb3d223908a01f595ffb23c8fbfb92e457c3991fb1321c8d3f4d06fd1898cfd63ba9eff678e8cade2d07ed30ebcba35fb8eda531cbfd6f6d934855c57cdf6b4c755bf3ed29bfc671348b341f1fd4209d18768f118ed100448f46fda843ea355692594262f865b7d955aa94768c7cd4692411f8f035b88d9edfa37e74955ea699354fac00b5a3bd651e7a4a6cd3f39e1c3d913af84b73b86fdb8feca795085d0e2bf5abceb3ae3ffc92b85fe23b921dd41ba1c760b55987da23ce90837e8e3c262718dea6df6322151a07f4b6ad6922ea1daac4603f3c1910d640b56fb67aad43b408ffd1d703956a17654f7e3c6fd1822f52b88d7faeda5c8ed3f28ba87322a1708af775bdb3bd))
(pk 8 29 0xad4cf3a8ae728d975c22bdc8ae56b7a50f414d72b83c57d910eb94fbe697690eb95b83eff70fd0056e9f5fbe5c72d9c20b6f003ea7d87a131476b7ebed1ca44ba2fa4ab753dff1b00be44f93f8e00b393ed774a996fbf509b4762b9beea14c4eb51d7c39e48cdb64195aba4ced9a25fbe44929e7b5d45977a14c18163ce3807ab8afd30eca2972a4d96a2ff2ba441f5bfe41b478df65278af3b877b70df19675fbadfb495f2a7a86e59e3af5c7ada975b8d1f3ab5ab7a6d4f56aca2b67b3525392e77b4603c07d9c733e03e4c0fdf9e493bb89c9305db))))))
(br 172
(br 173
(pk 8 29 0x1f4e44b1367ad3511ddd998e2787613c4e08f725cc6fe92cff3ed6e09b2226a461c6ac0dcb8adc967f3f9132e5ed62edf6e59a9f8764961addc7077f3d98faa3af568d7fb465ad9a5c871a6e9fb8ee27513fde11ff9ab704d2cf1fdb112e06b918abeb7a9e6302d59f423d7589ae0623e135ffc6a1cbd19dcf917cf94fc3bb92bb0223519c8621891df2e1e88966a37df26b8eab56eb13225c651f13ed27f72fba6b35c4318555c3af9a34bb325b8e1d9f427f271ed62f45cebd5a077ae7721ec44fcbcc67257f68f9713bab7853271e8e071c3ea1da8bef8c5b4b5fca0724b8e23abe279682da23506a63baa8d6faeb58ce93195bd88afc728fb35bd7728cbd371ddb4848f85bd849a48ea9e23b3dd9c7c39d6a0771d5663bf6a2278763bb98770bc769fb6bfd444f15)
(br 112
(pk 9 36 0x1306e00d4c4c53d22d9cd17656b4d6fcb471d6d7097c7cfe7447ae69c924cb9488d4d9e5ad7fb3d96da3aa2e18faad7c8452452533c0eb4c0de88bec6afd69a6e675bd77e3878d9e65d1c37e717d62e38dc1b89b4ad6d2af4928be2b6565b5a7251bff5bf648b0fb335afee2a7b1ade384c9e758532fdfd810afd03ddfdad8508d4d338df2f836b7618c4bd7717f26a0713c0f651d2cdc75b99d865e37244567e17adee1659e4a4f6cf072e5e1bb5cea52f94d9e56f67b2c1b5b8baee3dfd24b69b8efd8e4ee06e7b489038be37645f6febe71c8bf399ee279e46b7f75958fbe528b52b37f445c435c09d6496feb79697fbe75bb08c9d696a12d637f3db35373e4fb2ff56836ee86d22ec31abfbb5c2ad1fadad48902239bf772f1d8ebfa9b6d7cafe077d607bfc5e0675a96c9241ddfefd5c68f8bf16eb4377975719a95cf5246ff44d6e78f75dc2a1d836759ca89d7b4f5b70e5ec5c17217e93c0defeeb2999c2a75c95c44c06f169359e59bcbac43b205c75f31eef6c313836311c99d770bade7ec675afe572967bf390b22fe667ff73afe45ff288e6e969f27533e44771bb353740ec70d43721)
(br 97
(br 119
(pk 8 24 0x39996c6ca62fd36455375f977fa561521836e2c57fb64c6ecc37030ee364959c18c3ab94644fd9a9ff9e15e369167eb9ea4ddf4278d99cefc3a348ee172591b32f58dc87a2653cb4731c6a177ed0abdd1dc375b81eb996ae7d055f75d94377c9d77d9f2232bf1cfa0e3cab7036685d44e446c8dbec4e13ebb8c89aeb7cfa324a46c6acf529185caba20ef1bc23dab7d94b94235dc3b46d976b4f5eccc725ed0116b95d9a4b3341adcf765a321)
(br 118
(pk 7 23 0x1ca1c5b4595b8d4f6b5feeccaecb1be33bdb2c07fd15b29f497a3d18d7755640443d1b291946ca3721cd774b7f2ab93e88f8e1789297d1790ae46079ed2521ce45eca2dbb007ae4b39b47a33bea3402d90dcfb0e929e5ad17b8eb961c6d6f2362f65ed)
(pk 9 33 0x244a32f6e365aed1b3cc388cef85f51e790a2fca5d9dc873bef65ac2bfe439a8ef8672d1f6524411dd8eb4a298ddad2940c076a650536af69bdc90e5e2891ff817b90dc3621d77b517b5acb1d8df3a5dfec87a304ea31f558cbb37ec1b7fe1864f6076b216dc9e05cfdee35bc62fbabb71d593beb7ddd7eec566a9ee38bc2e0958c762fbe61ce69673990e0f371e782f95008c74437cd63e3909765bbad62325ab2d4276d1c022be0c76e3a3ebf90e38d456ef592bb338e5a7b0ac21a5c1b34bff4dad5baac648571c0a735fb5d3f94bfd28230ed1b6f8cdc80c2332bf650cbc3b1b5a032f897a574d6e2dbb91f1689709fa474e766a4b5f55be57ff50461ddca94878f98d862da8e2ee66d64f3d5c7638bf03f194c6a97b43916e8768e239365a337d7f1eee42afd9e7e8b91764611c6c87c352ad7b49e439a86ecf4692fede11f1c27d10ec8b64724b0744ee8c32c728ae5d43a777d075da93c96fd8d58611d1b64a5fa3946971c56638eef613d8c5cbd562fa4fb732cb407f2489edd6ecd7f31c7231ff57)))
(br 92
(br 123
(pk 8 21 0x1adfac39fddeb8fea7838fe5c4e3b4f9a7638cfd4cda6305a9760cc36bb2a2753c0d9eef90cf9cb0e6397f1e3c6fd72ec19e3493693b3cff237729348b1bcd7bb318d353b2dddf022d3c9f3f82f15c1ffad64366fc89f95ba72a0be7ea34fb8adff949e32cfc5e5ae4a639dcf53fc0776e201618c6e57fecc5fc8ccebb17b2d86531fd4f34718f2c43bb6b856f713f7bdc9ae4e1589df72c3ba8fbeaf9a3)
(br 113
(pk 6 22 0x2fe875d9952bad45d3ae15b38142b9f1d3ee67f12d66fa075fc96eb588aefc27430df4ba718304fca71fef66cd0e7d56e35fefc96b205eae396e72a25a5121)
(pk 9 31 0x29e195730cbc91129867f0097227e395f3530d4c23ab1d15cee4fd77945765f93feded93d5c725ac47738e4609474a77ffa0efd5d85e6ad94dca6675bd72234e3928bb7d531d8cfff55ad63f8ebed1047e32c55ca66717a4a3af97deb2d63be46b78bc8147c57e388e4917d5f13d3f2d0ebacb5a5d180f5146d952b82a56b7c1eae2f651588f4657edec371c57b9439460ca3b24981ec715e6e42708875c97b7dba85d97767903dd6fdfd7fa8d1682eae4fcd56e178325973f202fe3bb09db1bc0c7291495fea7beb1cbbcf05c2fec717f943ed465f91dcf5b59f37f37d5f248ed867c8922e88a1c04173845a4b2f6795d86010ecc777ceb1f7ae1d861cb86dd99be9c6913e9d39c96b7008765be7919763a845a25d807814702dca954f13976a6f558976b187022ffd7c5a0a772ffa540ee9fa3ec38145aeccbc81ef99763b10c0dfe8751a7dc5a5f618e7b5861845f1d127e5cd1a755893f6f9f75f30ec92c30d85e8dfc8ae87118762d32a4dc22dd9730394cf5b58045d6e4f05a02535d8eebbbb31195d1b61a1c8468e1a762af88df7c48a5c7dd61752879d44e5c34c2e77dfe1dbe56e7d3b90cdff5a3d7)))
(br 116
(pk 9 25 0x118af93cad6f0ed46fe71cee5d8dd1b00d97e54492a8ebbabeda5e05ef983496a9e43514d92f34111ea235dd88bd24b2a755139a951b567ac1b89f860ada30c959513aeb86a5eff5bcbbcd95c9bcd8704fbf85e511b97f27c38eed7fba138ddd3ddb5d23bb9abb99dd9f1c27b3454113e52cefa8d87bec576d2043b3be5355a7316b28af7f6bb3e7e179d7f3f41bdfc4f02ade0dd5c46a39a75a18f7f5044bfa5837bb335ebd226e1dea2a5bd76c3da9321d7f25e514d45d4fbbf53f8f8370d82df93ac46f9069b5bcf9cf0edf41bb371a53db5f2cab294fcd278657e47199cf5c331bc7607b1a668de7189215c3cfc9b26f2e8c877515e898d0316a8a6d56a33367e528d37d53b582b5fabe138451a97722be61b959e3bd5564f3ff0c3291b4cafb2aad7f71e7e13a7e773ffe43a9ac94bbfa13df2faa23bb9)
(br 123
(pk 7 30 0x47d8af1a9e7bcd81e7dd3726abba5ae3502ae5222f01729aef22bddade4dd121d456fda6dc30aeb906bf3ee274ddae0db28afb56f5bb7cf96d61bfca79e4de69f2b78e64c05777730e5317ce6bfba57e2715c022752a9ebf33ed31a44db86219bf445ecf5197263ff047943667fc81b3adaca2b9935bb349e06c6ad7679df6d2598d865321e8d6ecd9f)
(pk 9 37 0x7c873f40d4665544a3465a78cfd925f75953b3638cafe5fee72a3692a7e168bc76c3093f30e17d6421dc93d6e43937f9fb767d75b5a2f5ac5f06d46a21d7f61c76bf8b5ea4b151257d17c3b2a1a66381e0da889c5ae917c3b5fc96235bb7ca64fc5b835f94c9e5ffc89737d3f29eba898d6b5fc9ef5309cd4ae96054f29981c31267e193909f56d94fafd96b219299697e872fd2ff42d0363972d927018c98c0a1da7ce6c0b64975f8e45a0d8e987fb1b02df913b2cfbbb329e50aadd3f2bab26fb0c04ac9f3257667cfd4f99c9a06654b4114a61546cdf2f3e73769ae2788cc6735add2ca5f9a8e4a6f536f5b027baac1b6c8b53eb727ec0b67eb1537499e496cd51bbe0e52521a8fe45a7adac465aedd468f9b2df51b3be53b870ab0ca67721c03fe118e40f7f8d4ae43fd753e4b9bb1cad625d1912dd7ecdb79b2f90ec65fe0ae8d8cf9e918e88cb6eeb9fb7b85b9408d5e1c4ead4f22f8762a3546c06a3b56f18fe946466c37f69eef50ed6e8d8229df618557293488bd76a3cf)))))))
(br 197
(br 118
(pk 4 10 0x5235daa232eb4dcce7bfd2df6cc64b)
(br 206
(pk 5 14 0x57bf956c62f47bfa84fa35442f3a17b081da198e5b26830ee7f75b2d8667)
(pk 9 31 0x38eca8cb7e2e47e7e65fee7f7faae31d174d433b65e47accc510a2f3e9f9b664df3d5ece6f7bf8cafae34caddc7f384eaaf371cdc3dd95b62e3a31608ea7d26b77adf8af3f85fb50caf1e1a552b5bec3b1abfdcc2f8f659c837092db2b8bb6abfa7677195520c2be086a57dfdb63f97f7332caf3bce30eb1b8e6af3d9e5b65e1b4a729d4ae934781b6a2e131abe8eb5acb390bf839523473f511f2f4d302fa8e88b2c74df044977e3720a04bf61e81c82f71cd667d1cc5ca42f3551857adfc7ff1807c5c7f2f204469be3aa62bad817eb6d886db3db2dad299c96d9c6d1747a3eff3da88e88d2bc2f65479c8ff867f8e63353f6d9be098de3e4bbf7f72f3eef596ca63ecaf618ee5f17471cbce3ab93ea4e3968a7140a326f93f4482749b7f0bce483370471b807658e98e8f4dbe4a4dfca892cddb6bfabc2197afea629b3865b67f2feb6c3910aec56510a9f237eb68b49a09b98e6825fbfadd3737caf298e90cce3fb0c9e2fe5beda4dee4dce92344cac3c0fddc9a4dfd5f4a6c6827d619430b71771435781f75bfd45f5c53e5b3dd9c1badcbe6d9ec577b8eb1abba6e532199d6e4f63)))
(br 187
(br 159
(pk 6 22 0x33596af76d1ef817975889e25df926c60957ee76b95905bf90c624d339b59a7221908e67f191ee93b7)
(pk 9 33 0x1d6ae2d61b35441118a6eb12bc86c537c9aeb1af8674ce823e58e77e79e7daadc5132faecf1dd3758add05d9b8e9b7ca44be9602dbfb1d04ceb77fb5d2c86ee89e3917f6d4721cfca4a969f89e7b0e6ddc486c537ce7758984fdfd9d9be32c6b8a6e675dce778cc2e9759de756e2fe7302f7b65ee779c8dccbad8b71b94c5cc333dccceeb2d85c540ae1bfd36a2cecc2da27b5d56a3e731c9fca478dcd86056d62afc57ce33aefe5109f1bb6f8d26395fc114ef815b22e5f87674a2179c67a984a2178212b88159a7ba7dfee696513aefd26cdc5a873cd1d1509e57db8f73247c2a7f021e68cb0ceeb706fd62fd99b25f77886d93dcb7ef01173053d9be0dcfe265e014a1da7bba5f75d63a47e1b6af3a7e42678371f74e6092ef1a7e75bdb3b3acbe7bb8df87534f19dc9ba9a7181f27fc7bd0393709abc82ef1dc0a57a075125a4c86ce1dc3b1506e0b9cdb99e06eef8f7c8aef623f2d227b50e79ceff4fade152167e02227c417520bed2de3bbf3be4a0ef7eeb31dc4a6ba31e885bd5efce8da5755bcb976fd972bd277f2fe172fe53132785782b7512163))
(pk 8 27 0x1ee27e093e53933ee0540e087d605170d340ee3e69274443151cd5e51325e0ed7ecf192eaaca8f04b67b9433e056310cddb74ddcd8afbe578157cd620d8fb40ecb3d8c5a3aac2a6166b0d3e32471cc422d62af9a8d658553e10e0b19dc1b96e1f0ee07edfe8e703bb315ec7187f166a8861e277d7f91e5a2f4ddcc82c65b991cefdc4842bd7e4b1df8e66aeb0c4f6bb4713011322bde05e32e37735b9c85463ea1cb2c751cfedb9f70e7c630a1afc07bd8af32d91cf34cbda7b814c7b647d7e6ea15c5b5965b5ba7c424b82705eadf))))))))
(br 120
(br 127
(br 115
(br 159
(pk 7 31 0x2aca233dda8ad6d5e94fdcf29fed4bec2e6cc6a6496e9add9d814f73e584d7cf96ebb5315c655607bbe2b8d5e635e77ad4da81e7b298d544c27f2af71866a51777f39c64333fa94f3f094a0f27d971cc78888669a2b61371d5afe8f0cddd19528f7637cf9e4f391e1ab5ba801c668f95ee384a9b98556afafe4fde65992eef28e38e63d6b6bd94d63ddb55589)
(br 153
(pk 7 22 0x294af965f61d99259977f39c32f374cd7bbe7b8d433de8265b0aac37eee3ca53e43bbb5ff2986a35dbbd4ace65a98b73e0dc1f36a06f7ab3947a39e6419f134e946f90d0cea94556da8c95dedd328cf34944639619ed1f5a65b184ae1b4a08e3efe4790755df2fea3478eba6df6533)
(pk 9 32 0x9a15b1b19a3ddf7f1d414fc72b5a8cab33cdf78c5661ec94d2cca525008768f14d7c26dfc0ad1c25046795c72ff44ef77c336b25a7c659f81477479e6ef4fa08ccebd96e6b1aa06a688465eab70d37b414447b4b124e4fe655ed5f25ba679b5a4946dc74f8ea4aa10ed96fe3beae19fcbc608994acb3068d631618922fb3cfea3e11969a823210d7c3b5653f51b853e394992d6b1ad9c26866fe4b7a9baf692a84726ad1947b8d597c8c2678dd460d092494c787f190cd4d58371cebc610ce4c08a7477b540e3d2e77d5afeeb5b94b6a39134cfeafaadd333762ee3c14ef339ac519981abd2053e8d99ef63a316b4721525be5aaa17a925af779dc197b33fe5424b3cd4432a16bdd56e33b59563ce3daaef7b8e99af8dabea132ad4f74f9ef9ba359844e7547a3e47e4cc95309aac6614d1869765199cf2fe272d283dbee1ddfd6ed50dcea1ff5ee392d3e0ff5f3a0cefe1a0bb38ea6b2ff45595ad47fb)))
(br 122
(pk 9 34 0x32f5b778b4691acf371ddec3015cb86a469ad75604fdbca9e29638756db6af81bdd9df495d30d59d5f52a34925c33c997068984d5dac86a3b06b6b1f853ad1dd16ef5301b1a4b59dca79a8767ef2abf9e11a469520ef3c03d6007f60fe9ec39f972e357ed4f3f9a9171353f1ddb66f8feafa943b29b0cfdb0c7757d4ff715a803c59fcf333a44664b3a9aa743a3361b7c3a33bfab2d909adfa135608bfea8fc14bdb7f34bb5fcbb8b37dc4cabe13492ebd3e079ad52270ec0219a999e3f0cbee3d91bf598b22e092674cf3252d7c0162b643f71cc57b605c465277f03b799ad334348277f41604026abbe75565cf947781ea9b5328b5fc96ac997db2f0d4a45adb65e7953d173f1bf8629b1c370ec1fb0ca5741a9348a094a662965c4d2f94a5dac867b2cf50d10cc53199ab942546955a9ea10fc2aeba5a3118e47980d4f3c8e88deab4c5f734b2b4f31954f236ae8e0d51877d917a4a3950d29250771bd299846c8d25ecefe6e30e69523114bb488e5eabfb8ea10efa3ed251d642e258c893cfcadb5aff6e99461dc7f45fed23043f99f7f6db1c010bab23f51f9)
(br 101
(br 158
(pk 8 28 0xdf37c4f8d11bf68f8543b6bc039664b18dafbf867946fd0be62ccaef8d65fcc8f37911664df588672bf6397c8eed5e270ba89beab8863262cdaa6f88e3277ceacaf331a969a6409878b31512fd4f27f2fed51f8df8538a2fa6499c2066496d7a3e797d5017935d036a9980a70996a91ce14086a77e5b5e13bb3544ec3c58b562c936a999840a2eb19de6b27f6fc68640dd45d7b8f63588c473df0959dba605204c3cb49dd2cc59a85c37747cf91371ca0fc0fce13faeb297df2d7bd5d98a866fe24d43de3b91666cf4a126df1951bb0fc4b5f675b7)
(br 160
(pk 8 25 0x23e17c408cded9555f8d6e5f681c61293ccd7cdc0d57aa30cf87949b0f118424b6ab19b88695f7796d564b51a41396cc41515dddcba4bd9146ee7789e761421aab1ad3739eeee394e22f514f9ba8293652b9de25c23357861099e5440e95b2cab970efaa33150e466ca13d142a0a077a83e1986c1139ca5064b2956cbecd99de0d612bc189dd429f6c94b298efd8762a19dbe340f8313bd286bc4d744dd74bd3e6bfe754132335e723c7aa52253f79a7c1111b3b5bb55f9c3724bf6157c8e4af3304dc29b827947cc2f56098cb9267cd375d5b1ad2f01ee109434aeb9c5d118e482960c64d7d10ee235104d4cd5f924c4c782f152d84f2606a2df8b)
(br 202
(pk 2 1 0x657)
(br 99
(pk 5 17 0x3f6aebfa3c49f937ccd6e19b39f3aa6cafea53ce3794a6b51aecb357dc5af)
(pk 9 40 0x24dab1795d3559f73e6949335a6e8203efbb184d8b1efc6c6befac5d615abf72774d4f7cb54af30f204e73aeee6fbd64c0f393c584d77933df30f39d4f79a148b5dc147bf04499e78b3594b3e2691e261a5284c7ccf7d3e82739e75605fe1f260dbf91ebb1b331a6f83eb1519df22d493a9e359840dabe4cb1fee2bdf731d0a52cf9879690bdce82ab9b9988b932bb5e77cea396aaff6e0957f32035af17ba6b76f8c9f739d7faf80d5d89b385704ee1eab4d5ba15aa820522e6f263ef7f29587a7c811904c2b53e3265c54459f3e129e1a09ddccdaf0cd9d5f5b054f73084aedea82738153731934ced5195b99737d66356fe19599841a531caac465fcd52f2bc64f3334dc0d0e47711d283e47c724bd553fe4151dd321117ff95b2c4643f4df5e17b7c6faff5f1ad6e19b3bc9161e71ee4d74c61da851e7555be5af4d70a15056e9f2596632afa97bc56a5fc2ac6c7d761b95ef53cd3777ba647db97f672ad7391e1116cc9c3563cc0917c5eba3b844e7758cf7f7ecaf5589a65d323edc3f47d4b1604adef6df23ff2036a52fa499867aad79666bebe0c318a8c9e68fa8c72237f731d77139f71ad3e0d1bf169b96c0d6eef33f1)))))
(br 167
(pk 4 12 0x37cba661b8e5c750876ab7110abe8f)
(br 185
(br 106
(pk 6 20 0x2ff940cbfcfb8ba59a02dac334f9ddd626bcc70bcdd2acb8844ca6508c1337bcfddb89a26ea9923f222ff1f7174a36ef66ad6ab565fb191de4a1903cc4a55980f2d9d)
(pk 9 36 0x520bed5e606a32d99d45de1377a9e657c580e4cbcb6231c80c7efd9aaaea7bbce13266285268b3ba67030fc774c96efea265a518bbe08848b3299b5464259f89fdda4cf6523b85d7b0789c722ec7c5987fdc79f08238b1a6352f9d5e17b846e7522c18f367205ea669a5fd6b52db8ce4989ab066d617dff5e1952665cae35676b75133a3c0cbdc26631b544e2bc58c56b0cefeab0cf288584cbaf778ced875db7085e573ab5e0fb644eca2e826df782f6f35ea67c32b7af8934dc46774ae8fa5515b96c0c657f5ace9af384d4d65af880f116a54d6a9e63203f855cc35270dfd04568f6510b5fd2134ee8176c8f6d81e4eafbbd56d78d63ae945ad79a12f5f0e9797fcae2ab74a4c936bdfb2bade5b515b81b362c7b326731a4d33ba6a78842a2ee9a88b2ba6ba45ad8f7fb3a8befa4f28f5599b7c3201d94a5d347d6f5196d9a2f4249a0eec6a2356ca14d519138f78aa279c03a155d2615651744df5e12482fbd8bbc2cad5798c6d1a9384cfd3135b652422e9c9986b4b47b8aac755f4191))
(br 169
(pk 4 8 0x1f41259be35b2a7dc55f)
(br 106
(pk 6 20 0x12505f5228cbe95af48a95bf2a7a9dcca965df095ccac77ec198963f70bd53e2a8b823591f9a31385fb6d5ea2f3f8333b9a8c7b72fe5fe9496e99e68b676a16356e2f65db17)
(br 192
(pk 8 32 0x234ced8bfed8edb2eb092d7c2cd4fa446b74916936f82ab7a35bccb5217c78e43242ab0bdedc2bad909387475f33846e8d2ad4f226818d623902579e69f9127dd54f0bc9baa6554ade01fc31e45b1c5dc7d108e12ed58b3aaddd3bb1ac812bcc70dd6f53d44dd0acfce1fda084e7988e9f205d6e9b54e999035bd28c34fc2a0f35d6cbd9d5a3bfbbf61ba0c8923c2ae8f52f482e8f6b5d35bd4403e3dd37ed4fe1bf8024d6d819082725c64dd2d84d462c2a8f15c4bf6a78d6cd036f83d83c6ed1bd74e556665baffaf)
(pk 9 37 0x26b6cbca507c32e3876cad78141f47c62f507f13cfd4f29037ab666e1fce433d35bdac5783f5f116f61ddad044e5b02ade7553c0e6e20cdcc92d3e6bebea347a887e4fb2edea94a3207d609d58b59962a7d1f7f0e47f0c9afa5b580edaf2f48a8c54739439c30be3ffb8459fed65aeffc20a8c8d48c0782a5d6a9b63b3da098cbd6e6dd18f2a46aab3b994d615943481b7189c65425e912ec5b2c6ab7a8a3d46ca83bbf98efd96c9bebc46ab6f8bba417afeafa45468f8b4df34d92103b3f81b35b62343f74d5673bac6b318156b5bafee22424c2f3f6a88de35b0c0ff0bf6b7a9ee929108f672a3419ba3c4dc9b623f116458a8d4a572e77dc28f09d83e5b2bc813abacdf74a6b4724a0c7c2f70d126e0fe3f560a94a2c3cf843f29f1f8670d107715d502a25467983eb7ca8bb250d32edec81a505eb77b1fdfb5bd442f3dd2a3c4205d1f17c22ee6ea3db0cf4aac1e478278fa3cbe0fa14f32bdfb1defe05e2cf36696d562f4269e62e57bd4553ed536edc156ba2a7bf761f3b276b7676d945ad605a54123f7f7483144f3e141089982f33ef)))))))))
(br 122
(br 160
(pk 9 39 0xd522d4a6ef1befa17559e312041bd88363ee953e2967cd5b495e17d79163b90dfdd5640a22c31d925c77ec038a46b5f137eaf911ae3b0d69a4a23924e4afc11f2af8cb6a223a8b71e094a7c6a0790201d2546c2a3bb0daf6381da95eaf90d38da4a82ab55f2498e3ed03a3e588dd2c22d052c76d504088d15469d7b8e9f81e8fd2abfa394a3947e846bcef2f2bc8b79b5db75556a0754700e40b0d5f47c4d2798ee01d5e9024692dc77b2c45eaca4a40a8492e386e9fb5c62f94131dfb126be0de3e3ed5697c8b117374d33d3ea11cbe69492fd998d1dedc70e324b0c2adaa17c9347bd79af71c3b618e66e883be17ebc56238c5ea63ad31a8e5c9215c346c75928c986d7e567917627b33c8dd57cbf601d5f17c96e393c1af635b42a01d118f8259eab00e4f2345e857a8efaa3edfddc7205fb3cd624b17d42df0f532d6a85561cbe184c544bd70ee6a3cc77f90ef4f565c70dc9225b7c1581cea7b230c86ccdf5f4a2326e3b33d2c07d0a8847f26380f279b35909677e252bbe23ea58b6bdae12abca02a6e77994314b374284b8cd9af3cd1147c3725b57ef8e9160688a3e666a9882f8d90d24d56fbf76b)
(br 180
(br 161
(pk 8 31 0x7dd2632752f0dd463935ff22796914d979e9f33ccdb428e6f14b329ae996249302a7c642e4e0fc741fe1a8c23fcb5eb60fca437013ac5d331300a87c7314b61fa8df34225eb9c5aa2debe148575df902798b6bf098bbdaab51b8e13659d7af13df21345e7cda6534d0714240bc8a3e2ab5538b03e9f57a1f89d8a5fba699eff5bc612ad68230f11c1412f1c2ce69c293e157bb54f932135f73a536b9e77f18cda8c98c7213fce28fb9ba74bfad26d5b0a4962f51d7a598eabfae11bd7323a278070fcc60a3849aec57c898657705d6dae13fbe47c635bc698b5635fd651996d093149ef93147e8603f8a1e78bd662998b065971f58e86414757efcac278c35227c5679b4c9b67c743733fe5ae3907fc735acf3d98ca764e3d190a3b9c58c653faf09802cf6b890d)
(br 158
(pk 7 25 0x147e06a33dbe5ae409996667508f383d37204eafbe4b996bcce204d72330a6f56bfbbca6f30199e14d787ef95ff546a83664fb35c0f1a3cc66bf91a4dcadc4963e48daf56a0fb8eef25b54a7d66bc06f3805813ca4cce8b19864667971dc49e53c53262447c7e961919fc8f3bf82464ac017cf78bbd789e26c60eeddb698dd63ce2cbbf90ef9e658d199ba4b2f)
(br 165
(pk 8 23 0x460ffa86755af5117c32194d1c8363ed1f1b9b78e09295d3e43bebdb212dacf9b09a9675ebc8d17eafa6e8b1541498ade5c9c1dd5758fccf3cbf5d58ebf96bc2fc3513641e4dae9af1f9f24fc50cbe5363b7f0cb53364de79af33cbeba36684bc1b88c27866beb26bc5f4667ab2a32ee8e2e9c946ef9b449aa397b6575e23b2e35f9a4a88ada5eae3975421209ed2ac8c72d1cf63ecee3a89abaaf8fb4fd56c693c1cafe451dc7634ba3f6319e931b63e3f13d44658a3a0940a85747d8f705609059c1fbf8bff58306e06c326a2c9a41f75a850de1b33)
(pk 8 28 0x9b9ae5b15033aa9da0ac5564b89c3a644f09836cb67afe1f89e79bf384aebefbef3e2abf7c8c86e7bcdaad1fb94edd38fafe0aaec8e0fcf33dc4f55831eebfb1a0f88e7450ae96c4f08e744e4fd7b042d9d1955a6e812ac856e9f63ee1209dfdf9d56153cfac23902a7814f7284c84a8cbfeb8bc8b4d75a14f374d9c1f99e3cc53cb32f17686ebfb74c6a3197c848ea6dae1a09c27e5819348eaeea9983194d7596d532c4d42a3331746ed771dea7983b98f3cc8e83faca8be5af17c993607fd3326bebc0d93daa5dfc8664c1f89036932fdb055760d81505d357a8b3eecb25d622755a4d0ac53cd7e13b1a593e32d7f10c97f1d9f3ba6d28cd4ee8ab2c262f0eecb80d4985268b2992e4f868c20deb0376463ab097db7535efc0d0f849581adbef))))
(br 154
(br 184
(pk 8 27 0x16b716bb5e32c6a224d1c72f29967ccfab0cc4c62d500563774d9b5dc426c342bd58d090d4fd7749f106bd41b18b1abbb54ce8886e0f825a9980eb107e7e911189a7703e5207cbd038c5625b510fd1175afe237b2076bc3f46f0c135ee660d4d8c5ea672dbac4617bdd0b341adeca1cb6b31544cecd11acc291ad3f952c2cc55ea0d8075883e9bb0d22936bc9a0c5ad66662cd7b1a4ba30965e497a81a9e9b5188e121f8cc7bd707e5f70f1163f156bd2293bf)
(br 194
(pk 5 16 0x42b1ace8f8eba68d2b9771d423b9ec3f0aac5d623)
(br 192
(pk 8 31 0x21a698e578d5ad7dd47d5e8237f0ba15442ad784f7b2ffc74942629cfcfdcd97fd735e7717c4331aff54cf6d14b3c6ae988efe7963b87cf5d250aa6c5f330cd7ed55fcfd8dc5f495c7126bc88a5aed7d1815658677617da1989a4db23ba445f4dbad46d7b5f0c4d0975acbf7f71498cafd47426a85f6158b6799b340c8fc984c27ebd3e13efd0aeb0c40c0a9f75a5887c464da972e27c2beea229b5d7dfc5217ac9442f86a1518bed92f)
(pk 8 26 0xbb16d8d3dc0fa193cbb01cc62db0d4f04496f6850ff3ceacd65096c98c6a911747e9f149e4e84e23a10a49ffcc2617c266c91a26790d72e3a1b8141152530a3ff34283eac89e7b2f00152a6cf17a89df33c5f1fb2a5b18c37fb80dcf6575c7ee4f5e13d255d902371dd9184dad511ab64a3222f91b7f16c268b2e92cee3ee0dab08c272f84daf558256d1106d77037a4bfb2c5974860fb0fac22c482f8bcf5d8eea32609efe934baa3996eeab234c28cf6d4db645e918b5fdd63b87c4b814e8a1bf9262702c583556e991fbb833681f48a622e859ae9ab2d93ee5e26458271f895b35a53b933be5d20596a7bb3512d87e279171f7b35a5b511d74eba2201f8b3da22354db5c815dc76fcdd3045ee1389eb975472bd257edfdd4f11abe652354884f6dc33d86ed7d533))))
(br 158
(pk 8 32 0x3be2d4c2e5b3ba7903d425223bc6db5d8d5e6dabf9c5b69b8c4a44e797ed46eb21cd97f3a6d6bd9ebf037ef54da1fbf63b1109667bfc282b1f9917f5fb2a229240f67a58985f26c7f44dbae3575e3581e3a2732ed7ed62a1513a97fab1919f5c09751fbd9563a8518a6e062b5dbac4bd53699445ae917ed7fd30c6baeb22e6d22db50b5d44f31d22f2ba68574e343a28d94c8bee983eb30ee8e3de54bb2f5d6888f3e2c690c0ef167dc6206753badb6c89c477799de66b5fab25e3543f6ba6d422f8eeecc370bb16cad5c6902f33326c775fc03b1ada5b6ca8cc67e45206bcf0993aeb557ebf88d178224f)
(br 174
(br 196
(pk 8 24 0x2699d0941bac3c5795c5d206ef4135ebbd6d5029023172c29d606c502a18b62dbaccd5f21bd4c9e642e682785ffda361d975b20f191581b5e2a3022f0073f2aac1577c6799ae91bd5175d41db3f5ea20335a67365ee85cf35f33da361a65d16e9eb9746965891592f6bca66bd4a88266c5dd962ff326c2f8917b3db20b992bf9467beecd6cad88d6bd022fb7abbd7635516cfc8fc2ef5ba407baccc973cd9c40830187cce86c503ee72d8cf16097cb564c1fbe434bec5b0ff64330a10c4ba9ec82333a2df7b5e6bc4c321bbe4bdc44b49abe171f75b509c3c4fc56c85337f249ebcd7899af0bb6493cf62ab25f958cd782a5e46d485f9e28728fcca2f48a6dd4ca4f3d974c2f566a899cd7ef9f)
(pk 8 31 0x15eafbd42a8dbb375ac4bed568223ae907c0a5d2f45f09c64d95797daad045decd1d07dd24359995d2cd31d1b495230a33999ec799d99d544a6ab76a928237b2f1d03abe8fbda45b24697e278ef4c27ea85e966336c9edd7fb01de5328fdb57e912ebbc0d4f798bbd3077ae639ed459e27bf6436da58ca9707e4736bce46d971d237b21ba8b5c13fb678cd233625b6c8cb10cc7ff2198112e87ee39d5e70ccb6932967259ce4db7478ccead2cc1f84de319831599466bb6b8bd4dc5160df55de158cdaeca8b7c9d07e1db6447711f7ca33996a83f1513dde653a7b578dd7b9aa3ce66b113abd15b2df97e3365490ce66129ce3182d587b6533713dd7e532cc0c5619d5850cfa40fcadf27dd16ef79864236fddeb129ba7ae08179993dd759))
(br 64
(pk 6 23 0xa6f306afdaa88ad1f68bf3c5d8fbcffbafc1a6ac588d75ba62f80efced2b5ea3f48b0c0ffc86e8d99ffb3f64f208ca2ebd20c28fb)
(br 192
(pk 7 23 0x529afe64f88aba857dd564ead51748e9b33d8efd95e6d00b025353d3623b6427d11dc6e17c54f5911ec37d70e586da6d5d39722290a4f208fcd45f75fb75a6f4728bcc023cff3c9aba7b3bd3e32a7a6db68b5df67b572eeb619b34423c7cef8c7393abfbd0811d8e372ed19863cdec33ead956542a32f)
(pk 9 35 0x4e4c1279e1f40ef3517987ecf2db2c97514dba85472a37c8cbf66187e9f51ae8cf0f87e1b93ccb1fb80bd9c5879df700f043ee2980e058b3a8e9df22fbc8b9b11a5b030d9c58568228b8d0de4d23726d029f8f827f687c262d1f0dc97205044f104077deac32ab0fc0394c7421bc6aa27dd5e82f1822374de9006ba3a9762d35a3a6c6d173267ad9ae8fa0f4d470f65d09a1a3e153cd8607e7c8e14203e5e27bab71e540eab55955a3f7511d7bd360525ca8f1f07e2a3b16d1c474f89a636296c0389d945e23c120622371c59e6fce23b5c5ef9eb09f8194d8a863f74bf652a7b5c4f0d31788d2bc43c31ddf27c9846a0890c9a522a22f61a8c4f11d3eab1bb47d501fe922d5e933cfa603fb48b31aadf27990245e1b5d343407df70fd77444f775ba5de3a9f069e6ab4589e8d2c30ddaae9fa879e089daa0d13efc7d88fabc4707e142f6ab2d228d8d536d75128ae994eef9db))))))))
(br 117
(br 154
(br 160
(pk 7 19 0x19acfb73c854ba21c9b0207b296b0a9e6f3178d6613df78c0fcf4dc5897a6cd1f2bc1f056a8f61ac9ee78b2d88403cf189665d09e965ba78da92607164f0944279b655c27868935bd7c1bae27f5f0f73fd5716d292e80d0dead9479d)
(br 176
(pk 7 29 0x1835ae2f518843ab693af92d5e9e61fac5b26abdd56cf5fc8bb581a06ce09f7f635376bbdf1ac7be695f0366a6ea32581ab67bc28365ff883bd1b6b3dd6bf96b1f89e2bc587b217589f770ec7b8f29f25137d7d528c27ebdc8afddf0c1fcd8251f68f5fd72069bbacaecf7e5dd0a31f11ac5e07a6e7bb5c96cd2bc429a30c9eb5a2258bdb5c0387e8533)
(br 184
(pk 8 37 0x32bd9878c66e179ace78b10ba6f19e4b6a799cfb8accb14a9f7e319333db4350a09efc62673eee98ac1af7c939f8cf8b0519c1a250f63186a2efc56ae066533c9d2cca3d92c0cf2932ee7f109cb90d5982f0aae62c429a17b284e79c9a2b2da4c0aa5d3d56c69f8f70a0503d504a2f74cb67be45b9c8f672cc9a9b8ac0d567dc679302bdc2707c0ae28b269eecb7f04e254dc7b3587e3ce4259819357fcd18c5e6532e7c584aa7885476b13712c2fc457f7b19e1488ddc5dda8d812b1a4c6a8f12d495f56fdad19ebeab24d5f668d63f3ee0fca51eb949b34a3578b22d66052683cb9498544d1ac7b670a80f213df8b19c18bf03539505e1f8f1ef6995868fab1ef543f0220967e671180e26dfccc5dcb1888d64b7b3ee062b55934ceebe59aec2bca0dd7)
(pk 9 29 0x218443bea9df06af9d3f65c6669eff65d30d1f951175ebf60d2f4c72e4cd260ce2cd511e7bd51f98e7b5b2b7e67d58679a2d77fae358dd4de4cf53112ff60d8e7bb814478f773aa930d016bf8d01a86cd5980512cee02dadec677f0f7032ff54afc98ae1a5fc44eb71d1a6e488f12fccdedb61425a2d86cb8cb8685c2f3300e2e7e4ff5a3dd7c71c34bb0ba1a2ee4bf2ee781fba2d7e7b71cf38c46b8f0178835e3a7e8f27f5f67b1c9e1fd7d9d775fba16a77dc422d7acf7c5b061a2178c2a214540a40b89c5aace2111a184f6a8eebb75b2b9d8102a8627ae5eaeb71204c3d77339ec114425e3564c1e303aa5b3cbdc079a356be5b3dc4a13a9e676696d776acdc6b06a1883c0adc6611aebe5de2c27fa9162a8f01fb201e8b1adb221046be8f7acddd674433dd3747995bb6b5772d976775c0dab03f29066324c3e6b93d1661e650518f88ef98c340d5b35c1e21e680c4f1ef5c438b2d8155c27b6a76fe1384e3dc1f06050bc17a4ef600e0ab1936062cf549d5b5c4991a2de32eb65fb1dc5f74ccd07c56fe06ae48b8f670029bc7c6a7b9ef99d813c96c2790d773dc150ad7d5334d))))
(br 145
(br 158
(pk 6 23 0x4995a4c025b037158b3afe7b9aa59bcc278d867c238b3cdb68f7218fc33e982f6eab0cc31ab27866358ef7701fcdc5bac663149a4479d18a85f947b9d)
(br 166
(pk 9 32 0xbf0eddd51d9402d69345d2f4949748838d480b2cae5dde74dc5926f729ebbad90d24596de77be044f727f7e1b0932bc474d1add6ca4f1f1ab7fb65f949345c2e9d4b6174fd349e07ce2d0b50ad4892eca3593a9edb3d49e7be174dcb49cefb81727b3b2966e40aee7b8294a8b13eac652f3dceacb0a9846a39478f3cf33d6cc77ed56f24fd1f822fe0bf64930f4592eab2689a2e1b96939c1b13c0af5119029ba18f2a549db97e2eb68bb9e57366eb6b5051f175d74a4e929b6ee5293c7913d356e0ef7f165fd588bd50b97daeeb755a08099f36ce6a9628fbf15f6cbf8b4d8378112657934cfaabb9ce1b9eeaf4a523bd40227902ab5f8bfd57996d6e23850ea2901588e42f166b55ea7925048bf511c8bf1a6d948b47d58275d432fd020bde38bc097ef25b0f926c084aa53df3ca9e52bf42a08ce77bf8a4ae9b09f16a30fd1e53ca4f7dfb02e7afe5189e6aaba3c3fbf0d)
(pk 8 37 0x19ca5175343f0608bce529189ac29b5594a970230d206f2956919dce33bc9b2c3c4d634e70ed46cba6e2695a185fe4d34f7e2c13455b693bf8298d6da2c0aaf9b64f0d26eda2fc0aee03e2e980d268f67815376e25dee5289d279406ca2b86ad9373dd166203018341102b881e153c99c625b7ed7fcf14a8b430aa6faa5774d773dfac06d280875c2b886b771ef93b2d2aac1fdba2c11bf14abf0faeeb718a6ca57b834e87ed4a86272d9ce7ed355f15634250494329a5094117ec9bd6bb8a5d5653a6e39b9ee2b5b8238313b38c6081a65bf458c56e5bcdc1db389bb25fa970a44bfe78ebccda09eab67d2afd0d94026b)))
(br 151
(pk 8 22 0x36ccccec08ac230bb3d226701ec327b3c3f1e7f189aaf931dc7983137d4ccc30fd6e2ddef54d29489691599757c071e78e2d5673a187f23e975c07cfec096c4e7999d23c4db1744e1faadae3393c83b4cc563125abf7e13c86e2afa2f3425d4abf7120447248c55f2593ce80fe787e6710badded71d116936bbf6a5e1ebe74fdc812fb7a81a09990d7f6e35c159db6a4d628b3cc759bc7294abef6d8ac62e2da292f74c52cedb516061fdfbef84bbf850bc847f6badc76d614c985de330f2d25b2eef38b6b322f0213f8e26c8b5c394313e5)
(br 160
(pk 8 28 0xbe173c5be2c66a78181edc62e9954ab2a570c98e5fb6dcdc07f8cdb862102a0daaae11ea73d86f24dc5ecab49160783734b95b1d0868b1ce025b668020c9f9b33ae225f6d740f83747d741b6d8c562af855948e11846ba9603e371491fa85f7ec75c302ac5fdc3b55abc3a57b589ba1586a401d1c92e18f2799ecb2615218adaa5b356be8d26b5e4666ae54942e0d604ca81f862493e3c7b6d4bd5905e7e78ddeac9e65b618345e3b0bce8afeafec49189ec560d1d2949442c33904ba575572ed9dedeb82e579b)
(br 158
(pk 7 26 0xe11ed7e4ebb67458ce0a3cf6247efcca5af5d324aea4a2bc0cf344755b403272bdea4f2444fab2945d8f9027b2bdea3f1d3317ece4351afe8dba6a5d7189664b159aad7019999d4a93b70ee5)
(br 167
(pk 6 16 0x136fd74bf8b57479e5b474cdb63cd58c2ab6e32cc3b6794ebb8abe4335f28a5ae3a490fcdb9ed901dfa15164365a5)
(br 202
(pk 1 0 0xbf)
(br 184
(pk 8 30 0x33c1a096cf27b8b2dade35385cea7981db3c8ba0f0bc85264df3d34935229bf1e68c6724cf7cf2ec1a0925862151b1e2b80bc26062d066d56ca1cebaef53db69f88cb6ab4165da24decb109d728577abe35861b93758c79371289a0d560df6a0ea9aa03bf2ac03c597e5da7883ab1132d288ccb9522f0c815fc7e26efcae4d27faa74b15298ec3139841f1d33aaddecb67a08172bbddf9df5fd975ccc4dc1fe1eb93749682bfb7146ce33ed92dc55f45e69662b)
(br 177
(pk 7 29 0x9325d7707c379b87ef55fc153a49f5a6822937ef5189b8ec9db85d77cdd9c932112fb54d874ce279eeae488764f022bd7f6d41f338e817c623d4bd5737e1d13bdf09d8149afcf7db59eef5b3319c2e8602e5e07ebf809e71d5d6595ebb24998469e7759bab752ab8915fd37021d9b5f9664b57dc41a084fcd)
(br 176
(pk 6 19 0x294ccf7d62cf02886d5b906cdb8506667178761fa6807bcbf90e0b89ba9335d9ebf87e1b866bfa917abd20496e3c78ae3ab1cd134ac3b366aacc9bbf)
(pk 9 37 0x9b12e23c1a0dfac5b65794a23efee4d9cdc03a57b80f97bee01f36b607e0d637f20a6d7f7388f8274cc9b2b0af040b64f8db94444741030dc3bbf2940c11db00614b1f536d5e4b07d7fd517ecf5617f2fece86f542b2d53707d7774c678f6dac43dfaf43fa5332daac5601258284fcf73fb947ac5b25e1fabd67984174307c813310d495d04436d9186e1d5b36d5ef5259b667bf846560155a68e73c77e5b4df2875b6050ba6e0fafe0bc534a6108d571d331482b6d0a0ca50b96db77eab258accf2608423c78541154706ab9a56b754a501c741f2dbf3abd5fdea07dee03e9aad0a67b54f755aee154d10d9ccd94d54b03e57d6268a54d7ed9e53c9ee406af2bb5af1b29626d85d56da8f66a52d694b1ecf74d04c707c3bb936c6e31d0adbbf46c8243fd94a1731c72a30ed620fa36fdfe7297adebaa5195925c725866db0eeffaee210756fc0c0a4b884a55b4dce774cfbb8d7c1341dfd7e03c77c633d8aac5fa6ecfaae2af92d4bde39d95ae4d4dd662b9ad8f15d373eef719e6caf2fed6a91d19e4c96b1041bfa4a667758621259ee65db6855ddde670607a680eac4d2b2cd5f71cd)))))))))))
(br 167
(br 97
(br 115
(pk 7 22 0x23d675f00586dc63926c7600d11390c42fd92760c02eb1e67f234d1e6c715f06397ec1fb76b48f9987442eb3d81f48bbb7cbb99c44d7df87a80d7dd2d6b380202833d986c735a678d1e65670c7215c19e6a14fb2afdaf8d8cc5c330eedf0dd594db5ae9d1827e53a95c757b05f5ecf4da8cc36bc3a38d3e7704fc332cce3c46c8dad519276da4cea21739a5)
(pk 9 29 0x6d7ed6f7f6f951f81afe59b7c9a32feed50ddad510f6df0fe5afeab0cd74f22efb4ad6f0add4a6d52785dcad09ad3b806a3963b0edbf773ca4a13b0f2e99d3e4fd1278eec3509d4f63f9e7721ec9ea2a34f30285d163b975d3265294a2e27ebc3f9734a1f9c97e6f9ad8509fd331d3e52bc94a7f6045d79b71b5e39ca0fd7f19966a55cbf6c6f268ee5d1cec823bf1c84edd2334617cc537efccb771fdaa339b2fe3c2bb7c843dc58e44f6cbf6ecd44cb8f627b1d46433caadc5ad19c4faf8af7f28c5d1f2232d289ff233846138fd16df02926642fb0f35ef231a3e8ba51bf2200c79af6d2b8e477559ce128171a45f4879b1b1b9406bf9f22c467f31ad93384f4aa8e4f95efcf2065f8c8199f383f727ce3ed51c2e796ca7c471dc8ccc65d16014887e2319d1864dae2c6065709f266b7e4d681f8d46394d8933b877cbaf0f6677e02819e6f507ff26bd8c93a30076a6cafab77cf))
(br 92
(br 115
(pk 7 28 0x57a7bbccbb856ea55194fcf509e5fb1fce8d5d4f3df5bbbc0af32cd3f0ec9abf8e8a7ab9184746b684cad4a74abbb6d251c3b45ca5793b8c5017085cf29288df743329edf62d1c791edb6d6bcfe0cdb47402df6530d4d7f279b546396db024799d105cbb89e75951ecf2b519b3b21d175)
(pk 9 33 0x184c6df57efd165f61328fa5b6ef366ee6a83e9345abe619f8153ee12ccdb4d28d3357e79d8aeb5fd3e8b672ff64461333356945d323aa9f44029d4b6a27be26998e57e9f6d8c74a0fb1bc4e19ec9bee8d9c5c79afedb56a6319e14e9bba7e9f3a8176fd7c3f05e95aa19e34460cbf5ddab6e1184d3e6fe611e55d5862345f07cdfcccc4626dfcdae54236f98d746fafd7f71c64756311d3c65d6aef8ddb72782ea6998c8acc3d53f8df709d576b59453d7eba9f6355f75adcce799d65f3851150a53bf85f2e8b93f28f09935e33ca4fce44213f54356fd5cefb51e33827998cbadfb6a9d5af1dd96174cf858d3e3f8a28e2e92618899dc5d5a87e0bd3db5355e72fffb27ed527826a7e8e1de8d6f29fb27a96e7cc8c3bba996649319e11be5f99c89b5dea35d2b7a2cbfd6a9f6cb2dfb3aa8d6e3fd1570ef420aeba6737ccc139f5fdb51e770b19c2c3d5665c0237c2617c0769c23b19f5e2bba89e708cb84cdf00a7d755f3a91aa62958d471e53d267236bad4fe5cf))
(pk 9 27 0x3b8cd5f7ae557eb971cdf26d768cc76ca3652dbc5d2135d1fc239508763854d34b79bfb43327831eb47ca6b91b535ea79ade9b6a998fc2fdd8dead5b54f5cae395bcfe368b666633ced6b8e792993cea2b7588472b9478af596ca6e887499a2dad09ba6a14d9e744a347d95256b543c32219fc2a6f96db0d4450ed5148a4dbecefb64df0ed1ec67c9b3c2cb360ad7cddccfa33e6de4fba89fdb816293e6351adecd6d8fe57c14f5b70cdbe0e545776877bfab87267d2afe79b34bfb7d1b0fdf2ca3febcb79af575115cc79e08d5cfe1f91ff21fc46f967b29933e9e139b63331be4efab97ca2b78fe31e7822aadaad6a3d955a9d463f9bb80ccf3e3e6ded7a8a3d776b4616356b8a4f1ef96e08abe88ba63149ddc08b65116f8369f1be1f55a3d6f655098b3631afb7c8a1637915d4a2627bf1954d1ebf8cb4aa2e15faffb4da9fb7dad26f6c7711bd4dae13323dd5f2a3d717)))
(br 177
(br 97
(br 101
(pk 9 26 0xa56a827b3a3c6fe591e0c1f35d1f6a175c999abeda66b5a8c0a9332dec3b47bcc79fc8670135b8802b32d637d752c5fd2a7f28675dc00ddd4bb5f23383cf7c4dc049b8323dec5749d80f71803ad297e49c57d9334f8d6e29a5c866bb6f410043bb9d2637dab9635a7db8c01d69d5042ee36e338cc9a6ebd53e637ca0b2dfcb58b593cd5daf939c5de98d533ca820237ede932d7469fe9057179315fe4a582358cadd0c65c2edf87e673603655f9be5ad8c86b7ebca54982b4b76fbc682b78300cbaae396ae34b7e2359725ac18ba17936e301dbc64b96fb88031e13e5016ee6e528d6f1ade5d37c1e13dce9f4d9fc1989b8361ea762e99711ac03bbdcb38fe5cabd3e826b7291e3f96b71155cafe32e5ca3c051b2fc6ea313df26647afebf0797fe30ff3e2e5d33357d7f6ea08dd4fa3f949cbfdc65cdbc6743246ec5d4dc331974318c5ca619dc8fcc7b578df3f838c7cd951ade3dc607e6030d26b6ecd6f5a36079aa6f8cd97fbafe4c37cc686993654fafdd6b585c7cd77af2f)
(br 104
(pk 5 14 0x1cb172a6c4f7ebf995b58e8423b8bdbe619fbb93fa8b8ba4171c8bf69964f)
(br 113
(pk 7 21 0x4d076dab1a4b4dc668d8663f91b1ff0c86cd27b7d04fd87736515647e2d6b75705e6c3bbf07f5af2e94bf2102efdd09dc2ed4a2b6713fb37b07e015ac42a11dd367b0ed7f9451176686eca7adf9c81e66f5191d30f637818bf9532af667766211ec1e53013b37ec477656b3e41a44f65c1fe0427cdc278ba6c27dbd1b31c079cae866bf2f)
(pk 9 35 0x1ebb67194dc4edc6ac8f37bd69083bbfa1a47479df8f6114cdbb35a279bbb35d21a5721ba36d93b8f6655ac89b57500f7bb70f60f13c10ef4a195d991a16183b35645728dadc74647559a0876968c7b1beded42c35db78bf1da97fb83adf269d46643279791b17db2bb31c46b78bb2dfb1c87e518e51b5bc835625e8e65d149aec4f2fe27afd6b91f90ccb5afb58ea9ed863d87c9bafc4ed36109947d5f2cc9651a8855ead900a4d9c63771cf6e9f2d7953df26dba5dc66c60613454ce0a0553456b59ba932cc969b5b80a0d0c79ad69f25ba6598151f03268df4313433bdd1174047b8fc07cd8f33ddf9989a79d7c9d04276180f2e8e59c0cc59b01e9b7b8f3bf01f3f4a15e48dc9989b99bf69f5f6268abfb8c43f3eeb74b3258cf4acaa0a4fa45fb7f343ced633415bdfc826adb9e674ac8beb7218e9d53ebf1d5ec7b2732c2faa0bae866bfb78eb4419e1c894bf24f5715c5bf6acb08dbe1d93df23baac429b3f848ae923ad413d97c78f309d77374178c2b5c4e77f700a4c739ad46bf761a944f5f80264422fcbdba63b2d3e1fe5))))
(br 113
(pk 8 25 0x4dc2e9f628d6e966b6c756b37d757e35b9e37c27cf4fcbc746b09b020bf0b74bfea80eac5d1e6e3b3b2a17eb58a6426f0dbc338ccdf4f8e8fe396d804dd5d10b0e887ed786e97b02c54152877bfca384020f1088c9fa9b2a8546bf6d9174c7508d69f2d8df079eab33c4cca3f33f5ea3a39b6628bb442eab50b659c75043f6bdc2cb7661b643f6b576a25fb6d9cac61b7ccabb70ae8be05a8c85c024f)
(br 123
(pk 8 28 0xea5e3193eedd6bf4f97679f3d46395bdfb6ca8b8e0b813bdee5d44d674451d9eaa18ebb62693d220ee9b7f32b6e6af4b343bdad7eae198a35a834fb646aab8bc460fa7d0572bb9e3bb32f0db27f104fec37501b184999ea666ae15a6d8762bc993ccedb6abd45f5dc4e673715e0a44561794c7fb9758ce7b89ec652ebc33390ef7f74a7db2cd4d5d18dafab05f1997a457efdb653735879cc65edb5fd3e5d71d458175b2e3c2f1e7cfcaa1)
(br 109
(pk 9 32 0x2db029303139ab96a33dc6360576065ecd043a50b86677655aa4ee918bad813bcef93ef138bdb2da815773398b7678f02f5513309e2248f480c1f5175a7fc22b314660fba6fe314d4f98adb0c41990f37ab6562caa9576b78bd81758360ed6825ac079e4feaa36df661ed914cf999e2e329b9876f0c97b027f0ff9aba268b3a31fc9682bfb355e0bd34c751a884fd53ced93a5ac0efc5fbbb6e1ea642fc26add8bd6f0c8cd7f6ad10fe1933b918f6c636295831cfdee91c094a33dfe0877bf07f27afce84f2dafedd9a00cb965cbedeecedb251cb3ee13ea89e4b998c8fe62cdcced37e90fe79a5963ea9f3175e70a8ed8675d6d8ad04dad16bf02513a13edd9a1dbfa6ba8b6930cc9f88d535c885b22324ebe10d14d1356633bdf0ee076b2bf9a179ef87ea25b11ba40a59ad77f17f0667a6ae456f30564bb5db8234d2d79512ee49e032bcc82fd55b9fcb7035befc2da68cafec0bf6b751b64773adf)
(pk 9 32 0x14225b19b50bbab5e5d13c170083309edf50b3802c3c3f06174cc8617358fe5dba4ea2756a43029ce5b2ed8e6e03f287f9f531ce25f14b90cf724f05eb546c6b6b59b87744f4d4fa846b6289cdf315d58c3b8d63b46a6488cf8bd9aee19df87dc9dee5ac6f9d4c50cc18ccfc91a16727eaf1d1fc5ddb31728bb8630d4a37d9f14a6055ac7f191d27ec6db10b5e770c36da69be05a85d7f19413ceba3f98b94cbb53a93eecbf2e54e3c2749aa5680adcdd4150a3d1a51b3ce0fcd4d8c01b924c5cea16999b1bad04dd8348755d060089efc7f2fc7fd78df5fdaf4335b94ca6f94c4f51afc2e8f00926bf79eb5006cecb9c4eea11fd951b6bca776039fcf02783492eb973b8ebb24c773dd7f0d367ad66f8fe834b2edab295a7be67ce30f55b52bd22e137d1ea3650eea32732bdf1467679ac5d0bba9c75ded8c926a36d4651e75629d0cd7f6d46b9f20df83cbc73ad65fd9f344fc611bee73a831fc0f668edd8d6ca0147a7d46bfc09af2eec9b2750fd42231c88586078bbd2e3b6d9ac0b1476de06b2f04e5e829abf8becb1cb8aee06da88542c604d235beef1beb9f18dab7c761fb6cc6c32f1fc42a147aaeedfb6cd1)))))
(br 186
(pk 8 25 0x43632fbd9b53a855652548bf6390e75e0ed2e1a6e35eed62c0a081e1711c5e393f84d631d8734625908729b48b3cc667134caffea2950c2fe3496314defc05f5e7f712cc3f4dd7f13c3a966befd46631ec8572e9add220c1fe141f9f0cf0a0f8feab3dc3bbb6c8150d7f09a868892d1e311911a852f4fa6e1fb284f3a1790934d9e17712cd0ab90953e935fc642a9b830ef4cc6db96e7bbf51843eadf)
(br 87
(pk 8 20 0x9ccd47637eb5a89347f0eebaa361dc93713cfb3295ad67b81f11efc32b9d7996fe1ffd69433031fc9b51c3258dcdb97f4b17fbf766df00a3f411fd263b0cc6b91bcfa59337c3b4dc96393dc1f33c7ca51763c3f62be4962f8f93b8be9a46ce40fcc9be4bb5866dc2ff581f42b3c0cfe26afefd87e6d63338ec5d7ed56052ff7e1d8e58d5dd46eb1fe094a661362a39570edea8f7cb5eb5ae5b4079e366639324d9c4d528cd075e3e8626afcb1339f)
(pk 9 27 0x330bf5d4a1c9fd56cf5fd6b13c027138ed3a13f4a7cc567e56046b99a441f713e454cb8153e67dfca6210572cd72799d8a3aa32633b5dd3371724993c13e6faf2ebd694c67b98e911f6039d6998dd268fb399b147f269ee6b939ef84a39d5c739d028a55c8dcc97249b7c3e4444e93f524dae5e19e22829731a0ccf03c0d8d0cd78da4f4db3e3e21e221b5d9e33c9a446f993cc7635c7f32ca57a44f71099dea79d889a2193d8d35e96dc332df5b57770cefc5dc27f16ba1b3d94e774c1d43a510e4d056e1db589c629b8f5d752b3d377158f5865cef484bebb1a9a673b6526cf5298c429bba61faddc4a51db5ac5560c03e97993749cf808b6e3db7c421507cc0bcc6fe561981a51e6a5826047665b113c3fbf4b17eae03edc7b912dff65d2ccbf8248cd85707c44fda44f65b9e6824b1c87c8dba6ec4a56b5bae3f7af95a6ba9aac37d620fba6c3d7d79fb52b8d103ec692c842eb2b8639650ddaf8f97e3f1ec2cec4f2e333ccfb07d3ebf296081f6f92cabca77175e51f0ff3c8dab2823b01e91f9a3))))))))
(br 108
(br 122
(br 158
(br 160
(pk 8 29 0x184a52f7ed4f1acb152ffb8e9307a96f97fe296945d29b44a73a6e1309ca493ffa6312d8ca86e6294374b366dbde01a586ee3985f7cffa5e21efd1c62e3e25ac407389d12d5622308ebd2956cb18b35f51c92e9bbd7ce3ec038c4c85e016c6940ca5ff193891cb640e2a8f807218c50244486313bd4a2358d218e8c75ec300e4dd5117aa324d21abc2315beb54b1122f71d26578c53f2042aca3a328f96c8601dbe33)
(br 172
(br 154
(pk 8 22 0x1869f8ce0c07d240afe0964ad30f8e0a88e0db54b39c6c68c89f88dd372e3ec07fdc060a7dd51bdf0144a45a99b4c938cf9956a6c40329126138e2be8c9865e53c257d29a312ce8378cefbaff4fd46c330d2d94bf9d6303ee7ece656c4a44692c74f7453c9a8b190bdcb972e269677f31c96465cb9785e153cf7e33c1f4aace1e069c6c6bef836910448d025660348d5af0fc5e9371ffb881be609c36ac6c521314926a79e11d171c4b0048c4897aa1760cc6e1e81d2f0d222c418e9664d5fcbc6e204ccfb4f39d370281e1f85cf771cf6c3bb32d4f7d71c0f12935f84ee2bf52cd29e74c5a2710dc968b1d296bc9fe197ba4bb61a7e3365dadd)
(pk 9 23 0x14992d261444ce7151658c7e864698a4f98ebb50ce5440e52b3f252b9871a5e3fe71d0c8326b55fe5f81b879dd028eb565f8e37f934c3a53ed1126916a85471a36c355b2cff07c41eea8fd6706eca3533855ab8d1840c0aefe918c63fa9bbe4740a07c74b102cf2ac63763a2f498c81db3bf39851b4d6ab29aa71faab52a9eff178770c3a9200ba84d9a7b514b27efd99d97c7053cb1b8045eecc3b7dd24bfd4f5cb84d3f38f44a7bdb36c75e339f46e5985462a2daf9118cf563976a869a4474925f97ff5c5fe6335694fd8d34b1d7281bf132033158453e96d475526512036308d9e2f7fa8b692c3fa5b1238ea66b54f75daac56127ff13d86bf2249194b45c7062efff1471ff63388285e9fe5354ea7413da0adb3326fb1d4beca6d9f897136589363bb32764e26b757e610927e4fe9e32774e6f91285e749f98ecb11d1fb7f))
(br 64
(pk 0 0 0x0)
(br 180
(pk 7 19 0xac199b9f2e69a3ec1b1cc1b7df4fc735fcfb0bbe47e0147eef4b18abaca537fb4726971d5e92f0c5d39bbf1a1ce2c1f9e527904c97b527e5ea30047eff08e9e19a349fa9be415a9b98b606ff2cc562f5af6d88c3eccdfc4329b38e71619ef630da234d6281eff7c87e471cc477f2ff5e8bcbfbd903f74324d33)
(br 200
(pk 5 15 0x3353b48b532fc8e5fe288d45f2e26d95856bef8ba3f08d8ca25b3a5599)
(br 166
(pk 5 14 0x195d37c9a064084f16a2face07df70e79fea8261b1344680e3af9)
(br 216
(pk 5 22 0x8671654bc8d63654adf2118144bfd0ded5339cefe5b1acbf994d74a2c9a45ea8db6bf)
(br 220
(pk 5 20 0x184d359c5e12bef87e77cdc0a31c596dfefacadb19cd636b26d530a3e312db7df2e91d)
(br 256
(pk 6 26 0xd9bfc63e27567602d729cefe1a6a2272fe25668d6159d18c3e6e8c8c6b607aee9b8c66fb28c9b358af9d51d1107d3f03d375ddad7143055e3e93dd8631)
(pk 9 25 0x355fe127b66bea8f7949e355dfc5e35ecdfba5daf45d0518d45622f4310c6131fec5e529b886116f8bfb3538d267313822fffd848bcf6a20cda1d9a9fdab25d3a848a7f425feef9d9aa22f1bbf983735811bf5cb88d188fcc936fa71afdcdd158769b98d0c3181b15de61898bd0c5d519f88777671bf117f83b3ef94678f8cead5262b65c0fadbe843d53a230e93f1d4e9794b34b637c67137cb68eb899740e5b6683337fccb29e74c2079b3138bc3f1a99c4877bc32ffe3a6103dcc65c670440f68bc9303cf7f925657efe4fa1d97526928bd1b489d46afb8dace0f0d4561d95ef6033a7f8a637d78fb91b1dfc3a0309b89eebbafdc461da6e868884a5b77b2be8140fe91f70374aadfebe70fd375dd863154777b54c82f03258c7fb2d98de234fd4efeef190062b1b99c1b4fd72ec6af42b59acb749be0323a7bef9273700b5e3fea21f8d7629a1beef66974540f1ad37618c4f71be2ee598dde1be9b766598a6e5db9b38e7165fce97f3204e4306dbcb33eec06467b8cbe8ebe7f609eff950fd94bd))))))))))
(br 166
(br 160
(pk 0 0 0x0)
(br 180
(pk 5 15 0x1b3a511fb2aba1b65ab24d0fc971bfbed16674c367dae5cacfc80dfb7f338f50ad5)
(br 169
(pk 5 11 0x2dbee7349a681aa3aee02bd49728c9c5a8d7ed5)
(br 218
(pk 5 20 0x1b8caac6a8dab257a6afd46fd88b4ddaf93ee21a4bd572e9f6dba6cd)
(br 192
(pk 8 20 0x168fb0371a94a5d0c7da3eab4fdb6c345bd6efb40e331d2516d17ed9efaa3bb0cba262a925f6ed2ff33dab4f19efbb41adf68b530f5763e736a3554d051a47af57dd05b7652469c70b6b5ce5d997c71f6579020fb5a5d088837fa79c72ed74bb6f95f86f6368a9965a139a3fcff4ba2e8b8e1f393f7b9136c3e99399b5bb17cb4a15b6e7a26da2cf23e7fe0cab5bb7d0b9e76b54f51bd8a7dfc108dcf2f)
(pk 8 32 0x28d7ea767b9cd3e7b618bbfb84ce73baab47df4b60d0be2db61344d73bd89a3e71ef683e0f76b6caf2d83e9365c64f9cf7179b5e700e7b71c2273368568f4b3298e77ed1f0fc1c11cc2ae387a08a2d252e8076db9ccddbfcc1bae71ec14912e2f09a8811079240c63a763efb4f6ff4fa1bc02ba44eeeb6a07022867b033d0be1f9b301cbf300e2fc58133dcd1ec34ca15a1e99779ee734f897738183fcd7fa4a26c59ed67f224ff7bf9113edaa0f7f417e3b66cf09009d5257f9494c3f39a364d11a9fff36b4297bdafee6d3e4f492911b8a7bd94c254fbf9898937b0d27f36fe1667bdfe3ed56d92f0a1b34f97e0aa07f9fa6d8f93e3d5594e9d8ee9f639c4c9f5b2cdb609e3e13c0f160dbf87ba3edb5596c1a93bfe68bf97abd51c8b66c4417c581b5407e990516bf42ba777))))))
(br 174
(br 159
(pk 6 19 0x1aec3f095961d97595249b69e7b1184dfb0accec61965a7c47f473cd0792b9f03f918c64ce0a3989)
(br 161
(pk 8 21 0x898502cb4989dc4e73dd7e730dab6c66d53c4ce2532f4d209d44d7dc1f16de71e77755f853696c4d277102a14c70567daf6365b8e445eefb89ac20956696269be1bec6cb7dd3e2f9d4e6f96771f3fb84e56242b413a04a5b6f89a64f7d518c34ff1385eff9f6d16afc2b5b498c607e7d3fc516c9aff2917857f4c9c41f0d1cc2b39cfacc4d02a09d4b33ee749f1d190786756942f1cd862c15cfc63739fe268b00ac66eba59e734b14dd44e16b684e942b0adec4b733a8be5e25a2c2e13f90f6c65224bf399d3d)
(pk 9 36 0x3ba796bd2d595d9d55f4fcc60b9952b3cc7659ec4629ae85f450c4b2d09a1f82c0b3d4378c1a41afed2be2418c5ea23a9a0b4362a4c1b1616c7c5d51119edb57ef97153c4c15974916798d46b2cf616afb54642431a957c2609859ed4577b50c5aa7b38178589daa3206cb293d80fa231898c7b50c5a0dc34255e5d8a60331ed3d816265d5120dda185e251f07cbf3980e33dcd5e9209c28a277ea7cb6068f20d368ea4c1a680cc7042da2268087b2b670d47bcf29430eb450a056bdc53e2630b3d0596670ea19ce24d78d4749718dec5a5d00e910ac3e27bf36819ed969109a885801e7e4fd35c71f813bda8799f9d2ec9226d6837170ea8d64af5970454fb3d7e32f0a5ff12f6f807965fbd93522a2bb41ff09ada06c6ab52b557efaa78b5c53e7d3aff42f78563a16ddf4c0b67e7a65c465d3c9cc2ef505e7bfedaef290bd0c1a17afc4803cbc2f8b53cf27a3521afdde7b47cb7f23ca89de5e7453962b52f13cd)))
(br 214
(pk 7 43 0xbcff8a0dc5a7181bc47029aae2934e30379d02b754d60bec2d99248b9f1117161206f9c112d84a1d827bb1a30d88357ee2f4dd4298c3f99778196621a5896ce42d180fa449f56d8434b25d8d319245ea0abe3a0d73037a6f9668ddfe15)
(br 78
(br 222
(pk 5 13 0x32bd6948b37d039fd5f0fe0fabe9a8566b6ca5bfa56d97522cd30aad00e08abd7aba61a49)
(pk 9 32 0xadb7c73d4e5cfec51dc57ce408192d0382228dbe71533efca9e3a657da53345a6fb147f519edfc3334dfe6905762e20892e8d12d029f9e94a10cdf8d237f2a7a6392c5f4fdfcd86b97238b111d11f520586b97fba4441fbfec66916d98228891bd72e7396d563ae24b55f3aa390223772e96db598570a1863cf6372edf0087f81d344b10caca532bf12e2c85aa05112c78e9f8226fa07d1c192184a052b366b970449681dd27bb35957ee20391121af7551c5e82211be94039664b4298772efdb8a7f5f18de46f5d15971a529678d62ee540eb975f388e6f989eca4e39ea34a52ffafd5eb8ef9778d6cd6daa3a8c9a572ef5297eea1421d2b6dc715afd2c0396608bf61f0b16512cc6051949a7d11437b7cf47f07c55a38aca94548e15d7c1eb7fee8071ce6facdf7ce398996141a5d3ec32d294df27baac25dee20635a6b357edb196962c2391bcb30cc2bd4117ec6e1772c5e71eefba867a3a25d34620f8aabe27d03c44b3e696d8df2387ffe637e7e37f47428072ed5a74a948155a0dafc4757cbadb40eff068c49af5e992407d962cb4a6e8510d950a6452f6a7be4532b2c7a53e3ca9ef965749d778963a2b11c2b11f2d287faf9d24090c971d3d5fc1))
(br 210
(pk 6 27 0x4585287c416a323b281ebb9ea08863fd11d3abf28fa4abf2699c08b5a362befa6e3fead288da94fe328b77afdd281c97b46eaf4812e8d6e3aad669be15)
(br 182
(br 106
(pk 5 12 0xf5d311e8c7f2483e7dc949a9f74c03b6c1f1fe3efda457bab97)
(br 58
(pk 7 25 0x129d634b69300a58df0d77b2a0c7c4b432febd096dfbe73efdcb8968fd281aca823a1bcfc9ff4c6fb1a7d93e23e112da15341ae9a4505df11288bc259ea553d46aac02937d4b10f8876fc1a8242e54fc6eda7b3d176cea501c1be1f7fb518dc9a82ab52c1a01ffb94bb61586e7f)
(br 22
(pk 7 20 0x3dd74a5a15f9d5f26b5ea50bca30e9e8a7957e12e296e990a1f17f9efa12ce1aa1a9a9e52fabf5142b8a8c25cce2e9ef0bc4da24b0331d1b09946874a33a955977ba6734124a37b46e0df6c1f7af67a367b249be01c31d69b1a473d9be4900ff9d227f077fdca537ebd)
(pk 9 30 0x863b068550ae992d46b7fb2b2a736d822be68d8f67f076a354f6db6a0ed84f2639df7d695a35d783b675644b33b6c94e26752c7dfb37c65c31fd448637d9d59fe657fb3410bdfe7dd26b38f4d98256d7c8b07876dafd82c3f10d4c6f9d53e7e5280e31a3be96cad7a89ea0886e6be6db37d245b09443063ed56237a8c3ec6b7dea9ba7c33b7cd607e0b5e32855fba5de135befce3ad7a3f9433b606f4c7f1eddc1f2cc4e15f14287f0d0ac4a929ee5b74cc6c9a8ca3644ea7e78b0bccbbd7e3be1e9d15a184735b6c11cfe59a17291f8267af8a221a4fead4f21755afc6a43be6db06b3d94267f7db86a78a358de471fc9ada92cfd1b1869aba71f565446d281795b8d7caf9d6585e3d13b3d48d7ec25b51f494ba6fa484717b6a2b0e686753710efc3bb40fc145a7c0b1de91f4ec9a149326e74e70edf94bc43d129f09e510c0070cadbe5d1d58afb4a4948a7d04e685a25b018f7bc8b30a157ec6bbcd652f4c26b7d9c07b69637))))
(pk 0 0 0x0))))))))
(br 117
(br 174
(br 145
(pk 8 23 0x86b5a4c598df436d1e4e96b5b47abc5799856793d8cd72736d1d6ccfb86f9355e1a5ae94029b5b583401419fbd8ccdadc8df78d6b8b2e6b25ac860d5be7bf64109ed670181f0d2dee49739ff8565ad34ba8f059f7415283788f66f8cd26dc6b91be1a498a9cd0e490548c6ff11d3d016413307ce6ce6fb8df871dc65b068e9ce796cf29047a23f3c5db505bfc66cae26a5c80657f8c7cdb42c15fe77c2efa02dbcea79785258763ddb87efd80a4619ee4541d82c3e15ed16d95a781ae69a05df82d20a560f9cf282306b78fdb)
(br 169
(pk 8 25 0x3718e74951f1ce7a7b6f8af4b8b4a2f546fb719e6b22bc79741e4cd9acb859b8d4f3ce079e5b503233fb9fdd97d68b7f4fb7e36794036fb8a3e01bf709d9e4921f9df3a816b6b3e83c16d5399d365c6615afdd6c6f8680a0d47bebbdc4e75f0ef831cea62c479be7b15986088e414d3cafd5f77adf34676a4bf6e96f28e37ecd45eb72c25cf4dd3ee5b32c1cef9aa860665052b8f2df12e0f1948c346f99897efd723d94e6ef35)
(br 187
(pk 8 33 0xcd8b1788d5aadecb0959e35136ecc2a784ea40ad771c7bd5559e82f3d930f6fc5dda6bafcf70597316fda9e47a922ffc3eea7348b335ce525e66a2c569047eda665fa3e6aa5d2938ca4344d668356cbf1eb555639d284dfe0d26a3e5b2b22f8906dc4d4589b6e2766a3e0d0fc46856d57ccbd75f92dc7bc66ffa2c8b2733b6b8e5d05535de5b5baaed608e7a5b046bda4d16ce135f9febf0696cf7231ee08f6671e998df6f635d71ef68676e08f2c4e175b8a62c93cf24a1dae1309d967b2485c154dff22cced75bb59046609abf26ff0a97b7c4d2db682cf75292c4715b556fb60df4b6dbefa71abe1594b5c16860588e14d582f6153fe9443159e896dbb70f7160b5b38e2db0df8b61a708f5b66610ccf9d2fbc2745f12ed16bfdb07)
(br 193
(pk 7 28 0x22c7b47b74d99484b6ecf25dfe3d92e522b7386ac5e33dc8b37d0d047bcae9a946bbd834f493150f49a150f72a9eaf83e4317a2c8b527bdc811a4cf78e5b4b0f4f6b72edac2bed6af96c5e13651af1388221fa4d1f19a2cb667069adb5b99160d1752ee25a5b8c17b415dcd9cf70ab550736c58af6c2700a4d9ea788c970cc34fb8bc86828392d4ad55acabb7ef)
(pk 9 29 0x6773f4cd1e8cdb50789ac257924d9b54565c94f32e2306a94973985ccc7bb5b6c2eccb82d9c7a7b85dcf345ac977fb9c588f00f8f5d3de68d5593be015882c2efab911a0ea7e5405b9c79dd5ffb56aab8674599a956b15d0d0710cf548670955edd944987d4d677382c129ea9e52096fcf716def94fd504b04cd331f426af896dd5dbe7f9bea541c968fa4a2fa44b68fb5a4d5c6ced76f52fd9c6fa19269a3387d04b320a5cb67dc5b49998e74115abe4d07d4a5bca39cca46431986bd8ea655d95987a0e11a1677cb68f49779cc33d5926257fb3b3eeb1269ccb619c794a09535fe7357c2e1d868ad7678cae3730f4cdf55f2de5135f7bc1fb90348382567335d90cf75aedc49d89be8396c1a1ed71bbd6faa4d33dc96d515bc7b7ae2ddce16dce3db7c1f5da4c4ddb5ac4767651362c577322c546b937e81ebb65ff1ced99ae4999ad657f8cb75f92eca963dc9a7be4ba2c1adb53d7256399786fab9269a337fa2ce6ca0d1a9e839c5bc6356d8cc4eb75f9e37bab987345f959cc1a330ba2c6f9ea9bf76d71)))))
(br 180
(br 134
(pk 9 28 0x8f6318d75963d134527be7a2697acb6aafce67fdde521c4a3dca4e314981efa6755f8d1e7dc43bf5fb84a1183412da6e0dd75b8a40e2c9ff78ff0601ff9eddeda8f5d019a86b5a9ee39fd4581ebb6b815aacbdb18d375b97823ca4dd07c6744333a2d6ebf03c5eff18934a6c463268140d85dae2d27a1f60a15413e61f306c78a7c606894a795aebe59e3062d2d51aa9e6703a349306911d738e0a9bb2c9a1f3b55e30aa8c5f0a290b81ed137d50976303f6d9526ca89a295a5aa5d0d11805527a8b0336cbf3e69345a8d94bc069393b354d552ff589aeb49f7015628fa68a5754649894db0290d9c4df557e5d654d78f88cc71e4de2c3d2e86d3b35d372cccf6e1699b9d3331a3d2cc8f2d6f7b53d5a84c752f27ea325c1e7fd647b44563b843b765fd1a52431df2f88d3971e11a3d24a79a85c230135d4f1d030ec7c93c728c14cdde3110dfee68757)
(br 166
(pk 5 14 0x499e4f3a4a5a574062e8547b8ed501db99dfe3d)
(br 176
(pk 4 6 0x6d90cb59fcb5b18e834d5f5)
(br 158
(pk 6 15 0x9febfd0e309cef8332dd4f427430297e61558bc3d0529ca389e9aa969a0281c58c607b4da3f9ac0284a7bde1e80c4e4d2585c7e5773)
(br 182
(pk 7 20 0x35b5c0c254798e1367a8d0cafa2fc6c31a9ef9f70341d470eaf5377107ce9957713a58f19d2bb3c3f02b692dfe35f79fe9f80f3a7a7d219c4ba8fa3d2dde21df8f4e2d72ecea3c6ab799e1c8d01e6d59ebf11cea2b7fe1a8cb68b3389db7d4bf10c7f5fb6bd5eddfb60d)
(pk 9 26 0xe2189dca61588f5de671341d87297fa2394439d42bfd56270335997890f62ef23015873b7e43ed97713bbc1d619893556818d61c35ed82b160ad89ccceba0f48c2b068f1fce68b1d26a4ad33a1874bb9fc1e9f64d0286b06b153ef687b621ac8de3abd8b6ef91f3f88f9f623781a2ce89f9ffe88746098d56f3c96d2612be815ae2db9d58f71e11a2ffc219389b8667e30e1b1d4ca0c7aff5f324a4d7e737d5a65635f290cae613a134eabd352c534875f7893f7b339c3cce8fed9ff1f0f72e1582b3f8a90fd4011350d2cca328fe464095abe1ffd46a59b885d3a2d22d246f8724ec1d3fd1a01ad3f9d72e08c5789c4dbaf4f6f5888d63e67175c50cbf23eac81a2d1e74ce436d97ce296468c6061a18d948cca75f43a7f7a90bb6218f7699ffb815a1994040f7fbbd16961a6cab6dcd2fe69f985f44d27589b446f47d7e11b947bdb17f94ac8f18a487f1a62bbeb3db40f29caae8ba034d0d11f3fb8986c6079b49c34c8e1d21a15662cc077e7c70ffea1f))))))
(br 186
(br 134
(pk 9 33 0x292b8714b18bc6a1c61ba3485fa18175cc73f1d479cb561db2a181e575f88d05ea63559f708a2973a2c2500a35ca74c681435c4f5461db7588c3f49fff91ece558f7349b98874c605716b9cc1f32cdde349b5534436a934196c4d01a9a9336b04b3055691a819056c5a4073a036719ec55604c346ecdc0e2c357b8c7fe268ea2ccfc4d531938a3b76a8bd2dc2875073412a09c4e8c3370343678d53b940696338c40c4f7e4fd0ecb5bd768d221ceedcb9ec7bad5254690bb2caefd9fe465215d86ecbb06097681db3b5db8c024fcbdd47baacc60d4de14228865f845cf18c143dbba51a2500b71b68ee8b8a6edc453fdcc77d06f6f2fca72c52bfb70ef8c409ecf385cc77a8c51a4a59c23cfca8e27b8861a9b86e4e297f83c5e8b01e689bc59d022b1c43939abbe7adf09ae63a5debf78c7d31decebf66a2c86b7db)
(br 94
(pk 9 29 0x6b8f62fdcee501c5a4cfe35bbc4e5f9e6a070aeaccd334feefff6d99a65617301bfece2694795fe6a7f87f731ef11df77a1504cecd335cdc50c088c43fa070ddc2cae67b318ec79b8d469c4f4e7f466ff90db667717df53e8e66b0f58d9af53381ed10adb866cc03814b6063a9ac3f9a89d46ef6d99f543a6cd9a2b617f9eeca931378bd488e34b4aadc322dc5111f67b96902c0e1d32e1accb7d8962039abfdc01f5c9fa4db59c9fa224e47dfa8c635fc29620151ae2bf668a80a3f89dc4d40d0eb0c6b76834b540f0947eeedeaa7b57fb99dae66c289cf43d1d189aa359fcf62b33a8d820ebc8114acf61d66c99b4d66d3dc0e1ee8efec8d88e8ce2133c8ea15af763cf1e86df05755c28f0943bb8cd5f183605a8d526a347b0096982ab219fc0adae22731a8c3d9adae12bc6a340a598fb2d27b98c6bfefadb42bbcce06af)
(pk 9 36 0xf50e8f415b6935f8251fc97bbbfdf556851381f9592ef52fc86db25cb7112d2f189d56fbb5de1d2930aac6b184ff9a37cfe4bb6de34dd95fb8b074044edb31033dc319322fd41abf77966850f845e19fd0a37036cd1be0ad7498ad7777d88293d6f8e81486ef67635b287f366850f8d98dc4bfaf5e20c60a48ab60893157d3f8c50a446fd1f77b6c1a3d8382f5163f8d6852cd7e668306b5c1f959060edf3dcfc410ff4c6f87f8b4dc0de32d9690eb18740cb647489ee37f8bbd3485b712d6e23a7e3efa9ec0e4657816a49d8d4ce196496d037ab475bbbe7b0ec9ffd3f96c2aa35fbbcbb0ec7549414fdfdd8defa15139e9869629219cbab20507b1d8453befee052b8affb022a91ee4a1ab3cf64904683d1665cce052b84dfdd9e07778649b8ad83b821f88fe5a4d8d428bc4f46df022bbd77fe0c41f0fc3fe358e8b4130e1403e53ff6c1b85d9fc8d1d1862ce326675f875b4967bd687e82df208fe92db7786f95db9ac1ac4d576113a3e855882afda8c3f435f8f6ce496dbfbbbc2d8fe7b99c8d45afc6b0fd46ef6d90cafb7418f0011addc1a051df4796f88558d5b9fdde675f80bb6daca4b1389a0cbfaa73)))
(br 210
(br 165
(pk 8 19 0xca13bba4b413d498cf6b08c3e41b90cd723db70186867de13f11beda3ddca3d37198fe1f3738d647db96bcd1be153d0046bcb160b80d1666166d035cadc251e92dc754cb6a8bc63b91bef63bfae7f32312f29730433358eb6e19c7d1b3a08f4d73309b9adf05857949f9ac8715fec4d15e596f1e4b2df549fadcdf0ba3d946b53c920d25bf67f21f6a0f61ca32fe2199aa82af72438d7b4b7cf13)
(br 171
(pk 8 28 0x389affe877b6f9eb6b719b5ff5912cbc7b0f80701f110fb4d61eea9ffd319c4b315d0f57b2bfb6b1b4df3d3312667373861406570d0f4ff7ba2c159be69263592c2ac68f02b0335eb56d4594b3dbe03ab0f57db542f7edadeaef4298d3706a3c1fb716b5d3a87e25ffbe8ac92314786e0d43bf388ed52f8166b9abf4f731add16936718836e20fb36e4dab5bc69317b2d16d5ca43c1)
(pk 9 32 0x16eb5835a7e576761520fc7330ced65b805b7bc335d26eb7e25acae15658c5c5bef50d68f8560c589c6fb6a0bbcf778daab58bd4f3d3c87f4dc4a39c7b9a1fcf525ba6578536e6619c982d1e0f52cfe1e8527a462a19ae87b04270ff696b1ef10ff0e00bd47cc03ba773160cb70f64fdd5c6b3343c58579ff542fcd17a0ac1366271044eaee27aa79e55612b085d6d5c8c5c62d0a5a5ea45ea9e59a2b410943f830ccbd3dc33839be14dbc989c3e2b802a425389e96bf1a0eab36b72bb0ed1eb58affe5caebf63dc392ca41b07dc5062d9d84b8bef22eac1a8d3bcd629daa7b38136e4cd1f163580f6bef87e8536c10d75645c1cb5b7ce3fe4b3fcacf21b37ff13d89dde0b6d19b54f4f7051b5332936bfdc5722b53c147a1a0cc9f82c2a333fb55b40f0ac57c39acce5ccdc3ff18b0954f06866ef5ca4cdf55a8d069ee7953c144eb637c677fb88ac2631028a4f62c0c6fd3c19b397a19ee3033b98b158c40d0ae9abc57d1a0ce2d4f2ea3d56f1a1524e2961eed03d36646172b8be7555dac54b599e1c1f17316b635a0b18873d1fc6b350f4d5e27b96d567b5ca9e35138cc1a05cad7)))
(br 204
(br 134
(pk 7 24 0x17e1298c2290d4f498146f9fb9bf1d4621b5ddf0f6b8cb67fc78f543b738e152da349ecb340e0d99da5695ef5188d31ea0954fbf011bf0a035bbd78814ba465b97c57ef22c2363db07c3d19dcdc7a62d2b733a687308f2cf4c2ab5fb8b84b6ef6d8bd460fe6816bf6a96cceab714594aee7b25c5eff18c1)
(br 158
(pk 9 26 0xdd75ab86b77f98e912361b80a8cefb2ab8d69e192765dd686b2532e9e01ba90b985b6929d4bb9786daffbb3843b1789d6f489cdfeca0dd5c7aa314952411a7a8115c6b77a89ab718f13d7cbafc0acd134ff86910f83b22cefeabd8f6a37b35ff8a38f7a56827459eadcbb1ebff55ae571bfda3946cb1ad567fdd96d6edf06eea21e52e96ef51ec59abb6096ff0fb31c4b484dae3596c06865bdfb7c2a914989c8bfa188f72806576f99774c6b5b8bcea7324aaf341fe38863d90cf19d8b2ef880c74d1c8d30dd5f4620571ce61138b2bfcf631408ce32c5c1dfe491d83b16cbd31cd16c677f97389fc73268ff9a0dc3bb72f8838fe334f5deff3edd325a8869b86c51c1e823c5f5de75e38c44d188f5cc1bad86fa1b384db7db354df1899c7be5cecc92cd1f3ab0f6fc53162bdd5268febf48b343e68fa56dcb88b1b83e34c39adc92bb2e9feca469be2ec0e171d95d22be6e38c572e3f0f5c4ab01185c454472dcfe774ab2777a8c09cf4ac9788801e2ef9ffd338ad97e8b55fabc618fc7e96e1f0f403a697595b64323)
(pk 7 20 0x6f9d5039eefa0150d7e0cf43fc1231883d668fe47c4c31b9176e353d76cce732bc1eadeed37e2b71ebbcf22f4ddae37003c56ebb8d6ef3a932d8d76f89efc43821f85fb7ceb28d6823177c589a5f00d044d3a3d42a1addcd8d2da15bebf24a46b8f0e2caf6b9b34896c6e274793767498be71730fd05d377c7cb72159cba2bdbd5)))
(br 192
(br 134
(pk 8 30 0x17e3ce87c7bf9fa8cba2bdecbf637fcd73deee4fce7de36e7e866dd5956811ce3cccdb0f9de624295c19aa852ba6e0f8add30377828db094cdb4620faac0c34d5522ac5193bc6f53315b982d8c02b9aad370307c2fef4d498bf1758d56fa0b74cb68f331883f1602c9a52e6ff30aacf749e681666df99a205d329338b7df06c1af518bfcf4098c73f432d83e8b47aee31821e307a0729f7e53d8c4fefcf4274b89a9a6ae0382559354f2bbfc6ad51705f165fd3caeab6b94a8c6e6bc798d85334997ed77fa149a1549815b657f7a1c477a8c41f8f8abe38f486a3b710f889a5d1d8f61e91dc49a051e7336b45efa1ec7cb60690c9f3c5bfc198f42e4e2f6b88e8b03bf1fcefcc43d102870a66ddc8b5f8cedcd545a6e633ddfebb9af7e3117b343edf)
(pk 9 24 0x7dea153d5be865bedb8e63031e8b7222f1c436fbd80cf7c4d7fa1e91c635d0dc61d501df82bf6decd621b99765ba345ba7ef634c5b8d79759b5835a6e06bf417adb8f7bce26adb869aa5fe8ebb21a072bc81709862b30e2ed6828f7f387354df1fcd5e7f33f9aeb54df15e7e0d1ea15ce5dc692dfd4f5913d6fcbf2de2c16efe38df8f7b695a74c86db17969558f99e46e2ddec0b8f9b36a9be1bc10a99df8cc43735dcb66aed8719df0cd2e398310f89ab6b0cce6d696d345ad7467de39d58dfb70cfe8df3d35466430b03e1a0452d633bf3caec01e206ddccb82f0ea4bf01dac5386ab1586b73a6e271054eaa1c265b7d8b33c8b1accc738722c876b10c6b050ccf4b6db2dfe8661aef07ed134cbb2ed6df712e84a3ab99fe6fdf8ff06436b49739ce6a44d2f9fe1383ef1cd1f9b9fe29b59acb5a2ddec337eacab0a4f456089b6e219beaf3f71e03c344d0f84127bf30eacdf5d8f4f75b81999ea408587381ebb6d73dbcd))
(pk 9 31 0xc336523db4e987a6edf09a8d0ce6579bb167b886826e98cb31a95fc4ca6249916df11c973dd94e63101c232b075c60b1a7b874adae057f92ecb7208e2c56ff619cf346d335ca4f6c21eac29b632c5c459ab971030d27ee2d71f63142b5473db5b0c2a321c596dc78e334cd04474283456d5ab356d66d9b4cc77bc11bd8cfd43550dbefeeab2049706c625b3dc56e2031362c47618c4ba46ef3995e21dad0af56dc1c0bbf2d606ab5f986662371d72cd6d837a6034b98b4d036ac56d55fdb84683aff7f722dce1af6ea91656d98d986819aa8b41ab116359b342934ae469abde4b504d0d222da2c26373d517563092d419270c839a2195eb1b16ef2daadfe21a5a8c59b6b389ab5c7aa1a22cd77ed95e6d04e223ed28e5a46acd21b29feaf55a0bd4cc6376b983357a236e7f)))))))
(br 112
(br 134
(br 98
(pk 5 15 0xa7b5d6f296b4cb85df74f2ff092c79e67bda4a09dfec1ab3c6e9adb)
(br 106
(pk 7 23 0x35dbb72defecf48923de36ed9964403a0ac534744de920e6904069a9ba15aa433c998da9a430d1878ccdac17d188ad160d7b0140d564d74dfe42d117ccc330d5fb54bf382f53992efeb71dd1e52d0c75c5decd3d)
(br 62
(pk 8 24 0x43458e8353f74c1b31ba49a2e935f7538c1b55a40eda08b62076d16bb92d4cc2f6d7ef827d759c9a3d1bea9aa19fdf7e755a0d95e3ae9a71a3f746c7dade22459cd05c538d6e3dd748adaa3a0386d867168112d755a56bef836cef62b515fa5f5b40f2fe09e4daba631ad2571cdb5794a4dc448bdc58362b678f8ce8f9edfb4106b54c42ec58b659a2cbaff0f205339f6359c56313efafcaf4e346d5688a3e316340f544d610ce66c619e2d0c67cd7125a0d889a659febf65745a7c8b7335a0a6619d166605617104bde199d27cae3a79e90f418e67d670d5b81a3dabbfd6c4d1a9ecce59948a6081b8b18c69677a2cc6861aa2f34039f7d1939974921f98d6fb77f)
(br 66
(pk 9 30 0x1160d0cf65dadbf97f156aa6e735dc6a4374afd04cc3522f3fbcbfa2c7b1b3bc0d630f80ce66f807488345618d973da0c583eff2defc6a436d5deae0f75bae2fca71f37cbf81b8e88b146b2eafd062d9a2dddebfa7c1f71c4f16d54166d8b8978418fdfd6ec71ed04334d1d1abfd4f7dd0dc3d63034077115ba658ae9d31619b985e1f4956e07dbff445b99c7b706b5c7333137fc6a0c77f4d065fe3fb67b138276ae17dfb6ade82353c8ca894affa7da794f3edae7d45a8d594f63bfc0a85333ea2c0dbe23807998bd1a45693bb97fc48b1e5ed0c2ba9e66b65bcf36e1edc7459171f032b80d8e3ec19fb4f7f8e3fd48815fe32dbae444f629a5d6ccc47bf8f651572de0df54f2effe31d0fa43324daabf65a2d3719fa17cf85f6f4946b0314f6834c7515ba5e4f7b501f4f0ccf66a65466dc2f0331df7525ff3fca7ae53eb20d6c66e3356a8cba4e723b66d97ef6ff1984a35b2cf2a7b1bd44cb98e5bcd67)
(pk 7 19 0x1b9e8877f0d62e5bcea7953c2e5b330cdecfdadf1b0cdcc19d895c967ec18e8861f4f9b59edc52332f18c17bf948bd45d2a62907a67fb5feb8ae9115dec5e1fb37bcda998fb5f9cd4f09d8c4f6ceb72db1bc1729459e71d6682e375bc27645eb596fe6d52c1f71cb0ba7929f6f670fd22173d8bf6c35cccf37f1d6dfd)))))
(br 166
(br 174
(br 98
(pk 6 18 0x1695d2e0d17cf201c7dafd8ca26a5233eb8cf0a6b8ad3f79e31d7a0ada65b8332ccecf827dd7b)
(br 62
(pk 7 21 0x7cef1b9d9dfb174e6793ec92f643513197d9ad2f0898dec70be44d6b0f0684bb3ed863a22f46c86cec112db3d227bf93bd06dc25c34b7f9ff3dfd7ed22cf178efb2e510898ecb568e0d21addb5485eb775055042cd6d8e0c06ca745d268bc92f91e9f3fe1ce8c89febed9526b78b3fd44e6e9a4c2a3dfd3fc0db41abafd8994f17bfc5a063a3d29cd)
(br 54
(pk 7 19 0x1ce8b53c6a44644913d428225f61ee687ddb9118399af967adcbceaca3a37545b4a56eca298392e1a5bb341839d9daecd2056e3d30f3dc5edd5996e6cce71e9746a9f924062663b5a913e4e74ff3408ad96e2b4d73a032d2274996d7e638bce71d24be8f46b0767c1)
(br 22
(pk 7 23 0x1d76a839ba49db8a7b47df1c7453942e27ea2175bf8f96cd38f4f678d5fe1eeb1bc2ecf26c88a66dc8934f27553dad0bbd8b79efc8639124c7b91e389f89c1657c80ce9040f34fe62e5e2d81fad9ef8e48edbe9c7134583de3c985c0f78f07f9be482e641df29f8ea4d9a2a0fcf6d753c77289d93f1d03ca42e7b53fee84682e7b2907c1bc75bb473fbe5a44e71b)
(br 14
(pk 7 25 0x3e4face06a781a1a5b78e632699d07171a90575fe2db69039f8e9070d38f16cf38ef97b05e639fbe46a3b94fa2f1f93f3d95a91ba393f1ee4c73907da79cf6d1f1bdfe68e5e71f293fcf0be9edd20ef911afee41edcc6fdad1d9e71decda7bca3a2763d98e4971cb33a99db76cf936cfc0d9a11bbec756e3568f1b7dd)
(pk 9 28 0x19657ad6be85c03a14b37f7268f76be59a38e468c6f237474348f7f2fee196d3ce437ce58432d8b59edc71cf456826079b047b9108dfba02b3f135bbebe464a4fb83df9172f1d0ebfb9fdf6924a42eff3daddf31626a4636db0687383135f2068b0a99af384c9741cf4fd975d32d87ed6a9ecb4885ca446ed27c8684d45cfc2e353ddf36e11a119336be51655868e74d6b54f1dca4135f2c172ef1c062b47d8bc5bcf0be44b74d3c60991acb7d6d9879f74594b5aa785dec0b837dd7f948bf34b73a08d48f1c0d561a06c989b95f26b5fdc3dff3a25724a9e067ce68fb3d6e8baf646adeacb3cceb727e0383b3c2ecb05fe86929f9924f749fe59b45423735fdcc6f4fed307ba2ea279f916f0792905698fce3c89967d87b4fd9df28b0a82b456e33e68f60d5fb342acb11a1fa44f43f701e6395938fb52347dbe5fdc33c1b73e73493411f82b2548b6c067f7135fb5dfef9749f22e9127f9a1ed16e87b943d2fe0abd06a4a5c518b3a3396e26fa71cf5161522f29167457cd07bf22e5e7f75bcf2d6a4a1549b2c468d426bdcfcca3f488f79a28c59d105ec7da45aecd53d256714c7be394a8b6acf4585df24ff34b71fa4a151ef291674bc4ecfeff77147))))))
(br 210
(pk 8 28 0x26add6e4d25c0a274351ae9a3efe648cfc51affb76e96626d7ada4f8a8367f35d2dcf4f7163a7c7bf2bdd538e1707c838dcea797f8d43f3d977d41baddbe4fcb72045ecf1abfcba9126886af32fd5ba1506ef1c6e113db38ba49336441bfc9efa42bd670560e3edf23f867156ff1c1b5b924931f8af7b478fe7c72bd227be9b971d20718462d745d910079306c0bb442b45e5797da4ebd8b48f4c7bbf166371ecf457fc8279a3cdba3c925f)
(br 62
(pk 7 19 0xa3476f66bac370f16dec83227ed2d5a568daa057d82aaf1023715f72e1022b9624574af9f9227b7ef69354fb5b85d7b53dfe2ee788faedf88baf64453f68dc3da7e2ccfe91b379d77a221a7d16db66e58c340dbb746795ca5fb3cbfcf6af8f)
(pk 9 25 0xf7f8ffcd7e57ae5c66a1bd95ea2e441729b7081e3bf9e1bfb917ea7aed8fb27e9fc58f50a9f39b9c2abdd38f866db9725a95e103b7f995e8af9fe68f7b48afb720fa93e913edbad2b51e15ef541c5e8f8b6ba082fbbe69b6ac6dcb33645f45fb666df8dc57116737795ece0d8b6f5b76e92292bdd0364c9a51135edc704586459919d692cc9271ce8feba0ceda46a7eda62d260659a0e4d5f8a9c7f91b42341f1c1b24c1046c5e519caf7c94b3d075f8d5f9c0cc64d418f1743bc738f1e1ffe46a4941d0ae9bd45dcfb41d1e2f67650ec119efc0dadcb32997d84dae8f22ce8bc6abf6d65c31b8af4ef45b3bfb81f1df9db48fb5b9161b20fc8cef62bc34435a4fcf698698cf7e5ba48d6e5c3f9e46121c9a157e8245b3882876e21a0ed00f8245c99b7f6dd22d241a3cadf6c26c5e516fe3afdfe79f9fe61f15e0dd3f6da223440bd822207f9811204b9757aee3d6ac1e907a2f556e1e329f06ba5ead5411f6151cee90c80e2c220f9f6901f4173bebd864fba223e46df977295bc6a9fb7da0ecd29b6938e08b47668ddfb1f67bda071e88f9d5ab3454da114956fdf6cf7ec7dff36719c7da0e83fdc9fdb8363adf))))
(br 174
(br 54
(pk 8 27 0x36ed4ddb25cc24ff4c5ac51b4569ae6369b315b986b8839abedb141b9a056ed8315c7b66de6befa15c77c8b58a4ba59f6fc33cf8fbb708f0445edadecd3090d1e83d22ba8c1c839d2937c7a1a90d9a168ec5bd4c4c2efaf909b224925b6ab71941f6cbc752948b88ee510c912fcf1b69715a88f41a1376c5690c4720ed1497c17ca657b88674758396f0ed116949785ff237df39e48c7b185f18e03dba78bd1a4dbf27ca986adb2b29e3dd771c26488d59ebf29974ea6fdbc2f1b)
(br 98
(pk 4 8 0x10db6823a2d39b5daa67)
(br 46
(pk 8 21 0x10710cf49f8b2f7132e8fafc433a2ba8b6afd8de8533e698e14cf596fd9e5fe265b7483410c9cbd8de857ed7e8d99acbbfc265b068301991169a13371c7c2d85ab88146706fa5b10cc80cd48383e65cf38b67c9f3a0d633e42f432898f6a0d0f44d0767b2d1f32efa5bf50c667190981ea2f215a31979adff668351645ff98c5f7c925071a96c0c1107cf1b3dcad948b07b35ec4d45815ba4f96e0ede0bd8d45fb24b2c1fb8c93e70ad3cef925df7d590fd9b23b64283e7150983e599aece0d347bf2375ea3e4fc0d5948a14ce17ed42617eb949e81de55fadc75f751b4b07691564a5c78d23181ff9073d960e97e68b721b3cbe0edf)
(pk 8 28 0x429b7220755e7e17e6ba5976f2df4698e48c94daeb4cd2d36f5c48ed8bcd4b7ed0d45ff4756db6b2ccb92b5b1a49c626a9e32dacd5fb55224f98edf6c7a095b168d23f14f3efee853dafa8cb535236de753c2b569bd45c6d4c67d80c7ffe3184dde37fea44efd76699a5e3b328bf3d072b26b2db4b33eeda96c1aef27182934b542b321c6755133818e645ed135ec65f21a67dd398ac0cdd25ce319d8c3dd71a2dfe1dba6735660e6d1fed85e633a6d9cefc9f93f633d138d5d4479cf36fe5ad6b84c7b174f2c7b4633a861db7149f74f76d5bb1bf6f34be4884dfb3cbeb54b60d6b594c608975de01c79652932e0d03178279a5d4d02b2f13ba5fb6584eceb959bd31d6dc61e839cd6fb60ab6c56caa3516c571ca56f12e4dad46912e44b7c942ffecd1f6907e9217fef1b))))
(pk 9 29 0x5885f5f8fe614456282e2011677306f621d9edc43f430ff1f24ba4dbca26c2852867c9fcf48e179d2c4072ded9ee8574d56bf41c9226fcb88ea08f91d87ee23a864106219eac4db0f877a52ce9656db477f342a3d3f00e0f91a12c7a3703e7ff512c8b6d97c474780707deb5e87f778f74b374c641a8399c4b77be5c4b34147d11588dd0a41064d7aba4038eabc03b148854b342ba57e3a9f9341f1e9629225e56d95ef58d84fc6e3db38fe5e0d1eb6b7cce12b1adf18a3e9b837ca9f1941cb30ce869636a59d0fe19672f0975c60c0d1d51e919d37bf38f4c9a0dce3373d1d2377a968962f2f871239ffbcda8bdb0ff0c8892d050a4d18ed685c2685068feaf44bf537db4f56f1bf1e1ffe42fc6c6fcfc1fc921f41778f5a569ad1d91a0dc5ece37c076dff710c6d958ea59be2f037abe48f07c8d00e184acc36f8ecdb9f83b0d588567fb7d5))))
(br 167
(br 123
(pk 9 28 0x52dcb557ee999e7ab7398feced8a0d1629adc14ff9115c730656cd22e7c05d7172ea0f007e407887cb0ed4c38c5f678dd00b5466a532f3d5df3b48b14ca51e99d162bf0e57b72ce32677ccbcd5b8bf45a4f3cf26603e66af6fb0ce579e5c73be665f3a516ead5356470c02dbbfc575ab8a8e1a3e08a01d62f918dd543ac5b63304553399aa33675fccfa379868ba533fb31c745a8d5343946abb6d6fca857c31997cd771d68d7069f750cecf6ff4c794a52c3bff280d8661ed7458158a30f6b5e1c6baff51a3a83d951f257d0b7054981b341ea9dc8ae36bf3399e713fe1b68a55d06d722b3389b6e5cea87fca80a7a6d77cc303749b62567ba8efb3d1e27615fd573fcff0501061338d88ef181815263f96fb6a2e9488031e74e19fe56da61bff2eb8a629ffb3c7fc6d5d162e5c6967d9bf22e5969117d5c38c46234cbb5a795bc877ca7e6bab9f2334fd008159e77f1bc19b5d5d9457e3b5e3da330ccb9eb733d5dae0cfefc866c377c02a330e3cbf6515b8bbc868f0281dfc336d1ebeb387f71ffc57b)
(br 113
(br 97
(pk 8 22 0x36bb4ad7bd44740e5788fd2dc83e47f8afc17d76fe05ccd7f6183e3f8af2c3a45ee754c72fe01af8ba2be58ba52990338feb5938ff2ab176fd9e5fb750cbfcd001b932efe7b065d4f8dadcb183e009fcd6ea89a3d6a99e1c712e91b54cf865ca7ccc1de7b7c41c4ed787e9fa5711e9cee909d0c01714f8f70cc30c938f4e66385d7f714fb18c77e5290d86bf8075c43d7cd7bfb7f28c5876a8beab2eab2f95fc0fe57eccac627dba66658cc1b34b4ca2e866038a73374a53acf02a7c33bf10e5652dcbe59e73f50b594757ee72e5eacb7f1bfc44d5b8feca86cd8b)
(pk 9 27 0x7f2be2d6ab8eef2db6ca643bbf96df637c7e5d11f118b5c76bc02ba2fabe77cf2334a118b4616f98edb45804bb956e11d5e08e5b9e3755e99ccca2ca2b0efb31be3195c646feb844e9a521f0c871a621b6e88a5b95fc8d730e5b5fa3486eab7665d6aa88bf620175f28c621afedbd71d91b14ff7f43316cd0a533ae6661809aa01513cbb36195ab2ccf3ccb0331aacb6bf5fc53336501efb6696802374ccbfedfc8b85dbf804a6cab0dd98f4af1d188feafbe433fa7d1d97f05ccdf4b4875c80475f2cf19d28d7a5ca03e4bc232c7cd8ad52d9e70cdf0fe6e9e5aeafaac08adf56b45af0f39ec553d7f95f4e633f1df235f86db779ba67318ec17b7174acb76bee57f0f82306bf15e1cf7cf2030103c3b31be6de37c9ad7bd4ae23857da866cb9e5343bd41f5bc87795fae9a3c2994f45353c33790bade5777c39d7ed696c2f977dadc8b6719d960e5fc4dca83a14da9fd5f37c7ab702d4af2b35cd76e8afe82ff1c0287f96699e00e55f88d43b559a19cfd6f2d066da9b5a7804a5631d2941fc35d4287f52a7ee231439685a7a16d7c00aeb8e3bf7f11d0e5b5fe508d25656b5aec3ecc4396abcf928ebfde17b))
(br 72
(pk 8 25 0x47867440a063a2952fae90a6e50dc34a29a27399cb95283666296bedcaf8a45c0f0138e87a3148063c054fedbbc67c317fb7749690efa53f91be44507013a29cfcf97d30f7da3d77749e4538702bbd463ac3ae7d0667f31edfd469bee1fa7d752373f14e2290eb1da9b60f24ec0b53ea911a587b347892ff0b9690e8f17d4a335f9499738f7777b6c04ca5287ae7d29b5e6fabed55cd1bd9f58ca36f)
(br 115
(br 169
(pk 6 17 0x661180a1f0dad003c3e4605797bfa96a847e1d7cc323193a5bebba1a5adae3357b312f592d33d9488e8c3a70d5e7e51a7ca7e9860a9117dde7dd4f3a81e329f25dad2daeefb112d)
(br 97
(pk 7 17 0x32a3c0f9fd729fa50ceaafca5673a5ce735b802df3a5fe445d57f7df561837fbc7caab37c8c0a00dddad08e3cbfc1d22c319fa5fb7fafccc01a31d5e307c2feab3b005340a7341c233f8cec8dd34a127601a541cdf028fe4d39f28eb6e37f0c06c38f43)
(pk 9 28 0x1fbfa6700ba43b6b5dea323ca375e65b96d8cc16c3e1a8d114fdfd5323dafa247b6adb51fc9e704786d546c53b977d6a2191f720f30c5a236d572a32e55df4665151bd47f3c714caf8f48dce19b557f5cbedb9aa230bae41bfcbc8aed6be8cd721d9e5de2bdb97ca2a32e55c5f0ecbb83e44330cdcb7d9e423c3094e723edc0261d6a08f29681bbdd446d5cf94f99ba45d44f21d88d0e377fd5f2ffb663781effe1fa748315ca632ecd9d8140d4f48a1d9c8d8f3f5be297fc2bd299756ac6f7f846db07fd3fc199c0b524a8a467e14f1be228a69fa8d17c0b51971c466f81e61da8bf3317dd29f95ed50ed5f2993f870cd9cb46d57e66a51e8c8c27f74a9ea3de16ba4568732edb3c856a6ca23c30aee1c37d29c786627e66a213b7a8a6cb8ad6e1c6fbacbfa31beb553c92b7a57fb6ac30323603ee5fedaa1d5cb9ef08cb5d419b8ffce8c36c8d531cf0eef0cffc5f36c1e613c9d546b911a880994df74b6c0aa3437b)))
(pk 8 30 0xcd72010ecfbfe7db7a1c25028198ce7668e8673349985b69f61a68b9d34aa79ccba77c0f74c7f169d206c31ff34338f31866742bfa33d19f6de66b9d5dc457a57e1e78a69f015f5626374ab8b43b0cf3d0eef519ce05ffde33990d7eb792e9f6b4ef98735c474f433e799a7d075bc86af8667f3087f064971db6a3739f7897f71c5a7aa515b357203c5cea030cff4cd4c7419b3abea571c0c754f7121b186351b8e78ff450e749ff864339db6cd319fe73985f271dd5f45a71d745dcd0bea53afdd4791661c303ea53a3f99833b9a3577b)))))
(br 172
(br 97
(br 113
(pk 9 26 0x588bebf650b9ea21eec0c566367d7c1de59f71e7d4cb3c5f651500ddf6517d4b51ca5d7a1b356b072fea02330c806b73377e38c6f54b064a56be58ac6657d8c1de79afab1d7ca1a7ee477d9ab5871b0cc6da8cc43d684ec33b70cfe4d457cc67342b88e9974fbbe35cfb3d9f7ca3366dfcb14f94bfce890e77d7f67bf9bb30e303f7a2b75c98edaba59c295dfd55fb8afeab74b3466b911b8e67518f8ca170ed867b1fd0eb59964edd99975fa88c4dd29aadc3d8d66adeb78b38ad625c196b03bf944cdbf6532fbecbbdc60a987961a40108f7f8500eed3e65f5435f6b760635873a7d46bddb2c13f63ca1dc91b45a097e971f74338dd8ce431aa0ac5aa25eefd4bbb923e624591635bf513a039f65cb20802675ff2d943bcf3f988fe591b0cf658e54107f51cb15ba9ffdd7266df0c68d81a5c7d96953d76c367b559407c4d5b10ad5dcd5010bef631529ea7f2d)
(pk 8 23 0xcdac7f0466fd5a940c04f77db58475f03c6fc7c1dea854a553b128c5ea5ca5fba4e757d9c913d9a8ce0139c5f7f8d5055f119d5aa9fa228fab0c3747ca6ca793ee1c67506cdf332fd9544eafaa35040ab5ba4e9aa03b5db800e5a50cf8e6ea443b7a8194afb92dfb17dc8538728e180c0a7434dc74dcf523410df051d4ad54142a88be6aabe644bca73150765dc3bdadcce25c7aed5be7dc4b99028eb594dd04e6d517cce1d84e738ef8ad2e13834132c046a9bd7c77f5a6afeee4157a875a5b9269be66863a89175016a8564b299bb6b2d776734147c740ae90772c8674ff92e9f5fb7c11ba8877794bb1bf04bc77ff65c9df2e5d594df33172a2662ffb7f))
(br 92
(br 123
(pk 8 36 0x6c343eb87627022bdd22ad438c7cc5e6375118a646869a6ec28e86932fff4cb83e6671609b4b268bb59ab3e29f130cf533bf1cefa936bf4843dd9bb629348869ad6c35292dc4927f1765e24a4d0efa3ad3b0b8055a81eda2727eefaff5cc794bf85eea9f6188d94923fb15f73cd77d628cd7e492373e8d20527e0f76653bca6563176ea77f0eac2fa1e9e43ae57f008190fe47521ec5ae9f2efa57e3775e47d62be62378daa964fd872248a7c97187f15fdfc47412ef29c4b18b3f87f3beef74d7c5dc5b88ad5f4fafdaee94888e82ce3a81afee7fcc34fc3323a33bd169ba7d4fcd)
(br 113
(pk 8 28 0x7d19ddad6bfb7dfcca7be96b4b57c8683afe01cacf779770e533e94c5c172194f843b166b937c6f25703ca69f778cc7cc7f5bd4f00871adc75c4c58b3845c17432ff3d9aef95f29e276bbbe1767847e1439aa5f2ed4dde0c7abedac5f3ed2a072ba14c6bf96b5332c381804ac6bfd53d9a32e2012187181afff25288e3a6fb880646bbd053eb7ac44f5f38f7e81daf2588d9a672d)
(br 133
(pk 5 15 0x5fa94cb5f258e8937fae8d2f971c8d119aab72fb3516e267)
(br 115
(pk 9 29 0x2e5bf7618faa65c4eb15ae946637f2a4fc8c77406cadc89dd2bf1fc5faf84b357cd195f74ab85cbdafa55f6777833e31993e25d18357c334685637d2e3394533fafddffe08d4347c7f00a9562535fcbbcae39df6b5180ccd0f11429dddddd46bd57eef7495d462352ad674e3ddafc9a237f8c46601445df72f51fd6b06cecdce1c6a2b733afe531d3ee0678debf0b82e86ca88d7fa8decd7f29b7c1e30d0cb9ca3f8cc17b5add7732d188c637a98469ad1a0d58e75df1e453af81eef0ec963bc18edc94b6b0f7651fdaa67439e5dd57cefbbcc9955c67b88c9c5fc8ccce38a543045268bd56ff1d65b95a6873c89d6bbb97253b7bdf8afcfcd5d4e3b2813bc696b2b0e3a5119847465c6dd4494a65733b2d5f9fba4fbbe446ff0b8d43a38c8775bb515b9fe2f4f92ccef55f8e96bcb6f870f1d962e9fa893f75071dd8363c91a237fadc73a999867de2d6ced5a32950eb4ce725a8d0ec4682228e81c877f86b4688a3a07bb3ffd)
(pk 7 24 0x67e521b8e3513f2fecdde2c4beafaec3b4fd9d46fe67fa99959eeacb3fc8c75d2c3668fe03338ca7e496594cea4ff0c6aa3b59fe5d9933c38b58fee3ed50e3e6a78e8d68875b5dbcbf88d4f30b2aafaf990d1a53f71cfce51bce6433c310f152621b2b7e53c7cf347f839f05fe4c51ce90e7f1aab95f05ca638c469f977d20bff866eaa23ffd)))))
(br 123
(pk 8 27 0x5d80dff16633be0519add7219bdc3309d0ead7e7fafed65f94d722ba1b140abbcf6d00d0dae079b34ddb4a601198fe05d54982ad59f0a296ea5af3cdd3eebb49b68a687d236c38bd3e6321c8ceb959a14c04b5ed5bc5e032eeff44dabf9999505a80edc9fcd3fb88786a2ce7fa9e0ed0ee4a2795bdaf3ada61199f1611d7d451a5d2bfadf46edc3d70e3629e7495ad3be05a87cc365ded4eab4cce0103c15d7d7f72a78bdfea26d631d54c9fcd876f8a23719977fcd0ecacda328cc6cab4cd743f9)
(br 115
(pk 8 23 0xa55fccc65762d0315bc67302abe196bd0fb4339f054df0d94a37cca4cfe3aabe910099df2bfa99b4dfe914d729612e00ae66e32f9df60513973e5c4b931bfb7281b0cb667fdc9d2df518ac96afd12fe58833ee07afccbb4ef97ffa1c6299bf267b80ca31c7f203672edd45dfa6880203da37efecad17a8df231336b2d76e1abc61b4d4460daac1bbec54dc0f1d4da9a6a30e078d5f22f78cf1ed54664f557d46a7ac415d2316a9752a1d96da82ba502abe64a6c3518bcb933005a5178cc97337f36922a62f3c81e75270c89cc2334d36dfe532d72bb7f77661bac57f48b8e659192d44662f4dd46df43)
(pk 9 29 0x5d22f0dcc267b58762ec64ad866774c3a8ce91d536891fbf01be4d56f558a606c3b61a37fea3cf26e2ffa11bbe62a7d5f3e6ff9453c9f1b33238d8d299ff4ed37204110321b2fc9994f67bf6ab298661143976ecc9661f911c7df90c8343ab8328794ca27730d9c5aad0e1d92d5f33a6866f97fa1ce7965f9adc82fe7cd5c921a677d5aa883134cd46a7afc0f5ce680a035faa3aee7dcbcc28b33b0d56afba54a5fd2c3b519f36f6794b8d7d3a97fca3f9694aac98c9b9e235bdaf1e78778cc2437a3e61b1df8cf2317c043b162435713f1cd53310c57bfa794ff918eac199e77d0ef91c6318df32cba233d9665dbfd23e4ce7c4b94f6113e52fcbf32f232d3dcc458df4371c18bea5652c4caacf27f1df6531a897edf078c629f7e6631bcfd0c6017d6fa7dd23bf6b3e4cd954cbbcd00ccc6f94f3d4f1bf862b3199f9576fad7917454a3f96ed)))))
(br 113
(br 177
(pk 9 23 0xf3f0aeddecd1776d8a9f99b04bb411305cac79c279407ed41d8b4ef808e15d5adaa2b15eb5495ad7d67a0e015dd105a32e3ad6023a3585a5653766bb32898719df2be189fddb2b3d7e2b6d44fcbb7639755afecf4143d15bdbe33a6e824d0284ef95d8ea1ba53e0ad3396b218aa51f0d6e4d5dafe823a21dcb7c41cf6bf018d830e3b38e809ec7b26995fdd99865cb3d1016dc5fb3ea89bd31fccc5fc027b76615a275f8cdbecb8b94ba0afd46904c8ac26b7fd42f92c1f57d6f43876bfeaa228e7d983f3a35e2874675bafee99cc1b153e3ff110d7f7ae69440d6f12ec3010cd97056fcbfe69aa8f93867a3ea26dc944ac67a1afe0b5eba6a8ba65809996801c5caa2974108cadaaf5438d6e92590d72b727ce81bbf00456bf6733ed671ede00e510fe4cf652d0cc7f74ad63581fca62f8cc37dc5765c6783946d14f81e5d2a9)
(pk 7 19 0x54860dd333d6402c343ba667cb42a6e3fa09fd6f97594ba1b8944d6219fbc38508797ad0fecb87fda8df00ebee9412378d67beb59d30c0686977626edf4139876ee3e3c9975d20e837e19fd4b46392ccb804e794589965f9082efa9e9b81e3bf730e63a349ecba0ff3ccbc33150e3aace52dcb5f34a5cbe45a57bd594df33))
(br 101
(pk 8 29 0xfe39c0fffc7f0b9d75226e9ab2633c1ccc920382af8ba4f89d2866c324db893de19df832bb9409a195e0d78d7dd55a0895eb71fed65ba48b53e96522bc97f26a85cae3107d1eca32034957c966329414fdc8b7b157d72824b52fa839f54fe35ebc18754467fe2f6098661341654fa6b8aad045d3056db907b5b545a63bf8199c37273b5e9a52f62d028c4ca65864b49a0e04ccc64976b7157dd3416af4c59ccdf)
(br 115
(pk 7 23 0x7f06170b8c8fbb3f60f0cb8383a7dfe05c7ea23eedfe917ab7c65a1f4be8a54321e141f48803623afaa36fb5917f6fc7cbf8eb5e8d92555dc94c6adabf69143e5006fc31ded22f51d29dac7fdc80fbb43beb5a5347dfb4f8ec5c973fb019b9b50ed72fabf1d2f35e5bddd1837146b2c0d0dbe53653a887fb32eff0c8ecdd1f5f8d70c8f0bbea3ef55bba48fa533)
(pk 9 32 0x21c4310db7070ed7aca9f47cf724dfc5a2fee771c4611b0d9535f9d26e74695fa22ac472ebfa7d74d1d861b28df941c234fe4928df5330ce9702bbd26497aa3c7507118cf116318c66a35957f7db581f218eb155f65318d62d414b0cd6b47cb59581f4ba53e8fe0161a950eb5d59c71d8a6da822078d657976f52be555f55be46229e50be1c9283726341765f69a0d26078d36aae40f9f333258715fffc1dacb149354674a134cc4657438576b3743dd36e54a8f71ca8c77e2ecae87248ad5f9fad6bf81496a547a194a332b9ff86657c619dfcc6daccad8afc4f965fe0857fff918a9b99fd0ce7c134181e05337a8c5aaafa9546ef0cfe4564b41e92dd7fcd14a61ad46edb90c7cc2ee5c99d522822beaa1c5f633376073fdaa751712d962f6be08eb5e27df910eae5dae8f9871a8d1ad3ea2e261e9b85c020cd4ffdf63cfe354feb598a66bf85d46f94fe513297b8b)))))))))
(br 174
(br 90
(br 117
(br 154
(pk 8 28 0x1c4bb0e5eb596b46f3cb64b0f98f452f76d5b4afca43868f2da7482924789efd2517ecef629a79c47507e9eaa39740f258e814af7580749ba65b24e3e1ee78fe67a3a9a61e6dd52d625f1446fc9fdb951c3a5eb3ca596090e27029ee03cf2f0f4967baa38072e8bd59872ef63f0af23e7f95a59ec08db8bd74d04f317bb31f99f4e678387a38ebfcb8f17eb8ca291f90dfde0ed1cf3069f4f40f14a0f5aa3c66bdb382360eba6fbfd87cca54f1709c2e2f3f76f478dc3a27bf20eb859ae498dc79ae8f65eafc0385ea5934fd8a8f383a361f)
(br 145
(pk 8 24 0xc903ce70284cf20fb3cd538b3f243bb41f39baf281f9a95e5d1ddec8383e3d1a858863b1eb782ac941cba3d09a2c74bd6e07dee036d1d3dcb34456e7983e2cd6cbd00e08e9e657f54252db8adc4b73bf0afe283a440f0bafccae60f9660b45adc34931f715b689a5e731ee5458e61a3bade523a26bac871e39c15b305e16ce1e8612ae0d47292bf290574058885f253476716c361c4d1789af6d51aaf3dafd97d8ee0b33a1c1f5bd72b7db65c95b4d29445c778ce71dc0f4385bcaf336b98b674ffcf03e930d459267a1edf84adc6b733fd3259e491dc1f8f274ac371356922e9d5a85c158fc8c4d92a4406133c85f685ddb2d95e9317b0e17a4c7748975f4f77b3e9ed9d6f6b)
(br 136
(pk 7 26 0x38b6b46a292301edba6b738ef61d53bfc229c70d0ebcc0f0ef11fa4a67019e9e400cbef6790b6497995b6234947ae267298714b2adc2aa7cf29cf607afc770acead886a7ef01b9417aeb787ad777a2ccee20fadfe81d158fd2c5ea2201d593cdd9a456f1e9250e0fe9c492f07ea77b21c9b1ff097e796d89d26fffa1efeeb9c3250bd9d6f6b)
(pk 9 22 0x4d2182c06a45e8f136d63df547bfd1879342b942301197118bdad57df4f7dc56b03dab7e668688b51aca0d57a4d7999c0ada0ba5fb45bd742c8fcf53d774e23c174eca7409d27e34d77837ac5d1773d241b6b336d2c1a9e7dda3aca2ce9c9af34fd1f058fc1f8140f6dfec8fa6c5a5cf73096df4eaad2625dfbfc2577b24ce06058201978e89bb48df7b850dcc9f8fda0f59e6b5b99aa0f5399db687d700d3f152c41f9ee7f940f018669cf32a2cd9ba6933de48e7d645b39ee70fbf19f93ae11894b582b1f3a47ce1f9e1a1d651ff969cb9cf7504e71cbc3f713dc6a16e15fb250e71f6aa34a4184a791a9165645d7cd993481e3bbc7fe059d02c96078ee6749596915caedd73452013dd054f1cd367452cea76178ef1c2f19cf2169b2d20a1e41622766250bf5c08b9e6d1343076d62f49a089c2533bfca41a73fd3d3556bb7))))
(br 122
(br 113
(pk 9 30 0x1685f8a63bf6a7711910ce819058a790999e0ce6c64d3354acbb1b0267dd1fca9a62709f15ea08bf615888194317c1bf0a58d6994c976a89daed917b3bbca71fb4b31caf0fc5eb18f3ef1917dac1ff485f2be3fcd32868fa96258fb17a897a8d99707f596c98ed712ff7b65adb63217d9d9a0de9863cadb07c0f9d31dea067374bbdfb9f07e65d2ccb1f57c460fe36177d3c89626c6275107e4b2f35cb623b972887e0c3a92b690883f25d0ebb30902a2af5ae7303c4e8625c53598eba6825b03eb1fb4b89d9c75abccf1657d16fa0888ceb43320fdd7ea10d750efaa21a5afbc3a06010ab29aa0b65a7e902a3fcd18a632de574cc2f533ba5df3e9a035cb846ec98e8d846aedb27903c261731d56b5c6ad695e9f9f886b5b2e00a911847fb3288dcf01f446bddb8ed6fd2ebd8276e8c66e82b9b67830be089a6ad16a21785938cc8e776864fea3b891663445ad374976b0993ffa031382c6597a4008dd1fb3c0f6baed0d4f3db6a6aec8bd45560b16befa8c66e8ad95d30d02c525fcd3d)
(br 115
(pk 7 26 0x4bca2f517d3dce7617ab3d3e272d8c9f72ec1ba6670c8f63aeaca5da0d1289a99ea477daa5e039b04c2d0c2b0f496971d3be6385f26ab4d96cfb99d040dba030f4befc3d2bff7f60aa0f7bfc11b4b1d3d178969a5369f835fb80774cce79b5a65839d3de1974b6e80ffc73fd89f958cbf7f4067363dac1e83650d0f37bdb)
(pk 9 30 0x1fd1c38c38e4f89693cd163ee758c932f0be891f08d8ca7fc7b2716ccb34251ef13aa2cf766a7ce75146dd6c502898f6b5dfa841abc42bb5bac469a3895c1cff3d398158c1e85b6927ef6492f07aeb47c1f1594c0f179f72cc9bf4ea841ea496e511f536699a263a0f9d4a76a1ecbc171fb2cead7d387cc0fd0ec76bcf1ece67d3ac53cc0a9f75a457ea7ef1a39ecbc3f65fa85e0c3aa709b3d9ab5f4996d794b3c7a83b6aa709ba6677a81b3434fa7d1769d5e98e8d9a87efd9b51d69e0e1597abb50ed82078e59ed768711984a6128ea84935217df8142f2d0be9db567a89baef3381bd609c700fe3b02a2a6caa11ed49c78690bcbefd8a5b5910450bfbcf2db659d50c0204c73b5fd0581e755f9e45b3a0d2191bcd10cca00e58ac1a2d33a84a143637ed04e2169fa7c67ff007354ccb3516b29b181efd8be82a34460dcf02d49f7d5d2db519b)))
(br 112
(br 145
(pk 8 23 0x22c79e0a4c552c3fca2e1b8370f9ee208ad381f3df54130fde6284ad6c4d2050607c8674d52d10761fc405f512c1f095af0fdd6e24303bf07e7bb681e91565aa02c5a9d7fb63dd0486b31060f6e268f434dbde6d1ddb6ff6bd6f5fbe948567a4986936134cd248ed934afc3e2d67171ebac11292e8be913d88d0950de40a699879660f8eb8add1f20934be92c0a5b3dd1f6704ce2977edf)
(br 159
(pk 8 25 0x33456f15ab2a7fd8cea7e113e9bf2134c84492ff7dd1794465b9c5b2b85222b5d1fbc0a2df261e6bf0f973f67994fcba2c4e056cb6822cea77ca9e0661e490bbd866c4353bc5987ce781565ee0735d9f4785dfb74a9ecea7709879c3b4f6409d2f7cd1e673bf09606e6f55f8fc2b0fc1f7a99c0a605e6b127e2ca77335c341ad3ade0c5899caf74cf34583f3efbb5e8ef9eccab231bf5d4e7db106ff273068187e8b7dd6ca6d6f7f8c0ebed7860e259348fefb7)
(pk 8 32 0x4447f94cb049a32061bbd4d92929b28d5ad7d1eef2d787e3dd69335be15be59b7e5bc1e6d17335942e4b1ee94deaf66516ac75c643ce614455fb5f9acafa531b9e84dcad78153e61e153eed51af73799954ef76681e5a40c65eabab706cf34f4f6da3532ed6be8c83e2d02b3bbcbc6680c5ca49fe29785e17bf07bb3227507a0db5604a54c2f353bd3f0bd135eef134d8133d0bb158165b85fb01b9eb9ea656e866687e9f29b5e7947b88c9e6e6bf6536bad10df710f548b613340f71479f7196aafc543d6f886cbf22fcd5ec3dd7209ccca7bf5de5e4fdad6bd397ed70653b1cb6740ac86b14b11fc58b3156977979163f35c56537e21834d82753a70a797e8cb85fb31c2e5b7a8ec1dd266b85075fb5df4b6430d)))
(br 105
(pk 6 15 0x184cb360bafdc21d30b2eb86a2d932936f1369382f367a1ef4b6c63130fd8d7e7b1e8e8b5c44ee909b85ae521aef)
(br 127
(pk 8 27 0x448df08e13e4cedade70dadfb29678b31fa69ee24a96e99e65d195bc744da307107136eddfc25d2917bd8874dd5b5b3d51d5f39a3e6e984a5f263a226317b54f44d1eb3f5e518220b5fb5ff9aab0eb35be6db85070d0b34387ea378799f83f1c67bb52531754734975e6d3c8b90ea4f6c0a4dfe839ef956e18e6dca2a7b55974ea6faed9ab76d834d7be4ea798bdcc4c271938434df2921f34cd2f385ed9e82ce604d5bb0f4f335fb794dbf5044db2307b760eeb4dea9a92a2201cf374fe4c9abde11ff9d2ef976ea0c83779855f338373c3d1d03d0e0d51ae9a2678f601ddf4ebdbe0323776a4a3075c36d94653a5b61bb37cce9f0699777bff5db2cf5bb34c62f0fdaf8f)
(br 77
(pk 5 19 0x2d6027bcf39d723551e14f8e9be36419ef5e45f7b359473db0f58c17b788fd71329)
(br 159
(pk 5 14 0x676d3d9ffc2c09ce41f5d5e84a5d25a7c645e13)
(br 173
(pk 3 4 0x62b698d3e13)
(br 167
(pk 7 18 0x136c5cac6cd23643a93996f5c27bf18c9ac26bb5e1fc1cba07e223a4059fc25fdb802bf26dcc01cd35e0e21ea96cbbeae99fb2970b39ea74833bed93df3cadea2e3811e68dafc4c1dd1e236075d9a8b18c7e0087ed7adea307297b)
(pk 9 31 0x31cb43f065303cee86ec585a9b30e33dc657ecf62ade936333a7dfecae1edaa7e6fa3609cf5d6e94f87fb4199e65b1bac6afee02ff499b5779a20c3b7cc5ca10d3e353d41357e44e9315b2b35d3bf5b807b1c1c31d8dee5fb15d26fb359c6391520277f20d760363611241766c391b4b5b90f05425faead60b88d8bad70e0c71d2553fdcaf22d9c3f2f0a4811fbd456bb1dcba9f85decb638a916e0421b6b152673badc40f195f9e82ec5536a762ef186e79a367bf2871a8dc6e9cf3d8b4c76c8ac6acd6d1fb2b029f1de14782e21c07be504df9b1aa4cbac62d41d3eff25dd2cd489ed49ee8f17aedc3447b46c86da8eea17c976e631e533cbc9b87369eefcf741c74bbaf0630554ccfcad78d417bf74a7fe59a9fa8bfc2f6fb027a8f5d898dc643dd92c7b77dea04d0fe5367c91bfc92a905dcc23bf1be746f9265ee979758afc64a44f946547d23f2a23a6fb3cce5304b93dbe413535103c6b8135eeb6d25a5d8b57eda3557d51c759ecbc27a8fd7))))))))))
(br 72
(br 117
(pk 9 28 0x4d03499071cd340a9ba5f52bac2b632f18e146302e518fe8af669d2964cfb770e3f68752fd24ae4a4e67d3bae657d7fa5b2c15f87657571cbc46fdb5cb64b350bd776f1b45cf381e9f9edfefa2edbd0afba179ecb6771d5db2afd88f845b677d6d90b62088a7334d78daa2b0669a0ccbca4b10ffb7321dbe49d72eb642ed3a157e65c92d7219ecdf39cbcffac87b2f21818d4f7630bc92233db88f60a3a17dfa8d55837863c2f14efae67ba4d76fdc38cc1a52d5649be4b21d9cc6d7e9865bf7f85eea7b66aed6f6ba4e1d964b3d21c6b9e81b8bbc74c6b79482296ded46b2d7223910f39075bf8e078ee19a5fb66a03599c22e5bf2d7471d9e3ccd19c2b5c526dc7ba7fb36917a2d967a5bd722f8c722ff32efa319667db5c933f0f4fa9b1b0b0078581446e206bb3dbfe3c36fbe3d567957ca496d5429bfae05dbc2e2f6d5ad3f46d07b7)
(br 122
(br 136
(pk 8 31 0x17875dedbfa1d03b58ccfbbce9351179f6d66fbfdb5009d57e436d835b481c39de3525ec8fa3a51da8737c66f6cad6d2a506c44a34e6de387465da7f9976b6e36e39e5b4d2ad67d7b5399dc58342f430321c5d47e436d290dc71181fc8dfa277d4e23a22acb1c51faa719b8efee1b8be06ed6c9cd9c6dd2be98cea797f9f2db71cf27500bd40db2d78dcd8f26b78e8d9adda889b357dde1737cf677ceb423e75e44532360126c3ae84d219bebf7f34fdb667355128ae8cdfddc77f859f5ae23aecbb9518cf7fb)
(br 180
(pk 8 27 0x46016a59bfdab0f1b77aefe9b6886bb54fc5ee39afdffcb1b77afdc42beb1dde90aebd53994e90e630d36ab5d11f7eeed9b60ca2862cde403f25d80df932ed69f75e5dad7448625a9f6f47d90d51b3314db5f45c3ce06ebfd3e9f362a9e013ee8b9f75a26ec846ebc96269d21e9cd7fe63e4d4cc49aefed121d4769ae4d237b1ec17d7a2282ff2047a3a9df29ad5445a2d9a769087f2356cd2d7b1c2dd16dbfcf60d769ed36a7ca5133347fee76646cbe5e753be6df7d089a6ded5d11f35c9bf729d686d503069f56d6b19b6d4e07a84bb95)
(pk 9 32 0x1d4665d5adaf7ba21517d5965b645a0be2ba216fd885333998d4f16b5eb59b70e0dfa6bc88df3a8e7fa5e75b68befbaf548805466c36d115a15b66337d4eb5bfd36d759a4da3d086381c667936a35cef89d948d9fbfcd7f931a7c79d76d69a8c6461af77f4a629eb50ea7e5bd90e5f0d7fb9ae370df29ec7f4fa5a0d6d4fbfe6bd16d206f96690c5faf35c177b51011ecbb871e75e2766a88158ada8040c5a156d27517ec86b424fdf3227d6585dd2d7e59e75addeda4ee8d6edea435646606cd067f3b45e17ed4fb3f05f646b50eef2053ffab5b6be5ec170106bf246911adf9a18d85081e6afbb348667068ad16756bc0db48bdb24691748a88584475e93faf500e23b640d9a433e978356b19a454201ca8465b2992d5f15a1d767537daf3ff34ceb5804cba2c2e6be502cbc1b4e6bc017f9d486da4e717dc5b58d1147522d1d9550a8874d66c0cc2c0f469fa65d137d4eff00a85769faf9866f67d875d4d35d36dafac7)))
(br 112
(br 98
(pk 5 16 0x33b669df2cb24ae45dfb3cbfd6f5b89a2f7ee885ff74a53691)
(br 172
(pk 8 35 0x468b9173bc8a9dfdc5f7f34db6b2c71cbc6acb5cb5cf739afdfe83a9e4b3ce07a44bc4685e6bf20b96867ea9b6d3a8eeb7f09f2c74690b42d1af0a6d6f1b891da46fd15bceac663798dc5f754e59b69d4a214c8fcade8d26fa6ceafbadab2f690de2285e10cbd7252cb31c37f90ccb5c3c7722e9d36da6f9d7473e4f92f8d84e0574b88e8d546b2db55bde3469095a08ab9172d7330dd115a3a0e7b8357e4b1d15a97a6d0fe4c71bec68d8305e09dd22f451151b3c77eeb33657141ce63ada635bfe82e7f8d68cfc1753a6cf77d29b5ce7fb0142f8d81b8ba41a3acd5bc93657b99c8db2b988d8b9a80d9ae37e3bbeebc356bddf)
(br 196
(pk 8 26 0x632df077099b1b65bfd44732d10aeb737ffecfa2e0ef434e31a0f3601e5f6d512f1e72a19b28ac0cf2176d2b74696da36ff65a9f5c7f86b44bcb6a35b4b9a5a394b2a1746c3bc1c732d0bfaeb7b2e4483d3c67ade13535ffcc66d2f20fb28d22358a2b5d7a21aff31071b8b8eeda46b9aab5fd91b6d0794866cb0ee2a236de11ad6a0e17792de3ee28d446ade07c39505e6c23647e4d7d782f8ee912da0e13b5b91b766157ec8d50bfb8e5f6932eff2dee5dae39addafaf2dfe97cfc33f)
(pk 8 31 0x444718befd88d41d4eb799b34659c7e1335987ceaf5fe43067c3166f94b3bee8cfb519ca12e78e0d028e8b47703ca6b7949d46a7957aa7336cbd523ad07d85f221f3822eb7d749be0d29677f37a81b69656a349727765170246885f85b5f67d1156f11aff03d4e83b470459f6c6fb18a3c77c8eec5653c9073544568ea76d1698b9a03eb5bca5f474df31a593e8397e01b7e0ee9ba41ac1f6d723b93ead5d2eb1bf9ac516bce02b187729ca5398c3b978b8ea589f77aad1d5cbad2dd3af4bf068ea9d6f0311ce64965c617333ace1ef506bac86e66377acc520f03dd33748b47d8357e4332e388bbc3e77f98d5ea0e13b7c0a9c6cf3f5d0637aecfd9c5d71d8abf6d8e8b53663b78bdfdc03a451a4599dca72a11a39fc8eea12ccc6528d2c71b4cff5e7792c66e2bf41edd1b))))
(br 119
(pk 8 25 0x62be835ad2dd285279d8a2ec66296d9a9a7900f87a214ebf6a0105ffd6f2582e7746341d4402860bf4b3443ca65fa62c6d6e0ba8bdc0166b2df96fe4bf01b474fc77d7ba8a4df1d06abe5b53cf2d6a360791bda233abebf7ae297d6b5ae3b9afdaa7e5b5bd44464b7ecd42bdb28b6f849fb856f46df4f905a9276015b9d68451f94fc0f3a804530e6fb68add2cd1d05c35425afeb6dc2cb160082e7b226518d49d522cb0092dc2ba00595178f)
(br 98
(pk 7 31 0x74ef39b9cc2677f9a92ca53bae3acf997658e156a9f7f99774b2f5d422e6bbce5ddbc3342db9becd06b2b5e870ea9a71c237fa1aae9fefb160047765595b74fb20cf84b4c602e3bb5ad9bb1690d7ed77d53f84bc7bd5)
(br 97
(pk 7 26 0x144172eff61dc17ceebf3cb341c7945fe4872d0cdc7cec63c451945e363bfa382ebab717684daeb9592ed128be5ef6a7d6b528b8b5b53bee3a3663b5aafbfbb340b8f5c7516753da88ee2f2eebdfefad9)
(br 113
(pk 9 30 0x23653fed9a535fa7e77d4e3acd3d29b2e1cfb072582e7744568eda98ee11071f387709d2177a814745fae17d3c33bf29e6a7759dadcd5066bd3b6af63e98e7adb19b35b546dc3b8c469d7b718087a460456d4e90c9eb6cb794259df54738b0cdfba6b77df95bc52fd319cc66d567606b777a0e7db599c63bf05df2860adbd9b5617be8f7071aa9f64b5b6c6744ca3297b5ea28b119e9df44535f1b0f54c7768e66f0aed6f6cbeadeb25acce5a268838f9f0b5a177b52a363bd3455b3498dd3045af21e229240782fc2088cdc5115cc6a41ede4ffe83e7074305e890faabf7ed4f5d1de9a6757c46ab2d81ea2a536d6bfad75fb71adc5b423e75db516a1d8a3a16dcd6e6757c663d631ee0e0bec88d4243d11f2f6ac8b4a68db2f84e1b780f5f8f933d76bdc5d226ed9425aef1dfaa70d)
(pk 9 34 0x3d8b874f6839a8ba0f0ddf25eac8bbb202f4e5303dfdc46ae4cebbad4ba1ad09e765ff81724bbdf759542b64022fbe47b4e7b3bbf6b788d561b70771c3d7b99715ed6b1d2dbbc2a73fa0bd8a7309475dd0dd968dabefdade0623bf2847d2f7b17c0c6ab7afdfefd88dd4cecf60793321b5a2e1a9dfe40e3f9fa3aa73d14ff24677ba9f59d426feb9f271f5dd24d7edfed1dad38fb69ffd7b7105f64baef37c740a061b98b6f6d5070098d4e1a0c90750d3b5c7a17cd90d38e7a8b53cbaf636fe9787bfec740f57d4f09db5aa17f8be336b8f4c735143c71b8ea6bff9180fac89f9cd75073a8ebeb5c463d5302f1917204f4e679cc741c759a433fc34ffdb00bbc0f35cd597f3c26fd11ec7bfbaa0f46a5e28b6a8b3ceb93d26b5aab11a797dd11b541a32ef0098c0f5bfe51b910d474cbd9aeb30b2c58f1c1f098efdb5516635bd42bb33a8974b4a25d9df74bbcebf46a53ed8b5230e16beae5df6e00a3e6b4c5adb6d2ff4fe1d728d22e4b5129ff60bfcbbc5e3a43aedb511aa2db3c8bca3de055f34697cbd8efaf))))))))
(br 78
(br 122
(br 106
(pk 8 28 0x4d334f41343069f1906937ea6382f071d7d74ccf82ca03e61feb6378ad4f62bc794469350719565feee959a70f4e9f4340caca19f4078dbbc2e29a846ac7a50352243a26784d95fe7ff7a854465acb1f6a6e314b94ee9a87b0e52e7667d3bfc912b294071f72d67ac72946b4231d3f706653aef22316bf014d98687a35431f731d428b3ddb8c33ea0665c92bf1d77bfe0b1838f4b1b21b34d44dc6c4c2ea2a124a441eb1d1b7dd6541fba84972680806660e6582fdbbfa4488b3caa131c598bac5f7187a401ef75b8c2d5f64932e36744ebf52d60ccb568d1feff31250dde46ffeec2b297e84d45b485c0c92917ec4b638341145aaddb)
(pk 9 36 0x38ea267f8d977996cf3897ab34f2171d6da7cca658aa735c4df5de14b6fef1d8112df6899685ecc736eb231d592dbbdc78690a7eaed4eda1709b6dfdd9aef8dfdc602776fa8da7e35d7654c6a76cb3c255975146ecb49218c47f6a63bd505c72d99e5b218ad76e3b1d0b6c251b0dca101dacabebf6ba007fa4b565fb5a65d53c5a3deba9c92f51741bbcd7daa88259472eaca36e3924265d011ef6c6acdff01aca52d6b8fb576ac9c7016c8d4ef9d5454c174c6798f465442ea141da2ebdbf61746a83b5fb77516a45ab4db2ff3a8047399768c6df32dad16f56c81a4303c6a521eeb85448bbd26bd1cf10fbcdbb60cbf79ee96cbbc75b667e5169d42f761be139e632916a953e327b2eab3260f99266b4a52e5504c084d8c7b6f9945aa7ff9968b37d748dda6f51779e25de17697a4a518dbef57786a894bb61749b963d093aa8bbdc7ac9b6cbd917425b63dfdfd8702e5afe8a448da860d430ecd1768812825f66142a7ceaf53bae96d542a30ecd37c37037f95825f441cf5d7f90d8c63010adf5475ca3becfd97c63db288c79edb6392e6ccb41db6a191))
(br 172
(br 106
(pk 8 27 0x776ac07ba50e36b9e2ed1cc6bbff24434a752c1c863cc2bb4759a4f98c0a325353bf6da1531c1a8da443f67b5ad1dff94caa441d1fda7948adeff3dc27591dd47c2a6cd453e9325b2b88eb341ad1d5945b5ab7b65b4b406f6992f84743f68e6346db427f46bbe98d162e0b993ae8d05f6b2afce0b86817b5c1c7415cd444da86036e80d484ca6ae034b5fecaa2d6b1bdf51b29c094b4a01168ca2cee8f3953eff5bc5d8defa75999ce3a52f105f35469fe2610d075ac5ab78be040045c66636bb68141175b0286b5885aa589d22db16b79cee23a9f66830cf4718e38c2b18e0e1a8dcd9b417352b20d8ded910d8ce1fa8d84d815bdadbf)
(pk 9 27 0x369077cf7faa3804257f4ab7b2a83bf6a553803441bc28fade1328ed49a084340e588de5a929db6ec12a5cf05ebe4d9d74a3ddad05fb5a71104a89d2d304f0b6aef3414a26a8e813ba274d94dd6528fe7a2c2f947b15ed36f9b4ef8dadfcf71d965db3f2951cee29ac82b8d94deacab8e759b00551c2784134a57ede099be27f96c612bb1df7b528df8f8df4d298eeafb4c39ae05c609b8b6dac8d8eed7bf38d64d73a4286937954104939b7a46ffed5f872e4cfe83975c90ceafd8ef0de9638ecd15dec771d659c7d74fc48ae9643d1197695253384666a258bc896b1160c5366bfd560780a9a7496f0beb2aa3936b5b35b5bf296222e7d169d50ebf1aec9be3a138689a7ba9d9b3057353f48afce7759c351d110684a66528cdb56040f66a44f7678ebfd480dec176332a6c5a8b03f68c65597ee0cfa35754dbfd96fc272186aa5ee57d7f224d0059eeb1733d56ff49828a78a95db31ee0a83498369c6fabe7b89f3f8d2257f2a949a05366747be3a37d4f357f969828f7a72a38322c0d51d0244551c75b32075cba69f51fa587120b9ee9b7d31d11f8158b94d5cefaf74eaff4fdb27b82ff54ec7))
(br 92
(pk 9 33 0x10f2d3e9337cc606d92eb2aed168380dceb90bd4d576541aa78bb1f7a8f3851e74a656eba8457db6f32688fa9d5dae0d2354291a20ce0e63ad309475954aa7b5c4edfb22d4eef653de1c45e7809fb51d91354efdb5f1bc5100e7b6769576f35d0a77ddfde1174daab9a8022637c0679e2df9c23845c6a65d3effd74887986e7be9c316bf31c78bb3300b656f2ee3cdf35cdf3515f34ef43166ba6b89be98d7f04117b65ad96ec2f07e12ece99f3ec6f6cade1cb9d4d457da2bfd1ef4afba41c04a71346cc66fafd2c37f3edccf6d36a6a0add4a20eab756567a1d8df4e77df74c6bf46d1e5ffd1f9076ba917edf7d366a71be655966fb3f5c2e1fb65fecd03e3cfaa79f80e1c79dc59a40a44865d6b43f5ac565ae1d7edafa4e0332efd8c19bdc2743835fed8b7b5c77308bd65bf032690242b1b5aa785d0e5980a75b59e5d0d0664f16538194e06854d30973c750e4de10863bc22d6bafabf27068ba66366330bb87288fa19e6facb0e259341f42975be3cc934d1d41b691e6ba65cf233db04ed944d6579c4b6fb9a4cb0f043a83e077ceaf9bea8e8fbed58df268236e15a9cf2cf3a8ee6ad78389)
(br 62
(pk 9 24 0x3f9b23e493f79eff0cd4ecd650442b3dd8c353a3298e7eee9abed6bbcdf3cefc0f1ee3ed6b1d8b1f819c7966078ff6c5d45fd1ee03bf911229ca58b9e0894c5acd605f544567903f68330f73306eb6503e9d169f19168e8a5a74d27cac0a8fc7505f55681efdcfd7e91e13fdc2cf1be966db3ebd68eb72694ffb32a115f90ca47569eb86d784f300e6f8ab5cd91b8cc1131a457663afc269b7da105c02db31ba6e2057795ce11da768ed90984a36fdadc112ea44331f8687d9c202f092c19bffe9f2d78a3b1f0ad8d6e45a9bf6177855c09c7f4e13b447f682e4ea4f2292b9e4c729c8b64298bfa29e5223e057eca4d5fee2b5b285c1afeeab6d891f87dc2763f6dfd14d0cdaeca7d7838b31ee46e3ee384cf20d1e667eb8363ccfca6328dd99eaeacd3a4406c7d0486635d8d60eb705d054994b370b4746c5a356b87fb40dfabff9)
(pk 8 36 0x11e1fe3a07c142b8bbd95b63f45b3c49f43b4e3abf3094829ae2ef53ccf430ea4ad6cb1f75adc0f0ce2dfb3efbad5c87af89a8f0288e4d261e0601d6edf0e9e5c5de0aababef36d80a7b9960b1801d663dcc6badb19b9a56eb4c22318efd12f9509f20929e3e9fa2dee6fbf62bae8f76329a9e07a44579b7d5ba844f2a0d23c198bbe5b54fd6e1670e175a6b73ac6ca530f493e7e887a7fda44f9a1166fdbe89ca92f5cdb00be8cc3ee740dd6738909dde794459ee9751769c12dba56531c4315a2c2ee263bbdd2cb0576a16bc1cd7da090f741cac2cc1735cd63ccdb6e993403ad6177ae9a6128ea84024d59e532c1e9cdb093de2c0383a3cc72cc343bf72aa8eb4cba852581b4bc2208cc495d6b366db31c5aef139bea17cb853ed7bf)))))
(br 122
(br 94
(pk 7 25 0x19c31e7c10ba6d1b308a69426750e35fbcdfe2d39b2afd8226737d04196f359dac5b10307299d7e0d6374fd19e87ea7d29090450724bd8127d1bd2a6813cf0629b5a45b1ed5445ac1bf5b52196b21a9f3c24f7de167b76c13bd8082402cd513cb2c3cf6c32db6310de4daa6ed0b8fc7d636d9e54b2691)
(br 117
(pk 5 11 0xcf3aa735c59e8b6db6aec276a95bce6319b6cdb5a4e3fe526b734cd172f8fc37)
(br 62
(pk 9 30 0xb6fa8b7348354e9f9f41ae69333381ab265db27ecf39ea7829728fc3ce65f4ccdf21ed6699707f16ad5d38de415b39a7e75748660c86b589cf2930e362a9f3d9a2e31a58331f98df7bc62a9e664694ffd25a9ca74456b44199bfad1f92f6a19898661e61f9e54fcca6d68a7115070b9983f32e173cb198e0ff9a4da9a867f76cd84b7d191fedbfc25e37aeca69303539d45365d9aff516c943b55229b2a2c6456155d8b6f31ab6c924d8d86e0fc7d022fa530474ad63e1fb371bd073cccc37fea9e067d330f9c56cd539f6898e3719eb69219ed44d338ac2a2899ed2630fd05f62c677f8d53ec50d58c4c32fa13714599e0d9a2b57aa17fbac931b0fa67053e6384c560d035e68d91bc445de66bf06b29f629de7b621b29340a7313a22e977bfd9aa21f80f6d2c2c2752911db2952dfb01)
(pk 8 24 0xfa354fa970712d343ee947e32edcf234bd8bb77fd3cd4a7dbe603cd0d3533fdaf0fb2a4914bfc79876081bfce649d12928a4dad650bb3f6a16bb17a010fab7053f1f9d30599e0e33f4df0ba9da3bb37f94a8aec115657cdeacd6d4029b3691fa68b617a533126135fbbc1a67632181b6d9aa718d662593449a183ee9a1fca0d02b189acee980f6dea2ce88d989b9efa0459c923eccc33ef488fb88fd124be998acf7258677e15a19f4c6760866599160d485907a55646ea1))))
(br 112
(br 62
(br 136
(pk 7 18 0xf3db22c8b62a1b0213ba4e7f5de653a6d8684fd645ada697bcb85fb66cca48657183604c60536d17de398aead328d4ee7786fd29611ccc6385fb6eb0aaad26ba60d32e198afe8924bcf24ceb0716268197ce924bffe11cc754b06b6d3e7981a661d3ccc867d2630571f4d3a7bc93ad75a1d259cdded531474d71193cdd23f)
(pk 9 26 0x1c3c065b1971095592d66133531c3f7fb3d56e90bf298d4e3dcce099f0de2cc5734c6cc5719cf61e0b4acdcc7bbbe2dd2f3b544b1cc9122f6a3ce25d2d517846091f1f897b48fb4f99f1b74c33e1150c9c323b62596c1848dd5715c136603be713b34f3a7c1bb7db6679e76b4d989d3ecadb17f08d583d346d34d577e1582bbf02c7d1637c86332cdd3150ce9ebd0577e3ce454edb19c443ec7b84a825311ded56a3ee1398543f5ccfc19dfb3c348b0bc3df8ba70dcfda887e1b9486a7c86044cfa7570231f3bd9fd645a7c6a1f8ce44962ba9dfefaeb1d06ae55656e61ddf712c1887aa7b4d0bc4d335cdb4738b57a089e5fefed93f433d94715f4a4bfeb22f3c0df6cc99a1a269b60ae99660d293dd8c8fb6c4916bf6041106b7c5a1beda5b39b3418acd98b42539c2b0502265112cdad55a7eb93ceff8277f48270bee6441ada599def77d167d30a9237e3d84ce63ddfc136aa79fe5e2d193999bb49be4fed79cff3cea2fa1109ac79524549c3d618fc6fd9de7ed8fe85b3e16d8e2ceb0dc18b71f1edbe520dd5c53fe1231eb4d6997da9ad2fcf3367))
(br 70
(br 196
(pk 8 23 0x6681ef625d0ca77be0514e8e659eebbc5ecf172932db273ab88e67b389df43517dc94ecf15a2a66fbe334cf6c1767a2c56c0b18ae0d4158c1f41748cf9a1371913bd2c79e299f94b96059b3e3a6d9c3cef33670ce2d052678d0dc4433a3772833a75bc08abb6c346753a5942432b733298c797272360a5b07cce1b9ccd1d4f6c5b3ad69b7de0b88dbde794c1735293cb5a8707)
(pk 9 27 0x1b4bcc2b7336901f72570bf841f330cf3c5f399a48e674b9436559a44a71cd663325c7ea0959ee97784a2de5cfbe860f8ad9d66ca237a4475ed7e302f7075f990701bda8671aad0acf6111e60db337b628b58dea10959d6612cf1d1e77e4941c11af4387b9bd5e5cf341c83bded845c1c18157f38c8382f06374319c5f8a2d14e43733cd7e6af5568558a3ba439c79a20fa39d4b3d42db39b707098dd7e33f78b41aab55e8cd8c932fd5cda6cd0daa21ae58cb9ef05fe8e63da9eaf59d2c0716032b168967bc53e98cb6493668b6a8acae645b79b88faf7459d01e2b1931e5151ccc851d9db476058a632dbbc2667abade671d5092e9c199782466aeb78733ab62b8982ef315eff340989ccc2566b2984a40a798b477a6086ae541c1a65e177bcccd7ba9c4b3a0341fa479df8b3db5c9ec871b))
(br 68
(pk 7 26 0x3c91a57197a9e269abfd6f604df7df045d6737a81ab32e4547baf44d3fdcdea5988d03332e644a10a925d6ffe13dca49fac4666d21794d8153ca5fefbed5cb076584d33708a82291055cc92f31ee7b39e784440775ac5ea930bb3dece71a4174b067f08692de6d5bf)
(br 66
(br 134
(pk 7 26 0x51bdaf1ba456f4d24b15fecf0a94f1eed399d35de5bc142507ba9a73061c65fbcfa8de912499867336bc340f74cd35b8d8a0548c440519bbd8c1545b5456c5318e7967180f430c8193492ff82539d0679ea37b8f5e825dde9a12a7ccd9a237b15ec6e357a1504b0522731d4fafcccdee1d7493459d3b5e634fabd444f756873820b83bf06e49e1)
(pk 9 34 0xb78798377306633ee8b8219b397f110b81ea8e2f6eb5e234038ce2b168cefb5fa4526cbb484179999ce4ad0f36715a2dad5f3aa3a1bc470b9b6e646f0cefcc06f1f82fe61980e8b437a9e718798dd22cb03b541d2cccdb54e3408675eac43cc7bae2e907de5d62635f9902af466b3e98671bf08671b9cc66af51f49b0f01f333340dcaf6c33a729f2bcd5e90446c7dc4cd219d7b922936d7120e521b854f9e1eeb2ead0ce59a4d222f032347b8dc6782df0f333150f36570aad07c6a86f74daa064686f0736928466ca6f88debf3168ea3eb348aad57a1539a0e7b374fb0da5eeab48d1f8c0c7d22cd03c9fe17e732d660d11d2615eaa0b891fca3a0fa1bc7ba1720ecb4f9ad91099878b4cbef271f48cbdb1707c66e23a41c347bcd19a81dba2b730e85dd4171985e8391ae95f63db5f9769334678a380e34149b362daf7d5bc260d652341f48b5a174087b32ebf6906f46f0fc234f7a38f60f347e141bdd1ed4e33cf2de2345bcf154d))
(pk 9 25 0x1afd9c5fa9e092219afe080f855c6eb1483d9c77b3ed8ce336545b844904cedbe991a056f65b58ba7111d838ab4df81cf35fa5996a2d908b884c33fa15ae9651398e3b05076d90721b6ae96681eef289d2454b29225afa9603778eafc5baf1b9f429670941d6f23482f328f092e3151e36cb39fb15c2d4b07db23708a7c67ff2b8e0e0dce9072887d66695b841aab733ac17a912283a977bd91a130b8916701c25387a640e966350d7a12e30ea5b2afce9d0945cd6f291b8070aabd3ec067b9ea96333cc0f398fb1f882cae6061774cc3c40f08fb3da3e0d284e117398c7059c827305d42735bd04a59c1708b2998972b08d15599b542caade520b97867fe0dd7ee1d957a3fdfb6c9cd9531db50901f4ed6abd330ca1c110f14a73a105cccdb60f867170633df8cf11071bf742c557a179d00fa7e923e961fb2bce669cd812bd3391b9)))))
(br 117
(br 116
(pk 8 22 0xe6667980f34d9a3e8753ce622c6ae6b3166561775ab9b6bb03dd6599cc4a458bc2f9ed69e63378c6aab7b03d954f21a7eeb17ae42a730516b198d59adb158f3574fd56f615c66ce7ba37d38069f8ee5ec0bf7b419b3c794e39cfc2f671074d7b3147a7aacdb79c3e63ba9f0e3ab3e76b4878f7ec53bcd1e3565afcf6a7bf67bab541c5c45837ed966705efc2506b5a8753c879e5385c6a497ef697c19a0e2504a77fa20eae871a9d)
(br 92
(pk 6 20 0x20e83c7c98cf3d6f7fb6c5afc871723d6c2fecc961304bb6fa4787ce0ebb25a942e82a78cc26ae19f6d0496ca3326afd07716332b96351d)
(br 113
(pk 7 18 0x1ccbdb565b98e5c7ead5f4031fb18df4907e15fd9f43f37c274f0bead4f2bb1aadecb67a0722f55e64383cfa2e2199f16a439c7dea6fa9457d98ce275f8bd25818df0d5283e0ba1b2e0e1cff66617c6a599d)
(pk 9 36 0xd6a2e1c2eb929cf29fab8d22171981e5f90c66cd66a3cb4985720fb9a4c86fbef19ce066348a685f2a32a2d26071e3521ad79e365d6433dd7f9d81e0564ec0d4a88b7ccbc07c0e3d9b596d4cb4f2e4cffb0bffe086db4d4fdd985c0c4d9b25aef3504c2bf1676b7f8ccc6ae018dba7875d81594f3aad4f6b5cd725263a34371e547b9f123c8f3353f7ee0a9576b7b9aadfe47ab9fb3353d2443bcf5423cbe0da73ace5ca7d690f468f349711948b4d5da08cdb50685e9ccf9e654b5fbb36f88b33b6cdf07afcc6d685f2c488be2cf75f9d05f4d488ec1ccb32cebd56b6da9eff2fcbd7cfe81722dccf703dc56b43acd074e30449653bb3a505c350c7b8d4a2ee24b2f8357ed5015be17d4f070bf6b29e1e3e539965f248e85fcd3d61cf75feb43a5e83313483a98fb292cbed53561c9c66866cda71d06887161d069c466638b4d0ec39d36f9161727f4f078f9e639996fe65ebd54a22dcccc277bacf2a1988fbbd6c1ad53bf48380ae60cc4eff2dacde6493ddea2da4cf706f4cffa51cd2d0e2b31b557fb63f))))
(br 127
(pk 9 35 0xbe731dcbdeaef31b3e1cc717346f670874d83bd99bd9887b589d56b78354a7b5b1983cc38cd7635668a81e2b9e766b39ec03b65ad76ca273cb6d9ae3a587608458193bbc9ae9337981e9fa1d76b317ad6aa396c236b339bcf6dea0364ad8fbf61981af6cf1c3ded7ccb6b14d839074b36d956b7e755af9c4770f258dc035ed345efda84ee32f6f06e738f11f4d7a9074b12de68f0adcdfbecc205fb330e1eb35131cb65f7332c5ba60841ccd815897c34c7bbe6e694fc6474734d0cc6e3dc78ee79806f194f8e96d62b58cc814fcbe17de61ccbf9eeb598f683f674a066f745b6c021b8e8f7a24b5bc018f4fc0f10a3ed1dc7388aeb57aa126bf6b3a378b3151ec9f96b27ef7b61ba9eae19e3bfc668f1760791adafe61bad606173cfd996b4fff653d075d804ee068cede3b3839b49077b23496170dd0ed91ecee5e3a63d0e2fa123eac83a85040d41cf347a0f679ecfc232ea91f11f9fc38f399bf60ae791f839b61110a3a597c7eca84db596b1798dd34476cf381e2f839ed58edb55fe2f49ad6795bd9ec537cc67bc38f77b0bc5f33259df04d7e513)
(br 123
(pk 4 6 0x6335e1a7b98dece6e30e15)
(br 98
(pk 4 12 0x144021fa092d722f173184d8b7b5db55fb)
(pk 9 37 0x33b6f1b9fa784739996dd6935c98d344d49e799f56b59becebf34124b286d5dad7c2d6aad37d94066652f608d207877a86e9a5f0710c22709d7ec065259ebc0bacc54877316806f329d090fd305c4d1de323366ab82f9ece02ade79d9ee68d80a7b71dd350c7c5719e28e8ce5bc23385c2229b8faf1ec0d6f74ccfe15cb88237e4585d48680efc30775b2a7cc63a5208a0bd82d6f3676598fb29045e37b0ddea634f9ddfb16b39be962b8158b82fb5ad2fbb331d9434020bebce1cf25a0cd9b5073cd165b6d99e1a29fb4a75e5da59efaa0681ea7bbc569fb6d3eff46c3bc1cc5873189a5e08bf62b8dc17d79466ca7e9f439ccd9c75728d85be105f34866f9c344e937fe869f48386bbf6ce1dc6269b60f3e353bc8b0d5cebc3397e6c0dd50d52fa2cc703f6a91c2375cb8a0ad6ef7f317c46b54e19becc3853f714f81e1746cc63a5282f7165adc50595b8c6adb8739a85d997e04570ac323a493ddd6e3a7c57e9650199883ed8e868057ea7aaded720be786e2ff08b3fd9c34208b54faa5af4697501bf72a45806a531a846a9f60544d6df97d042fefb22eb3b51a572795bc72e9103dea177796db6756bc2fe550e9faec5efa3f))))))))))
(br 96
(br 180
(br 117
(br 134
(pk 8 25 0x22f6b0b4f4d36552511a6e61c78ee5267828bcf339a2d6ec601e7bab812dfb1a4c0a49c295ec580d8da715dcc3997e5302caa412819cca53f7999866cbc20cefce6747303c252b81adffc9329ab077177554f3991674466652cf43b8fd778b4c03d5c2b534d7ee7beb79df3ccfcbaca94998ac75c58617218e60d0ea70d0a3784aad4bd76790bad31ab851e23330fb67e6e6cb53c560643db)
(br 166
(pk 8 26 0x7fd62e520d39ba623bee55b63b94e7d94ed020fc363a445cad41c57ad51e119ed69f1dae0bb8d47bdae5df750a1541da3af98f5059c3d88caf4e111fe74e9a6c95d1d1dc5d1de3ca76779846a70b94e3af356a53c7a4a3ccbc5d47875e77b29cce81350cfd6c91eb476a8ae1fa7e156481e523b9ccf27dccec091c7bd71f60da185d1e6576ab6af6be61fbad72f4ead56b32f1c650fa196b23a3c65574e4a7da45a4efe73ac7595aaff1e6bb7094a9d94f334c5a7e872e5d8f0fc1a89d95f8e7599d4ecad506f5c5d408a70b9befad8132ee103ff9a9efee1a6fa3b8b49190af68f38fae3878eae7fe8ef3a4b963d83fb1b7)
(pk 8 25 0x1e7069ee6e839b5d80f55ea2b936477e604ac0517f36ae7463389d930d76e2588e3c392ecafaaf61d33d2c578f65c7b3187a46875bb88d62679074f634c6b758778f68e8711eb856636bd58631c8f5c2f6872f4319e67b9d394ea4c0be8141ae2bb2da9ce87aa7d733cbaff68ee3e5996a7029ac3bc7962874fdfe1aea8fc87398e8f61f798793a1d876194b6acf19f46fa71dc7bf5a86bae4982a3c43358ad73c75aefa35c1c8f28c6a73cd0e839cc062a031f8ae538fc8c2bfa21dbed83588fadae12a1455f7bcc0df4ae3dbfc3f7d2b50fc8c6725ab8357b65d73880d2ef9857ea03eb27e0fcacf2530e4fc79bdb2dd635753d0f5cc5d327ace6876ba18c76f6b)))
(br 122
(br 115
(pk 9 34 0x1f5f2b36d438c1c67a118dd52b4e6935f96bd69f719846f63932d7ddec33508e7e24cd49b56a56a60f52d0e7b7aea86edda6d620c43b0869f27d2b1c84a9b8156b398cc0f6cc083456ce0d407fd11daaf679bfb94dea68e371861cbc11da69fb54239cad6f525b0d0efe79632ca79571ce388cdb8703dfce36393e5ecc768e027d1d009a391aec1acb0059d498de0d292d60d42392d696f50dc669f99f3c35438e9973ee9f74bd55f61bbdad6d8e41a533394a7e77e9c18728cae5dc77ca4a1c606678706d7eef6d92cf60fa7e5f8f43dfba1ee54f36d93fef6d2320e3f9b58eebc0362b392e799ccb5994fa22617f8c21974a0a4faccc3db177a9c960b5f584e8e380969b3b4711daaafa7ef56bc37638333f19bbc97b744679ec7cee3bd45621c7cfaf3ae1a44b232eca632f5f935536f714d114c645f5943)
(pk 9 32 0x1f653009cc0cea653ad1e369b9e569c390e79ed246d8e0fbeead60df8e4b6fb2d36550f86db06f44331494581d946c19c6d454c02a19b03d4f3890cd9e3978e9652db4c299b79037638b89b2d3216bd82fb585c6562230ca4ec66dbff0f7969c15ae58705d0cf6db2f19bbd426388cf39e5966bf205c33439a94fe5de9b867596186a0f14eacf6a711a88e23519bbd59f90681e535111ff9967c9a94d37538acf682c3d53be7549898e394c751cf07b860d39b2b4f36db8e63b396b9f89b8dd7463b551b43a6edc653765acb5cd8fc7201b96f2e79514f9abc4e27a1ecfce99c4d33ce4c93094f7c67acb4a1516759e9d63d1c8ca90ae7c5e0949c87ff09e50a7919d2bf0e5a06f794f51db15f5a794723ae6355d65d07f2b87a3ef18753a568b3286984cf7e1e8e6129596956ae93dd165d6d9ed4465e2714fd66645646e2319258d5f750e5d2d24d4466149f85e334f2e9ce6e65ad32e9cefca7864b7bc3cee5c7f6b06432476b02d5622cffb9cc250cf487b3e16f7a2c3d45bbce8f30d03e49dbd4e6371c6d39b892e55af54f6dbf91e65d167fdc2cc8e40874baf31b8ba79a0cdc0fb399fd))
(br 119
(pk 8 28 0x169b3d3f0fd0723e4306c3a9ba4ca8eff275dad9e71df2966fb674791f46cc725b856b1dc6e6bc770f91f3911e026632c38ee39414799d1633d53e5ad09d9d59e0d1982d4d7ae8a66a9f8b9c215ab919f3b623c5edce9199d14dc3c5f42d29a3da3a087e7570b3df688460b5ebfad0c66232ba7c3f15ce90ff72c3321d112e351d4dfa4076e37da188c3f74f12fd746058a6beb29badd866a836b8e417188cd7a262c5a187efa560fc43035f87fbedf4ae3a1a1d3550c470412f1f31ba6ab7fa9eb59e9d60f86b551b11b8705a82a2e8233f9222f97d125bf53c6623792e87e873758110f145d537fb3ccbd71762f2a9)
(br 105
(pk 7 21 0xf46daa2375866c3aeca8ee524b329d3d1e63327f945a523af5386e49ff49eb9e732d21af91ef8827f6b3d62a7c74666308f85af5cb6d9ef66a2ff859e839cc75742ef0a7ecabe507509cc762cf56bce6155ca2dd6d5928bf134fd071d679cc6aea87)
(br 115
(br 127
(pk 7 19 0x2d30d1924ec6a7374d56ff589ee11f61a895e3cc33cd9c6eff57afe63dcfc3a02515266190d66a6d55ca6067306ea29a6d574998af3e3ded327edc1a2b808a79ded83d011ea3f1adb1d588c92760d33af5e8f398e8b3359f647d7d26e1bb0f6d361801d7868f2a53f941929ec2d7a0aedaaebca8f1669f7b99cca6b5bbd496ef29cf)
(pk 9 28 0x328eef6ff43b0243c942a2f1ec5c7ba23dccc297f88fad4434cb0ca1fc87b699967b21ffc46f91dca2024b571ee3c035ec7bf974d25013dd44b417046f2343837ac1f0333a3c0d2b6115daf0eef6a23da58d61ca8daccaa5dedb21a987261329e9d0ee2195dedfe75c38bc8700e7873451e6bc3743a4bf23d9681a52a60e7ad9f54b596ba2330685aae3a3d97b3e7e3c88d9e7b709f7604234365b2b8446f556a6bc07acf639438a7fc347b5a4cb77c77149ed698bd1ed688c5344acca2bc7b081ded6f60699969952c57168b80798b94332d1dd5a8682f6b6dbbc01524353194351e7433bd87aca1a1eb087aa6838528666871dd51e6d7b2a168bded9e879fe18eb7c836e94fd1f57daa1b80d2c7bda5253e50c747b230a8cc2d533d70a1cf2cf7f879bac66ad5c70dd0e529fabed69e8bdc2536fb3c8e4ef99d86ff17479a8237aa772b5da8446e3a4d04efa3db6c5034f926662db7))
(pk 9 32 0x1732a0f7dd42bbd5c65fbceaeb78f65e870e6afb6bb017570dc0d953399ea8f68b009cc96b73df6542ed5cf23dabaf50835a7358ae3505e2ffc3333bfd263ed112d2436dbbd0ed7f49f36b1f23917095c44606e18f33310df24099c46337b399e87a0d21e9eacc68060dc4632ff5bd469e1a7d67b1dd728b15868bc7b17a3e4b1ef999e87bbf15c5f021e9ea1a4b7115f49c6840cab86b98f73a19facfe6f63d4dcf739a3e1506c772043f7aa7e87258adc4b4439284b999ac7bdb03db54d32d2a21a6352bbfccc35c450ba66573bb88772f4949306c2ba53f4384a0ee669faad0ee6fba179e60d32398c8d7de6dd090e3f0f3333d1ee769c15bd87a961b9cdd6877150daf8417bd819c519969439871e1f85c6b399ad015db03c34e3d969d67321a7e010d29f8b2c7453bab64728f2d8559541c1a5639ae56b11aed0e3ae22b60525533c85dd929aed3f0fffdaa0cf8474d443d7e529))))))
(br 186
(br 154
(br 117
(pk 8 28 0x3cc741d23034289c3bc43b4e650d32e79e9115fa0c1c2fc2e57ab6e5fb38391d09e3e130bf89eadc1a0fe68afcb410e31ee9df5713bf652cacf3c815c5fed1d1ebb32904e87d1f15d276a78bdec3d918eace8fa1cc31f86fd6208479aab06b2b3f324ec7adfe583fe2527a25b3a4a06b35ec3ddfc79ae672f0f69c841d2fd5ca4f77b42ba6b77ed9eca87b932d1e9307d0483721e83438ae17a9cd0f4f394a4c1a8fa3c8c233590447ae0bce7ac053cb5ce904119ef110a3eeb028fceb0fccf0743)
(pk 9 31 0x104422347c43cdb7d8045e79246ecbfcb4dc01b733aad86176ab894cf572928219810d8d25fa91d66bfd5c56aae2d39711a805ecb9ca14c3d3868f258740ed53aab8dbecc70d376736c34690ecca9cadcf69f9e8bdd341d73af3af3c1859c3525035bdfcdaf539e61b8e4463541c2ecf8f00d1d7b11b2b472a1445716bc854e9f9e761a45070bb3dfba2018354eeb74d6e9345a22c6b35055d94af0946b508989627c351f5fb2908d4861ee34985947487aa9fbf980355c851f5a6461da731d254fd959e81daad78bc3b3d618ca8347bbf21886a49f9789685611df670f49f5457178f6a49f0d21037add33929c1a1f0769c9f8e4cfab041d108e56e9f99cc27b3d5fa850774cf3068870a63b0caf07dd60745e727a0d41c65d3d5060ac97aaa717145070ba3c5ee999c3d8deaafc1a5121236460fbac6e29c06d3b3c573b950b8bcf595a1d8d82f3d670edf98075094ef374d0a73bae1f5c8735cd58d03d729341c3a72c46a95a4b1d391a8f751ebb07dec4bca3154c1093b5316297509fd30d221710a0eb917b2a3f))
(br 134
(pk 5 11 0x4a184c12577d19733843785256ab5e57749e74eca1fa3e7b)
(br 178
(pk 8 31 0x12fd8495c3db972e5d6601c3d8507f46f25c1f8ea4a1ad7678a60a8cd89f89ff168cb2afa374245e6114c5d0ae3946779867ad395de3279984cf4e1787e6b15967db10d9a6bf2848bccd1f936cd677d3cc79ede484456781fa70e1b489434b4788623a887e46f5ea700966334f5c40c3da217d391b1fad26107a6a811670710d5e41fa629b3b6d6e11d4f3f28a7fc233bcceb7d4b097af204aefab70f54a9d9504f30fdc3d994f1e420471bacdaf0ba9d1e79b1ae14fc59e487c578f41fbeb2a57710920d390734d79299a5ec383f4b74c3db70875e2b27b1b32b1edb39)
(br 172
(pk 9 26 0x3bd9cfb91d8d37456d51d5588c750366d84614b711a8cb52a217b5dd6b732fce24485ec3f15f8457658687b214b30ca73c6bbbe53c92899fc356678a6ae0d130e84fa39ab6ee2870abac462435fb23cb1846aeb73df6a64eb824d7a998dc247d5ce996a2df62e01958d5ea6be3eab32f3cb7d73c8f3440dd97afdf63bec61a8923e211f9aea2e2b782a41ca91e4a44885ae530762f4f9b4319cc2230351291ab89685aab758ac3fff3d46ae10eb77e9ea6706614fb5598def7e7758d4c2bb1185425798615a6c2a7ae329f7f98d0a25ea825130e3093ac8c231f98613c20dcbcea6bb84ea2f35f96421871a212933cd4ee8bcb4cb70993ae1274cf037532f9f839d74fc0279dad5dbfdc2230d309849af79bd8b4d0fae3a017f884bb67ebc5e534e6b863357fe484dc20d0d484eb6142848c661094291872f7f7284641c2d7b6bc850e9285c3b19c49df0fc4384309d91ab85d6ea41ae146935e11f094f0cc21d8ae3f32e4a0a86e871210d116cd8d786eebc37cb32e9ec321c766bc34f77acd837a2910ab7d88f24f536987494ef9d40f29b7db0d95513db243f5d9c9c2534e16884bc5713cd)
(pk 6 20 0x2b314650c75af3cc436e82b430d18aaf9acd21a4abe72bdab11634b37f75399ca7d785c371cc788f4b16c98fd8dd8e27e25a3a9c7e1d194dd9e9b6b9f733c1)))))
(br 192
(br 172
(br 165
(pk 7 22 0x1a3328d5a2d04218f857039cc21150ef968712242ae6be78ae33130acea57eb15c32f7c20fb11c26cf65855be963d4cb3c961341b7711222f2109a075b9566687710ec3bf0bad4d9a65a0b8a1c422b70a075bbac49042a8715e9ed686a572b09c57d665f08767ae7847e0ab99adcd7d11080f7d944cf53d79b)
(br 153
(pk 8 24 0x8576a7b0ccdb21c8854e0699570fb99a7f038df3b903c394e2ac915d487bd770e782a199949f58df350ccb4a3363f9a7faeff1dd4f168761b836871ed4fd24d562d4fcaceb24e3e9febc96169d1008ddf2fae6bd6407fe9280c5ccf3577a2d6f33d7626374ee7524cd915fa108d54817131ee7e2d2923e42ef7d570aef6738af85376b29df788d78351736e253034fc3bf084cf6a7cd)
(pk 9 34 0x3e9085c26c96b8e456b7429af197570ac2530bf6852bb5fe9d5e302442916eaecf197ee7039322e07085d4298bff22c435617bef1157ae129c6610298dc43bbdf18c4a56e13895c42a7b5c97428772b7982f39ec42639c9de370aadf7d5ec3ea2c0d22f6128f9c5ea071a3bd939af56e988e8723e73fa9579e1b9cd6f7cc17b3d165ff08e56ebb10bd969c4b7d7b8461bf9b005c4c91e54fd17ad34fd6e171ed5dc2d7533fd563bbd45a1539b5cd739e4f7dac1e6dd70963ea6bb84260513bdc4774d042ae732c5d92667113afc5693070fb5ff836efb15588e27149ec5fc5260c64b58e615bf4dd567dc4e5f958cbbdd4751f77cc7bb701e351feb1be0189c2e7377827fe2c255726d4b894c6fe486ac93aa7e2f15aef5e1d8879ba788b571304bfdec172b9cc3b659e4ea051caed6f296bcbf64cd96e6856c910984576b3cb14f3a1f2cc96fa7dde71ab1949a0aec34c212d03c029f84e66912d79e17099861766aba9e10f0b5e882d64a6dbed227375b8789f4cc342ec66df1281ccdff75b846592a784a733ab5dafa7)))
(br 116
(pk 8 25 0x5add6ab58beb35369f6362db68f748c84ee96795dd6bf79adeef036cbd9cc6407d5a6d44cd6d8b969dc87724efe82f2b92242b96540b50bc04b9a28f81feb1e3cffe647da6f6730bc5998331ae2ce675cd92d56d7431ee4a1f6fcbfcd42a4a22de77d5f3ff33498ba496e43b73222a1867951179abf9b186f385c732f8f18f89735610cbf336347e795617a2d1e66bb439ccd624dc6bb3998ccaf48846b0cdd344b1cd157958b2e87715c1bc7c450cd5e17688d43bd9a413abe188407e716665e45d885f0a17e571a1ae53a27353cae6bc799855721da7e6b9ace9cd19798cba3f3cab06c38f3eb71a70f38eea74794d455666932bd3e047a485328b108870ee304bb5f90c66cd417d5ad862fa1)
(br 92
(br 158
(pk 7 18 0xe73aa9eae2d55aed44d7cf6bc094bd536cdf45bf7921dcdffa37c6bbf1d6b7bb3335c4b3cdfba78a4e5c578b15d8c5e420df4b713dd268642df958eb09466243b04ff31bf7baa2ab6bcdb09d7169fb3ccc9fba8bfa04abbeae8bf8f90c44030866e9361b8eecc3b4b1ac0aef092e9e63391)
(br 212
(pk 7 24 0x1c7db6b9ee32bb01af3126dc786bde6d90864bcbb6cc40db9f7acb98fb3ccc56823543bdb9e45e6306876250c538499a93e9c7d77a84bf62f61e4821db097dfab04e0bdefae4f31277296491e6b558c8b5d20b4cc85af15a0c58f3cd71)
(pk 9 33 0x57bf623d4e2bc5aed5647890ee8674e691f6e2f1171fbc899886722e8d6f511daee929de6391592d27aa1084dc887af2c40f64819c5b26ee12431ac3b06d0a0507ddf762f15a4526b9db0d67bb5c13aa06ff428b51e6e8e78b5b824f3034297d985560f8b4a5aef506c35af15a4efc2e55d6efdbb32df5cccdbcabadd26329168ace96de4a4fee34643fc21ddeba9ca58671c5a52ae21fe6be61748e722b886e432d52f48998b7338f695a1dc44b12597a5f8490c255177a7c815bb34af41d8a139ac5f99eb8d53321498213305048309e9cbbae48665c51704335881f458d6d7903723ce7eecc3b31bd24597afa0344b55e6b96058ad716a7d3742824cefd76e9008d4b9433b98d520684886425eedf95e2f562560ed3f1dee5c21a26a88e053742bea86ac43b42a4d374f8bd3907779e6818bdd21323362d263273a7d377d74c104a7988526cf031917b35069c74fd159e6cd0921afc392f76632b974dc79ebd9f9223f710c5a08fbb704f12dcd71d8bd7176679f584456543f368f8d5f3678768f2b8e7e619982283beaf77563e1931fd5039d57df17a0dbd4471593886fc817d4fa9d6e96df)))
(br 84
(pk 8 28 0xcd158cb541aab29bb360544e96a94bbf25762bc692d6b5f96be2a11dd952d6244b130cdcca3b683f463668aca4a6a38661b2c5c31995333981bfdb6cd1253197784c6558d33e739efd34cdd09a2c565371192f31a330d76619e1a8a86e404279db374565ebb7ed278d41190699edb06acdc5d2c937e9c04b7e06358b596c367bf6a153ccdc49653510e65fb6e921bb31906c7832e3f54586cd3ead6a66c215ac0dfe8379b2cd7cd1171d3f61af759afe615087af24df5ca9c27af0db2cc4cf7499380db99c855d613dfb0c5319eabe8b464cd19a9d45d6df0cfa432a39737ed86263c12a7c44bf334ce6c1b99b36d529a7eb11937d1151431d6252c9b90c1f19ba544a704cd20cd9be9f1974b5544c686a911e83d1210679b6b57)
(pk 8 23 0x22c06bf4348b5d9a1dba4eb6586a3df4262df8eeb1209210a621168d69612cd14fbd3ed7748cb6c1b922bd2188f9640a7e5310999ae29d5a215cd7eb88ecf35c35661575b3592e971a7064a18340240b9a2db6efcb0953c396eeb193176b5153b7c17208abb54cc936f8d6254eab29a894fd223ed5e925d26cb06c6b0d72a2b3990f5c2ba1a6cdf03b72e4bcd5e20adf06c5559ce8f50bfc5a35bbd0719517129a7dd2a71cf3e2c5129ccdfe2f5febe48654cee7ec1)))))
(br 136
(pk 8 30 0x3a66a711af9f4d951e1719093eb7d9566b5e5747dde2b5f96b6796b8b108eef609e265439c92cfacab5cc74dbfaa19966be62339baff64305d088357ac6a3ca6ef55a633540bbdba6d6570097faef31e7f206f93fb354df9b008feafc0ff792d78bd72e172b84bee98f6b7ca3c721ba3fd60ddaab3075be9ff51d98372e9d72d76ab1acee1766a894d72e8f8e43a39c96db5d1ef9731b6ba43210ed3a5817f6b7b77eabe59223668153e9625f5ac4c23352f8b6dea88a7e798978d19538ce14c910c6667836fa6dc5567d8b47824bc323571a729fbc3379916a7577c8857f041b99264acc0cae171cb347733085cd42b9751bd9522d436b42a9cb5eb837fd98d08a3e63755f31b)
(br 176
(pk 7 15 0x14faa10f57f679b89334dac745acd2052d160ec5b6d0a736bb541a41120dd161df5e2111ad6d53552cdbb9fdacc15feefc6467116a866f30b4bd2239ee29baee7b8db01e4311a704be486fad5168bd8b176777d6788486128b6aaccd5094b7b)
(pk 9 33 0x498262c7d518b218f32f6bd9b923199025e6d78cbd5d63509b34b6d7a71e7566370c23678bc2af549b34089dc02130dd729b03bf74d1f148ba35fa57e32e71620c0274ebbe8071329d7d8421232a48b1118b12f92fb00fe320d3decf98d9d3fb2189fa7778cacc8f53ba5429f8f917d322e6c7cb5ca612516f9e64349d82fa74c44cf5d0dd4de09669a6e774d1b15afd7c8042f16cd53e48218b177ed599874418b1261e2b66ba6d78cbd57e064347f8896e65c8845ed739d37654f9e704c9321da72daad1146c638b3dd8d6fbe430c17b32f4dea39bd6fd1f77967aa11170f8b49b2bd9cc96322f457b633c008445afaa29b8549bf0f8b398194e7bc686b9531a7b17410863e3ddf3998071ceb34fc86e2a11592f8456a45bdf7b54a5869b184adb655892b85c358bc75feab1bb374db54c6f1a4db635cad70f615dec4be62ccce1e9384cdacbf6aba45632c30cb89ab7ef63d99c28463d864f5a859db3622066329bf336bc3375b34754ea247f0b5e9b3ee4bfb8f6438d0b4fb15f6df275f4b5d723e417cf668ea9c269b1098d57337f75c808eb88f0f398bae96dbe573aa3df10d))))))
(br 180
(br 84
(br 122
(br 113
(pk 9 33 0x1433e3215cf39822b2c16e873faccf65c7bc6e50301854268632e7bd6fc271dec414f3ce7427dbbc0ce5943957eef33e78aed618d3cc3f97f98f776629959613b5bf9ba4f2bf292990cd483d64526197cdabda7e889baa1df643710ceb21886279eef33ed65b20830ae2c2e29a9d3fd25090eb261ec857442d394a643190bba72e1c2990cb742fe629874f84653d2d56c86e740cba4ce3ef3ceebb65bad1a51f71ceccbe3aa21b99833c516a70ce1afc7dbbc0d8cdad77ed51b14dec863a1dfa47b2b286edaa657f986f3f2885f0dd760fa8a9393bcc6b583e2d1c8cd3f095dfd00fa3b6033e998e86665b60ccc8a856f37df2d6e626b1ab4866409c8b595a58c42195fa8b59f69fb100ccccb39d53690fb0dba56b873b33b32dbe8e576cb2f84996c40d6b43b0c87d63f)
(pk 8 26 0x5a596bb2919e7a7eda57ce9d8f61b766a34436bd074ff115863123f2eca4e997126f62ee96d83bebd3e267f9fe637b0fdd68f875fe667fb1a3339a9f6b1e7b65d87f7bbf43acfa10e8dc9b35a31e6cee4ddad1a465f3d953dbbc5d9de95084dd6330fd4c393f9dae881f7f48147d3ec356a75c4860fd48679eb13ad4c26db5174812a2ef55b6c7e534dc66fe6ecd876b1dc372f84d29fa435129a0e151d4dba48c9f2d663322d749cca6ef13ff4e61a32c8ce8727574a908f6c7d29b19358a2d4dc0aef1d8f877f98e686398350837a30ea7))
(br 117
(br 116
(pk 8 31 0x6bf0ccd675ad7fe05e9f280b51a99db5009df5dc98660f018d607cd329fbcc3019ace683a1863330d08dde8739c78ffa73fe79f36d5e37f9efb8e05095b2bf6da2298ce678d24a77985f838d6459fc9647f790ca745e506b1dc92b5b28698b8fe3ceefb6ad92ff5ab7ed2f3681a065b39afdde798c3cbcad4ff9fc40bdc996fd3f11ab53bd1f0f8122ce87f035f82ffe2321834b65609a2e5e79a0e3f8e96fe81ac1d6afa61978c40bbcc637e3a0d2fd26839597efa3a875b0777d2f9286bb786befa783fd390c1a619d1cc77ac83b3846a9c2363c888b9984682f6b4b047d6631d7b30c773157)
(br 100
(pk 8 25 0x3fdcc0a4d5f9766575930345e784f34c0dc794efb339b695d7e662cd94ebd40333b1040c5a4d7e6756bbc59b885db50c53b3c277b94f165999a8dee2bf0f9ed2fdc50c272b0bf0f1f36a3e06bf095de1721b88ac75ea1a118473f311e729f02ff5fed8cb6b4b1062ce647e4c1a3aef034637e1ac761c610cd676b1271f43eb06b18efc1a03330cf330360cbee22b65a1e9c2fc1dde36d0ce20d6ddf8cdde8b731cc9a65cdbe9d02f4e8b158e94eb4631f7349c9fe0d0d72606bf3dd0e2b169cae2ef0d496a7435fa8ecf2a58b4b2ed05d16864fc0d7e5f9f62bdbd5)
(pk 9 35 0x6deb45855b279a0e9fad6ad5fe208b9ada3a4ccb725c9fdc4ca2617d39b7bcbf0d2d9b52324c415a5aa61e8639e51ce9d162d213b93c9956c5a434d69ff3cbf2e4ff6f2d63ffd18c178b87db9dca9c6b11ab5db36c86ae30d5c2f75a74618be9dd6271793b7181ec0924f71f6c311a0f917b20da8d19f2601604976c84cb63ee9c3fb2a463556415cb3333d9ccf4b3292e3f8d4b6cb733accb067311b2df83307fd32f11aab102e788fbc04e9c0fcf715c818686a734dc0f778e74f0e01a6ec624dcb641a70e179fc6a7b99ce6acb2d81430bd7e730306d469e64911a9f6c65fd1fc86353a659cc743b7e4b17e879521cfeae0bdb8c0f0e35392e83d6c09cca752ac8e49317c399fde21f111633cf3f8eb6d6f35c78c3576d9b68b3f90ec62bc1c06fe679da5fa5c66547443731fc0c9f8fe8390c54bccaf1cca439d7990d217e0526e39ed94260f9d438c02bb6596dfe6b20e136d0d2b)))
(br 127
(br 113
(pk 8 34 0xbeef3f47ccb0dc46a27634bb86a7ce63e63f0ea590f16ef0cad98bd999c6b16fa59d8cc7f19579db1e70f38fca4c8319715972d6875707e322d8af0ecb3f3ce790bf429299c5f811072f8e4d1f0c83830132997141e178b83e628c8558d4dcf2678c9dc8b06653a6af49774586a846b33ed632fb606b386ec1d77de1c8eedb5dbb35c8666e4fc5d9e1fb9ebc17e7e675bca446eb4107db2cf19b6adf6bb00bd8cf275d969178ad561717a674f80696f173ccd3f438ae8b06a1cc8e8d6e96d8e7940dca65e45dadc50e19ca3592db65a475d2f396f17a1d62a1650be04b7809a39af0972b5b65c4463950b7d8be0d6d9ed05762b749e703d6f198e6a7e513)
(br 100
(pk 0 0 0x0)
(br 97
(pk 0 0 0x0)
(br 104
(pk 5 19 0x354ee5b1f6888c4c713b2abe6733f9e6eb4f85d1a4eb9e39)
(br 86
(pk 3 3 0x875add233)
(br 182
(pk 2 1 0x1f687)
(br 116
(br 109
(pk 7 18 0xb309f3cfeb7a3e2cc567759ee9f315a28e40986473ce4c0247dbc073edb1a9988b4d1fcb3c09861fe2267321fc8bcf6d8698106f482a670be662b52697ed632e9a275a1ce8f70c75d8fe662325e785db60d0bfb23a8774bd8461dc3ee9ac41a674f92d0eeb31)
(pk 9 28 0x77ba4f3a981e323a1b9ee19064cd2e3df2b1bc9663778fe3a27371eb461753cbeda7c06cb9780fa7819dba23aeb19b0d966a06aaede03c5317ff0febb3a919d62f8d51f073bc63328f74b5a2318b0c742ecb0e033f89e2c7bb94f9cc4dad4b487ce32cecce3564ec3f9f6633dc0a269c98d6c997bfca6825a4ce589974d3e499f62d8680fbda348551f24c38d4f3aa22cecb3c303e7dfe7126ef91ca763ec4dc335926ff29a9e9f2dbcc0d0be4cf78f3315aaee3261bba5b47cad4be8f3ff7b892c06ad85c96bbb89cdea0549bbd768beb438c531a2cc867fc0a353099722e89863722e4cf709dccc330a9e93330cad25f3a6865ccd171f0472f984962cf8a220fbd5d6933dc9b623cc9a68b2d9691dc9d9c2d293c68bd76327e74d259e6177bb587be1298dd661273ccc3c0a599697113714fb916bb8681df1a9a8384a79a9e750e335b425e93f9f315ee459ac712fb9e5cf0fe79c0dc34fc2f3b89b7661dbce36b289581e3543ba475fe7fe5d9))
(pk 5 17 0x47d8639dd8f98bd9533b6dd60174ab31ea78eeda85d6b))))))))
(br 167
(pk 8 30 0xbf0b859c5be999f4be3108de678ff5bd479919029f8f6771e6578708fbdd274f138a8ddceb61c1c2fb9f08563f0a1eb06dc7ec94fa7208e3d48cf41d4dfe314953f5f8e75e47ea88f70cd9d19d9ed78cdd2fabf509cd9456e22604c638fc3a7c431918b98b41f149dc4316f0962d7d5a28a1c58219cd8cae2d1f6ab61c641f1dc3615b2c9fe539031449f52cab7beb3c83f13dc7daf389dcfe5dd94cbd683918a5867475a18fc0bc1fa41fb2994eea856570ae1ce7b615f84466789dad09adea386ad4659541c720dba5770ca91d494e667b44fb0ccebf0722faf21e7e03feb8768a54c26ff3aa3c637bb9)
(pk 9 28 0x1cebd9e21c1fbb0c0f430a62f070fc7db283edab5bb56b02fa0ed6795e3e21d8a6e0f8c6fd266d3d4fb8b9971d31dfe64cf7b369992568ce4d8f7457ee92b49b2dc30ebb07c0fa5879f098c96734ddac17b3d09c36f02a650b8e60ed9da9365a7faf19c9ac6bac1f29aed6f1483e3943369fdaf509b66c577b9fd8d18bac86e95083e53119ee177fafd945494721bfdcc363318c87db7211a5ef6b7bbc7f651ac96b9571afcf3b2a7341c2e3950b5eea14ed1ad266d2f19a09ee730a90f94a6b792d447bd7a85d29b2d144afb4ce635d8c30ff581b430ff723dd37853e1c6f62fc36b58cdaa156cd270dc871a4e9d886961b944e433e94d97e5b259c25e1757ab141db8d3e1c66121a4d96394de5173b75ea1cf0ae276eaacbb32824b4d315a4cdb94468c4daa6175c8fc6d62a914834dcb6bf49b84ec583dc7997bd9cd9ecb7f98d1b6be2d070bf2a445390dd4243cd8723f18c659541c72a143b153e733a86e9b19b8b3fd1d6aeef25afd7682b9134ad95d2331ac4c31ad557a6579bbd4f1add3d670959c3f4a27f3852d957b0dc72039b6bdc48b3ab98f)))))
(br 122
(br 106
(pk 8 27 0x3fd77f438e36d9a3404ffdeae98daef891b0667ed2fe66d01219483d79ba4e92d0378d9fc9fca064311b157583e0674a18b48ddacf37fa58a794c6d956b57601c0f3b9a9feca91c29e6556bf13b2ad69297e3b91c0c5a6a36dde3f9add877525ae6c35436381ff2ec55a9d39e795dc6c56931d31bcb3caecd2b7adfddfeb58b4d48de568043506fe61aa6d0c71157f715da60f9c6d6982a01d3e65c7da2c0f637b6afba655a804377f3237b498dffdcee65ec88f0ebdd1d60f4d5766d9b62bf40c0fdffe362db11e606918d1b7f8e83f1f5acc7e383724ecf23929e1b94ca636da47a06fe6430098f5905ac75a6fa838fe79af749aecdfe35a20b4d4863921f3dc756536ff347a34238e3b86bf45aca20e1f1bb1c01b5847b4c9abdd3cd0ea117)
(pk 9 27 0x79fa49d85c2653619d57ba79d3f07f12e953f3cc24332ca54253169d5fe6a6b766935bb8c329a83426fb9e4329d70b5fe1253710b8f325fd3e9fc7b8f94eff6e329b8e18eb6dd832decfbbcdeaa7711fd5fcf6c85c741a437fe28e3fe7ddabdd6c94d25098498fc7148b5fe354fcd7219b56c94a2d86cf3abfed6f6fb443cea7b8fa385b45b6dabfc6dd1e8d4fdb229cd72a1715195c3516d80427367119ed70d8a88e6be553ccba3e7a0e1c60646d4f59b69cff2b1d08e438235c5bd7267d538e8adf9c2a46843bb6dda9b5770d275ec9f42fc71fd3e835aeb5b7435173082a866048d5394f9e1dc4cb59f7adae06a779e36238072cd1c03447535b945a9b36fe8e94a0e4d3e8b9a3d11475c04b15f9ac7cd7676fa137fad303ac8cb2367f1d26aece3d65b2b4ceaa3f5b518db6acba72a6c9ddfcc24a3ae43929b531806861c18ed665d1abb32e2feb9a48665d4ed76d5b26dcf03d45698046e7d3fdae01411abbd7e3d21badb594963abb4d84f1c3739))
(br 117
(br 116
(pk 8 22 0x6b03ff3199f165ad84c35fcd91756932fc35b65dc6b9467f58d59496db15c78668f31b2afccabf4b09456db7b8f39d2fefd9e17064b77814f70d4e8fe9303c6b5c996f68621875d6af070869ac08d56b67a4db6bf134eb8e35b2cfc0663538c41a7f9fcb7c49f9ec1abd95f63538373d6283b8e8733d0c7ba355949569d3cca01da27e838c42eaff43d714590c439b2da4c35df8c7f4f3479b76c2b53c1ceb1ee5018680cb60d3a1cb924397eb68e42f1ccf8f5a6436d3329e623f)
(br 100
(pk 7 18 0x6b5f8e8f471430d7b5165f9e886ae6579994eb4eef659d6fcd982576d50703d6f779d2fd4fea2a49a49770d19e42d3cf69b79b8e47a6d5c077eda2cedccc71e3ef526a3c7a3117d947d8699c9fe5b0e310efd9da4c0c8f3357a6513afdc5de9379addea6e99437ac26e577b022f98796d2649abb6c61006c62d6e4301df81779b6b8e676b)
(pk 9 32 0x290940d6b2d6ca6b35cfe572e534ff2b32b36838e9e69347ccc96ef6d90caf6ddc57e0d15bac67ffbad0a0c03f9e7f035fb6d6eeb069887f3cd1f5235916b4d6e07a8d0692e7b8cc9b8ad0c6adb0bbdb8e004330772ca0d28d00d386bfeb718e56eb10f7199e6b3280ccf8ed681b0fae3cea70b9e5817f8b9cf63d934703580546845c303c51bcffae68ffe2fe790fb486b65c8b574935c5743008349ae27968e9b4dc92873dcec79fe431ef9df7fab50a9e79474c33f8d4cabcb8e9b3d21a4eae3a7e06795f39347768e65a715ae5bb4d9fe0acd958ea744db98d88632d1bf3c2edb5d9ef686b9fd94c61fce874c50727ea373db30e5251b9603d8ee233fa26cea8d91bb915eecf30ecb10d8e32d8e0232c054b88a76d64437d1d1ac66fe6c37f8d447e3cc765a367b1d1acc23dd75adc5b5929368f7fb6b3cf633658d6de47c9287fd7429357f724b39)))
(br 127
(pk 9 30 0x9265130ee2e3933e3c8fb7a84a36b249d9e703c35ff23e6e1add8651eff46d37010d60ff21ad16186aa451a679a8ec785d45b4479ab6c66ff1e99ebb1eb29e76589c65b5fec7f93e71bccaed463be6b218e6adab2a4a47868eab2cbc318e4907d6b653beacae5ea723ad0aad2417ca1c6b4c4e0d6b463a98c765c83e1b1bdb565bd50ea13cba61df69d4041a9ea3e7924cc8be92ab277ceab91c94d867cb085e3647a9d718413191a8f58677cea53aed90bb699f0e4d0cc6d5c00ebb6bfc770b99e6af63fcf71365e265b68c41a8fb646b5bd56ff6550b3e7e679843f8f692866931eb59d49f4b7a8ebad3fee4d47c8b9e9ae7fe7c3a2c35b791f21c5d5c53e3ce834331ee505d1effd930c6a2bbdaded1c178777834767e1a9ed6f43b3d8ad9da0c69288e6a0141c2e8f92e3cb4e1c336b24a2a00a1eb21ec04c65ced5d98bebb9f802bbff3fe8688ff068f73d074fcef8eecbc784190a9ee8388380a9eeb331acff77d1693650d58ac24ffbdc48398c674784878f1d20e1a3f)
(br 98
(pk 7 20 0x863f8279eae0784ec3f0085cc3d7cf1e681298eb8efa870fdb21998c577e0073c862b605b253135c99f9ecbd75fbeab2396c96965413b14d87ee15730e0e1a51aa5c4cf0ce6d9525a1c2dd74940d4310e8bbc17632b84d76e3f235)
(br 167
(pk 8 28 0x1ae2c7eebafee4866300b65ecf2b78cb572ffeed35d1f9335dfe9f3ae51d73cfa75c4d77d74a8f587e0bcdc39370715ccc720f97ea1159f75c024310a3372daeb21f5c1f5bcd719d135fa45cc321a699d5eaefcf289d3ef110fd692b5d6f678eb8c1f84d7017436bb71a7d7e9b6d61f698ea124ec663916bfcf60fb659ee2faa40b9250c9baf4623311c93b32afa0d8becf6c84cb4ba5de5fb0d1a71ca56f46c3f766ef51248089feb205e66bc94eb838ca8bb2c13c7df5debb9e836d1d1b1d8771f9)
(br 88
(pk 3 2 0xf787c201)
(br 77
(pk 7 27 0x66db3da8abbe8c4c63f1fc6b1effc746a21a98ae5a15cd89651b9d7e1387aca5257f72d79541c262e785f59eb91dc7f3c93b65fea35375d93662a8a6ed95bdfebbe1177f74f96bd72ec27f4f42bf0a0ed701065729b3dbf2b50be510d4857b62935384ec388729d75643f25b65361b9270c72b7)
(br 72
(pk 6 20 0xa3f22fd8cca8dc38d4fbb97686bf54887726d4fe4d96bfc6d54eb82e6619f083f8bdbddebb098d1febfdec57bd63311ce4f443edc3)
(br 82
(pk 6 24 0x87578d925945aad56f3c85787da709273ce13cd2ceb1b8921957b907e56a92888d6fba022970eb84c0fe1ed30f43fca98eb717385ec35e2293dd1)
(br 100
(pk 7 27 0x9b3845d0eeb19ba56b711d9b5bd26793d6c8b5fe30fd28d293d8e310f023dcfcfa6229ced6e05a2e83a1e6e88b58b59e62e96e3b02af8e556a1d1f26fac0d9998d72e2a27a7c8ad485bb23a31060f6fd450703dadb)
(pk 9 34 0x14817e15700854f7679c345feca84ca63932e6d077c9242d2151906d597f8fe1d3e1329f071f4afd5d569f31f175c985c45aeec17176f6efd7877c98ff4930f99ecd5375f80516e3d67d439d0235ef851130999ae3ffef0e8e43dbc43cff3c7744c498698bab94d373ded68b4fba4c2b7aad5f67aad47c17eb36df87be171ccc31dc22e9619dc9f3b26789b88e8311bca05d5f85f270846bd998e86a7f07189b4731f023fd24e4010b8f63524ab2393331c5b4406496d6556f7d46c8dc3a7c6a2b6574cd8774d9763ba46e6df2536e326e8d1d5caba3e7951876cb3c66564e4ab1318e7bc0812fafe45c6615ca21e6cc66eb5a0103d763b9e5b2ab779eeca4b711d17a6394d8177d0c35134de5df2866bdf94fcafa7cbba1a8eeac9d0d6d70e4b5c937c43539009c46ac7199edfecf6c9f34549e9c71d99a8923ccd4a677c2a3fb8e70a58bb567e5b8dfea34ef94c2a8898e131c61afd093c344493946c5c75c5a389be2a4490cc93c2fce239df434fcf47dd77f8054f3bf725f))))))))))))
(br 90
(br 192
(br 158
(pk 8 27 0x22c74898d56f7099ef6a26bff83384b4e9facd3d35ee66be6c16b3cf4e1a71ad112cc9ac653f12e829c5f0ba5fb1e7b57607a458d3cce656b450eba7512d6cad76d03ba4274e53eb9fbfa2def116e97143bea6f5faa6d9eb9f7e6d520e7b54b850ca73e9749a7ff78d6ab5d8adb54fe16d90d596059ab76b94890866d8b8747c2b1356aa2532585c13f56ed733daef65e00deead4ee26e984ba9b458d62d7f949b4484bcf6befc39ed6bc265b0aa2cf748a4d8cd7bcc43db134f6731594fd14cdbc4e20a7da784a9b8b4a48b31c180e8b6a6bc0463933dd4e7ef35d25da4fbcfaf649beeb8db877e05d4bfceafad712913d0f49a12e2db218f7f542ff2fc9)
(br 154
(pk 8 22 0xbc5faafa915c917b48f130b8b6fcbbd78f7aea71cc593b898d62f65676854d5eb668bd031e859af1aaf616bbaec5ae20557e4cda9a1edb966e902c16c66afed3e059ef0c5b16e26d4d678c7af0314f4b5cd7808878f9e8d509872bc727baf87b364e3269ee3c347b2fcf4bf0b4791faefa1e97aecc8cf3d9ea4cb36ab4714c584c24960914974a6a2d784f563cd76bd8e6d6be6d075099e63fd87bd526dd46a6aa9b5cd512daacac59a9b8185a180f9f75ed42157eccd3bae4251846754130e3d437d5bc1)
(br 134
(pk 5 20 0xd732c322d4784f50d4e130917a84baff7d26a3cf374b35b6d5)
(br 172
(pk 8 28 0x30d476aedfecd2bfaf8731cbb3935e9c6d263cb74a4d052274d107b5c813cc976ca0e9fa45fe0dafcbe0d7a8599b6f29f3c871c89159876d0dc7261abe1baedaf1cd167bd424cd63e4830f6a1aed4f0e130945abd5fade7566bfc5a4b334569374b0c1a1357a1640fec633cca5070b8cb3c5fa3ea214d1633a805de8641cf0948886270eb7b5eff168a85bcc7c76bda39e6c3197a216915db3d92f605816375bca2cf0d748b7844336917ea76b5d9e05fa9b61c9b13669af7746d2176f1553b841ab73d8e4ee510bf36e6e8e2a172d232730afaceb1ba442dfe2d2f7d)
(pk 8 28 0x75a3d2d740d5f0bbf6be73cd5eb25af2bd779a3b81b0e4d635aa321dcfdeba1c18d7557b5377aa6db56c93548bcd7f19af073f6ea47aadaa754daed22a3596cf14fedc741d4f6b8926eeb41dde6385e728f0b05e9fb3d775e09e1430af368af555f4326e656f10cbd1efae1826da704a9cbbda9b6b9d3fa4897c2f6bd4c4585b245fa2086badd26c384732dafc6abe9b8bd193742e59bfd22d709668ba72c7355fb8f28a3c1a32af33446bfcc6bb605253aa3e0d92d445de1e9c5fe1db1b60f90209677db1c94b8abe47a1b3d5ffb5f8e5daf22c3910707d86d743258c3aadb2b030e7bd9a6bc0f9cc99a397c2cd7bb38e4b17b1e6bfe8d1e3c7225ec02ce50c66083b81f235efd6dc2ae9)))))
(br 154
(pk 9 25 0x6d0fd362343711bf6639b70c4de797d04888bd9e88aa2826d1faa3bf70e6d4b00e0eebb5aa23503cc75bc96fdc94da7b05e1d8c3901eb8bc6b81137178fc3d87fa24a7a6387f7607baf51417d31aec5f0e263697b35e5eb7a898c0392cc7a705daefdba41f413daedd41f8bcf741d223925b0275494f6d7f5018f43f5477ec9663b0d2548be9c73d076c89a5e6b80995ed4ea47b2ee9e3c259d1fd957e2cc462378e5cc70238d0eff717a2cf290c59a680d4d2ccb6c69251b31e3efdf580b041d5ec7e7223437208f718f28fcb374d6e272d9ae1a2ddf8c27fd535dfb26dc8acd2e22a827985c9281ccbd54fd767a5d9ae444bc3f41d9f1b35fee88d07b763749b293fa8e1a82ab947c072186efba1da8ebf63472ed71fcbe17eb24935573045dc6d46ffd847870e1fc3f8e5dec3e3ec398e7b9289)
(br 160
(pk 8 29 0x9fdb6d86915150b1aaf00e2388d3da4a209c88d492084a36c724baf327473d48febcf4811345e8eec6d04a54e7b5ba58094b26ad36d818bc81565255cba855688d68ed7e4b0c7bfdd1e13724f64b205a397c7b2303ed9e96fee9fa44e62fd1daf4db5d8d2bc54f31edaef517b6a361f01f3cc8c7bc23eea669023b4bf3807710f9c1b74c4792b0c29b1716bf473d6f9c0d9359adad1c4d352f9f0cbd02e9a5b6122774da3af9c03ea852d58d9ae527a6d2f00f11012b6363a9ec4525c909c7516d5248fb204115887a47324bd00e2d06c2a73a8e1d4f8a737619a39cb80f01dfe8393f7ceaf03415c97d6d95e93b4c5a67aa8e2d3989a1bc69fb7d2917d428fad348a8bd4912f8209e187)
(br 116
(pk 6 23 0x1949b721ba3e258aa1dde0ffa5aea267bd887253d1727b04157ae1ba60f72bcc68e254ec3495b4f79ab7827e803ed83e8f)
(pk 9 29 0x12b3111eb1fb54741fa9087aa326b08f347bbe7b764ba5948b4d1348b497b0e2e5d69aad17c3bd42a0f88d72fd9624d799b6e91d2183037a65470fc377aae511521cadd2c120dd53260ec33dc6c6dacd86cd41c21ea8344717a155f3a3e59ae5af1f83fdac9119e6c73251624c7d0ea707e2a0f9ed72e93eed58201baf2595fe3931c873d51b03759d7af779e793ae6be3e438a886218e75e2e46d36fd9a8c728a5a935ecfa7177af1a9488deaf6b78723f04bca3f3997673bac0f3aa78343707ef333e1daeb7bbc490e12ef3d8272b8dc81aca1351c10d24cbafd75ca9dfe3cc7ee2a2b710cc978658fc72eb3cc4ad331d4e77ca6bb53cf6b95bd6213511690fafcd0041529061263009e5b229cf04d3ce6d7249b252a6318bcdbbd0daf3ccd50d5c8f5148fd698c7c96bc0def43322ef56a38616784ba38bc9a9f9025478718d3a4d29d521c46277993fb947cd717ebf28a4c6e49685ac90b4bf9a259975ef512cb59ad1c4679bded003bf31a6ec552bb656bcf3ed17807af7a8bcc7d73a7fc5a6bdd4720bce5ecd7ef32d3ade7fe685e24972527e611d1a90e24f6130c63a394fd7ee6a1b98435b4cb48354684a8e49b75ef57177fd3d)))))
(pk 0 0 0x0))))))))),
(br 186
(br 136
(br 154
(pk 7 23 0x6608c9e852ccceeb43df310e81f6fa824be9104bac2e564f4884accc74959da1bff6a368e166bb9d81d3eb4c0ae274efe0b88cdd6b97cb4fd5542f8261dc462bfc119cbfc148cd861b9f5c471917c3b0b9afd6cf02b6456e2878f)
(br 119
(pk 7 23 0x57affeabe6a1913a80d2fce7c918a329f9338051177c0e0d8be5fc5ca3d76d3d4a36be4afe5706c5f15fbe09239e15dedb448a3c93316fac41da4210a8dd667c3c790e52cfa07036a557bbceb3d1b61cc8658a5f23ccc1beb94bea10397e1c761259)
(pk 9 30 0x2321c910cc18c0f2337ed0b97f27ba6a33ab5dd664dd0194391dd6da792060702b657f5bca72c8406e5f66ac5d2eaaa5382fbae1c87855ff6876d751a8c98c305ddf74f6e48ef8c2ea1b35c27d4ef19a945b3aa2d751884a729750b666fe0d95ef58224937849cec947d470e6cc1b629556f29f0e4bbcb9b48e653ec53666102a85b2a306e894ca4af0c099870ed04a446238cdb5934ed70cd8b8bd4b226f67a85b8c2eeb05c9e0d993d8763a8977a8cda53d25378fe1da8d426177d3ed91df1e44a8c1b6cb2432aaa34e5794817753d96d47ae531d5441b2bcdd4f9ec3b51b64a677ca485ea4e75b0ca34e278767b518a79977caf108ebaeb785952f51d4366d3be24a6cdab7c827094129d39580d92334106cd9ba45773815de5b119559a5378d8aa2f90a537e8e13efe8721db205294de2423ac52479c9227a8fc8abe329d39a3b3446535162836421e84f65be6fe0d97da8caa21758b3affe145ce323acf4de492b9983aae42e2cd15be5d6878f)))
(br 122
(br 169
(pk 9 29 0xfbe1c90ff1b7a21187a4a1dfb5fc21129bc1247cdede937d1926aa279b52474eda264a328a9a33f23d08e49a70f4b619a4c840f95e5b0ad099df7129be5817df0606ca2e76579ba679f15455870c4f483ea51fdf16d0d279a28437f4d15e11c2b21a35fc927908f456d3ef9987a2111bd04489aeea7caae7024e98347a4c84c8e92f45682c6bd5f2c0a8a9728c920e407d1c3b5a49cb40e5186c4905a843851c1d9fb03e8f4704f49333a77f07a7ef92983e6e8718cd5a9b3191581a4afd8a692d711d14a343884671e79730f7807b03462b5fc924bc12a803238bd3c955278d15a8a833fe3fa1970e1097c61e92790aefeef347828ffac353ec9467d096051e05a7b5ca6c317743d2a936b03ad01e26bfa8a51aa82426a2c0e17c0dfdd9ca3c94b94fa3b519f3379df3e4113669f4191b7d2f90689e31854e4452c146c21a3156927e6449fcbb26511d4aa27a3e89a8949f3771f32b13ff2deb2a1c3b29a880d4893de03210cff603fa41c6fda7791107899b03b795fbb6a6ebbc43cf9460f7792ecbaede93f379ae7a2da487afbb203e8a29842496d5b72c19ae3c94c3b03db3629e6b0c4f2d)
(br 160
(pk 8 34 0xfa7df5134fd669a149a2cd2051db2e277d4ec8e7cc6c02a55dd9e12888af531271a24c13e46e6539701a93d77a722be073eb3f4735e8a40a3c42cf8ad7727c0d87c4e73fcaf05091b339f5d0406ca036b95fe32daacef8adc64c4f832bc5ea8a122d02a0b7acdab51e6dc0e093229a8a127b0e512c53ffe93195149e1f4f41a7dbd0289e2d007681edb0f3fd03ca5b2ca8fff098034e6d8cd10acb68f6dcd9eb4a00c111152266f3c647aadae277f86f3ebb8150424beb689fe326993fd0247bed14038f9b37a5a1b36774f6b59a9b16bbe415b14dbd41888f18b46ea2d293f4e6636c393fb60d9266681cdd6d4870136a050465cde61118dd951ec33e8923646e1d48237f84fd4da3f4721)
(br 166
(pk 9 30 0x9a8c25864dd14992547bc606d926b2a92c7ada0cd9341127dce050326c5a654ff93f62dda235864d9e8494f2784f77c423706e29c784c241bedcb12548a7c9b3d6188d3648442991689ed9beeb2a3727ffce5c9123c6e3dcd7d369fe5109f8c5b2d488b7367d8f019eb648541ef0f72bf216a9b0c24426d7ce690a4f491968f4162d5fcc499329a22cd214f54621437a948e67205ec78ccef416be9bb96039f1a7abbe59df0dccedd1bbbd55b34ab69a44cd9b08eb4d0a678f2685923ed3cad01a7c5a8f06cab038e778c4fda6dd54726c980de357742934dde996c5f7de4fc1f532a78fa653ddf6ba22ef108e76eb640475d4ce9969b56c49de8420c85489e9ff9b7f0cbfc796367c23828193ee70b27a91a28f52abf65313c0ff78f4837f108cff9df0dc67fcb6525263deda7)
(br 172
(pk 9 26 0x1e34458d6f59a0db7d94a6c437cf95ac4ab497a724534bfd58dd15827ecd8ad56670449a472fce27b7da6fa321e9cf5bf86e7d4fd1607245f54eaa1583e0a7d53bbe658bf9581927eb5d9e9b2d1904f038ad56614f814f9a2e5194ab0e2b0dd62329b16b7d909b65fd544d6e94dde3dd4de4bb1a4d205338c4c2fba8db0d4a212f8cbab458959feab6e9037f0ca6c497fca7ffa85677d36cac88ddf93d4ff7d0196c44fb9ebb64d2313394486071ea857148b3486c699d03a88b41a6f65531eb5680da484b5f6c9a8739048cd3b06f86438fdfc847f54e1b8cafdd95b70381453378b525684bf3b3c4fa31221c91b5e07a2a948e6b90e5143ef38ad773e4367ccde1854edd06c65021ba1f139ee8652e2076440a8a622a895a38a230e9a46ea6f19239b4fb454ede8494be49a32a2d07d51c25bb46854dfa90ef1aee0da6f17d7ee3111e956259)
(br 175
(pk 8 23 0x8fa3fa53cd9e7ada8c2cad3521b1c8041f6783c520ca288185a50373ff211a899c8129278fafff939d54748168a94aa51cf1446e1b5175ca539dec5173a7f2a77c51e769f8183ec5ab2a77d3e5a155228f46e17bc43fd2a9099d8905bf37f03e03c1f4dfe353b28aa84a9407f78aaa5778b386438248e4224a943625c1230f5b25c1f32c840c8e5f6552159c7b034d126082545f73c65ba516c7616e0f7abc42834d3413f6437f269cfed02cc38ed45f29bd46012a884551568b6be44f21c85fea455bfd38877ed040a1f47a8df2278939e29d716bbc0f895fd3fbd)
(br 241
(pk 8 27 0x4dfd03d4e43c4f23f3ca2a6d94de42fc85f2d0ad620ca703cd03f03a48238845a9293e991e222af40eca83b0f8bfb65253d69ebde6550b4618a14af07ddea37ecb242b389357a6834e942694cf6fdfcb6a5277e3449063cecfa28f09d9ac6968a49a1f11a6d21d1c5211e7a8d449b3ce7216ec90b1e211499a5b3780fc7d28274e371fe2cb2a2157ba68555a45ae937e70dd95542bdeb360513b3c55247d7fc8dfd18bf39b2fa2be9aace227444b49b3558b4b248bd8574a6341f02beba6ab13a94bd0b30a7a837f98f2164c81c9b948f36d3b3fe9c5afa55b66167882eab588336e69b5970c2d04adfad72123c399efa74f8818adaf45)
(pk 8 28 0x20a07678bd06d5694ba6b13897dac556836db30a0be91c5191cda373913dea7d5521e3d37d3b16bc6888c57ee6e9460a67714378bd42ba6077f51e4251e8e127666f0561f559ba73ba607fd5e344419b6b155893260da4586ca4d4780e6ead03e23c0e0e43f4a26974d37f78a353b7789e86f57eb424fac7c7da311bfada9bd9e8f3ce0dae07db778a689b7ee3108f4a15ed85bde3d4b414019848f46056d16a3e2f49288885b66cfaa95deaf32a3d26cf29be4a34d07c3826abffd56e993486ed76549aae35f9c7d3664906ce7c6893c6cdea52a88cc693daf45)))))))
(br 115
(br 227
(br 96
(pk 8 23 0xeb1d394d8f21b0ce9dfe678730efb944d9da29964453ddc273d10f7757867ac5786c2cf7c0e2148e12ff61bae3c23b71981d9dbbd26c551528362395e514ccbe65916adca2c787c529b1909ef4439eaef1f07a5266de836578a424e9469433935ba9fd4390698f42d2cba6e14999bd8ae520506d8a3a230b2ff57addf28f21e331b8df2a30ffb5523c24a50eca425a607d448591118b42d7b39067777e707e3c913397a1099d54bb9773a0ffa847271344f038cbbd4bed231f103ef40cbbb9d0a43c42fa2d2ee756e7adf)
(br 118
(pk 6 16 0xad4e80a88171a918fd2ca9b0e5e4b9231fb8f1db6c32f44f7b45cab948031e6fef4a33f15d1fc21241c8ed428747dcbf62536a2dae160447f48f2d)
(br 173
(pk 7 22 0xcf1d07fd6342ae78280a25560239ff7c33b8c3a9a7d15a43d4e605f51ea7ab5573eb08743bf487ac50acf75014cfdbb5022f9091d30f63fe6d7d21e12750667bfd865a303723e83ded1f2a9fe87b0dbd2e5d56e19a73fc817a90f051d08e5a7a1baf77f0c9720f1bac202a1e0621fbd748ae743a5a5ced33)
(br 195
(pk 7 27 0xb96528c3876debe9ec624911cca8a514151f5fca2b75ea3eddce9860c1dc361065f211ff154b3114740e8f8568c4dd1f6935b986c4612947557aca297f8507cc2f52ee0dd2de8eb7cc33cb992d0cba59ebf8ae0a4bb68b49b25ce8664ccc2d5bed9727d8711c5aeb0e32a83ecec564cd16d9ba0b8321ffd451569426616f5ea59)
(br 52
(pk 8 24 0x87db94aea2f51663d555590edf7c9bdcf32bd84e32ea103f9c4cc6f46db6e1517e81f5787aabeb2c423837c7972b155ba594c34a748ebab584e8c2166ad933acb46527168c5b77f09732ced72c6a94fb81bd56bf8df3318b284cbf74d2ee4b9ebac5dcc897193d0cdb864cdd219cec23bee1e8ad0cd587c23a4c61caeb25c4d3274653f8cdd65b8b32f4cb9d99caf5fb990cdfcc69d0fe9a19fc82d3b0cbf624261cbca895db71e23ddd749e68a045512782edd1724fda8724ba3c2b5541394534237d976872a2fd285733f21f7a3f6eaf6479690e557a8378f16be996ddd39e0dd72daa7ecaa77ab7a43b6b7a7a5516964559911dd2513af563545199f6ffc311)
(pk 8 23 0x5285280bd991d629be05514aa11f0ca5f526b1a759690a7df55dc9a6eac556afe0f8f7d20d937f2c327f945a13bd446b15211d7f2fbacf4cadb07d8158b0d7f313acf9b93a9fffb4db29d6339e30cc9ee3c3326515be309d3acb4038575b6c76feb32e4b932caf92bc339e198f2a87a26199303e5a5932d29547b120f8b55906e3c5237067ff8647faa8a0767ee178f871d3456e1353a8acada55169ece47bfa65478e4760bbad450e738b76a7a91f0e6fef4cb3f0c9b4c78f73c2161d4e658a8f2a8cd452c8e906db198e9843a113ae940fdb80b8d7aa8bc2193f38325c4084487316d8149a01c392e0d954f416503d606d4edb366eb26abcdbb10f5f9cd9faa8a11d95be93022eb13b6c4baab2dfc792b9d1ea757f2df1845))))))
(br 234
(br 166
(pk 8 23 0x12248a872ade9957b7d1ed7f2794252370564cc449adc6ab509beffb9397a8aacfa29fe7d278e5bd0e4e8f634c5a9b67a84377aa8bde77a9d95e327537f0c77fd3cb7aa70b8ffef6d329b0dc5bf25162fc9724eef1d26fd05eac26bd93c4da72459fb8c1cf0baab27acd949f3bd0e4b47b6f8dfc33e46ea2a98721c8498e1cfd51a0146dd99bb7237d45eca3fb3ef0a6d7f4fc372ab0c846f9eccb7d0d339410e86eaf3d4b2164f7fdca7cf0ccd8dd14fe644c6f08723d25dfe9b164648d2b26fbd4392ca1bcb4ff395e598364b570e18df210e68a47e95d655a3)
(br 160
(pk 6 18 0x1ea0f9ec3ba692b406909c845e82608c9b60fbd4263c0f86c6f8261deaf194db60d89e0724d055e2d5ba9545)
(br 154
(pk 8 23 0x1ca1e3d8143b3c4e912ef59ca8022cd55f4071fe321c3d5bb5afa72a6295131f6a091c8ecf65677a2786292be89e1dd14395fc699f572c089ebfcfc0650bcb87d862cc9c1a7d239069844f608a5668a2ee0c0f81f07e5c064e2b8930c74246e03e933e8b5c6246b30a74a3dbd517039674c876e9d4b467135d3be61c84467b7207551ba5a8f0113923d18243b7d5183b8d8a76a2f8135953ba67b3928e6ca3c0946aa6d9f8b48408a6cbecdd676ab17a912ee0ffc3a429978d726ec1)
(br 139
(pk 7 32 0x28b5ac350be44f2a9949a8ca6ab5718e5c34db8c751b95ee1374c21cb0c1ded2ae521e6c75e1a8e3ceb4789e23b8546a4ab92a96e26291da6ceb4528bf4873f7465a1eb0c9beabf865aca97c9959dc79853603d5cea2d197fa0af59b4c5aca6105171ba31366eb39d9d954fb9d4a54ba151ee989c072637bb5d63d2e41e6d7dd45325921d443b06c7a57909ea2cc1)
(br 169
(pk 8 26 0x15952137ac1bf8c7b4553c3cf817b28aaa2ac38e7d691f44bb9e473a6a1e6530e3eb348523743bd469802f5856885231ee99ba078a7de6cc27f495577f2e0771e0378943a8cacaa8a5d44f77a9e47d719910ff915c6b4f0c87d194c79461a48fa350e3d28c94a3014fc13b279d621ecceb136f42439d73e33accbd4ea30c3b86b2478152eae302a5addc61720c1b40ec6baeb27ddad47cdd2abbd7f7a985f27b09ed2e418622d6465d3338c4af75ba41bcf608afe2e5b4eae18de0487a2fd1ba1d587c632670292f0415f46f51b8730e5a0e7d4830e1ba8aca759b)
(pk 9 23 0xc6a0707c72eb08e1b2efde6e8569f736626c1a073ee31759b34b81fab022067d73bac616ebcb8c3de4dbee037f4628577a5c9babf184bd669c0a374ac82a9c6222d5e5c24eb07f3c42fa9fbe518dac9ba9bff042af28d189e55092b3b504e45f4d8f5810e40c84cfff0e7e5e5c313663d81cdec785978c1144485e9817ac23a3d03b9c512ca4dd339c5e82eb33aa3d22f90913dfeab0e5195594cf87a286ce1c74c3aad4a4bf5bfd040f10adc1bfa25c8f1ebee5aee78cf1e583c52a2dc67b6069c4bb2d5ccb02cfccb03fbcfa03795dce478052e0780fcb1e40fc09c9e304e0d9640227a15cea501a5cabb4122ca9ddf046dde8140f09514aa27bbf6a5289e098f2a911fb9465893c9ecea5fba15ce7dc0b2a7e552117730259fbf20224e06f94fdd562f523ff72640bfbd1642e0da8c2cf5a94cbc6535b968bb8378159e11d85fe91268e79b55fa827017cb955811699215bb7f))))))
(br 174
(pk 0 0 0x0)
(br 220
(br 133
(pk 6 13 0x27c746617297ac3aaf5b97717d0e856f56edf00c5d1e3b00768679e06c67f48f3391f3d1b3e1f523c4f75)
(br 166
(pk 7 28 0xfdbbff64d5586edb5a6ca83e723d23f7a4797d1b23c9e7aed4b9e128abc4d55d14fb3f1231eaa70a8b9e125c6ffbf2709eb1f8610d093f0ebadf2377ab7aa7a30ebd7a4a7172479f2681bb4c977596cb906a2a943dabff042b908977e9a3e49614b34446181c5f7f9564ba7d727a7a9971fd2df37a3d9b)
(br 221
(pk 8 25 0x26c4ce5490f1fc52df0167c92ab887d1bbc5f8f6790383e73ae474df8723ca289ea35394a336d451a63ca1eeffa12a70e45fc323c25d2054d972a4843ba4753b55b0dd6650137d46a7679f4e5d22f827bc0a7a61a6d9e2f8fe211e84827e86cb97483eef53849bec302abc8f21eaa33fe8021737d4503786facf0077aa35bc780ab951784b9ca214d9455e28a0dadc9b1e67b7dbec5f4d814af23f85947ab9eb13449e3a7ae30b3096f84ad207a291e1b23c8eab17a911458f0dc25b517a3db92075c93c219f824a4ae17fd8a76fae5542448f1e520863f2d734443f846f97ef4ede836139e779c3722117c27e91e10d1b6a9f9e3fdb84722f56ecafa2f89781d1123c3629550e81ddcb7efc099e8f5166eb211d4a934fa22ef74a6c1bb1)
(pk 9 28 0x3ad6d3e06cf17d4e2155a40e9f7ac7c8f53b75ba6bf747cfbb3bae30c614ca9708e7f3a6f58880d3e31c50e86c61e90c4141d6559836ab5ea57e1977670eead8c33ac27dc5f00849545f7d24bb3d0adf28a578c5d63fb140a88818376e37cf52e61dd7592aa0728c3607e7c4291df717ca5e108f94130611f6cca6ed3b748aa0a7a564b909fbde06dd608ec27a37c07770f8c42b8d66eb30836c324e8c2cee48e2fa3f1eda1ec3805a35500d489a87ba643ed298495ffb36f0981fa74616daad7703b3a8f67b6c72475fba5c0910bac1bd1f2fb374fab6552bc3b4edb6ab67b157ee0653b13750df59ba66e92eab7d0344481d5eeb3286edc47e1a9c0caf02b3cfb57de21efbf2110f4cb5939cdd2bd7eeab2dba64d18bad6ffe14e043a08e570add1e0bba8853eef9b1662afaae479c14975280abb8f48e014fe4d4f81abdd637fa48fefb1))))
(br 213
(br 60
(pk 8 25 0xe8373304556317f8fe3d05bea34d94a332ecc5f10892c32bc2f91a4a091fe3e7f77b628b21967217d4393d0cb3c32a434c7f7f9ec466eb7a173323813eacaaa1985ccb4dbfd9f47450e99c3a9219d15b45f10fd15c7b0ec7a211e7f97ffd5381447fd43cfb8a090ece9f459097910fe123f7a7dda0955b91ef2d1e1ba8a017fabb5ab9248bea11ec765c8fa772caeff022bda8c4947861952231271e2e2b94ef4dea8edca3550af474e1685fdee78f655dadf)
(br 86
(pk 9 26 0x5191cea13574db2876fada19cea17d4331d21ff24ff7aff37a19d1bbd4ec9a43b3d147ea1db7a2b924b4ea9b4fdec51e570bd69c7b2106e32aa8fcf23de58139d252a95ca3ef28e6ccbd2ff3d90563f5f261ed36b2b2dfefaa37c8b94e3d605f21747b7a590e73d0bfa9b714851fc0cb4a7037d1387085eafa5267519555947af9c7b6e0ca1d5d5607866578f6553a8492ff80952ef6064a237f90b84ae37b10ff919db47601b2d64a571d53f301e550446f19934cb23fa21c4bc60521eca7903db50dc021353a45811185dbd708767b9fdc8748f574fc3a261dbfd569b6543adcaacfa28a4976530a9c46da9f4a7f53ef46c31384ca3553ec38e73abfd0eb96054e017b28cb4b7249ede487cf1545c87da5199c76a296e91268b503a1c1f7ab0d46938f19dd35bbd45ea07444af78d0e31222a37f4f63d3c79452aa3c9683bda7d133adf)
(br 73
(pk 8 22 0x29e076f8dfcf7f8471e2bbfdeca797c6fed0b7e4332be94dbde1db718846923db6b0df54e522ba4908212a99053e51e7b18842df3f843362bcdfc53e4426d553d1be5f9997427481c33b4c47164f48fc50ec5b199fd3677a4fa81dcb7d23014cc259f45295de271efc63da97ed03bfd62ab2c414e704a2e33baf92ba71a154a7dc2e9303793f210ecf1964273af79907617c53bc2eda863c664dd07642dfb9)
(pk 9 31 0x14a7af51d7d74c116d7c62c8c9ba050141bf8c1bc62abdea4fcc57814568592f9953d414cc85214f46e9d3f38298a4fcc2b406fb7a328c764ca34390867bc40e59b02111fd115281bc81d2e3312eaf33b3b1690b6e11ec493612e7d461293a0cb70dd050a7ddd318bc62d6525c9a051beff18be49711de36526816e76a84597ed46e13ce37fa4aaf947ab5679734f2480de24ea58ba6757f9e76764dca2d323c772a30b2971956941710cd89a33f511e4257a6c373f972534505c6fe790f0ced53c7f10bfcea318707667a9479d5460be511887142bc9b6aa370be54f6d67a077f95e7525d0e9b6532a5b1bf4674c38045ba5217a62101419bec48a5d40305ad4df7453239cb42bdec4210c79fcb9709d536cecc219e921e2d67b38c42da8dbef5516dc698cf33de28d36a51e2947957f64b8d3f30ab8c26127516b85f276fdcfa0fee7f195572f928e9c079eced5641579d536caff25cb678d35112fdfbc620ed46b96f4a35501909ed363cc7ab577a9e6de90a5969d464f08459fa2492e2e14bc8e7e9ff33b749ec55cadadf0b278f6fc8dfa299084665a044e71f2e77d0468ca7de9b306cc9ddca8a53f7846f579718a69023567d2d07cfa4239de3553d27))))
(pk 8 25 0x6607315b138cefdcc2051e71997a2bc0ab30fbdb33bdaa760618e2865be6d86ce75b82459820bb6d7eeb72d16fd4273d09a6d32c528cdc38b4a36fbeb843d1d90393c332bdce6d0e69c846efa8421b47a8a036649f196760503ef0ca187adf0cffcefb12da0dc91c2bc22f2ef52d373b150a11c36821f73f265fb818868532b716b159da5c779f6e50ae96e8260a7dc971ba0c677624e0773f1e42c9a6c07d321adc1dbe8dab9efa26453eb076ff4d98e0ec490887a2278cd6cb72d3e842868f0967bfc5ab76769f6f87a852cdf7dd68f26bf6b71beaf47cb72140e0dd1bd866198f30c1cc1336f95e1975097d01cd89b5bf50ca7ee1498e68a40e5786cef5509ab772eb0c9960de0a15e8c4f7d7a969d))))))
(br 192
(br 94
(pk 9 27 0xcdef0308edd061339c62a2fabf747f8bfc5a4594da685b8d04ce73ec57c2bac4db92a85a2b2939c260685b1384598f0b49a0a510e40703d08af7387dba6aa39d34398514f039542213f58e72063ca701448e5c22152fb4da13f49123f72f48f7264ae3194de9b090468a2d20293556a7d8123f7324708fe5cfad9865489b9a13e8ac68733613f585ea9dfe9b758acb495d8d604627dd3ecd81c67ffbe8ac26c4b96caa9e812fb72e988e9f2a8378f1394d4e5cd6432bbd89845609eb710cc127de79312e538efedbbbac0c8561368b4c33e4fa8aee272bbad4eab5624dceca309b6bfc14554de4226cb307145985e884b66538c561091c2153b61ac5467ae99433e2a88e8f5cf136884aaa375a14a3b94d023045adf18d7d9f429ec7d934d367a5cd14b7ea1923bad9dd64cedbe2b269f4c34cef8209617a84781c131ec0bcb8b96fbac4d4501bc560893e3e737c42eb478a7066cc6acc13c26194737968acb7d815506fe0457d35c885de774e9a0842fb990cabc09aaad827d54516ed2168229b2aa0775a451e9a635def502934f49bc258677cea1d94b69976b546a2cb0289e2d70ae4aaeb53e69d)
(br 73
(pk 9 33 0x31a377099a4dec6fa81b9d5b74e6d467ad88dd21499436e50e554e3ee85321cfec8f9e8c4390887a4e09b9bc6ea3588e71a4f8f5ce130f7fd261efd368444e1ee296c42fba0cf2a6427fec21a71891c8f10828b7d62bc8f214d0be8f4fdea1db689efa0de8e2c46587a39ba2f87dc88f58a054e30dcea214789d54eb16a6d9e4bbfc4e3d5bbbc3aaa8509c153f450e8a3551c95cc85d6f7794f44553d51433378aeefe12c54c269f6d1cebb8eb3b2ee4edb0ef7987e8aa2113d4570b6e2dc9ed69ab22d6b4e4a796dd4d9913c86e77c62b78b6a5fb7f84db951505fb0b94ade914e327aad7f75f350a88b7fd94795aaa0b84d4ec54113bfc5aa153145278eca295cab1e2ae791f3629ed47c5f1468e89658e7fa2d0edb58ab794d4451c78b5b5008be1dbd855b911dfb6fb4165bfcf6a34e9b2104caa2ddbba612dbd6df)
(pk 9 28 0x14ee123cc864f43b4de3a3dfec13420f55c9bc6e2fa85449bd4b866c9b4dea11310f28cde5caa939423d3dbd4aafd94f68aafd8be535bc7aa10ed367b6d1572a8f6f842baa3db55ca251ffa3d86da397edb4aa91edf0b336a1026e5ec3b4d123466cf090f069bd814a77b45f4793744262b8906e32aafa1975ad94c3668d5c24a77b536df0c9048e5313934e13d49937e2dc8b8ca7c7a7392e23ee42612df18bf62b6183608beaddd6aee113a84b9550ecff19cde70968a7361f6b9191eb853612768a7d6285bb42450cde64eb3d3d4ccdb4e0cf5f093eef499660db8adc66faf56d269205549b0f464664deb2ad149174cbbc988ef54120998c53f3d876dadfcf384175bda38aca7a37a92efa9fbfdc28f552995c627b514470ec1363411429be1ba9e172915e9d451ee3c0ee9eff291d1265a4769462b89d10ca14df1e8153e3aab724788e0d8abeaa2e18327aa2cde7d14e8e5f36b84b49e21)))
(br 108
(br 227
(pk 9 26 0x3b28aa4aea315eeafa0995e43ffce23a2d6d366dbe11beff21e522e33f0c49d395ff674ae68df4c583494ff2e2db315c4b59b8de10f53efb37d456d54f25d8b7739ddf30c4ccad1a0d987c4644bf78ae9bc879555aade1353f48af1e093a7490d86e2c6f09523f6cf77dd9ab28733c4ccbade5bda7082fe37e1a6f479d545292d10fdb3159e757fe5bf704d2655559c39e2b9b33d32a7f10fde89bf27fc7a9e56b8a709d384c8556fa930c117688782fc3f47d5777edd122251e130f6b2adefa06f3cc32d1c26dcf5166e1a6fc528dff3efc9f5fe61564eaca62bbe262e586130696547be4aa534633f0c268a39f6c6f945d4ef8eaca6ffed595bce1a37cbfe9c9329cf5f27f9fc75453855c57120e377c73ed3cbf7a1e0f2c43d0608836a2a3caf188149ae98bedf40cbf703dade8a379037f891556c5aa29966887c4f180debc4650395edb3f8b640e5f66491526605fca550dd290a33035147a5517a81deafbde1e44a8c0d9aa279df253fe80fef0c84ff71e714ea628981f984997177ab8cea078f69db60f69d0fb927)
(br 213
(pk 9 24 0x1b492bbeaf434e799ed5c8676f51a3ca76d1315c27fe2bcdb970e37c5a7432cb47cde6dcb7ee2fdc4dd4bf701ed43c577ca9ea73096dde8f3a8228e8ae87b2ef46d492b8be43d958b8615c01cb0cf0c46a777eea36b4f2870452dbfd489bc4b8c8df2e2cb7ee3ac507cd982e523a662b89b0cf287a28f5a7a8a872921d0f553fbb2c34cae0d3ff61948910f0eff7fa7aa944737d05d349866c44f41f2cd56b2760ca557b88c45506de5c1f15ec9d91cb34174c669a58b1488d3b9ccf294385ccbb147b794788fca89137287bf5f206e943da2bfcc94e2953990ce53ee28244dd22914d3e79f50fa30c406f18b276faa56532b60f59530f89f3378cce719669116f96f6bfdd2faa338d14b4126121efbde4e37d1e173aade73a1df464ae125cce3778146f9d0ea6f2d384ca553be332dbd4dfda3c89779c39b866d7df93f666e1bfdf2262a986b712b9478afc2175bc5a02ff9879afa52f9a30cc4627a282612570b9e71ee9e1d94fc3118270e3c61ded6785d95c516bbcfa5762b3c5ab777d142308ccc77ee41151e7ff7a1f8411dcbd4af0ecdf04ded038c8f481e3e875a7479605f69baa577ade5751a3c931247f0be5457fa1e0f)
(pk 9 27 0x88bec5928b466521d9c3f4267a4d0238a3fa953e57bfc03b9b12e487f97146118f8279a0bf0e5a0d309b6a9c172d779be665163ca72955051c33124385a5f199be5351bd43b2be185f49a44262b19b3572550953b689296fc8f5973783b62a7c6f9f6b4c5991d4a2bcbe77ba8df3d16643c0f9442abba5deda332078f8df12657f9edc90e337fa3c57d2a3e23e190eef1e9682d8f52cdf7ee40e61b150a088ff7ee2d5b93f379627a5b30dbe0f989b4a69bc5ac32fdd495cf2fa74f502a6f0949b299a1f21e3c1bbd425f47bc277d889f2fa3cc3f523fe53784c3a8fd14cd6e2bcdf428141b016dc66ff17d1f66a6f1e8df9f207f56da8aaa78ccbfa0951a4a88addbe17a0a8532cf4eaff36e53c75655becf89b9a74d893fb61d3377dc83c7fdcb7ada3aaa874aadf247e487c30eb721b17c61abc78ff579be238c73c17fa489e4af18be42ecb61959dafaa43b37d1)))
(br 101
(br 174
(pk 0 0 0x0)
(br 220
(pk 8 22 0x8ef909317e90b59b26949549beb0fa55f2e137abbe3c5f3acf963fe62b741a662d71b7c2395e8fa6f044aaff0538b7a0d39bcdd096d910226e9e87f17c373add5f53613c20abb417e1c57ca94b6deb880b3f94fdb2c22da917ab7a57513691eb8c571e5e12c7fd42f90ecae3f2e394df4e2485f47c38bd5b83624e7c9bf168a62b7cf2f4e77c7c438442f5beaa2aa07917a80a62bc7d69f5f38131e6237dd40c62845fa7d9bcca85acd8379d68fd8d644df3ecb528be5b49946df26f8f0f53fd6e93fd3fde1eba418df27fd77a6627c5d4ab777b8a7e750cdb70cf9571d7c34670c382fbd7d3fd36dab79bcca8f792d)
(pk 8 25 0x3e44d87b7576fa6dd2fa0c096f82861e02c71be6632ee11651efb4f14e0a0f03780b4ec0657028efdbff8e20d464e037d6503c0ab62b81a1e946eb8a1caf5b9f56e7f3699a95f25a0b56cefa8df4aaf2031bfc4af07c0dd2adcaaca02bc8b70459294cd48cae1a56d514aedea6df51e1e969b337adff19d219d3f7825ad0ed56875196e0df64c47addde2cbea8e6cb716769e4b7514491e79dfe665b8afdaa3e106ea2aa85942a3d865503c725752a8d4509870ea24aaff21e6f7c9e72bd38462ad38abb51edf21c2546ef37c67bd36a699554e5b49a8ccba3d6e4d3e94decedf4f3833261bc6ff03cdd499beca570933786d42cb0442cd38d987f137ab89bf95478469bd54a7156a4fba30ca94a5d407d141ee5e1145fe63b0b5fe6f81ea3fa17c5)))
(br 73
(pk 7 26 0xcbb53788c593cbd39915dec7f0b2620530b64f51672d451f76fcbfc262a95c2ce595e4d47d457a9858a0573b34f96d32d34cb573370cf53f996a4b9a29e8aa2aed02b64df47cdd7a984f384dfea2b356c1ed3a1e164b457ef1369417df55e2bc4a3d37814a49bf2cda879ba6dcd3d56ccb21f4514a6f514426117d1f86095a4970c87aa9e3029ba7a2bbef79d)
(pk 9 26 0x577d3dbe413fd8a69d1e01196a54ef547ef4422bd191e1353ba937884b5fe43d450aeb962b2a3c5f842c948af3b367f82e651e19c505cb42f7654e6ccea26cf729b8c64485ada09dc6cb3a6e32bb69fccb32c0df22dda9b7084c2babc5c577515c48fe296cc07fe12f96ca573d478d31d434c05b143efdd86155f2032aed328f4daadc59a43c2619fa490bbbc33fe40e2fbbc43f19ceb118a9c9be8c1f26f5a5c277a8fe47ca69553ebc6527dc5f504bed147fed6acf43281cb4fae240e7aa53f938a701957693b2dfe65ab84e87a3c75f586df21656b5b23acb0dd4e17009f5056f65508e8994f8a793ea91960716554a751e04b97d43d45371cd969f08425a26a6caf139df7162a9ea1413c8147f558b4279a498cb2a6ca1d92de25f4572d21fb409fb1e6d0b2aed9778e90f1685bf54ff22916526508f22769b77ed099d4c30136b6665dbd4e6d1243d1fbd39))))))))
(br 154
(br 166
(br 179
(pk 9 32 0x7a8bd2bc0381a3e85bba0966a2be94e1607c227aa8cfb17ca62abce8f5118d5b7d1bd3b9e7cf090f68cc6844a39298d5dc03c287abbfec6ce099eb7a3d442c3a829a64b52ee0b2d87ca6fa11ed7b01b1b1f2780a6f7d48e519770b1e88544598f5ed4207c5d0a919f8becbb89e1f40891c689c0a7b11d81414d15f7f75855c6f4c05d3954e467a999704cbbb89cbb90840b08b85547e54bb90b3d8d392af16a08d953961e1947885d986ede88c7da4a8f8f41b437a69ac5d330f636718a60c39f53ea71a9dcf84e09a7298c345ad79723e7d563def45f6a415bd6139853ed9969fd3e899699d32d60d18fb8e7fef7f02e27615bd70744ff1955d36f4831e31dad52f51d353c714b3dd32abbe1dc26d6a98849137baeb601fae92b8e797ed4f429494fe8fef9e128451f2c725b42a45ec51cb51efe91e4f2ad194e2de7804268f5fd1f0ba891e4716ca7ae47892890ba66d3910f6784d18dc7d193ef46212a85cdea96d36d153e072415febd84d566789b8a0590a71ed315496c573e87fac3de28b7d673a7fc66bb6938af737e55b68b7d63bb7e0e3a8e06739ea0a2058482746bfa96cc2a125a88d1e3a17206ee05d44725d3d94cae46b1e982e13eeea39f906ff07)
(br 181
(pk 8 26 0x73843786f243f440c5f6617d7a9efaceb2d8f1e8c97fd368e6c84f5257deaac6cec4e999247dce1f910b3ebe1e05a47681b187acbe67616fa984ebab4881b74270531a13f4e0e0f2e9be84f245e8c9c6c440c039660b47c3ee1eeb17cdd3a1671e09fe35d3109d4887ce7059ec8ea8ee1e02c7c6cdba2f85c8feb6702b52a273d88556fa29ebafee47ddae8fdd1e2f9464ae4b6884fa1611c96aaf42b4460b1913b6b3cb306d96aeb0f9b4162611d470169574d569f89ec93d8bc1)
(br 174
(pk 8 29 0x10584820dc8396a164793b3b5b759d60c5a3ec4eb309f4e9b09d36f62bbee04ebb10becec880def93f43789f0a7d53849084eaa42ef52a01f596c74272fb0f09cbd32c4f322dbac1f4b81601c420a06e122100e7dc812933c4a17822f8b71e61e3d8f9caa917e74d34378bd1ba738319c9209ba42a0a56ac13f58192f7e75a08461747c9758bbb0709530f7deb2ae44649741c43d33e87bff40cb489403b3b3ee855883e4d6f44efe61b8ee8faa3814828f9182e012fd2f1e23c8c4c4247)
(pk 9 30 0xe98ce096c6ee888cf0af1b3b06c52da4b9381451b39b52ef1b3b67b7a2e518477d6f5112cdc75172df9ce706c4f0f81b232e6ac3ad69d79d4e850294f5617138ce27dc8482f9e517dccfda5ddce09e210fba605fce5de22678817de0e09e16d7509579ea2a310a6df48e081fbf634dd2681ff501ac46bba67dcc26cc8105c8891ab235fb6ade570b8f7f59607dce29ead9dba08fd44f659b33ee59b1a3933dc8cb56eec8ab7d12a5c4b991770605a8c8125deace473d07a2700e5995e0fba5ea0517c7418997e2100e59ac46e87c763e33c09f2d43ee73207f3b4281fa233bee6f4fb1660ae1e08e3a1f4286d56535c81f8f9f5ba6140e4d635eb1e2cc74c9f702a9cc3c069437b8789d9d9d92e41c36ab47d6229c74c85c95437aac0a85510fb3c5a536cb7a6ea0774d8d26bd56c0dc46b6f50949ae99f71d02902824ab1a677f30cfd30859c787d621347cddeb))))
(br 172
(br 134
(pk 7 21 0x7cd70d331c0f8ba3e7d7b12d9079873dade0df8613f5a40e31133cb8081b99d86ace58ac6ea69261b0d35baac929c844cbf53684df7023023ba2848c39edadd77971089efb4451d925aaa8110909f595b8c5eaa291f55ff3fd22a5fee3a1d3f5bcaa4f539f44cf6de80c84a6397edb243e18cb5594c420dbd6cade0bdf9fb55da1cd123)
(br 161
(pk 6 22 0x9ba339eee2b65a896c84dd309e0a1f1ae9b1f2afe9f42cfa42177aba7550a60a7405bf886e99351f4b8254e622070f992c4b1bb814562d2cc636e2acf96f45)
(br 179
(pk 8 29 0x70f1e301bc8e3eb4d810bfac3836439963ffa869ab24f21dea0cdbc730e7e6788f24a25f138c1b61fd9ea3b09ff416392fc876b9cebfa76c935c9eb7997171b5a0efeb16a24397d67d143758d1ce0459e7bbf3af4e51f5149a1d6e8c38a1c8dc46588ad1923e250d934bf606c143b42839facf7ed4509934b0dbd2badfd30fb8788eb7a33f6434aa39b3192374d8d7662f41101b3eebd14ea2b73edb59ee9856d89660dc1b11fdf1fb53d88ea8cf7458d18b3fdc88052cc5e947ea7d985d36785692d5c7f383beb1f1df2faa9ae137241956fe1e75d92da0b0ec77554e991f67e9324199396a2728f884613d1df94f1c876094c362e9967771ba51895bd7ebb80446e3b6876060b2cc3e74c0fd1a3f0e0e9481eda5dca75c3655030588cf23e63fa14b328dec3b639977f21)
(br 124
(pk 5 16 0x5a7c57e9b017f72424ac0b091d977d70eba6e3221f3e956ac13cf154be47f878c88eb7)
(br 197
(pk 8 28 0x193465f832155addf7c62f513c16c33244216906f5bf32e1c4fb0c43965702aee72294a93e4e64d104346ce6490d3e9732d0a4b8c4aea73db0d14ad30f10439653710b019936d587cda47daa89509ab107977f15c3b0086ec3488ae956d31bdf61c4ed69b554060888eb710935d318b0c8c1664903aadfc31cfb0dc7767d1c21325fed6cfdd77190356536b787d4fa35386eda9fed9293663a05121d80586170876a45bd059449e07cc23ad913d2a02c4dff7d80d82cf640adcce31210dc59dfd865f)
(pk 8 31 0x118ce23a35dd0a8f987bcba9d91fe217189967a89ed7a30b89c2609f4c3e088330d847d99c51c0e237ac7ce9cf8ce5f0585f713d607553d4c5ba2a80b6e954e7308318acca31b43e27adea8e17045c5ba6170f05beb0cf56d55ab28ca3230d9ae538eba651d5c8b881f9b6d3d82ca31d85c205ea1ffa3119c362f9c80673a9db8b6bcbb24913f6ae750bb8e055bdb44f6e87dbd05b87efb0c3c1895e22adf8bd07c6205bf92e5199186330e13870f8da6c7df7c27b11ca0751aee43fa8e7ab4f5c31aebba69d21fa60cce03618b5927beab5f7d62f506c0b3e0b2380d1f3887c48a333b88a34671d5c3609016d08e165ddc43e64988ce657fcb2a908cb40e3121b7))))))
(br 160
(pk 8 28 0xbbb5c7df538781f7264bac6ef9620db988b7fe5ba9a7fae1efd436094d71b9059ae4f3d72449b6b261c0cf652b7beb5d422dffa699879279ed9095163eff27e49ce128ee5b19ed9488e48e9c5a823a5750a6df5ae33c8c2c1195d1427d45f6340dc4a8a5dc9f6eb92055e2b84907eb1a8f96d0e4230f33f1a2967ddc3e047c3f863906f1a7b05aad2bc7d876a8eab5c98647ea06fab710cf839579c63f07)
(br 174
(br 117
(pk 7 23 0x19e278acae73a9daf1f499844ad3b214cb2d459835b811ab29dadc6982e0a0fa08843df714a9495c064aff9fec3cffcf17dc99c4e3921a77e4447bbf366c91dd7077b7e91f7d5bbadbd2a385bf98ee43aa97482c9ca8be05e3e4e7d1d82e0a7d759bd06a75b814fb078e5b90d88275085dfeb795d2afa0b12a2727b25aecb1b396ff8f2854e3b81e5705b256f43bfcef904bd5d13)
(pk 9 28 0x23caa03ecb35557a3e14a72767806b35b29c230bab155345d6cc624787c310502d0f4aa4c553668f805622d07c624dbf02602a2a74982db72c2680add4e43c1608c9c0ae2abc3c09e2e9512a622149987be995552f475aac0a3a522b48a5525517ed6f499667dfa67e77491e645eac5c3cdb0396ce92692585550067e25f2927d33f3e045bae056aa9a712d9f76d4c227b7a536b85e0755ba535ba32b117a0f8d903558538c7a4cf60518e48a2aada2f82c5e8c4f61d80d959571cc29c6a76932d92446cb2981491a22f07092461315e1dd99ec5f6c846711584ccb444561f26b6537922fa45bd8d85f1d992b6512bbeb3cb32dbcb8b50391b08f0f33c256c8cc7992fa42588c95ce71d299ba2130988be667e4bc63b93cc9de84f099ec2e023ba64a2421da0717db3b50591c8f649d23a571941c9ea2d96d10c1))
(br 176
(br 134
(pk 8 27 0x5dc4955f7ca6a281413311575dead9046631e2f99c5502e18057a93f7a47d0881391d51e3b108637e3386713d5eb115e611081e234455681c817df25cfb876c6a84237715487b658d10b71b0e151ebfa30a64f1f75bdb239cbda2a99c0344312bdf9c24aa06f3cbb3f11d4aa6719deb465b2921e2f9474519f89fe62338914613625b0bbefbd413c5ae59a3c635c6495ea6718956ffe8fb0a42aa86363d6588dd0330b3a1412628f7596dea2fc1)
(pk 9 28 0x145029029b33beeb1bc3758b6a5155e1c897d0edc505776d16d7e4a9450513cf7cc32fedea226293bf771e7e9f7895c6eb1212abb87673042cd7de8ae2bf5b8aeea13da6c257ecf08f7a5fed510128aeb65457bdb2c6c12136f5251253925cb67916a0eb8731eecce1e2e9f90b444f069995fe6e3a3c2eecc3b51634fb7713d04225dc83f40a2b515368f15e5ace1199c2446fbf0e4c35713f3c429cbebf6cabb3412343cb82a8a8896df7d6208836f542aeefdafd5c4f1baf9e8c2d82afc47ad3611308fb33cbb3ac53f16c76de9b4b40bfa08e9dddc57c113ead209044af585b7a5f0131e9f9dd4aaee536f4eba2a8dd9ac4589ca71a8abb88d6f5d9eb96d7e27c0e2543ed7767207e285023fa95ca29d724caf04503bd49e2cdc5d6588599dea851f6a24b89f9e7fb0c1d13296b9ce121608837678f1d7b22ff6607dddd9cb181df9c46eb0288df46aa32f5cb7bd85d4e755145f71d9e599ea4f19c5de4ec5d988df9cb317d54a311a99956c5581c238f08cc48336de9dc254a5456f2cd3e50eb9771d96307e804f63dada3c7b4fc0ac6a14aa8f41a31f456af028363740eee550dcb68f2c4bd30bb35f906ad672843b3da3cb60b513121))
(br 190
(pk 9 24 0x14503ff406a2ad8f63a31672e51ec3a32e467faa32f4ca5583ba62b12a2723e0f96a03b74e8d1f1ec3e7dc6ead994eeb81bc0a2b95545059479ed72db39fb0ad658b90e55205698e5467a9d3ec28e7bcb9ce12aa04d895dd98bd43876e9d1c1c7ab3f5dd3328b91c99451f6f533d55b5f40c461da705898b4a30992a5b82611465b29efdc0af57d0940c5a7b1efa79e23604ac825474e0b0489eb8c86f2315c1211e99954e8fc0996bbd0cf1f3623c8fd45a951fe536582ca55913bd52a7a9196d7d823799df52a4b9ec62a2903ef5fefcea21db6dc99f263d68ca3121da3d360b8380dd36952951896d2dc1e2189ee8d4513a4dd33ef97d7374520a257888c255877a5166c6368a1647e3679759973b44787c134a9ae4ef1b6832e4dd635562bf500b444ce26957d5149f38fb2acc3ae6bed1d5528a33b74b42350836fda4a7565a94d1ecf2ba1d367b712e876a383937067c06d9308ac93da4f8486dbd05946aa0b7e9b327e62f9450927c36558f1d393a8e24e17d407c18980f9e3858f2abdf02db5c709099b324fc64e6be527cfa0ee4095bd032fb611ba24aa3cbfdb9514679b26db3168f7b413267d49a928c4baab6e501bfa17c46bc9a075bbf)
(pk 9 38 0x17752ff21e5302a4c42b7a6db2a2571d5473c6264a84f19f8822b91b21164b287cd704f6b83c935e15770cdc80c4d36cb8f69b1d9c5f712aeb462f8210f84cdd598861733b3cb91926a6dae0fa0739c0e8ec432c926b5d03bf388de3a7511aee1b1260367b5ccf467bef187ca3b117cb355ac24444275099882c3a1c60795dfe6717d8bd193a87696a3c9e72bb3dfe1377433ae04e1c96ab117b1112aff20484935c9f713815ad6c92ab7bfcaecf159cedb96a0843be29371ea3abd04551c2b5c556677f7934457ee09502e1e07fef89cd9a074d9ef8ac0a4d428e707d9eaf07662717dcea07d973ed8877a62d301f1cb3fa8713cfbb6815e5cfb959ed69f40e71b16a55c443b1ebf73247b88dd0681c4eee255ae32a73e826933b8fbab8a46e3efaf7ba7f90ace0dc7eee1eecc33925c8fbab908caf181c6efe729d730e17db3aeecf70f256c46775a317732d97f95c8780d842bc98292a2e2429e4fbb84de392a15c864ddc161f1249c3938d6613dc54ea8e6bdc8485c26ecd45365740e023101fe23a12a159d56fa97705cd6e4a6e8c81c48c493f54782d5694664c307073b7426e23a9b17a32e9abd7ee74d840f8306cd7a17e740eb90957b213eedf99929a2bc47079f)))))))
(br 166
(br 171
(br 113
(pk 8 24 0x26afe7bef9508ba0c37205ea23b5a03ab04f67a7cae212953b5d0b3f223eb8a406ae9bdead6bbe491778e037d01e78f73e7d7399e4f15f8e3e65b0faee8541489efb2aa156a796b5fbb794ff94de39c820c71d775a4fcde6bb6612a49f2b82f4f679e426fbe30b1af561ebf2f6cf2aa84f1cde21fa5df0cc33dbbe53b538a14859c59f01c1315b327eac9a6ce2df7b6c2c95705f2cf7dd729ed7292da858d676b1094bf3626e7cbfadbe4ef925dee39ae2173a6f78c9c247e5ec7b29f37c168e628dc11e6fbf885863dab8f917524dfbd26f2927857d95d1bade9253f50804c39bc23d3cf24dfb24dfb617fe95dc73918de7bfa913f393d868d86e10abb1adef08a447cb124465227cf24713b64dd1f31727e6eaeb472fef19e54ed6d225fc47635b327cb607eb9e5a7db9)
(br 137
(pk 8 26 0x1c28547ff85d6f045b51f69bc08ab836037ff4eca5926cc16cd27f7a4fe79ad2b9f31933ebba4d6f05bc6e728af27d270173e120f1eb469c6bfb3cae5d53b5cb7afa35ae779726b3b529b33089c96a8fb7abfa8a39ee5e4a3bf75dc97173770609ee7bf5cd7366ab1390b4f1f67d56b951492f25500b0cf97095aeb8f9a151ffe7d75208b81e03daeef5735c363efca9529b20f9ec06ef81e5565a9495d51fad6f04ff4aebb8f3f2ef0b1e66f2eed77cbadb2494de77f7a759e44fcdb29c607a9daa39ed96a5d51b7b9e95)
(br 105
(pk 9 25 0x1269a611ba1f5897f06039a65fdb338ece129056c6740e5a8c7ba574db7d867a3e1207c6ba6a102ce1e3dfca102c8d241c8b97c82a39bce151909c23cf044865895d8f28dc253e6f11c6ce155eb0b48575b87cf93e0e3eb827584b26238af772fe7a4b99c7b094181bab11fd6933ed38fd42704bcf457795a98dfad3c7c724b6d1b518b28f2ada2a7ee71d4657b0a38ea3af54f9fb9351eab4367581be38c71563f5a3d4de2fba303f524d4520a4fd4f5ab25d4a2ddfdc2c68193c8f498b220436f59a65182cb6a2dbdde5fc4fefe92f535fad8d291e8b638cc5932a9de828fbc6fd984f57b9f0b252c978e3cefa2b6602e9273f4c3bdb31f60d8e3f525cef820fa940c8ff207c0d625b26822bfaac975dc9fef03e1b52e7635e0b2763d05dd69a6b939274f185eb5a9ff9d905b31b39a60323e0b9c2deb86c82425581ad23da3d5a8b33e6b8859d8f5d64dc53c65de08af5ee957f75a7c7a215727d9c0473b0b27b9f5089c975589be3efb9)
(pk 9 31 0xa539e8fad2a210588e754de3ae0b9c136f78c469f3bfe5569b05b7084e7f59f33ac269db094ee69826eb6cd9a67a7f7a3e5ef147f9d67bd7617edbd3a871b02a7a69be5e3628b94bad0e735d720f3144cdbf1a8a09fcbbc73ef5844aa5c6b83e7c855dc4a06ce79b0dd77a8a27feae4fa94f18273612b14f7ca295c429b33a6a7c03c3e854d96ffc7bfdedb613cb5a1ce0f12aba349f27fbc7cab9f33f628212bf21601e0df4f186eea104cbbab8958273a693ecf33b3534c429bdd673b15ef84bb7a1306c4273a69a549c824b8abd6a13df4decf6689d901304eb582ab5884aee4bb3b617a94b72c9dbbc1827b5ce733bbfa4dde752d83c0789a6f12b36b78188d8a6cc75cdf3ecd6f4c509fcbc6bec5a0328cdedfc6cfd4ced79b49b14cf7b35d74a78f2bb773e4a317d68079e9f3abfce7108b72c5f6de890177f7aaac8f7b2a8845bde82e244dfeb464140f58160bfcf1ceba293e6cdeadc6c32699d9da9e4fd5a8a128f57f6b4d95b25caa27b2f34e9836ceccea53c7bd7597782933c6dea8aefa6984aba9))))
(br 136
(br 174
(pk 6 12 0x4e066dab25c2eef33d5673c2a3e7af58e9564aa6d0deb653d2c896d1f4d8cbd4eaa1205b26d9bc0b2d8bc1)
(br 194
(pk 7 21 0x28ec49db72652059b727562cb6893fe62e14d395c7f2af6cde05905b9ec63c4882aac91275df342ae3e8fac0bcb1c3c479f4b84a9391f7702b35b24bbeee91dd8202aadd20c6dcf89d9c3ed9a9bef0fb309d2c4932762d4ee8eaac9533bfd040c9739db29b5b)
(pk 9 27 0x4f6d512b9541216058643b464df785c8ea113c0bcf0ca7d62e9d58a46537ed1b840a8caf6d96d1fb934aa38fb58a9c6f260e858361d9ba528ca7a5ff0da466d171950a8c1635d305c4b24e9908b6a59b137d33ec9301478212a13d88577191f6b30461703b6c27c7c27d8a4962a24de920dbf38b2932cd5e9ebacdaa578c1b3ab24425575a8d5605ab8b22b9902dd6a31dc0a59c993fd34da44da36918a6ee515728cd881ecdfe20449ce29d909f6f09ff385b243dcd89d56a2c96cd19df1f10a860f1c1b8b2c37e7518af4a52cf2a89eeb4df1e06d038b34b59f9bea39dd32d7efa07fce138315e7e51d880a971d33ee2e64a34d255a0467d1eb5d2638474fb386ef4c4f8f93ea3af4e99d28d92210305a3c673a63a3e40b34c37711f3ae9b34596d489848fabef0ab0da3e81fa674cb279ca6087a65f3a6256885dafb95d36e389e0b4793491893e9ed81b758be8f033392e3a55d7b4a1d5b5d)))
(br 157
(br 173
(pk 7 25 0x7a8ce7a89dc82d36c9dba64b9af4e53d3b0fba6c9753b9f15a4fef577044749a012dbef8cb9ff4f8148781ea78ebb22bcaf56d343b6f10b844d12cf0eea696c87d386ed38253bae4796df29bc93bd37a3a5a2de766c5b1d25c87e4ecff1d3ba028ad018261e4f93936fa3642ccb9028fb1a57b0cceda87f4b81503bd5f7c5acedd304d35367467b14f83)
(br 172
(pk 7 19 0x7cd5cfd5d3fab27653f1c813ee53dfc9a13a3e6ef58471e5af56ce759669fa53d41f2682f56521b00a4755a5c7957a0f84feac56b84d7742934b24fa94274508ebf9250a5999dd6af41f515961127c6ba93ffe84f7b5bdf2a7ab75dc875e9a7ec6bcbaee0f8364b8b53e40ef4b107cee966a7949f72c59c7acff4d8d13a69822a284aeb5dc9ae7)
(br 174
(pk 8 27 0x21bc274b5ab374f52f54ecb39db68f84db209adc281100e0a2fb70969d7c3c7b063a2e615ea472e5e5c03be5b2051d39d96579b326bdf00c112387c4799e4e9f89eb612ae5ea437c29ef985663efbad62b355d28eb70b08e9dd11cb67cd59cfd33a6437ba64d2a8efbe08ac488f082b56601fad4a5f3d49a6cd0b223084d135735c4e05a9c025713df27b050364ef3c055f613cde05bacc36f14c53016c95c2eb94a396ffcd6b64b4ad50b59b18448b6d9097f9d3775482bc6e739e44616c93aa6f31bded4263817ae30cd8eea914eb5b509169d09c0d0f05bebc6f31bdce1290f138dd39c8794c74f7d84278f4dff47967b5dbd13d3791f01015254eda814708f14d735d6ceea9cf7d364e02ff84b667c9bd051dda75c90f092e7ed5c1)
(pk 9 28 0x43dd60be4707ceb82e3b097d94a3c7be7d9f2413ce596df5f2d72bd362665e2b090bbec82ebe396912f9d904dd2f94a699ae879d6bec5243eac1326f5d8f0d881095d355f08ee99675c7a096caf20e2b8ee14d9efb08b4e89a30ada6cfb84a525f67be2d0bbad92ecff1fcb868a3d406c144d8bf2525a593b03eeb6765f652e9a7eefa7be06f62b660c3f2b317a8880774c5923c178e7aaad742c94c5d47fadea4e0289d5e78d1f4a0875deb0a6bb38f7c3f91cba6e89d7ee751b3c9d8d9bba5fbd280aaf5599e09ae57b169d9f4faef98a0f3c93751c9723f6d0a053a6ae3d43f62418fbac07dec30c2f4cf5b1634aea15d2c5d6e9b65f73ad6223aa3a3ecee72acf9ff098853789ead47c8985b6caf4e7d1651ea50994815ea7dc553b2bd14ab6d985f2cec1b1191f2715e5709c14e320bad56a2d181381d041b278c213f18aaab309c3d9d044feb733e6baac2b4972d2eb57a24e2855ac5d352eb536a13d89e130bebbacaeaf5b2c59f1696f7a26815a1796eb16b3c97146ae09eae26176792e672d84a2d8211cbe11f7aff70ba608ebee7ceb5dfe44db9def8ebe993bd4572109ee4110283))))
(br 122
(br 152
(pk 8 25 0xc69845a1b28bee86f2684ce730f3d4619fd7186ee1368cc865d35b1f3568131a8f2a8225d27fa65b3660b30f2043e5112fae0c7f94d0304abef0b6ef192eeaa5301ece7a4a039bcbbb9c19bba91eed30b3b3bea7b0c7747bc6050f8e7068f987aeeaf49f61a4eac23bee49a6a0902ef192def49bc5326b6d1670caee6b86ea3197323d511744f3df202e4ca63d008cbe768bb3e8fb7ad9a7)
(br 188
(pk 8 25 0x647423812bba74016c88f4ee390aa7ef0e83bb80f7dca62eefb8fb99cf7c5a1765c1bbbd249fbbe6f29c18b643b403e0db2eab13c5c642fdf0eabc0c0b22d4fbd2816db4477401c3e67f55fc517dc654665c73749712f4ad92ac14360987cc2a766cc32422fb78ce81b528c8cb9d22d4d717d83ffb86cf69b48547ef83f83ddfea35e8c52bec0b1347deb4e1d268fe1283409770585a1b2adf41f2db666729df51e6440aefea30a484ff81f28e9c2be8d1e9bce85d1f9f3d51eda1dd02d9298812d515fd369fde8bb87c0d91d56a071ba7dd5e237bd51f2dafee7)
(br 179
(pk 9 28 0xa5d30528ca75db30302d1e9f738bbb9cc8a65b518bbd31b8e7a25dce85b054d3d4f1a7e3c74816dde853e32eafe86f70f3d5347cdbd7ec669c059e716cef0a5a5bd7ed1e1705ccc89ea5b3d40eeef2f810c8ed297706f2fb09193aa76088840ada8f40389d0a739f778c3a9a015cf7f559ae13bd17e7ae5303c0c9b9e170e94d3782f0ade9bda253b320ba93ea6ff910ed0ea1694f9058aceb9e522deb5af9a36da3f4e472ac0b6d13c24a7e794c08b46291dfa3e8453ba8a550fbc6578c6856a9c8787d340796c649ca706688450bb96b9e05bd94db8cef8ee35e22fd514af9f93f8503e515350a5b8f8a46474af5166f0027703e29e3ff32ab4ad35e7e495c7a267ee36f5467d9bd1ff22043ef3d468fa6f35e3d3e3a3223fd42e0b1970f4fdb6ee14fedf7c2b405b4c3bea6d9f02ca6da425b22e3a51363e1f146d352b7a3bd31b91f0e9cff556bc6a8edb3eea55389a64b67addf021b)
(br 98
(pk 8 29 0x1b339c3e273098dcd1fd56db70f3ee4d54700e05f52d8c98799a3f96c9a0c3e75dd1f33b6d84c4e86f25df57f1fcbacd09c19478d2fe634a30dbfc0a61e4b87c0fd40da69ce3a196b8d0f8e9cea79878192ea8e3f9358425eff1f2fe0398d7dcdeddc8e7a9f464a425aefbe5b0f80de35ea610330f0902aee5b269da28dbf50cdfcc3cb65fc1a3ebbc0e03ee76735c07dfdba7a8279a05044d9984fb99b567aad9ba8f9344bdfc4dbb8cf780fd153ea207cfbf4406c69482c24c3d777df797374ebb34de7b5591c7df1bc2afe01dfe67a5)
(pk 9 26 0x6d51a9d4ec2ecd1fc9af2e5b1926efe5dcebbcf51d1201f13b9a63ce177f9f733cf90f495112981f8f89e7ce744403a1503ba51f204e93a528586779df9cc8640c5d4bddc73925d28525c4ec203e65d305cb27c27daa7037cd58c2a50293ece7ec84dbab68e5f02273a9c26659d0298536ab6b5346726893f7d4a7a1d26f13cf934e755b368a57a19f35e309be90b8d9f28c27bd185ce55a04129df536c3d3c6914b88433378bea553a04c3d0ad6aaefe4729ccf9f27ddee9c8922dabb984b7bec7701899b53ff406a7bf97f2f4a78508e1f27fd4ff207cf7ca44ffa36fb0bb7bae6d0f73ccf9f7d39d465a7a97f3d13a3e57ba6611ce1f5dcb64dcb2fee99d08e7d5dcbe6742a7c9f27a56e8c6ad8be72702ededf396974d2a3e01c0a3e5a6c7dc252d9698dab26f61e13a074d330f2daefd31249a7a8529d021022da574aee3d39dbd668ea8a972ee64ab4f8284fea1b)))))
(br 115
(br 234
(br 173
(pk 7 18 0xa7677770faa39f71ebd443db33d54e0a07d773a53ed0efd3ea9c4f17d9ef56d3db3a8a0efd6d4d30940a7dee46e84a276f5727de3e02b7a574da8a57b6ae46e8951f1d5dd84fa4b8f6dd5476f4aa2153dfc7f91c5f3662cae48225309f701b39ba7513)
(pk 9 27 0xbff5a9d8604d77a713db61703df46125d567b4454bd7952ef0a13caaae3d9f6fe056db0ffc1ba9fe4de9363def5d6a3112a89ef93ba6475146e447ca8b4166544dfefa7a52bae8a53a4d8d375c206d4f040fa5ca7ab0ce734a2e8c99c0ae7134239c830f673d67ef7a1f732ff25d05d65929c64f482fcee1eebfee0cabfe413ae9a399552ac32ceeb635b6e130c0e75d168c8573b3c4ec302956ba9b16d1befbfc1ddf20dd5d3b683a6acf68c5bbd1360ae455d1f592738c973381f33a71ae41954757ff501e5d15dfb2efd758eb44eb2f9f54a722be1476b5b505f0cfaa4dba7059faa57481586de97416267c8cb83d468403fea7edee787b136b47506c5dfb05a88e40f1658643d9e3dfd517fc13fa81426e92bc74f22d7fa6d45a32fea2fadd62b1a15adefa9ef9274e757977fa6ce12d36b9c932ac8e9a07d2e6d6701473f4a07062692e0d97c93eb05a1ba509e067df96f4fb9d5e5cd99baebb9514f54c2e4eaa1fa64112ab0cf6519ee8a3e339e80f6c537f21))
(br 227
(pk 9 26 0x6bf9c34aeb7aa8a29dddcf9a52ef26670b94a2b4b93d29dc7c0ff594ee8af503e02d3ba44e2dbf944276f2a5fccfca8f42e657689ef97f95c4cc313c46790f4b267bd9541b68ef5514ba51b93ae84192c97793520bff9b44ccaedff33fc03f85d22ca8b9e7fdc8a57d825774eb4b9ea0db09d33cb835fb9bada613382825028c85cdaeec997ee6175014e8bfe7aac0cbecdd7f96ad9d62ebac7a82d1933392e75d2927f9c935589c52669c61c7ef4933d02e36f5d60c32cf06cdd5299fc3d22bfc81264e865220d9bacf1d1dd2643d5e651e9b53b74cba27865b36569ea3ed3f74c4634cb32697e706c325923fe5d63a176d30163c0532f2e3a2eb08649a3a05cad428f3fb09c9926af0f6071b9f23d6785dbd7fbd4b4ff29a2d1855ae89c7a757f8cd13c98e8f24d49b77a2d29db63abf891ce931463c6effa3210320f338155a903a1f4e1773f681fde8b77202898473d3fe8a8f956077f19e147be129b32bfa8973a3df61ef)
(br 174
(pk 0 0 0x0)
(br 220
(pk 8 33 0x1e8f7fbed1b16a9c6bb87cb7a1b949f4ef46bf75397403a71c99340f8362d7d49c69729d9d453d6e4a1da49d3b3d41f5b6767af487a79fac4d1743613dca6df51e06ca6b912936af21a6718dd5b5145983a508e11d455caee9a677a9ce4b9d3ad1ee16762cba63a4d2be2236d74ce4d3aa6d1e33fd210f475d655fa968f2e3a0dfefbe02346cfa70ea5d5ea1593b03f452e77a3d29e9d8fb7a9b33ee61ef0f43ea2930da9c4e6f5468c3e2d05f6a9ddd3ee01d9da958b51d3a73f03751cceeb28cfb0ed3b19de5aa14a79f947f57405d4feaa50dc768d3f33aa3e54674b50f9a30faa3a945a675794607c590dce312e578eb87c440fbebd467a8fde2e85dd71f09c239da291f138cfdf7223c1f239e7213685f6cda17139f)
(br 192
(pk 8 24 0x15cb1a71d162e77d508e70b0fbf53fd4eca346af1dcf39b51f3611fa6519b31b9d34d9d10bff4f3e04a74aa52425181ad8424795ee75713a15feb14f8141bd38baaa1d7ba32efde7df70f4f8b2b1fa7dda2bc377df40e82cf12d48d47bead85cc87bf53d4174e53a696d57a2f9e87aef29db6602d1d58af23c1647a50b22cccf587d9373e3ba4ba7d9e57bfcc9ce3da289fff89ccbb16d618bbf4fa32b1268272a7f93e3cffa22daa9867a77d09ffb528ab139148a7ea3c02552ba848fb1dd99084f2e873448f176da85b54fc6e7d0055cfe6cad10dc425551542c3e1b9)
(pk 8 22 0x7e699ce79c0afce5b55990216d0f9ce112d8303fbd1de1f7d2d9ceea0cd58b60c0392d6e51f10aab09ee4c95c0a213ec659947c2b4ef857df61bee7d04277608fb4d3327dceb6c3ac25c984f5b34892edadb39c5947b2c11538c7f3ee5b1d2ae0807308709eb168c16fe64b975b5725b3efd4292ead99f460594e8e0dcbaae2a9083daeb7a1f2dc79c3f451b66738bb4e3a0bf51f486e467a15bdf53d0c8b7c2051f657f4e4cb91341f323d03e8a5394e2eadbab6a4ccb30afb1b56df71551efceff0ba3efbc247ed2479461bf923cb64fe9d9543d23b91731f118ebef83e5ce54b7bd29c1b6540da681d88a475f7dff45a5))))))
(br 108
(br 227
(pk 8 22 0x1b31e9df9b56612bce7f51915eb34294e52cf5139db4dd0b9b4f426ce61a5c8f3a0af4d065f369bbb67c9ba5e8ef974ce3aa2f4d4a168a7d592fb419cfc33a864495d1f33e8c742dd3d281107c0a3a59afe4097ff5090661b7af55fd4a5ff345ca3b7c278c276dc786c1214a8a131f9bbd9dfe19c9aaee1eb178cd989e0d25286c67ab16cfba3d4a6170f13aaffbbd4527a13dfca3b5b77236d39d3327ec5d5594e645b0bcf14e0fa3c310b52bc36deae4e73670690e77ae1830aec38a268c82ce8cf07bd54546a4daa7db93)
(br 174
(pk 0 0 0x0)
(br 213
(pk 9 23 0xce7dc8106d565789c5987c62ab8cf4eab7f702c1947fe2703e06b7043eff9d22034a1bc5ea0742955720617ab95b028d9d5ac4b3f180fabdbd2a88de7dcb325d626748a8bd301fe12683640e1bf383ebaf91d04a951904f9489957ade851763c83f40f96d5cf1d149fdc8c2190faad024fc1f55b0c57c2859d355d89860cab0ba8a12974a35239d5df40c5b3beb262fcd4e1f094fbaac8fdc88117ab30c9391f032bd07fc9a2cec4814b96df9d72a2b1a06e16af196b64b8bd59a8c5b1d193761bc5701cb9b129d7204501d35561b29f6c3a6592e1541f9326a3f3c36ff70e194524a0bc7d3209055f0a29ded28240b03d4edfeaea73a73c13bd30807fef2ed699713985579a2e94ecbed207071c113ef1ba7ac98dd49aad720c0f99d72ae15fd61455fad14cd4d1f417261b384b32d778b4836646cd0af2e0d9f713957723273967038b90da4d566758a9dd28abf525d4e73bbc6597d33d)
(pk 8 20 0x1b5dee907c17fa47a91ea1f49b08c2fb9e3035b1c2da1f7796d2e3bc261f3a4fbbc76e461d5a4cc206cea6892aad1e25f15450d95e8f85f5984eb62d1d30d3459830f43eded285a15f4e640c9f3b84c9c7069bd86ff74decf2ee717ce13d026d981fa87760aaca47de68ee954137d57709d0f7def555975ba7f8ec787557451c2a30592d4b18fbdb2e33ce4b8f6d985f2bc7ce7d6d3ecdaaaa2946740b139f23dd351694ff0954a820529e1709c49915e8ada5247c26056d14d3cf8640f7393fb63a47d4ec7bef3db967))))
(br 174
(pk 0 0 0x0)
(br 192
(br 73
(pk 8 27 0x70fa94610d38f7f59e1205327d0b55d373e1928feb3c169bd37443bab99f532ee774cb95e5768e1b81556a75ced2e5f577008af811f765c79f2cfbad53b14799f0294ce938c5c9f4db8eda3abbe6951d72e983e1b903d61c35ecfb695eb98f93e9c6a302849234fb64f9068c4ce1e277976d166bec0ae9a0a7e1bad936575cd142689874aea7120958a71f1d9e0b2a8273613ed2e4bd20ad94e7a11fa65cf5d28afa2d6aacbed34c0a013a9967a8a0b1694d6f4d84b68024e606eed933d369bc5afa5a7fca21d5b7ac147cab1058e162d7974d32ae699a0b9fef)
(pk 9 31 0x29c55ed327d51cf9b4720c9f2f8a7f53d103d68f0cd140b75b869405b9a7b3d06197498542b7976e462d6e7eb3d3798b50b09bd4a76591f4f6ac33b51e513fe8c654252cf007554de8f3ad668505b6ba60f8b6946e9665a59dabd2bc7da9da95eb38c3304cd6d02bd40de3266836284d459f01572b62e758cd9f4791f445ce39e93e822d13a999b457aa7e3d94db377a966ce71d15465fb413da9e77cb6a7e956acec8798505b2cd6dade7b4deff5750a3cdb2e8594c33b45b2d0669f3c578f80a320b7ab3c5c334514817b546364a67d5d5ab3c53454699adac20bffba4b6279b3fcb49fee751a240148e2d294d89c6ee9b692aa6f3d8aaabf56d3d6bd38e657207e8a7a3a41f386ee7b4105a9ecd09573c8668b649bf6ade2da7e6ca651c7ce8241555e8e9d360951734a32d26d4d4229887ab8b5363aa2a87844b507deab10b0e1a34e2d51542bb9ed368f4fb2e2f937ad05706c316aadfefdd19974fdbc0970b0d4e2716a84718bf1f27f69b73c17d8e4dd1cdfdf2221))
(pk 9 27 0xd273edae161a4f15fef5292b89bfe9684fbd01f487a972adfe0385de9c28f7e9ca703ef3e9f7142ee9d687a0fa4e3e1b31feb25d56fb8f529c8edebf64b53c95f465303fdee96d7ca14973684a3ff6c47d47cf80e4dbd26fda25cbe03ef23df70f66dd2262b8c22d9f5381bbea3926ab4d10be316ad8aa2bd6586c2397cae8f9bd364dd1416c7925455895e23be45ba7598473d167c274c7c49ded2864497fa9d937c63d1b3ef3fc4a24bd969619f64c0f09bd42cb7aae2bb84165a2483148378a5d00a120f14f059310f82709756c43fd455c9d3b10f3d1fe254be40b269df2dab81f1e924b60c521bef49bc7be259db66091e75d2bb7b5a9fe4d1329427b2efa703e2bc159d9ef84a32ad5d2016f5457d3e4b4a4ae1319dd3e298a0c3211e9dbd3dc9d86b57479fa1c6cb21fe3137e2c440a6b5481145c9377c322d5b16f7a62ab8935d19096c8f69c40942409621f9326a71a1bc7a49e35110cad8445d13778230fa9cb6131e83db77)))))))))
(br 174
(br 157
(br 159
(pk 7 33 0x94f606becf36e77df3f4420888e530ac5b34d4edbd539f6e4b181c1095d6a019584a9d73b221e9a4d373afdcfb80fecadf3b134212b0505762c204fe90f2708e856e8b342bd536d76767dd4fe33665ff4c795b3ef794a0f)
(br 117
(pk 8 23 0x5c8fa5a83f96057101f588bb8b3b032700a29bf170bd7dc74c2a76cb9962785a9b309f16a13f791f0283f96a09f5aef4132e73b2416928769bd5e211e41fcbf2e08bfb8c3b8c0c75e5b2e5fbce719a623ea53741ff2e0898728e71849d5e138845eb2ffcb94295e7be1087c06f76225a8bd12d6c6dca7a85fb38e2f7fcb49c7cb8f264e2f3b662fb5fb27796a714103509344fde71778be550ed1eaf438c7a2129c90c819dfa5289c0dfe0882e0a5548aad9e13a9c0adaa7e912b997fdfb3ef043b923c90eb8c232054e306f185f4836e3edea529d2de6c3afbb280c1461778e814835c6f2fc4e24e02ab8caf0d306e88c14de71ffc888175fac1f3ffc913)
(br 110
(pk 8 27 0x71adf84e703717ecf257108f53ffa03711f3029e4ea8fff0c57d23eb3cbbcae5d7100e7a1ce13856279fb6f08d487a4f1f2ddc915e4411fd109f78546b244f1f302958f7caee201029d24ae13fd744f5bc879340b721724fff438e8baaecfd710f1d370b473c8bdcf655d40ef503d2500adcbed72d902ede2b2b98ef9a714ee29147f3caefa2ee4cde08f3d0b517a67fc9fffb3fdb34227817f3debff4e53c380af39b37267c88ea6f2e55c57dbc5bba84e171e56aca05d713)
(br 75
(pk 7 22 0x2de9696b50fb16ac2cad6898b57e78ea39e3051dd326cc308bd58a7c402e49695f84ae29b374ee9d59d98ac2dec7cd690f03d568885c9c43ca5bd65aa391f9e21f37b25ea8f9b38504c839ea71855c5a2704f881e9b5bf7996a6104d5d5614a9bbf5c57099d157ae87847928399f360c8f7cb2ec8ae9b21)
(pk 9 30 0x6c8984f7cb840a0bcf33c1e83884cf9bd36134de9b26c17ae7a16a53ba34af027041feb29788276f2941e8fb09c548a75a52949d138d84189c82cf050ac74b49bae32b51d6ccd743c7c98e27b221da99e210290f13ae5c56eb7a6c0f8f1af9517a852bd36e20508e4a43cc733c2d37ab8c542bbb56fa0e934c20c70f132b05627d3215e4c6fa8e8f8538987d6c5bbf70e1e564748afdca5599f5ba64e571d726cf89e5c5612a94af41d4edc73662f59dbc62bfa68501cb964b1c2b251c19932c1e15a14a1e3ea6595e7af11d17a6cdae5a43b85945a12b3b15a1485f53efc88537985d3eb0eec28be1307d95736e5a6da94e5f70ae5fe3dae6c4fa5a06f00ec78e11d8e910ecd877c607b27bc5990aaf5f9b317a43c1f325dd5c9c3ea7d5b2169c53ae079e6ac5c9629a6611844c8eced51dea0cb6034d74c0f78d4e323d167d61dd25a84c1a3e6ccb643de36539c647a2b5072702eb713884aed92699d934a56c1b5a6ccc2f575ba6ca0b1b)))))
(br 136
(pk 8 28 0x81c6ea3e81d6261138dd6db9c5de29b017c229a73b6d6303a36b60c2eeb246ac276d02b8799262bf3cba42b94ade0d55d64bb89b32d9585b738e8fb55bac312c614039357ec0aacf2e9712b367ea0c45b8d8c537884dd2b39e14741a3e12ef6d84eb10505c1155a5cd9bacbd3bf5aa532ddfd304d02e148c741bad4ae38a23e23e284b6f284e25cebcaa57df05ec45eb47515509f2c4d06310ec2bf51ea2ebeca22a8b8763191057ea8fb1c6eb285d4a9b0109c484e008b91c7a829b3db3ff89e8ee82eba2eed9b61394b6e326529d2e9bba2aad99731cd9b5a032ade98aabec4746e1424c8a53a524d01471d30a6c180a3ec80c14063b204529d428175a177a8482e5b564ef94bfeca9bc3b1905f5c1)
(br 171
(pk 8 25 0x26f05663fd067d0b54715ddd36a52c2e591b2d74d1f32c2275988eb852fb6c80f6809f7880c25c1bd72d3455716cc2f4113da9dba64d52a50917abf7308ddc5094aa15c99c773c28e716aac268fb5cf7c87987d4ab6cd9a09f59d34b8caa5889ba7394be33be4e03139cea51885ee2bd6e477457a509031ba113be7ab9cc9a767becd5c92e471ba7d129ce0b4d8b44ec5aa9d91113e27a3ad850a030b808222fb4d55b5ae9be9b3822ab6c13f484b6ef)
(br 122
(pk 8 28 0x295dd14a4911a3102aadd3857f9f44954ff5283cf1cd3187d3996b455133c7eadb0e70982e5615ed8c48e034bb89361f08e4e032942dba11a4c2ba50baac9709f500c926bfac2ba4975289dc4db2d38849b33bf43742c65540ae149706d71d3667dc4774c2bab74b889c065f2ac0e337d474e73667dce9611974c3117d830f8e70503f0de4b8472767954bd0644e531d6b48e1371069fb89ea76b4626cc25191d16934df62da525ca5e2563e831d03dd2ca9b7bec0ae2a76d73bedd0fbf24793022a7cf3a44e08d3694c2e3815b6a76312f8ee9baa53ec98afa734c26b87ac4ee91c5e8c5b64b8141fca7a3df718f8a52a995b1bbde1d075020dde0361e0b0ec79b6c72d9548412a50085d0aff16c1)
(br 81
(pk 0 0 0x0)
(br 227
(pk 8 26 0x14ef2aa5cf6d02bd51e27366e90104d962205cf6367f3fd8fd8b897a2a1479755413e54d9a14c2071f07bf3f4f19d04fbc573a95653bca9e8ebebbf849353b3661db292e88ed89702b2ad8ae420301a9427e34892211411ff14adaaa07d2ea8e9473df2e7e8eba4d9aac426fb09fa59d955817971d2d8315402d69b354774c14057f3bf7320321eae33beac8ee8fb842ba1f1ed69af627555b294ed989c2e29058c563f59edb7f90394a46f2e4b81471a5375261f24db7d336cabc3ce2ab2cdb32364b56d9f9e94d98c5d3239b605b66e98fbf536c1bc2335fe84c879b3558236205e69e825d26e13aeb8e9ce0c62e9afddad1b75c76959e27384173dc6c16cffa6ccc93c35c53b4eacedd20c9e3acafa0b6d968cffa7d85717781bd9adb0989)
(pk 8 22 0x214f7f6c061125c88993d5d7d23e99a5065b630f4948314ed869408a5f0252818067bd255a5f479b7d4043224ee7756e6cce73e8964ecb1db4787a1105d1f47f4e54eb7a92eced1f098378061f2940fe84fcb80665089e9bdf2e6cd728fa3dd612b7053efbc64e04555de3bfe805ad7a816aa5089709d00244449905a3e6ea14eae13ee6129bd4fbde1dd6c13e8268d814651eab7d0d37abd89db52905d54cfd699e178a7d47bfcf64236fe54a872bbfd9e8f0453a885de3a0b992d)))))))
(br 194
(br 160
(br 134
(pk 8 25 0xb7711d03c2eae13c16f44d449a1da3c4ec30b91ea7623a3fded1f58c105f2a30a092e9f3be95b6f94d162c38f5d16287a0adeb8a61f7e3ab5bc58e195dfe5d51521c91ffe1715d4974ffa2d95bc8c2b349195c72ab1eeba4a8fadef9a28a657589df5bd865de13e4ae231de9c3ff5fbc4826279bc87da58809f2c1be3c398deb962262566f35c2e53da6bb6ed885532d23a83c39570b83b3109e13be0825b7b2255de9bd055a84cf2a2ff90e25487da27f19455328a0f12ad72ba3fbc7a6066f2928a2ff3f4e23dcd)
(br 102
(pk 8 25 0x989c5dffcf252a216da21ff27fd58b4bb97713d39de5a2ddbe78ff277d8f852051d16bfeeecb8702d2b415296d6f7767a7c5c08f9eab916f5fe15fbde352a4e3c93b73fd7d9ce3a037a4e1cdd247342ddf65b8bb02c3ce2a53ec9a0bfcff065255819e9dea59f3fd9f4e53a1e499eab41528ea3c576d16b3c9ee38a3bf7e40a2d13c865392237fadea2deb6a0136a26913269d8616ed2b8b61665eda98f9136795dd34138d2981c68b674fb9211c19c6ac912d094d8579d82716a1788ef7936577532c25ce3eb6640e567a2d84ccf27a72ac5b6e9514f776195db61307)
(br 94
(pk 8 22 0x7d576d0ecbba0d6a55b8b74cba5709361313c5a75528dc2e7d2b31495032984d38c038c39a0f4ac959f27d2e77c114f138ad98da51c33e3d6596d075c3e3ba12b3e15fd710fb16a5b09417388f309e3a50fa6c562d029ce4b8afc4833e3d41ce8ef5163d3e24b1ed1daf92712b197b67a5104db79322489452b0f8261de2243d2ee87f0857ef3ba738ea0e9f82125b33ff8b6a739ba2b388341dc21d04959e8dbb73e56e11384c5afa4bafcd38d5e974740388e82e28f0f94402125d7107e45ee0736b3ce7710996e4c6cc5f665d2f79b58a56e127c5a4e4f82986e7294fb27cddcd3bc74183b4ab630c4fde4f96f136c1c1d75488e7ff52b6b7a7a2ee4f36fea8a0be4849b7859edeb8c9891c96d8aca4242efb371f)
(br 136
(pk 4 10 0x47f2425b2cf55ad30edb5265d)
(br 86
(pk 7 23 0x2cb141708f63d18a848d4e9b1f6058edae9508f926ceda5505c40a3a06014db6b0c24ac61ec685cbac315d1386440b526bd15bd169eba8d605c7248051b51bcc76f4a4775159a2566cf7f271cf35c9f778b51bc935f850402b7b0c4a85d49256bab82e37092ea8a4def59f1f33c0ee37f5f2536354425bd29716a6b876a2b65d9318625449f17678765d7d8f)
(pk 9 24 0x7cb7a2b629e34f8144e950b5ce61e1eddcf9ab0ac18eaddc5c22dec44e130371ef16f62cf5b0261612dea3ee133eeecad6457098484fdef9cd04cfb378133c6139df52a532dc11278627f2671adcb65dc75c47d82ec3d42b7a504e4fdb16c4ec966b2d9d90cbec27eba87bc5bb78ea263842c61fff445b70bbf64e177943b7f42bffbeb5e8a2bbe94a744e3bedd3f627dd56415b649ce2b3ef15152a4e366f7a16ee3ad71394f5659a3e2b029ce06e29f16f0ef84ae52a230f916f426fa2b3d09e5dfc62e65416e132ded3fc720819dd20dbad9dfb202dfef9575bd56271694945fa11dc5df23f3cf1b74e2a55b35c17040b5dce76d85f2a13e3e779e8ae05a0a3d4285fa5677a36b794b6ac30ed4fb2950f8cf3e85a447de3ce13123f03a4a2bc4d4516fe48f9eb252a935323))))))
(br 172
(br 230
(pk 9 28 0x5f6b9128979b12a439b164ff167e94cacbfde84a89464ab173c6295a0ef93664aaeea285aefb0592d2aa88942be96b8ff525342d4c3c51e4bba4a9342b4dd6db6d398a536e317e81ee9e13edc81292b46a2c5aae50f1b35c85bc297ab39c889c2b721934e7a8ee941c97207ac4b89923de3a8f8e72fb74c4fcd51d62d90bbd658d5f958481f7b5bc27f0b3fe90b0b509f5c4476d0b513b5c73a992e39fc64d8967ed1d4e7a71efbc678f6a1e007c71f3e907dae142d5ae43cdd5536a8be5bd53a3ecb8c473d9350713d6f3fead9fd211c0f95e68dd66dc856b9b73a56eceef092b770fc684c564bba6b911d07269d09fac1867364ce31c96d2b39c9a239ba51d585607f1a6ccb264aad5473c7c0fad27d4a86787559926ccb4aace7658187c0f157681fd736f0a3e23d881f43c1297df7957726d0af1ab977bc65a4e115a549c0e4376223b1a8fba67d6eaad7ee7be1593963953be2a3d1b9cda9f39b3bd19e23b65570adeb6a3ed994687b35737e78ce7189d037079f)
(br 48
(br 123
(pk 5 14 0x17ef1bbcc3c0a7dc164aaee2799d36c93ad02cd)
(pk 9 29 0x33c2771c7d902e9fa235f84f1141c950ee3022dc68bd74e8c2cc388cce4b8576e13c59ab08c2c6b8739346519642cc3b682cf1d1427e8c08b68c7223e117e4688a0306f05b032603623439ce15fc81adfea4d4e1675c7be109197e343ca3d932493d7dbb60fb5fadd4bc23665932d4a3fab774cce7758a0b931ef833c6a3037488db4ac1de959ebf4fb85bd74d9ab72db10b57edb08f6b3c564afe873465283c2b32d5baf7c9717ce596bab35615db89f110f99e6788c2ecd1594623c90b6dcb74a87c4f3fe1d0711c9a0a634d9adfbc51847f2278ad37dec8befbcce77cea58bd8e92e558fb6f4ce2c88cee15c9c885987539ce067b70bbc759ab75142c859f5df2dcee0dc46a678d7d8498d2787c530e5ba3106dd227efb2223a0577a7f5a2381f9328c885777537bd2ddd60d8bd5a168b1e1658193ba4ab937660b8584756934572b444a38385b7e5fba78f51ce111afcae0da2212916194ade1cc3b7a27be59a052fd36e47ce35e30b2bf30dba674cfb2bd6cca7671ba74a5ef14a47723ba0a16a5ce76690c09eb7bf994659c6ae5de6770f02a1bc3e92b42cd5a235472688e0cdb8b53ec44a356581669ce17b62ab40c1b18b1a88db80787c23ab3e8311c46f55b2777))
(br 90
(pk 8 26 0x1ba257e36f44e2f4cfe32cdc206f2181ba73608c1c5c60377c53a70ee95c44f181e047ce345e96615adb6c99dce374ee9d3841b4b95d3f6b3d4e7b13c86a2f96f4ea0b8ac2c06cb3360362f566dc8839c963cde5582cb6724771d25ce72cc3e7dcce06f5475ddc27d95909c3e096ac9a23931afc25999c81635116041b6f406defd64c09c814053bd189a61297e6f7c5eb1a069ba32efe33380e71a223a612c9a699ef86c3e688a0b7d11be4aec42efb5b670fc8bbed04a6eb1bf4952b0f9f70ad9cdea5c39634e9682d4d87f34279378588c93ab66a6dc36e26f05b7adad7103c356235fb2d810379f64d9ab7eb1ae13ef55aba5b31d19c1add9bde29ff545047e3d74decd04e0de9bdb5b553029f7bd4e12deb64a2ab4d7c9c2d7ffb9)
(br 202
(pk 6 23 0x4fdf8e8afe9844704e8fd6694d514d937f4a1416cd23e5a7dcbb89d9ace052152e52f7937db8d71d3ef4a6155bd61689ee98ebf9d37a8b1b56c9)
(br 244
(br 34
(pk 8 27 0x1562ba8ef926f83b0286f5bbf3b35544af5b84ce12aaa55ddca7673da4aa283b87b7aab6c4eb70966b1408eb9315a471a6497f4abb92e9f41dde67cb0d9e59f2bf353e48e4461396d2877a32fcd0291366562ee4e6ed884ee73356613a46ac88f0f2c4b12b6777814c6b7a51b9d4e3aab40b264b8ddb70f9d63df75e35c726ac455f59ca71a22590b461e9239775f94cb32558d3380fe041bc4d93758156eefb9)
(pk 9 24 0x27d271f13e938f8bb8478e3eae29e962266cd36f473f494b362d1efd58ac9bcd1d1111a8a7d88de52c7df9dc2aa1cb84d9b35f9d565f7deb729526ab1b73789e5f92ab15dd56463b99c398749954accb77c67635622347cefa4cdd7492e36757221d65891af4b4514a5acf49a6f7aef7087cfa2b0ad3e6cd7e9306f3392e570f7c8e224d02bbdbd5bdc91718dd09c456fd62b83ec25b9faa223790d563b9b5454e75b1634bf1277705ce774ae49c6cfbfec7d6e3171aa71d30f2540bd658a0453c9e4962eb9bc911bb32958e4956475c2ab443e4cd959a49e58ef5de4badc0d8adf215e49ba4bd59261effd4995b7a9170adc1bc231c98e7bb90f8df7379a1f74726d0c8d8d5ba887cc46ea11dcb34cd5302b266f0a5ebb12c5554e11f483637724e713c6719f2545c286f118e4c725c3e11d5a11a8cde53e699b73fe11a222478e437f8d5488f581f532fcc9e01bc74fb9ceb72ccddab4ab378a4579a2bf78582b28bf5d2de9baef0287dc207db308f68a5d49f3a07f3413e70fb3efcdc2673ec6eb86dcd1f8792e238b2164eaef70c7c7ddc3facb7147))
(pk 8 21 0x757d7c82c91ff2c4229df246227dadc48ffbe56ec691bc91565939e7dfce28b9648aabfd8102f35373794a51aa9c806f1193a6c812cd63d665969378b77d98d41c0de55ddd7e06a53acb56259e3919c99d92de8d993a889e5514caa1bb7a05cde27767f21cc38cf3615d58aa296cc8784ff8536e92e2d5dd96b9e5dc539eef887962c5315ba4b95fe895916f4ab078b5363b460281aee9f25fc655aee4a911bf25d3e437d29110d9bd1df1a590fbbc10fff0991945fada394de11837be4376f559b9))))))
(br 190
(pk 9 25 0x9b04867dd565fb081951e140a217ec995661dff111f4df040ae30e58a3e1371e398d410330b8938831ff18b31896351cfa70d190e3b165ad499bb9ec080771d9a70f3e859464e05956cdeb9589bb4a82037b20c2817a8e6201efc547447e9f61689fc6428e1e4f465f859669bc6251c178c7d8159ae389861d4752be96762a65fafba182e998a0decd2706c43e1bc9f3b3b589b310fab4cf53028aac6b35d36131b34c03bc71f9f10584e8052d308e8189d4ae2c3cbf0a3f91b83755aff5d0e0b9f3ee209867e9483c54e7105b5dd20cf9da411268e8f550fbd19d0482e6f83962f1ad8e9a14fbc66988b535e08c2af09488b882609549709534057dc88d2802129a647db39b389af4a5acec1317da698b3f418559f52848b2167eb8ae6ac068274ab42ac4b1e1e0bb720a957e4d2ac0cb4ab9f0af4de396a3ec109c4da8ff9ce1f8d15e0de2bd06c4b32a3c297e87897d7094137106138492e12ac456a4547a17dc7bceca8e270511e06b9a8ee2e141c26ac8f9d3e9684d6e9691584a59b3b037ac6949bede8cb121e7cf15b04c4e2d428e88fad9f721e738144f07c695)
(br 180
(br 157
(pk 7 26 0xacf18afe577444d9131f7fe7b5580dd7a9bcb586257e7156ad0c55e5741c12d38f1984b629c3f772a8945b6997701c8f8fb43a6b842b8270f78fa5a9b30a9caf6e2690f2af10631f06dae0c2af23bef87ce35647cfb67664aacaf5501b0fd89636e5bd5a30b3b4171ef1b2c22d287d3cf8f1be987b0d07617096caa4d2903e3126bc6134de8252ae2b364fb269c7c9a7b5169d)
(pk 9 25 0x9e82f960482af4d8afdabf3b247d0ad09bba0ad9b6296c09e4f8c57d39927d617df4dcfdc3e57a2bc9ec353a84570b2319cfb09e6dc951a1cc5fa3edf9e698812ef8d15aa3fc60b02fb35386e01cb6c2413ee596cc3c8c57fe73266c61311f7ae2be0e058471eaa23c57b928130f67682839f72bcce419b7763e49993969a2d0c96186ea24d9fb984aa0f05813238b4a55c925183826024d379628274fb226a099c46f18b15b4ba188f6c261e9a6e1f1a9db5b901faf477423bc71e2d35cb23955b844f9a6fce7131327bc0dd5ab11478a68af270ac9b0f187d38f2d5c3fe4dbf9ddf921d4933c2f8a648b2db0985d81578dbc9b10ee97d95e7be9473c6578ad444b32691643e31374361d166ad3383aee856b3b3df70f13f34444e1384b1e8f8b2ef3775f1a64be474c6f780771559347d88c6757aa80d87d37b88adde11d9d7e6ab11934c0ac55f722d11c0de1f21ee9984dd479963b925b488da6c5ae34239c98d550fb71648b5345187c6980df7211f27e3de06dc4c45887e719367777a77d5a01efccb5094c20faad78c3bde51dcc10570ed728d5cc22791fda9bc16606a391eaadb8381f18db15781bc5a23b79f))
(pk 9 29 0x2dbba01cd99ceb13ee2b13a0eab3c6c24d10c13adc1f88da85d381f121849b673a3c67414706c56739344a77c2825374c473969d3fe41f3c08ee74df4683a6d1f15bba0b0baa384db4739d309f4263b26316765a836e23bd9f367c36a3ece0fcf88c86b12da4cb24f82823f7956d7a30f8c566cc1b71058b5fe1d83926b14d3bc150acf408e239c87a14a57d9b365ab342cb0b6cf91fe393e1f55a123100aeeef2d90efcd71ba16562becd9aafe81dd0b08af37848dd5dc3e51f8cd7011b3523668503e1e4290f5b0284a21e366b6055895c9a07de77b5cae752a0ceaf5393798be8ad268f35fef85a4633a6f03158e66cebfc2eab429de9b6340a856b9049bcb5111f69315abdc4cdab11cf846c509a090261e5b5dd279e335dd2da8d37be8ac4f60577550af1559e7d057707ec57e1c8290fa6c270afbaa17cbd8af32f6cdb8f2c511132042c57f4c3d91a6d561185f081655fdca91177c940bc680bb15509fb1c6836e2af4dd415583e3a8f3eee98b59c51bd8a30fddc0bdb208dc86f3ec3b204cea8e132aba6fce06f637ef84662208b4171e2b09b2cdd9bd2a2c52adb4953788c9fc56d30c4cb14157ac6fd27ddd1c3fe837814b6311db9b7)))))
(br 198
(br 172
(br 134
(br 155
(pk 2 1 0x75a683)
(br 56
(pk 8 25 0x52911c9d4fcfbd1493c8fd1328ec33ad15d77205b2d6ff98edb0919646a263b6846aa29d9708e427e99c5ea5ceea3eef2ac9c23db21d47efbf380e1bc23b73fc972c977fd866718e4810bd05e9ca5c0a86f2b99dd68fb2c36439e74e329c98a544e1fa2c85e9cda67d653ad9089f4faca5355ed513387655097fcde528473e2ca9d93f945e8ea4d6e26328b839a762105f281e63bbeee7538e888840ca6ef37474abf493133bd264e65db10344932c81b1965f18378aa397095dbd5128a1251d72b93d37f97)
(br 91
(pk 6 15 0x460da94f6fbe0cb2ad338ca2621190dee902fce21edb53a8b5c2442f93023b20534c73842357292542795c4c24efd710811639f40daea7029d56eca43c276fb326f88a67)
(pk 9 26 0x11a909fd98e5f2299bc53bd7173ba125302d46b95c725396a2af745614f6f84a2965378776427aa89bf21221fa7bfa4de7277c09fa42a2b7a7ec9e7de3b6522553ef09aff2b7a89f223a714f348a2fd2abf6deb8442708961a6f5bd4e5748d7189a767ae875bd45bd4de5700a9ccf81f2e659f7294543885afe5d869131dbd27eaaa26593c13fb28bf311405e1d379dd3da9eee4a840eba7c724a99c9a55fa32fec45090284611d2e5323be0bed365f21255fa7d39298f7456f4451314852f255fa257e5de6771c64f9e17ed864de721cd5846278485cbb9933bbe7d88a5dc23faab17e6da6fecdf3b5c77d2ab85b21394730e445c36f36be5bd2b89efda4424aa390e5819bcca2653be76c69811a30d221e2aa9c8c648108f5ad9154eb2a6f31db6651332837848e1439548d812ff64c0f58360ee22945098b21dbac42125555a69b67267faea24c0e1df2148bebb6cd713090ed6f15efc4d02272557cb641da5474708ce050263fd33853b44e9329af74409ca22885bd7ec93e1093c6ae295535c0c66f9c3234c9bce94efe4eab7837ee3))))
(br 124
(pk 8 23 0xb340afd372265e49879b338938361da5036ce9f25c65d6327eade132bf4cc5b778d4d185bf2957f8179b05df84a86e6f758e4faaa0b4180b3f2238fd8709e9bcaa0b6719cc9b64de81d0ff40a2075a41b88c95473922fc2d46244fd7a088bd197584bc6064e563e42e06e6f0c99f24ac4f091c956ac0b7d138cb6caaab7594eb89bf2d939e0ee39b767be592eb711ba74675328ca651b0f4d2aefcfa4e03ba3fbd39326c81f3c6424cf0b2ffe5f4fa65d1f1c130e7f86eabc22d208cb789d3ab4990dd659)
(br 176
(pk 6 25 0xb093742593df61df7aa2f937ded8f75b5365196b4712a19fe62d0ee46e58f913eac0b943a0899d5439ef01761a068dfe7d1db878810b6d0e68f09f41655eb1089523e3b3dae13)
(br 152
(pk 8 24 0x4d89efc9a0b17f0f56638a4ae7979ffa6ddb0980f2315d379541b6d4e35380fbc0dea76797a52948c0b773f39968111937ef4ae4d0af6ccfa7169550982d2a43811cf2688c9a44e491de4c4fed5dd4eff5190f36db70a8954260bc097e2b75d8947c44e078bd31db6a2299f3cfd06d77098e5b4aa43d38aa77368efbd02881269120bc9134976dbac0a9f498a5409ed03e51d481366eb7f9d7f7f38366daa896a770589d63ae712d)
(br 94
(pk 9 25 0x10270d587f03be69f52b8bad267e7e38ee81525699177cbfa109584f7dc6862fa327ba31bd23c3c4212bdd71c0f758f752a7f8e3845e5c75b1e11ee93f96eb38ff46ee49f7c67e765bbe7f93803e8ffe44fa6474bb8c5a3fa3b27d31f3b2d75594de356a0797d8e949b2e1af47bcf6d1eeb474dec97d9b637f4d8d3df094e71d429c3d8dec525ce7a76046bd45c6f1926c6f26abd322061bc1295ef0f45c65e94ea30794ae992e4e30a957e686feb36a6f2112b3ec9ca7d57a2ccc8bd46d86ac935b2757fa459474176dba5b23acbc2fbeaa195a137d7eead0ecdde9a7ee12b44e92b5f7c62e1e5f609e9d8109dce5383c3eeb8dc4ca7452e5eb040e555a2778c1bf471c3c057d9c2abd99d6cf089f9d1fbd642ce6c81cd64a692c5c24aa3e3ac69362b7d190872b24a3cb7f963810ad97f681019bd2153b604764ccb4d22efc2a3659ba27cd1fce4ab1592e1237788c9620dcd2246ac15a0659b65362792f4632e24d40956326d17a6cdd2672b247bc9a64a5c99a78a7e14af4818f9222b2454b6c9143c6e2fce45544d99df419d3eb6d349c53674a9d4edb69f03d36c51094eac6475b784429ba53a32d2fa4d0994fb6cb75807edcfa3e3b9607)
(pk 8 31 0xd951c90bf406ce092119714442f43910e341121e88b886c9b090352e5a8120e1bc036ec7c27c8843c228f99e4c8f8fe8da2386044ce8fa9503f0f778a44a8921ea50652eab49b6e1a3eef12bc40b06a2b30115886c0da5af58110913c879ba0289565d74661e4a946464d27d9c625fc796a0105ed59348e81bd38c640b771bace375dd0222d8f8fe05d2811648b54a6e92a16df982f0c37457775bd45f2df65f68fa44eeb85d678c65561bc1740ff9c68e5e92ee29f48b857ce673baa547c555285f0f0cd3b93c117dd14aab0c65d62f47f59956a5194fb253f7166befbc0ea4d55c3f5dec33d90d7a09e06b317a4b9f212df99dc3dde55b286c0dd2ed9c2930ef7b71391dfa29da2bff747c589ccfd86294e77a234323726fe595d9843d69113fa7c7))))))
(br 176
(br 134
(pk 8 19 0x2826bfc55dcc55257538b6743fcfd8e825751aadb62cd9481faa2859d8aa8ab3f29d45f90161bd2a0b3cb95b97194c4b159aae8de1e5d2a2544a6a71d18be5b4ae8337897412bc2b4b302aad449e58bad9c33d28bd3eaefaeda15afbea738f0a078fbafde21671a54c388895339083cfdf5395562ceeb2bcfb0a42d2bbd4596b46097e7416d529de4f9bc30fd739d956cc96219675f3984673119c9e2152f562566f28f2945a59f)
(br 124
(pk 8 21 0x6b9930a6df2fa9bc0b936785aa55c53fe49abc15b8a15e93774db2d55cf8f2e40b3b02c7955c5265b30f55fdf24c8f39d87b2d3630fced8a408b40f21e6127f8534e146b815561dc786e059ddc3c859bdf7d9e1dc1b4e329b5d02e29f3f82d0594c269bc14c2572ef96a5714999df5ba16cc8e81ec520427d6197f95cc3672dbefa7dd65627e6c9c78a6725c6451b9de58128f5c57ab413ef30eac09bbadd30cb52a17da544ab3b8b8526ab53b2d90fbf)
(pk 9 27 0xff7102abbe4c30b0dc1dd5dc23aa2da1b95ed193495ed3b387fd7ae13285fbe51becfca39f28c8ca54d99d622567c4c0584556c0b35c2b124dc2650a234fd3efceaa6f4fe4290f3663fb0c62a251b384c9e14696ace2329a23d6428b54eab5170b2a4c4bb9f6c4a88c878e2a8421b092279ddfdc4adf3445051c6d828ea17f8b536dafae1670980731d45d6257878373903b89a3076423d918270d4e7c89a88aea7279f3b413c46f6a151be545fe40b87f08b193550e4629fa843b7089ea27d212abae22f1c70f75af747f1dd052608d8af983606decce39cf06e27a147f00eef127f3cde13a7673984771581472ab20a4c56a20539dd613674fa222142927b66eb144109f1d7cda3836c520b8eee82637194a9debb89e3961e0b92aaa2d17711fd2222640b0d26a76db29e50b01473e555bbd4a13eee9306ece33a4e7c4a84c1ab4173471c9194dd61c9098e1da1bc492783632a722106ca67751902672aebabc216bd3baab7df044a3eb09947f22544adb15cb5b78e43daf7e5b)))
(br 180
(br 160
(pk 9 27 0xa72bc6126ada699ba611384a4dbbb022ddcbcb9bd2d15e7d9e330befa69958cf0bc694e8791cdea6f7e771df51f375c2e1eb929dc3a04bbae456312d23ec8783657a9d66478b64f5c967c46796cc3c8e4091fc44f061953b25c5643c4e06ef2dc104715ddc8784b9d81b04f7974e304c1e96a5a4575790f7796cc716f86ee7cdc896ab34d31cb6544e8da1b53966d91cae4c3f6c0b26f27966a765a51f5ccf83b0e1c9773879d8712d587a7d62ff7df058fe64611b0f0d8b63bc2476d9c3c1b5781b004ebbe08b74530cf6811e3bb9843de5c109e69987bb321d2e41ff30f848ffc8f94098b1a6543a1f387419fcc8fc656aa66eaccb606e7ee46f4e5f24089f4fae1599dab84c724d84cd988b7a444196c8e12d73c6c32dbef8b401192bc2503cb7058a7d416cf1c13b515cad94e8b338be8b48e9b6bff9973c5d1c92e611180b3b04230e4fbca2ba715c8f5bc2c5a3d82f3ca2a929f6c138f8bb36177d111a2988487b39d7125c7de846a29efe43695)
(br 157
(br 48
(pk 8 23 0x1f23bc378b21b7e72495e1641688a8af1abd7df437a0457c3afcfe5925bc8dfe1702d5e11e18491ece1da32b24d0dc46537c9c826ae9278bd8761c571c9ef7a4db5caf3ef85964b7a8cae27849ba671640b33a687dc3947c69c0b095e302c9e876f4b7cd8f98b54e889591c5bcea3ead0ba1b57abf355afbea2be4af5535c1b3132d44d5d11bc5eb8e3133be4922d8584a22bf357bd60b9af772dbe9115d74657acede9112cc12f9d93d3)
(br 34
(pk 9 31 0x14b6a2d2ba8a9b6b848a73ce33f0c7e5fdc598dc7916ca547c4ee05e48f209f1873884cfdc0f13426134e268a729ba8f550633e82574de07956b265949d049c977de82d3f9cb6f978dc4bed664099c27d67d15bad73e70e8b612a4a677c2643d5c6613e61d0b70413a75ddb6f356bbc19873c94cf6571ed464963816ba64a8dc6f0373f6f4a31bb6a010b9c7fcac9c82e7ccaced863d65d36763913214ae121751bfdbdbb823acc622ca849a297d0b23388b677bc119d3d88ee98fb766a7164175687710fff2791e53965d3551c61ed94af2691c090dd39afbd339922de27125a96d66159d3f3f59d623648e4c4e2bb892ee88ea77fa7e08f6c96fb33aad2a84fcbd317447712054e579675a03df46f67f29490fae3ae398e58b394e7123836af0b2aa58f4cf194aee4911c74162b6f6090b45c5)
(pk 9 33 0x11f3dbebe4aca58643d56b1afee4d04cb674af68e1b55d7dd237b1f7caec59e1264d38a728570e43ef423e22bdb6c3679691c46b8e65557599c05d14a39b26f284fcf096b93ff2604474e11af9abdbd0ba1c91b29ed3f6f48e9bd2486f23e8a57e481b23c8dbd55aa70ef7cd95662e8ad46857c95eaa1b99efa9b3da8a128f1cb5c75f7d37955930e21d34af55ac69642c826166721e2d539486ede85bae57b1f32cdea309ebcad18d23a1cbd0e4a10b37cd96d73ae3c724d8731ca7c93ac3606d0a4d27996bd134b1b3780c4d21b15b8d14c453c2b8be475f7c1b16593d30e8b3184c7ad1f4defce6595857759d58abd922bceba12c8ba87877a61d67195034e31ca757aad2eff8eb5796c460d975de1d32163ef3e15ee1f7e61650f1e1dc908b5a7118af494fb7a6706fef877895ea8c8751abc87bf31ddf9d1e519c97e6fbe611ba22097bc060d8916ead23c1)))
(br 139
(pk 8 23 0xfac696931bc4c3c4eab54ecf222f182c204b38d5142cc3785961e59f59964cd708d855e418f8fa56ee90e7e7c6a9d9ed955a57ddcb927856eb8532d51175a9d9baf18569f7711383657989c5d62b67078f5cb293eb3390c253ba8fabd18aee23a689733e760ac8eb909cb25cb38179d9b5c71dd672d17ccb63e230c9de7685fcef1ab349f9f881e71676262148e05e76d906f28a5a25af4efcfce578b498c19f12e273ee2b676059dd94713e12ebe5a93f9e4315c53ae21c9e53a94dfb40d83c062e15cd997e94ffe15a149753b38930db2b9f7738443677af11323c69fd72680de4f2b2ce70b5df5465a5dde34f82e0996a42784d3eb7b8545467563511a73e84d77d90ad3e13e9c9a9b7dfce168cf59d)
(br 169
(pk 8 21 0x518c82dde4d2bd9c69b104c48f9ed5e5f9cde86f33a7d8633a682537e35d6a229de5d9d9505670e652ba8bc665051d37a9cbbf0f3e85946f94d6193c4391c0f2304f065a7df11c9a6527ad81b2bd678dc35cafcdf7c59a3e474fa9f2b48f1a62681bc46878b382121778f7f7124e573e36d375ec828f1cb8796caaa2a7d8db4cbf3097799664c683374b6f93108c4f7d41092a8582d7d77818378ca4d9f5cc687751d145d551cb6a2e31359c161bbf38b606c7dcc234e7ccee1e7cfdf6193e7cb2c77fbe6f4e6d332a87d92381b7df78d02437bc640f1c5a62793fa392d5d2475789bf6948cd38ce6278df7caf43a7c260e4942497df78d3ec9514b7d3)
(br 190
(pk 5 16 0x35cce5a4657e269ac896a5a2d2b32bd8fa0a1bc82810fbb3bc79da4c4661e5b)
(br 175
(pk 7 17 0x30f4290dde94715eb664fdf3bc167dc916f3b3ee9a58935923bb9ec0d38b490262064a3becf9b50a565ca7d4e2b67056ce6bf4cb9bf31196e0b5d9e3eece06cb9f1a5c4eaf16856aad12eb62bdef91e318516d077a41066765796c754b89c0c2b4627ddde9a032b16c562aed7cb7aab5de87fbf77)
(pk 9 29 0x57964364d25a6af4c28f53b23a8a8574c560ad0b229827a346470d82b61c572be9ca37d2b21ca6e477cfdc0df4ec238aff5e36c8bd1589e342b0ee7d1370a8d45ae87119171dc857c3c8ee993c09f8d3254de32389f987ceb964edae0c2cb1aa2b8787dfb4c2653c9656a6f445f9c721a68b8dde6373ce1f0aab49a0d91d7267acd6901bcad8f8ff01e3725aececc9da873669cd9b9db0af67974b2164362bee40dd7a269a2a14c5047974b91cb4e35c3dd37df3e895b5427dcc2ced4ed38d56a9d0a0996912f62c93081a689a6226d7a7de13ec11c69d8591e47f8aad58cd9c4b406f2b671c3ee5f7c6d4ac2b06f0b9fe4eda1f38fb06c2bf19b71a29de9c72a47bbe61a6fb92e4b9d6f798d6d716f4f6c9b4c3c9590fc426d76d4dedefdf55a309dd3df6341ba7647036620ad867521edeaad5c99c8e7b18f09bd7784a2b13f335c9c23774c689b9da5abcb8afb611ff823a6e494eead38fdf2c81591d454d85bc52d45903d425d13a71aad06fa611d622cc1bf)))))))
(br 159
(pk 0 0 0x0)
(br 188
(br 152
(pk 7 20 0x113e9378b2d4d9a0440e515e9d2af19e351eb95ecbd30ba3d44ae5f6cb505b7ada611ce255fae67cbf4faee57b25d6b496cd935fe96d453782dd2daab2d3de19caf9fa763ee614fafd7793)
(br 117
(pk 8 29 0x12a272ad772d27fb2a718569dd40b666dc933c040f33a3cc9340cdd47cbed9a570998487862fa00837385693e77780e9cc8f7d2e5de7ee15db403a9cf7c1a6d96a079e41bcbec15aef6cc572b3744bc7c67d9652d219d69ae2626b0b34e877ac673cb984d995e1db28253a213ee73a5557c41939cbd09487aad1ef2e4d028e6e8e7610c89e4d21ac4250089de5d6f06137599d9f2619173adc41b64ece7bf)
(br 96
(pk 8 31 0x6b825c903d927dc4aca648cf8c42116684c4e042c3e306f0e969df1154219599d38fb8a7187465620d859f784c1bcb7147cb4b3538d72274d3bd9aff47c4eaf66f62afcf7c099c5bd6795c9bf7d2abb8613bae7bebf6e8dd7382739cafc4374f1a54a487b27615a8158dff59f4dd26c986430f973ace2d23d92a27a84759267669b30958538d1f75cf8679f194d89dae213bc1e0d8ad4e7dd93bd0f0c837a718952f44d8f9ce52ca2557733b5c64564b84cfbf3e73b29d62a4dd6af1363d9084d2a65dfa7c2575a4c7b298fa8b3cfa13278a45d7bd73f604408afb4e3574fb3a228672edc97267fdafcca7ef842e16bbc638ff59ea684ff19a704c171cde09c22878ff71ef10e48af05f5cf65d21ec91869c57dc89c3b2611e7d34324d1de775d92eb67f483)
(pk 8 23 0x2fcb4918b4742e469bc4f32ec926c5d45fe6bf48b4e9cf2eece5dd2aa3486651112bc5b2530e899c3d9e13e5a90c626ebcba228f84cc2532d243db27f16c23575bc02612d2dacd517fac592ff2bc9703f1a6f05871ba5b46ba6ba537d389e2609bfdad74b64b7361d1ef5c07b537ade4deb610a6f13cb4d3b679b336e69ae572544c6121fff770260b3ace6bd58062b9dbb81e6ccbbffaacfba7eea25dd6cc8b46d059344de306faf3e5dc1361bfef7d))))
(pk 9 34 0xe9c9994cf19d96a36794b2f602e3426b3ec86793063e8349ba6db7e03d54c202d14fad70163e71bf0bb64261676b3b15a71310c37e05654b994ce77147bf19451b50c71bc975f9c2856a5ab2d4faab2c68c19f547c3c3a6715f4cb106f00703786c9f399e6706d95271f23e67611e32b16346c2933a70a0613bf18d4d2b9651399fe36766760dee38fb8da288cb27d1f9cb2f93db8eb95150a5cf9703788d378bd74e8d5f3e037859b661d67fa11e7954c8af187c9aac1b47cdd165c58d5b0becc8b2d965a84ed99842cfd10a6caed93094d8116ae4dee557a0b28d352d51121e797269b311c7c0b5794eb7c40a170fbe5c0cc2052df1604af102579853556ac44de3018426bf8ca5b56181656942fda321eca96a098b396a3a659ab08c312cb08c223af431ac8af42837622d2276527ce15b1f9f00df460b24d9fa52b4136102aac026e8496c5b9d84de25b15dba06f2e9b16aad6b8ade317a752bd627b24eeaeeef))))))
(br 190
(br 123
(pk 9 30 0xa52ad1ea9d89d9c00e679fcf0fb6058798102a04d7ca338198424fce53a54454edc7164af5b987903624990b7ef7e51c119d7f379f9e8aca93c6beb69454d2606bd6c9454dea678c4f725fbbbe5178e5c94c4f5c63c7629b26bebcbafdc78731b110c37f4ecbf730c109d69022af28a5561996dc4b887852bc9761218ac256764d2d34a15c99624e5bf973ee3d4096e40afc07c99344e3d61e5b8fbcfa082805b12aa6f1e9e5c9d6ea5670ce9a09fcbe7f1c509f4d67cd09ca3853157ee6138cf904189efd4e53232d9e302a0b89d1c73ee46ae379752946cecb553b1856c077e52a047dca2c9e5ee51e5d0afc09ecc5234d09d96fdc2312859095a4b7966309183e232bcb8b781e2ab424256bb6609e8cb79d8c2ab44e0de51a9597c61692684f34d94c218dfbb0267e257ae456ced56bc61104eca0b57197a6d694b6598b3623667cc25b09052e4f440885ca9bd5e5a4375cdb80b654df15298424e8612dd28e7ce408ea9befc4d939849a39f3ade57e2094fb4a5f60c07b640443afb7128524253667dc48146557db813c4e99ed92fb15ce814cfcbbd8295)
(br 195
(pk 8 35 0x9c4e673b58b2aad6f514d95c2519e957fb6594aee396b2d51100de645be329557ae43cbedb4b116f486cde5cb1f1b3b32ab64edb5d2338761b578ff254f2e9753b2fb2d2ceca36fdc4a86cc99c2561e338cf9eca0a138d72cabe09af1f104bedd0378d308950619e94c274c08843a16de95ca4e761895a71bb044adfb99f0a256940a2d329659d9bd06a2da9be21644af11d1966ac51e2b418399685679ce050ce640acf61ec6aadc68a6b88d0a88ac40d059f6e196b1e93ee0d8ad9cf63a8f8ce7b85711cf9d050de8695bcdd41e4c2d13a9db2ae4f25f69b7d5ba8a936dbf)
(br 222
(br 69
(pk 7 27 0x1ba5554f7cd9bf29b3b51e270e2895f932e05bd6d189e5ce85f63a952bd440a936d82094775c7977ca8f13ab5d1f070157e88d5a498ef8c712774b2aad78d9d95f36165ae5a71cd24d0507432fc0b6220e2856952bd9d9ae7412b896840c11ea2e35895e3712abf232c60e59d298a0513d14255978946fb8fb836b9b12e71a02a6d9c33eb96b34d7a294aa34da8ad7bf9f)
(br 96
(pk 9 33 0x605aebf04bf121ea564ed348506f30affcb8b9e20c0aa9a613752bc57ea517a374ce59acd22680d4a95ac90a1138bdf1679a03712d15f110f9c553b7a12a2ae7881e1719e5b8d0ad40a8a07a1cfb98790d442e67031f62f5f7c96b596b9b24fc0f7e31a7dc993ef6656d2b349c614fafc9f4d0d8bf81d4a7dfc6387e5168360a01ba5309351142814b31662d2fc9c3970d95f3f5e81d89f5362d2bb35453e933df06dae74409b31d49b84a53ee3a6cc8794e3d3589843778c0a7a10f8d3de920704a060e5f31182e131eb106c6554b027541c254e727decc4da566f26f47e8ef923d5c5d7b20ea7e391e9b598f36f6f4bfb932ac5e1820b72a7c5e8365995d440f411841b1461f190ce2fb8fb1873b175ec4aad26727d3455718384e4d579074feb8b9272ba15045ad757a83d89c4e84e7a7d1d659321)
(pk 8 19 0x2a9e5c95a501140df91b2d2155e09e94b2676d994b2606d267a06c4903a7d8413a547bcf46ca2df84224bf7fb3c11ca309ef112a673a33f49c25f62b39de316ac4b4a4d8aa2754f95e09a5820561fa953868ae989586f4103498f1c9a094f5c874d21767f3b2bd5fec88faf77a26bc67458a555e1ed12309aaf8397e824ab2ac4f193836ceca6092ad5cf8cc5532141973112ccaf05a1b2e60d3b51694d77dc0677d8416d29260cf40a71c4d58c3894753274167937070b2165355e2af8c87bf0ce592d15e0cf189c5a6fe8b3e03e917)))
(br 105
(br 249
(pk 7 26 0x2f68b7e5157f8ad767cde9325c9a128acae875cb5d6f4a01c575fb098d478ad7201dae5a5260c13ebd88d99851110b8eb9438aca4ae5feb80786f1ae933d1cfc5879c4c6d281bbf5cadd027f93ea5d72c8592bd3e9bc2f0412891e3414099209d28c9bca3cbc4dd036e25a888b48cac78475870b31b2b91e2b18ac41b212ad54abb92083c73894a9954a6cc426ba94438de9)
(br 258
(pk 9 25 0x2b498d92108c87ebafc9b4ff1e8c8749019e97e9bccf72711c42ce9dfcf9879025727ce4fc9a1c7a1bb57ae06d868a26f2c68e15736e15f4861f566431bd9acc46b75cafcb940d297f04c6a6f74926a7601cdf0ae96bb39b327d84613d4102d0fc4465904745139d9b3ba464af5c872a38717f63b22bd2e6d9bc15af2e57a8be49a26e0464252b822e940aa80cca6449d2e2322b78d951b119ba8271a53a108e1853745faae84849b07461f6314dafb1df5701eb82c5bf8ae4d99662f556240f389686128f8a0608c27a3215eab33d181db904e842ab126151e9bc36571956e33ee138e040f16816409e9c55d0425aeb13e4c964ab2dd5e2ce082c3ec483655964fee8120dfd2bc6af39d4ecbedc47a675fbb368e8700f2355ab79668551bb343d7aa3424423ecf9b90338f6e409c702269d4deaa95)
(pk 8 25 0x28c8487b682c827082d75fb0cf4643625191a5cff7176944a97ca38d9c22ef92e442676384eaf248678fa2825d9ae4b12ca95f24951474afd747ee0cb398d46ee47403905c76120df973a38f3f104a4962af1684e2da2859e91d806ba2068ae28285528495ad19273c6729dd2b8e4aabd24afcaf17ab1429f604b3826e45d51ae5569533ccf0b2bd142bff12b81302af04c19bc5d13f479521eda0b28f5c334bfb84ed262f42efbaab8557aa764d00ee93092e598ca941b3aaddc5274532a592fe1bc61e74a2e762fe8a43dc76ca949a55e8ea6f6792a92579198d5c972cea2b71e9c68a7668505df97e616ca9487934b475bbfbb3b4995ea28f48ce3a8a52b388c363ae955)))
(br 96
(br 134
(pk 6 17 0x10a9c149a95715589d94ba8f14cdea2b7a713ce0532e67035ba4c754acd124dec5bf1670e03e8876f9)
(pk 9 31 0x2a89168379b0ec46deb854483b8474420b67ca49a48103d72c556ca9527c145213261640d37a94a507327152b349a44f7eba6b80e0fd241cca559d73d36bf73d1683ecb33e06f1d014c825692187ac216a6cafc44081df8d740abd5fa6f09dc55eafc47c3df7e944d88864b34df04066121e3a07a2206f19028f54a9509cab630e7490f3a8b5feb79484dcb5709558c8aec3d36f9668ed14108418f1ba0474a54ebafda363d3d836376cbfceacd5bcf6a7291585b8de3d26ae6bd1165c2dee181084b0f2d56529b67e6bdd1d539ed77b3084f749f714b51aeba46987fdc598c54f8363d1dfce516fdfdc9a5075c95165bd109191e23168eca284bf392a254ac5965417f741dbd9bcd71ae339967987a8a930ba963c1b165749bf1a11dfd7a5142e89634111eb66b4d04f62c8bb6f70a8b7a210c8b2ae0f46e827b4d2df62164f7ad0ed86724db857e12e282ab13b2b7a2d0ef8e26fc862e78188c42ff3a6de12176b93f45759a53c1d7eb71d1ebe556a388362125727d3452e7968e859e90296274a69d411329bd6e32d3789f259b84abc70aa61e1eb152a6fa8e6bd14ceaf))
(pk 8 22 0xab6d12b4ac29340e59b7a037d2f8dd23be5a29dac42576093f34ca5b932db9041895093a40a9bc0d45ca990363152ac57f111e35172abf21ecf61e628fbaacc33e0693444a5d71656ebf24d0262dce342075d453d364f6a51680a649ace1952cbc657d3b2ab640c4e8da223d8389341571481ed369685a7ade8762bb387a248f0599e39f2da57009b3362d385028db156ede90746f8e164f4678591f374515ee42c974af16a3d45d753))))))
(pk 9 26 0x715fba48781e63b64d7a133b689d56033200b6bba09e3789a2cdbc2ca92ee77fceb409b3d13e5b40c5c5d0ec27f40617acb5029947c7408bc4fae27ddb40a079dd130c959fe2e3bb62bf1304322798a0caba16ee439d3154c1bbc774877578c8730b17fde5c873a7d31f47825b0464fa28b139c307fab1d07b6c3bb277cf93e0970f32a281b393433994fa3eb16c84df2de96463464c3cce4f1fdbd09ffed90d8c27fd59f4c9dec3d8d20b38fb29a7c59ed864b28f8dd3a64ec18de994fa68c3c366056f5c33b8836833ef2e9bdb640ac6fe94323ed88c20f5c7d00ebbafdc0f614de950cb388103b6701b0ddd37a7d45738fb828a527e50e8cad846fadaa2c51d158153796d4bb223cd997db3b655bc2ea56d15d89df3ebba85bd2da6f13f6c4af13bcce173ba8243d4ae2da5b4df7f6e25c1c7567d1943fd3deb9f5696cade73b154e195704ff63e7d199bcfbf3e5c2630a94641bc673ef8105c9f52fda2095ab5291aeffe187d5a8a6f090995d1f3ee11a6a453e40b1a06f33ba846a5bf1340dea26747d77e22d2851f7cb6ecd3d)))))))),
(br 127
(br 115
(br 161
(pk 7 38 0x81ce6871cd0e97194b6907c0b7603ce5727aa34ef9768d29fbf63ba8d3bef2ad4c75fcba9f32edaaa51eda84b9ff659d5e31be4a9189fbf6afad69f4951f78d7f56ada7555c917ca6c36f43b3d96631)
(br 70
(pk 5 23 0x146df197f7bb39a7e63a36ad45f11a9ee17ed86d1d6b3a9e4bbff5cafe5d)
(pk 9 33 0x39d6b7cefb0c251b30ee402c081ebfb473d851553282b751ba4956dbbffdb8c373ce4953cd6b6af2de8766ea7efdb84c20b73d498eb7c96fd8ff796d40cc9735da3028072b23a5de95fd6b1845fcfeaf99ffdd67f9d3b533398e66219b716246a30dcf47fd18453fc64c3d8b54fdceebcb9ceda9de7f05c63303db1851d864c02aac255babed68badd1e77fd67bcd6067467325abfdeb70c82afe8691fc0d46a5c6101adcc27a03e4dbe5fc07aedac6f96dd226a5d6b193a0620a6fb6d57597489dd1126f18d606daba475beb907cbaeb5bb5a2fad6bfb0d3fecc0cd1b7cb35fc675d30295177f6b5ee304a52615ace71ac613a12de81bcef1d07b6a4aaeeecdd6eca31f3511bef277c6b30815bd0ecbae17fa088dd30e0cea57606315fd861daebbc276c0bb36dabe63a84927b53dfb7080768ba61986641ff6a461d5b0e80866ec27649416a358ef236d47a1b90c0b54455fce6397194d3bc646193db1d5b6e96fb1894d58ba3925d8667cee9ff10e52eaff49b6ae96f95a9be3addeb68a8dd9b719e4ef9a8db138e9309ff34c6155a5d6bbb20d6af2fde5ddb80b266f90cda8e4eb3f4475de944eb0edc677c27353c9ed4c19bbcb)))
(br 122
(pk 9 30 0x37da4d45b6ef07aa525bb33ad6335fc5f10ed1ffe6f1dc19ff81bd137e8d6b3ab5aba29821ac5d9bd8e365778e2ec1e9bc7a639bf3f1770c3b3fcd492191abd8f6a61bece7b2869a2159ad9a82930b14d107db6ef71d54ce929ec6fb1c023b8cc55d92ebfc623fabe49298762fa09c838ec729d1395651b495b2c35fc925543944afec97c87bb28b8ebbff364f337865b6ff3b82cbb1d8c652daa6f56a8d8c62a0b1dc922fb8e5528dd877a3877195dd76a2bfa3eaf82d37b5b261be6aa2c30ed6b1d6be9bca3579b4dfcd9499f979fedb51873260b53c46552ee50338d9ee6f495fe4d3a9be79dc724b5a5d51e58ba1921f2d4b6d4f26b5a65d627b5582cc7ae3a1c927b0f87190d8727949313805b5589e75598ed6b34cbb024d1aee314e7e65d91e55433358bc63b7c398ed9a6f8cd7f604f3b2cb6232e9edad0bda36efffb)
(br 157
(pk 8 39 0xb7dd96c114f3b6cc751a86968ec311a6f04efb17d047cc552b32e2e8aa3da3045051ce1cbb3213e58e55aa7c3bff176aa5bc4808e89be8f29624de32b9ba62a9ed18ab6e823f8cd7f35b6f125b0ec461d4b6dbc946db2dbd946b7b6cce9f199ba2b417796d76c62de2413fe2fbbd944e6388c2c3be24a8cef37b023cee31276afdb6472b971cdf2ebfdad351be5b85e2816a37fb28c89cf6870ec5579750ba9bc2d46a62aa8cbbc52d2f1b28c89d81e1)
(br 94
(br 110
(pk 8 22 0x1d4b64b8199d26ef1cc9c5d13979adb7aac7332bf9575f1e8d9a2df32ff804b9a31970cbca8962eacd5ad95862fafea4d6dd8f3996e33abfb9976cf49f97ccbb2b4cd93ceba68f6b61a4a177fcf2ce32e025de699433b60177a189ad6b29d19753cf23cae8d6b7abf2606f46afbfbad32eb7c732e9964b7f1236dfdc4ecd56a7900b5ae38bec3126d29d936ae926ce2f5bdfee13fbdffb3)
(pk 9 38 0x154de0111b2f5a61ba7d4a4aef7f75f3197009c8eaefd1ab50e67ed68bbb20f464bc4e5f0d9deab50ed1bc515f09deca6f618e5e434c7cc12cb9b20f50a4c794dea728c64665a78d677ad609cbfe081f64bf2ae56b1acca2b32674f81b3526c6f77edbf631e5824eaf61d6df1ca3314241347958d33aadfb1c8d624b47fe3fc792f70f07d3f9bd56010e350b9ac49a6f75a65233add94cff0e43abb68e9fba87e6c31f32f0e77a194950bf6571ae8eaa433c76b4466a6dad8ea29605ad3cf46d928ee5c70f75edfb7f94c47446b7fede1d45f46511acd43b118f59651b7ba4a27432efb719f745ffebbb659477eef84db185b28395d63dc51f3669ed813ca36c3179b37ccfee3d1dbeeab509fcbaca995c6b646cb7b8d8d15c776ce6d8cbf383ef2ecd571ba69f33bac86823a235d9bccbad32d883b4d1a87cd48ba7235aadc2b7bf7b43387b255eeb2b47bad1cf61b9251b71dc45f034fca383497bfd941793a4dffb8c3e639fee6b6fe24d0dfde8874a475a2935ddc71ad7f7ecf2ff351196d96df))
(br 78
(pk 0 0 0x0)
(br 178
(br 59
(pk 8 23 0x32f6c0fff2e804167fbc893fbb2e198054c65ede25b394fbe66d29b1e6f0cf5a6b78e7f8c8d744ea3908651d95d1dc659407ba8d9bf8f486caafc7d776de1174d94b53d776b5b47757c2542aa49a141337881dfdc4a8b14f7c0acec757cd053ecb1b8afd1c3bc225cc94db2cb466d9774449ad4c7286be5bcee6d3262e571cea392ef84c66210a62671cab557c7a13b0450deec391da8c027fb5aa30099ceab789329d1d41272c60928d75c75fd4576971adbb5532aee6f137dd836d2f)
(pk 9 25 0x2cbc93671adb2be617a4d767546c763392ecb1f1f32da841da8416d946c771cb6f0872a5961c838e4cf2a34618dbcca92d2531caf6cb85c7552ff5f146ec6ad95bc3b50926011a87625c71adb416cb1b8a5c72f8d9658bb7662b7a3ebe61b96f4b17d468dcde0775ea14ba51a15bc57ace9a29e385e623f8bb5d5adfdc9718cae5dd6b75f371f2a2f896bb5ba8b878d56f0dc1b5f317c479bc9bce1350b04aec6a527571dc3965097576551794ed36d5f4936bfd464b1e76c3aaae15bf656646dc717d595a6b7abe3538ec770a4a1b9968d44ea3ab2aa9c7393d02d761babe05ed3ab85ad2a8da4330b5aedebaa126f1d96e23a6fa30242d240b6cb7d8be014954f2494d42e178c4e32bb0ecc76df1cdb5d84e0b3a98fc2d69c346af8754b99157fc3337d10f4bb9bdb728064d310360f9ff39245daf55aed925408ba23b39253d046a4a3e65de553f35d2bde3ab52063e2ad255e18e8e077feb7bfb95e11ce42c2f89272d1c16ad4cbade0171f8431335c3b6fef7f2ec6e1956a63b858132e6eb1bc971582cf275a26d86566ad45637557fe3e69bad5fdc732e3497181a15f75953a84eccb8f402aa0e5955f6eaf81ba34de5f3f))
(pk 8 29 0x12e8dc27edbf454f1ddb4a84f619aedd876820b1b5e157c026a3932e519ace1d90bbde3d0ed2635b916fefff10d4c7924b76d97fa8472c3522aed886979498f9976a55ab8e753ce3bdb6b737d547ab58d7fe010ecf68225962a82ddfb429936d4519bf2674a34d5ac52af998664e3517405761de10cf0249f78ba350b0637929d1b6e896e93c52df6433fe25c8613f790b2632da7a5e2bd5f6cbfc4e3157a3d0e8a886afa58648ebe62057ccce6f)))))))
(br 157
(br 105
(br 134
(br 117
(pk 8 23 0x104079d4956ea156ab7b03c3eafad9f2b8df044e5994b2903c7d5abc995df428741863b65b9fc8f01aedfcbf99c0cccc0bdc79758195c1b33a850e659cb7189ca788d72903249e73943974c0dd97c3cf9cebc934d96fcc2658e92e0f1e5df38c2904ccaeb7ab517cf7d90cc3b11a75d251fc778f13a1d42a36b40f2eefe5fec957bcbb24aa5c77669fa1d815a6b7954c73d181779951bcbb3917f5fd0cfd0e79db24fd5ca37b1cbb1de8ca3550c466eb03d0a4b07d04cb8760b8c4e8695fc641dbca84f99476f1eebf195dff)
(pk 9 30 0x327407de5249428fe03335fd468757f8de2fb8a3646cf992e311451c2352bb5a6874fc3b1aa151ea375ca343b84624932d7453b251c78ea5f71fb32a850dfb2bacb316efec56b84706779907ee3bba97e0f7118e04214479f751d5b8caecdfc65c462bb792d346c3b779eb6d1b30955473e2b0aaacefbf07ee03bb9663b9de7595c440990edb91b4b32abc5bdfa7e8f8365b3dd3ee2324b33b7db601c78edfc85032ecdb65f7aee0794a86dcc427c9dc685760895e5fceaee50f7a1c7952297bec86677836d8adc4b1b7559fc23e6272e29fafe3aeb3cb658a331fca57e553d28433bb4fc62322edfca13b9df6e1c919540f2872a46c76303ae7a0d6176cc0b2b47c3250f99d6ef8d4a307b88c576dbb78bb604c4dba16c94b2afd5931d0e03eb2fd747f0bb7650b6f84f1f78f6fe820f87bc94f23d74cce8266293accf421f983e823bd1ade55ff))
(br 169
(pk 9 27 0x25c064b8cd3756b1b01f4c6239b38f407d603cc80f880edccb2905dbcf732d6f5fc10cf1456ca8f03e0187d1e5b670baf3b996e4665ee33bdb8c0fc932cf475eb09407423bc6fdf98433484b96663be07b9c5d222a9afd36a1655c228a39aeb865d74a6d91988d43379253ae2865c1b8a915edf463842d5475aa85f15baa086693094c3b65946cb9052465e46cb8f42feedc679c791d954e39cbbcd777d37a8d0e03db3ad2b8cba9032eeef33977056bdf79036c9de77dd6acab91eeb3323c3be22bcde2ba9cb1beefb78932d1b518b64b33adc7bae73addd3193bf7f3ddd63ce3d39d376b45a5147353ae222ba98619f86dc64a6bbbc71a1a41cf78911ed94932ee255790d694f2cef1c6494b4bd79751a871cd0e5365db2ad5fb1d996ca462f817a9730bc67753711f7ba865e4aad5b38a628195cad6f15e6fbb)
(br 176
(pk 9 25 0x3287c2a676d9557ba2325b864abf6dad3045c3d04a4241655bf8be008dda09cbb317d257ba5565732ff1e024f75349258f5f31dd69a85256b669119c79c68d9557bbfb023497dd399cbfc1dc78be7662347ad30ef84e155af4bfabd7fe3b5dfb6052524bb62f9fb1cdd96f5508c169652b4cbfc79ae9b38fc2b79e4765fcc08ec46ac9f611ffd1a2bdb68d8bebb092abfba3ccfb20723b7307c1dbcbb317c92976eb092903c77c712f5cd7d9a40f919c77ed69926fe24a0cce824b98c0f7583e3dd8f46f2cbf9cc1f25a0aec92b799505fee10b3851bc0892a4bac5f2595448631eb4ce5c1cc7662a125805ab1bc0f92aadd6837f0761f159249cf2db6e10b3eee556997f2346c5f1ccf7470f68cbb15ee29fca52673897c4be58397962b02b79664b99d42c65899c92e257a84fb0af123b17d8303bcbf7c928f68d1e2ee6aab6e36b849c68caf338194607968f0f46231b39ee063b588a80c0464bc6fe2908e840c97347b15fc2c50c95ae4908efd966305846a51e1b17f739481bdae9b8c92e15aa362c1176cb39d7f2524a0c92828f2d6f8cb519d6fdc1f5f8c51b5bca601c0f3c91b51cd924162becbae6f)
(br 183
(pk 9 29 0x3994985fdc7f14ca465ffdfdcfde040cbba13479b286f99fb8f70dfc632fe53cb3e57b465ddbc4b09d4631826fafee10ae377e3ce0b5db24f2b792eaa6543768cc2313995a147309453ffbb1567c92f0846529be8d3d14c5a46c7a55ff17c1632b7f78482712b32fb26931b59195bcd9a8dcc254fafcbfc10252711cf4733e6e984bbf3b982caf41eb024eedf1cc2536625cf536874f8cafea4872e9e75fcb4b607c249774d3e07cf504fe0c6fe615a6a339bac6a9f74cbf2f830e60fdf984569f1ce9f396c537f16cee07f71ba65d97cbf9f97f6f8e62b12812df9ce5bc68e60d8c27c8e1f71db4a6c5f2d25d9384e7a33df960c706fce6091cc7312f23c9fc1f74c33040fad94f28c736b7823c14d330825e980cb46aab36771906fc79ca7b8f24f7f17ec611eff3e2ea0b297fb8c1b508e51b25c5f2085b7cbb25cc2bf0946c5f50a6c645bde302bb63c54932cbec0d04e9893192e9a6367de57954f767)
(pk 9 27 0x64b4dccb49ba611cd2e06e98be4b6e30945ac680e7c66309e905ae731903f0a6e984820b8dd35ddaeea6b99897c69252d4f97f12843a5ead17db18328c5a577ebfdf8f33e8db147716b5c557b97f215549c5dfad84854b0ac2550b2cba15fd664eb9fa31d75632625fdbe193ddb2314fa166e6caadd64fbdc1b5dc75aa9937d6cb1156fd56239851f2bd7ba5c658b4c5bb3bf7f5183284776bb2854b317c164971c47559ee3137d7f8200e0b2f5afe01affd734ccb3e7be75abc4be289c4b894df04a096fd3f5dbc97f3bb197f55b2ae15d999187738e0d3ebf17d0383616d592fb60319672fe5ff6cfeef0eb5bca2fec756a316b5c1b0ad2e671985615d19e97f3f879eecf7d3e353be3f99c9751ba60c9f9bbbc07fbcbfb18f9bfc250a8c47f5d85689f7741946ce77f4cdf6286a567901b9dd63d4dc27ab0f52e9663780e4a77cde33db53)))))
(br 109
(br 159
(pk 6 20 0xd4ac8f0577abd6e30080192a6fb723f64050b2dc4dfd775f8129bc66dc167bb996e1b1cd6e7a398c7360b4b896b7058acba7bb38cdbd)
(br 96
(pk 8 26 0x7b0bd0cfd6234df7e7b6e33223877bc87ac90465decb0312e527ba7cc2d9750cb9ac43e3983ae6373b8e6fbf04e6ce016e33ddc5f9d34c4682e33c6a6e9b1bcaa235d3ace7fe35cc9ccf4fcee1e81df7d8d33856dc7539b88adae156e339dfeb10c9ddd6af00665d67562dc63bdc88f5d759720c811eb7a66656de398ea00f5a3c929c9d20e7b81a90d574677b1df3301a998e6c671e948f7f5c3a669f01dc80cace2c6a7efc232fec53e836e0099d5edf)
(pk 9 27 0x1bb7cef9288ef196f0b32f5d3f19092e5aecd586deadf811c75d62b7b8de6ba3c65d4e9987bd05bcbbbe47b0dc446a36aca0e9f8eeb786af65d9941059d5e724a5dff32c07b16edb23305b03378cbbc563be32feefb13bc6418bb0e13b7dd637874eb338601cdea477e5b18c39bc2caa0eaebac166612f1eb14de0247aecef973fe820791e020b12014f7efee29f5dd7e671e8cd6edf1becb17e96ff715fe3d0e02db8b737973dfb205b2ab177806de2d94d04a34dfbb2ec48cc021dd924a72b7ef41d0b0ccdeb99fb2e9b3bca6391eb0c65fe551052c663d5fdecff0132ceff18e7057f03ef63d12dbe0f4c99ce4c33d99954d53f00f19759bc6fb0c25378fe331ec7cff2ea6f0b1ecc665cdf367ec323d31a4a5561907892e9b779ecd5379861dcb7538ff9fe759ab0275b9bb882090b8f008e4ea7b8addec32abad72e1d90e46f8cdef7ac71ae6bc3dda3613b17796c09a94c7b390e6de1aae87a37148e40435839773f0d78435552ecf7fe708cdbdc30d764ff0b002c098e9f2488e57afe5d188d4caf991b2eff9ec669fb666f27c019bc9bd8dcd23d19ab8c2763503cf77dd1746ee19b23)))
(br 115
(pk 9 33 0x518a3ad594b7eb1c96db8c27651ef4b7d6a99463b2b592bb30b5d4cba34f70b7df960b8d46aac4e64dfdad6fb1ed8d49476cbbb3618e67f072976e0ef25ac9ee2ea17f62d92e7b9984b2fef6eb5d32c6e7badf841d5b779ac82eb1eced1946271955adce796ec1d8023365cbaa4a32ed2ffc5d558f3ac8c3a3b38f191fce6823b91e6b0ecf2c0bad6ce19f8bfe14719aadb49be0f8ee4670c7ca647aff6e2ebf65317d25ff6f4d6b0c02967b14c5d7b7795e6fba6155b9cd947a7591b7a87a308f6a47b4ad519743b4fc6f919c94619bd8fe0db5a231ee4872a3526a07f6b6dc3a657f3df5f97452ef8f997f5fbc8a49c73331b9f39c8d6ff3fe8ce8a3ae97602a5afebfdc7de7589def1e47e52e5de73416f4c2064bb29eebf9ec8f5c8192ecabfc7e1c7b3512518f5fb778c86e6f876fe732b56b44eab6e3009846b1fb618b4e8ccd4413d9dbf32cf94627ef1fc49730ebaafee1196e7fc12ffa34193a3f9cd04f6bf954370ed6c12df6a34025b25d3eef3ae5b7a61a8c37186b55fd954e3c8f65a9638abb903392854efbfad30d68db907c0a6397f7b0dcba5ff84e71e19d1972463dcd97f2d2feb7532e61dbddb)
(pk 9 35 0x873181e315fc0c663aff1ff7224b979d8a5ceb463b2dffb27ffec55c3146aa79db4b247cd36c503157fceeae9ffc71c876496f4ff7b0263e0c7523912b71588eee79db2ef619558a490b16940edea140c376198c567fb2d0726d8d86a546c5249ba3904eb5729632ca448080d46631d374c2ef00937ae876ea5194887004e8cca5966d626fe5936233d82c3b1ddfb31b0c92f2095d174e5c72a977b93fd96bf24e05ad350d982cb3aab51a81e5261fad60402062b6f5461db90d4a41737b14476f1df9651db81afe659d009ffb492d46946fecff1dc66d965876ca017b24b7b764d972aad951937aed621c6c0805feb7ae466f62315a1dbddb047378971ed19ec6603f6c873a497ed96d69697e6133dca3e491f3565b23b9cde4df18a09dd259df35a1618f7ed69e7778180f059ae58aa023902e6c9bcfe4ddfca3b797f3da6f4daed0eb94fff9ad32c1e396f5725d43a0e0161aecaaa40eb646576cad6bc817fe525dd5472654df46259735a9b5dddedeae4cccb03e9bedc92dc99cbb73198adbddb3a9465b1e319e54cff1efb7c25b))))
(br 122
(br 172
(br 154
(pk 8 36 0x6391b9fa7c0ae2276cba681c62b117cbce403e8d9ece5f777d8c72f95aa385f95a391bca8abad766b4db500aecbbcb0229991b9b24c8dfd2919b5a1ce59575c3a2f122a80caaa4245ebe69bbb847590dd0e658a6bb29e462d4d958a7beca7bdc4e7153dad3764dae17a7c1b5f8d4d76132d49e4e8f732c019325b8833c9b35db5a65aa1ca6d917b2adf631c19d4e9d4704463a597646dd08cf37cc9fc2d132c56f649b2c48cb32d64c936e86ea8f4576d1d1b330f65e9fca0d48d453e273386e74eb98e81c66ab461198e354fca6119ca7c3771ca34378719804a39b139eff61eca44a892dd988ca61c9ab2a29acaec661caabf687da145fe46aa9b0b)
(br 174
(pk 8 28 0xd48e2cd274dffcdee1ec09f41e536b40353d72ec6e6de38ccda5e0b38e0bb4c714db8edb258ed37c1c23a23528997f465cbc2f0f8a62fac9f741d979885fb536c2c29fb556e2cd3dcea6eb28e94c5ed71dacc2d6bbe9d4a66a85055ae5302e0e4607796a4cb0119b1cff26f31cbdc76cb69466c4b932be4b11afca527964db2f5c4b4df4d6b7b01d89b1b19fd57d95ad1d763e718eff9bdb480bdb57d9519aee8937a5c629df39f84ff59ae3b6ada4a6d732c56dae3b6a3b06b4cf207997b65dffba665b5e15ad00848bcf6356ca886f0e35c639abfd7646aa04e1fb8b4cbb8e5616b2f69f70b70275154eb6a3300875fe253636fdd76379f41ecd01a986e0b3d98ffb)
(br 166
(pk 4 8 0x1f5770b68dfebb05bf67b6d)
(br 94
(pk 8 27 0x3e1da95db8ec31c805b2751abf6d6b6dae537fad6347bb39b024674ebbfca72c23b4db48f9847dea34a37681e2fb8e6ddb2ec0f5324ccb3a65ed17d940888c76ecda531d51a2374c72bf2b01fb71b197fb17a2fb1bc538dad351a856db6dafe9f5b449979a5199bfb5515e9aeafedfa735ac5195a9b34aa121bd883748f2d6b0dd86533c9568946392f18846ff6bb5ab4d6b297b)
(br 244
(pk 7 26 0x32c2f63ed5f36594b0c02cd29bfcfbde7b5da892f8e7d23077fb037b624c543a9755a7bac68c7da37edb52569349cc816d23131dd999d3f4e33efdd17b6b031d4402d90292ce446cabfda3aecbbfd8d5d9f1d46cd0fad6aa072c76694dfe237dd3987d46bb0461b7b27f6b39707634c159bc47)
(br 74
(pk 7 23 0x4496cb46d024d26687dd23fa049a5c3d03926e2da5dfed9acb151b4b6c6ec4acd118b28810b1da14da395894a8ad318ad69f65836e629aef8641dfecb6c82d45ec513905fe73f3ad6373b30dd54673f387ca6ef035db471ab2a4b8dfb18cfc0b23)
(pk 9 33 0x13795446d77ec3b84e320dc1f2f2b7ecd1f5c9bcb5b4ff0b4b13788e0130b6a5cd93791b2149b1bcdec31c856afd1bf6960bcb1ee558dc169a40951179558631e0e85558e463bdbfdfb207a32b26fe7103d1bf6947ef0c8361dfa64c27e5e376d05a4df9c81b12ed86cb06cc41b97c1b658145a9f6b4c20656bdd1cbb87a890de4de4770f1bb5c8ded36d2e2fbbd260b17a3756681df9caafd8e5cc7dcc28558e5137378bfa60aba3a6fa3398bec31dd95ada456b37abe4d3c8e94d7ed6b0dae2f2a8cba636d91c82dfb1518e4690ec2d3be2b365d59425951bd19ad8d869aee0ef6bf6565fe3bbf6aa31b587715fa332eec46c6d69a34b2b45f04612a4c8117ac41b1a8d22fa718eee1e0bb514715d1918ee1f03c9bd8ea34ea31ce97ced628d4c5363b89d9fecdba344d2460ae370deafbfc760adfb1da6d7ebe68d22fb02d7118d45fb74708e9bcf72041b57c34d62dab5b2b614bb1d7f6ff17d46dee851c6db74739701d9d51a747339e4e688a397a3a20ed18be3976d3a9e576aad935a57e8ce4621785fd)))))))
(br 187
(br 166
(pk 9 32 0x2eb6ca6bf17a6f1c94b0d7f4b92d58612ff48fed5d24d345d535f99c25c3edf40e30bddd30931f3893d371d7f5ffd02cfc0fddcda370676cdeb5b9c0ca3fe9245dbfd171c738dd772929bf69bd9f38b9724fd5fce5c4d374ed409d2c313b0cba5fbeccfacb49b1c4f8f9e8c0882ca6555fdc75ddfb23737df30fe64dcdf46495fdcedb7b3a63dad6ab7d41d777397f6fad811e7db4f6735f8cb9d774de1edcf7f26fa34dc81821368de319169af5a9d5b526f52bb8d5fb14efe26d8e161216f1cc34928aa97fda51059258f249794604574a69324d974f81147dfdb4165528cbc089c8bbb48cb8bdbb022fdf1c5d47a497f07e6ffa745197b2c2aff7ec165524b8e2d5dcb612bf9fbda07d0265f4e686341f290955b6be935d308b0d36ff4fc72634110ec785f861396937cda491ffb3ff4704e681149d19548eda43348ee98b66f7fa071cb0dae52355199c9af6ef26f5fd035f)
(br 174
(br 158
(pk 7 19 0x3ff5e8b6c5dff9787764247356a499361dd2322590b0f0702249e39078d251ff166e956a3519e26d71e7e1261dc76fb046e5d7cfe9076caa81125ed3ab02e2be653d57eb6d9a5300bfcba8513b1bcf7fb)
(pk 9 25 0x4ba147f2993e15aafb988c2f3f6974b374774e89a67fe923dd2c3cb625bdcd9589ba5b797094ee817fe2336497da9ff784def4ff120e2329138d4ef5d12d8e6d3b2fd81718597e25f457894857159903042f65e681d94fbcf747db615a30f0ad4b668be4c293f84a4bb2cfe3a0fc1c83815ba6dacc131e6d84a810af3b0d7db0728b69253e9a6d717edb6b261b583958ea4d879967748f5332f6c2bff7332c24cb86bfe021cd3e5b30f6d12ec8019a69fe24de1ffff345d5d8bc3b5cbaf994db5c4aa3b3f0adb2932d9cecd7b8aa4b96cea6eb65813ddfe65ab532e754da1cadc43bae0b6694c027b36e3ff62988394fd47987897ae7f35e699079f9b76a0b2eff65516b34f7e92ee091ccb0d6fc7f6b981ff3a9970676dfed75d85632bb44a60adb44ae900ec9b7bcefe21e7e94db8b5c0a5b416d2dabbcf71f69eef839d3fc872998edb09dfd8f3fd26259a5118f6b8b34e905c6da424e9fe5a1fd4c11d3d1b0ed8f378230094d37c6d7eff1aa8a3cbad9523bfe9be326dffa3d1b29b35c57e3a5e388676bbc7611f349b5971974fcce9f75dd275009f54cfbb6966fec11c1c2fff35ff6bf2955136cd1ff7da0a3d26fdb2c9b630b15))
(br 154
(pk 6 18 0x4b3e665d376b86e598b3a28f0c70f978ba165151aed1e5b1965ff33f62f51cfceac4233fc147caabf)
(br 178
(pk 8 25 0xfabe7516a6d5e41a2ff1947b2cb5b9ca57cc7f6cbfdf7bcc26ccf9f5042cfaf73bd3f26179adb67d7fa0bbd7ce0e7dfd9b7341ac775f37ff7b345ead6aa6d7dcb1972b28a94b0ac73ed96c249fd6b07637da24fed7cdfe6724c3eaf92e4712dfebb478fe77c140eac9ce2b11cdb97378a45b2b5adb2766fa11669fea70e3bd05fb66a36c68ad96974636577192f5128c79542f9bc015d0915f73eb946b205ed439871cf4651cd82a93db23ff61ace3a957d45fbcd430c68621cd332ed6ff02b3b7d23ee74280730a7ccfc4374effa0f9de2a0bda1ab9d597e751a6e8f09bc5e9f9fba5a0a8cac97bf)
(br 186
(pk 9 26 0x2874f4ff67d3f8631e9b1781507269d056ee74c970a11dfe7dd0e4e02a9667328607dd274c1d8d42ac55e168fe8513afb04d4dcc27dd6249e910c9c0d34b74c56ad2ee150f82b0a08fd31ec69d31f2cc77ca4a6a2af930ea6f343e8890215498c5038feb155a3dfe9b24f349b7dbb927a399aaf0d45abba5c2d054289c2211caa0fa074db3b2be7c0c455e5cc24d3d84bd323e11c6f03a7ee61b74920f9669f13b477f95e8f21f13a434c3a2d4ba0e1c62cd24d0f9d2db2318e9670e31beafb1adff038756c8fcec19f2ecec6a129b269bcbbff646be2438e416c0e113e8dd4d13dd8c8d6ff6770de2bc6d4de392fc0e859f3892c3b764bac7a62bc96853a76bfcbd28a3c5ae97fe68368459a40c94a68dae5d470e2374d62df685478a341f4774a589672e2a23e7e4fbc46fa4cb2d36548497d8d4faa3b4aa7d2f66a4d8d12cfe9f4d857955362f3a3fa6ac5560513bfdc4ac85db)
(pk 8 26 0x1b581fa123e6daf794cefa223945ee52ff39cda867d2f0e9e5eef882b7e11dd355a775e36b9baff16b0c4e7b49a8e5926aa1d3dcff05c0e9f1c7a2d417fb15efbe9bdba0585e1719263c05f79025784aa61d20fb499c03443a9b434987b845342d3395fc44e3879d1ef3e81c110ef12dbfc8e55a12aee5989bc457cfb9c088977e570431d37aacaaff51a58488d1e9f65b34e71596ca42db3df9ac2582b7e10f6b63ef4788e9f6766d892e7745ebefa69bcb9f7676a33a83a1bd51c0381f18bbd86fceab52c01ccee703efbe1b9ce552be07208a8ab60f4d971a1411e09024b4d588accb6c7f))))))
(br 207
(br 166
(pk 8 26 0x2dae5a5329558556b03f7f26ba66ea082d9bebe05eb4112186b2635d1176ee478908e4de8fa253365026fafebb9786f97b2c5d0cd18f24d1f7651be6519b136be39c229be8dde20efd9029febabecb74c39176475472dbbe8c637d1aeabe2dc7d124b8e47dfca3b22dcde23e8c2a49cdee9b8ebf86bd68926f16f2e6c4fcd8bc2c6b9eeba6fbf69f6582dc7673a1768afefdaeed90957d5465dfc2734934fb6c5dd6aac5bbfaee49cd356a29e914992eca6931ab0ebe4fabeab499353652721c80fbb553025e1a891edbefded)
(pk 9 42 0xf75f0298fb4644651a1f0096d567ba8e89d4d6794d8d42432752f29a6e0db2ce766a3c565205e4b4bb65f7caf4dc56e98493461dacd7496ebe16d1861e246a2b3cbcb9971c13a38a3a3961923cbf88eaa4772e9af3674828f930056b6310782478bd34750c1d1b25a6b6d45652129351d7c4e43658ee5d55926c69b9bc13f24bf68551966cecb69bef2daf90cf7db0e83b5f93ca0b4474dc5627558cd7d0afd9de9a930ee5635624d8b76c3acaefda1d368ca0a71b8795f9318b8f7ac4932394b8e5d677e79f28c93436f846308c81432eacd216089c56ab710a689785f3f5f47cd7b16ca6cafe521b6dde7f1945bef0be4cf23f986085875655107c6b0e2325a8c34dc7218ee0b37cbaaa6c99a2427c0a3ab7b58c02091d2682d5916a3ca4639b32093666d073f875d94fa4c750594cac6325e6d23cbdbe41c6474275c82cb19744d783b2bb346cdfbb20ec6e38bc1d8932c2d9b3f06769b246d75515479da01669be2d24b2ca64b3d82d362335cd7f77f))
(br 197
(br 174
(pk 9 26 0xbbb655479bacd3d81402234de5325cc29f3743bfa5db351a569a3cbca2f647859b66a7d5500ff9f43b47b18c6741dfdba948c67b7f8eb345e2453094f99731cba23318e948b5b76a1d029b69f30968494ba40253075e58cca05bcbfd1f37d5f510ea1e3ca3b6552fd90fb276b5589732ca1dbf029967d5f1fc55a218e0ed974dff4bfca5505978970298cf6afb6a0b09db3e94cbaa788d7ee6ea082cc252732a84ffc1c2d38a96d46a2766b6a8bfc023fafe6c41cff3fa14bcc6da5d0bd34df289d008b4db9b3fd54da3a247d71c26eceada312682caa5d5f8e9ee2ff7d98d813ccfa09bfb21548c92c0df3176923566a367500a6d7cff73f0e7f487326f9347f6d44e053a8e8d45a47890ec0a96d10c84ff9851d4b3453012d63fb2bfc6a1d948db3337984240a3c9dbb3d9b627411d7139cd9b6161dbfcb)
(pk 9 28 0xbf34f88cb6a32a88e57855562d4d98d3757c9a5ae4d45f40a3f8b630977a79e32f4dcfac630a58d61ad342bc3f267d68eaa0bd79028d6cb258904e69b66ebe4fdf9f5276b27c5e1675b657f289fb9898cb685511fc468db0d46e9a4caadb0a934c85e17aa8d9ddcb62d3abfd1ea324beed5fa886ec69d40de7b9f4bcdd309feaa8fdac2fd6a6f4dc2fcd57ca6128f2633a5c4a499e5ee25c3ebb926642e935e63c094bbf18d9730835d16e95f1e53ec653dba615b3e9f6fd265f993a8f9a8e58a3794dc64f71a9ba51d12d28f343ca9ff4128cc99bacd16a88be6f3a0924743a0ea2d92f3666f2e981da31eb247eb5fb14c268d0c179c8a63dfecb2d8ca15fb10d742c28de7e89d567b8ca15fee2cd6d605ad57c860b00cd8647fd5c2b896d5f05a3e9f309fc0bd4ffcaa29a7feb68ee5731ce513dc24e98789d8171657f9351f2aa4d7edf))
(br 192
(br 169
(pk 8 27 0x144b651ac6c32d3e343b5c57ce77d1ae8d610ce3c33a3146ddaa945e36bf78d7a36fccb519321cfb4682cc45ffd510f90e325e3e8bd7e5f6555da4fc7c71dea3527e3b5936b58ce0d26ba376b4cf6ac8e4f2fba5de37b0db516b64bb877ed4657ce999a1db2fbbf49b0b35efc25fe83eef3d82c5a1bb19aeaa5d90ebb5141c6b3d99e394496872be9a735fba651a9978f2bf0552f6b751f68c53639744dd735e6ce3995f81d9798927968f522d8e9fd3a9eccc5a61e51da2f16cb48442f4d309f775c65c7c7cbb555fb89e3936f83b3eebabe35a9ed96d44ba3c9ab586ee3a6e0f61a1c53eed54a34d4f60ef68c75253d76316d4a51e877dd9bcfa0463d2537e4c8f1c9789)
(pk 8 24 0x3bdcd1e9bd3ea6a34641f1cf8854621231dacafed8f6babf0ce5825ae2f330bdaf0e55039a5adb5cf1c994a99ee32bf4fd7cc1b39caadb4383ff4739e34102a8d6c9ee4ba18b53e20ba661eab51f40e154bef0e7de6202b890ed619520f864205e5c867b9ed2eba9f028b70433d35adc733a20637f8e1cf75f5d974b6e398d28e43ecaea6f00b5c4e0b0ed2617ce4fbfb731755f83de77896fb09f556e8c4f62d1ac642a9befc12b592e15251e0abe9b4fdfb43086baa49f3be0bc641bf3b3bb0f8e69361aed440fc1cb288cafceeaeefdb0caa5b30f3da6f09178e6d6f1c08ed94abe67b47ba7c3304b6bb814af3f7d3298224b7112d0d26df))
(br 174
(pk 8 22 0x1b4b5ae12128f7db32d96d4a5ceef139ee326d4b0ca4bf61253295fb29766e3cbc5cc7b47d7e07ff67947a691e292f9f1ce7eed6ea657d6d6f85f9a778ea0b4d9f7577fb6d4dec62f51668275db53a3f63b767518f640a19a2152885bfc236f934e7d7cd9b3f0f274428adf9f4b6dbca2dba8f2bf7f81402db13a163cf67d0b196fd49b744966d8498c8116814f76b0e91e275ccb3ecdcb)
(br 178
(pk 8 26 0x3978fc7b632bb47bfc0344a6259468d6044ed97fa3fef79b79677a0ba9b61b36dcecd7106b39eecbb6bbbd75f74fb0e9b3eed6cb6a125bbfaaf3a10ed90ad13b02c6daeffb7e1348fa59d5ac0a5af883e2ea5cb5fe703eaf12497deff6db346a241d0aaeb5d96a257ab2bb521743b377e94afc4b82153f7f74da0fc7c6cbf63b87e39b50b1461dfcc96820f8da60b6d7e156355687293becad1dc163b0e50f1eff21f472f0cbe681fda826d9912f96e2413b3781eeb65a496f225c5fae75c40b52c0805fe18e74a40287a21d65dac2f532d6027e9dd4bad6a274dd00e766d2716925c166a148e18ce9341f5592ed76d4af32eec4d35f4de0b0e98dda5e3bad73aaed5f271d54cc091cd7db7fe5)
(pk 8 32 0xd6c681537af95f4906bef515790a472c42265633a9e39f06ce70ea43890ce1b6a636d0c93f125e7edf425794d996a779ad371ddf2e5a4b6e9f1d7d9a74e328e1d5218fbeac358ced936f1d7cc657cd63283b2d2483b3482f447618eef758d3efed6990257c8c72e77e8e77ed9482d37a71a151f4b047929dfa38ca68c7e3865757e2fccf717e6cb49d739d9a748fef292ee0e65089e3c68f71192c639f5dc9bd6a3191f7eef37424a6ce75c9bad544253a7dd2ff5cf6da271ac17fb1e3491aebe0bdeedf2fcf713a7f2852c6124de1d2f294b271f151012a692f42f60e1def7edfea3f440d7cfbaee89a44eff512399821ad87a148f4f88fb67788f9d5d259beacbf69a1f047bb41268769fad36fb1c5d2bb97da08769bd8675f9d2562206ad9657b8e5d5ff4d6b))))))))
(br 117
(br 172
(br 115
(pk 8 33 0x43dc851a21ccdc9bac302c96be37d2d26aeb4c65d49723a6eb289d56fdb1cb900372f394b718e89fdc8e8fec3af87326b768ebf97892dceb4871b8ae37dee8c03dbe52acb0da39df7ecc37b0dd26638057fcb1dffe6165195fad6a3792ec6f56a72bb1ddbed6987181e933c8ea5e329cd3c7952c0dca0e5caec9a4b9b30d339de3398cb2a4c75d6c098d521cbcaf99d72dfb68ebfa8dfa3fcf372a7b294f3a9305c6b15db02d1d7f41c390e69e3ae37779625fecda9796ba33d8d50e521b8ec0cdc8e5c34c7f37ca5624b5fd875f1dccba315e4c0dd5d8e3bfb6d6876273cb28f357bd)
(br 136
(pk 7 23 0xae320b029fe38c4f760171d5ab644b791a9469a7fdbca416f629d68964985b8e74535602e4cea5e71d547bca71011bf9556f7eccbd1ce9699c8977ba397fa0be4a3ad6bec38aa5f9976ca3e056b4761cab02e50e6de3d858d4caa4527b63ed328772c16e237)
(br 94
(pk 7 18 0x494fbfb29f467524c1e571be02c09fb653251949d77a207ca33378a39f8e5ad7d2f0c9977ad90453760546aef6cfdbd85f9a6689fb8e64a9bebed69543b7d51ffff95caffec0a312be74fbad3c8ab6f3eda619da2f3e9b61f3a9be3ada805ad7edd6afc6c3b3677a1ca93eb6cfe7bb9)
(pk 9 27 0x2de1b892fd572be6e33fd8e0b5fcf227facb7edd999716ffdaab5a5bedb7b3f0fb961bb9955bda32dd72646fbf6d6b6c7351fdca874d9127f556b72cd0ae99359adeadeafbb35fdadb99f97872fd95769467f9760d37668ac37655038bc7557737e79bcd6e19eca402e59b772616d3fdccae02a18326157932b8ceaaf9d15f3433c99ecda734bcbe61cdca077edb215a5cad27fbdf669c7156f66e03bffb97d51aecc3c082fdf66f88ebe6273dbc9ba937b8373f972cb7eefe0f3fc3b1bf4636d4f39374eacd5bdfe7f8ec323b8d49679d6f6b5fe7b9e4ea572f5185657de86e6ddfc3337efb3357f7b1f4c7576d3e96edf3a9bc3a5b83dc5b4a4569629bf97fff139e371cc9e3db32d75a71d7de58739bbcbac49ac0bfd56d69c732bfa6fca3c9565ee2a37bfb8193f31e7e064d1dc63f463a594fd681e17819e7db0c7fad68c49ce4376f4399281d9cab8c66ca928113bb479c5ef63ffe81e3acb960e4aecb3cb6b1cd46fdbc9f818eb5a570ed6f65e181dd6b0a97b1d2518f3f5bc375fdadcabf618e6aab721bf7726b2c4edb650bee4decdd564b7d93bf))))
(br 187
(br 136
(pk 8 25 0x2fc63a8db61d86737bbd0e0af6efe2f866bef65fa92fc25fa57abbadaec324b690ec5f50892661f35d4390e2f92cbaeb19fd13549437f3e9eebe2e808b7d3c92573d805760500574a66f3a5f97db98638a8ad540b0fad67dcc25d6d88d339bb77219cd5f1fc9abf857193bde29052be563d9397fab2ac995a8c978fab7dac79ce80df7e13ed439431fccb7320e8e5f95906fe2bf1d5f2af124cf3954bf6cfd26fcb5d8ef9a86afa166598cce3525b0dc70eaeaedb51aede659254fe9ed1cf3b8e4b0dcc75daacf6cb8745d2f0102d4ed)
(br 115
(pk 8 29 0x2bfde65efb79ce4eb3f339d43f4ef5f624808769e7be2705c60e9cbbe0ec144b8e71daf9a847a49d5bb0d1b60402cb0286f7cc5cbe9d37c7f39afe1c3a0532fbd1cefbb62e996740a356f68c052eff925438be4972ca3dead32ec76ff5f9eedb3be63924baf636eeeb515f356d804cbab29f9ef91ebbff53e8d6d41932d971dd813deec86bf6d4baa331d4819effa67cea344d3ef3aeb1bae70e73a49b09ee51a92ed4f43974df692797effada867fedb19676feee56abbde8cba8cc753c65cc867fdb6de82864cef7c1f779d5a8cb6e3db5635fe5d353f6b11fd7fb706b6ea351a8f2eb9872bb2953c025d438bedef8d5fe7ddbeae2eff65d4fdb52eedc6a52a31caa8ad4b975243779ba5d67e63abf1277d8ea976d247bce7253f7a012f)
(br 94
(pk 7 25 0xce3275046a32eb5c980af39eec0b3556414324c51a19276b3261eb1cfc41dfa63bf3eabe4e3aed4009d3dae59a2771607bc61aed1e77640e5d466be7f0fffe38d7d9a9b9ce2b5add6935fa09ac6749a0be8763e1feee7bbfd7edf3357eef7f8867f73208eafcf70ff5fbf9815fc65feb78577e57f7ab9db)
(pk 9 30 0x8f4deda8d6c33dbf38d4aa7d5cd18fa815c8d6e3aaccbb6b6f18171fabb9ec6aef6d997571f6de0b8cea5e77adefe012eeb76f9772ac2d696e762058e58cfadfb731c636dbd97f5504dfa677208f3e7f49b7eb91fc471390d05760557ddfc5bd2be57cd36c6ddbd8d378be356cb0cc757d72bbda7d318d5863bac74def1b6a7418eeaff391aab50ea5db6f2edab7aafb346b02b6979d672f2bc475890cefbbc3af62755bfd5f5b8d65bb7d5a8146fb182e33bf7a39ae44abb49972ef5dbcba0f166d18c77d3984adb57ccee2e9adcdf1fc3ae9998c66b0cffc4e5cf7ab549aecffcd3de6ef38e7735ded9b6372ff276639744e4377ba60f8865640864c6b7bf95f5ff893431efe097f3f96edf3eb6ccc6ddbafc86331748eaf9bece5fd18ce738d5dec37ec56e20fadd7f4119b90668faeee4e69bc56f70e6bb51bdc7fcd1cdc5b23599ccdf19f6fcc7372e45ed96d2bd5f37f7a2fd06e432ce04523adcaf0c7bf179ba0571416f871947b55da4ca3cd1be57ad6c63fafe0157cecfccb51a9))))
(br 197
(br 136
(pk 8 23 0x1cdb5c5567b51f5b8aacce82570dc0f99c8e431fcc3b5b8e4b323c89efe1fe9665b5b8d0ee380aaeab65c7dd7f0cff81f5fce8d7ad1cc76be1aca333810fbb4969b9eef27b715bce2b490ca79d57c6b4de57492ffb60ea5b8984eb6727e259fefe51a18742d56db2ff5f9331a05eb46718ad6961d551a937d1882e6b5aad623113fd35afb0e6d1acbcfa537f104d7810bffce2ae179f75ac0b718c0fd6b50fb5c42f6ee27104cff6b2351ce6e1dbf72eeae6433b6c3bf)
(pk 9 29 0x377d3653763bf69bc724d5186b6d7d35acd2f1ecf2737d6068ce2ae35a6b33d6467c30ecdd74127eaeb5abbad664ca5dcc9f685b56056f1384ad909d36e419a3b70d5be17a2be5dfc359376cca028c877738f2c62f02ec432cad9da1e4cc1730ff373eb7cda6b09bbdde528e01d77193eecb5fcc2bb6d4ae359d1269b9d6735a026d31b7ab5a6e65c02359be4e37c73afa18f7059853789d5643cd29e1c937fa5ee9934736750866d6c30e6dcaa577f85773b7904d5460cdbdc9776fa6f0ff323afdfdbf85ed6bfcaab7a8cd77e5b99f6e7e23cbc2f4d5ca3ebebb5ad6f53ccbba89c35aeaad8110f88d95197df8ded1cde57c3b9aae1d637f89bd7caadf1764c37d2674e67f2fd5f2be76fe2a8f2bf1d49a4b46011f351a497f9ecc97e6f8a4cb2867f637de57f2bfb29bf6873637dfa6e29f26bb24a8d0e33dcae524bb64e97f6f24d8cdf36476feaf8a7295f3fbffe994655fdb87))
(br 192
(br 134
(pk 8 29 0xbb8c4c92de5dc3c3208bbd9db8bfebe10e64dd3ddc51f3151822e1f5e95f2395f2593aac31b103eb73df1d559e55e57d0cafed8620f8e90cc273b6c1431853a674cc2e277ad8d2beef4d1e764f18f29b6b05d2f495765272353daded6b6a4348e8cd189765cbf8f0e7a3c08bf4be59770135c7466be32c7264759d9e76c8156b790c9de0ae1e73afd6b17ff9f5771901e11f5c4f5f8201f7ea101e6bffafcf389d6f1f329fa51c78813ec07ed0ddb521d58676ccc5b9926815815f80758ad6eb6dc992647c99f72be0d7aafa69bcb927d347db2614dc39e6e11589bac69350a5dc9d56e213bdd8128db2334323ffc9647d6f7edf)
(br 113
(pk 7 16 0x32fa39e0ab8cc3c4eab08fb62edac2765c17bcbce6ebbc82630a9340a5b80e1e4c9d0edadd66da1abe1d6fc9864324edb330a60e2d70719978dfaf8087455ad27756b932c4257379712cd625f6c64eb2fb33075f63e7d3382411920858dcdfbf)
(br 92
(pk 7 21 0x2fd69ad5d258165f38f966b6de2eabb6cab17ed6104bc1e41e5f1eba1d9975b95f467fd7c07963048346419347c5f57dc5be32e826e8cb2e9cb7c5f0ba79c3b77adc96cb494777fbf7471edbd710d464b8d23553d42c31ddfbd741db65219dadc76c8043b6b6ecaf9265e0fa0ad35ae1c5f836ff74fac07805feef335b91f5f1de6f)
(pk 9 28 0x12efcdf26e03c32e726cec627bb8788ee99266f8442aea8f6c8d50e5205dbc37185be57197931bf460128d478c4bb378966f8ec5f044d5f349f59d1977d606be0aed857a36d63cdd90e439c86e7531db48f9abebb3efecbada8660e35ac5561ca8dad25854dd47caabb42b6aafafdbedbd70370cc9bcbb8afd816cdf3ef1b4bf69bd2ffc4e1d3a705d65bd887788c64e7d39aedad518e6bae2272ffacc816bf712689d63de75976ef25c2a8235a8dfebab15beb81d0b730ddd64d578676c3239c7935f5d6276cb6c635f0c81fbf3adcdfebb5bb6dde272ef8a7f37874ba25ddf25374f3b02419358875343a16ff13b6c8e0ef138dfaddb63561a843751dac73afc3b259f7635420ed1f2fb07d7e046bfae5f859350a0512f889dbf963ea6f5f365b5c3732e8c79dbe9a66b4055f0e74ba3e43759be37ebe7b847ef4dd7f1e75b6ab33))))
(br 159
(pk 7 19 0xf2e9bf7bdddecb6d57ee58a5cf7cb977896dcd743935bd6d35aee6b193dd6f1dc1b2ea6f05b2db414ef272dc64e7139f702dac3ddcdb2b75cdfc02dc8220d9ce4b90ef7ca3989d8c4b5fefcef36b9d585f07)
(br 105
(pk 8 25 0x719f9ee31e54f3e5797f81e4b32dba1d722be8547a096bcb32bfbf66126eb8655c53ee4b7cb2e59755b89ccf39730ebf935b26141db7bc5ac87929ce82bb98faefd8c73f2d2d937473e2743c9d635d3713ceeb558ef1d7975dd3f55a858175eb875e4c8f2c6198741dff37064775dbe4083674cb9d7b05621296203bbcf74dde5d1138e34398cb2e08e71eb10958d7f725a9ee96e994f65b6874361294876858deb0742513b64bd056b992d55685ab8bbdd3dc619b584e9a5bccb2f44e8fbf8bf8cf59cd567be27778bdfea1d717fcb0ca5a6ed758db9ae838e51eb7b02ff7187328a1824b7fbb332576342532b6ebf87534fba5f1ef938c7d9b910b5e2dfbf)
(pk 9 33 0x10537814cb02e8efdad361b5dbd3bed94956219ab2697f7f12fd66f8ef3372328cbbb992eeba81374fb9ce05cdc11097ae09077595ee201d0ac686c32b30c959bf15196650777440e8e41066082276e46eb5cc67ddc507013ad0bfe75a5cd7239375cb2d5847faefc9c39cd35c4b3bde32f58287faeb8e259782efc0feb907892e6b0374ea59b347dde47b0b342502b5e0854bfff1383e37729b6ac3af725c659b89d1f2b88e7bf1731ae75bec74383949134bfa1ce724a873ab70eb7c3b8fd75bc1d879bc92bf6a1604a50e2f4deff13b99ff4f1b8ce5fb5093556da576b7b2dfeb75fcdf9f83d8c09919708aecd7eeeb02c943b7f8f0763f7a00d891e6bae2fdc90e652fda6d8384961a9ec0a8479ff6736d75d37b642fff710ecfda3897071cfb4a58e1a832e0ff7994dca4326bae77c399fb88653537b65feeb41cc6196fab8c23a276d75a6f9b5f0754b65c9a155089cbacae2ab20fb4f743dac479780f523914b2d777ee0e5f97f1ecae2cb39ff95aa3ffbaec078beb8c7fc7bce3ce83dbc3e6decfc82d95fd6f5ca3c72775fb7faee1c73bfd07af9ff9a025820457b8bc0b1eef7ed3f68e25ffafe77938afc7b7cff1cc39df561978fdead7afad)))))))
(br 112
(br 136
(br 197
(pk 8 28 0x4786d29b2e1dab2397325c7b759e9b4ca7cbc74497f61dfd2fe2395e3a465fc3ca4c3b3d8e52cf50a8f9251e0edcccecb2ea087c1a9ec5d8fbcb159617ff87584fa4794bb955441dbf65d4b0d48d96370d4b3564ea6739bfd6f1c87abbb5acaeb49a7cbc2331c741ed43a0f9c7bfade5e3dfcee9342a27429ed1eab029454aeee2c0a6e2f3dcce570550d62936301f412f3dcf64d75afe232d90a64aecd510325989623d2aa0b348ff58960c375fc74b6cb11df84e5fc8f550fed905d6cd4dd56b10aaee32d6a1462e2ca432e8d40f9eafce736c3)
(pk 8 22 0x10c1b9ebf395e6d6b7bc0a9ea095fd668efb9b56cbf6324d558636bad9d45379987baebacaf0ec33639b0a6e639d1db3ac8c779df26db3d758ccf71548e8f412d95e1f0cca34e5cd219a49f9eea6f7ec3b09dbee80aaeb38d31195e8255fa4904dfa4b1dc3b47ce6e249978a8ebacf77f12e4b75beeb6695ee8e5c73e3948ca3d057f3195e49619896f1c98175233e9cc10ecdf7366d5745de39ec9bcbba383b1b83266bfb6a250dc66ffef5f8bace3d36b9867d61ee6e586d77d96647444fdefee3bf6aac3209ec8345c4bc5bfe85eef31ae954c76185e3b28adf37c985e149986a73b43aea317edfee39ed86554d97cd920bbd7e335b8f15ca34c71fb60cdae3e5))
(br 171
(pk 9 23 0x1970bab62e8bace0aa59812b61dbf68aec70baaef6ff00cd5b4aeacb6aca2b1767ed91c978f65b9be6a0f154f4320679cb6757f8ecf1a51cae065d15afe33db01aaaf98e4df499ec56c6f3a9ab8e79508beca1d9180c66258abbdc73a8bb057f2d2de1bb6c1b1e8ac3b17d966c365b60c3b3dbf6393501e19e5fe55189d45e2b8f0f462415b0b499a3c192c562f2abfd4db98c965ffac2b9abcedc6274f96e6fb380cbd0adcc0f1882b737f9498d95a38c4df1186c3970a4d812f0df2b491744796179241587ce671c1bf6ff51aba75a5b2c4617dfc0f824f9c56ec7de07c78c0cec139a144eef01ed49836661cb65c2295fcccb717935d679f2b470e4c74b01f9611fecf41e8c596dc57b7f46588c1adcc336a66db5b8bde703d26659eb28bacb5b81e5f06e5d0d995492fe198a9e41b17ccf3f36cae6f)
(br 102
(pk 7 25 0xcb75869974078aa6e315fc6b32db72cbac6f564ea317fb6bde2f297d15e9f9e4ba34c068132ce90d94be65b06ccc2d8dc66522f3a855f5946257ec93f49054d98f7f8ee4bb276ca9cecd7175dfdcc0eef38bc078ddcd37571a7e66bdc4bfa33619e9b47ba5623)
(br 73
(pk 8 27 0x9311adedb2b82faa9d4d477298e45e17bdb2c73178f7a2757d3ee3b0bf0d04e6273fccb695d3dd7ba930290d77066bac30aad864bbb620aeb69204e5c11d743639b6caaaf20b6bee39989ec1d93eb1ccf4a36e2b9adda1771bcb7aaad317bffe9d4631d833fbd67d3ab1cfb77067b6fb9f545b6b62eefbecf1c599de8223836b719138cb57ba8fddb9f6eb736198ceb3d2077dc93154b0f73ee661d199ea6e5b9ee327dd8aff6d5778217c78650c2f930cc9fa1c0b7d9c51aa2ba49a88becb5bbd8577b9bafe732a9963b27c8d9a4dffd1e0ef2a9)
(pk 9 29 0x6d30f2b9e44eff5bd26053bcafe3175543b362afd0b3ef853025e47d0208f456f1692eb7dbdefaff3fc6b16ed8e51e36edcd9f75246d1ba98c72aab8aa6d40fb79a6dda9b4aacb85d4b29b6814bdc4186d845c3b472827e75b6c80cb6ce0d8e9987097902e28f5fc1974dbc6f1d3165368bc353dd4476de17ddd0a8f95c1dfd3f6aa7a7ed866b575b4836490e5c5be398ec2fb7172ebab702f73aebeed106dc5a39be198bc2f0319b3b2cea84c7f482b77ddb48365ebe61cc3e92e293019957ac6befa14394d1cc6e06d543adf2db0d6e56399056ececb0a840b995856df5096d866213e725e356d7f98d42c337f2819ed16667b7366e6ef2ddba33988363f7b73407373eeca2bdb0ba6f9e60935c2af48c23836392bc3b3f81dedabd1883e2337cf44bbbc741f38077326806eedb86751ce39881f198f74238539ed856922488e0846e10edb6cb3d1548e1778efd927879b7fdc778ea856f25d94f2f70ec2bdb08e6cc65b98b69256eff3f17f3deb29)))))
(br 172
(br 97
(br 136
(pk 7 28 0x68f461ca9e3caaafff43b0ddae2f805ad077760f60c5f31df4721da58c7fca2fb565f346c5f1ccd8bf92a075a7f427236686edaa88d4ced932cced91ca4e8d562f833c805767b8706f863afecde39dd34da36a340eb58bec31c836cd3326f8eda15a4caa7b199df0ddc70bf9abb02b69788f97bee5)
(br 115
(pk 8 37 0x5dab3d207b69276be6015ddad1a8f745f5cb7cea15fb95f83e7263ac577333c9271b47cf6c332f4776677db8c7728aedb55a847bd51a77cf6517528d8e3daee3637e3e3df6651119cd1bbe60ee726a11e8e011ef0d5c51b7d1157731c6a5368e4b11db8cf6c30eceabf46c02793be3bd58f6a35d8669f230e4d57e790effc6f8dfa39b35a37d5c661ef91dc8aea31f3a9963b68e1980cbed0b967bcdfd057ddffa275c8141b6b0c23de9f5d49bda9e493353697cf60128d8745ad870aecba33cae46e1763a2ab58324b0ead4f774d7cd0b7f22288d1b15f4b9cad6519d1ee9e4a3a3944bec324e1d7f5caa8aabb65e51f594e4ea795d8043b6f493b6e368e3bafe1bb5ab92f)
(pk 8 39 0xacbe7467b836d5ac5f2fb61a4d3785fc71f78eb7805862faa86ecad68ef93ea3cb53cce2707f55f6b4d1cd43732f6a00d22b37af74533dd0274f88dfb963b32e880746724df6f0e7645f71cf24959a5e3c88f7a15e8c042f19495adc323eafed36bee524aa3553d9961da355b286eda94d9ade805869bc46da793d9f5b56b4be4e1c92abeab653db0dad364bee44de535bcaaab060132db595b5236b43b3c8beecfa7b4dea33325bfc3dd1b35457f11946aa17c387617cde2adc804499ee8d9a355721c72cad9c337a235c97cffbb0ccb4332168f2d365da6fda0f)))
(br 110
(pk 0 0 0x0)
(br 102
(pk 9 30 0x1962a3a2f29925ff3dc4665ef58dea263bfbdfd469bbacce0d9ec7fb7a92bfbaec73a20ae5dfcfba6e6706d467b07849d1879fee5b6d3e616dbf3388e65d7ca3bb188a34942dfee314f86fa398eab1d6f9b98f73fefc730665d71a4cf77f05472fb2962b2fc7ba5fdeec34dccea3ca97cd460dd5c1b9f8d1e9e29aba4d861d8d44b1d03dd6bddbb28cf74be6f671fee7d5fc64bcfef5655dbc5fd265f442f5d8dc17b6aab5f36cade0c1b63486a29fb0f682b960e46dfeac94c77119ec0f3fdf5b5955660e9f925d91986997c1fcbccb327528dbd5755bf395fdb15ffc92d15bc51ab53ac1c95b4b2acadb1eebf383f362f768c8c3f9b546795d8bd44a613a6ffd6f81cffab6557baecc3b73088b7796a08b5f6d903a058115ba62f50aa392b2a9b7e75bc3b07c46bddfa08fea6dd6a2da2fb0ef988f9d398acda6f9dbd53d86ecd7ba3dd74c4711af9bf398833bd79f3dfc1897d4633256853cfbb5467928e6c0a5700b6d6fcb04f5f23150edf317c6c23bf3aad495abfbd83fa076d81a8afe9ba4d9bfddf47ba9f86a46f68da5356b77f545d99f437acba65f329d6542bd7f7a7f732b8cd8be8c57f6a6dec8da8ef742fdf328cfbd205547fce06987)
(pk 8 22 0x6d2fbfbaf98e5b477c0f3528ef51b7ec395ddc883a599d95d9abf867fdfc7729ebb8ebba6ebf1afb671c8d72658f7d71697e7732ddf35f6f7a6f573b216b38cb356cb1c3aebb8526b9a236f87fcef6caec77119d60e03d96675157c7fdcaef5c56df46c364aff09ca58f757cd6b2fd074957cc47a39779501f7ba1cb0ce5c6f99d951cbfbbad079320706726bb06d45feefd70e7fba0e4720eaf95d1ab87edd75cdf51b02c51be1c8d32d53cdbc371c07ed6576677c775dd375f8eca36535caf726ba9a9e2b17dad5141db465eedd994547a387771f84ca3bdfcbb298f98eeca015fff8dfde978bb16befcb15a4cd76f8bd5c7bab784786ab4d94dc251da8d805ad6587))))
(br 136
(pk 8 25 0x31d254ddd4751d1d72e9e15564cb3c60230d71b6eed3f36d767729eefe253f3415230d68f8d965b4691ee9c7aca7d1afe231dd0e63a7ceaba3aafc2ecebce63cb3acc7812fc3f7716dfd3e9f72cf9b6a36d5c01ef75afc66dab0c6acdff1050dde6395e2b4fafd7f00b0c6a15c725604f77dbb31d46013275669787764afbe8f99ccaf43afee2a22328f2d48bf95abdab29b99d04863375b64bcc6cd3354af9b2c464e513dafd8666beb0a7c92829f546b5711dc02cedd26351a18e5ea4475605f63b9bac669f61b02d924f2cb653c19dd978ea84afb89cf157e53eafe833eb21ebe732be8103e715bf9d61f0bb0ea15645fd99e7ceac918fba599143f546f98cbbded0bf7a324fd18b87b6a63179cdb62edfd7e5235bad44f76f)
(br 94
(pk 9 27 0x230296df9ce86acb0ac97413bd6c30b7a418f5800e5997517e7a13a649bcd0760bdca157d5e20e5aec57c4a39f1acfbfeab138088088a97ceb276ff1ac09c222a5b634dde26f7fb9b7353e827dbe619fce0aaef79de3671bd46fa75975f056889caf9ac225d55bfd3e637fba1464f77e75f3238cb3b260550b529b6a2f7e72e987a6ec34f9d3f82a7dbe6ff3e8b33acd1699d05862f1adb511a8d76ff7155a4c4fd63f95fc3db63479b17ccb8d6325dcfdb69355a18d932d6d3fda2b710addf7e6ca8dffd63dca5b47f6de6b980f77eb157e63655450aa1acbfb9765a2f15067b349369e7cf1b668b5045eba7f761e2eed4da67eab005fdc759aad54f3abb34fd42af856e1ecd2db6d6f4d33dd7588cc3e6cfa9b6c8c45e61ea27557c4617c2afdd683fe7b16d7edb7fdf33fdef7f)
(pk 9 30 0x259b31e3355d6f2940f9640f7bafa044924bda26f2db3953ed1b276e2738add6b7731eebf3840c78f3e348f3ad2db6522f2fafe3ddf61465a5afeb78bd24bfdb9f7fd3fbf0b34b39dc5d6491dc56b721a075797f364ea9fadc8fe2932932f693fb7a362b12c79f4724a365f737587d40b653eb7c147a6ca4a3732ff6f7f7cc39a074b27ecb8df9cef46c037f7f218f7335cf6c5fa5ddc5fa5e35461d64b4d286f0348ad6f70f5ba1546af24abfa3d95413da8dd37e7238bfb659af39fc2392dd6bf9b96e4b5fdd75ffee5fd466cd08a6577d1ccb5d61f74b3239d1bf39b714bf3321996747b89f65e712e6e19bfbcfc29a5b345f654e715add1e7f0bb96feede85f4b28f2adb4dc4eaf8fe815fdb2129746b79cf755afbe31518bb8d74896cd9328994dc86335e733655d3429cee22b1d6f446470f3e73b845d6b76557baaf153acfa412ffad2de70be660aff8e634dfdc5d7badd5f2bd3f022e24767)))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2.result
