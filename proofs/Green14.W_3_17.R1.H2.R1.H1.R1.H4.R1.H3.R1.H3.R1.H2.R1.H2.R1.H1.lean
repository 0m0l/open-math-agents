import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1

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

private def cellTable : Nat := 0x1000ae8002d1e077e00187000b93baee1de76e000eb000be8006e40038cebbac761d53b2ea4001260018e749d13a6e81da73e0014d000b08001e4003be00065000fd392e41ca71e00042719c5396e21cc70ce6b850007d80020c00344dfb7c701bd382de40013a0019e6e9b98002e9b86de00193000b336ada1b66ccddb64739b180070400360d7b5d000d48007e40040a0021d00115800861a869e000250000834ad21a668cd4b446a9a18000e1a067cd5b3c6b19d8000cc0009ccdb34671998001999865cd6b2d00037800244002e8c9b246519132ac84002720007a6398d8001ac000a6001b262989316c440034a0007e6198530ec218c60cc7b05000718006f4002f4bfafd000f38000a400424bdaf5000202f2bc4003b8bbaec5f1758004f1745ccbeae4601718003e40023cb7adc5c16d302b640019e0010d000c62d2b44002b4b3acc5a9658006ac003ae00060589612c6b0400264afabd000bb2baae16456cb5ab46c159800284002d0abaad000a38005c4001d0a9aa4551512aaa8400136000470003e29aa640032ca5a94539498005214851e0014b000388001794450e001905094128aa01464fca7a7d000b18005f93c4ee00117000a92729c13a4de0013f0006a26a9a4003d6000224c9318000740045a002264b92d80087c0001895a544b12980004c0001493a4c4a12525e924003c091a444c12180080c002248fa3c4811d8007540008a00034469192368c11c45e00088459158006011444c99a244d91127a88400306000a44390d8006740016c85a14431098002a4003c600080419058006990440c83a05000978003d9003fc809fc420fd80023c001587d9f5000e98006ec003e600009000021ea7a40042c799e500106800820f03bc789dd000078008a0ec3ae0020a3a8e91da740f639c7b9cc3e0e58001c8e438e000fe388e11f270400132000e1000df1ba6e0de36e00137000608007b4003fa000270010a8000540002e00002348d11a6680d433c6a99c358cd1ae6640039065994360c91b2640da31c6f98c3f0c521e6215830e000af000cd800278c02fc6097d0007a80070c000d85d9742f0b98002340036c5b96d0008716a5a0b82cc5e965000a7800504001545795c2c0ad8002cc0009a0004a2a8a9800160a829e000370001e8000bc0042051944290a114a504000b84f93c2989d8006289c26c559342b0991624c400192000b8258958002140012a001ac248911264809423e000b1000cc11a4640035c45915000b51124408e21e000770007610a424001b0419050006d800144003d03f8fd000310fa3e40038a000210000c80088c004403b8ec1e0750f23a40041e0003e1c8710e6384003ea000541b86d0de3607a1ac3d8d5000798006d06819e001cd000340ca3206618c348c4200611023008617c4b8bd00061800684001442d8b41705980031c001b82b8ac160558002fc0032a0002b0010d8000e85013c2889d000ff09a264003ee001f012849096244003942388c148458002284410c29885000b2800340400fc2087c1503d80025c000ae0005a0e8390761c4002b01b86d000ab06a1a40019a001780c831066184002da002070000d8008902c0ac16855000188000b40003c1384c0a025052124003a011845000ec0421040014c0f83c0b81d8003281c06e000e5000430320c4001a600075000f702a0a4003b40982500024800804002300781c0400d8007940039c05814030090220401601c0b80c0680505e0203c00c2e80430801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x60020200500000000000000000000000000000000, 0x59440a00000000000000000000000000000000) ∧
    ClosedState 279 (0x40020300500000000000000000000000000000000, 0x20059440a00000000000000000000000000000000) ∧
    ClosedState 279 (0x40020200500010000000000000000000000000000, 0x20059540a00000000000000000000000000000000) :=
⟨(br 139
(br 172
(br 187
(br 165
(pk 8 24 0x1ae3fafb9c8f1bc2fa763ae9c8f153fb9f1211f20a9707779834855f82654081f8b4852486e6a6ce6a918c8c9e6242dd5214c04db60058226e510b393c7560c532984a1b2bb3c2340da3167141b84d0241485bab462123090be60280aaa59d435c93afdc841a6a667c5c6f2cdaf167ef25ba2d7294309b7443002099852e67c112b059b8f48c6788d9467a3ccff8b215cad18347c4a0fc572d5481337a86430244b8b59abc09b3f334e809d48284782fdd5526530155)
(pk 9 26 0x38e2884a25a753386ddbc14b8d693ae2a697cf62ddd10b3c13118b5a571eb5b7572f34d195714e7a4700140ccf11995546b1688d033285aede0859eba111aaddc16eeb0104c8bf1673f8371eb5c4982d74eeeda8a5cca513a820fdc56e96aea9e335d08d7fc58935eee60a06aa17bb3b011f0fea2c1f8904ea42ed8371852e2199e6540c26c430a2609085798860db3a060dfe81b0491a510bd5e69a118998c13faed9fcd2ba5ca3ae6024a651e9e26dc46afa3d25db0f994c18a04d57752e45f8847e65e2789e26cef2a343188c4614f13e5f3aa6901478c4367b1e227a546e50e5c5b64a2411bcc2848a82670fa371e954c7e225470e34f59f5c17c1ff604b467c705036378008867b1144704ff9d2e6784c6be0aa88e7a7984dea818f5345b774bc30b2a8650fe82695cc354fd06cd7492ae735dcdde57e5c7da1bda06517d636c328c0a00c3b8a3eaaa5197101819f7bc55730491a512a4be898fb66b7b0d721cfc8ae4176c81babd45d12d131a055f779465cfb24d7132c2238dc46ee52ae00c724157daec5fb89e24cf118f5e68f657c471b1c1af))
(br 171
(pk 7 19 0xf43a4a26ef29e552e7fc95ea12c98dc4dc55c54834264a7a10e6c584af4ff39c6550d083a13d4c2af957a5ed4c9dc109e81f3f120569c6bb357e5c13dd035d697be2dd6a626e4133ce6f314972a94e4bdc99e4abe46f2fb53d7338a7552b)
(pk 9 28 0x113290c231e679249dd9b277ca76f05f495baaa96a6f5099b779cc7706d1b85f15532424e6ef777927aebe3ee70bed4c9e84ebb924aae3c91aa9728a1a5c87455e49575c10c479dc6f8b75ae39c7f981de6de655ce64106ee37946edd2597157301797d8114e11f450360897f70daee23c374392f209ed855ee4f447c92540df614429b0a90a76cf5e43b93ab9d5c06f572b183db9714ee676d6c458f2dbca8660cb8bdba794ba866babe76819943d23408acdd5b2bd29c74baae6b89871f8c743e43553e225b94d213b7e5825cee910aafb4e3b82d93148bfef6d657c97c448dcaa233291beb9eb74d3bd8d86bfe69a0eed6ef04a2f88c866b2ab8e421eea65baae0be3e0bfd60abd7a52216867b2108f75340def3ec53bca7d7f2598f7435177abe1d0770457a5eb16d0460cd8f9361b8475dbb2e03bd7abfe656cf05f33c8e77a2b05436eadfe4efce83ff5a912fb6ea2b54ad77d85f13ea16a557080a789d86e8acc46d499effd4cff46e44af60a2f98437d50d148f5f0abc6eff77bbdc1b31b52b3442beaeeaf90bd9a9a8b0cacaf215cb5df48ece9ec3e8b1e113cf99acf6ef57e5cff1aafb034b957202afc90f)))
(br 184
(br 122
(pk 9 28 0xe330ba62781f10ed44f4b2fbec236c0044f6b1e2bd00326eeb203a60d25faf746e23496e78771d3ac9e721043d0287c01834b6006c5d639492ae3ac6fe341f003ef19e8c1dff0978d77208cc3bbe2ff7461abc6edd7286a98485a97a9bef35a374a410cf4c65f1258fb69ee29e6779e41f92f8a7c51e6852fe8fb0eba2893ae8b358d8c885343de28db41198d3d7cdde61ee329e1ef2e1e97e3e97e8cd70e674a98e53e552aff689c6fbdb1ea3fcf5ec95e4a7513cc2b99438775df425fce1110968bdeeabc58dbbdc3b8a9856652ffa854c035146e9b5f9d438ebcf3575cad936ef5c8cca264728dd2875ef16dea641df712943af8cc5d457a84a3777bfdec6b0e92a86a2fe2609beba33ab4d2e6b7a98d9eb6b8cedf7b8e534ea8f8374f86694fe2d7932c0c07fa36c5ee8dcf6aebc685ef030925f1eb8c5a3932849f6863aff27e88d64f8efd842597b8d350316a895321903194bd35698b481e572086f3ef4619f8829d28ccf9eecdc4a7af7a692fc0cca1b865e496a1f6c45bf8214b1ea377b26fa9ea9472a1896a2638a51199207221b6b6ef1323)
(br 164
(pk 8 23 0x960fcdd0cb7ba6c9600e89abbee0eeb7a534c3ad7af8ebcf5e513598ac218d0d1eaa672a9291934d65531132691f435bf9e3e2d681209cdf41a8e946f4d9194328735af1ad02afeb86b63d5c63414b6c09b1e7495ec28dad0cc43e57f5d25d6ce96d89bd2f844b2be8a53cede0efab9f79725dadaea191b1984d36f667f31192a88a61f07c7900c46b5877077795533a5b131bfac6b2b2057e0fb1b783e1dd1b92d6f923cd57e8e3ae4e623516b1ee4ad1be8d7c23594de63595a6d1eb79841f06afc431b8ac81a247a5f926d99)
(br 171
(pk 9 22 0x8a5c899433d55457ba84c72f5b90ee8a0fcde714ece9b4a2bf3f915740d7a4aa241329cdea3d15bca10449f4319ee51ba8abfe343b945db6545098108937c0eb8aaeb1f52c0d143e6b28eb95dff6a845ead720b2c0ebdea127575c7a335e240daf037276c2c3db2ae7209ab0283ae67a8ee6ba14bc2f7fa6d8a4ba65bdd52e5c2ce6b0fb26f775b5481ac275add9d3c80a46fab9fea73d481fa6719f90fa51584a4f7fdcc909fa67dc46efdd655cb7c6eaf8603c7f529c00daa932f991aa797ab5727e7205d497dea757376df503f89d635e989697e372c5bed45aeceea3c57740afc71a86018f8ebf11c20193d7e0db546b926a91725874d945a3db360bd9c266b33d7afdf16bbac89723c5152f192e6057ebd7c4d529a30ee9b501fa870d7c7288c87da71dd78ade00c13251cade331af5c7a1fb92be450328a5833af6be70e68430e9badcf40cfe218e49ece41111d3aa3311bf24ad7115760473e04fe13978af97a6b7dee5406584b92225c9357b52fede9a81f4e69dc703ff7b7bd0cb97597)
(br 178
(pk 9 29 0x26652e7536eb902afd326c1f445abd1379ed344d3e2d3ee45b4d455335fc82b8586d4c89bd3631f7a25adbe864f84e066b8f665436b081979b26daa36c1b6032df1bbe23575dc6ef740c7c6d212ae8f3587da77260209d79fc9be8bc83bc6813ea7b8500d9733fdb327f07fc9d49f0febb8c8d0ea9f4b944ea4b35d796da87725ceba51723a14336d1f721d29c1b218f61a3d3523251a1a5f69452bcc81758341b1f03c9bc345af2812795779a3c3ee1413d73328af5e68ddd63dcb7cdbbdc3baba0f2583740df110136868775a358e7b1d637368bc9ef3368866d82feb574da1e2633abb43299ae4ff250c8dd80e88f8266bfc5436b16c534cb6d374503674821bdd1eea8c23a1dc6667bd06d8ecbec02116352f3f9dee8b33d0dc6630cfa63b348196dbbdcc7140021dd705ee1ef444f0de2ba9db3aae5aea1d79b4c902eda16501f366328cce3313146f4a3331a5390baa13a209da87b77a531a2c9aff81fe250e2944268ddf15acd0944dfe638195fa62c27ef033ee370cc2dcfa6f1a575aa698e96bfef892fc512b3a6a28988a8ba2643577f7dddb31ad56f7542ec0d432068464631dd2f6523)
(br 199
(pk 8 20 0x3adf5e46b75ebe72a838ce88cafe19a583ba5f06e333aa37da1281944ca0d006ef75e2f56d4fbc92e29166d6f4084698c9675a2b8497f41236e044471e04e3cd874fed70f1173b5f6d0c3928714aa1d76d033d7c9fd3e6577b919eace9b6363925a0675f0cb9431976d7ed4df14bb393c7d0f7c5db1d26ede799370cfaefe1d032df027c5c69b5e2ce4ba05fc65037dda35c392df1678a848f07b79e73b95a6a2c06d5c6743259afd669ed38c770e7c6eb001ef3c8cc373ebca5e9f514d1993d9d409940ce36d39cba5)
(pk 9 30 0xa706daae1dcef70d95329f69b66cca602b8b0f665433ccd9190413ed871b77ce4f9f1bd8146d1ea06f7e83b88cac1326e46fe61b6418f0ca38da159b64d87899b75c11c6f033ec7847a63a8ca072e6de3329033d25e043ddf6862370f202da1dc01a6c6aa59e71e7f40c765f01eda2636dae33479954369c54dae47faf6a600281879d4af63464f2bee2d354308e3c8e7d810c95b84c044dd9c1a55c31c0f66d7a1e07c781ba791e7b881a79b75e9a3314ec064da16860ca371b62d113f91a1042648cea0dc6dda8ef0770cda862975ac75755e9f1184d87dea62d3e55c56ceac5a11b633130390236f388e281eaf1ca6a049e754550f4e5f04c0f1e4ccbc2ba88491a041a77f08aca6579cd465dae17a8ad4dcf7d191373db3a883c6e26a1a7c33a1ea775cd9c7f25bd362af443bac5836d48db7192c262b07af16903198126e5c7f19bceb9e478a5c46af50df74f6a51b6f4d78b57874c68d5f06c6da7df6125ca6219aa5579a3c1dc3c26e8e17835ac20217294f5f615d3de68f1b6aaed905f146e818ef1de3943133bd1cef2192f86897c9b9910b58d6ca2535b5483745bf))))))
(br 166
(br 176
(pk 7 24 0x3d675d56a626ece0d409c280359825aeeabfddb3a9117e67d9a377b35e5f1197242bf2787c4dd35356744a1a64b38a2ae3512a0a0061c4b2e33910eb6bacab9b43a771183617dd50d7040e4b8f916f4bd2247cd83653c92fcfa3e9707e1204c1924f65)
(br 180
(pk 9 25 0x249364382118db0e0dce12c13eaa9f1da2b3fd571330409aae1dd5f4be0e6df281923927c50e987faae0d134df1c57f68e83a60c509b3cb906a48753c55c1c23c1af0275f2be73f574209aae0d9d53e8f4eed307704c1f2af0f25f24ed0e99f0209df884ea3d4ee4b108eabde65cfa1923754ea220d5fa5ed425fdabf185e47a841bbfc9ee3076d4829dc1dce81d715706b3a3c5a5cc0935f539901199372e390ab5e9ebf60902cf137831427d7af41eedb8f4940eb87a3369d354bb3da98246119d4f3b59c253465f510a45866e50297d34a1919e7a8e83bac1a55c9419e9ed13fff5c3246258192e42819740ee3bf4b959b841d4061dddeeaf8bafdc357fbe2bf78511c53ca3c4896ff4d803759570711a774d19866064d890bbae6bed453b6cf2513dd)
(pk 8 25 0x2ae1f6d6ae7dd720d4be2b14c1d7bfbbe88d5e4f0e834561789e1d360d83f7e29c79fba6cabea613464b4bb536a9a29bb3e158b1b64d89bfb1f7d118755e134f8261d6bee8264ddea51363e5184dd1a781eee2b12f9570ffeea42dc8b9a297df43608dc70e8ad4ebdb326c10b7e3eb05cab39b26e2ae55f5f173b5a987ca61e37423c171c3ed4cca4fe10944e5cdb5e538db4e87327b8df157f0b8e15c7a6cb0aba36ca75e95700cafbe81e84ab8ab8a9f1f6b39661b06afffcda6d07faad525ecd9155ff41d4539037773fca64e88a538f0004fba3c7d14d8572ff274b08a636db48cb91797a60c7cbe6711958ffc13aa896157a6be8cc9eb8b09a07b606d7a0db811f0d23c8fbd4be0db04383e1d20ab309abdba97daf2e1b6abc9)))
(br 169
(pk 8 22 0x7b0f6055e3d6047b47918cf4f4d61a55125fe240add6b0e8f600ca771d6afb40ac32024e9b65cd506c644c1dc071dd80c80acc6dbe222f79cb7b9ba8123fe1eda992a04a7359b60ee8163d445332b0c1e4ea5e484312b2bc9ce4611d8e0d9e6855f99c74aa4997070982609b3999a57968c1af84d42a78469758e0dabe8f075f92c7a2d2aa86844110d7c42d702359ed1e9f077c44f25cebf16875e55e4dc4044dccf38ece07eae460ecbb73cc2309b3b3cfe9a8f04c966d97e3a1e8c2f89050ef02119ac88468f1b61b6949d92205acafa3e499f44533cc46e388f0ad83b81c00f3afc893a557fb1)
(br 178
(br 156
(br 191
(pk 8 26 0x9a8f202d704d2c1a25c6ebb8372f5d47b9fc131948c749e03b2c0903db338fdf3b2d7494ce11c6e64edf904ccb5e117ef8271da97283957a183344269f970b9e3e7190bc82818d2bcb97244c68cfb83b8f81bfe5cc6e0d54e5ca5c44fbbbb97acb90e5788cb45ccf96c463ebe12fb69f214520672e096c8c323a798113f5cfe5c87422267f06977eba18fe234a452bb77757b1574baba9d)
(pk 9 33 0xabfd3cc7b4a42a0177babe1dc5527f32a8bad8221d5d1eb1c8cce9e9b3cc4d352e404a72be1a11bf777ba88a645995ab8a9479014ba6d34a706801172ab8ab9ec00c09e7ae05db9ce40c2d325e9b659e098cfe5ed17853c2d00936d84c12267ea8452c72e08d4336f2319c8c82abc5a5e7f79212799d36bbcd10e865ea89fddb2791bc354fd936437d5eb0c17d0c84b31dc1b5f1aa6ade9b085f3f957152bb9f7442a057e2d2fe73d916978b090df133a799cb51b85b5f54c1691b055f10cea4f22cdb2a5c650992cf45ce76022879d2ec157e0481d70e791c93d2e4b21105a183426d729ddb40a68e81c790e1990aae46e386a6a90b4a79a71d3c29d757703ad1eae19a281ef4770261c43c6f1e50323e32067a57ca904cca816b90150c745841ddee55fccc10771d579d63c3291abaafa6c430ca3bf61226bfc4fa420045b72e1e2a6810348af20d7c4721c455d75e721799057703c75db3c86d8a9810758081eeef352151e8a670dccfd60f210be4133f1cd832e35153e40ddc789e65ef321174ce3ae3fa07594eaf31b8ed99071995d3b7c6aa90be15ddee1abad63ade55c5a11af97a6d8663739475e79c0f34edb05365e873ff9231f))
(br 164
(pk 7 26 0x3eaf87725aaa4820dc2f92b94537183f1461228983fba4ba17082ff9abe6c116ec54bb5df1578a65c8eb87ac1f0dbced714d5f2157a057a663d0db232bc1f9b4e80ef3bb5264fb866e47a76cafd7a5baaa19e48c8dcb4234a79286324657f5d5e8f2bdfef49dca32e2be3b43258120544afd0c944657e3eba514d06e2d2792aee818a31b4d433f867fd148dd2a3c1d4f7b6b)
(br 176
(pk 7 20 0x1821d72d3b0cb16c43a1f0d66a06ce97d68de655d1b81d1ba7a6cce81b130474636a41a4059c462a5d513c39907c1f5d6a8b08cb8769944f15235785c28758f2e73f7b87f0ef950c64333526f045b6ea81cb81d1b91)
(br 180
(pk 8 26 0x2e4db7e2d02bd06d5e8dc75d0c2197aaf098966c3dce77c4819536a9027f437172cae431526021aac7abc5874eb47b741ab1c7733874cc0e46f22f9903599030dbb36a826c6e3301574353ce8607c16030db25928eeef77ee9b230e44dc546ec644a0346e22450d5cff8461dc36dfe4bfad740834324790c610995f5524ad77c6e55704cdd21b39e9c282af032331b6e8771a5c4fa18f5ae810ee0ee0d1d39704812590bfd7c752e5144c97d36baeeaf1af1babf02675a92cb086a3a33c5c13f82617b8e219ba3abbaba796a95783a5a602f34f09fba76dba8088c772cc8debe443242c12376346e53fbaa55ffdac1b7a707732450e4b3570758463232e5d7004b6c45d3b04979d23f52575835f1375fef7237453ae3dac32fdd032592ee81c36306be8f2203606114b0cb5b74fbffed)
(pk 8 32 0x1082632bbde2c0cc055e074d9808347a42134f03fd28abfc9823a69a28d61e043543eea8651d72513c23a2251376d0322b2a8611c7874fa8f8125fd79a0749bd5c636a605b97c5824a27d79444dae0ef2f9f55f4067f92b8736640c96d7450bc720d0fb8ec1af9aeba047ab9c2a6cda6a2f15123c1174b6d9d148b466e1e42acc3b8cb14874cc1ff34e3c8a9e609c85d38134ed407b911d7bc289bc113077ea80eca819aa9abe28157ba8a21f5c40f5757ae5ffe4b9fa09b5d6aaf35470a66b923c8d2c4f5a92d455f07752e52aec6e864d9fbc0a4db1b2bf3461d6a356064015846370a9a91bd018538f26f04587cc0eb9b317336b33effe1de6f1a745c69a3316a044b756365b60691a6af821dd034d52e728935c170acc4bb946e70adb6e9295fd797)))))
(br 190
(br 156
(pk 8 27 0xc97a9ad0fc89b9d2c4b23398674c1967fd1034309b5ce6456c33f60366688472f914260d9b2ae2585a643c1d096b69e8129cbbeba6d44ab83cf42dd0c44abbed7a6c22a83c4351354cd98261950d0a8871edae3dfd7d9ccab8383dfcb33ec58181d7d5dca777babc3c6a8981f367f0d4770388dabbbdc4436c36298f835d0dc6321d31bce423fb9adb4ca187a8bec1d0340a1f9719e4da17fe081d9d36ed88d82ca0fae4532dc7abd0774621a0529c476807fb118f85feb)
(pk 9 22 0x598b171babda960a5c3c0fa20d5f9b7394e00c03b588f755ec1674bf5936faa2b9e3a3c8f5cff92e5ddab8069b0c2204a9217c739afb41b02736f8b5426ed633fac00c357e1c9b0f1cb365787b9200ffb126cab8260740a861e8440446f49bfb089efdcd569875028191f5e179548623f591fb46bc11f44c9bde7e28dc9a826772771e954386a9e424d445fbb1835e791463d7d336a86fe0f52c8dc8e07ba03c808ee00cab942c6e8f238378e7e2cb92066034b3fb5f77f706ab09c79f33c0150a6ef7bff8813987b5c969aa7760abc26ce5ced40c4fe78e5d60d977b30cf2646b3873a597ec670b391046face1d3263f881bab8cfb339a5c3b8fa268118c7af30d442ce3b79c4d028afa969e5f9affcf338e350d69e437fd0a1c9434bea0147b1bccc70d69e7f193188d15fe468d63b6d696f21d11befc409faa5f1e83502d710147803971dcd70ee981d328a4b6746e2333c1a8f7d79de914264ef9d0297479088cff3640acdaf8dbd85c9ad80a5a8539ba3599aa595c4bf1c742a4772c25dc535f916ae4beaa7d4be4362b6385898e0cde739bc283b2e8185e656e81f5cb6234d5e9103a05ab8745335b52d70f46e554786aeb1f))
(br 156
(pk 8 21 0x33dbecf048cf88be078ee5cb596654df554ce8a43156fcb7c081e255558bb7a5c35069aa6bb95f8862640a2a381e215535b3995ded7548269e356fd1bf985bd62cd54325a6b355a906c2f89ba059cdb06db98962bf1697510770f47afcd57999e3db3ad191cd8aa8f650db2df2fed16f2350c4b6a5bf6b5297287f5361b7d6471f20519ede43460f75b5dcf5c85363b3329135c5edc8573ee0da373a87b69fbcbe59d0abffb1661ffdd7a15d433aa6a1ab4ea7)
(br 176
(pk 8 23 0x110b1e21b908e049e84c9a7353f4729d1aa25d3895d5f1b8656d89e97f844f2773a5cf3ce163128853c7c1eef43f7255168863940abd825ee12997098e0f8d41f608cfc497d94bd1efebcd1502c787c0fbd0d6e467aa8729d5f8b525459015018e65f0039a95ed560a37b3108943e1adc8d5815406654d4f3b360a0a0cd8b6a5035bddf112ba5f3541fe1620f83c43501a6ab16552063560afda92c27b4beea33c4619faceed8b431f043ef2a193cfb026523cf24f4b5e1ea3c821333d822e8c2af4096e320dd9f5c428bf1194ce430fa863abe24075ce34f609ae9d622b867b84610d41baf465f1b91563710e76d36a74811f971ec65356374791)
(pk 9 23 0x268d56983ecfe9bbf11699ebd020da5daec16a49b26cc3236ba04eaa173afadd7a8eb07d9ad68966b6c97e7823397ef62d29f436e6d9d0944bd46f6650aa770b58a725fe160a07b48140d940a95399eb95a34b9aa6b0f03c6dde88d9da91f28681143cf5e4086c9d7934d5f03214bc38d3e2e0937f16e9032e672103769ac4c8dd03aec41f71baefc11c0c7a752586a0c8782336ce4d90c4bf360284dfacedbfd98e40f4f1310daa5c4fd740845815784c1a2379a5e6cfe4049b212020156a1f431cc46afe533e0847fb8c91626ea143bcbe4725ff328500c2307e361ee25acd536733d2fdc9fb9126cb3b969a3711a85f52c59372fa3dae4f11e8545404078484cabd9845d7a6e5f115ff593633f4f10a4beb9709ca525f2e785a7da0ee7d4ad37a8cf4f2291bce326e09b580188c5abfb912eaa47a2aeb9ea13c6cf297f68470376cd74dbfee96659c7b5d1540642815e85f06d1bafcaadabb888e467a03a97b)))))))))
(br 166
(br 127
(br 179
(pk 8 22 0x19130f74d79ff579953bbec3e9b07e6782d30e95ebccf1f84d4657cd88a5021a6b753625ea19ff13b505b263c4f9344e86c11eefb0fb75a62010fd28c212954f904d9e4b3752594c1e8e89364dff4787c5ad37284497ff8fc1de61f603a2f5206941f912b18c96c728e085aa213da657f314fa9abec943e2b719031930a5e9a7ac51f7ea3a0ef92698db452af792519d1df71c89ede4aa2d5dd360e14bf7a184cd5d2c64a1891ede5369422566e954ac7195e8b4ddee924e880910ca8dab84dfe09ddf680fb53b38577ba493b1f09258a6fa5bfcc569bb511fc77f9ed63853ff9efe8f76a0ee211207fe9dbc8ac9be8b2a1)
(br 187
(pk 8 26 0x63cd4a9888004b1c4c3b95ff48fb1d1cab94e1ddf48faf4a2555792c2676e88e538c2af494b4473e3ce644573b1288b3a7740dc28f1258e9217168ac352a84916e15991b85edefaaf6efc493fb885e5f170a3cca479112f58477c676eb59a5e67d112aabe84b3a51fdc22561146f03d323d1b86b8616abebe46e51255bdd63f578882b13121a86c80492479159bae6c06c88486ab7b9617c53636cab94e1dc56eb22caac30b96f3fc108e6642137c49dd2d9c24678f46f030cdca21a6be2cea191cb42df208e271b901003dd50d545547cd894247a81d783fcef2e534c0312cde0bd82759448abac59ed5f130ee3da6e763cc1f0d890ee9dd10aa26ce55d1e9a421f0bde4cb1b967be00c5850512cd4afcb04dbaaf1ca6aa726d1ecbc171)
(pk 9 35 0x3399f6bfdbe5c93720bc9b66d298533dc55d55a986dd8e137e511e6d8eea211af9b7e219f086da9c1deb07f1e2896b6e9a06facb924b006550ff8e1b076be5384528f42df2213dca18a7ca0fccf7422abcfd95c36178f43babe22dd4790a086d8fc447af2dd2155e7665d98947a17c729a8afae5185f17929d665488e2c7ef714d8200c943b94eaf957695712e3c4ecccfc350be3e1b6ff4be17acd72f88f4855f490f91e45e436facab900a6cc13d9e595f465430060f7ff272c3fdd3c8890b75869655100b532559b8e111f129ee3d3bdf84422ff98abbe22a4611113487fd3bb394681ad54475363d1303a2018f7087c7ecb36adcdbe51b9553609f59570d53a11100b3c33157cb7114e8f450be12e157c13424a9af2b3798fcaa6787cac289b7143f7f81b1b7343bb84f64d67ac707ffe5679cd89947048a5a1b79cf36504729801ffa486ae516994fccc218ac3329aa826e6df5836faf6915e6caeb1c8217df5d67b0862b574db6d2ac789d32b7536c1451f0c136f3a6fc41b6aa9d9ec447a29994562d7e2fc8b825538804e297ccad4d638a95c955e42f1109a743e6d55df14dbac2e9d843f304d9f6f)))
(br 143
(br 135
(pk 5 14 0x7bc1409e5fe8192c64cfb667946f21f728db6527904471304f75d6dabf)
(br 176
(pk 7 21 0x1e6fc3519c51940d4ef687b7ef37a2197ea193a3e46e8ddff013da3c639f704d132801e0a5f36fd8af279aa8719461ce512d28612658103a37519821213184959d63bbdc4307c3536eb1490a781fe2ff)
(pk 9 30 0x19b62791ba056575ea687711bcef68f68dd1d86a193c476d4e93b22661c274db9f2767bff13f0447157fcfffa9d9ec4229a377f955d1b548b7e3800a6fcccf5f9024a17c9d7d7979b943b99e274712053ccc5ee1991f4cca3d89790ee72b3d2f8724a770306d9c6071ba6c33ff10423f4e133100d150c7e66daf30fabab1c530be8dc0049d674cf17b8e4e64118e9bbc44dcecc3e55e2a1a777a8804f77e0cfa1a3c4021297c477b46e1c352877e9b1d7cc0765a2ff3dc811ee4e89b87c534bef37fb0d457e201320fc39c3b46da4880436d1ef672dfa6dfe29fccda2a61d7e2017ad10f29e7afb720ce897bf5e47bbf4da0ee9457eff70a4b0cb73084dc729192e35f8ea1d51d5f29c1b97d25e5e14bf31d3b87bd0cbf4eb0cca1d44a1e70c336493ded0eaa9ffe09828f0732382da8131a3728b4b6d453b8ca766158e1f33c2f8804cf431b6412b03572f329c1b3bde767dc63b00abe277c33613d2ffcce88a5eff4d9f757c3bafcc2b86885336c67bfc3b9009deebd0eea20e352f5ecf50db22ef70be9dcf60f2426e36c5309107fcac36d1ba8bff69253b054ef70d1b89ec24f3ff4beae9989c5)))
(br 135
(pk 8 32 0x4ef7d5f2de443b9bfc2fb7e475bdf610bc4563b8e21b7ded9d24cc7b5510969c7cd3646df11ec9d5cacdf63925a5e4ff313c29429b4dfa59fc453ff47924c2c333b282369dcabf45347a5d821dccaf88cd739e7c3f473396afcdb2cf5cdf5f93a17d348da7c7a9b6b8fbb611414099eeb6d078fb0f30430e73a81fc733fcc664eafc5514e1e17a6c6d86606c1e6d86a3e79ff81e1fb3420c87afc614997c03fbff1223dc66bf5cee885c767554b534beb320b7c1ef61074dae678777d5f83d45829beb01e3ee246ebf816df25f81e4bf0281ea429fa8917981fe407911dda99bf24bf7b0be551d482af85e186f4fbbbdcf6291c836edbc9cdf17d84f6846cc26e4d134e99e078f843492d672b)
(br 97
(pk 3 6 0x3fe2df4955fbeff)
(br 123
(pk 9 41 0x54d5ff4218578f667f4864e9f7b30eeafb8480a768df3bf7001578359bdc1b709f75ea880327480abe06d4e7e2af6f16735414673f97c9b0dc27d7f193655c7d3faf4beafa89e87728550fba7d41129463dc9d6ecf857fd256e87c333a1046f0f241570ee7b7c400537e7f484889ecf5f8c209184fdd7ebd08d158e36d1b8367b13df70e0dc9bce03c8a764236d7e53498a1bf5e22bf21948bd7ee0daee1dd5f06ee15f8db8a8e05f4557dba20177b8890a4800ba3fbfe078cf7b2b03c66cee125f2ffe200655d7eafac750ef4a3ba0072f3b276a30be7c5ba818864a6a725ec4aeb515c8032ae49227b2013759dcf185d5006fa55ffcb9e384ba17aa6a12e3baa40582924a21839157c1b4ec81a2ffa7750ccf22a7ccf3992890a21abf44bfdf0dbce564917b2562d44394e17dc7006ffb7ed)
(pk 9 36 0x1b019aa4434be816fb3a4b4b8fcec80925ed1e2013e9021f47ef83e26ebd2abb6390dc7ba68cbba12ae516094e5e913d849f6efae1c5e9f62c9309f1ff0fa973019d8f8771377f8378e7d6bb05be5571df62f81b7be8dc40324855d75b8e53305be94cf0b1d1c394e0f0bc4022020fbf61b693a0f7d59ccab3ff4bcda3f3ab2a8a8600cf650ccbfe6779a0a50fd52f3b7c4dbf47bdd619ba24cf0be4e80efb36d1cb56edf9f67c00d4e5eb0da985f077da5f6d20136b85241b692bf337d33d356ebd84b0d286f99afdeecc030ed2429983e76d4d664ec394e2915ba2d0d877567e772238a75fba30bec332accfb836292f9b6f34fb744b24df5fa3caa17c9d06b07bdc4ee2dc9c27e3e455f91e970e9f71ede27ccdcae3bcc9eb37f81dec1e30987f4db255d5bc67fa4a30a4c0ebe582ea4a2ef9041b7f133cc24a5603beb8e8e417c5fe17dba1dcca29d3b2a8a6ef70beb78f9aeab85e37d2b5cc2e21240db84949b94e1c0e3b994497a870c3c77c67671249157cfa7114c45fe3f4faaeb9198ad36eb79e7af))))))
(br 169
(br 135
(pk 9 34 0x7f2e19308b5c63297a6b69b05d5408492d2fabc0aa21d882642a7fd8943f534c449ef5517f8762e1ad88fe7338ccd0c3e61fb3db4111f93b1de5dff7e25f6e1e6dd7e63863e23d1afc836b46e7b743e602db6e55fb113716a699edac371a5de60f550c38197196dd82f8862c3e57c41ea42836ab0309b85f40dc71529716a685e6787c1edba982020f0ed04649fdaff328499ecf0221bcdf617127699ef335abe1dce617d7e617c63c97754e5288cb8673309e8a27ae34cdc90a5fddc3b204cbe27560a8626f39b8f8e00cc41bce3fff5104ea984e420b0d776099465cbc77fb0a0c32f883bbe447bc986f12883baffc87fa30f5e56e79f31a7ca39d17934cc217836aebfc7f96cbad6dbbcc2f86a8fce7c5e7a9ef9b423e48c5f91edbad8ba3fe38499e218035e26dd428360f5bdda9496d70917fbcc2ef8b5311b3bd83098878fc2f33dba5b03c7c41e53b67b866ee1706e4bf196e3d03e691eaa2d799cdf13dcbc10c46d5db48d988e5c79b89bd477d8261729552e27f9af10b8b53e9d06b2a77d2e4dbf399d4cf16ab0b6e233f31339e8675750c9a24dba58d625cbbfc64253cbf078a5aba864b09dd1fe45ec7b176d13)
(br 143
(pk 8 25 0xfd451e6158e7b6db6d7a905038a06e6d99dfee318795db25e84c1510940c329848c54b94f77a2d025aa4f4edfc4086e2e16a43ba761c2f6d2158e0ef5f60326ffa5f36a6bd9f1456d14c8aa26d9ad770613f0ee97d3a01866ba19bd1302f0e4d19140d3e0fe2bfdec8aae8922b548b4843eceeda3d3cf881d9b6f300133cea1221b75437b3e264947ace7c689043253211693fc8440e650ee17db4a767a066a90906e3549e800bfc6dc0864099fa04732265207c880438db6037f944a92755d7c589f103e085f40d349d33c947e3d3e3ca8f2155)
(br 127
(pk 8 24 0x4230a06df061d3453f3d7fcf35e6fa096a6b13040a874c390738bb84cdb2504e5e8af25787da2761f910e0770e1b6e96d240e679b6e395f95c97ed57483444bcc31e7f813ff0ee73d5c97bd8fda6a2f267a3c9dbd19d03792c28f06dad2f8b66d0d8e40056600c9d3ee97de57a539aa2a4db71c81bcb95ec1fe39dbe2014fad1abe6a95e81dfe26f8924bd0026d8d62f8672b95d2a52f86dad81d9ee38d71e7b6ecd3e21cb3c1b92b01aba4049d3cc9d3dd1eff3776ba310d95c2fa7dc72daa81c36f38f88093a1863c8fae91e69a8ea586645aa17f2f594d332ddcaeedc5ec788053b2be1ddec1f69b7478db32d8e6dd3b3eea2aa6dc309ee5e06e652a991553be4db63c43faf7df0372493fa67bf23f5aa3dea41af0f)
(pk 9 33 0x1a9d79fdb6d7736c0b05b711415c8bab94ee3a6f3f38e80b10be69a072b96cff2a55d18d7a8b6fbe20b3c6fb8e5b00136d8dff15e82a504c9a6a26b3549e678c62b6f2e7b104e18b1ef303f05e9e43620023541ba229d9e06fe2314adba3cf6421cdf0894f5e17d8dedbb8ef3478ee9a57a693ceb9dd51848496128bab86f9cf3b5edb7f57a7c9496f31851424a333c9f032bcf1097abddc36ed48a636d3cfc0db16e928770afb8a7b3df8b0e57d8e4e9be184fc9d6e90d1096bcaeb12a406e493c84250325b5739bcc9d71c0052ffc41fc5978dbc0b7a1b66b3e20e67b01aee139c1b8d7b7970c5ba17cb667b6ea2d66dc39c69e0770e7b7e4f87e1c3ddf0f09f9c97dba8993381f6ef67f9febf2fe5f06c95ecfb947395f1dccf2481d0a9cdb9098458e848253a77193d5cc95436e8c25b83f8e6771cf6ff185b7dfda26492d036d7a218009cccfaf62e39096de62d3da6f9001eae12ae92fb41117872da3c5abd6dc7e3e0fbd482bbdc1b0ee6785729ca2e23ff7c1dea15db093db747b6d9ecf50f83a3c64f7f114ed69af355))))
(br 195
(pk 0 0 0x0)
(br 178
(br 127
(br 159
(pk 8 23 0x610c2326de9bb64b40c3fc150c3b2532bbf83af88be1f1fd04c18b9c630f33a3c1fb4a21986689aa309ecb4a328928fda919af1729c963f6d2f0e077524b252ae414bdc6e550c66dd0f83fe8ca7f998fe1cab946fa3c52f5dc527d3f994c21b63af8a060f9a1853a1484536ffde61f328775bc36e88615b274fc532ae3ccfc3c5b1cbb630b8eee7999439285e7d1c4c32f0776ef85abd478fb518dd68c72f57d608f439befa291e8e5c28211bc3cb64b275f1af)
(br 71
(pk 9 22 0x4ac13e2f6a19377cfff34bc5a3e8cc4c7413175dc52af793287c04ec72c7df14e66dd50c9b8272f6093b10add5122c728a17f325339682d6b411144d82538cc3b7a0e867beca20b3b6e3e10c835e6d8d4efa8ade819448d2bf385c666105bb49d579e7be979b4742e1f5ec7a6c9a513fa861059546077a978f343be6d4a207bea1a5ef21dda98eaee9b608789479b1f7c436ea865145da1ffe377113e2fa2230e99e4b40dd1b8cd6f06d3b25ff569b7ce23dd94002f8ac732c78951ef8d7884dff5454e9466c169b67b2f5e76e4a8f27536afc11f1f540c66ed9f6bc8b1e4597a6909baaf2d2bd463d2be60b568947c8e2ca6f9befe21657c583b71f6cdc8abc7b379bdcaf4d1ffc9b735383be676fda9bfea4260c56d12a8a6b6f31b6fa892c0c4adbee944a38d946d56f6de8660b6929477c7726bd472d35799e88f72bf7c8de06cab087)
(br 60
(br 187
(pk 8 23 0x7dabcc63d3ec27daa74534ca7615d3466b5599c55f319f76de6a0db7b6dc403a6791871b2aa4955ed31860628ea44cdf0ec7ca199d47a52db31a8b1b6998d9743f1f2743bb74631e8eca185e1fafbf9e76e3ef02f293a8f1fa6c828c85710d5eda0eee2b78f62e4a53e0b846f87f1f55246e4020ee7657b04273647b04772749b1f510c21f6fb39e6c74dedd347f5993aea87dea5398f5235378b05ec6ebe2546ed3501d997a6d95f8f274a27ae10f910c20bdcdb31af112fe3655ca74ed61ce3d50deaaf198c995d088b97b7c3b0ee40dc49d65)
(pk 9 31 0xc8a43088594948ff504cf4187cda9bd65fbe799cbfc5a4b1fe65038aaf25f03ebfc9bef3f10b0c0c8ff5451cb2b92c5a4337d6f29c643ba77b4422e2ae5781d36d8d929843b8f78f6a61842ff4afbc5ca359f18f4109af5b56f2de737d147c57bf989b903bd250f83746eae878b59c4dc4340a0e9b6ed83bb876c79e62c23a1f5ea7ef13cdbea337fe86d9cbc84cdbf137ca62a72f2d85cccbd672f45c331d72be23f89aee6fa8a067f456084cc20ef90fcd0a7eb0dbbd254ec2f84c81b7d433285b5e6a47464f33bb583aafb6e30a3c1dc8d74274a7dadbaf65f0892c4b6b026d7037fb7d6389daf4beafaae0987c9d9b25f69995da6847a9a19a18f73eaa6275a906f1432941d086f35fbe2db196f936536a44c3ee43abfe35c6e55c2e29575f1136dda66aa3da957bc82f1ad146630a685d82a03ff05c43576be1ac5eab9295f0ba5ef21d20aaf320be3c20a35eb1aecc7e077fec10e9ffb494fe31cc64beb1f6fa34da17754946111aa1b3a0e99b533acd436e84dbeaf153da4be144effec1253fb5315cdb7b))
(br 49
(br 236
(pk 8 28 0x3adb5c70015146e4e905ca179b61ddb563a8ae5e44ef14c206e373293ad66d3336d79b680c331f92beb3706e8a3dc00436cc25a001190eeafe571b5ad721dd5f32a5f65727464d50bc5a2f8fea22e33fc42d308ca3adf6a63d6f4d99c7b12d3b8eb6e6d83dc7512ae211ec78653a1f5ff90bbe3dade55d1e6667796a903c3a5a6719b2a6c0f186bc1fe7098bf98f6d5c82b464055d4db8e55c1e6debd4c6b19cdb1d276b90f3fcf6b9131ad72ab8f617c5d362e54e6a889574e85ee294db521862c795edafb40c9d57d5ddf12f87dbc866a4f25a0ce3707a3c5720246efb888267e7c4ba0aedf6084d03af87de68b5ba8ac1a2675b711744f22b984dba9c2d60a8a76d31f9e6de648a60f99b3e22d06b4480ad1895da967420153ed28b7c6430a51eb043549efca5a9b672cdd787)
(pk 9 25 0x36dbf5d4f904610985e171375dc3e8f83a4dcdb70abfd618426f5d6b2ae0c8ef9884fc13109f870c222f94665a1379b3ca884cfe796f871fe06c1f89be81ae5b41d3f5e0b8db7983c78ff36c45828f1ac3de61f0c21c95be4bfcc5013184752f85c0efc7ca29f109ddcd5202163db70bf9972ab83a7ed4ca218637790ee404a757d1e1cf31fad9b605f26f5e289ab88c6e6dbfd1eb7ed2ba2d2ae79984c042e3f1fc3bcb6abd95c7b90d379c3372f9acc004615a371c943b9fc4336c78fcababa7c5827f21256f8e40045ee3f10c30fd6b2776a5a9a5e823f898d679b1de7b702f58fa6c1454d1fa3c3f229d87039aebc7f608b9b6f62587481b5a867f36f1e4dd17a85db5820fdbcb786c97c7e1371dcec81b68986dad9b48dc21d8eda1d2021378f1af6e6dbd9e4397b3617ee6aae480ade9db6bd41b37c8053629e3c1dd78ce8af34d18426f23329c2bfc45a9b70b7637353448155e30a6c5d40c9d3f0e35))
(br 38
(pk 8 20 0x12dedbe06e3b6081e6c7bff2876f1ba402c1672981dbfb705ed48f89d07b903b7c8bb757879e56cb910c0d94fa2744dbe1d7f1485c1c7e4eec70ee323e3bf5e6a7b4175bce1b77ed49613191fc89360684ce6dd0becc6c11906d3b1fc76ca078a0058dc6bff07877c864afdf3ad1e3af892c201f2679dd16e4db23c32dd60838f4ce3d656fa6f6e0d8d59da295e32b62d899c688da97af11ee137338f3adb4abdc936064e83c7f6fa8a06846fcd4a9b047a978e4675e7c46d8b9821733b7cd6feaf7b0ff4536db899358b5d)
(br 27
(pk 9 29 0x1be3b0b90a2a69eacaf207da7d47bdac7077f10f763465014dfa2c10e944009ea611ee6c1726decabbbdc81878988dded029c2bbdda96b03ffc184383c1dcd4c680529d829d0763e35ad91e0e7dcb653038f21f04431ea21d25be200ad630192c3ee4df54c8b430a6fdcb6ef759e73cb52f61844f6e175eaaf9aa29078c2f2f8a29ec2657c0d35a97f96db74334b4ee402000a15ddb49d07af12f7e8650e33e47f30ac71343c755e674a794d358e5b5770750d9c83be193d59f7d447fddf88cfbe67819fc94cf44ccdf37c7497ee5d6af077da79cee3935707bf8d54a0ebda8829ed8f2babd1703d2f9fdbeab948d4edc3ffaffaba19a214ed1305c8187747ed253d4c2f2a25b113febb142c3443560328ad973fe1d897572744a4022dcee67328c2137f827455fb7097431752f185146495f109bd8fef88ca28abefc79be09b7cca5bcd16a28c219d7faaa66dce57de71fa066c297cd522d80c2e0d8ff2f36eb68a6ae9d0cfb70f449704db)
(pk 8 20 0x1823fef8b74430edd1e2f711e3af8e99299ebc3ede2d1ba3f3a5e393195320666153de2f4c4b117f15340cfe4a149147b6a10c79c85d50d49681b69fcb93fa07fef6579fc67f1d5cfa69a892ef1681aef147f93b824a7f0b509f18f4bcfacfbe57b999f160898586760dd110b7f6e3d82685b7511a9f3326fdc885ac3096bb6148f9bfb51e3a199cbf6bc5e37e6a7f6e8ff82186f4c132674a05dffd429a2979ca17277352db04cfc28ffdf50d723585c96f61f0783866818c26494324ebe2dbbaaf55128ef8c7435c9a6a24b6dc2e0fff0c24df52672d0cc5129a9efa89ea27b4a22d67af03bdb4bc2942e550c9429bd36f3533b549fece7e2741bd78cf432d26ab617b9431d06fa616c5af7b501b93a1ddb8cae1dcec119d3108ecdff565)))))))
(br 103
(br 187
(pk 9 23 0xf88a1d7b7d1445a217ec784688c047c2eac7036f8bd888806373e2a72372077d158d88cec7dfc544a72c78dcc041a34d1840dbf7c7a9535ed5c3de76539be3b91e1abd95eca6f86e2077c5e3f18a18477636454125214072b8ba8bf10c7fa6b86e1b6ca299287723d3b0d192f43e9da0a6022bef63529c5390091e603c3365157823451b95e8ac28c2cda68dd62379bca9352fc58a96a9570e3378bc8a5358405fb4005a95bc44da26ff8b32ac22991bc0ef93785e6b137219b47c718106abeb0880445d66b9373cdd52185aa459b2eec0481af237218bda28dc5e5e9371465f23fc6c48dc36d6b36fa717e2c947e3f92c63df28e9c665afc43bbe9ea6426f35af16bbe69fb69760ddca37a6d76dbe8446e4dd6b34f54de4a818fce4fa4df1be3144c1c543b51ffec4dca972dc85821d92be87c5a8145328d7e53c8a7c503da517ab9563c097220fad79eafe5bcf63f14ca72ae5cc095efbbcd15b77c6d8adf3689bc6e667a8a99371eb462a6b5486f9371f7b947bed7b68e45e3541ded1f0d529d45a73d52a5f23731df10ee7baf6087d3515c457c6e578c8768f4d1c8ccb77d40a0a78d3b4e372d63c71a2cb9634e86a2fa3093c5db7)
(br 125
(pk 6 16 0xe2d617bea5f5bca77919cbb5c6e19d33548dcabdbcd52ff57c402c42026d8cc533f6dc3f8f1ac8846f989eb6eb)
(br 123
(pk 7 25 0x3a8885f7a9f76a400595dcb3e9a321787484723aad653a6fcc26c75fca655dd6137359f8d69e10bf8e5beed93d89e7b73ed433e9accbe2286d6e34158ec114dd6818877d44b38ada7536b8c0053453519b36dc86adeb176ffc4efe777)
(pk 9 33 0x15d26f655c95723c3eb90d41acb8cd433abacf3db2507f7dca531c4eab1dbeb78773d8b4ab8fddbcb195be478cc74aba6e041a82a514f8c0aee535bde4431877cd52fa7b65ed3ac4332bf9bfd2e7b2ae3096161432bfc7536f275214d7d236eb0ba796fd7718df79a13cd2e57f7cd851bae4c29a32ae66c30c0937d651da32b7e2830efe5853e59d5043b1ba04c048085f4016369a55ceadaeb208659d88a28805b71f00129d36bd755e794f28b3b8ca2e1f875b72028f278b5368120bfde7b622d2ccb4a76c5b6dc3eed8a41b65d120b69936897cfe97a75b7d8cf31d074a58da6c7bff0cdff6675a5b6ef34302eed9d7fca1b7f6b2d34caf23b3e2184c9d5be0f8017d57c1b973d665205051e55de6cb32e297aebe54be7c43a219944ddfe8a30ddc1f3329f5cdb3ac4f221c2ae6374b874d50ee4b9aa1ab9b61d8eaccea6bc571a89abcba90a44da648a6024aed9aa4f152f30336354363e554a2846be55d1bb886da022ba820dff36830c59d92fb29aa5bcf2d560eb82f713f9a925c3b259da0757077456b9b63edb6894e4a1d9f73a8a42f354abbee5865a2810d881cecd52aeb31b60d57ffef417900b1))))
(br 125
(pk 5 17 0x7a9ecabb0544cc7a9b47b4c02b94392a04d6f29f)
(br 85
(pk 7 29 0x9dc532bed3ec065b3d894fcab81fcdca3ddf13010befa179e7ff961db74447a6b06607a24f3581f0d3632f98f49bcc3148a85f1170a9c5038b9153c652e452265e037461dbac845379be8f5f11483c7ddb3f80df04b6fafb11af55c90534ca71eef9)
(br 109
(pk 9 29 0x65ff97277b8ced4b9edb712e5de9e74dccbbb9febbc092f8fcc52ebbb7d2f511ee409f6dabd7527a885e2266e8cc254c64669777b88043bbfd5f2f5ed7769a05d1877b47ef327d8e3a9c5943084ee1f6fd0cadb0bd349bfe4f79a5e6c656d27a3db7354bcc82fa0d4d85e2231ff0016379e91b94e6a9355fe26e1793a8f70bade6002db9c44020d57d363f1129bc8620d330cc9df4c81f21ed1195c444381c9b8b4782226106132262887110985f7fbccd2c73cc093c26ff7b053139b3caeecb274c4663084c4dc133ffa19ad54497ce2ca329844e9130437287f454d0497fc9deec181ba33ca6c76618ca889de8b90365a6a5cf6df479961eff758feba2073bb7d4596f24f79fc4f8b7c641c0730bac4dd7a228f197d8577d4b2c0eca071d97a0bb8b101ef43cbdf20719da278c32e3e2264ea5d6383c65035dc3fdf32876cb47bcf9b580e6d17036c5aebb8db575f12785edb9986d9175b7c3b797d7460f1f)
(pk 9 36 0x5c2135a80da9bfcca0de26e9dda9584c05cafa2185f09bf188b520023957dca30ef867f10cdff82794b0edf4333210c616506f36ce3eb85c7f01bfc460b7df6d35bfe2a18c9bec6f3342277a32f1602ed85fc9abeb86df29955d1f0ccf8cdcd044db06d886504f29e3b68233810c81b8cbead480a6a10be26e0d7f9fd032dc821d995037a4bc78611099bd84b19185f5a660b4df4531a35f71f9bd0306b02f0a21a6902441f650ceaee327f97f9ed1f3e2370f87740a4f7d6a7cc4dd5d2020d4d85e219ecdf62ff1fa3c2f85cf4df131d3d44e8ea3d82a22992c941e97be2bd27e598232df1ffe258ec43e0f69b2d021fb2b6e8f16387c4028f3aae5f8b790a9656dccdf613110d5f2dc821d88eba6c004d61c0d3a744d3bb95821c8b40c54e8a5cf666ff69a3d5d4da047a40e5a7c530eed))))))
(br 127
(br 159
(pk 5 11 0x30998c3be186bd144a24a37c44b5b32947745bff)
(br 104
(pk 7 23 0x71cc27f60abc4b4d129092e28aa00d1bbd898746ec0d83e4ddf896c8a818f89f01c6d437a87c3a8a29718f7675345a6579184cf46e4a8f05f33ce14c66451350d5f22bd8b817a6df120615dd6fa1fa8d29089903af8893ba06229b0f90a6bc827152d1e67af11f9e8621287355e81d1206af67656087)
(pk 9 24 0x228843723b39355843c421d140f340f9c5750ef9bece7b866c040f4111777e2079ba66df219c7451f614b60783e094528df25bc91c8221b3be2c2af474116b1ad665b574943a35ef9443d9ccffe3d8388a10866bd48d6c040f5b6c28c36b635e8a44c7b47b3c0754d35156baff0f8a62e0437b0730113516082eca6111ca314c67f71cc33e83bf91ca261df5787e97cc621f500a5bb3aa1bfd9582454b0610743e4358985e65793f70fba60ad903214a4d070ee29253da862e50c3fdf03a2c6137d28b55ef26540d35354b6c10e99934fbdf099808776096c4b1d0ba29296d897fe297932e737c3d4207c5128fccf309145c0f7b11d2c136f874cce8e3c221d6fa3f3d74076f8b59c52d4ac2ff318c23315d6b1333e0abfe20b83ddf0f7c48ef20e3f37867b2b7d43609be9d0c315d69b578d6b92ab7d5d13377e209d8e6f8e9beb34be5b60b74943e8af89ec2f76d37e47b4d1726e728654d446ad9a299c7d8211087354a12c55116955e5be65470b0997f74ecd5173cd787e3)))
(br 135
(pk 8 29 0xec35995fe354365cf596e76af8651f1dc1dd3c3b2f4a6513f03488465c1fc1639c6ef99a01dcec7dfb9aa9aa5ec3215c92d2e4f6e84b181a3c6c22183d5d6df7c6ffc53a1942eaf8775e2fb9cffa196e8f6599d0b747a976fb8c9d33338dd1ff8969ec6f9be1e81a11f83481580853cb279bf9c47fa6feb8662f8662e67e533fccf281e714dfe237a2d71c24d70d5992ddb28fd27a05825b4d35742678fd1e4e9ec6bdf10879bf2e610c4ce96fee36191c25de891849e7b7599e3d76cb6dd4d6bb7c1e1713)
(br 85
(pk 6 26 0x53198fcf6015d63d8a06743473db4e122e3d46e8f6dd3681c560bb6516088e7210ec7b9702f4594fe1df158e7d0f79)
(br 97
(pk 6 22 0x1379bdd5e51bfc54aea913740caa7c77c2453623093d14f63e200cbdd7213292aea91352a57a26f36124fcedd2381dfd5e944f4b74d39c56dc381ccc0fe61853a0f)
(br 143
(pk 8 29 0x29ed4c6d3abe0fd1d7a625b69c2f14d112d3d5d6a5fe598cb449e4b16b453bde86bbdfa6a95dc9e810e51650c9ef8b0ece6771a33d94496a5e89bbdc12ef7a30319465a2759785992b813452af12cc771d5cd772d60606d943b0e8ed482423de877a24f4be0d877962796a22261d997570dd637a1357eba09b3cd996cfff14ed93fe226886cbb9671841dd943b1fac74092df19f1e643038bdf15749ec314b52aa5e8dd5a333c82908c2ce9e1cfef8876f61433333b28700a2992c7a002ae99e9b1f)
(br 123
(pk 9 30 0xabf98705e422473a192cf63577c8d9f5458651f1b4e6b8f7e225a7b6e578fdbef885e80875537ffc05e4b0ee7bfcf6062960a69eae7a6cb9f4370fd1cffd481c88c22176dd653989e6447fe504fee6a97a5d2f59e359c93cafdf0492cb92059b510cd72b77d7c6bc0922727592c4dcb72db7c53c12843b9436fbe23d13ebc6344a2945e1c2db1f919a0384a5d38a2aff995f5122b99701c8e095f1ab456caf2bebdc84a4f31123762dbea44b1113686316037ac16f96fff38068fdac9eb7b8c6b6b975e715edba52792d82df5dcaf6276c00805358029db1cb7d28fc86dd7c48dc3725f34946a11ad9e6735916191c380ebbae4b607afce827987aba3094c5519d4b7adb82bff8054baee333ce0635a16a66c2f89ec9e3eb598df98f16db4bc8d8eab0be2427b5dd2dba7d090f1853582d79f0366a94ef306aba048c68e53abec10fc3d21d10e0dd9e57c1fd169df8b210e0de5cae8cf2129c4ae1c3bedc9b3611d5333dec0e2f2f4c752f882412bd0e4b14df10bda90c32e4d0da062a6f6799d624f725eba51678f3127ed605ef7fe117c4c545fe3ddf2896a39fc49e9ddd6299d46b079b12bb8e79d2f6ba67a5f3c5)
(pk 8 27 0x3ed799447d99be3e59e3781cc26bd8e096a57a4332954cd3e09dd71dfe5b0cad4b1be2be217b5cab955c77f8770fc2f01ca78dee495ea2df4e2daa6dfa2819eb350eca32f5e2f68b285cd7a9ccae38e644a646ecbd488211a251658a006d3a5cca3f4eee3a8640feb044858e54ef92b0496295e9aa481650914eaa3e0384c55bc7e6b99488a7af04aa914a65ef1d2f363d557069ac548fc45db1af2dbffe3d57a4a3d06876d49951637117fe32bdeb58bd098dd14fc81d7c8dc7c5707e17b587dc65b95e3f17caa45814f0af9f83645a93010fb8d6395596aeaf4969b0c2554560b2f5c007ae972550ddb127d4f1ad73fe6bf1c9be762194391c3c4706d1ba064f28cfefaff6a42f76c1a556faba9d37c1df1079fd3ee52781fae978ca61f3)))))))))))),
(br 163
(br 123
(br 165
(pk 8 31 0x4d22bf7f81cf6924ddcf1551b40c1a5b8fea294a3608123e4041aff494d1b53746620f9f07ca5f1195dc2f0883577ae4489c133524faf6ad6181bd52096aea3afaaff5c71848f8f5d1f6c1e9370796844ed890dc0febf98aa9ad7b27d09b95b8e0b3a9f714d7ef30bdfe85c2097fa25eab3ae405b6c1b83e1cb70ad082fcf817fdb90f447cc1aedb58fa3e8a7ddfe7d322d56e0a3abbcd6b2628198d82a2edd78b9f34d145c24dc65153215fe1a06b05aa93fd889cfad609b8b3eb0a2694bea2af61315dcd68206943935e4d5796e2d457d4d1b5335bcd770e228710974ac9f30526eaf1690835012e2cc6c3d69fe076379acc75e293ee32819890aeead346fd203db1ac5f9cf30ae2838cb05672cd0a49e76f66e4956fd8567b17894649c35d91487982fd23)
(br 174
(pk 8 28 0x25f42dead2b32a645b3a0a73f44a3db17ab3fa24c9348b2aa128e710f54a2ea19d5c12f64508c8eb7b49ecaa413e8bd66f315baa6470aea09ce1942a3030356643cf109395ace97a0d7ebc537ecfe6d1c42d9c1a4dc305e75926d47c10cb3a7b38d828cdfb9ec7366422ea4ac96e9ad2f560b5703ba8ea4fae60a199219d757de7de1cf0b60a8cd3d425865a8a90b754c805a4fd0bc5e6eaf152b2152030c584bc2837888bc26e924e8388d71abe8b9c925649d5c3902e6ad7ec4e2e81a9222aff799fce860385749f5ac17ae2b1f75c162b327dc14178fefa6bc14854582e31eabfb67d97b13bc8b454302cc8bac317a8ae36a38909f77f26a9b03dd)
(br 102
(pk 8 30 0x12c6b057e146b52a0338558b77b90ab425010ccf91670b540b7d97084ad8244e122c9b81eb0966af178452f624faa8a17847322afb05a40eabae2a8b4449c45a5d9c56585668190abeddf308ae4352e501ef2b58334150f456252abe2a859ac4a461142158bdba6247299c8526a2df4c6de60943973e91c1e284508ff6f10974d61780be3fb10959839cc43a9089d7139ae0923dedd71)
(br 192
(pk 9 26 0xc10e4262b7b9beb018b6f057ab74310f436b895c18d0c355bd03578701e22c1068ad3e25c5baf5b34429f529004d7afa0531a710c1ceb8bedbaf50d6ccd76231c91616a8c52dc863fb4fbea062376deadd6ba8640e776363191ab792f8526f6733b03253d125f58d7e2ada22dd4d463a1adef61550a2a95bc7af56ea86624ad7271cdba0bc870543e784efb6e92b5d359cf660dcbd5d48198c6224d5359f7598a6bd18d82609ef3a63439b32f480d46894a660c9356e446f090339b042a9edbc28f5f6ced70ce86e7bd48188d4528c63adeda4750dd65c4d7c45697216bb5366b16b788d61b4becb381b74ea6ab9e4a9aa489ed49a8d84482f4ee2ab6c56922d696e9092bd5cf40c5b73167c6683c4bb540f0735a0c4e079589180e372aac90a061792f66d20d95d0d6ebb6bd40a8e61c970da962dea5bc3cc6e10ac51bb406d9b0c1d5f310bd031190a48f7bac68569a4f97be099)
(pk 9 32 0x1285b725c77ee9709451b0f46afbcc73b331ef206c677a104d0c0e25b7ab4f66b79889678dbed0338b0d5f31a87cf39e925d2de71a6f078a957153b992499777b88b26a4996a93535752f33bc97a198dfbb6911deb08898d39a5c67576b844492f88c3fc20763598922dea2576a4e1015a9bbdc434be2e89648e113031aac6832d554c6ad8b0cfee9a85557a68b58681875eac58a8034beef7ef1aa2a666de77cb96fe78b6eb63733aef04835dee3ab62bcc5b655f5cd6e36a40d437aac83a2b3a6370bbc67759d8211a6f690651fe937eb86a03a5de6ad1e8e4ff1b8fe837575d3bb68ac4ec1480890ce7337ed9ae42ceea10a7769d715b054de818128e71a18a7567733b64241c113ec6e791606dd755ebf63db75ea0d4bacc228412e26a886de2715bec2173094d193ae0807f1)))))
(br 127
(br 121
(pk 8 25 0x8a7a9fc8b4ee5ce7481b1835b163ffee98b920d55322a5e814352a6737ab0d3bbaa7f9a8fe9ace2d7c5788ba272db6a481b8b0d02893d59dd3116075f12c052cce29238faa6c4481f7abed3fa0bf3c9f4d5abe99ed49aae34eef315598c32f881f78ba9af8bd45ad3dd17fde7b168867326a1c56ad78d3bc492c130334c35e7861ce99dfd29034540a978e5cf59496eb0ffc7fc0da6b540a46e8a0156a711588db306bc20715905373bd4cdebe3933a95ba59f3cf525718a55e9b242c5f9f43da859ec4eb7cdff818bbc0d7f355370565b83bab03635029a4c73753f861752c2f7da54c2f450bb85b6c0c52faea92d5f30a73176a421b492dd512ad2db26f399)
(br 112
(pk 8 25 0x2d4cffe2d7f77f9fd35976449ff7d9c85546778c8b497fd7a9857198e6cb31ce6f0b0c9537faccc6af18f3cee4ee4ee2b32ef30a9a1fecffca331b3a242eb69537fc53aac3636391ffe9652c82916a37bd455b6c1ee37d98d5fcf09754648b71d0b488596458e5317342bcdc43142eda844c725fb41e388360f2029788825c28d5b16b7b85b4ea9d52458ba5f1505ebc318b85eeae72bc2ead45fb27d35fc12ea838f48496ad454f8c7137659ffed126c166a8481fe8674b8d5e56c530a779cb3a9a4d08896977baa8af557b8ffca331cd4297fa6b8cc6224b1561a2ee8edab5f5356aabdfb9fdcf2c5f7a5)
(pk 9 27 0x25ed06b441a87659a734f6157ef139083b2dc2fb0d5291564b4b3f49ab4d345a226b3dff9fecb22cf65438d9318bafffdc9af558627c2c2e55c242be11388b2a0b8861e7d0bb3cd0aba2d9d6934daff8a121dd534c8b755deb78a50872ef0e7fd6f6d24df8ab8e68f179a2fe49c582e935f04cbc6a85eff090b799ea69c502ffd5a12e78a9b9959fe7fd6b8eb782e1f862db6d39b0c4dde612554d0e094b26b6b525127569164838c6d36aade2d62b0ffd0d91b4d3ff8abba6f63645a7734cb5cf036ff73d37aa6ce972545242ea92d87ba1c58ab6d96dab5f452be7338921338b45d288a569aad6741d25dece4b05d8dd50e5374936de4d0bfd1516a160ef335b6d9576930aeaa68a87cd406c0b0f2fc56f60e4a7fa6a102e166a9ed9c5ab9252725827bc0b2594cbf23438b15c93fcd6cb092539b9ec30bd6d915fdcc8ff1c5a6a7d7e0bfaa5fa599d78513d51698507708e4cf57c716b7bcd7e7d9add0bddbc305c17ff4d3db377c5f4960e9314c87dd2550bc6179991c950ca57db8c4b22cf0334916a6e0b3994661425a6f54b2d03295c4dd9ccf3e295d2f2baf1ba9d7f)))
(br 121
(br 99
(pk 8 25 0x1142b73578706bb5e358dade9bc5b61614e6c835fc94a2eb0cc606beb021d43b69b67c4926b413d53ebf85d7798df5cf756066d3d7ed7c9a91e354b0f692959c9a9649ef1ad8c6b62f89ebae708979826be0b38b10216f56733eba6848e2ffc41ed7f9f66c16d316fae6d179b4ba77df9c68e7f4085af5184cf57bbaa4b81be2719c7ae46d0311c3df41a4a8ad67d7fcddd)
(br 143
(pk 8 24 0x3e82dc2d3398e67ee666aba9deeda3712c32099d70e7318e60b321911dd754114a0bf534cd3b57f20696bf137cd1ec0df7896e866c633f1049fc2b4a7c48866489d6f6db1fc61bf3e3639df9c3dbfadec65bcf6ab1e0892fbd353b82da680233a24f766417d71b5731b85ea33a417b498cd6f3478e40dd8eae8611225b36a57ec3568cc51d40ead6189546a7711a09ef754b6d3482d37ab74fa65c6e7ffabe3c6c0cc29160dcb6dc661bffe26180a187b619d21eef8e75c815c0cffba5d0ba818ccee7a82dcf6e8cdc6d49d4fe4bf4e5697c4617a9d7aa69d689bfe2964de3afa9ea27e35744bce674a7b1954cc30cf74a300abc4b6dea7f755727afd26bcaad26a964a350c866b432bfdd7a99cba1a9a52c5681c53c68ba751d7bcfeaf9eab6cf8998c8981)
(pk 9 25 0x162526c34aaeabfda6815b6818949624e996f4a4b5b6f548bbdb26ec71de96771db8125627092ba81a4ebc68e45d19be25b63c5d5207953640dd4fe8b9b863813ab5cb6c634b253fd78fe31ca92c73b6c7fae8c7eab1c2f22babb66340591491938b26b5e11ba5c0dea9ddf5f17fb4ca9b12079b8979dae1557cb0a7715bebfdf10ea96ed9fdca7d329718e9c93e23e138665c97af15b3a28898c2e045ac0d1b8ea1a8b4722b0b699fc4e9096ef4a1f697f82c321267c0c824dabcc225330493b0e70dc3212d7b57c668979f16ad5de0e331ea9cea533bf4fe2b73dd5196bb986999d9b4a2ee70c731bf8bdca37fabef8ad5cf7de31b4b6ccc3e002e535954efe333c1b93681e71d74c003d186933037786aafb4dc7fb816440b3083cce194a7161285b9927e27f83033f604b54b73c30bfdea81b125d8d207468a433345b630c50cb0a1f6b818fa5f178d4c58a52dfe9dd02d37abf9031267409999d03457371a0cfa67c6d6f7ee4b58b0d53168198d0cc4ad4a373d28a99de24d600d728f7aa6dfed36bb8c54c273906334da502739912c538b19d12813995700ae32533b9c0d873395ad42eccd319dd)))
(br 125
(br 112
(pk 8 21 0x170b0bf2c9f9ba4c29027f0e199854bc97159ad9d9f6234a5d8eb9a6ee02e972ed1317ee1254d35ce198c4affc813ff380a33d102e68cd354bbbfec670b15a6968459cd5f674638b452ce01702e16779c6e7315a6e9174ee7a25f5d35e66b30abb8377199e7b07208f4e46d3ffbd5f4dee18dc5231c9d05a5c4bcf243f8fe1b9c0d9af53583afde6a2510b618e56b364d59d70a8a5136b5399d49482b78b5eaa22fcf0cb0b31198c4ea4b976ae7bd2e7a48c7fc95869b07c1)
(pk 9 31 0xe7bd4b370b9937ded74a6a8ba7f6742db4aef40d351773abeff06c16715c8356f14b1300b1b22d28b467622b70a601b1607b509fb783dab3407e98b8942d6346a038bb9ffc2db4bde81d135c759a176d15c91734504c676dc27f6d6582d5f28dfea2e785c5d40da4c66762b58161892a27531e94d935ce591726d98958bf709738972cf6b281a6aaf98daa2e9052ca2070bf896651ef4db5c16ff174fba061756b3af8bd4c6c34092d6a24b20bd101ce495cc2d7553730a0725207a4ac07731ce8cd238624ae7ae65c0e08ce3d8a9f083d7a9255c1b110728c9b7089ef690599f3a6774d29ae468ba12ebf3dfe6357cf43a88f0376d34ceeae73c102e1e48730ec48b27c2ef6b5778f475ce6660b2c0041bb8cd62990535a6ceda8dc60ba88dd16292ef7a8c7ec7ab50997))
(br 96
(pk 7 25 0xba6392e61092ddfe1b417063876e75f863c959f0946ef4eefa618bd6f0926b2567a65dfe7d8ba1242ff4711d8e28fad32e2e9098e69259c1a333ec396e9aedd93eb853557c617c51bbb6b2a29611e2a540988473d33c4dc3edaf570130a2d1561a5f74c311cf79e693217)
(br 137
(br 113
(pk 8 27 0x4b7551ed37d097aa29a4f694659b83cb6dfef8b8d0206afd6f7a89751b953e4b7a86a75d20b32e2902d30ff3c0b9a86397fe2583333048197398c2331cbd50412ff34be2f37da6deafe83213d1099e62dd1ebe8c84bd5feead7cd3de150a89c9fb7bfc674b04c2a2d177dc8db514d83d7ec3068ba620b10c3d0593b492a49dfea7d8f3e98a489ccc21c53eb4991cc4f5a3d77466fac35aa3d7e38b14510c955b967543da2bd56b0c958293f61e9082cfe62d4afc659f646b288f825442cb7984548b0617ffd154be277996e2eb8dfc6b7fb3a309d5dec6f0f9fe48a23e12963cdfc16411e9d50e7)
(pk 8 32 0x190c78a69fa9d5f113bfc524d98df1c10c95ab4ff779ed939a5d061f12d0baa25f7502ef6d01b8bfe22c121138a6884bdd4b8a8f554b27ae5cd204499673568acb7675450694a26319be95340916729b58e48c7350af54e67df53a982964fd926a508a1094a63d6d3050bbd15f4962443ff9c336233b8ce292635bd78835fe9b8230ab52f238a586635641139bff04eaf51906a684b0e2917e98ad74897ce47e74a35abfc1ee7988f54466b21af2f75fc6d7c706ee8a9bce620f5f8c738bfc4692c8ead14b0ce66093ad44b4ba6d25fec3315a83cc27577baaf51e9b7748affcb08a5fe8cc0d7ffb))
(br 77
(pk 0 0 0x0)
(br 109
(br 114
(pk 7 23 0x31b856f31c11b9d6d8b6ca96f3327ecc38a14d4718ccf45a6757214cf309b60ca38047592214f9d53ba4b3a5bb4d0232974d0fe18810b59cb3a8c25b908e67d63b6d88a6c9b67aba591783865367b7f9584604429f1f28c0f039e236c3ebf28e6935fe5694617bcc63905b68998b7c79f759ae4f698b4d50d97a45c3365a6d2ce112d6da5)
(br 124
(pk 6 17 0x204330e6be676f45a8651d12583381cb4da9bfd0cb389492696e30a6a23496cb69a4b74a33acfb0c9fd2fb21)
(br 104
(pk 6 24 0x3be8ab45f2c55c2ff19a181fea0bb9afd3697b48ef194da1cf94509f768e5a6f88c2ce7501dc5b5a59dff064b)
(pk 9 29 0xe5346da48346b96ecf35be254c405041a7c7fec821a0496730f06afd34c8cdc758e2d1c8728c2f99e6b3aba3377e875bd8138f34b36f3eea41b966e95288f9670cd3d261a6f30dff653b9cd44478325a1883a194369d903a53192d7267d680f0d6cb856f0a3410a397462a2df67fda6a0322c2bd2223752bd9cf68435e8ad25860e61bab84bfa033181b1a817b4db7231bd8f644cb2a69607b6bcc56954339b52ad1c8b8b160d76b65d9bbdd1e17fa235c719ffd1492115929ffb4c681ce164c225da9a7d47dd6726b4324b69956b0ca19354b71ab4e39269fa996ea2a1a8dd174a23e967810c66472cb77bb3ab443ae715be88efdd3ee92f550d06d27d30b38c94319c337769437b15569af6f05d0ffb8505db4acb750ec83445343ead07cff6d591117c36b8f50665fc4723a8c8c2ad154188be29bf4f8a131a1a9641ed76d418e48b7c41a2a3d71889f777a697419c3117c74997f630d5a656db3a50dccb54a59254b18f3fee3855a95f5f14d55f10990b6ede98b598a18010becb3ab8ffe17158ce88adb3d3083ada2a1e012cc97d467ad6965bd48e7b3abee19812058c96d5))))
(br 103
(pk 8 27 0x69c91a62db9bb30ff0abe717189c46943fb07dd42757c1b6a4613ef44fab350dc6f51160a8dbc13de47a89d4a9761636a1a77fa3318e51f54bcda565a634e8993e9f68b2db6979bf8644d9b04b7718baf511a75ff1f6a2d3b37307bd1053474acaf4ff3c502a6e72b48bdf13fc0f47469fe823305d7f733a8a2cea4ffbf73546614d0cea3fa59372e9dda7f4224bbf99744ead2611d481a2ff2a6985336f8be9d502698077212d66fe2588ce81a7b3e1efd829a1fd3a8cc59e9bfc82bba6a9dd6e3acb841fdb225242c60e7465deff3abea1)
(br 95
(pk 8 20 0x96fe7aff61a3da6730ff451e3e6185ab4324b308ccea06c09fe1cc9ba7c7fa2c4638232d88f943334d0d5b373c64f6e1608cd35238c294337546c7328b3d096a236945ee817fddc3f96e1a8e582d34d2690d1b921488e9535184d37518bfab52e4bc0baa25bb9433328b9b041123aa8a5c267a109e4a8cb3492406161f3986adb6e333b2e4a30fd0e344ea4dfc5bbcf63250ca9a7d5056d52d2e7a87b9d1a896a3cf3e2297d3874d2fb6c4756b98e6473ae09a6c1213341)
(br 67
(pk 6 24 0xbbbd50667b6d9baa27a615029732eab3a3d5fbece67dad63790a89854c59659ef54bd0c5940b85accf75608cca1bd582527d309a63e2a4b)
(pk 9 32 0x59ade2b63738ca18aab5281ed0dd50f92b4c4b2f98c0fdcb3e92a59f5c29ab4dfefe8e9756b3a31d5d5f9deeaff0a8902dcc2ac4e7bfdfc8f4b41af4863bd2fd83f243870e05fe23ba66258eab84bf32d33abcf2c9534cc7dcb1eae2c4ddc64045d674c68e536519882c48a31ef28abddce73e34f2d6e1fcc5f631f2c947f39f50a934f473447f1ea5dac4b0fe835bda77b0abe323957b96ef34bedd337d87a1625b58974525ebf10dd4a667f4931399466b2dd44c212b98369f28f04842dfd4ab90a8646cbf236835e9862239826ee831215f1250e3906af53662815509b90cbba0d6e9f3d27d8080b709e826e7ad4c950697c437787478e61a77cf8ca024fbe2c237ba0a4ead7b93762d487a3509be8d037cc815dd285511ec7dd1e2b71ba350598cfe58733bdc6aa9073e6b1e35d50bd86e51846ddddde8f072ae1ecbd4478a5f3fb4c8de5863b4c2544ba06d060e09ef014014ca6fd0a18cfe9961ecc94cb2ae23c225272dcc17dd875a03fc534640de8dc9b21540e55c165999fd63788706c17a90a041a5b9ac6117c26e20c8884759783c6141be9de23770c3029b3db2257dd4b3a514b07b6435675a91957d1ec128da6730fb770c8e2acf))))))))))))
(br 160
(br 143
(br 159
(pk 6 26 0x7c3f40acd1ba6b143dbc6db4c8bde4f694f8a26ac50beb369228d6f430df81cf40eab86ac53f8492da65a45b2609914de609717fbe227)
(br 123
(pk 8 23 0xf45cf0eed5d6613b8b85821161bce283ace89f73a94371152b2d258580dabb84352b4909d157ffe5d38be8e53e5bb0d82b3ae788ffeb93eeb322d821dd54b503d1da5a8ad3c22279b08c3e29d364f5158b77b938db3eebf26ede51da078dc84bf118a5125e113d44770019fadffe93de0760904614f9ccd62d7d2791da43eda2bf88a21f757bd863960ad487e1da48e538cca229799ac9db4abae43b9cceaa77e13ffe9a6499)
(pk 9 31 0x11dbcd5675ca6cd838476953698a61127566d49b65bd7f826d196927b4e04ce5967c15c87e3d36f30fad4eab3119b629928942ec5ef23d53192cb074d026987e107f824db78a6ef3087d9842bb3824a8114c6dafc184ac1d4062d14c1abf35bccc19b304fc8fb7a078470e0dc955de3b88fc13e99338c2f2fad31c91983341c9b8135c917b151b834441de5026615b87e20747a38d62d691994e92bf34e091c1aedbea05f6ea9fc53ff3855711dc43986b655d718f45a9a4f2533da59c11b302b4cfe3dc9a8c8883b399866fdf15cbc938ef2aec32c8eeda22713f9f10eb97d27a29185694718160891a49217d93893c72f28a464af30eee16091c711179a3df11843bb858229958eb02960cc8b797ee6aa57548112257f69204ba795b866e19ace6717461ff0c2821de4e1c27bff88fe4ab30ee092b454970e9824c81d6f1ffdc1408dc294ac8b2a62cf084f79042533cacdb06b7253966de55c0e8f6706b4ed2e6041ddc2969f7c447ac93a9a4b3ee6a836555dcad3e53ae536b785661c1304ccf39204edc14730747307fc0e2b71af)))
(br 155
(br 108
(pk 8 27 0x16f11d703fb3759d73bbe6dc4cb35bf0534c362e669394de80c2187e4ad6cd7ed25533d9655d1e270eea141bd5c0d00c6bacd356a653c0d59f3d1b925828a955c69a67a3c4e1dd1b83780c93b4961399e4a3727b5d80dd64b22d82cb5bd34b799090eea72cdb735bec1a29e4b7d1bb68d4b787ea984582e9bec0df8d2051dc1a539e5b5829a6ab8a8ea3525c935cc8271514f2fedc1b5bccf1e46f6a4f305d32af3530534ca8a9dbeccdf0e676d185a5f43e4f0989ef07769ade13f784d1)
(br 178
(pk 7 25 0x1b73ef076e326dd854d4de23be6f88fd22a8c6919bea7f7fe25774ccf1b983e6672a50d3cfb3af798277fd8647de6223d35eb8df9aef4559192798ca99bfa7666722e0a58d3be292a6f315755354d699fed4df279c58a19f95769157589de622d7595c96d94eea8c8981c5d94bc143219ef97)
(pk 9 30 0x97ae0d98cb7d0df67f6f84b0eece8f0ef33e957116f9a17b5cd6bf1eb4bccabb7d9c4cefe8c1dc341171c16ae069904c1ad32c2d5d1e0e6ab520d99fa30277a8f0714cd7feb238b0a267fcd61f67df1be9769f7a3dab9122b7fec31d171259ff827e5bd442638b0a8ee716ae29ccb0554510c2fdad5ae9af3bed28145a124f193ec4c7d649c0d194d33f050a193f45a6ea89b8cd97fe1dc44cf7987d2e6707b783712e26cb0eeed8e2c72e798dd5699fcf4678a132a09a79fbcb4b5ce3801b8e87fe67ade1c1b25c7edfcb0392b8d6543e1465c62cceeba9ce659ea8b6c5b7fee79cdd53207287fe2570991d2f8361f6a8e2829fea1b6ed4a77754d6b53fca1874bed48caeeeab6ed5c66b37613987ca1bf9b6b92286d955bc6a27e98ef2ab79aa44c61dca9fd02605faffea19c69cccf6a44dda41d721dca9b7fe8fd645a0d79aaec14d77c56a4f50d82acac5a2a5d9835dada6d5c71697ca9a6a3da95cfd5927b7c263310caa67d9b6bcc53eb)))
(br 127
(br 159
(pk 7 25 0x704ef1e6d94be414c6e10f92f79fb386fffd9fd26951577c42455549e155967af2583f4337f8c59ff9c35e7f259b60c836ccbbe8849292cfdc25f8f8c69e2759d95ca363b8543250fefc3e4177ce1af14dc73e27b7ee46a7659c5340ab92709785d53fbe2b169ab4cd551fb3e9aad31b63b944241d6f197efb41f71)
(br 167
(pk 7 21 0xee6308d0c55d6e15bcfde4974e14b3a69a96d95338c4d8b2db5c8cd1e0efb7ee1ddbe157bc6a129b1ce8a4b85a6944a963bd2b4c357ef82824b325c76745d22ce3d14f98d4320be23369b7ebcb799)
(pk 9 27 0xcd9299c6cc3e70b7c4c326138f6f2de2f97a2985fff1ff661f2a599f91e6d86d8cbe2132c23f2b025432592bacadfb9aafb0564554d615c78433255da929c14d3ae35bdcabff9d60f91e1135ef14fd6bdb7811ef3f0d45494ed4af4ab9adc21dcdb14eb78772a5bc442fbed6386afddc70eed4a6ee6fc2286fac75f79fadedf2ae6f913aee5c72873606f5258b1dcb16d65ffeeaf920fefde4bf2fcfec92d2f8cb05066fe49642694a293f10fc2a6494cc61dfa49b6d4d2f273841b65d70acc54fb6aa298cfb9ad0de4332c22b275368f66ef1a2a655e193577c36f4c1ee7e42ce061458bb1564cbaa3d05d7fad69b8573771c663d00531e863552ce5af09f7c43a74426eeb7c46115b7c66ea885fcc695369a6aaf794960bc6136357aecdb75c87771c95a346e5573c1b51138ac2aeb4d89c8902dbd3570bbd296f1150ca1feee14d5cdf54543619cdd576d9dc04667e8f3ed94011694322e3790c84d0967057c4332151d326a8b4dfc9bcfe961fd788ddccb33206fbc2b219de4e94487)))
(br 159
(pk 9 30 0x12f187bdbeb2da717c4ff478a015ca2976d004df5914df127b8ce40d3841ab7877eeff2ae6bd71bf7a71611c8b64cc7168234ccc0f8a3971fa8619efa886682199e928c21fe98d00b027db7c967c34d2ac8a638b40be271339a270673738f437f9c75b6c176dca50d2b8c7f9f87dc255dc67d8725df07ca6069b660bfd6629b9564ab8c334206cd37ea7c6db4dfe699559d713e73fdf1134db8a2abfe8cb9550c2b22cfffec94531ff8de3d1b7639aa516b2ae59bfc38ffb37464fe53eec59bee6e35ca3dae1f950ee8ddf14be25671f3889fcc153f5f87dd53fbe236c530fe661fcb848a8db0e4b195c3e6362b96860377c3b9aa27f316687f6e8caa28998f5f6680ddf50d167c45186de9a8493c544e96d470ade277fb04fc53accd6e57c53e17d7236de6271e8f92954532d0a8a39c1b5a87698db7f9c5b44dc5327be35e1436d4a275bccc339f359570be7d9855efa138aa09c4fbf17face9)
(br 167
(pk 8 20 0x491164ef8e2c94ab84bdf82895bf2fa724abade1a068614b9d72897a303582a192d828aff70977c55434bfd9828ad6fdb8c7363047706d6f7d40a5e8982990a60e32b79571b68a8739be1fe1073c125206864b098a0fd8b2872f99f48a60ad1e0e30a05673ac5ade67fabf7599d70c9df0a83bc93fbaae7b4a5cc6bfc14884dc0ea39c8b2cfd92c829712ef98c0f43694f8cdf160d78fb2110a2fc4d61a8411dff715192b08e0a110eeaa06a952fb79c223d67ef242baf13)
(pk 9 28 0x12b521401277d14fd69b17e44aca39c13a97d9430a9b727a2d5dae2199e5c5f5857eb5404d17c628b59cfec15befb50dc5cf0366457998ee152a629c643bb56484b46de4d1b3f08d53ef7a4cd4125bc7e9b61bf713a6a45759a5122516f8499884b53bb9e19bf95459fd3e8aa2d115d0d828275c513f70909910c97d89bfaf8e7973f74d8fd24aace4a226739edd5f82143fa539f7493f9aace750db6378cda95eafcaa6afee1ed790b056fb056f3f38b8dc3fe26cfb2b6b8a7e78f9f4cbacb79c45f0d48bfe2a8773f0ac97096d8496e4f8ae7bb6e375565e67f1581f95fa2a5c6f315e7490b5d54bfd824650925f6b16b2a29415c576cf5a4d2320ef9d54b16d2fdd9c35300b8a4bab7245d712e0a1eacbb6eab4b056749dfb31739d25bf5e0b6e890c0a9a86aff4919276b))))))
(br 166
(br 143
(br 125
(pk 9 33 0xd8add60d0eee108dec4dd2bec4f60ab260af6418f13d82e74f8cc4a4f128d527d55f6181b6973c66124de455fa1935073100c50e6a0ee26c58f62bfdc3304916d2634ee2382a064a4f305f2cf021c2c0fe260a4f14c30de8cde64da1a05f112b16765dc9c27b06a7b237ef362e4a19f890eee8c96eb12f0a05eaafb3d102d9aa575a4b841ab2817d9d44dd86f1a337a9cd4562c3babe637eeb94ef2f94309305b97aa6c9ea2fb89b277129586fb7a8215fb99ea347b9bd452412962281b9fdee2370f01e243bcc9eeb65aca6dc42087b9e07a7835c6ce279b6f3305bf08d533050e397c46130525b9604a19c66a50d027a3483d0cb564ba7901ee270a4ebebd6062a7cfff051be3828736f09ed725388bcd3670aeb206c5afede198c779b49456f5ca48e5f6d49e15cfa06b23d4dbe2ff13)
(br 123
(pk 8 23 0xea50ec5935dd0718da5db3eedd3a83fee4df551bb05046c5a512adb2c5a6fd49aa2bf7309fba103beda23d982ed4d8d5f113ceabd990db07afdfb87fdeefa0ec1444fb8f703ba96f19e8d5f13f9e2d4ac430d40308cde07711c2bdbaaedff8467b4d8db202c329d8be835e67109f3ba887be27b7586c55ff3fe051efbdc3b9fe3dcef14e95d43b9280d36b54ee7fe0a62814e6edbacaa710de5a938aa81a8be2eb50cf7b407e0aa207c55e8f7737e08d3ce618f44d4e2953591c9edf101b82ffbe910430da89549e395ebd463a181fe81ccce65fdcbaa642886c86bf77b9ccd85368a069126ded289)
(br 121
(pk 8 28 0x207350d29c3bafc9ac0d47b5d54d12f94ee3f206566d393ee40c88bacef5311ea30b0a15bd9f75c8a5d54dfa626ad34a4b31b16206334b6a31bfb9355f993c68666fff12fe229c6240df1551caf1501a2911f81c7757c337b12984221e1eed230f4ae28d032d155c4b300a53b4bc988e5fbbe2713ee3d57c3bcee38a2ff89101038c2f2b9601152f8af55fbf0773336ae486096ebb5a59d63be31e5f8f87b86924fff2068faf51e2233fd48fdd0f36a5e67af100c6e879f81c0fa6ff174ac090eb160f1fafdfe76ebe97c1de6f26f713fcffed87729ccf5c9101bff5fceec46d00cff9a9d52eaf4754cbd74c0f1e5e3c67f8d47ae9bffcfd81)
(pk 9 27 0x164d35150f87694e709158b4d41a47bed62c3540c46484827cc3c791746aea041aaf8a302250310106a780ded1dc4f32591993d5d4d1874ca1df81be60374cbf4ff272c6e1e08bee2b0f8459e27a9c642f46e1dd243570afcfc6e86cb95f87bccb6c7e13960f943098f799439dde472094f398c2819b597a6f650c6146e53a5f58e2987c351e845f75c8c84cd807f9d30d430bda050bd3693dee03ce14248b888dc9edaa2cb1fd8bb79a6516d8a4f1481753d45363f14df436d670c94883d0ca1a88d4592786f31b48390a8bbdca1915cac5896aab7df844618182b0c3274c1dfb990236fc5655390a5af8a6c67744bdee27e19ec26ad3dd4afa0281ab1a55269feeb7896e2f0be43f27ec86a57c355dd1e1f2a95947487a2ef9bc9e70312efcf27b309723b84f1845a1f14bf078c21c2b675f41dfb9efe246fa6037e572944918a99b7662b2c9ed22186de359d0d4ddf219fae7bec2b4279ba9bb44198ad2427b915ec0f711d4443baa06c4365f41c4bb6b7ff9442579070d8fd6389c5d08772d5d9b9c56f1127919452c1afa11cdb2cc50340e7))))
(br 127
(br 159
(pk 7 26 0x23ecb7c664f4531a6bfc542543137af0cd3abf38e1c829c26d9ecaf6f9749ab7c5d7ee7dcf6b6caf25d4d2f0ee50f0ca1c50c3e61ee8624af2a7e2bd44f7bdc26a1b4a8a9671030d7a5f0775bec5a5b9128f84325bd5f4667dd43157697254e3ba69bfc3b81e1db4530fbf71526b685e2a1f6fa0625cebd9c3ba1faabbdcc9ba2e87cfbbbddbe4a0d451aa0358b071fa6ad3fb)
(br 167
(pk 8 20 0x40cad47483d639f7ea9f10dfbac30f46f8ef88187e0a552075e60a9623d091f6a39248bdd6ff18c4e860452c35925afa9ff4346e29ca84439572aabf353fd62cb52dbd332274b78a8a3924d4d2610f1577b23e5e351cf84b36a2af62cb16444ba203b8e37d303de430e91c91e5b14d3248d7ecdbbec82abd243e2297d72b16538363ba5072eb79155560a8a92e108b65861dc360d6e562c3c3281bd8a985528974c881ec311ff34d09641f43103630b68fee4513713dd1c20e21972f61dd29f711618ba4b7ee8aa189)
(br 179
(br 122
(pk 7 19 0x4dd11693cbf309c425fee44664deb2f33526f134ee0f56ea269f9199727b1abc2a5128bace8cc8b154eed37dc14114b70abeef706cfb9ece22d7eeb98182365531e629286ab1d722a71f50e2c7a8a0ef22d19a770995369e19b7155131ab93dbf73052ca0e99912c63259ecbab3432fc92321b0711389ed43ff)
(pk 9 23 0x13c65652dfe2183897d6599c58f4fbbe97cfbe57e076fd79d6e389bcc2a81a6a3d4f8892d5f828ac3a3dc77465393d6381c6ab508a58c9c2901038886ddaa066c2c064f7460d8f4a7ff166256a50d4e09af699a7ea818c2277052ca580d8732430db3e911f2be71e86e560adf33d5e561431a9b68dc3bade53888447efc2a7655edf6a68a50d3dca0736c9681a8ba37af996a32f3698ac9612ef77ee712a50fecfc18e9bde4c2ff69bd4dffa5cbecf864a998deb64df2272ad46d8374de2d797d2a6b2ffaf37fec57efd0cfa192b3b943286c630bc96da6ad325a7903592788a86ff7a96d89c90367d279f47b92fa747355c1d7f5e60b14f254a1fdcd4636e43b81bb793bbd8b3357d5a9164f51718cc62c2766ba40d9ec7ab958bb30ab4e993536e556f327d8a7c23cc6ea6efa2a221dda6578ec21311bb9b3ad31687c5705237699993560a37ba293c4a5))
(pk 9 31 0x143120da8b95033617ab0cdfaf794be1fb88f656e36dc0db6e4e7de10adbc47a885ff5a644a213ff8ffd5c8bc85e844b12dc5b71906d43dd0a71b62a9abd5ba8a4b23f6077759ec486afb05fb7138a856de95873e4ea68e42b61da8a1b05ff61883148d46e53abe158363b81b0e11a43365841dd5706436501c550f740de2b5bdc643b86a23411a561de6cbe34c9e44ab86a942b06dfe274fcb38615991984ca70ade655c3ef884c1dfe33c7603550964bcbcd8655c1c3bcee13c9c72b1f843d1b093e6a0f6f1364a35488d929d46e53abeb7b843b84b0cabd783f4ee2355f072b7dc2093d75484cad5521548eea008abd1a77026e24ae6acca708ff8a61a896bd5f70f7b81b074be637c9175862189dc253abe097dddee3cff8392c24fbbbdd5e2189e6ac5f583b895143b8390a8bfc8abe55cb3eb0372fa867df6e7fbbdca9148a9dd535bdd5e2aeb2aeb784555ec4b25490d4f69b5bc272b7258b12c88aa35fbbf))))
(br 155
(br 123
(pk 8 31 0x570eba2976c1b0ee3eafacc4e55c13435f8c2001ff691694697943f327c860f8caa99e450c654ff8b9dd52bf4320267224bdabccff28624863d18436d9e7d33c7a1ebf3f339571b753afcabacc3b88ade518c21496954a1fb133ef87d15251f8baeda3a91769c630a2ef8434a3ab6aa81ecf36a0822956f57dd51eb98db9e9f9fe32730f5537aa5c5d27c4e736eda62133b8121a1a90566b78c2755fcd83ff1c14bf6ddd)
(br 121
(pk 8 27 0x40f3a5d5f1851ebf69072cad5a52c61818a98d4eeb573ce62d1c8cceab3ca37e49937c3cd33449d3590ddc671ee934d3be0f799be3f1406ec5544b2db185fef201455dd719ccf4d3ae2df9d3506c7a14e2a9bf39108d9078548df68715303e98a8ee07c45b4cefc0ef24a7315bc354d079852826ec4623e8dd1e1299878c2112a0fe9077f966be71121d1a503bd9220981903ff3b663174977f399c3707afcfc07129157c3b9c41dcfde7656f0fbb6cf)
(pk 9 25 0x3f749eb161ffee06ffaccff151b60e53e5894c2797107dfeafbec53ed388dba2279903ede0fcd3fc8977ce5112818b79c41ea71b6275478ef3791cb2c713082345ba660dbfb36bf69cb81e1865c6db3c25a193f4c5673119a25baeeb91eb7472c301b1f8a22e77925a5d7f6607f4c133b9989b8a274bb4cab988876a048fb3f1c45ce678ccc233d987c7abf090e33fd6e84afda597641ab7567cc69950af913be70fd983f1596bf2c90c1fdd34f98ce7cf315114db6e392ae26ebd7fb1bc004f3ce7a879219be914a9a6c6d9d301cd7c85b666fa22252eb9e431575c7fba7d63b8e38b479571f1f8c2cb0fc512db3fff31bca4ff55cc43bb2c178820e45db6dc7168f1f8f8c5284526de07e30a43b8864e25fcade7d8bc717b7383f7e65cd07c3c92491f07d8ad5f57e9acb0796fa40fb2bafd5f001bd14c1c1fffe703769d1f933e98bbe28d0c7a818538771979acd36296d92f39ffba50d291748c2497984d9792d)))
(br 123
(br 167
(pk 7 24 0x4936ffcad7ee15721593758e50d04c15b77f8697a6660b9c699a8f8561c9ab982d2b2a14edbb3cd6ba34878ace66375485437f8031a83acd56705551432baf0ac2ba19555eae90319efb49b7ce51fee7afc42bd6117c53b98a872e15b0550d9df131120396e3ac918feeff139570575b8e42af8dca1a7cfc581f7abf168362916d2fa2ab7ae4a71998b3d1)
(pk 9 24 0x1ae54349e7360a08b053d38d0f6f4b50dc56d22d678c1546aa4d38d168ad7e223e07e2f587e23be24e9af0f534449bd716c56576ddbe3ef887f77198455418e66434bda452308ea51b48ca067ddf14d8bb82abdd7f40d9c706feafc849b9ab6eb79030cc4913e23922df71c13ae1b7d6c17e8758a84237e61dbe5c9707b82891501440c8cbe150a99e246a217d13779b7cc2206540d59e611ed6dee88ddb72a0d9877f2450fea88b6bc3ee2189798e52455b726d115e70d8449e76f6dc6c245287286df6b9f70503c927b8dd62a8b4a87e4e0dbcc6fc9d24de703f2a0f196bbac4e1c1b799b6072985a840f7e8a2bff182912d43635c97e0a27fccf07b8c6d8a71b60181b111f0948cbe089fbee1f94c0dde8221e883fd667af1d7a41c7eaf61b3a6d7a36ccf492b19c3e569e1af4489501244fb826fc552705006af5175dcb1))
(br 199
(pk 8 24 0x3e890492e068119182fd5b640a5ce17df629be2ddda4215d707e253c13a6320d848db399c5c64b9d36a2d24f216e8e2d888b96e3696d15acdf642e792d0c4582a5eeb62da923f6ebcddb158b535a4d2949e38b21290a9038b8618ed40d45b6d35f6298db50dafe43b617903f115b051c58717f7b4e37df938d0463965be3c36f6e3116d912576c357db2dae1c7f9cf366635869bbe6b9e7677e0f)
(br 195
(pk 7 22 0xe3ffed1b62ab95bd36270b98ab7e587badd19c73f08dc432589bb5ccc1c367bf322910fc1de7f611f222974b085f13becac2b38513729c7217bae481a1587e0a159bb96aa6b847056259af21)
(br 159
(pk 8 29 0x5971c1c9d14c6d9e6fb7d71cf59d6d091522a5286976fb5c435cc085e01b430e8f29d2e4f1577b8777986886e10eeea9b092c35202815027dc2f728386ce215d714c2a3f275f4fb15518a8142f0e3be1ceabd52efb87770eea5f6d05776e42a8149d47b0d62dc77dae56f7087709696d4bf3e14b6a53300d9985e555e8fd3ea71b6b91c5b10ff36dc21dda9ac58032db7992c7a9f40120a17d72dae3694d59c52d0ad7853d787b36d67f52f98b8c3bb84b7bfdc4d7125794ca2947bdafb5c972716b839eda6540df9e7)
(br 193
(pk 0 0 0x0)
(br 167
(pk 9 28 0x110eeeb46e53a3d62ce141c5626e4b2f41b29cd8628ca8ffae445bd60b62cd306c44b6dea11ff812597a71ff86881602e148158774819ffbbf67307706a492f87158d4e3a485e8f06a372ae1dc69c98157c757b3056fbaa5d37496679ccac4eff24b0581fee60a70a2994e36c70a357d86435281e698662ee8673b92a8867e88dfdbb6732d097828e2cababea27319d20b6c3b2b8a62b7db8e36d4465e77554c1544df2baf2bc497a36c1d08fa2d5ebc9cc7217bacd25653a899f15c255d5f092ad0c2af5f49073eeeb0bc17dc9cc5303ef5f1511950df6e3068db71d5ec4db839828386d8381e3e48b74cb165d7d92d4301b1e352a8b29482e3bca0562ebc63fdc8192a2a12bc49357aff855c9d245307708a8c701a0de98db14c8bed435792d881fe25c9934cc4df81909a79d4ee12a192c6401cb8bd629715158e2d168e7)
(pk 7 20 0x7fbe20e10f4f7ca9954ffa18f8d788cb8aed7a58dfd34a005c15032512579b678d322ae3881b0eaa00227709cca24471c175cbd1cd7bbe530fbe9abe458a64b4baf51b8ca86549215c157a60b62d5e12519b7c453b90f886d3a0020fc2faba7dc862989b95464db0ee9257ef455c2563f740f4c0e2f3893a4a54c652e2b678edaaa5df4c6929dd034f))))))))))
(br 169
(br 143
(br 123
(pk 8 32 0xf545355b5d516d1093f93a393a936d5639edab8eaa2f5ff4d8c2a789f3e12f8a1c5a2927b1b73dd53fbd4c2513db0dfeb51c9522787745b24504b3c3fc06e8c39d157b0e5f72a7c7af515230ac9fdd573e0660e93fc730e5b6ea8a4fe099a2eb9e2a48bc142d22d8e46d35cf597f9537ab5714af4feea93d3e2a44612d29b423d93ca1e94db057fadc078a229bdcf754feb281b6ee89a8a1c9d2a605919cc8b603312c25b8a96aeb2d275cda500e5ac6416e8e485429447740cf6618770b60aff28e0938d382908db754f69f1e8b4ebf1061450b1b69f0fb371f8c2eae4d12049f8719e3f7fcbc2d1cf8d3fd530b508172f81b8c2d5eba5105deaee02166b057542f58ff130550f4824a3fe9e636af88d0f8773193dec30768598b99d1a8535cd99)
(br 127
(pk 8 25 0x1f12530530a7d638e430f93c991a666883c43ee99c008f4f897b91e1b8a28f30c517af89855e1543e0a678be796992a28fd5e126d9037c4ffb6c4a8a7b915041b67f2dd379c7a51a5e9f06ec35abaa4aed8a5cfa1895363dd03421940f48a1d759d771fa6da56384b6d87c3ba064a3dee89caa3dd3cc14649620c53cd11e95e9e279ee57b68493a0e4a279eee519a18229d1ee33def49a9270f23cf66783c06ffc6da4842888f59c84329543286fe7f83de49444ffa91ea10a73618fd434f90bb64f2592891c21dc214446d97bbbb421af87720b9e4b25456d3d9fdba199207910c96d8cddff1a35557a4a0b117c4dbfdca1b3b89c27b51af0167b3999793e2aa67b4a6d63bb6275b629cd9)
(pk 9 28 0x78c2e6f540c7a6863bd928e430bd43e6b1f8ca789ea31ee0650cf6441c30e98480fa7e4c19b23ffc633d061814d8b4e23f7f8e53496fb080084a074447b5747491f867fc33b4ff3d1118c65fedaf0aa1bdee84f32168492870fdcd430c22d3ceed90c3ca36e0f191f030fa7471d9144c2c65b9d5035dcf6139c20d0ace07671f389e79e2a613a44bf51a43e286120bc98ff89abfda7c9957c62af81d2c6362c5d6ebbdcce27219f177bba89dc3c79ecb57c47c81a3df10f0c31457fc9981c14324d28a87663cb2f6512d0fb3a136983fe3a94363255a87d037b22c7ebb8e7869a0e126d80e819a3139bfcc62e877ce36c82af820fa88d674b79c0ee6f270a0fa18af873d23ec8e62858f71b0c7ebba0a878215ff27f0efb08f4e15649e03e0cd2a8b59fe20c21b14bbdcb6552093da564409cc3fc6c712b0d82f5818f8c7a873e608772550cb6f63d9541c0b0f5171af)))
(br 127
(br 167
(pk 8 20 0x6325a8640cdb6a5d19add62a6ff08c81b06afb0b6e86dd757aaf91495ec1c3cb21b6af8aadb4b050774aaa0ee814aadd19422105ff9be674b5e0583abd6a9f2d9ac55d6d2431edbe8f207fe4b25708cc957da95f9ef7c2aefad8369f491f627d1a0099da6864b3ed2967740b49ff709d5324e0585d1dca1c973c36f8465052beb46a18003bf4443eac149628a5ee9baa988fffe102c4825291)
(br 179
(pk 8 21 0x4bce8ca287cf5131edbad1a85070f84980c866d8242dcf077a22ae1b52fda96f93914886102c9b437b2871e5526ca47e7896db947a1fc557b955430fef97e4e4513c928bf89d594b207e4d35f3e5a935a5e49e8f7a8f435070bc313a0e50cfd1e186293c8b286d35e2a0d43bb84fea24e2be868a8f922742703286966ae1ff3f637eccb7190c95798db3d6484edf22698aa2c1af0a061534bf66e13ed2cb3a1847d433036a8329d9a85be36818773f93c4a512c5d2caccc937f90d41df9e54cea89b4c2232944588d1154552292542e9c387430777fdd)
(br 187
(pk 8 26 0x1fe4d0b2743b84fc740a058fefd166b7df6edb386da13fbc87caa8143bd99ac4ef08a2219fafd1e828aa5b7e63eefe008878c0930bfc4b427f138ab05401799787efb70cd8f3fbaf37d5e9b3ecfc1b7f7431510a584b05220ad9b84361b34be44e1a0333bdb28b3a2454c7b1aa07cf4d4a265293445644af6154587702fccf24e1519ff3fe0609e19037f0f6ff43dd2fde55ff1)
(pk 9 26 0x8afb1fe3d771561bc8c207730acd7917e223d2e0a25dd1f76436ecdd6222cfabf750d3a47d10f83b0a52c9ee1fbfc44b0898957ac3210f84caf5bcae5104ebbf1df16d95f36d251e0d9e6b082c54c80b16decdb57d446a5ab82f7cff27825fe4f9a136dc16f61841b0596d450537c647e490dadb36eeb517f93a8026dd99a93e236c6a44cdd5cdfb8b4ee2bd181606f57f32893c54e3a02ffcae6f83b8b6f735feeb799526fbd42494a24ea2ce66fc0de7c671927576b16724431b61b6d61ddfb85ef36a63cb5494ee4b15240d296c5ba18b6f75e01b7b6ae4a6582a06f3719c595ec33f9aa81bac26dd25a862a3f4eff67f9eca19ee80d82be2df0923e8945291bf38c4535c315279fd442496696316f052efba10dbe6d9a9a19fb898353f286440ef35004b67ee7e2d9c58b7ba7efa9a03101258fdd1adb2512c7fdf250d7ec814667708343217a877115dd034ee4bc657d177e979381b6f33853548036dd9c85435b253d8ff7c671fa74dd5b3c8968427203431fb056f89edf10c82bcc6dabd4375ad8223ba86eabd8652df87edd35482bfec7b23ede77e4f1f55))))
(br 123
(br 167
(pk 8 25 0x3fdb751591d45aea9fd65dee819cc54f6319d68629206a32e5912154bfbbfe2a86db8776e9282c82ac9ecbf0586c36cb4d5df737d7e1fef728ea55d2d6f488737bd207d446d904b41d03399298284f5bf7c5ba5b6bb84b7c9cf52de0a32252ee18439d5f764fbbbdccf51149165edf08de81f8eae817a5f1168c3be2df1f02f0502e4878225b25f1dfed3b84817fb9f192ff1bffba1385d4c142f7c6ba4a323f17f11692b4d1ce50dbe0e5baf)
(pk 9 29 0x17e0dabee11b62ff8c1b8f88e15277985ed485f2d10fc59d362ccff9d7e7e0363e9b677d90c4d3f16a050ee4e91c850046d8366170c57abaad49fca1d1251d6ee327de934a7407e3eb228926d914816d2b20e298db4b96ebd275a96df7c0f8288e7ff88e3b527a7e186483e19dbcf81e6c3c9adb8f44a8b36392292be2d82ac9a350be271df9c6821df8fd5d5eb6e29df338ffba0b7d91d8682309f7a40e42afa7dbabf46ca3759111b1ea79f657cbbfe0f44b9dbe1ebc33eae4dd8de1f1960a4add33efb8ea27095251847ac1c4105b3d880e2522e65b654d3550c253e633f8a99ebaa1fd90aee9c75522a4ea38d533f8370a908d992e8f7a0e45f88fce33df7c9e7aa28770f90566e38894773158b05910895493ae725c585fec30fefe924ababf273d4451494e782925be2a41de62c21b8db32196f92ed5c1b218f5c2caea22a4b24e13b3c2d0ebd4d9b6d3c3c12a1915d5445493da40e97ce074a679216902e9672708dd0cc84f829c60df7430acaf47e4eb494739c5b71cc2c192eacce3fe1faff74ff1862914c6dd57c670f7ff70ffea751e8b53b9c295444ba4b6f89bf030937e7cd3824faf6b))
(pk 9 33 0x17ef9824292f58021c5befb607ce2c3ffc77ce3a27b38600cb9beaa7af5405fd8b4392c0f4303d785baf1107a86124b15281816a1bd83908e2caa276e8672263fddf15fb0492fbbb9cfa22bf77f52852dd78c6aa977bc4fdcb67350a1dc2141e08b1b3186a2a42ca607abc39ea38d8e2a8babba1143bf64e12be8a483d9d4a2860795fdd0585e6ede8aab65eb59eba9df09259e6bec96529e86eabe6ea8616e1070f60bfc24e64d1ad8e59ec92b487c84c85bc57a8a586ce4177ec916751747bbb630b9454e6275a965ba6efaad4fe2b24f557d9ce6754badb674966e85e67bff845b40f48b75e124a6ef3c3e338284e9bed54d8430d9eb7a4b24886bdc15adc714c7c42382a86c044370a485e4f09058f844a99e1033467338910062985e25f38a95d03666798286c16119b0ee1c51058777fef92d829041b5e99e6b3f0e3220bba75e00ceafbdf37df737e04178885f0f85966afff091530543f206d9e4b36c1dca14d8525036777c3e8160a94f5321b6afadb14d))))
(br 172
(br 143
(pk 9 34 0xbd14448248d6f61a80dca539ac384fe6e79d5eacea4847a562e8610d3c23b227a14d5037f81f40de6b46430bccf5a87730c8ea20d83d379ec4a06c34ee29aee9794e1f1689903ff3ff75355a35bc3b8727dacf3920fcdc52064da1f904efedd58b4b04d13433d88d31a5b6ce8e5a5ea459c2ac59993de5355940be2ff40ebcb63cd0c4f9c0f1348e730e29184b717429c382cd6d48367b1f8ba4e31c51c86703691292206a7207febc5662e8f5f604398926f9b5f04af47f27ce20624529a737d6705abe40d8f91ecff0eb1645af566292a6f2f54d2db13abfba1fd8d2c29d2d037abff9f82850d03631c8b5364f2db137921675918d0311a2eb393c96b169b81286b6073992d37be2ce811e2d0308cf688a2e95c0e5a8e0d4d8c200dca7ef0294e06c5eb7b52c3792dc50bbbb722f43c1a276a4d67b2ae07f35bc3b8a586308e566ff3ff748181943b25b96d943cebe2d26c24f0f92dcf3f85e25e7cb)
(br 155
(br 121
(pk 6 20 0xf4f606b92e6ca3c4eedaf119e07bf3e7efca0ef257e5c5b7ae29d2c2db1d98c6028964feff3cd240e28497a7ae7b5cb3972ca5da87c6c9e89dbe2a1fdd)
(br 109
(pk 8 22 0x37d641f13039ead536ce4f35c0e098f8263f6b199e6b72e29f75f6afacb7d9cc11dc3d4ba20fb7d9ccf1ebeb1903374a91f7dac92ed6cedfa3f5ba4b49117a93d65f6b6cc154c30b18d62a6c592eceddc4711e8ac27d2db677c9e6b7660491de53a9b072db26f3a3727eae19f00872784d656a5e25ad46ef9bf0337fbdd5dff01f74f35b1540ca33e35e76ae19bed4e15799ac7ca224bd09b8777b83d6f06a6817c7358e2c0f87d7fb96239243c819509794babe6fdabaf48fb2dbc81caa0647c116ed5ba40e5d86fdc5389b9)
(pk 8 26 0x245ba2017f5c7a2938d96ef8b577ab2ecc27fc47a8d9e95a943e79f56f9a8e5f25b3cb9e30a5b0f04730c78f05849557dab9460f1f8266df16598e09d5eae7827e9c58f338b4f0253560bfd6645825cc1f9a0959cfae6351331f471623f5de41a66f5b30933af2a707d8ad5247e2d05abe1c5b48382dcf3aa86f2a3832e8180bf231bf94619f3d4406e747bac1e9bfe5114a6b0cfc07fb313081f2c62791f07e91a47d1cff5b3d6d4a1b3bfcf364f2cfea03cd5fb87d348eb54bc0fe838b1fa3c7d96479f0531113e75aea77cf2287affece94e75278e2cf2550331a892c5bba1abd9bfadec35a849ed9fc1b9d87823084fa4bdfa67756a66c281b9e50ec99fd450f3be89e88ce55abbcc247b7267088c21345eb2e1cbff7dbad713)))
(br 127
(pk 8 28 0x35a367ff013f8d7037dbbdc527d5b626afb9ed24d45b24104fc40e61044b6c4e0a1087f50b6cfe29134da2f2074d7a9055f1849eeb51af1443a6af8a4b3a3d14b0c85e43ec15cf27a067fdd3741dfbabea25b454b036fdc44cc6af8281c9246864e02c260eaf7eed630ef915436f9145bc0c9fa1987be79d78a87a44d4ebe7e6a47e3e6ff922c9063ef84fa94360a960fe688f9a71c4ba35c8f75d1151be868184bb31ff58e2de463c14a1cd4519b5e797aeffd3f728ff9ff62f74fdd5f4d7ec3c8f7d2d9f1577747162db17bec8fafcb)
(br 123
(br 171
(pk 6 27 0x1f41d9cb60db34db74c66fff99f058dea22f53733dc65eb38c20f71b0a6b746411e89b833614557a7e9786697d70cdd60b1f0a9ae1f75b7c7a673e2cb4abe24f5ff3ff5f05)
(pk 9 26 0xcf9d2f8dec32852d31bc00a4a90a1394cce556fa18fdd5f17c372101b068bbf43f2ab79f4883ea76199d0dd5f8a599f71bff1f7389c3e7a6708a36cf2cffc1b4306ceab7abec32d7f70ee630f9f45bffa68bace867ae24d7f500a4281aa8aa45fb829f497db68acfbe058a3f6ffcf8219b5c2b145787ecfadfee38266de6c147a7fc9249383e3bb3adfc614e59b054767a00abdfe331e836610cc0d11ff13a07ba0863e2a0b7d7e2c72dd3d82f0e615fb95727c9b8c60f82966c14d84aba8b57aeb7cb307d73cdf5be1dc1b5eb527e61b5c9c9f26cfdaedf1cb050bda957b74f43dffc908d7c2ce6e2b0c54fe5576df8b22a16e9ff436bb7c1aaf692afd6d61983a8a7ca70581d7207e1dd6255f177eb0cfaa727dac23f7140fae1982c7f8245156378a6f3286df61b0554ea6bff06604fd2ec23e6b8a235cf7ab7da43fc104ebd98f5b3fb2cdf75757e5c7c49ec6c16fa5cdfce9d5ab93a7d5e8a7fe1998f4c0137d0307e2bd52e6b6bc904bfc54feb5d2e0b1d79f82863fab2fb7ab9e45ff07ef8a7c1b149eb2c6c66af954c6277d966c6d644d12ce092f256d9660ea14c681953dd0f))
(pk 9 31 0x3aabcc143886fb675442260f902c1787111fff83bcfb05df3053aadb05ea201c36cffc735b6c15f4b6752be243beb9458231e0a96579500e8168efabe5b6c149f2e2bd2f445d2a6122a11c1207ab93ee4179ac7e55cff928029a9055c8498c54167fa5c468353629ade449e27a5d0c598161e2d877f311c3ade9a0d25ca93a13165c3f5ddb691c8e2c0fdf6a54360849bb0240b7e6a0502c8b23fec01b53fb90503d55dee179ae0e7989e57748dac590216e3b49543405b743ac779bd9bef31dc29a0414fcc2e7cfb6f0a854a6b6799399814e556f3306f5dbec42daf3e96c1b0693c66b2178a4fe4b50c0bdf25ebc4fd7b17c407cebcdebae37ef5148dfcd43ff3cc9f3e581c3bb482cab9ade6416ea86f540c5d4098d444ee53817be1dc5d35e8e731a5e512a4f08c0bad88b43387b979b525391e2914c4a62cc966629f3c7b3138b60a1160b5f038be0f1f)))))
(br 181
(br 127
(br 66
(pk 8 22 0x53bdbaa0b60a81bedf5c2f51aa7b0904efc3dc8b794e4360ae15e63da58fb3376e864d36c4b2507169ec133f8a03c266030b16dec3bdc8fcb9b787ffe0bcdbbd3ea875e0592cf6e1358975eff4f0afe12de613ead89652d52df7a25d34d41609d4e0589c3af5664157236ff7143a3d597c219f7050920af33f99d33138db03a07ba19d20903b55eab7896e43f271abba4179898b36afd99d4f04d6cfa4b5e60bd507e264f3db8c4eeaabc96d27547b4bf3a1d0a26e90c30334b1bebd5b481c5207fe384a52dc6ea9f68650c7b4afe1fd2adb287f64792d03254f2692d7c9)
(br 209
(pk 7 21 0x359847989f721f5b62267298d6e635c0ccf2e5e61f1ffd89c4c9226ce6782c01905510910ecc67917592768a226aa33c9c3826678fc9d412492f1c5b856627798ffec5f17a1dff71f889b67919b052d84906bc6e9983b689ca3cb)
(br 53
(pk 8 23 0x1c96bac82a494ee8de62767249012a9f8aa3fae92c0eaeb5216c925ed338c2d61fe581e0ecb4d2089db6e5e05b6e929dda6bb905444b0345259aefcc16bc19c14b7d503c959c4ed357a2a06fac15d5d27a897ba4da2ce1250d04ae8fc4d153c2505953c144b5e07d300afa258a7dff3589688672c9a0fa19ca4ab6690cf0540d5e9b7e57fd99d6982c44964d8a2750cf7ba19206ff92dd03e8646e297d694a673f24fa9728a53d12488f5899432864bdd29df6fa3749d034ace695167134f047ebaceb4a38b0973b82bcc9624f6105ba33496ce4d8193df5773ef4a5eaf1f74303c4cfc099fa53aa0fd64538b09503ce80531b4a6bfdd52de0a3d897ba25d0df481872fcd631dd196db49957c913a2a89cf77ecbf32a9)
(pk 8 21 0x1b72c1d8292cc61ed2ff672d945545507d0c6409df9383d960ee16a6e54bc8f5516eeb39fe6835253f375433f9c79ca1ff96dea5b63324a251dd28c4f92015ca356373742ca3ff6650c3f0e132deaa29d255d7925aeed334b66b65fd13d9d8296c0fa35e1fc6a6a8e5eadd40cd66dcecb0b6e2b743bc9152ce794f3526a8d7fd8b625985f6863f2beb6e34f6733ffa2903da22ffd989fe425a7adb2062436ebcd2123f57d10777595de110dcf6dc3fa14f65b4a40ab928adbfb0434a4f286a30669f5e59ee84f5f1b65cb3bb7129912ea426278256dbbd512d5e57fdabeb78fdba6759d155ef3f68895355cbadb74bd7eaf0e6e9d513ff12c3294fb81865537d57b38f6d6ff3fc390325cd648346bdf0ad3))))
(br 123
(br 121
(pk 7 25 0xa515b4b60eceb6e33fa644e54d37b3931694fb3525f0c4be9259dc8a4a974d6731af5819fc6745b9700a3085ad4d602e77d261b19a5467f121aa4d7498991534ace7f0a31d522957cb6c2f0719a6b8c7e162e9fc944b6ee676dfe2dbfab3117185fd53e934cbb682277d2fa124a0edbbfd0641d70e10f0b46ee33852b38c724edcf67dff2a9037d6373cb5f575)
(br 109
(pk 8 24 0x49126e73a9ad4c92357df56eb04664a1fc0c3fa25181e1f03dad1c40ce67e2f6b87eff058938fac38ceb58d726ba3ac7d9d2068d93c1beee0d7d65b194d2d03879522c76b07bf07d3f0eaeaee755f8786a1a3438785ef31f8c2519681ca91c9729e076b3d9736f2db3c475756e178fd676e54333aea1a9cc02a8c193424cf58edb65b79973065385e2d0feef9c11eb0bf68835b07c1c0f2d0064e80e679f8e46dabe432bed60fc18bdc3207d1b903f06b7f4f5fb3d8b6e487e122377e9e20fef5906f560a060dd7e75bb925473844019055c89bb5de6eb06ebf1c93d7aa328ed97)
(pk 9 25 0xe48e294fd0d66734bb85cf5102e0666f37483cd3ea25fa6db511cb3eb58e3920bebcc2f754b6db5ea64514a1c5b67edd0b6c496a6525d573dbace91bb526a52e16b1cf63e33a95d4e781e5b4d4255ed74d3ab7495d513dafa8a998baacea8c9b030edfd2d4f8c2dd6743294ea8189d355f440bc1035ae10c3fe64705e4dcafeb76dd53de911c65f40dd27d54cb7b71a41a72754d55d0f873ea81a5c0d122ab0aa2e30347253a4f59d6441eafda663d8549030e4760afdd6f33371822e8612ea8ce9274d208abaffe193589cf69709064fc3c1fb5b3d357e62d74f269acae8db492796cc452e8e867af9a066dd287c7fb5b046d87ce6417d6a6e8d7acde7cfa273ee62c0e3540ca57674ceb15e21dcb67fc93efaa50c265c6b9f1fe1decfc0ce89f9442dea7309319353c3fdb947a31aeba5129799916da69fca1897a8ca7c9dc9b99d7326d13abf4b92429fb9f83216a1cba0629db751094b060931b6eff750e76e7)))
(br 125
(pk 7 27 0x7a903629aa51748995ccc626d894246d86a92978dc9e412586362af8bb431c2feafeb88eb87623f47a05a90d55f06f29c96a1d102d451eef7cb36b5b6e57deccbb7a68e162af9acfeb65bfff38616d2d79b057e0f)
(br 155
(br 93
(pk 7 34 0x35c3cb3f23e2966e5bae2d95de63f1c946eb76c46c353e634114a95b6e8c529f1f8347d9b96e46d04b95851e19aaa6993e96914c2219d5826bbd53a5c619da1b751e1dd66f5798b41ac10bc946a454b4fb8c6122dd53fbb79649819e49ca1e7)
(pk 9 23 0x68d8d2e0dc35c117abe1ca5baaf525e8873e45b122532ff172164aff47bb7e1455268db1cff8196f9f7d28b3d16192c45732e697db06065be861ceddfe05eb6549725cfda7f4cf21ccbdd25cb6a19adeab94d69dae58387c3b96d2eaf92ea720aeb1176f696702f692e30915cfd2fde4d3434fad5bafb242de599dc14d453fd69094b168a5d35356a5028db2589cc6c17598a4bfc8b6f6950c8be5cf7523dfefe2509fc848ba5b60e5ab4dd57ab0c9631c7cf2b757dfe0968d10c5344f26116a39fb14091ce892fe96e22d679970dbfd32a2aa12e8a5dd52dcabb4d8396258a76dfcbfc2495eaa2fe138cc1f0e823cd13eada3cea9a0e05ff89c5b14ff6de1398bd52efe1fffe86514b6dc7576e32b93117b8882cf297193abee9c91cdf5437853aa699e7d70c54e19ae74e4e76d23bcc62bf1ee1a64cea9c9629c6a9408edceacc61818ba138a7dbcf33a089303206c4352d89f49030f04b186666fa42f06e0f4d72d7ccffe34c95bdfe2a4b6c1b9a694aa0f6b035e780bcea9cc6afbff8f05))
(pk 9 31 0x167725bd4e7b1163b82cfa0d5b3eff973ba07f99981e6102cb6b30f8c24d46ce6a217ccf7dd2695bba3139571170e77541d2f60ae798c657eafa4a063392b05bae78ca8e9a06930251943b527bfc2227bcbf757d7f72a71f9445b6c6326753b8d0328d6aff27afc9c3a3c15e55f73df646982aae67c17189dbadb6518534307792160687b10c15db793aa898cfe818a7392cc6b8d82dd50df60f62822db33cdb169ac7161fc4b6dd63a9f0557dcf70bc844941a12e7c0a884704c1fb046ef5c154557399304db50dba0fda25dc636a9f75f6cae05e0e5bacb67f96ecccfa4c1488239e7c658ff3f4667b1c4ec90e7b5f465663f746c34fbfcdb83030b9c1cb31a818cc5f14305946da29a3ccc3ccae2d90efc50ccd827d5b4728eb8dd1e2fb33185a583e60f107a699a86faf51c3b7389799d14a03c2cb64a6eb1bc7be350ccc25a2cc2ce9e6d03c92783cb6b323b5de6674a3f0fbadbad647b052e226dbcc5)))))
(br 127
(br 167
(pk 7 27 0x97cc77981b4cb6d5c3b96dbe29bc60b030ee38b75a3cb6f37245953184f62f62bad7eaf478c269b2f52d877df16d5e96173a7032a60b11e108a110f547c41643650369abfba25ad68631cee40dfb835a1bf8a726a9681a522935f52db636dd50ffc8f1a6c6391775497e062cdc96fa31a98fdf2c5a50b0cdeae8e4004a770a28045ce158d3d56d9354b35935b799)
(pk 9 28 0x5ffadc8361d5d0f8fe4697fa59d7553e2c28537efb6e597b2776dd3c7ff21dc9a4f4b12cf6f5dd37cffb24f818d3bedd27bcc515e1cb69aac9aca740d2871618579b3df3da060bf8d254be646ae646a842d367ffbe8ac067b27ae43b92b6e2619452298df638b2db25baaf579b22e51f037d847bbeb538287cf2d3697da286ae14a02de5fe65c61a9fefdec725b74384b8192912069e3d49503322640c2ea5bf84aaf98c9e7f4b2a75e595e87dfbb8ef54eee5198384de629194525a18b3e63f7db3ae35f8ccf551a069f046d75ca8f594fcd2d7057939629357d88b85285b766e14d1755f7fbaa63593092f0c3a5037abc6903f21e2c29fe0b30a97ae6ba677c3d9c674ff220ee11b6ceaf9acfdc46057d908fe96bf03c96635f82d6f1a85db9a187737fd4fbd32deb6c4bf2078896dbe2b919b0509a77698777a935f3ba7fb7cc9fe327ff6d82b018c74bee1319fcb9cedd25bcc0cf222949a1750d6c9c79327f0fc38641e4e5fd0c0b60a42e32782f59c53f96ffcf372074d44e13b1a2bfc88e3c16bc17c44948b192d89dec60b5e178948e79b))
(br 143
(pk 8 28 0x3c83eebfc45f619dac0681830f4640dd5a6fb11071ee1ef3704699926babcc7e8f1765f1677426a980e611ba6132ff61ad56f7da068b698a07103138a8413f57549a4d09ad4c89c5209872127d0c354c29623cff3f8ac06e8da485a6f23dc9e619d60497f481a86ff25a048b7c5a6427b3d0cfb619bf87b0cf4df6458ba5bb01bfc535e8f6b9818c29b1d63ca9b4aca87824f09d78c7387c39c289b8fdabbaaf5148e48b13a6bb69bd72d36e9ecfa6432c4354cbffc8f581e726b0aaf86640dea1f0f7c5db02d5d5eb5759ae40b8dd89d5af903174eaaf9165be10f56d903ce31abe967b2064dfe4c81e291e45184cfd07dbaea8cda4eac796dabe1852dea7b191167bfa19cfb604c3195c9ede66b4d2ae3f57cc45227755f13fbd44cf889f8f05)
(br 155
(br 121
(pk 7 28 0x1a4cb696db52e30988e90dc34faf5a906e0f11451f8447c1c320d7d44efdf686566394d5b619292cd34c27facb6fd526ff26de32072e71aceeef833078a4b6d64351877de572d34bba81f5c37dac3feaf253a6b3ad2977f25d64f4633fa58a74d49a652823a69f2db8d3b80514e94fe34d03df25f54b9db2e8df81ff8ce7)
(pk 9 27 0x387c00229cc16309dafa425e77e20bebe9705ef8992ef363e1b65307c16b79469fda69f3f2359847a0cf94f0e30fe40fd697af47e394fa063d13a68badb64d3799c584c187c8727df96d2bfe41b82c6f8ef97a7e2a63f2908cf9f6eaea95ff54d1b723ae114b35fcc112ecb9b7a193c1c949d45327898273f0e45ef2f3089c5b5d2efe79339c57cf3a43493a7c1fc89bef8f49e38b1f8fac9e768a63084cd77e1ae6bfd0e6ffae71ad5336f3e4f1d44c4feff199f69ae7a6b93b4982717fe1f87c26d205f9d6769577583c4ef31983969f12cf39e49e4efd3a81cca0616140dea1cbc46a9fd9aba75ff3fcf40ef38de1fffbb5e185df38c27e38b1985ef253000c0133b57e8c0ec3790d0c24f25a06af98d86f3344ef99f78cff9b3e878fa0be6fc8f80fe5f7ac1f19df89eeb797f8c226ef3673f16d7a43089b9fba06d207ff77b87d9c1a2f2c853bf0f9c5a5cffeb195bf6c5))
(pk 9 27 0x1ea77bc0c7162d11e11afc0f051bb0318fd6e470b3b8c7c230ce177ca7708c22db5206f61536eefbfd6d9ba81ad7e216f54fe427c4afc0d2c94e5071c92d3e2e9fc829b254ee45819c2bb62d1c59ef04cddba224a45257b608e2df64dcffa198297b035e1d7052703aba070594e432bf3795fc636cb9058f140de8d5058367ae0bfe110596f21c6e079b08aba8118c7729d1bac735e6c7c9e00dcdd8c31d6de0ace903e370be2ff7d83e8b8227d030d4eaea835f563b92d9ed5d1841b077fdcd8481c6e078f20645d5af8c79d0f17a86a1dd610c7539d57affef8630db79168612e0653838c734d292efdd6f0b18e86677fdf1afda9a3fce25bd5d523ce8e047162767758fc2f229848b7e26e6bb2d2b366ed77ee4f4d32f337d9c3fcd40ddb21359464a61adb6f9639c85e2cc7cd7d632d709efc39b703fe34a987bfe3df0d2fb3c51f43cc2290b4675e07c3cd6bfbd2bc39cec419f328d727b138e42f279574d76c5a6b7d7589be900eb90ee45b517b4be272614ce5ae35783c455d1370fa7f681e4bf155ee626b6036a5347bbb6b2292db16dcb903ce6d4a3af1acc81bfc886461631fe65c6b29bea84bf6bbefa4aff67f51298d36fe3aa5f5f0513)))))))))),
(br 203
(br 156
(br 139
(br 124
(pk 7 36 0x38abcde5406d5c5d76d35aeaf71b399e5556a4d80c35419573591d365b11a7d0aadd7c0f2b03f5f15f3c57caea4927220bb4fb57f585626eae42da0f32c0676c6a3939eb62345d719cf07d7c8173c75ec1f1575abc7b2bce9fb8a8e5c6234b0929fc0da21791db4e626e2eb9e41456afa9c2aaf3590b5c26ad4991c46accabb68ad9d73e05)
(pk 9 28 0x1355f7b11de7f55f790f210bc9a4dcca230e1cc3abe331378f4fb522deb46357c1c7b8f2b419ac0e0d5ef680f7b55c06d985323d608a159901268581eb76d1cbf7fb08e2050baece6ff80f1f2a57d0223ebec6f5bdc3a0143eceb5293112519d1affe68892a4deda99512622f6af98d7d8a66b05958f7e6b60e8477909abe334fba30ffa23798acd6836d498f6b6ad3e98d0aebe547baf105eb3209a05e48f93596a6078e88867b60e86847c65e8743965c69a1f7b07c6483362be6f58aecd0eea4b30608cc846f6219d5db32bcc2fbad63abe812b2fd5d40b8e1d074190a3d5ed649acaae02b2fc0abe55c66937d85e5b7932ad3d96eb29b1184de63975a0fec93ad73d6f2f3152815eabe698e9e6eb0efdcafcdb04112e93b86a0536756a95de381d570a8763e485d60a6dc70f8215661a9ca2b93ffb8e5ec2aa72bfb49279c1859362e8aabe7b2b107d6af0ae5999489255729c56499b6081ebeda8152b972840d028d83b92aab40daf8033dbcceb22174ac1c9515c2ef1ceadbfe3d9ad66fdda995f921f23c1d41eba04abcc26e232b08fad6ca42bcdfeeb1c9d6461d0a89bc090873b7ee7))
(br 151
(pk 8 23 0x15fde2a5b50ae3b74cab97d19b6bc857443ad707220b212e4d7fadd0f82cefae92ff32fcacfa7e4df21e4b992fc2e4a48bcf7b522b12ed3f8e3fdaf2e48d3052fcf026447c54415356084d2f2022e9b508d4b507bc874c826c6f0ead8eaad5dc641e5b3fbc90e742dcacd5e68c9181e2bbd8221e678f3281fd1aba26e1f7985ed48ac9aab96cd61341ef88faf07f9ccca2334d41eefd73b6339a6b92876eec115f4dee17b0c957e6b0012ae0ec13be683d5326972afce2b4a9935b0d770ffbc2f132bcaf4f0763a55d82ca26991f03d72841d57aba6b2ae0f8cfeb384d1e7b79ef99c8495451e178cbc99465d757cd8ef7d9ec652f71c722d58e1f136e9589633038785e65196f9091c9)
(br 127
(pk 9 29 0x4913a59cd90ed6a9f39b8e424b7e4fd8e5fd74411f4bc3f792eb2d6191d63871ed7f6603af562c77e67faa9e62ca3bccaad1955ba1f1d26bf70bdbea26a93e4eb3fb0761623e485705a9c6b248ae9f71c16421f59957af97a32ababf92441139da2fe492d789a6f973655e4b256ec6e79f46bf9249af927eb0c47c913ea6733dbac3c7fed07bcc2386116503ca9ff0288e9f252593896d847b1a9fbc9157af0e44dc56fc7b6deb20a2391bc781c9c2f1c90507ca82d4e11aff78827b60b4cfe1ed1ee34129dbabc484d52b1c43b6df6af07a90a1f1aebe9e551903f7c6fcde52512b7d82133f86e5eb6e71b5db3fcbc38a7117996d240f5f03ec7059ac2708f7876fb479fedd1cabe41337f64acfdc4534d509e489b935ad7e6dc32749a42af4d7fc4793cf9fe3291eb2050e8e57e7b27446cc2a3c57aff12dfabcac4a8e3fc3b572a9cdde8f20a5f19b8e758f94e55fe92505ad)
(br 169
(pk 6 17 0x671491d86165b57dfeddda36e7df5982ee7af16506fcda1e578a4cf0796d3cb363899bfe5026521)
(br 135
(pk 8 34 0x2cbd81fed63b52bd14e776d5f3287617a3cbd3f927503e6592179d482bffccfb2f03a131a2e43bcc3c26ef3272cf19cc73038fd68c2f28270765b6a416b27350ab1d72af8c9aceae532c190bb6ffcf3e078f21e1e041f138fcb63281213dbcc1fbebf26c4ead5106afdae0f0bc4c1cbcd1e656a4b69f059387ffbcebf3da05e4cc098cfbd1c0589ccc1a0f4beb957f69e4641ee3f4f99e1cea63fb0ab9fb1f67fdb0fc9b93f1e3964f98fbb267bcf5f39f656e76d0bc1aaf72392de5e6663ef5f749f1688b1a7dcbcefe33eb3a5c33e3813bca709a0a591d75c8e8f79888a64f57c7e137287852b9fff4e675319ffcaafbaa2e88852b61f20b9cce1bb6afdc60f1d95)
(br 179
(pk 5 24 0xa9f91b2dd5e9f069ed7e405bee8db48eaebac7bf30583f242acf14c4c82f24281)
(pk 9 34 0x13c08f7fd6e999ae1571beccd2fb525b09c2d3667af8f7d7b477d9634cee361af42f6b92c91fa68dc7152237ba34dabab358e5b8a57a60a7a7c11faff496d2dd63b5d5d4facd7a294bccc4c84c6a04ca0dad36b59d66b6d298adce47f303cd0ec15b3e43f4931ac6f50a5572b8d2fb8eb34d82ddf5e7eeaf591c8cce6ef0588679da35ef8a6131deb9ff151ffae0d115b35dd6e8c455d2bfcc1a1113082d7aba7f79199957a55ca6afb8e9b6f8003a9886bd6a5d6b9794d8572a612b914d1b8c1af32532af10f245bda1370bce3f838aab5e67e0ab6a7c95e79da9599540bb9ff74012ab7566e3ff278308b6aba97a6d5ee3b748506cf088adceaec957c1617ae41ac3026e1c2f9253bcc477cf69796cad9b04d1cad15da4fb69abd642811f0eda5ff69f4dabeda5947574167b77bade66d2d4b5fb250edd3d9108ba99fa31ad7a33af1303f5a23793cb697a855eae5de9b58eaf8a55f667d1c8fbad6199e32973f23a3c1c89abe0b33c4e3ff30a99b741e0cce3b1d75e475e99e410761aee4b199fd6668fdccf0e002af04dadb5d1876ef17906ca59a482cf67532f92140968136bbf)))))))
(br 160
(br 143
(pk 9 29 0x811789b8ac5329f865fda4ef3a6d656f75f8e1500adee463c2b0fa769bd7e5393a9b5bdfbcef1323dac5393a0d33da93ee335f9014ed1e7e698468a2b5113b88514dfb9108a9fbd4020d35acce11d23c2995cbe599b0ac8a0f9df52670cd8cc1a8f3f035e12cdde562606d1efb8066ae9b61be9c24670edbb01e76bb1527f0eacdaba6c761f93d1b93a930fa6aec8ef2fa334d8357ef30757875549da3c3b325791542a5f0ff0b526b5de59364efbdfb895d42b5740169c82b52cb195fa8a3759ac208801873f6a91eab91e2764675978cdf53ecb3593e7e9a2ef1705e4fe0acfdc229795f9ac66fa9787d269e130fcef09f99e63f6b202edbcb687e6cb2bf5e85e0ef2da3a11838ac3acb46eb46bf2ae6b09a380fed8dc3312f99c559d33557ebb2ae47b581d3c569b8108fdb1563a6c344faf7b114c3d319359fca70d58a69f2e5a88ca5eeed9775f025daae4e9143b3ebf20a4c8f2334c59ddc09d4ff349f4f7995e27c5514bc5dcce041a7f5f9f915773640aecab8cbbc531f937e69a4d23b20bc7e263db3abc1fcc9)
(br 178
(br 116
(pk 7 21 0xce3af6eaaca0f3903174c22e6a7565cde0ff0126f5391507fe30d1b32206290367696a849b31eb9a7e44d6c98d6b7627d78664c4f34cc9192c237f0c63a970774ecb5da4c4633e34d30c7633aa694e1ab00a8de7f4de51bdf77f9a6fb41a4d8041ac6c8b51bcb0baa539965)
(br 236
(pk 8 25 0x1285abbeccf69562cfefdf3a0db0c9aac591089744effb9e496229aacd5e81216a9fddec67788a80d1e7f7ee71b55d4114f9d8d54d5a9114784f227dcd50d7572512be084605106eb6d8a814b50d3bc21427da9748f26e3a9e2c9d229d55ef263a6ccbfb2ad170cfb8c6139ad9697d653e770b58a81759bd77a72ccfebb450f166a92dacb8fa9eda932d738ccbbaf1184d3b06cc8e3b34d5ebed15aaaf4d4eebd0d406af516e02fdd3bd9b5da900a97f4e22d096b3160ec0a234ec1b300a57792e4422c6c1a2511165)
(br 166
(pk 7 32 0x24f5711a0089dfdd63994eba6202d3da99da6f712b81be158b33a94d39b15491626f57234647cec6c366414350a34fdd4e5ae01305f74de599663a55d7e0e9565a761a9051058f06b6bd813da4a6c22770b57598371bbfcb511a24509a0083677)
(br 76
(pk 5 16 0x9ff25b89d141f9a3322cd3321300570beec9fba5865007fcc1752203b52511)
(pk 9 34 0x316afd37d9f664421d2d49e3aceb1f0e45e0d19994755fa657cdce17ba665cfe4cefa4fd71776a9a33ddccbaf21d316a5ef2175f46756674fbc8b5c737021ec05c1630e0206974f665cec6fe118653b69cd3b558c97f2e89a7641d634f0b379660d40117582b7b86739ed6a4ebed98ba9a59d7b04b37dd101a8849868c7148cad41dab23ebcbf4ed9a2c0d3da3e6f659024e423f1b0b57236a8aa53b70a0506f00869cff4029d9f757b008bac120af66719593f9f79b205164e8c7517d98dc6c0ebad06f231ca778d5d9a737d981d5593a4366a0140a2345c24d9dc1d9a9025d60966fed79725c4d97a2427f31afb0eadee231aa4459cdef6b27f88fd4b0f766326a92cc6e5df64bdaabc4c558824633211ec750231ce3b56334e88f71018f7a718d02237090a6abb1ec75444f41a6a8e9ecc40cd2213591a67b7188d985d20c1a1dd33596644d5f041b40a59b0784a70d53b632cd35ae9dc3529dfe45b8df7350f6bbb5d39805a747398058d1ee6f108765c1eefba62d7ec008373590b69f5f7963320e5c464d1308d8d0c5ac998a3ee69c6ae9b058d652eea0963ee9e76abc29fca750186a27b3500a055bdd46f112ce5d35967b60a760da6a60f0a5)))))
(br 108
(pk 8 26 0x1f6ac4c5556b2334bee3be87cab7b2ccac73672322930d85f545406a37b052f917eed4a0c1a816ec2b414eb0d94676cb04561da090bd62a8a2b4db8e6344bce89626b56d06d96c1e108f665870080797d9938519db8ed46a139465d9d58b7ee415829ab520db9e9d976274ba1411a15fbb52a0120a6a86a9a961c3154ebce4ec460cfb5e4dabd072641a4cfcd7bf3684f076483b336a10cd9ce7a6b349b7557b5d82265957c08b36999bec18fdb7db2d1bb3adee584f6b5b2a2e8d5e1323ef)
(br 101
(pk 8 26 0xe3a69f84095c3579f5bdb58369d83a443ec2eda3c74cf0e6b2c87c67d6ff3ac76414d47305575eb3a458bafb4baf629cd569a58fd659cf9d702845058655939966c1987813aefc55f0bfc4dd6f723b0ccace8a9b79a760d9acace108dedfe45a5c66ce1f2ae053bbb28ed0764c8abf2a93c66a27fc091e44dbde47cd9b49fae33e5cc1ce6d3bdc2da1c4ed4836539b6762309c766dbf1d11ea2e15e9ecbd00c8c9e81672b08e4f8e7d0cd926f5b3a4c22da3a55a79abacde681456bf0d4ca6a94f3611759f70d5a7599ab44f3271ef042707d1c78b5f9f7116745194d2aefa0ecdaec561391a4c4bda5a8fbe991d2e4b60bdf0cbe34cf61d889c21df591bfd9c7ba6d82813f)
(br 185
(pk 7 24 0x758a71f7eb4d06e6b131d48345a6ff8fb0ea25607e15f8d5cb33ac8aafde61f29c44563b3fe3c670eef75a3da665af1143eeb1172afc4c568f0edec7795bad1ec306c89161dc27017b3bd01387fc2b1d8b21d5e3309da90404c3a78fa7c9d25f1133d1eb1c56fc19f7e59189a6a6f6e1231afec9ca208d3d46be4c3d89a6827f6ff15a7d64cb364581)
(pk 9 30 0x627b689e6f71dd627e188d1836c021573a9dfc72ce375a8ca5f84ef9de983aeb7dc9da8b0c9d5d93c5627b7b8766aa6c7dcff559fed50995eab09a39610d5b5eb055ee5f11dd63b34e89543df5cb9767b2a96109a5d4752119aaa7144e4a2d523660d9c33b07dc2152111f0e411549570be7506c1affef4991cd61f6a4b09cd5d33de7667ff5845b54c8aa4c317cabaed2e179d52fa770670a8a761de58ab81574a3aeeb7d9444cbd1ded1062254d6f306c1f3afbf859617a7458e1dc26b7986a834be9729c463c20eba28e11dab57a041f1315d1f4be8f0bd02ab50aeb220bcb37f55ddb6cd81322f35588d02957274829f70d51bb5207b8ebdbfc461319aaddf66bb4ec7b11da69e5f6593b09c193ba20dd8b1cb15f61d9ad2f2794537ae9ab36593a8f1af36dae31d27dae392ae261ec3a38abfe078311f1537764dd78bbb31123e3fd3ec7b329a732f66dc23dbac1af3ef26f127fbf88a02cee3de99372fa89a76ad9))))))
(br 164
(br 151
(pk 8 28 0x58506a39c452f40af5492c23215d45e58d92f7d6bb1fd92e9604953f0fdb6fca143ac69f66f915751ef335afc8355c17666739fae3b37d2544945a3975c5a6b42f241e737fb69be30fc3af66d35ccc54dfce3f411b6f43abf419049ef376de5f537563c2b7fe8ccab8fc8668ac2e0d566320d1693b3915487fc230b6382d36921feae67b93db8db471daa8bec9e7b4deb8fde5c65aba6c5e7187c65f656496a4643e26ef3709ec7f4aa22bdf0b8676cc080c2b42cd131ecd5c885e326b5dcab8876848cc7ecb23)
(br 139
(pk 9 27 0xd767daed8372120edb33d363da3ec964c839cf660cb1a26fa07df4bd474189b95057c2f599e3c7e2cab3c162f66c3f5f9a18d4d8157485069b23aa9672eeb7f9b0bc97b242a1a1f214dbaac32261990ce03058467669d0a3a15bf1b6d2e40b753468b34ab682c8426d6490f93935448e5525af4ff5e92874bdbf69a4bacaa761782db586b1d6a46674da48c9ed1e277d35f983281003a3349d4bc270b2882c4d1e57e6d866dbb56d2b166d5a6675284e9e0b20d5d9d9b6888eaae15f9af7a2cfac4ee8c9ec37f889552e7305a851d384d69d8888d9d25bcd5f09cca5ebf2a8968e338ec79d59a5c92c5161396ccaaaf88bfd42eae35f3de9d557cb5bd73248cf2227758bcb3972a6d25e4ad42c316772acd8274ec44aa4659d7c3c73a3d3657f64ecd7592a721739557e785afbb6459b2fc9f9bf31b5ece4cfe492a25bbc93dfe22aea6faceb09fa34aaf5a734cf064be9b3cd757eeb08fcc164e27bb65abda5db59d36b2f28f2b0c770a4e185404d8f6b7482afde41657f0c190a2bbb7fbbcc44ce461170f5826562fe3)
(br 169
(pk 7 25 0x11dbe9b5f865ac46d3c52ea9fd8deceb75443e12632599d89c616bef385c4e7b2bfb44cb326d9c5c52a28f69b0e68da656615c96634d278a69b1f87d8de293f988ec4d89d8e37ec85fc8bf4bcaa22ceb849663510f8a7b425e563a12767b79abe0b6f90b8dca1f2fdad63abace0ad9da225faa878e19665e09f8c497e227e466781)
(br 192
(pk 0 0 0x0)
(br 178
(pk 8 27 0x3398c75fff62931a810ed86077c9947855ec1de31065769ae4e0fc3e27cfbe08950ab5ad18fd1e29a09452c2b34ce876632d33a11fc1d41e73af6b0cb3ff6f8229f1d574cd2f6b99e6a6c4c2d034cc350ae41bf0b4f68f5fb7fcc7479db453cb3c8b83a832a346ae1ff93bb1853bc4943e69f933a32630faee8083b1e41d11ee6c79dae73c8b8647b0ef4c3557ceba23df9077fe9b2f18f3fd377e4bb4ff4d93d45344e292f1513afd343a79cf89a7b6fdf9afac9dcfc2e78522cb23)
(pk 8 24 0x28826664f972a906972a87fa211631908f08989f5fce28996347560c7ebf2aaf74c2975433ae73b20c6fade63f35e7fb61ac907c6bf45ff1f706404531f9563cff1f938ffe37b18dc18978316a3da6a2335ed992d8734ff1ee28ec6b2d5fcd6754495a612fc284f6a9e12ecf2be8889e3ed4db4dae64d32193dc52fd8212224a550fb6de87e9aeb2ae7076dabd1388bac5e23a699918d732974d13a5ebf16954f6e3f212eca6c09662dc83ce9d8ec3e3199faa64cee659e74591db1a47f08cccf2e6ba3d03c62784b5dca1f19671d51d88d6e8c84d97b0c98cb3fb0cf852e4563433979ec8bc61a7d895cf69d8a7c97a9779619abbdb854291b803593551f6618defec23d8f911d))))))
(br 180
(br 66
(br 166
(pk 9 24 0x81456babc23d9b3853760f49a49c3b4fdc1b0bd78570041006e76976129d378d3cdb41c57a7079145cfdebd350cc3aaf15b3d9d8b3f72cf4d1f406175a7699576b83d77ab9643b3609b9f9e68e2b4507b6cb9108edabb228dca8811f5fa4de6bbcb34c548c6fe735eca045a8a65a3823e63a0d0343ccbaf157b306a8dc26eb1f4e67b332eec75d757967ea1c5456598a98791ff9d764948e4f02fb62871582fe655c47c569cfc238b9487e7afd176bd36200b9e257fdc1b0b08e1d276646e3aa3abc17c26d9711fb5364f276461e23b4f7e456719c38eb3a4b6ba771988d5e637ebfe2cc571b74a81659ff4b8802dd27a80c97fffbb848bababc4a2e44df6589bbcc55269d90570acc34c709f2333c561e591770835a7112f1af0cce4338a2a0a998ae0467d74987d155e17da19ac9ee65a4e5cce1bc69ecaae19b3bb6af23e2dd89)
(br 116
(pk 7 21 0x73ecb7dae810c68f15b48497c9b2cb22e353bf7611c6a939ddd88cbba16d15b4cea176ba4d5e20fab5725a2c93686823d546e3ed7b1e70b315ea7fc8d0abd482aed024b12b88ac9082cba15353765999652bba009a7fb93ffc93b55e173fcd54be584828350051ba48642cec97c9991f6487d96472ef76292485d96421f5d8ca7723b5cc6638ad27a7)
(pk 9 26 0x8dd5eab150e89e247525711bac241466971582c01bf78f23788558b09db502df73c8e24c925ab8a1f1f8ac5851f4ecb0263c5c404243caf15da31a8fdc0565bd65f0adc8c632146b0c7d39aa9712ba4ae4c95ed3848357249b4617079055da5fd5c19af4b2d1aacd7c205cc92d3b05895d2e24da31aea4a0169c24d38eb8da6e7924c83fafe10b92c99243e97d3b36ac20d70b7494631701763718d5ba4a463aa07f718e2035912b92c46bf8da51a32dc2a92b0bce371370f84b84e7a71e2cd3cd8032592f92b91e6b3985a008404bbd3962e4a6f7aa00d00b74244ae4a2b7249d5dcf6a52e44afff3b671aec4dd0271a099ccc8e07d913a11091bacd4849fc8f3e213fa05156467744a5493150d578841e4583455264ba71ac07ab03eec45db14b7d9d2f6dbb903f181e46af089508f5215ebfa5d8b8443a7dab2ac341af58c99ebceb2308a05145c0d47c983e8abb9b1a7b9279208d595757a4c4dc6423c24591d7e7588953849cab49878350c958f11c8e5f3fc4e9b209ad7e0f02474ff260b6f91d14fc0f450ba055ebf20b7c2347672bb3)))
(br 93
(br 166
(pk 8 25 0x1688e28cd1ba3d7e401ff7543c1393728c867874208c3c576413ae3ef5e703a4c330791e59174e3941ffe3947b5c3e33498e936231792846ed909af351c4beae4a31e09cdeae78c8462faf0cc670f960f49214d76ccf0692afd362b153af8111d3482415ae130ff4ebf06b8d5e4a548ab22b26c3fc833cae5791fe99ecb1ee0904eae2672d8e7508ec9d61a2ee8e092b8a33848715c08477e19f90ad09159d36bf1d17)
(pk 9 28 0x388d05c57e5e81671757ea4291a11a8e5626c8d1396e3a076b0ad5f58409233f03ccd962111a6a6572655f983a54ff03b639163258e5502d5cffb9b34429672fb2f744142bcec4defef56990874eacb05e4f018540dd4aba291f84bd4b91f40b755f0d7e9a681790b9fd5f69d5ef578d1992d3d5b3a0ddc6f30a8fbaa2b3cc98662e97d9600b247dab232af3956246ab4ef2af1162e29239246a500d7c473f6a4af54c1755899dc920dabe2323e0308e56921673c8b4201ad597405dd34ec17503c46d758e2a1d092108cacaec540b2c8e674da5e07a4c089f9b15c6118bde4e3dd11c1e84ce569338f5cf2427210c526b49a6c569f07b8f5f57a6409cb9dfd8caf214a1cf2360cd046dd5919babcf18e42c13e2d26acb919a2c1df2206686935378c59378903dfcdd9dc422f0fe1eea4988ebc9ad73aa54b052af230f9ad0249f296475ae0d5fa28172b472bfc9e55e1e0bbf82e7b925ff963b))
(br 84
(br 116
(pk 7 19 0x65cf49b2eabac9f81da1f4ec1e4211b5d156697ddbc924fcf22e3688fea7c2f5e2937de64c237f1be9a6b3f9d6ed961f1f85de43a9f472042f20ab322c7e929af246c7bb8c3e633aa4cf39da72b)
(br 166
(pk 8 24 0x3326ef16634bc1edd5f82faba6c56528dd7e9db6a13576d2e9961a0e9936a5074a81e29d7357b24b8adbe8e23bfdabc52c8a85fcb8c0e69d9eee0ef91651c5c1d23b683443490b9ee2b074a9148f760bb745673674559e69bf2676c33ce2af21706f06a6ca479b2824dd77525e42b24715a2843c6cb1c91c56f2e8dcbb495ba077691c56f22e6e85eec17111590564cf150ce77f918bc4d07b2d5d720d7d4d57aeab39d4c6cea4de51449643ea38e88baabc438344767cb4d0fc1eece6715655f5c8862e8f0fd5f6eb8e8f5741a0da6b7d97fe0eb7ef4daabafcdad3a09e43d36792b11eec331209d781)
(pk 8 25 0x112ecc119ab421f6588c2e933fd57ab8347e2a69c2e35ee4461706bac563f451533ade2e4bf7d5c8e32be709c760415a111a2835ab8fec8278c0ea10b85d9902ce8ac2e47357b94988d63a507774817215c60b9fb7fe93b0b886e45e1040bed331f89d27248dc3c21799363a69b78c936bbab2c49d5c475e08d97be322ea2ac7bb2ec491c8ad757b4e545624e9c1edd34e9f238ad0917cb5d355f575e9ae533dd83d2f451c81f3ee35f977963f6e95e2e1d03a3927c8848d3c8fca9e49cab2b8133ae3b520d8fc5526dd3aa48f324579d8250219e5a6b8cea4fe77f63)))
(br 165
(pk 8 28 0x55a68c626afbbc316416d6e936c9ac2e0b916c8e826b21e2085f4e591d8779ee21ab6db3cceece1d85fe9e61304d143a4d92ad2a4c33f78eeb9fbbf98e05f075bdf5d16ecfa92ef4999ee57618f2f3cc5ebc04fd76c6563a4b692c4de5644cb776d773ee39790eb6a5c2e591dabd839cd74add338767c3dc1226b32f078afce4d13ab35c135cc917956c10bb9e4159422eeda84b9132d082b935ebdd8ffef3bd645a92da97674d0bfd3bc4c3b5d96694d716a348a45068e84cff0e8f07d7624bb0f2bdac4a7dd747b043a1721933fc1e041f45da799f58c8b764b27ebc734a0f068864c8fafd597b8138aaf672b)
(br 108
(pk 5 13 0x59a6a0df791e4d4e64149623deea8f55a8de42e02f5d3b5731c785b3b920752058ae7f)
(br 174
(pk 9 26 0x2f69d9d9bd35f5ab82610e77056477cde8a1d9a896f982ea1f770175675355991a58ec1a011f9536a5ae0d57d3b151d0eb4fdecb31bbb6bbaa2a2bb21f72c3bde9daec54cccb9a158c9666baa2a4601a358e17d469d44c4f89d782366ee9f565770eaac56978a835bbc7cf027deaf4d0e974676a35c2754dc064ed6383db596bb500b57442895da957ceafe10d8e73f570bc8b3aa6b84feaf4b1f45d6d65875be8a0dcd5c62c7c6d35fd8048429ea85dd5da722ca8d25bac931b6bbaa9a8b4641edaf55783514ea459468d2475e4fb9c7f73daef2df5d82c2ba91596738175f31c31cba3b3e88c7edd45590a9a248c7fa3f00ab906bbda70b629242dc6dd4db2af60cee812c9cf09b384b2c8b022bf540657c922cef4922d826604bcf1f5406fbd666b3e9f604883cefcb9a177de13b30eb7c722ec6e02f9e9aa805c041b0afea3ab82dfc024d4edf3c962aa0360135b842bba823ef234b2198e85626ab2f18a25bb647ba33a75558ad5ffb85770accddc6dea6ea5e0326f08d3be792c7639f56222339e3b09077d5a76fa6a12f7)
(pk 9 26 0xb2e79f43b04b2561311f79ac07e3756590cc136556cef58126aeb7663673fbce7c0b04d627424082bb16fdc82b84d615dd5564682617931eba77016a5804828c83615d5f9200a1d3a84d8c9373c2babe47598ecd3accc626bdf8260ea52580fc29d573dea331ca767531ee8bb0b52ea12ce9ccdf46e16d39e45d9bdc4ae00a82f7a5cef1a8351db52dde78e60b0aece84e031639f84bf805d9ef08dfd5e12ce5d02577ef1bf3dc27b082bd386a3215d9d0ea161674e1d1511f7c6eb1c356eb53cf7083a24b1cba353fdc2bbf9a773cf617dc9d9bfde73e5c49a4bd66fd3aac245d068cce95e0be798c49637f728ffbad4f853e92442abe7d8e3f499e17383a7b09be8b3f8e55f663a95fcf1331cce1d38ec84c37bb009ccc69ad4acd2e1d9645a7d0584abc5edd04cbbc81a320233399166392efe819dc29208cc45241d9185e9a8fc8b57a5b57)))))))
(br 188
(br 124
(pk 9 27 0xd324cd3f26647bfb68ac33bb24e6c73f7da7208050ec560b698b5d5b50cdd59d09408a47e8369bac56f3df1bfa7e454b57d9a6945d57ebcaf8f3e8cd8dad5e4c70ac95d59325848004b3d35a8037f0a7af26afeb59bce33efe08ef058779dae4b0bde502bf75a4a789b5e2685f5eeae723a5e49890cd895fe402b4cedc0d11292f2a8ff7d5f60a054508a174e25f0abea261859c2c6df7016fb92c1e9b1f0a87dc7358ad9ca325aee3b328b8c18bd338528ad9d0833afc1ab0ff26235de12f2af93f7423bad1bb4d36d5e0d66af897c94ee1158a9084b05457e4f4083e2831d3813cbe9f6e7ad70c8bb7bc527f3cc9095138fb61e589861eda47ef08d19e2d0925662a23440a10f19bcbaeac815ae36317955957ca79edb058da89fc2a27385271f957c85b4fea3be00331d452cafb4df6815ab9f700615e169c16a245b36a902ce8a3b37d1ef3137072e43c3f2b263a40a45e7bb66a8962ef096a944ae1f0a73e689fab9c3ae3be2d1bc7dc1785cd4b5254570d98639ab5f00350aef259f759862dc74415cbd9d6ae751ca69f71c744569a7dd9d5f70bf8913)
(br 117
(br 166
(pk 9 21 0x9218eea0eb1c120cc74e69fc283b0272a04acedb285eddc9b16160f4edcf1f97a73e0c3a3f31098ace7c50052330cbacefbff2ca2a055ed398e06c2dfb8fc3a0f1a70b10d251f060aff7d5ceaddae5d418f3dd99d5319eed3b31a0f15ba84dc65dd901462e102d5f6653a3d3b5ccde6d58b4a4ee4ed45ababfc94b5eaa6bc8cefc2485daa804b39bca993bb906c5d6ae05bee4a31fd431c13058d6a06ca7fdca37f18a9cec0143cfb63458b9dfa9bc5ff942847fe0f39a76316e125a27098bea6ac37fd7c11df97f761995738c7e04db7f4f21cf397856233f03ec4740e2b315dacd5d0f8743c0063b266749bcc4323926ecab853661f4bd023f0fc74c6baa17de9261d27f3aedb51e3f25f6ac3238cfa7653ecfba6abeb39bc18b0bcc73b3ed34c6c8c5cc396de383d3)
(br 151
(pk 7 24 0x630d650750afc1c32b1e39ace3ed5e9572a60cb40642bf62e15c83af4d62f799a6563c8af4c3ca73c995867dd42895ca7006817f70ae3c313e87b1b68c656c3636b9357a37895d029cfd40fcf3cbd66a34c92622bf53a9f7cb6b1a053ee1db0cc6a6f176c598694e12c27dd6618b69d12d42f69a2034d79a48acfb8773b)
(pk 9 33 0x10caab36297da957d02e77900640c56195af51eb90690213b7a56d74bd5eaea3caa5e89ed36ddc8e55c551ff58bdce394d7971c18d4de957330d7b7e81341bf0ac530f338a63a5cb682c548261eb46afa7600caa3e098ab8ac3fcc419d7a73ffcc9339983f3b40906fba27d08df1ba524ea4834d19f90b848e0e87925861da853294eb3238fc2c3ec90015dc1ab46eda5ea175357a0c26d723874a7da8f33806550e0718d09263c63f523a2ac8cb86c6c2bff33a2cec63fa4a31d123081920d57d1ebd50a5affe73cefc921d2f4d2059ccc8de764bd9d5f6ae814205aa8d655624f8aa7fe74d70abb776db6752ffa206c9952f8a67076d3c931834ce569d99d8a5f19a084aed388f19daffc19e62b47a50aa62728f5a318a03666b9949306e7b3a2b3183b408e5346ceb1b2531acc01859890c498379a047c5a96ac61ef039d652f4d21a2158577a1e2bc3c6321929d92a8af493fec323bb)))
(br 103
(br 109
(pk 8 33 0x34d3f243a429afb7d4d40dc630de31c3b20fbccae029db8e414d719083735baffc4606b8fb42e1cd34d5b086390c56ee490e8dba7df7a0e882ca9b41e74176d2b3980bda2635cabbd3448ff833bcab84d6813127f959d759a734565a898562e7311a78ca8107bb04dff69acbde24b28ad762ae569ce62eb19a7feb3c11f74d49399612d75ddef5276c607d3ace88bbf7a51286afd66aaf58c1d46482dfe8157c469f57226eebda6d8f211407660b0fa4cd9728fbbab)
(br 87
(pk 8 26 0x92e51d71c3e8103ed4d8fc92c42e15074798c985328d07566159b56733ad575e28bfe4a6ef407921f4985855fe62aa0753d269ad718eadfe3928e36b3b918dbd7ecc612d5d3e5a80aaf3c2cd2d5d44c31d027fbb34e946b9e37ecbb9b37826942e7f8ed2c3f12bfe4aac82736d5da12214a71c82dfebd2f6ec7e4626a3a635a83e529339bd49f75188b84a88afb54dee51489a6a0481da699f7643a815df5cf2814a18f76357bb23ef)
(br 54
(pk 9 28 0x4feb9cac60bc8cf3deab18c774c633905c4baa3f9a6c6328e9cc53f6bb0b46b1b0e4e38111b5dd50dee9a408b9f7a349e5399689ca6381ba13ac5425fee34d527c29772318f9076856b942d59cdc6b93bce764eb126508ebc3977869df02eae99de31bf98e06dd858d8f17ab8c6e15e97ba72790baaff04f78636d15e99944356293b764d3d7097853bf1b0b02cf1677dd846331c1fb56894f6ac10b565d53ed6ec1279cc25a61ff7bc2b16afa055009cc8d4d534d733c2f02636538e8fb4defa14c6fd4734088d9f18dfdbc69c83a85e166f2854deef3bf5774ae4defb898bbe991b9c3406c60bc8d0e8168dd3a50a4aeaf94eff23c84a72058df723c8c63d1a3ef7611a763675ff6f72bc52d1a2346179b09f757dfb9443ba65388fbc2640e081c7dfbc7e554befdd1badee0d57da79bc07633c58c7e1412b56534c234e83a6c3de42295a836131e2f5738c849ea2094ec17e995fa74d582778ebc294ec677e74a2e3f531c0513463354f90cde7f31b5718eb54b15e56bb1882e04842a3a3b)
(pk 8 22 0x2d529f7569a9cdfec13ee5ad1049c9fefe39ad594ab4924ac23a07478ad37799267d361fb927c86ad024a1fd0a3149bb4991e278c71fa6b5e4bde2533aa14c772778b8fc8668ea4a014639fd2c567589a3de6635a9b6ee23923f368b9098a4c623f2b34e6abbd82a72492d584b9f69c753aa5714e3f7599e0ef33c2cd11a0453b30749d8523aa571d863d32d49da2148e82c6292634d72c0926c90eb9b41ce66d1f4d57d260747c2d9b479ade6af8fbed922ac75ea6547a6957199053b424d4a1707c9b3bc7f5d881cc976c7526627e5caada9805274aa3f0ec94e649afeb18c08d5e49948c6af563ddde3f790f800a4c55da172f6c9883a04aef1))))
(br 116
(pk 5 16 0x9a9e59650bc8d06f27d93211ce29af5e62da278bad5021d)
(br 166
(br 61
(pk 8 25 0x936c57f9993ccf2bd269b575e6269f114c60d264be42389950cf5cda54d0655ccf154d76c432a8da5507ae0bf998d9137ffb6bc98c1ef5314971fd518a5e85d66ea92d2545bb644300329914a9379d67ddb11dae2669e4c747927a6c522803172500a5509e0833af0bceac10e8fcfbaca4c94b44114c52e7baa8f10d45f66376caaaf1693caf9a932b167742e4a0b33c1b4d8379547e55ddb72904db06922ae542ac4b2bbcf907262b16e9847b2a012ae59657fa0082bb28a4b250f20965ba0b0b968cb242b930fc3632ed0cd64744fae88e2b1326faf23)
(br 47
(pk 8 29 0x1a734e32feec169c51d0b7d4e1af924e43902d394cf351a61e367dae8a4e619efb144781bc4fb3e2181d06176d1f103f564a90269fca096514845545378e439d36197eca039500c8b9d05b6919f58855b2423925a6d066787df59d7553ea3761488e4c11b2ad57e1f5dbe9d5e57a7949173136c192c178175526f5330a9b9832a4b753ec8b46cad1af0a631cbfc371974cb3440fe32cf2a2919b4b4edc98f779409895801855c485a762acd8b5297d57454c38a334f6ae452299ffa884dd148e9ace98d3e4b49a884fee5cb5723248165662a3822627de6337dd37284c49fee019363e746096787c3ae53fe0c2c26ef2bb6281005a240914773a20ffc55667ddab976f2c4c7d7135495abea8c53574ec4c52c311a5)
(pk 9 27 0x66847345154daec24718fab8ca17b0402a4d905e24698bfd4c3b5259c201688675e05e0b237d28d792d2033eed40b18b59849f771cde2a93628369dad5a76d57a505fc97669bff576d32b8d5e0ab9abccf5c45b26b998945d5eea1c85e290f92df60f1666a149b8c73af06b69d4c506d7795a86f02d6a07e092c737a89516ae9dbfd5f133f702f4e11ffb5d5e4b79153a23ad90a31c751269ed497c28740b95882802dd65b22d4931b3a8a4b0fd762a2f5cabe461950c9a0c34c8d36622a9317bc28e8f5228e88c5e9aeaa7d264ffa3e84624cba7ab9a6451d67496ea8498d060fd0fd76d276a456d05e469ac305646ca1050d9e31c28afbb687cc4230b4d90a0c1185b571dc11d2bfd02c77c882faf211892598aedb6bcfa934d5e6e34fa298d5dba5722aec1bb8c72f3d3114e5c7312d5557706ee537476c9075e595dfaeb89eb5357fae95c3186fd4e6eaa6aec2a2b929cc17dc4cba5926a71aff47b3a2d76c84753417bb209a7ae59c105dd401928ad5e3381)))
(pk 9 32 0x1c28a830e708585ca35ef531928d3b855f0f384b757b8cd0617a170cafc6c0f132853f08a7eb29f5c8792aeca857ac7587b083da9758a84da87636af98c0fb9b33123d36551f9887c23174984d456ad4a765649758bdff3fc1702e3fd25455eabd5d32bc87b8c93d75655c39d93f08efc559b1157a67baaceb041c4dd5f720791dd8d5c17bafb5d8f716bc92a6c820dd15025603d9d715702422b45575d69b3fc8d7eaf6b0cac64b11ac321118ae4cfa0791947ad362b2a8b8aa1ea8163d325d5c8a2e55e190284922a73eac7ba2b281e210a46404530b8fc55824ae3b255eb82e234b2ae4e3ca29bd65eac345256ba04cceb12e4b05448a0d18cd3b7f82c7f064d89405132e4b97f8e3ab0f8aa4cd39591a92fbbc29ccab19ac24b3fda6e7fd759a1d))))))
(br 192
(br 124
(pk 8 24 0x1de4ec941ee10e64c635e4f33228669e2471f7c08c5267e49cd825964e2bdb60c5324dafaed8e47eb342314920a585725533c4ed7579afc8762b2f5aef26b2be0c7e5bdd889cef2856277ed03cd1ef88d13c7640c5798ace30cebc3e2715908e535668a29bb3cf523875c3b16bcc4dd360e2b4d9324c4e7033b51217a4b0c645a71959df34fa8efb20524daba82fce26ef14f6865460de645af8a44e551f9b51c264159dc2d484835263a8788d598763a05de1675c61329f0c4dd78bc552677f760173d44af29edee50b6a69b548107895dfb98724cf7626eb081e0ef0d7c0f91de68dd360f87805b570e9c2c3fbbcc9fd3a3dc2bb57c9c6b03ef17db32be13672bab)
(br 220
(br 116
(pk 7 20 0xdaaf865b6c82e9e6dfa075db2c53029d49da9cb2ca119f93b62816d189eca270a351bb019a75f0ca9ccec634cccee18b0cc189de715c4ed3c4edf230658d6a2574ee634a7885922beaf32b52beca19fa88539a850ca0aa6f70ae8d191d3b0fe056a80ecb1992dfd39be9b26329a932271f8ba539274e9d84f9ce6471d)
(pk 9 30 0x15da74ee0daf0789cb5dade2c17af94ec6e14de0a49ab6dac970895c3ebb2389c63d38fc1fb845f2702847b16d3e8d2a3465c215df72d1b4ed4d580b8bcd3d787577634de31601d1f3b442895d76cb7dca76a4c0762c4ec5fa35360f1398d234d31a7635e35e1d5f99fc8568e2d4cd58ab79d34d66f75604276c6b520a2f12b9a9d38fbc0a6f29dc20288a8f13b18c61d26234da46730faec8eabfdc69da93ee9d8c729c7e1dc2bd3149bcd0a69cab81c13ec92c065bbb6ce8dcd85ba0fc3b3d0a931611f89fd74d35e4b54dce9bb3b8316e6ea9c3458203c00b62e4bf73d48c3e18f80c0e4e3f70978cec93a174c93a7636504ae69e76bb158c74d8fe05792af8431df74d2217046315cce1d4de42039355a6b29824e5aaad1c0e23ac2e6ea315584ae1ed517660320557d615ca3d8324521f3aa922b957366a97665a14e607a049f4c69c934d949ef2a15061f62539726a9cc67847e2074cd3172b68d1274c7ef428793c56eabeca7b54982b8170da4c3a1331aaa44ae4142bc91f89d42fa8c6496504c577ee5ba214c69cd9d355d70c515a30fb751b9cca74d551a2576a6d4469865a87d0a2c3be29dd46af0a6a51b5026d06daa6d5f1f98b0c2b83c815944fea3ee02bf770b071b))
(br 204
(pk 8 23 0x248ab2733eac3ca7fbc9584d3ead7c69d7c8d3f7a2d38d3c9b503d0504eb0b11f95f9d863923f07c98afa4ac33791e9335a214531f83a76414ac1fbd0ace178ac9eec0f56e8c2eaf69c1a3f49c0a69d2956ea8fd4287e56b5068a693579561e10d8d998661faff827d3a76a147e5dffa4dd4b27f96594ad9cff0e095ffd87242b291974eb30acce0dd36f9d41f5e1661ffc47f45515a38b22fe449659319451a36571e4bfc7476361e1)
(br 228
(pk 9 41 0x561941cad4289b8cb14fdf5720d238a145540aa2539142e3fde4167623038e9ac24814ac1bda2c5ad180098b4c534016a6f502336babd80cfba215476aba6b498eb060d9d8744dc1b12b9de7e23fdc586be319b1883a6835d57ee7550a0daf53776c12f10fd42a3ae5e612bb57c9cc6c671960312b99561b579baa934d1585706d769b57eac036ea47ef4d826e46510aaff08e1c15eb52779fa4cab982e14a62afbd4621362c670c39e13817bc33a76dbfb9d56d5d9e343327087a70e07f3029a706e00bd4fc5aae0364df77bc56ea1375d993f7651f7233bd4e15c7df5209dd41de6f21d6a41a9bb906b8857deac07335f70a85ff2ec56ea976d3ae5f4e61d5f0906a4c50a7e0d57dd5152f2c48e2e52f1ec255c38ad5f2729d824df0bf7b308c9ddd865664583ff2dc83ea9a67e13f93ef2c277fb107d65f45c0e9e11b993b930ce9c3a3b)
(br 182
(pk 0 0 0x0)
(br 236
(pk 9 31 0x18d8d3951a1b6ec91f902cece7de46eb37dac5b9e33e9f00abed4b559a9c8153b13d587531e85277fb92556731f89d26efa21274f727350abb11a2abc566247078c71fb05fba76a3a660b4ea253a85d48a7c305e6c22b9141fe9af525de4607a3a6c0fd7578244de5f46658bab0cf0f1d0cddf963532b0683c26550e8cd1556bd793d84bb5ca8512ba6ddee7a8acc1f2693a60d442b52653615c9f712b862d8d8c7255aa6ce6a232ef2aacf01976ab0682594aa55d96fa4aa29b04f7e707e098aeb3b1633c3caa15f7b104c1b69b4ed87479ad349a31736dfa00bcd261c9599e698ae49d0a3f7467d0f0aebe633b1a7349bf8c9c77871f43a4cca1d157f24d629d64907e69b03a1c9d56b32cc3cab2bd3fa9f5b417079a6ca296598a6d251b8564e40af5db648baeaf01ba6b531194bafa492ee040296e622eddcfb353b9a6639be7e1749c539cd37eea15e669cedebe4494785646272abcd957b5ce611efa6d42da3038c7260cbf138b59caa17408c98796f262836bbea784dcf246f9de68373d3629cc8ea174e7959b4e6593046648a23cb174e6ce9b3eb14ee6d831f89d68c8e3a3b)
(pk 7 21 0x18dffa607da3593efa95a341ff905537b94e15e481fcf20d66550747dd8fcc9fe7fc918b398ba5fb4d02acd356c20aeff29c4e8023f5992b8fa6415c56b9cc3e9cff0f9664f429ea69d7a6b2632b4eff20f389c7e1f398ba4759a851d)))))))
(br 84
(pk 9 27 0x56aab9384d50f150f885c2178018bed1558bf70a031965fab286a95d7c490bb29775f5115814626a8f976af9f702d0afdc2be105e55c08ae603354c415caf81580d442e1f27a3792a15fbdbdc650fbb15ee7078a8a8dc068f2a99f5649832f19322a12f11702fb577150cb2abc8c420bc877ca40db85788840320acbde2c0be4c2ecb1f8aaecbc6045342854df9375aac1c815f71f97cfaaf2bb02296fbab186d494beb08691ffb92faa980f521f1963712fc0b428643a2e15f3c0de1003751256140ad53843ed4355942ee61fad4c525ba33fe20575834aab169a1f7ee4150646a88c41e7e70e0173df5ba585255f972ed9d15ebb51ef32ae3f33f582e562a3ac017f81baf80673f5c46830bdfb15a4bcfa9fbc0f461788e9b75de4035119605548ad70d20cdbf63f06a055f9708c00f2d2e171d60e69f6750e8342fc220a5bdd0170abe0dae51e8dcca1fde159b64934eaca671f39892ca9e0fcc583fe45232a4eb978bf8a8c4ce2e935e05cad7aff0787cfa97e48aa29186592c06ff1d15e65072e6d931d8732d5f601b9e2c84646c0afb35237b7bb759def6a54556af4be6a8573fa5)
(br 102
(pk 9 27 0x6550ad5779765e878d5296738f56b0801a3797c4b80c2925356bc7183fd6c8481eef357841220aca72c0a5f199a50aff4b2fd2fb01fd897d616012bcc6857fb8e3f128cc915900497bc360ab46f06ac68f1aa65610fb01a5f15bfc976f702ff503bd43550a1242d4ac20d8b080a26f5871b6031f797d6494458e8d5e1d38943ee32196312c7faa3765b01c912f8fbaca757a6a3d26ac4a54c024698052dc26d2b12b5542bfc860504b4598a6ac2817f701b24c41e12f22afa8580de655c1cd6bb06bb6e7a0c55d64b562b37e4c823ad26d4fb85eab158b44c838a790ee718d78935e3916b01baa730f90a298d2ac81b565b399828d3ee3a06899aaafa0513efbbaaf24f148b472e78c70c5aed14e615a1446882847deec26a805d3990c6f6c3ace134b057033407ce83490f8ad760cf3ccd6a8a1339e1e1d3b7c671a1075060f1cb84241be409ce96903d54def97)
(br 93
(br 108
(pk 5 20 0x32c54b25692629341b4ece811ceadd2b9dfea55eea8de675fda9791d52c2b9dee3af)
(pk 9 28 0x11ed3a5c46897e7b4f80413ef419bb1bb01bfc970edaa124bf541daa64591556ce15c564245bbc26b2eacecb4b9de02bee3fee92eb2152dc21d79e017fc24c69a7ea9aa08f9ea98c806590b2f9cc73ddb3acb916007f4842e2e994a9a5f09355ba927331c7dc0a4141b154be9de2ebedf55f7f995359c8463e010030143163a91a15ce697cd56ea4fa84b805210180500c33af1188e2e6558bef7db779e18b4be6a857b7b801beaad259cd519a5f63074b0bfc2e0a988ad26ab14e3eeab9188385c463feb188adac3f0bc79dfba18ec699c2e4580a3ae581b18ecefff5398c9a7973ac340328de7ef2e1e7ac934e2c255ab3ac368dc932606c03312052b33a96f508c1d97fed503cd50ecf56597c35431c75aeea6300a0d4bec06bf07f0da823210f5585c55623ac932c8580572ab6523cac7d99675c24b32f78ef978dc04e37069fe5c82a0ccaf50ae3e5a8c60c462b12e5c2b118cbdeaf2381facfc15f0f1ce142316b0ac5706aac03107de1fb15592e56650fbf7faa491ed38781f2f857b7b83b77b8eab4911bd7fc2a11c947a0c3e628dd029adfeaf8ac75e1046ba83c1a1a94ea143b7f9612d4ca5b566f))
(br 216
(pk 6 19 0x12e7f73ceb1e6546ee10ae3909aca043b0a9cf79bbc8021c1a73fecfeb939fbbfe172c23ff08063fbfdaa7f8765d25e5f0f905)
(pk 9 36 0xfaa9a6aab09191480522d37b752ed7252112bea58963a8ab21488e2e20d2d7b7524971def0b0a5c6a539565697c836a9ae526316155c09eb1018b0c90edbe37d56c69bc9510192dfc3315916eb40a0d4df81506b9f377b2d9423f781d170df092e12c02fb0bbd43b0067f355a740ae1a1475aad76e371c2e2dc7ee55ef0e4d4aa8292f93da75cb9d6966b0c77592c8ed49fc2556a030d840bb477101b7405fbdc70eed44069749aac274e01a481543ed5a314b74ab94ef34b8fc1b3149a3c2f6a42403558aa80d24fefbb7b83c1d98c55aa32cbe2ad76ef67418a88edee146b00bd41b006da170ec0f6ad0a3ece6628026a92c2547758ba0424033f8bace98dc6bd4954683d2f8cf0c6e00646f2e12f1e8eda146f796f7ce9c32f91bb18cb520063b32828d25f5c076a0767ee380dfee1bd3ac955ae13419ac316802dabb15aac25101daba951abb1d902fa8fac50910afe0ec57709ea1dde220506fbd1c0dbd4d52ab2cbdc1d836203028573fb84da8fc75c8340308dd721ab8ca74def40106b1b0ae7f00edee10dabbdfbae428d79bd5e4430d452b7ba00ac58573f801b1a1426f5a9098d65b8d2f753f9aa32a140306b1b31c14f7ee8b51dc9ff)))))))))))
(br 217
(br 109
(br 139
(pk 9 28 0x39b0bc1b5aa77fa833ff683bd62a13e6ee8f6d3995bc2a470b116eb625aa503b6eff4ecdbf59b086481ced391d358cafbad3b039969f008c423d67b8c7a933917e6074eda911b52777db9e4779a6c2bd63526977225b29ede6738d8b6a14f93454653eeb7996f0c051c53502519b0876350a5396dfe0b4ed5f38ceb22db494f61c8d38f524eede38edc014e32343ee42b4a856a53bb5005f30a987c32de354f8cc861c6c5d6814da2db53e0dd64664ece275591982f4ed269cc6f63da0ca373340e47c9cce10fbada906836bf21b4c7bfcd62a2fca83445eceb4714d063766de82192bee73dc59f598c55068b07c35da7dad49eeb3203757624da118fc8e38631b610e3fa8b5a849ae84c68102d1c440ddcc5afd69bec8dbcdae439cce46cdcc39a4d4ee12ce26088e93bcd88cd6b7bcc8eeb4f0f9d12f9cc7df6133cda8d89be34a39b1a721488fbb5088f1f19b95a4cf9a75df8818f6b109f66afde6ff759acba12f5a39664b066098da71753bb4cfb906d50d44a6a9ae760d936eb9a07fffb3cc1a4741b4b699ad)
(br 160
(br 155
(pk 7 20 0x2a9779fac1759d466121c0e13759fb49f5a77cd723bcc7cb5cb2ccc87efb79cecb788a375af787e1f25d30a34f9fbbc57fc1f71f69f463d74f8c9e5f47e21a0876c318cb4a26619a53ab04d70d4ea6bb228fd71cd1af7c9a75191306a976fe92cbbc3b255127ed56f71e5c9)
(br 123
(pk 7 22 0x2d52f6b9d7538f9e7dd985f0e77a51d4f49a467fbbe6a5dcc8c333646bd707ae36bd3723d108d6f1111b4a0dd348d269ad867b8d70eb71ac223e923a61a6b8c49f46b871f333efa326cef7d95a68c8b93e158b9f75d36eb19ed)
(pk 9 26 0x385343b03e7beb38c3aaa4eb2207e38eb1bc0e940e1a71ede4f9ae3af2c12575ed1fbadec06e8c3b69cb03bced0bccf7fbad3a75d98bfeb40bfce27b1e8bd1dda72f460e9ee4a9ab78345f067a41d2f99e17dd18769f5bcfc4a926aba333c3b114ed3ef251e523a69c45bd465f26b8bcda6354e2a242b5925bd9e06fbd6622798ec1df2bc8cf3eeb346e65b8a3871703b1619267f5b2c7117251f9967a9a816d5fb01b586bb3389ed3b4785e0d114fbcd7e7081b1b9ac6beb4d03912ffce4924fc33b784e8eed0be540ba0cd873071b8b23a2c447ec10f5c63f77b05cc5c5439e56e9a97193db7c9d4f9092959d67ba51a17837a6a8f1eb8e1c1b8ac3b6920b2c8e5159fd8562e9f33732df2fdf617099a5142074a46699de2e9cc6dd293bae3de9c2fed36f6625fdbf67d8bae7919f4766d3224feefb3d9ac1df1c8ef3cb03b2cfc9b2f7691e56926aacc41324ddbccb1d9c45c8f36f79c61cd69b798e7d672991f82e8e84f329b9fefd9)))
(br 166
(br 143
(pk 8 26 0x128b09c2b104ede92cb3d494a3e49d57c63a7d1fb417b6958167e23f841b6d79a6d94af89b2e3a04a703b157535e62d0743e4ea4bccfc169b1874063f4ddf9860be551074d3a215d96526fc9b4d3e59e6d12b19d9f616d330ac0e69b15aa6d659739649db798639ba928cd3e9a9da88985a9bca36f12449dbc85ecb19e33c56af910e4eefca759ae416f3470730f7a06c2482a8accfd3b46e1fd7c1a5ecd88e0d8fade2039611f371)
(br 155
(pk 7 19 0xe9e43e7d0fae33c0d8ef99e58c22fddc6d383595ccc9b9ac136f1c2a7e6d133cbf77ffda7773d2ed3d74d38f9b896de6dec703efb041aac89ad65d241b791eb4b6eb208da8eb75f659d760bae18e3bcc162b77ce69b9edf795926eb89a82d1037759431a263ed19af22d6769698cc4966088e87c1b0e33f6afda77f9f7bacb47)
(pk 9 27 0x102ff15594fb1bcf68f3ea3bc8add6b78b4411c7228dc939d770bc1b75834cfb21513ab24a1242fb2df397a8eeb330341b298f62f844221b623159af93b6dc14f453effbd15226e8698a375ddd627b430f95899f1bcfc7589cd9c7b5d6471314c8b12140fca0fddc7342590dc0d3319ff63f2487c1a8db4e2de1a474dbac7e2b0fe030be3ddd18adf86ba540b05fe08d91b2afbe87dd6e54b8ccc723ed79d27184cd799f43d999f91d6385f6bb48a69f0530db29a06df9c681dd25db5e6940f9d36a5e48e2976258be8f2c0946d5f6738e7df4948544bf47697d857b4dab3e50fda577b216844fdb723abad3fb8b21322b7063ed924dcb23017a59d005aebd36e57463a5b48ed7799121bf35c239c7eda1c31728fdf7a5aef365a6dd60e0882c3b2dd629a381c1b6502c5f211f1a47e44d2e372b10be7b93e0e1f03ddecc0a9106d023f7187146c5e4ce85d6cb34ed33056dba5e59ecaa34e13d854fdd1b99cf13e440db17579acbac548b38e9b61bcdc4c317ae52443ea06e77016465c06d1dec47b30443f92fc4768ea23b9b69c29162af29dd2ec3e1d3845b4fddf16ff54691ce51f131d)))
(br 178
(pk 9 31 0xeba711bddc3a4e9a73e136ba3d8c563f22dd6dd2127ae502d2df69cdbbaa689b06644619df846f63e2c4cb5f5316dbbb2ffc15b18f6891e7dc7c47b4d62dcbb4da3ad74b9ebbe5aeae69c6a3dd9977539359a19db9a65ad96ffd996f54f2ccee7fd7c5b1140d1bdc04e5630ae3b5bc4f199cad4a5fea6ad38d71d9dc1bb4cea8116c5c44fa3b60b49e7be31ed05ede0eec9b734ec6f66f85e6f928b394ee13cfd596584c2b88d283a0eef9be97132a36e5ca4d753050a049afdc1a6607197c59be0e99d2690ee9c4d991703b32221769d825ba6b7e3c25c7561da7f96ae28b04d29a43ada42174de1a888674e3d3ab80b8c9e4ac1b206c546329c1b6b2fede5f870cc1907348315c6bff2cfd81c55c4fdc54ccb787f699d4b978609f97a6c372916daf217214d13b62cb038bb6c084f63b78c5d5be0e85db7044d8fb0c5a428f5f8cdb53489be69918303b1d65b7d02830bb88e344df0eb049e9a0dd1e0ebf13ccedc0ef3a0de535b42eb788a044596bbeb91ea6d1edac3214d19ed45d06c675d39a73ad965)
(br 169
(pk 8 23 0x328e6676dace7123c94aa8bfc7e0bb2d905f9425e41747b3cbf7098dfe12b37906c7e4588cf70fcb3b445ec7b4794e223e110b87651a047b8fcbf231953d66671206f9b791adc20d888caa2e39f848c9f7640d82f8cf63a1c1ee1d9e69d6714ecf6a2ff2383a167d876dccaceb32514f7c22c5c9e67888487c1d3d01c7565cce35372cefbac839c1284d5f4b13c8485f39883a44146cc3e53ed1c5a4267da9b2e30c7a1cb0b575989dd8f3929ccb332df13ec8b731a388ef6da38c8e3d0e9a1d672d3681c485a8eaeaf45ca8d316aeb3ff13)
(br 181
(pk 9 30 0x41b2c957ab60b3d905254be41d9973a9199aaaf93a2f60c342f1afac4a7eb72f63cb3678a60769ab6b792df96f1d43a9db5338b6ed5c656eaf8a6bf4beb375a9c3dadd062df77698681059af72c415ca70931beaf4230ee1825862610d9d88a7da18e76534ecb4711c9a26daf64bf1e29e7459dcb3a62af85eeb23aee23408747e298a9596ae7b22197d0ecc41bb9565a77185711250d4b99be4ff7da0c2bae566120ddc69a7b11adeeb5908c23a8d7583f2571d6570775cb98311fa7188951bcac411add06b7bad667de77317ad63afebfecd1c81da2a353ccdecee84ae0573fb7abeb1c3ad75fbecdd1fff9bbd659a3aee6212bed13095cf60de67b95b56f06eb3e48309931666a2b31f5c51c47f26d23674a33c446762834d713db6adfa70e19706353d88d7e32f229f98d7337996f53a7d35d62988b94d641e93ea38a7da62678e27d5b38d891b0cf48fdb474cb5f9aca8d3dda5cab7b6a69286e16a1dc7f4aa9bb81ccd06da4a265ab692e797)
(pk 8 25 0x3db36f8893db7d5c2ed4d353698b5dc1ac30b763722a51e7b0ca637b96eb07fc9e46565c1f98a627769d5f598907644f609eb67659a73adbcb83e8e2a659848ea0533c447a42b21f0c73a3dce9a17036aa95bf2cc35160acb2d7a2d732de5eb1672055e8688908809fbfd641df5a6db765027465c6504cfc2ef304f0c5e12b8447537e43fc75d66359fd6fa6a8b04fbe4cadd8334ef29415dbe285bd0e87c89f68b1537b4783a121b5965a387)))))))
(br 123
(br 153
(pk 9 30 0x8d823df64f612637f96dbafa0d647db5b9668b1ec665225869b6d47fe0b10c7aad5dd3b38835e63314aad06bf5d84567de118addf44fb1f3bfe9f6e7a4333bcb42bdaeb5ebebcc5c0ef6c25ed9985bf5f64de5d22c1ef6d3b82d82a33182fea0e890b582b212f57dd10e599805eae7baa5a2dbd4cc5ba2127d949761a9bcc833224195ad6da1f754b42d6315ee5adaeaaeeaa76cf4da8d866ea19ab3ecac0e1a16a8cda2d29db8ab9ac7305856b72266e5d0b7a4c8b23e2f37bb0d28bea2c2b172fd7611ed0f8a933368abacd60ddb817f73e0361dd6229d8b49d00141afdb5c267954a36ddfe6b3d81fe96c94575e2ef685f7d8371ecb9f40d7987dc2fb7dd25d919acfbfe7f8cdde7b5fa7ec823ad579c7ac59858953f6a56199397eb635c1ef9f6dabf275fedd058cbd544556db25da504edb1aca875a4b21d5fbadb6c3ed2ddab0a47ab62a99e6b7fbadf5b6bcb7d7)
(br 113
(br 139
(pk 7 19 0x1c1a9ab940b9700acdd028fe3307a1ae6955e20fd8fb2bf6772e398e68bd4a25b90eb68393c829d18a5cc81a620682e5c7c0b27b9e69734d7f9f6655adbe189da5d8adeff2755adbaee5d3d525ca6a95ecb571a693489c432164bba4eda5b4325fdc86a97117e662da223593926323a49d92a4edb47c17d7c3d715b)
(pk 9 26 0x56c9664926fd2e51acc94b628dfec4db5e3d33248f82a2196e415789c3ac85a69b74bcccf0ea0cd6a27d3f9cd2e4598db6c6494966db4b8957412c28fa0b56e6e9dc953eaf7086789a97fed33164ab9bc18827371bd45d4ee614955a7f4ffd8fa25467da214a7717564f67f7db7c4e61cbe9135d35e135584a338a771b849ec3e976e9ff3ef5591498dcfdf39eea9bcdf31cc30e7fbda772bdccc397090b1fdfe4add39a95cff57a2c690da25aa8bfcba7fa0fe9e9a4093d69ff348f68b74711f3a9f6a346736ecfa2a9e0fee19757a6999d49e6e856492b84d5312fd3cb76427fee24db9e883ea253d77cfde68cbbc24b6dbd136ef62796fb55113fe8f5d670fdb74c5162d81c6a7acd4f697090b1d5ea4b3f7325a89058b1617de27cb986af1749e19fdd4e10a38ed52e324b3ace6bbe5637955ba2d9fdf692ef75aba9aa5077e935af2fc49f5e7065bdb711779ef68fb763d8f93dca7b7793))
(br 89
(br 222
(pk 8 22 0x3aa63ab71b329d7e634fba5dfc12655a67c13aac8ab16dfd8cfb15c637dd5a075b98044acbd414d8cca787d8d5219f77f0862562c53662e8cff825a5fe2d6ebe9d5ea16d7aad4624aeca75f9d5ea9dae66c9d3888927ffbc2d8c15b4f4ec1b6e88bd5ea96377ab4a149edd7f042bfc032c8563663e781cccef31c6e0aeef4a5e8fccefbaf57dfe270741b9ee3255f95764fb5987c96b4ceea55cb93bb9e4a67b7)
(br 92
(pk 6 17 0x7db382e661990c66921ae027e2f849b15d72fab21551afb4a2d39ec36010ae4afe778936f9d057f5)
(br 79
(pk 7 19 0x3e7b0721cdb8416c86fffe5998d5ac3fb3fd77a44f69b164dfde6927e747d9f6b73ba8cceb1b971ff7cf1ac6cfe94ab318fdfe2756b0f6e3c6a5332af9e661ead4dcfbafd262d1c60cbbe11c4fd240e4e31958c644c02ab2e84ffe6753b91697ef6dc2ed6d1)
(br 248
(pk 9 27 0x558273863ab16c4d1418b49b7f26d6e09172ac264c0997ad18d891488cb67f1ee6316e90fc520eab2fc8d3cbb359f75bc7f6aafffc2955afd5f27956c68316edc3bac2e4a5b0f8fc4e2182ed795a5c55d17d9b172920ebb2557bbd6bca8e30bd1bf2bc57a9146fd365226c3855af072a175b8552907b24d8aaad3e174b4a24edf28cb937761711bf815d59541e90fe63ab7d0fcadde7d0e5b85d3cdbbe9f6eeb4d206db7af35506293ebfafc713f00a00c92b7fe31b97601174c6f52d89d1a1697282f52dcaf5b16e2497176ac414e802fd06a4cc2a8c51970baecbb92937555aaf2b7fccc9aa5d080c97ad295cc64d7d57257e095315bb72e8943657d822ae26a8290aebe8a6a4a4fd48d6ad357fc9357bd56ca24f24deb36fa138af4abdf6636944b5aff6ed592576ce88cdf9356a5c95fc2db1bd42ef7ab44f85)
(pk 9 26 0x49ff11aeb2a8a63dcc6cac44ff5ddf946014f5c30a4cd2e25932fd3c7f1ff4adc13b1b0e6c69223e0cf45fca87d7e936e93ca30588c661c2a6305a6c3ebb2563651a4e0cc34d8b81bbeb3add16fde670e172774fe361f3fefcce7b9ff76674f26fc32899802a8c4926c367db92e9305bac1c4e2b6e82ba53ff0ca2e7b75264a553184a8cd29e60161afd649483360f998f7ab07eafce61431bfcd96fc6c4989ef16f064dec02e3b9fb71fc8c415184463712dd2e4a1f77849eaef230ff6e83a257a6c1f13760b9981fbb57dba4f048a8ccfca411adb1b26f22972550a7b0674447b7bf05cb70fc8d76e318dd1d2330cd295fa993eb4bb20f38b742bbffc2aafab526b78aca7077585f5c945283f76e3b76ac4f19c3a4cb79b574a8dbb4a344f6b20b9441bf26e0c5a2313f0c5be913ca49a9fc52c3696eb9e4fff26c4f2b171f71b7fb3ab2ed88d728f72084652ce300b1bf81d6e3fc18b46333cd96dfe2b1ef574420d58a58612a316c1d565b85cab9333cdc1a3)))))
(br 169
(pk 9 26 0x124d65a8639ab3e4493b72feb4d2a29423ba499df3e2e4b96e9f06f4b053572a5d3b92f789ff6037f7d93882e1cb3b713d1659a6e0b990c98dd1ef80e1bc8b05cebde4af573c5a7b86275bece3daf0ca6a0dc5227b0d9bcfb8c1d6a624aad05bf76f9862efb1eb0a09144716a8cab53d8216a5e6f2552bb7cc3199b13f6e0b13cf5f6a3395eaa21277d94f93eaf5b8265c75ce77a5e6a619933ef99d3d7dfaa53b3d8277177b853b4b8d26a8b4fcc63c5a5f25d9c1dd62a12e17fbbdf72238f19443edf0b6bf6e13839aec9ec2a4fbbd6a6aa5d379129dd51f74dea2c069dfec4f07f3edc14b0fece3646d2253a6f57cec1f7b2c93ccc913a29fbdea71579169d9cd80d364ecc8d507e6e7c5cd2110888d8775bff5328d3c65bea215cd6e16236e9e0e2d7d98c6774ba33916a5566b18df75f37e6a2d6d3ee5c8b09074d7c6cdcd37e3598badabb8f660fcd986b3325fb6b6e323f7b2d465bf5e03f5f27175b)
(br 73
(pk 9 35 0x5dd96ee7bbccf22ab26f84ef7dda9377fc6c2e6442b5baa322e78edeaf883779aae217ca71916bfc861a8fe778933dc25514abcfc97ad107e6cdee1f3015c8c82dc6c356abe493c9716a49ff3f57d44161faa99dcaeb94b890a29cebb1fe7fde67404116b778cb3cce9e0f1977fb7565f55f56546b1125d5b76b1cbb678f59bbd8e387eeca770ad18fc9777bfc8b174b64fe8cbb2d4db3757905fb8c83735836fcab3fd72c37d1eb8e0ddb0f8e97bbe1b0ddaf55f56bf70747df646152beec97b93d53f6675b7d11b37069ad57310ff67d2c572c6f495687c97bb2ecf45a0dc55fa79bd92e53f188c3a76df41a8b196fabcb766e66da2da49f67fb36d3ec7c924633fd8c94f5611ef99d316d5f8487ce6c311aadd556f197e929b56aadec4b1ade6b7b05372e733ecb662ddab0d782b72cbfd3724dd23754ffdf222e78fbfac192317)
(br 49
(pk 9 31 0x7d9f69ee50b8b573cccd6a39bfd13a2ea6e234823dd86458c96ae6ea9f7eca2c68667a675b3ebf8ba0904fd0ae1eee93b99baae7826885d7f04d1bce666e73ce0b8c582e7363412b65df95ea6193af57987c55d4fa1731a5b3261ab4fff69e7e11b19b048b6dce64aea98d7fbecb6c33f174ff8d830e4cd67b2d5040e2ee560a78f4e7ba92bd4fe0dcfebc36da7b3867db13c5f0bb5e1e8bb94b67e1d0f42f7e5de0d76da5a513fb9ec32cfe9cc3a1f33fdab5d52ce5ccf82398b84aad2616a33b36773708f3c7b929cf52b9d4fbf6459cccfd5174c6b0ccf5e071725dffb67db748ceda5c654ddca754ee737aa45d61bd5f50433499885f3faace1f54844ba00aa573ed1609c31558d2af74faea672dd79f6461d7bd26325b174feb146a21994af9c5d7aa5f78c16827eb6a9b8667faf04a7f59d78613fac2147afdd6e0c51b208f719d89263e7f39afc7a52bf6c2386db624d54cc54d86e14919d793a327e2d7188d56bb6d293adfeef619055a933af6ebf5e87cc41667a22a664758311aec523ddf)
(pk 9 25 0x6dbfbdb16e77192ddba55f3cf33d7db04eda503f0e89f6dbeaa8c9896e523b744294a16fd16e770afee35a0cc5d60b39fd97eab5de6e1f86e93cdd62d498b88d8c9cf0c29f5104aa9337930a919ac8b94cdcb4f5fb1af484619a2f8cd35671b49adf4c67b7ddec209695b81748ddb1fd7b87f777d3b67a7d33169f6e3930f797cc93169915a663548c33265b1726c7e18d3f7d998c69eb37690b85e6b0d4f05a3d0b872e2e4d7a832dd775e09da4cd5ee341989c61f7c79a4eeee32096e5581dce555f5c9c7e61691ab5f6b67b0f94ef34ecea93ab7a304766c68464f20a64b386ef2cf7c76fe94aee34d872e4feab7d9679d8726558a87482fa7f969051b7391ab5263587177afbd9ca51edcb92e23c308d9f7c88fef56d3a905de1faa69ddcf61a6aafb05f62a64f2daf0653c4f9317eb08d5a7a798697e2d295dd37)))))))
(br 135
(br 127
(pk 8 32 0xb73e736e9099e71f9d587d249d1977b2cf33ddf45a38fcccc7195a6c3e2af3b32ff7c933f08acdf5cab1c4fd617c2a53394af75e8b5668439db09e7ec81f38663ad0877ee410be6dbf76ceda78fc562de7614daab5a8a3425b598a69f6720ac70bebfa6e3b7653ed28e6777b7fa31f546ed99cadd6672d016565b1fb3a79d64fb2591a58eac96458cd8611dbcf83e2d7783bd566332dc8b659cfdd7d75b6856b64b1947fb3b61fbac160def314baa4fe903a790d9169167ab9925fcb3964fb2f39cbbe3b)
(br 117
(pk 8 24 0x830e9f479864e09c3f59cce5695fba32a9ac4eb8f99e67e0706f0d6586569f5c8d9073eed909639ee4099b524d181c16822730157489e7487e33f332dc2b30686bfe73328f70e33212753e07f3772765b65948c4a63eebb6e46cfed2d48a5e63f9c424e7305bb67b71dc21d960de6b1ee830696d7ad74f9e58f18235cf7fb4e9f2757ef386b33cfd358a6bd1741a83ad3a320441ceb1cfbd2c4fb0e794086e7d9395827cebbafd060e7f56bcc761db30a442f9d7adde51861b2ebb11aa23c26b8680dd7cb6dce37b18ad97abf2b93)
(br 113
(br 139
(pk 7 25 0xd2311ecab693c2e87e309c0574671aa87c4473dcd655a559f09f75e502791fb9ab2f8d780c9c3dd28f30188bd8f733dd1a110e71c75b6e990a99e5193c8e8f0f8381dc40e4324f6ead0386c1f7fc193bda15f31c7ac2e91ce2ce5b272ee51b56dc9e47ec8ae5e4cf79afd7ad48a805088696ae21ecf85dfb61886b53b3ec5dff035164fc784e64277b09d1c63d6dba7)
(pk 9 24 0x12455487ef1c4445206c92de76589db45caa9eebd57b93d2030762073ef3a6a7b40a081c4aee6d2a849d416caedd2db496e636c9a6fca99c35fdb4955f8828b39a3de62765a747d95ad0683b39ac9df2ad2d9cd96eb33d7e7b1385f798f83dfb145a7de69a8e719f23c4cefb0dc41676989d6a752dcc6bcd967369b2130667164ab4ab60c52da5eb139b2d7e811e94aec37d0fcf9de57756a420d8bff3b580dc76a4d6797db1cb65fcfa3ce6276593a1eb1e30543bad9662353f445e9b498c0f47385769e47c1fbf21d39a6209540909ccd4b4cc6736191db7eb9e4f3fab57e3b053e6dbfd212db48f4e6bd310fb4c2940b4cc444aa8994fb31077fce4761ab5c6bfe50fb96ad922b648357e67955d180310d95ca927cc7be383b53927745bdb8f61b33917787dfd1eab4243b520db4a3c64aa730edd7061935b38456c1b1060c469cd3a72a11720d0b0f8367ee45c775972e10e32a9c22fe458cb193))
(br 105
(pk 9 29 0x1ca49973d8372b22d721929b4eb36e8348ead7d411e87c1edf9f9c461b8d048ead5ddc2f215d958e42fab3ef3c8a62e5935e59e4567f0be71ac0de564e719c61db536d35916e1c369ce3fa7dce10738681de73212e44ad6cefb93bd9c5c2a1771b6de589d88ca13adb2df425b48eff14caa1fedca7708b5720dacc3e7b0af4e0d0343ee2ad17c4bb0dfe45955dcca124b754648e5ce9df56421ed1e89fe49f29ab42f9087c2e6609c4fc3410930c3b0dce3bb85a7b954814ef22cfe12567b65bc2a5cf546c7bb533d590e32d27b90ad983a968363f0f84a7fd03720f909fc622d8d3540a1232c33318c72974779c2a31f23371c7eda1a7f92ff4c69166ef78c8cd1cb233197784fc684169739c66ff2e4c9f75987667fb24678f88e3342153f0cc48bbfd6276c346256f3a7071276d493a8adde5a626a79c24227109480cd5217a93d1cb47860d24abe0da8b0c44255ae398a3c16f5fa27b3e8d13f6d8c8ca23745ced1ec310b852586e7bbeb4fe0b1160b39987132f2ab5c6271faf6115b3c33f22e1cd38ac2d9118d27f4e16150d97037fcd3bd8433b69e1c2e988341cb79cd3a12762361d1ead33fe9a74fedab)
(br 101
(pk 8 27 0x6712e28ead0bce672f0bd7e9ca7a4dd134e1b11f69c64e1c5272e098253274f2c4eb3f4f8228eb463f1547eaf7f30964e0d8896c7ea31481f04532ffc87ec5b44586e31ce1fcf999deeb67338733c47e53e91fcc7c0e3f6dbbd11caf73f14b48f42ee34da7c3e9e11139acfba6e0de1db8c5232174db68fd7b6419f58f5f4a3037e39ca9ece5b18f94dacc993626dc42fa7617905598cda5cae3f31c56dfebd06cd398547bcdf62919b3b8ca3592727ca338a76e10bd9de5acf326bf3ed887bbcedab)
(pk 9 29 0x14dcca8283abfadba89ffca9dc3c704635ee33590bf6c413aa4fe46c174f274ab1505b52972dd7aafa4a4d5ee7f16ad87e4f1d8c5563316b94a4eb0b8f741ac86f34e1ca3b6dc8b7a9fc5aca5d2096c555929093acf71893a76d6eacac1f558cc34f27062dd5a4956632b72904ca1d83781bc7ebb84aca79a733ed94dc5c737fdb60b99466831ee7f55824b63c5373f8a4b7cc1f75a3d447be90ac7f41151f6fed311b0de0cffeb0776463723fe916c9d7987d771734baccc17678c4cf318ca82cb0f8560c665bed9fff418f595816d6afbcc3e692186a5acb8cdf6ae7c4f499fe31294ee8241fd51480de63dcfe1a097f6b97596ec1830ba776982ecf9049ed30bab7754c6dfd3b9d6c93e1b8a433bf68d8a42526b1dd64169fe82e69fd278372a8a588ffa4fb4fb4bac24ea6331b69fb6afd58a207d31745a6153bb6ff6b2faa6e7bf9))))))
(br 127
(br 139
(pk 8 24 0xe7b147d63990cf9c74dc9fce26d7fc65610b743b1a1edf573c7fb81d1c19837b3210ec2fdc9c55b233f1f4623a7d362bb26dfb64fa7b4b985dad13d2c73e313c38abca15e08f7d6337d6e85694212a95e72269514d9909d8613cd8ad22db9756393eaa15ed09c51f08706c5859d1f3b574d213b383a7f58d655bf2b4e19db3abe8b26d3e67ec27b3d76538549ed63d06cbf115d9b6dacac22a2788d6bfe127ede358009385bbfeb28957e9a456fe1f0577e2775879a5fb8e69515fad56f35dd8373f87cab8385e5da8c8eda9b6092de9d6b7bcd3e9b3581cacb64b256d5d8960e2d95b8e4f85a6d76bdce22d355f692598dec73c103bf8b664bf33af)
(br 163
(pk 8 21 0x778ca1284174a4b4a5082e3c01748cb2cd4d1622cef8f1247bd97738f4fd9f3cf0c423263328ec157cd0bd4fee3a4acd9d5d72af5a77c4ff99fda35befae52084bd58570d91965916633f9ed9bb8c239cb23b574c2b7deb4dc4baf2c9f484c6afd3692cb4e6f4ee3392d664becca2ee0b0c518b8f445829f85af71909944ed68f49bc4844860509f2c45fd69d112c20fdff0b94649fb61bf897bb34a2eab04fec31eb2d26ed8bc2ae11392b526aaccdf479f6544e401ff26ee9289da2b3227ee6b110d91605bd844fbcecacb2097d22632c8edf61e9467f489694233b1edc2732b3b7b47b6fbcdfe32124b6d07af47)
(br 99
(br 153
(pk 7 20 0x4e76c0de556c9df796afc02bc2af53b2d8a5d66b3ecad29a56e3b62a1fe9fe272dcf97eef35bfc25a929c1b57c643bda3ec64b44e4eb692c529f15856eeb1c237fba15ef8bdb33b65669270ec520797dc76fa7eb42735bacda562e2bdcab85b57aadcb)
(pk 9 23 0x728453f78b4386dd236cf4dc17d27b0b6e5e616986e615f791b67fb1d74dc765377d9903afc78af487d5205e0de57be0baa844bfa6e1779ad856678a66b2c75bb3042fb2e927865b3f837a6e695ff6de64f7c58b1cb7eb2c22569be3b19e4ed3354badd2509f0c642292ce4a6a82ce395b741bfb0536191ef3d9b4d39372709362b223397648f31e97457de77ee8d5b9170ba29caccf256d3dcecdf5cd99dff46b13bb56cefcb9f048529e66e32e8890bb5a77ddc4b7f14afd6658ec154f359ff6e0d180d18a5720e66f241ad699b806427f06ffc1e2b622e787693075370bbedb727bd7d523f85cdba4974166ee6e9d836e136e15ff5b346ab5e142f445bf5482ab7a4ff3f097a954884bf358ad96f54ffab424fe73d053fc26ccc1e1057fd25eafb39ab4ceae35ad19472c8267a7da4eb4e85d27f46ae1db6ebb977425d04fd295cbbad97798b19e9b0c75dcb53568050ad3abd0ba7e277921cdd279534f2c33caf0ce5937a84e95bad25a35e343557b8bb2cd))
(br 91
(pk 8 19 0x27dbacee12fc1b95338556f2c46cebbf6596cbf17d1ee34f3978e75b8d3fe66583e196eeaa4b2babdcb6298a4fe9f0dc9c11eb4ec5c23dde553da95cb69d800b4cfafc1c2f65ed13c3f1771de67f6fb2da49a9d6d931267ee57185c19676fb0bd6bd57fd08badf6b34d71ceb174f81b938bf295b3fb7c9b960aa9e1fea8cda2787579deda97cd55c85f14cab8c8b82dfebd2fca89cb6cb47)
(pk 9 25 0x519aaf65a775a876c13dbd5cf699de4d10f7ab4ba75dc8aad4f61fe5a793e4ff5ef9967b4d608cb7f370553c97bafb18275dcb6974d50ec8b19568b84d2ba596322b6f888b42285c70bb6ad99c0be72ebd41b99c4f212eb7dc60dd850f75187b985a6e429ef0a5b8ca6a54c24549eaf193f65a6a658957dc05460ddc6177a9ff9c2f479fdbff433cba4eb0496fb66e7f2bdc4ecdc56439c935e158bcd0cec19aaf6e85c979526da17bd4249e428fb903fe7e50f72d6e87c7f4a51a95cceca2706e7c5bd43dd0ab425826722ce65bbe946fb06e9fd61cef10b4a77151de84e6d29f2def5a2a21dd2d916cb7da789e20912db6e4296210dde77e2d147f42e8934d29bfca07c1c302d2a9efde1d97e565b9cc9d1ef48f796da5b7f89c0e5b2ae5104a6df47)))))
(br 125
(br 139
(pk 9 26 0x110be6cab9adf62a13ed77f9141da835c433db8670c1b70854f307faf2335fa0ede7d932e4a32f761135afd7615c641cf6f549582ae3fabd7f9808365bf95c271f580081e4cab81de655c3433ca800b3886ff06e90862f80ef3fa15d7a8f2aeaf8369355088a85771d6f759466793a21b5c1bae60cfb29855ad762bb3d7d78f2fe7cf32a493e7bc954a273c8cda761aa6967ab97f027b7f8175f384ac8dde69d955a6885361791ea4d1ebf10c56afa0daceb326dd5fda25ffdef4e11aebeb79aa0d18d0b016575231be6bf41b4c7af29b0a32abf35b6b864c83ff28b88b0ceee47f06afda979adeff2df3b3889dc7958560c645726d5f49af4d7c75b18de9c10ff3651a052f98d5dc9e67d329cce1a52b83b5ceab789af1b6e2dd13ca5adf34f5485715aed72d39e8bd2aeb50ab798d9161db7e87afb2741a06cd4a73ee899d1b28cfb0ed7b51c5351f866084fe3ce99d4b674d8f7a661fd6dc4d7eb4e51bef1b08d3fcd34fe4d3674dbcfd133ac3b5973caeebb758a83bcdeaa24dd769ad4ea79e3e780d71a6e761b9e61ebb9a5)
(br 91
(pk 8 25 0x92dbaef34f89792135d70ee38863df7c936da2c18302bebbfce2550a67de6b65ab6ec12db7d66ef7f9467cab82d3a3fc53b748c1839a1df2f2604f3298b6927b71c2f1177b841b1fc3a0d822924efa7d037e37cf76577f190925b8efc63b8e294eee7b054421926fe042bb4bf002d1a0dcb552b9022f24d2fe7766759bcbbd7ec127b48a64ef591c38a2ceb207e8881f84532da768e75aab4c64ebce6d929a9f09a7bd16d61b04fe17bceecbb408010addaeffabbbd1ffca4c1b8b816effb6e5555dc6151b20b3758ecebd2fc3b7da41b8c2e18a64ebea053eeb3f)
(br 155
(pk 9 34 0x104499f06bccdfdb67f3cc5d20b6d112b9d67d316734d5ae49df0728e9848d3d10b49fd13fbec281c652fa7759b8ecae5b7f8008ff366506e7569cdce1354d5bae524469973886f30abcda69b3fcf9851ad462ae49bf86eedf90372d45d3f9e32031c59ebf35c0f448e754f9ee055fc1d72922199ee2da4045322cc291d7651a6905f65a7916b3e5abbc5b3530a4b11745a612fb6b7cdce51b0c9fd731b3dd28da2bf53b0bc1a15d7e2193ed77f480c531e23ecd058730ab96f91ca31ef96796fb37209cda6b56196e2d2d9463ddd1886e399e4706e6bcf8fb9cea7333dafe6299e64c642dbb3192c26ee05f5bce2eb129e745beaa92cbce039fd279cc28ca896fae2986587ce821c7cab59e792566e67ed33f1c32a323a7cdfbb25aff9455c9f23dae9482474d1ffd4c6ffcb789fa67b533e5afc753dcf2a312e9b9ead5d9e8cf26ff4d835441c933c4003764de39e58516b376f99bb7ccf06d5feb5f8effbe64127cf73c2a8c7bc6c1)
(br 163
(pk 8 22 0x1a69f1589f2ee0ade810edbf8536f9f3b66385e20dab0ce5d3306ee5aef9027b8ffae7aa53ec3fb34cfefb15c9c935d3e4734f8c56f34d77903e34d3e397e29458c7598499e9dce67a798ad34b471a3c5350202ccf69cf5462d02ca30f53bef4733ae569e7cd315d4529a4b17a62e88d14b82eda9ff5d3631a89b795c6cb274f727ca49f0de49029f14954004cf72d99ccd31ebb69bd3b8a41b9fd37f61ef98f54c0a53a8b451cb2a340db7a773d954a295febb9266cf70974dfe9b81268c008959e174379a07bcda2b5389eccf20231de606cd83740a95c9f1ae4a6c94af399c8d8d5d1a3d4d9a631a69ac1e8a6d7e4d3d3690c3d51ef198113be71ea6d04a25a4de185d05959021b9c045ef317)
(pk 8 32 0x510b834e6eb154f02d3a5ba4c7af54800b8d1e67be876cb7f0a173c2b0a636cae325d128f59264b4938904cb1757bbadc625d1adb69e7d5e9edc3ff34559bce34699f9cb427c9f996f24e77fabe7175f91285f680584b3b8ff573264aff11aaf995ea71196167125a2eb59eb926793c9575a51acdc4f2d0015e96e127ffa3aeba8cd72887b9534f2d68e6aeecdde6eb20947b69b6199f694678b04d749ef88f1d4b7853e57ac93f98c963f98f1b06e5817552719ee637c7598e2b7a764f068b96a940073b0d36ad810299acd85eaeb6577fa3dc2354aa889741b253da6dbf9d86b30ae002bf2b08b35876631906a7b85d68e1cb64995735c7ac9873ceada78539ff1d0502f271a0fd04e3ad56c4171a901a043724f692a7ccae5a4779abe9d87e2eeb7fe9)))))
(br 143
(pk 0 0 0x0)
(br 113
(br 139
(br 105
(pk 6 16 0x314f8cc34d244cf089e95f115d837dab21eb6e70ba631996f0bd38d25668d3cb9373ae26dad0f49ee50f8aaeece1c5b4734a1)
(pk 9 26 0x1a63d35b6c658de6786a4b57caaee82420e55038e77e7a208f9d7e60761497f20f8f7745b7598998540deee4e0701d08ebf61e37607b787b3eeb34ee788d61939a526c5cdfe5e8ca539e39c47adb9e278334ee132af52613ad8b69eeb9a41ee8d4c98397ac47b0b13d09f7e4f2529f5699b22383462e2ad4d6dcf6152cdfbe97944284e416ee1f799fbcece2e8c2bd667830565c34672b2670ed5b0276297e34d5991d542e89eb3358d8cf75fc69aa84e75526b6e61e200529d29f7ae708b4d09a63aa4c6ce643c438bbe42dfa68e15b1393b13d7cfb836553545bff10d6a2ceb674d2a8390edc622718a2d4e792a89d5adb83b89f659bad9d6e0e88f6d39f669c31ee1ea7b1b6dc3db51473530cfe9627f99710f3cd2d3cd096d3d2789a59d3fbd49e757934a362acd73c1c9c699a3d0f6fd7b4473d44f5cc5cd9b0ca33f0675ab4e2622a5dc3935ed3ed3a62d5ee2741b4805796376434efb79cb917261f3896db478a3c8e3dddbac576ef6607c8d75ae5b564ea3d3df08549c0fd9c18b7c9bcbadba23496e19a25e933349cc5b3d1eece9092c2739999a6c48e2ba5))
(br 151
(br 95
(pk 8 22 0xb7d9369541b7f12f5bbcda2a447f7b0587c2b962dc4a675a6ff91b63daba6a5cf659d35177b7c3ef2ad41149575889ed5a79e9854b663b8e61b58f4e51ea796afb2db7d04b219a5da2ef6a84da3da26d394af93945415bbbbca42efcbb8afd25dabb6a3c6425b36f91510fbbc170665b852eb902fbd245747da9491530c1b5b916cbd30aa8cb29e0fdbc11b96cedf0f83fde5271c972b7a0f8b655f41b497f12a6a2deb6977f1969ccc4ea5fad896a7f1977bcc407840bfdc7371ace99edf47f2a14d12d484f7b40d0a42d29be8b1ccf75a5bcfe356b5f5e67b15cb37c2bb4e32f32d7bd9bb69bf1e6f85ae534f6660a91bbfb54fba77ee3dcb8f73b9975adb77bb)
(br 155
(pk 6 19 0x2b99a53e96e4b6bac7f2e8e79d3bcef332233a95de9722c63b4d1e7a0cfec2bb130d04c665190908accc41b05e71a7f48ba23f8ec2a9a20345fb8458947accdcc994651dd9)
(br 55
(pk 7 19 0x2deda65de5bd92fe5cb3c646e7a50af613efce3a5f6e8ad9374f4e3acc6e1c4fcb2c8add9e45a8706905e49d2dd3463d92db6e164b9f764455a9af2db92ef84fbf7971dbab32d835965f956d1ed8e5f856ed96db5d0ccbf5b58e9ab35d8672415f6e556ebf96a4ffa16b7e2a5b659fc9efa663dc1b9045d14a6a3d71cd6a3)
(pk 9 33 0x2de07cdee12db766d2933c1b99bd92cadc5adbd89642c0ea2f53da08fedb9ce11a91e22a708b6ade624595017c3c617a6ad4ee53916cdcf65b65b4e9a84ac8c2b376f9ec373335806f1b99ed34cc6f74b2ef25a50f80537d09be5d8c2b16d35d7ba9bda9e816cb4e8aabb8f0cf6e36d98d2d5fccad399937d69adb7090cded4cc876bcdbc5a8a78dc3dc2d9ba5328cac87be4ef5979193d909ac376df94e10be55035a7190eede538c2c92cb135953bc3dcf68833df5d9ac337c587e687a73290c48d863950ae5b217ee22669a9e69a696d866141bc7b94659df792cb122cef4f14a0df9ca12ac999fdeb2433e10696c2f9ac24085da292c84889ac8482da08524b7f4f8c63866bb7b12edf332db10d5b5539fbedd448b37cfddfc825bdb6ca681ada6b4d0ec1bb0a255b9679cb95b02d88c5768b0388a9ef4f10752219cd70b69ac524de30e76504f25d2c94ea2789cb4852e5161fbfeb))))
(br 163
(br 103
(pk 8 34 0xdf350eb51b65be5745216e169d3b9161dffb52bd7185f4be32b325bd5a4e63331a7c89bdf68f6d4291f124352eb2334d4fb959bddf5fc0f8a6d72b813ffcdef569c554582c02d124acc7fb5d319bbfc4b291ff6fd31ca27f0e374fd8cc82af768d30aa6e31d65f43b40b13fd7a840588acf18c565ca7ad3954e61e3f6206495668ab948ab770f60c4ea1652cc624bdab3afee3148378f7699089)
(br 95
(pk 8 21 0xb52b4169a73d308949451c9dd3ed3569cd448f64c3330c75188261f214e35f48afc2bacc3bd338a69cc33f1a972a9a75a98b30f2de7be618c74bbfc52519f15da15efbe826c24b56a7d2e9a31c21a4a77b37726ab55123b4d282ecf997fe9ab3699ccd3df4ba8bf8ff51aea5ce69a9f408e76a313992a3666e17a074c4aa31c6d9128636d4a53b853453511f4d025dd469f3db370ecc39771a69cc2ca24ae528d7718e395476a354ea7b7a92a6a48bb3e358351f2caea3d2e07f8ce7de51d399bdffc2fed3d)
(pk 9 29 0x6fc0e5bcffccad3b8481ef3469e25548b96c2d69267bbcf60ed5277b8c3dcb276c77e2ce618ee3bd154c8951b30d89ed7a7a6b05ac76ebcc4308de1b3c9fcdcbd3c55a937e4f96bf60ec96465cfffcd1a35549d47a6bebf16bd58e527f92d0265238f11493a42e369f28247c75615b6ca315506dd4eec3b251b94c4948502db692e369c8b0ffd4babdd7e4b4d0ef3ddf80098b468f70728d2eaafa7f2ee83cdd5d409169a7a18dfab4961f6e93529fcbf590d2de9d478ddbfff12b7eba036bdd773dcf3db647157e97e124b5192e4bab4341d34ea2af2b469377c0ff48f0261967fcca7f25947f796664d197ee65df742f87cfeb1c4e329740917b459b56365ff1994526148688df3589dc60598d729bf37d468cc65ea750eb6ae69a1e283a364a30c3920b6ed9317aa89c6808f48bd33e8faba4b41)))
(br 155
(pk 8 20 0x1f609c6c33c3cd259f58cf3072709dfcfb32636d32e05ef93e11d23e26b886ad37fa49057eeb1510c4e0fed6fedbf22b8abadc7492dafd6f139884a1f2c827de92bfb40efa20cd19102da47c5bdc2294cad2b92dfdf999808a3b6f7accfe7d9d4b645ff9f62b994df632c9912a598734cbd2666b51cdc37fef931692d87d6ae7bcc7634cd037493dfa2e93a973ee5995a79b9f7bc16076d02c54b2c5dfe871ec906c233b26939c4cb5bb201c8b4e6e1fdf26a920b7907c48bad324c42916cbf3313cbfdd63fdfc382c822dd917a5ddf088f80dbffe8be7fba845fbed1e7ef796acbf659857057b7b6e8f3541b13a761f3370b550cb64176d4e24bff1d83365a64eeca62f36d0f44dce7)
(pk 9 35 0x19813dbe872aecae40d8e67a7df64201f8d8dc0b118e9c2534e629ce6eadcdb8a8fe0d0e6ca7f62fb2124ad857e954247f59db69a3129ce149216f40eda4e47758af7635d207946718cfec42604b6296191d773d003889e2db725b758e679098e725da0b1eee54e87f81710a82a19bfbac1ada3f9ee81ce3d399442c9ec5777d23b0f49df7e2115ad798498dc1a3dee99e0bc2c1b26a50ec3ab45be48364afb05b8e3d2d89c2ac4ce028972b8d333ad38db23dc9d12f835f62aa434a927f73fc1b68c070ddd1aa56ca429283734ab8c2b12b554cefc5f86c9d3889cb6e3835f7cc2a5bc1b06b6a3efeba1e8be2aadc5216fccf7d51275e6bb8f67c389861a62ce9dab5b4ef557ee9a6631a24f590befba72c24a8e76e96f689c54e301eee639e047a716db7599d03a42b8677df97bbe475693d040a8543b6e9ab3059642aff97020abfb88c7092aabaf369cec32393aad5fb599b8c47f51d22765b5277aab6d8621c7aaeb299b9b749981d7718e589cb70233c4e71045f3befc8149ad1a7bff3290a9e3e0f72ebbda356f738a055c83707f7c842ab65eb7d3aa4292668cbdb1c635ee31416dd64b3f4d6ad2527bcd775ff9)))))
(br 71
(pk 7 32 0x19de41627295c9d4798e72d87c0dde4ce0c93ae81bdf80b49b1d228b1754cad2e7b0dea335fde97a93e3841e71f9f24e68aad2b2c3f324fe9267a4dcb00dcb2af9a8c275a58bcb6da0547abab1d3ead34dfb0c1b89c1cac7f1d5e466b962226566eb2599f16cac1bbeb0d7ead81df154d8b49edabb)
(br 117
(br 151
(pk 7 23 0x28f0cff7e3ad6a0cef5bf4acacbec65d5d3396890928c75a95b5d9376698f2ecd263462f619a66b56dd4dd1f24c2adf9b823a56fe39ec346b0b9baca8f58412b593cf2d6cc3075db2c16519d1b29a4ac7a1b976d2ae8cdc779a0fe9f456bdce41ba371c1a3d6dd459fc9d60eb7946f20b5fb1)
(br 155
(pk 7 22 0x6144e9f22d3b0c94435dc614fd3e3528d7ec3cdc4f24aa4f8fd809e4a69a1fa360ff3f78e21625cfd348e236fa33f23e3889c8ec376cfe9a8f1fbad6aff28f480ff5a566b41fae865ced2e64c8524986161f259aa2732642aba8e0101a7e9b9ff7160de7ab0a51b3dd8163f495bca32dbe9acc44ed2499fcb)
(pk 9 32 0x1d815b1ce9a0e5191ef5774fb3d900a299b0a76cea5da95696e3357cab85e8f28dd6bd0f8ad54c283b016d65ae70ce49867f1d96589281b905f508d7352e51a885fbb812eebddb63982efc7d0ee054dd72ed93afb14d7423be98535980aba17d452e4a1f55f30ac35859e34fe476db7d3c68ec20f8d23e6f025171a23cbc58a4920b9a7d21731fce67b238b2430b4bc5bedc58c70acf6474086f10233929abbade7b21250669a7b14c9252196139beacb010fe813d18e7b148ac8eb2faaaf31770b31274fe10ccd461e81bc7eb41f1fe073dd817a347eeb2df486a5e8fddb2fc7ebba76e8d03ca197bc5f24b59cb3429a3634e8e7f746fdcc56586bd4dd207bf6e14769c25c33fdfd44f734c5f46b9f0958d3966a5d448e9f8134e0d31652073dd97e05cf9897fe64a5b85e06a396c7eaa28c90c39a33929f7fb1b24dadd9540eef4d4a395f7e67f5a02d02518168e63766147f3d0bde65b1f96e3bcb34a8a0537f9)))
(pk 9 32 0x9f34c88cd6ae79a79cea6322c4134cf997d16f157f9b0a6cb32194eaf91b1cb773bfa5b2cdc45b6b0d45b069073a155da58b65325eb4bb3ecba386b0b2b048239d6d3ed2b2ff29f68fbb4e3cdb393dca4130a2b06e6b154588bbfcdc0f70be9dfee7238c9f6c8fb9c16755919fdc82c333db41af26b1e98d0e1fda6b29dc7afa0fc2e781c5731a94d24de75d519a13e8cae6b2a9b07cec329cceb90b046a7715e706ee02b94a1596f8e33fa301f17e6c860ce188d3d8ac2b4b7fa8b94c7761e93df5097667344d8facd7e6b368746d9d3bb9ebf35a8b4c9e3d76cbd843af4662e8edfdc6da4c6c4fb1e71db5ec71e76d48367dd6f07cf66bc6cc93b6715c26c7da90ae0dbfd66c6fec0a59dc9289f346218cb868575caf4a8d3977d35a111b18f68ceb4e381d89582af68fa7))))))))))
(br 231
(br 123
(br 156
(br 99
(pk 7 26 0x5a56eab4a7c8dba31988df5770af7dfe0d057861e79f6da903ca42b934185e07ed0883aee55798cdd191b119c7f5db0685e54ea8ac2b32db561688cbdab19cd03926ab6d2a0aefddcd5adf3c6f783a330f2c7831e8664fae0682f950ab98433f7287a2187b48560c2ad6da6e88cacdd2507bec6a59bed0653b04d50d5b65f55856835b47)
(br 102
(pk 8 23 0xca68ff329b4dc2ad4b18356f149f7be2bf4e6277d9377c29ce58bb33ed8d60bfc88522d0a73a2c90521a4c5b19988fae14867ea4bb6d756b7c29ce7319cf8aa7ddf8cd2ecfa411f36ba6b8fc626c98561e970b35f699df57e7d86ba406a3cd11ccdae94fb693614bee30d525c7450facc1a1d41853b5366b08e57fc56b60ae749b7db422565ebcccd78e238957f96c2b2cfb69f920a91e6916d228bc3d0ce9d7ab)
(pk 9 34 0xdfb50e62bf3de697bed6675331129c4d54dc586dd06bc0475b556a498d4d473cf6dd113a99f7a52d58cd508e9a22d4aeeb308ca5354a92015ca5b31e0894ac6ef3ca731aa37beceaaf5372d0479e4bb5de6231587d35ef11a2d2d8574b1744a4b16bed46f06e6a8a5ba9718e2eb053bb9e15cc65b59e7449adacd7aae856de7115a6c6b4e926530ac74148e8f95e2bef5dc4e83073ebbc334ee11fa1a9f7ed5d71b0a4c595d6e70ccb76096d6607cffe068ce9a47fb0a5356673cdfeb6b0c564b8fc2f5f91db5873b98d127f6bc55d73ec53f70f6f9919fed5a32ef6d07a7755b8d86e798dea8555e222d0ae7497788e66078f45ace3a07caacc44d64fe19187b9dc31c76b5fe4b8448e1e1f4bdae9bf47149154b69ab7cee7dd742f0aebab417958e76a15e759bfeac9f248fc472b0f2366b76cb6df6709dde4782678316dafb479f7854ac460aed61f4d41b392e7b4d61ae5b6ad2e9)))
(br 165
(pk 8 31 0xf307bd4981fcc96bb85eff10c1e1d03c535849c687cc345513f9ac375cb7024f4d6921f0beba1e9461b8a39f04845894bbbd72320fc1ba3d71c6242e1ff31d5293fea1ea581de72f03adc4b87f5c5e0bc4bbba0e4fe831b57faef3d826681a2f15d53f92cfc51835e627388a62187db6c1e1d0b8371fb8cb7290f4c6621706e178fdf4b74fd7914259a058956abc530e87499c68a53e562887fe8a59bb6daeee338d202e113afc1d3e17bceac71fd2318c3ffae1ab54465f496292d0ac4a6318512b92dcd38d7996b142b5ba7c46c8d5626bff18a414caebce379966d6930d18517e70ad3389fa0d3f3efcc4698ce64ae7a8837afcf3af35329559478c9fe8d867f3cebaa6e51a5e5bf6c17ed)
(br 102
(br 209
(pk 7 24 0xf327498a941aed7a2a1e8e62ba4b4c40e99b0a4592e25b423f4122314f30d0f75c56e6ef33216866c91cd77322cb3f45bef9cb142d4bfb09c51ddb5d07c61527d92c9cac3f918c84b6916b909d1c5cdf697daf15bdb57be8a95ca296e8331b4b8ccf068c2efe7)
(br 66
(pk 8 30 0xfc63f6ccc67cd06bb3f9772e1739cf89ccf6742d233b61c2bd19acfa638a45df3493ed3f52f31b9eeabeddb16b7d4645e56d27eac2d31b689d26f514baa7f76d574dceda6f0deed4bd5be730fcc93fc6fb16fca4a6b747646933af22a7dbeea86f2bce348b7d0fb3707aba0ffe9911b69262e0918b0cf8dd535b3ae51f44bd62bed85390a1ea9dea4a2da2c4e1ee924f7f5c2dd788a2bedead23d3cca5d53183b56e33fe738c9d9c74a5eb2ad0904c51936ad99d5ab2325b7fe571c42dce5485a96972b0443f9df78e6944e07a2c1aaf1534efecff31a16cec54c9d6e158b856b62e8fb1583f48394e61537b5d153eedef8b66429cccb87e0e637f8b4ab8ab52bb1c39b8bed2da138b84b98ee29d878535dd785b0d9dc77e90ba53347)
(br 235
(pk 7 20 0xad7839f946318af614ffed2f6f927ae8a6757afc3adaab11aef3713e97644b09cfcf41fe766ed4d06128ad2d73ffecb7666f83428dafcdb45341adc0d333cc9376389e87c54ab6255fee836d66e66e1a79d7f18644e579faec5506db5d2de271737da515deaf2b3f7138c929b685037bcaa539f7176e3667dd69165c711747)
(br 248
(pk 9 26 0x31adf3405d74f51c245446b1b14abd267e3f91d6ff36b8ac5b0f401b1e0318e00856b7990ac62c277b782cb79b92bbfc4ba9d1b8360b19495cbd453d7afdb5ffde500b0187f2e4be36621707a857dabc1be107e55b4971585bfc9762354365bc5df6fb92e23871382cfb5546ebf7a8ff6f67578713d63756833111c7b76936b8ac4779cbe0aebd564700ac766388b71983ede38b18e3f6138b96f014b17ead715f8507fb7e6e0f8acb7aacf5fbb1bb377b6abc53863f79c67a802fb9d84eb6f0a949d92eb09809aa59938839fce9793b45b78b0ad9bd742daf055c58c275b06c0bf6d85277aef0a96b7b1b59a4ce2836f98b695e62dac2d74a3248724a5fbc3fcb9aa179f3ced19347a7f097f98b4bea4eb9e69706d2c4b7785cfbbfd668e23849892a5eb7b5dfe4e38a052b1530395b5c8fea57a6ad88b1aae213ad82e809f7262b2bc2c5b120158c120b4ed6f7abbc49e365219d788d3d4ba158a84b1824ff2e0705ccd1c13142b495b3fd1a599287fe32ba7f2e322c3242ed7ad)
(br 79
(pk 7 18 0x171fe681eef1279f196fad07c1fb64dce06d59df264bc26ec0ec4ef3bf4958e20bfb2ba8afa471f9f4769bbf94ee11c49d6f5c8389afeabf52ac8bbc014492f0b11dccdf2911cb68b6311d6f3c688e35637fbbc2be322d69a65cb4b2330573e3511c575d0cd854b38c961d4996e9f45d7)
(pk 9 31 0x33ee38b0525fe53849f75f9575c88f2e6a99ebabb09c2ecc7118b1f79d8b706c16ae8e3df344ed1e0089d95598361a8053982c258c4ee5cc90298c1acd59ad855b577ae0f94e836d07aec1b22d9f467d85a97a68a49d3b0ba7cfb93bef2b12c8e0da7739accb6631592f5a3193973dfc206a4af446da0ebb2dede12cedcba6bfc24885bb1b415c4224a9372f59f419573589dfebf14e1eda25235d95b560b67db44355aecff9d4511c6b4ab70c289db7b69a23439f49fd2963e87f533a9dc9dd280a1f91f940e713ea5fd82919be88cfcb7920f8be6e49aaf5c39b388ccde7d34245a7ed779b543f23ad81193f0a66f5a2d57aeccdeba4fadcc6f5c3f4ba4d37bccb75748db78974edfea73171ccf4d5fbd4fb9aa1687f34248a296cac492a732c5faa5f06c6a9114e028a762e1599ea2e1589d6cb782eb6d7455591d72e106ca71a8028963068c2b6776d3ee8d5d4193464eefe3))))))
(br 174
(br 114
(pk 6 15 0x23cd2a9b9d1466bf3a81d9fef5681f5649bb1ecac41bbcaa2cc45bda08e722d6f093d87)
(pk 9 26 0x13b559ddbb22d48bbb15138fdba005b5ef1209ce864b408cdf9fec3bc4abd9d7db5c029f716914b3389c353ec2ddfa42ec0522459df3798e192ce486951599078a9914ec36a978f5c65bc44ba007f62d6de3d00ae37db75f51616935192dda5247b6ae315e7701348b73307335ce2e91615b791a15fd49aade6701c0291ef0895bed24239d11b6727603b526f4b0668a0def13ee857751dfbac37559d5bc0b33345dd98ea7f5a33af5ef56a48ac459a7becc96599dfe35ea59dd9bcce2b9df35c459d68a44e2b6016365b8b525ea0cc496ecee39f72a28b1c7a0f3acd42ba588d248fd341e0e59dd058acc89afd54cfb9d2699de3eabd8fb02e7ec988f586d73a8ba458533411fb765f62e91659153f03993ceadae62adfa095e6ac828d324d333156c50a9d45a2b0d47afa717556a323360122d87ba578d79bc6a38954be796a7989d6425eaeab9ed4843677986a4abc27b7950cb8e29ed3446dab6150f6713f3b7673798d3b725ae3de918adf86579ed25f5afea546ba9669bc46b8c256f6bcd038ccb3b2b5dd0ccfb9c0df35b7f))
(br 192
(br 66
(pk 9 26 0xbd205920aac2c06a76a417890704f1aad6f394f85c9787888a14a9e10885c971bdd3b06f79e60e976fa4ddefdc6a4ba4c65def56910c355eafc636f02f93872d9ac1ae107a0ecc09454ee15138eb957be65583f49179e074a79968e353e5211df5180fe60f4fb7d9ebc2a9cfeb19c578aee835798e7078720d8a9dccfa4b633a265c33672704b4a29cf0c9db3a754a59b3a97234ef49f099bafc4eaf7db7427f50b9922f3c1c9260144baa3d45690ba5fde0699b26196c8c8af34bcb617b52ce9d88c53be7e117a93ae10fc39fbf79c4d507378b4bab661157aac3f9c67cbc1aad85866b2f9d5972b369897a63760f49254be6a9146a77a9dc22ace88ac6fb5b92564c9beb6272cd1465f72e4bb8eac2df1f54abd239eef4a122d994997e97af5df64faeaa4c1c9732555e4949fa92fe933d7)
(br 57
(pk 7 19 0x78de78973a9dc93692a61fd05711cd433df0cfbd5f562249e0bea6a0e9773c56af636ceb9a29cf1f4e456c31299f79cf8a4dab3865dd4d2c6674c7d5348b4cde69d466630b79e73e293b095fcf3d1d4c644259b566afa9f4669a649760be9ea64399a872d2c139e744de675c2a9633a89)
(pk 9 24 0x693ec9dcf56f34b99dfd5ae9e694d38613be9601139b9c73e4d7d4e0266618cdd4095b61bd4eac668d2ac53e15b5ea0edf2348a9795fbe1b821f7d9193ccf333e789ddbe0fc3089eabc1d9c552ab2b2ecc32b3cf7c5e2da5dba154aea8cb3a59e7937d49bf7cabe8cabd25be5f0572bfe9e8bbf3dd4fb0657b4b1eb855297927be236f36013f316d491533088e88d6e98c93825b8ebf8b09d76836d97f7824eb2e4ec952ec115227e10aa52e3d0aa4669407e7fab49dec357b8089c1ee14998dd4759bf5ccecdcceab3d6bbc2a6f4573cd2273a4bc2349d21219d9978cde0888d2577de77f9b8d2ffd08d67628933fcef535c5523d4bec611a2e77acd2fcfae866b212d2f0a7537d8cfb8ae11257aa2b9edd3bdbe46dd4cde5c73c5d8cbc739585666f2e643257efa769711a815b580d864bc937ce6c34b8d46231bdb6b7c56548c6339cc15998c521d1fb5f84e10b96159938bcc7)))
(br 210
(pk 9 26 0x73c2a55be8c731a585dc675331d44af149ad68eae6af067ea1a9ccea5a39e66f5290cceaaddf3d55e77a3cd0cb55a40fede0df7b57546acd8d9053bc96e32dd8d847a42f9a873edfe35cdf6f570815d36f78d0c59c5f67539836472de662b951b8661eeb80896ef709d42bb9eb349aec1ce6c34534ebe7528333526bdece890c73d9744b8454e1aab5c22ebbc65720d9e2cbb0eb9171c2e1f0d5664ed6d72619d463236f0b6667cb7dd8449d8895619f8b7e6115998e1119e1277de7786c97ad1ab8a44bf729dde5b56a5dc403574717786a0d800c5e76977d93b322eb3ae7ab5b41e8e6bb7cd61f98d0e095e48bc2e4779aedab833eb3b05c9ce19bcb7ba9c24411632dd99c25bce8399fb1a4af502a764b12bb884ae7dd98886b2ead6a866719351a93b70a0d5c9c49dd8bef7eed5c8296f18b3993b634d52d8b7667dfab39fcf1b9d276d3c273c8bdd4ba5b5)
(pk 8 27 0xb7a9cda15538f17353ab5c46a5f6766f22415a91537325ee4b35b70825b796c6f71e2c6a3c691122529de35c2121b01e44ba14e445c4bc625f538687e0d83d662a1ab521388c908d694eb95bd8052e3d4c714692ead9dce796f0348f7b84354b7e14e4e6b57a5f6a456e12d9cdc6636d0d572b780608cb8656dc273c6bf6006fdd5a4145d418361468f1697d249413ba3f31ac596dc46030d81c5644d6da5383e4e110f6a44afb7333a24f592138036312cee35a49e2c64b609e116c6a0d52e320db79c207912ef1cde2c648142e459743e1fd99c5ab978fd8c692b775456dd09c8968c454e23411538e3679d0a8ff84221912585ae1a916b469606954445525759966e2e15b1c433675a3edbd68df6e304910d4e32ed5)))))))
(br 127
(br 139
(br 125
(pk 5 19 0xb758a651a5ec1250a4378f73ebf27c164306e9b26ddbb63d1cb6b8e33)
(br 89
(pk 7 29 0x9f922a2de77284fc69daec57441cf61513aedf555378e5cf16fa623de8375ddab9449f5eb57388a93d955776b6e83aeffc1f97924b62da58399bee8bdb30b1afec4bd5d1ed35bc0e4fdf9af6ec3b25757e556517b7e660f1a27a25f3e1c63da7768469a2e399e4773c72eb14c1d762a5c6fa33d6e2abb83719a5e6154647c5)
(pk 9 25 0x34884293d74dcc69cf9e977f42f22aa66992a7773e5e69eb78515e327dc78269b22a9f7499056e34933c8b0fbaafa2a0e3ac33192c8473c1ed843c6667f1c73efa0bec91dd18a6331499eb71f50974ed8c6d273199fd9d9f7d2521ce4fb9e9aa8bb6d29793e3ee85b75bcf6f5754ba924b10b18e7c639e087b9f0731b9496a2b72cc534f745bdcd28e373fa479980dd8c66fa42ebce440af4af739c6aafa9b26e28cd65ba15a11ad6e0fb8c1dd654f315f1ceb0715da7290dd8fec1517d0eaeeba71f4669471cd8d390e4e2568e5db56b5d91ac1caa84ad36bb8a4a310cbc1b82b2767e333c538eba0bf683971e7eb3f99ccced9ad14e2458e51cebfa28c8eda272a82c563d4bc524b69baa7f198e53fca253f8e4cf3e138f8559eae8cf13f5b691f4863755cf6942b2db88b7134cc9b4ccb2d3862aeb2cb4c5064e33eb77d06e71e7178a10e478ffb)))
(br 163
(pk 9 32 0x23b6f4c3b275c6537fa845a54d3528997aabaea9b6de79d34ce2dc13ecc10be71466a130544add50e74dbaca478ca7aad06ef57d289c99e6b2ae6ff99f4c9b6e9bb055dbc47098edf8a568ad9d72b7a2a9bb1b6ea6af52b59fea51b6dca2b0ed6f79e72a384d538acd2fa28bfe4f944948f29979beca47f46390ed82aeb976869efbe877e6ffbb9f497d179995d55dc72ef1934fd596c130738bc1d9c2953455fec1c328a692a5843b6d6aeabe8c62d7dd1abb8377ab7449fe1cc90b45d361279edb4bd86dd257f147eb74fef5471e62bce67728adc85202cb22dc7599467fa2e78574db6d2f0bc7212c1256191c7abc6bcda059385338bf71c95735ba30059f27f3969befe754ac2d28aaba39a138cdf93b11b128e798ad34a9cb9623b982961a88597fe697be9ff63ab4fe398e446e177a71b5394b5967882d9f044b65ee0247fd66e392398e3f79f30e5eef30ccb6a4bc4e2a530f1bf59b3710cd30d1c219c8fff6cb0e68e9884fb9b962df8b56fda804b39a9221b6ddcf30b9fc2456ad156d5dcab9ad4ddf8b06d7a618adf61d99673ef2c16fda5e8ebf17d9)
(br 99
(br 143
(pk 8 20 0x1861991cc3737d31dd53f80b31d94276d2d4d11b73cfece9da482bedb2846e29925e5a15a4cd30d09cf7799e9847d3fb0cc78b48b5f49d29194ef473aad32e90a5f3e8af50ede35f45a9dcc8b7378b47e793e29f0a4bc5de02fb0fc8e8d85214be2ca7236fb73671de8e2b47b3b0d5a12ea927f4ca46cfee034ded48f23cad3ef335afd348eeb02d4fc21955a06fac71472d1eaf5b497ab5357a6b4206e7c4e9a572b2b466289be6a5d1)
(br 116
(pk 7 18 0x1585702ffd6f110ae68292b1fbd925fcc324bfb6c99359465ce471242c8e5b14c9c6de7d68da924e1093bb7cf2df5a9d9cfdf37e4c476533724b2cd2b738d4fb7111f34860e7129d1ebf470a73a9b99c5e2267f31384e321bc17c8f2f037da4bc93caca54e50867ef3451383a3c3f47cb)
(pk 9 24 0x1c46b1d074aceb9239fc06b42b0eb7464137abf49778a64316c164b6fa48e4e34412664f948128e14cfe93765e6dce20e9aa774de7b7a98224dbafcf6f57011fbf93e3fc30acdd0e8e38a4998564747ad19486b9f1ca5e2936e84b7449f6a4541c1bb391ca63751f2ccb11ca824cbded3a69f15b808551dad3b14d7e391ecb612dba59f79466ef4923607bb93f9632ec588d6dc27742b7293be94bdf4a7379a0902b0dfa39b26da24d6b842af861658bf53f77aba39d81692e15cacd775b28bf83f4756b89b48fa61384f2f25f6e96d1c0f9dd6f315537a30bc21ed2a10dc73f9e166c9839b507491c5fcfbbbc6ae1b693f1e0b12cfbb0e6e5fd884f60ae6fef127d6dae625eebda79ef94c13fe3db59d6ab88f6b037939a38ef3389577471e16154adfead495009d1c9b52715eb94533f2fd9e15e70d37f3e9aeb4bc8ed4c54ae41b521540200c9368cbf7333c9beb4e24e2b5ad1e5389d95dde67b570a7b4a9de126371ec35992df6dbbc2a3778d34dbbcf3572a1fb8eb3538068c4b0c2c778cd1473bae7b959d24fefbfe3f9dbdd4edd6159a730967651366f194a8842c639fc3d12cf44391)))
(pk 8 24 0x2b3ac587cc8acc279afa321db37450fc377d9fd962a537088c73f7f8760b6599485beed997e60de512b0b78cb177b9db47ddb9611c4fd969bc8b192518e65755a67f4bcaa8e13856c39a9671cebfa4af306f28d2f1e8e48f5e692fc96ad0d5fbf787a5487fa9799b5d66fb68ce992476edf96c169215cdffb30a9784e447c11bf25bed082dcfc99a77bae766d5eaa9d61394ceb422e16f6afebc1d778f99c9854bd95cf69ab1c2fb6b8e4d179305c948d9ed827f2ddbe0ba3b88399aaf34fdb95ba4a238867f72b74942f4e96e4d9311337da0ddf4a87e0bf5e7476f886fb76c9675a51e75e218374bcfc47270e55f9d35c609f38f82dba1536993a104f9cb9df927991d1b0fc35bd3cc864c7dce3975956d0e238fd1eae89de655cb33))))
(br 135
(br 103
(br 139
(pk 8 29 0x16c5b35dc75e3f6d4d141b5bdd1acc56cf27d1f9b911515bcdd1b535752f8a693728259e0d85f16c7d3b29cc4a292154be996737927fc1f9dc22fb83f36319753b25fdf58cf47b5c56aa36d913ccf30ff5fd8c4acfb8ae54787165ea757553bb04fe0de614c7ada51577198f4342a07c35c75e86a6023347e6e0f021db1cd11e8afedae620141bf918c62f28f68d06f6dfed082f06a3de69b453ae0d3e817921fa3ac1c67cf99bfd41d98e2545a86839d73e6781fe9f60d61023ca7b636d2337552f2463f580dc271a0124bec78e20b1598dfaff893d631fae398d859d7062b7dc836b82bed9aa9fa259e9fd81a0eeb41ae48d0f8b76c1a279275b1397ea7641871885b5c7ced83be89d0667d0a7d7f8c60526de31bfbf243a7)
(br 155
(pk 8 26 0x6b0a06bb7d6034390e7e0d8b572751c7ad7bfe3ecafd2a95d7db3034c6551131c3af4ccdcf171bb6eff355f44e1f71ceb5a4f87fd60b2dc786fd98a272c6ce995cb9bac9d65a59757f0a84e1a839637f989539b7dfc3f650e6baa6e32c549ab5728d8b54fbfe92ee46d7898af41c3165e3a4828377d34f47e4cdc7f6ffd8dbd69fcead3fad231c9af928a3cc6935b2a872c407fb0b03765d72ee55d510c9645ff9c4ea9f7590547af4e62987d26d2df569a6c62771c76759d5319d6d43f1f038667fbe4959fb6094de8927f4ff62577c8c748caade50360bfc85e9c450abf7b69722e396b6f06f3eb10fc9de5a45ad72d89)
(pk 9 33 0x5379b2ba008344e8121554bfda710caa1ad852a82c71f94fc6149c17c485668caaed9fb53598f15dd72810fa4a29c91b395087675d373acabe68f0e758a6b6758fccacf3b61bceb1705f13cf853637bec2cae2906f0ed4dd552274f9ac2f99f963ace4537eb1c874fd8e093ed9c8a4cbd28f0f87e2fb94853e661d85cd60de9d3cf5c3f8f8ca7e812b79155247d123d168120d2bdb395d4386517c75ad1d90395c1bc17f5c56876dce5222bf65b24acec707d55390e9d07e1d968a551533d7729811b53aa49fd14fcb6eb2b790724eedb7d1579139571bc71b3e07623fe7379acd44ed95b955a651ebdb92569967cfba73ac390906a7f370ae9b9274e64fe058b76575248729f11a32f54b6f77159ffede424d8e55c747857cceabdd76b056227e929dd352a64b40876ad754ea5bbec0f77451687fca7f1e837b5c6bf2fa2946c2982ff6c1a097906b2b8a445dbeb2072c7e0b1db6b4e8bd94d936390a7c80f788fcea5b4fbd7fc22b9298edde3a41f1d857a745398feb9930ffd654ff17c9f0e4a4ccd3c80ced9fc647fd7636b7856396bb468f4662a9f295d158c8aea69b947635f96510995db45728b93b1a73f7179159fc544b1)))
(br 109
(br 99
(pk 8 30 0x1cf34b98e42b1dbcbac5b9f9f727df70ce7eddfe39d9873e7dcc72f2eb0ef8ce7bfca775becd42bae07eeae16bbcbda5e01438fcf622d2ad7571bc9a4e7c702c5d51a0def0a9dc162bb41df45a33791c817c673e5e05e9a774d4c71741131da78634b9bfc5d69fa9a7d711c2e15d746c23875c94e0dbadc6f20b7102c1fb711ecfbc6bf7c9056b70ed6cb52b556c3737fb4cbbb4de586e346dc05cf60fd9fbb847e071fb87fccae791e678b96c0e1a7785c1b5b96718556adbd6ae47377a395b56b79a6ca3379a21cd3ff5ea4183c56eb0a62b2ba40ae95be993f44e55e3cf05d5327ce737aee39fd924b7159c89f7985dc85d34df2f05c8e731caf13316e97f934e5993adb402a62d2f05aeeff1f83c5334e49b6ac8d88a1)
(br 91
(pk 8 33 0x1f5a72a44f64141bb5379ad185f07cf7c3ca0d8490a5e0b495bdc61d80c1a06e379ca51b16905f170fcd30239cb02c7b925b20676fb1ec360d262eac2b5a409111bc8ebfda71c2e47f240beb94b639790f8fcc77c9217c530731eb157d6bf38e1b91c166ab6e17b300fd6656598acc7e17d3337fa3aefa7737d5df23911eb5da3f15114ba51ab330c37811bf6af338ec74e192db6a38e6cb22c64caaba2599e61bb797c66e1d96976d59a8967d617ab4c416920d08ed2a321b7c753930a12e37983)
(br 139
(pk 7 22 0x66f6a73b5d29b1cfd5fefb04cde61eddcf352134423a2dd47bf222cf7cbf4471461ebbb8d7e6b6d113142799a6498b8ea6ed7210c7f67cb3473ef93efd88e98e6f39785be9c123c3780ff424b662a30236fa6632f51c1cfa5b1254d02699f11a7d40e18b7cf03fa81eee23a6d09f7c9e72f327d35c38f7e6e8cb7174c691cf5fb06f1139)
(pk 9 30 0x145d67bf222ef39b9e2343b5a8ef05fd38ff824a677848fafc7dfdc1b65b6e7b14c3b47249dfe74cfbb447c13484b687c7e0e31a3958477939849e8372dc3b5dc3781c1bf193e31bef9df1e5de2e470edff0240b29a497f0cca319f6df2183783b8e49324917f23888f782f5dd866554c0e9765893c853a2320e132031a76b0c76194277978b0c24396c475d8ab4bd0bc1a299a47ca9d417088eb020fb418f7fd675fd1a75988b68761da55d7fb0d828e3afe91ce232bd4201c7dd5442f05ba379b6b04a96a11a2420ded771bbd24dbe1a5e9f07f49010fc2c0de77159b72898fbe513aa4a775186ac6edbc09b41ffcd3821e16b49b7ea74ff0bb5d4588117f5d5fe1c1bcb71e8ba9dd3ebf608cb7c9d316bddc1ebab2f2995c6dfbae715683e552ed1a73480cfbca978b412fde7e46e541bc7db5d6bf47609a6433af7c1fe393f9615e3038d1473fcaadeda15ad71fd1ae68c3f5decd727d12f2eb06f3ceb82cbbc906a5e218730da65383))))
(br 117
(pk 8 26 0x7ef110f7a4ac74ed72c6f2a9c4bf1f0683f06bd690a1fcd02bd3cfc98b696ccc24297e627aea9d5b74793a5bbc958c3795e9986e3fbecd2815132e9deae8caa0d0ec5f2fc3e62f2da2b2988f0be730f9c5e61d95c7ae8dae9f58e4e9ac7e63f407be62b32989fc1fcbac7e8f14ddeb5bc5c713837728781c9f8713b5d3ed30638d079caf50bfccb730abb9eacaad41907e45f9cbc9096d1e620dca333189590669624393)
(br 113
(pk 9 27 0x54d3ef0cd97a9868b03dece7adc84b35a73c8d3ff94789d96e5399ea10879de46f10f45e3ff29ca555a69198313583f23fb4efc39adc3d07b8d377ace17788af5a68f69fe8b6fa645bd116fe6c978b8ef368d4d57eb207ddc3e22830cf298516c372364ccb22c240fa202e4eca0c1ba05947977886b46e38f7d6bdb246c8b0f83ec4f3bc4c2ab51e2739b2dcb3e1edf7e5789e58f185485fe6331a2d89c44d56dcaae5a2124b1cc4fea213d4f439a4379a4a433cf79e07755dcd3816b7277fe0d3a88d33c270e2dfa7730a8e373d33af0854fba8507a239fa9d5ddb208d922df6e7bd545cac6cea633eeb7b6eca398a8578cca9f34a2c375b9953b916a2aeb46bc6a6f30a9f7288b0dca709166b6978a53ee66942bbb9efb25baa64d37af934c52391f09c2ab6dbbf9ea4f9981ab)
(br 155
(pk 0 0 0x0)
(br 101
(pk 8 25 0x388eb1f33081272d6a68f06f5a34d8fcad4bfd0ccf5cf1cbfd82e37104bfd5a8b3d74fcc025c51c72e32d3cd856088f025484747b04b4373cf6d83345f909f8e1c9725cce7cdabf32bd03b1073a6e46c65ba921a82d028f4bc38a47ee39c6a7c7adae35ed9128d275ebe6ad14ceb0e925b089d6243d366219fe7c7799311c3e879ac2fb48a4729f28d1fccbb9c69387ac2a6c9f4df6c660a35dcd6d1a3df30fc60728c89888f9fdabd1f5163d3878c67e47dfd03ccaee1ee94f8379a76d8a4273929cdb647813699823458d17891febcaee336935e9c9f79bcf180fd28f08c0bc91f065eac3317)
(pk 8 29 0x787caf927f6ae2d3468203480cd6b46ae85ed1abc41a8f1fb3723855e41e3f0ee3807b25a4e176b40aaca387cb5d1aba5b4fad185e3f71c64c794197aa7f694bf28a6f24fb11ac86315b03b3bd94ba5b4ed5a12713dbcacdb7b225944baff4713fa4c9583e1925da72aad0facc7171d1e0b1f8be3776c90ebf0356caa5a3626d9f1899b871529f270abb749981e1276e7b0f4ec96bd198862b326347bb31127c51e94bddb152bd38ec2bcaee69ccc4ef690cd27a3a83c3793f7891f666b15cb8c28e5db4d18ac5438542a1d1cb35b38e5996d1c36ac0f58e0dda4c29b5a4f73e32710f978f946ea217d7e333117015e3dd331383c8e1d8fcb61f6974617cb)))))))
(br 125
(br 139
(br 108
(pk 8 21 0x35cf5f4fe79e78a89b15cd8136eeab5259348d9a5b83db456f361bac45639abfaae445dae9051ebbc95310c569f9ab5539723fcde138e07d766ef3a2eb15b4fda770ae3d3ecf967a6b534dd4c6e049df9276fe59f0ade691eb852f381c52fa978e5e53ec338d6be7454d3e6961947eb3845d19a05fdb4cc3d39503aeeceab4ffc73ef3cb9f273cf40b6dd80463c69b33e36815a8a8f56f7197134f42ba8b38fee36ecce51b5674b761beb6e7573)
(pk 9 34 0xfa246e565c456aae85e29d2bb3ee7310aba33151a9b9850e345c2c35fa7608b8d998f5a5e0f1671fca397d25614a5e6a3fd6d9dec5b28e94b33b4fa9b71ed1e538492dfe2de759bfab4cabb5dc6266f522f5c79e76d49bec338f15b5cc99cc28a5c719b5de6979467c727b632edd42b05872ba53afcd64b070380a42e8b8d9954837b8c56d728c2a971d6d3b01a3933eeae3933ddaee33329d668ebe54b93b7f4bc727b0719097a872029eb3e05cd288cb1937e9d56abbb0f4cd4df415dabad86e0aefada7a24ccaece6679ad3578aee0dcf63d3a83bd79e58ef359b571eb0cea9307159447f9722dc5ea38a762b19cd03bd93fa6017c8e20d5fa3c1e2a790b1a5b4b69db6ee7953d856de7d35a377135c3cc6ce3c7970c82c860afd014f24bc72552c7d4bc72f2c5b57e6b3c9110dc7bd25c9de71c92d7e29cd9a4ac9b1c65cf428b8878cb3d98559dc759af61078ae69c053e33bb0a9c762dad7158f43ab60401b1ee7a402b952f25bb63940bc862b7e95db4c724b4d4ea7f00b2eeb07c1))
(br 91
(pk 8 33 0x5e8173bdf77b6eb35bd9bb2bb84ab81b9d2f07479ee4d3462fa9787bac972d953af04cf44695d1efa5abf96d4493ce2ae2f4de399c1c1e4eb7dd69abf1ff373f054fc1edae3afd788f463bef33e670fef5352f188707b04723d79713ac7f5a312991c7f19f5f7eec0e0d7d77bedaeff388a60f792ef7d82e323bad3fe60e2fabc5779c1d8b6c087ed1a5eb118fd6d06e1791d35d6f28117)
(pk 9 27 0x24cbbeba52d77ce6cdc8ead5e254ce22d3a84a8a7c7a2f41a6db2a7bd7189fadd1e9a5e256cdc06adeeebf68d168c7c85bb15e9c693a07958b57ed1aa28f54cdf15f9c9ab4e29fd2e33949b512b479f4c57e5ccd68d32c99e78d9632ad175d856dae3b2d7a55cbb2ae53478355abb8fcb6622a0efb02659eab1ce21592778bf834bc4f5d7d276ee4d7fa753eae7c85130a0d0771bd185f53ac09f5c7a640a8b4ce6753f8a594bd799f6265d680397b8372e92b520769dc9725340a4fad9d60e78902cae4ebad3445b6fef2ade8f06950adade676c6783ad5a6a5705816810ac5d7af37aa5c1bb5c52732e85d71a2bb44969f159883779876b546c178525d2d0636ae13d9cba6c7be0b6d5d440a6361dbe5d37d29ece35feff76150552cd5cab5de61526178ffae17ca21662df0aba6feb7e7c93253103cd8942d47c934d79fe3854a66b83ddc1e7)))
(br 117
(br 103
(pk 9 27 0x5a8d629f3359af45610f98de83462fe55c4e2c2bb8bd754980863e30e5fc8b4debbbb6d39d49bf3726fad0ee05d6075e8ad021d9f8737fd240bebcc561399d74353ccf329b944ecaee8d639accdc5f1c42f6215bde1a710e592ee56b2bbccd727131253de9c81bb2c8ef2cf30faf74e3339909d5f6b23c48a56f3077ee22271e7de7e19bb7761fb5835bb9f75d0355595a42c225a8815acc776c535a1d9b6d5416658f0522266b20ebb30aad3bcc40dcb05a3ef47f2b36dd370ad943b933eda57880bd26383ed69f574caf3758adb6fcb6e0bc710b3586acb4ecababa188bef5d68f059b8f591490e5b24f8e0ba4f3e073d64eb937dc87f0e7115c79bbb6e715bcfbb8e6dbd72b4396f8f49f7a296f13a4dd9c6f29f3ef5c9fe3a3d94bd4507ce26a68a56deade719f06f9b977e50ff7ba497ed89fbd0de09f4e3b2b438cbd60b3f83)
(br 99
(pk 9 27 0x17aad4d5cabdcb6bb6e0b76d6642623d0e17a3c4eeb4bc457e2b0a6ef419ea71c8b1e55c8836f4b78065bc563b06cbd7b27c7aea8cc0b0f7e071ed6853db856b6456243b4477116d3eaa36c55ea0dac159db814fa5ee8d6640aa937f8d4d25ff669b125e9d5848ac045687b2f3f9cc818b37a6fd25e650a6ef222b5f9ad34e21605a4b6c1855f5eee4d6be589f42ef15b84e683470172fa3762ee3285aa87542531e27315980b2c430d4b771a496db6c7e1fbeafd2f8be604340c91fbccc6290397a4da49072aed71383c2d456671076565536b179f93683c2f41989535cbd460210a042ade5b7797b3b36bd9671e2de4b84e38343c08526f924049a342548b7bb885f60ff33683c6bae4debbacfac3c52f2ae8f66eb1d6692db83c2df5f4bcd7e1da9c2b79577d735f490876edcbc59e63d0de01b9975d6ebfa6e79af57e733129862b72b4d0ccd7bb97fe6f1a65f231cb93)
(br 169
(pk 2 1 0x1ebf)
(br 159
(pk 8 33 0x2f5e6d7ad2a99a767b3889cab9ac2f91b91ca672871ea696cc41e25314ec8ead389d5069a0efe6db9f13b7656993284a663f2d98a4d1507ea19628668e0f30ad7728a4534989d766b76d3e17a0211dc56f34f5a5b49a4bec0f62bb32d101c342bb94aa0d85e073f69895ecab9acb5b79f713a7c52d4994c4bdbb0ce4cb60187e161991cd73d5da7ddb0ecb7020783a0d769f0bcb64a1b8929d9ec16391eaf7cc1d07c60723ed)
(pk 9 32 0xbf29236bceb81eea0ffa8355d196681e8e1796c7eeb31333cd127c8e0f148f23adc790dcda1c8e17a2bac7e5b219e44e0fc631bbc922d7ad4d2f1f06eaeb52fa55d63a76ad14fc83e1e0d39bac7ee3b696e8f07d1f49765dfd550fda48e7adda8b5c18bd6db421e3529ecc4ca227fd775894aa0d31995f7e60f2f478d13ace7eb8573f9953531bb7061490cd330c71cba31b4cc7295b707946a27a61b6992f5b6d63cbc26be67f16b07aea205e98f11499837a9b9ccf331978a37ded8cad74241cdf52f4788f4aba8abae3a3c3b76c5307937a8c1a5ee8c3c7cd6e0f4ccb71c9467d0dcdbf29af2f746e3a8837f90c5b45e790d0cd071e2378b77931eb3aefc2df5c3341bac1be4d7bfae84ed8b84475c2b86a0ddc720e3ef43366e5b8897e735743cd3bb83568ddb60794c538596df7cf4c9823c54f96e51a5c16219ea1b813858f9afc9f6b43355229ad2031c9fc1b89d1e6dc3cf217a479d25327e8c1995e63d71)))))
(br 113
(br 99
(br 151
(pk 8 22 0x26ab70bbbfd2d803731cc63ba91e9d13798694ca1d85c6e14f281d0bec0b4ef9c3aade5e7d324efa4fafe06888e7663d80525d39de5d1eeec41f7fa9a72a3d8ea4bde8f15e101f853a7788a5f5f80515385539b6d079cf56518b0dba5b16ecca70a96dd6fb29d3a643bb52eeb78a80d2ab31119bdb9e5b3681dba54c8b79c2eb281dba67aded5dbedcfe32ad5dbcc0dc8d1c83957868c3b6192f6520fbc61bbdc69ec2c71ac359bbd06242dc25bae7914d485a906876fb1ef4ebf0e4ced3d455c239101eb5cbbf4e982af7adcfb32cec30efc85575c1afcb63c5a414fdbd9a398f10e76aeab4c1c956ee7b94e7cd16f2f2ffc99485774417ccfcb)
(br 102
(pk 7 22 0x154d334dcdc797affbdead4b6e5b22c7ed07b6a235667ddb70ec356e509dad34f264ebb1c8bf4559e39c7a9de976b6efa77e7094e6ece36b2f56f90a070f1f67d1439ab4ee5b98d3e894d07c18ab274d07bbc15bd41bcdc20f59adeef73d2cb)
(br 139
(pk 8 24 0xea8276df68676a69eb02d883adcd3d1bec0d756d2ab3217daf15f98baa156db5f87799a7ad76ad731d69d8543adffc2a731ccbabb5681b2473fb7f03d730e2538f74b6622d5ee763c56e014e7d6aecc71ffb4cb0616f1e35876792f13f927de452eb33c1d2f66e5ae93268d310ce0c9ac0bce73adb711a331ca76dd409557ae30589c67875dcd2f4669f361568721d2f33f58f461e9cca750766e0dc85f633b47ee55f736edc0e7506f217dacd356dd9c5d1961bac1ba6cde2685f918d69d9b909f759a0dd6f29a0dc48d3a71e96b9ba5e69decca073269c4f214553d99d765bb0ef57ee78e365e677dd35b7e3d3)
(br 193
(pk 6 29 0xf6b7b3bfcce85f4959cf51e2ee24cb9baf4fe292ef3eaa1edfac702ca8ab5a59b5b2eecc05c72d94e92db617dd6d20d79)
(pk 9 32 0x25e313c586e54d14897b956e242ba300ae33936cfab41b8ad0e920153ff5e568c333c9955a312a1dacc381cadd38345f6570e7b55a9d1b7bfec51b588355a4323862b7317fa76b78572ab372bec95867f33217d277d500aad795a3552aa6c73599d2423667b45bddcb46bd2a4c45bf589cfbe4db2f1ac44b6e8d5a6243338eccf34da71a1b82f358c55494ef2239c51aeb4fbb1c6b2189cd48ced792a0052f7ce70cf6bae7e0cda77b386a2723b6e6b618a9480c4855e2bb87810f7de274d14ac772aee9f2a8867295bf3537581cab3c21aefa42e7eb52e8c2f9888a48868f6d71834cf13956920fbca706d02bf3d8787ab6fde97925def66023d98a4a77a5e4ef2a7689c8e0f10d02b1cf4924181f372a9518eb1c548673e6781f1478b48f72c5ae7275869f00abc52f2cdf60f69dc600a65861d92a69cc9fbc4ffad1fd6b27e83acbd9e27673d0efeaff9779231cfa7abf5ea5f316e994948e404bdc00a64ef3d0cb5a69cc6b3c4c3392b43c55a1d723dcfa619aef9603b9b741e3d8f473f53aa4f793b4a1765f0e4cb4e1d8e6ef07153ee0c3d2149584d3bee1d95a674f69c6ce2a01473ad3be5e3d65c5bb)))))
(br 108
(pk 9 27 0x1262a735d8d3effdc72e5fb3ab01b842b98734e197c937f33674fa3f9f6685793139b516ce9f67d2cf2b5d3841f9933ab4da71567937d4dad35772c73a205c08ad5acba128bcb95ac17b8c7699972f83728dcf334d52f3a90bd59d510cfca6d3e813d17772af535e4c64d6e77823b4cd9714970fb8ebd6d3120d2e6619a5d27e41afa85bc9c79269a154596ea297b90cc9c1f9f24f2cce9076b147f65a7c5275add15e5f4cf3589fcc62cb07bcab53e8a679ee90356adaceb4e9a8f5b7514d888a4a372baccf794579af5f57fc615491f6963905b4d6642bb7919cb9a5166edc99d1472e67da8b597699d4fead10ddbd4f425e9792dd1484ea337ab4dec92538e478af514cf498ae22e887545872890ade5bd6a6675c98f4ea21ce89733c341b9926bb8f5450608d4b4d4b67b69d7726b6f619a70bd3344d33cabaf47ab315d06f36a4aa2356f1129db5e572eb4bab41f6e36da2c45353a9fd771cd4467355a1ee6e3ffd8d3da54f233e33ec2e33c4d33a9162b2f24d66db07cfab)
(br 105
(pk 8 34 0x3b953e679572cce07b0a1572c457b3ed1a9784b95885546670140f5ab33387d7a679a9b1bb19d8adafc8443d2234e357721237d4c44aae55991cb61799e0d5f988c6f4ca2a5ea7545b3d8465c17a49fe7bd4a91ed6691f1caec6928c54af472d319cb9e9b6b40dce7ab3870366d58c32a5506c2b77ba017fe636748b478f4559aad516998b6dddae43d1f3379f2ee6c1ad3b8c25864707b6fd)
(br 159
(pk 4 8 0x3499c98aa4b134c18b7a4bf87b9ebb45)
(br 90
(pk 9 27 0x2f4c467f2ddaf119e7138bbfd198728cb706bacbb2a0dde57e0f03e5403c9db935d47279d37a98baf38b77328890c6ce5e0cbd1887e336daf106b940e5d693d3ebfc55c64ef992e19b398c2bb123e488d71c83655dd45e5ea6747c1fd22d65d9d861dbd5cc0e975b8221ceae57aafcaa976996e07cf34ce921b19e4ede4c55027fc5d73cc62a929728da6f5bb0edc72383c9772b4c3b3abd5e65ee35fb4bd9248f0ef54bee3b6ee33ded248447b73dfe669735baccf2ada4bb15113ad815fdc3e042cdd253aee69395983d5b970377516d6f62655d92e7b3316d66249bea2dd3688f7e49daa8d1bc67ab10e34688d1999ea15c713837a57a0fbfcd3d6e341d767587e0c1ff255ce0aad9ed7670ceccae7a8ab4fdf6e5bd4ef573ab1ec9bea7d33dd)
(pk 8 22 0xbb456decdfb8a4aa0d69c45e9d691fe845f5a6479a539b6ccad398d626dd9d6393a2707355ca292dc7be48409fc93b0e769ce6c7496ad3ea19ef5e455b6d88390a5edbbef187a92b63f71cfd23cf44e5b71ed2b5077e5ab4bd4b73cc9994524214b1349eb6b8c3cbd1e84e22e3c17d682bfbacd6c3d9a4ecc5fed3494d6345553e93aca919f8cf1ace7012a9fd2ea87a5ae9755cca7b917e9aebd3b701a51bad26ad05e9796d7db90a4264bd09c4bb9494dd25ef29d6cf3c4ad496723d6e0c9ace1f33d26557928c7a1cc187ab))))))
(br 109
(br 99
(pk 9 31 0x21ed03c06e3f68561b5bc2fab563acdfe9dafe3ef467f9835569f9c2fa8edbf79c40f1df7ee3793bc3f69c47ebbbd88e3ade8e7c70e03dcdace30bd7e3994c8e9d83d63a5f746d4bcc4335839c6e47795f582e7b426d1c5cc8ebf7d8e61eac21ba36e83d25e47ebf35bcc1c8e33c8ef35f9adc05eca82e8115aad8856e1314d578ade0dee5217d2f12d27fbc66217d9c895b42f2f40dd95a07f799ebb5cc19b4760edc61739b94662d1ca88568146ca6e9f4c58f42e2b19fde726f66e8f0afd9f6bc456e66d0dce59f36a1034a797846f6e93ece7562db101fb4cc2ded1555d1395761c8acc7ef39a537a89f7eac32da48b88da898a760f19bec5bb98e79c97f985d762b77837e3473f6fe4faef5dc562a0e678e4b7037a7da705fa6fa331c92ff223697a7e04bffb05eb72feee1ce3f4ed1f93f06ce6969eac83cdc73c76d3650b32102531523731f683ab4665dd1b3759545f6f307e1a679c9863f77a7cb6176947cb)
(br 114
(pk 8 23 0x1e1516e438320f8c1b9b589a7e4624a31c97fd5e916a0d4697b46afc1e0dc8e9a06ef31517c98b813105fcbad5666312b0fb0b7f9ed24c4c6b7e59ac39568123c5c338333cd69fc338c2e5b568ad2ece80522df69f2de88abad071fbad34e28447bfcf66242bf6d4087bb0fd0610bad96691b33d4dd561f17573e1fb8d0398c088d8b83f83408ccd3cb26eac2e71a1b9ce3257f96c1ba7c857e676225cb40a89463af8eac9a8ec3790cdd433dae539)
(br 108
(pk 8 30 0x6702394d4f88bbc385769d1b9aaf3110facd1dea9b5128dd66b33d7ee57d1f5d447d239718eb34d3cb39eda165ae742b96bea9b3be8c18e30e9ae57d0dc9a22bf72be9e9081e6b14cb719bccef5191c7e1f01fa6fc0f0d11f2cbb4d23afd9e07958b80f063add94e1986bac2ea39c171583beb38aaedd6836203c1b8d7e3d99907a4b716e9763e4fb718cc456f3999dd4b72139f34ce2bb527b1e94ea3b71ccb7bab3a71a172a04c3f2bb93446bd9e56e3ada9bb7270998851e4dfb6d72a0e893b5abede34a75c8ab4ec3d24d8ebc67599b4a04eb393ea1ce1d7eaee0dc9b02ad1d7c935cdea4da12699b749adbfd8676bcfab)
(pk 9 28 0xc63193ebb3af3815ef1f47fa4f91d6e2f51fc977c706298399aca7923998339c8605e1dde179ad1feade0b71bcb85d6f3158a85aca29b3c475b11dd697da620fcccc5060f4dcb1a34e341affce5191de41eda32fd9eafd2f213bd34fad847e77df86a9230a9a66f24723eb40f321fb103cacbbce19b6b398e58b8788e30e724d9379e6b3728c1e1e3ca6b3adc771c19d6c4f3792dc725ee7d08e1e0d1e9b2135b69907d9db4cc0f7f56cb07aba178fccc3e71ad1a620142fb95d199e9f1e88b8e6b7d2ec7e2f5306b14d691f8c7e99e5b7a91bce07b4ed23bcafc62cb7922c2fafdca34cccc88671359ecf23e9a4d678c7e97f5a30d9eaa94ecc047b17ca6f5a65202336d0fafeec8f315dbbcac65ce2e2ec2fc95e8aafcb69b6d359f5861b8c7773118f39f5a5eae7b0e7c519a3527e5e31f911a4d393372a645834559c72e7999b6b42a23f2b3b6da6db4c4d69787ab81))))
(br 124
(pk 8 24 0x24fa84ea30a3d9a2a7d0715bb9db218867c31b47686367f48d263784724776c253560340a5d2cdb7d5ce38551c6a33b3e0b517d5393e2a4699d33ba43725e9254c560e2ad34d31a64325add837db628a3726a0dcc8796a448e9a66248556d364b353eb531ce2cfeb0c729b05967766b5bcb60dc65db38d15bcb6a7c66b531e7894691b954a825855e85668664b9ab6fd359d40f0bdca947a44d87b496d3e7535bb6da224728f4689dfead4373683958448d27caa06fca5b28ddb6d5e2ad159af9e26feb4a7db5281b99d6f3b9b87c2cfbacc0ec4aadb6a6eedb957733a9a9e8e4d69a2b1507cc738b5327544a6dbcd3d2692349b6369484fa8fa7)
(pk 8 23 0x11c1b9f43c85a4557617c3ee3fd2daf15a33ede99e47cd88628dac1a15d27ded8f60e5b212b9a0552a1ea22428d2b90da7e96ca335bb62b38dcdcd2cae1efacf978d9135f43cfe7d2aad31330445ba255c75ec21cde9cac2945c6935ad1e315bd666b0e1556cc4ade4517d2a1a6db16e6cd976663590f38ea70bdbd76980442dbad4c638d4f8498f371587b9ed3854a9b6a7cfb77729af4c93e5db1aa18ba25b6db31a11f6e67ade7b2da6d1e6b28c1b886ed8ae6856fa0e9b5d98e713ec30f1ef4e754a998b6a7dcfd3598576e5de736adab534cc213334ff6c99)))))))))
(br 189
(br 127
(br 153
(pk 8 23 0x2ed2866eb139edb71ef7e60edb3274aa29bedd617c4eda6def094b4272ad9b8e1cd37e3bca72d1392f7427cb0abeccabf7589c763fd0d1b2d6c6b14c4416afb2cfce117b21fb96873db2c4b76c1112d8fccf0fb8827fb05be83af5ba55ab348fcef18e6d12b6d4660e517789cf77e4d19fb3fcc7166f65df789c642f070b1c45cda22270738d30af5157dddc2acd5ea7dde29b6adca27dda817760e694a7dfd1679b88beccc3331db414dc45cb44cbb194d5f8d7d65eafd6c9a226659dd2fcfc4acf0cc7cbbda71117564d0e5d89a54dbf7ab4e365567541cccfe1334a2cb7fb1c5dedd1f9ef2c5b5dafce61f076d1d9c81d5a5da5af)
(br 177
(pk 7 18 0x16fb327388a622aa08b8afda90f2ff497e4e9c4fcefe12d97e301aea6f637c913ea57186adbf0b5943b72aab847c4db460e92dd69b85661f17154221392172d927743eb370abc1ed6275dfb439088cb36c9645cfe0de79d3708d1268714ded44c17614d25baee13594ddf0376951c9835087260c89b58895b9c23b4b23b57bbcf67d0e5449b325339c83abaddab)
(br 185
(pk 7 18 0x3890c71ef47ba33572df26f43564a9d9c4e14efc0bf1ebfad15a536b3849cba2d61be8c82d9cf64eaf57e2e09afd1b9ec81649c5f49d1f0e21f5f2d8ab3b0a7ef493d81e1609d12ff2c0f8f93)
(br 193
(pk 8 30 0xcdce1fb12526cf785acb3ec12527eac25ef3d898d33e667f2e494feabbf0f1c59e1d832f62e3bdb0f6cbb853a4aafbbe40a14e481bbb3899d2181bd4c3b2e595c3c264e492a259bf3e2d6141aa492c957e1733cd25b5e0892eed5f9cb2d2bd1e9856faace62b860f15de7dca675d51e9852d2ef384d5d578ad37166d84237a335597af6156786a21a49556f391c5242e3e3d9a4843c8b0bd866515093bebcefb2130e4ca9bc98aa199314d24c3275b0b5f61757873943b30a518cd1e120e590f67cb)
(pk 8 28 0xfb6909bfcf6b79770d79feda7e8cdbac3210d76476bc4b6df33e5884b77e2fe76ff70ade7b2d8b6260aada5353bc5bbb477ddb7ebc0b28b0cf4ca07e99540587bbc44d6543d7b6ae078e5cebd69bb5f90ff826b667db8c2b495a264e3fa8b7d5e6549b4dabbbc859db713955a9aee1fbc4bf05fcf9604a88989d96b79a5da8d3e35976c30f5dbc2cdb235f6c599f06e84daaafa901af11e85e0865b63abaab0e6a23889274b22ec324d8e51ab0f9243efe3886bab817833ed31fd63fd0bf48ad427b81e1736e97d499999d6a94172aeec4e9019563c44349b9ebbd1a0dc7ba8cbb0e4dcb6f8175bdabac7558b41ce20b0f65d78d5ec950b485858f)))))
(br 125
(br 123
(pk 8 22 0x34bbc6bf6db42f49accf070bde77611bb573fe8164c599950a974bb04874581c54d376961b6d524cc2e640e4b6933cd63d174b40e3293562494eef18e0ed2bb709ffcceb2d6f8a42f57ceb331fe70667ab788d73cc7340e07ce9f3bd767a07da05e746b7105ec55a79c9259f4fc6b5bff0e20b0e634edde9f495dbe8a99e6b1768fa4537eb41af5779c5aaaa49adb42f07ab1fb5cb78acda219a0c5a2a6ff6c1ccf6719e7e0d6d93)
(br 91
(pk 8 26 0xc86eb341cbafd8deceda05cecce67da833f98d1890dfe546779cbf7af108a0d2c63f6599e902d68f30f33b1929a2a8170631da1c02f6956f4e292f229b48f57e0f79ef91cda2d4f9aedb9dca4779a0eec8f11f4e08b940952393a92f35f8f56c7e1e7243886da8f06e0d6f989be1c8beec0dc6545f69be47ecf26248348f1ee1e05db1681fe6933f8fce66719eb6081d5a8e07758b6683717)
(br 95
(pk 8 24 0x36a041a518a47eeb6a6eda5d8a7d96037f2afbad029abc5ae7b927c7480ceb17ccb2d1b64efc7a47799262e60a04fba21ebcda697d663bcb73ad3a4d9d3e15d4529caaebcc5c2d353df920d2fcbd747961ea3aba12a396bcd277881a3ddae9da4d88392d153fb392a05e6d7069c68beec12e5d6f7a9d5727b11ad3a53188b31ad688c7a6124ba4aecf612fa717f3cc16d77315f9705e189397300b17da48789cc2d86f53925c39a2ff699e71e63c1ab)
(pk 9 31 0xcea5318482cf297479c6ab47ab1dae544318cedfe25ce8f44b7891e1e0798b8ab417e4cf817d7d3b56a49c53f7a4ff1dde1510c391c0587ab525d6bb91dde2ab53af99afe896ec55a5730acd3ec99e6b63f96b04afefb2c7e036ed345a17a3d63aaa5e5f50406eb02c81bb0ab1daf31883c98fc62bb298f6716dd1eb7bac7e0d14d9e18af5345117b841b16874fb6f28a63f06a3f2c6b9888629bb76a0e179f71b16bade63f7949a6ca34e56d5b35d347b8b5d6f2f35548c76de25ea4d7885f6f8345376dea29759b43a6aba8f1fbcd5435eeee4951e3f75bc834b64e8f716beb582ae8df36fb5c1c6fcfbce6a12bb85ee5169bfd64fcee79b0a3fa581bbea3d29d778b4c299e8b7c9945d65ef343f86f75dd720bfa49ef99446a407e4f29f1dc189f625ec9153eb7d93ec28c4a44fdabcf5c4fb1f920f6e1f4a81fd6042c634b125fcf44df3e5ac092c8b5bce6eb2d5d45296af393476d35f6075314c9d05936ba178a4c4a34bc8e3f79972cb169edf452735e24e91c7e9b3e0dc3f934783d82bf17))))
(br 123
(br 102
(pk 8 22 0x2d35feddb00e5bf764fb61447293cf7c79dd91d573e693f81e9be7012c67ace31f596e68cef5848f64c5530a4dbd6f8b4fc348c58b4c525823f0f2d999e679bf85f7f83835fb91632bf090e3768e33cfc93eb2edac5449f5aef68bd3dd716e9719ab634322a8b57e1c5c2ab92bd6d75f83dfe0b14af47a2bb346776125f8735d4deacce0ebb179f4e216cd614179675e5e0f838cc1e833589d56322372eda8e1ac7cfc32df091e89c7ebf4914c66b66745f37)
(br 174
(pk 7 21 0x2ed56326bfd9ae1a2d4976c0e60341ebfd2cef8efdbd18ef0b19169ecffa4490f3d89fcc6febb59562d038342c5359825acb3fb472cc00c1e1d25e6351541e62fb2a3d6cc44eada0dce389ba1d27ac6b17a8f760ecee7cd1f8540b6b5b)
(br 66
(pk 9 24 0x58528552d243e731908cbb7c1c2777ade0fb411925d3ac3492e24d4354b8cfd84774835b358ebda6b418451b72ba39301ccb4964449d2411bd07ef3bd260c73933bcef0e3d491549c0e3e39c99981a222359d4bee7a0dd576c5afb9724cefdaf3df0b0cbb61102cc7f646c9223e67df09c8ab3e08f586a9bbbdcb9c933eeb53b1eafce233310798d3f3852e59ab02d864b006ab4b99089740fb796c385235a713ecdbbe325b632ec1fde24996b8f533b4bf0eed867ac3397112a19ac9f6652eef72c981a7e3d48b4de722d7587fdb72e75efd59a4a0d7e5b14c945524f5af64c471f74675aeeba0cef75cf56b0abae3376d7f561de66720f6b8937c73a4ef6bb7d2e8316867ae7c219ad065503d92cf49d7deda2254a8d27d8cfb2ebc682c5b339c930687cff378dc4989439684afc7e9f6917)
(pk 8 27 0x16f0d9dc1e62929f277ef4d79a8de222dee639f7b0cf433ba172cfd967aa1ea7de79c0bcbdc67d4737d91a77926e607e1a5dbe9ace6d3318dcd52f61fa99b91a18fbaf30ba8defb7854a34f7a762a9293671eec92a8deeabec73978e76f7e2c732d0f61a141b6ef08c30bde7715ce239e0212dd8b42eab05dcdf69adf0775526cf9d128cc252e177d9cc356eb809378aeea49b3b182217cddbe712561834b6937983df623cd192f6ac2b2fcf27f040d3f))))
(br 143
(pk 0 0 0x0)
(br 85
(pk 0 0 0x0)
(br 113
(br 139
(pk 8 20 0x2f9544bb4b7b16e95f42214bc0a482fb58a78fb7cba56dc4ed5dfe653184f44a3226911e958d06c71e3b74afbd8e48b2361f6786b07e933d64eb22335c87eccda09c8b1a7bf2359d63333d243dbaf50fb9ef2b264939cdb87a2eb6f4494666765dcf36ec3b26d34a573d663cdba8928954546977323dfee7a2c5b9d79da4545d31a67b245e999ccfd8e6b2972cadc649659a211bc862adf8487ba118b0a7ac0bc8a906939c3e1c50ad3daeb3da49288d7a95b66f24bbcbaa2779ab572936f204c494cc4b86794233c0b18724be98ca8b0c4ea32f43e9c5cb128c7b570ec2e7a5c97bf8fe66693d3d8f75dc1f5db3cb1ec95ee1c36ea73f0207bf0d)
(br 103
(pk 8 24 0xfb2a0e053f6789fef40bdf62b266f026d1d9641df72c2419908fd69a67ff227456ed0f7705f1e484bcabe97fe8ba157dad9fe1b0ae5b692493f63e62b7a767f8571d83b5bd3b0906dde829f61f270bbd9fbb92f47f2a490fd683665097975876460c491fe939b8bdca82c2597065ead9f47c52f275e91ee330699e2181e0668c62e852bbfd99e31cd258caad490ae3b28506da90bffed250a353bbefa74dfd38f6ff09b31f6b369c1a06e45afda6967fe31dfcf569889a7712cc1d111b4f869f6c486ed4288adef2ce8367b70fd2361dbfce22189c921da5d6d3b7ccf163e941dd88524b621956f4a7f3)
(pk 9 30 0xefbd16e732a253c85a76ff06dbeeb13ac58455fda6d7992e441e7deeb7fbccf83064e654865684967699572b1da94ed8de21abe9f33dbbc736ad9b74897c271543c2cfe0db7c1a7b3302ec585f71d7e7d5b0ceb5472c7f1ebfc2a85777ddda9f21cee96dfbd9908204abd4f3152dd98dd80da43b0bea28fcb9241b7c4e6df265878892f663d32f4e0d0ec1b5bd8883b2d601e496bde8f3bcc783066b5d319596feeb33ca8d3874d8134d3a20dbe66f20d759acc49d2f7348ad11f11babaad18ed20d3371017a43d5e9ebbd7ead39d941b4e9734a56ea77b424da1a0e2cacccf0beae88de83074d0ecf57746c8f90195a7b8944283274c05ba12ad06d3b3db842f83b4e1da37e6240764a9a4059e86d9d5dde62add08c19b438a33e474084838f966407f4bbbe87a164b2c2629bc55a341cc0567941e82f4a8c1f4f85e17cadfa0e0d7e2d5dcb07d8502c557ad2e507cc75985f06839cde1245afef44b2bb4df7ab0a693fa05466d8332fcccc10c2f0769d0b6ae8dd68c17b102e4843bb9851579acffc732f4bddb657265095c59346b46d2db06aeafd7730a178348ecb156bbb)))
(br 185
(pk 5 14 0xad329db27198a5fe6b1ee81206c954e2218a762eb)
(br 179
(pk 8 24 0x949bb6a5fe652ab6a04c77c230614ec96e2ee3e7cbb1959b52dbea635229a0d277692164fa3843eb017265bb85e493ef32a48876e7b7d4fb5245bffcc67ddd963cde64c1ab2954168f4f9ac21c098bfd776d65dbc036b3ab25f6787655ed493173d35bad4ddf02f3af95621bedba42237bbd6399e554d75bcde526830e25d548e69679ac8b7a83a4950aa7b77abf2eae838d65446f2dd7a9a4b7975bcccbb2dd71)
(br 181
(pk 5 18 0x4b0069a30d42fdab1cd6298d62fafc93669799d9ec323846ecd3b124929887)
(pk 9 35 0xa2116edb49e53786a50a179e7692d34bf4e2df9f3757d1ead13f9b99fe98cc6ec5ce9f94634a174e94da84da4fe6e17bb485251f3bd3bfdb7321969d9bd983534ec2eae0908ed2dfa77b0cb3988703a380bd23366e426b57b88629a05a7b30f02425dc76297d886d222b8b275346e8cbb90befc9ac81299555ef9cce7a6db256a4adca34bc8365cfa695adb1e2de922f4d20de7a3359ed1ee11affcff2241aa8c486e38f4ad114196c9d57cef178c6e76afd2fbd348cde0c3eaf710c7ba3dcb9d5f40a689c7abfae807cb810f88a7d2f4d6a6aea3c4ee205a6b944a656765999097a0b658760d6d210ff9fe9953f024972afcc5a9af11983452a6ed3a6bece6d2b367b23371ff39863b5378169df6204724a623d22c841bccab97de705b0a735f8a4a365b8d353574c2a7e5e0cfc71f81746ff0758e7f94d68c4310e37a5e6db246cd651a0c9dbbdd83ed283eb05d9c99adeff2dd661dbe887a4aab25b2134e775bca5fe619af455111e9ed6f14c1642614e1bb2d877e669fab22aaba0d71cb60b0bc465e07595b8c2b4af53b74665592efd60b83479d1bacc287642e3ed10bedf5c7f2621d75adb06f2b932af5e6bb47e793df))))))))))
(br 210
(br 105
(br 139
(br 124
(pk 8 18 0x1f528fa6166f3cea59bfb4e6a6374462b7a6c390b115ca496c95a675e126937f586db6751750ad4d39a9f20d16dd8670975256f28da86a23a88352e9c56a9abf96ac3175f435124d546be7518b39e9a8af9a95619996aafe18a8579e57b9ecf0a87fa198eb84fb9d3ea133a9e1c37710d1d98217e88e9b57f6e9de99a79c9ad667748c039d79072a6afa4b4c6744c8664d9615173cf76ab959b4c54c391c0687ccddb1c91ca8675ba7)
(br 110
(pk 8 23 0x1aa7b0902c381d2526ee5afee5acf95326f33217b14cd7c3124aa6d3e420b2398ad82174cff006d486c4249d249bb26fb25ae704284de26189efa946b3b0c7887bc03347ba7c874d3784e749bf1b26f2ddbc152da693ded2c33a5b4f596a5ed8642da0dcc53e33e79cff22d56cc74451834d6eda6ca72ca6a6f0c965526faf91c437903f9eda73c93a60b61acbc98d329adb439a6876e074defab7a4bc82d8d9fba596cc6b4f3b)
(pk 8 27 0x8f0dd772383595c7ba8956baf6103f8e36ff525ec47bd5faec1a88e1d5ae8d76d75e837678cd644ad62f61679e9dbaf715d1f0aa39a9f1c66bf14776c296f5d90c0dc67f47363edea10d4c07ddca8353461fe8cd7e42b26b5da6d5eeaa33dae473e8fb8e042c79c4535f8cc7a0951ca9c5556c5e910a82c1b32bfd3529d5fda71568caf5e1c0fc726a150ee38864f05abab336cdbb6d32417a3d660e55575accae9b71d1e6b0c6553ff5b47c1f195ebc464dd86357c95bd80410a9bdb73f9c7e5259db1f0aeea23c3e5b16d2c17e48372a47cd8f4d7345d87c9736e02dae12d749d466940d4912cabc9acb9bd6207280cc49ec6d2f251a30f9ab2406e9ad56f5ca6f252a9a23e62de5fe72c97507eb49262fa98b33d3e7)))
(br 135
(br 181
(pk 8 26 0x416be3e52ab691b06f13afe5c8b4ec967b0f98c7bee9f48269a2c3c7fdb8edbe87a23fb95b7d1a3f8486e5b2d03f49f76d8fc0dd8847410729816dd2db80bc2b5d97640f324905e5216487658d63e35e9c679f89d7269ddeb2ca6a68d83b0b2494c3287554f81ac462b611f2d39c0fe585a8b194bae41a22e33169c7fcf01c3c651dbc9f53e8d8e5a706b6a5ee32d8ca2d0698de41deb243aa086e3a8ca7807b561a3b6a7f9423fd7196f9e0703cfc750b7956acc8b04cb8a6bf49538829f19a20fd65acb6319d79472d39c0b10cf33b388fd881e0e23d690564b6da29918a36b17969c92b3113974e3fe7195e8734e3e2a94cf3a4406fcc334e70d04c59fde874733)
(pk 9 27 0x5103e48ef636a5fe9d88abedf30f49d422e25ebda5c9d996b66a886970428ba7b7973cc8652ef2af9c493a7b7053f23338ad688f6cb1207bbd1e29fc5e9fd7776d8b94aa1f33d1e313335e7126fcf3656642470fd68c49ccddcf06f1e89dc642e34bc458bda88b1cf3d44ca6fbf848865c64c355333323bfd6433b309cf47b0b1de8e49272d3fe7623a109f8e7fde8ff7b494be1db6e23b795ae35266b30f85cf66b71daf1e5eb53238efff8a7e279de97d867f3324beb0c1a8f3219896b89ddb06e0bae78cad30a7a43b6c8ab28f068fc9223b19088f86a265bf84998667213e74e546ce56b32dbe46dae1dbb67298c8b71969e956f13688eb08fdc67b9ca9ab4e05f19de8e492723649da139ebb6d741124b98f8a1e0f89c160d07888bbba7785e17f209eb5fe1957aedd8e1aabf25c71f95afe0bc56dd6655068c64416f39c58f6f61ae4aa170689cc041622d7091fb105d354fc441a7d9718f2cff0f592082db716b9e5ab9e2f728d1ee3117f84b5e6a119223a10b7744f199856bac9049c0f3abb692ddf213e70442d8b887))
(br 143
(pk 9 30 0xefda06c5195d854797714678a45d35c866afd4cea424f2be5e2702cc9fd887053db3e68d0c4255de3478fd7714cd7142f93d3f96177a9a7dd1aba47279ac7e3dcb1f2ed14bdc72c533b94cdea42e346d785253fa69986e28e58fc8e427f4d7796c4f7e5e83372ed311f8891e29b6893da353748bfdacecb0ec1eae9ac7b8fc8e5a00de478a1cfe7aad5e87514ccc5a3c48a5d0cf4caa328f9ad7e17dcf3fa7f2c19a3e2ed0f79b17b837139885ef9d1b03d32c4ab438370ee2a7dd180f093d138be57d1466a3a42ebfa8c8aad3f8e3739a6f12eefcbf5df791438b5cf6782a4340d3d1fafcd68fed825b5def6666787ee2b46e95cd60d71ade06e5a3cef3dc8f0f04b136ea471221050bc482eecda3b258a478fe4872b5c6a7c3528e3d16a8908a9890251ef1490f4ba9a67bd43b0e08ade2526ec1a36ee299e2445259d73c95a62d728797664afce9b229c59d8de9fc97f492ad695dd902f49699ed5a476d0e18e0333ddbef0cc7cefbf0ce918e75913f9)
(br 97
(pk 5 17 0x24cde574d88e3623e0eec92b6f9ce031425cf3671de235a79a49d7e6f878cc8edd)
(br 159
(pk 9 29 0x34f243e9a66e50588de079f82f1fa3abc39c69ba530d521ab43b40169dd19c5ca0b0687c7aafbd3581efba44f6bb13484cf89c92058161a575adfba767b2387c66d7d206c538f746b553763ccdc8eff6ea3ce2927b4ec1fe897ccd5d490f1a64cd0351e6bee85ee576d340ddfb233c9eec92b6451ec0f0bd20e272e53fae1042d14348a2ba661a67abda5c44fb4e66ceabc90a69ad0d776b217b5cc28be2583ab4f6b79ac2b89c430be29afd1ee8c7c45d2b26b0bc1a273c48e2798c669aed8571392cfc313302c39164876ad12e663e35e5e7cbb310144110cfc7f99e8d0cd54cddc765355e4b22e77e82f57f283b25ccd6c9a1ccbb9482ceee9515b25b4ca17c5339577d74789c0bbb03cd17bb69abfda69f33ca705e2bbf7105b905e2f9a73b24f092ed60d9a994c20859ed5ad718de21a5e8a60db8b1ae68c920dd74ad8faf05f35821857af4783542871387cfcd75b01c5e0698eb8c6ba8f5ea7c7e5b14d34cc5dcf9fe549764d2e3198f56f1ca6a5abe8fd8cfb2ef5512ee6a7cb7173931663094bb3aa6e3d2ff8cb23b5100a5b4d2d)
(br 163
(pk 8 33 0x353d71a75c34d30b18b29d5346bc9e533a95cd29471d95f399ae42bbbe6a631ab722f728d364fd127e6f33f6c6301472e7831c971e7d30d73ed2f538c0a9a2099e2ae7e51a6d57e9f3d31bcc6cc5a98d8da8b8e6b1ea7ceb9c1ba6b9e160aece96bca27f2bf8ef10aa6cbc0b47216e9378ffae4df36a23d3373308ff96adf4de9ae796ba63d51ae82c1e4771fd168657d251969cebf72a7dba62d1adb14e11610b57dc69a4bec615d3e15321eaa8549c2b1e4b38dfc15dc5fe5e961adc31dbced2e78f5de35ca878c6927370aeb303f3cfeffdf3e81e65d36d5bd862485b1a642ed686bdf19cd1375d9b98d9b26bbcca7f25636ce45b5e325d915b152edd1383a689)
(pk 9 38 0x6a7b46d218bd0bf6adee10685720a0dc95989c93c70e5ce3796c7e13817874d59a5dfe541b1f8345f1a68a7ae9c964a7c029fc4e262c028cb95358de3f3ee9c4eed92873b62fe7339eaf125d915e97368707955502231ea47a4b06af4afb957d62c2aa141e76451d97a17ed5bc1b629b13e723b3c5ee7154d8fd5d2388de554b83dacda2bb49e6d6b0beafb756642ef5a32a90133c0d57f8e53ae5369a30e12f6998c6ba47479b49cd56dc62b67b07d8e19e15da95c834d520a33d5524aba34d89dc77faf4a90199547c94ec24399484444e9f1ed68ef8a320453b5cb6fb753278aa3d66155bce6dae99eb42aaa6d679be1e9b1f91cd62729977778b9da3160271c2ccf0e3ff461a93d5d34e5301692ef5bc9ee55176cfec5947f8f0ab5acc624e319b0be9a3f1f01500549da67d7b8eff0fb147e7154cf3f18b5829ed8a275683c2b864709d222c936fdf7e2b6c8cc0f0dc8e5a6f97a0e4d9f972b615cb9935e6f8f8768a6571)))))))
(br 91
(br 117
(br 163
(pk 7 21 0x47b4ad4930ff98c72f5469f23e0c11f331202d4a6a6353b10c1e830b26a4c16e1bf0e5fc3d83c1d7be796577fc9bc7bb4d35ebb88d7568cca622185f072ee7b4ec456662aa0f7e2d1e30b069f24a7c1a615961385df9f692635e5a96b2463b4c1e62459ec22e269d28e72e31518c75ae782f16ff7a577ff5c8f79c50f4615961cfad21e7b5786af0de94489675aff2147)
(br 151
(pk 8 21 0x9231b66261a729d88a4f582ceb8307ac81d28d7df91e7cdc76d42795b3ac130b627de58ab1e3fb2c96adaa0ce67918dfecd1e5a8f935da5af3c5511219d9d6c4633ef3db7354ca1677a53698db741bedca22b30aee17985e2d6caf619cde4a8def3f8c5f6cae795e64f2e79956b37e987fd25c96c1b7e06e7cbd739f2e19d2f5b2cc47884c8689245b4ed78b14195366e7b47822fec306ade1e14cb84d467d9ae9416425b09cd)
(pk 9 26 0xfc8c1e21da078461d2896fcbf4ec5bbac19b7f261a37d9b795663a3d81c0e7e01e59ca4ac465f294ef3619944ef55fbc84c3a62836dc2c835bc639cbfcb0eb6ea2e19708f2d6f1f8e5ae5789a05450bc8e7a4e835a989cb61d6702e0c3d620ef9758479a9aaa28a728f90989af9c470fcec7318daa585fcaf6343a23e58ef9d98d940bf2353cb41b6e3fff0e3fb9eef3abed9657b996b3597711f61c260f862e5da74f9084e467b7f9d73b07f840e5318088ef4ebae9a64a22d3ed0357e9d8d41d2ba3ee392ac91fccd2cf975a31106daafa3c5e6a5a6ad2541eb874506a7e29a697b5d1381facdbf99a9792d85ef35751e7b75b68f9a92e43c9d2daba396d75b6eef59919142f79b4e39779ecb69afbcb197ae7f9c7cc0f231c8b76634e7e3a078748a69aef3eb35c6484c6757db29aec4f38a4fd79d7b483f3ca59852c3d3a8b84feafcbc9)))
(br 123
(br 102
(pk 8 19 0x4f80f77c713b526a4881ebced8bf9a68556c9b260af98756f2da4c1c4e17e7316d31fb6e6c060f4504995bc5ad2e78244e712588ea4c61e8c5a6b3862c292d25df5e25a5c2ac67cfc14c8acdde27f52aa3998f38c98d11734222e0f18507bbd24c5a57eda5b14c614aaaebfac637b85d65b13b8f66bf048896d5a322ed483a1ad2194f879df5eda194bdd81d3b06a5c1e18b09f5294af0a8c5cd47)
(br 78
(pk 8 26 0x4d4a9a7c8dbfd56291e8b60baff516fdb26f4f568b5f56eab5161fe276a41bcdc45ec2e5b4b12dae0b1155ab4b6b2e226fb3c67ae18b3378cdec93ccedce60693dc713bcd76bf311f83c16ad6188cb893322716acab4b598b55aec8bfb1cd5aaf149169775039d55a7303d872eb25b8e451aa71405759a3aad86dd22d537185bbdada5cea9414cc58387f658697568cabdff344b7f)
(br 86
(pk 5 23 0x9336a51a5f78d1ac850dee5b76c444e2d6925a29cdb73a93d9cf6c34d)
(br 190
(pk 5 22 0x3c2b825ecff37ae4d530e489cc4e23d1ffc6987fbb685d3b709b74b6e8896c7fff)
(pk 9 36 0x9abd47319bddc8d9cc1b890a4f9e2270f88d9db4c693ff606863edce4cf5e0583ca66a05b128c98b4f26bea02ce14a9aa4b4be5b24df9881ba346f324d5859c9f5bb22c2be055cdbce6f37d837265bf019fea71ea70a17de0596d26d4aac52dbbcd7e8a629209ce6349f2e1ccec15fa4706bcc52daaf735365d63dca998646d21f6a5966f347323be8b993aad4f61a8580322cc52572ad4edfb836635a5342e4149e97c2b802c49959da916a034c59c29ecef9db570d43ddbffc1b0ae31fd44f731dee6e2095c169ab3b79610b8c76a8893b5b126ad497ee97a7c35b254dfec6c10aaf69112da6edc006828369a31ce615c72ea26f6dcca5d469f673e022a34573a92d31622daad14aec24153b4b96deafb70140a940f0ef45fd13acabdd3e391ea4baa682de3464f63638a76129a82dccb5fb2766477daa689c49b54c82d24470c22ed78080df781b53b526aacd249e22963ee48f5261aad873db8c8ae3bdd566e42b6e5182bb993d8d96c96f7e34329d889f76dd24ff4b4ec219bb3da6ee9fe6ab1b59bc68c6aa2c9e7dc165469aae144b3b096f97cb62dbffecf62219dd3c6a58e62ba5f845aade7b23b48b75bff6192c95ea977f)))))
(br 135
(br 127
(pk 6 15 0xdd3b629ce486cdfb96c7b3f0a9f7b4d56eb328b7ec1783c01f56dd95d86aea3d56bf798a666e7244ce5b75cf8b60b23ff7da399163272fdb6a38e34f67cb)
(br 109
(pk 8 26 0x116fb670429cde370d185b69b1a79f4f43f92e029a8b4abaf9f74e1176a7547a6aeb3eee02cffe04dab289e31e99a7350ad7dfe24adabef32382d3b327dda7d496b2e0f131de14b72a6cb673544465a622c65a622c6e027de892e32fb72b4e23865a8b5568769d66922aff6d7b059958659a6a177108ff4b34fdb8c4665d45d7de092eea245bbc65a70bfd25e9f6f1a9d34bf902fa78c9d57892f83575e5d675f9a51a4728adb2d9df4e4651ece2425b6dd1c2a1ada51eb1eeac4443863934eea9a8b74be99d7c61efe79e2397881f373217215165b3d9)
(pk 8 31 0x22514ffd1e204fdf53a9cca25b9b9082141babdcb316e9e71856341751b0c730b5163d7016187c1ba7c52971fafd568e398a453311fa5d5693978cfa7f6067ea5c8bb57d8bdc34fa297f01484aef6a97259f90a89ff38b5869799bfda786145f689a8b6c632c2afd3166994aac4ff333d7b995b5869794647e52d406895dda63c596831177ab5564203651cfc6a7df79b9f54462cfe7206bb6fb4f905b4a3239a6442fa47f83ab424ca194fc52cb7586abdcf1aa244eae5ce9798d338b9fc8f652e18bd3091565b3706904653e3af6c295b99fecb5635e35e14ca2799f4c1a414191c55cd8d93e8b4d49ab4ce5ea0429d5eaf0ac6d2fb25ad1696dd39f7e4fb3edea8be78fbe697315ea7de473ab49b7565cfe3)))
(br 125
(br 89
(pk 4 14 0x8b5d91c163c5cf7a96d0693758e5cad32a9)
(br 102
(pk 8 30 0x17edb8da71179c64a8d97778e25b149aa47dbdcc0fcf1109194f7faadd683495692ffada8f5d92f174f9379cf395a8eef3c6b899f8c73d2e10384bfda9cf2a622ed4ffea1c7d48b69d2f34f3e4718cecb5ef39aadca1222c6d3047de398645dcf69dca1ef5ee2f70e3976cfa6d0f0677e923eac4be0e5c9f1fe73ceec921187bfcdc17f218b0a471c92d5a8f692d8c45d2ef2833cc5b3f15930e6ac2a41ce62428a4e2caee3670bbceec5e6765)
(pk 9 33 0x1267e0dcc4ca7bad5683b54fbea6a498675df53571e988db4355e96e18f6c63ae2d17ba6a297289ea570f7feb68f0c64cf80fd772fb9c4c5997fb6e19262deb269adaaf177b8c461aaf506da5bcbc7a5deb47f3d7bd9cff5b0b994cf3534c8b4985dde6531c5bcf9db32732d6b44846d36a57e836d19473a89fce31e9e936e9630a7ff20cb4ca75e85ef37956a76e52596e220b6ddde7b1e2dafb2623693900f77b0b262971be9f65e833bc6588246a27f58fe8eab1269f244f236d0d3a78ff26d76d615c6297dce27cf83f127b06ed70bc8eeb4faacfe83393c6deb80a6a239942badc3f893d02f6b5a757925cde39838f65b317a8896e0b79932ba5b47bade647173d48e467dad3af3c9fbb12f84bcdde3c5f6b92d8882e4c9355badaf9c32962af93aa6ae1718f506d2bb97)))
(br 127
(pk 9 27 0xb5368948b5a697c642f1f889a7342dd1190ba5e254e8fd355367425fa5ef51fb1a7ee59b85d355d40ad4c7885e5b498ae573bfb666e72fb2398047a9a51d32ff693e8e51978fc789e67b8a944b44a47090ae3d21f576c9aab1139262fec45b9e94d4b5c330c4e9f7f3386e25ead55af50bb63f238c9ffe88b276e633cf65934129ac31864a7369a39ffec38f4474d5b872474d7d9108e7e5b173bce33e114d0bbee485a550af591d7fb49ad4d597eb1c16758b8fc1d95c33e72623a69572c6d211fc934e693e2495f649e18254485cf6582df665711359ffa1fbcca9fc3ec9fb96e69b6e3bc4a8a36c65ff6c3fe38c6e79ffc281e8463fb3c698c961e98e8b9e2d147c6fb0ae8b24d86653fb4d56ad7307e1d979cfb2d74ce47305c5212c36305d08632739aba4417cfa94f)
(br 113
(br 95
(pk 5 13 0x4ec2f1ba6bbcb546bf8b55bcd45ae9e74522d2e9ad38fbf1ac3ef19)
(br 108
(pk 7 23 0x7ded7287da93d8c729dea0aee669f0cea72bf8d3d39fea349bd6b0661fd34da7459a73bdf42bddcfe1cfbf0cd3a2d547377f098735ba22d2c42e31541a5cdbcd3a91625ca97761e9de57a832d9e6cd5b26636fe073d9fcb715f9e38d1f01)
(pk 9 27 0x77c998bc2a6f55b742b9cdca31ccafb1166284bf116272c43b7793efd46598efb0aee53d9552642f5e78e7e6e96094de41a4cb75598d3163920f4c25ea1ccbed4963ee4cc6edcab1ef4e8a7dcbbc96fcf3212c6c1d378e5bac327ddc09638331a6ee9bedca5bca749bf7f93ecfe34bfe13987aca139ce5e4b3ef9ef2977f1cc0dc72fb09729feb5fb9ca35fbca5ef449354fb5b3227fd66f729c55a3d3a875f1a2a4f56a5f731cf8c7324ccbed276e36ded3a954b6f66d0f6ee4e49924a83c4e1e2c6c73372efb5fef34f876136fdebb1e23dcebf424c0fc37d91b69ed53e4dff4cbcb8d5a75701138f65e2a8555a5b4906c4ebfda2aedc3d0f795582abd96db733261564d7ead7db80a6f3df4cd311c98b1eb9535d3b518e4beee752f5cd8d8ddbde7adc624f5ab85b45ef8d5b995fc9bcbdd39a2ec34bfb79ecb7569c4b6b1df72c718c67cf59336dadbecfbe579926eef53513bad979c7d49d98fa643c5bb88365b23649f92ceb4fb3d13926686e8787cb2cc88476c1d9)))
(pk 8 28 0x2d74c07e5946658499cddca56857fb11b0dcfb3d16ac6ad171978c1cf37323d16b8d343ea38b9e21ee8439a3f28e2cb44518c871ef9471ad5d8f407e5cba3a6ae3215bcca31e1a69d79e5141f910b111f6bac51701d3399d5f69a8f5872f1f69b06aa94a342faedcaf2eb314bc1bb688be9c8f23e394bd7e9a0ddb6ac7d23707b73c683d06922aeb11eecdb90ca73161906d36dca747ed39f566185dcc97b00ade8379a215a638baee5b4d69889ed51ac3e116e2b87117e020bee9c6fb2e9412b6a3a360f0bd1e1172bbf370ccbc85c6b30cb2f173bc67c9decb1fbcdbcdbb775d93aca330f4fa4337830be29acc44fcc57a9747ab556b230bd64a175d9466b6e7)))))))
(br 63
(br 123
(br 66
(pk 8 27 0x2a7f5db3a8f55e4fef9f65ae518f8f3ae5860f28c1246dea1756b8e29bf2f17b9d2f5dabd3eb97791b6f83f48daaa53b8454b0d72121f93bbc2eaf3a87fbe0fae83ff57183c7ace9cceac376c5a97a7dfc7f973d79e3fb4bbd28eacfb727ddea6ead7465bb3849cec85b12637785b394fa2917ea751e8eb2e61edcb3be4a7f0f49da75c674a83882b89bf269729ce7a536fde04871510db735b85feef498e6df3591b33ed69c25920a97b30d5df24abaf0bf582ed488d2f59837bed76e52a89ddb319dfa4752d3bf6e0716db732efb20b43bf9ea3bc3d9690d77c3ac51ebec5b2eaf47)
(pk 8 23 0x1cd2f6f1eba8c8e7641cffadcffdf2c8eb865ee7d2e8b7192d3bdcf174578b26bfedd67464ef5b8f71de295b8fdf675b3344da512f1e712f9cef753bd37b75c06c9f76745d31c26b51ae03f5bace9d448bb9ae90b6c3eb1ef5dab8fc61eb870b4c7049cb3a9723bf8f66f398d26d9618c76bbfa76116edf4de79cf2f72cee8b655273c2c72f3debde35e6dea977302f7afd4d1ecf6111cb4c9ea17b3bbc63a53bf57693d4abd2a3c6c3ffa9d4e6ef1c8cb7da59c5ee51b1894ea249753160857013a92fd96c2ae33ee72c5994557c3f390f5d43fff4bcd44d6cadc6775ce964e633864de5bee95d6304b9fedde2a60147e71aef4fb1b0c63bc29772d66e1fb98c9d748947e473ac7ff5ae7d96aee71c557b0ce6394b98f9fb7))
(br 135
(br 84
(pk 8 25 0x25c650463ce7f33ba9552f76c5a0bf96e877184917497e17f7ccfca72a2b3a4d0849803416b72849552f14b8db5db16a7c803a5e4a8259dbe6de52791926d71552147efa98af2db9275d2a92fde452d24f946511eb01e2a38781f498bdca0bd2622b90773bd74f8542327d624f3f4608c99f82e0b4bf7b1189f79dbe230be3d57c93bd37e4ad84f0f1d709dd439fde42ee369399167c739333891cf7c0e462094c0e86b479d70556c3b77be95fff69ce142a3eb927c3eafa76bd779167f6534fe40142f38ca64d3ab449f6fa12df56ba81c13f5db794edba7a5e2eb2d71c188a33aece6a7ad3e701ed88ff40f2308cb7e95d2f33a2a3619c3718ba006e659b53b727e5c5b6734fa913ab43324d73c4225376d2efba48be4d7e5ab)
(pk 9 37 0x7f986ce65deaf953349bf9c858de148a4f3d6e9356773374e65a6502f95b718e227b0c7751ee29aac4f416d0ff3bae289f26dd2ae6a6319be76b9c80f11bbb747e6246c2e24ce66e9e463284f19148db0e7c12971c9530ed352ac273904cf3e647889e974597864723c5357288fb6238e467fb20a487318a6dabf0bb7526946a7ddb11b8ce65a33a799b9ca7c7ae33ab5c5a9a98fd4ab398cb94a9a62dea12934d4fbf66376c53418b4724fe7d208fd6d23bb675693181e5aad229ee2791a7c639c23bf14d08cafb5dd86ff11a2a6a0f22ba8cbd5b57e67d232ebefda8ad6d0bb8d860f21156dd3171566dd76cfbea327314cbbb18ef425abf4195b26ab32f3c32636e3e7bb645b48c731a2d0bbd4249e7567f217e5ddb88d5673097ab522d3ab3988e5f4a403e6e7d94a7c9e651bdc23eae53aa5e3ab9b2d2ec331a27f18760f09c1efba48e092376c5af2177f))
(br 117
(pk 8 28 0x49ab5243afce2e8c1e8f23d924fac2c326644e24ddbb3767d94c93cb3d78cbd798a45e517b647ae3799f02f934201f7f14b37642ea3cafecad976f54a3f2ee423e0f92fb23982df484e36eceb931c9a6524a45bb883935dd967157c7e298e56e13abe0f7af9d25ea49c51ecae42b3250f9ad14b69f2d5a6733a8a932a4c0b5e87de5717ae07d4c953ee8c0f1f06077927180dd91e5301dff0670aef212d87facbb05ea1595c2f994523e29b535cbca2a3c4f5d16dd64abbd24785eeb49d79067f9c31ad48fd342bb0bc5b874523a6a10870a43c652399459a4ded97672759ee5de724ad986a6e5b83796d7e1aa7ddb01fe81cfcb68e69a1038fd241f9623997ab8aa4cb36c9a6ce9cd353af3a523)
(br 127
(pk 9 32 0x13628762a3f4d4c6ceda175bc1bcaabd5749afeed92f2d33d7b9e1ea11164af557b6dabdc1bc52279696e7acd154d57a8aab0f22928fc3b636e79169a98ddb1690a8cab34d0ad586ed8b4ca9a98df59d7ae799dfe7c64558f7de5b92fbc55e55cd1eb2c2ebf3f9565b2a0bd68979ee17934f120718c7e1d9eeaf19216d3913c4e07ce2f0fc9794db9fda68aab6d73c659d0456a1673f99e6a1cd75ba32af0931a6dd8ed8a5867f2361d9cc829efb4d7a89c1396bd6d1957b95768e3f8456e1abf85fa46caabf16b75cab92dcd02de7e372f31b3dc1da7c26d47b39afd5a274d6d1739e9a1d96f9b92f0fdb6fb6cb66e7a78d09424be499fe189f3d6dc645eed3215ab855a61f78e379ee566ff64d498aa5ebf086644eef5696c299239ed7d85307e53ef393756498bf594dcdaeb321706f1482f7676dfde1497a7b3b2d56732dd7abf179967d3bc15dc4feebfb61872d56e65cf9f77e59abebb0d4457fba65ad977566eed1c4f62e0bd6a3d9)
(br 143
(pk 6 16 0x1e65f76ae8f70bc829303a79d1d9311381e0e7e45792dd2fa73674b71eb94c5345a4227799f05a1d7e7f35b689c841e8e07a6b2c1dc63eeb)
(br 125
(pk 8 25 0x2988669105fd9c0dcf8ef2be41fc98a692b46e385e9ec4cb9a5eed1691ccf1e9b105317d14cc048267f5844f49a319e0d27e5729f2f63ccfd63f14c8e17da5acd29a2a58661480b6a0c4a41d73a893aef94f9068f2d24cbc932991ccaaf9c4cf75878ef3f71c2f3f817e4de4aaf48eafa7eff3a6af5c75753e9227f6c2f4bc315b419ac1eb94d1fe4eb8fe824d0b1c2b6f64fa5ce45b3ded3683cf42dfac0f9f05af52f1fe6fd249c69f378fe2efa9869f38bd416b9f279e78cf75b3b8db44fb94bc6774fd78d39a697e2bbc9d5ea7b3d79e94fa7db5335625bb)
(br 185
(pk 3 3 0x18afc1e65d9)
(br 109
(pk 8 25 0x1c79d33739adc49b5322e84bd41d7b562d4de25758b5a777b94820efa6217b37577384a329aa7eada7ae6be5e58c9cd789c52580c49336f69ce39bc935a5bdf72df663dacc1fde2dd289fb571baf393e924107bb19e5aed97d9038cf2bbd69b0f88e1c2eed32d58fb9f238b52f3894c15efc594beada4c8734f250f2b70c852eefdb89f65d935f3bac15d28ead398ec3bf6aad7e6db475decaba2d5d916519665e36f7a12cf5b3a97e7869eb1cd37f41d7a4d5a7c641ab36fcf0ed96ef9a5919fc62df00905ca1dafc530f8f7153121619169703fbfc86b27abe5bbed77209379d86f356720f1b676aff5c8e12cb0fb94a31ca6bcaba4f3d)
(pk 9 28 0x3fb0cc6b9fa45bbc4ee583f2156232737aa7c3e390be1acb21c6b62f52da8539de87f797d21b89b524b3f47bb8dca62a429809aca8c59e20e4d74d318c9151f26b4ee5ef1fd361f5526a7c523f985fb7702bb6ef534e15c63dce738922b061e33c187b672c2b7e423edb73a51ac0247079082d96ef20bee91e42a2bc1b8d6a734a3ef94f3c9c69ccf28332dff49e589e78dcabf34a09de2464847341e70573bbdca41192521719557e37b97893fd4ca38f685bed71b2d359ee446f148bd149ec2b5cdcd361a6a2492b57f16e552ad3496edb624282bc1a5e5fddc1521fac0ec6b2ca8e3455b4e14b66b4bd775f9df3638dcb14fd62f1fcf5736eb9e7acd484f46ecd3fb4fc8b7796e8f4248596cc9d9fbd2ce9a4bae33d98514805353b7494bb3a6a9f26f9a5a8926ff2597516d8c59b5674e7a6e50a8a920b8ce4b3ba208f82a627b71adb0d2f23cbaeb29c5b176689cf2e14fb4726ee9c6dd9712f25ba1efe3fdb77dd9729e7755d5ab4c3e39e787915d6cd3867ddcb85a72f5a65cfb34f0c4fb5073ae74bd16f4bd8d3d27378d0aee36d97a5ab)))))))))
(br 49
(br 123
(br 93
(pk 8 26 0x67236ad1480531af1bb773cc345b952f30dd46385ddd76c7b831744a224157dd5afc24c9275e517f0bb947e97fd28caaeb168e4ea4591b0cb5bb67d231173e3dcc69047a66f261687224ab6dd379ffeccde009d53f9c20b9c73a2e149ae5ba97221533f3583c52ab1ce4cabd756aba075583fcc54dcbd75e073ec8dd69317b526f0c5987bae52a67533be349bd16af937f785ddb9db6ef3c45d10a59ce7d5994b)
(pk 9 32 0x4b9f6295dd42bb1b0bcb71c9c71738a35ec377a5cfe7573cb42d458eb2f1d51c1e579eb76d4d558b7ee17c161aa6aff5596d72afaee7b2dc5dbffaa7d8db6e4b4b94645bbc83ae3d73990fc7297a88a5b5def545119460f6182c02b744825e6b6b15ca97bf726bc6ce9edcf3bdd412aa193de3626f12757fbbcaa31f0c7239b5dba44bb875b6d2f2aacc677cfe26f197a904a9b80bf757dc23d39857169ea5d51cdceaf32df385986f7ce9756a6fb53ae896afe7a9d51d3651b0d2f0cebfd956ad6d2aa7c523f0bc6391d2f71bbce6dd6bb0c1ee7edcdf6b96eef38dd5bac34a073f671112a6e1cecebc696eef2561825fceae7a8a5e0f4bfa3e9d6d45c2d578a6a5a291ce71e87d84da95afb11174cef9cde1fcfe728c639354a7dbaa8b8fe9cd2f6191c2ee79ffb629b96756cde8a28f704292a6ab79363fce6363d20b5c8eeb6f85d275e7d120f66f26fce7dc0be37eaa8d04287a7b9aa9728a531bf0aa15fc1feba7bc677b1b71f3c518f59ce44db9f379fd51a4b86637ab8e7f7b3ba95eab193afe83dbed723b0dcfdbcd))
(br 127
(br 139
(pk 7 28 0xe53d35115d84afc1edb68f3ec72e7b1b4251a5e8a47a099d2873d6e5288e5db06f78525e313ebc0f33d7bf873ea0e4957e4b0f53cfeaf72a293be627f587108a4fe978e5db5799e2a36078723a7f0ec24f4fbb627e6e3c57713e5ff475a751e5bfe90cd05e4e897c7e5771cd6275b9f49f42af73dea9aae85e9796e4b76cc820a78e9cbf576bf47)
(pk 9 28 0x1d7253c0927fd4dbd43ddfd78a6abd7ecae270e117d6cecae17d3e329a171395a82849a42aebd77c7172a7c4e72d68247c82cae17c9e3aaf090e242b0c46f4d81d1617c8d96e176a62c3ca11ad02cc9cc179a17aba9d09dca72b2be757bcca8fa175faeed30e4a39a7b7c82f5472281d3c479ace3ff2bd4ab963387da15739cab37ee9f1f9c509f52c4a2eaf0903acdfe126370b4cf69789d9b91b6dd3d35ebde32b876170e27cd66e32db6e521933ac7bef13a80da67586f49abc21ef838a4feea7cc2f142faeff33d038a924dbc7bef2583a3f938f24eba30df53d357e936d5dcef1ee77fd424daf550f5f537943d4bdfc3f10d5ef3049ee54422ea296e32277aa69fcb43c22798f77d7fa1658a945e714df9a2b4e739349bcef349d744acedd4dafc2f7f086b495b4729a7f6a6bbb0e7c7abef7d1c35688b53448c639afbb))
(br 135
(br 103
(pk 9 29 0xfae531b4e731cc17fac7e551e870f71232c5f8f397cc41f54f9eaeb1f8ba7314b2b6e7db5dfcdf7d75a7ddba20be5ac6f15a1c5c758769de693152af902fa2bea0883789c8eb6ba0b94d37f45211685f574bd16c79e7b70b415eb3fb6e8f1685f76febd40e824eda854fc171231394f995acfb7daeee95d3ee57f36e441631ce1566b1666f3500a79d3093a7abad6b58c3b2deafab46a7d96ac7a733745811add31f9cd5f677b63fbcb5d5f0ec8b5c88ff96f36fffde793276d9bb7c8b38876d778d19175e5947f18f4c4c19f41f25da9f5f6c1f9f1505f4e9a9f1d7a05febae82f868d6b72a8f4ebf327e281d1b27d463cfa7fe51480d46f5c039c9cdb772a3f4d3e84d33ff9ab00d83457983a8be9f9165b8a5ea7f3b6240cbdb39916bb9fc1bea4062d72b18c52c841cfb7068a932d7ccb72a642729f12692cb779f83ab452f276d89cba77d22d3e826747adbbccfe4b155dc1afa5b8a5ca9fab0460d3efb1e31174f)
(pk 9 30 0x7981e39faeb05fc84ec4fb773cd3c7e18d3d2e6758665f63c4a31ee73f94e69a84bcce798d451cf631f942a10eacc9f7776d1560f6d49cdfd4f5194be92b783c7b93a2e515189f865a894d446fc96a175e17cf182ec7e87e6b105ca3e92da5b41afcc7ac5a85ebf75f9a11040153d063f5abade6e597846f9535097a916bf4bcb439917449e209934c4876f53106f21398a067e93c8ba98aaeee57ac9398fb16b4c5062d6752e4b9f00ff3fb26798e4e2f516bebc85c9e3f3d0ab432f96e0ccbfe46201ec682cb38ab5e72fa789e524bf26513c9ef8d0c682423de78dd0f112584c19263b126f25a9ee2b1b0edc682d392c41f5094d5f63197b8a448539950e2db8a56f73cb633e4f72aeee5dd14c59665399c6a6ac37d91be507ba73e2a9cf6196d3569c5264e5511914b98652cb5120ed1b1cd882961dae59e4e67a18f3ff75c7db4d7e017cabe0e54d775a9cc84fb5a9e50f98c92ffabb6396d65947acf36bf281f068f3cc566e274fef9ae39d5b6e971b7d77df9259042e4f76c5a397f))
(br 103
(br 117
(pk 8 29 0xb0c6177b2642925b2bdc7b57717b887ae105a575da0c340d1f3fd7a41cbc59caea924db493a6ec04695ee2c5e8705abd2662d6312705860c5fd66db553ac4e9adc706af416423d0f5ee5d87e7cda2b6edb75c52eb13bfccae33018f0c6bdd67b8390ed72a90129d5e3dc4e41f593a3520dea754fbe96d14d38f9ed3b5c59ad7abb13e587b77b2d3bbb3587cb692ff7913bac0b276bfccf32091b71b94d6daed94e4a1f71de42f13a3dd6435d)
(pk 9 30 0x7d7635b8c6b9a4d9b10e0cab3dceb17c2a8255d1157e683657090e728bcab8f3af685cbd254b84aeec46220ead8c3b69c8537b94ea9ab55e82c86ed2e01448525bbc832a3f9d52094b8056011e29bc3af1042b3a7eea23c573265398fd02f3c4e57fd338c378c64dbf988ff5d2d9097734ea4de9aac2f96ee53dc65411fc5dbfcd8aaee1d94934bdf5c0e7155a0d262f7f25db5ddb0741e59fecb1e23dcc42e975ea89f9ae0e3d758fc5a17bb64107e6b794debb9162a43b156235a08e7263ddca2d2ae6a7d3cab75f99d69ab513eacfe410749b5c2f0761f3064f9c6bb631831ea4c822f73c44f1058a6bc82c1ae385e3c41797b8a9575e69b2da7c5d7a0fccb2617290a838f135af4b67bda254d01ac75eec154b8713fd563995069f38aec5bd75742bb45ee295eae72c18cbdfac2f76b0f1caee534eab14a78527ba6c54ab93127db20bd4fe5b8c8a57a7e05d8f4cf5dacdc2a53ae4e2bd318a72c29bb13a5a55ad67c2a0f34ab4d9ff77e608f0b2d1af))
(pk 9 30 0x7a83b191b60113bcb1b1925a5cf29a79086ea734bb1b3cb592d449b425398bb7f48b3eadd2937b407bfcc62badaeed9c41ff3be4d6fcbc7e23679df551f4ea12f525b9453aeed905fc03fae2b6a3931835569b8aeb79c19053ebb313d8c8fce6f50921fa21ddc9b2481c0e8e71eb47c942446fc92cb735d56477592bbde497729f47c1886553176d2f214f08e65c612976d174b55e79803fcefd3e7b2dd34820dab09d1f5da9bbd5d478d7abcae799b5e8957e7fbb0ab56c4731f1ff6b7c7e2d3d2ec4de4ab796d7344da847eff449fba68aa8dd9cbde32194b0cf90341de5de327303dd9015fb6ddc3215a24b20eeebf1eaed04f2da7fdf22f5c3daf3eaa6eb328b47f2601e2b1a9bad48a9ec6c96c061d8a5db4f8f709e3dc8b7a8713bb6eb4d6d792d1b62f197a5ee07a122b11144dd87cfebf498b811e0dfe5beb4d7751e28f6d5745abd11db43d35337df8a3dfae5313fbd5db1c82fc6bf25aed5e93cb)))))
(br 77
(br 127
(br 153
(pk 7 25 0x41219ee69c52c7a1756827d2b7479b7ef14c4f0e71a5584fcc5ada69bb04c9e9a88b9e7f39a50ecef7d14dfe5b1fd781f2cd264bbf52edebbee5095f7debf6dd3b4d2d9c6a3c3b14cd60c7390aa167b0eef4799bdf93b07cb37594a9fe44cdcb3eff33bcf42a153f38d4f83b2d076b7110b669949b56d2e22577d684ee13d9ad5a2e07da778f5ba4b5692ddd9)
(br 193
(pk 7 22 0x17e732722c5afa4fe72363f47967bc0af645546cb167ace1cf0147937c64d8992faf0e39f645cd6597791ef72628cb33fa493139643abdc6ceceb4a3ca31f7652eec272eebc45295625bb3893afa4dc9bf9647da1576ef7c0762fb22d58e4aaeabcb296ab6728f9449ab0e6fd7693479513d9c52ae848b4a3cb)
(br 209
(pk 7 30 0x6b4eecfd87d56590e227d7b0d45572b4e6f34b9b2c549c7671d98cfe72db66977a6c1cffc62728d5e1cef9771ebf0e50884b41333d5aca62db6d2f25b00a3c529e394a856ed9627072dd9baf155b3908b57f5ee071567696d0fb8d3671a15ab57aed7e479686f105762d152da591d9f62622ab71d37)
(pk 9 25 0x57aec84bbdf01bd7f3e9787764df51838842e54be8945acfd9328741ca32d3959c2739476424b618f6c85ca35e25f9ee0aff93c4c7f5790133d5f61be93a9d87c26719f3f1645a15e53f5caf1138565e0913275638713f9f1537162c84ca954b396b1ccb9f27fa37185c13930a952af0aed9a31fe7e67866f64cf0ee8db4a8f734ddac73685c7e9a0b27be874cf9f0a898263e0be9dd4c17c33f92cc6e322c95f4e60ea784c8dcf84e1cb254abc1bc6b5de728e6c592aed23c5c3acb0598c927f57b3aad6192cc65bbf697d35a4c3ee51509b8d177a98467c3acb0be9a0b28c6d2a5865bbf27426930fb941cd6237f1c2ecd2da6c63ad5b4cb9fb21d2c9ee4f97bcd6766eaf7db2c3ad24101cf8f76196ca6594bda6f127ec727db43794dd281d3a59e56f946135baac131f66a7bbdfee3aedbe42175a9287596da9b37e3eba559373ae41dbe34cfd3d788f7658a9217289f64e35761ff1dc69b6d39))))
(br 125
(pk 9 31 0x7b563271a4a5b8b48349a3c2e3f75927f4839f03b11e229ce797f0e5372c0d0bd34951e3dc7e933cfac2fa4601ab0ae329ae799c14e39b319f3ab10fe957c71699d29568233fa30c89815eaeba1593146499c8bc3d6749f904f6b2cf3bb1e7762e7969a4cfe1709bea5e394faece6cb6249928d2a973f1f56c947e1738b4c7b85126e1493f3df20cd6bf19495bd5d49a5e393d92572575d454ba34fb8e9b9a72f90b972c5b4cf9639b3abe9a2a1cd2cf9b87e937983b2b7c132d74dd89e79ab14ad495ea2d6973d7e733daec69793dd59c8cb2df426978fc93df17858aa1fa3c3ad53ebf0bbcccf765de9316d27f2c520bc1d1ee3afda42ecb79a799f7c9b26978f5fa7225f3f902727cf3cd27b7ef13e71d2f522caecd14dc7778f47ecb5d85db5e4175db1252ae0c4f8f2adf439765a4f9934efbae0c8dabdc5306f65771c1641274c5ca179282760d3fc9445c63936d658caa334f5e0265b6bad95ccf8f27ca334f126dd85526f33f14b7f389f2a1e9f956bb9a4d5109eb3cca45a2682869f3bb47)
(br 143
(pk 5 14 0x2691cc4e349ef2b29f03e756b2d5d47927e6bb)
(br 89
(pk 6 19 0x27f3a6c54cb4cee27324fbc1dd18cec309933f0b51c5b9e95d49aaca93e8531c9c42c4ee3a6eec69ab7f8c7769b278bdc8d8f4a39e7ce3251cba899951ecb79)
(br 123
(pk 8 25 0xab5a92e3975f18e61c179391632df2ace675f1be88da5dc0536af897f846b441528a739c61139089682e51a79f78b5ce7e08cf9de5507d6d263169d4e64aa2af74f92768a738729f2360e732dcaa27105da9bab09a9c8a5b5c79dcf619045a5b85e6e28cbac89dbe4f85bbd8d33fd85aa20ecb8c9770e3f77b7d464d8fc5a7a55b4b6dcbc2a4b92f4be692dd0359fe99eba11df25fec4aa26b618866351b37bb01d0ef30d4b4dfbb0b76d9dec691b09558d6e659755dccf6d0f976fb6189cfb2d2ec34449f1eadf498c55e9394718cbff31f4af59fc3e3d5dce61cb1a670898d5dca8f4fcf3df168e72f12fd94556a393)
(pk 9 32 0x69956f25bcd35b6339479067e3ecb663a74dc4169f1b16bc6d165849cd9ba3c127ea6e2dbc5a34d22d790de537292b47614a110edf38f772a5e5191c23887c871f96e8328cf42972dfb8c1fb8d311569a3c8355f58b47a72cbca369fa3987ae7b57d8c904b761bbd6f11bd45564771b53eb05b730ca674c3b0a7ef39c9c61bc7a9799c55264157bb8e65778f41bc5a8f51399521135834cae32dc547fb779b20d35b3169d72d2757dbbda3487389c83fabfeb71c33ca9f9cc2b1e15cb08a3b8e7c474ff3c2aa7d7739a487c4ba389cd6650b671cdd85daaf9bfdc6da1c1cf9e59968224cf8761a98d777194639bf1616279d742f1f81c0e3fcef328c8eb727cb74982dc617afda4777c3efcaca7c3f1dabdc85cacdc3f9334f56118fce152a34bc4051d3c5b977e69f7f))))))
(br 245
(br 35
(br 118
(pk 8 33 0xe36b905653c02b0db7076648b7a83f72e7dfb54d338739cfd2f5f83c5245946eb718c3f527eb8eb6839cfbe235d9ca5a3973b80bd576939a4bce6e305d90fc49ae8a9f7789d763215d5ec4d74520848ff774cb2ce4f16aedd684670f9059d0ae4fd711bac233f0cf8d0ceeb1b33ef96ace2492848b7a8428e023b076c62e87e1e7ee0fdf075674e75d798e13f9f4d345a3959f27910d917126c9cc7227dcac62e9cf4cb3c6491f0bbec231d82ee77105d9d37d423c33113fafbafe38c1fcfae23049f9dfea59c6cd74135ebcd7df22c73423ff908c5e6f08a6b6ef56e9ad5e71658b446df13eb432846f9171ca9abc7e23935d964462e597fe78d3ab6c9041e7155aec851ca15a64011c5613eeb2017c6d1)
(br 209
(br 167
(pk 7 26 0xfddc70f9cdea9a8c84876d209d7d8049252414123a7dd5bc9bfa704e5e8f01e49c7098763e0f86c0181e3c41bf037d7cfae62ad2b3a9f5c9213747d671c8ff55524c1c5c13232f45ad3766b99d5dc547)
(pk 9 27 0x6a6359535c5bd67286f210733c858de5bb4cd1c529c8bc75fa6c695c5588b78f16e7e67cb1ca1d1c52df11883ce6723039ac51d5971672620b1304d7f7a03afc1b392e2d3c744531b8be3857ca6d1e45146467e7909aae5ecb2f4718a8ef8b19ce47b133a3232a8fccfe5963e17baecee3462dcf8bdf0cf2be4e67af1c2b1e213f37e9b8272f04c8c3f2622be2c8232496b3149bcb2d9d1e0d87c5c62116b0f86a0d855c483479aadb8361dc70e9c7ad5f88bff08cedbe9b2b5c77b33e5815ce64c2e1c62a38cb472305fbe00845eb85d968f3fabc2a2dd2cf7653874f6ef679016fa6c7e2d11afcbf470708f2cd32649fd34a2bad552ef55b111d96df6576b0381f5f388ac78e15222d2b7b39edbe3fcb8999ccfa6ec490e8f08b3cb7169d79dbe7b37f2d36672333b2d77bb0e49ed6ef08c3fc7e32ee0e95f2793cf581d1d96cebb17e12f493640f15a7719d7561fcd9d63e198314909dec43f22a398bac759634916268a546b69312dc2eef6588ebd267dbb10e708b1d1d64a7fabd2ced34d9a6ec39d967699365854cf06bb694dabcaaeb65a4d2ffa1c43de8c4cf41aed365565bac5280eb8465ec9b2c478bbea57))
(br 66
(br 153
(pk 7 28 0x479520bbc38fdad095d8223a6bbd3ee37976437a9fc20c5d2eb3bf68a52f0a95da12a9ae12b255138a52f3fb4bbc4c53349a75c1d8b564184c4b13e92d074832159fad27f6d1d9aed2bb07ab4525572b4f96075ca1cd6277592c5c8afbbe5f83d787d96805695f9ec52d491b0b93ec9de82713bd5a7f0913258e33e28c529fdf5782a5b76ab23)
(pk 9 24 0x16e913c743dd6ad348987e85966227c1b8c7f09dc5b44ae375f7926ca5c8b5a62831c44c4784cc62959f054267e1c594213a6e2c96a2f28239f27ffd5bbe16847c66d71cf9d6242ed2439c16918262b0c527d9f14dca0a96a7c2e8a12e37db224b8e4eb94534f0ed6856f411a7848a87453728f93ee385d081fbe6fa282c3e13da59632f27c830491a781f389e9596691314dbe620baf026e58acedf216971abce475b8c3513236d2294785d5e43264b88b2c23fa454adfbb19c4caf71cf99d1427a4846ef59a9d79193f6413fb27c267209cbd7b5622e71cec976837f33a0bbc849e399765749172cb37e27f3939be0ee8d8964b3a56e6deb33869f0e2acdba427f0e2775a7c2ac4d3bf34e3e4b1d082acddf141b2a8c6df2aa6dc75f9113bad5ed22633caa05dca4bbc0f7a2df8e8f08e90e6fc853639b10a6ec3e6f84df52ed3419316d72dd2def6d4a49d7ca19bf0aaa925c5c73122927384c6528d60120882a78733dd99c9d2e47a1abd7))
(br 40
(br 108
(pk 6 13 0x3cf8db2d24f33afef55122cc033798de9ce61fd2e38e376654c357a9cf8c1333ba447de2ee354b)
(br 248
(pk 7 18 0x9723472deb6e3a6c2d564b3a37794ee159bf700c25fe70d68b7722386cd50ec8a9a55956138a23694f06b5bf3c9618b18ee02f3649bc469f38518f9c2eab5cc93bfb7137dbcb649415fba5cff70a790f1abc20066aea4935f238e14909fd0bd6aec51fa836fe1365ede1205e97ee5bee4b786dca00c2e005b7b1ab5f6ef25d1)
(pk 9 23 0x55bacd7161ebf20f1196e34ae236b49b7cd7e38a64f9f87ef2e39885c9efa1cef11a38e2ef07ba333c3e976a66240629444f762c859fc9e6a87ceb131abc255a9cb913b852566caed24129c3fe4d629a4a0aa2cae4f13bbc2f83d76ad059057168b7e7473464187556bb4703b1438aa0b12d6c1e67a4d243e4627c4c16ff28d2f23813499a5ba4c8cfca9563f8badf233ac393e8e099c9d7e49b1cf6e49add3fae35d6d720d84f84ab6d69c1e830765beac9b7935db39507337c51bf8052ed398d00a9bdae625bc2feb4425f8febbc96176f87645815d665b7f70b181ce5564fa6b647f2d85dcda77b13c97d738c8dbe62155b3c88c5cab09ab42e0ddf9674fcfb1ccef26011c2ad87663425eadd7f27c5d15a413323edfcb69f1484a5c65142e45a79353f8214e61da4d5a0d862c82acec9f7ded39658040282625fd2ba6b64c4e21722eee2798d052e13e2acfd3f851b1fa9677c2dd7ccf3c1bdcc6a5f8757)))
(br 27
(br 248
(pk 8 24 0x5c4ed4d961d7d418829b9d26bb20e6f1fc527e4fa125d57cf04e3b216727572f50b96d5693b2092defe264f89f7c6d17cadb1c46f5d93a2984c435dccbff2642d5c52ad5a5b8f166a96c46f5d82d27c727614d575a4b5d96101e3f6e5b4982d281c829c28365533c0e2dd5a771e55df917bcbfbb027946b85af8564c842a67a4d7e1627e3e6f5c3f16eaaef211687656b6c50ff4e1fcd90135c9d5edf390af90b42b562992f5f778d4c9dc2ff0e837908f8e7fcec2ecb4502616df4be4ae39085dc20d92d3b0f23f692f760161ca84b49285d65be427e8e0e73e0e5b8d4a37fabe6a96f584549e632dfea56abe2bb73d648492ef53d64854760f0bbf95e171fe48fd6c4bede4cdd57f9eb)
(pk 9 25 0xd2635b4b98d12fda7ac9a49ecefab2fe2231abd9d35692cfd2bcb4599f5ddd62d18d3dfcc739e80227a59a73c95ccb228d2a68fe4bc63c5876ec21a9c7838066b59afd6f79b13beb3ac383c5a40526bb13a2b8ebd7b1adf427ab499c9af96118a98a0d961d09b3a6d7e93212577a29f93651aac9edd120e857afc825f3d9d2111a79cca357aec51ef8962612cb470765fa008c7b30d424bf2e8017752c63de9b0976429947ff8b3c021bdcb088848ffea1aa6cc02b697398c63b31a4583b9abfccef0b4e32d52c874a98b426299cf23498358a2a88acd37536719e6a321d6fc79e73a0d508eb9ae90a9bbcf4b06f773c63b7c5355afc72c6568230141afdab426f73edaa1997451498d4f0bae79f82b98da4658dabe4f73db9645bde3fc956b9426d4df6568b81f14937adacb233af391f2611a2dd9d6d4c5d4bd2ebd69eac9f278b6bcaf36c95d89ca9c733d3e637c789cc4c3eb65a4cce635b9569ebfd702d95fdf5d661db8ebf69cd6af4d89dbe7249aadd61f0bf922aac9f1692d7a46d398d8bb683c855e7dbb128e2b6dd090b89a3d8e0b))
(pk 8 26 0x107ca7a4cc48e171ee1d84123bba9bb94d35e31c11a2da57ad74ba0cc526bb1cfd18c6a72b4f2ce020ed5ba652b98d24fd41dfd862ca9aaec8efb38d9082e0ed1dc2632aebdccff10e9ef9ae7d2327a6c5a73ec8e7be27f97f18d644925a957c443b3ac3a7c537d88c5bab210baecd3df59636efce279cfb29a8b472d254d9de5f61d6b8498d4b91696451151ec90a7d36478783a723f41b4da55a4fe7377ace8fca4c0ebf7d69d71c77cabafdb956f27f4d5cf69591cb1b25a5))))))
(br 7
(br 66
(br 113
(pk 8 25 0x166e652b273251215363c4259c8431599284ebdc537abd852f10de25dcf897b1c522a4d3c7f9739556415914995bba645fbc66eadd8627b4acbe8732677aaaecab696b4b92fa67296e392933a2deeeea0e346af38cf7a5bbf88221e365fb2299526ff1d8443e1d82cf69722d25c64bfd928e7a608e9b2b2c73bb4f811abd3ce5dacef885864f1211a2514524d5aed8c9f45fba7)
(pk 9 30 0x6903ec887149e97138a65f9c2e66b19138493da982c8c5dd9279517646bf2a9ac3a1713870741bd4dc1ca33f96e274ba0b2c7f0eac8f7ce433e1f4a34a35f9ac8d90472d4d776910dd189c23e36705b2f7c0733caa6bce1d62158337c1d2ea6e32267d9153f948a03c8d64132b3ece296f8ce8dbe9ca5c11dea112748f84591a2968138a7f1187612df6583da7418b4384613451709c9e42e385d9c527fe51648c44e387316571385e5e7e09a7c449f1769826c5064f87826a21d1215d3a5c4f290a65e7d81c8d2f0b83ec821cbcc043ee3df34aca1eb05e38c47ac4c3923692116fbe1fde8472f0b84f97c78724fe3aee4c234509ce52e1ce7380badf62618b69eca739bd07d583e5588f5a3da70b8fe1e453f14cfb13d9c9d77b2d95c5e555c844d3a9c3fd60994cc689d1e0f2a45df16f06bbae85aad4b91b1caf43b38bbc9e20feb4ebf7785749281ec9f6b4128428c3eac0f1310e28efd3762177ed07796454fef85abd9780ff4d613211704c1db1b5db74248dd92347))
(br 118
(pk 7 26 0x399152f07b7dae2227eccd1674fc7a619679bc9faf396ac8472c9212303b7911aece22d6fbd4bac32120aad8db3a27b9fd83a698ec5c233973892473e4fb1558741d8b87deafe2ccd1965916ce905f6c02176190847561ddd7d93ccec74d2f29d6f5dc4fab34e4c0b3229095d89f34e3519f64608f4cc733eddba4de516bc8fe2e42c620a70b3b6f38d1)
(br 209
(pk 9 29 0x6e8cbcb8098d110edc60aee64b395deda93658b7177184b0c52af3ab3a537cedf2ae5c96e0228caf49b3b6849c8728ec330f8c4e6f13caf2bcc92dc066fc021925abc3b22c24ceea61e96016bb8c75e026381cb7778e7c6df630cb4bcac98d2392ce655111d5d8dbeb8a3bb0a7c8b49e130bb9ccf3637c8ffcbdf1a7291f9eac3189b8ecb5d91c3b398571fbd9567d5b8b5e59c78bc6e745b8b5e45c2d28c9e6331a2415fc25dab04c98b59de43b973c88d97bafe1c9142941d719d04453c855e670aedfe50753a419688a8341e383a2dbf2b51c97ab48e2e41b3f9045c6cbd70b91de59dbb64dba5d95c8232946b0ce67dbd36a110d923d58ab3907675fb8c8b06f14946cae4671b2c8b5dd9d804c6518a55e8b77a631d20e2dd95593a9b41946318bc61ccbc2be47e6bfd0e8b446426711a78d7e313083be8f08872ab2c5bf1cf2160dee9667231c3af64ff80238a9cd7758995bdff638ca7eb71c93d7658fd4ae1cd88a91685a54a72afc9577e3935f8ecb0b44d2f11d781d1cd720e2844abec3e4ba9cf2d7e3ac91f4e2028acb5791c8b4b9c6ec69df6bb47ab41b635bc8290a0092dde2daa94e47da38aec8b1eef65b38bd1)
(br 92
(pk 7 29 0x414fe983b9dc69afb148c75e07fd04283bb72bede21f1a31c31e9d5aec63df18dd719dd37da5de356f31b983bc04631d9379c8efe178d0ae3f316ba0da71cb80a533d909957bac312b484df52cbb559f5af9c471335ec8f6ddff074fdbe23f97f)
(br 40
(pk 8 25 0x9ea75bd36324b00a54c2a7f465e5cb34c696d9d1196e52bfd2d8b79c824d1303adfbe4f0ecc6976cec536278b9bed7f26df75fcce98d9ccba31c214738a7a99dfc02b75c6f24b099bc73458a7115c8031e2d7a6a8637f0e4b0c589f66e118cffe34df55e7428d18c5da713ccbbc8142fec3878c72325d7a8e737d9062c128b18e0b114de32f53998d69c4580a4d1716f54c39d3a62ca71100a12296308a58732f4407ce98d355e3535c049659b1ba245aee45177a847deb277b99142ba6aee2ab2b6d3a5)
(br 27
(pk 9 24 0x2ba52a6c02c6c5d6913576177a9c3c76f7f3852c250bfb12f74b2644ba72de31d163f8ec7f3bdcc96d38bb5a1a5ff3a1d86c7f121758c6aff815f4ac9aab320a59634b3970bb1411974c927c817b484b34a13bc9290ee8fe964bd15de2955b1edc4a674924d7b8efe321722d6e5e5fce8490954af398c5bec2575848b20a479907897d6d8cf22e0bbfd1c5b5bc52ab6d7923fa96f0ccb895dff4294295b6f25d39260bdbcb67e05f56cb9fd5f06cc60b7dbee4be8f092c270a4bd680358b796bb5323bf706ca99aaffb31a5ae9534ad00c417d4c6177d8cf7d117a1c235d8461e1d6705f481f26af03eacab8365c78516bcfc787d564e4f968bfd74185f24c572a886273edd90535b684ca8e35f91abc0f9c23baa47fd72e64d560f08d9c5cdfd3f58941dcdee3b2d7a8029355bf7451568826cd5ed39c9ae1df24516b4e594a69e6f5796cb22ef27d2a1da3d8e09786cc233852a585725f5b00a318be18e3b20559abe31d0076e6dc7f4a972a6cb21dd37497367d875b76349b126903a5ff98d863b18768a2e7df79359dc6afbbc1763f51fc97648b35270f7abec6c3b037b19fd2ee6d389e6757)
(pk 7 19 0x2a174a992d3dbe7318cc709f770ba54c3edc7f63423658b8ff644ae1ef13c481d6418b4b214513b7deadd22ddffe6e9fc256736d38c66464aabc2a0f9cc5de0f3cc55d85cbb2336ead731fd5aafcb2b5081dde631236ee7be096ed93943aaf196faeef2697f1fec8ec41216b8a4e6e024a7f597909abd3)))))))
(br 118
(pk 7 24 0x2bc821d23a5ef54de234f71b1a683c3b399d43e31fdb0c3a9791dfc8a7e45dd33dd8bdce8a2307afca323a5e32bb1fef95edf05adebf07b75c6d3a693f17c8cfa624671d1713d08468af233cf017a6196ff3c931778d709fcc336fa632f53a90c93bdb7730a589b74ddd35d2f39e639cb866353ec6ed6c90047df85a6f538d1)
(br 209
(pk 8 34 0x1d6af2c86d55b24f1e21d368324fe82c3ae2d9d2e419e2717796eab68d47aba9b8a2dd5655c790133ce3a57e1054bc547b2d2035fbbd2f1f2ad9fac2a156213290453655fa97953ae4bdf166ba4d2f27abc378f5934bf7c135796e09e9518e555c54227a08b7595f919267e4bc5c27b4c55590a39b516f42a8e81c3e45e328ccf8369210d5416ad7a6f9f75c5725ebbc9857d4eb5395f7e073893bc72c8bf90864d2f55b4e7c5a3c82518b2789469b4184c1bc1d9e288d5e17bb)
(br 92
(pk 7 22 0x3afa0ec31fa5e474d5f83c9e79b2416926b3bf85cfb1304de5281c54a6e79de8f2cbeeb8a33f13e5dbe6be703fafca1467e2620f5eba2cdab9e732f7492b6a5c26df4704d86dbbbc2e09e79b14796bc19aec596175f83c26e791ebcce674d41afcd715aedd312110b984175d1e1c8a1d0f35c9d7a39a389fced79733a683c8ebd13ab)
(br 27
(br 222
(pk 8 28 0x1c46ab7016757a93672128d355915ecebd6bb7cd252f51fb19f66a0791e29150ac9159fed267ddd88f2f6a08f6a9355b5d3cb74d5be42b231c214b334b54b25fc9648caaed5a930bbbda7455a9c48b0ec6398d2ec02ae92f7184c96d741bc85d5a9369c13974f1774faf212c98eff3cb3963ecfaf448b54ec1d9131a7af5bead2d6ec260722d2e6343b0ae7b7112f6a1d09a6a15cb50e5d23fbcd2a308cd8b7643f2125f2e96f6e6debe39517c2e63d4b72db1b85fe5db1a13f3cdd9718d2c631d8b62b9777a73c966309b5dfb88d8d87629abb342a118ecfdfc5aa00a5f794b85ecc15f6eb20af35037ded4bd5a74d3852cce9c7bafb6ba696dfcfa2a734fe73e7a5)
(pk 9 30 0x1a987446f6741a6c09bee75c58fdf6e1dbfc9424b6460b9f038a6b2cb9a311f36bd4dc9f519569fd717f2e23bb2efe40b5dab42e0e87472ade48e175db3d747f3f2696f9b5f956b6f50c79723d46bb81ffe511231b460bf91051cb22e8ec127f1434afd68f1fb535da9b9e66e4c9f33d266badcd3157e55cbcaeddcab4bc1e5b870a7af4bd0435d7cd181d46454716f67899aeab578fe7d89e723f588e7e209ae1c3ebf2383d3e8be4f505a5cb63c9776e36f143cdb8ec74f5396de2728d76130591cb62d993eec92a281e8a9da4cfc8ca86beb2313acb2d6f219ed5e42ce4fc78037291e8a0f059ac43bb27f5c9f9723c67ea61a9ae432383c5357d588f6a646bb236a6edf57b5dca97af708d2c679a5f63c9f4753719f5fac3fcf9e255cbc466bd79504c85be0784a5ecb0bb3b5309bedbe46e55da28f9cae320a5eaf0b85d23676f90873ac8edf25f5eba11cffa452599790a5dca7e2c9feeebf690e84c1e9a31d523c54dc468f1f9064c27cbcf8b14c1c55a991646cc654d5d75bed56d3a29675d35578a4d7ce415b8851416e1ebb6f91c552ece838f9f57de8c6427f6faece68aa3b5))
(br 1
(br 274
(pk 8 19 0x2574661c50a4fea326d5883f23f14d10fd08d2175dc3a435d31a9e27cbc3fdf03b2341b4e118bb7facce429adbca1f8a93d5a9355aed9ec9ab81cd653956598b8e2a905afd7ae8ca3af03a06fd314db7669ce92cd5c965ddfb3aad072308ebd2e8fab87c53aa8742bd1a406f20f70594e1d5c595f0a274d18c527d6b466b1063fc75f91c427f3991c95cf1ee4fab1f79439c732d54548369a313ad190aac0f364727cb76b396fdd1d9d7)
(pk 8 22 0x7ba7f5cc41ebb1abcd318ae53ca12288deaf57f44234f2f57cd6e55da7cd3dddf4b5fb27c7672c5d722e59968a934bf7c8a7f64429a9787d26e5758b9e556bc42e5bd7a2b0ead316295dc4e7f0567d15961376ae9868215af2ad4645df23da9b8e415ec99ae69eae5e6a684473f0abd72adf21eb3570aebf9d21041ca88fd5d37a8a62cfe29799a62da2775ad49bca790b6f855e5f5772d7949b642b1420ba7ab07f7cb52a4d5d6aafbb2687d73ad0e7074ab344cfb8e09bb1efa41ded349f97a2ebb97aa304f651b13c8f0ba6d86fb6a5c7b2cb277535792fdf26f29be5fa7abfac9b9c3f425a9a67c85f6e58a00a2752d789c47baadca22ad0babc1d1c57d5b3be85c8493147f5d23))
(br 66
(pk 8 31 0x7b619d7de00caafa7156a5da99d611ea75671d3738f39b7a31f4e246973f3122c18e38a23b234f59df9c2e263fa2efcfb941d26478233da7adc2327952211f0a90e0e8fc1f5327ef5ca2909f7e5e729092ab5c6eb04e9559fd2f6fa8c0f5f88839adbecbbb16f5d0fb2355aee8320a78fcd396f9c4328c20bd62345078992f2913f94ab275d9508611cbd06aeaf1746e3a4c2e415db49475e5d9cdde0b34f2638f6e72ee7f632ad4669d2839a77dcf0b7d3f64bd9cab9f2a45bb4a4c4cb255e94f16738ecce599ffa3138f56849b59697fb0c1de99869e67125dfed2f1427a5caaac5be7afd70a38a236f8a34f93c850423291fd2cd22659d727c464f15979775e9747)
(pk 8 21 0x592dbfc8c2ee338eac63258989e3a51849d7e4d735f8d6629ea7fdf18ccaac2623e784874a3258b7f97f16f7c0bb21fedffe2ddc8b6d3a50c6167f0d8e140192bfeb4aa42a96b8c7253d82c268a32b3a42bdd3dfc8d89f35e57ad7ce058173e5b83c4b15deab1fc8c123a739b3ebc9ec31627e74639e5fc3a1fc2146388e73ccde7d8ecc6ce7f1b98fe1773b9e32c673df65b4b1feb791817b5148d8fc2651bcbe8ce90fff5e4b7be77a5ca99fc452edc7f39a4d9d73c7b9c29883172e6348a2efb559f6b46a806ef25ac92d1)))))))))
(br 35
(br 273
(br 123
(br 209
(pk 7 18 0x165aebd2a51abdae1229559922cab72cb85a0d18adf482e5b7b35d1c2d074bca3bb1569e8279ef8eb4f25f6427d27b2381664eb2a1246ad976188a6ae35bc153c62406fd0f88c54386427572481f0d8c0e5b4956adedbed12bd9aefbb21c685172cef96f144f6f8c6ff0e8c9c87225e6d2a20ae946be557e7)
(br 66
(pk 8 27 0x1e343893f8e39fe733d581dcf351444946dac3459044faf168a4ab3f8a4e7f6e501d3e5e71bbec8b21d6edd126540f0ebb05c8d9cc8465e86889c68a1cc42fb6ea67d1185546ab3996ed4d5a4042f98b6e905fa32ed3545df156721f91b485f746ad6d6f9389af7a8905ab86a815cf3e9916b7e5c4f3ec513ead64fe271fcb48bca11ac8b69b8d72e4fef9575e0e9359f4b843af7de70b64fac5dd2f141386af1483ae8d347561ccf956aa5583c4f64f516c4ac92f681dfc06fdeb2c8828914b7ddebc57aa24d1add57265d8533fa75cce8b2e21dbe6fd686a2361f918a8483576e1ef2ed2cdf7f01d44b49c132e4559112741abf2aaeef53fb48a473ae5969ab47)
(br 53
(pk 8 27 0x7dfa45a6d1674e6b7aee9a8ba975693cf5c33ee6f1f688b71b149776369fab1c9fc2d9313dae4df1472931255a594463b785d776192c73a43bd1db48c2d2ad231c2452733f96fab16fae7d9c9af268b64fa2eaf4168aaf6fb95f673258e45ad2758e5fc1bc9e4fb1e730da535b446934f8739cd2960ff3cd463df349491cbb9c07ed2f4c58a463b48e62df9e9b3534a5d9db8479aaf696eb85c059d2defe73339c8354b28eba299dc335c5a9a73e7a5)
(pk 9 22 0xe7ddc4b6919ab4d59ab55e93677a89efe0fb98e62e318939fde73c9bec92f7f39e9e00ac673de6a301fcc17bda26b9c80f4565de17471fe682cf34eddebf4dab4aa44bf537598a6b5d7eef0b93864737db8c237b64c6af6915669655a0eab450f98d1c4f79a5963e7db8e3dff4824f13f6e7f35d8c4e6badcd74b27f49af4dc17519e6729bc7d1a089a98d4d4fac1af99f6e67095499c2cf31cb4aca6f1f46a503dae92af05b8ebd10c2e236f0d56335c316fe5bc5bf5cd50abd00375f7863713ff98bd9bce417112d98e2d85d1c22114f4b0f696efd5c39ff6de7f39becc64b69c6c5b3be5c2cd706b8cd7d29a847340b0fc508c99f79cd2e7b737496ef690ba5f0a1184a6856f42aafce632df14fa2239152ab1b2085739ac2eaf0e256ae636dd3793d2e8b24f0a2d4b1499d364cfc476bb8ebf0bebdc3))))
(br 135
(br 102
(pk 8 27 0x1c41e0ed48363196ac69be44f32e22c4448c697a01154887009b08783905491e2cc66b57cd8556e169c51a6793385669638cec4584b2c653b0d9c7de638d398e18e432f5a1c6cdfba7659d688dd84b538bed7222d3a77eab79664ba3b5253a76b9210bc4eda6b70966715b3cf8c2d89b7b4e38ac8b93b0dab4df4b9100c21975cbfc24f5219dbecab22fb8635b598b63532d9ce7a74ecfbbbc73975bc229712162d8b0c90f9c2803074be2c2454022de030cea4c0772110d8c7428c6d4bee49e592fd6a5dde4212734ef4ce165)
(br 84
(pk 9 24 0x6745274726bbac730632f5690ab5fc9fdbe7291855612b5cc1e3ca7a5ce75655a118c488e62e56934ebaac852f5913c8ccbe7957ba732af4e5dd153ead22c87c9c33b090e375dbef263577933d2dad8ef52173524463ad69cfbcf20d162eb7c15ff07a4e59868dcc97f8c6bc999ca88f94d48c8e766ffdb925a970acd31612167ee498ec1e233b2b7bc15ab0f4472621ad0e7399e7dbeaa4510e73fcbda819d7594fc515b14e64fce23fa91769fc24b527a7eacfa3212a3098bb5d759d23be2946978f57779a6d3e83c31488d8aaace4cbdf32d6416294dbccb2723f4bc2577930a3414fb94b76fb391e6e049c7ab8a6b9538e7e296f90856f42bd66f912c8f4849c8a2e075faafcc2702fbd1cb24219ab67116fafc5246318ab4e1718a161f9178d7321ce76d7588c19db877640fbe0ee7622fc83b00c24584c6f270a00ddfea7915119165)
(pk 9 28 0x2adf6ef794b8549e6419fbb230ecaa6599a964964fce09d8d07be27bec845b41564cae75a1232f575b4b7c1bcc309d738d1e269095196e979f5a67c12d74b35c8fca2903dbe46094bbbd3e4742bf22bec45b74ecb7398f4e2ad49847c2d39944e498a88ce3de7d9fe673d901f5c4e172dd3e651562328cb4f566b8c6659d2125b3bd8fb61aae2917d4e66355a4b4b9f794b718dca5b9953164b4bb0d045238ff6f30b92c82e3691c9e8e50f644110546461522a8c82d229258498a48e447b20de7e25b95f65e00ac325bd4c6accf8259bbec2f9c1f4fa14fb50f427d92307d644f17794d4f0a45fd4b9f4c96e284f2af2f1a0f05f7aeb746c4f2964554c23421527909537a8a5a75f82ef69a8a9b6e6b95b227cbf787e72a6a54d67e98caff1c4e73719156c452e4b83188e4864cf56d568c7cef8b24efb318b7db9ca65ea71f92a697abe784fe6e17ce4f33e9339199f6e27938d356414fb2d4613cbcab119487aab3901f3ef893b70035b4edc222239306a2a2c3c64f7dcce67fbf20969977f)))
(br 127
(pk 9 29 0x1f44b468bdc45c7139aa5b4ca2ac357878b49b9c4da3765d83dfc5ecd28d9f7cfa9e0de079dfa4cbdf2527b943e40536eb56b6cf96c6f9feee5e7782221b2fec78b59c9e2f713b53758a85e6b0fb6a088faf2d85c4316b4955261f06f5c59016a6e8dca2a2cdc3f5b71106f2df9b689d3795c5dbffea3aac2d55a68533e8a1064d5ae613a6edc27cd9bc494f13e6e984e42ade78824591d34c9b75bfbcd34a514fdd8419f03e6aee27f1e593e154f376ac5a4afe79a287bf0c6f0e6f90e5e9a11ab169d77ed2354de92f1701f247e21b39cddeab75cf8dd257d7d875c9c69bfe67f8d53b6a5d1afcbf9f47aacb617552ac1ed6479ad36b408cbc1e3f69e64d8fcb3682ec3212dfac52bd65bcc5e1c5ba1c65ca1da6963a5b48e37a9f5fb2c4b5a5b0bb6a383d875e9fb39cdd18a42f79b2d95db57e6b55bada4a9f6bf0787fc74d1565c9d9)
(br 125
(pk 8 23 0x54d262b7442be524d3ea4a7132aee559eeb8f73e4fb58b451d71e83b8f964f238125b8c994e654c3b0e2e3af944ed5f989425ca4126d131258652e4ae8dae9a21afcc5de7d93f3060374b2cbfda97a6b8e6b12f991c5a1707bb02f66e7b4906ac74d2a66b6a68f5de923bac7ef3df23c5eeb874d9adbe49bb252efcc35954db69c6994e3e44e839c5de17fac9a6b9e3560717269fe7)
(br 117
(pk 7 24 0x1067929d63c9807b2aa166b18c9d94d2364e8866b4196f7a05a38e3ed8a166f5639539341f189cdb3e2af9893b39641a09b6ecb2d73cb5d3b835dde65502da7bb3cc9c83eb3ea165e72cb3906ab7548b635c393a790f0bef48e2765bccaa49ad24d046a7d03e29772645da17bac3db25b8fec447ff1276472af8d5e59cbbadd25e97a0f960b312a888a41e473f)
(br 109
(pk 9 31 0x2ff4b2cfbb9424cb622d59bd5de1dbe8820fd58bdcc5f57a9716b96d40f311708ff5ae9aeb4d95309658a8713dde6315f239ed19dd37605fea113d4df3805e9e9bc1b7ed3113da5e0ebd216d4dd5edc1f8f45ca9bbc5534879e0effa3f65868fae2d63b2bb1bc8085f759d64326e6a5c38a48f8867ad759f1d346653ee22c6f4d90117b8a91ce38bd2f3ee572ddc6eb7910c3af57667ab315fb6c19b4e5fa41659c9d618fae329af335f2c178f2b5f720d88fc1e7d1cd8c49eaad20c4f78e3537ce091917b308fa6eefad4120cefdbfe3ea5f114ec38abfdb5768f7593a0f470b4c6fc4190654ae4321fea6a5ebff279091f88b699c5d7f6f13d945ee7ab19556b73e98a1a2038f768a9cc47d26723de2f324b4b5ce67af791f2cd2ceb701f960d7132db71bceff2e50ccbc7798e711cd945c21b2cdbed3ec76d35a6d7d8b7d297bcd590d9)
(pk 9 24 0xf8e6e6efa2f534a0baccb2677dfb1bc4324ca9547f9f1769738e94ecf6277583a513e2ba72c2ecae9bb9767d7fce0fe558ab53b38abe655dc1d2f4f8f56e1287af57e63e467316d24d05d7f45eecae0f5fbccd83abebb7f10db5fe5b06c3e9d8a8444b4cc45ee41059e4da1fbd6996a54b731a215cb5fc18f295ba425b1cfe9baca273caf589a9d214bd5c052f075dc93656910ce17697e0b47b6a6cc4cf7a83923c87af96683ad33b8927966d3375de4d2f149c629236b71c6e93ee59533b94f69ae385f637afda5973f64bba787a2fd55cde44310cf9a4c97eb3347f1c90cb8aa9e0783b46bad1eb723da98e4f61789c5483b94b73c4b1c1e3d594bee53d8ccbcf3060e748f141e723c1c541e629a671f5fde839d23d0ab7524c4737fb215c02154bc529a341afd2e160f21318cb342a5ee0a5c6a8c6db2592a32630cb2946ebd318deacec6cfb92e8bcc98a31493d262f773da63913efd774bd0619479541ab)))))))
(br 113
(br 139
(pk 9 28 0x17e2dcd4bad53e8f213f9ef4929c5659e4e81612322715bb0713d442617c6787bcac81e1dfe3279a3c549d54679e233c94964212f54d79208cb948eb22ed9e7a0e4ede92e328f0707a4d7967397f0634b3d88cfeb0b255d772af83aec7b927f36e95ba11626927da312db482d7e8371c2b1e15f3758fe1e12ee473f54a42f326513ed6d9d5468e2018b63161901410a28b986f769d5a014f6638b5f52d9ec525be3609dbc96319113f9e1ccc71e98c73867dc69338045b190598ddb9cff239bf9b72d88925ecdbe03258c58c55b79fcba4905bc99e9fce3a31810b866197534c039c0f2e042b98c873d2e31e89de6bb36c9161ce492193b974989eb2d4b39a4a4ca176a57d6432e6399ea7ccbb72f41ce69dbca6a5c4f218e79c17c98b0abf86ad2cd6a19655f85a0207ab76a0ec3315689d3)
(br 151
(pk 8 24 0xbb03cd977e61f34bd8698c8db7c9b7f7d4d719e63a5dd79e7a43ee53ce0f530f4d376bf67da073becf585490995761e38d79fa9899c71a3ad21f4134cd3f56758632b1bc6a6f0f9ecd4e6937484977458cb3f92cbe8b62496a27f4d13369721e620d2dac728e5abc3d8328899def5ce05895b8e6d21d8e4b6db9ecfe695bb2c41535c04e6fb420365afec81a411310473b241fd02f492de4b3347fc025183eee71becb95)
(pk 9 25 0x2c252ed3fa4fd13fb8c1ddd5f906b671d933a3d9a20cb641111d593ed8e7d15d2ff620e908b8379a503a1f20e924b082e0ce3b207f6cf906241a67bac8313e58e324fd870f9ee569c52eff068861fb307db5d6b6439c758e908a4721d84949e9f1549df23dc1e67abdc6bf6959e50a9e475be9749658821d884c2f4198d47ac875c5fe5b7081f1deb03a74bd2183e0f360d58e0fdf85b71cb696d33937b6e9eb2da61da9283ab31ea2596507ece482f3fdc4431175b107cff0f03ed5f9b60c24fbcb2110b8a5cb3a47b6dce5b39c17b1ef288f69efb36fde3d993ec8fea51920fa0d5537736f638e8d3efc839a4184835ea7bcb0823abd5df49b5a551a15d63b9534f64d1ff22efa6c8e5b223a707d967b6dad1976f0bd95cc68d406d5c451e117b2189f2e5629a498bfb6fa4a2b741ed14a6249d1ae7a6f15b7a4bf577147e89c1ef35faef0669f0c9d8992c4ffd41b3ada227b7a826c642d367122399c4b0dfc13005f5496e9ed37b4cfe7d832a5bdf416920edd45cbbb)))
(br 127
(pk 9 24 0x273d9c451872ee26087c733c3e17a6c9a57e82d13de150986f32d3e3d6735904535fa6d7978b28efbf14628c4c3a7ce6cbc304d6c2a6513a6ec9364c9f1549ea67eb955aec5d824aa5a987afecb6f81ff66ac8ffabb4c94fb6ab1c6dbd22c91f927e87d961171172f8b57aad147a431ac7e1dbe8d41aa4b2c7e1d955c33b38576965fb687c4f5a38ab70e7c2f8f0644c139a450f16c3792b955e13a16f8b63296d92ce717f36ac21ac8a31355ee93564132d6a6ab27655c20de6756cd4eb496bddb459924dab1522187e352a9c45b87cf8269f1704e4c7b02435bf14cb08c857d10c98261caa92a10c7e272c2228f202d640b8de3a310e490115267b1bc2e714ed6c0d76e7b38889c28a91ee765ccbe4d70c2a7fd260d4483ab62a594d2083d564adf21a95cbbb95c6fa9321dd1fcb39f6d37eb26ad5a9b523245954441cc601d47344c63ab18f6e6df7d863dc9a3b15bf6590e12599ace8f45ba0936acb27b82645862c87568ec14d920a7e6e1ae6dd8b5153b0ed36755a7f4f8a482df0987cd6daab5d8f49794fab27f6361d98c65357da7d96dabb09a5896bc16d66694e22ad2a33dc5765df796476af3bc5c5bff04f6e947)
(br 125
(pk 6 14 0xd2834f9d79ceb49da15cb13cfcc4ce2e79ef8e3f9dd9be3f93038c6ad26dae8dd62a65f210d06facb13faccaf2bb9a7d47)
(br 123
(pk 8 26 0x1069e7212735d8265e2ab565abfd3f8a4aa7d96966acb75c89c1217ef1909cbfab5c8c83ddfa48bbe079a41b6aec96a15361fb6dea6bbdb7ce05a48cfef4563787d95dc75e8864fcd8fc4ebf26c741ca361c8aab5d87da59cceabdba101fd9141a0e1e05ef81e9b93e2fe6677d9f51b7014b8a5be7f4da8a6c980e1d12ff4985db4555a9f3faac2feb1cc655a7b59079fc52d222270ccf8465c1a4ba097620875fa0c4851eec32a8b56669b56e28dd60e8b5659df47)
(br 151
(pk 5 16 0x6fbace475e4ce8463a51e32bac8229693f33751885e4c5d60fab0fa6aec545a17)
(br 89
(pk 6 22 0x2ed566787c4e0f14453b4913ade46da6bb93e0caa9b2af38cf57d6252d33b280f8a7a1c44349151ee67b7c535fb4c5329f8478369f2427f59)
(br 135
(pk 9 25 0x20dd6e56f956cf6d5f9883cce8269b7d6e318f8fb9b8f1208f57b088db7c256e8f0e0e4828f46dca9e171486bce177585fe4f3e36973ca32386983fcdc7747568f03a392fe47eeb3cef81e29758f99fe956c427b2845456a5dca2d889ed3cfa2da7b2dc79e30f6ee6120cedd0b3967487d4f0b8e572b7acf3db5c2f539eda3f697b0598f78432388a5ddfd679b0e499df669335673f7c46d65caa6e71acdce351b6bac09832098b95649f3903baf3fd368b82e9f67424fe901f3e4f28d2efb21249f9d75ef1e36fde5b759c4440e2e3d6d14d7ed23e9c5a770a7bac3c8277fa90625568e4f86f0739f7ed46a7cdd6f53ad04cdf38650854fd2e1520a395bde2dd645c4ff4ae4721109fa5db7312ad6f5303cc55628fcdb749be43e4e1318e5a48fe339849ee98b655c957c7e0f0bbcdfe0eef3eeb785bb35bdc55a56cb9943971893d74e4b91a3147d8755a6add279c29057a99ecc24443b71b4afcc5641e47157f)
(pk 9 32 0xcfa24f16acc3e6b5bc1bc53274c5247baac62976dbf6fc51b51ec8b79b3e9c964a9544e11ce7a42f25848a9fc5a177dbb0556c4f396d07ade273f98aecab960e3de7b0691b6fa4c515314b9544e0de427e37da43e4131cb4ed76ab3a355ed2aa5c844f3e0a8382a1c7cfb25b443249c56f56e59677cfadab7f7c51bed64fe5904ca2710cfcfe2384ddaae0cf37795b762ece40f06e35375969df09558678ffccd6aa974621849066c3f1f6d2c99efa2f139b7c85f39157a5516b2df6c32d7483cd2ab2a87d868e5998b3e2cdb4dcfe678332cfc24ce9e4fa114c78da0e3f70acd6f113d99e24c1aceb629c5de6271d583c3e17eb00f1c51c5cb71c89e17c182f659513cf7197069d09f06bbb1bd7a17e302f4f56b8de6bd67856fc07fac40f4a512189e5307346ed862799ea35669d1a65efc53f954caa3)))))))))
(br 113
(br 139
(pk 8 26 0x1d642d31aef1454d4ea46c7b8ca7c0b4f99e3268d4f149a684ea7fb213e0138e5de5ca0774f38e355368ed74eb9a16f9d35e4275e4703834cf6d253aa7cfef29a32af0f27e0c51875523617c1ada40595cc4d528f66eae8c41e3a0eb9689c7a6ced392496bc27bf12b4e5c5ba5d3c8331f25fabe69e8b533d15256e4707b3a3fa8de642e520249294d16a45a707cf84338abebb6a62a69d4e2f8b50f3852382ce2550d269fc4de42ac34ed727131b9734e6a51cc4e3231f52569d127e9)
(br 151
(pk 8 21 0x42bb15098b52573c9f77b2af2ee96729936d12d4524215c5d51674bba7988904bc767d4b279857eb7eee79d131d230f974c72d97ab299b90988f733b76651539c5de90a5cc54241d4f7a9889e7b1337ec9eb9dfdadf5b5d69b6941b38f12ef379c75eea2e793467a0f699464248526e69066fd93ed9455ba32599a1ecae9017f79c87c97229c16540ec5e67af7817429672c8365759a7009ca83ce1ee1eb7)
(pk 9 34 0x3cffe4cf671d55487be8d4785e15cb6e111068f11385f2744f1d778fd836d07c4cf345e5359061d25bd5453494fe276f83452623ded9241d7ab4f3bf04c551d7d31e33cdfe292026785e8f35abd7710c2f93ad4c1a45dabf2389d5a13d241d9106b3141f3df2cda8f1e21f599fe0bf6b2d1eebfaf306b4e3dc1f0f28c9d33c4f7d03ddeb369de59cd3ad513fdc44628e83d8af2da3c4a3af71f6ee51bd5544a0ee75dd6e0e9c589973462f2dd5dd2495f4d6c35682fda272f1cb0f165d90ff1845b5352e6791c4c92972aa0dcaa14f5ef4d25df9e66df35e1c5dfe9544322b4beecafda74d28c1e62e332cf70f97e262913f940b16de53ce65aa6a45d3480ce353e5b11fa45d207623dee813f4263e293f8eabca81625cf6d5ea6534974b39b9f6a34f5e784a6f27c5344b37efb0f7fcfac627f4b0d37b9e4261faa8ca278884aa2146e6c38dd2518a5f4574c3d194b91b0f74946136fc1906d246d448e65076f947346d0e83779ec8332219739f346b6303e5c5177d209f1a6f0f44ac91dfcb7a6d16ba5dc52da7fb610928f193efe22a0b5a3fcb9a588e152c8738f33dafbb)))
(br 153
(pk 8 32 0x1762df4c5072a90484d28b561fd913bac8ab269ab6b792b4d3565b0e683644eeb791d03c0d9f1114c1db7794ecb61dda386ed5a418fb74b7967903b147eb569caa1de6d34f90afc7bad4ec5c198a45b2f2a6e09cd5d95177befe3489a6bac7ecb0bbc9481f4c3b34b9ab43b0b0da3448555b9efb8a9f25a5caa291eebf1eaee67abdde6a6e72b4d906bade53c0996f9b87f7a9abb2c9666aa8a49bbe5917cb23de557445e51d22ed17f34f10fc1d9f734aab4948fbb0b93bdba48cbbaf)
(br 97
(pk 7 22 0x6bfa1f4f988870627928b978a0d7a679166d9eacce1bcef11688ba8c4fbf22e92acf701e2ed28a114817ef799ec1e22dc612e267ab3eedcf33cc3d569e56aaca5d63a38afcaa67627dab6d1a9d5bdbf9de418a53fe76427d7bd48556b21f41c99b5060e317120c74d6bf10879e6eb9f56ef883078a3dcaa329adab27b4995)
(br 73
(pk 8 27 0xf2a874fc8d5f6f8344e6b7464e916fc0f11e5b689b8b5a65ea6593d8745de67988f9492cb830538f9d9964dc189d37385986f2307de7a99fcaa0b729e7be6fc1aee66f8617bb312ec5df987b534d98a76ad674d6d130ca7671495681f3611bd9b739ac1ae541a69889d2e33c4eac0791864747883a2f988ffbe55f981f3607ed10e72fc5cad67551143e0fac8f34d95d9ad7e0de6783b0ef9954bbda3dc33fcf8c3dd3c1da6e45e523e68cf79d58f61aeb2595)
(pk 9 28 0x71891e946b58656f3c5bf5afca2d3b18ea9412bbb0dc7a65dd05a51eab8a6549a8cfe09a791495d6aeb535d9fd56f3af70aaed26f3af10949a47a275d90506fbbe778a7382a8f3743dc6fa463c47bb94651713eac13af04d57d187e139313d081f38d4cf1bb0ff7c618491b2dbe1fdf9955a29718f721578a96a6e8c65176749dc581e236713a4f6e09a3ccb673d13b4b7ccabb55c191426bb9b08d68c1ae8c2f8943d26270b846b724e0caace1ad6f3655b295623af6f90f59f5064227a2d59579c7ba4c4edf2de3d229ef76418ca672cdf45634bd152af1705d56cf375d9a0989c95b769b7d96174d455695baadc6c32141aec54ba34d9d59ec85120c1e623f61bd7e8d64303f49e62e0dedf32c50f424ba7d312dd59a76e27157e68526a33f9e652b2ce4f1d))))))))))))
(br 100
(pk 0 0 0x0)
(br 224
(br 105
(br 139
(br 124
(pk 9 35 0xe787c94fe9acfe34e7edda4ab8ead15aecb5710367659a0a920591048c59cfc6dab966d513f8470a7acc848d166b60f31568ada94ed76922218b08f0a58fbcf7096c56bb8f002f8d4dedbb1b31a08525916d212924270b9e94ce8c597b80fe36c59cf19d1bc4a42627149c101ab561e753b4976d02b5773c8b51bf4c53beaedaba0533bc22b4938cd935a524851e4eeb67d0b69b0426be0748b754663d3e8f44886c85b5677099bbee214b4ee26f4b9a5b31bd2d3054341efa4703d0b696f6e34a123689764970afd76af9ed7a69cede43cbb9b3ead437394acd2d6069a424c3ea8793e7c4fe9db64d5b0fba983757d7eae87a691cb61d330cd7669e90bddb2d9ad09d563453ae580d36c47d92ad071515aeebc4f6998baa4f99e73250a2a1f2f48afd5a5ac94783f36150e31bc57250ae227ed51e7dd7242d67b31be1598ac8fa7)
(br 110
(pk 8 25 0x35acc2a4d8f99e7d5569358cda95d868d5e116b761b1ecac29e6eb44def6847559d79fa0dcd6d22b23c052a62a921e0b5d954cf67d30fbea6b0181f1e31a151158c73bb1b7565f18d3e4684f0aff9aa2b497b5aa774b0874d8d0545865f3614d0b5c95373c2bff863842bcd8a98d6193b4f858060a859a7728f29dfe5fb6110cfbe46315c0d179c742b30fffba9bb6c36b8570bd641621afcd6421c1d69795ea39542a569b56edc05cbec4ea9d55e92d68c532abfdc72ce3c8f9b98bcbe93bd7ccf02e7633ebc92476b056f48e3325cd2be1d2b5b)
(pk 9 35 0x4f2a66bb15baace8e5ae411e2ff76cd607e91ea8de085328b6960773fc6a6c5b61582129bd444b31a126d29a48d3870c92238568447bd19f767a0d76c42d746c4a1b8e79e8342c4a3e23ad8b65465615146a67a2b7712b9e4364ff3d8a98f4c69a320b6ec31c75559b1bd68c553460deee678715453958f5dacbb62f63c1c8dcdfd07caa673470bdb0c7a6569cedf3dfe0c5a1262d6d68ed43d6920cf8b57b2bbfe9b14eb0a8ed3eb11b73747bc81ffa1d590d13d9e2d844ad78712269d785928ed8fd9844d85882f47aba6bb16b2cc636543e9b5c5abe713585f249df6d9282cc43845db4fba86a9627b0c7a7b4e2117547bfc0ea3ed51580ccac13d9f759a8b5c2cf2468ea94636c3a70032be16ff4d8963eec2a554799e4a0fcd88d358ce68679571ca7496a64a7511abb3295e7)))
(br 135
(br 169
(pk 8 25 0x1a700baf87c1c7f7141972494c7a61a2cdaf64569da7c8974170a29d59d69cc6e51eb49ee25d041d9748e3dd1e0e5514da7b1cddef187ca7f1705c22c9f9594458f60b49318eda70b994459e8be208833e71453abcef9c624d3490ba7e7b1efbcd28b447b8f117ba6a4ca13a9945a44e8e049742c4945075facd1ea275e3bcef879be4bf94bcd4dfdfe1261a2c9d8b9e5a527bcdf5b620eda515b7319c7f254c9e1723b4e12653209e7e2d7543902bf96ceb9d9eef4ecb622da4f8b49ced9eab47bb1b3b672e325baa30caa76e36dd5aafe93dbc839dbcedd3a9a6fe138938d9)
(br 181
(pk 8 26 0xfd95cf622976b849162731980bb60e18c39fd63e771ae407b96a6c31f8a6b307876320bc83152f922485ed2c8eb9c35cf13e1e3925baaedab5648fa4920b24aaa4383fb52981c89276999a9a4f91ca0f8bc5529a36a6b3708fcd605c96b871774f0cbfcc052f6906b2d1c24473dc41f215364e8e7dae1e05edfa59966283466ce0fb9ee3bbb533b72edaf222b6112789e0e829db94b627f469f27f688b27676bb10530343e6e0def2471111c3d5d3165866e525a785a27b699b953f2ed7dd)
(pk 9 30 0x1d1806c5716603c71f7404cf18b5924347fff40ad48499443728cc2f1685f5f91d968f591fab5b471329c7f2fae308263e41b7a31e53c9997b7e1943c8b388c9f8eb3b17fd1ff83ef6ceb22f43d7f960bcd63f218dbe906e21b9e8f3ab4fb4ef471c7975a02e1ee27fb11314756a61ec829e7518c9ee2dd08edd1c22a75f81fa6420367100d88223fef5a30bda9090b02ce20dcb30ccad52f47e6a83480a76e15fa80573fe0b82c54e2837b438a38fc1a1784784b3ff21198146d7085f2cd7a1dafc16a017b47174179c72cd507969ac6d178fe1b3ce9ccab3708897a1e711ee68c1a11ff14ebf71dfe7e71f6f246518ff9c73822e26aa050bda910cfee3bfdb52fafd5f3dc78d525e631791c6b4f3a84acca2e21c6cffc334277edcdb1f5ad70e0f466ff058876d9c564adce6b20a4b5c333f0e16df925883cb69f27)))
(br 143
(pk 8 26 0x664838fc2c7b2b2d9891de5abb69161922c56018926780cbb9b2be61dddc934675ee4d88d1946c3d7d5ca783f618acc5369ed499416e249698177796238ad25b536bb73eb463568cda3495f5649e750feee629bce07833120d3a86af6e79959dc21db681f8669b2cb2d8fe3c633ed3779091176a32cf44709ec7b99e53b8c1a8f1c6ec56ce1d64f212073da8fd38acb49d43c7922c4bb728031ed5f670ef2622b51da202656d92511ee6599a6eb7bc459de331e2c6ce5ede7609db123233e6801ddc1587358fcd527a1aa43a38cb9615a3c6a9330f339ee7c3f87a7c677671936ee6c3dbfaf)
(br 97
(pk 5 16 0x31635e9b33c54db63ad1b9e6d41189e8c47cafd2bf19a29be1edd)
(br 159
(pk 9 26 0xc41a3852e1a7fb8a49ec3bbb3587bbd0f086927e1789c710342d7ead3d99e27d707f6175c82470797e56dd8681f8a7e34e0b4d3885f2361d9ad1ef4381ebdaf0bf2a75c46f7466b452eef55a22873f2d81e5313a8c3bccc1e1a6b4903cfdca17a7c4eaf4f6a4cc2f675c21aa485f29cd66782f0ebf1b7375db84d61d83e29a75da692d69147bef38f9e9aed8764bb22fccf940efaed99e21954d6274ec7e17c534f9883d3c5a80598b0ec3eaeae53b36d688e9f0ec1ba3619a7b3a82455685e275e9adc4335b106bca8b20fbb0beb929dc22983af41b13f87a42a9497dfc3eda6dad349fabc2ab6278f049fd35a5cafaaf2589daf44af29cefd706c82569639f836679740f789763e0afdda7d5140afe3feec342a2b89c7d62432bca627a8dc9aeca6db8f35d775127929770b478a8fd34cc6bdaaf43bb2495b1de1a9a234b64ad232b198a892e3b8b9c0f5e99e29afc7e4100a6b252d8f43b594d2d)
(br 85
(pk 3 2 0x33d7605d9)
(br 163
(pk 8 28 0x16a56b6b741c8b6774f5ca8f42b57cf4c68767b13a9beb8a9a67c38ddf73d3bddd5e4a633a9cf69cd37f042c7dff4dd1a151ed5f0b56a6c5186fa7577a6bc299e45d230d0b6b3bae4a16b36e9fd5a3abf6bb1e69cb8b2926373c2cd33269d7a7712a2cca7f3be5c431e6dd1a6d0e2efa7f4cc0cd1d34ebbe0dd1e655dd155a7f7f8a95526b453299259bcc286e976c9298cfe77d79851fe7c6647a2cbbcb93746897b6fa8bc64d139ae666cd718c66ef25a773a9a41a169b5e5a8f8b50d7f1fc63af3a87d366c977fb5eb47fddcfff4d306b28fecea7e3caf4a3192a5e2e71a63d4fd78cd1e8aa30970bd2fad71989)
(pk 8 24 0xaeb9cf2176dafbe9f1392cfe2e82a49fa8f2bf2b872576d3e679ae2a1d8e282ef2a6b361110a83d7c9d88dc9caaf7331859baf35c54163ec44105b6e1f3d8be28c925ad37c54ebccf0fde20c6c5db2ab607651c7b5f42fa6a3d363f33cd62bec55a392369b2551194d1f878a1a6ea8f2ded76c6462fe4ac6c96eaa6d9ce198975cd7bfdab95fde32df1fc7d8a3c553f36b5ab47ac32389c27480733ebd67385771d5a3d3589c3ec32c9896d868a41df2384ac72b0ad1433937e3ec509316e91dae2a9b250f))))))))
(br 91
(br 153
(br 139
(pk 6 18 0x3ec8d6df664d3356576e514dfe71078267a69d7790cc534adcfa1d970447cc05ae84bb83)
(br 163
(pk 6 17 0x4c7d7fc2632cefed3853a2a09cb609fc5a85e92fdf62a7f07b4e981f6609a5996da0b69d299613518978b5a5355d709aa6c283110b609fffcdf4269af)
(pk 9 26 0x6d0f62eb327417bd0977a1790559a3ddb1d3b6fb084f09861b04c9d516fb6a3c7c22a20ebdac84db715484f09bfe2d983b2edf54c380ffe536901c47fe0c1ec5c38a6e54fb5c0fbafde581d06e1f20f93a7fd7c1b5a357563b4ae51e218a6b2df271ed645313b6beda5449607dbb2c8c0e9dd649e0b6941b2d3e1a1fb2cef138b83cfbe4fb2bfe84dcae39f43cb3b2f20f8760c4f4acb28888b8c6cb6a967fe06d1e15c1e836589cd5114d1227a1046008476615cc6c36dd42858704af5e1d0fb2d3ed482da435c57e02e4e971f57b5dbefa38e586149e4e598fe3cf6ed8f96efb274535e836417bcfbb52539de8f5ef08e295961c1d6914d96ef0d4fbb520d9ab060467e3de5a0c386a274fff8229f233ddf82e84af7fb86760ef90977d653ed2bf0bb5c36b4453f5b0b57089c943919f60da4faaa91326df8b541874169decd8d4f82356abe7f3a84c95c21d7ed211a5fd99bad9f69bd511b419108df683087f53e4a272da6b4adc288e87274248d92afd34272e41bff4e7f96ce2270eb48a6e569f2c1a32e0c2625e0febaa4b590f1f564b71ecb7094e7b57c9d06afc4427ae729aa1d1aa97c95)))
(br 113
(br 201
(pk 7 21 0xb5e322ceaadfa5afda77319bbcf3ec52b426ccb265cfbe2add7d65b8eb31e2fb31b38ccf9bace274ec457ec37f27c12fe3e4ba58ab5dd94202f4f49cf0aefa25ed636635b736cc593bad14f864c58e387a74a7f8961306b215ab1399714853c2785d7906592a57c349e49fd057bf2acc99c9c3daf2affcbfcb6fa76715b)
(br 209
(pk 8 19 0xaf3d7d02e5da6653cbf8a306e155eb1ab02d5e641155ff07f3bbc0b69ef976ced36db2f4f127980aaec9fe2181f8e4f0bed49aa3ec5bb58021615af16fba0fd9c189d6f93d65fe1345152bbbf1d4452f8a9fd0607f7ddf24648b1fe5c97131a7974a150aa756d5b2669157e9beef93dbb4e85153ee5a9f77f29c3534d3bf78d876e836e84cb5006bbff3bd2cb245b8cb3e5a6832590f3cdd4edfe75651674f4e3db4ec069261f0a5da058f7760e621f70e6227699955b0606d4e07bfcb)
(br 241
(pk 9 30 0x11227140ab1c2f8a90ed486a4215c7dc2c83922708b6fb53b0ab3b6dd4ee13d8d529eb49305da32d81c43b32d186d14c315455a32dacdc2ce17c9dab02dc7312c7190bf2641aa82a506ac0fb463c40e4e25059f7da69e901727be24caa74df9f3eb7f3968d669331154a899bf347c05f1c272741c7ca7cb37c8098abd5d006b464b06d3b3eeff598262a1eeccebb3fc4da53b80ec44356a76714beb30fa494e17d560f099ed2ee7bf83f95dba2aaee97a79a42694498585f56886bb1effd15c707fa61a5f6438aae58c5b40e1f63897874956edc34b36196594ff7092c3efab326f38e9cc64584d3b2cad8b6652e597bb50336555be06d89096d661fe799d2e5b7fcee1effcb69737cf5fca14c4fe8357492202c61bbfc46846bee4d3877cc70c3c6ec627dcca6317bb9edd0f845fc2b96d3a3fcad996ae796707f74cd308b4eabb54a153da0d6693db8e229dc294227bdd49312ccec6a91f0fbd)
(pk 9 28 0x4462250b29c1f7285f2da7c9864ff565db49889995d3a079a575b9760f551ece61f02727de627fda236559531431da3287c19a734dbfe035276ab331ce5fa2e597fb73e8d2ba49ee4c931318aab6e3dd7b8f7e441b4e976b4b39a7cb18d7f037fcdbcd2a1577836b46b327b7d9dc7273d84b524a6217e4c5e91250d5de07a9d542b81da75f03e71a61c3607b3106aa0d8581f3e07f086021e8358e2184ce34c4b70bf8de05f92da282f9ffe6ac059ece16f42f9c74eac702ca93bc3611afbfc8b56ad03dd9c71a8c75207edcb7b45ec9836d25b09aace35153e2a57768c715a377abe5cbfd54db3b3d8c4bda14fbacd68d770e180edf2cae0c5a5705aaf1c9f17c3dde87871552a463638921fb70d3bc0f499304c4576c5e40fdbbfc3617fce07c1a2d74830584dc20da28353c77952ad4941b52b32dad193ad29f58ebb272ed5d69cb9a3))))
(br 185
(br 127
(pk 7 23 0x262a1f2704f1bc0d1980880b5481e68d7a6e90d6385f575c77d05c2617c24aac39324efcddcb2c9fd2632b3a4d3d7e13e5be89fdff669196f9164a698904bd82f1eff3fc54451ee24bd9445c95f878c3ef22d5a9f196fa49fd9d9661cd02c5c0f25e548b6721654e986714fbfcf64ffd5fd784e935b)
(br 73
(pk 5 20 0x12eced215c4dbee3a49c5db5e2ea87c4e671d5956a0c7a1721)
(br 101
(pk 2 1 0xbf93)
(br 109
(pk 8 26 0x32f7a7607711949d05846e5ccbde07ff96f2cad4a50bbe77a4b6e7b092dbeb7ce22a3ee51ca1c74cb2360ee5bf26e90beb219ba36434a3444fb3a8eacc218f8ea7a728aabb77096919bdde688db95343edf5909cf0665b1bc7a0dcea650e849c906751db568d236c106e5b256e98d356464f68f58ebd690b93a27ac87cbc25c1bb6e9d9ec3dde17b521d25fe0bde23d1ca5ebf670eab44c4932ef0be4a41cbac906728f6f82e3ece0b8994c22836765afd3b7fb4b1)
(pk 9 34 0xa8e89dcddba15d558de9246c27d7b2b83766ee13d8ef46c5f6ebe873b6cca77d8e07aa92be487e4c2a4e2d036fc952f0fb113efeb8e1fed98631627504fbbf5549f6123ab309f1bd851010bee3b8d14d7a0be0725c5f202544eaa914904b41a0ae076727b133c90e2aa6244c34bc64b66dc5f272fc3f552722657b8e67ed93ab1c4e8fabdc4e4a75618a4535e8b57e39e509311bd8513b5e32c51e921f1a989939c6af4137d2d14c5c4bc9ea212af0689afcb706e41149889e0b1106f261e277ff3f84c19caeda5c24eb96499de04b0ca873d8989dc73aafd2f1696ed383d06cb0bb96c8ed9c689980abc1e171690749b72be4dca578ba0d97340a73de98b2b83c4e0713df05555be2a91bcc0524abb66322c64c68f16ebd52815f60dd78a5e5b6fa685c8671a2d255f82fc98bd1313d6951ad38c9d4c6e5c31b6ca8e8263d29854c749fd96654196ea3)))))
(br 209
(pk 8 30 0xc43a36db16e96d55de7b4555afcf3a5552232ad76ce49134bed36aef944f55f1815d88cbbdc68ae55189d08b1388b81d17420985ebc3fd543e62338ee955b681d5e4f23729c84621988376eb95c6ef5184f236d979ec393c8ec56572a25cb56272458734439d318f7946236d21931aa8a6269e3ac9fd56c3793ed789f95d7edabb34a8e0cf213670f8ce1de4b6721f71b978e404a3310e98c2632a2ae90b0a6729872e342a6fc39098376dca35fbfc1c46f41d8acae23df089245475b5a76fb8c842e1f119a572709e84ab8ae39aa6d1734f765b8a5f55eb29341c7819df0e9306e4f34953dafc4eb22d91955cabbcb)
(pk 9 33 0x5c26bce6e7b4c6454c2e1f49d169375466a50bec2499c66afccaf571e0bf92505c17e3c512f4bc79cdfcf224e3c5c348ac423e4d575e1f6e92a498b488de9a8a5403d3e4a1797919cd7eab76c1a5bb20ae430263c0dd6c2be5ba924a62791f69598305cb6e56e92a7f2c2bb14a9348d261731ce2288e5ecb4f85d9c74054b7ef0b5ec17af41c7916973119bc785c848b1d2bfecbc113dabebf239f1edc7ab017af66e21aacc485665f262379db11e74ecaf93b4624f119c81e5b4985c4c09abc96ddae8e4c4134a60a8c8463aca7db44b6afa7f55dd80b06afd661f07a88393e46d21d49c7935b528294aa3491ca29c7cb792d98ef97e11888a6ef1087afc9506cb2bee229c5cad2d2749fbb03b72bbcf1e11c936e2627b484ca8d25577389571eb6f2390727)))))
(br 63
(br 156
(br 139
(pk 7 16 0x1348b3d7255ad5a3d958f6430f8742a46599b0ac94937e830e98c38af9be40f117f8d61c0f364dfb329364ab62914d3d249b25b4d8ade446af325c99768d6151f3ec38b6564a47fd0ae499bce7d9869eced797)
(br 123
(pk 7 22 0x572a712360f254d119cf7b7785aea593d1ccb3343a5c23dfceb053bb9e2d6ae5b8bab93da5c82862d46f39c508e6bb21f251ceb55f662dddfba45d71bab5b32622b9e54921eef15a4c63b4b3a9dd5d30a9bd6639579ccc9f4527560aee609c9f7b5721fad8452e711c39af14b052632c30bcea230773c7ad77d63)
(pk 9 33 0x19fbfbe4de48e3c5c73f92eb927366ab52ad03cacce5ab30ae5b1df67fcce5338a489c3e0f74f0f5c96d66e8ce29217c5332cd92a69fc657aceda397291cad2f4ac4e05a38cf2f7748ba312952da4d91093db64c388aa4d94d94e1f498bc8cf249ed495681e56416571381eefbe3da4c8e717fa4b589b22e78b465824ada7f15ae92456ad49b3a214f39b0c925391f26ad117ffd966289e720ba858cd77f045cd289eb26330a395742f16f19d4d7f215e54bdf82a5535b7db64ca9908a69f0fa291c56ff67139c748fc1faee6ba78c2a10e07672d33ba847b5cf03f18750efb05f35fd1d66d2f1ad368443c65b6d8a77b8fc915e52671329043b239e75c545677fd837bc29d43d5b9cc4e0ac515991048c3c46c4620e72999d26298ade4ca731903de62ef869e19a66628572607f967d20f90446fe3a5e88dde9f238ac0ae53a4b8e651993bf718f40ff2ff38b3d79241cff2fc54fbb7df43538b52753f89c5eb54388a8de5f8aeef923fd99cf5c11cf3e0ae95ba47b38f8931d1e9f99ebcce9333abca9be3e32166d0759192d83)))
(br 165
(br 123
(pk 7 20 0x3efd5ef9ddf65aff9df46f2d75dc615cb52e8273a7de7856ede18b561f8d7545d73cf47d8a2a4b715abc5e1496ec371a69696a9473234af08d9ab561b5c95fcf1ab2459fce6ce8a5cf0af8cf67dd34ef9bc95d42dceec30bc7a296bb9e757d63)
(pk 9 35 0x33a4ce365723ff931994f23e499ee7db0a794f1918a0c499e7c3193cae0917cb23263411cefcfa941e678baeed8cfae722d14c757d36f9ab1ffae03ebe7318e6f6e113ba35f83c5355cd12b3bcd799d08fc6b2a87c1c8586b2560a622daf365f4337e9a7f13b8c3e931738c825185f148b4c6eaa6aba83498e5f4439ddbbb0f702a94ee157c4f79947af0a290eddb7d9fc53398e57e7b916ac46f389c2f4f03ebc9fea90434c8f7bfdd509568e5145abd14c2e936d73c2f5f8824e84afbb0ac2b5fbe2c1e4fa113887533bd1b075c585ecdc39fded35a9765e26f270778d1d9b73d93fc5d34c8d1073a6531af173c5abb7d4592f03e7dab9a6ca1f8bcc91877f9d710dd1a3cb6272a9ac7e7110af4d655ff7545a14bce7228be7f94c298bc2326079ad9417ed35c3ed4cc06b40f7198b0cac45fb561ee29157391986f2b5159cc526549bb679cead14d565591978a14f157f432c40fae1948e729c33ba2985c4e55878927de5ae03e74f6d55b8d27060d4d35b4de4f39a5eed98d0bb0c3b7183d2e12237f1d))
(br 174
(br 116
(pk 8 30 0x1b57e756908f2dcf195f8c7691742d5d30a751ca6b8eecb6119f989a60c11ed5c44e3a598d42d9186aeaa0cb35ad2555e15d70b5bba3c75769ab2d757b688d14e702fb2cdc7aaf6ba0d9c72229a759bc4fd92165792287568c1e62714190abc46222353c0f79e9aead927b5c715d83c46275f94e0b3dbab6ad30d5e67715a46f2fe755a60e969083cc5ae16cee9bcfe674576cea15cf4cf65b4ceca32cbc327f9f57c4607cd2cf95dc9)
(pk 9 31 0x46e79aba67534c8d69c0b22698920d164c5f55cfb50e39d69ceb80cfb22cea12ea84288036a5b2cf4e6384e11b9c2a128b73e7733cde22f04d38b766e18146fd9b4f402698aedd32937849d4c688bedf52f7f08bf1a3c5cf69f2ce798b3a4245b74fefb9967f79675cb496dca11a19a01e8522ed5a4bc76abd821334c317be7f2d90296c8cdffa5acbce79d7cf18166516c8b699ecd3229b4285773dba5d02a99bcb653d9abc2f1ffb6cb6fb0476d6c0570baa3fe91c7ece12273f4e42b510a2c45b2f743dbaa0b6eb06cc444813e79fcba65c6c2216c9cbb23429c2ae4018b7c0615b89145d6bb8c1f96658ae09dd1f745e184fad2da214e144c5bddc9b0b5231c10a2eb9e5382d5f1ed9bab4b64f794d57c55265a14e7898f65b6a55f00ce7e3673df731b9da6f3205838585f57426cb2a8221693762b11b4c4ead8022aa036ae059f8924401a763f6ae1b00f7609c522230bc17952f6488d1b4e0534e450db108878daf60f1a818b8f70a31b900f2322d709856ea237743f05995bb5f27710041b1f955406b523e354e0385d98c53b2f4fc17acc85e426b46bd3171d96bb2aa76af83dab871068e55c41d65a6f0799ef))
(br 201
(br 93
(pk 8 29 0x134636e87b84ac547e7b0ffbce21f871691b5cd619104e632efbc55a7f1d075ae290914cfeb8bd20965d783b9c275971ae2d2f15b38835e154f8ad5e4671b3be87ab1ae1eafab5a5ba29a7cb62b2ac864d234bc5b2d03ebc7e1f9397e0fcb1661fde15a12aa8c0ae9af5c87c3a20eb8492847f41d0e07cf260e876637d65883de552da4d2f03cfc855e271722dde5ba5f398764115230b9d5355e9335bec649407d78a92fd22e925f65ae6b9de4797b37209adc63d4d0b8ad561cef4255e734ac9fc453b0ecc66346afae2ce2ce29aad6cf735da4d7ab1eb38fc4eb30620aca5ed2af41f6c4bc7e46b2155503cf43f42ce6b36dd58472655e92bf5cb8b57b5f2d06cf)
(br 84
(pk 8 25 0x6ba0d6b0d76752aef6fa39789585d2f608a5db3ecb4759f3b7d505e68559d6c691d3ee7ab1f79dfcab6b8b7df325583d3e2d1ebeb0506335edd385860ebb41a6b570ae584d366fae7a53691c1c2ed738c755aaea13ea2abccefebb77890a45d8ad7e12843c955e65559bf9c8e17b042ebfa69048c3dddb8c25963bd0a6bec8d0611c99dfae1d96a47271cc25ae83ad19714fb232a5b1de2422ca4bc5de33eefb73c13ba2aad659614be5b0ec9fd3ed2d4ad3f7f16a8d96a1e0b95b5cb63dc31c85d76ea6a7eac69ecd2d9)
(pk 9 27 0xef38b04f65eadc8cb2ea6b65a4d5d558a4aad2ce454a0f2af5cab833683d265b5da0da4944b87be632f11d1265bd915966ed3b9534b8355d54decb9e69faab8a6f9ab5a54e9b8056955b3a45a4dae974eef639a52af8cfa7a3ee1968fb64474f9692b8c8cc6596596cc2a5d56d27315ea9f4eaa6e1ee84535fa0d642a7711baa3a2541b7d647ed7ce318b4b3d5651ae33f5866352ed28a6a89b512896d5835e304efd2ab754ee230e7a48e979761720a0c1ccb3f49b5d56ceea231d5092f3d1cc4d96e99c4ee3a24d77534cec219dd5468570ec6be9216e8f70c75614df97fd18d398a5ba978f424ba39e746fda977a4bbceab2db758c69b567566ce94c737cb5211d39abddb4ee4a0baed14bb737da775598da576df748978cd3060ef5454d34c9f44894f5466711eadcf3298c3e3d0e9d52f18c49047e673ed5bee7c55d79599cb5babb119962e292cb2cf62d7d1e848a5f6833a96d2ea8d0ead7b60ee68b315ceae7a57f)))
(br 192
(br 66
(pk 8 28 0x1448728daac6365cb609e185a45c37513e5e092308d1509061e338ee934e43b4673faf73c3f4567df11b452116baa3d0788d7f3e0fd2f9d69d288d83d576432b4bb69313b3aad3c13e91375427e723229d77dcf08d08f69497957f7648141397b1966b65999edd0f87958bd53836e108f7b2cf63d2d8ef0fc71de273825c423063ef0c6323242b5e592165228adf8543b0f7428f87964549c6774986eae31e8ea24b39d2f57ae559f4b3d209f78e43b69c7b14ca64247e2733c56cb4f85d2f2a997a497bf14cca3d4f3beeddb31baa27a173c1322e5ef9bf06af04919a76baec5a9f35cabec46e39777e3df0994e7879deab278b42b0f7da7ccd947)
(br 84
(pk 8 24 0x1eb3876c35dc549f30f7d9c3b65195d85c65156ebbd259d51bdbe67632dbe9183bd218c47bec36e91b33cb8aa5343b6b8ca1ef3ab85a938d184b74ca4157e320f0aebb0ce18aa62aac677519690b96c3b21234ab7d1ccf6bc3f7945c13bc0142ec7660ffbcd7925993193eac8924df88f767d8b7b2561eeb2bbce6b83bb2b622a3b5f743d674c288d2d91c52c311f295edf678309eaf37104bb81cf6b36732b062855cc41bf33d7c759667e51977ccf5e0cefabc3b73dbb0621230ca4d142efb1f91c4611a56ddb25911dd8e3c3ab1780296646a5)
(pk 9 24 0x4eec33e99da704c109cdd3484552c63937faa757c2983f60c7cea512d92cee987379db25618bac116bc2bed2eeaa6987a425ccd39a58c56d723beb759d4deea3a908eb379e82645ab11f3cb22c98e92bf07a5f3542370dd44556ceca318ec32ef076ca11a2abcf6225d3ed1c33ba31de4ef127d9cc479d33f54ceba9148a4782ab066bcea469826091b19a4c3235289bc8ccace84936955ac90485e424ea3263d74f25de5a759355ba32a3796cf6e339c52cb2a5d66ce8c84c4faf0af39650b5cb3e4124f299bc733291da5d518ef23b38ce6ea0bbde4f8edc6c31eaadae7514b4ef2af4bf3c3570d42a50ea8eab7921578a5a45d1cd28764f05f860bb28c91a754e6972d8baf29a71e75a77c41e912b99c89e40b9da4853b69c7a751cb7c5d6307c65cebb1557aac26233be286317e19e49cce452a93aac83cdc12f7)))
(br 93
(pk 9 30 0x268fbc56e3ad189c8a27cef2556e92872ad95c8d5d07ca645d211b3cdb6ab2362d7296da4d6e30eec827fb0e9f70ec469fcc632290be2e596bc983f8a710bc47236be584e67c19ae84afa0ebc38ada4daeb907f8632f3143daf91471af9dc3f832bf564a2da5dfd89de77dac50be9f399fc557710c3d1f0edba323a234cf2285d86cb4d3114995e4fe82453dc41931f675692da7c3b1d79ce2ff5c2f64f3db05726cf5e1854fb8d7e234fefb3dc7bb2591d9cc55ae9c69482ce07accd03b396ccf0ea4d34e4ef0be2f230c866cce39776ccf2ee7a6bb9ac8e64619af38e693739f7ab1ae820f31236ef7d99e0e40a5b55e7719562407892303abf94af27c77cb7493118bb19a482b2ed99e97a6bc8b55e3f8324d3e2733cd662d767690b85e850124c7eb265c515917389c404eddfae2c53791d17e8aafad8a6b2538be2fcac8cb29f1eb3abd166927740df782332e2dfbbdcb5a0b8759606c8dc420a70bae47158c6465bb38a37d452cc8cfbcd6ed58b2544e3f0a87f3c1e03)
(pk 9 27 0x1bf272faed5665bfa5c97234547f19620eec8568e32b3c1def0ad2662169739dae474538e5cebc5bee3a6fd783aaf7f0ad248ce383d7abfb23fabeec7dc575d22ea454b16233bf37bb4ecf227945499ad4285d9c937673150fb7565aa6f8478556230ae94b30af0b9e15c3ea14c55f38427afe192476220ed5f9d99c542e67e326e5b199622cf5b197240e457670958d506df71ab665f9533c0d88ed01c8f78452d69e5be9f1eb8c463196eacce1ce542558911eedba695aa51563a29156ba2ba956ce230ec2efe2ec8e84617cb5c5427bcbb4bc84a6fbe56e7168c7092be46bb88d91af23f55d918daeb33bccf12bf7911a6b10a3876ab0f7b19c76aef488572dc570b2d26bb188f8848c1f2716c95c9759b9074a95fb325c65a7d49b5569315b522b5d16de41b15b4e650beb2e16a9c27791ad17b147eb9678b68abb41acf04b34a4eebcb3339393b5b57a5ccafe0449c5611e1e3af56562c2f8fd665bdf177a4431f9f4399d2857c8c63f12422b489ac6bb3b20f58c3fef5840e2b83b778ac7e4141e766b886b907ca59e0eb2d62c4e3f3f886b2d734e24361de3e1d76219ad72ab0edd5ec03)))))))
(br 49
(br 123
(br 153
(pk 6 18 0x22848b4feaf4fbb6df289fafdf5db19451691baa4be7ad5cff3432dd6749d14e182d8a9a234947a17753aa7b89a24e48adf1cddc754b)
(br 169
(pk 7 22 0x888d3c7ac6dd577a5e0f0babc2dc392651230b93cc6d534173cdb9ebbe69f65a27abc5a3d513fa581d298dabc63a7c5a4aea8a56a4b5189fba40a5ae71185c49443912235f6af2f12d14b9edde307a2464970cfb073ded13dcf6d750ba9a75df)
(br 209
(pk 8 26 0xe1327e7ffa1f8f9ad56bb13901fb35ca4c696e19391eebc93511911ace4b2dd8daee7d3933910e66e16e73aa2c0e5aff7edca9357aa80e1f4d987cbf5262957be2c4f30e29187a0729ff6a2af1e8b43fea9cf3846c69fceadb96ec3ed9db11988cdc7fb6febaa3d6e98d12075dabddb16a288e5e12ff67d9e9f6ebaeedabc46a33b6a3b46b8967e33fc16af87cfb94697b6e23191d62a8ef89e2717)
(pk 9 30 0x2096a9307b525954a96ff42e4de33eff92efe6a75e13f5d3756301bb8a407fac46a64b09d73d01eb0dc7f5375c492dd9c79c2ae3f6c5e988a9555615ae96e5126fd3dd776c2ecebfb8b07bae51624a4b0796eeda29f6ae5e513fb3918465a558aaec1c24961d0bb3ae2c9cce7251814be99090b4652d3c933d5e928271b1a9af4545aedfdaee120f9c496395e81cafd048be2908de2ed78bdfac45577a6e4f38c47a9b5fb8e4efaa42e2f3fda6abdc75b2b42413f4fe3928cd35363412029296c8c25c9b1b091ecbc0e7d3ef387cfb6bad399f448464683b2f3ecd3ee88f70c8bc50f43d2ea4c5a4584f13e344692ff615dcf3f8249ce620cd1925c33f0ce2f82ffd0e85c9b233ebf855ec83c6cfdd51379d166b8c83390ab103e26ed573e094b92f684ed7df))))
(br 127
(pk 9 35 0x13404a69950d1108f7d30f07151f85ecb275db1c93ff48ebb8b582af3f89b7e1f93689742e20e1b75f6c3416a6b1caa4e9169d9c43def152930eab509ec3dddb210e27d7e2a2d8fb905d5e32a197852b61042e5bbf4705f040fd30a3f67ba5086fc1dc703cbf413fbb896a2429f359cd37e8842e2f134aa6ce2ef495dc8e0e17bee28af2dcf72361d1393abf4d129e34c7b8e5f5092b055ef0a7f169942f66fc62762742925b7dbb63221abae3a28e4fe2be6b2d1505776a61791c95f77c42e347abf3871d8da64acae15d7761870b89c824b57a7c5615e715da2fb34fe2eee36575a307b6b0c8e1d5f97ca14b0c9d72b468f711bda998d7757a5e328a2d0bc8fc1574549fcb7d34dfc1e1247bb0ac08dfb2bb8534ad3b50ab60bd3a1391bd68d721f05fb536bb19d6ca857a983c0af3de21c09d3caf0ccf822495bf82f9783e9ffa0bd9e28e27b0f5c6d36092b988659dd92c63125bb745443f41cfe71e725f363c9a42faed92c2f32359166a5ebb23632e547ab)
(br 135
(br 169
(pk 6 24 0x3e39fb4f1dbd36355994b36dfc85fcedd3aa651d956642e891ee115585d6ce52d2591d8697b6afc1ee3)
(br 153
(pk 6 28 0x16e4588f0f0ca5e8bbc2bca31fe98d9be744eddc41c3394e48b2d81f3e72969f633063953f5c4585cb7e49fbf6d8a7d9ee55cbcf2fbd5259de7a31e091449fddb)
(br 113
(pk 9 30 0x1e883d1eda627dbcf787a4e7b074128c523c4f3ba318f79e65bf92c313dce129f36a1106eedf339fc8f4f1492c62248f32159791e853e1977803f3f48f6d3ee3ddbe32cb4d9acc5de2a931a5715ce0eaa73c4ecb7d03ca87baad3e270bf9c8355b74e21c0fbb91fbe47a7dc595674ae2a68a2a774f9fc54eff3c6315589d06bb8f596df499f7399dfc3d4b6d0bacbe314848cf56846d0e7dc198f913de6fc830598a4ccaaa2f1883d1e423f8723eac43b454ce24aeef8825227a3ce64314378737de31c69e8cb2c4dfe6ee7f18ef8327bf2525e29e09d1a22f1adc0f1eb7d365b0be3984b15e3260abec8b0f718864e9f161783602c3c3e4ef091b23f685f1e2b56e96c0dbbc3b2d9c6b16f92d048b3e14a7c839c32e2a78f53e4b0f5fc4f327d13060727104b662da27148f7258491b3f90b39c4ca07139c4f67a9f13eee53d5ea6510c4f73b4e1eb3d5946b8b1510f1833f48d9165ba5eb8b6a6e328e287a969fe5)
(pk 8 27 0x35b96d5ca9e7e550ba6db55ae3796e849e49e451cb53490bf389cef46ce51f229571b10fd466d1f8884b8f7e07f9ce6c4e58a8412f27a2095d42edb8c54f70573c783e1f8f43baa7f13b37979ca5a0a9fcf824ad1ff772d44f6d14128d994d399497e4f38232dee7168831e3ffedfc13e29fbb7ca5199df67d2f71c18db6c42b0641e6e313d0f9ed1e49655dc7b987ca51a5ebf71c987dfd28c85e41bc7b9479497b94a8b628656d218b3ee3148f5267f13879f62aa0c64f6276185f328aa2b699bfd1798d07b94cdf8c8297a3ca310b3cf93eff5603e70edc632da0f312179df))))
(br 114
(pk 5 22 0x9b961dd51ee630b936ec63989fc529f6d76c25579d26bf4bccfe55e47)
(br 103
(pk 9 26 0x27c5ef1aee5ba6daa7d2034de3ff2b3a0dfa151d841bc9b2938954caad0bee56db1f5dc5514f70fb3a98c52fff63c9b26c3a08e3bd2a8f7418a98d59565ee58f97ae26c1a78b40bc38a85f3288641319ed1ecb4b82f44c484fca2e33915dab7d6585cc446a51594439f1847b6c6c52bd621b088ebbb63d03a79d4f3a60bab1a617872daba6b5ea08564f9f05e2b76d282a9fde4983cd0ac1de5347b8b8572c173b6ef69a4cd6712d96e7f1db2b293ab1168833e49a5328c4ab9441252d835269f32e5af4fc9a4f796bc1d7934d31775df40db33ec78b52e4a0b17bae4bd2b1ca2dd86d8f209aeec3ebb8bdd70d72af1796572d85e353af5dae57771c7f17835f5fe5e9487db5e5889c4feb8e262af0bdfe65b571c1a28565d872085e3f873d7af62f26bc1c9897bb9fde4c6bb18a09c80f06bd5c589d26bbcb2edfebd3d9051e424abc5cacb791395e568b5ddf)
(pk 8 34 0x35897bfa6a6d1e7a1f1e2426d8a1575c387aa30c4f5b43e2f03a387a1ea8c8df2873579ebc953154bc4393229cbb61e438f44e1ec7a6e8a5cf6324b3a91d04629e6bddc2aae8f12a6bc42f4d88e27bbd3d6a3ecae0fa74b5755e8e5c7144f933f9de937fcd98da54789e2422970623b8fb449ebb7d88124b79936d26dc55f5e9e89be95c647bbbdca39d6d10acf8ffdf3fdd8835ea3c7d4536bb2deac622a6b071e9d2bcf91d764315f6f8c93dde54ce65ba3d3e5dcf5c7835daa83e5a1e35cc25e75d772a639038bd566dc6f28cdf620bdad351e4f2a8b50fd135e484f6550ebf0faec949e93170474ffaa28f20abaedb95c6555f8e42f259fd5edf49e580d229ec1e12928f1705d5f6b03d3a270e72b10f8a95496bf3fa4c84fcab2b))))))
(br 77
(br 127
(br 169
(pk 8 25 0x19edfbb268ba396f893406ab3d96c8b1ee5aef82be98e74884d6aa9dc7f25dddf99d1d10892ad761220a1326752bbcbb27e709e0deab31a69e8741dce97b7c380fbfca3981f6eef78d3ee1e29bf9e2b96eff2a6da2a296196c7669e90910a58842ab6642dcd9dcefdd3f946f1aa9a5d926f16a37da928f62909d6cfead254de2a3f09b3016d67216fcbf637ba4a8e5d83bd31959cbc226af5f3ee4f354bb0b6a4a75993a6eb599e2e2393d5640ae6dd34da4e76a1e8a65e4d4b26f255ab7f0c97a6db71ce7c8f176ebffdd9)
(br 69
(pk 6 25 0x11e1e335241bc9ab64d3911d2121d779cc6495ca3ea3d92ce5a4c2f136ef383fb48f27b3d373eb8dca8f5189f2f2a9b21)
(br 153
(pk 7 24 0x7f1e47afeed961f70875f63dd7cb67113e4f5656ea60bf7977b4b74d39ff669ee849f75ee3d13995860ec2596fbb5b2c131baa0edfcdd4b0f85c39f466f3162afd55d95dc6388b04f37c316f04fb18f5f0c7126334f54cdcfbb3a67d7f07e3c38d9dd32950b42ba529775e32dbb65343efa45827bf11bce282d4c2a4bab01ecaf15742f6933c3fde9e7d96e5b0769df)
(pk 9 31 0xa91deab2539a785dcebf2fdec64fe09b3ba35dd92adf0c3b3f79657c7e1765adcfb59270fd7fc72c82612ce098701ee2ec9f63e785ab5d87fa997fd196594a9a726339f93f2e68b7b165f87c55deff6df680f6556bf57a9b84cfe124f214be6c2733d35725b71904d6caefa4eba35f87d262a136d65abd9bb3aed5d26e92d0a8d2ce55966722da9b0a9527f3921090e764fe1251aae9b8cf65bea6e51adc3faeb8c5a3a086bf25f5b64267b2fd1b2b4f708f788de09ea6e557cf87b66edde11ad33d669d95ad69365875ba7f2536ef87c273f09d3c60dd95579a78c568ff02b2dc23f0f9fe9d9f25bf05b77f4bbce3ed9ecb7c3976d2a319e7c119f5d9eec9373b28c3e9307170ef97b4bea4cd764643a7f1f866fc948b659f739f78d5ee34fa05ffb84e22a93946af4bc27678759640a9dae6fc979f8842e4aad7d0eb847e04d997ea66a69d0fa4c1ef1096442190519598a9257d0ed69ad341c9b716580bd997c985e2aaf6f946b78f))))
(br 125
(pk 8 24 0x5ae9977935cfd5bed764a5de09762e3d9f82f1e15e51913d561cbbcb34b12d79e49f789f062783fd2ed1c05ddb94651e3f0741a7f7c9f0fc516256bc53c3f17a3c4b9a27c989e5bab02ac4ca56abb51353e776d057c8bde0c4dcd1f9deda932b313c4a20f966d0bcc41c569406f62520ad74c42f499363fe9737618b1ae5d1abae38342f49a3d06cb697ddfce1f95f26d177afdd1957e2d62df63d1caac35aae6d7582dabb4bcd28e2913)
(br 135
(pk 8 27 0x1e455938bd64823f09cac3f1f6c7c8d3b89613eeeabbc1f54c17af958e2ef66e559593e82071772be8fd8cff5695a1c76cb2e64c2b8fce03904e56a3dcb71fac9e6ad26e361c1926ab1304e8f0e6b06a0d96da3f2dc568e046c907385de47a51a5ec32399d667c7b85a0fca12ab6eafdc6ca278ade5c241481488718a0211d4b4eb3101e8c8406a772aba55b959e41cf8fbb24169754c614ad85d62e51019f6a4fc6dfcdc9f629d26d4c60f8ed561cb10dce7f0b51cefdd27d77636c30eda35f611ee5babad2b2ab4bc5a47fa078f71b695)
(pk 8 33 0xb6399eb485aba2592636e8c92c26ec0b2a15f199e6947fd0ac38a6f079cbb71a69ab2ad2f5b854e34e41ea7c9fff130ae728da609d974655adc9f8f070f4ae699d8b2c02d1e4b762195ae4cace0efa71aab068aa0d2f930574a4c259eee03c985297135d91d1e07caa5cea6369977fb20e8abdd568fce71a2f4d9a42f6a6405d18a926939cd5d4b9378d776d4db3a4cb42a41aada45e3d4bd260e9e15b3abafa8407c710b5753e732d5dda57e83499a53423635edb12099fce518f73f8a5caaf731a1cddc6bbf1ad04294bc99533b133b37358f45a35cf91dc689b4e5b844ac3b6599484fc49cd1779))))
(br 245
(br 35
(br 209
(pk 9 24 0xfb8310cf679e306f6765b7da5363f0b9bef256bb3ea387e46e35c5adcd7c7678a55499f41c4d9649d785cf20ef7ae2cac2b79d23c9fd26fab21d5f2f0e5082607cfbebb056b8b3884d7e178adf472cb496e6fcbd5e0b278a4845acb0f8a91be2c2b4bd56831f168f1ed737c26628f7d33c93361f1073ae4e20fcb8bf2b7b6586b92130ba5ef2db9546b2b310e3f8644d2e4b760faeccf2a2493dac5494af8fafc1615257239265c5ba2539bffe73c96ecc48854460e82f64ada4c536cb5df780bfb5e8fb8fafc2607ff310d61f7d963169caa3d762da39f4499f064eccf5f92ca71ca16d2afaec7600c957271087fe05edc0ebb7b4d9a4563c15fa5b65a6c95a45662aa2bc011579c26df070ad1c0e9e558f99e07cb5f9f633c2b95659ecad473f04c573625c644c56df13ead96c4df697799ebf3ee58573bfcf6474deb81c13fa65a088d2f60dd8560eef672ffc9dec596bb17e10add3d707476d2b933bd9ae8f0f989edf7562916aec390e7ec4c2e59099587b5b250ec2fe497918b641c92531df35f2c8e7959ef2ed25821d099292d6a97a891e5cf25abebd891f5ec5395dbed)
(br 118
(pk 8 22 0xce65906271d20e6eb87ea29a721e25a418fd9c5a9a9e7d95926bca24607dd13de534577e1227a1338bf78c8865535ae5b5062913b2cfe934d0b9e77d5e421e15dd84e3f8eb04734f11d581d794d21414709c7eef39b8c442733f5cd7e8c49239a9f38d3f9c9b264f9fc0f9a290ba4d5646dc63916a295926191d13f92ad9dca69c5659cc8e0f0ec2e2316ed0fd342342e7efd9)
(br 66
(br 153
(pk 7 26 0x1f4462d319c452979de2645a7c6bd2bf22b48781f692cd28222cacfe03a79292cfe291c8b72cef42af2fc1d96dbae13c648dae1695b2c3a834f93885bb5627908ad5641973e9feecd71492a5e9f5121df)
(pk 9 27 0x5cef090798c2e1da5eb209969174909f8a48371b7c378269790d376583961a37283796746a7e298724c3416f872d2fe41d68a4741d67da0430f3f1de7f5ad48933e4e47dfb2c41dacee51253ca919a59c230faf05d9e4c236fdd82f163c4b24bb52e5fad331c512fb2b72120e7ccf765e8ae90adf806fbd8ab29b599557ee8d3ec4a2b2e3319fcef9f57b8ed22611eb72a5eb1779083667bb5f856ee151f0ac94dc99649f5ce14ec387c250569d66fb57a0c264f7f9c5257e6d11629f34ca34d67d93a9220ac46480afcaf6786651a9711bd9d3466d1cf4623f6d375d9251f3e54628536272bc3ce791d59a4d295964b1520802b4d116a0c1fe91335d4528d0b9052f4f8a496d22dfa09bb375fc11b5217419f8464e9b71c23e8c8a72e32a8a914c2ad2970ec7908e38fab0fdac8bca9e35e3c5afb5e11efa8c6739047a67d564173d2e69d30a88ec9beb2c38a0e53fa4a4d2930bb3aac828433f1d92bd8cff4dcd269a0a2a8c04f6e967592096839ce411688c964251870d32345b32f2b))
(br 222
(br 40
(pk 7 17 0xf255de2316c443bb3fe584c6ce2d9de63e39b0fe3a2309a8c8b963198dbf94e397de91666cb37f7325cf624ef0ab1863c52498d595706dd3779e1180a09cb9cf223fa583f2a476bbbdec2a631759c769e569c4a769c45cf13dfc354a236470d4e6d72cea4bf8f29dde24b1bfca7222593de7746b0e8ad267fb7)
(br 14
(pk 8 23 0x15a6c9b3f6f8d6a72a8c9df9612fad71569fe453950fd7e77857bd2741ef249b3250949908a755310e2cb49182f6393ad76faed96ce65c184cc42abdfa478a83d56e2c369a9269da7fd40683077526de5c821704cd967a31487315718f05d6c0df78c6713dd7c0e936933cb6cb13eb823ad08d6db716f485c8f7e491f9ad4e2f8fec1698f29f365b5973c6b327d1255aec56c4121a9a6e6bb423ce9ac8a59d68d65848b8821346f33a175cc967f0b953634236715317d6f84cd3d2128b36e4b4a8d85b39b186a2a0dab53b05c898d15f229b47f799df65ccea3d2c47a5a51674fff84791d3bdf764e78996d2e2340b88f9e965de599694637f09dd)
(pk 8 22 0x7d27ecb485d5e1183c2e2d35e0cc4729e593f35d5623bb926af1ec8dfc2755bea384fe5766bb395526b232742317c3f679e7497a830f2a9af266bdd9bb5611b06bc23b586516fc7eaf88abcc6b65927b12a169af9c46693f0c78b96215791c737f796baef7cef34f0465f4fe4b1479d34d8c483b592ccd91d15e4e7ff90856ce9cc6a73fbc679b796325d2c4716c4c3a932757655ebbca2b3950b6bbb3955144dba8f217973c8d06f28a1355a4d9c5b730d4967dc9b22689b4b39c9afbfb73ece61fe92125bc85dc7824787ef6226dd4ee169cfe11c6d29564791c8df55e8308d54266234d5eb8aa67f18230f9c2a078f6b11d9c5c1d4d89fca79159da5af963bdc4f677cd9f77fa766a8898c0159f044e8d)))
(br 40
(pk 9 24 0x77939fcc6d4a483df42eff156230eb49feccc6fae238b48ec7fdd6d25f840b02cca6d6c7d3fa4b521d98dc71b26fb25993cd55696d28af5b39e1c2e967792d1494a99cc461fafda92343b31abe6aa9c38a3936937f72077793bffb8ca2a75928cd9ba639281eef377fdf79e6d1533cd55c91c3a0f29dde832afd855fc59c9ad02d9dbe7e0ba165b732b53615c8281cfc16b96971db8da29c7ca83605ba359bf2bed671d9e713536235cd1893f2533d84e2e0f08e2984c8d2e7b6fb53338b9f8465bbccd88f766dd5ace97a5c233f08c2c7f4a591d0ba6cf6560d197e590bbe2d2f09746af25f1e6ff197e647c59583fb8d1dc58ce939eef538aa83d719ebf4558b2cbd8562e6dd4e20fd280dcf418060ec666f09c2b1f9c5f0469ecee305f8f6bcd827154724cadd1f936eff4ded0031cdecfe3fb19668529caf4b0ab549dffd4784236b91c560d92cc63f228b96f76c7)
(br 235
(pk 9 30 0x2b0fafc95baa6e0e77fd9a41e8215f291be9a6ecc4548b96834996577be6570ba5e4eb94cf1faee5183be98a4cffbb27a108f68fba24f6dc4cd28fd384f13693920c2f9c15e959ab097484c72fadfaf0ab7fc9a41acf9de9e39169c5e5765dfd2ec2655560ba104e5d1c77e96d386c9541b5dcbbd79568269274d976832089d3649ef21ce0f83899a566fc9deeeb8f66fc7a28d7d3440df9c63f4fa7d8f321965beff86448dddbddcfa13e70e2be88b9f65e398b42f99efa8a29b8c55260e1189b5d96ab28e70471e2f647323feb3cd8ab8f6baed2edf671fa11a9d113b7c8a133f14e829b4769b57ae4e40983c8c9ffa16e476454c50642d755abd9c729e13f935cd70b995d8f646af05c4c51d37e4a16ccedcd2faf3be20fcaec56ab9bcfabbcba3e8d)
(pk 8 22 0x714ec160ed995fe112d68cf8309f2d2607da5755a4c1d5e2d6b27c5cd2175da8c0b5b1d87596429713b7cfb9d64942ddb9b7131fd6c52933f10a7c951774d21d9f7ef6882a3c4e9205a29503b3c5bc99166cbbbfd7026cb35b4a4dbe7eaf14d56dabf2a87f2f2d89ce4d4fc9141311e753e5929905bae109eacdff255df956d6da636630ec963245aacb6976b83be4a826ed1c4d13674bc2e8a3996d343b16d937fc8aa9dce49dc4965366cdd697da52b)))))))
(br 7
(br 123
(br 209
(pk 7 14 0x6bebc50cfda4dbe2df4914569b19230c83969f615ef8b4ad499911b4d90e4921df4c5cb9c696bfdbaa75258489e65465c0de519f9a45c174735c65d53985da47e1f9181c2d2ba6eaf34ef8451d8d)
(br 153
(pk 7 25 0xf0a9f28da8a4ac1d8c1700cb516ac24d4a15c82bb946c8f718dfcfbd50aeae0bba424b5b215c829d3482f452c4e84e19869a127f20baac69346b3f116e81f865bff349c8275cbb07af06b638729722d3495d43211cd0b91b6b8e4a35e4a154e918c570b)
(pk 9 31 0x126670e51b2488d9fb74164afa1fad9473586543962da2e41cf60b596191b7c3cef0a9af579f2896dd5e31f66baaecad4f824e586bbc508df4a91460b179a4702ae49d4c58c70b546bb980b531520b7f87c25b4170eab61aeceadf2707f15a9f1d68c29f1b45357359cde846c3bbcef230b49c529734ef8473a4ed45bd79c6d4cffda0ab5aac1db56628492ae1aeb520e0b50a7306c44c4d2bae2e4cb3709c4c4b733fa32bbdeb4633aeaeaa8a0cfeaf694d1d64cb76ae6bbd3a39f049d1ffddeb81fedd56e392af746da62e157c1b5109d060ebb6d77b8d5ed4eb423077136ef6ff5a3b1c1f27cfcb72d6ba40565b5562326e79b1c469b3d1a05f798c964aceb2227b18d63ad9f631a6963e9d1a35e7db8dbef17864d71cd9a4527ffd9f74ddba1214b4b181eac4fd93589ca353707c34bda9a4a3344d29fb0a55e45b196b566dd2a296449356c97e14b51a76e9aff2e85d36f5481e23652e5a37b25452deae596711785259f731b0d63b49edfcdf1df6472977f9f7098a63752b)))
(br 127
(pk 9 26 0x1ee129f8f7549595f48ab2c2f43cad3a2d38e127ebbbe9f53595d20357bc28b5c72193e5309eba23ce5a21e8a3dc5a079f91efe298b8c19b9ce39c93ee3bf1379424534722b3b942f72b23978a54d95e963dcfa24bb9f65e86ec42bb5dcc61d4eec1699fc2bce219f1c91d7eca0bbc6474f14472bbb743b754392c255e29b7c85a49ebf178ca3f097de1ea6e9327d3c9347cd23efc3f16876587e5422cb6d07afc167b52155f496a6b92d8a912952731b778fd4dc248db95bafbb5375f642c6dca0de9f3901e6e70cf9a0f498e5b7a33485c5e0c74d8f23f4ba37d4da28aa492aeee5bb1b709357fb61cd5a93bbeda74c54bc40b9f7324ef9bab661c50c6f48773e292d6298e2d65ed2849f0ce99fc744294721e39cb577a8bfc2f58ebf1c87455267e4bc7342cebf3f8e66cac4f858aaec8ffab5250ac5d68dba6ee5863f7a3d90390a687295f4b6dd0f9378e3ea90b341d3c8f159913badbe9379576b5254725e1e1356c943e8f15e927ab)
(br 135
(pk 9 29 0x59fb38896d2b231a45f5e6acb33e471f876790f1f51c75d709216d04b49d47ec41bd2f5587e4761a3cc31da5eab11ce463014e5fb4f3bda7c88ef2bd9f1896d3d051e2a6e0de8f114f99efb23b6af5e6fc22c69f442d20b0ed1c1bd2f0f2f113de505a4ef220eddf667dcb91cfa1e0eeee7d3df4cd24fa38e7047302fbc1e392dc7e5ff92b78e7d90c7bab03a382a647669cbb31415bf0a87dba12bb9fd5d25878e5d510c2f590e285f61f058861d244ef25a17a1e3f0821d1cf23e9b3110d2f8a2e4f94cd7df1be174127d6e209c9a4b49fa6e07cbc17cae6de3964866fb892f0b8b4723e595f9ee1cc7245b3a6b0f98ceb154794533114994470e4b3f84aac4e567d0ecea32126be90aa0ecbca6c5a420f1f8ae4cd71ee23765f4530ab111558b46b87038be6b2749e2d1faaf943fc6f0ad5446c379afbe6ba137f48ff3e7d3e9fd0416d3c193e2e4daafce7)
(br 125
(pk 7 26 0x35de416ef5fa69b74857a3193ecd8a66795779edb5362357e0bead2f2a6f3266bb497fe5a9abe0dad1af114dc74dd749303b3cd6da3229a0e3c2a31ab4d8390c1e6be58379a6ecdf2b2ec4e958b8565a6534a3d06df32cf8940dec54dc5a15cd5c9a56c0e17af6ac9b064dfd2782b9d867c51925b3be3c2f15990953e1bc719a2e37cbb764df9ce7d47)
(br 113
(pk 8 26 0x3fd88a99e752534cf855fc414b0a9521242391a60fc8556e258a3ea3c8d955e4cf2a35c54f1381736695de5995d76219fccf3db4ee32aa5e629b658724c83da6def58f2692bf17578ae2c2f8736a3617f68cacd24c0568c2f19f7f1483c6f24fd03afc8677b576d62498c56fbe5e81e4cc78e71d7f770bd8f598d53c74d5a31521c2fac710f531015f99eff2547be98aa81d76ea9542f03c9e59de8e1543cd9b53537e42a4f64096d2cc98317b8f702d06c4f66789c93459b126c98bedd81cf306aa3e95ae9be2ba4625b157f65e733929061da40e14655174df8d2c45f3697b91e4729c2f59b6e5506cf669da7141aed262a41d9e70844aacc641b29d3b71c41bf04173da1dfe6962270f131cf64bf71f9ab)
(pk 8 25 0x2cb497e565b2ab8db494721525d95c992456e32ee0e7cb7658bb83ce0a739465ba7db44efabba0d2f625d976ab47210951718ab8f2fd1d3c83f24d699f248b8e48f27eef39762f1f53ccf76ef9b3491d3ecfb4831c45c8d87d76cb4d6d671777b1ebf4da5e1c4ddd87d7e0f0b9599c56c4415daee3dfe7b4958e1e219b4cfbf2b57e21957d1de1e2be5772ec381d893e72ab27b7c3a878fd96f6ac70b98aace39bce830cb7d1c39cbb31403fe8ac559148e40f9f4bc078bf282eb29d22b599d881dbe562cc5bf228f8a633876c3698a68d2197a2f59b52623dc03a3af1754653eced7ca6946d1ebf13d9e45b21f138a70642933f))))))
(br 118
(pk 8 26 0x27f5d1466c93f9d5d4da0c1d4f0f115a36291e73a08831e5191c9b4f8ae5e03c94dcd08da0baa293fa884a6bed267e3abaa63795da4d09e535ae295f83c9e1242978fd263e7190aec828bba24876d0bca336cf9048e2bab16596638ace9a518a52f170b9e2dac1153589c1efb084f1df4de0fc76c30b8f77f2cdf95ee5225f478c433621ae9379c9fbb99c5e25f34651ccec60cd91d374b27ebbbedc642ce9e27b39dec35ad9124626b4cea671da5e4da091d861c1e295faed6a321251abaf)
(br 209
(pk 8 23 0x391875f5c70aa0c78e75dcb2f22198aed56838a59473ee90821cc4553c05ef9ebfc8a536cb3171d6ef2574ddc134dd5ecb16e9e9b315590aec2afb2f25e3e15077694afc67fa68d8a5bf288a1c5556a3d71761d7787c0f565fbec98b79779d75790456cb145175c1bc82f2b39d0620d56ce1d7e6254d969e0ae2abc5c47c62abe96e2985c529788c821e2857e0fcd9af5e4bebdc67232021d4996e7f33ddabcacd7838f09e8e42296587c55262b3f105267939eb9c7147e23df117eb8c4645b2519656e29695e905be470babd9c6fd92b13)
(br 66
(pk 9 29 0x14c7e12a21f279f16af74baad767f0725c3a139d4dd28d4bd2646dca36c55593d2684ce9372b8c378a42eda97cf9a43b5b87f7ebb658c9160e31e1e2a241f46df613e7f8cfab2925bc50f70e453fa8cbb71b489f7c4f2938eac978b31ed2d33185d267c9e2a509c217ce0bf29181d8a6fcf89abc559507e2839564eadc9a30ac56a486bb36c99c70d93f3627f532a4418a906da95d876b20d0104e1ed188bc706d3e93b8b32d461541f46bf22b3cce4fd5956b703a1d5714cf2e6d938f34efeb936426d09559fd9dc62a46c1c828a75b20eef99f94e3519c6c60de3ad79589db4f56a6e2df3b8e8a1735d3cd7e32135ca911bbf0799eedbe2988c564113cfeba2097893c8b5125d27f25baa459f2cbbd760ee52305ca41d4207d5a5c9f0ce9130472f2b2af5c4faf47)
(br 222
(br 92
(pk 6 20 0x5355ab59627071520e6b7c264deb9cce262208a3bb9f91cb2df0995826944a967d5591dfc4b93)
(br 40
(pk 8 21 0x22dfe0856030c588bc6dc28f31a229735445a58761ed8cba0bf7826b257fd0ecc70b60db181bef5688d0dee7131a9725e08fe1325ee8f616d3c3b25fe8a2349641d6a5c9753aec8ac167595792ebe2ad6c5b236e497ef06a1d86c7f0bbfdcf60bcae2d36e33b8967d91ac06d3b9e734a158f62a2f9e79e7d0e4b2505f538a7b8b1edcdde18d6c89a4fc27ac91a0d27ba3ed1b5dd716e3b7)
(br 14
(pk 8 21 0xbf237d4d98a0c79ab074a423f27919aff463a4d329ef46428462731676024f891cc7bdbc98465b31550a6bf677917389a7765ea68ff2c9f12e4b04d3b32a9f5896cd4a0929fd1e54bf11dad5d3ecac7e3d879fed4876649ab96a89e1b388562e2e6ccd8f67d2a5267152dc7967de3ee15add7c5556a9c5f3fe94579258f15927857e8b7cf3eb993504d2fa4f621245119f9660d58c9612710ec5cf2d2518480509be8a58d92dcf45928ab735d93c250a363edcfdb847a623e5be9fc94b69709dd00fa644e6a015984c8b08d977d4d844b73fa5d6782c6c174b27da69445ff8fbb542acb0d53b5be1)
(pk 9 24 0x116d711b36ac3a2adcca39f7214d3e42b14d711b1a0f5c465531158f136e3a31f387fa73ca2b9e157fbf8ec7f79ae935ae51bfd15e46a172ef960ae765d79a615db88d9da70bb2d29ae59234f8742e15ce961a9a3a296fa4aee757957ae71fc817b20f05d6ef2af3197a78e6cfbe3f8766c9f0a6babb8fdfe477942376772c88f4c8b3eb8a5c4815da7fa596f98dcd0a9a799e78c6a6e75ca9e8adf5dd46f796748d13ba58ce913d08e7a5a2c4bcb31b3f97af7c61087766e6258913c97824ee51bf9e22dcfbc5b2ba470fc1fa98fb94c178f076d5277327f2da7b18cf355d6a6fa09cbc2bf2d73ea19b05c23ab3165aed14843a1334e0a8c4f39e96941d3fc4dae2377b7c849df387f824dcb08c4714d1f153e6213674ffb33aaf7fbca0c97dd7d3fcc8e626a8d6f8c733a945ffda583adf2d84d8c39a5ab11f04257dab38cad5aef26dc48b0615f2538ff9e7d93dbe8d))))
(br 92
(pk 7 19 0xbe955887eb399db913fbcd2ab3873abc822343bd32ac8255e757e9cfa2efad76705d3d06d4a6bec3b6e837b7f4e287e4715899e4821074ce6c347c557a684f0436f15262bef7fb3b5c3b08d0bbfb76c9f66eedd288f1f84cbb8b8b79a47798a6dda7ab25f2d5e4bcf)
(pk 9 27 0x7c67951595eff0763a470eda45cb038b99c8c8a45acc1d2e2bbf1ba237111ac6dbed21e05c999eec71b915f576cc65d529eac00b42898262357a5894976425fecde25a50eeb4237548283a1dfe92e10d5cf6f94e3889ab56573de03ca82b94e162af7a4d36150703dc88e48b3935a479aa0b7122a0c567fb71f91a3ccf05aba5571b2d9cc5f40f6591caa0c8fbb794d8ac2a31958a6427f1d49934383a08e6a3c3adf0f1e279d207cb91fde1fc19c79665adb389a54710f4eddeaa1cec93c9df162d8b65620b560f1fc7615c983b6a91c7e63576397fe299e6f09eb5a727745928abafb52414422bb4ee22f9ae4f28c85263f4518cac232af384c130e09c190b2c2b175db7dae5585e2884fe69659d69473bc8e5bad187eee2acac2b06d723f946c07cd592d9f5acfab3e4ff421231bfee92eb34edfe3c5afdc61aabe4b8596c8f635c816d514e0b7dc4d5b079dcfbefe112cd3b716d5afe6bb9bbc0b1da765dd74db9591f6e8d))))))))
(br 35
(br 273
(br 113
(br 139
(pk 8 24 0x1015f87f4d86fbd2178563c4b3e496231971edfc248462720758f903d1c0db231793d23e6880989a98e8a88ae2c9c32972d8897e1a8f592181e3d83670c69e7f5dce2db8f439b213637929cb261ea5a5c2535e4a03118a15104751e471f0aa0f38710535fe7b0789c46d54722a4212ce4d51dd8b31ece927b31875fef24b3ee02f3edca24a8b36e265994689d47cb92e1e4bb4b13c8a93ed)
(br 151
(pk 7 22 0xfa7adf27495cef4e11d03b7b36697b3bec83dfa1d901823446f72fd63ddcbd234bd651957724dafab269876cbe46d1e83ef494fef25eddacb12ee7f13034f21f38ef49e39c2c4b60b47adcc33a36d395e872169790441a25dca4ce3df47e4bd0bd465e9062f5b99cbff37166d20c795)
(pk 9 34 0x26c3ffeaf4b39b2ee2f1393a21f9832ee20dc70e32620d47887f52e7b71c536df87a3c583edc01de955a957c1b06a76491f2123dc797c3b2d916077b3bc5f249ecf2a28b6dad3bc5b2ae6450a8fcf80ddbb69cd3a15076d21bf1cc1f32d3214f9ef948a32c4fedf138e9340e2aaa0741f1c1a07e2c781d3a71c1d89073e7b0bd2e41ef81f0e62c6f0bd2e2f89db1c2a6a93a8f3db7c1a974d0bc1e4313b8803d04c48ead6d10c1be28e4529f728c4f45bd93fb7c757713ac7d21de3a830fc53183b3eb1d344e17abcaa4b3fb95a72c07ef138a98da4fe5b65759a687c2a550f8e95a3551e0d82fec5bbfa7de4829543b095781e68549e0ccae2f4396f07be28b6a6e0cad1d4121ce0f496f4652f5dc549460e9a69259f03fd33c1a6cfa2421a093e54d316ec3183b871424e353e8328bbdb728992b4496dbe290262cbfd13d2f2f89eb72513dcadb64ad55259fcffd22713)))
(br 153
(pk 8 30 0x72916c83c9d63783d90ed2ecb3d916632083f689c1a6b0fafccbbb3f92c24dff2592a979544d4aa35e22ed0fbc8351e38d789e0cb28425fec71632d85ebf41b69d2bf78ac2afbf207327dd239ee5fbb20789218a0d3f8e83a2a0f565dca27dd9fa7b6faacdbb19fc2a326d2b55b7f482557344c9aab5dc7a290bd1e0af48fefc3f8a32bfd0e22f6826ec8b37a5e5dd784d2bbf4f09cd33577cacb1f41c4f7c5b8e22b7d375ad87341685992d448a433147b1eefe7cfbdf153ef09ddf96358b80fdfb6c97e5daa8862ab5b74978f97e52697c59523)
(br 169
(pk 9 27 0x4793a6b2aa4cfe40a3fa41da98467e24d59fd95c4320a8f13aa7cedd27dba324ed92d4a71236d9171abc9138be59f20f2523c7e4bbe13ba55f7627b132b97ed662841d053642669a9da85f269977c0e9d19c4ce44b1cb343b1e20eb57f1c8cab5044f620e8b8df930b85f47afc433588c7a09c0b5e27a12c709aec3ecf4dc7defed13a49af09b744f326fa1090b83a8cbd3f9056709236fb594782c84bb0e5a57877c9742d53e47a495ca394d3742ecaee55d988e494f46446c5d77a1169a42e4fdfb94c5266b1e874e348d93a2d1cb8ec8394ba9b849fcb4739fda49f9c315aefb29ae522c23d27b073d23972bfcf69eb2639cf971cc279cb2133261b6beda6c659653497bb77cced26224b284e3f2189043b4f69591185f07eb40f6503bb3b47227f296a244f091339fbe03d6e71d8a1acd255b48c5ace4d7f04ebce3c99b44f64c38a61a124fc85c976218deef9663c2a5535a3c45e4e29331ab5b)
(br 185
(pk 8 23 0xfe12658309ec6ad091699b85c3e9ffa9ac12527c56b2cf63c5361e68742e139c07e5e93fc2a258c518d782b5e622941c9894d1caee63779ecfe4a4b13955ca6b3e82d34c612afce07172f64da44c0e73fd1131236c3498a47a0f0b96edd0ed15a536c8134f56a3d647a4b094baf44e553fa6bea4e5e0ea1073069a42d3be0761cb33ee1f4786a7b4510147b4cd50d53b6a57a24b30b0f65966174d72d69ac0eb24e4782d377e5f88613592a099a7364cc35b23)
(pk 9 35 0xcbdabb9461f0a8563c7acb28c3e3a36f4778a5e0ebf2756388651b52afa76cb07098f16acce22ee523cb3b6ac0ec7b2e68cef8336e78a10c29e3d7fb5664a0f658385ebcd623f687d95d7e0d2ac3a0caa6b1691f9e6c1f47a10a93a3d2172b8eab0a8f9c855889c21a5eaddf0ac984c1304e0c71c5ab0d61cc6bce30de1684f68555463be0b5fb39ceef6f84d9659e427261c949029cb5632fa3d3fb2d9ba4c83ce27f9778a5be71a3a13d2e7b7783785f58f159b8b4aa93659ad7eaf0c9ecb76fa4c4d461c8a875be8ba4b20f899c69fcaa5ba6c7afaf2039cf1d26df57cbcb2df8f210b4543a8f271153acb1c44c06a75e5961f06f53728e0d2f4dafcc486f46d3149636226b18f79087fcac9ccb714b2c4e2d09a4d5e2e2f04a2be909f67c7a4fefabeec2dc387d26bb23e28bb8fab3289c2734369aec83525838fe3a09bd0f3683ca3074bead9cfa7f4beecda6d9b0783df97f266d5de5c78a935641c9cb61323)))))
(br 113
(br 139
(pk 8 22 0x1bb7a53b6ed485524892434e209ddacc2f71c0e4e5d99f7e696224b61a159f8662bf6a4d3c9709128b4c8d790ce363dbeeb317bb79e49db8cf9abb0b0f49e70a7f729169b061ef68398bcae64cdd02ba5caad9c495060e9215bf24f1c137642075fb141461dcabeb36a454418f6d31069261d79bf1464f1ee624a1310e28bb1ec7b3cbf33c3a079262277f0f0556c33a4f3bab22181e94852e21bb47)
(pk 9 33 0x389063e42f2189c47c2f99e2a4432db6b529db7d3e3a8f670353a0f93e4afc83ad2fc63b507644e71c0b23c3c74bb899076393a45b31063e2f0778c3daf708d91525b87401c54d1b6e5bbfca142c5484cd4e6d5eb1d7a8f27575485f5fb54906bbb95c617acaa9671bc1a2707cef8a93b40e87b3cdad486ab93885e551b6cf7a6b2bacdc71c4b0bbc1613065b9f64e7089caa9d33c9b3dc1d7de521ce0f875b588708e1e1793ab1caa0d595f81fb55a2709e903c1f8fcb0fac4a7a2ff6992c9ee33f8a705e71110eb8b10c5b329f138e95ae541a7d344f6417bd8828b7704d66c703f2ccf2aabd7e05f8a05c1acb2c4e0d470b63a418f006fbd569ed6474434d58f14aa135dd9617e92a1a6feff6fbbf48a93183a6c640b779099e9bce134d33a59069ace246a62667a3ca8fa2716ec036edb5ca67b8d274820e83658a7495787506549c705df9083ec4b7035a60b5d879b5060f5f96f1e58e0b3f84d7702c3c3a3dea65dd545517a05569593))
(br 153
(pk 9 35 0x7cfb1961fd71c757a1905d3d8d963dc4f393e892f4b5ba1c940f6393a0e94c2b7e2b6f97be47b7783a57483bb629fc4f2893c94e24eafdb5be1df292cfedd4ec260caf8fe7296fdb48a47a1736f96360d09b20fb8e7b29c1a67954535fab53b138ade668117dafc5b143a5c1ef24f694d208ad081ebc8a05efdd83a0eb233565a866c98c27d2123195b7c1aaf209fc8b347b1913839051577ab1317ad498df5375358eab0e8a44e4f337538ad1e6787c1f5c589afd764102df5562b155d8cf255d8ac4f717ca075d96d7fbe5f85cb61fd25977ed53703d782344531528adb4d15fedb935bb1e5fda8523b02d281dcf8e9377d5e1bcd62791609adc0b32290ec5bbecb4ad1a82624fbdf3ed78bc6b6d13a7cfb074dbd58e073f2081d3cbb1d9f67b934ab7e1384d7e2eaf2fd7a5220e593eb23a57aac831ef8b23)
(br 169
(pk 9 25 0xbf272309eada9a3c5308d5521c1f17c1d1cb589dda69bb1ac5c972d24b5373c242f5e59f25daff7cc44f037e7691c4e4134147964837e11ee82609879a205df9336e5a6ff923ccfaf0a94c2d6f87eec1d893b41c8b8417afb7caffd9c4129217278588334bff2dd4e826c4ba6757a511fa4261e1138b468391b71a9b8e325499c68996847ca34d1e9e0e32134108c162d389cc273e09a8c277d9c96594239af38627eca699e3dd76e5250f83cc52640a2e41168e5e4bbce20ea6841e78d5a9e3a71d938ce40ea7f29e77cb3b44f31e6e6d2d37c2c386629eb3a4d29417654d05d089eb24a42417f8a6d29a11ace9e730eecafac9160b7f8cb7cf657f9ece0f254bb68981e17119a63a2d61aec4c5b24133dc64a9db847e2229a3c276b0f8b4138a932af385c630776768da26ab7f2bd2c8be4e3b12be8a0ede88db77cab26d96fa15b)
(br 185
(pk 8 25 0x3481e171306f2dc3e4b14c9a51ab53d47e93795a4d3fe4a4661ad4c34d8a5b8905a2609e97f328a45fa8cbc40fd2475e453d04c2e0f26579272f3824fb359ba5c9665e73386f47afcfe278301c5cb762319944e0debd25a89fd262922891d07a9b14ef09874c61f29ccf2a9ed979c5a6245e566e09c9b48275e27390ba392d8351413ff0e70cbb8a65b9887693b5338e9947a338e891485ec85a8a8414f390ac9888c1e273490a8f7c835eb7cf6490f20ec8aa2e1f793961875a46e5273122b2c46f2289959f)
(pk 8 30 0x65b69c4b35a237b962a7645831191fc703fbd24840f2cc7ab506922abd33c46fab0c93ce40b62455f8ba4caf965a4ab8e9d87d06caf9b91fbe3fe3f39ac1c4ad2127f15bb0abe87dbeb20e6b06b3749866ed06cecb2d81e55ddbeb2d7767419ae2a4cd0435b1e62fa1f23dc52eef49074988ddd91f4dc4b5e7d51ae2c45ab9acdc2e399b023427f679f28c532516bbd35ca2eaca0c2e625b1a9874f64a5b8fab49156f838e49c267d6b188e84d64e629a79ecaadf671699e67bb6966e67495ded2be84ad1724aecc48618ef87d761d93109acef179b26c1ebc42f22d6710dd9773679af0e749df26db2e59795d886039cd58a6ef6f938f2830716954269ecdc4ed269bb22e572a13aed9b9464f0b9488d1e2f))))))
(br 113
(br 139
(pk 7 21 0x2db6c8e9289565d49f12425145854a43d9705b8ee8d4f4509c541b5d791e53c84e6793d4fdf8c847383a71ed09a772573cfe6785f06aba78878cd19c95643817b60c3d6a69a2af35e0b2170a77b5255d71c8e3616b31b0f315f976cf4d4995f65702d543abf312a0ad92742fa6a4c4e63a9916d19660c2390fce9)
(pk 9 29 0x7e0c8db94efcae6d6b6fa3ca333ddfb4cf20d666caa7f0957a762e60fcfd3ccd148abc6074eb489bce358ea0d880bce07921a38d890c454187358351c294d271c59e7cfa47838fb3714a6b94aa6b33d3e5bb8cfac5beda27068861e3391c3a76539541b9607bf03e49838a42714d89c434fd681c5b8bd5d0fa7d1ecb069eccf2a964f72ba2f8838a1e076214a7efd5e54072a46cd4f1b7cfbb4529f4d10da55ebf33caa0d13a6c4c6d9f5f87d9659659ccf49f3c49bce5969c193734c64b5755e1262d92c86bfd9646c3e17ccf11bd9ca3d228cd4f384d06b22a4ce967d12476ebf8936496dd310919f7ebbabaaf2a636c35a9092d28639f215792a6b4efdd8ef07ddcf60e1537e5dc1ee38e87a15fae3c80cd4e3cb33627490a729c76739884faf71583368a886e399e4e839acc49e20b5a834dafc874681e1f4db0da340f65418a846ad9098f90a8eae34249632a29a267466d550ac785eae906ca62b793))
(br 153
(pk 8 24 0x55bca7773cfeb21daf4b76d251fb374185d34d22620c7471d2071334ec9663c1d2b5f81226d2d30f0adacd3571435ef9bf3eab60929fc9b5d4df761074a0d65ba55348f8ad760d38d792a0e8f576ef4f838d38b640e2e47b8a779609aca68fd96177929055e6e3a9757505a3452bba9ba6afccf068f55ee2b794f57914272df484e9e2b6fb2db4ad6b5784ba6ecbb126f93c520bb4cf96e32cb3ecbfd3344f4d15b5d92ee02e6e9ab23)
(br 169
(pk 8 27 0x2663e3ab13079ac2e3f974ca09c5037e187e7ba78e3446525504ef42337474482e134fa58463f425584d4611a51568494ea71898753e788866db4a242e55def846197da092ca33a9adb576dfaf289d4a369b7dc76ea7dd5149fd57e49f498f62e2731126d6a42df838cfe31aeac099bf7e78ed0aa7d7e9b6d14b8d54d30fdcd267b13baa7f558a47db991848e9c7e6c882235743e9f5eac95b142620efbc89cafda72aa95e52591496c414f0f8b6b23236df089d5c29dd3fe4745b1e24171d642f09a29887898de9ac4e1f794ff1e7)
(pk 9 32 0x15667886296587d065b9049e0e2b1e178fc697d170738e4f8334ff82f7720c5e0de8f05c74c4bb89fa5788f772a6cc55a42179f28b2b68829b564faf557c625bb8adf1f86aea92c532dc9f1e1fbe2c3fa6e5d9e954d69b3171c4e1706f558a49f45420d070bec8e13ecd8f27efcbb2a5b2ef693f648fcb1c474fa431a43c5cbd0fb58b2bf10dbe237aef49a98e9464ebb976b21f38cd8ae95d8b7e9a35dca34dd372f438f607f7a4ab4d61f1397177e4d2a420de20b7eba5ef28536503c80ea64e935ca270b873f0bc8c4f47988476506bb835364271ae8dc70bd561d0bc982bf64b6cb38cf89caad2df4ec3a4f875ac820d1ac3c79885f9c671fa5f2d98d4d837cd1e8a57a35f1d9b87e2e62bb5376f9c685f5e09b118a1e2e38d593706af03c34716b5f83a8333dc72a9ed7e1c9bad2fcc41e3dc435587f69c755b3cf82f260ea7c8a82540e85f8ec8c5de0e9307eff902a2465fedb92d6a75253f18734a3255119e17310fafc82e57d9293d46d628a40f65b4b20fdf1469fd25372367f6d2ab376a6bd14cdabc9b26e32dd56bb6713)))))))))))
(br 164
(pk 9 27 0x9223e58d6cbce6b8ae55c74d98817f6eb33d1e5e8685f3595b919ef78c5f9895af97fb4621d2265b38b82e2a548e8f2c7f3457ee4bfcb492ced71934cdc736af4885c549183f659511d799619eddf17f97e60fe488d42ade3d7f92d14afdc98a6de60b132e4c48f1f492e42de6e3bac7ecb4dafe5c2586a940182d4298888742f3b180d8c974b0a93171ecc3f23268b866cb6a3cac19d89abae00c2655be159d8d533d7e3a155e912cd80c9e1665c78c6bc2ab3f30b996d60995995c3a6ae26627e2f6bc47697e23317909cdc985615b3cd6d30bb2c2bb2ff2f6fd63bd8b31664b50a6c2b7dcbfdc7ce15937a319b07ca90f46b316dcf5f2e43a9bf215f33aa8e0ae1525abeb3b971d1e29adeff07e4bc8f41f239a4df589256fc11b91af57657152420d268f93d2426f2bf7998c9845664b61a6bcd6388cacb91177a5cd7c31c9f2f9733b398257b36a97a24b30b03542e19260189e960681a9b4b059ce7709db9b7816af8ac55e63c423ebaf0a6bd4da4e6990afa8a5dc9c7b35f86a4153b491124a526ef4af95fb30b5008968502c9f6f12eaf2e6d4d5f91dd62b7bab)
(br 180
(br 139
(pk 8 22 0x35ba0c83f2e730f5922e6e57e7dd6b9069ae959d0134c733aa4eba701cea935ff85d4de44406bd36be633e89bca2b5c1a3c4b5d2bd08dd34f23c3f4fe953259bbfe71890684c74210f8134d176d9a681219a098492e7734dcc5ae9a512e08943fa745844b7aed014d0b0a9b3ac16366db47427f6e93417fe112e8573374d4b3c84e9a858c9b4dfa933ed793515e35821aabc2b9d496937d5cb1b4a0713fac3f6f26c56b783e16eb253ae9ce4ad07ecc9e0d0d41feb06a7faf92c69d9a52fe4c0be85da25ee80d0f0e7582ede57d76b7b8d8dead4989dbaf30685f365fab577ff77)
(br 163
(pk 7 22 0x4ee599dedf0bb56db4d3998cd5b321094d2babf0b26e59f5bf265ae91048c817f9748bc615f4c236b98c52977fee9666fa1d3abcb338c66d2b2321673318ba6a8996426962123e09ba1f7f1a6ef5ab4e7fa6e15d826ab1b25ade945ce98c73fbe982019aad38b8cf0785e9f04c95ac2bce7991ab4d7420981353af26bcc5c1356c59b)
(pk 9 34 0x2f0e8f05db58dad51e257149cd5f1cd1ce4285a028851c908fc94ddb46c064b3683de471d1e3ab30cf0435194d25aa6eda3b8c1dda790f0e0d0740d62bcaf51c96cb06df91e0762a7f997adba40b8da1fa714accb6dd70aca433ce60890cdb59c2c2b09079bef32de51e0b368be6b5f85706ef9fc4f4d82d722b0becbaf0392bda6a87f5e17afc0e8ee512ccc007a7f4c10847e1d5ebf16beade333dc4b0182d72462bfbc441cd6178030af691cfe6a8980f66c13551e113aa5d197fa74d0c70f076ee7789099b45cd61fe591434122b9b2f4a4232fae44734e1c965f914daded77907a3cd7e67fb234c380031fef1528ebdb31287cacbf2705fcc3907c018e99eeb3591fb489643aa63c6a1308c7e2b1107e461cfa26db36278461f2eb40e4a0d1aa4a1e08a541457c7a5f6030063933dd69b128723df765901b93cd0996f30f9fc5f039f83f5a6db1c0f59202058995e7e60a2d9de45c3f15c0f7f2626a3dac4e0d5fb2c1b1105b741eb96dff)))
(br 188
(br 81
(pk 9 28 0x55f58d7eb628a31cefa814549ad7b2e5433ad117aefcd5d2e26359199c963e2d4c52f9c962315bb1d54b69d441724b303b465dabe3659baf7c5cd987c97637aeaf50088d379d5bee655897d37dc96d213864dafdc76a65b8bf93eb4524919d6544b1f13c4caed0a75ef91e68461d35ff8533ae5cce3adf25f6aa014523b0cacd37fa89a7beeb1591c93c325da3171c3e25aba0b97d344b0d973402bf26e5c937312eb5862b4963710a03b9d3630bbedd5f98e9be9c6ea67121339b18c39733cd92cc28b476e6fccf3f218f3c08852e24c6fff35e69153794b76f8c43e1798c2623733532a67188eb7c26ab0748dbac6f2b07cfb90b741b312514ccf022ab46bf28573da39a3871779de57e05ed039599e6c8e6d0927a6d66b4ebab2ac1fad798add6da3a56acd9e11eb4cf058d5af95271377e15e308d26ec1d6205d0bc6f31ce2ff1bcc6f1d332f5028a89ca6312b0ca63ae29aec4f236f9c75e19f915c9846bd315fa4c2a3a154f1f2ec93df19b389c3a2a6bd797764bb2315e9048242c0bc14ec4c1ec01202401815e88e1f0e4eed493ea81c0ea16f4575c0e5609c1c3601edef)
(br 55
(pk 8 22 0x69d7ead30a6310110105d810fc66a692540dadce3df08d972ad5db525c59a03ab8bab997c2aef71d5dad38ce31dbf2214407bd7eb59bcdf11b99e53565a484ce809f59cb74d14c5d356283b2e50b5e27399d6aeaef7d3ba66998201a04d3bb3fab4bbfa2777400cb52e242ea595078562b05a55e6b39afc0e269a19e71ac8de6eb08095932b6ac811a7023aab590984fd6735fa4d8817b105c27d6099388c33d7239243c0f263aeac4e0f9a05e3af34d23affbd3a9e40aa1568dc74929c8289d152f37dc29d99265f24ee4272a6a8580ddda766bff0d75eeb797d7999f5c6b11d933899aebf9719e97aa91ae28748162da11879d6f30799c8c3a936dab2ccd535c49afc74be6bacd3cdbe4c467acc0a6879b)
(br 211
(br 84
(pk 8 19 0x15e12e9c305d86dd1d102fbaca11e934c36ae54cc3fe79bc2eb0c8c657333a240f31b508d03697ee4b97311a5f66498e76650a16597df7eaf3f6d7a4149aba0f5f9243aecc5bab50b91e16210e896fb18ad1707aec3eda67905a9b393a62b518ef93af42d7ed5c0199fccdb5d0bc23276934c09644846bf4099e9e11952058917c9b42e560583726071595f006c5e62757a1edf03e5cad2ab91def)
(pk 9 28 0x3bcbf6c2eb1394ed5c564b150bdd1bee1f354bd7f02d4e305f74156a190a4ab35a36ae868c274f061e085b853eeb55129c1cd5490d81b1aa7785f8d193a3a385ff0966a7dee14c67dd2f3b1dee153b758aa4c0a51b95008172f8a3f6b36ae8109319fd864e9cc9f5f13a39ea677e093b757d835875a08d3dde12e0a8dbae027f1a74a7dddb23451dd854022f42eccc128d2ef247e93fe3627a589ea99378953ce73b26f0b59c261d57bca04fe4bc1695d85a72e91e2ddcc3fa7a598e60a058cc6ddb0e88c9e411eb498c73973f9537dd102fffa5726838a15b0a89f744c6ce8c7c108cbafb9f6a994677de3eeef414baa5c287aa769ca17c2942c4285d971872ece54d8d9d528fbaec555f4429c2a59a99c2d992e13402318977de8acce15a7537b82e5f11e176a11939a993aafeae5eff80a06cc1599676a8853120bdea013ee97d0284a1b5743a4152f9f76fcede1497f5722951fc965cd52b448d56ae77cdf5f09dad779aa250d93b81689862356a634ed02bbdcc0af04c7bc2c0eaf86bfc03))
(br 29
(pk 9 29 0x11efb87d5a9d856ad49aba8b3606f3c59368b2e21a36a8fe8f5132806174970c276304b4f6a47abbbe1fcbbfe635bc75d81b67802a0ab90374026ae99a77616363c588158dfc0da512a59df5e9bd5d1b4d56a929c1f7a3551f2e0371e5756eb95ea89ab6a5a30c403a1572bd97c97d1e1b0f785fa6b91383c78b189ad2ed59b24c1b09aef7c50ac7fe214ef33cfba4acc55721676dae125aba92817a66a9672e4b899373b2777261efb396ac62b6cf1b77b9abe1501e2b5de14e6131cc3a7a079bef3c939db0bdd8f0ad5fbe049b6b0cfef27bcc987b5e0777999afa42d19cc3af52f8a6b6ba4c5d05ebda44f1e1741dbd5d8a8cc46ebe279d6cbee0718f5c2e31c0b94818a2bd8a78c63a69a104bfd471b34f044dff6624f4539b4ceaedb8ec9ae9f3322a51abcf93e9e279c718af37b92b534be4082d2f8f826cf5d591ac1b26356ef7c42627dd7d82a269c9075aa15c793fba6d0b37e4cfb7592da53edb5a4a0ad883cd99c9e17b5c4e5d01)
(pk 8 25 0x8a25ef754fe15bad1e5a699a64e5c4f4b0ac9cb51209cbb024789d091e5985ef82fe48111a79d7211828dad4c66277975a426291400ed77d26452d77d9474df1513a26eb478ea4b266f8e9f725bfccd3776a15fe4f250b82c3a06b103f933c4e57cbe69952f5ccbd058f9020d6ae4e92c55e6b46275e2c757a1b0ac563c62810b874bdbb33758fb2b30a4aa1466279c408fb92f42c78fb85de91c01bfc2f069adab98bac35e4c3a5e6c4346310e1b04eba0ce5ce16fc71c39392e9def89611bee4eca994e607b30bc1d1f0172fa74d656006499f6969b3acb85c00b6ba7175826f9e2c9bc484ecdea38d8959d69d10aa03094df86599d58eb54eb9)))))
(br 124
(br 160
(pk 8 18 0x1444de607faccd96eb4a420efb56e394768fb1f251f84c9cfb763ceccab275dbed46fd307c35360184f4abb0683a76416debf0ccab53aedc75f90967d6212b6d0fe6df709c8426219b5747e5e9507c2aa79314fb596036ceecb30eb2d76e3afc1afadaa15050d42a1d6d0f905658fbdd89ede0c7458aafd3ecb0d5f6734ef8dcbe69cbb15a29b47a2967de1f7a36f250fc9)
(br 176
(pk 8 18 0xe59dcfdfbbf8d0289ea3f4930f9acfc0b4239a897fd57961e9c1fcbec68e66ab4e28d37d7ef2dad70378d299b87c28d7192aedb41f2a468c6997ccb1fcfbc8cdf59ebcab5da4e6aef2b87cae87dad7e51b683bcc633b24cfcaf791f82d867f253ab5caa214f20951932a5deabbd0caec4357e137594e2145f30589c7eef496d09dde753f8ecd9241c468df59c3365afcfd3657ed8f)
(pk 9 34 0x116a143ffd316037190cde2e40f4d97d7e2aedd15783453874cf35b5720ae3b2cfcce9098e8f063cfd1a37dc7dcc99d06be80a4dece8906a7de492f82747aa00180b47bdba09abda70fa8dee02796947bcd76921f7d7f6eb7d9d77fd8fe3faad761f5e86863e75101897f50297b80c829f77245bbd299d4dba9cc36c0bcabdbe2abf40acb0e8fc1a5dbfb00b7525f73ccbccea8fdd33c9b7be2976e5d365bcd3b151f8b59c26693c4afef32003c3ea8578ccef6cb47c041785a64e3ed8fc9df940bf974cb3ead10cd9d9a69d34abf20f77b6a1492ad662aaf8ffe8ceaec66eab853bccacd35e35f5c0449deea77b0d765d8bfec14d72fb5a31386ae3a3dc05b097be69da48aa214cb35eedc749ef17fde93313f0035eafc4e933526f70d370a1fe18c5bc6a8defb4a2e83fc31373715bcc2b6c2e14ea123d73186ce89c2f75527bcc45d214d7d83f04251750937ae19c0ee81e62ce8abf6594ec379968e48fc56bb1568d1e9561ddd36b2d26d8417b742b963d5d92a89cf90a6038853a32734dd65f3bc9379cbe0f30ccf0d572d4d1e2af0dc283a1a385bd1c2897930f6d0aa2d38f83515152d50b)))
(br 204
(br 76
(pk 7 27 0x2287cb59324c3426068e97ac648d3a788c9ce142a01996274016f8754e2741f1db918b2c5c24e4cd0b1ad7368eded30fffc1e5be6c93059cd4062735836298387c8efb500dd9bfd6dd36115abe4b)
(br 92
(pk 7 27 0xcb9a8babcec8f5b895c35494428c71c2cdef0a0fbaee4e5458c7c64ec347f4d170fbc9ef93b0d8943b041331da89ce603e584c132707e3d5ee385c629b7587ee49a4dbfa5098bb5d7214082d824ae30ba76ffbbb7896635bdc7138ac2e3a0360094e415406bb4d83a804868c3da7)
(pk 9 30 0x393772558acc848aafdbefa4720a20b2463fe1486817d5cfca346fb8f18e583f92d3945885c2b1e69c9ee3ba34be00c82f182e651fa68697e8f199b34ee64b137c6895c4937b613ffec63b4c62d385c251e3f2fca7073ec0d97ee49bbb9d9764be3905195561050e538cb7d963f32dbe4bee1b0e9a80d0040184d7c2fd36fb8fe4d9a2c29efd1e0d57c8e17cd317358fd6627eb269c8cdf4645d4de9dce6bb8a5676f27624b7d58bfb78fcca12c62b3fa05238c757ca2963e17b6f34ebf7d1f1584f98b928b212de2e1cfd945a71e2d029057dcde34eab18e477fbed68cc68b880c1eaf5986a41b50964dc0120abf7215ab9b0a5f398c74ee25b9462da61745817b79ccfe469be8a13118b56464842e7fb50e7ec121eafabd66c685d9c2dbc7dcca31da64765cbefb248bbfc1e8b14cb54b1e2d02b57159b086aaf86c4f6ae9a006e6d704ebb5fdbe051ce7727736674ce8c586ceb5c8973b239083ed4d711abd9d4dfd87f635c2835b360b4e31c8b69a50546a06ac6dbc64dfaf8d858c5d442b2d3b495c858640dfa6190b4dfbaa01)))
(br 220
(br 84
(pk 9 26 0xd05e757c7aeab75243e0d8c41e9b06d428758cce062df79bc2b0b755240f75afd5e922b2a3ef5a49abd5a9e3ee3a6405ad67671910a6557a4afc2c3ac6addf128c7255add0fb69b0bab967338e6798af4563019b26fcce60d87188bd62c6eb491f70f38e603364eca828d885301daabe73a030c838a16bebd5f838359e0f075daf4b9ae98afc6480bee57c035a8c61b9db7cb931cb3993bab8df0b0720a8141ab214a17575ce0956df191be16173aa4bbf195bc853058097254498586c5334adc9e3f0160c5e037987d428a34672ccbcae15310a274ba15b98fb87c30f3d5fac390e2bb30df4ed983e0d99e8e172894d86e3ad4c4ad0bbedc779d0a051ac7820f306be60dc9387ddc284fd62b608353641680419f665aa11d6b9941a7dd10aaf07d6a6c25481bc330d6735be3ee0fe1a055f967dd5d73a7)
(pk 8 30 0x2de4a4699696eb00c6ea5eae1d52c51a9eaf846851afb8e6c6e6d283d51a4dbee2a57e585757dd5b91f72d48d3fcc5896ce83dd8439ba83d36c6cc713d9439dbc6a5bc9dbe3eeb785828db312e770eb6f329f75992f04146a767dc2e7f078f16ad63016650aea141d9d50092d6fc1c301e944a353eec17d82d3bac8501783860283ebd069893a9b5f8f16c0639a9ca14f175acdbe27276e15720ba205d9d7183dd4750e8cc1eafcde31ccaa2c6df66312a8da96f65b1adf2758654d669dc4e8b1745edbc3529dd5329cd4416ad59846befa719))
(br 190
(pk 0 0 0x0)
(br 216
(pk 5 14 0x71ee5a56f2ae3c16cb2e705be17c1074d9535786a9d82ec6e36ea692fbda7)
(br 108
(br 114
(pk 5 15 0x39806a37b80a774969bed72ad61d6b0c880fb645b4da4eab96aebd06df7de47e9c1e4b)
(br 260
(pk 7 30 0x33aa27f1aa20350a62bb12b8f16c06c6c46a483b8e7783d01ade15c70ba71c29de1b3bf3a47d0a5bf8e56bfb1b6c25be0502ef40d8aa4aec1dc7d5c47d6a0a5bd4e0078606ee40b006d371ca750183b4f360d3ad701b3153140a414a70ae01ae6ec24b)
(pk 9 30 0x3bc1aeb5bcff674066b1598d26c6a2b78e9301bad8f3f2de54d3298d3dbd10ac0625750ad761836d5d9e28a4c2ebb4da761701a035ab57fb34e730b2dec4b78ae59abcc576da0daad53033ad24db4eaabb7b0c1a35414a701bd3bcb4d46e49611e1d64261fb9f7b74feb462ae8d761f3bfadb4c4d60ba055380f1e4da2b5b7846abd44d6d722cea8289640bdf7231037deda2a6b5bd68c82c010c70b3cd1e39cd55b694ead3fcd9d64730a6b156e827361f20a0b0d0ac1fab09aed96df0591631c57023175110531fbc739a62f2ab3fabc1a15f4cb5d3cec0b8cc5ccf14de526da236e86d9d5781a260fef0032fc5eccc4bfbb05c019390056b720798a856aeb23f0ba58c51f3677e36c33009a6c339d0af0ab9046d9cd06cbb0b8fd862adadd5aa6d7250b5fdec6c2c58e3f35a853a83502b7d96ae8064ea6c4e3c598af58d92ca37eb9bb0968d428a6ab57ae40dbaa6c754b3f9cdabaf5531abd0a0b0bdbeb967538df11858367557b681a26b92d6acb50f3fb1b5d85864b1a9962b829755daacefb55e8ccab2bc5a6a7751bd66a2e02c3d3b85)))
(pk 7 20 0xdd9dbbe4cef1d00a0e954518d587cb9bb082ced361fc9871cc650edd3d2de0d2075c2fd513726fe07d33bcef0bf27982cac6324c56af558c7b51f616e02ab50b820fad1b74a7318355e1cdf7f8ad82fe1b30087fdf4020b8a991a9a0d66f4b)))))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1.result
