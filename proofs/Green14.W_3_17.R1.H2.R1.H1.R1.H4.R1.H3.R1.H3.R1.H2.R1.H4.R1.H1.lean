import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1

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

private def cellTable : Nat := 0x40016e00057000163e2f8400374f7bdd000298000c1ec7acf6bd5000383d2f4400318f3bcc7c9e5800604001b4f1bc4791e180061c001e200039001078007f9dc76e00028769d980009400012000030010d800899d474ceaba50010e3a2e81d673cebb9c761cd3bae64003d8e5b9500036392e41de71cefb8d0008d800659c470e001d700086382e040037e0005e6f9bd37ede4001f0ddb74709b938adc1e06de001490007f8001940007a001f700110800031b06bcd8b5d0010435ad61b26acd9b546d1a98004ec00390d3b4c6a1a536ad24002be000c0689a1346d04002f2001210004f33ace19e66e0015d0006a332cc19a65ccfb2c6d9958005940010e001e5000e7322c819263e0007f0002c31ac618e62cc9b15000bb8003498861cc4b0d00063800504003e200021000f3302c01825fe0005c5f97d8006f17c5ecc1af46117980024400304bbaed000b92eaba1785ccc2ae5000b7800399705be0017b000612dab616e5ae00061000372d2b4400100b3acd000592cab240022e00132589612c6b016a57cb8abc6515d800774003a4adab50000a8000295855e00010559558008a15454e001ee549518008015053caca9d0003b29aa6400106001ac52949296a44001b0a3a8d000a9800384003aa001e100028800814004260003a4f93d8000b93c4ec9fa74501392829c1424dca1a6c5113528a9a400172000fa4c9318002640012a000b04b92d25e961304ac99a55000798006140036e001c6499258001212448c93a444a1218006ac003408fa3d000a323a8e12046e000e3000512328c4001d6001704591522e8a11a44c94a250004b8005111043e000b44390d8001cc0008e000330000280006c0043e000124190520e8240002c81a04421018000f9003fc849fc428fd800150fc3ec859f5000d81f27c40027c7b9ec430f580032400322001123c8f11e67840034e001223b8ed8002a0ec3ac779d43d0e980059c002b4739cd00074800310e438c729c5000d98001e0e037e000a6378dd800284001ec6d9b4370d91c26c0e835c889ac570d5800624002fc699a5000e580007c004160002a338cd19e660d032e001f4328c9800130c831e0006b0000e80083400046000010010b182600c22fe0022c2f8bd1865e0c42ec62974318b9800700b82de000bc2d8b51a25a400316000cc2c8b1800374003520008c2b8ad15e560b02ac59955000cc800670a829e001c5000318000d0a428c52945000a11425040017c4f93c2989d800344001744d9350004e800654003704b92c260951324a09c24c54925000678002b4002b2001ae2388d11e4609022e00157000a5800864004044390d000f110a4240042041905000fc102404003d03f8fd000e68007407c1ec3e8f4220791123c08a1de00093000cf800220741cc3a8e5000c78005b0701bc388dd000ec8001d06c1ae001241a8698002a86819e0016a198650da3207618c488c5000658004bc002e82f8bc1805d80016c0044a001fa168598007685815c2d8ad0002280013c0006c298a4150510aa284002782789d000c909a2640029c2589417049800294001082388d000b08004d84410c22885000d1800668400fe000f5000fe80077c000941d8740f0398007cc0004e000400d83506e1a4004281986500098062180380bc1e85c0f82d8002b82c0ac20854120298005a4002fa0008a0982504e1240036a0007b0003380010c003d6000180781d03e0e02006c10834088198002381805e00162058150460a40023e001c3000340220801203e001a50003e01a0600e02e0014d0004d8003b80801c0480c028050260202800c3080435001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x20440500000000000000000000000000000000, 0x58000a00000000000000000000000000000000) ∧
    ClosedState 279 (0x20600500000008000000000000000000000000, 0x58040a00000000000000000000000000000000) ∧
    ClosedState 279 (0x20600508000000000000000000000000000000, 0x58040a00000008000000000000000000000000) ∧
    ClosedState 279 (0x20600580000000000000000000000000000000, 0x58040a08000008000000000000000000000000) :=
⟨(br 172
(br 119
(br 116
(br 106
(pk 9 32 0x4aabceb8c22716b3c1446279148abfd07c301ceb3218adb3c4e09f2a50b9c322e2bb55b58c709050bb9c454af2aa8364922a31e5bc61a490ee70c26b70eba2b9d62bb0344d703e5c2e22569d6e76ad02aa126637f8f23dc4c7a2de47aed52f7a4796e12315aa335ea0cd95482a3a3fbcc5abc9bf85f00f1bae0689e7f9892ea1716877408c7477364dad9ae4e31c8fb433f8e5af2ee10ee272d45f73b181dd15554a30bfdcbe9bd31d6b319d5fee55ad4da944e230efe388b063ccc623f2551732e51e29608d6b76a85766ca0eb862b679942c6cfef16bcb88b1e5afbd62e239768d67131c8f31c4f18a6f4e286ff6a4bf1cf7a71798cf31b3b949679bc9c50b8be3661846b2d435f79e3f526c9c5a6e0dcb103909155d947bbe34b62767a0ce2358588d6b82b8a6e85cbe5ad1ae2f99b325809d725aaa360ca2395ad5bd371e17c17fb4abfa058ee0ee22bf86ed733a34560e6be5c71c67072d2d4931fbb58e3f6a7579f5ab46ad5540e0a498fccc4b12f5fad7c65395c2188f37165cc7f1c4f678c89114773186bdb)
(br 98
(pk 9 30 0x29c8aceaa3f0491fdc423762add83ac4ad19158456733750c263109f4166aefcb6cf2fc1c7f594bfa73a232dde3619b53b5bbb1c387c72599b568dad7b316fe8dffd523db6632242288a25d48243e3a3d7737a3c7ff167b44b333c745169936312dff37abb1891fd68f91ebf5d9573cb6338ac1cecccabdcaea358edf1c676c9b8e9da8d98e46ddf11d1234cb3b947f756ee12a915862b6bbcb956c75c4b7cca2af2dba82cdde6fbf5d975fa36093fb8b92090770926bb1598d6222a50b89c7fce5db56a91113953da75310931c49ba81f5cd75b8b12c15762b58931a332d81df37572f8828a1dbf0878a0edb60d7da6baca07190345e5da4aef999f7723e2c30a68b44e07c490665f3949a126cd6a2378b77458b5b6310977b1c3b3325b43f789e273f6e2ed1fdf3388938636db384c74a2293e2e7cd0e6235fbd1da9547c7f6d9dff6425c68b788b1e228ca3c0e31f2075f31f89e075ac7f46dc29a219ecc0a8770daa2c4e716b89e196addc4e228d09768ad1ee20713d9fc70ef18f66f9f8e18ed85a6cc42272fec56503a2d1d9b37)
(br 76
(pk 8 33 0x57ed627365cea14d111f2cb95ee3355110925f1c98e13a3b556d84c3b35e2ed49a278c6d72697be44d58f486e1175d6465795d91fd1d58a3c620d106e4e3922964af897cc4f259351abb5d90ee7bb1d1ef2c54f1c8d37095098a85f31c0d17bbbe5bcef6ac4e396de5c3c733b5091ca65f13a2d622111749df1abb26bc792cd74d2372dffe551396bae5a034433779b2bb22b975cb52716bcba43796f23c3a70c8ad76dc6f68138be8f4747f58b772282fd0ebba60cddc6e2709111dfae6b8bef986e9a123faa96c4f2283aff314b7b2e2d35c4d23eecc6513c5a12ff57e351d05f830ba3de562ce769b3)
(br 167
(pk 7 21 0x1d6ceecdca49eb82bbc96557299dde4e64d5f5ad588ae235536eedd6d84da99ccc0757dce75d572b8b6c67092293c3b529555ff26d969e43a02e4c72e772a946fe41dd5db6de4c98cdca3fa3d76a958bbdcef30ec16793c767af9b8ca153876af9f51bd71fcaa728f3bf9c67075dac5ee12a5087c8b60c35ed5557a50f785f50de89ce2a363665fc1d52e5c33e9)
(br 159
(pk 7 23 0x2404ff83eb8ce31c1dfe0fa6863daa2875d4cfa39474bde15adda64abe3c4502b39b8e38dc3aff6e8dc96637392ee1d735db61dcc656aa614610341d24dab5fa3cc4e1ea19cc5547e798431e3f41d5aaa858daffdc4b98cf37385f4eeb2adc96aa4d7588b770965c7fde3bc84c71b30be22b3aec82ff8eaf9d63d1b0760c0b22968ce07e9)
(br 82
(pk 6 18 0xf30583ebbf242872c4b54ee72d90f97086be71d161770aa0a1c727ee25110b3c8aaf93861316d8ef453beb7abd5f28b6c2d873bc63163971ea469b69a3113afd5f75ed)
(pk 9 30 0xf1d97365f3168c4bb3aea113c54eec8f3365d141b56f71c8770351d8adfdf1c5081dca092fd2b4d913972123fc5388d62f51a0f98d3b8c2450d69a43dac0fdae055bfa773718ef328488ad8f4690f8e1afb437468881c61035ab5ad529de9b21723b1ad06aab5aecb8a54d6b1e7c4e3769a24d112b5977ea0a343cffec9a1ac57db1b11da34e3ee6e1d39c1bfc782816366e43fcd4acba0cf9f51463b2587f548db8a077b40e076344f26856c7b3ff45a795527237aea1af9142bb84120b27d702be827ddab16edc0bda6bc585d3456b5784ed935eed4a18c0fae721c9526fe4446de6073c7828ddb2febe33cd93c779ebb2ea9ad61731aa55f3ea95da41e122adc7222ce39dfe622733bb30756eaaf9818e7becb770d68d7576eb92ce39342ea53eadc572362c63eac47bc276b9c703968239756807d733914ad0e33abdd6e17668b6d9642576f9a1c5a0e82ff53c730b94568ecea2b51f364f37382c24c72cad9e393cd70700e456773aecad3cc166dc3939b8db8770aecad3cdde43b3afd1a3cdc5349bdddc597d09e13547257dc57cc31c39680e5633d343e03fb6371ca1c56f9bf79c0be6fd4fb24d1920e27ff392a98b3fb5)))))))
(br 106
(br 115
(pk 9 29 0x3c8d5f97252de9baa173972e61afb03a08e4674f19a3c7a594d9443128e5c6504c08e7f34750609279dbd431430cb4e55f24d9cf580ec6048246a6603d799ffa7cd8c733102482990cce55282ddf2c61aa5547a2d7790d027ccaa0a6c839d624627ed1ee71a039f99e2365d4f40a3d06b13ccd930814618936456cf5385dd5c25b452bc83337f88a734190944ecdd7e40a59578f48bbb8a22341893a85a23288fe0a83eb54ac4b5a73cc57973c9e66e042cf8f9e136d9eb0c265c2e558b74332490717a19f1dfea9589b279a045610f5aa6ad9720ce5da22cd8c2b7ae5b8c902217d548c32eecd63306702b770f58d9fd0728a21f2087bc66ecd1bd6390258928bae6583afb26c8c61bbd9ef1dc223b529e40eb9841672c576e39038cc641257d93702231231d96861de7321b5ea2066df313cbf9451e4532d8cf4dc5895857541272cb11365fa190a8279f10f4d90f4cc4f7661ec78673c8d833cc3373552a838c44d9ebc7b5219e40e5a066613d3f02b3c0e7989ef9ac462833990d8e35d14ea6797047e6c49875f)
(br 159
(pk 8 26 0x3e814d735cc86a0bd62b01cfea80bab1e1f82abc93dd23edfc56e581605d5737387f5f1b816224badc9f3e828cb2d6fe7324cbd0c48c97c0be728a0c4bb48a051bfdfd1e3100e1575a28620b49250dbf942865954eaee8edd141509566bdad923b52624b5ae80a4ae653d55ef40a0d52647cb7f0c8f39afe25dba5561858b4a7006d723a165cfa8547d8304953cc8b2a78340de6c855539d7f79c9a9897724c985633b47f798e6052b68f91e9f6e8e6fa3fad650b928f1fc4bb5cb78ad3adc5a99f7f35c291f11efab75382d6a2350c7612673fbf9fd8758d716f509e64b54ce7060691e7311afe29c2b2479a0ca9c7a191e056ba29f3568fd54960b3cffc11685d9be6eb21bd2f4fa1264a6c0bb6b1252deb7f7523c1bd1b8fec0d3902bad8c121fff838bec297d838ddf37398cf35de1)
(br 181
(pk 9 41 0x17a127c97dd696c6e032ad5dc93325c47f11b95dba4d68e9db6ef1552e88e5faa9a3c4a09203dacaad93a23917756d68f24d535085cf467ae9e6afb5db6a9a15658dcb7a7c100c45fafa1e6dd1299205a3e0d554dc47a6c8248dcb67de18063679d8c41049a5af1d1508dc2c611eb9cc6b59905c723d1170c655a0591dd719ec73730c2ea1165feb70baecb749818c9315781603123eadc3f8fed284c84fce0d4d7e775a9552b70b8171d20e3cd965de653d8fbc5086f0a926648c42efb2ed27c42b1ea17ec5bb589f222516db3de399ce799cedc49653ceece709277ab504371770932e529ddaa13cc454f26b31f91fc72a9b8a28e89159442b063c0e3923c7376413faa4220b1c8ffda09568068105aa555d6af54de5fae4b6c0f4e416303fb2a9dd6bb2eaaf782f9cf35f08849e1)
(br 203
(pk 8 21 0x7de76adba4babc37a70e47f22992c41a24cb6092bb2270bbcef22f2a722fcc3911b18a72b1707b6fe0e038ae940bb9c7a814d8e4c9318cbebbd7d926450304989b2fd00fc2af1591fde04d299106651ed777d3c328fe30402f9cc7de43b326c81c83e45b99392cbc2325c6efaccf5d82484eeb0720f24516c82b993cc072b09f5e3cd6c64ad146a5bc86d7097f964640c5d1e6b696f219921725bfac4e7e059cd5)
(pk 9 25 0xbd0c34f2942c6c9ebb4cf7688f7842aa72588ac65f25dbbd8c3b486c4b6ef2f50abcc55ac63cef452dc56af1ca4c372848abd6257839548dae410331993bb738acf3e116b50f7a3c25d6635d91dab4cfa786ed900de64b0480f92e2393a8ac5c30be60e67bbd76455a2cd6eb64cdb398956217a931abcb7568e4812b03f0803ef321e64bff7cd0ab2e30a5bdb623468e425c30c25beb2d60b071ce3d3632afd5732b4124d954bf504977fabcc611784c6c99dbdefd54a09115f374311f6eb231294ac069c856afd77107f1eaf4d9cc6354226ee2ad0910313c861145766384fd2dae779b95aaf2a98b88ad6c39ed8ac616baaa0cab3639f21117661aa55af12bb472b7f0598cf307515fd845047f039f30932637b7f569042c8a7f9c80ec6e27fb64037995fae364f30395a39bb20888b9c407af4323c79839599e8f5296d64f26182d656adc49ad9315b5c7a67c5)))))
(br 102
(br 86
(pk 9 23 0xac9dadba82a7977de75f3bb4a9ab4b597fa9037dafa223ba9bde856855519f702bb55377ba2f306aa12f4f30b0a179b74bf85953569daa9d48a90b3919afc32f970bdd06509e6077455376a1c16e5f5faf4410abf029e7da3283ef1df52ab6bf1c74df683b0583e2d1bbc517fdeed1cb0cddb5aa4a7bbd076bd145babb231e65e8ca637595aa9b7743c193a9e7f6bf0c6abc52858632188394f15cfa235d82c30fbe09d105f2f8db63af4e76d87c0fd49dfee31ce487779df56d79e050cc9f059dc5e9640d30c9f72b91240aba2f302f8a7d3af886f145ce4d3c50b9e07efc50f8af76daedc6a832a857a0ff5a057fb185559a10b02ddf52e61996baa3bfaf9ca9edaedba46958cbeff2ed1d666db5df5a5ad5497cab54c641c65d0ab4ffba90c22fe8713f43deeb463ed94f8eca7af4a1ed397fc81aa9bce15)
(pk 9 28 0x2b7f8fd10cbc7b598d765df947419f2565dba5ceb119ab7b757f15483c935be076475d11eab406bf2ebb5b9f3c3cdddad06ed158ccbd40ec43b854bd5f85f0488dfe5ba79767a53d57a21931dac79b59c90d7f17f53c656eb6d53589868761bddaad186e7d686502c3d32bb55bc1f7cc5a4d2186575edbfce2906cf619cac4b5a2a7443a799cc466b43903463036b7a5f10c722d268cdce4b76b2dae3fe341d639cc3580d3290ee0c97cbb35bcf377bdc614ae41afccb6db0c65712aa9ebf7119b75afd69ccb179f8a2fc56351cc6579f451dd2b74611e6ef5e4a5a9992738ac862e3d1e7c2c92af588e5760dc4963547f708ac7aad2a9915bee04d618d5e62719416f2c92dd19ef3a2a798e4630c4465288c29ddaeb29645b4b1fc1639556d806657652817556557a1d8feed6da2af2cfb5d48bf30dba46548ee6dab79ad41847d6329e6a987f324c5465474ab4f2ad5ea154c72cf29fba53f6fa23fd8e46f792c86ea8353d7e32707e44fae3c99fde56f45c57f963c91acbf043ffbc7f1aaa66381ef46dfd6b38414ef0756cff5139d4f0c5fd2d067bd3ad8c0d76b15ac4c72ac8c3f88adac96a13cc6f12cc21ccef97))
(br 120
(pk 9 31 0x79056e19155a7ae71687e12486326193ebf0fc1cce6c89f01bf4ce437385199e6268f541c6ca579bc515a9315f90e53e0bfe8cd7e24e0428ab4157ea557b950e2486278fcceea1e87a679b4d01cad8d33cb439639866e41bc9457e6c9e6e73392c9c38a83f29b1359cf3fa38bd45a96f3de9e68dd503a2550aa6dd1fd060694faa6181d715fa8ed1a54f3e08109b9c526b2fc99f5c95c320de1dbbab4a92b36486050773847ea833493d4eb97019362466bf835a6c91e4215c27c9d6d3d1b1291b833afebb5aecb98e75db19b99f31e6062b553cb8a2c95b0e712ac3bb55212bf8ec872c80c66f9abd5b3554d01d0e0a70ea9c56eeede5f0fd558615a7b962b50c628b3c93c569939886aa4e3ccb437d73748a19f22743b3d56088bf25698e17d560c27364f20e82cf6a07ec3715fb5d55ca411273b5791ca368d751e8c2b7ae10ee1603a09576c86323393a0c5a8ea2d62317687b967375e9)
(br 124
(pk 9 41 0x55fd06b5686f53dc568826089e1f8181ac87fc03997c41126fe22fcd970756a19f5105eea985d5ee2a9055d9b2ed038cc86126318daa687e37cb042ad54ad42507c9c36aad2c88bc901bad18becb9cfacb25aa5bbbade59e199932f623f848281c5609752f2ad372ab3825bbb6d9ef301dde6539ddec7733a9e6f3165a91beb792d1542e810ee73db7080eef43fa918483962d2280e3765f58c50e32bf77a2cad33c680e8b26b9c6ddaf525865122b634e13f4139cdc9c55075c352fd33bcbad2b825e47fd27975832d6adeb5392fe658d93701c9a73019e3f7b89b233e4b5832d6fc0309cb8ccea02f8e6eb526bcab4f4549b99cc728837b8f59d3fe071995354aa2433ceed5886f76092b09c56078b104dd53b60dfbdc2ff5aa2d76ed5890e2eaaad12ca3d46d9fb1eaa5d2dddd9a2d76e48ad2c3dcf190903388856a12a7a2d62e91b31857eed26f92a47f0ae22bf684e57b1732c4bb8b8323)
(br 162
(pk 0 0 0x0)
(br 94
(pk 9 28 0xe72d67fbcb66a496836d8965611df8e46427164e75ce601dd839f22757b9cc73662c5fc44726cf529c6cd48e5cf963bc28c8fe0b22b8456393711b541a9c84abd53738492ec72e7e214272bbf2e26397f3992c3396db1bbf4f21425ce17f1caeea9f839b626eb99833dd9035f1c4eb8671a10b1c6b48add0cd545af9a356b5f9cb88ca1cf90cf6c1ce586b7cde4676a4d86b712335eecbf806b1bd76d5b9d0edb6bf2d8e51ee3aeb226cce3a35a33afe6e7faabbc867e1c8dfa86eaa8d7088dbab5bdd9ebb191ca9ea7adb2f71fc2ba3c125badb228ca3472548d6759ab2d824b39b2ddf5d76552b06a0d59c46e1408fdba4d3332d2c1fad79c5600edbb88b26676eaec358d9a9194d9ad08a7eb55fc39d6c669b1910ff8191b732341ad9dce81228fdf31151f0192dfe5a190d64e134cc07d4eb8301e2f2e09134aa23523272cfc15f8e6e4696c0edb218566e6122d56ec0ab732f0e324baed523915a9c2e73450fe46228dfc8ddf2e8beaad)
(pk 9 27 0x4bdb0751ab53949ce55fdfa12e75dac4e513bbfac38a5aa60a9d76e7588b783d67e83f09d62b7dfd3450ef9b56a56db77639b8eb6adb0312ea9528df239c19b663eb91adb0939935e49e6bf48ea5dc181d44f3ae63abdcefd8b3a4ef1dfd6ab407f15e57e24dcbe13fcac91dfd3cf29cb6a8213e9e2b507e63bd17c71457e273af8427e5528284e25f590953054f1d71dad7b6358db4513bac5c56be62775bc98a2cdce983559b2a5b6dd438c82b9cb62730dd607199146df5d7708e6964d0931ffc39a8953aedb01e5c6ec748a019df16727845607ff2c8b26e54f287706b309dfda0d77670ed88607eb58955163356953e4fc2dc125c2e27111d98cd42b5a9ecb85c0e638c3ba9a09205b5fbcdd3716b31d9365c33b546a3c0a0e8e9dfe2a0dbbae82e24161993d5f58ecfbd5e17128feeb1b9cea4e2d751156a448ab52560284a7d336ac125650bb881c3363f5888afb43bcc98c2e22072a95a0cd857da54a697f71f255b167))))))))
(br 123
(br 105
(br 121
(pk 8 33 0x393de63a136ff54ee7796d9c7ea6b2a95524f94efab70a3508ed6119fc0bbab1713945fd0b8650a8b8b9c2bcc19c8cf34085311c87d0a2e409cc5adb0b51aa042e9d1fc282c5ee27a31796c80bf79e6150c6dadc5e66b1716e85d7a3ceec24ccf852a0ce35ee3d12bbce770cf33fdb56b12f52a25054bfa725774c92142ea7aee3c0f549e627babfcd22d57c23db178157fba5e98cbae18253c5def12bdd6b29e1f118f4a11bdfa5978e3cefc5d8258d7c639ca3d779e3e9358c354f7847ae53d89a4eff22f6dabe4abbd6527cc90543bdd3bcf48ee3dce26b1ef11c9e44605c177834dd1c8fea905259c56e353cc1287be9471950f57a2ff71e2d0bdd6e8fcf0e2c782a957d63c2bb3201ec746a755f1c975b665ee7b979b2fde85d76c9a157e849)
(br 166
(pk 8 24 0x21478c934214781aa551f65ba879d59de44519d7f6a6392c9b362f56e57c2d1f9e159265a0e869d3471a6c7e10c526cf1fe6d7ee10c7c9371d2389eea6efa69bd0747ed8e0c3ad9c6ad4c73f23e2c8c8f23f84f264176c31ddee23cc85e43c1d4dafcf3961593c7e6723ff833ae8f13cd94d9792a02cbdb64b7f9f828ad36698bea7bbd1677918cb2d6c6708ccb6c3e2d97acf6d88cef32f20f8bd16ba6eef22f7097a9b5d96d9ba4608d9c3e212be2f9c2c70bd74cbef87)
(br 106
(pk 8 26 0x661c2671e6ee4afa676adfea786a724b51f1299284b23f64c7395a519d7a108cc8cb51e8b5b3a75b6252f5ca72232b2948673058fbc3e45ae3ced25ef0fc566bf0bfddeb61c8cc46c6478e1952da3a2d585f48ae71c2fa6663fd07fe113efaefbb0e430ad6ce85593128456dfaef0926db75b27797f0bc0aa9ebd1fcd9528d9a75e616cc370ca8b4625931b9c8ab08ac9676b65de2dfebc9345c05bcddf9e1ebbd2ae740ec79d3adc32ce19f22d929de952308a68442595e167d485179897cfa8fef585763ea4d533240fbd1aaa625509263f71f38a4b10296b23cdbbd2887fe5d0fcefa13f6f1d5317a8b6ccc4505a9d76322f3cf9ca124d5f78edb5d992a999f3c28bef91de7a9b5b0b85)
(pk 8 29 0x3cc5d4e87b368e3f3cc33670cdca86db2f0a43da9ce627289e05f752ad89b4e852102a1c5cbf339c90f2a365bb765486a64bd21c8c1247675f12a04ba10ce88cac17bcc678422e75383e5def079e5aec64569516d491cbd0497096da6232ea05ccdb129e71e2ee781a8534de66c8ac3daf8bc625ac248e3c3817f42f07db6afa54d912d48cebd33d744ad4b883aa5588ac8c2f52ce8ce2b5a975b6d35d8c547c124d94aa1c8a9d470727aef3cc9b872eb6dfe9d5baeda7c20e4f41f2df216c1f4d8ad9f52435d93e092958b))))
(br 98
(br 115
(pk 9 28 0x9b1984b6cc5b54fa39a5c2fe311fd6b5b1a3f98c8e2275b74b67d323e887742abde3f68e2dfcbc3a325b0a1f75c1a0546a88ed9b2fea152ba888cf90bb88cf4debb26fd4390ce6470b88bb42487deb064bc35b8bf75c2eed52a8fb92872d88ca814f1dda6b8c9990235bec85aeb972196be24a93fac7e4d284891e2e766955b088fb1e745c45a8f179925cc6e30c99dad0bcb28f2185cb6fd31b8bb446fb06f50e78b2fd713e8490f05f42e20bbac358fee23376a3c3c8a19a39d6ef28a94b22496e96cfa8f0baa85251c7cfa5b7250f2a0abf53dc60d6a87f648942ecfa9066228e81eb7dea49318bce89fdc40f715fb97dae32308594e3fafea4e3fd06aa153c3865d6ab9e1103d2eb5ae226f5d1dd71e0756a5171192a415d164d9f1a1f820ca94259244a5f7b42198549713d47de2b26e17e9c7ea447995df47de482eb6872a48caafb3ad1dfecfb10fab6a90963ce6472b)
(br 117
(pk 7 19 0x55834d936b6c9eb9d4a39f0b39f9ddda752215aaf185776416e8584a8f768ad76e6b1147ed682f2b1a913661e70fd5552e7759504ff58fdd69260b1cea4c964cb755624addb9f922ef3c2499ebb63)
(br 90
(pk 0 0 0x0)
(br 109
(pk 8 28 0x33e95871783c95f2278bbc281d8285d0b434552a7b8bf435c107ab24271cf28673a563a41558545d5575afde4e390c151d3f83e2bdf421f1a76afd0796d05e486a78fedb035ef0fa3b9e584a1aa8767dda2798c3da7965ce050f992e2f22f1fdb7feef0b82ddabf5961c23ce7ee79f495a913cef433ac09cfd677adf84709444f5bd0f663f8bceff3c912ce707aa42e95aa55a78bd0e3fb8928ef415c78c27cfe64b897a4af0ca24b75b3ef222bf67dd99f16cbec4870bcb754ac3bd3e1eeb0525b3eea5e9a622bf05fd07f6dc7609baefff05dcafc606bdf653bc95ce2b8f0dda15ac7f6d992955d82c1e2f71d5092215417686b1e2f6fc64a7d613ae54a1a50612f7cdab5852a64a841ed30eee95aa9442cba9e0fbb57e83fa50b9dd69ddf36b97597ef33)
(br 100
(pk 6 22 0x8a31738cd4e837cc96329d07c563d13cfacf8965a16ada1c5b259157ee107c7af29dffdd24775)
(br 125
(pk 7 28 0x326937d7385d4ab71889ee35d835d571387c70f03ccb6c5e67d5282aa5607b0cd7bf09e9f7487f87a97bdd24530d0edb41b3e2f13d341343eed0f2a9dccfbbc3be5bd061f97075d2b517f53fd1cef5d09)
(pk 9 39 0x97554296451898e4f942fd80b4b7f8d5c625d51fb9d92d151324e1db710a5525cc8d7830c98564453fe0e79f318d26fa18eee25d287849a3c3d4f07d7ea52f2d68352170fd4987a08c8bc7f58afdc51e2431c3d06d71883ae903e6d972d3ff3e2fb1900762f3ea7648a65cb4cba8a059e71a19de0d3f7854a176d9ce8ece7325e9f51ab2b6c7f47b8c5e8e8f5da83121ee918ffebf58b8f58c777a381213e24fa646574123ccceb4bb8431a5318bdf351f0f2683e0eba48a17724448f2a196d83113d622c10243cd9b3c1d7491c1f7f8bfc819f5b5c9a6321a8f87aa59f20ff9140d08b1fdebf18dcebf78e2f4a8b8ef8f73a549a47e7d7ea94b8ef8f4aac542a9e4a95972393c04b33830faa7d54a097f0756ae903c85b695110961e65cf5c5628f6db5c5efd417f83e27b3d6ae9eb20a29def1fc91fa91eeab5548c82e16ec17d58716e63859550f77f5914cb26f14cfbb13c8efd438490a23322ac279ef0f5f85c8ea943959522f5d)))))))
(br 91
(br 210
(pk 9 35 0x863ccc30fcca2dfc8a79bb4cc9af6c28175c4f710f168c679f91e61f02e980fe35faa8f48ee5325f322bc8b44307c35239fe7ce503c2926623cd566cef0f74502dd0adb4ee1bdc372964c92299c62bec5a9b797167cc84b194f4d719b3e7145b6a8d30db6e2b2b97f18dde7e79f586679f51b6159f679caf323bad7414f0f832ea6c2915d6b57ece9a6d72eba87a1e3f2f1740ba6e905ba8b222dd10bbc3c5e9b820c87b9db64765bf47e2f09204a94f319b6d54c32febf0a05d30f6743d2f41756c9c91c97387ac9264764d363f554e959ce3cf3c97d6e2d7bfad0493653a2b418b07aaa1ee140b94c926889265d13c8e3167d36eb03c7a22471ad71677908675d4db3f0c97b045918ece562187d9e8b390f3123ccac4f03c8bcee19648e6b9e6b176915d5ded92dcaa563d3648f9f29e3d9b3bf2c799b259671ae5eef53db7fa24ccea571b864775bc20917a37a06afce1ef6987f4f821135db212424cf4e482410f049188add4cad879b9f2c9a1f97b5c4f7932cb411abc21f92fa9f30be75749d0924e990fce45d69c187)
(br 189
(pk 9 34 0x66199e9de8f3cd4abec12784733173964e531cc8fb4f32e409949acf93c7bc264b9c563282cf2069ee57111f78e315289e2f4b056b665c859e8f3cd4f18e657d8f305e506b1965c43de40cec85b1ac9e73e7ce145831c2d58bc47d04b2e23eb3aa8d7ae1135ccf90f01e640d637bb465c54f2109e47c215fd0e078cfcde4329780b4f49965f127af3a6bbccd821d719412504c7eb205e47a8e67c27998e5ae13ccabf1b3d6a97b842f327424a0bcbbf2c728670213d26e10f739e645114680f63a590c0f1998f964743bad86528f3cb02a228d67a1c933642f82457591de5efb61cf2cc7188ac8e27b9c66e16e935021f0f4f9f970e981e6d9e82ce6f2678933d30e0c5e8707c8eeb69f51deb67989e33394ca354a72c139424877f0b1c660f91679cb0ef2eb23ae996f2e1049412eba8cc67a42254a4c563ec1759aee54d9cc4f8121b2de45b75a5339d4e4b987caae79d8b)
(pk 9 34 0x7495adc93585531fcb2e37398c140a1f41155a69ecf2099cc82c9d037bcaa3f17f6eeaa1ea5411260d4d8e4cc0a2f759e85f6b258ff54b5f12d76fe2547671f68dfc1f679de9353dee76c78a92f07bbc1f43c1028956b1fc5e71a7d840ae28a0d49323bb54a6482a7784876323ce4637107d9e53d151e49f388f3f2271a98b6124498932f4e8932591dd6a4953d3bb5dce7e23f52766c0fd4c268792dcce191f3be59b6cb0c4721e9d3ae6c868a056321554c7f1ad8267fa5d3cc20912c8d56154ccf2da3deebf75f180a45d754227277be8ebdea7a4c0a8605557302b1822e1830e0d79c79a1defc45175b6c25ce875f67259227ba92603c8b9a2cfad9155b2eb09223fad4ab7324933301e6782334eb9c59ef0539354ca7c2b21c9370eaafc726393ee70584a654f67a3cf311b1)))
(br 77
(br 189
(pk 8 29 0xf495326c824addb65d0ceb9e4ac44b6278ce6672a68450f4984d49a59e49a5b2eafc2e4324c9679eb6dba41f824709e3eaec581f9f16c14aa64bc4d339f61ccb9a56cbd6892c65e41d03ed55bcc32289e19f5824b3dd253f6cbaf1c3d31238d73202a7a3123842666cd7c1de1c24ed40f3d258c48eeb799d097b08af3e2d4f62c1fea16d525fdab6d9f56e224b318c8faceb10b8e4332a09279bc87bac8e87e1)
(pk 9 30 0x13a5e0be4bb567b3e8f254d726d7dda619ca5e32861b50bf84ea966baaa0a4c31170f23facb5a7465055f43ad5d65aa3ba91517e5c2fa78d2790fdb1543d429554b3e13cbcb687387c91d4f3641259e7f23a0790d975aca9d6666c8acb52103ec45b9d67a1cfc2daa87f10c90d1d5b93ecd6e4b563f3ebb52a12f22d67d1ecf7585c07a6bc86b78e8faaa791fbc455da9be916b1151f33b5ccc28946259588fe1e1fb5c244f476316dafc5e95b51f674efeae22c63c66430b88b753a77add50cc7e558f5b8b5d53ae23fa9ef27211551fcc6b725a35e57e2fa92551c2d87e7c331563c3d1d8fe4358b8f5833a14e91c0ab64ef552591d4f229b212457e3ca9a9e252f744d974ad5df041757c973eb01d91cef228f2a9c85f049d4f88e146c8490bf3f0e08878248f73ff5aeddd6e5fc9a75b385dc205adb01d9568414a13d0f2845fe4a132193392de45ae1195d3b82cc4f30946415576c76b6634eb5579468bcf34f84b9e079101e32fed3d0e3cdd6aaa967c5e876d85fd9e54d9af91dcc4ab3a08bc4a1f3ad9f3983f165d))
(pk 8 29 0x6614b633d4aa9a696210bfad044f74945b625555d22121b77715b3f16bf35f168b62f33f53bf3c830e7188464c341a6dde67058f3cad4abd5a6e623cdb5b4123ebe872f077213a9884f832185e2513c26742f4ecda343f3acea59d5cc5a1d08f411792a6c14736c8e6bf90c5a32bf67ad6beeb2f4c777b5da79f3b4210bd9dd65fc6496cfb4c943e67cce7a57c16c3a4313dd40ec7979e74d364eafe23d48d72fcb8842d97f4b3e0f928f51a6cc82188febe12e7d3679e965d1a05830249c89e47269ab39e944bacdbd75fbddde41d335c1d9d548f72c82ba1cc7bd45ad71f8e552eb3bf4d3b160f)))))
(br 139
(br 125
(br 116
(pk 8 31 0x5f8909c8a55815bfa9cd915d84efbfea4716b8e7d5e4f829a609af51209b2322b77b4ffcea45fbf846cbb8ad6b7846c72545ea76708e7fd985688c4a9e741723b4eec4f8ad951189ee70c21d9bed4ecfbe6aabb766e52559f7cc8aaf7faecdad38506af7faecb946b2bd448e7e969c24e410bb66d82843fe2328a5b2c4b8bc19ff8da544b3099c70ca824828af864709dc353cee5793bffde0977ac9024b2cb49fbd99fedbcb5d92a39e87bdfe8eac45aaf0c2563225f0816ec8f5cecc9f1b37e477f9a7bb88e6126c84cfb5c8f022eefc8c8216b4b976c4f97ef7a2446effbcaf2a6b2d2bdca922a70bb9c2812456223227f84336b4d7099519fbfa71fec2e17867697e5e166e2b4c70d38da0c2a0f978b46dc6d059ea12f416ed31c8ddebf04d7b88a2cecbe9)
(pk 9 30 0x1f4b217408248aa562092056cb8c562aad68892e2b5bc0964ba61ca8e182d731d3e54d942f7bb2676d286b3e8dd5bdf331c8676ae8f3b5778f4723cea55a2b514a9778e52a196af3904826c8acb24b3dd524b15ab542450b5e65e05ab7ad48ae18f5de4fb756b5d1f7b3738ab03aea255251d3ae4627d4abfff5ac9a3097f0b82c6518e7aecd6b5205f144dcbbf5c4120979b5c1214d7bf0bd515254f79bbe9ae722b6ec4d2caad452a5ae6bdac56569528ae712b7644556f68147711d771b1d9c2a8de5cd75e90a82aa5e62b4e4165e055ad5416ef1caece9cd9f17e7a69856bbf3e6e5d1116d9439f98adebb04692eafdf31fdcb3b8bbce251a4e73d74ff87b3a4eda97e50f7eb87bb615bdae2d777fb97eb5bbc56d7ac5b753961195e5e5fc44f30756257f667300e82d397a293a4a5aa8b2d9c54e5a85623f9e63dfff6d06e91a74cbfb8aec56b64722b1df3bb6d977ce09976a955511849745e1f))
(br 102
(pk 6 26 0x778bff4542721ddde2eee4b8553569968308f7c115a9f5ac65fcd06db5ab87c8b42e15b963fbad76b6d1ab5ac6bc7d1bceb9c252ad7554088dfe2f)
(br 115
(pk 9 33 0x8c8efd2f0bc86e1753708f2e28cee76c0d4cab565eb8a859ea986a4fadcf22e0ae323a7a919442e90ee690bed42483d765c237b18efc2f837238d9af364aa88e432fae46129de3c1302e20c337b5af8a1af92b2e095271c16c84647ad4ddf41c85710921b91b2bde326257a91b89dd9a9cfa3905092f658249100a6e1bc101dae46512f4e9ed02b165bbebca74080e54979348c24d7eaeccc70bcfc0f929e44e4d5288b8e74f61c8bebf5403aa9c32bae83749ae6472179ae4e4b85c2f231cafb1103d3823451205f9753bb48d7ee239113ea0ec4aa8d6c88e17a9d07af5e0464514a215dab13c2374f688a2414fa39551f91cbfbd8d977e595e9509faa347e0922bed606be25668b5c0e1f7a16cc41f1ed4d29b529af5e20b8aa7e382cc91cf646cbce5eccb5238bd4ea141af96afa6b8bec5960b671a3e850e4248627b6592acbb5ef02abcfad935c8eddfc9bd1817ca9b83e1b93cb55e965c4f60a059dd6207d3b9ce840ed508382ed3e90d1b6baa97f5046abcce8b424a2f3)
(br 113
(pk 9 29 0x20813e7c2d22f67d75ff1ece56a67c73e43eff851ec8f8c64addd6ef9e7c2d3130d1af9be8fc8e2d25f78a9b22aca448d1275aba8740be71cea427bfe8c29ffdf5ce2dd71347cdaf059f7b30c7241e936e356ae754bb4e75e7fce8159ff70f616ffe7dae7fcee453d14ea30eabdaea939ad47b5f0284902873ffef60fa3705ce6b92a74e63d7b995d94257757bddd4fab29a48a3dda57b993eb52c95fceb73fc1a33e22e4d7d1a74cfd4bc9e7de2bccf54c8bdbaa34353984f6ad3423ca11835887a0d277a7015f33e916ac0d4ca7213d38c9c346dcae38e3f519f11753d76d7e94cf3b63fbc3fbb47ba9ac5e65381dd465143d8f3d5e7c0e06ac491ea3c8aeff23e69a7cd4547c3513c648bee2288acab49d01ad5beecfedacaea27abdce26b651ab511b569e81d93d070491f316d959f2c81c1247993c8a0bf20f55a640fb5c0fedc128479e9f799f15f9f73f7b9546db2bed4e73d035ee320923cfc8faadeccddda673058c28d3be36b504925915d5b6c30ad7b07d5f15bb62b4f407af1ece49d5fb8dd8723d3209ee55fbdc102da99fe73dcf6f9ad68c0f9ed6a9d1e87a65e69456affaa347985ffad7b5fbc82c125aeb5732137)
(br 109
(pk 9 37 0x1425b9e7c28f3852e091758ab5ab5f8b53cd1ead0255bc2d5b8aff867b0f57f0bd9f15be94a121ab74c64bb3dc5ce7d46b4d52d58bdc21712ec42fbb456c7ad4db38105c24ad6bffd35d9fecc47ab494cf95a721155a22e72c8942e3767c2902ecd9f16964ea6fe2505d50142eb53e97b56bf65dc4f6d7129e69f23d6a17ab49f7eaa895c704a24fca9e7ab3dba0ae3377a5715f85cfa552d05f2b3b9e6ca46f782ff2b25a9c92a44efcfb2e6b9d3def66b967fdce3d817fd2feccaa1240aff3db64950bf9c23efff2e34ee4ac11206b0413426fe3fc8d4c28cad7c73888f7dfd9947ed697ae127c549127f6cc2fa985a12e767c1c4f849588db34fca9b9fe826513ec9bbcefd708a8605557fee7f915c227e545a170952485e4fd297e4f9777198d0277a4bba554a207739588a23cbcdb8d85f77f531cbfb27c7b55af85f1a17eee3dffb840e38d1a8a5b85f62e3db117a4db31ea4b0961ed46de5de8f5bd3f6b1cf9c7fe70ba6a8bb2e92ff14235f120d42ee10a3dd654f81cf6123934b94968d6d9be66eada3)
(br 120
(pk 8 26 0xb5d313b86b582dfa695689eb59ef4a37d138e4b209a528dec3782c7b434fb945684b3dc44fac9f4d2390de0bf144f9a6b589fc25e2b45e691fd536d9f4f60b12965fa960fe9561d488a070a0915a5e27a69d42f46d5a7a1eda6e517f6245eb5b0cb5be28f68d99269c4f4173f1da3dae4750ac5c5cecf5d91bf8773e8b424d2b50beb5a590531c167b79846f4cf63dfd9e9a44256e167a04f305bf1b6f6250dfd1dda81a4d18a6d4a2f5fc1)
(br 94
(pk 2 1 0x4223)
(br 97
(pk 7 24 0xb2b94e24be116bfc3ff8636215aeb9ff613973e7fed89fa52d536cfbf67d7cd76d71d907678496e719585dfee3c78d8911446d767c421ac23f1c5edb7b2fcdb2f585de129b0bfe2845d9aec7bcfa9d7e67c1c135f6b43d87442230ba330d1a4d)
(br 93
(pk 2 1 0xe669)
(pk 9 31 0x1ce32cf31c1d0948446f98d3045fe7dda320b76679bfc48d3a667cb43c8bf3e1ae0aedce7d56f31cc2392f6caa973a847f58965a70af5cc9c16e897c223eb71111ebce3765783823f1cbfbf552e1714d88fa0891a5a603f96c822c6d62466c8bfa84f2d05f1bfe0ad63362f9d0ac8a23eb718abc440e17c1682ea2d20eb92c2112235dbd8d976636412f7de569de6496092338bfcf66c908f2243e7d5d852d60b0b961efb523653a295fdae1864bdce7ddb1d9e7c445e4b3741ccf9f4963081dd5bbdd884bf120d6bf254bec4822597bbdc3e38ff61495a913b8aeffb4e113c669c57aeefdd5b6ff7b08f9f0496a9d5ee129c8aec14a983bcd86d69de17026bc47c0e4b5b83b2fae10aeecd20ecb648e477de2d09f3b7eb54ac0d180698eff2d7dc2b4fbc2717ef6cb56d9848e79ddce12d5fe0f89e39f72f27771594b2f903b9c5cfde9ffc34a756979592388f9fb18ac51b3bfb75935388a955ee707dc2ff757ea0bdefc73fb85c29bbb9c162247ef0c77ecbf8dfdb66ef795f6bb6b85f0591c4f11bd85847649edb1fd1b0588adbe2bf039ec0f8753605ff11488f1d14c9de6c9679c483e8ecebba888f32a24615fb7703e0e6977c0d19e69f))))))))))
(br 143
(br 125
(br 116
(pk 8 24 0x3fdd7fde665da7de092bb19595ce2b4a9fe0e74b4d2c09d39dc5a5fc58f8e1ac8c5491a559c950e824733a1d60d54ee670387e8a4b5954e12ed36e55ce9d5d94e561fa9de6d32f19382e703a5464569daf1ff970f029bae757838add4a74986354af24c962b0538a8ea0da6cf1cacbc92049cbf7b8e5c5c67fb738af0732e180ef301e9caadddc30ec88f89d62dd717398e39499dfda24caffc77a0b77ae4a831afd701dfea74abcd6103fbdce75992dcb7836b4b50b3b6ec21751f76d6241eb59316bfcac47786b17f9e3c79c84e3eed89eeb1c8d997f3488f8c227d6a23b2b92c51813e7fa5e15a55059e0b11a93abfcf34d37)
(pk 9 31 0x15241d7698c8f56ef9aca27dbb8b4dde04861866f3a4ebbd2ded69655fdfe1e209f85c125dee3ebf713249326b5b917f417c107b2e32bf47b8f51895225c66d9f8e53b8938167eb98624f773fd4482242b58e987e8615bfd8b4413fea1fdbb9479a545c3fbb2efe7542b4a87c4fd79aebb2dcdc86451e91dbb9aeb73920d29052e1ff6be6af104fffc6241120f8386e4415bfc3dd465ce75e9c9dd04964ef78502aab8d622f03e54f34d3989535c4a0e5e7d71409de9a15c3ff682f4e798e5621c873ae4b85d2a5132e5e11be9af02b5a5fc443cd79d91048e771525e1f12a4771bbc4f520711b292a0f6bbfdcc190f25489e82f7d9d1de442b39de9d1b83c454e2f768e4aaef40a543e1f8557aa57425277e62f2bdce6efd1c9da12479d945b9454e232fedd2ddcc838f3e3096ec0709554f9c4f30fc3c4e4722b8dd462a909823cd6e2187ba5bb93ee3557cc140ee64167eb))
(br 121
(br 153
(pk 9 29 0x9f393745d391ca96853e0fa367317a77321fc8c55a1b592ebf4780fa15ac164a50f684635712a93f76509da24c6aa19b25cecf6e90dc49f0a2dd43ba8557eb08ba1432ba37c4ddcf02c94c704a1327b60f05796adc4ffdd3750dcf4e3fc4bbaed64d4f5319ebe6d86f5f3b53e64d8c4ff39fe8fe367953257103f77f48f5faab8d6b7f82bb40f2e99dfeaae73964ebc1c8dccd880b54dba8d8ccdde667abc4aa707c728d92eff2a849436e9a29dca2436eec9bfd533b5e66aec51b579249bbd7c31cb5a4f12a538ee3e4d6310beab35b2643a11cad4463f8951e61a0abc5eddd6227ff8624e06b3456271c23ddd554a7e1fc687716a1ee6769e60cb1c61123d3707caa399ba9d9f1b16e6f5f3fc1f5ddb0e28794e4bbcd1dad5063cc4f62231143e313efe7a22eea361cb26ed5a8bd0682b110c3c1f46dbb9feba8d39ed8f32285f41a365ead555ba8d07d1abe178ba2fff7dfc4f218f4dc732c3fe71c4ab113c460f64cbaa197cbfb5521ba4ff3333c29d2f33ff77e3fe39b63b4676e8dd2766c99789c2f83e83326253248c12350bf7706f6ff33e6a1af1e6baaab11e83743afbf63cc8d8c49247b3aad)
(br 159
(pk 8 25 0x24c9dc462e9eccee18fffc135428e6ff6dbdc7f7cc9f10a08d473e7fd2ad7e3f91d5376b2664d3e4525c5a11aa7c66ef6e0d55364dccaae3312ab8ca9fff50482adf9caf9021ecf1e7f9dae31223188152393e29c2e4cf73f4eee757dd45af9b248f23ffde6550681aa086f11974fdbe926f9a9c9ac626340a94e4db9b8e67698abee71ca09e67fab46eeb422b472b082a95eeb582c0f25538c59371954b53bbfc9d3df38c983cffa7594bd925f02a637ecdceccaf9bb399)
(pk 8 27 0xa97e861b3c653b2b2d384a3c8f5117a7247f8a3d568f3b5ae229ce56e4b31a3b1fddae21778a3128b56bb7e8492370461938efa75ad25824a0add765dc797f6f149acc7f323efcef578bbac2cd63958824b56ce6ee3051c30f6e8bceff98b40ff207c6b2607ae9f3092bf4ee4b0161ebf7982199d36cfcea3f4ed881ee62b51b1fbca9c722505ad64baf99f763e92c8dd3a6c2eb13241758a74ba622f798dd823177850d53ffa175babdc6245a3d085cc3f9dc622047f6e3cf7b09356d387e79ff8248cfd255ac79f792c56dd8ad3217df82879ff88d5f063ea809ff5ba593e06992d5b7716abcfd8f03ea974f3468f68ff98bd52724dc4b99264449db715d8dda727c4afa39e7)))
(br 176
(pk 5 23 0x4b8dcf34e17d79621f2aff57cc92c9abf236f3768483522bb15a0bf4a70a568adaae7)
(br 90
(pk 5 20 0x6b8dc56257d751f6bd1b074125c4469dc62451908e1446b51b9984a0f0723e549a27)
(br 115
(br 166
(pk 8 24 0xbf7e8ab22b47d7e7ec7774c99eea603b760e3c23f2cf749bb6a47abe3b2551df44d764d650b06ef6a4966b71ad5e67447990d08d2dd2500b4d91956a9b8b97cd2329e71ecf5a8dfc4ae8af410a3de48e816789d5ee8ebba4f31dc1c9ec4bae4746cf317c328f11129455ecf79ef042397666eddd9711e67fa199191fde779921725578fe508728563e54212242aa179879c4c980ffe2540a28cabd9e1f)
(pk 9 29 0x3252a01c1a91f2a175091fe846124b50f0720e64ff92b0240a8d18acfa0fa66258f42a06a84c90b824abd47c9a26caa381d12faefff20732b1f620cce50c1343cfa31218f51b038be3de4f21d04915d7c2300e432a0e23eb081a2550aa6b2ac435f0cc91f6bc952f3e7fea50b98d6e1c84911023e7b1ebed1b03e6c862f333a36a6e38637a0cf7aaf524a369dc622d03ffc8a4def1f4110f00e5e71fd764d149708f74f60d5aee197f3d83d1cecdf55f2bf0208f5c9a9dd4e22989ed02af993462be5e51be9f9988f5e6bf90bb8850fa1ebf05cf1edae9d1e8bdfe8d0527058ee9b8adab1620f6eaf98cb501cbd0f72568b2ee94eba9ee9c079ba55029f1afc352f2829c9ff5eb283a230dc14370f2f29c461cf916aca0717abcaf8752e1b93991971b357dff6428dad41d25c2ee94e8bc4ef3))
(pk 9 26 0x568bc0e7ed50ce7735c4f268d6e49552de562798ad1ce78737612958665ace4430f126242b63dd993fc96b9a4072f5aa94572a1b7658f1781cdc07e33fc5db8e558bc140a664bc7867ae5deac81094195016395db77aa0aa5588b446ed356249c6bc7a8472cd67ed3b8b4241d725fa4784d5b29fe1990db9fa13e4dfeb731992a50b9b8ad5d829144f9e268ab481235fb1d678b75c1d35d1b7492c1d17ad6e2a940af6e6e64c47bb8d7716a82ecd4fb6dd9e6788e3667ead7e67859da7207dad1e769dbb69a24d024c34497d614f8175cd7aae3fe0e6dbfcac0ff9301c8d04fa498477d999e6cf72ac4c90baec57c7461bbbd6a7793a5437799fe2fa101e74270dc1ce47ff785218979c3f85b83ff87304274ddb589dacd7c95944558a18ad71b92bf1fcfab5d52c73c334105bb5462f40ba8b5d9ac48bba1350fbdc4f611dd85ebbe764a0b86e5238b49371797b92e395ac2e7d7259e435577ac448f67793928f6b1792b5da422b0464e812b5d4572a1f))))))
(br 115
(br 175
(br 106
(br 105
(pk 8 23 0x5ed3358b88ad2a32070975a8f1447a7258cd8321726477fa757130a08ef0b478fecd60acf117d11dda9cc1537d60fe1464728f3aac6540a66cf07f62b390d547dd651476b107e1813366326cc250c686b2b7c0ad4d5838147b0b50a08c2b117b1e4aefd2111ebe01ed47d730ee8d618613e8491f73c6f29ee28218c781c148c092dd2348dae0730dfe7662b199b207472f18e191cf2aa5059e316585b364d6fe649651111895faa164d4f1c8ca3dda7d4152bbc0e1777)
(pk 9 26 0x8b9227b2df37e8e50552aa32dcc868d96f16f5c3d90a38b6472f0d939d54177b2c8e5307f7b30c7d832a7462433630ccfa4a30a3553476b17ebb5b25eb5685472558f0cfa91f04e2116cdbf88e561f4263e54336ea19ae054d02eaad8158e047d2db56393bd7aa98feb281f3c3db5c5dc973975a3098cefec9ba8b55f39aa4fa0aeb12f2ab28bcc84f3af2e23b94d7eb41eccb7c37a5bff78ffa71ead5c4f64364c152a6453e5e34ecfe65b91ccc950cf5e047665e442fddc322f106f6cba349e2471aa820a7d2986625e548f824aa083b3c15348c3e88c31a9417eca9d7546614c86a705bc51ca85967ecfa14718965fd93ae689073c334732eaab619f98158c7e90d6beb70c563217a9c16d931bfce272a36ee5ac166364caa5e1dc2f954f4e6af94c2f4738ba2141caa97ada0838faaa05f78cc8e82f996bfd53d9e457f))
(br 121
(pk 9 33 0x1048d54d5bb45b16fb313d4945172a169777cc720926c9f354a547f5f8e51e3572a395fd89539eed0490c7bc51d3ff9b9ec12a2822ee4764c8d535a85ee6ed71bfd7e55ef356ff8d12e828fa70b74e7376b8ac565e49ab3d14eb6d93b5ec6c851473b9ecc63d6ac9ca771ac73c7d4a849255047acf8b2a4c92a72589b282309dffe539ea3b179ecdf5c558328db2328b4a24305415ad07cf65fc8246d89448c6b9c99071b2d5824a3d655fa772d6080fda1924ed731b748e7d6ac651f2a3572bd413de2dcb00e463925f5a9b211b9bb40972bb5c623d70a471cd365a6acd96396a6e0f91aa56ac46b2a3c8e2d0517ba68cff01d072c148e3720c8cfd737b23d07aa04cc01c48b48e0b960533196ebe6235540a2e7433550ab42d9d735e546458a844abf7ead6bff51c84f0240c78144e3d09cbcdd059f5f)
(br 116
(pk 9 39 0x658e5edf644f678c407ddcfa9a236617dcbae32ad69a4970b8897f074cb5a9691fd4b56e83eed64dff025129cf67d4a88ba8b4a25ae589e8f472bfd21c990f69df2dd5d155117683e7f93c650bb95024716ba44864e9eb1b33ea47b29824cb7b5945aaaf9a364d2384b67fe1dcff5d9d70856a12e903b1b5ad9b23460cafa7767a3c3b912d5da10bdc0939559f62029888b786b553d8c74d0b8a6222f41c8c1841f7ecebba843fe67d4abe39f1c1611f188bf6a6596b4e332693c63a38318e60a9444176a4e1969478309088c1d7b07cf1ec4dc0c29b3734d38ad2a4aecb9c51c31e9d1b1883a4ae22e55ac8e0ea98ca27b7714c5aaa6b847c534a98938872bd3211f262782c6f1e26d889bd24dd7d071a37727751689ef9848cc2e071114c3eeba3ce847d73a8dcd7ff365063291cf69d270dc6af5d6a0ebb49c1f072158d3af48331a23838248acf6ea5308d34bc4aeb953c3177055947265cee4ad89aec735ea997d26ba885c09cb221891c9a9d1197839d76acc72888bf5da2f075cae9075b)
(pk 8 25 0x548a923416ed5388535d0505ae5dd53193bed6073763c7ae26cc684e27fcff357533a6b9c8ffd71e83e661848952d7b1028e4dc0ff50ddec53f5c868f2a84f2a6ca3c977f86b28ad9052a8e4a9914c4709f5e346acbd233dbaa3d344a990528a3c47ee9457eb54ac137063ae9d7f9c92a72465feb64ac7d88ddea8492aac4885b16c8f5ca79392f9ed6b4bf8a6371b2141d26838d91bb9b92edd0de3f5c45cae4aaba425d4ccbc393df4e39392d93b39571114781cf6b119f680c42ad51da3cdc5a5e1aa0c550719d767a0b8cf75f061b65041fffcb))))
(br 159
(br 153
(pk 8 29 0x6e9ae22c15098e6ba39cc7a22a5168a145238780fa33f1af420fe8514c911ed28e740eb74287e32436e936aff93a3511c0ea099232a1399ba1514e3fd6a56ac50f68fe0b6efc7e3afc8ebef4a1fd474c91fb6efab724c632dd41d70bd5f633af54124753bfdf32197d8971ffadc96ead6a56adfe63f1c7e4d0f231d6823dd4cc6224323ff934e66e855845a1a946e92f79abe01f42eb749869b074867effc1f57ce6479ff05ecd79dcbf8ffa1478fc8edd3d16a7435cb06ec150d381f57fc970694ab5b74e40a10d19b2a7725fe7ec640d08c0bb505036087b6b03cc25a98e8d07ce63da996fe5e97904a985125a8f4a3ff399da47d66e056ac375e9a48e0ebf4f601daf852f3f6230466ac3c2d4f825ac1a3925)
(br 167
(pk 8 20 0x317cc590161fd68f5ac148cdd396aca77d20bac59120a2493f6d59f5ee395fc1d1fb6ebad93ff1fef650eb9cdd67d4a8b53aeb9617b2daf5fea7f5947ad6dd3ace596a3e0e72ffc867f87439630e416b59cd1f6fe50fb8a15978fb5ce88fe2f6bd388c86dd0a7283a5dc539fc3788d8b78e41251ef73ae55f40b1ece4a1633e8fb4f39a3ceb1bca35ac5f47deebd3716b53add933da3c72f70355feb54e34117a2f0c5fe2f1675d97d6d5d08dd2a75be8f6726bd525)
(br 174
(pk 7 18 0x56fb1d0e852f41607bef0d5f38796828328c465eee904a35b889f78664e4c215ace40f05e30285e82fb53550fe374a9e6afb2d53eb1150bd1a399bbac8a8f55726057fd4c0a4b8feaa5e8357d1c947edc3ccba6c7a54facfa9dcea5f5f375fe0fe32be55ff5ba55ee3f8740f1183a7d6ee694ee8da34e63d979df65111ffb4823df5a8f2ff4aeee34ee78abbd547222a46ff25)
(pk 9 22 0x3ff5d6898c9718b946e4d22a0425ed57caff5af14447d41878c9dd08c248453c73672d613dea7fe7f9897b228c1f961e2f22b2f946cee81e8e4eebd97e9b95f658e537189651bc36317fde9729cfdbf0ae79a9247f7189acc5341bbfd35024b83ed9768d4a7a4920535b8c07ccaefa71fb097707fb22831a8249f4ffcb25cc6e329c63537ec419785e6e53ce95f8210e59cd547e1d2d6e196b1bc2b8c4e65598cfd3f9194921fd35928c5bd6547725ba55197d67a1b9795674ff2cafd878fc6a35dfb7faa6dd311fec940f164dd05960f8fdba9d17a6b3bcc6a996a3165b6416e917d18ff65935b678c4d63f7ae4d529189d724f31169eb72f1e88502638fc3faaafa8cc6cb0ed08502fa3085344ddd29de6afa0846b55f7a632691d3beb946d72fe3d39a772c1ad51fbb3d7ef12b2d492e3e3e64ac2a9aa84879d97c0f78e9acf311ac20878f8d50479b1b757e6e5b9466e25e04a7730fffab096b22ffb1773be84ff318dcbca125556c852f5ab750368f853b65debf7b86efa8276928d9a1376053b8f61d118503472aa8695))))
(br 163
(pk 9 27 0x7688f21399bb47d62bf409b81e3723cbe54953f1af1e534ee1ce54492e172a6b5ac4b76e947c1edd5b9192f8150b80f4e17d7c4738993723768bd7e4716a953a0498da55d27163b1a305d4fd1007c78b54bfe37a379962e6478bfdc62b21b92b1ea7430bdaeb6a13fd4edd0b964ddea7d03d813716a74b1f25add1d73a20d713203a8eca1b8ca3d02b1432d6229928dda2d5943525c2e0e248f3eca8b1a39dc075b01cb6a5196e9449495519ae95f23d169a59774ad5075f394580e08f5ca643753d8610f6e8bc6e83c5963e4a171e52d68f03e95d4fa597742f7307c941783b5d6ce4d388d0770c5c47bebcc2323de61d23c1dafd50d72f11b2f373bded165391eeb88944553864dcf623128bcc6ef0f23c8f1ba2dd6915a9afdd10eeb50bea783ea12dbcc7443ebf045ad54fa4be63ad5e55f585de1237197692a0a8d9adfe8b3cc7259a9)
(br 171
(br 98
(pk 8 28 0x4a80ee228d1a647ebd0bdf5faea5bb12c73c09075a8ceac8d8b2360fc11291fde4d3d865d6e1b9435595ac314fa77326a2dd2d8957efd71f073e865921964cb420f597f50b60f47c8de201dd5fee29b327d12b3dfad5d88615a9d7467314c48e5127b41a3de45ba33af269b3ef789dd6c2eb82f0b129f56e1a84b3dc4142489ab117babad86594e34a18a54b209250ecc6954eb70f6867456e24e32a78e4f2afac2f2d388493adf4c9e39ec298953d639e72ff8953181051925298b7536c98fee89ed4f82091c77d9f563afd417baebad91a953f16fe6f217a6825d6fbfa6d1a18e27941adbd40a9cfaf996dd43ba9e4d618bd3ef78780ecf3bf748832195facb6fd53c4e8d955f61a85d7ecf11a9)
(pk 8 24 0x2f95a52703a0e0a8f679cc2f6cb741f257785ef329489d60ebd8e3af9e85e2b8bd393ad184f8d0bec4dd57c0e7b320f1d4c407abf06a3e0a8f3e84eb66baf4f6cf251358609512776bc68d9a93bc7b0c21e24d928e09531a7d57ff4a76b8c424124a22704adaa45b6cc76188b4644bba5194e728fb118e278c5e61e74e4604190d427c984f9dc9ae5142a3419907398b73a28fa2072f0482b6432608cbe827324fee96ffc75c2fa5168a105718250f0cc92d7ca72ad9cde49a3ef78248885ed90f274d91b25e0fa8c353e88d884fe796e3c7e183a240ed2a745e35285b2dd386fa52834860843d4e6ca76c4a15b1f5920c5ec5e5af314eefe482d9e7984479938a65dd610356b7b8e4656225a9ff))
(br 167
(br 153
(pk 9 27 0x41ff1cf15ad1aa3e3fa3c46a9846c94e92ee3039ffa13249771679e7569d25f0e56c2382b3ae1cb0c3941169a53a22d19dfccb71a9497ccb393bf89d3e245935c3945195e854f52b2d657cdbb9ae4552adc730429c6831e19427211b2d468a1eeacefee5124128fffc905c7ac3c638a6cb13dad38ca9ff8f9a68ad6b5af2b29453e0f0b2f05ffe1c890dd0b6ac3e081eb62dc3d0aba56a8d9a45a9d3247beb41cb795fc2f685cca513e0f1ca87adc49b135695325f313b89c49678e1eaf74efee302a70f8f9aec951f528c6c33a25ffe17d948209e4639592ee17857219ecdd3913de4d98c9b5a6b8e6c42eee74e518c7431e9cd1b03b97a8c2f8d9cc924a122ad51a46377f1fc8a539510e4d68213d0f58e121bd1b30c82f65139e581e3d51ad48db59cd53e264cff71b77ed626e4120bd92e7352a75e4a25adfe390f0e58e1cbf605835624a09118dd6a17939dfc7a9d129cde43a04a15dd10b678fe8f835f)
(pk 9 27 0xff0570465e635b96c8feaef0298c165847e04e89c8e8a8473055357d9606a5e9c39a782bf0c648917aa9f158bdcb17109211e970c4a62765a045a1217d4f82c9993393eacae1eaf5cb50351b52961ef2df56e8aa40599f4607d3c5842e85960fb755f54cf611adea6dfe5ac6cbe0b863ddac2367b86a32ac5e1bc7f57d52140b678854f476b588df45ef11f45eb72cc7d39ba0f37684d24bef739986124b50bc0d0f57d6b31d1e0fbdcf63d02a50f0d52720d5ded581aa99939308ec4dc50eac723be85533771588fe8f25397ac977d2d847d47448cc42debf66272185e8a11dad03d7f0462ba356b486272297f7316774232ee75929860bde48cb60375d62f7a923604a338752dd2d89d43ab28dd6f60b1a387615c5dc1d6adee4b91dd4aca944bdb8d753d4a46fa119389142a3d75a84b751a72cb3c896be03e689ed6508e8c81af8bb947f31f50c1648def260bfe4a3271ec491a57cf5e41241507de2476258b74bc233ead59612a17304662ae6a3294bea45487d3c3ea8f956a5a9622f1ead41eb2325f5ab57d8c22b1d1f377ea46d4b2d4fd73795))
(pk 7 22 0x1d7aecf30ffc62386fa45165116baa945b4f90d651191e178ffd78fa729cfa447fad89088b89f8b52a6c8614e46afeac2e0ee7c104d6b8bde74ea9ad66cac426a43fd7111575350c17172b8490dda8b0ba94820b9788ac596a507adbdd7e73fd0c7fe2327c2efd529b2140916bcc976ac4f75a77f64c79a7ca3fd54c445e175886ab2a9c1c8f76b564a03849))))))
(br 159
(br 137
(pk 9 33 0x8dbacfd88dd1a7773894a31eabd03d63d9fe43da75232dc56961092c9e65cd87fba8d1b67bff1e9b9fe64bccea9a75abc7f23847479f3fd9f2597add5774d935b6252383c46e63dfa9c96eeb2d8f3acbcb0c10ac9316d5197fe2b19fcbeaaa1f0afff65bd98847f5add93158f4932a8798da7fe1f96eaa5bf1b264998dd13adacef83d64651ca8467b3134dc796078fd537ba04947b118f493698c5056a2f0798cdccba134e9f5caad7519466ea7076be20cafcb731cb5dc682092475288caf9fa183d2bcb3fe7ebd8974735e04ef2308c56e75b8f4fc627fb990d5f8f5a83ea717961822555a3e67cdddea4950dbba264d260b7298dc6e71ee9c1ed26b28d4f9fecf82cefe3107dcbab32df4e63f68d5f63172d28f4cf8912893751eb770d5c66488dae1e3c7a32f29609969707bd765dd925803b3f6e37d96ee65f546a0ad697f05ef6cbcf9afce752520b770f04c0f596e6bf5430fbae7baa1b83c467b552d3aebe64d736cdae7e431289ea11eabe828335ea8b4a99ed688b44f1eec25fa2e59542baf8d440958933e41d1b4ce62f414091dbbb955f26b11aad79ae97073ac5e7b6ac13465adf4b5c2abf51f1faa9e6fd9d)
(br 121
(br 153
(pk 9 32 0x40bf6e341e7caff9a36b5519aba497dfce6e7766512befc5bfe8d14b5e3d0f2581e2b4f6843f1a8f6db5d4e94ec9b8c5af318c9f3fd74e62793586a8a57d7cfd0f6634ee8dd78fcaf8767ec4923df1f22b2eecc968551a32dbffcb0f57e7b4ea0496e3e4d6648f746230490d4dc6d88eab2650993ff35829fe37ddcabc6e736d35955b21a92f613b416659e92ebf5acc65b8f5caa2279fe125061a8941a1da47dce3ddb9647f4794ae63b5ef95dd9b94647aa146ff87a52db9f95e56c76d58ade36ee4eae8f6cd6b71fc087b399756a2fff1ea04125bb86ae53720964154e4f8dc35bf2774d75308db67f9f3119b37ea76d9954c269a326b024f4c6ddc3c57dfbbf9755f2372c397b1ec7a6e5fc11edfe2d1b991b7463dc18f554970686ee350d3c231fb19289a40dff25f185d2e539abe3d2e8466ecb9dc7b25d7)
(br 167
(pk 8 24 0x6eeb71b8b49773a924c61ef70c46efbfa6889eb29cf26ecd3b88f0f569cec708c6e637386aa7cf9d12b46ee77b2ac68adcb228311187bdc3554ca28d67dce45e3738941f46d6a6492fdcefea34119635a5169ee6e12f7a34e306a6f9f1ce6eefa128c8cb55d196973a36cf3f57fc12d53d848f6ad6ee3171916be0b3764dfdd9f77f024a6b4eeb5a84b7ef13fc61ef6c03b0dd6bbb96bd13bd6b233be084651f5aa415d0bde39f5975d908dec72a981a1eaf9e39c6f7960bc8cf67792ecb3dc11ef8c940f8dd7)
(pk 9 24 0x3dc476e5beb8256eff665be9aec98d5653ad535c3c37568d5eb8fc3fff3b3cb7393eea56894253ef78adf72ca6e15f3dcdc9f2cbead67b271c4a1eca4c2b5ca0f3d973d4cdb3314ab8f770ddec7293ffe27ebcabbb9f152fedc63125dce47c648c9bf11df41649aca3278c232d156d5928466e1fbaa71ffab47eb2557dc2fef56a9bdd2e6adc66ac46e3e64be8e43d11df8adaf8e50faa38cefe4f91f2c971ba5557dcd755cf95379f0c4846327fc5bd7d70cdb372111f3fcb47d73255459626c8dcf065aebc77f252fdefc6836f1e7507b2c6e9ac6495471ffc937d3a9889f1a9cd3603c94f63907d3a5d1ba3b5fa6ebd4e6325c9d75b72bce6fbfa6892e637ccb49ae045bffd29af6ee496fdfce71c8ee19c3387aec617c0aca39cc66e2323a6b06e2557eb8433bbb3289af6e81c98c9b774eb183dfb18dcf4a5d35ca126b1358d55fce47118249f56b40b86252b448afe78f13ba6b093136dae4099ac4624e38c4fdaca4d6f69d2e8fc1eafa9794d7094e8c41eb711935f187991f4eb5dbb97b2af83d463faa7f92cfa81365b6472b5ccc98f76e7ec4a9d6d8c4e6a557f8cfa7edc94345ce3d96d98cae49adc8aef57b8fa94484a9acad0797565cb3bcfa7b4b85)))
(pk 9 33 0x2fc6ea3ef9ad506bc4aa31057efd399fb375093e1ba0f24cfd381e4bde568a3ea56a9fdc49bd8ef323151f4da68d28a349850ad328a5b83801cddb62d74b2f460f0759adc62b2e8f4879f3f4088c4186a18e65276e3d11f72b86134a7bf1a36092471ee10d3cfd91dab7b52935daef5697e5bbd8388247498940fd22d285075c4986b1b91c86d7ea0506a7a7e294484b6ee4bad78935b8dc47cb7069ab5687d0bde39df81f744407993bcad1fdcdc6e57bafdafd983d32d77e9f4b70a4353ccffba085691dcea776bf526e31fb5641a988abc0ef69bdb0ad498f7eeef38f5c72bf03f925fb6e088893b727e3c24fdcf7b772479ead057e07078675d4a227bd33bc65b6e181a1eccfbd18720af79dcb327fc192b54b9607055a83c4a7b40d7ca3039780f54323d8f76eeab51eccad113df31b7fe27a0f4cb7195694bcae32bb9ec6a5bca92e052e89e7f897cdcaf73f3fd14579f32e8caf2d1925eaa1f)))
(br 163
(br 103
(pk 9 39 0xf7fdc35485e460f9e61ca8872baaf53904a92f37769555ab64b0915ae3883218c342aff2a6adbf7bbbd1eaf118f437f145ae91ce996a828a87a3930d7e9df2e0c2ad5d2bcad4b907aeb6590dd6b52e2c71c491ca2db17b939f35c6e4278e5379191fe2b46f9f1b32ff5c372127c839a210a896b972d4e4372d0d2f99bedad91be9090e5ee53388f7b4a5b418b5fe4f95ab288ddea4974bcb9d4e643f4b3dcdbaa11d2bfd971f92624f5dbb85de4961216f94dc537497d185b2f0ca9f3e71479bbc9c721b9d2a172ea291632f6236eb5af9f0ba68926590927db6bf554ee472294496f229b922f197316f167b3993e2519af88bff3a45aff6b92cb247cf916f31efc848cfadafcb24fbcb98b66eafb6c8a5117b92326214c2f8773f66192d4ef99c76b9745ea78f462433985d555f0f07b2b631768866e592d575e4967b9d)
(br 161
(pk 0 0 0x0)
(br 90
(pk 5 12 0x4de996d7e47f90797479d483ee48c8bc8b7b)
(br 124
(pk 5 11 0x2dafdd225e99deba8333e7a45a18a6127b79)
(br 87
(pk 7 21 0xfa1b91f5dfe37d312a74d7f2238b0f6be5d22dec8a2c75c3c51a368b8f7bbca85c62d28ffcfc8b1fa19b623498d311a766f51b778f54a077fa0990b29f12b863d4d92ee78f0494aabd553a43038c5fe8329f245ea9)
(pk 9 32 0x4d85c8d7395df3f1e69d098c7e79b2e555d22b6ca1b525aa4a22f724a373a840e4b7b9d1b4ee836de7d04b29745fa657d52285e9b9f95296b601c4717d217b4c948603896be55738fc6e931443c12abc46370707b92a9298a18b518dfc9e6745b325fa8d55ba7ec1cb2a78b5d91496068bc4a55230780e6e4324c3d5183c075fbc55483d6525ac2a73eaeea99f2068c966ee1e4f204b47fd54580e4f22975773b8fc4a549bad8faaaa14112bb4ba370b754ff922f54f76b6dc91794e5d3de9027add18f41e37510fc1a8392c5e0f4e8946e06aca5116926e490f94458b79f22e9df4278f4b45dc62e75089425a90dd0fdc08b479f33f04c6e4df8fc5bb72dd65ee2528a9ee74e974e1d4aa9ce62b50dc3c8b433b53e45f4f785a168dc8e216d8bc93129463fc8fa08df5ce8b17d18c4072d1290ca60785922ac5fe6ef28d118bd9772a0c0eb2b9d5ea7a33228d049346c7ea9729a40d28cc9bd7f5c413180f5f2296986394e8bc8f14e8c93197b))))))
(br 103
(br 167
(br 171
(pk 7 26 0x1047fab48df7ad60b3136fffac23278adf98b41d16116f5c091fe4f746bec4077ca28f5d2cebb716cad4abbd262b45689f6dca735487ccfb0cef9d1ec3156b5c967306246395394e967b4d1377d7349cc5a5e2b446c36adf304761cf82675fe1e42a7fc79cd9fe2902cf8e6be33e8f2f5c6cf6dbfc7257c5feb3ad5ab5bbd3aa7b566183e4a51)
(pk 9 29 0x1769ccfa9d5aa35baa43f9c9456553dae4fb88b71e89cc9a1e7c37326adf7117c99f1267f5d4f2a09267d6ed7824aa9f9dc6a14f8592e95a754d6b33d65521250a5495622de94fe52e4c251b8775ad02ff391afde77e7d3594e179b9e9ae391fd6167a044bee1b88dde8db5dfe81ddca52c8c91e9cdef89de1243f88d87f3d95a507cbb7b72ba3b71f277c9935bfd5a15af6cf8f706ca4a94e56a7d6fe4820f78a079bb6cf62f585651c95b1e0b343dea71eb26394fbd059ec5fce6bf1f59c54f39b3ecbacaa77cc8ad5b5c1e7f8e7eea70f42499f6bf789ff99eeba5b87e58bf9792aaf43b7488d4ecb95b4667e0812727cd46659b9fb2cabe556553c959d03183f9acaef26ba7a571ad8af119e38d746db3bc3d613983e3f9f4a3a530cd727d049ad4ec9add0211b9f5b894a7209f208c6ee76bd1978433a34de3ca986cb9cd06cf758f4faa979f703e6b9ca8dec53f79860f8fe2f1ca75c7fdc653))
(br 125
(pk 8 27 0xcfb8b2e9a37f16d1880ecbf96a35944bc86db3e64aea7168ad46cf305da8c456c0aee7709c95c3a25395ae4dff1e63f1675c1f049295342fbb20497dc28aee8cadead73a4c6b97b6d023f1297f7783e56f59ae7a34b665e4ae4991976233a1f8bd9edb67d2a82ba5abfc9ac325423d70bdb28249bbcf30bd5a517f93445461e2d4bcf7acf0de0923d3ac3d3a3ad46ad4e82eecba72324931527e325e6ad5b9ef3a2b69456e7c46af125191b4ae0587cbb257b5175ef478f9f2308f5c240efb99f50ad5e62b4f47999f27a7174a382b51e84b9d27168dc2ae8a85525ea9e3d15afd50f78249fe56b6479ca9167fe7dd3f3269fe236248278ba707b1be5f0f3ff03ead4d110cb79a6248d918941d1df161611ebb6d3b8ad2f73)
(pk 9 31 0x218243e326622eeaf21ad5ce7444bc86296dd58824a542e27356a347ab4d5b5ea43d39bcd7c13aa6b7ad4167357dae51bb317256fe815a25a30d156ccbfb5fb95c7df644b2d3cc2e57c11f84ec928da6513ce3c47ab6ec2deead435e4b52afdca7ceedc97d932506d695e1771f0d4d2a9325879f10c7a5787c4ed75ace4c105a54e62ca915f179f0fde6afaec12505b6499128cbc8f2107bcc7a5e83eb5894164b7faa4463569f5fbf553de9dccf7783f051b1ec1f463f2fe2d623cf9c1252a11badf1612bda56ec234134b2eb521aec1252a799cf5c2044a37fa783f9e275ad1b1eeec01dbec8f3ff42ad7049414aed873123d162ad275ad2b5f2082e237f86a21bf51b4eeb705d7ad621afed639e578ffc51bfbdc8307ac47f5844ae6bb4ae7c7fa08f662e3cbadfc5fe7e0d3b8268c0791b2673db28ec5ce4112d7caf0953ef7a5f8f5027215f12b111b2657dcf868d8733b9ef41316ad0610f6dbbd8667ac5fe1612ac6ec2f54ed75190abba36f38f254314783e77a8d8fd6aa55684f049641cee47ad746195d4a47c16eebbcf947ae12f191b3ccad2eba7fc1287a8cad4760b50a941f230492feb15aeb57d5edb15b46817fb5c1e0ee5e7587d6b1fb64439d)))
(br 125
(pk 7 20 0x4abbd6f4e6d371fb94f77f38154eeb5bbbea8124f40b9f0dd3a3b20bcdce6251ea893bbae084d7de971ffd60e2a7bc4e83758c4723082c4a829dc9f69a8f2c9d5d0bd021e13f3aa3778df56e9)
(pk 9 33 0x1464abbd3e7fa88b58b5a339325972ae33fc1c3777c17294ce8d39c31cd486e4e06fde530abb25c95af3e80f6bf568367a8c8241af7b7282e595ea203835ee2f791180e8a5d07aef3e2bdfe0af6bb5a9267301ebea91792aa87b83349f56b46ca3db1782499f5af78f7e4e78d23d26732d604aa9f6d612f6955386b0b0f39c287703e3d1b1ed97ef01c9f8d2a8bfad3bed42ff2386a12f43c0d476ef46c572c3521c70494eaade9fb4d92b9f1fb4572954281453208ae4fbcaefbc5b462559fa3513bfa48c06a0ba2b58249cabe259f47bdb0ae6946ad4e7961c8f6161ddb68f1efbc9316ad6a95a9cca713f556f5629573aec7be28f0528bcaa43c7baf929b60591ae8724516abef1552b53884f121e65fd91fde4cb9dc5e9546824974f4146729f3e92e1cd3ac5531fdc5e282a6b67a36bcef0979d2bee4a9ee234f9765ed1efb2b0b3c4ff79c3e5254b3ce4ad94efa767d5212887421451074696e4fbcc101a5e6fd61140eef25f324b22fa3091eaa5b64b6ad4e7d1382c084ad18f506e35d9f552aa539d))))))))))
(br 152
(br 164
(br 121
(pk 9 30 0x1905a733907554ae91f94edf555938cee2de9dbbaaa59d1cb81e05370ae3ed420b7bae81ea2ff026ab2659769696e26bf014deec1b80aabcad47e134e975774f18637ea2c2dd67951be272c190f10d56dc3f9bd36637b80dd2dd95537f28bb315fbb56e7d1faebfc0f19cb033a4644a1332c5d0f32c57538c8fc4ac984c6e1433ee033337d5e4bb95da123704a9c294ec75bd71097925dca1eff0980bdd9623754168c31b51be0acb92e15ddace05a76ad464deee3733d0c8e463ff7d8c13d57672ca8b7aa7442abdf640a05af5bd3aec2b92e2842e54e2cf3ec59f732578caa84bddd5e384dfecb5d03d6b585cacb1ea9e317e9b5dabf2debc12eefeb092cfa63fb25fd3c280b93f72e91ccc333f062aaa7199748c7e70ccf0b0f5d8189b056ef54fd331906c7fd2046efe159e5591cc55ab168df457b92dc45a024d8981fe40f432bfa9556ccfff3940dd2cb1f89c975c3d33dd6a956a5769444b818365d4e8b54655278b)
(br 161
(pk 7 27 0x28919e7fcab5292eb08fc8aa72d87d3b61bbe5b1f851392c3c0f0ae7a5bb240faa069daaf1a8ab5d1975f427387b5e57dbfb9541ef7468deec048bd34e8b2e58dcfa1732f3c4f0984f125d7546bc92ebb04c34b2659fbde1c375509006bc67463c8dd76f70153829650e8d2b)
(br 116
(br 181
(pk 8 23 0x18dae008c69ca7324d01f4e4faef84cedd64c2bb9c446bf6fe8d76e9564f84c261a0f71aa0797fd27ec37a20de372adce434571efe10b6f44bf3ec1d0b0aa9f3227f6ccab5e4aeecde4afbf1b42bffd86e4ff0ccbb891017c52c768d417fa76aab2496f1bd39c5aedd1f8dd76df57b2d36d61f89623eb804dda62986eb6c9bc9af4ecb33934fd23ef6b6f848369d11a07662a8765586f0aed326803ee3edf97e7e0b1918abd96660917)
(pk 9 31 0x1bc388a55daa525cdf0f1588cbfa735c6f5e330dc5b09ff51f25de4c897110137dc50176b115292eaf38a3f0af1a08e546e3326ffd9c2d43b884b766f35d37dd8af35ec22d5de9fea20152fb9bec607e5ba453e719ccc0f4d2773fd2fb401528574de6d19914530a7eecb0585dce63a70456cd78733b7cc633bf0cf5e3395fd1fa659b8c916e8ac9adf199fb5ebb3ec1bbe9fb5ebf2891576cb09869ee8718cfde444f25e92cca1a299af963df5d6c77ab2f3889daab75a0de642db769aedca71e1c3943c90cc340ee5813a170d1b72b4c1b5b14ce287670c5be1c5bc42e562b7fbcd8b732666fadcfa630b82cb6bd3738a1a33bf0cc5b08c3a94c7cee89cf6b05bb57eb7437f4b79516c453471334eb20a7d72b73be85dd14defd3195f767e98a547bd22e4b2e2c6b80b770985c4f35d9dd5932590e7e3f61d5e25c4531d49ef2a764cdfd72704f13ce5ade5766afa8fe2c0b438493e4d15c03e1c2c4b64cddc9f5d4a29947e6d16dda112ccd5))
(br 171
(pk 9 20 0xd70b62c9d45f3b26ea7f87ea14b0ba2ce66bf505dfed75d7288818a604f39ba4e9b11010ad6ee2af0f77cb52984b39ae3d2e8ca1fa37ce2ced630fad00e6c1b12fa95fa7d12776f8a622120b09c15cf6a6b86c595b8282d612db264b4db98068b3759c0a888a67f9fb68167f622c8fa201250873a26f51f89d5ee114c150f763a246014e84456df6d01b5d6abad375188073a29dd9cbfe1201c68067e5f629fea9cc9d0f9274cf0ccbfb584954e711bf8581817ca4f85a26919cdfe4fbe602d65bab7d70964d9c675bbab84ab00cba12511bfc3a1da9ecba9dba443f5acda25fd16de5c5ae4b0a711cd6d0d73a9d9346975c2d7af12c4a3f052e9ccda8757dd87e4e37c9df337eec7e11125dac844da73f14b1979b12f3dc47113cbe7530a861d80a2470f85d48974764710bd59be5d2fb590f488cae55dbbd0481662f9a7c7973672dc7e6602c6edf6a2b759326b0917eb946d12a6d062790c5acf058feec869993e06023f4c7734daca951189e12530f)
(br 117
(pk 0 0 0x0)
(br 109
(pk 5 18 0xe7cf05807970565df44a3088c7a86895dfede789da25334abf443d332e4e7f9943c4dcb)
(pk 9 35 0xf98dc4f06c61195ac6520fca6caf952bdc5664de2b31aec2efd08d7d3ca7b89ce3422954735f2e273f44a2b1f69609e955b9d1cc27e2250d2d10dd3f4e04a0257ce113182ccc25f88c7b75da5466a52c2254b0ac4abd09684338693e3bda77e9c56ea12ad0d53bf5ce1599ff0ca55cea70b030b29c77d9efd2fe6fa6dccd74df687d33124f8efeb289536632ac9f05bf59e6e1e1316b377e9da6683748dae619e4c47ff13b2c269d67826fd5927dee25a791bb51b41ba44e3d4d93ea5288cb26b09c5e46546d06e94ee274eb2e3bb75e39f56a1207db83a1322ce578dd6c67bf3869c9de71c43d2cdf5391423e2cb1b4866bef92bb265d89ed679eb4135e328fd6d744fdcf05b99ae4a7f99c889612c90659d6e2b7388c24862538e718e8cf9606dbe737e89597bb89d5e6e1ef708c4cb74d0102c4547dbb3219569bdca45138c84b84017f82f3c3d6a9d5d00425094961101191bfbcbfcdc514d38890c76d9d0cecf3786878cecb11ebbdd7f0e0acdca6141744b0e4d16623167fef29b53cbb732dd3e0a86b3d4e5d23be8e7cbaf2bff45a7f998b7c2270935e04530fd3)))))))
(br 158
(br 180
(pk 9 28 0x39c9a8b1baca7d01e029dad4126e9d1ae2602b987b3b4c03f2dfedb4de670a7d09a2da67b5e43a6f5909b616d8fc27e45859c7ea773964e68be30736fa8d9dab5289ebc0d69966be39f521c0c0a33938a6437519c051a33f692c73e592e1dd6595380c39ef9f4972cadcb18702b3a9dd73784e338569ba80ebe738348dbf13694030bfe4871732d17c77204a6f52b561e83d9df3af5b8a36ac5345ad6bc1c0ab951b4c0daf8fcb6eaf2597180c88a3196bd3b6db4d5f19dcc7a272c92de413c6e7952fd3792e4769937d385e8d4a00a765153f91ec3ba9467eafbe6672d9cc620789be8e1cb6bf4684ce651d7c2ef2140a534a9da068b12ed350a76e185c064751a75d6e4ac39a1c0b20446e53b36a840b7d7ea55d64ee2d9c5bea3388d2d785c06595fee88aa1dd5c30185ac048a87a8d3ad3b081a009cff40f39cec2f8afb5c6ca336bf44c16f13b69dadfae906d3ac9217c16f5249cc7f61340ecf7a4a044f5b5ae254be36c0e840a00f77f634d7bf01e01df3ad076e9ff742ea2703406df80d25af851d0bf52c9bc9c4a4f9d6bce4c58da14b7071158d0b91653e728cdafd3fd5)
(br 182
(pk 8 39 0xb50fa1cebee40126ab41bed318c2d365c7f657a547d67185971bc7d878d2d344936c3597f34a85363fabe4bf547d0fab90fed2d46b22a5cd52d6378c256acceb17c5d8352ff6bad37a94efeff38a83a5fd6aa122a569643598e55aa64492cd0ec7f6fbfb1bfa0d54610df3a758598645ae4ce0da94614191247f6aadb1316b0f9d826671f60b85aaad65e2bd6edf0df2a58d284cb2d34def24deb707d5229579c330b9574d4b724a9fc32859578cb104eab1fe8330cd66aac992fabf5ea9a9c450ecab58992171fc2972698beedbf)
(pk 9 33 0x55d702e98c7023f0ae8cffcb0fba12a809ce6e9d84c03d1d7946674dfda35ebd1d1fa74139603eb0d3ab46011bb2c26fd76a776b01746d3769128da63185115adda8155af80222ab765d8fcca2a8151d0150b8f7d5f0b8ad3b2fc574e32847b42664f93863301ca8673298e8ecab4743b828c23f59d463785707da8c6f1173a3b631ce543c19feae4575314ee741ba23339a363dbf09a5433ed57c1ac75548edacfe56b6d5e9db97eadd4a9d83c6ea703d97e49bca63f2bfa80214160b6e58c63d72e5cf7e432d8bc36d7c385c12592b02f18e49151f1896686a3ae57390cb6ed097182c0c27c07727d0b9665e95b767902808135ead178395e76dcb3817b3a85b40d47416a35f82a6f4585c0bc6ea593e95abb5cf58eb2cc6bcd879cd9de54e5582db6d3475c6bb2bc881ae72c85ceb032b6542b63aeb26c0cce2b15b2a0b115791bdb83b1)))
(br 180
(br 163
(br 151
(pk 7 23 0x7f81ece29a5516458ce98f40fdb0a6ba72b873a53d7d47ab3998cdabf128f649f175653b338c4b14b9359e62c73a755177e5fe8176f0c04b12ab7d4e02148be7254250c1285c0d2a8170a2c724314fa90d73a9c06a347)
(br 116
(pk 8 25 0x2369e4da0ef72c4c8ff5d2a0382f3c76a9a1a6d7681c06f8e1fd8d69bc0a7e477fa766e35cfa0e53004db74836be3396ba8654e37e11f56b31e2c23eee70c6a2dd5c70260e73daea802008c8e3f95291c368d13db6e15aba4ed670361e00f8e1b94c335f037076ea3f5ace479558b36bdd62e1d30b5d5eed36ac96a70dec52a07036724de1e8b1b79cafaab62ca07d715e7ded46afdee8ec32bd88fb3cafe6f82e1fa6167a7653b55f924dc709bbcafc2eea1303bdc0da706e14fa8d28ba57e172296dd4021bd3f39bb9e5c2f7d7408042ddf28b8c0e4b85df37573dd95f5458e9bb5ae0a3909945d2076d8b5ceaf755501a035f04836a7a587)
(pk 8 33 0x1e06c3fc8c22331dd2af9156122a0683722d84f43683fcba5b6231eac24d68d0af7010020e8111915611ca363d31da64bff03d1c57cddae9bc0d5b9f87af365168af879cc7253277d52a0fb0eed3988d378487818240f43d7c1b118f5d5db6a438e6746b85e107ab58e52aed0c216b9beb2e3280c3c0f454ec012924f56a0ea36e9afbfcc30981ace36a848aa722a86a955e2502cdfce58c584b0f21abe2c21e024fb86176ac03b5709cf16e51f604af94cb09c917be5248500e740fea189cc068b6726ff35403175b60f0100fa8a603fca1c4a737530c073b03d3eed004ddc376006a8152d4e250185a2655ff17a3ec26257bad6fa22f6863beb396b1673834aa674584d6b391b4148a39b15b)))
(br 165
(pk 8 30 0x19d3bb9739d7543709046b26ece5d46d88bb889d64e4b0dc3f81f90bb739652b49c33d13e7213e0febaa70cc6b90deb5abc7f1c8f5579470e955e4b139655fd5b9cc80fb105abdcebb25c624319ee5dafd5aa34723d6ace66d55d714afd0c9b17d2c80c2e736725dce57dcf5496bbe4839aa1cdc98e0371c59d6271e80cd23926b035ab65a9c4afd3685de4ba2ed5e900dd572cb1ea8f4caa5335cd580c6e649946b6c03afb4dce4b555df08cea33f38409b3a049e5dd504a2a579904cca5573538647eeb371559d4ae77084a9d76064b5b163c25295e0fed1393bcb2d75f1fb7459b12947225f27e9b947c2ce70be95fce33a5c37bb07)
(br 157
(pk 9 38 0x162dd0fecd762c7fe5892a9c0c5a65f972a8ee5c92390c4e298fcb6372e78419b9f704d2e172e5636e6598d4fbe52acadf2219c25c96f9155288b3ce63f7959af806afa1ab2b7c6ffa3866572f98a65b53be96529d970e29ae5bef7529f5fab757dba3f2d88b8428fb161b80c738b1390c5a3f28f845328d6c4bce0a3b12d43de5641b5bf89cfb3b601a59957df3169c75b96c8609dcb2c14da257ea2fac876ad3b21ec2b2b75ce43538a63f758480c737de3116cea76f86e5a5b1173b75c35eed08606d31189ce6e193445cedf43a76e300cd28b7971be6db1ead4cfaf434f9ce8e7034333fad4096a460188646e57391c5aaf110f097855f519164e2694dd7722d9cf0e66ecdf13a9db7cbb7623036ea85fa1245c6973cae97fb6cbecff5b3f095bbc9276f75ad3a448beb2764e0a3233d02bb4ec4adf2f4644098f97596c127e06271e828789b462981657a25030f00cfc876bec4fce9d1e67547763d8722c1f44d3b8f424fc1edf1fe1ebe1f8882bfd492e94ec3f2714d9c07b3bacb6e713d7d5)
(br 196
(pk 0 0 0x0)
(br 167
(br 151
(pk 8 26 0x5ac043965b564552d8444abe4d7a4921ae66b9cdab23375970ee11caff05d7670c446be74803975e6faacee7fbac4824cf7ba875ec40f57c25aee125a1fe616402e36eac5d20ae1d7bb3ad3e02a5bae9c4232a05aecb4e83af15d3e4f2bf96413fedd0b29755c2f717f1308d9c5970d4acb9d93ab59c9e5ca3284c96bbb50bb969f0161e6b89f58b1f2d3af9d6596e9fb728876261ba49fa703)
(pk 9 28 0x6ff9758880eec9f5392fbfc8a9f565420b1f69423678dbcd1acacadf3c73fa359e21a7c358fabf9d7e2947de5a68d6facca327de2a75afc22fe7d071f489e546120743b6f807d64fd284ff0d3d895f3eeac67758debc05f59e9d686eb5a1a735ab3b4d0e8d11184d2d58c70f53c8a8f4ebbb3255ea505ee9623f62cd9256b53d64ff693704916ac0611f258ddb2dc7d4ad3f702c11dd6d8fb5add6d1ac4234aa70183d0b5d2943c0f1eeac4342c7dad6120da9d62e9fc540590ad41ea2abd4a3ee77846770bdc26dd65984f733c3cfeda65ba95ab5ad0e6732d0eb70985f9026c753d6baf9c8b27251d386b3f70798c86b29624633a7c59a3b9ac37586bc0fa570a9c280237ec5d6a9e4545ab27d7557d96d5ba4063de71bea3dd758153e6488cdd8d28dc3db52946eb4a2b733cec390f097c3ce7e3eeb6bb863978ae5748286f1fc2c27c2d7c0580a85cae96984c7f7badfcd5))
(pk 9 25 0x4380e5df857ef787373879dab1170d4a00bcef85e8c2326b742ecfb70f2024d7288c2878bd13ed4e1430dc86a50500f5894e1af077f37e1f9baa2c0f2f40dc63c91144966987986b55d0896dc508fa184784ea2769a45e45a0fa3e2d5763475aba462d9ca8d23f0d0b4d5dad9eddc9f5922dc24a1f99fbe6dd701f8c5182dd69b62cc405f2e97530c62d769a75470e6fb924584be5caeb05cfe1a875f84a0d1b57a6fdac132ead89f3f9bfeeeb405f913c049d38a0f4b3967607544ef7c1a53b2d04fa91c9dd2ac4c4d709bab99471b1671b0c4d432a996271b676a307be6f3be0237c04280121f9ed3b784d757f584ecb1e96b16ed70a7c9d3ad67bf600f91a7e50d0f27784732ffca4eda818ba69b7e2dd5c6cb76b8406ffb2208c0c5dd3b00e9445a6e913929555f234ea06223d2c43d3b0ba9a1405ce09bceb8273a09da84d5d078d223975ea387b9))))))
(br 178
(br 169
(pk 8 24 0x15cc749a5e9860b5fb7c97de285a227d2cb7de281a0d9347f2f4164760bbfa30ac7e5b21a1ed446c6bc6c1d34d18941a5eed87ee5528ac9a4b70d72569791d2b57e14f9f90db179e4ed1d05bc55f85c02065cabe9e52b7fc50362d7e0b399749b1c7f25fe98b3eb9e4b2bed53a75618442946b618e35325a7c2870af2db925a8ca612f4de40cb5519f8e5af2f12f9285eadaa37e8c6eb105eb)
(br 161
(pk 8 30 0x28edc4e9dbe69a2312e8093ee334cac7cc07567fac8bc227e4ed0db62f38aa1d966cd6592d8363f370be511e935e41bd1ee974131bcec037aa3db6e9fc1ea29c946bd28d4f3a2688abdcb8736c6eea132cc7f718ad72cd65e8f44946125d3327604c05fa253617c8d96c8a8e4dab50be731ebf4dcbad34e88e80e5997638bd73ce0987a27ac2d88b3da63dea12f2511cc047e5d28d34675451434e7271e9a796a3678ac015b8b)
(br 163
(pk 8 33 0xb953894063f5506804ce69cec0ec3b2edac457249734920af612aa9c02b46558afbaa116697c16f01a0352f82de86a857f1d946c5486a1cda5b39a863a1b8fc06df553e99da6331314f47621990fceaa298b1a32e8dc04ce14d7315198dd535f81abd0ce5edb23b13529b5423692f97a62a13d31dc5e82f4dc534582b7c868ce42debb6c145e15c0ab249b55347433552cc4d63e285e834a78e973ce3717cdb6f80b4e8b2cd881a457c80213474f54f08a88a805665ea2cce6fad8b3f168ca7b12e684ba3d013a355eea9ec7)
(pk 8 27 0x841eedc39fa8eaae5bef229badc29d338dc8ab165936ceeaa117a75b69d9c363a76844fa2a4bb94aa15f668f5c6b93fcca3cb3987a6e6bd3ce1d3092ab4d3b34e9e0622a0aa1059f43150dd3f467d1eaacba4b947a600f51672c59031cf386e06d8992e56b1eac2f2eb1ba9ecb8b2e455a6c6e00851c82ca7a873c8eec4a12f39c370acb4f9916b9dd5129726770b2ff488a31153ccd7955637e67d384ee5917fc2acbbb62f33870e8d5675ffebb8f9153219a5097550c95cdbe532dcc7e0f56bcb1f9540f4ccb78afd0a051ca74ba437ea95a6737080c5e3fe7330e454ca3cb33324873960613ed30581742cba3e7114b2c90e4bd05b132735fa2d4f1d))))
(br 182
(br 188
(pk 8 30 0xaf5d966ab3b1a4b35fdae5d8d66757c4c456ee1d5a2d65b5c063dea1b724493a27f6068fea19d83ae90be679b71bac55937d52adda1a5d9fdaa606da96bb675bb4e445fd0c548abe2b41dd6a73ec2c838290ead5c80fbe031854e31ced1244ceaa1e2c57636d7a1da2ccee9419cc7f224cd84c73ddaca3facd4e579c98602b546febf034611fdb8a87f62b756eb5381a675faa9191622fd551b828febf07a9c72076314aad2e6ed54cf4f1920f0b)
(br 196
(pk 9 27 0x378799772218972bfa2558fc2feb867dfaf85caf852caabba38fd7e59be8ae719c2760ebd31517ce67d0f17fbe0d332e415f3019f5547f2d81a876f9107d854dedd7388a1c0e5583f8c1bc7200d8e9f531569ec929e3ed7fc9176273a9e757399257e9f55e5620694f9bc87170e78c733f95ee758bca6f239de8034f5c8fb03415662bfd666ad0cebc483dc32ad6e596ad62e911b6c0d7195e3333d29929bcaf170297afc19b6c2e9bdf1564d17d6e179ed052aaf580ece86b4ebc0d3332562e1916d602bb5ba223f70a947f0b89b2c2f76878597276d889d53ee74cf153ad5a39007be21f0f560bc2f72db078a6e701a8be52729e01e9d519c46430bc9db665d7fa427557490d96eb14c30b3f52e43ed65dfe11b467e57559c203396a95a0b5b02ccb87bac653f1b4a7d50795a7d0795)
(br 173
(pk 4 8 0xf532e74c1536aa17c1613)
(br 204
(pk 8 35 0x2941e8696f7dba01d5b4ac9866073945d79f8a9bfad6368ee2bd5ac30ac4ca5f271eac57ab6c4af7d1fc9b43993ce19bced85ab28cc5c0d02f085bafbf059960a12b2b6c0d5285dc2272b50e4b1fc5301a2d7ee7b90fc73ae6bc065687cde33d3d4e32ebc2e3f2da2dd5c6b964c05af14ccd7ee12e4b67d458fe6f297c8ffaf0981a456d89dbe5b1fac4bc1644b958ac851f15b8cb24fd8855c8bc8b52d785c7f53d7e56dd833b69f6bcad1fbcbab6d3792c674da6f034ab1fbcbaacc33e345965729d1af5e1e57f08fe3901a9fac79e49bfc31b5720f53966b715b9dc23eae4e686b0b5617b165b8c51fb108fac9cb72c5cd646de92ac7e07392b7390da358e437b7c16b2babacc30973ad8b9eaad95)
(pk 8 29 0x12a1e5eaed9240a9bfb555aa1ded87f603090092c6fe4d65ea87ad407d0be84cb36b2153f92f98e434e4da17c43dca1a0be2f205fe9bcc54bd08d5faa2dab4e61e50a5f069b42b556392a2639d334e9e0ae3579b601862db1f95d5228499de45e8c35f254bd9636ea878c7eb0c709d59bcab4f1a72a868ff765a92acbed8e4fb034b99b26c75d56ba540eaf15806d765cdfc3c0f6397f0dfc0db532d6a72a78af0f17c1bd97714eb1bfad53b0e8e57aa276b0735e146dba217137759317a9e9d57dd453aa034d9c32a6739998db2dbac6617d37d565b9d620df76174dab56613b0e74d2a0982a17ccef2068deb336facf7a4530d629b34ee4e2a2f0fba787d8501a79034c7d3558ca4542de19aecab2a836fc1c95b5ee353ea60b)))))
(br 184
(br 165
(pk 8 23 0xfea9fb72392aad9569c5b3081e0eeb05ffab9af1b88c6423b1748e4ab671a4f56a63a34532e40c32ba7eb98ceb65c8cce9d67e9db9c676f96ce7c9d55d89996ed22badae8eac57632371183446f4da0df6b072a992352f9db620a3ae123152ba784ceb10e6bce1ed0275fbe75e719ee56e33f18cc55a1538dc7f3e8e4cacbe758ce6437b11c83d1a4711c67b15b19e94075529b2ce1190e6ad16f2e62eec8d7a119d96c6172bfb48e9dbfbc60e4dc8e9150375cc8cc33720cb3b7ced5b57b8ec45b8b21a3)
(br 159
(pk 8 41 0x285fa4d632aee15cc90d40d4769dc7dba40df4233c269369c30b9353b74c374437cb0ff9c3347c9a1c895ac440f26d2afc7f0bd18eb10a77faa332947beed18cfd1fb53a774671f0a2996b35a328383a14e35cedd0e43dd6bc04ebd3a06f583cc31911f1c05fd5f9868ec34af7321a05ebc67fd0b725c9da1770a3a3f0a8628450b38044f53942b277f02aea118786a70ccd18ab06b955fae32974867328d34a35f94c0661d5)
(pk 9 39 0xb9759ca6d1f828ca8572a53385c1bc1bcea139fc357ee9bb21bd10917824fe15cda0bf274354f1596720c83961aae726afd16c61fdc3eda30bc37d383562a0e137b15db2e9dbe8da0c469d8c2e978a2fd7323293406e30e42a2d1d9e69e2ac32179c8a8cea71c82b8cc3194253b6593516e7b92c9cdda6d02f3964d1dad6455da5905df73b8d5358a850e73385b41c37ce5ce65e29b4f4a7a50bafe3a01c64213911b9308eeea973daa523d19c3f1ce6a7b50e4378f4da62a455fea53982a9ebf53aa865da8733a8596a558828e41ebc58a2aed550de3f817c72a83a9d420de72733153191037aed623f9b68de39cc1a5a9741bc6485d6a26b13eddb9c4fdc81fbac6ada2babc070bf6a9d421fd91e7835b3c39ddc341bebdce51d890df1cda6353cbf97aa73151c8bd421efd)))
(br 163
(pk 8 21 0xf8ea1c1bc6380a6dc2870babf553a29a5443c7402a7ad606a98e1633219e702656c778c3eeeba8057256b264373ac5c71645b9d62320ae114c5e0f4381674035e4e804e38b5c80fe40695ed3fc149d630083cc3004ca1bd555ece9b2f5c62886c4ce33ed7eaf1bf86e558ee31b762c868cb1c1bc4262b531ff5eb6aa458bc6f89a771f64517815ff0be55ac47145d1d59b9c319f6e8b9d5ee354ca9d89ef5ff654c15dec9fe9d368772a7d171a1ae7715af64d4a8685cad07b84022d757943a9c13372cb9d2a2fed16657f0d55364529f8dbe321bc6d8e9576ba3)
(br 159
(pk 8 31 0xaf003465595a9d54c29936ea953ae72592bc3fa07a1974436aedba8670a4ba94c94632e54192cc3751948657feb6d7ea54e9772ce3386fd2be95c21731afd534359332d5f8e86f5bef9566d8daabaea78f426373f58d3a5d0dd3b1d0bd615a14fcdf4747e22a34a94c7fdd7a9dc2279b2fb2695ed2e487a612aa5d05078f6bdfadb38683724b25d324147b6b259daabc7cb5aad4e3f3e8fdc9b1b75ce5fa1ae7228fc1eaacb3e9754edb2af8c671faddbb4a319119d2e8e85c636ebb49773f08b7eb3209299574c0156838ce4303)
(pk 9 27 0xb657a947ef2dd0b98dbe188abb5d51caebdb165827c7fa5c962b370f6813b914c7ecbd31da8b53b248bd6495ac5345a9e1a35ef2171c3afaacb31965c7462e7c83cbaeaf14e2a6d6495ada6bf8ea27d79b89719c67a31ea0d5425d98caa72eb6da75e0e17ac61bcb6e37688ae40cb75889dd5dab903ad65b2ce3a52addfeaa59aa67583f84a9dc8a70355cf0054b0ed32949f9d09f4bad9d627e8c02144b889530b9610a76c451ad99ea5cb177ad3ad3af15e57d88610c36e2669e153c7a70e7b4c14dccf1b92ee928c7a8e808c2b114bd1f14379d2ab30c37b54e96e9d5092ea54a8dc5ed8899d6cb1399e2553750533cdca79fdac53a2faf1959cc89b0e5b584ff6137cdb65c89af34c07d4ebdb6ed13c2695caa31744e4d22b2c044521c4f3d3701cfc1bd7f3822d5e5b9c1495cff615d4e5b4f86daf6afa8a790c0edf5cba96c48f6dc7f8dc059fe452d7f180780891eabfd657ca82ac8d28bb5e3d08e7a3a9d178ddc6e7321103935bee74ab8d165cf51f8b85587baa1a5b6e8bbce8baaad)))))))))
(br 158
(br 164
(br 116
(br 139
(pk 7 23 0xa3fea9aeffe722abf13dda13e07f5c46badb4c5b5e7e90357862a6af92af50fdce9f165ce0235fff2c79554344f13cf9525e86a25809614f8295f175659c4dafa15c34a96cbeb705b748abf47ed4ad67b1c7a130cb24b0b81789f49fe739eec7daf02d52af25a96546d9f38ae6e7f9544d760a01256859793)
(br 125
(pk 8 22 0x2bea89915962687b3ed594e563f19f13371354fd99d49cff26e5c9615c58154e4d3b6bc3622aaf38a7eaed50bf55e8dd32741e3b69ebda65e826d33575e9534fb59ffd3ff864ed097ebf94902ff159fa260b25a6caace8d1ff4879b3813fd2919ebc6e25b66a75db26e91843627bf42e149446e9a2cbf51a5a26f285605767ae1e6b81b8b13c9b526bb391a0f28a291aaf126b83c2316122dff03612714262d74938e9b74125c96ff0514b2e373f010a5d4cb80abc0a6e1d)
(pk 9 28 0x888d767af2fcacb7aa74dd9d3963c80aec2e953da4cffe74e893296982dc066f5dbb84bb32fe12c3dd6f1e04718147277cb0983ab5676e9f576e529cacb29bdfee7096581b40f59b80e88a085f5f8ae6cd2297b0024b84c9a667d11710c4dcffcb49955e3b2d067d098afc99605f591de553d25537f5c9a22e715bcb2e0d92c931bce8fcb70cd9d5425c04b737d76eaec0db77e757802d729193d7eb03cf312268dc67d7ecc67268488b8ba57605bcdce2925bcbd97e41012b0aea49dd6528a94fa4fa1aa91179578a41ee24d4990965d30a13dcacbb265a4d8a73eea8b04dda3ff5cc54535e22750b66e57fa68b416cc48cfd689e35d65aa9513d4e14bef66f254a54fc96e71055e53160f016aabd9376a554ee2636eb7c8acb89ebb7392c3a49826578a5554a0a137292c3f4d2a44ba9876a45f483a090f03fc8094e268cef6135ecbb4c9337e2dce0fcb0495be2c9aafd58a7e7339b823e7f9f27)))
(br 125
(pk 9 33 0x29cad0e0d80452fd5d9ae7399a9625966751adf5ad2747e4e1491392f3ff0baeea8e4ce88b38521600aca1d5e79b8be6437291dbae18e69a57b7f2cceaa2dee6b8a091159aecd74938b41afa802aaaf3bd0b66873f6eaeb4862b3483a674db0ccb8d15404fc3f371fa0200eba08946e498ace62d7530cce060a674360373aeb161e8dc3fff521496eea6e0450aab3981997868fb475daecc5a0b5ac1787152e7763100c2740d49481775ab5a9f895808010a798b5ba0b5ad77ae1f89c060b1f653dac43ce32e146ee199c16175ba05dbfa14aee5486aca34f5e7537a0cce1b98a5445975e54bf54ecb02a76bdd534bd0e63705a93379c964d05b2615d388bf494df0b202512f40cdffd12be600984c329d3422d7af09c7f80ba89ec493388b4dcc1779d515e0105d3aa96157f13886da68300c2ba711554b7e5cff65cfcd701fec10f3a955cecb986812387ba412aa7e8307d96953b59c2b95677ac389252220306c7a5138924e0f70daeb2850a69c5394c102912e553b5dc4e6b0aca870b9442d515448954edf16c0806ea56148ae2c814b80aabfa6d4d97f749444f398b49d4b84a56cd26f5c4e26277a9970e6e554580eedd79f)
(br 89
(pk 8 34 0x3fc1e0ea54cc253e81e448286633cdc4abaf4d7e9661e45077cb07471ffccbe23f0994fae39b5ca42bafc5fc13de6843ecc486ea214819d0dc46a4339567335af9f3aa595e4099d4e15ab0747eeae2434a8b7aceb0fbc9ae0943ccd76ed711f926a925b565967cac86bcbf5a695098c576cf99f2b19a0819ba5381bad5e2983fce39f2c15d9c1e95273cb9dfa9509803fd38a7d2a0daed9a01a55c4946f9f399fee2250f06fcf5e0f37d548fcdcbd5098c4afd0ae9d07426036715e6e4d7919c292cece776bba9d99fba442cb8484d2af6790f8ffcb69c18721a14d499f2b8b)
(br 197
(pk 9 34 0x22c18ceabc662d149cc7e0521ff750066efd475378cc5a4b85dd53ace1699ca6297fc9314dce4b1bba939a61f00d170482370dd526bd5ff738b5d49a9d24c979a0c67483a69b07c1673833fc66e233abc56175b895c50d5da2dce037bae59aa3724dec7faec4f546e825127d5e2106d9a7307cf70e579a6a21cea4289cf8c396f735d4e3a67b3a4b333110dde6cba2ffc034b19e0f2c3b8ce956766b0d5f327c6753d29b8fd97145e652d51f52c52451cc07ae1fa4c37b28ac552d42a8fa082c84ff39a884a7e6ba196b8eccc1f544dc370bbb4cd5e29df05e1c4d98e5fc866fce7fa05050eaa3f579688a7d26a6d0555eccb9efa8954525c18fafd55258cd5ed7751fb4c1b65c4b839d21d977386e0682ea30a6dbb8fcbd7e8c471ecc454e498c2cbb9ca73375afcb0cc366cf9a0f75eed0ddd9a1aed1eb9b34e3bf50456ceea53138782514c96b0992152ab285c44fffd3e8b5ae297513a2c0b5429964ac7e96c0806ea9f20d39c473c3853732d2f9f3a9fe9d29e1a1eb9ba83e8206d719dec374097f43b2cd0547c5a0ae76ac9d8bafeb)
(br 80
(pk 8 24 0xeb7f86d0b0aea1a70ddf5d1b46ff81e29fad9de42c1f4eb4c29d64ebaffc0a956a55dbab4ea801f945c341f69a759f554f80f0b67c2343be4599de4ffaa4e6713bc81573d3836d307c67ff3d81ecfe5ba8333dcd80d76055d7accfc5dac27399b5d69cbe1e5581f0d10d7732d3a7b75a210e82eaf392c6bd2fc4eaadf8257aa93b8260429641d3aefc96077c8cf059f3105373bac06956b9e6daf2cfa742ebb016fea83a8633f42958733e2189ed682262aacaa57cc661e9d269141acff0f75031392aafcb33e0a89d03bb698bbab167f99dd5761306c4e8b8207b2f9cfa55254153a6603eb32cce0dad5d61f25)
(br 110
(pk 0 0 0x0)
(br 71
(br 215
(pk 8 28 0x6e73508186e8a4d2f403fd19c4c975d87e961ecd8970eaf06c9a0f389f92ceae2ad626c76af22874740187935d56501e15422ee448704e69fac82552734b87aa99b03d9b767fb77d73380552b0c3cab728fc0ac708e69b808ce5a11669541e246e0d8f537938f35532e7e37750f8030ab71cdfebf5a8bb93e0ea84264d168e66e447e0f89d266b9fa1e82530067fa603e05ae4baedda2b713cd65269f47eea272ae69650e95738cdec79b9c5b808507dc55ef98e7aeea7b38b389d2bd627c079f0b5d3738b)
(pk 9 29 0xfd2cc2ba340645659263ecab50bb456953cd37a95768e92e4f825ab7e6371058ab0f04aacbcf8aa1416127fe1eea299041e7f94bd92c69c18b0978bcf942e703ccf2c14ffa087c33eb0ce15042770cfab745d5757680a67d65587af19a0fd7b5d9f39f2d17521982467fe193cb0bbf3d49528a65859973f13ad613ebbaceb3338c12f40bfa1e0906dae037cea8aae6d704b491431e3e15dfa03f23fef8adc0d2fe2eefd42ae714a5934bf2fead0952cb87c1cefd529b25705e68fc6cc379cfdaea0dbacd2cbb8f484d1602da1ec22bc4f6e715895cc4e8d0f4583e19e699a79b2c5a0ea352a8b75f90c3730303c46db72c1f668a6ea8109139ed16af19e9b3e6e24c22cfb8ff9be29058ccffe72cff41d39d6ebb4ab8f5956a43dfe87c4d9fe35819edd50d668cc26cf89cdc32e1ed7474975b9c32cad7b755a94347150b37efc4f1543d655089f9c73819267d2689e05a1b53c9b9c44dfada31c681e667150f58081e54f3aa82c534352a3311154d9dac6d8739fac679bcff13af3d))
(br 62
(br 182
(pk 0 0 0x0)
(br 117
(pk 6 16 0x2a89c43df5483e371e6ce31fac06d765c430d9fe6fd7926a919f7b8119c27c8c7370189dcc438d86107d06d48167c6a01)
(br 206
(pk 9 26 0x272b3888fc0af3cd098a42794ea98ee204b2e73e24d199c4a69b0f2aeac11abd41cf88557815738cdd5fe3cefd766e7e99b54bf298ab7f80ecc7228fd760554a29110d7bf675d9e84d5f0d769c40d61eb31f8cae5f3152f426d58a622bf7e858141ee8aec010b43b88a63f82cf9fa15881010a9bd6e05e739ff4e3e43cfdbf06f7f36ed2fe1a43f53a2260603d3fcbfeaedbba95da07d78b30b74a0f58bb3d417e87c53853c913786df13a1d9a1ee967c5321d4ece0ce06e73d43cee0a74f545607bfdd46ecd158a5976acd5d57173d799aaf15a1c52ea432587c07cdcfea40b6623c56ee775aab5c37b2b966d5bb46686b343c66eb9e77e02414d1e6262967c1f14d521b154330b74a8593116fb881fda275fa0b5c2783c8623364dbcd9cb2c3b2e7587c839a4b0cf3e13797b)
(pk 8 21 0x4dd60f335ccab25827051d7683ae2cf836329ed1b0539a2cc3c2e79bb576223cdda0df13ac5286afdae4b7b3f6bce39f813340f35f37f55e14ca59f769e6222d73fc466abd9c9ce587ff0143cfabb3cc2305ce07c3a3a714b24b46c9314d9f0b17f04163f75a868b2820b2975a34415990da3e0db2eff4746530d1d86f0f20915d9e6ed1ce1e79f1013f4028d99dd51d2ac6e8d22836868f576e2799fbd61f16a123993c0dd44e05e746dd2cd55159c5fe82ab0e1b87c370e85ddab094ab9d0e8286b8d781f553f67c1ba9))))
(pk 9 34 0x11deb8a537964bf8ce2423964992c5b6a693d8043d1967a63a6cf7c712c6b11149fb3360487520b39b12e2435fcfa2d06b3f0cf1b82ea04d4866ed6f8b4bf90dca37139359dd6d4e996f07b9a650b33cc4a1d6a1f26c63c17b1d98d6e28aacec30047bcb69ff105ee2c1bb8d6a5196a46faae6fe986110b21ff957a9a4facba6d162719dedcc6599ffc1f754d818e62099bd8fdd47bd72a938e603d614a0a1ab5bb4f305899167fe686c7394a0926cb1990c6e9b01806150fa6753ff4ceaf6cb668e66e73c3e7c731cf2c57b38965c9a4b6b94e06409b3194cb1b9680686272bd559725934f32ca1ad5888b4fae767d0f9a65c370a6faa5cca79b059be4e01c38179c8eea955ff673cd11d0acd8202168527d5511af7b0cacd3f0040157f0fac2743b7d364ba1abd002155403a7fd0f)))))))))
(br 176
(br 124
(br 96
(pk 7 20 0x1495735360a43438f33757a9c935c94fe5d6033fcff5157cee221d95ae6a65f753b31ac064d3fd14d20e94fe44efd989ca26e1f56e6e2979b38ecd9cad73bf55ea7558d0ffcd054680c9ace2711ca26e22ea817392cad3d)
(pk 9 31 0x1e4db7936d543b3cc96f1cd2e213f3808a62bc4e5879f8fd23b5fee21ac5a9a7d7396dc629578ad0f460759a1b04ef5e2b1227cd70d02568b4d2f2e266d3be6313d3c84f50ffac2943ca8aae76d8b4aa4e0266f916fab8cb729538f4dbcb24c53221363d7513557222957953ad4b5a32d46b7112b38e704d54a99cf31941bcd755395a7ec4de538aeb3483ae961802278d0e70155755c99c5a59a549a37f23895186b1fbcb6c270925c69c510cecf36e2b0d5d989d1b0116aa627abcc321961797290c9b3b277fef14a24990f96dd1f8a629ffd9ca75b3fc67210088b9f34766450b92e1c5abb4691d2a2218aafed58fe6343b229456500a1a274a88a1d9cf40f61c9a0249b9c870a1e959447e434ed5eff568b626d1f519facdc3708ec3275ca1dba9d61b369a46fe1ad46b50dd6c3dcb2767e51f978e13f687fd31621a767291db66e759e87be479e2e7557f8b49a222ce6db4dbea32e1ed433ff87adadd0b8b43baa8a3e4c376ae77c1af487afde303))
(br 116
(pk 8 26 0xea2eed5ca92c0d3a56ada33ebac42f26c765ad7c956929d64178b20850bc17873721c6eafaedc6b905f21be7c9d8d9bcce1c3405ca515006e53b27637911e622b5fce163381aaee8edd11025edb06d16439b8ce4e3bbfcb95689a2f9d68b7162f0e8028703d9d8e0b8cef3868022781d375798abf463994484e3729cf3110bf26e82ff48bc014d36c773cca74a9494463b3a1bff6138f386dd9ed386a7595efc04a745f1b326b6dd2ff07b5c139629f7d2a2b0af3eff3cc4fe50d3682e0f1ddd65d974a1c259c3763f6b97d3b9b55)
(br 180
(pk 8 23 0xcadb13b2effb58abb8947f748420aed0d9cc55836b5af87f0f0362bfb6bee9005c9db1dc0784ace016afb4ffb1207bbd6495882aaa7630b1c9d83c3b8b50f2cc3584f6bcba5b47390f72bf034b36f95622aa37f86568a92bbae32e69c32dc6ddd7454eb675fefd751b83ebe1c6506c44ce8e95e4ebf5b9cd0763f10cac7f64b956159bbfc0d8ec3ada3e439b9ccaf3f8c5fe28809ff7b6c747610aad7e8e95566e2a7a0499fb4e60063b4a91a726ad795f4e53e7c3fff915925fa7a018dd9f4eaec8feff398d631de6758be31c950562b617e4f3b2c5cc9dd7805c625f6d268dbd5d2b51296c1b0ee0f03d8ec3)
(br 92
(pk 8 36 0x26c39d5179be2e277549c9dc381b1b0df2c0ef932dfe1e30870dfab7011157ea9e6af73a545e77aa76ad961702f1b57d9718be62788ae655430781f3b74abc56cb73bfc5ea537269560a2282648feb10defd6ad5eaa2f791cebe955c8905c01aa4bb56e7578add2cb5c8d4cb72f5144855a1bbfd8ad0baae7c52e5f18cfd5dd3b5968e11c6fce4b16bfc5e4d6bb94454e65c5d262394f343f7599a30ba405ae034683a57e3623637ced963b9d47e0f5795a0741e0357a771b877cb06e1e4d6babbbc80aab48aaef4953cc87128bf6b2ed70751b638b975af8dfcff60095f2a92e02ad758346ad5bfa03774abe286edd438046f2aeb842fd05032be0347045555be456a3b4aaaa9c7f4686b1732d5fe33d)
(br 112
(pk 5 19 0x19c6f9f8d8ca172b40d1336a92aabe41d2fe741bf2e0f468dfc05586638e6e2ac920b)
(br 76
(br 254
(pk 7 24 0x569e4ceeb44fa70dc04935d8acff74d7802af123353a245ea7e739cb756b745ee57933b5d4e4a1b97f5a4bee340ec1d4688a32f85f06c1e7f8344affb72ba1abb26cc9d0f3cd72ba75deb1fb555623d)
(pk 9 31 0x9a15b38b44e71eba55d20d9fe3f82aedc6868acf5ce57c486ead0b0ab54e7a020fe2b8ec5f1299f1fc523fd9ea804bfe706b3706b4a80d77fff2c6729cbc5a12174e9b99be4870332d073e1393496498a68d67ee4ad334d7514680af90eee32b6a812d79782957fc6e5687724d9f4101ad8350516eaa1a71e7d2bd62887ab65684808052f9d0b92fad4ad398a61ddd2010bd26cbe717eaf738c46b0ba3424e6aa01bb28a8672f5f8ce29d9ebd2a7a5bd633bfa3507c7005ce2ffe9d69152b401cd0f6eca1aaaaf128ad628ec44f30343c1bb2f3e2c546ab8c0d2ccad57964f32747b1d88f8a63b354a431b96c491c4e7edc687268a57e95539e607b48533a09d70040c5691dcf726b8df3ee914c093e75683d7e951112c9976068753e58b6034ee271bb3eff074655aa3617dcc370debe5e21f345ae680a54efe498a68d1ceec80c8e2ff207a744e63ba5fee53f40fac2b3269557c959dc246e1715896bceb6dc95030ac97798f3bf2541a8690d5b9167ed))
(pk 8 28 0x45bfc5ab60fe5eb553a342eca6a551a73a7ed4359c4ab3f595f5f06b05bb40ced01204fcfd28807c888c54b12f0ff735433656bc03e28da008bbcc19c7a950901bad16f23f4ea2a17cafed05fd38655af5bb15334153f53b6574760fffa161b3638de009e6aa0d2a80d1153f680494ede75ca351d9e602733f6a75ab941ef23d4ab8c018767c5e9d3b62c8baf21dd5334add6ad01601f257dcc5a123f74b9c2f3d0351b3f5e6763a65)))))))
(br 180
(br 139
(br 166
(pk 6 19 0xb50f0b03e347d8c7bb2cb075972bc77748c717ccb05bd807b6059edb6cf89a365186f96f21f0ca7b0be1dc7b130747be907d1b6736c1eb33a8486ca3550901)
(br 171
(pk 7 17 0x374fd469d1ebfc1f276a301593d99cb16b9627eea4ee30047e6bd1ad93b51b6d3ad33dabc1c3d588b62581806d64ee3b18e3babc0083c083f075fc5b01e98781e2b173f4599d84e022d92afc0f7fa8f92e248965dc120e13d785f9c4ec9d81a5b8d46ff26895ca07588249cf79f)
(br 141
(pk 8 26 0x9713bd92c9addd655be58f67ed7090fd035949713bc891a44c4a279ee541a9b92bba0359d9a56adb25d6513b7694db7bea019edffce2449bbb359572df0dedc656ee278b437d72d627f572b7410b741b955aaddd259b6a04fae353d18067b518950212ea3f2cc1b1badefcb93d1d98f4e625955b2fc28f2134651719ca8ee721bfdd251ed9d20d3cce86e09a32cac2e1ba54effa537d3b2d1cf3b27c4f54dfe4d62570cfaa725f55a93a0f03276e616b4dfcafda47290d3ad33689e6ef6539e86d375b276972b1648e5b9f9e78c129ac735b3aa18b64f6ea9d7e256f8376db29fab3325ce4b9f5720a2d17)
(pk 8 27 0x1cd968ee7158cf624d097e92de4a259751f81404af8d698fa0612c29be0e81579358954e1eceb934033e90b1937ad97a29c2cbd699977bdd0f142da0f53ad4471331d1b4761f76f4165e96dbaf31af5fda0188ef7c6951e65427edcdd6b386977f9bb86bbe58855fa6f0b2246e9d838169c4f82f39fab6793492c9726b53afc1404ff70cb6b1af04bc8dc1f4de0ace1b857da073a6ddcebf595ab171ce1aa77578fe4758a84ddf4076f96c0aff37dd1e65562d5b7d3b53bfcfa2be335f2c13e35fe595392c593109a545dd4a0173b1d187b9bdbedd52b8c9db123a8c2fe7b0772c1ece23a2b950257a5ccbed0e77baf2703c5cdfb284ff304e1752b3d3961f207808494ef375b9))))
(br 153
(pk 8 24 0x38c4ab74aa9c6e123d94f46296c20ab77f86f621ee92ac691ebc8a57ac40fd5fd1d6050f6d1681ffab512bfd5fcb0da57dcc1f5fda51f0de955ff257d54053ef0cb5d57687a9c09aa0fe70dc371f92d530a587acf421f233a5c2e05556314756fcaa3751ad8b6eb2547404672d8fe1f55468b03f2de41d54c7ea4931b8c58b383ebe4baddda45226dabed726b2da2c4ae7591ec234469244b5faa578923adcb6ff82cf8829d96ee802f3)
(br 125
(pk 8 25 0x480d55393a15d6c5162ee2235c4d1a4b5a92ea70b8896654ea1f03cf407d506c4d7ccf5fab2a2d4e40ca84c1f2595eaa22f9ba5d42ebf24d37d196774a707926a991506ce68b1127795ed2bc1425969d71bb52adfe70f4dcd78241cf8e7a65fbcd4a222516d55953b9269bdbe450080250ac8948aea4991f9d96ed0880542bfb105b86554fb8d4e5567e099f798dc0c0f1b93bd53b944f3588b3bf518b44aaf1f9ae025185c1eaf27dcab16fd54de6700daeff7533a2d1d83ec3c7746c1f82ed2b)
(br 181
(pk 9 29 0x374ec1f5084d4ed7af26b693ba35f8fc0607cde7b0b8a60435e8776257bad534e86f464bd849f2c48bfc2ea56fafd9c73f22c2453a4fa925e5ce318090dbf72b739c59013d813a2a036258a74f6126352b5dc9671579245887e8c2e1387867b14de1a8fdb626be75fabf6b1620f67298655bdebaa53b7dce0307f03b900f5cb92201df9ae03af9cfd601f929e8d6f96134ff58d5078dd9d9ad4628d9c67317edacb24b2e42e061b9ec3e339f92655eb11b72031166b1fb2c6ee38cf6e368fe165cf39f774551f889153a40bf5b4e7435381b2f3e0454ace0d5ba0fac55f5ab8f93ed306db54649d789c96ff1fb5de5d65973b3e8e2ddb5ba7d27c145b5467d8083e213196b42c9204d67b967c889afd1d2cc0e93bad0590daee77986d676dac2b53d8373ec3c12629d19d4eb08f42e8e4b19d4f5f73b3e6992c5dd423f1b48e6e9d030846e6d219dfc047fb3d19593b19c06f24738ab8626a73eabdd60f65805466eabd54021f0fa5657ebd379ec4746d9c357fadcfb05c1)
(br 89
(pk 2 1 0xed67)
(br 97
(pk 8 30 0xb98c48d891106dd29db14de8d13f6a57cdddf8233b5e8fb6cdb3ebaa1d76b4dee189547c53aadd5382c3c22972379637d9c7a824bb2d4e55224b7d37792727a8ddda2bf462be38e9dcb19f5ee47b49b6d1a36c152ef82404499e8dfb51e9b9be532d1ea45a9c9f51f58cee4abe11017575d5276aa00dc87826a36d8055f28ec29d1e83651da895d47da1b77765b863d52858161e5533adef59b6b1550facebc20c5963d6ae7c790792d3788a8fbaee46eed7245c6b89528bba35daa3ecb25c2e9bd3add6f97316e969916f609498dc531f893ea7d67f9c12d528b5c9314d4e456dbad960f739aeb93ebca2d47c96eb011b82c9767cdf75d7b180b4de5cd8ef966f3155059de49325bac3573b3e0f95)
(pk 9 21 0x55158064ecaf3eda251fc2ddd33fe40f0b33e7dbc52afe95488dac61f5ca06f20179829d50fb2277f1bd7803b7acf84b5d1a77f009e7d67557ccf93e29bc914aabc933a958dcf607914971bbcb38472caa2b03fc97a63010a567afeb515572b3b6cde4172176b5c930ee0b818a6e767c108b926d337676cfbb5ce1dd3aaf16b5ee40f79893557ebb56226bcd9f5783f8c1680ca9c1670ee49b5c33d7feb6cc6db714cafe71c69a4980d7a8b20e7f2c36dc81f82aa176db9c04372a94dda79884561e0b6724c8acb0da3baab6c8a020f51bfe173dc582cd8bb5b7cbf4370aea9ef3e05d9f8c798a56d222503cacdb9dbf55e15eb81eb2339869db6ca607a955ee715b6d9f7bfd57b3e4fa76a986a798adc64bb6c861707e982ef2db26b4dc6227b49abded9f0190c42e183a25276ffdd6d86a236bf8c02d70eef39772e7bea3)))))))
(br 184
(br 116
(br 139
(pk 7 27 0x4ef9cdcfa32b954e822f0153b0725d62ce595bafc2f3a5fe4ec603c09ce8a038b92cd72d18cc9f257adba9bee740a76372cdda127e0ff5fc67974ac5d4b7767298e55ba54a123f7e81d4f9f09d81d152ad620fe33f58d764b659a04c374aec173753abe54bb4158ba4c6e701)
(br 153
(pk 8 28 0xcbaf45b756e4ba9c18d798fd671fd70b804ab1f8524f86f19c379f56b409ecdab283a81d806bc2964af149b59f2214dfb9c02d72957d050619d2b2ca27b16a2cb27d5bb3eeb22f9c59e3029b56b3d8fb434428d1ba2dce81d9f6bd8de42ee1153fbaebdda579171bb379125957e5922a7d7392eb7108488bb41a2bc2b92dd5b888574760685d7e45792c9f47ecfa2dce57808a77c71a2dae2d2cb9d7f3b53bacc90097a4f81af3078bda15d96ebfde335ebdce593ea2d065400d79edaebf25c8aeb199937eb74dace05a70aeecde4ab1f9e6b32bc15d6cf8bdab5bb9c6e83bb)
(pk 8 26 0xe9111bb7d9c9300bc92caf12126f6411bed9a76a7594cc2f2222875d9b3845044bc8ce2e147b53b925ebf49f595bf7e19c46bc03ab0ccfc21595d8eb671db5e52b63fd7e9d8053a37791f85dc327cb2462c236ecf8b975806bdc491f8bd9f1b89accd6e2bdef7c3d93a9402449d85bd1d0ae8ec6dd581a5cdf96f9c6f910b8a49612d72f45e598fdc32e53e6b851724ed7cfbace396c6e335bbcc05cf8899269578dce749bac02330c4d588938dd9c271733fe56ec63a35eeb2cd6ecf964fad719d8c2ebb73bc8ce541e6ceafa0bac7e2f5daca210a9516ebc9fe3)))
(br 124
(pk 8 33 0x14e333eb39662d5aa76ea017cc264b26a2c6eb2a3b01b560f6bc7f7500e5bc8cf2a15c63590494e666580996fa5145b56b70ce54c6148192bc6138bc245b1b040101abeecff4a8a58266bb3e81a8ec7ab557ef814254ad5bcaecfa9571b7ec4122f438047b634aa7615dc7ce06ae1b8ccd2a636fadc024fba96406e714aed5e4403ed0ce9f2cc06875d976fa0d92cbd00a769579867179173478b5efd66ba53b4084c5e457b1693ef9963d467a725bc8cec6bb08bcca7870bc0c51108094fd68bb9)
(br 108
(br 151
(pk 8 32 0x3f4bd3691af53a944a4f91ffdf32ccffdf22f8c1ef22f0b6085fe2c49ff9a45ce8a614c29ffae67ccc8b7990d5f05bfe65bfd4a5791369fa8e9d5f851650ac6e494e79e68e30a59915f3766810aeed5fb56df71f14dc952a18ffcd820be9cc6af9e64e3cd44599e716ce3fe2fa907ac0b761faeb4378ab2ba4a76acea66e75e5909b96a7df2bf8d9a0abf1125846ecc6f22f498e718f3e32cec1d34aed059ae939ff44a2f0993e12ea05a787)
(pk 9 36 0x12737cc13964d6176facae376b753b2592eb73fd0c630f0ad725b948a27766e321bb5bab29f4a2124fa04a52a00b9fff25f2d0d6fbb48659f384d5f33e6e3194cff221f968cf87bad4ef35d864d6eb293583aa5cb728c4448e376eabe294084c86664d725becd13a762d3ed78148e5e1e84caf2f9d08667d403d947f1154c731f405814d6d71bd1dd796678bc96ac7e2d5b8ff078c56e66afa04eccfe15c8aead71bb74afe3eb3f4b30e94e22b71f9144f0aeb29480fd203a884cdd18c3ca2222d1b978523fc47e933128528b8e090483417e85c5e153ab7df01c67da412be9d85bf15e0f2a1781d5bcc739abeed02b8c7e15dab76b7c0a37821e0dc1fac53f59b48a80e333d09c3486f55fa18dda775939d1043fa13839a115e30a48bcd9c3f42a0426cd4eba8b53b1f92c44cd2a93036e7e0c7f6b8a21ec6171f4280fc6cd09f9dda2f09098dc370517b5d9a830983b5e1b93b0aafbb32c4ae709b8c9f5d8bd5fd2039fa74cf9c615d24b53bcc832a3cd77d61c67ea671c176aec2e47094ab345e131ba75d7c86daf8a47ee7798b))
(pk 8 30 0x17878fa06b96ebb7f46eb3c158b9c67e34e8889a6e8021ffae7af3ff3e0394caf5b2e59faf803637381aafb3e227e1fc581f3b4760bdd81ebb4ede63a78af341994373fdc65edf056723b9d8660d01a2d5f826bd79069cfd45805fe964381fcac5ce57c89cc2f9d00fe6ec579788804f4f37682957b3bca3ae314c0d2c80d82afa76bb335e6e72bd5f224ecab58a2e749308ee6060a20d3abdcf0e1099cc6df41289e603724756c8752a0b8d6514c147a637fa2c9f0c7174e072e489e6372ecf35b0fccf3e2614bfa069fa64a0dba4b07415da54ed8b57c799f802bb415b329660bd6bf))))
(br 192
(br 116
(pk 9 26 0xdc1773dac1701004893f76b135ca4275e99d423334d3a4b41abee7369ec1b178dfd6b5457ed6d71580545bcda854bd588dc16f474aa6ff4e01d9da76d64de6e2b3a4a49f2d74e00c39369db3b1843b1b9c144424ce7b009f6e95093e9daaa0c4257c3b37a0088b9fb40dd37a2d8c025fc4e3b9ed972684ba53b1083ab5fd17643ba2e76ede323403042e2255ac5a6127b6bef93bcf9c979954ccb737159935b2e56ba716e0844d7aa0e11ed03a4ec1cc54ab768af8cbb7e9e6b316bd709872d683093cd5562fde713b00d569b8c44c669f8e8d0a67c0e5c938c614b68702e03764697a15b1c10298cfa5eaec9eda6558c60da111ace0113c964112ea2d38a46a2e0c4e0d8c70f3b33eb300577ce1cb1a8734b190f3ad3093d967fa0543a6cb97e84b3f189b1f809efa4fb17c8d71a2d973d89b22dae7445622910a091af3ff)
(br 119
(pk 6 21 0x2e412c13d1399a26a954a33b6ac07fa19f58b46ef2b5cd8c655b17925dd67d5bb9cd25983420aab18f40a8a66cb1172af3ba2b5b6abe2b3cd76ed11)
(br 108
(pk 9 35 0x49c7fe528b25d5739155f659f463eb79172a519e68a6a778a4b887d6ea8bcf8670a7359faa5e538ce8bff4f819ae7ad0e296b9e8b705ff6757d06f376465dc9b414975b9129ccef2ea3f27cbd05ff5ce8b41acc219b45555e5d47efc551bd1e29b443724b82a598b38b56f745d675b2ccca79bd2abdebfecbd1b63a06b8a90206bb95bffc7622c3d67698881b023b894fd31b8c5bd5054773e7ed0bc53dea3b1117c5ca845e3f3d7599c4ee956f409fa4aaf9f614a2c59d7d9f438fcadda143960e8bdd67fd59b185a6e73b4fb035e667c566e18da62fb2e7d057392dfe79a0c8aa3b1136cec06a768e83ae3768f5e29b48b37bb042df5bae72c6622aaea815d93fc4ee371faa6ecc62170945484d2ce1fe05115b90e6e59c54862d7936a3b34a6f45e8169baa0d7673e8b758b98b338bdd68ed0ecb65c774ec1d82166630a649262ccad6e4db2dd776339785e44da178ef6b)
(pk 9 38 0x6615c7ae4b1f6d5b3ee7fd02f87dcf92d7267cf7f72cfd299b56a0d9cdce65999961d27ccba740aab18aa29fe892e4cea755410319a83fe5e1097282dd6adce02a66731fc3ecbdd1fd01aecad64a3345eb2b8c4f0b83a3edcecffead8cea72b0bd46ea894036333e8922999fcb3ece85ef32777631904cd9ae73729c1b12b3f5f172cf83a7d39a77fa120346d6b1e9545dce373cc5682af83444cb7e8afb66c2058edc0686a6f15a77545b16274d8287721a0c8e00cb56caa6611eaed1ff17c63cfc9265cc3b34050325c9313c5aeab77385d167ec08cc56631122ce844c62b299fa724881c661dc8e5e9e6a7cb22cfd5f046747e032f1e58cdce727c7a7fb7197aaaf2832dad6ece53f4f49d9ceb629ae6a9e64ef342703c58d201c5b69176a8105dce7ff8bd4cb3322cac09032f0acdc8bbb1fabf9f2d67ed5250cfc6ceccf9b91d46ccc3faa16912a8cc069d9299f4580c8a877af90e46e765b45b35bb4e4ec278b5517bc72f44a8dff83a61967af2e91789d8c4ab935eaad61e9856a8b1fba8363a3fb3aed415df596202e6b2c6e58dd9124bd1586f4544af147d9c551dad67981ab3))))
(br 94
(pk 0 0 0x0)
(br 166
(pk 9 31 0x2f415db4b32ca6f174691596516b97217dd2395a0bc073749c4e9d65096f9ba4acbaf0574de23a8d5336d394ebd1294596c601f5c02030ae9570dba9db3f6e19d556e9db4db64994602ea031367d966603a5c0fd54933db4d9f454664353b2e26d745bad969df180e3285d6c1e19656999678cdf2dadebd37867b7aa33aa98c1e2e04c5c04e90981a22a0a929c90077b2074b862bc66b908dca1af25c4a10a370ee7609f5c61195152ac8aa52d4a4e2a36ce49a1d9f2b402595ba420f0847f4be00a681f3b17a6e3155b27797a7061af1969bc028a928f6ce2f2896d9704ae1a84e18bb95c7f454b60f2bbb8aa565c5f360bc6c9759e69ae65e5df47477b237f034d27b25cfaa757a356a50e9a8c2f734945f19c690be623de6aca95469648d6fb74b215c5cd74aa1d0ef8c59b567bf201d9d2a5e0b9b9c69dbaf3e668ce5f1b37d6e24a54396494e31f4940c176f86aa76e9f4da33f19a71b3310d9b379f63395e6f95f6e69ff69e5bc81a9bcdfe185c17db19bba6dffd538d6edf659f96ea702adb25cdfe30b9c754262f43b63166e4a1cb6074092e695785ecda72bedc960698d3794e455c8b5d5a64bb8dbe2725a1dec8757be80ca40b999d755a64a1f)
(br 190
(pk 9 24 0x538bdbe3745b92e570da4d35dbfb6719ee56545b9dcae53967378cfbe09a5af29c0ce7591c61eb70701df4eb73a6f251b5cee326bc8495e0e14df069ce875ca75d4b9175685203cf93e6318736854ee3dec9bfb2153f92fadc4a6dc2bfbd04fc565cb2b731894309bfa8e1d897c7f5e881138d528dfd82a5585231a950ef3546148be098b79ba62dc6cb2850bdd58fe5584895157185e8d82a21cb637c69ab22f3f43cae57a9ceb1709524ae5465e9f50edbe25034e5717d6617b3e22aa217a4e0126b5846729eb9a716a35b83d4aeb035b40baf4b6eb05e360f6f9b40c2895fba5bd72845d6e2985fd62d83433c39de96c171371ce85e8d8381ddde87806876a16d01525b586fed6e5e87795c805d5a68b3a47f22fc95aeb46030a51a0190cece57eb28d0e03752764229ed87ea8b71388a9845313dcae1992df03b36a8a407556f85f8de48a6338c5e51adaca28f8e744ea76b83e67c0d0255253989dd50f0fc2547e40363274de1c9315aaad7af16fac2572f578a6a70b80d7340bad3a3bf9288a878b7da4d9b8fb3b13bc685113210be9d05f77ae91846306d186e55e975b35961f6795)
(pk 8 22 0x1d663438fca5012ca6f33a2dae037919d4b7237c3c1f0be132ac2e57b8f5ea8668a1ba9402d71f8a6451780d0e6321bd7ce18ee4fa034738c3ff44b0a1d87aa853c954cc2f9f356aaa96ccf8aad6ddcce47792cb863f2ac970353785c15662f59b35a8f86f3bf91c2ed582a9565658dc673319fb40ee3229677417a6ea85c7dbb5d60fb2d9f24d530348a56b7d6c71faf5b9561c6ba5f3e55f276aaceb177190e064549395)))))))))
(br 162
(br 161
(br 159
(pk 6 27 0x1eec9addb62f25c1eebd60685dbeafa764d6590c443721b7cf7ed7511725baa70badc0d0127c6554cbcfb8d04173fae553)
(br 144
(pk 8 33 0x3ad2ae55376b7c04cf54b4d537696e0d6adcea522cb1787dcf6d96d1d09abe2f4db4de572253a04bcdc93753160cb55be33c048b95968b793f39c5d3caddbaa9eb551d54dda697285f4fd6117b152ebb76f9bf725badb9da69d3da2c9f170b7632a21b523f71f2ac2e01a03552bde2a42e1372b13d9fc5cd4b24177932cf14077dca971ee6f2e42a76e035305cecf12ecd3b90c629b07c5ed364d4e3f792e52d3aeb2acfa3fac542649ec2e4fa08519fd6eccf0280c78f672a955358aa51b41ad55f659c76d90c1e649142f9e9d2c6aa549a828f6996d9a0bc6176951d69915962790c5b12e717a553a7b321536fe7a0935bad62956ad16d34d89779929bcf6bb4793eff7937)
(br 164
(pk 8 31 0x37e1699edc94e96d36d593424efe156456513c8665a7c259fcf00695461aa3c0d5492e25c4b80bfcbacf4de5487ca59d1473e7b21a8cfbbea71be55a9ea5c28f1f60692ef9a6f3d93ecfe71fe4d6cd6cfe10df7cf64bf587d0096da7ee06acaa953badcfd4cfbb0147eba068361fa2baa6cdf00488ab3708f575b9aa34e8220286b24a6ce600f6b772f552a569967ee7b29face16496f888fd469d65b4dd49f3df38fb0073c07c27e584e1ae94dbf152f4fa5b4eba975a67b25b3e1d776e7094b9f4de8f0953aec7d0aa33dfad927baa654ed678fb475427d37eec23ee8f538b8ff1a96c5ddf2deed1f162680548aa8cabcf7f8885d0d3def9fe351fedabb299fd6a3e0d4bbcfea4f99e55f08b37d739bf4e6fd852a43592a147d5)
(br 188
(br 139
(pk 9 29 0x34ac44cec8ad54eed0796cddbe833d92e5ebc992bb137ced5f0792f1ea52bf0478b3b5896682b5f71fe6e0ab972a0de4e389e5174b4c9ab10f865c25113dda5d757bbfde6847b9bba93be1110341f74d4b8c3d849125d9f3a84fb9dab307a09650a0ddbeafb26a4a9f27baf49bd5f8f04a3c1c4bf09f8fa2ad356e3db5644144525dc84fcdea2029d6cde9aa7258de94cd324de8f5e86f76326a40d0a2459f0355271c371ef3ea9139926ae7dca9f51ed1adb4199b6aba3e6451e74bdd7f2ce11f56d3b795d83f541bf6a26da19355b6aa97aeb4b341548db30d567f636e858e3a5b4c705734b13a6d43bc6f4df177cb6c3e6dc199ab14682a0de4358786ed25a8b3161748490b6b7f341f1761d8bff8a4ae69415483d1e611341a37d340e12e8a364b6d9afb9d905525bac6aa0cbd479d43cd35f0c5437e6bb40f8f57d4b5301)
(br 205
(pk 4 11 0x411fa9c1fcf9eddacd6ebf725a3dc60a07)
(br 141
(pk 5 23 0x16e9f6acb3767cdf5425588bdd5dd65669ed3b5854a0f54a092ea99146ecb)
(br 179
(pk 7 25 0x1fe7376973a7d552bee2dca54a69d68d965a645aaf5365f12b0972a10f9567671c26b4e2ce69da36ff2343ea7116d9742fbe21a383c8a5b3c9f9d71e595ce22d5915be659a20c9a17c8eea71c5ddcf72cd6b50ee8da3d9ae3eb296445eea77ccb79607)
(br 143
(pk 8 24 0xbb176ed04ddee025927cdfaa8d4db4c6eeaab77481a7ed37ce8c4d312389b3b28dec54b57cffe2abfc62027370c8aaa6328f1396337bdd7224df2c5ababe41377cfd724b8cd09c32ad4a4ba096376ff7b817bb4dfce3eb7dce9bc971217af713b71efb59afad657d25bb4b2bb5ca0a1aa525c8a9dadd5257d3b189645c9acd356370154c9fea7bd387eeb6f93e0e4341318f9a55db91)
(pk 9 30 0x8d81d35d4b7aa6ff39d6361175d33e753239eec73abc56f91dc739fec9d49e5ca7c8655bb4154c5876dbbc546a0aa55327e2efb2d84548bdc864fbaa36aa820a247e8f10dee876512692c5dc46c245087556e4f81c451acd6a576b7c5c0f795381c96d32e9ed5f17707d3b46b56df32539bb3422ea69537ac4450d25d76f75b8770be5e82b351e377cc9f2de59ab1171f29dffee7bbe85c7eeb5d829ee868f0160f9ca5073266e797b892ca0fef35520f6d85ce65b34b16f22827975a8b412aea60bd28a517417584d63be1145cec7b87cc357cb35a83d054aa906844160c64bd0dcdff37652f3db824a94d71f5f65b0b81c6fca0fc4dff3fd96dca79e91349cbfef96fd6868c4136d9cd1b57c59cecbacd17a1f6237eed0d18b95ab7597714a31d5f52becd22a5d07cebdf139fedca31756ae84e4bf7a443667589188bb88d84113f4ecbb06fbd501))))))
(pk 9 24 0x2fe3df9d53468891ddf72bcbb40565193ac79ed669d1869e5566fd536c6f7b8081f649ee649dba983785e1f3246e8c0683fcf6e2ddee0304268480b9c152e9b03e269cc0fc580a36518957cdf9d078bcf3b646fadd4f9f2801df728b8cb95433ce6dc8f3168d85c14e70b828966b3e3f2d81fabc61b801ed5d78aa307a759a1bdca9b67c13d67b9971aab1c3ca5f571e3a9ba9de56fda4b8d4f7a98e69d8de8d1f8378289110fe54599720dc0427cf6ef897f144b8edf7a7325be39f48363f4684a563a2dcdcf77680897123f74a3ab50686e3f00b351e1e07c15be3f5b0b7369dce8da5e6d8febe06bb7561c877910d0786566ae8db3bed4125dce1bfb9b63b81e0d0136facdb2f334c24119a315bf35cf1d0abb725d9a0d9b42fd7c519ba760f9b12ee78fe1)))))
(br 119
(br 116
(br 105
(br 106
(pk 6 17 0x1bba58558a94a277a58f089e06c2ef31a6bda963d4db3f1f504daa9111f866949add42e6182f291e0286f89582146847adabcb396223e1586cfaaeeb536842155224db27)
(br 86
(pk 7 18 0x31c2a2b84a13fb5d84c0a4eea38ab73f090296efa309538ec4f7509673ad9ee75f9ce7e31edcfada00faec719e94bf170909f842ddbfdfc0b02f97c8aa98cec74ae31e6896e673fa3e2d99c4f52191f694da5d83864cc31db5e85b3ff98eb675df28e284cacd706662ce2b59)
(pk 9 30 0x6ce711f6e1467dd624ae0ffdd8e17cddfc89e27cfd84afe2041b58dbbc92c4f172edd47f3444b2de044f70fbdca115bf094a46c37f3205d659791772892dd4ddcfd4e27b86e536f7cb7f98b562fa46cf2ef6fac5c316ddbefe73addb6f21d93bd78a3efac0ab3ca2810cf291537aebae3bd7e15d464ccce474faeaa9479c238eee0a454dde3c8a2790ba26d295a4a5ed01c6b0cd486cbf32b81538ad958366426db4b8a3e8f20fbb8c82dde124d27dbeeb0d89e4570c4e675b8c48495c322d95f28fd62e88db2ffc9099c16b2bd06ba119322b3eec2101fbfe55bfb5c5a4538a729840a95842164ae2f58e055fc3b2bb25b18815b7d67cc624f1fba2673bd03f431a18af68fb47a34658633ca532b77581b7b850b39e716db116f5f7f0fbe99ec924d159efe5ec34847f33ce3eeb764d762c958b6350cd88c60fb8a11dd33c5c2b0a2c9b63b0a30abe89a7f3dd4e1b8d9631e46d0a96ee1198fe715b7b43f0508567bc0da364af1a7ba1aed0b91251b38a3f8b362856b780d08c6fa270b5c65620a8a8cf0696504568d07c150face19a51342ac4efe7028cd648fb70b135b6228659cb633e7afb13c7e4210a88d25ac713)))
(br 99
(pk 9 31 0xbb13443606d1be531d977cc5a06d3406faffc8ff1d0219db2373b20dfe6d0f3fd6c8bbe09df65da588aff7599fb504e517c563fb1197e3d1502993dfce2aec81b1dd9e63962cf0589815210d99840d9df86c971b396844577a54ed954979d97d8cef33bf1cffbe889630826c746d6e3472f9c30860c360b2acedc246d9c139bd56ccff7152deeb408161e07d8b6c8bbe4e2d8d5b1dc2ef5f8c20dc689dff6a6ac069b5daffe27167435930541a840a523f8cf9e7f8589c0ac679bb739ffc233f5839ce4b25cc70ceeb32713ed7e83f1d1d0c8380e324fafb149b5ceaaa92b3fc9c193bedc2d9b94847f6f8fb1e790701e76bb257c9c298b782bac5627cc8ff6212f6c266741bb36ee09d881c971848ab60bdbb20e5a24ff3865ad4ac5eee49927c7249ea956fb19f892cabd64123d2e0e039624ec654f39de71778b6686aec8e5ef639d66112f2e46e0c50e78ae25859de1e078571dc62a5886e65f1be531e54ed85052140e0294eff69886370d43fe23c7df741908c5ba8ea7632636d853a27f7240eeb4eb12c1b3181c25bbbdccedf0b7e7f916a6eab90152b33)
(br 120
(pk 8 26 0x2ad891229576c5dcdbf9b9ce90d897295bf5349e4ce31322d2a8c43c0f122b09be4286214910723d9f0ec670c98be627b9c9a1271db54b2e8dba48bbe05a6f47dda9d2120a3ec5a6942a5fcc365ce29b51b33ad6fcc70ac52b739d779eaa792201b9e8eb8b85f315adec48dbabc8b6fc230ecdf0bd275b98f9fab01d06a6a93568dc796a1e7e0c8587e15c2b702f9c56630ee1fb1d1edb2b7f915c3f7533)
(br 117
(pk 7 22 0x13f92125dce10f54d130ce2a760fea93427df187d5c4975bc6dda7faca340e0837e431e170844cef5d136aa9868d8fcac8338e8d2d03669a94ee32ba939f5ce0d849a51abedf316827c9c725c175bf95adfa4b725dce7d168adf7f7fad8290a6abfc9de4c40b09c4cb27d25d76df06c9a559d9a45ab715dc813c97484f1a28325d72f9a04d22d1845615adadcc74683631b5)
(pk 9 25 0x1c35bb712ca57671c8fdf1d376b7aa2d0c5c33b37694670a2362b7f4eac42bfaa631492e53f6bfc15be4e073fccc226781f09b0c9c5f93c12ca34220e05ed65c29a984fdee2196dd3b016671370afc1445971850aaa6ef41dc784207332a955c7038cdc3b61c327df46d49f9d46ac4fd46138e63a945a46c1fdb4ef3c1b3cc6adc4ec1f1f60b72f90abb5a8cee432188525d3b1249ffe394a190a296b78160dc302a5e7605b522ba49c6907ed8ade215ab849de5f3408396c46c070a4b97f46b6e764b70a04b6e97cf943207638b7e172befef74eea3ee2550a1725dce33d613bcadcb41f7cb9553190714a3c5adf58bdd52aa567f89d34271103885d62b5aba49ace0599a344650cbcbef1ca27fda91bbb296f65d076e1274084282abb62a6b6d2138ebb7e72d1b6b71a13c791fe53b234145a1e2b027c4597d758fe0b67a3dcee107c441cdb26999f89)))))
(br 106
(br 164
(pk 8 28 0x868da73f5a8692fc40b71bb3ae1507d92e35637685c523307ddb912ec55f58fc4e1f8bb954a0de162cca597aa43ffd80a84bf0dcedd3ea9cb32feff29437cbe65d6aab1deb2e6cc8566f4cb8cbff6171ab6de212ccb1d18abfefb4175259111bf8bbb7d4e6700cc461896bbac970b8dc7d33187ce16059f51d2f5ba650ed4f65c67a5f899ec61185423da6da1084ab224b8aa50d8f0841cdff6ac7cf5772191a3bbf15086e70765ad488a90f35e4b5086bb858c7669840b691cd6a6516b43972d4365aa153ec430eeb78304b768d6154363c0d61550ffd9c33980670dff66efc54efed7e225948439e6f8a5153884f4fce67807c61a0d6a848b3a119b685)
(br 180
(pk 7 19 0x528faed4782d7639dcb9c9f1a91dc108a6b03409415d8cd29e41aeb0cdc9358e6cebd0163bee88f0350d6782dda423f6eb9dd677a2e0b8856c4d6cf0a5a98f521cd8ed7185d5feed6381a9d9156acb8fb1381c611718e24ed37f738e6d20d9da0d887ca3b6d)
(pk 9 30 0x1deb76a4d2cb83630a3affb41a85531ad108378b5dba7aec88361909e3c2a1871bdcd6b85f14fdb1dccd5fcdb6682c0d11118a65f1b90d5d4b78442ea0c4ba8c5aeb12df6ea87ecd6b99d6e451b853358e845d5fcc229e16e630c30edb48c336666a159d9d56b5f10aed8c3a1108c79bd1b3ed1a4ab41af73cdb34a343b956a997a619755f1bf836834768e85f1874f0fe170418e24e76aa78090b8a42daae51502aed588a33b412cbe55abe3666941b6842f9bc8c3b5aa22eb29ee6692aed942c6bbcf4ec7f42aed54d1d855d55daf42fb2e0da08fb3b6a41a139ccbfaecbfcba82f2d738aa6f4bd22a0558c2a8e8c8dcab412ea5bce2d3d0d1fc8331ddebb76c42bb6ffb2fe55d494f8ed6a3ec30d5f10a05d98c5d44eff2f52de366a76b9cf3f34b517ccf29ee682276b9b552f1c7736d073b2c72e0df2f82716b55744b5ad7cce05ff96be45a1bed9b6d22adb4e617c367da39e6e78d61559fb66db0cfad71fdb34e6cb83686bb40a82c863c0e191e166bfeea46207158cd77dacbac51e8357c4265)))
(br 151
(br 124
(pk 8 25 0x5a187161705d512bbfcc7719d8ac53e0c897f413cd48a9f23b89da2d45be1b46ba441f576b7dc562cbdb1179ea96dbb4664b9f4560b714eede896ea8618853c99152e6f2295897f0b829a938a5fd073f3451047cb690c66369cdfb0779bd33d34513099e5da8bbd1d49b55e45a173a39e32433bd35a55eb5d1b7d486450502e58cc4562cd19a8baa2b1105658368e956e2a79deb699a97c166dc12fe43544c8a0aa4bfad156f31c8a0eb2e8d90c5abed6f5ba597588bd596333cceca28d67)
(br 120
(pk 7 20 0x27d488776b8c26af6c96a9a3a6dd48a95588b691d619e59c14f998b5f3d530b91d3098e0bcd1372cdb32839f5138b2d6fc33916597f0bad119cb44e114b1b6636a366118be27920aa76c0c1333)
(pk 9 25 0x104453950230dbe27e1237529b9ecb86b45ef1369de99f9a751398e336bbfc6b6d5744d09cc76186696fd8b4279862589c180593906279f1625915ca2d5a220ae898ee65c13f09524466e8a3a8b16aa81706ba651549fac3844cc49a0bc6b8a2c13831b30ca066b90baf90880c9ae93351be430c18cf2c7182b51954cc30b97fc253c1a8b54adeaa885061b2a41331f3d9774b95d7e110cb6a0342a336b8dfcf78b336abac6df236a57385e4667ed0a87731c1b130e1ed61affa2ba144cacd6b8cc95d97cb0ca0b832cdcc06d2dca2d7fba8a3d6131ab8423be112930c0bd6adcb3158caecb26fa9f044d1709ca94d37fc9ee44b586d558e683b81954cc5dcb41ed8eaf263a2c1d026ba83ff46ade85721b88b4079e758ee3289e4506c038e8cd7f349e45fc4d9c26f08364b1c39e512364e3ed9bb6db31a59c95c5d5fcb2f86b000ef3d541b8d9fed421ab843597a263f6677b83646f84ba33afe77a259ad2cbe1adb45170d4c13f099b6f554ca051f6ea0b6699cc26d98b86576b6c27e412eab9b2e5d33c0d1633194772082d42a9b2e1ad1d8fb194f7476876b086a06828fb50aa6cb86b42aeb6bb9b60ccf76b85d14762b06c35a0cbd058e79b7f3b)))
(br 121
(pk 8 25 0x5b8c44fce415df0b261722bcbb54e064336a24b527257549a54fcef271c8a2dff2199c0b052d976ba69db2c8b54ebf7799de562236e887d62e76e19cc9fb13bc8c2454ae31828fcab185b4db09e71fb5bafe6ff0866d4dc8228aee585d73b94dfa96e368dc0e431fbaaed52c99a79d1ff32d4b532a96da0eb807ffc5af2db77b5ca512f704b3deea570ea45bb5a4d174862c3731be625b323f6124e6f9cab614b2df8dfe933ec5615fb84e1120bc495d36faa1d85733d506ef2ff13ba5b6bab520a8828b5d51e32d70dc6b4965f83afb28915ae2d34bab9edea36210426e861b16a5fb1bdcbfe173038351754d05b6328f33)
(br 166
(br 81
(pk 8 26 0x26e926f448650efc58eade5585f3c88898d6847a231e1d8279aba66d4a9e55bf06aaac3418b5f2d75faa849a4655bd41877186be2e84dd12f50a8571959a121b2a91be33b0ff8de7ba2215aa9e377487706e341353dc5ff6cd615c3761935171d3ca340c05e6998326e8d0186f1129e0d4184574a733797c068f469a5baf35266ffd8444c8fe2110df37dc3fd08a228e78774184dd19d85580f3c4e591562b84c454354f733db15bc0b32aeafd0a8dc66239a868bec935521bd39fb6ea9e69034a9db8d99e8ef12b7af73d52a7458cc068e8dc3b8caf25ea9e068a495dc4bada6db8a374d6b34364de84d1b0e9e5d59f06a11b68b1bc6d431a67a3a67afc8aff19a1a25ea854e22f39a4333da44e3284c1d14436a7a0d16ea421f)
(br 101
(pk 7 28 0x2cba630ae4d0eea1474b76d7bba444a2260db6c33c5c205ceccf1951d17a32ae8be06cfe2f6a638cee3ce37e36d753b369f667d48420d76e9e154656ee909df0b98a935763e99cddd53b0dc62bdcf1be2289e7a8a8462b530c47704ebea796b7e8763288e6954070bb9f0e27190ee15c5ef8dc37210261d42e2a78cafcbf81865cd0ae221f)
(pk 9 31 0x8b04c9c37a3a3f752f4b622a154c13c46538a7107d741d187d2093956f6cdb09848cae96b9de834e51749daebecaab6fd89a5b748fc2445a454aeb378453e79b61f21026941c1246f345aea0ea2dd2d7cb215108c3cdbf0499f9ae92e8ca031999b4f10aa67574dfb691613ebba889354f8301cb2331fb2cc6a95388be6a981a1ad06690745ae28d26b386d177510fcdc4b93acae30e78b4d22690b5ccfea263f65e8dc1d755d9f7a22f6845e994f7b32ff446105c1a033150ae0eba8bb779e195e8615fc6550943c42c0b35a10d0e26f7195d2ff1889c135593784372e8bd190be226378af1c1a0543597f41d8c2f742b1d8c7a985e85ad85dcfdb030aeb1cd2855ba673ec0ba946c2ade3ba935b65fc2feee941dbad744c73a985533c78765562aaf89a12c336cc4f75e862a6177a2aa2aa970d4e3141daa6559f5d5b734db54e9e37c2736fc277553d7ea98cacb33c1da8ff13aeb5c26a998632a3d0a8b59a1dc42830b8dcb5db22abe1b)))
(br 171
(br 101
(pk 8 23 0x2356a2ef1f2ef842cdaeb7bdeeb11fc5aaeda86b21132d5cc5ffa4b5308e5f73268af9a1860c5145b560e97f27b5c138dcf016b75df7a340606df801a575d2fe3b8cd5fc3586c0b32867aeed4563f834ab78ecd1b6c43b97f01a3c6106d7f5f33e7633c4d4f47afdded234a3c21cddb0351842cd20ea341b0b81af73bd75b69d8aea4195a4e937da5de92bbbc36b9e5b33342c0b77cde824a2db194160d88b348469ade27695ec432d09caea27a2c42e956f075069dafe1f)
(pk 9 26 0x8d0b2cda896bfadc442cc2eecb541a572fc561f1947f478dbee6696c5df73aad5cc1a99bdeea671fdb896565b8de66f0d48a9ff5baed1fae2dc1f1489ea76cdb5fd88096d2fe4b2f4443ee8b84273b02c5d5f1345f6159aa570aa4e393a1a211ea1103459482ce3bdc1d2f5f338a133e76e8b06b734c338e0e97a1313bbd35d45a7e5282b98c33844cab133bc48c45fd2f345a3dfdcce5f36939c239f7858e387ca513d48273f8b044979a5a986435d458b4fdbbdbf6e3683e1a8a5624bea83ff19a6393e16eb5ca7300c28b8445fe34c33e6e60375bb1eeb73984f359c4d16416e9cd13d7c13964e6155283755ba85eee557cb5136faed621df5c6d5484dd11b58630d7f0bbfbafe762f4b538a31109cf3459eb43f1774b5cf7ea66dd8ff5d59a76271fdac506af83fb79e0a99d8d542e6b4424961dc6106c6577ba47edb6b85d761ca26bb29e6114fd10b434bb1b6dfbd9702ccad706ed47f5f8196dffdef523fedf6d749db387e0baf859ff50958b3b1068a59da046486875b828add984b7cb64ed2c832d7799daebb0b87f5f69))
(pk 9 28 0x2ee59e721afc9aa704448a72c64068b37cfdba6febdb89b93757283587348e6d767048b7cf07dcadd53b0d970d6bf9d844e1dbf0846a6092eed852871449d9e5b2c84806fa32dd0bb84bbf9dc3ee1cc8b9dc965a3f8947d964d08d28ef5b65a58c49adba092eb6827862cd3835e538fa9ee76eb9462db53ef9a43667389f7174b60666b38db5a9358c4db9a8d01afdc59e9deb8535cdd4b3395819545d5b5d22fe6b45fcadfc26d1ad07c261753e683a77a4ae831ce3d1a006dae6d211311381c26a76a9be64b3ea88d69520633b6e0cba37870a9872f46cc3e0b1851e5fcdaaf89d9a709a7a42f92b815b6ba4ee3426731c6bb9ad10ebff473c434db22d7e135c284c0613c1abf6a5482a40c26a21f3eb6a3c83afad53b66aa65eb5672afb1bf085c0e8b539586e57d0e2b074e6bf9a4657146a9eed0b71ac656d53c3e8320c0ccf1fb8ed92b9de87098c51a036fa9eed0746541b8da8350b210f7337bc8445e29753b54a0f3ccf9)))))))
(br 112
(br 176
(br 231
(br 123
(pk 7 17 0x1aecfcfa94a5ea43968dc37168cadbff0ff8db9b2e71467ff99fdad28ecef7dc239b8b59c4b1581ab77185ea89bbf3385ee41bffbdc97e13851a0db2e7321a3d1d879a5d43e76e79db36b922a825588ee32b1ce1a3f0dc1e456b8fd02328e68ab1d97476da3fc16597c3b9f42fe7836328ec0d86ffe1f65dc574434648687e39d)
(pk 9 31 0xacb53b354a67c5a27aa6df09034dd2a731187257a87e56e711cdb39847cb4b1ec8776b84f361a8d98cb9f290b45252e5a9c863113c65ce22f2454a8add78c724d2592aca5b62b71a547f6faa6e21a8ddbb043227a31d5ae2dcfb74f77366b9d2a4af7265871b9ba9445add6bb8e58ca2bcfa6d46439bbcb680b7bb6e1d04e63ca95c70e328fea76eb3ce60b13f6a8d724b88f091e2e708ac958765ea825c28ec16cd7285d55ae1e238ad46e2ea1acbf8c26382c6565c960dce813ebffb748e9bd059ff1a194d9b85c0bf202f3c3cd722a04c26385dc7c1f1a1ac8db0c477148d6926fc8b4444f466ba373a6adae37cd0373985d479f1b35a33dcc1a05664dde43e07c9b36d1ca8e7d42d0e81d98de5c7fc78e7d97c1e6d4340f05171c7d73de8c2f29de27951d567065cd65ae8ff7313adca27fb390c67dcae68d4b09e746e1fbb95d2e5c7e4cf9f8e65609cc371b96785a4e93948fe8c65b9f58b))
(br 189
(pk 8 23 0x19f1133c29b7ce39edebc87c87ea07f8c8e45a1ccb3973fa9cb36db0794b2e43f13adc9c26554ff79751905708de8c2e064ddbffeed554a8e7ae9d0df8f85ccdf276879da0f2766c2e95a31db9e9b07d1e9a07d2f8e7d48d398748de5c172ac8d829de2ce6d9bb841bed02a2a4b86f042fa3c2e1dd55c63fedea58c371409b43c730b36cca7f9cc86174087cdb52f512cd7ff472a9cdb79f33ce5ff5d11c0bc6aa320b9d03)
(pk 9 28 0x46c5aeb9f256940a6e2243990dc1b0686756731cc16df5b8dc9abf7906fdce5dd219baf70e7967d2911ff2fcac2b1cf2db4b445c87aae32dc7e074e7b7c213b5e8c14adc14356fb773e76fb90ccfa692bb8ee49b9d0da0a6e9d42a8f66b2ee56ac2eaad70f1be37cf1668ca3b28e69a5cca94754519b9563f9346f1fe7d61a8c8936a3f29d19f368f0f2360f83446c924d2d77907abba7477b37da39f5237972368d0e82e3701f5df7cb22286bca778b39c21ff2d7413aabdccf724dce9746e7feb9cab7cf89ad72359fc8fc4dc351e565b82c97d546f2345247eb93a5a4eb0c2751268c68c8d89c6767dcbcab7a7788ba65b9a3c6133f58bed195c8adeee525c150d3e8ea3761f10b8365d1b51a1e6d8d6309962d3281e2f9da869b46de31d8ce0f1dcdbaa136e6cedb0522935041b752e8892e22891faab8c2e1dc3e5cb9465410b84a388da373cbf8364be8ec3b955663090d3285835a77aceaa178f088cf13d5aeaae2366cb8ca168b91bbf21cfc8d98467ebc699e735dcf89b6ac1ee3ed06dd4fa32cb82d1b9d03)))
(br 180
(br 206
(pk 8 31 0xa36b9f42b03849bfb8b2f48a67a59af9f22d466e1599fa84597fb9737b0265a7e3287367cb9720bfdcb9a371632b2eeae4b85c5385fecf9bfb2f435965f288d692cf63283e4e38d6edf1113e78dc6570e98e6070dbc8566713c96279d0e1459864b2889b48dfff096b92e36d34302d4b791b85dd444658b5d0a313670390c285c9f6c70f1465dc96ff15ba8dc9f218283f9c796921a7437ff06c71ce8ca265d078e6a12febd0fae61f339e4d3730e07d1b144962199dd78c15a5ee95116ee45259ec81f5e91ced36677a309da6538a9d13dcb2e1ad0546f20f2ee59da1cf2c474b756bdc9de8d99c50caba46f2e8ec5d5e83e2586c0f9d025cc31172f41f5f8379f03)
(pk 9 33 0x65a6b7b848f0587aee32484da41b17caee3592b9963f06cf6cb84e080cce019c2bd1b8cb2d020fa2cb7ff26189db6ef414652594b9f218fc338c60b3e0675b0e0c22f98e13e13c8d64798ed35dd7f1a07d5bdc501301a1d96d3aee4490d67d050b92d66a9ae8d72e59c0643438cfc275a67792ac8695e34db1ac0d7b9c530da67b0983635b96cc349f659b6c95cc338a0ab14366f4e6019d68cc127deee31cad30ee15c91bd0697fe2833d6a3cb20aa2de62a876457248b33ada3ed2e55632497052adda177bd3869b4972321770c1769f7ad3382c9f0a2e11ecc1459b79f3851c2e673ec83ee28bdc160d99d2f88bb98ec47b4994658dffc8ed305bdc96277501e2ccbdb0ac37475305999a370d8bfee3614f737e59b2493ef707c46af41b3d82afcab436b79f57f142b933898d3a64346cbf828373a18ebd0ce5e8caf27b3489c03cf9b70e5daeeb1435de9cc157651e9bd0f))
(br 188
(br 123
(pk 8 32 0x69aec638b7cdf8a75175faa606bc50b6a8cba2aee411bf4de3847b50d07469309e3ed837f82e8a1b1a5d58a2a1c30554b917075ce5d325d50d58a2ae3eb49f0be5b85d667d3b4b930858db4202da43b83a5d0dee88dfddabf5e8830b36e15186da1e729a642ae388d99ff4db8c62187b6ef47f8217c1d3983e3c3385e0848d3d41d259b5065cd51685a4b731fbb43e2bbf56bafda6e885f0d6b985fd66db0575ad31666fe69c116683e38a25a4182eed2454b41f725d140df897413b42d3c6c07e0dcacb5297f239871a2ac3b94fc39f442d41d6f7bafd0abb574128543ced1efdaaba60f97506db9f)
(br 115
(pk 9 33 0x1a43f8dc7dea6334b8c8e099f7f69d7168269aab465fc8b138dc2d692f608df6b899c26e098dd166fe5ffc9aeffe882fdfa5bc20fad181312d26385f5a251a88273683b2fe4ae4d618a3128b21f8e1b996ba0d024771a85621bac86514d7c924d4350a97fd1a33b4285c13319347d598c989855f86117c7468dd6f689b1e17f25191552ac58146eaa24511ba05aee179278d1de8278304c6e69a34b78b636da35c1452e30bbc70dcff331aab461bf945ba8b4d277a38e25c520bd8f646d549b46510538a6d797446e6b4268fa4414c682aa30a6f43bbbd0f18646dae374091ffc8ab44c7434bd7528bce683b8bf9344e8dd5731ca0a17131178eaa77a1dcbf91dd6a0c6b43a37cc413ebaac71c71d069bd0e871e9dfb03e6b435ae651d08161e07f2fbaa69aecb2490fa14f7a6493ed70ba94a5df752289cb224f78b09cf1f5d547bd4d1ad765f1ec845fb04be8462c7b47ff35c0ec184ce3ee656f85516bd3b311059c52fea34590d4a0a0e89a77a4aee8ab79c52fed7075e284bd94471ffc15d1d7d85b1b469365e90d06aee1e5f7559a32c7b9)
(br 117
(pk 8 25 0x2dd9f06b4a8d7509432ad1964f71709cb44b5fd1e25a8c0d2fe5934b3ec90d39f731cd1a510b824b5da8f67e6cf732d3e4d289647e5d218b6dca42d07146315fd5e7137d53ab480e7e272228b9c44b213e7d8c5b8891ffd46039f96f3787718f192e0bdd905464f1d4a462bb16eb91fe451897f92cbfb72adf676e592e472fdf4aa6270ce1f69fe8a95627225570eec5155d7285579caa26c88c5ce5a6946975766487c27411888aec2cff188bfd3d731cff5e9af6fe69b985a27e4c8dafb3691c496e649fc12d75597e5ba69924fd28cb69dfa0764fbc9864927909f8fc60c7b506b732c47fc1d05f5b9)
(pk 9 31 0x3b572bfe34787feef2069964473633c8a4c96b343b8c97f31a0d3681034e6ffe504899144dafe1338aade56f697b07bffcb1681d9af2da79092febabb2e4db0a634788a8d764e057b8c4c64516829b9589924ff18c87fe577ae095945c8f371ae4f935bf05c6b10b9c7289fe6ef766f0b9c36f3ecd795193d52aa1829294c82c4f98e589d9af2132de3cf647df8452e478baed55c2e7ea32d7ef7551be7d0a9b684ed0f09c6445c3195d9adc65d1b8fedf25c4fa72b78697b09acaebf38ac925fd628d2355bd76835995dd74855ef96cf3e269a6d3720d26f0acdea9c17a6eb3e899f747ad05a12eb73e7e06ed35bdd11153b8dcfd43484f3e63b9dee63719447f1fbcb3536da2f59f058781bf6cb35cafc6947bd8babf8d3a634b6b345ec19da77a1e6b472a94dc250d11a60ccb3f5c9ae95c6da78d85a2cfcd587))))
(br 92
(pk 0 0 0x0)
(br 106
(pk 4 12 0x8a9675dde380dda55ac4159a0d9ccc3)
(br 108
(pk 7 31 0x9b42a0f81f0a34db7ad1b51254a438755bceb7a20b0ce6b46d8b19dfa052a223372715060e8fe07fad54c6e31259255dd0ab998e1332d746d4195677ae14399c1d56f64957709d5067c772f425c2eaff339c556f075553644978a8adfafef7478fec97c6903f0aa2c4ef71fd5319478d992b8ca6384c892c92aeecb6609f448b41bab846e3f3382de62a1307d1e9b0ec1)
(br 200
(pk 6 28 0x327d4ac5a7f99d1c7b856ee320be91bdf75a46fc5434e122f4c9c8ff23ef69473a03218d30e06f872eb69cce351dcba213f3b340d60da0e8c2c1f6c60d)
(br 208
(pk 5 24 0x38c3e072feb77b82a1aeb4c5416f6681a0bbf4e86f41577037e9c2a1376a3c64bd)
(br 84
(pk 6 18 0xeb39466ed73a33a4eb492bb9c07e128cc8a327aa13967da4b146cfd429719e2d534c58ce0d276e425759c39046b)
(br 68
(pk 2 1 0xbacd)
(br 220
(pk 6 26 0x1723763bf738a9152f4c646fad7973aa98ec4c952a9c975caddbaeb40e51ddb9c7e877b96669698be42a7d82c745a77e0fa1a59a571128c17da326d)
(br 60
(pk 7 24 0x38483699160322ada3ef4c353397506e182699ad769c6f7b90d699fcd235deb8cce40f0a0c6b01fb94ae236176d5fc411f6da3987c2f8db9a1be6c1ad6f1ff168d199079f2ef848feb4667c5de30becd336ee741ad0fa0d1aa34ed09c651cdbfce36682ee4ce1bfa246c3fd34199d3acd0be0b47d5bf577)
(br 244
(pk 7 27 0x820b4ea362ee3f97a07d1b20c2abb795c8fe2e05436a2d0d4de9d7543b85720bbf69d38a7631bd2a02d1945bad594a7f0de8354abce222f463856c446d65053380d0e3331c2b1e2e615ed2364dfbe5fff91b62a431b7348da772e87791b6a977da2f6c47f0556f47a0f1aab7c7dbfdd6ac21aa8452c9a950414177e868acdd1bc5ed8ab7a551eed598cb24abb837837d1)
(pk 9 32 0x21534e7da60df1b25750a6c246edf6d2cdba42a2e3185bd5bd3ae7478dbda5fc12ed1f8dc623369a1573aed54bbdf0cf1b69c7845f698a8cd629b7dfcef4bfa950d07c630ab9cc6e3558d26d54c57868c65bfdb42bb73379d4b720b1a41f4ebc7315c9219a9d2e9cf8d1a0b38dce3733b9209fc7be0b07cbb0dd1dfb2e5986f0163785dd69b59b544467a25fa15f711e321dc35b7c4e9d06e8ebb91a830d673269daef59a5d551b7c99f06f545bcbf44965c6d598bbbf4d93ea15575af216f26cd697e370303e7e36a8f4d5bc6d9d38633c7aa8c93ea175a37b2481a9762907435e197f50df96632aa191bfa255aee147f60ee0dfd14be3c723cf2cf8519e8c9f03e2ee1386b791f770ab3416dd6fdf9e3a35c632df4786b56f44902c150ae2382b751eb303ebd1b4fe17d4242a1d11a1f076bb97592446c3fd103fef04e8b5dd45aa1bd38a84a2c4e9d0c21f017e36696f674d0d0bb9b495d46eb46d6918f9275b025dbde8150297609366db10d6d087c1bd462b5e8b1e313aec6e3f0569ce8a3599cdfecd2feb10bbf1920b33ea3699c7dab752f6e50d469749bcde32eec59255dcb1854cd0fa5462498e3ff68899f2f4e6cd5caaa086b649577769b7dfc5))))))))))))))
(br 105
(br 217
(br 143
(pk 9 31 0x8f139b542cf63c354ae4a9d8d53728fdbe71cb62721b77ac4dd189ce60db6c735d698273a3f2d97e0651d4d0ec5fee2a6fa0e05fef227bb95d5353a1a3fa3cca54d728a56ec11bb16b0d50a1da3a6d5df7a751d8fb0f26f1ef9e654a8eabea98bdbabb4a8fe51dfacc2c836a10351d476db2f68c210f335b53b6233fdc447f4aac537aaccf5db75936fa6f538feb296e66074a80fb48f2b2c59e2e14776fab16f8faf723bb4b3034c950a950d77b348666f203376554e1711190b1d59ebf1f8b7769bd2a06d8db7465da3d2a5995651fcc4ccf5d4db34d34302ceb8f4aaeda6cd4d90dec63218b99e0618dde94203215a9b43c279580b03871182339cd368ec3581fda078ee17c2bd723a3646ebe339785e1d28fa8485e4e0d81e76cdc390fb643ac2648ad6c0b19e8d056eedeb016630fef3b546b5bf3ad748f3de556e0b3f0c6117d6715bb5ab6d8fcba825bcda9)
(br 139
(pk 8 33 0x2c033b2fd973cc966b7ab703b7d4edb07781b8e3d94e8784d1b07c7df11dee3ddac47f1f5b537a770a7f87dbe9133ebe5baf4efed08d4c9bc656c7d2b4a8854161ee31e3bce3b2c2bfcbb27adea8f8b53bbaaa6dd52b562b01a551cef47aec8f7e19059de0b6fa9d1d879cc0d7440bda0fa8f9de67b76791acff2db08d28b6569557ea4bf19ea5e4bc0323f2cfa0f91e64b5190b1ee6c0e3d95a5467f9b711c880f82deede871d7e5d4ee47cb0196c161446f906ea4033f19ef6b52f41e242c9919b9f37b26dd3eaa57e7baf8f65f04cb16c2a8f86a3f935b26df0354e82a51eedd62955d9b4d59b7c44d6140d094d8fedf509bb2a2f76ac5521f0ff616fc5b054db5dda6d4098e12955d8781c19e2a9092b3cbbe3c7f9f)
(br 159
(pk 8 28 0x6387feb334629b4c7e1be27dcf6d365c7b953786a7bd399f433185e5615b2d1c82065bee99f1700e3346ce19cca1a1e6d0cea37ba091d0dec99fecc55caf1ecd22adf2dc5c1a874160bfe2b7e4be32e8b8f853ac1f05479b542d354c1eab2ffb444e5168bfeb634791c9aea2958cfd6edd02d9bd13ad564f9bf961f94c2e431753a0622156429d1ad36bb5d49f0f3ac1f4e9743bde051ccb52121b6aa63997888fc7f66b7d96320b078cfbaea47a790ddb)
(br 163
(pk 8 28 0x42a2d5aa743b94626e157fd9cfde36cd1f6be2ddb88f8b57d9ac6417b1f59cb75187dd1368a7672d8529c5d53a3f174628fdd6d6a2ded9ee1f28cb462a5219ccba45bd9473a51b184ded2bde8cb6648f21d7c5b9bc3251c5f91b4b6b7538780f52be9ec26ce6f8b8642999df42f105bde22e320da1a8f3ec8eff6e8bd930fb06365ffbb6cbd0341f031532df15db751fda00e3637e77b54637cc90ce65322e3c4763ebe2968f6c0bb1d6cafe69461f3fd1a108483af21f07abeea1b3a35a81eb5e24741505db59ea413c850465ba03ecefa12435ed3a47a1b174f)
(br 157
(pk 0 0 0x0)
(br 167
(pk 9 33 0x7f96fee75b5c9f3bcd312a97fddbf53af2669be661197de142139a0536f63ac275c9e27cebb7a51bbd6cf43335ab33f96c993e9ddf1d7de8a3d939d6eca97528c2a741f7cdab52b8f89d767badf28a20f06dca279924d6d5a749f5d82f93fc1642ffaca9a271d4b4632bb8fbe6433e659cf28b2627b7ca63aded4abb27d975f3dca37513538c77cd656f97aa5e23f96b6e4776231e3475ef0168f89471e8d1fc5aac9f6dc63b1d71f4f68d07415de221f01f1346a6fc8f72cf5b9815566799e7d0a0691aab13c7f529c6c43cb1a9d198e3107c86075bd2adab7ba36a99cc0d529fedde57754d1ef758a1aafa973cc92f60e96edfeb38a886a3fb26e88589af34a505079780f7d2dc35750751b09a959bdef7a79d6a8c7f7b956ea8d54ccf0f178b3baffb1b33de3a7fb2894f2a67c35de326163500b730f8740742ebe3ea9c290de352ce3acc7d71effcb407c09e6d4e68d836f703f4c39c087c71f7db02bac1f040f3ae366cd3a1fd74619fed765a3b54d1d0348aea6918a6d621ef74e8e386db65b829ecaed049d67f92119c16be33bbc6cc5b90d4abef20d576947782c3cf74782d4e63c157c5ebd0c7f75b03)
(pk 8 27 0x630bd9552db6acb14307db681796b93ba38bb8160fb5c92428ce2d98cf6b4b569b6cfc0a2e5949e810aafa3c5e9b595160b0785d05b6dd69d38dbab3bd6df427b8e7f96873b7a51dad5b759e2ee20a4528ac6ec435dbff9400f90b6da6147f3bbe8fa1a89e8f27d9e82ed6db8abea98fe5fd4a3b0354427969c72f54a17df3c9b61e71c8ea5029f6a45a47c13bd6c89d667c1ea95)))))))
(br 189
(br 143
(pk 7 24 0xffa32109b3b345e54f66e52a7dcf6ea4b03df5b6b1699753a2a6dd6ca39bdee599bdd99dfccec98fb59477f47a3542dfb754cb76340aa4b2f29ee637d0b97f621f6160719859e225f0b5846667ac5487c3871241e9bdba63a37d2b)
(br 139
(pk 8 29 0x16275b992ed284d1d9ed1e4d60773a5445ab4e815b47d2b58953ee54ee9635f09f378a9f37e2581b211effccb278897fee137ede58fe27408cadc443e57ed40ea36afa357e0d975c42cf352193c85672d46774cb7ff51c42c8fcf0f2de884c736a366d87da62781c10fbc57e7b4dbb5d553478775882c0f329515af4a92f064210fa060add628f4dad45e6d54bdca57d0383dd4579f02b2c452a82320f5b)
(br 123
(pk 7 22 0x1fe7d6706c822eb1ff437341184164d06c56157e4703ebe055fb9ddf9e15ae8efa9f732c3ed33dc1f2f05f6cafbfc8a6d17ac5a62b0ae941f2e91fc82b7d5bb9e2cb715b766f294a53ee7b897aea27b749de74a98c2e5bb6d02ddf702d88b70b9097553595bedb6ecde3300f90e7c1eb)
(pk 9 33 0xcb2dfbccc85b6b7a05bdfa8897502dd27cdd4313a6f1a41e0e91b7d6590ffdde637b90c0b270bba28555302d7cdabf186d4b70f8bf9b64c0b437b7502a687799eb48ab8f83e559ed3651c3562a53e9b49ab2086379a197337433465e08a42ff03aa7462f1ffc852c12d7fcca6f589461433b728db45e0ce047726fc9de87d6ce069827d268d2816159cb1ea27817bc66642ef75fb269bc86dd3694c0a3ac657fdea998dba66db1385cf79bdf33f6e219a6f7d5bd65f3865beaa686bdddee727dd4cd9f0ba5562637147a39aeb75b00f81d9e0b3e2d8b7c40f4641a7a94c623bc502f2cf993dccdce7136a9eb1725cee8b3e14ebb65d2b0ff15371e099275a140a7f6721514fbcaff44c8173e6badb26ed239b57e177bd480a1847cc4f05d42bbca688f6533983e94825dc8df663ae08eff4aa11fce60d4343d90a05811c7ef295659cc89fcf96cdabf0bb26f74df9e193ee5af28c5934d90cf6158bac42b957953dde0b3adb98ce6e4b7c44356789d37bad52a58b))))
(br 176
(pk 0 0 0x0)
(br 203
(br 141
(pk 7 30 0x196ef5285be6596fa08290c3baddae5b47944528a396d72cbc548663ac5365ec82fbbc90e3a87c841e715bff3211c643ed30eedf14ca2d76da8d02f60294d14ef52a1c9c87075f8b62d81c86a50d4a27fb36829cde5bfc4ffbb77fa1dba56755b9648adf1fdda77c3ca82b5bbb0ad8c2b23edccccf6b9f8c37a71df45beb1617)
(br 166
(pk 8 30 0x29befb98a86f1fc0d09b26325e87d8f8b649038357bdb88f32063e8ac5c2b0f8fb0fcdf197d2c86a87bb2fe940b9561bd763faa71e06d952a2beb303ebd4589b95cb357c2f80cc723a1b46826a3b5211f607607efc195e9f60bb74065aad89d5f2bf0eda109b664a30db4cab8d8dbe287d956175f9ec431e2f57e875b8fba991d97a8f0f3dc5ecff95607edf3f88060bbddf54a32142f5f56ec61f68ec884e079c7228a6ea6495d0e669ef2cf35f2d98e54cfce17d6b953032bbe7a2cb7b2964a3df386ec5b9fbc81c5c7d0a1623cfd36db1907c328f29b2ccc0f69afc569b07cf6cd23b7c7e057d156bd01d67dd0accf1601b696c674f)
(pk 9 30 0xb611cf38f3b841642aa79639f1e0cf6242afa74b6643253137b3b88fb22bad1fd0d64c33dba94cafc0e170598c9564937f39c27dbb165bfde33f85537132776b099217595d4e3a940e3eca98c45be7e3a9ecca972c675294e8c875d85d934347f7bafc7d3b7dd0e036ea947fbe27bf7bfcab11e153db487368898d7e0b4e85d5f4def707c8a2983eb844c8a4d36a94d2471881dbbd183a8707cab39b359fcbdd7e6346a84e7c536b521813c4d20f98ffd76b76ea94a29bc2df1e1146fa95f21907a959c63eb4a31700f46daa7b26872b05b1589e8cf65d52a5467845331bc9bbb3889568701a9e5ee2dab14782dc92ef7cb71fd1e0b22477b9e59e8101bfc461c7b0719e8f992318d4ff659090b87de28f2c98cac672981e7d64dfe220da755dcff6648fb58addeee4abe3f9915dc16447f7bbad2ccc90bb3c5de940b2f00c59594cee9de5d1f9359b5936ba3d0d6d8fe67cdeaf89d62122983ef7e705d6c36f108b38feed0585d4b4614f71581a3ec64ab4347f528891e16176e9b5c2b728a9e033301d9253a9bcf6dd0b8155aa950d3691f365b8b)))
(br 210
(br 141
(pk 7 29 0xc9568ef786ae8a8fb566d529effe0702e54f7b76ebb57ea980b7ec6193f9bb05627f82f12a6560396e2cd77bac73ceb0583ce66d07d7e3f16a2decd7f252bab756ab165bdd6ef22d13d533dccf0b52ac442e2645e65c132de43c7d2b20838fe1cdf17)
(br 166
(pk 8 26 0x51daa9ef73252ab73ea3a0a1922de4742609bd8cf6a3354dc2a36f8cdbb7cfa597b826669507c32f6711728f850b04d564234db613b559816b50517956d34a8ad6e172ee6826bd51d77035a67b475935b8a60fb35be54fdc2e2b19ee9c46faced7c531a6c7d5abc5bf2a67f00eaf90966158bb265b05018cc1edf668bc7f54cc65adf97eb56981aa57ba1e6db40e8261085f12254c1acf77b4596dd60370a8da62fbf14ff16d4656e1bc1e8d11854196685c06168e8ce3f8fc067de12f42f9751a4387cb60bd19647ba9b6d36d3158d6b74dbd1)
(br 163
(pk 5 22 0xbf7696dbac702a136983eed3b5b53acd42ae8b9d534dafd0d6ebe8b7ee9517a65c28b)
(br 121
(pk 8 27 0x7240c5f87dde01be8fb0a3fb04efbc2596947b5597f62591de665b6e965634f54c01f79ab67e2778fa06311f89cb6c990d9ee7588b8337ded090fdc20a77aadae671fdb6cf62f5b83e07efdda1752aa60ccbd374f2d48a9cdae9b3382ac41f51e7fb8147d337ba340e1619f54ab8b9dcaf27b51f475d15baca140a73f7b848ab92160285d29dfe28167f67103b27b663ec2a51ca8fac639ac8145eaad4a0b4afb87b529cdb7ee9d19a8fb8f81a5e8fb5bcd8bc45459cf6fa77ad18e0ba98fe33d899)
(pk 9 31 0x649c36e2219ccbad4a9c34a17698fd7e385679e8c3fd6a3f5f97beeea8eaa68d4a83eed1fe8e150cbbe1c7bbe9157e0f738fd0a80dd6b183dffc456d5f7cdbfc2d31fd7e5589d4a9b21a1c07379c419a33185c07dea99359a5d1fd4f5f83b3a0cb3bdc31c1f2adda429b53deecf7d78abfb1167a243b7cc90b81affb02aa99152f467634a8fe0fb3426f71f4f75bad80c0e951f48947624d1fd9aa9f0a9ebf6d00f7d5a9916b4c068b4381c2e9bfc8637d5f998b17d2f01f0848a745eafa8fbe88ec621eca2891cb03c450e33bca748b9633b181f43ffd84ef5b03964cf018626390277d77877fb929d6babea3e1e3fadc9ad62f72d8bcc863bf05bbcce1d6281725ae59699b426afa6c7f3f6db07496bf7bb7c1f1f9f466174e96c0e242d7bc0d96b76ba7466afac4650d1fccb7b1383ebf7b84f39aecb3adb2bfc66bf03b7c7eb773d18e233e79650b21992985)))))
(br 141
(pk 7 30 0x16ea6a558b75ca432acd7eb03ffd96650d35c9c7f0ae0a6d9abf76946666b9ec1c3dc4aa656da0af89d5377f1e6b8cd8c5118cb2dd5fa3ccdc47fde2d8acb7f7950f77eefbb35c53cf03e7136a084dee6317a74ab6d9ed9ecb4a915de0b5debf90eab73a6d87c5e1223842162b5db6d3a12f60f478fe1c6317)
(br 139
(pk 6 26 0x19c7e455530596d96ff07c1158fb7958905629d36a6f036f81f8aec1f4d84207c18f177dd9abf4a80fc12f)
(pk 9 32 0x35d836b54e83bf1067894cb65df781d378cfc2332c41b0b37c4d9d537450a8feed4351615afe3c332a2ccde3f6585c9b330cfb867de2d66f84e12fe3c1c7d1fe4c036dcb77d43537bdd651f81d1617cf0c988df7d47b86ec23faac5cad581df471f85960dadfd768b18859b69b58a741b45b7752939aeff04ec53785d6b536f703eb52b26afd6e8ce2ef2ec1c4e01878fe5dd3db44785a941b5b81a137bac4560f9b4ab76bc83adb4d80d4f2f2fc7e172196d628e82f1eed2adba31e7ba9dee1bb166a6074a96255992c44ea56d84b7486558c843e1b76baecb7030ccaf11eeef326fddaddab594e32aed72962b2b8f096eab384fce1589b56116838062e47a96fced330fd628b5956edd2d956674ad3c6fb18b69b6afdd760fcdefa03a9406bf19a7433eeb10b8b37617d64a98d768e936fa59713a8427157ed59a0f1a66d9c6707c0c2167b8fb8175331cb6645d07a8cb29571179f9b54f26c077e5199e63714dbdcc736966bf06db76a69669c5745d0307f0817f6717d7c1ea99916acfd63f96c7ecb45bdd2a0319a9eab2fc8f6d90d7650abdcab2fc3e13744dafa38d1d4c8f9b037ba6353c5e10e695c1))))))))
(br 189
(br 91
(br 117
(pk 8 26 0x53aad32dbe8064f0fa810d48e0354ad59facab4675f3847d747d2a7dcab37b9d3b2279384f4efe4675911cb2562dc9e2bcf84f26f31935e506e22788a8fcee675ba3dc6d723cac2b5b2ff930414a5964d3cb795496abaa3392fa529650d77f69ee4329b88b3c665f3a6880ce4b8d933bd6c888dfcdb67d6792bea5f88b4dc953d52d705a0ad4a95d23a8ea83e07e09cd533c540ff5a86964c94de38f46471bed2f2559efea32cf1862165572ebb9c9bdcfc486956e905b4c8aa4132fe7dfe04e6ba11b5cf1a70416735a9d9ad41ba32eb5de4edbf08f12c3ce73d4906ce4e259cde7a952df38914de2b5553c26e39db9)
(br 123
(pk 7 27 0x9dc43ae8c9f59f47911751ce2efb09c3d626f934f5c819b4684296824d979cd9ecbb6d372fde37f5d9194781a0da1d4f41b3e6d952ef5c447d2c8625989073a0b3e6ba4579106649bee4efe133bc9c9e56d8c605ae6de98793b9f50641e7cdae77599d7ea94ebc935de0b1939b5d97cb0cb329ddd6db35c83a4769be65df21f3bfa873cbe9)
(br 115
(pk 9 26 0xfcd21e9218c4b911471789e03f66e117245c4b2437d7b0ce056a2c833b922e65c8294cb60393bbc1901ccd3b84c5e477b18f58e3eb4081772637138f5aef5a83e74820ba91361663f48bdc5ecb68f2de9089c15c4c470f65c3b29bc4f07c9df2d1b5aaa68cb954a6c17c82f05afdde534ee0cb48624e8133d0227b953d7ef6b52a5debf9d03e73279f3eb0c48132b546c4f2492743a4ee66178b9316fbac66f623e0ead44c3166f909d02eb7921a8f8ac5efa334a6f2a9159f56477bda0cfaa3198bc3c0f5baa5519bcc686b5056a0f3f6a354d5265ef84fcf4791e5e054117838fdf90a49c33d591fc415d53c20fef23d90c6d6afb1b30743d9131789c279d4d9103cf62f41b8dc2b7a43b0a364eac9c30f8cee427ada699771f02c0bed54c64c72873dec3ef6ce937c2b5398161e67f132e0bef01cbfcd1ec5e166633ded9a0b178ae087c8cc4e15cb202b6f6bace62f13468cb0399bad7247729e3cdad453138571ed3b02205056224954d1eeccf7e39cbf1b3126e5bc331fd5572835faa72e31c5e9c509adc576b1a0391d0a5b4796f4cb2e3146aa5366cc2165d6a332387818c6c2d7d8cc4f46aa5972f16c4fe1a3d7)
(pk 9 35 0x531bbdf9f416f9afef960f81c44264d7383d935b9745eaae1196227341588bcc996ef6983d3a7ecbae489250273a3b94ddaa77912935f2654f09026207384455534aa6bf39393ae54192c6555c2db07c38e6cd2e81c3eb60cff56983dcd4672e69fb0391d044f3eaddcf962f2eaab8694a526a75466608b3d7e324b82c996462b719a74e8a94da21c2d7ee20a456da046a02f2d2f99f3605879968e33ccf1904cc3307f78db3a02bb3435daa3f96876fb8dbae20f54fadcfb9c5eaae13ad1bd8cf99059af52f77660a766fa10f6a34449a299c76edb3518c48eaae1f23ceb99b84c6f77147b9c40d1b9dc414c97df1a9e1334b6cdb35a70f91a75c0a8f679358cb7c5301e05e5c242f6790d9aee552ba4c6e703a05f377b85f648b1b35e3418d5b53850c3d9987ca7961e12fc85d552e2b19d35ca7bbe75b6ba21817c271f32e30c97bb4e3cfb7c0fba73a385d759d055b28c9c8d81f328d67867c6474ebaad72ca7bbde47f54d1e0b716e9759e2746dae3267faac4b6a95ab9f58eb332842915becf6983d9a4d4389c443de5aaa8e08a5e66f1b5ee0f4eb5ee428c1dc9d72b))))
(br 77
(br 123
(pk 7 23 0x753990c8a6729f3605638290a0c55f975588ac4358e108558cd90ecf04f4d9b1fb736d2c50dae02b1d064565c4beb9749b731cd0dd794839bd1862b6bbbc624318f360b6a3c98baf58b679e2650f38b3ddab538aac6545bbc2e2b75a360eba52cb9473bcb68b6b9553417b938bbcca4de83f222cdbaccfa3ce8d79b2f083a7a1dd61dc868f13c3c8ed7db22de5061f)
(pk 9 38 0x1b6c95bb7d3607398bc1e3227384e6b75ff946ad4960da6ceb5f09631ea4e5d458a60faa51fbb95c418b3fd4c81cc7d66382594b6d5f5a8bdc3d59f4d9cc0edf0789c656fa63dcde4795a748a4722d34b94d12e90c5d21be79f18ba92d3a07179ec641e457089f5d9a0a8702fa3eae577a689f52a450b81cb2292589a4ba1dd207d713785043214294709ee2aa0f2b399ae2b8b2750ca30f8a3ebd6b628d57ab5c86662343cf29a1309f3a07b97a96ad7cd02dccd746b85dae27309f4904ad626ba770a77aa9981fd6798b1cc148639a688e8ad703f2ee8ab7a741d09b35d21893bd92a1f2c5caed469c70cbd8c5379c338d8a69c36e2d9af6ac72a8502999ae5647a302bb5d74d11ae9bb54d0743b88a6feb89823460e93907d4f2afb5d0ea798e1dd2a47e929e18abf9f9a37e6888ce8159ad738ad4161ee664ca34d54bfedd20e89c6ccf2271a5aba465974a8622629a5bd365fdd64546b340f7361946a79989a951991dd43e1cc88acb2eb6e91dd53b163dc6390863469b2c83a9a9dc8a05d703ccdd690c5682955538c58c3768894dd47cca62265d670cb442827caf9bad3986b2ac9cd7cd7bb967))
(br 106
(pk 0 0 0x0)
(br 70
(pk 8 24 0x2089fad9f20c3a3667dc28a4706c5d0309c265e6932f6c034d32c4eeb5b1ecba65a687c5b13da8dbcba909d9603af8a621a6d6aaf96d96273da75cf16cf82058351d25704e2dc27334a1c532da36ed549c72ccbcfbbc65c587c4d2fe41f2413a76c67d605a5f159043ee14395bda4537b2a5cb3a01da8bfa89acf06965f2286b46d96cbbdc615f8bde2ed7554ed5de4ecd9d6bacb982cb1597f13decef79a9749d5e43e5f80b3aa539ba48e16828f025b30b9d42abf479deba4e30ff954c9da909e363ca2f53cd7d6a8d2f1736ac767)
(br 139
(pk 5 16 0x5ae696c8af20d9cc1f1cf889bc59d54fa437506d373a076db4cba41bd92d9f)
(pk 9 36 0xa65ec8af70ba6f268f95aa348f9eb152b9c6227986b0a74e65deb179d22985b4cebef33ca49a3dc5325d5f58a3cc64feba75ceb7710b9ed4a9bddf163dd3d9a698ebaae3b95da4bae56228c639e23eb17dffa40be75bb5d2a27cc325ddbde5514d7ce969adb88ebaa956bac56fc63dbb4c39a251abe9a528e6a37cee489473a2fecb6659a459ef72a3528b2659a9d298525ba78a5a32fea77961f2454de2593c9f69b349ad7e13aae45ea342aaacd05745c25677946d70b3322ceb5f6f9f4144e8d8c263b5c0aea0396a45be279f504c7af82190f95187c239a31d075f3c9bd5188b411fdd6e52ad703a3d1c86e8ab7afb66bd80357b466ccb9059d26d3a67d1b0c519893477ccf7b5bb8cb679d58d989e7d70917d47b559869deb35e34662f09cf29d2fe8b2ad9bca279cce503b24f5f2ca75176a2bee34666bdf482e7d7696caa659a5e529ecab2fe433991dd6b963843625c9f46619990a3dfc144bed2e90be5fce893e3a161d664625ba34789cd7068c2432ac6b93e6cbf84f6a13fca6f4588ee6cdef1b40f98e67b4b992f89b3acd469ee5e8f1ee6c6610c12742ddf4f67))))))
(br 176
(pk 0 0 0x0)
(br 91
(br 210
(br 144
(pk 8 33 0x5cacafc7f5b82cbf86b074c36735c3c06998673aef167c81e7b26c17cc65d9c49724e33bc55d4333f1f6c24b07c2709e6cb69d79195b6d307d04164b7577afea88e97f389beaf24ab6a104866c162b2e90dde5b13a762cc64e97f398161e0f87e5e715d1557486b4ef9d6dba2e94b01fc94e908193af223bdbab927bb1aa610e7937de3db8a82db208bfa473d716d7473b5eb)
(br 164
(pk 9 27 0x67bacba0f07c3551b8f887c4fae7115532ccccf10ea956fd9c67b39f5c91125b3e8771811cdaed32ae69749a8774445beb622acb198da1f62a6798edf4dafc8eeb3383e0617f36f61d19c1a81bacb50ea1a5b0df3a7d911d9d96eb0aeaee5b3686b0a68de4660f8ca7e02b7f6177598fdcea543b3ee8ba97a8b2e8b3032394a97c44903d66b617fabc225f4ef583e7b0287e0990bac32ef416751bd74ba23ec33a6ba9c573a2daf6a338fe341a9649f528fcce8c7b3e82b3ba96dbee76b9ed96034e879561861f9e5997486329cde3b3421137441daee16190573baa2dc2031aee7123f2ac6565dc2030fd75167307cf7d664c66530294864140633cf99f6e82cfb0e12f90832fa942237e1c179f14cced74586572928ccc8b05e770f1ff716c5be121b2c14e66719b4c59ae9c21e4ec39c3e4331cfac0e6f)
(br 184
(br 218
(pk 7 23 0x3e111ab5671c756e4235a06915c25d7b31c16cde822f6e65d749788e8981ab731d1bd1fc45bc5f468d07faa22cfae4e3f1cbab73eb34c79d053051d81ab71132cca37a3fa759a732e8de17832f70444ba73476cfa36a61152e89da82372073c549f7259f050be37bda46f41d2ea34e6cd1905cf28d1da0acca3bf)
(pk 9 41 0x718d66a8cb31ec753e93e6b89fc6e17382adc0a66234643238988b79deaa6f1c82246cc446f25f72f84c86870505bd7e62a6186fe4103b92597382bdb863ab2bbc7065a2e3b0444664b05bd657577449408d613aa792467e1d6e8682aab85e386b3388f92dbac181305a34186b3153e8a9d1f15776387d13415fc8b74b9ce2afd96aef1a22484b5c65bd99f27a1dd51af1c965b831ed8e1e1871acfbdc359f5e3f6847137bf9c21a87471bac6629135ba04f7f7487c0f47566099ef34328f697dcc84474f665c25921c8a2d6ee75510f041fc6050f827135fb3edf3d83abd20e691d7d649116f3996737a5d04c12f90826647f1d0cd4c8a63b265988bdc31aa19454235dcd70f05a33dfddacd2e83b3a078356ce8b8318d185765bdb97c624bb5e3a34bfa6f4f7f46f41d399759a0f84dee59e78121adca26759cbe421acabd4e2ac2a520c9ce1328c45b4667bdfdd20e97f04dcde59619424061e67e68127e323167c14e6268780cbac317f54e757f6a09ace3363a273a59ba865a3019cc1f2f))
(br 214
(pk 5 19 0x56ef54a9bcc68245416f0de22ed4daec82a1a06bc5668feb1)
(br 200
(pk 6 27 0xebdb519658e716d158886b41178cad334d46e11b33d9cf3d1ae95d972fa97248cc2bbac1e2b3e99fd68bd0af68febf7397f1d815)
(br 218
(pk 6 25 0x73ae5c29bc8b8d9a4beb53deb265e8ac5e4f9f40a6dffb02a1bf9db7eab1559d0ee3115b901b267bd6385364a94b3474599941)
(br 38
(pk 8 38 0x36a6db60a0358986f158e6d1efa5d4e28f79a0e974a30f2346b28ff150878e78bd1dbd6b34bb9e2b7952da946e29bf717b3aaee66c7418feeaaaee6dcf018cd4a0a1bc56e74351d598aeec73f8bcf7824df2f858e5addcecfcd7b80dd68b51df81509e2c7366ccf7b713340af6626f34c9da6fe031ef6d0632f871b574a1a8316a6c1f46cd4e9749b7b72b9668eb97c5ebf02a6df901d95ceb4ca050284fb92e57a70997131937ee18ec371e5f3b5c55e466cdbdeabaf3c5ee72cc05e367a8d16eb553180efc0a8f705150ce5d61b8a2dd69d0de59a08bd5623a45505d47e9bd2f516a301badceaa37f71bf8ec0d)
(br 242
(pk 7 25 0x33041e9b33c1e8a974831a0e9ef5925bef14a55ea2d8e82836f8ac2f41b6e552ed95ce6db6983c1db51caebd7d33c7b41b4ce62f2e8cdbe3287e3a19216150883e455a6038ec10b6ce817b47318e455da43ff60547684f3d045eab2df3435a7f)
(br 180
(pk 8 26 0x31cd375ac7037b5b6d59f795d934d7f324bd82134ed4dfd92d765b40d4546d76f2f87e5d7599d7646b0bbacc6d3db4cbaeb469cc3e03e425d8e87d38a966e96d821b6d43c01df5b5ee331dafc03b688ada8ac8bb92d4d5b69888bb503f6a359f00eda1ebd00dcf5586bb3c9a03dad18248a2c8a8f7f32e0bd909cc2e62f56222fef65b07db6ba6787a3467bd83f3e4107aacbb232e9a248c719f5ca1c96da26e5f78abf434b55e8b64259815b1d0eb910b684a3af2e5f5fc641e0e9573a3681f65c1db918e1eb5518bde1758076388b38ce64d39d739ad2083298fdadaeb476c925fd1d0bded9d03)
(br 110
(pk 3 3 0x33eed34ed41d)
(br 208
(pk 6 22 0x3a6156983a5fd7ecb419fbcf31c5eed8bd8b01827d6cb86fb507a3b3ac268688435b95de2a153d83a2bed588fe822f)
(br 204
(pk 7 26 0x538ee5d4eb5f49643b221375e790ce2a95cc6cdd232885cae8e97a2f518a3eb5d50245c60367d9338cb5d5c216dbbafdcfbc2d34de8779755cb2d9f01b97cbacd37f1b6fc663287bbad8fc6bf5e88a87a95cae0540db5074b9854e3052b)
(pk 9 39 0x455ee1460775d191d8e9bc4d9acb7526c8b7afc138304f6c064266b9a351bd074ba14d9f43a2cb6eb725c27bf80c5a8de9d6baeabf8bd0f04f4c639adcf1be5967d17ee5d73aa80c7edb758bc1ea30dec92eb566a5159d68d68cadb51a941d7b83cfe7bd3dffec4766e0828fdc62816d9b7d6cfc2a14b1a3a8719ae456a5718880c97c85a673178fe5d38f84271f13e15727dc2b8f7d688adc8432de3ddecd697674c22ae70ed06e9518965b8bd4621eb6fcbb2379a7ff65e8ad4ada166bf210e80ab77b2ea8c5ed3828d0f8da0f82a1640f96e27551d708679c0edf03ed5b7c068760b78cdc9709c554afc548aa6f47457d68886f8541e22dee5702ad32e8fe4bef14b38699ad304df5b3e59aa99d1d5cadc650deeb502daf15cd1a1f07b24b6d464be3fd881fcf7f4de64bdda65d07b6e7a0834631efdd6ee3518bcba06b4d1a0ec763dc8301c8fae2d63a6f43a2dd6cb7539974c92cd65997a0d5fbc80f3c3fcf9c7c4542addd6590dedd3e99a457ad33e6f33d66336d1740d17acef2337501dc99a1e328f7fd315a940aa3b41b5)))))))))))))
(br 113
(pk 8 25 0x190a40f32765f0a0f9cbf5319448cf1a731f7c81e0603c39c4fd97ad583a8766b5cb69a51b7c9e4de3edbc582cd189327a9be1944b6d9a7122a7829121f34c8ed7048843e06719be0a7d672c888b34f7b006fb1609eb048b399ed7ea5718161c07ce6f80c521a9987e712dc4852870ba547bc99fdeb16b847ab745582b8ff9e4107c2d1e225bf19c359589afd68f6f70a23707de6452df68b097cd6e69819eeb6a252df97ec6df02d1edf7199e7c3987d0d377dfcfa6f70ca3edd332c99f9be314b922733e148e278e182a6f7244fdf87339f4f703147e415c646e953a7b7d97b96f9a5913cc8169e7191bdf6e96686b8aa647724fa0a7b66f13baa74171622cfdfb91c863ec1f67b3414b287e7b9)
(br 137
(pk 8 25 0x6e8a47f4789e8215f53eb926f9987e0e45a3c2c3333ab6fa05c90357ec9b751e073e9b4539e1922630a416433eb6c66a317bc8ca3ea86c640ef22964c6664c2cf6cf4d9cc625d17aab3fae324f79a7515879461483ce81fef2949c0752854de093efe12d28d179cdf3028390c569dc226917c11f6fca3296a90cc64f1ee2c7104e7b4dc8fa5945ae6a613fbcd71fd4add0c6e45ed5bb516228f318ac3fb0a6481f629d3481d5315c7d21a9d79518bee5ab0366f67)
(pk 9 30 0x2aad824129ace338fa12aae3c27b19795293a0626fdf52b89f9547e652dcfa9bca4195566f0b5a52e37bdb702d059cdae71fc58b70b02ea652d3cfe330656f264105b88c77364c6462eaa53bf343c89921fa8cac31088ab7db3b8c4992e25ad2681847c9cebed6fe7e2df245615eb851045b679f84c5231179ec883f0e257b9174e2b6d77528b3de4b78b2ddcc3fe3e2f6db344196ed6879ec3f45ba87ccf5f7c915ae57e33cf86739e6f70d4ad5b8be90784cf9bec20b6e8cf4f6adc493c55b608fdff92ef70c64f390c4f70d5792c22f76aa677f6adba0b725c2e214ac3cf721eea97316ef6e9447e27b8553712da68c933eb83f5b0f04d6764ca572f2a50a73b19163fcf85b0a64a94bae1ac51a2f66b796adae636f90dc2e2db13c1ee4ae5cecf9916e1c9cdd3ae7c831645d1ae47d9bc4e58573ce33878fae70a71148c41ea320fcd9f75223347209c4ce560929327ce73910a694c670f18a319c4b89ecc622a513c13e9958829a50a52e7c668707))))
(br 115
(pk 8 31 0x23a5e2ac055926c769e7d10ab7ad4f2ab5f2d4fc57cd436aa0cb5e3e1ac12bf9444920585368152ba9e69458c2b174e780d1bc6682f97331ce9045ab737455bd07c87c66e7cd8823f3e8c26382c8f5f72ba3a8dba89f882417bcaaa7a3b3a7b2a81cfaf9847a8f7ae744bc5283c74bec151ec9b3613e54e182a3c7f75a86a0ac40a8bc17be08838bc530889193ea54f3d78f85227f78164e164c7cf0de59a097a694768e8feb107d2a8f15caa4d9be8c2c825a49aea4de859f4e3951f49dde678af4603b9a6f17b37b40a6793d93a373ccd59aae2274a71613a388e1795b9)
(pk 9 31 0x1639f1a3cb64776f5055bbeabec2f160d7b53451a436688e78fd2a6afbc5e0702bbbdbab0b6c3f17112d956b15f7552a9d7692e6371e7c797ecfa8dad52bbe025562d4a27b97394ccf139ecb2b5d7055b9ee47c13992ec9a5445da5909d15365587fde45867dbfbbbca31739b37aaca82a513b5d2b9f029e7fa81d6aafa6ca2df5954ae74aa198cafa8c5e512dba8a55893b26c9aa67b6ccf62f4ecde024ffdc95d924ff64364d9aaf8b616737785057755ba759a9505b9088487e14e6afd3c09aa595ca554f319edbe0727948e375409c74e8776eeb78b4af133e12a52ca6d9a2f25d5505724357d6e0a6428fcc740d28ad4ab76b7462174e9768632458383e34ad8b615362f5514ae4aca30d2298599f073f4da6f15ae54f21998cf03d1914e6277dfc07f27ec6fe789dd5d3aea557c5630836d32eb346b9f992cd2eebe2f36888aeabe69d2689d1ebb790d48a733db35d55f0b1fcdaed3f6f9ac46106da62b8e956164df072d89c82fa2b3f528c2b12ac1b39975a6af88f109fbc8e9b5cf086d17ce9ece35f87)))))))))
(br 166
(br 164
(br 106
(br 174
(pk 8 28 0x12e1ecebd5ef847d47b451ee9244bb8a96d0ed56af3925b0a11bf52d2de53984dd21529b711d8363eda611bf6ade0a876ab2d92c2fa5bcd37eb48c232cde8006abe5f4db840de86b1d9090ad6f57828fb598832aa37ab3adec926f90bf4d5bde794f29fc31fdb95c617fda3b30df487653d567d5785d9ebd29e3eceb7b6585d9259f30d8c25c285dfeaf53b2edd5b9f40dea6cbd2ccadf9e32a37a0be4935a11956af109bd914f0d9f1be46c920a8979bc149ac449222f63b08d664ddb8de23b7d6f647ec2c7414eab2137ffed979708d8622a78dca70add3ea3a174de8d6967522a40c71cc8c30113b924d33ef93e5e9bf4e5925856974deaf0baaadd9e18566018de06d148eee91a3be24dab78fb05114b798cfadd6f95aa97bd)
(br 180
(br 141
(pk 6 17 0x43d718f596444eb762b25c7599e3e71fa70ac9e0b9661c0c8e759f8dc09339631da62b06daf5e7b)
(br 169
(pk 7 22 0xa525321bc16170941f81dbac84ab70596c2e32a19343230a1b2cdc8e7b24c53518fc9ae4eac3365138025b46d50cc09ba5b1291356432d8b336e78030221df064063b13e27d8ed5b4d47c0325754767b8725c870880aa92ea57500436ebaf)
(br 188
(pk 6 14 0x27c640c2f610caf487af538650e4a368942e5eabbabd9dd40c9f1f90c97050fb454ba176e81a020e39badc036aa7577cb3d8cbd369)
(pk 9 24 0x2500c64c2272f5c92ccc90522d082332ab6f9c7e8f92e0caac8ee9124dd1ba648d0e4b80355be9536e010555286bc55558aba1699ecce4b197fc2ac14355b992b63784bbe3bd2cbf975dc0c92d4a863a32fba7b11a9c6e926e1a1c4f033d9ae0212421150aa925b924d3761d37848ada703b10eea6bce5f57b74f69bda6aa875989b9665c55818acba5ea1cd376401276d1568eaa85de852f8f7a06f74434de7d056adb48ec01218e8644622672285d37abe840169061a12f4b35babc563fb06ca1ffb8d3d80359e98034396d5bf755dc4aa3cb08b4297cdce19be642c7d8d72c99cf656cb3862b3862595aa856e8185b034b8da9f37c140371e9ce1902125629a9cf6a365acbab37c934d00670d6cac9acb6ac9f6e9b8562deff24df1f99e6f016b6d592ee48c49f1f64410c0c9acbd3bf9563e959d7c93569fa119259516f3ec2309594863ed14d5ee89f22bbe5778e81ad3b75bed5accd70fed9c310300e8f9649f229564a64327b27037d28960250be9928e96400db5f4ac7daec86566004dd423214df9bc012cb92a333d511544911d909662f0e1be22da0231f2c424726a1cf6d329e8d422999c4f5f61))))
(br 159
(pk 8 37 0x62e1aa93ea516bf56eff2cb859a16471fb673f774ba4d1fb7b2b4cd6d02d0d9f14c33963dbf4885c71f33be053f2926bcbd337566fcd942a7a1538a8cbe9d652a580104918cacbf45c214015e91c9b65d9c6d50be86e1bef9aece4f986cbe4dab3afa84b0bba194fc2cc960d14307570ce289242486e528837ae9b59a1d80e68ebdf197b1fec9fcf8465306b190de7bcb1fb4d25180ee851d8c4e2a38a9927dbab73685d5e62acba1dd18a73b3a1218fc1617251481622aca154767d53d0ed96069902d3eb7094882cc956e7d114b65c9f70d1daaa9d4f1481a5eb56ebbafd0d40c6fbac37758524c7bcb26929d7ab3ad2c24c955675f567c5335f3547c9)
(br 171
(pk 9 27 0x51bc8add652e92fa8f8c967a262add3e85c21cbbfed0a8010b70c9f5d82b742e7d7fdb2e8577cc6476ab3fc9a09e7e09eb33ba93425c38190c7d5b1bc22eb2d8c3d5b3ec542132974e11fbdb35fa3ee5dba3d8bd096e0bef8c70b64913ef7a1bd5ddff637c2dc301b3ea76ed09d10a16a0d10b06d06dd699effd6633802b3af0c550e4fbf42c5b53accbb0a7150b3b2889565eaecb677fa50c554e692f5fa171d8f6fa05dbb75beaf1bfb315cb86f6d3761d8b28098aa94b2754fbfcc614aedbe1700615579d7ac61d19d6f67de197a36b86fffd3a25997b4e02e945dcfa4f97a0698ce1b0cc87bd877bb9e339bee1949240919c738a4318a95d565499c2dfff156441aeec0d858b3268b8b430b97cab4d8b57f034183f3fd35e4fd4b111685c0d9f14d0624397cc4fd3096c4ecf35d420a3591be7d609fd4b75e09d9f6105c0c5984ef81b4d8bebb18644eb1ac61fcc046eb3b85ec94431399d9b4f)
(br 216
(pk 7 30 0x407616fb34030a6fb3aca67d64d34fb2c945875e0c0bb7127ba470adbeeadaa50d4370195601a91eccb81948cf8dd1a0a059b32d336e78b50b69aa574039bc254d0b99a4d339ec29d597a2b25f7572fbfed1d836d350d7803fa1bd3ca912bb)
(pk 9 29 0x2ca1f804ce65926286ca06379428a32babc9f2c8f60577c7f6a92540ec586843562add0badcea558296187db2935a6f03115bbfec6d37f15803fb2b737c1a4b72486cf139285f0ace3806846f33dec7b67c0664bda7474a73e9759f2ca1c3203195c336167c653eb85062694d0b3406e79ef51d2ca7d94eda2dd2c494611837b0b0534e8770b742f9f42e1159669ec8543d89dd49b4f4262a17579297a3ed1d4be66942744074e16b721c6f1f630c2ba73eb6845ec01c08ff3eaf4763b08fe8fd53efa84644e6fd7d3ca726c22b60605d570e4f8ac65767ed78da14b0ba92d062989d96e15780624457b5947e53ac863d6439f6fd252be9e0a9cb4d53910953d5a7ee7cbb9753b8637bac6e011fb850e0df6e62a4f852167b6e8df1bcad766337ebc05a737c959a871fd94df4be05af47da3a16e9cfab09263f37fac05a7670098dc2870946b755e29a10973e051eca73c2967d9e0b1298ff75c0300d193ab380c025b254761a8f6dac98650e9636d4a9e7edb914741ec95be4556d767c3b))))))
(br 116
(br 99
(br 159
(pk 6 22 0x11e0a27bfcdcc9b3b564d51f327c905aaabc0a648f293b301726cedd1957baa5c2b164289eea25e8fbf5c94b02a39c2bf27dbed5aab92933fd974ee7bcb2ddd4331e532d7ac0de43d1)
(pk 9 26 0x590575a7d5b86f7e5e837dfb3cfaf7370077dfe1328fb86ffb476ab0df2c2300d4f13c9656fb2f76dbc4cacb26a9386bbdf25ce36e811fbacbb13164a64d5feadd1156bf32457326a91531edd5591eb606ba26d2b2a58c2ad3e017b9a79e521486a05763dffd06edd5daa77c8a84deec9bf40abad2f5d1af06ec70359ac16bf25d5ed5d08fd2923dba6eaacadd5c905b3c4e315d856a17e8bb8a6be2cdf37cc9f5faaf02f119c1a6d0a6840b7e14a588f32278156e80293744f6eb15c6fa5be3466dc3219a9632bc6493793d98c26ebd5803931ba475592eb764c933dabcc606ba26d7bb8959ab64c964d41804167b69f51610102a84c8c42119af0cb564e15c58a6cb37a713e5f9585215e5ee135aa04b53723d7f526d5082dfa54d7815744496a3f06c464d3f69a28d7292c9333d6e0aa733abd067fef89c121b5b21c1493258984f092990e33f47cb89abbb09dfe8f2dc59a64b06c2913d4e3e09eabb06c67ac277f96a9657f0dc45ddd413d66fdd80d5))
(pk 9 30 0x388db6523cdd2263374281512fa2110554ef9bf93e12a4472e5496c169c5b8b07fbdd0bb26498a647098b445171aea7f9fb52d37bba9bd7854aac15d52026ea1698fb32368fcad050dd56e94d88fa72ff7c0d36eeba2560ab06f235204c321b5596b424b13d7e6d2249c3f23ef895df5622e99520a837bb3e89b945978712c138d0de9ccc5b2589ba7543f4dafb38aea83238b49a33f49264b75bddec1ecb4d6c7ef222898015b3704fdf9b2589af214d5b84c4eaf611d9b9f65b323c8049f0344bd3055796f8ba5975587bb0dce2f6310ccb48e714d0c6359e4b1fbc867a874bd9988add9f065b06ef70e5690ac796a8d19ba45ba68bcb0b7d424ca531468e7f5aa2d05a774de2b5b8fa9b47fbaca9a2558d08d46c578f124db3cbbaeca7a98b07475169f4656515c758d11209590a7fe13defe1dd6ea9671d11f6fd29efe2c4f508a67b3384aca0a3227af4384eb77506dbe022cb167d13e12d5bad5052da1cfc139351e322ffff4e9f2c376a91659e1b7d654df9e6fdb8ac657626bf41565af2fe85524bc3b3dc14f6320db4c9323ca6df3329))
(br 108
(pk 9 34 0x14e4be7d6ac96f99863109ff1084c468f28aa809bea4c7f9e516e993ff9ea77e935be6b2945ba135e3d902d2d378ac2e1f77fdc38e69ff8f8b291106d65da61938f0dba2d7455dfb37e98f3e035b4ba73e169fe8e23ecb97f71c89be25f1592bfe6074d26246893974df8fcb870fccb41c3a9dd2131dc4594db865143560edfb8e7d6f4931384c8a231f9456e8b3701d37cc7e97440a3f25289efe5d10ff8b4263711adccc65997fb0ea710d268f6789c24568b5699f25dd85671cb7488dd1f212de62c4a690a544abfe7d2b45616a4d6e22371982734650e45077a82593f559f5babd93195ee6fd386a2791ecff5295d934ad33fe4159a27111b8c8cc8b020cc24b28b2078fadca48e371ba1dcb37ca729318ad543571c8b65beb8b38a7659964d3315aa8c56e19eadc497fe238985f348ce133708cfcff875d897cd5b3c6496e26343f492e37cfbc975d75c1167e11d4ff0ff6ea1d321ddab837ee7c86372bc9c0ce0cc63745a854f71ff5123bc88df333bb33eadc09836e84cba373384b324b964dacfb86435babcfafd5fb3cabba67f8b5663230c9383307d47d4779d737c8b1e0c99b5cba476e9b4670e95b961fdd8afbbe1eb)
(br 104
(br 119
(pk 9 33 0xaa2d1385f52b75c367adc9f09e7722bf55ef74794bfd4f0c69c0a46149836b7099659ea7b751fc7d65557284509ba4646577fbdccc59b7a433a3c22b3769e8f5531a589f5c22bdd2dfe9a744d715bdcc69643a5f35e3a1f7ab7f4d12fe515f96d1e0f9c52e9b853dab855e714dea43754ab47f9c7164dc2e0daa95bc7c9a8f1afc7c9bba5499452bf09ef86602f475ce28c4593709944ad54ad432efcd9d22fe185262b38a24c4c7e12aa9455effe90bb94cc4e56986a9ea29e0d6dd0f52aa44a78e137a91123ac3194265698efa78e2cabcc708e8b66428f6f8c41b4d985d9eb9344e1bab48761a7711e61a903627935d4b74f030add2d8aa1da9eaf70cb2f8dfcfa134096c4e9be90b3affe1266126b3cb656bfd4f5d12ea86e44b567134a7265aa9c59aa45194ad3a489544cd7099b935d7c8ad0faa23f2b4cc4e25ff8e39115b364be259f73ccfea8f26e59be87625551773c22b28defc4d5995ad7bb)
(pk 8 34 0x887c5343ba55257b5c536d595baea5fc973367a6f319f56e325bd57c7893a78187a89e2772e7e9cea4449ab50e1492c295b185348719b5b963fd970f86b439095e2dffae826040f9188753ad453cb3fcccc310f1b0f88cba2b06cdccf96997e5c213165d70ff5393615dadf9b91f5df4cb3fdf4498629e12faa278f54fd19b3c9f6e91d4eaf290cc6e62194b2b632d4f12a722189e39b85c65f22d4ccb61779194f1f2c375135c4cd72912a6d1465998c4a223d59ce1bb))
(br 98
(br 115
(pk 8 28 0x6269fa075254d38062b803ffaa4693c64550eef1d1a25fc5328a9e9dd371b93164dc213fd8609ea66c3ba288adf3311753d626e2c9a228d9d7972f5f3551ec89b9310cdc2e2299f67028f2396d6e3f7cdbe71dd5bb8b46f98f97ed5d227a341bf8e23bebb32d8a6e59b3a4774382c7f62ccb71dd70a623ac96a6e9bc1f474d73176643187ca5ac596bd26ba69841c7765f0be5ea42b89e1b30f9531a11454dea6f121ae554d15d1d1f6a11571e226d058973365c4bba12a7c18c67ed49371e54df857167666feaa220f9349b0ebab8f914e7932747ad1dd733e6cdd517e9ae9b8f53cfd88817c44c15d1e09164a61751f40992c9ad102ebd50a6175fc7d6ba89d9a3e2c8f09af3fe6cd77f91e9a6653d488aaf54d94470329)
(br 117
(pk 8 25 0x4b1528f099f8095200ff99faebad33fd52a13fd85cadeaebe2a91293e5698c442e15d79cbd6371facadf67944273e2d59eba2138e8f69b3e9bdd63fecc4baa54a6bef9f56fe431aaa3c066ceaf25b53c45377631dd1552abaad91a459e53bae7c863f374bbd61f77d8d37845a6ea0d96d9f758feec0ccf05eed1fc91d45aaf0b9268f7663f46b7da75425fea92729c51f8feab28fc49ef8fb3684ee481adfa52eaa4a4954aa8fb36b3f3e1f6d32b4de1f73d4a0359402dd54b3ea201cd8a74bb75091b468fdcf47e7ca22709af1552c7e9bc5675172c8f653612b74ef6a09ea9445149ba84adc06162d5d50ce396d5e9bbb29)
(br 119
(pk 9 29 0x96d71886b7665d53b3c31e95a28d2896c9aaf4386e4e6381b78e71d0e21074268d4d8baa927b504f3663ba5e5764d2790e2b3eabc7da3aa15dbf59ead166328767b5fa95b30d63f66ea5071e13e27e9c71eed7e6e744572886f1e5844f591eea1d1ea835fb27ae16b73685d5e22fd1284934ccd718857728883635d64b7c988829451d06c2656bc9ba9678e2bddc59bb3943e3f64e6e79b442581c381f124da6ba5068a7546888844e2ef93a99b88945d034784bf5375423c0dbb9756fd55ebb0513a1cb6df4d934a42e9484b5da947b8a9e31f5c291228f97e8b64b2697f01bc95a8f11e5f31a6d0645ff37c0af77544f228e36e2b70a1c8daa0672fc78c37fd3c61cee18ff67e62580ca4dd23b76263852d553b974cc61aa4aa47945d395c25b478ad0e2790aa56aeccdcbbeb793f)
(pk 8 29 0x319927cdca9e24b0ae8365c26af1d69fa2d586f77d6ff4686e1f7ccaa56029567de26ef4a7ed4926127545beefd953c5617319c3379c31e0570d49c5fb792ddc313cb2f221ae91ddd02f669bdc3767e0522b5e9c47a5ad74c325b228afa81816025f840f74ef4ad0a64926fd72b7dd67e315799806df2ada9486612d498c8ae97256a13138b48952246ba9c84868174bb351f65d4aaf552e86e1f0916856430313b4de4b68318e7c06807baa9709931bebb4c26e579168a537c3821387fce18721d2cfd89e0f81937dd8a5a61367c5a2772a69d4a69b))))
(br 115
(pk 0 0 0x0)
(br 100
(pk 9 30 0x1bbff91b468f118da9a51e7ed36229752dd4dc4996e9e01968b75d3300e9c24ffd5ee8aca30a9c660ca4d0e8d118a37d9aef5c4e2ebfd5ae93dc434395ae1377496cfc3772c3fe065875d6e11e89af5e2f4cc4bbb53863d2ea2700ce30eba19ab72c56e19dd547134b754fcb16aed4ee8b5cff03557570a6853ef8ccd78d01e5974a424713730d7e4d0dccc5612aa5315ea7191992ebbd7168529a6587c598cc5bf64ea965d2b5c4af17f0f9be4f16bf4524b31b5ce2656a2735fa576ea5d112b42f0e2b5529c0c24c3cf8d759810ddc0c445b96a7754191cad15aab844e817484f919fb55d915e44c3aabf3f5457e7c75258df3e47bf16f885cac4a0ae3fcba257da95a75cf11faf6e24f2c4d8196eec4e296ab3e9bc7d2b29c2ff3e9f3e4993eb2b922709af1f55edfd91f6e3d911c5c678b91d4eff5bda853c7d24a5825ef47fc7ef827d665d289562d78e8ee7cf7ab7093e80cc35a90ef7fdc3dfd9f4e2d5f9f406b296463efaddb4afbb298b)
(br 86
(pk 8 26 0x15464facfb757e14af7b9ee03beea19cb02f091c5518664048a18ff94bee00a2ebce13f1f79e21ab419cf9b86244145770a2c0107eecc65532af097bb3eea876d58a667facad228dc5d809165938622719a78004c42b84ad57f8e5fe5956196ffb8c30f86fc9330173c2ee4992a51f6ff27d5eb2b7542559159f1bb5d965567c9f6e98ab5c6e170e0a3760b7b2c05fe0084f5ccbeb32e848aa70375e0c487766ec389dcbe47658366e1b73c43df50b924715c58599f6cfadfc4e881a17f4313903b62a0559b695612db4ab6e9650efdc5599a9)
(pk 9 35 0xcb04d96a97bb2edaaf1b69c37eb1665484c4f2dc2cb314b8f94e06aa0efae65b3cf12d445beb1bb680840859f5655bb7d5eddaa173ffdcc68d04eec6dcb23bc944afcb662d959e6a40b2d1106e22daf28d018b005523ec6edec83a0d9ad01655b745719e263fb22acb3153dd5e010d4dadd029b5542d66678df4e22876ffb4763ed1d32d998f4236d4d77186b6aa96bf8093eaf004ddab2b7818164eb2993df2a96a3a09d08f7a624965f02cca78e3bb848e5df918e4de89a34063743b30f3c5b9156802618ca6b401d522f5874f527e9c24970511158ce7ccf8733c528b2390d977595ad7548534267e7cfca7458dda767dbf9eb265cc7475cbea1758c70bcbe8854b75b46fbe22559f51aaaaee455db2d5e271912bf469e015df02983016e9b48a298fd9f1861f2380c43cb0b29eb2f997c933176023709d77e5eee1a346d1b91c06324343b3f7432b3c06e193ef28d0772c09826020f8c4930fddd23ecadedd0db2e8d0072c6554a3baee758ae9c6fb68fb19555175e04db4656ba347dff81632d0f10c3eb19e0a8c2f24be938a35a00c183ecb997cbbf)))))))))
(br 176
(br 124
(br 165
(pk 6 18 0x56efb86f994e521fe7d363765a2dd623ae1a51b8a54ece3eb8f5a70b1c67af0dc0ca566dc8f7677501a1da3b75ae884bc32b14fcaf715b86032b44a6392c673787)
(br 177
(pk 7 21 0x1568b87fa364c97795d826e4a5e1294bcbf5d0a7c7c3ff19c6764ee2ca5438bc0cdb1796dc2bb4ed964bb264e54c01e88a6642317b359cdf8edb64b058941a6f9fcdaea316acb6e171139be069938c3835a9e3397bc5035c6a7fe5bb8cfc6d153a73f85)
(pk 9 29 0x67dc8b48de6934054b035793bea27758cd29cb1baec2b5b0861cd20dd5e12320a4baddfe022b6add4f2ce009f86f960f1c048cda874768e81b2101bb66ea9ad68c65dcbfdab2ccedfa0b4adfa3fb8c01122708d9d73164589c1465533ad1d8c935b3ccf476fc5da9b566905f877cb2af7ec68b60abb4b2e412650e0a3fcf8ecc6e9dbcaec65e392c9a468704b876c941f855db95fee3476eb45b2c5aea093200f90c88c5dcdcff670566495fa8703e200bacbab916ffcd21777cd2510dad4966f99d5ea9bf47f2ca6c235b8b36dbae34d9b5fab533a2fdc458566e464b13ad5d63f752ddf8079645a6d3c12806af6d89c64d287370970cad269759bbe669f97bcbabe6ff013e8c9b5ab5f86e46e3037694ef6cc3715f88c0c01cd2e89d5eb90dfad1a2f32e8c33ee7fe2c03438b916cfb56031842eeaa546b2d2b916522342ec99b8977669a0be348e4e2388cfef2ea64f2cecf34525ca294a71d96cdb532623409a565791484772b513dd62c65672e516631489dd4b9cf9c61c144d2f2e5e45e065282806fa6e053b36714c37cf99e50bab311b3cf7cd02ac7a7)))
(br 144
(pk 8 26 0x10044bc90dbafae308cc5d1059b4ce3281a47fe96611ad818e2cfd45b5d19c5e61bce689c093f99ebc01f1718bdfefd034c6955789d9a1af5c6688d4eafdf1391d018099ccb37f351d8fe855d5ae0311fea2ee411db0fe03f20b79d716f6b835aee01bfd94403e330dba715b01ace795982cc91e02b6a3f88ca56b352a560db5f15ae446ff33bf56a61915e37e1fd5316d67ee3c8b92345ef964b9cb1fbb5004e3672cff94b5e66db85e22cb118056c57da9b9ab0ffd4782e22675290d765b71818287f5987f322b9b)
(br 174
(br 143
(pk 8 23 0xfd05d7edfdfd7c9addc7fa0b4605d76b705a34d0fb4696119110e47eca205fe7fe48132b5c350bbc87718553195cbc157e618fe061b93406dd5b86b0ee30a5444ab6719c07361b90a87e787eb307e2e5fd82ab46b96e8d970d837f104b3f343fc8d18bfa35924c18d18b8b39e0933cdf34f25590cbf89e5906d1d80edfcdb3465678a9d1bced8f1f5e1d85f34ef90a8786e1be6acca35df123a55afc3ffeb88cacf030137c4b03585c402bb052b597eb)
(pk 9 32 0xa3cbd771a2c5ea71f9962b12eb018ef4b49a1f83fcad3b23ab346bb7524cc622cf9b813dca51f59d96c5a5716cb1fbac9bc304b0ce35f6682788dae08e6fcd181530cf23130c7f21b742b25cb31fe6c973b57d9a22024ec1af2a6d5f42add2d819fe499c938776539e3ac619bd197887e50dd6f474e46da6fcdf59414e8ca197c04a487432fc460643f121f2489a8b43e7b264ec0301f231c590b6e08e77c6386525fc39f69c67e764b23a3fa3b0f6919aa30c48c48bd0e519b896d24ef8c2f668dca3873ed3c6c5c25c0343b1dfaa6119fc97d5dd2a55b8ff5afbffe4ae31112dc4b95d6e5fcb997618c30318602af9c4dca3f1cff2f184649942ebf1f4027ff180cfd9a5996f361c7465dc063f5b9665b9f4654dc759abfeb47d6f80c7f3192e558bd0ee3668545946fd5fe79d536df7f9f5d608cfe6471f88ab4b8ab8757c476ab1fdcbe2aff43b83c468de9a57e0dec3185365e71fb738adc286f9b4e239461e9b11901d8caafa2de45ecd2b6733e224b54d4edd6fbf7aa3e71f2b2dd6bb324378292ec9a2cb37ebfc6456ad))
(br 104
(pk 8 25 0x5cdfb8cad369b70e57e79665f9fc7e9ffae4df2cbabc525d17ae69c5f895b0dd6a2e538a7dccfbf4ad8e88c8e878bf1bb7e3a6382fd383c1b118fecbbf67609618114ded5d21dd5fcf1bead727d054d107a540d178a06986259b43b47431cb8b68e9791d12eace0a449745e7e84b39944d9795659bcb865681a329749a4b09756df08872ded99f9d93bcf128acb36599cfc672dbdde40d4767d7525f1efcacf3cb1557f6c5bbf19404cb96519e3b049fc96099da9c87013c7f2095baca877199f84359c2b7371fece3707a1cbc811799c359342c876439febffa6191)
(br 212
(pk 6 25 0x22dd77ee92fcfc139622bbe1acd2f733c6dff60d9741e32a8db6c92719668765b0dee32a5685f008270841b6df18d964e30ee921d5a3f9d37e9b2d83cba2f7ec7625)
(br 184
(pk 8 25 0x276cb5941446ffa335c9632baca5e1adc25d21cb74679afd38dc328094e861baacbb2640e86cbf97407d1cee3b0461de8cfe53a57c778a33a76afe78159e28ca31bd155d978eaf9fc455b49d8243b1d8365d1ff4e372f0bc2300b3d16519b80dc68a91df2bb249ef4ba9d8b9a45b4a8467603035fe4be178a32b0c0b7c2f2746e53b1bd0e334671523b3f8421b0375f78e692ea5f16a5fee57c1d17bfc6e2306cba9dbdc97d53052ac658a83fe7e7ce12527632b3)
(pk 9 30 0x7e1e3eba6ed59746a2cc314dee234377e558fe0086e7ea724dd6cb14f6c9ae9046fca2475d96b849789a3270eb922eacb009bfae7bc59d9973af4e539493d1861edbdcc54dabf37c373b1c2ab0bd9de28caf1d36e8b3ef7327106dd2b543276b3024c31bc370c21b4291b6e763255bf4327f3f42e3fb92e5f36c76649690cf543f11b41a23a702a06956fd7fbadcbe87629dd6af43dfb0cc778e3f09d890051663bad86372305c6b2ad1a3f43f134ba2e1cf1863fe92761ac08c0df31385c233761d3bfec3891bab0c6e5dc232213cabf59ce136e7671671dce11873b1ab3fb3a1db3e9547606ba4b34b79a4266c270dc7ffa5e4ee186372cdb17994dbf75a94e476c549ad70885dd63fcb90fc60fe4428a737326e8c81a8dcf18afb8873726b7c26fc1bc451b166b8a5becb2b4453b6da34671713dc64b1f8dc56e129cc84eac6188c61cd86f95397c270dff5c33f4678561cad8ec9a122312cfca71bc71eeca547f052f21c271ba577ce10a328b6bb3e1dd1a2b1b)))))))
(br 144
(br 169
(pk 7 20 0x13bac4a1fa3c8f1f9e63a5ea6c4a46ea1fc7d4f915d6afb94281807c671e5b348e9c72cc9d7020bdd64a01d55b1729bbfafdd3e82c14726d38db9bf7e1a91cb6ea6f8b8fcea932ffdcdfeb3dabcdcad)
(br 120
(pk 9 32 0x7b371288fa6836e85cb5f1555c6392fe0e9d6ad006dd34b2ee941a9c4f53068f75e54f3432175ba84c65e8365982aa894043150112837d7aaf44c306f3d9fccb10b68431e759860d8b456010dc0efc250b01ceba7161b56f48edd2ca0dd42c0b7b42a5e80d391ec95a68f130f7d6036680426650a3a60b0f004254781a2e6c1384c8e6d128dd9a2d7b349351a0f79671977213849f5f641a89c8a55d726e6b2cc9bf66908aab5cb2071ff901238b5d638d0c5acd09e2c6e25038fdec71e6b2c27eb1b9345a4726fc9a51a3f03b3813f2d29264771956cb8fdd61e5babdc71e0987f9bd4135783c4ab703a3c86371f8cf4c079f5bab933a966dc63175075d2338fc6e33432381fe8e282b0a7d2100d7f1e098b203544a15838c437af75139ba1a8b4863fabc9ac0d6ade2b5c4a4fba5544f1392628f5323c89c5ad7b5075d597469536eede59965f80dc9611b44a1a81f5856b98b29c1b168fefd57934dadf23fac1e8be30140d1c30b3f1)
(br 197
(pk 9 26 0x12aabd609eb88c9a5b4741f173b64763414036ae6a6c83b7229a4aa1e41e59075e2ec5809578c6b80a9c1e07553d992e5aea99451a49b4cba8e8c83e0f2f004dcaa4d45b5cfc6b917dd7e0a8e8bd36d33dabdc68f2b2e66f06e558b82c0d36b2c937cca29b756b8bb7e00aafe9a5a6a53d8c8bd379988f0153bab4c2b1975864d3638cd1b9bcdc01aa00b481b5fcab362d9a5543a69928651e261f6a6154e2b00b8d4ab9db10d3462aa2d238360b7ea2dd42fd3190f96b7e144281eef40d7e96d1e2d1909a36b923033ac46031ba363943eb92890cbd750789cd25ecbabd1a0103ff46566a2c11979f5e3a2c9aeb75669ec4ccd1185ef6af00a367d2d91c7beb45f49be2f2dbad0522cd84e0f09c8a099bbab2e30979fb363d81fac7b0a5b00eb8035119804fc07918cac92e954c4aeb36f167)
(br 113
(br 225
(pk 8 24 0x5b0f7ae4553a0c031b84b37bce98f6ce3d87990dfa81f5fc0f86a675f8091cda24d5a9b7e8d599a47fc068b3fc3e953fe9c1216e2710f75baf1ff82cc7238b597711fa36b54592d1a272b5d46e012ad7efd0e86eba01c8332cd4dff90d97097f4f78d936d28d5a92c0a1e6d80837db3387cba66e98240af6ad1ed36d32ea5464886fffbf5ec168d97f5a9fe1e2d750287c7b758751ad32ef186e6726fd303330ecd6bfa13be0e8f64e430d5bec91c352b4c659fd474f7ff9a3ded8243c96950099a9a06a65ae477e818ad5db9)
(pk 8 37 0x18e00bcf45361b3028e3053ea3abf05ffae53693017060f66b3908b4bf8ad37459a5ed1a04bd82a22452f435268b472472b66c16a998c624305fb50b9cd528e4456e3fcda363112497a7edd68b268b78c010f26c1cd28d26c9d1e1dcb6ebfa2e4cee88c47e42f24b2697af14020481d6e227ec8ef3fe4d4795a5b75804ff4b37c9c7ffa2e5ef6c5a6946ad4ca12ee537e99c69b237a625030155aba042932b5fa068fe2267ff0e9166734a36d37500ad4c64be01b4cc89cb6f7050f814b701fd98966f10818661f65c3303c84b6d7db02f92fe0e95a6d808030627751a64f7203cdcc814f7015d1ae039a2966c1f6735c6bb8c84866d4a8cc33a70cff59a3111cdc214d6704d9bff23e2d22b4c4e30b6cbaf2568250edca2c96f79371))
(br 211
(pk 8 29 0x1f6311194782934b31286ff26911a3a0b4dbf51a6d1b5fb54f21e6db8d551e47fb9269b238180f5d8336cdb033375c6e0fb4fa8d38f03c582f62c97a77e00a2d556c0f15aaae4260f89c6141abcbacd0f21e064d1181c4eaf557b96d06028b170aa7e2b2d8191fc6333e89c64bacd5ca2e6f027e91b8ab1babd1c1913ff1560eeb4df0a3e9f83f5cc30bafd531941f670cffe323725ceccbcfd9b19edc4e0cfd2ab70c2e225fc4f69dc9af5e45f51684b540f3f075e4965698e2b24c1f7b)
(pk 8 29 0x75817e256a980372471198c6632e30862305c7778a45788db531cb8c3725d7a1842c1761837acc0c0118646ce01fe9b6eb3699c2f0a8931bcd8818375974469b7b0bdfdaf3c8ddfa170ee9b538da47a60088abda69b5688ebd88c8abc54dabc020343c3797a0781c8e5681e4637f751f9bef61792997eb138cbfa5d0ce9936069668d975d5b6323f16622ce7f5925c66e481d6e1aa0554655380d47404f647578885c6e498fda79a7599d6c1f34e2c19c3f7c4e5b129860d9ae5e7ee9974338ca8b217b31c0f4515622a4a375385c44563f69e683e59b6844e303039d2ce8b2d8ca0fd4c19c85ec1b118c9260981974f217014596c6507c2fa2bf))))))
(br 180
(br 141
(br 139
(pk 7 29 0x1a4370f0dd7ac7d326b2ee90744b5f7f8b4c3195b634ff6ab8ca27e8ee1b4dcfc4e40f96b8d3f396f7094da63bab6c7e1ddec2186e0bed9c5753f53ab7be62780c47d30ded5022896d7c370d83fafd57f89daef7794744ccb8d9e5c6270be715d4a2252fe63afc10c85e5531ad3bd13b2cddec062d65d02b546d1a0d87c035b)
(br 206
(pk 7 22 0x119882e1f9e4eda6e906e2c4ef23f09faba426f25990d97194462172bbf6e51d8fc16f6377247b01a2c7eaa0efd542fd1297ae482c6f5f02f548adf5383c28cbb75b0387b4ee2c7e4fbcae5d406e32b)
(pk 9 28 0x8fad55ab2f411c5ad49a373a7ac320f91416a986a2d7b0a645d7ad46fcbd5be47156765667ad5d60a8eb7dd28d54c6f7e0639f168eb7c148e2722ea643d30f6a523f58782b7bc5ad95bc6423288fb07c3b91d4e433d95b7fcd2a761dc5a1a9444f21b74967cf4c16a7115d71289de5d60a8d02dec1f963ac4bd596dfaf91ecf4ec4a2e4588c8eea176e81fcf3f0eb32df22eba2cb7c60ff8c33d45679759ffcaafa2c4f5da5445bea77e8fc574a58428648de7fb93bdd2d9e48b8f21b86dd11594145aea2e2195ff2e5726b387ab2acfd966df7291dba5b25ce5e31f8ac942b2ddf99e2b5d99275d294bbe793f5943f43294294a0a67c78901fd66412b623540cd337c4bb8d76b76b84e4fcf65c5934d317c1b6d897dec09e355639fe27298d713bdf59ae271ef2d0c7b556f99fae13e5878f613c5d7c1dd428e9ec2713210ab22d3ecbcfea13c766f859a6ff12a76eaf2210bb8c45f2918a60db6c9a3de58ac3e6e81e9db2d4eb701e623917cf57dd40c4eca2e5cb0d4db0f6eba427c4a17c63965fd5e0eb751da760fbd836d33c818bd797f92dab111689c8dd407fac46a94a531ecc7f70474b1b04e23eb018995e79a7af99b9)))
(br 169
(br 182
(pk 8 25 0x16ee343b2ce7b8649b943ece459a6b01b654deaa171669772b8cf3edc5470ae4fb45b8d3b27d55caf4a33cfb8eb7467ac23903550ceac5cc5baaa8fc4e5b43e987dc1d8260686c319d845f26e5cb1ca5070b94ab91ca5c9d8029d9b8e7857a5940367a76016589d540ee4d299e9f2ca2a07d9b8bf7e7080406f2170fbaf80f4a22ae2a2766f9244e1f6b6bf6d00d0e1f6724bb74880667808a68b724a571b856ed35c8e63a192e49673c9f59873d633eb7df99eda45ad9a70e1f)
(br 188
(pk 9 25 0x11d70baa76af95f51a2c4de06e19d975d27d9e44cf63d89bc0cc25e919c3aa70ae6fc3eff151a41a13bf2b717765974fb11afc2e132caa808f6bfaf00d3b191bb8694035eabc0e011fd803d5a7cfb2360d6e84cb28a83e385be173873782ef37b85ab8ebc53fb1c541ae9003715e193e590983edec86af15ba06a2a5778761183f7e08c9db4b84930be3487ba55f2ed775e9fc4df3b212e42e51f08c94b378612379b5046c70dc8d01474b5f243cdee10471b7e1f0fe234543706801231dc3738555ae031b2d6be7087f6615f97e03d3297359f61842370aae9c79ec07d169bc62f2611660d3155197a0374c238f57cf6261b9d401371f8a646cb518275f08d8e7b212e4f6db57c35658a627996650e4b75b87563254a01006ab85d6335e46cbfb57491507c02212e81a7b05be1df5a2aad7c85dc23bd0f8feaf3d9c85eda8374fae48ea2e76659ec5eeb9900db60225b0c4fefa1ebb81f17a0d47e490cd7affdc6ad9acb28762ee0fdb9c54023d91891522c8d8fb0b8e3da8181c6e45b4916f6f3c32bd724fba77c0fc747bfdf95f5f6d)
(pk 9 31 0x93ec92b347bc95dcf74de1727e360f93516b9034ef40fedb4e8dd25d3d83c13c8d9924d379e7846bf09f86eb600f4ae597467b4582606004068921e423868c0b7bb1dbeaf826f69bc63a37551d8e11375ac923668e82c6b08a580fb1dc357d37aaa37ff60098f720f00c6e03d5f017b8f659ac2a045dd162aa7deed352bcae77cb7e4887375b176d3acf31ee4a94dd2c850050c4e310383ce13219e1a2cf627f566bf289f2236dc805c0435458ff87e4f7be9bc07c049faa465c89c013201cde029ff0916d7f27505ee52a371123a07c3356df07d59d89bc0d0e46cc89f5be30df8597657500885c334b95c97ba5487f2b56b9b4e1592549cf2620b3ba9570c1e9f5b4593b91d85b4d0ec37806db541fb038f9d9ca0e1fd6e723756d5694cb45afd652c9ba077203d3b0375a8d5f2df5cddf7059ca0e05adc04c8463ed3b2df1af408b56df5f83db4376f9268d07bad59a3f74720399af)))
(br 197
(br 224
(pk 8 24 0x47643a9c45e1d753aca5957d4a6634a7c922501db57eaf2ff860b80867dce34adc972ea6d00abe3faa0946413b901db46d0bd58048de1366109b6d369154040e4b93e5cca81bd77089f0bb503ffa3feaae5c64a721ca345bfd1b4cd5b3ebafc39e13860e57afd74d76d8765c8d7b9aae3658062c3126cde439f40b1661ccbdd1643ca82d68c4ccb84bf8950762307a76ce57dc29db2d3783cbad3128be11a1c2e9525b6dd43e66b7bb5d7fc30ceeb2cb862332022be0fb85b6bcdc3721d342e2d54596386c7d3168bb721fc3ca53f18eb61dc51139bcdb69f493b0b27d7e1fbfcaee1ece10a357e0f558f01e671fcde0b099193b191b96dfa011199c678f4382f842dd536d5f870bba44bece2d87afc94329379642d174ab85ae07d5874ec461dd976d03)
(br 106
(pk 5 19 0x5ba1c379dbf55f78a3f8587765d9d533da6f57816c71ca85559e25)
(br 124
(pk 8 26 0x4d1ef1b374de2770ed86e19cde36a36494de8d6a85724d9d8a984e365a6dd1b6c4ecbb8c0e22abfe47595c6cc2e4b5c9082639ade349663fc0dc24d56f9da0761b32d7e59e98b369da8dfe127d2af99b755fe54da5d4ce26d1b4dc65b3f0a980daae826bfec6ea712dd62ea1eb47eb305bd45bc8aa6f70954cfb957b86fca15c93ee1e577e99e7f0591831db1110dd59efd54c0c4da1759fe6e6725072e491553b95c5afd5080634b60754c2e3f895ef166989a01b1d0e75ae8c73716d2d14372745aa88a0e69eadb403bacc31c8c8dd0ecb3bd457b)
(br 174
(pk 7 29 0x1970aa91b57b560b3b70df8ad7726b5fb84bf2322a11aaffc4df9fbe0d9ffe290e8b5f956df7b1664bffb72babefd2a655f592fbdc6de79fc3de7d182d1d8e10370e14f726f32ab157ab24da675a1f8627c0cd20c83836df01a2dc60a876988bc205bdafc879bffc32015f9ec0bc2971d)
(pk 9 27 0x1186eda4ec9daaa586f3793b3f12d74b96914d0e6722b693b011b9aecef15ee008f703e1438a623b3e492b7835fa0dff86eb98b0942506a3a8de88a076d0c31b4def734f589897531cbe263b8cf12cec5f2366939573162d9fe99be193747425db19e7625909d693111161d16f6368f77225928fe6778aa1afabeb957b85b5ee2575a57c0ace30b95c2f74df9243f876e37f99fd4672306c59ed975caebf54c8b6a3fed37aab8d0ec455643b51f03537a3a2d6d17778eaf78b4606c8ee99c84dfd6ae53b339563fd4c9f00bf40d749b72c0dea67097337aa99d7eff33de28c40ec76ad8b797f1bfbfee76af974b92375ad5caea1eb634538c2371954ad3afb7b243ed9862bf6a064ed2f93b322ae34db23464df6d564d37c0c8df1416f185d2b523ba6a757bc722b1b0841a36d08fe01ae7f4d3277b63f81a455e3ba56aef4449dc3b12f7ee578ec03a55656adc3371187d0311528070e00dbb8c038b7fae423ea6b9aba751f3fdd1816ff76d65a35be5774be055bb8c21a35c9be07198ec2ee464b02df4ee1bddfb3b1c6da4be7bd5775d046e5fed731c6e0a7d5b8dbc6e111bdc65bef628d575316d468da7670c1c46e4828cb7cab3f91d390b)))))
(br 225
(br 120
(pk 9 31 0x1e6a6bf4de5f9b96f4caabf43fd795bd553e438b8d331f3c56aa8de9ee8d764a98ee46c791e6b464907c7bf472b53ad4789835aee3dd0abc84fd5086f7fd81a137d3ade30feeb542bff14aefcae8ec26f2171bf6bbaa6031f6cf036d23f94a5cf94380e3b3cb6ce410cdef31a28472650e9bc9be3c7d81d5326fcf4493f41626b4521ee5c3758b9fa036789dd6013cf53249ca6faa395f6c726b41bf90598e9bcd2ef48fbf1c7748fd2a3d901b651581d96cc139bd3a4c472bf1ad673f41b034f2ef42e577cb91d5367842d25fdc61e6bab780c2617792e4e57fa619e8c4e32ade6ba57218990e06e5741d97f04c5f06c37f638267b219ffb19c1c1369215faa602cd242e573918e4df47e3807f1cfb18e1089a2a43ae407a669aa6b338c8709b4e7943b76abd0264e37c9c2275138721f8c13af211f67498fe38967d370fb058505c441c171f60b71d4c4facc0ef65cf6d38c6431fac03498fd5efd2cc33c922afc2e9bc971580432b3af45e9380ddf04cb3725d237f07abc3bb68515e8395e01f18ac0e7d95e2b4725)
(br 84
(pk 0 0 0x0)
(br 106
(pk 9 29 0x18dfa9a9db4bd9bdc929405cae4f8bd7d01448045c32358035b00fd902eb8da0e3574f0e5c861016b91c964d2d929723eb6d563827c50da26f719f7c327cb207538e44ad700abd558e17cf175afe43f06806cbb39978ed1d32e5d790fb251571a329461b699a6c70560d9b889366f7e86e4751b3cbfb95de28851d8771ae4d312d78b95ed51fa61475465e8ca35a0d91d90894bb3b17c4de4a8eb3de45b172f49a6d69b5d1d877338ca8d10b481358de86a63fbc530c3bd7701b0d52b0eb92ccceda5aae9fe8722f196579166e36d05aa30cb930b1c06db63a7fae5c632670bbb56038e8fcbb3e28fedf230ade617191dfe1b30da42c6dae4fb52828dc65698b5fe65c3a762b1f99c2f8851dbd86fa9c55d4d2a008b92e43cde0a892aa3ef2babc57a24fe90966cf02f1a7d82de29ef47f8f)
(pk 8 24 0x14a11870f9ff3792627851cdf0e23a6d73771ae5160cbfc6531dae1dcfa95d3031f50f7e6d874111bb5cc90c0683b2fe308ca24df1266438ed3327d4aae5ae073b17226bc2133c6e8b2687ca2bf010bd27797678c490d68ebc80d0760249e76651843b8b6347ece0910f493b7523b5d0ee3578054e8ed7ebb2f235a1dd740b0099c6e6907c9bf4d3b796d2e40e843b64be366394761d3b57b3cce5d7b36d972fe309b57ed71947daecb4cc757865a4027b338b9d3b525))))
(br 182
(pk 7 17 0x4de06391103c480e7d9f9a66384c066e0972f50ddec63a4caa2b8b14c0f1f8ac1d194613dba59c095ee587dabb9973b83bc609190c9b8451303116f9ec1e0ee673ec17fc7f22d49bd9cc7228c2ea0098903b0d9e52c4c9bca625bdbc732e1ecb715067cdd9)
(pk 9 30 0x26f5fa899dab3da8c4789aa64f86f698e477a7d8ff9e33ebb879e5461602c845ca99a57ef2db034267150dcc82ed467da83aa7479e48439134723ccf2fe7dbe95dc0ed4f8c5ae784c7f50bf445bd7651fe2843cae2cc1b34abc3781aeb5e28e56aa1699ad47603d8e017e44f46190d8892a1870c99413fd5faa62fc37d687fd250b1c7bdcf212cc1309db3ce98421369836067e82c7d837a06da6db35a33ebb966074de17195fd6f04ce409990b81c65ae8d07bc86713070be42bf0fd671db2e83b06c32c704fad0878c06a2aa9bc73c7cf21c160373ce42b0903a9de4931385f190e6e596e95f8a7a634c1cfb19e9dc4d72451f6a3e0b2cd7e32063560e0369995b76a1093e5103ea85d7e67137abb99c16cf21085de81bd5fd1b4e3d7a01c44224b1f6bf28c360a6e3084e65874de1382c2e49d50a3138728aa6cbbd80dd18eea71557a8ec7d877af1c3134dea775cf1be67aad58dfc946cf31f8c1389a9c139e3ecc700dc813b51f818874fb7d4e0a275cbf55ecb14f4c05c3616e54ded30ee5e89fa724c0baa1bd7ae5c6ea2999d970f6d))))))
(br 184
(br 124
(br 109
(pk 8 29 0x10ffdd51a7f9573e2540e688d761c9be0e137fba22245528dc24146602006aad82b3c04da29b8c8ea320433672f0cf9a46474db7e0971d9666e7c7d21753f50c01df049924bb8c15c35ba05d56c0731ca8e8894688e7608dd5fb01d9c262c47690bdbe7fba8bd9b9f65bd948aa5266e7cb6cb2d16cdf3367c96eae4805166967ee8024bea99557a7d6580ece811197f1a14ef96cab2a2d0058c4a55bb6ac6e39116e939bebb4ab3c0fc2176eccb9d8e59f03)
(br 181
(pk 7 22 0x4917fcccba469b99a7bcb5a94e64337ec19ffa586e125ae5c389bc225b7c9a4e1bf914c7fcec5e06259c96ca106f6ef442fa9910a65b25a8407547b65f58f6193706dd6aa172289c7b291740f3e0dd92aa172fdf4645225bb)
(pk 9 35 0x2a8af4e8eaddd127d536ac8a376f8e4df6ad93188a6649a03718cb32660de9c9ac8e29bf7a6d32572e16acb24b45a35c7ba0a42fdd19adce3b385f5313cb2fd369f45350bc8050ee14583833968d70f58a7cb250e406c62a664063de58dc968b039b59a5b32e1c252fcf9eecf8941bcf796747c519e34890fe554dab2895eea13185d4e22027b54c8632cfb2d3b14d16e322ca43712168539f55648b65e71f59d66655e1276f2b5178190e1be59d7549e199536ffbb3cb6ea19395f964df253e81cc622e300f96cd0080d46130e26b32cd97def2632defc8cf94c58c71a67dd687aae1ff33e67ca4f6e103a5f861b90dfec99159f659c717bc9ecea75ab16eb16f849c4b0b754679501b7c5a332914caa276ac7263117b80c971689e46dcc589da2c962729a3067e8a768e94a5f751d101948a75bc9a324ddd6f223676031b92bb949dd6fcb2fcb3177a24d79cd0ce528ebab35e46e5e3a237d4cda250b5aaf72926b8c66321903027372c47372d973d68717e7c4713a1d96e13382619b3948dce286b668bcd2237ba5)))
(br 116
(br 62
(br 120
(pk 7 22 0x2a68d09111b8bd33718bd4492779078726ed704d2b9aec7112402930e41bd0cc6e7b13bc88d773203df9ae2714ae57e12eae318543fa0de7d6adc7be2ac2792412373564576e306d1db68520746836eae31cb921bcaa03d11ec023f658cfae3d9b83d1a1b86e1c22df5f8e4ce366bb6493a21d0a099571ecf)
(br 108
(pk 8 25 0x1c7d1626bedca2789a131feb92cbf9fe1d7935c8cff49b863392632310954df3e135c46329d53e22a9a0d4f0e13d4fd60d7428b2584a6f57ee4adc379b4bf81a223f74465ffcb35c758deb947a1dc23fff22c8dbac729d1f9e45b5cc6f74763a2523324dc2ea0ab95dc6745b55367b751eeb65fe846e143dd81fb38988e045d8999c931989c146ec4cce17e172866e10bbca593516a984b2cdcff4388c9afd0f)
(br 206
(pk 6 20 0x52072ca0761ad1d43afc33618dc03ebe4c6bafe84296c37bb110281f74b5cb3dfc124d0f35d8ecf)
(br 84
(pk 8 23 0xde1f9c81ad5ac31d1c38f47472df46fe816ecf71cb8c2edd8b46c469771d2ef7c9371eb9ee46c7ee9fb54fda7458623f29118ec8db504fc74e547c8ab7c151eaeef7a2308f5e81539d725f0351d9aed58383937276f88cea9a6f92ed5bf6a523fc94b171d31f248aa0e294399c0722e305e882711532e3d76fbac378735f866ba68e8eba29d1b70cfaf1d528286619948885dc60a7ee9074c985deedf8b31e84293a23f797d3afa83a37122ac794e0dcf)
(pk 8 30 0x372681a7442e8323a5208e3a71d51207a589b76c305e9c9dbff2c2a948de751771c594205e881bae30c0dfd119b5ca4b2328a93b02a309153a3c263eb8fdd4cb22f212e9a125b95c6e8b5281b5313bb5e35437a670e3d4c5f0ee9bd79419568ea36e906c1a221cd732374ec471a0ee2f98ebd6e8231db7dbaa7119564550e0a0681686fc54c6f5397a370344479248ec291bdae638ca8d2a8885ccea76bad8364770607397d4272036a65e8bd54c1a206c37fe8a85d30e97c236fce2b1db248fcc71949ae577e2a0b791509b3b6183a8d88e3c61fb8dfa174503b25f115383a4c87733a145bc8677d2a386fa21bdaa2deac7654d964423bb1bc8ef2f9538f074a51f877795ebdebb80de0d18d24c1d7488dcbe3125076366dd2fe8efe83ffa3546fcf)))))
(br 174
(pk 8 23 0x12f88c4be2b81ac8ebb8358befd3dfe3a77a4753b0572ec271d2306c4f97a9c7209fe9af7e098bf745febaa8e5616eaae340ee6723195069dafc260da6f42f8d6b2492faf45d99e52e1236385ef73bd31c6ec6e34f75311b1bcb19f1a1eaf9ae271d539ef497dfa559c54723f8fb0be5e9c31854e0a0dbf4ab78a8eb74961adae460de5ebbd1348dd70be391fc7d8b4bd7930d02715833dc3acb0c21e06ea606c26fd076be11dfd6f)
(br 188
(pk 9 23 0x1ae01a15c37506f59aa5217c487d149ae6127def577cf2553fdd8bb7b8c8c4c7134ec15dd123d5823296b9d62b85f7e9c57b053545a3384f5cf70600449c37b2f5064fa761fddbddab0e9c20afbe8a0c46f7537cceea2994aca6b9907b8b03a762b875e69c38baea73701c237b0b82a3a5974577ba4ef2c27756587f27c3a18e327f12d72b79b80715dc5af809eb2d92c1202c75774ecbd7e97657f4b7ab79c526ba2370be09af878310044b5cbd658aefd0c9b8fb27c027ae13541eafb2c575ba95d15d93e1771ef8123713f704c5fb50a418b8ab5d2c1d4593ef646bb0464fd51912e36585f38a0de5e93efd18da9567635c248dfa9d878f6bf8c30df067082b867574e7d8642e67709b9beab5f01da719132d7de07670c15fecb528de9d83c24571f63f168dc30f9057e13fe37a1737dab59134ab0626073a35f3bd8d)
(br 74
(pk 6 17 0xd7149f50643b6aece8a4dc919051335cdaeb6eaec14bc4616db54adf4382dfaa6f7658fb)
(br 34
(pk 6 33 0x5514b8cdfdbf15115daca1f6bd2fedd81d9182de35a55a3a0e80ed08fb06b2d985be3319358ca3abf6e81bd454a19bd0be7140396c6416f1bcbdade1f47d91f8a32827136d41847925ee22b1d8e553)
(pk 9 29 0x3f6d04d5f7b1bf848bc37fbecbff4b7ce9511b7c8c8275dc5fdde801075e7a46dff17aec27063de58ddae9d8aeea99bf98e2f8d0ee35a7245d94b6845f33382b7c1d387ffba114be635fa34bb5e92b1d057e317a64631bc5772946853d1476848c20ebeff3dbcb698e2f1bb5c6b51ae28c357cafc68781e5e8caf45e8def71892832da354214fe83630da83a04fa2309787706f3a20d7f9181d4edde86b0c3b51bd7c5d8ef7e7458e5a84d5f31e6f41bdec46919de86b91b8c775a97a6f4f7cae1546fe8e4901a8ec1ebf5d98eda198514e6b8e2d7c2756ea2f186d47f21dba2903aede7a45d89a5bd5bc5d9fd425d9119a9dbeff1848d963f637af8d6f4407e572be137446e5fc97dbe35abb7b176da146ef4aed6c7142640bda1d3b2d86b83192beb54ec35ab792fd4c5ad4c46378ff6d2dbf55bc6ee897f2bf6a1e1ae4653853f15aa4bea9f455bc8ec6f419deaee34bb56f1ad0c48d924c70e83341d7c5e419bf96d3b2fe3f8d6ba22fe9dd16d7232d55fade0f0dfc77a3bc684697c5537f098de3f6d765a76830788cb637f4686f096395bc1abd0afaedb4e28c25fc35915caf37a0e81acb6bab7a340e8eedfbf45565f))))))
(br 108
(br 105
(pk 6 15 0x1afd619afbfcbf9e43a0f0c8ccbc5a70914962fcd386eccd2fedd5d8b5e41e2317c384b8707b5dff9f4ed16cb)
(br 121
(pk 8 25 0xe390f3e15f1343b972842241483671f9c68e794504ffd9663812135b88f9bf023123ffa3d726722ba2fd0cd7ccc27c8664ce3f23a3c140e451889c25f32eab77668f0ceebe65123bcba23113ffeb812c190c8e6d7473e5e19c3a65893a9798ee328b5c3219cf89c14c6e336aa99c63fe054702899afe431ffc8e678113e256bb8f7479cf6581c8e33fde93a8281dae830489ae92a18a3ab7719904d9d9edd369d20d18f7d863ab4af445e3e8d433061550f7ee75c4e0ea3c8ceb766faa6aa331ca85fa13c2091f4148f19332289c613f6e11792c7ec5f4a3f6bf89fbb2e58630d02ce3f23750be697e8ca5d0f)
(br 117
(pk 7 23 0x67c7583afb7c9ccf4365b748eb7478e5d6a934b2950badcc68f5db2d652399f1232c9ee4cf8bb9ee94ed2ca45fabb874451e5a2aff89c256e0e6f88652255bf19feaa6399f6d3fc1c1d12b484e510399f5f128fd9c2589303a07035062b93592c7bf93b757e475b98d1ffe52b45ab117923)
(br 145
(pk 6 29 0xff6ebb313ba41d67ba2a153b3425fa630cf8c5a314ae5aaaed025d57c962f3fee5d42623)
(br 98
(pk 6 26 0x1d32ddecc6cc45129dbe611815bf8624e3f7f7f23b5c3f7ff061490906fa55038a41d51009ff313ea1c3a7ec42bf9ff68907ab0bc3d9c47135d92de4c7)
(br 102
(pk 4 9 0x5ab9cb74a1d3ba0426eaff)
(br 103
(pk 6 20 0x29cbc1e8f6684de496bb7fb3ecd74acb3dae8ed47ce284b8c862d795383d1e0ea0c66be27)
(pk 9 30 0xf98ff228f0386aa713d6eb2aed34865ceb97f168c422962e4890e1443b71730e0ab72510e5412220bc643842720732055c9987f998723aca3325d6f4e14a1cfc0563ad123ae44ee50be319d874b1d7648ebec63b4ffeb8d25992e12cf2dcf9fef1d4ffa06aeccb2fb97dc6516ba77139929514ad691df673f9b9666aedab3e8cc4d022f1c52166b57d2833260a8e9cbfd0212916ffbf46b2c867027fd5097ffedfc37b307fe2d4092fcd103abf84368871e0cd694e4fee9fe13510bcda8a22b2c24154ab73dfc5a4709f067eca22f77a25f6909a4f238c59e4536ba33b0e3c19ba8a4a06b96fa0c9f4d26d0978ee8b34622fff288e3e3e0a1dc971b325f239a7a40bca2d1f6770c8cc2462f1e767184cfc4189462122f74ffa0ec3b9deaac2feb862434384be524ecb23b34fa3c725fffd73fcffcbd58267445251216ad577234d7d9ccf4781bc4f0d427e7fff2de3848c4142d1b37ec7152c226790fab25d72e573c554a951a51f3e7d124b1c31813ff94674511d03ae7665e38f5f26bf44ebb7447e1e083ff19eb9ab2501d2a1e09f260e8dbba5ece6388f0e4b5df081d5399fff71835323ff3e4bfae455d8b4d27bf90e1e9dd02aa1337f845eaff9))))))))
(br 192
(pk 0 0 0x0)
(br 84
(br 188
(pk 9 26 0x5388eb3b2683232e944c735cfc6cc964d20c595d92c14c924dd46fae02618c4aa5d80ac2673262c2eef8043718964dad5dda2c2e0e4391601bb1b99c0c6753ee8068b1d24632270155d3170c127e2e82b89ff19c8bff2aa5d394a01df37c1cd25200fe48c5db51762c6e53ee8aa590124c9f70dd8ba7e698d1fe6e4b718486fd6539480cbab7075763f451bfee7f8aebb7924cab1fc46030dfe2dd71e1d62e9c5a12bb5bb8c0e32374380dfa250579478ff3e1d4d2372cb7d67eeff291bb3e6f938c4c747a2c5719fade0543a1382715d9f8dc694ecfa285778d56f188ae379551b9bd00afba582b8e182b1b1b8c503b2c992da67fc801a747b7c85ff61cf80d6e2b92ed5b8c4217594c93cef9fe378c503b474f2309922f44d58dc06b967eeceabb2b7ff976967f11d8f2b78ae59ee9c2013fca576df2973ef20e1f576ea4b6ad1bd2f4ab3de9b6a8378392cec2ad95d497095dae56eb30b8c5ba32ade37f41b7c5383f52d777477ed5d4da4a796682ba8ae8f718ff5f)
(br 220
(pk 9 26 0xb21f84664c6a50bbfdba9bd1bae887231740c66b97fa29d11baf23f3287228fedd51e89afe2a94f7af76495775d2cc2bd6f23b1ca863a6e928d72703c5833aece188e42464ce036f8ce7e5d98e9a4a436acc42ff0d9d47e7599f5c1ff45d506177b975be8e9b50e5212accd71487711ba2f28e975efebb2f0c8dd873f45a0f3e1135d8c4a7b993cd38c4d73303976dfaaa50b9ca5e949ae246b9c704faf9322acaeb7f70a689ae07dd35ed13fd44842f8c2e50a3ae47709b466dd111f8c7a4292f15646144bfa864cc9ffd7b52b784dc82bd2b3b3f9a3e97abb147ce2d08fdbe2ac77d138697c3799a72eb2108ff8a0bfca7925722de296d4c4b52f19b4a3f2500edaa3ef15665ac18b50eb342f485c52aa574586721ea3f0a565561bb352619c7e4a3f9ef4728ede297a2169137a5fd251f3cc76bb6e8fe25744628378ae50943b76459872075eb74a56d09794375f)
(pk 9 26 0x6696a759d8cd123746b56a78ec8ae4f45ba273199f2266fb88edbae496b4a23677bb3e3381979a403dba9dc91fd3b5959f0b80e521491b743fb02ac98ae08cfc6e4567d4e0166c38440f4ada5d9356374aaca2222a5bcb3f9a1bdc91c8536be281a94b848add59947c37bddfea53692870985ef9a9312667c94fa21f8e3b7b99a53be319b46e22dd71b92f15beeabb2e9184b32d4329f92b96b546167c9623807c96a75b7bcb9a05fb510b7da459b8d26577ade2d5a4dacd25af8ce6eced5f72b845e6911c78009989d0e953700c466d008ccfd1d861a135f7cd75d0be70aec1cade2f2908fab149f47d35d1fab1c77ec8dd413ebb273b80e1d1085f6705a7f9f23c0ed746a945269476f76ac332f67c534a802061b1740e8f8b2b79c86625b84337dd78f319564fb8d6ea5091c8a6ca8ec3399dcbc8ce0e1bdd977be1c94cb9d58e55dbc85cc31880f501ccf0e0bf8f894ab950cc8eca4fd9fcd08f8ef5c5b99967ddca9bd4a8485ce5cf9260aa52345705767eb780f4205e899f25335b403bb0cf93cf19d135ccc7fc219b7ee6771d)))
(br 212
(pk 6 17 0x79662b894f7adecbddd138a8b35db3e1726b0359bbe0d92f8bd1d861e7abb92fa3b06cff2f058f206554239)
(br 182
(pk 6 26 0x462bf54c757dae599a53b41d518664177c831dc6f37f34aee1d31501abb648cc44aef530ba5423e925f17836a1)
(br 188
(pk 9 26 0x750093b46dbacda57589a45cf86b20e046e55790e99a059d92dd60e1b9d576d433d56ac0614856f8dc8b0775bc815d6ddd72add9185d0bfe5f592d9f63ba99dc544d744366cd049e3c19348c594f80e6efd234638346766f9f6b318e7f34879e43fd570c788b8d66bc70d67151b1fd914b6375a93b8f00badc6cb41a4c23e911a12eb04e58471609377e9563cb5e5337abc8ae14b8614850bbdc17bb32cc9cf8c78f1c3aa29c570a648fb1fd1e690f3f54e355982ba763796a78e46b70b363c6ae99bd22cc35a9dd5d6376586f49b1502bdca07659258feff10a3cc5400d500f0c2e45074ee4b20e9dd4b98b22cfcff5d0feec67372303f3e6908683230a6fa37ba956031f6f7369481f1e2106f03e9d2c5771bda423450741bf3f3b09da593b124d5b93b8f6f8fcea3fe1bdcd252eb67c6f1b071e9ffc95cff5fd68a348a4b0de6967fa401a02baeb33914012ebad387155d5dafe0ca0c8c3c308746ecfda87e70cda246e6767f34e1585541bc1c0d36bdcab4fb758606f4e2bb8dca3664f8fe8f469a506ea0faf85d834685d61a766723186230f66bc8b5aeafbf477)
(pk 7 21 0x19cbe366957dbaeb41d9f9619bdff3387bfff96f351e01dd92ecb8a8d7454a35aade1e217919fa46684d7c048d7fb8def9606a51af9b4b67fb15238b4aa240f8cbe9dcbfa3617c5f6a54d1a04b942e5fd17965ba4a98091b62af143a46d1f3b)))))))))
(br 188
(br 153
(br 139
(pk 8 27 0x2bf9a17c218f0756a6bc6cbd337ce5837e189c7f5187caff286ebfbb15bba53997c31fcafbf0a6b817ceee5f81f229bdb8f663a94b26d66bfd061e1bb56df1ee94632d3f32c6e832b55f6eacaa70687e1bc7abd77c23a41d11bfdeccdf25e87772b84264a0debe2e2c896a826af85d7e06a268d85dbf1d188daaf97723cfed9a255389eaf26a0c1f8120cf6cd0988dcae10baaae9468f57891aeab465ad7c5ee5946fd96aafb29afc7cfddd2d556f21f8795e159c9a23130c462d177fc3109eda6cdf5f8951e7e79cb2359c1fed9cb9b5f518ba8d0f153dd07b2cda05bb03da40d5f84f5f372a8a4ad2f51e25578901)
(br 143
(pk 8 27 0x59550d49f5b85c4f792eaca7fb24ad25f26a5744649d8516c941ce4dd2dbaf2bc1e57e4cc96f82471f6c267e129b8ba0f26be74a6ba5c045d2d8b61e32275fa286e4f956df25dd23f71f5287d850bacab72d9341d671ab677483a4ef6d9af617ac747f59d60a4d6b9741ad50344a6487defee8014d7f9924b8cb755e6d85759ec24ce1f2bc392ca949f21808fe6d75afc0d4047ebf373adec370683f1aeac83250e5ab17f67ec902b80ceceb31bb)
(br 155
(pk 9 31 0x3e57cec97724492cf6b281565befdcd3d83dfa3921b75656f964fa3125c97ab15f96334619f9de5c784c0d5d81f0f9d29ec57ffaa2e9ed6e4b5d84a8cb467e77ca296762e65d7d021691803f7ebd9119744e3e93f02876e48bbd797e27a35942b8267f2cb7caf3909c5c27b50c9ad5d9a06a8b7fcfc57ff85731c7864c7b94e2ac5bdd2311771fc72596eb7cc615c5a09a9eb85f87ffc25fab29648db5c9a137eb8f9e2ab2c7b7c2f6e51ddc59ae236a555d325935ba5d07965be3966ff94a7e4525d76b62fcb67b8357c970bb969c5def8c97edf051957c0d15c5d744e5ae1cafc493b17ae54189e2c1dd74727fe687f5f07b5c9d850fd363084dbedb7e93e1f93d06692ad02d70b965d9a7626a9c7d76da5520c2b8664b5c613481a2f6fc64da5b71f3105d932ac1f1e055fa5c7ff0dca835a87f320f64cd263184da09b285ebc04ff57c9a1effc7f16d72be641731a956443baf120e58d44559448bff7ecaf5b07f1e1957ffba40d2ad4a5dc12fd4589c720542651d95ba322d0083cb2d7abe6ea6956d7aa0bb8078f8567)
(pk 9 32 0x95ab5797a5b2ac47e580ae5ba22ee6952bf7fdc92ffac0b7b69fe7b27fdbacb5e7f8ff9de5c691ee394a4a2975657af47da3ebe1c8978f94e8a7f879fe325946c8a8f31f2b74ab1fb39f5760a5b95e83528135ffe668796f1e584fec8d12ac9be620a2bd3bd7c623f46c3ace5daa5782a945c19b975e25ca0540d09964dfbb5384be4c679cd61741f0637037260759c670a34df8240b7e4b6dbc81abbd732ccb834346bedd1e68cce277f82a9413e6d78fd3b3492cbb19f5d34868d84ff230d29ac3335746befa362336609e36db2f4bf398d2d4ce61b35aee95182abc96272f6be6bb7c960a8b3118dbe1e07829c307d7a0c48b2eb6baed1b7f99cbb4f8c41e251ca1a2fd2f41b543957956123fb475963125cc91baa63219ff8f0fcb2855784afd1d32497528dc5c040af768123b35e43957ed88d57a0de4ce02a29dc3ff995e866dff89e557d079e52ea3aeb40ddb75bb99c044f7f9b42fbee88cb56123e75e0967cb197febb370cdb95ef64569b3e1f))))
(br 171
(br 124
(pk 9 35 0x8d118ae0b7abbbf40ddd12e347ea57cc63ba6e9384fe4e18714cdb5b699cb5dc010687fd6ea26e685aceb31fd9c3167935f82a7e973c38b167ee38e4a6d1ba64f7d66f1cfe09c5dc544b188de0ba4de1b26d30d50aafdc9135169f175284372c5972024689fb771749d9a51c38bab627faf7c4680c5d7a25bb2764eeede4ce6fd181aeacd7e97b0ec311c369efdda34ce0b5e669a65d00626a366bf76ccd5fc6feeffa1d9777f6a252949f595fa8daf1fce48b7b0914ab98b4dafb7247beb3aff92cea7e29972ea29be62de53ae693b1a9d4c9d64e0d42916b687cf80a25724b2189e2d57b86a74ece185a67e509d3e3f3180827a8277c5df986b024ce5dcd2f9ae6fc095bd59fe3f7cdb6d34ec4e13d194cfd4ec6536b953afb578c51a5b13e7c3f757b3fc5ad71c9dff80413a3270e3cecb48d1d334ed42709ae48d4b091ec13d4ce2d3950c055b5d98258e339fc68918bec7e4667008b546ea7f2e9d53b139fece698909f433f10dfef6f7f08d5e010b6e47726ca327699ec366badd008775ffb96aff10deda62c21ddae496a7752ec046536670329)
(br 174
(br 186
(pk 5 14 0x3cbd64d3eab75abb02b9254e7d6e8b306f40f15d1afd)
(br 230
(pk 9 25 0x698d98fc027b03bfa19e77816eb3ed7df2ffad0bb80aec9b30abd6e24cdde1acc4f8de24d0ea70bbcdeb76eb3ffa277d735f7d6feb24eedd18e6128fdbfaefac2f7260f75b187b77a054b37975b3ebb5babebb91b34e295e01338f6dd33b3ffed236dfa1daf9ae2943ba9a606076be6fb1ceb498b27e7ba9d9ce1b85e59f0d56116babac7e51edff97ec67148b691bf16a357ff48369a8db61261669bedb30cab3fc493e34a6abe1e34f86bfafade2772ee8b1a57fbe120325827d609eabb67d06009fb475f3de9fa3795f0f04ddfd8fd0f3393ea33086257d9c1ecf92663e68ab1fb940a8c5feb76ea9c9304c5893290c7267ed79076c35fbd8e1fe9fb6524dd6b3ed5b19094616c581528ec21f94c020afd4a3129b0467e066ba8c5aeacebb0152afac69f51f934273e67ccf9b1b)
(pk 9 28 0x147ca7df2c97fc33e8ab5fb7c2e9f327367fa6fdd0ff3e08efeecdd0d6dc6fe7ebc70f5cdd5ec805c2035b8bb92f24859b74b3c371b8f86a054239dcab5e9d5e4ce454abeb334f75f27646d181521f6ca74b00b3e27eecd3b712f35d66d8536baac2e13f0d0ef2cf90776419ed265248052ccfb7d8cf24b67cc25df58350ba37b6e467148b36e76d20c26cc3c570caca3f35c52a30ff3fc32be76f14bd38687605bebf7451f0eecdeca7659b7079fc1a893559c7d16c992624ec20c22bb4c6a7bd66f0c0d48eec09aadba0aee2a59afd363fb22a8d9ef45c056bd6eaf886b79460982a0de8270ec6fecfb6c9f15c42b778ab2b75fe3f40ec3f6dbadba0a9151fd97a55abe065f5781bd3bd34fe8260093e5eaec8de8dfc61e195e3f0deb31262bb3eb0919fe007875e3f395b7becf95f767949893039d9475f0a66724c7eb09fe6fef2dfcd37cdf29439becef657dbd77067296e80c15f7d7614e7e3677a5e9ba427fbd95dd26aff7)))
(br 104
(pk 8 30 0x102ce32137531da6e18954ec98b5badb12e1d72ff1890e1ebb3fd5f2add5b6d370d7613d70735f25b4db6bbf214cec9a49b84619cab209af4ee17d4e1ad936ebe64d0c89c96e1988730d109c274ddf5d8257ebb791f986f9b8a5c83c7f62e6b8356facd7c045b1fee2a3fb4ecab2f4f20a9d1e935d8e2cf6cc54236b895f80ae9e53bcf8c678f72af974c707aedb64b26b3e9d94c3ebab8f85d9d9f7b)
(br 224
(br 192
(pk 2 1 0x146d3)
(br 84
(pk 8 27 0x1fa43b418cdbfbf4e4869b43804ba12c6f53b1198a84609577ade7f2cc830b8a472e8ac2638de1872ce2ee5bffb8298b0099cc449b84025d4ec06b18a40c0a62c7ee3b7f0d73e438353f2dd5ec985c72ceeb0c6eda641cec55ba84be4ade7f698fcc56be0080c39678d029cecdfcceafacc1a94653ee57f3f3b8ba235ab5dc29a257e7c250e45818a657f5bc86a17339ef462ea8c24b3db3eccec83af9b6fb2fd31551908720d0e494068955e017e83a9dbddd30eee4d351a92452db1096ffd1577128467f062438b00b6c15e762510a1dd667833a2eb5f277614dbf46f2bbae49debbc99d1a8555f6d8cfae4c5fe71d3b92d5f21f5438a6eb2760269da83fd7cfcfd2569)
(pk 8 33 0x63b4e053b99cb6eb1f9a73b2ac3ffe8c76fec19e762f834431c3c042de9ff8816399d163f4ecab8cbe07b8a6983c7e9d956e8c68c721074d3e916609ab30f12b49bfbdb0d30f4edd60159a0ec7f744ab7eb97d197cce6fefefec698b975ba6b30ded2670766f44d87d0de9a6465d1741ed3832be87683a31a7d10574edc2eb67c067151c96683237a5b6ba1db6e112a76031f8e74cb56936d758e4edd16df2f9b67f3a35f7e9566fe64942a11f44abbb23a35f1dc2bfc74ef4c0a91551aec9f4ab6ebf4f1e6c3bfb84a03c0c3bd7da60d)))
(br 106
(pk 0 0 0x0)
(br 84
(br 244
(pk 9 26 0xe182a6ad6551faf27c70fa3c7dc493867156d99e6f29ec2744fec6af869bc1a6adbe6d27d5de1501a054d24b27cdabbeb412126eb33eff446cc3679317586314de51053d599ca4df70bad0e01bb3f95dcfe0ab4c6deb4350bac24f82a959f7ebdd0a81a7152ee746349d8a43534d360d6760546f57c0c2900da667594c57a275b8a8153246f74ab2762ace2ba53b4682a37f793ae7c063bfb2760a9f8cf82aaee30ba2ba46ca3295fc5fd3b27f4c055ec4fa7776744dadf184295d0a7b645e99448bcfaedc545700cf23f13ba80855b5c9a2b90e2c27004fc438b38e0335faf860530a6c4fe99bad3fd04b38db5f57da9aecf92d6a38a81bb6d32509df0d5f24ceb77d37b74677b19fe1a9537b7461fd2100c94215db5c5aafaca831febc55bf5bd91ae0a8c5d19db3e2d8d9beaf6f64af7b6bbade9030bdb6884ab7ea3606805a40515d9f25aec0de8bbba2252adfa8555f7b81b5bcf2eb6345fc514089e2d0e3f21b840d3ac19ef4cd731c610ae5583a3f7eb4cfd4b7512dac3b)
(pk 9 28 0x3263fdb459b6022bacacd60ae06e33ad2635c155916449ef989c33fb00c3114f566f809bffbd5959ad666f80d4407fb693c99282559386a7d786899335d26c54e4b26ea1aba30ecc9a9d166775288a60ae3725ab3745cbb9ae558fedd536d3126a2726f9bbaf5e2ac010f67ad7d98a86f7924f6c5333944eadd031fda7c597189126df57d29c375096d2c2a49085560df6a5906f6fbc52c957936e98a8fd9570ec1d0e7ad744276f809e28b8db5e6d89c697b4d934438b055aa1c531f9ab12abd36b905670e52c13ed80acc64c9414720163af816cda8d3b28884860ebfce5272eb5c0eb5da4af398b409344f93bff3f00f6cdb1f8082e0327c536d82abc02fd916271969a76d70909d9c86ff2680c7fd48b0c40403394ec931faca29a59484e27c43b7b037a8ffac039d9d61712c9e2c3d8b92d3b1943b796b89d6eb09ab169456edbdf01934147e1aa1c570f7d75e6bae4a79f))
(pk 7 28 0xf985725a35ba17f64d419c70ee0e89c87162d4ec7f290b4a6e14391a02eb339167f5ee14389eeafd5c8a63f0ee51984862d3aa599dd6186d415d8a8040a94734537ae01569b0dfefd7599ca263f48ecc4e5b5a83a3f21c5a6f3e3aa76469394bf5366916b3e2422ffc7fa6060093eaf0de0df3b7eed8f7368c77461d83b461dc12c36e96b7ebb67c064303a4e9b41ba7c7)))))))
(br 174
(br 98
(pk 8 22 0xbf1f946ceb7293ab5f8c67009ff1649d795e6e14cc9baea8a518918d4e966fb5c9319bb22d8e568dfd5f590fb619dedd61e6992c9a370fe779f1fece0f033a8cb8c5351bad61419ec3701c3976026fb3927e4a72062d9f5b8fde51d19f8c6e5bc399f790300fac14f5a01b1c7ee35951d079fc5cbf1fc26cd14de465460f7596587338669c4db0a0c439bbd961122ca53a594bfe2e6f)
(br 74
(pk 8 26 0x25aef8401569c27bebaca30ac2dd5da6c37a1dd1947ab006fce5cb21e6f459a43745966b2ba9d4c4314b2b5c6af193fc969a188985c5febf08bfaed8665a2cff4c293769db6ecc0c6bff956cb6733413291209bdc203ff367a64b185162d6d83fd365fe8962e01092fe678d04c699b34de8b1fd364b4d16dff85dd4ad70804bf99c1d1698613066daefac8b4d9a7fe4d258b483455d698c2e871f8ddc661997b6fb2309fb092fc0c65d79f005659f13926df5394bfc04db6d206c614aedf46267f8c298309ebc4b6db35c6f1f2c6394cbb31c138d8b00e6c4b22ebc267be7d1a0a95a0a75e8c14f3e032595664031f926125fdb9b82ee5212b089c9f5d8fe376f9a6fd2f6426ddc6cd2b45351cde04d46f7d7027466e2d0183aeacf3b)
(br 192
(pk 7 27 0xbb4de52035b99c2149b921dde46b9d6cd9092b85f7b395c5349beeb1ac3df0c9334fb802309f630d56584fc8d1f8073bd31a67290b97c612ac9dcdb2c1d8542fa6f46b4f7461570a9267bd6985bc057340e886be390ae13bc39474e29232feb94e071aea465f3f31532e6f5cbe65afe40bca0c5a271bc5b374c42bb245984c329d16a39b38a05615074cf5bc7f)
(br 62
(pk 9 26 0x45a6faeec92e59d807b630a1d06d700ba8a309eafc84829196775abdb61f91de5871ffab7199ea6f61ed66c7025afab43b71abde4023701a4ca98d5d7759d7c4b37cdd9f45889206d77500b755624dfe55b264d1d6edd18480f84127fb38fd5f14d963384ded9fcd078708d403dfc926f92678aa77229660131527d0edc6ab0e18d7248072643b06f455949d4b364abc0de5980d9adde17933a36a62ad7afd3906dced668baee018065931ffd0ec0ab3eaf130d5532761d27706454c324dbe2cc0aa0768b6fbd95657a765777b54cbd67d16577a33dea9f24fb802dd04c750e1bf092eaf5b81bd166e101f0c64b1855bdefaa6455ee2e04c9a64c386a631ff4efd17727d9d766ba4c7d3f1afbe527ff5867438a51b53af0677e7729c6e3f0103d5f6e81806d5a3506568f6652ccb2c3ab01893c996f23f41cef3e1eca5aeea010c2af1fbade4c6260981c58068e965162f661c5c172acaee93668047e6ad9dd6fdb286414ace768b0b98dbefd594c75dabedcc98cb340664d3e569c301ee81f7631b3953afe10dcfd2ad6ef659926eb29c0c7b51f0831db019367712dff3b2359c4d832cb16cd9be15)
(pk 8 29 0x1fe6eaf8b4395a258be65eb8062601f50967c29171a4527e0dc07968b0bf930d5fd375d6f38a65875c2012b7a2c09874d9562d8d268fee100b5c2fd199d3b3d8db30c870ed18a4531c3bafd71abd6516a9c97d6127fc588b8d033841500878fb606d72ca7d71abe2c027b9d9c201cec35b97cf60117c0d2967e43d198641ebe9d6f1164581e9badae37418ca1f3e4391a7e29b4c8deba81a2c0217daf5f0f6ff259ba6c02d745b8a34a35ae1ade55bd9cdb18a8cf9fe9a2fc7184d3618d3063150689a6f7a56f17c031ac0a8e546717ddde86580d4ed2eb518e1d7833c744926f6186ea7224a8c5cd317cd7af95f67ade8d1fcf61ecd)))))
(br 189
(br 124
(pk 8 24 0x56b4d9ab54698c14470ef2299467f88cdd9dd64b0180bc3acde53789e7ddb3dfa8140625318fe835a88c4e390ae310c607b664afb9718068727c1453759ecced31336d7459b2e2c677fbe6452dbdc4e15d96eadb518fff727cfab2a6f01e9b34af7b2e77c6403e31742949edd44e437292c2eeb5e4ad1c972c64bbac4f8b192e40c4a01ae78cf70a3da0e1c7bcd0d22346a365d6da061de5ee6f9f)
(br 104
(pk 8 25 0x20a04a661ccebf4ec327154ecbd1fdf4dc70e1d8dba6efb85c013da7632017fc72b288d4a3f9bb3d78678cafafc2edd396bd3b4d24c6729815f8c39632cd0e499354abf0b9ec174bb90cffebf24c8e7d5783dab52a1c96e314c7b578c72d3b0b94996b53952de7a80bae4b32cdd6c370dc04532becec31b50c672cab034afa53246570c928c956b3593edf16ff96525f93e0685752d1f25c1e0ae30b82f3b2dae73e21c7df719c29262985cde6f)
(br 214
(pk 9 33 0x46c5fa36bf8bd5916531fd906bf6de594b7c1f5e4b57dd65d0a6fd9f6eeac96db35f4cb32ffab7c1e1bd5f2edc86324ca4f1536acaeb21bd8dfa5010ce016daca0f57cba7b65948ae2eb7c236775172bd4a72568da30e37c619dbe15d9f69c6cbf13a05badf0aedb0083c965d1c94ad917378fa5f80a947214d72535d36db6983dba0130c96a53d991cb470e5a9cb7e4519e1cc369b3e6e8b803b643cde0f2eabe39129ecdc0adb19c8c2e5d0083d5f458e467636e8940de4030077ecbd77587f3231f964c57fcafcf62b95a57e6f234bf0352a6f3d8526fe89c68b1703dae4a097c9c9d66719469d77e9b5285ebc41a1cf6b9af7585cf2060afc65ec89464e3558281a13d297e699486ab28e443170aef24f95a8719eb9f0fe297eaa6fc54ab5282deeb25abb81a01194de030ae390bee8ee75338048a8734e341e20757ae5977c873735c14f0fad02b9f2cae50a33d770181a357ae648718eca325df2149f66f3d82cf56654a190680d584ff65e8de0df7e4a1fd4a9bcafbfdd137af61cda837c6d1aaf81bd135656b869bf8c5f)
(br 192
(pk 7 28 0x15eb50ad7a1c2e6d2593537bcbacce148fec9846ca6bc8ddc86feb503b3ad6d27d0fab08af5a3f9b503b37f008022b9ae145e9b82e060a61557fb9a62bcc662cb4692cd3870096e365a8042e63370dc2d182336c6c077648da768700bade49bc8c358ee5ad7c31dabe894ba7b)
(pk 9 26 0x8ca53651c592cffd334bad3b3a8187f9bc1b38309e6f75cb21cce6e0dc5f3edd06b0afae21dec832901557b380cad294c867c8d5b7dfa2bf1973378da9bc283fa076674da6f224abdc543ff445c524b8a8fe0d2e5d42e8544e06804654aab166023fb42afc548a948dc0ab5de4ab22c522ba1c06439c765672b4a53219338500c03af8ccde70c3569a8f926af365f3c541d1942a390ba947f6c63695be941b9243f85f744c0d9d18dcdd6b9261aac20553795a0a698964e2ae8c8687291d4c78c4c132e8ee22af67d15cb36585ff70648546f6f6503b3151c90fab7b98cda9bdbb924933eb8dd12521c3389c19e39c8dd1a5d11b3ed775bf44c0ad790a8e47f11cd8cf89f92e4836327cc8c70bf460c93b6913119b2f9e2aaeeeb42f864fe7ef8fc66ac7f41daa6172ac9db4827361cd1dd92bdc61710ba4466775af1c2f8e477744830a5344d17748a64f9e50fc679322cc5f6b815e76f2e89661dd964574ad55f41d88cab6737f0c720c9a391bbcbad280f86055652cace33990ffc61fc7777a0de4992813031b86f19d66839bc390680ce536124c3575b6df6402a31b9470e2b89993578ba4d33f3b295a8e429451bbac026743acc4beebd)))))
(br 186
(br 108
(pk 7 22 0x1b89b67085bbd6e8abde2a0c55b4e49698fb0ee439face7e33a689b21a302aef7b336eb43b956069ffd256aec8d997f69a0cd3960855fb914ba316459d1649196439b723704fc8cee286b6999f692b47e7bfa8c5f10e33ab3ac4da61735e8cd33f34e2c5a10949d7c2f7639d2ba38a17dc65d7faec8fec3c1f)
(br 124
(pk 6 16 0x1b6073b92da665e7c246e77a1372d02659bd6f36facbf2509f03175fa4fb8d5e13731609b979f708df34ce46d18267f)
(br 104
(pk 7 21 0x750099d0e67373150dd5f7e177b8c4cf8931c26e38db9ddd4b64b71a68243c06ae9bfc2035c2b209e93c8ee004ce219dcb3027284c13e90dd5633985d682826e95915663055dbc737c055fc92098ee709c23514b8d5e256ad5fdb699ee9b2eefd6cfd7494c135d19c3c30e7f5c068c27f)
(pk 9 29 0x41b49560540d0dd6545ba4ab6bbdc0d4ee4492eaf6b7a0402fd18406b0d1a0dd9630986d32b7c581f4656fd7c921bf9ad00bdd8ebf0af37fd31c346af0780c0f6386f459a74d7e4d41d95a06ba23fb2cc06559bfaf4a30688bfae996359a57ebd78a0b7bad0ae77f67bfba2559d10697e35a0c6fd1cd83f97cd31bf97f309becf8cf16c33dcd24d0344379865ddb28c5d63815034bfcde9bbfb6a2fd72036be586b752db84033f7587d8082fc18bbb957b56e3744262c5b6199db64a1a43d7e420c79b3ecbf81a237f4ee836d9866910afd1776487056e9a50612e35cabc5217529345367da610b249d1af7190e2c3727c5d22ed724bf442066b94b76cff58d71fe4c15c6317cd76e89ae06124d75f096a2e62f24acc0131aca14c5bac06fd054b33e0a603324334abdd17e8c206ebed80d7b8a5bece251322c1245da8d38b1f89ba884ebb6d2a3137a6ef4b08341be99f63ad1c19c62501b39061e1bf9760d6d82abdd20f698fbd72940dbb2cb5fd7c4d9f6a99565930d7e8dea076ea8b00cbdd300d3efa25687dae87da2484c0f211dc0f034267f))))
(pk 8 30 0xa4bdd36ad023faf5363fbfcd7cd9d852fd9afbf5e45a343e22f4edccb4d2bc3a2f574964595e1f7b3862776f4f6df13d78575b89ecd2308facb7f22150ffb9ca4b8bbad8b6148b1709cfccb7b81883b0bc2a3f9b4bae4a3627792dbac46cd2bf5c7e030ae9f0df6b80c9fb98b7b85c14f6cd5bdd88baf251b56a250be3f076be370948d748fb46c7f3f75e0a65af496232beec4b5b79757b974063f87))))))
(br 64
(pk 0 0 0x0)
(br 196
(br 174
(br 230
(pk 9 25 0x117a626f5521e9f4dd651f67dd2dc6f25cd3333759253ab4ab2a699134f7c8b439bbc2aa0f3846b3d88df426fb703e98faad8e8cb14a1d5fa60dfbe2f75abe0f38acb83a673d8854ee57a996e294397b2e1630a55fbb47c45be8eaa63ac64baf7787ee01b86eb3278f957c81c297b0b51d1154dbeaf272bd15047867b87147bf3790ec654f84ce28fd3aa61aa3ae119b7c975590ee156f282f11564ebd0eb7dd2281dbe06b4ec616ade6f7095e665f91474a7a995a0196df4dd0cc6a5b9f554a5e4066364dc2a989c5394aac394f379eead10efa47860bc6e2213d466b70c97d2376ee511670be1c67632af583c8714bdbc82fdd2cf094f9f2dd14f7dfe3ffe64c4497c66054354748ae572cbdc67290a6be75d53877c25d9edcf7cf8c664dbeaafa2a6669767c7ddd12edd9537d5a25d3791384667d6eb3f6ebd92ca4ff5a1c06f2aa6315b5f3c5f75b8065201eebe9fec7d4b86603dbafae5e157d9f1491f2c8f79643914de46adc46fc8da8c467b554de632d8bcef5b60f165c31a23a7c3254528a8a9fbaacfcff70abc525957d932fdbb4eeb79552b51d2bcaf00fbb7406e11f62b52b1d0a46f31aca25a5c8ef26fa70bdc52af594e1df4de59a9ea693)
(br 224
(pk 9 34 0x6d8ceef47f24c97cb30ae0c615fabb66d8defa8764ba3a9bce3f6e1dcf3371da24909ff672f73488ddb28c657572f88ed5f6ea6f719f82977a4f18a9d9f0e9786f4ecb31ad65c95cfc37befed2deaf22a4ba9dc33c99596cf9bfb3bfb3dfc6b4d2e5f33e57c72b49d6af9f5ba4b8748a599f804f396a33ccec379c317f8e72be5caf8fd9765a760149bbddb25f38a6fe28ca7af92636ea9264b91c8a9be76697199cdfc03329099717c8b28cbc771feef4d259926e16d9dfd81517abf360ff37f75b3ed5a54656e92e7e01659c51b92daea7db65b31ad0ee4becba8fdc00786ff212dd6687665e6c22d7dc29329c6e057dc9b4ae24c5f0ee2fcdaee0fcdbf740b921bce1eacb2b2a6f1929719e9d6e2cb1dca87e7215d1248ab74397cfdc7f6c95d36afa343b9c536c3a456bbabc75a2c853b00b7526e1348bdca260dfd1a2370a8dc65197abecd25faee394584c1e9bd557be9843b325ff6212ff1a5d9cb8fe0e91bc506b360b78d6abd9a11b4dc3551fc2bbdd1518d2677f67bf893afb97c57918ef7e1e66c3e9bfd1b6cb30fd361df2ee3ee3231c8ca13108216d8ddae9b69b768fdc23cf937b48b6931a5eee35780424cecbaff2c55aee63af8b319e6caee26cf9deb4d5fcd07d6f15a476e576df1aa6dd3bd6986f38cbcd2ab)
(pk 9 32 0x6adf049ed651ecfecb23761df1f2911b948a92655992b08151fedb7b08e8c33eb3aca8460607c3b0dfe760d6c55162768bff23746f27ec71fac462611adf199687568c98a4036faca0775c6cbd169da6f46b5967b27624dedf8a82dedec93595dfdc036327c7bffb4690ab783c3bd72b97918662f4580c8ec6adc3217b86ec6f603468bcf78d82aade577231f615d1248d84c4745bcaee19fbb2cfeda6fa71f6eb85667b9ee5f9f19a522f524ac25188c63f78db7d9f6edf8ad72bb8d1a62a6ac4ce400decfff649a2dd632f93e10751d1268b297b46d0ed124db8d7dfd909b675bfedec7b62af151df73c7ade69184e13ecdb77a1f7a657acc2b9d6fa4bb8cad2f194e35b0eecd1679630a2c022ce762cebc1be8ce1220ca5eceaf91a67f2585652cbbf378fa46cc2f72cf2d991b32f3b67d9aaf8be2361bcb3db7957dc50bc7d2cf6c3a161e12cd9f8dabe6b41959c8dcdf4e0dfc3ad30beafa8ccbeb7b06f356a3e4f81d65112592e516e8a54effb0de877570852dda34ed16677b31543b67cdbaf8f633599089bf4c1d65d468d67dc2309ee02afbacf78b33d6faef53)))
(br 124
(br 199
(pk 8 23 0x579b9c27eea02af16a1dfe6e92d6c87375c8cf6c2deee99c39a2986e0083cece11ff5848b316cce37867c32be92439dd136fc131a2cae5874b286dc674af18a3e46e4331c929c6c79678a3dec396e30988c2f254757ee89b77c8db2d731621f2cdbf25999d9717bac247e8b3fe760611093a336954590de4359d1168cc3ad334badecbf0be9c95173dc5743b5b9578cf77fc74bfdf29ea60babcccda71a9c2fd138d540e337b019481252b7095caabfe1196c1729ea1493b8d0ef271a2cb309936e5d61a6a979caea9996e31cb5625e886b759c534bd90e079f)
(br 109
(pk 7 22 0x19a675184da62f118b51a171121998427b5951a130041d1652ea14ad8021ec94cd55176e6f92a53c616bfdc61ab922227c52e36fd5cf8951cacd7e7d16eabddc916ca5c68bdd1fe2f46b8755ab1c9346eb289445b6cf9385bb189c2fcd16bfc4ae32d885d121edafc01cadcddb333d84f099f03)
(pk 9 26 0x75137c5e9a1de487b91784e5332cdc6675e10dc0dd6518099cdf9d83304e5f0dd5c26775bd8ea0314dd63767f949b29e1c4e07cbdb34d169db7d72eb338e56e3364cd34ef2c0eaf46a19ca09013d99c962f34cdf347b5c8b7c62516dd57b25c90ea745e580c02296d96c25556e7ddf0a59ce1eb198e4454c60e551bb1a69699963fbadedd55424539387f4f94b8d1532dd76c45786bc5b708660ec929c2f6776bdc2b91fd1d27c57eedfb7d532bc94532b46653839927d5b8e50c1988b8d1503a9d553b25b26e57919c2497dee2571aa8dc464b7b1ed340d2367f0f7978770824045e64adf34268b72c24a28d2299f3371b6c52aa3db3e633700802062b5c67d8b0c7960e095b0a5964e19f5852e334ee85201f71d7b7c3c318c525b8a5b6f2a3ee100b75d60e55a70cd578665dc80f9301d15ca64955bfee33ae5b6eae1148bdabc61f488ef47b6357d393425c65187103b2cf7c948d9112abdd496aaf706622aa24a6db1892bab7b26ddcbb3e373a8d63dfd68a04a2aaf22322babd8cb7b7b94452db6eeea5b72a051b5509871178412022fcd1dea34dff7349cf1fff)))
(br 104
(br 125
(pk 7 30 0x4a88db8dd56a85497552aa9804a4e1d75388c8add5f9551543914fab7ff5292ee30b9c74de14f2a54e3f6a56b8649b6c97366d9135cad1dcd775179859f16114b3e25b6952b537a9dca25757b86b25a1f2c1dea04cacb88c4a30a6cbc3ce172ba926120f65d347f9fb2cdccbd3)
(br 119
(pk 8 27 0x48257a452b4da631143b11189145a74896b97f4b047c8495cfb36cb26dc53e6136a4d92c3ebe5a29a10df81126d518794a23916bcb7ea9adcad1ac0d60bedf289e63371ca375a8d629c876cda56a1db27ee2be3ecd9660f124d75997ce91959c085be59f8e25113c756eda65f15a62109b935d28766d5fa6fc9e4772fc8a2ab5f6d666311090485cc61e328459b997dd24ae877c212f5cbf2f784ad339365a25f909449343bbabc717c1b84907655f2b9af9e5c75bd08784b58d863fe2f55fade0dd66132de395c36aff1acfb21fb65af48aff4c3b0be1dd7e6fe1124c8c0c2423919d7c6e2712d3bf095f45156afee9f31b81c669b6713636d719ffc930f7faf89ad78df2863d7128e444ade935d548c8edae7d12118bdaa672dc4a3b2913)
(br 98
(pk 6 17 0x1135e6c71f52ffbd8a54aaf117f9794c29271b9556a22ab6704dc7c2498527e4b07b3ed3)
(br 115
(pk 8 32 0x13d77cd96e9719448a1ad4a1271f1c53a75ccc45c6e525f556ea04525142a3f22bd82635ff9c7d7ea54ecbf86b1fd6ff1c22eb9b9c7ebe748be0a7c71c5afda9ae3b96a6123454aff0eecb1ff9295d21dcef59725f2d4a4f65e0f63db7f563ecb2fab797bfe1ac3b8c2afa779735a70b7429a50babf366b85ed74089c6e22175a8c2a9f8ecb4dc6c7b89b8c4555d2ab08aa96b4a277667faac71bd89d68abe3721ad44a4757a1c3be59feb50986aa232e94c252827fcca1b94b5ff27f993df3f088cf74257f9567b2f04e3653947e546652fa52bc71fb2e17cab10ad5ae81090f144e9d72d44abe18f90ab5152bda76cb07f5)
(pk 9 36 0x3b6ebf491d6570dd985f185a6317cd1b15ffee3122736cbd63136f70f9f0db5edb6994534fa3ff3e96594fbe4122dc861cdc3707d874db56af12d9bdadc7fff7922a3612441e1bdae585c04af3b86a7e67cde1cc6d73eabc1e424369826d5d23379af99f2d0cc441396f20f718bd6bd40d5c66d129dbc8dca610eddff5a966426d2b5c63325cddc99445a16653ea3df96984c5fee2a6df0dc8e588ef62d1884ca22717817b510afc4f1298dd35f7914cde1ecdfa52686a4571f2ad1b3c871dabcfa776f9c53ebd8531243089f5be66b70f64b7b965be42129bd67fe12ca99f4df3b35f4d5f08ab72d4f7215a579f4b092ffe59ff37a042665cec2e1b4123fb5c63beafa972d6b5654ec5a4d2c84f8cc67b9edf34084cc6271fca9361e4b178f617d9adbac984c5aaf9c7ebc5e4b1f9bbc88a4c5a9abcfa0486e93e8cc531683d1b7f9267f54dbe1)))))
(br 214
(pk 9 28 0x1bebc235f13ec54ab2bc5ab196bc24fba256b742e55b4c1d7a1adbb269acc0ea746b8402e4966814ed5bfc7034d2e925f16e461d90d765d119d4ca991daa64472632a7ab5f86a9bdf26cc6f65a97be2a3a1155f7556b3ed75f8b2c3ee92acfa2c06b97fb03f2e43bd96528fd78fc867d5caa69d8cd1c8734c3c9cd36fa4c78f4a3f69f087e1cd2a07655926bf7140113b87a49422ea2518a6c9b4bee3e9d97bc61617d27d532fd47ba33eb86652751ad9f2766ed18b9c211124baa69bc67b60babedccb14b2e8766d8dec70a90c6508db73667db69be3a4a87f224ecca17cb2114de7f66754d3655f442f51a6d3be336c22a354cbdae54d8ca3af28f97c3597f0cf2e328c567654e1d85f3601a31a9ddf9d7a49b43b67dd2e31848c2f6df1ca9afd671b03dae9bda67b25915b633a6c2346339275e2ded95f3b759d203c200e580722ebe8cf64b290f75f9f1bf165febb3e9bc2e4b1164e4413b74c435964e2b2deee42565b5d37b6da656ae472af24c2dcf8a6eb0092dd4cc26f2500a2d6d7e45eeb3e2965a7631318182b8dfd9fcdfaf508e4e8b151295bc6339973391d3b894233f0301f5cbf9bad7a3579ec7bcb0fd5a1fb94061c77)
(br 224
(pk 9 25 0x2504f55d11febe5adb96a723180f545c9b69074811ae0e1f9718c4a179d95fe5f2763b9e3f49c22953baae40617d30b09f928ce4eb9598c6554a8deb287767c725941c27d334fa4e4dca8dc7ebdc61358b81a376b8576e8948a63594970a429094cebeaf458c401370c633daa76d38ee34009fed866d7e10fb5feb0da4bba758cd1497071c3e481c0d318046e695b8cc2f1394a6f0ae03a701c07ab9f052b52c8c59f1fc1ae8abe37755790cdfd966d3397189651dab6ca25e16b858cafbe8fe7e1f948aa7f9f139b7e5ae71918ce0210a3a7257c721767db6599449401ff0249af89c967d78e9bcfd1a81795388f4d5e2685f5e6f0e26476a767cf1c4ad30772fb865b9d346421dc7f4eefce1c397848b5873929d14da1ca8d1887212921bac068b4ed9f43b33eb31fc66d3135fb2cd3ee5b)
(br 84
(br 212
(pk 6 19 0x316f6f85c963fa1f8d9f1395a1ffdd153de152ccf74b9c9d705deecfb692a46719282fe367c96d581adecb924b967d138f74957d19c0eeb4dea56ebdccd6e39)
(br 236
(pk 6 27 0x309edb71b15a7f6d714b2eafabb846d63b199ba861bc7f05c8b7ab7a8b788a8f70fc63d91965af318171ee1c4f37a1fd88da88c26b456bc71f468b7b685ac76abf70a487e3054f79b37d2e87639)
(pk 9 28 0xa4290c5c2d3aa3d92cd362eb282fba9bc97386bd9f29d1c0af2a215dd26a96a9664770e1c23d78390edfb73756ead38f82a57c296da77bec9a6daedd67f8c47631ec5581d1603184962297eeb3e0babd0af24273fb376d443ed98c9f1fdb8f7c7476c0ea569b7fc7127364485455888fa4e8708852c645a3006bc234a42184bda628fd7c4255b496ed378e9b64c16f7f945d5d152b74ab1157da80678e7ddf5947f087a88ba78c746ab8c06df2288852ab1bb26dd3741535e6d0aa95a6cfc6db42153fba3afa348acf90c8e2e0336b84178b8b917df577292bf747b37c52da0a95a0a59f57badb7d1e326ccc33f19b4c2386aa8f915378fece889f6d4ae319ccc9bdc697cb262a854ab6e9285c8bb7db6550167d5ee127223275ed7539652928d4b55c20e0380eab12ab31fd92b48290bb8fb4f7cb24b128fe6fb75b7dc3a2dd7911b38a455a7cc6cfb845d5dc3daac066e9ffb8b0ee82a318adf74d19ebc1214853d167018875497d1acfbc80e9fedf180eba8da061f82af256b3fc6a2185663d99c961d151c8dd03acaa3e6ec39264ac9a6f5772a896271163af937948556d87e34692a971cc3b)))
(pk 9 36 0x1018c9b76151fdae598cc1705f76a9fed8176eb5e1543b7b8aa2eb32b4eb5e2fd316d0e6730805f95e1555458c2013386fc9915363fb43b02a568442e17d5dd5fd185b4df0a95af765c24ceb72fdd1a3cb05c6dad87eafd301a1d9efbeb29646695854866fceca321438b60eb7292563a0bdc30ab1851ffa2c8655ad4ade8a76d343be30f1f8d6ecb86f5f8dc44bfd185c3b9a50aba5cbe30abd9f0d600dc2b6874b78dfdcae2f1fda1da8dbfa6214edb4d717fd35d96dabd3b71f8a78e178a596cbabc378b49ad3e899455f73ded4d71498ffdbe55b3a94d762a694de315aa11f2f88bd5970ef4e9d8da0e2253ba597cb00ad3837c2b5dca330a349de7c3ff4431b740eaf4ec37c2a0576ca73294eaf2c81c8558c452a36ef8abaeee8e99667b88f2b90af8a43ab4f7a9a3a0c6aa4d14cfd4eaf1b97804dfdbacce28dd6af13c771a308ca8b1fcda4567cdd234ec03d34d822a1f4f892065f72ba3443f1268c7fbf04ff124c655c2a065ff14c9c743f4edc3599d1a98b8d7054652b429c57339ba456c420d73626cbdd68bdfe8b3e4df96434eda68ebc554f8d15)))))))
(br 124
(br 50
(pk 8 17 0x2d4f7750fccd7287cf8a72f5346e23450dd169b074029d9cb9b960291dd93b21658575cbee81a65fbc38ccbd5c93e8a26db807dd1719d8c26d782a67ea90eb90a756ecbb7b8579f5c81d97170a8b8bbbe64b3182bd57b9577c2f7dc8b630b92d9b9f0577b81c97e29064343b34350aedd176bea67bc74146652052e90a99dba8b234740b3b0329d76b2bfd617933945167bd5504e032dc5b350f9f03b9645e99280699be298a99b536599c069bb51ba3aa339)
(br 78
(pk 8 22 0x2dab4cfa77a03af55576671b30746e8ea761496ecfb1a1d7615c63df2d86614bb7d015d60e15a5a6f53aaae7748c7fe9a779625b3ea765b4cb6af78abb5aaa8fb78f1b5798ad525c37a3a0e948392f746e010de141711d395f6e2795e9f06f5e4b2da9c0353375610a6bdf4dd16cfd1467054d3008dc06c62bf4cc603cb0bc29a30d896cf902272933ec63498d6e29cb0dd9f3f9d84f9fa8d0e6340b2d5e3703a77770a8a9acce4b51091)
(pk 9 30 0x22dabdc45931b30ee4ae0ed4c7b211eeab0ab271b4763bfae4571fd152a6e2a67dba4bb56b71ca8b793eaf7baccdd6feccfa363790ab18356e9187c558c14b6690af8b78cdea6992e36c5bc2e55233775615ad82385514dd2211b1f8a08bbb0aa2e8c4578445445dd698b796e119b6b531f60d929a6fa67c174559311515d5e1bdf8a98a8fea3bb37cfa5b0394565708cdba671495e6d75112d8c544bca0dc2e4b7c332503a071298d164b752d805020318c1d236f7f8729c233f94867d6e14542936857725bec939257a1f3e33f14cf8a745496f643a28cc062903b95c3baeb432fc5e1895f7fc227e0d55e53b924f949fe44fab28fea801070eb16cdafcf9be4a67e1c87dd2bd6cfae12b396ec66da947e28dce415215386a1597c7f6f93e64b26bb6e85e0e8109fa1562de7d7bd01a9d65f2248fb3bf92aca42b53153251bd46f146e929c8351d)))
(br 116
(br 206
(pk 6 18 0x22a228ec3083671565b4c5941515f146b0de476fa1117b18bc0aa2a013e848cd6e0d71d82a76df290371d0670a9ef4039844e9db4d4ec9b2ca721455d6bdfe3637f2f55f)
(br 174
(pk 9 27 0x1bda6a74effec3ed1522bc765d061ae62b1b0efff71adec8e5ee3f85735c029d9366ba3454f5cbb40d6f3661bfcedd4360dc857f1358631530c6b048a435c191b0b790fa68931d01b14c6f2b8526b82bd78d0d8170ddd8fd7a2a6370d51de4c8a4f85775a454ab4d98c2fe282ba3a47634bc290e9edba22a0e9a678b371ae5f35c6b18aa3add9d83b86cbb77f65591b22a1bcc6295df5a158361add685722a46ceda7bd903bcd8ab8ef2b8fe46112636330ffb4742b82d4cbfa249491bcae19f8acb83a5e91b36dd3d957964ecd321f9555c3763ad17474842b82fc90d48aa995654c8a9164d110b8dc5333cec46c6e210dfb9ae8dd3179ec2b4f9ee175e8574e0dd6f75d55162f3d82df5e3db4f2f742de9846f4ffc8b1a333fc9e69f514c8b9b34cbc2f3f1695f0e268bd9c124f99cb7e4a6c2e270aeea3f0108a97874dd57992df5db92f144545c156e1fbad7d17a9b2cd50bbb1528f8262cb73791835bd94c2a05f0a87401036095e908fcab69b153e9767c505bc6b55f5f)
(pk 8 26 0x1ba17b5cddbb2364d961ac855124f66338a35a01d5bd1515e525b014f7aa520a69d1456ff71b81c969dee8ddcb0b9113fd6a2a16ebc6f29c444554f5e3302d505354445c2971506f7b26581afb0a9ba2946c760471a8a86b2adcaef706c840770cc71d21578f362a68aaaa3b114de4c45aac2a3e83ddc6c5a9f62f89d81b537b86f038e4e2a8ec1557c55070d96c3b97f65d5e31972afb509559b2bfa67bf8fa298d2a61762a0e6d46e4b5c84f8e0ea762f9771d22a06f4af234395e078549bbb2f75e8e1038475423763357c2a2d41c66aaf2876f8882a762f8a9c2ae2a03c7445bfc5)))
(br 232
(pk 6 28 0x439a8a867c875c5df566770b92c9aedeef147f287a5153ad0ea2c233ed1d81a259b29e76a99742facae83b23c6f)
(br 108
(pk 7 26 0x7d2899d72296ee5b85762557a0422b5e3733a06bed317a0d3b08aabf96d2749f842468b2e83a016f212add7fd16afb2e371f9459ad378a47709be4677f65397bcc78069c55c24a2f91e41abebb2e8d66deb021decb494f972e83af7f)
(br 100
(br 104
(pk 4 11 0x6b9363617dc22511ad487af8496c1b)
(br 220
(pk 6 15 0x215083455532ce36e111d4540eb78b6bd57c3ba843959a6e775ab8466b92d958cd55c27bd43af5028548a80dfe4a0191a3b)
(br 120
(pk 4 9 0x78a2fa35d4063f476dd17a6e8f)
(br 54
(pk 6 24 0x196aa1a93f935dacde297f4ec5ecd8a5bae123a1c599f9c2359371d23b1b38a87dc7a3b196bd47c6bc7)
(pk 9 29 0x13b333e91c3329aa8ad725b7091f0e65f50f153b8f31bdc44a237578cd727fb23e5a248bc25d25d7923c11267623758dc751d86b08fc55550a9c0c46471a634daece1eec748da2a0d65dc8f7ec17f8f8dd6f2a662aa13dc86faea757a847fb118bb8e44542b9579f6e573dfc8f1619f34b866300eedef1b8eba5e5427e4deda866cf98c2e811491ce54ec8d55c21f7ba4774e67d375e715116ef49d93b77a475162d4096cfe35d441c59c3e5f25abc475bd360663792cd991be5f2fe46cec8f971e45a764ec962f0c75bffe366f648c9dc6ba40a37a9d42af23b368a854d1d40ec6f29236c64708d45c2468ba3b62a35f74aa55dd8b5c92de4cbb506f1606e923646118475ee2a473ab5c963533e7e15ae676236bfa7655abe3b0c3c2a1f146922c312189c5645572cfab7b85d40f3b0fab98ea7c8fa737b35e22d5eb2a2be28be366591c56e127dc32d8b65e7ee932ed5421ba0516b751f25c7dabc37ba54ea14ee3b0b7c2a67d654ed36aa4b178ccefe4baa63ed4e04b1ae153ecb31bdb4854d24ae2158b22a77060da5bc8a97f72f9efef1cc55362f78abd1287da764191ca2331079f34ba5d47dae406478b02de8f1f6e19d807e6150fb6d1a4fc23251797477)))))
(pk 8 26 0x19c6ffebb0cd144b0859e76cb08a671b16e6fcd237063591e6cc245e8953b50b745f04a6623b91769d88c87c8839da36f2b9095d85c579f026aec25af9a426d012d88d9f0d80c2346e2c19c03fe0d91576cf8d6e2835ae5fe1d3cb7d0ab3edd1091575af74766d5d947b4831cde900befab0ced9f35ca47d4770997ba0dc799f175080114c668714b74ceb95296eecbfd197c1b3ec72e98d09f8f2f))))))))))))))
(br 164
(br 121
(br 143
(br 106
(pk 8 30 0xa754b1c9f75a47035da017ccda7d50bf54a0b18ea16fb2ec65498d1fce4ae05f28c67e3984850a1e70347add2c3dc7937d3928126e4b538c91d262a69d92bb1be0b7eaa49f372df9dd4fd99c8ecbd78af3753ab416b6bd26ddcb2e72ac48e6277572b0d3441bd3ebb165be715e5762751f2e850b302b75398d769754253f6398280b9c16631ccdc9609586a91e1f92819028f12bd82467031b826dc210b3248ce70556813beaa228b40c6ffa5d33)
(pk 9 32 0xcb8ff8b5bef98490cf616b9a0c1f1edfe465bd5185970dbfeb741b7cb6ba7fce96e973fd068dad41b6f8f412869d0addc371889ef9d294e7676eddd970925d54140c7fd1f484d6dadd5ac66374d89486023da389f1283ea311825ec8f372d82574fcf9a36b506c62431e9f4e39ccb6ddc5b89015289e3f238b45b7ccbb2866e71294dc21730903511748d1372704d75ea52191c5abf5adfa25e719e3d4e39961a72bcbfa747a1afd230be2fe7a435ce812ac64c6274789789b83f03cb806a70f95e7312a3c862d13a1d80dfa0baa790c7a7479bd1bad48fdaa320a31d4a1effcba270a01919fe021742d5549420d296b78a3ee4b8f637fd0fedca78f38adc979d2cdf539f64dd9acf6dd02a5b9bb9cd9ee48bb6e244ec993a0601a5c8653fcc3fa90096eff373fc7ea13194214fdf72da9d93ce285ece6a71e89e271690de59ad1edf33b26129b990ba9d13bc8fca3ee0aad39d1c2b63c127319dec315d0a63284c99a294a27cdd933e8867eaa5682862c93adafbb))
(br 123
(br 98
(pk 9 25 0x7e96fbe4fac20681e2e3c77d1f45d0de258494169bc3fbb1c494bd70cc69bc1eb5bf5374a0bd0937916fb4eea71c62284424dc59b9be245a65c6e8638ee607c79174e5d928639bae9c7a9c7c5c63a572399745ce88f09512397516ea731a96e9dff1448ffd50828d0908575147b304c94ba05cb91e4f3fe70282cc326bb08155b86b64c3510878249eea7d10f9c7f82ebb999e131e39add4ed7a91361e0b73a3d9e737fb5c1ac4d6e2187d7ffa16bf5ce61bc55857ea727d43bacf9bf77547d11e93fd05a85d5ce5ba5c8ebb950ddc8e21d735f86a7286041d0b9ae4523a59563c4d7ce14ddccee623f9e6f3f65407cadb998dd0a4f975d49713fd13ad38dc12f85e1add492054c6b25adf486a9ea4aa2b8fb02d7a715292816ecdfcf84a5ad5677fe702ccc1c7144c42f0c0ab9d492a54ee636f8ab065d7451d0b01fc4e39569b9bcd7ff0299c1edf5a28acfd08d710c3e844ab767e545baac45ff7967d52ea71c954bc799)
(pk 9 35 0x45914659e5ea849f738e763bb35f67eccf514ee278ccbd36a6f38e2d39b1d36a7da8431b3b3f22eaa52a3105109154e1f6ee31d0cdd064deffcb0dfa9e494029448699a9679b89451ff2a45abfe881726128b5523baa0c67021b87a31e2f9c4c36f3b740d65f688add73a94736397a1b8984bfc5a2556f28a0ce7ea1b07bee817eaa8279e9510a6c86320da77075931752e2505cf94a711742afdd6a7d552b76035a89a483f1ce68d82d3456f41ac8421639e62c45131845a085ff6a511843bb9459b7a00ed1d0b467caecddd4ba7a75cb9ffbb8421b2390c4bae014c72111a2f989a1b2e8db2c8e7a1ec08941f3f2a866b084bb5ba9bd1e931758e55a94972843a2ed1a94f7d8167d6e8f6e9dfff49f5bd67a94286e1626e9e0a37a95d814c96a73e71ccdb2a06cf2e631cf463dbd0d42de718ebd18ee3f14186ee73ea0de47318e6e0d9919b2c37ea7939ae887aecbd38e6370426ee2366dacbade902830bed773d099751528fc2ddd250f14a3effadc71dbab74586bce8132e13279e9ce07b8ebb39c9e455a8c4dc7673bf91159f52ab7b2ca787892e9970be7ed1b06cc7098dcb5d4211eb2ccc53bcc193742375db883d5221129905c8633479d))
(br 159
(br 167
(pk 8 26 0x153770f2ddd9c1a6f529ae9712aefe9dd4a4be05537a367d5902d93524a150a41ad6de85a02f770aff1a80f4dd0b18156e7b02a7fbea88375525d09668cfb209766a71b92c3c9df7703d454aff75a0ed840a12e16251bb7731a74bacd62d7fbad2f685be0eadc9f452dcfb1e6efee2d627c2d49255d0b7c0a6488d4e77f5975a2ae3c4a4b816ddd3ce5ad17ae65d3fd47ae6ba8ba396df05ba44f097447d8f50d7b05508dcffb54d9741ea3049741e8682eee0efae074b46f9bf66233dd4295078b5ae4aeb51f9f)
(br 174
(pk 8 32 0xa37b455bb9c639fabca2f985f4ee5fcd20e95a6491da8eeb9197f130ff2e5ba587d232b4150ddf5c8ca24b11f4df930f612460ebb308f2e5164cbf8467e23ef999c6e70c4c8ffe3dc088a131fa041d25848082cd5e56bdf3c19ae6b9ae6bffd1bbf95a8ec0a91c3627c12f6c98f7068123b98a3d71b8fcb4648c9b724cad0babfa87e4713782af6671b9e84754569f449ef897af0f4fcab552c2c9850b95f6e753711d3e05ddcc66ff39cf37878bd27dfe55b9c67e1aa95a6570487fee736ee37050f7ff3e2fe3d1b311f18bb3078e602671f8b4cba38f7463d9cc4bae4bcb)
(br 181
(pk 8 27 0x50afd4ea792c77f454091c1251e3ff655ea49419f5ce4d618d3591f3d8f68e73db8f74fd70f7ce4b129fedcae198c839bf358b7e79d0fd4623bdb7f3e4eb3ea146c7e6ba393a465138e3106e688519bcfda059f1892ea53869af2609408fea9fe1b8fc932572b48ca7ceeee3eadd0d3f6630f1ed7e2507d47c1d0df3e4b2295af71ea0d55024b91c1ee63fc25ec969d2b47e0f3fc964707b9e584bf1f35f2dbbb94267444a04d74721bdaa326e746365be8e6d70f2777ec7fb0798cdca4911f4ee4540a6f0fdf2a6b5849df2cc4a3ecb3d8759c559d1f97f1bb2d74a3e0487a5cc6e701dddcfda8f98c974d14fbd70d9333ef862baf466b9f4c6511eb86e79dc6ee9ad2dfe73db8272cff3f37daeba658c53b9f496e7a7277aa20c3d6f4a221a781e638101)
(pk 9 26 0xf735dec1d4e8dc8a2307956dcad3a235db5edda2364d4aaa6b8dc3c2de1829f0c9726b07a8c5b9f0055b5e4e94437cf8f7d15bb7b2ed529f48b7e1704667256583c7ab5bddab074fa1752ca996cf8b5aec61445b9636894a3ae1075e6b43c3535dab232bd5a3d8745145356cfbe9ee3f43cf7f35b98eddcd7aa31d9dca65f5a2c2f6d7ff1ff963707be6ddc2e3dd5cf8934529e325aea723d7964970b96e1728a4dd6b8662a450afd137d6ea553a3addc8a5d25cfa17ed868054cbeac98dddadaaa7d1285dc352df96f4a32a119554fc3387ae70d2e07f5a174debf630af7bfb2a78f5bb97f0b83a01058b542aa5de93a4b7ea81766210d4ba373df5cdf0f03ea9da4617326c629fff3e56aff92e652937a94259f64ebd3a2d07a8d8b781a8ebb4ade3e26fff16804ba37079ff7ee6b5a541609009edafefbe7d2594bd5d68fcabe7))))
(br 119
(br 105
(pk 8 19 0x19cd707d7952149fa709fb7593dc14bd9319535fc471df510ce0b4e4fa3dd7b44313e0f975ef5ed70875e9ddfec7fb59b0b8a954e5843eb72d6afece27d93eed0d6716bf56711733cc635ebf8a844a171f68fbf29d5a5b8293f762df5ce610adc1f579754a5f6c9944e65dddc28b48e8696387d6a8ed0c5df9f391e13f8ad414fcdf2e83a635f84c1b0a21e434da3b13eb20eafc276f4f)
(br 99
(pk 8 34 0xe71953afc4fa199cf12cd61a9cffa2ce4c7b28e9cf7e75e197f0d02c94cfa76ed09cefa059677ccfe2a9479cecff733ccae7b955cf9eeb5d2a95fa3c151d255cfa1d598ccf499bacf4b87c544f6aec0afcedf1cc678926098f1544eaedc053116fceb5bf40b6132ffdca498904c2d7e7d0179dfecb72a68927be6fdd9ee2747eace763ddcaa31927be8f09051bac7ed3aa2a33df9bf9676f1063fe3d974f3863f286b714191528afd75f3af06b65c73a90d989faa4185a8306c42cf13efa3ebc513ef287826d4e515cb713b184dd34f12babc731276a3d97d9bc92673fb98c0a7382e8d5e657639c4db9bf4e70c1e49bfdd5f3729f4e6df6ee3209b709bc75d3b332c4b9c641b18ecea709ba9742b9efd9)
(pk 9 41 0x7fbc84e1e2d2198dfa0587ca52ee876230573adc9615c1fefbfbe6655b0c73db45bb5ae8ba653621065e92d12880ed5246fd0bbdf9c78b53ca4b936865490d9c5dbf37c9cab1ef2240c57756430c59c2be4c27338b774ff7668f4d89e311390d9325cc6dd511ceba4fb26bf5f671dbacf7928a3c5ab52188cfc27eaf50fd14f376062ba8f2b5ba4513bfc863fe707f2c31738fd863aa6aac2f75d6ee4310903fe511772ce70793a6c49545713ece25d3955a4122d944faf725dd2a7e731b2de39c71099d1e4325fcd9304f9049f9ce3fcb9ffbabb3661bbe596df375a51219142e2a6abf4c37cc8697ce093f7564d773b82432f892b716836cf4d8c9cd54498ecd64d1550fe70d6bf1199de5d4279541689e24a0f9c4ebf65c35ae80fe722b2cceea2f823e453388c4c78e74e7a3fc2aed446050f169144865692570dabbd23f75e7ed0c713d3bb2e468376ba4a2ff2292c2d3f7913d1896155fe256a4aedf7dfdda0927bdd5bc96ecc7ebb0d62d39aebad3490dfa4513baa6f9d466713)))
(br 115
(pk 9 28 0x5487fbd70798c5325ce5eb4e8768f55af38e06eefea3ec992e7d27d6e1771f2ad3798e9c9e53d44a7a5023ed71fd7177079572a2d2c84f89e431281e0b47cfaa503ebd6eeb551e55a9194a2f72a7880aa1afd4793ea782c2b8fb3bf9569bc2e4ba94fb7e5aaa62c6cbed7ed22cdc492a1396028b68f8a9a70f056bd553ce1e7a3dee054f817b5932a4145b1a254fcebc54891a92e2ac148ba91b9449776db99354f1f2bd0d5fa9e9d717e89de414ab25caf0f76bde9405638ba6f294a2e2c67fe58aa5543e19359fb2ad6f2a04e5bf5eee551f7ef4357cd379642e8b4a98dc7cab769f34586ae3e55d4be9552a374dee3e55a8fadcaf2ddddf2295203112950faaa943b3192b1e1dfea6dca9e218f5f266bee918df3181204b5d4d3a6f7b8a55491a05f42cf10a35f86f72f59e3ed0d3da845dd1ea74082badaf04b8a3d5ea727d932198ffc5a9192b97f7ba048a2b8e8f0dbae3eeb54a0a3130cbfad44c9531a9ca9435851e4deb23eb269f29d610a06b5259e88b271fa9b99)
(pk 9 27 0x4ad70879e5fdaec41bd90c5a2539938f7ba236ee2573242d6dbdaf16ba576e61702f5f4e55817c7e2c7b9d1fe7c5fe7d6c67e9c3570cad27d9e6197f42dd0b8176b15ccf3990de448765faf40a7c3c39eb90cb6ade4076c9a054a61a4c7f9924fe7c1e498fc2bb9e3c7d549c54eaf0f42c9db52379ad492b31ed2bb2669ff10e54e352f15d202ffe94134606fad0de3f3e7f9fe24f6c9bf657b943d764b88629c3c8689b8879612a32ee78177764ccf50ac997d249a1b4e4d6b584ba4937565b759327d5e4bf5a3ce7d249d211814572c98d49205f774894976fd0f38f76eeab24dc321a9d5e519bca8d223ff017be86abc14ddcab052571ecc13e2114f86f215c8a98dcf9ea7474932ac97097cf594363c0f05a908df5a27ec2df25f04fdc9705815a326cf4e6f21ee596bb5749ec2cff957d9aece1a1a25335f5a8fa92efd9d7017ae69434239b35c14fae20d84ba502f24fbfc936fd19cc0b5d012148c0ab7743b53986b5a4997f31b7c3c4fd289f9d237ba092d54a3ea991ae27d7612e754bdc4983e9d07929afc35957837d77d3885096a86f4ebb25fdd2a53261b576eed))))))
(br 141
(br 123
(br 117
(pk 7 21 0x6985a172d5bbb0ad2fa9182cab0ad8e1a5bbdde789f71c25f5a7046b6a79dc25fac7b7c1327b9447a388ff90c38e86e7097569a85fea525c43cf3f12ef29d118fcc7fa15ba8c6356f8a4a24fbf41617115581)
(pk 9 27 0x11e7aff23d548ce38a543914fa465d1450c29ecc287d0a5610bfc948713e467ec7897559e43129779c47c4f13e24255d84f4b18e249f22935ce5fc6396a942bf20b0adc71021417fa12cfb1c7110a0b27dbffe02fff292ffd3b25fc4a1dc2f9fb1649e24922a9dc37285c973eaed86258894306a71297f11a94fa1725de5776b47d093f0f08ffe4312fb8434ee7d124a55bb9187c4b08dce14124fbe60f974e39fbc87f7621fb85a975fa9f4c0f2584c3f3d65c2b811fe1e161ffe9fbca0f97417a7239ffee09e99cfa94a4d92aaa554eeab257173c3bad094288b4e715382896642555ce2d0d5be592b01de515dd98ed308aa92eeb49627eecbbd37284a1459f10869fe702d38a70a56239a5862d86c4c099b4fbee1aaca0b54afcf99115aa9a63d078539d0ce2975427e4391d3b8c9520e917ebb373846a9ba0744bb36ee23e7e9116baa590e12e73f0cefff86496171111e1c257a515dd8ebbb92fa669a19fe6b990a029590c48ff158491cea6121935e4f47b2250b9fec332f3615a5a9ea405d37565ff40a873f239d0d7a137c2895c3ff39ff46165c24e769849faca730296c3ce7279f4529525cbaa7cb))
(br 117
(br 155
(pk 8 27 0xa733c5b53d28b547dc3f731dd275aa2afff2996bfaca7d39c5c43bf11965be8f11408ff435961943da75bd32cd52b539cf722a70bbe73a1889dcae95a82d2b84f465d0bbfe27431a74ecb6d99f546b575ae921e78448cf71173ad64be4ae5171f3e8caf670ce7a70365323c5c8fe3eb5549fe8665f5aa52a7a4e193f533c6389263cb44f96f7fdd29d2eb8fb6cc3128afb5b2184d022355d736f3945653eb771a7971eaa22175f606f956fe0b2eaa48e273fc8de9ba44c5113969ff0265eb84eff7b7317a23f0ca72996dc7c27aaddcfab2b9c2fd9d79fe39fddfe5fd52c9119f94ef735d1cd75b6f95f524b2b)
(pk 9 26 0x235e67ab42e2543427b5169ae465788f95e45fd0ce1b2423024b2979215b9ebf2fe712515f6f43516f0c8a8570b97f1b4084ae92790d0b2944b6b2bce7a7765795ae4b8643386c9fd13f1e3255616d5a8f408b486f24b327fc2d9b9fb09e3d23f9576fab52be756890cba2529de48ce18b6519de91c9e6e5f6972ee7721acae4194d6889415c8c25e910d1e265a04f2d5b0985bbe56a3de5d2e5310a616a39fede5ca4b1770d54a15d544f23d65ce56a9ffc4fb4c6e237f95a242d0eca3cfa27b9d52e92dad6986e63eb8a8d6a47d491e378876b42a9dcbfb17736aca2b6a8ada72a6fc0b63ebc0aaa4bfb524b35a155f90d545dd6571c12bc7e98849f1c7e26d1a93bf39c6940d5cc1a5a1352827c54eff6e9756b5d8faa7a336cc573bd55549862525735dcc56fb9c54ebfb38f4ad85fcff375b18486b5a1ea565547a8ca2472cb922795a221770c164b843ea22177241642cf76632bf54a273f))
(br 125
(br 95
(pk 6 26 0x6e55d7bb32b4093be9bdca24bb2e451392c32240df50bbf4d7aa22e90dd34876bb99ae371332ffe5d7381e4acd)
(br 116
(pk 7 26 0x9ec9992594aa3cafaa8d078dd02752304a5deef9b892c65d789f5c14d78508a2956ecafdf17e6ed312c8cac12af25d9746be632bb7125b26df15f3993569cad731c1b75a4aed3387764b9ae4639c3ef72b1861b9e2abb25c2ecb83c264f09f5ebc4087d931592ecb83a4b098364507abc868b8a149dc160caa579bab418eba884f96e9870dd5e320a5fd4ae509ad6986e9a7)
(pk 9 27 0x3d66a1cecf4cfda55bb8d3ae274d8bfa5684d31936613c699a9a2689c7b6b56b3a9ca139a0fbe609a14692c9a0a735c375fd3a452166feee4303e4e377d7d3ff09b5e127334fafb873ff0f3a87407d7a1c25742a6bdef0ed709252bd0ce6e89565964dee9b6f8f59a13f9d4a325d7f92df32a75e1c33d4ea254e95370a4ea1d4b9ee4bab437d353a846de2e4b2c972cbdc4e0b78bae53acd2a2265f9c1b95d48482612a505895ff5434e4d343734f885d2ae71165d549a1e5def85696257fd02daecb2cb86d584ce1d797424b09125c4bca8fbee09c4b2c4bd79efd427ce27773ff9afd69c73baa3892465bbad6b7c977295949fe25047fea8af19ff598e5a95f88c26b7f0d9c7e626d84694523bb320c2497271d9b774d5a3651a72e7fa1997cb10c3cf79b3fcffbf097aaa84965eedf4aeb80a2fbf5366aebd7621bfcac3b27ffd9584329bd70ae71f739654dc4ae55ff5d879d)))
(br 171
(pk 5 24 0x128dbe6172f5ba4b269a5d28d51b4c3e15918a1ff19aea3dae134e9c54395abb3f)
(br 113
(br 161
(pk 6 22 0x971f43d91cfaf2ea75bee89f6bd9ea52ac96b09651e3f25cc91b9284993e7034f9ca89d52a7)
(br 109
(pk 5 21 0x65ffc8eddcc97ce94528d6b90d65479f44f23ccc29122d754a92e5d)
(br 139
(pk 9 32 0x70dba6313874e9f114bf5cc69ceee907452ecc5a3f6bf9b2f9cc9ac442d13c9aa2a51353be5ebc2d29319775774eb92277b2ac21d7a7c28b778956c9acaa92c9932e278f38fb95e9dda631f5aea5592fce4ee96074ecdc51e867ed3a0f258534f771ce345f8d265db5eb5ade85713d932bc2c5ef45c913ec65923f7c7126bff4ab757beb9972974d3a2507a84c6e1b9d9a732bfa4732228fe93a161478ad6bf2cdc92c98c52c989e0a3f7ce32f74ef66699389a96349bbebe787a05bd9ef91738a49f2f4f7f13d4ab7a509926b1ca0b724c9ecdfac993ea5195770511fdd0c7839d33c9dae5094aaf6d56f19e97b0c66af9fb3139cf344cbebbe64b0751eea8d47ff16f4ecc2eea776f9badddd44f4da3fddfa6e9ec9ba9acf7054709e3fdf676508614c237d9eb5794378b26db354956e8bb4b2fde185a334a13cecd1c5aea7d2ac9f6d985764c0bcea579bf1f3eccbd34a757ee539a360e8e61f6b9ec9627bab3c2c2d23d19b851e7055d)
(pk 9 28 0xbedae09affe9433c9afd4fd4ecf7cfffd3896833730c26e5d34c6131f5c7b7cd9abfe923cbf4f89f9bfcc94db4d7e7b3ff5cda7bb4c185ecf660f36bf552ddd9e64ef8661214731dc23e5169b569a07b4e8ce88ecffc62665a199af1eecdbb976d111ffe12ecd1c63057ecd72deff849af9ad9e3fef5dd25deaa323f28a28366b239c7f351e8d3fdec9a127fefb5cddddcd7cf0543af0dcd3325d2a51748bf7abe8ea1d4b94a19947ae47bfe0cdfcf549af2a4b9448f5e4f23c97050354a05df67b8b7734d93ce2bf5df31b37941b756b4c92bffc5aa52e938163d94269831e9b412c97e8175c0b7b8f7d9b99cb9a758f04af48327548f68ffe2e8ee753fc7b12c9827aaca7febb770e3fe93974b2f3e7a7473a904794c97cc47da6e96bb7776672ad4e70e93ad69c313ffa38d7ff1b5a51ed30bbf2a74e7271b78f9ae7c5497c242c1d79ae1c7ffa72bccd9a3ec790d5adeec98cccb7dce0688ea7a93bf965c94a93c074edcf54d7a5c6b828f7d35e0f47b4c9a4ba329))))
(br 101
(pk 7 25 0x21cae8c241efd6782c2e953d8947dbb699b92e07c9f372b4e8482c97529f42ea14a894627321f17489c2b68cf7950b89d9ecd21974162516aecfc3e86a9d50b3c16a55d90cdc4a956f990fffd4e6311)
(br 90
(pk 5 23 0x9e692387738a32fe98e250dc6b074474ae56a0c8a231690fd9a6c9a5d7486e4e81)
(pk 9 39 0x235948a334392d77aeecdf313d4ae73f21d764b8d0fc3d0627cc97f074ad7487e09c388c160f07c14f63a94f5c4836d3a304256b5fa8cd068e15c08f65a752501f335e9b23c27d2a2afdcf7df2b45e9592cfafd528b42bbf166a4bb1902e85faa90b95bbb82abc324fabf9ce211f5ea1aecbe3d9548b36b7e9c70b95a4b15afd5e24e21705258c82b8c91915bef152a9b6e82c714acee81190d816844ffb8b42f87c70cbd2b52ae77eb4c2eb20aaf25c7d19a6bedae2389e23e7147e07cc893dcb4599d7b870b31e660e3991edbedd05092f54a0fafcadcefd5791e7f4623e2d2989b28b7c65ec468106c6629c74dc622384f1f91ba432663d54ad41b4307a431199e6e9b058cae97b7cdbe1b96e684ad1b4c462551f872b51ebf1125cc609e766a3a0f0fcf687293a8feec7b6bd787e86037468d09969d4f4620489b5c1f060fcde74149c13f51ad11a046ed31e87ef60e9fb7cd9edf168c536cd219d6bc23875db883d3a9a0532136cc4f6f9e888e39f83a328b43decdec4ee28304c6d1ae91181a15d4846056ad306ffc7f9f83657c095a2d5a8dc628754ae875ff31ce398dcee9528c536149392e0adf7ba7))))))))
(br 161
(br 139
(pk 8 24 0x210814cfaf00d942b597b8025ec8b9b946613fc9d970afa8cb3732e8d6d024092cfccb25ea4df0ad9e7b25eca5b7512356e669bfc4fe6852e9659d004fc37a30073c0d0ddf4378ec7fe589b5e510905df2c3decfd1dbbf0d3edbba96e454de2e12b3cf6a32c202a947a59c257a972dc7fdc884a7f6efd11a92680a851ecf3e84da67b2eb755e6e9381fd53a5b9ee8c1faa22aa56eaf2bd613da3c3ca2733743f2a679ecbaa9bb)
(br 143
(pk 8 24 0x8f23c85ee54d5738426e1b93826ca559566e79654a2b25c15ce3f08a5ba20567b680bfb420ae3e9c3df36e92ee72588bfd6eeac98dd4e665bd53fd9ad4ac98dd555e9a668fd1ea316e66371cc6eebda2b13a2b87ee3346adf1cebd55740a6d11089676e53a4c5602f3fba1aaa0ddb50daf29d93520212d42a51891e59371139c449cfb2b31144d549a4ee7e0f80b4c9447849159f46f6142246e15d52a46f1e02111358486c983e555d4a9edd49be48d1faa6ec279d)
(br 119
(br 174
(pk 8 24 0xf4b5a371f8651e9084dd55dd164d51b489c3f231be1e1ea7594b30aff7cc26a30de35164d138f5ee1b03ebc228c53b84d467d25934cc563d458b20b988f4dc865f37c1bb9c368ed4f1153be6af6787abb9fe7e1bd1a2c9ae2a07f91fee70495abc4e137926cdc364d67bf734cd41b9ce62187e582af7c975395b861712a1acf5949a2264cccbb84bc5897e739f26e190ce70a22ff37ff4c95385d657cc9b52792589c9a3f7ed5)
(br 178
(pk 7 18 0x19311d91195cefecfb713a2c558353f7545b2c4e4301b43ce7fadc933242ecf5d2df740d56fce8693462d5815a939e94ed528daede751add435ea7529f5439aecdba8683553852fede2a8dd4dd51792a62cac3308a859edd195f34b0d7a2c4ef2a32ea9456a9e18af37bb)
(pk 9 28 0x1527fad95e6e111aa2c97ce2ee0699286be6aa172c947df4ab0de5785b73d4ef8ede70a4d0287e36850def9ef8fb3e9da2ee1abc88e3f5e4999845efd3c66b322cc9c355621a558cae2352e7ab6e53cdde73e88a9756326b2d79f72dce45d6956a52c8bb9140d1faa8285cc924dbb9e54935ce0f72992ead59f50d1113aa85e9c67ef9dae711b26dd32433869745dc7d855190daa0d8ae1beaf2bc8d7767b35feaa85dce2ef4204b432c3961e0fba95e51fed1bb279ad5999f54a57d4b3c0f6589dd4facda729f1608ebc668b64c96374ee0685d42452ac7fce73ac8afe779199341f54138375e69751181be7509562ee0685d52451f83e4494189377cdf45936bcbb2dd332a72653c69f3a1679652e739cc29fbe6e64bad750ba1af25b85c4a8d21a7f54b74362c6fc5d1f2ddbeb636a2d2f5237cdc28572ad081f4e6f9f6562dc1fbe8685cfa8d25cc9594b2ed1b8fb47417552505bb)))
(pk 7 39 0x28cdf5ba77fcc55d28ec3793477fed1d1b70a36bda9ccd8e9565d5954a4f92e7dcb4692cb227791fa54137fc4b96ed4a8dd1aa725e3d461754a4d9ebb2a42b9442e55a36a136a3dfab7118b3fc8adf1bb2f9c4b2743cac65dd5c913a8d9e170525dbabb4aadd265bf7))))
(br 116
(br 117
(pk 9 30 0x15e37a36055d264956a90b9f57edd739b5f7f1f82d6ea15385747bfc24165197c8fddb0a5bdeefbf98d5427f442dd7d486fd75cc3025ec2afd78f0b8929c6fce27eecac2cc791faeaae7058bb88b3c62275096bf4a2478dc24c374e224d551db1e4b26a0c63e49bcf084ab2708aada91ea735cac9622b7ff09dffce39d8ea927813d74196496175d8ad6a18d511ea18b3fa48d2a79cfc0596578ffaf73bdca24b239ee5a1336db326fb31a4570d5fbbeb9d6ea90c5af5e234e5557808fc0dbfc93058f7fde757aa4ecd974e1feb94efd011f6ec7d0fc045aaf09aa4e13ca9fa3f6dffc560d96e0db862d0923139cf4e73989fa8d76d7847521080aac784576126fd325492bb75a5791cf768bbb9d7e0d9882db66118f1c7120851ffbee24c2e0b7b84f0da90c567a91a4d06c44d706c9a47232abdc48273a107d5262f7948e46dd3967edb91eb27bd1111d7e0b2cadc44b75eceff94a5fd3bb34aa85d2aacb2684ca29611ba4451a0d8094e4b23b9d1a274a8884a3dd2cba95b29)
(br 105
(br 201
(br 139
(pk 8 24 0x1c4121412fd13f9c5af38082e56259359f156f97732c13ce657671bf13f2a19e182e32649f5bebf02adb36ea9596fd5d8fada0b4aaf47c553788f8cb2c0aafc0bb0ba2bb4af905cbbe24593eaff3e9ff612f4560f35c9e5bb9d2cf79dc27b9eca13f1e5ff26057381a6433527bddba264902aa4561770f897b0d23cefe6dbf02bdcefedf0bb26e3e2ff65221973d280fd706c5f03d366199c62eae56e88afcd20eaedece535d8f2a42158dbc5529570add76050b3561bed6e89fece1b8ad45acf059f61af726f05a102a572605cb17bfa50bf565221ecf38353e82aa41afe8b9e407b3)
(pk 9 30 0x2a569ddbb9930ae75da6f5b9c52631f909e96738907cb0ff9d9f0b952deea07d7f39f4ca9a53c99f2d3a09bdb94cc2b39cbc236633a68c2228ccac2b4706c492d352815264b35d53bb8454e1f0cc9e6b8916aedfe19867af9633ca8022be72a50d71f0cc14ac2e22a773b567fa594e6c7e00a77269b4fa868cfba055ab21bda2491ae8d33c78152b35decff05a1007a2078925af367691bdde502d28575209a362371115fa3537935fab754a95ca0b0925837c2434577611a3c1b5af391ea53df5031f089c791402a93491f1b5d83d1a05869c29a4795867f76d755aba2a13f2c2b753864cd4a27ba8ac9a7b7fa4c32195bc785752cf6adba4d75508147fcee8866da53211266ea1a643313fc42bf49aea75cb05803ce6be98cf4a2d26f24e689afc26b953c3febb311cfae71b7508c54e7ff504e95bb9760f9bcd70d976b7d3009ae14ffe55b))
(br 181
(pk 8 29 0x2f5c560f52867653d9fb54adde4650d0af886489be9f18ff4366c9d7b385671cfcf73df2cff6659ffba647fb1aba24dee2560878d2961af13f938715245d176add7edf198ac15b3c78fd446b9fefa0e9fb09594aee876eb78c38cca2af1589f9ccb4ee4d5283ed306c19b3ff89c8a4f8caa5cf4ebb04565a11cffeddc4e13d77e94e135e4d5b19c662e35cc80dc3ff8cc53795b8b74e513185c569619a4c311141b1199ca2a71f926426b9386604b571439f576b76ee6b87de9461a2130bacabece2d7234f96507fc9c431989447fce3308dce0d83d4aafa72bc9dbaff6745ba23ca19a687ef9c481f2b01)
(br 119
(pk 7 18 0x362719188961663bdc89448daf1581b8f114cc7d1312cc715abd4e31e739eec5487c47c0dddbad53aca212d6bb368fb50b3d1e46ed2a79c27c4e2a75d9f5ce2b19eb864a715d4aed5e8694efd2250bf4c31f61ac245f0acccfd8f710f)
(pk 9 27 0x4668b39445b57f0b9c5aebcc8afff868cf1e713f2ddce0b5296d4233d383398f274e1f7ceb283f5e7f9135cb4e1ea6e8f648d4ef3782cdf7f9157c38c62df3abc6722a23869cb6b7326c6bd10e70fb88e4d6e43f3b94efe17d4e5b578461f950ecf9c448aaf87cb1ecce2ffa3fdcace54a6f5dafdc61fc81391584a3fa143c3cfee6321e3cc914655e5c5965eaed4e329616ffd93738fc96562d8c952abc659c9f31ac3fe5793d385caf22b719fa94e23651bacea9950ce31d859332fd70889c7dc5bb723e3ff5c2b0f54adc471e1fece470f9bca95bb89f8dde14de22a49318cf3856af114de5a19ea43e73dd8ce436d5e45b960b66f35fdc64cb8f0887c6baff9ffcf75faed667b961225e85dbaed39f7f8865c4bd5d942452ce30215f9877d0e38c6640f8f529ff6fe451f4fcfd6d3b4ad9c62517392ccc6bca8cc652653b891b5e332bcaf3dffc7867423f6da7ef389de4714ad9e53))))
(br 108
(pk 9 26 0xd72138e16e77f88dc2dd0a65423aa2b269fe6619ba94c65dbef990b94e29a4dfecc244f13eb812f24d6b8b4d2264391b8456334508604e1bb32e4b72bcbb48e334089e2984879f82729a4c623274a1f2c298860c074ce6c65ffa1ebc0a27893d7a711c4637f5cd74d199c5753eee88bd11f8a66ba89ae4e17c2714dca312108449ba337cd5ebec5322a0c8e679542abc49bf9323d3612ecc888b0e0ac4990f014818f092367a1dee2288fd9ce90efa078be07b8a579384d57a5bd8e337cc4f1fbf4366335f626ea05270fdf487b42302f662d1387418a1d67a40e849344e2d6ba1f2cc990e27ecdae43ca92b89e12ea50b322cbfbda754a9662d6bfb8b291df956bcd7113a8cacaed7b89ecb239f457a73b5340510fb998da7d84622fd0789ec98b32a4d1d7f48a667ed796ff5431a78f2967)
(br 99
(br 119
(pk 8 26 0x126a921a310a46f3b948d3247624e78f02b868f15cfa05057f215d2e3cc77b9f497058c715ccbe2285dcac772357ddb91e4badcb64d0999fb375388179dfabf3eadc5631e5bcff8f75ed2fb05fbf8622b14f28ddf84645693056499f6cf40bdc16e52698b7a7f5624c2b9b2d0adcadddced5b1ac9ab76b9c2604f3b8a3c429b05bb41b0985271fe2b15c869f5c7de4c62b67766d5b26b757ba8bbd521aed6ad52ab76079ca8309ddc2cf2b26f2bb450c7fcddd6cbbb08aa626306c524b8c7ca72dd938b29f7a83349140a8a4b5c6a85fabf498b26324dfa0a2d4789ef9fadd07836ed4dafdd9a9d6edf7b97aaf27dab3f5c7c16636ac25d9bdd6eaf26b7d068ec569770dd51e1262b4b23cbf4bff26b7c8fd58b44532672f431ea6305ac80a329771c8faa7d33)
(br 125
(pk 8 25 0x14fbe6fd78c576b29652de3ec158b7b9d614ab2ee205b7e0c8e5126bb3638c7cb81ae5f34893fd41d87732e614d8e147c0f68783123f7ffc96270be69238bb8d4535661767a67f84eedd3239ff1b3b822d3a3d7da55cecb23bb34e89ca78de9a0eca7309c565c571d18126da7fecb1211c1f5e5a7f8c7a757aa965ce339695ea2714144c7691ebdab5b92c265deeeecce1273fc5737c2bb564d476598d1090d8b24995fba23527552ae732e9646db8dd59189848db28625549990b3c55e47ddc4b19ecc49aaabc65ce8f4d1098b77c9bd167fc49c3bb23)
(pk 9 27 0x1ff687e55f6ad9815c537c8f8429f5d8264e11f1210f5255ce5271c4b13ff9feaa5309ee12b05323c8f97e3582d3b9097f1dab66714fb3fe7d333f418f787cb385d5260995396874699197b59b0cd0e43ffd784dffe5d39d4c4557284c391dbb90e8a9d7f83c9314c1b41a6c6232a7f20a6145f647c358a608fb1c4866e298c5a9b1332e1e46c181453df191883309a5c8e70c79f5d4653b8c7299c7a73efe8131f28b2e515adc9a15f6631d38c431bece5e10fdc73eb26331451ffc1b335a14c266ff67c5654a892431f1c0afdba9cabd235f4a99a2554f9ca8705fd3b6fb37d54484247c68161ceccc8c52aa13de856268fcd9f105aa43109aa63024a6e53ea85c44fdf0a793591f40ab26619866b2eab284d2a2cc3b8a391847e53e82b7ebc63bfdbb8ce58dfff254fcfbfce961830485268f661fc65f31956344dfa71577cafa776a3d2ae5312767)))
(br 87
(pk 9 27 0x7388c5a73e5846b686afc3ebfd5663b7dca2b1982846af1988bd4560aa15f85f6714537bec82ad53a7e2d2bd0233d33a878cbffe5acde42dcab9da6052705fea479fbcb2eca2c9ff1e0a71e660a4af0bca6823ecd52e76983c2fa0596ff5784fee438a4dfd9ef47b2f740bfd5eb60529b8433eaf2440bc3844c9ffce2d3b354f093457c49b190574eeecc9d32b9348cffe8a3d9c1e2d13ca5a6331faddce1ff0a1cfd19a91581f5e09f90a7ad502853fa3f08c3a32a934e1dd9bfecc72891cbd4a8cc1e2d3f605e45375658ad2c55672af664b09ea5c48127847dc4b992a5cbe83b1844f2fe17c47c626926a6dd3e45122ab786c6683047d646206ffc27c7a0c43858ad5f610ac151e27e26fe5c63bfcc954a432667913fb43cb712c8c3d9270527c1b0aef70c4b42eafe701)
(pk 9 28 0x233ba954ea449da6522d084cee28327c020d84c5a9d69baf09f9a423e12f53a4b6989e2d7531a352a47acaa51437d2a7fc21e008a9e2ce0f09ffc5a297571c0576681237128847845af702ce8466f4ab56d32af525cc407916f846fd22aeb63c4e71c5ae14ab56d37528bdcb729af2a91e13d79d6ab7d9dee9bd6e18ac80214ece74af2cf10ce7b25e836a574aabe627b3c1eb7f7538fc2d584e96d3a707ffa3169aaabc1e148513dc923d9d4e6609dee022946964620f69abc23d52a8116dd801548cfc2d58cfbe33d52888e1e278b5ef0d5d92e6cbb057507f92d72caa33498aa524992e2705354ea02a5224eef91bc22d70c4514e98e191578042eb70be8f71ed3a9455f2a69bdeec711b69d9c23d49d75aa5788ca845d4a24b5513f0b5608ede3cebef52339be28c6baff95ffa57968ff13f853631258a48c8e1e2aff8afe2470ae110138e292bdc34e8f0baabdca51318e221ece8323f4c0f510a03ca72d6c331fb2c4ef2aa53))))))
(br 171
(br 106
(br 119
(pk 8 28 0x4ebbab72b34ce0a2ee62094cae755d22051225a185a3c5848659b7dc30b05b1240979338592fb30496c962e3ffc94a96ece5bcff0bdb85b0957b95ccbbf3029845b2b0452eecdf0c7fd2de558ad6e30ba99ce5055b8b787ae1385b4a2b0533b7df363049e5ab04984c6962d1485cba5b3fc277ce13193e5b2215f500d6bef986279f49f755f6cbadc259d76b2766ff6fb957db862743b04915d9f91eb71f89656e199d5e6605c57615b90dc36b90f7627887ca15a8897feea755fd84bff3f0fd3e7921ae961310fde4137d84fa52a417fed702fe87f762927dd417b72d696ac80a0b227f9fb9461189fe05b0bb3189452dae75bb218b45675175b0e6561f853303)
(br 123
(br 98
(pk 8 22 0x5b3112e0e042e6b9299ea53081537ff4fd4be5ae3b478d63ccdb4cc77fa1da0ddfd827a5eee2edd6c490b99e974f029fffa2b33b18ea9663aec2cb5aff792fe2790c967e26c4f1ad1d82c61528c466516eed343b7fa68b73fec28de5582dfa8ed4262a876308fc86d32feff96f20c62d72d9bf87e25f4d218771b56de55bc1b1efe611276a7fafe2525f118e831891e31498932b27dfa0b1205c933106c963f3aafb24c314b5bffb0c0524ff440854be2784a1c64869b07fcbebba90c4c28de9bee2bb7dfd8c296f5bc76057ea3b5489b3630a1c64976a5386c17437a2539b4869b5d93ee8dac18a4c49855b889d6ecd74b3fc9e6f9f9ae31b52516c970797)
(pk 8 26 0x9329e24edc49a685a963eb1fe986639fbd4670b1f7f0921adc5271d066349b26e52e82cb6dd190a05872fbd124b265592bad138e61b56e533a1c14fa0be184f0933a7c71c170be4b54b797f319973d05974c33f0c224db413be1a9645a632b0b7896ebed6ee2fd811ad418c48633169fafaea7ea58fd2624dbeddc62cbada95e4632b3f79465ff44b1f90de41b0a1fdba3e5bc4396593a1797e9663f1bf8596e8f2d63512bb352b771973b74b7df06a16e23593e5b83fa10a0b02e1c9f53cc6327ea85cc7d2523febb))
(pk 8 36 0x26811f138df69abef456d719127341a6c616ee3666313c35baefb27fda2bec3110f755263e235f88fc15fab72c30ee04132a27c894cff0c5ae3263398ca172cc349bca6b8532b051ee9565115f64927e97d9376516eb85d2a4d71f26bbe89bd42c9890abaa6ad9d9add93f989a23ee3ebef45a813e88ccd9cdf272beec964e846bc5a931027fc219c6302f2ff0b849ec970e1356e7245309117cebc7ece7d738b629a95f3119689e0b96e1c2332d589a662df5137c9260abb13b84976b4127242b2c3c37e82dbea912a3e8d1fbc94c44c6b77cc13ca953eba96dab19aec9370afe5d)))
(br 108
(pk 7 32 0x22ebc156164d7d81652b3a1d82ad14dac226ffc4b26224e6922cfc1c9a503a5e8916895bece6979ff0a59a8f129f9fb71434a657ee92dfab02dae64e5333ffa85c15c44242246d72913a7731917becd16bcffa0cc93a8bb93ed5b7d689a59a16119d5850d52828cb26334980d617169d76663992b0b351e2543464665164c15ba96b7158637613f39cfc287)
(br 91
(br 155
(pk 9 23 0x4d336bb86ce33bf49a241b13404013f0fc3e4ea58da0e9a41b2192dcda6008fd74dd27d47e3c930a4ec581f4ebe93bce2762ea49ddc34ef50351fb5cd732df258545a3cd20db4c9aa92e94c5aa2cce9d2e8ae45d7727c1244660d47371f3bf81a5d0ce041b4eb6b3495cd2a9618d3be668ba2100bdfdd41acceb53aafee38db1d8433a0d93ad2260022b851f8bb82bc59c309ea45b86fd46b3c7e4fa4c662985ddc353a849f19b3acc325b04c8ed8a82b9db42eeb322e9c15ca6336fb3789217f3a9c7619a41b6d6fad6065f765f4eb3542fdbf19f0d06b42434e83e299fec59ad97a4eb48de16268e4a4e2c860da9ba18b70d5267c35cfab1d6adb9c9f586d60abec4e114eb38dabf33b9c4f0ec21a4dd4e3aa41d7660abec4e1f0259f3411cd459ab5d010262ccf1e110099823164ee4d123313b34ba53af)
(pk 9 30 0x25c6c43b1c36b3d2c8d0b5ba3c4a4fac96ea21f9384f17ce45d7b86df22c88df01e524de40347629d74b26fe6a3cff62ef248fe1db845e4b459321f993c20ba076ef2314790e2c592b16f94e17e939c36689de4b632df1eafc1b39974e1fd53a4c6ac04dacd2d9fec7a2b726bc2c89c0406230e438fc9353abcb73b52330024423164f85750abcbd19b27d41b3190e8d7ef9394a456e5b8199359230fdb722734355e7a8f3955e43cd2dd8ce52b1efe8b38e035bf9b57d8ad3a46acadd9bba13673741fad15f622e513ee8c59a1227bc84d9c964d196994cb71ab03099d11a925c2054a2e8ac2b663498ca3c9de522d3e3374893cd2dc93bec4becde42b013849c2d926319d7451ee1b944e20773a2401f28d0a0b615655e46939529375748011af2e2596d3a266f8cf35745b8708c9304d6c3346ab7e5cba27459f89f26b7401d8498ce6092354bec9bb7d835c680c56b08fc663d3a22d85595bb38cf12c998c0aac23f3f64b716adbb975a63119b755253d7))
(br 174
(pk 4 13 0x19bcab22985c4ecf7e8fc930558506d3)
(br 86
(br 119
(pk 8 21 0x1f51cca4836756f31c7e1fd487bc28ed1a2a5351632419387ce3a2d971489c27a913cfdd9849760d61ff200cfd77c20d7ae46790530613ea3f53dce8ecc346d6ccd77523e757148d148461f6eb9cc432f28d21b5c3635619a973890f785f364de44bbb19b74fbfaa4263352bf425422918a9e9a19d675c236ea04449acf1384dae30eec9734bb0fe05c28d0fdc3a906c4b3990d0e32295ad5e4f395ccc8da7873288fc97dc376a731897f9c55db8ae0ecba95e4f7125c7d4f73bc8cdbb43ad6293fe88c712edd9e78add93d6884fb091b02e24953c7c64e4c0a520dabc72ddf5869d75ce928452af0ae5236954f27234b586d0263738b976e128a355253c2915d)
(pk 9 33 0x150e317cc27c68ac4a2d6ba9d5e1ff5052cf4390d2a25409521f2f53426c9815c4a1db7c4aa764dbaaf2704f23d735d45d433116f848fc56638ca322780cf59c07c8fcb9c4fba83f761183e71447d3b848caf2e913dd46283168c89d4e96049fa0c5aeacf29c2a4c1f0a434a992714253adf1581f498b43ff24fb3c646227a6dd2274088a9d5eebc25d86c837943e98052972adfc4a27aa56e639190c56f2d77300c4f04a7de5f35ad4ee816b8b5d49631193989d4eba190fcd731dcc2264bd35cac4ad5b8bcaedce464b198364d69974a634c5a0b54935ae21f5af138d7ea3d67b0de8fccf13e995fb66671595fc53626166de89dd41ffd3ab5c946b40325ba41b5b8941f3389c8611eaa20ff5dd484139d2d1698fc1b74853677285c614d935e4e54b3a8cea24e3d00dd40b01b4c9329791201baaecaccf399ce63ae630e6cee90a7aab78fd9706da69b159691c58a102b9485214a2cf15ade1a7d7cc66223f75676ebc926876acba4d25b9d76e1cd))
(pk 8 26 0x310a6ce83057cd4e86f85d9c8c6566bf5d4033f708bfae9174e66ced480319669927eef85ea44e020a6a2ea8b12926e12206bd43e3d11b4c9f00fab7737e062c4f16803ae112721828df01129584462034ddac15efc384e133f05df7c9f218adaeea31cd0867e23c2056fb344e877cc4f16ba9076b40ce8a776334871f85c4e0221754ed48933471fe8b3d08cefd08e2c4ea9194e2826035d007848b83748a95d0d8cee64d909a48bd38d))))))
(br 106
(br 181
(br 119
(br 123
(pk 9 29 0x14eff38630f121f9ce7bb0b8dd6d744230ab262294e0db6d49c78618fc4fb14b4ffa712ad6b0938c3a6c7db8f90eff4b2e1ef883dfcb07df1bb2edc79cfd17b721aa722afd11cf10dfe5d25f71f6eee19f4fd88a2e290d456660d9a9db545bc7db3c1aa9f9c32e34206b9bfd1b61a36bde9bb885da49849654f148de53a8f96425fecbe19bb903da67d68a12c336865952b3c25faddc442e4a40b9c66b76314a87e21702f232e18ac0df29c4f46248924fa231b311f5a23088b1acb86502cb96cfae1eb9e493831fac55d6997a15a2b5a7dddc12a2b88b3af6e117187147d150c22ba2c8daed3ef1036ba0b7e89325219b99732e8b9605bb4cfe1ba23ec5217bb1dcdf2ace722f1259e1eb1c169d91bfbb44b4330dfa69174499623fe25165fe4621bfccc619b8425b91d3de4fc092d8b7c7c654d8e70d4516c94fa4750e59448937d65bb50ecb3be29e29816ebb5650965967c31361206f7712a2a5829418ca5b4d92e8145172caa7a15309cec639cc61b0bb95c3548f50230b2ce6dde208566ed0970cc6fffd8f)
(pk 9 27 0x52254f2e956ffb12edd6f5ce12ca7f44cbfc42d5e67bf417d122eb4123991a11b48a2715a85d6d389308dbb944e1705a877c50f3a1894b709508896e7ff0a9c65fd1151dd344285669353a9f0224d56098d1cc2cba660908d0c4576593ad5df396ed609194fc8ea5bce138489fe7eb98d5b66f2246191b742299bc89cc42930866b588dba55c696c13ce637153c78b2b446d9a2867fee533cc92ba596fe4595b578b3c44bef97d8e6df595613edbd9ed17da289219da465f20e3a433182dc77c9d1b934789e3e3157961a7a3a271954b358130ddf5b952b75086a6d6fd3887ba53ad82788249753949be9f6783363b7cdecfeb8956451dfc37da63499be337d2c23849c165d1849775a0dade3a12bec4bb9542a790d937fadcbb94e4928767f9998cfbc3165cf77ae18c9f15b98f5ce745bba8a3cb68e8b7434604b66327db66e70d94fe42ca3bbb9f50e49add4e1ac8c81397894416fd6798e4db8a1ac6d3102fa239d081b0eec3738ddcc6b25109188631e4615da9be33252137d5e4e28bc926e51396d744ddbb770ee8f79cb18e7e4db2ce297462334337))
(br 123
(br 105
(pk 8 21 0x16a0d843faa95acb60b16b4fbf50c71f8625145cf960ff9dfe469e9348a0d897b31ba871e38f4e28f94085ca109526e73186a2066ff56b059fbfe4de8631ce8a39666289f54f39ca2fd4d8948443ddde54e1740e79ba7d2d68a40859763d5b8e2b0d05e78353d902d2c61a9ec672b7725bfdce213f6b60d4cc70ec2b765b9d534e253210ccb7d6e0c50f1d4ec9679c35a045125be8a244334e31e6f4b79bc769894f21b9d654785d4f37b860b3e99918a271432d9c60433a7795d)
(pk 9 27 0x88b33d6eec989b4f2e8959ddadf4790d68a9eddf5f5c932e9560b6f8363289514d7b719dc708c38ac83290ccfc71c4b1afc87e6724d1d2e836fa2ea9e4d7947a894ed73225a9ed7189659731d0624a724d3e53b0dc4e75ac654231d0dc3377cb31947c2cfb2498f5afd996122df10ccc0b219e75f3c53efb5ff4e2db30de638f2a4c30858e8d5a97f7941ad653c783653e990e9e1a7d990e851e1a907af0e0d5fa71cceeb4b2d7059bbbe9f03b3c4b5cb896668f12fec86b096434f21b5cfc6999929e4434998ffaeca791462632582dc59edd170369b2598e4d3f7844b2cb8e5c43259fb059f4cc31250b26632a3e874ec84b7c86e106c318f18fc33ea3a2592706bb3853fae2598c83456f93ebbe71c7228e3eb99e9ccb8364092c6b6797f79228b706ddd1a0b1923e1da643114c7fc53a6b8895973e92c31ff2dadc3ba1d861f4fdf665b2845bcba5a3a22afed3142970e430cc5c21bb3f23))
(pk 9 30 0x46b776f8895f9631b992627191353a527fae9ecbf8c5d9b8884460da1a356a5d22a3cf68153cb222df32ffc4ee515a9c93288fcdc559983329121bf90494cd708bfd65869fb04be8669c86b2c8e7d0b8cac9a9c867eebc2ef02e4b35bb56529e9f0d54b5dca71c24cfe3e5788bcbe86a176f9970eb73196b5395856125157c79654385d4adf27c1650aac334eb718f5ef3c48eb8803b0915e1361df1143919b823e446e234ec8fdb2f7d0e71d6e57d95348f11cff230d26fdf25ca77d124b8f97fe10e123cde71dca4511cd9be174543edc521bfa4363dae5589a7ecde40b7c951e4de9d9230f747d7f393c2b44fafd823beeb83ef4dc21312689b1e3da284abe1a2285ae73869fb833850d10acdcc649238f913f4ab86825f4433731b7ffcd71b90c7e4353410dec34c447a3e167f9d13709cb3329e0b2ac2ecf50a9452f2875bb888a2d788bbf0c97c975ba6c4a876f2640d4ce3ccb198a4a24433fd2d6df4d8fd492cf744235211c78649416fd5ba1c5224dd4f881793f552559776fb3f5f84836786702e17688dc7c35a71d9add4e2ee4ba76452b2a94247f0d26c8c620d4dde49f43a6ac8236bd388ea5593848aca321708b8e7d2897f5b67)))
(br 176
(br 98
(pk 8 24 0x638c73716f2e8d0469f3665eca75fd197254b3fe9c0764c5ffc4310196f2e2d6a5cdaca228a31e43138cd3cf25b5944ebfb5380822956faca0663c384f9a4686215c6aca5bd1da8f92bb2e71dcaf9bfc3112cd670c6bd6d0d114792665edd65139ff0ea7b560b7908dd8b296cd4d32e5bff9f89b032693642cd338fdff1d0c7ff1bb2e12a596be2a6c8d04a3d2cf14dd4e023adb0c38b54bcd32e4e470ac8e224bbaa55ca8d5bbfc259c311489cb6377153a69612c8bba9e7e73a546f5ec314f0ee1846edddce015b43bf52de068a0ec4098cdbbd7451e0db2e4a96c592b5b8dd4f0079c677fd7aee37a4d8c6d4ff3f1366cc3b80d1d1bfb97c8e3f25d71aeb60d9d46412b0cac4f22adc63b390dfa06094d08848dd26272550d870c66c7f3a9bd)
(br 119
(pk 9 28 0x225def9921775a55a3c03323735cadfa1bd782c32234eff28ba84b02173fec28d4d86b5cc86712d0b5ff5bc0ce2b70596444ab168f5366e408ddd69d9a46b77d733ad85a9b1e98aabbbf44acd77a7157da82bb589ce6b5a782efd65d4e8768efa2159be8f76a3b75bbab5adc1681d98f9ced16c8608c34cb6b3b607643451244e1dd6a7342ae8abbae849fa13f3a1c16635dbb45600caf8806b2af53bc94e34895f37942a7edaa6c7151122732e62a72e8772271f2b57afec4b28bf57622a779370d6eb8fd9bd65cc34da9e076166a79b5a975de881dc3486e7539669b3bd5ad3c2b1ab13ceb28f36e44ed8705abd779a112dc57c5ae29538ca5b676d33459098f38eb2b896f69d6a28f44b57443bb99748f5bb889c53be5acb730e6d977173a94e60b7440c7314a951adf13b86377eb2e73dac2ee8abd76b2c38b5745ab2cddae61274f3185d76e543447ee1b8ef96e6e6f939bb0e15c7975faaf868da1467de82c977f806d2444e28ebbf42feed71eaf1866e112d1479c8ff159a675b1a86e24c0339db99c27a52dd74b7372206a7fced7059be4a259591e0b52a9d6624eec12c90dc93afe1)
(pk 9 26 0x728cd1358fc3812ac7ea529ffcff26b8488ad9dce6f993339567696a1cb7ea53ff91eb381207c9972d9facae739f88e595112529e9471812b3fc2d760614fb708d391ce35e5b991cc2d0ffe311272b962d8df5b71595baa53e98d7625037380664567fb2f0e4716ebc477faca7e1ee5ce84381917689456325bd38067d16baceacae765b352a2984a585bffbc91c53a71589c7e86ae9fa5b159b5fe36f10586232ff0c31a0b4dd394f868ce0365c94477fc394ff23380c6fe8e82d652e9cddaa7ea0d856531034f2cc16bb15aca37f6d9975dae27ee7d71455e53abcceda65ad89c3a206c7bb1c377ca36859c55e9b25956173ea9eb743c34031572ae2e72529c4a869bacf1e01b4da6db89d5e32931f7742e7312f0c5dc93168031ad84256d1651c47e15790cb0c397461ad9e286d03b73958649a9573a9c16f14e1add76b647578272c03b500d273a0e6dacedd298d5a4ccee531fe9c4ba253f37)))
(br 119
(pk 8 27 0x19eb64f89ca17332ffa3312911db6ff1ea71585c1646f38660bdf384bb5e11096ff2189ec2af2be3b0bacacb498674f1cf89bfe4b09913dce0b12198cadd9357b9cc26591f4f73b18645b2b7913b7f5d6416a7acadf5ade4a2e126e3c2363d4fdfc991ee2b3cab1644a6608e3dc77419e4edce21bfb4dd13d28932224dcb5e08d7a94e36e7695a9e335d0c98e6347f38a7b8aedfd33c63dbd10d4466e7cb372859e250d5dadd6bba96d0ecb81ab0a9424d6cc661b3c1bf86cb9567ed3c9f12897a1439129e2e0bacc632adbbc54ee71cf0e1643ba9918d93df1dbbec9a9c648fdd0b96b630fed36a702aeb50d53ec228f918cccac0cb589637a1aa5475cae5e92fb5c1659837b2e59b5c2ea525bb)
(br 123
(pk 8 24 0x49cd265b47b3dd98ccc7fe25cc9af36b5a432861c44eaa7a3cc7fa53bfd9c0ba509449b8ffdb9ca53894a7fea4c97739ca165bf8bafe7290256b0f921c49ff85d3ebb35c7e2d6f99c21ecd76ff042e2a716c7a4c1625ad6ab66f9893ff699ae63c19ae612c2279083670b0c17eab62caec477726d0fe44dc756ee212c182d0c3261892304adc93cb0c8b6212ad6edde296f708abe727c2b330b84b2a225ad8ce1dd8c79e12961e2e750a1aa74ab849f112ed8d9e06957be31c7e61a048650c3858da634ab9c16fffd37)
(pk 9 30 0x196326e232e775871398c9f72944dc427fe5de4ea930923ccccba715b840be2186c61d39264fad4dde47e3353d979d04bc826bc56171f95e8e952d89bc45961719a556ec72dd0f6a5599665be239fbab94e212212b1be955bfa9c661738a8d7eb9ad50ce5f26e578ff2e2391e6e322d7965b956ec60fc869b3730865b1cdd9712eeece198e1b38fc15a389e3f288436a2d21b958efd5db4cdc9713b2e7bd706b30c44859d6a70c68c233f286ea2292dfccc1b218665a3d8fc45ce4319ff0df7735ce5fff9d39e1c1b86f93677fb95762973a1d3b379aebbcba0c4dff3f265fa89c2493230b74e6319864b653ee8655e9bf89cd4f1172bb5a66e27791f9bf0e2c2c95ad930967bf4334bb5627110b9af5e3196bb433a3a22d330c356788f9b8cc2e277eef8cfd50f1e2ac253353992fd39abc4ed3950ce8e526b95eb5bf4dc7b9bd6e0b195e4e639a5c8f2519e543f21f29612233e5c4e8709e15d927026593796d1eb7ff2cad6b35e4469d53bab852a19d724c2452334b08dcb5a89c86d337434e64fb2ea7a545629096b9edc23324d4eff5d)))))
(br 108
(pk 1 0 0x87)
(br 101
(br 176
(pk 9 38 0x2b0525f86d58bb8df0131a9efa12309560b12ba49aa5750357622b082525e6c440cb7fd0ce56ff6018b9194a22fd2eafe5b87c7e9d1959a29e5fc7bc73700ff5d423d9c9b3647db92c2424cce5585c463d4a131601feba918fa15c7ba4245dc1b73004ca5d138cf9a5f87ce1ce88f033f3f7dc6a10d51595c3016bbf41f218fc4ecd4e8848e29976d758462432cb7e06256d0021456ea3f06e1c11804362d3e86a45751ae463773002430d9e8e61f004fc7d4714c4e1bc382503059d3e632b3f114b0e1bd96540182974e6434eb354b6e4775a70cea7050d5d35dc96e2ea70d7f1959a19c970d6bbc7a549319e1c24ba01cebdc53322359c20ee6c6eb722e659b5ccd047ae732683ace2524d2a5fcab8f1ccca7b8be3dc97671f4f54a320fd38443653ead761ba9d2dd4cd3f19c4d0ff129c6e03218ca5445778412bf6dc1fcb)
(pk 8 30 0x12c05da2546b3c8e2324dfae150eb8e5d7a70263c78f2add2a709ad75fb59dc4671b9101d71031fce8013f164dd06b58c4869b12a9e9dbb1e2a0592dca064baec4e3f117d06ebb25c2e49bea6f2589c62592ef89be44677ec79bf9b612ef4c0db344519675740078dba9f4a3859d349b009268f35f351a4d1b8900091f10d5c2cdbb32594108ce64fde106c2b5dd723a969d763f69f449b5d974a27e9f99cc992d42320d97577aecd7461ce2531be64be8074e509924dc4518747e585b99cdc04568705ff864ff133bfd9312bf43550a9cba0611121f))
(br 110
(pk 8 23 0x3389a47a7a711195299bce5bc58da1676a2c5ddab24fdccb47334baf71bfb5cc33f2946de7eb419230d07b16cb09af134459ca422e72d35c946e2d93b8485218fb4e53cc8179ce7f70326c5385e729df47e64a94fd86b349b6702a050186c4a1b7575f7e30c964311f2fa8061bf3958dd658889c5b13cf0e5adce325acf51dbad1281a0d4b7d97c18e3d2b2af8653dc72388c3401854b0acca0cf2f9741b21d8632ba84d7f1)
(br 104
(pk 8 19 0x16c7abf47889b5f3094a7c7837858294e5253d7b39cee13f1faaf12c9a688c5c3d447bdd5e25672b0dc44863f87196e9119b56f45a251b8ad3bb95c2b6874b052b69a5d0ca2561becc6097bbec8f52dca8687b1ebf06564a55e4d39d4fdf16427a7e1be61cc493475f2cfb218d3d7ee104c7b26328f56f44f30d263992c0a5255b74fa53c7b850e32c98f5bd9049cf9ce70b129101)
(br 98
(pk 8 26 0x470247f934784ad69b6eb0911cd4efd0900f0b5dca00a58e65b21b5c1a270280cc88e4b6483f094d7cc8ed592ca40a4a35edc52930da442c1102d3a9e0201b266574049770113a3dfa2511c45c9095381f399301c38931c72e8fc88450d0b1296fce9b8b04f1939ac2df6753c9316c05ab724963f19c94243fe72b394ce2705bf57eeb5ce33e4ca7bde9c71ed79cbe45b0c0173228b61f22c3643438c33245d7f5)
(pk 9 32 0x7a0337c5a7515ac2e7112cbf56c063865661ba9b55bcdc43ecd1b1876a75cb006b7361588ee9c357a8c58286e6437ebcf61c25835851953c4b1c56653bd64df641acf4dfe3e018ecb9c0afdad8932583a735fb2e5a2596ea73969ee8b9d5e2b5b8d06de75b5841d70d7edd16c2462dd57a680c5a3dbec6decce198686ba1cc86310aea0b08aacc62b57bf406d75377e45f39bfeea2b522b2c048b253b36ac8b07d5bc64e2a25b65c1d21a045ac98a6ba3712a1c9c65cd8c8a54e1ac6500c7851292129d96368428bb5469eb2ea7a3cb6e916b38c70e7011905d78bbb86fd37e3ccba732c03b32f2e290d4b7b16817537cb537090d59767003371a65d3ccb90e6ee9339745d8b10ad9e83625d70454e15eec9b9cc9434c6d705914568733a3dfaaf138945a37e10280d14f2dd6b03cba2ff44b6391e9300cdcf4e1927c20087c59858865631ce7fdf700516e3d27161894fc3b32b7eb56225d3d2582dc2e71f8a4c3195977b9f3af02d3816d43fea45f489c3286c4ad747))))))))))))
(br 174
(br 161
(br 163
(pk 6 27 0x6f46df594373f006766d928bc1bf08044b5f718292f52ea32a9c0ee73ae7c8ec58e6b6833567a45899eda6ed4def7)
(br 144
(pk 6 22 0x15e588bc463d3dbc9265adfdea3f27cc70aedf468bfac5890af5eb0f0beeea8dd1d1969b2c974582a6f)
(br 176
(pk 8 24 0x6f8e462eb51f17bad586ec620f39babaccf12ff1c8bd0db167c3f5b0fe3928a76cf99aa728aa512192df3079342f5b3f57c8761fef80824dec5970e3f7aaec9a86a2dc63719536ed6fa4cea874b9579c7eb7d0c9a7e97836ea7301e59a4c7286d51668cabfe872a87e3e6c3377586bb0847e286ea75994623970dfa9557f62ad1a69fa854fda346c4592402cfaf9461b39d89e2a5f8443126e75d80a37aeaf29d93664f6d0d24ea96cc925caf9967dc6cbcd37dc65585c932eeabfcf422e7195c738764cff4336e9d3b758dd9acb6cb7185)
(br 196
(br 143
(pk 9 27 0x13babe714d20eb94bf8770be8548627934f20e81c4abf461adda054ff393499eafbb4725fcefe51218ca1e6d81c9300762790c0aa04bf9b9f81e8e46e6c408fdbaddc2f9340eaa317bd194486ffd326de4944b926af25f528c26ffba89edf5521944fc611289821f39a4d92cf4aa58abde3b2eed25c14461c8cd36789f452719a2325a4c9a3b4dc26e19461c37f22264fdc439f8521cf4afd539ce70bfe43a5c039bbfebcaf21f3c45bbf50248c198928b359e30abe424d92842d23d2a6499dfd62f14bd67a3a1af6c650f013e6455937553b35bafb2aacbb9c3587e0e231283cbc052164c8e4f9645e5113c4a9bc971dfffc4bc397f5788b4c46f639cdc391c7e77b9be1477fb179121bf1f538efedd58ff9620e58a9d02afbc805d7267d92532649b7cfdb7758bdf3cdf0a39e6e2f057fa191d95f58e7bdd5f5477f178930d5f37fbda364fafe7901c2f9b86e0a6657ea94630e7954f44e1189c5eaf87c6866ff47eb)
(pk 8 26 0x9f5870fad97eb258939935997a643669ff3b335bad2623eedf0fd3baa25ebe6646e2cd35b1d6255ecf8f73c579ea770de454750a91d39ddfc45baa983538793aeecf72555dbee2a9f1554ebca24542a694ec7ea376ac5cfbe2bea8781e3f1bf58084eceb179e3f17b4ea8cd1d2300af5a2c947bffb26cb078fc46b2b7c6588fffa04f8a83c46435959349a76dd5557c4e3745b4c49e793588bd81cec6a8bd5f67da6cb2291c4497ebe53791d42aaf2b7af49bc46f60d6a99e44a3ee3eb2abcff9d826be4decfd3114044df9fd6835a733e26e596d2e15fdf0d4628ebfc4ea494764d6d58900ba99211cbe19ee9bc2d770fb5dd555e649564a23a73f71ea15559587))
(pk 9 26 0x193335bf5e9fcfee8e42ee3eb2857584b20f356df3c5b12c9febf8e5610b809c303f267e1ca4c4540a98e9bebaa2bc5df267d99300b92ab12609eb5d914afdf3228eaaa62f4b3af0de6ce19c96225da554ec7ecb4f99fa4913e8aa7f72bd542e55e6b1b75439bb7b4de0fc866e1cd50957805407a9bf37bc9b6394183d5622075381ed512472bfe59313a369bc07371f87b3ba9d77d600826afb8c77309a186bc7a395d80a6f539cf34076faae993babeaf22b867ed55d55dda675ddbdf099f3febd927cc07e14b8f745d8abf8c2be5990dfe515589e2af2d3b55577199bce154cf7ee268093baca07551e2b975e6acf76914ed33785d9205fdd6555584c9ea03cf75e57e592c8acfabef2eac98fcfe34cdd9f00787760dda7462107a0c014d0dc8c8dced976230dee77a23093df3eb5a511935eff03a0c7a67d35761bf95525e043f2edeedf0b8f4dc9aa704d55b87)))))
(br 157
(br 171
(br 144
(pk 6 16 0x2c5d64d1783dc4b2cedb6982788dd67309e230ffd33f6c67a701e47a669df8f247c40cff29272ca9dcadb5d92c9373bc8cbd8526af3576e524db6d371af19c94032b)
(br 180
(pk 7 23 0x118b4979d27fe07f25e56100dce8bbb33ebbabe7b3489dc63229a8cdd2dec406a3e2eeddd5f672d8ce25eb17a5623bb17b82a1aa3ebb73dac2bf1431c6a8fad6e72bbc395f25fd1fa0f21a5326bdc8ab38cf3baf)
(pk 9 30 0x13b19cb294d196f6b28e9c665aebd9a097fa1a4b4ed936e8b50ef2eb7b2b7ad7c6af8967e93514085e0f4d5f89ba6597944d2d0303f86730bebe5941487e296e259a7b5196b25c393e43b92df3fd9ed5f319264e2bd0ab9ffe2c64998290358992e7669ed5f1fd17c664d63e4a32996238c0d7e0ab74b6a33df582f70c5ac5bd465b2f4c68b0194bc8a729318bbac6c214e4c55ac6be2697dacee863c672f91a493d6cffa169263334c3ceb7b3f56624d563277465ce77f5d8575e4a4edfe2d139ecafb750ef996c4e7ecd518a61ff5a2ceb4299ef63fa9d89ceb70f759cb175b6c5dd936eabf61075bd6bdb114c1d7badc5ddab64c4e7b2db6d5f2599234074e01dd807ce07b9c1694c5912cef9a9c7ff25cf1645a596113ad9c9030b6eca4588fd5feb1b7c3558a403c99d7ee7fb0aba375a353babef9935e547dbadb298f7bcee48521fda8facac9b3ac99aa3725b6e72183d163f01adaed3e03c4b2913d5f2d8d4fde7595d632f29319cdf03250668f57a9f51f219cdd6758789259ceb8b71f6db4cb6bb22d2645f29169a33977afcf)))
(br 181
(pk 9 28 0x358a58cd9ac3fa9b74dc0c3bf99f19dfe3aa98953ef77cdf4d0feb09edc6867fa388807a7fa01d383759b8cf622df4fb34ff9d89c12d4e23fa0649e58a61192f8670d195d931fc2eb101fc233df3ffac2cff40c4347ffd374ec229f13e25b72a74ee3ece1eb35536991dc64b519c27ec99ed3b14ca7eb658dfc81bee98c2ee317764ddae1b2d4ec9232ba767e827e74c0ccf6501ea9a1ab5b384ef8ab8fb6dce4984784a729d788eacaa993e47114eeb08fffaeb339cf6b70c54cbcce25be173f78cfd2519ebc1346b64da1a4b5196cac11ad8b6afb2d463fac207b774b26b66b58a05c673dbb7c6e81d94ff0184dba313384f096b70f904b8534aeeed40956b7588fee123fa7088d395325048bc38063c8268cc076cf536493bfac5ba6e237242bb5934a9f59ffc26f80e9d6e03d9c37ebaf3862fc4876592629964ce0ffce4f91134c4e70351f290fd8791c624b715389c5e71c1d4eeaf84cb600ff4460f21b867ecd3dabccb2155ac8a9dd6ce01f92a6854dcdd57b9cac124b4f)
(br 121
(pk 9 30 0xc6319b63dcf08efc4f13bdbd7d760fe118f77373fcb4bb2f094cf57cdc1ea713f7611aaccf3f03ea6df167da0cac43ce1afe3fe22f031c233bff3d7ebb377b18c238da7771538bf9c37a79fe17f6e8d373fdfb498f44e595c7374157286e7ec6df3ff9f8b7374318fc8868e09ddc627fb6c5e4765fe639cb79b13d5f1eb866eff3fd7f60be231538d98d2c260553bb8f09bfe29ffe5ca1236dce231ad5136e341acfb36c3c13e209afe2f78a7e5bdf8181e376e98e8ce771af0c98186fbeb5a8d6ebf23f08ef79c5313d38060f16b3c8ea79cd5ee24a9f8c3d0dcbcdd231854671b19635e270784b387cd5f9eb72feed37127ce78bfe36dce27e12fea32cadeafb04f91e8c5dfd4f3fd1c0f73b754926323b86a224f8dcaf63881a9f2ff465abe0312cbce6319bf9611fe772bb55f0bea3ef631bfcdcb587fc71a71878e37b648af9ef8496cb46a155adab324b23723b92034990adb9ceeb4936aebc7b5b82fffe31683e8c71d9ff42e11ffc25970ee30a1db775186f2cd1b21468b4ce030f6426eb2fe9cc7baf9ce62738799381190b9fe3727dc66707d7bb6a66606fceb2b0bb5c6127b57d5e19c263f257712fe124762a38b)
(pk 9 32 0x843f7b33148ac6462198efee157ac7f59ced69acc2957b2da6db70d394fc429a9c9c4df2871646371e126a767b591789c242ece33958b34e0d97f6996efdb77239f65c48e19f891fc85f3f613e7705f77f13b6c1b04f17d0271f7711c5b3164b2992c76c33f64b7ed0adec2e261c33ebe77f23c3bb5fab5b7487bbbf0f67ef1e1ff2cb5e1659cdbff3321c67962c48ece532edba321711a689449aaf19b2c5e632d3729c43a9f848ef22f2292e6328feee1f959fa62b227288b5965b998a6294b05dc56572b74a22d6fb5671b7658acfd4b57ad9fe1649727d62b76f8a45bfa12af842cf13713486b2c3c67ecb4ed4e37c8a472598f3cff9d95ddc2dd58adcc64ffe9fea2439938eee3f44b245a33159babc1b14f9c197769ec52256b58fe85d937f8370e3113bc9ff96e319cf6ffe1001dad6885feb771b841ffab66596ebc6ad6167435b6bb258fd34e1a72a6662c99d6b58576c996d96af53df9109dfe84cfdff539a75e51f77f23b7e7e9a58c7b7fd4c1b64ca42ee37113d6b8b))))
(br 165
(br 144
(pk 7 24 0x75abe71bdfc95fe23d2bef6551194b38f2ce8ea046ee2ea1a91cfd966392c2357ba93e55ac44e3f1b8c954647af2731ff12ad7d961e026ced5fea3acd07a047e55232c6a4eb15caf3704ca597ae75c591bdb698e3aa9316ba93d9585ecea731c9a0d9cdca23aabb1485c16e28eb4d9aa9258dd16cb195b)
(br 176
(pk 9 23 0x4ae194628e768eca355958ab51f75a8e99225fb2f919c65e519bbace1996710e32ce3747726277c5ab3571d6dd89468eb8c522e15a4c030a7a9f4a37601d23178dc294745c3539a2f8670f560331512858c925c167a05ec465178fe1bcc9148e59334b7c1613c33624b06c17ea4b8ce8e64d186a7d1eb6c93a7595aba317728cca9b01b74637d2adb62f25b3ef23eb5697325d664f8c930d7f42b51f2ac3d9156dd1bec472046379565fec4fe0d4150942de5d8e58a84a651c3a39b1f435597f451991771c86b4e6ac5dc72df7e956c92591cbeb32ad152d98a815408942cdd3f48fc5aa790bc2faf9f89d9739936fd6730c672c7f48c7eedd53f4655b3f78897a70ffa8679b477e9560b79219b8f2279b76b8acd19ccaa73f56dd47e127fa2b55752d8fc8d37a5892e4738acb8adfa81db0af8c732dafe1e05abe2b3f59c2b9b5d95fe2aa1d0942f5b1ba58e19344f38762bb4dc6888fdd71372e9ddc59c8dffb06c0b91a5ecf4e2ba3e1)
(br 180
(pk 8 25 0x5a35f31bb3bb5a6cb0ddae46c6cbe3ececb5998d2d86556471f52e0b6702ebc235fda746192c23f76b2c16fa49a2cbfa1da6f602d0fab4b38d5e7d12b4ff4b58940cdd3d11d7d24d764b8f643557acae1894af3edb8f467ac3f51e1c6406b757fb8c93dabb585ba2e2f4ea120b57745ad62b57d7687a31fcd3fd21d7f1fb62066eb48d2a32febb57c1deb0bd129658d78064a184dd31dad625582c3ea8249aa3f77588cfa3f12aabf55fae3d26b0bb4ca32bfdc6e3d1285dfab6194304a65769d7cf7cb28dd71ae308d3b588ad540fafbf41708d7f079f954c9e5dfc59fbb2c0c05be8532b4738c4ba7c635afc947ee793251ad9abfd27754ddc8e4a17babaf87cf8fd2bf4c87372c2561ff97504d9cd3b295eefe323ec744d32baee8c0625e1)
(br 196
(pk 9 27 0xe33dca4264b3d88c5eafa1cb68b38f3e5362122243dac17d4f74b963beb702ca2dd18b7c2b624bd94871a87efa38e1c78d25b6c6f1da6cefecf88999bb5f46756d8196205747593e35893e4bb77dc1e01d39c6460b11deed7833133f5bf59c60e8dc5e4b4d92e7b1114a04460f5b8f6fa87579e822f55b8bd47416fb1db3e1a849ec130fe4df539ec33cb459cde55fa6250fd6edf31b92033bf93eaee224b87f6b32f4ccfbabafdc5bf51ecfcce7d1129236231fc9607595c90a6d61187584c6cfd887ee1b3e4a129a6fa3eacb6bf2376c6bf562bc95be1abad71ac466723dccd260d416b10a56bb2b01d96b32416e48a7a8a3f7dd162c96ebc57d2cae1e980ad79622ce9db8065b71928f7ea8b3d86a234ec1ed3668a693aa0e4aa067e0e93bb388c6e5507d89dfc4b99c24dfd8dcefeeb5f467557bf5138db0f5b04a72440faf0fd0e4be988556b1dfd3eaa2709116fd89f422972d6dd4dbab5deeaee690bef989c1e8de9b8c855ee7d07413233d8be3a1f85885775c63d90913ebe8cf26b8150f69b74f6476ee55eacd5944e2293e1)
(pk 8 29 0x1baa7c92b122cce3d90e4916c374662a19cd0dc3c7a726490e88e90e7c5e06fef9251df58d68f6ef4a78d8bd1923b9fe570e41ef2bb2d946bd588fee1f1451c74c556e49b3e4d6e480c66bb94754dd1d7ae2f6ee12bd5b926f26ed8b9262aaa0f4580cc99923192b28c646dd7bb3e3f290dcb14769c5c1fd1746650e13767c655e94762391f60f25d1b7d01719177075662f73e31d6222262f634c33e8ff464761e233153dcec2cbdaa9264a094fcfa8d88c9acce297babbb84931c9c2f714abbf0de2ac7b47b1c9dbc3af)))))
(br 159
(br 184
(pk 9 28 0x6a3a92927c2559ceff61bc9adba2346d9ad7019783c892869ef4ed3f8b315d9615fe7e835d773b2dbbab04d0df142f224d4c135e8cf1d8267a1e9c82e66a771dcf9d7eebf046239f4957644447450872c0ab22967185e2b248e4a28e9264b14cfd11c1e4a130e5923724c25af0b95f4183c6a7f9f4cae12abd5378ae10b8ddfa0f40d6f2047325191856e5fdce47d6339cc1676f61bbf47a0d8bd9a3d918055e9d84746d5f11abfac4c656e8ceeb0a3772f2cc94fd4d75dc70c84073f751f5c719ca43fe751f37453b70c913cf877f7d0391d6e71fac9db74283394b85ba265772f4ec47fa108a43f4fef8bf0a626491182aac7d039c7709906e8d677584b2dd49f7b85fda210098e7f86c9dc19fb5f3248781d7ba991d8892cfc6cdd23170672300eb3e4ebbff867ddb7195cff392c2f7c924b85c136eaac63d7c0ca285ce3b391cfa522af3e7594ceb3ae372c71d6ebf3392e17ea3fdf467210a5ed3b0919dbafdb70a49fdf18e8f8130e9f57e9d83c8f842971645d967ebd09e5fffd7d186fe4cdfb08152befa7b12ca56eaf28c5c3f2993b499d47f9f12af45e81d5)
(br 196
(br 141
(pk 6 19 0xdd29219f95305db39bab26d599265d7bac7fe586a5fd7b75027a2f2fc8c2153dcb39aa79a0f0a75469d782d7ceb04c96aa76dfad60dc4d4dba233f0df2d5f4642a3d55b7)
(br 121
(pk 9 24 0x1267d27cc931893e76acf73569336d5f8176ac2ddce30a0525d9ce3bf19c2f70fdd613dc2b24e3e73fb94d1d652d76e2384b7ed5d78e3b0ef84a57cf7ede51b804e3af5d90a2e3af2c98cfa0173ff996357bef6bf8ff9b8d1fe11f2bd8dd1a262a6970d4c67d72b9f84215db73bdd024da3bd88e1e8d8b402d70fbc26e73eac139642b7e6d9296b8d4981efbbb7fc7b13258dc5e2336f56af83c10bdfcc2103027c7ae1ea3b8d1ed9207096fcfc2357c1ebfddc153250ab7d532f6d65eb7d0aaa74606bc3cb64c324c557ee2303d53e12bef773bb593584c94b89773bc5470d93f78ec7680c6e130564dceb0992425fd8356ff0ad67e250fd47dc7d93d59537fb9dc7ca65fd94bf476b093e2535ffdc7dcec9bdebd6e26c5fc2a98e3217248ab588d6ea983decdbaf96bd58f6e610df89526efe096be6705119ed46b702d7d5)
(pk 9 31 0x2bd6edb69b35d5c24980185e16fb65f2680d547e5e895fea98e59c4f64d6e8ec47af6add4af895267b2f4ec4d64c6512b6c04648a44a637391c451d93589e4554dab25dd4933da58ce6ecb0140c8695e4a31c2aa997aeaff02be956ce8eca9a5cdd5791f56d32a8956b6ad2602b6c0a93031675c9f719fece7b1f51da6c987d81af8177ce324dbe24f95c353915f49d57526c026e3ead64b26b4c5a7b27c4a42a7ee37533dbf0878063d8fcbca269d7dd46e4b00e762580914aa72cbbf03c236add429aaf65301329670a493aa29b2fdc3f111fe1a43a0ece7d6dbddce7fb74ffb5955475c7c214910a1fe4c339fad6a9b562d25bdc6251f08d4f852e22ef89a7b92ffc4923283c5ac9a05be4bcd91bcb0effeeafb7467c9b2cdc54c67290adf2372dab2fe373dbddc71c77b93c0ebdc637d6ad933240a6209a5c7d8103c8c0a45fe8e117ff51c6e76e9f9ffab6588aa94c71b8fbab3abbafd0a92e4b1b9f4449f709ba53555aedc0ae325dc9078bdeb5b6e3e71dd49f32ca63713d6baf06a37d3a3)))
(pk 8 22 0x188cbdfed5a1a5e93e9d82f6de3b9649cd8f602b8c35e19f49fed65abd9f0debfd62768d57c6f9f56f399ec937088d03a66e8a59f0192ceb2faa35ddbd6020bc29d70a15a3b38bc4f7df75b8280212fa3e9bb7ffc9f5789754afea051f7b4bd2d75e1742a6bb8e4bf58672baf8372b578a4a64ef3e465f029f59f9dbae589de7d96dd56f57c9d8525dee7b769f8b364c5b94f51baaaac3de1557bab4aaa0dc2237fe9d180557a5ebb43502bfee50199c7e49946cf959920a559edd6d65199c06b778a3edeefa69434e4cf8679d8d3a6e118baa0c67cb0aca615808561b19c37bb52f467b28ebca33902a8687d0a057aea625d547697aa8530cab699bf9f25)))
(br 163
(br 144
(pk 7 24 0x2a59f2e1e1b2f4048a8c3731f803b63d34aa63ef89b6ab046a9e2145fcca34898e466f941872cf1d03f4cafb4efc11b8c7da9c9f58b26055065586ff2649d38b22e6dee338cefaaaaf5fa6d5f25926f602aab38fc9f2f)
(br 176
(pk 9 24 0x8eaa0667e05611b90d9a3290ddb7683d46f21baa94c032ff01db248156d9dfe1ca3293c96ca30de378486d5387b4ed51aadf87a5219412ea11ebd1936bf348cad5f9146be4d67f9e937e28b3c25f8f4dcff7337d543cf39a37f5c0617fec045591d9b22aed7f8ffb77f1ccdd64123738f3b594060547bd47148ca8b671789b22aafb7592db550de79c997e14973b5ef46755954ca55e117f1d42ab5956bf9fef2e14ed9a55b6d9f558691d05494e511c5b26120933cee6c67f1402af8fa5f846ce610845f909846a38cef8ce7e4ff1b99f97cb612804a3d4009180d9bd7c7719f3419cf7aeb50de2b5985ba251c9361df7d650f11c3d92381b3ec9b355f65d656197e41d91bc72ac1b46cc757ce6ea0f66b3e6fb0cc999d1c53da4ec67f26501537494f24655ba96cbc1bbb40a91e6c7a2f439af5f594c365dd5532df08029db2e79d7db01848db7e49314f8d51c5fe6eaa165c95d97f7aeefed58376729957a86f0e6ad1cdf5b67cd5c59ae47438b43fc36473388e679de03b594dc8b2316fe470d750dd6c12022ceadf82516cf9565347c3)
(br 192
(br 182
(pk 4 6 0x3b5a4e4d3aa6195fe202b9f)
(br 116
(pk 9 29 0x8e340ecebb5955f168bc5955836e164c47055961c03a3ad80d9b9c856ccde1c537b90fe73e1191c493baa036d722849b81b299561b91a76b2aab87770239dbfcbfb524bdc9dd553897af1c9f4d20e22576c9e03b72c6c6d65d78b0dfa89d99c5e4ee371a9b57d5bc422783aea33f98315646cecfc04f8d8728a2c247dbfd626314d65372767e58eeeeaafafe7b00fae517666ee13e1d0206e2cdcf7bb791e4dd2c39452152d1770259e122e762da389f229f881871691857d6f8b1bbfdc2b1438922d0f5f1ca6e472776b17f4c023397debaca4516af676c9be6e1259be35df4dfe489e15e34bb37f3fedc3366026f99cbb80f5eea61b4c7d5adbd910de82de5ecac2ea4535c1c532cc48bb8baa6b851ae1b75726be57bd842013f178bd00c39c35b1aeb68b2be5ddaba72a60af6b3932b9a71d42a449766b2b948d47725767f94ca22d3948f5c5dca74b2289eaf8bd0e2588b3b12daf165943f53d936075947da76722f2619e9c2846071799cf67e45853eb859d809533929)
(pk 8 28 0x1fe12030a4b7d34384606dd724971f6e326c6f087ad46e3ae20b781ac6dadcae1671abd0b4a62325dc73b3a8dd6d531ba6eaf5391d3b6966980eda67f9f2bece010af0925b3407e2abfa6b589b34acd4e0559a67008deeb6a9166925a9d9a0a0133a76a9a36854771d6c75864d8f166c479f54c9f00f695f19d4f6b22493e5eaa6cfba9a70ecd0de3f2d9787e45d57b0dc3795f8ebb45e0123aceaa69037aea3f669867b39)))
(pk 9 28 0x29d8faedf2452c20e58ac2ab01d35be6ce5b1e59cfa6e1c7674718f771f62e8c9d88cc20fb0ddd90fa6e70265848d9cab5db9c8aa76731f7c9268b43b4dec8e95f58d1a886e79a316405161ac95dce5b01a9d2c011ed0e7da373976468d96c06bf82387abbb3aedfee70a68b7b46da42c8a7ce5aeecbd58fb9613d002e7f72ca26ba9b3946a22c535b9ca6339198cb678bbe7b818506b9b32123b6c474a6261bad8326f0f46d303b6b3986e433f276792361bca6b0b7cc746d32189f7bc3b8cd75b23adf0788cfd5fab3dffc69fb9683fb7d3bfbb47eff164fa8db7c97c7eed23ad33bf8fd3b277ceff2dd4fddd69cc1ed22365fcb30d7167a45d7c78abf81e7cd721ab772497118b762bb195cd33f3bfabca701338b2a70a1baadbbd1f09c90030dbb2f40163192fa5dd94d22f56658d792fa92561738436ee1957542cea9f40f5b5770fb5e8f7c616177f038dc3c8a9564509bb59c0f4bee125))))
(br 155
(br 171
(br 188
(pk 8 27 0x7bb56cee4964af0e4fb8aed58fd9c0e5946d18e1b935efd357623098ce4f53fd9642f163f726e70b956e4ac4fa16468ce51ff7e1a6d5ed585cbb8c9d89c3af0f0bb8255ed5d1a05d69a45dd3b54963fa8d0bb8780e168b26dee5acedbe194c5893ef8ce720a7c30be7c590c7944eb6269bf16312d85728ca63902abfbb2ca596c52c047163f83ffd5dc7230a6db7faa7668539d8cabd7eb2abe933267ea4c3fbb57d3b83a13458057ef703)
(br 176
(pk 7 19 0x135feb86015f80346cd57c532c41b53c583a14d76499b6073b28f3e1f927fe0b9155ac536712629b565b594ce17e32bb88e1a8d1c966559fecbb965c496f9bf16cf80c533f56c9338776054c542c00cfd16014dfe99fc5)
(pk 9 30 0x7b2bc1757d1f58b6f92c069d8bcc314d5f00b3423671630a9f8e4d39b156af1c8465ef658c34ea3f0bd9ed616ebc02148b49df84cb1db06f0f577097c93921215d97ca3f5e1e8149d3e0527e8c3d55acaaf94f933b2f9bb02df5953603519feec4eadd64d16b23e8bd9f25acadf0bbd794c595f4a3e46931eece07193070108e8f9c98b02819c903e7cdd0041d2cd7b102ac993e31ec2ba76532cac645a4ed6594c6592692c1ebf3fdba926af8060251c59479f36d6c51d7762de1a81c934d6724153f8dd70d622fff1f45edb53b74c66dac4c49a8da32bc8cb10f3565797ac56caf58e7c7213a9d6393718ce1bd636b018c95908abdd9d6fe4d4eed71fa76530fd2c630fcbdfe9b5f8a68b66a765aebe7b4984f938a61c9ff7d3189e932cefaf7f4d769a76436680d6b753ddd82102b8ef4bc72cef7feea170fe1eaf92cff5b0087701b3eb116c27d92af16df49caf3e838fab24b0735e5305ac90059cfc2ee15c5c833258e8c7b1783c7f7610a1a6518c5e930b)))
(pk 8 29 0x2e8d9343b0aeb5aca9b0893fef6224b3ad35ea756af152af4d7cad30e52654f2bac4061185dc0752579e9449fbb0afa30ba98593152a72746f1437aa6b597a4fabc26d31ec7637c87dc45f35d91c46498a63f594b28b7381f3c960372b8663b37c2c72b5bb42efa28c1649aec060f40b355f699ecc84ddaaf7b8e42e5e5d93e6700a9e9e11b549ae1b75a2cf4f94ff65fd9322c5c9f0755f17d180170e8cfa15ce627a1cb6d364c9f14c8d0272d7bdc7a3ebd8e406b5df9ae7b4196d6b14c356590c7a0f27c8efb85c0614588c35b7f8f7dd362d136a3cfcb698bd4e236680c1eaf935aa73efd))
(pk 8 29 0x2bcdd96f30e1aeac723fb26e48bba8fb9cb17d5782aca868036b006fc5ed3aa51db9e4cf3ed18dce3da3938616bf398bc01af06aaf2de686eaf588287f080b0f389fbad9f2fc2b4c5e7a2c9c2fa0555e9dafdab76963d600afd7f17b3e0b0a8021f9678494e2bf698dcd59eb3d1d76b3e2f64996438d5d616aaf132516f629c3eebd3762db258e55f059ed47573ca3d5837b1f2cb3ac722f5b162ce027582d5601bc842ce6a6387538e89755d32ab246bdb81f62d365aed5e3729f878855b105f122a32bbc5474abc27b5d8b3ca054449757a1564d538ec469dff864540ab8fbad6dabee71786a64aed55cad325d359d6550147429bdbe95e4558bad779f322ab3d3c2efd)))))))
(br 176
(br 161
(br 139
(br 105
(pk 8 24 0xaca5f73dc59db99a720db7c8ed86876231787ca71bcb72ca56bb05ebcfdb8425bfda52854341bc2e13fbfe815ee77f17abe3d235efc3b61e83fe283f17277af58b6f3c52cdb6c14fe5a8091ce7c2ea70919629a5b1795f120f4ebb4b19db2cc99fbfcb1586a64ee14cf3d05c3e4473294e79a4d118bde47a6687c1e9d0fd6e54384883e59b2def613869cb2f2cf9daa7115b8e157c5ea58d83f6286817dd9f77a95a3)
(pk 9 33 0x5c4ee3645dae14eedf7ccfc46a59b5beeb2ae95a836230ee3d09736dc22174d885eda66dd92570eea98942f847b56a7e3d678375f32ce412eb112a1af7db7cd975ab2c86c69f9b6cbea4ee3a5a9cba41b1788d86196743d9b1b5cc1c9e87ccfba8ca349d4d34d395f551fc4f53a6ce6ff5db6c2e9d4ec25d43c13d351af1d553b1784baf900bca85e30becb853b63611189dd31b3dfb415e54e0fd187253bc83acb9cde3b3dc7d77be591899e965fdbb94f1a8768685cb109cafe699bf32cf0a76a507d4670ff9c24616b735f3b10551f28c45bfcfa825eda6d0ab3dc97689472869b56b9a76919a44e9a13449f814e6af9e8db9645ee048ff85be0f6dbc99adb1ea6de41b1888ccd9da6862862ee3909cdb8db98cf43576fd12ef888e50edff6f778e62a1f049581f57fa82446f3475404aa27122b22889c74ee0aa71913c22a71922ff86b3dd873a74a88454a61259cc3b98e110f9fa2e8d0ce794f1d1343c2689db26d9e8e87707db64613407a87aed749fe4b54d3bed8777cc8a0f4685f31c72cf3f0290211edeb4629d3a274d110deedcb5b))
(br 143
(pk 9 28 0x67d5cd1951a55df17f39129ce1f10e1a5d097549e2eaaff89a4e03f9a4310c277e541ced8ca8d73b7c4f31dda0f1e88dfe8689c8415e69b8242a761bb7c1427eda3cd2688d1ab44ba050e6dc8a9671ce7b2b56bed469dbab95e4b28df8ecb1868e41732bdb96e7451dd8abe2536c4a6576ac72163f3dfb09f33f9bf47cb10a25a6bb9337a9139c9ad62a3ee525d76cd659bcb7c9ab24ec8ae725ba98813fe7e2cb9cb7cd05fb097496733702bfc5cef915cee182bf7aea45c7d651b81f397dfc9c24cfff7578976b5d2258522f3935f3431ccba584dcf72eedfc99be56325fa1742ad5a8d9ec98bbb7c26d889bcaa37ef41f5e5ba59fbdea669599a6ac3e434e56ea3792cabe64dd839af790946dd4c4cd646a808752a878dce7511f9ebb6c22703c7303b177a475aadf25d63e2864b09b88df313bb636179743e3685eb01ef7468c4bfb51a76a3ec9a2b5664a94ba499beb710d14dccf7ec9711429ceb705ff295ffd6471d623bec982bfc87e52a6fd519a446eebea1b99a7)
(br 151
(pk 9 30 0x39dabdf6ee30b8d977eb6c4a7757d3a5d7bbcbaa75cec9adca2e95843571e587757d460fbec8c267919a49d83e0470d117483abbdf589cc2fcd87718547e42b5d2bef3d4edf704fbe63d3c583d9e7161e76adba3247fb227bb46217cbaafbaac5e734a721a658b5a9afdf9df14a153594e966feeee3e0fd86b93d12261b3c4b6e6783f62755b889a4fd8273d76ade2ce4f9bfccd69b4f1661132f7d1acd22f567cd37c94f347265ba2fdced1e958080251a68bc9632e44f44eea9d15b8defca35632933f5b60fa8c49d286a32fdb92f7951da9aead58e5bb8ad4e2e0fb3cee34eabebb2ebb5fe69df72804fd76b6c732b960e77fcba83e4b53aca668b8bdf34325472cd679df39c231ce86a4c3c51f211c6cbaa31cfa5626393b17bef712678277deeb2bc9fb64c5cdb4e8cf2849895285de6dd4e01eb)
(br 119
(br 171
(pk 8 24 0xaf07a4ee63084e6510c1adb1cc86cf7badbc8accd158f4b271ebe0e52edc233b8e77679f985d84e78cadb39967355f2bcf4cdf29a30fac7cd9f625938ae521a56392db9cfcaf89bb63dea186a79b4b37b8e4ab41da779e8ed74638f62c75271184e7e0f7946a1a39a32ec17af13976df0cae392497668b58756430be4bb15995ec5439b70b3d58dfc358e51b1fc68eb59babcb3dcc5d8fce4bb9c96fadcc551a5b2b3359e6d5b8bb8e435325ff62b186e70edfa4345d15d88fe9e1356673251753ba2f9ccd2bd74877becf1cf8e6689a62517e9560692c6cd627346c35177166bf9c38efdcb7221f)
(br 93
(pk 5 13 0x7bbc94a1f3c9167a36ddab049fcf39301f0e66cc71fdb8ca3f9e96f4f2cbca1117)
(br 183
(pk 9 24 0x3d390ad7f2b0ae65bad8c89c0fa181acf3710d6f5e1fcb3df1a6d6b2e4ec639ec5a9e7ed7c67c363467bbd1c86fbeeb398c4861d9d58b5a561d96f8b86ec33a9747fd21b937bb8fee92eba89c86df0ded4e60f65dff9a6689614728b76b562775225795f9ac9ac1d4746d869b66cdfd9a4abdf21a8a8d93b4be25d2c9b1a8ff0b61335d6d4ccf195d6270788d614741a02e6a6ccdaf83d9e23fd06d57cdfebf7a0692e392af5625d5e2e2297425cd8e54aaf0bac259b7d0d6d334fd16231f15372b3fd968555e0689cd25178e8b585f3399157e88de6915328fcbbee16d0d9b5a85c86eb31c7e5d1181fe961de79fa4af719456610b67e3707b359e171268665c1a36acdee39474cf19af974567a167be9b5a2316ad96eb37ec224cf496ff2c2c72c214a781b7cf359eeb5d1296c23d7bd46c9d92e17759fc9dc331b7cfdc3f2779a8bb636edc45ff74d189)
(pk 7 22 0x905ea627a2cda0495cd9a42b732ac1f16f3dab51efb2605326e458d59925c624595ad689dd273476eddf05f26fa2ebc67c5fb83719a79cd76dd4764b9b5d2cd05259642e7f08d37b7a70ad6edf67a3a120a322cedb2efd3d0cf7e956da3d5285dc33c9f9d26dea7cd6c58bb5532f65bea76d2d851cdbb56277291))))
(pk 8 23 0x4e32f9ccf8dd9e7a51d5112e992191bfd259d6e63a68e2c3d3f386b646d342f87ee396c7e59cfa54b722e7718bcabb6268ff948bf2276734eee5aa3f17b26e3511b955f345b56adfd6453df2c2ff967a1fb1db120f965fe3fa9dce4badc5dc445e179fb8d1d7e8dc9a5de5d3ccf2dbcaa92a5e659892c1e65ceccbaf26a7734584cfb9e2c373f0de4507a75d2b6cd53caccf9461fed)))))
(br 165
(br 175
(pk 9 28 0x125b04ce93591d36df11772dfd737cf43d5d2e50c23550f3988e8baf9ae5b3237eacec6d1b77d1aa52fe9d96df3cb147d7c665ae7346bc59599a2b3738c56530e6e2db25def9f4ec1e71aa5fdad107d72a31b5456174c39be1ce6c3c49207f2ba4456e4ed6acfa4b89c7f6295153f9c93275ab30fece788e26203f8d1f251abc98cacd3b78da87f75407b1e76054e185947dc6231b894bc4d97ae7dc2fe9db6ad66f8fee3a542a668fed59f66dd112bdff4374bc6f43b71477fb47c1e8546573198e0b193fd6698e0bb95adee4b90aae4fe2cbfa055c3f14c9f44b31cd88df2dd1f1fda3b1eac4977191cd71cf8879586e8b4ee1b96dee27901d9a5f373555c823eb139a5368d1208cbd349b813276a328f46acbf3437ea75552b4ec3dcb0f82326cd96b1fd991b9ca8e0fe678c47715ac6ee38703c4d63b5d6c4d1391f2c0f6eb8d47dab76c6824cb9783dc55fb10cb5c1ed589d62457248238d867eca37a4e95a9ae5b58a04531b8926a1c124e43a3bf42c09c4918ddd4125e1f15d1b38e2e1b38ce33eb8ce6f46718ec2deefe8f49b2de68b66508d3b1b83c7ae62ded82f471387c47125d0dc5f5fe1)
(br 182
(pk 9 23 0x36d408cf0e6e874f3c20f03b3b328ce24ccbe975ac5be66c750f721dffb4464758818cec73b7866ce1769fb0eb62c5bf36dd70a1c77f5b25d6b2b02d4f66b740f5baa337f47edcb386e563f7588d924df0b2cb6b01ba90fc25515ad6b6638e4c232206a8d703ed79074f73773e4b55799dba46e1fe6955c35f03d3b2dd88cd3f01a771d3358e5c8dfaceba7b2f6cbb589561676bb9739cd47cb595a9e33c42c5fb5532768cba4720d0e6cfab40b6ce48b8977e91d3b15b6c2e73099b0cfbfe4659c8aa2c935ca9ee2ed6daedfa2baee2ad7727658fc5cf68e47f1f8cb9d5734cd4ec7967235587117d4ab9adf1bb6c96cf956763f65963d6552773ee9baabee6acc9d55d85e56811bbddce4b67d0eb64d8672ff233f52389a4e33adaa836db093ccec97c21f)
(br 189
(pk 9 27 0x3aa1d3b1922b2cfd21c668d54fa05878ca52cd85de076e2ce73f5867269748d164b07db6e2eaedb905be15cb89f59c7d8b14c4be5baf89211a2c532596c8ecb75059d10fafe7543b87ee5848b6757ce52f2fe65a68a76b9d81ae2ed725fa9ddbe43719b4b64711f0bb7416cb7bb940c9d9d67a9321d728b658cb7cf745b2ca432aca3255816f723d187d231eba8bb87d3676d2b8b387922b3956472d8a4bd3b14c9aafb2cba23c5f124aa2691ee50ced75b1cea93097670babe9dafb24c96472ef087423aa3675501a2dfa07e949ded972df2925893ea472300d4a2e2df17b89375e153ec47da5e1c99753b459f5b6a794bc5e4b5f65f1565dc7b24b23064d8b26e1a959248a8bc16378bba9e0fd51c7f43a4ec1f8de89db38a6eb24c47da5ac1f07afe2c54bbe74978bb83a49bb5c33b9a4fd3d3845e347212eb6769bae151fdf1489e4d64d15b03e643958bb789c7aa2cb5be91b54fb2afd1b38bc6494c932e4e5672d934e95fc29ea03cbc153889b7286268e71a932381c084f3dd63c2c9b6cf28658eb8ce06cb4596c33c3f5376dfc67270bd2dd652873a56726e35c56b3279299f5ce4724d4f37)
(br 217
(br 105
(pk 7 20 0x6467e17bf0bad744da8d735944439f5b3e0f790deb5d89d6cfbe65b0b03f9a78aeb66bab3e2f9e7f45123eb8e1676b96e8c0b0bd3d1605d9ca60913ad59f793bfa9e224d2386a3d3685d76fd2dbc5e22771787cf1c2377361fed8b34652f101ff14acddd787)
(br 186
(pk 0 0 0x0)
(br 112
(pk 7 21 0x1b2ed701fc5361c1f46c1b6d9b4122c61fc9f806640759d7649a35e49a4e5d36dccdbcd19cb3f711c4ebb66b6e6c6ff694c6bd18e7bf1623b8aec8770a6b56716d21aa8862e2efb838ece3113db74a4e45f24566f88a4cdff21c7273224fab36e41f82c9bb18711ee4ea522b3adac3f4eb48e7ee72993dca675f39f)
(br 180
(pk 5 18 0x7b2b922a3892ce730187ec4ebb59953cdabb76864f42efd2325c9d07bc8fc461c5b2b)
(pk 9 34 0x752c7845dca3e6d76bc52691dba4b947ab075d6e41714d85162e6c69e5cb7ea955262cb7c521602a291a8679b0181d8b16f6dd41f51fb9721adaccd30cfd25f59b95dfa2722ad7369561bcd711d67468ed9a034ea2cfeb5079bfd6195cc307c65c206bc50de636ae94a58e8594b360c5723d0dee176b26f231fe6a32d80d9f07a749a7f1f88e5c94eb863973f5db4f3ac5a5ce101a4c272dbaf6c175c973baaa22dfbb0ab278b616fd115c9993e8bc8ab32eb5524d768b6eb7d6407c5b9dc521ade385a9ecb98eed0790d362deb8ab05ce8cffacfb6c0beb197db07dbe065183e6486b6fb6d3a65faee403bb24c2783e7e8bb581f66ae85b07c2c65be8764770fc605d9cb581a2cac02de2f43b670b6cfe29e5343e5d5ac61c59b637b3e9d3f43c11674389c67df67dc24d35cfc0fad8262c598bd19b619a31fa2cb66acc36da363243b2fc988d8deeb6cae7ea2cb30de80ec8d3662cc5ce66fe0de732d9741ef251dac2e3b88ec73175543b0fb8d6b4e83cda3fb71510ec99c5466d68760b7b1c8ec37ad67323bf14476c36b8341e6d0b0598f8afe87c45d165d9d760d8fec165590a8de51ed9fc598fe4d6e16adaee33981a6d8e88db3a6ca2499cd55c28ec4e5d26b3e0fcdb123)))))
(br 186
(pk 0 0 0x0)
(br 212
(pk 7 23 0x5e36d7dee5fc2f8dfe1f84bdce7d24dff6bb159b82fcd232be22a5ef70be37f329c54f761835acc37b2486d176fa1546bf7a649f5d6f68da439eefd339778dac5924b74618676e6ced5f1bba493724b6df1786f745621617d3c0ff9ae1439a53bfd40bdd166196dd12771d966ed75a1f1663743b6ac5333a05d2df2db84b92f7594f232e52617f4456eb43a43f119)
(br 167
(pk 3 3 0x66743bad)
(br 178
(pk 6 19 0xdccaa302a2b28ca516734db8f862a1f377b5ab6f8533d902aab4a06f2efd137da598579bff6b19d96c5e5587645d3c7f)
(pk 9 32 0xa566790fc2e1ccb6d92d17721ff18160605a1b349339b7c1770a1c97bb08c1f01bb46701c394bb6e2cd558b2dac6e59bca2d6114ca2673eb9d9a1739959726d297890f543516f8cb58590abe973ce0a5c21362b59fed55c67d16ba53e9926dd58e490e6ecba52c9927d3fb9ca555512ac8701f87b19d9623261ee452f277cc65cb8dce3feb11bb17153c16439bad6bf86e53b2887a5585021b88dbe7e51adb56558a75dc716e84736db02aaf9cd4f0bf620be90b7650ba05720b82f0f62cb2c7ace9df1b817c2299ec829a3eb96f88c32be90ec3e632adb63f99f3771bb42ee70ca179a1fdc90fe160543a36cdb0e64d6539a8f91b349d9fc29df2d66da79db026faf64b970a3406057a52ee88ab25ba55f26c3a76a36dad5ab258a6e90fa2d969d079c5624e46c5f2be2f7123a2cb26d2adab13c09d54ae3079f4fcb1f233ad9625cc096246f2e771e69be1d07f23a78e66ded3a4f4a32950eb93f87f8101858b9670fdb52e2953b872d8fa9712fab79b58f243a390e9a5b13ba8491abe37cfe6d66b8137c5f2bfc497c228dd5c30e7d79739b9100645c293fd)))))))))
(br 163
(br 175
(pk 8 30 0x12ff8b14c8e7bd46987da511cfaba56a31d6ce2464ef3443ced166116f265d22cca09011ef47b2298785b014591c9d18bfcdd0e7a008df6dc27251629d50b91622b0e01af8650a754b16fafdba8b6685cdd9c67195ceaaea9d2d978375b1ca36433fdac269552361db62319057249325c2e5170b349df539c048bb52a8dd9c299787c1c5db47c8ab26ffbf73944dc9724c58f2ad86e025af842e45d57493bb88bc932db851617550f8a61bb39ff655b599cff9b71ac4e46719c3fd41be7dee676f99a3)
(br 182
(pk 8 20 0xe5186e41a1bf89c4cadd178a76b0b7c4656686b6effb6d6c2ef7790199d16031bce6af99d164be86b0d0ef248afd59b3773e3356ce45bbf06fe10fec5f3693b0099c65369b7be4df3c7473b68db47d0d37e3aaee71ff0df34148ead88e77f670cfc54486f9389c7fde56567c145ecd4748ce89b5ff6ffbf0ceff47474efea5594e4a3e59aca17dd28fb7f87b4cd7500d9f14cefee67380c056a756d9f837cfb9c2eb9470de2c2d019c4047e0be4eacf8fd6c7367c238b1bee93be122c791f96eaef80c970bb346523b387e720d985d76eacfb6eab9c7240e4c965e1f)
(br 190
(pk 0 0 0x0)
(br 217
(br 119
(pk 7 17 0xf2168ca33965ce23535c737e23bbfc25182b69471638a4c8ba318b342e675b0c96fa22c81f3936a6d0e436682d84db1dfdb5ccdd1921b3415c90b9b46d0503b90dc230300ce4a2768a3c564e61c96546676d05668785901813bee3e48c7233ee8ca1b87cb921c5d3c6d53c5b5183b6a73477dc12398188a83e17718b53cbb4366d5)
(pk 9 30 0xf24630c1f67c7b36b0b90ce7c42464e3aca79217fb9243e2736ad9af996dd117b385a678b0290dc249a2c03a796f7cdf238790ce61ac932779f277da2de267ddb161ef933e4991d933eb5c7bfe078ee76c759a3887d3dbb0d00cca791eedabe192dd1811c4b7cb6457957f3e06a3870cafde4a63891972cf96dc3be320a67dcd0eaf8bc3a4354f07d9a876dd51177fee392776fb5cbf1be2fdad1b0b98e125fc5bfc0bf7f61338c82d18ed1ea38158e9464ee34c58e4141ccef0e32bdf80cce1f3b48b0f87718414870f1ed66cce464533382d183a9dc69166687d7f0350bb7d0e72c3398f21f31d1d0916b5c8a49ad53aaf83dd69e7928ca68739a76e1db175466d14d0e8d91d7e0f90f9f7f9f44359c334a6d23b3ebf5d98c06438502989be876b0130d0fa79fea35b0b88e0a5fc1f16a8ca316c68c48619a79cca323f20914cceafa9e0f9c9d45a126d239ccb5a7c5f137))
(br 119
(pk 9 24 0x76afc490dab529c70d554e607c390d8be21bc0a9c20a1f3881f8b5b36c5de2ff2cafd0a86f07edc4396d6e5bafeed74611aa86fe8845d3c8e3a1eac27d745c93c549ac1497325fa95542e8b07cb5d18cf38b32ddc4b7a55defb92872956c8ed9ab592ef2aaab22a2d629eb36e81e28b23a2e2c34fe76692f0d0e7c53595784872d8ddaf4607d46e52fecb6e1795acce81054a983f7e5f9ffcea3296d1af362dcf656d0d66ac25dac30e1480d7f636d3c07eeea9fe2d86cb53d8b28d358c9c8379b1471d512dc6ed580d0e1dc6a036a81b8b26b708cfb8a35b6e8dc73f231744868e9358236732e486de2dd873ce696b22a5b1186a5592e673bfb842843e2731481507c159a9b76df8c6033c99c2ecd7477d1d050f1fe720f0e77c8aa3b75a855d15c8c872cf610c8f4daf150e3288739b696dba061e90cb6329fe14e61e8ee5afb77c37bf2fe2c0aa6d1d66c34a32fc3eadecdf70616d1b66c720540d5fbdc03ff2ffc9b71d1cc864b1cb743e329e62e9e0fe1c26b874b6d956438a3c61a1ba97c9432d6f150db0e7d0f61adfb09c41f5b03e727485e2ca3793a62cb5bc8f6fc430f8fc394b43ddd5ffb)
(pk 7 16 0x868187c8e439ff381faa7fa4c531b449d5ea090f3ad19ee73935aca320f36c39b9722e049b97493f22183e11e7cba4b19462ea4739dce2ca3e10a6ce219b6a5718b59b83e8d54196d7c30eb714c43671fe43674381a77f3223c5916db1b909765cc5545d298d76ed3248732b85d7e21db8e6efe86b6f1))))))
(br 105
(pk 0 0 0x0)
(br 155
(br 169
(pk 8 21 0x399461eae43e27a6d9a9d07b6eaa1caa0b36823237e32a6ce18bb177244aa1e70f5c0a979e46d1ad72c83ed5d18d5c5d285d8bb132d62555b5fa8ce40f8e947da023b345d55c82807c30748e9b376fb828d5e18e44d8087bfedda9d1951d3861f813924da8ce401db3dfb451d56d8a6cb439775941faf1c300d2600f283c531fd576cec6683c05c32a9f806868122ebc9df5475da6692d3b70c62edb914d0e2e0195f169d65d3caf2f)
(br 204
(pk 0 0 0x0)
(br 171
(br 196
(pk 8 23 0x6fcd84ecee9469455f1784e7e0d7343f66ceca7b353bd738c7ecdcf9ae8b1dc13a6918b99b11819ae234347ae924d62deca3b6fb34163387b990d4ed9f2fe328a64b1f8bc3f14f354f0f81f66ed81f01a2fa845c30b9643391934ab528fc1e110b7b84625d7920357708f6d62435ab2c4ff7c04cd52bddc329eafa4cd5d796a7e1383acd57d9cff29b3e3a66e2c167566a345a276db3eb51fe8d34ad61d9f86b0fa779e78e32e7e124b67b6c1d7b9389af5d1a11c343b8e4be2b7e6ba75d2b10345d14353b1683c9a1bc6cd9746cd82d5f01d3f6db13c9649b3fc9748fcbc0f17e8c4edfb92590596bb092c7e00917502e1a718248bab6c1f5f93b169303eb12add16ba1508890df4609efcbfb459566d05ad6aeed599b4ff75b)
(br 124
(pk 7 21 0x3fcba9b6ac96b575237bb7d7249b3e9d8b31be9d85f0de3bfece1dfad65cd3831ea3393927ee754ed652db3ec4e4bac3b8b3349df0c5b5d3f0fca65cbdd3bb7c930b52c7e3206110b115bd64df358967fcab2dbdd4652cec7bae9f87e243fe714abf8bea1cbab123d4edd59c45dc81808465e4ec9da4c27458c5ab6722ca601af)
(pk 9 33 0x257dac1d3151fc72afba59a2991578a51434230dfc319bd98d9cdd797f3e83a09f348dd43d8b2e8ba8b30a9cb249886b394cab162026d9d803b64b2bebe45e7c18ac6e40ccd3f06de4ac53bafb5e7b8ccf435fe55b7c5e648cafd61259640d115b06f0e3ee19cc89fd86b285d612ac0d386b33ea9e3ed8a1ab5abd5f6f8584ef8600802b58de5985afc672d4bbcacd57c1e4594dc7cb75e5ac673fb56dfa718e9b30cfadf53fa4af390076f3c1705834db558e49d78614f5631543b869c93939263bf3874f9ee3a505d92035265dc9d84e8b3359c7e7fcec9329d2c9de7f3d3a2ff70b60d3284b08f503b3a75cf88c8b9d8c8bc57978c9f562758765946b5622cf670b34e9d94e36458be3f1ca1a5b09ace077278b7567c5329cbca757ad84d013f04e37836598b3d79d87f224d7c2e8c010fe2cc01274efddd11675e597185cfa17c7233465b2ad0dffb)))
(pk 7 23 0x33c230f87f53add1dd583e0ab958885e2bfed3632b2e1bc0d6712df17217b3d3bfec9ac2416b139006940b11e7ca25299fcfaf1ca29b2d5eea876a50741f4359ccb914eed5be64b67dbf4653c7a62a61b2e731fc1f754eb3e8e9fec96511786a67f723b9d8f75182977e7))))
(br 189
(pk 8 25 0x1adf719ab3fa37a5ecbad57bfc399741f3f85adc1471f71f9b113c8657dc63dea3e6034a6ac07fe6ced77256e6492ea84e222f4eee499e970e05e11d8b3fcd1a059e975c9258c4c95b82a2816af9fe30b882add3bb6f5c4f21aaa94ba5335c943fdeb9aece25319ba726ba199fd54bd65199e45c40d4741f43b353b2e89edb25f09e73e258967af24523bc2750fa05ca25e76e967962ff6790216251787a113fb8919ff4a58e5d3b6706ab1338503)
(pk 8 26 0x128cfc53b17b6cba450e276b84a96cd00fb39187323e2cd43975b6e484f3b25d50bbbae7c19f8cedd4e24b3aaf93ba31c7545eaf8f424a667ce351bab74352eb3e455f2599ff2d758b947b9602de1bc8c67cf40a8dff62c355345d28764354acecd6b296bd71ecadf8603e0670f5ce7ff65d23e2fb211e7c0fa8cbc9651f0f586b8464bbc507efb74155332786e245676db34ba9d24c96afb2e9e4efdce52d6f7177053151d59f775df31ab276195489c5554a066fb8f91ff64401f175aaf2b14b08b86453a417fec01f12e81be59a71389167b388ef7c46c48c49b7d1d0192827aaeb22a95d26188d18085fccedb26b555298a895ff602f707d3a67aebc8bc259f10944ff61ab8dc2727113b7fb389c9367c160acdd753dee2f07df351b8453af)))))))
(br 151
(pk 8 29 0x1ae67d7b889ef376fd4098cba33d8e6f04efc589f868932ad0c2941b38e1ac44ad3956baedcc14293219ff1d7ae6614249eb9919937febb5d6e716fa72abb2ee5839e5e9aec4aed06c0cd7052f62663aec9f28b9c06ea72d78862d2c8f5d7fc960dad5e4937158b4ea89f3b62cac13926ed2289ef992c06ea520da36475aac43d95318cde4baeb73d38064dfd7b6768ac26e70cc67952ac866305408af5c93018caedb6b569974bc4d93bc9152aed1249f4662b1169cb1af087fd530875612979ab8d88a7a67e58652635d9c5e7bea4d25b6d779a04dfe2789c5a691941b4d99ca48a66a6bc8676cdf2b3cbf4655388bc5679c873da2299ccc1ce7e59bbc4068b01)
(pk 9 39 0x193df36c12a2030ad58b54aea057d2689445a713ac27bf2cf6e889e4cb9dfaaf2da54bf5d678c56c862d33f347b2d327d4e24d9bae732fedbaaf39cac0ac9f3fe4a9c4a2d0300f8600ac87ed58e4bb931276269b34ba2d72b862507e6f12e6cce0b7fa0b0533b7b2a75794ac5c32c8acbc3959ca49306c5b3d19e6c292d007a85e622de4c014b2bf75a61f56c143541adc1b6eb26a516b862139a9c020625220b6eb9a0d8b4ba3d2933b880dae5970c9307da69a1157b5c56f60036a32be683269fa5e33b6936e64b31ad60d99eba02de1dd741b0f8249af609e99486729dd0076c0fad44924992fa8949c2d84ecf67296e8176a13f573964930bd014b1280da6e26467162ce51272cafb259aef6e249ca856db71699260f89dc67b1939657cd5035010fc8506498154d99dc6d33d822512919c8406d33db8cb249ff8dc8a33f691dce66059e7b7c624713ac50d2f5ab1fd2abf76a6d9a9f29bb3f5ce9535ea956453cd891c7e33ad8ce4e33ee82a6f6799edd03014cc4e3f635df592a7b3e9863918ac2e36eeb13c81bb5ba2726848ddceea22675d8c8a72c2b8b)))))))))),
(br 112
(br 123
(br 108
(pk 8 23 0x21c961211f46c156f34915c425540ebf8227a0c8ab956f38a22e5ff11e3445a169183cba0b604bf2365a6c121316a390f2a16b2dc704cfc8d34e98d234f798aabae97632ff5c92c7ed304a39c72fbcb09e5a9583689067291114a2f1d2c4ae8e15dd81d9e5db047da4fc69d3ea7e8498a71c7e23edb4c1eea83259a60ecea02b4a28428ecbbc71695709ae957ed26db22382aec7ecb65c8a15cb35259f0409d2502b2bf118a9b12658151d06ef8d3743c5f)
(br 162
(pk 7 17 0x9ae3028246c4c682d360ddf8d2da02da4b40d99ee6e3da67f526c3bce8c32377e4d04b23f7e8b0be5a510d2fff731e58d2e6e28dd33881b46bfd86d32574da391e39e79d5868d0be474eb2f0646eae5c954c4c6870d306d3ea699cd1c2ee644afd12d145ae66cea830f07d87697b88aa4641ee33a1a6fd96e2470df7954e5ea96f16aaee247db)
(br 174
(pk 8 22 0x4122bec845e547042fbde27826fb38e1df631b2d235ee6423cd9372c65c686c4b23f53bce513d30c8e3f555c14251a4769beca0ec5bb613c7ebb26b6cfd968a2a2c8c81184c30f08413ef15a540e46d8af711be92c2faab4c0e1dcc565b6d76d234b0cff4712cb462aba6c1f0631905cabb20f132054be31d8928d120b0cb452b8d68b44c8799ec538d540e35a0f5d8a49e25e8f88d89892d183b18a8e5a263493bdd429e5396ab8d4911bfc4d40b94efcb169fb05b44cb234456efeb0640a9283121f6ef8b18a5a3fa134daa51dccbf54bbc11f7bab955782ed2d7a61ad6931462a0d1d8fedd69664d6d58c212ef5555c4c830f5d)
(pk 8 27 0x144aabf09c154dfecb986069074c8335a0eec54ab7c1b3e8a4161ad72bb38acb8c6fda7ee5fbbea4efa1129b2abb6dfa4b2abbd02257a4a2db64711c5e9ef7bcaa0ecf04c113097726277bf4c8bf82a93f8262f9fa0a4be2d13c8dc3b6c2797f5264b6dfb1ab246bbc462d38a9d526848723545dea9555db2e54fd0cc1f73bd05fa4d5baa6ae0fb6c977de1fea5b64d54d6e1b5fa3368d2542e7c45bfaa7bd428d30deef1d6e8262952c70be8d8955765dfadb09b4873121ad7ed36daa81d765f8e2a757e6397a6790b2edf388555db5527171c73cb12ba3bf7bce27f52497da77934c338e7bf43bbaa745a6976a0ce61e9b))))
(br 113
(br 108
(pk 8 25 0xd2cba9c9679968ff8dfd7646963e2b5ae0aae69f782ccbb1d2e475f6f2349692c6caaf689a64ee512cc8ab3f8ac5a2d2adecbff9df6b3dd8e0b63091a48e3226e08fdcaff5ad6ee3038a4577e6c9e706238b35d71434c1db2fd07491449ab97e8c74b30c8e71442cbf11fe0a2b82223241ef55cf334a6db71a09ee4ab1fb8c16e22b1955e544d0866d1af1db6ab849069b95389923906ba7e9377ec533)
(br 162
(pk 9 26 0xead2e25bb774d46cf0be3e2ac331b89580e7e3763d0d19f533c8f9379a66baae89c6903625066d65c83a33966ca49b4d64daa4690b737e1a41b36958fd5778ecdf222c6669712574126dfa0c7eb448eff3ccd81772d33949d578d3ca7430f55a24717ec69d65c161bd2b8d3da230e2dd8cc8d2e6ea8ba3465f1853b227438c8cd421dcb32391ee64d05a75c447b98cc9a474189c64c7cb31874ca97195134c663e294b791d3b28f4e87f2acdb0627e558623f4e09048f695df7028b56222df19f0ec6052921d1d1602da6744b794f50cca952cf1992ba3c8eb15d37c52cb89eff1f992597153a54634ba2dd5b4bf33da7c5be0b5492e95b91a45dd4664a84ba31d49732a51c7ba219f3efde199ef1e1bd9ac4f75a59a6d573ad4a0a848e34a69532a8325778e8ddb)
(br 90
(pk 8 34 0x1c57c73bdfacbf29fb493ec8d6db05986e24d8f1bf8679893de1ada661b2e1dd9e56af6f81d720a335b8898cc38daa6db1082dee628ddef5bae453fa1ab8da4a4f8a199c692b322d9e4d95ba8881c4eb97ec8f21f75721ab3dc659a9c535212b8d5c695d3f5b219728f7f157adcfdb8c52abb7d4e070eea4b68c57ba6cfe479921a8dd32e3e2475b9b572524ae54254d8b38d81a61a926c9b60c12c78c3e2473be6dc60755cd92892a226cdc965f23cc864fe11fbc353366867496d89)
(pk 9 34 0x19734b8e9b0e21791fd4eb77181d0406cd37e8ed42076995bfc245246ccc19f799139c6af1ae5f17e4d0903aae278d31dfed5a84e3e45a217ea75a6358ef332a2e431bf6ade4c68b438d3689de4e193fc6bf4c510bfd3be39de691dc1fd637ea1cd036271a73d0e0731542ab98eda12ba1d6246c1bf2fc5742290299b2e597cb34a97e0ebb227718cc182ba931425860697fee2a4a40d95a1d2a1233315e417da9b1ab0ee4b718d86b4d934a323829f29dffe3ef47e779381b4b0ac672a3bf965bccb93c45f2e99c5363472a8e34c73ea37e39dee293628abc66fd41034462cf4df78773bf4c3341a6b49de77c6c965acd02d2bd319ae8ba8d9468771aa6830be7144e7d2cd051d0db8884699b05b3da7ee46c4e5d475e3bb46ee246c362167b35f65a7d451419fa46d1b8c37ad12cd5314dc5539767bc73ff4d9a5d5b8cc1664bf23789a452071905aae6af3c27a36182909e13f7755e2c833f05a313bfce2b97d048d61877b1b3677990d347d41675472eb3448c6825d718fc9adab2687716bdc8267cc7b6c47fe81ab1678ade2bad06c4a6d7bafcc30c3de8262bb5a749))))
(br 117
(br 174
(pk 9 27 0xf357883ff20d45d44bba9187e1fa5ca63dca6afb72c2efb7f2dea9d7926eeb7753f6b45022369d19ca11f3f3700e7e372d1c37f8dd6141d79fb093978d46633ea3998e776277909e125791abec1c6eef50234968ef48cbf471deb8e01dde91ffc213f17f1bca31574377fafb11bcaec8e3b255236ddefd52ff29c9e5fe9bcc075bd11f3f6e192ebb3776911a043538e4701d5fff6570857db946e3cdc726d8a1d9f717597ea1b9c74d92eabbbd7d97d9fbfde44ceb536e67191d0670d04d27fbef01ea826c50de8c9b0de8ff7a778fbbb612a8c5ca49223d5c7e20f952e661cb067ec4ffb281147cae39cb363141d88165f7713cdc817320ffca3231fb1ba391b51df67108dccb4098b49fe4697fae94caccf059ca0ae6b504c63301fc7bf26c5328bfc5a816fafbd78fde7fdb9fbfbd39466fda8dc6333cdfa0b31a9dbe83bbf38e73288b5f65de4927fb95647bb94c6d357848844ce6efea4181c5aef09729f95f68807afbec298fd02f716a9f9254911d5475ee488aae55b7dc6633ebdc9c6499e4f83d529)
(pk 8 28 0xbf159c710addc6df0395e2d290ae7659719fa60da859731ce772791319a8dfa253655720e78cc46d31154dba633e946d9075d846b499bfd97115d88cdbdee31df5e2ab49588dcc693112ecf6fa36e407235bbd5c7ff21984fdc73a92349cab8a64f885ee275a2f25177cec8e7d7897e1f89ac456253655765dfaa309795db1413d52afc4d3bf19a8c101db4b7dcd525dd5c25335f89d46fdef1ca57e4f20e2e9ffb5365b827ea0b13cc7dbeb731d54d88e127927afb3997473f1dd5c4ac372d3a989a62d159c72ac73310577671c97df7f91cea4f72399ff72273ec23cd9987df246efc523ec69331fd621f85a08fb76631388839e446aef3))
(br 175
(pk 4 9 0x9f7c6aec132a9d79349ccf6e5)
(br 90
(pk 6 26 0xdfef33757e8c91b72b77dc47297f857063e93814944622a5e3d7671b73bc1a3fb8c17ea9b57277ae94cf3204486647a4ad1)
(br 109
(br 159
(pk 8 29 0x23af74356b1312f493ea856b38f7bad12a1a52566268d38d58f1564b7a8f9092e83129342aa8a683744970a7bab58950d7282bbc5ae3130b3bc2afbe8dab1696612a4ac8970492971346bfd2c7d410736ea620f7aa6b58950d7b8b44749716637a5f69851a38d1efe5a5244216a8ad64b1ac212302b1f7e1b81db26adee5f838b58a0dd4914d55caea17c23f8d1ab7a9246efc4ad21c7e25a9d13ed08fa38d6d9fc074180e5a08fb8e6e0b41c9b3adb3760aabcc3be3625c190aed88c4b9698a38e256f1e475c4c91e37aa02e3d060e6c91b6da0ede3b4d1a9d118fe1ddde62c1fd2368f50bb425c1e5eae3944ca48969b2e27afc51ff419149a4b36d2e28f1865c60e5a24603968d929bd862c192c83075d)
(br 110
(pk 7 29 0xddc5a12779951a1e8c7d884532f5feb7413bcbd3cc2aa92cc7dc7c465de64b46fb49a0c8a6bf135525f50b4a48717c1361837136c82d130ac52a131f3f64b12210cc1838d9fd1a6a405e2a94114d5c4e69bbd0eed5d10664fe23)
(br 102
(pk 5 18 0xcba9e6abb49d52ddf06f1d9743a688b7fea2992c2417fc75154bfc46275a28d)
(br 98
(pk 5 16 0x198f65ddabf3e8ad0645169350eb75d92c445332e36f92e0abf2681c5a4515f1)
(br 166
(pk 8 32 0x4d2292edb3f6e5298dd7695111fc697b395e69a24bf76f8571589c3b2074ab2efd50aca46f4c7f6d8f37b01db4f7ade7bf123e5f9efc977c641aedd42bf24f3dd7eef22b959715d89275798d1065a6d11e60c56e556f83b1edd6a8961489e79aae4ae3fa540ebf6ad549a3f656e51352c69122765e0dc5689862f9067f937a91b2dfc458a0a32316848df10ee79b8cb2fab7bc7132a90bc92e12c6e268d9e68365cac61bd799ef4c10bdc1d8f768a883d88f99e2aae30ae09948122fc184f9765309052882d7e15d85c4215db8c744e3c5adee0ec7fa4871c1d7e9a235665cb6892e2b795949a5a418e5b44965147915e3997913cf1caddeff8d)
(pk 8 28 0x324b6d9fb0d211f4b1b9b2a98720db6c514d7634bddd11fcc53277a0d1f572ae1936c5256874a8dd575dc79b26290851258a7eeabbbcc51fd7fe38d2fdf57183176c25623ce0fa9c55ac830989e9dce281edc0d11ad4b7befe29ac496d9d5079c198bd4427bede9814ddf1b31c4f6db8dca26aa7ee344ea96516fafda6f771aabbd0e7523e0a25b140e1e627ca27b498e8d15adec324b1bbc75d81c4e14908e39172adfcfd8d2f6a9cb895331a32e79aec4aa971eae315964c738ab589db68d83b236831e6099e672caaeca3ab1e7ec4a6caa6fdc63231413fd1fcc3f71a5ed1a2f87b32ab7d864d9a497e4d2d79))))))
(pk 9 37 0xa20514c9050ce92510344a4c688979a2613cb46699ff293076536d848537b7282f938533d9fd766791ed3815089c7f7f83c1b3d9de30c2b38ffe2b679447d4b8323a610af946e41c08984a13ef32e1b20dc58f1fcda7b102568f20e5c7fab9ca41842e3ee47f79c5369ecef55cccac779586c8f4d58dbf91b51f8e3de98568f51b8878d3f1d74f728c9655ac5daa92964d02bb31938647f5fa36a3b92980de3dcaab94c4d544f418485381138fe3169ed88125cc7cfabb6df2e69c48fa8716056246ffde604d36531fcfd9a57d92d04ef4513b94f61283b7fb6d7679c6810db9971083fa906f74555cef9b32fcb1e15bd8fa0e5be4cfb27bbb1894e4e0a3a89c3815e646cb416c79ed574a892697572e34739409b7787108b11371ce2a777f82665ca4519aa557139b8a3135bb2e32aaa931f1223cd9359a5d71a0c46d31fe742b7fa7758b6dbba1d1aa7114644f95555db94477998fcad1)))))))
(br 105
(br 139
(pk 8 33 0x7b01c56618fb388b6fd3536bdc7ecbb6cc6496f20d9691b0277a40dbf9ef1b01c8f9032ab56d89cbd570818d16bdf8bc8c3de0be045ab7a23eb755d9eb2bbc8982ff77901d141e8e2397e1b5a9ca26721685f977ba3234efd30be8d8362d5a91e084805aae2fa3090364aee541214ee7163c7f1578f365529a8fe2f697fad4099b2ef619efedb63ec3b277a2f11c3630a0f10bf4cdb7b07f5377047da5ede63d045ddc6140abc1e2346d374627178955251e5c327f1c8e21d911a36a754b95f3348ff4757413ce7410b773be6df35affab6663aec968165c798789c4f47a341b69b6c46712388d89f509e5e46954bcc29b0bf4c4e124828904e768ce2ef4db6d3507b4d1a393d5b17ef6f2815513a545e139a7573)
(br 159
(br 121
(pk 9 29 0x98df13e92a29b168d56e0d92de463176c029f63c6a393cd4f715bbdd5dc261f7ae28abbba92734ee5e314e551554d5de21388d63989a9ead98bc65c8c9a97b8be38516902682f7ddd652f6d1fadd5777bad2313d6a3d16a6c8f639a47b91af430a92da11aad3506c071cc8d365e27eb67165244257a8ff88f18a73e54d4245e47d47f9b6928d7b97a79bf5c4616d836bf1791f3bd49288f7e617d91b6dee7fb83b1c85ef289e1a8467aa21e899b5f3135399183c27a96f4f1e391a6cbc47e548d2f46b4da2548db6fbf81ce38925a344a4dfa6c49269228c51317bfc47dd5ec29fde6126b491782133cadb36dec4d9791e6875133f5aa54c62306cea24d903a6d575798e558f310847e3d5fde3bf81d36b73656a0dbecabcf3bf04c152be3401da51af377a3c1f350d264bc8f056fbe60757bdc729b1f815099eef336435a6b542146b6d7641e41d9182915ee8c230bfdcb29e8e2d512bdba2cf79a88f847c5a1e508eae3a6bef4627dcaea245d92f46b2e594d4a2f988fafd57314da0d9cd1613fe7ee6b1f)
(br 117
(pk 8 25 0xd36f8e4d3bf0de9b1cd367a9d1e746cb95e03d247a79bdd365e208ad5e0e6fbebbc2b38ae615b642791f1307ecac4cf34dd5c01edfd921364dbaef7b9f87e1793d0c325be62df04b73f6e9352b31f26ae67d3183bdd0d32fbc7311cd87e8638affabf8e5a9fb527921ee277e6ef17e82d8a38947eae7144dfe09fb9e639b95bba0a6aaf0de8da074c7f5f90c6282d46fd3cd3553adc6131abc7a812f53fa96f5cdfe23dbf0ce54fbf7a63ec99ca4f6ee7ecdd55ea149dd05a847f55e1be8dde54d65b88f5e23f70ac924aa1346128e5fec0b7bd8438fe98f446a3e1a0956aa7fb7ef79be57aa6e2ef14df7f31f4fac27fb4d47f2ac0e7d77f0b42b6288f945fe433f0e2b7739919ef4663b4d1a552d778491c47a49ca714363d394c55bcd88f8e6a9bbffd9251a93c911dca23638f)
(br 113
(pk 8 21 0x1a6479baf7d3096e83647e68d2f659e192c8f8d33a5bd56cfe6e531ffa5456cc26dfd42da1aacae495fba559b2ef192c9f4924f709e525a344e5f993c3960eebca217d4f3d3746d0f74d3b6ee577f505bd6965dde9dd1cfdb16f28b95bee3e1253d373bfe4d62d5946428241253cf5efcaad99cdb6a4843a6b54e9eef9ff871d6fe7ed6f60ed451a23744922171e53ccc6f75bd17c23549e553cf5a6b70a36f4fa91e0a8e09fc3a32b)
(pk 9 30 0x3776db2f6f424077157d82671692ab8b41343084862f8f447f787148536f303aae0980f8f6db4d351cb34ae9226bee25d263a5315b3a30be6d538d9aa38bc417cf68f8d2bf7ba9203990566a6c6b1545f047c692ab8e2568ef791e14479fc1d916341903fce9e47ab66e60f44db63a848ad1aabafb46889be60fa311b141d68da755eed3c4fa2d31895532cbb4fd83c1b21a6cc538e79a9e0aa77b958f48a5e135192b89e0f0345624a771ad2588d1a2ea2f28f6cabca9f8b59a431ea048a9b7b1c52c88af68e1912c29ee6dd248b6e1fafec3fc9afcfd8db3f27d028d7b019a33ff72583f77026b5258b4a2b7a0a7fde5bd36a18249e08547e92693cce68d4ee127b13f4d54c60d91f0ac4ee6555ba2b3f3698acd1fbfbf92ca7470531ff879bdcfdfa22bda6ce2a55de0f1e9b2ff0fe0a9f3a2376da63d07a9e131ad46892cda237cd3bcaaf))))
(br 163
(br 125
(pk 7 23 0xabf5e3ee17d3adf7ce8c7acbb6c611366a6d05a60f658d2137f82755974db35a6cb16bcc1327946aa831a7fb99b65e13c27c72d28f131e96572d09eef53a2321a688d39738da9bbcd9de3d730b486bec61589785ab8ad2f31c70076aaeab7bfe1789e3b27cd02ff1e98e9ddeedf4daedfb8b)
(br 117
(pk 9 27 0xe253c1307399b259753153e0ecbab744fff99fe4ff9d906c862f0360ec9c75d9654e13c4fd9cd1c1d97909233bede83b26ee26cb9a5caf34627c867f1e791ead4e66d6790c9e7504d6a1ecd95ffe9f13fe4d20db2e4693fe62d1decf9b1e68c5eaaa488c2fea7ec4dd84b47b1e67b15de8519a7dde54f728fa5e9f3cbdc5eef4353c93cf25a9d5579855a311e7aa59ad3bbaa764b25490e1aa48365b74c5edd1cabc4a4711aa5cc0e67cd4038934a3536abe3826c555c3ee9a754ea3554d537dec333c09d19e557774ec9c7026727afa13f4cfd85a7e1b5f4466377b77a87e8612d99e5f45adf3247e350c64f17aae3fb287eea3d5577a7cd3377731184c860da8d36fbf9c77913c49d7fca667837a6b7f06e3c4fddc1334f9096cf01db2e5ac15a334e04d34726d6572d52438e3bac49f795191cbca3b54e91e460d4f42789faf06c5e9dff1e73dca5dc1abbeca7fbf613d0c23519f8251ea49bb89fe47add53d3526b548f1c7e1d793b42099299e475bc10927fc1c34d1bfc7aa153d6a23ea7551b3d6af2477fa9239374467ac5bf)
(pk 9 35 0xf36db4ca4f11e946c6698f4f306aa39aaa4bc1913fef467e38a17b1a7ea26dc12928e468918a87e5fd4e2518fca3f30431fd4a4b8a6c9d5e609ab81b4711e8f95762866c4eac61463d04869b3cdda629c775728f562f72f1317a42d328acafce39c578e2f55634140e83b4da9238ac638a8e5a9c528eb6647416df0c8279a3cc65e1f8d651b147ad20fe92ab8a245e19c7588b2bd292c612ea473172e478bc72db4d4c53e929f318da65ecd38eb29b2393148ee509a10465e82abbcbbc8e6d769e6ea21fcc3c334f04c28b8a4b1ea6d1a251794d4295238492e389e7562a0bd88dad472f2a79eca2645f6532798d47ffce23d792af535dbb555ee2f02df86b38aa1129b2ff04c177aa54f9d05bd1a8ccd4bc8e12e65f96a9d5e07381da3448e0ba630fba09fb78ef2ef0be13efd9a12cb8e7490439a12cb9cc7addda61e947ad3c3d1091e7472848b4e285f30de647edad5e5df46519cbf3239dfa6db1ec68c609ff388b49edb7bcb)))
(br 89
(pk 0 0 0x0)
(br 110
(pk 7 37 0x2dffde6b131c151a2455f64b4089c7f118f5537efbb2ea966aae9b3fc15c7bcc60721b95e451bfd04615a92fa846faad88d7db2e23e247fade4d02079ad8c2fd7113ea63a5597411e90b7c86e181dca274db345b0abb38b547994c5b2f3be924dbbf2c132d1ee275e55d96e513afd76f68b)
(br 167
(br 121
(pk 8 28 0xaa524f66689836cf1ef6d6a8d11c12aca93582fbcce6a920fb861b484cf79aa8e374335474fd98dfa4d9c74f82cdb63e6dad91a07a316c791b4d6717b89461d5069ba7d9ee591d93f54246c4f34aa1432ec7cbdf7798149f4d54607a999a697b54978f63dd24491e0a2d3d01b57142a495f1e2f8b517c5bc4b60bf3b88c7b43085cc83eee8b3fbc25b0db6285bbb0d52fb22196e0ad4bc3b265fbc1e2aaadfe3fb3c425926b58d847d801dbbd4410f2bfdcc30827ca58979cceffb27bb3d619aaae3f918b12307dbce8c4f89956c2249abdce46972885de715fe9dc4e9ab2ef65577bec9ef5)
(pk 8 31 0x65edd356994692737164c2555eea955dde798c99a425e68d6e9a8fe9b31d5703a08f41ec90bdec27c1302642f3ea17e8c5e7ce770f365fdce28498aa958bf53563f6ef3ea1a98ab5aa6253bec5fa9aa9e394ae4ca4ac4c5070c9ea238e8f4457b3ad5c6da8be64507ad447042f0a17969f838ec551f5888cfd0c71a489dab553d8f4b2f99c3eac67509557d95f681168f5e55777a09ec86276698c9e6ee78fd4c54a81c2f8b57d90c4f4138fca04c15ca7b31c1ff5788fd3779f38d2ddcc2469f53d28fc9df059a1eb2f4907bd69e348d22fbd82e58a30bf4dde732c48c4e0fea3d34d46cdaf055b073493daae7988d461fb8f51ab27f8a9e8e90c2f9cd9acf7de2d978f55e6379bb))
(pk 8 23 0x1b3feb6631cb3c245b5abfde604d46bb5b0d2c93eb174c2f5a9396a1b22fbc418da18264611fdb1b2b73d0e4e34643779f87e4af2a0f154d47fffb588e59f175e0f209053eef118847246de64111a86fcef2c4e2bcf3cf9847f6c1e3f72b2eef431e7fe17b67ac2f0f56c4f0ee86a059e5111bbc1f4f0b57990e2db623093afbc7a0f7302f3663b1ca9ecf3988d0d158bfc7a30f5d84277b)))))))
(br 98
(br 144
(pk 9 38 0x394337dbecb7c15b66278c3b7a4d26a31c320ec372f9f31ddfa30e0cb5136d88efcd06fd9f80f020cf8e2109915ecb45f35aaedc686f230d1c10f7f491e9a97d2504629b0f69accbe4bdbd55fe12fb2e3366415cf480fbe2967ad4417b1efa4572860c7a3a6847fe455997d2f86cc87c412f7f42068a5bee3de4d6920acf1ffc8631d159704cfe088aece2222b86b9d3bc9b138ec41131f91e3433efdbeaa22bb5b90cda4b09bd9de7ef32de3f8bf7b1fc52227fa3fb84f4d2d126bbc3c1f9348efd4d916d113d55b69dca2bf098f5ee122d14a0dbef31e292298f2f03114524728a053bd4bb755b275fa3f91d9b3a903303e6ae22540d276f25dd2b51bfbaa0aa4c7c1b794d89eaaf7af1d7bd74cb84c7d072fd0c439d01d86578936f9a80e5a4e989b7bcae87ea25790cfff9f536f3debcf7b703ad8f7af1581ca461b8dc8ba0701d35f1ccc23efbdbd5e72dc8fe77917f95e0e519b8b399de7bcd)
(br 174
(br 104
(pk 7 21 0x7cc829a8851b7e83d36aaea4175198a677a3a6f94252388e778ae25c155e53bc4c4777f11fb72e2e8ea6537de0f0b6afd918f6e19eeadfd55657238d698e0f229cc676882bfc95d35a49dea49de92d36bf1860eccb9cb55fe55a92185373539a365fd62b09)
(br 117
(pk 9 30 0x18f97415c7e5d12abccc4fbfd8360af0444c77e41a70cf26729d69cba3f0954b26becc7cac2b032ac53d4c706dfea7084c53f13e560adf789d64bbff7c29af019d7b7856ff6323888af15adc44c7d48e63836ff822cd74af15b6f7f9f53551e7fb9b78fd35856cbcd8ea66af6dee36eecf31c1b0bcac5adf094db98563d23a7741b773fdb86b0b9225df453092888f91b7959cc06eac98a6832fdf535588947db75786a51bb33dc5935d80c3bb6f51bfd363d790907107a80ea3753df868277f31b744a66038d4eb625b7cc137d833ebaf4da764072d3fd469aa8833ea1328a0a8fafb4df2433c9866256798c076e01dd80ebf2b1f56e007656f9a765762d09539cde4a7546dfe46757085e38acdbe347e437f8c74ae37f6f19abc615384c10490c425b257ea28d487e0610e086b377311580cb70615b6ff23f4fd88a6bd5cc2b19bfdb7cd85120f59f8365898f46732d9633627de37dfa7e814186a2b67a6a475d84abc1b39bfc5f49)
(br 90
(pk 0 0 0x0)
(br 102
(pk 4 13 0x2ae8d19b957e073150764b6faa5fe45eb)
(br 89
(pk 6 18 0xc5dbdde0755c62872356cef3df94b6db13791e5fb7597936530916c3cab96cc518f5a306177c6d25fe03)
(br 116
(pk 8 24 0x11a19a34fd3b88826108f4fc1b57fccb5c398abff98cdc925c0e5bfac9deef5c7b78440e2412610cdde213bd25c3b21230b3c0e19dff5833ef1144b0cdbc42ef4d8c50eeb14f28ef2d109dfbdd5719edec635a6de11633afbc247e5b168eefc72e0fc1ea8967796fefd898f48a187946322bb12cad353beae72988ebade4ae2b5da6a30914c3f1fa83f5ff281c31eb2d91bea14a28a226f1ceb65c48cb985865e36f5925be60d67ae53ae5d7e6df1a8eb8d546b40e552f0ccc5365313b979140e0f1eab7bdc62ef55c1b09a6c43e44b2361483633cbaa55731ddfd69b7cd02223ddc62f7cf2e5326866ef25aec935022784ffb29bdbccb9fa859e3d7983b)
(pk 9 28 0x26a4d4bc32266a21315860a0619ac6819491565e6b49af8a19cd936198764bff403527b41781c74a4e7aae18a6dffde5245e9b061da349cb8b76f00d34077e9d754ebef3f7c73be6ddaab8979e185360ec184c305eb1ad31aaecf77a6e0c21aa8cd9e0d99761f5a07a9d65f69a97dda3974091565726a9c067a26949dbdda2f870642fa167984e2ef411305e0661bf677ef82faa8d55c4f25f9444cb99783b79147d65c662502b7e01ccc427ed9e13584cbf79649700dbb7e77ede23fa38f2827d41432664d7f9fb229972f394a3b6186dd7623c32d10c214e5f864516b7d0e7eb14c7f71fabb5f65e17990d5f7f00f3501defb68e90cc5eb0970ecbaacebdeab9bbe7c18b476ceb6288b776f83c5adbc8aa93d389061e71c120b7f2e45a49f8efdbc8aff6d84dfa5243231cdb88c5b784b56db2f1ebbdee132ec973eadc24133debd67be78528dab9d621bf0bcaca6579bbf78f42f8d5b013b44c722bfcdbcc32287bc74183607cd4619789e310eedba4fcc074ee821dc7ae57f884c706d9e9b778a6278644db7aae12af31f9)))))))
(br 90
(pk 6 21 0xb7fefea8d967b40efd7d903659e2f27113169567bbd760715bc895fab93af116c589e12952dd5419f3a4b6d364d)
(br 108
(br 123
(pk 9 28 0x74dfc15d88b577ba345c4633665f9497fbe5fed98c326d147b2de2cd6f25bfec9c7b5062fcc5633a7888ae92d19b1f88b7c156f418984df4a2ab7a0e3463bbc63bee0ec7bb1b8c764174a39363de9e39b3825fffbdccb92b8ae4dc76abce85ad8eb705768f57ee9a131f9a8fe4d413629662ef3cd5d3a6a22e3e67d5db704a1f7046855714b7d77de317b445208d46b08b04abf4ceae968905e43303b7a0ec7a6de1e5095944629f9d64f147d8bd204ceee94092e8287725c3119a9c5d376228ad1cdfb99511425ba953fe0407e941d9fe2b472afbe23968c574a6c0e9a83c14c935aab93aca4e33a0ae3f9350c82ad60e3fd0b7ce2fd88ee31914ae7ad540962b7d35951c6858f88a471fbfc9709fd223dca76fdb704b45fe3f2fb27fb96891c29eb6de75996faaf789f6de198247bb9d917f2a9abb44ae24d58a0ab9254ac65e391a1ddc4c531f6d89506f726bdae925d09fa6fe072f)
(br 101
(pk 6 20 0x8d5f8b8cab92aec8447f8255e1a25a19bf7e14fdc5ddf70e3fdbc0e8d6783fc1a498a51cd49a47)
(br 121
(pk 8 25 0x25bd8b1d9f6457668299a65f3357e0bde0cfbe928d03a764bf5d0c828676e9d971abcfe19d55db3c57f7bdcba5bb34ccf7629fa642659948328d09999d37ef771038d690d9fb791da0eee477a547f12aabdd766fde38cd6b19097d261884bb9ae3e19bb1776ccf63976b3713561b3e2270453dc89edbd0d0564c65c4451320c1aab3cdbcfd9446243124a6add14848caa8bb06e3debecc57bd085d128bb5e41df1388988e14cc0e1fc8e82c6cf50d5c130cf8e9b2358acb9b79081504e921ff3459cf2fba7218a499f693519838054cd9746df8669af19747d99ab6fe9293720499a382edbd3827c57eef116e4322507bbd9a073317413bf21bc750867d20faf18aabcac1082ba6486ed5fb8eada22de55557da9d06bb2557e5fa1c126a4a071bf935e2f72f)
(pk 8 26 0xb44332791554446112aef9d7b92ebb199dfc339a8139de5027de435d8fe9aa58279e19a696892cff6f148becfe3431dc7c777c13fdd2bb360a82039285746b8addc603cd59e2788462cd31f555c8a5ee62df8bf71820a4aa59146384c1c21f704d0cfd78e1909a544305426d3f2098edb12a0d354af490953571524a666bc71fafb10e75363131f314bc6deffb7a9dd9e9a89e9a24baec624b04fb46fb4d83c9da3314dbeae5f6a4f68bc865254482bb0e47))))
(br 192
(pk 9 26 0xea0db2e29b583bc598a78f1b0be9c7e450713deee4999175e63f350079ea70ae8ea44d4aeec43d1ca87e3eff47a4596b9e1acc6af05ef10b3419b68d5f7daaa45ef726ac526a073f219effa317a85d3f8d3bcb37b90d1afd9526b4621eb0ad2b36519748bef06c4f758840ecd185fa2614627de3180d4ea17eac4da216e9860e62bdca3950c7d8aefeaa9e21f916076697928ef15d350383677819c9a720fdcc7d1b10dd44c3ed8afd7136f0388aec4a3177c1333158280e0672b2e0aa91298f89e2901a18c5fd779f8850e32ee94abf426ea4506d6f689c546c4261e68481b6de454389e9abf4832ff25f7370474836ff2384c588a5d84b2e95ea4130979b7f59d40c1328d87de9b3bf34ef3d46ad826a97eaa8fdd56f442595fa5c4fd83b04c947a1fdd4c7e0ce397768571152cc42055fefd4df7a8e743f77a6b49)
(br 93
(pk 6 13 0xf68fa5b7c696cfda7413b900fcf136f29a0c21c6d247fc4b6474d81a6d41bdd4974a74fecd)
(br 210
(pk 8 34 0x198a0f35675acf78c5fae3315764e2d194755355c8d68268e83b035d2308bcdbfca08ac314bc0cef1ea08bdd2120322f53ac3fa3618c521ae45683b184a3ab80d355aba4a36196c7f6d3c72d91dd6eab91580d056a7cea9c51471ac314de4140d36878758bc4cfcc7797e8c47f4d7df897dbad7412795190cb7dee33be6a1dc71abb1433253bca4abd95cef35a308c5778d6713f8c71efb957fd1c7c8fcab4747dad65b7ebddbe79ef824d60c132f4dc58645edf2181d9e251f6eb1eb6cc776bdc2749059eb3f98b9a410390d0d5512b8c62f2b10d6714425992c7f6054ab1ebfd076b2b8d683c7f7e8bd069b9d)
(br 216
(pk 8 27 0x22c6d7ba8fbcef458cc97cdaf7753d910c0ca7eb0aecb8944bf3a31cd9d5e8c87c4a3b59df1a12f8ad9479e468512bc80c0d7df3a317f506b1133bd179ac06c4cbcdbcba7f175e51aff4d9e7e69d8255cd524518de1e38dacc538dbbf4e186f527e63bf8fb81346bf7bc29c73d6246c1176a44fbdcfe099799e239ac77a0aae3d7bbfd628354b6d9ad2f929f8b927c190cf79fae44c324feac8db72e76f3f4bf8833de6d7b8be9d0eed0ae66ae8a4477468b3159a0f58b3c2baa4abc68bcacef15ae4521fc16683c14139d3c97badfa83df1e4ac65047f41838ef5c8f78929041e2fa48cd648d1f8273a2f4d9c4c82fa35b2bde50edf194daa8fef75e9476214a8d8a2bed6e8857595dcbe0d8881a30a6cdaed5887937042f252d613477fa1ff354995)
(br 222
(pk 7 25 0x138b198a60aeb779df1a06cc5f2a7038c7897433cffbfb50671125b02864b63ecdbdeb5bb5facd659a328c8d62ba46b47dad47f3d104fe7585f472a5b7cc71ab1651d392a7aef9a935cd3bc5e5976b36924138cd59ad9a0acf0f07eba956da8cc5064fc1b3628fe7b28682887de1d92d8c54fc43178fe964597cd4e8b2db3e6bee719d)
(br 228
(pk 9 25 0xa9105766a778bce913238c58b2dbaf1147c4266aeae9a8be3b12ac92a7435de41b5d555fac8bb54d4146687ef55d2defd0951f6882a9aad5a55479ad9a77bac3c4a711fe7451f17ea359acef95178fe2549a98a3f991981d9fc50d2a574b5c112d536638cd5de1f752fd176ae2aaec102754941a14f357ed583097c7fdecb86b14867549f66b04bf58a0fd16331fd6eba62f685e4a820ef351759aa3308a73084a8ca71794f1da089b26128184b973fd160f1fbf67796f78a553504fad077ca2e84d3ec31179eef22aaef24be9d0989e257e85fc45d12cd07a8fc716b9ac1b688e8670d7f8ff1a7a094fc7fa4864e29f43ae452b74146a1adb29ed646e79c6a466758cfb42284dd7bc4f72b6dda415de1883de4a09d243287778a466eacb9b59a5d9a81ea4a752b060cc6aae7a2a4bcc555ff446bca75624681f117a9279827ec59037207438a497c6625d5ac88b14c9faa06f8a8d36db7e8f48b2d9076f41db6d371a6de1ecd1c47a97c7f9d179deeda4a0c5199f3f3)
(br 234
(pk 7 24 0x18aa307d5d36b1549e406da868876aebed6683d46c992c669bef097af7b84bccd4e23668371ba2b14346107a6ab54daf4ef18aef02a2971aca6d5219cd41f4e25ffd36e65f0db54253a629fd493563f2568d167e89bac3fb141ff883ea8b2cbd25069b8d2aecbe6b1f3148cc61a34584a92cd2f)
(pk 9 32 0xf5dfc5eeeaed3bfe661ad41b38a8769a8a2c71155c9a999ca359358333c1d752de67c6bf546e2129b1ec583c7e31a5caec5f91db573417f8e1e235165f49155deab8c79aa349a985e575f31760c6faeed8b3fa17a2f88b56d8bcc37bbb5668d49129f88b9a8ba7f55c0627b35b6591851a9b7e83dc4e5a33e66cc5d83091ea93971493fb34baef5541bdde4ebea3ad4f9e9a8881d469b12bf5c62c5cae81955c4f9f7895493f9d93c777bc8fc0351b148e217511d77bc990f26a628a629239b5eeef757250dda51c3974a3df4d9d60374bad5c30e8dd64df6a0ba975d24fad954942fa488e82a4e6ca8b11ff7aabcbe6e97b9b5d4ef7155c44e2b31655e9cabccbe67e68cf6d1eb6deea396f4d87f05faa48bc4a26003ac9bf493fe2cd69558a8ce3526cd063d6da6d32fb340ca1cd996c4d62f2eab554b35a559a83b4dbf7bd0ec7bd481c6682e931c2516831ea929b66aa9fc1f7043c519b36ade52a823fb341e837ed5c2d80c598b31f1ff8bfd36db04e3afd719caec515fdf52eb6ad1bd66b525065d8d4be31c13e274d49dfe419f7b8fba0d361fdc66f507603ee09fc1424e284cbd97fd519c6ae3d9d))))))))))))
(br 91
(br 210
(br 113
(br 144
(pk 7 19 0x47f4e2c7ae57908fa7449e7e6db2c8f6a3ec606986e989424ccf7ee4d1ee920d63c8f09ea5ba8feee699edc4b76312a0dc9049c0a12ea5bef2d5b677ce82127a0dec66736689c24f9944428318ee69da49efd4db07663dd5dedf4d9e99)
(pk 9 30 0xb91089cc51cad74c78a72ef715d929218fb64b4433f35c8299909f323eb538f789d1ba67148f9b3bd86e6718209b3d73694ecb3dfa82f9ad49ac1f49b2af47bbc15be220715a2cefb9d33f6f212bb2715360b55dd3da474e936bb2a998f833dea75ba6ba669ba4cc9d83468fb05a3d0435797989b364f4fe187df9a5a98f83ecc7f4d6a8377bcde56b058f479f48f312629c566a9239bf0c50d7492d13d23fdc0d0966ed9be5fb8dba6dc64110abcc11ad31f6928bdda63d13569390f6ae7ef79b7e296641cd9e3d2431da2c5321088266d13bc646ae1e09fb18cacc3e96eaaf5e3a4654469b490b6cb2cd3a586bece99b78f2de5a2e94d0846d0cc12d10571c9661816726cf4b4c211acf1f34fd9df363f69b7228afb191090e47c9ce910507d2af27771fc772afb1e89083073b92cfd89c337da6c0e125a232077ba1ab271aa6f304f29deafbf3bcace96c821e93f7c47b3a08f9c32b26b1ca77058a506b581cc622abae6bccf05b706ab227477b34c5c82de6255798a8263efd4d435b6c3bb4afc7f1e79a0d71e71472419ef5))
(br 117
(pk 8 36 0xaf2da0cef43540a92bf38e70ccd1a62b7c44062794554a78ac1ce51215b9ba93773a6e48e603c1a0557478a4a6714e57d97cc55c43d4c52da9f066f83a6cf473e90b92994bf61cca6473f619fd90f69efde93bda2a4da9b78a671b9f2394f5c5d2cf30c6251eb0138317dbd28ffd93f106a488fe9938c37a5bdeb7d9aa63eab965ee628fdf29ca440777aae5313957132d84e28ad98a8e0591cd687ec1c8e131396c773ecf9204f574b757826e307551f95e562936f5d20d3c15adf79b781f7c5302c7e6c975c54f7799853b99d)
(br 121
(pk 8 29 0x1d2131384f4b1fb77095f69b198bdca1784d55df491e647cc8bce3b6f55cc557ba8c5ca63e129b69228192108f8c7e93a7ab6da5ec2fa49d44c2f338306d84fa6de9d29612f6455d9138c5ca9b5f63d978cdfb2de9a457c117b340679b774b7a7653647c69eae37e52433754ee639e6ab98a210922bbc96d31e0d2f6dbdca13b63304ea98fa3d7e63a6e3474bd8bcf44184cf1f3549e97283ded997bafd4f6ee12e5692931a66cec9d51ac3335ca9b41a34cce93d2937da3d4477a9f4930cf372babdd1a6941829ba4ccf7e678e31466f991f188264bcd20f4ae936b65249b3328867d2a99a51a2dea652ea63edb4180c5ef747292527bcc5733bd9af77109418167a9dcc6734da9245138c51a47b5)
(br 137
(pk 6 21 0xcb0e0bdc4ce24205b97e0c7be91e9c538e6c82d99d1e60992df038f7f41ecf4d76f779c7149cd571f33f8f)
(br 159
(pk 6 22 0xa787bbc9606f11fcba6caa6d376bbce39b7853868e72e69c99b26dc92f397f4dbd64133953e75b65175)
(br 104
(pk 5 18 0x38cc3085ecdadd679356f4475b159360f0772b6c5ea7ba92ce68f)
(br 125
(pk 7 24 0x798d9876def356cc07a78a47a4132438a7bc56af0adde8e71147cb2d2e1bcc56aff72fc9c9a159dfc7a936e27f0c9ccea34bedcc3cc4bdcc53a496b1059cc4e13ef47aaecf4d51a3d5d13ca2db)
(pk 9 35 0x1ada1aa3a7fb0ae2dc2c35896a6312eccdbb5fa03f117fb66d92fd1dba1e6178c6e91e1fdf6f5c87186b04ba3d5276f333acf53cc54d4a28f3944e99a485b34793bbe27cfce7de1a4f69dd72e53bd53cba133af99449ae903f92fbaaab864ac6ac5e86bf5c62131de3878c38367ae41160c9f5a87f523dd7883bd245d137928ba536470694b2def2c108409a789f78c4d92fde62fde73626ff426a797867a8969a5faece91e72865e6b54da0c5e17fe826725bda790e47c9b3a4ed244f7528e98b207db1020e0d3b697d2595248a834eebf38c45e9dbce92fb13122884cecae5ca36f8241df9b2ef01e1c6df05deb240a6d4fee5bb8e03959b785164977272cee72afb2589395073b33a4e944f1fa5742e52c2675d26283cba6189e311fa348a3d11606d107741b92a7b7d0e79adeaec9b271cc52f08a451c4b4ea04dd1d28a451d57abd818d9083bf71bdd6a7ec43b7974e39354f559d289384e520511797ba1a328146b7d9e7b399fecef272698aa7a3d3503b6dd557af))))))))
(br 182
(br 174
(pk 6 25 0x32e0fbdc6bed02228720face298ecf06ba491c1b0af6c06cd55107d43d3665b0c0fdbccdf20a67acd196d8bc4c6d97906db3d54c45574d4c37783d9ef27e77a920b4f)
(br 90
(pk 5 11 0x71cb38d259ad028330d361997b34a4b369e7113)
(pk 9 32 0x8ea4a05e4831091dd40cc356f12b98e78f0631408c7e917aa674ab8be2cb631dd3960765d2839df98bf7b55cd66b0f7c5341b0d69e83c364b617edf3a45f967a920d80d974d5b6cb759b79c6af31f316098f956a981a4553b8cc6477133bf3bfb483350cd7fd66dfe59eaa298add4829aaa81c07a981949051b7b40387b97b104cc0998fc1bf5488bbd0e7e2caabbd350de17eee0db2cc87ebd99475535a9365e86bb59e199aaa49def2dbab893b5e20edfd66df160d8aa97cf454dbecb26a05ec5e9d45998ef3349a783332b9ed059e61b2e3f06db6eb1ed5c3df10f691571926b43ac81a2cd2469cd6e32db7c320e1119935b223f9136bccd7543ff98337b629c6fc7bf709ee46cd48b27b99afe9e7f274e3e4471133d351148abdc663e635cc18df05e38241df973ba26a0656f64d4f409d5dc5b7b14bfddc1eccc1055a2e3e2b7519992af66a6acd7544119e5b3c069a4ead867bdc176851ebcd3f4156598e3d06ced9ad24ea9d6deaf5c89ca3164175a2d72ed67836dbf993555df35c8ad0597555f96d16c3064ab4d60b6f3255e65d35cd6ee4d06d6aed67b88f4aa666d5269e2af061ea939)))
(br 196
(br 174
(pk 8 31 0x35a3deb52442593f112928b29b9462bedc44e8767871dbd41aa215276c11db057281bc826db22cf5045dd0eaf070eb3d83524774091c65e921e4585f49dbd3619a920714b94afa9baafb25828ca1ca481b6f4caf038cad91655eaeb4d80c15e50edbc65cc759c5a4aab3c213353ce6ea728e291e93de4aed33966cdbc1c24b6f39a579eed32382adc06e31fd9e078db89972be2cccd311b3d8db12438d17970de7ae605632348b739b2bf7cbec4bc93518fbe9253c679a65d1b04089ee5cdd23a6b49db3885e588de5b6f3480c8e825a31a71730862c1f57)
(br 192
(pk 9 29 0x2bdb7b8c822f6c8e57d3a92889e4ef52bfbd35790af272977c59b7c698a51f6de0add43838a372039b23f7bbbc14cc0299a0bbf4cc5438fe6cba72c4ec13644f1998a9abbdd23668d7965cd82f3feb025a6831b0985bef419d26cfe4d059b39a1990edf468fcb6648a6095f35390a7cd4f42f1dd9a0ef1aa499bde669ca6f2f9a9b77b950462b445e9391c339d408d5c1dbc1eb6b8dba2f058382466c51136f4b0e24f5cd6dc2965bbe922bfbc27b6f5f607288488c18736ff20394c9a93533413f2bcc5758fe1a6de29115b98d03d463e20a72c45c5eea705198bdc6dbee4ea3df8666b71fae50d28a1dc502f29daa2ddb78d5ee0771325c60a061493be5a1d04811176f6fbcb1ba99629dc99275d51bab971cdbc1dcaeb23babecafb37d920631aa99629a76de83ded97b)
(br 201
(pk 8 26 0x2ae714e98ce5c60b74630b00c8828678360f187f16b3396144e66a5231f7196f33e926de9a4159bdbe61c9c4b5b18880d5e8a60a1a59ac4144c14ead5709a9c160ae311035cc82293078979be0738cd5b204ce487e3ee1932d8cb3110ffee08c1e25ea2ce63d05b90e5ab1cfdccce319b56130593eb5ac473da191fea4a7ef1965b6dfa63f21a41df7b794d4eb198fd1678aa1a732d828d56e199eac59e1994a925c8cfbc323307208596edbea4f7e34f)
(pk 9 31 0x5e074ed3cc7d960f434daa4aaa354e0a731eb6c835215cc546cd94d4438c91b496dbcb35069b1bcdbe9eb9f9bb4aa5211d9ecd5ac168272e3570e4cc326ee6c81a6c52aa4ec120d45a6270f7055e2911a4817dc4ec12afc47a071494c23f133021527a60a369b7cfaca49495f73a2919aa98fe687e5e715b1e53aa4c12daae3d8b3cb98eb0516cd628ab8dfda38dee0a726d552da2d1b039cc5e62e6b1ec82069d58b8b3cb6a48a69e261ec894faadd29e1aaab34e6154fde05bb5c5975accbcd40bca36524f41ef9bbc6699d3ccd132ae8713b367554a7adba9721353c0cd366a921303bbd55b7ba8cdcd341ed3d4923a08e9cb0191dd5d611f75758ce0ded164d41ff332c8d4de2725d663588881c520b7178e3f5496d16332f09af731f7b19937f39d1ef34823f05b2c7263115481dc59aab8a467b67f))))
(br 175
(br 106
(pk 5 17 0x29e73178360b293c4479a93be557555c8a4662b03ba89e5d)
(br 113
(pk 8 31 0x1de211e944c531f8f398d6be6ed1cafbd72f9b57d93421f713e99a61c862b486cbd3f635a9dcc71ebc77182e3c7f5fad683490d68f7a91dd21a447ce2e7a639d24daf75f7a1e9caae678587a7f3a5c7b434f1e5f1dc69c7cd88bd33de9356b1fc4f71f31ad5367edd235aea47234f60ce20f63d7bb60f5d5be83714589e3c9a23e82e97cd6aed55d36471a5b61bcb91b39e688f7361a747ecb7a5fc119b7e52325ff7ad7d20afa788144f67bbc9ac38898a27158cda277c34e919cd634fb9073a13d6f6ae410a7a568f1f0d37e0b14a1a22ef55dc7c4e8edb7b)
(pk 9 40 0x6de1c5a7bd7d81e7506293154735bea77ba3597094d89db7f593662b7cc71982dfb3acc4e5f05ad6ed3141c9b86b89d7573776c5b99b6f11f1336f10b7425c53a2f0bf6efb2dee6b5a2877b1e9de444e93aba4ec17b88e4ebec05ce83b6ce7b78a794e58f1ab478f7059ef77104fbccf6925feb66b5a22208fdecf315ee17c15adc414fd84f594453ca418738ced247b2d6e1974a6aae45e9d60388b48c4395d7b4e991ef3a38cef7e98e5eb2e91d06db698bc7af720ca232a9b8bdd4e3d65c25ca23e34ed99ad1c139d93ad75a6b45efa8a99d8114f7111efc25557d89e753547ad82632df2b1ca2672bdf9076472c79a7dead998d3555ce3eabad9debaf269d251dbe14b988f72aa479efc34d54f331063dbf72a6c47ca2df6793592b84cd3c998f82d571cea9b49af90f554c7dc68e84d5747bcae93a5e69a3839ca4f3948e292720fa9574d505be270384a6dc427ef55527ae2ce52d1274d)))
(br 203
(br 127
(pk 8 32 0x2fb039b55746b3d2decd69d96e8c5ca0300d7dc0bd88a4211f4d17df5bbd9ac9adddc462e54d8363d179ccf3019ad1144c03bdda277c6cefb51edd2ef07aaea79e62fcd3bd1c32e1fde2f09b6ce6f71ec78c60ff98a4c191d9ba64183fc8f60f1eefc3bbc76d8f5ee7ede5743182c146479f7c1b882615d1c475d057e307af6425b9caf6238504ca6b08cc1354c7f0718c0f7e649577b82a0a0561df719c671593211cd6f9974dd0cd1fbda40b7b9fb58b344e0a3f8cb95cf611de7c42b9781661b7c53778288f267404de38ca05c95b9ee746d29b351464ee8c9b0b3df347847fafa8f779846fdb6a7b3c6557669347a8f5b1e647f181c5d82df791ebbc71ed989d8cb7f9906b7eb8b)
(br 167
(pk 8 21 0xe60d4f01df65b83a1d1e524bdc95a20146adf3f03917d9188b20b020d794f75b0fc9ce5eacd16acd748985deacd138b2cd65d7bdb4d954f15435d5c5ef9e20e6f78f6059feae5beb0267e29fcc5ad3aefcd632789e6dcf60a2746ad59eff35245253cebb0f79eee1ef9eeb6b23140afc5f7a7b2e8d388de8e9d4f4c31879e9b0938b7dba2958a6fbcf9f929ea989de46706cd8f3567b6788bbdc90566bab83d690f6354f0bcb)
(pk 8 34 0xa74d1629beca0dd2db65c265d178f47e0f4e93502313daa9f3e5eae322afb0389c2ee11ca4b2cf5bd1f6eac5531c9b2e3eab9c7717cd615f6450a46a0753b8faccbc9b7c0723dc59aa79cc576e0b0e3be568f0d6a62df2f8c2932f8dbe7bda23f79b7471e5b772671ab9efde6f8e3c5b180ec932e9c2b14ea914cbe523d16816e98c1e9d3d91557a85302e3c0bef0a7dca2e264a08fc65af4f66d66db907542fdf31f18b7dbf197deee3944c7e9b8beb33014e5fb84cb2659165ce60b2ea2c5eabf50acf5d6cd555f62703b7c1ee35b106fb55c9a5947a2ca2dd56cdc3552ae8e3f2fb72a9f2cb746c7a836e91d5722aaf598c47c9bbdbe067bb3ce612ef6698db62f2e9ede4524a0447ca22eeb16e992a7ea5b0d40dc9078fd4913afb03b7e1c032fbcb7585)))
(br 84
(pk 8 35 0x1b76f6eae4522b191388fd6e306cba7317825c79a75d32fe3a01e797fda6de32734dbb48363f79f32380f89d63cdeefb36f3cddf1b36f3d1fb3a40cebebb60a6db54cd31bbd7eaa716d5b8bc56b5a1ab114bb4e7492936a23b6f14fc8eb0a393cfdce501a74dbc1e1c55dc5ed8a7513ce60389f7e2730c6679b345ed917eabce8f5dedbc961907138ac4f5b30debc8df29f28891cc55fad12d97e4eeb8b394e355eb198f)
(br 224
(pk 8 25 0x5379bdc1549415ac164dcea2c3d525cc9ae99c314dd68b658a7bc7d966525a7c4db3334f34a4f699acbc3d8183f81b485eebd6e93ad1cebcd18ca63d8cc4f1e624e3edaeb9618f2d9e525240beb01f798b7935a4bbe34cf8b0cad949f98c6e33682db7ae453148fe4d4bcf48b1e82c1b4d8bdd683078e47f66b99cadbc8e3262d960bf2b2836deeb7b4e89ddbd8c0382efb771b7502cf5889cc754b7f200efb27ac21994c71edeb687158a43d81ac22989d0e3cc16ef29cb3bdc44ff986683438ad5504b6cb89ef296f0978ef9ad41b69c68662f3ce2c01bdb3fa8e50345dcdf83d81b4a2c96e9138a6732d634470d8478bcbb6cb575eb2756c19bdb6f4ee69350f5d22dc41b094759e2f77b4d02476deeb0508734ea6df490f32d1a3ddb8f)
(br 42
(pk 9 30 0x18ed334de620de6c37575a6c69ef5a2f77546c8e648f40c5ea489de453758672cd38b1c74db2c48c7cf672055b8adeeabaa6ea392fed6c31ded72efb09679ac0f3be77b4418360f2dbad49cd62f45a372e69a92cb7307bcb525a5d2f20b01bac7a72b9836831efa8061e07a356c7b77b88e4daa4a1c7b3a3da6c068b46dd25b1ea34e7971a4c7d1b06c7a8d524b6a9399fc872da6d165e32e6aa931b8a1cbee8f9c4c84f298c5020b17ae4e206dbcb63dfb9f3eb38c6ce27bea0f2fbf3e3ac8f6eaaa12f2aba6db796cedefcd06a097b1987a5201c391c1256f2ea03a34c3557cc1b748f44b2f5b0a49c12cb23be69da4866532a47b79bbf6f235064717a3629836f9a05d5b796f2e3bddae35ac7ab089ee2f603238bd1b752dbe60df59b796da60d8f3cb4d93a5ef9e6807737e3e65b0a71603e97b93a7f1df179e25f51ba8fa63d205cd7d836cd3ab37ac5b0f5d21c77b494091c065faabbde5e612731797453050a7b7b34cdeb0a62b8b8f)
(br 238
(pk 9 25 0x13ae24e978bb3162718921ac24ef55bccb735a97ea99d1ccf74c9ad249af5b34328ed06cd6e3113cc9a9fc7219d5c9af52ffdceb9e2fda789d755ecd3037f69d366bcc5ea4bafe600dec3c6319a5bd059aa92cd1b5ab88363d07a2df3196f7a65b0ae8f527bc0d5c56433abb3c69a4b4d9aa9552da3c7b2fdb0532d9df3ad2eb22d3b6a31c363d00c3cd3730c7a5745a28f2347b96b53980c8fa61f61ee9524d32f758662f548f496ab8e6749bcd65ca48594532506d2ef668a6cb1a47ae94d85754d9acbbf05734b35b741eab2de5fb8e5d91ec6b7c474d94bd949106d2f6e2abb628fb74fb3d6f60d8b474e2c1ebb437a474efede64dd6f108d3e3ad50639d3679a7961acd322d651ee65fd255706b9a8f3f24df5b341edb1927104bac8f7dacba95771cbfb96dedf14bd85fbdac49692cd52b52dbe68f07a2d3a3d2fc6bef3bd352d174bd96c1e9d5d0e3bdb7d7d91e19dfae5b796f348e77fcceb165243cbb97e5f)
(br 252
(pk 9 28 0x23cd4166d548f3ef46cb6598f672b5668ef9df9b3c1b1ef4c3f9e9353d87839e9a48351def6f375759976a6586d6134fe65b1e8766fc32efda5df161cb4c1e1ebbc57525cc3905966ed7bb3d52cddb2fb38edf14957ed7cd9a0f52516ef5496f2e22de6ef3ecbd9ef3adf1eeae6f8cae73cb92900c3d74525cda6b904df8576da77897e3dede32a97593ab63df539a2c9de20f1efe41f8e6945b8cd49df99788bd355779ccba779918c3cdba4c79968b76a0c03050af2c657207a590f9332ccde63fbc82be6ba4e27276b4dde5919ce84db4d86e5f7985713ba6ef69368fe397906d9a3487a3f6f6d8b27a20bcfac8fa49de3cdb4359b2f75ad32f9d29b6d98eb5bbe098a0f524b30c6837e74e7bdd356f9fc9a9cbd864474d4b5eb1381be5798b38e75b601afb69b6f6dbd8061eba1ecf318f6f75a2efce6a92defcdd5b636aff889aac87972dbdd60f45b7cb6d36de6b2f9bd)
(pk 8 27 0x6675a0c8ef65cfcce6438cf52ff341223e73114591df37567b35e58eabab65533efeb7b6d96dbe7364d9ac7b5d2afcccbd35b8ad0ef2b9057dbc63e0b0305777c5bccbf34a6b4905bef0ae834b5ac7aa98ccb2ab82e74030f3bc969aba5b6cb996f60b39f11575d365528ece6b31ecf32fc8e06df1496c7a2cafe2cbf59be69d2f32d063d0ad97d5a640ede65b0cbf0b2e94977878bbb671f18f)))))))))))
(br 84
(br 203
(br 117
(br 144
(pk 6 18 0xb46cae23cde99445233725d20ee869f9b78ac7a0e63e3a797c85fd62d50fa8a2075aae8c371b7c9c29cf1b7fb82c27ea63e0d945d225714e8f55e035b)
(br 196
(pk 7 35 0x2f04bd1fbad6521aa04c921946a96dc619b1b3c448e9b0e3f733d35b89caf751fad704ff6073ae4c8206b12091d9e227d03ede4119b1f8f1cba6e617928e3eb2c89c44c6c520b685349794e80e6286ab164c52b71e9f4e6ea25d8ddad902139b763ccdb7aaabcb2b174a74c60bef)
(pk 9 29 0xfce6798c54791f49038c67a41035d9cbe4bb47f7f11396ca3293cae8a38dba9d45f6ae9728cc7aef2d50d490a4fce9f2719d34dccef69b3c5372b884bace52f38ea4bc8e3d1a747a2df496aef1eb9cde833d338b3f0cbe5b94bb5625d958457ed9628ae4128fbde5775e51cd94416b770d930a6c925dc675ede4dd797d95986df5d9b24d8fc16f3a311f03a63f68e5dad954160e75b5218b64738e0b21a0cd975b6f7333fc9a7490e674811b279adb95d63f2d4f43341628b6c7c0e55207941b3cdcc3d399c55af780f3a12e7a8623c0e563fa49b7f9e23bfb3dfd1a715587b4271ed3cce24a83524e5f27147a3aed2891e6299fb8a5365e64c79fbabdde15dca434d886becfc7a42b1e47d25d6a716dd6cf06c86b47a98a63e0a59fee75d5434da7b9ca848ebb02de65b6de2247f78f36c895c1c6cb1fa336ff25d8fd494e818a251df6299fb1e80fd675b56dee918462c0a9247147ca74b7f1467775d336f207aad9e66ceae54ea197dfb48eb29318524e035db7de4d309eeea8316add92e75db888fa0e275f69ddb79f80e81218a6df418f7a353df667c9)))
(br 116
(br 127
(pk 8 28 0x4088ed983ba2b7d365b7cc833f6d9794e866ecdfed18efd7d9de8e091392e59753dd1ce2d958b56df728c9c446ed4f0eeb4bb3e7c42562ed7b91edc1eeafc51d7ebb4d97ba0cb24badd7e9b331e7566d3938f196b0e60deee35fac6bc632af93072bc31fb9fb1fadc278b3ddaa75d8cbca360755d8a50847c23f0219df6af5a2f9f7a3a77eac8e43d8b8c23ec50c83897bf3bf3c17fcaee3cef3bdbbc79e5ef9ec981a331a5b5063d3d9c5dfc47a75f99f7636bdd7e72072fd8a3bf91db203afc152b3dcda835dbcafc565e038dfbf717b96dd5a40a9caf572ae3f47f914e533238e02b0cbe4bb8ea73e8bca6bedda23b496c571865fabe79de778ae4e236d221790d871d150255efb13b3c64da2139795733089c50709d6f92f3)
(pk 9 42 0xb7f2b088c90633d77755cf63d31d1acb803b4d108f891d60d1abf3d8f59738e133b864891e0e0a5fbde747b17cddcbcfdf994c22dbf88fdd85dadc67ee594a9b262aae7b25c47aedad1065beb70c83a7709b7f513f0adfb3ab77096f9f4142f8bc7bed9c70bea29d0cbf6cb81f94cf0da6c1f9c6366497271d6dc440ebb714d05ec9be67e2b11f58992075dd50ca840a88c099318bef7d8ddcad1c7cc0b1089d2bd4eb62df3ea362f5ef43d15c05d517c299791c4d94b1f236d6ed53866ebde1977e79ee970cc24c74abf6dd761f838ababc79570bbb8eddcf9aae5938a7e0d89c0fc4abb688d9ef0aa3a0753b2612ef5ae3d6ecf4d92eeb44794d8aeefc5db89903afd557d8cdec3f7ba345976eee3e0cf5e513915d6afb67866aedf539eec6f9aed62c50c85eb01ecbcc2cca3d6258fe8892ebb75a0acf364e25675a3cab14cf367b941b114d89d76b1bf23f18dbe1be62f5b8844ee3e471982d782fe55f60708f93c391e15dd9b2220a7987b6523d2a24bb15d57191f5e052acc8bb3cfdd06aa9b639fa274381cd90b2c5bb8481dc60b5db8aa82afb23f58646d71eaeb62347e6bb2714451abf43b94a22f6dafb67f9))
(br 162
(pk 7 28 0xb28edfb88178dcae5fe4cbf7fb5a8ed695f97eb7eeb120c1ab4884b3ef21fc872e39bdbc41afb468ede951998ddfc92fd8fce836731ed74e4e69ca1df3bb785b898fb778f8a4797d05b745233aba9e71a086a9bd4dad5bae8b342baae8f53dde5e98f84992eeab3ca2db)
(br 110
(pk 8 29 0x48cbbc6d04957ea8e55c6b190881c97051feeac4213aa3f78678c0c751fb95bbad4240e0c23c12f2fd7431e08c6b47f5c7cf235873c63691039c6247a01547bf20dd9c795cf22bac43f61cb28e436e88aaed938f6a6c50a0f19ee8a2140bd937a3b48fa6da5fbde1a4e5e60c4be5e0aebbb78d34e67caaf15d8bd6fe4d78e59a545286b7d42cd4dbb5d5cae15cf357285ba4771afdec33ee5d2990e58f51963e5a9b7c13655776b8f240f48f1578ad2ab17ba6c6506aa392ead9de41320b2392eb712e5295718cd5e2b086934f)
(br 125
(pk 0 0 0x0)
(br 121
(pk 9 29 0x830e4735782df0389c2b8a3deed0553c27e90ce6dec838f11efd1b23d4e10bd8caa867bc757b47a0d5f3423867a8cdefdc697189dd3c4b44ea8e3f58b8a19d44e9b717baaf6a557786c3df8ded1b5886b2363c8a6323835833b46083305dea24753f356a83a48bf7b01adc863f1c8c9df42a4ac5eee30355248e0af6cd02e854e5f8aeabbbdc95dc111f883663e8d827a4aaee2ef8f2af6a2f839a4bbdcc779156a9b13bab8d76ab9a63e472fbe56daaee27ed06f7f98835d9f55eeb1e29afc834923bdcfd84b8978abeda0d76ef710eaa2e217e3c0e359577b01ed43fdbc86630517a6dd27a146926d5faae17c3ded1e27a830a52bd463717481c32b782526857e14a09b5bee34376b3dec0b71dd957af00b8252ed3eaed57750536e687ff31d2db2ee1bd38e1920dec9245139bad06e927cfdca4eee1f8922806a8bdcff66d6eee375abeddabf55dc7d5e1263fca665247ae909369fb5fedec5)
(pk 9 35 0x3bede8771d2a2b11f148cd6fefb24d21a0d7d88682f2db71bec24fa332d1070cf26411cbf54f46cc867b66728b664301af77259e0bffa5f76a638ac5182bb628e4a89ca7a8da0d763587b3446ddf6e5690a3689689a5b68d847ed53bb8ed2d9847d65f2d7c7ad98a3e6921e9edca8da0de6344db3de0dc5688c23d36fc9b246d0624bc0c551f1c428dbcd24fd11f65d6fe8da9f5bfa4fd02679b6672f9035f62922f8e3f48ee09260d8c17d8f88fa3d1b108bc668a74ab79d2c7361c9456bf31ec3ba9cfd98dd28da047bdb2706ce6288f1ed57d9149a7b43a3dca17c8d81907fd7b914fadbc569bd0ae3d43f1198a2d2f1d06b5a4968ad5cb1a27efccb53e77d81c95d6fe3343749f8331b7cc52877498c3ba0c5e4e34c0e99d28e418fca274f257428f2ba4115d9fed9068e4d5a2735af5326f229718c8e54e277b9cdf3238bd1eb5299d2d372b8c35d78b479597cd)))))))
(br 175
(br 117
(pk 8 18 0xa7f7aec5e6f89f881efc52e326f3cbf5d34cc32733fc84fd407a4c129dee9b1c81e1a7780e52a2178f45256cc1cba7d05b8baf49ee278e4a22b555b34dcc64f6f0f4ad0651ab957257699a536a312a9239038bfb4076deea3d1380f55d62511147bcdbd2e15d25766dfe5578f2792e63edbc4a0b34e0bbd4e23f8b99de8fdf4e9df570ac63e0f4612f1e711cbf5db57eb21b4f097df713871edbc862bf72ae2969a056aa321f533)
(pk 9 25 0x3a57e0e1ca3b8e74efa31eeec69bec69cea8fdc8103991ed345e7291d695ac0eabbbe3ce658864a3eb760abec5609073bd3a8e06cbd36733a74d6ce351f91382767828cba4c68207dbd494ebc8f6975893a823dd25d5dbdffa5d8a233a31c905ed47c8f8320b8a58bbfa9b79edc4e75723fcf1f08fb7bc8ac15ca254174ed9624f072bdceafb69ad536e358b6cb7b79cc5e8f13e68e23ddbc268f76f8f4a8a4444eaa32bb72894a3ab89ef2e94169b3549628b47bcb63a676aecf06c7a6289d1e27bcae8eb3b4f0dbe9c4ebf31f3bccc13342dda72c7864f68f0ab50cdcc27cd9de328f6de1b23d8a10c67bd8e18e9c65dfc4278e4a26181c7b333f44b8ad41b6d9cdf347d5c05f7d88ab1e5e315573d1b796bab99a3c7bef58b948faa5131f5c8142f94852332f0cc9e6799a323dfa47f15c98d05de23f6f5099a9e5df7eb))
(br 196
(br 108
(pk 9 28 0x38e28e54ea444ae9413bdc5ee826554fc258ebca7536b900787057ba1a33690da47d3a337289c695946c1275068ef7a6cdf438281ceb068e8c8e68c839e1108684d5c6bb506afb785f836d8b50222cd791989e5114aa8ca6dde3d14d5746ba8d64690692abb8a2d1272c9491982cf14c0fc641a791c2fe0b18e40d6656891d7216b764dd680e7e41ede64e54826641594d83194dd14691e86ae5f92bb54f33546e95faa9448a837527871e878c53c9d0d67bbc64665094fdc331660f129ea73a4c90c0ee30bd67b864a2070a609f92b91c75f1e9699efc651910a5c7d8d9e03b6431998a50e235775a319b2146cf96290eb45c6e919729657438390e8ecf7b847d0cb91892f2815111fa8a210ced5ce5629b7917ac514ec184b0ca1b566cb6f67c155d6575ad069bd38989241ac86ca8a0d0ab3c4aaaabdba3448a74f9753f27732e5a1251088c90ee5b788b063f11fac38f3aeb4091c84283982f2317890c967491f1c76c82847b4e967d5d02475f62ddb03)
(br 158
(pk 7 22 0x3e37e0b4104f7e593f72ba5c616a68fa973ac59c90a38c14bd041c718b33399c547724ad5c69ac5935bc5a1d8c71df9f516e938dbb7c874b5c9c4cc51f147388392ab328fb41557dbc5cc594ddecd)
(br 117
(pk 8 42 0x1987f6ee898e8dbaa750acaefde87a422ee4d6cd6ed5fa9e39f76796ec52d84799894dab7eb1cd5c834ae9b5880d048f1f9b44ae26353d62432f749cde5494eb4c1f63cccf762a057dbcb3d49414e9cd4f69ac7265bac96eaaef224704b043558b3cb2dd1131aae290718d6e23eb1552a9101a8851f59645323ac429d381e3c72cf53c4ac93dc8fef1286f3698d059ac72bf0ce3aa703a3b112cadd2e147c869d333f0feaa9d4f31ac78c75a36d317a9c4add416f9991d6e6d74b94440e8316bc91fde77a1b3cb6734e9df573eede4177a9ee227b2607116f92ee31f97fb79cd572737ca4939cd3aa3b9)
(br 90
(pk 3 6 0x292628854f7489557)
(br 116
(pk 8 28 0x5f98ff17bbbc65bfd64bafb26a6c95c4e38edf778cafc334d6cd6533bd428ddbc336271f778536f225b3beae3e98e1ceb9e21c2a38141c335f81d576798f92bac50e0b6e19b7dc562e52da578e3c72b18c9440e474ef93dcb7a0ae330be19d5956a711ea59039c3632680e14332570977a3962b6315cb0e224857538cdb9d6c7e3d3a52315b419fb98f8cbc8f40e5eb90eb211385f46d1acf0382de4c92572debe625717c4e2f719fa1cb6b17783d2f0a19cd8148fc7a74e2d5)
(pk 9 31 0x16ea2cfa49b5c67d149d59b486dd3e80d223d71ce9064e36f53a7ac15da1d3ab0bfc5d10567b1403b8a5446dcfae326b5845aeb14dd5578f254da076ac4a7d55d3b0e2927e198f3148ea73e82fb90ee305038a6dbce3ddbf0ca5414bf2fe3c148e065e43b7cfab17182b1810705ab38a656295a4ba5dae551f7526afc5e0381a74fc16a94901a1ee4ddb705bddc6eb827fb51f4d80c7a47979b6c56791c39e92689c8f0a1ed5cc64b87baa8e562d3115bc79faae6d6798c9bd5723ec39488f13df7f5860c5a63e51408853643051caae6d756d9b7fb98a2fdb7c7a0453219b557756e98fa6c5e7ad32398cccd314a74512f0fc2b8c82664731b3c4e9ba78143243728192bb4dd16aca7c17b935d24ef519907d641a92255129fe4c675cf138a627bb416474df7814db798a51e5821c72a4b5388ed981d6558ba4a2aa20ede0b588bcc8dfc316093c19eb7189edbb97692b4f6982d24a4c3bc91fde124ed5f344566a3c0aebef5b))))))
(br 189
(br 117
(pk 8 29 0x13da85b35d185ca290ced1093496c79cdac43cd8629d1ad609dbebb044a05b656110d33416f96f886682e2c526e742796d3bd20674629a6c4e222541018a4e7df5717546b9f2758e4c5112eaa8a6273d1dfa6f349388cc33e914d362b2f0e3c125dc6f72c7ad935b9d56db78885b79958a327794eb95b22f61a51975c452222b4ef784e7a159758a31456677e2fe0bbdcabedbe13948ad578f)
(br 116
(pk 8 23 0x1e67bb8c4f55caddee222635516ccad113897e55c865ca79adc63b12398aab81fac7d2ac661c19eb6390e322b0adf56881dcab914c28abf581c7271bccd97b98a9b04a292b88f9d7975ca045666b448ef32fe75d56b584ab6e88ec555c167b98a4411e8fb56eb7d6ff796b6edb847694181cf6df6316131f79e66483193d0152e55d1c0e7162b8cdff7333882d5725f29de77ef864cd9acb2bf3948848167a23f19bfee25c2adca6719f5ba8d1e828ac1b0371eb581576888c9565fb78534ef9)
(pk 9 33 0x77b6f05afb6faddc629198cb94459a07438d9634daa8a67b8f75b36f075f77e36f69c7d6b344b99ba4530c3ca115e39b3ded4c736fef0bc2d55e62fe6c0e3d438bcd9f277f59cc7bbbc17b780dd6ad659ae844f216720cf11c7c437975b5540698dbaf2cd43ba8a6aa648a6fc03ef393d6034578262810f92da0d6a9b1e96608b69c9e671d59df9a71413cc7266cd64d94e7543571e6bf7273d1e7797df293c17bc4659ac3792c47ce2a0c4e27b8d9f051e29198363d5abb49def3998b49106aa3f6ce31c77491d6e0b325dfd65d911ade11fac2985fb275b1ceb9b0cc5318d1dd22357159d67a77e9817e44f1065bd4b4d89f6f31f6791d149d5f8ba662989fee7d9324331c732435513fac8bd4f30e36fdf3e8acc7c8eb956f69a6d5506418721b8c416d0a413a41dd64732555064371ed986df4e7993882fb9c59fda050ee2121b6cfbc0c6d9b6f6fc114e925cba815f50e38f54565ff97d96f857c6cd19b648223818ca928741937f64e9f22789d9ad3628148ee5557180d0e23e9d7915b4efb0865ca5afc2b1125c091c25612afd40c4f3cd7dadc4e87297b)))
(br 117
(pk 7 24 0x417900cfc1dbfcbeea869d49c31dfb1455fbaed4f2efbc0a93b3671638df826c86f1b69eb177a921603504e4691c87e2b3d30ca3571a47a1f99c784db147f69d2f059b7c7966a49b472efed26ee431f8a0cc37b92bad5368f731c7cf3bc0e2b14ceac958986ab884661b)
(pk 9 28 0x17e7159ea4c131cdb5242c69e32fdb2ed00c66c51a5067140ad5c41d5d6b3198fb8d1d31c9a3376afce5ec628ef5f606628875726bd8f4359cbed263e471698fc403718f07f0437ad6e97cdd44eb14ab3dc51e3300fbe9ecd3bc55c8642e228edb34b478c148ef60b4c7e094265c5bb89c8e3fe900cdb24913aec65b782d8a36c8f0449ef8a0c152aa17682d4f5f9fec83de4764e925f99ea4d3cc5f714917e3c28ee98c142f9c78dd2ef31f36a0df33d58f5864421b3a4b7030480d1e8e82b106e6c71fe34ee63afb13ca4b49d2a484fe37bfb2e4db3f16a6d44834f2698fa0c8e8f06c7af9f923c696d9c5eb23fa8addaf2f75898a6c91d769b3d25e3bcef7b36ad7d682e9178fdc455f8a0c457e397b81c56aa23ee3413651ed26dfe43f3d06ca61b70789b2dbddaea83368a12f1cdfbdc16a7bbd36abbc91ed4595b02c590383d24d19ac506e302c29050d9a01d24ef1ac6ded5a807363640ecd2f17d90c0d42f28331c163364cfce3034e4dbca671990b3c58f841bf7b76fb8b1ef195b0c7f89c7ca0cf6411c81d5c45195558a5576a4ae466413fa7ce95773))))))
(br 77
(br 196
(pk 9 35 0x19209072bde3fafcda8690cd90ee3483843c4079a8283307ee4d3922981ede89a4f0ff577b23b6d1e053d934ef51b2389e524bd3508d97d274de46536831987b3c4ab6935bf3d8f60a88f853b10bfdc15365ae0c07ddc1662936696caa49bab9428d14dcaddd62f9f789b7b418489e4b7117a3650b48be2fba16fb7725716b4df305fe2f74d3dd1c7bcf65e8ccba77376f38adcfa47a7aa8a4199d1e936691ea36510553c8dc79b29a92b1a5e69f489e195547b2e27ea55db36f070bf349a87ad83190675ec7f18db22199afb26be6ed6791f6f57aa55444a3e24e9c99f1aa7a1ee4e67787b3acf4d5490beea477941b6d2a72972dd67b6c3ba0c1ead98518f6f5adc4dbe09f641e964d4ef7a9732a235dedf672ae51dec195cb496c599d6ee4ec390e4f4a97f62417291f6f16fa97815df1e6de877302497b455f6f2872fb1eb3c42dddd48fb7ac495db67347d95cb94d82a884bbd94fb925b89365e32db2e4f47baa21d25bb8b4ea4f79468834abdede0ca2839cfa4dbd7227a6819ca396bc525507365c356cf4c2ff20326ee40bed172913149755c8629f53ae5c084ce3d9acd92cae451f9b2e8355ddee669d249b9d8b)
(br 175
(pk 9 32 0x13a612f36f36fbfa37dfd6c250eef7dfcbb3d6938a41b1c50bda091c4350adcd94627f9ae4a3ddc82ddc27a3e516f2e0be9a237a6199ec785e5bd9d1d91b66f7d211e4ecbd1f536f3ded89d2f223ecb3cc525754a0b8bddb6ddc8eb52d8f76f699c8193d3dafb0977a0ef6f5c91dcae913c68ef6931c7f03a68aae0b13ad5748232ef05a3d354db95ef4f3a47be42b279cc9b1a6671e2f74aa4339aa09f47b24310fa9ee5215d5c3d4753a21aea8c5ed255cabac63f8873ef55c5ee2f2836fe34d2eef5fa3456aad989ecbbca7546e2496dd7efe77bdde507770e7cb542f74885534353aa31ebca6dbe8d55d4f39dd846c2396fc4bb48836ff61dbc5de7aaff312e278ac5ab7f1359890c4bd5c4356ccbab625c5768aa8a572ddefb145069b168e416ed4757aa331fbf6f9063d5b584da15e789451f2b868ba3d7d0acfb54e5ddcc622699f4a4732ed5cbfbb0736f72aae2f2ee3d97469a6baa3478b1063912a6aa73fd9b5970710b7d0d05b3dd2db26905ec4e95469b7d3c1486699cfbc7bf287316923bfa936f79a23471a4ed9bb4726d3dba9d534a4e5d76950bdc5531ca5712bd3cef5bdbc3d05415f6a78bc25ca64c7c63f2229d3989e5d550f)
(br 182
(pk 9 39 0x18791d9b03eabdc33bf78eef7931dd2cf6dba8877e9aa9eabbbd057678f9fb79be233b80ebbb08436de8afa01ee8c37480d4f27d6ebb11952384e4b239148f886c7c690193ce523a881e83125cd5142508fed2514a92c0c4f5d89cc8bf0755d61194a9992a6371412cadd8a36a08dbb796ec518a5e0fea12e06220725aefc9062281b6c4e3dbec23a0da44f07aa9447a22e263b6c66bb5c96bd87d2cadd7d8f555be32b97b0ff3abb25cd244f0cc153f2e05aae418be925300705f1a4b3d20fabb755376a9e8263eb90300db5b66df497b18a0fe234d55a9b7ae46632aa4d43cc765cc7d2de8379524f4dbefc53549ca1c514da6a3330d4f77b2ecf758b05f3adb7919554383d975ae68efbb64c97054d4568713c5adbc720ccecd83d9edb5b2744f794da1c1e9a2add92e4515ae50e29b6f7b8777967a6adb0781f49f98694597b9803dd458292c45765167914532d8cc8e2729fd5b6cd8f)
(pk 9 43 0xb75c96f469b492bb3586b4d85f071910bdd5754bbcb28a272598677fcc46de65eb0ce88be43d85aaea971df0ee1e60e0a8e1ed36f34d5b63dcb8f3525de7b239643c62bbe3479a0ce51af53be3c3df8fcd1e2775dd3e68fcf0f45306af313b948d4eb4d142717c45cb8694565d1a1463438c431f75489c7a32f25e30c147af7778cd6114c96277b36c664b2282999fcc7b0713c4ecbefd182fbf47b6f376f5f629275d207238bdf300e568a875f62229195512e4e1a5357991db78acb3d4559d058fb390863cd38d09f6c2f751965cf4ef3cc3cd3cd13d6cef1592d74ef2353acbb0cb0cd49aa1bc77691cef4d4c52f59ac965923a34611cdaafc9d5fa3d6b2ccd81fc483079783ee3cba7a3763d7f491a7a5b638619595571b955c59a3e14a5d934d447b7029f44b82cb372f2c9adc6ab444f053ca22dcafbd7d95a24bba89e562cedee486424971105728ac9d9e223e2293c1c0b610a52c0a190731aa8bcb9229ddc4aa4fdf012568ae5f31d9327d5452e5bedec0ce24797b9859178f44fb90d5c94d4bed2e3331557478b27294ba5d4ff6312195ac2755b1364447d3bac2e48a6bef5c4b6f9adf7c2b4723f6f8b))))
(br 162
(pk 0 0 0x0)
(br 175
(br 113
(pk 9 27 0x14963b4c27f7b3dc631c1dd6df3be1cd5d487a379a63375d1a7789df571a7dfda55ce2ed678881d523f86f696689db4a3525bbe5ca129411689e9dee619945d6831ad395a50435d2438cccf72e0f467ab7589c8ef9d183d139c7160973595f56f1c7f03b3ca2ed6df5a38dcd36eb61873e3620acd8f1c4d5c79ef5397c8b77334e57dc870536ee6334d09ac79e8e32943e5d06f991c69e930c139a63754aa92f7795aa76fc46953a6db79458cdc6b7357053bc446e432ef435dab5a748e252cdc43372cb88f8b7595de7d6fd0a9d97870a49ce233e1e0b26297186a749f6d68309d1c299d09ee36f7e2366a83d107ba60e6094a7c8224a4adc8782445fa7549823d269fc1bc97cfadb1eb4c44722571628124f7dfb898ed37ef5613bd8d4e9a84921447ccc7499096089dc6225bb1ae5bef32a2689fdc397282a845233577b)
(br 90
(pk 3 3 0x397be9230c9ee9)
(br 117
(pk 8 33 0x820e22f774a1a59bb4a23f9428266291c9d641b4d4c42fd5856b6d98f44f31f3ae9c4b7e5196fdc63f2de273afe63e918f20ce9d73b261883168df95bb5fa3305b3c4a634d41c4e2213fbbac5f4f09c0eda17a3c4ef9a36927b86fbb55c13d3bdfbc1e95aefc8b62974885f34359ee555dde2b13f51358f7b97fdebb4155dd29d7cd4f15a93970c4f993dc97e34e09b41d1ef271ddaaeef3bd04884f7217a74cc07a48879729fd605e0f1e222710a756aa967b8a6cc37955ddef9a868fc7)
(pk 9 32 0x3885ee94dc192b46b448d5167a764e927bd9b7a382f83ea2dec190c4f090bcf5a42f8d8b43497da85e1b0bfe7d66df7672913976d0e56f254527ba32707be9fb232eaa131c2f89d9738e61afb7289eaa4316be60dad73447d308fa613a8d06f73a0b1f715ce9793b06b55bd31c2f0daa96ffd5bbb2edb74b35de27829a3eb1cad81fbc9f49449b4aecba345e82a989e122d46d6bd69d06db64ee982cef4ed4863fd7ca12bd5e26de273f6696d8bda683f98f5ef4f09faa335c8f40e27a1dca9a2fccc9f55d2a3167a0bdc8e4d728cb7716dee32aba090f6f2c25617f56da1c1497aae828d270a488cdcbbdc568e8959e831e88ad7de17aabbc4fa65bd3d771e26e77c9354789ee26941a35b61459754d4e63415fa37ac51e517a7423e8ef73ac65429d97bafb832ef6c444f7b5ab7706c5687268f5a6f349))))
(br 144
(pk 7 25 0x1deb45045e7e1ef589c82ef55bb293f36680a656caaeb018898c8bd4ef3bc5e65536fc785beaeb23a932a5df193507d68f7289c9ab457dbe63d71a6c1b791140d9acf7539ad48e5bdbc2d26e0c5806cb7b8bd62e2db255bf9a77ce92b5277bcede7bd24cb2d36ff999f164db92e47b32f7fdceb8277d2433352920e4732f887e5a6fc59348a9d33)
(pk 9 27 0x4da28fefc4f3a332891d6aea63836cd30db6a4b3dde77e59347343ba867dee32daec1554ab1f8cda4aae5d575f8ac1b8f32c8fa4997cd4115a74e4e3721f9373ab527788e59edb77a93b78db3f65f92926ff5b2d7d8f439db2fba70da72c9064897789ff65be4579e23ca2945960514d0d4913c8e5247bb61b7bdfa2f1599f0417d052f88617c2c827231f6c6cb1463d5ce33de9292df3369274eb9d9524a4b3c8e0371f49e385f49629072e4e9e9fa3640d495d82d04c7c7ad2524d266678298cc971e5815767f18f8fb39bf37ce38fd76ab89e457937f6f4d11db65a5d9723676f224e80760077c60d3d27e055974ebcb8d3627e59430422c7c51ea1793806b947157dbca6419f5960b36aed9311dd20b333348f6e4313b7c6900ec7ab91b60aaf59d205572324531dfadbc06b8332879a9b4870b36fcd4111fbc4f49957b0833628477e25b28ba4c3753ab7e3ce93f2f8b)))))))))),
(br 112
(br 162
(br 210
(pk 8 35 0x18e31baafc379b51d8fbb5156d7bcbfe88ca4187c5d3de1d54148a8b5b56a05bf528ca8bef4351a17cc31f6bf8bf6d8c7de32daaac6daee36ed4fec692d6fc8aa1a06ac42f956618ca0fb6d2f8bf6d8c36b530f6c61e3f8bf4be1607405adf3ed4dad35981d5abbe6c5aed83e6d820ca634591cdaea2d7bda9dfa661aff880f6dab85f857bf7abb8dbb53de15cf1f675aef17c6555ce318858f67f63256e8ec7daa6abafd36b30646f8201ef66530d6bc4ef5fbc75b98659aa6aba0a3b71769df6adaef42fbd337576fcda36612fde35aa9c198e17c7f1948eb13bed4379665fc5985816ea4d7196c64655a98e1bcab54e083dc674ef4dba9b4c3399347f54db6d92158f)
(br 217
(br 102
(pk 8 26 0x12bc083f3cc72fee6515da1d7e0b97f472fcc217f9e5a954084f755bd458b9887fcb33e0c479d2150bbf7aed2ad16732b79fc59e4c5ffa218c103b3a0f0b2158f18c5eaff3cff0fa751e0e0b43e6db2b9da7b3285a47fbafccf6d0deb62dd6c8387039cc6255aa51d8fb5fda9526387d8b89e32a35068fd316c630885ac61c4731097690f8da6521a0fd48c62e2daa62d1e0a5b56ab147b999e58c387f795dc17cca9d3698d051f57)
(pk 9 29 0x4986ff05915020d83e7285f16bfcb4ffea12078b0b43666b81147fb5cc12ef328828bbf5531c6f11bd32acfd89e0da0d864cbe73db04ba89e8a09e5a73cb3bcbfeb97079b7570597e170f88dffaae9b3bd1fd020d8ca0b6dc68651add65d0e7ed21cccd65acba34654398e0f85b3a1693cd33f33f6c37b49ec863da97e51228c7aa345b65aa05cc0e0f1a72cbfcbbb3f1c8747209fe2ddcb4e74c6279de0bdcf50d3b60d91d06d3cf3be34ea06e0cfda05bee6ab90e67dcaec4f2958db66e5550f21cfc9b55d14349ce1d36b442e7543ddb2c8e452d4d0bf1bd5754c6c2f8d3da4d1a6bbbdc6523953de415fdc477a8d952e6cb419358622cb42d8232515b91ce73612e62ffb698b56617acf2addedd45b4a5bcfc8d8caac68250a87c78ea7565c59d5141f05a34ff27b4ba2f1cd939803df83ed263b2e8216d5dc5b4830f194cfdb18e0f8fdb72de4d8923bd81675a95529456b7e269adc5c1e2da0911a487ef05dd89b363bd11e36d38f08a915c8adbaecf92269cd149ddf34e34474db7c8af6ab8255754b2629550ee27b7d068f3f089995))
(br 231
(pk 9 26 0x1145b6df512eff5138f2cea5a3f9da14b52a66e74cf7b1b46def54c160c6d05719f672f85c2fd5c22daa94bd409865575719cbc5deb6cb9def67ec160f972971b28a34f6e525d6a8177ad12283f36bb10336147b8721c364e9d99ee1c248a5b415d977162da1fa96df90e32070deb289e5af53f33cbf1d6df8af3def1b2ac653aa15ed3ad54d7734ce7c40a637bf7a348241f50beab9867f1e16b2eff3dba91b9d9395e356a9d6d8fd1c8d91e8ecbd691f647f69562dc348fa995732a7416e21e34d1c5be5766e48b77613cf7964391cfc63df3ad5c47451d51e04ea1e332a2296e3996ffd162e67dd8cb2cb44732db3d2aff1d977a3823b9695cc9e3ff3cacbb3f05ba9176799f931682a3506514147632769974cea2b1f8cd4c5b0bbf7a1a8fb5dadc14c6820b2343e07fc716d1c7f7e42aef8f13a47cb40adca2ea0ff2cfee48152ec9aecbbd321a8f54ccb0e3d98d762f4c62d54e0a3c646536b4c1ccf184da832b7bd98d1f575d)
(br 224
(pk 8 31 0x7bba83d4e7b0576626f12cd531fd049b0de0f0926b4babb7358362783e0e91d04b37139ba39e07f8e7bac45af1dda598feff54c1b9d05a9d9b2c4f166f2e59bb504ea1b71bf21556f7476cedab8ab41078581e34b8e75066cba22f847ef13de398e64ba2a9b8cb607059cc30e7a6ce37e34ed83ed4bf4a9356ae8ab7c6996eaab8ca09779ad7e5f839f9e28f6b501a31a273035068106c7b690ee83b589c917ce4f2f8b513c5f7f9cc3ba07c7cf65d7eabbb4da9d2ac651970eb9752d51c7e0f18eecbb33de552fe7bb481b6d02b3e09562cfb431ef32ee6321f5d1dea34658f)
(pk 9 25 0x7da60d6aef76b8865dfaaa0c3bb49ca831f61775188cff8498ee206b7e637bac59632e227f785f236e7a669bbd9263c174086c73754ea39df9710233fe71516e33e9fe4f097107481733f632907d48e0b7b1a5de171f61e4096cc6b705cc557190cadcc655f24564b8461ce31907088521f2d1eba4783eaa0b4691c379eddae3b60945b97ff4c6565b6d570591dc434f53bf4d371e34c0883ead34da748e8a090d8ef6917c5fbbda56e71c1b40a746531977d47d82dc48f6a297aadd570558a041647712cdccbfcb877dfff9b5d5571f60e9cdc416638491da6f66e8831f9e5b0f11e25a67173719edbe32aba6d051a0d83d96db953b5de0b3bda4cf5adca098cb53ecef0f0c4e55dc391d6bd411fac387c8563c5fb4cd8d26d5a83dcd347b6991e63f79d5c9cf38ca21f3ac59de6fc39f8651e225b4106dc9e3e04e7a3e0eccf07d7e7d31a2c1c12b9cb01f1950553e5705a399e832ecbdd5d753e2d)))))
(br 108
(br 146
(pk 8 29 0xb5aa69b0be5d05254cf23571499e23ce6789b248c6bd039572b47482b3119f5b6648ac1497c1e826d54e859e055eadcb36494756b7e9295771c762849483b5aa6e36c8461f0feab551a4aa0a8265d1f697dd173813825592eb592b8d9eade715077e3f7aad14d8b5fe5fc1524b5accbf55a3a04d773c4bf530577142d69193642fb6ce7ee6384badcdae39525aa6cf5385c144a1aaca7d3df9ce183eb5afc148846a8ca07ed)
(br 158
(pk 8 18 0x6cc7fe59d9c0a0cb74720edaaf1a0e85f04d7e5fc6ccb48d73ba878bf826c70fbd54d1af147ec3d0259b9809b985d7fc4651cc48fc2f915b60ef8e12fb6d1d4940b2d7f2a10a041d9b089c56fc30b9576605dda9c73256f94efd0aaa55e09557a07e6b5f85b364a8be7f4739884961341afdd5571fc6cc41909efe3890b1c82263fff9ce5ab585a82e263a6c3a3b347409a6a21277c18265bc6fe17c26738d16bab83bb62afca2b5b98e8d6f8fdb69b95a1)
(br 160
(pk 7 18 0x3287766233fa2c4f5d8ac14b5b9c736d0dfc45ae0c46cb9520c5d16945b5c43ba1adb1099416f165a0dcfde38969dbb626398c673a28a456953e9c50bafb688465a95d3671ef471cc4aa7d617667f778e62677afec147d928b5cab359745a0d4cc13fdd43976ff4fcff7298a6ced2b0c4285aff1fb8885b6653f47e0a8e0b5a5d4ba8d17c3692898a25d11ad6ef14c1a1)
(br 165
(pk 5 23 0x5d471fb4c4275630dee232bb45d39da223919a57df7b920f409159632db2cc7f)
(pk 9 25 0xa108c232d5dad108e2c7e07f2efcab756d844c8678cba08990b084628e1fce3bab6c0fb4bc76984d6e5fcd8873cecc593f8ca36615da6db38e36898942fb2481f19a14760be2409359fb64c9f6f8a568b94973488e8a38a9596e355d9b6473f2945abd90daa993f425953aecc60b55128776782694d2cd65d2ee5b84fbfb29c4c838f7e71b6fdd6a09f41605dff9e3faa2207c4647092e98d9622969cc280bff853988d84204847e17c65059742bad645091691c28d44b7508c5cc65fe58caaee478702d6d71c26591efe464720c0f138b2e8d41b35975d43ccb1485c1e679688d0217ce6b5bdc8e8ec23dfd396be79b04cc9be03e15eeab06e8a0957750d2fcbf6939e6c0b0555440a4673b8e782973d771fa1d0d5904a81098fdb43511b759e8240cd911c32c94a47fc69ea8223210892d96e7324d84d059e8eba2d11afb7285dd41e474350207f102dccb592bb4b28203e177cdff7148c807ffc5ea9770f72b0fb883d1a283b5285f408ca387fe13726f92f161951439a5914440f2dea16847c4c65a39616c08962dfb2292fc5c2d17c2864eb0e7fc9a1ef)))))
(br 102
(br 84
(pk 6 18 0xa3165ab118b1e735f70643ce81c83470b823dff7da96a7e31684b5820fea87e0e3169c48b7a7eea39a8917946d56f46906d5d143562550341f50a74daeff7308da51ab96ae5ff)
(pk 9 32 0x598382e0a0bd5325c91173e79042f76b10cca956728c317458b4828f1ea996b0df570c3ab8c3ab060695507de061a53f83f0ec3fa2cc316e9c0e6296635861e7aa8c57338aa3b54cd20692fbc5368e752b5f708d6b54fc73bc5fed7a60468d5991d6a7334a0c522b4a9561dc0d0deab8345a6f1dde2b9a60dfde0f0ad8aa9aaeb507e85970b7722b5bb2d6d3a7ec1b7f86f72552f75b8631e7541e5f408623b88d516d6a4565f8e0c7bfc5034a98e827babfd620ba3acafdef718e3cb7b7f058a62c08b6d5871fb3f0fb6299e67a3a75655c8fb2360a5416c31e288a2cc37baa5049faa62a9c6b2d5047e455f64740ae45641a70d6f7548a52a1f05b0436a3ad9a4b305ea47e2781a61bdcc5cb882cf0f9fc0a2b6e93edf5957663698b554238f0591ec507bf0b7f55b5c79940b4788fab85754bf559553d4817a9f718a2885eae22c783d6a15dd9d6ae795453720b8cb3a12b98865472289ecf08d5c116d7391e1c2224cf17cab85d93a729c3ce5f2ffb375b522e3c6d05ea43592abd64c141d58a3c1ee7de1952a1fed))
(br 87
(pk 9 36 0xb62616c67a829cd7dbb34edaaaea9658dbfe26ed8365fc97c45fd498f4d91ecf16c4da42d02c7f18875ba55b64b2fe2b31c614d8ca4d058f831371e6b447c3a894915bf6dd53a5fd526d36eafc4d25bd07259fb659f8778ad6e951941b56da923664b7e96abff154a6d1e2d1950669d33aacaf2a4b55c560a69f3b2ee6513bd38aa4a360e8c232a0d029d97669d1f9357e699a65b03a7557479c51b37ef146c4c9d5a2d32d4d8e7b68e2d1ef3ac787851315578f7246b5061acbf81abf25a04abb4aa59706d3639e98e61e8b07d3ac332d490359a6a27148adb3413f3bcca0447c0eabb2c4d69a3681ff2ffc44d0f08e9b7e8320c5a6cb55b22dcc1f8d23cea3af8e54c7ae4e4d0f1ef0571a6111f6c46c791f9ec33fc577e22f66509cc3e25be3c36101dc6cec9c5353a2a4ac1f77aaea5189fac95fbb35ca044924525d549b2a46711591f5516ff5f92b689c5348f075aa6ca9d338969fa8fab92b722548d1e695f85f678bd515ad964d1fb4c4b65d1c73f14657e9d1b54df796b3a2d5cc3fb48d1957eaa7f918e63fcb9b673054720dc84632991cc8e6d2da0cc36c81e2fa2c30c3ee3c1b40f17eadfc96308ca829d926affa89a730f87e73694da745a7f)
(br 174
(pk 9 20 0x145030433b6412d739a6a71281d8c1698e364d73da231a09a465210b5f4ff8b2fdc52fd6e828e2096815a5da19b74a9c52ab1a9d162162955c433056e0da2c8e1d2d6865664d715521c2d2b3bd2e1755d2c4b1a6d6c10e3917ec9520f7a389516915ee321755d67767f957516991c9a8138bca4120794d2c3ea52427c11451c65ff3632fbc715563ff11aec8a779fb941e655d8a4b34aa050760d84c9b4909bdea48be2ed8c5cb7bf36df4a4a6c11f1ef47023f7e1755051ac12aa0bbe2e340b92bbfc17695527fa829deaabb55c15c53502db0a42215760716cacb40b8a495aa43f7f5408ac1794a941aaf6e3bfab6f4cf71c7bed1cb05c2bef8b2ae728b429de8145b2c0ed5b4cadc63be1e54c93deed6e8e0ad1cc555038a5b6bb1925935ff4973)
(pk 9 28 0x207686885e38c2cf368146d5127c7f645bed48a16cd2de169b34763665b22828fefbc42eb40e3217d9e95c5d9b567f8a55110ba548eb3145de7e4ead7941b3affb6c3942eff189ef435dab65bd97698616cc97d5bc6cd1b3945f2572cf4c211913d1b40915becf03966db1953b4901ca2ea3fe84c92dfb6278a48af9f04ea559d16bfc83b6367dc0e328ed42d3fd035a0f7d5c329fe2fed52c2e259fadf4d2a288bbe7a4b94c713d05729a255ffa71b39469f7e5add6cb51313549453b3813fc8c8732ee5ce8111f5d8ac0e32137ec32ed87e71d2acb194381c2681104fc64629509d508d343e0cbde23ab9723f8b0429a1b0615aa08ad9e0da1fbc6232bfc26db03b951e34d3548b63f69a67a3a2d022b03a2636a2b2c23ff1342f79ce26f7968327aca84c5b49209afdbecf78783f7d596454081d3f6464bfde997fc71ca4def1fb4740a2dfe86b8cc90511cac7f1965896e5177e8b44d0f03f5a72bec9868b46c467fb97ab6eaea9adc5fd2a4530c358ca0413ff6d8d94da4b9f1))))))
(br 182
(br 108
(br 84
(br 71
(pk 8 29 0x2ac1f05816f316fb4ab7c847ae90be694340e858e383d11a7ad57d49a109e0b055362ac1284177ee4b9d36416c855df82a3143e326ec3178995252f8830eaa4313f76e48d959b9c970d2c52b10ee304a1b73e92e2b072fd5686883c4c92de239b0683fc1ac51131ae5762b22a86bade2e618a0ded12f954d304e22f897d041aed20772a715573fd3a81605c107482bfd09078f78c904705d2ef34d092f92aab7683eda2ab77f4eb7e5eab78b4e63d07d7683769b4e482068c7ce50662a873c3498ae711a6e842f800edb4e5cbe50966bd08c18b36cad634858fa5ea5536b596617c1659169b5fa8e50a0f7d5c7ec874aaa8adc9bf769cc628be41bb20e78cb9ca141ef5afdcfd37e940e55a9205bf73906a888ab7ef7b3c826ff7cd9cd774f)
(br 181
(pk 7 26 0x554be1696b6f72b4a05d6e3594fa16a283f7e348de16b14327e125986cb49e9bfb6169194faf9cd572094a6d0b5faaa6cfa55ccae44da2ad90b4379595762b3c471a4b4e63def18a1fa11de8a9d07c2d813990d4eaae972bac7e2f9be77d0f697eabbf54f39)
(pk 9 30 0x1163a8efe5689142fa04697fa39de5fc1f2578326ce4e36e91e743f3f67a52a6dfec7c3f2310e5dcb247114eb924392f82db2eb1d98861cab691563f953fd689076f5ad160f91d0c6341114ebac45b93bf929596f36f21db798ffdc69575cd942693e92e0e3650f764e9b234c13156b18bc46287cab3bfad37e9e1b2aae8bdd2ffe8bf86cdc54e86cc3a4aeb3b2b965777857439e31f52843d56b07ce6fc0542323d5d4f737289f2ad4adf6db8d6efd57cc7e572aa8111b6f25c27a1addc6fd13e1634edc112e5608fbd066ca1115ca04c6aee63e314dbdc87c92861a50e78b33145f3bd43da5caad3c876df7677a2dcc7fc13242f8f4e6bb23838fd5aefcb36d85f39abe71f69c7c5b24188ce39e1736d5c52b1f03ae52a0f9cd6b1eb8ddaa797a6d418ad57390885d4a366a992eb2578d768b1f52a2b413646cf1ede55cdfa5ef1c7bee40bede8623a2d56fbb0dad01aa1474422b29eab57c37a05d4228e4107724c5082c5476f81dc77e34af4fded026de9a5fa27b69fae60d28ef2db192f686ae2bf575fe78727a2576c97d5bc611e9fb7e8ea856b18a7243aacfd57c7ab5ab785fab942da0f8c5ede209e9da123e9)))
(br 63
(br 120
(pk 7 18 0xcfb7f7e93ee302b2adf050be31f50c1388eebf1bfb74f18fbac4f748f66c6dd38587bc51cb364902a1bdbe3911c72e34231597f643ef3c590b02e08163d7edaeae0bd51a45bf105b9a6db2077e5f1931f83)
(pk 9 33 0x169924fadcfa32e48c7d631efa3acb18c8957b588dc6820f8db4f31f08f449ad52c3da2dc23554eeb36c10b02cfe2aed2239e1a48f054ff70669f7239555066ad91b4d9434c7d1d11bb45c316aeb931f76a0f106433c685fa4fb7d9e0f8c4e6bb1a4fe110e5a45f5249ad4a029a5931bd0fb767060b8587a0b4ef707ad25e8b5bee2bb0ded91a4d9b905fd14d9e2a76ac2e6ad057672718599241cf2847372f7f1c0b55cf1d2fa9c5a417e8be3facdda02c1228b4da172a776e4a1acf398ff4f5908cecc220a0bd3a6ab255bad159d9d53b30b7b8a0d0937da3484bf54f5248ee7de7ef459bf4695945b642cddeac45d13bd3e43bf5565afdca1628f762b6f5c8c5769b75a233683e63ec605a79be2f0bd8f966b94386ce6d2df04efcf1c615fa629fc3fbbc5ea131788e6fc1f65fdb56c993e814775aedde11e1eaec5bc622255d49326aee4fa3bf7ab0888c56487fbb7782df40760c5e3e93d6671cabf28b0be9586d23c918b540bc3afddee4ede3643f7ddf164467511bf7acfdf71669271ef02c89911c2ebb7bafc1622c7cfd5fb8f18c543b6f4d85f31f6f88e08ebb711cb156e915b6fb995))
(br 91
(pk 9 27 0x720eabb75610bb7c9f5ac633ecdbe9d9e55c2c1fd5dc48d098f83e59bb54f7b9bf720de2307ea82e1bec7c2d553655bc74d4ecf8d572adac72dda110f728e5088e16fd11ce53681220f82fc608b92083da49d3d3561f03d5742b5aaee2cb9cfbc63374ddb7820fda40fcd46264a520ede3286848510535a94c9369fbbe0b435c78cabb9867a815572202e87dc2f716c9d99d9c3f786911a788b4e1736433c49d39b9142a7c177aaeb313e524d085dd9b35b2622dbb8cb93ae0ef82f616581cdfdbc4f03e27df650b64e50388a9dc7c3222f74d76ccc63645cdf0b4a1f83e0ae367a9e457bae4d964f8e77ae7b4a71907dc6a7bdca76c9fd6432508f439abb483eb929fbc5b99e2565adc414b2a9992dbdfa1753c440e631d9a9f420d6461187ce9fd01f8153d3ab5a479b67c11d53707ddc60b5de6cc8aed4b791c167e82c776c856aa6286c9eb18dd17558160e76ede779eff049b418d641a798fb487a0b439fce953ce6fc55c3d6283d9f4296f17f697dfadd179b5c6aa71749b66a77dc89f3f863ab98b6b07cc7cefed1374255ad6b7034c91798aa9aa9df351ffdc3273a79df7e38e58b4ac222b39e7)
(br 98
(pk 8 22 0x3fd5c666a225982ae40ee325f15b3c7d83e0748a0fef0fec57b82e0fb7c2b62f69df054f047eccac9726aabf5b7de422f7dc8b9122f31f6f8acc9e61c13fac8317b79573f856e67487a2b9ab6f9526c25e5d22f26ac596f3b30a17a5bc7a10f49d24b1787447749fc82867f427663f969364dd083a9d65dfa2f0398c0e8150d6b5a5572cb98fc132f764aee923bb79d9c1906a14d917dc7fbf)
(br 77
(pk 8 25 0x1be8254dbe723f83ece6ae11eae3eeae5866ad24d6d66d0583169ef274c9d65bcefa791d8241bcf8e792137c312d411177a6ce3a88abb48d335629d9a9eea3ea385c16ef78e7a11d8bba53d8fd0862dd25d720bc7788973c7b91a6dc15b7a2de5d9b7c72f50f76f2d5f6b20520f6677990f84b2b75b6f25c45726d31f67a9e2d6fa2b7955ef711b20e53dd44bfb798fae609e4e47fbf3cba92ebf13cd922866085bbe1772865f4e522ab5f11cb7f1ecb15ca1f58a9738e315572486df37ee464457db6f95)
(pk 8 29 0xed14bda95fd75a65cab7f8dba37f5caa64be327f3bf9d3490feda227136d5c952caa8c87f4be1639908dd5978e4b754344892f2af92f9b47717ab307fabb6f3cab87f0b4d50ec5f06029fefc4a8be832ad6e6336b3c647a3ffb817e6cb373afed676b1f07e669e717541a6fbc1b363ebf1b6eb5a4db4f77ad70473418f45a86b7c860acf5c8ad3659afc4bfdea787c374f4c7360bfe487ea221dd6b0ad7f6d87a5e4d8ab0abf54c3e419a45e4ab9b6935e308c342c9e838dbda07d16b731ba5b607718bc2c952cddeed74b6dd6f131f3bddadbcf12fb893ecf57db6e931f34993be9e7666918ff54e8b5e50a884b33685b362f15afc95e20fbbe09363d2cc836d4110bbdc59f57a1))))))
(br 110
(pk 9 37 0x21b4296f19495d5682599b56297c46b511ef0197f7d1d3bc4fa2afd1eac4c26303aec4ae5b4381c6b52de3d0eecbbf52a32230efb5728988d865fccb96f41dc6df19525bd92869e037f4b6b5822dea9ef25996c5a4d82b5589843583f896a0a8d2a183b1a543060daa609afc2c835271389e3d0942bf527e69534a152cd1d6e8a7d086cda57e2647269c56e08f45f96c4dbed92fdfa14bc13f720aa66c77899377fda0525f143078bbc3e08b641acb1a7b7c59adbb41b12f53de77ca83c6ca54bc54979581d36f717c1b326a5fab8c7c4bab85f2aee4a9e8eb8c1e4d7ed8453c4c37a3a329b41eb51e85f41a7c586af3b8745b6aecb47554b5f1b7507d229e9a9dd490be83164f45b41a92aa2d6eb8ed641a7cb58de63e0fcb94f0343e55e6c3b23ec141753d6a0db95cb6dbefc7e90aae9b1f8b5d217d6a831f60f1eb4aa6a9769c831b657edbcab1f92ea9a9e0b712f2aadbb50d18a1c0e71bb7b8149f7482d06e30399034720faae7f)
(br 109
(br 106
(pk 3 4 0x3fcfe3d0f63d5f)
(br 186
(pk 7 27 0x255579dcafbccee695f6457381d1d555bcaff511f74b776d7e65cd99c532f494586103a55bbf30beb501caa64afd5c6d8315706a37aaa55ffcafa3a0c3d1bdba716d510f63a7e850cc79fbda6daaf9e1edf8989aa0b7506eaa9db099353da78a9af8591304db4248e9ab2eae1ed257e8f26b4f4167afe7487c82db55d763661d94785f1fcd2a94d54f4d)
(br 120
(pk 8 29 0x5ed9750a25e1fd3f2a179588937e11ea23b2b454a9a7d9aba9e18a654b7cd970c22f55d42cb81a47afe6c9e8c57eaaed22fcbd866dbf4b352496cb65d7eb5a9f04dbe9209b26dcd6d4db55f3c3d1dc41a15a85e2f9b6a4c7bf48f83092d69b6a27d0947afc87e462f523c8f073d1a5d2170be47ab8d9cb87b4f1338862c147a0cbf9b20a8e9786f4d43ba9ecba926930dd2cf36618a8e69198323a94c518ad92f03b7654f0eea92952b97f0ca1dc5f13c86714b04b0d5bc472887734aa908a250f913e2eade5fd4a17c8f8353c4cabe79b461df88f491a7e6cb869db55c2f3ff48d904c784c132b0fed2178ee349b3b663e6d20e9e3cacd5c59b943bd48240a8f967a03a5434b176d96cf5257f0677)
(br 72
(pk 6 25 0x5132826c8ad55ce9501f8bbc26cb7481db520d6638fd49a1fc8ce37e34f68d3e385e1f08cd3490d9d5c8687)
(br 192
(pk 6 19 0x5dd0e0c9a3081a62a548ca1e93ac1c2423b57baa4d22b1a48f034ac150695719f44bf754b9cbc53c8d04d2073169241b3dee7f08e628fe5ed9)
(pk 9 32 0x22eda3c9a0a6d0c7f6d6fb6bb4d48e3eca31eff050163cac070b7baa4d92f658c54323d862cd9eaadb30ddf060c5a117bf44c619440bb15765947447d597aa63c7d8282fa1b0826ef4d04dc7e6461785c64feaae75957792da4ef0b934b101a5fc55207b585658f78fb30dfa9aaa5b7651b617c260740ecbc7d885df044f94407447c4be2caaef0cd0aa43492f97837ed847430433cecf38bf50ab8faa542a9b7dd63e9e013233654f31557197c7238878a1d52cb4190cd2cfe9062d553cbcd217fe81a23e54462e126d12b3510a1adf4390d9e0b7482a940f42a977bdcd9ed06c92ec50582a9e2b77b3c4c95c03a5f2329ec30acd98305fe908e0bb4fd69a483d36cbd0d0deff7b8ac2f01d8a27421874f34f780d17c53e84d97f9a417db6a1424d0dee892ef74a97c174b6dc96fbb5ce2b4359e0a2136c97d6222bb7449773956fd36a0dee0a0b678ac4c86a97787c192ec1cd906f25d52c5256c25d955739352a8f9a97614bc230f8d913e6555beb0a85d41f739352a3b2114cffba4df4343aae7f))))))
(br 113
(pk 5 17 0xca69a4d96d8adf34aa3dcd7e0caa79a57e1d6da3dff4907828272e2798606ebeeb)
(br 122
(pk 5 14 0x7af283238273b9444f7399f7239f79fe6483452bf2a18e5d4f)
(br 106
(pk 8 23 0xeff8f55cab35778abc7be67932bbdcd6b41debee5813fed42535184cfdb3af58b4cf77bc457cdaa5630a34c110361479ff350513ec640d55caec567e9f682725f64b65ccbae6045a196be57cc2b518e6c73db05f82bb4d136cb968b99a60481db5ab0c46712040e2b1cdb20a7a3ec17e087b5f71856ff4d45a4afe82aed538f20c8c287960aec7a9541b1f1340e63e0eed927c144577da2566a5cb657d8d94316aed05b6e331f0b1c58a0a693653626d7ce611c78b5fb2f)
(pk 9 24 0x18b4adbda55461f48c5e53a4f40b89c74635fc87193eaabf6a41ed5e6a0f566ec0b9ec781b2b026c54751e3d2f23a55cf54f31555cce4a3a1fc5cb78720df9039315b9c17aa40a3d7f199511d05898f45ebf6c826953868e8b8c52d0458a5e7986882eb206dd37e795fc876491f02e26cf034dabf74836732fe8f297caa65d99311b221b11cb1e06b3e0ce50276e5bb1ff251392bb2b188452b1211e546263e637259e5115f48bd020906cc358a6aa1679f54a2b2882fb70e12fc99168962baa3689f8f831ccf28e86a9c5ed92081b6288fc6fc55e55762b11e3d067287de8bc6217199a83ba6ae655db27b3b90e254593fa3b88ca510c606ae0bc7afc591f657c9b7045911cf165d6645e835523d7e825617a0b6467edbcaa8c8d3045609df9057e8f7692d6e0342cbd06c50e8179cf8f8363160ed72cf3bf92bfe2fd2e69e26d04bd76b9690f45f02656723f8ddcefdbcae3c1ac7f6c9063dab81f47aaeb5aef231f64f89f8117a0afc6288c5ef9a3d07742548aac52f0f8b76a05c4db3c42f8c7cef8f54aa6abb3da44797cd4abbca0ca20f994ef17b95570be8334b0c55c56e63d25b95022f0be8334e5c9a87bc4fe3985bab899c9de23a7f58b)))))))
(br 98
(br 108
(br 210
(br 106
(pk 5 13 0x7a210f58e831884f454da0478e8abeffd726306163a6cb42f8d179)
(br 166
(br 160
(pk 4 6 0x22dbd6e4b8a4b58571)
(br 102
(pk 6 24 0x25f8f90cb5838fce3e4f10d0e7f4748d015597c3a0ef14c372b88adc15cbe83b1851d05bc27dd9bf357d25f9f65f89859ef327442633ee2fcab1f6aee8e8fe152f98adb)
(pk 9 25 0x8d35625ff43e2c828743e179a81f9bd05cdfc0f82aa8ee6acfb03e97cb5b1c224dfb1f16e21ecc88b98da709244c870398fa6bb63de85d72951fcda2b1f7c4e89ff03de3147f31f778bcc827bfd6b09f664372fb4c6b41d749c5438c53696f1cb726ad596babd9a9c02bd1132a834fbfb5b93eb33b3318547428feaac0bad7fb2a6fbde8140a233531f5384db402a5a74443e63e9bd5d95b877276756a774bc712c4c0ecadf94a0a3ed4e97cb736f171f6474cae44befe332f8177f8acda3fba51de2876fb6c1d78e9ab564d84ed60bc602f6e649fb22a9c1cb325f16b8c17551584c971f852dc1770c97d5aff7c7660fc7c59a392db74f3f7a7ecb9236dd2c27d381f4be6ad8f9366b44bee3e63e2589853fc427ec891d767c403c74a76298d0aad65fef8c735a87053f73b204f8ac81362b7d355ad0e0a9be304f3f69b6f7938a63a05d2df31f4dca9c4134b2cc7f71f4d463d3d2a628845eda0cb1dbe2227a750e9bef22cb2b44252a4b048989e31fad7e099f80a97ba4b58c5d68b9df1cd980a9b7102a327bf9b317b6c1df7)))
(pk 9 27 0x16efde88d6edf965dbfbd16a058a56cf0b83ef451470916a2c9652a72d6a1c29628c483b63b4d9ea7b0c956decf0388f0e443de912dd683b0b3508147951d24afef5164b9a8b4fab5a74ac476192a442bdbc27364dacc1ff38ac9aca85c2591630ae9cfa586d625f3156bbf6fa1a5b83857160ac977594e796eb34eafe3fc7ef216c5cd4150e59bad2a23549f055a6bd6553f05e7fb6217940b1462d374bdc56134359fc45b9b4147f0fb0373d0d7eb9d8ae939ed62b2d73625cb5db98ee2a72eb9d9f3504a7c25fe2b3ab88b720522b92458b48a816322c3bb92525fa04bae745a1c5cebdf37c1457546f89617aa5925c17a74688f7f5866abf9cd7e059b2fe049b40a6aa73dfc9bcf439ccbac61f22de383edbdd983a5d46898c9bdf78a81f7081f1dd987ce4c591c89d66d1b34688147741d91c3ed0df14cf8b39f11fab598eed23a6a59cdd7711572ecd574090c4f7587ed7f4da3b6f719520c96f015b94398ef79b26f6f9d389c52a1dd7e1f792388716ab92b3557775a818def1d7d216cebc957b743483bcf3f4fec0e7ea740ef2b75fc7ee3112cdee166eb0398d076bfaafc45e7f81dd6fd7943a6c56636299)))
(br 217
(pk 9 24 0x571d888a4144df67de82193c44f168a5fa9b4be8767bb49aadfc9f2cdde18fbbac8e873b3222b90452c5356313fa9c1b34685c7d8a7bd6b23bf76781cb73e8a5d6ef055513c6cd9ef79a8c7fc70620ea04e296b8346f7a5bdee2f26ac5326450e4d41c571fca796e2e5de791add3ec0a3efbde39b41ab775bfcda3f91c5e05cb98a5bf9f6714a7f4a1c57236d67663f8d62350c3b98a06a74e2a1d9763f06fc22a360b88b4665f46a2f4d360badc6445c6d636cb7ab788e21c5c350620c579d10d4bf1d85a18e989eeb419153bee1952aaa2c56836289b96fed02f055b322f4899be5bfa2ad1148654f1689e261bc7d8fee61fde392fa080fb5bbd9e629cc7f08a95c1eda3ed07887f5ad04c67b2830bb35d5c2ed9e1747615ce7356d2ed662fe7d97e7f6f92fbc5074352e45ca26196bcbba4263ec17bb25f6fdfb8f84becf0eaed3571f0adb82186173fd5caba6a76b69129cc93aed869dadf77fb8bf82ed2fe6aaa071962ae887176ea0440d2ad6128e13d8c87512af66439121aedbe31ede03c5eae7bf79ba3f55d02315d90db78fb3f65131bbd6b15f121ddf724d56e713f409995)
(br 203
(pk 8 23 0x13afd73aed0d0b8b478d5dd25acfe1fad671ef951b5df9e40df8bbbf0f94aeb1f6aee74382b3cc6ff628bc435dafb8b388fe5d38b9fbcbfafc5e8e3cf7d5389ff5722b7d764af49579d2e8bc2b990c93bf5a2ca44722eec2f726de5ddc8fd68992bed569e71072a8cf17e22931adc44a5bb2fe6ccf074aaae7155c29766371b3dde5582aaf0e31cf226ef050387feb7fede6de070905a78ba6dea2648a4353c978a28aff1456462ca9f8868118ad1092287feb38ffb35aecf7a09b14cc1)
(pk 9 23 0x82710de0a2677f39dff6554f1e6a738bb35904570bafb17b8c45ee63e2e73155415e6a1583a3bbf1059ec902cd4644f77d3cef55369c4bfb771ae4f30e5ca38282ba1d159ae0bb46a22ef8a4e2631ea346def748fb114146f536b583d06cd69ad5c1755dbe7fde798ae31911557b9fc2cc1bed6aef050d17adae73aea824adbe6288957ed5cbdc520bbafbd74b5a6a2caae32175ba1a3ed6b71e723b0afde7791c1f41bc54698dd2cf5ac4cabbbfc726aff6dee3197487f3f13d6f4f08a6a0e29e17f7325d2e37217f7cf5446857133f60eb8a747f827696e9a8c9fc33ee5861ce3dbc263ecf16d603e7f38b160ae473ef950298ec4f31f9a96f0462ff6de3192bef0edf1b2fd5088ae4be41a792a17b920acc4e8540bacdf431b4a51aa71f69b0bf78c622df6acfb0d2caa56de3edbaeb5d147696f3eb8d0d050720f1bffd))))
(br 117
(br 144
(pk 7 21 0x2b23f7c97229656477f98c4bf99de837d9048f4b8bf937f9cdbcfb3526edc26d3ee3f3765cad82483dbdfee36f839de15ffce91eff416df688b474db7bbd9e5b7dfcb4bb430aca477dda85fa10fbf6f7fa948f2b1fb8229179f9761114adf5)
(pk 9 31 0x5caaadc442ee331aec5adf7934f3c9f595ca2e91321a6dfa071fd521d25e3ee85e56b07c6202b36072874df377aa4d3cf057cb9d4ff0441eb35096c5290d99d68495cc3ab8d30affcb5b72dbc7a62aae0ee1de277da25df3a6dd71a3bd529af155d3b22ffbd571338a927f76baa0c23978ad57629f9d21896d05b78add3d47e1fa38c7fe3bcdbc5efd52a7718fee95b8a50c7d15838e4f78ac5aeb5c81c1d06cc7833aa86ae2881ce962ae41ff2ba145d44712a7ef38bf6135247f419a6ff03ae5363ff92e57686bddd6b1525d6adc7f2183a294db6f7fa7dfa7e97b98fd54b6fef3257654afb64cc971f95b8ac54f0c9f115503ac45f8999376778de15d08265215a3613730fc7f5bfeacc0995b14f209f7bddbbaaaed6e6983ad1758a66cf14c516b9dfa29759a9d41369ede517ebfc7f042b039b7c13fcb473a9769db35145d486a7295d0ba30f7877098f4139dcfdea12a7ab8832b075d6dbce6074d4e29f7fa6d492f8f))
(br 90
(pk 0 0 0x0)
(br 110
(pk 8 25 0xefa9a74a97f17a1d74a9cb8bb04e198e7f18e640e9dc960ff1d9b095fbd3e415eb4c6d4103752415e81dee3ff10453fbfc1d65cbc3b83ed30aeeffd00cc1e3e03dbd10a5bdcae8ecbf85773b925b4344f8afcbb42529e895cb7061a7fa997cff1ad764aea9ef109865dae42bc762f17264520d615424b8fc5aea6cd6e38d08572b0380512328e96407f2599dfbe02f15596eea2bbf12e5bfd17d0aa60904cd6c350bf43bb9dda833fd3c5ad595c4d6b26ba23ec1e82a94d8ff57)
(br 106
(pk 8 21 0xfdc7d25367cfbcd37cd349b828320be68d890ee09f57ad722d0bc68d6a345da1b6098a2d1f847c1db30d722daa23c4aacd44d44f6857360ac9f492f2e7c8fd46d352fea4d431d56f9587f838947c17393497149b793614624def0b634415f78be0ecf9dc9723e6260a7d762defcca4df682a50baa9fb418bcfc9a9f382ef05218c42f4e117c7ea15b4d36ef269031be69e23d86eb57)
(br 217
(pk 8 24 0x74cac6968d254ab125fe77c12d6133e9142e43f235a8d1e24ee03899437e2792efb2bb0d68372f8fea96efcc823d098fbde1e6378ca8a51c32130f8520520f154995293b8b92b556880e825aeec9e6de8e03c3bfc5afca6aa946d68ade85d3b9e393d060affe92f3c8fbdeaa3f65e0710cc9deab81d44ef618a6ca224532dd6785cfa6193bc1a1ddeb7f14aa89e10ddbfc8ef9f512a5e29527b43d554d3bc59aba1d062903a090ff376e5c8221c188ef9f788ebb279d994844c827b7eabfdb783aae21d455552456de7d55d3442e4323be6eff2ba5da08bbf9f783e2f09a83bddbaa9f9d2adfc9a7793c9703e2e77a380e52eb4f)
(br 210
(pk 8 34 0x2ae828a9555c7ed8609c768f0347aa4be7c47bd36641f73883e61027c61a55ecae55c6f5880f9e9a91ffa96f254c3186c719388b9144f3b30f9571341b145fc13837e55d05346b48d4a8ac0e32eae97ced405ef416d6f86df7ec520f12d7fa5547bfcc88f4a8cafdb7b150e71fdf25e3a4c52f0c7556292c320ee930d355acda3d527891a5219cf18b577b9fceae759464820b9785e1f01ed4c73166a79ab847bd7411629df1eab81d492aeefe3da2d107dd3e39d99b31fc639df04c3f98f7b7b520c1f21b6f9207dd9dbf9e3a68bfcb796a293a4c87703bf5044c5f4f)
(pk 8 21 0x7783eea257f993432ba438eeb73bd6b1df7633c56e75c6ad4babf5fcc50a3de62d51fc470bbb54f2fe21767975def14ef5f65baaa55314f20f7e4d099deaadf0bc79e38bbdfd636d26091e825a3def99863fb2e831f33fae9b5db5717f1aef32eba71133c97a7753ca5ab7d8baef55098bc8f3277d3ca40863d579dc6d78e46b146297a08fa87c4a51d9269c72e1fd74ebaa2eaafcf2a2185e0e8702f06fd0d052fca59e6de0388bacdbf7322fe7a22d248d0de861921efc78860c9783a1c8dfbb3c7723c47c125f1346cfd8f5c914bac1f210c8bcd387a901f2e254bfb44741ef0a4e9323dccc100d1dc1cb7f2f2a5c40f1e148c9fc83b7a788226c501da492286f4d46cd0568b3cdaeaf9bbddaf1ce22757fd))))))))
(br 189
(br 70
(br 108
(br 192
(pk 7 25 0x25b417758884d6efd2cffce1e78ba748acb25db7adcc94d5c4812b2748c105c2c2b38c1f70baf34dc340987748568a816592c45d6d921cf423ef25e3cd0d1e70e9a88f247fe7a08ac8acb75111ef78c9719b7c3443575b2c1cea5232d0c9d408d4fd88ac93bcc90d60cff2f1485)
(br 203
(pk 8 29 0x1dfb7add5305a09c73fe7736f5919174494263e50c1f1f3ae0ecffe48e9f3b63de87b477b49b69ee20b22183e5baeb1fbdb3090d67be6b31f419050ce35d051652b8999ee2215b83edb1650685661fc834f20fbc527997f0da16baeb52f863fe5075f016ba691a50cc7cfaf20fbad04b6e5957364c632296df399e79c58dacb31f551b7c83e8b3cdd6b6dc6e65ad25d0e0f82ae5d73636421ef55cf4173190e45ceaa2cbacc9e4ca31f9d395d7ba166ab9e32afc187edb4bf8caff6ebadcfa855fb8d3047ab59b273f12f)
(pk 8 26 0x3ddb4db36609669b1ad0d3fe86a48bb3a5bdcb091796f79dc671cd4a105b9c250d2cd5f63e22f126c84eab23ffacba2af5ff8eedbc24973ad7cc7d062b815bd2290c698b36c5e3d7f9179143ff961319ac73eaf32cc6ff9750982869c623f0e79ef1f424c975a96aecb204aed688ab2408ac4596527f9c721b6c32d24ba764265d459feb5bd77dd8418f576d5c85f190882d35cf36ff41f2744c52414be2b1430456cfdd1a426d90da26fde2348d335ed1fad9e72ded7c1b5c7fa6cb24b9ce65ebb53507d9f424ae42017574d5a5970beb5975cab910bc70957e0c82872f3f4574f0c6239eed25f17b8a6a0b79f49067244426810d4bef5153b975c61222ede07ff3af9ce575ac9b7962e8cb5f204bc54e0ca138ee2b5b690cc7cfdaca7fe6b57dc67ddf1485)))
(pk 9 36 0xaa0bcd5d479b983612b518a2b2f1e6654d85e5d2d8acc7721b5e62b751fc1b4dfbb9c0af044ce5297e90535315b2364ba7a2e99fda59a6dfb570b36130dd2e75f8bcc52183679a0f11e6bf0a82f985cc76fbc8c98fbc6546dd216fbcf30b54deeb5710ca089a6c367fa17c13756c82207e2692eaab358feed192f3bc79f571cb9de32fd3af1e71e6e35718c2f7ec175434b632ef55cefed0ae2afdaba7e9fd647eaafc4f674e219ef793cddabf07caa86090710fadce9b04c2bdd9e9a9ce9e2fcbd3573aae27c4ce63d14c784afde8b4d98acf34a08fe9a9ce92db1deeb27d4a32836ed74add063d2fe0a7cc3fb0db6329d6144a2c699a9619a243795d7e83eb453bb89c71c713e1c77aece97e9dff1ce9279a79fe472ccf0db570c7b6cf116e9e6aa3d7e218211db5cd07d4bf62843c1ea5d725572fe4b2181c650627cd4133d5a90663e5e751fc5686aa6652afda9b2a9b785f0e55ca5beebb0b957e437198a8f5c81c6537fa679d7c88b95cee33ad4d720720959d69eb59d66a629b7c79d45f7ee95aa93c4528adcbc53541b8d55b20b5f))
(br 91
(br 117
(pk 8 20 0x17fc9758c5e7752c8962edef2d34eba9d7cedf528b9bec60bb7eae1f6e323aaeb75c92c885ca75d52c1af28c5c371ed98f15eb2c91ed685d175cd84e523aa9cfd6b95ff78c9cb049648e9dc4f52ac2562dd3a3edd5d2a54b277ace1efac2c5bc9f2c28f813879665b7d86f49f2f6462ad985fc8ac86e39becb795c972dfc5bdb7974626f959cfc662fccaae708fdcb942e2255d4a82ef18ad59332572e7159642fd4e52495b)
(br 108
(br 102
(pk 7 19 0xbaf6d6adc6481075a279e5110c9cf1598aabc34f265739c6819d05c35dd2fb7922f1f01d8f902cfea0c88f8ee86b8c6b425b7b9d57377af58451c23e4102eae7998fb0cb5d95c71b0e6a7d977a0a18ef99f5bc3145db)
(br 66
(pk 9 23 0xef738c823e816ccd4dfa78167db8c440e2b3143fbbc966c94fa9a6a62b3e08abaca6a723240b07dcf326ae31e7d63cc89ca566fe591c67bcee4868398a3cfbceaeff73ddc6ef170cf3864390f0991ddf573ab6735954dd871129429550c0bb7b8dcef710c17bcb7116eb9d8a11f5c9581efc638e4f37bbbc4382097c4ff54931e74f2bed4adbb5a74e78b923e4132c7c5e0503a951c6ca08445d352e557cf26b4921acfef2dfddc540741e33dc479ab8c1aeeaaecf7785f9c65afb2111f729148675470c4ca2f5fc31414846f90b64a5ab8461c56dd21935e7718426549a98da6d8cc14d48ee77b81dde160d5ca2492df86a527835798e7de2143462f75249ca9f08c1b92198aab82fd6ea2299239d4ac450709f7dc082e2ae421aef91549324dddb3a50c9de312c8a818338d07e76fa1)
(pk 8 25 0x6382ef2cb11f21b967647a0ba38c7bec1ab949ee20b1eaae0a2be727656504f321a7739372e313c0f6e6582e64f3bcd282f02e1816bec2bef3211497cfb78db35939c8f9ce9f0adcf6e6d9f0ccfdbc86418868a640bf3ee864324af9f8cf3084751781729028a40b8a5bd109e8272c8772f93ad3b7ddf99ee77939496e677990f58a4ee5902638cb3e089f39106847241cf36d5c8767bcc6be39d2364f48b7c3c5488b7ab9b5a8a11325adb45ce59276fcdbc1c82b0f18b9e955c2eefdb320d3e7488a0eb5abf0490973c338c8b6f7536f5c88b6c8265158ccee8df22d68903914c4b76de862288b3a0fba4b7a657deab663127dc659203b37c8f852fb0bbaa951cb5a9d13fb78cf2906436d93bd20aea47eb13)))
(br 121
(pk 6 27 0x5d5f85deeb536a943bb75d2cbb6f21a048e6ef7b9d3547aae2795427d59e4e9085f0617b64e6db)
(br 192
(pk 7 26 0x1e625d5ca092f0b99656312e85b41890708a7de4c662b3c11f27c489acbb82e3574bcb2e8d2ec380fb78150ccb550bf1a6a275b27a204bd4f6de433159ecba6a8da481457de15bddba2f364c69ab2e136deea5d2385f9d1e5249eb9)
(pk 9 26 0x3645242f136f43b23217fec101cacf1f920915f8905a4fdcd615f39c4e433d46cf95515272ba15f6864c6e754bf4d9348fe9b41bb6ae41bec92c7a12eb5491b334f79ba11ef0148d48a94be48862e30c1f1accd7e4ef3154f82fd277cd9375308f69ee0b748fe82a9d08641cedab99acbc5b17f1799f312e08f48e1105ef11cacf20e1717dee6ba91de640e17593bf9d49a79021951470d8cf264d5718eb03b796cb9456e8b8286ff7c79d4f481ad99e3d0bc8d212c72d696d748853e0855513d7271ede1945eea44173cf8fc795d45dde2b5c91b5950bc72eab66f25b9e91ac76de278c4bed6c87c92fb5b82ba96e45b78f463689de31f4dc6742284a3c9f1e9113c62195b08f7b8de4b095fcc092211ef18a3549553927a7308a6a2b41390f7891b2f02c79b7a189e115566b174b047c487a643d8f71915ca528f4ad35294289ff25293c1c6e8246adbc32869617e70f3c8f34f691a43c0fa58b3973bc33e5e64702412f3699d1a667b97ca92ef3272f18886187b4b661a8923fcc3cfc87d9582c7873a53cc6866923d74986cb9b5ee9d873bd1edb52aa5ee9a8491b570598dba6c83e4774a779c728d5ce4fcb)))))
(br 113
(pk 0 0 0x0)
(br 84
(br 117
(pk 7 23 0x3d2be939aaef271cc6aae73a56b4e66355b927dc92aeef2217049728f6116c26dcef15aa8a56eaba3c4725dc96eede7d0bb9d2c9db440938fa6c32ae475d17557eb20c9e790a6ae79ef5f8bc17aaa78f9f9824114c78e3906af58f9f125958976bd4eb43)
(pk 9 39 0xab8c7cdab7bc44547cd304522b08f6ac675bae7718979e7ed50596c828605c193a2b73a6c9d22e32181d1c4b79ef3ada8aff561816b7a1f13e34c1191ced9d2b5ae6750b8679445dee355699e905e42ec9b929b21b7d0d325624b8a44f15b6f5b82c0e736d9de8ecfa798a2aefd6f9b4c5410390ce603e9a1c4f6df1556c9de7582df66b55f713e178f11e758746c4f07e0ad536432d98a53c1dee6cbbefc7963e31f32beddae4a9edf21b8d06077ba6c828e5b3151e5e364478349209078bbc282c2b525b94caafd60a3c2ef9b9d06f738f7b8c8675b96fafb039cfacea82ab8c86b2ae7217d7482ea21a1ecae595db2639e76f089499e56793cd95c1cebd6df1158a7336f75ab9048fb6753d13dca10fe449e4c7b79e6056e2eb6c8972b7735f65f7d67575a39b7b4db6278f50c87629b7847aadc7aeb285c58c4fab81cea73365dedf0390d364d62238f57292c229039d7c95dad16beb11699926c72042e3f922b4d6f609e5b238fc625cee279b6624ab94afb2ae45471b23648b988e0e03d3c25909640e12642b25d02279158a23f5f484322a3857b))
(pk 9 29 0xf463e13d728e5b5d17fd65d2f115ec7bbf03cee8d13c621148215ec2eeb2f66b2e8fdad95449caebdb196920d3a1e5fa19c703c7bf308eba0f6fbe629228bebe4e8cae43d17d7c71c2ba5b62b4b2dd2e8705ce3aa4c62b7cc05479d6f8cede38e451153eb0ba4e9b5a2a58fae87738ae73c12b97b2e4bbca113ddf8f60fdbc19b75917e9d07729be972b36f7286cb18cdc8bd529aaaafebfe4b71cbe4c8bfbaa0add2d8ae3cef21c3e3d7e82eeda7cb7fb0bbcdba176a36f22e86d6a21c1b5d41884482eef47a1de64798878f3679f63e61e0d8f4b217e25516c648d3dd234a9e06e3c69129607d1c1885c3d571923f58a9f2ad6bac21470b8eb173138ef62dbe64b4791e2e55eb2cad49aaeba5e3978e34f5abc8c535258bdd68f07d9f7e23ca4db2cce29ec4f2eb2e59189b4e9cf47884e90dc14191e8e869b2478258f844f4b7473562edbdd60ee29e5abd7fa85631dcbe69dd3a22b74389e7b81d1e0f2f2e5deb10588b8adc86dd52afb7cdbe870786ad90521ea8a692314b9f2796906dbe474ec96df309ef9aea3c115b1e8c4562ef798d610b8a5d62ed5d9e0f9ec43d4eb438b)))))
(br 196
(br 91
(br 158
(pk 9 24 0x39505d43c3c57458bb4d4209f913a268e31f24d3a96df12cc7e71ed027c5161045ab141bc89ce89eb5a2e8680bc55286b7d4a7e2687d507aa48ff894506476d96613cb8b905e5691cfac52d5079c70552475cb9dd6ab98e34558d6983f132f39bacd239d08395417e2e771b86472a839641605c3d8c3fa90bfac0fab81f494e955db3655718239f93f9a64d4e2c6b98d41bdd053a9b34bb72dde0c4ab6ba131f0aef147d9c7041bf7d724f83502f544c7d91597392b209d287b571657a31dac0bce5bf193b2e702b1f72cd789c30ae6973b750d0b1cf54a25ea0c8eab8fb598e2f1687dcdf2af1ed0f73589f55048505f78076dec6e909458c56ef72cdba06a14a507aa5ca18450e92b895e92b71eff3af765dd3c41aaa8f5d17543bdd0d2105f540e833605e706adf0bf180a97ac518f85dd6437240e81d98a23eb7524892e88150e075ecd486b8c420731417da73aaa6adf0285d369d6ff8a828befbf7b)
(br 160
(pk 8 26 0x459e19b743ad689e3109abb97a73cd48e0983a0bd94ad593ee72d83d048e0711e254db49a99e45ce2e13e50d777b31f368f7becf36c5d6e46b3dce328d9109f06c61142a8e8297a3ed5346c162ddacda09c141ce817e750a77b402c2b8a3b584bd4d93ef63ec72629b53a4d31f76a367f0210fe2228367864210f391b7b40f63e8db99e6a423f3bb5be9def13531add5dc9a9fd066fe7a090aa759e6d1c8584c395e8426def1b5dee7ed7b0f645da8263e9a8f62d52d22367a1ec696bef058f)
(br 186
(pk 7 24 0x8f01f881aeb09babdd494e81a91485669b25ba56e7132cb1123b8cb73a7187b2ecf3a76d025b96b0f8d1fc21eb3c504d443ed6e6378ab5966f7a108fa388e8604cc83973ba6eaae7b3588e44f76fb26b71fc59cf4d98f8cddbf7b824d51e8775525d6e60ae7)
(br 164
(pk 8 33 0x5f91f17a60a3f07d610ba74438170d4d51ddf815b56b37fdcbf6ff39bf066ad662f66359e730550a0bb918b19561ce1e78e7ab05fb59ac17c98350bf39cf7d964a5227398d140eb568b05b3cc6e76de23be05dd6beeaa18dd2c8d445c37259306a17585aba59a9cedff70a2dde73b6fc1747745162cf3c0a45ef363691c35834231a74628265ec8f0582be69d0f0340f45d882605436fd05ee8dad6ea3d5481a4d5883f2e3d90b7c9ad31f88fa34b21718dce596fad63fa11950d0adbca29abca6df3458c704645bf739c7e8e7bf539d970919cb2368b014d9ced88350502a3d24aadfcf22e3c0acb733e61ece897d5043c6d05234f)
(pk 9 34 0x705e0f6581c7f4f6e8b2a1758c43f075491cda3177413430cad85f49e2b5b3e09b78a49edd167a8fbde0991ecaa562c9b35f194f4d2a40b71c16305b82d58fe63e26d66b64d52f76785e6a3dcfce3dbe3c07b59e3059eb1724cf501efc5f6f1459b903b7d6be25fbdd02c6e48508bf1059a5363fb7e7562cf276a4bf629351e284cbe6696eb7d063d4eac49abfcb292a565cc554a6add418f4da173dac4c6bf7bf1c38df4ab2e8a6c866d2adc95ad0d67ac4c505cfe632931e23c1d6c47991a93407bf38a3d7e8bdbc0727867a917729d0c5326347b3cdae49357eeb1e96d0617df0b266a459e3b71067a3126af7cb3da92eaa9732e4dbdc63d91e1cc5192882fa1db29fc7cdbb910eb978eb583a59ba5ed3a322fea01eff74df8f3aa1c256e0ac441a13bfb7c9a4fb92dd20ad905640b7dfad6414696ea53531f12a5cc88528b4b587e1d6eb93cf536cbd1b4097f4921887bf9d2e62c13d67106bd6224ae0f9936c5a8edd465c68dcb9c56e0b3c7b5097a63ecf1e9fc1e2da6c86cf0ba687e1775a362d7511525c47a31f9d41b920f2696d0d58b8d9e3dcd69e01cfda71e03b9aa6a9ee15dae7)))))
(br 113
(pk 0 0 0x0)
(br 84
(br 108
(br 166
(pk 8 24 0x79038e3968851ba60ea2d6892e43ede793f1efed37bf7e1fb144f759e53ab2bb6f40f5191b2629178c8d23edb94e37136481df314d3b7a18bb7ba4da39a6dbd23a51c136f6ae718729f6f8b73d3687f225d15c7cc7cea3567b744bf0cf3612196e113f25c0bcf6ea041c71456d99b2ea63edd71f58564e181c976490e71f2baaa90d732a08b8f167181ca4e93490dd4428d4711cab8c88b3d540e95f2279b7c590efb115b66d31203b6f4d96872e323a9eef36afdc7ad44a5e21743f57488fb61163e31fe514a2517c6529c645c331ba515395c6ab38faca509d313a446d10f153c7225df967b78dae33136f22cd96ee34318dee5238a1f8c3525b866298fbac3676f778a4ff7ce321e96a9d49e36f1705a3a297798dd2a5b901a1cd5cf07e352383dad)
(pk 8 25 0x22d3b549d07c8e59f73dcb22d27c2d0d2ac970510e1643fb8176e2902dc9cc9775abec63679d6b11679b4a25a791a90c25ba02e9a388f7223ad6f28a24f758fc0d77e2caa2d1105cf17f060947679f4a2094571f408b4123514a9fd4f221169d71652f573ef3cba97da7d3aafbad2a0fadcc8c6727bed81f965c663739b5b6b5fbbad951b2158a37efd2bd216adc16db3985f2cd6b0705f7394215c4fb9fdd5447b918d2c15f7d6b0388a15b279328686262b8c1615d729d074e2ba495d1dbb55f6d3aa5c17fac4b91e202b916d285dec66d89e0a2d3c91e2739903f17dca3d74b6c450d3682f162869a13156bcf2d70608a7dd2b0828a42e7bf8673c8e7357))
(br 158
(pk 7 31 0x9505ea863f0edf412f4358705ac49f5ad64b30429d956ded347297dca5e489e7d254c5720ae71689d2689eb917aa5be2393552c2f2abcb924b0bf3a69437a8b36516e2c11e1f8b18726fcfc1cf2e61fa7506aeef)
(br 109
(pk 9 30 0x2ae956ed7cbd03b49e2cf739b5623909fa483aea527882935578f06435070bb9dc6222c8b20e65ab62b9dd6171121b8cabb6f1146ca7a23f8fb88f07291493d369348f836785dd2055d158b6dee474b08fafed81c9a3de3cf61506bcba2cf755de51d91d620bde39c64163c57f6eaee2a4b8cda97c39699b415c6ef2ae0a6d03f1ed2777165c960705bf3887c5e83532dd36b8deebf9d3cb881d165e3244328849354a0a0507294a83e5278bcba561110ba76a8648f4e83585ef03864e56e148591dc59f4f1a7c416cf5adb606832b14d23490aa9b69a03b6ed679d334d0ebe558f3cba2dbf7087c5b417c7c6c4bf7828b8d54857ad595534398e9c6fbd0d66933d2c46d56eced96b5c502bf10ed2471f13481cda1f234216917d3cf70cee9b5c62f2afc4390567434908bcdd23936751d317a4071b48b7555be6ec78a48662dfc1)
(pk 9 37 0x32870f4724459cab9cb7d56225ad146d161943ba7cb7cb643e22d6c392c9aabad686b74f2c67d1651d74dc87342e7553a2e4b8bc532b19d0ca7445628b29157193eae5ce874a96c8fd452b146d0612a21c48ceabf7e4e888a7b41271f9a7865ce23de1ea2c3eedfdee56fb8c5232db43aa98f9163cea5531c17cd0d1692e1773f539eaeb94ab8e6dedee36fac25adcf2cae8a432fd1d4f28a6dd24ec5ac48fefeb14b5f3ad519749150e1572125b9c7bd54a4d16a3632eb58b8d07b7ae54f34fbdcc324713db643bc9a54fea2d2698c97759459e1f102db82b96fbcb8c8e31f28788cceba245d3c836b5891e5269a19055feb2d978b5a55d138c16782c5259bb4afb3dce29416d3b6851eb15ff51c83ec508edc93e43529f5be2def6997f4db8c4465550e2f758538a1a5b3e8fa6de462ce2cf3154f1e8bcfa8f58f523f9dc6aa08c5a3d04a42117a75c6a5314a29beb38991d73aed2ad625153c5e1f08f0654ef4d3bdcdb60bee0709a8b82e243b6ad6297240e86b3ce63d46ac5b6a113c15da62a3c9da7abf49))))
(br 108
(pk 8 37 0xece745e5967a0cc7d6e3907c9f6f9fb28b4a2b97c49211e978e23d7c45b449670d0c27b19ca2464afb8e74e4d0516a52ae4fadd045b82c8a29ab88b0489b2ef089905cc50d18c473fa9cb5475630553db6f1d9e75390955219c6ae149908e7a8a02dff79b60e0d48bd9b7fac36c3de9628486b2feb441e28b8ef1c3169506451ec82c45689444efc31856883dd2ef411c91416e23bf2f51c759adfc62731917b929b556f90e5403b1f1090d4f4359e313f6f76fbbd54226557f20b267948e77e78e9f3be631ee656f9ad5f0cabe3d75b8e77b657e77854adc85a327110ba417633d45863e5d5570b40e4f05dbef2a7a0dba576f)
(pk 9 34 0x1571eb1f3144fc79f3cf1c74d65c29dd4a8ab911959e628c5054443cd562b731f194c50585e0ce2423ae9442cf41a6a317cdab4a990a51d38a628e5060b6decf714146c55cc7d1eaa833519495d1b30ac4629657cd2ab85f35728cb6f38891b30619038435f314f4364bfb48d8a45feac791e721e0b9d45f5f1e8e51edf148cbac0e8af7778eb479681c8a435b8aab70f758908bbcc9369e11f2a299adf862db58b3c95cc54119462b484a0d1c113d9a98aa521b7d9e82aa831953ebeef4d8ca1dc3d41a6cfdb3c8a2f865ecc3262bec0ee543f926a6cb3c624baaeef1c8534f289dfb789e4323a6e2c0b55f77a435bad688424dbd359e47f7879457e476dc684388a6bbd06a7879169218dc43d0bfe4244df98bc3d65723945cc57c5e95268c5042fdb0eecf0bd6cc5ea4546a9273367a40ba0c962118f57498d0d6fbdcd9218cb3ce6eb23a6ddea4dc8452f09434955b134a5de0f168c8e55b5891fa957adb78e5579d1574d26a079936555eebf4793bde5a77dc8a34938a3ba429de1f)))))
(br 203
(br 91
(br 160
(pk 8 25 0xcb32f9df36de173482eba7147df646fa833c794b441c5d75db0f2391e21ae8e2657ccf42eeabec3d77b8a3a0d3b9f96f36089e81d7d87b1e267385fac5981d06f15d683d3663348fe82399d01f6eeadbdc51e837282fbe630899239cc8fcb4ea6de6027d5d6d6bc50b1ea05de391904d9e337d910ff3a34efad6eb2dd3abed611b472b453a1713e2199d92fbcb2941c4e917982639678feb582c38f4a6d758c486cf65a88d2cf078236f04ede859ad963228bcd8c34a157447a9d10a97a94b6e9b470a2824472431442badde9d5d3bc1adac72213a4179e23f14b78c563e77b)
(br 162
(pk 9 27 0x1b781574db36f39b4816cf8746ccf2ea399e429b33f3590e9a0fd35c72756c11f79dbc9bbe443fe206a44254a71cc9551fae62c529111f6f589923f71ae7e63bc8c7961755b8fefc7b2ea6cbf6b497d6e05769b2f92ff2a3aa53aa9e0bf754c4d6f726f793bc4cf09225cdf6632778c63f3b955d4b6c99937ecd610bac780b9d3d9cce3ebaebb78d2476ee71d023175ae3eb164d4a5d5f83e78a98c256eab1607dd4fc5c2fb17aaa9a3c16b12adc4865c93bb1db9450edf18e23b796c0aef6df3a8b19e48442e692dc0ba5e36e9925fd89043c878f3897738ede5fb19b7856f9b6836fa857e220f7251f9e0fedc8a8db358c452d9ad6afb4787ec96dee518fceb74b6641c1a43ec976aa68b7177b892e48898d7e508fcf63dd3c245adf9e9835bf3de3650879a71e69a6db9c6059911479361c6791b096c7bdf13a82bf6926dc845f347cb)
(br 158
(pk 7 23 0x1a7bf9c6dec6038a30f05c641b75298a11f73dd937e52f681adfadc8673769666282b9ea6f6410f5887e7b9eedd7305d4e63158d6a38fcdeade2c7a263dc083c7f0b61e9a31ae7e641bf3c7eb22f9c75d5e485dcb207835d6e4f782b96609c12db923f83e7788c68722ee45fe9d538f9fcd2eb1f9c76cb1ed11c7e3d557b0142f9c7b9b2f)
(br 166
(pk 9 22 0xf6471c8f6475d05f423f9a62f46c0f4eb2d348deb30f891c633b2077b524bc0fcead4cbd32356c9aef1cdf85f3ef41f97c780e316fd1e0a28d51ef8cb6ba3b217fcce24775790d64d77898476e35acc7e577b77934b6ea8dad5962687a7dee5d9e2fb219448ef617a36043f8db7e228f2daea36b51ecca176fd1e8d9c7035c427de31c2fe5fa4886e57946d49d31e3bde5826ea321a944149a38fe5d65d0d85e8d79091c964ba7b0f15c03aea92097913238c5d4c30bf951aeb6982ecf0e444e38d5bae231cfe072fb4ae22a4267a39c58f9420b2e83bcbef62af2ecb0bfe7b602f3f91c86b51c85a927e4d1e391d16161ad5356f1cad45167a3c6f5d0ba8d8ca8d1c8587a6c39d34eb2ca99b59e3931f1c719072844d9ac2bbd9efde4388b26d5b2dd69b5ba94a50721b3c63b92d95365c7b7cdddbefc3dc384dbe1bc86aa075b96c65c60a63b6c1e39cbb48146432f6f206f3faa055858c0f65df62d9106f3df59b797ddc8b9728e1975f193a3dc08172c5ee3756985e9a6d29573e471fad7e3dcd91cb63502e5587e5c1a9457e0f7bb2e6def1657e172e77dca52b68c486eb2687e7b2c88b7c291dd43f4f)
(pk 8 27 0x224384ca136f3f1e3ceda67ef99e640abdf738f87a9d39f1eb377265f6e70d4142f4a28b3c2edbd34cff98f7e705b4996e4be6cf66b239a61a458a51d91b79dc9e2c609b9ce71e0791f96174ea2ec4cf37c28ca942f4f03b91ded1ecb8d216b15d1b785baa94352f59764c2eeb45a9e9b67a3efc4713bc45c4378a0c3cddcb196170d5b7f14db19cfc939e2ccb325f6ba0bdfdcf78bc0e47bcb141ed7f722eeb70d1e71df75584ef0b79289d716779f81f7d9d74a6f9164cc97b9c58a5baa759cb8c50f1b7)))))
(br 117
(pk 8 25 0xd3b738c7afc5cc95857671e7a0df3dbccfea207ab196ea21a8440e39a51763ce4982cbede3f0d77c1a6ec1df4e3fcae03f24634788949d59eed5f6c98882de4a233da6ec0e093f0a695635467dd98dc91c96ee405b65579cd303ea48a4f68ef2434ebac29eae4a1a7d738f572cf2dd3c37ce7a65df26986c731cc7762add6eef9a3639c1a04ab490a5ce8e524494feb47a6fb9e3c72f9431ecba4721f59beeb9d12ebb3fef)
(br 108
(br 101
(pk 9 29 0x1c57daecc90b88fbddc6130e5def88f365de7df88806e7d520cfbd399d2646905d5c43844cc123bdd0d398739e41aa05dd92f9c59fe28d3da1c8d6eb4eab30cdced8d95ad55c6f7095c8b3e32a2cf95c47064e54506f731f4378f83f827d36561209b2c9b8d1447c86df4385cbf120e2f5c459d5cc7f921ecadcff6aab0b7d9370dd4c925c24c61952b870eb7f724b7f172ae79b6e3eed1c98dbe0ec506af73e92e6485c0e9b04df91dc97539a1acfa797eaa950ba7482444547ef02ccf3a76dd48643a3c11b7041c678ae5138e9572bb8fbb57e833f3a974e96d6deb7f75abf4ae5faae3582b91fbc5ff925fcd89dc8b7d9541dd58a76b3d2a6decf41a7554c7d022243316fdbe31b8d55768690c62db4083b48c96792ee36df4f08fc4c7d7eef1967b8d4f556f866efdcad98cdcd95c6d7baab3ccf825999e726dca8b7bf71afb18f6f7692ebb67bbcb34fbd55c730e2091e21891c490c1176fab7d0ee33a89629c5dee3e570c7f891d0d2adda71cf25cb2365c61bdc4975c91dde314d39eb7f78e9d07efd6b12b943076c3f69a196e6791ab99e722b89dbf1cbbd2aaa1262888739fc9107dd9e75bba7dad)
(pk 8 25 0x1b61cdce4ae395cedf483a06b412574d14efd669399b28abf2fe62b6f07ce38f4514eb3c6d67b491abbac0bf75caeccfaa2748b078b92e714506f795045e3b6b59c6544212315540b646ca75037e2291d7f0d2ade21db09294c4abb99ca8a098375ac5ea1e9d686b93d69e16575ffa91d3a4ec175a4ae73527bc416dfd5ca4739a920b68a6c17f28c3848179cb34dad1399073d0d5ac720528fba9e3641d1ce3e98aaef41238921f4d765d43096f12b7fd36da0c2e6d9a5ce32e4aecb5a2e866df592a4305da236e567736eb666991efb11e344519a22b7994f495df2d104c15bafb0d5060fb8e1055753c17b6b7f512feade72e99d3b6672da24189ea11d44beca2eb007616cd76ef6d9ceed34d15d9090c5beca34938e3d453f))
(br 110
(pk 7 22 0x2fdcfdeb322a8fc4e3c6820ee6431190cf1d3ca794fa18329edf63e53c150e17c8419a7c3431c2deed271f53ce2657e729b0c7d495acdabf558231f6911485dadd71bac7a8372b9f41c17dff24b75da1c8a071c8cad89a11391e884c7c476d18ff25360775a834134d5cef71997ed5d)
(pk 9 27 0x19eaa55d04d2e3e16f24b88e170969db9558ccfbb0a79d72b118ad902bdd8d9ab7e05eae39afe3e5467bca06082e426ddd8451c221740a369a2b45d6e574d5c82aae910a36a241bf33f920d63917bc9e871da76e31fe4b6445e7e2239d7b655d472e41a799f068757d4a62a1a0a32b092a72b17bb8cdb0b1e8c5e490ed965e772be2f9655d11dd4978705093c7a49865f07d0cd371c5711c8464a20caa21172cee4b906924321d1ca4a77ad9ad76c3e94654f469c1239b5c6e3e3dbb36f2ee7277ef36c8a2f23f599fc9e265ca42f071c8a7de3e4864147db10f4c8252832eefcbf17bc9042db252aec0b6cf24128f3d2fd746cfcc0d609c9b7da0e06a0a44349483ad14688650c9a19790a7a8bb9b6627952a1775d50c8a205896f86a2aa8f93e68f04513ea0d62ea4d67b6eecbb0b91dc958ad7bcb5a485271ef369ed3cdb7921b9c2e6947aca7938e22eb6eee91e86b216ac2fa0cf23d6de120e1ce791eed5d20fbce2db57065e4dbd6a2ff1419e462a0c868f2dfce390dd230a0edd2bb6bf9ddc90e5a5ce2905eae6de5cf2ba727bc21ddbac2f54ef415dd3efb3f)))))
(br 108
(br 163
(pk 8 27 0x35b163f1c98c4f375571cd2ae4246447e72746a19f25ec864bb85a0a1cacc08e4cb9deec9ba82ae4a2195fd8f6425c493fdafcf370d14e1916d69c41a9938f199ef306b7ebef9459718f6464f15386b964db97da59c71677c210336e0ae7528d56b5613dc14db7e6db240b3a135ca588aa216efbcf2470f7cf7cf37428f33238704e4dde337d646de70b4e733de1cd5c79afcbfe48c96464f3cd4eccc607bcdd27352b9c7243dff11dee967ef91ccfe2191a98ee45a36e5bd284a75ce337d8e385b7e5913d7da95c426c3961bf03c90b6fb3997f60a4d66cbe86885b61325e447ca3540a19e277f76b56c9a9482c918bc671d844f2ff745939376a94bbeab8f3cf07)
(br 124
(pk 8 24 0x12b921028630b720b3beab8c96779108573d4e570e948d3904304f3f72e7a459146089870630a3cfdefc447243d4d02ed9b2fc3fa9504282dd6dc1e63f8bd571a194f5c89bbfef05b88e61a0a5fd35325b4bd4dbbc2b86df11325abf1416637ba1a2ef52c84cb9325ba22df5baa659df81da79dfc4b7eb4739e1c554ab96adeedd111787feb50d4dbccb354c16e23909b983ff13498c2f3571b7ec520815c7c45541617a55acc564d531cb7cc6a7b3c1c6fee835128b16645d685cb59f69de7)
(br 215
(pk 9 31 0x8842dd7456b0a1f6cb871908b56e37591cb2172a6c61629fbf1d1d9ead7ea555112ac15e3f102a6d4f2caa621710bace0b86ddb9525163f0940badc921e94b3042ab0a710f2af44bfed2966adbc55912e4b20ae4a6af15d13199097d8c466c0a9bb5f793520d3dab0c8594f9b769cdc939016e69b23a1cab0b82f35e726aaa0ae39e02f14d47dbad8a03ee53603ee73c5aa3ed598fa9ebedbe0b54dc63fb9c730d38c649a82c72c6e249e2a22e4a1a55b9ce6cfb7155be2ee4aa659b2dd6591f622b708fb7ca9d2b2cdf65b8e470bdd996851b624b7a51f6ed64dd45a16b6d07547f6fb1405eb711118a236e82dfe32dcbf550a596e8fe55b5b7c7df380ac6725be2e22ed1fd6f724390fc938fadb78fb2cd720a96e0747acb1fe6a8116b7dcc0b0d6c825b79c952c390f7202f5b0d21c3c854bcbefc713c87df05c14aa9aa1de3e7bbc45e7dccd9c95d1c7355ba9e3283c5e8731f0bc2dd5c5cc36e78fb7782c88d5858fe74e7997980b76a3b2adc49aedc263276ec6e5659643fb3ccad62ace463d5b9ce705758f7bce704f6f2d13c591cb9e1ce7778b54a8e0582b3dd1716ade757)
(pk 9 31 0x77813e263ef777996eb2611b70cb246d74993ce3bec354a555173bd56e45e76888c7ce2f6a98fb75722f6c80e2de6af319304076cbbc0741aa76658775c716eea82c9a1db66599aaa98fc71e772766639102dde5ac0ac13bdb2dd1c98f7c4132590b42ac3c4cf33ce5c447e96ea6cc53644c0f08c10c7e0f14d9c4bc23d4efb931467efd3c8272114d4bedc609935441859d2bd67b745eb97799597c0b778b2fb69b7b1992aae91c872645eb9e71bc9a9de14eae7176de036dc17b91cdfb8c8705e38bdd271cc63109089b2e3c64d5cc7e10535dbf8e1cb75fd9c63b8436de71ce7a13410ee395a2c526b0671a39b797720f536f7105a0b7c6d631b4b4634d5ca64f543d5c4d5c6bf4e8bc17b7ba8bbaf46d4d536e3f70b5d58f9d5ce6fb1e790e121fd4f6f82f6f678637e2dc1ed117ba904fc8ef31cf0e812183c627355d352760b884b3dd48fde0b8f3b737d65611c8f3220b32506e43cc59820d78e832eaa641fba6a715e8473c23725c9e9d2511308bacb35733f9cdf67f79df49328a7798deedf25f7194f357de63f7e4d993bd66190773879a6dde2131fbf6c9de1e07f101d8a778c5e35733c2c22730d))))
(br 117
(pk 8 29 0x5eeaeb6deb152ad4169d1881c2616263e5e3f75b64163fa96a98d366df4f29fde31dcb3cb577bc98adf67b981adfae957dce2a78f45e2d21b9dd59eb93ab143e2e9c8f7ef8f1cdc51e2edc98a3953dceb703c341aa6a0fb3d1e0753f8ce306a63bcb6f2f54a3edc4c7d4f4784f6debaeb6e754d5de0ff59625a2aacd6e163bf6f2af55281f599bedab0fb95307e09d4fcea472da74bf63e431f979c903e448ee22fb97987ae2dbcc323fbd37571e6e547aaea7b89060e59778d2e5038f5de3b80e24e385b02a49cc07f203ceaa8b3be7cd8c5bb93b48dbf31f31d491c8d34f01c3e51f8f18e253b961756d72e29d31aa84bc738e736f98a5e27564cb6de71e62f3f0d29dcb479cc5e3f4b752b)
(br 113
(pk 8 22 0x1f9aac48de2592c77dceed3be3c7352bbc9e71399c8e67ba677b8ae4d9a48486388f8ff1aa48f47323789df726520d86798c3121e07d723de934c13e76c13d2d1c46878c3e223e1a91dd20f8d3b66d7b857493f051d38d3991c7af2e92d186410b9d0147ba6619caddc4263e31fb505ba5e409eb969d31687c7e12f31173a9239bf3e62da3ca227bb36da6da4e283ab5042b448706b5410f5245b2e67534f74d5c663193d274831e87b6cb624692d172512bf25b8c8f49a120f16a92e74f)
(br 110
(pk 8 32 0xfad5d2648adc682b7698b81c63e24c75b8ad6277a637d9725e54918e7a41ef07816b76e914c62b793680e2ef3e25298fb75625285b8fdc5abce1a13b8983f6a2f0fec2dd3da76bbf7c26dadacb5434f315c3de72e432162f41691e67bb4b8c5a2f52b9c5a965faa2b434d3ef6c82669071dfc2c74f2b83e13823eefc69a0de61978d4c41e207bbc291c6b47a832dacae6338dab8c17a996bce6f8cae37384da5da052fc5ddef302c340a0721d88df052dc11e76aa48f5060f76859e41e3d4196dce86afe04c15897d3c0b36adcb36e98cbf8bd6b71a08d3e3bf34ea67799738ac0e8384d741877ef35883c65ee2ce09fc471f622367bcbff74131f5ac263fb9c7b3634cbaf70def14e36a5fba4421bd1d348994fe88bb53828376a1a9b39)
(pk 9 30 0x2c20774827570ad0ed90e545d4bfb6cd6888f9344f7cd8a1ea392c23c6bcb97c9623ff643d127157df11a5860fe06a3aa9bdcb315ba496e3b7048e957db2111fb59e2ffdeb5153070992d7d9b56b0bb3c33de4741a7824470ba976de6015bbc54f17afe09e6cf5abddceef0f822ed83a1c51cf1e62e3fbe61788b04277657d9058a03b3caca5bf265f1a80e4f36fab9cdbab9f33d3ec81dce3cc5d1c3291fbd74eb0b92d0447d6891c1f430bfb656a2c959a4161ed3e920da4573e48658d0edf5bac2b911f7cc630ffbd728d597180bc931d5172b2bee08b2ba318b6619fdc6b5a8369b3c2bb9db6319c9a5da8f20cfd724482454688fef32974ebda2e2d9ca965921a92e7724459250678a8f437979535a26d6adc9718273c71d6e316dec6204b6215ab6c8fcc5bb1de5061dd04d2a78c6fb13c5e109abe20b778fd9e72da8b865de8a25f579847c6df112f9d8631857d9525e47a2078f299fc312f7c2f77a47ae8b272725e6726a9c4963d2eb87612b3e6321f994c64d7c50ac29e4bba630dcdda16d5d9e41a79f33ecf9aded106f4376f070f))))))))))),
(br 117
(br 91
(br 108
(pk 9 33 0x394774ea9c62b77397b22722277663d93bfb56a7779e6fdea775bf93b32309f027bfb21b924118df66ae41e35390facfb26671f7913b937de8f24e4191ad99367a02707caecdd679a04bd5bb759ed590f87be3af9dc6c908fa58194824a23631448b9f7c4d7fa6fa7c666fbcc867ec7a0e0a7bf63da171a9c66c964c4b351e46281df5398cef2725ae53521d84ad031eb66f150765c254a5a24f19b8664bac4619c089fe51cb5740ef80ef7f675a187990f956e9d2b78ce37384d7e30deb86bfe5dfecce5f211f3f6964126a0ecf38de6ef7925d3cef4d4f536766648bd36a527cc65b83935e733f944beb38f7cecf864ecc0bcdf7a325ce27cc9077280e6627d5a5bf0c7c54e5e1ef86702718c3ab9fbeb79fb22e17ec667ae8d9e74e93baade9642e73a1a6ce65103a6a09cfb3c5568d5c3d01d8e732370cb47588a0a88434ecf0ee2f18dde16337195acb9de22693695ae341f14df77ee8f77673a56944a7f2752210eae2127cc69d833cb99d64e43416c98cc1c512d131cecd6a16788d062d0d616cdd5c4fb9ceb4367a37bd7de9c426598749abc75d7b8abd0b3c0e4ae23825094e749cb884eaee73cdad16a6bd99becf03d3d8e2195a733bc5c5a073daf)
(br 110
(pk 7 18 0x1040b2844d6b34b9dda5e23f7a1a6fd5cab97fcaa9b8cef5cd4a08d3a66316622825698fdca93f81d74bf54857195a6e776952d31b2fc13d37b89d522089f93910c4e17c633077a981d5731a6c0ba904d4f1b10fbcf717f7539ace331b7dc913993e57bf37c0b25ad96e8e59b92a5778b772334121a0e71b18624f4201edc863356bccef4b7885e3ae56ee31fd525698d36393d)
(br 102
(pk 8 25 0xe313798b7353143323c7be67b968c5a57d91138ea47289987043295e27e4336fabc65631c6eb798361dcc970d4ab757e793523f3809d3de68228f24e51d929eb7cf7cce5af392c6e729ed29f394e51179dc9ca34c10704ce5b7a8f18b9c9aa3944fd96eae4d4fdb9d57584661a88ecf1a6d1098bbe6ad10c9aab4f4312382e5a3d13b3f4c6d0c3334373944445a32a3c476310ed41619bcd723f6f9939beaf110ba9fc9ceadef07f639db3506de39cabf86b0367ed9eb771965f5d927ca2bf4798c4e3321d3c63f90c753fbf2e2f23)
(pk 9 34 0x3a832588cc3096629799aa5e41ee5c65ef3a4b74f29f04e75923fb307ab7f35a9d4e4ef53cb661ba4a2477695ab1411329f9e05d0c62c15298677adb9d9eb51cdf896af1131b3dd9be67cfbdce77a6b2c91f88625b799ce5a57cd8ad0d9ded903dad13cc646efcda3147a05eea754865ef05f5ee198df31abef1303a39cc22f328f91c6a03f240759169688b8c671f83ecc13ef354dbbbd5a5ad64d6e631681c5b4f96b51f9c1a95a1770fc8568bdc5d9966d6a056e071698c5b473d1c3ef6484afc423057ea92b5de636c8ad7387df7a582e6480fd98c5def711f01c2ee1a39cc238bab4db3e495e3505d058a4b33d32d69cc86e249fec5a59113642e649e6122a49dd4f06bd90b879a3b2423fde82fe4e6335f9fbf8c93d7391e661263d32bf95d7c623bc88dc8afd33cc7b93e6357e99fec2d9becb9c0e2d2216b4886add54bbde74c668f5390f86171b3caebdf0c416abc65508724877d7e9f0ec849c64fd3074ad6ad3bf908d1d72e746d9720cbc79839e5de90dca7ec9d57))))
(br 163
(br 161
(pk 7 19 0xb6cf0f6a4a9f7588e63787f49254e9d3be78949f74bdc62f68fb70cd973d0a355f04aa6ae579ed3567bdc9ff255c722657f7a362f0f45b7bac255abc73cfb5a4d608ed6bcf7825fbd7b2e3e9f33cef4b2bb25d530daae6aea446f934a3b26b1eaa67317aa4fb3bc2f695d3e67bd3f8f)
(br 98
(pk 8 20 0x15758b7cb7c4b29aa6c67a1a1af637f8a59c49fbb19ef65d0712ebb2381dc5365e4d45fce738e313a117ac4c54d48262df929c5cc733bd745e1b3a81bef7b9fb6f90dca0991c1b2584f93ab99e4bc83970f4fcbb1e38686a134cf7369a91e0e47a0609efee705703bb33ddb84ba191e9e9e7cce19788ebacb9cdcf5210c367b7488fa62d11ce63d071ef264ec6d527669ddbbf975af)
(pk 9 34 0x3cb242c264bdfabc8cdbe21ce903a672fcc4c3d3f5bf9bbdf67147839e53a43179c739992ea3f129f3c9bbad8b7760e8bd3ee54d98a7ec86ab86a69ce937467316d74e199b9c4c74d3ac89e17fd34da8fe658469f9aec3539a8cfdc0902f27a2c9937d8fcbf074704ce6abb7d3bb4c7e12ecd7d89e2f7b04c8f5f607bf6acbbef34c4827cb86279c6a7518e5362f0394eb662a09e58c7e577758f38d1f761e992339aaa794dfecd2e12e8f09a18ff6fdb9cdab5bddba4344bada8faaeb5b75359f53ba58b47157fc865a9752ffb47204a392c978f11eae06f3d352eec2179f85e1cceb691e83678da26e61e92fde091e9cc1c62fb99eabac25f624bf2d038bc7a67f1b75ec94037caa954ce6136fbb3257414316b775ad26af68dba8bfbadaad14d8ba8f752f12e3d1275a314fdebf548d69b4efcf78e832db7dd4f7a640fb8baddd06127b3c55611ca0aaf3a34894facf4091c5df9a8dca47895771f4bbaae55e741c3ad0db4d369a9cd1e4f99eef5d52ebef4f155bfad6afb55dbb9d227c8718f55cd3074746a7dea9e7b7390de677af)))
(br 179
(pk 9 28 0x263991c784a9c86266291c25a669b6a3a4713e269d09c57a6988c7efd8f0e51f3610dc77d424e47cd40688dc7965fa479e1f9754fcbaa47ba185d9379095bd38bad35b0bcb7533898aa7a8446cf2d92824af929d226a92d822a7044e8d91dee731eb3cdfd334d6c1b12f3a0b5f95fa971248f9a8868f67a6ce6bf1e84f59e482720b54a6a735d8bd7866cf11138b56b5529dd4e649cc5d795fc7aecb68da75fb05d438f3d91e8f0d0befc88bae093449c8ed5905fb39811fec16299e4a9d3cb3dec163d5f9f4a7dda1ae29ab1812b616efaec8e129385a44fd9ccc686dc8ba09c4f5d289a5d60dbeca6d3a264edf61384d6c274e890a7df288489978bb3441333fcb981b6f8be8dbb8515384f946d3a832de984e7e02e26f75f8fe9f8f16bcc31ef95f628485dced31fc2b88225e23ffebdcf37e41337682bbcd3a27c668613f0d1fd46171698ad3bb38ada6aa96c88685a0a6cf31ccbb522317a6a2fbf225c5deefd8f067ab2ed786efa65d12fe45c23afcf18a8f54b3cfdaf270c47a12235b0bcfd3913ce8d933fc8352704d4c4ab0abc3982fd4d45ef6ad)
(br 187
(pk 9 25 0x9b4c568396c3ce0faa6d5e41b984be99d55a0707449c51e73fd128d379b64bf2b6ecea34d8a8f135f04cb73a04c14dae4c61347aec8c4701d5a3656d36236fa3d3ab93d14426ae179075f4e81d1a2ecc4fa0fc89e13dec0db1d7d9e4afd8a384f4ec094f1e91d1b23042f6a91cb8a74f3479a55f5a91c1d1e9f89f239cdd62397a6ae933e366389e3f4eb8a0fc8cda2f365eea941a095aabb3c17afafd3530c4f4da9c4bf962826753de08e5ed5e12cccf4befb315a4fad4e6ed693b3a738a4733fa4830d8a23df22b5ce171993d750c132d60a75fa57eae27e8c3de70f4fc252f3f41c82ba55de535a75c85e8f751ea8cc953a6a6625a7dc33257e8d158a04661755c86bb03bb325899d28e4dcebac4f1fbcc4f90ce9ea7ced68f6c328d1c5d3f2a4bc7b3d044ba071acd4a367974fb1cee485b3fdcea27a887a3a44d747da3663a6c4f2892c256c17335684d98b7e8f3cf17cc43a7827953945363fab8e29ff71eae41723e0999d59246fd80e039e8471eab87ae6631ede50c3d8d80e4f4d84f0d81ab8f4e5b3c9e6af5e7cc3dafa3d46ab9e67b20d7f50ccad5398d72329e65b5a836af1eaae7cc9eba03aec87022ececd1)
(br 195
(pk 9 34 0x25bad05ca4e1fb153608ce3bac7f71820e73348477277da8473b91e4a410e8bb570f5b25b34cab919a68c5d6989d6fe3d4d96e74a7bcc23f4e32e4f04d209cd846fd3f7b588f7f714c50feae3146c4f1ed05c49472a93cc78317b34aa55fe909e5e55c476a7786ce6047e6c1b139d274f6663d8f75e2f79138fc2e62aecb623075528f3d0f5e4b64b3944c2eb1315eea97cd1e61d391ebb7685dee57aae8f3156a4ae3f1338ae4ba472899383a57d3823ef7242ee7a902776af18c108d2c4f5d0468d9358ca0d89cbb5e4b98a692bea6dd3e85d3bb9c7a0e715da8505520d9cc5af2fd6c85d0d89c5aa917bcd0cf23ad0cc4f9bdcfc2ea9dc4f64b1fa8fa3cfa55bdc2e23de7a8d89e106f631af2ca9c2e4a46c7a3f1c97f0bceae4d93ccecc235d3309d8c51b5b344179ed9e0c4cd76233d177d3e4099e73a7b2d3a56c7b61a1ab666369ad69447b27c08178f1b35282e5326c61f915ad27c1e9183a6497b3e455d8d7a31c0ae4fde81d52dd31a06bc7788d74efd320c78bae62af5f5f04cbccf17cd38d8467a1deba86b647d19a60e3f7cd726c89e4bbb2bc7ea09b4c747c4ae3e2e6672bcf77)
(br 203
(br 67
(pk 8 32 0x2b5fbd0b993e5eea3eb5b8992bd91f844bcba2398b95c975c7964ef57f391f7e595cf76167ddccfd5b3dc5efdeacaa173956b5964bfa04ba9d53d7ee216678f416c53f7a72316945d698387fbef7ba7494c6715fb6463b919f7612b2a84ff677f5f6396e8d244f22f11568fe593140e0923ad98c2e57aeb9206bad3a3f823f63d6881a7fb2f64a9ab54abf129b28247f79d60451fdea0cb5a246de539fad3615aebeac50bd17e4847d30711e2e827e7547bbd8cef9d333dd76ef11035c57e635290c5e3c5406ab45c63bec133e8745b9d11eeabb176485f72f2f3)
(pk 8 24 0x5d8efb13dc2e3d4a73f11cfdf9e7bb992ed38f1197b23f91ebaafb89cd7e8353ebc8fe523dcec69b3dd6c05fbb14d3070f413bf01f8b64ef18d76e4ef9d1defa12314196d7d89dca9d03a771743a2b4fc7dbf79bde3d424de798a6cb563f8e4efeb29eeb1e73bed673a6c726292e77f40a3d9f7e5dd3c6ca3c1c1736494b11e7eeab0adf7fd193568956b25e9c8f1298ae1a8fa1a0ea05fa4ba9cf32dfeef881604c7be611f1739cebf9def54c13731e7bf3d5dc725b1fc0f5e2e8bc379b40d11bb447aef7a0cafe20bb153a9b3888decd923de6e481ccd0c57cba2e4777b92075f69d54d367b4345fbd64c11a191e5ee95a81c135d1eda427d338ce8bab62189db66e3e172da3de7275e54d8d4e2edcc1))
(pk 8 24 0xef1cbf7ab58fe8694426bf594c95887fab91e4a5f83851568b66a70c0efde992b155c5ea4940ba5655fd093530e9d059e7b54d3986f71ea6aa781ddae747839f7515896b1460bc50deed30fbca126ed636eeeb108fc51c8da4a414ae25ff7a177bea437906a611cd4ef3d7bdf93a231e8bbdf0616e09ed4f4d4bc829d4795b1baf39c4ad92751e11bd91fd49609a36e6ecceaba660bb3d350357e82abac45a64aa5e638e7b8ab83a18ccadaf05b34b964ea44077b9edf4338f20b18ad29f051e2f1f1fee4d662a9e3edbbaca593bd1685cc6a5113e9e89a98df5eefd8f62f53cc53bd034da22a57ba6a3c54c93331f39eee76c93557ac2070bb3c4a0b47bdc4f431fb925925e09fb115286a7dbf20dc83f6bf3dfbbeae4c62d0bbccaf5f9e61732497f393)))))))
(br 120
(br 161
(br 109
(br 122
(pk 7 25 0x254ca8f824aee97240ef2bb7cd9e4132b7475627d0ca3de4ff6cd584fae33db94266a23e1e8f9fa8f4759ea132562bb3ea7cb747f691e71feb15ce4d5f33d966ddd2a076c99e8f2b0ca4733)
(pk 9 30 0xaba6a117b6916734f306ddc4e4703a24697148397698243d620998a7209da9d108a15095dd5c4bd28d834b7f4ee0ea379e2cea432cd584bc829a999b6cf2c89c225919fd9070cdd48e2f3d1a4b766976afce8f2dc3f6cd76e453b8957666f19573947816071fc7262a3a4bac5dacf08d5c079a894e3a923df61c0597a8ed7d8caf2a3e4baec4aa9754ee597684a56dcbb9572c8bb8bd5254a0ca9529adbaec4ff194920f652afce71998bbe6268d5d3578acd139b664fa8f84c3895fe60c85994955e9049f4af1a3a27c7259acaed7ed4cfdb15d9ca4a02f6b4fe9dd76a9956c50e3a3e7f54d6f5219cf192b2b3c7f4eefb2ff6719c9b76c8654b84727c8e4ccd166afce4d4ccf9a6a9a24b28b944705962461c4e111a9ecc907a50f76eddc25c6dd21c5cfa2de6a5eacae3e4d6b13647be3a3e395b2665ba0ac4163371e4c4eee9a3f2a4d52a1743b3cfda5c76cd52a4a4ef5211f2549c82eff64399b2a66f964c2f7ecfa4d1b2b8f9354d61162b2e09f98cdbbf53f552cf3e99ad2b3554c9a998b36c93507432ae25f038cc2c729f12f761b39acfe76d))
(br 103
(pk 8 22 0x9477925a6889f57a19ce0d3b49506323e625e5064b5da9d2a25a513e7a13e16d90f5f3199a8659739b9d3532f1e478b99aa409475396b694e3befe11dfb3689a05c966944642aee626b2b3c7f4ec91c2502a717f93a52c473d32e25ca8cdce3d724654e4567a188112a5f9db8867310e688f3347344f8cc2b988f4f23130c4ee59abd9b660e66a0d419b282b09357b376a4f2b2d7be6e72b1a8cab0966324fe82cf64ca73dd947ec2e4422fa678490fe605e6a7a1934ecf0e66a9718a09174f9352b02c4d68a3d5496444c9f336aca3f894c5239645612a6b04c9d587a220d6a5c716f0439f2a050641e4e94395fc09d29926a7a54e982e46544117bb26a09178f87)
(pk 8 24 0x2d0240ceedb7b38e28a0c97124b21e356a8f8229d9725e0fcdce524bcfd0be9aaae40c782734317b0f0cde30e655f3824ba0c0ed373aa7a40f20ded743d84e6ad5536eb3cba4ba3c0e23e83189fb9a23352a1febd02f647259f4640ee77cd1e860ee4d4bcf447a34d69d3b92e32af64cb74f9b27b29ccd450d4a70f5f6af38e7640f13044d7355ebb3d9b3da591779a59aa5e292cf617d5e3294e9f2b1b68ea238e0904ad5e7d2cc796504e30915365dcd05c8a868e53893f60bef6ad992e9d9db302f1f344470bfbb96e2b1663e8c0ae9f342b732e8fe39f8a2ea7ca25e1fb05fddf959a124b2255dc6a919a6c9fda6b52cdb68311f3f631724b2a5258be0b7795f233)))
(br 175
(br 103
(pk 8 29 0x17f1e66a3e0a6acf3194e13efd8251b468a18bb345a515bdab8716082f6fe443794b88e5a36e4409f93ca050eecbf82eb39b8a6a1dd1a2815ad25c4fdd945bae719a1989e5345bd4328b77188cd6fe4d9a253bce4c432fd3ff3024da864e0b8328ba1afd351b41f4e4d5cdfbd0d473e24efe4c7ca41277cf31a9ebb46ce7062cc8f733d10c4e8f5498dbac98da7a22836ef2a2681263d64169ddb8675d3c82972ae44439564c4e3d7b2fc137973a6a18b8a6a25628367a3905ed572b37764d1b5bf87652a317cc56eb323e6a9bf7a2ee0d913242ed5b860c6af76eb669cc4e6ee654e4bb9cf9d3d344c69a821eb05b86734d48eab85ccd5295a5)
(pk 9 27 0x395c69af9a6a32289348ecbd245ed3fd29335095a8273c6aefdc5049881d5d8204e09537ed31905f489b82631709eae40849685e084270efe8739e714279a8b4245e0bebadb83e4bfeb0bd527a5ba9e0b4d4a4e990d074f486a3f8dbeabba4cc5fc4eea48a3b65d189060c5b0e2ea77475068671c9c43c112146089b825139a1b94c60716a687ee0f934823e868ec083182e91931a3a1acd25d0c44f4c81330c736fa534e2a051db705f3d07a27ac52b566d43bcb95365ecb4d6f04179dc6d125ba69a57e5dca8b417c6f62f43573b2e690ee6d18dcf3569b3cf6a783b8cad317a923de27583b770bbb7de4b4433275ee8432a3acff6dd64c4f043989ab862f67ec7a10ca8f6646788fc1f30264c7a121ab748e7ed0e40b88f5532d538cdbd26a41a797a3d46c0eb779059f576628bc65833ad2a8691d6e32bb4759e2de30251d490bbc71ad4d1205fb6e87705f8d0643330f1c63c64a5270cc1c255edbe4e8d86ab564c1b19935bbadc8ed585eae4aafdc50cc660c3d2f26b627155dcac523c23db98eaeddd4fe4f3534603d07c9e5a55757718ea41d20ceeb44f26267aeac20d8479de8c67a5d688cc7ae94eef6072b))
(br 84
(br 203
(br 109
(pk 8 23 0x64652576da8c5eeb8f37717111498fbb34a0c0e8cd2486172cf1195613f41ce23921b485f067141f53372e0426517158a2436eeb5a4edc1166832fc1c94b0a3dc63286b9c613e8ac4b9310dfa2f039e8437dfdc73ba7641622321afc9d568afde426f1b3f8bac4dbb3cb490e9d90975bcedbd843bb389988845e3c66682958e26507057f9817ce19e4db2087718ae2579e23910c1c5121ef90fd47b2b38eecf37f06ca751c8cc4722272dc8625762b10fc8263a098f27732f9d5c2247edb885cfae75884782b1bb678cc824b4f)
(pk 8 26 0x2ebb21efd4a6305f9ce76c9ca47332884320cd8caeaabe692b86512b54d0a3d4bc6fc39be86aba949c5d93a04c64706d6e5119fcc7a3982e3678d0fc882e343b8aae4e21f9324139c182ee313d195704b9cf2833651dca2718be641bf05cccbb432ed93d572073a993a9eb8dfb20aae47998c848a6075f645ddde51a8ec9acd93bf8151c9cbaba365ce6b53ce6a09d76ca3314bdf31b27a070f5069e418326e927567b8e99599a12835d90c7abec4ee36f915720718eafd667827fbff19061cfbf8ca129a3920f48fd84da22cf3823050259288c992e721c5df7f25fa90e82e3bb1fbbf1fbb916efdb644d071fba7831274dd56883a3d34a6d0608fc11975997d0c28f198ccc9b753951424862981cac12e3eb7b))
(br 182
(pk 9 27 0x3a81650e6ad40e4b53d9f04337cd0a3c2e59d5cb0f16ee238ac47f2df6c9d4dfb2ee8be2773bf51d093481d62e34a8cd6b717499f6b7e34b96de84eea5e19e2bcd527c83679e279a555c42b57489edd09512d1185d49a243a497ded89c9bb510c1dd2e5259cdc45e2fc9705c4e68f5dc3b774d04f588e5a4153d9ebf17c19c4f45910647e1c86e51118e1628497e0aed2ae23d398e566412b21efc836c85bba67afdfa0be3769badfa78c60b8ebd831a0c385e85e45e2cdd9564159a0d628ebf431c3a0aed6fc4fa7133738f7c655d1d05ca9d6fc7a5ad3ddada2881d8f18acf4aade8e60884828e171e8c5aee315b5ba0160d82fd67c193b8cd2a315b26dc9821eee598264e1de5ce40ee54568ed942fb11e40d50c12931ebf36417c612b8ae0c7232ba56e5e9b483c68eb3dda2af8bd9b60bfe4a1b53dd5c64e3c83bf4f3f)
(br 158
(pk 0 0 0x0)
(br 169
(pk 0 0 0x0)
(br 159
(pk 5 11 0x254b5c7a0c8e6371a9e2fdf6682df3193f6ea0a8f822b)
(pk 9 35 0x528c68281195ad5c8e23db8477de4632b2ae5305057059b7e66dc843ebd667adc5e470547f18bf822f47fcc75719c7e608cf839a4b14c4bb7aed23e99065adec64df9c6da868e5625fe79c98eb8d3ce513849864714c1506e35cb6cc5e3d79a306b04da3d11b76e84ad6cf178b56f48e314189da61ed4e1782df475d116b3d6525dba3f873748eb598f890ccd3d99e7e2d1eb8990fdf5623a912df8befeb5a36811cf95d632271682e8647035911243bf68fab844c612149507e4305495882eee6e8b51b6f98cfd9a57e1a85d491791d62a7b89b507ce6690ee41aaae66991eb9fe623df4c618d44c9571766b2d67ec88863217111791f3506b9f20451e47b7ab8277b871e84db7f275316eeb15fa0c97057cd7346085d10be23e3969b897a8716a34d29b47ad6cf748451ee2b73f10dfb8267858654b843825e66b3d1d46e7e3fd02e416353b7721b8c17f562ed1c94f7ea320addc51ee3cf7397e568362821dedf32c92ea77589c7edd02edbc7f5d12f463e18c7654791e656b67c1738291f6243b8be626f29f5ce0a16b1a3c7a16a30fc28a6dba9d6a47518b5bbbe618a1a3eae2b07))))))
(br 182
(br 63
(pk 9 27 0x26a6d67aedab7cd4a4a91c1cc38b935796d7cc97d4f3495f99ac33c93cf2832f5a9b61b19a879a9e8cf4d10cd883e542bf1ff8c9b718a3e42ebf41b64731e836f98cba45f958becf0f76c257654fe271a8562648f535365ce073f7bbeb5b89cf5727335c59e471390dbe9beb1b213a9ebf08bc69b05c4561ce79a472fc1f518dcc7a7199bace24111f52b3c15c73519b68fd90f6e43ab8668715a3a5fdc6ed41afc72a7966bd7b3340ebf7189bbf6adc656ab9e45e3d4fe94d4bd20feaec8265cecf1fc17c1838171d0bf8bb456b11b7058a50dac3eeec98e0e6092b97f1946cc7f17e69c49a7b09476ae75a82a103b9ad921cdb52049085e3c317cbaa55575f61738e27439e50d491edd39a179ed34f39e2125be62f95dd764b7cc5607729664f9e63cd912f6ce97b3d3f)
(pk 9 32 0x9a287cd4dea9f0535e34d76663ad118647cdb1ace3472a5cac52af1e7edc43331063e59a26cc72191de54535cc59eb6ee52465f992c17da4a78919b07a56a0d89ae6b6c25d6a9238f6d915bc86b3d0834269a7afc661dc7f3660c26fccbcf26fec7a3f8cadb55dc5fb6b0ace38c9d5a550e71bf2ae6c945bab7286d6a78f5ed4a10d1ee64b06d3456b268bcf69a97a3d6ee871721d3447a95795b8bc9a1236a3ac8651efcfa8e79aa1c8264c94a88aedbe03f1034561ef19c5b241bf20d664d4fe43d49073ccdab8a18371dacdb0ee32a1a222b54f687abf0bc796a8f66afcc30c22f92cd2830eec53f07a21cdad1229a56a868b6c3b836e92598ead998a2fb75bd16be618f58c5270f463d5bb9496ee7b138fef746d33cc5fb04add1cea0755e1ccd5381ec46c9edbf0655d046332b75d45ef9ade8f45bd5e54df3ec192a246d2cdbeed71413aee999dae212d918d6e8e4109713653e41138b4c9baa48b51d5d8cbcb3c30898f3896f3547a3a23dd9bf06cf439bf5738994ab150f81))
(pk 9 31 0x389496ef2ab5afdd4822e28891343513e25be433336e0c525373c25f5a30c705145b99ac24501e1d1ce26ef05356eb3c86df03f590e43d247aa781cc52192e4e31853e90e6921914339abacc887a553d35399f466a482177509052d3776696efd90fc86466ddc152b72416782c64cf05e6a867d053196efd8f49f7b19fbecd6a527c66317509a4f289fb75b709296364702fd61c8deee8f7ceae33c4340d24da050f752755c43408badcea0ff2795d2af6f425f52b01c57460b9987a17eb28d02b7ae7158cc4887823305114ee45219356785cb346c7a7d39b9c8267abc9d4acc583208af8c5b911581c5313c96817dfc7a433ab246610fad8443eb0890c5c2bdf19edf748c82a1dc60f19d67221b7c2c43d5d9a391e82c143b8897f53d06e3035e3766eae20b6fb74961271c6305f7f277b19a56114ad9e56a3eae2b16edf82c2babb56a49b43554a942ee711718281deb05d04cc83f3039572769827f987a3d38fcd9)))))
(br 116
(br 108
(br 139
(pk 8 31 0xf21695188caed3505739e7b5d2b584ee2b896b50d782707de0515c13e8871507de7e3bc8ab54e0723b4d5c54e5621a2467d95e170554dce4eba6fc9d2d028ae0afda5993e4b1f9656e31f526b7657e79de5609f103a9db4569fc126d228b4e479a10dba113ea9d745351f6b588a7ec132739176cf1373a35c715af22413b7a09bec09f483a4f3ca894e2893afb4ecee7904cc89d6b4d4fcdb3a6544e3eca2ecdce7f2d6e23ed0d66b5090d130624ee73fb078e6bc7148c131196d5c9d7973ad6b731b894415be2d158feaf1cafc4f53fb8afab9b4d23f4340b56a0c6d1307bb47a2d7b99457cabc753847d5a072f13e4eec6db09f9c15da73dd817572ef7c0e50ca8b456adcf76316aae50f78281ce356f7697f05e209ec62d25a7773b6e340afead69a8fed9)
(pk 8 32 0x55d3efdf918c9a26577d47e207a9574f97abb769b2ad07bdc15360718d345e3db70f32754c643fe783c66db17bac334d1e6cf4a956fde22de31340bd627075d47e319a89ac98cd2af72b46438b57f227168b3bebf27c8cbb53a68b3c4d5366b766e376a5427c92d7e9b07b6cd9738bcad4d4460726a0995b574aafcfc7af705169589a131888d7e3d718bcb7eb284568ebb57e3fa1bd4ab9689def5e12c975da6af7050b48dceaf091e95a832b0d631ef))
(br 96
(br 162
(pk 7 22 0x2fc273319f7f98298c8e2d3685dc49ae52c27e02c4d1e3f22827c432625d8380e8e0a5f939c6749a9f29f358b733e419132b1bba7d7ef3be479fb16bcf18151e0771cd456e98ada9)
(br 174
(pk 8 26 0x5b8d32ba74d416a94a98c642b7b8c523e269dd83fe2661f49f5fbf55eb74a8caec67ee7bad6f2bb26b438ada7c42ff508d5eb09a502a7468ad47cb9e4f7876fb8b7753aeca3e569611816b1568c8f5faa746a84fe5bbac38c5bfee3338e2b56dd64d1687ef6c568e752736fc8674217da60b78f407685bb88836e184c9f059bbf1698d6798d54c760ad09995c532d9e896ddf94464af59c6844f2691c5a25dfb8d1a7ea54fcd21fe5c9a82c5abb7e89cad5f91cfe13c96fb2b08ac2b59847c471d0f2ad346a7644fef8e38ec8ad2716f90cbf41acd552df5ad6e4f8a679bf31bae9f561e95a0e38d5a559f455a7c96e2b598dcedf5b8ad3f666eb268b44fad90e0ebb17)
(pk 8 40 0x40b492de3965cf0e8d42a8ec2bba2323ed6b38fbb35a9d52596eaa62ee5eb8652d386f66b594fa2b4c9b4b2fad663256bd7ee78726abf15b02e489c8e5b53fbb897f3a7f19ad5b930590e95ae4a9e6b6e11ddcaf3adf88e5a3f2d9587f5faccf23fef94f72056fd9ee7e478716a35e4f376495df715c9ee649a463863f85f1889ea476f1af2f497760a53b8656b149f1fab58cac444b2bf11bdd4ea98ad0b8726bce7d0bd9505bb5fae24d2cd4f6e53f1b770527dbeb9a10ac4c9a89fe2bf768c462f25be2b75a74cc2329dfb3507)))
(pk 7 24 0x25de0dc7bdd063d16b7c47de5d23285f348e44edd678be19a7de572bb364c67ea578dde2d1388d32f92af29671e5cddc1c5bcd1af13698af7969eee2789c469dc8ecbc08bf3d529b24b54aae6d7789d3b8fd06f7f9800edc77ccb6cf1391ec50e73588f8b49ac2589dad5daa535409b2ef01b738cc4d611fcd95ba7fa8364ff7705779dec702a0d91f9eabbca6dc92da0c4ef3)))
(br 93
(br 103
(pk 0 0 0x0)
(br 102
(pk 0 0 0x0)
(br 162
(pk 0 0 0x0)
(br 160
(pk 0 0 0x0)
(br 122
(br 109
(pk 8 23 0xbe1943b06e2ed6d82f9bf83c839a2393250506b69f1c1739b2f71e9d2257b768692571b771edf816e26d7b84a43f15adc671fbb9dd234db2d3fb2a0863c1d74aca075fb8cf7425fdd9c6d43371886fd1dfdf105b6e0968b93bb9c47a0e348e726b54f8e2c9895fab5839e265d84b2b4f02686711ad9eb1ef2ee35f30f7345bb90d37ae35aac5064509a9eef10d1e8d09b8b92273e70f2ae923)
(pk 9 26 0x97f33348c4f189f34767b9cf9f79a5f7f0bc4f77c3a688b723a78f9c092c0e27c69bb95e5ea982d35bb2bcb2665da086a9a92d9711fe647cef08fc14a91cd231738cd0ce2bb4125105de0b46e3d6ab44f7f698bc1b34a356f59e3fff9a6a7f190433a79c828aa647553258704ffc8d12715f9a7f2a64223e511c86aa98caff8711f40884bfd5b6d3e2ec949e6da04c43912abc97f8c13cfe461293e4b82f5e4b3336d5312a3b0becf1f7c6081aa7773b3c46af7fc395f027133ef21aefa78a218bdd3520e6bbc83e9318bc2f238753c47d032a77aedce05f259a88fbfd4f11abc33118c5779a57b3542bf714d46229f192cd313f7611fef1944ebec83fe235082ee31956e8313aeebc83698cb2a2686065137e85711c17681383c4435db26a7b9c351993d424084dc4660ea9f5e63077b0714f86b56f398844c4bb1aec7d9663fa6a7eaff3442abb134d5fe23da38f893ebd01ccc213f547bc5a3faefa1059fd09f8d044c63278c45f374865bf198dfef7115d8a3de7facc1e6ec1250b47fc1635a4ae9b41dba6fc17d420b1bfadc94e69aaa63fa060dec8ed9))
(pk 0 0 0x0))))))
(br 121
(br 108
(br 91
(br 110
(pk 8 21 0xbedbecd3360adcc6db3209ce14850d3f6e7598c77ee231dfb053b212057ecdd3104fdebca3e71dfe3063de419fc9f7b998bfdd9b20b8c9e6d04a163add5ee89fb1c8354f8c44a5f7c61c998fe09fb9901416e3c6ea6370dde05b8c85e602e08cc64bd76b9cc9578836f7883882799ba72fb2263484e0cdd9b3ecf3976ae71b9d06ef38cc5b27121986ef38d0919d9936463371349b45e3f8e4bf81ccde33d)
(br 103
(pk 6 15 0x1c76cebd0c333b9076ccd6a22de89c18bc1773b1886960955e0464826325d53ce6f7093f75f6e31b64f31578366849ccb29d92eb9c968133)
(br 47
(pk 7 19 0x1ce51205650d5f68d03ae90ef1b9befe669dd6f4bf61936439a4ec93bf8e693cc86652048ae97ba376c074e6e965f344e8d5d3ecc181a9982f6f5ce07218c89c63bec9e4ecb9ce7409658e4f8cd3bafc4fc4e703b7ea781d026921a0cbc27761cecdad1353688ac62f7783571a6b040ed78c70dcd7121a0c4f38dadecce74b04331cd167a1a79d3d0241fd94ee03a5b6c4f0caea765fb)
(pk 9 24 0x1076ceffbd8d5bc832118afb20c08e43307258b70ad9205e603f13bd0631b65c69220b4edb74333cdc41889a7c57c1b8bf641887c71476c6f9ef3b35b30d425346048129e82a2326c9e63b9022e3180eb213146764837ef6cc33bec074d1dd334da5fcd27ed74ca14734a1810b905359b66c6db419fb66b2eafbe502706db371e7024ca1754f539959adee0a1305ce9ab3d7e298a2f3e339ca7c139db2ed191c9cfc4aee0e7151284dfecc26e87351aa79dbdef712f3817d273dac6903c11bfb7c4766c7ca7e99ad59bf06e305da738cdc7bc4cca2a79a0b67b8a35361334bcc4d5eecf55cef5ce5fd6b22d09a4b31cae81a8cd06c9f7dfdbd05d5e6390213bf74ee3199049495dceed7123101db9c2d99a5c4b12419ecc77faf05719e629ef8839a37d95f9acca738ec85c9a21bfb6743d23679cb327c835eabdb9fbdbf08b6f67720d2d7dea1904bf71f66595ac6d316ea0c3369768fdafc2c831dc33e22181c664f335e382c6574eee2336310de388ce69afb82ad35717b98f8e8464b20b3f6e1bcc333d16f59b35e72f))))
(pk 8 27 0x2bdcc1889edb6cfa83d363d179447a6c9e6f70badfdfa2536a711f3a8f45e4b194ebf6b7a1cc5f06864d1cdb70db5ecf09afb766b94d1e519e267713c31edd3506a4f1ea55decd62f2304323259773443583c2f8caeb6e23e1189487b65913eba11fdfc433d198bcfc232184cf37798d727d53a092e333484dda431ebdc2e9b364f34adb8cae4ff6e531bf6098467e8d1189b2634fa291aecd064e0cabc627efa8bd7d89e4fa772c91446119fa7466633cf260bd0ca7a8f9e6cf33f8938cf827e093cccdce419a9059e4657dd843579660994a9b3c615e63897b8f59a732191415c4bf9aab6623e28ac886d934aecc61e993cedc4f021c6328ce085f1ecd17782784c96c37a4d6a582abbbc9c624f883439dcef2995ff7f3cd4e81df))
(br 164
(pk 7 29 0x2feb5349e65b0ba6ab1cd76bdd5778e8f37e09bb52b5348c88e32f3ff09fa7a88d5b77359ecbcd129e5a6694f50becffb26369ea3c9d599a6bccb96dfb419064e127ff50ceee6ee53e6918467e0cb9dbbbe64b89d073a2347a584e8f0f)
(br 102
(pk 7 25 0xb7282d1ef3415b82b9dd44f9fa5576320bd5c6320e68caec1a2652d49ca38c5cfa0719cdcf1ff05573e92e0ae75c81d7632955bbabe67ec47b602c4c46db3998a8f54d4f2741aa9679ca9ff713b054e0bd5cb11c835531954f8310742ff9a8cd829a8b59ec9b7cfdadce64d4241dd44e32f75da54cd318c2f9b9d356fd5d075e4eb481ca9f348f353d26a3d0f)
(pk 9 34 0x23dd2472eccadb0fb231ff3d3fe0b7776aa4652a5e0668ecf4ecbb381e20b984817ec17c0c180f238ff356db3ddae239f299b0239ea3a91cd94d9ecee23c64d9fd23c5e2e1d0bd2c3d413652acd271cc83814ab771cf8d9e6c891c45d5207195d9b5ce3d55c252a467cd2a8fff03e0a0ecbfb89cce389c9666fccf9ee90cff329dc8abb4aa0c24cd236eeb9039798a6c83b492551e0eaa419a582173f0ff824d66cfb9ae312aa425953484a0cfdb775caedc6fc0587eac994ff0482c35fa6c3f5bcabe611f397f62188398d761fd364a4df6ce9da0665e33feb764dbe0d735865ea270de8fa74d59e0f1fbccfddf94442b56ead607128b7416ebe627dfd393e2d57bf5cea7b6c2f8f05dc6799f8a707830f32fbb4a85bbfea3238e0d2479e7949392fc2edd5cab7a92fd1281cfaaf73aec66b5a9e634a85b1e0db6dd59e33c4e9270bfddcbd9e463d02d8aab898bf1e6655eb97cc66e7274298d7695139fb52712339a925e0da0c9d3d6d85fd51e3b464f7f25f39978c281754198d76fd3147a6ca541b6d8955e8f25b493ae39713e27724f35b9cffe0d8b48246335250d1e98a8f75365b625351ca9ecff7))))
(br 122
(br 174
(pk 6 27 0x2d693e618782d5a436f877318adff1093bc9453b88c2197bff34d217d3c2fbb15afd9e3377b2e13)
(br 108
(br 109
(pk 8 22 0x7e9142634bf7a59a2753c7225bf3489f1a8cacbb8cfd12adc8b9e8304f6d3554c374976d97e23fc10e5c4c74d54f76b9d6b19b2e0776c7ff70cb420f0c782bf41a9e9a8cc13cd65c1ebf85dd9e257ef79044685dfcc385956a11b7066a098265735ce719983c872767bbc56ad209c5de7106bbf82a1134d4ef3289f33d3168f7a08d990d0683b4d48313a1de396435bb33f9c635ce71a123)
(br 97
(pk 8 34 0x18e1fbd9adce55aa60b0de15dda7787a749d59ba23ec1386aecda50ab47f389c8ad252d6997d1bd22561c16599b4721dd3b7e8313bdfee06aad2f5c81c0c4fd92c16fdc7fd7d9c72285f4a8fe2747faf0e55f2a28a9f7cf8a92db66d912fd2b76a992bc451cd70eb91c70be66092a5f91f50a9c149f2ad727d191c7ef334bcbf2785fce419d4310497ff5c49f128ca9d72cd6ed73aff8c38f047fc18fe7ed8c834513bb19fedee0b02f9c44bd76f1a6a73b240eec77d8a3767fc0826e251f12f1ca9ee82ad6c85edf2181d734f)
(pk 8 28 0x2b6dd72bb3192a4a2b2193eaf7f86c92abf8c43ca8960821e49108a6a830a90e431093ad95982ee4aff32868b2822b50bfd5fbe1b272ab5c72a21409679ac56f46abc87c4165592bda71f70d4e5568c6358da44b33b73536b5a1a32262285d5ef75adc56126b04166da70dbc4771fe229abdc4a2b710791684a7569d36b21a0f78db4fb8c65725cff66338f7c45f721aec56e2733f53537d3e2cceef155315b8bdc86634a99435425e9b4e4f77792aa34f26a5ae09190e430ae2b2ad6b5bb8945feef725e2826da1a8e5350158277918a25e6692dc4bd46a9ef7718ee0bd442f9b2b3436fc415ddfa37a2d62182720f1282ddaa7a84fd0aea14344a0b1fd83cb376f786339f71103f89055ab7cf)))
(pk 6 28 0x9a93556b35770e437fa85e3c0a9edf76bc93b9cb2692f3f6fda67fa77883a1311b2ecf364c57bbbc723f)))
(br 90
(pk 0 0 0x0)
(br 78
(pk 0 0 0x0)
(br 174
(pk 0 0 0x0)
(br 144
(pk 0 0 0x0)
(br 110
(br 108
(br 101
(pk 9 31 0x3fcff17aff2127c2b9c772bf4fa7fcd121b689d5c5a2f2e9fee3a64509f50c1b1cab9666c15e26fd78ea71646f2ed5d73fe55cac6a218ac45ee6cb88be5f68d17dfc5e2d5dafbd2587642fb7c566436ff8cb948617dfb0533d91957894961bdeecd6ef72a84ef4399b0ecc344e2860b8aecfd12997b9c6a61924c427be1669a6c4afd869bf5fc655dfa78ed589ddd55e420e8d4b33cc7f82727bc8286bb164940b6c8ef21cd61cae9c6bd08482e340915ca26bb219e62f6d4a8af34ab87282a98fecd65911ff3e9b2bb2a7c6274a8ab99336bd76cd6860fe64248666d3a54c90b92eaf1285f3ebb56e86d09f657d9142e1286bcc3286fb87df7ef3dcad5a41bf4c69a222277136a9c4a82af778e379ff86a7eefc41898fe277a138ef9579538f2ba0edfa1d98221ae84bdd7e272306a4a8ad76e58309dcafd8b436bb3834320dca418b9e7fe2edc44cc6322b5f92e12b6412b23cc9c13ee090caeb3fe2d68ba3454eb089c975da54e3efabf8c1710d0626bb13d5cea9576622cd111f394e505e6ba427fcd31d9e684cf382861e673da4d110eaec720c5f3f44ad902d2a25ef568ef09ae81d55dfae3418917b7cc72387)
(pk 9 29 0x12df22e27982c25973dcff367341482864bf19ff7d9c773a28f39b1d9f18d9cd2182b9cc45932439f49712f788a0e7ed5c564dd799bbabb14c7ece307536af5acffef366848a55cdbce058fe9b2f45e10d09281d17c4a9286aa716bfc773ff7418ff78efce35d10d5e7a4e03aff2d61b3ef5bfa9c8b42f787365571fcff799c76f90c6cbbc5f833fc2fbbc7990cd917df4858ba43ab89b439539edfc5e095ff344a9891f1eab45d728954efd4b78f46cc2b8f1d2de17ef2cb7d4eb9038ccadff1fcf16aee2ecce56384c5e46041669e6ef6d5cf67fe099589c2f968c44271c669dc24fda9c9f5b95a838110cba20968f331edea84ddfb26edf62986ab5a7ec663dff4ee210f48d4e450915a0d6e9610d9a39736de8a7fe4fadfc22ff98824ac34ffc08245f0c60c457ec4538eaf668fe17d025798a55c4c9765a2fc4c426cba4ba22ab85a1655ca609dad3fcc42f8c2b7f15ee9fe18a1e9886f78c86b2fe7a2b42b56f60d5371f584c974a548632aeb8894e5739cb07fe72890adb7a351092e779eb745abb87045115743b0e4d1569c716ba502af6693f5))
(br 160
(pk 6 13 0x2bebed58e7913b58e44b0b2a4d27fed2fe1fc3fb687f4f81c7da08e55a239b5e60342d0414c656abcab77ad6270602ce4c223)
(br 158
(pk 0 0 0x0)
(br 198
(pk 8 31 0x3b47387f2aa989556f9538a60a5e6186f07ef32a4da1bfc1449e5a453c3aef2e630a5fd3d3253dc88756974b2f33c53cfdc799bbf0cf1a926c1c66ff6ee314091c862709efc5a072ad532f712fdc7c738fccbf4b0bcc21943bf9115f77491b83056feaa4bd42a70def2690962e1e8374966bf0b78a02f8b0c178ba0def973ccc75ae08e212dd2b5e295659a0d53474f35fc108afe6c0e33195d88dee3d5ac2f986e712bb41a39)
(br 186
(pk 5 14 0x38d7ef31e60d0aee7133480d5fbdce29a4c7a165c4ff695a69d7826a553)
(br 166
(pk 7 27 0x5e09039c79425831913064ad0b2583d9a6d40b4d7ef35396c7cefdc49cd33cdcbe63b941609e213ff0277e33d48705fc9097fb8cad798764cd32b95c8ef141df917f42d35ae6ce27998e3282c408fd9a8da6cbfc7176bc1d2b5fb5311b2f1b33cea5c789f86f78a6d05efd53408c5d2f9bfc5af34d96c7dbf418f10f56f5486b31c96ead253abdffde2e847df97)
(br 196
(pk 1 0 0x71)
(br 182
(pk 2 1 0x7119)
(br 98
(pk 5 12 0x7792c9f23f784e9d0ea110a77198c81da69b)
(pk 9 30 0x477cc86313e70626a7139e2d4b4c2e6d2fe476fd6f4bf0ebcc0598c8e4f89d1d50afde75302ffc3ffdd426d348277e31798268e4ba541d7381d762b5b34cb56b0de2b40a7c913ee49c7e57e475c976d0ade8469c2c0db6898266534832b37b6a5e67cd76a91acbfcb8bf4f9caf3fedd19112d42cbf36604d2bfd9349421d1d6d45f1e6ad1e656ac6a7bd52b679a0dca7d5cb7dd16ac97198ad2abb1f8ad326ff9168864e960289de42e6315d3a0d76e3058bd2a336b3fdd4ad1fa5466b08b5e40895adf5592fde1733599a556e05592cde64740d34a9c56a9fbcffa973a542b9b42c5bd630ae595bb9c662b4a8c85f1b7c52db75c621fbd5a3fba1026163f16ac2b5b9cc6bb15828cc1d65cbc3189df9fe7fbf6bb4a8cc56b7f75793e8b409bcddae5f1943b9a45ef22d43138ca5fb8190baecc7d4c7239c7fc8b4653489c1d2b552f35fca905816cd568c9668365c61a997e0eba04d4ef22f34bdd6e3304efd076a11855320d4fa60b5d4ee07af076453f915c470982da5c95bd7398c5a3f16c1d7632334aad63d6e96bafe20baa47add15aecc6952b44ef213418cc56d7c08b7bf14f7e95f23cc5d6283168f47dabd6b9b))))))))))
(pk 0 0 0x0))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1.result
