import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1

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

private def cellTable : Nat := 0x1000668003e1e478e0008d000158007ec0044200024779dd800809dc76cefbb4781d98000d9d875e001be759d5800429d474cf0ba5000c88004e1d073ce8b9c789cd8001e4001e0e5b95000e38000a40004200228719c5800811c470ce3b850002d382e01c86fe000666f9bd8004f9bc6ece4b75000d58002c9b86de000f7000e98007a1b46ce0004900021362d81b26bcdab5c6d9ad372d61cc6ae0009500040352d44002c4d3b4d000c38005d9a468cd2b450005d800434000eccfb3c6819d80029400168cdb3467199342cc1aa65e0013d000238000ec000360000864991326c840041e002086398d31ec6400394c5b146518932ac440023cc3b0d000a630ac240016e000710002c302c040017cbfafc6097d306be4001ca001805e9798005240012200069000f0800759745ccbaae45d9712eeb81785bcbdadd0004c8002996c5ae000c9000b32d2b416a59e00157000c58006516458cb2ac5000998003496057cb0abc5995d2daae19656e00197000e68001315855cacaad000ce2aaaa40027600170549512a6a84001da00031001068000614c52e000325294929aa44000a8a3a8d000da28aa24001c4a1a845394180064c0029c9fa7c5013d29e9e4002e6000e64e9398005e1384de000ff0004126a9a40014099a65000658006b40007a0002f001118008712c4ae00213001152529412a49e0000f0000624a9212648c96a444b9218007412047e0019e4791d25e8e13046c98a344d9192768c4002d600131000c722a8a11644e000850008b22288400346001b84390d80013c003e20001f000028008940002483a0c421052128210a40c85a05000f6202804003ee000403f8fd80008c003be002150000a1f27c0fa3dc7d9ec3f0f5800148f43cc7f9e5000d71e27810c3bc879dc448ed80030c002c20008a3a8e91d6744002fa000f4398e580031c00386001f9000f31c2704003a86f9bc388dd8001f0dc36c719b4390d91ce6c0ec35c8b9ac568d58002c400124699a500051800548d033c6899d000d2800714000a06599500035192640cc31e0007b0004318a620c630e0008f000a0182600c22fc6697d0006d8006f40006a0020b000018000440044e0022c2d8b516e5a0b82cc5c965001081625840007e002190000b15a5640042c559542b8a915e540ba29e0007e298a5176520bc28e0006d00060142500a227e000af000e480018c000bc4d934270998006609825c4e92c2789517a4a4003b2001dd0003a1224809223e000722388d8004d40034c45914230898002a08821e000b9000c18005b88420c429042188180056c001d43f8fd0002b8007fc0004c3d8f5000160f23c40040e001f41d8750ee3a4003f8398e41f071800170701be001f3000f78000706c1ac368d5000d40d234400380338cc1b8650fa3240031a000d4188618005d40013c2f8bc1805d0c62e08016c498b5000a5800794000942b8ad0002280044c003d60021b000050a22840000e000001384d09e2605212e00200128490a62405411c2a88d0007408a2205810e001a1000b6082200420fe0015d000ac07a1e03e0ee00089000550721c4001381b86d000d980073c00374198640d03180076c000c81785c0c02d80066c000c0158540b0298006c40036c1384d0006804a1202808c1a8440e8218003740012e001370009703a0e01e06c0f83500067800384002fc0b82c060150320a4002ca001430001c022084003c40781d0003701a0640013405814048098005a4001580380c020050260202000c2c80435001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x40020008500800000000000000000000000000000, 0x59640a00000000000000000000000000000000) ∧
    ClosedState 279 (0x60020008500000000000000000000000000000000, 0x59640a00800000000000000000000000000000) ∧
    ClosedState 279 (0x4002000a500000000000000000000000000000000, 0x20059640a00800000000000000000000000000000) ∧
    ClosedState 279 (0x40420008500000000000000000000000000000000, 0x20059642a00800000000000000000000000000000) ∧
    ClosedState 279 (0x40020008500010000000000000000000000000000, 0x20459642a00800000000000000000000000000000) :=
⟨(br 116
(br 118
(br 112
(pk 7 16 0x769dd7a23109a42fd7456eb58e3ec6480a72cc44f0be56c063cd7e65a742facbf46b6d585dcbb2310e795d47b1c963ec234c92dd31c6f5401057ef89f5dcf379175bbda7db70a44abad8e6497cad83f3ccf0521c6e21174069c3497c52eead8305f3be9)
(br 99
(pk 6 22 0xeed6a717844cb0d2d69769854ea5779a7446872dd7585dad5b8439efd085f4b134c5c2f950d6dcd2fdbd0aee543a177590af4b45f)
(br 81
(pk 6 20 0x2a92d8e3d8f17496ae9aa5d6e4f04caa4b638f66da6c2bee350143b4d2efdb1c7abefcaad7484b638141b8f0ffb57dcd5fb1eed28bb3c6b6e85d84b42db17e83c37)
(pk 9 29 0x8f2588c4b2fb948bfe86489e7bb4c0a0ba421084edf6771eef27efa7da7ef1c4c3251e373b4fb4dc210d71ec7125d2d30fd462ea1664843fb5b631ef767b1dcfb86ec2d307bf47b9ada5dd66ee9471356c10a3d0ba6ef5b33ee12ced4658aec9bb3c1a0f2132502501eb486bc91f3141f2d11eaf29d3d0f4fa9bcf53bc8f7d29566a8b17ad9a4373e92d5aa342da685d65fa618fd2e47aa8c950bb4c969d11afd0b4873d9b9927783d4816bd6e3c3f15b3ea52b4d07c7716ba11928fb35b7ee2c5a65a371255ae903f6e6d0ef91aad58aba29d310e78ba0308bd53b845e4e852e325589bcaf94815d2f5b17443da2d0259679f444ccb4e9d2cc42fb48d6de551b81c550dcef1c0380dfbd680de3ccb03f6a62bb568262fb08bf57dd24c6fb9849e1091ead8096ac4cda1b85bfbb090595474210201bd0974e9fd3943cfd8bb53ac64a0f74bd6c5d1681d76af277ac8d28933e1cb197569623733d762e97e9c17c8fcf67d0a85834de52325bae901ed0bb37b586c0bda55877eb0ba4b4aed795928e5c3711865ac4de648fa80602b29735a3c85e84fa0fb7))))
(br 153
(br 133
(pk 8 23 0x826f01e602c5eb0c8a95c752b3acec53ae45a0acc752b2b8ec06190197538a4d61537ac53f2bc2c10991263f37fee4d0d7379d92c8e8d7fd9d635f30175c92bf9a22ff6cf0174dd89d68904ce6eb6b8840b0dde85dc6b5b974379fdc894ecf00597fb5ae4567c1dd26658a3af58743266488a92f666245b3cae857a15bb6e80b86f77e675bd0cd8eee7664fcbe4c4de5aa70a80bf719d7904019ac594b141e2d6b87749a2937dea3b3e23a9d2e150fc05646caf731f5adaea73d)
(br 109
(pk 8 27 0x936b2096798e82276018b84f213948e013300d885f9b539cce6038f0d75d52359d4e52d00aab14525a989d764c9049bcc65ca8a29b31361b72be5051e973da90ce791e5a6a29ad2ba2ca50ebf86645931e73482dd63a8c6cd03a280f9ee57399f4286305abb9eb114c5b584f33d55ac675e269ea9d5887e2e8857aab8d1f526a90ecb48a3adb88f6a7ed5ee5412b038e9ef2d20b2952fbc5a1b57a6f26f11a324f52845d1423314b9ebd4e95eaac46bb30c921039de5eb3d3562577d26d68f52dda80cf95895defa71cad67d4521fa9d146b16feee35a6fee3f82d5712dabf70391f2e4fdaebc97912bf3c57b13d)
(pk 9 32 0x2bd65ac3208dcf91699afd6ea48a0f0daf62dfb8de42988778b07ab5d27788c5f59af5be028b8b74af7ec36eb51c04ef7ee06591b9ea4df2248b94bed619bd1ad6717108af6b3d1fb168b060d5dc0322adc1efde2ce9210151d1733122b30d88c42fa8b078dc453e97425a2bf4d4041e330dc36e93da2d2e21d7095fd9162223bd09bd3157ba566331ddfc74b7a62321f8ebf701b77c86c422ea09ac65d649b14eeb252dd3783ff65704c058ba2fabc669888d56ba4b77f20df5a7cc379a1cce6728176b7700735a632bd07c58f49bd77ee98808bb1e08d5537959add176b0daf4fefdd476b808ba9a211e968a4e79e67908f51eb14c4a5698b55afdcdf0141d385f2abd09268b2be67bbac361508bf633053553a8b6b419140cea8beaf3dbadaf99cecde48d6b746f3277bb954ee3d1afc95c95e84794aa5ae907aa51601af452b30afebf716915fd4e0fca7572107)))
(br 160
(br 166
(pk 9 34 0x862caf8158a2fc5f792af5752a226b14c4f55e8bab71a56e3d792e54ac18035295afa44917da006690757516bd3eadd079e26e7812747691bef5e92c64a2c0a76be9da05312f6dc01d7566b11f541d56a1a4cf0246abc9ad8067f589076e1ed74020a6799203f48037d20d2c35aa7d52806b45bcd8b20cd4fa8206d6cfbe2dd5d17e44af4fad4d22e92d5a831a40918b76a4c52a8581588ba3abf4b78b1f5650be5b811e9bdfa234593507df911dad46e2aaf4961f8babb1e81dd203df069b27f09517df66e3b4fddd25be5d203228a228de8b35611ef059b4a9fa14b14b0dca51a83ab4042ff9d705fb279ebd775629a4b7ad8114aacc111b736a35cf0bf95465bb2c599e6a7a5b89ed6dae1bc790a2ab5b94f6e97e99442236786fed9a77917ccbd7ec1904aeec858f2f50a7a03629766b025f7ae1b88b599a8adf)
(pk 8 22 0x72a6201dad855e7b2f8ef412b3d90f8260f278a33365216750be0747fec953784aaf2f7a3cbc1b9741bd88d59f6e56a280fae610bed64b56a6c1811a62fac55ae95552a683a8e4b26db8bebec64d6ed1ce2ddb2255e537c7baeeb4fb2b4c901ea519298aa86ee0b58adda954aa5552a741d5d58fbc0f568a52ebf555360cbedef61d701d5a8b01fa4cfed5511a23aba955f60782356c435888d7b67e45b280c3f734be3a87e3d5da8dcabed5a913941c110f74a2d9))
(br 90
(br 158
(pk 8 28 0x4213ce9708bfa755569961f51b8cbfabd05f90abd8665af5e84afd9e3311da45d1bcf46f968053d74b1c6665b945a0e08f622fb59162ff12191e9975c11cbc213d084befd16c180f170bf0cbbf6e5e97a75e85e17961b126123aa81c5d58b5d5a053e8cc37418b4d73407734bdd2d351856cabc3b2fc7ae53ea285ec30a8f47501d5d46538132c662115f9945ca7aa11f3ce51bb5cd26b228b5d3763f45f8cd6215028d39ebd7a14a91d5482c69487cd61ba168b84a6ad7168ec7b1e5381557a6384ed8e2e9f40aad479162beb80ac2c3792d70d37bd0dd8d27a2f85fa28d47e1ec18cb6391516a34d07c98d7e50abbac55798d0ed256f06b1cdf56be589b3)
(br 174
(pk 8 19 0x3753aed8ebbc57eea838d30624845aead48add7a1b95af42bd2fcbe614d7a111996bd359f5ae1b9ca5fd8810f4a3eccb5e9f4d7631614ade6aec5f8c3369d868b9f421e53f75c37e90e9b7fd42d2a031eab5e8554ae66e971151d39fa618b3ec1ebda2d84c80a1d9f4079b401c169d62bd74a7a1b725fbcc33962c6e17aee45aeca26b4aedd2fd59b47b5baad2a9976258c59f522e545)
(br 86
(pk 6 20 0x169cbdca950be5f85fd88babd34a2e58d56785f5b8dc2fb595a8a3a1d71a60c650141cb4971be45d27a3488b22072dc849165168940748b5)
(br 78
(pk 8 28 0x5bc58ba24ba5171099465bf86945cd0aa2ecf884cbde4451baab3c5a2b62dadae73833f65c0a3d19e1ff31fcf41c7ade2ab60bfb32cedcad8b0fcc3bea66eace71ed741a7e32031eb62fc670c37628b40a5295b3fbe48add6eda1fd1e653ec5faabdf222dcfb32a456d16bde9642cad8ca46eceea5d7da7e852b6a35b465768a266b6d0348d392e2bf7b945f74a3c2dc30b40d8f74b0c4748f3244cb4bbf8866d9f20b4aba42a8f3288fa0639beaedd68917dbfa5f1232f2608e64ca3bafeae69ccfd868b505d8d089ee95625930ad1c26e1a53e78559385024bfabc501aae7e4b824d381d7a91197f168568c8325c4733620ccb915224958ac4b269f89469f900e472b1f8850a9e9bd462fd474daf25ca7c339d1c2c6573d71079e8b5f5b37b)
(pk 8 34 0x9a1f41c0acab315c851ecf1697da769d62d70f60c645dc78c9acd506b122a9c43164d37c1ae958f751f4ecdc7f3b15df542c08b79785fb5399ce6c46f97a11291e6f3df946fbb2ecbb8f31cbf1a44a7f2ef0a63fa1973a3bcf8fe8a229d334ba17e2ea6b0de84672c7e793577172cc1a57c5d7bd62691cda4eea97653e1350945e65af4147ed2a45f2f37c8bd848fbb4d6b0fa6fe656c5ac60c5d9f62d946515e3c8bae67a0cf47bc0f8d2053e8547d9bdfccb3dd16cda7eea83f9a0a9996e8ff5a34f485f8e3eb285f76043ce5d54a574baf941ce56b8ec25069625e573f87ee93203c3)))))
(br 167
(br 62
(pk 8 29 0x1082f9a571eaf49a0e04fe0a9d805943bb3478ac7b5447f367e2c1fdf51fc8b359f46b072ba63cdae538dfaa7a57566fda2c2a3a8ec9b2ab1831d286d9b3d4a06f9224e7ca458aa7e2fd5e5e6b81d3483d237c5ddd7a142906048ba2bb54f84ed2baab2e1873fd92fcb86b342a7e571fcef1c14fdb34d709acfac3291a7f4fdb726fa145c6baa6397e1fd92f4d676e53bdccdf2a1b59306d2fdd22310813da6f4dee6838b15c0876a5468d298a3ca45d35febc93b4ed6b3d7a120df48b55451acae0af2ad6a884afdfb7ea8d22df4528abdb70954baaca0da7d4192de84a69c02af7b4d62ff1c8b5e9eb8435f69df7a8d63f35610777)
(pk 8 23 0x1cec2067ab249a2c832451ed68b75f63d68833d03b5dd7cedfd914a42f03e3987dcad603a2fc91afd085f168f56b6bba403ea655dd9f0d5dc4bd7c2538af83895aad68f22a456ed741810420e0201351d5067b2e228ee3bf38367d1e37e9ca55686fe72e735239dea8e3a9a86f8e15f9b0c58ee2147934df222fdac2d30c5b2802d60e464c61695022f5e8ba691e9aadcc7aa3ea55529be02969547ad661450f4d30641eb98a41e6a5161eae0b6b58a455ac2857492c030620d7d8ea854fddd6b4537c02376b9af162b41520177993379cef45e2ff1c534eee49))
(br 69
(pk 9 25 0x2622b8efd84aaacb765de7884aabbe54106efe695e8d3a72fcf937da6c2520d729fd148b22eaeb87b8b356b0bf45a6968d66f83045772fcec7928a57e3abe5e859e2141a2c2aa39bcca7a1338a539becf5529134899f5556eaec199e6f95d84ff8a5775d5a6a29da58eae8dc832d2af58852ae57edad9375b08de426f915aeaa834d0033b84edd5d8b1a48a834d10813262e9bcd405884d62d1132fc48db9a433a74d1be8a2ffa12dd9e8b412910a2e2d379bed7114bb46804eebeeb7355743726ebba4fe521d968855a8f45def30ee422eabc371694aa358a3b228c829568a502422eb368b5acde5ae9d22af4370af32ee9c56fa3bd5006eda5060efdc6f906d657ee9350caf6ba7ee122ddfa7216ca67d68d7a62946e45eb935a6375caaa8b8956920dac0652e92955a8a7a1050d7cc1c217288b6e2fa686ed70cb298e0751cafcdfa717457e459880e650ac1bb001c5c64a4b6994a52e537d5a8a58937d0b1dcb4e5fd9)
(br 96
(pk 0 0 0x0)
(br 95
(pk 0 0 0x0)
(br 62
(br 181
(pk 9 24 0x8a41d3b5c87d0b8be95190a9ae7d7669869ca7e96b93515fabd29c84071f9caaec18110be517edba2f90b56d0b9aa556d19bea045ae0db6df612b170bb326966422fcba352ba3faa45904858bcf034c8f6df7ad94af7b5cd5563c3b6095d2102075f55f6ac37c2c65fc8f2ba3f571fb973b0d66e3c7908f4fea4cf852f47e6f1fc1c52e5639341cde37db8a457f453ef0d62cfae929d733c091e9b4e47b1c218b6f99f311be5d0e483fcf8b935143fe3a69bc7b54690fc2ab259e0737aac19ca2eadce56b17ec9a68d70a55e84df6786698c261a78334e96fbbe4b8fc9672c5dae74b505de50feb44b321fb83351419aed50beae459d8af2a45c0e2b641a9483df68374abc5f37af4072bda8be6f19ed2bdfb2b6337a137b1c776642c770a557697e17e8bad215072a45abb8421610256a29fa8b4c5e852a456586b060db16f78452f349acfa0710a90b76dc7d0720e113c07f5ffe8d4b78bcf01c5de93d7e6bda419873c09166a07aa42cfe29b34f3402f225824d3b15b32e522d5e3c2f269ab5bd0af4a79887ab3832bf2cf94b34503f9aac832f8badf77)
(pk 9 31 0x2c4a5acd23d5e8bc5f174ca3283906969a2ed96dc3d3032b7edfb854f717d16ee949db1fb49a5fb09d6ae6b0b95d22f987f77a10addf7ee2fe6df637a4a2dddd842223b0dcb3f1d4560e3d0860c072e83d775ba8eb134d5308f476822e8bef42fd268398f6e8b650a5dcb7825bae9bb2fb0d20963df328355c055890b3a4c966bf506df1dc65bb7ee834137ddfad26d6ec32941b1c75588465e9c3bbeb09df070a8bc45feb0adf0cfd831f8e9fd8b94e556917c7a290fb5daa3d37ac7b4cfb726dd962423b8beb757a291ec18a5063f1dfa41106a0eb4838b85f7483b37321ba8312c050bdd716bd1ba6b4192532075577c775babb3b6172bbfa74212453045f17554974e1de98f43a63384f422fc7e5740eaa8bbbeb17d9a55e501562ad2dd0ab945d53af5fadf01fa5144161451e85f831081dd27d729975c76bf7095f8f45d0bdd0b945f3b5ca2f97ebb195da0e142215b8bcec5f6b5880e8bd6b5cfd10c1b5))
(pk 8 32 0x2595662cb8e2f88546f6bd0b986598d74468289a5ccb5210b561148422783fe8534efdad1f5fb7a53ba572a62b6bf6858bec2574bdfbef3f55f0f556c43efebb4ba17dfa5f9fa69d537da452ab17035f9f6375175b4979e822f8a6a95f61174a5108fa05f7b36f697ad265bd0bf6446a197ea969ac522d65e97b560c837a1359d6bd193da65db8f73ea0d6fae329ad06b70cd58b0a5aa6945))))))))))
(br 106
(br 152
(br 166
(pk 9 34 0x26da60bc339bdd63a99f58c5fa54d37b8faed6b7ea0ef6f4581f4c9baf4fc377d9db99345b6d42b0ea887dec39a0fada76f7e9dc9d082d007fec3aab6abd0a0fbd3237ea69f05a0ca5bf4dc2d494ff3deff17e99fe72854d1a51031496d39cd4f05c2062dc4ab41ca98ec22c6af41f3dcffa74172adc9ff893f5527b31b0a681a4a1cd6875c2f9858b97fd536947d5c162066260fb3756b7efd297bcab6d39bd9cc449ba0b97a5a1d61612eacfcb71f6de625ff0a4949bc3ae0d8758de8449ffa1d7285313cdbf7eac3128eea7ef963aa0925ce9d549bf4964361b09edef41724a6d2b7e6254ab43ecb7a41cc2dbe19be42d20639e1859ac5e6389493774360967ec31f8c21b37b950a3961bbaaa69bba66c7b753857362d5a1b8679a8fa15869d21c5fd5340d550a1b99d86a65b829d28582e66ea54ffe148fd97cd42ffb0ac7b43363fc87de6a755c615e2507caf394290ca7c2ad073950a3f7f)
(br 165
(pk 3 4 0x29d9c9edca74c1)
(br 139
(pk 9 25 0xd9937e9867eb79fd2a53dc985432152c472a8fe82865e8165e3faa8e8766f9a4290eb443df926216860897b7e3b4d8553554ad1666411d30a4b20b192d129a43ff30eb5bf1efb4c4dc9263fab42f8485dac8542c1a3b17b94e57a070dcc2cffe0f0ed2d34d385cffa75508386371630dbc93b24fd0dcce9ad36fcd2f7d681b82a4ffc698d20ac925a9c37ff047c9e50ba57e14280b538ed4b2b5381d8601f9ade67392c90d82dff3dba446c0c727fbfe1290e5a130998cbf24c32a8744936d642ea76ff31bd377fff20f4e106955ac4969b7e23a541b614d9d82661bfebc68799cce4c3458161ffba6b734db1998861bb24e78d1fdcd8c66aa0d0166b57a2434c16ffa105f97bfb1c9038d2f32b15f345f868730cc320634a62623a7e82b6bde2a526b068fc9a4d97fee04c9313a728531357b7e0d1242a113b1277d5ca159ce13136989c29f905bd8131da93991c5635d5d51037bc82c47611d94a9ce6feee979bf3c97339b683baad6068fc0fe77f7c7)
(br 158
(pk 5 15 0x18d8e6b57889954d85f87834c272c30bf2fb94c6b7aa9be87)
(br 160
(pk 6 22 0x1bc57f3c6957fd8c2b9b7834476fdfc7617ab7bc9b8ff39aad716e5bf6fff287f7309535bf42881bde99d2df2145401f7f1b3fc33736f2186cffc2617b37efb216da556b)
(pk 9 26 0x20ff9a6830d99ffe542fc541b448373633ae40e5f118cc5f62f8ec95c9bf8788e21467feac150530c7f841fefc1b4152339fe0da16d717f0db88e0abd80b0be227fc7cffaf20a92dc14215bf0333f420d83afa10fca50378737845f08b49fe03e14bf1184572052bf1988fca06c3bedffc1e618fc0f6f0bf2f82a9303f7e2b68192682157bc2525e539fb7f0ff1ca717e955928225f42d864992be855419a4cacdf6bb12c76f42b1a0d43b9504e460641851de223fab0ff09ee3311d0e53da1cb09ec5ec70887ed60154335f282b85ec5f585c29871c763f9c856396124b4dfa77bde4941aaaa7634769315d68ad4edf01efe9a6b1d887f950b06aae195e2e8b50b1f87f150550dae3b2b550547e24b4d8edf8d86f25bf62581f5eb1f185b00fcded0b61ed345876ad6b9bcfe0f153f7fa2f4a743b7768545b95049e3a0e313c6be9ace2f6de1c3386f8c1c3fa9de4dbaa99c369ac65781f0360c67fd7d3b4374581c058b64be50c7860b9492a6a0cc2c63f0dc963912ea959161a413b1262fb12a73d934343c0f4581f359ba9c85aa8bba52194bf95f0e26ead671050cacfec0cde365ffff3))))))
(br 124
(br 102
(br 161
(pk 6 19 0x6773194a81f76a354603829bc5f29574e65db3e303cbf1f45fd8916f55186dde41a1fb0cac64bf1df2ff2643f314a98cb2e85fd1c43c617ec6676e31d9ddf69aaae4ac50e5a55f9)
(br 101
(pk 7 30 0x15bbbe58e6f3a5eb19b14761d544cde57dc72b7768c959b444e6a8dd239c3885b19d03892bd51d519607698d8ed00e6af5e26af2f64dc370bf5b8ef615db75b66d698fb567b77c9b8785601a0dd8750eb721dbd7a1b0dddafa4eba718ad553ac65d6c6bed305)
(pk 9 28 0x1de9b93d9b4fa876b5f39e990ccb028f534e932ca73ea6a907e30144ffdbbe2f8cb079f626f5452c6bb31b39f554062680c7db3742eae8f49ace8b89e35f6fda61f65a77936dc6763af5f536218156e49c3aaac6749d2bcce1e632d275480bd64e9babd19c9d0fc227aa375996052e8cf34bb1b87a21e32f3f6d3179debd3e8fb3303d1719d17438dd7d47c5ebd11f7d13c5ebd3de626e37517698cfcc7201a9d4c45d4c3b80eed0a2f519375ed519d4e0f32d7ddbf18e8f76d3028fb758cca6568862fa38154e03276a8dd31a928e37e90728e00b7754758ca4c69af64d00fbe34d579d3ac4cb16801cd1eb1a2e52b139cec39de46fb41c8dc67a369bf6eb550d8ec55bd3ea8cab0a2ea9d8c5a3bf4ca36c465b5f957f6aca3e92aa8cacce9ac76e0dd463b2b6fca4ef53aba5e99d0f6eabd133386e018f59f579afc5aa34cb5685bf6c62fbbe8b9487b91826384dd3de467269f55837c6e9c3e2a8fb7ed9b8376ec62d567b748acc8943f0dd00d171ebac5f74adcb72f0dcc77603e33e986ed5a38032c7a7b4d36330dea172f50cb7ed554dcbf)))
(br 87
(br 62
(pk 8 22 0xf807c7e0fd25c300ffee4b6fcb10c87926e6f630cbeb4258fcf61d2b56926da50c8edbf417a83296f7b1a2dbf5524ddc8242cf69524a5bfeeda553b0d627def836412ff3713c3abd03a171069f717e9c8fd57ad8c6924ec2af3bee0f9d63b0df7cbd61410935516257706c8e8b907f712d470d8ff4cb129a5576c3758be1b17d66cbd04ee49913687417f8e1d413ebd4e4bd3b4a5dc77321d0fc8b77bf7f9)
(pk 9 31 0x78f532c21b0e9ce1cce2fcd2537afdc160753aa83d17361f61f6c694a5b82c2f8283fa60956094248494b34b82c0e8b7afd5c713314961b6145cd369efad14b196e8b0486c0e057751777ca58efba69b50cc51dc770ef690d2d4ff208e1857c3788959f69682a3219f586ad6fcd36210f14c532f78fc520921fdc90ebf4286df2c29643ead61ac68e1f6613b24a0f3dc2c733e77e96720921fa5e6d7ee17b998c5ee746a14a33b28d1f874a34a37999314cde8dad03cbe3e9ea073bf7e2583e2c1fa2f0c0f45ca3ad0eb0ce4699eaf65dfeeb6ab472c382192194bb58e19e97e432bb30c7eeebe425629583d4714e1e722fb992f092a2fec47343871ecd2bd5d81df24353ab4a3efb190e82efab58e2c24f7584f798cfb6fcb4111f4fb1f9f21fe6d12ce5de7434d8852f507a1e6c53cc9b1b06cb103f863df8a8721ddd9b486638db0c7e01e8d0e6f28c3a230383d7a097b61f51c1d1b21ab74cc663bd9724450e3bfdce0b338faa54e6f4381c4629ed632a97e58f74a7ad275ea0d1a58cb43ec3c2d226dc304ab0f545eb56277390eede4ef04d4efdfe4dd))
(pk 9 34 0xa8033171d2cad050b94683bf664e0f8967221f33337e0b43bad840e8780c54a3858a70f18f535f0064f0b77e76add7a3bfdcee63d880fc6fa1f63e81c7d9c8fbd635f0e616f7a177ee78994ab12d2c40343b98ca1696079f50ea3a15070c4b77aa1c96d52df83d0b6151bd0ab5df1afb0cab0b81996a5b49eafdc0345d63f208d1f37f0ec277d127cb2d0aad730e68c563a1e8207029ddfbc583ea2caf8157a8742be43cb745a16c5ef192eff745ea9f2eec27b77c33dda2e0ab4a66c74a76bba2c0e0199c01de83c69a3a2f54befba2380f0ab9568f4357f73f782c212ddc74a4f7a621631df70f185bfb92c7d826df9dc7e1ecfdc1c361df799c250cd501e2e857351cac96038c71f8cdf2d3508f920a147f8ddf3d4cba549f272779f4fdc2411a5d39fb97a2ea9344ccb34b4d876e1f669b11a49b0758af4f64b637719f7e142a406558b4309d6925855470f01e37ad17e518fc39c612f1a907f0e19fc8d3a6770e547aa8b91)))
(br 159
(br 172
(pk 8 24 0x162ff7b889ff0a9b67dcc0deae3a8dfb9eca7c244888ba57e08d2f129e4d1d3f774ee8767cedc7006fa31fb7f612d476943bf7064fddd0959f11d0e83339f58ea3bdc77a39a35954450ab6956f59f737ee7b06f8ec2750899dca4041e9d16cfa870ddfebd3ff9c88c3cc098b536cfa1444089edae553f47d8eff11af7d080e86614290b0e7a13b174aa956f037a396dc5e673a32af29cc1e5e5f87bcd3ba3a877333954f7b28f97a03225760c7d0f2af49628655589697aed00605c5a6f1ef0fff6e5c967ccb61f01e8e11aca6e55041112bf69f8138e51bb904bf0de22f7bb)
(pk 8 21 0x5194747027b5729500c5fa14bb7bbd0b1c393b39a183b86cec7b8e90d2624e542257874346be5758f423685518348964c1223b1b8e24cef7616e8bd2bda1d7ea0f7a15cd93b41280fd61d04dacd359430128ffe04eec0751c0321ceb1f9d505f9d6c721f33b58c2edea3578086d0a7b7eee508bacbb2f04a1dda5933bba5443e61d96e9c3487ac912bb35bb5cc9b874bb8bb5da63983aa7a3094470dff3fe1748e11cecb0dd94acbbc86cfdd1cb730cd0b686bb179bfccaf2fd54760339fea95003119f935fb0162fc86bb551da152a9f8f7d6ee1ec067210ce7357622e51de5444abd0afdb3f479d26bb7f71773b461ad5405dfab26a3e63908a7e9512676fdc44846cae128f9f759d130775f47fd0c1))
(br 166
(br 188
(br 54
(pk 8 28 0x30bbd3a67029fbfdff69b1894f56fca47f903125a6c2017c976ae5a6ef34abc50a91f9ff9b8695a65a63f92ecef6f8c6999de3d57bfd340ebd792f78fab9f7d8a05a62d29b5b5f26e0977e8677cef31fbcc9368c3e8affbe68c95bf66d613386e249beff69942ed21d90b2a60c0a2d9ea7bc40c7e9b4fc491f74c66dfb984afd1c809818dc64ef00c58e6778157232d37ebbe25103ff911bf07ce0b017899ea7c89322677e81d761f408b53afd338cff9ff62636feb8a507cdf77dfa4986eef2cdaf78b4046947a3973a7)
(br 61
(pk 8 24 0x5e9a4df83768b68b41f20e9c83b10dc45a19f6c6856fcf781258922cbdc91bd52731d94c5f96f1f12fb4b38d47fe10c3f3ed0aa3768d284a6fbfdbf2d3f63fdde3f0ec5a530b897da25d394e731fc596608df026314db4d22d9d0edac435793e926a7732e49f67798ded1c9da042d693ae0af7bf340179a5b46fbbc4a1f71034171bffe111e92b1f1a5377bc5b7677c5effbbe83e1db4a2e693608b44642a240ee690f9269fdc9458ea91c698d00d373fc08c79a2d1f85ab24df7e19290d8ac6a149baf406da0fd63efaa29824cd5b8baeb875e9422316c4b83edfa8cce690a7bedfe3319683ec8ff43254dceffbc24a0bbe75fc9dfb93bcefdb97b3633221f61c46c7488f5ef7c87db4af4e65b637eacd5d7)
(br 47
(pk 9 35 0x3fc1294de268b5d83ac45f9ac028bf5dbbeaf4a9fe98cdbf4d7c9563343741a9c663bc520e2fcec398ffbe4623fdf7f9033fcb7ef25815fa7ff89a0cff1b13c3a83e6f2658b60188187df24ed72331185fd88aa254592dfe0950c4f16dfa018818fca153e9956f4ff1863f1953fbcb40183754f53f63f4885bfe52027bdde64a19687411031688d7a5fb7caa47ffc0a2300a7d9694a6e0f712cd1757aa710326e3b07d8ee683faf47c778112fc4cf7efd0b543b2d26b7fb46f8a6e68337c5d03a466dff462a87e1ba9fdeb13f5bed2489bea77f949fe64b8c9d197165276d88b4ab7a2321a44a141906d22e98f8cd6891df53cd006fa7bc14018fcd245b7cef9b4ab9bd0cfba593644ed34b159ba44fa24af4967b37f7e179bf8c9aa715fc6a46f8dc3202e0caaeb6394c7547e623afb45f981e330cfa86a3457d5e41d461bffd9187657a59fd1f64b1c9de022d038ef3e8cff9358eec9d3ed50bc5b7a11ed8887779f436079bd7)
(pk 9 36 0x1f817f345abdf79ef6f24dc69347ea725d89630b85a726b60ee6bd47bcda12937382dde7edb4a7bd49d7ef32d7a391966e4b7eb1a53345e968f464471f3b44a7d349ada174581196b98bf45cd0dbc4d649d8a4365e13677df3beef7a9ef830ed370388908eab9b1a531ebad0e658d3f27cde81f5cfb012f7dbf4d0287f54667d21eddda1bb3741a9c96043b7bd8e7d258b6670153a2d05d7a854180c02cefd50dd4e98a0bb0af5061ec7ec85a85119ed857a5258eb934cc9bd63b6c63e2da0c0e5d0b54e0183edf03b018a6c70dbd0a6e6a149af6bd16d88ef1db09ee3d7581f2dc5a64a591c935ecefc0c01aa8ec723324f3693722c5feb85b769ec0e4dd6e8cf46fd47d021df3ff2fb2cb1dd734fab24b2df2dd2c7b5cc9acee4a589181eec5f51d969ea7d41a3ea723e5b3fe2c77a9dbf16d176d0b5ef1eaf40496df9377332da42d6f8b2c7b1459631f5e937ef87dd798f0a07433e43ed2def295387effc691))))
(br 156
(pk 8 22 0x33fc20734551101a0c5e80ce765df7794b3948c0183895fa4ea7ea42912937616fd737d8b4eeb7fef27f5e08d6b0c3d10c8c11045fb6177bdec49144fbaaf2ce180c19e6e5ef24121b149224a855cb145b1d05bfd26e3752212b7ee90dce65affad0a52ff50f43b3f044f7cfd4c262ca7e968541619be2d7eaad3252bc806c37bcef7797eac2df825adcda3ae147a32077bd5a75c126e08ce803bb27440f94730992f0b0ceb438ca0b0d5f2272b0a1f21d8a867d877f2b9b0ce90696c74d895892b61cce13c1325a9b19ce6209506367753f62f581284c8190b43e43d7825b17bcf7e181)
(br 172
(pk 8 26 0x628bd3f1d8f62f955577902fc342965eff682e829f894635079be5250496c8ed5586ad1efe42f1d9be77f68519ae6fb26d3f374aac6bdc744df249536f24766fe350ac34fdde44ae35eeb91f38c2622589ac12acf35b8bb73b21317e19dcfa110d367b7bd1f2d10a03e504ab148b19ea1ecb5a07fe42fc9bddd315de75d91d8d7e847598bae3bd03daf9ce0b8ce3b4c5be127fb82759d67bc2be572c577504de7f9d92b64b7f427a1b10cdcf94b27f896b4bedbf8d875db9b16c8bd0a67416ba54667aa7e2493fee8fb297793a4a7ae81c3ee33103095164ddef41ac4377b3ba04b141add5a0201492bb17404371181d4a16fb2f4cff27fb7c5a4f25402dbd76b93179b0c253e7d09e87ba24b3f0dd0a3327ef43365967118b4116fb95a43ba3)
(br 180
(pk 8 30 0x17a17f6759980b1781576f91e874a6c9bbc84cce697bdfa9fb3264df24df75a6c44d600dbc11bb1e8cdece7860760316f98bcdf5e3af1a75d7d9337be4533d999ac7b0e326bbc26e98cf6ed0270e5f8c3f847b3f043d79110ebdac84a02d87ee44fc40c072a1ee757746006af23d64c250461c3aa37b390d8877b630fb9d7d5fbe4de39428ed2a9b1ecd640c87eb7eac212bbac690e5943ae4ab55e3b37d2a12f3172c4d5a535a987d9c88809bc91d813e75e957758d4284a39617597e619f95e53778892bf4989375d19d7c0b1be7a4addfa1)
(pk 9 28 0x9fd744a910dac74dfabe66807c6badee17c7d46025893563a629d19ee00c8764e0b9fb19df07046bb3a5cb0d0ac6b747beb84b42a3e6f02693192a8cec8643e670dbf5013dffc7b93406527bc1ca3ef8a7f55c808e44bffa761f0897744a206629d9df58eb9fb19fc8e801d7562c3e25662c605fd989eb0886cafced8a3de8ceefbce639c3e1376dc4d74bd11bb58d6e876fdbde12a9b53f1a7cc7a509ee8fac4a6c64c6c9fe3eeba3bba6e6efc1f2fb43518fd80fdec3f8daa7fa912c397599dee12b9b0d0ab29fbff5d251ef05c3919e3e2363154e414497acb1b6afb823abdf610da7e3de8d87dae525a3deb424bfc8621845b5f3975b945b9bced25606f766d0b4dd0f7af30b0b4c94769dff8ff3b9f8badbbdfa8df461367d9dbe48966d591baff192a1c03098f7d73be0587ca3f79efa7aa6bc892fa453635d8f404ef89b6f4288f1a58cd636286c496bc24cfdfa9df39b152b8d630d2d9a31f2929627b9ad8d0b8d21c1faa18d9aa73b47eba3dd8bae1da9569540da1dd267759ff2a65b0b150f9d9549243636bafb4fca55a5a82fe849d630156acb7cff7b)))))
(br 173
(br 122
(pk 8 23 0x7e321d0d94c468545c326f8122f6e2fc5b038649bac8b6efff813fa04406fda763856b488802ef53873df7e9ed361a08d942801b4848a46941fbdee5745b75e381d587b8285290117e2f044c8047e08fee3963f4836bb0e8ac7e6e858deabaa214fa0075b7b06006e9bd8b22dace9b72f50612eb005c5c38ad177bcb67483aaf31ee560956968d28316bfc5b37c91859070e191cc29d2ef4b)
(br 112
(pk 7 16 0x9d1f60c7a8bbd7e2d88b568b8ba833ebf45fff984dd14affbd23e837b83c07990fd0b59048d73a0fd3a0456f796c72e94ea8d12e9191eaecfa05348dd1c9fe3f835a0fce948d2c835baf4366f87)
(br 102
(pk 9 28 0xc25b985d33a17f16af23f618e45300503e0406398217e529567cf63d830ad742748962d9b90a1fb9e1fd20cc27ec1098e4f61b43c2e1b9d245ce93b623942d516e1e075cbb55436871fb3adf816086e529b9540a830dddb4e0f6b5764dd0ee91f50faec37c81b8a64ed03ede8c00ec8371cae87eebf7c3f0683d8a5a50dd3a05ef8c8750e0f6fda603fea9d061bd698f64f6298819267b39c3dc8a6bb82589f5bf66e3252ec3f53aa8104a1e7b594386ff52c4bb019deaab748b4287e870e97bccfa0f1e91a45bf4a36f4a41e9b95e6f2f45e206b72fd3a073f6c8efd719c2ac3ef3175621b8156eaa77c7ee97ed86858ad0b37a1c44e746589c9cd0e1d11a1b814fac751bd99885bd76b1ced9d0dab5068703aa9ba22cfa0711a03028033d4196e5f957b4570e078dc73d63b54c365a01a64fa23a0d4eaf112ec7a0742abddaacb2768cc768c5a07e387b0e85bdc2d8fab18b13c539d1741fde8b47a3ec3a140a01562ef16abca16b3da834b)
(pk 8 27 0xf717e4703c7472b251a9a08f507574e9eb044f411518f66ceb19a163f00acbb50a9b0fcd6f79f472eb03926acb2391ba566be6c722e397588d8ee6df8ca58852bbcc06b91bac525b1d46779015298f64a37ba1f5c87fdc35c46fb47c46448759359410faf74eaba23413423dd1247e2f4607f33a51f9d3d63d0060f760743f51b147d9dedfae5fab981c52f4bbca1647fde51fee83574c19e95247dda077b07edf419fbb0cac58d5dfa14f6527b96837ad))))
(br 96
(br 215
(pk 8 25 0x31c64ad4e53cd3dd0e3eb8c3758ff9343c466b34830d0dde5f2c5c6b13586eb688c1e654b7e6314d38cfee7ee06e1ab1ff3ff7e8756a941effef90d24a56206692953446df8a5a77eef631cd31b4bf5620f119ad86837ee348dcfdeaab75c7ce312d4805528621f4853820dfdc3f3185562fd0dc3f3d0e870ea8a77619af225d39afde3f7e907a2eaa562bf249b4a7ba8c7b37f7ef9698480aa1b7e9a4926d897bebf0fda64eff94cfde3f6e5b83c3bc737959bfc661a690eb46d2d381e7a6fdec63efcc83d1fc3a149b61f30544b1fbc4d460f7483f8ba9da61bac54851a978d5d35fbc4d62af2ad0dffcbf)
(pk 9 24 0x1058fccd869f94e33b92ef9ee1987ead6283e29fe93b0b867ae0687fd209472761030944bd742e6e7fb14ff85320fdbf7bca7541dc2aa958d9feaa1da94654eed1b97632434d42b9b0d5424197bfdcc656a186eaa9a218ed5e7fd9b4ad5621f5287deb82452298bfbc39bdffd19e84f4385462f198c84bfb9fb9ae5de37b7fefc0a9e94a63a33918d35ed0aff1cf6c11ec3f12c1fb427bff3b6ec24b48ff9b86198b857e67f72b5bf390edfe090dab58652948e40914da6ee081a7a1048157af90da1c1efd5bc5da61f9efd219c7ba97fc1c858870781ce4eceddfa2e1f634a9334825ae324dfddefaa0683dfbabaf78ed0e69a715b0424993a119c7e0937bef2ddcc6e9ee44d5e439a70ba0e66e361dab0c84a1cd98d177bdae35f569ed04d27eac42fff3fdbec731c7e86a31fe77a61dbdc1fb583f34ffe683eb377e0698ded8a64f90fc67f7187f769b7e12294c7bf6b82446fdea8c3685fbb98e50422561b871043bdaf925f425234d7962412095fbdf60fe7e10ffdefa38a4875a21b0d558dae097bd6d5630a6e097b107f7a353b9))
(br 180
(br 61
(pk 9 29 0x7344837364948726c6df2221e954221be608c3894c604fd4f79f4fdfb8e42f7377d3402370a1597bf7118b67d5b8af9ac945f8f53f4d84c43859a6b2dfbf7016b84822e7760886cf90dab7ee85a68163fd0b017ef7746519a7cc548fa9d8c696fa0dfa87550ab5c4ffd8433ea553f7ee394dd3476a31eaecb72fc9b1508f597dcbb52df9f562694d558b19c9b9a46ebb45b556b30f8b60dcda1632099edd687611116d87c76851188e9b552987beb2f3aee4926ef2632179aa737d55d202e8e7ea9d58c3351716d54ad0ba630c4a37cc32d3594fc722f7ef2a29dec2208ab04dd62bf33f24d8af09a612d74fc727a2926ffc5473c617c5dd91774bf404ef3fe7e43c2dfbaa947593addeaafdcd7347e033197746c217c288dfb0a84a7b0fcc249cd8eb60ac39168753a8e117782b87c872d8bf3e8d2a36316cb30e7d21c4798432f3d9d16ebd950aa1cb386673e8b715c63b14fe4433bf6e363eaf5be14f996cf9327308af411b70a8cbe40b1f1cd120d1961a6d2aeb04c5302d765f9ae9ad60168f9efa1)
(pk 9 34 0x3794608b7ddbe446670d8374a942ed1d0270e09596046edf41d26f696c53bd044a3530abe4362daf66c519be12bf4033e99eee17176b2238617aec2a1b2fcb2762ee17c23d0bd6d7ee9fa1c7af9322b056b4ef1ea162bc30d87aebebbb226a9fee7bd54037e8fb35987fb9ba3f2ec2840b0882651ddb0a991f151e916aabb6b19f4231b5d1f0dd5e02d0ef6de9f8dd3ebb4091d1dbf719591da67e4442f619c87e1f44489bb0444a298032f17e331505e374b96f7ba30bdf2150e8bf5dabcbba37ee5419157c9bcf6394ae1f0e4f43617aec1f8de7b0dffd657a177b4df5d8552a3dc3a8c447fc5a4d87c37ccc60f58fff988c95bb5539a4a26e0d430cc24115f5b20947e5dfee390267e633beb1bc4314eecaf838a5125da4a13effb5bac526d1ccd7ef4fdfb4a7ebd7c95cf8ccb23f10c09d7b7c020bc0602defac19f35dbadda118f833111e8bdd73f1fe86103c3852e5fb39319a75c532ef98768e8e67c1514e302a2e47ea87a0e861dd89cca6d2299a53a15175ae5f886892bdcfac1151eec076719cc8077353c239c7ca48fdedbfa1e9))
(pk 9 23 0x518d21eb77bc0a5956c5d9baf46601a23653f1c80854931d28e14550f9b03fe4aac7737eaa30dd1748bde7b02ab5fbe981a8b48aed481e018868b1d01f1b0c77811bc6e02d3adc3b8f95407be00dcd460ffd31a9ff2c917cf5c3f63b758886f640943a1bb5dec23471be623dc2a7ea310c1e1259c331ff73200c634286ffa7edf80873b2eb7b0aa7e850dbe548f74ed30ccd8c6671d0b034e5ae966f8851470ebf69f8358ab91985ff5790ca9131ff297586eafb27ff7912b0c9dfddef28f463f30d59be85224442a39190347afd90ca6edb20f466c48890c0a196b29fc8a6bbeea62191dcfc778d8652637aed469965316c7561159c8767f86872adef17714ab7d4036d37e12af47aff2b00bf78e5ec6f1e90d56c8e89fb088eacfd8d2afe4f72a8a847bb30f7587d3124c373616c3334562b32c3e05226197baa80f6fbb044f43bc447b46d382dffa6bb56e153dc7b9acf5778e0b665a547a6953078c9ee7fe4c56f602c3745d64bf06c69a745aa8e5d226b7bdce98ba8e17f7a2b6594e5b03ffc6f334662bfcef7bc40ca5fbb0d0b4d97a2da99fe9a1e4da691fbdb23fb1))))))))
(br 101
(br 161
(br 139
(pk 9 30 0x482a7e01a64beeee6e3c761a72ae747fa6b0b6bc1909e331889cd77852e19abc6b3b2e5370d8d0a11c7015fa358ed771e63a1a16c2c697b683bc74b98ff272b22b29cec47591c83fa31b00b02a7e562b2fc7b018588192623b0cd7722d7ee56ebf5e626d9b2bf0fb3e731f7169593519872a61e304487c1f7b973c22172ad030451376284a5cd36c311c0a34a44da9fa9c07c9317e64c3f9821ff05935d536f6aa856290405f5f4fc7ae13420177657a4c6845b293516a3c93731b31b59fec2690723f461e4c1af42c8588a8d8437ae089590bafa72f405998cbe5dc3b1ca16567b56b98458409bb0b50e1ecfa3e8503c87861c8d95e08e3885c77a80b0446c8fe188ff9321695fabfe7f9fb0a7f96a3ea751aeddc460fc5a7e9f7fc478c234b7b153b1af4d24b351ddad7643d5479ad88c065c97afd02ff838721fbe52ae632bb61518d5faaacfb1c8c3722fe08f5e2171dea6be161b3e0eee50a3647da12170423798e70b3f9059a102ce61fb4dfa851d85fc14daeacfb0cb876965c8957adcd2bafd7559287dc0a3b47d9f6163a6e69e4a0b086cc31f72bc0be33995e05b3ecf792c7333ba520de1b98e405b3d5e823395b3)
(br 115
(pk 8 30 0x1bcb4d4fa238089252072b2abfb5c3f411b05fd50f1bdee5d4dfe4875eb073545fe38fe120173b88906c81175a57c93b8b4de417b993c975813aa7b08f3610de2208ab63b9b3d66ec356f6106a5d463282e67a87ecf22413758cf7737ac90fcd2bab5d3b5e116395f65760991036ee6f3fa1d043f0691209bac4aa08d9483c5a15f89b7d78df2e378b708362ff1c575a94b3c1eb1b2588b42411321dc46ed0c9b3bfc86f2561c3f323963a8d85d1357ae522773797304998df2cc7d6f19aba7b8b377870176a8232dafd3acf87e416ba9274df2d31d5e368f74add95d06e1dfa6f07d903699fce3)
(pk 9 30 0x187d871cf775a3c6423dbb26f941119ae3327345b85121ae33a9ee57c0b2a1d6c67af98e1c5d6dd7d6c83ee4696e7faf0cd757d2ea33579bc996872782b6223c12f9594120c2d622a56873e9ee324150a6ac94b7af7aac926d9f57a3d72c621bf9f4c6acd45a3626d04fe322d01f5ecab48c663af0171a9ffafa3e3ff1c7b3c57c66698c1487331fdde046dd59d7ec4d2578db0fcabb95ede02c21cac62704641f6e23e3342d0564463aa241302ae4a6f096e123bb1bdc24edc6cd769957c9bc05aeac7f246326c399e127256f0d81e7f0461d9e238f8aee3119bf5edc1b2788d0162d05b4aae412c75e3ab4f300e917f328ff1f47813092c99b025a4b14a828128fc2c8f8fc091850b650f32d727db70defe23254dec9b0f95f0dacb8c56ee5bf33acde02e95068cbc964c0592af7730566ec8ca8f8ea3dbfcb877ba4932bf6e7d47b19bc11792c9b1f32b284059fc0ab25837618cc76efeae86d4d16ff9fe6f9b2bc9e61b349b4b78731d2aa3612be946f6377318290475b23fccc2bcc7702c2bcedfc85c116886eea354e8f5d5cc6ce6825b1af5ea100bac957dc05855fe529d4d005ebd2a32bb0160a331d5d2a6d8e44bf)))
(br 143
(pk 9 28 0x2d429be0553b5ecb94a50bae584d5faaf16b590a2aaebb4c24b8b76f19a32f5740a2d0ba979ac5a214d6f4d889b03bb7690b7a1235919ca8335c898916e303c57097f8e5cae9618c9ab271e19873f6ccc604ddff94bba5ee5216d601ada39590aa0dfb61f64d8637e157a1e08b3753b0b5ca42b590a5e3b2cf1abcc7765f81167d5e2f1cd18546beee8cc9b7a7297eb24951f728f1b0fbc9005cae06c9a1d663a0e8846bfda8cdec9855064ac7de48269bf91268f92a1a4954e6a17cb82a224dd92be832c99599d42d0ebda6b98f0ba5554e91327d2a3e04bfcd4a45fb5edd5d3182893ed08e7637992f26d93b276f288c0f8e0d78d8eb27d7aabcc7c0c3d4ae5564f29ff9e63a71af9fe0e635d919ae6395792ed53bffe4d7bd4d859abae82ff1953b79f22f37abde4b4d9e214d7fa6d7a0764dca31abc747d62832d2dc33190cdbd5ed6e53afb1b42c987afc8171bc7dc0a070b7b4c7e492bfea71d61c7d2b564ac640af920bbcd58cb38ffe833481cd60377)
(br 152
(br 158
(pk 5 15 0x31d4f8492a7ec51c98526826f17ec37ca1d2a3b)
(br 166
(br 167
(pk 7 25 0x1fcada15869fbba63ffd561569dd6a4943f34d2dde4d3fd05bc73421d42ddd731fcd2fd4987e8525b0dcac39b4ff6f85e53a7126e6c363b943f53a5584acb4556b8f01c565aae1f6a4af55d730d3f05fa4c2285c0c2ff99ff84d447dfd4ebaab9363caad6031fcde230fc57ffb547cdf1acb5629a0fcb665038d6446abad383f35bd43)
(pk 9 23 0xf2412b0c62f32bbf8ae3f21d5aeaee94f1f4d888a6fd0eadd2631f933f27e494a6561295e145729dbcec1126f9e127eeed790a9b2fcf6ad7515aba1656c930944497e2d6314f0bbaaf47d0a951d85fcfcbc4d92655f24c7ae9fabd1f11ab5d49b128d7726b80ba7e2d47c25c261ee9bc5ce788e38d58ff213f578e01abc3ae675f19ca8bf1cdae11f2c3fe0192dafd22b98eff5a6255ede378feacd6d5a85d261af337c3856c6ff92a554b4dabc56d4d3ae24dbdd237bff7cb7749a46fc688f4ce6636162bb56f8578c570e5a35d26f917b1cada45fe01c79cd843b2f11b18b51e87a73900634d628310f5e468440b3b42d80cbc2fc7aa76ff85e5fadcaf7a803216d7aa7f533fdae7f42c0ef62ad7956151f29ab45aa121daf2235b5d7ab7233c91fea629ed42a0e1d367a80b2bcbf3581ca72997908bd5363a54532f17e1d57a1954933fdfc5fb1d4ede65e5))
(br 156
(pk 7 24 0x72b982de4617cc5aa49129bb4fe6f8b5ec9749885f31b00c63c233b9416106a0c496dd545b63b159321f9409abe663153082885f29fd8cbf31dec498458a3efb441f31bff1bf72a1dec3653dd4fc48bfc5bcd842b86f9)
(br 171
(pk 8 26 0x7fb99f45a61013c27f5bff8ac54778ce76d31b9d68ac142f731b3fd058f62d295ac4998cffe6576992c0a3b35a3c36fe567fa16ae288e18a09aab5854153b09b49bde060aa1b0f33135e359fce4498ed34465a050b7b5dd7cefc4fd5e7d35e318ce714751d98bcc475c8ae37750ed4e56a5ff7d95a453f215cce60d0ae24e44897ab669a1f01a7212bf6e485bea6980cb7d7217195f4ec23c92f4160bce7ba105c2a933691c5f6addd4b8453f53806192ab6393b0fea50e54e01e9db4bd16d4eb763433fcc556c3b01b9814d6c25f6fe16d0d22a7cdc15626ea39de80ffe7d3585f8cc6661272e5b2448e61d7093e61a3502a90a7370be0fa0b3a6ea1597d3bd9fe07632d53)
(pk 9 24 0x3d2ee5395fc5aa63314b7aa815391d02a726b29d737c0895b7b14d6ad1c8ccae6bcbdd403dfc74c9f923372a0fcb084b851e0981f860da4a01bb41abea8741a7e0ed53c982330c36e8f1b0abb58dbc47dbdec3b9715b7eac6845d282099ecc6de9f834bcc3068a72e4bd7a7e6182b92b1bfb50eabca0e959fce48f02fcff81f76f1cb0cc30581882de3a494132be3197db8d5054c2eaf6c275017679125729a08bc44ba8a856babd9a1522ab1272520d24b5edba29c28de61dfa8b4134db0c22856b792792a610deb2679306108395f64a150542530c0ffe91215acd485d717387ebcbd2d1ac74df0b7b4bc11a05ca95e57bedbf28ff768b6a67d6314c1c07835b986d63fd26ded71a96e2a82d76995bb687f412ba4db7586d753c2c21ff8070a628bc74a46c0190c960f006aedf8926fb369ab5ca502600d9b436a642f9422565bd743255f7fa986fa90bed6185443be99657d7a2da0cde07432df1ff9ac3fd79c822e511c1a56d7215124df488cda6dfb5f6e8d46ad7df9bcd23553cdbf4ae155bbbe6f8721e832e54a146f94a9f0c10878a74e0e34cbdfa43e448735e24c0629b42c27ebf8ea3515079bc268961edc15831bf1ffbdcbf3)))))
(br 188
(br 62
(br 166
(pk 8 29 0x776b57f399a50ec64deda709e464b12acb6e352bd9492268841d0ec624b3d4caaaf8afc6659a5da9a5b00f4e235d55aa34d2b72bebd67bf40976694aa1ccb11af496df9f482c3a2fcafadddbdf0fc9a82ea6951dbaddebb63937351d4cb2256ec6efaa9f5da13cfaeb67b950e44adebccbfe7faabbe02ad31da99446df2b60c6faab1aec255d4aa0e03978df831be7f25c1710b588343cd3298da9f45b37cd63aa6eba0be696df963b9576659f47d6535af6c416d4cb1ed34a0cff072ade807fd212abf5df34a9edc58ddbbe215eb295a04b3758f97616e9ca7b701f5d4fa11aa63334b9b19ad484b53d693713bfeef5585)
(br 174
(pk 5 13 0x29eda128b4abd6be10bd4c09ad4114c6f8ff0c653b5d47b3295)
(br 156
(pk 5 14 0x5bb0be4b75317e1b729a4d672aed7d854742bbfac7ffcd6d1cdde0947586df1df5575)
(br 117
(pk 5 20 0xc9e317b0b40c8937d0a33cbce5d65d8aa5df2e54da0986ff557f0da543a3b)
(br 171
(pk 8 27 0xffcc87c7f7e8d290daea75b7094c470f57ebfb7ea70116c7f4337dae217b1347207c2020511ca6734d0794dae211bec4665896d8cdf7b3266f63bb2f066e66afe763da916d3fbd991fcae96c46bd1ffac2a7d3781c2f5b6eca42faa3de309e438607f7edf656f12ee8e44719ff5b4b4a0bf3eb1bf54e39553fd75b77c7fd3bec7f63218bf976b9fba7dca4d7024d9b68198d1235d747b4bf2876df1fcb4a46ab469b96b43df3c985fd62d85f6201f58bbed0337ca41a76ff7b1cbbe4b1ac3d4e2d9de5030101f5f572b5c7f72d6ada6f8f6b1619be8601ab9b457bf8f553550bd0d7d5cab249ae636f92b4866cc67fa6ab58d4dae3db1b591a51a65954b62feba6306bbed7355394a7ec9b0c0562ed32d9b9bf7605f9bd8aed5442676e8c9f385)
(pk 8 29 0xd347c07127e80fa75fca6418f9f5caefaf40e4bff6bada728116d4e6937d757b1a60d5a64c0ebd015daa8fefaad20d5acf2133c8cc36dc31fcaeb5dab3d5a0769b58aef2a90d706826baa73aeee09bd8c0ec9aaadb7d4e5588d281554c23370484b6d0cff92ffbca9a41aa04c297bea5b7185fa0b3fc74b1a71d46652bac29362f3994efe7fa958dec5a5398bc084285ad2174df29fa09c80235d743adf87b7f5750bfe5750a5f8077f295d84a7eeba9743137066904378f98cfcda5ce5751d95a7f32b17cedd))))))
(br 44
(br 122
(pk 8 33 0x2a8fc1fff83fc534dfdfa1ae2bfd1f37f3538fec304e672c330d3aaa5a7d5ebd7e83618caea46915791130e942c68716be248fa9deef9238d4173694e4bfe691fc2377e11bfe2d32a758f5e2df7e2d6590e2dc7d4e1ad97319094febaac4cb41a0ba3e5396bfeb5dcaa20dddacd20f0385b5ab7015bf85c0f7785b4e915281e3e8fd8d6e56a94ef417e995487db77eada7b16b1bbea734ab472521d85)
(pk 9 23 0xdfb7ddcda52b94ac2baa5c1aa7197fc123bc16b8ca17e65ff23eeebaac4efbfd22779e532eb922d6c91d331c24ff0f53865ff1aa99dc653bc888c416a405870e8d26adf016c4dfdb54e3287c7137b1dc2f737df9dda6a725bdab57dada52b0d46fe5530abaf6ba9ada9cef2925b4d5b0a352961ab4cdbfa1b41aa83da6652d3bb5c6fb2bb5cc49834fa826a99ffa328780fa3ff1dccab4a477ffd55b5f29612d35ca5bf85cc6ff7eaba824c72fd8d11d238667dfe6503948b5751f8466fca5fa46ac5fe7fe307853aeff651683f0d02475ec51efc0f7b63489bd8d28ffd5eb976a090e5ac356bf8933f5a33f5ff7e8767b53687585cd0b8af0f7f2fb6d7ee4ff59825d6b4a4beafd2847632c52d1fe5aaa91294ff865921ffc7e2aeb9fd1f768150ba44a523e65df954b44bad1bf8c2d5229fd77ef21fc2561ff16a081cca5be3296baea1d853ec771ecd7635dffc2796824d20f413fc1b7707a54bc528e82327875946bd56b3ff18ee1ac3cf67d4aefe17d90dfaa2944f5563ff92d07cd2c6350f04efc7291b5c7d4d7ff2ba22b926b85e4d79b08dc709eca7f67cde0d9139))
(br 35
(br 122
(pk 8 24 0x3bffa153501efedf9974dfcee328577d757b574ffad02722b134e9c7f56968d45a7216e18d377b20fb328952224a1756abab10469c0f6a07bd8b1113eb8d0268552178b73e7f83d4a732173bcc71794daabddce7ca15626d3973e2935889065a5eb3f7529ec4c765021ff4c5a12010a62f7f42eee0f29589a65a41528a49205038eee7761dc8ca547cdeae94efce69b6356e2a0171f3e4ab2b2c5098d6b635b805be0f016c49b65168fc6f26f16940c0e9a050aa14e689046dd1f578de11c72edcc5a3f20e7c4d2dd8976ca4f)
(br 117
(pk 6 17 0xbeed8f763ab0fb3ef24376f0bfac65cdaf50a03e8d0a17b7ca92a897c877dd87e2a31d18eac3792115930e3d78e59523)
(br 112
(pk 7 20 0x2176384f52ad11db4c79a17c1adcc731b5af3190fae9a7781f08d0ee85dc3f48d2966d7f9ec2375ddfbe239df00d68268cb22a35ddcc8065c034e63bfde483a16d4d2bcc750a9dc1d113af5d0e63e30be0d9fae83523b68479f00d682504ad5dc5d73cfb3fc23521a29832bcadc713e68fcff1ea35bb9a26cf6a7fe6e3ea091eff44b3ecc66fe94ffa37f)
(pk 9 29 0x18cc65b596f9de18f8cb42477fd276ba7d0b54ca56e290104d3904df1511f7add801525a274b5beb73eb59fcb73fb18781c730bc03f2c70deda095ba6af42a2d0b674321e16e4f1a6cef25ac75dca77931ca6e62987437678ef4c0e77daa1dcddd17e0d6bbd8ffa6248223a1f8b7bc87d6ad34b1a88d67ac5df7770f369de779cebf3371d5dab7069cdfc5f9dea2617e533fb44cefa1c03a9aef98d3efb98e95dc63eab8226a7627e969fb9e0417e4b03b3777d8632bb11b9b4043c56a16080f779cdafebea32352d3bc2477217ed4713048c83d856f64569f59e052b8241ec62d7e813fdf6634940df6ffa92a098ca65a77948f6c50231c5a1f8741fc383bdf6312f790122577c5a53632f10a2d34f987e02b5f81c4ad7234169df0b8243be17b1415bf74fb0155ec68faba3bac71c1e3bb9bf8df2d679cc247719855ce150634d06eec7b739ff))))
(br 71
(br 122
(pk 7 16 0x5bfa779fe1e39ffe9984ff867ea90b4f61d574bc2d691ded35297a7fb134f1d6eba9f50e1d4aabc65ff7e6161c12147f7b698ed753e87594c7415b58a3f26cbb6529a54d36432e38b63fff9fe491f66a075d85b32919bf911674e9c537fd68fe0753bbeba9abfcb4e66b5780b8777)
(br 182
(pk 7 22 0x24f9c2b5c2137f8d0e5d615fe5a914d8bd7537a5ddf5392c3d0ed7699bf5311ace2456d3cfcaaff42d885ec68565411a4d7aa2bf5c74a5309be760394da9af7500ed5fcdf9690a53d33f6f9872a91849a7770c77f2d635054e6a77b4c24ff2c5cd8f2648dd41a97245fcff0f0bec9ff0a2969cff097b)
(br 38
(pk 9 25 0x3f7fcdf87bfb0cee3fa59490beb976df34c43226bb1a44ca1def8dfbf86964a5fe0f0e8b47e6b922ca7fba9bf21cb5ae6ba59ae1e591faf47f23aea34d883aca6bb7c8d25fca967874df3bd85fa3b7703496d7df811aee7607d3035ce083c535a247e505841e37f96c8df96bf60f9362d37c7e728744f51ff8d77a9a5fe87b103b8bc98bcb1b94bd8ec213d1fdaf8159469be81c24f9a0abe1c46c6fec30d7fa4b1ff7e83e6fbbe11b287e41b23fbfc3c2dc33be821fa965f7915d32b177e1d96aea7783afe58a950a168fe43b58bd2b54e94a734466bc8bf4ca6be31a41c2d48dd8059fc75dc5d77e2fdcd0a4b0fc652d77dae1e3fa458a3283f5a32e18feef86587fe9630baa81c3ff38731d190e3f0925363328eff98c206ee87124460f7eaed6265093fea6fb)
(pk 8 26 0xf63372d7792943a0f1acf535589fc5b039de597368979d7e14d757b775907f4dcdac6f66f910b525244fe4216995a261dc262daa3fd1efcad32aab1afba71d562c64b77c3a6fe6e07028fe2d6a0d2ed6e5d88de62d1ff19de4bf3684b3fbd991f50e3364ef0e5530e9f46a0ab225e3cdab7519de21ed0bb5bf793a166eefac8ec64cb9b43ced0aa4a43b1da2663590689258bf8740e8707df63f85eef57fc179fca60d1935b08bf35b53a4575cdb867312cbd8c5a82a435168c71c4ffc1e6fcd25296f6a3344d575c0b5ec11aa68307aec0ab75f57791ff1d63fe63d5cdab2a309))))
(pk 9 26 0x49eba0bab4a469af6fca50eb0bb9bf83e127ae097bbccd3ff03aeeff1f8afdafdcb4ddc2f9aad6166e3283e11c7e3b888a78eb10e83ce521c7ffe06acb7ed7627158c6b017fc69d7419686b776b8bca60f7e98ffd4df6196fc7d0ff14eeca6bbfc5b0a5b8d67aab5ddfa9107bf9f67ead714d4bf42f6feea1d069cb2e72b5633fd943ecfa87db7cb3a60f35edaa70266f9a4b42d850cb589959f11ffcd28335b2849748e988c6b6f8fa8b5751acd3ae7f87a154f9b4698fac88b58d4e857f7b06c912daa602ffa1c3a5083523911f846d390edf07805c7b10d7ff37dec34b5a0f53a156dcdbcaba94e69419acb416f6af4ef5bb5dbf4888d721d9a1187e8777c5a6f8a6d7127fcd7ba97a87322bb1c6c6fb4a9ddc532be441ea7359a42d6fadc1a23a5f18ee2483303f8d94097a5880f94a956fcef0b76eac807f5d579534c22f07cd93522d2c616dc972226361424934ad917fadd575da624d5ed3636f9182dfed5bf2bd75529a6762ab5cd2a0cb54eee5db197607dbf651945a531de454e85637f39)))))
(br 80
(br 233
(pk 9 23 0x338e5da54e632ee2bf64ed8f8648e638767c6bc283eb30e4cc761ef24fcb21fe38abe4e6de193bc6bbaa16d73f9a614ff3ba1d223a75d8874d65353a3c1e5e953ac5e1d3241be85fe48ee6b02cf261cf25bd0a178a98405eb5394a7f37af71cff298a7220f590c8166f63b3e16eb854125de3c330a694c765e521d8ca60fe441ff4bbedfbf4f66f9ca4af36a73853fc3ce947a17352d31ba52af94394cde7b7edd70b11e5b751dcff1fa0c7475a1deca1357cb12bed9357a7ec71dd4c1e1dd7194af4e0416cbc1e774331e72ab91e2ae9e6749ae870781ba857e77229e1616bb31f186b85b11cbcd8d3784bb61397fc7e3a7994f8f64c7653fcb9ca2d17e9f9bcfe3aac45e652aa446901f1d006fe87771ff09da3bc2a454a730d591bf7f1fddf1c53e91bd9f5b572d73fbe564ca87619733ec257a739)
(br 215
(pk 9 26 0x1654e593233efd9265e35e569a9dec87729977c0ac9abc9283cd54ef65a59729671eda1ef9e12ac2c338a16e240b4cb97fdfa85b154f0a7f855fb7311ada858069153acac536767f8e8c719ff595398ea67e3dbf964b111d55b8ae2da9b1584aa00fff185ad71dffe916a7c95d5e538719d7f8d2bb153f64d8d6433fefd624e77248f492557a16c2f6351dbf8d4917f31526857ea3a55a7770537781a3bfe4883799ac6b41969fe40d0b5d5fa0f37c01842a641677b1a6b0cdc9cc357da7ec4b2635c391fd291578643c3bae48d3810d2b7e63b7eaba2fc0a5be391ed60350ea7225d9ac0a6f42918c7ffc621e16c4bb6bb7cf24df7211d39fe5c7d0545bbe99e33aeca543aca734195423916b47c5e08a98d6493fc3c5317e52dff49a46b2d394fb62b724491dfbf80aca3f)
(br 206
(pk 8 29 0x3fd7605017775f275bbac4a66911c3a6439ff94869cda8b79449c2ec48ee7223ffd257e95f7275a155c2d75a3ca569a469cb1650c88e498e584c6b5c70e4ae358e4b54e01a15fce6776f90a7adbaf99a5720d62593595f619f91ae1d81abc73ae2bcafca2bf742a6f056ea67d8dc7397e423d88df858c3fd2691531eb8caf6f2b8a7f229d882b64225e17b1d5ef9b90cb2aecdfbfcb81e5735ffda6e9348e50a0194b1a6a1d9f9feed1df18a12f4385fb7d6e0699078776850a238094dd435b425a41b48934fc5aa65921f9474914d63428a65afe3f)
(pk 9 24 0x69b1a0bf4d232ebb6125c9724d8b0a3b62799b7589cdcff6a6bb4897851da4a63bf5b90e492bfcb4859f9cc34ca7f8e87d8e50acdc1a970ebf85e1685ae5325bf4d80607d226563b6be7f34bbca7eb6991fbb2eb0db1806870fe53bed8924ad73acd2c29d282f3f216daee82372428e864e2923843fa4ce4d76a5216bf66f926c2913f6fe76ee0e7fe697951e7299355b4ffc531aed94bef7e0078f64fe470661472239d26ac77e83d3f42fca0eb1ee449cd8aea985e64ffc2b15c9ab1c7273c691f6d2bdffae35c39ae1f2e635db29a41a6fb325a15d3f321d7715dbe04771916ab4ef1f60f0e99b41b229a53771788d5a9701284491af19ca92805bfe91bf6b3a54d1fdaf83c43993a10d97ddc9260f37d065ad081ac542e77a6c66eb014fce585394c8efe907e340476d917facf283c8e0bfff11d34ff2f3fcb66ab6aa80cb117b2847b72445ad235b158cca6aaf5b42acdafe3f))))
(br 71
(br 224
(br 156
(pk 7 16 0x912db3e3a7387245ec46c66fcfe17a18796504ee030b548a67e2916a46ece548964bcbf03d75972c8cfee16cfe4fcb54c0193719eaf24cb0e83d6e29be934b165b0fa3f76f92dd77ca071cd4dcaf987ff)
(pk 9 31 0x3372f5d95c447517e0d35c6353627fe5d5a0c9783556c9a61f47d5326dbff96e6483ce53ec56eb442776458d55fd6441df9ad74e5088358a3b61aa8fb77900fa47f69897d3574d3dfa6e092e76570692f867fd6b15550c82748ecadc317cbb1554d28fed32ff980f769ab5cbd67bb4d647a463d741fca0d5556a9107a4e46195d07370e904cb7e56d6d3fdfe019fd3605975724a3edd2b90bf828faec461d069ccc94bda1615f97146bf91cc78fe33fb91f3f35c46520f551acb762636537e7f618c87fc747c4fff31d967291822a6199f86548a665b1c1394a70e3ffee5a208cb956237d95ae6bc7a7e4513aa21a9c310d54e43b29b99685acddfc6f9ff4c32b70545332877eb279b8a75e4e57d0bf4c3a417283f0802e5de48e48a65ec995de547f303886e9051356e6f2a66be73aa5574a934fb4c2e6325bfe0e7fc1b8b0a2990b61f35c8758a6a29a4a56c8672bd88d85763ab18059c85ee5352b63961c72e58c5a02d8a852bb092527e933b05e6aaefd0ebf85ff235887ce1c9fc126c2d071ff1c2f3b0b7056e17e4c503c631a9b0d3f1d9ea9b0e651d4c776f91177))
(br 206
(br 171
(pk 8 28 0x1cc2382b865735adddd0df2f8cb1fdd5ec981ce919051c97811a01724978846bf6b2e0aa6d5c0ac99ac97d30bf379cc78325e157ecdefd358bf35731220d6ba9b99bc0f86d36fc72c55d52603c640e5e6b7fb968c3781cbeec28cc86e151a5d86155881584650baf47d5a6e93f737ff7748fa683f7e1263cbd6a4897e76d381c5eaba1bf98caec3792529b26cc9a9bd4e072d08ec2c617dd47f32ca705867fc0fa73528f4ced52ba864073f0ffca6332ee11de48b607632688ceefe4314cfe1e5ed89763be36532677613503aba5a3f)
(br 156
(pk 6 15 0x3fd4d65762a7708b030b7ca72be847590723e53637ed0ac3e3a16c5fa158ca7e485e17a9fc85097aeb5e87)
(br 166
(pk 7 18 0x308d5bc6a3a521febe8c641a51d679a5fa8580efe3f969be6548a8d67948269d1d39ae0b2601e09795d9e534d8a70e216eef3379d4496548376f90aefec6f29067e73323fff66aa72bb260735abb64e77511)
(pk 9 26 0x1ca10ffabd64a9a02c03f945afd32d358d4c86825e327fe6b17ede66ea49704b4caeb92951ed6c44857143375394c4da530445229562a0bf748fbf6b2de749a8b483cb4e49aea3ff948782c26f0d12bfb2fc2fd851f5ca147254efe3a90454017cb5e3ba02ceed78442abbe55948a6b19874ebaab8128f23d4e6f7eb4c7fdf80ca7523fb3791149bed7850544d53d3635d85ede7ec781ffc29dfa9cd41e358f246ead352cb9dd209bfe4a550ebaafa95d81a1f30eebfa0cbb3ec543b26af588b52ab2e52b854e67f58a55ca570aa9b09c85bb1b97ff99a87272463349ad75e60fcdce6df3fe442f234e7fa73aea1d1e2fc07dd64479b7823623a419fbf73940f298c8fe3a092f0352e95e637abeeac21929aea1d4161f606ff9fda6232b94d3f04f74412bfbaa633fb82fe54ab981617c2802d0aff8a0fe5fdd7e8ff1c4c54826f3f9c8de6fd4cff4de66be7e8fe5a29fee5f809d361a737e74ff99b87a94af0a8bf635fbaec474fcaec54aaeb6473632f579231eff034b42fbaa9a303898a81f1f0fbbc9257945b32d340e5089eaeaf4fa6a0508f769b5892f645bca95d366f846bd87caf88594e5254bc05cdeb24baa8f12b2c98742f113280bf9))))
(br 122
(pk 7 21 0x4fe7f86325f7ccbee6ce9beab68230b5914cc25e6b5d5dcc6ca19731d31cbf1ac5e02e5341fd9fc7395bb2ecc3cc463f0445e8577454e6c2b2c51bddc3f57b3e152cfec5fa4a29a55ce1c95f9002e5eb9638bf08f4b3e62674e19d3b74ae37d890ac39b31df2f25762303bf9059f597c9bc0a2fd75872ec5eba8fcc76597)
(br 62
(pk 8 23 0x3ff34d834a0685066fb15ddcfe3bff90b041a1d17dff8fc1fb2f285f9f1879ab605bf6115d58606990fd04f567d34756317e952b70e42b9822645fbf6de3b3f7f20fc49f3151dce57f62464bec347517efd9cb671cc98dedf07b1a9cff3bc2a1c6ab747aed2a659a58d54d60f530b65f98612d79f90aff736fd6e235fa874d214a7a4de73c490f5d1bdcf18de2d2e38bed879ba9dfc4284b5e3cc76535cbf97)
(pk 9 27 0x3dcc641d77617fe31fc3daebabba859ae2d77068cdc3c7f7d8fec69298cbf18efb5235918c2229530f30bf3e50317e7753047e44ab294c5f8b4fe2f4115438d2bf6068c2ad9fc5a2b63f3783444533b95d86146fc44696163bf3538bfcda0edb463940d9f64ddd4aaec2a6f04a1d053f11c31477db0de49f4d6e69b315dc3bba71b2a494d495828761538d2bf69fd9007df8b65f722125abae479a55681f865f6bb52379479695e576248e859b87ba57a6f81c0a5251f77fcfb0af0f61b1d0a7db28253fe50bd0b2e69bf432972fb1d95c1a327f5792b7cc0a438fffcff8f10f9bb19695b6d0ae72565a70b05e1d593926f1de28105a98bda6e6876114d40f3739b78740bfe636f9a4d6d78531c643f9f866e58b7db817fcbee28998f14ff2d2ddcd5b1af5c4bffb3e050aabc3b1e2e6faa0b05540c392b2a6ba88e8c2d5197e7f82d88e369bf411530779452918d4497fe3c41ff19a31ae1ddc9147d38ad9ce16c33fefb6287e0ab9aeb46233b8539125fff94915197e72b59ca6b871ce8d2fae639f8df9a8cff9acfd53b251b0ceeb34e638a632fd5d5766b17e8588d4e91970fc652d34aa4c9)))))
(br 206
(br 156
(pk 6 23 0x31a141e23284647f1943e957557bc9195be1d5e95e9a5f8bae317e05060ebe4b6636905e86ff070bf870fe1ed6416134996fdcc79742be4ff2f530ca9)
(br 171
(pk 7 24 0x18dfdc0f0d67cbc53e537bacbae4ceb10af5ae65a695b7ef982fccb0d5e47394e47fc48a6e76d14fa415b272c29fba4cdf1f4097a9fbc6077e8ded4fdebbfc2fdbe4d8ab3e0af2cb801a7e947bf5fe7ff290d498d766aca06e11a6e98f9f87f5777)
(pk 9 25 0xed0ab94d674feda062340eae8030b37c38bf827494a1a6580782573a5c2153f49387574b7c603a3f9507cb2a474c17eb97fe5c8f20a1ddbd23a012c13f7845ffff4a8f53a546aa75725c547dd37f054e97d26d78bd84cb16c9774839cb6d3a5bc2f57487652b3689ed8fa6af58ccb17e56ce5b691fc2d76063aabd060170ec34af585bf4bbe9bfe57902235d4d7693370923cb647d39aeae17aeb64d7aeb3c8f832ba53f4a9327ecd52a5772a9dd6e93923e696ba0cd6af37a9cae9b6f812588bdfaae8bfff1c94897e966e52bd6cfa2fcd6c61e58ba5be069bf07c19536244757bac726fa0b25c82e90942d7d45fb18e69c742ff1906825fa9b92e2104dd4e9137823a4d573952e5399358749782531e4129a5562e50dee71eb1089df239be07325257d78520cfc6f0dffe235aac46f9ca546f20bf66f02ffaf5d295579ea397f0e55d1a56121f0e7a4fd8950b26e431d04a43e2fc82d89575864375887f095c08feeb5bac52b4e4d95c4682e7fc7d5e6f4ad910caf03ffada6f37f9437c1439273f3ad490e07299669cc9db1e1be237577175851bf651e1787a55ae7f65)))
(br 166
(pk 7 23 0x39506bdbea7574875934d8bac6f1bed64659324182e37c7e37cd69fc28e54355efadc2c5bed70637dd8a71f3f6fe00b7c847d2994f5a29c3a0cd68532c1cc6a4bb735b9beeb9a176a6c2834d4a9bcad8d67e3b2edf28383fa529fb8632298285fabfac5308a56c8cfeb1d83adeb275bf9976e24cafb1cfe4950f8ffc3b198f)
(pk 9 25 0x57216102325bff987d21d25c34cdd2534ecf28ec85b0c2edffd8cd6cdcd4a5ae2f77917f2e4bdf52dac34942fb30474a08740a945761bf824d4e060874de5295afa289948ec1795f55f6ad895574ae979fe3a2fe095d869b30dfc47d6fff7de244b94e6ea7699899fcde1d068ec659f1e199ae052a0d2994855752b8ec5760d8ca6b92b111ff6335d42b2e111bf0c2cd7bec32a77f8159f03bad8d9319a555e6f6108e18a7f23c99725cdf6f16d2af90eb26ae978c320c2ff6af588ea115f6154946b7e926c98253a43407972f25608d6929934381c072f210876d479059250695d057d4530b0281679287618550b17edfcb0a4a8bc0aaf2bac55d7c9f5caca42bfce557adac6e9298441b8675a6c2a61b5e3cdec60739f490bfe72d780ec4e5cc6ca53e995efec992f8914cfed3179cf1276191965ece3872b0e1c28cb4d050b599f8b73e95e7f4525f88d0e822a6cdcd474a9deb7e74bd4cb0742ff9d74e587ff348df3561b592ef90aaed6477a1db4ff072dc86335d4df651f40f29febba4342c0a4d2fccab69acd2fe3f)))))))))
(br 96
(br 161
(br 105
(pk 8 25 0x10b159947d86330523f72b059b707cc732ba87e6ac35c8cc364ec7c64829d43fcf414eeb31d446653ad8cefe5db425d86ccf4e0bb4eafe65d86c1e7bb1c46b302b3ff4bb0cf1d04d7e2e857ffcf43daf0c8fddd3bed433cea94290be795fcccf3ef183f33d51ccc90d825b623079aaf507d8ddd0c9c76f2054dea3bba67af614d917bb19f18363f6931c38cfaa6fc369978c699b1aa2f3a5d86c145938ff455675f6f136d8155a0da86fd32d8cba1df3e1ce67afc44665cd7814d23f2ab19dcc79e0937c29cd9f66d669b18ff11b3b3c1319dd986ccde1cd9f08d98ebc5695495b87d678e3485da3d53f57651c163e8753)
(br 78
(pk 6 21 0x3199685c62786d0ed33dcc652a19763d6536bffa63db19db70b33c767f32d3809a85f887cdfa5333eed8cf76fd6287b7ff0788cd26b)
(br 102
(pk 9 22 0xe6b126c3af48621913049ef6eb3ee2beed29370f80b324324f53a32dda9c3a9bf535b95d4dcaebf96e123308f5303ebb2dc25b60a14e6c38db1dd4a0b54c72357a65cf1cedc5f9d6cbd17e3f99ca6c713c968f2be6fc24bddb324bd02c7abb4ea9dbc976a72697e6bf5b8253a6f26791a4eb796e4b749bcaf6ccf5d855cfb88d17e2fd748f1b39b2c75b2be65a349a4792cbf5db5c75b04b7c19cbf00a9be5d64b699ee648a6df0f7b71510e5f9d53abb1e974531372be9629cd0899b6e62f589d37ddd186c298ea134e86d3fa19ccd4ac3f67c36daf94a7f0da8b8f485353f87e1b04a199f53af04586af1cbac2afd2747e563b519978e0cc36a7f215fb7086c5325345fd7867765da692d4df25d30fa758ef71054d86518c9d507dccf673af39f595ec335332b3f8162994a74c114aacaf2e98ecea76fe3)
(pk 9 36 0x1bf4eba5be6911af54637fc4c6fcaac164e9ba6bb386d84416b0dbf243259aef728f1c6bdbc6151740a63b777536d31be324ce27aedbf1f6aabd2be8fadd956237c9df90aac48f056ee09fbb39fbdb91e5d1afac466fcd7c15c75e8f6f70555a862b5a58cdf5d492b9cd3f73acc8f4bb82c35d5cd0a9fd514776e63d391be27e6469b11afd51eeea77e6905b09cd62872b4b8d361720c1f0a8135af80bf76a215d6c33235cd8e47a9fb98576c5ce32a936b90263df83c82d35a56e7f56d30931cd6c253618acd76aeea6d62056990d857aef662aed92cdb8f1afde37f7e7eecb10c8c626578a63391acf5a61577e121e025a79926773294a766341789adc9656aa05339045476b321a2edb175dd4db4d625f87e00805a4ce9a7bc14adb05b4cc7bf551cd4e1c691bf0521b4ead88663e5ddb8488d479ac93cf))))
(br 156
(br 109
(pk 9 30 0x2bc7d62b7175310aa7e094c94b411fe969d42e6faa9af19ef50a8c21c2577c2a8babb090e46df6a3df9cd4756c3bfbd59a6ff092ffafa95be5466bc6ba8c8bfbc8c7ff9b450ba485c6a321703e331f66324aa86e0402f7e19a7fb89aeb212ea018b94a77c66aff7b07f774b0daf91e95f51896d6821acc8f59308a1713dca21699aaea62a179bbca0c398f86bb2b3de63aecd75e44b27b95463dc5c87731dd5a8e21728fba6c6b0732cdd31ffa92a88be3a68f746279ae75d64399b95a644c526327e64f6b12bb1d844f31943314d4b262ca6339cd63a8e7420b34a9a65563de96df12f9437bee21743b950ac227b4dff5e40cc85fec75e46bdf2c542ad27fef4b14ab14fee63aedcdef2bc3319ad3a44d37348095375ee1631a442b7bb0dcbdaaeb06f8ec30fb562ea649929a98eeb438bace8681263fbed9cd04d6c3662f58d2d8627bf7415195842b3c203b59874cc734cf6351e627c8cc381aba95da66b614d7b3092d477631e4d7ab34161823ccc7f277190bf0fa3ef249ad2873e45e4f9d530d67ae649809490f3566092ef8e3fd5e8e429aa99f3751af3edb61896371b)
(pk 9 24 0xf4a61317f2fbadff51e3118920f216b9413bacffc1e56a3c65f6fe7fa90bebff5acddbf3f9483ff798fd7f2cf1a17860aee7ffb7e56fd37f477483c3729ad025cf6331a1bf7174469bed8ffc61baf59ed456ca028e6c341ffc61bafedb56acd4a046e3276be1d5d3558b9542f798c3d87ba86a7ec658f3a230d976a414fe275cd0e86cf6b0bcdd276aa0c658baa42ffdcceaf217edaea777ec050c178f41f3ad67bfacdb04676ec35c386c2a8ba8cce03065190d7234aac8726efdc856bab8c639d43bad877e318143276d375330cee873d8083c7dbf76fc4f42b0b4ccafffd39b19cdaecc1c2f5d687c5e1bff6db7e0f11a6a755e4e9c64b0361c7edeb3dabf75d4caf7db842ceaf584144c9b926d2eabb1e846b5ce90a44d7a6bb651d4b7e3bbfbf7215ec0db307224df569969a4b69))
(br 166
(br 109
(br 139
(pk 6 26 0x1f6b33b35a6b4d76c75cabd8ac347cdf5433e95f726ab6659757b6103e37af4c366d259a94bd14b0ebee9d2baeccb09585bf08ab022ad7b461daf50e4f2cc1c3244dfde8782a7)
(br 176
(pk 5 14 0x98905efcd76c202e7b84505f21b984bf568fb94c6366f)
(br 153
(pk 7 24 0x1d66241627a162fc0a9fa545f0db94de2beb1fec4c71e193fbd9b5fb34b410c8cc22393795fcd04326ccf65795e7668e625f5ab59a0a94e685378e5f27a2926a5a742bb9add2dd682af0fb14a4bf7948364f7595c72ac06a9efb31ec24d994c78fe5f6b0cc9d6b089e4fec2edb9cb5e2f807ceaf7)
(pk 9 30 0x4c52c4c54a3dc73b663bee6302ac56128238cbabddbf15fbcc8db33d23dcba8e5a6ac64bde859ab0a6e1f6758452c251ca6bf98e24afe636b36eec56f79d135ccd61d4f5a6c2dfaec05598f726d9c8a536ced2574876f77747feb21f3e5d0a7f89098baec935987cf52ac2e54d9beaebcf975e31d845852c7da7487d0b774ad8fe251af8ff34573f15ed7da62b7b8f7690149e6df4924556841de337bad8439ff2ac78252b3789e9bba43ecc8f7baed8d7ef0d2f7abc3e7bc07aafe01f2b6f8f73502931ee129580512991aa4ac2f7857ef1f6fe61f3ff331cfd868fab83a806f47aaddd37cde39617f84adfa3cd0a7eb9748feaef60967bbde9367d57ca54229a494d6cc4b29407cac6aaac6d64c708e853492a3c05a43d1bdad851ec7db17ab903d547ccb12e55e49bd35849e0f66cdec61b8a54dca58ec3225fefee91b0447b9ed383dd4a5b84db8c374f77b192125a4374ec1))))
(br 105
(pk 8 19 0x3d63bdf1b3d8ee537994d4525d9d185ac466f353db48d7363dca79dff15e7b9e8289dc27b97867cebff193a469fdd87a830afc45acca8f81718cc72231daeab9af7ec2eff97d978a7ac0563c708c3dc7761ebac5ec71affa6deeac6a35b0abafbbfc5ec7016f24a5fb028d81da75aa4aba8fd213f596792befdf1970b975a71a775857fab518d7a49d322b34b199d766bcfdb0af988786e939d3845550b6614aaab6153)
(pk 9 32 0xf8c9d7232b53702b0a0fe342cd782633d1afa1c324dcced69abb2ec875d750dc32d74b59815be37c6fc2eef8066de906929481b3f7075d0e497de0ad84b6a94675d8951e35d4a6c3e8f817e4761f615f194af94d25eb88c76b70294b7f54953dca5caf917eebee9751a4325661f9c63275c767ea4aee92f6c6b0d9bd0f62358ab7bb68733cd87da7567d2113d31acd785c439efaee90991e69442374d769258a5b3217bd34241fe9d08ed3a27b53fa9c15cc718c91e9be12aa88456375e84696b333b28934c73c2f47a9bab1bcdd6121a1cb75e9bd46cd0df43fd192025dadc6480b2c29b729df714c78651e9632cea9c5690ed855eb671be7a1e8a743199ed5d536fc536f0e0259c790ffa30895768fdbcf05feb9aa16a757bdc0542e56875325ae6b81098648ee0f813cdc1985fd6d8436a342c6da74cf48862bc996bb6cd29ec051f3110bebed7c248491929dd38e9433f6095a6e1d90d4a1cdb625327b3dc72a36fdaeb368449452cc5b68f33b50ed0b52219963910bfe3ff)))
(br 171
(br 188
(pk 9 24 0xca5dff86cfe27805420f6d9fe7f82aec25ffa8dc60abfc96fe53bfd947fdd81c12f3fd84b7f3ec178d836adccb2995f6ff1814213d6df6a9195ff34726fc0e4d8bc3b2fc252bb4ca617b50f7de7bdffb5341b0795b6dc288c67b101aa0299e6583d9b8e5bfc6435888d35ac4c57ddfe57428bd6667359ef8f5c039dbbf5e87af7aa6d299fbee126b8ffda0921a14cb5cd4077f31d397b468f8fece5b8495133ff690b3f0ec1267192a277d45e0bfe6fc0e1e1aff90eb4b73ff19acdf848654b98bf285ae29ed26c7746daf9cff714a317b150b9a90bcc2561b5c09990214204e9c0919fe09355b814a62fcd6dafb5c5ecdc026947f84d867d8eca89f6ed9bf7f9c869413218bf32d35fa651ac1ca303d395afe03a903e0380fda6b32adf9450bb4a69afd6badcca0f27ce81b8cffc65f783cce0f732210231f7ffd5409e184b6bebea7fd681356a6efd0ee9cc56a015e86eaafd61bff5c5394a694e41eb2bb49edf)
(br 172
(pk 8 26 0x2ef6d75d8ec66ef265c62f1e9acce7b9db3f088249f86e02fd5b749319b0afa8350a4c42a9b04bd9a52fad18f625039d69d7ec22333b67e25b59ff4e128579d7bbec30ae62e577b748f612c5124d08beceafe3ff580e49a94bea131edbe1ec7c43ebea5c82f2bd37bac93258be3a94aad02f375bedafb63d81cd61e03d1962ff21f11be5ee5f6a30de7f47162eddb7c9cf3eda2fba3e1856e302b7e121badca4c6de0f67e0cf0f86d339473d2930dfdf38ca388b9955bc09dbff8962ff6cbd9b025ac4651d7a67e3ed187c13cfb983db6154d88c4f1ed381213fb5964ed190b9acf60ea614d4e0911bf66f37cfd8a81e77f7)
(pk 9 25 0x6dbb4a536c35db46e867466e641683e3d61f481b310a664aeab3fd28caeaf178f436bab296e89d314267b86a62db42b0c253b07bd1f4b983cb7576a409c2e108a606e39d15e6263526a76bdc963ff1bb4de761df5b9833ffb33f742a8e7b4e24d4657d7274136b04a7b2dd45c3b7484c24571dbb4b951ddb4e33b286cd3125621e0edaabe1a56d8ed867b49946ed149dcc449b5b5c5ba120ec34aea31c99c3bc2b924c3bc31d21a7a6398946129bca6ec24dac2e1b3a427fe7e0db1aea096bb7c6b03a6815664b2e4f25818e58602c9baca6934daf4374bf2ccecb36fed05fdeff85ec3efdc133d077da633d7b9313dcb9a38485d55d60bed58b5db6a385ea801674cb0ddd61b5eab8bfff2ab1838afda76b3dac47b1ab6747d849bf31ffa9c3704dd787c17e72763fe74f6a737bae62094720970d310e47ae6c3a394a52613b5b4c904adfa9ca57c8ed9d29b943717e33ff0cc8ff3078bced498f5312777e52d1c2f52094eefb93130e3fdca74b7f)))
(br 181
(br 152
(pk 7 24 0x32708ccdf62959fe9b854ae411b0cf35a83754a537eaad6554b1bfed85c37835267230f6bf51e230790f9af946f3a7fcec4b67b083cd2f79ee9cc249c18ff6f34e981a34a39215216deff1da9c1ccf4eb945d29d4cce1b5694a6fa1734a0c0e865ba9dda21bda9)
(br 71
(pk 9 25 0xdf078fb55353b408157c6374330e37ce46fd33531c11e8bf6b21e3e1a404ffda3d1199c1e834b15f0c07845af6c3ad38c6aed3070ae653108a9c6b566a6f4151a3f5a3d8f4dffe521b6acd60e8f95cfe2bad23f0451d9e0eb737c494132091ed2e329b0fff8657ddb60f9887a7286637f80fb621bd8675c72a336cf6691ca8dbf5b84bb407d3126ed4b11f49fe2fd6ee967af52ab681f9411a8d0721f5754e673f8ae42c31be09fe648233d22be781b423eb6071756e1d454cecf51a51f4b0c5e838c379af1adccecf9523fca07bb4deef9aacfbb3d043a83b2c6ffdbb18c0e341339fd5dff37917e5094c2bff538c90a07b4ff5394dda56ae633eeb44953b4ca17bcd4460f2fa84adac341cc4535df285095c09bca9c09ed124f64dcfe6a9ac6d23f82714c7ae66e3eaf131183def699bc9a9a507fa6367db8e502d64d6bbb5fa6b69a09a942daf89e0f15b5742cc0c0efc6fd81ab74bfc933901265d212ada858643593088e41a585d59d3862bfd0369f6c85c6432606959a56070d0cfbcd619d73fd1e1)
(br 80
(pk 7 27 0x177ad0e855db15dd017792b0d9fe24b6d5da161938bdaf789a5d53a18255d5ecebaf1c825c27f8d426db0dab87b5d4c85f9d97b7219b7479da027bdf87b02f4f310c95b597209aea6adf0a5ed5d5262160d5d47634a6f076755d5ef32bbedaa1267a6abd29aba2333b1b490e3934c1833ed758c9eca6671199667e32b9da64b083dfcbdd7)
(br 53
(pk 8 23 0x52c306826323b2b99c869b6ec317abc369a6398bba69eda1cf68f9b64369a0f86676a33d889a3e4d87e9087b68fa8c3687521ed5ff41810cd534c9ff0bf6cf7472e4b6cec7b175070b8778a55d318a649ee8dca127f93cbb04bde42f8cdf5530e98ef7e6d948ba82a77faaa8d28422a37eb7e34e9bb41c4341aec64a69a4ae090dab4df087dfabf1464827558453866795f6dcad6349ad85aeff17e6a3250624cec6faa1dca94692a1d86128f436e561f3934db6d732dbf04bfd54dfb6dac9b8c2a6fdbe15f3edbf32c6f393d99cdf35a3f7641aafbcbb34bf54e6a35f1199cadb4d36278f57a8541a1c0ea46d83b19accb36c2467fd2abf9fea51afde1ed3a1ab)
(pk 8 24 0x1af68d4256e85f186bc7061ad0bb7e2fc0cd3b5fd849b4e33ff9064f134094bf54e156db4e623de7f33835ecd4760f0de7af576234432eaa86e870cb398a36d31e8863b0dc1ff315aceeb0c2c3bb6976064e1214786ee933ffe18ae82c342d6d62a0def0ca9ad0456d1241ec335699ac498db08f76c07292ae337bad7b461d98d7a248468c7a720caebd672e19a462a961dd9fe52a4cae359fbff46290f0db0946155d9aa6dca3d698fb0db0ed88649b0c2886499b786da7f90cb76b2eba60179880f060f049bec2f661866e5499ecfe72ad370e5b607b026907a3d571b7dac4dda8546be837f89e10de8bf31cdd7)))))
(br 143
(pk 8 25 0x1ef03ab1581cde2fb96e4917bea64c21a62f4a0a3c24c4c2c7695ac4de3a9961df812070f064aaa3c241a9b9ef5283d9956a48342ee94124dfaa72942eb4bbd71ff76326b17dca9b293797e74d786f75a6f1584ec566f0694aaf338442a03d3aaab6ea17ae504e4afda35f348844f4d99d06556b0c84996077f8ff49f4975b898934942b9935bf4fb3fcbd09b120fe5a615fabc3422d7c2789bfdfa52d36110ab01451c24cb0ab5fa498e6170bcfdffa7db)
(pk 9 25 0x20c391beaa694788c1e75bbc95947abb651c64e4def19db6a6ec113b31954af6def6b3fca7db7bf0bf74dc32ed6daa84ddec06eacda4f044cfcc668ef38a9517b0bfcf7bfd4e836b94df656ddd2dc676f869c731419daa55ef63b36d36ea67a54f6d60a822157cca85e657506e172ee6c2f3487994426fa38cacf349af89e2b07976126d8e6ea83d31bc3ed37197e7695839ba08db60f42e641249aea0d419fc6494ba505540e6909e2b37b6ccaea0737475bd29c0e35a95f742d9b57a576fc0535fba9864d68f9495dedcac5536d844751dbfc9aac0e3951ccecf25708a7f2192f94e2a158cb820397d310967855dd026ea0398597b6039180ece20b795a981eca068ce0f4e15f6a9d0b86d0a8ba0f0395f3380b4c4956b6065d42ade0a9c93151d9e42c54a682073599def1dd853ed3597e3b6ec0fbd7f977b64f9d)))))))
(br 91
(br 156
(br 68
(pk 8 29 0xf6c3735f71f6877595f3f7d082661b342949466aeb7a1029debd5f7588c99a178fb278c9477e740a8e7a16bf26e67e98dface34303b0b1d58632c277069de57cfe6fef43bd62423ecafba53f889cd25da99f0e9799452bbefd45cfb8c06634d65877d3624cf279df7d0ea7483763ee30c96567196f429d633bed9d6efaf41351cfd17b4d2eef9bc8fb74aa3593dac576226658858e68092fca3d73cfd3fb4fd0a742f650fff3fdb623349958c6e4b)
(pk 9 34 0x3f8eb2e7de6c71f726152dd75806bb1790ecb66e29a1d474d1ba56bb728bc1a5f977e844d5baaeb4d17bd1dcfe3622f0efdb25ea1c7404f976c16e97e9a437a13bd7afe1e59a68bc1a78999bcd5ea2ef42fe57c86bb192937c610a1ec482eb3ebd083c5fb19dc4f41f023bac53ad40f17b18757aca77cc38e10e6fac7d9726d64bc95799e875906904426bf4747d3bcc2befb8c83766328ee84feca2cd875d19aed84eeaf6ace3bc035e95db243a6e00c3aca577b4659d15d8f6757fc9620dddca82a350e7f36f19ede85fad614dea1d8c46372ec1bbb411c70a89666ca1b3af98fa6ea1c659b1a5498fd09668e0994cae9ce1de847311c61bb26eb06ddcb22a09bf633820755c190ebde5394c33d9deba0562b1cffc2731532d98c6035d6b1dc77c60f3268fd995d834d86e5e4b9ef77af0c945267a99a994466932419e30794ca5f534bd63cdccf6899ac6bda03cc874366a9772b9b4d84aebd4b21c43ffa9119a5e84fb12d0c17a9355986c2ac72bb090c6499447ef0ddfc01e531a9db91))
(br 166
(br 102
(br 124
(pk 8 25 0x9ac201f31f5fb08b3d2a872fb958e4ab38739afaa61b32935d38ce67b4e9371dca1b31cbe4dc64a91ee3e21c72036f0ef5639852698f98a73cafc739886e48bce77a17ebd659350a7242f28370e32c7cc2a34e70a33639261b995beccef9bfc28761a8efb814a5058c9bbd95b9436212cd3b8ec5e4ae3d5a8c932d546f35fed09543852250e7bf42006cec6e97a132cde57bd0ba464648bf0e4d738f852ae1437eb)
(br 215
(pk 8 26 0xef94b1cab7a308753be66a0256689a754e0374ab90ed5ddb36d96dedf04b7566a36395d0a51a643710a7576567ba16a7c62243b536d881e785d378032132c57f1aecf7196adb69b864a71f0bf2bb8f5ce600c9b8d467d379eee547fa4372b551bc032133f6ec9b6f4275a68ec5fbd0b0351ac937ae798e736f4be2b69d0163418f14cde65b3de8564d7f621ef052a56639d1ab1811ee92abc993536d8acd5e48facb37af4064310ca62f5dd51d)
(pk 9 27 0x7ed0e322c6a80ab15b2a3cfd328bff426b8e8deaa8fbb45e4995d8e76e9ef8c90dd22f5b57924d9b9960277b5cefb285f494bd6790d8abb199f4cbe84178bef6657a13232b1c5f3beaf546bbdc793caac773417479bcf6494861d0c963a3cf6436127d9934de7a9950e8f6bce9e845d8bf3c9e33e130b79670e13df4cffda726805f4778c98985d643344d0e3382498e4d756ed4287456c2433b15b5ea8adae6574bbc634eecd4a4a95a9c599b8c645676aaed3bc361d3d0edd18954d912fd8bc2f90c1378ef8731324daeb31da215e8e95d52ab5f6c4ad9095d6e519845462f323ed39d38c3bc4f51c18f7b8955e9aecb27bbe5232eed8cb9213ff53af422f996b141be85fb5dee31b667bb6c3ade3dc27d761c4794af7ed0f7da27aa9f56691610db1a75e866b5)))
(br 161
(pk 6 24 0xc64b6b8fb47dd7d64ca4331e1112ef592eeac5361f6333bf3c734d26eba9f1905b089e4332da62fbd98dee1d466d7bb0adaed94c3dc375d774deb347b594e9317e6169)
(br 109
(pk 7 25 0x9b0ec64397d5e917059363eef94a47ef4b74df54abd228523667b1f518d9466e9357bcf6b31cd8d5acddd4ea8c367b7f359a5498c0a3db66331b6ca53bdea3ad9a44f11351a65acaf50af7097b669c88dd622b24a3282374f76336e74cb42a3e3f8973576337580c8ab5e92541f3574a09373dd4ac4918f24c4b77806b36fdefcf)
(pk 9 29 0x46b35d004cac96e98c9d575d8fb365db94def70dd566e2a95f1c13bc97ae559a8f8a5d646bd3bc97aeaf37a3e559a47ba141f2ba429b01911660fba5eb09acf67b97cd717ac7d7ab661371808652e44036fdef24b9e21f3c05ef55e91763afdd731deedf9978d5e9d00c6be2ea69de4b17c6b94ab3dc52d9af4ef4e88d5e6f17e447bf489e4d2fda87d2fc6f6b6135b1244f7b5d664b8f69154a59e65a75fa4b9147e98966343ab31d98851e2fa1464a45fac46e008efbef4b8d62d33bf34a3cf344d0aca1adaaf566af47cde8541f1932907a562862c86c5e37c1256cd94f715c265760c23633390ca52cb29a70e85cf1068ff4567d2bb075417f3f6ce95a69c1b12282286a958bccad4fd89401a1e329dea7bef4d1315c7c530ab1108bf3482764497cd36a45eeb3bc4f5e9ea6547dca2fa1486d3cf32c658ddbf7f))))
(br 161
(br 104
(pk 8 30 0x8200ce58a8742d64a243647c54fddb0bf5e03cd3642f5f19398bfbf257c9399d40ac728cf76b0c9ad2f1e247fcf53dcd6154fc3605589d7f0b1d1f1d406e421cb9fbcd02b1d4c73299590f0b7e6afd0283f3c7b33c1d79b7ff88cd23ec72fdcd61b197f065cc05c768f9fc751741b432fa3d2e6f61886a6eb308a8a78ecb0de0f3588dfccc693fdd408b3cd4cb47cdf04cf23bb176b28735b1f57bdbf11bbffacf3526e3bcc17b0126c7a2e2ec44750a8cd5ec706a7e5602d7479ae4cd632bab14bba3209d6c4dbb7be3)
(br 85
(pk 1 0 0x4d)
(br 115
(pk 3 2 0xd752feb3)
(br 118
(pk 5 15 0x69a745f9ab6e97d546653ff5da4589012b63)
(br 133
(pk 7 23 0xeb616183e4919b0cef997e83ecce1d6234df57a7bb373d8c80cd7e53aa946fe3282c4c0c903efe33a486c2326bf629de6763b03530c81ff31d858d64cf9e9d18ed3ff8f5d4ffbb0e9c3fea37eabcf68f4d3fcbe029d553423ff592d2fcc15498ce77958df66e954ef792d2e529d0f)
(pk 9 28 0xb330986c876fdc86fd2961aed64de0acb8ea1b0f112ac578e615d998b384cabc44d9453ccfa14f48e4ebb09f41a9f95891bb357ba6a155eba8ca24961b2bccc378a9d4c261cbd999e59e74e15f06450c48b29ee2250d7519590dabc91e61e05594d467bbc7c632acf7e0e666c77b26eb17e92307d2a85a925406aaa342b4dbf7eefe2cf183cfec2a31c8fab5c05cd0aeea6d62d35326c789ad32951d46de9bc99e4f174f54eac4699b4a0fe9589eefa4e829cd9e7ab0d9bd74c25330964bf9eaf15f332cf595a1cf7953145f73325ed18d46c610da56f4fa53478fa1e9d639eece295460fbb2687f7d0aba7f442acf260f2be867ef792947fa32140651c78c88588dd885e94dcc38a1f6f7c653827f7f3c0a6a63e95883c6604c2619711d86a39af0a7790a5f254ed5e1b19650be73bd13c6b35d7c36c67b85f7d47d8e41bb659cc750ab3e8fa7edf814f76386d7669a9d5ff))))))
(br 176
(br 143
(pk 7 22 0x1bfbd0f7ff2847192f9dd972b0bec4b2cb2cb799c462684b49f419ffea97e37d381261e54d29cbe9719cf3960c2107e30be74ffbb4cec693308eb818c776552f5d4c72e559b31f7c722fe3c17f28e81511ca9af3669588be35b7af45fc1)
(br 188
(pk 7 23 0xeb049ca2fc2fffec459efdd5dd137bea125daeb338096366a8d76996e8d2acf2ed9222fe9d8c23ae50aeebbcbd9261b10d3bb57a116fcef309d9ffae6fea956fa8bb4ab1eab7f659441631ddb4d65946b1d0cfac3276e67bc514f9b8add566d14c88afda7eb37df8d337b7ffe7b11b3cd2c6eb09247de62b5bf95d1bcbdcc2a73eb2ed94eb73950dc1)
(br 197
(pk 8 22 0x26dd667b599effed275065f8477a53e10a4e7fe9bafa9ea1b611cbf87f17e9aab5dfec56119c71fc39838cc774a6f4dcd0eabd3ae5594973986d847226e12fedb6b94e97b148a69acca6be1ef4d8d2aaa3fe6bfb5d62296533e2fcf6c56f39a6998f56b12e5e2fd9e1bbb46b8f295b6836bb2cc9b3e17fa669b78ce383335cd774539b67cae3982681bba390e8ccaec2aa951512ffedb6b8c9955506a76392f0475b359af9ba4d8bd5e37b5aa874aec997257579ac46e959f34e781b1cd3eb2f8e99ad7338bf3922fd4ec60f24c131d5ed28ccc4dcd64af2a23073054e2aeb60667c2b3626daecbb125dd65fbb)
(pk 9 29 0x6987534aefffe33fe867c7df31d39d29eaefb1bf576916fdfb94a9c3cc23fc6f76c69a74b1d39b76cb28e964507fde07b48b92d3ffed2460cd67f9bdfb934cf955dbd4f79af9ff8cefb492b066b256c8499ba9d1e977bdda3ba3bd25f8950917b0a44cae617c1d7084e9a732def0dcd6577681e12b375013bf01e97e940dc21dff20fb1bb5226b2bbfa54e9a73494ee9529060ce4c65e9f95c2ac56069b3f981a6f98ff2bfef792233c3d8d1f0aa57fddf8586f977bd1ec742aa9fc76cf8c83d4922c5232fabba3b4dfee730beed8a951d95ec9cbb632c02ff9a120cb238dbf6ddd42fc192a9b4d532e4eb905ac4ddd8de9503cbd5e591d6514dd44d2f211f7992a467317b3e8f412552f76411563e339b184812c682a65760cdf825ca151d6cb740ae3916169ac546a5ca650864fecb05e4336379af9fe4fed2bdac65d77b35c1e6b7491f22aaed690ab07aeed7e97f3aeb))))
(br 97
(pk 8 30 0x166e7fa5377906a5d55ef7ee390795d753f7b3c49756519054bc65cf0a789d71fc245fbb4297f6b95c76fd0796e8c825acff8f158bcdf7600c915283e577ea6a3cedb2db4b3370becdee1bf9975f978fe59cd37e10bd94f73277517e41fbb2edd33f2c857fefdc477f32bb4127b854c993488afffa2e2965cc9e6e19ef9fede2947fffed08c256e8f773ae922cf04b59854ec682611299bd9f11d8661b9a6ac90aab1beea2fcf74fd6577818ca6fd71fe645e65eb0bcfeb3571755d979acff1ef61fd9e67b3fd3fe296745c08a98cbe9ceba3fc79fee697378c978765f85e2a390e42fff650bf3697b5547dd76d985757b92cd70a2fbf4ae967825da52aba6b45d1e5373193ac54e92fcce7b81)
(pk 9 27 0x28d0efbd309ca5e7fe6737b3acc90ae57a85ede9d2f5ee19f92122fce71e7d06599f9f5a3c0a1eaf13eb2fc6e813394fe6879be9345fe06103159db79d22fc98cfcd9bc5e6651cad542fc5f0a17f28de666a74e24a393424cefe290785fbd4d5eef42f9d3c975bdce604bfa75e4abacf0f6ae6c054e17cc9abbe97ad4bde92f45f9de1ff2f4bd47b260d42a3e6f2f5cb6ca4fb7502395e7cff8fb7b2856b2ca3ec8b7e15bef7cd08bc67322b1923574cfe910a3d4715b2c6a565f85fd504dd8917f575df5d8039a8b808038f55294e88c427d055ca1b5daba67342f2404422b5e9bcbf2f63d3bfea392d4c673f5ec01d551d3a7b824ffef8132e4bf581323ae6b3bc12b2eb32279ad895ca7e4992c76916d876f7295a64d936e65e2fcdf2e04a45d6db5e92cf76a7fab0a77a97e506d940dbacf54c46e9bc247656526a4b7f0ff7a736f5d42fdee9f94d7637991bcac09aeaf69d2853a35fdb6093eabcb7e0532c2fae9cc8c56e7818cee5eb1975c61bd32cce05299f485e48536bda32ddbf54e370a3477fe6753015f5fa52af11cbd72bb46f7d0aa14a472af793cdae7f83c36529103f14f528476d72f1ff36375d5fba9cca6bb3))))))
(br 86
(br 161
(br 117
(pk 7 22 0x3c65bf557eababaa3daea35d2a6b3c5b53bc4c0ebd6b9e95f5da3d9f193b86d224ff6bb38825d85e30f40ea76fdaea3436b3c9e33b1ca85db101d1ecf4aa4dae954f1f04707578cc5b2317c3d1b)
(pk 9 28 0xbf08bf57667578eaaa3d679aed229c39aed69fb6c3639888543619f1b4c869b5eebe233fcff9711bde77b9af4f95deb9a90b91531fa1b6ba98487be30a78dabfd36a9222ed5b8d5e4efff699ad38c65d11ffe9561b9a99de5082464e9c2ebeaf934363fcf6bd2aeb3dd85760a04b5da45361b9aabacf7218caec1c298380fae912255d2780e0394ffc128f5dc7c579a9f2238dac2d8f4d6299ac364361295eb4d886704a1c65bf34c888d579f43267c68f143626b19c8c0f9f04cf20abd732a64b5d718df4995a05ca12efa50ccb629b52f4d446d34d67b7e1baa63431de6a5d3f4649e0b75e0a35ffc6436d325b090c466f31a8d4cea679df1f1ff8e9cc6d21e91feb6124c29ffc14d19da8fb5e6913707ba4ecfc053256e7875430735cc60fb60d59f1a6c7a2fdf26967c881be639615ca0aba32850cfe5dd4db4c03ab37a6da6051776c67e3fd26b7c44be5a7468f6b23c64d6696bd8bb80f6b2bcbf3baf59e354d0719ffc2fec51f2f94e2fabdb60f5d412c23d0fcac0ec66bc7))
(br 156
(br 71
(pk 8 28 0x3ee36062325aecee1d192150c0adf9ac1a77aea6a0e8466355d32cd29c6aa8fc88ef366325cb70631c89e85b3595e1c526bfd1dc6b065209a8c1aa3a5f6c871eab4d2bd47c0311bf45b32a4794632f0f18ddc0f6d81ed26b2902a1a2e41f2bb5041cbbb120874fa0699352953663b90f794f270cef318256504a3a4dae8caae9b729a9cae70fda077f693d8d8e256355ec33b54a08c2c967b1037ec137714ec4e6c677fe91f74a773bc1ee591ff)
(pk 9 28 0xea65258ca6a328faa58979f57e30ef7dc261e99c4747092659b135ac121776e9a2e25a97e8c6ad0534ef12fb4cacf8341351f3c0dd2d8e6b4d36aa26cdafd32f2865258dc1bf2c7e45df014ef77dfa9ac6972ba1debcf59f11c75088bd8e63b28faaf825bd194c6fa1e3556a9a585e530ea5cbd7b823f52e8e3bb3ff9da72c3ffd792bebd1131199c4b0f0dceda3b0ced823276b2942bab7e6935d88973bd628725dedcbfefde91fe963a1fd83135de5099c460f6fc97c6638325ff443ff81f2e1dffc7aac473b6c440c5b3286ec63296f7b7cc648d7563b63b5959eeebde975d4d6db07551043a43e8335e314c2e57a8464c6ff2d9cc35bf3bcad69340ceec6efa2ec366e43e0d6fff4cf63db3fc0a6a778196ef6fc1b95ac85a5ff4c36df4d747fb96b40e1e35bfec414b8ffcef0b7fa3bd0d947fb5aa1de2184c2ac710a2eaea8e85ac76eea03))
(br 171
(br 143
(pk 6 24 0x19c0e215933d17e6f08f4a8f771dee411672440ea776abb54472add71975970e4935cb0dfbe931879890d11824c25d4bf6295d19b623ba4ce6408e12fac4cfe5)
(br 71
(pk 9 26 0x1fb8a72fc243e7285fd3dd9476536f1a0e57347ba957be2f9aeb9635ecd70f7efa77335244f67a01eab58adc65f95abaf6976538bfb4d6af298b1848d61eb2d1cc602d38f5da8fdb5703d2c5756267ff10aaa44d69acf3fd4e7fd8a8cb75350a917bc0e3d55ed632176b9ae52d535247b5b61ed39d29968556ae41caeab56e9ef2794f62ee7688486aa6b575347a3b81c466f5e99c1efd519ad0fb5c775baef2ecef2ee9c23619d498f69da7d8503cbdcaca01dcf955d0956069de775d5ef16ce932eb80e7d6bf337c653bd3807d76b3b6c46591399df6cdb6783c0e46612f87a1d71bfdae473b4cebd039de23a4576e642f840ac623093a42f84a44df6d8dfaaa78f323425b06ae52277b179728ea238251e16d26b10b647e358e1f0b6cb1edbdf25e17e17e2dbb4bcfac0c0ae50bdae6c47824868fb94bd4eff0288d819f59e9b098c79f4795c4d826f62a2fcf4e93a5c60e7685e155ce3196510a1e742b929446df942cf7e94d35b617bf6c5cc85c67d33cbf358eaaced7fbf4125f97)
(br 82
(pk 7 28 0xefbd9bf4ebb3b8847a6735bf5b637d8f3cfddd46fdea3e31d3b298c4a77bde1ae5c464160d190925cdf1b8df9f8efaa5d62e53c8874a6fa6e301eb82997bf47b2e1c8cafb10e33bb5d8a9f9dffea3)
(pk 9 27 0x12229837fdaefd2476ca11183c53cf3b6ec64ce0703e68f58cc9b5d769b7f98d4cf78290b9dead3d37c63d7db07a4680fbf42375cb642eb74c685c8f8dd775d35cbf24507fb4d7b107b8e9ddced0dc0ec6e63d973e57a2d7d64a8f9a60e42ffb943767bf5da76ba551afa07bbc6f1b11b298df2ed6b1de3281aef318efffefab17cbed5dd2db04b5e4e631bb894a5b6b907a0fa9d9f378461a14b8cc7daca912fae88ddca6c6b3e15378af843d23457a711c1a9f87aca40c5777ec5d2094bed44895ded028f46562248374e2fcae7f87b6cbced2f9acbee530ae3065f38ddacb2e21ac51748dd4ffd74b03c242f3b415347abae9c0f3d3eb7efd6bb6cce72e79dad6378f4fb761dfca86027760ec605ba7050d9fb16cdf7f92cd57656c38cce7798d4a7d678d54e971eb3fb41d69edad76515c2fc36c3da2bb0b56fdb64bfe97ced679f40e21cd8f5157eeb119ea60af3325d595fb39e172a7fd21ffdfad31a051278da9edfae9394222d94a7efd9bc462f9df4e7eeeaee030df4d76b51975d6204d3a8e04eea2b8685777326df48932fd5))))
(br 143
(pk 8 25 0x6babf2bf623faca7f95b586e57771a7efa4e5af09319a550eba9cb0dd6117b1aab61267b6357fd47c9cdc849f2e28b9c6b96140e97be47a334aa6dd611c26f1f2eeac5a66bedd50eb3dff462bbda672bad664eeced2f1bd87c2fcaa1cf6f93929b074f60aba15f2fd8cc0a34badad351f57b945e576ecb75a66b83869506baa6d380f36574bf319ac9b57b411c8e794e69b13f62f03abca4c7ae8faa8255ba43ffe758f50ab943907ca1efe91219fcb4c83a7588c7b7da48e79ae079b0ea3d10f8ea3aa7ff23559df2bac483ff1780fb6827799)
(br 71
(pk 8 27 0x870a67b7ebde73876bc148a9c77c7b031162b6d2a3ee6f62a1581afb64d894fca62f8bf1ecbdf2db4aaeff608aec57e66482931b6afca7edca9fd7834a5eaf479a48685a14ad35826b37d22fd3fe0d8cff21e35ef6b8e833ae1d9897541a30c693519ce9d5d0aef9bc498e9eca63d01eeca724fa4c653e15da1df23d0140b074bc0e8528c8c5f7ee09fe2baeb555acf7bd4e913bcdf32133090a7a5317e693f73c3d8329d958ca4df1abf75c5d69cc9ffdf0bc7b54a7b10c0f1b98f75dca9b3196cd4d7071bfda48d6ac585ac47f98ca072f1ea14ef6148bfc02d0fa182f074c49b1126f2633ca9fb6d37c468f8f46faeb8eed58b156696116d22769dea65088cca8335bf432df13587fd223adb42c57d74b)
(pk 9 30 0x1cc5f35b3cff12b5cff833bd0b5d486fd04bb69141f2ea77d39df29dea539974c893bc439b196c483f936d48879e02cd0ca3729e6b5d8df26b3a1678cc898c0577af59b8cffa91294577d53b3d07ffcaebf4b74cec989e7abfda60553af4fab10dd359e2dbb4caaf282df075675694c7d529a9881d0639a1c238c0e9b6b0fa236feda41d773c6784d34af5e0393cc699d94bdb16a2beff589a5fa1ba0c636b354e77eea729b6255d436a4a7325d61434a53a17fc466541bbc6510bff5d2d59f2e51eb3cde4fccf4aa9df0e5048209fef181ce7dcb62fcb9203d3f69d094adfaf4b6b7c57af1de4f5601f1c18ef2b12904be76e784f6b6a3bd0596ebf4f9ff17562836ac62fb9af45f8859e656fcfa697e877b3cfde65777c5fff12850b1b543e8f35c2e633524cf69547a9c40fa402bf7fc50b7ea8fa353bc5d3ef6b190fb3d1e35aa6907d5ab58d70661fd0ef12a58ad0c74749de4b43a0cf7fea755321844ac65309aa874ca6b61f5f643eed6fc727b8594e1eb1ab66e7792c931243afdd202edf84aaa0db2af5062b90dd29a325b679aeea03a142eb2d0eb110aba77cc8be35ed749dd1d0745b4b1abbd1fb603))))))
(br 100
(pk 0 0 0x0)
(br 81
(br 156
(br 102
(pk 9 25 0x211177dc62e86e3a19885d4dc5b03f6ccfed0e865dbe833bd54ae99d6283174fa1d7a13bd2c0d3f8e84033247427d639714ddeb93d87b8600f6c2e997d08bf1f605fd015da4b274a341e9c6aa8318bcecdfa3fbf555f5ca3f80c226ef3976cf4282b3c331ddd485ecddca77b21fcbf1cccd9dfb276623fa45deaeb08348797e60be5dfcf69fb0ce764973fe38471b31f18eff928d32616386fd0a982f3b4bce0cfd17e4f0fd2feb52274a765cfe7e8c93d0614ff5de5d551de3ece9530513bd27f13dd62d9561d22749096ea8e634b3bfb669a9cc9d00e685b3f8143c6f2d43a3f54c756729401c19940f1b87f02cd61987ecce67f4310936ba2dd4b1bca6bb8fe4b528a55259869317ed9718ad51a2eeb7ed5d19299f1949de279a864a5b318292cc64b03e6519e0df4534ef6935db54bec7d92e0321edabe1d2a34bb8cd4ef75f554d12e2143996aa673fafba6df5fd28e57cc6ca2f6d8b665b971cc62e8287d0299ff49e1799ecc9a174fb8fb4c7fb36c42d33bb1d72573370f4d028b62b9dd9c376326f696677ab0b6977b555307)
(pk 9 27 0xc227b9bf99505ca1e828fffbac9dd17071dffab12760d5d14a983a65d0d661b4183912b93510e8e98abab15699653690ce5339b483a0c7d80ffbaca09dccaad576686e1583a741ee5575fab155db6792c432fdda41ab41e7bebca5dd35fa092ae8f45f067d8c8345386528ef0f0bf7e59e7c539e336397e2b483234b7e83ca5a4b361a980fdfbde0a1742feba053494c1f545f6f79344a56cf6b3774161892e0b551759a9d20a1b1d2e2110f3c87aaa5172bd5a34fbda98d3ea57b0879bf2eaa73e5f67766e7b33a2e4b135ec5363fbd9ea40f3ea697f05f86eb1095a8dfacda576155593ad2d2e1b8c98934bc98fe89e6a231f6d35547d9467ab23e96b3299371934fab82d4731b4cadd6a2e5582175a8539fbf1498f9efe47cefa5b2f68ee1dd0c1adf86e0f551f6af6e443dfdab3541edf))
(br 166
(br 102
(br 139
(pk 8 27 0x172332baab6cfe19cdfd26abacc966fb6cabda732d9a9fbc63273675ca7797a16f26a92b614067e949db374c7f15d5749a8ca158ab9c70dc7e877379837a346a1b4ff1c0a2bdb2ce1600784a4ff3a63e330b9fa156c4b6395bf5de4d5d7c9aada09a518ec8b6f1326eb815624dc372c838ad48de9643b53a7b5ec25ba59b9ff19dee6d355135fff482aa6f2c319192ab4b655db35430dd35f368c9599378f084538de84f6eeb7e8f42eaac73d73c02d5632ba164dc82dead1127d7f6d8fbae853a63c7fcf39)
(pk 9 27 0x399bcd6bec167028bc7541a62c73a4325f5fc7f192373a4847d523ebdcd703b514a5e33a155012d521eca1683fadfb5c44c4920e3137331bda9a674be92cd6b48742a941b90b8c0efe61baf874667d1d58e1b3f889b4243c883dff4ba1bb3d8ecb3d1edd27bc781be641c39fd66a34a86e9a6781475de0bb8d062bbcda98d58d654e84c71e77aadc90a5603aac390a7644a8d7265927b628d5692a963fb795b7e41b23da912c0702a8c77d3349b22cf2b896df3a63c9acdbaf8cc8662e97dcaf2ec3acc3aac97876945de9028e84fcf09a4f37f492c5d5995937c21785f1d67bdc0ecc4f726e3a8f55f39a6e38ae363bcaa7632beead61db0cc78f71fe74ac98d948a3c2ec126e6fe331a6257daac7b46f3a7180b8be3d02b958eaa258bd8ee60331d5b1a805ab1b0063a3d91331c5696d3db15f4d49b57dc9f9795b58bdcc67bf423f9ef666380f9bc5e7ba0d2265884376311374a8de8504f616d375cf431e720161755d2a6a3d2be527bb1c76971b390a2b2ba96af577495b3dafb9fcab8e52d7379d42db6d5a59e32b31cd15c14ad85a8d003e97a1557f1ff3c01ab4db779fd670a863f81d7f6295cc6d799ae96db1ac185f9f84bf))
(br 122
(pk 7 26 0x2621235ad559a6bcdeae966ae8bf1a49ac60c929225f47c42e3b6a77874d2b30701cca1470583ab5fc6acb37cab346bbf155b7222f429966f8064947d493036aeaea5b6fcde7ab13bdd27ffd01c14ca53)
(br 143
(pk 6 30 0x2e567560d8e2300ca17cb7ee9198bdda75c3bd0eb9bc42c7417c8bf198bdda4ed68067eefcabd2eee37bc96b1125a676887d74a8bd5b8dfb2be3d13d62836a8f814d29a32cf)
(br 112
(pk 8 28 0xae1b98e96bee674e8ba15a59baa334ba497ef3dfdd269a55f62eb3695d045743d535c631fb4256d88c13338bf598376902e983fd517a5f5f18d2cbed3f1195f74df704cc65d3389637415184bd62b59b1ab62b7e84551bb1b5db6f42eb41394787d95ff4328d741f529f8756685c606a5595e68ada9c16ff8d1e29fd32dec561b8a19d56b7e52f427b7e88ccf1f2b4c62ffbe528f0bfaa25f58ada8af567a73b383056d6b4496d8d5074d34feedc243b1876a97310ab988a76c3a8f0dc50c7c8739074be6731c18ad6a65e1cf)
(pk 9 40 0x1fa1f516eacd5c07daf43ae830ebf4b7476ac05f920c461d75fb26b6b13bea95b3b4c93f5b4a49457042b3edecce2cd8eabd0958fd9d33806f6b1595d4efe0b3afa4d7529377e1af5718eca37f4cc0195718ba0529466f42cdcef42e7b6fdfaca2aabfbc1d9987566ba924835a7694aeb13da8193af8d6227a0f6c0bf7d62e1f7edd217fda15ebed9566b951f33bf71c557d438cdd6670eb6cef13c963710a052b47c462f9ad892ad6380c92b5cf61b8df3db0fbd0c7ba466dfbde652d8a6f422f10a6a74030dd06f78d7438f5069a8556bee334815da0e6fc5674eb86e82dfbde0e248150a9aedc2269bc5f74a3e4dfb564d233632bf7a13bdef0dcca20e691f8e8fba4667794aeb192dfeb9ef0756991ae4bb22d8cd34f57744976a904a9a2147d1e56a304de85666f413da1dd66519874ce2374814376de98a69a526942847ddaf5b07d3e0b41295367abe5622bb1da92c3d6502bd08fb8c371cbf829411a032929abedaae904de856685da67f3db7e1bb08851efdcf)))))
(pk 9 32 0x398d5347ffd55530a8cc5f904144f268ce7f35eca14df294a718a64ebf9ef545fd7812752696c9a0755b3258579e8ea7b8cac8399d345f9bed70f6d8522984f48e47a690a9fc394b599a8b621a6d513e44318fe86a612b316db79e31bfa440270dbf7eefeebec23dcf0da6a6cdf6d8b6d7c712afd63090a7345f8ca55d67bc129554fa27b3d671e0ba66d337c86d74a89e2db28a6cf23cb7620d45ff31ed7a8d6104bafb3d2a0a8bf075f9122fd9ecc3d9b0fa2ee37f08d33b1b7928ddedb1fcc87a0a8f1cc7a0f33b6ebc667f27906ba0667a27abdfc5fa6f1c1b0f71cc7b24eb3b299f621cf090c1256e1be4ef824b6da3d8e69aba23f361f67ccef98595fb0b18ea3d02b6d872e0eb2eacc69b88fcdda9868f528c7b32ce5c3ce904b0306d379b6c7a33638385fa0b6dcc0e644ea188612fe029fea90a35f3bc1e8c16e64b6119aa279e2be8fb153ff2ba550758acdae190487b3e3e638ba44b08ca451f284125f)))
(br 102
(br 118
(pk 5 14 0xe5e55277396145d3514f680aafba4e90701d9c868315e37a1)
(pk 9 32 0x1bf08b0364d170294a7e11cfdc2d8611a39cf14530e6fdd384a53dbe498be42a3a56f42734b01df4fd98e22ee61089cebcee5292dbf0abe58e8bd98673e25b2e3553519c1fcbafa3ee33d0829bc8af875e16e6d5d1f794c7066367cbc2197995880aca72b1ac4d506af7eb98a80ec65532e6cf32d819dd638e340f1d5e8372ab43a7747e44f44114bf8155a4b45dd265c6b23ecf677318eaa9adc9cc862f1753405070ebbc638698e0e0af480b733f98e8e33a7e227ec74c68901f95042c80c143b1f23e0178cba73632fae1994bd63761dca47d00fbe5dfe80a429a3bc03ad0c973f439e1df3d2c468ee3ecd4c4422eb373d4a7a4d41e3bd5e6a805cf670858e98847af30fea2e4d0f0a89ba58c2648335935d97987678c98922a5fa67d79596126c107aa8859b958ba7dac54ccf0ef9e7f129de3ed62d035f569a3e0704a7f5796fce70f3425e38b87dcf6fdeb6d035f51f541f344c9b92c3fb14adca2585d17523a6692e578745d5b04fcf6382863df949ce1cae69a2631a252994ae5519924dd17029de44c4d0a5b34bc6e59119f3bd5f35317cb942a56c3ec0c5b108f5628b99e96871d3e50ed45343d5ed))
(pk 9 32 0x5094e0623e66f241dd46483b29b7ee01a2e3f486a60847df8d383212ec5fb1ca6d335a2e9b11b39de3bbf5e85a60f639cd8e5343d9be8ae96dbedb14a912907b3ebb63d52cd93439bef78855a16cf7947d37c14ad416947c31d313d88ea555b5f1ddbf4b2473e56e6d0be0cc21e730d42a2efdc036dbde6fe3cf26c74b04eeaf47c9baa6972c88fa957263d2ba3a29348fbad69a1db6fdfb43395a3adb912443c8641d9bd088da8ad9a17e799c46aafdc0316da66a9b03cf486ca00c863eca569b7edb7ee6bd26dd8825d490c3a7bf3766d0f52e576167a58fac8a171ac4ca9b43a3ed37058fb00dbf7ee6afe3993464973d2ec8b8abd95d0b42a8c3d17b9bf6423db150cd584ef7f04bb6fdc3d727710ad6e9aa3594c11f41087ed95f280afdcf613cba9ac3593bb29cc876611b06ed07)))))))))),
(br 117
(br 151
(br 118
(pk 7 17 0x18d859f46af17e9e5d3e619f8b669a8c9caf212dea9767fcba7e35334b25f5ccf5d9d413aba20e97be42cb81a2af73b59f26aaf1e9bc7513a7fc456ba8855496a26b71125d72d0f45793add46b1ab1cbe4dec5510b7d7c7535a189d446b4ebaa5d58857ac6bb09ed60adbb1a684a504df3fb)
(br 90
(pk 9 29 0x18e2ec16391d51e9a376c5d28b427af2be0a9759e13c884eaf6f2555f82a6f64cfffe08544ca83cd98ae4dfec69fc950d3c96f6784485654422d7924359d7db95eaac68f24b04384de2db7678b79561854c9e13a53b1d5fb13c5936467e5bdd8cfa6b5d0a7fe259f841a9b57cb8448558d956199f6f7bc957f1bea98644fd6ec1161cb96e5a58eb93e3de7c7ca73fa3c79076ffaf4db26916b83472c2b1973d2446a7f57442b1635852e63a38b6b25c4ec6a337b969ac25b02374a8f4d02bfd6346af4cb4d8ea6f2c79337cb79523e7a4bfecd6271aea8b7447b62b5d866a30c59d8b69abb3f5c629914d81a12ffb1a61972ea333d23822952547766632562d1e754d8d615330cd5f98cba0acbbf7f200d769519b0b12853d87dc23e4fc213b0d1029b1c842e7cf26cf421fd43d2deea975253d530c763d16a8b7c61b7b0abc4f938b47acf6b0f44e7930c663b53addfb67cf6bed2ebb1e94bf96ea2e5916df1eb3d751bdff7e3d8f24714e064439138cd5e023c9be432bec555294d6fc9623846352767c596c8b4890c5b8c7b3fd1803f5e6f1bfbaa337d2ec251fcffab)
(pk 9 29 0x774492a4abbd19738653b7d6490b364a9c8a7a3150e434f25bd2e539eaecfd8b52ebb199ed225093e1de7477017c9125db7c9e69db87501c692aafa31fbaf37a1528995e42c3e2737c757b3be8fd12ddfe9c2da342d37cfb30a8d76971f6039e61a5c424b21ada77525148efca38a6b09ddd5b5a6b92af0293a093c47259878a1399a5caf11215ac026fb7847cf1bf1a61f90dfce2a579d8894bbe4766f7f2bca7de568c0d354ba0a890cdf12dfdfa846a3dd08bdc5877cf35adc86739ad86e5adcb40544e55bfc1f62d20a92bffc44b52bceb657edc9d2d8239e2bf3453a4d2211a5a6b8af4a15b8b4e2a45b9f7fe1425b57cba0a84f9f67a54ea138cc27ff37c9dcf01669bcd52a51e147aed1787c25c5493c2af3bab4ac3e9516d359e6fbe7f617688ff1b496fd32cde0286daa9d7109d4983ef0a2ae74f90b2a7fd82ca74efbc14b4eb747949a88e2a469a71cf2be45d1b109c2ab728ebd866a45c130f0bf69f88b15971ba2da8a692ff3ae45904aa6bae368afa7c44f17746e8d55f987dbe45fc80554974443565bc8922e75bb8e7b5e3)))
(br 157
(br 171
(pk 9 23 0x629fdae23a4d8d076babf11cd73d1fb7ba731f749fff8c9dcd7849bbaf6b6bfab159e4a309f5f64eea7eefa9e498681996abd347a8fe79c823fed64a7f6f0f47facb6efb27a6cdf11d73865185af91d3f11847fd8ace4e0b1153d8a15c26a72fed74d34cb4491e973866dbd4cfd8b3c03226fab15d915cfd5ee2d6075b20449f8447629b6c5c30fb7bd2648efc27acbd9c16c366ffe7f51ab01cf3fa8a7cfc266d88f1e025fdbfd59bdae9b26ebab88af148937c1a1e4ad369f91223ae6c97d84c239bd724a060d2259f3f82657e222bdb5199050a2f0d72acff3d30d8c44618a835a1047ba618aff7840d9b3fdc54a7f1670d84268f3fc793f70ccf8aa3d9eb22347d34fe470ccae44fd991b6135906d19460ae1a2d9e6fae48b51f4d06b15dd194988b9fb8826bed1e49a8f263f)
(br 183
(pk 8 27 0x172a731b64076b8fb90b334d9af856e9553bfc0ec3256e6cb3e114d8b4df8216b3e8279122ce2302e417f22c7da0e312bb609b572b159503275b6de3fab07924e8c337f173478d64a12523d928d5f9727295217842b4acebaf99ddfdb2e4af3c0711cae3e11619d48223b0c82c0a7faf0ea338b55e833f2fbb694a7f04ce737c9eebe859a131a24f46f4aa6c229fa9cef9d4723d1e55e9161c780e1ff3bb656b27530a18876d478f4fe6f80f22b1413fe3e44aa8f28b23f9e59e21b69375a7eb27511e336c0e8b47cb47e2b309181d9f53b5cfe3357972dffb0010171e4f5368b73e1b12392eed795f72397ecfda6f6c099735f64af6f26cc4e1eb1eccc44d1866d7b10ff7233562b2c9bc7b5f1f97)
(pk 9 31 0x1349b7758949433729fa9f859347834ee30f8ce9fcad1ae4b3ec984405ccc5f6eb5c9bea7dcebe899d4eb7f0440bac95c94a2657e27a75dd2fa925c2ac616b0ad8a22c264321311d93c330ddd068456d62572c27238edbbac9b0d8192656c23f595a8e5c06d113abafb7aca3e6b47c23f14a912ef9abf459323feb20b3ad26c4b260d42c4a9938b963f03fe20d5d7efd281b5c9295ac964ece137cb219b93623c96271a0d972ca557249fa94feb106b2736b91c5dd20b2b06a57ad0b6daebf77924d36bab26b9c33269b624ac5afb5dd60d1109e61c3cf86347f6714321d6c96479557e80b1a9db649847c681ffe50309f724166fa6cfeac030b62b785b55b6fad7253f47c9fa259f1588b1493774b2d098dc4ae4b2de858adfd93770c8dfd667fb189912c99be8f1e5d7cebf2a77c133c955cd92e41c27ff8b5c493159065426d19c5767ac57e1a416c504a750ac4f6da16fdd8a67b2077f94e893d0d6dffd1983db2416e27b7ec66ad2a1786034d2e31bf7593c4442caddc1ee701f1d58d860d19a6ce4957ee56d9f099047afddfb77572fe7ea7b2b6cf91c50add8d3682de539644f3fab477a97f9bee4e3fab6c7f117383c797ec2b1e6cab4acfbf7862b539e8cdd63997af)))
(br 169
(br 115
(pk 8 34 0x34e1442ad2e771d8cab544332783a3d5453cef7383c88d7de52248eef50d41d1e82abae8fa541f9aaa94bf51d8da0e752b3b5c6557f3180a3cba0421f9f08b1a3c0afd4aa3f3a6db1a583775d56c4676b9a695589ba9f07e2ab38e50aef86d1bbce891b6abcf6427dd28fd5a3b4ba094b19a6f7d12252afd35430efb6539e63589dee76d815aed366e3b0d87eb3c4df01c071fd9e6d4689f36c1c7ecf2258c635744a24f36dbe3551d72d)
(br 171
(pk 9 36 0x92ca15ea1486070b78e77a54d8fa89277cdd0067d89c1546ba49621338759128180ea4e94ce661e56b18853f24c1a0f21fe8e9676a90bbf9df017bc679e8f9be33a750a8f9685a794783f66e3c9129b19699a8b53f1d940ca56432b2fd3506a3ca11087e498f2039e33c7f88c7229d74a57cdf07aaa6cdb2d1089f5d08ec40257ae05a0a6ace1f90c66bd51a2dabd9e5033f84f038b427fe74acf10a8f25809277dc57ecfe94ef6981d362702a0e279d0533c84bdb109cf25eabd65a63a5bdcf0a89c223351a50303e6d5d26c096c0393da650aba8fe70cfb3fa80a763f4e6d99b91ce966c130df2d3bed562d7488b61975a5aafea338b44f3309c324bede6e6a3b5506c784f9f8bad958b40abd4dac73ccfb211af5d2806b28fa709cf3441680b8b39fa5b7fada098670f31d387e2d0cffa9e77ce885624e93a5b03e9c5a3cac4428fd1a25d9e3c022d47b190d8ac98847959a207b183fe27f01f03e9ca7713c86485c27ce6351b68ad455e5a21b8c7f3c13992b1e45ac9abc91779bc98d4242dd4cf8f51a309d8a55d394ec76207b195946d9a22b5390fcbfea5d)
(br 167
(pk 4 10 0xeaa721a6cdf6193b96ad1f0147e828f)
(br 122
(pk 7 24 0x27414ba8e9b5f74e82602e593b61dbf53b8d295f313295360173cb89c565a42c151ebd8c3f0523eb3c48909cea112169ebc72c2079dbf40f44b141a29f9c9d9e2b5d4b4bdff71076c3af2b169ed8d2be4da0d6294211c6792739eebec82940af71acb0a6d1f82579d4ba8fc11322143aabaf42c3f332e82793d74021159636dd1)
(pk 9 27 0x2a1f81353a242d8f847499422107f9323f6429dfeac9ddf4aa16c504db6508564e8519051db26b2a3804feff575e3caaa44b20e634cc05679deaacee23f85a0a3f0f30b05a5d5574a509be44808e50a338f15d74647bc05024f47acaf19739ecadb6334789c442384e5d9d0cd7528e7a3e3ed46a169d27f4e7f07ef65b6bc134da3c5427044564efd42d3a6719cfc13b109cff53a247615e5e9b1984931456d3351dce9116d4e595b73d8c33238479d0fb98d9b0cdfc49feaac6713958fc19270984e764fc27571f3fc5a59a76bb88ac0442a742c475904d7aa3d1478ace2663f08e6472e3eaf112da77d587dd1e2bd69601ce5b38ce9a3cdf5158a3e9d04d8e096d710fbbf51e53a0753b0d0536098df0053e2bffd678b6677f84b852b1de32e8a70570fbc916d144e14afcd427db5fa84f1e4ec1a13d5828c7feaf85d00e7bfe3e42e1afb3b4cc74ef260d7aba30364d8951c1adb7922398ced375e44abaeb198881119a25079608d123e33b197)))))
(br 127
(br 154
(pk 7 20 0x710ff88b53639c4936fdab2f41ea3659307e1db5db03fe2bd2d97adf2bb22339af8045a4f19cea16c3fd30ac77fb7ccb90b8a93ac92ed632069d52a33f3a3c049785b26352d14ab0d65a4f3428f83f35b7165adfac88ac1e9534244bbafdb1855648f160162dce1542c1e67e5492b4cd083fb72bf1b)
(br 166
(pk 8 23 0x858ff85844d46e6e2b5597c940d724ad449fb115886f190b33e364f3fc4f4aa0b13a8d65f250347c898b1ba115608b1e4c0292637d7c2b41659c6a364c5f7b33e05c05db3189cce3c8c958df931744f333ac9bfb42d9311272a737934a5b747c27d951934be1b57e5397d9ec9329f3e6fc2c5adb3f667a60dafb01338ced4cb06cf27ccd3fc796ba6dd6e2910116a151279372353a89c9524ecc82db03e0dd18426612abafd9ffd93c951b60608998436e22669934b09fd6498ea274da8c140d9cccaffe558ff8b415c95a6e3c22cff6108db6da115b1a9e45b1ba56af78cb6d3562016deba44564224c650a3b6f922495b66fd96b)
(br 178
(br 217
(pk 8 19 0xee9668211c7f2a2252bb617cba7edbcb702e1bedf26257f7621756f6486723c7c3c92b165b97dfec5633db0d2e1fd9173b6b22e8e66cff759fb95592eea6d5896a70119da889820f16cef99d223f1e4d751a679a59e25387eff35488f3167f83f6a5b64fee0bba4dc668553ee599fa5444a85725fa3ab6d58ceb7c61683fc6d62235fc8fd56ff7c9ffa60fcacd7b64584cf99a2b93689afd8bb253e3112a527)
(br 193
(pk 8 20 0xb7e25f657fea713a3e33a2c8e6b0f364d096e365899f1866b10fdf2ff8f8cc0a566b24da4ed130d85404e3ffb29d26dad13efd9663e152dcceef0d8d64e344d931d99a94335695ad6cea428962d4497ecfb975f97de2d7a5032be2dac4232733975fe31c62dadafd28b36e5bfecd62fbe44f348b7744f15cd3bc6b33998148b3d409e311edc07b5edd1f49b7a535c5a5bffc2926d48af4d442a7422890ddb84ffd84e936d696e75a72bc8bdb717c5b631dd3a8d07e9619f1d69fbdf962d6a5e7dc45bfd4e3b85093b7562fac8aeb4672729e4da56889db68417e144e365b9e42c836dd1f8be94237eccf340df16b35f3fcff8b339ad88c5f4d31eb8f24d915eb2c8599c9a4efd84fb715c2d1)
(pk 8 20 0x3f7f92e1f8abe4236f342c9ac409dee36062f959175a2732d622337b5f1a3e689b4c8f9756e3c98da74e5c9123b619b6d0add75f97d969ac65e32e69c117ed175a2ddbc6cc0cde03eaeba753f6159b2dcdbee95f38b596e5d0548c7eedcd63f36d4c16c3e891395be53746815eb51fd82a896b9b7fe127b7c6dc23993b31f005dbb72d2ddfb2308cea7fbbace16844def947ecfba6c6f1d558ce7efad35f29d27d75fb26563326b7d3058e96dc42bd1d536671b35934d71687ed6f90a8a585f1abf)))
(pk 7 19 0x2c955942acdf58b888407c133db7ffb082d59380a7ecafc07191c6323b4231baff627b209f19be07ff95fb5d22db9d0db95eb37f674cfd9fbc66f9709cbe11c1b564ac1e8bc65957e1fa7405b627d36f7a54b456df2b6445f6b))))
(br 115
(br 154
(pk 8 22 0x586ae8836698fb83baed5069d6fe16878e5862bbafe2c575af119d64c8761b6842d0ee068ed8cec3197d651db0d8571676192ba387e4491c6f1bc93a8eeb075798ffb0fd3f51c2be4ce1f707f8a624b4ad866e4afc071685b8c6f8b3b1fbc64b8fbf592e726367be558acbafc08af6cc722e27f24aaa327762c1f72b239be4e03d9f8cd36fd799837d5d03f160727e747a87b37e5aac0f29e04c9fcc397a26df121451db2d1f82d03a607e27ab71910b6bcaa769d5904e85624ecfe1f986b2d35661cb83baf7cbf666284041e662c972b22e150b53cd37f00ddd31b798e2766e6fe213ed8ed649d1f91fc9)
(br 166
(pk 9 24 0xfb9422958d24a625fc226275c6f2a337d59289a2d4267dbe31571b3c33aba337d72835e57c3eeebe118b0cb5d5f8672da273b1bba6a85a9e6357ce840ca873ca92b5e6f413d62d440b904227ecc89d8a2f94b5d22c35c4afb1bead84cc865257e032463caad7db3f6822f844645ad0857daf22432b6da8917a66f9a8bf647f67db68f4d61f6358ddd17cdf1b18fba3799b0722c07d462471b7251998adbecf57965d6c357a943500d46aa7779ccb8b0e70dfc57cfe075b9692645916769122dbc93e02cf759fda147955df67b5dce6fa3c045a67f0f885dd24c5f1995f991a95d0167479a1a2516b8d40bf49f0fba75cfb6353f90cf991592927c50acbe75c5cc5adcec0db427be4564a5af862ceb991ab7cefabdaf71328c78a2d76c2d73ac83e33a8336e598219c62d73f1)
(br 195
(pk 0 0 0x0)
(br 105
(pk 6 14 0x1d5223bf6d65358c3adacc58330f45a191633d74e8db77a75ef53d22ad6ba0810d71969aeee9903d8c5ad099f1b)
(br 178
(pk 8 23 0x22c7cab2ebf33d7066d71ac97748b191f8c723fa19bf77f26cc61fa154733c33e6e42b9151cf1169dc6864ab5d9e4310b4c9f7eb9d6fb6516bb9ec964339acaacbf5ae473e65c02fce0cf5f19b63fe2618d94651ab3bd7131d9dd679935dfc0ad303cfeac66f973eb8aff476a35c923a61b0e7ba7383d3e069df33c4560b160d9a9fd0c7f1f96fb6698676d8ca38ada996fdd70347eee9b65d36d0e89d41d46cb961ab6da083cc6656ed72d35c971deac6b22a7a0bbac61f90dfb449f1dfc4c76e07d934dea6bce8498cf1f38d38f9bcac63e20180ab44f04c92a754fef864a416bf2bd70c94d7e1e73937c5f2eeab54436ac56414020f6250c6730c3d22a7bfc59b63330e2ca528e24b7c9)
(pk 8 23 0x6b8fe1e678178b634e81fce637a8a463b151a475ccf5445878fc91017bf4ddd0b4aa3bedadfa8e2cc4db2219e298d5f8c35b4f6a313ac40a6702c6552da23dbf9bf6fab7ee458850091ab16751af7f7c0307c01b1d722c845bd89ebcfc4e703e2ce232f5d2c32577a09c74ce77eb549162673a2f3c9a45c7c7e39c3f02c5b1bde9a4b06a19be67aad1b2255cf9e2d2f87ef9857753f4abac75214155e49ba8d86563b139bead38aa968a75d65ce9ddb))))))
(br 193
(br 103
(pk 8 23 0x57e044eafd8ffdd42ab478afcbe139ddfd8be9b2385f45d90ea61acac467b719cfe50b2623ab34223630eb724b347fd964047515005dfb63380f9a169a8cfdc59cfb93c1311c67b11e4ccdb36ccc794147e9e047d2cd632709cb7842063f7876c4ea3105918bf8536c6ae58aa31d6c84f1115998cefe67eebf34213833f9fd90c6702b38c3ac2d1e13e7816eba236367b0fb92ae4fec7ed9c44d080ba51351abf0ad9c76a311b1b3eb939316f663eee6db267713a0aebf08ecf5f0cca311c9dfb538ec647b562b397c84eee23f9311da11fb9aafc9a75c5d91fb64bdc6867ec87b775)
(br 91
(pk 9 29 0x18c9f699fc96278433bc7bfdc23db39ca50f3de6a040793cf207c2d396534223cf1c214eda16c98f2912b7ec8593d289baf8e42a663f78b38761df753f4d94f663653d51fb0f699da1464d5054fb9dd114fc131ade3590cc8c8ffec858d8373642abe0d142c627cdc202a98b13f0cc2784f619f5f10f8d8351f4129a3056e849fa5855fbc5eb89dc26dd39687743c3f1941c251d936728eac689d902b0a57f19663642a0aca6d551676b9ff053f1bba4fe24f551dd7d1f312e71519c23a84499db1fb33651e595997cfdab1df59663aa3e394111d650b47bf50dbf6619b51c76b9c35782344843bedfaa34dae444c59ec67d295e6e9a71f3a5cf25946a2c8b3ccd06fbe4dc287abbd9cb21be22b2d3095f467f59bbadf8caa8b79ca761db0e862c97ae25a685a866777718db85224ac491941632bf67bba0a2627acff99f428ccfec69ed622d614d92dceafbb9351653e799dbf28d4eb30fca5fd1e51e322f8bf522ff6758accccb6cdb1df64c4d0c8b7ed5e91519fbc6858d886499695517af75)
(pk 8 23 0x7eabad896414fe85bac751ba22d260d61281f4a538121975151851364a61c36d836331e02968cc9c02af5c6c73c2c69c33c3792dbc2c6ab4a7c8470fcdf06f4ab2ad2b6cc9c5124db252bf066e49d4f92c7ba57eee74abd168b6761913e7fec2945299611988ec551a1716cf8559ea12c9404fa50519b3c5a4f8d6692ebcb25c97cc5867844b85cbddb30e18a5429d8371e017f675b208aabcc6bbb7567c322950436c223c5984b485cf852c5ce9cf1e3babf57fea116a5fdaea23b0a759ff5b0ee11ccfec4eb2557cd12628668173c8b4d616fe162cdd42a57eaf15bbb6c659f461d2ebdd464fdc2cf297f67)))
(br 166
(pk 7 18 0x1d6854b758ff843ef8933e8cfdb79161133e4c8bb7224c6ed827cfaf15b0a7ec31ca8ca066f67d5eafc1fe1712496166dc7e313c63671d4db4d2e8e4a2dd7c7f3138c9c7faf31c2c795bf927eda1)
(br 97
(pk 9 24 0x1d68bc72b1d4f600bd8b790bce1fbac6f67edc8ef915a24a062159e47b69464e5b50592e33a5adf6ceebe5fcf797477dd6ad0c0153d738d34250304d46e2277743f3df9e2d9a53b8896a7e712d89b5dfe9a77d62677fb5cac56c9d92c5916d7e51b4f0a37bdfcf35dceff3ec7ec2656e89844239399c85d1a9e194b87ea567810d4fecea34866bf0cb134d1f65a04c226753edc4be256ec713a8cfee718aa34fd8991c2dab57cefa6bf601b6c7ccd2da5c8b4b2c4445ab70fc2af37f12eeafb2bf75b6d9304cac490565c6f95d78564ed4af8dffb09c7e2b4bfc8acc8fdb389f3c51c589c9723b1427c3191c98aaec471a31edc61464e2766be19fbdb5782d3b6a5ec9b4973eca3e73f6afc7273e782a3efde20b190fc9ccf7eda115f0bbfe38639305c58550b51b3c44c9f33abedc27337169d87e56328775)
(pk 8 21 0x518ff0a02e85e1598e5dd759fbc324a5bf5f1bc9d41a7ed867e61518fcc553cecfd985bcc2ca37c928d2ebfbf90f2694e7f1e6149c57e63987fb0889d3f5305e128dcf19eebf30d9efeac213fcafceb66fa6aa92c5f15a2d0ac303ee472bf026fcb4a36dc4e1e6fcefffa0b15f99cdfad043e491337e3d87a8423b7903e9e640297425cca9ebae398540ccb19ef55ad73ad819c75d4088d4b90c3261024b42e2f974cb16e8d0445b7ed4c1605c970fd4657fd7cb785984ea19622784864b67a3d0b2168d37c9cfdb1a613f78e3f1db43b637edf1a1b73080bc58f2bd23)))))))))
(br 115
(br 101
(br 127
(pk 8 25 0x253fce4b7e8ed866701409487ee237d2a3c87ee7618ec6cb4f50274c69e673c7a9e7788e34dde43229421b34c24df8f8ef27d861b5d56d5dbe6c82b675962456df218f2baabb36e61b1ea01bf442128f13c3c1b09d856d4dbe5862d1d8f2ba87d987673ab631e4bb6f9ea91597322bb832f3e18c88067ebce6fb1bf41e0906cee06848e565ce1ff1159647f7503c03738243f638f2da489c5afc4ea4ac6677e6338761d925675209079bee756e9806f110f9886afbed33bb19bf6669adac66f8245209674f9840de661fddd8fa0da3252bf8d87d766bf06c92c0c6be9b06d0909ece1cf38f2582f99698cac1f71b3bda6610c60b9d2e090785be63bdd8af0fb7b5)
(br 97
(br 157
(pk 6 15 0xaddd3f51caa74cb58c17ee4b63836ac5fc83dd1fc7e20bd5be37f10d4ea9d37d5e5a63d247f0f)
(br 222
(pk 9 30 0x1df83e3b478473fe6e4b848df4b4894b8872527b317f706ddfac5c53f59968fe07eba7e6a2d7eeb921b8a454a16be4a264086487d729fbba2708b08e4421b5cc36af21accf52ccfe4337da80a44037757b5224adf202c688e327f12faedf8030f2bc08de470d9e27cdf4e96dc32f7e7f691ab38ffdd1ac78d52cf9531a8fa36b8bf5bfa781b5a81b5ae7d0a12dafcce26008db0e6fc2459b53f83cee6fd0d22ee825c5ea35049bed7210b4a63b774650ee2213d41ea42d77d6e6a3565b7e529fb4da0494f6bb507d908fb4da5a61c884752328758b8b99be3f033c3127cd1ed5751da146f00dbfb11ad3ce616d109591bc07ba37e1cb942bd43b6ba921823562216b80bf52932d1ed4c4abdcd66446b4f1942bba877ebb9bf6b90c4700c2d52094dc3bebb7e8f297ea153e59a8878a535dddfbbf54f7f2ea3faa0868a4564cfa99962727c2d045441e9c4d2ead4a26d5f46a955907a91490cfe369234f2174896c0235a24fb7c6fb39224a879bef50b562f7712c46bbf710913e37d5f3dca5ce1c3a137deaa2cf95ae28f552911cef6267f1c2999b1fe42d57c398f64c6acbe7f7d76bf)
(pk 9 25 0x4b31eede23a1d5e1f8eda85bcfb88765a37b5d49dd0b5bd6422a2e3cc37eb93e52e66f92dea37cfe970f1be2bed5d2ac864d43ca11ad99d28fc2de703ce76a1fbf8d566dc7d673a5213f753c22ad428fe1e0791cf9d72ea366facd88f9f13735943885bf142df8843e71303c856f049be917a80f7d3f9967ba099b83d22f5048fa5a07efc4204acd1e4790e083c962d288cd2adf12e1ec495517cb3e1091a8732c9d7eaf57dafcb31fc3ca7c8ac825fa32c09660f01893b91eace35a228e7c46942697c968f58235dfa744369b4238b58d21ad36bbab21ff120808ecd71f75ca443f1fb96b57e83d48170c9beee7c8b4ee63acbf71685a76df963c161f9d2c112cbaa94954f00c4b3a163bba3bfc8ec3f1a4b6ba8f6a7afe88577285e7e7777549579a60a743256242850fd46e77e8d5053737e7600eea32df2097250a8d3a7b96acb9c246fcb5aeb13be4dc035953daede1bfaf6616a90b50ccf90c5aee085ad17e8da2c75d64292d1967d496d401b7c2ddf9a545fa9f09fd753c77eb12766098b63bbdd72359114f6bbf1dd0cd78563a3c12f52c5443c3577079128542c5296867f777477a7bfd5)))
(br 122
(br 157
(pk 7 16 0xc81c821a22734ad78c7532fc57ab614a8e5cd06c813c3e418f95ee7d6416f13f2eeb9b29f7af63b99bc05cfee25901715f308e78a7a50a7372a1becbb99e77c7ff63f6120f1abb9fc22368dec231)
(br 167
(pk 7 18 0x158ad0216c2c7304ef26d497edfc627641d94b5e21de2abce25775216555ee6c2c5e202eeac50a8f81c8a2d7cd986b05be7315bff388abd494dab5ccfd6fa16954295a5a3e8158a03861db7e917ea24f88a7fa02b773acee407b28f8c54a9dd8915dce63f)
(br 177
(pk 7 20 0x4b9fd44d23fefd3a6151b11fc245afd0f03d5412a29f77618ae1c01a1ebdfb9cf92b1c22168c43b439264fab43c4e9b00b8a6c9f63825fa8ee5c18b8b1a9b06a5c6bfc277e76a21dab9c9b0f520c5ce2b32c27734f9c7c1f743958bf1a8c4e6eee75d457665d4ef858065dbe2b5d467e432e25607b9d13ba5ec8fe35775d4016a417759f3048de53e4dd907)
(pk 9 27 0x14a54fd428653e60754e7cf32cd2a657cdf39c24b3138775eb21e19418739cfa3125c9b7c992864a77bf8ef1f857d81db5a86d0d43c8a0362114c9708d45a53ba8ff9e3375362bac66856121ddd0fd84b56414057301586cc66fdf9cc0df24f8c402290507be422eb07fcc669137cc80314acb9dbf0547cdf0781fcc0f7f565c862c37337c766a59253f913e3f511a94d937f06a8a635cdc64af0f199966f85bce3fc2a084f0e0c9dacca8047f779a997ccad2b18e98ff0af96286d67992ae536b748914cb27d3a57c0faa56a5ccb1c9ed65ced427daacf4ce73ef13be00e16c424ad609631f19bf394c534faa83d490a3eaeb5edf7af924b9dc02f9e3981708805ebc6a75b4d9cfa7df3f41ee30a331cec918805d36e9436a15dd0fd5f21453effc811efabfafac47773bf41eb101f15ee76a7d5bac78a8d93f61233c9ee73bc120f8f9c40d4162925295bf428c9a59eaafd2b07a9a91fad41edf210feaa3fe1193bc07d8e4205138cd0412b25438b5649f07))))
(br 112
(br 114
(pk 6 17 0x449d092e1cbb561b771a8695da304c575dd145245b259073e6b52ec70cc78d52ae94c58f259bd9f7ca5d0e4556d9850912bec42c265a550ed46ae8496ad7f51)
(pk 9 27 0x2fc56c7f7d64045333a90a566b6bbd4f11eef679b0ce32cbf77a305aa266bf0091a41629a78a72e3bccc3fe23e83fe28256b373828fa7abf8ad5233f1285667f2119dce7f43bb98e3904b9c8f53d5e3b82c257b9c9a6da7a3cf7cda64118a7e5b4ece76e298283fbaa907e1dd7a0b09df2662be5d4bc417f5e1f8d8e2c71fb0831579ee56d84732f764143adaee26f0343b92bda50fc897cac97927aba26c688e5ddb41aac0fd0e6673bbaec36fe18eac27337cf9217fd7c871b15bbb0d98711b0febc96975b41a725bb2ef1caed98adfc9d3394bd4771dd4c7a9e0915f33f5b6a1abb942a79decf15eeefe0dab6c8a7b5824da98363f0ee05058fabaf8b79bcdc1fa28cea4128719839e4ac92b4d9a40ae66599d5e4126f26bf01f2bf4452670388eaf01e6ccf6bf7afde26249ad9bc95f15a3c578186295085dc1b52af3be4901d9ecea79ce66d41b03b2c07678cd2ac23f05f9ddaa556ee7678620d0fd4632c319b421aff9c07d1220b091758f13cce1fbe4475f56070f9f07604e1c877ecf6394150bac226199975f255e199ef9849c29b388489c50fca748fbb1f6ca8b51a93766f929593ba8d54679c316f))
(br 92
(br 157
(pk 6 15 0x1dd67f67ee6cc834fdb78def71c8df823bc89af2c915047e04c6204ca7464d8e71c44b1cad46fe28cacb456fe3b9be0abc2d1f812d48f5204d9b9)
(br 167
(pk 7 17 0x1c8e5abb8083c77d70485f91c012d07ed46875eea29aea220b426922b1dabc22fd3bc4756c1ddd5ae096f8ad67ce1da8df2238443956b97f30daf0a0ed462d292b6ee285be1fbe49b5314f7e5f5b2032a3bc56d4df4af3)
(pk 9 24 0x56ef7c8e43293355d5667f6295c381ef70891f6baea07d1b2598eebcbae398652a7b142d321db4239590792a89313ae69a2a990e3b27e14296b62fdd6395788edfaccd72de733cac6220a99061c8364ee88940d8a3957f3cab5d4cb9c49ce475d47f0f0da2d91f091dd33fb872ee9fcef0e1947daec321dbeba946a4ebd7cac323c9158942940c2756e72bddc39a3498238794ca4ac623bbc91903d4d7520eb8a7465f9657520997b809bfe3bd43bb3f9c6ad35328c24cf37d5e85f24ebf93c935f15e38df2fca461bf9beb21e28fe462423bc5a6f26a0f439be1f825ae17e7753c3f06877dd7a875fa092b6467d13fa09dc2265460729e604e959b3fabdfb8667e3904876c362ab2168f927c8c40f298857209c70e45fa558967d7223875fac94766f28763d99ddcccc4dbba42879916abc872fc7d7ea6c764fa8b7c4291c5fd185bce43d98a50e5d40937ce5d4e559045b89166aec39fd362fd054f518c915aeee5cfc93f0688e20687281b15e4abd72babf70fb8e54764fd835e488e8fa743baf4162acd650a390895f31475e5637c2457cdf2316f)))
(br 77
(pk 9 27 0x8f47c7eca799518deacd4e63b519c86c335295b8439c31bce954f5d6c0600fab6fdea1efddfd44ee52142d47dcf508061b7be2e6bc36abe35d30d7f3e1aab5ea1b59c6703e56b78eb629a9e590fcbbfd37a3da9afc850186d526792c36b4d1e678f877b5b11bcadb143f67cce52fd1b0a167bbc03b705fbd79c35e94278836a8d28d7caedd79ee4a0a67a6c0a0959a14de099cf1f0da6781f15a09e35d7ea89dd1eb1078111fcf293d536cfac4092994aed6633c70316ab2de567b852096ae76fc4f7e8156e36696586acf7ea086cf56187e777eefe0e1abf819a7bfb1564310f2cff71fb64deaf7386d0c59f5bf103c50fecf7ae8af6aee00e88eff357bf767d0a11d5f02c7964a14d7e18d88dff21dddf57406a28e26851f52b6b762ac41eac5081ddf1924b34ac51eb7429661e363f4ef6afdd4f1991f7685df21881c641ea4f209e9d1f5ad3bc46a8abab1284496fd9f33a148277021df0424778f94f0f6f9fb8243494426c5bf41f479f4ef020da59376e190f0661efee641f51a17b230dff9cdf83dbe0a48d5639639cfc4e2fe25cfcc3445347b370d824031ca5c060977fbb52ed64d7e368742b3becd0a8d052edf86c646602c74294ab5ce0907d7)
(pk 9 24 0x7f6b9a95e7903cc8650a3947dfa2489e4deb8f30e33c276afd538243a92323cbad7dfc95ef704ea6773132be3c83c450549e218b377ee7d7afdce3a89227ab5aeb13dc77117eb39ce32127ec794d84e7f7a99fc4d40fc74113e52413f8b79ead66e02fd73b3936b1d734caf6a5a4286be4e969eafd1eba641d727629362d739bc87ed33bdc49f0b5fcc92a1dbd4e427593cc35e39ea611ae66bf379775ae331a75ae6448f2778eddd0ef1e48dcf0f21ed70eda93c3842998eadfb1cc8e50461a995b67dfb30ccc797393bac31f915fcd8e851c8ec6433ae6bbf9f39e417318cb81e6ad309f24d339d661e38d8c383be28202fd53ddce25f8767751a14d7e02c529e793bbc40f24a751fe603cf1eeb150ab91956bf5fbc3b9c1ea46a4ec3968ee7f2beeb3630c8e35fc3b9ebbe5bcbec1d6c926757aea7ee87dd6392c5425a3d91c03678ef4f8b6023c828c32d51892bb85b04772fd6efd00ca4ef1df5c1e1ddd483cc2d731f85a043a85fc120a9b1d754a99d0aa3738d5fc3f2580825aee7c42840377737c87ea34283cf23601f0c5dc1a9f83d8a1f77923abacce321fa92896069b04abce32e224bf2bdee62b0c124fa7e9bfdb1caf19416fbb)))))))
(br 105
(br 156
(pk 8 26 0x26faca66ac49a56e2996aea3d11cbaab09f09d5d5591e44735112ef99fbdb1b62e914a106e119046c85d5c93a150ee69a82869136dfb36ee484552d10a44adcc3afcb95d669996402335921115ce69d7d4c3c828b2514669f1150c1ba6911428bbb65c8bacd6d8263d5924e57ecf8eb64a29a6fec5b44b919a14821ed909ee4b9ba85d2d4f964f351a4536bc115f45b08a5d759a3c8b42d6aafc72884f052eb2c20f3d464806435ba2e6910e310bc373632b4da7e732389b86080614c50d245cc864887cb922f631f3af3154a29fee35c7b3086c7412d57a14030b5d546b2363af6d8d34b355cc36bba783dc373a09a806b77e9053e0ce19e5fba8c3cb9e1428333a856fc9f4308576c682334f7f)
(br 174
(pk 9 27 0x39ca3e747c5b09494d70268eaa7c77fadb989287a44324968ee5869b2926e0cbbc2e5bae72b07a29cccfb9d600c1e8b9427b991c9370dfa3eb7eae8891f7937cedb3bffa5283da6c68bd68b924555fa676ba2f45468a3bedc121a5135ca3a6d72655a92cfc3210ead16b8841257caea2655109dfd2869b1a2227e92653613d7bacfdd3f3bd51cb125f3f412d709fe716d5f3bc1ea2d4a2ef8b6c6216d82428dbf4ffde0f1cbf7145dcbe43452904d51860d5bae515b60921b094daf5b63ab624d4af9d85521d12aa8fcc0a8a3d489575d76c6513bdfaef27ba8d176baed3e698497d5371095f3582524e7e6870450ca6bb7ecb957cac9bc36348a0a8cb89fa787bbf70bf9e426930d3e3beda1cad019ef45077fd48909bc9f1922d15b8e719f7a8e0d209e8eefa51f9d50c9ddcd6e6587dca127d0f34fd89f45cde85bba9f826e6c2eea3415bbf763dd9e4b72283c3bd15b67387a4a1084a0a45cd8c236a2633eee954f9d)
(br 93
(br 228
(pk 7 25 0xf48534ee2f8ef322db190c0af78ef5142a2f5403fa0f123453f2900d0a2db6c6aee6707bdf5a26cf5fc02c67ebfaeb8e3507aab1d2f7636c0d18ce012fdb85d19bf554f74d17dfb51a7c7f3b0f6098efdc663bf3519ee3bfed045f439e47bf9866ec779ea883c3d533f68ca38e8a147fdf3b3)
(pk 9 32 0x2999fc6c48898ff784fa858ec4711a6853f399ec26c3e392206ebe63cfc124ce4ae89f5b03308ce2822399d50f8a9fb3e681ab29baf9ea824e7b9cd0547af0068a0cb8796289c1a4375f51d052ecf9ccd7ecc9f314643a9ed5b08779f28e8aa7dda06684777b89ce6cb0eeaca06e67bf39465caf827a737599673fd9cebc7f97bb3acaf3ab095fa7e5f0d23a887afb6d64a8e4fcc5c34175f15a55622af7e87fe7228b404cb7d1fceefd01515308ef75d4213bed9e8fa639d55f8c5ebe2d5b81efa34ed94dd6566619cd308af3d1911d5892cb809fc5a2bc700bd18cf056f77361f50d8d6661bf8ec69552d0c8855ec716a8e9ab33c934876e1df0e8a22c12e4acb27083c909149321b17f633013b249c23aa97c04e8e77871166f32ebf4b9ddde57562805cc8af1d467babeefba22b1acc2d433520aea3b47d66a39fd0ac74d00cf53bd4faa4394ff445218785abba308acf222ed153e211158d22194313d4f599a9227abb27c0804325a778bfb61a8145c9f122050d76f79fe5cdb4b8c9a45f3f8b40f8ba1d229ab3413cb13))
(br 84
(br 228
(pk 7 26 0x3cacc1e542286ab5db6d3772ce5c120f1dd4d7527c43b763774f5525361b1e422217711c1ab956a9e7b7ee3915dd4a6fe5d71cfd63338fafe7a2b5223be34bbac849f3ddfa6935d9c03a673ba814c61e29e3853ee4204f410abdb1da68bb4402e67f0ec6c7a533a41bb315361c9dd367a2b29b79778e27e7e09ae45fe7)
(br 237
(pk 8 25 0xfa425bf329b6c12672196fa6c6b94da744e94d514a1aea096d968792395a555c99d8cb645a60f544c4698cb44269fe8ef5451e6cdf8185b9bbf8fa0f00d55b67905a8727bdc5b8ea277f62a1cf728bc88d4e82557a537e4716d58a50537dc333b09b4abab7e393da1dfc5f53c346721edcc0d0d3e11a2d2df0327c0843e2788eb93fab2a968ce5d17c4f451714cce6d2b18b9a7810493edba4ddfa3a26ce33a4b6e08dd94768416dcbdca790eb42846cf2552d84954e1ce63c8f56e1e5fd5e275d94c129de96094403d29b64f90f372e5250855edb1d90cbe73ce94a1e5c877339280bbd85a76fdc77391dcf273eb04c163ee128ec5f11c2384dd6ee8ee817a4837c959fc26182378c0c0aeae7e63b970ef86e6a2baa1c9cc0d9ba5c1e495ae7f530ff6f4fb3)
(pk 8 21 0x73bf8be3b1f555b35258a2f8cd3f4129aefa53b8fa494dfd559968accef719d3e21c39ce2d090129f9703cb63485a77b66dd1001bbd53bdcec27f5b93e2d14345b6bb3c8867727c6fdf4b42d9f8420477613c8aca61a27c8e8b8fe5bb388d298353f6fd4f01914d28e33908b688a2432e3eb6cbe08dbaadc7fc24313fae691d8b47915e366f77b308e33c5d8e099a4fe9fdd94f169fc4704bf4795bc19b)))
(br 97
(pk 2 2 0x1e5209)
(br 164
(pk 4 8 0x15b2207bf93612d72e548acf227deedb)
(pk 9 35 0x10436b3615b985728257ccbec87175d4e77673a2eeedb10c242daf29d3e99c6517738f50195acfb8b5d7d472b61d9ca3e1baa55779cf5a168c879ec33765daaa8dfcaffdc2d3c9569e53ca63e9e4ac77addce779a69525116a0acc08c533751bcaab98b4fe12db2dcc51db1a65768ba0a1c87453f7e70be721b59a1e98790be64acad7f03f376da740453b33b9b63cd11661e761e60879524227c269bbce1b29be84229aa73fe8643d9c07b39d84f9d55f0ac1eafc367901fce327d1b44f89f779d39f6d750ff466f413b8be3f8ddb8fe56be83cf40883d46c3ec7673fdd81ea7f9d728551cfa09abc7937a2ea30da08bef7086aa33dc8fb369219e74eb6d75048be5b2a94745078d3750b5fc3f93eee3942c1e239dfce37eee360cc89ff08665690ed824db3fa454cba9fd6e138d8ac8ee74297386ccaa7f2b30a9ac94ee1dd923ee45dd685518e46627624a7bbb1d5e1b30d996e27eceea55533af914a6763baddfc1b1963add859b8cd665b4929e32791dc251d936dc239906d96a3c10847f1b1d99febea39b77130cebc573f245571208c5caf827a13eb70c968887b5e6f3f826578daa7867f6c774aa3bbd39b)))))))
(br 97
(br 96
(pk 9 28 0x14a69019fcd5c4abdcd84369f9964dd5a8722451534399f793e6f8f921c496e4133aa14c9b5f45e09179a413b1bdf236192db7dc34e23eb6238f7492588df558f9f8a3f937adddd731db7f84247c83dfae667a28f29225fd07de02675baea4dd353f43ab476bee033e21aeea0f355124ca3db6af59f737cd28528a9e79cc647d5c4fde3c1e4989277679fdef42f38a3d1b30d234fca084937592776d7d9e7f0794a29546ad3d9dccf65b9d350ee5fbcf944aeca3db2c53e52ac146a6afa9615db3c64b99be85a7554ad691f89637e46b3c04c4d661baa3dccb82cdddd025a4db6714a82fe44b9c8252acd87d3f1f426021b1979f67b9dfadf4387d53ee587e52d48277315fab1df8928b9fcd554dfaaa2e8f1254a56e1889f78a56739c67f721723cced8fadf9aaea8766e5ba7bbf53af7a17592820d45c0b88641ed636dc524aeeaa6ae70cb78358e3951b0a687ed276d51519a43158c126f1599046c1e2949f7ff9d7)
(br 86
(pk 9 27 0x34744e44f72ea914990589922435d29e772248d5d95a48d9d92167752250644b6db14a08853e29f0424086cdbe5c911fb515f6d8c9eea329219dfba851ced5549f6bbc4d4f4287a3ccfa8cad0b1575e0a5c43ebb781fd3ee4cfb9d2ed4210c96ec1090b635d439f43b9d86c5b307b7cef80d0fdaa0abe37457b667124d2210af6c6d1b6d62ea3190ce5c212be7dd732cc69bddf0789c654637668cf9ee216bdd47a148744873969fe2513527c3e90f047559eb9bc12c713f4462b52d9046c5346af8a7be294df29862096119428afc5d467b8dd2e96649ce88ba8eb90a97db488259c6fd5fe204948da1ae662e821b59aeac21fb132894d4f397890cafbbbe434996e96d56289ba31388fd0e1b22e45c243672f8a8e10dd28e66eb34294d7a7866462e1b5d44fe12587e52d215b6f5def2084accb7409e2711b339ee8f512131256514895a9e18aadb43fe49ae848677293deb755e5bf5d53f29b40eb7dfdf0b87e1991e24b738c3ec752574b6d4297895a8cef5e12614d2414d616fcb75469e21d514f53fa510f29edf3df1edbcf)
(pk 9 27 0x1ef560db54ad1fa1cd74f8c92e321f80bd8c78fc4915ff959737e80b93565cdf2ce659fa426b8daf7f135def9139ab5bf35b53dfa963bb7cf793e5685108260d45c5b6fc3faa74da91737ebdeab663ea443f9c22477f92b1083cc3915cacdccad1ff3bbafe1554bf806df86d4d2dd589be85598851e10d6e78395932c0b9dd4f16cce529ab137dcb4793e3bebb50b291e202e3ebce676fc42697bce31eee92530dbeaa3b2b0dab69fcd42433f2a67c24423111c0958e1934ecb27de6be11eaedcd647eaabdee6ad77462f5291921a44fe878215f090934aa75558e7b8df5a5226c4d4498fb771dcd4cf666fcf557c73bbc38d5c4f5e61deaa74f54b8ca8dff5c6ab127cd757cf75273a75ef2b12436c777d5d61374092bea7a7496f79126ae68f599ae939a4894f66d295229671a312ecc863fc2ac5bf3df1edb739ae78599fc89c6eb8f7a3f3d9b825cfc4846ae3dd0a378e78fc29cf3558a3cf70fb751)))
(br 106
(br 133
(br 114
(pk 6 16 0x8eb72f99aabb6111c01a7ca73604d9614ec6086dccb727eca449113f07e885ac32174f99c9bbbe82df)
(pk 9 36 0x6bf0e4cd6fc05cb755d78987acde94f7113cf0b4baf5b589bc9422d8a324a3d4fd86eb599589cf763bd6a8e735545b449ace34a9432a4e79109cf7db4a51d433868fc32df3df4613ae5dc12a1ebc390f03e1669e13ba2bfba6373d4261cd8ceed285d4d1ea15859bbe90cdf3b18d3b43d992a3bd7d94f84e52a16fd2948c3e795f90f868501208fd7da7e8bb9c72c76151946829de6195cab33c5f27e88a22fabd179aa33dc0ffd3afd8925b2515c8be8632f89cd5e827a4d2db645f0142b1c4e3d6f90a9aaf1dd9bbcb2a20f16cd2de595787e6f83d04efa695587f667a1a7c5b7627cfd3be8b9dd475e02ad1e46447cf2b7387e48d939fed626919fde596f85f526066658dd9bc9e1de69eac2f1351a4dd5a27949a4df0fc1eb2366799e9f172654724614f999bcb1d541e773d43734b15289f39c3cee82df8cdcc4f45dc6bc5b10cc2c33bcd1d86e14de27cce02333b8ad83340fe716d4934eea2fd07b3e3ba6a0a1aecdedf1377bcaccfaa9b2aa943f2d0cda54c4d2facd555e1b1ba52e243969bde264dd763ad83644cce7a9a4b30f27c4fb7))
(br 113
(pk 9 29 0x27df2af732b7ad8325f0bfcb7e84a168b8d6ca3c8d156922858fc0d730db0b1cdf6600dfba8aa949dfdf9d9664120abca62e82831b30d2bc4a489d90b068cd46672b1e41e32579aa3b4f8a500a4fb5b5f7348cc354692276dfbb4a2c53edfba12b567cf3c0bf553e3d61ae5054472777329712181ea7640522e9d72c25ceaf271498f207ac4fb292c896498cfb8cd5ee23ec7d4053e77ca173849489679024625185e8d13e0487862b341715103ea892705e9ba106424a64461a34790fd670b2c5ced342e9f8f22b1f8beb3ad014c7d031ca0a44490d86424ce9d28d85d54ec3251b2e58928b99d0b862e713f5aaf0defca24141f4fa2e1b7706eb5be734c52091726c3ccabc36188f489294fae7df774ce69c2e27d49df45dd089fe72693f5a3da6e2cc3cf22794f3728d244c95b96129fab4f517ce843128c2efd3b99c93014f2af4386c09e6e76fc7a8fb3bf0e3cab4ce9f165ccce7cd39aca453faa66ecf53ef3f443cf1d95b9c960277c969d915513cfa0297ccf29bb80a85527167fbc56e7df70069a1b72cfa3ad92ccffda3414d2aa113f3cfb660487905ce4992529574aceeb33ee6f1f)
(br 93
(br 91
(pk 5 14 0x280ccb6fcf71971717d66d33d41e2d13c16a6ece43)
(br 112
(pk 6 19 0x144bec2f906681149bb17512b1d94d649b9965d13c0f6720bd5de7cb4c4f5533b7e39b319dec33055d90cee3bc1977c394c76b29afd2b47eeff1)
(br 49
(pk 8 27 0x13a7c3d62ecef92b1d9dc0185af79d08f2fdc2af47cf51fbe119597e958fcfa6fc77a98be6583279b28fe989345cf93c8b5fb6d1423c82cd07eb33e862f78ce53592a38f27d17f0811e9fb30a08ca3e3d77a8d8f7626a9aec65df143640a284f27de2012cd9d4a1de03661e6fd17168be50cabacad0a771f67789f1f99e6abd86c0d87c0a0287ea63de64f5411cacbe55e69bbfc95924da383ca58721c640fcc9efe75da4d8427530ce1f45c32535d8f7887da9449a1c089e3b5907e3250d143)
(pk 8 25 0x14534f81bce4d1db38532bca7cf3476e2ef10ecfb8f43bf893ea337cee4369bbe2d7eb9eec4f9e41e1de53528b814e7671e8efbb07d910c9e285765d388a132d5d174df6989ece3bd48ec5a0f7e90f981a3bd0eaeaed86278ef320f3ec0f673bf5e5cc3d190688e206bb8b8a177035d0ac9ceb11df1fe0b21d516472d3735d8f243407547959b8917ad174ad2d29528768b9178252249be2d7393713ecdb5aa8989e1da52d59fbc52aaa1955647e2993e18bdfc42866f7c4d45def73996d3779aae2437a9df45c1e045641e6778ef6209789cec83eef7e1c8f5fb8eca107bc4c9b91aef8b4ac86773deabd7ebee3f407c44f1744d168450a56778d6d289d932b35785d772a8c4234f411b579d3e2a91af5196049bef7d))))
(br 91
(pk 6 18 0xb143b4cce23a440321d8d7740311f9633c5c099a3d5ae36e66bd913e3f26a90243cef269e51f)
(br 89
(br 56
(pk 7 22 0xfa64ef87cd7e94975b0af4cb5764db103766bf7be12f130cbd4c6b39729b83a9926e85c7a776fabc7bcef877e8f57623abd8483ef50b4249adf8215c2ec3663d41eb33c80a331d4ef2907a98df3d405b129e71df82520f39e1751d7)
(br 42
(pk 8 24 0x52ad186f53dbf71cab5761e4d822bd43fbafb4ab977249baecf63bd18e4f7717ed9268cfc883f6504313bb89ec7d9640685d320b9d0cc32d0cb96fd58b5c67511e87b7c82b2b251fb4d65497c83c0fc0ca53d45d17cde3a8765a413df2c7aeb84e1fa55471d4a54304a0947f0a6419993bda63b6fc38473b9bd86ccc307d4eddeb9698ba8530d547e0e436cd5a4d6f9877673a19d1324b041faca95fa1d8cf865a30c7e4b7e94a2d1da95307dcd3bc5d72d5a6f819aa1a77cec7d45d37c3c676fc7d4b424af9551c8bed73d6b4a6706a7fcefd09)
(pk 9 25 0x77e99bc81edf21cde473ce260f7d093332d1d6fa7d418d787db7c699ba85d2c7d6700d114a99ce1231465766ffddb5f568241e393be870231b8aef9beb2fdc7211f90a74d5e317790e35f1754657e674a9f42399c4e6e8ec3150cd07427d7afd0ec37c9ba52148fe173bedf17c77a841f9afcd789b5c9b80c520f30cfa935be3edae0186bea17e9eef529445ae3937b8ae505467704c5d21cbe670450e2fcd21dbe17dc4f6496c9a67a191e8efca87b032721c4943cb4cf9ba15f38c40f07ece0fc0657ed3379d6951c8dd0fe1ccc77ac4c4c1e13cb1f5543c6e8ea1fab5af0e6f86ed929825ce24a397383546238dd0155b087eb3cb51c6fa1dea15f2dfb5f537abd56ec56e7b33965d12607cd6703d48a343dae53568bb4485cefacd53d4a64b69a894a947398ad0a4cce093130b49ee0b11d643f3d40973eb948643c191d8064b04d75aeb3ef4542078d131faaabc31598f5766f4126e85c03026df1be1ff2c7d049be5358f7c1d9f60f5229bd46be375dfbf2b4aad42eef85a0b6b5ef42e3ac394d265d6c75b557e9a69b9ef522b1fb99877783f5f74d6f8df3b0dd1f63ea0d550957801cd615db89dc5f1e89e83645304d143)))
(pk 7 17 0x3790903c5a9bbf02644966bd510dae4f1e4e63f3be829173aaac45f6fc141bece091e4070e8d1466889b5af866f94fbc03cdd45cb62e0183da623689489a133a00d9c790565a9bbfaa28ebbb9549e3e425ce234e7aa7bb4cdf66e6729f782f87812ed545aa53203723aeaa7be6b377d))))))
(br 104
(br 113
(pk 8 32 0x112679d66545d5d4b1a4f7c7afc6bfcf179a4ad9f73796fc9bfa27ea80aa63b2c4f4052483d035a39ca357557d3edf26b49559c45d5409d6cb1739cf357506815fa3b8f0d3e29745cdf1251e6f283355798e5990f175efa2e8226fbe651eaa3d7359f7349be89541ea2533791da3cc5bab9b50d40a44de4f50da0b8b993ee5a3e198f1dd749a57d728bab4a11d9bcaeadb61f7348a3e74971adb503d9d4634d113e6faa4eb7c4ff389f8f811f9e8d04ac57cba418f34e899c1ee66915f9d9a31)
(br 85
(pk 8 28 0x4eb5316dc325f5180fb7e027b94f7383317731990deb685c4399b177cf51daea566b55be73d685f6714f8b842d42fa5d040a7c0c5afe86f51c7a7e650a531eb9b0afb7ed86af35f354b8060a1c3125c66ea41f906d589cf352ea35bf03e73d682517ff4b7567ecb773be547954399d3fae4b8de9777d5e1b4397d6507df203ead25c08653e9f86559aa4555fa1e2c484cb01f66e56e6eea0faad129e83ead7f17572ccb45c49dfb0db6c219272d577efdd0a65a6b98aa497d6c9bb7cc86585f3ce337db1b37e8ba3db4a195d5fc248371ee745eb40f56cfcdfbf78239ce97565975b1d6d449f6a190c93b362eb9a3f967b93e58dd9966f885cba4eb7a8e37fca086ea812d)
(br 103
(pk 5 18 0x45c661a6586bacd6d942df90bc783c7a040f7f789aa805ab5d64df)
(br 151
(pk 7 16 0x1df6f158ef4d1f1f396672d1dda357e33f253095fcd81ec2419a03eba8b5b68ff92c447c17ee57341eab2ba63743765d3f5926f4d9fc672d5d85b541edb8b96273d5d72c48f9a2d079fdce7cd57eb5cc32edb5dfec07b3b5)
(pk 9 28 0xcfbe484df29abd1f4abbc5d34c14d334c8fb7c11cc8369ead3d4dd0dd050cb8834deb297bbe70df9557cd38734ea9a66f9eaaa7f0c9cedf2a847e4f500e999bc79ceab0e37f7ef1323e0aba9ba47cfac5c2141f4b95f438aae59eacdca13747d4ffce553d4de4767797ec419657c261f7016256d24aaab94fc76566fa0c7ff67391e56b23eaaf99682f1377dbf5d56250eb8af833a6f1361bf61c4fb4b88a5444d0e1133754762baabe3e9b1daeedcd34b9a6aa0233518aa226ebe4a76222ed366e8f77b973447cfb4bb7c324e6bd82c83e6f94e1c76c4c439de1bd54cb0bf6afc5f6c894ba1700bbcad731f61ab4a147abc6677dbe2eaec5dbaccbf633579bcd7212b4df3aea3b1ae6e9e8df0663ef13e7439420503e6bedbdc32dcb3ed5d284869a2e95f0cff7618c4f8809bf3ea588296ee3361cfcbd31db08fa80a0faaed9bff92d2dc175cfcb3f95f00d86f921c7d1eabfa698145a16815db6c216f89cef25e6ce8f716b9cac42d4e2fdd4f3bcd5fad7479eab156a686b7a6b14bb8a8d6dabbcedfb38b105369507d9b8852e26c0bbef943eba92eef53cce7f3d477ceb966a8f0f)))))
(br 71
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 76
(pk 4 12 0x6199068bf4d5db5def59b9f7192b72d)
(br 91
(pk 8 30 0xefef844fde7d51a51c890c2fcd3be67258795180c863364053ddfb87146a58094a1e0f9df3becee84a7ed91e3ca6e77c8f43fbc86e7dde269126e2490eb2a300dde77c0b6dfb182c051f9a677bde970fc8602a529e02ed843ef731252273779ee1321ceeba8ec72a363b09f425d9e1dfb613bf37bcd6dfa437f1340687294040a3d59db6bb3bb3e5dd794b516e79bc351e4132be65942af51d76b36b69fe28bb5cac1eaa69)
(br 114
(pk 6 22 0x77d4ec4adb5f16b483790b4c2e83e33b5078d322e604f9b34d2c59634b7c9f1bc6344f55955)
(br 153
(pk 7 25 0xf253432f551a6a3a89243105d6626de6469066c88054a57a170cf247e51a9f25c0e49ea8597e6af4a9cc9dd7cf201325f947530cdd420c79e7f71aefc7d59968f577cf37e77a8d01f1ba16d74cb1d6c934287ead3f9bc9ea7d7e93ece168286477cb37f1)
(br 103
(br 116
(pk 7 27 0x17e4da7a578996c33e89ef916c2dfbce755e4ac9639de2f8bf4a8f546e7be48f01f2e934d5efae93414e6fa71b13e4b60330c647a7d16dfb361f4b6af9649ad405a469992ab54fb3e076e95170fd1eadcfefa5c5bdb1e48ad2135bdbcf592ac614aa9a65a4442352fc9a5d013eac49f6f095e635739af95880d8acfa147d5a64fb7c692d)
(pk 9 30 0x829f2b64451a9f20fc89bc4fa986d13fc51e85c0a117534fcd26d524596793cd62040f7f1fd9ecf80b51964f9ab8a9e3f339be48819b78ef36449f47810da07b7c03df463cc6a03dd064761e8623e68fc6faba5d0ce43026ff9244a6a78baa115d896c61bbc6fa17589a8c87ecfd37111cfe031f4e26721813f9bf9b954af8b66acdcdf00c7ed818cd12274a04fe69d539999d2a1b1d4cebee23f09fe3fa77cd54f45d1e4953f0f47ea31da5cd6d5ae7b62fe7811036247ebacdcdf3390837955afc3d0a0192dfa11b1742e03e051e21125056242edf2ead402473f8be34cdf6fe64bb3f6c0d488847e37d9da41ddbf6f07d521bf7344d0a47ac5a6dfaa815351a03e9a052ac5d9ed2557f37e8f73a380225b52340a8bedafb9ee349ba1beaa7f0fd9eb258ea6cb1a9745350946b380bef2d26835ad45d621fb3da4de534a11ba5a4d2d9348e4de6e216a6b38ba4d67908a60326a7cbf59))
(br 110
(br 181
(pk 7 23 0x41f3219ef9dd0aaf6256624811487744ac910fc1f17c0804f483e1a41fad82353b164b50ebf1fbf4fd9700d64c23bfec2e83d6b1efd196ef5d94f03e030066e8234067d2263be158a7907ec69269717ceea357486b9338d408ced8d4b33df1e913caba8f92d370cb532d2ed47792ff9e6f)
(pk 9 31 0x82777cb0b3ab421b351a8d7bca532c274b0f4cc52fa14ca53f47d07ccb779dc4e13d990b0b897bbaeac491fd3e9171aab691139dd5a2b444d44ea647fde4148d1827673babaf79f51f56d99743bd9e3c0857f4ace65aba8b8be856fd46ab4faf792dea18485bf57576baa8d0a9559a3d4c7e1acba9ead028ec676c8203593f6c5613b37426fdada9517584314b89d4669a3c4e85018c8d5dc852260fcd62e7a9751889b3eeb1ba1d97436862328baba274abf5ad842cbdb1dedb2bdb6c750b0a8eec61d7c8877dde0553cfa22642fd0d04233652a5f28c0867deb33c8a6db2d0f790bcb92ed5fa2d025f73754c468ec0a324f53f806b21fa1e78411699d07c5bcf2919bf506293d36351f068ca5c3f148b4ef974095f004ca5cfe7a86286cdc793f76421382d9cf553d1ecdc7937ac4afb572c53ccb376fd755cb963b4785ad43367084bef96a7a8d647e0955f3bd8d1de6a04314bed904069f0a63229889b0d3e4b6fc3f1981a83edfba50229ed496ce3efbcf793f7516e78ce030a6c808060a8f087f4afcd))
(pk 0 0 0x0))))))))))))))
(br 123
(br 113
(br 171
(pk 5 14 0xb30fc8a8f5195bf467c5914ed8464cf3d34ea8be6f4d)
(br 139
(pk 8 23 0x2b3eff8e5e9d3bde45eb8ba6fa2e30feb7e8ba2a44775ba7faf424d7e3744a89ffc147eff89c3151d86bd4f9fe028b8ae441c25f347a9d239e2473c5d27d5e8f3f69dae6fa4cc21e72cb9cf6fcdf3e9cf6227ffc83fa3febc1441cf589bcfa6fdb4285d2041ce9bd2bd87668b07cb8a133c1ea9050b731da5d7551a1d9fb073c45df92cfaaa27c625d4deef94f0476cddbf2945c1a97bd3becf2906a8d4bbfe2c3bf05154f22711befd489155f383c2720e7ab41efd93e18af4cf7eb2ac2a3a5c4fb7d99bf2f4141e71e73b9943)
(pk 9 31 0x67c775250cdf2244e157488e02d47069ed6232578fc56094f805b095a7e9551c4e098215f04722a1127c1e572e0dabc2a8b835d21fac52e4ff394e967a5e9ff0450c88e2d397cf0bb4e5393cac094f8cea77d19f3514e7099c52c22c18b552183cc32b37b088f667393558df436137bb8c48b11dccdebab4c9f7c89c360f08f663dbbaa92c761f8c9263d8f06fe60918acd462e7981cdf2e1b478c97c0573a6f37caca8cdebaac4647b2e01b69cee4b9588ed755247a6be4d7153827fa0232fc74c4f19d2cff433fcbeb32cbb922fa4b8fcf973597ea8cac24e23113c9bb5c46abae917cfa157b7bc763d259dd4e8a39b4c0545092849627c4f84a9d9ce76402af9cd66ac4f8fc378411b4c02ad4353c4f2599ba928737b6be2269573a743692d853f4e1fa2ed73ea6de86374c3d0c52ae62b4eeebe43f6ba2e9a931dc318f39876b2f90abfcaf0892849f56d74b9d1e9a1e4b8baf3a5f4c0d9192fc454ac0791fc89a1b423c47e26f121aba0fb23e7884813ff17cb)))
(br 105
(br 122
(pk 7 20 0x2a9ddfe1e968840fc42771186d6682040608cf414ab6427415145b9e8b4387bce0b4f42467bbbfcb20a06f48cf77578352e1f827ce091dc09325a0fbb0efa27a948b50e05fa7bdb2090179d3e52bd554166d17ca75bbcdef02bfcac12c20f013e65a3a60c5d661bb449fb7)
(br 112
(pk 8 23 0x38a0a2e3233e79fa09698caece7aa7a284099eb267c101051770692a70855ec202d06eec809bc4e11438ba1b45ddccf0f0250ffe39fbe7f55611911d0e1b2b69bfc7e739140564e242279dc2345dcf53815bbe97f9a60d0887e87aa0f04f9acc5f14e04de215e9fb6689a628ebb1ca2e0f0117f9bff09c4fe529d97598de9d5df4ba507f59e9a080d1c46e95146705511078b2cbbc70d9ef6e11a0ff099663a2a9d543f9ee78c20405bf6327ef337b7e7f1bd48f65c7fe6e2367a9d55df22ab608d34555b25b96ece57c1bb25cdeaf63bbea7735507f44feb201d3678f5764f18e0584afb376983d654e2737824cf7d5df4a6159a8c643f37e67e3ce550151bd53)
(pk 8 27 0xf5b7f3bd07c1331d9e9d735d9fe1a82f55df0fc3e998b80d29ddab5ce097a7fbea762c7f03cf5423b9cdfd8f6e13c2e9f467530fc368707af5fc2a50968b7827f1d9427d59155df4d0e7bf794708f760a24d8f723e85dc751e88b78b90a56ee7bc1e5a09aca2d4708ebe65f14dfe29e399c2acf3ed9864ac76057b8422b7a0937dd843ce7766e7bcfa5a0fd06c8ecbbc714e93fa738da7e9e9fb661dffbfe7b8cb4c9f0ce1682484fde7bb2edee7f0693e3fc0bf65c97b3164ce99fe2d7d084061eaecba5dde828bb2ed9ca15cc5c1ab27ba298e1fa5dfaeb1757a2327c2ab3443b9bc9f49b5d2948559ffb160fc33bf9bc8ba2d22cdffa4f98e0a298d90fbf32c5333816effc82f773dbf1)))
(br 101
(br 114
(pk 8 25 0x399bee92f447644ea363d106a0ac4899a792c7139bc753bfe4217a8a4f141bb2ef9c0f7d2c5771e58bf89f150ea3bc1b5fc12c7b73e9c61d0bff8a064161556b1ca49f51973fd1f665b9fdd28f3424ac2c5a4f94acc4259e7548251ff9124115613fe5c9658a292f44976faccabf27718861211124c1a8f155dc5784968f06ff89c61a2862c9835ce7f1d442c2c5f939dff3f09ebcc3cd8e61bb3e505858eaf733bd19fb98ea5ce4b07d9096aafe5ba0b7394a89953)
(br 92
(pk 7 36 0x1dfdf5137d88cba43f451f525806e61d83f1dfdf45df809dfbd0dfa21fc2c4145fd0edd0b9c2329d38b6a294c3c35b3bb33be430d2cb7e9b9bfa786b6a66fe8b9c24189086b658c173825141f767eec37f0317dff0fffe4d233e8fa8ef3ff4825cc0496fd5126f6e52192d1f53e15a9344fa4fb1d5e7a86dceff5d8da8f)
(br 77
(pk 8 32 0x6095d496671958accee7d5d81eaf963fe9194b6d3ea1c032dace8f046c57a14db73c670c97bf84779247b092dafe29a5d8e9fb092ffdce3bc376ee774aa62f44798e50a1b5623ab14e7fb0168f284521b4cefa7318a8a8df259792de9f8a78e63a0a921b59284cf5f93067fdaf75b1584b7328f5241fbfb1eef88fe0fd2c127763cff77379590c09e72dd4b5f84bb74d33e3c74a3d5aaf2c3c7fcff35f2ddf4b7e73fddc533bd9badcfa1b47f2c5bf3a1865495e983f7e9bc92a09dca4a526e27a890c64fe565a16f2e66e970925e890bb386d0fc4e23f3f5cb730c56277231df1ee72b53c4f020f)
(br 110
(br 103
(pk 6 17 0x19e1f9498f7e80b897935925391cde7d33c137a30cad985469dea191e4b3bdd6150886d3e93e6ff92f408dfcdb13be1f93e6f4b9dc767ed3876493bdd285c867d58d9)
(pk 9 26 0xfd85492cb0985493bfccaf89ca7672308f4de2669849363f9657b97468a7bbf34d3e58c4cf33da612021f94a18d3e5a9c64b4e59fa72f9c960d6fc7618cd012958acd14cf14246fa118f52923f7ccd08f3ccb26a84fa4db12b46258848ee18e995f19bf2f0846df92dceb174897a64dc508481b668a0634e4526fe99677df4764d522d2be3286a653c6fe3c24fa33fe0c5fae719610634e7d0dab14f8ba91436be5e26e9049f51fcb74adf95f284528f022921fe9cb019cb5334f3dfeef0a369d9c966b6cdcee1b5e91ffa6f0da47a7cfd01915cefe2699612233395f28d77a1c3637bf8ea0c5f4b13ad8cea79de8f74a658250e1b738e6133418d88419b2a46f531d5ea494e365891833874cffb2464ff7c93791de3137e8a2bc3687ff7f5308c097332a79ce9cfa972925c9bba5897ee69924a11199ddf53b9ddf7614d8565497ea1cd7ffee711a7c1b07f8e9775854a5753b984626f43d99ceff0aa5476fd5dedf89265b3e82230da6bf58b3cde5fb1df767f848939a1300b9d4a538d87e86308621d6d9ffc2a7fa5c97cc53a6e70fc77a79cf3445231fba93785477a2a6a9ea352ec209b20ad18ef529054e37cbb7))
(pk 9 33 0x39a1cba087e21d3906c4560f5e8273e8934c81e56964119259bd86af439f5cee47ed3bb86cf50321e4b53d14e9f436189df966739604afbb73975b3052ee936ba54da70a5adaecee3afe8a74ca16fdce4b1dc09cb0d5983cfd33c52a79ae5bb808349667f489aaf4cc2eed9934c3b3011f83d4c59f39dfc2a34100c9b8442a4af2c1ae93788ee6310761520bb6ae43f74bd6c4beebf44f4159abc9f59e433b809be89df27b3c9b88ca11480c419b3a29a720ba15f714e6e0d53309bc1a82e6313e8d37eb2734470d8359b4469f50b73bf762f2c826101862bb3eb39fba58a4efbf29c3c437ee00c3ceecfa237d7a0f0fd3f51acd5a0467288787efd67f4bbcbd00cd73a74ce1226a554cde151dfbf048c807cdef24de689f4cf4dbbb13be7e808eea56669a5cd14a1967d272c3c9a12379589f487443bd483d37b7453963253bba7c74d12d3f87ea98ef9a29f7c778d976cb2dc09bf7d43ab49673671deb7b119dfc26ea35fddf66e1e8aa786d1693ffe8f)))))
(br 93
(br 112
(br 166
(pk 6 13 0x2ec895b376027afda6a7565921115fca7ad12a4746dcfa2108e880948f44f56a9f994e4577c42e23126ab62eff)
(br 69
(pk 7 17 0x4946dd05170fccee2237994dfb13cceaa0f2b0c40804a6053f78ac95907c2560b0268d28d67453f4451092c31a35a6a48b8f544a4ce562783d555b14d3544fa4dae8248927008a64e83e56ca59d12d55c69c536fcfeb7e7)
(pk 9 24 0x14d2bc47245d11aaa71188122e862fe049e975b30788618d107a315ed38a48bce51cf53dcb79a51a4f57958421e51aa174a11782ec85d3a8430962b983eecce0aa8e0ba5017ed1d9f3dca3e3bf6270e5febed5b1418fc9c5cf0eba3f5d301551428ae9507ce6a253792a7a344e07c09829767aa8d74a2ea048a5d6254e050fcf49a1c84a9f9fa260f51c921f3e89ac88d1758e27514fcfa05194a97c33d1a08c9eec71e8491fa8a9d7a022773c78fddd80fe946204863fe5204b8a29057764fd844fe56af7c9d2c12be8ca89a0aea315330c9cd35e9ff3a3f2f5c56f1e74aa2189e8e212544f4c8aa202c5f591385f0f11a412787fccaf59a5d6545f2327b8befdb1c4e29a547ee6a120b39d2a9c5f5973e72f4fdd314c2fd1c5ca30f02492b23fa2849295661b33899c8a52562155597afe08b77fe7e0bbea38b4c8627534d1d47ae6b913d542151d345da2551082a9c73374e642271e872409ee69ce848fe4da2e944257e3aa9c53b70c45d11aa10a46547c6ec13f18f23c4542efece197c4cea23f15f39857202d8aaf6189df2eb0a8e6cf03)))
(br 77
(pk 8 26 0x97095d94814ce8f29b1c3f4d39a95da98fe96b23bfe946d89ccbe28dd3090be6be69b3db89652731fd6877e9bf4a444e2fc4bd528d347943c5f429f15bb4c6498ea4929dce264a1339fd1e5a37e5a7f0fad314d76a4cb09a68ef773ba0a00cbe671afac6dcdf2eecff8a6ac16feab44f27c2d0511b4c3f2b4328d5148baa2ee93e7716a7eb3024c95e4ee4fa1706acc5bbf10bfea8a184fefd447e11c79fafa0199d54ac083d3ae7)
(br 154
(pk 6 18 0x29951e2b75359a9cee02b3ac9c7983cb2095d83d4e027a27c130b2b2cdfda69d7396e31)
(br 106
(pk 9 22 0x738140567017bcaae6675745b3572597b135df842e848cfc4028ceef9a3d5e9f58e7aa8467639d8ce535cd981214e545ab2a2e7341e4db300bedb8ef5b9fffc73092989ef7809f46594a168cf32b0c9baa21fb1edcb3e734eca188d13577cce2a64d279ccba21888bec704f358eb71759ce61ba679b5e193bf9ceb1de68ed727bcb56544cb3bcfeac1e4abde7a8bb661cd9e6904cf76d3188ee62aec23c4ad5e0f738626708db317ec910464aeeccb07a8889864cb00def53815ce3ee68481ee69ab7ffa34e231293dbf53a77c11df9cc23f191976eaa048ef540a0f7eaf5d3447a4dc7388254eb204d51032abf965fb3f8cbb94a59b7bb0cf358f6632c1ec26bf59a6be86452e945e0a8eb3588b45f5b85a8bf1172a602c5f2b45d6e120fd627d5ebf40b450caa77d4e8b9422795917aa658be465dbbcaa312af39643c9aaace7eefe33d991a118ec1985dcedfbf54e0f69813f5f862ef849177738bbc5f063663bca14d59ce9f49d7f2eb5b022c68e56e8bbf6ee103af64d0a238241a0983d722f8ed46f7)
(pk 7 27 0x1bf169ad9afde4b1ca695a23e8ca3e6aec65bf0689ca6a34a5478287e658852d67015f4d3e6742bee024d7301a22300fe9fb64bd2988c3f7f1fc8f2effc0a7d7ed2a7ee6a989334e3c96ce29b202a1bf4499685adf8cb4d188c815fa7f0920bdedc0199cbda24f9de0205592378805169fc317e93e16d98f447c4ac1271f7a3c1e71bd0b57ad313d0d569d3ae7)))))
(br 110
(br 86
(pk 7 27 0x14e9a950cadf968ba884be4ee2bf188893d21704f87fd8d3fd0545f23d9726e2a9809779f6bc930fb22e7fd197382fbe875d5dd6fc34538f0848c052d2ea2a5134e5c5f3ea3cb1f78356eba8b69c42e17ca8e9551bac2ab251eabc468f1f96243259f43f0266f381b415cea53ebb34f99143667)
(br 89
(pk 8 32 0x5366e150b5a6238966413c296ac910c0b3d562a657e2382854d7972dfacc0dae03e5813c1641a78fd974d5200b05139bc76194bbdeb1258240b6f0e3ba5ebc09bd3fc15698492631062bd34c132efe410487e01bf53d0631e2c7963d61519cb4d3f8149718864f4259b85f7a962ee8b51e1fdb85497af10d4f3864e7952334c53e59b4afd7c855fe09016412d41f53cfa337d308ef505f2157bdfa01b9ddec34e39f962d53be584d37a8d33adb7e85c969a7aff91eaf9a6ef0b54b39fe169ebdcdf90cb702a9edfe995f10b5ce5ff9cb3d290fec88fff7e855ef25ab404de92dfaffb25ec5cbd0c65c04e9a151e85c1a82a79c16d3efbc4c5be9ff91c4bd77cd1)
(pk 8 28 0x23eef3639f482525cc767ee9dd2844df347551a5c23e58d39aee8fec8c4de564ce1b4394e2306aef96c719ca7915f737cb9a6cb397459dcfb86d85bf1f6cddef5111997dd3be44c4532c06092dfbbe83eb2124269856cc0134557445cebb638626e8fb108cb59a2059a72dcce6a47e338fb4ee70dabc699084a697424dccdd0272e1f9488986d0c4d09d726bdedca2098f12fa6dbaee9fd041a2494a45429cdef618545d1fd69362e30b1d04647e092d086310a8cac92c43a4a9cfa04cab9dcb45d1e7ba1c36234cf6259733d)))
(br 102
(pk 5 14 0x1fab7d751594d550f5ee72e1da65321a9c0a0f)
(br 79
(pk 6 25 0x3f68a1141e4f94d1e02a48be18b1c266e88a8a8697fd9ef7a2fbc947b962e94d8e02d967d1e88d0240991013ebba8f13e3f19646b116aad113d3a2725be4ce21)
(br 73
(pk 6 25 0x2fa2a894c45e594b3e18a5d1e51d7639ee08b6ead13dfb7a8529437898b40dd6fc8a77dea1b7c5ba2d8944ce3f3a5bb022a1fbd568add22fd5899735ce9d1152205f221)
(br 96
(pk 7 32 0x45fdd0c72774e9480b7e7bc8555cb610fdfaa347832df9aa7b9c9f0262ea7bd13cb77b81376673f8ee4504a16fd45c7a8f06862c27f55739eebb33912248150dde92d4536df5de2624ba6f9)
(br 83
(pk 6 27 0xd31fc9fb7bd0aacd5aefb5c7a83d61f91748ab505dfc2f92cc3c457bb1d2eb12edfbab5727f228489e85d1e3ddbe9a2101)
(br 92
(pk 6 29 0x7f3dc7d9bd49b71ba57c4689e2eb5d8e32eed0b8629a9dbd2907b9a3c368455963b9aec36a3c1f7ad753d34042442df8f4df51)
(pk 9 40 0x11ea6016bb086282bde580addbbac75cba5ce52434883c91d3539ee0cb4532977a5dc787f6e13f4ef95887ead77d1747aea6f996d7b314e4fdebb88a917f209e800f5dd6c2c7060bb6ae5660d21bbe5d6cd6d5a1fb4cfe2ea452c50d381fa2a8d2e7f74f744b248beb10a9652e2c52f5ce608de68509b26c737ea69f959ef188867ab36f897df518be3bd668a25bf87895538ba3c0189b223f53963ae04d70137c864f9cfb80c8ab1379fdbd0c77327c7b651eee9a74f7adfa2e044329f9adfb9a5c7adf35f9352e82fd1eb08c44f97405cb58829b9862455d5bedfdea15221bcde8a89ffd34222c5d6286120be04c8854ee9710ec5054eee9fc911f9231722fae8f1749fbd01b77c83747350922646e9deba846f2d170136feb892964bbac5d21a2e2fa7d1e27c974f7a13edf0908d165468f7e8164dba9dca06b92f91eb0b3e2f97a319563a8d342f25965ebf76e272309a975bdea17aec31dbded3613df22771bfcc8ba1812492cd886fbd26f304aba37d6e9dff4c3ee9fc21a5bf753cfec37bc031f8df7e80677611897b1ef9245a604844fa27cadcdf9d))))))))))))
(br 127
(br 113
(br 139
(pk 9 36 0x10414ef16561119a5dcc4dc9e1b45d1c48cafc36d14e99fbd1e917fa690974fb677d3e1ef383da92e350d3bd90141ec0c64635a9ea39414b8c8f4895923734173493e711eecca527c34ee74b450ca78529dc50b621ae128a1a16e2de4583d450ae29d5881fcf8c45a5cad3a4162e8860a8211812bf1add3985bc7ad43533711c91740acdd466f012bfd9128c768a3ba4e11590d8f46546e6d35b505fa4b281a5d3a3922e9a57a4fb1b6cad6225a2a147e38d122c5c971a8d44e975b54632e7df42b9d1f16120a4b5c34bb4dbf2b19844b9e65246c416e65a5428d5a1193ba17163be36d9149f5ea915d4b867d2a55ac26fcbd690483c0f86f0166913a8d56940f94f0fd4807c3d3e29748c92deb6ad6283e2c7ec10d2087ec32162c7b1e6981b6f40fd11d29f4a95de6738b1d90a3373451907f8a04f0306e3c0dc334c36d13f5bfbe7366e3d0d89d2ad3429bcee9b10b2e8b820952bdd30f14c2e633c586c7e3bf621301f4fc77c47e9bd8cd243826a04b993781a14dea201c7c46903e34f8a6e0fe74837a4d90acfb7ec68b11ca2763d1101651951599dc93887f8a37a15dd5fff0fb449661fd26ecc89479478a1d8c12e7d7)
(br 179
(pk 9 23 0xaca370327dfb47b88244fe25dd748ac55b6e67f8ee24bcc895d44718f9a088ec332498935622e6688afe66855ec19bbe82e6505663bd3104ae683d66d43f1f334f211d3b99da9c1ab29fa8d9f1aab19faf85693b32eaa4a71995b3eebe150f1a82a44b03592e7668f518c435e2854895a16523c83d5f07e5651f37b0d59c13043556e685b1acbb83121535a6b26f7377ff03dc504d26854e0d6377ca482cee56ae8e337fccc59ccf43b31bfd647e63499dfa70cc3c718b198248b6d29e14a2ac6aee116175c079d97c344c3cc81e561fb8b9a148a8b8d6dad7b309e53d99e444a559f33e4706b0c666a2f8642472851d862229e5663a6d5b68acd59658ddc320ebf562ff39b84e2b23367647e3282e8537f4a1dab22ddc3305361db9878d5069db62f8653e11975171dc77b20f7317ffc8256951b31fbc1766d103ff7a0a75d2b32250ae7290162c0476c6a727d649feb9413b8edef561b4543)
(pk 8 33 0x2e5ff5725628f11dc4faebe22334ab150a77589b3e1ce1f3ba05c9619bec33c0c628aa4c02e7e6bd24e211f9209e87ac33627c3cc2334fecc9f8e54659f752e42c12f8ad05cda6362b7e8d71dd418a5c85c2ee98654188a82a66214ee3387818d7c2eea688c315d41e3362acc8943d2442d14da08eb6522361f43b9c3f01661159f865ae9335d35649edde48b4992d1ec5197122ddc978738bfcd4cc23b3208d68bfd5d4aa6e1e619b097c2b59e1313045f3ba1c47cf80f8b45dce523bb9b5c5fff22b18d8644d95450170dbf4cf87eeeb15657241a2f88d81a6daebdc211c1eb2199ac61b4388d8b491586654ccc77510c1bc256de53d34d30f219dc3cb55d4ec219186d367b6105023e1115c924c761f702acaeb2e6115b1fd95f)))
(br 101
(br 139
(pk 9 30 0x824e4a81633a489a4f6613f3398cf5d1117705a13f5bf7d3a56613b508e130984bde734f968461332308813494790d4f446992aa0707fc0511c9d3f4d9dc64cbc35f6613b39d8765f2449863266970ce8c2701704c22719b427ca5ce43e9dda8d7d4ee74793e5080f8b467fd118212b267b7ec6624844af88e684a162a3d45ce971ca8c6586147aadaa3cc67c151eb233089f2ce7ae308e7ce3733263205a6c19db4c9fedf202c6654d7e10eda35f67c42c0c125b4cd364f9afd474909d2aa4ba4a4ce8f53b9cc502f4c72519cabf7763fd46805d93511d464e4f996c6d375f7c82cd12e19b9b5c24ad246752052c9c6344e884635f3d59f5240ac735476fc429538e564cb429d95a0b7ee61dffb0cee2578bbe12ac92542e128c248223c6bd1b2ccc3731f94a7eb221c134e9c361114bfcee1603fe6c2cfb92cd4fc76a77493eb3411d5366fce23f21b0dd256e735f814a49c4f8886c285bfe2e7dce35a71437c88d5126e7ce30a7373eead7ce3365271c51d483d2b3950ef3566a37a8a0f)
(br 179
(pk 9 28 0x5b4760d7356ad9104cd2e93780127c8b9caf8059df26902cd399dc06511e69c2243f9a7b51c7824624266c77ff1dc79823ba08d84f0d9693ec6515d4c0c893f4685adb79823e764833a7ce4102e52904b47afc150405c64466f5938cc62a74a168fd05cc6f88a30d24a825249f11bbaa732711b5d4ffc60cedbccfd55864c3b3e726dff0a59b8877a61b3c91c6fcd4ef3bb9f1293ce9d3e95a1627bf423910aee54f454671ff379471945a477824f9226acf64119ce866732dff353a520cf64e7e73644674f80b9f20a74a7967d648ad51cd561b0a9f5143f742b14ad9e49f634eaea5667b351048784faccee82693bc04ad7ea0ba4ef07aca2db422db5cdafcc6d5fe5133848312d1443f7fa0bf74a95e357c3222bbbe536b244f16aea6f0c479d32ea338c73e413b8d85a2adf)
(br 91
(pk 8 23 0x3fc7fbbf4b1a15cea720bfe68761215fe4a0466dffed9f633d5a60c4cc058539cd01711809f254d8d48d8d9f0c654231b37f13a47635118cd463c95e7dce82e6f3d58d0a2a379860694ad709da8c640d7af15250b00fe8b3c4f2c6e73a99b9058cd468528e6c156f1e4ee37e38f09573231ab78c834f508df4a5e21b4fd04b8e980615fba18154af3069586c05dd7d8ecc08f85467719378ce461f8f3c54ee703479b2432b4f9fb0764b910100c974d48ac90fc2a65a15cc42a3e3848744e2024b630d9f5d23a854ceb31e55d27d147ef9aca169a37f38d6920c5ea02a19cff4fa1f69f244315635218d89bdddf8567d6a9619fdca7e326a2a9046790f)
(pk 9 28 0x5dd9193099a8df28f730a9cc2a31e21b34b1897e29ac79f003fc47ea37ee1b011db4d9bfe8bb614da7e32a311f127e9cac4fbfd4e9b34dcecf8cd8472f974b50d9254fcd332cdc330ad19a4ac24c261e2611b27ca732bb0161534d2231134e8565f202c3618856460b9a4230538fe9371852fec34523b85c11feac9a6af9fd58d646a76eeab5dc4f88d14fd19fa7236fc4f7386d69bfddf3534b7c4486611d378e10c575112ee71ebe02ef908c6d8c8a3bd0b6f9a6cc34cdfe7fb1c7981618b3e1175f02be433c9a6c470a86c8f0dbfe37c0b88aacff530a08f2a7302c22c6a3475b7c84605cf9331bc9a6e2df875b239c5bcfecef8173e92346b18df4551de8b2d7afa3c6f9a7c5bf11d461344e2771901ad4ef84ad0b37d5f0243a94f4f08da93e73848cf113ca4ad1e692d0899b0f))))
(br 157
(pk 0 0 0x0)
(br 97
(br 122
(pk 8 33 0xb45bc53e188eacddfa7779dbfb15747ef8cd582c4f8da04788114c899c5cf6e3be5223e2b0586c469421b5fa3a80add967ef0fb983f0a86c31374b12100bfe9a02dfb9d1bc7f9bb6e1baa77a27c5d53f621b4adbd7e80a6b7cfd84b535b43f10bf405bfd28592f4afa71fdb3e090fc7aca8549c0dd0dbc442237c9040a8a11535e942e7b5f096217e88a46a612cb5be37ef43f0a85b62e62b09a21388496117eb9bfc05ad5ea169d0102447455f2f43cd44f82544f9e3b611b7e0f04b9c049ddb69)
(br 120
(pk 7 19 0x1df5e9150b27cbd738ce6e82d4793848069d443384a29fb5b53e7cb5fb2734e953b26d024fb1082d6a961692b348d3f0fc1e33342d77599267d1d8666f1093e09a2a70cc7625bba29f23686cfd888f54c3f6223399cd590d854de3db119ce618c129da94c9f97)
(pk 9 28 0x9c08acd93b111ac21b0a86221fd80ac95df9a4d32a359286c7af92ea3b068c9be8935481a7dbc4c277a906cac422a630d3cd6c49295682a66b25592b2f93d40ace08cb9468ccb12d04df23d0a86cde231d4468840a7d77ef4efabe0a335930db0c7eb2274142b39bc750af33de0fd84b564f50d856dc4d6774a3a9f5fb1093e155bf5934974d6264db15387ec2194b1399c1a02e1f0167ee8ac836a369e4babe33deb9ff94e1f83ff788dce15589feba8ed2cd6d17295ec7819531c88ee619b2ff08b1a9f805c11d8a72e59b70c4fffd89f7eccbb19aa70d88424fd8c2d7e22bfcb750fdf74a5ee4dce77dfee7971ba19d7a23ef8172c5ea77fde5b812be73938d5fea6210cfd632231994fe464fe483ff0b308b759e74537cac63df4330cbe49cad8d14f9d662b6afd8d6dc2272e04d89fb75862c2503518dd439ea41617ecf553731398d73b56711233ffa7e69c4ee66e099aa3229c79cc205c469353e3babe2742ea23f48afaba8f5cf6222a986ec8575c85b98bd16b50296dd70dace12e89966bf291381436f59864da259f61909a3c424f81fd2835775cbedba9c4be209db)))
(br 83
(pk 8 26 0x1fead45ccb29bf417daedb5d62917c89e27c7e1b786f43c4e2d0c36e46d2588137e1197b9f35b13e17e873bd3abf65f2beb1168274c972dc5af9489afd5e44e5bb49ae05c70aba8f7d35c841aedde92ffefd013dac4d13049a5d289ccb7185c6b92e5f7e834efc2a9ff602f934c0f8d6171fb4b53adc04fa752b4b442279afc4fd61dea79ffc4f7d927d756b9dc52645fec9a9ceea67ee2e6bd18ddbd1ae9bbd5b50a57da6eeac43f85be45a5030489e683bb262227885c44ea6d33d35d0b9cf8a289785dfa9a0886b349623fd9f44f51d743aefc53210452a3f01712d37af92e2a2f9349ca4915fa1fa8c4eba9dccc7adf)
(br 85
(pk 8 25 0x858cdd4cd08ca0968856e430ac2ac8643c3f35c26befc7ce17f80b44c7f92f0a087e23478856e4369b2c42997b1bc8685b7c067931d8ca587e43531093ea75969c2e259be37c9dd7d6486a707cd10c245b83c05f2ff351bb85bf11aa4884d7e85e44230121a9d9bbfcd42ad37bc0327d22b20f04fe8867d4db105ad74daf5d7c9f1080b6f09aac49a57ff47537cf2308dd36f4d46a4db8df531088d3f64f35c0963fa5ef5f97)
(pk 9 26 0x1a9496fe6845d61578980fb6c5f29c96047a6d4a63ed0afde36e35562787a599a7900a1896f7bf42ae91d56e8a2cdbb6cd75c6bf1748a1e12c797fa6ab5945d4e8f357583d896d8252edf1a9fb9a6f428cd1e11b73537c060a919d7c0b9bf4b3ff98ff35d85cc5f971091444edc6a49168d5ebf16ab559be7528421d8ac16116d87a171e8d44ab9c89bec2f94783d5d10a8d2929f1bb344b90d136a54049667c5b22f237542398883dd7c462d04487c4c211b410f7ec442eac11c23dd7530df4d21ac51eebeb235b059ba22685c7a02c2a2f88d5f15f7ed6e0f0170f6b4aebe94b727c5f2e821acae7034a9df32e6d26d7bc436f88df20d0ceba5cae8c3eed2fedaede2188e454c3b4bafd2bac2a46de8ff478be0427da9b7ff6e27a1736c9c08dbd91e9b6792296e85479184f5f6916b878d48427badb6ae95f10a5dbe15a7d7dcaf8866822fd8ba5a01b17d)))))))
(br 113
(br 139
(br 122
(pk 9 31 0x451749f508b3cfe74b89e22ba10bb55756d9f4d21b461a295aaaea7d0537907b058ee6e227cacbd56bdf0407be6f26383eccef4e234362eae39f8ceeabe59b781ce9cb826c559ac58d56888a3b733494adb3eaea9738e30c57ad34daaa900b59b192ef5295c86dc4eeaa5682058b1f78c124ac0c8b970edddce561dfe9dfbd008ae2c7766332cf3db6118767111b04274e04d3e53f329da41e458ec72561151d81b4dfa742336db993e0f73abe62b88da67d6d2907bf6c4fdbbe4f83d9e4f34cf269c098da8ecf9d09f9d6f5545da887bd25e8b1516c602605efe27773991fb627eaf465054e0aa3962de029bc94a8a458760d05355539cb912a38c4055ea5e89a604a769b3f885cf7f89a83cd249489b4da52b1d80fa759baf4ee4529dd2635bd173ea0b3f4ce935c52f41e97dbad1d2c232a70203e2b19efaf4456f023476337af689661e34c09140b2747a61971cb4c9d77378c53ffe27cabce1bc3173f486ed92cfbc0355063fb4e4b45cd424e6d8d5eb30f1cddf59a71b03c370a13f5e6f42aa95f7e813194e479e15b474c368bac53d436cf637ea8d77ffca20f3f6f6dadf)
(br 164
(pk 9 38 0x16c3b692c1aa3815d2cfb557a3d9bc8a8c4f7bccf33f469cd23dfea14bddb2f4918b7a9c62e33d9c0acfbbe8557810da0133dd34e5d1bf82cf9d244af848051ede014151a3cdf8c6f7745f89102c46cdb187ecf3d5170f23d9e8252b263e362519a8cb09367a6f014f81202fd630e4069cf531c3893db31974ad65be27c3485dfd51c079a9cfa6aad27ccfe102c122c85827622ee4d8975fa8e112b3d00937fe9a54e111cc108eb2c2db199bd3e07c9d34e0f79007c311e89fa601fa4d119619cc0386e7dc66738533e76392171d64673d045cf09bc4de18edbf5cb4cde678ff805b0c2ebfd5912017494e94f648ec02e8e7338e183d72713b1ee2caebc853303547016bce6ad0abab3e9b631d9c9492eb178e39817747657ec6de126df86ccbd2caea525ddff1961d119f08dea113d9e5e8da7a8cf66c7029ad7ebcdb7f974567a45c7a9f0729dcd85160708a8c478799e5d03b0cd80fbf7e825176dac8910883f1e7)
(br 101
(pk 8 25 0x290075c76ff088eb6a7b128d16d2351ed40407c672323f5ca111e054ea4d889369f2423f1ecd46e6b6ac8c8798e45aa00be395ffe870c4ee0a1186344c7bd038cd9f2c903507fc46509a6a7069ac787e18a8ce6d7eaf0d73e7b0fd360a1ae7c1e18a8c0ed73429b088cdcd0f5449b5ec4e72a0388d3248d902c9161e123cecad05bf00d5404ee52ff225873ed76188b6d738c4c3f851ddae05893016775d7e019ea57d54a13e9a1073fc0fcc1f83fff0f1b025fe52455392c8fe2e710ed5ce82b3aea357a74e753bfcb36bd88c879ae0fb4da0fc0bf46bf691636d3b83fff67025af54871f7fd625232b21274e4635c73d7fc5460b8c23c0b9153b7efd617fbc94281dd2a4da09b1c4f51aaf55cf)
(pk 8 26 0x3b6f4286d1fe765d1bc094558d5be7768e42ec4bae37385d73ac4cb3c2e8ceb40e03b3be92cde43694a5cb3e0d9d0cec4020a2779a2922a10ee97798cf3c628895f8fb9f5252afd8cc9e71284ad477392786045bd86334f9ccb9fda8e57e0989d8633a259937fec30f2cd0587ae3fd59fe3fdb20849726a4b73b8a8dae096791718d33168ffacb3db6057bc1e6be30489dce67098cd24944f27d543107b3cff2e99e3cbab1aa34290b4e239b6ac223d36c7e6145578fa3ef104a154f8663619d0df7a07792851bffc910cd16cccf5619b4247b7cbd1b6333f89d8cf8f28ffe08e9a45554601564db791edf047f5139c6e48f3b38f399c7))))
(br 171
(pk 9 28 0xa6ff3def7c996d94b5ca3970ab127cb5d9f7535f9d4eaf0cc76ff61936ac0132c3429bdf364a7ef1bf4a4d39361535e2199f6293371e417068f2f24d43f099fb1e581e246fb1a8198c06ea13dfb5257a4d91c33c0c02d095fa3d86f26e4973beaa3c8268f61823409bc463ca9e6f99332a9ded81f6d329b3daaa7efddfac55c96da9cc30888d3f628fb07036b4df4ba8dae395cd9116640285dd2dfa2bf5541e4dbab4db6a723da936deae866df5e84d103c3334d467625e483d1676aa4330e3fd451011bea3cd99579a8342e8550aaf1dcb947175581e6755fd40147d17f8fc8fa34176451e52b2072b6d83f3c8f7d01c1e676f271e70090297e38c04e7abdfa1f95a9d55fe0f13d62e7453be8f73bf59e0f3c94f3a7a4d2f83a156528e50a1530ecd17e89a0ccdb261b5a2527677cf4bd6fb9c0f7d5786db61be64d47a1b5185f21914ee9c61856cb6c37d2ba9455f1e2b11cfa3d47b9db6af0a86d875cb2675786e2c971a677228f22f1115c404a364ab2b937c3f47b9cf54ee32b57ab2618ef8a8d228f44f0cc78053b7926f51c8ad72fff97e11c3b25d56147256451e4cc36afb3)
(br 179
(br 122
(pk 9 25 0x333fec41e4aaeaada242cd967cc03ef1e99e3d03bfddc58bba8b7c552b4bb4434319a4bb66d42e92a131af31ef117c58e31e98ebc366a8b1a97f04e656c0d64a6db6f7aaa9d44622171962466a598788bcdb67615d11e9cfde694da7504e665b651055d52a3f1a5ce216053aae8638db61fa88cf7f975141e26d1b26f0cc3a7c1f9665fb98cc318b9cc77d5813bb4d751d9a754494936a738b0d2acc6d5ccc646ee97e2b3d1af11ac100b16643d0739a75163f1abbaaab937d64c6647a1fb8a6c5fe706273abef57c510f60fbcfd017700d99ce0a378c4a74e9d9cd447e69815cea218a9f89462e1ff308ac466b250eaf4a86d5d7498ca26788be4ac133ddcde188bf1da29040a4d02d12c43c5f9a59f1637839161dada1f8cd16134e846d26357c8b636f39ace68d23129cbe8b81daf4a1bf448a8b94abab16788b66ff05d18a7c916a734d5880b518b39990285695a22fcd6cb6c6f935a83d641a0717d6233ce25405d98222b983d663f1dd45ccf50e4f)
(br 101
(pk 9 35 0x16611be71cd588c98d660d4fc3f1902c0de25981731caa6d0473775e491ac95834c2d36a3b5d4f6f24121facac5848c09e35a6d7ca3e6812e96f22be9b4f248ee4a33cd8552b4402cb1a35d066f902d7248969ba6d11d5e690fba55cde4a6c0efa0ecac1561c4e341389be9b32ae9440b3e4addc4aab27abd0f9f1f24dcf867ff8c7702c8f52e4a03ec0d361987288cd650a1fa6c4f29f24a4b4abc0ecf05288a3ae0925b3c05cea77e84440c3eef2505662799d7255e55cfbfdbe9b2240a7187b24696139bba080fb8a6c05dafc02e55b257a864232866f5f01562096b9cd878440dd7d36e2823611d36870cf17e9dd5ede10bebf5cb9c15367a949bd64a58eb8accca13bf44d70ef1b7c7eb9f3d54466ba9be9ba349b9d1f5aead858ef1e04ebcd7b2598ec3cd76361991bcee4f732fc564daf08f9ac96788a6fbd4a205c44c89220784dafc6bfe35d7289bdcea72855d4e826cf7fa0848de2a13d5f5432533e2ae69aa26bf57718de5fe0a31)
(pk 9 21 0xff15b5115cc349337c6f9e43c9938ace1c4511f3967ae02e798623abcac1a95016e67300ab3995caa1cde9d32144ca2a742537dd2fd3428586364a31c16a2b2899ba8ac6fbe4d5628f48dc83536e20719e763e726d140583cc77571068098d59c4c84708e8aba8ec1a8f119bf447900f45a219c60d2b357f86274d9a479812635d55b8a3c1bf215f32858ba49554ada6f91e5364fc39993666ff67c9b0917d06bd4575155446283891e4eeb21b438cf5f9a39ab3d01ea3681acb134e4521f1f435ae3186ff92cc6e701f8e14d4239103ac939ecc18a25590b2cf7d46c49ff4f7bc12d728869fed45f4945ce24acec73a38b98d45aeff32678ba6a073c9ce5cab618aecc79062766266332589a91479a22b35f1f4ae6c9b1e7e4e764b25685624f535748acf23ecd99c23c69d73bda51f7e4e689a486e6e10eef3512daacc7641e599b1dde6133f6e6cf03bafdc822f56de147aea823f)))
(br 195
(br 67
(pk 8 27 0x7743f19a81b142bcf9a818cc4f0a907c93eaa9738dfbb14ac6228188d69209f53f19a9e6f4f98ae24b8c52c82a3098f6979b17336c81271a3cf8bf0d83119958bf597714f2e0a0e50aa36359aa9be312cdbd6436099dc8af2479062c6962fcec4f8839fe2b29f8bf7ee566f904ac13fec53b826aa7a39914d4adb14ee7a1f6452fc9b8ce6043b0d00cb8cc02d59679cb2e27b0aae52e56db1f9cc5fd99cee61fa5c76428da1ca162b6d72b3639d36d8cee314306253bfcd373a8f3c76694d6d8e49a83cd0f2e09831b3062de1b29c4f33b6c790d828d5f4974b26bbaa8bf8f)
(pk 8 25 0x28d8b7f8be7f9fbce44a1c1e2fa44775dd143f9a115dcdefd34a7c8f26bba5b6c188285993f3a7718be89f0162d56c8961ef4545cde79e009cea18be3111a4b75f5252acfac8cc5fa8e9c02c5f2cb78389d18854e704fab26f03cb8059e88b8bf7711c563bc10eccd36e223c59179f0a8349a774207054e5615068c4e76494935e6bdf8c18b6ea7c77690620a246a9d9366e8c7318d1c7b1a9cd998d645fa8eb9681bf50685477e6961f8499035919a8e0d0ff0c2375cd534df22cdfe64da339f74839f18854e6d2008c4cccdd1f36414f97271e6db294189da14e66657e348aa6f4c6a3f14efb7a7359f395831390f52e42462bd08905a1605038e50e857ecbe74d9971a72e15088353f012b0a5cfb89a4ac7e27b9ceebd11a45553d0bf1b67))
(br 151
(pk 7 33 0x39cdb92e4a503592bafa149f97792052c9116067ce7c9651cec8b7c8ab14099b17d3f4a935f23e76cadce8e0fb889cd8aa3b3fc922f3f31ca934be5c9de109e56c37c8549f10375f67c3ee42c8e055d4968517d36c54fd2a058568b1177550c3977cf159b3e8f17ca067779266ce391ea8cde43)
(br 203
(pk 9 34 0x25e0b4c96cddc52ac52b777988aee498b4a4b9d85a532257c9c2194161588ec59a1f71c97922fa7e44ac91da5d81b3d5d1af9a55f99e68bcd11d946cb80baba69a397bd7c28fcd8aba80bdc943ac9792c6c0e920b2f72a198ba202e509a52eb25d7fe449825b736cf8774dfa3ccee3bc3a7ec3629f581b3e6142a8e8b6245773f23179d98bef25d7ccc828b17df37752e85bd8982c40d8180f64a7e09b4b269257e4dcf857f20d1daf5722f83dcccca4bc9ebe2212b44c68b61baf99fc81d9e9b0514616c252d735f8146be63f967ce676ebe42dd4543607f44737b8b198b93cf094711cbac918b846c44d5606cfb197e22fe51ea711d7a208296487446be9b624935d4471d8a15d44102fe402fc94d8d7d9e3b8b3c902eebec2bd9502426df97fae5166f912cf60687478be02ee2c4aea9fb0d66d30111c76f24332a3caf5d7ccc02c6c3dd95250ab34fd04953b606224cd64b3e4a80fe14b97e1198ccc231b1c947aeaf9590162b6219144ed724fc556666114dac9413ba1c36b2560174b9266ab2536c2c51d6cff568704ac844727c96f)
(pk 7 23 0x1dd09bdd59574fa45e3cd818445d5695724c4d0aa324d9fc623c112fc566ea41f9398cdb6aad373af48ac3e641e19e678cfa3d88acc0b1153e27e92054ccadfaa921f73d00b9b0fb846cae87dca06b14780b5d52e3d591927d3673952fc2fd3585369f8509959b8aba7d3d654125f)))))))
(br 105
(br 139
(br 118
(pk 8 36 0x14f4b9a8100d389c038e6f277dbc09be805b681627ff532c51d64e124d9f11c05a7ec55d586851c9bc0a5d463b59197fa9c86e41f447adb96f7630a8e3d6fcd20f53ade8bf517412cf6709f04ffa8d8e03367e89fb704f48bb4fd696e05e70cf993854476c75ba6c0ff0b1c7a24b3632566d3ea1742b3985a84204094f8d69e5dc1f31d36a4b466ec745c0adc4e016f1ccfad702e94ce4473cb86fc859c7e321773cefb3e44b23693e3d546536e7ed845ab705084efa3c43b2edcdfb0d9cd9d44056eac651777)
(br 96
(pk 0 0 0x0)
(br 112
(pk 9 30 0x33d90ef12616f1f6efa8d9e4555114aa21e6a06cf8358ecf5b8153482d7501627193798e75b024dc63799b00a09e8a4cd63bbf7a4da731dcc7a0167bbe236183cef3ff37590ff09ec765cdebe8e6ad4e6f7ea7b2f6ca8c5031fb3d8e67c05b1cde672f44674d33c0bbb3fdbf092bca75038b738720131805f6695fe1844096700bbc9a8a5292f754fcc3464b9e8678be6698cf04d3973b309059c3f45993f48a343cc22676150827375bccf844d4729f8eda6cf417f8ca5c9b092e9fa7ebf6470ddcfa928c1632d5f8fa0a7ec3833c2ce29c61923333948fcd3294520940e8ca5b7005bc7d33b9807fdef11b1a6645593de3fa3c4539bd491ca8e114b834ec05a16fd92f0445bd8f7bf1c9feac93739158bcc7397c31abfc6ccfbfd8dfb735c9390b2c9095ed2ae2645343cd81a6c75625720d62b3e27638fcb9158d2e183fc739c9c5c983cc2b02df86cc37a8e560f2922ef74c727b30a2ccccdf0c7fe9cb96e8b5283ef4607dee4ad80b1395bd46119cdf38efffe33fd1411618224eaf1f87db7cf22cc3c74ba8c4e566413f0d052e7d2b67a7fa2c367ab3d44b76f0347e0f57aaf33a56799e2219f37ecaf7dbb7f)
(pk 8 34 0x5673bffa14ebf6f163e9ba6b6028ddc73f6b4cb11867b7d31f6172dcfb1af4a02a84671b4974f947523ffbe6a7d2e85dcf1e8cbc633ddbde21546c3291f8fb458e55ae619b54df398d14c6fd8ba898663c6af4662cc368349635b9bc4757b0c7a7d1be1d47066ee3d37e37fc6ddff6263fd5a0cfdce51d85d7d553f71739176f64af39c1bb638627447a6774a09ff649fc02f57bd549bce5de347f8b325d8d257ddaafec7aa4aea33639f4328563c5c7db33bea2f33639d9a3137fdc56e74c592645e6d752cea955fc667deb8b304c3360d7393542aa498f576c35d4670b1a87a9cd737e0f45ffc422e8095a9cd2aa6abd09))))
(br 157
(br 171
(pk 7 20 0x2cd9db2b657eee98dec866111078fdadf8ae46664c32398674e2de0d1cae454c7474eb1536b24511d84deaaa4835fad1abc4ded89eac238e464eebfd5824b933989bf7715244737d7bf8790fd5f34e2a3d7)
(br 91
(pk 8 23 0x977effc5a7bedb5af83f0aa907f18030573459bf5542c0aee3bb0a5cf75cd248b9dff445ff75cd735c5a933a74d46773de0ba51048cce0f454d2c8a11504b9b6cf71d58a323339fee4425d0f0aa8c9dec67eb1bba4535d29fb04434507b5c44598236c553e2d3c8bd1758c54fafdcfdf5c8c1644cdfe79cc4497cf83f196728c654a9f8ce43db3996454ee3937845b6c6bf466a482534ce9fb5147098cbdc51ebb3e153dc8e36e44f20570ab4aa4c13c4c47296bc674ff1)
(pk 9 23 0x209b772910f427d582bb904f20f39a0bfb5c4f9c4a4a7d0c45ec9e4c6add96da9211732b6cfe982a720d2e7f76290514db9f92ede417f33c437f6dab02b0564421ee788ea49f48a9fb1472e66f9d0de87dfa5a3e90479b2ff42dcd8ae29f989bba1b5dcbb5e633f58c917d1eb09230547c4e28aa707ed2199dd32ef834d43f1e9730472a37f25c6657e0d1ca7e7132a308d8257a81f5f0835e15911ea9caf3356828afe27f0880b75f1f55f97384b375518acca9c6736016bd3e01633ea8cd29d7fed8afe25a56b9d72cf8afebdfe57bf89f67d96451a997ae2878964640b949822be44143d3351bb972e65d05b5aaf6ce317539c6e5d22394926dde8c1a169b6ee7d5c99217175dd67cb9fa9d42e9f29c7a7fab06a5c3f6342ed2051f4e3fa6aa707abd3a2d7f95bf9fa050a93e2d539fed3163fa6c5acf0fd15548b71297f996758feae17079152e3ec5c45b23d4343fbbb551c85c7d7f1f87ac224ccaca16c534ba54619dc8d67e1fe98d5c42af7913ab38b26bc5fe936a9cd2ad1982645244cfaf738099e8a35e2ee3c83cc10527cb25d7743c8fc6bc8cdcd)))
(br 169
(br 171
(pk 8 22 0xa25928091a16a8e7922a2a719808b4ac1e791dfa2a1289cf9e368ba3ce79aaf4bdfd5360f01739facb0425d2d050b55f079ebe1e45b9e4fa2a77ea45fe7a9f47244e1b58c5abeee71c71949deebe9b48bfc42279f4f50dbdfdb1c42a1b5b6279ee5092264d0e89ebd7d2e57818a24d8116edb9c5d3e89e3f48ed3749ec729f834d50a978bbfd548ace0f2e25e81fe34dd92baf89fd1336cb4e0b778434f42b03ef8fb98cc72ec6ab5554e56219742421639d2758182536154beb9c4cf675ea74aae72bc3f24d939d15a9367c651cb41f90e8b5ce72b3c862644ba0d1da9ca1097f)
(pk 9 31 0x1d6054885956333db17be3927d0b34a753f67855ee3df89d63f28a4c04f5bf8347596b3d3a2e8558db74933bd4e85d22e6761d893152b27d360d973de7ba298f5c9b388b7be7f67d3a1b00b110ef3b3f7d19efe022d1d53f557fa9c2a12e60f13d7d54e0285834472b67d7598704eeb32253a28fea11f76c4b89f0a494764506a7eb277698b42ec1052fb4157e428ef14eb3ba08cc36ac2e92fb6369042b3a4deb85d33e4d969db9c2eb18fc3be94f6b20d0d45a76738a8cdd69742ab05d858204c0d27e285a61e798987eb2e958a56dce8e77d043f6db4dde4fa9707fce175ea177a5014e86c6d4302a972e87ea4a8e3fcdb5db61b442b22180b51d3e77733e8778a48b3b4986b688ed76db9cf69fac89e3330dfff7af31813ec92ee7cd08a11b318c70ae73567a18f20a7390cc4dec435695a08af9c546619eee2b1ff383f2b853ef5985c59c07e27d929d2b4a9f343ce234d2ebe218ce14431b2459d40cc67d1983ef3e30134a818a06ee9b41343d28175f4794e8570b4c36cb07965a1688e6d0b9c0b27))
(br 181
(br 91
(pk 9 35 0x1b6185f4eeb2029d544d96378a844d7e7ab3e4403ae51ebc790f25d55185978c09b6c05c566b27d16a0959dd0acb006f7a2b0d8a6967fec65bd4226297c2f9746faf0cc7fb2dc43eeaabdfdb1422afc62e6758ac287c2fd250c2f8fd50355349f4effb35f140cde413513498ebe68fe4ea6a1937f644c2c9fda6def59464d0274717cd0dc8b5d657c3964a667f2b610fb95eee967dc26de2ebf6fa21f444c5af5132cad0f648611951b1a3b57a9f73a95a8ea0604e8b3cd095f8d7c0b822af15374df82a5784dbc22a2a48ff224bfe8b4499a1738e59e56c5195256546c92cebbaca3845964d5ffb59256d767a1cf502e73ed87dc9a5f279842f85f198d7c91fde98b5bf34cfdc8bf9afe8eaad721de268577405d2e1fa74f5169fd5e11c627b3850302605dbcaf7a8ec3690ab242a09b564a3a9ddd6c9a9251790fbfeccecf7258b30dc47551b0317c2256e71a1851ba9a671b)
(pk 9 25 0x6583f9a970a82b05ce33a2ab41226849f43eb3fbd4fe2292d02252bde4e15432b4572eb9350aaa8b526d1f60fd0dfc9a4d2709ec8575c1765c7d8b505a2f21383ee56ce1b61f2bf7d34205c1989d6657ecf4b9bc2a75c2138272e80a6aea8665885d629f7b2709065c2a130597dbd01738bd7d1da8ee76a911ac2e42e3f14a457387e7bc8d1f5fc058d7a538edb7926e78559c3f91b5e2d268ff8674a2f20990c47fb1ec2711669655f85526d1ef452ea19fb174cc092281f09f5c3b93a2cea59af51602d7970249dc65a06c9f0886612eed922272f84ec6977f245663302c659eee87ea39d4912faca09668a57e2e86c59d1f09aeee00bd7590fc5d17c9c5a3bedb1b3b484f37b184fc457f346d0ee635262fa5e6854fe2d3c9345a2e862d922fac970a45e50ba14b249ca49a764f59dd109997afe612d670ba793035c933b2657e09ac9278543ffecb256464ad0a4eb90a8163ac4d91c2a33f7c4f6113f8b46bae2f8559e8e15eb92248fec0a0f9afd297a85db3489e7ed47151e65c6241a8b87e4e2316b19fd649961551c42bd4337d1))
(br 195
(pk 5 10 0x76956d7f3b81fdb71c5643b904dfe67cd3dd0b)
(br 103
(pk 9 27 0xc728f7db14c78527c919a19ff78ceb2066ddc9b79f0849e593ba47971affb7b3be2fa143f4108a18ce8559220649adcc79a7b51a6c11fdc3bb96298a75c0cff7b9fb561473a9ee7d10a6889ddc64d27ac945f3acac67c3775c572a73dc4f09e05c9f1e4869bfb0ba1314ffe53d95987e7efdd36d0c7d8cef7b5c3cc9b6c056ec50897c7d6bcd0bae971e3e10440b0c90f9fc86eeae44d32aaa3b263562d6d8b2860585a76b2479271b6ce85592b1572434d89e02cc6564d63b2b249c32f70ba05d6eeeff3562940c3afc3f1c9afc2ac0fac77ff6229b0ec864fa2e9a32de5929759e27a8c673e86bfbc63ba64ef8ff6c724dab0a84501c79f8e02cdb26fad7242a02cfdb78e54657ecfebe35e687632578c2bc386c0c56059bc79271fb6736c9ddcdb16ddb672189d545a453ff5c79858764291d3f759dcbe00ba8f84a3d1ac953627baf83bdb6f017931a46763379dec94778583f2710d370304e86adaf7533)
(pk 7 17 0x49968effe86016736f1c1aa32b4b8664402d64b8d10c7e3dc5404dab251384546a7aea3f25c64059260d08e8aa30c9d83f08baeeb9e61088edd6870980412150250ffcefc4db21c2ccf19df41e6a33de86d168af99edc65c9b4ff3ecfd90aa98ee2aa7eedc42864baeaa38587fdba184bf89a522142cd3fe453fc757773aea15d7)))))))
(br 103
(br 139
(br 120
(br 171
(pk 5 17 0xcfae45fa1482ccba5fa17f490c9e809a4da866a87b2e0eef66ca31f81fcdb189eac8ab3)
(pk 9 34 0xef7e8f42e9fbdea4a9ee96b98da9a10799a098c254e4ba7cd78b8770b085cca5d5e52c9f62ff9efaa1596a5554bf518859751fe92eb2323f0192d2b1c99a59de8ba14d5ae0f5797bd4eaa3ad93efa37d1c824132fd04cad494fcee049a8f9c6df90b2a64ac7266350fc13cccf812def7cb8961c97edf93e090f398cd1cb6b7e4e349bf23049ad59a3d0ae5cdeb9629dc7acf89c4f55188ff0f3482fef43159a7e3974a96f79fe0313ed4f793f4e17e1889f85d8ae9432cf1e4d0c424ff8b8c52fea85f937fd05d2a8e74b4b154f7bd57f418be8acf74cefa0bdec68bba5143b8077a2d45cb3fadf9fb8c2db3ee16ff865feb29a3942acd2c6f4f89f16a085a4fa71374ade856367b370ead7f7dce90b424a54d25a28e94521424ad2d3e52c8366188ea97b68ee7bc5fbfc6354c334ffc96ad591cb15556d0f4303c5a9542a8ed325c43359e414f8870b85a3d59bde111f85b8c978b8bd973d9a69f1bbfe6793c21d726b510da6a3628b5bf5ca9e125e83bbd51cadfbfe85aea2bb2b31eddc3153dd2390cdca7e6a4d1fa5937b61dcb6a8962d6bbfd54424fbe8dfa1907de4b07a7ea33387e8b5d))
(br 118
(pk 8 22 0x854e2c90bc901677d0d4756619145d1e5b8865b5410bff09ff472f4f564ee642d51c7e10d186f21806217fde8c91bda4fa0234d1c69b7970dd2f59f30968058c42d052fbfc9089f3c4b93ee95aa8e4373eea78c92f5dfcf55168316bf2175e17a73bc0345c66917499d1eaa1fa5c2d02b277c5bfe42f4a27da83dae692797a33e14565ad77922251ccca4a8e4608beac166713a6cdf8ea7ba527ef4029685b85a4033bc468b8ffc3ae0f4fd228f10eaa8d6485971dee974c8f538068bbfd54a796b5008fc6f53f1c8d)
(br 114
(pk 8 27 0x224d2587a65470cd899359cfe2f4dd85dc7fce9535a8671ccb38b1a6ac732f182d17e4558996de03ee958e4f11947b246a32c74d8b0868cc69533847563aeafd42dfba92a390b86390cbb89d46e261098e89c2ac166854757966e271cf49a896fe188c39f066ae15491d4310162bc766e391593c58ee9163338afbe8a3b8ef1651f0c1f91feb11131ba18b889cfb34ce8b97b227f3579202c33beddf268969b85a49564c249b1e5ee3822331661a3cd86956e6c315bba0844a519d14d09174619a3d9)
(br 96
(pk 5 16 0x66b90889ff7678f56ec737a15cd6656278feaaeeff)
(br 112
(br 177
(pk 5 19 0x3a88de8bf0c442a380fac16aafd89ccb51914f913cd13c46296dc43614bd9)
(br 51
(pk 6 21 0x2f7e62c44d4689e63d928dfd94693b983f011d95f826c7ae8dd3e805a6af5a9f2312f5554fc619e688d13cfaf243c350db2404e3a397ae958e2e45b1846de918f9c7feb7)
(br 33
(pk 7 21 0x41f959628e44af138bda929f917c32f43d8acf81673c0c09e38469727f6226671ba7d9b53c236f472333db1586e2a3229cfbd44c1e3754f9a281ab4a3a90918fd8266752505369502d8e4535f88def8f46710ff99f4725d7258a9b5e92a3961f967c751e8c44d1c5373564cfb6a3f4c9a1a678b3e8bf45c1eff27)
(pk 9 31 0xcf10ac90f73c8d389bd6d4f4dac90d4fa6fd1a8fc67e9d9f7a4b92402dad846d744591d6823d30fdbc805a5c5fb3ecf7b117dfa345c9761b7e7d6787b372280791dea2e45c66988e8eff1a6ff5390c8aae9f73c49544cde5174aa7137ada6d7a97079a9addb80804fd8cef421de88b9ea3410ca879f730e984e42dfb32c4ebafe5467cf97b0671332656612b4151a3d60b13cab3f28992e7222e060277a65e399b97a04cb713513b3c64a9eab7510dfed3679d84e310276e0ce8d67b92846cb6383bf2402afe4e7dcef8ff37256c9468cb0d54de70312dd23244f016a34d9ef4fd5501438b1162788e0233a645b519bfd6f4e01218655b3769862a75bd1c02bd7d2f4bdc72110c4eb2c2ff0fd9bae49f54919966f79833d92cf4b7ab4da32f9f751cb38197bfe6a19c673374bdcf984625f8cdd9c052fc6eadc31197fb3c9272da2fdc95e48cf5d016fd847792a30ebf016e7dd1e670937aa89cac580527cf99f473ecdcd))))
(pk 8 34 0x10ac2f5fb3e1b5f2ad4e260942ef5b01f7bc0a670c421a700d8c18a7c46bf58e6f008d227bf44693e77942c68a22b2c423bc0a03e3688b6d04adc856b68600a053e2fdcd1eaf89f0c51ea74283405a5cfa4b5744e27918ff7a3099ea16345598ed54e85754b9f4654e618badd7b343f35015bf588ec495680a1759ba5961163a694af1366eb285dbf1d6c4935fba54d82453cd3fbc4d5d2856ee91d6ccbd33a52349f229f408f7d2cce4db13be04de789df7cb526e326de98d5f0fd1f160f))))))
(br 171
(br 118
(pk 8 31 0x1ae1b59eee87ea77faabaf8f2d317463bd670250c57dee633b319198ddd6f3491ebf5714dae5dd37da68ba3c86ff53aa87e3cb3c8d31b427fb78d4e9429bc0bd298dafcc6afbfccf432f59dd7cbd2341633ebaf7dfb7f8f2cf0ba461ee7a32a32bfae593a6ebeafc3381f24d71e92e568f1d89dd7de4926fdaa8f2c303ccb3eda67e6d726f3a8d711e337be87a4f12ed51751b4d4e3cb3c64565d19cecc75a19dc8ced7e77dbe1e9bea781614bd6f33e4f7f908433b5c9263933e8cac3b6788dae2780a1554c837ccc2e3ed72ba8ecf73574b4c241fd3cb4a4a8f6e5e9de04e3774930aac9a8ef3c87ea798fa533e1e16ff8b2af5ca71683c2a2eb1bfe145e996fc20ba85a4bade489e5f)
(br 116
(pk 7 21 0x1fa17cafcbf61d248de49f517347526c02e479e196f8352162a8c4e157e97faf6451c0666119e9359e6595b192a788e593d458ce440be3ee67f9202f647a85138559f088ea33508af262d0129355668f)
(br 133
(pk 8 33 0x15a6a2a563d628ca6a6f5c0aebc1f1cbf57ee2280dfa45855d245c8992b735ffcff05538ffd77f31884677f837f7c44dd73ec2dacfae33bfabf268d43f9123085358cb411c8e7803228b778bd912f8226674d7f8e42aefa9c4f0fe44fe4dc5878eb331e3ba2d56ff1ea9d753bc561e8637e8a7f4799c5f42806fdd755bbfc5b5437cdbde3d4282635baa3c5f6f9724fdd63d61bf517229758a9c0de29b3396d2187bfcf79eda936ddfa98445329751b8eb839bd69adccb774466a9713b14be32452668bec6156fd9)
(br 110
(pk 7 28 0x12c2365d66f13aea390aac5e4a2dfa3a88a7a02856259330d98ecef433191cd4ce8f1362de4b4ccb5380f9f4ce8f1d517174b22199353bc9a123a8551f7a63ba8338d755be799e233d31abe2f4c97cdf220c9fb97327f266b26fd70c9011e90cde6a7798f5c3fff)
(pk 9 27 0xe6f6458619c13226fb189d0a640ed866990df33a65b451fce10ce1ab1a1c4806dc72850277d9ef2d07e6fdfb80bfc1e9737c4e853286c9984c3234729e9b0fc9fe11391cc62a63488098c244f69a9c0ab721dd4cc1be662bfba91719ee1564c9627866472f48d5d0569617bd024dd3364d5d35f92c4f21033bd9a1513c3c4bb70cfc91753362593617d0ad8cccd5661bae31ab19baf99ef41a7d25eb98e44c7fea71df04dee7aa8d7565a37c565a76631f8dfd3159de85068ec654eaab10fd9e46025be2343245faa9d9e4342aaa3c5a5eb7cbd0913c91d32f7afbc90fc3cbd4282450b269b5e9be02ff3bc3f436ba29e86bd25473def5726844bc8b5d4e333d08df24a4be9bc56329719cf42e4ca2b09d922a4df533c0ae13337ae7a50f63d678c1ede8af3ec6b35c9bc5f618cdbe75b0d6f753a97a3f7c6861f88e27adc2dcf2abe9abfdae1ca9ec342bfc5a7d17c4f42eaa09677f0ce8f775626ab79a2b1869ec31caea9764cdea4c8b1ac4416c2b7295a99854333a9fc5a0f08ac2ac09dd4fe2bc330f12ebe6f593ae04b12df8b17241ab6bf47b4967942b71d45b4c9aa8d72391d8bd0d3d911175cd7ba935be2fd9)))))
(br 179
(br 87
(pk 9 26 0x8c8a3781158489eff4a99c6268bd7067f25a19e2c129b3b15878ee87ccf228c4649f7ebb9f51eff7bc9f525a6a7190b4dd1a514450f06354325e953c121f917756f88a2449e956374a9c3145c5a467782491190f431d2c891cad6b8ac5f27d0e541e8b6b8e44729386673170bf4957799fd68a6854e196f9f23ee5c950a8d75b2594ab3c50a28a1332c91de49967d114bab1338d75c3127f8834e1b25091482cd088b56eeb090fa6cd5dc3ee32ccc5252acf91d1a858ec77188c3648e2f8eeb2188ce7a3cfa3df653e61c49e437c0f827b08af0301a44139e17d0c8bd722c3c098ccc4c058791f8cb48dc97483c3c969dd18824a378b5cdf079e9486a8989746bc953a451e6b167925f1748c7148e79ba1bf16af972581b399efa22e8ad774996226beecdc311680a44af99f1f3)
(br 97
(pk 8 20 0x6da1a16b251e07fb7cc3688eb21a1c52be675d54625f5bf5be1921810b4242e812afc891aa8c958762a853984d6457e44bab79a48a23c586a52a8c0ab3168f7eb088f6248bfb888b2d158abfd658444d5d1be8a2be075c11b6daf67dd64ad179524d737c246fa2ac564aca3fe416b8bf50c04979e37cd7355c8edd6aa725592325d5bccedf478162c7a37ddde625e1215fdc5b622a18073fa5)
(pk 9 30 0x17537c19b7dfe1fa2f9ac8461e8c8ec3177c2fc7aa4b3c8a460597381f36f8eee6793fb8a4442958fdc435d7c45b7dfee206bfc1f223cd90a86fabf36116ca3d17ae246c989835dd3fb8bfdae9b3391c67bee37d222b3c81e6f9a40a677afce607e2d366a2bd7e9421a4558ebf24691603c34af83428a47c5f92e20165a467febafb99c8d67c43ebe0bf2359e4733fa5b248b0919e33aab3cd4aadf53d7dd1e5a47eb91a42a7c47998becfbacf216d9227c63b659b10df1881f22592648b690bf7f711e469193f65fa189fdb10ec9ddbc912c93eacf0bdeaa1180691624120f6d86286226672588a01db55592ad4f823a2bf88acb1964295f0a88c5fb3e5669f4bd6b1259e4a34adef8d0f333a3c5f678aec825b6df0bf21bf756815d20265a9e61db10c24fe3c99cb407f5b6c2b2fdbede5d)))
(br 211
(br 177
(pk 8 34 0x11639569de1ddea8cbf22b7cf67d47a5c5f0882416acc8b86b925aea2fa3c63620c5fcafdd619975c4472de4445dd49656c3d71e42b61a1d90b9c762d316bf4056e49b0d3f539655886121892e1e35ec9e5238424c9288c8ad7b11ca8dd6a75b8f2ee3fb0991a469fded8789db80dae0911b14ac910f61926b9168477ec662a0ddc257ed43cb8b0c5a8b48b5d4fb88cbf37d8f996eff4f88d)
(br 181
(pk 7 17 0x5badddbd35fa591f16ce51edc02edd22db0fc2a6f99a2c5a3ce9866bd693afc90ce6f2499afcafaa80b168562d26d17ec92c945a5c5f7f8baeb37d0b8540588dcf11493697c66c0cdf5c9348540588d45a186f266976121a9f74a26098dd7eccf2145be9c4ffd70ce9711826f5be338a86fb3c2e4367e3)
(pk 9 24 0x33f62213488e57c1a07c896e6f974235ef1084f23483f5c176f4b7cfdb1581637c1ed7079212303d5f3dcfadb34b2cb77f9be0f4f81abd089af64ae4963f2950a80b1ed90126a8f35dbecf03c8ec5d63749f3dcaf80e31aeb7759ee9ba38a3b72eab4059be7728f19845443f935cf4216d9e4b41dfa4908058dfcf88650b16c911be495a347b8e30866c17f8c1315087af8c364f362eb8b11a010bdcb76d62aad234c893e02491ef8845a7b9f48ef46a2dddea7c8a3cdb47b7d54fa6bf27f3e07bf85a238b245faaaadb69be212f65d0b9f49f23478085b167f234356f885fe4d412b10abde5a8b3d7f227fc6014b523fe29e96018b5b8681893e32c6c3089ed164759016d98e9e0947f1244df4506716189f5fb2e6fe34fcc746109df8867363f72f22079abf8fdb501812fdc5c3ef7ffc7f2b1945dff818facb0268e354b846f7d2ccf85473661f5fd170b25c7a771937e3f5d9c1119c5dc2255fb11b24bdb9269b51a8e5f)))
(br 169
(pk 0 0 0x0)
(br 203
(br 83
(pk 9 28 0x2968552abaa6c31731180f8ffc6cdcadf2f788c9f3bef4692142e1693d62068845aaad534db0917e828b3fc951d91d4f634fd8a61c36d80fb6b0d7d4f6c0d8a236dab2f5f2666115046d5fe9bcc23ba88b87ea7cd078be5ecd99910c30bcd1d8cb9aa8b4122fa28c935e6b716b0914ef74ac0c462112562695d44f30b1b16188d29f25cd2a397e0c66cff74937865419c589e2a11667197a8b16e1016b259327c8a1559fceb830374b8d9a7f7f9a6447331b59a2b4ddf7ae2f9cc05c50ba9d553f1db4e14f92b352d05557356d592f1329b57da0a2f223beaf5c5f3239969ff7a9b0c56ed3017b6ee3a66a2c8a12e69aeac8b6a2f8343f35d40cd20f4b8c2e77a217e9a4bf53bfe4453916687fc44b4588edd5417d4f0a87f7bb76482192f7199f11ed7c4fc689f03e8f5534e2e2f81f92fcca38c71a2beb17cebcf9fb8489e1904fc97b8d179a45a6a9edb55478bf632d3e70334da4b68bf42dfa9f916eee34b9cd40cc5c4b3eb30fc5f3310b997cb26ff2b45398a845eb09f165265c9a3f538afeea4d2fd545ecdc615348ec5fb2df)
(pk 9 26 0x6785fab3aec87dcc2772b5574b490b4eb617e05c02fe4812fe4d8bf0f09bbd725eb079a5fecf912c9670a6d64bc93b8881221775fe01b5cee23218c417ebd0175574b646fa386285678cc5a113c8de4deea3d554fbbc9169aa2c05c34b7abe1f4d2dea0637bba4200c43fe108fc65a8e45c8c5a45cf3a518f3326c2005d26de099bcf31bd7a12026df649fd9264c77d7d3621c1618663ee188869f678a842e6d70caf77e6a917faa9fe04887083cd44f67af4f76908556ea6b9bddc695e9bdbc97b5d25c63b60be04b5cee56c6a15d2aa0f17d4717ecb13e6a2db6e72a3145fb26de3fe5f5d2a6bbb987e43f05f8dfb9c6a751e0935f237dddd7d47a4897d77f18726278c46479308df0952e646922f1eb9166fd258aff01017337e9de50a9d55a6b701218df09212093ccf629e4c65f8df218786fe1a14041ec53f9dc623ddd4953b29f70176f0aab006ff014592c7907b3ddd0fc76152387eeb8879ed35b8094f3709aede1f9af753a5773199351e788795eaab3cfa02c1a453dccb4da2d3423458f26fbaf805d1c3f5d53f1dadd7a1961d728e5f4d8c78489ca8b956de378ad9b1))
(pk 8 25 0x91b609678f2c9837090e8e11cc97291091a76d9e67d1f09dd8597dc5485dd409fd0b40fd76f27f303677926794f095527c792e82d64cba8a9515e424dedfb263c92b759a66428ef22336b967d64a558aa311b27490d4ede499d3f3d8457204e5c9135d9ca7ede135e2c439a4d844e4db4d3388e6111c352407b6e8f2a31013c26f4a9a546019422308efe488a8f2c990c6608666a18bb81757a7722b788d9e6682957b8472fc6073615592b932c467b9bc5fd9)))))))
(br 114
(br 91
(br 151
(pk 6 19 0xc9abd2efd826f24669a77588d7caf08b14c271832a578ab9d1ea3448f573ba5b242325cbfc0c4bbd562960a9152e4b1afe7ca355fdc156f39d1e626ff1e53e2252e6f7f)
(br 235
(pk 8 21 0x3ddea3bb7905d89faf11bfe2ab8c9312f9c835e73e3946c74133abdce3c57f18711e8782b115318658e498f3c65cb27723f1bfc96c720b6a589df665199f82b3611b054fd719158ec2e724e44619cf84067ee6566ba99befc8fe2357739d9d223390efa8f55ff7f146dd9227d74a157ab9cfd8bf9732d0b14ea91ffbb1c8a870faf57f14ece6cfd41104d8639bb439fd0aa48aebc36588ca993666713ee39ff6619d0ffa8d7c47cc7a867c222875788f929658ee7c6618cabff721)
(pk 8 25 0x19ffd0e7257aa9b1abaa5d4661b2b10452f491e26871d69f7320ca9fecc7392db66cf25e27d614f255547a6dd7c5441af7eeeb0aa26d0ee756f045fd96623c957551abc13115fc36217131884a6ff5786ff5392e4f9815e4a02651bf53ab26b3e7e2663a48e4bcebcf70bf1b3ad37e4875ebe578454c73cd9bf1c3adfee4c1630b79fdd7d490db8acac49f4b10ede11e3334d11e17f36c675f26ff75d1dec42fd8c2affe24de39d2a2f899969b76554129940c7a88b9c6622493737ed5893af0cdfca3228a8ee9b9f07faf7a9af9933afd9873f5e24dbfd658d351b26e3c4562937fa834e304a6ba9276627caa8ae70da3c2aba89fc33f1596785641a9fa58334498ff62b7359bb26e1cc79f322aa7d1e51f13facff795)))
(br 83
(pk 9 25 0xca089147992958a6a69b11e3c8a4b7312e4569b4ad15fea452fbc24b4bff9fe36d229918335d4fb22537eec76a245ade84797f361e0cbe431616912d37fe826a56bd2d0bfe205c0c7fcd562f96386ecc3b9c940b374382564972215f317ed25890aa493e776fc469942d3f4bc79f23122db414dfffdf2b2c29b75f0a7cc6c69911ea313997efdd5ec720a2e4c5f602fafbe584669704867cc547f59b7e6341f7ff37eb4ad508d7f045273332b4aac545b6b54c4137dd0be4623fadaee5895b04bd335973293bbe4ad5e91c99c5049316ba535738ffc301724dd6af7f1872a02dcd5f93066e266a531ae4d1eee3ba7136fd423a1738c7f506282b3fdc4dc9f2856209739d09fd14e26a8f14ffc3a9997b6612775478aac9be5b7e71f195d23c62410c77e327497e563bda6d23ffc18b5f8319738f393ebd047c99f231298c98db6e31be8b343fd18f508b1e6c21eb73578662ab251913fe3ff12b609cf2247a0b995af55eb26348522a139c622549b49d1a0bf6c2e63f8a9ce22915961abc02090a83c9682afa50a60905dda8e71e5673a8d3e2fca4664b970cc95530894218abc77636ab229863464563cdbb)
(br 75
(pk 8 23 0x27d8c51e30cd5b0dfd3f1928d8e854fc648e7ed76fdd420a94615334d4dbe4c9e1a14ba86a7ec3c5656682075bb56b2ee7ec4727adff454d9fc5afdca55d07809a5047db33f76a413f88aee692942ea84f751fd2c5d99cd1de3e5477016367ecfd9c65d467a9df192e032ace81b81844e3327ec3616e30f20d90ea713bbf7227192c8400cebfe9a6319055589d469b331e4fec960f5d6163a10da8c23b0f1d5afdcee831e5f85d7f537a5c95c33f733c6779661e238128a22bb986fe3fa58c4274d9fd045a9aaa9d13d1caac98f092ac76620d68d91f8e7eeadc323d2cad04ab1dc7fa32ac159a28d49602e707aaa3d8ebb108885f8ef1e17f750bf2135419f89541fd4ac4eba8441127657191ed6c1263c217ec266c0c42648f26cbf6953)
(pk 8 22 0x13ecd555ab89afb97a271882546966ba35fc78d25a4f8f93357cb252fc278263e2c985fe3a6c37ed2ee2fc36e92dbcd8d7531990caa89e23749687745cfb1cc374c8922459520a6df31e1920c7f10c8ef37464ab0b3f66a60c5ccaf3e505fe312d36f4a4f08cea4d13ff70629617eaf84ec22a5d71c56b7d642a457c9ed8e97410c71877afc984e13ff89642c6206498564e13e7c130c47562fc88a36007fff98358a9fe13e71ce627089ea522fcc92b4617e9559248b1c73e488b9f3db0cd95e0cf92c6ee1b4db1eca9ce8725564161599553088a1c70c436a5cf7bb))))
(br 116
(pk 9 32 0x34a6a08544e35aa91478a4e75b669666f75be52ec213d7879639339c847f2b59a5d85c4ee751886f13a452ee2eb57a09dc39c6c8d534fee21b4fda855a5592abc6c9a6f592bac369903f5916acc9fcc47a691eff627d7ea44d7e150daaf57c8f3fe38adcd66ece29a852b2ee0a549f0d4bf7738e12c99149d466b339d8f5435f6933c9c278c429c757918b463cdb1105ac7828310069a4daea1d4b3688d4f77c769566e7752c71935f9bcd6d490c63c1673d486283e6b6a70da0311b369967d279355846361186c1417f9eb3ce4d5089aa42ff89248f0bfe226bd6d49f5468569c961fa9210e17e817a4953d4369763bc4c9b854dea7d891efe5245f935dc6659bb4d85f9241bb320b1dd5b9c47b265fc38a4d90d828e69a6494680d36e72b58acd9fc2199ddfc3b5795a4462d401a1cadcdfb9f52680a7aaed488d667f451671efdc6457ce71e4b63a1465fd7652b21e5891ee68763b15a855fbac9f43f0629a8f5273a79fdcf549fb7)
(br 112
(br 87
(br 152
(pk 7 16 0xe75e18a083f2be4e0d06205831ebec6a6caf1b378cf9f0cd5e6f2fcc23b19a6ccfbfcb69db0939ed4f09eea138c427390bf0c44719cb9fe188e4ac7625f0d8a3b4aa0f30d00b63313224627cebd4df209b275367c7)
(br 166
(pk 7 18 0x3397ea446a734be5fead08c6274a18b50634f20f5f6339c761b199abe565364e13abe595d8cd7547a9dfa996c6a6c46c6f9438284f54189cd65361b389db3e57dfee72b951ac7db90e23029bd7602c66673f65f99)
(pk 9 29 0x9751aed4cde6930cbf5b90e641cd6b7e3d8a79ea586568e73733d9c748c9a54776b7029aff99e3f0ef53d68107e74a0403fe47bbcac86e84a7a79141880a9ab04bfd4f593ac8e7ec263975f04b869b216224624e299930c656e57c14c38721da450e3255fe7b67d3632c29fbc951ab2502bac4f2fca34b9ec89744c3eef2472a4a7eeb4ddd96ef73798636062f510ae495f4d9bc3687016f91388d744310ec989b0cb39b9abfcad833a6a7a79dc1326bb146a65fadcd2665b9cd77fa51aa3188955dbe57aa30da2431c245025f21f94a9f8cc6af8c986d0e6fb75b55e6bf60657faf98c9cbb0dbe4058cdbf0c57a8763053a52f6ef1c950c5775a1499621a34a7b3985ea3e6c1749024620fd1453e8d2309ea260259f192a33f4680bcf11abd37fb08414238ec95c6a0b99a1870ccde4238f23f4c62d688fcce7091934e9c0f87db4c9337e82c1fa2aec271898645e62983389831016f922b1ccf93e06698774e0d5d58ac3738c897d21248c3f14f23a9105a9218b0a1f7fd2a9f1)))
(br 102
(pk 8 27 0x16e2fcf5fe7bfb44fbef9228fed2a7b39df33ecf3a6151f30bf1a26cf5e4640d1af7c24efa9e050491477057a3e976ce15970bf77ec9df1b1edfa9248f344c19e1b71a26312292cb7cf1904a242997ebeae0b0c5fa6953d9b8cc135a2558e12cb0157a29ceb88afdbe3015c6afbd6c36de39996b9ef8c9bc65e33bd5a685dcef99f2b48a0a330a50d670ec6d4cd7e3f6e424a3512bd12477d9da4bb97379960207c17e5bbbf7c7782ead0fcef995c967af4f5348ee3329d78dfcd2f0e0159c31209c5a8154d6433b57723dde3a564654edc3be7d646c24b78666b8c8733d3c8765a9)
(br 177
(pk 5 12 0x1071b0fc95e4bafb1c667eab33f9cddc7205d653618db8bf0bf27)
(br 84
(pk 9 28 0x3a55ac35337efe8f159c8a453dfe7048a6c77e90d84fe46b27394d3c57aec9eee1086cbb1dede70ccb4ab08eccf2fc1a41cff153555e9049269862121af93ce30e025ade6d3a718e406f11ca3eb4e25dbf9771e02cd2c6698c46608f4c05ac93efcb2a7a7821e2ad6fd7aa789fce0fd04ac4f53d66c0c083173a1d8ddcbb303c217ec53b5d52a73bb91e31632eccc52dfab1dc772763835cec36610aec3123208369fdf0515dc0cdf96602cb967735d6344f5e9f4027523051300fafc7b1f70858ccc5373872cf36872fe3bc463795d80b3300a9063fa8477b3bf7a1f9ebc4c644981a9ee55d771766660675b3ecd984eebb73a794f3f8e536bb596108d774bb3e7427ebc4a7d779c1397eb252057e906923ba59c5678e3f9db08017f2a51d89c6251aef87dc9e0908402d4d2adf91c02c777242fc6c52fd71f4ace0a88911ce904ebd4f4da1e09c43b8364189df369c71c9743b9e3c3b59b99fb04310d0ac86c3598206f13b9764f199a708f515fa6ee568f7f1dca73e57b094c67c71bb7)
(pk 8 22 0x2b47866461fd5824ee432289efd4eaa86b6e27fb759639c514bd2344e3f5fd1e4f14d6e425d95b3d78274e8c69c0fd4e0aa34e2fe7a97fa64db8acc3433d1b9f10559fa67772181fa8d716749b55a53544c8210a9acc76a33f946151894e7797e51b7a0a1df9dea19be8ceb3138bf4494ee7b7112b22763a8c51b389c623be94b787af11e5fb3ba6e26416339dbf412e755016cc75f5db999db91f4e82563d514dfce966bb4117e861a79282c2a363aebf04c223a9426857a02be8fb6e9b32f3fdf0d32348346a1d7a4b74b3946a6e66595d29ce80a1893aa263391ea64e8c45fbd4016729d9b1c3bd0ba9d7abab9b39048c67a79a12255a65a1f8818b3a1c46a9e420c73e4bba477f1599dd8e3256b27d22ba52cf9c458739ff59f02dba9)))))
(br 120
(pk 7 22 0x3bd76b3625dd78ac621f8251442aa192d1f53e8a21557e80a9e0f5e9a8132d4d57e3062b13184812213bf4abb825d93e2d9b125412b348312fecc188425a0f3bdce7a86c469abb57a6c6d064b436abd055f1351799654e4dc63a95f10bbe03e697f864b409e708ff4facec7)
(br 90
(pk 0 0 0x0)
(br 151
(pk 8 33 0x4bbf4ff10a9eb135f92d9fbe7cb55793be490aba515e4f92cd5bfefbf5ea23c8d355084e86353380dfc211b57a63564855dd5e9fffbcc837629cd1ffdf51aed842acfb72dd48efbb9fd3f51a099d14e226a5dcc8bc56e67c7b084346f913c5dc7d89629671ad1ed4a757aa6152b33b5b10c4102a5546275bb9f14e94a999ece69de95d39bc4d699bd2e3938f343108559e23a7ea333a3f9ca741f77c8cff71119c6c52f8c9b5433d9dce0190dfba542ab75df161139fede01f9ac637a7d551e234fcac24052d)
(br 157
(pk 7 26 0x1bd5fcedf64e71f8cdcd8a5be1632096f848cb2c3049dee724d4e6f455e8686da6f5095efe5bce8a61a3fab39bfc9e3532cad6d73bb9c71c3258e5a2e4f15ba758e650c1558c786d1063cd4835ece7fa0d54d)
(br 133
(pk 8 24 0xce1ad9966efdf6792af527cedfa0d19deffdd29ff0a37d387296699ec7b831e10b1f9ead53b7e4b069973966fd58904ee85191bc07c760567bbffe5b8369cc92153e020d9a79e277a8af6a1b42b98cadc07a50379d0d3f19e24a0c7bf54eee8af21530a8066f58b9e8c6764c36854125ffa5bf0127c9605c6355b808058ccb9d490e1b73bf4a5cd5ec68f31b3de8299d8a4cb9c1507dccb45eb3b1d621537b1cb86791a29ceabc3629abc7377d4d2ab777598cdd734ff6f71638ff537300d3a58f3bf96ec7730d9deaf1fa18a1c66745)
(br 124
(pk 8 32 0x670293e9574a3fd4f0529f1ee609738efa730fa52591f6d0cdf2e64267d6dfd3f614e947e3318d49fb17aa987d6afd5399f1c21588173cfa774dba43f51a998ced819da549b5d28ee755258e508cc2abab99ea1baf229c5bcff10942e66735bd15f1b41b278432555e9b0888e1fb0b1c96ef8d8b1211af95e579dbd4369d7c5482ef084d6713774ef86b1ffc02ef134a854cb7ed8f9fc4661a8176f1ea7d67d4f74aa71f7f43692dce6b623c76e7fd533e74d22d)
(pk 9 41 0x3be00c1533e8c23b0ef4c64cb75a92af9ac60a3f66b9c0f8cf535235fd9295775bf208127c95fd125f2854d884f53baa11fb9b9ee624ebcef81f0174d8d29c0514b38cc35d54841676b363284d0b1ae6d357cc3ce539eaf9736fd8da6652e11530a89b2a57cef610a81a0a91abd9f6a8c1629211f5bd8edf894a048152ad273104cf775766ba4cfb37ca987e153e93c3bf35cea774ab5bf29531d4fa055bce86d04587116550b4e89ebee0ee557516e7a980b88453111d436813fd9f4c76e77d6ed4a50a9a4df620eea6f90492fdf1695f0fe684e099c54c75735785719fa50b5268da357d1c655e26c2c64f935adb96ea51ddf2c2326f0fcfaef8149e59b499839d55df9aa6328abee7d34aeacdc426a57c36de8775984de68ab182692170e975510599530a8fde2fa09378e3bf139bf7eb3753c62082909a86d2cc09e26a6f39c11bd5f27ce6cfe310db9045332e65bfe61036e3190fcef3567f1c7))))))))))))))))),
(br 115
(br 156
(br 167
(pk 7 24 0x1a87a5afd9a41e0ab10432db516c592b0e03e2d0e8bac7f4c7671085b3564f25cc7a2d9a5148732c8b6e3b99c8cb9203e874171ea2e2322f3e0f9106291bcc57e51aa1f61d257551a0511bba9fca26cfabc7a5baeeb707a150b2ab1d665a4dd463b84a452942bb5cb0456c3779872e7ed907)
(br 171
(pk 7 21 0x45c5e6b448ab14d85e65c5afb83c917d0b6dca2a3536919a75fec21ed05a168862c5eb15b9166e740f7ecd51ee5592a8caeaf59207d53d4a45e6f9445e537ed46cf9bf16ed2d98601a0b80b83e8b3e52af115dc5a133d5fb339f57dc9610c5bb73c2f735d446b922b6c65aab99683dce534b9de2c9e447441e669baed07)
(br 187
(pk 9 27 0x154b3fd8384cb70600da4e50f5b9ccb4b929ba2b11eb5d258079d8b109513cf1de3996e0ca51e2d5749647bd5164de7ac4d22103e1ebcc8a8b725ad1cc5b2253f4ef92cb2e4ba2609abd5d1d5fb4df59d1316de48eaef2bee9b4e8e4bf74fce5567bed01e8d67d2a216742d7b30f98aa72794e54b5784feb1d42157ac59f274b45b34b3c267a1e839ea7257255d45a559e9b3d826b761aeacfbf66d9959416175a8d353e3083a54fddea5367b3eaea6d46fdf5f28c7a977392e1e5bf2a54426fa6b3cc34d4519f172229c7dd8c39715d8bd62b5f7644709fb2af01b3e00c8b3cc1550fdbbf34bac4c915eb3cd2e862cddc8609bd966ea331dd2e7b593d10cf63d851ed22018b1eaac792fd7dfb98a8209a6abafdae4addd68b5d67e26d6f7d47b9d7301f37458cc098797b8f0135d63cf60717535361290cef9f8ef91429987)
(br 71
(pk 6 23 0x3a4d1082366e0c4609b489e6b92b75b6b253623e65b228b40a4fb0f81621c3b035567ff67316ac874ee0e4d57e01ff6753d45d5dbb5463d)
(br 203
(pk 8 35 0x5707cd6269489aaab3c964528b2d1675b7914596421196a8d2c94fb0f91275b0ac916f035b8ea1f7ad64dc90e4f5f1af82d95fc90457d59b3cd4963c927cc0b21689165a6727d46cd8cd9f1e4f5849f32dbaf95adc9faf26dcd5e734195816a359f2a590eb6c1f64a22fad548a679decb0cad9fbb39abca5fbb6c3abb2b9ecad05d7d64ee3327ce5eb0700073d1798f20f169a1eb02c05dc95d29a4a6aa35f3aedcd446815062116c7255e57d4681c9f1f45b27e6c66cfcd10b45592a3485b0dde27814a61d5d467a2cee46c19d764ae3327d64aebe0160cb9dc934a0ba14663929b9a0d42d172a73af87)
(pk 8 27 0x9b17285bb94c476128d2139655725e4b0d751d4ce729b77afa3c26568f16ddab252b3f2beb22c9572899e4f44c09dc930e099dfbbac226059ea8ebd5d5b81312e8b53228b42347bd604f940b7681d456e2bc2607b2560b1175ece109e4afa3e659614bcd09b339d7ce49e91a95744d46e65f71091522a25f7cf354a865ca82b939cd99f1627d9ce70eb32340b01ae52259f4157ba2667f250f60b3941c9531464794129eb26e1e69cc2632c428b7281edccc3d05db279a1ca6aea893c5b8db13cee673df38f2235041c426fab5343d4548ae57561a3ebd2e32a3bb))))))
(br 116
(br 105
(pk 8 26 0x3d175dd667d118f49a3bfbcb603fae7dcf7047f79ba2be2be793d64bf9e233e94a27b6a8cc0f0a7eb920565804ea612264d0f26d3e4d8d79a8dfb8f6742f4e9d63ab9cdeaf776d917a3bb2687aef8e17d66d0376bf7733bb1f9401598bb941e4fbc4cd6dce6353bdfacdda65700604d2052be3be6e693e23113a206f4ca4b3cf2d458a4f7e78b41ad33bc07c1b02570a5dc9366d08d3497a6c3a4dc01d9b4d8a02529ded41ee722d6ec303e6d3e3b8ef02b74e745fbd5144237713c50d52b944778132c7d45b6a174899f799ef0be11aeea166e5701c71f52fca43abe9d309dcd6d04f522989bbaefd98ef1602cd83dce017de5f6461d4388994bba9b739de3b8cba39ecdc1e3eb3cd41e05278d62c3d9dad91)
(br 96
(pk 6 18 0xc93ba6e6da1eb4f602564ecd36cec33ef12609bf5a9a4551a9dabcf6a9119625735625a744a3fddc5760f)
(br 106
(pk 8 25 0x77bdfcd3f411dd99cfa79ebb3f6c92d3a55a28b1be9f33fbe55b139bbc963b28fbf0bb55afd1d79e2ddf74e8ebb29b1ba9fdb96ef533ebdceaa59c39653e2880d463ef4cc7fde68b73d53f2fbd13bca2df27e6a2ca50689fad72ab10f346cad55730eecc3c17d3ebb73118ea1b1f6dcad0f45a90a309e1dceb317f9abcf713cac27d921ff73c23f792cf50d83c879b33da53a8b5591)
(br 90
(pk 4 7 0x37c7ab5fb89e325285)
(br 186
(pk 7 28 0x13e4ba6cf58fc44e575190e646b6db8b80accee9f8034fdc50e23ad2b1de3a0ee10063f9c5f703355e403473ce65b33ca4afa756e7716c0a4ffe99efd62a7ed316c46df03d52a39e1d3b0d86f95e4073c4a7422d80b626b62793e3ea8f6999ea6a89f736295b4dca7b1ee1ce7c4de1b8b)
(br 206
(pk 8 33 0x25c8f4dc0ab31767c5f12566bbe2732112ca40659d33b4415b5845fe2fd59ba54bf35db523c74ac53ce426f32c034392d1efdc238956282e59dc9162fddaf898ad042543db4d3fd1a8065092d2a877ed7926f3e858d65ce6521a76d1a39b54ba8cde4f23eec65828a53f1604246bbe2b34781006cf6f9cd0e7690ce852d46faf06aed86051951b483a5b08d739a1bca3d164f94252b511d0b06a5da612e446bfa4fd97ee32f886bd281a267875ca024b73bdec232a36395a16b2290d624aebb41f125174db7)
(br 101
(pk 8 23 0x411545e52d55e3256ee82eb920d1dc64debbe237e1bf726ecb123bcaf1d55479c79c1dd3006bb029df8928457c6ccb7ee0d211489efa8f5b5863ea84ef90874ee77e8b50fa05d9fce1ae7a580369fe843da9d1289c7db987542b6f1be630d1e124afc4eefdd65aa89438e57d18523656eb314a61c0a3327c4ec277937c5a60d06f1d0b7eea31961e7c018c3126eede5095b57bf75db15a93edf)
(pk 9 26 0x7bc1ddaf7c1407da6e626d2a5f26c9bdb590d1cea8f712479d42fa7c9fbbe552f89eeb2b7eddc13bf6eb4df302d1c577acad8647e1b179876ee56f5399995f3f34efbb097827e641b685f773be4f4fd87d7e068ef564da13f3f9e105fbc7e7d19fbb6c846ade019d0093a45ebaee01d3616183bbd50e3359baeaf347ab49f08f65fbcd2be34c053475891795ca57928b9bec319f35a602aa57068be9b378ded42337ca52df30091c77a8c11c8f31913d90465991245de6bcd42fde8844d9efdd86873bb6c3657d3afd1193f62514d2cd1a7a844dbd3a7d23cb614bef91007a6519b2c978efca35fdc3780c08beaf0d85ba3755cedbc72ba9a658dd27c644f5195c7717d8e9bcf7eeb22158db85c97713f36e68b884375d2be1ad76dc831ee563ab562b2a4e61f40d3d21006dbe6bee7b9d64f51a63b2c916119b689c759e89c2ee388d3b8e4abab731df48c2313ca96d6ddd976c7cf8659ea476627f2a5f31db6efb4d04ae019055ed43d973997e3c3aa6cee9f0499395cfdcbbac8ba45a6fda3891659d64f53cd3f0afcebc9f39a3d23360bed4a5fa031eb6f0f9ee70df1))))))))
(br 166
(br 106
(pk 9 26 0x137be3b3f49aaef6d512587ef1929468377d63aef51355e133dcf163980ea669c38933644a2fd6cd74dc5673e151ada5a1b1eb68b24ae758a1c9b892c32546eaa1711a0fba16fae1baa01cfc00e7895a6b11d485cedae8b3d4375a04b86ed3131eaddaee69fb7f649a4de76f89aabc164d9f641f3bf5713f6b59e9f80c8949ef769571b172bc6fb9733deb973562d39e13de3659a304bc4729f965ecab6e45d545a55d30dab4a53f4dc42e868b6f8b1abae0ed3faa1b5b89cf6e2b12942f6c114c9a19e6b7973aaabbb14922b252cf9ae22d8099fce3df9ed73def56727e9a9f0be75c8c3917b739cb401825fd8ec87cf711b1c5f37a7ebb1226f4b17da64fb0c5e2d9ef65ca41f27b6964e7918b10e56f5515899d170115838ae453f16d53226a7e277286cacd6c3b00cd6c1c1b27cb6a9870bab4dfb3)
(br 101
(br 92
(pk 7 22 0xed9b1fa5e57aebce1dcac710aec4b6f21ecc5b398ec061ac3924570ad4fa3edd2a550a2790c95051a96c6a490950b29bf46cb342adcf741bf4034e8390e82a43d542c347b3dcc2535b1240506415285c89cd725ca1bb56e8f291d31a3e9695f9c2266f15b9cab75b1cbad8e9d0393e4b01cf5531beeb87290e60eb85a04d3f8715b02d8e6f90c5b73809ee0199)
(pk 9 28 0x1392c4236275931a969d2bbac9f14eed0e1b44fb5d7052d4256399c65640baec0608496e56a7b93fa641b68d5cd64650b9e738e88f1b5d93ea359050a5afe90aed3b0cb7c8f027e836ebab03850b9c50e116d9f2be249a46558d52c6b9ec31a86cce2db3d4604de2b2bbcf0667d109cadc119f8a3cb2af25b1ad75234272edd1d1377367a3ca4de07014cc3c890eaf0d84e87d0b351c9252d0276a206c282e4b7e8ed250958d515b4050a6f86b1e9dcf81c5a49d98025a4890e3e84ebdccad412d34b51ae350b20d915b3efd58d5b6ea16b92b3e929df04d8e9f8ec5a4fa0bacbf40788cf8bc5ad5769f874a55942f9d6e00d05d2996214ea0c87c9badd755158a0bb3e3d45b74a358726efde2ad0edbee720d97ea916b621cb5753234cecae1435870d88536b202321d73b79666961b9c5a01adc650b5d5646a2d00cf5ad0743))
(br 112
(pk 5 20 0x1a8746e86d679a44faafd6baba2480e9a6fa28f738144655528bab50b)
(br 96
(pk 9 31 0x2fa7eb7be2b6acf7e9a57561adca5010d87bb6e7437694b7e65b5c7edceace717edbb4de2b76a9805bb703158d90a7633ef541d7e2f3b40b2bec3e1b4b1caae8c2345eecaa52b38f79f66f174d4365294b9c8714a85c0e7352d4aef131f6b1089b9e7b9ea97283173b76c3ecdbb1d7339efbb494531962355560225b5a2550af541c25125ce51a5337d13424ef6a2f6651acc82a68773c787d0980a3ec5b9f6754fc496b80d51bf5a43c2e5f721d0e0805a44fb2c1f5ed7e9071eb12192569ab4d3b64190c05b68f6a55cf2173515e1d769b29bc4d9edb070578343679df9ad7479195ace33fdead3390cd7db35e7196beec2e667a2930437d8367a8d7653c4b721c5f3f29a8d765621fac1443fca57407532727e074d233deede702f833d6c9cde2fcff5c37cdbb68bf06cf2256ea52dd9c9dc714f108c02ea7442190fa94239aa31d9bf999)
(pk 9 28 0x33ae3273a5ab4a492814fa7a8336fc60c36c700d7415c2a56dc6f8774a2eb3c33d97b67d2de1c9f3d7b47681e70fb07ef16e8d9daa7541b37c13b4b7e2821bd33383a6ab95189c5f194a9bdd64fb3c03a220f11bc0464ae0dce8556a190e952ab788c213520c46f68102ab47a90c058f53e419744ec72dc6cce699d15bbe41eb8ed655a52e2db0da09afe89f2b69a2ea25b2deec1aa7d0d8e82830b6d7aa85b3c4ed55bb3731300cb75a7ef00f741b03e3b59292afea8ab45d0708606cc710f5b727e640363ae53066a01cf61f35eda5b9bc7a271d599af44d75b609760a71d320d05a6a3fa1b16e3c1399f5e6f45c4997c46d483379a93faebee1b51bf50b478cb7c35c0f6afb806526727c962da0c4ed543008395d7a85f4942dc7acb4d04d7fd67cd)))))
(br 171
(br 106
(pk 8 23 0x68e477e8e180807f5ddb54a28658b7d7604cb4c502f25ea53d9dfb2b928b5c8e25c8ab15aec46b26716e8cfdd370b4ef56f384e3929017eeb22f3da8e9fb0b1abb2f81e11bf721a2d5406885f7bc463d4583f3ca20fad136ceb8132f1348d9e3d5daa9475ec4cf6fbb40f2d3228838b5ccdfe51d6517b5bac4caeceb2f2986d5e51c32a9c8b5cb170b522c6a8dd66f16dfaa28b76f1)
(pk 9 26 0xa20dafbc88bafd6d9eab20ed71caeb339be44f55bc5916df17872c58171d6c5d33a8e3745f210bd5688ba8bbde0551a1e531bab2db1199c5f7e9f6c46758b9db6233e9be053d01ceb21ed0237948652a300b90c5bac6fed51cce512fadc213d146b38dd6d83dce6f5945839ea339745b97dfbbb17cd8531225ede2dc58081c46db1e99dfa439d26cb732aa57e9f94ca205a63942a8c4645f686d5e35e6d5cf51e8b6db37e3c12c0337a7e529373dc5b526cde2d8dd7e88c01a91d8f65d175196e6788aa51d712446b1258b6fdafba74fab747a440bb4f5597e9bf3459eb1e99d5ef788c1c93d59575a6cfabde26673d5d64890c9c9b8ed46853ac0633acaeca717c5346583802db072f95ab1e72dfb73cb129b4c36459366dd6b72dd97dacf338df44aa1b053b59e7a37a6e8d5d8cb45a2eeb43159bc8c6799730d94c93552aab06fb41cdb0d95426558b2940d8f4d6a1cf3ccf12d))
(br 176
(pk 9 30 0x5a4d93b95cef784ea6e6c0cde5a1d2dc6ea9ea210df6e1b405bf174fa6fac47b8de5e732f86e9696e9f830db0eb8d70842d4fedb7e65b4eaa3c3205ef413d94a5cdf8b9b65b81695d99c2d1efd32980a741afdd3faae0b00d8d6b8396e5507699bffa2af32b09d4c3a6700dfa22fdae726e0189e674bed885079e45ec85a8333e3cfa9537b0f86c4fc4aa074142e391746e99e88b6910c9aea67b82f534f98a3afd37cfddca6f80caa7204c8429c7bd8cf537339b79edfa2de2579ceaf58a62dbb20c5a3b5626c9d9cfdb2014799fcf5171910b4a46fd72b41711b23d54b64d88d6983c58724f85a1b022d99dfbaca466867aae729a6959ce0862d57e9491a9ba0c2f99f5c5553b1308d963ca45d906dbe13a7c24a726fecbba832937cec4dd52d39f8875bb45)
(br 181
(br 106
(pk 8 23 0x5b0b9350d07f4c0738c1168e2033f5de53430c87cd8ac9b321a01618e62e71169c4ca6e699a70bd99bf2fa2c7a1b3b1961892b3295047ac5c62cded01314345b54395989bc16294c2c85bde69d6966f52971e709c7b16992b2b68944e4915102418b137191cbbfc40d2a87b4d34929ed8d30e0b8d9e786743197392c050b45b7ce5169365f2ac1d70867ec5e96646ea755e07938875a24b7d8dfcd4eadfbe5bbf4ce4be23df285fe71cd9)
(pk 9 31 0x2ea46826432993e7bdead09446523b2aceafb8923208d3a94a073ec18cf3dc236cba1e4e948d826f55471137594ac23250bb37db357bc9652290732d5a8b9563dbc89d678264baabeec2aeab4462eefc9d47bb59e52db8a6096e03ae51c5d14a03e33da1275c2ec780e65978fadf374b3672dd0632ede2168733a47f589e77ac806b700b3f642030633ca84ee725958d7e03cf2dd3a5e69fe83c9b352beb936855922f6f9c56632974e83c274eadd9e0f3500bcb95e3cb347dc4dfa566fbd437cfdcd9eab32e56de30c760f73968938f37e1a01884650a17eba54b32b6f15bd46ac35c8bdca1d01528354354995d2e36079c469f1299b591d80fab44683c05fa2f832d86a5adfa741c2714f10db5cde38db65c3a6ba0c5be534cec320e69ab1ed1f0477a0c276a8211a0412e12be971ab786ece44b7712bc4f1786d2ed413e17946b2232350109f9c428337868de1ad99be6f02e12ab00f81f5ae7072cd225704273bd4897b373ce99e42f1fd0a53ad402a6672946bfa5a274b6aa1c585a6737e461e9c85bae01acb8a44cf214a85ade2dd11f43665cd))
(pk 8 23 0x34754317b953f12b5cf5baa045a85b8956cc76718241d30d803196f8a624d5b5c369557adce4325601b888e82570d8675c9bba86bdd408c80754aa7603a28661d876864e2f39f0e78de56aa3219e5c68ad12191c80b7e2c59c3b95ae1b10c721e0503bf4891d9bf2e1361e6dca8b39dcaa6aa1b10c740de365c534487775520160d9be6b8e90dfae2de6bb2c762f2259e42db)))))))
(br 113
(br 151
(br 171
(pk 8 25 0xff3fda8f2bd2f73378089c96567d5ebfcdf0daab1625e2c930ab19ffd3ae0794e44d374cd81f8169b9ca3aa563ced82b1dbb87e3c84b5e3ba977cab0a238cd474b83c1a0a4e85e1e6a67a723c1fe3f787633fff10bc53ad6ba283f26b5230c2d5ceaaae771784af7b5cff3b35f8893971e4470ed14be37cc50fc04fd74808174d0cd5c4736b2239a5ff9cca701c797bae0299e2c6f19e8e2f6ba98de119749c3742313e7f183a19a7b45f9bfdae8a0926ff300b53cd1)
(br 179
(pk 9 28 0x33ab05f23b9ebacd4edb83519a134a2e1b804471db9835b6d74ae303cbc7a90fff85f2282539e40fa207958f24950487c7ab55d4d0a174d5ccfa6e8e1fbf92a2ff574ab88f517c19149e17e1f72515b6cc74e51ff1d82a2ea28d46db556f7a8c87c77a6637fa4a24a918b9c43d644be4fa89142f8bc9f27869b6a7229e4ffd7c20ced50a44e32ba45feb251c94ab4dd289e61831afa9257f5f0aaa94453856bb1978f6c3cc5926ffafc1457e9b47d6862c4186e47ceb1abc83858ce2dbc0d00964ab2cc930641e334f9c0d2f34c4744562a15c1b3773966054729da555a81aa42fb7cefa8b9814fd495562c28437a441ab77308ef8892c5c0277624d5cc57663b24acdc528beced36d877fc4f82f9dd3b122eb8b1a2ca3d27b3b80a7e3997f9cdf9dc85a22f562b6f29ce77509492d990a3a358b9bf7f8ae04ee1d027169fb9ea8851d5390aaec486a4c53514543)
(br 177
(pk 7 19 0x1e57d9b9bfc9e82bee1d6db182a465786eff39b52e93413e745d6adb11ab35ce4d7a390b2b00b52b7ef662e978775e1df5f0baebf4427a15d7e6923ce51aa6daabb90bd185ec6cfc127ec7c401b9dc5062c21782f607b553c78dbc2fd5d47647a462c91a7551bc194e56239a44f5522bfc57449d34d1cc31b93afa01672e28251ccd468f53)
(pk 9 27 0x31cc4bdedb6c55759f0f25f1be137f93a3c8a945585f4731a7c2fbe813e20570c2fe61760dc46ae76673792352e919a68b821a97bbefd94c4677ffccc5987b8a84c64562be852ff9abbee73a13fc3d2207a84fa7fd38d5ea7fc139f111de9475c598ba352f4c5ef51e67d9a28e5e9b5d7e0d6bb0c7af929d119f53e4183c39e67d1d8cdfb118f2739a49504a31d4a97c26d3e5e1c97daee71e4ad22e3b785ef0f0b9c4ffede492c5347525223b1e4ae29232634633055be618695906723278f5cc6474d06f4ea3066f8f2912466b5c1d87a92454ea11e4a9918a69b2e94f81947ba20d4c53c3822996707ce0df7e298d39d2b0a8cc0436d929ac0c37518b0bc478c459bea7fb037119bafda9c154b2195b1cc42589f061b94506d5fbe3cc1b8150609f071e71a34c49b4f8f257b636d4e3b2b90d1ea32f2fcb84b97266a2ff6c67a9460d1e50308c02e6c5d51d4c02f0315cc4834651cbfcdd7c9f6705f1e53635d4ad86db77))))
(br 156
(br 171
(pk 8 28 0x7612294cfa67199a12a5d1e4337c7935b06bfd166b45dac60060e0a03827cd2fb9274987373eae85eedb123c0a45af2bf946fdd4744f08cacb032ba62af0a867f61b51867a2ace60fe5289ef01a741c1e45fd135744c164db147e1843e96358a8dd7be3fec437dff3689156d606354303e444e95dccbc0f03f8c03d1e947ec36baaf3deed7ef2abe489cbfe3caa8667e5d68c8a7fa2ec81d48abcd1e05575d252b130c3d9f6329a7ea32c991e98c555edb5d48c7ed9351924ddd30f15494c49b3f27ea4aa468f0bf9457845b44a6295bf6d41368b5f4177bdfac3e67343e01c4aae6ddd49b3d2ca7e57af77)
(br 167
(pk 7 24 0x2f4c43704e1612b19a9be9125a8d054d55d7c45a99a14fc058adb3ea8e9551a5f3eaf1ddd252b9d5e0e39c89dc8c77410539b947477579eaeab20dc0fef26a28e6ce0f7286d578bc5d2f7fc6b3a051f6c4b935d0be2cb37543)
(br 169
(pk 7 15 0x1597a5c91c320e7c8f7b7ee10dfb9597a58baa1cfc1750cdb57d668e294297b44df4fc1303915fea64ba08276267087362357241313c370bef6bce57367d3ab133b0d2e25cfcadf41869f07cdd79dd06974eabab15172e1)
(br 173
(pk 7 20 0x94bc1cf266202ce711868470bcca48b3f79a6ebc1a6470881d91fe0300a7c370c99d7e8f2abb60e89d7debf6f2572516b38479ebe5914c5f68ef1e3b6451ef605e1edb0d324d89bc2e6450dcf75e684e7e4805fed3a57c5be9cc432ebaf9ec54a20aa1a45551e82e6578544a57bbeac794ebf63a5937db659a195ac5dd97)
(pk 9 31 0x6445c10ea7ec524d2a17a188e2c97a0c96b694d3147992ba8c17cbc28a947724970d579f4437fb0ce7352290a9bff28fda912cc103ecd868b633fe8c54460d5c94abc9c2191870d1fd139a3f617bdf8652aeb032cd26eea14856f9faaec10ba799708d2b911c964c9295b51e5c2ae700cfa8522aaa9807a5b6ff6285eae48bb4a6c61b8ba28f4964c97c300c23ab7758cbcff358248bc9678ace179e4c7b7848514759cb95b45ac9fd8ba7ec9aad665e2b57047068b00db645557fa154c0b0a34bc05a14ce53a249a099137fcc3455511409071619433eb9dfa02ca5b61305f35558cf524a436d806c0c465162d90bccb265729988ac790bc26aeb14058568c8222a46cebca361b6c255504c792b92c3ccc55ec57f806331fcc04c5e8b5b46956417ab32685dc9607855e74da9315ffbf78ae87f9bafb3e527b39995d53f77)))))
(br 116
(br 112
(pk 8 27 0xd3db619f5d24b4eb511345dcca4325b67b3e92c44c9e3be389a4f0dc9215f1b80f9ea520a458499b54e6db55fd28457d5a1e17e9c02d3fbc8b59a3166689235bdb139427d34a8c0afd7bd7aef94b1cba57a6b1c8c69e3874f7978898fa8da50252d1046ad69cd4509ce70ec2ad0a6d47c74103cd4bcdb2bb0974d0363f28665c97b331e8852d62c279a9d2f797466138dc2fb0a6d66bee573bcd4580f307)
(pk 9 27 0x51399f4644947ac44dabf9fb531732bb0367d2b314fcd54737a6caf81562c7a2619fbccde6a0534b9cfa8f014e86d055e462be450285f621f3427914aeae92d2ec20528436912b14c57aed7a83a4e26d8bb40f76e386d0dc47f4a1d2919bf749b476d4aee7ce271da5d5e444c49284ac1e73c37eeb24f14273bba295f31d1f449ae7fd0d5dc162c39eca2aba9d0eb947a1513b6c0a0726d14f9fb8086ca69c76acbf4a4a28ab1414780b4eabc0183b9c63838d9cc76680efa51971479bb40e1d0da755f84a3ca69139353e5d1cc291b93b1fce2318e2f2bd9354780d13a43c9f9adb8b9cc77038d9591534732b739abbebb4c1e56c6639aba8810fa048a336983c7b8a00ebd188f02773226ed30292d16a515b994e1e1b42d07de07b5c340da2c3703bb915df079d8d78b039aa91373e337bc040ea2448ba988e8649f17d45059372a8ff7217b754e613d0a9bc373808745103846bfb9fba0e243b13caa4e45f0bb81e17f33f63af64d45869cd86a797b3))
(br 106
(pk 9 29 0x38c1034afd7a3186fb69ab58a3961ab2cccf36192b0f22d84ec7a53a188b528874e9d2843b0f11bb54c9645a445d3eaa9ea1752d3ac67ff688bd19a0399ccb634e8ba12b9cad0f42e7d0aa6d990b4d2314eaa4b85e982a7fa99d916512343e629a9d54adda7d2853a2373b18fa1e9a327fa6d1947ae4b4f8c3a6c6f136ba9ca44955224c6861525fbc77e6ac4e96712f6eb0c4362abd8692b129d1c94d8679cd2fd1229a95a38b538f61e4d3b4fc9f10375f2bb2319362d64bde018ba4f9256131336eeaf40fceff1dba4ff5d6deb64ec121745feacc56cd912690bba7fd0cad7490c96b3198b8ff76c12911bde694e9d09427d25b9c6537163ae7fa7c0e4ded11a2ef7d5770acedff3122373ac838ad8ccefd7feba0b85ea517772ab9abc1ab29d7397c55569d03abac7df04f5405fbd21929ac84e767fac8ec4fdb46134c97c3cb133d39feb174a2e51a4d86c681b3f3ba9c1fca48f15956e54d89c721545d0ac351cce2f295165326e3017f81e199a8beb9cff456f7a69d99b4a545d50c94a7be9158edfb9f85ee6a394a5f0a5379efa2f5a15997fd1d1c7)
(br 101
(br 166
(pk 8 19 0x411b93407fe57017f485e0c051976b7d66594b0bf9c4dfd73ab4788364865737d068f3fdda9b92e1637eea0213b1ddae57335b1f60c73836f1be4f3b474baa9632981d1f549130c05019d08bc82a7fe028159a74968f5d5da535a5890755d2b22b559a348da47b3956a2647df723e88df7f99f18ae740fae618561301d4a0335e741bb314b84c6af7edf40500eca085ede4e94a57ab826694b31cdf751afd3a1d31a777e4e556bd12089c520335c74aec78f06c34ff83a458ca457e68825f87d468d1bc9b56572991faee55785e4e5200c1f9b5)
(br 176
(pk 7 21 0x39bd949bea202e2ff1c63dfafd55ac542c85ff8ec021a9d1ee442638b1c0663ffd3ee7f8dc1b6711fce67ebe3d95d78df4e6b95d547a0cad8d8a47f1b1349065782b2416769bf437034ac0555d32220ff80b0523e880a83379a555ae0e48cea9ca28241aadf27)
(br 186
(pk 8 26 0x2752e3972eb91f5afd1d90c67ff31ac69c3956a7e9d830675c769777c375553f6813330cf120a758ec3e0a7fb94d753578caea3356186c4d36449bf054e5709ee70f379ffda8323f5c1baa53bb5496324f988fff1d107fd59383257ae1ec06bd62bf5bed3035350dc688a43a2d7c4764d8d4fcf6c6e30437fa44a6a3c2a57015d4670d8cd494d9737d4e21aea837f9be1e1993f3baa07ab3f5159383c83430e8cc76aa050db3)
(pk 9 23 0xa225b8aab4c2a04c1d5ca235e2d7e7eeba04c97d219b78ac5fca378ccae1b271c59b83cecaa9aae1589e88ccc8acbc272b8d8fac3ca5d5fa914d2c4bf9c56e597ef8270d08ee201d7327d987d34ce7da347b4a6afd03a45ca6352b4cc6865f3a09e4fcbd4cd5fb72a5ca23246814ce1b08f34de4b9cabe3c936a744e2263b2595d3fd2366e22863caaa52ba370adbdf4ffe960c0f2855f3a5330032790e9c1b72b8e392250964c7b39678c6f5ed13a52ea741bf476c7510becabc7237d449c83e719c50c1a8a5c86c7c712478e344a38d4e7d6a47df7024d25a746b1ebd09d2e6bf7a95c1b1502b1ffe0712eaeb8724b05e731e5617f280788832f0689e3322476c7661b13af50dc07c9c13c0744c7c0fb42709ff57b7a07246b4f50a942af13c678332ecc1ee52bcbc69f2acd05c2ab6ce804861bb8d39fe031ea1bf683753d514abc4f5745ec0c3701f32cb3bd0da763c8f0bf958e1bd72f68a9f3))))
(br 166
(pk 9 30 0xdc6dcaaaaf2f7917af39a1f4e9bc4e851c95ef634ab349a8cf7883098744ec29d6a50abca55c9a5467ffe80f93a4603ed98e9adf18d13686e35f01f284faa358a0c96fd55e731e1559ce64511aedab1956dd6aab45f1393e7425bafd574ceb1714dbb47a839a15134a2e634dff31d623ec6be9b6162942e2ed01f41a8a2e686e4c6ab46514b4798e192aeb3f5b49af5321f71bfc36b6a0faae34b24775caa437fb0874d7a50b0c80627c03ff0288dce7f90baaeb8dd26ee73f6cc46914ea3c9f1543735bf45d22db479ec049b9fed5629ded0c80fca0a48a17245ad1573ff88d5ce23298dc9139c7aa4558ccd26e598bea89b3f4993fe51e867ebd35317ed5df4bab79236d10f82632a52747a0a2581d9f11a3b17b5831fe57da7d6981c37711199c6b2241c11f414d250967ce2b9a27c9603b7844b0a6575404f6b3fe3dc793f37fa45607912af39cda68b92d1eaa58f6a89bda877c53b8e174e68306567fd53fd2ce75a02f78d6ea6df120cc89f0283905546cfd9a35af937ff1913def118fb4eb49fbbf107ffdcdfae3444dd55fae2e934b7e02658ae8c889fe743bd)
(pk 8 21 0x28a697ab12c6fb86d3a5e3992e8a4d226f4fd720d11b9c0fcb8a7d01547f4ad538ce9a9d6aaadbd331b9e8cf7f49454f7514e53ffa8b9d8d5f89454f1e3562f319881b1afdcf6a35715c34de3942abcb5cf267e2597bde5f06bc7ce9aababd5881dd7cbcac0a39d3f299ce52f89744c7c65caa178be869147aea2681e96fde8b14b1efb9d575c8fdb05f4edf1be9b5148f68b1d7539dd6fdc98f88c52c4dd00d4657affe2b9199)))))))
(br 109
(br 116
(br 112
(pk 9 30 0x1c9285ce3526925ce5d1b9ea3de64d9d029962134c9eef889af51657516333da5d48d47bd7cd8372752f31db34c1b72cc7f629176fb89b53463885e061e2e599ce0a634e7bd310dcea45ba4b34e9b729fc7a8f716de39eb68b739423ea6b6f79480b9b1d313e8149c0257b1c2ede9ceba4f4e965043444ce765934ef6673029ad86d39cd4e8ea9b63db42271e17788aef5af4cb43a547aaa02c2334ba8e4b055d63d13a8e0a1b407d3677c8ddb17a9b574ac3a5d4dcf8e65e7b80b518e4a74fa1ef99f6bc6e262f551a2e9377a1b97f3cdb126d2ef11f573ba4adef1d2e7b533c0b946673cd308e85d1b0bb0e09fce39bbdaaaba51b9ce6d8de6c5763de9d28ba44c59cd5517d361b45082d38382f4d1b8ef174139f88d5964d2122c7e6993c7798bf6a33e8370536e3ddf63bde43a95eabe7bc3a03b3d17276394ac322f8d1)
(br 152
(pk 8 26 0x1552ab53e954bd566a5c757122a3c2a4d6162b3f163dd2e1561229254e1b9f46c2f4be78890d8254ba2c561427b7c551b37bac9c2eadc75538cdd6374428b9b01cfdcd678f70393ab43b7d2de2c276f8e8df7ed5f1ed84fdcd67d885ec26a9b24ca4660d2b8f7e52148ee2428abf73da5dd626cdb3cd4fa24e5c6bc4aa3a3a84ffd9bfcc6fabfce09207cfa5a4d17b3e57e02e2f8cc891d437dbe2c47417ee571be7d1749ceb458eb2e178a9dd24c6cfd8ec38178df3758559f3dbaf8cd84fa3f)
(br 82
(pk 8 28 0x13faf7b0dd621527f9e6fa68e92c7757087ac41772f717ee0ee28352e2b8ae03717ee0d45cee6401a17461dd5cea0eb3c7ec304fb72b8086d0bf3cdf0162344e9d51d86a7513be7a92edf25d0f8f5b3eeb726fad96ea4ef28f494a71f79fc9bae7762c25ebd522c4e98b501f31ee378de574389dea3a8157a3ecfac5718b258083d01eb9be972634e1b8d897eb1e8af36af3795b197ee9fa8f1c8b9ea152b5be5b8e916976afdc327a7ee6fb4ea9369c4baf4bac70da331976e11e6bf70e8dfe958e7f39fbbad6e5a11a299725bbe1771c5f1def51f5dc57639692ed45716a8dee5e86e9f18f9f6e1ddb)
(br 92
(pk 9 27 0x1bb3cee8b10af5ae3797c0e6dc3803a29a4ddab146af522bde1b4b747bcd996e70749d9b638cb9cae32dfc37ae3ad88beb9130077a3dc1c8b011522cf703af47d549d63f12d3e32e889a7b95b51bb968018ca587e7aeddb934eb72b1edff7269ea0dde9361ccb11a1b89c9f12f6c3f8d80be836e6c7138bd860235f0dd350bd789bd706b1cf427f6c8a4b1f6f7960b0180f58afa6574370da92bacf3ea69b65ac988e82a3579b78e7aa88be5e997b9b63b0f61ff72f4fa3a5d39cd575931be3aeb2b732f4fab82c26edf3248af7b3ddc2a3d54b4c1d1dc6f148bb5da642a90a89c670e5747e731da8dcf8e1387df5a7caeb5c09efa243feedb2782b7a8aeff35a6cf8ae751f54a053999b0cd73d50e364fdde59369814750db945a4fb1407def1a50a8cc4e961dfac7efdcebdb1d7cf1d44e63b31)
(br 179
(pk 0 0 0x0)
(br 118
(pk 4 10 0x371924b1a8100dc4529f42e25d8adc4f)
(br 87
(br 96
(pk 4 13 0x2e70e826f63b4dfbb08ecdf21f5d46c3)
(pk 9 30 0x2fb1f6c98844f1923bb3e04034e53fee1b0d8ddd6d3678be23a6c66fdc03840a3bb5638857a27e2cc34e3bf35bba4fddff9c521f68ac507ffb9a61fb1c362f9ea1d357eebd61029674837058ead6792d46026793d6217b9c8ebdf7a896e73a2c4f4c436218725912f5f95d45626febb0cc98d47719cf87699158e1de1e2c0a5ba1def1b0bf4e4aa1ff76182f9aa9dea6bf01f45c0ad364d513c2439bc740132d30d9eaa321e9fa41badd16c98b746ed740ad353f59310bfd2870eadef4011bbe88b0da5caf0e45f3b3cc23702b4d4e1d7f3de1b7ee7b0ec11be8924e67d5b82ff30711a7a96f0526d09f7a22fbc27d12dc84952635d4f93157c77539162ccf1a83af4bd027dc7096648a02b13f93ec98cd0586951d98f5e1ffeea10d492b71bac7108d62c13f3fa40da2bf81c4c020e544c0f9f09227d1a4591c45bd6c47a9d205c8761bfd399f2bb1d0a1d51d5e3b350399f950148d2f984f54b93676c32bfee0da589ba8bd71ddfbbe88b7a618de07b21d1752a1758e04b7bd5899f31a245917c2577ac052be23b3cb7076aa27343a8e569f9ee02c5f0db0912c357814fafdc769ba7198a7528bc2917d78203))
(pk 7 20 0x3ae1c660dc5b09ee056396aca89440643d886c50e3bae2c0a3d174296c4b4c77d730bb5e438dc1bbdda8d79c534e3ea1c66e940327c0a00e9dceb702458d52ca49f42ef78f4fa7b8e916024f))))))))
(br 124
(br 156
(pk 7 22 0x4c50e9d21ff751b3c2a3d728b74f89f9d0c884e529e68f4b262af8423710ffb9928b0f42b625a2b8846cb7eb613e996259342abd05463242a3d72b986d17fe7f9d6ef665ba2c74c60de685f16cf03a8bfe444b3dbf70db0dfea3c7)
(br 166
(pk 9 27 0xd7eb378ae9a1b2b6ef30ea21bb3c4b1afa5814d51712efbf390e36f795f67ac4eb9a21d5df487525a258e6f40174d37ac495eff89c1d4b5fe16cd59bd832534b4214b13acc3777545fecfc20a4976eb3aa1b06e81d5dfb11ae76a7d58ba545ef13b09ec17d995b4cfa6a4f90a740634edc1bc2e7e206c7ec0672f3ab1913d571c721cc7ab221ae4fdb89d3acf0df0a4554740b558ed5f8e67f5b08437a7a93644aeff6bb886f8c9a27deacfac5d2c7678570f5584aa9bce4d555934675c145c8bd990e43a7ffccfe22b631ea0adc4f551b8965295618ed46368a0375ed49f19613d8e5464deb72a0b9bd0aad13c6f1797dcde7b75f02cd0e8aff602c7a95937af633953e7dff3fe44c69a6fc7147a5259ea9d271fede778c95b50a9db103696efacd3ac62756996850ddd27d27d149aaaeff3962559a0dab9aa44b127717f9ce6bf4f963475cefb1c0ad70163aa89ab180aafac49fbd2c4c73aff5793e27552d8b)
(pk 9 27 0x13a893baeaf47bde550545c0ecf2917517bf7b45def292be8f0dcd59e9b2f51c9f176687ac5d745217b1f32d114a437108b51714b1f6213d2c5763988879b184e6f6efc593ffe74b52bac47fa2eb5f2147435d5815df8b47ac5ef25a8e8ba949aa40ecf26b196db864a49888a2db72dc328a458da8ec2af9a0d736c5ab6a3ccdf8923a28ffe6485d229130b7de4580dc5fbe9984988adfbc5cd5102873622e865a5db90a3a5ba166dca229ede826efcb5840313f99142acf1756237fce6cdfc2ce67a77474d522b329717efce47bf753cb86fff553fd59a65aa76786e7d1ffcd1562611b05bce4e4d614f876c29a155be3308ea5c61f245edfbeb9589f09ded8d1ffe551b0dc155ecea9c7ef625b17462b6fda6529480623803748c9291db53d55e0e62e9dfb8b127ff11e9d8b278ba0ecb7de8ba442d3542aea5223b4c563bc551bfc7afdc66a8e6ffaae7148ed8d2c5a0d679176263a33fe2e4d2ea2832970692d9ea31d8bb6e453509f5fc41539b0ab16b8a8d2e571bc7)))
(br 120
(br 156
(pk 7 25 0x72a16129dc40d3a7fe3a6efcad3f47b950a82b3619ddfe1296874362cdfeb1778cb0cf69d0dc40c5b16c66fd869d59afa94a6b68525a2c253bbfea89d1ee7eeea3babf731caf6c4df7b1ce78b26e5effa1c8b85b1a2975192020acb5dc2d8f5d4668b8748f82dfb6dfb894bab5b23d67ef395470bad0ee8a77e2ec83bc4b0a7b59bba17d1937864b97)
(br 164
(pk 6 18 0xbd4d36d743aca0c3751159d83797e3917cbcc4d8e4f7023b73a327d04e65f0becc2f59dd47adb)
(br 166
(pk 9 25 0x9dd66b86b6556aa514bae017469d2c9bd0d9a52283734aeac3ab315c26d0256b8093e2f9bdd6e7aa451a8d79bce63b5d4472ef35e0f88a9bacc12ff8d6a887d6e88a76ac3aa3c6873635ca3d7580abb1ea8095cf8dab3a1ea7c4e13d18748ad09ce6ff5c3ab32b84a85aea4dd46f601f7ecd0b945e277589f7a9bf020175db4d75d71a64aa9a01323d514a51174c0a22d18762e4d097ca68487d9f438159f7a3d378df8e1963a2ada2726b1d6627589bc8a1b8d957ac9e0eeaf486f9aeb17cac364513c11de27588b50a35febb9ab014ca09a500f8cb421b8d68a74017f88415930df6be2f2bdce21a30ac086ebd09504d44f0620d59acd0721d00dd6206bea1b8ed59ed04d7e727d3a5eb5daa8e3432d8d589d3a1ba093e8a2b00c9f1386ea24f005af498db30252b6bc18563b838721faf9cd5dca31bcf0b1bd355e3a2b138d95e9ad42795e3b1d58b)
(pk 9 27 0x3fc83aae7179edca53074c9165a3d09eeadb37b944996b7eaf410dab2a316a3a748b085360c57c968a1b842d09f466277b1d293f4866a64d9886f2d2e8370b49d5eae458df31fb8b23e142260aa22e89faf0be622deb06c513e9170607c2f91f9975684ea0105f165a3e9753a7322c9d475d49f636a8bedfab1aeb3b4b20c79148ba7529d63b0ec038b4ea3c9a1d4f805ec4fa98ac5ee6db29afa9909e171ec66e74722c3a1b29b6dce7b579d3116d31d96914a6a74dc3a9ce2da6ae73b2758b43601877de551cdd68c8317154bc371ee6ac42f020ef2946e55722ecd451e4b2785527479add50586553b0eb9436278f5ee1eea3a145f3797b0ca65601e5732b8f4578f0bdcdfbb0c7ab28b2b75b6d8cc84da3551742a3951e6d0a65893198cb793665f923dcbc57d6c30d29e947317300f8d8765f172ac5e4b17dcd75528a7ca2b6a4ded7cb4aa01d1c7))))
(br 118
(br 156
(pk 6 21 0x227af5bf67c665265a2e0774842f7aeb3529ff4fb3c371752142cfa4f854365a4dce86b632e13fd635978f1dd474ee31a9590be3c728e3bb572bfe4457405f4cfce8bc66a3d5)
(br 164
(pk 3 4 0x50841d9f8edc37)
(br 166
(pk 8 23 0x36bf54d55c3ac6808832134cb507cae8b6a8d7fc278dd5ba41680ab322b4dceb28cb53a3203e8b92558b0ac89e917f939fe8fb7713ac03eaa52bad5968be2b9f9a537b5ca4ab221a5ff31426d3ada13fc9e8f0b57b87cc3f1716e5f388c9680b1c05af2b13c2d156f6dcd4075d5c562d1d93804752c3be62278af54a53a61bd3adf45f1e93a4e9f0af2e9d132f03f286aae563617e34569b96fd6ad5d4e22f0d86e4b0e9e8adaf8e2b55271feba89ead1955ce835b972d4573d699464909c4a5a634d7a46b642d34eea64af169ea2fa8c4f4285abd8329195903b8b4d2276f7)
(pk 9 26 0x13e2f95f41b26029b0389f21632958a3cabd2e66f758d7d9e31aa95ab6746e8ed62ff163ae438e1b87bdb88d32c36a2eb10dc9f47a0f88fa7b82aac2bd524d18fbcdb5f2bba8f78b8cc21b10cc78fb9e27ffc77c49217fa3eb421c22bd300fa2e2508433c72942b9bbe03e57613b18df4f739e9a15fea537e7bc2cbd7f884cb1eb1a0c12b893eff017495931009251ebd19a740acf2984ecfc7aafa29b10d2d3fce96b9eeb12b41876649680652d373acaea77843df15e1728e3c7bf149439ab025517c8ee9478045ad09a6764958d45cb7e21b93e1d6a1fe5e63f79b761f0944e4f35cfdcff6781ad7e6b9239224afb991c8eac48ec2fb11ffcabaa755968daf96e98d32d1cb12b28f27c370367fd21dbc4ca531ccba52b58a4564f50ec67fcc7d311d8d27d9f361d803e6aa4956522c695bfd176a6bafbaf5621bb1a2393eb713d23ce1d4b))))
(br 112
(pk 9 30 0x6d8daed4dedfa2e528f77dd2017bcc89e37e99d22b937570e35d5aaa5956bcc64eee09e3d4c2546ddcbe63b27f86f1b4dbad671f94070d7aa05dc2ee30295afa95e374b8cc77e553f383dcc814ba9dce1b437e23577c1bc097e36cc034472a1d5c18ff63408e95608d33d89de79aafe62b79b4c9739831ad9077cc9627e92f4e76f75e389d2f1b4e9021acbb94368ea390d89d0766419586cf7139961b58ffe6389d57198e27050d60c97c4e9034dec6d50637074a74413b990f560c9d279d28d8c6c1a6e3d44fe90ac9fcebee39d592cf67b9939f1c35e741b20cf4b8c5914a4ea2d5d6355eacfa4de77966a51e8757dde2c57ceec68b1de0c07c6a96ff1aab0469ec1d4b45bb8aef466b964d2ea351d3a1b23f1d8e6839dbf12a2e6fe7669ada0d1ef7a164d6aee520d519cf47ad27456ab4b5cb0dfe47c58bca436a351fbe0379a6c05bafa5cf6331d4c352b698436a68767c2b664d8d4f65316aaaf1ba330de09fe73c1ac86fca06f66523bd50706e83acd2a7b3bb9415b2c74c5d63da23f)
(br 166
(pk 9 27 0xafca5d4937ec573945a6c3a6f7306d2cd6a89f15cb4269779cd5ee8b77915d5fcc1bb71ee8a6f49442d524bd1331add164b7343acf583dc9627a2d2520b57618fae6637b914975572251ae39ce3524a3a4efdac53afd4fa049b9a9140e2e897543d13abdfb1786dee01f9c96daff59638e20e69371ba4f8b5456d03d6b18046eaaafa8fb639d0ab85bbf1a857e7aaad124ef1ae163a88694b48bb1528696c896081f7f1a4dd55469a17fed81b98b5d65763b0b7ffe73aa9552c7d5bf22955deb17bd649eac6316a6ada8b72561b089c8a92873819a4d2d125c6b913c7dab269aada5ba96ff7b2a926b3d261f5c93af6fd893562b1b3deef22c9cc232474aaff635ba2dee7f83b1e9b5a4d26c5a2c11ea258066dcb16b139d5c575317c8b2712c9ba2c5af61eb3161b94deebe87c9f89caf1c58bd89c9f5ea8aca2fa44b31dec9b649f138b56e8ff599a0e2ac5a624dc7c65922aa9afd8c5b6d2c4272bb1d4d650e2fbe99)
(pk 9 28 0x6d0e6f4e948062706cac4fce4bc69b42fe4a1ee9d2b0dbc94548f16ff8adde17958b514198be945c2d27cba97a8e2e8bee5aa2b3d3f647a8ffa74032f6dc568a508661cffc62bf3865ca56529f48b7395ca6b74389e6dc45f248bd45ab8d91613ab9593c02ff13de26e2a2b7f5f9fe22927a4a23a049c98552dd32e22bfd2fc16108f6150dc79c7ad2e4eabb186d1742f9a4d4bf48fb1717debcce64e9cbac66572170d842d637b51dfbbdee213a7c8f973fdef04455500d8d5b8f68f2b27d85622d9a1cff8ac6c9b8c563a1691436f71ee3dc0b89eb7515d411245af77bca58ac6b8b9b7e3256614515054e86a834aee90d8b5eec232c3e637b29b989c6bfad510567406d6d898aac535572a08ca28a7fb9bf3da0e4e2c2f6de92c0d05d698a2eb13dc17c5e327e5e8c7b6342e279f45d139ee8b88b349fb24e92cad445a1d51cb716a955e274c517175a9752b98558572d30ffaa8aceae95b52e27e675af56da273712841c0773a8d3f124a14b8b5d68b15589fe358bb20356e51ccf12b355517a623a265f3b8ce7552b593d26cde0751352b97dc85556eb058e59d451bc9e0b71a889e4e55606218b533945e071bc7)))))))
(br 105
(br 116
(br 112
(pk 9 38 0x1b30cafddca11670c66e751a6c9d0f6d9b62bed4fef25868b7e8dc13dde56649bef1df4e5e2847aa74bdcdc663d0a95e4d5fa0f3f8dcbcde4fbccdb3a88f3c47196183db63d7169a8e7d03cdd4a2602c46b945f67c2a1b08dc205f379826db7167c469f40b9a5d7cd08ea07cdaf444cf7ce9ce39f883dd27b0fcee9a9d6a7f1b9848c3527936bd5c5354ba055347aeb3d53a4f050fa5d2aa095ccb3f8f7ad9d1eeee3e9dd5f142291d8b08d3326d17d636cfa04b3c4f6c31185de67739c58dc2ec3938a151b98be893f2779d9b967a52dd11a33274bd54b232567bcf633553eb50fcae73811de6d3b347becb2c7773bf93f2b602561e15e1cb97a5ecbaaf29fb67dcc5eaf15f9d9ee9546330119e201788caec7a7d19a2ee774a2f3bd8536cdd7ae5539dc05d20fdb29c5d4d7e95f553f7a68e25f3c7ae95ce77029fd859b9861e71f799fd211c09ee4ed39d3ca02b2d548ce209e8a778fb7102bf6cd1c7)
(br 92
(pk 8 23 0x75f30db979c5d352beec7509efafd93af739e2c7f0fcae6a8bb7771fc3da61a91a19bfadd48d45d61b9b945f19bacae4e0fc01854776ad351bf8bea773e39fa7743b9c1e272b69f35ca4d5a6bec4d0ea2d4fe8a41afe3dda4adb9cae0fc51dcbb1d0d9170ed3079154e3e9a5ef27ca4378627e8ea51dcfe6a370c8661d77fb85a5035df3bbbc22f2d7036f507874acd203e5731c7e1569bf44a5791b9d0877b3f79a8128e5bc39a4b429406359afdcf70ed1)
(br 87
(br 171
(pk 8 22 0x358b07bb8ba8b9f46e94bf8eeac93fde5ba1da57f9d1df7a6191c3f87bde772903e35d71fc7abb83d141b3ba8fa4fda749703f158546fe563f08e6ac3699dc0803293d4ef74a853c9bee57cd7e32333e8091a028aefe2b81a70b78bf05ab536e7dcaed3006d44689f8d7c06336295c9e00c8e1df4a055380d134ceb28ab0bfcdfb01b14a4b34e851984f029b2c91dce7f67f3c0797bf66f62546c519aecaeaf3fb0ff7)
(pk 8 24 0x870ba6902bafb0d7ab2596f29c6c9e3bce97995d861b4dbf9ccbe458793e37ddd786f2cf39c38ef37927a28429d63fe65d2be574d86e8b2eda7f409e03fd6a4395f331da5006efe9445f37ea145d7ee4f8ccd257c65d3ce7395f02738ef0183caf4e735e89f44bc779cc660f4e93d440464741bbe94fb85f93308d8d3e49cda836afcf730317fecc3cf85e87330bfafb3d445d27c2ef5aed26d3d5472f47255f508f7f486f9b1546c357874f6c2777f5d8054efd07bd5ce010be766c7fd707fd7c9bcda7bdd252a73bec814277a5028ba7b284062c86d9f7ee0319a1d36e7d23dcf66f27f527337816a730dd77571650e450174ae739f777d6e97a2c0abbcf0bcadcc2f87582c03fa50e6ed7a2c375eefdf58de1960334fece69b2fbafd1b7))
(pk 8 29 0x4f5f5a3744d9ba7ee52280b86e01abceee71997bf60b68edc4f95c8e51dec7f0f0b4ee01b941ee93f8fcfd88e65040f28ede5c2d713f9dd045f6847f05d7ee4e27f5adc776f17c3246c2afd9a40a9d1df02a8ee959e2de20db980adc5af7a8f177ee0f05de66586d4701e1388360df31d50bb4caead718bcb85d0a7f4fe5714dbb9c5a618dc4b9745a0de25bbde272b81e63af4c379b3c93b3a573bb9790a9b3bc1ef70ed98c3b27b01079fc5ae75793f16e103dce5efdcde59a372e3a9c61018b4f753803b7a28b))))
(br 122
(br 156
(br 152
(pk 7 27 0x1e49cf853a671d54704a2ac30ae707bacd4695289948cefde28c5295cb3bf8fde1c980454498d9455d162160794834dc16e2fbf9984eb15438fb8ae0fbf2a1f0d2cfcaf560dc11030ba1a97)
(br 89
(pk 7 22 0x4f11af4fdbacacc3e51f24bf94eb7ee097ac275125a384f6d96674f456e5411d5d44e97992e4fb4d95a0895b75cac5e4aea353a3d5d59e3424f1916f77fb0cb6cbc54b70e87b5e661b65f474fc36bf6561760cd20545bac670e1e4d79eb3832375756797cd)
(pk 9 26 0x18e0f0a8bd060109f30e864b483b05aea575786cbef227bef3de40cd2ee5d4232ddb0b434f7f3b1d0fbbc46253486cf79032b836a840c5f04a3bf4b8ef64db590f2affab08d51050b4d2d456592162f445d02adcd6d9b8b743c77ff949ab9c065f65f703cbc2faa06d7ab42baf846fed65ce97e500bfca5de42ecaaa7e3282efd1c59375a8fb67947a35fb0288c4699fa4338756517a22b11aebe1572aec36b92be0efa2032f0241deb9c9e18f8a627fc36dfa5d5efd85a8bb9d5d0487fdc01e6d74d1dfc5ba0dd61533b1cdd0fe1e02030dd910ddba87f1eb3aeaae00f3dec374c53d96ffbafbacb9436a0c03f789e56ff4dc779fd040a1fdd2cf018819afd5e50b8898750eb2673db370689bb5ff41a45545b166d8e62fc54167caeb28b9aa6c92b269fb9d0aee04cdba3a09ddef2b08c08affb99b9785d6902e84f6da9685e04f1e449f8eb6fddec215defdd3f19036c95def2f2145af78a85ef66728e2d0db4d8abed2e57c72b0e878eea3bba6a91410cfeec251d5c64f1875ec0f977f9d)))
(br 166
(br 102
(pk 7 17 0x74829f4051f59daafbc580a9f66e8b8fe6a7d2d19e891754af5916a2eaa9a1b450cb5db3875d6aa6f678bd36dc128bc05675ba8875550b025119e689ee24d2b16ae6dcef216049a872f555919c9c77977985abd3089daa0fa69a5df228bc6a07197a2ddb)
(br 81
(pk 7 22 0x1062d33a2c2d9d48915a69aaa4f9ed0a1d1c809fdcae70d674ce02aaf79b7a6b7512aa7c69451abf85ecb2cc3a14b334bec2f9145a749f5134d150b8d2c80b9efbab39acb0d3f321d8b555753f956456487e24e80c1b414dcdce3bf2a9ee4f806baf38d62e69df7087daaea055c5613a36ada9c5250bd150e356fb3)
(pk 9 30 0x594fdcb980656bee13eaad59ba17becd0a1d0a9a690e8c9725b93f55650e0196eb370ba0aae0d959a4ef5f71f6321d00fdea23502554d9b6306eab9ee390145def15a2c04f7aa177096f7dcd39a359f8aed234d5dad9171d63e728955ee2eac93fdf00b9afbb9c5d1eb1f3c5c81351186d8d65ce4e010c681235a8750b1db9cfe822ea0c4eb2e28bc883fba5becd0a0c4e8701e24f892fbc7fcf805bf569b749261bc058bd07c4e2eba563e26b7cea28bd982bf9355163fb7e4f9b4a2f6a051923ea67fbc3a8700d8dceb33a33fdec67d41b3733da4ce77dde7be6c676b6e926e2e1751715f7f9cc49ad95d9965170ddb936053f450b733a7da99f5939d8980b8f4ef42e27e2c602f7dd21d488ced96677d5a0a7e4f845f7dc94a77b6e891f7992b9a86a1b56498746564de4ae82678b5d5b75a0ae6f4c09b6d8cd2676a2be7069db6a45494d33239f4efb95b0b0ad5d36e915ccdd433cdfbcad15e74ad9b3d8c93e69a946ade48afe137049ffdabd9f1d4824ec4c4f8fb22b1a0c8bf13aa428f73d05d3de6c71ad519cf0f7d367d11455adc25b32d)))
(br 171
(pk 9 26 0x1ce16a8b45c5eeb13a447fa72df95b6206b263409fab6e869058d4070cb745dd4bd2d2cd13f5fdce673968be098cc5efdcf772a8d505b5edb553d0b4ff62bad86c6a70daa2052a9ebf85bef6d8739acf14acec745ce233510302b25102f286a0f050133dd8ef3d94ac342a7eb2db019d09e2d04a0d61b08e4e701bf8d5ee206b36eac15df622895fc12e185e7233f99abfc1e5a16ed9ee77ac97adf9cc261293afe5f19def42b3cae0574b18aecd10b48bc43ac26fe56274280cecaab25baaa941f27fce71c6536bfcad1628e9d4511a142acf45a0f9589dfc854d9fcf72bf0ec2522dfdfb8f7d2b29173e353f0f05f62bf6b20989caf9822f4e358cae8a2ce7e3a0669a0f9fe0b88aa2c65667078ac0bfcc57fef82f91ab81295827cd8ac37f968917f1694835cee97117c142be5a0f3d45f56bfd36e9313591781b0bb664078bd724088d8d1617d5d9e17c1403ef30c7afddce56d48b7f2dbca1ab133bc3768e460b6761f635177c0517e261a8e8bd997)
(pk 9 28 0x1566c561b88eca5173fcb5fdca1fc7437040a9d8e53f45dca77aaa4a3facf9db63be8b4e439e83d129562d8adb561d8747a1a0dbfd5c0f971070eff17b6d6e1d323d5fec6b4d862f1599034750b2b55cd397678e517168127466adbf3a5199393b8cd3a3846a844f2dcbcffc32dd4bf8f6ff823fbfd65863b41274dd51fa46abd569bf671d94a45de6fd64f633297fcd1d25299c76bd13b3769bfb9c060cd9cbe51cf613c5d7837ca4596efe5bd78fa4e914d7ec7ba7416311d9832cdf167a96636bdb713b6d4748b188f886b8db65d148ff6e275995f53b9cac6bc7de5e917552ea719cf5ca8b89ef78a60acc0322f8a69ea72c8acc1906f78cfff44ad1de1793ecd472449c46beeaa3747adb637bd3a5ec19efa204320068b32c337fec4f7286c2d271c8ea013fab09dea13dcb5e012919f8d98ad66ef025d38333ccf82eeb14730b28e3393bad6616ab0d8a4067620d7b95fb7394783268be653a3a8e40d27b20dd1919706dc4f57a9d1645e0cac5aaa2b022a1594693b38359319c060203e3bd6ea28b8b59eaa0d2f26eb22eb1ffa2f3))))
(br 96
(pk 6 16 0x670158ffe1f685c7e63e2694ec5c1fbba171753e1929d3b19da95a3707f07b6f7a2d66aa45)
(br 118
(pk 8 24 0x13f76c6e67bb9d5a338ce04371746a02ff56e713ea6ee5e978d2025f13a0c0dbb85f0bf46830fcd7e52a74ba7c4f926043f34bac72cfbf702af5bf6b9ddce02834f9f6291b8cf8c6fca5efc4830f25f99faa7576e13e2e89d06b726eb2235ae6a5db3b9ab62f3a0be3217e5d47397983dae057da1cafb9ca62f17506659371baad2b0dcad0d4ef02b23b1977dfead73ab7791)
(br 112
(br 156
(pk 8 24 0x3bcbc9de6c761294ff63b08545e09d1bac8a6fcfb45865ab63bac23668ac57353a85df704cd087b37516cfc393bce217cd069bb919773a52b4188983d2ee7e534c5e34ef45d0eace2363374e7fb7289e835517dd5cd63d126c2a0d6189e1bbaf8baf2430e5dd677e65e373395b3bbaca5ef6187dd9306baf95d794a7eca6faaa25dd65f165ce7cf600e1c38eb3ff394a7d7ec1a1511a5f94971b1ed0b72b0c1b3)
(br 166
(pk 8 24 0x10f16eb175cafda8c4e8b9643a7b82c6aecae52c70ff173af793a75d9d522def71099d6d70263a0c8b1d637b95e792ebc75f719ecca25e2718d2b9f59e6c0e98afacf569fdaaa8bc1b878b2dd66e3556b7fdf106fa673563175bf11b0daffa2b40a1c767f554d2cff57dc3775d877a3d9ad918d54086e7f43bf7de77c678717a8b181bbe811133bc5dff5613aaa7e4eab1ba873ae0cf7321f5a9fc7faaf795a040a011b8d5a6ef174f7bc96717c45bff74d32bf13a5cf590095a2cc907fa79c21e09fdec4e3fe348bc1f04dfa8b010cf39cead564e95f7c82375bf4dd50ceadee738feaeccc6342873bdfddfff45)
(pk 9 24 0x1ff9b49a67357f85556cd04a4b37b379665fcdae09fbf4dba56bce852e9bfca546d7bee053dc6a2734bafbf6beefd3a15791130eabd361bf286b5ab3061cffdcece3d5aaf4a5d28d4e6ce538302f11483453cf0a83b39aa32198b9d78d2b4110788c3a6373acecc366338695b0c72068540837f13008059c1bbea685d9dcf268bb54523f939eddf2b1ff5e2f9851dd665ca39e628fce0b1ac31da75353f30c595d90673945dfd04648b03f0a68ba4dc5eb372bdab40794c678b7f69a68dc0f778fb15813dddfff19eed1457a79b558f49c6745518ec9b81bd2012f9c6fb9a13a4ba19f3c04a66840a8b2b321a81630795b3f9c050e4bf4e012b1dcb8af637b95d763373176684f9d13a32e6059e56beee23326e2e979c4e2ce5cb40d463b4585427528a19257fa684cf975114cd07bdefe7fb4dfa52ad04c2a5717b8a89aa2ef4ad09e0f2b65c0acbfdd2e2a2e9456ab7f83eecc346fd177946a228d68bddae2eb944611b3a52c32bcf4806f4fe4dc9d8b73d5c7)))
(br 156
(pk 0 0 0x0)
(br 100
(pk 0 0 0x0)
(br 114
(br 166
(pk 8 26 0x7fbe9ee63557138bdedc7bdda2cd27fa7c4fd142e5e97a6e93f344f955596ef77bdea39d53574ab57bce20b8bdd547da173ebad362e55833f51fdacee37489e5701f2dd1f6e677b9d6e2fb898eb4c57fd1319ea77ba5df19eaadd266383349fe9f30d0a39550da8d7de2e5bce8115aa93e3ec6489fe2e97bc7b9d2e984aa7bb7458af197af7514ef8998cd436439ac139e7e9a85c4fa2fa43a32c722d6ee727d5a76c936b24d0b9d04c4d062eaca749c6fd5ae4054683e237bc3fb3cdba5ce74bdcffef947170cffe4e3ee32ca2c832717d76c732599d45)
(pk 8 29 0x5ba03557fa39a53e2f7ec4e7b29b9ffbf5fb883466fdfd36974d6713ee6975203e3491aad07ba5ef22e744f8a7546fe2c468baeb569a5df7ea2e3d00603efac233f4b94c29fff13e2a7b8a7768a13e8b440be7355fa5ba93d955351453fdf9c32e50ca6aad19555cac455db97a45ecd2841e1d2bd14b811fc2a3eabe31767fa7e8d16a364b70cffeb2c3ea3d1bf52ee97bd4404f713a0d17e24d5bb506a569adfd1569f5fa232902339dfb7e27ff284f3383cadfca3e90046733fe8a35e7057de73b8b1d93a42b2e9d1fcff9b161fca5ff2972a7ea37ee0235e973d5c7))
(pk 7 26 0x394363be1c0a538b1758e7a90e4e739b21d9cf633e98efbd5691746a397daf614b700717d3fe59c5c19d479ffb0a158ee717547e95ef28e671386e4f942054394c36e7523d5cebd1dedc0327c368b775147fba6dddd1789d9b8fb9e1551d7b8cc72e228ef8bbb)))))))))
(br 101
(br 114
(br 92
(pk 9 28 0x4db1b1cc992e727cef575dca4ad83603b1093c9447e3b75b7426393d3898ee96618fb11d043a778325dc963974fed1e73962ef3a7eb0b62bf87db9295d8a332596272d264d63fb84f915789f23f1c9f771e43aa3574e86c5ce63803b139089bd47d415e4a15efb6a392bbc2c574b0a5b173635ce1535192e289642b0c5ee6eb3ca8d8ee7521e7f7b71463a629975abd058656637195c0f393f7870d05ea4b12c67538989ca4d5dc277425180c52962d12ccbfdcc3e27792a11eabd7eeb7278532a9be67387531ee1bc89939ab9bacef13d0ebd48b1bf70da58c7812dc8f7714cfb0e79c77c5089a9056444b7b9cab1fd4bd02fdc01fd4274b28ff748ab9bf061135ba0cb701a8cb7e6c71fc9227c6d075ee4bff28c5e52828762a443ec527911ae901f5e9c16d29137ddcb7023dffc83fb8b49f9a0a8aca5068cc030a8623b99518499b7ef624df313a03e01b3e274dba6c55d7313d0ea69a0067be3734daba534393e3ea7db72eca3534386c633eddcc0cc937cce6530c43cbb52bf775bd49ab1ff45)
(br 157
(pk 8 26 0xf64bc7531fc3c1a1fe8c8ec5392ca9468ab2c30275e29c10260f5795c9eeb0cbaddc4b1d0272e7ecb1ff3b88a7f1f6826f169a40351cd3fdf43907b7e7f9abb808b71ab18cbcb36e3a98d152e0f57bdca313c3030992d5bc97257ee3972ace3a5132beebe63b7055caaf7b8da2b51a02dc956492c01a6ca6f42595cd9a58c42fa3bca8750456f54b9eece2de8c7a9472b8d1e9a27abc1e3fb38cf7a9f14613069253da92fd8cd5ee4a57f586d64cc9de9d734ce1d28f031ec96dec71893404962f04c4f72854d26a7bc891e0fb779a522c99b321d4fae27f190acba09ca3a5b8da0db4679)
(br 209
(pk 9 24 0xba9edca0da65883577a7384cbd9d4abac9da349b7d2dccd81b1f3438ff73098d8aebc41966f54657607cdde4753d8cd9cbd259caa361ab1f7fc51d694bf79d15fafcbdb241519889abdfb80b592c6f67fa2b3e28cbe6d0ea6518e4ad056474f71c9406617b91e1bfd41b9a00c853f16ae504823a7386d5c976f8f74947bff82a05792d172ab1ece5568a27436ebee91689f7744d87c1319256dfb5794eb5c5feff0a1794c10bfa8a6a456eb932c6b052a2beb607cc57057d53602d5eebe099ed0b4fd0a5eb9871fd052a3604cc3ca3a25c789b7af70bd2aebc60e8bdbc5746ee25deca309bbcb0f8340a9792eeb9a4b3ebc963e66f1fc746f771886f07db90e26bd5132c1e509129d56bf78f042cbeb09f0b8365a9551a2b8757a56f322437344b874af62150c52aeb730da752debce557be8b36f0e79)
(br 222
(pk 9 28 0xebe66a4f9ee0cf13c9136ead0114de8845a9d0ca5bf71ae3ba4fa14c5442b906a7e820a8ed18f31c79b210b38ce8f3f93e9511329a1c65dc7289cce7d358f19b5fac7b880a5c64850f068b5893db79124aa9ac92dfb95b1c9fb11a4777b016f914bee8f10b6258b5019628a3502006d51ece479adb8d505bf2947dc8a51fc4321915594f8f53f76afe5896804bac28b5ee14f7c45e91682b1e325fbce8690e9f56e4f9ea9c4dafd3a32528f77c7b8122ab4723253fbb89f00dcc97ad36950afdc8aaf3380b7f18770eb51c86b8f1c31478d6cab48a59528741c8863475bc724e6eb951be1477c0c6fbd1dc6bcd238c53224625941225cc6ceb2d1bdd6189140444db8dfbb7c9f0965f0f340f0663dfb226bd6fc1d73168a9638e73c496e9f09cc3b17d57ac8153ebf70e8e44e3cc7c383aee45488e6c73ec7a9ba40e6c4758e2f27dccaf88d37d65d6aea44a74453a341d1b427109eece0f2645e1542c8a9142cfce6fdb1cf716ac49f359a31b1e2d9d2b9b)
(br 183
(pk 8 26 0x6cde970e4b17bba55e2da375a1c9f1bf659049d47bad9122f60601d8abc09db946f7c6378f6032790514e4aac7f13958bceb1894c8f8519ff20946b4892b579bf28f1f2517a1d363690a4516b1586b2df98c626b3a3bf46451c862972b830ac6d85493dacb9465d657356eb697411291ea3220f72f0e5357ac86c87c613aba7e1d3dcac876069b6fe74328a9141fd9c452e3c9436bed3a790cbfd2c4b87acba5c5bf169a80996af10f2ea3b725c899586d2293a5645c60dffb942fa3cc5d41b128ac7dcf713e332dfe0985bcd226074564b95d7c5e519bc7)
(pk 9 24 0x3f8cba337cee3c91202d0a4ec73c975e063037255961cabc9199f58fca04e2f77f258f649fe978728cae36479ee694ea680b7eaf4889c1e6fb1cc65ade2bbac838c3a4fa1da8b3cc6f8c9dc3aef2af30cf26355acb987519a74f7636a58938d645bce6892c7fc4489d46c69ca5e6f8261b39584897b8cd468cbcf98d1c89dbc2fb2081816e6b29aa3545dc9a79950aedba3cd79baf8b4ce09a7e1b1acd4289e1c82a31bc9d2e31394de33fb99f0df976f7face38654603e3cd2c632c70ce9bbf7017eab34663e64187271fd0514e73577edcfdd44c2f5ba08d5063dee339ee0d98565ef632e18d4b8a407df06bf78f229ed64df16c180d35273fb947bc14b99722354887b329fb1c72690c45b1e965892ed56e35749a63ccb1ad94d92e8936a21d3c9fb4db15643a771ca8d5e0ea0a5dee04f989e3bb15c586af5ebf73c896b787097cc3a77578c9ca5e9fbf71cb09eec7630d8965dca448cca129b19a9beb2a24be3b14c762af7ee9fa8caf7bbd944f7636721244c6accb8b4ee8712a96a342b0cc9cd8e13398d867fc7b3de08133a5fd89e1b63912b13c9fe6580b9d62fdd72fd47d8b581a8d39a586cee7bb7e6992817))))))
(br 116
(br 96
(pk 4 8 0xb1e0f6193eaa127f77173)
(br 87
(pk 9 27 0x1fc7b3d4e4b52a2c712443c7d6b9c0647f7d54a36debe3d468629b63ba421a20315f13eb43bd90d88ea21d6d2817d901b9c42973251986f638bd5ecf80f0c773271e00fa566ad19c39fb67d54470e89212c076e56c97872cf3996a5a832dccde0339f58eea16acf06dd64b43a8c7e1d1ebcefe3f576e737d8e4b55779afcaf8a31fc78c93ec33f9e3f143ec094feb377a7e13d586ce854e694ebbe0314dbaa9df37d67ce874504f526aad00cade9800f99fd45c165dc791f9335f96e3a7ee1ceb6583aaf8a4cd86d4df28e9af48a3edec579fccbe9208cc396514471df44e7b32ddcea38ffdc5f64e80d5eb774e1878777ee17a90bede1c4761a8d84551b293dbf769b3ea4b2602d36fdf5f1dd58f5ad19764871d078cc312258f6223d4eb30e43d781f769f18f5e9b19ac56e0c7ac9f05)
(pk 9 25 0x294f82789d4b577da635f2446d24414870854d78ff7dc479a6757dcfa0303c378e06d11df0d6a87190e86cee3bb0c3f7ebf7518ca98f591240a7d0da35cfdb867ddd481ffbb4c6b5ee7aa39452eec256b20f108ee36c76a00c149fb123ddf578840303e2abbe7f73b51dd0f1e738075e5bf159699d2c886d516b62f875d96fcea35655a0f2daaf6ac701f0da9114cea881b623e8288f28deaa4058bd469961b53aa2b3019df32a61d76ad77875ce0f350dd4407c0aa34313adcf8e43806cb210bd6f9f03d65ce58c3a7f3c32c8f8735b3ebadde57d8e7f0ebe25b80c87f132b51aa21d0dd5a0f02e780b2bee52123d3e1b8506c778f0e83ce7c733cfb42e10fee07dd8d6c8872f913f7aa30cfa32bef9f679dee60319e4faf33c5ea6f4851ae1a1cf517b0aef3d8fb7eec5595693ed32295f6f865b0cdf0bc850ec73f803e6ad714b85f22fd6980190d10879ceb0db98555ec363c7b50afb525e3d0b1f6b285290f6f)))
(br 96
(pk 5 23 0xc6c9b7d5e52e573a1c36bb10a682aab98a50154b51ab49ca9f19e0c3f15d1a751e7f)
(br 112
(br 87
(pk 8 25 0x12bbf531489e7425e1d74a01735e8c8d54c65828a6b2ef36bf3634dddd30e0c4ee370e98e33ce9612dfd9c6f2b6f60c6aff338c87e667fb9ca11977c724b04a3bd72b69bc66b44b0c573bf15ff98f9f7720c145604c6bd77dfa6f3312d4df73fcbd194ace9bc36335794304aa29a0d4814070c25f499d7dcae9c73a92f4926bf0de6fb73a58a63a678f2f4ebc74d9bc0acf3db82d1e24874d44f33d115f0c9dd8f1c0a837b88ac23b06ee46617a989ec2c6672daac7799cba0c76ff1cb152a5b7ac951b3b98dbc6729836bc1baa3fce4a3f4da989e6f3567bad8f27cc419242b6f14f3e732cce5ea9b19dc62699cea49753a7b3)
(br 102
(pk 8 22 0xc463273a5b33bc4f0860caf69b3f7c07cef10b7e1b5ea59dedc91fd633e4e536393713d06598e9ea24d684909972a42b67d0466e5ec27658050166d06adb94aaf4c6368cfd67789e6843a1b9977dc2719d486d8c3680faf437448b31977730dca6b215199ec4f0e2b60c570e2f590d86d2bea36363b780a1f915662f3be3173439dc3382af42a2f2be83cf80a3697ade338dcc6cb4b1dccb63b18efbb95f0e8cc5e49835a9def7)
(pk 9 30 0x3109e4ecebb258545ecf9967d01f296724c3a1b55d1dfbe974119d2ec2bb73868084f1f8c2ee062ce4e9721c6c2b66599dce9af284a344e7af113d76150fd5f3997b9417f36f19e498f6a2da352764d9d8d5e450fc36bb0a8bdca65a981f99dc465f36aef91ea64b8c4a6f57dc778fabd729ea65ba577cdfa19bf7714c7ecdad347b51de7d99d8e744ebbe8c067c79986ee7d6719c6d229eccb631ca8c3f3bf7a03e6fe744ebbe7ce76f7f0d674313131ad7b37012287e2beef31f7d7dccf77c3157bf50ec6cdc05a6a64ed1d683a73c66719dde659df535f7a200beb13a8d6332c1a6318956ec2a0aa6c4ecf533c4c4fca13d1836035a94a8d4ef414b2528d4d3ad47aa87d87e8aee3ba3d467b2be9d391f41d73cea902af5378df67884e2f2fb915de1c6a1f83f771dd58ace483c46f61cb83f1c86d9877e21952670e474e64703f6f2d38f0bd6633a925f8c391f552e0c6f1a876bc3665b1bdc671cf775ecf86d225455ae65d8154de48bc360126f8c27b3e0d17f58e5efce98d96522b2754cb93667bee637b972e76fc7)))
(br 84
(pk 7 28 0x610af5f8e23aca1f8b186ce2c64ba1b7a6887835e57e172b1c0dadc96febab7acae4e9486a2cf9d99f3f3a521ab9df33d0c4e6484f07c4afbb015b5546fc61d2b3f6694bb9671e1bcb7579bc53cea350e8633be90ee70d5e8cf9e728da3f908cf4e1b96f1e2186c9d478b19452d065651b35579a743f)
(br 79
(pk 6 24 0xefa8ffcee877e806ad7f3db375e89f599fffa7b9fa9701c2976216b60c52c320418c1fe23bd49c4fabd290de3b9c8f738850e1b6329a70fd34c7542183)
(br 99
(pk 6 26 0x26b3c7667349fb9cdffdf564dddcd237e69f4835a5218a8c3ffd04fbbdcab15797ea1811be536611a9d59ac52c742b366e1e27d679c66ea78a28fd4526e326bf078689bdba5c428f55)
(br 78
(pk 5 17 0x65decee6c7592986cf6192739f3c4fc126e749f67514e29a77fea5cd2aa0f)
(pk 9 32 0xe901b128843778bd9375f11c3a1b35b852582b8c04035abb2cd3adedf15f1b8cf5e37d5ee6c767f3d54b1212fba74fdb304c9f2cffd0433f33ff1d766bf64c472ba36baa5c490e825d12f0be6c490bff5fe1e04aee044f9bf9d544177d389faf0bc8b663bfa5be870c6826a72855ac21883c4f3797a29eaebe44874fd8d88ea333b1ec58c2f699a4d126dc77f1479a62cc9f6343478ef439095b1c3a270da3a51e6fc9c9f2baf67ff348b39bce5bd5389bcd26b627e6aa854ae628fc313fe8caf9df8fb13fd54030da1fa3ef4271b9df69ceadba6277490f626f639dfc61b3eaf4767b66ead2289fffe9194ba086d9bab57a77942570e8850cd2e74d0cab0da1b8373a1fc2867e34e33a5867fffd5107bf96e59ff1679ec6e939484b70190bfafe67a7c05ce67d2c370ad4e4f8093aef26d99a5d233294851df3506c49ae9c328d26e779353eb3509faaf99c63e9db9350f5e86559fa284f460171a21f83d4c327f34a1535fa9710fa46bf7b5e9373ff267fab7387e7b8ef9d1fbff1e4b10e9cff0feecefd13bf54178fd7aaae55b8ea7b515b51e7118a7cbef460f0d)))))))))
(br 99
(br 118
(pk 9 32 0x43cfaeee32519cbca02dfb61aea3d637b8eede1573d71d91fd6a389ea8bc3dd476e9f1ee3723f8917c20f155ee17dcae6a389cbad1849ebd793adca2f89d0f8fd0f128818fb0b568bd5c3ec927313a8e8727c9b9bd863d4a8bddd0d35f08579b17d3a325628f7eee66f990a8ecb401b8a8e272b06bf74eb50d5dd1707a751fa6388be2f75874dee601bf44e85ddcacd1343a154726e55b777c1a9d19431598c588be27759bc9f631275dddee431906887cda60421299705a018f79bfd54f72b4eb9e9c7ea1c89840077bccc7d6c319f0cb9c50c2a0bf22439d38be985ae9f2467e51ff89f2709f17c2a5257976a0fae753a8e2f48ab93d528ddc8f6f308e84e3bf7c052ee62d4eab18857f0a8ee715f7c37119867452c333cb8aeabf70d29f3ba7491ef88d0c045a3f)
(br 120
(pk 9 39 0x1eaf456eeb22180c7732a31669decbd1fb19ccac6476b2392f7fc1e9621a7c4f0034b598ac13eef1fa58b43142b0c5f37a183f9d7ee3908675cfa8c762b476fd7742ca524c72fdc4df0c43cf89e589f53fff3bd67042d07e86a327d0a45c819939ab5fba8c317fd3827ecb0c5b041e4b4fcac4332f67f9bc6e57ac92d8a7b19378b59f0c5fba8ddff781f806ebe62f0c5466f348878d0b86e417b2f7de758be9f9a8a21823f593fa75477d1457e9a47a5958ea52bba8c313f7aa4e93c3bae16af5a84d1f68bbb8e515668f5388a4fb3cfabd7e86203350788bfb885545a22d694a05e711accdee545d3f4ebf713c72c317d723bdebbd9f29440c3a32a33db3c12e326fbc42694781443f4e0fd9e6933885620547a8ffc215dc7f0b16b4cd554081891e4b1d555dd0a16863461393c9f2a862a561fd7698ed641880c3ea988e2facb985f43e299d42b3a0c50c8f021eaa8285ad4188c8f43c513edeff85b4eae61b5d8d0e7d69acc9f1d8c8f5ca6f351c8bea77ef2e2294676f7)
(br 112
(pk 9 33 0x7356cfa0892c30ddaee7611074c438b834f799079c16394fc5ee534ecc2a8bf39dee49362b0d0b069de32a3b370942a3967bf7be21a9452a5a28c29ba0bbffe6bbfc846156d54e11abb551e13c4608d2dd6fdf2a6a08c2b9735656c6443119a895dca2f639abae84dbda3472bdfb1fb12e2d989aee98b96749b1e61c31ec7dff8fc3251c86d36109e0a2ab5fe8f539af13fc2b398bfa6739a3d61b5cc3ff7a5ec7bbbadc54713ab9d65e8fc9d56c7b22d1ceb0d4fc324e37d9b3eaa6aa773a91f47af72da14e1d981f1ee72bb95d6c263a2b932e2be68becf77c77c21f89e6f1fa2b457d19711b9ce423bbfd5ca2f707f1e63975553d18e7fe1ba9c3787a3c8457ce619d357bd5453ff9a87e3ed2c27432f5484339c66123f4dce43e22694b1b8f32bb5d9f388a88c2f2f95bc915f5cb95e272b30af5053a2737bbc3aee31)
(br 114
(pk 8 25 0x20879cff457d1166a3c7daa1cbf742e51f155010a969460e8aac95db75e480566eac31ea0bdc7fbdc7bc7a6a17217fd1efdf15c08f73a934f71e8bd5846b71cb3a2f758f4b756226aec63dd3f547b87a0708ac9c27d6256ad7eb18ca6be8aeaf7b969fe7b835f677fa093f351709f45d67d497ec42c99a12bfac5e2b9fbf564f25d69fff89cde17d88d30e452795456aac762329a296c89f6d770c95a3275b0b9254eadcade7479bceb328730db5dc67451a4457a93eb70ebfe6804352c17cae87e5c55759cf349d7729b99fb87ab8aef13c213c4b67ff1f586c44b1520b79366725bacc62a3ab0ac65c3a31)
(br 92
(pk 0 0 0x0)
(br 90
(pk 0 0 0x0)
(br 160
(pk 0 0 0x0)
(br 164
(pk 2 2 0xc25329)
(br 172
(pk 6 23 0x51e1c92a147a6f17cf50aa289dca7b21f615ba889a2f4569adc2a82526f4e8bee53be4e26ef62296f33deacfdb944e56ee0fd0f3f0280aa669881aea0551a7)
(pk 9 29 0x1ada145a631f9c6ccceba9ef3b15e981a4e9d9c85bfa37c38be2be52b43f116cda6ba8ec25e6738b9494e536a72ac534de2717cf6fd2bb277dcc72e2560fc08af957515e183f69353d0ad2c758f249c5e01e6ac5f45129fb86398952aaf1e93f0b5d43beac5d7eba156afab3735b5d5868bfbcaf2b75b3e2737aeac56192ecc45c645edc1f63f2d07ef788496fd4dc7674ad5dcef8eeadfbf7d6eee82df7a6e3933b374507ea50b44aa7068d2cdca54e4dcf6b7296c9a6a7851df3b9adbba672966e8a52a1564255b80cfdcbd9d711745a773df6e22b38849f38bec5c2d3b007fa18ca73c6e93ecdc7d6745539a45a3b7e8ae1617077743ef7ea9cf74e9ccbe51cec4e42e141a29f9d694f6e217a8eed608b7771f47e675383f1890e5f10877ab0259b4dca5381297ea2eefa0f335ff01fbbd1505177e94c315cadc1a0c69dcaba8770b07efdb23397c776a879f839ef831270ab947dbf60a1725edf7ef9b76174fc764d82ae5bd37b199c4ffdb3c1fa945f450a6dbac3779d456310561fb1a2debf45ae7dc6be2262e8f55d33bac619afd2313c235ee78ec43cd7508edd4f4443bb99d65458c07c4f2940500e0a15172dd57))))))))))
(br 116
(pk 9 25 0x5b8effd4c5be37b56f73191ed922a9cac03e04d267d88d48e7f67c060534e44af83d13f3d2a177a5229a43764c058aec4de47b7d7a98adc8cbd7588c6b6e6fd98cfe6d303b77236fbf70bea501aa23c0608ff6c95842075c232dc853e3b87a98adc08f79527c3d910d40b796f6554df1d15bccb467af4def25de7e8c8cbd7b71de07c0aa7351fb1dd66622b2eb2d87c98b5f08cbc0c65d1a9b1bede6a5eadd8e9b37b4cd4dd1efa799cc8d2ba4f3aceb0c45f39ca9cdbdfb9aa3edd6237d1a6bf11a2f6b4bd28ba17465f398918c71fa5d46ee9ed6e6f11ac25ba626f749ee2eef95cd4eb27b4c083a1fd064f717d97e89e8afdcfe052cd39faac5754d4068f628091c2f2dd310fdd235f11b03177980b67c98dc92beb11cfad46e3a847e849bd98b3eaa6a57c3147986dc2f99a6c953b9a80c035a7b8e9fb4fcd)
(br 120
(pk 9 29 0x3f07e963b3783fc72ea640b7a2beb10e0a3cd433ae5ed3846777fbf734bdf54561f918ca087fcce666a335fa68bc4bb10c87e2fc7398ba2f6395f13a844bbee25eb9bff79fb9fba5878c696bab4ca11591a6bfc7a7bf998da85d7becea84214a5b5dcc98daaa9250c51ebaa161fa5ba586b337fef532d10cbdfd479a83d5474eb12e626f11d0bac43a2f63298dc11e9843775187e128ebcca3a39cccc75b19f9b77daec0d0af271c1f88e8b9e8311691339d99a64e6b8b7187ad22fb38ee0f14cf53e0f734ca09aa9c466f07ee68764eb2ab2cef5393cbee74c137bac5af7a8c431f964cab4e79e3bc6e0f19614fbe9fff05aa32bf792dec321f8620f75ba5045e853393ea345f18988bbd62f19ef4a6c983f21731598e505622f955197267e3b8c4e78c5f2176f2cadbdf0beeb4fcd00f9a9f9963d73ad860c50c9f1e8cc9e1699d9ef244f03dbc7a1d7be5312ffc4ee963c7450d54afdd05c2542c8f9f90c763b8f5479f428aefb832461e2f86a97ae359a278a682ee541575363d5ea1593538643d346aac4717c14569f14b655c1ed916b26230e93ea37b8214d07e0fc356b95fbde8be6a25eba9d65e48e5d66f97)
(br 112
(pk 9 32 0x1ed7298779c88dfab3cd65c76e2aaff62f310f1253bacde65877c71ce6f62f5de5e87a54ceeb1decb197e49ecdf91b1e1096bde6c78f189c5aeff8210f2b0c156bb4cc98475644c6f41cf3c66be3b3e23550c5ca8267863d6592f896de731d7715f14d1e3117c3ab2e634eb9aeee4e3ad9ce64e5339a0a9de4855ca2f9bf0b0c07e9a18cce945d72b9bd865f5b1b09d09ec66c31be9c5f284becc632f728be6f51c2a33639a6c7d6aacf4bd181ecf5e9e97a0d1bfbd0dc05fa77f3d2cb37dc5e87b19ba11dc92f7fc7ed588e1d41f593997a8c215304cf606ecd99c43cca06a35c967dd6cf988a11199f1c75bbecc03e48bd98e39a06b4aa8fc35cc87e39518ecd282f1374bdeefefca5705b886eaa02ad1240fd36d30dc4fe6eb11b94de3d1d44e6e8544db4cdd14a96b26989765878e1e067779ba76614cafbbc4f77dfa2f9a5ae26bfacd9ffcb334c8f3c12e62536b8a31fa176757798f5ca1535fbed3138cf9f197d6ad33e862fba5c44d1ef1ac9e62eb3eeb32dca3d0a8beb31394d5d7efbc4f0dd9f7dd14f79ddfe779ab3d9311a6c3af7)
(br 90
(pk 5 18 0xafae8525ec49f0c4457f774bd9b35c54d7ef9ab3dfea769aa87e69)
(br 160
(pk 5 12 0x2dee4accb7727c952f8544ec633c2415b8bef719)
(br 114
(pk 9 25 0x497fe24884a111ac4e9498fff7d643be0f49fefe3a51684ec6bd3ddbf85c214b5899f1c5a2795d9a05588da8670215518a616a599643e8511d46e26720fe1ff3fec89e6452ba5059f13bad4d358d4d892b11af99d7dc1a27023f6ac1af2466ba88ef70b68c3be17019469ee4f0d4857a3bdf774a599211a7c37a5b48777ee1f6ad3696c60285349625a7bbf49f0a8c6194b85c9fff1fe07be3fd190b9efd24d828a2f484142652c5a02cb11854ce01ff042adee7fa7edc7f41188ad8e1500dcc644f27c961abbcfd6e1edf7410c97f31e8cb79ac24d18936bd6fc965ba7f17b34f75756e65ac97288cefcdb1cd7eee153fe8c027a5e8c7a55718e04216a3d1193e4b4d610a9a4c63159973a54fd8c32ae23003e943125afbb37415ba993e5eb49d27bd18b7973dd9b8624f90ba99abad4a2d8f)
(pk 9 32 0x23143638d30cb4bff37fdf33e9f1eba50a3de3f8b8b4379659afcef7bd9f15a7d659d0d1418b89c4addc3f639429b1e9a6c40ba5d988c9e6b139dbff9a5468eff794c06ef98ea116a188a9f13e29bfbc4c9bef192692342b194b8031f9b4a29bf937a519286692485f4d7b86e41f3f908c551e6fed14891d5fafe57638f798ba17f26e927c7f534b85b0b936cbbe32442ce8f53de825f7c5a150b6c50a1692fa42d85d152e22bdce3bf0dc427ef55fa22810ea9f47a2f8c020a5eb534c8e38801accf734cca2aea9b538856e2ffbc4f1e801fbdfe2f94dfaa716de8a6a11153e8605214626b9e03fe6c3428559e53710c445b312d5814d27b89c156799cbd1f862324d27b89fde2e8d32547e1574b8a2b3c0a69a35541688d453d2aa7c5e85b350a8aaa6927cd7e530c4afe31966fb10b6dc4233d1537f54e868f231d3fedfbf52e45a3))))))))))))),
(br 151
(br 113
(br 101
(pk 9 22 0x56dfaad12e43a3ba79550c9c1e4983496cf392946fd6872979a70bce97ba3a227079ea2347c96cf5687ea7021aa8d3ada1d4d5cbbed324a1fc797dd4a0d580faba7a8559e2b6f639447ee941ada522b3b07e23418264dd55d3472217b1fe42f51b0d3f0a926275b5575c4b0724e59347c76833f6a3ccbd472e1eaa492a7e66ed4a3cf09dcd8e9fa147ec69729ff2d7e20a83f48b5d4e4e449af8efd94e27c6078744a07cb827934e4f685274bab19339f947d945269c9331dafccd7f249298ec32b69f86b3c0dc5774c717fc8c6f6c76f19caf3e28b7b19aca623a92332bb984c73397eae2763791209ca9be03dfae7c05bf628e435a752aa1d735b53453ab4330dbe198561456471cda8578b5c9ecc633b1a8a54cb255939bed72ba3e2b8531ca98d3915fc9ae2224adea377)
(br 66
(pk 8 26 0x6dacd2e0f47939dd310ab1dd26f06fcc935551b26293bba554bc778f0111c771f897b72236ddd1e9284e3d2ab7a7d0a298eef91ebbe859be0c4fe7a8d2e2be38deb6b533f9896c75210d4fa463d9e4c914bc87897533a43ca63c432b93fb74e53c53550fd2a9a11776f8db2165e47c3cbd6de3b9c4b97a7cbd9892f9e6d8de9cbd9aaa23b298e4acd218a79f19614466b601c5006ce48b158ead24a9702bde5747a8c9f0fd9f749954a6f9fa4958e1f83d369e53c1fbf3e43f1eb1c49b7bb9224729d060f63a5d6d3793fb74407a8ab28cb80644a35d72c9ba1773b7e8f0e6a87b6d2476cabd2a71beaa97c709)
(br 71
(pk 8 21 0x8f2cf1c915742f31f43c04adb607ba4a404c7db6500cbd35329752f259a5d391e11b2a3e6f25b7c23419bdf26fdc865c7770ba6f215b23cedf9487ee93b98e46379a4bb6d3e1ce5df29f826b98f29875b6979599df5c4f90a0242f4f1e123d94e049f74a0fb6d8937c6fbba5e4d291295ce1fa6874ca8607e538351bf656378350aa34bcedb98dfb3339a46e87b2ec76b3be8307db2a919669dc776f935ce3ce9093e4042a73ab8775ccdddd37bbedb139587e9104c7255d5394c3c85c3eddccb9e37d8e9747a58eeb6a683daccda249344943359ea5711c4944a07b7dbf6bd9e3)
(br 76
(pk 8 23 0x1664b7ed4695632b03cdf28f1df69c7dbf46b0b81f34c62919dacd25bbe598782a4f7481f1eaa32ace9e44016a1ac8fbdbf2977c6fd5b9268067724aaa67d70d669bd9f5ebf42aaa8577c960f67b5cdf9b14f8e4bdb0fb4e9f00d8f6302a5e5555d22b30074eaeb6cdf0628e68df49424494d54e0fdec2a6547d06d704f110b83f9a6aa708873f38ca3f32594eb3cf33f6c8f879b60d258dc1ce34f9d247c9ff90902b367a1e824c3e6ace2a314ab67c7adb839714e4e74b2be5c52e0d09f6a72e6328a8f5bd378743f37d1f5543)
(br 81
(pk 8 22 0x158df570dd547615353b8ce7a02a44475500ca66f94f46771f4ce3591a22bed87e48cdc720f5cdb11c371f69794793e50a0c03e21ac1ba59b8c7026f3bf5b4e91294ee356f94aa87e0ff8a198ee65327cac3741e78de771eb3dc5467329d4db6a33ee3a699934a2ac2566a3a3c695867b08d6604a46ad2979a74d5c92c73570601732b6fc72f96d8f68906a7cf28e561253a6e42b6d6639017f64dc3fe27ed3e51ca3ae5ed9fa397)
(pk 8 28 0xd715b537a3e13919df9acf25f890bb3291ad3c56a764d557db5ddc6a773281b667205567cd1f1e92f8e63e7c3932a8d18a39f2715b78adcf9bddd5d46391f67a86ed733ae46beb3552b0685d4b3594f2b1c835474456de6b918ad72efad7ec935e3cb30f27c08fc5fbdf550dd9e910499432f7c128f27c8c4b4b9f4121f879dc4f9ea7713eb894cf38c193eb36fcfa83e13e83e23d973bfb621d3936a824b30f13e0f4fceeb324f5d42156cc9f6a21f7c1e068fcdbc728b28efb2f3c911b846ae0ac8f220f41cd47cc78503c863b90caed4ce1d47d9e35b34793eefa0eb4b32bebe28a3b9cb93ea7806ef9ae968f8961e537eb3d22737c8073497b362a7e4d6783c7e4daa6189d6686079969c431de9))))))
(br 117
(br 160
(pk 7 32 0x19abcd6aa851ad694a51cf4e884043751d362f2ae33967c4706a7e3fd1916a48b5637f16f6fd0087b6f7eaac15a33d43f23ff245a96443794af59ea373aa9fc3f9107a6c48c5cd14fc9346e97927c033177efd42e9837c5b3d469d6fdfd5536fd01630d673f298a6be86ad77c81db315be2a9cbba9fb12ad0fc1a7b37d1686553b)
(br 118
(pk 7 20 0x678a74369a5c4344c6664bce82af913a62aa9f10f8adc2f13d18ee215de52fd52466af4e93e7ad61dce42a4b9ea8dcfae4c47b22178de8f0b3a1b95fae47a6aaaef2772b69f99fa31264ec509c7e57cd90aa31515c7a7d39c729ccfab6f)
(br 97
(pk 8 27 0x679124ea38dd4eb3dad0a1db7c6ba3178df62391bfe439952c55f2bedcaf57e37cc4a31f8f249c726858195fb1aae218a885f24df8e0af8f5e57979a16063b519715eadbf3bb143f4ab1c4e395895dc544f498a452e4af131559162a2f315bc763785564aa93f4673b7edf30cac7e4714e02f16b95d447431602e716b21413b693895a7359d8d08f65e72b70ee6253add462a51cb95e23b0c66684cfb2c3313fecc3f9e17b0cdd0dc778e538df49916928dd5188b159d7cbde3134fa45c5ae3586b79aee27b89262af2623695d9f03fb7150be5cfa393ba55fb7c95ea3854fd714ae57bb85ef64e93b8a3919abdc54531fde3815970fcae7b93)
(br 110
(pk 4 5 0x954949d46850922a3d)
(br 114
(pk 5 18 0x1de988131cfa330f3d587933f7f29790fe1e4e772bdbe2dfa51299103d3e352d2cea925)
(pk 9 27 0x3ac5a894fdd51d0a7b28e35648cc7a459dd5c3f290f454a32e48b5827a2df94a7e1f968a3543757c5bb79084f311de8c02abc9e0ae549c02fa4faf4a361b7b261def4bc27fc99fc708cef63a926c732f4e4ebf8933b9489c39295622d581678a5967ac892225086c30164ca69c37639e84f29df84e2d5bb26989bdf23d124fac72ccaf4e1fd5117224707d93bde018086e57d317c9bd863d4bfef3827a6d386e8f7e8f5be27c0a158ae5e5930e4adbc27c76984e57461fc586fc9aa835a61fa8c6ea8e5664a3d274b4394fbf8575a85a8ecfa6c7a4fcb82262c9c56de9b638f5acc7139bcef351eaa91c519589e2d349f1eb4d2e372fbfbc560402cd0a8ecd47ac747adc464a8f415c71b884d61ce7c888b7b6387e6b27def556980c45e187e3d568fb51bde1bb266b16b15be5245b7a8e27dc5e15395f704d314fc85273f7d7c56667cd92458159efd8037daf073177d8de45abcf856f6a4c9cb8deafc7b2ba5e7d4a89d7d57d8ee8c3a85409d7b3cf43b093b3569ef266fc704e723d557ea2d7745e0d378ecafc3b6857459f0fa030a80bba401b7bd803249ea6263d5e8a7de4fe2415ebefb9bc66b75506bf6c4885170ba70f))))))
(br 115
(br 188
(pk 8 26 0x1560ca516296a8fb3c7777ca6441e04cdab46a9bb3275fc092fa825bfaaad4187e5267c59a969163925f9db954966a431fdbd723dcd67808de699129009685ab9391bfe416844678a7b32c86213567abd1f291c9e83ba213cbc93eee1ce8ba53d547b923a8f4ee3db7adc42cfb3d0a0194abca73617ddf48c9f4daa9a945bc6f537c944f42d02510199e1f0613e3d3799637d899b5aae69e8f89f9a5c817c94f9b04f2f2722d09d39793ab78df1657e4480b00fe326feccfd246963a39370a62bd98bcc9b39198deb9af1bc452e731f906f52c931e7f3c2d37b1a1f80b1aab3e8cfdfc8133d25e4833d7702e04c6a39a220f1a6dcb272582d1ca7ef5b2be1d27e8d50b68c6677c7a1297027e45108a7dbc632d9791bedc0d2b88c5bcc357d13b3e099ddb)
(br 208
(pk 7 24 0x49887e6c7f0ac3af3db159d7ec4a8edb1c83f24a53572cc8e4e2ad1fe4397c86944512d7c87fc959257ebece3b6fd4471118ebcc30d6f1250fcee0ff12396341b2f236d250909c2255f94288e4dca5faabc3f068e98cc754721109e5e68c9acf47c46f95b9bc3a52d716bf8a494ce65c3bb3d0af91ca9f5413cfd46392d48b8844ce97911c8509337973b)
(pk 9 32 0x126aa33d36232757378914988ec4949d8ff5e55c61c95d16c49be85569fcb4c4888c3ab3f28a4a3787276eb4fcc79e1a2149d3f27d8c7511c27a4b0c7e1bc9c496bc4dd5b32b9fddcc704466ebc7f21dd8d5f6c59b78de223b1d25cc7c303fc324a4e1d2b9819d816e078c3f0e8ed6ee4a39202d47109f5cc260c0e2c860d4fc3b46dab3679199ee28b5139043162d25c8c12fe57bb847491af9d639f9009863b13f116b973648b1845a67d26c82cee11a2d201f511afb88ed6602739b2cc8d6e7708cbc812aa9aa8accaf7f4d93be422578e84e763f84b1a0d4ba7ff609d0abec97b604ebd4f3d83fc4a44de4df351c7216bf8ffae61f47cff3a0d3d518d76fac92247b8ccb1753506cf75f04b6c47277ca8ec695c0983f578eddfade48eb6a0951c47e224cef662cdc718ec42eb69be5b6cf4945159b6c9cee1fb8cbc98e3b0d07ec74ea6add863b33e0ccf67298266c09f127645bba151f6db790a0fc9c74cf3bd188932d354711812def963a6c7a15c259d9e1d48949ddc45aff9f)))
(br 127
(pk 8 29 0x8e1541c18aa7dfaa8d6062d4bcbf7c5931dcde42e7a2714fb1a325d06778c97230088327e5d3f138b78a6c24b30f0e8124bf1db1c42b064f1c949cee9b592becd43727dfb2bf64db6b75e8547a3f25c7b1f1f5a42d419abac72b37c92e76695b9bc46c507875b61ba584e83348257136dadc77a37c86e3b178542f5ccb87b1f0fd5c4fe99c427b30fd8a570e9a50c7724d06df678592ae4568c3389e2d1f8ec9c5e0906813f26f118741f1656069591e3f1a8354734bd691dd0c2f97127d21c9df897a2fc99d6391db4d934787e574b85f4675be5de2ce277b73787223855f26f230e5463a15bbed9661e0991)
(br 123
(pk 7 23 0x178f98b3e53ea75e8cce44de204b8dea2e696b92c53578ec34d71d0cc74e54711d46d361bbaa704bfb787e3d8e32b47cc17e4c9f971bdd273970ea7e1f95d0cbd4c5dc71174f53e95f26fdbc96288cbdd7c73c928c55cd8f9e678252e7a5e8124ff13b9cedee60f629095856de3d0f65ce7e25217d19fb67e398e7f33e28dec9a0c463d09289bc8451ab7791)
(br 101
(br 114
(pk 7 24 0x49b1d459b93eae2f7253275a62fea2970c04570d2a8367e3fb7948ae928fe9acfa8ca5fa834928e8d45f8d0bdbe2e56d39f913e15e26250af911c5a7c86b9bac02ae2bfea6f87f7b6a2be7c7f2988ee60d2be3452279f925b318e9b934898fd6478a6cdc4d38cdf3d43afc8df4ed1986579792bd3f2e599f2a663a327c57af15dfdfb77)
(pk 9 28 0x3faf638f7ccdef9164f7c4acd429f59e3f109fb4bf337986d6c95391f4cf9f1aa8c8ef958bfb1876e77ec3f4ba92cc762a33c18957a84ff258e7586946e7c77710287395bbacf4ca5cdc7ae692aa36b475f9aa608ecff592b5544bc0fc9c74607a64abd43a534e9139314e33192ba7f251a2687e57e7c74e9ea6951299421d1ce8e542ff95920db8ca7accfeb25c59ef47a8a8ac3f075d65e77291d65f7a5e90c18aca73b9ffba2b15636f053cd2908ca87ec632ddc9df20d1dd8cce4329c71dc2788fd6f9339182773b36399377569cd4810e65cc7441db9f588fc4a2d3013d5eb6b25418725ee37a189a7ab64d8c860d0fd7a13bb8edf297716b65995d514eab11d1e1cbfb18a4edc4eeded644324b475addfdf29f8e476c7d336ed57eaa728f8b1c8a5c6a5741f7ea6773a5c135788dc40a1562836193e01b7e00d0c5a120f03b8a04fa783ecdda6a329cbc5ae728c7f4f1ed4a63ad1568be53a6f1dacd722dc31471e5c1fbbabd06df))
(br 120
(pk 7 20 0x9ac729f9e278fb2be4b0be5ca7e994fc607e29bc97528dfdeacc3a6f1db529eb4a3824a559e198ea77719c961d04b1a5d0ccda5735b42ae53f1f51928f7bc865ba0ff4c470ea8d87541f8972eaa6f0cfbe313d170eed877a70fc370498f6d725e91c928748663971dfbf18f344f21ae4de27630fcef8621a171737)
(br 118
(pk 8 22 0x1a6f00d8e2727c21236adfa14c72d29e030d41769b3e4953f119bd0a1d4b10aef8967ac7351adb4e2d6c324965aa3210f44f2f39e4bf482d571590aafd667be9a26ad1f5230610a7c01f11a8c852f2f5b74cbd38035b92516a0f5c395380b3d061e4888e21428e40d566f5399fa31bc57c7e663dcba417f5a7c778e5721517a458f2e1d2e8776a2d0eba62e15e5e47d41e4f80b1c3b542e4ee2fa7a7e4fa0c3f21f6b83c82d5c49cbbad238c02318145c97df24ab727c41811fb7e63aa77f4dd2639743)
(pk 9 29 0x2f7261d057993e0ad18f44e77d703bf24f8ed3113b99de697a7be6ab1af2f6e2b94f916b6737c8f4ee462b7ca0bb144e77d32683d05c4215139ad9de9c770916b8a15eb61a8c7ba76f0376f6695f53d1774b5c92b7e1253c420d568064f9256fd86027d39bf72e10d3827be4d1f8d3547ceb935aa8d62150ff8876759af2ec0c928ece53f1e89c3ac3550feda5984b1597852ddf23bc889e1fb4c09693e86ea739b51bd589c691d35cd2d3049f43c0f04a7d55fc1fa9c539ce9857358cd20491b697a0338fe87555620943147347ad313cfa4b26ab2989ca78e81bdac89938cd70f14f00c46777ec3a533edeb5dde3ba18a7bd2f68ce2869791e89c77d38355cf88f25c0821a34b83407ad8d660ffa74f4b14f8be456ee119e9a77a0f913ee792245e68551eb112cd4c5e7ae14b22021b8dd47b1a9e1e2792e7f7d679ae33c89221e41fc60227f7c972112e474d37ba4bd0af3097221e2792efa632167a4cb34ba8d72e967f4cd733b371188586c6e2773ea99ae4895dfc24e609a724457238fce2c68633d97571c7f352d)))))))))
(br 156
(br 96
(br 109
(br 186
(pk 8 25 0x8b1264e29bb86c6b09f7ebe6292d67539cf7863b84ed61791ddccbc67c2a27499e89351ca8d717e2db62a8d2a21458548be7127345e8f5533ee45a904fbe9ab0c96dadd1acac858957a15b90db9f84a934a8545e2e8942a9551cda5125867753d71335b014ff89edfa8c92b5cab85711fb5f52422eb5194dac53b6b75ad7c9ba68551649a0b3acdb11322915ceb12d3c652afd5468f5c8bee9f8a192363d99f713f9b5863eafe7132abdb64386d474fd86a7b0f8bcf4c331b0f0f926017b31df64b328c9556b0f5485f160889e925247a2aeb05d49f305436215f529d19472a47ca4a6d05ab09fe2db73b694708a8cc88ba7afb192ff0b9d602e265e9)
(br 134
(pk 7 19 0x571278e8fb8a540595ec742ddd29bb87a5254c2f56758cfbeabdb23e966de39391f870f4638fbab8a887d8e3d2eb6527761f1082f2e720b1b1265dabe642d493baee4b2bf17aeee41ae922c49dd9778d493ebac15657319f1097bacbb9532aba0557a925249dcf6c7397e39dd2b4a8dd19765e2732aed35f2a3759059428b5710bba45e327ca4eec77f)
(pk 9 27 0x43249277146d6c9a557abeea652e5b193700b6bf164390807de1252c8725b7cca0eba89939ee8df23d730361d367711ef6328e26e6bed9b55b8a65d6eeb26c7732b6a327cca694eaaa1645f6c7d58ad35718ea26eb64c7d5cca70efa8eb2b93b9ab23e53473998a62aa26b943b59c70c24bd85d4dab90e4f13eaf9791af964e23f162a63e987a29d1dd98ce6c521ea26d7d669ada9ba38276b1ea8d768b565b49d7761a8cf71e0b5fe90a64e8708b9bb8ee248455cb757d95a174da59b6cb8183227877306ae516af2b827df885cc64ceb0c87becc3a3842d2a37f0055c033f092694a59b586f7a8e1509e8c6c3bce8adc7aa8f74737e9f397c53496db2be70fbd6196ec43b651bf8ee5734a3b0c25c728c2a3d4a8d856d5c5ebb06a8dde41b955f673ab6180b8f32badfb8a98e73b9bedfd799404adec9d13edf871cefe963f9bf1637)))
(br 110
(pk 9 30 0x6b22e6d93baca509f9f751adc363d4aaed8e15c631c3afb2bf5babd8ee764c369fa19077a3193aec2a323d73cbc86e41c7c6b4394e68868f90821f52a313b5c599516c33bb9d363a84e2287af5e89e174c6834b3d7d20b6325b5af98ddc3e93d1a3bcd86e8310a1d4d6e02a550e64532e61cbc19a7e977d82aafc0f4556eae2b99431268b32bf46e95f4bc8856ebd9a45a1c65ac172ae9f2726ea3438bc6e99444c9331abeb70a8857bb609d5d72eeb0d2ac3e979328346443f21ee4c156ddd82704e15494a845fab0ddd2b6313a3108df2c19a6cf93a99546c7178c4ee41304a87d5dde45732fd5eb620634a9f97dddc7785c536d0930ac3324650b932662f354323eafbb08e68a69f4292d074709c49c283403abd1ca5dd4aa8d87cc0ae30ae7ecae333b8be2c9d7abed93057e44b3d2bf27e158728c6f96b714c2a2351dfb1edd99f0ae39cb27d1709f18c62a5763dd8848bc2a0f6c653f776c7d6637ef99f21b4f)
(br 105
(pk 9 26 0x8b556332a2ed6374772ed9442692321d86660464a63329a94dd22145bd82bcdabee4ee93d93710a94dfa7c6b17aa87977ef47c115531ce8047b2775b18efce1cbee649a8465bdcfbc192ee64a08c26b9758c96d280a52b2d0c6b1dcf5460c8334b1cd5171961b14f6e9bea218ac2a39b593c39facb2e68c1ea432410ab774641ac50da16efb9854ae9d4337e67dd86a341f38050237288adccae2f42c5d515bb9d0d6d6198fbfa3843b1aab5ae40948a4ba0132c58559ee947d47850cb3aaf5d834421151dd6a3192b1a1586690c952437f1473d0f5f5761ba7808dcb3f4f4edd95b41d1b144f99028cb3d3b843cc3642eac4ea229f76021e8294fa22789face63d57b1dce274ea0c3766d7d2e5176b39c0a28919f5819e84ea4dc8d6cb149787a3482add44d66599a19ccb9270aaed6ec70d84402d4cea7e31ac098ae4e19979dd0cfa3ed3c37870caa7811afadd26900c19d7f15721585db)
(pk 9 28 0x1467e90babe215663518d80a375a611270174d8af3e0f22ea8d249215fae78ccdd6e8ad940885c82d738ab6a1656caf83cf60d522939a4f7e105ae7148b1a893cc9f02735242df662efdde456f64bcb9afbc315bbcab865a4c132bf0dbe50eaa20b56adbb83621cae2c75c3e02cbee4908abc1f3f21c27626aa138dadd4a7ed3a7387db21c9f21f18371f75aa9e91639c593d1b5809b5b9a8f1c41be4eb1552e0dbf6db1405c3a747acfb1cc53d98a7b8b63317ba57745e4879f93f0bca68924e57e418898a87c87b90049dcdf202d762ea2e9a8508a9a8dad47749929e75ab2157d55c5eb15b9d706028fa51d46a19cc8c87d7dd0a4e19ab351f5ce9e7cdced863277c854d5624357c6acf16328ca7a5c88a5e56e17c5bf49e1580a7ea3a0cd24993be5cb61afb2bf748c90e69b66d9be65a6a2d724e02a1a8dfac3c747c8f5545b1cdf33864146f91b58e58bd0acaf90a90d066947c69742f65526f6da68f3da6855474aa3ee58d6676fa98bec65de572df1d08109f7432b2dd47dd2974456329eab4a68482d0b17a4da27b3d06c64b72d34a7a990d1ff786b192c590c6494fc6f794a52c37f))))
(br 110
(br 101
(br 60
(pk 8 27 0x2fb5d8f78e591524c92b980deb04466f6cfa552d7219f87330a25fc8f6ad90a5219e3cb82acf08acab5cc7bcfd182bd7b3e8c92bf6eb0bdd764330e518c81c0aaf987c34637aa4caf85017e4f977514f8ae360ab9bf6b94ab26877ea4950a7731ec86c070c0b9f438f6669b7599f2f014c952a627f51afc4453a32bca62a56caf12946362555e0aee4ddf93633dec9611338170ad91899914cd6ed7eae71786d0ec7089fd5c53017a24d29089ddfa9fc978dcc494f6b94a887cc9fa9278656eda3d83939ce0aab99dfb5d84abd0882b7dada7764c27852b6c721799fb0d7c8bbe7eb23ee70f4f)
(pk 9 29 0xe653d6e020178326e072682bf56793d38980b734fb72f9dbc90595f1084df3ff4e74301796fd42a0767bb49c49d241a1d7e975915f1dd6213f45b11731cb732709da1626d47e80ca7f399ef4019cb53a2678b24ed5fa2bd3dcce586a5d47bf05f87dd66acf02a8bf4ca9f09e590d95c5e111e493d7b0fa895f027cda808d53ea31942b58aea266e251951c889f8d677979510690bc8b50863e4bca3fda9abd01f73bf46f30a8f4b31c0561a89385446f93a46c1afe04c4fc38c725d99f9499567cad9264889466146dbd69f81404ada557615324fd4cc36ff2617dc896ae30f999d0e4fcb865fa538514fe42792cae360a825b2871acca9b3f513960553125e66197882cd66401bfb7e00c5e6b514fdcd5dfa8d5fa52ad9384e8573abcbe49a669e140d5d2f2cf4194f6510a45d20de7e8eb41395e4a7b4e7a7987ff66a3d442a4fe3))
(br 81
(pk 8 23 0x72c833d5b906b7072df3e29bb3af1806a2b7437e9a866ec37576222bfc92afa972bd1f4dc306bf2e7d5ca553f75be614bba30551ecf06a3e63af4bbad9f16ddb8ef641b96cf8d81163517b4fdcc363dcbfece7ad06e8380367074fd0d2f23ec6be6a8f01c6e33d1a19d4b1a5e51e4310da884490dedd2a1aa1b2803fd8834319cd7f3c3d2d82a6a8f8f59f42bf6b2fd47d10d7fb68e41b9ccf3d47cfe2d99ece02df8ae433fa471bf4e5cd25443fdae53f47d2e59c49dd9f42d126a0d4917b26bb57add0e019379c26962925f964b7699f766726c1bad6e5baed060e41fec9b4465f92ee8d3e3e9b65cabdd9dd0ee5a1496ed514190b8d345763a8e57ebed3f66ea24fa2e4b41b19ed34c98e857394a68d82ac76b4f)
(br 91
(pk 8 23 0xf652a3b7e0e659f467a788449514a86e35cbcb9605526ca3514b1cee95192b884497f0d4dd915135f68910767c199e24b7e6ab2e5a8a594f2be0737972d078c112cb54f8ca27c2a0e854ba0cfdf315d5b20d64df998701cca832b61b53dce8c87735132ac854372a519265dd9428c9478723e6be60ae194fa39fdf13e6264b39db74f109268735b1a8b9663b50de7c63f7c4b192cf7490e6b5cb1d7615525480a8845b673290990e3df4b5b3bf1e51d4cc90a4957857efdf59fbc727d7604c222b6403a3e6b57a158f5a59f90ac6b3eee93ea4ae41b2e25)
(br 76
(pk 8 27 0x16cf5dab97edf4a51f43898f7930b605c72cf65c02e96df9fc4b0525ff441abcbc8d4cc87eb219cb731ea0b88d1fbb0b78e47d2f25da7ccdd2dd6fd21b1c5463938540327d0e76cd14d47e6dfa5e48627c03089f6ec431393ee67a0e06a6837c0ddf4bca3dfb651dd46639e93e02270f595da434bca6e7c3f6174d275fb82d469f507ccfd92a5e487e60e4d831186f20ea49f53dbf1255ab1258ae431bacfaba3d02b1cee152d89a4ea3592050d8f42a0466854cf2c28ffbc753c9f47a1572436ca31e6a5e4fec0c2df303a8d119dd5d47f4e3)
(pk 9 29 0x25d8ca6114db5f90a2a0764c6488732bb0c9267bdf20fbbe477d90f90a151957075870c163da95791ef12a31070a522303ed87a4931e399c151b10bdf47cb7522af2fd6252a53cc3c93d7b17bf6a48a1b931fa43dd19d4224b145ec9385257bae66d7ce84f66b20b28e7afd4b9a4887c4ae636dd0c290a416491efba4de93f52d899b6c4cfc27a933e52af22f21f4a9b7dd62440d72efb99eddc7b15d1f13e13626af22f5ca459b4eee925a7e649c31a1cc88cefdcb3e055db1d9357bf4eb21cca6cf52e670ddf60d9032b95b125466513d695e42e16bf72911033dbb8d298998f7d8ad8aa8ee69706b50c6cfe3abc3695438753922f27e224f805dac9d7dbad769773c333c0e1ba693444db4f98e889f278a414952149e0c6311af236f1f263b52b8c922be67c0e7d5de3918ebf7a2e6791a0d9c63e3ad077db276a630ce38a8221b45d1088c6b9ae581d1f2681d1f16e886e830b6d54c51c541bcc21f7b731a51af0cc3970a849851ec642ac304df2a3b7e1135beceb08b3afdcdde1cdd)))))
(br 112
(br 124
(pk 6 23 0x19e32a4648faa5cf7d198bce039f624897175689d192a5ac07fd2b9d652d4531f4780e1e2b6323702ae60e8f7689f0c0f108ca3d467b650ef7b44778b)
(br 117
(pk 8 23 0x950bc04661b855fb1adfbb2ac07274789bdb4fd4789e3e02e783a83a3f446a2726fda5903c9e684e67d9c31cea24e138384f6427cf09f6c51aad3a141f1961af5da05455f09f18d7551e6da6e350dcda26ee751bb554dbb7efa89eb962eabacf3ac6e13a3fb58c4da3f2518d8af93ce59c90fa7b7a51cb92e2a76a8c7c576e36d591f3d63bb3aec8b7075967b1b59ba4d0389b91b1a5df2c98758e238ca8c6b641b160101c3c369a17db8bae589dfb0f5f4279503f18ef6b00f57b4031e7bd86e756f7c03fa4dcf31c238aacbde49bf51e0f67837ad6a1f68f8b9d)
(br 166
(pk 9 26 0x166e5f23d67c05b6c9a1c36e609712fd58d2b619c9d1b73a1db6b24dc965908b9b6c8667a5a76ba6dd112a5466b9202dd7d1f67c130886ee067b2726e416ad8ade3411f906ebc11b961e29737d84ee602d36526e49726ba76e7c27a235aee3e358cebce70e574538fe46b11a3608dbb418cdcd9f513d0048d7309eaadc234cd765f5aea3e4dcfb3df25779c965ba862ed0646a8b3fb6ac83315a91f09f1505d9f517cafb9a34e799f76a0dd7d7135f6bb5e8bdcebcc6b917b1afd5167abf1c09c0e2f745cabc3ad056c56dd25ef517779be5729567d5ec364dfb3dab811a0ecf93a1d1726d493156ee69b73a2c6b9b4bd2a15f839998bfb563d8f6bc1ea0bc309dcfba1baae2be2def45d8d5c90944eb77ea6e1ac4aaf0dd06a29613db7ac4df58ccae9567c4ec52b6b96db99918a2518a05ef43a558d7e827cceb7b355cb0c4baf8f)
(pk 8 31 0x33c731ba052d8cf7de68558e3d75884ebed45c9b8cd266e299bb7a75b1e792b1f021b6fac751c862ea0c4ed35ea3d5f67a94d6c2b09f6c677b15e188e6df585ec31514f1c57cc3afd63022b51d522e2b6ac7529ad8046eb19ad355e4f6c762ac162e878388c6bdfa25e8c91f6a402013779c0ac1a2c379d0dd6186e8742ad86bd14cc8843a9763cd15f7c031f11a8e8a75b6535a03cac5307bad0e8bab5cec61b4b89e85c379a4de79463e23290247ebd2c157312d0cd62971d722193b6ec82732b710d56ca5d3adbb6937))))
(br 82
(pk 6 22 0x3ed14d5db964b575ce16d0ed63f4d6c72de35557b7e0d5b9cd5e34a9abb0aa14e901c58df1bbb439fb55f554506ee5ec7c4fb52901)
(br 118
(br 103
(pk 8 34 0x19c03b389cf45e3bf1caef4a3bf3716c77b2cc735d1ac6ca00c92028da695e9dfcf589a6a345b732e94c27ed4198e5c938cfa6a3855da97730eb502009ab2b371b801e393c9f34c67fbe3be8efd803114fc1a9701daae44b8b74cc5e57353d3bae559a69f518d5f40ab4df34fa48400d95ad883eca85876dc0ba9f0201a380e035b83e2e3294f0f35be5cc4e4fa2ec64609d5f963b73c0a2b83079a9badbbc7db70e88d4727ea8daf97a2b04c1d6210c1f7c033bfd277c9203c1f5527c3acdc158b8117bdfcf595b4d6d5a2343)
(br 109
(pk 7 21 0x6fc6fde95d9eb7aa523258ead2f7a52ed32dcd5940e068bf3dce57cc7c627124fa31325526d594375780e9f1aade2e5263211df2b65aa27d8e8b9af481155f45b67a544e0c81c70605dcf02c683b1)
(pk 9 33 0x6b3b81e8add886d6852910bf69529814fa9f4bb1c2145f3c2dd6abac663329f4b74c7723a94dcc13338d5dc858b9a5bf4daec4277abc1395a152eeb195194d769f636393a6731dad9477f30bc9d4ff489f5d972273bba5732f32bbec7098369de0529cd8d5f4c6213283ab2ba7f5290f077b2b5add0702142a7ddf63b58b60393e86653ee786a836783da653429a4d65b13d176fc0a77aec435d0209f026acfba52e33639bead5b71995761940a1e6e11a670289c1c226927c4f0dae69d02a38ba526345ccb9ecdc9783196ba13e0fd26b6636fab4d41ffa1958ca3e383c052f348ce109753e77cd49f4310cb617467bb5301327d0e0c1d9f7a0c642060c66236386d2dd5d9adb7e6f9a41e4f9957b5433d5dd7c9313d7a0486cfa5dbf51b4c1e6f9aac8555a654eba466bbe5843e6ec6d76228ee911a0ccb4e9d29f3b8ca2f6a748881e5d1f49f4d83e2e7ea9a1c1d2a03b1f1887cc4352b157442aacf26f976e0425e85dcc7ac65269fe94cfa32bbc1d62aae5a0c6e32885df63ba46b6e35434a9df353d0c916c6e6f80286a5fb0fb0f53e7d0f7308486775ea55ccd2535bb1cfb9e2355aaeac5cb55e7)))
(br 86
(pk 5 12 0x3ba6a56ee85a8e326e8ef1721716e70d2df65b88d8c0ae7575633a521d)
(br 84
(pk 5 16 0xf62dad8c86ad292e5dc7756e581b44571ba5d3f5941bb45b)
(br 78
(pk 5 15 0x1da833387add0a226d373ae4ad162d83b961ba3e77)
(br 62
(pk 8 27 0x9f5116d7a594952ee6336353f16eda13aca1dcddff443b9926af77d3519df5ba51ad2bcf61e27c7b6b7f288860c558b2c9173ffd578350aa7a5c67a4bd53c556f81f5a7b11363c5b3cab078c16c42cdc134d9accf4d8b4184fd1458799fad20e3e4dd78d633ffa9519a1d93775d27b57a162dcc93776f94716c9237caa973dc5a8d418859b83fbf864ea1d2e1b75b1dcc2aa3b4c5743d3c4fde8cc1c6510db8e7459bb4ceea7acb3d1f3983aac5c0710b96aea3eb1593bb3c6fd16355f78c632b1c5b7f9c42acb9dd67784a498caedcb29e1eaf35b7c591ad6425733bdddbe0f24c853257c38df239fbbf8b20e3e9706adcae965643)
(pk 9 34 0xe4845bdd1efd060bd7ca5d0aeba2e61bb9dd335be570c6fe3fd110e7cbb9508ffb7c97a7ac528d1d3f0749ca787fa3bb29e4ef99a4d2da5c1991c7d3d851be36ca00721a7997c8f56ec717436672b89277e28f70e10fedfd5d58a8b18a38bcdcc65b6b066a2ee8ba4fba57ae5b1b37738b74fad0860c3c8b3ba19a34f0cc1abc648b6a3aa45ca788ee69fa168574a8e98c9ed00e4fb29acce3256d47c7d506ed16d5a855282986d8a6b4388ccfa66516dde46486feae9b9a1c662d9ec67b3f60d5adf772b0b66b32b180ad17b51c4ff6efd5a8f8c9b23face19457627d9f4175b58675d7abab1639daca693d8ccce1b88d2ee5b7c5b41907faad6347cefef0b26bdf8ca14376f8d2b9c8bcda6fcc972c5b079daa577928fbc336efdbf8c778328b694b35a598f84e15c8b271ea686dac5b0f55217b49bce37fdedfa3f4f0cedcad2c4eb38bd5d748ceca1b25ac46fe1c66679a5ca68e807b72342e4e8c9595d0ba6d6d459dcef7cbf69aaeac5a427ccf27e2cced6231968f7c4fb7c45b3fbe0a0bc3b6fef16fa77a3286758af4df4dd34fa744e95731eb3c0bce77cefeff19449207db482b6ee94ee0a9eb995dbf3ea8839bf1707d62dce5b43))))))))))
(br 166
(br 101
(br 172
(pk 9 28 0x1ce39cb49c4ed6b70b68b9b9c5b03bb44b2f09c5e6b913e4afae7c85fcf55598adf11213cd9be2d7ca11dae5dd2bd18ce87c563b67ce6662fbecfd8d6ac063fb7e4316c12fe7f61697d53390b7135b56e1bf6deee33acaeec632703a545eed16d22d79f84ef70d6a38ca4f34fd769b3e53f6737dd6226f3c975e385747c5ecf5f55f69b5b477fb35e7e6bdc96dee9253beac579169ba401945bf4e37da75a37d5714d77100d489f0bd05c0a4166b606eb039251d55e34f7b217feded0a01cbd5c929f38acf159db03774931adf5723427771998135f60724c75606d20665bd6d79f9d6ed19b7c7c95b67ddd2f02e26f599c7dc1995d9e8f2f33a17c90ad3f2f21989b89ecef950bcfed74fc93b7158ae15dd1ed5d8bcc3d95d9f4fd81926ae74856f2453f7bc39626b6378981da67aaca14ae08dd8076be635b5ddf60649bbb0e1785faff2632d8ac878d53)
(br 152
(pk 8 24 0x53f2cd6fdcf8d9ec1b29c9f185be60267e44c36fb5cc6af2bbac5f3f1685f8e712be9dee6345b48bf45a6ae6af6bf481d8db567be58d2bb1dc89f93f3b00c66eb2be346f6fb0c4e2d57d529ca7c769a6cadae4f71d5ae7226b509d0dae2f1c8b5cd4c19f4e679f0e6e536539dbba1b2ae19ecc75709cde92be4afeb73498736f8b63ed1ed7635fad510d25c53baaf3139f33e366271554e6e2ae6271c7ee28943949bf93648bb45b42b5c6a654aa6e3579558d1202e242d2696d2a05c2f2983939a65252611e60e467276afe2ab5a545ef9768cceda73f99f9100eb85ef7d61af3679ccbf1a219ee6b17b0347c272db1abd088d4ed5e73854a8d81bd7418b45e9fb3df2433281dd68fb3e0557abab)
(br 176
(pk 8 24 0x4a9df56bb7598d6f6fc37d93cfd509e3c655253d78df1be0363556fddd5694b962da0fb4560e6b3dc27b9195d79fd364dcd5e69811db19bca7ee89bd926f480e77ebf3cd3a2ad1ee3e4477ea95d5a7b15d5ec9aaa16394fcf6e903ae768063b47bbaad6fc82d0b3bdd26ba6c77df679ad55253be39e54ada4a4f9d0877fa94fd249ac89fd777573c437b7ca65703949eed773155cc06450b95d624dd5ab492b8fad8570deeb63b1af92893cf5392bccdfb7c6fb79cfdd2af4b89695e5786e54eb4aabb3e730da16c6aab127255bc57fd5dd7f)
(br 184
(pk 9 28 0x7e269699bf45cd0e4944f4181da6fd2b5bd53f54cabdae5800eab7e9324a965263d1f569487b82aab15f26f5b55a43abceb6f13be5be33c0bc4f743ae26ad69ada929d69fb12ad439486ff423568fa140ed6352f3893e2f37d3a13e368faa74421f686ed038c9779aa2955a9e8f33ef7569d6a71a09f6f84793735929adcaeab82cd6c69af7692dc4af57479c4af4db149cc6534f8bcac42fd15fea7bb50070aad47ca53709c24dbe13e331fbeb243ecf7ea4940e4fd562467c07c46a5e24b1ead33e96e5a3e7b94f48d60c495b5b373939d3d26cf7e8bca63251fdf8724b8f39a3ea4cdca54301fa483e25a14cb602eae9a56e8fb4cc7cdfa626298df27ed0b6ac427784eca7307196891f638721c3653632b8b65e7bd38d432cb4929d58d0fbb1a92854d7928f8b67eb8a19c7962be0b10eb42721e6cc4c27cf638d7e5658d47dd3df178e22716dab40dfab1ab26f26ee963af464ab89a9ea4df2ba0b136a77ba9ee6c64b13b3afc1bc490d5ead12a36e6eb2693b1995f2a2ac57647938d75b9a544efd482dd2a753c86c4a1f3b547898d5791)
(pk 9 27 0xaa92a7ebb04c45d643d7936af1b5c9ee4fcbca7c716800e579b1afdbe5896193e1b7f025c78527e854992a115ca7efdd3d9f318af6b84aa24347c7503a4a83524a6c69af9bafbf624a22b967c11f9639ee2927bb0e6d5ea716ca611734a8d9c85af8bc3577d5cc9eb8a4ab926964dd31af9294935d2609fecd38ff31ecaf5eb124a4b178dae4f69792bb1ac34fc1bfda9ec9b0319e7c1ee7336c0d1f2bdd97613c93e65dd7e78ae1b2ab5daca59e9f881b3e7b9289d7ac482e14a495d5e7344ca85ed3f926cf26bc571b439124e9795f9ee6fd19f579cb58aee7818269fb150a224d937c94fdc295fac75c899635996bc9bd710ad72f28f93697947d0a44bb5aeb14167ad9a9575c668fbf9df25e50e0b8d73fa3fc94e4a366533b965a3288ca6979cf2bc3ee932a069b5448921f4ab12adc626a17cfb5dce49bb5551f4296c24f99aca66507270a2f6c64af5b267eeecb927e64abeb806ad69922867eaad3e83905f3c6994c8829443643abe489085ff257dd806dfab5ac56c895aa5bffd47c32d6b3c96018444391575fa2da8b1d3d9566f)))))
(br 81
(br 172
(pk 9 31 0x2881d2aee9be2daaa9d2283439cc0e3333b8adce7bf02a5692656d9bd3f0b6cc5ceaaa748a92afcfddd81db62eb3e833426f43f580bf27375e397682c0516a0f9618f494a8292c225277e50b966f01f9aefb457ef735cad76e66855486db41a9dda2da99cd7266b5ced9b563b36fba514f8ad5b67a0bada4c7150a6de7ceb739ba7754d1f0ce7e342b25362bcf896a64dcfc9fb7d1e5b39b6e74f9550198b8e2b75b3e9f8396457fb30ff596d0995406cfa151e1badd3f95082c450ae6de75b1dee7595bf6e607556d90ddf3dc5acf0add29efd6dfa3d0bda76ce8f6df26eb8a4f32dc382db5ccaadb6ee8818eca69fd197906019adb169b6df245ef290147b9d54d0adc82d497d2469ceb4d3422f63b2859a26eeb8cff6a54fdb7dd98e98c2e3f7d70e2b33a0d0ea7555336ca3c4df53a45065308aaa189a6eb6c05f951844db6f28cc4a6ed5b7966dbb5ee1ee719a432f5d8cc5a5307c6169dad34d4b5531b298eece6867367023a60e6be394f1f21f88ad0e037f)
(br 188
(br 169
(pk 8 25 0x519f826751ef06c35252a6be319dfc4319c88f71b01cf702e13f7b9d7b409b522b246949f04c917b67dae7f19d794e03a1abc37652bcce49b1846ec3fab95e4f514bc8ba098cef7eb066753d43602ecf768269b13d8f98b6339941134a88cd0c24d5f490892567c6d0ae5b5ccfbb293de3e57eb737ea8a9d8929b576cf32a6c5b10d5f86cdddf3af5cd72bb3d4ef72bcb5f20de7e8f8ccf93dce59f2f)
(pk 9 28 0x28946625e7d5735dee8301729a3e75d78e48935246c1b4d9727ac9baf7257eac0e54d747ec4dba22b9292334a8bcf7448eceb631c9088b67be792df205b491b31912cf98c6e545e251311bb15d775e15fe5fc9306c5ef70bccce4917694c221b19b961796db67bb5c96f903a9096ed1b3b5ee63e59fc07bb08cb64ad119a62eb6a06cef95dd367c8b5c2f7bb7ec617839cbf4feeb871550ca4937ad31768371fa73ac5eedef9db061110e1dcb07263e525b5126fc8abda174afc1cfd4fb968f85e5b1de372ac192d447afceb8b9077c86b0ba0f92ddfd701cb6ed1aa94f64dcd752bec036fdef4162ed94431b72cc52921b962dbf68f86eefb5cf6cdcbc63af4b5114fc9760734d5cf643512a8dc534ed79b2364028dc281f7b4eac5eb6321f06736a286a789201dadd86d3433056cbee4f5a6253c5e950de0c6a5afb196f772210e6cb65d85fd6f541734e1442f6e799f1f262ed67a55b64d0988ca6434385e87a486e8f72b1f10ca78f96c98f58c6d245ac980b14f14a4c3825eb6b8affbcb033b63e1d526390723e533fc2abf3))
(br 152
(pk 7 23 0x18f4e2f3d95f3ec50b755fb1bd93c7fda0c9609a8b962f21a6e321f61857c9bfbac07af31bdc53494eeca835494ae9f8ec738c4437c5b6bb12497f6af088cc91179fd9f445351431a8392aafcc3b0bcc74de369c24f179877729521f20b42cc56f35dee2ba4a3675a542f39f9)
(br 176
(pk 6 15 0x75aec73edaca4a27dd8c367d01ced0bf1b55eefd7109b3dde53a6f9eea2020338bd95799c69e16c9abba798ccc635ce55eca7f58b4932cb6d3e16bde9c73a780e034eaa9bc9f7f)
(pk 9 29 0x12225aa8f8b45b24dde456c5a854fca76fb4cab8cc7fd5c98f8931d0f947f520b6fe9e36fad3e1c85b1245adfb3c256348b96659d430b6a74b0ada74372c660393e9332bb472d437cdba7d571019543307768b5ee3aff69fa1df23967c957b9d6e74f3be25624369287aaf0db9a62098725d888d78bdf31afc8ec369d1f69e597b87bf3bbe099694a2a4bbe967c8f71b053f61608a15d6a27bbf40eaf01d0d1f16cf4db26935ee0f0b83be5b5c5b8f19f6a35af4177ca15351f7bd1e7bd349459730da754f7bc964324d9f3af6dfb49572d3429058eff53e47a04af6f9f2bb1eb9bde5a21653199cabd2a3d0895fccd71ea4a29a7c1336deefd0dc832d8f70735d8db203a1d501c3953d261ebddfa25dc9ef1c439cb9826d79113e1946e74fd7b978134390c5b4c45ec70be55fb1ef9117b181c92f685eca0bd5ec686f721def1674cb60732a45c63e42abd352ccfa3eaf1c94d310bd765337d49c7737b072866537cb69c12553fb798b5f0dcc5d742994af396389357fecc7c48731f3ac1c099cc461d9f7f57)))))
(br 96
(br 124
(pk 8 25 0x5f62199ab34a749f5f500eae544ff664df0e9a0f4dec713a741f9cbee159b8acf7bea55346e39d5b28ed5695a33b5550a7bc421b57dc893b4ba9d4d774ca6719a158f87f18b255a740a4610c1ccaad02a627b41f017198da5db4432526f687acb4e15f19a5bf1c994abdbae096da1d6e627ed0dd4ebb566f7746676ab8ae14bafce4461eb38cf4496c7a78214286ed74e8afbf562753ca7a58aed79a15fb6c40721bb5a9efa729638d98e43d3d0a439919b3719252bb0dcd6a31f)
(br 220
(br 172
(pk 7 24 0xf9569b5cbba536295fa3ec71d3dadb67f3159d9ee333be20fbfcd54768fbb4f7a237e9cdb07398150c98b1df262f337d5c029d3db96dfafb37b1d94aac7ef398ea7b5b40abb639bc273d9efd62bb90092cc7ae6766f0b8f7f7cec9d8e6f7ca69a26ed77daed31d56d00ead4c491d8151e0cfba961cd785c03b754d74ddacb1e22b85)
(br 110
(pk 5 21 0xd6723d04d344ef79bf961ee1bbabecadb7e39677721c813dcf6d443e96300d19cbe7)
(pk 9 28 0x13e2a9386dce9e7ece47d48fad28b29edef2881073fb5380ed89632d3a1b966d90c1c1b579e87b1f0afda6f5db7e3d58a3e6783bdc072aedf3dfb5ef47dcb3d9be1c6501f6dbf34b96fdb19bf0b9661b2ba8ced6fc378ccfc1adc0e0dbdcce67ccd0a2bc38d6d06b72976dac06fb6cd3f0092487c86871aca53b6da17143b21f7e3353c86db5dbe586c54298eaf725f528bb51ef784e1b0ce7ed6761df2d8ac337edf396caa4bf624b3e8729b967685d86df994d6c5735f609a941b75be58ee599586a209e1f076dbed038737dba53e7cb981072cb4f0f752ab61c9e9eda865ed61a146632c2ca68f42e32e304a7a8f9b7067595a72ef27b6fd1f21ba5bee5a9fce0da6a85d06a24ebf3694d6c7d55adfb9c74d5138f55ae68739d714d769d1a4ae836dadd5d0e4e315e3e9d7ca1a691263d7318f594279947a13d1a788f9eefca2a313f2c2e8b765eb3dcab359ee592c3dd720b5d9cf8c3947cec65a7ed21c860eaa639635925757aec7a8714d3e055b86eaa6ab53a7375eb947e4c79b99ba6ab58cd4adbeaaa3b6dc19f30a4180bf2cfda15d6275cac90db4df23b4df6b5ab)))
(br 188
(br 165
(pk 6 19 0x1db36ed6b2ad11082a692f2cac632d38675c4fc7c9be898f404c1674e7358880a4661f3920a744cb5134300b45ae662b9950b8e48ec674f)
(br 123
(pk 5 16 0x53330e4dc9f1eaba144385d4eb337f3452bb79c1b650f4428929e54edd751)
(pk 9 25 0x13f10ceae710edc08cff1875db0283914bcdadfb4c4362757b9c43db6a43c190f9b8cb51a790edba71af9651b139f5c1d5ab282372179ac7a870edab3ea77386fb4e72ba21f3ddb3b46d3572dfbf4edc65c804f7965884cb97b7bc1b768eab34bc9db0e1ec1b3719b960155737ec2836bb9ab96b12f2652a17a5e4667aa35db1828d4e6320efd4d72d728642bbe206ab4f19f214f41e9c3d5d864afa3c3e0dcbcb283a84ca5a227e52eb84ae75ca15ce62ae1a73f14a37e718fb46657ed332187f1edd1355cbf48385cb973a1772d0f95b34cfa8907d651b92a3578cc7a2b63a87543fcd349f80b115bb58a2d63d1aefba186b513ab9c46392c6b76509dd6e5a0cafcd53572b773637ea17a787aa251db5ba1e9ca3044e587c0589d35cc863689066caa4938f4222f730721f4d13f5134186d3f28e063594c49850ddcb14fb54f5385e97909d94a6854c5cb41f39db620819399f2f2432ba62e621f3d3af9c1b7b94fbb7ea1728f2c436514f210145e86853e9ad9eeb3283822cfd1944a2426558d3ed8b9544c66cddae1caa739d46b5c9eecf881a8c5edf9efb46b85ccdda9fa66bbd79b)))
(pk 8 22 0x13112bbc8cd3a09a54c73b2b6f93baae04f1457b918a9f43e75b7a144be64aa3ef64d9da2f6bcfd2a7c84ceb4347d3ae6071ac5afa3ee6db5727e662be28756f5ca161ce6bb759bf7ba331434a43eeb1786e336819899cc4abea20627e07ba5f5e27efbca8f6c12bda55724e579179363bb9f6b3c92f2731e1f038d70e262255727f7daec3b6f04bcc9bf94280b46a627e5e077158a5475c3eda8a15dd63845466f13a3ef7))))
(br 120
(pk 0 0 0x0)
(br 86
(br 172
(pk 9 28 0x5758c924b0895de79b8d3a637d5758b1c9677bd6dd3aea26bc1f31f7c76a6c9b6516d5d39ae5db981d8ecf7771c2e217c6b141bb59bab415eba0f1d56b1480ca74315df600357225dd48a558bcd9e6735e9b899f1788cf57753f48a177384f28b5b9d0b83847625176aed8eeea7e249df276501dbc01f9b590cde9d21f5389d0bb18757ba7ee78339dd29f159cd5df22774a7ea3124e70bafb627e57eea54cf892a2afc22aa6f5c99f5cdf620609614959a8fb5c49bdc5c77c57071198fb497ae1bba562f947d9e83e8bbbabec7af1df8e5a3e6b511d56e1b9df27566dbe54f06075d84e57c705137ae4d9db9f8333ef91c9c65502d4e6b96c665c9e605eafa60e58c1701f3c56956bc7c570a4d2755d06cf41747c66b962a15ee4d6befcdf0e3581324fbe82e03ed90ee717428afe408c7e9d548fbbe8623e27e625e0503926eea2e855c9bd8f8d53)
(br 188
(br 114
(pk 7 22 0x181bedbdd85fdacdd5c832e92d1f72d34aad62a92d5d361700ef52d8aab7ed42e4915c07e7911afe41b489eab964db5f24cf97d112e7cebb39c3611199426ba30b96b57aa08cfcf731a34a738c85d89271373aad26df4966711948dced73aa8b6b7b139be49744fd6321f20b224ef42ea307c9b2b86ed11ee6b3d4c5f203f5adc273ef6813588d80e4f5d8375135f325b5)
(br 118
(pk 8 23 0x15e27115577c076b2af69a629b6a9a513e250d6a9eaaf27c0e5204c452a2d873a6e5c18d76267c93651469ea0773efb4c2209bac0f82283296931843072f35d1429135164d3f1984536e657e19489a9215ac3942df642d88cae844604d9f73a14ca520e63506099a512af02696045acaeefa0c86bb17badcf3cf485290387254964c85113d09ebc27c575adc52615724d7993cd3a3)
(pk 9 27 0x28d50d8f45b1392d5a2195ed4a5544942852d453365b0b64e10d5c9603e24bf6853aa8cabd634c6c039cb575b29ccd6885e73eeca3aa1546c469515ba17575fa27634d94a1546b15d9ce8526eed35949b2bbad544958a8d45efdfa706eb73394c65c6a24b08b96e66941a243d6a9973c7bc1cd2cf705adc9f16d72272244958a6b180f068f88d5ad676b19a65b35a8fc8c735d63d1d4d2392f30d8e4f559add9f33f362b81f2dd074c4ed448073d11b28d73ce62952b372d7c3d82e395282f2c35f656d72206d034174db120980fb1534d25265af3995e3e1c86b6bcda6a2693adc94afd5e520e319eb28226a20eb92256ecf96ea3e65b24e68734844fb66fd6c2f02f29bcc3767a626b33ca63e26f3b331d10e6bc920e4c3e6f5b2f18ce6bd9e248d5ad310931f51ad0e7e44d83a894aed14ae78c3593c136a8e79ced206f4e3e34b3e0b94e099a7e49c55d3569a7eb6a7a391)))
(pk 8 31 0x35a6d7d95b1b53ddd294fd72537ec66eb1eede877c9a8f58e31e39bcaf662bf315e146a0321b0ca31e8d3571cb0cca52366726cafcd0a39c290f84f2a52ad08aad9966a6af15f6c39871a94ccf8d937ac4eaf43cfe9c390aef7a369b1c87173ac0da7eb358a0dcdc55eab4eaea342b961ef1aca2b96c6bb63df5d9e8bae497ce3acf5868529299afb6e6ee95b7ed722519d7f678a1eb1c1b7cb1c40d7da6d0b517769c4e53cfc09ab66f3d8f553d98579cab89f0caf0e4e3be45af881bba09a9efd5a94f0ac50c7395751dc986af5314f66a3e693)))
(br 114
(pk 8 21 0x27e9619b6d10da44a53b7894a3c1bbdd768fbf41bb29ac08a59ee4f9beba6542c9b7f4786c65a1d1e52913298f7b3ed7eac6a9471c53ce4fce2f72e4662f758c9eaf6949f33a1c1b43e5f76d6b087dea3d489dd852d61bbb4f7910f7ed2e8d5c7969b8c3ef339b5837c5646beb15dd99f4f89f870ff466ade71324d9ec9f5271c7071589f3adcc5e910db588cef73a3cb2a6a956c4553ec64ac7f4494a52c6b03a6accf766e77f183)
(br 84
(pk 7 25 0x721b0a6af3739de23679cd5b3cf6cfbfba49f17bb41dfa1b8560e03b58b5f67cae9c8498f7191398f71b53cad624f88f6c41f1e58929593eb2ebaf13f4e2b650ee8964a466a2eb73989314fc779c8ac45ceece76d31aa224c26a79ecff8e25b881cf75153995dade72d0624a0e249728f4fd065201d520ff465a739a4688eb04d4e49472becadb1233619ef9abb3)
(br 122
(pk 6 15 0xcb44aca6bb34b9a0c51d39125b9627dadbf22edf88c1b733d9eeb327d5d9ee0b00c0adb076371)
(pk 9 29 0xacae69d3cca7d32e693e672b27c135986c5dd319619bca4e700e6c72a3076d88c376358acd5154aaa60f87f53172b089aa654d99cd6d05d1726feb67bc0eae69b19962334b3c9209e4b5da2ea44bd31988cd642e59547f074db3e899e07db1946e2b5126e83e87594d10b1b3db652165950f8d25937749adb6eafec886f17a1677b9c0a69cdaa7d36f19a40ecf1bec5fa0d657ab174f92dcb8326821527b512ec6e4fb29a7067f6343d38d7bf0ca0e3c4b06dfd669f93773b969b0dcca8304b6476a7e20dd1e67f127c2f876fcfe63d14d38f69ae3e679b60e7bdc644077f224423ed110fc4cb34bb71248519baca537480efe212249fc671b28b85ebb63b10fda774d51976d0b5893e7f4e26cf6ff4c517191637b84969a16416b15758c9afe4fa8a2ecfed1fc497e83ff1ed5cacb9c779e569676c7803e34cf227367f17e93e25bf9db6210d38e39edf9f51efd3dcce4f8854e5507c6a46dd53ad4b0d5ea2fd24c929dadee74bca9cfa4f9541e0c0505fc4c86cadbf32b6d0b69aed1ea3cb1bd2a87292424fc7cb232e45722358a8ce30e56d345db649922b132d52a83bf5664f8e3cce38dfc63331ed7df)))))))))
(br 171
(br 96
(br 84
(pk 7 19 0x216fa74ca4351c6509b452bddc4648723b2980adacfb9b15861a7134a01cedbf0ee7e52b5c6481a04327884c02f6219edfb7f1cf88558a39b327eb3479edce3d359fddaa457ab86ca6e706d3cc51da7e3945135b57d9723d7b82f21cd98730b9b74f37efe5201c3aa09)
(br 172
(pk 8 24 0x53fa2a70495cad844a217cfd4ef7428136b2fbcf0f7a2861bdee0e04d0f9947b8bd36651a5a3db17d8125879b7c5cc2f314b9157595dfb2fb56c1ae685db3fd1c2bf1128afc9f9bdcdfb4284674fe9881c8621a9592a745a8995c4a50a6d75feae215458340f07c09bddec6288628f455b0171197b4dfb68b07825476484a62bd8aefe73beab92700993937c545c0dbea34a768bf6d0a4edf65f6b689451dba32bf36d2cb96304547dfb8b3e2781ca57b53)
(pk 9 27 0x1b6429266d9d90c49f13d8e5779f1983dc14ce767b1cacddb44a4abbf467f187bcdb9d4715fabbbe85db3393f12475af26eec663279fcf0efe49fa9868a6bb5151ca79995dc454089d835bf5d9db0a069c866cb3badeeb292c99d5fa9b04fec67869662bccd63ba6f05e487c3ba3b66b4581c8621f179c946a453b17cada0228d3db6774ae1bafab9d46a3aec2bda01659b78ca783947ae06f30561467ecdfb379c85d525ee93aa194bdfab5ca48958933abd8c863db582b760aa4caaa5e481524c13466664c34a4baff6e6b6bf8dfbfabdcceb2f3d054a54715c0e43a73d9fc0dfd70c7faa1b7f652956656cdf4d9bfd721ab8f6da51ecbc390227ddd224c340d3b29f5a552bed876179290d7670a1bf00ab8d29fd4f4982487547f3d64ca6115db123d9794837f514949bf520b77486db42aed5a522f9f8af878a054570d1381f6c07bea853f855a39ee930afb61a51fe42515c9cf267e72521de18aa778a297b1efc4ed09b9)))
(br 101
(br 124
(pk 8 22 0xc49c9bddd178c772af0dabbac9d42e7c42ab83c8e3f603c33ac0e4e03deccfe34667f4c2f1a075e129264b42e99955aaa3587d3c276a4bb3e1b61e3417dcdd8a7e7d86eb5792d8d7ec35cccdccf8569b9a8d722f321c71995568c7bb92584a270ce5c2fc3e6270c3631abbf69b11d87cc11633273b5758a8ae11179899b127e485709b963759bc47578d2a15860d5f78a510cf1a44d623829719c88f8a07d3cc506d795f7226e3e26347d9f5532f39c7b4aad76354e4300dc44fcc37f147d9f1bb3)
(br 187
(pk 8 24 0xf92c994fc6953623855c59fe349fab8cf86d1865641ebd1c9bed727f8d51bdc7bb3e363653048cda06117eaa78ec72f957acb0d3f732b85b07193d69c089ec1b9f61f3525b9abd86c5598c865eede6343a86f585727e7252e6b6aca6d4f618eca7a6ca7d9d57397acfac8ce8c671ad7150268f866e89a6f0f81e5b67b9809e4c768f948e5c94541bf90262db9b3cafe48b273f5e0882786078e4d41265618d60f33709018cbfa07d69472276d380307a921ce8f24d75735c6b74d98fb4df7153a3ef733ec6b7875eb97)
(pk 9 28 0xcf8d2bbaeb1af2e39139be19d9ae614a53f33eb9069ab9acc3ee1537cecb321e29dd5b53f079bec5321973b273ed0ce8c65bb4e9ee74a0b62363c2a01884a54c2eb72e095966f8c4994c49f6a9cef9a538782a0e29c7cdf218a754e2c5e6428cfc2e3138af8ae64ff1a29c7cc6f77590a391515614eecc710cec5dac575ba4cfc7bbab27ae3539ce690ce20e0f47edc33e1f64d94a71cdd8b3da11c545b2183dcc1a7bb15726537c6666920eda91e3b530795d0aa311dd6151db375907b53787dc7551a15bf77c8744c76230e5dbe489be128f8851cd9a8d36b71d75c850707edec738d66c52b89d4f33650e50a3b5c9beaf6195d464794e6d6413da7ed4fbb1af44ca0b1378a2aa4c0ee6ae1985399bf1ac48e423868ae9fdc809fd56d2b68f681b895c33721bfad3fc68221af600a4c3962436cc59c29bd36c486d5ec30895e739f1d6c69919b886d8957b0d9f1c9a52c89c9daac31be9e8f14f1768130ab36241a7633e14f62bdece4ad872047b07739729e7b048e4aec4abd6436c687dd7697a36b)))
(br 91
(br 105
(pk 8 28 0x22eefa74373390c7638f305f2e3b3ed495ca7917db2dd01093a77e2be313e29d7359628f75753d3f6a21bbe6b54914983c43a708db607c8a9e67a22478922f75daaa8a9ff47ba899c12bb079bfe31f1a854ef2c995145c934eaab7fae012c8265f557ea797966edfa5de3582def10e3e4de20bcdd244ae6a2a371b6192f156347c466f4df7cfa53d9c2f6fe88ae33d1ccd94e6a76983d54a6ed1cc5e52abce54645ae65b30ce00ea8bdd65537491a34ba1594cb04b3dadad220d37b9ca55c86e6521aaa1472a71edea556ac637eae0de6324d3f7b5ce6a52e35a45aea721b3ecc53863553d9ec7c461a1967c5463910c2427d3c1b8781f4457190dbaf8ba11328e586eb51b395718a886a75507835ae6a037f)
(pk 9 27 0x12ed6df8847f8faf48fd104cf732d9f5d892bd734c73cde4d35884cf8c29cf5e9df8ffec11d7a77acf3c12b1125cead98dd62a279cca667588089e7d59d13df891e3738b519ec6f780abca53544a24f0dc7f9d28b7f6826768438dee0e5c4a40b938f98dac6793f6a279cb4d46ce443fc89f442df83564a4c6a22799d64d4faebe247dbce3ce8b86ffa768de59bd9ab1119f58ea8039ec635e28628eed350dc4f66ea3739bf8aaa74a3bb4bc133df6cb2527aa7446db29bf5bf02a923f8dc42bb631fdac3ceb3265ccbe06b128cd92f7a51b23df9cdfb894755fca2de016351a3714917b1f698dacef7e9fc039bacb9da87fa2fa31978497b1fd72cc373dd54420190c1e02dba70370dda700cbddaa481367f1866fafd8760f57d98d3bd768899f4ea0ddc6d603f1ce9363de7eec010dc3ca7db63353b6cc36de71513383c5f4f0bc8675b6d361bf6b1a75aebb1565))
(br 164
(pk 9 27 0x3f432d63a8d74938f3378a06a49c94e1ce39d38cd93b8651091c4d7351e7103d10ddc617feab5a665094c6a42f15dad4547ae1ecca5f220bd3af664eeabdbce26f430e5462fdb0bd3a6b099c43716d440d32962bbe413774866261b7e88e6f57a8d9dc8c4d7d8e4f66d87b0d17730b5f43094edb37250496722512cc1c1e5b275a87a46917b61a3dc4a173ae536db06fd2fd88c368d41c7558824ce0f51d71441e1bd70288d4e6b96d2c9153245174e99365598263e2a6336f3ce99a433f5911c73c86d78f9443cefd3bf616c24a38398e8c7b630384c2596d9e77c780eed1c8726480c416b961f24d5e12989bf6eebac2a09e18f98534e3e7416e690ec402d1cf6077686ccfc6eeb0ccf6aca258f4034786c13078eaa481c82ccf9d53b12178eb46339b0e4361cd255e23989d9e7c2f2cd44d7dc446bd35c2a5d33f9b9bca31eeeac4ed523237b5c91a334b13efe922a2b3a71d281e8bf62104ac4b1db0f26c7c392489e8cbbb9ef7)
(br 172
(pk 8 23 0x1458c8e0adc8163cd64fc4c7d214f8a580df5dec0fcce64b12d4e4409857d79bc51d39f6226f5c3d3a629fab8857186e77e89deca26e894c06734339996a85c4e8eada9257e1281b3f51bacbc33d1783ef90395b14ec7880624b4ccf650dd8a0f4edf60b7358d2247f5c8fb144947df67158b585bd331bf603550786e86ebafbec69fa45af4424e23d1799dee14e444728c7c0e77c3ccb4f091a2f61bac4cfb2afb0a65ee71f34d0ce78cf7149955a534fc97c69ccf98a5eeb519aeeebf6efb3fd256be6f451313aa3b15951774b1306a14cfa76fb2fb28d89a2f721a55182f573f52384f729fab68506e6d1470706a145b73bb427758353f1194a8dd2916545e9e1780c06d14fd4e9615c1c2a8555118254957562c6f72e4f7290abf64b13f1db)
(pk 8 23 0x1b7452d3c6882d5e6b04b5ded3653969487c626bec8e27288cd552645c0d91a794e6535b5e3cdba416cf35aeda06aaa490f926726d963af7231a0d24f3e073be4eb935f11267587a57ec9aed49fd433099fac294e6a2aca6bb163dcc7edaf138d19c5ee62886a7fd4bced1ef5e079b1adc85e1a2e71a0d513908ebb0a99311dfaa8e3d0fb9931e88ef7c69adae1ef4e87cce9b7362ae55ef6ae5776bac376786c751ee8b294e5e8fabc8f81d4c85d71495797c885f55cc91c510a238695ee40cce71b988e2aebe2a89bd266b95435aca495ddd7eacfb89cded0f91731343b3))))))
(br 101
(br 181
(br 152
(pk 8 22 0x3893786b695a1abefd7d83a36ac2502a7e29c614a456dec98e4572f1bc441a088e4a16c9ada3960649493429899bef6314e6bc3fb595af534279115eb9a6766f989495c5933d844890699836572938a33c69ae6270c448bd58ed0a113dabc662a6b926ae3935c5692c306abc86fd2c167a85507e456d0bf8906d71cc295e43d315ca6fa8577b7eae38d1edbe2b56c7685cb89bc342d6e2d37cd6498752b9e1395b5c0e9b578e5c5dae73d84f0a0d08add8deb)
(br 124
(pk 8 25 0x9777dec7b6f0d8355a03258747d856a493abc7b1d47dfb15c6c57970873c860d39518c95eba8c37ebcd5166eeeae26139683b6d42c6bc78a8f58f86b0f0719108f50928ff59e296a80e87bf23c8fad911aef502b2ed74b3193bba6bc42b6b0481c648d2a9d5403efd0cc5858add78eddfc7d5a6fefb03c6c7bb687546854ba474c8f0790e2207994bc8242525e6148f2381e6a69abd515efc856f0852344098f8cf7aa71688fb493b54d61badc960d0e8ca454e7abbfda2be30af4d1f2b6c68f539964b4394a950ab3773af40651af4dee72b6877ed0a0399e34f)
(br 110
(pk 7 19 0x14a7a8a73da8546bfb294bca587b6b53bad5b8d0bdbc5a56d64eb038b4130a9915f82c6b2b939fb4f09e542d1af3729564ec19154b8841a9ab227a335cd7138bdea6b7ec5b8c29adc54fdb55902746072b6a78b44efd41b49)
(pk 9 30 0xdae011ac89a16c5618366c3a272b84e7253bae331dbbb1e01358d7bfd359679a68f13af48fcf4188c0e6b6e0b2ca3d6dd79112d9e073501079257eaa9ac8f018ed49dd2bb26077eb3c2b1f1371eaf227a1718d8f51834afae2bf8c910747cd76b7ed683d96c87272f33adc914b3f6558c0f4e0b6650cac6f0bc85c85f7e29aac48e49b49e9bf58cded60d84f0ec6397ec5e9533b9da854572c16d487c675c23a71a86886dfada56d2a528551f3b3c4ddb4635e79694e2d24a7b1d8742f3224d2a150dbf5554ec684ac4a16239250ea5c0342a8c768309acb7c1799550eb18d136b7e9a83c0f33b82d6eed67d3824af4940e8f959bf4f30c4e56d6d09d3695395925fac09888c3972f3f78d15b0ee2813c34045a8fb5c469519fed8188e6f42b1493044741197324d8ca552e11774eb09ab87b01d18099be9b48b78032f21a5e4541bcb67794aa319a5dae91759789c036185e2b9929844935189f1368d79e04c541569a447497ad55074e5595432fd51b7d4e69c88ded5da2da7d1))))
(br 84
(pk 0 0 0x0)
(br 176
(br 183
(pk 8 21 0x33cbb26ccd2408e649d5f8c5248e29a71f70b58d370cce972f72929ba798ca6d030d88eaf0ca7cbce5b180b8452f20916d22238f772df89fd75633f895b4f32da60974ae5ce6f8b523fa02559dfb9b219559bee96b8e9931946d8ca6239beb30b0f7b24982657546320b48b8875af3f759262d392fb26c5ef632f7401c2d7232e78f7de40e4ddda299d16d226f9366f8bce42f2be3dee57a6cee5d4fb75174b4ccffd0285b764f9449ca37b4efc891f093ba030241c2887b29ea8f34aec0fbf20b8b75c97948a162704dfa0f67889a74eaa13b5d5aa7a3eeef17f)
(br 157
(pk 7 21 0x16f2a5ea7965ac2f6bab0269fa9248dc8da53c0b265b9ee892b64dbd96788f7392c4cc9f9ee56c984f957770f92ac3e85ac8e5c5faae08addf40f04e781322564b0337a6ddd37dd7cd664d64deebe6fbba9b35e359e7d08f59d22bd735b3dc54c85b8a54893d9947559670cc4edc9ed4f1133dd6497b3d38989f1f)
(pk 9 30 0xd76452665948b1ad7169727bb2656b2d77b1594992630037b52ad9787b9b0eb6654b27bd69644401f2c9517b7c9b37c6b02e1123e6b33026e4a26b2b4abdc3322589bf931eceee7d1ea7607daeb12bda69b5d78f66b47d4eeb37dea1adfc1cd3e5d3c624254f5785f937e8334f1d1625b6b9ad6eaa3d9d4caac9be5b181326a79ebc41ee9cfa3d1f27cfeed3299ffaad340e44efab62d33e6fd785e48d3bdc37c5a4977ec4dc89be4bae11c658ddd579fcf556b5f88b1e2d7028b59ea415e3c1efead3dcdf1fddd568c95f51a500cc95b29e5a48a974a9f4c47cca9163a767ae43a48d3daee2043791ddad731bf87463fd5ae6bbf926ad168ff5f9f1bfd27b8ff737131c644ca0e5c92a654ec685592eea994f640b69efee5b3c07d3c5ee59afdbadafab188e01b286fa7c7cb1ad0394f2d8ff4e527e803ad5cd93be7f299100bebab0bd0a9b29ae4df1695c494696cd5272e5d67f390f7a71ef544e3dec99fe23dd26359c83b2f973896949561cbf872df1b)))
(br 177
(pk 8 20 0xb73bb135c550e49849d8b58e84761229c27a61dd526acdfc3bb90265a4ba6c3409ab29edf01a744e6c663b098545e640d8f6ac09fc74fd89c96e24954ec9a5c2a04efe83e3abed4e0937d0e66e58b41a72088662a2706acfac1b59bacfe9bc318ecc4e4987f63422026f9ec74e4928aa93bec123b75b96199fc12391d50b6b9be4949306a6c772e1983c1a278ed8cfde5e4cc53fab1599f9)
(br 179
(pk 8 26 0x1cab9984ab976973ae624ac753f15b1968fecf72509217fa9dfe23de19da57cee9066ae9c8f6ba98fe16ddbf223989abc57369f8551ea7298b5c69204757619e4cfff52f29e1d53b7c3a9497cab494c491d4eed5f50e881a92add2129af72b6807f524a298ccd6076bf1125858fea4a7ee91d46615c3155ac73a630fd3a91c55fac56f729e83e23a7ec3290175925c51acb4dfb319f1274f1978948ce9c2a12b14ec67ecc6557cb)
(pk 9 43 0x150d666acc9e4c69b4f93a825c94e5e4cf9169ad4cf700d53b19cbaf8e482653f92910ffb9773afb02baf8e4826333f62bf24490be25a625a9634df7e8b54e7f7b38aba9e7ba92c55cb265e1f3cb4b9c5ae923d9987ddd7de48bccfc394c440f63b31948e1be524a62a33f917bf4a42f870e52d89068e84b0feaff609fc86634dae4a44accc49d41d8311c56098b61159a98725e126730eb706ca8473b61a7eaf015e32eaa3371556b8a9d8959afae196d529fae52a1da9c098434fc71a635ad0b628d7129c874e2397f14eaf089da4a074e558d89b56206971ecbc7617b8c39ee2385a361d224934fcdf61fea15b5b120942dfa2f598123a9716ca40e19e223adc761fccc3b0d3f57e7835f15eaa81daecf87ddda95224ca4a8aa8a9e4aa9eade482bcb35e9264226fb26afeb))))))
(br 96
(br 165
(pk 0 0 0x0)
(br 176
(br 143
(pk 6 18 0x855ba4ede7539be1b42d54498125fda2bb5f89843a6556fac4abae4dc1906edb913f2f3b66c498beace9bf859568ba44df6a0d44354fb60a9be9b39)
(br 157
(pk 8 25 0x988ed7f07a7ea706f1f2f19832334abd8a40554bd72cf651fc44092995b5c547681d94d2e599c12111edadaeda5274c91721a499c87b0ddc7dabeae5a3ea50d6a452f7f6825ae9b8a6396f8735a1920568f8185e3713e0e2984c98fad88c8593fae2b09078ca4fd381a9b89339db36cfe2f3f857babd2858195d2a4af5b1a9fb49336d40ca73333993ebe4494ea633c7dcb15849bf4f0d6db3204f89881867bac4892b924c72a7f1)
(pk 8 27 0x5609c5e98f5b2d13494d064fa171a62ba8995cbee176cdf07d65178ed5a9e9e53dfc720dcbd7d7b29f68de95c604efa6f8844fa213034a7ab0886c2a2f1ca0db7cb1bf1f07d335250ba0d5e6d97f59a4366df3299d78ced8f8388f109bd3172cdf74a7efd47603da3fb966554721209f96832937b9b3d4fc5720a7edcfb2ac4bd27e3e58bf9c73c29f6e99db72aa47cc98d5fd6e629e1b5529f6b9ab38c181ea7b188cfe67551cb9d11d2bded759a58d062be58cd54721253dbf34e9568e4640554ac57db2adc8fadf06dfc2bae196d994aecf511d49c9a5e13918ec66dd6c2219bec09a3fcc85d9c85efa9b6ed4dcdfbfab03c7d5bf126a84edf0cb1314c0d5f6663b088bd3fb939f12a90bab1b1bfaa1b3dc2c6f73396b)))
(br 167
(pk 7 26 0xd61b77e49bbc80a9cce4c5f472c321b6d5c3eeb6bba628fa676b625ae439b126133b40e1b48942a9daf663b7136e540937f6069547ddd17b0d5c778a9b68476a4ff62b23e8643e2a2bbf559dc4cfd4aad6df)
(br 172
(pk 8 26 0x126ac56eeab8131662113141eed4d49bbb362fa392cfe3d6d5b17a6ba4c58f81efe17ce92f7e01bb291d8350aef212826eb262498277d56d269f40e03a180e46079080f7a7bc978c3493703b584875cf539ae437f12eda294de923ddd3ac12fee95f55124d3604db4871bf68d65706ba424eba3eb685443d35d93725a9443a911f17b17dc03dd67b8805c41352b5854d324847c0bd926bb71ed3b5fc021f7d96d23ef62ba5a0b8edbe3ba43568531306817937c1ac3e850fbb16fb76ba482e4d8eaa760682e9d1eb1ab84ae9768afdd1d8355b066addb498f1db)
(pk 9 32 0x1260898cfe098254e0f1081eec5281a46096341a18d7355989886b24ec39331261c8cdfa7643ea7a1dbe21823979676780b51dfa6fdfc220e4dfedac371375472cf2a9fd4a7bed3c4e2e76c7849a94fe8ba3dda85d1314af8d34aadb3da164dcfe52e7618e43ced51a726c72433b319476e9e24fa4fd6da5553c37017e8ae9c72857edb65e25e77eeb61a0cce9adb76a3d8d6d7490c24126acd0b1b3c5efdc561a16b6a9ee97394a554f6653f112a4c5fd06ae7686ea2c6ad35c56d74eb8ae3b41a1586430e5aa9dfa2f6f9385613d3f681daee26f8ed7a0d8f88fdfa9e15c678a2151cafd899b64c0305a4ccce50662c7ca78fbb0d5e0d0e78ada4184c5e2b888a517a89263509b3d36b6ba4dfc7d4f57b8bd8563321e283405826b68455ee3d66f9e87f436b8cdc50a55ed15866867ab315)))))
(br 143
(pk 6 22 0x3a5af36d37ea4466a3abac0c1e27dbc4967a3c6f8f8d76f74a6aab3c37b14182f91a26dbae546d839129567a0d1f58aed2e11e3c549103d38db074792656951b)
(br 188
(pk 7 15 0xe4f8374f76f336ea8cbdf47d9e8327dacbd8d4299d2a44b3c660d2bf5867f6b1f5b960941b5e62524544f972db0afb7ce7b77d4f47c82d4eca03848136bbb0bd4f0a88cfe0d42905b7edb6b8751fa255588a7655ba47c245598d10fb32df5173643601df673efcfe3fd3c6f51111ff9cd)
(pk 9 23 0x775496353f17623de423bd8ecf52b8f7d7e3e1323b6fbb9f514fc017b281b193f310e8c987412c6f6393d669799f6ddcf74f6853d56495d362fa380884f3e890bd7298e7936ce0eae2c68f83dbcf6a494cf52b912cf7d09f2f47ebcc6127baf6af6d94c66a38133b1b7a69f1cb1ac96f2259eafc04e16e28f8890be6ddd5d7e8fcb99c3b7d0bd5b2b8e46c3b17d905758bbabd748de7c910d53d3c3961e097b51c1308abfadcc2f4c4199ba48e7a74afc6f8f94f76ab35b6117ea4f8ecaf0be62cf913d615d9e662fa399eaf19b2822e62f27d0aafa79cb328dca9da27cb227f6d96ed0619a251e585e331f2445e93e5e04eec3768bb4ce72c6d94910947b7ec657b1bb7be0d825cdd68303b1b6d4522e5f13b62f2e77c9f10b3ec973a8bd228f83d62670dd1edd6c094deec97a38cbcfae01eec11eed96a9452a4fb9bb51ecf6353825c555fc32bb53a3ec74f15))))))))),
(br 217
(br 151
(br 113
(br 181
(pk 8 27 0x33c82469b2900b06d9a3eaf01ab9285593905469f718995d048a5f2e49c95dcac911d364d2f47d1e47deca42fedabf1cb3e2ad64bdebed896dd06a6c1308a62af24d4fb9649c89327fd9445f06a09ee9e31c0d7765c13294c486afb96dde92e536e917dfb47dc4b98241a3844835eafc11b3aef24dd4496b6ae48263ca9ec990d47598be1eee55e7223c2c574c44704d5e27c0c2b7b6f19bb5958e516e21fb26fd845ed2ba505667b953ba37ab5241afdafb42c22c0d5f8a036895fba55e859e8726f3423a08bbca6cf6e2c9bf64987e24ce4115788e5c3dcb9a53ba34afd84c50a0d1c57c508d8a25312b91a5e90be82411166e1f84a3a2ba5c831fa1822de5109f89be625137942aca7bf69b628f21f9730b0f225514b8df04a3b422b23d9e1)
(pk 9 30 0x94ad826778272c1aaa1ba0cde4751e5284784c129b26c52e4e5543ca943949b18475090435bc50b1566ac1acfca657bb8e5bccecf15c10be2e9cc22851e3a4311ff63394f4f04aa83c13570444b6f15ddf6db612a9e096342d9f11c667b33e132d44c21a4104aeea794cfdcfb9adc51e4d9c8adbdd2c53d1c708fc2b068cd66fdae4727bc2a48792f26c6704a547b037765c53e1a38351b914a11abbe0f0541a8b899c13866239f7390d6ca201b276d954f14aa7d98af1f0f593511694c9d7bb8d6c3c77ff562b97c592ac5609068bfb63434f29f6665e10bd84ae8e4bf48cf2bede2a6872b98f25c4a539b6adbc11ab4b8ff1c0d5b5c5fab125b5663f15b849667d3cd4695de76c9543e15e9e4729e0f5b5b73f2e54eee42c24af5302623bd801e5868f29527fb66d8fdce6dd1d1eaa3a06853f1293577481b4e090e9c8d607e3b16b94fc22d35793666b2445449351e508eecdc3e1251575394e6f19a99348a8bc704e7dc73eeff657bc9e9b36c8e6d84cb9528d6cc226c9a794f6b673bd99f2950865e5a9e08ca665921294aff5132ddce59966ab27))
(br 117
(pk 8 25 0x5716988da2fe72de55fa8fa342329658de1eaa25ff837a70863efd81b88d5558445e82b3458f2b715b7d10e74e9ddaab4b8ac7e5703f3ccb7fbf644c1dead6ea7579ac3c52658db360ae2dbd425bf104f1b84f2a226bee2e98f44de551fadf6c1b8689accafd87daa6c390de55bc2303ea39120f0fdf22de8dff22ea8840a35e78558b678da44d1f1d06e0df6d729763889996c99428fa2cd6678179c3a822310a6c2fdb86d7a8a41989c6d4ea954e2e836db807e698e0a0dbb65be7a8e3)
(br 169
(pk 7 21 0x61749dd5d631ac8ae76712e3e12f4c797f33ca7e58da338971f35079960a068f344af945bc7f9d25c6e35eb81be7a3ea227a3e0c77419878a3e8f37b5c1e47dfccf1b5ea2a8f209338cca55ec60d1af968f8fea28ae7013973b9e463974f1e5ce330da3945d5d4eb3733a9e6b06ba4679e3c9dd9b86d014e99c67e59186bcf5267a8a6dc65c1eff3795f21)
(br 123
(pk 5 12 0xaa658bea37adc52d3af929d3aee42e090b069fd2e23a0873f3661ca98c32a12611d)
(br 97
(pk 7 21 0x209bc2859302d4f54ebe46a66e761f5748ecc8d7ab54e8156e571ebfe29aba07d442763cd8b3fc1ff328789ceb70f1c60d38b3d72699add4e9f877a4cf96fcd4e332f1ac3f73a9ccf0601555173b88240a8317a9d3a45cf1fea5290950b7381446f780f9075c1b6687e6851767a0ddc6fdb)
(br 101
(pk 9 28 0x11305443f51a098ac8e8f7382403ea61d3beceff1fcf6835715f5c9cb339abe06c50161ecace43a337efe47cab0eadd936104b9cbc1ae093a91589ddc13ab19ba4370749e1d7e944dd7d8a7b5f602cd79f08ed77f98987e571c8eac509d42b764c5f5e138881183766799cc7ae9ac013567269ad5dcf39c6dd339cbbcf0d32602d8ea495c1b2e0d61b5f246ad961d6885647fb269ae7ca29a122b9aeb84bd9ab32daea4e69708d9e11b3b266b5dca2635b255e59e0645269df9604b4233d8191b2c57e98e58e3b8ff9f56671feecd3e6c9f38d75a0479c832ea4416ab3d70cd845ed7f90b6e1f9a098445e4bb9d6dcf6b98566277ca088c232a35d6bd68d1ce68254f599a119f5cb765ab7fc7a95e23e773113016b24a4d347bfdc4a73df2679782409cfc1f583a33eac3a0bf1b2a9a4a93d5e0ef36a7a8951d11d8eb97159b089d648e5379ce6a2beea062b0e81f274f52852a03e9b87cb707657fc509ac07e0c1df96f)
(pk 8 26 0x1ad9c0d6b711ae8a0c9c6be4dd33ba39235f4182e735202cfdfcb2c1d15f2dd257e3abf602c9b4762adf3e289393ce35e138889b44bc6b4197c2709e54cc425104a3cf509df2cedb19f96e71444eac12358ce080b659c548a3c12f96632e0bf6525602f99cc09708ff14a26db2dcd5eae39eb29ee37619617f6c12af197cb1adebd72e33a889d76522fa09fc2e91823061193c3aee28d563920b1d4392882572677fab65aec9b845165ab98193d4e333b94a0babc5fc729e3bb2e742326e692d769717b1c5f13ca637)))))))
(br 156
(br 152
(pk 9 32 0x2757bbe6769b883d6e23bfc750bf96dfb266101e572e7fc300437ac5675e1ffa1630ebf88449725ebce487ec0babc8588aab138656d48d4ac058350c57cbcc08ab7b10c09ab775ce0f313045ecc4959794a5c1aebc77c80e361fb3975e2511ddd20b1ae2412e4cf6737744485fbf095f1f38bf835d652877c86d878a2b3330bba1147ca5933d88ee562b1a61868bc87d475ca1df21b95007195448da8d7b57db9a3e5220b3e55f9142287d0e04ee46b5e5b6b5594da7f094c2568f4a812d27995f5a0971a875c847142b2f47ae5cb33a92957b0a5f2d42539d24e6fe3fc7c2f87e5744ebdcb4aa3c5a510361f1c975f199058bc87d05c4fbbf51a560656d7db1af93d8261289e16515567c227b2947b9436c6a17dd09c2071786ee18642c87d8d0166191ec9095b757d4fdab6ff9735b216865b7ac93e68fb3e9571774f6338217ada56beee8cd7dae41a3abfc088d59eff8b631d4937bc9c35cbab4a8295138ea85f33991c275bbf8d6b74da54cf0c565a52171291ef6c505f8ac0c93525c44f8e734b53)
(br 116
(br 105
(pk 8 24 0x508d3db22f1389de7a8136d4aa8a404ca096ec7139ac648c05bb38cd23515db6dd69a8b89b8bc5dd2b8a50bb26028bbd8470b14b44ddc698b669dbcda25e898a56691ea8b0a2e4576aad97281f1ed2e12a74ef552b1ac0bb56e8eb2b6a4d50a891555cbdf0bc4e51c767965c4baaf20e6c23829a5251cfbf69d5baee8e2c91b8b29dae2b71747b0e176a47a876d91a45729372dd1f551da63a731b25c3e876dc4e10b592ffbccad976f63df058466b52864d60dbbc390f16a2fe5d8fe7bc3010f)
(br 90
(pk 5 20 0x5b7d3592e0d1fcacdaaf4d66e6a27885557d95b013f995ef)
(pk 9 25 0x19221e2cd669ae93689163ed474ca2b74a3fa21e2dfa0d2855e5ba23b71f53f8415316f7b0d463c21d4c59448d1e56eb42d84a29becd645bfa2811cd7743bb4a62e515b89e6b11b4d4a4d5129228103bd762d3652b5327fabb72c9a44bb654520a2e9171e43acadc65f4528af78f51701e22bd1ee269ed5b8b7b623c324325af894a71452308ab71927719e30ecf82b5f6c28a46772b4b6a3a5d1ed3510272d0e3d21dd7cc87256cb12af2bf1423c33952b04e556719a3d91c22aad663a1ddc25dae2c5e5096c97cfa90c91f6bec3257b3f8567da2a8e3a21d484f4e9fe6a896789d6e2a2bbb709f1e3ab1fb41e9dc65843ad31971ea388d4db9407b4ef1f6a88ce34442bb72f6f3c1d0104ec756323d64c3a52aec8c778f7165114e671778b1b1deba6b759ee0a549362905cc846ae51190d037081a8a733ea4d382dca7766f0ec322c42775248c0ac213fdfc4bef12028ee97b269c98b3cc8e25e1cf4772290ea497e63d5639c13b8d89aeee55b5ef1ae166d228c91f555294931d1cb658a7b612e4f177cae11d10c924ac3614f28e95d3dd3186a46bd6a2aa57cafb62b8e79fc5363bc3aa8ef04361daf83)))
(br 71
(br 124
(pk 7 22 0x1173516c51d7e8fb1f54cff21208d88dce03adcce1e07e18cde2e3c7edb8bca11194dcf1f0a6f6d6458d4923ded337c666d450cfccd65bf6a544e33c7d48f652357766e97614319c8a1787fbc29cf329ac8a8b4b)
(br 117
(pk 7 24 0x1670abe54aa69cf1f191d59b99d045786a39849c3583918b613e331fc9ca3d9380f9bb188d04f47ff29ca0e5d308b66b29b5d1361afaacbf5351682f951d558cc67a5e76c791661ed22dac8bb747c4676e3319d47abb1d09e231a5294051e47eb4d5fe7fed8a5c6ee7fb9731)
(pk 9 26 0x25d4b7e779775a6a022cc59b6c563f32b9bfc26ffde6381149914dd8467a419ac5c528b4186db6296af7d6f2b3e824b33add5447129374a8ac354761ac90def452b402b5c1878bb0045ded63897ed5263a2f2e799f9300a1bde41b39f483fd3b6dc42ab1f20f1856e15b844e0948e83ace16f6c1ec7fe57d5e2b4b9ecc6b68957734192a586693977e025c967d5e3d5bb2602952096c538fb97fd55ef8f038a58c56bea6d8e2cce5696cef15f11b1a18a60c8bd310f6c1d11b19f5a66725a0ca514ad2286d8dbf6d99cef5ba1ad6b97de09f9e294ded025935fd1371826693edb805ceed67d7657579ed0629b2f7bf4367d5b99c431f14a695dd530b6c368b2b7198ec99cefff038acbbed45cad9ec46c652f7856cb0da165d889da4e09838d40e09c59a6ed3b41d1653066347c6583a2d048915dd98c44cfe715c173dbb4ae250afb4a3ecf4a95cf6c677b1cceb2511aee691a2baec69482f6c38f77)))
(br 80
(br 164
(pk 6 17 0x3e70937cdc47ac0cd6dce735739c8cc2cabb38bf80fe71e15c7dfebb0f70f28ae73b2c3d62e78834acb9b28faf0ffe61b07a0f9423e2331ea9)
(br 224
(pk 8 24 0xff35ffa75fe795dc69bc59b99f72d3133bb9ff1e7fd1550360cff28cd4519c23cf6b62b86784d22395a1c8a9b5e357f3fcd46b9f17046af8b75aaa3d5aa3a8bfcd6ccb4dd33187846ca7f9fd5d67c7ccf631de0f9c29af75db8b9b2458697267ddf1419f1c259af2de8e8f289bc8cceec21dad0a6de5ca6517a88f44f47ff8b3c5de48b0dcda7591c6aff67d541a98a8e8fab877c69144757834d56d192add582bbb9958506eb8b47ab4a6cdcfe23633247771e738a1f7c2ccde2aeadd1e6947c1e7f3bcca06ff8045b6a5d1a8cfb741a920ffc83ad67d8cc607dbf035344f0228db835ad90f1f22c6c41c5a98a71e69a68fab89c62d54e583479adf38fe028fafed)
(pk 8 20 0x72e2474a411e9f13dee37653319e917bf03d15cc295606acf794d47d47fc7b56c39f4177748b52e6ad10dde62e348aee8f3f85640d1f06ab9891030f7161a297f11c1e45fd473adc34feb96d7d64c83babd930b03405e5ab40d0e26c6a0b8d712b9568fab45324cee40dc4206ae8f1942c0966bcb93da1667f943a499bfc5114ee7a45b511c3fe29a515c8194b1a731ea3eaf575caac362914dbb9ceeff01325caecca08f28747a16f9c2be534d95ff1f0d8ef5f66fb)))
(br 179
(br 35
(pk 8 24 0x185dddaff397458c02952d823035d32a3c7b01572daa56a2b70b19c07e29b9feeeae4695ce650683db6a283ad0818347ac22da178602507c22347a0d05de3395f3730bf81a5783466111292a3d97c114c1cc209799ed5c53a2293be1c583df10707b96650093d47de2db8404ef42cb97745077ad36e8946ba01c75940996c465b5868a050635e3338cae5633da894c6588d5e44bb58ddc0f162e73dda0f0380fbfc6bb67793717a0c5b69a941e82bb405ef07b6d8c0fceac6b733963aed31ff58c4581c9e2358d9e16d97cea245b383c51f8a29cfde61a9d90a67b596332a8c599c1e023dfbcb9451ed72ee59db0470c3bcd61bf99)
(br 26
(pk 9 28 0xddb61f594403d6aca61d39dad8af94e2ae3dc78c4f59ad90ddc612b93eee30e26b930caf5af8ca7bcf6ee5373576c8acabce8f7bc221d732b95b50875abdb7843495c35908aaa9b4770694dac48acf5b7456ef8e9c5262b6b2cdc95ca6b89a3cb4a21ac9fe41c7c0ef656cea1a9ddcadb418efcef7ab3df64931587a3dde29804d58180fcabeadb41bfdc43457ab7724cbeaae8ffd47e83def37172ac7bc2dba595326f347d5e3d0e95b2b927a67ea56c3ac4aa8f6ca625dd1ec3859550677ac95bae0874205648bab79da68277bf53224c82c6941ab9117bf7f9ddec8b6185b0c52a18cfef7ea0f7f09f75945045e37d4feb92b329a58cb92b6ee75bda8ada8583d1e1b7868926af1af130a2892c651ad30878230b3d8f6ae1d4781136e53d8147c119c0893f8d915b1ddeffc67cdcdfac8df97b0845650b22cd2b0133eee3d823c4ee0e075a94cce451af7956db413cce536ad6c9aaf27f12506779d7c330d6a4dd6a1c8aaf8430d2b00db7ac21f15b6bcff3bc7c58830eab5c86aac09151e8f8cabc1e6fc34aedbaa25)
(pk 7 27 0x3b46b163258db6859c7fdfabb466b951c36874ab3e531ef15b55b38e79a46df3b9f2916fe8f23dfe64b92daf6ee29e1916db0399407ff3bc7d80ffaac1e33b0cee7f451640e3d19e2cddce7f6307a18eec36dd52c9ec8bf161bbecdd5aff8f80e16d560cca8b83ccfef)))
(pk 8 24 0x118157601c68fbb516f941b3c428ff2ccf3d29866c708a0dac27bfc5d47d06b273e7f68054a10878d5db8eb4c607f783d65b3edf845059b88dfe217cf22bf4d6050208bf67ef960d5d99f8f1600db71906ff0f7beba18d9e52b0eb5eb6fd7f81069def781d06efadd0261193c1f6e314c5ff3dbdfcac36d8f48e07b1ac94d2abea2d8cc033100e04f4338fd122d8c8b03e8fbfc1ecf1de6611ad43a6fc34834123bde7256383ae59ced66e768e85e5d39654350ecd72fc80e7a5bc7c8b6323653f46a1977eff3b966be2d9b9cb06e7396fd6d8fa994d2832339dca5b3bce741fbccfbdeaf739974d1f1abfc1d59a641b55bf118f9d9e69ffbf8ff6572d06e50f0e78fbb81d476d8b2af7e5ba0faa38e7bf554e77bd589e21b9e0c1eff454dce2ff8f))))))
(br 116
(br 166
(br 84
(pk 9 25 0x2063b758cc1b9559047efa20259bb08f962b0d8770e5e0ee1d76c73d0f7fb67bac4e292f764575e4d9d1e84776ef8be1b821030dc78ac77ccb243c7a755e561b29017bcb27be1c5b32d16231e808392c50a1ddd2b62d994465262ea8a4f73d8bea2eb83f5b03640d3fb3206f764afb2bf66d3fab5dd081e1840c2898f79308d129fbc69170e2f9bc7bb21b737147f395e00f3ab29b4c4df2b6bba1190320bf9cf8a0d9d9efb227ddcf084174f2b6dac305135962b369d67bb15fbc5dd15e100cfce297b657a1cfe57edd31c8193f2d7df2c6b14f67295fdd4fcf676d5b923b2b4c35f6471fd0873d54e64690e5b513153fb25f63d73ed838e716befd83aca3d3163b989476e7cca8b590bc1dfb23e1d8e67e62afef8f7f385f0e5f764a7afbdb2fab8adfd269a7b4527baeddb6e41fcf6d842ca2d8b7070241f2c96258819ec6e04a40d66029fd506f1e5b876b6903594fc8f7b7748f739bd5e3a942ad13e9e4b3136166d8b1d)
(br 60
(pk 8 25 0x7aadcde7a9c170e7db23d2cd53f912a5455a3d9ebef39641b8f6a2ff256aaab96e2907db1ea520a4d4b16536aea91e88caeaadb45c52f941833f80e8a1ef6581ddadb296cd16928915cb192f953a2cf781f8b9ca543b6d5bebf26df31e4d5bb299f33eaedbab696616f9628af867b1423a47acc10ec9c3b414533fca569554ac966fb53a9e7b417412bab07aacf67f59458856e5747f3e785623549c62cfe65119f28a14abcf516162ba47f595c955229eee9611d35b192db2b94461698332fbc921d9ead03b3)
(pk 8 25 0x2b61dcf438cb15a066531a07f5b4fcf5b2b5db3c3a329fd909e83fcb45937067b0b2adbad8ad8e8def6dbb3f27e0e89465d6c6b8e289b1956c89597eab89b6e84a2f844de40c738970c3b5371c12d9735c9566f2c9982e63576af7586740d4da314060b8cb3fe4c6c2cb28b3dcf632aaaf75b0fba2b67ec6d9924eecd4fd3644abdcb4a90bcfc3814fa005e6d725faaa3aaf273e5bc8b6517c9be63d2cdd8f6cf16ccaf52ec8c4591b3fac335d8386e086506e5615094a3d379d6bb635ca3d63a9b27f010cfea43a1f15c039fce00f38dc76c396eb26051eaecdef792485a0d78378f20a1d147ed5eaeeb194d230a60c459bcb3f433c164b3f73d36028fa27595fe456be03a9eb2ae77ada56f6c9a3717)))
(br 171
(pk 9 26 0x3ba51f1547a7a684a3d4fcfe6264daf62e16349ff59847a5e3eb283cf6bb03d47189d7a8aaaecf6dbc30be5df2afa8bc57d6e1d91efe4654d5b5da9b730f79d161bb3ced4d1756e570286e8b6135a8bf8fffaadaad1fea9948dceed19a9c4729d31da8b7f510dc5b2f14a288aa387847359fd5a33e50b6ed72adad3285cc0807c2b2cf64d363a95f8ca66e645358f4ed7f51eec76e1618d40aa905b9ca41ebb7e84f3ddb5630d4f7f1b0b2e78ab767dfb4c4e64e1168584a2ace63647c585f47aa86d4e38adcaf6c64bde7f6ae69bda6526bde56c3ceca2653fb956d12ae26710b7ca3a9ee472bf5922bcf87a5e7ea0b39c1715d7e181e765f5d30f43dc3db0d9899cbdd1afe43978e181c1e43e2fd930c3d0757971c55d4ef788b540536cf9bdd2328e77ed659492a4230936434eeb9c35f1238b80e1117b997ccf8f186dc03f1cf0dc5b47aa8020ed6bf44af6c16d474d17594fa32dbb6cd68b915cd1e1e093cd8424ab7f3203edcc2366b3135f55b41a3591a8be52eadb3)
(br 201
(br 118
(pk 7 25 0x127c3c442e917b500b4984ed1e03fea9ca4d53095addcaf913e785d248af5a0ba0e57e2e22e0e6432f0f2c4b30abe3a6781d482ba384768f7ea9ca555ee01e8a3cf4070f08bf1ed190ebf456dc6542f8892e5e691c5fa2f5781c14de57c1e693d112ade586f6a2359e2f95f1922d8cb3734d10f7e5ab0635989da03e172cef2bbb)
(br 153
(pk 7 20 0xed7b1d86d22ada57d558a67c188352d241db8e99b641d73e59061e4d00b179ab82fc1bdc32e65f6f79cb04aec87bccc17b1de047ab3479fdad64f6e95245599de7f47ab46495b555f659c5009a9e79e192b36d57c59dae5395d28b8ccf73e86c776e2f8afcb4d13d3c6b05ea5cc22efb5fb4d5e2f9063734c6d0cadd72d6d4c4aff1)
(pk 9 36 0x521db16418bede54bdebec3a73c8bb2a5ef5f6418592420cdf05d2a56d66d7be69167d4177a41cb743bb322d6efe3a2c95a7e3257dbde2f96ea1676837167f2263ea1996ce5071d59d51a8adbba3ecfe3a989aa919277ba45d5f63ea4990616f79240e0dad3be83192b4b0dd44534efd07280f660bdab57d8ed84ac75144fede3c1242fd52299e371d02092b27f73038fe762f849c2028f1d22ecc67142261b8ba075db295c8322c5cc38642c76f7a5c37539a8e52fa0c1c577d433bec97394c33fef2bed765f7cb2baaec8a40ead92ef6b32cc6b03d69fb65a8e59f2c5e9b861eb3def3ea9d76ca8f05d1083aa86efe1e1eb99374f88059e65199ec937317a69ca7b590d17c394934f0bf64c86537d3f1a06a7ec6f4977890a492fe2c87804927fc2378ad567f0d6245ee9c347acc0cf94bb6517dfa56c8f7b5986cb9a607f29adb982dd92fa3dda1ebfab906b7578d37d9bc420b02cbb0ce6ae6187a9e3944b65892c8d964667f1700b4c653fe1906a456f657d1e2facce0b268137b0cb8a4f6f7d91f4a42f8b4d4c4d6bb17d5e1ebdcaff16a1e994f62f2bb0b8ac8be8ba3da629fcac27f478e91767dfe7)))
(br 165
(pk 0 0 0x0)
(br 181
(br 66
(pk 9 31 0x37146f69a4564f4bf69a4ae1b6ba2da177e8be7f00d59a05b9a372e844c5b9d0b68b2300ff5914ed4c6ec2e9e8d62e175f4eb21e2d761b1eb94fa2fa2e3a88c372100f85d711d48e894f73acd4771124a11ee1c2382e45d52b83afebc362f8a7f55a8b8094515acbb21c3b19e2a2b05b59ca6be3d2174e13bac8b143c544ae35f1eb5a1ecaccaf7ee5c7b22dac7435c5a754e1bbb5455837148153dd6e2a29d0e9c4f4ba53f9f3c6914234919470ed3caed64d8776a88472bb95850e3d93a5ec86e08f14aca4f7f28849b0e4d1b85f1d4e889accba53c6cc53ff381b975478838b35a453fb9617c6e5dd3acc3c239da4f2ba2f03d13ea170ebf4af3d38a97eccf0ef2c070f0bf94c21d728bd17192b5394cc42fdded8b253d5d2e5f3d98908d5d2e35f768926f10b3e895a3a22559f5b672f2c1b9ec8e8b21def093fa9595b379154e597b82569e897ed259ad16eb038f5480a26a48ae704305310dd1773f59dae51e8ee5d8a45cc8faae35a26788e9c113cf769ea97c4ef24ba91a274f66d6d85f4d61578d7cf5039f484aea386da4526951b383)
(br 84
(pk 8 22 0x230bd6ead0f514380b58385ded0bae9b50f5e6b0d4ea54faed4baec37c6846af44807af08c0ee562aab586e03d1ee85e04ebdbc070ecd3b79613c372d83d515983b6dc5da44abd9f061260e36439ac5b25f6d3576b31ac740456bf8504de5f25d847da2eb5db95df3f99731044872f9ca4eaf618b2af3dcb83547f613e558a4bb88c91f50faabe108d8b666dcc4971b0e99b4ec7b010f83e4117dfb628c51dc2bec1a53d587a273b09edab308d67862254f1b09e897da9eef21d10fbdaec12abd92cc3c57591ea62526f74ada0d0f4ecfd55ede2437b9fde72edada02bb36fb58aeb4d1a51e8775959fd45ad1629ec55f6afc4e23d3b00feb6a5665b58d08b95dd1d9595cd72e1b76e272ec525d5ecdc9)
(pk 9 26 0x36c6b16dd6bb01efe82a38b6b36d85f8bba41c028a25f6912f501f88ed77c922dcd189ed25c1dcaa5444b8b6ed56a547ac99efe9b4df0615b727de0e729a50bfa4e51b9d28aaa1ee0ab44adb1897b0dc53d34f3095efb05f3461b77afcfa271083aed2ae52dcba1b88c963d72cd7c4823f543c47635a94dedb22f5a37cbd1b208365edd697527779cb289312a5192ad18b65ca5649b0dc939d5c7d51e1b8b03422c68d70e17964baee87aeee13ba471af8eeab5f110ff86bc5751950bb863f9fbc65fd7e19523ffec174bf147b1d01febf3b30913661d83d66534e07bd7eac8f0eba6d011ed160f5bdf4b037755e957eac35f67f5124c827be21d938a55917575db097664b9c32585c76c418b811fc3c5367891ed2e229926e7f08e9e6961987f49625d95553ab477564a6d977b4a4b5c4c113272ac9076e88ec37b5f6592ad9c482478d3b6ec1141952ce254b146365d8ab27645c2302ae09ffae953aab14048a2f139ad84f7660c94fb2a47427a2e574bb976c1f6aaa585b62ea9c375916dcb2587c1fcf)))
(pk 9 31 0x9f95d04368f2fa9c82ddf296192afa238f64e331a6835b70ab06c82cb30464ae56ad15f7cca5224f29067283accfe6a650f18b64ad2a57b70645f07a20392e5f41126bccfabf965957b967a9595d2a2de4c2f0d958ae56623943c328bb3d61939dab14574f19ab432a2e582f285acf4ca58643e2befa0ba7e3582c6b78640dc4f2254775a638496606df453a67ebab733e6f8b83d5e7152ad74a3ca497d0b7eb97b671308be1b7776d8d61986c9da1c0f43b8ae493ae7278d20f1986efa138bcfa5b3dcebe52bc6c0f417342bed47224b7572554d2297f716b2cb895f34abacf2baa60ccf4fdca43ab8c92467c19c55d478df6c876f01d26d2bf44f453d5a528f30f1e7199c76d2aeb1b76e64af6b1acf4dbe541bb0d7faac95d8beb04755642d8989f75c4c87c82c251bf12e71eafb0af4f09a6eeb951e62643ec4b520a16c24abf89b05ef5b86e4b142d450e141a3e9e3a853044a293559a3f9c7af619a16128f4adafbc68fe7b23853f0e99aab67e0f6d98933f1a626761595afa547a83e62657c4fbb5635894d578be2b6fc50c5a7e79909c5efd8c9ac5f611ed91d))))))
(br 166
(br 101
(br 124
(pk 8 27 0x1d0436b264b4d9977657be9a4671d37b3ef972a1c363499e4e83a84cb19f19bd37998e9219ca867c64e09ccc6e4d13c9b54d7b467340f1dda0a1429d3fd57b5d2fd0db1c372792d9e4381d344ef94d9959eeb1d4158cbce73f66dfeeeadaaf67d9e17a6c744603abf260dfadda72b7811e6e537acc3677c380e7da49343efb4ccaf03b39aead2bf5c54f25a6994678c5611439cdec72331a8d8d79654e92bf3d3446c6436e6389e4d67a22dd55762263a0528450a59eaeb7e9df353a75dfb8c4a9255576c73ebf40f8d68994c6ce3508b5d04370e7c86cc7659195aaa34c3996b722bfc1d5f)
(br 180
(pk 8 26 0x1dd15b272b3fcca6fc6139193b6e3ba4f3f23c868584acf5175f2badce4b702887c7464894184a352342dec6327eb15bbc5d7ec3eb97b00e4ea286575b99be171b22249d6913d9c17b96ad06ed478ccd09a4c3e3a75b1938afb78271d37a5487ce49dc9fc98c67f1b96a24eb70383bccde230af978de2244abd3f30f93ce96ed351319caf9dbb14fda77b9c39ed3f2f1cae5dd3134d90f0685b26593cc67c750b59111bf0a888c7643ca90f5e43ab8de2d9f544058159e952b579da4ec9a92c26630d9eb26b3857063393fc84f8e9e19fe5b266f038b73a09ac80b2750c12f375f1b)
(br 172
(pk 7 15 0xd30bc8ac76e2dcbcefb9a298fb572a4e38e64f27014ca9a0769abe17b42293da057fbe4076937c1aa97b198f5c469f94e0e29273bfce29833bf9e1785f2a56a492405ffb21fb67b9ab26ed725bbee52f8731b5d6e3a8cc0e5105116ec458767)
(br 188
(pk 9 27 0x1a443eb8a436d5356b8aeafa9c93da2dd746615dcf8ef2c2f72d3466270dac495fb682f87b2eb12a5395fedae8cd9ee5a84599a41eb99f6a4b67f395d2333ebdd0a74fa82ea77389e6b64d573961b7be3edfa35539246972b967aacbad48239e2315f98aeedd7ad3964d73d7466c9abda6876bb384e6704a0aaf73592aa57225ebf2b7fd93c61ee1b71acd3a65b95364d2d98df5fe01f04c147a93d9e67c70d27383ad1199c66eb63838c726b5d42a4bad375a75b3876ec87738d4cb6fc96eb1d7b4ae330091542579ffdadf8284fd31180b8c27bea9c57c0b8e2da66ce088fb8e6393dda6598debbb1355f6bbad06572911b981d9ebb2e71ea86bbf634aeefaeccb13f96469496329e46ed32c6a05fd2585b19e6bb4cb57cefa29369c27e79db568823e50263633525d6bb26f1c3ac63f6111da0c72e5a56bae55d86c461d529aec6870ef31af9f3d4e8505cae4dd9eff76949d22b3dfa02437fa9c1dd302e6d137aea77afced290c8ad341b3dfe8741766d0dd9b9c0eafb72920532d36eb19a55cb63224a3f2e528b193884c68d2b9cbc9503db9f2211d65)
(pk 8 24 0x3b237ca1c1b7367e1dcc66c7b361baccf8d0adb37ee35fe3557f19729fe1f31a74d3ed515db9894b76399ebca7d91558f8d43e398e5da03c3acaad394fa6ff6bab86a52c6ad4d61a7eff2a925ae6726f8d59e916636a7c1843ea78819bd350b4194fea12acb5f9cd741adcb7872df18afceaf33ba52ce6577b013b762be549618eabee57c1a61edc2243e7ab3df27617e395dcec25be35799d76a2f7166eee25f24e1d)))))
(br 106
(pk 8 22 0x3a443cf3fcc8ce7b8646f0667813be836e33d1274371386def73bfb88de9a6745dd27f19efe4f8c9a3d51aa418befce65addc4051763cf43a69fce2a44df5c8cd72ad133dfecc5687739fdfa7ecdb3c2bbeece73fd93afb3d5ca41b96343a878b8833a049d77c727611847dfaa06f64b2cfae0e6a9df56f70cba49d7f2e7be2b4ec1524fcac04f56335b4175694b9caaa2d77fb30a5a06fe32b33dc3372779ce1ddfff071ebfc6ff4b15a744ae782bfce9a21961cda4174fbc5983eae874fac4ba52d6625a6e59d52d804a5061df9ffe67f3adddf6b9377bc97cb)
(br 91
(pk 9 26 0xce9513c95187ac44a095cab44c96c6a6c44d35947d6933dd2aa32cb195349652e2af1786ca39e65bf92a7f550dcfa69e71d2d2fd5547994cf7f715145cf78f91f0eb9ccb711a689cea366de34a88966965c195a53fd9b5d768232fd2b0eafb1790d0659f1e6399fdceeed98cba793c3506d5bfc46ab66055967d765793f8be9eef38cd3be17b2d347f7bf9ce621bfd99ceca053a4cecf7fb9dde839d29e661f656f7158d55eff17d98ffd23dccc7b994132acabe7afd34f76d965963ad934bd17a20e39a9ecf26e4b7d5247da2e9886d3a448bd2a9a4341884f7c62c8769e5667badae9886d2c2f8dc567f71248976633c0674370db8c77bdd44e21bb5c5777dff5e5ce6a45ddfaeaed843bb60f72baf25e828586cd37f0e91f764b1eb663f9ee1b4d13ccb5d63aa75bfc9b57d358d1f349fccac9a0a890935543adfda3b4ac3af757aca09bc8fbd9341dfa479da64d5fab89d20e7f1fc96d77b15e7d315394f823a8ae0cbc59edc617c6aad0b7ea2eaf4153cfec698ab84b1352dedca6a3b4153d67da07e62bbe897cb87)
(pk 9 28 0x53f08f58639094f6aeee888769ef6870be557243ec4a6cfd939867e0e9c93b861eb9ab98dcea8e7853a9b2be39af31a89441d0caf8f89f9373e4e8f99c109db7d6410eb6eec09a9f8e29c8f8e61d45b6aef71f4ce2da55ca8f89ed334a888d4ee6becc6727b34f0abd5a08c390c6b861db3069545aa580e32887d5e9f9ce629a7768f7729fb105e3be86ed714b1c0fbf4c6368cb67096d554b64d09e346a09be48c6a0994f2c296a0dcb66721aed4a53c7c6ffb43adb51afd33a0aec0aad11994d54fa6698d719dbb7441e99d8eca2bc39f5faa24f28b1b4846b98ca5e338f68946cc236bce627f250d4beb46773522769c663aa6dfac611ace5ba76d1b24419b6317942697305bac9c5db514f6975b7adbf4538c2375c6aeda2b9c721e3e0e290380ec6d45b1ce5bbda5d01dde01dab3b9676b29a71f51cf0fa6b8c52f687b681b1ad474516ae8452dc80f4e779348f895a67b881c391f7edcf146a1b5455deb0ba4d8757aec3b04a29d574ca8f94b962db37699a59d9ffeac550ebccd7db43e30afda877c95559795dd33e40eafc076939d54965b157b4378f8ad5414076dd380b76736db5e893ac64deba1caf7e4395ff99))))
(br 171
(br 106
(pk 9 25 0xf1d989b0ddf0162b17992c055a2377c122587b9c668bb4df212dfc12af2254741745f0b0c7a726b073665b595d87297bbccf7ff328a3e8b7fbf88929b300d07e6056316d85668e28e39e76e3fbde4711203bf96de5c315afac90947539ed7d89598f6397fbfdc9aea229d981c9b8e499efe273314ac887ee5a060f3b33ccf03d16818965b1db9cf44de78a747595bb0ddfbb562b19ee7564929713a6cd895da2f3f01f65f28b28f9ee97289772e717c2b0f29d999f1f0ec4a3154e6a7e77d0c738ef7e23a7e249f607f058af0c560453d71feeea8967ecf613895723b13692b9213c5fef928fde58d27ee78a7bc965e73b249fb997c87d9f398455f83717d3f9d28e12ada98ac91db0c22273ea8bf936114fc67161fc45470161bfc117b75b1acfa758a47319441d16f71df681bfcff45599)
(br 86
(br 172
(pk 7 16 0xad9bd3f67d841ab938bad2e129b6aec4c0244af7c30368e6b84aa7835722bab64e11cad8353f33f4f43e6dadaeb0694f57e629f3f2dbb754c2f08a6c895cb1af92bbbcb0d8714d37cbba9b6818b4ac52b94ffeb6b6d72ac17cbb4c9d1384b5c4db3d3c13f142209ae54c2494d49ae1e53d585e2b47dfb57295d20d657b)
(pk 9 32 0x1cc1a33088bdd64489f9406eeb6d71694fd48195b41f31339674978456ee47b43e1ebdc53e1f918576e6e7729af87fab6e173e7143d397989dfb5cd51898c4cbedba7b04a6ce4e6c56dd1ca9f1a1af99375d5b9fead7ca6a72b4b4a73c53091c9baa097acf63328e0e8f97bb412672bf07b1a9caf9bc82ce73487c34a4e336180e0f7f8e5867a03bdcff3529e6a24d328e7a4731211c136a44a9db66df69892d95db5f1ce11ee73c4dc885e9e53dabdd10ee924725d6416128bd36f97f91211a9e6a1bfa95c66227123b6dc8927989daf8f7723e43acfded2e141757ac94dbad8ad032b84ca3e35b7594ae9a6ee80fb3c57c9b2813f6946165b25fa33ee5ad34c59b1e94aa3ddab7486b4456beeb6d88e7b1493df31280fd2a3ca6515826cf7ca2ec688e392a27a6bc791ef717dc449ae5b75cdfb75abcacca2f9c8e59d25b1331ae551cad9eeaf75bf6f92b57145599cb893628dbb8d09e72b24894d978aebc6b270881a624e7ac8f95f3784a49cfceb24d0f9cd2f490a157dd026eea0b01ed4e609ab76e1093c2c4c69f335bb5ae07c6116958aad05ca6eb06b1297238a6615666f9b3))
(br 169
(pk 0 0 0x0)
(br 101
(br 76
(pk 8 25 0x53e6b40d723376b15d6075623b19fee5f29b2244f5758dda9a33df8e6e5392b6ae2b5590cadabd4f394e6edd20355e3c6a7fd726c7227bad9316cce69d988ea72951ec6ca6dd3dd911eb9bb1ecbd664306b188ed79f9af86678fb769aa75258d6ee947a91fd6e3fb58d6cd665caf2b5582f56ab8a674fc66575d92efe3fbeb0c527f8f2b75d6497e9634d530de8f4fc1ad52eb2574d3ad2c660970d8c336501dee52bbe235a9eef99c2399825da67dd8d3b207e24d74f3298ca35e7c799)
(br 206
(pk 8 19 0xef94558ff6659b29ad88d05ca7a93be7fd723dfed7571495e5d4e4d53715953c7f03ea70725dbc0384b0aca8a6cfa130d7bf53d348c322f5253ca632ff47a9ca45ea24f1ad6fd6191ad58bc12a70be5cb608df42396d892bae489e67fad7689d308e279426bda0d3be4d5706b2663fd06f24b5f188e5cfd50822576a38abd380f8915e7e61a0b316cce6b3840dbb29d2e7f0983e569497c3068a65e73b24b88a7eeb034c95c292d54d4ff5f98c1ba9add9617999ce882d97f69db76416a5)
(pk 8 27 0x24ad8c88e739733ea643e53d55594f52759bcae076b29e32b68e566233fc1d64ff56a74d4da99479bfd7245b3e8f953cf87fe646a70bccc44d274c2bb2ca73af14da65685c56e0faaa9d3f52713dc073997389138673d7164e49964161bddedd0125e2b8fead666f1fcef98ccdbb7604f0b514dfe29ffaac94e694f684714b158c765248e5703bfdaeafdba56d3f198a7dabb61a941a3584efec22fb90bc39b9225492b99f6677536eb30fdc8930d57bf64da4873c5649aafcc5094d8cfe054ded2e5d6471127f332cc7f0274e9ee934ce486ef2f976a0fac83709661c97995659bd38395786309fd592d4921b0cb2720df26aeb8bb4dee92241b766984fc2b330a267f89)))
(br 206
(pk 7 24 0x9ab095ae0f1242b072792e62abff25e0f9478b8ae622b5239e12385e2217d90ae6dc4f739e3c3308be9c51573f0bcac346630b2dd9cc256ba7e98a89955dd61bcf12bf13c0ac337bac52e33b6ba33eb9da96cf8b92ae4738a75acf72b046a7ab2b834b3473fb29d6098f3fd1e8b83cde4b17d13259a8e52a4905b3e4b53d3a215da3dcaed5153)
(pk 9 30 0x971acca3cfe3525f122f4f379ee4bd98adce2bf049938f3a9c860d748ef0a5c2f56aa525338b4dfd760e0bdc4ca7fd636fb51f19deabbae986aea9544e2d636f4d2ce2de2dac3c6cc8b95c075177caea7c20d15cecdb73c1f1975d11c0701d96d652d3ff501cf753d1734cca8bb5d1f71295129ffffa88737389c589b0ace31ad34cb3fd4c422480de8e5511c3767d65d2a2cb1fcba97072ce3e39d3c67b4421781d974cb3c64d9d7da7d4b1cce5b6b2a799467ce47dda0392effa603d166e0535884077d32a7e33e51970c039a88c50a91241eb239d334fa51e0dd955d7e884ff769944fcf1ff1b6ca73a15e926bbb0125e3abdf6e984628e5fe749d532ba8936513b436cddfcce0d07739ae9e53cbe6173997c5d62e58639068bc22cf86efdbf9ce88cdd2e223bae8e516db5c1e673e94ced47f3cd6961ae173ba67e71bb13b854f75a8eca0397fe62f029ac1e0e23a8e71e747ccaed0f539535528ee74d8be9e61332975d99c5da0d1d5ef89))))))
(br 165
(pk 0 0 0x0)
(br 181
(br 101
(br 66
(pk 9 25 0x1644e7b9515f7cfde2b1aad113762261c1117c162408bd8e6c8e553932cd666c19417b11d76498e5a1b6823fe1b26c684445cd995d25fa7f97257084badc7515a248edaee8d7cf5606c57f8bc23d65708c53e7e11fc9c3a4bc125e0c57ffd8a4bbba27cdc861da959af12cfea243acd3d3625ff96e57c2401f099d0bc2208cbd988f8313cad64a172d44d6491a95f38962bb772c56d69d52352dffc723641abd6eb3236f2c8112f2b8678b961cd39386ce276438be5c1b6f5512d2efe824792efe3496d9e679d07dbf89d7dc5b2901561425b12d4cbeede23a251303e5adddbd73426ecea799621119f4c503ad5fb5a11bd9a4ce3df3a1c7252b2d6a35343705f4fb709c127fe93fcd62d86e2333ac8e4056eaf8d3063f9aab4474d0cefdce1b4ba0a9ca40472b2a635739377ec2bbe2088d79eaf1a7fcce234d9362d8d89b5682a735b154c563b27b307)
(br 102
(pk 7 25 0x308bcc9526859cb4904c472cf0d65724d3b1bca6fdb5e099374a28df4f139344ed7e26b5f991bd852e1a2819bc2297af2cc25e08c8eab302eb97b1eee2664e555ec51da914a0abc1d0d5c8ec640d97ee98904a24cea2f67b26874d6bf72b1464deac43cd4da0b95ae56ae749d242df54dbf1096f4f2dda5ca2f37f34b79d07327d63f874a629ab14cea6f25ebdc4454bbb)
(br 84
(pk 8 24 0x4e2b499052e4bcd95dc70c3ae56286822fdb794ec4a25ec366ff092ee866c89a9496c2c695d861d3f8e75c573247d2c937efc3ac256c36be6d03bbfee9bf431bf775ecaeaf2b61b5ca4967d42bedf1e294724b9bf7e3ea3dd3d490ea3c25225dd21b086d5ec4c29069cb05ecc4ab62abc368f21edd0b9973ae0bd8a53eaa720f11398957219c6fb0958db2ad04a2b53d8e894fad0d8e46f17e1945cb9b4a7e4ca32e11a58af14c51d12fa48712d5d078984cf2f64c2fe55685eb78725d89906547aabae2e956b3c5e1d1f51c93790cafa846bf389d66c7b2162aad9810b92a794fd86abd3456b36f35c6c9db239472d7eeb192b195dfac9ae4accb852ad664e013ad6b5995ad21b94d06b7070bd2ea49fd2aeb26ea790fb12c249b1ab2ee9ad7657e3ce2b3b)
(pk 8 21 0xe208f9c277ecd3bddbbf275bccf56324e7a79cf06529bf24934a5aaa70d6d9e52a8f14b0879f5a1be0ce75767ab63ff76d563aba4de115786c568f7157b0c764e06e6ecd72402e19e6deae2b32e67e4d547127eb33ccfe5bb0cfa7b5a7407e2ed29ee2b31f40f3aed34b964f0db07cb357c9d5b89c04ceeb3bca7347111e7b12e94b52106079b569a59a0a91c9115fc294bbd63c24caead9bc699bf4a886b079d20a8916c8ae9b0bd4b26962b5989e1b6fd7))))
(pk 9 26 0x19dfe2e7b7bc121ead61e5233c1b2673f2ccf55196ce0252866139f973a2c90dc4a73edc6932dcb41cd1c5bf498d283595bb4cb75cb74a6b89fdee1c9b6f2fa8759bbf4ced738c1addf43e89e9a878f8dc6b72d05c4fa6fbb2fbba566d37bd0609555b99c3725796d74d15e4c6b07b8824cf836ba3ea89add54374d87269966b6ba8d41ce9bc8cef9fc65174d77593416991703df6fb88cdf44678dd66e95d94dcb2cc0ff8decfc6035dd62b40d658d29193a265ee5b947fb308984be61af45c29b3839fd61c833a91cbfbbedfab45ee53d4a2055ba44dd45346eaa192fac9dd269df6b7e90f3ca4d0873a60ce1ff42ceee18ec12f583b649c3245c9cdeee866fb017e94aed0473c4d73fd6eaa1b86cffc2bb7f5920a8eaae728f765f2b45d3ef28ecd73a0bf94c3363fff886c4cc36b1bdaf5439c6d9838ffa29b2dd5d8f56b59ba5ceaae27f75b967bfd7e9637fa60d08d3412beda6c6d91ca0aa94558a2f6492923e860f533c40472aae9292b4b2a26716b338455e4e93ded2b18bc6b9b9e2b1dd98d0aab9cce8b92c1e070dd4dfe5b))
(pk 8 27 0x19e071d9d09bdcb4536a38cee537abd364b3d6d7ca3b5ea90faec653a4dc5f00c1f0be3a4fcf63b4d8278a1c7182e0772d76530eb26aaeeb13ce0484a0970f9558ae8e5dcfc4742ddd0cd962476e298a685f72eb3afb795a3a1e9caa8470e97f1a29b5c761d73d9864f60262f3f59f499ea27adb3a555d39d2b16517d43984f48b530fb9f1f758de07bb075dd625728747e2e4ea2f192dfc126cd6576b93fd355812645339712edec2e54c775a4e4d342a7dd7d4c4d2a3b7740555cae9598e9c49dbb17c53273db1d1c433138714e8c1))))))))
(br 231
(br 156
(br 105
(br 152
(pk 7 19 0x16eac4e0f24d4764c471362208db8a65e5b881ab07baf0a1676f2a1c771b1db865c561a17c156a1822f1384a43512b6c4b1db74c4d7d452238586bd6ee03da79b96ed50e26f78870b1c9292b2ddc50f7bbe288e52977f04a095fc87dd697088ce865351e26286f3)
(br 124
(pk 8 20 0x13789a50b1f7ce24deda60f6fc65047b0de8c13f9d498ca2ce7352fd144a7c4877b1d6dc1e192528dc1befc098d9ba229c59ce3fa0f4dc45edca4afb371f609b3686ffe730dc4651b3a2eb9635b88619265487acdbfeed9d39ceef7bf545fb29b8a8e6726e2bffe8f9dd1b9fb9b93ba642730dc66beeeb5240a3bad25e6b5dadc8b1606d1ba0ee7c77190dc3b94fa52db81f76271e8b752d63590837163bd103c6e79)
(br 117
(pk 7 18 0x223357fa099c1e303c25666137eb51f186b0d51d34740e99c2d6e57efdb1f9457b63a99cd6c6a3d24572e5246793392b26470efda6b1b394ac3a4b84d0457facd63c9e8e59b26c75722766f6d04578cd0b0323e827a3331bd6119e6ec1d51db6273b99)
(br 103
(pk 9 26 0xc71f48a6de3c5c45ef842d604e35f0317117be71b23ea77c8a7d8077f34b2db0f07d9a6eff9d65719415191451d9ca69a1bb8a1bbbf118741ee2450f36560bee83aee3b83c88efdb1c4e691290fae46a3a20604e4bfe6dd957a618ab68c8d7ce70b3b9478bbbcaf3fe6d9e40bbefd41804a60f33a8ef7879e2d49a1de697a288abeecdf706656dff3638affd7d4ae8588d647342cae04fa831f511b7effdb9723e83639b6c73c88cfa9b75f3993f28a609d4ddf2b9adfaaa8334a6ab0087b1d60b59159e42f7736c8cfa321301405066ac7c651c2f074fa049ddf597292e423d15a160ddb6305fb61bb8ae52958c3d8e2343142028848999c46c613a9b1d65067d1916dec690f679a7d109961b9afcd6dfe7253eca6d7794a17bbbbe4befd468049ee273fd3de40d8c468359cdc1790d289997cc9a4f15e9bfdc43729b6cf6e533a2e23b7)
(pk 8 28 0x13bb59b8a7de69918a6fb93a2504c4f02a0c3ed53ca2e028f2f7b373eaa8dcd3fd172c519881fbd143d2c8f7acd361b74d16d8fcdbf02b3e20ccc396e8b80e30dd7eb19e91fbba386a253f517f641add49df1faa6d5067bfb58c8a2945cd59b815fa3eda764026bfa939ccf58b1b6873e95edc46298b1e86e5b812ecc5e6576dfe9e4575c8d8e64e82bb1e59f61a3e25536df4a134bbc1b5935aecbed5b2b9ee165dacbac1a4114204edd0662747e61b3acf58e73572e4f657a39706e8f5771f56a975bb7ed342d659b86ea6e63ce805de715ba45ff00a11bda27a0ddd6e7686e875ba2d54acf25bf39a42f2700a69768bcef4195ddc1a07ce63d17cb92e37ca0f)))))
(br 117
(pk 9 26 0x4588d763d551577edba2517703d5f3feb4793fdb76e6fc478ceb5b9dedb2b61604c6b7f78ef42dd663ed84e5b5b99c6e6d80a758dfeb74c68e0f34436c6b73bcc58b2bedb07b5b22d6efd078f24b7bc8bdf83b44377f1a6c713dcb5dbf6213e91adcd63580c5844b7aa2f4c4cfce63cb866db5646a3afb47a5c6546575542cf61112d60b35808ca16272eb66713d5e43c3ecbc23b6c3a675b9fffc975f632189ec36b19fdef568f28b0e81e47441bcc4213381f8c65a58fb22eb40fdf9de339195b310168e296a917ce1f6cda0f6316ccb56a8e4ba2f78f3df0d12cd4790ddce02d3ed08d936d84505da6a1be20ef02ac56372be9894a7734cd475ef47bf4d3aa11a8411add58099d3745da6ff18024747088bc3523db20f1b68c53be319478077e05359de9b262e94024763a27cf2cc776075f5dae772f4c95631880f1271ce818e3e4c4e9f40886dc1b99c3b5465b1c581da25b0bd8e360c57632c9b0f19a739cb0e8dd1e0dc3a367b0f59dfa1887a8dedcb7a21e877fcb7e31f)
(br 109
(br 123
(pk 6 20 0x479356754fe10f11a71e8baeedce2a52cd2c83692cd691fbf3ad174e9962d92ffcff772bf0e4dae9f5bf32c27b492e368f4e89250add172bb9def0275d1)
(br 87
(pk 8 23 0xe8c8563714c084ffe3cbe84e36b3e298beed8e9898a363d5ad846fc84e575f6a9069895f95f6389e330daa359f509ce67c6fd675db803e01f2f14fa5257e5658ef567e2c07c09a17bc96af75aba8b7374da1b22fe4c3f3164d8e830affe7a55b987c6dc639d664be2ff292b31bbb96a89805420500f4a178da3cf97362a8e1b13a8c74e79726dfeaa9745d92d82d8ea2c06882feb398f6ac572e0ef7c2753820d0becc82473f8af77c52cceee78f1df12954710de68feb1eff57c90654837223b14c96497e61d0688eaf3fa628f64e161b87)
(pk 9 29 0xcb5b89e068dc0403fe419aa939ca51e5b2bdad92c3562abd66770286e7b612b92dc60cf23fddc5783612dd06f66aeb95f22bf9f3fade74d3353df1e235765ba35b342ea8af844ffc0f954371e44f2580f948da15f4e80d7834ae975bb950e4b3faab480465aa8092cd203ea55e478ad4b4c07c966481a59c1815761d3ecffcda23452ffad6108ed6c59b57289ec775b9d0fbf16fcb646afe2921daf18b0fe3c8cb1badd5f2dd49ce07c971712d0645b50dd6e03f8c013d75a0e88420e83b1665b0a760d310dac72989e5e1d19611d55e334c4ee1b53a2795ef5277fca6c75ddb8838b294af8b6d34c4ff9d47bde3c8925769148746cb71e76c7731f951fce5ba0f18530d315deccb7a2615b853662cb75322c3a85c4e0534bde3d299270e5bed8d71b7e9db69646aee9d516fd0b6dd53fdceb78b8ff57d44536e8596ec3c5b6e700ad4978c4f45c07f3fdf)))
(br 113
(br 55
(pk 7 16 0xad4bb5cd72809ef005bb91d14d0d99dfad6aef138bbe11a2aaabb8cc69d22a931c592ae561051819388d1e23b265cfc847cc625159878450fe58a5c436b37e8144e0245515314c47ceb5b8a6be5cae5906313480c7c07d16355db)
(pk 9 24 0x36b4b6d1630dcf6e5a2d9f229443cefff88aa4e677b33971f21641cbc78312bf13be297139c59071aa86ed4cf94878ff6b660172c0f9dce673a27d9a728116be6c6a22f398c60c9a4de6b90688edb298f36eb968f8f98c278b2b5986ea245533086e3db9bb95b1d09ee089d4731acab08707b62389ba623a23bd98a5ce3ce74589c778f6db191564a78eb5f12a548306334ee6929298f79660f888d517d15cfa7a41a6e51e51781b1e0ed912e10da8cacae0252c772f315b8f2754c5f5a2ba949510c724a58e1b5b452ee2b93c477295f315cbcf66995e3da8b3451e1e4e8af1c6a255907a3d447928ab94bff6c8f11f06faff2945e3e86915caab1f04477574ab6ce746af30f28be1602898a799eddcac1b6661044afcc0a232b0da8c0ec5987fc3711abcfaa257e5e5e291e3b863ce0d2183cfaaa07a3cf24e8c947a2fb61e7be35c6e2521a9665d04af9b1814e231062932c81f519648ec31615bcc311eb095919dda652cda529373960a8a4d8fb5b))
(br 90
(pk 5 16 0xc7440a32230221a900bbdfe017d14a8db9463dcb28c186903b65bd910f9437)
(br 101
(pk 9 24 0x34e2a20a7aaa9488d1e119eab71786ca4a6299cd5c398656cc56314cb438a68d03665f7a2ef2cc14dea4eebe2a2bb5b91ecb349defe39e6d2b11d91df56a5c67c43a8f339588cbef7e1b949de324052c8734d367aa1ec892521b3c8538a7f13dd2b3e779a56e672b6cce8454b12f7e24808aff37394e33143d7acd60436c6611cbc3662bb916d4a81820162e339436ba5b463c5575a0a6adfb638ae0aec5af8bedabea1b971ed5c39f2e2e4c3a5c3d6e564c5e530e9cb377d8fa34e3a266d73872e56e77b96af4a8d2bad76ef2e6ad20a1d91f5cdfc1d13b1c314ab9ab4af1e1f6ecc32a7ef94c9e3b3ef94d84f670da1c7d43a9805c24e1e51e62d989dd6a225dd9783d59fac63c5a8791a49d3a5708a92238705b2dacbccb2853aad1afbf407ebac98366b7d14b486e23e6673995abc222fe59ca7dc20d9c6ccf632a64ebf44720d9c78b227525bb9657ca3a711895ab211c786eaafd21e69a4ce71530e92a317ac198cf519d2ac78a7172ac938e4e45e4e7d675b9558ce3ff319a3cef72b3f6657a546cc69d2595acd2aad6b5f4d5335af8af14b92b64d1e23c175a561c0514c9d3a34a5982779df3bf949d19bf99ff)
(pk 9 33 0x57425b4d69efb306c198c22a58f26b6cb0d3347d9ad88ca677814dd1f506ee3ad67e89cf1edb6fc25f5a55fb606df8156641b5f1023a23d1246490cd6c6d2ad1f56fcc7ce73f120e3db6cfe6e12c4b3cb9e0c1a24b7eaf6d93c72d2eebeeb83397a65bae2b73fb9d1ea48320d4ce9ce208442519435d8ccd69d3fbf54515bf8f9451f7ca1d934db1d5079aa3dea7964b1929458d4aad6db7ee74eb8b5134a5b33b9f544a6375176bc6327a9140ae5710a66efbcad9d1aea8128d294c47518dd7142c1a329dc6a5fadb47a5d6e7789ed372c0944df80a75acf7a2acb4c469b47b9621b0a0a3dd69d836d8ffc59c8fa0c7a9b75a1d5a779a87dd1318100a981bc5b69dff0793751f4e9f4fe8f6dbe59f6fd8180bf554b7ff268f2b367d8f4421a3e0d9f5db0363a8d3d51f6b3fddf419e8d7ac0246e2420d7c65cd4bb4ac916f1f7ab3e106ef352ecfc38cf3647d064226c7d1ec757536e56fdf4197bd467b2dd4ba3c4694c4f8b816db8a89cb73a7446cfabdc405a91f41b969d29b6ffdd66b637)))))))
(br 151
(br 165
(pk 8 22 0x25447b5849b7444b96cbc6b517ec728a5e9ebac4d1d8b005ac8b5290c724b1e8278c8f873fb328be9c6b6f4c433c71b744234dc368a21a451975d2cf6079e465509bc65049dea334a21d8f83a0933a3e82ebe5a2c33716bc222a9c1263b1d14c42df2d2a4c58e6947161ba37e34bb5873668fdc8fe4b8ed2c42c71e9bd364dd465e9baa380bb6c666b47d4cbdc6a701a2213482f63d10f3beca06a240d989fab794857a33477a98772dc7cc650b59668a53f2c5ed38076c244a816fd8bd8e75999be2c35b922a8bf88bbd16dcb328a6de8fffab)
(br 102
(pk 9 26 0x37017ea3ca46526e9a6741b5d1e2f94ba5c4137a1a83f9abc660dca37aa62b052f474561263a5f6ce94bc796c16dcc09978ce62da297a4dc8467137834d8f85b13b48cbcb3be56c75e827778cfcdfc276a73e919d4a0dd354ce78c277b4b84eca41e5c598404bd852a27737ea525b17db74cac56337bbee9034747603753027b33874668b72d59a7b62f5a89e859460f815a607bbcaed7c48accec6ee35e8a2a586519655d6ac653fc5a3ea29b6e0cf4e8f5691fd2045cb51bd9310356a566e831d9051467d33bc6a4b77c250f12a3aa29b6383dfc730d37a09fc0a45c7a9d6e8347fac6a5f7fa9899937b1dcb8e6278b028efa2a74d86e616f0cf18df6e3084e0c058fa991f16c3aef6639add5964bac0a732dc13ac97448b72dde5197cb247510af576c51d8092c7ac775c78ad372085b0d0766b1aedd609e9104b6a34e4788f9a3a672986e3d22d4aff4f)
(br 84
(br 113
(pk 8 21 0x25dce0dd458ccea51e4c72f8748f6f2b1dd19dc8d3c4b1ced4f315455cb39529e790edbc39178e944c76f08e5ca78947956138ecaeaf293d12fa6954c4de271e63f9b89eee47a0bc989a543a677ecadfa8df89399e42302c704d31e40436b141e01c61e46ea384a358c6b63bf506ab1eee18ea5bd0be0423e777c575a17cece76b5fe211c105f52b8cb9c5ad94f4152631199c5f77a70059c092f1bf9c1e050be547a2b34e0b59317717f9628d6512e1b451e521c95ddd5504b034a826a794e4e5f15c1987890686418be9889ddca2de00e11d63db)
(br 117
(pk 7 23 0x4dbbe8f1cb7b0317d473afd11d4ee88c9cb7aa13b2d2e379fae19883713b0fbd4988beafc98a4db2fa3d314b89d069c3795d1c725436b3e3aa8ea20288c9cf48b314a4eef792ca1582d762f8f41f2a216b25c7682c2cff12dc6f9889c7ac7c64585f950dbfb)
(pk 9 30 0x833adec119bade5652bf69a1b4126386a5ab71bd14ae2769b2e5a128eaebed2a2b24c1b8473bd44a0852b4cdb7be9d066df134d5ef4c304f5f9afaba44cd1356857c5f4c5ae8267bd108134da44f1a66d136c9ca2a342371824ce9b716b20d44f24ab1af4179ba3713b1dea35a0dc79c0bf46f4a204b3659460cf6c0c7935cb8d620d98ecc4cf6c713d937494ace6389f3e63c695cb34499fad38b2cc665b03fd9058f60b31cbc957f478f532c53978f2337ec9c368d0d924d392a4964e4cc7c0fa531c5ecf86d30f119fa4fe8fbd1662bc3d665ba5728f2bbf617a58f27b972dc23e6f5fae54e63bd4a89daf4420653dec3a3323e7e41526263d9c8ec7bfd55a69f1025455ac98cdd2e204569b97dc469629e3a792e41b52b668fe715e8f1e43ba6b6b3ef6955405c9dbe2cc6a76d9bd3117c3a2f138dfce7f1e40ede8af6d8c79a2ee0578e57416136ddef4f63dcba3c4fa204ebc4e6b1ada4793d)))
(br 66
(br 219
(pk 7 21 0x308bc5f29579ec6927199ea17dccd23720f9661c990cf7dd8d2836b0af2711d054412bd2edcbe72a1b59f8b3988d1bb1f0bd17d19b9728e388241e75a3581e4e1201f79483c8797ca659c7ce73105f394111abd463cb6cf72e51095ef23e6e384e834f2d87f5647d5ca6af2935bafa0cd2bb4120f967a732f71d06bb348cad67aabca4bb8b47d4664cbe2f21)
(br 210
(pk 9 27 0x6704b7ded3d122f98e71667778a7311bf9622d96a4e4cbd1bbaef58adb3b8f204e9c97e589e0c232b51d6e6f2bf7a8c7bdc0ce5811e69392d05d8d29dfb57163c9de544d3facd07d1f1697af0a3118ec7b9ca7b1a96a7606773380b487f28d3a551ec0d723c9a5939a7eebdb6e59dd5cb722cef1de83e6699a1babcf51d77bcb2114283014b88d5f0243a226676d9d72e3c97c7f4b95cac42094c48b7111b9f984fe595f2f54ca7b9d2f6f46837de9ecaf99c6f4bc131aee2fb6e89063713abe6ca24b9a60dcf1739d06e2670480a0badac8b20ab4b90c05ef25f96e920e9cfea4a74b884795b94e05061e117ebe65be3ae5662f31384eb6394ae51ecb4a9de3e0cc5ffb20fdc9bd5e95138778ac2138f2ae1e71215e8a3ec529565104c5c9a72c09bcd304ee3794a62050dc978307a3f1e07ed96c2495c02797115d141f0b66865c271d1be6c5704fedb65)
(pk 8 21 0x412f97f99cb158d399e4acf616c13b6971a1c71479e4c2d8263e63876dbc9a5505313db03bd208bf4f12a4e56e62fa5d46c7412f209e8967b53dfc563d6dbb8de6d9e5d256770f4453b31a4526edd3d9dd5ba4693cd11b65b5216f968b8255e9065b0f3cb26a929aec7b045602d394e792941716db293f6342d9e4be1ecef44cafe634612b19a9c37e6579a52827b5d95e7b2f369ae6e76d83d9f9b20cf55e1eb295f1948ca5768f8ae5f269bda4656b2f51fc731e2c84c55b8e41e98abc5f47d367747b9615d5e73ab59deb883e9c665b45fdb262de6b29eb)))
(pk 9 26 0x52a9defa55653b284f83edb55109a42d8049e4e5de32aa6e1eb32f69e329e4236b17aa79ad6f35b63c9071c5c653fa5c97a3ae5394e1ed7e5917e217a2dcd023db5b7e4ddc5896da9ee58487b6f13b147a56c2c6db21ab5dd1e52e6d87b5e0ca38f6ae3e7353b6c863375aec0442b732b96a4eb37b094ad7419c6dc37555dba40a77b968a6b8e4062c976dbbe5665912b3418306f7ae22bd3914579a5b20edc07c1b49bf8b19bc5905a62776db263d72f5c4203daf182deec4650aba171afcab89adae972df184f1657ec3e07e3b28d26bc58086e9ab763a9d548a5987b88f58cd6ceb76bb96823742e03eb921a6bf555df739a4d635d9c2db5c18d6a641ed9074e41a6f120c866c4db2b9c0a9a213495add4e6b72d16e2369554eb332b7e56ad715bc7c639a7b39ab02ba4793495f9ace65b228cb6e12ede3e0f0473ce29fcb9971a66c7ad75552f5)))))
(br 116
(br 84
(br 166
(pk 9 28 0x1555116cc2de2be7cc25719b99f44e56f14ed3b5ef041d7b16ec73efbcec1097f96b33de3ef692cf7ab9ec5b832b15d5a7f02adc1bf2c57ff6e75e39f68f796c02fa5768d56b1caeeb45e88d3ce7791716ccb1bcd0a23aeb3dfbcae56af5d81436508499ad61963726efd92ca5568898be2ba2fd285943defa7bb09ed6656b792c5f835b9efa277ba476fbd9674cd7e994376b604f1ca49692b5f56f061e9427da27ff7994a5ef8d6aa32aadbb6c8ced06d529dedb731ef6e330c95fc1313d8ebb1f5ace6d202fd11995d2a425c1aed66e73263747abb32c57db0da2b8dc0a41f3986cd8e1ba65b0a6dbf688c24b2836fefd35f109e2f872b610db995d762d81668ea27639ee3d358d24686b235f47d01e7135968b9b4a83e0566d74fe9ce3714c1934aa3a2d8c93eafb53c068976e52dd679c363e828f5da1bb3e39cbe1c376cc1b7b84747883255201569fbf5ce8b83de954a1ddb2ca09fa72edab8ae66c53bcc5e6af24d2260287ad070ae3715ba255f5b15b3d6281d9a50bad8e5743bdbf41bdd947885b6b8f)
(br 181
(pk 8 26 0xa5d62735ab4134d92ddd5f6830dc934ba8b369d95d049a070dc36213e89c958306d2ad676c3aeced3d1348ced8709476578243b979611bb6884f5ba0d5dbd05f2e82dfc4db563a6dcd672d758e19345cb1acb6bd020dd458d4d87555ca3fc38e5ed56692b89bc6fa94cc428b5d1cd036585f8315baf6c1151da11ac2365ab80e361e9441d5e6f068ae0efb3f47a1dad074ae2cef8be8f71e70f4df0f4f4bbf6ef2bec87d8963b141b4ecfa2fe2bb5b52a1afab8774487988a89cb95c779b4eef2ba43b3d15e9e77708251d37d9)
(pk 9 26 0x97b7e7c22f5d83487c4e0f53c6672b0ed9dfa252950cfd1db739ecfec5562bd92dae276825106dd2b941d2a7d479db5d20f966503dfcd6a136d66a96ebb5789c768f19c58378720edd312cf96cdec98f70e56d2b05ce01b35c4c82d7da7e2398d0ce0994f6e5562bc513f57818c3dd5da7e5f0794f72ed8ad0fa3c82763a1c5ec474bafb3d15c02ac6604ebd173496d27359fc655103926274586bf3f19d3c7f7b01c3f09b6a456522fbf62f5b845dd75a553f309afe28fe23d99c6c9b7b74c3046b4bc38e950e6b2be1badf883ceca307b496bb20db866d624dbc7b62622e0f2c03abad09f034fca394f02833fbb70986fb0ac9eda0f0df44a7f2ed8b36f1eb97147b21fb209f097d1e7bcec74335dcc66c51db2b802edd11f40abc5f74a2c56cae3842f8781ee2a7bd9fb522aeda6a2d6f8ab30bc0e362bb22b970ccc3b67653dc5acc58fc7)))
(br 66
(br 165
(pk 6 28 0x22c3bcedecf9495c36fd284bd5f3ea8d491d49b8e9d22c14b3cb228b6516b11a2e28cdbd28cc4237686dcb16d2a6943d383c7adb)
(br 201
(pk 8 30 0xae759a7aaaeddb3507c3652896040f52263a659f66bde21011eb96a53a6b228b6fd5386e0dc02659f5d6c21babdcb4c669371abb22a9c7a34a63ce516b16c923b47421a2114586efd1e9de1b3ea9c1c17f9d5c3e8dc0fc439d4f076b16dda1bf3037e78b85b32bde03d5229fd310f1cb208a55f53f6cd3ea62c6a2ea48eaaf17dcc5b1e9ae1c078093b992dfaae9afdcb72a3ca531db082335d77c769d25a2f4f0779b3695ce5178edd65697730db9d172bb36abcdf649aaf23584052f81c690f03d6e8d3b6732d95d293d1cc49ede272ecc4ba30639d1671e5bbe02cd76849aab3831cb83226026903b07441d6506f760fbd)
(br 171
(pk 7 16 0x14fe619b27397398d8b237da2b0db294fe739e347f4b9e94a08e9e2b72d95b517ad06c82e654865c20dc1c8a3201efb89fccb344d7c402eeacba47602f3bf4968f45ca54fb65b328ea3361f758cbf48a59a2bb1ac3c233d17ca5b689)
(br 176
(pk 7 23 0x11e6b732bb14fee22b97d31317ace595dd93507931596cf73ba98a2d77ca6291c26ddd90bc765453c75949a7f45d059f179ee652b2705f594a8eb6d2e7f3b25cae6266b3f994e7ddaf3895d8a536b40ce2fe2bedb945fc2379fd4f25f6cc8419a57cce2af7322a88759fc205b9a97e6a476cc6ec8f6b0087847b62b9929cbe89)
(pk 9 32 0xc98d8bd2a43e336dd11ca79bfbaed4aa16af268609fdce43e591290764a7e238eb1566049ed1d564d32179bd64641c295e8bebb9532a62330da246f087f13ddc0c9567d933b024c1eea5d8ac9a62238ec364c6ce34e73b726ae0cf3f59ceb25b074e5248decaa27a02f8b82ef8beaf728f475067b912eb4ba2f0e0172cd61e396e7e24d835135ada85959cf54aea5c766b413fa8a9c5f3b6aa3d0b5720d4a691ad35489889d06a28f35f139d48a4f5122844604bea25f1a76e5139c4cb1203a4d64accac8345d3c27c5870d34f1441cfed6af00b275e8ecc306988e812f75de42f9c937a9caea90fb9a6295ca6fb578a117e6253fa475883db0e079a953ea892c1df5a094a29dd4add8f4d7c4af0394a558a1d5df29349ec80ee51e9f4fee5a62690fe606e697d10637e5837ed1d51e20c4f07a205db)))))
(br 57
(pk 8 26 0x3de6922d16872f599dca78ebf4b2a7d5029fd49dff7916ae25aa9a55d458760e6841fbca58e1b51f355aa10ef34a51472fbe4523115c62e08ab3124fa325fad306e2d61ef576cef949acb61b853ca7d2af69cc8c6e91762f38745b30875bb7b9775a290dcf4231deca0accaec2d6739f5c476d5e53deae7bb6c7da716fbe1a548fa86edb7e80adddd51dcec495cb7558382b3b8cf3904b78b1d38a847aa5fa570dd94aa6389e684ed23a93662fd22b6c466b45fe47bd94075d82a0c27f35e8cbcb20da4967b9075d16d345259076b1a40a3d72f6d1eb32dcd6fef90f)
(br 165
(pk 6 27 0x15548668b47f7dce45013bd0e179deaabe1b15fc277efb9df7d1de9d4914f2c893b6624c5cb320ca9c79a553d18f34ee3d2bd698e46516b7e8ef176d966650f)
(br 174
(pk 9 34 0x14e4bc22d9f52efd1da6b0ef7c8a874b94446fe83fbdce1968b5d117a507c7bd149277c2bada85afb75bba6b63203e9ffbcf7bd80a9677f961f6b745b777eb9dd2a7576687edf6ef2051e84b0b62a7e1d1d8ca9edba9d10bb49656a7ad16e3bbd28f9a7e77ba477a72bb9c96972ba64bed2ea73ee142e213df5e40abb26b9fb47d9c175a02fe8f4d7c4458b31e9264bc76e6574fb22dc4e3d2c7249db0bb373a47446ab4cb0bb2fa70ea2ccba785fef9a43a29f53a6382935ac7493d75b2dcbe74f288c7a10f36e21b42d3a6f9aa312a876b76b8bbe769da49226413b0f75d35abf4ebb85e0e76f33969d7d728823ab8981464fae2bd399dc58e5a166bebad1a4be124732f08ab4461aa3abc473da1751814ae5c7b0672d06a72d92c875d9ad6d72b1d1607aa1f6e2e5fea901d2eed1f61b407d8e9d3e8b6e7459efe91eb3688eaa5ba22c8a2d96ed747ae6cda574ba9dcef7925455a4b528970e8ecad8ea53a0566d1f64b16d55455bb626a5caefd63b0a8f11b80e2f96e51b58f7de2b1b80b4e1f7cb20dec8a16efb0f)
(pk 8 31 0x3d7bd540428fbc5faae720b5994aa711cca3266b0294f8b9a655db99960874d62fb158d4fc656754f7db9fd493f77f88a7d3811d734e5c58f5cd9332af57698d694f1df142557b9baddd14d988ee371324c5bc2e5d842953e1cad85761a41ab83aa2368d2e273738dc828a29ed2d6b7518bcd86543b08f531359dca51f57be6dc4178eed6a56ee27d396923a8f60c044ba9a75120c6e50bd8fe8b918478e5686e45418783a0fdb))))))
(br 166
(br 106
(pk 9 33 0x3e433ef95483566f17aef99de8751a059b56a3fa645cb65c8d88d8c51339ac4734ef295098d575ce673aa0511942c6f57ea31ccec6839a1b3d417d10db1f35d905ad121371a6641e7dd31bbac54fcefc183e1c1640cf6bea4b72afb56b1d5b994b8a7e83e85ec94451693ba0eb354cec602528bdb93a5ebbead6fcb1041cceefb962dadcefff3be249ad173bf06c69b82dd133a7b0afc6ee5ce09568c3a5113b2d0e4dcf7259a767d2312b2c60726c92adcb59a2fce26e45e3e6b73b189bef83877558aa30d2d6aaacb962a6ddd3dd465556ff33d13ad8ac0c87df2ef209adafd5dd1eee4f71d89d47d23f53581ded7307cc582e20fd122f1f29017faaa0c5e556b22f8c0f3f05ef704c8ce00ee28b89f4e8fbd3ae90dc3de9c7c394dff1ed4b9c9b31a0eeeacc721bd53bb8ca243f922ebd4b7f)
(br 91
(br 124
(pk 8 23 0x4acebee7a8bd0ee729269941c2921ff0ddc669a6e9d0d9c1785584252f781d8cd52af63d9f53a3705f3aeb37a6e390e2f4c78866328ff879bd61d72a7584d36701c6c37292af0de39c4e58ecc26cdd01e76a98ecc4665349ec42e2d635036e7aa7b7151338758c1d0ca2ed17889874d874424ab3b9d176331b586f4f26944364dc69d2abd4cbed15e2e3921b886eb58c86ed74b)
(br 172
(pk 7 25 0x43b6d2bda8353cfda9376c747cf704c0e19abfeb084be5250fca3af6e880a6d88cd85fe598f99bd0eb28b94f5815053f6ba71353d8a226439315734762be63b7af6cf7f758cbd32c83519ad73d47ad7437029958d2c2b59eb2184ce5739d21dbc9fe397865d745c42871190c05ce2fa6d1e3d78b4cd2076b)
(br 180
(pk 8 29 0x430e57443d7444666556ee822f739e4ce6c69effb2ecaebcc9b9874262facb128321f42c37539a9f4f52b5795de6e5f5937095474cec64d7b9cdaccb4f0bdfb15ca98fb4f7570221b8cd5e67632952ac6a3d3f32bf5124d7acec73c6779a42f83ce8c222af4fcf704caca4f68bc6c8729decef0da8977cdbc873bbd65757a742f1b2bf53849e59ac0e0db3a8aedcc1b5d99558ce1d3b19e8cbd09cd8676a2f04c87d3a2486b3a7b8d9ccac5f1d30c2ce74e8710e494ebbc9d2bb23bff)
(pk 9 27 0xa51fbd29f5d109f41b653bade072f61d46c62492ad3aacfc3aca74b2aee602a9ebb1995c8c656714eda8c056d84c0732fe9ac36d2eab82d46a7e312c0da753fc490f81564fac6bb6d90eaf48eb6ab23951826e0bd70766ad74dd9924a7f3e3433d9ff852d3aa2137aec66d74d9abfcd60729345ee631d7b6e4ad30dbbab95eb27dab287044fb5b643705abcbf446c676526b04c4495e3e32e89fab2e69d4db9dae778c95107128422bd102a3e077b0e8bda26a071ac9e10bf677c3a4f09e95570be8d0be6c9bfa4d8d8d489017fe101e7498e066b6506ec6a9d4487c765ba51ff35d18a34e4b35b9c2628e638c2dd075292a7697b96af3647d4a942a4a9d1f396f40ed262c39df1375c87cfe354663526ba6ce8974699cd7659f46d8dd33d563bd28ddbfe51d39646e6ba1d3a4f2f5726597bda95a2632304c7bb49df3ad73ae9a2343f2c4b3513da69b34885acc77fc7ebaad17))))
(br 86
(br 172
(pk 6 15 0x7763ed717dfb379d09ac0ef98719d0ec6f91394daa34fea89bd783ed735e34c4f6e28f86eee9ef675f6a2ae4d8dbb555d6d4162bbbcc6352876dd387be9ff)
(br 180
(pk 9 26 0x13bda9542db754fbb40d5e09b9295f958f717850abe11333b4f4ad2f9dbd64e2bf1e42ee4a2893bc271b1ee01c667baefba3d3eb5c227fe19b51d2bae49e005e32709e5ea34e15b086c86a72fe5857d76e5bb4bb2ec9e3a5e44a5573cc74aff53bf68f7316ca104ceb3df2c368860a76cd8d4f4bc89349f4f78713a4e46254ad33734ee36982db56ba6c0a659a4355083d10d719a4922b096e4ca512f9558c6c73c70e2948c3778b968f6b3e443bbffdcd3ad7139dd232ba8c7c28f311315bfd57202d5e65561b17ddd17dd42252e5ee13ad7e43711abc367bc336bccf717df49de90accd3aaf0e938367a0de3c2bbd31a5b34a17cb3f64489d1f72dd269774f74ebe5de43912273dd1f42ca69c1b28f9a5450939ea0dcd7c8acf444a895f5392b340e2fbafab8afebd0f4f67)
(br 72
(pk 0 0 0x0)
(br 68
(pk 5 18 0x69d1a7eff8590fe24256bbe5361d6173a9ead41741f35)
(br 36
(pk 6 18 0x1895c94f4f66d3dbfdcead3bd1f18e6b2bd3d6d7f9ecd3fa90cad839c4a6cd6c27b738ccd2a8c1b7750e5773be5458c87ff85b5d8a1d)
(br 188
(br 105
(pk 8 21 0x463f567510f5ad5a27271328d684c272f6a5c9eaa22789f5cb356cd842e695da9c8990fe98f45efd636b9ebeb626c7ba682e526a40c874d90f9367ac987b8d10347f9285e6b10f9e9a5a634a6dcd96eacc1d6dd1288f7120fbae436af673f7932f4818d6a4658fabf29c6585cef5698cbd721038747ffc35e635c98f4ed0ebd6e609ab9b74819de6e71c7fa1d7d84d729aed26b6cfa725bed450eb97693d362bc1709ad5ffcc2f63f698e7a3587c69fed22b9af389467138bdda0de3f5b26bb5c826b250d87581ada395f6c3cc2799dea4eeda6c6bce82e5258d4fc66ed6d8d79d1f570d55d368fbfc40e9fda5)
(pk 8 26 0xf90ed52eb6460b3e94ad44fed3e4359bdb8c673d578a5db6498d2334dd09f37a6dc2efd0d66a9f4e06f4cce236b98dc6769cb3163606d59405bb348a7275d9a46a374c4cb36634afaf54603e697ad86d592237c9499f96438cccb5680f892e71bab91acd2dd5d995aced081d3c7c32e34671971eb9dba6632106e4652954496b3984ce62065b1db8c376db5cedbb1e9adcb128378f9affa3567e9cd247c8fa6d3b5d54a7ed7e8478ef55cc64d26e316da8d5a266365ae5da0dac6ed84903e0b6d6b46716f4c77d547d4f4431e8eb98ccb2696ca56a72ee4e70e43c7d4e4c58e1b2dd569af5d3a10950e8fa8cd227b4fb487779badb4d855b31a9dcb5194a8776903ff))
(pk 7 19 0xd43daf15f9a8c577343e03e33bb0b7ca1ceea7e275b4ad9a26875ceda0b85e27fdd22712b97c8396aae3d3d8a3af22ba8efb217129ce1db766a3198d5bc463d730958f8973948c69fafb2b652eea163dc498e8fde358bd45a6c759fca9f571a21f10356ff9ca2be3b9866db3aac7219c82fb547da66b7b9678a17b78d6b4c6a47bffb089c921d)))))))
(br 188
(pk 9 28 0xe5be55a051afa1776aec9655f5fb3fef0b607bee464bc6a0d3a098fa4f01eec07691a7b409a6e4381ce5d780f06215da94bb3e81dda50a8abfef1a662d456e29943695cfe437a81bbbea788dab9a9c922bfdea2073ec7afd2c0ea73b69f342d897cb519fccaf976a68d68efca7511099e3e1ebbf4efe8ca4d593da6fb44db3060734b180ece2eb67cd54b5272c0a9d7686ea24b5533766da799c723ef6ce59ef65258fa7f3bc3ab37399c07c64b574cb541bcd957e41bb181e69f2b2a49adb70594aefb1d101d47f42bb0d98312ce48310b186f5bae198b63ed52975b1c46996a2510eb1dcd5d29438f436db73aaa594594aaeb4d3f81d843aa213ca53f9a55e9d075952db665f694e0a038740a7f32a6dfb76553b5775d118f53adb47c841b29f6c5b31c8c3a870179c36bf5a827b49cc771f5128838dce64da277d96b943a759f4cd72b496d43d06f8dfda6778dfe6e6a4935d37014d29a56c646b4e52637f22642e4bdbff)
(pk 9 23 0x30a9c2f8757b9d1f33ee5572eee47397d1964c8ae753955f313f53ebf8893fbbadd6c752be9d3147d818c998ae599ac62bacee75d82676c3a0d8c09f36d9916c34276d483aa42c577b651a734199bda0df962d9cb518332bfcd44a4d1ee8bf8767263544752cff2bdf656ddad0321f4d415db1e9c253de6419c67d99cef2427fbf8660b129c9346f1e86f058e4b19dfc234c884fd3ed1ef6134274edb0eb7e673f84a7b41b1a186534c1dda63099f667356d94b567429fb47ad59a41f7cedf93521c360a16da4aa6a9b1986eae9a4cef932a59574cc61d72ae53f7cd10cdcf9627f4e44be50c1b83602eb976a88922279877f57e8fb6fdae1cffa6f0d99066915437061d20bfb0b1ca4edb8b9c8333da41b52681d1e694c69c83fd20f18e7c6b1b8a2e8353bf4d52ce665671dfa702905875bf1e8c9979608c6796c6358b81d8e371869dfae596c33d3b1d35316fc649ba6d747874fec6fda34f)))))
(br 171
(br 106
(pk 8 24 0x39aec666b048f4e60fc476632712dd65e64333a1d9bc33cc04d649bac8916cbe390bc19c3dd2bf16c66cfa8b4e8c325dd1b3f54bbe50ca8924f711201e976689481a05aeac5171d30dd8c1e391c669489daec2390dc7ac6897f0cc4b64e8a751f0bd4cc67a6b16fe43b30f115a96bd985ee50799c24d98be2998fa4e96701c3ca5fd1712c2dabef944fe642bd70cf481ff)
(br 86
(pk 9 32 0x72c625f6ebf577447e67741afd9af6ebf511c5b3fdbc05d05d930bfbac0d3103426ad2f30b6edde77237bd8b92fe51bd05995584f4bd24c52c956eea7ec0cde7b331a912c48d03d32b5f6d7dfe017340dec66db36e8eed5cb504f7b3904e44b5b68e4a5e6066653f9d3ab749a145f08a78be2f64ca38de68f32bbcb8a7e730d53a5cf6ae634392975757967c94b35320b11cf61101777915e7ec4c632bff7394ca4d6aac6834b8409c690fa2fa697a314ca28fd39adce11f28a6d51eaae959a5c22ebf9185267b8e4416570d775f97a8e6270a0b8d40bb0357be4ed7c95c5e932dac4b03333b6b427e6ac048cd5ffc576268f749e8373e987b43eb6f26af259121987926e4aff342ca53f329ec9987e9cbe2b9ed4767cbcff45c656a43ee6336f1fe2b074d459aeb703196ba0369fd23f6ac5eaa7aba5470db8c567a2bc7b8dd87a7c8afa6ca529ab72695fb412179963cd617c58af8a29a5ffc06be44766ea3657f92cf745c12adc604426dbe9194fae975bd432f5b427fdc82bbeeca97292f773a2e2bb97250f674d08bcdbe95b41cb69ed4f1ee060278d2b681ada82edb6ba9ede3789c9683e7fa9b6d2e2f12f9f11bc4efd95fa7ea31784564b035b4892f99)
(br 169
(pk 0 0 0x0)
(br 91
(pk 9 26 0x1dab308eff7f53d67cc8f91fa49ed6709cccfc432f71ee9b441157e0de7cc6e6753f7af8de475f89b95999da4fe3e7361a3a89aaccbc1c675167c662ca2ed3d51f23e0fbf359575459cfa4b4e8cf168f531099f556534d34cb13ced1b53cca7a8bc424bbd293ca28f1f17d5e11303fdb955d4792cacca7dbb01b637f5330a0b00b84c51536843357eb26304d841cb14892bae55d1f995eca57b19d4e94a7d1329ed4697634a4724fb313b4a3a9cfc62b98457d56d1c9dd51f12a7912652f7b4c266fe1d8cdce9ca2e61a7ea0394bfaca8d8de74b92fb7408feaf67bd247fb6ca54f6571bbc99340711ffdd1cad16a7f31d42bfa4b9d1f2b2134c14a2ca59e30af98e5d7c223b59978cb3f27e579f36d4fa334dfeb239fb7f611e0f9eaf61ea5fca517b9cdafacc531a09e247fc26263314dec65bb0f7fe64d33df13fcf72e38b52b15acd4f39fe7faba31592ecbb612fcda8bd3f2cf0aec652c331ff868d1cf76f)
(pk 9 32 0x1cc77cc22391989d3f6f2bbe48963596b3386e35eb295e99ba9e699bffa5cd3731d5f257525b756452e375f69ce63ed051bc57daf64d725a314f8dceca37b9a9ea4ac8bc3317cd14b8c9bd669b2a8ca7eb9ef44139ee56e63362aaa9f34eb5c82656c3e2fff09e3ce2fa7fb794917a915b28cad6647ef99ce928f728b26934405527fc626a30e55a7e973d9980d3ab2833ed41653930b9ee8255546976b94b58c95c1cb32b13ac91c957be54433c616f9b151e7d29251c6ebe1b0387622af16dcf265929c71bafe1f3af8ae37ca30fce81545463310b5d34cb637c9798dccca9802f4a29405e773c9f28d77dc3e2f35d7ae265c63bb93659cabded0898aaf4fca06e6336f2f5126b31cd15c1c9396355e114fd66e457b74e27553ee08f6a924ff0b9a3dca6ffd93f01dfcdea30899bb)))))
(br 176
(br 106
(pk 8 25 0xc8dd4e9ec710d2f38caa175518435df7f39c105ef68be50ca9addcb5d9f4d61b89c5b293755afd0786eefcf7ceaa8767204bde85c5f4c7f2e609a65754ce8f6046b16c04dd66d56a8ab1fd3737e75a25cee647e8e9a6b513de7b2bd3217e0b3a549472f8ad45175a56df65df1399385ee69b7364070151319cbdcdbae594708ec3372c3cfee24c4ca3ff234ce44dc0d7f42e8377d05caf61b3186e7d8feef878ce0d0e812696cefff)
(br 91
(br 102
(pk 8 22 0xbb07565ca4174dd8121e9881e04c1f977b1caf6a204f6a54de2fbf9dac60f9c4cbbfd4fd46c69e64e27b6613b338339abb33936bcbb2f17c6581f3e75b79945779a8bac767f973a46c5c99977dd0d994e98be1a38f672f333c58fee57e90f8feaeb232868ff44e70405581ec607275df4e09bb0dc4772d5eb2af283329fd04bb047962d444f39b3906fa0beecfa832255f8ce99a1b19e9e9e6d80e3afd2bf11c754b811072f9da36a70799d44acdec6f7)
(br 57
(pk 8 23 0x15c2f4ad7a0b27a7ca67394447529fcc1ff4e54cb9d044ca3a8be8e2b97cebc6637b864acf7070ca547575aef0322d49bc6be14d35949eb25444ed94caeec472ecea04dbc23f11bc5f7124cfe671d5d6e5321134fe60bf4f2f0cb75b616291209bacfa673ddcaf65c9ee7b62b0af4ca5339b3aee8f3615aba0e62290bf8a9e115529f9a8e0f2e4be7108e294717a542672abb24da5d852a7b995312b3b3a48203c2c09ad8a6ca3c03b63dd04e47baee8e06a9d069e03a5ca4d2c682bd8b94ee90fb52aec7c52fe0d7cc668ea786edda626fe3dd)
(pk 8 25 0x1cb7681c372bb943a67459ac1241fd382f9c839b49b89bd31714d514cb9ef9d28fae0f14ed2bd26f68a62d553b5d274f6bbc50754fa20e86698b95ed160becf35d82f7b47cbbe5e4a4ea8e8fb3e1361041743caf62ecdd769acca1b6127e9bd1c3754da8906e99dedf4e2c6874934bb09479dfd483513e8041e2e2f40e65a3a1649bf504a74adb3ec56138bfe243252949b881b8a5d313e9fc5e859ed655c9b1df9ba39d9cd8ab26f3d95f95b3e98de561008be3ec07a3a3d85893fce897375c4767f658676c7b10342dc55ce98b95537ee8bbeb01f94366f7b864198b926a2eeac83bbe8f7eb9c767f4d0ec6e9fa65572b6c054e7b5c95d822f4bc77642fd73fab)))
(pk 9 26 0x9ce2a429d3b15df15d59fafe973ae0af74c56d370b90760ba576e55e84a0cfe743a652977b37e03ae0748204372708927670d8ada41bb7b94bef065f7e58afddff81d2993fc9fed70e8edcdd3641924bb38bffcd6c8977472d79192a4193feae0ebffae7f8ed762bffd5ab674209c1256d329df577dcec55394a7f9a5ad3ffe4e9b277467ff7b9d3fce419fa609af45caf714ef4d6831393683b247562906c81c74892bbac8f03b9f99ce66f1fae71089f2bbffe069cfdfc20bccaaeec29ef9d885c1634d642ffabf576c23b01d4e0f8adfe9b823cd6b81c761ec478f611781c05cb36717289e6958cefb29df56293bf1ffe31a3ade04d13220ab35b3dc755794dd6c55d9079476576129b572e20d47b124dfba4d0251efd33b26eb3e88c9b76bdd372b99a60e0d26fc9fa227fe1bb1bf8ceaf732ba094debf7280abaa34f4f)))
(br 117
(pk 0 0 0x0)
(br 181
(br 106
(pk 8 29 0x1bf4d90dd68372c8926dac3768804f54eaed1f03de8c273174113af5858079b523ba52f5e23d5840eaa5b04a5666125845bb30acb3391db88a60c24991670b8337160d8314777de34493a5766b3ec5fba9b08a74c9dfaac49c49cdfa0bab37ef78e9bf3926eccb3858fe7778c1d303d17c6149f6e93383733a3e1241fbf5137f8c7f6923efa24e2ed377ce4858a74408a60c85b0c1394d2c632517d6602394b09e5b3be4dcfe82e933b3699ff57d1dcec491209a16951d58d0162fbf64dc69571308e1bae93f7468ec0d045f32392c9944973104aa388b94c23a0cd1d06ec51c4aff4d459ac4143119d14a335422f47e39b40d393093d9)
(br 86
(pk 8 22 0x189a257da6512f624deaf11b5077a40d13936334b91243eff1a6e412edd5672036da644b8f0d44e963d4e57ac4f1395fe2309da7c593555736ec109c325578586b56194b5204cd635537fb133a5c41c42cef3a61b08bfe09c6e4c2b9b68beda8cd8d05e52eaceb24ce42bff82e256163364dae7ebfe6a31323924226096d578925cab0436cc566ae521f1c86d0b5251ec2b974aa90c4b3224d86cd5e1dc513672f941aac2f6bc12cdbc578a73992b8dec3451f4f)
(br 76
(pk 7 21 0x35c7d834a7e990d594f62685b1a4eaba5c64a574a3f7e5753a3c896353a634d7575aa7abc49e1379b74741dee9dd37abdc16576fcff2e0d3907dab5cbf542d48aec2a737a16e937e897758d29c49b752ee9b226bf834ae5983965481b2e626bbe26fcefa0f8b94fe47eb9ae1a529af4f4b)
(pk 9 26 0x292b1da4c9652c9aed8d75ff9898ffca3fb7b08acefa9320adafab26bb29ffdbac2e3d2e0b0deffdd3fff50ce5255ff86d875cae2b53e0a9d2e21c0f89ff6b94bad713555b55e59a2544d64e19b78aeec7fe531b3653db760853fe64efb5d8990c2757ab55d2ea529d894b83506c8aa7223c9c57ca72bf82623b504bf4578d1fe168315ffa9c57042bff321a9fc9f887235b3419715a7548fe1395ddf5652ff1d8accd3c23866fb290afc5fae59715d5867fd4e960e8ecff56eb217047fa79ffed287fff270e4ad1243d787f562b49b1aaf2921f42dc4a78e4ec3623a9ca7c14ef7416d9375cd38d1414ea9e0757c481132af06c4eae6f598c5dfab0ea1642e082704a1ccea2d4b38f25bfe9e3177e8219e2b342fac3faccbad9bd5dff2b41a175b42be96d65c1d25f48ad8de5b83d3c64baea804eff1566974312d369ce521b1464ba53ae22735a9e1d53fa88625f58e4e32e6f26e2757d9d3))))
(pk 8 25 0xe77709cba26756e162ff8a707c5f599370b7f7a2d8a3925e17f0ffc3058a7f9df485e72c1eadc364417f813e58cd667f07e111c7736208a3f4b78be0f59e11d88ef520a1f2cb971a632b079feecc4ac9ff9c5dab0bc9c34dfaed64fb55f2628ffa63b06b087d7f4592cbdd741ff853ff4defc7b3deffc16775421cd503476397a867f26b8101a836f64f963e7145055a75d2e759f2c7439ef7967a2cb1a37c17b22f95de45f077147612b46cb167e6b8a6c8ec4ab92fb239363dd17f1ef5f7649f895735a28931b2523d47dce09847e5aeef58c4e7ecce0fc4f728ac94a75cb47cb316abf26356559c4e756043f99d3f21f103095045afae46f23bd847d7113d2b2417c0c7b4b568be41f0277ff99)))))))))
(br 203
(br 156
(br 152
(pk 9 34 0x6c2b86b6abc1a8f66e626beadba9b5b54901c549749abc7583ada69679aa6afaa81964c1c30065e16ef21255b034d6ebe2297f1599f34a8e61a7f42d36bea56dc5049c19c2cd0b0364dd6e2bea953f9898357d8c47fcba58ad0c24c9c878a2b7319bad86b97720926dba41657eaf08a16c4ae4fe3a8352ac57b0eb6364cd09264531307afb02b94172b6c492e059ff98558a4707577f9044bbe28c9ab3324ceb23b8e382f0c5d705f273275f675df53aedac70cf6e9dd8f854537b57905ae41a23894e63fe0c2cd095fafb6dd73bba2f47d72c73db3e334a83c1bca2880a195b0cc341657879c6dc9756c1987dd2e4adc5dcc657b5b95440b95a02c60f4515e82ffcd31cf8b52b672bda16457eb0caf416010f337ff31d58b975f32b77137cc35f1553070d38cb27ad818bdca13e38541eff64ccc533ac622772c7c22b26679f0b69b4a9f495a20fe5e1)
(br 116
(br 105
(pk 7 24 0x4d10d13483aeec7728f7d93eb2c5082155a23bdf057af88cb2293471c3a334738a9046dcfac3e9a128c95f8b3e0d57bacad3613c74e3cb761548d192ee21011f54bb582f09fcc0a0d346dd1b2327d3594aef4c771b2c9c48d949a34c19cdae1c6b5bbde31f995d87f47d4f7a28fbc44d525735b4d9ed23bc59c6898ea53f6edfc73c3590f)
(pk 9 26 0x67d37442526dec5ecd8b1d5f6612b1911d8a82fcc9bc351cf78128a2f0fb8a5c096dae5225474bb8b1a2495a0b86ec9064d7761a5d65cc1d6ad08652b5e4af14cae060d28b1d2efd578094ed850f11c6c86c9e77f953163aa86271b720f6cd27fc98a1650accf277286e54d0afb4b9c59465af4d618aedf2c79acf918467d5e9df995cd615830c45e6967947942372c5b4cf79fa35c1a951eba0c452ef54830e8d86b83528fa8ee7befb450a4c93dc7954d41a520418a2d94a3b65b07b8306c58cf97e58ef173bcd47d48bd322ebdef6d9fc0409fcdac6b32626111d54972f88e5f142eaf0e809fdcaaa2bbbde8e7065b134ccfef7abc934526e7e1c291995bf536ef51e7f2ca2dfa2394aa8c9017bcad959fcafdb42f65508a3b9405f3186ee51fba3320b00abb68ee312db76ae84eca32be84fdb2336f3e32c35a92dbc47d5a6ad67e2d1edb51e1c15b950c62cad476dd7f58fe29830f))
(br 71
(pk 9 23 0x4d357747be8bc6a0f29b2def22e0c4635a2d5e332a15e57cabbc5a8f7a2560c170bc3472df58abb4a92b6d67d7bca4199eae88d39c19abb8471e3bfbc12a3e0b83c0f41f295a9bfe42d64f6e5199523c8f12b190cac05c34b6094042b231ae0ddd1e77bde0d254d2bbe523eaadc431f18bcb04f27e533e3eaa61189171e5322c432d83dac95b710b1a8f819d28d28ea206c62f595f68326fbccb6060e2b729171e0c71d313394d1f5514e0d6e1dc1e571095b47d6add2638c0f9330f95be6b256579b6123c6245dd8d6c3d6e72e78ea725e59cb8195f2bae50c581919fe17c1c9987f1a3e07971dcc663c22302ad4a9362cbb5285c8393f7e8f2ca5576640563db37fcb01d8cce57d1ffe26dba2c626345e79563eca328cda320d32ffe2def1f6df9143257725089cf0d84e6eeb707209cf142f7b616197dbde8a03987cffc314a8437a7fa99966c129dd84aec3c989564c7d889ffb9def25af48b1f7f)
(br 80
(br 164
(pk 7 23 0x72a88bcaccb64b78b966fabac1e8f72c932ec98b8f3dba1791c6606947af11d0b47c0d7b2b3899993e5be708af235123eafb9436c747811862dd6c79f11fc28f42c620c55c654788e018fff9ef7fb986d8e568334d7aff63299ad12ba1cc2fe8f9a5945a9)
(br 224
(pk 9 31 0x22c52ad45d5dcf31c19951e0f1666a2857f1cf4ebf2cab507fe5eb3cae8f7fc7c789f107f39fea2bd0257a3eb2aa8322906a51e3bff9443dde66d14245f2d0687e2778fa83ce7fe143c6b4ff324e2e604e2863ea1ce3df77572577738bbe77b72c95d56f111d48ee01b6af4efe6d594390d5aaf56d47b73f364d493f96ea6650c57617df5624d49b878967ad0b37ee58741eb38a396ca919266d1924377010325e6b16cfa8f0db1d5f73629cf0b9608a6d8e2721862bb73efa92858227f522977f1301a1143b9c935b8d54f1014798aee652cb0b6ea92c0d9382e85a75f984546a027f238d4c277ad57269371161bdfff1cbc21d137569963855d685b6e9fc379f17bc59e5bbfa3d54caa2578f93ee438876d42c8bc223ac8e36586bcad189cb21b2c04031f388671f451de45438b7471cf1462ff9ef095ca1329fc8b340219ff94806b4658f9375957ab38a0d379e1739411a2c1f0ec0c40df2392c738998694d4964d363f94c1e8f72bd86cb22216f960361f3ebb0c4b2e63a02c4a16192383a23e29589a65524ff6d59728ca16ee9ed72ef8d)
(pk 9 27 0x6c2ae5144a113bdb2772631d0d2a4c4aa856f0b2e5c7f504d6aac9c2ac9b95cfcb2c9591c562be5e2bac3bfbf1c3a9513bd9146490c1e59c57fb96fd4a50b7172edd31d8438e34abd8e4862bb67d8e655508b9434cc65595cb975a1138936ebd8ac34d0a8ee72db5a06dbb1aee926859448e3deaee4a31f712067bcefcc3d869863eae23f720d179ddca0f67c3a640f42e3ca2af33f7e6fe2cd2528f9941efe5c82abd017f9914edc7b8f8f79975989aab3e112b854cc33cb73871eca2c2498ea18aee8ee5be4666065c4facc8659422239861638d924ca4afb962b3edbae5cd9d651dca65cb11e1ceb20675ab984118763079d6a4ca85bf989047095ddcb236c993606f59f25b2babc5cf35d89ec49ad9f19c239275b2865dc759df995c7250b64ccc36e5976e6fb87c73b6b1576872941747d5e0d2eec86c2aaefb)))
(br 44
(pk 8 26 0x6bcb0d8bc8b658b3ba1d72b22ab291916afb9c876b561962eddef45c635588e8be33496e1e459cb2371cf0360ce25632216783dcd8cd2832dd66ebd5b838beaaec334adaaa2f0355a16c6a5e0b9fe3be9b8c7c0719ffc317f33e5cab5dbadcd6e1fc1e9b0e9389556bc33e99c6dcef4c4ac97cdc238338c2e0f349958c5df14319485568f8486cf862c75d8cd0b06b188e6961886acd6e59ef2dbf516279c4ce8b61bf57bc9c8fd57f83d14e213b56d994477e83dfe975eaaaddef8f03efcb524ef9787dd5328ca0ef7b1d3695e5)
(br 35
(pk 9 34 0x587ebcd0b123aa8ebea530c4ee8ea1d36dba49bfc4385ac1641615129ddcf9b7d6571dd1295fbca54a4bacc2d0987e16038e862874a99917fa9c549d6af770e5f39960273eebe4130aabc3124ca6a385e17f372c2db551f0895ef3ad5c3387c518bcb0865b12912a3b1ae47575a1c1d7d4795d2af63423ed25caa385eb99b43bac459995b57c2d877f52e6ba958243e18ef318a18b3beb50645fe9ecad4333adc69a6b968b5bb3c4a3983cba3e1d6341a548bb3448b03abf9c1e11a17aef02e5a2e884699251bea5272ebc5dc5add8c0e864d236a31a0cef57a3fd1320e5ca5656e351d1af88dcbf7818a54038d662c9ba2cf5f507bfcbd26eed6eb951d930700bfe3e3ef2d943512825232944f1dfac6b3aa542223af4cf5b6fa8c646ca47e8d7402833eae5865f574dad48b232ce6ec720f3294b9673ba47142c728deabae72965cc99462d8e4f4a96c6195db75cb5c89eb2273288fa2673b75da547b1937d4273310d14bea9b5151d0f5d3f4276a3ac6b9c355877ad197651e5366e596715b77a099467f965333ebac66504b1e4d77a54b344cf162b9dffa9cfde45bf99)
(pk 8 24 0x5b4a9dee585eae83733ba72d358f0adbc4023a17bb86d0e39784f6188755a7742d2a8faf337ff5523c9b0cdde25217cb2b8f77256d2b0412ada77779db1df0c5f53de13b9876d0eaac341eb23d86c2e6872b69b4aa8e57579179b837f500f44ca34a448df894b68119bad8c0d50994f6c33ecd438cfbbf389a1a0773fbc07af563fe2d6d71739de7761b6def327e9584a09e13dee2c751ed9652b52b62e19097fc1e34354e39b805fde3d95834654761e3d93881d0eb28201aaff30c1c7c4d32c3bf3e2e29b9c9e6719e0d541eff12b0def45)))))))
(br 151
(br 113
(pk 9 27 0x4dc1c29b448bae88e8f92fc79964e7c97393290483858d36a28b11c3a2a67c832f665995dc265230567e0ee29fe3c9d8ad662f5f6c9a62db4db0332a939d24458258c22e4a3b1e65c47f0d38e4b0367d4964db6654c4aebc2f39d98f29a98c78cf59f39527e4fe551edb628e55efd6dd1c915b1121a8e9b2f904c988a6d494a826dba567b4c55cc690474795cacccb73b195bb8508f71e43606cf8ccaf342ab24534e735299fb6732329c66772934ffc9a123c91516de49a5739d3ae5b695592b032bb9e2337933b5f9ceb94d11abc2a6f244ab1661a1524caf95a5489513ba095f199f33f04cf3c9ff367387a9db617a0ab3a6542fe669b9b0f84f2c0f2555bfccf92f6d9ea3a6c3357def63652736c9d516771599b6ee35a919e3cc6b298c3a2f209989533565cedd9a2bb6e63f234215cbdc826633b0ef0372564c2b9aaf9b15a8d387664d5e115ed9455c56ee0ee6f5f17c5719958021a34a4df6c2508f2e079d95f1f0775edb8f4d65c7)
(br 201
(pk 7 22 0x6da9e775ca2ee617da97a423c89c2111b9e43a2529d065adf4d4ee60f45cd479a3355e5e8be9a1d196dd3a532957827fc0975b1493108f2e2a74c7960354dce0f67dcb5babc12d63e43a15639dd056f444ee7554eb9b966bd7024eed72887bfdce672917d4e41e5abda42f66d117381add76e61d1e73ce58a809e5cebe4e7fed745)
(br 123
(pk 6 16 0x65882c20d95cf3095a5c4f7cb1cc76b4dc67d99094ec9bfc8a96b3108245ef90a8776eae4bdc9b9a0a9e89d6a2e64494484572a82772b9ade26ff7cdf71f32ad20cbcfbd9d)
(br 103
(pk 7 24 0x155920ec345f0a95c77c87264c75c2fbae69351202c56ee75fc9ce0de9df28d2335fa6a9f3d473975834f982a8991298addb626def31d9349ceb13b9b7935fbaf984bc44c5f95005af596d231ef534d095d2a273b9964567be59310a2f1823ab39f73b612b8bc2a6ddc3e3c98c9d0405f3e3273411b9e3c80bb1e8e772f47465b4b1e066332cc79359adc7965)
(pk 9 32 0x19c3ca28bc4e092bc3bb3ab5ce5d7eac977f09cbc4d7717db457d7eb3ba3a538b28d73c78b413b88575f80bb6c44ca06e6c751c0591257d05c5f6bae555c954f5d2baaf6b2f42704af73c36a740a670a809cf45e7c42049ae5ce78e0f2bed765819c59dc50d395db7d6338a9d6d08cb2751c65f2d720f33ecc5f230b6d1a5753b6c3961e5f599672db79f3acbe61150bc5f0a95dd875f2d96392a4f250ff1665e39c68f6e15de5f5824e5d3b6c3a8f5c95cfe39525315da5d8e02c5fc0c2b19acc1ed74795f875476dcafc97aaf13b2827e11ca9e573ba6225ccb178e30a5e2edc3a592610241b8e2367c05940cc25e97bb75a6232f2cce44855cd598f666d97df3931d2de9ac2aaf17da4b33e4b78b17abddc77ae8069dc5fe17b28ce6b2849ce95394aff3281f2f53a6bc3e7c81738995d62a45d315d89d8eaf19df3ae45b50dac3e35414d68433ff5b856e401f056dd31657c94ccee2a7e4c7163c5f31af3a0a82ed8230ee64ad5763bf3b8aab5a6253048157a454ee7e3)))))
(br 166
(br 116
(br 84
(pk 8 26 0x9a7bda56edb3de0cfa8f015daa964afb3e5e6d7c160c66e772b99349c11a5ee96933c837baa8e931bb638cb4edb85f5b5498b8a52baf268c9c22910bff68af835680a3d767150adad672c83ed358ccf67f6f21c8c2dfe8952d8be3dedb115bb7b3dd623084ea59c72c8754263a0ff3086f42f31f991b440dd54c4a365fa73e7add947b208ea3cb2764b7386d8a634c920e1836ae731dd78a67ec70c90c9cfab1de4adac9fdcd4668ae9ebd66dad197862c7ef05809761b19f1513bfda38992a3170ae769fbd6d4a5d88c66a49ac3ccfd77ca53f14d3c04744fd5e0f852fbcc7529b5e808c7f7d120c5c6b6cb22e2559bd9df53c83c4a519263d994b0fa41d95e1779765743b6be1d5794d8157a2bf380a0f9dee75a2900ab9dead41f61db07)
(pk 9 23 0xe6b898ae6d8ac31ee6cad864912905acc12485d7e81bde4b9f93f5369071a410e97c1d3b33d9485d8d61b98ecfd60c1f02582bb192b3dd91360aa94dab89a7e325d6d764d1d20a17cf6da6d676d2ecd63abacafccae67b20b198819fc6505fa8edbc208e8b7f5bbd72e3483ee53795b586d36db57a0dce27073ac1a7b5b77ba02b314355fa95f915865932492ac1f6d8cd5f01b5649579bd663b03e381ded5388d3135b94a6d64d8e657383a8365b6c31959b17e49f82f87dcfecb3e9b37c12c83ae26416595721dfc7b0beae9b67cde416c37d8ae612fb136b3ebb729bdf298b1d86bef262b9bc82cfec4da4547f3905cd8e277cada6f615161fea7ea57af14f5957db01dfa9146e2e4d5392d8ac320ea89682561ed15170bc94a12ab47681ced83e0b089f899ad8ec35795364c542d7db09bcec7b1df1382cf7f89aba3c3b0ed4803bda91d47a0a2e47abe797db3caee939696c28b984776c3b4156c1b6520ccfb40f3c4f3281d9b99bd933cbe596f53f383a41fd482c252b04b8ae2c314d92097cca555715d3b6c9218d039eec23b8b67df))
(br 101
(br 180
(pk 8 24 0x2fe89ba6d3422dab957cc220896cb9c995c573605f87cb6c9b5fe474da392ac05a6c4f2a00babe83358cadd93cf93a2767f964d3acfbcbaf03eeaf9d18996caf17cd80b0b7cc6c2f1ef9c392a72c9dbcc3e2da4e67fe5ae07bee17e4cb2799126f331bc5b8cdbc892bb3d72c38721e6c2312936924afc85f93256bcc9a6d72af378d80e6f83197b98c333132b6d09ec97316be63af2bd4fb8c96d9f5e81d36c98c7cda1173896f2ac1a3cee9551f35f2e63a179f3df59612b9fc058fb45e7fed37af422eb353b71a168f53ac952a6267d6eb6b9578dfcd9f0e7591ee65ec76e43a6b3e6bbbff2cf4f)
(br 172
(pk 7 22 0x26bac76830395b53c19d0ef6c5c688f4de2767be59cf631bffca7a9b5ce249ee0940e4e75e7d3f31a29b690dbf7f9eca4d3cb6bf80b9c7ba74fd72ac5612a9ec3538ed8eb2ae31b9dedfa80ef5b11b40d64a41795b48aadfe4adc4cb257b9618253dc3947a4573fd7)
(br 124
(pk 7 18 0x1b1c936c9e398ff21cb278d06c25e506c0e7619f5986ed19bba4e4e9586492da92a76a789d6dc675c3b158e226da9b66e7effab72abc4ea7a54a6d7779872de6396d6258aad565b5894384aefcd8d5bc6f5368dfdd21fe4bb37bb7fc9f73ac53f3eaf439bcef40c63584666f6a1ce247669ab613c2c6bdf15fcbba1dfea1de818ade29a6c6ba5a068a356b84472df95d51d)
(pk 9 25 0x508a79da9d7209a561c1baf29c8ca7e62de9f19cd9c6b87ce3643b3dd9f4789435a9f8d2b93ee59d71ee6bce7b13874b2adbbc713a1df2568d8cbc953435afed15a5bb61f76abaec1c8964d4ef975a55dae4a65c697672595c480b1a4c5c3198750eb05a55da5e2cb1f5f19dac5632b6c1662978caae7b62549cf81b9b62b1ac4af593e582151a4fb70305937afcc4db1c379f7352576232ef032cca8752ecbc9fd92f594fd305f54730e6159571acb75d09c2bcad7badf2673aeed8e1d576d64d80b8182dac1cd7c6896a72f1ad493484da4a9d776ff0e4bddb8643b1ccc11e5812860be6468ed276b8e476c68cec78e64d37ccae7b84ed7a7acb3d4f4558cdad72c9cb85c3ae63bf3d4b092c8a392ca19eb604e8477f1a9b9da39cd5088d72452cb28d6cec24dd5e9f9a063aadd3005fcaeced33ea12f0bc3b60b3b58446b913e305a5c627e384e2fe5960be6515d99607b731a1d71ca7d96313b2b530b1acb9912a7b1a57dcd3ab74db41db56cb98e4f137b94ed4ed36f97fb0f9ec4ee76f))))
(br 106
(pk 9 23 0xedcb517c8ef7c9243bff5b8fbcf5d92d8df213ef447bff7f5918dfe49d7217599f96602dfd52db721d8af3df2b2b7297fb96e70eb8f7f12c3193beff6b80bad0eb6985cc739b3b6d7dae6bff987e4aa85d7364249956551dd24bfceddf7fd03156ccf761b96b90cce92c5b4ffa4c4c1f3928250166d8f805e74c3cf92cf9d75b58fde7ca58b629b23df17755a0283e6432026f59ff096f7d20c894b224ab378cf9eff3b0ece45b71c7366191dbdce647e1dcee55d9bc3beeb1be456c5192ada64ceb20354e6ef8cbfdce7b59b9154edaeb372cfc56ef92c771a2c8bed64071a96af13bd905b0b1285966e53f0d90cf71cc5c69a193b177f8437f313dff793a6b6bb3f542490df2aa05c472ebe30c9cac894d9bdcb7b10cd70e1dfbd16d3f17c0f7dccc515bbafba47232cf72efbf5c1)
(br 81
(br 134
(pk 7 21 0x16e0eaf2b639a54934233225ce3e59cbb98e34143a9ccfe5b9842c24b551902b1a760c5b0e91b06492589e653fbc4c0eb71855935ff4cc6ed9c6c98fae6d9920d31c63facb9db63202c79e192d821c6e78b964361d5258c0a7d01772c6707b4952b5cb9603f372bb4de4dd720fbbe7f4fcad8cc8a1016dd3d1)
(br 152
(pk 7 18 0x3fdf2ad9ed31250b29b5ce43269ff6e76e3b883a8667579951f7f1fc4a3ff28ae7ec30e69ce61b63bb45ec6218e98f9e12537fc6aafef9ce1ceced1d809ec6f24b0ce63b563f9c8a7ed9f9da3973b4cce67f3aa63b290f1f15d79cf97d61d9ef103714dd3bfc253de67f17fbf98e9b41ebe1)
(pk 9 26 0x2dfb5767bc1dcb029fdbf34afbb2a1d2a1b17b9be5db8cf7d167bf44dffc4dd961f345cefbaecca1b6db7ecf47cef72f368ce5bcd3ec10d6fbb5ce452c67d98d7677a89a5cb4320c207db54e6c64da2ed67a3e3204c7514d32aabde6972cb635efa2e6f3f405e27ae2fba4ff444f16d9e52aa51675d8a52967dba699e2bc1f2ca25617dfcd2e713c5706525750754edaf20dbc6b76e5e98b2ae7b6255eb935e236cc9aacff98eaf735c8d56708cbfcc3e5f37b1d3a598d8598e1b0759f3bed43ec1d59c96c94904d8ee75e5720d4472a72f846de03abc13ff413b2a8bd0ba09fdfa1d539bc133d94f84af3f8bed73786dcc047f0ed52befd7fa588c67ada6f52ff10b5f18fa1d596d88f9617b1cb67fb1b38fe63d3c7c63ed830963aa734ac95cd8e57ee5a3efd338cf8c5b41cd08f96eb59edfbf43a675532cfee95d2c6863e9a450d6ae5bf1420adb3b60ccec6015c807b7fca76341cd079d)))
(br 91
(br 124
(pk 7 21 0x17f106d9c43a24b1490e97da512103c392c44c21529b4aaba233e99ceda2658924326f540701d55dad75ca23a6cfb4ce65ff0cbaa2267d6792d31124ce214abfe740777456ffcb37b1c93741196f087e69564d9d3a6f7fb8bb46b2121e3)
(br 172
(pk 7 20 0x2924c45f2f4a80afa6db780e462bc97f323dc5accf03b38addaab0e592573ccb8f3cadc94724896069553d458c222fb1cde8b877b6f70f7cf99cca7b47dcd36562bb26f45c92591dff8fac69537a6c9687d70697b9248609acc1)
(pk 9 30 0xd2512b43b44dd641e94699a6b0de29d86a2f775a6cbe08266b5dacc1b672b07288af968920a1c9bb0347cc7566b759bc840be0906896e8380ead1f5475ab41259bd940734a3d66e9e701d44ace3fe34e7acc96e765807aa09eaf965de56a2c2654d9ec5f29fce08accb74a6c85ce4dd66419d312966f35ed15a0e33ac67bb60826ff2baecb2482aeb6b154536f737b6cbc87c6b300fd2d398ced874498ee4c71da0b1ab4cd283e8f31a1ea81dc5ac57ce37b153f1d873891d528ce65bde7d119a5fa8318eac46d7a210b597de3e4d071358d5bb594de00d3cbe1f59f88533ab74e307d1e039ce77a47f9a97aba3a9967d4aac95d7c46db208d9bc838cd64b5167aed8ef7145ab1ecc2312d95cc897585f9e870bc1c076721f1d398dfed33295f21bf5c4d62374a3e2f9bd1e9b8ca03abe714f0737b99372b1092d6603b58701d4a6c6bb65e01cbc6cedd70ee3e21da496658851e52db57e2c8dc2dce671185dce83b2827b983fe9fafa11a0d8ebb47d64a414656b19faeacdcdd2231ee57071ab7e3ab8d04fe901cef6ba0dee8f95defb96673590d1ea317)))
(pk 9 33 0x599cb9bbb55867b25b9dcb8d1394f8ead147090329f4c6943134fa70b29ed762b0fc840f3cc7733dc4aff0e95a050a5aadf89ea7f68921036901cb64db28a79634a24a7f914b58498f98fae128a41b40aaebb4ca9a62411c7c6805cab5579f28934e300f8eb91d5494a813c261cfb14c712bad5c11aad0732be7f4c701c9f72eddae5a74d6d73c28d9ace2d9963ed6b3cae3576ed898cdb98eac726895ae449970b8d4f7cdc635a747e88251ab395d1f4a86da632dde64d127683ae4357d0286d4ee3097ae8f9d50ec557ff98a5704b8d5baac614fd8ac37c9a4effd5fad729f8d9ea2db7f8746960f9ae0756b3cd440c4e4b53dfe7b6161f4a2ec6cf3d82665b0c72eb7eb5be5932e54fbab17cae1ab58db893bfe4ef48076853ab93293d4e7f938d6e689274e95a8afe35386dd6052b9f7b41133c22eb2b9597bdc9d2329f5e738f84d7b95cd4cb2186d632f35815cb87005c74662bec3e9dc613e9c19e3231bc0b72c1b77a3e3de1c7be6724ae9f34f2be74871b3af962f8664ece0e84e5e178959361a1c36e6338bc1c27eb9b825533f1d2abecde874db981ca7e9b89d3447bff39c1f39c15399))))))
(br 171
(br 157
(pk 8 19 0xafc71edc28f729fcd6451875e82ed78b1c8338581b1a392a3abc4fece196454663907074d51c5f3f9263335ae5896122ce59fc3e57a7e57e111c8694747f30666d7226dec72a7b1466c6fe7e99603ec689e98af55fa06025ffb547035156eacb90ca72a7b1a13edd316dab62bba15ae5b6cb3f29fca5cd24562bc69153fc62be7f64a7f3c98acb7769a165574f6e947b8a8e7f8f8c99c92b6af4fd8a336f)
(br 181
(pk 8 22 0x28e4b33e7e310b267fb792f7dc0d3b0460587a437a5b26c76e3da6e76a8e44d3d3a2177e88d2c9b95b4f38e34ede8d333ce2b1ad2c75a5905c97c5d24dcde65ceaa9d4504a15fb7817962572390ab1709a14bb0e8cd8e4b4900a2dad7ac9877fb1e0ef894728f5919bcfac98b65651db30f6a6cfd22aa95f383cf21da6c6c7d20b92dbd9ebd136f68a3e5b9bd36a2235494d458396e9d6788c469966fa3916cf3593917da45bb5933e9bd44f25ebb63d4f35c0ee89a3e2308dad4f1b7f26c5b7599c8a0981a37e298bfe7b15df529212e13375f511a84b7a7838d769b26934dbace4ed331bcc9bfd8cd6f45b13b3ddb44b7af0b6cf4d1d9146b8c3635d7378f2d7667592e071be5)
(pk 8 26 0xb92b86255c6951753cfe751362cefb48b0bcb373d94eb7b3004b567a3ed7596195ceb725ba050acdecf3a9fc1c5b6b1daac348b679176e8b8af4915e183d66793269f958ff819899ec561790f2de661983479624acf7f2592a8ebd1e433a48665b75f28e18bee54d86cdef945292e899ac679491e6c9c4453fb69494be7df204c540945bf9df29b7a264495c9f86f5949b92888d11a2d1f7ea6be257eb6d253f6d88421ebeb904d1f81815b931a137ea57342ed2bf23f1edb289e4b619ceb65a496d6367e89d7ae11dfec913f3d91cafccc5126d9a4ba51e1551cca8b5c9fcdb33c3e114fe2495ccdd619d1d58c3f4922ac951cbe2b2bf2288d3f83cfa6db2cd8d330f68ccea1d718d61e63db08b799)))
(br 116
(br 201
(pk 9 40 0xe5905ec53c5819fd1e1ae516be17e7c930a8bf0e642f9fafb39e28448795599655c830b15405c2a112295cde0f32c54aa7ecfbf4fe85acf9c39a975b9649a1639295599a844345f77d8d4fc7f57dbac498b931fd5abc49892e6c5038be826f67d66c495bf4e6feaf42c9c82c52195987413b16e6b552b7692f16e5f308b3e82577ce1865b20f0bcbe0a12dccbc02f5f2c82d0b3dcaf6c6516d2f311175739f5d10df06aa274c46c3f8d72fc5642f572b27f4f0acbcad888ec3ff33282711a81e5a88a7277e80eed7eb3e2de9907cb1a80deadc03172ba1ee9dbc20c94fc3450e8f7eb9d9e352f94aad20f6c95af07aa914270ce1071dadbc2dbae5a167dcf9452aaf079f5ee33fcb3a86a83c2db01e64104ac542d2ab2f6329f8ea3b5204a5e9528e272be673b7628fa6fa34a3fa72c399eb334f2d1ed61aa3d069da7abd7a2bcf7e84fce699f50c83adc82e67497a3caf7bb9cad4865162cb3311d309163a6819923c343fc5abe0f7e95eb7538ce18d59fb60eb9ab6479af96712bdacfedb17ab92ee2fa0eab1653b6eaf650cbb70bfb54e8bbd274d331bb)
(br 181
(br 66
(pk 8 26 0x875672c76813df666ab4e5f12cd101e9e5e5b654763b55f9bebce5f590be0b6dd5f5b2c4a0b9f4471fb448ce39bab58a1d1d958df4f20a8b48a34f71072b6bce367061a54b960f11998652e8f7e9bc1ea722aa9fc61198ed116c76573119f3115cb8caadd8f7b899f4f32c489527561b29f84835e199d8f78d0cd1685b783cb687baec12560b9bd5ead1dd938d9b5837d1c25657accb8ec66bbdb)
(br 36
(pk 8 29 0x9738bb7944f4e88d42c6656c3dc17f74b12a4534f2ca2906b4b3df6292e779e5bd9b6c361d9399f3100ebb53d48cc749714afe1e1ac07c246b30da1c071d138ece3b6598789754974da29896ea22703a2fb5a984a3046a3a7f62acc760f42dbc25edf1a2345b57a2d3a0f4c44725cedcb2cdbd8a1d6257659e1152c9fcd60d51711378ba55452024676cc42a24a0ac8a69e1d6d904d75ac51fc3c82779e07b799)
(pk 9 26 0x196e5959fc23d68961f11a9d4a8ec2997c6e78d705c83b24eba3504e2cf070463b0ebbcc1739127f59926db198fead763fa081bc43ab2eee120e4c3789314aeba5d63b1a55c4dde55abeecb94ed324999f2e076cb5158ed1eb31972f2e1ceb3120e8b72d0e6b5e0eacbf511d8a5649a163b4bacc65bc613795acd17c4a5c546a0241cf0083ab55e52519ae514c58c986ccb3974796c0be6b89ad90ab3ce27187e59abbe95aebac42e5396fd0ecd038b6aa4b3ea2e0c2f34b9446a34fae5a69fd3157ce8d27520c83e5a2d349b540e4588d284667ff137694074d1b48367b8a6914ed07574668b856fb8837e916c99e3a3345d11aaec96971254e22f110b96582e0d660861c3688eba7d4784fcf197ca35a36f7a35a0d858adb125655d3513cada7625769a8f0f)))
(pk 8 22 0xe5a08de0eade2f8d8b695c232a5c3c7f262c3c2ac73e10715999cba2bec6c8364c9d9b1a59974fc7241ae52daac0598654c9a2dbc598bf925c8e5e525ce0faf3260f618355e97293b3085e0e0a9da3ca4d74de2b97d0ba16fddb4385754bde5e0ed334e2d55cbed3e8f75e3dcc4f76114b5a3cf7a2966b43ec0e6b4434fdf0408a43c574ac762fab465495b8334c7f8726bebf49637ceba4cfe7adcabce216dfca4c6f55e4197cb20e8f0be64c1dcb57a869e635876c7461bac1f84570732b966b069d7ca17a5dbcc32a1936f0abbb)))
(br 192
(pk 0 0 0x0)
(br 106
(br 191
(pk 8 24 0x611be08a3930d8fbf2aac0cde2cf7d2c8be756369b2cab3420d2771b89eca4e06e53589404c5af7961c95b1a9b98c96c69fdc41ae5379ad4ce926ccf2f7f72bf4d6a2e2330715ddbac25a0e2c6f4da557223adac5d708f863fab0f72b49135fee95efac8b524ad81bacd633517107326181cad818be6f75bdea23325b89379f965cb258bee58701265ee4e9fc578466eb2bd2cf767c5f06a1cecd372ba5ce830a9d3041b4494492aa9b26f9669b582b8c872bcf00b3786be6cc0d12eba2fb8a8aa95bde5b)
(pk 8 29 0xb7729fce2a39c435bf276356e5efbcf79f6523fce9bf0f7b6b827e2470fe9b681b0926ee94da82ed75b537626023e29ba6aec6747bece90211bfe0689f94c86ba9b40d1d37a0bb8bd9844a1b75e2966a8ff896181a9d139d87f1d3d9bdc5a672218673cb749a3d99758ec677dd5447443b07dcd6fcd3528ba6c3a0d636b83c047145b18541e9b6280e3505c1ad7873f5ff3ff94ca17550ece4bd26dbaedae7d34aa83c1ac6397f73a5836df92a2dd755a550269b59bdef82124fef78efefd9e0487bf4a405cf7dccfaa31926749bd032880abacda437bd3704ff1b01c5482e647fc69bcef9dfff4b33d3756711ca0935481eac2bcf0d28eb8978c51c1d37fc4106838559f3a3f41e0c6bc1e584ec2821537a6dfe5bb3))
(br 134
(pk 8 32 0x5342d65fa9d64c0b10be9898bc6beb24afa0c2a9b33d36232dbfc7dd708dbc8369bbed704d4975add9e11a2424cec629de86f6bb6e89c83e640d681a764172d78d6831aa0a0eb58933adc1c7b4d926295aabcde37ddaa8eff520b94fe3320faccf0e26f5d9eb2c4a0babcd4ffce016af378f66536dbac55933893192f1d8f64e392b19b839bcb7ff73bb5fc7f73e246f6bd11d)
(br 71
(pk 7 23 0xdf8cdad5551ea5e9575aecdc6497da5caf6b81cb2def64b9922720d79ff539d2867fb6ed69bfe733735f9c1afd5513b3d4e431f7864b83b1eaa7220fea765664da603ff8657b2a1dc799b81df407392835cfbf35b56adbdd0750cd323637f26ded6e5bf3aaaf5fa270979436a89b199caea091846afb12415500bb26aac3e0989d6d5f66b7ea1a3a74a18eda673c795a9)
(pk 9 30 0x1a65eb2744ced729854a5fe3f990da0c5b7f569849a5feb941bf433651e6aa2f6aa57902c4b158666d391ec7202eeb128601a73fcd49b458a8311ab30ceca432d33eb1a1c951d118ed5e19e5038ef03bfdf709ac6a2af02e182f5c9c69d16bb9dfa52aeb40c1a837fcb853775ed067f3fc9aa65c4daceec1b5cc9061d6a41f5f632cdff5075ddc5075fe6a72359a6d75341bba52445df0cda966bee4a4bba6a7f670750611c26af61f1cca9afce19e8e240d3b1eb629b898ecc9ab121b1c9ae334980bf53f905f375553938eeab58ad5ce3ec1aef99e0439d74194bfd5a59c472629fd58cfe2c615629bcc8acec561a04ebc4b72abc1ac4c184b72b547a0dc437a5b9683d357bd8726bae07b058de699bd2c9b94b9cfe8f1bf889652e56784a32278251e47eb9fdec6b95b784a3ad9af94497d6c6178ffca8f7187119c60c0e7effdb86f9a233d9fdcb4d8346bae3eca504aa506337fd726bea077fc1))))))))))
(br 210
(br 156
(br 123
(br 92
(pk 5 11 0x95dc770251a31bb44ae206ac07528f1dc92294b618ef660d)
(br 91
(pk 6 20 0xe2373d4cb10b82cef66e69678fa9ad959979c127de563ed153a21c9b8478b9d2c742e74314c78a62e2cd45d081)
(pk 9 28 0xa345e8dd64cb8bccab9292b87d8181477a37962f6cd173fa9841af79cb64b32aef886d0cc5d8ddcbcb29a8eb3c99cac714cb6e67f0eb7e45f8942672ed94471e6386c222715b8f32f5fd1732d067bcb6059a7116c6221a92c831beed67392c5d32d470c4a4adcab32840a0267212b5c7b44abb92c65a649b031b9dc5b5dd6a5cae7bc467747efcad9ecce43010368de2e2135bb4a5a41b8ba7d0122a8d606b26b76f59c43ef1291f62f015e9ada0a99422e9a4d6ed071d7cc4f32df2e54c4750889c37014460e03e061424f17328470611b48b28ad6c56024912c749518a3e880496df914373260ac0d4685b0632e569d415131ecd4c4b29bbcdf90805ce2f415db94ee9d028383716d9c21c2c42f9c35a68bca8f61968bc4477f005c576776fd2a8a0706b4cb6a5c4283629ed86e84fe4dce2968f2ccee4dc864b4781dca21e70c5448c35f33e86256c367d4407ed64caf1119c0aed4bde88fd63bcd69cbae93aca775138a28a546a19c41ec895b277512cbd81c9ba2e8595b3fa3c773c32e600a5948ead217a985b6b38f69c514ed073faccb37787)))
(br 105
(br 66
(pk 9 33 0x4eb27b64ebf0a166b2b9ceed3a735de288eaa1b0e99362bb9931115cc8afc25e51da160613c39cc4f4468594e34661349ad44649b438bc136aa83c36e5e679085b5b6eb275e870dd9a0947eb075455827269abbcab64c7924c4604f6f790fa749b9b7760978805ecc060be27b5dcb804ac741117abe168715d522949b6af77106e5fc1728bcc8be7f12942cd69d553deee2395996c964f62399b68ee7bcef2f4e8d67529b6c8697172a6eb3420f5be1044c9e89472b72823d6c3ec0eec6297b6d76c0c05ef11d473214c2f870e88e8e69459c49dca6b00bb0f87dcafc87dca974d35940c7530ab744861e6ec697726e749756c0ce237cf928a229ab5d8740914ee22f11ad6efe715ba6e61195d93773adcae5371db0cbd8ee37548fe4dbb2dd96a3bb6740970d993b2f9f)
(pk 9 24 0x9d45adcadb0db64591a77883f663bc2ee629b19dc53c713d1277de04c5eca2b3be6d0cb0b8e985bf5b5167d02b18776bee7023da6e4328804b38b17586a6ed1e56e16fde57983e20173359477e7d4db1e43cbb9a133dd9ef21b4857df8dd61acd6e3cb0b82cef108fabf8a6bb186fe1761c1127729df98cb1ffde97344d07d4603e0285cf266e77831fdc4847f858fe436b38a2c50a2a74b74ad80adf3c37fcf8f3aa8cddbf57973f14ea16f7b3e0d3ec7f4b94d76ef1caef6656a43fbd8e6ffef4b8cd05c1a0b4afd576ef7795f6e726e7f1f5859476ca24dd9b9f67300a8e162a1c36327fc309b9f6dbb26db7e9d26e6ae72ba5d650c7baf3dea472e1b30f06e218a657d8cd6c70bc2fb9519381a23b5a8151b0c032e3e96e172b88ad6c6d8122b1c1f14cfbe219d8f46f4c771619aca61d3b68e7b5de7c97cdc519ed2e85fbc7dc19ef2e486c75d80f172b3e29cba91144e3cbf873bee3778b3ea34863ed0b35b3f9ca39349d0e52b2cddce1e2901b719bbfa099f2f9d176d6c5d66ee73fbbc95b219ac426941add3aaf2f78fb07a6f17))
(br 87
(br 213
(pk 8 23 0x1847b951d61b1be49c27a35b993bb11c3e93d787d116849bc3e15f840b0d44a71c32adc0b18c9def2c0f528b628951d2737fce61c720a99781d0768b1dda051e52972d885a3c756f0e3181eb0af0b1b037275185f765223c6e0f284b6f922f1c2d95a29ac034465c65edbbac621983498bf8ff8a57ec711d46c3320e83a72c45858d7208a1f2b8cd2b058ac72e6bd863599773962d99c4bc3c593153329acafcf51148b66b4bbdea257c63b8df1)
(br 222
(pk 8 26 0x6a59ca95e9bb495a229dd8bc4163a35fad8a061a0ec1f631f21d11e18b8113a8b8155f78ac5b4d94526ef2234370e88d93e65cc79fc822f4ac2cb9772ccaf0c35bdfbfb23d831b363986ee7f47a90065cadafb3d874860d599fe1c04412f5826ef297e6bb6ddb20259c986243e598216d49854d1e4bc395b15b9510fe1f11d6250eafab0fb1a56da69d329dd1e7f2bf550357d9edef11c9347a543b0ec34175c9917d8afc22502c76fca4e29b4386edf68b5dbac22ef26529b26b082c4a7f63845d6df9a94fea8597dbb964f275afb32c30a6ccb84f2a61f4da5d934aa1ca5d6436fd64d5584ec7b31cc5f44a06bea61c3eaf2908b1a19870f24e772bf5999ee6b342e6b1e5b750edf94bdeacb32a968fad)
(pk 9 29 0xa3e12b651df612816f0d1c4e5711ebcbea658661b0ce82dd7bd9dcc3e7742d467fc52bcf613cc44762a16a386e54af7162813233c82f08b928cc3153ef85f2c3ec695f95b2bb9a1652770da3caf95c9b8b98bd4643edbb5e522395d868f09e54277733e8e459e4c502c1e17d79e1a2657cb1c67ac3d84a643aaa3cb26a3abd0b089d62755e623b147f61cb9dc370e820d2e110b51c1b5e02c725861132a6c87c5e4e970dbe50e8366274790892dd0bc8111bd6d667bc3296fcae1d578b4a1286d7da8d058aac13a8ee5c94793db26eb2b43a540d7108b92b1a570aeca25129f16fd0ef79798e745bd7af4af017cc369d439948cb7cdc615f6bb43a8e95e297550792cadde5ef3d8dcbee161186e6551958cb4426d39b37524a8e9dd06c92a03efce8f87cee7b1694b339a84acf64e224bce6d092b76612bf92540b0461897b8f0fe385e59e202c6844447079ed8d2b609b7eaa52b319a3cfe772b8945689cad8094f31ef0d543a2386d66570e2bc98f9c3ec3594a9dccc17)))
(br 69
(br 213
(pk 6 17 0x9dc6cf292725189a17cb94afd7a5b64c2d84fcb3eba6d439cb3a9a15eade547784bc6d6e55ef58d47243109426a3275bb1d7a8710949e5198b18f4915c62330632ae2ca51a08d9cbbb)
(pk 9 29 0xdaca7701f2dd194248f3164b2bef48b67e21decb6e717f1de3c65aa6922eb4bd7145ca4ff8cbd71a24528d32ce57a959cb2a25dc84f2e896fe57c7805ddceb2bdf805c3805a637389586e42a38874ad795b7eaef2c2721dad3ac9a543725796c32540b95996188b6a3f2511c53543ecebe34477c79e2be1ca51e32455baa88e7b69b0d2aa3b26bd2b14e32cbb88b443705ce59caca6b2b632bd8974486528f0f1c565ac05c6546c32b2a93baf9cc4eb72b75d24750aebcee27e5a8e537c86c4738d75460c096bd0b3d9598e474177bc8b3ec575a61e20c54d062b52aac35132d9a0badf22735b4ea1664f98adacbd2d8ad0c035407d3afcaafa718f38c5cd235c67b00b6be3cacc4755349fd3a8f524516ed689c475f129d79dc3183388086f5a5f77afc7935b1080aab4cd546a3d6fef1a6cb8d0a1026534add546a3715a1abc8b32f147a89ad806b46d2b5c4e202ec6e5876caaa89fd1eb3412dd668e478c4b3239dc0268193b1cc92f8601599aa8ec36da8acabcf09c66c32b72abd6682777bd7b0f6d))
(br 42
(pk 8 28 0x8f3bbd8310a6d4cfed0c5475fc41773c3abb7373b371e4cb521edaa2e3eaad6da3e74051c62d76db6a8f3bd9c7b38acc7d51e2db6ca6bc4f5795699b47de28f738d59cb33bb9436370db1677f2c4bb257618ba32821884f1ba2eb533af54722f9665a8d9bf173db83ce222e7446b88ba1b56e8f5265857fdb2ecdc52ef34d1e0f739de23a2d2c4b711b95f3ec07df7540c5cab314ceadcfe3316aadb430ee2510320d9713fa28f6b31e4961b67d9b9962bc539e678b1748bae99e0a29b766ea3e271029f633f8c78f73a1f6afe7388da714390c1abb57c3f9e62e1e405e28a0db541ed61ee088bc4e37b8c079f6ca079a946f11e5b6a3555b86d45e88e595b45763cbb4aacae70d629dced07b888ea33facca6bce7c7ef)
(pk 9 22 0x59a0c8b41aed8e2f0d917d6a38d7b547c4c33d95cb3d685bb9168a59e331b6d648a2d8792abd5d8bd2ea3759adfcc6db1cf06e6f799d1fc405c1624915546ecfc46bf8b3ebac8b7a8372e96da39471aec57aa8338909c487b69d36e3cc3b36a0159b8a3d7632a3328fbb725c5ebbcd68aaaec8656a29a465c656b5884dfbfa0d1eb30f0d314f6832f6c8ca8e770daccad061ce602c59cc47b739b961d0293c0eb1862e58162f0304386a55042613c79cfada7291e2cd2d60e92d5b3a518ef5e7c1a06d1b5d630bc31b307912a168b33bb83cdf70522dde068e56ba353a4e82b4cceb28a13d164b72d8d1773db82362cef211f43ea9b5b7e189140a2edf62cdb670a649b721c8789cae24b0e8c91566c6879e116d4848754c528d72c5e217c138a98f78623904f6647b1d1cbd6e5fbc06b37e2ad3ec21d7496a3c2ce59d599de0c339a265ba3ed9b8378a7554ef8f043cd763372c867b5e8cacd558d1e1e2584bcfe2cdc1ef790c8afe2cf16188eaa82095dd9f1ad1ab37bdda76ce9fdcb4171f685a3d7a36a9))))))
(br 151
(br 113
(br 49
(pk 8 22 0x1ce1ae296e20930b8efd16b39723e9e22a3c461b91f9e048b67a3c6649b9fa58a7729e69b5013c83cc799ca7049a47f162a925d045ec5c617c330f714b93425f27747a2d42357bdc41ea2c6ca04acce7e31f14fe6973984e05f2cfb52991f1f62ff966ae8939b5615b1a9b73748dd466767a3c790f21d2f84b1b86873fe092900e33bb890f6c0f1e5d26db9e98469ab333a084eee4335b506f2e3bba7e4208ddaa5f899e9aa4951787412c2ad69a5d46c99ad5d349a160669f37cc59cee31f1d39e5f00a680608938b22b4cad2fffcb)
(br 63
(pk 8 27 0x17e110da41f749a2e9d490e88e06c797272611109d5cc79734cd3b95258d0ea5d5b1ac9b1e978217be44629e383c3ad09054e57e56ccac49edce393ba1f12632dc9d7e5d490e88e822a079e43d834ee6271e7fb523c095f24c1e4783e9c9a7945b3ccc1be286fa7525fe23b7ec52935ab2e48b2ba72982b2e43e650ed748b83f1801711f715ebb84578e32d24664363db013355d219ada6e72695b26ae8ccd6090a94812de231acfb3138b2bb9e3ad83c8f825f2cf1744e6745a0d3916790265f964d5b51f57b1ac3e0995b64d467b1e42ac62f37874a7c12bc22a30485fa789caf9ec1309e6ca246ae92f6d25f88d5bd05d1f0891183846a355c4f08f72edba17f9c790460873931db6c3464e8b0f945bd5f3)
(br 245
(pk 9 22 0xc9bd9cb1a4ddcb3e98a7ec70a9bd87c56edab4b36c46790f3468217a8c7298b1d1f5c99d8d5e35a777309ad06e2532bf1cef66513567d5e8fa5cca4bf1479dd468206d99b65f04ff904db3c879832b1bce5cfcdb5624c8d351e72fe4c7776a41f4d73945590706f4616af93bbf57147b1a0dbece969b97fe31fa556b9d174f4f07dd1e2311363b3e45cd71a982c07136363edb0f84761fae81bb79ae6cf9577963783cd4c4e106a0fb9c474c42a3cb6d170e55cb37723f065451d3c860e9c9ed1ec73fe5c2f150e66c099da543cab1a74f8251f1e7ebf291bc5382c99ec2ac6db24c834e6157524afe64ff1c9b0982a32a69e4c7ff049360d18695845f63a9277b30e58d2bf22babc15c273c70488ef9971ec7998812a24c45e6f28564f357accd6f932993571971d5df7)
(pk 9 23 0x3797c8fb9f2279526b7812db4ab9d5f721be0f311718de352307bfe9cff1e60b944d5b6ac71e682157ccb94e2372dceba1ae0ba55e33731791e796d8d79c9625d390c3ccb91273c72f92e3b614fc476fd8a772b95a0c7c85d4e3fe9d0bd3c52790784e9bb9c82db36dcf4e3793cb1b9a62d46b51561dd5d3147d8e6f735194f5653e167afcec35b44e08ae6eba0123ca11ac5dff349b83d8e8b739a74e120fbb6ea8d8e57326d095d9b7c94ec32a53bb83ee9f958e92a139e4cc45b1e9f18aea331ddf6cc6a095f3ad0cd9f39cd95df256ae8bf2e6b1e1e55ca61e76c57a71a12347c3cb7949858796b0485ea3c694e8b8253e329c7907a846535ac958edb2b8243912ab31cbe3536cf282dba21cd8de44b1a8e534e17b1c2b491be3e57ae8e591ea666af6111e5c2260b088e2f25ce43a4b9da9e11dbc8f947b9a34c44be1352bbd94679025c21328f8a271bd5f3e60bbee0d))))
(br 97
(pk 7 19 0x14a8d4b2ba58a298b209c917bf1d3045e24af5cf4f15ccb4e359f2cbc4cf2841e6bad03cd5d3cc675b96f37fce26ae78b8d76c8a353295dd6c77fab5ce4b64d5edb29d4f8b7733c85cdd83005a54f6d9ad88c4b8345b3e7722d1)
(br 81
(pk 9 28 0x29ca67fa0c98cd1744b673fd5f10c54d6d4f3519cbfcc534bc79dc4c709a76e431d34c0d7fb398ede6b62fdcb8b78ba5721ba5313fa5cce53a3cbedf9d09de0d0a66e878a7a54de57a60fb712f355f638496e9a775683c8c399424f7f8d3c7679a690d6d9da96633a5422a3606fea6118a8957330fd793c756f25df26910a543eade778319c9aa6e6ad34d18b1c60c96c720d9ceeb77f94e2e24cac625bf4d461d41f32dd2350ddb02d388e3ecde5728f56889a881eaf81e5d4c41bf3b7e1d285040fb73b95a57b637edb1bbfc2f816a2cd4615afe251a4b4e875fe8f518b65077c5bfca657e37669422307a0db6b7526389d1770825476397ca5f2c0d46eb2999d2ee6005b5b6747874a6c0d453a218b3ae0f3c13c6e418333adc7b7720cbe4192f884f9d20a295e838b19c5f41329dc82a6cc73eb5b8da17c5d0bf66b71ed481581e790633b4d06d5fe772936fe4df4f009cd9cac44ca1292283cee5da5f3e63cb05497248495653e2409b9628af9cd3518de56d4bf9c5891c80e119e9ab7978b8e59ec87d8eb3eb524de41ab0d3885572c2c3f04b330ab628ed056ea4ca89502e75ba0d93572cc3aef1f)
(br 177
(pk 8 25 0x739dd4f6fc3bf4e8808136e5272ffc8fbd465addd28a3fa846b628f2e68fc7906a221a729c8a6635dd8c2494d5391405fe091b8a24f074cb08ee56ee2ad35b6a1fdaf39c55b60b34d48122735ca9ce9aa70dc462f5bb1dea1d60c04d3812230254489dc9cf6e1d15f2c9a66290eb2fa520ccb51bf22b7ad8246a462a0ac3ba6a20941cd03e1789241092b64d7dffc5b6c858e5b65bd39f21b3bbf56b3108be0f5ba8ae457b6516b2691329478eceea76a12bce23582c36ba56e3753fbdc4db45ff9bf7f83733295cbf88b1d53b6dc4c71bbfc0f827e5a3d763353bafae51f35c1134aeed4623aebf1087dc07dc4d61346dc3f16a7af65)
(br 201
(pk 7 21 0x6eaf4d5b90b3f2c661d4167ccb32c46884129d3423af2cba3bdda6253cf197e445da6cba24303ccb8e51228ef45cde43a53a3477b71143c12d672c9acb0f3454ed2047ac5bcd65b3f06510e7e5e7ba5441e4c6dd0734eec51cbeb2f8cbcf9d75e653989d49131a40f655245f97)
(br 185
(pk 8 22 0xa388496cf958cc047956a5d444b0f00f3946f2dfe07b88486bce7f07a0824ee72e5d76c71189e372ddcf0611a0a5cfe3c9acad6ee707a0d896587f7a88f6a1257f2525f96008066b4da92c8a8f6700a0f86846cf12ecfd2a933cf5ad025a100b13baf8ea2f72d96351abf8d78accefce1debccf0672d8194ff9c54639f0d9a09fceef9333964d09338d63c51f2ebf3f164d2bf3cad062fd38a2c7a34ad5eb68bd4e83293d577b642e457128d9659f482422f319a6e049ff9c37609dd4f1f)
(pk 8 36 0x44926ad1ee2530eb127b51c66db7362f2e4ac0c69a24e4db709c44a3311d4449784e531d4fe0f150bccbbb14691855940586508fcb4c5762fa36bc678be6aec23650175a50bccb04c05a8ee60b329a49b5a5f92b4aaf67d44d6f957cd33da9c662bc2e71f2681bb28d33fd1b16f953946c172508e1a8b9a506f51955f01c4e880e279f28d62ba4120f515380c7c0f84ecf99e5ee4a57e17fc8ea02c227afeb4aaf5d9130cb6242304ad7643733d8eac547d4e83524fc3a3973338ed05729aa3914456b41a3e432f99f5d9856d152bf98446b7048bf9194332706be444d46adc1ea11d469c5b595f1062dce83285b60f53addcd49b7d20dcbe4da28fdf7075f2db77)))))))
(br 116
(br 78
(br 157
(pk 8 24 0xf8e285acf74a99f36bec6b63889cf34aee7cb7286f41153abf2be732b3b8449e11f2c97519ca561a8211652c8feaf12734130d5e4c9fb942f567b91339c236b27eeecf8ac44cb3e99fbd0579608b29cb8e4915a6ebc2790fa165613cc68895d3ce98e2657c07125acad94faa3203c12b56e048a4df78e8e5072c969424e79fd1e1e7485f4ee2aeaa95fdb326730883546c32f32d0b9f55d524fe478283bcb4d83cde1b48b31)
(br 160
(pk 8 22 0x1166b4c4779e8f3df6ec4a3899fd04ad9a8b76b7356c1b6c11a0ecf1eef7f6ba4ca67a5937962b8b3de66a3105f1a9fb944e7bb3ec551accad04fb3dffa825328f7b1ef072cbd878b320893dbefaa7389ded19e7a3c894c4755e85ed5547d071cb8be67322daa692c496b0d7d357a9888ca102a8c0e7d175946f5f73979c0aed17cd207833a4befd2877297aa838ea74ca80eca2141a3cfae5b99ad16e7b7a78e9074599f5ae7079fd14d335568faa1751aa8cbdef5b0781)
(pk 9 35 0x5f3f1c92b77ab2179244f2b66f67cf77b2aac93b14592f37b3ee527e4f2a17c172548c074187a8e6818a88e17e395bb607d19964c2276e34d40953f35ac89ddd7d42aa386b5947b96656e7b8442b360961612565fab1af94ae4da6a311e0b122cc1351b2161bb328e5cfd6bc41b2628398d9a6a7f11c1a4fc1a21f6b0eaf07a5d893b2ca0bab0acf68ba0b6ccacf0c20facbc36a74427d5251e0ca16971d84f7f874a9586e68eb63fb50afb71cb7aa0f085c27bfc395cd1d49ad0b942a9d2dcaf1c9b0b1d6cb79720ab60c1c4d95f69dbcac50aa54698582f2bf17db62da553bda832b67dcf41737949069bc2a237b085fc1f5d009c393444bd934b86d86e54ab144e564b9dabc9717d6d4c44e1b6d88d81b264b19a6e926796c1fcb16f345b4519fca43906b41d8a2398a763bd1936accfd357450f101dfc3693b2a8f01edc83712101d8f540708d69fbccb10b4b583ecc95a3cad2be7578badd18ece32e43913396333e9a101764c2a4551a073baf5548c578e3590f5d22a6cee8fb707ddf70b388dc5f3)))
(br 66
(br 134
(pk 8 31 0x6d8be82e053ea3c5e57f2d5d67d5d8d30a0b90fe2411f35f6f967f6e8adec1b6dd18ae6c57ce1775e5f3f0bdccfe650d8ae5f738ae6c23659d4dba42fcccc51d5e556d06e68462f924656f28c370b0bd5d8715d912611e10dc12882213d10745905bc025d33f1e1b36c6e448933a88d8a45a6ab11e4eca4df7af4616b5e2b73989cb61833b5897319b16a85fe72bd9f0ddb6d0376a582235573f185767b12b1a956dafb76a7e681a5d91ad1ef7d18e8de27590db6dc58ec2a33b)
(pk 9 29 0x398cc2def0dc1e6a7b03abcad84095d0141a3d66d285c8a7f3960a0087d1803cb2304be766881e679668b3eaf039f6b322a2cfe8f6b105eda9f866095eb4b3192b89223e380dc0a8ebed5e95599cd5d168385a5cad8e36124335ac3ce7331b5ac27635aab99ed9e2490fa09a904836d1957a62626bece78546048a1f716831d022e65e2badb8e450be2c9ae72283e6213f96016bbb011b2ad2895fbc75663339ab87d9d9fd1e733d9fd84af4656c569240546e0b0395c76671425d937947cb4a8e48ea9b199ac413f88b511a3c049b0e29e1cedaeaf45d3e8922bf38d71e41cc4cf41a8d2308c23cfa2118120c6ccf45107441f9815e6e7bb2ca0d2e6a73e11daece591b3ced0d8ed94ed0701d14320aa23706cc5229bcf6c3cc97326104a76a375d9c7e219fc44ac74fcaf9cc8cde69078760e7795b539a8ae04a25796aac5719bb0ee8c56ab806ee1615811ddb))
(br 84
(pk 9 31 0x3a7f107fa47d51a2e9ea6961bb45b56fbc0a0ee5805ac968b87bd4213dacad35f5e8a14b1d29e57da450d51422841dada2e57a2552ac3bbc13a1c1ddabb4b8ecaec7705944921b3ea2f45bd10735fbc5b0296f76e591b9c9a2b3b944fa4f1d04c472df9ce78b934b64de583ad62bccd778d6479e29e3aad8f1379c2497c5b25a8ba49b5e57a8f5b476924d2e5d798416f9d0e692f513fb79ce2bf6a5d8656bb1d9fc3aa35a127d6c3dc09f5288393735b11885646e1ddcd8ab35a77b9d170693735b2b1f50f71bbb5de53f119adf28edd28fdb0740ed9284ae76ab53f1dcbe6b6572b4bf058efce35aba7d5ba1dce8b9936939a6f4f0926b75e587ef3bcf79f51dece0c1d73c583b6b602c72593721f24d5e5761b6be8bb120d11d2e87778be0d72c3751dda6f1788534ae4dd7a8b8081c36e9e639dd95def0dc9bda579a4837651ae88ef8b1de7e493de8b9defe0ef3d45d25f6ef1e126c362f3524aebecaf81c82c76e94fe9fd69cb574aebb88ec54fcef5935f38772fdb26cee0ab317aed10813d444cfa50937593b60cb713d34767d2ba0c1cd6cf6da2f0f12b4072f99585667adacd6e2345c5f3289204fe8f0f)
(pk 9 30 0x7315b65365711cccd5d9f466126dc42ed6186ecf739da73838ed410a81d2a51817e60388b3e27904705d6bb905914430f9e7323af41b8dbdea204b25183d911f2bf54fcacca42c14474a84672eef0ca32b2bdf67bcade63a8bea48cd2a2f11d174feda017345c2f3ecad7d95d4664653b12e05c16592dd1256d53fbf097a657b599fc3c2eb639507cbe6508d68927b45c3dad8ee07db477ed00a0855d257872b3fbde3b5145aaa0d4ead9ef1ceb70c03d6d9c508cc20e9a1b738fb35b5941d3ccddceaaf967915667f418923a0230716cfb0f5baba56ddaa217ddea799eeee935b41a9d576c09e0422248ecd6b3228f1323c37ca0cfe1e01aa08db465e0b66d7bcfa95d07889942db3f88c3a6b32aaa9d16a31e288ba35bea59dee5a92053781c87bd20ccfad451080ee58dc33ee490d84de5b98d7d311758e0ddf4ff7a127b4d7ce51db61117de3586e11cd517bc0f1))))
(br 166
(br 124
(pk 8 32 0x75a68dd03a2f9534becec43f046aad9cb87c1347cd6c520bd8ed8b73df8d492c38712cca6253f197a4b8b898f3630ca5a28e4e6c645ad31ce89c35c4d9a8c129bf69884d3aaf7c157989c515b1c9d98a96a31d2ecbd0cdda3ea335f33df6ecf8228235395189c74d3aa5b9ae1c22d1459ad6e491ae36718ebda633af7987b7d0e79ba58a3a873a6dcefff0c3d698e257da2e9d095cd5a56d4f1cb18749627dd46456379c671bc76228221edd76af599be9e419d1adcdd7861de3a620bc1261d7da57ad8ec54ebd990d70fca59f389c1bb894ed1a9)
(br 172
(pk 7 17 0x10e5f65ed72c561a084fcebd6f733eae75d6824bdd074dde57aff87732ba62764fe744ac104b05c05863b27164adafb7ea9547d172bf589c818aec50ef12c3f2a8cb26513b181dfe52ad01db)
(br 76
(pk 4 12 0x6ac49a26cdd07db6024da79ad89251a921fa7)
(br 180
(br 174
(pk 4 11 0x15ff691243e57ef64acfc4e8f88b0d36a3)
(pk 9 29 0x1ac5241135bf504c05cbc723a6721f09e5586573b4cc56ced3fcfbad8903b3b841d23254be275a95cc4dc405b0fb0def1b0364f7267dde2f4bd6f0e0be1c55871a5adbab5fea73b46e0ee4cb79d005aa6e318dad122dcbe6fa2098e4ae4761f7016a4b12d52a02e17cfdf2a364c898b08b2f874dbe42f1d05044b7eb5b4cb4ea6cde6b1af19748719b26f95b4dea3d7c6b7ca92eb51ab53593175d7c8c1117e0cb767c7c1d33f368b270be11266b71d64d065bc7d9c0ecbd0bd36eb634a2506df99d1f42eef27e9b61a3e830166f138dbdc5b675725717d87d3633758ec37cc9ae5a1c5b0d716f78be01a2d57272c6c2ff323e0dc487ed1899bd22897cf6f94fcae8b4dbad0f9e22c934e00b912d6f4aa5133b513a7e6b17a8dad94ee78c01351d4feda1181dd375a1cbec635b6a6d9ba9edc308743734af8bed6b4358b76a9d3f31e24c74643f598d42139198d5fb2635f327f0645b399fcf5e95e6dca72f86d49490be3480c39de9d4595d3643f3398d9798ee48b43e51831185f67217ad1eeeb271aa6e9cc37a0e1db346605ccb97b884272786a07af99c9a892dad603ba17100b9130626839ad1e01ed41886de2f4f))
(pk 8 36 0x31aef149dabc8fb0b2a11c98a9fa9c2fa3e1e1dc507d1ea2f72f3d8373a286e4298b6b2bca6e5748c11d519d244dc144be78d33b6d874c4fe16a49ac40d5e47da9e55f79ec85e28efc2c363022cced1426db6f73de355ea7b1d18dba35ba02a0fe6e7bcfd4026b6313c0a9f99b69f54d35d6c9b9eb75e48be23eca74b1499fde53d96dbc681b4394e778d6db522c2edf800d3d3f0ecbe0dce9de28d3fc4fbd76e78d0ee2d1edf91565b757a434e7e2901547deb2231c99d8dcdb6e2762cd50da1c045fa79ef1a352953db6e202df9ed87a48aaf24949614fd4f6b609236b21de343b6eb404ced64f66bfe10321f82e0d29fd78bd9f75b521f7fab87517)))))
(br 171
(br 101
(pk 9 21 0xe93f994ce534b8cb3d7683e4d09cdeb97f29f662bcb94f6567c626660b94f11c9b379954eadc5661ccb95c92b239e0fa5cc2ae2480f7653a5caecaedaf026da19eb2cb9d05d9f1ca5d540e103049ac09fc3b17d3d89c6944ce650252fcaaa8f7122946cce74f01545da533ea3ccafe29a5f3ef46b30eec32ddab198af9bb4f71cd5d3d6673713b38fad9478926c4bbd16d8c0eb35352edc2521562acb3ec6b0c3264f7ce1013ad63512f562bb094acd24c2660e5cae94789c34a7989b2f26ce3851e224e58623533e9958dfc9f9ecad7ac303b8a988c87cc7cc931d5490233b68a4b195f3970c986abeb0bd4f3d926279fdcdda392c68cc4ede1cf6ef1569855a5d64ec04c353f198455e2bc9972de9b054bdd2e244a3dda29c6ddb5136dced2dbad87cb7c993798f772b1b79cc0aa44f158d9cd9c2a5b83883e1a97478bc97e52cd5883e0ec6fe455305ead461b42ae5bbff)
(br 106
(pk 8 19 0x26e732756327b83ea8dcfe63de89bc9263759ea527b379d6d62f117901c0733490af989b83a7ea37a0c86d1a8d1388d729fa8dc63e0d1fc1d8cffa2aaa60bed6c65371513949c0e29ff8fb46c496cdf80b94a58d5ae2ff624f6290cbdbffad8fb8cc8289a7eb05adc11c04cd14e9ee2fb94325e733fd1a3929c5c1c86c1f18572d3391db8d98c4f35bb0c7f3203b5825e24b41fbb)
(br 86
(pk 9 30 0x158716aa704c0757f2f306a5cacf6eb573dc3db13ce8b9558939b2da471278a736b25d982c2fdba1a53a905ae487cd0a2e83ea4817293f217ae71a1eff55ccfc56e703da74f4662b08bce6af0c3dfb409aa6707949a27b31799ac6517825594e963155b9f398d3a4b17e2e62f48a391cadb08545e9f9ed8707db66415d898e54e6adb10353d2d3f08be482c1a2f6dd189e121f2b6c36258d51998c787d8186aaf934d9c68e6f01739990c3a345eed09f729b51b2b98e495cc532ac0757957b51edba39243ea4b9d3caa2b19656347b5dd8ac3a9cc8e730981b1713ff52b6a48e456577b2888f890ccfc6ba330db6566a5728436c7da613328c751cada51e1f6dd524b4a73eb0eade1d5059394f19b9cafcfaed35ba5723a85f07c2532749b3309ccfd547f517b6eabc46d54ec49ae8d6317ad4471d54f6dd5ba9d8b6659f385ea558cc6f17a8e19cd0faeca3468bb884e6451868f6658707cc319aa06d245279b0e5ce2e6a7ab616da637cbacdbf558f53)
(pk 8 24 0x574c2560e03cbd949b75824665319cca0e0a32e31485f0914abed25976dba7b0bcca7e970bf9443eace665c4d901d8dac51d377bcd554d66f8f336959fea49a3da62ed52a39d399cb092dfc0fa210c1cd51e4480e72650e7b5576c1b949676c12e60274fa4b25f12d0c9756c24fbc4df82cd5172ba3f9cc9bac4253739bc44cfa351eb65eabd1c1bcc507cef1253fd31d89e9bb194952a3e228d8cbd9e8f0ac24a436c99abace38fb5ee31256128819b4a3ec7786cc616761071db1a1bba55753f1fc145fa653d1a3ca4e376556b1ef65be9448474d1d94893a5768b94fb41b9af9dd74f))))
(br 176
(br 101
(pk 7 23 0x1dcb4f1d1194f9f8af14bba48132394f75813bb4bf31be6882def62b1b2099955cc9ce67adbfd79c54f3b1fc0e57d3d4ca77390b83f84bb617b8e903b3ddb04bd6e67419ac74ef5573a9d2eaf1d4779f20f99024fd6bcfe975dab90b5953b9cac76973a17ada89fcbeeef01c04249daa3971107f9e9e570d02f72869599ffc39ad35b53d37)
(br 91
(pk 9 25 0x151eca786d2584f74d3132be56c3ec822ad036124dfa9ff121efd39e3bc973dca79ef0477a5dfc7babeaa3dd5b5211792f4fabd4779cf9bb08cb6c7d555587382b75d2e73bcc4e744d7f55f5b36d3719ba973a9ef5b0dc1273d5516b600a9f4922948063e9a8f419db9e016b7392e4dd5b518bf15953cfa650e9c54fbb613dcd64dc7d5cea2db3d4534e8b8255497195d30b14bdbd6c0de206d3d4e0935aaa88183e32b3f9633704879ee45defeb26e82aa8f5e9fcd6dc58d4f572a88506a77387dc2c2f4e9ee0519c1f767bc75858a32043ed543ee76c812327f00cb8ed5b20ab1865d545364ffeb6216062e591f7b625e9dfab14724995a0af51eaae73fab8c6ed959ecae9b8a2fe1ee051f05774f07bc572f33595b0ab1abb1fe5d9f1fcca9ca7a8e33847b6f1df1d3024fe3b53d5e975da088ec4ac807bd47dcbe90f7610907bd6d763ea3a3fd7912e9a0f3dc255e4bbae8aefee5a8c1f293a409d3c4c2821d1b1fdd2050dbac12e5b38feac77a8a0a9ee252e9a71eebb612bafb2b656a7db01b9793425c46526d2b697e97ad9f4ad4e0f2baba29f76ca7f41e3ff)
(pk 7 17 0x3df3f4816fce7393a6c89bf059c5ad8f6e97bd4868769dd037ada172b3f8fef79adbf524dbf1c80b96e945c39ffc4815e62ba491f19a0df5c415a38fa72b935977cb2ee162782aa634aa9ba2e6297c397f0f)))
(br 106
(pk 9 36 0x1d2518b833823ae73fc7252c320f17f2fb41590d034277f3b02566e973f2c0f06b5867548251c76ec8b616986e509c5acde4b1073f96412d8671b80d122c34cf1de0497fe4129258348bf3c18337f0f6314db9bfaaa60eb0c3bc12070a1d166b1988ee75f66f62967157695378ea02c5f1988e098ad7ec8350647dce963ffbc7d83c06fb7fada59e932b898c50699ef228f0465260c3468e49a0dde496666221ccb51cde0d579821d6783c25289192cf7f3bfc47f958c9329abc22c3339bd8516fe51cf7c162437578444fe2312c33747da2d5e493258343aff830e7d3e2695b8fb01417578341e6b458488f9941b12c398bd9c9417f4bfd0b8949a222584794470befb4c50b0165f631b0926111283dfef602d0b45bf8beaf61a558ab89f58e99d1b26c330e0eabd0b4d89587c22ef2955c4d7223b1586c4bac9c321ad8cca7496718338dcadc87170c9241e193ec3effd869b8fe32762ece9c28b25835fd721b1f6b202e2d3390e406a882ffe7f90c0ef780efce53f8ed483c7f4b00a0bdee84d3e71903ea9ef068ed729b5b40e6f4dd5f3)
(pk 9 28 0x7f72a88faba5c4369756a3f9545345ea70d9bd6ec559624a23a8f077a554fe96014e8389d823342d7223b0d551eeb0db15499d0666d1c80a3cfee2a7f392e72f399d068f0ea6e07457e75caba0223bf56ae962b8a3d4ea2aa835b4a49c7f72ae5894120d3c0496272bb9d4f9b934e27f074bbac036d552da2a6f3213ada97039d8c517b7ead04aa2afa69452cae2319ef408ec3bc4a0ba0c83072db9b839ff39c1dfd58131247b1352c87c0ec3c47f4986d554eaeb224cec7b13978e5af33acb9dc969e01d262704d891dbf5591d25d487f07c689b05cc94f17c10c4a09ad7db15577e0ea72588c3fb56269e3ec7202ae94ab0cf7b44391a84aa2ac1282e859fd65c45383e41f3f991d8f685b8acc126e0eb6e9268595f3f8ec474f0d47564475c8cbac764e3f5129275f6d03a97114da746b569561f1cb8896235ea9e6ba21b6fd3))))))))
(br 182
(br 151
(br 188
(pk 9 24 0x63413b7409f21a574172e5bc6f172d66a0c12a2cddec096680b7733717ad408f649568f4f977512314713c0c11ceee6f45b3cc9a547aa78ed0682ead2b8926f069dc8d4a5b4cb1f0b3c734aa78f48682bb03ded84ca57094dfbba3e3b9d8259be242dbcd9e3bb32eddc9d9b1795c951af3419a5f2b7539bd3734af8576aca1996ede37f36b29e3e091b637f36a8f892091ae0a5c8fabd105bc98bda2c3e732dcd08d4a82652b9f227952dd4e5b68a2da4c4b1a092bc7f6ee986b6f2b8f536af66e6547d6e2dc3e8ab4ee097f1dd44b6f356b96b726e0d28bfa288a22e6a3ef6c51ae24cf4d7f2ce6db633f2cb75e9be89cd455f172f6ae47f6e85baf1bda6ca53ee82eee0784ff944d7454fc4a095e8931336435d9a6662f1ad945ce242f22548d5e657b5688957bb9f2aea892a2da241d9b3282668f6774dafb20a9f35fe4b6271a4aab8123da0a9d67a6653b92d7305cdb53c9aefce6255aa73b8263e3db9c34259df45cb56a0b9c668bdf)
(br 178
(pk 7 25 0xc0ca74984ab6a0b8662fafb09572154173782f2cdffd9ec0d662fae5ed2b929a164f9866343935c8a8f6223d037ae5c1675ea3cb90cdec519bdb130bfe53f0ba9f8e86a4173351cb8beb94fdf227dd8ec5378774c0d3b2b883fd206f3ada59e9b37c482fd1a28ef75abc8a3b13b961d4fd892b9954f3677)
(br 183
(pk 7 20 0x2bcf66f0954749a6cae22dbdfc85e3546eb1bdd7f219a1aec5cc1972cf1c0ce0db4f49b2f11f167b4baaa095c33eb0cf1cdbb0b96f8c7a1e9beec2f4dacc124541e5916ab07ae29bad9316cca972568d34abc431d25e0809827b1f)
(pk 9 33 0x2cc638690cc4b6dae6b8a35a7499890cd93498be765b4ae0d9701633b9a3938beb747dd7d8d1d57a57ec9b6c64ccc752254951c70166bab99577819b602f25b0d9b0898195c1b7d98a333db4dbc3b525cb7380b19a6c5edb2bf587fd1ee449d3cad844de67f595e8c1da8cf64999d8d890eda83dd6db45f1a62434af3f09d462faf0ec2f2ab5b1d176d9eee40546e74bfc8de17f1aa4b269b518e9d6af0e934d233c5ff9459629ab651a24c9aba5c4e758255e979b7c9d71f0755e8b83cad95dd6d6628773dfcc9b6ddc37998dea69d4184a4d9380b117892f524c7f2673bc126c1a626dadb3d1bdd69f94e3929fa165717c66e6a34de53d89b5d263d19db6ee5992604092995c661c919b193889af29eafcd31d821d8a77252abdcc12e5a28332abbd9df63281182dbb46a9d1f55a391f2aeb893afa31bcae3b53c5fb707a77c696705d366ad75b55e1d7b29d4f25a6c85d995c4ea379c1d12746bb17a922249d3657759d6ee3d15fe44324df277dba17caf3313c17f95))))
(br 166
(br 124
(pk 8 24 0x37ef9639121b4eab4ed24c5b0c42c65997af669612b2b8ae6499f63b0cae36af23b4777e31d12cffe192192cef9618858d420da184e1b7fb1f13e40aa2684d29a1bb1b0dd2214ea9e45f12374bdb084aaf2c7412b84fe26b5f6a795b5d359b8fb21db9d256828a14f6a52874498b5b95b5ed50d5cd595b77d8d61adcc4f156a16ff22ba5f2a377856074d1ba277cbb58c7bb30dd6e13f16a3d8ea8cc6a2aaf386badaacdfe248b16568dc8bcf2b71ae75b9afdf6328a1876c6f14b0962f4d5ba3e9d6bde97bfe218eb7e272092d868b17)
(br 72
(pk 7 18 0x19f1aca36e8fabd068f7bdb8bd1f35b8a8a3d06ff21d9f7af6350f61d728f4ab390bc2c7b4521643e3df129f88d72c32bc6d1e4eef8030e858fb4eaece857aef19e04ce4d9d2bf42c25228ccd6c35bab5c7196f4f)
(br 176
(pk 5 12 0x6de30d8760a9c9b993f939e983aa7a79cf3c47e0d69a6aa7645)
(br 76
(pk 8 30 0x14e9ab1c5e4529b46955aa7916392c5b5daa9d1f5521f3995d16d54ead3dddaaa4f0bd8dc735e6cd2f967a3e04c6af84f308157487d7aef319a8c90dd1f41ed7c6bc58af8c69487c5a547c3741b3d7a20d5d2d5ea703e705a9fbe6353bbe860103ed9a67d9ae8bdf84213ddf6e699f3ae8a2f516b97353b188d33059a45afb56fdae82eab4f1892bd7be56e24a0ba3e07528afc490fa3ef922a0b80ed366acab0b)
(br 180
(br 134
(pk 7 21 0x870851e1b99e69ac4eefe990bf90cdec2764d729fc784f5e075e866df163dc6d8cdd6f5cb70de0f8c4bdd1ecddbfe91ac2e17a16c7d6354feb4dd6e9c5246d2af9358f55c43bda7e1b5c9a88db5f00ad5493586d45da3dc4b1f1)
(pk 9 25 0x1af0e8b13806746b97cf6e92b63a0143aa86c5f6989e57ed0cdad0bb54eb8b37125d2ff76a9c0acfc615cfd8664e2d6d2b6b90ed68f7138ae8735ded3a0487dfa3c87138be57ff064ebe322c50938f5765bacdc6a49631aff866aeac4a138a10ea3d0faea729fb6167fc7c7ba9285b3e0c47a2f3eb94a9bc368321bac668720d5c5f1ee1643f5f67a3f7a7c8affda683453d6bb3747d5e27295bf15ed4d6d31e93dd2a715cbe5ccea3c44a17ff172d6f4ab065c829a48a85b384e1ba895f99f16c62ea3e8333d5d4d41a896eb376b2f7884ea78f0ddaaad29dd2ab0b2291805525a874f6c6cddd24567a9cac4285a8db8362f34c89af7c9bc7ad775812a6d0b7c912832f1a99a928f2bf6bb75b72c7abd22c3bfc7b9cb8b75a8c2e6795ddbbc219491ba3d17e9b19585e695ab5c7d8cf27df9554edfce844d1e742c63ec0ea7369457ea521917bf0d5efc4e26e95674df977d6ca75ba14eef7bc2c8a3ada917fd5a53e6fdf))
(br 68
(pk 5 18 0x47def3f735c8450b35b3228f61c75638d719569e7b6186db61d)
(br 106
(pk 6 16 0xb3aa634928599d8cda566e82e093ae049bb8b7e119555e82eb96bb7eaf2ad6d3da16e3df00d698d1d00c1f)
(br 160
(pk 7 26 0xe716cfc2edb76b98128db8fb21867e174d9eeefa0da96be03bda3e296bdf2294f7fe5bacdc2330ebab49fcd1d975b77d2cb76dabe9e1ed7ad486f947d3715fdf83303542d7c8973660b0047ad5daaa872249b8d4677a4defc8bf92171acd1193777d7a34b5aa782f85d546627eb9cc663b43db9cab26bc074d27b686a0457fb4cc16b7557347da64935e0bab)
(br 188
(pk 9 35 0x55ef95c6bbf1f6cf06bd330387cfa0b9555c6b35b68775e5b50f86b1dd7b96f9dfc5869d6bfc24efc6e74a48eca1e65790d5d67d8e82e076353acdf18cfa1d35f2c6b9b0dcb37f5e5cdda0c7ac61a5ff6a294473aa72ec159b9a59cdf8e4b16d59b8fbd71bf13da949d30d2e10a4e07a6e6cfbd31287226bc9fa1f08dbfd721ffd05dde06962d5ffe82eb6b1a232b8aeff06eb75c39c5b52befca2869677c9677c4a236ba1732d576c332549ec6912bb1ea6d9b5445e5dceb266533c92d413f5c4223c4cfd05c3586dda8fb1e7eae14aed72dab9ff98dee5baf5b1aefd9b8694ae52d6887c85f1ba61a526ceabe9c17b5614d98f8d1eb9a0bbbc6375c426b2859ea71ed0fb75b1f65b50d9bab505f0c67f5cae7b8ea9ba48c6bdae5892ba3e27f90d70b92d8e7422b93c0f8ff2f3a135885937ca8b498d39b513c353a8bdcd8ec0d722dded6d7c7ad25441cd3396bb17e7c92744fe4d369184bf5cd77426315cb4aad2335e3e56c4a0409b441a6e99124f4dbe55a1b6d7c73bd51aac631c5b49178d0c9d753b6d05e9e21b5c0526c6c4f178370f3f1affb195d52bbe17a9c7553d3635b4b4c764db3f89a497b5e7faddb7)
(pk 7 24 0xbda94f57871eb6d8617b3c7af9118be0747db6e6c3339d8ae3635c61ae7b1366049ba16778eddf2185fa617b4c6fb3b70bc6cc6d7c331a1c8c1b35ddfc6ce4fef49b619ace85fcc7bed966574fcd36b2cf5c463d42d8d2cbd7595fa166b0db1d3ea9663b53eb401858ec3b4bff))))))))))
(br 171
(br 106
(pk 7 21 0x3bdfbfb0da61fda10f1f2a67f2252c9d2f8ad7fc20222795c4aaff32fa4f7092ef8368e1785789e6230543d850ba0b8ad723baad375be6ccb355034ee7e51ddf16c0e733b3d1cc3cfeefb5c7ab2e3ce6130d1e8c63589562fb8add56eca39ef17)
(br 101
(pk 8 23 0x31586a3cc5b5673330a8442f9b379cf26f90dacabdd618712fe6aa706d2461498ffae27dcad8d7cbac1aae624af3f09f7a301aa4ab97b5ec634ac68af0c579f94fa327edf76149ed5167989f3329ce68bd467613cac04c4c578d970369217f3b36b80b9f436c256bb0355cc3f863d4b757d7aa7c6599760e4613cae7e525cdd3688c4f138e4996cf67c2f5983b0e697203e4ceca7d1966bb72b1d782a7d51ed397e43fdcb0996ed6352ee61b29376b72be7d1fd760e26cbe185baf9b53)
(pk 9 26 0x2f4995eaec4bda5224fa6b84a521f595c926c30d2ce34bb563f8cd5e17d260d17f318181b37cd3fb3309cc5e0e416335521f634c4ce20da9486fe53e8cedaf0af0cd8cb3299cc31fbb15946fefa598176ee4c7f5997652b29ffc4f7c62bcea3361aedbcc481b4f379cd59ee767681ce38d493595b57a8cb94737844ae569faba64e6d8c3fe251e6f3b028fe9751c435e53e8cedbb274de57a920f1f61a9859a4cbae56195b218efacdba7b19a9c0393d5824694dbad09899f9ee3562606e3456c49e87bc32b24d6e6b2bb8b6e9da2d81cd657726dd11edee2fcb8c4e11261a973131278db312f491263e6e45b0a8365d8957a3e57ab65e17e189fd9b941243eac57ae599392ec4c7b2b3d6145d4c57195aa2ea3b88bee95504836ec41f1694393179d66e576dd21f379058cd8d4bd181)))
(br 176
(pk 9 23 0x137ce8bdbacae5f2ff0d77961f014a874765c8dbb726d135d556893e21d329c70d1d0b8450ba6dddff9766beaaf90d29efa3d81184375d0bab5ced3e936d5e1d7b94f3a5ec5f167493a7fa69f7a4e4a172995dd65d998671e3eadc085f160ebdc47ba4efbda171d6fcae9f835734f074f7077be5d11e2fbad9361f679940edfa76ed17547b0e90b956f8215edc479ba02dca4ad7855ec1d625c1683edfd3c45d3cec9aa7f5916a3989a7b3eeb705855f3ce2b836b445ceebaa8ffa78becfb5d47378ddbb29e9b80e1d07aab5dac0f51df234a8b739ff4f3fe74af85fc51c2f7b298ccfa8bb728eae17a9f05d2a172edfe7fd3c1453ffda7847317edceca7e1f30a2deeada71edcc3db5edc1e657ce13f8be1268bd1d36117cdc8c9ceb5c058be2d95fbe4366f758455f04cfc3e5723dee733b97)
(br 200
(pk 0 0 0x0)
(br 106
(pk 8 28 0x4120978f41e6904ea666e73f9f496b74d159ecfe139999fcb1d0bdee35b4f8bac7fbb1ed7d5d67bb0319aee16618ec1a1575b033fd98fe5f3be7f28c17c23bc3d768b2858d6ec69372edbf77967d2fe07f7c0f691fc8d060ad1767feb7d715b7f5a41967fe962b0926d67ce1ce1b660432fa5ce07a8f8903ebcada07a9b4df8955ad726e07f7d066fc249b4b011d1f5366f21ae42bcfefaecef8eadea976b3037fe0bb889307744de0956b37174b9d07f4ca317036cf3)
(pk 9 22 0x36ff2c93141d5a68673601dabfbac49b6e993c55cb0c223ae3584ff6f12624d5a243362677c3b5e353b59634ccadb1593088ea430dacb889d723fab5115cd8ec8fcdd5c57c3416beae3f94aada63436d29c1ae71c9a78fe362b6f748936789f731357a6c25069ac87c226b66bb1ffac431786d84742fc6ace2403b5225fed731331b366dd9d596137907ebc56ae2bbf8961b2e7f271ff9507d9bbbe4dca27f0904eff1ee215c9c340d185aab24ecce4ade23cdebb03f2542ee2351137f1fe0f95ffc06f29364e43048756f73f48b3e4b4e166adaa6ca6d7fa0b84a8595cde09d3074a6570163a8441be7e3564c2016ac0dae9bccfb6a92b27259b3a75c57451edd6cfe61dc95e5c74ffa9c57bf219671e06eeb6c60737b5e746babcfed507c354986833974db971ab206ab94e33eb4b7b)))))))
(br 151
(br 113
(br 49
(pk 8 35 0xc28b82f963826c99a6de5b7476c49144e8f8be11333e425ccdaf317c821afd4828b7264c7a0dcf92e6be30c163b263b01763536f924c87db76982dce731f81550311c9306a9ec2ae6147e292e3b0d5c709158d388fd9366e8f83d36ff1df334a9f934045478256c76c0d5e661520e7f3d8a5725fe4ca0f0fd4228516e2862e542f91eb6eb1cde4931da0b0d52fc66241771a8af4f1dd427929ec519aba47ffceeac34c9c6ec6e6091ad117ca2ce5309e97e2f904fc6627721ed9859357a6269734b8be82413bbfc866b339e9fe0ff92bddf478548698be5cc1a2fed80ae73ba08f59f7ca2fc4573b98b34e998855f282b69adc4862fcd86a6634a4160f4c5ce5613cb)
(br 63
(pk 7 22 0x4ab4bf9a5c8b6a4143e3b05f076e986c953f05f2e2a17d35ea23f9e294564ab20bb89889c25424d97305f2c9b1d2e771ef5f13798f71e1e5139f11d95987e0954f4e6e76f2f967cef8c6aca6112c6e51e6d3717c8f58cbd433b8276c82e71f2bc3ac24d9d809271df31955b260ea2ddcc3f273cb9cdc455b6a79cc8b0246679e91e1fcb)
(pk 9 28 0xd31983c3a0905fa705b758911c7fcbe6e139d8768a71e71cffd5ce20e93d68e7570e85f97db25cf21e554571fe2972c34f20b1c3ca4d567e515639b5568cce5b9cba6c27734d95e084e978f20cfc333c9c52e7617b1e9e138f297db0bcae3d1db269b7cb9e2d79bc9429ae4ac501609a923d4db2617d5c769fb3edba4fc33278f0cdccf2731384e431fed95d7254da923d7cb2609e59063e2dab9e698be53402f3cdef0b2623b1c772fcc160d194469a72e0b98355ec7218cd5df723c97a28247fc8f4ca29e225f36d4fe2737cae5c4ad8e480b67c972f826a48f51e9b12c544b3b079e6ac3da787a3cc18c1630d7b2766194089dc3e72cf5f32e25f0cc43da79476c7b572bc262db2f36418f1595d1ea788e7bc98be3bbee4795d05345eb92845f9f91e56a7b8e3e2f21bccd2b09efbb262f2fb97d8bc84e463d0bfb6c777)))
(br 169
(pk 7 23 0x1cc7423bddd1e8351c439e71a2678133e9e4b823a36d06a6dd2e2abb68f9ddd27f4153f4c8a9d3a567049a80a8e0d41b17910ff84e67a98cf5e67e3bfcbd831b9c45657d8e2b6b6638fd3f3155cee3b0363c6eaa828f9a74594af13b4833e257d9b83d541a6573a759f2b0139a2a0cee67f2c12d65141abcee652280b8cccb73e3)
(pk 9 25 0x33d1e8267c344251a3aec7647fcada435ba5c0f049724d3bbdc731d775e04995762239d95ea35ef455b62f98e0cd8e51c7e19abe162954ec6920db63eeac34c580bb6d6e1ba62e5d785eaf11044d2c572cbe6dbe5dc3295f80fbf4d2a3914126771c28bbb1662b49bdc998e13cd32b585663b0d1606d70a936ae2bc51dde9064e2b8ef3c9782e0e8269895fa6dea10e897ccf6b35e0abf988b19add3f0fc1a15c54131235d81d1a3eec988d75f8af8b28f81f37c8be15c219abf22f3e15f163c21bfafb564173618315878ce19d595f80be65ee117c57090a8cf04678f0137a42277c804c2139e2b2ba089d7dbe52e47446a678cc2b044b97078f22bf395f2c972b07e2b77ae651c9d494fdaf45c76cbec679a5735b9d93638bed7342efd639cb8ecee82326088579baecd5a6373e56016ef163a11394fffa229f44ae3315dad04eed082a50b3e5e73e21de2c1b59e1311dc6dca23a16a358b22f370fc6bdf967fee729e144c50b3c3701719b3e5e0ff8972ee11d9ee7179dd8d0fc2aed2e1f1ddfe822756b0f847dfb8b290bb3753c8627737135ddf6c734bd15bc1e307e1470b8b9657cfeb2f60c337702b9f0477c3e41b3dff2e0fbfc9a4cb1f)))
(br 156
(br 105
(br 152
(pk 7 22 0x7fe6df90e86b904dfeaf77a4b12cfbfdab198a0708ea5254c022881c535b7fbbcc549aa9890dab661858048e08f6d42dff2e62808795e0ab154cfacf986929b759982d8d1c942d0ef635827685fcc369b75f67c1342d72690790c2aa3abca6971d447520d)
(br 124
(pk 8 26 0x1e4c79b8e78ac0d4767f13bd1742c64b368e27913ab86edc9ce1a731babddf8c56a66d7b66f3a73e2a16b90ea921b7e2145ca6a20d3495d161b9f61e53b2e37ed4fa9cd3adba33758c955e1543ae57da8e0d66d4515c8e0e3a7ce690e93af56e13bd9c4f2cdcef35b1f542d3b847b66e640dd9eb742d3a239adf3a6e0cefc3a77a5d6e3cb98fb6137e9d699deb71e7143cbafcd37d61629bfe63ec42742c639c5aed445d63e233c5c9ded3bca42e87864b89f53465176e45ff)
(pk 9 25 0x16d0670eef59269499d138ad9e43750fd78a59198e4bd80997ab964ea16c6bb66719ddf36358ea2f62ac8d934a4dc9423257c725d84ed3d06ecd3696e698ddab3d8d9b8086f2376780b1b378b8d7fc57dba599b4734d146dde6a41eb99bbd65bf296eee0dda8f798fb2be0537f659bbbe523effb3c7d8b00c11ceca28af9dbcf1916e62ebb58c8a93270e48cb49dd93651cf61a52454223dab673ab95e5268202646a26e77d5d2fb69a32b22cbba94136e8cbd8a61cb28a79e20f10c18b0bb6bf85de21d941a38476ee517dc85f0b989f4d59d289c9e42e6910af557b4bd7b18d1405f40175ab3d8fa4e6bf77d9ed44369ab8d4370469f74c42046a4683553c8ac7afc9dcb726583c79596b05e32b2770ecdcd03ccdad5c43d10546bbf9a167b16caee50272dbcb8e63ce6d1095f8bc471908a79b2578f4473e12dc3d8cce26f762bdb2927d5d9d40d3242eca2c594dcef9bad66d8d947597587a1ee71901c705f764b8a8f4113217d1cb23d5271c47cf46e7407813c9b7c4020156b2ff716d875a2c64e0d3c6d556055c95dbf3515b1ade2b1cae2bf58ae08af26b927b88d5ec77ff9a1009e50b7765)))
(br 123
(br 153
(pk 6 24 0x15d5973896a4e7e2457589cd64ded178c88e7b2b8f472436813eac93732cce051d5c43741ff86e92edc77d514c836f4738bfdfc77b3)
(pk 9 26 0xeb04fe277835748a32d9c04edcfe67dd814a629f6abab3bd1fda4e23bc1c784b235ba3c42054b9ca77ed02315dd0566a8ef5911ab43aca5bacb9e7b98975a8feb0bc8e9a7f3428301f2dd96ae8cbcb23d65a4c9e1f398d84f599a59ca6371eccfe2027594c6e6912df436adcef171677a4521bbe67292cc97c44e5ece976d60dcad951776845eb65d1a2b592cadd2c0688aeb963735986dca464dcbc227453afb555448f5339990d874ef818672cd4c4efa3fbbd5a659373486d5e5818bc8bfe25a3dc471e71c94bac8ee8aa3958f63ed2c6e56b8fafc229194e88a65f7cf32a8be423e20df9cce0d34814089602534e99c86e59ac0ae23693ae26734f7c974199ccb568fad677b96053486d47b179526fc0504cb029a56436b8a886fb465314ad1e657751ca546a99ea34ed1dff3d18a56a395c64f68ba099f3c67e234f9c6e1af8a8e561d414ecd39ecc837321b095c37771f5349c4a405774518b5b1e2179d26e8ba3d5bfe04fc5cab3328bcaf9e4b8dd1e11bb8c81409fe368ae3bd9aa5b))
(br 195
(pk 9 28 0x14c113d4c41ee720b0dbadb744e6b10fdcb1cb9e6db069a52b1e5b7466b95d9addadf9a8c92292d6d4147a2c56a44791887adb6813df2801c26b6526ddbed0fcab92195b3d94f142d986168a26eb1a54dada56610d5c9ad910784374bad86e439e48698b373d4a506b2591194f398ef40201ed29814a4f6b2835e96c8356a28bd8306e79e58e65bff8badcc316610664e3ef8a14f995f917763a8bd7a259e8f2db0be1c57a397304261e85dcf0f46e16d4ccf454584e0a75db87975dd8a6e6eb198f5b63ce108f3cf31c921edc8ad64fe22b91c73827116d934b85be53bd6e73e586968eebc23960a906d996d579f1d5b758906b9ae26ebe2724dde585bf6d9370e4d9116c75b762b9b45132195b336bda6a8e238e84ee2c23d074d7b457b739587983de2c4c0d67e330ab50e0db91ec976d23e16089ce9372999c1ab33b55ffcc28a7fb8a9308f48e758f45d22d0ddb8a0f7f)
(br 213
(br 87
(pk 8 29 0x1b5255a161b5c97a3ca164cf6e70788c1ecbc660a163a5b9edfc05842c44ada51322572eec3e667cb38ad4d662995d1c768ca6c1e8f2feb1363a858acbc05b0fb9c460f0d9071ae50e49b8a8e531eccbacae4e2b044ccc47b09e1c5b11bad5a34a77aab266a561a3e5d6a2af1c1b2b08b9685a8ebed9324d72332b8750f8a0bd8eaca6a38cdd8825edba432b6bedc4f602cae237383cce1b4c45b06bac232e3b662c551d6ebb35b0fa2d8e5ce33e4cc1d61f27191f57ab75375e1)
(pk 9 28 0xbbed5ca09de1dc9235e78b4394db643bd99c6b8d4739766aab710ed7fc42f5ab747b8f1a94f888a25e37f3fdcae2db63afb7590595b1ecb95a751d784d63308a1c65568f0f55cc3b6cf5f662f28683a7f1fd5f6db095c9b995d677a1cc81796dcb3bc64a6454e81afe1bacc0d8f57d9e0cc35ac3c1117a5d72b73d92d554707c2c2d9caa38ea7243ad163993b76315d8ad6638accddc43e3deb159caaeeb8b0b607ab9931dd8750571cd6a263b731fac1bd531c5b8b29198cb766d19b82cef192a3c64ff90c9de59ac2dd11dcf255dfb9caab78b2281bc40f59b89dd04fea41982b267b7cadd766df29f3da628e89b91acc530e915466273ae4234dadc26a3a625376b1aac7704c93713de396d2999326c7715b97aa6c6b97c826223b99c1e4da98cbbcff29826fdc48a779cea41e47abbf9ce6063af69ad17d79e1cf36530be1e2dd67f96d763d1fd544bb7ed0787b77a276ed8ad0ccf15e2f88fea2db5ee36bdf))
(br 222
(pk 9 28 0x41f13ac4e3c8f66ff8e14eaccfe325a9c61d5422239c5bf3210f3c475c8cd14e58f36cf502716de28d48602ace267014b33a85fb50b0eb965d339a844c7d538b35964c9de7121158c9f4660d3535e3cf1edc4e23d9709ed61e4ae0a169d38a1a8f0613c6d1a8d7c477e796eb1db9c4f71e00f29ecadae54763592399e1e4c88efe2b4c9015f5179ed720d479fdc4868588f8a42e4362959dea340514eb73b315d32504ad96ea3c1a858c90eaa901d7befb880acb29b672889f962a0c3aadcb5d94ceb31d5b9280b0cd12c3ea4f3312f685851568580b293d9991c3ab990cebe5713d9fd0b5245411c0b8a167b9739854b6730adc98a3fbbc39d60d6d9dd5a656411a655675bdacab5069d59a17046844ec71ad11d442b741aee8e460d7198d585bc9a624c4bc6a2222b38ef9b26e167f3dbb976a63e587ee5bf2b609a62ad069ed36eb63905cbafb14c8e314339b771d25f88ac2fa4baec82264f904cd6b70fb9f5457653342cf13a623328e64f1df387ce78a2096c44e6c3fd63380718ccca226a078433398ae097bafa621d04c4e4dbd8232e5306879e2417f11cb27b1920277aa8e482677415f55c95b11cca8e62d9c3cd)
(br 204
(br 49
(pk 8 25 0x14b89ed4719a62277cbad0e2b1d1ba3d5db6ced2bcf7d2d5a374873c88f898a6498b1e45efc53ce22fc5147b628128b8ed896a2bb4b95d0e23a394516b959579e7135a2cefd1c62b198dca2db0dc051e527f0f5998e45f7ceff159652dcf65ba6ecdab31f64551d7a029d3199d2cb32ffe513096c3d2f5d9f5d68f3f99d6616ee47b75e1f0b659919de6adb76aee8e731963accd9670eaf87ba3a62639d36f344acc4ef9317ac220b6a061162ace1cb27b015f7367316c1bcda2ccaa28f0788e117f912c75dab8c5e6c21d2943aed5cd)
(br 63
(pk 8 29 0x5e115559510dd8d1edb2b677cc58b08a3c9ce3313972635f5b30dbaccefb0bd91e791ecabce3c917feb347f58640865bed1e2395b4e80bfc77e1ded5cb32e6db7e67f16b6118cbfe430172ab0671656b351630dd6e77d947d5b63ed1eaa02ffbd1940f984b05bfc9cb7e597a2dc58adaccd945ad1e39e1327132ab9670e439fd72b3233fd462eaf8d4aed9635216c9b2f43b959e55ef885666b633f948785ec731fac229b38c395c654dab03d6603547f47ddcd)
(pk 9 27 0x8b22f8a8a94baec66051d4d6c735613c8c7d64645c46ae5e94ab1ef9c76b50276808132373a1e8e119a957bf3a67a2dfc72c1b1878fa8b711eaf51e56d4407fc8b1f6ff017115e3acb288b874ea8e566901339d7fe650781f54e38d1eaf8ae6b64c477f8758eb2c551d44acca4c70aed3b34e672e3aec0a53158e98f843275b299833d78c1e70bf98e9b3d94cae1d57e198f1b736aa7b01612287688a4e4d8e8b31e6c658c9b572f2e58a4c4793db14a7c497db51cac3b0f6eb3138b24e1784fd78427099ca724593ccc4b24721efb1317c874a6bb4d97bd9d7930f2228f63459e72e1058e4c397d7955c62e1b9193431a5169465cc40d8d1c9294d865d70ee7779625b742275df6b911c2f75e28e9b79536115d8d6ca23d94b0ad329f6b9b2c2432b6579d0099498a5f6dbf2b6fb36c74bed4ce563dd9b6a4e526f6ee46ae5c23ac7a7dd908d0d5acf179)))
(pk 6 17 0x57312ac932b63d8e8c98d120b689c257334b88d8c3a49b92b090f490df310b3dc3e34475d984c25bc71590ec5e6fb8840b085c391305310da5c9301623aedcc77c715ab793)))))))
(br 166
(br 116
(br 78
(pk 8 31 0xcf2b62be44e56cb79b1742f98bf467f2c7ab71260c9af70f78367a088dd6d4048f3fa17aa4db58036d450b6b69ed1755598ec466b8f068b73abad5920edf667abf285d622e6c3aec1d62b0f262eeb6f5fa0241874ef4520c8d54138ed9917d245c7adc8b2787bc1ed99eedc720c5c768ebf8bd1d4d99ea12bf7eb290b3bce28de7c9ac573acdccca6a43d9e213a09365f6d48364ad9d8c97c4df6add76e9b46db511b3f066b047a078e35e71933d8b0e0766ecc829b9f9371707)
(pk 9 26 0x3b1d62b8b0d0e4108b953f75afb2b9053f02259cf9c3a5f15d16a3c586d48305caa1d73a286b0e2bbda1627611373c8b056d1190e85a7ee76b5161a3e2e478af8dd05d0b2296f17118f5cb35a2d86360c9e68233ed44ec2d6c36321d5b60c28e344627815eb82dfa831f67f4171dab20fbe333b72875cc5e4b2be0211dea2e45c4e5f5d86bfa95bc2634af8682e6788d587656d22da7e33b61a810fad789b6ef017009de831de345d36c9dd2aa0d9191735cf1ab5823e78e6262b80cd8fb33d143bfd1cac761b0a7e64f1174e84f66b42d0bb371f6ae6b6cf59b6dd233ce77c741c35b2bb1496e713b0b978a16c32b5b6c89b2be27ed1ea88afb636f3fdf5d836e656d471ca21b89f7a63cc48b9186a043ad64786d941d8b1ef0615c0a8acc3ac52bfd1ad90fb45ad))
(br 124
(pk 9 26 0x27115a689473c371d5d7d4956b9ce62bb8839799e4271339a63e17b2aec1ba0ed639c1d310ddfed771ed08a0ead196b896d50587c05bfd9f5da6227574caa267f6be718508898399c11c9912653588c1de556bb4b7e79d1041dfe8f8663a4b3d5525acd173d914436e8fbfcd2230162ba6dd7c05b2609859ff914af6ef6a792df334ed7d33bf4edc64331b59da69abf380ee90ea6c763a8c95ada675755442e77cb945fcf1ec38c667c49ed0586cfa74e63d0169b21f61acd8ec511082f79f1d18a3bca3226d3c969890ce7670e4e95d9f1f2fb2b698912c72286e03ff954afda4b218d688adc7c46cf6babbd1dae4a448ed81b0d84376b99c9645b77fb189b2f652b68f936d635bfe1c45c51150c7a02c6c43b943a8de7dcc628ea095c2fbb3f4cc1c1d43adffc6461116721eda4173269999faceb398d918598d83e398acf86c9c570c9ff415daaada6b8c01667c13363be4bb7cb1f26e4a1a562692c3628d3079b3fd5c0782e55452596d2b89d05d04892edde198283b459f1af68c9fe49dfab17dbfd366495cce1b37e1b7f89f950b3d97de08c8970e411d6115f147bb3d78b)
(br 172
(pk 8 22 0x738e7e57b1d9495f8bc67aa1db5c535b8c56f9ca7abe3486df9ce9fafb5b446b763d033be8a5695b35d5cef5b4e85a0604577cc171496cefffab05f4f61b5c6bdea956bfd3f26e77f9c462f8b60735c089f6ce7081abb0e2e4db0d3fe930c57a0657717fa2e7bb2598227e961d46b2b55e2c5702ac8a2be56b6b5d65493135ee199fb70aeaf9897c4c3e915dc964967bb0dec988ccd6cf4fca6d2bcd9df0bdef045f87)
(br 152
(pk 4 6 0x29222d3c5624373f6ba16b9)
(br 180
(br 101
(pk 8 21 0x5b1380b5d8bc669b7c89b1d1091257016624cd8617e4cc787c0f9f75a1f194227199149b9e738721dde13919cb675b95ad65dd92fb864d686d6e2719eb84f1de4ec6b281d9b09fac21c3e87ae84e17f3679156e6b77e899b5bf0151aa11acda5b4cc85eb48aaaa21d4356679a90ff2070becb269b0765e3a2b85f36a4ae60d1e230cd9ceb1199d495cb26b7ebe2b26978169fd3c23cbd864e1b33e2244addf20de4c2f4dc38fb06f7)
(pk 9 25 0x1b85cd80b2bb26b95db0b98cc7c80fcdda03918ad81617bbc9b511ebdc9b270234caf8164ccf03cda9154421b807998d5e17d721d65f2578f87df7d588a7b837862fbe5cc86c2858369b579d33ef60116d02c2272b6ad667e139d822408bf980b2b6e4a5717dd7d3f3dd9f13f58f61a12f15cb69b72c4f17c1ba9e366747863677d449cfac2f75f5f0b70e1a41d445be921dde43c7c39c3a88be4d2d85f67d8deebb33affad1f2f35e6fb475f9a435cb1ada449de4dbdc9c0bbe227113a74378327e054d99c368f0eb19ac44373e9420764c46c667318d99559ccbe3543327849b1184c4d97dd88757722e447a43a61e9e9b7121aeccc072941884d6efc5c769782061d632b979ac44466761ae51e438daeced5643c7d45ee18799ba574fcf7044421b9db8c0e69877b1943ec1ccb9db720d9f1f61d72b72cc7c6bd10bd945083ae5dacf2b6835b99b7be2d87d80c7d585e224dd47d0c6bc4449ae5fd23db090c463d74a7e09a3e1b5d81701d1faa2f8b3da2f8a1072ef96352d90c375c9db0616e3e23637c85e7b3a0becf5f398b787eb1123602e0d817c8ae7b4fbd))
(br 72
(pk 0 0 0x0)
(br 206
(pk 0 0 0x0)
(br 68
(pk 4 13 0x53fb4d5447a9b618cdcc868f6d9151f)
(br 188
(br 103
(pk 8 27 0xad53d562cabbf1ccc925bb55a13f368463ad4c6c170bcf46a9b8c6a0e459dfaa8a7ad92d72ad4320f6c579d70cf8d073d6c7413daefcdfe334caec74d8b63d6d996ed01f5e9a5d098d2c7dab5facdc0805cc0935aace34a1636d7cdb099a6d2431f604f7e0da4f36dada0bbf506699180eb05b0db6bd060bad36c052c13db6d5df12d5d675cb28b0b810cd76b55556ac88c4f229243d0ec7c024d03b567bbe33b5ee5a63b379769deb2db47ffc7d0e85d4d77c1ccb01ff48625909cc3a8f8bea91467ff026696b86effbdb7)
(br 40
(pk 5 13 0x29efaa98d02699a5008dd72ed13c03fe4dc8a67bfdde55b7)
(br 47
(pk 8 23 0x35e34133d59e2f43b4cc72d89e3e8ebaff36d59016b9c673278d7491785eebbb2cbbe2dfe35c185317cb31a0badaeff69495c8fb36748b22e1dcacf354e9f48b552db4837439e8bb332fb7d09ee4d21d43964bd8663eb94f6353aa4e7fe164992d4ae35d31f6fd66e7335ccd86c585ce9b6b5b62b55efb5c81005a9de0534a773dda0e7cb3c460773297fab572e78f8ce7cac95e1d7645f2c98b298f1c6a5b39ff8f4b24d3b275ab8bdaedf85ea5fe0e263d6bb219cf1c9b0eff16f92b3c59aa531fbd18a9fae4879e21d9017fb5d143567678cedb6bb1d0e04cfef99f066b3128a329242d7f9c43b4aba0519df4131ac923ef39a7dae5c5866e6c7579b)
(br 61
(pk 8 21 0x1a9cb45bb42feb3599fc60163e722af6698c7525b5b96c6dbcfa92e75e88bcff6ae7be1af9565cb1d5cc470e328bd766b5ca927d278a4f2ab90eff6fc469fa9e27b4e0b9d66327f9fc684572a4bfd05ce70e5269e5cd921fe4b68fa21c6af4caed9b525b536d24596ed6c6af5cb3aec9d776769ad8d9b00b2ed8f36ed525723ec23ccbb69292eb08e131dcaeb5962b0abeb8c76d5240aff33b9608c182667a29a4373d31a6b591e90dcae673c7612b96c597adb9e177cbb43bc0925ae4dddf2badd731f)
(pk 9 26 0x3b4377c9165b817b5cb3396ee5b587d16c0aebe7331ac8c8b1d2bf2f4f48b61ffd2eddb9e76adc0335ae370cdd7b78d0220e039780f93225cb1e9afda2d80a3926ab772c1b9e8b660673b5072ee2ef49e2da0767c465700b56bb171b8c8b26349df84f0859601ed5e8cb4dd1fff0d79fb92172747dce50b3cd63ee3118cfbbb40857d7285dadb119ad9ba0f6bedf906e74b18e1752017425f69b804633dd8ae4a0437292be389d066b6a35b05882e9b1d39e358e57590db6c4603ee79d0fb0c1610b181ddbdf03701bd3573b48335253663f6cd1ab1e7c67f1b060284ce6837d0088d379677cd49cc60242f375c2f0735ca4f53dd8dcb5da74e9b49ed2699ea3ec963557c4652d763029a405ae2cfd217522177a8126ed316d65728a009c5a1db62f59075b5ab96c677ef407cd245c19377ad89282e4b11a3e4543ad)))))
(pk 6 19 0x36c323edc86db4d9da8be5763334cf53129fd647f282fa5f306ee4c373d71dba6b6a164362ae5cec36db5ec846e0b45))))))))))
(br 171
(br 116
(pk 9 22 0x1922aec472b198d7ce1af9dfc07b30cb28922901dd79e32c20125884cb552bdb954a4426a2fadd490dd9ed073da7e45192b88d1081564055a653d0041cb35680f3a9e65fd4783eceb52153dcada9ecfb1585935bf38648d91e9bdb166191673b775a7e65592de5f9c763273a285d3d39daf8817f3353ef39cdad847a6503bf5548a3b2d83283815471d8bcde4f56d19728bec21f7646556c652dacd1e1e1efb56ee9479c5cc495bba56d8bacc767f064d6b8bb70c72f68115d3c1ed68cbe2b2a78eda8d0bb407e63638f6add1e0f3140ada4163b53cbe373ac9f83d1066c98e3ce8e715953c4f75d2564a3e8935f4a404fd15d139f580add16d6ebe592b1a1068beae8f4dbb01c076b47ac8d84f1fdac3c34376ca618376574acb9a74332d8aa0d09b3f44cf94b88b6d68f3d23)
(br 106
(pk 7 28 0xf626f6d1dbad864e9b0aadc2743e618be2d7079c52617ffbbc990cce8229fbad5f8765f0ce7d8a11296417274eafa9c715861da8a2e4b4308e1afe0251665eee51df7f916a496df9f6ac62f3a176242fc5c6370d893133dadc5f71248116d0354c2e7b3)
(br 86
(pk 9 28 0xade6272b661e10ab1a3d218fd6899164f2a6ca25e3970f1abb09cf423addb7576ed6518d24995611c40ee4c38f23e636b4c68688d64dd6e56303b26eb3e49ff50cddb298607bee352d2a2e61c7ae456f725f384756cf99f2f3422b84da060d08f8d4fc87fa87a57bb29b585728fc51fae2b090dd6c68c97c56ab5c981bad725bb6ea922fa3d7682ed035c84c1268453c687ac34ffd457eb68bab5f186618f594c3ca43e353ac9ed03dba4d91cfd56e95b0f71465eb66dd2d2ab45c5f479a509253d5c04d5d4f49ae589809c301a4ed50bb1469573c41447a1e97b087acabb6ab24655be59ba9243fd6da06b3cf57fb4ca44957924d4f7ada89a9cf95ecb710af59e04d36ad473db2633569caae07632db44567a3bcadb299f32a89927589865ee2f87a73a5f1970642fe6c9bd8d29898bea26ae545bf4adb0bacf713a7e19e2aab6a9ec5e91456d26e1a8eed4d98607c6b545a50bf6eab186ad4fe713eedaf9a145c578d11c87cf62fb8ba712b3)
(br 169
(pk 0 0 0x0)
(br 91
(pk 9 29 0x545e26d5dce0bcae798af6374d59ce19a7a7e39e9e2834a41d6619971d7ccec32e36d173a611dff0375b9c46d707a62527682a2ccaa26b326a0d198af76b357b15eca79cf15490a934ecf6713dabe4c0ab982276e50db27a67b9472184436af3dae714ab669fb1325ce2a3ab8fe229f9fbca3fab1fcc949bb26d754c53f9dd27253b17d456d710afc26bb342a490fafaa8e1dab88ea6350d26e7e7b3dd67890a0668199a621bbf8fb04ba4963f9da2e3ea03ffa7e416d7219a6ac1e0d09f77399c208ef74ee19d265c653cadb74652e69a19cc325e5753d3f5d8358ac2f6c6739ce969f8ed8d8906f139cafaec91703c2f73073245f382bd6459248be326297618eccc97615729e7f49985864b9d95d4c24a6d2f660dbacf7891469e610763566b94a683d85e26d60c83dd8654f01e6559fdc59737)
(pk 8 22 0x1c1dbfcd47ba572b22b03bfcc86572b2f6192be3729fae126cc65038edfa64ffe5caf5d81c3b199499a2d29fe038dd342a5e2bbb01cca9aba5d94df429db55e17dd95d8932c0782e5796c1432562f26e4e88b3290716dac074d225da52afeb09357ae51e6aaf20975978cd897ea7ea49af3fa62cf371934d58adab5c82c87841a5247a79df49ab619df3ec577243592b66267b1b7794864995b61ab95b3f186b956c67b59657492f1e2bc225b0cf7e24fc22c326c8e6bd97581cca573dcc6acc8ae3d95b0dff1239f1b3e7))))))
(br 116
(br 201
(pk 9 36 0x3f99592bf57802f993a16c99cbaf592252e7b1a5397317255b4a79805bafb96a495fb92a16b3d7caa216c5775f28eac489dd7cbe03e342bb6ccab613cfcca13e7d470c9cb3135e1be4e58885b6c9cdec0aa7897b67f326536e878aed4e69362482c2785893ef88ec6b92b0d5e072f2daef926eb624474fd9f038a9ee17f142bf03bbea2a4f2944bdf2b26557b3eac97b30270d52d36253f2bbbe8588b5e4995bfa7f5553cd4ae08d4ae9f958444e2f3dddf6254f62be565059f3b01db65298a08d8af6d9c49cafd301078bc0f8f09dfc57d955c0157e5c67f695f72c4eaaa4cf07b58af95ecae269a34cf550dd7a69749fd14efd11c60d9e76a91ad17b88bd7883c30bbc65c75329fc4e3320d655f389781be57b9a5d24189e895a02b2a7a88cb5a0839e818d57b7e732cd0f2bb54775f1d45e150d7ceed32b3d172e57d34b27a320ddc4cb3141bb008ad5efd354fe9e2060391cad87fe5c509eda126fb00a2856e0c79ca1eb259216b35e9885eb23372d064ee69f83c475b58af6315588e7b7303f38f75d94f73593bdb314f72f853e68be4903991d)
(br 181
(br 66
(pk 9 20 0x31504e56b2b6d8f41e13acd2e1b0ab264603c182a752247b1da085e6ba38d714352f13ab0d4744e6603a5c542f359d4454713acb09cb8a155db2643cb82a751488c3b41332b1d489ebcf01c3cdb7138a84aea5d561c9b5a0f2b4745367076d2da561cb6586da470da8e1de28547a2c90ac18c4ab6297b03044b24bd76eb02c2f1b00b3a9444f1d47615b20169ae23b459383f2500b04cad8bd34ac119fc1ddb81b263a9123f8aab95a359141c0df8b547aa83c3ae9389c55e686be2fe0ad98bb1531565fa02e96aa4b246b5701c57ad229fcd7ca591d624a5663b15b624678a4b813278ed1650b968351c573cc2b261f332cce4b143a89af1076d728548a1b9cbaf16d4662414b906c98a10a9e02aae30ec9a88ff855c874c4ed11139d9cac5616db8ac948d42ef1293f80f6aec1ccf3b7ac5b04c7526393292283d125f)
(pk 9 23 0xe3da3d6a6b1ad1f5f8d7f4428f4d2281ddb38abf12315f6c6794e5c69c70fafcc34523d5b2b184bf8a7afe6e785d92e97c517358b6c3ebf22917060bfd33c84cf9aab64570cc6b7176c5f3cac42aa35a2043efafcd6b21e1992e274d1f63e95d84c32ebb66ec6f11a9f5552c87fafc75358215da6a889dc4cc336a56d8d438d7c750d9ea041c973fa0aa91466bb5b81d496e77c4665a8827cb9ed470dba4ad3a3eaaa450709f760244fafc1e2a03a0da5166dd199ed0b61805ca06333b4c55e44b1a21d5cf42a6db40f088a08c11d8e83435a2aca7877c4aec29a3eab77f1f45b0f05bc2a395b64d0ec6854a6ccc237893be9d01bc60cd2fd1f520ea9df8b38a0d5516e59a42a1b576a3548fe8f5d8a789f6dc2e810b68a3e8dc8b16c36330dc8c3d11d120cfd5269550cfac8a0deec698b1c60c5eae4e81070458421e50da8eeb15e1661c490bc68a4ec27c2e4bab65117715765f1a5cb0f1143d95ec966630e2ba2436332b6568f0780cdbd))
(pk 8 22 0xdb3975e3af6cfe64a7ac9b60732ae350f38acb58aec2c4b14cc0fb3411c94b6db3083ab0bc4160e6b72d1636189a5d0b53cac36b384aec32963504ed0e32704655b11c36c0d311d85ed6a4d3d0b0a80f64e54c42a277cb3e321240d13092d8d417db3f505d492b61557e1985bf97d0d083b12c0cea36c83539f59e59cb1ef93af09c5e4df90becb970e3a3bc80bb92a92c34b959ad3fc21536fac07328376551ce041cefc795f6443975490fc43e958df6c174af8df9639dfd1403e7b5852fe72810f2b4ede271db191d874ae0c5913869946becdc5d35d13d)))
(br 181
(br 106
(br 105
(pk 7 20 0x14907a445fa49adf917c2fe74a911c67b320e1bd84f2d81b8a077a45f56d94389ccb0d36c572b0bf5ce154583d8ba6eb35df104466ef2273b14bfd596e4106dfd4937598c987ceefa6c3b778a60d8a5686416b904dd5988e3d7083c83fe59e19590477e19262fb889cf6b311dcf0b82beb6c5026b95acd5)
(br 49
(pk 7 21 0xb68348bf1012913c1e7d7fb5d3a4da587da27a19ca67f1fdd331a2512f86c4f4ede99e4b4d73b8a622f9f46e1e85dc2e58670f05c1bd78577b763f853ce657282296fd59661c3d43ffa763e72bac53349399f7a82e1b3aebc2a7d56c581b9a11994c4ac8ba3e8611a93e84f8b7f96c56512339f5cfe6bffe3)
(pk 9 31 0xefa199fa6ff308799c8bc18652c9dbb3e91f6b00d50ca0cd2e6bdc56667bfb1b0ff8c854d63b5b50b11d5e9b08a2c66eb3d877ff8ca581b663ff39497f8112cae1cff4eb7f5a39496f7641b3dacd06860121b26117586cfedfc5c33c434993fe2d0619cf2b1278ab31d93e2f215f2c6156153d7fca327fa6decff1b55594ea0e2f2417afeccc787ae524e976ac64faeb4d95b5e6b1ae0cce8b22f5c2da58ed34e5415799d9e9b0e25f10c97cb92722dfc98e319fcbb3107aea486e6f250bf55e272b3af963af971672c5de71aecb5331572fa2b232cc391f28a24a68725abcfa7a19c6338ae2c058ad74d9f5ac823b56b15362f4c4360914da4e4156ff2df305834df84e9b7b61074ac3436315594aec67bc97dd6abd6d035850c0d7fa1711d8a217ad56050b076c81a325f04788ad5ebeab27b19b8a6c131a7fb32da82af3bc5e6fb8fe1925b95846783c4523a5ebebfc369d13743b4accd67f9df9b1625e31df52ac778155b7)))
(pk 9 28 0x1ab892e6a21e6cbdcf13b12046a3667e130eb813d2ed40ba1b320b0d8a7f35b1f6fd5547b1303789ef8862972d981c3635cb1a56d89629fddf00efc3ac23257fd40cca5ce079422ef9fc0aeb99a78d79b0ab3c977eb15442acf42ee7ae9ad9fd0662cd00a977c0eac6a569b8a486234d039fd8d9317a3c2a3e9ae7ce8ad44fe8f53dc40264c4cc38935d5cd6d06efa584be2e9b220ce5df7e700b5ac9069b6a2cb880b5a0d935b5058981b6b27144555fad29e1b4b8cd84962395c4e322fbaeb155ff8ecd730c281e182324dcac97fe12ffc54d6c65d3c3207ad29e7f838c92fc4c076b919ae4d47f4924271990796bc6b7fba409ae33ce08f86c2334195c2a237eb9cac963b35b56cb8c29715b684e97b27ea196653d58753a3b624963ae0d913905dd26424b5a9cdc3b08f722ba5f9564b99a1d998e4b9be12bd2c9a0e4948ee5ebcb6394223b1c9af59872bcc9a1dc95893db15721d392cdca566e71db0d3caf5915e5d87ac7fc17337c51b06c932b938ae821b38cba18a78cc02ce483991fc07bec9bbea43015177ca55d560ca58f704fe3de17795542c07021993906ccb3c482a3a43629893b08ec5576dd3))
(pk 8 20 0x14c8bbeeeb5f767bbdae0972958c577b8bef2ceb83397936167854128b13b977dca744325633c0c7305d761c19beebb298bf197ddcb4db8a0c574547552f4355a53d2ed1f691c6fb97de6cd2d6293d90d66eb711dfd20abf9868e74b8c53875501b712cb63e8fe09416065eb3855ca27a2259e94443e91eb9566e3cb0f42be599c67099e86b74d8f99e3d6b3942acfb15859357b1274b0567d65c8f4a3ab2856e6b713fa98feeb21c399eeb5d8a62a3dc66793b341e4169890c4f297f9f496565ba347fd6ac90465df6989fd243aef893a2a530f442eaf087466883b660540d51ad6656a22f611e9a4fa9d19e2d343ac6e77ea1f3cdfb88bd450b0dcd3ff5521e2cdfa993b76c57f07))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1.result
