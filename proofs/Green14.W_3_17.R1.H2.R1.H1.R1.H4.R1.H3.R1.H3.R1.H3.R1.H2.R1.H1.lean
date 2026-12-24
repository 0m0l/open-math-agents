import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1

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

private def cellTable : Nat := 0x40019a00140779dd80056c000f20017c769d93b6ec1dc75e000d1000428004c9d474ceaba50005f8001fc000c60003f0001d80004c00010e5b950010e392e440042a001f2719c538ee21cc70ce6b84739c18006e9c06fe0005e6f9bd39ede1d06ece8b74759b98005c40032cdbb6d0006b8003a9b46ccdab650005380019c00340d7b5d000cc35ad61b06acd8b5500061800261a869e0008f000ac34ad21a668cd4b446e1a180025c0039e002010000633ace4003dccdb3500012332cc40003a001ec6599532eca19e64e00043000278000a19063cc8b1c6498d80047c002c0c5b146318933ec440014a001526198530ec240018e0016e60981800251805fe0009d000502fabe17e5ecc1af50009c800221785de000ac5d97580050c000e2001c5000912e2b81725be0019c5b96d2e6b61745ae000b5000c62d2b440026e00051000df2cab24000ae00023001068008116057cb0abd000ef8000695c56e001fa569592baac400060abaac589552c6aa16654e00144549512cea816a53cbca9c6814d80052c0030e0015452949296a440026a001765194580069c000ca0004a50941286a04001049fa7d0002c8003813c4ee000b9000392729c13a4dc9ea6c5113528e9a4001a60012f0006d262981324be0017f0004980071c0039495a55000712529412c49c96a4c4b92580022c0031491a45000468006ac000a88fa3d000768000d4003ce00003001122328c40044c8ba2d0000a8000411444c8aa25000132228811a43c8da1d0002921a8611c42c8ea14481092428412441c99a0d000b38002d90440e00191000d98003c9003fc809fd000c78001a8fc3ec7e9f5000c28005c8f83dc7c9ec408f580068c00378799e50005d1e278400298779dd000bc8005e8ec3ae000810007c8007a4003c8739cc3a0e5800784003b4719c5000268007ac003ec6f9bc380dd1c26e0e436c749b5000e08006a0d835e001a4358d51b26a0ea34c769a43d0d120a6814c33e001930008d19a6640012065995000ab192644000da0005d0008518a620c630e0014700059182600c22fc6397d000b48002a4000de00069000ec8007c0b82de0002c2d8b5800120b42cc5c9642e8b1176580bc2be001750003d800678ac2ac569542b8a917a544001ca000c4298a5800578a428e0019b0001e80078c003a44f93c2809d8007340008c4d934270991424c40013c4b92d0007e8003389424c4a924288918004f4001344791d0005111a464001aa001d50008c112444001dc4390c228858002b88420c459042408114e40400156001941f87d8005b07c1ee00131000c00f23c4002c43b8ec1e875800494000320000b0010b800840701bc388dc1c86d80080c003f0358d41b0698007f86819e0002b0000f0ca3206618e001c8188618001d06017e000370001780008400416001161685980001c000082b8ac160550b62a05c14e001f4148518000e05013c2e89d0002d09a2605e12c398950005e0922440035e001b01184580060c003ba00033000fe082200420fe000440f83d0861e0440ee001640e83908e1c0740de000c9000d606a1a40027c198650007b8006dc003ac1785d000e18006e02c0ac168540c0298006202809e001490006504a1202608c18845000588001f4000ee00061000e880003c00426002080681980081c0002c0b82c060150360a01c04e00040048118006d01003c0e81c0780d03e0602002e000870009d012044002d40380c028050420203600c3f80433801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x10000305000000000000000000000000000000, 0x69421c00000000000000000000000000000000) ∧
    ClosedState 279 (0x1012000304000000000000000000000000000000, 0x69421c01000000000000000000000000000000) :=
⟨(br 139
(br 106
(br 107
(br 102
(br 164
(pk 8 26 0x18cca972bb2d161d1197c769a6b85f28a0472fd23f4e32ca807ae319453f52a62485940fb059657358c955f510607d1e90bfacd21d35d940da20db544baee1d5f81f47b10a86926ab92d8b47384467d470ee5d1f6734cd213bc084b4a2d86f7806791d89385f722da39a81f26c7dd72bf891f03eeba34b6157899a51ae1d0685581663ec968c8e40346a2c7424ee8f1010d1c8e998380732f8893bfb4852fcc52e03b34d239f)
(pk 9 32 0x62a717d3af6593f81cca57653f4a2024eb31c4240f34072490fd28b3c0c4ddaf2f1738490bd8639e3c3f5ceb48574bd23b75c96cfc9d55509349d073f4a202c354180f3b91dedcd4e2493f8afa291b818afd2525d3e2559d8ae94742ab9b28a9dfd46a3dd71ad3a7ebc53fba4ae42cb3006253f3f5ba4a095119bf94e7619449cc53a66e2e466aa8b75df48d39c762e524577f0933789c91db494768d0a971ce102f0947e5a1aa1a53446e6d6a57098266afc7d0ba2c32727d369da1bbc813bf53893d02c979641782f6afe8069a790d0d69d7e4bc9734417810a9cd7a41784c9240917d418255d88bfa774b992f191273248ec0c0b43492b75fa5fb6b5c607b70e299216d725924fa9f124b752a517d981838be9dc6c0d6ab01527043b4141a315518c5a34e1baab55f9445331b075cce929ae194ebf4c239c4a7c2fec9a73bf8965ceb9d8e21dce75dcee9d2720e01c5c49f7832b1be873ee9cb02c04858e9693f9982b085c24a3))
(br 126
(pk 9 31 0x1669f42abb4785ccc04c6f791cb26a37e64a1e38dd3ed12ee84b6ff9b5d872457e792596d3b965ccd4664c659fb3f9d27fd325d88649dda6d62c375cb69dcb261c8d9175c143a06caa9dd4e24968a0eb19a1229374cccd151fa7f19e6ae390e9ce448cbe5f915a3de24f14c570a6a6526dd73a8aec6cf028a6941cda3eb139231c97c37e67bdfcbf19572fe77128a815665145ae6c8e1d4b5cc8d6e2de7f34b65be4e4d5724d357eb2037698aa5f78c881a624ee5333587d7e573183cf97e9100e6b4932179291cd74e965825fa925f53ed805576eed18d18aecd2e12dbf896f9e232f85fdb0c8e496be83a922f9b7c92770e4ed385f7e17e7c9a125bfbdfc7d4ba3e12e495d3e935398c144fb0b5599bf038cd92c894efd1874baac0db350b272d24be5a3c9f650cefc8ccdb6a7e4f1f53e2e0a05f1626b0352e32bf47d66d1acf236924fe54d3ba56d12e3a40d3f3a8345c4adb0117d3a6ba32a6175b1284ff34a35dbbe8a72547b3c9eb36c9c9b12cfdba34b7aea2da29c5b6251d2bae7398755c759bba74540d3a85d9e9d0703b3e153ab3c168953eb483a9f3a83ac4d53bf882e23b75273fbc4eadd46969ebfb)
(br 166
(pk 9 30 0x2888ee28b369216c2e98f65917c94273240e90674f25873e80fd301efce99ded80bbe4a1d5bafd9607e62de84aa76eed14fa42cdbc22484f14421f7e69be124bdedaddd3f22c6a64c435be804bf2203a2d353f1c6442e7d4ddc8b42dc8b77489b4992077f1b63a441db994aa660a93caa4835ba3e35850b9edf4c6237d9fa474a4d2a60efe2536c1c4e3da7b0adc2e7d9bbc98949f3e724e4e164ec6cb4829d73afb62e4a27d21db3a6953f35611acdb35f0e6106c59a773097d085be91a9064d624a2fc8926fe335ba692a9f7ccbf10939d34a78fb7262f6a997d36e6b635381f2877f4ca5a42a8b3aa3eebb69b7ece727f991b9ef118ecd8ea65df06b4feddc86324e06c843a289e629f1b920d216d393a893b88e4658abe8edddae2def93f6330beb821ccb8d1c768906fd4a0132dd3db28a6a8d3f5d7553996fecf7c91ccf8e8fa02e68d91dd)
(br 182
(pk 8 27 0x7d3f4d6652a9af22c10cce849d29824a6e1d4f94fb63b3f854b6bf06e1796a9c69ac416ad5956e31c7106f17f4a29d311ad7e38c09cd3e62bf7b484bd5f378954fe9d5f9271976ea76d25f156025f754d4b2471272511dfb162dcd6197deb86b329551060a17375285e9bb4253a877aa6ae69f31441a68285c1c8b27d1e73a20ccc3a17057f5358a77a61b8c81ad5d27f4ea9cc6efc940ea3bf463ef6de106b970367d7e1c66b2c989925dae3aefa8f4bb7516f13a875828581ba29bbb4653f476bf4785c64ebed9a6d4f9fc7d33ccb74f923352f9629dfa941d293b8c7628ed9fd9106ee3179cded25503403cc93805fda4897452f8aadb2ffaecb136cdb5ba8b0eb05e2614a7505d7f3e0f5d)
(br 160
(pk 5 12 0x177b4f2624bb50370c26f791f9aeb8ec245f)
(br 222
(pk 7 27 0x1264a7775c97ba6a4b0efeaacd71b8241c13b54279618f27632e94d3e82476071925e735b32ba5fd0ed37694e6e6d668e26a3a5dfa3d8924e09039e4b232c374a68e2767edf827629d)
(pk 9 29 0xe676651c276173bdef6fe9ec5b470223ed504e0325f0dd20b5584e747da6d7be990b14fb7a29560265828cc58669d3a0e539d33b7e88e2383a753e7eaa897327e9abae074eafdb5d39a7bce92880f4f16912de5c5f18733b6038beb367d5d85e327961a6a46fd3bcd80ec468bb4c601a681f51eac2af69f8299910defc04667d3bd537e8be629d24e047068699a9d35019111c97ed8bf2e538a9d38b317481c924e6577b11f92cf3c9d53f1236aec0853a7e809e426179462c25229a88375d8600edbed4e62db8b17d3a910de6a20d861a7d19049a8be459a83b0d34aa6645c8935e3a704bf4daaa2093edcb92ef28e11c3b2e791e4bedaa12e981c2ada7637708e7384e2fcbbfa06c971d0341c9779f0a8b64716aba40e15f68b0efa64b9fa02c3a745f5084e49c753e98dfd3321693126392455269fb22127db3117c3bdaae9216da120750baf5d2ac01473b16dfd7480cb27bf788ffb127bda9d3a589fa4b83a8f4e0a627313e8387dcbfae12edf89ef038c9fa62a12a9f586911dba97e3b9fdd)))))))
(br 95
(br 166
(pk 9 24 0x4774435d32896c512f8ba433ffd85c913232535fcdd49f487633b64d1db9189a8ca6a54e455757f85d6471da1648e5f09616023d6db118a8a17f6a6926db6d17c041c914d6a28adf1da44c9c91ddaeac133f4025f16b137b3f4c85f720a59613133a97b52dd17cf4c6f725afa7bdb11ea29e45f3d72196d898c409ecc67a6b0ec2b7c32e49e8bf2248b0b317e867222f93c86f66231dbe8922752198deec3e21f64466da776e316d60652fe9618583c9945352ee49b92020a1df60b57d96d1ef75229da0698ecd80ef6fe29c0c0ab581c2a631bef8fde89bef25acdd7f320e2d1494fd3793606df502db4a5ee0a12bb21b91cc89227e8fd8f99fd17bcc72db22b09944f2b363585bdd1ced80fbe915ba5350265fab02aad48a6bb802ca4c9967f48b31c8d7349a67c902f353f09ca2677a27ef4086ab2527afdbf36b6ca43e893ce58d41312c4a1cc621bf8c5557e21bc4be299b87)
(br 159
(pk 9 25 0x15f55e5bfe5c9b3e9493c73eddcff1509da28cb3b8676c517a4154eeccd0eab778956da59a1e77c3804ab7507c35db8720f8b93bb0edae93439c8bacdecd534d0ef4330705290bc273cba5ef1d39fb96d5159381262129171f5d471db8bf027a5b61dd147cef07d9c61ead224892a527267bf26bf92fd2cc95db2d864c2d2da864ad5bf749f41abb2dcee2f825342e0a6fd5f65662d26b0a98c73d2392fbdf71c8caa6f79a9b47ae6fd2293091970b0887ea8e76c4d92a1396bf2d13a9a8104abee925a5cbf72a8304e5aa6b06644f46b166feac2aabecab675466cea808d25a465ff55f8cdbf6261d4b226736963719290bdac48cd62b38decb48dcd5fe0e9536d4b527011b84d5635b92c8e5b466b2241382e924497698911209131b8680f8491cc995d698e56473ef068d62efd)
(br 103
(pk 7 21 0x3d00e3b73b6712398c10e1bd5945ec02db7bcb1f4325dff049fe0f3439745e8cafdee4433ffe911ffe7a4b4057e13615b91cf4dca769fe72fe29b58c99f7cc96db5f944ae2a7ee3cf62601aee25ab2a86e1366478ddfc4af7b407f73ddad9e4fc95ef6e02d318355f1b94385edb524821dcdec0f8ed2cf7fbd95)
(pk 9 27 0x558a76dd27f96467d80325d9239325948bd15fc47ace67aaf68e99702339c8c9e8ba9557c10edb57732838db532a8dce405fa04bc997cec2fe5d5849fd35dddd2479918c0ee6ab17de832edbd9dc5be6cda9503b316cf64495198c8af5d0733828b465c03bd3b256acab5230b954a4b9b72b221de1cab4b9cde97efc9dc672927be20e3b61cced65fa55fbee1f5eff64abf9ced6ab12b339bd1d813fb3d19bfcb894bf3ac9bd9e96cf23b9124d2bb66d99c5cda7f1fc4fd206ef7e914ee7199d2a5949a68dd1ee6da197f3f5c8e4069df339c8bdb6cfe3fbd2af692f1eaee23dc8b93f675acbf6ee6c1c9432ce2faac076a472909a5c2f5d80e72f41fde81cb54e33b16f3f78aa84fbf01f2d26b7125f9a91584c097eb25581def2ca7712f7a65caba76cf7aacc0deba48acb255c9b925b1d9444d21329010bd77d300f7e4a144a83ba5c92882948ed1e1dd59a9eed0e6fd493bca294a5c079dd532fead96f92fcbab7258084c7734da593f8b77e9dc02767a789fc1c953d4b16f6fd8973d9fbfdbe7faa95f07350927ece7fc5a5fe12385b025f26bf805cc89216d36dfaadd2793d25efd1d))))
(br 123
(br 97
(pk 0 0 0x0)
(br 99
(pk 7 27 0x1b60becaafb0a3e5a67694b5ed8229834149b1ae164375415956e13524834053a011a42ef14b49bda4436b0645331c781bc0b03528d5e2ab5b1b9ec9b05318a88d47a18be6ab72acd7fd1ecef4e93)
(br 85
(pk 3 3 0xe5b9dc6b)
(br 143
(pk 8 31 0x390d4fecd1f60c9944054e1ea9d166ddc65d562252119c78f5545378bfa314db98dcb662f6dc7693cba6c355a3d492557baa66bf5486539c9949b98f5a8659944657f012dcff626e3fddb187ac4caea91c9651218e4d649c5b3b0b6622c8ca6d2e5ef509492de8ca1251196bb184b63a49498818381f0b847355bbd3a60ecc76f1db2adfd2d96f4edf788e5484d6b61602e63b49bdd280e3e81c3776161301a70a03fb)
(pk 9 33 0x1881094b489fdfd1d80454016dc7bfa65c3eb700b1bb9b181b0b8313d289ce96b298f68c576150152499609fc267eb30563e195767f7f59dacab19ed322b47da843f70555606faa779fd344ab6a4780b7b8d23496b18680b5d2ab5b1eefeb30a0aa52dd164adb3059ad33bc8ac963175692463371899b0d275594fd2dfd8cb158f8ced69b09b0a67357f8094b991a177b32ad6675bc794c25369f4ae62074ba3f85add9a5fd23d0c7ea6c8f8846e15661a5d5012db2c5307c2986596b7cae97747aaceaaacf53589438f50f91e2a40c6e4b72c6505a37c2f32dcc7fa196dd0d8c8bf64b213aa8d78db62999cf464fd3dd5650e873a311cec6b7f10cb56073560a5a0d47cf60d57ba43aac13cb259ef1f1eeb49fd99ce7bfbc67dd3dd0cf774ef9ffed97691f4b466c05a5cbb3b48cf81619fba511c426d6fdb9b4d51e976059ceb7299fe1f495228f33a3610b2102956cfe21fbbe739eaad1e6667fe864b217a4425ef01724945f7bb588cab32fde3c02caeb7630ced6f14d8ab261f1325faaca4db6def017b168b51c60246c0f7c7691ef1f81609c42f10b44cb058c675f626ba7)))))
(br 109
(br 143
(pk 6 17 0x6649ded3ac6c484950b7d8b7479c13c6dc8d4d527fb89d3ef3da38bf7bb674c3d66c53af17349be4fe0ae47a765f824febf239c9abe5ec959c1c0a653cbfca56fd7)
(br 155
(pk 9 23 0x1aca8d2225f7509fc269d0bb4e328d512c058a6cf2181a73609b29ee0cb2b7c21e9c654a6b921b71c7a6cfda12c97688d9b92db24e1582024b24ba709dd29329dfc0a8f685397242d76418106eeed4469b194e9a98da968c93916d8e3ef0904d6473b249ad42acbaa4ed0d3bba9f046b8d2636eb12fc2197ed69cd702d6a92a5bb4329b20679eb86aca0d48b99ae3b2f84b858d5bb2d82e61aacf036426bb74e725fb3d92ca74b7b46234567fceba493a4ed12def3cf7b6258a7da9313ef04bda8ed336bf8f696f7a927f334ef30b546746f297368a6a72575db69fa5d3a513b12e4453a6ed6a19534cee6517698cab914a876532662e6c6bd231f616ace8c6620a90f4e641772cc5ed3a5154ea499d2e7f7348a54be049dce44cbdba54e4bcfe81c79ec8c1476a7353325f6b)
(br 161
(pk 9 33 0xda606da32a4320f8ba6d20d2ad68b0317d229f90c536b2ae5c07e3eca32b3a75cfddfe73adcda1edf8bf23dabb6213657314bbc8e5fb51af4d2176d65adb621219bf1f1a8cd8516ef2e9d664b8965290ee6a9b7d1ff74ebfaff05c10ceff653df0f88db1ff90cb18153f6e9ceb58c7ee7ea50ba970548717dccc68f80b0430a1abb4c6e6c0b4425319c0adfda3504392a326c087176ead328870d5574e70d59d58ce0f815be6aca2ddee14d4f51fbf19c5773bdbe49146ddff028cec7827240e50f6b90801fae90d94e71af255626e3e96ed27e95fd1da5816887ae19122658cce336231e118df3fe31bdcef4ea3e7a97908c4be17df2b77bb2b7c21d58bea49d1aa35df5c07c07f7310af66111b32914dd7289765aaf92392a1476237ba18c4ef1aa18dee64ef1cb694d0125bdf56028a316989de656ec17b127bcd41c7385fcb14c14ef6706a10e1674ab1ea8bde029d355b90c140e1218cbbfb59da237b81c587eaf6a58f)
(pk 7 22 0x17d4bfd9e6778adca178b13187cf7c26bb1b3bc0f91feb935a942f71d851fef15a52e90ec205c6d6ecf03f210e33365a3e7bad2c414a26a3b2317dfe7b83a42cf7b1701f0bf2d35d1f4aca3f81cd7353d7f404fd06a756b26ca6c1))))
(br 103
(br 143
(pk 8 24 0xd3f85cff219ed3b7cae8b49ab9ce557b9c9ff1e7574d6e8b6fb74488d721d45ce9d3f794e76e66e8affe0e29db0740eeb85d6fecc22b8fa2f0395517fecbc079d3dbfb6fe452f9b5814c0e13dea6510395c21f333a397c868534e9b93a1d3d09e6081c7bebffd96e9d39f78276ca7b5ca87196c6eb4c9799127015d80fcd423b1e8fbf255ff618535b9546e637b99e5ef79cb6d1c3b16d3f21998ddfeb5a9deb0b3c997b93f85306b6c1c660a4acfe6a5)
(br 161
(pk 9 31 0x1f7dbe402d7eb714c5d03632f7b0d7e06c357da75a2a68b6a6867af760372ee0749eb7f67d5b029bfe54cf771363bd2e3e3e7fded0c7781b710e42c344799011b8ec2e4f7f949984ed6658b5b2e3f0fb8858a6520e8ba7e4f0683e258256ea99fcc953f6b4caeeb6199f9236b10e54c21a29db57119ed53013355990cfb866d67b5936f4b6cff72190d0356d8875dee653f9a4d620d630340da51761d1da49e19b72b86520df3969f84c9481976f6b2029d4d36fba5dc241a5be62bb744b29ad6370148bdedb01b0d136f75b1158341f0713f0eafcc56e4db34991d5324bbce875321a3eb347f2cf965a7e62336b5fb8ea1d47c9b5ac1f2dd6c32968659b18c61d2160edb075b7cb4b42e468f81d7e432dbffdc847fa3dee5a9d2183363a06cfaf749209f709829a87dcfa42c0fa6c4d63e6394a4fcae1af425e4fe74c64db6cce423e6436b46949212b8276ccc9e538497704f35ac5309ba69014680b1360f8ae2e36ceff928e49ebb0b8e805ec94f69b137b69d317fad62be4ec2660d85)
(pk 8 26 0x12a679bbb9453a8ba8bf63b0ced996040eab13ccb32579d2ac87d893734828bbc2e074e866d99d516e666fc32f413c5632fd9976f9e5fb3e3e2755c1f1d7f672732bb2e448e7f33d160e4795d1a9d458d52d33e73e3e28af607778f6accf2e8b4496c41732194580eaecf2a93f91953993b7e2e8697c94b3ff08feca23b0babfff3f81cf6c4f9e6cf5b2447212464dba6ab014fc7665b66dad81cc58cf6137f51e6b893824e136d688754cd729e7698735bf6ef16c277eab03a509b2991694f71a6d24e6d7262008b85ffe45bf9ff2a5203ab851d)))
(br 97
(pk 8 32 0xb45ce6703f2233f7aa0dd352497a4dbedd29587d2eca8d196dcbf90a9248429d7b82b0402ceff829858f8f10a8b49e09a7d9c81f25e8b485b3f2d9ef33d898a2bc704f147f5c7381cea885d70b916cecce7ee23e75e3491ee7f6e4b828927bf357f5eb6ba40e4f0b9e39d2adfa32b31fa14ffe98cb495bbdd54752ee484ebb5d28340d368535c33d20512a346bfca7d8e96ba1086544f6919f80d333ca39d03465a8aa8f1d90852ef75ba75224b5623d9e0848ffa32fe1c61d2828376c2a922248f0e676b)
(pk 9 26 0x3d8c85dda077f4ab026a3689b8a5a7b21f2f814a4f42e9681b15e68f7d98cd71ef0b3c8dd6c654d81d0aab1c69b4a4d3d7bbb3d95cc8d7710eb0f8cbde1bf2763c8ff6437b8ba657e218083bed698862eb88a60d9eeeab18133704d0e4421206c7486147b492dabf904bdad97e2b842e6b742fffb5edb6ca0ea3f8160179310a1f0d669b91e3fea63a940abf47d374e0503aa8a9fb1a9e9ae19f65b3c86aea83d580a76fcf13704fa4aa8fe98ab2a85ebb19bf3fa745f7b0294c7af6266ba3e92558f696a66029d4b5fd6154c347fb2f66968cdb87cafb56ebf2354cce553c9c66d42e342eb4c6aa7c12fdae538cad953f6479967e54cd74d8f78f26c93969545d5fadf08ca8f4a169468f7242e7957735c0fbfa6a55186351e46df2bed0a2ed64bf872acc0b073d524605a9d3b8476905bf292fe99b6097feca99980adc1ac3a75b6f7c427f1d9b6a44e8740424fea73d5fe17230407faf60d293e9540d94eca0af9ff149356f828384ca255ce834a404df7ab705ee5b6f7b0e7f4bc27405e17f848ef031ea6bc93af66e0380fd301fd9e41af74b3b86674dbb28ca0e3283635d36f901076667730ffd0ecbe0a7b6b)))))))
(br 109
(br 141
(br 161
(pk 9 36 0xfab77b253bc961314c345bd182b399cadc1e1fbdc785f533d18c0ddf7aa2d5776abb91a7d2d14ac97630babb885ace05ff45a17ed2148d8cb44159de4b7ae10c6471ff236857fa2b6a3d519aa3e50ef956b683e6fbfdb77417415a42b7a2d747aada7f8684d1fd906b211ae068ca1c5a7691f6e6fc5a9780ac28d3a7784d767a432068b41aa981586dc3de77ed606aeb554dea1a4354f42640c15c6936d9e4896c102ff88c1f6f37fd8c72b736c46ca3ce77251f7c9884add8eac4be16696fb19f4c93d502dc2d57748722b38c355ddd2b14d3a972871749782b37d190cc9be0a432555d4c634d9892e3360a0ad1064accb7af89fb2ad03ec1f712df76e9532ad8c26f647e59bbf2954acc916b357723edc7a9b2ac163e577040ac8dec6a85d05e48347b85ddbea2f60a0d7902d50646f441eb73d4eda937762050167c9b7dd5dd6e130ca6cf5d960b9262e6c3541a057d1442535226d6ff1)
(pk 9 37 0x16b364cf1b7725e5d337cbbb834c99f228c07f9267bbd6e299333e3e7b81f7cc79cf05b4f99d2749388e96851ae24eff5ac2e92cefd88fa4d962096be40fbded68c94b2797b0782893b6864151f9d11ff61bcdd203ec4c72a309ecaa5ad909ba424b7b598d585d4a9652e0f478cedf91288966172a736ac36d03e1abc7cc132ac357b08a5448ac3487c4be4ad31cfd8992a6af734ea8139878c2d2de48fc8896b28c32978b5a37a4a947a4192e99bd447674bb6ec8954b09b64cc87de325eef2445d2c85db20f3312da9dec45ae54625dab04c669b5897760abf6903eaf02edacad33174c81785a81696af33abfee4d6c8bf36d0104deaa60d725d23b439f1851ec13085194fa5b5e4ebbcc4964f89987a48e6ae4661225d2874b3d49abd2b013bd82da0d24c8fdcfba5530cb5ce449c133bd88258d3a9b1980b22ab54c9388f24f9e3b02fb11c069f7fba4467d62f108fc65463b36f2d6c2d2b1ecfa92ca4d96bb09abec34899c04916a8d851a4a73bddef390af22c6ab367fa177c46a1e48b094bc4c6c4237bd26ced0946ca97a0232cb39deeaf85152dd013c92834d6b5228de26350aace5b4ec9f4314ce9bb6f19ffc2b))
(br 126
(br 102
(pk 9 33 0x5381794fef60cca56cd2cf687c26124ef1374334efa57c898352319499616bb253360b1b4ff9a44afe6c15a1d83036e9b0dba5a4e75709380fbace1277b17033e38f8d3db125abb65181be69c2e516872af084928acf789981761314e8351f6082a2125a70a893bc54ba61669cb49443f725866b8be7a03228c1502b4e25dd1f605d3e114cd728985e99c0db3c49e3ce21ebb91f821966626529c29ab43a58606f60a64f7ce9e9d2c45f231cf221948ad35e260535198939e9deab19f2496618d56567bdbaf7e5ac320f8f0fe2f2368a29bae7129577687c2e623f69b4c85308c84c84da24ece29573ae328845c126594a3345f67f6060991af048270b92d0e172380c1739d1e6bb99830f7b605945a1c5f2cb744e23078a22f2ba75e43112512c83ca1cc64a46a99c4ae6b9ab4511b3bf306c6c2ee6a7356d6e965efa70e02c892b042a7f2bd9bc5a1cc64898d377043baef14fd4295a43d741525c18491c2d9153bd8490557703edd6873103ba60f39cb49fd5def18d1a2f6f)
(br 100
(pk 8 28 0xe989393c973c10e50f544b84ab1aa7be94b45fd4c1464962fa44f709d5b28c37e32af81f054adfd0160a4588c37e90b02d82968a6914d9a9ec262a2ac1db67f749ec4bdb0bc2a18ccbfb6b1b01e6bd2dc082804f77ac429c8cf831c2736172f28700b03e6a9f5da5d525c38d4d73280aa696b9b2b67c2a620aaedbcc24333d38e4249d70a8ff5ebf043a75ee69181da2a4c47b638ee936440b6f73833cc0e916876ea42af99ce76e026a6baec5f7b310af469117ca21f980db160584e611504fa67c05e690a5dd26c0b749aaed8d8a6e7026534d8cb4e23c3dac3683c969d943f2d175d5a969b776527a5673b2c0d8c9b428058092b3cd6fd560590bfa43246bcf7e603abf7413152d6c3b9b559cd864a7233e5d)
(br 107
(pk 0 0 0x0)
(br 94
(pk 9 25 0x625fcf9a91cbfbf319f23a4c264ffb4b3dda6190cfbaf5ac3fd7b0d6b32a36d89f3219bf053102ed6d9362a3d9936d8ad624e6ab4f0b1e869284b8586cf09be56b479e87813cd64da73460f47836ac9f2f8e6d88be8f014d7f4bfda24e4d855818fedb5e4a7aab7227d889f47cc8624e31bf27dc9a8c4be1fa8a36d791e8fa5cda179936db19b616ab9d11bd95a315d9ab9834c2ce532b8c537b4da3129c425b89698ca677a352b755ec14c8a91e335619b18afdb5f2f696a3e43078c9b428e38d651688acddc6d652dcc9b6357e19152a66b827bcbf8c8f4b4e7b2fe7dd753a74c64a97053525ef712c3c0a9694381f54d3e054a0785e3c0f6635e213999d7e6a77bd8d69d2c2e84ee88d6a6768131eb59032525e512191bf80a6b89449aed754fe49c1740fed10f89288939ae7d4ba76ac0f09db035cd9b69c61da7f4b11d58d70f05d4b3f8490321f0683f34b11183cbf87)
(pk 9 32 0x8f5753a1aa027212b4c1a738db4e6d17eb84dcce973af26d567f4e304d8431e430d5098a9aa5673af027455c71e7b4e65f335cd53fe21cdae75694e14a75148fc396e2e734ec9b93f9a9ae9d6160d34b68ed290b1b3eb85a716da34a2ab4f5189b6247aacf493815875a4ca5c0a0563cc915945c97ba4cd703c171fd5e9d56127247b52e1924e6d0abd17d8ceb8ae1332cc574ad816ebb92a987f57c39892aaefc8d7b82f6f9e15787da0d8ab9718b68daf5b6f7ac3ecb23c3d6b733f9c8361da4be15c1b0727fb919b4287ab4f10e317d1f702c45a7df7af80dc84976d3dcf23cc8644b172babcaea6c1706c176601bf78f01b970645df0b18e4236e1cc40428311706eacf725e3f3edc03664354aec6c2b837ee6328a5bf48acf89ff747b0e1ecfe36467d60d5e42d5d3dd5c5fed3eb0e976d8a7a1d1a24e73a42a750b291e615f85ce48581c9b2dc49eb9b67cebb0fb9ec9f0748ad62f9e53aa75a4bf31bdccc8e9e5acb78ffe8c11aa1a2b761620b4b14bcf8b4a5d2bf77bc2ead18ee93f82f92516b9f0a7393ecd1a4f06cdabf652dd3ebfcf3aec3bfb8311e47cf3292767)))))
(br 146
(br 162
(pk 9 33 0xce25e724dbf18c993fba391700decb2e242d1f6fb0325ee5d357a7700c85a5958874d17c90c05cc4af4cfbf6c8f95166bd8e2a6961b6ff8b447fc794de35fbddb2dadf78a4cae4fa40b0e2cf5a29c55268e2fdc5c60bbc48e42ca28e3855a27308a2bc59ec273fe2bad53eaf7c9280bc6cf5590dee4725e0abdf79ef60c5cf14f6fab527924f111acfbf53ad67bc9b3855be723f3fcaee0ce35ace9ec9efda0aa39b23f499ee9e4fe785d5adf6630349b74db5acee89cef7aba625948745a13b0bd5beb487a33565ad2c56b0bb5a4c96f93f834d7993fec9fda0205da8ff861fbaaadbf23e4fb2abd560adc86a492c435c27ae7dbc2cb52acb29790c3f12f02f191b7e39c319731eb5dda1ce5a57fea4f5685dbe6766de34e52729d8634e4492ff5418c97170855ec6d26a2a3)
(br 159
(pk 8 29 0x369b40beba56b3868952493514db4255b1c6985455785ea4afd26165c627aa23e109b4dbfea1c8fda67fb6a4dde018df13346723791c21094657e34490a1ffc1ac92eafbc12e9965fe40d86af3cad34985ea49debf00d35ef90e3df095acee23aa7f89a7d936abe2d30ed9fe336d6aa17f5fc6113b64c66701196fcb8c2e3539a9e57e9736bfb914e6b1f4fdac09f08266abd49ef15babd3ef757cf2ad3bbb6965c9b518276c72030e67e5c12fe35b5bd)
(br 165
(pk 7 19 0x3ae6aad6712ff99e4eece50f8aba2384ff9ffbe9fda12797234fe137e3e46426bf29d5ffd93b7c9e175ba7c3f151b70ac92eedbec9d5a4f48746bc59e38cf6d64a09ad6b229ccad7d71467c3297726c94cea29ddce7cdad602a73502a9cd63e7a1a36e10bb7d5e7a9f15466e88d2d870569c49d7e97db)
(br 171
(pk 8 21 0x17e67608c83569bdd6e156d3d47e9aa6d2a632cee1709ffbde6a33fb95f30d0db825c267fe2a2dd7ece3fa74f8b7121757b7d3e6bba07efe8c6ad9cf1692bccdfd3ecf5680c9f6c9c91275dbdd3e1fb43adc8ecdfd2caad5a6b2e327a6bb12486ee13ac80640c2f12725ed94eea75f85c3f0ca7d354243f67fbc17f8ed9b20caec4ca05f33a2968c2a01dac36b3bc53487d527c2b85d31276791b9)
(pk 9 30 0x23b6438ffab5bef110d98288d47d73c4ae710fdbe2a12d0c8fea1cdbfbc673375d1a8f0a91f64442f7392891cb771f5c5f4e3f834e5d50aba651427cd4912dd7559fc2ef785403118575e3fcf94e4dbaa9f0adf8437f3fc4b037aaed496eba659559e5ef4f9ae1caf6cc991e0d24e258261a7acee467ad584c861a169f55930c87243dd9bb6e9a2d22fa715f86d32bc93886f2a4987995b427fdf8471ae4dd3956b9a862d08e6882b9212c9c0a6646b3f44df1f985c9d102399dd536160fe6ba624e434fafd496a2b44bff645b88f0bfcae893afbb4e24e61c39ea977092124b49bdec385e130556afdcd9d5ea4aa69f3253f88e33084947c7297fd42a4e1f9a9874647ffa37dc8cf884c32577fc8dd11cee37aa2d11e12bae69dfcf52b55fdfefee7ed1457e4d00cf2feafdfe5c5f9abaa0d4617a92936787e977bde2dd12757a7d8709db)))))
(br 151
(br 166
(br 159
(pk 5 13 0x885946556bba757957698be793d879e9ae9f)
(br 161
(pk 7 27 0xca476734b2a110e3c87c9b5224903dc4cbe4c30aad6111e648cd0cc84c1e0d61c9b66939fd40a67f10a7dc329b789cef9c0b02b1c9e8be63c5d336374c8299c844b8f85d4a16f1ec264bbf9069282bc455cce6dcc5c3036bfe9a0f7359b3e9c5849e61f556bc41c0ac0d6ead06854cd5f3d80b2bfe2dd22152734bbe079a99dbe077a9c65f)
(pk 9 31 0xaf385a15886477552cffdd0b926b26522e4a3ec30c83b0564b32c348a690b3a20d8bea23333610d844f3ceb8683313d90fd7612c35915e8690815a5657a09878321f83496436ca8a68483d868fd58f5323d55a3e1375c270bb15b0da283d34535c90ac1a0697cb2fe90da8439f06b8c2f99b5c650712cf44fbaa866456996695a64a5aabb01f0b148563dcf9afa5805a3e4a07d96ff05151eb5c02b7a43514ac14d7640b10ca45c47e7da886f5dde64ffb1ae21d68d7c2f0e73af49aadb2bb6e9ce5767cce57ffc0ad1fd7193be1732194fe792893c2ebbfdb441c130a0f4eccec21749996d103a6c5789868070d485567925724f576ca730f27f0c0ac26b24fb9b57b61c23993d0a67cf49f070667c5aa8f81b754e715257ff301c4e3dc372487c670166ca6c33be7f8b921ab7b430ed1ed702b9127cbe5d)))
(pk 9 30 0x148783ff6513f9e4b26bbde123326a15699865d76178b92eabde135db9a5c2721a69fe9cf44b330a7520ac8feb992509d5f718a564f2f782efb053cb0bde7a8e736ab6e9eff40b1f07665c9e675c3d266b8a84dfebf83c9dfd4cdef4bc6a320fc27fa793d6719c7bfd1dc88af0fdf29f6f90b70f8a95ece666556aba0e2684dd55d9655f78a85ef48d3a5d264b17cf40ec42ecc827d8ec26538568d39d7a44d701d9b92337a622a6735244b21383d85bd9e4a76e8965ff0ca6a4426793eb99fca27b430edae1c9a21bfd8d998fd35d75b83f67092e89a969f5bb2877ba28fa9e42749bf81f9901ab44f4707809de1d721992b462156887ea51484521a2e6d861fa382e99ab188a8ffcc673fee832ab0ab9ab52ea53c320432130f065991d6ead2780c27a723e3e095930ed7250fe7fb3736eacd1d8fe03569e4041e5974dcc8ef47a6773910623bc5de6cec6dea19c7e0566ce710633d3ba65913ecf5d50e0661965267da5347dc9242c0fffd9e64994d79104e2e7a07f3eebd68ec0307284133df9b39ce9c2e9d854a4c4958719e444f0f3df1d9))
(br 161
(br 91
(br 159
(pk 7 22 0x3fc9a616d0a85d1e69334b391aa4237d01f258d265dbda28060d113834cee61ff36b99bb804cd226d348fa23c3a1d2e66904e7385eb0df40a04da65837baec137e0d1d948aa6f799cf41e972edc974725205aff3ec5a39db09b46ff2bb852e6d718e3531f19c344df6a168b5ff19dc8060e7fb09befa4f136e2570bb6deaad33987a28b52f5f)
(br 162
(pk 6 17 0x245fe7f8c8555dea7d60e35c21055a6957cb4b50bab447bef9278677d2791d49c6338ab5b68c9b0a9c9ee11a80caec5a3b)
(br 171
(pk 7 25 0x22d3dc318aa883c8b53666c5d4ee4a8d04e0a91831ffe0c68f8ac7a37d4399952fe1909aa613ad346b04e70bb6f6496b653bba2ce39c24ee15909d1136643425a6c258ab663c15e6946b64659248e721fbd4ae6760ffca51eaeebb26ef84a1c15936f754c86ca32cb89673b9b2189b15bf)
(br 78
(pk 3 4 0x3eb0bdc86bf)
(br 180
(pk 9 31 0x15d460f5f98c0309c8e9a1242d0564d827272bb6a934634efeace617fad2338bc478d8af1089aaec2e719fde17157853bd69eab73b2ba32a492d3be1fd6e67aeb0b905415a7726c8866851099dce88566cade3f27236fc0d093b23e9dc15d6815693270f05dc5dcc96a7704d6947d4924d9182b6c9569de3c7f4682a771571520906865ff0badcebad253566f95d520ac5455869ce3b9dc637fe11368f0bec83c8f6f9441ef70bb0b92e8650b98fa2b78064831ff34513224f5c5661b4c67f704d2480afc962304ecee7221470aecef7afd6996496ad231f9c96ea492bbdcb4ef91f04ba2a2884a495a2ad0badd3ba907b50c9fae0214db2cf78f0e7277d238ec12a2997cdea0aa502b8f99381aae8f6f9dbb83e772b4d96fabda6932d3bb7c9bc0b3c6473282b236772773b0782d5273b089aae0f7bc7672525a5bef9ff1cd7e2d)
(pk 7 18 0xa1fa4261c35b61709949d7b73dc96ecd59b6978ece405d1e0ad6e8d0982a9eb9be01f8f7b82b46a97d4856f151d767cd275da88fb726d856f6f90dfe34815132a6b45cd76726a092381ae40aa5b243f733692cbea744d91cc92e8c605e16857ae238ba7f38dcd90c2a4dbdcc91da6344f26a917462defa1721aac1599ccac3896ebb0f2dbf))))))
(br 81
(pk 8 29 0xd2de0a6702b2b05d72de3b6fbc41e4703e521f8cee4135bc063451bf9dc527d4ad76bf485f26375de2677afb8cbead84b2027f339e8483c679de3f6957b20d0bb15b9adec6def043addea0fb064f6fbc5d73ff0abe7af8cc39a53f744b7853d4150dee2a02a8716f150d1ea131438545e7a9a4d0fdadd5a640e7760cce970b7868aa311f77143dffb16f12436c88db2974d050da99d103eff5bdfd07b64ceeb96e513f8a3b5b31ebf2f91e75e5a4d95cff175bc2a637ca43a2d278177c8b5e3f556bc4f505484159951e738a2b6f8ccf846761f72355fe89b5fef13b07)
(br 86
(pk 9 29 0x2ba6466d8207dba7a4326fdc241ff0557b4c48666dd1206e650e71896c447a99ee62c384a435643118491dce7451f2ee64daabfe8c6770bac1b70e4cb34df9b42921051d18d23c121a16b19825f57dec6a0ac2c156aadd1f10a63de2e1ff93685f7f169ad5b8baf14eebf06549cb6b11ff0403e2efbbd52ee129dd2e1a174286df702d525fd5a6a7e97687c27bc85943e993d19b15d6598998d1adf8d7c4639dc46ed3d7ce0956ca468503ef60e23c2b4790b48f336f6afb50990cf75323c1f65e32e0c6a9242498330c6bf969789b5ebf208d95878f4b98abeb4df2bb25e0d25b43d58d7fa47b9cd0f3bafcda788385177fc8f23cca25fdc3f324783f536d01f32bdeaca9e08c4348d4348496bdc29ce31e890b442df1d925a8f0b4c780dda6d9ad451a9a167ba3eec9d17e7e3292ef3fb72ac6765f206e09b4293601c0a1bb5767af65a2b4c81a7eab9dc6a09abc20502838cdf8654ef1a07d2d6e85dfd2363c81ad3196ddb24b4289b478289260ad123c16927a3d7)
(pk 8 26 0x7ec60abf57447468ba1f7d41ec34d2390b52105285c70a32d261af942476e00fd11fab9bf210aa3605b040fb0e9dcb455d5582b0fd109368f2bb2dbb1067ab7eb46331973282a2e2ba2a0a896da5d1ab78f0561361cd4bb7ba37a29591e14c910e091eca47865942fec9a7902cae7bcddcb224f56a55ed825eb102a5763cc9955a9760828f7157147dc9392f4ec153d7f53a7442708789dc5415df9ea8f07afcbea4af8283fe88bee6ce755ab4c40e47f11e88f1555996693dc1f2b42b32b04e77cba29082ade07d9))))
(br 166
(br 91
(pk 9 26 0x39c3e927258fa6ac5870b9c92bae430c9f5da276de4b61f995f4f9890db64f636177a84994e6b4bd2de7a9dbf1c438bedf83e111e037d7387e7f089a4c3a7a2164e5a4ebe0cc3893ec93f5a2783e1767066de98a91e8c96d9a9cb0cf414ca32677ab10b9ebb6dc0704c533584e374412642b0512700afede1ded015c88c84d882ed0ef18ed1842534abedb23b8424a5175c27878d3fd1e3207329a9b5466de0a1efacf98dab53f87cf268a28dda23644c816d3245c99e0e57f44c77c864b6187e96bae6509c6b89935d1193b1484f1b7a716fa4c0ae44e35bdb4f5c3896d4f507e4b29a4da5b4576133cb249e8ec24c9adf849c67dae4bf3ffd4e6d41cc3b6b17f2bc33560d23f985ce3616075db2ccb9f0faf75151f3d623fd8ed0535c620a1304dae675fe1c32e7b25d)
(pk 9 25 0x284c2aa65903e57b2fb3fa45b2145f76f166fc21df838bf0a5d144163c0d07ba6911d84f6c135f81f62b730921aa67f1745487c5befeadfd1cd45559642ad948b6d7e49c56dbc097ee47aba2f7e67d7fabe977396d9942e4daed7ea98552d7a5fa3c7a2a07d2d65adec3856244a2c30bb0377778bc9640e5fecb0e7f54cf523dae86056e48fc691f47e16558e6de8dcb3d5760f329742890c1f05672c2c7f54e3ef18babb0d15615f44be61f0f22d4d76592c6afe75efc8d96a56e892daf1690568d245a8d497b3dd1ab57ff8d7c44794dc97e24e1725a3d870aca61e924f5125cce609c39a8a5cc2b02df85f3641599356d3ae0ee60f8d4afcf23e34af0a96e0605193d3573b4c520bf5dc817c6b46ac46ed69fe7cab3535da1d9e298fc2054faac26026d629d3535dba73124d72792bcc93e0e03aaefc626babdfe8f6504d3a03f3c0c62bf915149f737a87d5786fb3f84a34a414d4e496bf2fcc85f61cca6bcb4bf0ac8f7a05628a9609c3b118b0ec605606e662af057fe5d67))
(pk 8 26 0x25ced3a0d2c83d49ae6aaf479eadb9dce7610a37ee45fcecd07f436d83c32e47f9aa4e7617fabdd1151445d616dff413069aba690936172c83d56af39616d8c92736c5d5f97ee58861a6ab6bfa921695c084032d2b70bab413ed989e7646ddf9b35f9e0ecf33b9cedf07e50632af056f1abec3cc623a7b7b2c330dfc53be258676ced84ab7b90ca290b929dc27bf05e3b12efc49c9060f2ca68fd9e25f33912197fcffaf27d7f856e0ad5b224f8513b74f649dffa739941249cd90ad35bedae6c28e3066bfe0e3c80743319dc6581ad35792de60fd4424ee48ef607e72a3b463562f93bbaef7199d488a27226369fd88562189afe7926b281dd1789884923cefb2cf3dc8e2fbda45bacf4fcd0f2f3e039cb567)))))))
(br 113
(br 100
(br 141
(pk 7 25 0x36d3bdcf4ca9ac30998e7b7e2e8fd5f7fb64f2ea8a731352ec8922766d0fd6cdb84a70e9e4b6933fced1c9b6b36bdfd24eee876862b4e8fbbfd3476bf73296a53ad8aa86b78aa50e919f076f6d66cd7b2d185d5ac76a76e94965532329f6a5)
(br 146
(pk 8 21 0xda8f8cefe71ab56b61c27239b7643f50b51bb6b0def31365c6199309c9f72c2ff0736406197ae6dc10ad38ad67463279aff4fa1b92720ef75241d7a46b76d4f8559fad6094e56b9c23df0c58caebab6d66dc396bd91948c04e5853f61d4e29a2d0ebe0cdb38c716d923067f7c27babb438ddb246431a45707c2a8f8c6aa32dac57f92df3ecc9f7bd4e1fa7ec1332bed8e55a7a56ec9995343243cf94f6b60d876da5)
(pk 9 28 0x77d16599569b9a693c64cc55db3517a6919fc86a993c9781dc94f82ec8ba6724883df923d10bbcce897c664bb233db39267cbc9f32f4012f91cb6666ae8a68ccb40d3e4ad4331b2e7d563b10da96e5d5f9de6e1747a953f152fcab3d3547b4ab14c2af99d10f0e19cf64491239ada09c1d8749a8403279dedb5bdb2c418b397466d966547c9602e890c1e7458d2130fc86757c86024718d1e1737c8c2c4ba8f9481f3fba2cceb997fc4b4b541ecb6d4d7440de08cd66ce6de54cecdb724261aa9fbdccda1d5f1d90ce77ca848d84e5d77f8a85765b6903a6a7e7380ff27bc84154323e5f7452d38d465699ce8b1ab2a9c2a11b5ff31d6ea16cb02d5dc3f296e854cfd711abccd8867778be33964f93ce6ceab539541e1361c3f19e446766178777629592ed88aad4636e5d3fa6a1d91b6645e8529099559fc473b3d48922d45f019cc02ef55be4febb5b994263700c5f61c07a7234b6b)))
(br 103
(br 146
(pk 7 24 0x7fa2d5d571f656bb26c95a58a719cb8f2571f32fdcc2ff5564e1f80ec2c9dd34a32d45af30baa348a2cf8c76c5dd380ec41a017af700aabaec9d1f01d2b6d3e530a733fe9587e9f74d1f6d28adb3ffc8faf725be49466caecfb31874e5911b13d6eafd343f4f1969b85f2dd15c36dc093fbfc03c74fb0d85698dc272347cef3aa0e7b6b)
(pk 9 28 0xbbeacc2eb5875d710ccdd752cb02f6b07afd3a9329e68df1db6135997fea8d4ef447a5dd765d0cd8a6a77a3705da78d19fc9364429a18676ca7cb4711c172ebaaa4f48fa747dd7012ddadb6914eafc7e0d24d9552b48b2df3ba116cd6b46c9d1f75c3f14f16515b23b5fa4549d371c1c1d0c96f4e4f3db5d09cc468a496597caba074fc70b9a1c3d4229c27cdae9cc7916db755cc71eb302e99668d867c070f5c2cc667ad38745330cf8ce3cc28653a7b6ccb2c0e8cc34245e395dbb5f4fc19b2d7ea9a377cb30f59d385d3f30e589c0bace9c12a4aaaf2d7b29f80f961d0483cfac27149a74ff8e53c89767b7e295ae7c09a3afb11f53e8d21bdd5f0d246f50498da30bd265763baf85f3b419068afd7516f40eda53a939fdb40f8f8466df252e4af88d8425340e1f9fdd72957baa134f992bec4f7fc3eb0d3a2ca5cca1d8add5218b7b2bf54cf5538baeab981b0ebdd3e45e17a29232ba7c347a2e3fa2edc1b86a9d99fe30d3fa8386363f01e2e9f1cf53db587c83f4edb61735fe594e2984c34dbca79fa5))
(br 146
(pk 8 38 0x33abebb31abd871b834fd5f92cb63366526d9601f56e9d15a4affb8cd2985fe7eb2c955ef7c13d5f466ae2ffff1c7bb6f092f525d34d7f4b6c3b670661ad30b6d5466f54d2d24da7ec16591a94aec9d1e7eab5b2ddb786a5bd5ee9a32359a4cb64b6fcb7e1db785eead2a99e2c2d246375f92f5dea8b5160f9d77463e19236cdac63e14f2fdd79f07454d1987ff01c4e60e691b3f6edbd96e8b2757d2d47cc2aaaf1553caeb5bdc733e33ad6d95ece4bd88b798d3ea4e15ac6ed961c273fa2cad62bf4fd967ea6b6a87e1ef459dbb6e508cbea66cb3947d5f7b86de1af943b466ccbd72d27fe388666afa5b743f11bfe1d255add147d96afbdcab167ab395cebd69d7b7155fa4f9596bf9)
(br 76
(pk 5 15 0x9d8b3568a67e81a5f4ff09281f47dba9f6387eb7)
(br 107
(pk 7 22 0x14e09ca7ad11e62c603dfa34a77e9eab7c1463f63e610f2b47e2353a566571fa2e53b0e38668e2c7f62bf352aa7d49d3448ab424b6d268edc953f04f2f1fa27c2c9dc98f42ebb74652512d3ff89fc32b)
(pk 9 30 0x6309a51498f2f2d7d500dbafcca47a18c96b30992e8d90296baa8f8cd9d1c9d22612eb0eb730eca53a1985557ece17672048e9c6b939951f2a9225f4987e2ba8db36b134ab4d9336db23c3cd9c1a16290c976bb8daa6560a4ca5642ca27396c5f33dad871f098d26d926d1f2a8dc3a19020107c2e0eab80ddfad30c9748f19c05d697f4919b3a2ca0f0bb824a0bad967b5865ece0d2a8bb8516ed14e5d1b6356fd161cdb824d91aae5acaf9a45531cb465bf25520cdf44daf49b366924520f95d5f6875757e73bdd871d997e539ca4caabfc2a491c1e959285d3e61b598db6d18b592e1ad2b47edd63838ce23eb5bd00d872194ee3479758d95ce2138edb6d9499645f03ab5ba95cfc28a7aa4494262e83467ab5add761ca2a32d66ab653ed25b7e334c7b87c5d28abf09b0ec4b591d785d33aa80ebf3380e3af975c074a53ed958f53967d0e3f4c47ec694561d7e1e23dfb3b84679f2be3e1a9fa3f50c6cbf4ba35e672c29d61d19453fad9218be5703607d564bdc906895956b145f92da3eebd388cfdbf05d398d539456254cf4aa374f85e9abf6ced525ac392e896f5d9c635e57c58b697088e7cb59da3e514cb5fff))))))
(br 114
(br 103
(br 146
(pk 9 34 0x5fb33db1b134c5a3e4b4adeecb19ab8f785961315e772ee564ad0b0d28f8a7fe334f0ae0dfc917b54464ae729d5dcdef25038a64d9ce1244d205a88516873ed512da5716c9ca7df10bdb3ff6a8cdb18db064a28db5b74e9dc7a274dc223ffff2c9c26bf05146cf7cdaaf5d2a82bb325c2af81c9e73b7c296fcf06ed939cd7b10ec92935acb29dc0f8e27708ff66d03f44944d270b6d6f7e38cd3be5b26d8e9e2d9e31d961aaf798d369c03b7b6c7e11ff236a6bd89a47eb4d2b013a2b6b594d2a4e45b89c637216b64e77bf1d5f09db64fa7a107e0fe2c1a7fcff53be55d5f81ce63fda6b8961fa34044d3ec0371e1326dce3d8fd7fbe53b16d85725bdf4edb236de8f13487e1789dde31ca2f7175e36bfad68f9881def319ebd9ff1e3d01b270fdbf3e1f7fd8ecf57a7f74739164709d49f6afd86f7b2760c9edb0fd45)
(br 151
(pk 8 29 0xd90caee9cff1e8f96c6e1329c6fa33223ff9490b58598fb5f29c667f07ba6930fcca1929563b013bdc9068296c26cb8d3dc8c690cb7d1e4a0165d04d998f57c14953ee494c0f96465ef25b92c2b74ad974e4f239ce577f90378c53995d83c04862ec7ba62c935d4862e89a4fd9567c9efbb55bd92f327b4329c3c8d5b74ceaeca4e427b7a333d1ec58ba5b725849e7785df60755a3ebc512780a688fa725e3700b34d32afa85ef3f8863b7a09f644722c7e33ff3dbd079dc46d70c3ee0a9a39666097a8a3638960e59293cd65e8ffc997f24c71311dd8645b759f3e5ae4f9b89f9e0fc0985280e039767733c5d017bcc01a77b7faad2b4fb1)
(br 162
(pk 7 23 0x4ee27b0f0b4cdeed961b680d89d66cfaaea4e9a4623d169fbe2785a76e91ffe2bd78141fa2d66c9f8e2693188d9b3d84237b5e3d5152984a2cf97fb609c13fb52707a6984a7f68ca7ff27ea2b929fb793ec26cdbc763e91f163b60e9cf73ecee07eb7a3af22d4fba45b42c775)
(pk 9 28 0xc18c9492197f6eb87cb6634fc0453ed81b0866bf3e6ba3521279ce8b47a3edb1270ee74c47b19f36da54b4aa5747dee234f2be3c4a5d484669b724a2aac649f4b4ee1d402ce7efc4db6d3e52c612afd9c6bd18f85a9bfee8b364ebf321ee3c84b6f931c28276453ba09db15edc57a14fc9dd1e944a31cc9ead307bfe3fd88acec5ba97f98d188c5d3deda695d6613835fe0a8f9296f09fea10527d7c52f70367760cfaf9610557dcc4bfe016467b8f484962332ea13f1cf4272b828affe756274495ec9b23738941efe919ba745983cc8156c66c46721df116b7c0fadd8e26d2b315dfec739d9396d8c8b0a0923ccbdb9b15ad306a7566d5f4d2d9ce0b844a9ac9d48a51e5301bdd15d45aae7d23949ceafd088b5726c0db7e423eb7cef6d3822d367d4849607abb277b3dc7d3ed11bab641f91a7cc98e8d9d22f749b4207e3de3ff63ba750a6a3e9e29fd91c96ab31a84076cdabf325ed8804bd92db316596dd748d46629adda772445a502d0d2551da85351f47992ea27198cb5c4d7b2583f698a8b6f))))
(br 161
(pk 8 42 0x3c6a333a3d875d965c907e0e01beb2d34e8eca3e7452ccbfe9e9d17e803eca4301687ffda74798cb21196fc654ac9cc6f726c00b7bd3a373d0121acd989368f2d3d131bfad0e8fabe4b1fc8fdc1534238db73fefdcf7c6ddf1c51a6879beb7abe6305a5f7ff65eebf5707eb783f1c32b7d68d4b78b5bd1e573d315f8ae6357ffc1ed98b4ff5f98cb8e4c6a90871b6b1281dd5995d11dbc534fded6b50b751a7399d3cb60399a402c8ede7a6301dd4669b3fe7e4756b2ce70faaea7420585e7f0d730784aded7f6f54e353a0fff236bb9d597165b1998dfab585f838cf680e0dae83dfd2ddbd288d3aa3c5f47c9647b798d353f39c66fd5ad97a1c7385dcfe13239f53a90994fd4f14c177319708d9a9385e7d238bef673a5edc7f5736e3abe32b3bdca708baf9)
(br 107
(pk 9 35 0x7ff4b3d569d03eeee35eb44b81655d7708f64a4c59ae07d8583d874e81d998a363d5a0a9f2cb9b34834a2ea9fc961f81f18cf1c681f28a757e78d8e4773258387ecc5f7b35c76d417ffe0de960c0ec723b035a6ccc6c9ceaf7a1cad4e81cc4270fded3f2b80eea1aea296695ad97383103ab43fe9660435c6bb35146b093b5333eacd9969ff3e62fd11e31da4ad93affab58ecf0fd3a120f17c7647018667d7540519fa07d82cb0fd3eaf4fc148e0195c6257658af1ad9038be28a53a9b2fd4fd1607ffce767b2763ab55411bf5d58e6bba0c599facb4fded9e0f5782a30facc1597163307cc31a73ab466953c6493c8ed9308d48d12766bb35d5ef60a7eb2ffc3f4fb1cda8ec0b1fa0f8658bd96ef49d35a3f95e68edde748ed3a5a5161fb0ec261317f39cd45f971981d45002ccd75f91c67a52593d7fec472f9ec1d1a5c1edd5276c7e9569684192cd1a7dcd263b4b87e9a4f7b17d8edd2500d425149aefb7)
(br 97
(pk 9 29 0x25bf46a48c8dc7fb2b5c468383c6426db3d6a237e8be9d7b7447a667e98d66cb4a2d56b1d6e523b50b2727aa8ca5360834156b3e4463d3b22ca6f765ef6d287068cbd24a8d0bf560a261202d3335d1e6413365cd19b9cdb3d52d7ee30a30f08f060f1b828be0e16f6b35cca7547e0db41fecf79588dee7796883cf66e660d7e9ed1a3b1aefd00cef059d08e8d6e5517f6cdae9516bc336cbbbbc6e4a5619b2d59d466a2c125a3c2fed9ab0a310c327bb217fe5eed6252905a01ff6dd5ad84cd9cf68f9956c616cc87ee36d98fedb4625f24534ac6738b997cb2374d3bcd4959295beedd3bd8ec20e33fb3df2c1f7e7b999aed0c1f19499dc91aa3b0a35586eca33e18cfedb432a6ec8496887e677e0ed2db277aaccb1efd2dd451b2339fb5a0fb7c532511fbb758e8f11e16df4cf8d71270938fe259746e32b53a6b247b88ca9785dc14f96d186f26a4ed0df064fdf88e693c38bf9927fd8cc3c4303cbaf76068f9e54925e019de6a7fb581924ea4e4f7b9c6b749bffbc127da325b9fc663c1e5b3ab657ee6242196bc1a3519de6a66327612ba671a3db0bf3b87)
(pk 9 34 0x9683aadfb2cb641e0a9425f6ad7e8270e1921323aac968f60a32f9877b9a7f6d11b1577075f72a60e6a8cc530fab554903e3712dcc959dbc6f7099361fb69ab7dfae1f660c8c41af1b684c9b1935737bbf58766515b629bd836636c723b87ca2ab51f6d81d5f2547a776e8bec3b6bde580fbd5557f6476df216b6aa20c0b58dad34a695d9a5d3f45ac75687a076589a554a47d8b42711ef87ec756a7e19c5b2e5b756ea438f6fd6d8be076d2dab4fe2b5487eff6eabac1b87d1a7edf4ac9d9439a309bddfa90e6aaf0547d3b864a67ac39fc0e2f8ebed5a25df2d98dac0533f73dd9f086766331d4c81f644be1f4fdeccaad356d86a8cbe33930ce8d6c67b5be51587e446622772fdfa6e076d0517cc4f7647bb63aa514b528ac76156b7c3f021ec7d7f6e3063ea2d255783ec0c030afcaffcca552557acd9349696657638ce5c3f64ead28adb6ebdfa415c4ee269f637fe0f33b2ad61bbf4051a4ee9f62529d66329aa3ca5ed265b64e0277a34e75ad3b9d93c9b6392add84ff3f798dbd2a295e9f28a6ac1a7ec2dd46fc93e147ed6b6fa201db262cd6e2fb6d875f9d58c5d)))))
(br 86
(pk 0 0 0x0)
(br 107
(br 126
(br 180
(pk 8 31 0x5bee894f366d3a2987feeb44b9e9771bb5b3e5bd773315a0e629f2a8e90b374adc1a133defae22d2b9cad0a2ab2fff3ff884a3439cccb67f7bd4fe278a51ff3cad9f0ea35ff8e1976edd2ab2750b0339fc473b8d7465dbb1d3e0a6346a3d2b64e8b337fe87374ddad0bcadb73f87e8d64e12555a40dffcd49b4ad1081c1e9f230eb3cfe4acc554985e39de55dcf6c4c19ab36dd5683a6eb9e9380eb49491f9ba8c930f4ff8b438e58f939ff1b8d81eb730edd9f2da6b996feca2959fc251b37717ee72fc1d5cc712d79bae73c554cb0a8f12b337727678af8b1ba3c3acf39c964cddd0e63db993cddc5be3cf95cff07c68e72bb18a88d6633b7171993aa72a9cbd85dc62d)
(br 100
(pk 8 27 0x189fd491566c884e7923ba6db0dc8d9e5b5b83dc90f87e134dd266587adcb64735d2f0e3ff4804033e0e0de7732b0e6bf549dc690dcbb026b8106c3810b3d97e08c5a8ff033a00db9563a9f587c9e48d6b2f352f982f181f167fa705f7572d3eaf3fb3de335cb7cc377f9d4ca65c5b3cb7eb99f8e39ad04e7c1bc5b3bf03a02592df24cab3697732f7fab58206ebcaef5549005ae02caed38b69e0abaa7c025b3fe39cde7fb29c59b3732dfc6badb3fd9caad3e037dbfac3a6aed61f09cfccb2f82a8b1bb9f3e1d03e9dca481c2c01392faa8f76ec2ce745aed94e6caaab011b840b53b02ce71782a508e6567bdaa6e4a7c37e76e7925e4ebc6e984c6e7345fb463df2474050f23625fad966e9dd2fd)
(br 80
(pk 5 15 0x9516a3257baf79573d6e8b27b04e7312bb6dfe1d)
(br 84
(pk 5 19 0x1f84df91abc46e49fff40e9592f2440e5f0e99b6d3a6a7f5573d8257)
(br 162
(pk 6 15 0x3db9a7c94bf194d7b1d3a8aabc5fb30a3e8bb9692a8c1b3622fd9a3dd77b7be77fc9ecf)
(pk 9 35 0x27c655e651e8f87e7d730cb9b3cb67d9f8cda34fe9a2e4baa472c9ce4f74cc191e7f078351f468ea9410e62afc7306842958538b4e712c95bafa12ebc944d2061f606d14da43f61ba60f4d9f8c1e398f6edbaefb18850c72c9132ae07a45c3e95b74ae1325805809ca7745a3f9b918967edb319f1512b3cc412bf83dc90bd5e72131bbfa629d1505136071dae169b7650a657644fe6a73a752556af394f95db739c94ca3a4f91a1eaa3aa2d60c9e5b749ca2d1aaf2aa743afd01b8a9a93d87c73f996327ec1875428b27b6cbeeb829b742faadba569d4fc3540db6c3b2e0fe9e658781b3298ce4fd48a928d29383c73072e4731edcb23eb5dcce7250e98da36db30fd353f9958849539545fc10e21278efcc19bbde5fa45ef478dd941e5fc5ac40fa770d2968aad48e5fa7564bf0ea5a9dc6e6a8d3270fbbb95da29b4a6aed506515cc8e5935ce731919fba1c0f24519f4a2592fc8c498c8e07f0e1cf760d5084383090161fb0bdf4579a258d24ae5a0166b8dd3a01551f67d1e8b4cb4fa5155d48baf15d8346bdecc1478e34ea862cd2c95d74ea4585cb2ec086a976917bd169d46fed3e640a7f631525a6a9dd873066a7f25b0def5fb103e575a45fff))))))
(br 141
(pk 9 28 0xf126a9d2eeaf77760642d18b7a28ea3ae8ac9e2ccf1dbbc580c7553e39ed4e9e7d18de24f0fc768e63b654ea4e9f25e029d3a9b23f1db7d355d511288f938ecc49e7d63a9dd32e29fa48cc6b712b1d2eab7523c1684c7623b0fdbf1a06bc534553558a3be7d6d74806c7093bc2578a851bed2e0189c8ea731dd19e0184eaea34c5d5e2aa118c63c659680642c4b165f89c75797329fa4c70f11b02de202fe9ae1d07a391e34e114555b2dd0fc77fe288938d73cffb0a7d93b24a4dddce4a39154c1ffbc26fc9a76734b6066c868bf6b8cbb26e0f01a6f6987fdf8dc2777b109ee923374702827535d8dc774e0525efc9ae974d530fd2dc74f83c76b4c6e47d3990354931234d6c8ec53b1f14fed2744a1fff8ecf7c584e4d4ec7cff127fb123b6ba406cca75f945cc1e3b192fe74272348862bf4ee17549de6ad18b28ecb6a7239a59558616649c269f35c04e6c89b846b217a6a93bdffedf1904be1289c55d9a96bbb9955a6ba4d17238e25c9c4a651972576554fe784e2325f493a76068e14eaed93bbbbc64bc969ca75b0d16774c10c53b5b852ee299555d4fb3dbadfda7319016e12db6b74ef1dba53e13a3b9)
(br 146
(br 102
(pk 8 23 0x2a6bf127018d2598cf7d87da1ce26bb68031a35bf47cfe328752ca274c693180d329192d892701d346142d3ebf627fda10b8b587d834b9af16b312d8d0ee58ca68d3a771b95d5e61cbd3e1d0535d7e5da7d8890b1b2c34afc57c19181d98a8fa976145a7117730a3ca295dccca5317e2a94665758ded559be710bce33c8901b1b4e5b2c8bf665153baa17f79bec1a337f02c6694a29ae07dbb8701098e07c191a1a5fa319bfa2c66a286ed70bb94466c53307961501d2aa88b12e0c051f30f9625808685dd9a853ff105e4728bc581a6b452329c1c66e24689260de2c2dd547b2b776417715c9dd1b8347d394ee263ee91a17a8a29f0b56ffb)
(pk 9 25 0x15af6071936e08673ccf0cd2e58158b0757705c71991cf9d36260cd12945a102accd43a8d74d2b3884eb74fbdb6cc4dfad50a6aba7e1911fb2d2a499fba0389cc53eb74fd35429e1c8a91b422e3fb3cc5b6ad259727d2e156c99449c96c39ab05541936d38fa5756fb24c976e2d866d71afcc4243fb6d472d253db9f7d9ae8fbaec3aaf6c7d629f5fa30dfde6dd74473f3f8648b937bc46e27bd8ab4058b22d8a7d9ecc1c6abb2322fd9b6dcef22f6d3f38f4501546dba1334d568a36d1b8addc0711c0f160302b06660cc592729edf1c079a3f98cb97e1d52729c08ddb55ab74d1e65ca7db3dead68a5b55b2f47c04d4b24724e038553eb747c535dafc63018d30349b1b7bf1d9795bb5880e95ce11996e17d38060ae14f81576ebb1da917b5419c5d742ee5b484f201a509380e953ee5345683d09ef6c0d316574d7b50b1f1))
(br 161
(pk 9 26 0x1d02fb6d1b9d4ff034ffb9c14eb84dd96815a9fe5f19311e3ed43836d46b87c75df2bb740a3a7bf14a5fb90fa8f9d4fe57f7fe077da587dda145298d9f5d40d83a24fe4b1d67e42fd95d2dcb2ba648b622a2d228bc5d58257c9ce1f0517cea8deb82a3faaee107c5b75fed93ab1916df393ab76b4236eab7c5d7318be627519469e3bf6e2ba3c66976768b318a945213653de34ac11834b840a8fcc936dc5f577216638e63cb8c4944ac18971c5415d756b7c51754eb663c9a1f595cce626c0b20ce29a512bb8e5b8bb8dd2b6318eff0949266d96310aeb9f1b236fed36e386661f60592b658a8ca6266cc1b08382f5d84f640f92b3e8e83a9dc0f8d3fe7302716c732a2d0cbfff8fc5772682dff6d81cfaaeab835461a62c70abfa43e1d5f95d96df0fcae8e7038498cd65b02c7103a330e87cc399ff30f824d4d8044e3431f3606c9a4fc70481c8cc349c65358ffe570f136775fa3e61513289b630d26ce1d2847c356f355a138748ed93ab98fe3f1d92cbb3)
(pk 9 33 0x137c936b2abc1e9f662fafdec054bb6eb966e939b75d19a8a85ba1727e679e05c9c59bdd7256ea1cb00ef60aa4f66cddaf35724c485baeea27fd81ca29a9883ca2dae493488582a7ecbd5acb5b93ca24735c5f10b31dac9cb7e6f6a16e85df428a65755d7239449edb857ef71a4583535cd5e03ba83d966431662fd98487ec368aeb9a91c5f91145a1788496eff81abe99669a8f82adde24f36b117dec0fbe19b7f68c9d51a43e556c81d6e9d1c2166e6470233cf754c25f2a651f665e6233b631a7c788f6d056125669a8fbaecf7552655278be6d68a8d4d6af6fe7246bdfbaeea834b6a9aacbf0242cf19f84c3af8b7cd745b083dfe5f052fda8c6bb0105328f06434939bf3a45bc4ea596d569fd888b751907b6e4e17c1e6d2517f0db8051e9d75dd55f8c66aeab3dba8f19078d723c6df1bb9c68d78cb6daaaf0fc15a291d340e67df8758319385be7f2cfb336d375be9aa294969d0939900b10ebec058d9984948a74f77e63fe4e9ed2c79ed3cbf256d03a349ee4baa9f6315)))))
(br 103
(br 126
(br 143
(br 162
(pk 8 25 0x3fd965743caf85834e994acaa196606a68b115fdc94e21d8cf661639a4579f24cc1a4d5df462f7a7996f92798d2b7b9295585877c4128b55d78bdc94cd81d9f8cabc1f183ff469298dc95b3de658c8cda93f895f9f30b1090fcfae311bee4ea6dfee49c9f90a0fc24c3ef616398d30686bf64ea14fbd90b49526af8aed7d1a72e260df5d4e981f7fb66d7fbd9853e96bdf360553b0ded245ac20d8e3108e366d93a7e4f2bdce7238bdf49cda1fa7e4fe99169531264ce321684cd)
(br 151
(pk 6 28 0x15aa221ca21fbe52de24565760c931336eeea8e3579439903e7e431c66ec2c1fade68240ad3f64bdfd2d9ef0aab3d73)
(br 159
(pk 9 29 0x5529b2c0d37616f70cdfa2dd539c4b8f32c1e5d27e7e0534f99036bc1ebb13ec0f8d186a471c72aab8aeff4fe2b16e2be39e72c8b7fcaa15dff16b33271a58646e2b31fa7695e9ff13fcaea160d21d7e9f9e4e4e71753ef746b15abef7bc4cd853053013d337f44bfd5657899c95c1e64aa3a01195584c1df1db0babb09baaf7698a41d2ead8ea394d0900b3bc6449c961e557bcb69d468b75e14e5365397542e1f54c269d6db6849ce9f2426eea816fc338593ea40d2663c8f7a07d791e3a14e69f61c8ce59f55e9d3d1b8ba124d94c1b82f55ed8ace5ef1a2c21336985d29d563709bdee96169d5f849f6f2c9f8f0e8a51ea72875b9e4f7aa478931c6904c0deac689e8d4f8663c4baf36d7d3f6167df605e3a53fe0d99a426d68a5dcaa0d8ea148de906bfded6ee0eade1)
(pk 9 33 0x78c0cd0a7fcea9cadd8647ff87eab60659016ea4cea8aec3343769b5ece85384977e57cfde2296ea4c2f38954da5d4023a24e74ebef26ed24185e40dc43a2e94eea4d50419b51c1ff773ca4cc2ccaa10cc617a3dc79b23dc84e02e1082f7aaf0f2740dda72af9f4c6597771c72c0f327185ef79b81fce9542723a4d0f8e45f8351e29e5ede626d7e1a29a2e487ef7050983db4c2531232c352ba6149c42602241326f7b998ecb39ca7710d2ec03969493221cf465d795f5763a58641e348c1a4c94271206dcd90d354eeb827dee67a9d8f0a72c1acd2c746bae47a74cbc4320450e3a4a7bb47a3e976a4499b0a64c96a7013d57dff69fb15c630f03e71bfcf73d31cb52b0d51f7e4956c04c49c3de9c53a4abf4987fb607e50e9a0d7f83dd2afb93ec0d25ed0992b98059996cf4e5eebf9f))))
(br 161
(br 71
(pk 8 25 0x32cce38c9ce58534de13ab6ee4aedc3e31f74c3e26cc7cb7b3366418756f9a5d703beccbc7ff4ac94e78ac22bf6bb07cf7043abeebb9bfdd54fd84950c3261f71a14d8ceeebb30348b6c2f1da5dddfd39cc661cd2456ab11d1a34c9ee3ef75bb6fc83224c561f3d03ef6c242c0bce706c2e330d7cc2a4c2f65321866dc94f77caed5f183ff03eaf9c5c92bde3bdeea4d07e38d97d4dcd5629bb2385229b25182f757f9ee456988f6ccb9222db4c97b429936d6e659254bc4dbd81f7a6df72ddccc71f92aad2b4b5ee7b5906c7b9ac37f45355bdd767a1d46b11879936e4bdcc56e9a07ce24ae4a9953f607ca291a2d49c9e4bcf7fee498c940db6c036d07042732d12c9b77241915bdec2cda51a43e07c1ec569adb3d9d)
(br 171
(pk 5 11 0x15f1c9e7d320fd8ea348607fb98c4b0d31cc6eb99)
(pk 9 27 0x2d6638eb853626d7e3738ce48c2668142f1364709c7390f0d5269d7e40a3ee19f985831f657fe26d6457ebbc412570d5f712b26dd457c20e30e58eb96473229bdc66c86f17247507d9393d3606dd2afbaec7b704984c79ab5997254850e4dcd03eaf9168387effda1217555664346eff6301d224ddaff7392d15dbaf7b2d167385e5b3185dfe58318fdf984de58ca34a4fa432d896336ff4b51ac1adca47692dab8fac795bafec753c41ce585b4e74a3e4b44c83bb097b32da14c09ddaa6c184ff8616d4d86f1b032fdc5b7d843ffe1438ccaec53eda2cdd10e7b04eece41453e48e2ff3d89183121792f68abbae9b5835d8fdef78cf6da1e09a38a76d5f7788df69443ebb32d21115be90fbfc5331990cb9c22d36184bbc4bd6c1066d255dd58307f39069aea8a6bf55bbb996d3184f30cb9936e4a3e299dbb983727bd0b134a2c8b0a4f12f88399063bc4a42077bc2f0253d3f789d584e76591b215bcd3903ead88041aa21f778494a340177a6cb7ebb1598c13fea9aacc89bda7241b03b45134ca5e1f52bff7265e6106f99d5014d14b9fb558483552ccd813ed561314cffbb3d8cf3789ef1c57ebb683e6692da522c949b2b9f428211d)))
(br 95
(pk 8 24 0x1224895ceac2f70fc1ccb3180bc6456e168f53f4664e75312d6c7a8603b932612c1dde4d039c9190c07699663e91e93f022661079344c06d760681b67e5b1ccff7b0abba3ccf4b578065df99bbd225bd08f9ba42667d8cb8f64e576de6af5ba4c8f9a1339a5153cbdd3d26d2bf6f707a912cf406c899ab15d8e4f2561230796c46e932730701eac7df75785e7b21bd32d4dacf7b632ccb6997e2019f929eadcc38e636a4b7617533cf7ddf8337e01b1301b0d1902612795d6e7a02c4b2e826ef7b04ed617406f2fdc29c78c396336b5848dc5d01027221ae30f810ba6acb5bde560eadb1)
(br 173
(pk 8 23 0x14c1273287c93a5acb77747c0d964b7ccda5d36d9221e041a69357632c710fe593410633629ac3e4b0c8205cadc94686515f361de641b1de6bbae9b145efb14529ef68fff6664b4b4634d99a40df2408768b164f789280de5839ccfa03935eb6ff9c4941edbc562699724ef26dd3079d57f95c1c291a61633ecf5b40da682899b6b7293f98327b1fdb69eb0e79ed1a2ebaa7a02ab12c140d9f715b1)
(br 169
(pk 0 0 0x0)
(br 89
(pk 8 37 0x15d0368d363c8e7f1afcdabec747d40b7240798a2e1a349b09cff11fb2a98d5325ef7bfa7f7a3457bd77ec1357cd7915b39b46b0c0db1def0147c99e455720a393d48b107375d2ca37bfda443f7f4a21c97a567266e262b2896887b507cdc92c9aef7f4c0fc9af6455c1ae8fb3f02d40b09fd91c1fcca335d9a6ec02ccc819e4e414c6593d310124e33c32fee496c04e497f33346bde0a62139e5d349bfaef0bb65a1f7772dd2b77775f3c8f3d40ccbd1fcda37d9443936fe9e4cce4140464c449fe10ff339b607ec08375c158ead57f5fd1a7a6301577a424e131746223c29677bd915b3f685be617a34c6c5679396582a5177ed5e7a0a178c9ca443c91176ac137d8eb85b929680bfa32ff49e0592f39279998c34f37cba414c41cf62591db)
(pk 8 30 0x1f3cc941b19665e87f9a568d326dda201eb80db12303b2d69a68a479baa62e6c329b724e6ef7b91dd71892fddace78ac623246db616d1ffa40eeee4a9a1a258e664ea4b012a89ad8c3698f9e6651e7b0d26caa8d313a90e7461ff6da56b77be7831132792b3dfd8486db6d188362f39ba4d7725ee07218ba9685129b5ec4c0a07cb6048617a8a38803797fb2062ba4def3fd190c02c148f337f72dd5324a5909e66d5146b8bceee1e62db0124e10c1cc6ac4b0e2932c85e476d7b829277f490643e2eb92ea80f300839d41eab18c892b913602841945332bbfc758d15fd90dcd56f41748e64b6124a6b8084be68f0c397f3ff2bb1dd726a56193fd8276b079cde93695a34756231ab6da9)))))))
(br 146
(br 154
(pk 6 21 0xc2477acb7c9ae53ba68e71a3d27ecc61730bd11d2c7ac4a764a30cfbc617b3b833ece6fcf63f2b85955a4cb66b9929dcc57f16249fdaadd)
(br 140
(pk 7 19 0x1168e9bed5653a59fe6e9f3cafc79719cb063fd5ce29355b999f7e2b9b981e0c1cc27b3da738d353ebf120e224a316134c9a6bde9e7b1c634d750aa0c04f49ec0c1264db5180e373d3fd195cc68d06a7c66c4b1263a785c159adc3f)
(br 95
(pk 6 18 0x7c9440915b0b7c9fc24036b744f410e0d805f260f2c256e177b8cd821cae5771cc87eccbfea8a6637b)
(br 143
(pk 7 24 0x2dc16bfb1b9808dd4e7780e9eb59f4e21f91d6e1907f4e738ebf00e9e8f5b85d5ff66d5129c8ff7bf16639ceea696b36fb021f0d080d8ae170a72dd29de8f4065122f7d294e317f459e8086449c3e6ec799b036360d57b918abfec668f5129cccf529ccf212d1537736928ba633574d19c5af6af6109253c7edff)
(br 161
(pk 9 29 0x8d0fd978ae1fe359603fbff732358fd132d2c7b8ffc95f0ba3e03a16336cbca67cbd81cb44a232b4c04f98b8b47419073d2c84afd35ef3885ce7394d83a8b7ca438ddeeb5a43e205e24e77bd867883989c613a685d42469e7fba290b183b6e7b22d5f2731cc6038e8c69eb718f175f13d6e14f6f4c48d055bb92ba6ef9ecf614c6f9744f5c3e943263a1f0397ee22b8fc9086997d115ed6236217660badc03addee041f547227ef389efa17b22ccd5d57049efff7f18d9c8082967034784b5997f5cd3535424979c645b8b74e4f9f715ccde399a2d230cbcc827de0c979ce8d036eb99ff8320eeb8b847c74f3da5085fb257303a2cf71a3a3fdd50119ab9925631178f6e3916e719199037818cc4a69c708e40ec44b7b1e789e316b70964e7b25df1f3ff1e050d3ffa27bc970865343f25ec9cb6b778828358c1d614d02d270fe344b06936bf4d3a28f06ffbe5988d018b78be57e9aaeadc37e2d6fd178be57e3f37cc6b730dfbfc6fcc174d7455d6ffbcdf7191e620d09adde3ec2befeee3ed)
(pk 7 25 0x2633c69729697e8ac0841c24628c535d8044c4649cc6f91d2bf87cea9b953d928849c93da710bc536f8dcae57a574432032d8a9b907198695f3400fff87cc4f5fcab1bdac5acf4057e2645b14781d3619213199b81c3f50aac87ebdde639282a3e62909361750a6abae895f277b))))))
(br 151
(br 81
(pk 7 28 0xa738d22377777bd27edfd2390db2f1b0b5d807dd48eff70fcd29c9361fb0980cee57f3277ab1cc084ef755b2c1aadef69b3e3cf65b8f813f73e3aabde805167aea85ebb4d0980c53834e2cf49a3c86f1a569ff69dd444ee3b48bfc8e468f74d27edee49ddbaafe9eabc02c864efcde367a7d565d02aec269f6665f44f6d7)
(br 179
(pk 7 21 0x27d5ff2cb3dc289f9e502d4e05ea81c875e4b23886261aa3307cc7298ed2eaa3c337dbb1f45d238de7cb085d484185f910d8edd15e5d07284ed5d23c1b4accd3e175d52193d4fb88c75af4bb8a637057fb2f3cc997a5dc0875078dc5d2d1f9754a53e13015db2ca33b887c0ed73d)
(br 143
(pk 7 20 0x1d8b9d45df6a4f25b2cbde8b1ec7e1e53b1d841cf76589cf605a8bff22f64a77f29cdc17549d5e80e5b3fcc9ee69e485b270924dbded93f9ea4d6e8baf91601c1f1f42c2055754a56afa9380edf1b83c2e978cdc68ff7b84d3e6526e9b646e03bd26bfb3)
(br 171
(pk 3 6 0x912ebd90d175e8f)
(pk 9 29 0x325181ea4331ee98a2b2019e4a7127788f32e31ba4c7d78a56027926c784a4dd48f57f64eb82849de4f2ba538e933eb65c432122eba67949a18ea0f21843329b39b3aec8c92e8dcf23ac99ec480a6895f0d4b29c5dab3ae431388fa739d1a59218666a4def29c494fb2374713cdf47a312dc69311baa346f1f1195d47848493894fef67ff91fba47ead93bc4c1bdee9ba93dbe931d46fb20e04b2eb6891590fbdec2d92a059a21c3463fffca4223430ec089b8d75c3b0732038ed1a6ecc3d8092f0d21a240c032361cd0f74c271bbde7f3de242ed591fba794994e0ec4008ec1c4bf68d2be1acfff527098bac9c8c1351913fcea1262663323c88c5488c1d1f5e7f8660d18fbb7360af931bff4d2303830841a6368642d15c8e25e3623f185ec39f10fae11b3133275b320ecfe077bc868d175c657050ba4c263c6e6c2774d9f1ec30696db4581a4c268fd8c75094eccc90cb72129ccd76937f4b613239104c9f5e3f0c8ededae1194efa40dd50bcc7018538fca78d788bbe3777612dabefe3ffbc34988b44ab174b64b1f809886907aec4b75d33c992bb9f4b60af7baa0e03c883f279185cea076783f57e35c9f6539b865ae19938b)))))
(br 95
(pk 7 31 0x516cb92a990d5f03997ccf403a3bf1ff1cdaaf3dff36fc8841b8cb44764728b920ba679b6c2e21ff9039e8028fc64303e0870d02d5f695bc56fcc34f20f2ca6b64e5be9162b07db6bf14e79356cdb2abd39f44cce60d997b410e94ef0c40cee2566e0691c86bb7d1753495ee630de7e13268b127ef5b6ac30bd65be5990dcded9e576eb1cef2794a778f)
(br 161
(br 91
(pk 8 25 0x10fafc04c27f8f6694d12c3377e0264c21e8d1d18dfffbdbfb432f9eb9968d31a5a02d2ee09c7c7cdda189bfee60e25a3a137a076ec2612c731a340db115dc28d7cfb896f710e340d809e9a21e5a629a213e88c56e883643e3ae2d1c79adb0391cfaafb090faec0d80e8dd17c9901be4a6c7574428a457779d34a31df5d04ec421761081b1aa7af90d136174c864344d8d51fe5d06c8bf915c0d99b908e8bbc3acd2940682ff92d1ef726c2e7ff8897be144124936ba95995a2473eabb6ce3391d87495489b06c659c8bcc6db2b9c67127945039ff0cee15dfe53babe03e5e8f39cf7fccbe3494cbefccd21a7fa1615e77230364a4d857441f)
(br 81
(pk 8 33 0x6eb9dc4477695fb61bfa63017ca8ad9c83b961440ffb1d669f5cce4e70a03db4936818084da7797e72e63a12fea8bc6b215d0d51d5bc1969ec8b602dee5d824294c57028e836755cfbb83b8ac4db2c537bb158a14db7c8ce42b98389ab7560981e5b617fa6857f45b071c49247796fe4f6ea6d06cdb8adee2683da73b804b63aa301537b402dfd137344ee141c4d83626f15b7c355ccdb56630d0741faddba1aaf1f6e672615bb450bde334af3f32ccbca6c1bdd3f8f16d3f7fafcff9a630ba1a1326fb27fddde84ded7b96cf4c7d1017db6a9246383e45ba9194b0a6dee7bcd20506dbe14c0598ccd2355568f26bd7343)
(pk 8 28 0x85a3e16e8ebe41dc721896f43eb8ad91f6e65c7d5f0c8bfb7b98c11d1990fdec3c14ded0b0d308534557c9aa1e0d63bdec4620a172351bdc0373754761fb06dd071871d9391bd88c1688f06216e303dc463bd0ba341a5b4adf263058fabe61a103bdf3465b1fd9ffc48b7b50b9c11c742982df67a7b0731ef8c7f6724a6dd1f43362e73cee07c8f2ee375162942d1f57fd84e7bcb31e683576c051d077b90ce761318a4336073109da29ea16515939439a4374ca9c747c0dadd960e936cb07c06d8f171e6123d48b88bcb2df8f447d3182cfc049768ef6a40f4ea56e222d363d7b1d0ce5866563f0741df38e3d2ecf47e476301cf44eb76e8a77d3f23d2b7b4fd2d09add1add65a431f1d152e4b7d217c81dec28f4f9054347dedba06e855f57)))
(pk 9 30 0xd97a4b312db3dec1426d1a43036a48bc27d6390fbc4956f3b9de049d44270bd34869a2968081d2c7b174f519610cd21a4d3f7bdbaf10bcae95f2259dd8fcc9a1cfdd7a5441ba29fb77273fc5213ab92d7463ab8eded356ea10299a3ec73eb2dd16152dd4f09d9dd96f6cf527323c2a16e8a7fc5c04c949b669139678a6f6f5baa147f7c46ff054adf2ae88c149b47893aba94460a4b4eb0b5d8c98abb93ba93f04f2c532b827aeb75fef9af8639de426887eefcdd13ca5039fce5fd725228d564b1277c98d1a3dbfa8c971e2178adb201db2cd698badb559aedaf65b0211cf46919b6d6163b6d81d85d72ba34c88d1ac47fa8b09ece9de19276d39dc038efd85678e9ec4b093994ac66c0f98b7d98b73f051d7747267e222cc56f4036d4a171f9ec4bbea14f2b8db4a0aa58e39999dc4a12d9836634aded1a3eadb1caa730aa10294c7b210bbdffecfbf))))))
(br 123
(br 100
(pk 6 14 0xe9e81dee4d89382a50ddfa019de3f4b6256312a6e9c9f67fb1376b02999a1baa908769c04c5ee77)
(pk 9 33 0x74fd29c140e3747d3c29263e9c6e9d7335c0e6356054b4855a09aafa59390c55a53bcd4f7ccfe7be90398cf8fd9126c2f81ded22127e960aa6c70eab52b054b56e628faf29c094ed449dec5361808c835c954d2ee07cc582a494155ae94852296bdc9b5790e34dd7314ea2c1351d39c49d2126d5e3735cc55a0748a7dd2c6ebabe57d4e5711895a6903bfc4b5a81cc62c133e353723e748b5b81f3c6da747bf847c5bddc3e06d1f2526c169d4918cfb3d492525fcd7734e8dccd9d245a925fd0692a3e37a74311e0a7aa4a56ca6b9884c8624eaf03e9f093f35227dfa1262a7021560ac3da46914998835aa3ea9bfa24ea4a746e7a43e07c86027b98c7936af8d0a5174e4db1cae2ae9cf76a4d91ec76a4c49d8d99c60754cf2e983d35869104d8add2ec727928be6b9eab595d501057f4fd7b50a4c5314eccef3b2d8973ed619219a819da62c1b843d29a120e97093a501dc4663a0f1d96ca2ea80ab418c1e194325b87c267f66eaed2d9d50221bd19b139c8b07a70a2af8492d2d0e9739c0f4e7f0a039b80f6b75c533e0121baaaf4f92c6e1a5166de95682a852eb5baf6e310e94dee77))
(br 97
(pk 8 28 0x174e615baff1d8351a4dd704d2bdd1b6b15a57a547bded6ab3519cbd3a232f8b599663df32bbcfaec2f7a732390d1a4f608be0a1f8481c53fe8140a9a073d4eb3da3fb9399195de7c15879139b0e49c47d3ec3a37b469a93e16fcb71d11ef49ec3a16306f9327a131e8eafd938a647fbab53e4fa79979afb0cc6b047294237dc7d5a144ac1cde92fcf7cdbaf791c5b5f9448ef58639cec3aab078778717d229d9707bec951a34d73bce712d6dfd12df998dc49c3af79ec3d5612e7cbfab27c75cc649f0d57791244f7cd567b4a8e9d16b25abba37f96cca865ff488f9fda7f99a2d1ac9cb6436d09dd2bf72fd)
(pk 9 33 0x5b9227a5b70b4c95795d82513884e477bad64f1b5fded56720efd97f8efd17d8752ebcfa347efc96b279fbe2ad14a518bc7a431737e9c9fc281edda70ec8f8991fa7478a6ab2d20bb6ef1b58c2ed6ab32af02df96e4bba0e96ba7e90dc6a6ef3b59285aae6261abf645d7094cdc3eea943ad30796ed68638dc80ff77e39b91737b6e9cbd2fc15fc4a914717c61bf4976aac0b872d614cbac4e6bf3f7a4052d83eaeb749e2887f775c7ea50e8cc1b1ab0ebf7f199d2c5c91fc67c7b7e8a4cabd867f4e9ae2fb6bfa02917b929c821d97a34ccd144375ed6c1238939cef71fa947ec8821d97a344c9fab0e8969c67d3f202cfbe55e25661d3a81620c9e620e8cda2e81c10e7a9dc94a76d39d0ee745a750d2fe80b1caef927707d3e3d1753bb99ae3ea777f03a74a4741d46a164b6639a30683cef25aad8e57749ca45fa2b91a1d651d33efa4b3f4654ac7bf3e56c49cc73f56b038fde92bb74536223fae57127310ea424ada39d690bfe32f2b874ebd72556b749e620a527eb1803fdbf48ef925e7f17c4ab68fb73157d5a510e922e4f5d2f7973c5f3428b))))))))))
(br 145
(br 143
(br 146
(br 109
(pk 8 34 0x7a0dde5982a3d531eb16994cef17f0b885becaf892d9dac2c18c2f7249b5658bfe7bc9c479336e18ff9ae26cb6986939c58b1f1c6b4da0e77b87289cfd992596cb0ffa68f5eeb4e233b8c495f027fce2cfba36a3fbc9ada6dad7be847a3f1fcff6157b7deccead2c91decb86e21bd6a7bc1fe1db25c6b8a37054d7fb90f4ebda05add55ffa84370dfbb965c9e35a3ddb1cb8cda674b1dfcc14ebf675b88f59237b12927f49aa6c3a6b6bac7a24d4e26213be5edbfe7)
(br 106
(pk 7 42 0x1d305e8d7f521d861778c9435560192f3172395b09805990c084f213d1788754919f37a124ce936f95c72d58715dfc32e30c6de6e6184fb0abd6e8ade0a1709d16e20179d5db7267e8b7d497a79f9a4d861d7c8288b0bed1cf64a0ac361151c6841ceb24338c819f4a2bf3f97ef62f3244b45375c849ff)
(pk 9 39 0x12a3ebd622a657b90c7b7e1d3579dcc8ed94fc0aedbce94634922f0e1f81d15dc93bce23895f1d833e827ce47869eb66542f15f610fd98850c1cab64a3eccc15b7f2054e7687e7af938ce2f39ae9af6437f1f64d836167f24d2a84e33885e4acd23b65ef6dbdce4cc547d3746994866bbcef93d85229ed8e57be4b2f7b65b65b61ccacbd1f7bb2d3f74d49051995392537984c45c09adef46e57619442e71b6addb558e6a4335c8e9ad9731bc5100cd73d218defec3bcec611cdec929aa71954e2f7b0e22a7e62c2bf4a98eb47af613abe7919279c5b6d938d86f3a691fd463c5ee83d5f9a8aba633b798a9237997878bdf744ce065e9cf699792bb56f46fbf136d74a2db79c934d53d35ca2c30900ce37f2cbde72f56e87e174d747ad2e1b8ca7a32f7d6b78de7b4a84cfe7192a12cddde510baad1691c95f7b40319914547939d64f6951bb64b60188a51713ac666fea1c5fc38cae0db3344dda38897ce11b2cd6f19052ab09ae5b3d3dcd33966fc3deb433e413acb0903744e2b7a6b50dd7e6355929eade379c70e08ab78740b58b0b6109328dedadd1ec7965d573219299df26abf72dfff)))
(br 104
(pk 8 27 0xcbfdabcc766a5d101f39ae3a28b5d89d8ae9bd3987b8693053a89c26c479efcd764938dcce2b625b50b7866ba4c26c92719c497fd3d9a9e991e9b9354e2c574464d46f8704ffe3ce1a32a2218fc7ff7862271bbe738b6b24b9b1889c7a6e09f6a586d15feaf87866c538def1bc582a437b928de6b8c9e7115baf9369619d43cd413df809c63752ff7bab06e7f61bde5135c9e6d20f68a5bbabe6489de403406a9e7e739fb9d6432de1c7a6ead641992fe9e7510987e247ad70dda828bd09bfa0224cbdeafb6ab0dfe8e1ae754297)
(br 126
(br 62
(pk 6 23 0x9af33a4f3e92964d5ec6e027bdeb6454cef11d7dc5dceb0ebf0a268aa38f17fbd61d5e756305f867be2bce0469a72f08de6b9b648e2aff35ccef382b148aad)
(br 103
(br 169
(pk 5 11 0xda62d9c37bce424e6d9027b7a6d7388adb)
(br 90
(pk 8 24 0xf1f8c3767d097f64c09f3bde9dc303c06097185e78dcc9dda4b9a3d14ceab9eebcf57e17bde753ee179d5de6a81ef61fbc6fe98735439ec65351c60dd9e32eeadfd73287933db8ce62f2ad1e2c7bf09e712c92749d32f232c3c24db35541f8ea24081e9d38d5f3e9cebf068ba757f9e3c29ae49d55bfc79d5c3c3a664a122e8515cf639e5aec53c265f9e3c158202d7a479e92dcf9b337f47a2b975ed5efea6c06892ab2432e62bfb022bcac02f64b739845506cfaea2763d5e2ebdb691ea4affe609e8eb126955268f253cb9b3dd9)
(pk 9 24 0x78ee0a43b65b6f38c93666bf7f4f631a7e1eda7bf15fbced92ae1bdfce7a23d48938c0f472c992bf0fc63e29a4a5d9aa3fd81d2c890791caab36af9470c2e921136e25d91871e673a9e24c450f0c817f4b20d02e13ce9490f8c7b340f9d25bdf14e67b0bdba4af3b060ab7789895db29d4f7380f12bf6d9f5b296bce574d25797f9d43261fb04cd09b1595c15264b2edec2f21bdccdccf413340f8c910e184c3c0f618fc937b4d0fca21339da4d21f49b0de2f7bd9d5617c9d571458783ff1992e73a3d3fd6e8f7b929c93d5f7bc3c3f792755f013d008df849607c990cb7da1fbe403edfe4aea017bb0d5f2b9352806139ebe4cc14a2ff3cec8ab7bb6114085d6d921b9baa06caa513ebdd5f09829cb69e453868e7b22d0f6d2a9cdeea4c94e94587e7af)))
(pk 8 28 0xaf71343f196db682aba7ef6af324c37cbdabc74f2736e66721096ebde81fb55d6589f1a374e95ee4017fd2af8f58f765a97b57cb490baab58ec15b9298f84af06f62c2c5d192187e4ad90dfedfd7303fadf28f051ec64f5d75f3a6abfbb3c5e4c637ff0f6cb26c96f160ff82b64264f3531b6de72a9bc089d736ab23b455b9ae7a1e9a5901fd69a47c3077d8457914e1c627a32177f76cbb633da50161c506e9ec7017fb3)))
(br 90
(pk 6 24 0x94a423dc9ec7829747ad4523fad1664f22d1c54cbe73cfea23d0a92499afb26e111fc4157538c7f1f8c665327fd2e5756f04a9524ca753799dd1)
(br 156
(pk 9 36 0x258fe04b327b04eb9d35ba27a6a327587a91cb05d123bd9a8c83dba2292adcc99707135df92f7555309aec9ee6dfdfd47bdd5e7791c654bd875d10788b963a28fb69ca9199c83cd6c61fd3a33bf670ebc95eebdb1d6a45d6d3339172bcde0209e430f03f2c8e37929f46b04b9bd3f8ff3a12d2fb05c3a9d6d392bf5865aa93db255f3c8a827b3854488b122068ed15cc27898840374c4f9a5a4ae17523fcb8a4c6c0dc8a598e4aef271c5071c7b74e42712019085d30e7ac7413ababe39b70d72e2bc98240a7e1757bd43d7a8960928859c6da0aafa5d5e7d68a6b2109187dba933167e1ad5d9c5738de4f60ba6b7598c03289c80df9a8cb6cd2fc44232a5ca4c25d11158a6ae2579bc195f9ea748f72ea8742e4d5552af8a714d4f22a47c32688647c511e2c27579c4c978cfeda4d0e95fd44f970c9bcf267a104809ca5c6b33759c42757dbc723d7328a929a6652972abadf23271bc69d7baf75)
(pk 9 38 0x61a9145fc0318a60c9aaef5125127bf9a2e18138b44ef04f5afc86fe61b295598ffd1156ec7fc55209b783fecb3ee9e2c3f78a5fe75af1bc7f4d1b8deb609327fac800b0d5f9deb764e2eabe42d441b74a2fe32590198a4f368ddcc5018de598b1354d91381f3531afc6eccb62eab5ef3a8fecebb2c8c8df2e2fc2f7f21bd8fc6cabd987bd26867bb4d2ef65e2f7b6bd7fa393460cca512a8494ebd4d63f8b4fa87e432d995d15bc13157f636cdd574d5609efc6f2bd8c2e8e9eb769dff5b85c13e28cfe20f3a83f09c6f1ba74a3166dc31d75e8e33981f885d76179d765ebc85334c4f6ff26278f5fdb2f1a10c5eb0cf21791c939a6abf1925722ecbb470939508debf7a1fed89e1fede31abe337f2c8abd38cce430498affecbf019e4f72629320aed18af4ff420ab6ebce6ab09bfd5ef79992d86da8e3f89455c82a3f16f7f6dba2324750bd9d7d4f57fa6a92e6bb4bbdab7646f02cb))))))
(br 123
(br 119
(br 106
(pk 9 29 0x7bab33c6e7d4bbfc67cb559c437df60609014babe64b2d8694f382f9ee4f673c8922f3ccd70d26c277b9956f0bb455b94bce0f4d325be8f8dd898647a119e1fb412913101245cb501fcc9e139490cd767b69c899f2679e75223ef9bbc957c7ec7c519ac26bb69f3ec867900c8f34665bd806ff57d2e4f324fabb9d06b816494d509c868d0d2d90320847b5cbc64da74ae65083cca26523f6ffe764eb4c81a6be542cf2b849a9bfb43eed139649b7b3db289f1e399d014977c3c667ea099e67efbc814faf76f1958886ffca0dc091b69aabbbc6f6af9f5ee656100ffbce5f0b78167f2ed9d539b6e7964cfb71297dfe673cecbfade2c2b780a8655759aadf1ac2cc4838702b566b84cf233a0aa6bb2db0e056a9f834e52e23e52bbdc7261d1ef9f46acc3eb6d81a7ef7097f5ece2dd5bdd6d5be46c47be6e53c834ca1796c828f0b95db67eaa61361ce4c63e316d7bc233918299b085ffe6d7b7cbf98da4db6590123a519e8d967d7bb0ea9aecd52e625fe9)
(pk 9 36 0xef9cf29d65904fe3314d2a7eaf9052e9a29f5028f965b5966735c87cc140af3f61757955f2b756b0e79c6fa3cb21ab43a6a9d7c8cace19eafd85c677beb39b320808d2eff9cceb70b9e7eb053356f309964d721b6812ae373c477b514e615c27b00f2ffb6522678cf6d26fffd8d59abc0971fec755c9e177c8da2a11d7c7d8f3282a37d96c1af79c84f46fb7f61f091ef9355bee83af6af7335d6ec9c9e8672cb8f7b48cceb412f3fd9b79576433fb0e63be61ce68694df72f9c4627e7f588db4942eaf61de77bdd672cfd21874ae4b0c04e542af6fb6c00fad59a91bffd2176c883cf3d5f4797ce500f9c9b32874f3a32c95cf3c7cad412aadcfa9adaf77585cc51eff05b782f91e44fedb636eaa6b0c537c9aedaf6afb0e4f6fb656f0af88dd917b0cf977d6e416cba5867323b7bd5f2fd))
(br 155
(br 106
(pk 8 29 0x2586b4bdf46596178cf2329d49ed18d04da6e099108f3db4a2df48928871e31dbc2ec2afa5de823ee90b3ebd2338cb2af99d2ec22352934f3c61e09c436a514ea4d220333c936b3446318c68fa4a787c06b28cae94b3caec6ee693f399e524aef0277b92cfa2522431bb948c6783deb5de27485db0f5a9dedf4d789e4a589b72c7a3d6526997379cc5fc4b33949fc9b54d8596f39895c2e8f058f890bdf3c9d23eed4b2c32fe74a088fe914cce47d4c436bbc609dabcecb67b18fe7a0f35cb29a790bb95d61f00b4685c6b33b133fc7ac2ca1add5f2574bc640c2e8f9e5269d79cc585adeea92c6e7f4883dcc033bd965f)
(pk 8 32 0x530c1417ac8561f7a9d1ba34176a4b1e990d54b542ce232f81aa1ac3e2d509a342ee6c131a5acef4a636f4e38aaab1917d4896a3eca9463af3d4ceaf25f3896bd23b78d52ddf0a6173c473af7e3c07a529db0cfd7fe0cecb9f8446526af188675aa98c52d5e8a3963dd9cbe1550de7f52ee84670b94a514bf846977cf38514e11883cd76d1905ccfd726019e7971951e6b9fc2e62af1975f28cf7ae68f17c2ec3fe7588ffcf57fb1806516f8b4854b8d795e702bf8c9d8d899eff6d33989fdc3e1a7092d4bd2352b5d64a8f0bee961ff2926dbef5de176ce6de946a289733f0f48482ed9ac57bd18895e9ac9b3bdfe5761636cb31b6dbeb782f89e2af12c29d3858f5f))
(br 107
(br 106
(pk 8 29 0x96ba5e8cb2264f6e4b879166ec3195fc65cf18d0a692d46734f09b18c787c242c6d40db0c968f26c269115245cc960f4ebd8caa1df4d0a18be8fa63650af28629150aac82c64f053fa74a29a120325a5f0f73d54971716e17c4eee6570f9fa9a2f96de20a940a9748936a147994e273b946379e942a573e85e3e78dcf099e054d5d32dbd1c9e8096c24d6ac73e73aba2b19d3ee3d413c7c9251b83ce54b7b057880644172fed98d9ca97db1c9cfba124ae1573e448bf16f9f5de48a2c48e16550b95e29a397f01ff)
(pk 8 34 0x3953d2d6c8be7fe957b2fcf09f8e37578beaa0f71a7ff192dcc5f06f4a44ab844f02a998828c29e728bad18b98fbcbbe398f0cb87fc278d7a53b9e02ad0eaa60a8f18ffc5f31514cf2a9a94546bfd18da7fcf20b989dcf7331bf4e9d95751f6e13245848dd27f729043aa9b7c152822deb1bdc969ae4143a1328b3dca7f6c83d223711cca75ecd4ab3d51b946e9d079fc26d94f15035d5bde125b94cf35460a0c98d592c148261f6d97283d22373564e2bb60ca152ae7a686939d438e573e9fb8edb3fbde13078ddcc5f194c3e73cbaba173a70b87c0daa6624d8f63d2b6f91a955eff3a42a2fa5d9e7d256daddcac9dbe356fd69ac4a2517db46556e53fa1f021d7781246e557a5d267f6d619cef99f1a7ea3dc3e8f955b7e7758e4fdf1))
(br 106
(pk 0 0 0x0)
(br 179
(pk 8 29 0x75b65834b8f5da84d46b5617618293cebea9ed4b7c6b8e28a02c7294f454e96fb33a50ccb33cf22d8c7a6263f111f66ff31aa6f9254794519a97e9ee0af17cb098dd64a8f98d699e6b9ab1c64b62fba4cff3abe3f70aa6b0f9899e14c68f670c4d718b3078cc49e8dc7a37736a9d592867ce55c7cd61d12f881adaeff3248347c3afd0a4f5ae637283c2eb748bfd85e29776f87ec20d2d21065aa43e1d3d725220f8a1ca64b5fc5f7cbcf9e3106cdf5b3dab5e23912ff57d84fef3a2cb616bc0aefbd534b2ff7b64e7aa8a6fd6904156212c74c7ade20d01d238378ad9e0d7a2f81)
(pk 9 34 0x119be727de94783d3a7f3dbd6d658cbdf6643158b3dd952e173d8fecd49289ece1cb135c22ac7f6663d2527af62f99ffce53f96cc41e9d79deca63e3d10f95fa233779584b64bad046faa499a34caf720601992434be17bdcacb0cb196ce4c4f22f83c976c6aef148298a5a33aaadca2f947d842e8f336dd784bf6c114d21319e96c7af64b64f9e4d83cfd1ec78be413f8fd9d0d475de3d671afc67b1fd9994cee1f5698c6b3bf0c09bd4bb75ecfd638be0d4b5868f955342aae86a67a3405ef567d578e9fdec5f63a5a553105574ae63c2c9c7b5f19e424d8d62986b3f5b615a115e26951f222742a0eb113319faa282358e28b3bfc2eafab60f3cef25aa6631d27929fa7f81f45a173f56ea998c0347cd7b205f359880806535adb459a9c9b22be2eb))))))
(br 119
(br 141
(br 133
(pk 6 22 0x27fb00abd537bab794aa6a0a7bc3077ce3707764ff7519c8bd4f7f21119836eaf339ed2bbfc046ecbd5355a42b4c66ccaf673626b8296f7c913d89f1)
(br 106
(pk 8 26 0xe66591b128aa6c5696921fd90f9b0b79f0dcab79de02853b7f352408ae02cc19ade252b069e486daa1e6f7411224107f37230f9b5c5537009e7c3489c9496f1a48427b48b89cbee65bf19c84f64b40ad8c52203c292cf7435dadeae89599deb72bf2207a09e7371048ca277a4d76c378c96376b98bd95f996f7c6168b1b90ca2a429e41396fa44cda86de5e65b558277fb95896f733bd8190c26665b0bd64e6a2736a7c99d85c8cce4cee5f38e200d5f0cb7822fff66242c8c48cbf983b6f3338a08cbd6f485bfef7457f7e9)
(pk 8 41 0x1475e08e999c84475a555f6eaa6bb36a32065259f65bd1c5964b7890695c155f08ab4cca799ba57ff36bde8413864acd2b63450fb6cad8150cf7567bf7825045b733bbb15582879cc4fc402bb48494cc237e3994548556bff6398eb9252c44fad79ccce5a89f2e7f9eebc5c1bf88a7db38d9eb5d9368d5743a11099cafc94cdfeea33844bb1d32a690db51f257fb64ea67ea1cd1f9c67ca8f20a438a56cf7a12bfdb0cea8d4bbaab78b6155bbe20bdcb690b053521cf28d096193dd248757a5dca7d2507aad21f6514afd97afc94402f13a9055eaa3302dbdb24af520db80ef8f32dfd2969c9457cafc22c31b90708af09e68fa34aa656157c82bf49834d58621819111a4535ecc5f21102d47cf6bf95cb)))
(br 156
(br 106
(pk 9 30 0xe901f6f729f5aa3eafbace5cb11e69281e62374d09237b4fc5375a569bb84996abe0b8ac9926cc0fe510dc4258e9c55c4a4be36227f0951771d606e50695c860ec874f12e46afa52190b313aef8669466c534fdd6f6fa3773d86f6373f86aba5bebb25258cd2b259286aa3f97f2758448c959ccd223393bd2ecf2069a431da52a3e27f58474aeb0f06be5487d0a6bf23c6d5f90e4acbc1d9592cc6f43897eccc2f33a414c7db78533a6bada9fc96423a77e373e9a848e5bfe6971489077e1e67a0667cd397c633ae96f5717ce5e93991bf99fd66ecff0e61dcd6f5f84cca4a73ab19d0844b5f31574733f4d12e193f7f398be7f575772fc0f4fc5f4de662aee65099ab0d2ce7d207edfb813c3b684ba4e502ab390bc5f61a69fde40f31b0793ff6125be52577babfcd2133411c473cc8237484fa5727b7cf2477b748499ca4e60f6607fb9edbec5b44a57293368afe989ab691dee68ce5209474ae1c577b4d7f1c8e5fdd35d5b0932933f8c93283cf5bcfa14f7c14735f33d6d355d2b9cf0ce6fe23f6648e4be419d)
(pk 9 27 0x32c65c12fc5d4ac1ea9aacb695ee11e2c54cbae89f5f09ef7e6629d5f94cdd4bd790799e424acd96925a3d8629abadd50a5d877d3e5ca7d57fb1f2cfe53e850baafbe25f7facaa9a1d0495fa7fd6117a98bddbe0a8cf9a4e67a1692ab499ef257893dd74c1b9cac11131c95d1533ebc14b4a42f94a7ab32a88c2f8702a1e5d1eab7b668a4735d40cc5f7f5f905569d356dcf74ceaf6eb727d4e4aaaf2d21255d7c95d9c56a8680b9240cfaab0558a4cf77272fb0bb0c9614c114d17f042eaf0741b2ff3df208fa99c17c441f1f045bf9a799bef97347eba6d81e9d6d8aa0935eeb603fd5d473153396d35f2ae0a625a345ec5f50fa89734cd3ca3bd1c1e970efcbf7c47725be60eaa9d5291ee60f46a759e135f9be9e8f9d4ce9525334ad95428436f82895d6eccff18be6fad85cfe6ff339abe1c07a6aed9fccc4b625e1cdf3ffb808b7862ba0b6ce48f012bb7d8672113fb3a47a0976021e6546e089d7213845874d0ef2f59ca6f520c455d6cb37fd82c5aba4594d42972aa7e1d61a68e27f09fd42e57e9))
(br 153
(pk 8 27 0x4b9e7988b0b7775ba56f154caa057662c502f15b949d5bead3384fc740944ce20e174d5b97bfabb1bcca5512d5d99f1e55568100b5b7b90453cd72348407c8b64a2bf10f9fb9b26d35dd521abead3398be25565aed699459edf1bd82e983dcce865f34bafd76739d72c37b3f93a3f5693aaa65484ab08fb985ec99e6f236dca8372fd9787ef6af83f7f02f7e6c2cbff55db6d211fd961fbdb64ea90b6e548d288d1aeda35efcdb978ea1e5be7e952a5de2894eac56fa92efc46f35524c51a470e3123658ba17a5dbf5e73315dade307fc3a6222591886fcf14ae5bb090354d764694cf909cd264361965494fdddd85a5c04819a83577ecc5db18fb8cfe6bbd9037dacb1bd3f4b964d4279f871de3f0e77c8ebc65bd76a92f77365541e9)
(br 159
(br 126
(pk 8 26 0x7f709480ab4b6243e5c78fe87f9e13cb14a1d860425ee5b1d26d2b3c58a1428a05fe5b616cdb61fc9629bdca52d6d4790ff372618c2678278f5ab4ce7519837cca58ac459d5eeb4ca454692d82d78e6026696b4d8ac153a958dca4b61a6ac230552d85e58dcd44cc58d05504ca4795ffe6f07465f3c2f11bc33e6152e677f9955a2232cdec5759a9d70e558092b0a95ffcc33f95db6fac3bdcf1eb3c96cca0885199bd5e970bab7a4014ad1e2a09cdec2dee7488875edd6e4a5d5a6505e5)
(pk 9 35 0x24cc263704c8bc41e016d350792c0304c89c7144fc31f59ce7262441a55efe2b451b83dc8fa39c51bbf9ce3e068c3da751741af55bc2a62fff378d2e7b52e5011fd3d766734670eb6a7fba7b8476cc34d01514e53787f7fbd4ff66a10bab56e755bc522a61a783cb7df30ca714cd377cc5bc5d0d9118bb41bba5919b142a1d614d2c9e7941133020564516b7329d42edf28a2e949bd1847ffb15198b6f3077dbafe9d5d67dc382a757356bc5d6dd2794b7d1faf3984f8b251e137b9cb952b1c784b27d4b8ddea570b9e3fedf1f4755aaf316dc3e89619c91bdc2ef56fadc82f1151ee68811f46ee5568bc0d662c84b51345c80def04669ecd48f35309b8d44b3709aadbffe3512c9d969a79138d6dc93727b2cf2b0c578abdbc518aef75a62b3ed18ab7338ebd85d5e4f19d92addd3c415feaf47a5c2e9a6fe9))
(br 180
(br 146
(pk 8 27 0x2a3f8ffea1bf0ee99a987435da926078a21d6a311f896fc2c2f4d6c8f5c3aedd6c2d1aea9766f10e6be422c33d4ffd961cd7e675b935370dc37a1176ffcc2ec32c849c8983713abc084035248ee6721f8498b76b635cd408d6ac789bf8aae82a9411f54d6cf3307e46582bf9eb66d35859f22f75e7a92430170bc6bd1a052dfea28e5a6b0b3bd49ab32f7582b68b50d977b5c080d6ac52590814e7ea7f9bcc38ab79f56fdb1584cfecca55241be52160a689ae0d65a3c86a4b0b4696cb7817bbfac39984b9b41)
(br 126
(pk 8 25 0x1b24ebcb94e51d7e33cf3054d235da4c2453b2e6934d1bc5062ef133adc9a517092614c1c0dcb3a26ffad88d2ab73cff3732c2e372556e18af10ff5a5dc6fcceb5b7299756af929aeadf6c38478719d6e664ac2cb388c4388776c52895c8f389999dfecb08a84e72dcd3c827f783f17f32fc48b79bb262afd3acfe57f0b7ed7e9a04e6399d1ce87955a67a8a67a36195cb6377b57deec3b5)
(pk 9 29 0x1c84a4c274d0d6696fad62f29d4ce4b30e18463d44537dbde673dd5e7b9b3932e7408fa8c3f575a93e9f3baf79ee4cae17bf85d67b2d5776119c92f3ffa39593c61fcc7a95ce78672f7a4d773af2337c994d4e55a3fb942bac738b56d5ade752870cf14b03d5ce6c1f6ff4984ef98a3d889eafebb3546baccedd62aad191d265913aabe6758884c2f23b92b84a889abb23f3629867f4e9dfec25fd37394c52770c1abb5bdcb343f1b9ae7fbf1cf7c6f47deedd7b0575d78218cdfdd5c14b57dffd56f7bb2f079be8ee9a31ba4c468b7930534ef26a87628bbec7fc32cf30913799e6fce5af08c75df07f355ab581b0b0bd26433291c26377261a8a945bccc342e0f3a99c255e933c8dcfe4b6184ca2810c5e677bfa0d7b84bc60f5d9acd61abc05beb60b769cd00ca20f45849e46e4ebf9afb265a75ed6f353c9fca25b75a08fe250504b2eef90eec42d4949ad030f8a5fef1b949b09d5f5240bbfea7a9fca58b84cf78d4914d96c5617512b25dd87890621a9590ffeac59a4d0bbeb1a6ff88fece0b99fad18b33ac2c82bf37cde7fdbd2787)))
(br 146
(pk 8 31 0x7e16fcf57be4f9eb8b051202a87143a516aa3ea4895e35e8cf15b57437d0964f59a75ca895be6fa0f29ce5ceb67be5169f4949b4babc742e069b7abd8584829ae08c7c86953ee10efcf673927256c3bd168929a549c24ba6514589246bf25b21ae142ec22d5460959e60bdbf5e32d756f3eff8038376131eda2778c397abd293607c0d9036c985048b7acc3ea2ef0a323dea9e60811b84703e2379821a736a20abeac6dc793d26dd3539fabaf3c3e890fd86daa17a20d5d6caadb64d6dd091b74d6dc23f0abd10a3eb7577216dd64e570bc0dbc7989476de45b746f5b9f45caf90865e167f3357a8899fbe25905ea908de1125f915394c2f915f943a671452d862409e690e40c041b26d146e72b56f9ceac90ad921db243a30482429cf95b6476fc5)
(br 126
(pk 9 32 0x16536dc54154f2ba2cce3721f392c1bb3aacd8cbf11b87e752367f58045cc110f81f93ac44035f13c717f7d09360d69b0c041a2b842e670e301cbffcb6f93aa556a5f99367556db2743c0e81b762a9fb15341197759cd56974156f2895ca5b90976187fd533aa5a3fcd5f658ebd6175ba5cce8d32aad3aad309bc59f16196c1f5e32f2683f46677f2d9646725268e919d449d622f901b65e5b7c92afe5a2ce183715023085c22676180e5f5dc2bba5809d5e3775fcd569d07b0b56a5db6a4e69dcf4693637a3e153aebd5f14a50e807e40bf37ce59978193a9e8c47865709e8e4d85a5c2213926b62905475ff2da3404946f08a84eb97687cf9a3edb977b64de51b48a529f58640c6f089957e3707545f29d5b84ee57f56ec8479e022bd1b0cca37946ec17ff206412cbdebf07aace6d5213ad6c52229d5699d45)
(pk 9 35 0x23809a91f968286ba961c16182a1bcd8ac9acf5b16cde6cd58c90a60586a4b94feeb351bc15ff6f1346fc2ad078ad53ae7b5051f2056cff21cb7c84e6cb4599fc4737796d6f7d05fcde637616153bd211bf3d5333da97eb667fcaac6beda89b64d01910819491f99079491932ec05445bd978132f35258d514a8a27a899ffe671220944b6a499c86fe04f3c332f6b85166a46424d1feb6e54994e7b74fa0d193b67fbfc507f616c972bde9a26a375d99c87341f3a1aeaee29ab444824b07afd3ab7efabcad53a948ffd623faaacb444b5319fcc4b83be08f8847324a3cccbaf78c1777f3a67ff526c7dd62ac339dd90b524d8740da7e0a8d57dea655bab5f21b4944fe93e6e4bc6afb0df2b71afeaadc13a82b1f78bac9fb21457ca5525e237618f54bb38ac15c51fe43a425f8789a968608b5192c356adc2e43eeeecb5dabe03cc5d46a3c9ed954de23259f045d8451f219d5c971be4558a0f355257e6d1eb485561a184ea941a30d2affd4cfd90eb92ade60ad7a3e0af17583d49b78d7592fd1a62bbba1ce8d4d72537a3))))))))
(br 107
(br 155
(pk 9 32 0xdb8f3f82bfc7ae15fb040f85dee788f7d2ee4a5505311884e4a554daf3d6ba7ab8c35993895c9a970515da945ff08d44e2132588f3c15fc46eacc7aeb354df133f748bc71fe4c6d535afd16c11ce2fc403145c62378a511d5c46f52bd745be79933f1ce26106966f10547d1646f5b1c94fbfe67ee8679fc4fef7fcb83166dac747dd613ff37a432179c5348c148f629107896ec47790a2a3ff36fab1cfedf3ad086aad5da46db1bcc4faaf5d928d71cf235df3fbaf9427e8f3d81abcb6327f3ca4c47699f4140a62af45b32b806174b8eb34dfe926e38da6b4d5da3e552563f29bfd7e71b51964f5168e5bb394c9a8df0a8c1e8e78d8aba37d7e8d5d45b8c8f8ba7e1f5c6f394528a44e742ce9018aedfdd397088dbedb3cd09bf2e18cc5195c638b38dca079918fce7911a8a79b7c534099ac9a912ab50979c47b5168fb9b9497663d4b9e0aecdbea2fe147a522970dce2913248cd3100b09272d0945ff11a6bae286f5f8d6ab3a76976a25b7300c4751446952e5f)
(br 159
(br 106
(pk 8 25 0x63052befa5c7386125268f9bef47d0bc6ef6c257334b0bbfa4e2352168d3439e9dd08f7e4446e5a13a49372dadf02398d6e1f0ddcfa556d38c12709cc45e2df72572f8c20f72139c6da1207c580c7d2bb30531b0f485dcb2016f6124fe9d079184c712391508ff3435e9e5ff26ba5ca9e390c28fa7951096c42c492fe31ccd11c9ac2c86a7a4cae018afba2c898e5e8e4be0fdb03a9d3cbfcbe660a933fdd35bbdc14b20bf6a4d84e27bdb093d20f0bf229a38c032ca683d3d451433f6175)
(pk 9 31 0x611cf3754aa32778dec349aad9392d5e0a1d1b9fffd16e69d1b84d86c1499de95b273249e73558dd8613123d378e9ff4e82bd434cd07b3488d6846a77f28ccafff6ebd49e8decc6c45f2a69c674f8c7d139d215867f26b8e164ea11ca37a889849b8eff750440232937bc24e4f46fe96e9e4ebb630447862c460a716f79c5830bce3e957549dc88dd5939d677fb15e8cef2cb7d56c300dfa735736a8788c4c4664c8860f1dcbda7e1d0929582ab4fd5784f34234d1bb9fd354e271abcf2c73bc03a1185c91abc3bbabf4a2d49c270e9ceaf4e964264605ada7e8fde65a59a87fc1273b6216468834f182e4be73ddf1185d29f8aa35ee74e3ab4eaf500dbaa111bf6dd2e616f830c7c346f7f6d0ca8f7de2dd72c6c0b4c964e23ad15f3406a104b50fbca9e1851a4cc96ed7a8a56fb2ef6c5f0c3fe55efb911f32df69923d01a84c2daa2b949adbec30c7f98dda9bfba2f86561ff6d9879593b753f3f4a285c716dad57bdc60ffd5e791bdb42f49b6d5ae5be39f15bbbfa4d66360d12dce5c766554588d3d5e1d36a85068888a82bec2e654b9d5d6f196db7e7))
(br 163
(pk 8 26 0x8f26afc9e9af7d4158595c1fcb87ddff3b37598db091f5a9696ca2aa6eb353233fcf8e750559fec4f33639c7bfaeb29baa79d04c26f08ffa8742a8f2a83ccd839e67e39e345e12b5853c4726ae9b535c89e9ad9324e33882a4dcdee5c38e3f9cf79e4d4fa0aebe519b1c2afe221eb6a37b00c6f6eb1fc41ac663f78de985196dede3fe0e5ec8b6b99a9455d97c4b7dc726fb0b2cf8cb671a84faf675970bb0bfce623912f8e4295cf7ca5fbce9e25e4cf5ff141ed593709def79e3ac78ab2aa8b154527918f2c5e575bfccfdf051d6ef524b6374994557b7dcd5d2bbfd992e55b93e85d5ee53c82b1446a2aec2ae10566ff6f9ac72289d4e73efcada98abe2fd)
(br 171
(br 103
(pk 9 26 0x610795d8dd55f81a3f5b81b1adecc294666f199ed459a23f11aef8cca2e38919b3f2ec82db7b63ba8c26637b7dd316aee36d8c6b42d8e9ae4459b7d21f88f4397b7c479100ceac707f346a75f6d9105fc47f398aae93e7e2f62dd93c6ef6d979cfec1abba44aeb70e70a3b6a85c42ce77c8cc59f88dd4f78efa31a443a07a34fcaa27f6ee4faaf0bbc472ea42d8fba74c2f6f9d58a4a74c737675db1b88fe6c3099446e8e0f1f485fb3148f5dd3f197c591fce345e6fe2396518c0d8d823595caa1757bd9a9d43af1dd4d6c89cbb1fc246e3f8fc2672ccd99a333fa51051d223fa319e28e9cbd4532f6a9f89523ecebfe48905b212db74c470f79c8ce7ba50cd309ac26cc6574a26b66170e9d7fc136a646d8093caa1d12dba68d696b0de33fa36163820b191a8936750788369806e9b6535b635b336c8dcd8fd2208aefffe6db6bfd225900d2d78d864763ba774414d6a3ffa5453cf426dbd91d227f11f5)
(br 109
(pk 9 25 0xe4c29163663cd6b6f8c243f79c664677bde1ff48ddec6c9def6eaab494f2331fb66d8a6261deaa87c64e069adcf3357bc554c7c915a1adf5784c22f1c1736577098279f61f198bfcc17caa7bd87497339ec86cb4550340d3fa85df224f231c9557f945b4be5bb6f64ffaf26f8891f1f319b18ef7ec7cad616f95bd35307f6661965ff2e74b9789c9ad4d2354d54c6987dcddf8976672710eef3e94392a3c5697c4426e636ab2762883c43c7b198a62cbdf9435e6cffaa64b4ff67bef13fd2e37bdc65349e0470d785d6e4af512d699fbed93ffc55dd941573ccd34a2ad973097c9ea9986846df4b68484d537325c45e7f53198bba78d7e8ce9ff18c8ebcff2091f88e5fb1fab3a4e984bce20786aeeabf1b9274f77244a0ccf1795677fb3d444cf0f193a6927d09a6b5)
(pk 9 31 0x118f92b6464fd18c8f036373bd15ba6af1187b318644445f4fcfdab14c29e081e024831bba678d445f27905a8bfdb20a7e3709b69ca5a299fd8213b2707a1f79c466d86a33b72f84fe232fb43abc535fbafa49124467567528ac9c9f2e17568a3ef6d51b9e328a17bdec31b85c275f91e85d334513aec81e6ae906eee79357ec3535243f7c4e450f8cd0b8222fba8ff8e6ddf97fe71facc9a7ee1551fa6623b5570d45f911579fd2f3aa612462d55247787f7e78ecfb1de4b5caba0bf589686ba983423fcb87e514af31f24756610fad36c9184ef38749688e78825f25b5ea4afdecaea9d5f30cdfd9781f098ddcd22f646a98cda9c8c9fa2fff8222f92d2984ae4fe0f6d09234fc0d2b92fb7855dc516699efd550bfcc5501ee65c8d9792335cdecfd8f8eacff7034ff8e8e6e4ea515b65763399d4e5b753122f38be1a467f3f4919a2612b925f6c51f38f383c6ee67e74ab9d3ecbb469a12e7a696cce444641bf3a57e0f48bd918ca6ffd58aef64bbe558be0d6f84c6ea4bce577b1cc88651a6b5c5)))
(pk 9 28 0x4f01f651522ff08eecbf411168edd1907a5c2ff6da5d8933c048d851f910bfff8ac708fda447e1b604ca8e17b4537cd6556785c6f6e80662ffbd45dbe9546b1bd9f84cfad30c7d8eebe5007d8c9451bc1e1bf0c1ff8c6e13759caee684f6d7fa3016d904a2a68a222378071de3735f96598089bf8a35ed708412e3ca72e7bc65149e167a3ec731db77051184dd8fb906058d24c17140d6d7254920e8aeb4bfb2a6414bcbb38a4d031768f0c0548e59bcfda2995795d6e4fbc7bda8fbfc24cdeff1394c3ede28fa68afd2ef792f68bb6232f88edadb5b119b5efe572053dafeec2fed9ecc9fee497b9baccd2ef7ac88c65fe553331bdee6722397cdbeae518fad7e6e0ca92e7ca7334044c98d9ebf27a35fee109546be561bde594d01f48973953f1d42461bcaee3c5976fa0a92f8e3a67a1081f6ea492e67f2afce2a4b9213919f5d69587557ec14337d5711cfc5253dbe722bbbeccaa6b2845c4fd8fcdd47545a4f7a954cd8235888db7e13eed37951f26e199267812fcbe4bed9d4bb23a6a31911b6c24e41e50ed0a724d17958672aea7e32dd00d2fd38be7)))))
(br 103
(br 159
(br 101
(pk 9 23 0x1e43bca90bdd3a778f1cabcef63761293d3c7818914b3562b297b1b848149e38e70c559869fb99512d1b6c9e3585d9a4abca8a009e6bcfa464f0684cd5ee9d3d61d0803cbea13f0f1455f13f8a113e3c3afe804c9c7e57b1bcf77c1f5de3ed7a427b855d7b8ef0ef28c22ae0d96379e5deb0f874c6f78f034f58e9e3dc530abd42f73d466d136d2cd41af1bdd3521298c35f35bd4630759eff4872679628b5ec7751fcf12bc90c58277f4d10fd0e100fb31d3c2a2d3dcba05df7a83aa4f4ef0c9c34d2bef783d871dd53cba472324bafe47e7e639f64409a372bd811c9def40ac72914a2d8f848b1d02d0a3c020f3cd7cae0b885e0f710eeeec0c5d74b7ce7290e9aa3c9e4ffdded5d3d3bf147d00b93575255169e94393c5d1842948e5f49ec57ab1dfdef498cf7c394d35c26dac3950bcf24f237b9ef488c3c79327df3ef28f7e157fb2bd85d4cf3)
(pk 9 31 0x43e141e8b4e6cd1609e0b0caa374b04faa25da64a9ac142f9602baa02c3cbab1cce78217cb5581b1a4a14d8ce561ed09bc033ffacc266f39ea61f750e70a8a57dd65d0fec112d9e5b349369593cf4950237f8c021759f4d61a58ef79692a75db1827527a5677bad2fd85d3bc7f0a0f1c41cbc9e20b35da4127a52b2ae6882f3309851b0def649ec6902b0c0aff46c161601aa67b07cd1cbf85df788daf961fe5487d859cd0586f3990c77f8939e6db234d7a05f3f613da409ca61996fedf3ad3dd26a9a3ccc960cc50207e3863a593c14728185ddd260d079b0c4b7f395e561f110f33d332a3ddb18e20b0cb28b43e65baf9b47d562ef32ba07d82131c9b2af64f514f3b1561f27a685dc03175b6eb72829453258c7b209679b0b3d9d19806d1f30519b609e9de9d131d1d295af5d9ca6f318e49e012bc52c2c950a312c1e5067393fff639eeea5a624ae19205a9eff72a75c78957b09b6a58d62e83cc8261d7a0d06654f1bd413184faf95f304c87c8c2ec7036b4cea7a37bc61d9d0f5041d2e98d1f2106faf4e95ef5fd3aa6ca606be61d2bbc6f77acb6198c14964147c4101c506b1c6f91))
(br 197
(pk 0 0 0x0)
(br 171
(br 105
(pk 7 29 0x923bd5feafabc2ec5632590fcd9dbcd341e3a7512a53cfce374e80f6cf37aa30ef57b14a0dee6655110e632bfbba6abf8343fd7e782063bec82bf105ae6a0d2bea67bf79d38ac87c5f890babe47c939f9c6e9de98c13aecb14fe0f3bd3ac57e36d8e682a29c83eb159f391)
(br 101
(pk 7 23 0x32cf91c2c118d54c1f74f335ee10b15bc640caa8fbddb20d5fbf93a858f79131cfde715fb2514b3ec9fbe8cd84d64fd5d4a33df6d8e4a58ec2597bc1e62c8a687e9530ba4cb85a4bdb4bf066541a4bcd42afba4277b7f3dec826cf749e46bdb178506eee751fd99a9648e11d1c8bd922a2b6475db19f489e52d9489ceafcd194fc326bf5)
(pk 9 35 0xe937799e26b3a76c6e726da512a8a9d1d64429379ccd6cce696f9c330bde748b6c37a51913ab3ce48994b5b6a9aacba4ab1d77ecff36d0b48bd4fecf18f92f389bb29125749c9ddfce477a945e69d0e782059f979983f2444ce4d4d754dc97fba6bb3fb6cba67a45de730a0dfde7489ca74d4ccef6d99121d8ce66585fe9a91036af2459a76acf79fe2f47cda2ee5516431261727547c7d7fb34fc283337f020d9fcc13b2069666aaffa8722f141bd58eaf8a2993d2457e333c1a53d42df639cfd4655f288722b77b6d04953fba67579db5ef61919b7b26cbfc86af929d6682f79cd5869d67cfc59515220ff63a3a79b6d3a917b27954a155a7522fb85ba8f9de9aaf03e06d3f79ceaf10bb15bec731c3cc7cf1af823a573dcd637937210cbc635ceee47d38ac7dc8300e1ba618f0a7b7cffc71d28fffa519cd08246a28ca4275175e74ae788613682cca28bbeadb3d7ddf86f28a914799ba5ecfa35d77)))
(pk 9 35 0x6111fcd8185d53558dd9ec304d2a29a1b0416bba2135c326f36515827d507f4ca4de795e661516faedcaea83caa373bd56466b1879a7a5a2354fc635dcdbc6da243e7505f63ff69c85c9e7563a8a91af05278dce7abe3aefe28e5828b72a690d9b92eb3e886f3d78e5cafe2fccfaca2ab4f3fc7e47e38e9862bd459b7dc21754aa373f93c02d8dbcef1b14987efded3650b3f98283c6e557babe9aa54c3f1395352cba61c87e5945ac9cd4cdeedbcd44a2afcf723f09441f1657baaac53863df36cb0d56597d4883ff512ac93e9cabe7f930af328b4a32a7d1adeaab4fde49e2be557ed94893ca46e8bf1061cacd641bbbbd4e33aad73a9de4f28aaf9ff43ae781f84cce432f27bbf33fd522f1460670e193dca91245ff144672b24ef36900d8fbe1f4e4fe6493f33cdca4abc9ed2a6b07f9c0693cfa23617b72c6bebe311))))
(br 190
(pk 0 0 0x0)
(br 101
(pk 9 31 0x9135b69f43d3ee29d20a2ea5a884f2f19545bd4a71b39204c30f1fd6cc6f04e9f18ef1d7598d8d67f174f4a7fc1313cd6968083c1f0364206b515b70cb6137fd58956178e1994b68b297fd786bdf00b6a57958e2bb863eaba9161bde9327b041e128b63bff7cdaa4e58f86b2351425f28131d5e12f19aca8046b7a617f12d5dd5fd31e14fba5afe6b9971eab1df1f27879335e61916f83cd4d61ac4b94051631b93488fea48fa5ba5ca0f35016fe292be30df8b4966bc12bc126b7a4858261dab6013ffa87bce9a83d4ba4cee56f9fa6b92c055dd5fd645e39eeeeee50d148abd2e60b395f5ac52471c7ab3b1cf40f9bfcaad62cb433e0ff834b7d5a52c6d5d62b1d217f993270f3056c7fc25d3044bf727ab522c7338ba32c5f1e648b09bc62c89451ba2cc5029764e8b5ef60db62e949e5eaaf75)
(br 109
(br 188
(pk 3 4 0xa6bdbeab61)
(br 153
(pk 0 0 0x0)
(br 65
(pk 6 17 0x2379ffc8cd78f20928779af1f2a31b38c5947a33b206b1b1fdae4adf07c268684c6ebf7f138a45c43193bfa46bb2f577256c9952daf0fffed95792aae1d1f)
(br 171
(pk 7 27 0x35cdf30fbad8c02cdbb82ecadf115d7aec8fe30f9decbc77991958e1caf6daecbb0d6f99436ccb120cb40bd7f4a42f1b650f82f7e05d1ecf32984e7ffc3831ff7b9f55b87613fe36242cf25c3805dd91e9e6cc8abd5467bc6e98fff23d192f6e4f568c39eb7f51059caf84186a99f2133d94cf338b847d38a57a905da885ef91ec49533cba6335f9e1d7f56726789a3e9d)
(br 165
(pk 0 0 0x0)
(br 141
(pk 2 2 0x1cd2d61)
(br 175
(pk 7 21 0x3249e3282593e733865e0b5bbca90f48fa2e967a745df0bbad26590d4fc1e9a8c06ed616a4a746f6ff8c8f10ccfa52167fb86684678dd9ba7045fb1ca9b5ae33638723d42eee1332aabfabb)
(br 106
(pk 7 25 0x33c8d7f2519ed78d8163fb3f1b39b9c4b33df36d4cdaf2c28dca4b278d7652063f996dbc65920957220f12e7c78cd2127a3d54056de78b8fe0f138fe6637236ef487d79e3d2e950bb3c8f05d8f4b4a84e1709afd99cdc84aa4bee06813b37f7486911c88dcb20f27b758e1d1f)
(pk 9 28 0x528d5ddbe6fbeba43226914e85f9897e747c6ec237b6ccb5e749cc47f309d5a55749ff6e0994aa37b3c0f9452178d3a7343239aef29a591b84c622ebf46410465d3fed23e442e373bc9e6de95fa588dcc8625b5c24818c43d3a73912ab9265af3fe21735dba6cb0792d56376da4d2f2aad5b93c2e03d0fb18fea59edf2544cc2f532b7e42bf3211a4c1eb71959ca48f1e1300fa94be36733703674522ebf2af9cda5ff4919ff57b22bccedb0bb9b2c83d1b95ef2ad98967f2885c5d28a63328fece1222b0f257ac4b9edf15f7aab4ce5909d19488dfc264b07b659ed1199a7afc36aefbfc13e2c3b46f0bb92d97bd37a439a766a4cb212eee336db1ff95e32a46e5e4ef3647254de7d19b5dbe0f13425fdcadb0b9f5bec59eab3229034534673eb3185340c2673293223792109be4f5a4e73a1bc3c63e914db97e2ee785fce33910b87)))))))))
(br 155
(pk 9 37 0x1bd2c5d52522bf0ac156abcd55633e663f130f49e9d64a9ac2ae1bccdd5ba32d0b952e170bace2315c6ff1253d61ff05de65155ba77dea243b285cea3fb3c51d38be715ce50fe7a1bd24f4aa5a6566674fc57ff61569d55e4ac78f15331631cbd26707b052d27b356b1c7ff13ab7ca9d7aac95ebee2f9d247cc6ff6583c15349e9d19f563c7996c705751e83ec9ce730690b2c14c3b4eace63f2ab5e23ddf0bb31a8bbe73ce208cad756a5c9ea179dba73b34a44cfea9474816b32347ceaa164ead0b93de725789bc4b51f4a672342e297e8fcfc46eb35d2d7491e1762ed617246f6d94c199e9d4caf3bc7eadf6292c7fb8636b8ca7e29b09bfd2671bebc5fcf11071ec579dd273b6542ad319d475df6e85cce9775753f2bb04dff157a56dc2ea347bb3ca6f14aa342b0bfc2e6528725a65df559bef4c0bf1b1c0f7f91a74f5e33547deef385d9e756f9bc37d78bea4653c58a4b050bb3c94cacd42753ce533ad4b1d845f5503dbee56095d5e8d31adde7508a617479e2ea9b)
(pk 6 29 0x65bfdfcaf7a465d2565d8dab42e521770cc11a4528207768816298245a98fe63ffab1c7be0bff7c8fabfa41d9098a6ddf74b1c506f54851bca1fbcd8db6756126ccaab))))))))))
(br 133
(br 143
(br 160
(br 182
(pk 5 17 0xdaa4d61549afd3ec72a6867c83bc46ec2ff35cc5ef73)
(br 151
(pk 7 29 0x4ac20af181df24569f754043bc0eca92f3bfa73bddea0cce22afecd090243f1554def074f99ccab4de7133def8e36ca6db9ae3d3654a2d2e6f61c0726ecb2d2e17aecd76f9456fcc09bd04d2d2f0490c26feb0b12ddbdee16a93944d73357de7613392cc2f980fea974d930569c7a0733b5269e8de7625c4e2bffa7ce338b65266779)
(pk 9 37 0x2582a29c333a5c95ef730b55c96d1387497b1c8637897d3bd0aacccef78dea4e3592f0423db4cd712dc64dae85e02fea9392d97bd1e82d2bae31ee4e53c68c63c629e7fa06f780bdebde1ac0d9c0dbb2fd4fba1304f69a7d530c59f990c9aad71b52def09aa6436491bd766b9c716246d25b372585baa456fe92bdef1aa653dd9c940c86206e643023353df874146f38d699ae3f04c6ee26a02855e21375c7eeb4fbdeaf3173f69326bacc67a1d1bdf2df28855b58e1def965ea9893361cc3df874c6228def737d8f3e61cbf35b159033125ee257da604e6b7b7a09eb75ca2a4b76aa14bf9c23fd44bcc7037bbaef53ef9198ab1cbff107fa2abe4f253d669c6717bd26da37838671acc42739d5f6fb680630ff87edadf9aa179d8e378556e33f89441fc593de9eb2671bc8f2516160abb6494fa3ce271b75429a02971e7ce76d9)))
(br 104
(pk 9 30 0x5b4b93ea51e3594382af75cbf662ecd5483dc4a71e74b7f8726ad27199bb994ef47f65ca4c714353153b0e1c76915482b42c575c1f5d1ce6d67fe5f98bfca7d92879c51eea8090336fb4b810b0335192584c5b5bbf5b455374c8619e63f0c4a2a9ab55f5093c94d41f341379c1ea9989f69c86377329fd9fa5b62e18a55a4f4b8b6fd3139ccfdedd00bc3cb569dd601c583f1bca69502c866b81fecf516dd7322b724e32939dfdb594816c5293309c8fb17f4c975cd73fbb5ccda3f216a2d864df792ed4e66edd9317fe73cfb586e632b5a2d26f2292a460a96296d26c4d7078a69c7b876389ec59ae601325ba934fb9ba6bb23c3d1cc3a9cb79a4bc92538bbdaa4d7713ce4f7926aa9c8e64c3a9da9f25b14881e1dd7bf219ae2962e67919719863cb13704f6b30e40c61dcd80b75768418692a9628a5693adebaee7ec3161a9dfd52778ca7510d213014fb30df6b7cff8a4da4b4e7b8b1f890b664ef01239ae6abf5096ba7064332e1f96db6424fa92d6f396ebeecda6d5b5ac3fc107fd73d16e6b4f80bc8a3cca1370a487e77f5969a79c3dcd6b35decf70e53be7fc5ad6d6e150cffb33b)
(br 181
(pk 9 26 0x2d64a53d7258cad6123cfd70af693314b4b78a7be64aaa9c87eff1ecdf5e609e71df50cec59814fee0e586e9298dcf152e1aa9e79ed666da1f9c99ceaebbfd5f3e3f46f3ffc764954fb2746a9de2e68f3f49e671bbce678e4599e18666a4c1e42162b737f6549514cd7f4f4cc2f78cc66a9169a937912b5e9f0b91f6c4992a7ac4487b5fb6da27255b65ff9c0848ef7ad632dae31c619b59d8f7fb036d63f36c32c5c97551e9f4d5f98e76e6c5720a64fd9998c2ef131d28ec25b7b263827d98c766d4af55fbfac533ff03ce4473b6a7f8263f04cd369abd817c732755265fea736bb626df798af6cebb9a7095f3edbd46af6a4f42e020ced6b0effcf6b58fdcc53b3421912fb3124ca2131d8eff649eca6cebd3abdfd370f2c84ce46ed96d87e76ee102d7e15c3643a3cead38c8ec77a6c371a5fd3ddac62140daf1bc4217b06a43afc9ea7bbcb1516b38d5321bdeab49a92d7b2976d96b3b078675ffe02fb49b387949b13decf30cec41526e4f3df876d436704ef4fa681b7f4aafd62b25bae72db3703db4c5e733a71b77331d9e4779b83d7e06c0d7be6b58df964fbaf8a6b)
(br 188
(br 69
(pk 8 26 0x2ac55bde2ac4ef30b98391c76f732370cd38907826baa6e6cc13580f9533badb44be74fb66ec570cd7f89d666c1f530415fa3bf69f5f6925e7ebfaf3965ef3cbdc0ea484d530c8797da5dee6c33ccce6bdacf6a7229ea35a9de2957bb28615715255ad82650799ca7ff07d1372599ac3107af03f980fb20acf89f621728b9b5df5887ca207dac457abce9f75a9fd869ee29efdb2a4946ec536b79c335e6f)
(pk 9 31 0x1ec7384ae9f0b8ec67e7238a81e15ba0aa51c617079e48e9f49bddad427e9ec26c464a27eaec95ccae73f679da881ac890c9d8f26e1da3a840ed8325a92959aaa6a7cf6b074f6a69c950f614f02ea4c65756bc584b27907914c201b47e0d4874952653ca876c57598b99e8dcaea1097b0c4ce543c9f3781e27254776e38e13cf269e9fab669e719a978b742e9f32abe0b851b93687ae24de278f4c96aba565a42496e060ae12385ca1ad63a79efc19c99935d75d115d7070cf06621d32b749417c27e8afe3fe1ed3dcd85fea7d47a66937b484d46e593c8ec0e0f358150cfb78ca99b06a11d81cfd1f835a96287eb989307ce5b254acf9ecfdf13cecc4ff501d8c4f370eb07093562a7bdbd27d8a35b0b25559e48fef5ac7b4e0922a85d77f87e72ce16b7b6128abe621d837a8a87e03a38ec7d667af9cf38f5f3a547b998a55f2a4c13ecfa3e630f7e7526279dc87e073593efd257acf527d8baceb83b386b313d4ab09bc343b75eaaf82d61139ed5f239f40e579514cd288240ece3bff369fa75b3bd8edd7289bd78a983d6b7f99cd3ff6848dca8378b4507d9))
(br 195
(pk 9 28 0xa480fc54ff127aeb38e55c93128b9fb1ac95c3abe31da3b02588c7adfa6d61fd40c848edd45495524736bdf39edd6fd1204caa523826ac6b289eed607b5c12654297317159e82668e9956542f31b0f8415f53d855d69a7a792d9d92bfd01552a1c05bd612290e914fefa8d62940c5396628b92ab4f9d3c11588317a2b2ae40d631f6470375ebf052fd2c643a5b3188ab58918b975d421fb38760f4d7349b53d81b34470f78ab584b28b33a569c1e9841f4ee9aac13fd15cc9f2afff9cf2a4a253b128ba7c635ee62a7cf5c93293d4bbaee66bbc43f7fabf6b12a38890c9db98a9eb15fb56b0e312545766eda703de38729d28f6d65acec3bafa5cc3ad7262580d954d7bd6f4e53bfcaae9f8a929f1db9379fa67c718e54c56695e3f75dcd92969568ec0fb58b59df89cd9c3f6bcce647eed7f4ebc39fd13b25f88e76c3965e2c57bd3e6b8cb0b2cf7d382ac2651bdf22295d4e2b82bac3b8a79e7c556292b0dbbae171ac75e2cb9d43ce43fdb)
(pk 9 38 0x3bdab15aa64b0356cebffb9b4b98d3a924374fc657bd73099ee0ae77e03c576c63ffe1c0f9f0f58f581a6f2af51d9b478ccb114efea4d7fe35b5581e9eeba92e63b218dc26516d98ef77a0fc8aeb2544575d4f8766609ac0ad39ea50c8dd5fb24fbaed7065f2c2c1a1d0bba61349bfcebd5b1598b9b0ee6c37ecb2e553e4a3b4bbd7d8e49ef5070237aeaf219dee984dee75ca64de6cb251529d2d26036be4f337cbae73a4d2a538203a6928672f67c66b8a77b498ed5ab79a9593cc904f36cb2a994f1fc96d3e4a6f054be3b0e7a228d76b0544f09525ec0edb9523a20d425a53e22a5671325d70bb06dd4baddea7184e3594f9c317596c15ee22bae9f35ce464a284d6b12a165875261fb64d57ef6a703b383d03cd63754cef2daade542cb114c9623b79cd75ac3f19355fa9dedfac5))))))
(br 119
(br 104
(br 159
(pk 7 17 0xad468f9b0e9366735229bf3053ee4c10b7820f6d53ed38539ee98cb598ebcc107a2d6b5fd0a7f9b74c956ad6f6379e9955e631cdfcb80ddd48961cf2cb56a4d3e9757d5c667d19d3b0e72ae9952e7311ff02844fd4bbd99c887a4783f69774ecc95d08de1119cf8a605777285955e6ea16bdef6aee37a90cd3d5e06a915e5)
(br 141
(pk 7 21 0x1fad81f4a5729c284d7e29ad61148748b95fef1294f87c889d53eff4ba4d7e6bc8731bd9292f991af6d6bf334a59c9cc775f78ce54719b1e9b887fd39d3994142507dae5b9cbe86ee7260fce476575b1ea08aef95dadc6e93618ed3e5ba3105afb472b5a9d5dda1c82132ba3d3ee5f3b30cd1e7546fe96b4b6d2d95c045bf3bdbc53e6305af)
(br 153
(pk 6 15 0x637a8d5f628974f9f46b9b0276b6590d5faf6d1776fd739c040bb721a36294903c38b772717fab4a55e1f98d3fcc4fe2f88c74e2311)
(br 165
(pk 8 28 0x461e5a4b740c5b9ddac4fad4592eea5b91cfbfd5316c7e484c1b75fb0f1a01f6b3b206bf7796b3fd2f82a4c39af1e79df3d71ae5b278a96b23d1d78d729dd779d6c095e1db0e95e85b618fc8f22e512f33d416be4596e8cae9f3d75d5f3e948772e0105a4bf339dcb8a2962f8823b7cf7894be52ea7304c3a30fd5378850aaacf446e75e2df15261f85eaeb74f56b7fb9a3fae1a4ba7d1ecb41)
(br 156
(pk 7 27 0xec4ef56d9845561304ebdd74ad5dd18ccdcdb3e333aa7d2b6301619a9cb4e61d1c278551b3d5e6b34f55ac81d0873b1518512b911c17e40abb4faace404d4f5ca1532fb5abba939587cb4b825467554cfa8b7254f8719a7d495dd7559ab0c5309cf4e479e516c0df96b41)
(pk 9 44 0x7675edf0e3a67f4ecf49e8fc3810baac0c276d178c1e325d5edda3d355f78dd7577c3b92958f4cc1b0059b81f26e0baa9f7cf30fcb77c93c76268c75ed66f118a88f0cf56d4d0af298740cda5ad1b04a2f7abc3f61be42a1a39c0a4c46b74587e473d79b1bc2f912b59e22330aa1611835988deb0c056c37b965c4dc5cb03f2357d53238dd5af5a8797aff23bf559c86539d98ceddcd2b67bc4c64f23b14a4e5859c6c14fbe50415fd4b640c7a766a0fc3ba69a4dbf4bb0dcdaad2213a4c3f01088dce5ae6285054cce426ad2b5ca6d0ff53e8cebe3365e9e0a83d1f09569ce4f7cb2fe625eb95a22299cae6c3a1675f04f519f2aece5718ce3c478714ebb882c10a8df96788515c15a87cf5c14a4949f35bae642f14299ac16ba5c01bf525b05cd97b473a8424abbb43cd08a5d766a6bbae3782b77fd6ba707fba6eb84f693d1eaeeb5e1d8650ec193799cca69f4647498087e110790b3d41fca1be5c4a574ba7cdd565ada866f5044bbf0e38755808dd3ed73943))))))
(br 114
(br 103
(pk 8 24 0x14b0c7653a37287eff12dfca706c8e431fccf688eda526e3f8396e4ac3ec7b1d489a8dce7c119b072c4b60d795eea0131237f496132daac6376233b2ee9d4209fb285d4c245819119e5be6d62d61f8edeafde403d3886f5ece741047ed294501ffb01464b47c1e1331be521f9b6d7e1d3520adf3c5ac052d6d8dcecaff6620f4598c9b4e637ca9fb2ce72babfe71ced675316db952d6783c6e9f98ce757caaf911)
(br 102
(pk 7 30 0x1fc0eff851f2398c1d657a06d2e0a9596c317f4633c129e2c678729fd9ed4e94e63bb59861d552bc1d679657b9ca761cbea10f6fd5e298be25c3874a2b0cfee56d1d87e0f33cf2d63d66071bbdb0c5f4698a9c1f18a7e37539f41d2f9ce227f4e75ebf03ea139dfa4685f1d2c96c8cb5a53f59eaf520ec1e94056b2b99eaaa9a56da62a75751a7e82b31abeafdd)
(pk 9 45 0x3e40714f9c3f07e5f3dc79aedaf7cc3f324fe795592dfd21954d7487736c1328ec49aad2b697c0586133539b38ea61d4f9ce60f01bf19db6b70fc049ee6b616d6b0ffdd78da3f23ab2ccae484d6bf60a6aad79c1c07e1e4518b75b41cf3e6be7cc695efd5388d756653fb9cd89979f35ef73fadc9e67b3608ebe71d1281fadcb74a8d8dafcca61968c2d071576cdbf388bb70f7b3d8ed6c4bb46ea37507edb0a76edd1d9217579d433f2de5c670fd04c23b9ea73f4c51a613ab330be88ebe39cceaeeaf508edb4cc04eab70e98a36b5ee57a4536f4750976dccb61fa35f295a683d6e97757518746e4103e9c02fd317b99b182b0953c52fe373c954fd0cd1949641aa74691cb697b59d4465f39c4a39d82676bcf0be1e225704461d69b6b939e12f7b6b1da9cfd31a357cfa574b999032082b6874698875ee0fe5)))
(br 113
(pk 9 27 0x65e3b4eb72beb5eef95774fce5c27229ff2181c038eed68d397bb0e1d57e58635ec139254f94bc6c3b3828cfd730bae4f8f29c38dd9c6f9b5a351e2962555bab48675d9c0e0ac3a31feebbd792bf688bf164e6703e6a96aecbbf70775e6b2b4795f3e90b04fa61a5293c55415fa789fea466c6f03eb73e813d4a5734898bfcd4e703bc6d62a0ad389f1e57d695e15550575c60f283bb59e895fbecc43b7d14f5d6e0aad18f88dce54d1dab44aa5e34e3f769ef2a838a5e2cedba11776b2d6c4fd9f0357040eaf23558deda0b9604f160bc6aee790fc2eb7390391a5a7e99c152bdf55dccebf20b0ea73f7092bdc15d766143359798813f5eeeb8a4fd664312ed7c888bb2ecc53c15d7529583ce52d3d954cebdf2f19e58765f9c6203896c597cc763df1538c768f1637ee51b90dece525052194fb7640562e42939152194504672920a7ecb27a7cc70e46a9d8295b9476af4f8294b642a6cad6cb3390d2b03a501dc83a8225551070ffe7b33bafe77f)
(br 117
(pk 8 30 0xf75adeef48c3a02551ebe8dc823fd3a5d6ead3fd5cc9d8c6dc5ab5ee9ecc1da113fe4738519865661dff56adc14afd7065ffdad9cf85c2366ea3d02ba8a6526aa175c3a177bcf03b66a77a959dec35596ccf4b85d3e4db94ca7f03a9ed65757d965db5c3b554a8f79c53c7b2c8c2e884bf03e9d3c4f3701cf50457da5ae7ca7f614a7a7d967ff103fb5ba8cffc4f148b83df2e5f389f9e00f97e14795df2669f2d6a585b6bce752d96bcf1d72d28a85152bff18e15ba4426ad1dbaf5e5adfe5f)
(br 106
(br 153
(pk 7 18 0x1b63ddbf3608e476d4955320f318c8885e0bd883963a6598838cbc4bab1d00b19f3984477ee25c46d65afce65bdcc19f39c86117368c2a6e4761ef62a6e798c5f56e08bdb6a52365d38db3883c6e9136c5e93725203dca3076e48f694e0fd70d5183cc56f87)
(br 182
(pk 6 20 0x1efbfc3489d3413bdb6e51d94e0e3770d1e590de70c7981c76ea9def39f48647021375cb66a7a37)
(br 97
(pk 7 20 0x3bf3849260bffd16672324c497bc336a4413ae2fb645f8fb2dc83967b253cf28efd8f56d8202c30990d35cc22e6ccc24d5ae3d38c88e32ecb79bed97bfaa4e6dbd3fb2e4d79257e7177baa70e21a6b2f33736fe9351bce7a0e3d9cf34b71787bed2b0e5be59ec2b7623290af9c237bca5bcbdacc39ab0402b652f385)
(pk 9 35 0x2546f71f70bce97053d8ea9c46c44d6db94cb8ade840e563d1d73523e8c42ff40a7efc8249f67f127cc48cf4e7615a412fe4a327dd709e8e93ba6e83bfd8d8ff62075acd55c3bf791be71ba9cff13c48bc9fc8934242f3ca4c15226a4b62b79c6e3ba4e730bd22bf05241b1592ca25b35cd46e3b7d11bd3054e183abb23805a5a0d610bd35e2755b99cf7d739988880fcb88deb91dc3e1a52e4b889f56c1d33977d708a5d2d884c1373ae3372b0548cfea79eb6afd28ef6d54d56bf73662bbcb03a57c1667f8b7ed9637077ce50c8b94867d06bf431733319bd15338ce66b6dd5bbae75e5691b5809e0b10a9d5b6f386aa44261a7579b0ee59b476aa6ab3db5dc3e7b29aec6ebf3562b258ce56430896cc14d92a43baf3e5083aebd394548b94c1b749bfa5db103ebf0d50772f1defd3053c62cc2811ed9c0ea74891cd762b2d9e9493f3b41))))
(br 84
(pk 0 0 0x0)
(br 102
(br 141
(pk 6 20 0x7372bdd7a565520bfa60d19f54e33cb32ebb8693c4c46ef6a1093b246814f68549420f8c18ddd0dcf50caf33659aa9dce1e81bf)
(pk 9 30 0x52c1e7a5a2d839a8dd5dc858529a73b7769ad3a34229fa5c46c44aaafe79725764d9d497bfac32a9ed81a32b85c3a0ed3a7e0232b14b96de9831ed351a91c41d56dd7bc0a11a73eabb90b4fd2e65e117a958058954af421f4ae654ac769f23092fe55636dd00b7b25af83aa76169f0d2d92b81696dfd23aac8607314125d4ecf61d2b2a822f53f236e95cbe1fcfac407f6372d9058705fde03e7934cf12972cbfa5b2397e0e7246f4bb61e5660c8cc4be3ddd1180a9c0d8482845109694695c491fd87556701a5f8c55c67657aa11db64a76301397f2daad3e20e78f7d94e5f05f130660d98cff62f874c6a73330781828cd8abe8c61c3178492b8fe2ff89fd31f78d71ae62cc0f8becf4870261d571a553bf2ca765b158357eaf92c867a00d39c9360f3bcccf58ac963362b218ddfdae3fa164d8d5771ea096cd446c53f2a8a8dd39fbc76335717ded7806f64861307b924bdfd3532ebe0ff8357fb61292a92f4ad81a305598e74bf339f293455678f68454b6672326bfabc1c07577111f452799360f7f4b2e52d839eb129cbf6b))
(pk 9 28 0x12ee7b1cf66d67aa7bb4f6d089fde71ea59ce5e5b2ecfe43669736d25f713c7dc34132f8f866c3ac16d54d068692081b6d13dfdba26d348db510db85c178fb103afa622480bba5a1330926210e3153aba4101626989ebfbd85ebb87affd707bad51774f84d351f978e7b24b79ce4265b35db5b4adcd57ee490d16552090bcf19bce06907942e4a461167b187af76b5bb6ce426da37216432dbdd82635e39bdba65562b259df826a7a08f059b11960e75c0aedec867b6b11a25b59a8a64de086934b5b1335b32f19b17baf03f7f1ce5a08a435cb67a96baa8d16f921a531e78c6552dabe165f53d6b679288e116f762372cd59b02d468b79ac3af9892d4f16eba72935185e62f73ea355d659b69e66c82733f0b5d7e19e47d02bb1d733ebcf523ec910732fda7bf3b0b0bd7e75e9dee944b6253b92bcdc4acc66826788ba8016ae29d8d3e9ea1154c622729f8cce72c8bafabdedd7f1))))))))
(br 151
(br 95
(br 152
(pk 8 37 0x9a46cf5202e6c15baf957a5a6557d56410b8e68e765b1f5f376620f0fefacfc733994887d969955f59b525c92db94ea0e292da5a6533db852640f5a3388f9bf49101d9cfd32aec1eef01cc7c43eaa66264ca8f9ae4162b0556a5d82da27cada3c94cfec3c5fc04dbb9955f5cf10b929555ef967ffb0e25089bb8e157880ffec3904170f1ee6dd9fe7601d9d5ec70a992c3905763b07a7832c1f6130fccdcc824b0961d86a4c70103f29feb775cf786c383d198e0ae364b59c96ff9ddceccbf1255b8531ec1eb84667dbf85655b3d85baa436d1487736f71acbb0f2087615a440487cbb7798ecf6169fb2c14c5cda420e0103e099ec1f6ebb0e6f07ec8ab4827f6775cd71bc2a7579)
(br 155
(pk 6 19 0x2549ab65b12265b0f23ccb3bae897de2cf3607b17cfec0f40c5b12a3338d69609bcb95220bda8d4b7ee093c5499d04f6dfc71abf8cc2e935d8ebecf2974373)
(br 158
(pk 8 29 0x219acff4d07dee8ca692ec86f74704cffc2d1ff439cf3cff1de388e55d71986b4b37847d30975cffba5419c9f7f798311f4eac46231f8ded4caa6230f0f265343f7bc86196af75255e7f4b8f3fe67e29be8cdfad4bcad2933f744307ef82b7e9fe3786f529a81983234d3ca56c525e1bc2bbe19dd54dd30cfbc4615f737fce7bd033bdc60a92c1eaf02337b9ce3c2ec5078de82096a42f6066564dd911358582b01327923ebdee35792f568d6eb82b15490703cf3e39c601abc0f1252a4a696452c92551865f44de60f91304ccde017b83b1)
(br 164
(pk 7 17 0x1eedd613a989fccfc575dec625f1d56c0a72be26f02e38ce7f17d9e5b0bf8ac6d1ec2c7111c4d43f739711c3f3b31d6e668b583679e4fef161238ec78ca8fc54337e896866240cef00c2f20bd96c6f0df2e2315df)
(br 162
(pk 6 23 0x3fd34af8fecec3ee6b2517dd767985d70ac67110bab4fac7255d4ad0d68ecd84b833a844ce9599bc5ef31ff3dc8cc39ec7338be62b631a4926cf4d430fb457bd81b27710f8bcc6f05)
(br 153
(pk 5 17 0x25b9a922ec4d19d9e5fe37927561bd8a677fa55e7658124da90dec81904b25b31)
(br 159
(pk 5 16 0x1766b9535cb68c24b2411f4c8089533960bc3c338e4d977f86b67)
(br 191
(pk 7 28 0x3afd32884e4bc1e29470cfb3bcf1adbfcf38dec9045ed7604528223f33b4b88f2a3ae646f254a8084c8183c244b648fc1575422ff01837bd990575d2e09c996c5e4bfbc1223f6799a2d9e72da36a672c976eba5d8e112ca6a18088a8de05aea9d919640852a6721e1825e59736651b5cfd)
(pk 9 34 0xf391f60a565a597e73ac9a3dd732f14325b4d168acb23f24e3251bcaeecbcb69a0a4acb0acfd52b4cd70c8a44fd98fccec3b196a40cf3bc9e70f0edec94227eb17fcc7950678e1174c864bdfec375c8eaea5def32333784929fa0f352d8fcce304cad71cc86fa123ca3a54c9bf9ec238dd414434a0cf39a14f31139910a9f739f5ce98fde621dbb7479cbc524c67ce259beaf33fe6f87811e6672979c9526ff09dfc2bba97d30b4fe7561606c94a90c2e65355e19cf4fcafff3987a4d1f2539e5b045464b9bce9575f0cbb37875f9b85a64b10e86176283d354e68e38ddb0c1496379aeb61cc55cda6a4c8e5b57cf2675682baeff088de65e70ac5d996196eb60f35cc0d0da8656983fda32c87f8150ad49dbde4307991bd2e6a16d2d53f39aef6e6cce82023267d6d154de33896fecfd7325eb4cecfeff16d05ef0fc819e41e379ae953396486ef)))))))))
(br 83
(br 113
(pk 9 34 0x1fcf406cfeff6e34be48e03776969d3bed274ffa0a8d5323ce084f3308b81525658292dfcc936f93bd76eaa924564b78d42719a6491f0d5330fbcbb1dd59ea1e7309c9926041a25422afb1ce754ccb04044735a1c8acca07d1a0a0d33838338605738342f3d5b8f6ed56795b2c8f5469a2f92df1cb7f19107d5a7fca585e28b64e9533fb08b0a997f0549b071ec8aac53ecf7f23d798f00f88bfcb67bf17e85b522df5c229fabe42cfa0ae39e9fa38d09cfe706a9ce5af10a84a3ea4900c9b7b420d34588e2917308c22124563b29327925e61718a8ce925d84977cd994b2e9a682957fa190229f39fa730709b15736226eb40d5616ea4395c54349862c22618d2a8aea52b7c82b4924a0affa5a65687c73e4a41fe514803edd715332211111fc5ba3fa556a92a1e60ac9e2fd092541c670bbc89ec649afe910399a339d6988ce4afa2b7c4aaafa448c1e6388c582bf23dca84e9a7e9885c9ead088d63b2350c84135d81c071531e514b746b39de3fe19dfa0f79d90b6765da840f5b3df6e787)
(br 159
(pk 6 20 0x1d535bdc7d7ae15bbddb257524bd46bea93d6e522a08f89eeea7b857f81ac44aab761b658ee49d4b696ab969ca7335854ea65df25a0c88f3664b6ec9b7b)
(br 109
(pk 9 28 0x1c948bddb266934b5e317dd703f091decf5dcda5d848eafbdbce65be19caa17568ef641c5f3c846264433ef3652204075d8c84b30ec3ce6c8eff61f519e08711b286a9cf220a9911a1bde1725ef4790651cf2917aa6a30fd530799a44e3ffbc53e73f5be021205e8e33f1aa6f79d98327a5e196500ec9b20fca260440e2acf11f652e3fb22fd558af8983e6cfb32bde6c879c65ba5e0fcbe93778f1f707efba34ba4dc955e78f7aa14bf88d2f2816e71fc25efe8d571e7265a56bc998ff16a5c6eb264d86df3265e0747ccf47d1c1f1fcd9cf910e7e48a7dd2e74d226592acec6ebfeca4c52fd0910b41fb71e961f03e1fbc6647ecd20614a34b11c9966ecb70ec5cbe3dca6ea8b55e3332870a7c3e117faac3481f488af33d90cbb7aa103c5cf6764b798f52f6cbdf87)
(br 100
(pk 6 17 0x18e0f34f995046457612f070a2aeb9969471489fd76123b2993246dcfd257d8beab6799d87)
(br 155
(pk 6 19 0x5b94a2c532ea14fd2d11d685c25a57511c78f7dc46ca5be139a441a59bdeceebbff3d1ad9)
(br 158
(pk 8 27 0x1eef91d98263f04d0b5cdbaa09bc9641f91d583ff7a44247332522233f38a824288e339e1db28cc9e1fbaa8d74de72c85caac2ab968276461461fa5d5a19527e82be72c9e5b265f709776f5057ba5c4f17141895e7e32ec4e8d1d9faf39cd8fbe63ec878c24338948a0c87c345562a4708a921fbde12f1994fd7781e25f8e1fb64b4ab5fe6508b0a5bd754c47facac4d7a4d9fc764b54def78d567ea446409b2287e6392d9154595dd7023252f3dee731dc6010a0ab08893c2ead07)
(pk 9 33 0xcbc3b324f6e96c5b0afa85d5a67055482bf20f3a92eafef9fa931842a677555f3e96df2cb0b81e3efa99e6ad2dcecf5055f212968b72bcdd41eac93fe7f338b2ccd4994732199609941be30fd25cfdf33d65182a149145fa9c642d3f3a9282b43a69cec26f9d706736719d1cb28d1a4891d08954a5c48e0fdcf50f112442f055ba53be7f1933e192e052be7e844b7eb224bc252b07a4dde399e4868eac1fb7c11465f04622ccf4cbd1fce32cec2e40c1aa4ea987e0ff63db0c053f469900d9ec10b85e57092196c764f3e99abe62b6799bfbdc1496912508ec876d91e826fd2cb64c0d1aab78ce72c981a1a6faa354c5f04b640a5629f7fe22cc1a3a7e7d679fc24b0de74a8ab439691f62d3dc4e0aa339ce6f51fd19978619a11cef79a0a8dc263ee98516ae4f0c8b9435a09bdaa61f8cb4381f639d5ee8d08167a554ac14ccfece4d04fea67230b82a56c34b7fc23f1c549edd3b0719e60ebe172371dbe2a8f1d523ba7352ff05440b399d99c154a650882a141196a57d7)))))))
(br 103
(br 113
(br 160
(pk 7 28 0x963f4122bc725244de4bcd47a24e250a330bd6dd26719ca81a9c76d97cb2c14737291e4d92c24bd58dbd89a5162bbe4fbca3f7bf1d8626a78ae17bde3cf2cae1399cc7ea2737aa314535ecf2e26c92d4ef7919e8913cecc9344e6cb108c3f63be798ec1cc7f116ecc671e0d3d70525137826cfb304452662a4327ae6f90fc8d2ab0477e331367dbc7fde7)
(pk 9 29 0x7d664a9ec13d57df2c2278cf30fdfe0f199e87e0f31539ce5772aad217f84a7a9f85cc1faddba4bf2297f9cec21ff8dd8cdea90a3c22dd50abe0f7c9e5cbe739be41dd73d415e338d2617aec7a641aac495ede7091d91e1d8284a792a91482c42f101def2c7a9db9a88651e17d90e3f785e3b39cae01688424a7fc3d6099a961314d813c7e30b93c9b7c92c2678d352af7b3288cd05865b5b992c8909928848270c3276f547c969c4d81d86b0f905212887ec1b8a4cbb3c677b20692171e5702dda3eaee5b26c26f52792fb392abcb177cbcd8bbe5294a96ce50ff39b23b337780374f76c457765f2b65e45215793ca5b75c95e882324d3b4981065b0a60e4b011981c4c3b5101c1fb2335dd386a8a2b75df5cd4e563cf1cc7728f6698bdbc476c32391))
(br 101
(pk 8 29 0x3bb96d8af13a9eb22e5610d7669120de805d771e84399251d264622ebbe3f32319a935069eb9b31d438d98ff23547629d7dce6b60a12fe52379148cdfceac549be55f23e19931c194f47a3e7384e728fc33169acc6614a523be2394e08a058860bca7a64d9c32aa1627cfce56fb0cfe1233465562397dd1ec2f9052a9296c8d22252ae09af9e0fc977f9616093c6b3307efa639f4b6afa16339aa734593fc4aa4a9f9884e0a6127f16937f07f861ebaa3628380f82993629d42f3b667f207e70280ecfe579c32a407ae985ae336205a139a504a0e3f2979d22b6552691ceab14fc94649b4896de81)
(pk 9 24 0xb6b450837bd8ac7e0a64c747fcaadcc3bf0ca2ab2375dcdae19068291ca217810ca3d3c19c33bdd7012df54f9190abf1e3f368b5a8b63226327c77b93d9776136cb09c31df76ab017362144380e08a1031e50ba83fd141350e60ff806ed97ec31c1fe13332f983ff661f98f05315dd9919ffbc4ef7f035760f197f48290e62cb08d1e13a45f58ecb3bc95988d661f9a84b2dfd55b9b3bc979433cc8f2501625ebef88fc17cb99983e06b7361998f1d84d760ac1014d7b35c17eb87f487297a9371f8ac8fdf31299ec577c82964d77badcc2d3e80f57afa9392aeb8e61aed3c4fc53d99bde3c4a8fdd51f4cbd96cc2d3507293985a1c4b6590f7fe3bde07093562619d49a4327beb91ff20a63b316d3e34cb46b15bfc121ffc9031bc1582664d8c7337677bf872e3be415766427320d03020c1e641a0add61f0c87ea3bf21)))
(br 99
(br 113
(pk 8 22 0x3940eab2a83cf476e6b729788660e0ee9c2603ec83c66d2b0a6dfdb09914adc2adc6f4aa695c266425ef6178d27565df33d256440f488ed5fc3866950081e6a4587378455f2a9ef2e38f58779076cc6b49b0c37a9f3918e533379c973a7488ec95ba577291da4485b2f5d9549415868c672a82ff837e140c37fb7881c4abd86928b05481fa699608494b38a153fe9092955e26e83a44f2c3ec8ce46126a3b00caeb70bd761fc9877e77f)
(pk 9 38 0x6f9bebb254a79290aed86a1605810a68ec1eaf9bdcc2270b402dd56eaedcc2e670216129242e66b4647334e3364a1ade965e73aa0e08b981cbe6fbcba61ae447f29c5f2b4ea520f3b1173130caa700b6e99caac2526d24721a3069030796586177bd2237cdfede71a9aeac7311d39ae2f85ef39ebc77cae474a805ecf7e9cf40ffe910b99d84a5eeb61942ec9d4278caabe0adf338469d2b2a94b0adc267973c70097d74d5a8c3f54d84e611359979c81bdc1e592b85c0ec7e53ce2fc98026cb4ef70ca6b7b7899caebb5295be56e8f320763bf92aacf3b21763b2fd3adc867acbdef49a44f7e6e5290bc473417141ac22678f2db140b3c67ad824f47b3485a3c359a852dc3cc0c270d6e9654ec2d18a46bf726b5de2ff37d9e6f04b7cc19d9439e83c53f66f9ee3877b387))
(br 91
(pk 9 33 0x3d70e1704cd6c3f38c8324746296bb1dca779fd875d92890a3b73b2087f3ddf4fd6d165e09b5c119a4747c1e7be1940bd152a4acb465911f7e92a54b326bb5bf30139c8847bd73cfd6d1194625a3c7fe62223c512f3d9794b14267507994b2912db6885c1a7e8ca3b70b612e6c94d50bdef54c32a1d2e0cadbcaec82c5e49fee7863fc687279888761dddd19958a5722b6d14b85ea9bde97809ef8e77bd023e1d1bdfe99e737f25729e4047b993b3bc1ecb48b0fb211867f7f557d1ec2c53a88bfd9782936023feca358e6c9db95960e6fb9aa6da27780617a5cb29a024704f0999328ff87b203ff534476c395dbb628a6ddbe6b47c94b633e3d38a49481f6d154cf482fe8092f92727a61739ecbc4ea73ff0cc85569a24da9c0372b1576c4639d4738a23b0907be597fc9ac48d87a70cb329b7635b0e02c3f8671cef61e9c0dba612a4954eaa432517f526914b81c760f8aec3a7853e2ff7af39e42ecf01479bc0a47cd62784d8ec3553cd60f95cc6fd4955f19e347f968f56c7ff92bb80b6130b9d761722fc453b125dc3688899310bd755a91188382a54cfb38e3ebd5e2c73103aecafa1c6cc59bc650cf8edc1d88f9c35e1c2b)
(pk 7 19 0x182c52abc5228d3ab95ea02527b9ac46fe23cf22dea0ad2a52bb239329edcc108ec85ba706b1c3f21a3dcdbc4a56e35b9522bbdf31c35a877c95234f0382b305485ba74b72a3d9e19f73787623048798a1bec979a2ad9768182643fe9bf8e097f0fe6b62b50d6f71a1bfdcf625df292bb09367d469d5eec7f50d7fe7b0adb387))))))
(br 155
(br 95
(pk 9 25 0x394ce4df6f718a37837668f60c1fbf978261ad5feccf2c8636e28539a79b42b4fcdadfeb025d3e6372dd8aeaaf89bcd3c2e7bc7bd8a6c40ab4cc5351e757596c9650e649e4fece8cdf0873ac6b554fdb4e33546290a29eb3114d7b2c0a52fe9716ea5bef66a3b75e684aa44bba07f941747bae756294b38532947a0602dbb2d8afc86373525b45dd4fd2e6ef28294bbe0f8478a2e29f737fae1a37443b7521202ad14640ce21713fadd725ebc2733ad8cbdf3aabaeb8eb837b9e4df35bac632e178b6e2570b84e1e1ad1e07c2714cfeeb9030b999bc0d0afce315be38c579c94868cc1629b7cf96f1157fcb72ccfdee37b985e972f802c9a5799ed48a58cc261e6a432cbbb887fd89e95565b398dd7eeb1706bda9a97255686b4f7faacce0add77596486f23fbac27337b0bb5c3532d1a9f38e26ef9f14466d531e62bdc95226b8de67659fcb6ff78b997c4997dd6ea7fe3ca8f221f7366482a3d34f27f2cafc866ba36d8ec95b58e12f1d9)
(br 153
(pk 5 12 0x3c6e346d72a9a873e29e70b5788e3cf5e71bc5547)
(br 99
(pk 8 26 0x5592ef8f594ae173a9c6f111a3d48a70b666a61290a3d47ce7beff29c51ae242e2da2f1b9834268c6ebf3d6cdd8c3cdb32a0b89b9e8f1942e2954db2ac2c6fa106f9b3f26b7cc50bec47bd82a31bde2ff0b91cf67fcd352ab2f118503ebf0bf3d2a3796846f47fa11e41a939a5b3ab652ace39d6e46050d7880a6bb597bde3b206fe7ffb4fccf4e6d5d83caa06bc85e0a62f589774677f6c8d72a92ad36c91ca8ca6f5394c96b7f1ce539b95b20f0b84a45b69356ca8259c8dec2b06b463fa146d35aa837ddfb951ee792b1e1aded280a6bf133cf7adbf5e232dced9ef70bc6f1ac15a7e23eb37c3c536eabcaa9509ca147b3a9ccf170977dd4673942e398e5b53e7)
(br 87
(pk 8 28 0xdf12bf034bf03e90f9def6c96d1a66a9a50d6fa75b510fb1426d723dfec53195ccc2e8d6cc7c793dc9417f39ec1f788a6c57bd2617e7817cfff29da1b54d7be716c84e52ff0ba84cec433d93e70bbc5169756b09d4de3271c3586f23dfa71bd422bff9abc5fddf14d1ead0ba5caac2c74594ea5b2f7339d5ea63652dde27ff5a6c0f336cbfa171971c8d1e913531bae541bc7673a856e177bc1e6a9e158c5493451d9ab69ad3f19abb1cdb8462d714cabc429a87fc7d25b099c8e9c21afc4b3d0304d2bca0adb2fe1bca424ea29f57593de2c71ee3ca77c21f9c4ab6f13b4895f317f12ded9defaf)
(pk 9 30 0x358ef5294a9fd26e5578c903e4b549cf4ac2eaf46216cf6c8df1e7aaa82edf5ff586bf70dabb35949d496acff379569e1ae356ef12dfd48f977f5d6f73fc9121a3294bba637a549b6b92e8fc711935aee520637218d7123784de2f784eff53934ec82fe09efcf53abc5feaf3dc67bf7ff5b1d55e81bdae1a5942935c795c2eaf4b9eaaa75638ffe20bbdfae5dc462bf3f7caa8d7b99cae27b3e3c67956c8dea76385e3e25a9c9adaff57d967d292bb5cdf8fa5dd1a67a5e3def8a2afc42b1368f17ef47bbe6b056412db654e3f9bcffc755d4c55bc6553d20686a98dc259ae5a7553bfa67df8aa96ab96c4b2aa523e3e0ac6f60f9f972d95ee07c9b7aab4dfaf4b88b3eef99db7d647f8c1a2f1dda3e27b055b8dadd852a231ffad480f8d657cabc6126526ffde225e28da6b370342b3fdcde72cbdedb6299c25977e6366f19f64c2af173a9be7d78db51e134e7f896719548a921a5fd0ba3dcd2e6779dcaf56fe3b1)))))
(br 159
(br 103
(br 126
(br 89
(pk 8 30 0x19296e640d3561f042076d07a4ce4bbcb2bded22831ac88a739dde0f1c5b90a3c0f77896f20157888973e3dddd5816fce52bf8edb03a698307ad80de5bda4720c60982e71c0ea125ab666af020cc1f5b2ded7e79f18bbc12ec10bd863e0e9d6c535f93f06c0e3bd340e7d23499cafd2db4042506858d57e25e8cf4307fe969683b6848537954c15edfc489761ec75f9e4ff35b4fadbd90fe276107ba6c779c0ea99e9ae5b78c72f209ab6db6b6504e9a45b27538b149fff89784d95a2a999897e27f853643decaf6c9214f5bc3)
(pk 9 28 0x398fa20a7f9dd9eeaa578536a6cafb703e9d1e72bf29eec3d53392d9046e6bbde13e9bbb4b32eace6f27f4e4978194e9f456333df3ea73225bde4fb90784df808346b03478cc9e39b534640ff6e6c276d81f64e6c7729f585831cd3ffb141aebd76bff104abd760a52555b9ce7dd4258ebb1b96e9c8c1ef781c14f763b9aba4c738f7265bddd4c7f10ccf998f766e629996f7a7035d6fc3dfefeb0b09cf207094429f9f5d327baaf6ab5d99a7d159544f78b0d79ae03e6ece195e7d61b1b4f8e549aff1f08d63eb331c2bc5b6c5292a8886796f13a8cd36553d02b3a93f3add79bc6bc7364b15e25b196cb06844b330a33bf5395e22729cdcb341e12725fbd53e3811cedc9327eebd53d9e36f3e78889cd80c14638949a2d5f5092c0ee51ace4c3f15f9aeab7f482f782bbc02f460d7a7d6eb60160d5ca15523f14ce449f4840e0ad42f613c5dc07af5095d1e9a1990abb8cc44f672020dc714be982f625765da0f32bc9b3e57055f9b4845172225b0c2f791cd2c056e1109509aec325e0a796068c4b7b48b69f40309dfe375fa2cf27bb7d97f))
(br 152
(pk 6 25 0xa4c79ad158183d5fa9849b4a42372da3e66138b2138d6f617be98ec3da0f57e9cf180cf612e6ab541b0357c03f129dc4676e9104c99e42e53ed81dfe75)
(br 106
(pk 6 15 0x30db4048f0d324f205df00e5e6fa3d221a5d6cc6fb345606df9824fce6050b1110b6fc841727cf8a74ff71180bfc14221d07)
(br 101
(pk 8 22 0x18c6305f519869af9c81cc2e66fb37d4f849c4e79485a8833962d427af39cab0fbc9fcb60b8e3d1f5858eab393d4fc343a3d339a272f547d610394530b1a7d227225851ca96ab5382a84b78e08408e48dd4aa01f87aa63cf9be9e4d17f3aa14ea516bc57b9f11ab1d9798c64c19a2db2d8c1f8faacd23fb34f9555ea4395ccc96d83e32a829fcf5e709ce68b74ca2bdebf3949955b613abde73d52463cbafb81d63985c8282b6a1ad36f774c72a29fc47d53dd10d783caf9f8e67c7570c88df72930382bab7e0555c3)
(pk 9 29 0x3516403e319e63754dee2c8bc2eb72d977b60ba3d19e877dd878e7e32d9e9a9c42705056febdc8d56244619e590982e69fa6a42c2c77bc1e320714fb9ee189a27f123c5b1d1931ef87a96e0c1add6f4e68c1e378ddb6ec349d61a0edf864d3a6b951f010d20774cfe72515d6bb4a6ceb8f399ea3e3c6a55e070bbe9cbd6f1639c8560bbbacfe75f29931c26edde750d5485fe0427974cfe20f303ded272bb483a8c41ab2ec08a0c651e0aec3e036e61a472e3a6cf1c7934e5cf0fdc2d17f91667b9e36a5b4581dfe2683def0574e6b8dd7e9086903baf6ba6f603a8adb02b723dab489e4febb57a2b14e0acd637e6b69c948ccf7a71a2283e500b7d764f77709d269a1e29deecc5d8d1ab49c59760ad1b6c0f395b02baf29cb6e5f675f39ca72a91cd18a41de51f79e0c47b40ecc7f8f397745313cf3f2a3ceac378d82af2db9fb8c951522ff9f)))))
(br 117
(pk 7 30 0x4fa7a86fc534ac155ee578dd526cd48ded4a354eaf9551e1d3181ad833bcfece7d22e5216a70e8a65385212db1c95a9cb23fb1d5f65484cb9f47c14b63391254a515a84536cf8b046caecafe5952ed3e9fa5d427f57e6baaf66a4db041596ca29ea354ffedf)
(br 91
(br 140
(pk 6 19 0x3a7a34b83d6e17296d9cafd8556a70e5d30757a3e57ff986ef3588baf290ac73c37f96526f7a683ce415dd95a52f79c95c1581dee9345bd769d4c3c502bc7)
(br 161
(pk 6 19 0x650d2ca32b9c35c7b98fdad4acaeb7196ef7c4572103bd49a38e07c3a728566fbc53c12464ff7)
(br 160
(pk 7 17 0x20d62407e64b4d7a3ccf993b8a5c02bf736e4bf930c809e84afe440acc94fabcd690948e474f7da27ef93e52159bf8d815e137edc1d4faedb55edf0cbfa1a53ffcd18e7fe7373e35ec8eb1d27d96eb2b8eb5722c47ff986b8f63636ad14d458dd4822ff0ebad195aa07d9366dcc38e1ad6f2273f19512a35a4d8e11c345a5deab7067ad9c97e7)
(pk 9 29 0x25bcbd6413296de71e8fa75bde65b461def536d15ef3ac3d569f499cae59613e07983ceac5951b81d7a4f730b915df81ddf9a211679616f555a4d18f5c83c6b612082be66fdf96895e9b1ccd165a34343ff99c4481ee40f9a29579c6e3249586a32df2d1b8608bc4ca27cf95cea720ff73fcf3df92e3a759d77e0a417fca83cc3c5789d5ea3f5e73952f7c9f27cd12d84b35b286b4d1315b695bf07bd6ac3ecf9b9d6f41a2c65f94a5a729ac2bbb13e9a954f3a9cbdec55792c1c95395e29a09bb4f03ebc0fb25798cca1d0c888e647be737a1232790bb0c15f590423ab023d4da688337ce7c6e23071fb961fb1e0fbbe8d699c5c911bcbde2d87907984a4c6e076193f96650d0e5ccae8b7fbd40a1d5688efa542e0aefc08b953e375b95c1eafdf3a965840e46042170568f65a2b3c4a4fdd9254ca47efb47303bdcce1252df111ee52b4795b225a22c16879f343dd95c11ff2ffce4af885ceb8e91))))
(pk 9 33 0xfd0a67bf880b755b497b0117c02c0222daab1fa9632e6d21c3383e4b60a2dafe673c6c2fc7828a4b7bc659f0cf19519e6b6c7d03b6a55b62fb92555f439365ccbbf1fa27cab1b32b6f64d61d1fa2e5b7284af35fa3d68b69b22200b6df71ceedeefd1c9db5e39e0bdc825578cb78588d861dab183ed560ac651e6a46729adaf757f29b25f5205399aabcffee2580b5595e049532413295e225b0e8be90b0708732933954ef95302dfa1717d563f54526ecafcd65bb7639d41af94e9997a584483cde2a9b047edf96f7ce50fdbb3595fbeab484ea5b5bf9c297f578bedf57ccffe279abd83d2e19c08bb5170cf2ff4637396d3bc8f9526ef97603ca9139b01bf2ffce0becf561cd9d7e9f210059828f80f838bece736ef22b7bbce19053bd577ea9977cadfcb2ec3de0a7a92f1b158c9416d1077c41c3ccc311183cd2cc3a99d503a240fa79caade708afd22b4dbe90829965a2572dba4b03ecbdc955afd2b3a875be9a2b4c9b6d0502fdc5))))
(br 97
(pk 6 18 0xf68f734d2364ecbd853f75c95af7f98cf54a17b041e9177747d355dceadf27fb3192e2bddd63211)
(br 157
(pk 8 35 0x53d65fbfbdc649b1995ca252679afcb6af9a83d564b0e85ce614b3e5bb31e210cd089fd603d5fc42b3a91e793b074abfe5fcfc0acf27555b9bffd4bbf60560d7ba503a4affbfa85d30b9d58e332d3faa2885b91c849fc7696e18f69ebf06a548fe71eacf7c510c66542298742dab9d5421739c9b57cf6942eec9e0fc037bc276d9c98ecc3c3bc31451e390fdf1ee15a50ddcc498f82395fcea120fcbcc7190b82bff12a3f9fbcf4e7bdb6dfc5)
(pk 9 31 0x379bce59079cb8e5b01cece5230796e6976a298f221784aa9f9cb20775d2b7e79c2f648b60eb9a5df1ffcde2da4d9451db95eac15f85ca7ac13478041dbe0f06e288de74d7f03c0d1faa61ee6ce779d5f606375084e4713cefe51d9cbb672e5f761147837aeea6bf6d2d8ae4f377bc95a12530fa98ee714891ce271dfca1fa466876bb239ac0fc778e358481cda44be532fdb45a459226c76299ca9ec301fdea98d6db488266990647e7287e06b9036390fc3eec130709e62b92a85ff9346b7661a50bc1aff75fd80fe519a79ea66245b113d62ce57d06794ecb722d5ddddd77b1f96ee4720d60c5b35dea9b75422977c65f849a0df718c44a2f38253c11f56fbc4eeec21135866dccbc74c2cccbcda528760429b5f034c562f1391e0a71e6babef1956087497ae3326c9a3bfef6fe6d9eac5e50747ef17f9d4e67f4e79))))))))
(br 140
(br 109
(br 143
(pk 7 28 0xcc0f45b457661ce965d74f96af7335da0f393fc376729026e40a5ae10baa50e33d3a84c947d8824da9f079035a6e4ade4b7faedfbecb78a94e07e371d9ff37690c0a92e672af4a39189cd7c993b7e048ed4a797e638a62e1c53b653a348e53a7a754939498541c624eed61de44a6f)
(br 123
(pk 9 32 0x3fcce394d35296d91d266df61f8ecc709fe6e9692cd49e719c5348e8cab00b1648e455ee4d6d18b6816d8ede521cafbfe2d2de5f2bd44244455a10ff6386157793be319f3250a5b6d7188388dc312dae8c9a0567e6736dae336b89ee024bd1c4601da3f08c34b6eeea9ed439c424260ab3009bbdeac139c61f91c8cd73d9b51a44a709c59203f6761cb0aff9b67461a2d07a794425b46ed427808af8c755841cbe5bb2c9ee63709234d35cc49633fda72745be5b999c0a444ff665034be129357dd8da8c612546637fadc97a6b6eede3498ce1c60a37f986cef19de4b50aec94aa175b9955ee69a6dc3e78577fdab9bdca232f6c193c3f0c69c03d7769e43f5792d340426e6ce238c68c47152887e9a03b8bff093596a9a43957de38b930bded8ff62c2517b2f9b73cda1961a76db99c8544846d58494aead47caadb3917cc56f0adb8628e4fa45be18c6c3d29d30dbc466edd1c7fc9d0f391d88fd949b48f3cb78111e44f66eb5ebc3705726fd)
(br 155
(pk 8 32 0x3102fc32a369184fc2e6d8bacc66637950ce3c48daaa3775481b02cb2414eafdec2ece75d295f6f25686edea23ff0c67f145795e25a295d8190335c829d3cdd85e6ac55fa4d45ef26c89765dc99903e9c52af2abc69f18b34884bafb60a769b59212373546595f96e6d47349ff711bc95acc474999199bf3c23c0d506377930a392f00d8daba09dd2325adeeb67b176944b71782f9a4ae8a50e0cbf74d35b5c64a95a8cd534c4978de1789c28b17db88af9e485b4509ce247324034dc2dd931aa065fa5504676d591c7de538dcb29f9ceaf21afdd70de6bd8490bce3fe3248fb62399fd7a44f8791d225f)
(br 97
(pk 5 16 0x1566d220e4c946b84e7959f839c6ad3c92b691d346e8deb6f4f9ec28debf)
(br 99
(pk 5 17 0xfa0389851cd199036c1256dec2ccd8b3a4ed385e37855d69abf)
(br 159
(pk 9 30 0x39f49cc4a9539fb9e1e58cc0ddb99958da3ccd10a2dc13099be9848c5c8f32f9baac10afa1c672f99417142ee6e5a3792a736e23169956d85ec195db541245bbe157dd51b90f93629b398b83d2257985a7dd16e5baac12fd56b67c26629d28dcdb6e9c17c24acd994aecbfa4140402ce746a9d2d730ac0503e73995eecd1e8f9d28fc54422f8055b4e7d608a6223dfa52d65b067d0b8df748836e8e78b8da9c226eb1964c6e698429852aaec1adc67ad19d95edef3176d3ce961a9ce253c7b983cb481cce74ab91a47fc617fb146e570bb982bc39d02261ffb6aa7c15b35b85dcc532be15baead787f83b36d07a4db62ffa8f7cb7540569e8d845326cb70a6165088354cc53af3097c96c685fdb53a9509fee69d755ba26e85d6174adeec115c2984dc02ca99e16ed794ec67bd3d3e110e69f84c6576d1badcf7af6d81ee74e172ed9a85489e632325b6d3e117baa9ffea2a74b6b2c672a0749922a16d61bd8dd8da36db06f73a6dcff2f93d3edd309ffd2f730e69220e4fca91a4c13db88d3cf7dd2453fec633276c44214440217678a4a96eda4f46fa27a86b5eb6f)
(pk 7 25 0x1842b0b2c9ae1a2f6a73148f6809f40e6b85f4e20ca984dc95fb65dbc0afe4ca4aeb315842a224a93d49fefd1963746da3796f088aa5acc5bdff85d6f96e94d78e96a112f96ff50b4e150d692b3e67)))))))
(br 106
(br 146
(pk 9 34 0x39017b78079add2e39db06a09b69ca7eb36d2472fd7a0576fb1cdf96f073ad5ce33db899cdb38a3498286672ca172aa2b09a560a538213cb0d3ffe6d21bbb248be649c6460738a4c03eea2d3c4feedb8cdb405043ff8b8beb74f9c5262f3dd876c1d2dd93ec596d5701786ba6e426e6dd351c99ac8060a64b0decaf2e13f72c0cb33e790bc73b4ca11617bdec8c159d886b6f391217caa1121be4cc657e573394e6fd711dba40c64f2413396433b336b55f93d6e24964938fbc462446673706e67daae1bc999edb338b29e5f0e189e8dd1b69c9048b179bacef786162e65c030c6c72cd3e9bb99d8505eaec979652d31b31b660a674f816821d96c441f69591b7424ff88c3eae3fd8b88820bc03d6977a95a39ccce9f330bb0a4c5918cd55775c94c6c2bd838e4626ecb3891ccf073681e8473d7188f55d2e1167b38c1412a90d1a1175c85bdb2c6e4a976167ff97ccb11d0462f48c6e9711ff90c95fa45)
(br 153
(pk 8 29 0xde7c2e2990d964172912ac093fcc2620df9d78f3dd949f792ae4c7bbfd22ab2a471dbfa959442a92f2bab50875164a0d1ce0822044bbd477b16cc49785d506d14273c91cd586c0ffc411ba569d2c8783735089e41ec4c64af69d952df681a015535dcdcdbfa7191c632a9d07b7a344fa742e3d3db5731d7f40fcb3192927b6deebaff3ca98cbb7b98101d6f9d27eddec90f7e4a9679b2de03164a55f54d8576937b01f0c4e1aca92ac413a77fc3c67ade0fb4024f9ccaa892a0ecebc99e554a48a38a830211608072f469d96f08afd9fb61ccafb9cd2273bd97e825903b9e17b09576c6e9d6d36d883a8e2afbbd39bd997ed5ff5c8a18e574e55fc93b87)
(br 97
(pk 9 32 0x276ec5de874115eb9c97d17fd81b05d7051ecfade61ca845122219fdb1de974a36eec26bf0973056a3dc39d66dc3844cd6f5f992c0c95969f73356160a8d3f02222a94a8299882d4e7238492a7d6f02e8f0ee2255bce5fe2f082f5b6466e4abc89d1506a92c0c6e469fb684b6d3e3d06d6f0798d964a0a0473a74b6658e99d6e65089ef972509bae116fc46db47852063d4b32d3b6f1184dcca5b48f8711878a654c38902b5f61875bc34034bbfa3b9d559992903259e4e44aed0f4fb6c048f26011da7e674a93a8c24f27293911e9c671290a874cebf014a9c82e7391cf20273b5feb24e9229dab357e93e359d089992c26ff5f8296f873261c0fda9303fd874c3dbad311d2f391d918a4e1c3a5b7a17b0c042b34db05c3aa12a8299bac464536ffa73959d3d254fbfd22674d07)
(br 99
(pk 0 0 0x0)
(br 91
(pk 7 28 0x773a368e1a92968b48aa999461951106a899863489625cab9cc66d141623dd3a2213324f9b8637858a743a3b39d22fd02386bb091dadce748874fd1bb6d7eef1ce9deb368fd57c10ee9a2d48914977398c6fcc73d393a0b4fe81c24229f61a2df2f7050d2b71522d1883dbc9539c0f1093e118fb272451c9587)
(br 181
(pk 9 29 0x2df37081c47db45a2d64e39e215b85c8d5702ba9482e4e8505a0edf92a639dc15311a4b798c9b3ba3c827ee5e3f56fba36de882fd4af93393a24454fd4ee372aa7477fe234a25db1fa82f9228a834d7cff99dd324564f24a4d3146139fe7612b36445e9ddb73f13a3a95a4386a93a7eaabe6be6da454e8f6098c15fd5f9899d3a957ccb886e64fd495bafcd74d3b393ec6e36c3cb7c9b11358ade0e0c9154d03632791ba56ab0681ceb9f62b79aa3256635f11888fea0a512ac57e22851cd6f634e7bf924c6d3ec7623ed9933b8dd24c1d188e56753ce4f62ddccae2dede1ada2bb39c2e8f15308399cb7856220bda465f27e96f370880bbdbe7d5420915ae03bbc088382255228232a0d192ddb5cede6ef4e7441121da691a5637759052e52670931be4169c414725cb)
(pk 8 24 0x18730fec069b8cf877bb9b10ea3c76a7189bb3e823deb3d93fd6451aa3845433ae74f6655be773d982f528f73a1431e6f78c76d3a5b32fd8f50cf223473db2c2763734827b6d892fdec28e7ba764eb2cc6d710528a83b239d1cff4274f8c9048e4993a41570727544ab4eb5caeaa7349475055f98c95fa3118588374e610ed3b8d92a6a7e46076e876a5c6734ea9fe462b7929b84a752ad90335f64b2a8dcf74e7903448a564ae090f1880cf65b470540f9d2aa18fd23a084b49dd3fd6f6126ba938aca8eb7b155246eab74e74319f672091c1c470399264ce309c762dd8a350a5e689d9dd849de7cca782d8380f81caa5c7613bde01d8a7519ef4eb0dbdee196f0a8c54e71057bc248556f4f277e55d11)))))))
(br 97
(br 141
(pk 6 26 0x4ea3a743f145ca549466acf66e60aadbca4ce4eba9d111232ad2ce89e99dee44c16611f467c3a4ba44e29d47b50aa9f2dbd7b3bc3a664306bfa6a824eff93bd60abf)
(br 155
(pk 6 20 0x22ffcda4bd1fa471569d5193ca5d6971cec1a35d74b56ece236d93bb324819c4e300c2f7bcb2413c96d26126a332212a3db01337692f7f4b7ea7a97c679d)
(pk 9 38 0x74bddbcaa4303b2c3a45e669138db7fcda15cb27f6f22816b272de9e1edbd2ee9c70a36f6390edcc35a32a901e97b7a851652cb2abfccaea6d67149b79b48a669155add3ff5001ff22998bce34bb277a9541ebb27ba4eaf7bf3fcb7ca99f587a811d81d5a174badc8a45828a823938229e0ae38c28def6f04d863b3907fb57e144761722ffaed6ef714ba22a325181de8ff67747ac7f93c8a155bf98eb67eb9ef3fc5460e5dbcff5be7e6de60a854b82ada67eb2de44dbee60c45619993dd73076f33ab5fe0e7582b981c0f83d260d559d5ee15bf959d02ee2a94151edbe7c1d6d8a64131b1e3ea4a42f6f5820f014b44b8894a4d56cb2285d42751a9b48bfe74aa9fe94ff5be3cda2c9cbfc0ce82393aec478ef303a45327b7d78f47aede92cb0d22c252c19cb39d10d1efb8237e32c74cb115fca92b3e25745ea4f1db6ca4eac36e74f5cbe25c0fc5e4a3b089c6bb03bdb2c8ffc8a6f1564e93fd2f4e70ebdb9a092a8c96133dc455e5267057fbd5d15f8deeb994d)))
(br 159
(br 146
(pk 8 29 0x1de712ddda29e40301d929a7ab362bd74e31c8a0d2b2b92b96abc415b22b3bc6e4acf80e794d3957afc2eecc1587fc2ac683a2f4d6066eb890b4f29364e271971e790bcb2019c5346e61af7b873ffcb52b7ab75ddd3fef30f0649a2c4fb0afdd177a4c3a0295b75cdc8e7de64e3866c38f6e09dea93f75d0eba28f092d152b7353b273300c6e9360ce3638d5c5357ef65723c95ac95d858180b0ca691cd27124a6b6a4c1cc2019c6e8bdd8373795ba845c12437cad767a0d325b593845835ba322d2a9e39db)
(br 62
(pk 6 27 0x3de3c75f9e84dcf0617b1b64e9f9cf35a1c1795edc60bd8a69fbde6bfe44af8b4fa4d4f03c4f2a1e655fe1760defc331a2db6f50354875956107)
(pk 9 28 0x9a46b760ca4e42e27405f4e77ba34038e5b45a9f82955ea221ce3e4e08c422bedb74077fb1ce5109e597b2747c5817cd47b9aecc6bf754825553806076ea2dfef493165927122fd40311b8cf238e1b1d353c528b057f8a68d7b822913fe6b995c4dd50deffc314fb0463d8e5de4e45a7b76bc64adc0f73209cc0a9206c180406ff0a5cc0b92755c4992c09c769278181fa28044e0dab6eda087cb47bdd5d7f93f0b1b2b806f271861cb022f24c39fb659e80afc0b53d4806370e237cb7213b0332c5e792bb6a21c32ddb4b6aeb0617805ff5eb37347a048ac1a3d9a35c4d7ee5d53890417d3a75cc9a50649b2493f66146a4dccb6410f1343cfb2b16f93370fa179c5cb6e184eb9d3ee6e581a4cc90af8ded47b0c0b5108e6baf22346ed156e7b353a9e36bc80c5e3801a6abc071c481671bdb6a2d7694ad3e88566cc945a2780a9758077586fff78b600a939557e2984c4938e6d2c9334037bd3f3e8aa9f2db9bacd426e48d168c98b9130c0fc20107986a5ee7d35d3a7a3ec8987ef00bcd789f9b56bf096d16a5a6a02c666e1bb0e396fb482ea1d64dd359b52738abadd488ae91ff0795)))
(br 202
(pk 5 17 0x27527842586e9a7dd617bfdd24af508ba29a3b23)
(br 143
(pk 8 26 0x30c9304c084e349cdc73313c1ecb52097503cddfd324c35da6ed952ec939a17bd4151e4b02ff2d87e07d08ec7bd84c312971f6b451b96dfd4eb88061399205f340ca85dba3b7a871fb4a9ea93305cb28f7b2bb091ffcf71601199ee18fe9ce4956e9d5267fd383813892891d42ff3240f9a15e6992517f91cb2ea899ef687e755cbfa26fb39027cad93c95071b928eebcbbdb)
(br 163
(pk 7 21 0x23574cb5265b5cb272b71f7685d10b1f0c93c2d93bd4f4b7a5bd1185187edb4f08384eaf53a2520becae03bd0ba212571c95ff3d6bc55747ac03bae5798af1172044a8683d22593d39218747b7e4100caf011f9ec1e9ee9b6c4676e8dd8e888a2d2263ffb9a548db60fa71658601a7a1)
(pk 9 26 0x659c88b955bc030388a8d38c8b08adeb91ee1332bafd862b83b2ffc8b4f7cadfa4397a4f00ce23b0391ccf1d3f06d22f4bd83c74aac9df2b7f50ffbbcbcfff54a751d63312c21789bf56d7fbd2543ce43bdb1b89ed4c36b90ded48cb5d9c7a56e1f9d4a4229c66d20d38be4c6e61ffa957b64f07a44769fd09d24dbb0bf0bd096e8f655f21816da38b450f48a572b371ce31d3b70b05e7ad73a428919a0e9fbace95bc3d07fff507a29bda2c971e56dcbb17f76f47e30dda331cc73b2b8b7b6c21f827985eff527b07a7e59732881d35ea0596278084db6e1e913c3c6bfe36e168a0f6d981a370842586717a8386a4f0147295b80ee34d488ec6b42254587e39767aff293702e51357251f75b048cf4ae531a09f1a4dfb639ef0805ae1347c7d7584c1c756eff75deeda4ab66d558dcd4b6cc4b4529e713303e3bdc15d236f48a4e7c7c20f62c0e46c34ff0bdc4e7481dea3f4d11e888b61c745a9f919285d96eb4eaf))))))))
(br 141
(br 109
(br 159
(br 143
(pk 6 15 0x74bed7bd2bdcf587bd35a3a7d2f67d8f872fb9623f34240623fd34e339eb25c9deeb1cf483d3ab79d7e2f500f68ccce04674f3fe849f33523d6ddf)
(br 107
(pk 7 20 0x4bbfeba11c34ec9c72e166dd658eae1ca8ad950531a85cc094fb4ffaf013d385c95bbe3929cef499cef84abd8437e97576a4dfd48b0b3cb9264b982b57a751bfc3e85dfeadcb5b95b5f2a37f1b130ccd7cb78ab48d3a64b75d557b7c08d13a43377e127406884049ed950b7fa662b958415fe1df53a720fb)
(pk 9 25 0x1f4f139e28cf5e5da92ed3e544620a544d69de6c9b92a73eb391418cd9058af4ad3df95769c261baad92972c7c46c36a0ae55ddd939c5d500c3d95779c211bb579d8a611264f2d1ef2b564aab65c09e17546eaf2afc5baf58f8f7947239e68c96b17adb3d261a5a290acc6cef3d5b9c4ce8f0bb6424e54f291af8a379f29236b9aa6f2963711029cdeda71e845a91f2576a34240f815a080936af04443fcc96ff23e43b88746b144b550d57a3d131a8bb6413056f57fe360b9b9b4f58a375dbfe9fa59a8439b35e666b7569cfaaeb9f26c0b4ea114c29d7a3d1bbe00b9cf89eef00c8806d302aa89fd513c064fc7c1a12ffca5ca123778aad5ab4c9f0b5e72986cc4495637b23df9a7e5a61a1269991ef88dbe7109c034995597a6b5b58fa73950ba848cc1c525794db699829b61352bd4bfcaf111824b77a560a6b979d213089361aad95082b298f9d6e98f027d660cabfc095fbe9d53fb)))
(br 143
(pk 8 33 0xe9b7feba6e4a4eafa4dca2a9a924b5bc053e1f94ed3665a65f335ca72894fb02a19b2556ef58e8ed6a094692d6f45a557a944d58ae4bfa63617bd4e6ca94f19db2ff3936fb21bd1a9d1a75bc6e4f2ad09861e05cdc030790cd4e5fe5be19d9b22931db8edcdd69f2af8c633d28b7542c272c52a8ed6f7b7fb9c290fd1f07bc60190f66d60784a84e9db76369b9ff820afeade7b7af1ad601aed6e735e53867e9da5202935ad2f04bc8cc676eb781aa7f175bfe749d353cb0dd26746bda9cdac6b7b15d7e701453f45499a7d5dda1c97b55eb79ce23cbad319a065bad7fd1a83e56ee9e5d2ffdf)
(br 123
(pk 9 26 0xf73274667257cb0ba56f6eadc64fd2cb618564dabdcad91ae7a32788ebcef047a443e53940674a6d2e78ee88e344126ded2d23d93dede12e7a5c159f5f25727a3544e51696e823cd188dceb79452e8ddf33dbf1696fb72ddc82250d782b2095d106b7c2236fa5d1add33addb31e3388e45cac6732bfdd1a01b720a9ad13c07de413df678a3cc4b8f01749b23f2a68f73e530b923eed6e5ac2b3640609fb9de26deffd11ed2dc8db4e7ce39888159d94395c2ebb015bba5a9046adf65b947657479e85c05345f2bb5b9373a8d6656a91a62946df7cb44cd826fce9b6d316f1fba056b9be82372dc1f39cb472e5738d74f1ae39f55ef0d18e56ef4ad1af6e7544a6e8c672ee6df7bb0dc61eddf287056bb6a05559afb27b844c6dd5d9be39f7b52edc494f51e0d79ed47ded5fea8ce4643c2d911ff8116a4a4db6598c5dad941e9145d546bdcb7a3f57e3a7)
(br 61
(pk 5 20 0xaaeabdc6e77b0a3ea76f84dec7fb3b595fe24ab395ea4f7cf0ca1815bc6b4950aeb35)
(br 161
(pk 3 4 0x8d84c647b305)
(br 105
(pk 0 0 0x0)
(br 151
(pk 9 28 0x1cc4339885a13666b992c8876983c0d834d7736d0e885775ee561b0b1cf1f14d2c51908269b460236a95dd1f43af2b85c4637755ec02c534784d4bc49bd910d9eaa39764062885672ee8a415db8cc326f81f47d0c05d0f9e7867439ee8e7a10f98d74b7bb730bdd05c96768c6767b2d2d7b096054bc764331f4f6dd6984d96dd0368c8221c89439afe33642b1491cf4073e23e90efa759eb70110e7d5ef64a143b4ed5847f982b2539e7b2d2b2a9368c9f2391209b3ed3aa130cc37fec848b46eccf320ba45e357e4cd9ab11fb3ca76bc9362ab5869d7bcce979b2c3ca57b9e542576452cded569d3c42baf6f8d991056e90456ecb0e78f7d9227b2a4d7af2923766ca5edf9f27445de678ec5d886665abcc35d2c27223704e6a4235dbe9a1e5d992ca350920ca1c05a92add6cb3dee1e6beb4d9ab2bc06b4c594e83415bbcaf2367c795efa1e44d0c66947be334b3c6f5e7d62b7d5f56db84b4ed7b3d54579e44cfaf38edf266df0a6bfd)
(pk 8 22 0x3c5ea7d6b85dfe6639c2bb00c39b6bf8c35644158cc22cf777610d5553bcf614e4fb9eea619f33bf94633339d6aa6df748ec9136efb93952f3e7291dde11d6a5dfe11f67291bdee95645ecc650e61b5d3ef709c043f54c9eff4b904c595511c9e3954eb24ad377710544ef4bc19e8d4403ad72bfde3b2f4fe8559d62a7d2d9509238efe53c64156a5cf2fea45c9b4095a65e7098dc95f639e914765ff576f))))))))
(br 106
(br 146
(br 143
(pk 5 19 0x3709bd72f7964c95f94403754d7252191c6409ffd38e2d44adaddbe437355ffb)
(pk 9 31 0x6bb9b7bd027793cc646b77b8cad4556708b1b2df0bc5ccb68b02f1f6df8d87bfeae75fbc57df7b8e4d58c7d971b7924b7b8740569ba63bc4f2c71464b80d98ef30dbccab4c030120baa6add0b99deeb775f0f8bf3bc836f8d62618752db4348067ab76e80ba68fbaaa10d12f9bdcb68d55adeb4c665a51218b79f576cc9ef16585ccedd5b96f1d2546bddd6aba717f3e653af9cac7295dd64dbddfe471921adc940599b67c28ef353ae5647250570fa2d4e8d2d9efb7c8a121aa64bc95ba8edf0bc17882aedf105afb7f5266eb1256858067b718d5ed19ec86c6ffc479729f94f25392fec9f7f98a7e0a97499f5a90c2f72ac88d4e6eff85edf29fe49585cae411f69cb5f78829f7b1f422c51ac2f78cd28ce9dcaf132f46f5886da8cf798ff9e26eedb79b86624e5ee20ed734f845d64a1d195aea77b2314d1f7a79cf5ee4bdfd7f874e2932372aa91497cf08a3308a72125a2977f845eec14adcd6cbb46135588e721246d441ea883fda7524aaf97b5bc6b9e3302333538a92a9ade11012abe59fe719aa603ca7b239f022d4f79f27d1))
(br 104
(pk 9 27 0x52436b9b7bfa82f380afd537b4e99eea4e8527e561067da96fa1195486d41485eeb7bc6e426654896cf5ed3a1162357456f9dc411b84e6b9366be7488cd8290c6e73936e4379a5b2b995964a7af6b78448a5b89dfdd3aa6d639f44458b3a235116565bc3a826211a729c829f2548a4c6ef620c840f48dac78db82a9c22ef39d97876a79dc3a9d6798fe445fb828fa763eb9c229b853915c9ce7acf5bc8ef729e2c828f82a52bf3e1d498a5895c8d1d9697bd5f39d6e7961cee299d26dad22cfdc0d9e7483353e8cc44a1522d9ee45f939c8467965adf26421f348b2c0422cac29ee914da346ab5e781e373ce376a6bb286e27f76d6da746dde8cc229172117d8219afd1392d59be4f929bc6f74e03e654fb184acd1a0a7a7bb5bf19a9d6f3a1d08a2993a9fcfb78d414ca795a602a993c7526f3b5ade631ba751af6a7628c39df4bf233937057b96f8b089493d2eeaba23dcf2df3a32adef7a729d496333c745bc8d3acd819e486324b3927a5cc6cf0e95f8b021154e6d1149f6f319ef3e974105722b3f90a66623e76be5)
(br 97
(pk 7 21 0x1ee6b269d7b2782a42a10b8f28cec0acb7ba7c94eaeb4a905ef98b646bb01259aa549482e4917a3aa54e4cbba39356eb0c2e9fda1d9efcd42729db705db79425da3ddc9c5ed2a513bc9edb3a2db19981eaa48cf83b553284ea123245ae9f7be8b96de39745231a36a75eedf7e20a453a661edbf9486ff051d)
(br 101
(pk 5 11 0x31246d63b6d2df4646d6eb3d393553a3274744fbf11fc922b5b3)
(br 181
(pk 8 31 0x11996c5d672feb6a2cea31665b13e0a4db0b4ee5b759ae417b62658e8dcd4767b48db8208ea79a8dd6e8e658dd2b46054a23432d6f5b48a25aec66d9914e5867574c76299168eb74940f954260a8d26d8ad569dcb67a2df59adf9b4528cd53ba47a29d13eaa39c09b36d62ab6e9d42e338d9976e377b0824bdfe5954752d1cd98767409b68d14eba63b197b0a0eadba20ecee65a39eb099696de313a9991cb69ddd6c63a9047a3d411d3164e6a0a2aceee6077065625e896f9d5ac410ead69dd97a74ebf248c58e7254753af95ad93f293a468663a1)
(br 163
(pk 5 19 0x66ff5da85ee5b3abd9963ac36fc34eee53394ad695be46729eb)
(pk 9 31 0x3dece924ac8bd91ad3754c14ab51bb967c53cad6e07de2c27bd6f9673875ee32d899553759a8ed048a3ce9f95a6a9439923364a62799dc6aeb5b12b9dc82c661995211a9067ce6cfa229cae95256d48cac3af66214939dc453a9ce8b32aadb5227995b954e4d874b64aeb36a7d04cb0b21c41731d929aeeabd8dc2e2980596c621521354ee4afaf87cf47d1f54e9a0f732574def1d8759a7e470b93cf585569dc415bb786a1e62e88a4b6aa786ab1b828edd1cb14ceeaa2fd228f8741ec5ec65698ed4eab7549eeb35d3b9e96fc60aec6673a88a6e1d759543b4108acc63231a27dcc62654eed42e5775a9c337e295b6139cebf72ede49f4a31dbc908508a3a116353de31b46f497451af71d8754eb7b39682dd39de6b92b991526f6652a82a7c6ecbc64c6c108a63e893bd25b4e46591504c3794884566e5f90ec375853c94aef7bda446eff22989d70dca1069de372bfd843b6fa109e139f00fb753d18e6412bcf98a442e7561b72555462ccf42392a9e326b3e96999efb89e669b30ccc97fd0cdef3e433562b7f5213d55be41594cba10efa212ac4a67d851677bfae8f29ce9dcb76b)))))))
(br 97
(br 87
(pk 6 24 0x23eb5a7ec161017b2d73e77aad8e4adab739729ca5ad1ade7446ccebff3df49bf1e8d13c75b2bf)
(br 173
(pk 5 15 0x4eca8064a374b5d6f38f708a1e7c8c05ef5de95e500b5ce6deff)
(br 107
(pk 8 24 0x75b49641107a43c674838447d2b3b3f01e63c67e47e10fccabb7bc89364cf74a875bac73976ba691dff4e5f393bcae91d968baa93734fc46d732bfa1af395682640d076adb4c6ffa020f9b5288dcce7cbb21aee5c216f3aea952599561f0ebc52d619f92fb13bec0465e735c8cef26f35b27e4aaa15a8c760f23a4c3f334bfa9e7c71cfe24eaa8cc744b5b46b65ef823a4aefb291a4a3e4a8ecf82d55a6d75d91b652a7267d083329edd4e555759b2123b49844b6ef39634dcad27fd844b4496d10e4745b9250e47fc60d2da748b7a9de4f0107adc2e25df79cf535d16c7c9eacf761f27e5dc35c1f3eca4fba7089d3272372d747c2ea16ebde5a64e63c5aa834c6943e3d1)
(br 105
(pk 0 0 0x0)
(br 104
(pk 8 29 0x2dfe54d781b07809ae8d56dd79c6aca3b27c86f388722a4a427935c0410d1f33ce76f6035e5accb24e61a737b4739c47fe278e8d6349f7449f7546bdd293e219d79c78d7686a08886960d23a4275e6353b0131a30e9dedacc73b5f29cccd2273b69d1468d729b846a2485abce0d253321f483ab725b0dc93e1d4125a9a3cf24da42f23806753509fcc1ef785e0191d6e6a9147a5e7dd5011b9c96ded56dae9209def4149afb88adc11b59ae4f5dbe549264f2ee74599d1969cfd9bbfe337b8f9d)
(pk 9 32 0x1ae64fcdd2514d07a57b2f3a45ece7c900b105b52dba029300a325dabc635f79f508d773a74b6236d11fab9d6877b74bc66ba7dca7b2dec8f26e39dde23d1364976ca2c1fbddd315f5b1657a791dfec28f995b564ffb27ca49e0d63bd91c60e5cf752224aeada1d217f9d8829d4980c1935ac729f76a091c91125e7d0d3af61f9ab395fba14fba5c82f69d79d2290b74cecb4ad164fb746823e75e0291441b749e4763adcad4b582915db3bfcd5ce73a1096ec93c220880d56fea36b796d61ea0a561f83dfd79d26469100b47ccaaf75405ba5b74b0cadab458239f3b6aa139d3aaa18eb74993d1b6b66730fd2edd2572aac76bbaf7b6d32c7891350f7df981699c9485ac6d8edd7caec2978d190522c79f61037d9b2aa4f81b5b0d1a656d751229d1988a35d5393867939adbc663bbcf46bf280955d2d900fa45a96c97ec679fe8abcea411d))))))
(br 113
(pk 8 26 0xa764bfff6d5687ed97a23b6a3218cf48c43c7b98aad1fe92307d3845e64dc125188c62ede0af5af76ebfd8d78c4257e3243079d7b274ff92cac3d2546da32ab61905fe765bce92292abfd83dda6a0f3fced057ea7734ad5f423d3391304ab3acb06762cf1c6a41078ecc79d24668ab4246f66cbd9142bb86d5c955b053ac255c592d39b35ecbe89ec1e2b59e4482293b19a381fbd5b2b4c3e68ce61da348b531c8dafff0cdde953b6b)
(br 107
(pk 9 31 0x2517232a4bd3ba4cb6da460a574fab49ec247250f60f5db1098b33e9a9139c948e54ad229b84a6fb22aba55d4eef74d2b82bfc3a8d6ff58377f9e914ec2992b646e9ddd422df8c8ca3dbba71e95fd7cc22d8f300cc1a711878f5d4aa31c25384aba7c6232764b49ce590798347fe3d9116c6e6b8cb984e476d0dc037b344f026c51722e9189ba7719246fd3e4b2a7f9db327737d4ef542eaadc65eef63f045539bf446187a44ae4f50ba2c246e9831c17b1afd58b54c6ef76105e62a9d8472bfe4aa46692b5622dde33952361bf07e2acabdb9ba9d1616e9c5fe27c58dd2b4f3a1b5ee2f9b87cae3de0a7998dc24955851a6d4a31dd1907e7650e1a7c4ff4ff92a1e3d35c7677aed53a70c62d8e11e2deec8bbc77b1973725b2a4ea125619e43f912b7a248876c99d41)
(br 105
(pk 8 22 0xaf5d93dd2413735088d4740a041be0c5afc02539bbd95e8e57cc60abc3a45208490ddaafc653590ed72bf7c2292bec220207c3abf37e9d979056cc18d30554553fd04766a20adbda691afdbef4376fc88f40b824aeec8dbe67277af1eaab114e6af92296d7ef78ec41d91ea308aaa91579b707dc5b1dce87fcee6e5b278ff7b497bcc35dafcd54e521e1f83a8cc1a491eafc08ec8fc89049de741d90e8d6fb3)
(pk 9 39 0x1190c4ab32d7cd1f219ae31bd03e652aaad6e21ecbaaa99b26ec132c37df6ccfa849e456d3656c2198f32392b68892b32022afefa36d4d3284b04aac76a0f51b300dd55785e77aacce13ff10c4b0b9a4c3f7bd6ef76d609aa3ecb0891467a4df7336707d9226fdacb6593c84b6ba5b233f2064dad198bdf35780b0a34aa8b3c84b6491956d63ba428332b48a53bef760b751a557c822c69f2d7964f461becaddb7a21d3b523be316cbdb74866712827b89ad576327a66af253c8090c24e6792d9b83722fb46745ce5508ac62da09d1dad93b1d207a0988839601afff256d1ab67a248904ec64dff6f9088e8910ce55b40844b64f7b22df866bf6eabce372497bfa5b64e4f4fd5f5682992b746a4def6d7ba3e432395476f95ac67b2459dc15ffdcc1edd442a10361d14d3f089152b7b615b9949dfe49e2bd68231f658292b1c5b11410f7c05df4da3e07d19be3ac76199d988b22a091a41f19bf96c213d160d38d54eb7558dce88546bd8a6af312b9debf4eef99d)))))))
(br 146
(br 109
(br 143
(br 102
(pk 8 25 0xaacd4e0185e42d7651478a90da1d873acccceafb0aff69b40eb2c51ebc94e0983e1ad60550b1cfd630ed666dc336e061e7680c6d73e2b5a639d0304e8612efb8ce26a077f17e15eb60cebf9dd15f15d9b15ed1ee75ae3e01d9b6abde28f7c99d8a17b29b46fed606042a70bc5a3cf894d26dc2c18491ff24987a62b81c2ef1339c6a719ed0938603b88ff8a03ac8e76f8f25938ab99d5dc48255e77abeb4c0345bbac48f9bca4aa63f854dd8a513c8485e02bb0ff1f04dd3070aaec07dd1bd88e27399da949f6b92fd347ab21ecdc921209c0c7a0737306032bbec9aa278ed19c49d9)
(br 104
(pk 5 14 0x29dfdba637c8dc7f6af1569984b681ce247)
(br 86
(pk 9 24 0x14e26dcb76aa9b994e097ae447431ca5e5fe490d69d87734fafcbff111f24a6af549f622398aff14bf9304ecb0ad615eeba3a7ccd5f4d5216c2f531da6e25f75ef3178b08497f3ce3ab7f834998bd55ac2b59fdef096ccd1d112374d79d8bec6d72c5092932d275efc1c6227eff7e3112181ad35bb4da4e4ebd7462bfa736f9d35eac26d666d7915f31e076e169da622f7189bb2622b59a34e3037aa9f103e6c66c4ef12f030df656b0d64fd95aaecd070e4d486137bc1dbae885ec3289fe9c03e1a24dd037ae0a936094496b4d490d24ae6f66a07f391dc45bb0b037abdea9a929338cadf61ec691fc48d597335393ced32954fe1726ca2719e48d06defebb0a42e6bb01cf5ccf2f7e26309bf5a638d2c05bf744c613735a6120267b27b9f2ded63f)
(pk 8 36 0x1cdba277a9dd50d2cb98e6ffdec336c092a923725dce30b9579946ffd1c8dd5f2561d3b0eb58b7c2feeb8ff349ab5a331fbd3525e151cf895a720e1bc980edb7180a8fc1db69356b892e63ea3d039bc53afcff43b4a256a5ca2c575bc7d8bbda37a4cb2514d397aa39b43fd90c56ec194535526739c67f7b09d365c0edbe7090dcc14acc51bcfcbb0657279a8c59743093259639eb3cfd7508f51c9ff60757c94e273be46f6cb6abc2aaddd))))
(br 151
(br 162
(pk 8 24 0x186369d66cf4cd3e0a88abc66e3218fece30b6b4ca098ad136d1736f192b23abf9a18e687267365ba28d57a5e745ceac3fa5bc42b0c84dcd49e9c4d17165aa6f1b1526b273053dc3460a99897d39955a03186662af6e6ce37325e241d3983f16799c939f3d0bab4cb2a81b5669a906660b4ee66168d5ef649cab233a6bd38ce673649039519234471606fe2ca6a552f1fe492273ab5e3d0195d38b17a657c992aa7ad53fd2b86575d346c475c29ca95e22c2d2b1690ac95e623bd7555d3bd3e32f8b387af56168c778ddc4049f4b4caf1a37aa1fa2d5399f66c10ebf9a3404f7c5f35a4a994ef789eb7586d142749a3ef57f1cd196426973a555ffe68a3773578b83f01ec93e6f)
(br 153
(pk 5 9 0x1a94215a9c6f38cced59e1faa6f1aac86370d)
(br 159
(pk 7 20 0x22cc14caad1300d537f48220cf8dd5e056778cf94e59f2dc555e56d0bc447c242abb2bb3ff7a27dab3aac4135e635136afff74d3ef74ba4d5a19856cef10b86798f52ef7f293526b7d955ca81a95230161806f632bba713ece1353b17746f)
(br 184
(pk 7 27 0x6f32717fa3e4700cef569a904cdcb10abdee4f050d20d20bc5bedd1bcf4538cdfdd3069448264e77abc42b0b9842fc3e19a54f4cf347c54f51be7c1be9d6432861937558458725e93)
(br 165
(pk 7 28 0xd96d14bba5587ae9f053643516b7d2edd3219bb25833b35eab73649e1c9553890169d87329bc153c64ccaef1952a8653c7c1fe687e1286157a36432cf36b4126e0a82a25a8a2a987ee98b2d424a7c30d42b93055e3d91452c0af0e5396540b43164a22655b0f5e04d1c86c33730c5925f45ea3)
(pk 9 30 0xce06917b03123947eb74f9ceae597ab7cdfdd5690ca7559d12a615f24267f7ab3c53f5c2bdc2e154f8114b7f85d575e145baa70bd6854517fe62194e53857d710fd53ee6af62b33ddbaffdf46c380915954109621f4d19b8c32a1762964c923bdcce9756904866a376ee19e215faf4e114f994d42ef74bab4ce4772bd46edf61c8734676e999d7719a71bdd16992ae92cae4f6ebf843675587e4b3249e8c2e7a9ff3d3e1529d342aae82b43e256cb8137f72556e6171448cebcd23d3baa179655e97ff1fefe4f4bb3d3e66150210bab48e5955ca8dd435b85fa63fa094e7390855e24d97616b70b91d56adc32ad86113a68cdc1f8cdfc07b206ab204ef5af1311f9bc686478a82b4672bbc32fe970545e07e47159502afe6b864abfcd41b34154104cfe15755e23711bfc67f54f8b2c336909c82b74bd6987128f937c4a1d0c677f8bc3c9fc15b755a1bbbfd81b3b0c6f2bb26c87e09bc65406f429f7c8dfe17568dcf4cb0ec2d2b47cef3781335259187ccc1a9773ae220ad19446f38c034a87ec34d0bd8793))))))
(br 155
(br 166
(pk 8 19 0x54cad3fc8fd61a28ec989546e25d58c0fd82545217a9555613592ff6caeb53c998db7592d64590d1640ad0c4c59d904c1af211fd6ac137619d64963c898dd56c4596d22390f98b37ef40ae8afe9ca3cd4921981ac989fdb2f50df7e4bc51e99d76fbd46e8d5392c34ba20bd6db2a999e5c65f8e8b285d1e9f6163728b7cc97abbba9da97edd2f8944daae719d395a2490b636eb33a8473d7471ee9bf8a568b8cffe21e119d8ab268739d1a556065964e61cf3ffaed)
(br 158
(pk 7 26 0x12b92953c9042464e39f62b7fddef034a567dfd5ee8ade2cf5c3fed75c95561433bf3d8d26f54bf07c0573fb087bfba3700b76b34999eb74e219128d096f5fcdb2a4ff4c579a40dd76a05f6f9c5912c2edfdaf38dd2f1e97e0d385998ce6d35a8efeabace247ef9b714127935db1afbdec9a6e6feeb10c59a7d5a6f)
(br 156
(pk 6 21 0xb4e4e55baab3d04b132806a7354d525ee98c56e6375bdd1e9327cd1353edd5bb3d744ab99fc035bd81a6ac9ed1c7149327b151c9b2e3784edf)
(br 160
(pk 7 21 0x954b806e4d24e26725e3dd9149d9755ea4a79bf19dbd424b1e898c799b2ea92f7319b0a7de309b98791792d85ecacd3657eb79b81553a715d7a324b6a293354ec0d8a6aa202adc5e50b0ab84e39f14671bb9c63ce36338cfbc8b7d5bfb4dd93)
(br 180
(pk 8 22 0x1e267056575a38d4069aa42d3e66437aaba2ab77ac5da1c955e6eabacb8aa10b8924f2ae9470abe6719e6ee1243770cd1e4ac61255eeb829948585cceae23a6ee57f13c45e0bdc7fe328b75762b74b4b380653e06ad52185d5dc9c7b718d58ad92d251c9e4c575cfbe744d54e0aaee9f6d500dd64356a94d251094d5048ddc6668b5bb5a1b8e66f9792d1e049b995f8f7d904a836aa70f2e6e4805d68496c92ca1d8949d0b1e2e66f9646b0baf5e1af5f1b12ef4e14f1eb16e90e6b5a37216aea36de335bffc93dd95)
(pk 8 29 0x48c0c4ff88f74d344992d3b209511eac813fee69fae834b8c14a984fb13e517b4d0bc4bfcdcfff79b2c423a3c4bd954f4e8abffc03dd11dd5970ce695d8ac2c0dbead7bcc6dd1e4a248eea944b2f7bdbddbacf57abe4f0ba7c156ead6f9bc1bc73b112c9dba510bb439697ab155f2c93d856ead1388e71806f138afdcc168462d47a9783ae510bc9624d4dc942e59670dfd8063784e9b263aa55e2b24a4d4e0a4356a9465f6c094699a9d855e4b62095f93ec5568b4ae6d2c2db68a019abd014dea4a38179c6e4d2486aa2dea10ba5c96d97599b17fb09b491dccd57e6e3d592929786a2464cc864b0b92a3cb3266ca886f4119c1a63ee545f))))))
(br 159
(br 123
(pk 8 27 0x25b0e5ac1053db1f4ee994ee4267f26fb18da94f5d356eabb84d5f4bb2b92e6631972c6557ff0825bd68b18a60ad5f7b4b4c2ca2fcac33d3a5cca72d0e4157c9e2fb755bee60c72ff355776088ab55c9442e530faa56f72bc7c7f856675518c5cc36e392e6bcc561559cbd538a4c5f091ab97b47f6c636dbfc8de425e3e9dedca79099692a91e9e176da3eafab4cbd60aff540339db603869ce4d52b30a795c8faa9e4535b84c22c9dd62a25d5f32bdf555e7223c560caeb73fef833d74e9a5b65865779ac2175806ad507478273537dced315926d1255578ce7217b06df56a84bd482556dab5d6f4c5759a91ee290e55096d467f98626e6fe3291f1157cb8eb26c030998ae34ee6af82b2af2b3)
(br 107
(pk 9 29 0x5d8111fea0c4ed4348b5593a6ab6dd353bce127fb8c6f17cf1da4feeab466bb0d3a6f4aee13505c1c033fb6e2854971130e4192f83578298576129f985360a636d0bffcff4b94c4fcb98f7cc3e2ad724b834afdbec5389350426280753fbc37770fb20ce360d5a04385b7427b8c18a6907ffc2378496901d5ded26c9db6dd27ab5c464b6d5661593c69c71891ac9b695d661bed531775be0aff8aa53ff8b8db4e5d8bb693c86bfebb7b90b6eb9375e36e8c46b0b49ea4e69328452eaf2be6ee66adc2617a171840855e0b1f329876d54021b36976d2331c6c69fc523e7bbd03fc91e9ab6a6e871e80e4b6a532b414c7be617221666170bb8a697ff11af5ee1a5d57901cdb3523eb4c6e6f4e5ff90614caaf5dd306ad37f282fb2789efaee78aa9ef8d3f9e2db124db152fe4c5a50b5168cb830571b0bb8cb5d7b08b74cc1255c2e9795)
(br 103
(pk 8 27 0x3d04d7ee657fb092a8dcaf7aa759b0ccfca9b4f51815a8f7acde152764ec6c2f08a86ba0f3ee35e525769070b049ea12bc29642f49848b3b665dbab86e6bbe24d834b427dd1a11609975e552df2747caf8539db6c6d2b0df7dc857f76d8b96e6f0ab1ec639dd75813af01bc2575ce9d7e1705ff3fdcd26d96184e0d3cb272339c974eeabdb981b55a7cff7798c0364edb759fcda49f1e95954820ac157b754211f5)
(br 91
(pk 9 25 0x35092fcd4c806b4c1a413c9fc6eb73d5c672467386771a3dcc2745ac2e5ad2dcb747be2d3b22bff8d4229f30ba982b55a6890327dfc0d23370dde5b23bdc9ceed212eba08ffdf9063e356db64e5cb2e2273abcc69f75b7d9395cb4addee4f56822f75ba3c8f14442e55e374d3fdfe5c9a97171fe25ef54c6ebb3269c019a1dde72aee0421775bdcc92bbb79a44b2a6d0f4e9f1438dc4cc517733d4e78adff7e515d2fb2619de9abf730ba9c242f7bcc1b95695d9de8cec19fe67319ce39f72babf09d6573284e01abe9e27f0f29845c616d35a53ef93770438f7d771b6fe28d54e6336dff367f838bfbfddeceeb3d736021e5ad5073080f85dc10e42da1d66d10abb864f1ba2d39c9f60e3c4f3fec89fd647b6587fe57cca7f4875db982b2d29756bdc9eebc6c9f172b6dc4bdb9530d4e6f)
(pk 8 23 0x3bc7795d078f17d5e43e0235137b19cdc33d6b6d2bb26cdf95e532fc8fab01bb2adb2bf21f3bcab8f90e7be133eeaf60ca6572b4de630a72edd7ab7c738a308562d1ab8f0ab7f2d06a8af859ca48d44fca5f8a7d604c4e1272c5789deabdb19f65e86695fbdc204dee2abc5c466704e533dc5d97a3db3820140b2e546b1e8fbaa3557fdc96bd1abbc74e924119257aa77b277b6cb779b00593fac027a124109baa17049ad7b75a5dcaf5c115f90e417b3bcc66acbd5e176084b276ebac73bf168ef3533b0e2f3)))))
(br 123
(br 83
(pk 3 2 0x7b03815a3)
(br 153
(pk 7 33 0x67ab0fdd37b6d52405b6a9b2d767a8c2e8f93d2e137ca2d255b94eebe10d51b2c952e2255e2865119308dadbc7bb7e656fb916ecb7c08b5218a6e79e5ba5deead33b6584d91355)
(pk 9 27 0xda35cf737f9b62a0d7b39db27f5943da3e6711ecc8fc28ed8d36f9cf7b647f59b448064d95651131e3157a219efbc4b7143272e4bdf0dd9560fe37648f15ce5b5b7858207c9b2df2710b3898317ff1fec6f72503ea164fea972ad9cca0af58aedbbe0a888f56fb26d3d57dd6abadea8f42d3d5dad95ba3e5175c11f563d6ebb3dc50579d2f17784355d6f76c8dbea86918eaf367f36eeb4dd6cd21109f303ead3382a690ffa6d027fc47df7a92f3894455b2ad3381be72183f07410df0a0abaf1eb765edd3331d58f75634b2d824a191213758a696844f6320e734bd35e702509185cc6f7088e20701f47f683ff78083299bead112bbf28aeede1688d2f249368ce0aebb6e78cef7372b9c46f799ffa0a1cd75fe2a39b3b94e24f7aadeff61194b2c28dee6d1113cc31a9584454657a23eb30a0a5c4b59d85ea46716f82a5d8e425b87f21674fd85eac1abe4f4ba3e46855692d61f70d50e7056170fc07692d835694dbe4666289cb8859462275d1a17088af241523db6b4e93)))
(pk 9 33 0x254c99856019f299e6fddef7fa3f84e6fae7f1b984485e3b4826692997db815f88af5dc6325df397cf4e47e7c7fd3f591e4d29ea6130bdcd5f1bf292badb6c16ea85e73f9548d3fea30d3fb08abc65f3ec2a14aabcc647d6bae4a96954ddf57f8ce34f7e10964edf253d53e9de75b81b74c22f14aabd3e61db2a8a98aeab3d2f128835319069651e077acfc41f64aa9c67fe6f2ed3ec83397a9b9d59a2bbffb22a9ef9f330692f1b98dfe06c22476eba637965d527e3ded35b32e53b94f1ed2aa5ce5b207154dda1c0d8db41f38cff76ea37d5345ec4174c96a69aead591976dd36d1a3e6dbcf2eff2de554ef52f92e4b9b45f63c547c7b9e550885ccdd73ce140e4bfb16f4e2ff88e25760e7e2de9cb7daf6971bb92a499001a0f25775a1936b182b47c97afe349793198ae145431c86688fb70936a34fcb71f817d81d85a928d36b92bae59a5fcb92f2784572ba90c69042e556e91be2177234dc33c937fd81f17d2ffe0aebf5db0c6e51e6c5aadaa156986bbbcf4e4bd2e9317dbbead6de67))))))
(br 103
(br 143
(br 126
(pk 9 32 0xf783f09716f93aebfef1cee44bb46f319d6f4c37e60f03073e8c1f7db96e24c2073726ee72c1e39871bcb75c66cc60ab4d49d5e96b1cfa0295a2164e57706687b5b1b45a4f289e56eae2bec98ec219af0cf5ce3313d2fe68e3426069e63db981ecabe7d26e8aebf610b66e6af074c257dac962d3ee655f138c07623af5f6e1be3aec079a795273da3cb7124d4144986fcc2577d7598daddc89fb32604e397e32dac12160a6237090e9f709e824a4fb5c93ebe5d67abbf66076ed1463cdf7d384d2be392d3a7cae87fb22f6e89661623257db14e25d325e01b452c9830736921f1546e8b612cb8865a8e51d6b0e713ec01bc9831545ef4dd60c955e66024bc21c7dc31c9f42f3c9b491cb2375adec491d6b2ae2cec9447cb0e0cf4e42f3c8095dc73de361545e26694e53f8a7d1eaf7c92f4ac0b51695c577954ca26a2b83b43a6eef645892885876ff85065736974d5d5b9c4e4abe7)
(br 102
(pk 9 25 0x1ec7b4e376cad6623d5ed4fb40339036f7169cec31e0870298e0e2c0181d5ca7124f6e322ca2728e574cb72e990b316cbaf2488ec929f5d9ebd8280685a3f8dde43132bf7b28b88fe23c59e4c3075a614e2f6ea7c9a41d22bac6ee0c1683b169ce0ee36092f2c2e6be6592b00f1f5361fb16cf4da069c2f5ac22b13cac84b16e1f758dc0ef9387ede092228c81cc642d16ae9f57f880e018294e64f48bbf0101da82f7f45a65e1239b5e445ab810b081d8ad632dcbe56b6c98c8ee2087288aeb26580ea4e719e4ffb4c4b3eaccc77c8e45c7f572a9c6d9257595d03bd48b5995d6b28b64074af629d2f7fc923f81f097e22945e431aeb09a9fcae790334027f5f944c9238dcd413725d5a723ed6317592fd9b2945745e71719819abd9f584a271a6ee1253768906902599458dd74f82f4a29be454c046e62b5aba84c871129ff60a31ba71761c5)
(pk 9 32 0x64ef5073fed8b7c60fed64a5b02100d531bbdf4eb729f09e4236d64abf59b579fc6e5afde0ec361711571684dbd34d52884998e6196a0e17aec057e0953fb01d29ec8a31afc042f7a78d26bf2d81dfc47b70b80ef78a7a83464cfec1aecf5ef63784f63532a7370b664f58af5255d85ea9ba602bf01804a7f67903aa6bf1bba61e8fd767f6bb4a711fda8c58ef234cfc42ef528ec9ed4e07f3988fe658398a3c9584539ee13983ba6626139d991cb385f65aeeec198abc8e95be5767ff64993486335074f36ba62f36a9dd3f780f6b6c81a47126d330ab7235eeb4dcd6e7a77929e366378c58c7a030df76af95f0a5502b5f18b3d774458384e29be5b3cba60761f9c4e318c667e2f7bd7ac710fd6996581b7d2601b084944cdd607718033de3f79c8fb67894e216c6c02e73ea9e2d26718f76cdbeba6ee49a16b6e12388bc1a53a76e6ded539f9cc219306c48e17874ab16a76d79d9395d4b8e1ea5dd7211f1db4c20fcc2d5f9eac4383fc92178df1cfe13bcf4e3df848a73a2d57c9e795b9ccd1833776d85b69bbe70392be596eabc5d6e5b2b59fc6f7b9f)))
(br 151
(br 126
(pk 8 27 0x7104f993cc8066d27931e68126708345c4f10757d86fe056826a639b8247f17db80fa28961363f7f68a3703d3a7c610133352d86f9f789895e26e99900bd1b88f32228dcd778adcf50478c5838651eeb96c6f114c79f2098a9391cd73d1bf0b497fbce485eaf95faf47a6b1b931898ee2af8459361a6a849e49db9eb4504b0ce224a7fdb749af613a939e41c5cccb938e1792f2aaa0cf47e6870774c8e59498dd5d5bab9cd165125ea4e02719b484d3e9a597b68a931b8046e9363b225183a7338f7339c135e27ab96462574d091efc194d2cd69b85a739c6d17098f3fca183332dc5abac3ef22daf287c5ba7d3de8ef67395c571e5ce02f7b1d5d78cd1f67cf1c32888f95be4cd50653f10e331aaf109abd3e02c373121b84bdef64b8d934e7636c3d9ff)
(br 119
(pk 8 29 0x2692d2a56ab7f46e41352ab9585aeca209c217ff38cff715396ef63f3c64c4b03f12fe96deb75425153a4c2ec3473a242cf2f94607ee6f460fda3f50d151dd84ba271aaca2715ba4c2f1c6687fb27a827d85db44e26a934ac7a8c3f735900527853e176cabc26abcb105d173f79d107f16f525e959c46af561b984e5938a569bfe933ff747a8108f28e8811fdab94b63ec99ee2822f68c93324cd3eb14dcc0dea937182dabb90b7d62dca7bf45ef4ddf30b3249c66f8839fe119062caeff5db350a7c2e23cb19f28975e4d2bbfe9361ba6129aa3eb8d96174f817b0fb863edd1f6dcff37b1)
(br 161
(br 88
(pk 7 27 0x1984ce5020d5d90326aca3e13bfd69947924856ce33fc8de56275cf183b0b40d5b3651e63e5ad271ab5cf57d1c6502c64c593c577d7338c7efe45b94dc8b3de23e2b70fff7add34e33213b944824fe621ffb3c647e5be56e738dc2ef108a3)
(pk 9 30 0xeb8e28ccc66331fef964b778892de6803629c6afa6ad3011bf94ebf33e4ae4f012060184e17a69fd34497d4e5f788c5c4bba0fc24f795f7f0cf944d56e65111e3f80d348f8337caefa1723d3727278087de098567c88827c3e3a3164f6f85d93b43a68de42d6619a85fc23e2729927d2c9b481094581b99c5ef7b2dd74f196dedbe13259c448fee31f826dcc8ff863e7977419125104a3965869aa15d92f736b8e2bf8e1731c90b31bde21bded8bd719d7c17850b9905d198294f9e6f796980aeccd96f9352c9f424b15169291b992f0bc7ff8d4fa5b7b61808c7f6df120ba30371413e27b3782733b7626c916ccdc13c4426eee1a24aeb8fd5f59b619655d5091c141f87f16338d6c9ae13306c9aee726be3fa1ff2834d709d74e4abe479a0fd6cf901eb897a2cef616897a168648fc688abe6b27becda9384d4d99350e3352f59b12f7d1aac8df424d37137878e23e298a45ef89c7446549d878fba7c9d702725368fff315be8cc7745c905232dfb37c9e195705618169398a692be4710ac57fff107))
(pk 8 26 0x143d17fb2f4d0463e0e5b1ecf849428cfeb7398535d7622c0b10a7ec6213867caeffa306226e47990c987eeac320ad868264e2e31cc4458597ba27cef9543e888564e055762a56ff0badd2d8ae6c6d7643e95a347daf46379de0223d8164dabae8b2c44641583a6804f1b08895d2162936bb578d79f28d4a2073731b19413948c1af7bdd34d73beac0149e0581cd41fe360ad1a2607a8571e85bde2c85a5b4d7bd5e510980c1af2889deab5a695a3576cb1bc6e41620d53d7ba68d44cf25935c64031e30b544039f187945c6b86789260328a7c2eb77aec8648cb2e52582496f40e0980cd58dffb3))))
(br 159
(br 126
(br 102
(pk 8 25 0x638935099b480638e692f6c9a284bf89240ea830af83616c92f05712dfe278e369f3075f57a2c6378ac2ee05ad0e129581cd51e88516ed15f0cf177719bc4043a13c2e6bf5bc01f1af08a0ad6f4ad5f16a7cc1abc28aa135792dcc153eb7ef3454ac85a8b07554570a2be38b6f16399a2b309988aef0e4b783073075064d2490551789396cb450392fad502ed5785ddce0067f3509b90744b85a4bdb20bf94da44bc1d422495419ced0e8b53e8b5795df44adf412e72ba2ddd)
(pk 9 37 0x96e0c152b35d43cac36d7bd5e7f2aa7d5f2baafa7a4c10e17701264f2d7521733fa4d5fc6caf93487100f9586c6db527a1c713062403579fc4d2e9b0ca0c571992f9457c36d49f8cc92b64d49c424fd2702ff7b6c5825ce42d5b80eaf91b5d6195dda932fc8b02ea9aa4c24d8426d1265d09262ee57c847bc21edc02738496ee42d8d829c5c80e5bb51b9e9cd2729c6e7a8db4c6633117b96d6e73afc2eea14fabca7908aef7e1904b4c83cc66bf4fa9d42b4d6eaf64e38149613579b4ede10238e5d9bc4b1bf551a0226d04033f820154cad5365875d45ba602da4ae4f1c95c8441303c7b73ceda2ee6d6d2dd6dfb3083b8eafaa0c492d1586da9324e2d6e3bc1dc24f4afde330e99295adede197b84c4935e5793707ec935bb6924c0e9aac6cafb91bc25833251f4d2bc289209179876cb79ff112d6f30f552b5a65b2fcf50404aa126130dfa6aba6617a9f7f696d52ddb9e3820566e379ee5b0af20eabcabd631b396196cd5eeba3db4389a497ba6e3715b8e7454f806931c8066d20293c2104776c720edd7d))
(br 158
(pk 9 27 0x16f4b18c39b7abcd52cdc25b5e64add5259916f099ba1f12de8a6527115f8d4eee96666e0ae6dd67a75426e6d6be01aec371a24de981a29a17aadcf1dfee4777f7e2937c69782f5a6c5617d29cc57bd5f4b54189769b09c85e3225f4cd74d5584f68d414224f0b9c5fd6160c64d7098d599ca336a6fb1866bdef225eb2357b19992c86ee40bcb2feb143ac27b699c82d3950622bf1204fb3192f0ea7c14aac26613035d32c99a30ca1f1df7e795a268a5db8cd73c80664bde593ddb3aa36ebc4c15bac8ac535d8cbead38284a7cf4d4053176d86de355d856351d09df877e0caae8b0a7d5e25b329c742a825f70dbc13629aed8e5e4445930eda6835b45cd84cd57661af2bfadd14d16df75315dfe09a71151e1bcacaadf056d9bc26b566ab744f67be89a934b2c2d39a70cb2480cc5eb314faafdd842e9f04b7bad76530748a19116bc4b5bde9b41662fde7a17c72bbfcbb3d4f88b5dc66da407c515c9fbe25d78f5e4e984be94fd61b9efc93ea8ac397d1bcf4d459c5db0cc2ea723d3fd14561d3d5f88a03e082bda466bb2a9eabc1a0ac112c744cea8b227981)
(br 166
(pk 8 20 0x6d06853e874ce567ac0c09ed5782ef81a9e0687414ccfa7a28317075ba9f3331db82480e11d3dae6135a65b55a9cc8f7d3141eda4c25ec608b36d50b9863542757fc9592d3fba3ffd6ba3088e0c3704facdda71172c4bd86933da583390981073c7566be06b768a115d84decf2c24afd4747ab262836db693fcaa1d08abdb414cd8d92bf55b9eb08c3ea5067b3d35c076c26b227c5cde32cc68d116566f993078da9c2635f67aeb36949b6fc4daa1bcf6136aa99e34e6fdb9d332c9ce9bc9bf26dbaf95fa136f14e9a4d818393e62b1b6f744b22d8fd5d6c9)
(br 102
(br 100
(pk 7 26 0xdab7a682bc708aeb31a85e49582d155cb1b6d14dedd34816abb9a2cd52b31a854e7397849256571d154ae0e57c2895e0c5dc388bc033f98edb2165e24968ae99c6074d074490dde4e4ab5dc7f36ab82b6936baeba0e9552122ede9f117de2ae13d99b9bacf49679af)
(pk 9 24 0x4aca760cfe3900aa6db4f84c2fb1e61cb0996fe6137078eae4aefc61a732c2b3c95ebe30634291eaa09d78158715d603b688d13828f3d8b7365e45d7ce20722e5abb10b6a1301db586248f6a64ad53c504cda72a60233d64add6328d47b6b91d0a654c5d1f3e65a7c074f89f4165cb46e636d091244816f67bc8d1ee17b2da7d15849eafa570227c0d783a4116c6ec606c1d20be83b9612af95985de6d54d17b65abcde45013ee9caa01cef41094d7b6d31c35a84c8d968f7e1c5256071b915d63783a117158f3e4ac298ac71f2be4f9a84d86a7cbc0d874039a4a7c72591b841437cb01d4e1347b0808dc151761089bfda5b58ad14f2098b47c959bebb865e0e3eba1770efc374d9607351ba2d4e3bf684c00d5d85cc083ae4c1e38832b2cabc6f7d22d2585dd56e6969cb6426eb050cb9d8c42d1ccb42ee8b41584c36f257ef09df813abb084c57c31b950624d5351f04e0c5777b1c73ef2ecde2bec8e70b8db3))
(pk 9 34 0x358be8a56e9b2757c7d1786b2b7bef9bf168abba2a9f714aea2cdd77e0916c2375fb89876c02d8b39f0625682af5f95e05d7ccc2b7992a70b285e368f9c40e47fa9de31b2cd7a268bec8faf8034b53f09ecf753017aabdb21215cc979557693bf0a42c19c5d303b2730b9d5e3bf99b59237442af8489a59c580f2b6e8c26df4583394ae2d5f097b016e93c741d369e9ae0272c5216f449ebf1b8c912af2bbd82ef89cdd1835d4af1d6f47955d6db2df8aaf9f13f8e0a576ded51de59a11b648339c227124b9b6ab752b1cef8fe9eaf36abc9544f0e906be1cf472480ee2747acdbec6f04ee6908de396a15ea4871e2c4fa161a7c6ee36fa6575c5d130e2afdd66eddb6a806127f719858dcd22cda1ca163362761a2d216b0671c2af19e095d60c1cc2aedaa31854f9c63798de3b740becf7429a2e13481bd7ccf7d8a62b1b060923a7476dcbda682b095c9ea1b732c11015275bbfafc258e3236a4ca6931bf7827e6aeaddb6122493cabf16a1c2217925ec6172e25bb8cc334b79f1ce4e7b4ff10ef00bdc5b1372f5767f1927fac3ddb4eea865c6bf29d7ebb3fb05d527b895d372dd5cdff67b4fed9d1f578a6cd5)))))
(br 161
(br 123
(br 157
(pk 9 26 0xe035fce5ef79c8b6938092f09e6199fca2c9c97a93b151f5bf31fe56734bb496ab54656c5706ceac6847664bc17bc606d96f7257f42761a3e42c96f78fdb6bb729c9de9b1ee4dbd51ac57f8099096da3e53025ee4bca202ea85d1bb5e7229d56db2760dbaaf9f516b7dfeb78f3247e581b097f49b1369ec53bde746c8478def8f1982f1fbc6c6bb07e96afa3e183117929b07ec6aeb155f47eed21996d853730f8a1d2d336638451f85d97a3eafbd4f572b33905ffd8b7ed209a6ed2173962896f2634ed24b583334a18e5a4a47e0deaff0bb14a6250bb088b4924598c6694e5bb6e3699bfd863f92a5ed960d1f96f304b176cc20dbd23ce6dbc5eb03f3aac603345ddd8a63cacc74b06bcefeb6c2587e0ecd6e484c8453375576b763a4277bfa4b3947de9ae5bc2e90a84e4b7b1466c02f7c22a3ee678d99cff80d8dc3b49085c65b6b747d97b277fabec5298cc1b75b5)
(br 205
(pk 8 21 0x399581f6096c9e2833d6bb16397d8cdee8e6dc7b8b712ba85d63a72866cb6978245e513fb74c3a10456891a60cf6fa60d3c4556bb1f9cd2d353902b7097ef2f1c1938bac75184d87178d1f69a938e89b7795fbbf67bcb0cdb2f9969bd32d2b96ffb14461130646e29a0fde9e3da78ffcae73cb16c26bb0273841ecb58328b0897b909628880aedd755b2d6fef097cddc4b66ee3f0125aacae1708199126af79a96ede352292b2d1eab0647fee48360bbbf8c9bbb16ec9a4d25e6a2016f9af9c32262d16d78c8d36096b447edd09b944f6a476cbfdcde812738ac779c8edcc5eb63)
(br 175
(pk 8 16 0x6ff8c95f5c738b1d7bc6b453960c07c9653c72345cf1b0b2efd9352f258cdff8af8eade1457c263c6bd8e88a31e109b068fbdc1466fd4f1b33944218b57445e3e0c154222bc56111630892b02dd18f681de4f29cb6f0cbf9c99084e4692e938cfac32e4f7de5bc4b70b47ecc2160c8ac63a5e46f398ecc0ec58c8e51aba9bbe33c2223aec6e4915cac7291da6ff0fc2ec507f84a2ebf6e23dac9ed185cc95b8c9afb74345eaf792f00c73e7db)
(pk 8 33 0x39ac947da342f00cfe03993ce1a72f78223196e46df7a9178fede3b4c47b67208bf822c5f1bedb6e6f1b92b73325390962cc1b6db70b7cdf8b4f782094f11231f934422978df2343e45671390bb1f741217b998c94034d068dbb83bce23ed01dc867c604f67b241abead578c7d13bae9b0944787c87d2b10fbc6dac678c95d70cb1817bd688dbc93d6105ec5f60bde37bc0325f832beb445767feb6725e71ae076dfbcb398648975fd9c8076a6823e7197bc72071906b180e53392f5966b8991a457ee11dfef61f826f5b66df38f5cad81cdb4629b2c652ceeee7d61c925ad91b1b0b03f09cb2c30980ad8045e9af1a3cf5d7f6e6cbbb064b6ffdac2c1a9381d8ac3230579db71a9a6badcf466c1d11798a397ece24b255a61963097bccb134844bf7ab))))
(br 87
(pk 5 13 0x66dae60768a95bdc9780ee4d76f95decd0fe7)
(br 119
(pk 9 34 0x352d9689b490fb941a6b9fea83f6c501a5161b20da2bfa6b9c536baa16aa98ddb24a5aa5927874e70108fa92af66643e06c6f36fcb6d53bb06e6a0dd769581bf50d62adf6aad35ed21b8d4cffc6f2ef979b0b542dc5be4b2616ff36a162bc56e1739f6aa0cda22eee728c4df6178fa6dc3eac51afb666b73defb8c591c51b344873fb0956ab87d1a959158de7bea81b0889fe2633da6c8ffca42f73373641cb39405ec966baa6e6cc60deb3d45aa3da56f105ecb5708cea0c31904b55cd85ce56c1d06c217eae305fac2215e6be48d160d7b737e26ea2dd778ef9f38a107091bd806c56d46e5838e4ccc60ef2b2f035293d34b6f5f3819b0c8ee65aaff47f0abe826172b19ea3a179e32d157c53e6de70360e893d53cff9a3fe6b0b9bdf8997db9d530fb7bf5c9a5dff9bc22082c7caf79cef89b845caeb2f3184463df095ba53fc2fd675e2bd)
(br 85
(pk 0 0 0x0)
(br 69
(pk 0 0 0x0)
(br 81
(pk 6 13 0xffae91f1611509ef9585ef098d2d3379d8e2493ffa8faf547115b91979b8995d1b5efaeb98fdffd5)
(br 171
(pk 9 24 0x2424adc10e50863ea84eaff35bab822cc2e190c8215272c8484ebf10b22b9a4de118c17a163b48dc4926613b9863e7506d140be6e0adc353f9a08451f65eaf8de7d05ee637847dcc343e611730db985984f831371d8465c98715b63e9cef977ba2ba3c5b06b31f6a613352ec5c6e20f3164fa6a176304cd612684c96f3f7ff83af16298c4feee077ffc64586ffe29aa68e722b8fdd739fbdee176df58c754dcde139c478effa698f42df79db611f53d542ff0908bf51f8fbbe9aff1d0bb145739fae11855fc56e077d774d52adb75fb15364e0db47eaeb05924e70cb92ec74a9ac92f4d0cda9775357ca9fa953472a7d536c4e35f18037259007370832f5c7099ab7459db79c97b069a9e6360fc0ff85a641fcd8f23fd41fff4e7179818d535906410fdcdbb8e24968cea6f63df1d537b33aee132eda92d087107989e221bfae33cbc197d5d84c74aeb6faef89780eae6e36e10dd2f6eb2f79c5c4f0385d84ae541a3e29d53505dc9fc6e9a1f84bafd67b35038061384cc64bc8e33da5962a68fbd6c2f5ffe5)
(pk 7 16 0x358e417b88aca261f6f706b7ce6681ad705c5dc8b72f9c217b5f431f0fa56ea95c18428d030f8ae04da8246d2491a95fb32f1bfd5d49c0d968a2c8b278c9070b99172b35c3a6d7f308858efb237ce11f5))))))))
(br 123
(pk 8 23 0x873e30a696e60d6c91b9ef43548b6dabe5727806c3755f2b77af9ceae4e2a6f769fc4b097a5bd3a72179c4b4addec37cabee6d46a72ccfea8813b7ec27e2f5d75cd8330312f95b85ec538a7c63dd13fd4ffd930ed9ffca5befabe3fdb5853e06dbeb77a17737b9aeafb2ca2cc6d8b47c7bffef1d5c2b71eb19f4d76d9c5bef77cb95c89f62807ef619fdf27d1cd87c9c2da4d523ab987422bf2986c3ec571f987d48fdf07314ccdf0727bd7ce451e3357372eb30ed99)
(br 119
(pk 8 28 0xe502755e8e20e7b027f306e738c17891d00b6e793e6ffedb00b1bc43f00e2e9f31bc65678b2dd69e02feb729cb6dd550b065726c3f7acb039c6b7aa8e7976e2bfc871bd9fdca60c4b6f3c247b17dc54c74c63735db59ef948738b6d2100f360b53fcaecb609c5ca0d35ddddf2f70fd90671b09ef7f839ab32d86a3f03768a67792d8636955ef7a6a7172ff8e5aef33d83636ffb8d9393fd465eddc550f9c0ffd4f58bdf)
(pk 8 26 0xec125ebf0935d7639da729fee53bcc9b7d9f4aa7bf58b01dec8bda7da467344f633bbd14c501e2d76030c332cd76c9369af3e19c9c66bbe63d44fe711de7db0d7c710b65ffecf7baddcda2b6e54fea363e199cffadcef6d87e4a0ac5bffe68bd8c6171fadeff42d8aaf9988f65fcac321f06a2b1863b7e6383e3df2bcc66c922c1b2fcde334a5bdde2dfca21664bddb7d30e968bd835365bf27077e38bc73979978ebdec35b8577604ff9e2e49eb70fd84d5e764e556ecf815813b2bf039cb3c2ffe351fb74e99b79bdc8afde6186825cc0187fb4ef04b900e2f281b9387d1bd9cf825e223b97bf6cc8042d9484ef0699a7ffce43f25bba4f587c4567f857e2f767b6fac0cb0794741b99b7add3e4a8fbdef98e0fdabdb9bacf23573b6de7f57acb)))))))
(br 106
(br 151
(pk 9 38 0x22c40c073a316afe2c2c96e4a5e4b4be6d26480e087594adbeddf75d9ae0209edca7178cd97873d19cb3fd14eb6825bb80e4beba6eed511cdc85820b8b3096e8270ab7614fb124c7162c0c9553616c92a4e6ba6a9ebd8dd4fa29ee26ee22fbb3a9385e373d5b84edd052169f75fde0553a7e177c809f5964add019d114e261217b992f33b1197ae1725057f5f2cf12ee9e7fc04e0e17ff9c70c498925e620a11330bcf78db7dc675c5b1118914e3a14b82704e258988ac48639fda85d735c640bdcce300d8ff8cf22ee93e7898a8576c36a7a790919f730ffd1927a6b6e7fd3bf8d5cc65eebaebb7b312284c43c385ccf8b610508bc4cc19114c67cca4acb256146bd104392c65cf08b16f13327f0e78888f11b4b311c6e4c3388bbb4e7bba6f9788869414114f3c9c638edccf125bbb4553efa301a7a0774d993d2e1701f08c5a84b6211738b217aecd70a4af967bae039921bfa47e5)
(br 143
(pk 9 26 0xc422915b92167f3bc866b944cec14ac8e71834640a9dcc00c4fef618c7a6f40edf2b964a24bc995da98e9b45388069354d4973727f03f9c627b1063da738c16c4e2d5349a3897a4a9d7e64f78ce1c7462c8e2423abb3b37b1efd12342b24a7ebb35c642496728adce88919fda5d42f3b0c0749a92b7016db9014c6f78159c5bae64890a2c9a2b72b4b4cca2f7b392ba10e8abc580c072dbfa66a188473e76184b6dc58704efe9cb0b017cd380196d6ec264c9b20d76c2c24a2c3508a483b97f04e666b95407f3a5efda87ac36e1c86b09160ec46645737c985ce5ff5929ccf7ae31f66e3881c1795c4d7619acba232d40700ce3239caece26b865116c979ae4a0d3d2390c262c892883b86022cb11ae2f5dd380ff22a8922de1c13ec019a81ce584f273986cdf2f6517fff)
(br 85
(pk 7 31 0x1049788a1d339cbfde2632ab3d81aace35da0b7c22ebb2f0bf692edf78b3d497f98c22eb85eb6db39a7e6e73466d0a931cee65f0bf3e116dce6114156cb22fa4c1d9f2dd268c16c8a4b593bd496799240de70bdd34b8dd269f0920edfb31591eeb3331aed042f6fb3c1426114991b6c5ff719)
(br 155
(br 157
(pk 6 22 0x14403bf66f76fb08cf3c94a4fd12df566ba84bba98cd9c5765ba2451d163dd4f9ff7e1cd9e7d6a22a3a7dbf6fb432b66d718cfec5b7116c97bfdb)
(pk 9 24 0x733cf4ee514c637acb2dea76d944622738c12e2ebdf83349b4c5bc2cb72939e4721bad69ba2a74b3ce6233262d826fc24a939c609edd69944a4ed897cdb7526b216c27728924f6fb3688db7dfd4c4adc4525998b75d11f50f7c43a98e2b25244953bac5b74497a35cdba695aa6337bb617e4d18f60da4bdd6ef79e8ccb6eb293edef4b53aa6c2f04a4bce67a4c2723b032ded0c79e62792bbd17d5408deb9f469223f6f38c827f7b97aa075d1fa3b68d8582a5dbe7f28867de95806dff1f2b9aa68e432167bffc033031bb9a289c4b552c89646c2d5321aba2589cb3ba14dfe7385dd73dd953e6723eb1d7a2dfed38a4c71235b1d3a4a5c7d12937bd4e0188cf1b0b2bffed1944c64736276d1952ccf7e2fe3f9243fd2f686ee13234bf2b1195b4c649a197c1976aa68e71f3b51d7f6ab25954eb66cf5f822bcdbcf6ebcb3dad98588df06a37596f5b3120679c5e7c73da649599d85962bb315d890315dfc579f5f821c24ffa5c477b79c819fcafca2dffe4721bbb8ca7cce24964938a5dcbef37))
(br 159
(br 91
(pk 9 27 0x6ddbe5cbde742d49d9258693441b51b9b519ee608b81bca3771c91cd11d3db6fa4dc639fc4e76e2ca4f08e5dab3e1936af2b2409f955c636577f0bc6ab25ff9c59e53a6cbf79b62ee35f719242e5a352c9140886999724ce4e32169e4b2f784b6a570d4418cb6ba60338825904e76b53e8045ea498ddf85dc0bdf44c2bbeb69b8ae64577104391ff92d25c8aeb47c8b885eec921325d920cafbfe26dcea4aec2608f596964ec10e85dcc5349fce7975bbdc5e4bcf8a773618748a6364184c492c9209d925a286896ffb0bfbceae1d30d4fb909db1ff4931b7d47dee9739098966e6bca36f2aba02bf094fadcae45ed50ddf7cdb2168de84788e9c3ab7efbc446e78d9085d60a558b619655d4f8979b581aa69f011146ebf124b0c4eae32fbf1b5270d109d86e982a565bb9f4574b745134b02c492c0db551062bc5a527aeff9d62e5f85bf7c5b88aefbdcb8408f44ae375fa7d864c1c499ce8b5767)
(pk 9 28 0x2eeb7a842e7395c34ce5bf2ceb2fd56676525aa96fdf1adbac3e42c0d56725bdbad61f6f9563e00cff89361eb5011d1962c25c05d61a01964833e4f8eed92ba727e3c0ecad2e32f65e0cfbac3796a9c37461ab979918496c9b758dc0882b78752e59f67a450db114d50434cf9e81b6f9b7964fb292d428b39afcbf9f115968b19d94751ea72ffac8c95f2a5bee00f6f2282299fff6845cb47b9b2a9f4f4ff2f96f7792f6ebf0684def1a33b6de29691f3e1d7bb7dcc441d6d88ac610d7f8dc42d15b94e69795c41b0fadda89b39718f79f45b94ae5900f6c35ff7280b6de738c030436f35c6dfbaa91f6736fade23accac9c6eaa266199e5a7b88b189592bfea42e6ccad5b6a73c444ce134b582eb114293e22adef71923559efb6135382d1a7634992d1f2ab6dec042e2294fd6a996f9f27f947f656c125a9ded53df09b505a2eb016b2b2588a7acb54c9b47cb423d1))
(br 123
(pk 9 33 0x2280a390c8cef7ed232b80ee32b633c60463db107acd7a76796f2990c0533cacdb9ea4bdc86eb22b526d1e6daa96e5b9f36c29da86aa0b1a924326d1e22b95fe2a92811df3ea9bad56e6eba5a4bc8de84c221c97bb5bee565a5c20b53d3562b19f1bde59251aa598cef5d90f6b2cca8f8b6143df79c42f21b2c0465af4e7bc79d6cb243253da7071bed4b756351325db54ca71bcf6e1930b1b32bdd0422a4c7822417b95c6441198fe63dcfa0a8fbae435592d3ed9beda8ce73ecc01383ec6734ec37fba6024b413bd5347c039eeb0f59d9e5b79d96bb6f92915caab73230575c2611fe88c46456d03a3dfec24d843473e4fadcae0701c300898072c43e66d888224fa3f7157b52e4a4da3caa5b618d5397ceb919368f6f96f3eeb539d7c2972de1423ec2aca36f14d96289151b6b9897ee8d1288bce9793)
(pk 8 34 0x3943a0752e32d553a729d6d491ec7c6d7b3e53df9cae22baa97e4753b94e32896497ed98272ed6b8085cadb2d866924bc1a2f25c64f4dc216820e1efb8f65dfdcf09f65e8b088061d7aa772ff2c8f549da072f878b9614125d3ee9bc42493c2ec27f7295c25a9e73722edca7599fb2dae9773014acef52585906eee437553f6d92e5f25d6c5bc2c37bb099b7ce2dfb83bca1ebce2f7f0bed4b2216b72c9ae2f9ed382cba6d4741c4fa0e586b9de82a4883cc6ecfeb1b5ea92cf4adcd6ec2cef54d561321964d576f396c49145db538a5c075076bad2d1073cd53f5da5ce2592285f28df8b7b7ecf67bda6d6a5b6dc98db027f9cacede140a2f822cac64aaa34e330b077319336d6fdbd9635cf1cbd75a3)))))))
(br 100
(br 107
(br 157
(pk 8 29 0x18e23eaecc653346853ff1d3da605896da9d8e6a909b7ec74f7cbe2c7adaf7aed960168b5507e076494d522ffcab5d15f275b825b54ec2c0e1fb1d29c65d988391ce33c8dc248496d7e77f3190bdd665077dcf73f469995432fdb16125edccfe95ff98332eb42f1fb6cda965468b1645fbdb647eb4970831c1e68d0c657d98ffe9f8c195f74ac35463ffaab0b6e841e4451dff331c662bb6d2be131c7eb77b93c94eb25e6adc330bfd5ddd688566d8e65c688a07c9537845a49b7dc8bcbc8bb72b67e0bd289727729f)
(pk 9 30 0x2446ebabcdc2214c61d3d859afb19cf3ae1f82b3f09cc8d5f83fc71888995967961c6f058b661871d82cce34fd42b775def5d11b428b658be115525734cb9f292f62fb991797b3caee1d35286316a70671784971c8d22bdc8b959164bccc2371167a7cc2c6ecbd93a7d769597dc824c51a977575eec38d7047b9592d6e455253e0d59b5740d93f05963d0137aac2ee42cc1c1bacc131c7089ed8f1a2fafcdc378b36f3c1de660dcd997e61fda519494229fa357e5a516f7050ebdd3ca865da352aabd56663522d83442cefc66b6c401ec8c3b33789695c6a159695b3a71ea50c4ddcc638735c53578c71c14d52d0921bd5542961b6fcd5985e07dd51bd426c9bcee154ae6f3f0dc210b10216647277d904cd29cc981b523610395df78115e6ea7f622c0a058b991787195f9aa561254ef69fca92a5fff))
(br 119
(br 117
(pk 8 24 0x3fc8c476b0a787011fec76486235ac041d9e553fcbe6d470be3f18db172f9188e85f2335e9c14c101d4fff34c118ff8bef96786f6b0eca8959acbcc5eecb7f874143fa116cef0391c3f017bb0ecb0ea0a773dd3e5acceb49f0bd543a9a45ab8858ca3acbd3b82bff156dc4fb319fff0f8c5348d6e3bffe349affeb94ef756954ff414fc224f633ff3de95f26ca9f2ca7a574691c221795ac59794e3a0bd051623cf057ffb)
(br 113
(pk 8 23 0x5732b2c066b38233e55154bec0b0de2c0d25d246705e7a3aa775a09370e56dacf920fb0ab1662b5b6abaec394c339bbdb8c1222d4ecb6385ed876d54f8ab6b4d6189c6602da4abe552b6d78d8adb5ec96b6d3f9c613b6db2a490b4583b9787e7ba08b5bdbb17cc2c5ed9742234c6c46491ce37bb5b6df2cb75a31e9345305e3aaaa719fae2dcfabca7b5b2c1df60131463dd9105876c91a9cc5968b63ff)
(br 101
(pk 5 18 0x116cd5d32a7e8d4d2b7d9cb3cebf9318be1d614a99caaa1)
(br 153
(pk 5 15 0x395c028c8e57f641d626357997b5be441d6a4c3f0bdb64f)
(br 86
(pk 7 20 0x1a84172c32301073c93e6e5acc7d8e48257731bbaabb0961ffa0bc2355c198abde981ed12b0391aaa1d577b7c8af5d4fd9e7247d6c2dd682557c9fe6e433ae9ca712256c462825b3d0575da9fe65d383e7fe1c60d9dac13827fb9d269dfdeb7149572afb92bad)
(pk 9 44 0x15e1ab9d8a5581bae95abea981d8607d42c231f7bac153eaf4ddd9661a8415971bb447087188926139f067101e695e5098e1ccc96fe2bd8dacc32551a7bd1b87da7118e0c636b123115d056be7fe45c9b6c6620bd5ac7b8303a6b45057cb6d5a93d908273336a65e62c25b4fcd76781d769aaf7a43ff098f7655a936d8e95bee3456271b695f7a8c9a9e18c62cc147107ff307846b26cb5adef46be677046abb0a855f57424ed7545354c7392d6346b518de8b666822bdac1397fe4ad1883ee4f56be69c75f05fe3fc75041556f9538c6d7ec1cf2d9a56cf579c62c675f19919c6bb21be55f75ed631a168539f18eba9bbe3da08ab3b806b5aba71a553ec29aa105eeb6150ad23f002c4242f3d01d044bdfffd3ecf2abe5ee60d18cbb47796d4e46ebb9be4dc11ac521073d26c25d721b3c6537ff2abe5ee9ff7a4db657eb437af22f7c0a026a0ed3983c2daf7a4db6ad7ba35f33bb92d65aeba414ee8bb7))))))
(br 143
(pk 7 25 0x61ed6649f31038358e4b32bd3fb091607f607e72653f91a24deb749b68758497aee6bf00b183acc66e672d4666e33af0cdbe55e07c5795834ca7beb954153f397bd9c5fed2a994d967573538a9ca48ebd8cfe4da0fd6720ac12db069f1540baeb580e97fc5259ad637df)
(br 151
(pk 8 27 0x5b379bfaf4e326f35c44190ad186731a717eeca709db88d1611315b9ae08c516f41fe9cce1ca14d83f194de11018326be1d0c32a3cb0669cf423ee19f5f080333a50d42b50fc8649a2f62214d923509ae0a4317d555e1e9bdf2c357871b1672da68cdae4317ca7f66aef7308d431101c7e7f22daaba08b8c37b2806ab75c8ba70bc67ef14f1625874ddf066bc229f8cbf7dde056ac723a699c3780f3cad35134b2768a7f0fcda4e30bc25ef61a68f5de04b3a3806651be7c0575cb7a7129f5593e0e0255951992a852b4a8c6cdeab3d3bc678765352584df2c232b39559ee60aafff)
(pk 9 34 0x2ba14e54d5ff3e61b38158a68f9a98c452b4595d1ac6c964f9881d86110fd34048f646b4ed974d3870ea92bb4b4c3a32a896b2f0f82b0eeffec7a60560461ffd040849b1c888234ab04b4b6d5d628f95f1d0964e4f37a5670fab9067cc76a4f8092ce486a76702bebb302b12d9b2d28c762c6c8e1f99d82a711f5dff84ad254abaefff635195da7ef673935fdb24637d08459696391caa8f87ec9cae2bb38563383e314d937aecc534fc4ac530e90db6158c555d719eccf88ac44952aa1f712ac5840ea745b6c3792c86a77b98c951a34221f97c1d3361cae1fa35d7df0a119317b0af0e61e7c73864b0e8be6b8a75e6fe783fb362021f9059fcc735738a54e534265565a35c3e463731a9c2bc852b870f55d0dd7187ff4bba6ce1f02113289602630561132957042bb8d28f90ce72d661d08996bc679e29a7ef7d632bd81d4ec24a4d96d3e75889ec977c3aa119810af9)))))
(br 151
(pk 8 28 0x3a23232e2c1c859e46f238b3694780b0e3738e4c8b7f32c29f47741f80c731ffbc7bdd4589003138bc71850dfca9a7292cd65f7d42c36c85c6cbd23288dcd7057c8c864f4de9f0b8be0ba56e8be55e6c8105f608ae761a5db22638ce7674a88daff9fe9fc711e10224bcc9c7f16373ddaa85baff4f813d91afcc64118f046bd939ef3ec25a62282a4cb2532887a22c2a4bc6ab25866347ecb1838b117e435ca65f4ad18e9944d738c655659469324c7fec3bf6409044602317ee7188a677f79a85b2ff010868c97bfa93469de4a8f88a02a2fe39954d72c999abd96d26cb38d1e1c4bec99d871b87e939a11fdce697fbc23bd4b52b6eb2df24fb5e5f50de5685c8a67617b866dd8fd7)
(br 117
(pk 6 29 0x82f52b7b525f21d2d964866b9873f278e587975bab5e70391afdeeaf08a5f75cff32c2d358e3d1105)
(br 155
(pk 9 30 0x12ba25bba235cbe7a5b21a3df2d21c77e9396ee0190b4fc6a144f32327e4e396989c5bdb75c6d351b9077d7ef72d12cbaea4edb0b97f879432dba14d04e9ad96fcb8d5833a28cb69f82a6b1d2e08ae8ed02b2d195e5f04ecb09b66b9c657ffe23db2cdfd6ea84e77b6d91a6dbd33157e32db438be325af85b5ba02e0d8549d3f2aa7d5e59ff22cc1da7be8c5917d3cdbef3dedaffbf1ef7aff52717ded172e9379c45ed79dfcdae5c74df5047b4ca2eb96885e1232bf4d79f06736cb34ad9c37c1ba296964d4ce668d14c599f82a7d19eb265b0dd057ec77bd34677f4b84e37f6f28dfda6a42d3f4bb1e56728b9ca38b3f9c63ebb6d2f11645acffd93a7e93569b4cc82a4e8f6eb39ba9e6d4bd2e33bf0cfb9ef65b656b65cd35ec9ea4e677fad325e9fb74e7f5eb)
(br 99
(pk 5 19 0x747a2d5e70fdb526373d22b6cb4ab56ec72d83577d7e5535c2f)
(br 87
(pk 0 0 0x0)
(br 119
(pk 8 30 0xdafe83ba265a37b1048f04828b55e3a358f07f1f39a56dbcee53ffa9eacc95bbc01fd5effd6c309cfea82db7a12f5b3a23a2e19f99fed779dca727f49b6c24b496dc664e4646a56d9985cdab66e7fb68ce3a95b6de717c5e3691ffa3e4a22230bf85ca9e22c3f1d6168a375a6010887585ce9580fa52c8b4b0e1983f79869ee533ad0ad38a4c953e436197d83f503b0b658170723e6e896ccc078b4fedb090fc9fb2074ce511b92ffb0cb4a561179db6594987f2e01b66f6af7c91f1a3d464a23cb4bef8f716e503b02d2ef79d1097b17f0b7493df1b9291a2f6f2def647cb91b65b67f31b2d3f0bf852b6e569ffb246ef99d2e5a49edbeb4d)
(pk 8 21 0x2b465a5c223bbec18d7982f7a4b12812091b2d27daedb2a93d6ea4a3d2ed4469496179aef38b6f4f7db0e5adf88d7e6e399512fb772549c723f7a96bd9451e3953d8435425b5a95a3a28ec8c2e89c5a8a6d960a924ae55f8f63e343dc2554792f6cbdba3b60cf2caa0dbc7a97eab9765e14a81f2a91a6ae7cac16c9292ec25b65b6a90c0ef3b6cf8f63c65c5ef9cef76637edfd63984c530ba5a4b4bb55785f9f3335ce56ece1048de37bd9792da954ccd76cb94fe12327aebff)))))))))))
(br 109
(br 151
(pk 8 32 0x1a89f378fed4f7d9d53b7310c4c2a02372bd9a747b35734e804ec4a1ea4e73cb14cfe706e1f8edfe019e4cd953ae30cffd2f19886f4154b354e877266b9646ffd3a2669d35d5e595083b0dfe9e4979d17a73bfe3e61c379dd695a653d4155d660e0fe0e9f5585ecaeab98b4f07feab35d6ead1252c39c64bd98873a5974d2e9323886e63f1ed08fea228fb0780e6e289d9ed5e7f2584b983c3b37021b95bed879687fbf83e59e29af5018ccfef3b25d9fc247f1f82b2130f2ee492f4eba26733a7)
(br 156
(br 162
(pk 5 14 0x1837f2b9e992b78e7da4f4fabc2e3791c2adf)
(pk 9 29 0x6c69ce0a65255ba74f500d80b21696b2d2fba2bb2bac9798bf862fe72ebcd3d84d782f3895deada71a6bc8fef7265a59c2e3d5ea20c04e36e92a3e65350ba789d725ff301337b3d3538e283cbfdf1cb6b7d1c6f0a8510d389fdcce886ba34eebb68abc9aca46b8aec2f733afecf59312cf58d4319b100afcb7430a28da60169c653f55ea74702c63ba1aaf01893e6741689c6b4d1ecd3ebb57894e8a94e75fc61e6fb6a3424ba6c33fb50f4faeb8ab6a37acda275158face977f0126c2e9f32d3fba27d9e561519ebcf4016c196eec6cfa3fc42175583cf57fd72fd2b902a9d3e6a9d75ce4de6f80371b994486fe9a8c5c92c8f8aa47be8a4d3eebabd877323d0c27d55f8cac3b31bd48e5eb698e33973a49e4755cd49c9cedf37de65c2352e1b4e9f5bc86af3c8112f0a69e3486eb3ca38af8d731708f7a869cef975d6fa775a92af9e5be2491ed429ea8797e2796efe650d39c6f6d49abc021e29973cc5a574e4e25ba78a44e7aed4991cc830f149bcd4e73c892a8e206a95a60f25e6fa385f14ec5d83d2627dfa9252489c0226435247b94e9a9543bc53894e0f25e64b2d268e79db))
(br 161
(pk 8 28 0x12b70392dfec2eb672b5404029eff61626539d5f00a5e8afc0a8fdeb0e9d234e75b9895bb52f6f3abd732eec63b63da91482bae977f9ea53b025480ffe7f8aa439b62d389440f9ce61e352e1dbd6625e0aa904b175cc3e89e20e61b36d3a3fe1e1d1529e7459c0e47c51e34275944f46f7b0dd05aa2f94a38b69d8e889eee29a846eeaa902415cffe50b5c66c4663702ae2ff7cd0baa0e3754e2934fe9dcbef84ebaa0211f8693b354022750b744b219bed279b4de6a06df8165c09c34d5e8e3218dc97bfa6b8e31bd7ea992f334e8ddfd00c35033dda63ab6fd11ee28edfc1b86725527d7f57c2f568ffbbb476127360e6d20f013d62b9)
(pk 9 34 0x1d64d317582f00f0d99b35abf7f6d60601bd55a10dfc08677f1b80b136545ec4e47dd756c418eb0a8d9297f9acd1f0b8e765ff351fc27de3fdd873b74e90d98fc12b23adfd2c8557e17808932485efe5f8fdb40326a8bc95e1e2bfd76c9ada177455ac36d8ca7f21fa954f2766db0e1e59ab5ef6d83d6f0ab0c775e1fbdbfd768e378c5ef288ddec96ff5f81bb56e6a59dd3273f9b2a46e672ff08cc76ebd0eff0edce0f30e7f294e8ddef0787f35ba0ff34cecc1ec57637cb88ead36b5a111c68b865a4c5feeab0313b248061f854d5b6378383190ee72393c3f0aa35d6addf013d2728afca692d29d6619ffe495ba85ba973fcedb64f1bebe2213ac129afe590bd2602ce275b8065155b7c33dfb53fbb66dbdbc5d74d503a3f424d011fcf5ba7d6fb152338cc96670978bae5932bd03be585bee72fca45334d407fc27893c94476db7103d1f14bf1b25252d5a61a5fd26c6ee8935cefeccd98faedec0edb25c2af69fbd40ef14f6e9b742ad087b2ce37bd54d28674e85e018ec3f75425d35bde90ce72892855b66a931bd7e7191cd719dfe73a3ee10945d5218546f75c94ff35560772cb))))
(br 106
(br 160
(pk 8 30 0x2aa77b7c896d35ac0de63d9ee9dc6c92433252d85b0335ce73a4d7f8541d2e039b9a8a5443fe6cd57330b55064f6fbde042c0c4d5ff0bc0844bd26bfd924a221a925e49224c04cc2f4d673d9e8269d4a5c06bdeb00b24a19a9446ee3fce3c925a5cd0c3e3ed29bb89a593807421c6a407ff4b92f28c58f43a075b96c53e75da5ca28185f354e33c78daa637606f7a4dcd35a1c3ab4d10a7ec9de23d4f219aeaf9ceb712486ee073b02f7af21b8094326fcdacc46ef61d0701049c90d7ac38cc018125ea9a56971b9aa4efc7a9a151b89a5d66a5bc318d09ec04f58726b116c370773352178603dfa87fc5b0512cd7cb456066d2021d1689b92f7f403a7135ebc9440d16d6f2e016df50be46e933c9d89c012512b34eb0bfefc76606d486370fbe70735def53b9)
(br 182
(pk 0 0 0x0)
(br 102
(pk 3 2 0xc9ea907fb)
(br 104
(pk 8 22 0xf3b5a725ee609bfdd192d2e6af8b6f43c5f899326fbcf2334aceae888e674e766b88e08b26afbaeb772454b4fb3a2fa1d7bd3465ef647154a0ad390d4947d49e4d7719164fa2d9e1c5bfb539b8f3a6a3e020d539f496567b2e5394bda4d3eae93f2e8bf91f4f4ccf6e899a545be5d7b5807895fa6a2c3bec979ae797f4b6272de159d0051550e00d037f51d261f7a2ccc94d4eafc1c0e312a766273d9b9e5353e754eb1)
(br 165
(pk 6 23 0x11c7d0dd6b9f4eb9caa429d3d50a9d5f47abbb272166a3209297d1d92a0e2a3eb139cb96fd113a2a07853282b2b54de237744159feb3ad694f)
(pk 9 28 0x1147bb6f9539a92cae5f82fe7730f2cad67908a32e6977bc273d079d66864dc333a296736dae6db111e2c0f79dd309c55626a177f4b49e5cd872a79c073ce21ad6e6a4e7a7d071508ac260eb737952383b92f72a9def95ace24309bc4d51f32adcf247a11e7039e85def2b3ae899c2915615bbc5ef1b9aef90791407876de8f98cef4f8148ac4269294f9d934454983b3b2e317f4b26b986f40b3447229b676321931370ed0cdb6a609e747a713655c6188a90cd719351d937ce4a0a6dcf9dea70ba97c97e7a597bcef3c8ec866a47e627f6fa203fce3bb58f3cace8c6ce311c624632a5a52b732381f3486f95acd4762702078b72612a4b92e98ddef35c4e87654e7f2a48aa6ec92f79c647071567c4a8defccac5d11df580d1d95c9671539676c471d954943dd1525ccf2c31eafc4a4cce3d054243d867580d29914ecce6ddb8eb255f48695a5efdd12399d8327e7054fa0ab1b9a92c479cc52a2b348b48594077ceb71d87a927d25614fba2972ca684ff2c3803e1e512cb040654f534773a29539f2152e67744ca0543cb496586f799c773f6b2d6d7bb4f))))))
(br 103
(br 126
(br 181
(pk 9 30 0x62b4f3fac657f360d481b15ed6f93c6ddba26fae57cfc57f67b7395e34ade9f3ce955f3e8fa934d737b096d0443fbebbfabf2342ad61cd7b6ce928dcbf63016d3e1399cc34fb24d8ad612fea75d409313d74dec3f4f3de0627a57bc9b66c579fbae31dd36d7f0c1aaf10d273a2d829f1bc85988e69f529a37b74e7578690369e4a9fabf10895a798df2f12575ceadacc7923ad6d90fd3a57607fe39b12513bc96110f2613308fc8e590341e07c98afc313ed7649f303c1a590fcc3137e6195d8339d5f458a4dcc3b703c69d930c1e37188d27791cb2e4e6cf66386e6bb07a77fcbbb58c464e7fa311887ed9ec73cc1e618923b6fce3c6df4f966118396c5fefeb0cff7aa8323ad6f6e6f3d087bb6d407a9dc921be46e3d73867960c178d2137305e13e726ed0c5c84dcdb7de14b1571ebfc126edbfd29d1c4560789c98eddc7e6107b524ed62b8864f39d839a93737fad73a36ceb99e8dd6b324a6990ca3b030c8ff64f7a4d5ecb36674eef6f736e6757ce12090d3d5dfbc7)
(br 188
(pk 9 31 0x6e81c2481eaf72470fcf10df6827d81de7933de8583a04eea79e6ba09d4fddf12776985cbce470fdc46e98d3c736f66c65daca25b00c6ea74e81cf2f391cc2e43fc0d1e7d4d274f395e57e5869ecc806a72d8c96a7a37124e8791c7b094ea79c6688866ec95fb49d0ea9de71b9c535ca90f6a711c754a7424acd81fb231f9d2157cf29e738d864a9c27dd01f5e723753b649f6e074d79cf4fa8f9f953355ade724d96af7d1bacda6b653f178941d2ed2a78285f6f11b96969455f2a90dee0b40b4d2358d859ee4f5266178c6f490ff6907f5f84fa27d7713e9fe723b645b2743db6215ba7eae189eaff09556b3093c3c0f931b92a7c861aad6255e5adf53ae6c2d5f2baacf7d81e7a8e095acf4265574d3a042c6c033c91d5f5b9c8b7135df38e211ce2b74f2c9eefc9793acc6481b02d66c3dc9579c85f34317b4b56e66bf739a1f96d50617ec8f6af8ce107e96372c96c8e7212885b2f3edc729cd5ccb2430ddf6e3122abd4e91c1ed94d6d0395ffc9aff7891defa1)
(br 162
(pk 0 0 0x0)
(br 195
(pk 9 37 0x13479ff6c98b04953ee992dcc45bb3ed6b1d5cb60c3f4b56e861f261f8f1bdfd121ee6eca749d3af6b312879300665cce5d33d89053521325e572a8c6dfcec561edb256b660d16adcc1f9cb6f739d167d57caeda2bffb6d8afe43dda6ea8ca5624e9df9a96cf20a32fceeaafcb6f61e7b379ed7eab3d14d8926b224fd8fc0f319a21a6aad7e73bcf3a252bb99653e9a1fb1935b74e0794f97bdcb69f97f5f053514cc67b1b4edbd03ed607a3ce79d25c2251f70b6fe49a552d98c8e4a7d6db99eeca7871bfacb4eafce3b6756d2bd8bdb648eff79e845adcc9726bff384b9b85a6a01a6a810bdbbb037085827968a7199217ba6e24709965ef0fc07dacb5c7aacc1f3fb2fdc9cd986ac97682584ae5923ad61fe41b1597ffd07ef45fcacb6c40f23ec8e4c3b69ccb04fb9a3d8de6aab0f73048ebdcfece8258ce54e1bf0abe3cec6b63efc829f9c28964db125b4c6da73573238c225e39324d89ee697ee407c98a497386745a237a4d61f315b2fd3af6e314f86be49aa982f38dee76b3e5b464bf63b3d5c7)
(pk 9 32 0x13b967b1edc4ef287334e4339a77aae6ceab9b7b74d8bfa1cd38e33ad69d1a72c56e992d5e6625fb8106da2e6d26437304fb0684c8dbf9a5516f7c8769cc56c724d6a5b7b0ccebd025b487ce69c1ae64df7b9b3365a4c5e608f4fa29b05ccae39dac44b4993a09c1bdf35824aab7f71c75cead93a2da4d3b5e63fc98e8619bf3078d8c50855d16e7c2495d4a9825e9530fe9984e9eda117e60c3cf4b6da33629b0375b131be40f57ff238ae1993606f78fde437862937bcd5394f6f333c7cd9e31f8f5c828737e7569decf5c219d0c98a756c7af6f773666e6d71ca32d1ef49b032ca106d14b64bdd33c81f3324192cf6e30bc15fd55943e3b9dac3044983ecf6714d523a4c3ff7abe29865aa43866d60a5522157d93cee3b249d0c91f966d5f94b10bc0f796419f71f64572107b4dae5b24a472c90cf465fd5acdc4d5fa9cd4b2937b999e46e9d137d8cba69d73275e47aa71324da878249da76cb0b2422f4f8fca712fd99a75924e85c70cbf653995ad3acbdd7e305dd88dd43ef4f0261273e3944c1b96d7f7ce61db)))))
(br 151
(pk 9 27 0x1ec8b07ef50dccaf458fed97a7883efe85dccf13708a1ec705330872d28a5a9161ac5bf83865ea529d916647181d86f6ee51325bac71da6b2e743b7b22c07991154964272b8481d3d3aeb9cf4e2bc0af5431c45d6e8df625c33cbe4a1eba7c4fc73db51484b64c94e0e8e1fc8acb57b1df27b03c5a7ffc5dd79446e4c3ee6dd74216d13bcf4f2c56c77f4df077510cfa175ba7ef51ae38f6c32282a565be5d74f8277503f9c26c9fb1d4d5760f1bd35fd120dc742e9d837f408362b7bcef4991594582796d13b287dc0f7fceb987ba9757f84e7927b9b0c248fb2618ebb2f48b259eb6596791db9bf8579e30297d805a751ae66a958a600b3795d7d44229df3af4e4f7bb2df2453fcff4e9e9c6f56f9ff1d169331d3c75139ff869f22f74c9d168e0e458e68b3ec98ec048ad49a8c92f1d496e303f9e3c7a16ced3af7bc6e61f90f8135b7a010f25a91e85d8e471a4499d9e55d2cbdef190dcdd709c961fe1604f1a33b219372353b4e13c7ff2575e727838333a528b5851673b0b3525935fd4e7a838fe273cff8cdb30ea3a9bb5dc72ba0766575a8eacb01665dd82f1088a7d3d31e848b6bcfe114493cff93d6e8b7bdbe6fc9bcf5f)
(br 156
(br 186
(pk 8 27 0x1c684a764e32ae9aa738b56e8858331c5ce31db34bb843a7299973e01bf0d4ff8e9e38fd926719bd48f726d483dd7036c191ce713c5d5e1d7cbda7ecb7a9142902af3f90c5b477c9552825520450fedd49d39eb13ebe5091e47bae725b6308a94eaf6778293b9653e3bad4dd81ce0d3a975be51a4704ab8a45caea89d7d557ca9a51cb51c76e138cfd438b923adc72a2c6c73d52584bd787caa06afc25ec0e6a454ff0c4779)
(pk 9 26 0xdd4a25526ed7b9256092dd509b526aea812898e33ccc961c7a7e04c9ab8679633c76dcf916f22527cdd4ae6310e796d8112e3ba83279813ca34c51ea74eb8c7aeb00d3a38cd1a79138cc6598c954b75764f83e3dd50129d1ce712124c3198d1c5cc054edd2383d5cf3be369396d509212b72109ce01b1c6a62a74eb89cd5d3f3ca35fc138cbd2b2d8e328b75a94e9afb0ccaa510bb9ce8d4fcaf60d2a2d618e7b73f849735f1bbbe719ec90fcc95eeeb3072ccc430efa7f6cb7f4cc0295d675ad98f3e38b5122b98edd717f16c24aa511deda93c8951655021755edcc3b512babeb73c8ba786d812787bdb689ee2c711cb7be4ff0cf2af9fe842851f7d16bad3eae85d860e5d9fc53eca702359f4fd5f39c7fb72b9d5be3d95301e62293e9b2d9ec74c9ebd49d4e7210a7e5718f7c493fb639bd9d8c9034fdbe4b2b9fc0f4279f5))
(pk 9 29 0xa204037bafd3a6a32377583d486e9a2584278fdd60e74cec2bb371dc832043902c6eb039dee6c407472fe7c0237574d4297f9a32623271c3373bfe07e74fd4c57e32eb81394fbaf6c9a1f892596f717bcb78798fd5392d477ed12e6fb7ba429d75c515b028f7b569bdc8e0f1b9356d2d0895169ab236a54300f7795d49916ff7ba25079b46eea8ca74df5b75d49fcec39c9668dc1fbacfe278eb68edc3ec9cea3e92efa91fe2cea87e37c784f9b7e25f613c4eebd03c7b35f2c0b54c7ff63fb5dcb3d5d7fc1f849f4c928823c09a805de3fce83c6ef50bcd00e5a91354944956ec347da078a26ac60d758ed16f5f215d35fc3a0af139c8e3b2c83d83197caba4dc7ff1968f1919b07a6bae43353dff3fdfdefc2cc45a3bdaf7adc24a84f5be324faf89ac6024b2cbde0f7fa3cc760f546f5dbdb755f50b109e1fb645949c7e0e99a69ecfa7a9453df03cddfec209d35eccf0c1c29da2547849d84cd5eddc662764eea944c702bb14bfb9a7))))
(pk 9 30 0x7fb296fadd7638a6c1614faa80803fbe1fb1afc42e9203e04ca7470457b7a7d84e8bad5d1963ff8349ffd6cecdec7b079d01cf7df65f591a4522c74e70799404ebb7b314eea8413ff86d13fe07673ffe4ff9d0ffff8403ee9c3d08582d3f459b0e33b7b9a753f7b617f99caaf975eacf70e9ce075bafdbabb0575c04f681d76f7a7b7bd955f2674a0cbdd5a73b327b753e190fede7fb77ad42f676117be228399cf203bf809c69fafa4c616cd3e7a326739dd7b58b589d49cc92d60e3b6596c6bfd11c96acaa5adf35f13d4ebf6596df27f7f4aa071f9824ab790caa0425b5bd1fd96327bfeda622d69f3a6f0de4a746ed5fb6745969d7cb083cf5b6073c8de023233d7b91836603d832661abd7624937b0272a719ed96c0214379f7b93f53a50044a9ded3a72c306f964761dedcfff6f18a7cccceafa35ee0e0dcab6feb98c4f57b999f58157e8d75b998dfed4f622fc8c405c79d1cffb09d4ca9f252758ff24eb1dd37fa7f2c63cee1c0e6f1881dff42051ecf67ae492c496c8675559aa56eb9bcebe3be497a9dfdbb3d811b9553a3d075099bdd5f6b95)))))))))),
(br 123
(br 112
(br 143
(pk 7 22 0xaeaf1909a8496b7436cb0e92eca6d17011cabcfa46f765b386b6780fc8fe9b4fc56a37594c58671f3d3157c8fc680aecfaeaed89fbac577f976fb691a20c7a4b078cbd5bea4cb6711c5a84063c172909bdbddf26a320f50a2c043a5b67eeade0ef7c3b521d9fe4c63db37e5c0334531f0edc5d632b933a1b1498d21056f8693de1b3d333385c97ebcfc5)
(br 155
(pk 7 30 0xd15563bc0d924e35a640c5f3d0785f4bcd1496a228b546321a2191ab2cb927e31480c4a322f23d6428b2865c5e4711dc03d1efd7c7131c36077cf2c9a84d7608a95489cb7886fe4522f9e6d6321b8f1dde3cd64bd7c634dbae681173f6b388cc189c651f313396f52cfaf0dac93cefbaca1df257c3625cf08adf521adcfc63c79f1fe5)
(br 179
(pk 8 27 0x190b917d67cd7d2e373066b4b457f58962f7d9388f35a92d89b1e6a177c91ff706c683a7f666fd086b2f8c615671983b166359b4852d75bdd3f3f834973cda6a8b325967d436632547b92a154dfac50a5f43a633d6d35992c328778c2648321f2085404b77318759a4f77c7b0af195d2e4a1d09c3b9bfca23c349a685f7463f5028fec73f14d69be7ba9af1b42a5c1abb56928758a8f85cc6c34fd35fa6291f25ab57ab52d35cf19e0b8aab2fbaede2377c143a7b20dbd3f7c9ba013b72874ae86d5dc3bbaa7f354e9182efbe884f9f512d6bd9073c8faf8391747c82afcf1c94c59f5eece3def91bf4397f02ef8a5195c5334df150bece2bfee5786cf7ca72cfc17236361da3b2c97df6d78c47edd547c3ba748266674379f8a45)
(pk 9 31 0x6618d2f8a7bb3df1178a9fab42a0b9e678e92f5f47cec26d9e9a139deeb4366ef27baf3108f9d9f5a91a3d5e791e4d46b014fd8b916f057d335ba1b7aab51fbe5bd0de7abd5f47cf2678e9d9648c0d2d964f22662c936dd85b0eedd229369686fbe0a8f2332576650e9c96f6294b78476a1dc1e511b9fd3202eb4365a77c62535e26d99d51d0c6d5c4028ff1867d86ef19299e78c4c5b7b7d2d231db3de42584ede664a353778c3b77ca08a4a253712dbefa20ed08b1f26d5f3b23106a625d8caead759bea4143a7edbc22d78063c172dfb5d98e18ea8e83a260acf069072c1382735ec8dfc0146bdc02d4ecae7f7b1289a423ddbd1abd534366fd7c1335936f90eaecb65f2dd34e5303c52285c663a0d57d862f84e74eb1159c0e9da3c8d0ab14a5b76f1aa357ccc47f8d366775bd))))
(br 106
(br 60
(pk 9 25 0x278299c7d17cb6bb33dab8adcefdd092633cbac2f0832e173d3e8be4f050ee27b1b2cce1d8aed9b62471bd85c1e7f0bd925b54030438494590be924da2e360538928058f76c2f32f1b499361dd41950696359ce421dda90b75b2c414a9d0cb6f358948a4585119eb39ce17cf12fb64ff4b6c423773c1454f227f75fcdd375ea4cdd0f353f9190b485abe88339aac26229ce4d9571e1df249fb78d67c85393109e4ff2e9d0ee23672f8e70061dbf86eeaecf91a033b99ed4db358ca6ac61f7772cf20cad65c97413c8774999e2eda258833eaba627f3ddc7a4634ff592e7faf8438b7dd125c8f2f1aec649e027f3d08a2a0ca4574d1c5a84c6014eed50c3e77abe23db1af48061dd5c00c733b3a5a8d4be74b14e9e93e3b89d22bf926261ae771a291449dd7249f5b0e5786c6ae93943642d5f38bacc96d01e5)
(br 54
(br 119
(pk 8 32 0x27f7c2a2ff3028168a413f95486f033290dfcaed26629d0eee463b6c392fd237d5f25acdb0e3745adb3114d49c3b83d861212efba43b83df28b5ccfa3a771f24da5c8e622fb98f2576f31b0edd2c3350eef63705974379e9a466fb6dd21dcfa86d2e39bfb6c3b9f67d3c0a977c854473e1dd0dab90da2d2ef77393acfa125639b9b61ca67e82a2d4d7b4bb87d1f1561b9f3a7e53b8fee7104ff1e32d0865256fd3125d05ecb4918b485436f79fdf19465f70ee5c16de27814c0bb79cb6aa5cf795be86a86959b17d769092968e416a3e058847d8b4963445811527c4f730d2554b510a2d436943b81b7b46a6b0d1f5bd4273abb82be73d49ec15da74eda684b0ebb1ba745f2305405ce0acf4ee4f67)
(pk 9 34 0x18defa773193641317c82a3d3a0b4b2cef7c8205a930c9ecee9d27d89a2c5af925af93d73b299d1f1ac8b1506b69fa02cf3b7bbe58612414c48dfd5d8c9fdc3e7a9d45a9090b4d1acc667e627c0b964d904c4f46b0926727d8c7a643ebbca9cee4149b2a75cc361d9943b10494655349b99171e6273294b8790b4eb912c548be1f3438523df2b894cae733e3e14595ee7750dbc934f0413b0170f8be3f447ab11c0876dac923e64be7b0c0b1f1907cd3e7d424f8177718b4e9184d6e15011172eb73a49b23c6da1c177c9732e78168c7168cadfe1f0ca76e71f50b04a78654f8fdbc9a23f32d91ff1aa63286c5b6499ccf7223bd9dda92e1eed4ebe99d3b8cb66c9edaa7f194edcc7722d96f93e8f5565f1d3ab7ca7d3d2639c6347e90edc622d3cc8531624e97122c9f2f8f41fd365b3dc99c72671df6c473a42ac3d8ce28ad1f19003ab7f52cab35a68bed44796234a1bea22fb2ba43b9fe5c1ada88ee96592a5d26374bb4c4b77896cf87))
(br 72
(br 119
(pk 8 32 0x1739a91b504059bfbd2df09ade6f9d9fad452671dc2bb6b3098ed365502ecd282bd62535016d95c353b52172a8fd9699c411dcb33e3986ce61453f211f9e59bf872784f5271659d31674d75429705f6c5276054ba85964b0aef8a677437ec620273ca2909749948b25da80ef86546f4b956f627bd59be94f786c02357e90fbc6779368b4b6410ee61f0ef9262c30baae7c8ff937f2c66156737e773ab87278688e710aaadd212f9508299caee50bde433fbbb1fa210813393cdc72524f95426f6016a652adbe86f2d1a7926cecf6cebb0ef0e5f0be6d53b7484a85ecae377f0be799d)
(pk 9 31 0x1cfa665e686cd407d94416311f689360a35153b65a3c2e8f92dc3014a4e62f3b7b9031ea0965ec8c6e5b3c97c529e7f16ee6adf23f4876c6ca2d14960308ccac347abbbee247c9ece4b9cc99d2ae33994770d4e2da201b687749bc68f0131df20a5c2e373a79be452fe673d005d591f96cc3b30fa42ee33c6c2e969d29e4629edcf89b0a5aa340fc5a3ca18f93eaee1f1d2d55d28b6aa7d2b3f90849b17fdc09b54f09597d48d62e291faca4dbbc654a1364b3f6e35098a8c6509d8d429cb8d6e4859448f6c329d90426625b5d8d5cbd239f7d6e4a42c6b26d2c7ba9318ee3d8bba49e4c3f3edf5b8d58c9798d0eca8d253196c76027f0567435f33dbf42dbc4b3539a79fd769deb076b79656995c9e67295085d94df4b659debb61643663eb3a7e423fdf7cd6328d65f3adff0e11cec1dfa43b49b90cf7ce518764672d47a6a258923a115dd2729f28aec06b925e359443bbddb36c03e8cf233161286cb774ba79354ff5d05d9e77))
(pk 9 37 0x7a13c8a977c2e9a16e7f4d35c6e7eba28ab82fb6359b6228a910d08329da502d78d86716daed1e1dcae9a7f2366390127f28e7ac63729cbacaa2f855f2508bb0e348c34f3fc7d1686695beeb73835b3cbe4dbe56e633cb43a8422e59981e7ae6c3bd82fe5e93393e559ab248c96ce311c939f4de6135bc6b3be364853bed8d673710e8d1ac4547fe44acc369cf884cf9bb85f0a79358be7a1a24bdd3312cb0cd493db27f9232885216493cbe414e328bdf493b8621dab98cb899fd623ade14d10cf9168f81b2168b46b3346cb44a02c47f72763c4fc5adeca259dce70ec73d35308597e693e07f2d4876a834427a59098caecf3871cb399e355203ca65d08b86e0bf2b036d9e87700d5c49b93245f3c85e5728bf84be670fabe10852c5a349b509ce7690989171e1170e4fa3fa53bb941ca59f210a42a146b4396ee05a969376f13e94283b88bee00cacfd46a5a374849b74dca0ad43d17d48d2359164a61d36c7be7280fe50ee8ec34d3f99d3e5ce51fc9b499c46b0ab0e9dc177e1b6d))))
(br 94
(br 114
(pk 7 23 0x238b0676ae7e96da7731bdc1d7e864f4dbc7601098f33df2e4d69d39399e4ad9d1f3e30eef0ea77cb3688a2a7f01af73251ab43a7a778069adb22fa5ca9e6d1dacdbdd5b0d89f283436cbd698299f9b0ea12adcc766561c822eec9d6109ce773dcf27bdd1eae98c3a94b78ecd61e8aa3dcab36f950b6ab50da770eb3)
(br 107
(pk 9 27 0xaacf32d9b6d5029bec69760db6ad02ee973920b06ad7b65fbbd316884098b6d5318d6fa4e8d21bd746d4beeb2a2d2e05afa55479bf42af67b6c9702d4f23c6945a0362f0625d1e454d67b6ce51c00a7a3b6d3a885b4aa6560d16d9b39e340d05479f55acbcaa96b3c9e27cf9cf1f12e8fdd7360d35b54dd4f8774e9542a5a42c4f7d47c3455b938359de2c3561c262cca71b07d2e68f9cd055af635bd3a446e57307a78e7569cb95b46cd8e5cb108fa964be418688cf8b8f9d3b4b3735b57ac732348bbeeb3b1ba8f7d1b90b36d3d1f1d832bdb3c85a77c6cbd1e32e5dd1dfb8018d1afc6417b49a74fabb619c46eaf4dddca3b23cb99fd6ad1708de64122a5a6507ad300caa00c687424dbd20d2a98c260f0eeb63767aec640f0ed05c88b648c9decf09918de3e399f4ebf4ad23caaad47d946e2575a2e74e799fee458e8d647be97c3bf6bd8dc76469aeb11bd7f)
(pk 9 35 0x19e71726a1257f300c397ff91bb0e25db4248491433469184806a491ba5d6efad4f59e3ea78458f08b8708b3b9175ecb31ef874da0241392d9559e30e0b65cc34730f1f0fe329e359ccee1ad877d03cb63ecfed127dbee96796caa9725c02c94f4b13ba7885d6b6a8facf109b4fa72a793bbd011db512ce74596caa02417cb2d1a65fba74d598966a4f4f8e897c3805a8d21f53d5a3dbef48d59fb464bf8face45eb07f229dbba5a2692161aac9c9ea49df59b47c947ff96d95516cf4b8513e65df5da74f4b65547d873527a5a672356be437176d874be00c5f368ef9dcebcf3f4dacf73e9509872f88f5e4fad0e8e9da450108a3481afe4b34039f3e06c15869dc3ba8582eaa1b4b434914ca414acb47cd435fbab464096ace22b1163ccf46bbc25479153ec3a3ead3520b2c065519fe422a2d425b78c051f2aa7596ad5d85df2cf7e8230ef5aaaee45892ddc277253a6d2c311bfaba7d0779772efb0e8f65a3e11595355a174f15f5a0af7631eed87774cf4782e34b043a7399d9a50d9540da3e4112c3a4ff59fdba13334a512efa751e7a7bab7d39e5a68298c6b15)))
(br 80
(pk 5 26 0x4eeb4994c53a93608492ab3dcaba66571cf292fd66a6b60c3a9f0aa2c453f49eb7)
(br 109
(pk 7 22 0xe64b57a1b5751f3189b8704fd23ef2be5b51f2af5816dc86c4c86d995a86c8e0d6d255bb76771f59c9dc76df4b91d93a3e9b33cd67e14d3bb99a93baa895f414b725633f51ac9c4db33d735b998be410d2936fa74661b26e3c2f4b497f7277eb723942a5ce434aba96b3ede4ee1d99f3badee56a0af927767ea6793dd3b615)
(pk 9 37 0x5686ea79cbb476468862c2489feb236ead2a160c2a27db82832e7eefb937be5bc7a7eaf91e660d32addbb1f23ff239a34419e98d5d26d4246f293ccf6fee8eaa79063e037965cdfaf95ae20cd9243d3f47d4271965869a7fcf38f495bf272b69fe1b0cf7e3fd4394662f4bbcff35da74b68d559c86925c755e0afd22cad4ba7adcfd284168688edb4144f3f55a0a22fb999368f57d1c3a48f3dee0a90adc96299368f09875874ee63334369f39ab4d5b6e926defaa921dd5e722b76f591d9c4f3def95cdfe55bc86d8c8c156e6745afa3fa2cf20f5bd3e86c47df2df8713d1877396d8edee5f25d1a1a566c1417dba8ec3527509c73d8709234dd210ee61f94c48d3ca3436aeef825ee84d861dd4242f3c9a4fe61d94fd2299e04b4117c8ac267b9ea998c591b694ee9087745a5a5c916fa1d26c156333cfecd5f4fdb6458e71a9dcf587728f4df3c8b7100d752152759b56803b622b0e26946a48329151bf93ee586fd4ad6dba482627d579c8776715a4533f94a7b81df2ade1d09c41b74bb9fcfd7498767cf25d8fd48eeb55))))))
(br 143
(br 109
(br 182
(pk 9 27 0xbf0ee797d39867ccc54b38650bb3ce9a90de79ccafb38ec6f67c161d2a41f1dbc6bb4b4aa82df24369bad3acaf677512abda1d9e0aebe6c337f2385e7c536f18c6d3d6f475f34e82e1576e6d6f4166a473d67e298a62bfa0b971210d6084cc4d58a0d9721b6d2bf618498b6ecb7ac9c86ebe46671fc873a1acfabc358fc370580bbbb4c1a0b62be8f47b1e6f0f61b1ff9a515eab7aa49aafc677c90c2eaf9f4979a75d433abf0d95e12ea2a5f82ee9bd62be4141a9d7312facd42ebaf690da0b25cd27d2be2ab764e01faf32b695f416941ac531badd90d97fcc7ac48f3d21835a0c6f5bce93b9e313d4a733b0eb9e8c57ba62d338ded060d052365b1d69cd9e9ab0447f156f1a629d6d579ce15051bcfac1b2756dbe7e1661b339ba550ace98aa4ea9f0d3b798ad997659020c3b9b49fc085dddd5098edfd23aac6f47e78bb6d22cdbc9b030fbac759d8576cc4dbe921bd25d6f3c82a555bc17a593afd97b87c084dd4634cead7ce96643314e87a2b046fe2a34d0d93aa4ea3fb6ab41806cc7f97275e47f28c1602a18344c6d27152477238fada760f05d3f0799bd19c2a9aad4fcf467977e6a4791e6a9f84ca52e14ad679e0556dbd1b)
(br 118
(pk 8 25 0x1861e5e99df2474d528a7e1a3b674c268d560efb479433690e688b79b67aecf7d9edff6baddddd3231a6af3f869239f51e6237a5d56b4c819e877c3874de8ee3dbb2ef6b52fceb7a75683616760ee11a390cb21dd2d7e75bf88efa7ac3268155a8cfa4ac5671239aed08fa6818ef98d59ee652ad4b85674e66d32cf8768daecc53a7a4626d4b3c9aea1ded8fe2a329ea50d)
(br 166
(pk 8 22 0x9e667536d7b6a85d670daea8682e9e6aeb57e1b6ab9a913d5a12bcbaaa814ad9f7a99928d55f3f19cdb6eb212ca58349afd9fac6779cf16f3f32d4890eaebe667891455fb49fbc8ead4fa591a233ca51a9f869ce7d7cbac2e47a367535579d9bacf33b6a8689e42e2519d8df2654fb9bacfa751d9e67eaf99e289fabeecdd757591b3c998775f0f4fb30a65777616cbdfd239e5e33a95deb5104cba0992d1b02b501a790b698eb177a679096196ee8199e5106dd89f2eb13ac3f7c5112fe657f6a7edd12c5ca9b29cd4a68f4ba619d94973123dbf1985dfd54df29aa4b69eb9ad327e631f49b66f53d5bc69a365fcf86879eb4d25c5369eb9fb7f)
(br 94
(pk 7 26 0x2692bf93dbee6dd359b4bb3bf558fef4136252798863b8cd3ead3b27e5a4fba8eadf9eed93476db1719a36136f426df4d6782abc81b9877b4c4db536ce96f25fa55e1509251bc14cdbe1e62849d5b68b46f33929bb3e66adf902eb8cc5ddd261a1730b43128edcc2e6756903968769e47356da7576fa25897d27f6f825f59e9d3deb)
(pk 9 31 0xbf7f3e9892b3897ec9a3b85d7a236c33b0cefeb36f975b24cfc5623662670919267f51b44ef47a863fcebc9b42a33c367d21ddb34873bfab42e2487971b69c49d090ee8617884cf3d19b3d9c2b699ea7d338f44cb43c82d56a5cf426bc3f9efaa066a12e7abd6446c3caf33f69a8ec1eea4fc19a759d3ead59b74cd7d44eb3c363b71883268fecf8a2184d2e936feda937cab42e0aa366ace0ee64ba88d9a6619d99f8a0ba060fdd19ccf352060f6365a424a902c85a4b441a6aba992c356b1566c2e121d625c6fe9e128e3ea130d2f90bb3f759e37aceb36e9806b725da85c71c53ad88ce3b9a1c3fa4236761a264a2126c3baf4995f76154f8769ee980639fa4faad59b096d4702873b64cfabd867f2364a4bdf003c30b86899e76b4c81ade5933c3ccf470ec1ed44f6209fa40772189c7617498292ca2c3339c65ebc25354e3db)))))
(br 95
(br 106
(br 126
(pk 7 25 0x4f23092891cb21dce4ca8fabe9aaeb31bdc9f8e5e84a4c5bdb29c336c462dede78064704394877092830073d159d6f7319581e1272db778c39fb2401cf15debc99e678bc36c39d6ccc37d)
(pk 9 28 0x4ad5f23966f6c1e573be2c8b88453a0c8b8b48b86c647f5bb9c48c22b19298b254f119fe20c8b42d15f353bd86e65bb9eb94424f9f81fdf55f5bbb9649218169c5175d13f7f9a749fc4f4d9fb38034d5daa11e2c8b5271441abbbe233d390bf3c68357db553528ae7247cc9fe8715ceae1691a2105a4ff1b61c5527f1feb15db6670eb1b8b4db86c8edf82c5bd88599fa693d6cef1470e86cbfcf3de0b357b1d4c798c8977c193b2383decfe71314984919f44352292e91649a7dbc82c4f53b629167a5b70d93f4856f22b57cea5286d109a91c65c8db9fb38b66561d9eb7fb850c60172c486f6f77406b9944c97b38dfc52767a711ca2cf21dd876e9e9943950e770580364ca5c99597b0b3258731279ebf85ef69aa6a577d30d05b419c85d1c8859b6cd06db1e936459e5858064d9eb6cdd0dbf1fd88cb05b935195b7863da39fdb6ae0ee3a716e586db6d50ba91cc2a212a949de8b4d53543fa472351eb990e458967e7a57b796f2565790e6a0a2e2520b8bdb2fd85997dc470bc423923881632b3cf399d28e719c4b7702d016974eac31d4e2c33f816a9df97))
(br 107
(pk 8 24 0xf68ef4aa3798d7e330502148133199d974314fb730eba4d0bacc5281b8c52667913f6c25ec4f9a51cbc662a61815537b6d3d31df67a300918de6989756e39abdb75c41da94d0938b699e830cc5dc76d9c6ad23288b92ead4a2956928284806daa34cf2c76ebaa7e7499404e9ad6831747b9e541a965e9598cc74a466a63cfdc8a49e2fdce39e944528dfc34cdfc313c40b0ba8423fe1ce26fb54fc61cbb33a7d9a0d28677e5923bdceb7a77bd94ba4976a3acdcf138139991e7b2f442969fdd2326a52c7f5)
(br 105
(pk 8 25 0x8f29abc960aea850f7e4bcb2fc8bcb02128baaa49e6ceee03f2deabcd4b673602f3cbf90e736f7cf22b725cda5aaf93cc54921bd296510e5665aa8657acf0a77f5dc6567996cf27bd4aeb54cf4aabe47a599d214ac327a8621e05b2f256cbd4a1f0967aca1eef8cb8f7e4f31e0b21b3364632d68975dcea5534c6573632b2f968e987678b669a3c77e5e16736e69a4760d1f3d27b1cc5493eb307fe796af22b7248e43e7a07944734b7f334332cf44aa607bbc6785954e6cf58ac87d52ff3c540a997a5b7d8e19b82c670a05f74ad9e3590f30cd87cca60582b97d79ee1e33d65efb23ca4f73bcc486df5be5fa1a699c5b3107e3b0ecc29339797e156a0e99b3dc2bd97486ceadf22d6c8b5169e7f0532954d45d63)
(br 187
(pk 6 23 0x399c4e334c2f33cebea1de196432d7c7725cfaad4f0ec64de052e9a876f4df127a8ed983317e7ca8a229956733ccc77b61d9c4cf34e68e6f87762290f39)
(pk 9 30 0x19a439e53f7b809a3e613921711b45eac994596a04e0a5825e4d07263d61ba651291788f6c61bd356833b12b0dab409ed1733bcea6af598cb66ff9eea779e93c69a4c8e47e7b2d10867419e5859f46d182dd221bd617163d6a22d1d862f0c89305888cd4bac71cd9de7a6f730deeaa432cc1ac7a3f522f033885ef67d5249fc2738d443bda245a3877679e414a5a0cd41de4c3bf5174ea4b97df0665c6f013a98ece46439a723d02601e9bd38867d8a5355f60cf25765ef55bb7c278257bf8f5a8ecde29171c85dea86dbea49298f32c0b5b442e86c05bbfee57955f21da7a569f89b5e7aea631edb8f45d188ca52a593ff301a1321f2787761bd7b4d0b9fc5d57afdbee66bd2578c42ec36dbd734d34c9f9fd9c17b6c8f25cb36dc5ec65e3cddce6864fc1685137cd2bfd263b9b582cf531c1b662a0079e1451ef88cff0588cd31920b196a3c8ee5937e5c7c9497382da0c24cf7d9e631bc8621a3918ba6a761d54cd33a570e2bc32df7a3d62557c8ba6fe7b0b00cd37d2b8257f0e1e8a90cea21b9191755ef761f1cde0ae666970f)))))
(br 165
(br 119
(pk 8 29 0x8ead1d09d767d4a945b48d211bc9f9285e378ab0467727d55e46d0d87f21b6c980610dde951262e49cf15b0dd52b54cb95bb36810a5526eeecf62b09724b2c34625da20905b7851daa985e4338b156f0ef56420c25568e095dbaaeb6d1777bf08d9f56d52c767a817551aab5267c16cb3067e4f4ba1b0b9955a60fc862a50de288d1b12ba9826f37dee1415a99cf1584378bcd56f554cb442a4dc8730d5690e155fc847325bc69765ab5521fdd9a57690500b6790fa43b44251274ed148105b7869978961459f71fd8808340dc910fdd96fda209c6feee016258d39d59a8940cd369b656740a86afcd4dbb920cca4b077159ef427c854ea359686c5fa94eef88e0d25a5c2f487cf0125d2b826f9bceb6f92a1baf003ba151b14a5d5eeb3aa7e4ba376f0f)
(br 107
(pk 7 27 0x1ebea3202592892e9e47077c72589ed7a4759445d3fa7cd234ec7a9ab0d03258ed18e9f4d682ea9ab096174ca9cbce913d49d38e463b56e4e1d69ea45c71bd4570f5494d3f4188e7e6d035fd8e3b0bb7ca2475d081a3751198e8e94292ebad3f288ed5a972371118c30e974539e096a513fa7989c4548d80a535bbdc3a11c2f488f9eae92ee27a7500a5c5)
(br 103
(pk 9 30 0x2771dee0af5eb27792ab25120de886faaf31cde23170e32b0d9ea020a8d86f9a178d457eb45c1602712ed4d11bdfc3baedd59a25799c6514d512473ac8fda95092ca323cdb2ac523dfd7647669a4255abd2c301b46d8a7386c06eed252eaaa7d6f5587d8ecd21a530f8decf25529de87cda658954ca29adf416ea4abaefc82d869b1282f1f821ef763785db4ef6185f1ed45dd7a69a8d7a6ad2c750111790625860101823e5449d7d585aac2f4ee39868610cce5d25b9bf98a2e7a9eed148f51ef8f5867f090bb17a42ea3a0b1fc051b0d0e6d9f2b76da0d5591c8d9195fbe3795e0495c13155e94f43c7a3ab3f991d34e36191b175d6c1579d97671639ded14d4c55330c71c54d1dbabcdb5be0d08eed9ec346c8ff50bceb5223d1ce93a6f11ec75f69388b57bbb0d5aa47b3afc9bf71abae0b016ec099)
(pk 9 28 0x46f55661682814ca5cce4ae39fc2f2912afc49cd565436973393c95054be286813ed293d0ee127f01e905cc5338779fba8951c599a47ca678cc91a8bc90e90626933949de7f4b1d217877d55a0a3229ef9bee945ab60b04a548e8f87701749e8782e2b94fb9efea057f63b9b0bc0ac59f976c13fb0d058c966688eeeeef013d234f6b4ce8d846cfd1e97010bd1b056e9d4f425d24f25af07f1dd9785678538ff3174a58bcd9cdddaa64876ac35fa542464cbdcd9be4d2332877269946c8b82cbb2ed79b46a687c43198d3bc0b3a73657c7878159e32230f10eb54251f4aa5621f8f7cabb217b83b9199fcd8a44b2f0c97bc988d663e3ece95d349a1dd0cc70f3991e86ebc5733d485d21debd2c532f43e8d63caf7715f9ec56f91b63b689d4a5ef581a5161aad492181eef0e847ccef32a99d9cd9d53a6a67bd3d5deaf8ef8f4a8af320d7365d3dd642e05d066f))))
(br 172
(br 60
(br 117
(pk 6 15 0x4eb9b95af2ac26f48f4a2a47a5774dd1721b710c43a6a551895154f1e7e44362ac734de32d2e9)
(br 121
(pk 5 15 0x2c4391b38add0da34aa236c1a68ef1d106dd50976450124d348c778a23b798e97e9)
(pk 9 28 0x3f69738360e3e545495cf498ed1a67f8f1cc1a3eb2517726738aa10438c7bbdd0dd4f3d0bd5f50e28110dba950d10ddc0339c076c31543bac6d250eeb64e1493f6ee6dc20c3b98ba296995094d65abd5c951ee1aa9a24ac39ee78ed37149f2e1758a4bb45cf6eb1d422e1b72a8fa845339caa49aba6e7bc6af9ef2ed143a17b70d153c97755be7a859242ecb57b690d8ec60dd723b0b84b6d3481e2b4550acd9192ae6fadb73d5ee21ef2b761e8ce286b6a358e5a42e47e582a213ad5c768834d5755f65e1b672dd5745654caf18c1f5fc98c14aab746d79298a052f0d98e14eef3d5e7972b71cf3e1b256bacbc7b5f11ee72c02b647f8c25e4ae7c78ba5b56a90f9ea5fad421279f2bb633e3c97af0badd5f8d33e68e4158c727629a59068c054b807baa16dba8048caea10a9c48a21b723742cbb454d13d230ba85108479e4521e2a3612bacf5c92b0dadd106c1b755ec11149ea1e91284b92e7b91d9542e3d1d2782a87155eeb017f4b90ae38976897cf46ede12e7530b4ae8dbc64fcf11b17a9227b6f5875956ea5ebceb7a33d1b06b0b278558cafaf92add6f3dfa4aa27)))
(br 53
(pk 9 23 0x539f2e155bc23854aa379e374b54f174c1aed3af72abc71e5da363d7297eb4418ecaa8d1bd6f792dee9023ae2ebf8e3ace9b7e393cd311b1382ee3a50965c5d14baf1df21bc548d8d3df2fcc3e7a746497eb3adeaba34c536f23626a91e5c177c2a25ced66c474f74b184fe98fe29beeb2368c7246d34728b09db51bd6128832a829294b3c4562c3633f149e433d6d092357c4a2a6f89dd28b29a137d1602dbc0a4578d15a68a61b10b12422b1659be526f08a699779e1151a4aa48d3436cbd16aff90b84aa71c74e28deb7b937d1617658d3442b7b3d8e37cac8b6782adec56fa3646abd1e437bb1c699cdea9264b7be4e973df57bdccf0a7acb5da4c638996872365bcd337e1b26c25b7e385e5f7446c46c5479e6caa52679159789e05eb2363190ca6bc9b7bb2cebc7174eb7a3058c8f39174aa138e21f0af72bdeef44515bb1e58b1a33f152966c22c590d8558a8d9367a0412c534c737bb0e8d10f977ad5aacf25013d6090dd78d32d955835bf48f4c4a4e9326f95)
(br 107
(pk 7 26 0x3d456e93bc97027499057592d833c8de1a4c12ea5dc126df1cc146cc7bb182974fdd250cf1cf25574bac2a124f1bcd31489c8c0279293938ba714c735335b9e497c5236133c6f4bf9d1e811832e52e497139d2648f3c50e3c6d7a48d919031933118696263f5ef82775)
(pk 9 39 0x2ce7ca96d76cbd10abf0d93db55ccb4b275753ac19555fd6042065eb86f3dc42edd236024712139c8da43955938deb10e4726c2f8eafb75b6e984f2611c1b9e021398d16cd509b646c8a11f2bd647fb91b8e7bedaacf55e0267926af019565e22a3601378e9eb2db352759484e24eb59b05d1b1bd35ba8c57a36e9b73a46f235b809d78e6995f31875a78d35bb6aca852d2661a20184a6a8467854d68a5a7746386c4f177b8e29b2ee9c511b57c4545ba48594bac2475a923634f1c130d82797df0282acf13d0368ae6287972d266237974e2845c9c22e0d9242e1144e6288aea62b74aa9a177498b892ee445a797f9eb7658d374abdb654c1a5ccb3b2d2a4153786fc712e4586d281770a391519381523b68a7bf8c798d65e57a780426f7b72561b33d9928d312915d2053a48a7a63b132816ec2f3323634f7c7246c5c1777d357617334364aa361d7cd7c666fc79e42e7abb27ba55f251a65597c1))))
(br 179
(br 60
(br 103
(pk 8 23 0x36816d0eec341613a1bcb11b3b4d32dde43e21072a02531142522bf97e241301f904ed335048c9059da198a46c1a5768a12f53adfc2f05f6a1b3bc86c711cd2bcc8fe3b97ed47f68ac73bc8705a5934d4fe35c56304ac98db74f4ea1765e8b57e7d095b88ac557d2625b1b5f9ef592acb416a05850538f639eb196e754a1159c67052fd2b7cf5b2c2f3eadc82c051b257dc22a5c1b9)
(pk 9 29 0x22c2355a5fc8690bbfa8dcfc50ed0c699e9f4bf485f38ecb1d5f35e1d50eb47f6363ad69f4ae17da60d05834fadd7b9e90d967ce3b38ea8c21094795d49218d370f99d534a4ab14c5cf4d3399f2e7563895cfdd076e305abd5b0d8970cca9ea6a3c867f23528d32fd1e2ab596c7578e8ea7a6a3ef59185c9e34c275699d8ec6c10c64a9d3f92c737e124eabdcf54dc3e779a92a876e1d9867a8d1d99392591a82c8b750ac10ec69fb81245d86eab0613afcb4516ad0ee590d163a4c7647ce96f3cbf12b1e8eac0a1d52e3c8a67a7486229eafd6e3b7f3ad163b4ba0b6e9fcae3de3f3c4586c93375fc722f0d138a84769a7d21e2a3667822851d654298d565e5957d0d8773521849c53772cfac192acbc3b9de3b21c999c95231ce78eab58e63609e845af020cf1a73a1b095dba4fe90bfa7a25e08ef3c0372484a68cb6aedd27b7e06e5f54016674a678e92a4a672998c258688a4a43f1e230235b721b1fd41d47664bdf158e7b9eda7790d16ad7ae83))
(br 67
(pk 7 21 0x639c92d2b090d2528f0a99f1d1f436970d39ead7493ccc94530ab3a5d6ed061fd9d8c0aa346d8e237348b3b31c745366d0dfa99e0abdf70968dd788da1b0a82aceb362585549148f0ec0fc90d9a65d829de25d3c67ee37518d31dfcba48a25da611454c6117d40af72069756a96c69a363bf1c22b3daef8bf46be47666027ae927e7928d317)
(pk 9 28 0x8c02914cd194a5cfa47df0b96cf43a3243199a61211fe43a4311dc4f714c5632369311e191de33502ce88a17e79f52e6709c3a631a686cb6e90ef2a1ab8e3949c95714d748492e27015b92b832799c0d7a6d4ae3864755319f41a1b21fa9b4ccdb2a2fd1b0ee96d0eb4c93e988b46fd5d27abbcc5176390c05a23dd748091e68cc4886f96a7b9145449e78a32af901238773a5ea75641bbf24527abe32528b4b8d3df436711b51b9a151ff1e0b25a3295255347cfa6ddf4167f27ba42736a1b1c2f1c47736afe6b0c3266c4bf4d5911b34a2c57cb842c56b4d167f78c8e7447a5b50fe275b19f7e534acdab48c48f94d094b0ee5b470c84ef7ac339ceadf565b3496c433360a33237df3d5e67c36d0625c16f920b1dc3a34ccbccfcb0051fa9bbf21dcb667cb874158fbe08a058905ac97eaf21bdde84f56b41fa9d58c5282d8ee4cbd5e2e05521cef11d2b97dd852bf3beedef9e8d2fcd33dd8c1543332547d722f11845bbaf82ebf9a7bb2f7a0b87690b2e25854c643c8316c7716c0d00b0abfa29afce429d8c6950b806358e2a5)))
(br 81
(br 186
(pk 7 19 0x17404c57a82f9fbdf173c6998a72adb7b6a1b25f1c72eb7e31a98e477198f2e4ea4f3d5497ec5397c91471ade055e12476d5b08a02011528bf98e867788cde6197e736f3b18a62916fe0b)
(pk 9 31 0x9da92795d9fc0bc06c2cfe431743b22b159c667bcdf98bd2a999ce9ca876a240cc55bd9602246f186762a21ed04c6d86b20ccead0e9e2ed8fb4b24aad506da3777eda12c0d698dedf4637eecb6ad09ccec711dbe4c4f61b2f6c098a5d5a6778488aaf4bab4ce86d05b6b1c7d2ad059de86c14352ec7df04ad95f2a175fca4f4a4d892a62b736da2bb5a682d2674d777e8cfee92d84c24ce7790d2c7a3ddb7490d8949b418deda6763ab5644362ec350d9454921aa64bdbd8acb7d3749355ee29de4fd05a1b1a65f9149fdda4e9a2b3da4ef65ba90ded05e7a761279e8d8acb63b47abd0d97efe3ad255677bfa82df2439597e240bde9bd5ac733b92de6dabc7d723abd09c0eedc162da960cbf3d86d5bd305769d3df638c486c15c99d9efe3b1dc5befd0d8e905f9f7eaf9ce7923a4c1a123b23c533ab5967bef8dee274c1a74d6c9629da1790c526f3a5899ef4625963834f43bdbcdf4709cce9509c38a48db46198601bb4fd1edb7cfeda590a3d3930ec5e43bf33cff2e74f0e1b7a77e46e23de963830f6c4539c3a0a4da86ffa61521ba58f2a02d3ab7cb2b7a5db6a12db41ba58e71621267f5))
(br 98
(pk 0 0 0x0)
(br 74
(pk 9 34 0x15f56ed74b74242a9a286d2e436384e38bad9e3346c859f5425156b7452273ac06e95685d6ca27d54c0597b273fcb8a62c46ebe75b18a22a292293c139a63ea3bf0c463b48638dfcd749f404771e3748091856fc59236c2c651ebb7f40692d416f21e3b6855c48f524734d4c35d90ccce8a56fe990d9bc0cfbfc733d0d88a2ea36638a936968ccd094fdc4c3139d67591e7ed2780988057e9d7f19d098f6f02ace0d5bd4213016d19e936f4c6f11c5fa88d88dfaba5e89e5246f6c46dd38ba42516e9bacd4ce7d0ee7b8a33c14d52eb756ad3258ceb6dd10e3e86c1a0275a365126ae298b41cd3e83bed93afe75bd292e983518df0587a57f6a4dbae9adc9ef90691669b1518de52e90df058271d2fbe61d35d6525d75a7162b5a6cf4990d8e25b5749e52ec3268ee5b470e965997aefcc79d2389e8cc3dd8a42f0ee46db6f4523a90ec13a5ddd56a123919efbabc6f0195)
(pk 7 25 0xbf1514b39fcef0ee639d8ce6a8f0eef99d0b8e32e116a617589c99e02f188af75bdfb3989f33a3b574dd468fab42f17ef32e351393aa51b1a9bc5d8aa386a02aa599cdfaa677a75778e7f7dc3b13b2f0ecde4ebf93ac41de1d1cad1afb85d189f3fb795a35f563aa6630d91e4ee3c16395752e1dd699de37944450909df2460a86d0598cd3)))))))))
(br 119
(br 179
(br 105
(br 126
(pk 7 25 0x3dc153ae7875fd0286d5d1a60d1af03e2ce98ee31da36892c99333fc6c31c8bc73836360e91fa90d893e52e77a7526234f4b425499e1a2dbca2593d8672da9f95d5e177f1269f09dc405925d33f9692395f164f09671ef6982246a3ba7ee51b8453e720f054bb0e65ef5cf487578d3e9)
(pk 9 31 0x33c8ea53a675f98b2f658cd8d212469acd211a69c8efa69fa7d835a1da7f0581ea6933f94294b82dc8333cdc74abc9e862e1bd7c45ba8296eee5089a667c36679108753a675fa91a6751a2436fe07bd8153e4ff8c3459a4b6039ee5f515e9774e88ff5728ecae29e5e174327f0d8d3317bb05962a6f95a1d23dd423058ea417be7fc6c0a6fd6ab8eace930cf5b9e170d37299e1b15dbf5d0e64c546733e2dd3ea459cdab73d1096cae476fa0b3fa9da2be8647237293c82dcaae67126865bb89f108de5c1a54e283b2945e7a7dcd86884f52c539cb246e564a5a7aed0e8cf97e9314a5fcc188ce67ee9296731597a43b049ef57c8a81de94bbf4279a2bfb2444723fe2d7c9757c5c33e793c0f9710dc9fa1157ccfc57512f836d0925733d78f1a90ba3846867f4d57ba5b5cac6c768b315ce474b94c171f04fc182c7f1da3c049e6490d48762a62d7c439d10e5c3b8dc6a150149b137c82f68dd3bfd1feec1dc16155db0c2ec51ba38a59c111b554e090b120125cd51ead59b6485de36d4fc3babc826d82c81aed86673ffb20b591cb69a614a0bf6297f339bf3e45cb85c62d48b138e312374fce7a482c8e972065b436ae62b694ab5163be57d))
(br 114
(pk 9 28 0x22cc14fcbb951ecd2436d6eab48286c0d8292be5870205b9bc18b368d0e9cec6f2f4bb9fe7e0c19dcbe5e1dba6b5266b160816ea03eb619f2f96887d1ff900cfb439fc7696b06a139d1f5dc95f23a6e7673e4f96ddd7f1f02f549f82304c1c6efcc1f6c38eefd23b0d10797c96ba91f5b7c8d53949bf261c9ba63aa33fce9f2ad32dd48595ce76d550949e5c24f917b4388d693fc87cf10dba73ccf9f2527abf2b0c6d5f3d825770e96e7d21db53af92fc452d57d98f73e57c9f4a41673327f2b7c8a53c66ea4bbc8725df2c54c10eab52b0d16d333da50a9fc15cb6f0458372b6aed93a7e0afca5633ab495ceb792b2e570513c74e99f2b693a1b3ab2fdc33d2a5dc94fc5844344158686cfe48733d3a87f216d2b312fb8774233e90c13b8b2f9c9e5027cf2da1b57c15eea4ea172eddf3748c97257b079f3be573c7ca6da4e045933f1045f9e67c424fdf2e5cb1499f17420232f165f02ac85f47cd3e496ec976fd7cfd2859876e55274d26108168be04469dfb9f386269d9b4938b0ea6a7e8dfc3dc548b73c938b465b64909dc920a84f902590d117d9d1b)
(br 78
(br 112
(pk 7 21 0x720d11ca945df3c9785e510104a346a0dc99324e6917108527a83188728b914197ce5a1375926e9291d27be4fe0b1c92bdb2d1f629c48e933a9f70c4a3b82fa93906b20ca2043c9a84962c5f0bf66d906d0efed25bb816a5bbe291a705869a18177179a0ba4ce55d7f69178af2ffb87690168bdb55ee1e38f94c1b3d05cfc5bdf31f0459e5f33ad0ea46a5cf579f505be5be49a1853b)
(br 106
(pk 8 22 0x4d470d7a643239f5569d17c69abee49fb393526e2275ce3682c337d541c5b20cd40dc0d566235c341667729d6d51b877534910b20c8e49f4c3b9932a27f344317c174a673bc886fcfacb416e5ec3b8e43bca8d111c3defd3b160f73be459c5bfca278954b2cbff638e3ef71498d8b97c729308708b7ba3a7ee8a6baa1078174f97dc4f7058fa6364a637173e96b0eb79d5f25bc1a6e45997cfbe7d921eac4b1ea1df181671a6ba6e421c58fda837f535c5424f3acfc350d38c2f25e9bca764a85dd34d57)
(pk 9 42 0x7633caf46e09f4b316abb7b0d2a3a716e4cf9683b8b1d14182a699f3e01e53dd6f1a2ae95dc3ef92552d0e45b043c964141643036cb25502d2ee1aa0d3da5877bab4be03e6982321c3447bc10360d2561cddf701f90e43313f429877069ed2f647e99f0ec1bbc65b069f45eda2f634cfd7793e877e9d32ebd762514c45c6a94870d1568d3b79ef2d0510d3a1db05de4bf22514c4a5f4e83c6998234a5af75584e50601078877e068eebbf9416f0d34d5e2351d4828b64786e785f23a58fdab23d0c117d069cfd74cf1a6f7050d3c1f902fcf33c3469a0b3f50d82be528eefbbca7674fa53ac901fc3df13e375260be49fe5df5beed217f17be9f02f0a77dc5c816fe8c913ab437a4e4338cec3b25f94a84a73bfcaaf9be07c5f498d93f9e4bda1d16a3d5f1a63441a73ee52792f4a83cb2c37484e5069b9061ee629d3507b74fd0d3be4ffcc593e6e4faba3516a851e0be951ebf12e4e9f4168f93f3c82d3e9d1a68b0a7cd6a68765645827dbcc9210c5a74355d356a2d60f3c522290ec337fdc3449fa4e25f95748b5bcd34aa6ba9cacccf3d97d5e4aad508d31733d2ae5388753e177ca1b9f935d367)))
(br 84
(pk 8 28 0x45764671c5b74c4fd050928b5caafa6868875834fc4a0572392cf2a56c12babdbab78110ef179e9333e69be38c1534ef48711470453f1a28da54115bc17c47dd4811b7bddca950ea7894ae07dca3732f3c3a8d4874e91b08b31fa576092a562bb3116233f47d5f4a94a6fc9b4e59c1fb34150d91a367212510b2dd29fb04ce34df22e6d54a99ca5d42988de52ba2c2b052d6799c674a9a1d2915e7f05834dc6412d91835bada82df245bf4ea0885314d0ba7e67299f)
(br 87
(pk 9 31 0x25630352daa277748ff2608a7950dcac4694d1f10b2cf757257a1c82e7cf94a46a17be1d11c4534c127a7ebe1294dd44f9f87653165bc8c25ca698dd47d3dd462fade475583bc94f6d521611abd7d1e8d0bcfa2572a131b111f44922c8c17d7c25d44fb907a756f47a6875764682dc4726a9d4fcb638a0b3b0eef6124f2bc36377dc3373ef94e95d482f7493f9429232164705fcbee7283e720f250afc8795bdcc3cb2bcfb439bb3bbf8a4fa7e751f6561255eafb06c1673e4c58b338b8ab4378328a4df2b7b142eaf9c41d9fdca0b0b9c5ee2c710f2387517461194f7c8b417827bb398a86d5c756fbdd48ddda86c8b53ca8d8bf7bbe9d460c680b0997e2262c87079eeaecc47d3d96124b4b6aa216d394168b60d5dd1a9d37e3c95a7e17b06529aae4fc74f9c9d5e68762a7e3b57a364fd0b18b3f48714d837539ccc224791b6709775426717cf17e8c084e4af94c345428f88f3ccb71294365f9fcbe27ad85f1dc17472fdf47f1201e595)
(br 107
(pk 5 9 0xdd2b9d4fadf0ef8afd751cef8ea228848598c59165fe2b337d3fe5)
(br 80
(pk 7 26 0x17c8b293dd2a5217c9f3e0d13fbbcf5da4eaf927d97e596cafcd33c531119d4cd5f2946ccbd9c46f062311e5e372cdd8aba4cf9a0f069d5874fc7662af8d30365b1fc753eaf7cee98a9586c75337ea5)
(pk 9 32 0x1d4ae27c98e61b291c97c7f1172abdd267374635e752b8c67c7dcb39c7b62667b9f22c86135fabc858d30bd1099e5ebb48be317519e58cdeefd468cb47b8f3f7c6ecfcd188e80ac5a94faed2cb4d678faea22197b8f3caef72907efb94efabcccddcbd9f3e9b66c31df65b3d5f86cc19f53e3361a27f01f298a45e7395c5065165b6ca8fdf933c9e5b65e1d9f88e31b0aa5cfa3485a1b39dba07d699be86d1f0ef9e4fe6847ef9cf9e9f81b3eaa686eec07c861a5dba93e15623752b4b7e91a5739ca4749f5b334a7d98cccd29fbad7c3123f68fa69ce86c1b14d3f416e917c3a9601077ee49f8792b530698ee6927e5607c50e4dbf5b057158961d7e93e1a1fb7e5fa5b3468632d3f4e74d57d3e86cea23ee1ff74113a93dbe47297f59a4a695502c906150360d0d567896cbc3fce281c62befdd3e2f8af059bb358327f9e8d32fcb317e43182df2cf1fe6a4d8a22017e8a62c82ebc5708be5967e81b2896d1a932d28baf8fa52eace47d0d8fe3b524173f46a567b8a9d475af1d4a77c4ffdfe5873e5993f7291c8d2617abdbea14b4a47f573762ccccf9e8da5))))))))
(br 155
(br 158
(pk 7 16 0xb3d6a596791a666ad629d3df36886d53ae49be1e79148ee06cd8f0999e78280f99efb457f4136a06cd37d5af27aa0629e91bedecf058f442f7568a51a948f96a8469999f5c946d3e3bd7e4f350eeb7a6a943a69c6eb1b825e4ec749692061dd0d3e1384e0b)
(br 172
(pk 7 20 0x4a2fa943675f54b954bfcb1d6688c0537fa8be9e172fcca378ba45a5b79b4c42f78c3baec2625ca52cd46c4be7b7d98248c2f334d4fb2d1c9734c23a79365cf24bef894a51e289309c9ac5710996db48b37a873c13cf936ee7e26a3f58d424b6796d1bccd3f2a1bccaf96d62b2c52941389bacf1ca8ba34ccd3e9f827be17e9)
(pk 9 27 0x86153ecb0bcec473f05f9f953517e8c4c74d1ac8ffd20b9988c285eada106fb63c6d4b16ab7d961dc765beb314659def89724cf1393ece3e4edd30593e2337090dfad2ead43682d7e6362712efa743bb928f43e218c4151a55761384a74d50587775ba83b4a46af9bc4711d1dbcdf37e7c2defbacecc53a6a6f89aeceb593e60b33e084fed27d6f3c4bbebb57d1e59338a44d2a9d352ba2413f4ade29ebf504aed5fb7cd51a85d38a058f4b8de25f5724274361ddd6b784a0b572361bafc32d1fa988d33f85ccc1314df85f3f9b84e2a599e8e11b52470a4e29714ccd5e33b11b291fdea794a34c9e4713846ccf9e7aa7d49fd96af998d32791f0423e785ab2e67658ec69967ac25bad3febd2759493c376763617a743b9aa841a86c8f3b27e8dc1643653c91485d2f9e4fecf7ba757eeb4fc6995c0be7a3625c51985b780bf3d289fcf7770ee34cbe2ed29e50de297f6f65bc682dd6ea14faa7e8f749d55f4364737cd)))
(br 159
(br 146
(pk 8 25 0xa5ca713ca5ce5c5209c96ce9850b99d5aeb1a682c77b5022eb6a151bb7e7ce523b7c492ac54f9865947c5349b0505cbab414961a62b9424d42e5b1a76f026251dfa682c25d6717f1d5782adf6f0a8755efa208ee29eb351487445ca472bc959c7f03afa67db0583a0aebc516f8b579b9b6be2deb6eaa0b973167e3776aed5e95388b8ef5beb4da6996f0a96c535e90e0ad5943bc604c2cef9ff67b1b8de664a1d12bfabe9f238d308bad3f9a2d9aa43a2c9e959fc266085494b67937330fea67d3f2b86fcadff5)
(pk 8 26 0x65d361d3960696a7ecb436711bca1f509cf2eabc62e90d8a82bd634c9f8253f141bb30121f0795a262552098515b175655c364591f24f7d0e29ebdf11c57b7fa686c47bb4a4bf8caf64ab5d62ee2fd8122b2a07e873a6957b2d828456f4bab469b167e07897a6c54fc8e9e39da436e27253c04f22e84453be13854d14746991b8b14d9b04f966faacb2152361d291a24ae87009419a293e7e2cede51d646ebdb66862b725a4819c5284a55d6f6fe3b934797fc315613353961cea5c964a02f60d7b91c82db2b518dcb67f82c32dec0f99529ed2bee0a57f59a9d7e309d5a30b5b117247703766af21f03e413578dc9568ee6f1cbb444dea7b9d35b416e503e6484c8f7c335b1746f65abc2a0ef56112bcdc266af56f83ddf3e17))
(br 163
(pk 8 24 0xf4330c3b84d56d93cf55878be6d7924c4ccf173fca8bf05bb21aad6f60637b91d6ae46721715e5cc50f17f26ea4ba93acaf5a057f10c40cbfecc3f51be68790ef3437738c1df2c79afa68982df3ce8a30d0fd49b2e4d2f992379f7a60f05c0d350d8a0d961157d5e324f687ea82c0a43df0296a83ae4c59504efa47d68c9e48542d2cb28c7aed7e722c89d348fda416225f9a7d66d32576afb79be6f0a4afd646cc968ac0d424ae2b746f14dbd03e5)
(br 187
(br 146
(pk 7 34 0x94229355b27bbdf6d0f374f954ccfa4fa7896932e9e4a2590e8a6b48e34d3f33a0b0b92e471be2896dad477f8dc926a806042b67fedea0ba046fd3687335dbdd9067bdaaf1ea04df865699d262437618ee06b91b7d99c1112957a9e5d3390eefe3a66e4378ce2120f12dfcf5ab0ee55b50b8d341647399a02e1e6e9f1314a4d3e126ac541)
(br 83
(pk 7 30 0xad00b67c2f3ae3e86c8ecf6fc16ab619f4754a3ac99994b744747417774fd1f54fd8dd35fd12a36f19d87446c5ccc9a2ea3ade33f5fd333b1b9650e5cae0ecdc3c34e84f624324ef6c6f096c9236596d1bbfa50ef19e5b6eeebb1bcccae02eb4d0782dbceb670edfc269539)
(br 173
(pk 9 30 0x37ce505f4d21d5a0a20b3b015fc87c05ccf8cc5cf634fac49fb9fe54db573ad1aab3f4940487c4895eb6f879be7b9fd4fa84bec349e404fe1dc4ae4731f3d9fa0a43e248fa7e1a7bca9641e90e2225394168d840d8b05b7521c051f9a4b917ea0a21ab89714ce7f05e54239e068d3334130b42f4a431059db899f5a933390589c5d2c875db0ee59568ecc2c67f60d11d14f669850f9feddc2e27807ad5b2a62893ad5c0bb961b921395d766dfb1746996425031ca54270f13ceb82c2747e689a82d2a360c2d50f05a5417cd092bab684729539beb7f1fdd6178bae48ed2fea25cf6fa433b3a95b42f6ee40c5694dc815295f7cf547d0438f4d169a9f67210f512fe20605a9a524af5e78ed5a08ad2bb149f40985cb4e4eb55254d3044117d6795d3ead82d2e29a1174727ae8bbe14fab33da363906874ae8841ed153f57d2a7f74caa7d1a69f173d5070425de5d2bd84bacf7865db7c3c68bedf48b77775b7dc8e99f43408e5edd6ff6f)
(pk 8 29 0x1041714a0816d7f486293712e6935fc29175eac97f46991b4d331b89c4f89de4c5133b104f2e20eccd485e130f04fe326dd8a1d2168bec6981f678ddfd78c056f3bccc1e76609740b560832e7721c3d67dd60a772b0ef4aced284cafbe1bb39d72a1d91dc81a3d7c61eab37d046624ae134a85edb0ee68dd76f6d40eb1f02bac1f62abb80f94d83ede3393563ead24b93fbecf23682294a76486562870227ceda937fa40cb27f08276e427058eb4f869fb806ba08e8a669f8cc66838260998df3c61652e4b158b543f70b298fd778dbd75bede31b92c16fe9d9ec4834c41487d9c4b4b04aee8a66fe9da7e55904cde30bf3d05b8c759d8346ed40d1309cce95035c9fd7643e57c3))))
(br 107
(pk 8 24 0x771d807a401bb67f289eabaea933d1b25e7eb4c0d7f48db959e22292b85c8da064bab476171d3a55aa96678bef7279032b8751659f5269bc4ddae5eb14bddb5d637bd4818bfe575855592f7cab4fc8d85e12f54109e7da40da7ed284185f50ea4bf0d7b14f4cb9d2142906cbb3d57bee514b159eae748ec5c17c8fbba28143ae546cfdd674ed3dcde1e3743d3f0921091abaad750a83bd1c69053e9046f0ab3)
(pk 9 28 0x19e33d36b704ea0f629822a72804533292ccf60dfdd977ece56490fac33b05ea592092c86df0ef5948365dc12c2f77d667628ed2ee46ceae6df423c779e373af957e41c13e440b2ed54c182c8d99cea1d62cb99e35486d979fa46e438de2fe5dea0697c4faf9f46f113685c1a65e233e736c154d8ac86f68f19b7cbfaab4acab2e851debf3fa7e80dfecbabe7dc10512a0b7fcd8e3c95590768ed15ab4fa1b03e68fd1275068de7bf527e22178abbb6d78c1b7e13392320b3b2360ea7c6f052f8223b0574a3f7c9f844af1a0445d0a9042ebb7782305e08f1f491f762e9d48d9c854260d208fd9f288fd25e76478ac6d218346f23675ef878447682c83fd0343b132eeace487ca078223b81bca079d9833e0a0167e81e82bfda25f81e6ef49d4b38a14c545274e28ee749742ee19bb345f82d2191c163977d1b395f46f3a4825fe6fdc4fa2f3c6f574ae08a92545414ea574f756f2ef86f4ad7c1523637be92e0a6fb3d5c9fc35742a72f4e2b3)))))))
(br 155
(br 107
(br 158
(pk 9 27 0x8f2366aae816945d61a4cc593bb84afeec778e0be3e31da47c688d93ca0c73cf0ca0a63778e6a44391e52eb1a2378e6eed1c471ae38ee2af3f2f3ae7c2378e9402dd8d64a8dd788d80f2e9c5d662cc9476321a2318ee32cf9351cc72cdcf9543b91d5ea4eebcf199bccf3583be83790dd3e4fe834686f8b11beb0d79e324ba5da914a7dcda0c95d69e02d569921dcf2510a24b8f17426bf46f1c0a5bd6b1d1a0d721d8c0d2e99798aec5ee61901061a4bbf1e576eb1743d9ef897df197ac5331731ad1a37abcd30dc2950ed435677e8d33d0f9b70b185acf77796865dba0ca48ee25b3ed3199ac6f09eb24bd69a929f616e6c6eab00dfd3cba62963afcd5ddc032ca924fea6799a176f8d7698edf093ebbb81bb569a92cf2cc79b4772e8aa94c7354d31f6a88ca2ea393e625134fa46f84f484ca1cdf4ba8a2d0dbbefa3b45bdd168692e8c6e7368b8e33f37f031be16d31e51b18dbea78d4c64b1f18c673d34df5da9c5)
(br 166
(pk 8 21 0xbe257d56948177c46f04c41a6afd6253acfc50ea9bbb849998bae7c3c92d3f579e6f82a6b50d6bbe63faeac2c352fa7c2e50ea4f42edd86b46d1a667ba7f7c698a2946ac43438dd4859fd0a3b0975897ccbb9f9a8be29593af3ed362b59f92b1b06c2c967d068efabc6b3e34c63523793ecc632ebacdf7940c9faec8d989e5cc8f3dcf6f8d3252399bac3c10b4ae327e377094f988fbd69afe679d6a4a694974ea197dcd618f9b24cf6fcf86b67cfc6a8fa5ac2c6f3c8ba55055a71a7596ecdfcb73315f7d1b169b2a5f5)
(br 81
(pk 6 13 0xeeff1cc6cf02c79544731cf8a2246362018ee375bb6afdea7a12e30143b95d1b5b89cd060917fd4c535d457baaa64f62b7d8e0be8db8ba4c4abba31ad)
(br 121
(pk 5 12 0x28a39991b09d1aaf2ab1417e5dd435b111eb46f)
(br 106
(pk 7 17 0x1a1d993109849e40bcf7d6c3b99cb91667d20ee667c537605590e952fab739c2ecfda9f8037f08f2e27cf9e5b668176f8ea6b3b3374addb424ff5d1494d55b6b514f4aecf27a12930ecba752361e2945a69fc8da7eae4fcae8d2aa2c2e7f679f5be6671aba75a1)
(br 146
(pk 7 20 0xd69f19093a6d4e9ac866b6591b8eecc690d35318d62990fdf8afee007497a4b82ed5833e9371d171a1366bb4c0de62b540ae2f56a1e00d7e8dcf19f829f079c7ad482f315252e35a6a380d712b85d474fd6ed06e7426d0b82e01bac3d6e734f24dfc8ba136be9ba253f2389c7151)
(br 71
(pk 8 29 0x25f9a688e5f6fcbb990f8061a19cbe161ad35441c65c8e1ae31ada640c977311e6a5aec078365e923c8ba9a7fdaa356232ce9cde86fff65c7703564639db3cc8c747da318ba24236e31060371cfe18cbe1e35359e8c957be1d8d73e0ea6f34ba350d6fe2e890d73a3505c6b1eb1bab41a74fe2ee780bc681fc7573ac635580c6b5a776a4c74f83b6aa4522e73b4dd34e8a45f0f11b32b72add442f7c52e30bea21b8bad067f4ebaccca2af2360f138647714bd398d61dd921c71f68c79aab228dd9e35d9fc4935e4df1762eba30594143b4d15deea58c3729333d2eb4183b9ff33ad088e6f)
(pk 8 24 0x1490ec3d6e510108c6920d192c992bb0482adc3c12f2516619a93ff4c4fef85d5a9745e8313c97c727d498f3c0f75982760b1a5f98f9a7e29090fea59a7e513c9ac4f23f3e5717dbeb7f527dd619892db9b7f4f4ba8d27f99453f718a51b06a8e07d4b985c6b11c35355821dd3a3773389a88ad88281f19c71ac38e3943a746b1b84b6e7b319d7833ab2ab6e3aa662e6718d647bb046f1c2ee9cbbc8525d6797c4703ba96a17dd31d8d8696e8be35b2f38d6ead46a8cd2edbe2f84ba8eaeb1bcc60a234ed824d0682974c9269bc81b4199944526b759537a3ad7aeda1d3c52ae27891d4e2e66aa12babdf431facfc293b1723627))))))))
(br 95
(br 109
(pk 9 22 0xe98058ad82dbe699be46cfc532f673694383d0f98a01cfccf578910df4abcfa4f2317c29c165227243d587ddf6609e5419254d326b34b7f37481bea37484a68fb66ccc6d2ed7ccbf5188770784bd566c061b88665fc27cd59b199720b9f8972a1bb41d699e74cf1bf9b483db5f2ab2d2a5a1ce5568d65f7c974ae29d6959f9b4ff0d89fed56c178195a59b29b14ce2e98b2ac71e18a94b90317cfe3ebc92e6992f8a21b94c8d4652c971fd4ba5cb2a234a84f3f2559c5ce91aa3c3556e50dcc8d3310ee318979e37466672be8a2777437f0777a289a97ceb2cdd68915fe90f3a4249e9f85c7d7f23288a4a31923e2b965798d534a2019c6bf1e505cd511a90d3178ce522437323ccb905b10ee4d54b878248d7e6e87ca86766c24f21dc86178c8069749b6aefba9b44142728865926fbc90f864ab43976790dab44834382cbb49928e4168f37847ab6a2f82f3521bd156f26a8c2e9a8793465ccd310c43bf19d2412f46534c514710d81a3143e1663350d3b)
(br 117
(pk 7 28 0x37e50ee473d73cb634cfe7a4f33d0584d3f579649469a312c3c2eab5eac760abe5b7136bd5565b2c8c9058bc82ebe47a3905bd6a4bca592d877579fc87dd374918d34160a47993743cd06e29f8eb8e3d86c751dbe6bf163acd07695481790c6fcacc3d29cf17c4e3a94c2e95)
(br 206
(pk 7 22 0xcf1f51e7aa48c74a995306c933a7eaf88fcf3acca7a863d66afa5a33e58afd295f5198bed06eb0785cfa4f175d4bada7a82d2a93d49d2eeab06929e8beafa55493eb41bc865433afc8cebcda4fd9d2f0595e627a698f282cd45f2c83c1ab77c8bae963)
(br 106
(pk 9 36 0x1d8d4461a5b00cef0ee591964b765c97656d659c64a464b80c32ef50e574994a2147c465d3bba1921d20c4b2196fc6028a1cee9248352779333381476dac0cce5744252019de977f45a254170d989a0c973b1f799b45dcb0965d3cdf5759b36a947ccc53e5119a0c8da2807819c41e1dcb27a779f5264a67659c62bf28bb3f0ba2999a2dccc4ea326772890b829e9869e42e7312576d00d2e5b1911be877951c4ce68869aa4b9a5c1e7a4d524e3733d606793b3381ee64bcd47369499ae6e21dafcf48640dcd8c4786b503c430b2a129c6683b9a65a4d56cbe26cfc9a9515d1a0b7f38a4ccfd65b8b6326bccbf65e1495966f94a5d9405652e9997e29719c41e7f17e90cbefcf28f6fcb9b67e12a4e38d9b233acdca225d45fcf497e63afbb82b9b069192efe4a5527f34ea7a866625ca6ab23eca4b97dee55a3c145f4d2e999eb5cf)
(pk 9 28 0x19676127d7b989198d850179db94d3972502ba92e75d064be791ee511d6ba5493d57fd475671d48c23cfad8f9d27f3d43b23752f95b494ac75bf27b055ea47512a1b63a3e7a673a96d49616f9f529660cb9e41677efc79becc677e6fa6cf52b57cced44621f291d96e9293a91f059dddbe7ad4219da78eace66c0be433eef93c264a95abc6b1ff90c9a666987d9665f5799e333c14251e865303be657fa4e669a3c1494ca416ea12f5df45a299556e67634a8ba1710cfac73891dca10dfde36fe161d4a58e4f74aa71ea481f21f65023e7c7f773e9ee58e6eff994d40b0eec2c8ea49de2d53abdceef96af3e9eb39d2472a3d55302e56af98ce6cc2d1f3058ccb1e21df9cdad85334aa712bb38bfe7d23cbd82c67a1afdcd82595cae919bd061d8779a43b0edcda8e38c68e72be98e28782dfcc6cff2a1dc121e25a32fde9cd89a619636cceeeda29aa6e933964243b43e9a4d7f52467373063c4be504a316d88771cd8ed498f6a63ba8cdbe1e5deb)))))
(br 117
(pk 7 21 0x3977d28c8d34d0cc8dbf1f9e82c0aa44379ea1ce5e48eb533157582af4fc2e484ea1d58ba4f5e36f992a98eebc0bee6517c6382d3f4e9ac2e98d34df6517c1e52754a85ca1ccff1b51ca5d45a1b294aa7e9a57a54d83b5243efeb042ee54fd8e4acf2999f1f)
(br 65
(pk 6 24 0xf50978c8ee50ee1384c5d5f92caa3d86c62a4635e7aa55d462e5df2be554a293b23de35773a98a75a9ad8e8f82b3)
(br 79
(pk 6 19 0x7c8ccd635aad3f2bab5fd0aca673ae3c0ac6c1251ca13fab150592f3c8f0bd082ebe59e6b298f1f2a90a68f75578d3)
(br 87
(br 109
(pk 8 18 0x9e767aed2beccda1a969ee7f636bb7d31774c59f9d6ce436944a7f236715bb3c8e67629f45c9d3fa0b56ba5bbf2355f99c270ee0f732f8ccc72a1da54cdd6f939d5e749fd9e86c5c0168e21b17651cdaaadf3bf213ad9e02dc503bcff7486ccace75a388db142ecf2f88dcb486df41795235eac5f72a7f221f7c89feeaf25aaf8d00b67a912d53069d94d53606e73a3e9910fbf88da9cd879938ba9505343ff21a0bb8d887ebe1dd89cce7533b33cad0175631bcf00b2bf0d8b88da5255d62d5663573218cfb8afbe520c0d8a637e92430164362ecb19fb94982d766ee7886ebf5e6173f4b2d3a0f6ef8be0164f16986cf73b103525a0fac82da0f439f366c9d9fb2c6ae6fa4443eecc17e1b170be5d658f)
(pk 8 28 0x4ff94ff156ef52796c8e52aec9d2d1eb1fee0778fc714afd66ca2908a7148ecb46a516e470ef1f1616a9d98ac765ecb11b8d74afe0b27e62abd08e78ece25485ce5273fb6a2c8d966374adc46d9c9061793b8e6a471745c2e9aefab465eb63fa536a729912d0ce90d52c8d0cb65d1a8866a96792df24729ab994d9e0f961f1aa3590843466a1df9b3e67454cae5335bf18f1ec4bf52487d1e07cc40586a432db9a0b7772999dbe9097fc91a990a60f920cc63457da87f58958aeb2965a85ea6357d2adf63a3cc582dd40a687ca57259c9bf15dfde6c6348313c058871a52487d8b28c51a9763d966309d5896e488da333f984c653a47b13a91e1e016b7295592a35975e6597f1a1322b03e4a527525be45d32b3))
(pk 9 30 0x1d34a5dc6b3c6eb00dd25a9deaeed06c74acc119459e91590d8c959e31ad8d8dc658cc784191dbe4bcf3d4bb1e12feb1eafaba86c3498cfa952ba85941ec3607dd6633591e96bfe48e5df319a601b3a470ef1e65d5a8510afc8db7d8e9591ec65b523e63c97cf753e4c75e05c25b418dfae3d8d81f1fe1066b12c6e7a841835e35d96cba4792d485d90b0b0059a6130d6caa12bdd58863667a47d03eaf91c0b52af935aac1e3eefa84b6cfc50df632890b07dd34b8872585aa971a4674f659ad5dcf5e30371e121d2a6b2b869a4b29d417cf4e86b2e89663175bf5e6fbc606c63cf6a7ce09ea758b3045dc733ccb7f2d11e0d4ad85abcc6ae2be28ed5d2d85dc9357c81b03e74a9236258e71abb49de987d0c0d81f616af175c91d85df2aec20c32c46984d7e7560c7c0b9ac34dd2af6277a568fbd5216398c906c2c86f95fa5)))))))
(br 159
(br 146
(br 107
(pk 9 33 0xe65b3547cf854f47a94aac160d35c873be9b25abc221ce28e8c7c3e6f92bd93cfd779be5578cae4d9fa9a9f661bd56633d1ab2477a09ca65ec6a6e7fc71f58e1abe965831bf292a6983f63ec5add64f1f27ce9a5cf7deef64f719345a0d2629b042495dca9a3935c19fdc472390ee64156ef66983b92e73d31868eafb627def8a62a167eb0634c3aaf4d31c556e31daf2b74c62e35279989cdf12e5cd6399e9ab9582b7341877dd0bd834d72268e2b893c8f9ac3aaf3bd938d309e7e1dfed496831de6496336a8f8dd16a7e172a9ef586eeb31caa4b3f4229777d69a0fd48f03e88b8b54d5c7105c8d668aca638510fb18c9020e5cc1fa8d46bca35bdeeb2727c22f6c11aeb40437a0598ecc56b14c635905be17020fdf68cc226f2c4396ccaf4664b208d657731bbdd59eec18d692f7b620934a6c2c9a042237b6cc6a48d67f0a6f477fb45626e09e92b6099a68df3e35a492c9592fdf8c113900c05ca9a4b54c1130fd88874d1013df29829678d5429cf9ccd6d46a6e00c77b9db1de72fe1a7b75a692c9794396ceb6602ab62954e424834ab377ea9)
(pk 9 32 0xef2d86b136d1bd21d2b3ea2d5d2b928662608b0627fa904ceef1523eb53f1ea229fbde1b12af7af2986b1703bfbbd4d55a8d2d85d16c7e660f8c0de22266a17633d64239737b3582c06a8a85e170ee6ac6debcd5a60a9eb0d7561d653333e9d6cec18a84c7295493aa7ff556adcbb557bb92f1aacb63a75bdc2e6763e830de3596c2e698ef6504af4646e2a6aa4bd95c6b64eaf2bfadea975699557be0e93f1125c51cc09e622337f20baf2bcde08fb12d36551527e6b47983c90122a3bd5994b6147a3d46b016658f0debc37ed12d81513c1f59b32d05c7abcce2241778ead5ef9b6722e4d90f8743bd86ce0eb0fdc87dca6d8b956e71423e28af4836285dde7260dee6b02ef50fe2b0de8f23a558e7adf7ab1404826321f0b8d61de483a6fbd4a8de02c1bdf8cc57ab52adfa2992a09ca6170abaa619ba4c599a123d3262e2b04f243730c46bdbe6d72a68d34163a3961bf9ea1757c274d1a6f18230584b7c3737bbc35ba63b898fd32f58646b6091dddc82e686692c563d4bc15561302ac8243412532a39703024aad805c80df6a49eaa4898c6a4ad86b723941292159a24161575bbc634add605af39f))
(br 158
(br 107
(pk 8 20 0x2a68e047d27aa93a2e63b897756251481b7143bbc0ba793a8de836514c9e46c535ad064a63888a42874c74214399aadcd3f236049e8b4c6f62a2edc85201e387ab426d06f6463206b5125d85376d0627d432d598e2490650e84188de06323bda84cdc72389438ca960201d065a247847acaf4d09915968b0b3f5de8d9549ef225296d350908955ea9f26cd622d438085ed06e66988c6e0f0ee03e3500d98900367569f04f457586e9605a23b69cf31946e3315e98e4d46b3eeb4e916a4cc6e3234c9e00c4e83df01ddc91b3530b77ce759b0b8fba1d3f2a93d1fc5)
(pk 8 23 0x1d63adeeaeeaddf4ea3e258dc2e8d3c1c731ebc526f113ad5c95cdaed8a3326a0be61a5564f08d8e425c71c2e8b4aa3a111545e1a646f7c1d526597482ccdd78a0e8ea88e0b1890e3fa8229504599bc416ef7a8de174d8a896bdc6f636cdd6653583a953155e8d835ee139be45e0dea220e97446ca65531674afeb04d361745ca13ca7598c71e657242813331d05ddf683629bdea5536e8362bc71e1be5e6fbac6bc1278ef82cdf62bf52c351d5a20a8d329416c168365e2207bac77c16792cbd44e78c55bc6ef63b931f8ac35110ec84eb1712d78df56a3d2c266a11020c94b05d3c96bd2a6ae4875ea9096894c3582c046b6f8d74184bd44a7d47f14032a6f896c9c83190bf39f))
(br 179
(br 107
(pk 8 23 0xa53f03d76ad193d7237c3d1c719d3470ee130229019a0358a327ae4ff2e237420558a35b947db53f0b84535a934ea297f4f3d91b04bfb892e094f84e4f53ea0c7bf8a23a51cbf8945d347d42ca19f9ba7d4f1ffaceeef7ea23bdd788e7d710c7bf5a0d13f8946eb39f1a6b87d21c40d3c0fab4947589bb1ca69a69f8c99238e18228b1a742751c9fa930792ad36f8ca1064115e2c2650ebb25b313d172e11e3ce21dc269d49aec69bd976fd3251b08db902397b7fc7)
(br 95
(pk 8 27 0xcf59e9041e3584378a159a63e836adf320c488e2cc731e6bf8636a04127f4d934833f540b5b82aac24a596af250a90f9048e090262e19b5e949359b54934c64460234c25d6c77f01a22b61a6028b7587b910441239e34b3f4c93d2301eb104d30e5fcd6628d6eacc629eb030985e577f12c150d1978d1ab50d91d26098114d79278f2a09254cdfd2ee99868d5a027549b7c27f5)
(pk 9 27 0x1ad2d9695a43a35e35db0cc6af24183cb61208bf482ae8083d46dfc47931fe68231a4362411f504741f5801521d33f590855d8b044d312aaf5234f1c414a7523caf8a237a85eab2c93c247f933bcea09c7351e9eeec147204cc1784380da3089295c25a32067a9d639042f06a8ee2ef06e41e5946dba4aa9af1fce4ea466a271fc46c69c5ef8c7af3199cd4f54f099d5020ee4b7f36990b8d48da75c8d331cf57fdf1d0487493950d3726b8639351cbad8e714e92f0bcef7f0ef058c746c261a2e9835be34cc91ac721316a0b61a380eeef3391a74469d72fe02473aad309359a4fd2a7275079985cae2a0c742642cfa172941694ce0d759d73a6ffbe28a8091d59fac8db6ba6173dcd3186518fe12223f89ceb7b55bd4b263068cc58ce8edf416353ab927e0d4ebddef1455a0c1534c226357bdc9ec1b1d162a4714c2521dbef52db41a0b468d7d8023bd64a9a675ab9fa8f0a4b21)))
(br 107
(pk 8 26 0x711e6685bf19294adcd26d5a4c47e484c473730b4fd54722b8ed063ab8c3946cd614a5dca2cfafe14a3a78a4cce2574b89c1fd35de2062a2596d26667ea098f1c6b6839f0e74195d5aab78c8e7f3538f4c41291ad923903c9f77b61ca938b748f8a63acdaa65b4b9a9fa34d8a4d46c9e7509d3f6d509291f0ca8349b6c0847bde7cf7358d33f4940fa8325d0fbac15c7330541681e0855ae41adcb8caea1df046d4a069737d1c0556329320fb)
(pk 9 25 0xc7db5d84c4a5d754ae713f822250599d8608fb318a99447e0b49b4195d7634cca08ba87482d1b19e2a5d5b3411416c5551d422b36655698cd630c77a58883dd331f7c13299558a631a6bb0efb89d25b9b5d89a81a0b1d331503e9099428459bc37caa5c45bebb2aa0b56b419482b8a63328d31ac163c35f25d608bacc6ae9d58aabf18e4ea648efc339275792c9344e3909c35fb891932e091773dd05ed8e5eec58b04654c326c16724dbc613bad9cab4d471defd14ce99eb6891cb2db14c64b62616f0cfd390120b9b578d633ba8df2604f7db6c3013fa69031755ac760bada2998d31d18734ce0282c018277938b0641078de37779a8f26b1e3f6ee95628546b07aacd405c8e4ef1b80a2b26ba6c519e4d1c790122b73740b007ad2a4a4f628de456c833a60f5b0ae2b20b320dfc6e025b2399f688ef13254a427394167be299c2d5e9ed92b3bf7cfd4b9f)))))
(br 163
(br 103
(pk 8 24 0xc308d85359de8d9ab9b54c69bfa397799be4eaab2ad6f5713cd63fcd19a4daf04decde737d639326089ae54118f2fd266e7b4311b4a8f93e48ce67ec10a5239c71b8898e86334a9ac0ca1887eca7d619295f747c90682d40b608341760e3c7814906c7bf30d8e4d7f75fa86aa4c3476f0871f0cb955964faa0584eeee3ffb499b4668919923a0c83527b77c82d0798c733dca549077ee6370f02abc869a3785ccd6f2a655755fd2890d5f0ba6adde437ef9c62af1eec6fd7f14c72fcdd8a8d9cc791127b157f2a0efa8c9ebe5)
(pk 9 28 0xbf3885f2fb14a1c1bcd26a4819cd82b6498cc36ec0dd10e63a2b0be74daa6ae8a3781bb4c3a98c846f9955d632fe1ac4b844bead3071cb6eb1adf904cf7ef33982efb0b05f7782aac771ee34cd776e4517b559b875351fb5331eaf98773d27f765575f8c32ab4d578d264dbf130bef1aadb464fd331a6df352cc581abb4d33ccd55564f578773d0b6e4be37bd46e1e39999cf0e5c971dc9e4bbfadd5a131bd5c3361b88be2ad69d42722b098dc7134c8daa67fa10281417c30299524348b67ed4d143dd88da065911b0f145869a591670b195daada8e634eb5c9bf5e7367f5986267a378be8c5fcbb1c4dc156b8b7cc7f56061afc606ab9c6a12849e8c6ef26d5584c06943c7956cf7cab594d1438537cd647ebc46de438b7d35cdef1dd646cd337c69e8325cfb8a06b15354cc2ec74f04d566e3caa89becdafd33c71c77b27df87754d8184eec6fe5))
(br 171
(br 103
(br 179
(pk 8 24 0x18fbe4a35bacdf6380ba94b914192bec9787731f0cc93f8fe9f986e44e639cabece61e8a63944a60b0e3521ad1b4707534d906cf02202ebddcc6952972da2283035fc45f4cfe64a0b14189dec8e4bc5e60631c3447ab21b1584c5e41613b4c0d3bdc663b91d5d64bd8e35d7dba1f544eeee4c84354cc8e31384bf9d84c21476e8d6ae6ff54a1d53288925e40c6464b39652a57078093e67c761986fee9b68a0c443abfea5b8652d57ca41eda6fa366ecfc95283199a6c6af339d40d5d93ccea99d48652ab07a52efd863112fd9a54519f0ed0ce9878fe3bea5d9d4a4645c541afd5d8194bd59ec17b01619cf5840d1b47460b23a0f3bdeecf19d9f3eafeb3acd682dbe45b92eede29f519e9)
(pk 8 25 0xa4f51c89b688d31ce1dfb030eeadb4b2473d4e7a4c34fea63bfa40990753289aa55eada79231ad597ee967919a94556132ced9ea11eda5b78e47669f4cdb54eec4b42662bdb3b36fa4699b675950ed578e1264952de1adb095727c337e865d8c8ee37c447f23b78eb3e3ff4b920ec5e6f1ffd4e939bbfa9864e31dcbf2bc337e264143359ea0d05dc33a8ec5e036feed699040d6dab10557b661b521877f6255e413db2c84bd91cda58e7a86919b826139d376f504fb47224957a94b682f735605fd2220246472187887cc3e9ba58e6ddd9e4fa080aecef097beb))
(br 166
(pk 7 25 0x78fc7cc04ae4af634c2fe493d7bb9035f8ba9f0e7e37bf55fa92ab54c2fa16cbc2e7d5127cae74eacc864a3b6558796435b9b905c957eaa26a868cb5192feb692ba659079a9c9ea44381b6d173130c687ce605561322b328d37b256d956ec7318ead1fdd3318d0b3509bc6172ab6ae29ecdc06f347)
(br 182
(pk 8 26 0x12e6b314e935cfca58e240b3da55ec1f184903e46cef098e9cb9e4e3bf2ad280ddf9f45601aecf69216e984b9af167e124e9bbcdf27f14afd0635a51d4de23e2f0475ad181812daec2485a90ed1b25c5fc717887c443bbb869aa61ae99925d5363956da4771539f181cbcfc035aa6617cd32505e9a356da2a71f7625d44d65d944c8763589e632058a2323776d6096c0deee135d87755b506b2880b418ba9aa34caa79336786aecef1e7a64b8be946f5786b74d4ab58246f6c3acfccfc714ca5be9aadae9b4565e0191dcd8bbe96adb1a9e7046f39a511c2f9f05eb6130f3994a3422660feb)
(br 94
(pk 8 26 0x45956122554cd8cfd70cf5298cc9f826d219b0255c425262cf1ed03444c8355f3292bf5b3b25dea2832063c676b6bb6d6189c12a9b9b7f43b0206d243bf654ed3206da5b5da381a32ae8996478cec13cc771b85245f5fa08c834ec6b0bf5611420c5bd149f1320617335d964cf0ddd5357bac77db045f4d1685c5f3fb7ce797303283324b187cabae949e21099d86eebb091bb6e2817dd45d6d91c35b53690355302355b107acecb772cba735412c723ba61373571cc487986ab6d192b449d78e55fa8773a7b60fe9)
(pk 8 29 0x1065d53236ebea34c26a49992f33c85fda54d6ccf12af37dfce7765907b0c4e11b471dcf5568ba0f1ad7eaa0d3412a95de32360ef9ba68e7b5b2c83d87d6758764f957cf3c4e4baecd3288ba170bb5a0120b0cf28d9866b62965c678c1a597b0791776d4a487b975b3140944d4263743b2e0242d97abd8246fbb9ed3fea7657093d6ec1335ab41e59db03dccdc4fa92ab12ef2266f835a29c6755fa93f4cecaeb4c13ede3221d1c87d49cc5a492f7f4ed5323ed302104fd3292e33a60426bb61f309e2e9366a12778e0192efe23e4939a06095b079645e18c179ac5bf6ad3b65ec76d091ee2d53141b0fd5d32c83d7735422f7eacd063bb0dcc224585e1dc04b2c373cf38caaa11ce5c9714649ad3f0b9cc2fc7e919)))))
(br 146
(pk 9 31 0x1f4dd9731c0a53334b0b4e6d978152efcaa6387865de3eb197edd65fe33da09b4b776d513f1d342fd609ce9cd9726a83c5f09db116140b8e41341cbbaf982e1dc4bfbaad9a53e577c7ad53c7b5d6d079ea43bf1d8a9f30b3075dc2e8523eec2f9ac35cd108b682e97cbdb638e28798fd67777d19723152e1109208e8303fdcc2f3c65342e4be0dd6e49e577b09e7edac13bd7ec925b06a3e020a9f734d395597e6b67a95b9052e4f210b7d3f2bd695a7b7173092dd36d75b6a4e410793ca20425f89cae9fb7c6fed32497944b21bbb24b929fb1d3562fd42da96d7592c0842452656e513d62c13bec50ee6e15dc70b822536d2b9f4bf0aa49e32b762a7e97a125d8e59524f62462cb829c4777377715befac5b9a359ca38bbe6d5aafeafcccc697725344df6cf318d7cc1dcef73206040dda214f38d3418c8962536acc71928835c4a98cc29533bd3eb746903329a7bd58a277f31ed32e9a20d7be8e38806e4a68b6e065bcfdc9490a67338b41849552d4944ca473bc2997c121099f3f1b888daa5ba574b93c9792d3f306aee394427206716ffa8bb7155879cd1f05641b688c8dc47da4f1ccfc0841e1271c5e5)
(br 106
(pk 9 28 0xbba2f81950fbe0f0bdc95db55106ae8a6685c7d8b27c209dbfbbe1305f9fe65905f711dd531b9cded81f343b3dcbe594d359355108b9355dee5c0a3897c2ee6da42d35181df32876833303c965b4114a7876fe8ee3fa1fd303f6c2e44334ae27dfcbb690b097b23f188db438d597c02d1efe998348e33318d7ceec72051f65cec8d34ae2fb450ee4b88bd90311f33db7d1b25c5ccf0c4f94c5f5d9185f27a2c285c4594f995c4563b8fe97c6dcb86992e64626f6da399a3242c0934249f4ae018c31bbfbbae2d0617f456d099f9cd7ee6535274684959b0f0bc2e1a40f05a47fdc8d421092fd5c97358e67e4b992164f89f1adcabb85c4d25f2bacd8310f2ea5a0d1f4862127ebb6e9b8523acf9dacdaecb212c90be8b06fb27e7546230fedcf25cda46121372e9623b9078cb4396efbe1bbb450ba7ecf08b7d26f7caad146925e6a3fca468299da6acdadf7497174585497113a998c6a45ffb7d0ca5d6e1a43a0f4d31a7e8ff28ea8b17d3f01330bf3574ddcfa1)
(br 101
(pk 8 27 0x17c2a12cf05014591c38a963a5a4f5b84c46d1c34972780addb6fc272cb41cd25dcba61c8ec9602e9cbb41f325df47af4e2c47c5dc7eb36c59399a3be088b63cb8cbacaa4f7b0a8720ef821df39719287524bfa853db0f3db6bd508472cf638deda327d56ba982e68c7be799e1d38cb96e67cbb6a367d7b092dd181620c31dcbadc3e8fe75a63a7954462a59b39a3a118ee23bb41cfcc705e09944079b6a92c9318de373eaa64dbadb4415efca3a92fea1cead03e555be78a45f4f0a8a769eb10a42d07ee23e4f478ba656831b944aaf5ad969f48ff299829366b)
(br 91
(pk 8 24 0x1348d1bdf9566876264b52cfc733c4e0ee8e5fa303406a9c76d078ec8fcc4d163648cf3b6da08a56e63cb9f59791a56ad72751f48e4da108c727b29eb9a585b991b68bad5a8fcf815c77a9bcf529575766b15c57bf00c13faa7c4d9af7c726da3a7c8c15b43b37b4181183c7389552e11bc72aa5d355cbbcf14187718cc7bf6498e9e2ecca150ee13bf4d7f704dfda20aecb766e25a3a3e9f09bdf359567786bbfc2cdf1ae340d31b2f7a82992046fe5)
(br 71
(pk 8 23 0x8dfd18ee21e08e8f9a581a5204e6b207cb8045e3233d77cdc93bc9615683174472366b1bc9b32aa6e403860b9555a634ba08f695d9b8e3b6e9cf86b0b02a4804c81ec79a0bffa31f24150371c3ba92f768a23a0f32340fc78f8835627e1ac7208ed3826f80be804de01143a5ad3196483798e7f0c297f7c6cf174be324e5562f8c88f7da50837309db6ef00383353e9b0beeeed0646dfd3bbaac3d9412f0b19ab731c8e6afc64d9acec4b12cba324d6170ba17c72aeed1f31805a966f12c05a65ed81bfa37b29cd769e5db9869765db241a37bbcbb4d89753097cd1a01a6bd8cb6aac6f241bfaa49dec2c8acc65da6c080556cbc6f38a3e327bbf24bb37e5)
(pk 8 27 0x5f8fef4ce6c53fd0d6870bc7c4fe5cab468b2f859abbb11a7eeb4bb418a0c2f7b78cea04e98a51be94974c8c8d0d07ef9bef512fe356c7cb29abb61809165f0bf3630102beb6cb659093281e82bb6181ee9a33dcd605018df679d91b0e346e23e6c4f96cec82b4c81965341ebbab37c2f4d558981f35447ecae174708e413b04eeb0f5d965edb69a3b8013b52f523008dc033a97c1def89c9bcd89f525707bdbd6ad86174fcde11b34066aadc738cf02e4bfa8eae8dd8181e9796c24a23223e195d15324b771753f3bc70d0604a1c6b4fd9fddcfe835d3977ab0b30b40db446e0bbfb760062404c98ee734cf6f8bc8b0bd3543ce71fe5)))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1.result
