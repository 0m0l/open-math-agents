import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1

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

private def cellTable : Nat := 0x400356001bc789e1800291e077e000e2779dd8005cc00310edbb4771d980068c00386000370010b8000cc00034e9ba4751d13aae84000ace7b9d0001a8000e400050e5b94731c939ae41d671e001b7000208008840005ce1b850001e382e01c46fce2b7d001008000c1bc6ecdeb74719b93aedc40027a0015e6d9b536eda4002ae000b46c9b1366d81d86be00089000f435ad64003ca00045000e5352d41aa69cd5b4d0006434ad2400342001c4689a1800659a067cd1b3d000ea8005119c66e000ee669998002b40034e000f86599532eca19864cceb246b9918005b40023e0019a6398d31ec640012e00055000fb8001098861e002090003330ac218660cc4b05000288007e1805fe001ec5f97d302be18a5ee000de5e979316bc4001a6001645d9758003b400150b9ae45d1712eeb84002ee000af000458007816c5acb6ad45b96980056c00178b3acc5a1658005a400364b1ac50004a2c2b040034a001705795d2beae16456cb7ab46415980013c000a4abaad0010a2aaaa400104a9aa5000398000640004e0022b0010f29aa614e52e00212529498008194851ca7a8d0002328aa24003d4a1a84541412a2a04003ae001c64f93d27e9e40022c9da7500078800289384de000810004626a9a1364cc9ca65000ac800381304be000b10005c8005212c4ac96a544b929262944002ba000e649925800344000d6001d1000f98000312047e000244791d8000fc000560021b000a02328c40000a000024591522e8a11a44e00014449112368811c43c90a1d0003821a8612242e0011a429092468412441e00175000758005bc0035c81a044110120a801063fc939fd0006b8006a4003247d9f5000c81f27c0fc3de0016b0003d800190f43ce001083c8f1800310f03bc7a9dc3d8ed8005fc00328759d500030800170e839e00063000ff1ca724003e8719c50003f1c2700e637e0014c378dd1d26e4002c6000c0368d98003d4001e46b9ac360d51b66a0ec34c7e9a4560d18003dc0036a00119000ed19a664003ce001de328c9800840c831c6598c338c519e624001b461985000ce8004c4001745f97c300bd800494000f20006c2e8b91765c0bc2dc6096d000a98004cc0010c599642d0b180051c001345795c2c0ad8002dc0033e001ac2a8a9156540ac29c5a94d000b3800330a428e000cf0003a800160a027e000982789d8002a89c26c50934288998007740005a002270011112a4a40041e00012248911264840003e000102388d11e4609622e0000900003112444000444390d0000b8008608420c4290422881800808801fc4b8fd000fe0fa3e4001383d8f5000cc0f23c4001a83b8ed0004f8001bc000be001fa1c8710e6380741be000b21b86d8006106c1ac3a8d42606914a3440031e000a6198658006086418e000cb000498007c4003b02f8bc1805d8004285c16c308b4188598007240045a0020b0001d0aa2a05614e0001c148518001305013e0020d0010209a2604e12e0005b000240922404a11c2b88d000d808a2240031a001bb0003b082200420fc2187d0005f8006040039a0010c0e8390761c03c0dc1e86c1603580052c000f8198650007e062184003de0004a0b82d8007382c0ae000690010e8008a4004481384c0a0258007882408c148440a8218002382007e0012e0781d05e0e40027600186068198005e01805c0d82d000df8007481404e001b8048118007001003e0018a0380d80050c0012005815000508002100801c0480c0300502a0203400c3380434001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x8010400300000000000000000000000000000000, 0x68000c00000000000000000000000000000000) :=
(br 160
(br 173
(br 126
(br 174
(pk 9 29 0x2b2cdd78e414ec327e590323bb326b492a575ef0e7b7322dbc47fc5ac0e39b572751ff3d2df0df1ef73487c2b1f96696f91e0620f2a166d6159a47e4aaca2c06bbdc9e5733fb18cc86fb9fbb3ef26d97a71c3ef8bc423a77487c0602c68f20b8e794fedd84f40b7fbb959b424033d59f5aafcddfcab599254d6c62fd672e1ffc497812ff0c1fb0f1c4336723c2f51c477bbaa99695bd259902d709fb8faa453500dc8e5ac1fe67f6306d093dd5dd983e71d8d093f5b30c0e7bb9273a9767f1396cde468fb3796d0ed40e6921e6de924b93d27d3249da10c3b9f723a7cb3531c73f6a39c30fe162061d64d4066f186ce277a27debc41decc9143e159519bc5e7fb3942ca24c9ee1fb8e6f493fd8ee264b3579e3d48dbf1af47691e9cb9e438f9a90838d195ad7856f96648a1fb92cc785e9bfdc9523899356338e56be4af5f91ab31edefb8993491cd5d66c394721de22bd930d9c72bdcf752881d7ff14a77c2d42b3a6a34f4b33188616c34d9b3bf35ec361751679f485ddecf)
(br 182
(pk 9 27 0x115bd66762f035ae3d078320f3219d5189db7b1acc6315866ec433a63f6ea77abad780728809937fec20be573f69b73c9cef9fc93ae815517692de5fb28974895a301a6c3a1704e33835b0943eaba546d7dde1e9bc2d27330adba2e96bc7edd9842ebbdfe3c21e80ac5169053764d468790f8b019fc276b162a25946b5e3f1acdf1e51351eecbf70b01c1d68e748303a1a3f05e74955e2882999a0c06941dbb379843396c824d0d13cdab49b7b2a8b8614f7223a95ac7f06f85f9806fffd46030cb327f837c3e72250f81c44a272337b103afbf740b01d8c0714936b6233a5cbb01c66721b16eb5e6f8e9349e1de4a033fce4c68206abc1f0fda740697172685c4e5d877b3273cae9c92ca0cb3bb0698d290036444a2e6aeb2b9d3ef5db5c726311bf6970bb274a2537504cc5dd326adbd871ba4ed5e1a20c013dc987a526b7321e6b0fdaec61dd1ef2f87034ba44d8373248acb41f49031e51c8fdde2887fa8e4879c9be4907d4a257ce93a876bdd4f92217b90196c1af43d3749d094a45f0eed17daf01baa504ef5bb0696c94fc016ecfe9d2bdaddca833ced064ac7c7)
(br 234
(pk 7 28 0xaa34cd3ddd9a5096dcbb1a49cdd4a4d92b40ba3b24e8270172b6434dd4d8e859be5e935f30edd4748ec3de16649d274d64a05a310f06a6c41add333744a814749b1374d2cfaa65b30106aba5ff0d27fe6c33f4976ea68d1d7bcdd6ecd19bb1d7f90e43ce8f8d29d970733cde515de47)
(br 180
(pk 9 25 0xd7817fc5df7517d1af78644bedde5427c5fc613cab22f89d7ad797ab40bf910d34789dfbe5207ec5a9aef816ad533e2f516b39764f0601a52f88388e030d21e171392aef5977cff64197d093fe44f9bf12e3ecff909fd7eddbca4a350711eef47834ff741f299dd77d3a0b81c3e7c40e179d1aeec17973d294b67e0fa3fcf882da2a6264f0bbebbdef03fa664c688db2c242cbc6b1f12f497a6ddfcb67c529991f1ea482c784774ec6a11376e3e3f21f7f68b531e9431a1959baea164f56b5e94c192922110d2541804bb6b95d2f59deb6e87b5e2f864034f39d69cf449d9d93ad61796dec22f96adcf0ab5a26182c3bbe42b2787d089df8ebc9d9b469380b30d56ed127ab494a5117e98d0fa424158d886b98705c1784b769de6f0d6128e5b2510809df2dd7484abaca93b778fcbbb4267600c0e1913624a836df66f89934df657b5ef491c851af977f7472449b688b5021f75a43fc9ec7ceec9f2516727f665ccd66dce4d2b2d75b0041c47117a43c7c22de1ac60ee43fa648bc470b96df79fed7d8f97e4efc24617f23e762d23cd6523df0b08df90f34b91ac9ee6aa9a7f5f9eb5e2f1dd36dd0d1cc1ae40c06c25baea43c890928d676c6cf)
(br 228
(pk 7 27 0x4dbd1e117a36c85cd42b075660d9e5425f24dbfe59497f8ff3f29a342b594ec7e7b4d89d0f331266cff0bd761c497ad19366ccd494d98ce0c628ee90fa426779bb41cec2ec60ebbccf2bcde5b6bca2dd)
(br 185
(pk 5 18 0x18c1a9b0f944e55d33da48e6af8bef2d95e19c7948b5e33)
(br 165
(pk 5 21 0x4a94b7487878529735951909a307752bd77b5e0d178cc8e19ca29d)
(br 240
(pk 6 21 0x3fe1ff4c6a1b7f83e9e23decfb3ad99fc14969ffa3b061dc8584617230bca44cf877507d8d3b18d1c1a69)
(pk 9 34 0x187767624b7137064a87d1d1b5ae4f0b9bb248a3d726b73692749c46c1bde34d3275fe3d395d8f481834a6ecb8f4947a3d9a7b1ed59b07e5c8d8e8c28b3fb5cd6e69aaa63f91eaee1c43caedfb05dfee552df00c387fe1f1d3464eb190e5d24e8f92e9a1a156e63874255190e951ed47fd0933070c2a64fed983e909c8cd5d27bd4cff3b107ea412394406eed1e43d04064f358ff7bcd1a6a5dccdeb2332d83e936cf3fdaef4253bc3e631a98c4bca4d1b6e1a9b23def16a2c54adab99cb3ae54b633df3779cabcaff88f9d1f0c2dd3cfd8dd263ae80d0fa056c5ff2d902e54cf6ae7ed931e8ff8099f9f47aaacfa5b3266f0e90e6f7f8036a5b479bc1b091709329008351e634b8bee89d07d39309ff3267f8ce1c9d7bc7fdfedf24ecb9bb7882f0905e3c1c816e83ea12940362dae7a05ce9936ec20ce82ec9b993dba6be12058ffad8705c5bb664eb76fe6ef68ffd19cac79381f466727a636ec0e4b706c4f536a6ad02c662524e332cd4fff0a4c66cc1c9b4b7376ff1047dccde5b39874760cdd31b768e440b8292ec7daef21086ef8d4b7c882fba0f89a948567228042f95af37487dd7cadd413f23abbda401b50d07c5eb611d225177e345e5b2cce60e1c8eea1b)))))))))
(br 146
(br 162
(pk 7 30 0x11e0a4bf50a849ecd676205693aacde9732bdff97c4923b3168d2de73949764b8bed40a75d3439dd86c40b224f9ccb882bb38fcf7a4c66b87015cbf929397de0d8853fbabd184350b5f8dd9627ad6e77e3c2b0ad73d96649f93ab938e5a2485e64be1815fcd57e5e1a4fe173e82273c76eb9e639d8bf42f775667d8b)
(br 140
(pk 0 0 0x0)
(br 115
(pk 6 17 0x27276695fa0a1e5f496f3468498d3b7de16e7ff8e0183897dc7fc7d57bb0f793bb0192a81228da8d89d342df8a160d6bc380ebb)
(br 202
(pk 7 23 0xe67ef5f2d78e0d2fb1f911ec6c0fdaa0537c743eb82dd0e949b16357f21c1a72137c8f067c825564d43812de23b77af03f07871462f7286f6a8f0ce4728b9ef4ba8bd841f862f1d1b0bc5d5671e0c73f2612ed16d7850e4f5c7ddb5e1b1478120d05fab747e599fcbbf701c070173c1a878123d3f23d84dda0a363952b5e7f38f0e5da2da41743a76af)
(br 180
(pk 9 33 0x468d7ef25ca28d3c2b22fbe4f781cf5364192576fca7cc2f6f110037c51b2e91f8bc0428aa5d285862540a168f39028164a3c174161929bdaf599712b146e63d2d117fc2fbf88dbfe0eaaedc179f120c6fcba89514f96a3546ba97c6bcd9aa6bd4ef0f525d5cc5eb3a69ff4a0125622a53af374c294910bd79e859cafd4df27a54ac84f280b1b1336244d1bd22e94ecd53ed7b7b0c1ff3d4ca5223779297c45b8450173c0b1fa74a3c26f9042dc6bdefe24dbfff9403b57c4e51e7fc2f09dd89c357af8904029743c7a9aa2c3398b0f8a6060bfc9bb7a6f37694888297734e62f6dc163617824849bc3f161f9385bf11a9e93ee5772edf123bb7269fcb8ddbd7b1ab9852bbc8fa848dad11f6f49ec5af897c7c4bed7054d7f8703ec2fba7e8d37888dd94bab0909fd1ebf21cbe0aaf3e4de7a26c4187762f948fc050e4787d07de56e9ef094c975228b97668e5cdd1ff3cd7a0a363d1e854a750482ee69b272bfdc39dd9bb1a02c6b5d1b475cf872ec226f7a6ecb470fb95ed78d7872701fd217cf7f183)
(pk 8 29 0x398b40e1aa63bb742dcb33e5457e72552fa6cf97b17b5c6df728bf76dc68ebcf90e177bbd1f27aae90b5edd379447f0e17f481a948ce438510fe9209e9b203c1936acd57e8f01cbc727e99f0508a5cff17a69aff74fb740ef4afc522ab661ae64a3ba524785558677a40ef7179f81ad189a45862fa981cd1816038b70cef4bddd1bb5ffa3e3a7a555ec68237e52e4fbd0742d16469f9f20d656ab42cd5af1f8f9061d7fcf1f272257a4521054241c9b860d27e5d16411f8078d8f21c7cded79440b0b3fed26bca61f17ea46a38062f984f4e57ff1))))))
(br 122
(pk 7 32 0xecc73e1f3fed23d1798f8e0a7295e5d825233e794e3b924874027292a634d7a2e9fe7b169fd67229cb5d091387dc71c73dcd83a8112b2555d929746c1c4a23568594472151d1b4bb8706dee0306be233)
(br 141
(pk 9 33 0x3e47d6c5af593951ed9eece60a43e4ec0e0b377608eee7c9b3495e2e4947dda6ce694af128523fe124cf105d3cddbfc93958938e8151c6f81e38069f67846b634ddf589f1b2fdb9bf80a4382c6c927376878361f47acafdee0724a7d5807e1c06bbce614c7bb18d9f1a288c8f7bd93f65b73fcc513c5f98e6cb375829cc7d6557766f55936ff6700cde4f2d13c0373920bb7bacda23bdd6c14e4b3dee49ac864def956c6aec47251b703922f593fc5f35ea64e25f91c736b79cdfc9b27aac64298ff343cadf17db70cff97151e2e9b56758accad8145a4b3e622b61759490c8be2dd9c0598d3edd42cc8fc7fd789f40dec7f2ece533d4dba227fb660a3fc6d95b32b385258ac547bec437bfac546cb47f2755a3565bb16f5c5fad7218c1c949373c1b23872c61f1f80e038756a9f583e4985d1e2706b9e5d836bf23c6893dd13c943a75a090b534693d5e75ad8c2bf469cb741acf6a0391c3f03f59a4dd49b8ef7056de5cdb9bbad0c8da257b42ca27584355cc287d5672b6651355b393bf35ee3818ff2ff139806f743a4d4c4e59be29b3e41daeab01da8d30b03e9133)
(br 165
(pk 4 9 0x1ae3f3b9561e7b0cb5e143f8721c7c5b33)
(br 121
(br 162
(pk 7 17 0x47b5053d39065ecd20585bd20d26f1ca7d630a6df9ac2da082a48766636eab0f19bad0b4971ce4ec5bbd40d198763d50b2d8cd1a153c2cc4c929116fa8c67a1172e7d5957bafbc5a695322cf66bf1dde99f)
(br 132
(pk 6 17 0x25a6cc9eac85b24252d46eeca7d43b07dee2eaa1946deb5ef48a346baa1e598cd543b532d927ac32d40bd59726d54d7b50edb74f)
(br 200
(pk 0 0 0x0)
(br 120
(pk 8 30 0x2cc96cd7e2f7a4ffa1268c2ddba4ab18d63d1d0fda5566ecd95dea31a887fdc773179450e68d8c479f574aadeb5e13ee3a355d03afe6df6cc9e284a3cf7ac3778e8742c0ec64a9c9caae9425af55f3ceb5598c3fef6f43e6bcfa6dd528a2f790f2e6cd648f9a59ea451e96b9a2c47ab0ca6c287e4aeb0f8965fdc7a9b0f96d0a3d34a39ef2c87e5c63d78f52e94b6fbacc731f7a53e00a0d3)
(pk 9 29 0xe7ad2e57a6bab450f77c9f51a96e6142497877a4e4873ad2ba8bf8e1af5bd3ab949b863d07082d41c79d83a4054df2cdca92932d41b2551b20f58c284f4675836b630b958cfc746b31790b3f3b1bf3aceb479cdc71f6ccfc4b7ebbc75cfb1ebc4a36fd55d6342dda599c87fc70958c1fabe79ef1e920b8fd619367562cc36aeebc4b2e71c1b879170ea23d35ecc9c87ec6ab695984e15de0734694f7a6d0f0fc965d0fee7b83ec62e221e8ea2edb99325ba2e5c5be556d3ae36e79c74a7ed7aad366ce3a14253d30acb9b949254e54d8343b0ca69367ab6d99c70a859440e0f96d362ed208d57a88281fac44b31ff7205bbc39556967c4987f49e9f71664a1905ea288bd31a8cca503afc5e0bbd5324cd3ca6d4e912b0fc9514011d81d971e8512910cbdc94c3b6e6bdd)))))
(br 200
(pk 1 0 0xf7)
(br 214
(pk 0 0 0x0)
(br 171
(pk 9 24 0x3761c5b0e2f09dcaad28991e23fbb21289369afc9a4f5fb66cfa64c2e849bb7fa36273772ed20f602c649c7843a54d070cebf0251e693f2edd4ff91caf234444a0f14bbb84aba7ca2cb6b26b61212bb0fc7c6a091ec3e2e0091872380248b510e977630ad8642e071c8fbe65243c9fd449b771ebf0fdf2ea420ba1e7fd1b090f91e1f6b01eba221ad69760907e2c2655d5b0043e32c7c706c35925bc2de8cd3de87a9f55943a5cd2f94580fb1c6838c6e407597c9446304924fd09e388f4d63bf14c9ac5a519abf3909bcac94f4d8c7ae013c4475b18e3c6a4e23f3c39e3824bf0da5d28d6193aa78b5ae84b8e94be48f722fd2eec63b227bc51627d343ebc735b16f8e4dea1943a98c60e9745bdeb09f1e5b009e2cfa3fe4cbf2b9e8df1e5dd13cf4b6977c2f96be1c70b5e84f95787fc8aadba95e921e39ddeabf184d702f5e3fe84956cd1be6bd5ebf6e9ccb6b3a63b8bcd2047764985d0e8b2db08bdf216ef49a484e5bac6cf)
(pk 8 25 0x13422b6ea193f8e5569ecf038fdee2091eea57bb5c506e6c2873021937aece6f47fbaddce6930166c901b9a67d9b490ffa864fe3e2bc67f1fd21ce52d4d77add9cdc9c72243b495a8e7c9c7dd8ee7325a93c928556f49a4a8cb367d06d7e72f73949af40e226d2ee9b513dd294989e22076ed777bee8e5349e1435e64f4dbbc5b2b75c9a9e390a2ccbe46e7d678c230fbb442dde95de0d9c8cf22070fab47e3d499e92f8456d9f7aa5))))))))))
(br 143
(br 166
(br 122
(pk 0 0 0x0)
(br 132
(pk 7 18 0x3f76fe91c138abd7c47b7ee63fd3c4fea10a7afea8ff33c762fd0e94f5564a04052713e9c588e320bd57e7ef6a1c2a4dcc8834c1471af4fb91bb32062d3e25a911c963a13a6a3deede1dad9d64a472daa4af42d4cff43b51abdd0fc7)
(br 182
(pk 5 19 0x4f7fc72ed16cfb2d3a372fdbc090ece538fca83a054e8ddadd1e7f9be6c971d2098dcf25)
(br 162
(pk 9 32 0x9e17df6df9c20d77c19facf6878ee0bbd3c27f9aff23de8d849f35c67ae6f6dcb15b47a6fb50f77c77491ba2cf64f8197ef0b1c308cd1eb77d7a433ffc2ddfacc3f75d779bcb669a935f66f4fe56bc3b1948d49e3343df3daef8ee59a3488d7ed1efca05e96bcc6efaca2cbe889dc22b3088a9a97e6631f9d26587e855fca516ffcbf3b8c75997e3f6ef8f48c2c22efac8352cf4663bbd2878de429e93d4bf27d566a4508b78cd6d6516594f00f9dc8eb9a479aed4ce9e9f3cace457ea1ee4daef9733b445e86a9e729042e8f757c9746b64ed758cc779afdf7fe3d7e9ddc510bd965da41aa4d108fff9cf6fd1ddf2ffa8ba878ee9f089063ce4ea6e9deb26556c31adaa5cd2c371d21742a9e75eb25b80adb16aa659326f2a0b853c4411d9fe4a72d597e9f02f6bad6642e2f3e89e0d754b3fd16633901861010ed6f8e1fe39e70a636e8cdc74fc389685a12cdae03053abd0ab6e923ab53702b9458878eeb19)
(pk 9 34 0xbb272078e6f227bdcf3fc114f1f929e798d244f3ad98c6ea9ae54ff45888644fba13a50a66361254b06b748bef04433b9ec69d274953ce7ad9f74cbbf037cde812d876a49756d57d1ac3836330508bf5df751ba4afc320d0893c6ecc804df525b47b3eaadaf5f4142a68b4f123ea528e9fdb9a4b5c8e81009ca050335e3d362713ca335cd67cfbcaaf0df956377a6dddbfa5308d50b7746ed5b09c2b16239cabf2d8b5408046a0ae13d7eb9a35179f419e3cb06c5c9f71d53e90327b7590c91c0113ebcb3fd243f687024c284b74433acfa6eb79660d8bb481bceaacfc4494af13f7ec70867c363353277a9fe194259f5e95f414d206e1d043501aac1b77df1439bcfd85b98dcf8a1d7085c89429f9e9a6e3ba9fa8f0ddbf3e80dafd8c42a71ee3a79c72791c644725be87e5db6fa7cff835af77db347afa42a971c9c00dc858b09c693f214f9e577d16ea19d7793d56d7afaf4cbeb)))))
(br 146
(br 210
(pk 6 28 0x35e7cbc715eb9812db89d57af3e9733d168327a698e510697684d7f90192f9c7e3d4192aac772880c2a0749a63d53289ed06ab25168542c66f7)
(br 165
(pk 8 25 0x1625a04b6e14acee6833702fe9767943c6a3f7b0bd05df5ff1cec4ddb1ce74c234daf44e6f43fa88d35c8a92b32e25627e3834bb10d4a0c376ba35bb6ab3b9a2db35f9d8946a9c725eb8f8051725c4e8f7eb9ed78b4ff8e859442f72153957e7621f5f4c7531d85e7a5db37d64291710ebb9a2d06a7c7124df6efd05dbb7b0fcf7a944dda5d9be516dcec50f1cf5fb4bb459ed36d9bbedd72211f394c75f41ac233)
(pk 9 37 0x3b8e6e4fec0b7c23737877966d798c3fed25ceb97bd5907742f62e8e47b2c5e9aef8ba59b1c430f0590f99e1dafcee5e6a85067baa8b7385e116a23de96a0cfc77394aba57b74ddfa5b72f7deab4247fd893e844fb5f46571d8c4a5e904bb4d851bb2fbaee6f41c9a9f43c3ef96e9ae420e6b1a038bef768d2f7620078de395eab7a4e4bc0c8d39e70f59e1f0d01a86fc0733088d705f8ef42b76ed64de5fb526c9234fb26f3852db979772e19836164926bd738f66d0b2ec6672c1a592d3e878f78387c072babf925e17c680e6625eee0cd742f9884bae72ed8e2bdba962eb99044e83394948f05e5888677a50b209ca598343e0725dd8cfdfb405e398d676cd33888446b8866aaf687ecec5df178ec6fe52d46abb2fc0cc72fc9a847745bbe376baa9665c5e03960d195eec2e036ba5c1c2f35efccc2bd0a886636c2c4bddfb92c54dbb5c2abf01a5a16f74598ee5fa9e0b86be522a96259789c95af3cac9dcc73941a126a3a2fbf0aabf4d5adf1f2a34c767ace2ef4ec467c3cab7feb20633d66f7ea26b5129bc2fbb59dcc975635fd7142a92727a3337692411985395d5161fa63f)))
(br 121
(pk 9 28 0x390fc6ef5d242d3f7aefaacab9d9ee3b3dc64f7879a92ebae725f51afce077be64ea8b973f5294bba8fd650f73bff9a7b92afce4a247574ab0a692ac65174ca66a6357455a0850cafd2d3fac4f5fee832770fcc63bb752f8e21261a614a3e9445e2d125cbd21d6657b66396326fe9118c4f97d4962f63845bb0f96cc7288bdae6327def9a4b27a63a59fd816efa4b3c97163acb3b8634b223bb75d78e534b33c77a913ceae7ac9ad73d6cd5d2cdba2f831ea76e28da4fa5d915547a3f174b8f635d42d5b1f7eedaf34393951e83557a3bdce1dcba0f98f4c3ba7a2efe7c0bd0527ac5187cbb1a87eaddf45a69d73e2207107dc41192bcf79735f74e7691dc2e54ad86c0a5f8f5af0abb19685816987681490c9f954f8e0541166a6bfdd9ae3e4b6a7fea7d6531fb1bb59afa63549a87d3e0dc2f1d065e05331aef53ee73ff6ecd38e9f4730f13ecb25a789f628bf974c2f531913e5c88dd0a8dafaeb532da0eba4b896985ef492fcfdd905c7377ba8d94e0ca95bf7ed)
(br 171
(br 164
(pk 5 15 0x7a4f0cd312f398c8fd6132452e1fa1f74771d6850e7a19a93fc2e07)
(br 152
(pk 7 17 0x20f8eeb0f83f2e17d49fe8b2edd47f9b9069e17352d8fc9a4d7a4d8326eec9a235ae716e99552a0b771cc6dd17f31295bb2fd459069e17b9d4cf4dc3f5dcb1a9c9ef1dc6f0fa0d2fc73183aa973c43d63f268dc05df2cc0ead87)
(br 179
(pk 7 20 0x7f6597a83179bc3ecfa771e54473990c76f5f45e4f41a5cb6878fcdc8a59bf45dedc2f9249bf250fefa3f96221b17c20c9b96c5dafde97f7d9260771c5e879d6b33199edbcd0578fc4e6367d9684b303a688bac4d19bedf0d5)
(pk 9 31 0x1af15e8d235652a5cf508fdba070861cff46cb63f2cc93534c5357b778e0afddc387e0c579aeb3630cb4df0a1caf3ca148fd1b714e16bd5aaa633db37ca22f9626c92c5dbffa13c87cb2cdc72aea43f6830f65b19fda16df2a6fb7e9b7cc2be99465cfbce67d7ea5a9b8e05c935c851e5e31edfb41746ab46594877bf4cfbc989a84ba8b17945aeaa7bef83e6f1ec967d2cedc37fd229da9e1f0edf6bec5191ef31c587332c6717b4b36cd6cfdad6f91ededd255f092f650f108c8ab7d7b9ab75c498d6bbbe4524d31b9b7e52cdfbec7b237d0ab79c71dea89662dc8b667a5a0d2eb6ab1385c1d7de116f2cd02974198e7b3fde8ee21aa8d10edcbb26776aac9228f6992fd6769759f4aa9e16d094d3c96cf16d8ddf66f8b7f09315c7d7038fca9e7492cc5e174974c0e0fc1be12cd52976ed24636bbd17c68837a2e9e503956e96148fea8d54c9f4b31fa49eaa98efb3934a5ec63ad9a2599eeb03b5edd6ec9e8d93e967293b5a9fe3f3d89ea48b4f62ffd269245af4964b227ee6aaad35e0d2e4f1353e9b3e82e915f493535b4a8bbf))))
(br 111
(pk 9 25 0x319283aa54139d8c1bd6be8161c66fd11dbe171d603c73a829dc24b5f8e15d7f13e316008c815fe7bd49faeacfa6ab33b45e5e6a830f8fcc7c742ca2e70cbc7424a0dbd464f9212276acc0e351947facad7c6acf78b195ee4aab419d8b6e2647702d7d6e9efdacfa42197c5c82e5b4933ed5a2dcf4192851cb5ced63b9df941fb598ec6c9fd87de916ccd259f45e67d02bd5ae3bf3889d5ea109fd41c0f8ca45ce5fc7056168b063eacadbb5ce57cb8e859e546d4c9c9fee781cf90a32cf2ac67b9494be8f9aa163f67d17abaf7a99659735571d2fdaffc64ce5f88124a82eff038b6941fb9214759f432e3bb7ac2a361f2cdb34189436499bc66d2eb962272171772e28bd3ac3fc74ce59b98149347b7a1237a2ce766256a39fb45205ab2adda3275864d4447f240bbac2fc4726aab38ff11d8fdeb4bcfa75859abd643b46d2d0f13cb6f767d37d687ff1dbebe8bb7f9d69349ea76c1839d2a09a9347fadd187e3b4583e325b6e85cff0dd3)
(br 122
(pk 2 2 0x14c9e2d)
(br 165
(pk 7 26 0x2bbc796b6dd379051aab25d49267fafa16fe92d942c97d6332bad4eb0d92e5c1cfb2a6ed750a9d2ff8fb211565d741d3098e8d20876193ff7675df8a996cfaaa499051cfd4b85d16dd8350e0775865c76b8f8ab16bb)
(br 117
(pk 5 13 0xdd8516b66ab0fb3ebbe3303a499e42054b352167deb)
(pk 9 31 0x857a471c27f1c28f9adf7495f7768d8f65d9f5df0659f51b39eb54cb126ff13d9e136d70ca150a78b97b5df05fde5926b64b9e99eab5d827f6b3ea4a5e5b50b64b9167d0cb5d364f72f49caef8a354a4aa81c84bc6a66234828db6fee6ae3a1e2f33cd74ffd259f95efc70647c675d0dd815553cddfbcbed3b5049666429717927ba6df054b55afb490bb1f45e630cb9e7fb8e5b33c679ddba73d4dd8270a33117bd36bbbe59b9e23e5d2faceb6a53fd5f4eb6329ad92dfea93f15e7e850d9da397dd5249050fcbb59dcc8aad17eaf5de658d9a5f41c8d966eda4653484100f57ef581f6048a6f03a5a785db769e1d198ebf7a9a63b42bdf5cbe968b32d2d242aa92890ba8b75e7fc091326131994d3d694ab5563e1fa587c5ad47e90ca4f55acf1094a69852ab6b8b4f6ad35873ddd4bc2bd0944f6ad7ca357e05a63f439ef52440a0ee159e6a279137ba81cc2972896649a1c67978ff74eb351a8f926dd9667aa920b90e72922aceab67e7d0ab1f40b9e69009cab2470554877215691c2a6387d56cf10f519f0b7bcb5b1f7abc772cd5672bbdaf6e944440e2529f0e0a5b67d0da5)))))))))
(br 179
(br 126
(br 162
(br 102
(pk 8 22 0x17ec88ba76c37bd0b1965b9e472595acae7b9de13ef599c86147230b3dd1664c90aef11984e435b31af71d0ac501a1667d73f9ce7ace6479bd3ae7250193cd1bc20cc902da2dd6313ef0839ff80e5f2b4ee599c81bc7809c24777c7fe569da051a32e715b4ec50e53f440cc959dc9b9cb16881c3c0322b762a3fc374bafc9f3b13e6c71f76791bfde49170660417e7649d91c40bd4ec9f2cded783a413de61068c2466606a52610a42e6f7de033f8beb394ec876815b)
(pk 9 32 0x12e5329bd920dbbb229b5e8b86534c6eb5b12ed541d92bf63ba42e229de0eafd295b8f2fad788cc65b1ba7ac76114b7d1ebe91eb6e566c218f42d675de72223711eccb39765b25d57f24aaa5bea6599ca5b5b9fdca83bba2ceec3b3519a343c8a5dbc4878d17aad5b23e4914c76bd3b53470ca494a57eb38bcba7643e3a7f6e98d36475fb4f05c9faa234925e75cf068996ea0897aa4559c99e1e7f2097637596dcd1bfd9f4552dc7b59352a593d208456dca16dd1a3a153585e5c97497add81393358be7aaa1db6fcc40f58878048bad5d27098d940ab2ee86a3dde79baff88eb64b112311c42bf1dc455bba63759cf1c53dd30bde1e526f7585d61d374f1b23183a5374ff977b751e11729d9084cb7674578ef7e6ea1e5b4b9772d9432cbf48cac60e92d7e727be994092d9f5629e804e5779bb361a069190f5dfd6216bf3fdf5ecc7ff3dbc0665afcbdd2853ad10edff93be1e7231deb289561074199d88c1a0733))
(br 186
(br 103
(pk 8 28 0x569c367234ad2b6c8ccde5985e6e9727ec9b56f9dc3ba48cdaf5f6171b936deb15e964774fa5f60e5903c330d0df64215b85cbb2cfd86293f6b3b5e1deca6ab595877b159f43f6dbedbc3c3761fb237479764df26dbb3e966dd3b80d0651368ad37be121bf0195b1de61f944c63d425b4d37bdd0f111991855ba0cb60fcb96776e4cc6db9bade770ee6ecfb3e6b0b38677359fd2930d299a4dbd252b30a6477ddb9e3ec668f0d890f6a5b35966170182f646f86752b074b319c188c8a94df6dd15ebee7c643690965d6ad67d3bb6ecadba23e717f1a5f00d2f132efbfe13834339281a5ebf3764c8f2f1f0cc370b9c1f43f6ede947487f3f3cde3fe271f2afc948fba67deb0389f5441b11e9f81df09c2ae95fb75ce84fbc84de3fec3569a8b8bee7253fc57cbcf5deeb9711d6cae92bc18bce67f1)
(pk 9 37 0xcbdf09149f451df6784fe9a7930c7b2534776e91dbb3d6a61f477d9e46ac74a4b3df1380cb651228c90f01db5b700efdcc374bd0b4a52ed79dcde3ecfe87b0c33f1053672784a59bd0dfe2b3b5986843b96633279fd674973a63180c85350f3f9ac2232a62719918d62f3f98734879c926391c0e4a6b73994af153d25b3187e947ca6f13994d41496c4e7a63aef58c75face36be23ecbe0fe766f3937c4f45c941d26d1cc33c8f944c967d61b49c636518d3c5b4b9289cc746a3d672cd62b9cbef0d3615279dcd6a75a210f957d5324d85565af58ca2f947f191fdd67a4e476fc6f971e921231b8ccde197b9ad6c8eba38f18e8d16d36b323cee32f39aeb487b9daf1e4eedd0fdfc7f330ce9939e7d21f89f173cca03835d95d0cb86067c3f130dacfe1ddf1e7384bfd78b242970fd98e7f43fe26bdd09cca87b5e4a6f4183e9e8dbef2b9cbcc75a2b6ba3f2bbf10f9c2510d30cc3f8b5e322b437dc599a196e9ff4b9c24d93bbe594f73065ac881abf73945f105d0918bfc7))
(br 174
(pk 9 32 0x5595af6ce5dcecb774625668cda4568864067f4092a8e91d361b8b3e71067c7ee3ab4064aa6ea84e29957906aa3f76139fefd9e2086ba5361970c80d029b6a552ceb31fb589f0df12b552554c4e6bcc3289efabbdb33565bb8e3f5b29901968ab7ef67d0aac87e68fecfaf5a9bb308674daca1e4faffdc732bcaae965e25b1bebdc1536f657d8035a8eb5b876e61f72a7381359fc8ab66ec02153f9acf446ae9057d7ba075ec62106e5b431ed9b9cf2aef537c2928afc7af11dd26553cf75dee3996778c7add4d8a04c99e5cc4e5f86cffc8b4c0d92cfa236f0fc8d11c8c0b4f944b30b3f76f631edf83e3f22b0c467a879cafdcfaf13afbcf0676ec4dd3249f4b18c24c904ae96508554bb3537ace450a5950b2fab328b9c364097dd7cb7cbe9667bdf7489943dcd5d2c9817ebd667251f70f741239abe24a9023eaf3f1afbebbe9b31a04f4f0ac81b9de5b23895a1e5f70c46fe32a99387a7e3bbff1eebd7d7c4beacc579843ff480d3685b9df15f6522388cde1f4a5f159bfe7892af3de19cc2274dbee9326f8bf288d3ebf32899e3a5)
(br 180
(pk 8 19 0x463859483f713846ff8be070be3282fedeef23aaf03854bb42bf0b8f2b188ee8c75f985862f17da231c3c34723dbfad20c879949faeb18fd68bcff85cb6817b834639d8c786257fa5c636a073088c4e7e17c5e6b5b17d89fd899575af1f92fc57db9c7e1ffc45c44784ff8c56bc924e6383e89f6343c5e72e71fb2885ef09cbe01cbb27831ff8bbd27850b6bc44f7abc3e4bb45069480cd6e663a76636bcf4f7fb8e72f1f95e513587d7781cca728f11619d)
(br 90
(pk 5 19 0x124bef0e6ab4b337b9883655022f47d94ec9fd127f9ec642337c44ea60d8bef7)
(pk 9 37 0x63104831bb7d070bf77cd80717df5fed79067fdbc7fe3d2e00ce93ad58d861d9ca15255f7b664a2f9ef31d4d2e7fcef0d6757d9d9c20397797c9cb65db28447e54e91652135f862e917d4c9bae13262e274132028f6bcd5953b28b758d84221a917fd2dc20c1d94cc5b5de336cca8c772161a768e98c8cc33297d231ff9d17c96e333f02ef52e0e864775f8d4784c6bf31cff9e519b28392f023931b7afa4d272d8cb067f35b5e232892eb36e8be1a30df945d279477326a67bc8afa7fb753a5462f8ca238308b08461d4ec1a3387e4a0d479ffee8bfe20dde6d793e83432ca455e3fc593fe7bcf594c64ee1be20fae8c1daf2bd2e5b37f3c7fcc6812d9668f350aafa0e89c2e613fd54e15f87ec7742d875a0bebfc456a512ccffb2ee9ca814796c1a170386dee7fe1989c5f384bea51ffb846f2bf28ba5af0693b631e33e0eec71e11dde3dfba2557897f7359148fa3337b3eb5e3f3d354a506639d046a3f13de161fd682ccfff7689ca95d18ee72b62414edf142c954f944ffb6617119a96c1a1b3668365f495a32cd08bd4ec66a6972a33fc4edd0ccca11cd3779aab9e87a3acd88ba41f496e176ec33df443d2fde2db755e0d1a39d47))))))
(br 162
(br 146
(pk 9 25 0x17d292cc210ae397e5c2fbfd92dc2faab092eb36185ec817d5426e61f2638e5f7237a4b77990866bc8b30ce4b1c6f30e4afdace8d31c3beec518cde8dd8be6dc5cbb657248a42639c8ba3371c6fa205a6134befce46ea6c322fe8b37fed604744bdc98ee8d2cd4c6f727a6b7ef3018ff929bc6e9ae65fb6b199aaa81537f388cc29f0fda5257b5e03b27c32c6b8780e5f1d881c97651b9aa7d0b0fd85fe39c9a8ce76318407dda5dac630523194cc6b96849a32a53f56454d5df11d2eacfd5f446fc618d0047607055c85d8542052fd338e0d5cf1e5257afa0d128cb25ba8581cf79fed7d3fee3911cb2625252d508e3a13e5129e70324b58ba11aa59c37410086ede4b71bc5cd62eaa850bc14cc64f98146632a3cde631739f7757a29e1ca1ba50a3748eca172211057f96268bc872e8f30d6de5d0297c17aa6be361f27912bddf1753e8d31d8659a16bf390ab9b9eab068bed40ab1e58d1234c00c79dc6a0135a3ae6f4e6bf13e6fee7d)
(br 166
(pk 8 30 0x185e99b4d55c7496cdba33318b67716f99c74b6cc44e3eeb5119a7f2bd2c94e171db326eedba331dcff31c9bcd24c69ddf8b66bfa21e57a16b0cc45c73fdcb5e1cbacbe3371c45bc599ae63735818431a22f4a16d782ae5c71858ccca98ba063937855996b19a7879763860dceeb2e67381006abd05d546be99117dba4f39184cc3b053acb6e5377982eb79eb58667f7f8c2942d914b37a767a7bc1d0ec15b33fe7f8cc1765536350b86f929cb579f435dd67d5f5b31dcb331a16a6031fc8a587705e4a04bb7a332a8529ac8556cd7b8e334b112542e7aaa1dafadb829b9bb6b16cf5ca18ee46342728eec32ccc37f3d056dcd69b4719)
(br 171
(pk 7 23 0x5b3ce88169721e9ee67a2f38417d5b190fb227839131c844f215f74c237e32864f40c42cfafd695b9e0303b5e633b86e922de7d73212fac717b914cbeb3ee8910cbd2dbee78bcff85bb74772131d84725f632cfabf1dcc7211bd8d6633ed37c2196bcbeb18bcbe9ea37cb6e49525eb)
(br 121
(pk 7 16 0x55fa076e8ca22adafcec658d54c9555af926324c3db3d118c763fefbc546631d4dc9353b6b1cada7934a6bf2bda253879ab6e9e72aa3bcb8b2b66b55599e8b67a1d92add351ad2f3)
(br 181
(pk 8 27 0x268bb3085cff2691656a05a6c5f1a8ec77390546c0ab31ffe674647aecab19c149e1dbadaf29916e8db7956f40e1bfac0e2296599e87cbbdacb92e8f2ccd5d6e6b61272e6a0eef4a363cbe35fca46c16585b884bb7fed788abc17e6987746b36278b9e85791390ec32c7a6857a57d7339c0bad6c42214f0a9a8387f92329bd3cb31dc6e5b19b21fc325dbf6c85f1711734759f52a33e97e010bb0df0073e9bdcdd19dd2474f0a67d5997e845b8f16c52ca0ca9e2eaca36e8c77077a8c936135f1a32b93f2805add9f5ab7695e8a7fea3904ee96646e973f8f7dfb3feb28f4ef1dcb3045476520ad83aab0f92f768122211851b6ec37a7a6fff0a7951e87a051a72ef8ee599fec2dcaf3c7ac67d37a5854946dbb40a990ce8d212bc2ddff97ccfa612dfa40a654b071fdea5)
(pk 8 25 0x1679d2e7939eaacee64ba11279e1e5e5f6b60587ec2e73a782ac716d156b04fe72c5cd0b6ff08b64f2e80218e879f3e8cb7e6ecc77a55a1e0d6bdce5fdf40d7f7e9adba4a53cc719d68b25ecfa193b9a566517afb0cbd20771cc72c9997c49055b4178f192c42f7f2cc9556aa452d885c7496e9ac2eaa975f6d7f3b9849191b555bec8d6bede842639273ec799522b9dcdcf6e966771e83e7a5e19be8709dc441add0530d3eb99fcd75a052f86a6fb6acee6ab254bb6f9679c5f4f37))))))
(br 132
(pk 8 28 0x748d2e75964b237b0ad85c8d6bce57d98ebe9fe3c6e2da09fe3ff764623b262dbfe6df652cf2a1ed946c9792e55cc0c97593d3fc9703e3ada14d4278e3a3eed0334fe71cdc2e6b3ad6dee0a11ce535c97317554fe177b8296cf73223c99d793432c33fa6d54f42ee56361ffdd32a2641a1719badee2dc0cb09e85c092db781bb1cfcde3bc3c27cfc2dfacfeb6b7566492696daf6dc14d69b4713dbdca85c5dfb93fbb166841fc7bfe6bcb6f7e3955048d5ac6083d68df0b76ebe2f719edf56bd2071bc8d251a1fcfd305d2be9ff75a0fa524ffa3c2dcd40e71fac3763236c2048cc61f1fdce535f1a4a83abe9f8c76f047eebb1bd1b4ccc92a5e1358e46b6b687e1fb74f0812be96f44934c7737764df3e53034a1fbddc71f)
(br 120
(br 180
(pk 8 27 0x1ee3d2f298feef4869a9ee0d5de3386470659496ff8995f87a7fbdcde42639ae5d742f07ec8cf8455d4f19447ba6ea527d7ee70188995ef0393eaeb443e6880c3e1963e79ba8320c8d84d10ca1ef71130845943e0d10cb5795d13eaf1f13f58bbfdd5d7398f5a09cd65a3cc21dbacff1192a0fe217a1e7f93c9b5a635b4e484def70a4b212f8233d7257807af6e927443fc34ef32a470ffe230c18477e6bdef1257fbad78fcbcf8b0e582f96ca32b9ec6132634db743ee7839642f7a2ebddcc957e9b279cb9e149ad13d9f9d)
(pk 9 40 0x1dc96a6d9966737dcfb1f496e0d3fe1fc68ca22d1170fc4629089093c467850f739cb44324b73fec60c67714cd91918e0cff2531d3a733e55233de4b763e834ffe18beb1a745f42dc332d7d9fe59a741a7bc94fe97c30332ca30658e4b763e8b34b7fdb7dcf6cd4c7c3ff1bff82533e2f1dd7ec6a66e96df3848b0be132b6fa5230cfcee639c24ad7a0caf73cc6e64f6e945a25543d0966733ed9835ffb1f496e613fe8df4861c691874418bc634f4b6512cc63f9f7380efa31c341d7fe31bfea661070fc320e904760a0b88d3a08355ccd6ffedf350b77a40e832573c3e97f10ab1b2eb42fe3416ff15396d992c28766125bb1f5e91183affcbe215361fb8322fb74b3074e5350f8bc2f9f93e0e4ff3c33bd20d7bdb40fa5a3895ace72bf4d966e607d45b7cb33d328ee96bf399f25939ba4f109e3c4b73978bbd2c7cfce6c97d4f1cf631d83e615f4f2fd0ec9f4c09eaf9573146470a236597c4b3192c067e3e1db5ba6c151fee6bcc246037d7d7629b13852aa0fc37c2b9e6326a6e7cd7f7cd7cb27c14bc4dd355f72fbf101a5eb))
(br 174
(br 90
(pk 8 26 0x84a26aca0e9ab3f7feaa87abcbf23edf43f28c7fe8cbec75cf0bf2c656308699445e720d31aa9f78958a33f46c96dfee0be4ae7650f3357d374b7ba05cf46e5ce74b3dc42515556abdfb34ff93435cf3187d0c66e532fbff46c4ee7a08477dc5f967920b58377e9f8679f23ca6950b73835ee074fd7e7f23c7f2d6c9a16d09ca1ef8bff28a6d64df8e344b67e78afa8f252a764954b2596dc746fdc94e48a4dbf031655e082659dabd1f5655acd3628bfaa96c00d36f2546f55cb390071e815337d138c9565b3fa9b146f92aa6ae9277cb89c762ac1b479bbdcc7d6349037cc6b4ca0497cf13e7d)
(pk 9 30 0x39e3f39e8d1d8864f4c0b66ef8d46099f2cd8db7df12dae78ce24a7d6d06604a2c6064f847b30ed9f55d8e88eb2d30cfa1a9f3feb24c82baf2ac751a8d92ba34adcc72c3f33e91984ca8e87f3e18cfe3465a67ffb3bbcd44e6f55a4951a9953069ff0b77b92a058f5911e59ef132d2b4b71bb5e35012ba2ecb36d2da8d0196dcd56596e996e54295d9f1a8156d8c8d0d8149d940d88e85d98fd679e0c81b5b5595ed980c5d813cf0ec5f67d7b8bbdbe274b95d7bd346fa4148b6f726fa5763e55f632ffe5fb19146129adcf835aed6deef4f4659ea33d3cf1367cbc1d01584c76d16c958b6a5b297d2b957d33e96c5d055249ed43b2cd5d024fe01d9ce57b88e7fd6e35b69af0a9739e9f373d26549b26df5588e98b623d5afbca92a5301cd91f1b2c9393e4f2695d2011fb9d3daf0a51ba61f9193e5e06cbe319afa7ee1ffd31772555adcd6ca7ffee9b7c44acb68d0a46d24becf9ad55867289588cb33d1740d2a083dd1b35410173bff02ac8655a57c3cddf177daf4091c1ca092ada8d3f7fe3bbe2196bd7ee606aea6c8f61378344e8e8c647c7))
(br 194
(pk 7 30 0x6ff167d497e9ac8e0317cde6b17cdc6fb237b2640d6897f8bfc8ed6e24cbab51b1743a21277b9478effc3b80d1b7e17e687a63df908527c46c4e15f6464b1900f44e419215980682139bc5fb68065dd3046cb97f1c4ecfa1b92e5cbed6efd119b7dee4f5daac833a46b945c95cf)
(br 78
(pk 7 26 0x13a0dab5df4919994c7256653ea7cad67d532f70992f8ca674c56b5eefd318e5fbf08819ac5d8a84fc6c5de8ad8d00e7cee7b8c9099f7e27bac80c96eaea7c4c91d8d9f19de78b36d4fa0cc71ba75eeefb9c840619631066e2dd92518da8333e27ecf460a43a1abd55a76364fa293a1f70c2ef3e8bd3b6ddf117d5af7198e6d6bae8fd32c7b86aac8c9d41)
(br 180
(pk 9 28 0x11e091fcfaba7f3d6bdee7fab45b2a9bc7d95eee791f0c192727dac3bf383e35b26b731475a0c838d6bf0adb4814d7a35424b2c354b9bc941a42ca7bdcf7babc274d7bc18d476610655bba253a2b219391173afc06ae9841a7f4f166597c17c49ddd16a720335a0d7ef73df0cf674351a3bcf0693ae4f58661938be194b230965f0ecbb590188cff89c09038343ed5af15d6a588ca0fe2008bcd44f8b66efd378880eba1fb5e01869783e98e1383a5cad4f9635a645f21e1780db7d0b43d1affd77944e434ff00d5e7bfdc09032079647d7c4f89f1376b728a6a7d6d2f1af2af73e25f1f95fba1e5288ee47355fcb233092cc34b9f8c6ff88984491fdcbafd366f2f68bec774d15fa59ca789ea2354b93e682fdd2f85f11233452fdc43ff5eee70ab445f4789f243e4f3a2e238ab249d8dc0604b1854f55af88be7df2ed5b70be172311c64ad0d3584b3e3e17ad82e7a9df73ddbafe8341)
(br 228
(pk 7 33 0x27c23de51742d78057d9443b9a8389c5de7d176cfacb3e2d93dfa87be17398fb7c6659956379bd699f79e4f9199f70c1bd32f83f9f47d3747fdbb9f466aeafa274bf463d2f3e25f45e9483f328ba17eb5ee73e3317d5a59b9f54b69a9ba8586cfac619bfcb63ea341b18fdd0641)
(br 186
(br 84
(pk 8 25 0x3463293b2adaad2e5347d43cfcd69483ea75ba534f08e7d0fc3f6542551e81978c33b8a66fa7fcfc1e7c4f150892f86aa3f03b74a22f27d2cd0f1767840e2f46d08b64f1f85429a71a3fe425fb1dfa28cf2b759f45ff10ca07dbfce6ea99bc3ec33d27dad25df2cdf1191656d2e193593ce66e5f1e52fbf116ca3ad006449f5ee55ab4fc0e2f77cb32fbe735854dd5f65f0b73e0717c524f9acb359d25ce153d0197459ad03b9ce101b19350f421ad7da796c8a633d4977c06321b854b614bbe2e86484061b6d)
(pk 9 25 0xb60755a5cfee6aa65055764f1666a3ae67f279465b64864069d01a96e46420cfc497c300e7c6513c65cef89eada0d118be1bd58ab19c951d0ee7d298be2f7c42a7acfa7f0c93bd6c6eb68cb3b2693b78e1e7e1adaad735f874a671743f11b261ce9283ba3cf9950bebe8ee83ab19a989b4c5dafb190bad6e70a82b5a5758d3a30e68573e83229c68a5ce5f1670c2f468c83bdf97d3acfb5594655864a4739eb62dd692dc1d06bddb7c2d8dd3e97c4b4de520d8617dfcb67bd34f864d6154e9382bea9ad0f46e7d2ee719a11acfd17dccd67fa5c65b25baa328bf5a0ee5f1485f16e4edaf8d8641903f88949ad940b46c5f3fe6319945b7c771969966425f433f1071f14417cc7254d332cd7d46c75af115691d5b319091d2333e8991119d560651a5f7c5946acfa07cdcd65b2f908093b11f9eab4e9953c19c32ac5b43cd6aad7b0cc71e13bb28d58c0f3e19fb87d))
(pk 6 20 0x9d344e57e3b94484c7259f01c7d3ee70cb1cf45e8d4bb5e579fbe2ad17cff6df531e93ba272032890b9dff8555a0d8824f839f8aa9e2e5357984011d94cbe19dd2b45f33)))))))))))
(br 146
(br 185
(br 162
(pk 8 26 0xffcd5f334b3591f63ca651dd2e5998e7c06e71ac29e9c42f8385d4a406ffc773ca2ce416209577556030cf3e93e0b3d66f87dbf8f081dc5afda01929e27a4feeff4dd0f67e04bc9f196a4a92f966e740d32525980dda2f3c616768c7ce2f0535f1c2f85f570c4d7a6a039999be1a0a4d9601efa8d19877a538625d50bd3e7ce4e3a7dad0b3ea7ecaa91dbb46d36073b5a8c668de9dbf94edd72cc68cfa733ee746acf4d0b71c8d2f08de7b2cfb86178f8de6a66199aa35ef1d8b589ecfbfa3de4639fb4291)
(br 180
(pk 8 24 0x1ce32d3375089fcf1dc0ef90f6638ee04cfb189ffa6198daf6e85cbc2f31dc8c6653917c2422af12cbcfc6518edee7a363f359287ffa03bde048b3290247e969b46c067bdfa2e354f3917d483edfa0ba7b53905f7622049193e17d4b9e074d0f72cfce54c2fd795e3e7e9c9ef0fb9e8d4bf7050e2a35329422d2cfd9e53f2c5b1f44636a0e7df26f2566f8f24f24b56389f7128bd0f39beddfb9f9404aa6343ef7e71efbb7b13c9734a27b7bbf894f39ec9ee4a905cc7ba5fdaaa5ee2d76df751a0fa17bde6ede2e78c7fd4b619027d85e4b92179f85ba12e7bf5535d1c47dabc63851763c3ae717b1bb7b1edc5085efd6190929fc7d9ec1638b58a66ba389323e17824a91fbba058996a47f1)
(br 182
(pk 6 23 0x1af05fc9aca2598bc0d63077d48f0acee85f459666fbcaa60a7bc7ed981c115c32d1a6a317a993ded2b32ad9a3a07e78cc975d0248223)
(br 126
(pk 8 27 0x1a49b41a05e8e6483a3c7e332a939ac3d199ca052e0fae6bc74275d91c33a16a69f3784e37a0c94869a32eced972cc2e7f912bc0d09c1f75f788207331bcffa918e1659a60681caf53359bc7c7eca27f7619a7dc50f73f658c4fd51f2fb2727c528593f163db9268193cfe31b5a5c4daa1597c7b4cbb1e903242d5127dc8e7b2afe7bed9624f6fc4739bfb4d9cf9fe6f132423bb5e96a6ca32bf917c9dbf12cd0b59c229f03e19f3093755e5530e690492062f4db3e91d673d85497d73b5e9fdf1a9007867b30ea4fce781cfe5f0be01a2a7925c53dc082dd9b12a33fda56e4b754a12d99c2a65f79e54093e8e071518b86773dba3f19b1b5)
(pk 8 22 0x6e9ba44c3046cc695e94b5ed99c8cc22cb5273996989ebb4592900f29a9715cf425af1798c5f38ae4f654bd2a55f3e08d492dcfc31b28be33be261b4614eb8d5567e0126dadf02c2dc8d852ab9f41f593fa5c54d7a65d94fe222d0634cd46a3f3e89cf525029701f68ef1127d1dd4c153e8d4080556976e8ff065f0d75c9ae7bf9acf414bb8e9869f76a2cd62fb9422ed4f068f0d1af516f89ecde973931cbb67d08d3768a23758f3e3f17bf53c4f4f97c5c4faa4bb33ef693da8ccd68363960d462e8d226cd15ba3320845dde788b56c3232fd88a6cdba22cb46a7da4be632593e63450682a783e5e278d25f31d4c95fa557af1259142f82f0c61a29f83e2f2acfd74597ecfb8a85b0c3e2f0992fa99ef05221f87fe23d1f8828a8b4f9e247bb)))))
(br 119
(br 169
(br 221
(pk 8 22 0xaa594b739b5f6239105c345e8105dc8879b4f28d59d726b5d04048a85ad7024e29f05eba41251bb7724aa67a48b5ce7943c06152e8e296373310f1cff9c97ac56cd34220b978445edf3e71cfb3745fce0c2878eaf109bc57f1c2fd7b181791e3b667243ff8425f1a36f90bff234c05995b74c69b174948ac80d359e01267b5ed9bff67d1f6461601ea4cf331ce16b15cf31aa534345491c1a444e8d4d199193e274b87edf9564069a63b9e5b500cdbf3409590adcbef98da42cee399f2119e2abb)
(pk 8 20 0x1c4ee21bb52a53ee7223ff0d7fce747235efc718da473dd851cb9c0e33679bb7381dee73a99361e5131cb2586bff01dc76b8bdef1a1ef9b0397c468511410df2ccc9aaa376b9ef593fe0d03945ce67d5db28563d5834f1746010241d4ba12d99fc820ba5855af723325a901c2fb9469565b3c2f112ad9f65834e4e397c87e894c1c11025bd2e965daca2cdc962ff3b542235447da1687b99cdbb9b3dc34e6442f654f92e0aab250688d485e8d3f85516f48fb06a7dbacf531ca7deea68785508ab0a0a9b595ac9650916024dc19265c172720c0c87a6fbcb08f713720998445e4133c854d1a39e3a7c725f08a6a4aef55a99198de59020608b9236a0b))
(br 200
(pk 6 21 0xd4a2e71dc5e639bc2ddcf4b3bed25f394a4411fa5a141aba7ffeeab038f7178fcaf0b75f6049849556ef9a446965f33fd265)
(pk 9 35 0x35e74643e348afaa90ca451a2e98ec6077a57d8a9421095e6f9b8d31ce385056d231cd59e03fa47e77e48d53ee381c7e2a50cb98e2a48b8f7d91be938e8e5e5f0dd912fae8874697de931d7db5e656e98d5d0fbf4516b22d73175df6b2938e147e4ba7c1cee0adc74b8fda3ee5d8367ecbf2c062ca50929115f4caa931f6fa49df8d185c746b3dff8634b42771f93e0e549d881dff8ee3eefb1782bdf9c924b230b34454b390b580c6a6b38b327f8ee2fa5e7d2c1affd0afadd33d7dac962a2e49a3c9871f450f35cfb5e0d2fb633459ea957567be113f1ac282fb8e6798d7dbefcc978d62a4dfb9763325e426d3982c220e8580dc84d49196ab3e8bf3e5dbff1a8be7f03d49a22e4fc190f0b26cf795e8599e2fe39c7270aac8ee9644878dd0657aa52d6429a3effa21062b3eb8eb2f48d7f5567f42c0ea651effe6867d23eb5479fce5ff9127fef27dc5564f8257d0380f5dd1089f9fa142a7e8bf2c614bf710f9f3fe3e5390b70edff976fbdfa36b8e4d0a1567884fb01d30a667aadaed50b9e876ccd253a91dc54912fafb2981854d633c43c772392171d8c7e33c28e57db8e230b7a442d08684a42d317ff43085dfbc7f723)))
(br 113
(br 197
(pk 8 23 0xe7e5af31c15b7c0b28bdacb535decd46e605944152c3763f69dba24bb3e83b9c2219ec70710f6fe38cf413e354af4b97c96bb1abd1c7f89a5af30e58cce4c74b9ea2cbb119f9167223a6106ab963e2f3d11906692c7b6a17f9aca69874c73b7c9b231b79af516f8eec3f17c66cfa072edac61c39d8bff1748a3346598e6a5b7c1ae8d1d289ade9118cc827a8bf71bbe38c26e3f33c441a077b87d863b47c6e072ee69bb4d0399e3322edc73ed4db8a3ecf29777ce6989df34d2f8bb6b71)
(pk 9 32 0x30e59ccdbec322d78d6a4d3fa4d6321ef617d6661f3925ac22a2595372733968ee806d491328fde9332ec22e39188e65679c71594c5f0a0ce6aabe6ba18ee26545f77df2637385f076a4ff90f871fb6f9a4b27a76b91fa6bbfc71fff1da28e68fe99e960f7294d7e8d46f42dbeeba575e13df44cf590be92aa138a9e9c9c2d16dc94bf59e6ecfc7b2c8e18e4445627d4a42b68852f0bc491ba361f379782b5d554eba2335b3e8bff171ce11f3ded2b03bd2d9a3a4b07e1cffa3a45af3dd666324b29362cd271c0ee8cd2650ec1b5255ee89bcd1c7ea99c8122759d1b4bb74b331aa6c92aad04cf259cbbe4ba694aa5fa14a233c820a69333dd2eba71c1ffd32a598cdb3349f8cae8c839f471e681f2792679451d4b9dbcc8ee2388e3daf4e399e692338e4a714b944f479c31f99e17c8d367b0eda817e20b))
(br 107
(br 209
(pk 8 30 0x38f0e1f5f5e92f85b9ff4a4e5739766a71e2d3e31c314434daf029fcb318350b358148c8dfd259fe4ad717dfa72d489f4232b0bbb678d66641b8fbb3951b13aa9a834665f1191d1f2ed9f5522acfb9e2c96d6419dc9f5981a73a217cfc532f966d7fd0df3e30eed9e17c6667c2c87159102b442ef8aa4664ffe9787727e5a98878e5f5954ec4ee0d1cd6678521ac896a163f178ccbb05697f1710fd4c7217e8966a73f5d04bc70feed4dfad13592dc42b2ed16a9f738ef703)
(pk 9 27 0xe48a34d3c7d10acf433b9e6946afa7fde99f068cb0b1ad48cc9f42d1acf67d7b9c50c6f4887c1a599dae38ada23df719a167bd4b9c7a0667b88fedaedb8ee33b213ede4407335583495ee717380cdc7e32cb21d2deeaa333de57966a94d31cf7ed2f88dddaba3f0acec50b688e5035485f475c54180d34dd3a4285f3d01a16f7fd0f40ade2738a0c95afe3b3e82e5f3b5ca1b8f8cfe2418e477176d641d320d366c4622e6bd12f3ef39cecfad67c1a398594c29c73f0390fee6ec9f726af489d559f5564f96b9d1b549acbe35e7c6a6f2fa685f0d41a59b90e1c3c71de5835f1d545f9f224be71ed484f090ec7ac6d9b3e8c21713a2d1ad9b503b9f678fc0e0d42d4dee5db88cf331e8ff2d551c76e6dfdd36678e2516b8dc8e5e17cd1c97c17f5b9c53554f5a9364dedc4e834c565bcec833ddc238cb536b82c686e2f06e5a6787cd4c9b7b5d96eaa7fda9d482fc185d379f4708a96f0fa7ee2c79467cfda17c37b6e6e17d296284f1cddc1976cfa1fc58ff395561f2ecab168d8fd0b9671c9c0beede9061e8ba2cdbc1aa5bb35132169e584f1c830d6cc17cfa337105abb6bf8a1))
(br 101
(br 123
(pk 5 15 0x466a523f7ce1a76678dc72f47ab3051dcaf6bdf1)
(pk 9 40 0x714f62fa76e235394e32e654f1025f120cd5c546d0aac3e4d8f67cdb85f55b8ca962f29f024bc7b3dcac17cdc3cf70c9a1710241556ea316b3e85df2bec67ce3e508f9b73d80bb2a84e50ffc422b153143ee79f1caed242939cda3d3dbb524bb397ff248255d3cb79b8433ef5d1a52b751a6cd5c98fc2a16e5dafb7fe598cc0eed22aba3df761ac543dc43ee717dc555939ae942c5daf52ed705738a37c7768b09648fd1b0edaeab052cd36176dcaf7c43e062e9b76df58a4fd855da1b9dac34d8979f158f18f59d1ae20a04a05ee6ec23863b87e493fd465e1ecfbd9869fe71c46e6638b767e2305fbb4b24cb8dcbe37684764faec17e19ec1c45d16dda5d082a3d066565fe3a4852d988c67f10dcf8b8905179f6a822c3024bce7aacfa38ea92ffb8f7ae11034588c21973fdf531a9daa694419730c76855c7351cb29429d8b42b30d3e80e156702c69780f9f57d8fc467b7a0ed71058fd67550fd8350e23537a87b9fdc6ad72e8d7be4bb5cf6aa76b51865e1b13c2f85ba67a36bec7ecfa157bbb5e987df3dc29df2fcb3be6a0fdc6818c371331eee74fa333d33dba8d2342847be949e53e048572402dac5cd))
(pk 0 0 0x0))))))
(br 152
(br 119
(pk 8 26 0x2c8e4aaa92d8ad364220c1f6a58dc94bb6992cfc060bfe92d4c7ed4f7ef934176f254d24d6572a972d89c496ae2a61aa12ac91dcaa5e01d303cb0ff7113ecc27551bc1892837f91c4ebea368238a5b182f964182b96446ffbc9764977d31eec3b96de39cfecf872d436a65779ff02d1b37834c6693c5df1aeee5a1217bf9bbbeb664d00c39052ea6f7104028d0afd06fac37553533)
(br 113
(pk 9 26 0x10e6a13a9b0c9b067898611833796ec9af5ae7cb1866596bbd5a0eb9e7f8bf7643abcdd98409074c70392e9df8dc662e8a30ed2e2f6ba9aa4f51b2d83b877d38ee54347fee88f4d0fcb41afcb71d21d044be38dfdc490c8f9934da365b056bb1bcdc73ee5986e820d7e9e8b6d7ac83207ad8c3515a6b747e7f86c19abfb47de64ccaff09755bbd932bc663e0d2547f81d2ee563c1ff773c73eb3573dcaacad8e7a5f5b74441d03ab41a333d256fa35e6ab4f41d4ed24ff9b258d70cbb2fddfe773c82559a4d3d07e4b9f59f16b38fba7c4b3c74dd6938bef590f4bb9966bf35a96e837b42ed6d8c1903f86e2904ca13f68950792ad376f41f8ebbe43aecaa1da6773afdf1289c9eb75b756a041a8e905db3661be2b671c0ec70672a5b1eb54183436e2056329ad72dab41b7e976374185)
(br 185
(br 126
(pk 8 27 0x6bf897db532f585df1569270c24c0a3f1c348351dd6d7a3ed88ce586a8a336e91365bc5090f53b6bba2aaa568f1eb74873aabeeb5935493bd67dd2c54575854bb271c796e73919ab5dbee0cbbb1e17ae2a2d3614b5c0661b511fac6abb26d165974873553d2d938ccd659cac35467bbe32e3a35698e795f2e655eb3ee93f199772c0e84bdddbcf12ce42e8e6573c1a78a340e84b75eeed19a4b19f13549390680c639add9e2dd13809343e274bd9268d40dee5b73c1b61b9cf73c5096ea3eb5da9b0a8b6d69700f2a13b7465a92a35930f9e78a128f30fdcc20706dda9b4bbfc6b91eb4279f0750b017da9d936c268c8271c7bdac32db66ca76b8ec661998c6723325bb5df20e31ab47cbb2cce3d339300eafc41b83)
(pk 9 28 0xa16f9877aa0bbdcb493d26c651e58b31ddf16aa4772b552f6d7cb23c2ee43d4773acf36ea4cf84b1f6f02d1b1f89d5a7ad67f8eb962d49fd209ee633ddfa3eed7598e4d473583fcdf13d3260a59e54ffdd846cda72e25cd2f0219ac79622d9a12599ef17be2610bcc2efb9876708b4b33fdf1dd198360a0706c187b5b0b98efd179adadc8e2d552291fbb3d376c98695b08f2c1b768fc5dee048761a56c2895b74956bd3be683030051e1af3406d7a373eaa8b3d05f98b603eb00d772c32b6fa375e5a6df79ec7a04dd219c824b70ec2e795f94a8cc2e7aa5cab7509b26edfed42f05a5dbd904ec7ac2a7bd30be35ce16f6aa49736237e58fdc94e36492ed2c28cc0a5b4bf88b638e3e0b0a9049c9f7f89ab6452080466d7aa81865194fe5b9e848c7dd4a50b549fe33069040eed7c5a8b626adb75ee271747b5c2a413fb23f7679597a059716c362b))
(br 121
(pk 6 19 0xa3b96671fe222a6d565ef2c1b7698c953985f9bad4c14660ebdcf1962d2092b1b1afce6c2f8361a5d1e01)
(br 107
(pk 7 25 0xc987fad167fab53e569121c72e26131cb342e0c72d63886dfa4b45b5198aa73c703a16eb0efda4fe89660bf1e598d673fb4750e85836eb7c414ff7a23b54da366f3e29fdd9daeb37a6d2a4bf77e9da76fc4b34d370c6d19e829fe57b752449f8aa9ee59ab5c0fb526cb0ec141a727af8eec9516d2cdc727bb4d4d9ab746e3c2ff3d6f0dc362b2f)
(pk 9 29 0x7a3d8f0f1c2a7a2dc6cbb96611f865ee0a3df6837061b17fe709fed9b5edd548fc1b0a8650e223ecbb03bdc147bed8d2686906666b9ab912e6b6ed77fe3ec2a3b9c8670c4f9dc2ad791bb7cff4b9ed50fcb655713df890e639768d9e91e8124ac39bb06c33dafa6ee592f9cdd4b733e618c92e9a33005aa7cf6982f46d36a90ed2e6a4aa3e7c140e85977543519556e8f67e2cb2237872fdc7a2ecb3bb23834c72d0b03a36976ebdc14fca61b0dfe275b8e38ef7e207532ec3b0cbdc5a9b54a360d86ed4564fb76d6277bd3260d1175bee9535909fdcf89ba120f8e10fb9c5bbb2ec6f7d2a9aa054cbb1b9eb755e0d9bbed377ae195538d54b9ced72dd0abd2f89ca0d3d971a9d63e270135cf52f1e9b27c13f1d37babe8ddaf38e4466e70f83169a1671f0dca8341f6641d876cc1b8325b58c2076ed8dc64a1))))))
(br 140
(br 164
(pk 7 24 0xcec34fb9a92ece57c4d28ea50695e8f17d438fa3c47d623986d58c0fa12c44675a785f3e4ff3252a2059b85fdd16d0e43a506571876a23a63287d7e4747c2c415517dcebf2bd7d34bfc34be2bf739ff06aa5d1b883eaef1fa3d36ab070e4f5df1bb99fd7e25695543b24b94de0d4dbf5d1904b663f73d2d79c2e8c82474fbe2d99a4ff83446654787e0ca62ed1c29eea917)
(br 185
(br 126
(pk 8 24 0xdd964a3320a764a876729646b16de010ca32cb074bb1fee9853b039fedfe25f88f5f154aca06fa7696720bf9e53ec311bae6c96c67de6f7c49a410bab53e7b40cd9e5e245fb8f13cb2b2293f6bf6fbd36171feaa38cf1edbe3c56bf97d65272fa072ed0245393c9abe27c49c797ac8ead4f9ed1e3e3daa937b423cdf1534f9dbba610344706cb231387a0b31be20e11c4e59b0d3eca6919d5a0be6a0bde0c6dcbb4a25b27926f36b846de4dcf9061a1747bac4e31d4cd198c633b8b565da816a723199e9fad4f1ffb910cb65679734585d1e7a3fdbdd869f6f6b)
(pk 9 29 0x6a17cfded4d17a366f75cb1bc04dd690ec6785005044d4dc5a361f3520855aee51aacc1ca0acf96579043b009953d31a056c32adb74d2cacf5543eed2085e3c3d69271cf32bda455583039d7ee348bf5a4dc31aa6c47b46d22a9a3c32f6c74a22f0bc3a6acb1535ca7a0e91c026eb55542c5367a78f7872d066b03bdd2857b3c22578e5a45eaa553b9d6f64d70cb094abd7d38595cf612344495d99675e2d90516696cdaf3d8ee724db3521bec8456ff4967f9bd5ad72519f54e44afe9ec4fba4b19ee5ac71595ae5b558303cf9faeb05c22de70b0dcf5325b96337bb757d05c282e4a72808e6055b72876e7aa93daf3ca333c5babe98c94f5a43375829a57d254963a75f2a262857f964949a3956c9be61d8ba4aa3c9bae378f28e5985535ac6ffd26bfda4eb3083467128ef545b7a1bdcb160f2b7467e8d1d1163d4d8b4ac1f44c9c296279119a05cda814c2393de445d9e2c86734f1115b45a085da054c5deebf565cc96ed49534bf85b350b9c213e3cb68b785ba9de44ca915cc8fe54f792a23d06c8766e905fe208573dd67292d589bd60593a0c8ca64f83465794231e95b9fed4c8e1beb9ea6c4672dee69053f))
(br 194
(pk 5 23 0x4f4d17475fe59876277e9ad1b2da0c27f69ea5208cf72ab4feeb0be5e377c4d23f)
(br 188
(br 126
(pk 8 33 0xdeaa9f234da362a605a14d6b70a4b15f42a3f8b038bc03a14a0e8ca4e814791c3b65a9a1108a967c33ca05ab5e8838e9bc96e1559d711ecf4b4183a118691fa3047ed9611fb81d0b1ef0d5a5a5517bc925161555591fa29861fa5a12acfa98341723074dc3f7333c6f9647479e5ac8e8ff11d7fc1b5ecb712b54b288e331f26c342f92b52b49c7e237f26854d199e631b41a8581dee3791ab45f2ec0d9681198e7ec1be175f6ca27568674783a2337cdba30336546ace94832fb5e6b12ebb9a04955688c1d0685d1f1d00e6fed19923cd409ff171388c4354a92fb54f05c1fc3a9ab49edd4f835da5d93e464ea92bcc66791c42aa33fb42923b2dcbb06a162faa43e636541)
(pk 9 28 0x5decae8caf2042e0d1f3184fa78548d219a6317359ca010fbf4f5065b8d9b56426b479eba30f96c6a02217687fd94f6f26a3e0c4fa1729d1a7d0058cb342d941f0d18c8554dc57a7cbcb23197e188e94277a529e63136264dfa3773176b77463ca0b398695d296e7296d064a0123960dcae95b968f40b746a0206bfe7f92a7bcbb5f50e0713d2a0e3a38496d6e636a077b8d7b41f8b1a9f8d5ff22e1d5a8ebf9521fc3a08dea61caacf9b91d1a167b5ff98dcd94f281d611948eff0a8b33e63ab35f553c4fa149351f065422e9e57ccf88ddf3db99ef55a52ccf9394b6b29bd198dffa2adabf4c268dcaa5ba337a6d024a0132a7287d1d2383ae6b64593e374f1bd2942db8547727efb13cfb13dac4ffd2cc67ce4a5fa32cb7f005f6d327dcd694c633fcbc33f4ab970b27c9657a7bf465e6becb33f8c66e7aad73a165ecf))
(pk 7 21 0x871d2c34d837d1d7583f521709d86ff3acfc597f87c3a41d359ca08c344d8b7b9e3f7461b807acb2b68d8cd1d03f3b83961f9c49671e8cff6e88de97f1c5288306b9e3fc38348ad73593918be49c375b89071e7a58c87372bc7ea92da36ab41)))))
(br 186
(pk 0 0 0x0)
(br 200
(pk 5 14 0xfe3f5f8764ff7a6636e8dc8e657c4465491)
(br 164
(br 126
(pk 9 24 0x8ad4de439b88739914ddfe7b00b973c6f57b5c066b3f91d8f1af2abf0696cf71fda834a70b7381cb20b73c0dbf393c4b292759a303c91bcb936a5f11fa125deeb101daf7bbc2789f1812a4881687be97d2bd2553cc17c3b78f8f761a9bfcfeb39adae9a0bc93e31ebf6b70096de8f47a85a7d4c6e90b0b996c426e61df6b3a9972f6216e215d85e5da9fc44d7c64d539cf8a6aecf52df2cafa5ee7ca42f05837e6c3148ca451aa06a45df310b233f35ef111176af0384b7eb22fb9cea9cc522ed4fe37e1ef4ca5249aadba117709bbc923bf0f4cb159c5edb9ceb44586396b39ea81c14aa97c77e98bf7420aec5dc77dcb2f535fd286de3a9ad9c9537c72ca43a7cb308de8cee773c657fcd2f48160d1ead8bb075fa3c8ef8c183522f77f829ca57622422f02dc9671485f1a537bc35c99a352eea8654578528d45d1e0d4f)
(br 122
(pk 0 0 0x0)
(br 84
(pk 5 8 0x1091c7cff3f46f8bd7e46b2971b8be16f524f)
(br 174
(br 90
(pk 7 22 0x35a2c9481b902d0f2cc93af27d1b52477dc6e2f012d417b53f00c72ca1fb4a3aad61b192e5d8650f7b8fda26f2ccbf5b5794c9a6e0fd08dec94c0eef0dc3cd372bf2bd35fc726a5f40d1c9aa6592f34407cdee239f9ac2f5b16dfd7785e6ffa3542d7e1a3fb9c857e03f88f673a649f75debec1a9a549b9a90e57c2cf777c1a062b)
(pk 9 26 0xb220ad8ba2c4fe58a5410dbbd5bb2394f25420adc0894469f9b0e52d34587684e8f9e2c8864965cafd4a79075160527974f727bf63a05e8c3b058d631bd2b6f70ad4dadcc9b0872b639920d7c406fd10bfa2f95095af7257bdd4c7eaafd7c412536645e5b4d146fd2080d160d279fd54028a23dde3184f85aca122ee98a2fe3f857ee4f978858528770e13df7a561bbe155973b667f5fa3c460bc8e8a0493e454a6df3f13d768d2c516c61d846bf1f8be7ac342d5a15a9ba345aa604e7bbda8949e5972bff5f9a915543b0e95de35a38e578d59344a9bf4846d6694746e1d9244a8ed495029ac461d80d3554339e1ab0ffa345f31af24a69e27bc2bbc4a8492d68b1b926a89e6b4d552bc461492f4f216c8c2b4d555de25817f06957e210a389e96ac8a2d93cf245788777d0734b3e377296c8a7f27aca3c022ec288c4fd387029ac8f27cf8dc3b553265d9fc031d084327ab25b1b93e7ca2c342c16a47f53348ad16e8c1d0cef76f1087ebf0a546e78bd529f5de7f2780d7d97))
(pk 7 22 0x7393c2b4a5df3f0e8fcff6441fa1c314c023e4c8ca2de1c5488a584864cfc34472303e84586cac66bc9f1e12aa61cbc0fdc929309bc8835945e23bf104c6438024cb282b7951be16e32c24418f7c41aa6a8c1fb2a043f025079e111ff461185f87e9082a94a6ef118654a44c62f746f4b9fba07dbb0e16e8d458351f1d1ba45ce8d54b9e19d1d47bd20d7c50b11bfe07)))))
(pk 8 32 0x2fdc91c9b01378bcf73ddc8bd29c78712c3c6ebbde97e8ffacbf395f4fee54defd732a4b3fd228b564fd949c2e3bd2513f5cfb8fc2342b3a5c7bdf81936b6947372fd495537a7842bf2da52782a36e558cfd2f12bf4dc371af8772add0ce16ef49ff71c8dcf54ab4dec35f4c61a932fa12aed268b0bae59f0530a5f55b9a5d1a4f17bdefdfe71d4fe2497c4557ba4dda03569ff32aa4e3d37c4291c5c7ed31798dcf385b3194611966df173d02950ed7b6626495478068ebbfadc71b8342705dfbaa56034f89923f1cfc7c1dc4fdd9f56be54d867e902a6d7a512f3c63a6484f1ce7b9eb29fc41fd9935fe0d6a01771e7da9664aa3c57b28bd1a2bc0c7e2f836fc8f0a2339586be9ff4391))))))))))
(br 140
(br 174
(br 146
(br 109
(br 126
(pk 8 26 0x10fbf6b3a2d869b242d422111369c70682bdc9a4478b7827b330c1e9c494fdbe2a211d3b0089a05a30b4277e4d29e4b58e37ba61964f51af0f3f05b25163f5321146016b976375face6ddbf8a194f1238b4ee94300fde71d0f59551b5aeb395183ae8c15f7976f24d8f3342a7f628f19ef75714b629a0a97b0ec82754ca59cb74ef3a9b90cded478a6dfc59d4cdfb9b28b8a8b6dc8f246d346bf211693765ae793264d90dae8b1b4843a23dd66b508762b593754692767ff11c9ade3bb0287fd43f6baceea923dd3557681efd8f2db837c79b39fc8653eb9b7b30f01454b42d1327167e26f2185a4eb3f3)
(pk 9 33 0xe4cab71c4adadc85d1afdaeb631efbc93021e64cd81e4dada4228c6d8e8d626788369e557bb09975525d9254e2f5b123c5916de09c6cddbf80b162bbcf897b2b0538fd49b3671d48b1fbe494ef645a122de2492d5f8f15fb7f432ce09a18fdd183a0710c7d51f28661a2cf28d899fdaa4a259be2071f82909e26e376fe79fd1547f02b3a6b2b11491b8a32ecf6a93c81343010056233dbc151b55d923603e3bcc368572ddae27ecb5991748ee2fe995a0662861fd79219c5e4c9b598fd22430e82f42477145d8791fc63effd21bb5c64707556b159ca2eaaa393f890d645aa9e62cdfbaacf6d058969fda52b2e28dbc7a729d7ec333cdd91549bbb2ed9a2c57616b9c59544ce6de2c445d4a2d747595b8cde2d376a38e866f494e935cd7f44728c430e97655b9ac4479ea1327))
(br 91
(pk 9 32 0x255fc812cac4ed53e649aabf2aa1169cd554cda085cb1a58bbeaabfd71cb1ddd9bb3763e3b08268c3b408da0fc5c683c7f4daec8a01ee5f48220f78886023b4349c53929e46c7926363fb58e535a2d02e8c3ede16d92ede653b59fd9627917586455f90ac8989e497f3c44e5dbef46c8a1335a2d1c92e756169b84591bf08adbf645a16a53dae3553b62cfbc8b4c218d71a5333a783e0bed1a10a4a7c68d89f9845da73a724e7c33b54e9ce608c77bbab08b4d7eed21eb8429ea746d1d55a6c1a2f3d8cbda2f915afe911443cd866e1958b069a346d36ab22f8c8ef3136a39cc727fe5a4427ef72378651151df87e5f0fe98dd201652ac49f2a67cfe516e53202d95b3e339ddaf90710cdedd9a69c14487b7e51be546891f97644f92a31fa258607533d8bd54bf2fb9ce3e60a3d75546d566b7c8fc29166f7dcb0017bcd46ca5171d56533f11a24078f885ac63cce2e9c77de890f97c42f08854e1ea761f5079376a4712b11a14e92ed7db6e871740b1b8892a1573a78d4da10b5530ef3dbe40bbf29a1b5cfbc3b72a017ca764aaad93aac4ab025f8f81e35273c51b3ae1925ac1f4d85aa6455fb4e930a18ba928d8866ed77ffd)
(br 179
(pk 7 20 0xde6b2c47e8d93c4f35d589c266a2a213b8fd12e384d1d59df79ef6b7ea6c3f338136b43d863681e7843eab7e974664e74f3881e879ad0d53f40f1b536277c2b14e28782adff10fe9c1f73854e26a234fa1e728f4daaf760ad3)
(br 100
(pk 8 24 0x4fe8fb4846b2d7e227327f461510bd8ee06f9af3a9897958092de3b332a4529dd1b58ffb909a9b1085c82a7c49d837c8e44ca80ace13332f1729650c8a08c909a59e2e24927b53c8a8f986e3eca086fc152c47666b7399ef4a99c9e2a6c4ca1e2457b17df14d86fb3492780815476e97f3e2354f388d79bdcbb36f24263fe1f224e08e84f66b3c525c8231611372153845acca80ba304fed546217b7c91dcf551cb9ebf6b17e58850cf235afc9e8a3c434213755f886e945a77b94f173c9e73e6c729110c95f32fc4c835cf43a6c4c924355b9976f8938f6116e5ae9e6454d9e57ea71391c7c0b47dec5e8d3c93d54d600dfb10fc5d187616a1a2dccf137489d25fda43fe9ef9389ed1a6b391384cf7a37c14e5695a1c8e9b4981)
(br 119
(pk 5 14 0x73994917c9dbb34639154b2adac27ef333687ac96634356edae5d9fc6e2399fd)
(br 117
(pk 7 28 0x3e242b2d9fc5d460a4702c9113d89d4762acea75494451fc9cd9942df0bdc450f58a9f7390f7c9f5d82fed39a1639f271f3beca97c6fea8dce4238dae2b946adae6b3908ba96bf15ebb6b1057ea73f834e296dd92d156740b937c599175f7acb8a1f9d83e3fe6454ccd3)
(br 85
(pk 6 21 0x5fb13357e8baaae287dae2182939c6f6d720d3016f24a4bdb710e4ace03a866e3568d5673d53588a76fe35df61fa857ec6d40acf4c26ab7e10bfd9)
(br 55
(pk 7 26 0x35f1b917dc561bb52c0b6baa9a8e69c375543d3edb9ad028f0981e84f2252fea745468e3ccfc46650feac8ee7843e716b81ec32c5366a7f9238e6c0f371269cff54c3e738db7f892477b2791f14da10586e6d0d5fff4aa3f5092af65f1269f8a73f6fc95485650213716fc1390be2e74b30884d66c58fe9e4fd78bfa3d56b38da8109d3)
(br 120
(pk 7 22 0x109991097cdbbe059552a557139b94665fc7cef95ac552afc45e2ee64f172a4a8761fe2956fb35d55b77144442a6af179e236b9895b937b8b5a32ad588f3b5fa9d645adfe69253ac66ec9fa957264dfb9f1e323a48f634ed19e6a89245aa79735972bae23d5ace72a766b2ad0d4c737c4fe7b17b5976b8a0bf92adc58f)
(pk 9 34 0xf06af7991fa77c8a99c519fda36b3f15249cff65d9a347699df2fa1fd3fd9a37c4435da3a0b4c6e638b45d17671d34b7b35728d59e7ef518cf3bf4c85366a2613cece28ff30fee9b5c14e6f63b84cd444ef9698e2ef261c9b958ef91754c4e67f69f2e24ec4e07d904227f8fe81e92713c9cec966ed6bd55fa9caa03cf79931c8a727cc07d91e4e67bcca3a5d804c77266b96afd65a8ba30dab9acf4c0b7f5251d4db98f914f1374a2df4a8d51c1e3365dbd886a9c4d49be6454301f3b25235a77c4e7dae29e4bb36facef88f7c746805c96bbd28df141f28c6b6d2ece6e22183c3da290d06994e447bb273aa73332f67de7b6a792a9991f4338abc419d93bf87b5377c8a77cbfcd54aad444ed2d0bf5c5d3886f657ea7bec21435377dfa73e29149354aa376a03e767153afcda22826a7927910dfd1ae629c1dc4f8d2d54fee70592ff886bb3defd0e44c9c13bf6b02de61adc8be777290cedf88ba7cd3afcfe1f5926c7fcca499e6b21d55335ab))))))))))
(br 126
(br 90
(pk 9 38 0x1bcdc2de345b9361be2074b3725cd76ddca6fec2ff7c372f239623dbc86a478b92132957146a32b7f339c4586fb3299c77e33c966ed3e28bbbd5217cf408b10f6aaed537dd2476dbe3c65554696077df771f8a91432fdfee34c6c71cd73d1e78915022ef379eec22f2baa22eaf18b40b46d1e1322de28139e12b0db95474bb3d9eede73cc8a15431b6824e1b86e0d9c8be474921b284cc6059444e99df1ea0b409cd790ec957c4de72e2c5816452adddb71bcbb35394f8be814779937a955ecea2a5989efc43fc94516fa778ee7b1f876812287e07098048a8168c9506c4e9d9bd4dd55a734e01675be8eea31fa1b8a272b6c9a94c95e517398d0e9b25441e7bdce64f54a7452692cfdb3228bf020121d7d0d95a7c5b757a94c92b1b086a9bbf843aa55274da3d1b0981b6fd709df243b768f4749b379aea44533bb3268f2385554e675aa45439d5fcebca9930df4ef26cec260146caad5ae1d9647faa34f30a938266fc7)
(br 162
(br 102
(pk 8 28 0xf48e4573c1be0e8dcaf45be154ef746cb700b66117b38f0240b461d86e7f8d9c75fd503e84ce504bec6edd9c9cdedf400ecc85776eda56414dbd26146b9ce54ec62af18ee156bb8a59ac84287bb6ba489cafdcd1616bab99e5e9371e1d87a261d9e51e774995459fc8e02ca47995d1bd2e33468da6d3bc4c8760d424c6e7b790e9b37ed882b220bd32a8ea2c36497572636afaa742da560d1edf9c7e28ee7191937b4e7cc936b40d22a34c6bbafc33b4acfff27271c4942caf64fbab8c6e7a9b3088d7d43d537b6fef)
(pk 9 33 0x17ec46ccad1b72020a8ed9922ad8a6b953706a344ac36d54588df506c431622578dfb3346e544ac1bb60741be00b26ea7906de9d4c6e353284afa616d836e8dc79d94f1d0027898dbc1b4a81a7282366f47ad68d39309051d71cd1837026dd1c93ae31804de22d732cd864ce8dcb79e9e482471ecdb5ce33771f8a6e924117a7c3729f6e2c635df87b0dcea63d99c7af7b9326bc86f314414d4dd905af75d7e59bb8f7671be360dde93154f367626dfbcc925369526d147a3dbf69257ca6f2548a7959d3f544ef6c797a9f398b2c8a9c67abfe2820bdf2416f1c3c87f51cdf96659e9dac4c2ec766b1689592a8b17626538e9351b92e550238e3bb26ddef30764738d7eebc777c5a7278437017f06f1b532ea7219caf0691cc64aafad2b459e836654790503f783b88e353eed6198ee742d4c8d694240b7e2f814161a5eb922817ab6cd65783434828161da3dd4ff36e792a6b6ba058c0d5de22348555533c71e30ee7bb))
(br 98
(pk 9 31 0x2cd3d908ea876e53ccb8a3937bb2753b883f117610dfb1be98bca259be5f13dbdf3141a967c642f88364ab32f6455fb715d72dce4f8e7c441b3544d9271afdb5c7e59a1e5a5d8c3a7b156c53144dc36a16cef2fdbfec3dc9b6b8a791e4e5f14690a628bc82bf6ab7e212d89765f734f2f6aa4dbf6c3b20b586b14d3c836e2bc4929a8f2ed5a79619b821d8b25adcd4c9ad8b932ed6d3caa9e298bd4811fb6db33481d1d3c8361dcb4439ab629de6f2add3be6f4118dd0db5629cde1618ee724d794eca23cfc4c673a54636f59c92edabc606b7de1efb931e804b16fd9befd991629461e3bace734e4d733c9cafd4f3e553d3f0e578ddf53afe6d321e5f29d14f8ddc26c69ab2dd3a5f15b485771ba67179fdcd914e4bb37d98b2ee537b39e4bab5c54bf6b299c6faa49d7619e5cc9ce76d9356713b5c86e4db76dc3d1e8d85487bfb2cfc50e50b6ecc85533b8a8a73795b4b30550f1e5ef51142562e4a357edd4f28ebf6b)
(br 244
(pk 6 25 0xfeea8a69278be7522c9be06fb0b4ad1be75f4b7845d5d1bd3e21b045eed91b810a5dc45d5e5011b7272edae46d3cd6ea8b1b99373553d2de71c3a0df73c5091963c8f6add90d7d)
(br 194
(pk 9 30 0x7de2c75c867599c9dfdd18b1793d9ae9fb35cdd2d675cb710df7a541b036d19b6eb1b09c20bd936c5773b54d35d5b74f473ef14cf5f106f5e1ee3752ecd1aee76a78094cd6ffd2df13d21f1400bf882f6c829f5cfeea453d4761e5b1fbc6e9cb711445acbf6453cbef1f9ac1be1565b8751c43e2aceec878056c4d193c457735914c9acc587f47278da558d8b4e4e2d24824d059933c854f6556b397156476533fdbe48a75879a5c55559377304e68c7f9a457464ab5cf2150bf70f7af62cdad3157710ece35c6d1c02fbc3b592792e2dce0445851b6eb3a1e9ae8ec8b5f7b8ccad746cd64d452cc729eea757a15ed24502024b721b78270b54ed6e28557735d3d1c271dc9e6b5385776168ed4c1d1fc04ab160a90cf2f46e1e93d97335cd63732855ccf4f22712b007ef07486df3bc53ebaee21d5278dc32a2b79c5b268cc989e714feb393c59bc3bb016d68d7537ac936f4e397965931e1c32707e872c6b0d813bda3b8abbac9bcd601810954330887360df346fbc6e6f0e8aa8637593a36f1db9eb7)
(br 94
(pk 0 0 0x0)
(br 66
(pk 6 17 0x7deeae39bb54d2c4d2f51d5de22cef1eb5c7833fb8f5351b1bdade23d35f149b7b963161eb5476311b637f11)
(pk 9 28 0x8b55cebb9ec2a9b393aaabd1149bd5c62d7399529eef24950a687f5217ae373b8abf16aee458f0f50dac29c3f93628bcab76567f6429b7abf2542ae29ad7722c08d653bdd70d6a962b3914ddc792ad73940854d69e359ac6c4090fbbcf08b50c2ad755714d5fcb62aa40eecd64a9363646c94ecce294f54f50ccb73f10fef2a90d7ed7656d81a4475b62f4afad98896c677976551516914cca790d1b409fdaa3806f9ba4994340b6c0e8d88f7d115968c4335a6d0e0734a779b71b0e878487a9931a77b6c37d0d6c5c540a3c438d8d7cc6e22fbde236e37ee2c5631ec3d777bb1cd597abbb32f77b2ee2a319ed0e236d1ed9cf13c9f1409a936845a22ebc631a542feefbbe294e29228439a77f8c44e45f768b5fc7a31eec7bc7cc6ec8669360445367a5fc29146b38dd364c99fd93485cc4479813facc9255770ac59cceb7fb5c6dba2d024a9fd3cfbc9b47f19b843d8ef9432adc6e2d6b2673d1ef32547f6b168c6f23fa293c2a21d95b1e8c6a7f255ceb28f393d9ac2abb9ef249e37115df2a3d113c4ff62d22bdcc99b3117b08aef163dc08f555aed64f1b8d63fe64db77675bcb0e308fa381d9b6c1befbcbbd95bc1b))))))))
(br 166
(br 162
(br 188
(pk 8 27 0x12df23baadb989b669264d769de7b25402dca6e47536122389be2096eac41d6e09826e51d2574f462083c3b874ae923f2a238dd02de40bc4bf2faa9816a409063c3fb54d27ba303cde8b309ca4aacedf234e419f6dfa8b06ed6ee39eaed033b54f165fa6b27df77f6c45b23976fd16e6ab5d4f4f792dc0f30aba4d78e392daceed1dd7e8b6cc8f2eda45b3a9b8bb365957bf49e7f04f5c5de8f278165464a88668dd368d0509b49ff59746e36f352fcaf1dea4f971c46f3816a969595ed9df8d6771baef2ffa9fbdadbfca10b483c5d9bc3a51ea6c46913746079ab9404727fc6b65caafc816e9349e495735555829e3bb)
(pk 8 28 0x6f3521fe92a78cb3053a8853cf12cd025d9ae3a09c75b7c77752cd529d9bd0f63054b702d90263ffe9ecf20209bd03daee61dac962d23fa3ab3aab5d65368b4a803adc7a42867549b9b30eaac1310ee302eee4d009e24adf92ddbdd51d0681e6ae50d55d2636f2ac081e8ef4631aee0ced5addce769af1957d183ac21ecd18515cc1d06ad8bbfe908ded2f4c79773d410eadea64af075ff98537e9209a827b33febe8344f874776c13068e46b0e438f5cb8cafbf4696c637c4ac3747b8a155fcecc23513e0435adc991ae1243cdbe5d183a31804f2adaef2131d11bf09079a78e753571985cd55a564aaadb684a1d77afa0bbb))
(br 98
(br 102
(pk 8 20 0x7c51d6b915cce66b9ca24318def1ef18de86c9b87acc597ef8836519c7058a661d6cf4a3a5b2bc33afdc707b6c8df0ce445d8875fb1ac90888678b18d5e5b477664936fa9bb5645f31e2cf40dddc63bf03df116c8be35fc3b6cba442398702caf2db8f7786e10f1cf5b36340b988f5077875fb6da56f48ba577ba836d98fe7c26a4c5b6d1a72d7731b913d06cc26cfd2431048b3919d3e4b75dc1b218997a463616dedf0374c88eb183d0f7d)
(pk 8 27 0x1b9362dae38d8caabb9ea69149aaa1dc9269f9f3642b1605b5d0ce321e86d62cd2dc3394c8fc3b2393502c3c70b27850f8e7c3de42d702da56bbd7d6db669f349150c163a2ec15ce7239b186cf7a3af8b8e4547ac9ec02d735a7efc8b28c5d91d7392e36d9117ef8aed6c5d8fc44ff8340f3d71ce3b1f51d41a5f1f88836fda134b9310c685ab30d68445bf6589e15dc8e5db9768db9b4df10dca6f8ffedc923d5936ce1b8463cbb7a4d273e4ba2c5f176967544555175f13d1ec3aad7d1f8288a7d1a7c5a437c21c93d2c45d4da9bb5f12ef8a38e6306d3e8ab63abd5dc8645bf1eb9518dec32272b6aa05347b7f640af89af5c6b550199285547e7961cd7c837cb64db2a655bb8ab377e2c581f8b324d3cbd8b41))
(br 202
(pk 8 25 0x867c9328d056ccec50edbe6118436026e910de220d49b36f459e9d2b5f556ad6b7e9a9c75b1c71ad4bfbd1ec7442265f2d2b411163c793fbe5624d359685b417ecd8d4b1398b3a94c836fefd45c90a21b5fddcbf38f1d4f0675dc868bab0eee38e6b5776df459f89e21b66febba2c45a186dfa06f5c04bf5dc1b0a3fbabf57daee0a73efc0b00b56e19c4ca351e4b72d93d5628dbd1c471fd16239ecf9fd359ef06dfa1a3a3703c455b23d93597327a1dc76908b43bf1fcb0fcd4af5f88fb37532628c96ee64f132420581b054136fd4886f10063c43bea5a994750fc672bbb)
(br 180
(pk 0 0 0x0)
(br 164
(pk 6 20 0x734d0de8a58a1b4bd2e31082c43bba388e6bab10de902cf789925beb71fc6f8b02cf21db5c05a5645d9279567ab6229b9778e956e55e947502c985)
(br 186
(pk 8 31 0x7a67c4cac8677466f4691d7a405bb73c7efbc863d1db02446b431bba96de92d8a99e3551ac02bb8f052ac6f4f35df8ba4025b43bf2b9e153bdadc69dd90c55dff2a3261d3fda7c0b77088b6ab02dbbed21dde559adbb46f9fec0f409aaee4c97d9f977a65e92fb21bd29f1ff50b714caed1bc6e50393593e90cf0b950a792db93696ed3ee5089f815fecf285ba99550cebeb8ce3f4c5977899069e889930880b76f138d1a35265b7cff6be936995573d3e4219cf29e3b6753667514908d20b1f8f6ee862ed3c0e96f222d8b4ad916f4b51c7e9db09f566a455ddc6fbd937c1d5f51be177d1db13d3b635a64954b715e21c5babd2db2fe7cd2338f46ab71d47)
(pk 8 29 0x35f2a862ca0b660f602fe6b432a56779254e527977d70a3e6aa4e395bc438b376eae8db31050d1661256acbf1ef55dc954955279caab37b9aec4f34ad836d05a3879537edf7f51ea7ecb12fff5c56ba18bb4b77a4b62d32b693a9fc7f41452062ddf176ab77176929e5dcf090316ab552c40b46b6687977fd2785ab7c61150e3a8e04f64816b73074951bd7637b766bab72a3a2ed05931e9459140b6ba3a02ab3722c236fd25f2e5665da194a5b7cb2e55a7ad2d6e37f464a83a3909d65e95bdf5dca9ea21db255051d1bcdc885)))))))
(br 111
(br 90
(br 191
(pk 8 31 0x268996d568d9762d2a5664c6368cf110dfed1d3f9a86a5bbe9ff2a35749c98db3974c94c9a6121e286c24b04d955e3f8958378e10c8699f71fedefd4e3ed8882649ea49611143bf4fcae9070df1353b8f0c8ee9596f1bcd59318d848f6792a9b438324314fabe336db11137144303dfc3a89cd92329b39621db2c40b3971c0e223f7151bf72d808a672497b16677569445bf886f92bcc420745b0dcee2b998eeaa65b3d864d9b504f6c519a7c5bc0e8a8befc658af479dc51925b59e2bd4d2d86f882c511dd8e2457a98c75a511cc394cfb619d56609b3c657ba24b3c7945bc92e6ad327fa47c243fec67e27519e72f8d326f3bc4209329b475a9efb61b)
(pk 9 29 0x27c338040e58fba3d54dbfcf3dc7fc71c7225f005449fbe9252e25083da10abd8a59e17d8b8a31d30580b793c453fd29cb01f1b5555ab42258aa9ed1b56bf57644ed9abf8fec434bf703cf6784735aaa55e7aaeee569bcee1f8465e1843a580fbaa96cd51b558f15887f4d89ef1e5dd444ca12be8e79e2f8ee16b0d771cd35f69f068ee6a0b59956a63183d3e4bbbb6cb74c8b6ab6136c4caa8af8863a89091b9622e398c773956aab9e0994c563aceaa427e29cbe761879639ccf94c32dbec31dc0b5983cd3016789754024aa7c86db09a29349aa63327a94ca685b698a7f17a2d25366a598eeea4b532dba9a88862b930fd3e0d6d8bc46b66ac85dcb7b22eeef8f33a8aff717d7fe6acae6f71dc763126cf6cff651a685865264e443dbe73a8cf7e9cd36da127fdcf06c6f8af01ebed34a815bb8b729854cc97c32aa9a85835a5f1055c54384d55cc4335f13f1c834d5770a98c777c50b73832e6e7ea5e391cf7cc7d39eb5a2bc57993dbe73be94de529ac50f288c9bdd561df14245e457f298864962599145eeadb356f5b861b))
(br 182
(pk 7 24 0x1b7dcab693e03c6e7a122fa1887568ea1cc987e960d03c6c822da02893266f1d8dbe860f1caab6b9bdcc96af4ef7e8767ab646fffeaa72aab6b7492080433a12bb15f52e3875016ccbb19d56a658d7d)
(br 98
(pk 9 25 0xa206e1e42f7a1cf6ca5deb414e6445aede8eb0f5890e28f57944917f08878e3d3c8775fb10dec961a990ff881b8b24db46b4538eeb54fc7c48a7ec35b4cf5b0334ca735166b5517f7cbb969e126709fb4133d37776dacdc50fb2b4417cbdd3459579ec89d28b9a756f0fd6f980abb7cb2dc2922070af71dc89a33d5ce59a67506f6ca6e717a62a2d1b7371c937eceaf0aca1d0c0f3e27ec51cb6d5a0a56fb327715b651619f8886a8d5e9f1dba6944d64dba90f7a22eda99c67d33d16cd4f8eb0f8771ca2657cbbe1de3b8af196cc85ff47aced616a9be28719ef429588b432fda0ace3ded6218681cbb4ec7a7e9f2551e16fca9ce1fedca41008765af62183b98ad6496d0c9e58672ad537c4b172627ee6d993d249ac326924bd35254b1bf6aa5b03c747c9bc0137c3c9052bc437a3b1059655ae4b37528b19b310e241daab546f81c14b3be9ce9d221437c516dbf31d464a2a66dbd882955fb4fa764dd6ac9ca2ecb36f3e219cc962b3d3472b20b0d282e399e8b7b77e3)
(br 102
(pk 8 25 0x14d09c915250b73be5b67fb46f889c717d4cad8834c2f92276649e54f7aef8f39dc7f945b1e3beaa4f90cabb0c9e94554ff8bfd44d9fbe834d98176d15e5b78d56241528c59b7f6c9f2f0ee2faa945b7d162ec0586db232dcf19433ad890cb60eb9eaa21c7a25167e7199e4173cf2b8ee60c90b9dc64c96d96a938f775f5ae00a8a2db7d8d2d1d17a2df7de422655adb46f952b052b6b74ef2da98749056c6fabbc7e6387177a1c1aa95571b288f7521b2aef5492dde96347512be86c133ca95f09)
(pk 9 40 0x9d81b9b057b286cde78a4b6d0ed9829ec5c64d8a4a95976e2ac94dff499e6b0ad70cb65aeeab63d2161c5b9f3c405ca2bc670cf579122d2a22c6786c5e1bd259fc68f72a2df5b13d00ae567910292b22d2ad20b3328bc04a7d4f29f2ef8f6f06cf445cc863a40e71b5e247951e1d71d540280b940ee3a7e361caeaf89e2875b4116f9e5b4fc73237c7e264bbeabbb9e16e0d43b95ae7a222ee155d26553b7dea649546dcf3d84a7cee93749e3caa3a208decf5de610ce3f03a2419f8e8e887ca9458ce3be85de82c6e7a7c450ebe83c21b2b660744814db4e5637d5cce30a46e3a59634583215bb8eadebb38d6c6f2ed12f971b6c0f22aabecb017a962e68938f952281436794f23f4748eb190554bbc1e06e1206cde47b3d6c8b2cdc733d56ee2df3d3e78afa3b05dcb46d776f224365dc9eea9b7354a1c5ebbcc33ee3965771d8026912b2543a4b106a3aa906d6473f6df1e220744b8e37c38d23be33d31aab951f9057d64c652bc68c2fa98665b6c4ac954792fa92cde413596dba447b74d3272bcf7291e864973e125326b3ac781c456c41b553dd6e2d8c3c1be5b7886972b6db37c5cf1fa6cd181c863b5f44163ab)))))
(br 171
(br 91
(pk 9 34 0x2f86da1f35918e26146378ced059f2e79483f4c35218fdf9144309df617cd51c598da78b46c4e21a048e64c5a272282f8b16a9c909588a1dc7b6a7dd9b61300914d48ede1a9f30eed8b0ce2f827ca827b6f7f4849ddafb3c51b43cffc6a6c952094ced91ead1e2bce64ac5a01236c914b14fd6c47d72c83faffa4f393e6a755738fd16f95b3fb591a593168a8f955dc8adb7e9ba48ebea492a558f279ca89ec98bdfa2292bbd6c48eaad70bee3116cd0ee71f9ff5b731930794e5b1f6a2fb6b1b03e4ca3c33b9e817b8d62555aefd2db66de593954f229e3563462bd450e217182c075462f84556fcbee994e9f76459568e6cdca78aef2ece6de8daa8040f7ea1cb1bb965b30aa4ffb8ebf7c24303dcf6dbf426e6abd46bcb5b5b61d89d56be90c791311db7d4475992f76bf21ff5ac23d520db5734f449a5f28d89587daeab3f56422d5c61f73099ff5b2483c956d893fad65935531757fbb0cb7fd40dc594df289358c8f922eb4ecf)
(br 101
(pk 8 23 0x176b62db48b63b1bc7c5b256326952aa18b672a864abdd3b20bf41e1df6d276cde6d8997603e483ee533d3b3972abba99ab8a5b8b2485f56ac7296c7ea725577492089507eb857c6a5afddadbdd822b69d9092ae2be5ae6f3260790c3e92fd8f1bdb77b81e4546ce2899e44df1d692a3ceb90c3edb7ea4808efb76411f3feb15247e8d9766ad73db8a0796c22028f272985f965d90c4edb9bdb6d70f8c802a655ad4f)
(pk 8 32 0xb635d6c5ae3fd5dcbbd5bf281c7e8d90e3d551d1b40e50d045a2672a372435b8ef76cc44863f8fea71edb7633eab5d7e0d889ff3defcb1e369edc513d7ee7111b45ae29ed57c9b6dc703aa44c8fdfa8df6eda8a771b593c455b0ffa85faa55bb955e2f7112d4ff911a9bd9311b6b08baaacb68df6f4d9ff326236d62a35bd72eea6a7753c91557bb3956ba55cb2c15ede17732d60776a9955569e2d8a5b6ad09aec24cb09d3864caaa577254bb00bf45b554f589ae5b5583c09f1a9c19bba9afcde76809b6d467be2cbbc0f3c556fbc5efd6baaafdbb569bd7d06def0e03c8b13e62738a24aa52d0d7e59d522c655a724b0788a9c19ea8d9cc4c8a7b008ba6ad70aab1a7008b56cd77376ab5c62ebaa4aa81ffa73271f)))
(br 101
(br 186
(pk 8 25 0x1936f3b6674ef3cb95478555627b5c65d19aec60aaec9ab63271b3f9cff400c7bd9c77d03d54f4817a5125b4d82334e485dabf71b0d3bcbff946d4cb71a5f79e03d34fbf767b1e4d73934bea69deab2da062c8b5b5c6022d81e7badc5b5d881be805168dedb516d16ddba33d836addb4bb09ec9b7bef31a36aa079efb97d478292adb5dc8f01005ca863f668bedfeed3b0bf86bb81ef893508ee5f4738b22f8b0c2f4232777aee8d98fe4db2bd378cdb4de73926d31fcc9bd8f2846fa3271a3672ad45477caf2b79cc5f0feabb4028d8a8eac4dcd078fe323fbd91b15f701e076ec7ba74e4d8544432455dd4fae4d8f1f)
(pk 9 25 0x7b10b95c9e5ce9a3dfc4f5fa1401bb80f4593cd245b7bdc4ac4eab64c20ddd67459ea0537bb1a46927e6005ca952dbfae3b6faa41b61b9cf2928dace1d856bb99fafe8b3503d0c432eefa210fe347db9c9bdb37854bb3556a36f8aac92e76df7c40b77d4e6f3c8555b958dffa455dcad6ecdfcc34f1ace9b03c7dafb2ec8af89caeea706e2c078f725fa98a45d70549b9a3fbd9c9adf8f89a7af8a084cab432e2acee67ad596e0f83c2ec2a2dca45ddce2ab41482728642a864ab6dae262d87b6a9a8d9bc6a0f3963491addc01fd73be22ddf4fd43395aeab6ee3c21bbd095f4dd8c68a4f8f23e04257cdb6350f9a62401872252a1fc7d7798dcc1e1ec7aef2fd1e3fc709507a2c4c0fc49a5c77a577b662dce335a91c5e6ab497de7f36e2dbb3d0a099c9120b347285174ecf))
(pk 9 29 0xb0f3de9d2f57d07552412ec950a87671c9d568da1ce52fad407cb0f83fcce6f245378bf2fb8fa26d8a5117d7e8dbc52c9a26f9f266f76b5d1b656e74b0a867dcb17a31f3d32b3ad8a141f1d669e5c9a0885ec6bc3d3be3463beb0c9bbf64dcb07e628f16f26d9c87bd3bf1b47019ea8e2c78c4d43ee40f3a91841fe687eb7398650ff8847924503cde15438149c455ff1cf111c78ed854f4f78ba537d864e98a8dafda1e6a5895138540b0f9c6f76d0b1477910fa6fbca4931995e9394b1f9e82a37ee053518743b011251dabf83e452ce8e014be286306e74adaa77cb0d672ba61c7e89493555b5c3e4278e2623914d4f2e540f5f4bf5def8bbecca9d77134b26d35c9b32157defe3fd9c9b493cb32157146d397c48abb84d2c7c9a4d7bde94a5777c40f4b395f829ab33cd5649289e27bdcc87b989bef55bd8b1cc8d0a9a5bb6b74c51dfadf496bafa4a571b1b47c14277323db461a6b9aeee31dc7c8f528f0c76d6a13974e6968f7a3d5484e2c47f9a4ce908ef51e1542524731f87394debb029fc294add4c97ef2a12792c4c21d9bb454947aef352efe7c7fd)))))))
(br 162
(br 171
(br 172
(pk 7 24 0xdc26a0ba356b52ac5a3bba213cf53122f5f44cb660120a367bdd47c410f898f6d65489e6b41ab06711e1982894739f8c0e86f564b7474e1226e8368e9ff3b1ca7942623132d98676e8043a445bcdbe53428b6bc77378be1bbda1dc426cdd3446d7f43cbba7bd0e19ce14db5e892ac3eeecdde783be0aa45e193903ea153279c28971cb)
(br 188
(br 225
(pk 8 29 0x21e35774c65d79ff6eb4acaf7c270a1e2f10fc9fa2ddda24d329f317aeec1bbc432c42e44fbecf65ddfb5473c64ec5b0792cdd2494e2268beecff3b53c734c4d651a83ff6c8f63da59fedd93c4670b5e8465ed3f5855a5a03d5a734e35fba6ecb39253786e0f29d39ba96476edaf3786f87cb66ba5a34b64b6c6ac6501f996bc269af97ebe156a1ee7556b12e9f50bb92ef8bd361f098c26e4f24b56b8e799d1baeec394fed3a83cf9aba21bb610bbfb29eb92fb43ecb3beced73edc6572396b19)
(pk 9 21 0x786fc6256ee345b7b29fe8a7a62de8cd1c8c8e7ae617ed69bb03cf68b1b84cde4a650cbfb0cae46ebbd8687bf5ac59b46a8d65f5cca41bca4e48d0796cd627a35ca358a330b99cb5a2dcec6ffd5d9bb747291713d1c19ea96724907965c493163a83d6c61e60b81e967b3891dbb3caea03dcb5180f309cc1d5b23f7603d3a8e354f03ae3ae47b588e94727bd29252ec6e6b752da5bf433a25bdc2099a8d71ad79287eac2796c0f1ce5c593e90cd2fd90fe8b6b3569c8376c93ebacd2cd8faf84e55b4dfb7d9c21f29f94e24a87613794efb459cf38d9cd9d8aeedd1979ce115e5fda10b7b5aadf8ff2c8dda9e28f1e5471b53b03c3e47eec7bd28e4d6ac6b253fd3b03c3e78a3c8ebb03e1355acb98b01ffb093a94dd7a35490a5268f1885ec38e529b736abeb74ff9ad162f54bbe59fc8d7f5119ed29215f5b717b0e4885a56fca23689662f32a12bb9ff6eaa41dfc670c697e7b538bd86d7cb2b6fb30a3ce23706c53c020b7fd4d8afea2366ace990f7089e322f549af23719ec52194315777c2e338407ebe5b7407fc9096117967da0b))
(br 210
(pk 6 20 0x5fab41b2153afb6e95e6f493d8dc4aa74eb362af96ce65b0780b2153abdcea9a61979f8e253625235594f5e06f0d1b)
(br 186
(pk 9 30 0x17dde7b174326b4a5da60d7caffca9869f49df55d7c3bf3d3a6f53425576a78afbb873574e34f1ba85e737e1ddfec0f96c45d5191e56e0caa65f739cafb75176023bddf5207e5be7f9cf4ee9938a051e170cef49ad1b074b63577d072afab5f6e376bf2afaff8ff252996a3b83bba7e529df4deaa6b73be4f62f982bf5782f3b124ec5585f57bab2a9ad9562e238c956d68d8efa74bef05c6caa7195e52a7aa05bc57df4ffb7423b571151eec9939db7dba4f769dadd058654e392f5375d7872d226c4d186c4f13fd9e5214edf27fcf6375def4ba9198225730ca2ce2f84d26b5dcb67cd325f7048bdd651f7ee8996f3bfaf46cafeec9d0e8d74eeae1156aca8d35df304be2bd826e73d7da36d6718af2f82cbf17ca03fcfd9bc6f956dd8ddd6986ea71939e464db87662d8c15b793063626e77991ba60fa99b85e4202eaa739a76458fc93b49b56c8f2bfdba210df045ee353baa4a68cb7ed42a3795f3120f)
(pk 8 29 0x1a94d3bfa84e484d7df09a270f5895dd820ef13ce75236df268d624895b9a714793dbb46c2644b9377b69a6ca69489aa54b79ef16c89e64538b76058ee9d17fc239ad02944d356eccd64de7df80d90a525dabebed0f29f1555f272fcae7aa625ba6a5462669abe59995b306c8957c269bbe8bc8972aa7bdcf2bce12779efcad3bb6f81b2fb47be17dd40dabf7f5627b766b73dd69c7e8bedbab4d673126bd13cedda9dec73dfbab44849dce78cea2373bbea69dc3)))))
(br 126
(br 120
(pk 8 32 0x4a29de9af3bc72554ceaf7b756d38ec611e49288faf4d1287d11dfe0763d2ce4881de6410348c4ef6a9dd56de789573f6d64bf67a3d1ee4baafcd7bba50964a6968953c92d656d324a2df4d21fff6a7b6843ae0b12a4b6e953f8bf7c9d516d4b640ef31ec58949d3da9acebbefb38f5e44ed51d993004477aaa3dfbd650420874f22572ff0a475a2a6cca1e68df7b8abb895e6cac3b1ffb99cd6d765725167f553cac9e90677b5a1eae768b6ee2bb45f539a3056642a7f9ed5ac15faee4f22a681a79aa4dabcaa461e48f548abb9ecff0ab5e726be4c731605993731722dae7b9d814cb25d53cafa84b0cc24ea52969bc740a1c95ba4b63208f698e6da7bd3623a6c888ccab5)
(br 106
(pk 9 23 0x24edea9fd2a44bb53257996c59b99cde81053592a136544abba41fd9667254650b670cb1a72ead7a7788ce56d9cc286f8ff4da49bd6c5d1b6e730a9defbd02f5cf15e4aa582a48ccd635a6a6c33b3a36fbe670cf6ee7a39b7c775f8dbebf4fa668d38969e0b393750e9d5ac5322e4535f93d9566b40a5f11c724b70bb76d11d27a6d6c51b40bef5906fcce5de8491dcf4dd1b9ed4396b3fa48ff557729a7eb8b12368e35b2a69aaeeaab29219cb31ae63d237b32915388db69672728bb0a4ef477157713e48cc6517d7e0e985a21519b9ed4add739a54b354f7df08f1d7a422ea78976ed5fbbe537b28f6d236ef66643f8e21e9ee29edcdce7be98452a2394dd4442b8e337f195a8656e996c63d89f7a8f6e4f4abc4f05afce3e393bd95ae3311868758dfa4e33a82f8ec31e90b7745be57b5dadc1ba42a6fa8be6ac33d72a78a5b6eca751953d77654e3690caa16db71eb5b72232a0e8ef017a34936faa54ea6519cdbe09b9b627d30bef61b)
(br 113
(pk 6 16 0x9de3758a78a671183a2222ea376a119d17d4e78d52549bb64eb5936da736bac996988f020d995)
(br 100
(pk 9 34 0x75d78bcc9a05f2e321395f9d5ebde72cf7b8a3b8f6fc17b23858c6337374993ad69ff42594d7874dd9da1c375952b79d3c9ecf28dc34ebd18469c970b01dede783c7b4ff06f9cae74d27cb533ded2609a97c37d703e925ef0ce69328345f715acbf1dca6534f557ca52d19a0e92dac5e6dfe717e2c791ee0a6c176a1bdde32eba9c8a1bddd7e17e686f24878d195ac9da1c671ef84ba30770c0df25b281bd1b45f2ad3de69d98e8f776c1b8cb3ac342dd5af53cb1954b7d24d19a9930ecf11d2e8cc677491e1d009e506f889ef069980a56968146f8bb5e634b7d0ed9b6c664b0d2339c5f755ddffb06fd186e2e2fd6a6ace45491ff54ad22b8dac6dd6bc8f75b8f27b1a05faa99feeddd13ae1cd895aef953bd1a425eb28163d0775c011ed6b9e059e495736ba5895827b60a5caaa1d8e90d25db6eb437d1608d4e675dcd46e719ba816d74e9e4d6b6df9d42e4c56527d3b6591426f4674bebbafcea45ae42dda4600d38034ca6f20e1e8fd223b69e0b8e62e4f4945b460d4db5c0dfd9884ebdd1fa604280bb6057b35750ce1b)
(br 164
(pk 5 16 0x85829c9ebabff4391b86653fc2ea702d35fa049e8f)
(br 102
(pk 9 28 0x9d1e63a4160b2af4776bace924547bbe2faab297e3312e6ceb6d82221322b5cf0afdb8abba49f7aee8ebbe224299dced1aa8e022fec7765525aee2876e7665860df478beaacaf787a8e457153bc45ceda1c79a13689768f6643b7145f55653711d4cff731b99584fbc8a9d5371c3a155e5ead8acee75dd256454c1195c775be47d3b2ddae85b2b7a2fb9a4bd8635fcb61ba33c88fb61de375f46323269111ed8ac88e26238a8478e83af44f7bc16f8f395956779c7618b0d1d58d81b021f948b4ad9917c1bfba07dbe9519c2d9b26f8ba4af08cb31b9e236daaa3d3a0d9b1e8bef0ce7d57eef91492049b8716754f30decc3858f4450b533911985363d7bd6ded0475f4e2f9af738be18a63374a9913e494ca9ec51edde3d1516aee9b27444797a479bd50692cf5ec656ef31edc85b03c7135e51ebde37754117)
(pk 9 31 0x15bc753afd865a4758a7628f3db9321e61bfea747cd2fda2ea97ed04475520e5ba76f43d8b15132760aea7288cf622d70753bc3b479992a0454c2a923bb8ef5673464aa3626d7229cbb636ef47b821deee0bf33942a72256482f1e6e55fbc49375b53bd4e722d6b8053cbf6dcf6b38bdce3347bb416bde6bb9147bb62fa2f8a55739630cad1ca419a9df538fb63cbfb1163661b6cb459a76bf458dd1a29738e46ee2f189ddfa9de8b3c6c913384a72168d50474513d73a8267c3cfb7823d6642b74d1b42ae29662f90a9c1392456bb0604bb35d5659ae9e04f6cec50b55228be09c91953d6295a36b3f51b40ae14b2ec3be6755fa744582369565a4c7b58175547aee450a9ca6a047bcd6746c4d169ded73943b4b49278db649d868e1a9c44cdd4e54d1a815685c8e7553904bb60afd65548e0df93173c86f8639d1186f316f4dba3aa6433ace9d814ddb330aa9ba1bb6261daf6e75689987775953a05375c6d274143a4f4b9b0b2cab0c2e7b3c8cdd4d4ac5f71c4716e9d8e3969076c0a46efac573899ca455dc1adfb385445913db9a7783b55f7a5a3c9a9eff)))))))
(br 146
(br 166
(pk 9 39 0x2fc820efd41a494f1ba2dfaf91bbab2cce4a90e92bd2d4f62acbed639f76c255bd01af4e72fa683e91d86ab9b2adbccc73af11d570b1875672bf475e906b5e8138402d9c39b3a603b6a92726b72a7a9bab068d31d6bcde015342db3dd2991c88c2f2b9e4dbfc8a32bcd165dace6b5b11baa8744acc9b5cee94ef746810cf5e0df7de4711c3a41bede2552dc3b09b4f0df7466556c45d3589592a5da4874bef409fe8b7eb943488616d75fa5117ea2e3a10a3ecc7466b728d536edd5af5b16ed591d1cb56f25591d04dddf428ab3dddcec4b734a16a90681ade0ecf1dda988814053b630c3ddaaccde91841afd2bc8a2e976abffa779ca3d471ad0402be956c65b16a813ef70b6611d781da6e79bd0b8f3a9bba68b42d8627b91c9b8be87252e62f8ddc227a2eade902868b8d20f0d682613d7681e171e9cd311d2dde96ccc36942daf1305c3d8e85c2abf55005adaf45898e52476fd0f44dd4c67957e03c8876fd279fe6c2113332083a3745dfe089d45dc6c2d44084c5c0f0fa3495e8f7193daf4dbef7e9fc668e356bb6ed6ebf746fbd020fa8e9ca5016169aa532a69074ff905bb30b753607a1f9fc7)
(br 169
(pk 9 30 0x1c230998166ec7f23b6f85c148b04328291bf9a739a5ae613fe878d2153cb31625f21ee7ab085fdaf59537b0cea94f99ffafe9c724af96bb5b9bc2ed79768b4939f2b068670ef4ed1e1f358594f37d64952ed991f62d73a3adbe378aa48ef1627d58841de2ec5aa7142ff3f3089be6ce715737dabf902e69279116cce4ca37808f8fe27d5edc6a7883a8eb932c5cc1a7fd6495554d0faadec8791f5c1dd7ed5e8a71139cdf1cbcc9e27c3c01db8de43ce2399415ec6fd708c79cdeb8417268692a7880419cd8f1abd926f9fe3cb55364d852767c9ed1d020bcf23e778e14792b1e5c311ddcb03415571b1944c10ecdc6bf5388cb0084b9b396bd247dfc8deb876114725d50f3551d3957dbd2afb9cf5ce2c17dd17916ca632a8983cd727be54d0f043348afce586f96568117536d44f923cc79cf2ce6f46a5e1f02d38474f3d010f669297e2225dd394ed2c8e4edff4783347579cf532c73623b508e84b0b9f77b9f764741e73005e9ac6c7a267397e9dcd29cb5cd867b17c7)
(br 175
(pk 8 36 0x1468df6d23b8671324202c776381e2e94adcf2b3626ecbed4e785ce5ecc54667ec73da5bc0d6ee9972a743d1a2f217e8ccddd7cb36cd9b10f84cba868d25d254605639a9f20f532795c2ffcf97262dc336cdcf7cdde0682df461b942c0b8481a0569a91a584d9ee9bb3906bf46e6b46c8e82228d6a8ca9b88267ed4c86a8ffab27b195e67f39359d46a8ed2b39e3a35aa5467fa4a505c4c141b90fc83e2403da57126cc2d31f29f4770568a9dff8d35263985d48242a7f944dabeff008dcd68d9bdd5ef066842052eec294f2c8e4b078169a278e0614f1c27fdd9fa5a1f35a386e2f126ef66bbddf227744d339b3de9d8616a6b7cd49bd56af)
(br 173
(pk 8 26 0x1adc743d2cd717bd28da25ca785d524bf8eb5852362eace92efba874858681d06cd8033b590fa988ec20b18deb88a2564ff3d83cbfaa410b85a013d37aa92834ffafda987d644c1fab352988e7a447a174498d29e3a76ab4b1ed5429c76dd7e96892f1131a292af51dc7a6dda2e353928d72229c9e20ac13d4b4ecfe92aa4155876016bdd8f955b59c79a392289058b)
(br 185
(pk 6 20 0xa66b57c1a2ecd39ccc9ad46175e11687d64fe27b0ff42316393bb5c42c11dcde4aa9409140b71fe46b8582b55c5)
(pk 9 25 0x5dbe4a352c8e36b76790c522af8eea67b0478d526a849c2a616f1c7757deaac02e4852101ffa21d700ae78c85295b5baa4ca948a10e4595cf1866d1b23a94423731cf2e71959a92afb8cf4f107896ca2f73cc2335f58d56195db962ab37a9857f22cbeded0b43c7b1c2f494e31520a166ea684894d38729b9d0fb38178210b5ace2e96d214ce70b8e332cce46e9e4ecd6078d7761325d58de9e7393c3e07b76412bce1549623ba241508ba2527d31524fe94c9fcc3691e0de3e4b94d59dccd67f65990b05e85d39d3e84de7453d42598ab422ea7b0473863d87817b736f9bb7a9647b19666b1b485120a708cdc717b0e34ffd9e934027ad6e65d904e51c79a6e099245d9dba332a256fbcff73650343a3d1704c7c927a579b7e60f1cc1f1b237521ba6a35a8f7995bd561ca6e8d0a448fbdab183a0a32ae46e410bb5e9d88e1712856f016496df3ded7761bdcad6352e8666f35e64ec0af7cd9cd62a48dd3b3fe721502aca94178e36fc3e98942e05d5a7e880fdcd739bf45f081efd1b97d9d88dcafef9a24f37b1cefb9f6f91ef4774b43cb3609aeaf5))))))
(br 161
(br 172
(pk 8 22 0xdb90512130751b1b57d2a4130d8cd1222969ded6e0fd58d6af26e7607de2136f370cd4d5222894b7a04d57ab7746dba38463a2588da8891c6735d6d726e6efa99ea5468f6239ad59bc411f4b0be9507d2894d4046bcc6f6b07cd41b2519cdd2557cdc0daaf5b81b1b36e0d88c747386efafe098df4caad49b6d1b82af2395ad36358e8883beae2d36991f2092add228ba4ef61c6d5895790cebe8f676193ab733db225d725c08043b11c9b56d4479b4492f9fbb)
(br 166
(pk 9 30 0x1a4f5ae6b3cba866777cbf2aa57d7a556ffb1f5f94777a48ebe9bc330d18f52ebceffc2bccc3b2edff90508d535ce6b61bff54ba84efcbef3cab1b8b3e784f664b25d5c2c9d9537ef786637e338e123d06866d2bf73e1c6f3db846eeac1a7a617ca16427bc1d352849a51dd7869a935e8e8e905bb3cb4cd70a9acd27556f8ee99c0b6df21533d3b340b5ee342d2ce11af3c410d1a59511d2dd1d63177b5f2dc67bd095f4c213468f3d45cab19a76ed42dcf0b98c2fbaf3ee8e51a51c1e43cbf1fd8cf6a9558f56516e28a977d9c6f4c7977c82a93b8a9bf3d35a1ef93b166fb5e4220b94ff96669578d4c659ab7192b5e5b3ff2c57a6a766f3f956f5ce6614c775bea66fc59530f04f8a35559992a392cdbe0f459fd558fae4cf62ae5eed0f739043bfffda5fb9c295488fa795de6c6e769dd0f2ccf4d6aa33d70ef0905cdee11e57ed735e52e78591)
(br 192
(pk 8 29 0x2d961dea6336959c2875484c0d19a547a128788bbe4387099cbe71ecff65696bbbbe3685fe7dd1357ed4eb1e470d90e4be719b194da40ffdaf15946572dd5216e565f73cea1a4b35473ff6b43d55c607836636babc1afaf38a9a66bbf5d8aa5f3b8d6a633556b8bdd69cea8753ebceb5f1af1e53af97dcbf91ec5e0daa5ba96bf1bbabd0b3f6222f708f4ee0d09a120befd8c3dcba725f397f0b3997ce7dd0777b25635ed4c31e1103d2a57c232e2ccac477673d3ed)
(br 188
(pk 8 22 0x1cd1b4c47f53b91a666b18f9c0fd3bf19637c8d871e6161369b1595346fa50b7c339c362ffcaf3850b6bcd7f94a5a4578dd166b198cb1bebb9c26942c82bb1fd0f199ac17193ddd0ca793b877ea9abf5dc5ee6dd719ad546670cb2acf555a659a8b696e3deb8fe3a51d398b904596e91ec049af28df25037dfcf91f7baca3fd2cb6d799866546fcad2b6cd29256bce14d9ef30eed0f10d38bc36b981f0b0b333e71f242a66317a16e7bf5de4d158b0677e03d07ffed)
(br 181
(pk 6 22 0xc5459d8b1b76beafc57b6685f35fa9973ed351855ba3b8cae6dd7cbdb6f9da7da159dd46e32d487f05e195f6eafa264296adc7dbaa37db30b95197e5896cac3e743a1ee3)
(pk 9 31 0x1991af91dc6ccddba33f844d1bfc2a8c1deb31661a7097864195b0a96618ab38cb8657d3eb766b731fcba17d3802777b22d8e5f1a509762accd8c2399bc97d18ccf5ee313e8ee03d8efc2f9af2f18ff0c2c95665f6bdc60791df2bf7f1ed6c597fdb8cad70c8dae69f45b9d965f2794de4a0fa04ff37b6ebf3c5954791e68477b0d2541f03eacab77ca6e946c9573d1e0d03da4e2b5e69384f2bb8749ae6f40bb65350adc5a079e5c6fef62dcec7b4a808ab38f9adb942e55b5cd27ab21f4d837760faac9b7baa7339d5c5f68168cac9b8328a1517437aadd9fe0798e2c9ecbe374a59bf34ab55a73e55f8b2139c2daf3cb5cbb31b8fbe2acee1baaf7c33d46cc3fd3866337d85c14b4baace6b13ec6cbeb8495165f0170b1af326852639fd16eaca793d2edc6d798edb2c6335eea1de42dd0dee11dcc6cadd8e1079d5e50ee1a0c555afbed3aedf1cefb0ef0cade328b2f86645f68eff32c414a84747b8c198d65376c9085fed0a8dbaca6655eed28476ec0f45b8dda949097d3bcb23d764b19b185f54be435a463bf0cddb0be7))))))
(br 166
(br 188
(br 169
(pk 8 24 0x2fdae3b96ce49f435b3fa6bafdd502c5a559ecda1ed09cafc6293637cb1a83dfa3df1dba7fe671e1e39fc27b7083843eeccb3197672ddbf0c55de3d969ff43de44b1ddba633d099dbe5e3df9ca1f16384fe6f0b8ee8f3d558fe0f459c9e648f4fe79752b1fc43fadd9abbd7d9ca2dd88f24271ff79c42b303e8cf8c3ff2dfa930b08e14f792a5da760fae385c94e761bb817ab3cbf4d5c712809ffbbedae217273d94f)
(pk 9 29 0x2ccee4b4a477859d52b5e55956c3ce58a1ee302867725f83c738f94773dbf4ce39e68d43c3bc5a8b215d895391913c6619cd21deb3b8dcd16426e3498c66bf6bce75f8eec22384c1e098dde2196e92f1c421b8b81e03da864ff25b242d2cde133cab3aadcc7735c67cead057b10b07d2b7ab5e3b8b98d2df0854e11dce6fdccec40b49394951cf52c5641e46d595af93b1199bd5685bbe70f38e428cdfe3b09cf5275879c73771865e4b2374a1095dda5167ba46bca75134080536396a758e86484bde6edc26f0ce61db06c4920230a1715343ef9953643ec3ecc20bef884f63ae757eac8b7186ba4ebba35dcfcdc543cd46fd54df6468c20be33bff202c903dfa7a7f7ff9ce2c1fb217e5185a5c7c716509cfc706c416456ebff2ce12055581e71d1dfc7e8aaac6f79733ad6a6a789dc591e17dd8dddf229e52ca780f7f26852056cf7bf4b2057f21e9eeaffd345bfdb62319641ed78c6c22d8fb0a03b7c2eb9c016a4f396b8f2de424a8fb028c28edd5937fe9e245898954a1e56d66ac8b27d9c0bb1af2e7337e2d339e2e4cfec9559cfe17078f4fefd2ecb7cc747f08bafd397fe5d9fc956ed673c4fd8f02a5e2894b4d6dfd3))
(br 139
(pk 6 21 0x210cc16ee426b40afbc32a766579cf8e0585c1a9616b0e16533bf19bb0ccdd66192995e6354816e39adae330cee8be4b2edfaa6e3f688e0f)
(br 111
(pk 8 28 0x35edb169ff6adcf0aacc60abbafa1929c3936e320864d6a66371cf70c9a8ae67f38d0884f1d521a61933a6f19990fb32ccc30ce33533d3f0cb27671e3c339fd9ac7756b5c8a4f85895c25dd4c162f86a96e9b133e1d6a76130654e3c8fd5b9576e04e768f4254a5b9e70a9b5e0d6d9293b0119c42e79cf1ce383c5599c32a60a2e31d24ffb1f6b38daa60e87ed5259866e3a1257bd4618cab40b69)
(pk 8 26 0x30d344d2c8e1ea3fe8fb358ee9d8bbad38f037e39e53d4eb0f3a8c815c935624ec5b6bc667bcc29213eadd35c7916951a806c81a61035a81ee8f8c13170e7aeec8f09b79da8590b04ce577dcf86052efdabb2d8b50b89f66fc6942f75af07747b18e4777385cc3ff8f0a7dea0505d8f8c6935a6ecc33016d20a7258a497c6342c690b98c17d7cd71b66dda902c244debb62788e7526b533bf6bdb36da1e2dddc1adfdd8bb4a85d17f0d58ed49569ff692ff7647b1866338c7c69417cd7a7f55f47702dae7a8738dbbe6130ef16bf1cdea35a4eac62573596ecf29c98cdd98c5f8e474bf9a6a6bd3dc75b16c6bcc474234bd319e2589fd5672ba83c3dede31b56eff47e8512d4a54bf3d8f1a4841525af7a5b6bbe587f6f3de396aca9078dffa8fd9d3))))
(br 111
(br 175
(pk 7 28 0x943edd5334d1e5bea413bed21ddc2784ef9f6858bdf22cccdce53893f70c5ad1590942a123dfa1b375d49433904662fdb0a8ebead4ed1e849ef0695fc71cba898d156b8a19a6aaf942dc71995a197c99466e3877d7c8516b2c3738bc5b0f)
(br 181
(pk 8 21 0x15a30d278c7dbe48bd2d9b6cdbdd36ea51232cb1a9b7575f07f7192a470d1b6eabe58b983c6ad7378169e20928513ce3c3728f49e4247c94b1732b3f53c2e4b6ec7ad89b7e990ef5a132b566115b1840b31ebc56b52542e1d966728ee0f0cabed1b975d27461b7c37d569e5b4ef656cd6c4956e87641098ee7a147621703e25b7d626beec524fe4f6df1066c728084c05b0913ba39653d05bb515e6dfdddb227a9d43bd0ec60ec94ca1f09bbe1de19dd6ef02f397d3ba761b)
(pk 9 37 0xea8f190fdb5db7c0b23cee1dde53aee9ac0d32db50b3d9e977385bae5f2be8db7288ba85033f29aaa7b3daf986613aaa5f2f40b6ea25af2bc4cb4adf97be878b4ec5e96cdf2873a99823d5e9132a65b36eb93bf124786aa57d42c896eb19df0a3943f090948a12f74431ddf43c0b4a7abe6da2eec327f1c779cee62364157531cc6f90efdbe19577ea893d42d6d5f4ee35be5cead59a2c5b79d54f4f66b4241a876df5f552f9111dc0b4202cf6732c420aea1b2584cc20aad751dc5f5cb74c2d7f39093371ce3e1956444189dbe3344058e4883f6260d8eeadc35b55f1ac3fcd966f2bd520a89110698cc71dc33afad173a1229ce71fc84dfa92aaad2ecf4df770db83d086773c777c2d9ada1de1944aeed14a560aad1cb661e3d5995f738bdf20a59877c2dba0ff33934f69)))
(br 106
(br 181
(pk 8 33 0x72e69b351b29c95f7b099bd9530a1e774967b2db1ec15e8f6d4e5254e73bcb15d46d72658affadc4d8bb9afe7284e34e65d0ce23b7e1b13536bbdfc264486ce5538ef15f848f896ca7b11394142df015677f356d8670ef46a5aa4bfdd0e8f1569cab356352b5155655cddd934b64a83a8db76455f962a76d84cf75cb2ddc78caab9259c5dace0db329d28f650751b21e1472d8a7262a9232cce6df30e6b6c9641b6a1c81594ee9479acce050e836b659f764da1eb356d74f0ddebb08b17adb4b548b7ca2e9957e32ace8d2fd6cd57ec1d2c525fc8da3ab6a1e6f3fb493518162db9268a4ff3c56285b9a6d10f012b7cdf16f8143a02d33b521fbb73b5d3c87d597e1b47)
(br 186
(pk 8 27 0xbdceea3c31a87acafca776a78deca8d2954efb69dab3bdabe36e157ee373baa7796d175d5ceaa40bdbf9951cbb53e3a174bb06602fbd1c6ddff27ace331787502655df1ff9aeb338d7cc6b29edaea2f937b49519995133b589ea7b68cd1d5f729f2b154edbd708d0ae64517d0219c3bdecd7d3b32eab6a3c0bcf5b3aa9c3df68bee56db5c344ef23b288f7b6a31c2664a8f61d78844db1948bf9e2050d76b5dd5e88e5b29eef132e63deeabe23874f5a87bcf11c4511db92a3b8cc1be11058f7adddf5f8517dd4f1dd8b60d6b9adcdcef9328893ce7db5d5bac6329af3c5956db763e1ed37b5cdce3ba6735877db1ebff6e4cd63a4edbf3b616b39bb595f9eb9eb3e18dddfa9c9e5f1ac5f24f687476a7b2965762c56b5b2ba47c2f8efd4ae97fab)
(pk 8 27 0x32aefba8cacd23a4aceaa32f385a9e9be38e5e88e7b5395ebf42ca70d5b2544266376f786630f6e3c5bf120527b0fb4b6d48bb6b186e3ada2d93c04fe5b4e775129b65074136a5630d3bb43edda1644ea1b0ff72ba359d6c4f43ea65ba47ab18d5a02eda7572e7553d908ee56dfac986f40d8597e7bed08d483e951fc9f1211f455256b97c9ebb4c64a9ed7eaf13dbbab07c37ffb2675955aa43e55eec229e1948f7c1abf0f70c29121b5b4f60eed7b0aacf6635f9ac1a2d9ac28374e195b696c13471947c1d0d5fc3eb2aa4f612a93c28f6d7c7e4c23910ee33abdb)))
(br 186
(pk 9 38 0x155fa9d8cc5ebbb8c2a119a0f3fea65df73a042e45d522aee2fbe8340597c7fa7733b5bd5f1f374b7414e7ae0fd5836d5c782e158d8ab7faaa78347347d1e8db5dcc9e012ec8dfe9366f9501fc51cfdd8c801ed03d4ef636f56650682a9d675b51b3f81ee67b7a32adb6c27aacff2553bdb614f27b0deab71a04f29de156cab5da48cb1e6e91952535cd167b9d8f75f0f89ee69adbd77e91626f30a9d854326e9654a786278bb943285e3c5f6eaef3fbbee7ada7b73a6ccaa361107b6cff05e3872f68ff114dd585c5e32bf6fc8a3ca5b4dd38ab2da07b5e9573bc171914d6dbb3fbf57e7a1773e19af61a05f79e56d769fe7cdff3c220efbf718bddf4a4f6e75361a9c895b078dd23183dcf6ef1c229de92816ba2dbb01eb657e693d1e025b54ebb9e432e73190b8cf5da1a55edb5)
(pk 8 25 0x26d270dbb3d69132579a93c31dfc79cfba26da7997e18b5f3f4150a24de9dffaea566e87c1e8d8284d5605a487bfbbb0fe0f8d2da2cab4f02fa55fed044f4b31dd1bdac302eef1a84f8ee6892551e72a761757cde47eeeb5249a8516ab0527f7cafb8e5ffe97cbf11a90287d3bdb2240f1a8f84dce17054d95e256ab2da3c894f0d934abaf9e9762bda8d3123dc916cd4da55a4b8f1e00ed83e9526bbe9b396d865f950e0a1fdd95f8ba7)))))))))
(br 180
(br 126
(br 111
(pk 8 29 0x25cf966ab517d3b73976f8a4f50526954bf360991884d76cb3c523f0c2d6d82fb5e6e8c6caa8f4d8a91e77346b40b4ce4059d7b1b79a7b4b4791133a2a6aa87f25ac06899fc2ab23dfd5f7f2a1c70e71aa3178991f3a0af46b64df47a9939b28bd54d2960719908281636c64b4d2b5a8347c490f9953e36b466c9202cc937c50ce45029276e1f17966b5edcdae719080fd5771326e68aa15cdb7fbc178f1f17b3bc499aaaad8d9d55a1d2369f060bad882f36e549b65069253c7e0e802d65b18f4efdc0509d69d5dd222757881df7186ba4339ee3bdcc7e9de43bdc27f19c9f50a7bebcea0e13c37e680f3ec3184adea7e1fd38d81d6a1f8f89b376b552966353618fcf595f11fc281c26caa5)
(br 139
(pk 9 33 0x3c4848ee69a951d5dc9b92273c8761f12c0b2b199271736eb51e3e26aa6bf1cc1a3cbb59c94455b6479e32fd673c96902863e24ead0d8aa56771f309e48b3c1ed9270dee630682c3c518053386c5357ec3ff3a2e36e860cf7bbc43368872c059f88743c64d89ece36f0272718503afd290386395d80ef10152a3d3ac21b466965daaa68055ac359c88cca3c8e518106aa97636afd674d6a318c6caeefa74ef4b2aae6ccb6c2e8f0fa287abb237e7c2e9db328f0aa74f2aa2fb6cf850b9b8dac20cb13c76e942e1f4e9a90dce365feb90225574b56e63352d5de9d1fa587c58a1aab6c8a35f7c59d625ee70aa7c1363c0b45be277aaa59cfc9bdfa771b9dab70a88c42dbed91fda256a656ed8d358854f3f247a45bf0b5e407d73c9a6114f8f0df9eeb9254e3f56b0ce4e1e722d534fddc4ea5d3816eebff889ad4b10bb9d2595be27a6be7bb)
(br 146
(pk 9 34 0x2136a7b769f0fb2b40a4b8c8b796adb934b25f05718cdb71df99260c9abb252271fb6e831dc661f3cbdc15c79938ae44fd709dfc768bfc49b1e27f5e365fa189a9e8d98c14e5f1715efa23f8ffdad705db70fbe51b21a4bdd2ce67dc6f8a0e6cdb85f4fea3fa48a94ece6dc927fb2e4c6d0bf6726b516907a272f8bad38457927a9cc9a0c0aaf7ba3c3eea7a43624e7c7989e6559442ed5f6a90a8b82e437a497373e1e53e57cdbe2b394ca192f3259923df4e3f1a326fe296fca632ca1a48ffe4dd4efd78f27bcdd613288b5dd858d39dafe4f7c75c218b8cb2d24c6d11fa9cdd83828ce2ea82e9d93f0ea71310a48b5df351153738da4571b32a7397c4272f82d9b67099e57eea3c8ae18315f13b40b42e37528ace23c2b79249db84d3b239b76113404da788eb62d521f958dbf359536e0d885ff334c215b934dae359d621ffc47a66969eea21383e8c7369a2d0b4e0ffaacbc9554efc393dbcd97643656789abf8d6a4a91c7f18d0cebbcf88ca93bde3f3ca96650398cb21535290ce9bdc445a5175e6f44cf3e4fe8b5cbb3d3a90f7a9268d3b31a591c5d90d840f4e68f1454bc37e336b)
(br 83
(pk 8 28 0x1c9e9fe151fa1e9237ca9b26e0cff6ec86a646641b0a1c8c221d0e45c3e872c23bcf9547c1f31e883e96631983e9fe47654135683e9fe1f7ba5a7e765f84c636a31c3aef068cd4ca59cb282e637bcd717e46f5167f19b8d77258fe19060e31888501317490ec2a7f83ac3358cc8646e36eb45a422bf1cd6baaef1f8771f2b4ba552dd4f8f70c7f5461527f4422149cebb6754bf888d23a7fbf1fa3d5a3feb98e6b442a720af89f158aad103f11dc2ab178dbb009450f47a6deb0c7a7f9256d9c27bb866270ab5c153c8b3f83bdeedd3)
(br 55
(pk 8 31 0x55bf228f59c5acc9170f714a7e36dcbfe7569c89c92d6f8b448b0fc0924165fee8546a1f451afa92c4d55a7751f056e955149a5a6b47eec92ed7a15be22ecab47c51a1735959fdb45990a89c9af5c5a66ec9aea1373b0d7e72a6ed1fbb83e7a3edc502cd66eeeeb3eb895e2769375ae728a2c9364a778b6ef89cb44d599089672b6fda2e9da2f8d52687c1f22d13513b334c6ba67a7c5088510de84ed6fe3aab5eedb9445a727f99d99496b95ad6e72b6abb5a2274f)
(br 194
(pk 5 14 0x4f1129cd3d5faa92e35b73ef56a892cbdd496d64b7fcc633)
(br 90
(pk 8 26 0x77d349d36f850f28854233bdfcd29f309e2969d81c2e4705d0e2ffbedb36f365928fd3bce73b03935c63f7c26a153f9384ea269dda3c459097db63fa8afd3f5213135fd24d2961545bb5558c633c552473fc2af7752280efebb895b734aee4ed7012b5a2633468b23a3a8d91736cc88e66594479aa77c5a232f57464526fef277bfc75dd9388eafda2a99fe654b08c60e8dd509dc5d709c19cc6d715b6cc91d4e9b0a907ae8d90d1e1309da8c98f10754a589d2d3)
(pk 8 27 0x453f8655761da0d0259e6e6a76bba3c26172cee6f5bb39c58f50cbf39c192cbf68e61c19ff1748f2bd0a861831315e5f222bd7e2bc8bfd8c2a954641d68457e3376b5e3f1dcff9358e76a108a8b6c5fdd1ff4b0d15b364bee4784dad3e44ff8fcc77cb0ca7c63b855a2aa6b3d038342730a6cd48ac30ab5c291b7e2331cfbb6e1cad4b4d9782187569ff7caeee39aaadb9c61a2d178ffb59444c90e664bf77c69cad0cd5fd49640995bb2bc1be5b1474ad476ee0c839620de93c5f35aa9072c5d1e08dff2bc5ec313237742332fb911df419186a763fbbc329df232519bb4237bc881ca2a906b1cce08e176dd651e8b375ac4e7a01259ffbb54910041df113eef33cef))))))))
(br 120
(br 146
(br 106
(pk 8 34 0x6aed40a496222655862f7513627bd651ebf1f8bea76ebf2a1257a77bdcc6af87e87075c653efabebf09be4f0a1c56147bef0ea1e2e862ba8bd4ebf1108bdefca57a12f757d667c7bc3e8f9236ea6bf2a12b2637bace0fbce1f05b9a915249f2d397187c2d871c80b87a775234be05af839df35752c4f55f651d6779f7a52b6544acf14790ca71f57cff112bc8ef7119ffbbc468742dcd43bd3bd1ebf17fcf477387c47f1)
(br 115
(pk 5 14 0x10d1c14ca4f71ba81ccab9d55cd3b1185d2d)
(br 119
(pk 5 12 0x134be473fc62aef4ef4526cdb52a854ec9a2e352301e3dae15)
(pk 9 27 0x11f5daa9df10b803b4647228f9ab76a964d4154c1d72a473c5c5fd71937a83ccd91c8ac52b3465798ed7a77d56bc1934b4350fa0eac908c3bd4dce2d12b6dc028b037c8f3732593b6688c54b3cec7ea77ac42eff03f367f876cc855673c48a47354907d0f0d8a49147e96cca526ae30adc4ad66a9e4e49bfa4d91be2fe4ec7dc983a537b71b32630559dae6b36594d77d06ab71366d54d5df3c6ef2a934f6e33959e353b66595751a918b4172c7e224cd2563f6df982e5391ddf211621d6b75f9142fb2448bd54ec7b346b62e543b3c5064d6542edbf30511d36ff26c54920302309942e7880ebff9bef008764710fe995bc8b4e69316453adf97ec1be4fd9ef734935075facadb74ef32bf9369bae35150faca19df4dc78b31e03169d363d4cfe8d71936171b76f244d81c1d4ef09bf25fe6545a789affa0529c5dfa654d431a4f48530a39ee0761985092bdc633328ba43829a40a8f361f47f91ea8f60729e6bf5a9c69df306b3634a217f3495343c2a15b8da2d6dc79118f39a1f68bffd479ecafa379a9dd4dd1983e9e534acb9ebf03a848c6173dfae6479dfc45388f9e6511cb50ee6dd05039fbd))))
(br 106
(pk 9 26 0x38e6cbfdd57e9ba95e4be7a12f71d47fbe2fe9874460d112995f1f2ad920669e2435b13593c9c288366747299447ee308d6b99ac5eea141f03bdf9c99c9b1f116e88d8cf741933d7dba634b133cb4fabedd07c9dae7ded59441cd838ada61459de3ce4ce46ca8a2568896334ef8f9dfe28fb2b61e9f10d56dc9b6713d4eb3ac91586ad08d507fdc7da1e9f9b3df9c1f17cf5cedd11f53c4e36bb1473e34f9df6a6b1f8d54c6293fb677dff36cd7ce27b98698eda278730ef79f57c65658291c4f53cce6b6d854c6232d03e1139e6547e4a9dd554d232d7e7dd19e256f36e8774f0bf3398cc25b41c99d1c460d05bbc1f57c14468f56fc421920ef47b56ea63f037be30cfd39ef1a212f893ee0d23116b4ad21e653a9aef26cfa3446ef94e8af84d445ad2efe644455326ddbcd866b3d46df93e3593ce35c17f1114847bf12f7b)
(pk 9 36 0xf447aee4d6553eb8caff086bfa62d3cbd3f887ccca9373b4191e1a3323c1e592cf5575b9243a114b7fc7fdaeaa4e06b50f6539f19a12b14b14cfba5fddcf28bd86ad6da9d3bd779937babe22558387268341d732181fa31ee13a19a31f9167c2a57dfc2385da33fd3b72a98a99dd502153fcb3500a3cff8347c9a3e57e2fcd73397146d2bf4cf53bdf13503b6dcf2c019b568dae6610e912b346e76ebe200f2b4cdd2193fe84a77bdc1a538f831e9f8277163e0753cd9f134f5b72c543b3f48f26cb9b23ebe36855f16d83f5a730d7143b3521a77f7c6ec1bdc9c114b3fe2e1506a7681219aa1c8c77da340a25b67fcf7a1c4e610690c7edd1181c3bab64db03e57fb83f5f9f19984ff835096e88c35cfbd92d0c3f4710ddcafacd38ab5f3ca52723dfe93cd6d7731091c385891935ee671547faf3c552727a2cf4466b32a9d8ff170391c1a228378827239ad1e8b759f419e90eda046cb2ab48f11f3c6511c194c45ef1e7a94e9c231d94da887d3a5aa8394e1a0ba3b187f4d38ded24adc33e2f4ad3cb6d7f77a61da2db74693c7bf998c56d38335aa85)))
(br 102
(br 146
(br 173
(pk 4 13 0x17f5f276b746bf9ff4b0b8da9f4d47b5d67)
(br 119
(pk 8 26 0x94aa8bee4d34a273df8fce44fcda622a3a0754a34a2e347cd964f4ca5290e5e26dfacfd85af284a8fd117c2fcd5946e3e886598fae759331cd7c63ea13698c4a5ba2fa49e536f685f469385cf2bf5363ed0257b3289dd39e1c1d2386694e77fc5376a24941d40ee8ef290ca9fdda58a082fd18b596e22c75029b4492bfc27724d96631875e4454907445f1b5672ec7ee700e8a2294b5ee79a552e9af7fd5f4b31afce7a85f038fc9bce8b591dce53bc1d370619aed172a8753bc817def78f2a9907d55270be3ca2f1d23)
(pk 8 24 0x5530c43c4ef6073328da3bcc23c3421f9ce378dfcaa4732eb74fa3cb2aad18f781f50ed79399488f6e3bf39acafd863681de995aa8b8e7c67f3d111b83eca9ce7c2a0705d3f7e455961c580e918fc7b95b44aa5f03a7dcfa9544be67b2ac5a7d0b0c4a4dbd89c8a4a3fb42be7bccaa97b237cdfccad7e7be6c65d6e253f09cbe611ede8fe0e718ba3d3f4c10bde65237ee7984ff618a0708c67289dfe693163f2c5ae4aea0bc7a6c4e4797e68f679564cafe2bf73cc202c66e36b72c44611cdaa4f8b0bd1627a8e3d6535c2a19c7e650bac8bc71bd42c8aefd7f931c993f38e647d42757cc22f54a59a30adc86ea5f3931745f3daa55370f7aaca498e3caabf3dcf94d6668fe4d9f07fd)))
(br 111
(pk 8 28 0x3d5de6543fd4442e7959584602e45af238f1f87e0e0d3e3cf3749cc467c3f1ea973c1aa644c8cd863f7c41d3fa7781c7793e23ba752fcb08c387f0908c078715e8f009113046dd4b7d1beab29a8f17c11963f2b7df27f0fa285fa668cf9ba4ebcd092989a1e52b0fc42cc9fd543feae6664bf2cf870cbbe991fba7df093de03d5180f0babc6563f0e03cd3abd1ef23af8bbc3f05c8c7cb3de6106a2426e7a124bdd25d4877a1eeedb0cc021fa77abf0e04c6679efbe2014ef179c7d4feb2bbabeb6ee82e1a2303dcf076b42ecb159d2ad88351b111843a8f20876174ef2da78264bea1101132a64f7e51f9ba54cb0d128773c9487b287c5e0763)
(br 166
(pk 8 40 0xfa8df536bd52444cb5dfa9de7a4f177de6552df2189b633d27d0240cce3f64df8b2d83e89abed6e0e89a8b9a4f19c96e7b1569fd992108d33d4add8dc6476589f96e2bff28fd5f2d8a6932f4b5e2ef0dc9be1707d4ef21a39af1ff07d7483307b5cb6f7807cb7b18cf7d3246a05844b22e321574abe3f19bd27b21ac9ff6eb956b73de61e8ca94ef4088f7790b5e0e81e54d7cf7985bbcf0be6171ac90d367bc578443c9163bb8f78c9a84f63cf3d5f1cf56b83c637f01259ef3fbfc4e289ed5a8f27afc47632ff9eea0ea51ba5b73df7a05ccff64a177bc1a277e9fc9e107742e64dfebbd5f4b87)
(pk 9 29 0x17708995f16196e1d52e623cc5eea81af94f7440c261decad4f10e1f45f326dbb69fec6e89c8aa55fbbca64fc7f6126c9e1a8f21d33839dac657dea5195cc3dc3f1a19c61d0b857e995a5f72a0d3d5de951c473fde44261ff5cf277977b75951fddae7754d28ada0d2da9e7ca054cc78f67f664ff27f3cf8f36d89e7460edbdd3b5ea51e995e4fd5deaf8651be5e8dd5cd0ce357c8eefbaaaa6ada2f8893c5e58af87bafa573caf3195f794ff6fe0d12c24d19765b47a683a17238f87472ca75dd0f7a2f73bf43b496bb982e5f7c4e6ff56b8ec91dd43e0f1babf96bba1c7edb7c49b4e8494f8c011f25b6ebe4b5d91ca31632a4713bec83d862bc8b5d244c229d52aabbe2771a9d0e6e92d1c4e17209112d7d3c96b6b9abee8c1e3fd1e2709d2cef054914aa773d5f4f3c81f0922c079164df4789825df9445f9b16a923aabaa3c955f1f0b113f366555351e4bae39cbfd13bf5e6bea44ca051207ea584f79ff0744a4e0f9289c1d1fc384d6c29d29e47bec807d7e3d6d09219fe92dd7b9f))))
(br 90
(br 146
(pk 8 25 0x1340f665be2b3bf47f59372052cd791493fc9707549af8f527d555e76974ab1b3e27f7b22884874e214fc244b4192e68dcc28495e0fd705c0fcc4e7c4b273bf999a75f9174ca79a38cde761bfe83c07a762a451ec7ffd61a7c9c3f93aaf38714ce6a40e891f885fdd4af3fc4e695397c07899c603b4efeea222773409fe68d290671afc217fa724ebb0cd79b1bbf4b27f2f83cb29ad740aa93915d48ea768da6c87cc9b4bee10cf66173618be473281dfd1b5492a5a7dd46e8b3ff5f)
(br 171
(pk 8 34 0x5b137cc9d645b7fb3dff437433f53be78b6f2a49ef093f473d41e3c44afdf77368c2df58f0c9c3bfe03c4c5b3df980f371febb346ea8f8309580f431f8893404011373c325b1bc582d5b4735c5f71a4aaa3c1e4423937c22ff645dfa56e810daf290cf11f9776bc579ed77812fc5fdcd74701ffa17a4f3c8a55a77535c651b1321dd553b08ecb7753ad8ffa6426b7e0d94b6ea0e9e5e61ba535c1e59fa13fbed9ae4a0c9ba2c2f5f)
(pk 9 34 0x4378c3a6aef01ebe6e22bf01e9d02b24747b9e194dfdd067fbb4c376845fe32a5532071fb9d1b2182f723f92947b5cec31f81c8ff21bb1c4baf7c46bd993711ea17cfe8d8bad7731dd641d4edfa470ba6a2cf8babf517875f5dcf892a6a35ee3f31dd5877e3285f3757c8e815b065cfc622e685f397c55f0c8fc0e03a523bfa36eacca3c86bb944b74f2c0390cb2bd3b23ed8fe4e757e806bfa5539e5774d40a344e3f7eac90c9b7efb85c0f21e0d1eeadbe33fe4738ebed7ad0fda22601e9df6a6cd1b0dfa2fb25460d1f81dce431dce4328dafb961db8a15730996d9929d298eea4756b19314bbd6c2277dc625a77c5261c070424e5b877bebe119604e870f7e03aa5fec2bee64e78b0cc2651119c3a596de52fd8dfc2e126fbc47b71b9c7e637c5930792cc68e4921c1f16732d89a3cb23f732184d1e3fda121de928f6184f8c85b66e2b4f641424c69de1daa5b6f885ecbf51b68a48dacc9a30c8369a5d46d6e37b316e2b5c4e05da337cc378f2dc1d3)))
(br 112
(pk 0 0 0x0)
(br 96
(br 111
(pk 8 23 0x84268973c97d5ee2f95e26cc31e4b07aba4f17c43be74c627f8da2e73f8beea0b919840e81f3a0bfb91ec687014d056d8e34dbb9fdcdcf31abef775ad1d48701e33d57d3a71d311952b02cb25a1e481d1de4b714f798d4c469d57dccc233a51861c5d216e9f7bce545daf7eb6c1aae93188d2c3bd5f7b81e73c3a26f80238b1b11485cc9a5a7b9b7ef055fcf7afa5277a0816ee35c78f6cbf463079f9340f1d81d05a9)
(br 146
(pk 8 28 0x5893755672c56b0a92e6bf9e5021392a2b8a259265679ea0553e646d3a6c5e7f70f5308f8c87e1a4b75c540b9be2657576bd08c4ccadadd552d295390a6bfc2e099daf5ee276ddadc85ae664f41dff13fd2c9b38bf1af9c5f704f6eeaa9e63591c3bdee27a716254a5a1c7fac5bacadb717bdefdbf83c1ef2335b0d369608dfdebe29f76dfb0bdf8e6f88bec353805fe21009edfd7e0a451f1e627643c6a8274e7a1daa42a0a0101ed64704efc8a3d5fcd21efe05b805ff662ccacd67c5154eea9a6dd623688f1b408f25a6de4a2c2eb3f79f177dce01169e426ccbef22b5d4e3c230bf47789375c2a7c5fe8dbbe38f9f2b7f4084fcc0a938ec429ab25f1ef50ffe62fd515246b15acb22fc79cc4ed79ffd)
(pk 9 31 0x1265b9ab6dafe1d9fe68dc54381efd056febfcca8e85562c3aa5f79a8d0f2291c141ef215526106f97f2d7790b2b539b65df5a87a9d2de27ef327ec47fbce7674cefe7e8ec7f238fe2ccae495a21de335adcb69fa5a629fea2d4e454ef58aa90ec022723cf8fd537329d62ff0ec0219b229baa38294e9d8d1e5f892bf43d77d33c4c69f0791c5ea7755b5cf251310ee678bf2a120d5de6353876d6ee7aa52c9aff07bdd1e0a1ea3dadc3b5de610559a7fa2d1789c32eb7718ddb54e67f2513eb9cf3f834cafd0a49f927a1703c5f569e5cc4611c8d8c3b177918986d274390f0ae36b1e92a9d4dcc28d6afdc62373cbf718f7d34ef074ad0a43cfd256d3908de138f0d285f9605db31847da21f2d4e9dfc3fcb21f0ea717b8c1e5688707a05cc4e237faab5c3b228fd1e63b21ef1a9cc61daab5c234713ddc7ca59f7b)))
(br 119
(pk 5 22 0x8b365d57d5272922d9d6b804c649a620e6d94b53ada19458553392cdc8e6b)
(pk 9 30 0x15152b9d13b321bb1833aead0b75322de24ef30df95398dc134278abef75dd4eeabf7a7f8b2bbbdfd1a36b2c9f19d5398deeeaaf895b5dfbadc13c3850bbc5a9d67597144e262eb5c15add5abf3d914491322b5bef3fc049d9a00246e36b13bdd5f534d7ec78153a63534d3fd1e3dfd8d8bb0ea59adc3fd36eab2267c446f55f7bafe75fa0b79878d3bb9feaa63dd1feda312b1a4dd32c61bc809f10e8dc7c5eab59909b5bc79ccc9cd275275c4f89a5b584d879d6b77265da3c024e0f27476a904cfd4b9d4713675f79fe2f0bab32ce4f2276666d33b44b35a59f8a05ae177aa3afd268e9e63dc92efc993404278f2c8986453c3aa4f129d342bfe2234ddb938474c2315b89b23bf269ff4127441f8827a9232563fd4f2c7a48d4eb23a478affb405956e1d2c808e736812383a78945ae792c45a59a95ddd45dcac9bd6e6b710a9805040f7323ac613edd4ebb03a48df12bddf2a9d3577a763c51757c5db1b26c5ebba9dd4f13ac7a360a636bd68ffb93068298d0e92016dc4de93a7a7b229269eda735959c99d7e45499ab6a762c21deef414853f1b4b118be1d915654c4556d8ae6db8467ae4d1694adf7b8ae73445d73a88c4d993783))))))))
(br 158
(br 120
(br 146
(pk 8 29 0x422e92e9c66070b8298c3ba7ca35f88d0b13ed7d4496b63be2c3205cd2fb44b8d6a1a3ab360eed1a9c29255992542df15f9da0e05acefd5f672eac31f2abdc6925cc97c17f322a2ad3e28dccd5bbdad2b109b4e6148a7fd0e2163e6097cb33e0a05a9fe49f6b29e2407ea53b192daee34398cca0a89c31a53e4734aa55f717d0407e6a5f691c1512c321be24fb911c588b49961fd172d02e635c7cd069841f47b2a1ce42e234dcecd6e1ada5ca8b6183a6a1f0cef4a1dd4ffa7def1a55e21d573479658be9b6cc8d448041d6e839ef1182b6fbe34c0393bed8b00bd)
(pk 9 27 0xf7f94a471dc4fa888e512f8feca15259617dac9f597236642eabf6e9967df1578ab2d7e721535a16c3873d2cd69df56b750b60bab0caf3de33e34be787cf4fe4f7307d424f79ff30b8d3b13835ba3320997b496460ed1f0cfbb0d99359eba9a90c472c8ec64b0951f2d7d7ba526351593ca7617fe4f5ba0e8397d03a1f6c45a88509f234a4d53be27fce423190d325da2d3329bcc9e9428c548790c8e8d3fed63b5f21f6ea53312a6aad93d9625849ee0b65b5e7cff82a88467688e5b188e4a25d78553b0d7951c22f8f91d0b6b85f11f3cffcd139e93ed78207cd55d32d6c57d31bdc4bba0a58b1a8484eeab3c651070287482594f88c0f161af0d5a514ef255addba65318cdeea74fc390fb75611b9bf350f7521d12174db66db23cf8f29f4f12bc4fe1382feace55acedb7531a6cf781c05bf25285c89612ce08f83a0534a2504105d8a3dfad2f4fd75f889536f884b123ecc9c59f3d218760ef300f65ee4be6f4b6d12cc88c142a47219e2ab11dec5d3))
(br 102
(br 186
(pk 9 30 0x9de7deca811f0de3aa72a477af7483aea0fedf25ba3c1ca9e6432a45c431d232bd06451d591c1901e9bb54eab5d8468ebfc5d8bf347a64ddae6e5586a717d553bd56473fcf6d7079524ebd3f9fe9aed11fe96460a3928dd679e1d207a3ab65911aa45f4f1fc234f73c0e1183c28cbe147f22dfe89f4e3f93d573a3fb496b90c029d7e8469f349a42a752608fe5f53ac8f95786279942917c6d39446c34d2da58d194b6355cc16fa985d20fa0f0dc7c179b3e177d991dd4e2eac93eb99454d280fecd1df0bbeb23705beea655af408fd3bd4c1d5b0649aff730fa6cb7573e76885bc9c837c1d0b7c0718c1f4c8e731b83a4566525363e58b64e7ad9992dd5832b24311bfcc116c7ea89a6e7fbbea617559f16c5b1f23a06778039957e2f559aff539fd855029dee7b2dc771faace5f19d0519b82e6ab1ba1e2f7182fc1c353bd8b)
(br 226
(pk 3 6 0x319848c663fa925)
(br 82
(pk 6 24 0x4262cf093c66070f9280e87653fe8f13b3fda0dacb045a87398b3f8cd3653f89ff10f0c5fbeaac897b1133a9ffd39bd3b76f8fec1bbc8727ed81e23)
(pk 9 35 0x27427f3df2a746bbe337539631f9af0dab5f1274dc89c317c037d40b425f2e6c119b185c2ddf95b307d0744e25efd31bbdbb7cad9f0ec62ca22651efd55a7c82f956bbe078dd86371f3ef1db9e8f20a341d0dd942e9d27987c65fee87f8261984cae7afc2edd553df89f10caac588783ffadda60e531283b0fb6249a8f6183f07036b6546952df132dde543f2370d8c25075697efa0bcb3ed31905df56a7d86eb779fa858dcadea8b3a9fa9c9d0e81eab06dff27f6c1d83a637c577aac0f4db951f836861f89e945f46a7c66dd01095d432ad8d393fe2fd28ee2fa12d79cb6633479c2fd0b746f8994d8f8fd16635dedbe0119c31a7e24891f1ed0c7be79e53aab00a384905df5f945f42c7e513845adbee7913ba44bfebbc03e92d889e4ee63329bfa6c0f2d803caaac6e0fe1b6e1c463ef06cc6ca1b8cef48d2b6347067410b8953f121987fd2c49123f0701c36536312bd3efddbe8750799586e6890387d82c6170b76ebc97d03ed88e0d83af8b6d3e2f94ded0c0d87eac530187269ec6efd2788623e5b9ca817de7bc2e4644a513c8336659da9))))
(br 96
(br 198
(pk 8 29 0x2dfd12f8a7caf0c8ff5492a2f711d940ef31a49c2e0f86c42e75cf5c35a8ed8933e4b42cbef6239d58632f8bc8d6f4bf7561dfb255f296f8283a7a729a36d85c3b274a4a3855ac98ac3d6e43d947e6d8f93e191e2fe7bee4927f98fc9d2fe318ec1d1687c3606fe3563de73271eff8acec349a675619d47dee07da68203f1f0d88d0b61954e67d82949b870eceac6254f1960ffc9bb3a5585065dd20f8d1868360a1d12d3036f42e6e1bb6c154d2dccf4e50bd90a64e08e6a398dee968dafdbf85c1b7153eaa55e6537a72954dff43fe641fdb4d1adca61ce936fcbfa60ff3275eacc58c3537f7145f0bed64111e2c6e9f11d16f253e632fbafa0da1d644e0f)
(pk 9 26 0x43c6e922e9e54ea61bfdee2cf8f0ebac8f15998a9b0eb992a9ba1333b3318fb61a6a9a6cda73de8d67266ffa58b6712a9dfb1a7f8dd7f8bbcc5d9df7561a05fe98abbdb7cd780ace8db99e24da50e932bbe57f1dafea77dee2a49cafd7cb0c5f1b804b40794cecd03f105af8a98fd28322d59dd47753ac8554dcc17b0dafae9f898c37c2d9ad9b8a4a8c68e7f80536fd408f8f434754f47eff115ac2a9a371ef15364eecc578dc46f2fbc6518ee7563e468fd560b4c9d0fd98b275167146e5fc5d8a1bc79df410a93a4e5577d82278d2aa9fe9763bf547c0e90e153183619a6513c297ca0ae7a74b1659af82b3bf80d82bfac17f3d85dc57f8c13fa4d8a634b7de878f11f0166e24d8b3a0a7face9477dfd3ec14b0b8decb993a8b7a25609cfb482ad4f95ac33745895ea74b47f3d4e95b54327b1b86e94ab1aebf189))
(br 60
(pk 7 36 0x25f68bead03a51f12b1836f70ca96071f6df00f1a2c5b739f1ccc7125ba606bc95edd2553afd3593c1b0b8f865f79942a6b2b668ff544b3657b7444a569254f14eba9e595b6e4f0751601370ec1f72a48e58f12c6db6872088c140f)
(br 72
(pk 5 20 0xbfa72dbb45afd7c4ca3f56b6dd4c67fd1e8b4f836370bbef)
(br 172
(pk 2 1 0x10e51)
(br 192
(pk 7 22 0x1b40b1a7cca4727c9c7e0e9fe4fbbead9ae6ed5481e9935e5241fd4fb6ff05644bf126a9e19cc07534a6559557b9bdf49f5fb0d4ef749309961c4fadbab9fe85dadbf5654d032c7ed303a5a16f761a7dd5d18546f3b4e48c88b2ddf3058ddaa70a9e27939ee6bf53bb4c65a2e9835432a6f3ab2b3a1cfffbc9716171f05)
(br 36
(pk 6 33 0x25beb60ead882995aecaddf7f49553d279ac695b3461af4a96fa2cb11f7882b2dd3bc464d60a3936d8bd2d6ee8c470e92a4fa1f1e2db941f9d1f23f647e73cfe67560780502dd)
(pk 9 32 0x19ebb4bf44d5baad6e78bd26511ac8642a81714954db950503a499303c9a9d02c4959ca0e8676679fb1ca69cafcf475617cae93c5a5cf2dbab2a03bf22e2da6ebdf792a38636a63e5507993372aa7872734efd97142a45174e917f5446a77c4848abb0322fd1b04aa1d13d3b1b59c07b94f62ea3dfaff1f217f0c78d3914f2eae64efc5da10bde5639f3f66e2cbfd5207d694ec0ed1982bbab3b4b6f775d79571b2554d02fe74623672cfd5aa5ac16d76a6f959cf29ca3daab327f0bfccddf78b71b491a43a72b3a811f326e2a760a077e93cd60786f877d947e9f319c98685d4d78ce6e69538bad759156ad3799fe349863297c5f757dae173cc985f7bbe2ea5125630eadda517ba5b982f7a6469a70cbd1837dd47ed7b9e339af5d9ce36924abf843daf17b9bb79e7b65348394cd340a52a8ed5d8ee722fafb53299fd24ddcd647d026b4d03e2c73dd1e0a6c9526e742e0bc6de932a05d48a2e9ca55c5a988dfa02d3c3c246d60a0782f24951c6dd292a813ca3de9279ace53fba301249ad52fd32a6c6e3cc5bd)))))))))
(br 166
(br 126
(br 139
(pk 8 24 0xa61dd82a65517966100b6df131b950cc7e2e925b85b867609ff357a5f106898179e357c677a766d86c96a6549c3cc512cdfc0936772b56402ccbfb2c969cc4cf72fdf7c2de4b3f13dd627c76c8e4ed4f043c3c724cdc6858363f2513ace0a2d40a37c867b17b909669a92fff0de8452c5f46a48fc0b054fa16f72673d16b9b0447db4b2542d08b3b05edf97ebb6b1fff1886a9efcd676b816e78037e408b5cc95fe05d6e6baae09cd9309de4c1e54c29d84e2e0509df14ac14317d276bbb05ca92ec430b7af893e926e3d1b874a7785b8cc4e9d85c338990b61bfe17f6e3d24fbb0dcddc2f9e73f70aa3a6a5d1ed9cc2e42e35960b3292bbb6e256ab763723cb398b53a4374271ccead5f91cbf7ac106cadb2f8a583)
(br 111
(pk 8 27 0x1d2e8cf70df6f2288b79ba56717dd5f7a6a4b6e4573171bc3a34b2678a77b5b836aa06cf5b71faa8beea19d3b3fe9f13b87db1a48b044c4d42db6222f9bc4d520ebdc345b1176a05dbd65e932a33419a4e56dc7e6365ba77b5b92a9da6dcf0596751936a4ec4f952761706d82589141d7de1d9e2be8d4e5969deaa2a4906dc50ba77b5db7554b7c1d3c5adc8ac1326e4c6f7afbc3b1b4bb02ab5ae02154b6b11d115c8511454ee90755407d454d4222fc49a6d02b1d924934b789507486c6711d2edca1be497a06d7ed241be15b626a03ad2ad6dc8eed90fe7817ab0469617b8674fcd8ffd18e29b695459de06d2c147ea94ef32bf7a5)
(br 181
(pk 8 28 0x2578deb5d1d0ce415de155f50e63395bb45b953f9fe3d9b02a182ed46945845eace26279aac9ef46732cef5e23d47095e63693c4ed743a48be738a9f1ad08a9fd1ac9ea512adb459cde86ce28cdb32ecf13ca767ab2639639c19162ef9acebb89915ae4349205fcd49459172506fa77bb02f167f59254f0f445e564338f2d296f9ec57dbff0edda4e05250dcd0f2b9939a8cca97e157709c17a98c0a334f09c1d3ce762efe90cd851c6f6d90afcf2945ee0ad18a9fbc5cea4428984cc33c1693dd7ed988cf87b7ede9ad06f3dfbe1cd21b26b9cb0fef230b5b8c6144e11ade6739f39cec6f050d9cece1460eefc50bf1777c4e43e6d739a52b6ce54f1a7c9e9245ddcff6667)
(pk 8 27 0x215f815db2cf419f6c962fb5984f78c2ff9da72973e4fd688d9f7fe3b9b311139876c2a556dab5ff98428227fc2af4cbed089fbef045a52ccc7fe5ff88e6a29f46966616cc7ea917ddf1c997cee157c5cfbf033c90d814e57e28cbe34a9cf0e34a59b3f89ca2c1f54cb6e1634ac51967bd4c9853b19a558c1dc474ee72e7bf3fe45f106742255ef7dee7bd20da1fd5860bfb955a582776655a45496198735df73b5c7a2a0aa789337bb02786d661a169b3577dc82a860a9382f646305f7186270e1ac2c7b86bb93cfeb2aa35e08ef16db2a67df11832c149e9a6b156fdf12feb6163f3048937ee7c4cc3bb07a8f8aed5ae4bf9f5179))))
(br 98
(pk 0 0 0x0)
(br 120
(pk 9 28 0x39c9f417cac3e38d397fe0a0d332882dfdc7b4ed525b9c2136ff009a90ce76fac92ed97e2973cdb9f27cfc9d8580afb8fc29431cb3b166336fddcf132f86acabbf0abd2059564d8957d49f28cfd7b31b04c1752af5f1a256547c6ad3392aed60b8cf7b7d4c59478e18d5de1f4dd25798c8a0cd797d1146d5906c6e797e7ec17532af29af45868ab598b757a5b7d4c4429562aed89ea766a8ebef31a3d06014d946672cbe87965afa72510746b9dab25868ff8b0091a2e02d8430913d8360c27872358c479fe450696264e113bd287256be16559046a1a7944e87255f52cfc55999840b6d909e5396bdf0a5a2cc7864b30bff3191f0b76a2f9eff86de6cd3cb6e4520b93172193d3ef8cd937ae1513b3754e4326b234e608a54ff3de02cccc6519c854fa506bdf99cdb0cbf6322c89ca7c863f611ceafe897ae4a4f8f13495cf359db3e7c6a98e58760e8f33a41ab26c941d21a74b120aca3d86f4858e5535060517208350b99ca756722c331c90437f805fa147eb26552cc60d117f1844326cbab06851c78f50417be9363b32a4dc1e094c0e95ee7a0efc9e4d5527993479fe7888f69261602a0e186782418ec233e872769)
(br 94
(pk 6 19 0x73d7791eac288f7d11e989bbf6936f8ab2238f77ffa239f84ac8fb3433262528a999320b9444b64f0b81e83)
(br 72
(pk 6 24 0xc19a05f93da1b2dc63811a3a6b629b02ce833ad9357d2ec8a768e4eb95addb6870bb74f10ec6683)
(br 112
(pk 6 20 0xd7a3888515da383a3737a3a28fa331a9911c9927dcfbe91d336bc46583608e5d8ced7cb532b2373fe9b0ec1bab2fb0e08d4874a5)
(br 186
(br 102
(pk 7 18 0xf2ab218887b471988aadfce8d7d377303bfa1760f1bc783707cf8e8e6835f79bc1be9b4f08eaa155343409bd36b27fa67074b263266f160c69e8ee8c0f198dc1d8e9af01e2fafd86d74fb84f9794beeb708c79fe332c9b8e2d3ed7913fc9ffd7469ded6e47b623ca4c91702f48b9d1aad0268df78dd360bb4593d3bc3e91132fd1732a110eb5b81e03c04ab33a9)
(pk 9 25 0x3ef2ca2dbdd1a77a760d731ea2ce17f9ccdef172a37a3965fae524c79315c9a683a9f45b6ed6ed62395e6097660a39fe3dd949002df33b95692cd7d47a549f02d49ef5c010e564dbcdc2247384f27b1ba05adea9f101deaf6bca9595d377a77a7a493bcafea3958bc1176151dcc68d1635c3de93e6e43c0fa6e0ae522ec962a689e27aeeca4915d4362c102dcc2a7aff0c991395ffab0dc1de0a8f6931fa4690dde83c47145f798c5dd329978a778ff26dfbab02bac3d65fc55c6acfba3c0d17076aec53190962ce917db6692fde2210526dc103bdf2833ce074051c193d490502ecee6d6249c78245736b729827f11dea98af878f7f47bc65feb9cae655fbac83c23dfbf54cabe33fe7c235e136ca9d7bfafd4cd583533953f7833a54bf6921f4cbfe2a7d28f2928fdcf6085b834c66905553739957775faef2aca3826bfdcbf6e29bc1577b948798cfc1defd82bbc7ebe90fc317d3ed23c80885826e3fec9669c5a18aa78a2cd1bef3fc02e634a53d53433946e7fc463a33))
(br 122
(pk 0 0 0x0)
(br 84
(pk 6 20 0x1ee2e745f4f91396e8f50c02496922c29ef298f73ae518c3635ab13dcc7627eb8c6d73d55a4b053ee6d61936a6e37c38860f)
(br 100
(pk 7 26 0x35bf614c69a6b1acf2f5b73a9b5673c405cf93ac9ba343b99a5ca4be2758d176f4c65143cd49519b6d4c45289d29f4777480ea39ac763195eb226577b7582334392a0ae8c5f118b1a9ad65ccc9a1c47f49a23b58350e4a9edfa3311728866e4ea78339d6546b8502b921de2e4c879f2bcf2274bc8dc3b289ab193c6919dd19930da76ab)
(pk 9 37 0x346db0517d86a6011748a35d9cf7b8a368b5342ab29de8628d3a46178a7d0e64c359ebc9629a4aa7d4cc9ac88c0b9954dc2543a9a92157141f8753bf78e7936b93abf6b38b535b68e755d9546ed461a638a0ea1a691c0eb598c43e8cbb12b1fe98fed21d20235c08a3398026ebf532567c4528374a9d4f1a40da54f53a814b7d5444f13c9931ed1c0ef31e58cbb1466549f363d9ad553eb2e637278ed3b1af36fb6e8ce130895b663f4334a5be68c14c982e8e576795dd3e869215470769e7fc669da6eacfbc4707897d4cd57ed1c2afe37734311fd204a60a9b3f9b62fd54fa38cd646e229d879474fa6cd633ab1a93d3b4f8dd643b4d9ac050f1629ce8c6ff623dde26447be83e9e2374b48861b32b459ad774093af47fd72ec3b1bac80a7c6957b74446687078b157edaef97eb9a6b6c3b3466ab2154da993a6e4ec58953e47011ba485ae8100aee578fc1b5f83d0cc99369ee5)))))))))))
(br 164
(br 126
(br 139
(pk 8 27 0x2764aaef329042e430f70d654e14078d38fd23d7fd1ee73e3ba32cf87d868be40fb82a8f3c914ff40a690cd42ede1f8f924c3bbb04733e2f914bb3c90ea4f8929e13fe4354afc925f7143e9bcc4d353cb9876e2c74ff7deb2e8c826f218675487defb660aeee742d6415cd7ef7d736ca70773928ffe754a7472ab8c07a760b74de85b98e6fdee2f85d1ed62529fc4e7243b1baa49295209c51723a687d5419cde7bb60f839b67a9232b79043ef89ff5f42e268f83)
(pk 9 27 0x3f7bbfdec24797bc951e6f2ee3de97dc1e61d77805ecef0f7bd43efad710e95fe99f7a2f9e4736c6579831fd345f751ced83f7bbfd34791c3f1323adb346a6bebe272136b8770617378f87e6dfb869efd1882f7788263f4a8a2e7757fc3fe338eba2513abe23f42cbe5f79cbeb530d2916e47c5f79c9584f6a4aa5783f0edd256907623cbd8e8b577551fc3aa4a66917418177fcd27bd1838453e37e0de63dcacb11b47b5a3f6dd1a4759d542a739a1ed3926dd1a7974643db0a268ca32fba50b81c144a9526c1d373dce25f48d5e44abfe0ab4aa42fe64e7a28f20eaa7807136dbdd1e4ad65dc875689aba417f74779ba419d827adce342d4cd185dcfe90f986ca0289b2619c1f3d75831bfdc1bfab0c0ee74d6d8f92af4874904751f5517496b7359e82d493c05a69f0743bbe83b6a1eeca3e4f2c5ba0a4559c26b62256029176c32edf6bfb8ca3e19e3a6913dc724f432752d4147ab293cd5f125426ad6db78e45f06ba9ab74f496ea6d6ea9074a37c7869417de9d8bb350f83465eacb73ef4d665951af15f15b1099ea53f37))
(br 194
(pk 5 22 0xf761a5535dc0be3569ef72a1d805c5593944ad6be84c82e7bf5163f)
(br 184
(pk 7 30 0x940c7a93f29a5be895a44acd19821a3e6e947966e33c44a87f721d4f746ebe93d52d74a07a3a0d3fd9ad16dd3489634e7fa7afcaa76312a816d929ac536bc7db67a78b74ff8b1300f534fb6c7fa3128ddee7fc6a2dca67e1d9cd2a816d97da93c51edd459ac3a03c95ee8f72c4aef0360c37348ba6c02ab)
(br 102
(pk 8 34 0xbbd7d664f42ad78fb738376fa9b10ce7e4496c31aedee34e3a9074238dd548ae8cfdc60d4257d4ce8218e9c589df52a67bdd18999f09a8e7ef2459a31b8e5527e2fd393f739668d4f936a5b3897469b27e3a0d17efa1fdde8df129321714d1d554dbf9ce686eb654bef6662cd7feb28c709134fc05c600a38f8236252d371a7cf2017f89489a63dbd7e93e6e2380a189de95d19ef71a1dd42252c3afa9b00ba343dfa7bde9a65363225e7741f31bee946a16f8855ceaaea0d17d3edd6bc41430f0c586eb66ecf87e2400c383ec69b0b7cf789831b2827a56b62e8d02a709f68c7e24339f986a943932ff872ad93c0f238e54b68207ad8876d785d4ec69bab0867b374de241a64cf247559123e7fc02fd71ed91a01f4c99d6c94ff83e6e5334ef4b66c62fa7c1f5b7ca8d569b8f)
(br 101
(pk 7 23 0x4b7c1f16e57b8f6cd23f15e267a7f827ba0bf821a5b38d2a3c07e992b46c62c69be09fa6241b8f9cb9e0d72a0fbfd0ef48e45f3db9d0264ea4b64add4d9e98fdc6f011068b1ba3c6ff78927a6cb64ae50e42a59a693dfa833d60c48b9afab)
(br 181
(pk 7 20 0x8d87730e495c70eea6e7a4f07c8737fd01e4373208748b7eb6c7c2dcde3f8746bf28ee87f7c099bb99fec7e4f259f07c26e51fe6f03e0c68d6c43177ffd55e05c68af8315fc60fc5b5d2907efcbb66c4a27a2bc95070ea6f897d21af6f1f17f724f3805c3d7e72bf5cd068b3fd85c7e5bf89f1dd)
(pk 9 29 0x7b7c4e582d173afc84be12f9c69f5d460a5ef9d5663f3a8163b9cb181a9f6947894c3633fda30fef68e6db8d44394b3eaae353b2b923ad4fc4f10995b1d113261c9f5fafa0d3cbe28742c3ea731aec9f598733f36377ab0dce1bdf57784d0b06a1f6ccac3700bf8a543afea4e553a166b09b8cbb0fdce1fea3ad4b1e09c509a7c9f7c5b6f7ca86e75632ed3ee55ba6b39476374dd77a16e343afc3b209e43e0260a7dd41e2ed86137ae7db374b4489c33c4e54e859537ed6e3f27f326f7197eaf36eacbe9a8dc6cae55ba013d31c5a3c6d98ce459d2f1afae28e34aa241459e4db6b73f8f8fef50ba90981e8e7381e45cfba966579e90b1f71bfcffc2af88ba6b3d374b751ee548ffa862a81616e8132699cf2e79fa350e43f1b953fd7e7a5115e1d64aacfd1ae79ef289567d7e6ddf437fd3ca19e93f0e64ea44a6f06bd86b4a7a758900aec4ffea35b69b2d8ec44f1ee93e2f8ba079bd7ed7469ac9e2d7e9e9fee38f0ff73e5b395c6729b00b6c9f0da9f217c27b6ba765ba95f80536af3d2edba8256c193e2e2563f7)))))))
(br 182
(br 126
(br 186
(pk 8 25 0x3f4ec536bc291b9d87e9cc653171e52246dc2655860bcfb8c86a9e46e948fc1a8793ebe10a88852d79eba966c35b54cbb31b287b1ec3a1a3d855f815c29f2efce6332a9db9e9b0160fa19c9dd79c57f5f5f08554ca16d7067220fddcbbedf2753cf85774db9e98c77e10c97b651fcbfda538156d739fcf685afd4e2beee794f4d331b5e23da058d94fd44a6f6bc3a66250de365b5e2e78bea70f9c61f7b10d50f6e1ed20e999511db)
(br 228
(pk 9 27 0x35cf4e66f7a9a5dab5d405d1db4817f1fe36aa6b0caa046617766d9bb02dfe0d3285ddad77b36de48b736edaee51fe6bb1cd8caf12771e2daed531f8553a19a2428b35a997c32db5b3be916ddcf8631985569b87a4e9f3cb6d160d756b9ac6fca82ccca5d9ebde878349dee53d8e53339f091fecac743d753ba54df22b29936d8cd1b6f1ca3a45b50f7627408ff0741502cc9fc4f3632a53f563066b343dc6aabeaa4c6dd3ba4e11f90d64de5d86eb6874f67a81e8c9a4340a367f6bc1d229c8ca2ff543a9db6f14a3d9cc8eaaa36b385bee327a1edbc929f56b9dab28746daeab3e395351145d6b465319fe0fa0a056a56173855b362acfbc93e6e02c754d3b2764eb2e7ece103ef461d25306a6c4edfb70609e824ee8dbb46d1d2a9e957b43a4927b290e6b28aec422e055351e2746d0273da3f43945c2a904ef5953b47f279b014cd5217329ef52abb45f46db39f9d)
(br 210
(pk 8 28 0xf4d68136d0f228b27477d3aeee6e70ce7f59b4adcf3d1ed39acaf384c77c85d3a84e74f5f42ce9e3441bf269ae9a4e656a70702bdafabf1f31d02e34a77a6f09d0c2f4c075327a074494a9c82432bd3b36c9dcf2cda26db59ffbd0685c7b9d7228b6c7246b414ada425daa9bd1b21ee8333dcda4e1994e6db39c0ead68966bfaa9d88dd3555fb445b9967c73cf783aef6959c22246ebc22e4070d219958c07e3)
(pk 9 26 0x1d405a98a6ef5f8ba4fff9e3df7d29f3213743478acc0736894de14a3c9e7fe0d3844fcd5a6bea3a8fd5035d4fcbe17c29ffbd4a4bf756312f18957609de9ce0d7e4973a6aa495f5ed7729998a696ef2b79e17908529834e7e6bbc458c7f39bd59964461e17a79367a4378f683eed0a4f1665c512db4f67947b5c8ae63735916ed2674f58a0b7793b652cc9ecd637922d0ff446ce378e7cd1531092798b5c64f20a3a37aec831f1ec783f7e49d707dfc93bb248bd0fb47b4fe18a3df9d053837cafe35946522d9977ebda560ef072fe52cc883252732a077464ec52e3db29896fcd90551b6c650fa555781d96ed7ba34e9987f35ffe7fe95d181dc8db9d89d3a1721c6c4103aecf425bed8cd066d80b66d785ccabf468503e4b34f63f0aa74f2368dda2d735b8dd4e414f70cc752a7))))
(br 120
(br 146
(pk 8 27 0x8dffdeba376d3852791eb2b9c9e0f998b3e676e1a7c8d06f18ca4aab474664531b461ce7658ba30a48a3f5f9db4e635b1474cacd9653e561d83eef949466dbee732a1dafea8f555cd251e4f13d2bbe5144a1c9629618766d2da1f1538c95ac9f03a35b7ca2334b6198c974c7ee7ea737244b44854e7f4ed6556f9530ece5da5f089ec290ece1557cbb4e5bad2b20ba8cd3e2f98ef495f36551fe5f395ae8f35a998dc6ea72c33dfd)
(pk 9 30 0x55a6d34964b55bbe873961ab5e4579b6a776cb00876070fc9d1e03c48f906f6c883e91df1fe783a09b635365963f63e92dc0ec30cbda812c5772ad662f1970c9e27056e87df18fe343b47c863f2898eca1a7255ea3581a3f4e32c7496f4a6618fd6bd273c3a46c392c3ee792dd8faad0382bd3b69432f5497a41fafaca4331aadcf4db6a712c3b9f6d2c89dcb0b965947cf10ec2a7faac327a6b8b0a793564ef9e073e1ab21ab0f9173c5f3857e3f77ca2217b4756d426694df3b368966ca0228659c2ad7a49e84be135fdf2cca2e7adacaf6276f46769088a255e1fbe5e92cc32ad03b451dbe89a2dd7e3df6a9da2ad1491a26c1c4ed13feac38432cf96503ab5a3c63c2d7816e8d1ea657a580e29ea5976b5d1e5514b8ff4e377cb313adaa7b64da0db63b9f))
(br 72
(pk 7 29 0x1a17dd5254e6b5f5167283c141bce9fe0c9d2729d76e338c1f57d693fae13ad9ec48049d3f8bebeab4e457b95ae6b07915cf0744e4fadaef1201199767a0a7e8d93fda384ad0d1704e3fb68df1ffba63)
(br 96
(pk 9 24 0x4e9293abf4dd56c53595a146b77e34fdd715b62a52ecb162dccadbb9d51a5d8fc322fab4b31fe9d385f722dbfaa7392d1aca2a687bf586377a5f5c651db4a9d4dbf40f5f9fa07d305f539dd98953ad1e78d727c7c1f1244e183e079f9d43f539f4a5f2d780ffd65157b66dd37ebe5a272c344c393e2527012245cf48d5f85a929f698c0780f8d86dab1acbe03c5b94d76aa7a0bed74e17ea4fe7193abb8b01ec67e94f3a8f553f9e3da7353bf4556f3f9eafc9b07f6baa1c194597cab3391607a6854f6ac9f5519675e245e1aee5f9fd864ddb5e4e77cba9bc14e65f3fa8bfc8b1e9fdfe46d30ce6bdb10f38daead4c945d198c33a99b66efbc5d9f8f0c49daca2a9ba9d4e7c8d7466343c34a7c54a718dfda00bf955daa6cc85432fd3f9bd0805f69bd363f5f8bf8627eac086e8a03eee2cf6869567f4ef17aeefd0cfb603ce16bc1a6373adac3ea7692a9d38fcb)
(br 60
(pk 6 25 0x946ebf3f924be8331a9d1f2c1ba516e125965c3a3657836ad8be9b0aa9cfe0d9da2c4b3a7bc2d077e85c495de58b4fe6ba06755aea0f6d8f936f5e9)
(pk 9 30 0x9d3a869f7fea3cde5b3a834dce65b1b8346fb249a7369d70c0d721b96d28a63466ffb5a068fce54d5a155d87e46cfbef3785d4eea546e7a1c0d9d54e6c422a7da59532bcde6656a48554d7eed2752a1f8caa7162d342afbc1d61a9c6fd78de6d449e23fff5ca9edae370dc0455ce9628f1bdc66e15728899d318dc45af27b5d1e0d830dd4ed672b1b2368f0795603c5eccb5d0712452acedabd1aee5dcffccab03f0c45f6b98b87f22cdb64be8f2ad294eab5b39a24fe6e769da0ffd39a2c6f36213fe6cbb21718ef6b8da9259aa77dafbbcab3bc76d96b83c5ecc8228bb236aa5df3d8bd7f8663a3c58a5136fea65cfab2ca29af5b2a9baeeca1969a9fa87e3d957e5ce2fafdda6675cff2da9c1e8d864d781ee65bab268ffa8b20ffd1e535f121961be51b76b8d4e42a9385d5bd365f8e15dfb4b62f17dd4bb0bb8355b5e922f2c5d5fa4d9d4a485ce555dfb798e6b67e490bacbef17d571e0b702ce117dce7b55372afc9af4eadaeff1b29ce2f8cb4d12e78654eb2928d83a7fa59f1f9646c18e0fb5bcd6eaab549db16377a2360ebb5cf19ce1db))))))
(br 126
(br 210
(pk 9 29 0x53910ef1e29e057a7b5373dd8ddec41df0b1fe72f5f2b0cbbd68ff3f9aaec5d82f3c5dc861e4f2ec349b0ef2541c2ed040f3b2c92ab4d50f2bd4f37ca2b75df1532ec5209d86445ba7cc3960ef02813274117b5e4b76ea7c8a581ea89b83050e583273525379761be03ad2b6cdaf19852d887d0b703eaed5d2010286fb9e5312ffe1329dacf45f7773d27d3e5128b735c6eddaa09aec1c0fa729e4f12b52a7fb9f06038f8aa148547d83b51ae771d082130e92211bb9e5ae578475e13cef4ec7fbca5dbe5f1394fb0d4d529614b9e338f6a62729858d84584ad53a59ff17b9e0d54b8a9da17e92b54e861e5aedd1eceddf65657c753e411dc84410993866dd1ddf1e7aa4f935b9d442701e77861ed05cf6ee346edee984e86f49841ea09154a987cf11e5836184585cf19c384996ecbc1)
(pk 9 32 0x6e6eb9c83330a9fe7fc42261eacd1adbe33555f62fb9daf1ddf0aa428f61fd44712aa3822a7aaeef891ae5e454b9c378ca90571bd8f5c6ad3dc2cbbd386f862eda571a746e128aa509278ee2f8b34b721eec5296ccaf3fcddee8564df46fb5e0d351051c2dcde830ce4410cffdd42426d9bde54643c2b054e222bc6719d307da1e1de2f7fe589821a599ff20f66a7107d1aef21a1fd401474fa9973fd20df61b5e19c6622c27514e4fab3718eef88dcf8adaa20df7464da796c49d1b0a75546c3574877aa54d3b0e90b74183825f4857de64dbb72a19c8e23cd8f6f1277bc97d91eda056544acec6ecd7c7528381d7f80ec1837c19d29fe471bc1bf6d03c6cc146c9ef9618ddc66f4d91b076a277b468d29c77148f63bd5d205dd5de3c2f11ad4e879bd245e0a7ae6ddb6855650c0b4c23bf286995593fe6f254339fe0ea6c8cb11c6dd1c351b35376f1035bca7bbc6e4b76bc078e9c2432aa12e325f3d77a6906a441330554fa906f78af6093984448d4a7fd5a131f))
(br 120
(pk 8 25 0x4b0706907c619c66110d9601448cc7fcffdd3ca3ca6b0a69caf12bdf1a37529390e1d21f1f477e6aae2c825ddc62e93dcdda3b909866b3fd363b9c908852cb530cf3e1343f3f568e5353db4289ed128d53e3439eff4b9e448bed573eb6b6f98651ffcbed3872dad18fffa4b29f73cd67a6a534a6dde506cb2c9acd4b23f9583373a9d4d870e0d71a08955914676ab35c58ffc9cf28340233b2a3be1d3b4c50f89c27be97de3008f2abc0d83034be068ce73fa5cf0be9679624bbcef12c754c87c38d0956563e9b47c11372c96b6a50a07e5995c5b8caf5f53bd120fb8d1c1a12e0874a74e458556ada866eb056d4fa9f5)
(pk 9 30 0x1d699166b8253872fa6e9f32a9d817d0d5ebe8d7824f19d58dba572977b079e5f5931103a0c7f530380f824735bf5160e845827fa3a6083df44372886e32bcdd062712bc130a0d1d77d0b618bd772cc87072db4e2562c7f03d30bd1c0d68c874309ff407ea13be3c6ad1f1fedd4a2bbbbec33749870e332395e72a0d0b53f3e2468c866544c8d12a36a429ba070e946cde833c4518907d3944cb9e47535de55aef4a418ce166fa4707c8ed1b6f547f92dcd48e8dcd0a9ea6c0760dbc0b7074a277066a5f41cdd26fa646ba3bef7156483e68b5adf0a929e93205bfe904c8ce8978889e8f74897293b730a9a3458bc96ef376acd78260976377e93d7779416774e523a378c8abbc6f560691d65ba7fa99ed3495ccfe657c9b5b9e85489d70356d2ed3ed7820778543ba7c5382e6bea6d7707cdf9e2af8e52b1ab7e373c9fdd068e4541fd742fd4308e2eda869e9ac0d4a60bb75c4ec34dd4c0db2729f0ce8df222a78ca78d5dd16b685961add95982d6788550dfabbb74bb113d71cb0983e46b59761d28e867394ca9e83a331141a522e1c276a373083e0e599d9ff56808e7bfc42ab42d4ea66a3375117ea37c7c262ac7cdc14d64f41))))))))))
(br 165
(br 180
(br 146
(br 126
(br 174
(pk 8 24 0x43d5e57a101bbff27b23ebb57d9bd29478430e532e4bc42c715e9486776df9f2a7178ee6a33c243c3cf78551be546613ec875f6f972a19cc7e70f71a3463dbd426f01807cc42d67c8b71e6525fb99ff9cf49cbc4bfa923a2753bde213bbbe63ebcaa6f35e8857c397ce76bcf7a95c3da17191525d57724b58d66e1e98e84b4fe573afde5dd241f6bdd9f787ea885af753f98e5754b8e367e1ff9aba3f6ed77596b8dad7bbe7ba6017f2d73e4fb5f6455dc1b5ebd8f6c51ee65a2556b019fc6b3d8b1b8f9016ecf5959ac8a5768b78858e1f8dfa86eea5f531bcc73467953234aba054c7e578fe4e033de61fee1c5d2a93098e57424cc9f89cfe37aa3538d85)
(br 194
(pk 9 32 0xaea34bc6ba1f550a9cc75f8847ef4bd36e34a47973dd95d8b248dbb722b56e538170f2c9150f3cb6f9be228a46381956c51eaa80f3236eded19b79736e7379458b507771eafce777a6736ddc5d12fcc47fa4b99b964545c46c4917973f2493a0577734d9fec866fea3e6ee72a65731dec92d6719b70ad0f3f28c5549165e17ca50b3f90bd117ef263f2152fcf6fb1a67e56ecc263a1e153fb59cfa9ab746abb7700c2b2ed64850f6dc7b2e7f5ff69f60545cf416f8f50cbb4a56cacfedd8ea872ed6e1fe4b448502a71e3123c86d62ba7f71b73374d9027fbdb87f627e62b1fdb78ab2e6f39bb9c555bf3d95ded9d211bed655df2286fd54e0adb14d9dbbb26dfdf62418df99ccf6ea17273597ce6dd9bb4334649752ec5ae2909fcfec7f89f9b5d367909c55ffb346e318bd1b72721915ecdb818cc81c6cd7bb924dd16b1)
(br 224
(pk 8 33 0x1e17a971737aa495bbfaefc6e4c4cb5c7bc16b20bb8d085ff9449e3473e4a92f9481d132d22149ef91a42af0d61772497bd293dd39c65fb42bba9cde0df726b3ba548f30f4c53ee95e427f0f9f83262e7eae1a9fd5d01bf28fcffb5395dba5e454d84cd73b25cfe9b26f76173795c26ca92e57a1c6fa6e7148e672de792290ced73c90fa363d1b9151b65536493177d7705dec9deec13476b9cc3a7f22c8ed61fab9680ea4f19c6e5f94af1628e7182ddf424f4bfd88f5218a3f8feb137a14a5caebc38cbd951fd08caeec9dc25249db7684909ff9fb2b99925ce4fa5790b47a8de3d596e80c8fcc669b1b9fdae8d83a4dd52bc193b8f)
(pk 9 32 0xbc6f6ecff7152e2d0aa1550177742cefc9189f3291932faa464fb44a79d31297901f3b93347a842721df5d21b8f325cc8b721522ea884ee31109c97da2e753872fd4ff6239e1e522bbf257bfe052b4b5fb767e53a5c2fab770dd06e6878bfbe5f9edcc6e3cc91098b454c5f12653ce15dd1a54c843cc6af61c87bbb260f2731bec9be2bce5a47e19d1e8481685c20f4ff77abca376fc7eae2ef29ac3623342dce3f5741f54ddf0b78caf0f9ce58548a16ca5d47b7e2298aee5fd51e8bcd4362ffb0bf17fc855daf291c8aefbaa1672bc6cca98be7d8b92ff0c6663b9c7a1f43e6b24b2e338eba2ee9c794748cc43092cdf84365773585bcc3e8f7908d7095907dea38b35e695f9bd5d19b8a5daca52bb91554e18f1af5c689ed09ebb45f49332f4d39a3c6a637f38857772eabf2ef6e82c0599a5c1924f22f35962457a40b736bbf90696e345951bf295d3f17ff23117ce5d586e745c9375fc7a2a3d5f633f672e3425f947ed26de766ed331c0ba5a99cbcade3de7c9fb58f2abc691f2990fa4d880df3f2bcf84f2df9ef5727))))
(br 175
(pk 8 25 0x2c859ddf3cb3da150b391f9fdbf4b31a5e6b0879785013863135bf84cc3457d897d9fd871273d1739cc1b776153535ff40f3fd92ca293b1edcdbc950f0c51f8defed107c1e450bea9b837db9ec5636ede7f31376150adc2b39b7bf4639906a6db27b9704e4139b3ce0c515aef91bb5a10dccca1638ab65a225fd03d9935b6f992bd0f77c6d359cfff9084aff5555f01613450545c975595b9b89caf9bd67933762b1959b86f556237bff5917f32d886fcf832cfd8f51627f03d0f24cb9576eb3ac57525e0d3b02be52c3e277269d8b5ac3ed64e4dfdb79cf326dc561bec856837b077257bfb1a71cc2d3)
(br 105
(br 203
(pk 8 26 0xdede154e96878fdaf57c262c50937bb4786f6701fb713928dda9d64f3f3240264cb82baa43de9f296dd44a347e422d5f61def84c73e5c9e5c99befced2af14947e58ac856fe0b1ed7f2b98e7abf150dfcc3f03148973738bceee07df5ddc6a1740cb977dd9e47bd66fc66571bf992e0f2fdda4a99c29209950f855992fec818d4861f2bb335f7b02afd0b39575c5212198e7913854f9e611f770ddaa0c4e28d095c6d31d86037a7f55fd)
(pk 9 33 0xdeeee60376b4586eb05dbbfd350f90e0a7a6f330b32e0792b767af63c3a26f25f37d29344256dfcc7baaed4276a9987fb5d06fcda2ed553d01a9b1ce4dac973781ed5bacedb856aae4cc30323d2e19d310ec8e40c63fe8d2233d6ed092e0f61bd82b2d337fb4aafe21b5aef7e66477398fb7c272d74e1e42b76579ef6beeef94203532148dab3a0c3f94bbe6b1ac29a73e54f246b7f44884fb6e81494de97726031b4aea93d59d1a8109b747735e880261d0999f23bdda05859270c0a834240b168dab38cc3bd86274d8fb4a5a2dd42c06a73deb2efbb6ba63a9c3c7ebe58643bdb9851bfaced94814a3356e9ac7f1abdafd91d9be3fee5c0f1e8f5a87694b4557f55f418da57d07cce6d6077ac3fc3d06369adf940468c3d1443d63bb162519cc563fb9bf4d52f642d3504a1015cb0c5a8f00ac521218da7f03cf52e229fdae9c03d99a72bef6730337bb55d1f1cd36d4fe1f6de07999faefd361))
(br 98
(pk 9 28 0x124aa3d0f5acbbc92dfaeee673968172f6f6dc42639b86f59bf732aa5e48df5d0bd996dcffb214d8f8b4e3370129417730b5e5e91a55bf6dd26277ce7ab29b5dc6e49aa58bbe421f16812d42f02555244ebf2fc6281e7fb253314e4ac520a5c8a87928dcfecb15902c3e71b5e1f2f3d03870f799ab703a709da123e523ea5214a5cdedb8ff8d4e39e896dd2e1531cfb391fdf9e8bf4ec7c1ee6f49269be27876b478f28b7fe87a37d54c273c67bc3ed5ed663887b48fd78d687bf689ce2a9b11ed64e38cdd288b24ca47759350fdfca6cde2f39a7052719c8164e957afcbfd7c9590de3cb10322e98de5d9ade82d2f68854f5276e73358f0b1c7e2f07f5886bb99935a2cf5af92058f26bbf1e8a8bf7bba5fa9ac9fe2d149cdbcbf6a75a507f24dce66b030dc4b258e719ac793b3323248478f9fb75ac63dfb98bc2a3321fb5aaa6c6635dd0bc97c202e057eb215126946aff3d031a82e5f2e270f7ac1fd43aefdad0f1796245d900f9a243307aee3757)
(br 84
(br 196
(pk 8 30 0x8149bbcb4a5ce1ffbb90d520afd9d5fec89e29ff2efd205a8d562d6e350a56055a9692593001819745204d27f61ac93c9bbf4ae3b25dca814acded89c99a84587cb88d1caa8d8932e6efddb9958157ad6c8033d9249e7229cf67249b81e2d598b0ab17020153b6e6a0795649380b02af88dfab214a52413c95c8a6546c3b03c6f1e57487ddcb15516b9c3b3fdfa2359dd89316ef816fb13fb68a9bf45aa76dcf67f8548aea031fdac9b8f8aeb51e5aa2d1ac9152c2c71ed7da27b1b89c273d2383cafd311c2f3)
(pk 8 31 0x1ac0afb4c50a5fa4146c2a0595d651ee4c5a791bca4e7433983c1adf8313912f64a4c4ddb32316f21e84bd00cb259dd87cd5fa3703c4e412cf2673638779e7e4ae95c1652408dd4f0f00f323981f39d4547fc2a034698ee749317f6408ae34cb1a41edd209e44e87bfb7187fd573948f6aade01b930f8b51e15b9c6eeb991eba8a8c4ee5f8f64cb884d4d2417263143c2a273d82779b23ffbb55398181e41df8f32e548ff68ed53c3d7e01f1a243e6f328c442d2e48d0866d46a36e4c0f13852b3acaa87e3c93bb0ab56e1de39f6aab8a73dd9cd746ea1d2cdcb141b8a15db80ef7b0ffd755f8deabc7770f5f26d1e486a8dcde14bb5c601f3ac9541f03718ddce0789cf799c62a318b))
(pk 7 25 0x8f20a4a53cacebbd95abae647399ea4d773776c43b3fc42bbd3bd6722aba79577075ce04c225162b2824e3d9d80438deeecf2e709c95f789605c99e5cc8a2593fa14b52c854316b161fd2904dc31358b17aae9144377126144bb730977378d965d60f))))))
(br 143
(br 126
(pk 8 32 0x408fcd2e542a99c3bd5d6ea9c84770f954ddf085272bed7e2d66f8bc172db952ecde370bdaaab740b4dc286fc73394e5be129df9d74f5a16cbd7fda55252aaf23273065e64814b61fd715d964ba6572a85dd836cceeb7c86ff0a9d7e810fb8f6e1bab57e271182b7609f5f503bd5790540b0d7d8fb1b4e4cbc07ea05b5c2f1d554057ed1681376ff02dae1fe18513edfb952390ebf1f02bbb2eb46f09be10f9a9768d6b95e3cc7a9d7ecdf6dd529645217235759271e646dc29095fdb2e73038289cde172ec5a1bbca4b3281390cb951c7ce986fdadbbac186e4b02f51d91686e5e272b8cd0605dd92c156c3f61bb761f3521e653bf08ab66f1390d1b6ecae470f9aeb957e17b)
(pk 8 39 0xad3d9c2d7a16ed396da2484bc1f4ff3ca7bc0e7fc0f23c34af02509759afba6124ab42dcaf13243425ba149ec7f0e6e1fd32b9ae6f02e6f2dcc377b107adfa8b1bc61ad915367b37c0bee975902274dcf10d26141522e16ca5c84ff1f08b9b876472b92c7c666ffbc1abd0edb73fc8642c1454de9b759d7c6079bb8a21bd81526ed2d05e9c974940bbe1f03bac26499bfa8e6277e0292cf313a6370ddbc518b43ebb0757fa184cea3e71ba9e9cb56d9bd4cdceabb6bb37cf68d1911e926f130c88b37bf433c64149eb596e8ccff4b6b9ec8b498ddd48c56b9816cd317eec961f71a04dedd8b74cf61983))
(br 152
(br 118
(pk 8 31 0x40fd899246302d171209bc6fdd82765f0817aa9cebe5438a74acb952b7a857f84346d166b6bb8856fe55d6e6b8dc3a388e2fe38a280dd4bc2dc09b8bf2b5b984a8cc737bfe174d7c53430bdfeeb526a6ba123e050681ccaafaa406ea7facb75bbe78f4099ac953ab78c0f9babe4177d7ed61ac9dd3794eddd700c760fb8ec82a2b1ff54024dd7e6a7aaab26f73cfe656e988ad710565e40989bc833a4922fe04f1713fe4767638c6cbf417de04abea7593782bd73f86c3b950e9326f85add4e7fad8c399507405d741753f8bcd468f124266b1b850297499504f95714ece577643abc13e7bef3ab768e236e3ba11b0ae26aff90f5f549ca8f9f95209abf0eb223855b0fb83)
(br 234
(pk 6 25 0xdfd5aaccb7323da4dc620d4953afd0920862b2e6a75f9ef870189c8eeb07d0e5b53afcfe033fc563be3e012bc4e03af833ba56c185e15bb)
(br 111
(pk 8 31 0x359acd189abedd3954fda6c68d36190afbdce337e8124dc79c63e75c6d4ce325df556b94dbc99daf641ff847f95f1f1f8ad15717ebf9ca90e27cc927f1fd5462a63e9b6bb9ac9e9bda9cc260ab63f82a481dce2f38f5064e2359fce2aa8493c60cf7c43452cad8feef9bd25ab99f08c79490cde331786414f85fdcd27a832e7a72c0bbd3fd36f856555df3fb5c175b83)
(pk 9 33 0xa6f4cdf7393a0cbf1714dfd4e32aaad2dbabe12585d5bdf03e2b665367f98e3fef9ea9d7e7f899424c270ba9dfa9351ffba69496dc1ae20feec7a86aa1e51fac23f597f30281663a49c733aa59be620b555e5ae5b77c0bbd59cbb30a6cde1847c7e175b1c75ca7da75638dfbb07eaf31dfea3229b5dd6f30f16f6e0fd687bd6057f94e5a18b662af084b88ccca3f3fe0d56bab0de85cd2f8562915ae6f59ddf204f306310f8989b569d6f5c40f85c9d0c9643faea9d6c2153794c64efad83e5e53b38c62c3ad9315abe1c415c9eb3796dcead1316c282e7e38d96ea59fe558359c630e0eb4375e673ddcce174596d0f7c2a76ddcee8d06d74b0a8c5240cbf18baa367f168651e0d3fc4e6f3d6ec3ff58ad5f41a5b7479a6f1029c4d24381bc665448cc14d2175f89b44fe2bcfc62f85ba96d6fd))))
(br 158
(br 132
(pk 6 13 0x2480cea6e32b22f8bf57233587c8b275301a68c7d54d6373c88d6c3f05970bc46ea43bb)
(br 139
(pk 8 30 0x219cda89d060545c7e1f15bf52e734a1f97d1a5e0bc7f2d3b3d30a1c4e409f8bd29e81ee2aa9e5990b917f4fd470acff0dc15d99711e6e14159464788c4e6a079fe3b06e94be4087dacf92497e0d09026a3302b963e6b051bad8bb0342e4315c2d4cca96a6074915a6c4e579e8b62ee6730791dba413fcae208510d28b64a2dcbb507e2edd5d92d64b45b4bfd0fec5e0cd72335df86a0ac7d6d1e4117cf4869207b752e6b44d39ae8135c6911f3cf4866dcf0b8b24d7b22bb080b0135fbaffdad8df83efec14b10fba71aa081894861719)
(pk 8 28 0x31c655a6642b1b4e65fc0a3c2be29664854c720fbedd9cd29ccbe408cd329cb82b7482058567f6834b806990d24fea72175256ddbb178b5ae197a25c2a9b59d759dbb58a87b8dd432062fe9a1edd03dc516ba9e96c7e234ce43f09fa21e5d08778858e858fff2790adc57185f49458fb4d81e5b212bcc77ca5c8b0f1fdc886eaf85fa19357a753db235ff6980c5b16c0f986bada285f64ea2d7f0558e0dab66aebcc2f757a07d69b8c8561bd69c7b70bfcf10abc8e0a8b1381e7add95c1fa7418330207efe836ed2e5f4abf1fc15d3eb9affa0c85e492c2bb24b2ecaf7eba9e44537595b01e6a464b81b9d5065ae0fc5fea0a6e0789cd70c89d5e5b24c392fbb2395c4603736b)))
(br 122
(pk 7 34 0x6e81f4907ef9aab0c2fa1016e5ecfe8b4a5c55a6f43d1b2ba4b6d1207056edcab9ef62f84c32db8e55a4159dcf4a07be107ecb5d993f8add4c23dbaac984fe412555973cbf44faef9b94fc62353)
(br 173
(br 139
(pk 8 29 0x1367a6ae7bad54e4e589c660a6f252046d27eb211fa1bd0a47b62a3a597f69b0ec0ade8d87c8a1653e8f94bc865dbec5b60612e05eedc6f2bc78165d7e424843fbbd7e8f2382b6c3f6bdc9b72dba6bce497ffdabc87acb3245378565d87cd49e49339339bd9922a3d0d500cddbd2c969caffe10fc574b558780c932ed5b9bf0dc4198fc618790b889775ffb73c82d637528bc920b5dec330b6c817a3daa320b83c973e1716da24d5364113928b5c99adbb39ac4be1760545715670ad1e2f4aaa7ae6499a9a42e43a123e43b78b15702cb5b)
(pk 9 27 0x66415d52a9fcabae2b5fdca24844c90d6798f871abbb03cab1602f1bd0e3ccda267267f9711f67fd857240571ea3e4bdd40ce32b5c40f099e80c6d458b4e5c51f7629b71e9b567458c832f90fbad44bc7ac389c7f29481d5a7fd77a24aee7b981eea019af8d7c9124bc66be1e4ce36bd1ffad3feb17dac091cd5a2b336e85d9142614ac886ab5c5568cbc3f66a0587fd4b25f71234562a85657c68fb1f2bec531516c3ad057c573c726cacfec875565ae93670e202dcf6add314e42942cbcfee040bd5452bc0909ba96c0e5c6b07ed64205ba9cb88123fee8852e2b1c4cd5bf083fe61f6e85287b0c8a27248ca3d2e6f23776db8da018acfe029ef3255b04c96b4255b3d3fb765a38ce62de546604b747da56b10fdb8b5d4be930b3c98be6eeb8ee425b77e5de903c4e059e2f84f2812bbdcc5799cb))
(br 174
(pk 8 31 0x2abe497cfb130ab5c457fc27fd4c87c060af5e63834f494c8c74fa27328c20b43c2a243e02c1f44995855e7e1bdc4ad370fd280c8433c6bf07e6fce04f534a995c0b0907f8496e9c38a6fc395e3b8355271448fd779ab8c8c3f38bd25331a0580a2b45a99653fe1bc3df08127bd7fd4af0adcc3f6b45899f081b6dda1ff39cbe43f532fd1f61dedb397c8bc3fc65df52070fc3446a62d6b9a5092ba1c99)
(pk 9 36 0x87137e9fc3e930dd968903b0da2478fc84826a332f925266ed6e17ca305f49ace07be1158b10301f8f733712ab529efad8d790a4d7e57918762b5ce85aa40e890188c7e64cdc5cdd250388c8e27710fd841bbbe0773b993eab57e497bc466fdd3c43e1bbd0dc560796cdd711ef01b09cf0f9e96de457afdcff844fa924f86592632a7d35806b885f74933f0acb61f12dcfdd10f64c50f77c5f2d8dc120dc4cdea90ac422f712da520487cd2872641725b88565b6b8c50ef21fa596cd2310ac3b43b5dfe5cb21f12c90bbbe6b737e9fd52546d78484b099140dffa5d165b7c27f18ab61e9843de9c4de63a5b329b2092ace9f4865b0776c42e94864f795a191591437a4f44dc92fefb1036b8b931bcdc3764c82650fcbe17d5e5dcb9ef0db1a1968d51c4265b0c9fcbb6b01ca64fc0dfbd4d2a63debfe635f7c281721d5a6b2c5fa7f498241d3fedd9a856bbc4ad78c814dc499f8f5c42d9ace2313d6d9cbe45e8734857921eaf3a91aa497960ca582a1c5ef93968f7c5b8b3a84c7c13a7c66b9aca6b6ae1bc26b65a7b))))))))
(br 126
(br 164
(br 174
(pk 8 31 0x29b5e0b0ea205bec0aaf39b1cd2192fa5fc3bd8f7297c2719dc3ecddb717aa9acb12efb602f4586eaa921069c7ce77cbe5fa35df7573ab94caed7eccaa0a0d1dce721a9439655caf15dcbbe2bd38f20b5dc0b4cf490f50296205dbe3878d79455216b1caf7e4543d646d538be17fa8e2f3420528d50176f8c71b524b790c3e1dbc8ac43cd3c6a60cea22e973c13ea2bd0e73a60fc79444bd50c3497993174a9b66e375e77465715c762195dc6ccbff4b96d1e1334853f)
(br 198
(pk 8 20 0x12eb217edbe14195ddf305af5747eef9bbb70b25f930afdf7221070bc1621bbb8d7e2482cb9c8161490577c30ae1fb9d0f0cdf506e333f6e4ddfea0ffab6cd2848d25f7a414e10ce875787dfc5adb85a2e16c56c8c9bd73491cad26b1aeb9b67885ad99b319eef496f35e976d8676b7254e51d2f48f4ae82009fe141f3fe0c491f349870e8581db6f4914de94dcd725016ae61b910839260c1472572be6707dcfb320dbce615c2cc3bf7b)
(br 210
(pk 8 32 0x5b573d0c8e40cbf8587f65f08dadb9e11dc51a717cefed87f291fd4fba3ed0f618a225775ac059e54e0e1ac1cbbc10aea27a5e491287dacc44ce7f39dfa89ae0e579eb0ea813e653793c4ff6bbcf7a0c87ee8bcaf37b6eaa6b53f1813a6593c96efd826f1b5b755358bdb6a7d78b60fd525bb98684a629c9e31156d6484a77e5387aeeaa2f6dcd60d53b6c29245351bb8fd650f03857dd7c287979fc0337e0908170cd668f19b97e72bb8b5df01c3fd9d38a707db30d08bcdb61a99866e1b9ebfc3b0a25332d65f36c6e056b6f1dfa62fb0db7060fad9ba57afb5346aa80b7ac3537cb63f577b)
(pk 9 33 0xff863497cf27b1fe985ce30bf4e6724c191e1db0cf2b3cf1c2b6424b6ff84c2fe9b493397ce161b7850e30ac3099e9a63916ee540baf2be3a1da0cd76dd4274b48765b2c5e917c2ecc4257702c29cfcf21116fc69836cdaf3509badf43e366511dc18a5e7fc1b8be1fb359e816d2d7dd68bab794c3e86eb7a89cbaafd7d308b904d9a1925ec6f6a1ebfe7e5f63f532898e37df85bb6dce3eae11d351a1e21d96b73267fc2c259b1009aa0cae95b84c1c6bcf0895ef43da5670ac962790a3f2bc2e5b4adc2dcd4261f37c08c98348dbd1b551219fd5c5d21317cc75dfba34f38aee54ec30c2e41d9f8bea728ecc6fbf05edfcf2bc8e836dbbe84a052e42f4b5e4a33825cbe1612db66c52b75925dc2e31c31e6ce16831a55ebf6196cd4266f1f83fc303a9dff5f42ddd43387dcf0d))))
(br 152
(br 172
(pk 7 23 0x422f43e4a6c2b99c89d7700377070260f8203d3b8ddf062270b3779523a990eaf07484e0c530a055161b9e85eec41c39e2b28da9cb1b39684a1ca2419cf338e90486973de2f308f90e0bc35a57bb73cc2b2013ca8495e218511c560bf9c4c87d488ec241cd98ecddd3034ff613e3eb)
(br 220
(pk 0 0 0x0)
(br 174
(pk 9 25 0x87f938df95a5681a93e79c63aa37507c933a69847d9bd18e17eed76aabed5e664a36ccf9d2b029cd8a2da770f37672f458bf2951a36d2b1f677408a34e5887fca546811a74ac9907c0bb36108ed9cb14dcfb32be75add4e617519cddbde23f76870d3661a6761fd2216cc5ebe8d3c60de54874e8351e4731d026a0240898265f47e5c2fe74b7ce0f8073a8d2f252d60593aa20ed1c412d9ae1e49a6bbb66ef929a710aff0c1d28dcb0510f87534bf4839dfc8ebf1ae5b4bef5348a56a70e91f057a79fb3e4784aa85b3e753aee4edf88e14bf1312e1c14870c84d38e97d1055ea93d214b05ea5fbab0d4d7711c7d2ce74b5b147416a83fcf77af38c7a4a61e511ad09c89c3b4264acaab9926ee149e98f3faa449e36cca2420d13a3daf96350f8ac6cd523fd181fe3bf2a338e991d0107)
(pk 8 24 0x25bc1909130b7212ccd48c4b377a6e79ac133d2666b41aa4dc175f47ca953c302887d32e23b7e8318c38d74eccab4323e546313973be4dde183e86254677a43f30cbef76314779f3a73976f483ea26673c47517cb952a34755a173942dce19c6eeaa36a79d326d277d3b0ee31028729d0dc54d89e749530c67568693a09da70dce1f46a64c6a735b1f56a0cdc8d89c37692aeed02d9944283ca99373d7335f55383859270c9e96cd4cc271f1518b8a8efb24eba9be28f2a5f63319ce2eee9cb))))
(br 166
(pk 9 31 0x4b1032d06f6ffdf287d98f77d39d5d7e3672cde54ddea644a4cb5ebfe785f8497e6adb1bbbf4b33c3718f2d79a61620d2cbb5ff30a698f66f350690c1d6db09779fe134b1bc3a3325425066e06a59e520d845cbec2a93cb0ed9b12bca70635abecca96112f19d61428b7aa306a3fbd4484ffeec3bb847925b77d67e5524cef6091577962db9aacaa43fd3790196dccffba37c26b3302afb8630a58de1536a91bd1deb3ac4c0acaa760517067355b419bf504cdc1df5a7619c1a28dbc79014a43937ecda9ecf2264abef750753b0ecd5caaec8205170578a0aa19622726775924916df82a8e451b36f1bb8f9916138487b537c2921d2dead75208dc2f0622dcc2bef350a8b5da4b7bb22994f8a3f2c484667393163c8cbb4f6eb027355718fd82435fb6f6e751b817acd2940a966a8372a5746b9aff5c796cc5a6adba6c0a05029bb263cdf8a9e245409291c47849af06b777)
(br 172
(pk 9 31 0x4b0ee19d479a1ef848a3da7d24c590ec2849cccc73963e20d47e52e4b07259cd443e1da121330be4fb034823efff2590f1deabff4207dba0aaf1a4b916a27b7fe8d35908ccbe03b7484d79d9ea2d2e6b8590e978621fe13c2339d81c86412bc4e7af91440e5a837b7fe2897c771acf4dd038c4af51a908d93852f27ba63de181699b670ea92b92ddffa99b9b347066aec22a79e5466e86bff3fe30c395e5907f481b2e53ef80f4e439cf52548ce3dbe1bbcc2ffc47d2c5295e8d61a10dcae614195e5e5f68309dcfdd9e2793768e8d93b37534ba1c83238f9b343a997c83cbc129c57f7c6684a5d0b73896984ca754c192c1cc21385e37591649e6136dce483d75926797378a23e6dcdd0939fd64b2f39f86858a2d99ce2e984f5243d16370987dbadb81cde85a1374ccaa37833d7b3768df4c7d897b3ad72a1bedd2fc64a71a5a98bda9bb30defe106e0efbcdd967b07e0dae3de1967762f04f2d5d2f8377)
(br 174
(br 146
(pk 9 33 0x3e5d4ddbd052ef097150e7c8f8737f99733782a1dffa35ae7a578dcf67251428785f2c4b7b05886c243d7ed6efaee7309aa9cede273debaf36fba899424c730b768d7fea65ae059d745dabbbde0f5a8d99d7b0f4acddab8bf33f6eabe877aef30a6c0b2bdd18bea40313b9cde13f7dd5374c4103f4c82eef8cef833f51faee8790b8fd21cb8df7bd28b987d99756bcf795ebf2355d366f1f74e0d50c2aaa796f2399325ba4ba347a361309c64f9d9b12b81645d31af9a9919ce735e4f0904cfef4aab9aca4edcbf4b54b8d4e3e0a9af5c9336746063266bc4dcde8dcf925ab82b9e3a5fbe4a205e661179622f92d081de373eef660dc29ceab5c34755fce764ab773e6c52a87c7e57eece303213af2ef7e6ec73dddddecbbce3e672878be576bd7ed61d8f301afcd687b1c379d815cc4ef417df9ed771bb9b662637b99ce2cf5772ce18f77e1fa3c145f2c5cdbb22d525b588ae7c605219ef548e76b6ba1e37d79cfdda6caf7f42618f6e5b30177e1df8c6f96d7814fba769)
(pk 9 27 0x2786e40761719c614a221961ae355e4b6f01fff0fdc65102dcd2eb44b073ec0ad290721c16bbcaf050878d7787ddf4a45e05ab4f6dd8990ce7e51f90fd0ee6ae3f1796e595df08f60b256faf43c362ef85edeffce71a0ffc984e696010a21c2898777849684d790fcc97bb0735e438480b1ec1b5a5719cad184fd476653211faef7195c14550a5735e3b11a7e576135ea21fb5a9b8f760f9b9bb6f1bc2619c3fffaa42543caf6f4adfd21bb16f9cb0ca49f9ce99cfe72ae3e87ef4ad0f978043ef7a7e9dab8ae3b0fcdc3d9649516f07c7e84fcbc615c9ea4359e88fcd548a15dd805b72ede94da365b1b850671f9444f67d5e5ce8d77cae49a94244cb6e2f14f5e2b0ef7c20d43b4acd6f934b8a7cbdbb40e7242e3bf02ab4f27b6dc3e975522da8ae19fa9d414bc841bf5879174e02d694c7db7212a3769cbaa5f8ca7718395a97185a8676dc0e58c0887cb9bf5c130ce47478bdd4fc0aaa6f35531fbaa50371fe3539282c240f939bcaea75fbb4f64bcc6cefd1e2f07f8cd7f51f9bd091a5c694e7ae73cabd502b2e69b37985b329ab88316177777))
(br 161
(pk 8 24 0x4eafa3d87c9cab7e6541d275ef15fba31d850e5f6f43ddfa592db327377ba6ce99bb794d983a6cefd87e40ff3dba0df2190499096dda1c9fe74ac2739e998e2f9ea160989cd9d3178be858827a2fcec5aaad720f3d1d4d80e742f87d2abfb496213f7c2746e58d7734d9043ed22f962ffd5776661efcafd86e707299067fe3eaabf16dec9c3368cca8af1484e0b20b9e3c9acf7ce90c0f52061e76cc6773f6ef8af4b79d8660e23ae7d73c81630978f2d7f203ec7437c4edbc3e7f7931c9d4fa327caf39622f9ebff1bcd6cad3a47d41993736ec2ddf02caf0ce989d9bf9ee553a0df074fe8343b755658efb08ccfe058bea5a4e741371cf26f9c9d0ea91bb84e70bc0fba6b77d4d2df7a3d4e3096cd6e540e2f3cb7e3dee1357517)
(br 146
(pk 8 27 0x6cc2b9a3619c3f6a13132d2b2aa6f767fd64c71320adbcee90ae78265be7785fdd46c6f9db952fc672367e3789b4802c8214fed7308bcc9aee589e20172a3f690983a8d9ab2a02666639ea9da43599b7867f0b74333f3677792dd366a1d237a19397ee6dd3cabbcb0de46c751be15cebf20854a6fd91bc3eaef3463f3ca130676129bf365f81861a77a6a2a3374b1729c3580ca34e3f5f79e6131d4cbf794f78cc7c1b43f7fc33ea560efff1e9adcdfd7e15f0b66617080b116fd77730ef46aef1f8674addcf6ccc26a1f4eea43fd546665426e79f9e83a6b3de6f1ea3cf7a0cc76ec2e7fe761993f5)
(pk 8 26 0x3e965f63f47eeca28b3d6186d8d00e69e67f3d6959e2c36ba2d1b0e0ff1f7fc3396cd6264f7a8c2f26f03ed2265a2c33fef93c9441f96be98e7bd0bef83e1fbd9e9e4c75f586e7bf25b879e9569574aef6ec1f47b723ddfa164ee5b4ada23de19e51a5ef039e9e5ce63999b319d490e178fca272f67f5fa2cdeefaa4e1198d2d98fcf29c81cf2a98d0ff45ce63ee9ccdd99d305db338419f46a65cf2bce143c3a58403e619c743f410cc1cdcdd8ccc73d5f5b31fafc7fd861321bd9c2795354852ab9b9539350aafcd9a36994e35e6f6db8deb63dd96b92c97b33674c7c28df97f4d8e376a3d4ea4b43bfcde6f77))))))))
(br 90
(br 174
(br 146
(pk 8 30 0x5320d62643f25114cf1f395d6512e6058628d23b3f21f5e6197a580665bf1095406e33e4fc4c7c89c49a294d7939ff626159624335593b1138bc94fe87a2cbf03a754826ae0980ccb870921daf44a6cb158b5d00b3fcd88d7a1c4d8417ebd9b16f10ed7a123f44899c9e1aee5895d2dfac706f96d992cbda41be4142410b4cbb15d19955d308e55d28117d4b44967e10e1c487bbf35c697e01ac55f5c1a5fc7f125f00cc22fabad15395dcee34ed51894892feec7f1ec0e982637d317f5)
(pk 9 29 0x29c4d0e04e1c6b3fa7179bd528781a7fdc9e47db6d5efd56bb78c87d7112af7eafb5dee6b263ab857ab78d4471f36b8fb216bc5a0e21e70af6ec1b8c87627d99f812b3d41959026580ca1c84fcf1bb4c76bce485fa0772af840f73cae6eeb77212376aa8d98fb3965f06454689ea5703b6cd24263b5e0306efa0997d96615dc1bbf065774c522a3643898b12d76be168ac832d5cc3edfc2f18a3f84f951386e0f4b9d58e34fe92d6d096eeba09806130555dbb7c81bfd10e1b3ec04c78094a3dce94bbf2c45f1f9128d33352bbdbb5fb9c7ed795d2d2b701f50ff8cea6f5fa1dae8b3f9a52d6c6396eba5921cdeee12a0ace369627909b8a8b574de5b0da25e731d16b3a5a1d77714e3512b7cdcf6d719a62b56d2c0e42ea7f0a8dc320cbcac92807ae2f8a7e64ad2b5f8fb16b44845f1b98edb920675f7d1ec1e068ae722f538181e3ec84e7a22df53cac9a2fe152fcb43f7196cb13d8c8a7d4be1b0fede052fe323f83d642a7376add747f752dcb819ea4aa7dd8bf133fa9c32d16d908267e0daa44e2c75ca70736d5caeeec5faa2b))
(br 158
(br 186
(br 117
(pk 6 14 0x2a8de76e36b49538ee60d32c4d7a9ce8d6cc9686f5a548bf65da15f054c0cc13047da1e6ecc914d6a74eca70319)
(br 225
(pk 6 17 0xff97a9bbef93295c573316ff44303994fc63e958ffa9a9c64c11685e3f71f2a77f9ead4ecc165027665ff68f29c8fc093beca5f0bee62d9785fd99a57d5c63353bb4fb0b66f5d3aa1)
(pk 9 34 0x3afca6befa9c8fcb66538463f69dff9178a8d82c31f8bcbe5f998a8dbb016aed344df9f3df29a3ea1631f4ad1be57544c3f843593c3cb25e35a1794f84ee35efc85c82fada721e47d77cc742d7d1794ccc84fc55e185c7975f3a55bbe0fa77d8ead114bd4e3f2f94d8231cbf3b3beae211579ad865653a2ff690620de51fa99384af56e3fba438463ab8bec3ab8f304314c1256723058e5f0befe31fb45763ce3ae9191fef29af0bfbb1735f3a77cae33be9f952dc7eca7c81f4ab63d748fd4c4eaeb5e31d51954fe0132b76fd17d3afba4069de32b3668c9b177941d56a38075faa8d7d5de9db4ad7da0cae4a9949c574f35b018ddbb47eccef98ed2b215fbe46601256ee1618bc7f52288fc2e7287995af7c8be1f8bf4e42a9070ff2b732cb8c9a56e35c3a676cc66859c2e619f6a9d5a09693e43254675d7ab4c71fe2428f99cf5c84ea7f5b35f7e2bba818c715872334e0be39034b8dda4ca5e2b8a8cbf64ed2bb32973f8dd65b375178be074b70bd4e690cbacadceaae90a5cc773dd885da02efdbb3fa9daf759d0bc6b9730c0b2881fe40597cddbe44cb28aef613a5d519bb2a39d8a207d99bb7caa75e077c346f9519957e85877978fb6edf087d97ca2a73318e275a3f9e783cf)))
(br 192
(pk 9 29 0x7b0cb8dcc4efd4585c84d6aa5d8bc30d0d5a6b95bb9f5356ece6973fb2c48aeaf91781806b65385806eaae00cff3fdbf4d6aa866391d5ae6970689c2e2f352daa31ed86eae313d935e9c36a34c73c2b2e6422f5f94f0d29c65ae78f63dbc96c94f09cdfd0f178793719618b17528d501c34b5be150a47fd713bab59cc21d337255535a1e9706aa31dc77d2a5cf24fa6909e1c933e50944d7dfb99ef9e2fe1c7f0b077a1e9c3f0f2d649aab9fca994cb117b32218c57b07f293466b1745ab8aa864a0300c16971abd9ef208959443870242e277fe095a28b99ca9d5a60d369491685cc11915d4dedd60ce67f86ed76ec0613f32888df947b5d522e73fdaa3079bd806e57e736b9fd0603a63fd4c54274a2513b598247d794cd7d4739b251396ce82fe32da0dcf21ed)
(pk 8 24 0x2f84bbbc16b90bf4b6030be639981f04c1d986457d77e8dc28e0a52dfc8ae3fe933f71835573f2502d6507d0b719b517e75fe77d3b19b8d994ec18945f305274c65366077e9046ff2e3533fc5754695bb5c7e860874c06373285efa0119be506e7d4999218685f3a8bf521b01c07395fbb6a4c1dd9ec935353a775e1acc1e6a71951a062f1989301254a22d8ad2b7056f09855d86372171b5ea94ec39ae3ff832ead)))
(br 178
(br 172
(pk 6 17 0x19ed4c6e3177db35f454e09321322b17e0a1cf125b91ce169583e9ca244caee5154cb7e9821b)
(br 161
(br 71
(pk 8 26 0x1129b3691354dd060786ddd8ab55f9032ce6fa1ed73f9131661edc0e0d88b59d5ef958acdf5df662ac4a2d2daeb3aef4e11386ff148ff8588b2aceb66273fecbb47fc96cfed746c6ecdf0a8c49f5e41b3e7abd64fe9f7a916151dd990a57dbe103d062f96dd4268b7d6701955d4dd0e49b37c62c729cab0d4da0368db709a77f2552f9dfea272df33bee659cabcdf549fd9fdf0ad6fa2d77d9a1e0dbad315674321b732316194eeffc8636743be155926a643eeecdf8d)
(br 175
(pk 7 19 0xc30d2aa5f7d8d6c718fcc2e6e079fce7f621be3e8f7bb24cb60ab765b3f914f79936ec7332d687c48f6c36ba2552370a40b43c1c55f91b436bfe1611b14b1c149ac0faab2272aa7ed314b6e67f6bbec79c8d39e07374481e4996cfee60ccecd63363eaa7a97d735931c6273aa6b8b3be61b485c4e4b0e86da930bec496e716fa1c614321dcda8fed26398ef8b21f1a24e241b6f)
(pk 9 27 0xd9aee8da7426452ecdd644e07a0cfefb1067ab37c9305e6e627b13af7cc7361751b81824eaf9d7d5f60da9cfe14ba95ed61ac4361189ec4fce0580f326dcd78673c930fd2cff4dd584c4e35ad92df98a07a2c62835f8160c979b7031e79aeec70f2852be855cdac793113aeeb2bef7601ff27ca2c8fb124a69a0d314a7f08dfbb1127e968dea8590e8946fa99ef9c0e44d391ae7bf1a8bd4e075de4fa8d61b9cc72269a37d7ef844cc2477d86a47fa5ba8c2d5366fab2125b35a2d263ca1bac9a8f3aee63cc5806ffb8955afc3feddfccb226a407cec07d325b9c991bb0303d94aaeae6c7194e796de7344aa4d713abcdee139a4e743f0d8b82d6b2ec26498d712a6bb97e346d7cc0343afcb66b03a9c5a14bd810fb363df6616ece1653671a0c5bf4241be71bb44b281cd4373f2d9ac7618e325b019edcc5b310ecbce8dbb3660e5dbbea6407615f8e79fb501e033281dffb464761c690dd76ab4ecd80e4c8ff2fe468df221e59fb9e0730c6f95)))
(pk 8 25 0x6927745da7b727122f35ac86e9deabe837ea2b424be3665f638739dea660ddbd6c0bcb8729cb77e4eeb81ba8f51913ae70ed0f7c2b249857d54e0644898d71265f03c8a6f0ad16133596c3261dfa1e0743d3fc8bbc0db715606f66b2acffe6434ec498ac43ea01b2aa50e1e5d9afb2c9ddf8732f23afddf6cc4e079768f219acb7d58e2acd468d90c0f0cbfcdc24cffa775331ad3b00ccb628ddd44cfc5dfdf4e81e8324dbb252498196c578ac03d592a433fb0a51eead74b3fc0f4ea0cf9dda2e9c374e9fda0dbb53a1ce512de2d1dfeaff9915e638d4dcd2bf53ac84d0ee70d81b2fd14c4172184dae8b7337b957ebe41b5fddc1bb29621bc48fffaf37eac8fd0902b3718a75cd2d647e6663eb9eecd28b06c0dc381b7f6bd3)))
(br 164
(pk 8 29 0x2137d21e270430a139f828b2f1fe1c78546245b35a7651e67e8dc160be1e497d5673843cbf0524be475584da85e57b56e16ebeb95dc89ef8dba92bcbe86ecc89ea095ce57877525175c1859cfaf2a451ea2b3a953b60630efb7e2fa87731ba16d9944a9db02c9783c1390ac19ea0e44bab6c62c11dc26bf03f19823597e9c28b1f4e66bcd96c947fffdf0df906e67f2df7d0f3be1f77effcb7fa65603c77ddc8de32fc5f6bb500cb6bec5b6e24034cbe90b8d8607751328df73906d2ff9121820dc30beefb0816e6307e177c33d5a2757fceb77b677d43982c7a9145e518e64dd6764705e87215fc4abc63898f844c8faf1eca2dbee33f912291abc89737cbbff5b316e346cda9af137ee6c4d243a604f5e6b4e7e8f)
(br 173
(pk 6 25 0x876dae691381607aef8292ab248ae590c26073660604929845184814cb19bd9b72e559d01f8c7293)
(br 169
(pk 3 4 0x1c642bfa94b)
(br 185
(pk 6 16 0xf939963f96c0f41a75bba616e5b079e71f2a7ea94198eaa6b6ecca6173d4431858bd091be1d2e13)
(br 161
(pk 9 33 0x1aaf25225953b5591d5d12a09532615de013cfcf12b0ce6feab21a139cbea52ab28b28131be3f912661b13fe68c1abbc5b85e57f7ca69b018cc5e87d9894af21287c6024940409d29aa261c8df420e448983f97abc842668d2b73fdb9eefa995f60c03df4264fa333fea650657b9e54b52676c89ea172a4fdbb42d1e694e85e7b225af0378fbe06932ea179f9b6a277ccc0489c0f75a65f4be10dbb5305fbb650bd07add0e328276cb642ea359f95d2eca22f3c2d7b5d528b02c5f2736f8cd7be10747eeb54a60f46f6629b9d7484bea9a897d7b718be0e10bcb8c5f2e3589dae8b737c9e45ad99fc5f3a3cace2702d9beefb9b48a633f851273c86d9a0c0f9d7190be5bb77ce5545ae698f06577a1d52330ef7c26935186c54cb8ddf7c8fb217391f5062d178c6162136fbe58ace3e56dc8fa9d02dc62d952e78fc669d069b8be4addaca5cf98b01979b706a635e6f87e546dda0fa86dbb9ecea0f863e1653fe9b7e56bd52433c42b23887b725bd5cb)
(pk 7 32 0x5138d121b93b3a7f49ebce35f7cb142c4ee61b8ccfd5a56b9f5cea865d944e45460e3a8c96c874c9ddd94c560125fb63f989d6ccb36dd4ea7e5b68a106642e30b87f3a7554635f7cbb289c86e04d3299886e0edd94c572c71cbdb35dc764caffd740bcd4de3fadb5cc33fdf67182407c6db7c0e51aeb9976a72e1c93098345f)))))))))
(br 117
(br 120
(pk 8 26 0x9dc342f044eed1e40ad510dee0aca6cb3b79824e1e9575704aaf2b25dc9ce4bcbfa7304de6093b582ea224c439d3792ab22728c4ab8ab3f7287b824dd56cc0e013c8ce0c830d15cd6a70f84bdce813528e0ab44ad4f5485c6ed53960ae2e7e141b4d6e6ae579fc857d4956a98297e1e9b13ac90b8ca2d79af6b03a9c5a0acca48ee72ed568bea75f079c39d3069bb6ba0bb04ff1fa765c55e7305adc6e29e525cc1a512bd77306997d231fe844aacc1ab451ae82ed86b554b89c86a6033f4beb0dbab82af879af9187fa18be0705532c5fdd660d74f54e6f739560355139eb59678319)
(br 132
(pk 9 33 0x3040639f0554c29272dd6b0246bc30bbc13f84d5524e4546b0af18b702026f78cae1fd5b5e7f98e70b751d3782a3cb5e09822e332ac2ce902e760d9304c430798ecbeed304e6d6588c5ab71f9e46f1539bd01bb555261660a4982d60e0dfac6d39e09fc095681e9887e349426093155d773fd4d56e552413e3759d614377fdb35e359e46722e0945367f9ca984c19c0c6f3d359762a170fc6651530184fe104c0754157f23a43e555d5aed13aae5e3ecbf61ae338e24b6098516ec9820e71d3df87ee7053f90903ccaaf205c2c93042b7ead0242391d37abe0b0cc2eb5549056db58095dd6c0a71b055544d67f738c9ccbe460daad155fa9c8ae6b2929d358f4c9aabb432ad17d654cff271823f9d729564ec0a38af362bad8812744a745e0309be375595c2a3a17c7e5b559988f2f5f)
(br 102
(pk 8 36 0x6b70095d3b4c57ca98d6e2b77f3dc17595fae82b3a0c9e6ee8782b5acac79177de149ba9c2fe6470dd144e8102f9de6ad1b4827f4d81e277de471f82b021bcb85af2ab75815377154e32862189cae2d2db8a1ccdf8aad13b7aec1ff3e4c3c85b7715588c1150329bacb7640ae0988e615794a45e97559946e26118239d277cbc12b96c322f846db0395cbb4b8980abc9181db60d9034e2f95e1c9d65277ace60640989ce6e3c8f2320cf38bb5b138bead7faa3fc6538d4ebf1757675af4edb6179b90ba64b0786e5a552762a73d8aa65507ac8dda29636b8bd621836962f3fde42f271c606e28c5655236a5a755f9710dbc23533f812375397ca71e48c6d378ff372bb77738cc9)
(br 200
(pk 0 0 0x0)
(br 96
(pk 9 26 0x4085b8fcae1305206120241557306bea725492379b3c82f2e53838275d06c1fbdb24b6c34152d00fb6858bc3faf93b860da9c0c383b09d4e052ead2f8460db6c4cfe497f846a6a73fb47be17c547f8d6f94d5c1d2a5663e9b92fc5236740bf78130e478e846493715e755d708c1512a92e6ee6420ad6a6ab16ab4c1a7206ee56a04bcbec900ea7027e57e74db530bd7658136b5515dfd4cf4e552cda1be894f9ce71b4f6047fd58c97e84a5836070f246a72b92698dd2c5d2f49ca271fe0217d821303cbaac85abb3a3f8732b489d2f0d6f3aaf82e8c573717c1b05c28bbf053a464b976f15f1d83b4097cae4b9d057172f06dbc2fb581b5946edb77ca28911aba0db7905562b904557d09e047fc3a5c2f05e08e60ad5811695da2ed7921cbba49b48155bc8aed696335255077cce54b9fcf5646e27238da0cf3ab41da757e2723a9dac792d04385619a513772b9ac4d3a4618fb7e26a719c1956836972ace89cf4066b21638033d56ac899781426b257168dcfccb7965dd519bc5feb)
(pk 9 35 0x3ad5f25524132daec1755b203188bbf59b8f46d17d02c118ac9fd55fd82eadf25976aacb74b8be313f8ae8bc0874174e9fe19c26a8dd19545f2396d2e9b13a0806fac03bf93ce0a7c636a5d7e1703927fac8a4bb85cb14484cf2413f86e55cea6c62033fd2e893f9ec955151644cfeab5fabeaa37ad06e035fa9c5a09bd2a3eb17c62450bf641507b04fe7f9d6b68304e5c049741a125dd6c87270a596f521385c592725537022fb2dd83cc7395daf3d059d0cb3bc6268103c4e2361abe0da16076d95e1cec43f6131c41bf38ea437897260baec370b8c86eb61134ebf1bb9357dca63b3255a4a0aab6c0cab09f317c6243e0a5dac272760483572ac540f24cd96d2ee124c74577e14b95deb739d73a4eab8e7491bb9e7f6cc1485c72d95b6bb8021b3ad5dad6f))))))
(br 81
(br 132
(pk 9 28 0x2c924d7d4926b035316f981406bea9f581231252ae75770deff822b7c53c9e6ad77dc67b6dc62427959609eaee8113027a70538273132dab90b8c934c497f01b8c8455dabbb4983b616e1cff6db065c3fd5dce048c9d7c85c66e34aeec10715dce0376f474291826813f19997a894b42add1885aa7127aafdb33ca76e2a6c4eef909e9fcd7d60a1537ce8575baf97fda2b8387e19bb85715ed8049b86543b7945ace53fcbeed81cdb4a8da3cdb1323d046ba71049c6baf827022b9bd6d2f83cf13ad63ed5a3131c2a04b6dcfb323a3caf6bc1add210989c94f47ea7c138d3add1990b6d837729c5dda0cee33fb6e6fea0fb372b7ab936d9c9d78c4e9da64ec083f75f503068c838204b5aa9ca480c26eb0685c138d05211f6adbf0434713b5d7c5dd7eea26c19706bbf5753908286fc681768ae81ea0d57d6ceb2b8bbd5cfdce0efa9c21ad5f04698e814aededb231d6d6575fba83edf)
(br 174
(pk 8 29 0x87135593a0381359e51e9b13902957e40bd75594b8e392a72b81e3d6b3f98e40ddd5d5f927aa08e3394037189a35b33f146697595b903d1887410e902c203d02ef90aeeea455947b2dcf2ab1ba589d2e4a7f6a1af8caee8d1aeabfdb8f4ea062a54671b79c7522af18822b1b812a6232b87f2c6fea254b6a3784d02c2005bda472d74b21bf5155b0dcb61b90e5b6f72a812483d368db94931edba5cfe151cad6ea3792aa32ee3cc92a30116d242a3385b6f1dc742543845be81876dc94d8ff99e5640261d4ce373ba9fcb9c5018b5e89951aa4fe6b37a1827e339e3fea96130b5bc15ad9ecae9b92d1a4a498159cf6876a21f8c146e233d5589c266a2181c2437836849b9adca751b4f42b2c45a7f1f74e43829562b7719)
(pk 9 26 0x1448d83c04a75375613c0a0d2e07574c11ec749747b8a273d8ec4aea253294cc74971d89f04898d6b12dac5c45030647fc3883567b597303d2e9d9236d1d3d024db97871316819012943b56a8ac9eb956df30698965c899d36c4c5a118a7131a0f2984d4e036df4b86e050c661eeeead23852bf09ac9d4cca1c32afa9d120a5ccdc0c377b1686e650782e236da584d5e19f14559ec0d65df0add772115276a8db194b244b02596081ef44e7904c2a413932a48ca1b0362f2e248a4817935b866ab98b55afed47f0cc8cdd12350e86209195fe1b808ae8e47c7417aea5d4ee4c4f825dcf6977323a48762d43ed9b69414e4c361a55dacaa6b1389535a98c925a88e2e35919e9ece4e5c5a860126e43308a30ed3a0aaeb9426836f11234d74eae16ce58fd1ae7a128711ccd0613a53284c3343ab912e504c362b8ec7b415b)))
(br 72
(br 225
(br 120
(pk 7 26 0x73dfea6bf4916acb6d77538bcb31e0157c323fdd5f4e1739cbbe60bbe3323efce5947fa4cd20aa7306be13ddc8f9d0ff8bb0404e7a39d4be29be5edb19a9a74ff36ae9705fdd054ebaafdda6957d774a0f3573a2f82abe4732b955d08a975313ba9fa9daf5538c6406db5fabbd60c95704194a5df8a752fbf457afb5069dd570583)
(pk 9 34 0x73e0aee55f50995674bf72f93d0da926684866b697212571d5c96503cf157d2b77a4a8c2675e690997290ee11381221df48e4a64c216a62aaf929bbf4cc57ccde8ae04ad8c16a5b84a5cd7b58b702831c214306fa256fbc5a2a4a9221aba04093942c176ea40b5d5386e0ec4c87eff2a64b6dc657d2b7426d5672cedc4a1de5b86ed20edca3262e81053586c472b92a5d3b1d0dc5f31d7703c2a7f06e03424155d1aefd4ebb9ec4d64fe036d65f4d85f1516713270fc1e971d8153aa8c1b8ed6c2f86a56e0ed4e324ed482a5f80c32878dc1b77d4ed60c81bbd7cb581bce6ab2266656c9d154baeeade32b8bf934ca65f8700605914fd52be8670257eaeb6daf0362b531eddc462df50365f07ed73b03d63ac5f42d7f0e1bb055c8765bb841a6d9ff7192ee85f2bc6c64de894ae667516851febe8e89c7f810fef040cea8160a9d7eb257130be13970b97757dd42e4a60b5ad95f1696ff49d02577530cba85d8254619c026ad5d36255b196f0ebec33aad553add76ba85ce160ebc70c09024e8e983b64693))
(br 207
(pk 9 35 0x87a68f239947f011b5c51fe04abae740c921a6e74573fde5b60db556b6e3cc6c6254a76ce3fbc4cb76ba3a034a93a4e6b8995f72952369e56718d5925ae0f1abd0e165098128f6bd12a75755f06c5c71704fed673d5529d7ddf0506c84f2f61951354f60a3f750bcb82631c5e588074f245f7190864a75d2986caaf2272baf42a3507a5dd7ac448fd832f7715cd77b75a37cd2048991985c4601d7c15b75b4190e15e9cf432ef88d7e63ba951f58cca7db548261b4a563fad8865f054c5aee4c2ed63fa360a570650c4e5589b6c4781065eb046260bdaee11b585581aba741502795dd5f1714f0e70abe4a72ad902bbcb8267f35a5cb71d1676b3f99a4c1a9fa24857ea6462f05d5c24d7e4606648bc140d1f56311248d5f0cd9d2e49557a24aa9b52f6473d9e2aba1ff8cf571abbd6553ad5bf4e2ac52fe4eddc4a3682ed82f5a53afd65ce9760956cebbab54f5ce301aba314e89c312fb5dac1588c19afb04623fe752e3fe9717275ade41592f3a4a9af1e4a55190517dc5019aca725b6f7bb)
(br 198
(pk 9 27 0x495dc0361e757d15229989c0f230fe044ab611aa34ba12652fc1b537188a7e408c86ea607ddc19ea06cc74b97ccbd611afa3f70855e0bfcc14a04b6e6b4965b8289437b66da1eba4e81b4a43bfebec1751fa75feaa0d8b5650207a36d70fc07d6b382a74bf536972d89c766bd7d03cb6972bc5caafd06dadcc9b6c5a193953b7ffa78c092a9b4390ef6db8d5ca426ce947fc1384d71d8feff1fdd6f49d173ac1d86db62319b6e6e73d0eb63aa56b05f848503cdd9789156665f95e3f3fe7a639fd9433ea49d10cf9edb758ff871c2c10ba36db0486a7e4a95e474d9a436426240f0764edb9ac155cab2ee6e9725f04d6cb72bc5a23eb81d86e1206ebe06cfc974a251fafdd55d5de5462deb03b7e83b92ff0fe05adc75bfaace392234a07a5cc1db1252bf40f0cddc3d05cb703c3b2d306ba3052b5c38c12375b45ceed753fc03f5c762f9d6d275d35752e659d212053748ed1b7e8b5ae06c127881e9d139acf48eae8683)
(pk 9 36 0x52fabf6dd5a3f7e92a748e84d770248dc70effd5d769551ba7553d0ad4c5ebb97e0607955fe3a35f182604c7887130d35e5c4e550bf5dc503d5a6b8921c547f011284d1c7f2761cbe38c4c6409c4a7656e597381e7e02c755c9d11f5e4e8363f130caba338f2b60992e2b5745a793f8f60b4c4617f0ee3346d66381e24eb81ce8e36b98f3a57024266e438af3a07a5dc62f8fc0a07dde5b1b91e1b011df598faaebf53bba2d97e57024ffb752eaa133e69c84760d6bc578eb8d2603b13813ae1906cae60aac15ff0e2f8fd064a5b3275f09d3d3fec9d1daee07c24d673b1c273f0765f2ba5cb7d6e7abedd65057237eb5e65478ecb61317076272d9671353b44cc086ff00ab89caf2382a5d2664ce50fd2b8ce7336ba0d5d06dc2066ae4356e556732835baa74184547e0a9cca0d7fc02239954e6c57895915556b2fd49572739ee513aae7f56a9a24e55f89c2847da53885ac0619eb4b858aaeabd30495597eab42fed53bb8bfbba9d2832bbf180a029d210060c57c104fcf894b97e9425fd72ab6be7589ebbbb))))
(br 27
(br 75
(pk 7 31 0x235f4143386616e8bc7e2fb85d596e4e8ed4ed9994833713a2eafafa0a61474153593a06836881e7f696cc6e135706fb3a7634358ba3a8d03c468369251b84e24698484992dfe49834ba9c26d24a37870af1a6628d7496238127503ae425020e13a5c9509235bc257020709a74a1f9e60ed91a27256d9955f4b81d0e134e90106ce3eb)
(br 234
(br 45
(pk 5 20 0x19ddb9a1c9555029b0ec4e8322aca36ea31696c26bf696fd)
(br 204
(pk 6 20 0x8d2ad7ebe82812bbabe8e8662c54df02f76459d574b09be7f8760103cb6135721768af1d61b4a123daa76c46e0aee09a4c85126a7fdba3ec15520d3db785f971afe93b5d2ac3687)
(pk 9 27 0x270469b1501833eb9af033a19f3f64a97a9475a833d74140e258cea7db06c47eba5d0f1a81169fe4e8ec8f5b1b86e039b6a4e9381e834b8916fd216d02338652e0a4aa6d1e8da1de903d064a2709be024bb484b1a968f052b96cd2836f0566bce8128f0540a59a7ac2fb58ed92ea2bd53593bcce7c99261e3c8ece6942755a735d7e06ae929bb8c48f1635707763d8beea58b99aefeffd89cf27adbe0100daeea7f73c10d4bfd624c64d26b36c97d7758beab35dfcd215378642fb589ece5483d063d0c9fcd631609571e7f9c9d525a75bcab137d642fc185f4a2b88cf2499385f9727484d6e619eb0bd7e85a67bb9cea71fb050b5fabf5d29d82022b95f4b8bd3bd5771edf3825381bb42fa157457db24f38695713ba816ebbf15dd41cc149b273afc5f318ddd8bf539bbbb94ed6589fdccdd98805651b6965b9cd7eb23106dbcd7479ecb1714326b65ba3a8d92e091d8740b6f81e5a24d7755731a5bcd615ad9462fd2eae8365b275afd607895bab0cdf1a8335bff627130577766ec0aaf3bae51884be1f9892a3772cae54df8126eebe0dcce1460218edf750b4dc815b1ee1c93fd)))
(br 243
(br 45
(pk 6 23 0x24c97a1d1097d7e079bb9735a9c837f063547613f5928f3823762fccb71a8722ac8b426dbefd)
(br 63
(pk 9 28 0x75afcaf1a7905e496c1415fd02b7a5c576b29f6c57331a41d26d70460780cf6d723d033ad4d2356f1a9285d3b2e83249bff4d7125dd5f36dff252b1775053055f35b8573afc94ac5d5c178587fd5c15ce693f14cfdb79be1385f6f8d6e6b7d78d17c62c1229a9570685b6f8380ea9593a690ac8a735715e9c22f30300f6f94c6423312341ce617738da8f3c9af0485a51ff57fa91f772fa835df6c3a0b964de6b570160cce9d31df2ed5dd64a95a9c5e2f9a4dbd7039b614ea7e42e700b6fa17e95741680e6702c849d2fafd67af7643bac3624912a7fa1db9b04c19755802f219074eb9afc98a6eb89b24ef3f63ae77a30473a2e3dad8f5cd5ce2965ce04d792450b819641ed6a49d1a493231781eae836bbdb7c49ed81c4eb50bb74d60724cd28d9bd7eae06c18d51edd81f5b816fbb0b81fd235eb27506230ac624a141702eba36eb2d126eb131aad9d66ac13d82ddac99f6fbb4be27776237596ff449bacf2e4d3a75919fe8d9ac4ac950b82e576916eee0bfe8570f1d)
(pk 8 25 0x5703828cd33c9714290a93b5492f6eb35b8c2e4781937cc15b78c4d74a01b5c762c4d725ab83bb54c6a1dfa376df064fea77185c2fe0aee31569ec01ebb77cc6f795584637abb6d56f40f4b8560bdccf615e0a9dd79315ce775c12506d0e070bbfe43808064bd63dad83b3a3016b9b9e5c6bf5dd5495cd0e926bbf83a7f5d69757674499d038651b0b83b15be92e2bb93cb931395e9b60804950eff126760430ce95e270240f4396c0e0dd7c0255dbc8d85cb6079bd028f52d42bebf235353aee6ed5cb71a53f58b11d9bbe647b7914091bb5546d3b1b8257eba0da1dfa3769)))
(br 192
(pk 9 33 0xc19d6d8c5671f8bc1abf08cbeea07574139bcba40f59d5cb60d93bd6a98d16dae079bc950655bc741588cddce8368e87603178c4b657aa4ebb3856e708ccff8522a1c6f5f2d80c6e0d47909455a2f71bb44e04b9d0b0be942fdb5dd4e54f503c54cebaf59d7ca90f5d039521b398f2e7bb27649fc0f439bc7361231babb5046572dbae348d6f6ba0cc131137bb9d376949d3306d0e37694b299ea5c5f15c1e0491cfe19479a47f27193fd35909eb39cb02b57f5c2e469fb8cff35cd564f21535ce8c46a0635c78aeeb17c8c9b34a3caa6d12b753c9af0469478c9ae27452fb2fbb15cd26b5b15c2775eecaecb06dbc7b4eb9bf4ddcd832460adea1c8f6b1e8b93b2e24d2f640d9892e062bad8513bbb4b7dffb3c9fcb69776c19cd4dceea19569f0bd925b72e0c8be6f18b05ac9d57cb49d83126b657e58fffd06d283171bef60ac9fc5e60ed88c32408b93a066b86c0f21d6c9d5737b5a928c538188d1e4a5b4baba0d8959a493d6256f419acff89805632a75dc0f01a5dccdd9f95f16e7f024ba5068e8af825b75c68328f5dcfe811f8b4b6943768f01b04b65d2d37ecff9156426874b7ece9)
(br 204
(pk 8 31 0xed376ff946d2d70e9305bb4181eab773775f750be0b9d1aae085f28051d1985babeaed781717ebfda0bd30e915c12147771ce66d45773f54bcb07fb5fbb5dc3a426e32a36919838bb9ada57e0789d36972501b8c325b09874812ea0135eb3076c4b257766a7fa0d1d57db61d213ae8de1b0a324c0b73026fc6ad749e74a4a9bb9ace4a258ab835da3f35c281c84577c90944e5c63fafb0c60abf51ad7415d77d728c3a403d60a3c12f8d56c6f35130fed77549a8142a514a426ea01036b9ac0e8303d5dc61475f0e94245c0bb5ca30dc68de6e87)
(br 210
(pk 8 22 0x1f7a6ea5ae5b4081d2e966f138e972a548048a0753b8c4e8da566c4ff6df2a4ff3de78a0cde9712b0092a2e6b7a4d257a93fdca8b6d2131bd5d832545b8e807d64a973f9adadc3c8b9ade925494fe0b7c66cb70ed1aeb01275365b13b2c062e54e5b9bc9d8ea9cd69775aba350d953b63392e92e65b09c95ace4dcdaf73914b6ab7fecd61d81a4cdb1260bd62f83607548564a8473a75a541a5c08151700cfcd65b2575fe952575972a135754e0d81dd6e7ef5ca34e9)
(br 200
(pk 8 31 0x37e8d2ca9ab238031b9fea4e7157de921d9ff13b773a54a553983b633a3daa0c9d694ce3f14f054ebf3de0ea99842ddc6d22ba38347fd4cfc57858d2bb809aeedff8b3eec1afddbea96d96c0e9ff53bab04d730bab5bb9d5c00e99bea4ff0ca596c234aea03ecb37dffa9d0b47b514da4fca9db19ca32363a3fe96142617f82192dab8be4a3f1a428fb06bf46e9314e592f775d0afc6946130715f9642e35dd4e051d7d829ddd9a6355d1baa7d211ce9)
(br 230
(pk 7 22 0x6954aa8e16b007b564e48360af48d7d7d6aea744642bf57d9be85b042e2501dd75675f2939151e73b57fde9dd8dd8bfe98223592daa426451e64bd2fdcb7067ff65335376695717cddf381c1becdf61bd21d2a9d72ce4a16e2f96c2e133adac7413bfea9575ffb0d0b53afc155f474266efac1b03bf48badca336c9d05eb7a4dd137eabaaf88ca7bb0b81d070237)
(br 70
(pk 7 24 0x196dfa2d80ea4079bbe4ddfa8d951a981e279d0dc8de090eba052e1aca36f1aebd5d006ff0d84fe901d2d8ce49f5893db1bc4c0e83051af827b5dc15f33580d3aeb1cdbdfa4791edfae3f019d754d7b275cb846b24e59011553ad306138170b305a947bb1543a2746dd65b1b8b48a13597ece9)
(br 207
(pk 8 27 0x1afaa9afdcee6afbb0fc990fd2a04843f056cc8cddf19c260aefb673afc092db0426e33ac2ebcdbf49d7763fedeae130a8d25f619f34c842ddc609df8af1d409a983b611ebdadc0a53eecae547d69307e4ad98deaeeb6a83057a6a40b5d28c16da91b7624c2d7c6a1b14dadcbf499a9ed529728c691d2eb098380347954f4624e03cd85f0105c625e4bbb35edeae8365df6c555dcfe7b196a25014d3bb1797c07d65539dd495ab5e0db8a8d9bf04175b1c25737924bd82ae983b61906c0f670ae9d75855c9eec8d8185d4d061fe088528aede75ed836163bb4191c95cd82d9b6cde04aee46054185e04ab7047bb6dfa75c709292f3a6f7581e0a8335bd3521d)
(br 54
(pk 7 27 0x2feed2cbfddb9c4e04804c9a3aa959d2c0f692fdc2eaae518ae3a36fd9b5ed4d7f197f4e0565aa596f5f09d15c31bf73867766f00b8d4ea96959d2c49824ddddca365b92e3aea370a4e95f97024e9bcd35d305d1ed9ae49bf462011fe27174ba368f475671b92a59a838ae1b14fbb1bcbe3f474d79d7194e06dbe4e96a368159d2cb637009d1b5eb)
(br 111
(pk 0 0 0x0)
(br 225
(pk 8 29 0x28c4b25ab8ba98c3bbc13976b8c974e0a53aeb49bb4b929260e6a0db6dd6126deae98582836cc1b25354756c54abce834c20113aee07a5c95c6af96d4eaea981c1b75b4a04d596e7e1bb73377832c847f4981dd60db49a97c2bca35f4af87e7b56be43fa651cb1acb5daa74745e49829ead7e2726c402dd4755f3de0b8240f6935572a4d6ba16ea7ac69356cdd660eece4a9426ee9c932f9d61b6d8ce0f382eb138f62b3930302d96e64ca317895a8c8215f8b8fcfe4a5b475c6d26a0bc081d5d06db7fa13)
(br 252
(pk 8 30 0xfceb6bafc4e7fabaaf88f76e335c1c1b54b48be5b40b5ba5869597cbb66afaadd4f62d733846f5b12bf8e15881ed4a315234a56b91dd4a36b74b326831915d4ebff42d06c353bab8d5f11b6c1b5f946076b74b7a4935463783a4c4325b5dcddd53d8d502db0240f0506d25c2e7ec15a7514c9b14ac2dca365b84df4a446c33fe1971a5944b61d234b7f5837de924cd68edfb03a44e51b2dd1d479fe4aaf88c1b6d82370b76e303b5d4ec3755741b6dbadff7a506d6e968199c2630428d5ddf17aeedda9dc637651d7c64c1ed169356b9660469ae8d20e0d8b8de1ace9ed07524ad6ee8cd640ebb2ddbb1a55d619ff0241b7509bed6e96f4874f59d71d095a97c93fd)
(pk 9 33 0x14eae6392b3b50b0d4c095ddcebf71857dde0837c0a26f8fd1d063d7f7646612d84da4a30b70257766ee6c7fced1b2d9bca95a5dfaa9695f4975a8f28c2ac4fbb055fe9746cde51952b2d9af46cb77a4238e953af09bfed6e0ad24cae04aa5a4b6bbd9d2e519ac26cb77ea67474045df76a72d946ba810a90a08fbb5f51e5196cd6d700552de1d2aed103da55d408e11bc0ceed55fa8f03cd655031895646a617b9ab485c6de3856ca3575a470c09565daf2c5c298bfbb009eebe2bd3afd774b944937509aba6a0e0d817c8f726b2274ec464a937ca80c95cea7aee30c93ae55f2e301acd752fbb7fef4946816b72d84c026bd6db0de1ae0ab81251851df5af2a52baa9c69af82f0283475b6ae84eb4abf565b6b700b7502ae83e95d0d0251d03c31019bb77cf28de095390851d741ad257cfdda5f4abaf918b86fa94081e8eecc27db960d84c2ca5cea9d86d6e213f0096c5f0ca9946ea4a0d84fac67)))))))))))))))
(br 63
(br 216
(br 132
(pk 7 17 0x1bb05cbf7e2e5a03e73a6eecaba3ce52ac652e5b274135f01aca3c028da1cfe2bb5b6e72a5f04171325064c103479ad54c127277f4ab7f26e3a3d736f1fa5f4a5b16c4ad609231fe270708d653b77)
(pk 9 30 0xb3fa9d1e892f4b65390b8c15bd5d175516f5e5a124742e270aa3c02c15496c1e1be74760371d4a259fa969dbf17ea747f5d740eafb94eb010ce2ad36a957c1b44ac555594180495fb278ce160819d6bbb065cfe0bfd65b0c80c7e19c625f7823ac0c94628960aba0dabe578700dc2275bc04791db5cfed6332fd82e718a168f42c155d770b9e2b3ac982a9584df0ad7dab2125005f32feee074019b1fedf820760d5c75f33937ba7267433a44b9c34d73d7c8f2ff9ae058559c7bbb8ffc2c5fdd3ac0bf047e7fc8fbe816aebf1bcff1fb9f677d8ccaa144c92909e659ae17ddc5fed1826b575dc0b018c8b3b05133ad7956667fc05804f27e17facbf4a35b04b1490b773554ed07ae19a249cab2dda192302982ef97c5e273d253aefc1a4ecb05fb4977753a0dca1f8ff3ae3c63f2be804e51392bb50b35f9c84a70a0e2eeb2aeeb5f45f6b9ca9207051392d30654fc61ae2b3de315960bf466de3fc9d075d12cb807649676b2295c79271ec1aa8ae8e4a73adab44895566c2fcb8e7af4c8f25fd30466bfbb))
(br 198
(pk 8 28 0x16cd60ca54e8fc83359ec063f57c6f7088c0e971721ccabbeb9e94e8ec1591c659d01ababf848cc84aeee6037d632dc4702eb2bbef3fcff3a9b35de49b7463b2063601d59fbcfd864815b19cbbb84bf5ddb67aeb06cb62700fa37b12bad2d3b2e25608ffd1b8c4ee4cb60d9e5bc7a5b00f9a052e6f1700ef9c926f5c0ddf3c956fe0a989289666b62bf583b970040da56f6515c1e3daeedb214b836eb5755f0e76b90aba973c8ce3a675c60703cff876a09667204ff3a9725c363dad81b4e8ffada86b3a3b254fd791ce17033d9e40cd18dae4c5a7b714627f88cf4f3fa7f05fef12b2d92a9b4703db73581b6f1d5d74cf6c13581607aba1592a4e2512b7853053aae8389)
(br 132
(pk 8 20 0x1be4b995d64f403135329d28c41fd588dd68f2535ce966ee533360b6c17973f8d635adb99627f617d572406132aa3702bb9653a313fb0a5245e4ae375b7b6d82250bfb72f670fc6611c49135f6d95d64de15f04c53a4909f36a098beea0e2108d555f5908dafa833ce2bd3b993b77275ab6d7e0a9560592a170ed5fb389cde2bd947a5cff820ca7512e529983b6194a7507274855a157260371aee7917afd4fd7bb)
(pk 9 34 0x1bdb6c322fab5d4c9a98162737bbe47b5cd6439134c2a9b0382a1e23718d551818d4646540f5b10aa761be8d92a8f0e972bef71564324b706dd4ae7e01f46732f9bfac2e1e947b94f7d6315b418e61496d0ee718a517874816b2739d7f2c96c626b79162926f752d8764ab28f03aee6b5606dd63f0ce70bd2af9b70e073fe6b6dce5059700d86eabf478fd5d0b103eb226be098397e3f03a249d130cbbe793d06c4ebbbaabb6e356f1a83c326d4947eb683275ac9d0aca1590e0df4b9fc40bef5fabee54ae8d9b14adc339fe830675712b846653719955d57d833a17011ecf879d55af02ddf7187fa7124cf0631cbc9525e90fc3b553079cd6e32afc22fea0d2254ebe4275118515705cc84c1e554df068fb2517aee0bae05ed194c1e32cc49082ed98202c2e26495af0682b9ce50a596fc0b8173b4e39f05d54e016d88c854d5f2f86baf8395f4eb065d5d1d64b9d7e7f3c8544e8f17a1e030393b4ea6018c93b77575c7d7bb))))
(br 98
(pk 0 0 0x0)
(br 54
(br 198
(br 192
(pk 8 31 0x3986f2403d72b92b53f895f5abe1960aba0706db6332b812137cd4acd27891cff499b255b73943775b782924571dafaaae4caf6bbac0eeace9e9288732b57050adf7bac17926e7a7b6f0769d3789be1bdfd1c3d37d3814320414e175a1c0eae85d3b2e2b938863fcebacae0f12ad82392ebabe0318b8dd5f785d0ce46eb3815e5247e7fc090c83b571696c4e336b128949fd9296dacd89df7a05b67fb6e926f1acb9a44ac953582b2683)
(br 96
(pk 8 29 0x97028c91baafd03cae818e16b57f9a99e81db67f4b929fe24bfc364bd7432e30f7f52f7713baef224c3cfc97256b0d73a4b82fbc0aaf82404b6c1db557871fc3f370182aaa5d82d6e6b6bb9375df40581e4e3fd3ae3578191381e2301bfcf5fae62d759adae75cec093b2daf3abbbaabaaf8340955a99fe0339168641b6d9e4af5f52b74b051f7ceaadc275bd01b810792a38aeab1b815a4f407ce81d2eae81db1daf75254f2972bc36962e0bfd404e09acf4af18a5dc64a49bb8bca606d295e343f8178281239ed2e51139ca495eeb718ef0fe1b608be2b1af83b612b609e48ff7995cb1ad2efdbf028363c9bbad2f5d6f)
(pk 8 29 0x2048c052d2de0b919035f964ad9b2dc661b9bdf791cb658833ce8c40f4b88d91467030cd284e2ef49a4afedcd60a11c0aba72f462b9bf6c0e4086c1982edeafc095d255d23cd8b4322bd59e22703cb64ab6d2e7de94967e3381c15e9419ca0d9a4748a63321618be7a58aee4516a1e79738ce7f7e8c985d5c95c60dabadb4b81cff8706b0e572a31d24734894d5bfac1dd2d1b505d820df3596ce530577e8c0f230ae876bcf1ff5f4b7c55a99e5a82eabd7575af4d8ccfe8d9ac0f4bce89592a04cbac5a6b2541b6d81e5b378ce3a5d180bd255b489c15063b)))
(br 132
(pk 7 17 0x3a852f91b9d86bf5dd4e01ed93adb57f04972f305ff12a742e579f9c66f5312b930c8bd4cbfd6056deb6054e999bb056de1505c2a794324aadc9b2f8042fbf8ff5dea8f6ce01edc6ea19bc627f6b1adea85c9c7315adab94dd45f07)
(br 112
(pk 2 1 0x73897f)
(br 122
(pk 5 12 0x26734aa8c42fce94e664adb3a83804e55755f)
(br 120
(pk 8 19 0x1586d7a17dfcf1354b93a12b15b9c6d7505de479bbb8ea97717bd9c6bba9c7fbfaa9ec647587b8dac6b9d4fe4a6c2a19479acf60617cc4e3127afa9e2bf24ddd2801a775c28fc5f2c554d49d17cb1559e53388c7eae1caab81dce58eb8be3fe9b8c173f3c4576a862c52f339a6f99ec6b568f2aac57eae2b91912d6e6f478c5cce53308d1e473dfa4f9bb93baf1ff21a24fc890d25574beede09cc696f4b89c2a0bf1302554d8554c4efe21b58de62ae8ae0e2af076c9b4baac7e6f13b8cae790af598217752c42a063b)
(pk 8 31 0x4aaeaed6f49fe6381e2f836db4b90206256e3188462e0708d5f72a2f0ce16e0d5f73623f39a53950cd7c14adc577082fa48a6867f47acfae034b92c4834d7d785d22edbaba0a3f9d1990270833d75715c614b90cf29e6751e048360d19c4e2775da2ad189fefe0473b12313daad5f726172f8ae326bbd08c548907929bda86ba740cfe7aaa7f93b029b251eccc951fdbc4e35079ae25e912b05e78deff846a61598e31179fe976eabe071fb040f01b9ebea74c98cc33b48fe3febb6e153781206c17ac324eb5b8c9d313d04eebb97ad4cae0481912d70c9a80d294d3a2e21bade45fa181e5c813d8beff163771b72e2301a9cae048864e6f6dce503c1b25c187128096a6b7466923993479bd2e0301))))))
(pk 9 27 0x16c2d870c9a43b729e5cfd804849acfe07b9a0cb62755aa8e966c52b721d51ba325b87e3391bc11b8d2576eb5e6b4bb84176502fd4375b17c1b5dd827f7eb78c14b81257256551b84ed6bbb98ecc14a1e5fc6e5a7f63942d0d8bd16fa75770252e79921b8044e2e0ec7fadcc11fc7657afa4a04a99eb8a6b018c81bbfc767f60812fd25553d2bf2457656b73595e2719d2cc12ba38ff75bf54cfd2d39e080c557f194ec08fe3fb0529e681052f27289c8e3d8522aee92aa49229e5ac0dcb814abababf68d22a048e23358b8fef4689ba49ac64c1bf1b4fe3fbca05fe420171a49b694e5239157edcd0b1186fd63dddc4ebf619694ff5bd0c4a17c32168be7b019fc0f4bc380b1db5b90f3a11b8481791fe2e40a382305a0704876b1383b23aba18434ac13c81e272b91c6e7fb5bcd837e32ba5287189edb6bba9ababf1180b3fa5f05bcc9a0cb71233)))))))))))
(br 120
(br 175
(br 146
(br 118
(pk 8 29 0x126c9b429ef468e1f766c40b0e750151e4a1ec52761f4e7f39bad19a870a16eb0caf311c90e141d35757bb0f1c18957a83e984d28e9d89fc29a9251c6187815ef60fa57e057bc4b6623915f4870d016ab057e31170a7e3b6f9518e1e7b26f89907d0170ebeb7445b34482ed2762e776854f9a8f10d4ee5926ac9a17ebb046afe4a6b349c967315faad951afc71d8c392aad7d6e9aa5a25ce53b4aef3de7c1c55ea054a6f055aaac029d81a9d97f24e7ea0e75654896939156c9863bd0f75539649234288bd69c0383705d6ef02f7c7a5c22169538161cca83a9d85d1261352bdcfc76790f1a85e0fae6bb58cf64dd4a2578cf72f71664aa914fe77c02c04af0a9a864a6a21dd2cd3e390f0078e823c234d571cfe312adad9525b8f3f5f)
(br 91
(br 215
(br 132
(pk 6 20 0x12a4927aa3a4247664d685a6c98afe53af897f4afbaa4b3237bfa16fd0ba6df7a253ce3bfc23bfa181fb24f6a3f5fd5f21863566b25e4d02299748567988565f22f9f)
(pk 9 29 0x379d1b5253a33571df7baf59647c276d4d7df49053ae7b73408cf75a50e167abe1a3936a6f349ca147b71ab8a9bac7176241473bf3e7377d3b1f55b83345349efc9d58fbdfdaeab4a81ce4c3e4a8b9316cebb322f5ee94096562fbcfe1f1ec4b33a78a53856ef75be15957c98ffa2eac110a794f0b2c83eab7f08df8d382a768baf7ca772641e8acf33a97dd5edd953bee617a57e85dfe71d7e862c4626f3f6c965a85257d1502251753cf7c11f34cc74f852ed7ea249e15cb2bea7ea1151c51ba93c5d10857eb0c7fffd56e11c742fd42d4eafbdc15cb3f7adde596bbf4eda727a1726c511d671a9bd0b118bc2a920df59c8edba79ec0737eb9ae149db94ff408ff433adf6b19e9538e6f2157cb13fc6d40ba9a8f9fa2e0223daa0dee0a3fd9146ccabe433f562a5174b3ae42c52bf1ffd4d12f11442fef63f94f5dda4fb2c68a0fadfe64e97339baa162fd10ef7ff247f689dfb221f3346470b9a8f88ec111a7617069abadd47f1f5915887af9c2678342e47237757e2246ab913d4bee5d38ca905062e93db77dee6959b))
(br 72
(pk 8 25 0x154e5195750697d8892625c7348b7ac47afa52bdf22334804e29f6795c3b255eeb3ba7586552d957d0681175fa4a8762d1f3af5c054706d384f470d1b519868292a814511d5fc113ed5fe16354cf6eb042fea312293d5f171cfe3cec47b9eeb714e365fa8ead8b950edba45053fc8ed77f028353b228767f75b588a11a3dcf7b87ccc7e03eb4ab8ff11b462ba39aed43ff4baeac08d9eb1fe2eea59754cf244b062c63c17f48ca98924b417dd05f040d4557c4bfa06b9d1251057e95e8f2aa1532a9745a8e24a3829991e45d7195116bb04ff7f1c76b3b9b)
(br 59
(pk 7 19 0x7fee74b5f607c1305ffdf90f39389a70bc885ebf1fb0779f82fd71582b7feeb71d8e388bc36e088b8e6bc48ffdcf705782a276bbe56f8a322b9d991757ec357ca33e71c663106727df44e3f52fc15e0adaf48c4313f0c7ff0cc89efa2ea5f9123bd9e0b9d677c73a8ffac891107d34afdba3f227ef1320b918ccbf67869ffd7d5e77dcd7e6385)
(br 85
(pk 6 17 0x57d3d6d75834abea9643497bbf5c7337cb22b7439efc733c58f267be0b0c5d4a7fed248ab3bdd66a965c44ed5e92aad4c12c75c23f2621abc2349ace2f475fa655248ad77f)
(br 46
(pk 9 26 0x178667c95fe7a9c3e9cdfea7c9944692e939fae03a11fa249ffbc1a48dde30d38cd1217a1e399303ebade939abb45df1f982ff2fc8ada2171beba87a41ce171cbd779ef3fabe472ffad9e71cf4b3d242eab2b98245d57eaf15cea9712bf24cd5e9213486b7d4f95ea777c428ecf304457e42d7353f13275468892dfbe88624eb2facebab1f783d7de513fc71133c7e89409fe0bb9b9eb26b362b83b5c83af86167a52595eaf7415e4fae781c994b532dd19a9ed6f8ea336e97b3cab12f4869c71ca178ff34b7de7ca5187ade906895ac1f7f3efa6d738ede3feafdc924364af6b856d149112f44a993efc107d6e80f5f2ba0c49578875d3fc713ff7d592c93532fe6b9d6c914febf6834b7a55f07df715f4be3b93e6732cc977c8ec11ca9e25fbc9b4512d14af833997422d62be071f7f12eb936d4476f11eae5be4789f06453f9a88b24e7ab7f8a7d52e9c6c48f559aeaa1d93ca23f71dcd4cafaabeb0cdcaf4ba9cc5d5f00a0c6aff23)
(br 104
(pk 4 6 0x317b80fd55f199fe23)
(br 33
(pk 9 23 0x2515c3f063f5285307ef2063c4255b35f1553d67dc4f98a754530e495423248ade68b58969c57aaa99497e99522bf964afac525a3ae4db937694f5f394949e1deb2d149e6593add4cf4f731ff245771f5cbed7c6f1f2beeb110ad64e5654e4e76d4679c74a6ba153adaea05578cf6a0d12d1ebe4a9af1e72847752bf8ed9835bc0a4625f70cacd9ca2337b49d48e655ccd4dee249737ea055f59478b88eaf8c67fd2b29fb3c30294fe6add6ba6729ac45596d735654bf45037997e6a4f73427306d392d65ce7c0dc113eb8e0d3138eeb7fe3130d3233cbee2470f1c7ea7d43bfd7aceb729fe8eb37dffa1cd2e7aef7a51e0d578945973071f3553257a3d3f5f1fed7379afcd1e37cf8c5fae4c5c7f279af2d4ca7c4f452503bd3ff4d7a730c5b2497cc64c7fd467a24351de5)
(pk 8 21 0x2835e907237e4dfee06c747f82999c73facfe8886a3f496233d7188d6f4cb1bdeee4dae4f77d5cd442714bdee7bf559cf7e724c22ffd66cd0e615f5ba96317e835d6fbd1e6b359d846f59dfea7577f8e362e4c68a9f7c87dc1b130bca34e0977a6de97c9ab2ab157e2d19abc0a46276d28f356e89f766336b82d7c73f614ea752feb7feed0b4aee74e73e72263ac15f83632c1b175fe8c4662357e9906c4d64ad72379a4abeb2bf9f))))))))
(br 100
(pk 9 29 0xae19ce16eaba65915f942dc2f0d2bd4dce06eea4be45373678501becf7102f59440a728475cb22758043e8353b04461f661cc6837ff0895d84454b6e95c97a56bbc84e4e132a173fc140ac3ee231ac9e08abbadc8fb25e097eb325bd846a22b979cf6eb3c5f8ac2954b3269c920ac16888f9862aa710fbff22b9bad081f57759fe18850b82ee275cb068e6450acf3ad2cdb48b247cb530a9f2898582477dfd2a64290a8d60b438cf232bce5c17fecc2a6512cfba3a3994725ae33c28cf7218db4840533dcfe73602f3711ee14349d91259ffb5dbbcf050ac2a6102c454c841ab6a399872b34b4685bbddff9e53de17550697db2633d5e612ba7afa8ed4695eeb220a5927a2964152f99ce73c8f3e3915854d687a139a5f508b9e51213aabc97ee3fcec433fba49054ecf6ea6b73331441698666b5502bf94e4acace599d9e2688b98f1c23815a3cb13242f4a1f9e0d11119843944c9175eb1dafeb3a49c2a74b75e3b5)
(br 115
(pk 7 21 0x60f302dd42a0ab6b667bcfe1dc57d5e493be66ac3f631c7788355ae726864eceae60aabdf3f93cba7ff7e60fc803e0d7c62bf279dfeafd276cc854b3397518b1d09b35f828d356432cd1a734e75d1)
(br 64
(pk 5 15 0xcc8bbcdc559d0628c2b70ac021738a3d7efd49)
(br 106
(pk 9 27 0x1062f1c9fb93fc7cc81a3fcce7d467d9d1eb2b157e156b9992ce0e6dd1d06156b9add142b5f8d1d9aa313f5ec75477ca9daeb27b5fc91afc755354f91ce3b3d5f4f3048c759287ac91cf90fbdebf5613f32d749750f8778d0aafa056f99163d63c71f9ba854f68a8788456226a81c9e859ef057ec711c92e6154e76df8157e692324828468506f953afc6133dd01d477e9a87cfc0e88dfa3319ff940a26f9ca6a16ebbe778747e39457e55de57a346215374a3d6721b5b85b86e9b1446498b4ea6273127287c95816ac67b993f04054ff1c1c236e9103a7281d929d2f97e81dea32085b895b05ce2d4fada1f3741d57ee076faff3322c869785e9e66509df8f2adf889f9becf7118d24d58d158f510b9ba85eb0fc05e7c7117ba99127a944f7ff90e0aeb0605a704985e39453ebebadeeea762ffc1c61c101dd1df83febab0dd0761afd3)
(pk 9 24 0xa653d74f8c407e992bcdb71b567188ec43da733fc93045215fccc7346b3a67538d7e527ff0bad7fd5f8588b91a142b5fb6e473988a7c1dfaff05efe7f9b0a45617d386d4f144d12f923debe966a9be6254b12e8822a450d4e247175feab77ca657a9f286015c582af15e8601538862b30e4917ff6137f2435593f6e1623e45174cc8bb83cf930d733ae7c9d8a4b37cf9175aee4c8a930f1634ed1258ad87628f915b8c7f5ce3fc7f9df53e648a0abf4fa7f14ed1754105a65629d44ac36e0abc3557974d12ce822a49055f915f22e2c48e15b46ac860dad75efb07d36c36561de15b8b366744759b0fa1162ac4ba46a5a1983ce144522b7263fff46659361bada933bf4e7a3f2d7639b70afcdfa92e2a6cfed190d6738d9199c158a4f3527d768e2314222e89fe278ace6b32467dfcfd535d24b122b04d4298f)))))))
(br 161
(br 158
(pk 8 33 0x5f6a6ea1d20ea1633532e4dae05a74b0cb377c33a1de92bdba9f1468d39e332984ea234bbfcf43ba90fb335b995c7c751f171454de259708662f6596bf21208c773250cc9698c37363b2bd207f71448c43afacbb65fa5b3c656a225b1d7e5a859342f9687a7dd4335142efb17eaef783370a126b3ce60e349c2230399eb2aa4bf232ed9b6f92164eec4694d3592b6dee437785e2ccb9a31d450b4590ba934b12d6df7ceb4eacf911f7783b668725b594407db7bcb88675beef9570b00cd0af35cecb3272baa990945b31ee3fb62bb547a5c4693)
(br 172
(pk 9 26 0xab27d161f9a6788d7d01eda3fcb8952677e985e442cc5efe330388bd8cccb6eb5f98d53390c935b5671a8f85ededb8ba0adec6d2fb310cf3dd38dbcc4f3b89baef7228eeb32e174645237b597787feec3906022642a41b46411661dc4475581d9e3fd0c198061cbea19a9a320aac4c87ec8e3e0050fdc37bfc8c7651dd35b9926a6657561f0ffba66cb74b93e8995323884ea270a5f66f977c89232cabc0767906bea10cf89475de0f85114a1928b3b2879cccdf225f4fb8fe4a385fee6ab1fc9922f0c7f499eea8c8957896fa8d1191c8ffe4b11d77a2cd9838fbe484e7dd6188dd4effb89c27c7d33c386727c9c88ca5168c275f5044be90881d19c3a5a9911c481f077b9932392cb83ecf0299625f49b3111992877277c83e0f0e4b68c4646fb9341f4be71de30ec54739d9e27d7bcb83e4715d5d5)
(br 162
(pk 8 26 0x5b4479a661f6cddf39ddf35b32dd439c21744ab9bad23931199b9c3e0bc4a7daede1bc96da6542f3644fc956851edd3fd670bda8990f929ac2a57bd35617b9fb30cd950b70bc5ce14483658d4571fbe93638b79fff3006682e858637f3934c49496d6f605c33ab7cb9abac9fcc28f250690baa4c18c48c26d356ce5c9ad77377c7759cf6697cba33faae99655696357b35fe5c98c9db4d231e6c935323c5e5536b0caaff311feaaea9b0ca9be5fc9b9f07)
(br 166
(pk 8 25 0x23496e661bf0953899a58fe1c96d19a4bef3cfbc5c61f48f0868ff4c8d51f42693b530a525c1849c69c7a8aeffd4c32ab21a2d0f5941baacf958699b28d535a2f9b9d0f358764580944e53d9268773c941d3547bd23da09164144a1e8fa46f55b40d71368ae45cb75439ef19b9f1d1ad55647fa2ead1e85bd24219c485c4cb9e0d15d84b6a53760d7d0043ee5afa6a8f2512db469712daf79115c9e967b553f31)
(pk 9 31 0x2670778fcdaef1f89b1f13abc7147d73c149fddb2c7387b68ab2c4e81279151d756e83fcdaf0626f9856f622e5968863fcb8f0f706947b4b5b6fc972e2bc6b4a933a92eca0c93ab2fa3329cb25e1e4b4a7547d12a6ecfa4e722c3f9b55f287a16f7479ac836cec8daccb98f85c1d2abfc9ade1526a29cc2b471b397da4ce5a41d8a07e07738b668f89dcddafe3fa7a3cd623eb8e741b5e68621991f49a62891793efb1f95f2df26e3d96e7bdf271074368c4deff4a868e691e3e7122fb53e897383ad457fb9113f66b638efa2cff1f90d1e05bff3fed33962cc83e2a2e936c5313be3bb37d3c1dec54765611f36c8ee8b0cb511443ab3e59354383a8b2292a4731cec477ef944d312d2af30ca98b5d58555585cd72c7cf79041847fbfcec7d38bff5f81c9655c6b9c88e3ee55b1d13d45783a591f4387fc3ee85b8d6860fbf817fff17361931fe64d27b510caf595599373cd7b49bee93135ae7fb2b22962019b02d3e41235a9c51e430a88d9b7f5591ab393b0c2d317b864d6e77b57)))))
(br 158
(pk 9 26 0x1567caaeca9cdd07d165c4d450593c975ff51665d4fc70257647d0d16727cc3235c959a26d380ec2db71c40fe87d7d5fa12670ff37ba5165082acecc8fb02ce42ae716105ef352cadf6e82b8ae64aab5fc99c0ef74b13bf5958fb3902dcd3cf703e93ab5e227a2dae7f59c5890d973ab08649350e5c0a960507ea594919a63f92d33f83fb765724b324d5559ace130b99ccb4a7ba490e93c82738b12c7bbea221fdc8f512bde92399e696e93c4f7376cb376994d860b0972fb243843871f424fe38e473ba95374e6cb7f3e27c3ecf0b834d486477b99526558e67dcca2ae0866f2ae6574188f42beaca56ed5bacef4985ba3ec69e68da65f92509fcd526f720d2c431657330876d449a0ea79ee973eea5325e3918420aab13bbeb145a174ec664bbaa9bbe97359be21878e3a19f39b2059449d926cad55b717467cb91e17e39d699c7513a805c3a13adf95c7cbf21329445d9f10b6c95c72d12f3b10cfc592e96a6499cb5924d53fd0b49294934bb93174bfaa8b3c5ac4a855169b5901d297f3555b69e29fe8a35656f99be8fa149cafc7da1e78ba84ed638fffa62d9c6b4f7141f927eb54d884d754cdf8b7f31)
(br 171
(pk 0 0 0x0)
(br 179
(br 126
(pk 9 23 0x1786462948a19b3c0e819a758a95cb6a9c52367d6d6759ac29360ca67bf585324739a87856a637b58c47c9ad11dc598c8c415b8a81de953d54a1f6895dba708cc7e7275b503adaa77a5cd62759d7343ff75322353a30a4ca42b39ac15289f5443ccb69e12bb854e83510a37dab4c7758637e15a9cb14c8bc7d06e6264cf119a8c41470917a5bbc71ec5ce3b8c49a314b6e9e2b6ace6d26acc290ac6bd126d31160445689c856b1248acb88a2db355ad16a149265c32070ec2a438f12ccf9725732cc22147708d52b6fc1f833ad3497928d53b9979cd25c802934c36a4a5c6faa179de36e49a8cd502430b89d3b2ab78c8232f1f64270a23222e8b6e2355672aa7a3d3b568ffb6b532ce8f9a53e64b310bc452cd468e8c4a28f5b60c39224a90d3bc315153237f)
(br 141
(pk 8 25 0x474d4987d2dd7c708b2ddd6caafc6d8ccb7e48f0a6d9cff248a8b3c70a506ccb6cba4de8d5aa649057ff0c8619b9920cbae718a5d59244f9584156face1488e23d583ede9614ac9678f34a75afe1bf8e4a49ffd95852b24d426a2e8deaf4e26a51c74a455a7bc1f7f7c2a6177468a3ac9757344eb103e317f24d124571c2a6a3b0bee6c315b694a2a671c04416a0ab846f354981d6dd5a5a79b607d5a7f2addffb11b22e92a9dc73568a9b3299c2e473fc86ab9a4597)
(pk 9 30 0x478c27bffe94116cfad120acc5474b31e4ac7bd9ea30964a09fa72aa64c82cf2b61e7eb9e88fda79929929941c5f6976c3d8d32cc64aa2e1d87bafc66db03a62ace67ffe95ccfe2e8662c63d3145467e6436a4d2c4a7eaa9e53afdaca7572c9df7460733cf798ad9804cf578cf4505b20533eac22d977c7e5119a9efb11799fc67e64be91167ffdb418cf974c33d0aadc014c51db6e33d6d0f8ba58a48fdfe148f7a7aa27d579a2fa53cb238f8340b6d73926259ef34945d34c1fbe936141d0a5543b5de49b9facae8629c820eadbee7bc0e55927b624d0cef9f9efcf2bee839678cf6c2dcaef74b139c217068e7d2468c944bef5afcc246911f919ba192bc5e724b220a23cbb456de38a2e7174c73901da2e72895fffbd22becc7e28c483e1a420a3b8cf230a3ab70934b1ebecb14ec7e579ff8e71c897d1942cb8c70dae7856e78557ff81ce541a1eef994a23f1105b68c7d112398e6f41b3299fff2ad25061f42510ce17565fc19ceeb3ed865dda67fe5159cca37d35991257346ac0e4a8fca203df49414abdb02b769a0ce513e9119e469e0fa9cb31)))
(br 141
(pk 7 23 0x2b7dc7f220aa64a8852672074c51683e5e3bdace92814d2491288fb2cd1bf249bec1fba6497bcb24c74922956a51bd7da9a78224fb35f62ae4d2489c5f56c8a3ae39971eeac516a6e88876ffc074b2cdba978755a992689375378e45144fb2fde6f814cdb3842fef63d969564aa987c29113da088a3e6a91addb)
(pk 9 23 0xa38d1699e7b2ada49d32e1ac9c0e3e55204db22059755cd25d37958d4e79c8ff30cd9269ed5686251a49a944bcf8e03b464de568e8bf9ad4db510952e349e331f651656bf396dc901696863d88931dfb807e3984163ce38cdeedb397b1a51a1060d16d99fcd3368f36d1cd4a2433dfff4c3511bed5ce3bdc87a60a054702fc88f959f9df6ec6c3f8e8373db33be6b32a5196f48159e4aada257b2369c924acb939ed443dee3e7b2cc3df1e98f6cf333dc1c1564c3966cac9cb33b39238281cdde39c76785111efcb3d934469ed9ee1b107e59a7d3e572672789baf7a9ac85f981fffeaa22070c853243ed9be4761ead4b90f1f59db0164b4924f7db1fbd9cdc9b6d5d8846906677b911abd9c9779a85c7d5c228121229bd6d115a2956443ae116a46d6a58228f4ec0b0fafd5a2f9a56f7da37ec43cde1f224225456eb69cc58fe4f5955b383b6e816f7a606ab5e27b9b71)))))))
(br 205
(br 161
(br 162
(br 185
(pk 7 20 0x225d7f8526faacdf1e5e63fece559eb58aa6b385d40b3c8055e58d6f9312fb17f68ff89aa6b02cf45d1eeb9c23080a768744b9e0d23235d52c02dd3ff4681c07ebb344b9e0dcb708aee70a1cd69d9bcaf6cdba961991bb5133a03a5cf844bed5c6b014f88cff5dcf29308bce9ada3575738c5f7aee14a5a9bb53e8997)
(br 229
(pk 7 18 0x5c8abf385c8555c611ed7a4d6c2af8c52c2ba3d848db66d87b96e7fe59c69646425f6443db79eeb957beaf8f2b3b52be471f2cad8cbd58f2e60cd52cf4effce7becd6b247acef462aff3ced53b0c34db08d53d71b5eed35f98f55df26b7972ee0b47885ac6ae6db9f07)
(pk 9 27 0x13ed98abe776afb2508eba7d4d4e2343e345e6bcf4793ec0b7182ec7d5852f7a7d4ec306b9c5d5592ae36f0f9db2e038f76e94e33d47d25a28ae5ef630d3ea743c84443b7192cf76edbe5189e5648f9717b5d622b8d9bdcb426a9b35586c445e9e63fe55d56e8bc0e315f69777fa89796a64baa878bdd40f5f27c5703eb8d5e82b65c6317326d26b69874c6bd41f7c9148205ace153ca9b5cf42eee9276315375971ccb4892973c8c9b3d3ca5d670c863ce231ee9abe3dea6ba287cd63cd7aaa1cafab987bf7d1c75615eac89b3962f2fa1a4b83ed9f7a3cf2abee7b5c629f1ed4e59ce9ca6fbd952ee5a2f77db60d03c48c36f03aac4637f50aa9c57e3f5c30b8cf31ef5b657eab9b5857e7750c72bdbac22d7cced094ef6bc961ad990a9d124b9f39e8f44f69672bd3226bedb17d806aeafa12d9909c27388e5bb758447ab809bcfbe5a767387d13273ebcaff7ce70d6da392c02fe1572bdceeaef92dff2106f8676c44b57d987b16fb5beea7c116e96e92ddf975e538af3e237fed9f3c230e2b8eeac67)))
(br 166
(pk 8 20 0x71b8f0eabd30bd8ae9e3df68f4947ce1262bd5a744635a827a6e3af97e8d311a434e7e7844dd19d5ed882a203f8dab2bbfe47d57d06bf11ea7515da5f78fca6971966eb5666e7abf2cdb2af557c857ec34b6b3e117f86e76977cf16bd097689f4dd5b64b51710cc2bcd8fd6735d0e2e798d08b88afcf2349f7a913e906651a6c864a6ae7cb1d4a30d12a0f6f98a2db9aca7cdcf6d)
(br 158
(pk 8 27 0x87cc57aa6a06b39142e310c8551e275525167e6a7478c6ac276b1951a9336f0f77d2e518a72cfb0a3db1e50479c3087e6db0cb0d5dda5e20a88aedd2cd2e49a745ec303a5affa8e6f996737c838c5df4bacec312f0db7ca2e6d643efa8712ed9b649affa955cd7e7349816270c8542f732ac6d59f2f2b3a766adb57531f15be56ec4a5cb31f6e338d08d4b33ad9a5de42bfc9295ebeb752e438fa3e67596fcc1a55eabbe972f2adcd2e064b1cf8e77b455fcbd227169ac7db66653c85205fc22adad260d7f2e6dd894bbe1a72aa79c642892519752276cdd7c99544abbf9f)
(br 214
(pk 6 24 0xf905fdf27d963e8d3febbcf7aba8481c151c4524b74485aa2e717913672e6524d6d25aca5c93dd0bd047146e18cf6d1eeabf)
(br 153
(pk 4 13 0x7a07217cb9cc2e35f8fc669d0a8c4ab6b)
(br 152
(pk 8 30 0x4373c5aefbff009ca46a3daa7634bfe35ed1adb7c66e8b8f6b3212779d86bf4b94469223ff7d0fba8c5e938a76fb0b732a35d8a789566715e748de9527d15fbe0fa317c90bab9cf2511ec55576bcde1ffcb9caaf2b3cf9f6db8c0b74718a3d644ee317da39a95aab956b1f07f0c0d8ed95db7d1a3f0a9115c7914b9d64f45d4e58db9d829970e47a0c9538889ca01279143e6af48c4e7c3a7565d48e823583ed9cf92d4f6c7e413feed1165)
(br 178
(br 126
(pk 8 20 0x11b36cae7a1d99275e9ff25423ae2d1a3e6a6965de3c8f20aced64e9e9adae68d36efa187f9860f3a0e8bdf7a768727699932ef1e4bdd23d3b53ef9ff194a70ec2d4e36180f54d9f373a34bf0e8b1831ff579af3b38c22c31e73a63d173e5adecd71ede9624a914866f77c3cbd1b6abaa9ac9da9e4e1acce832fdbd6773955154eb20b8cbb42a3fc0c6b9916a9a3cd63e5311db)
(pk 9 22 0x9f44f3ca6f9d0f06c5aef5ec55e4abaa58a1e5568c0abcd939d360e8f2d53c7b5f82c4f1feab37d54e959018a428d64f60e347b1879d0f53bff71829ab67196f560ef52ce22d54d978f5568320ec8cc8d8f0cb7ee3448b44ee76eb53fe352fbbfe78bc32d555f5410df2d36550ac06b2b39a8f641cea992736798d11d0c7955bf31ce5b9dba4344ed85c8a2e85ddb98eab2efce2c456a7aa550bd94ec1682df2ade6c290cc7e6d3ca2df1a39d9df6f1fd80daf339d313bea92a6a32cd1e9b37b9fd4ab739bd9be56f8568f16a9bb53679cc9566a368a8ab03419dfaa23b62adb6174d9ad52ac1ace7b53168549c036d9551cde6a2d47956c8c8f93a35ab6d8f2f63b6240ee37aef85e024b3f00f9ced77c9c4b7a323ddf60ca78f7a8698d1149b13ac43e58a2f2d1d252d43fd062ece905e957b661bd86dd7ab3e0ba3e73c64174dae6f9726a759dc72c9f7a08f2c3f7d8cc1d2d1eb9f6f83e2a3d4108e3e893ddb6b))
(pk 7 19 0x44bbe3f2dc6ea073be3bc14cbb754c618fd59babea092c3bcf29ef61baa981dba97711ce2887df242f85133f545655a780e890ac9e19cb36cccb0f20d2e49aada302909e0ddf8717884b8bca4bab34689223c89f4a2a7b313904d1a1ef49267bd09449ff32afaeb1a33))))))))
(br 133
(br 143
(pk 7 22 0x7ff2ae01b53c95e638bacca76a615378af16ae9c77a4f27f5c7b64940ce44eff3a9c035124c0b4c93d45117ee8ae711de2bb8e7ce34fdb1bcaa9b2790cf8fc2a032cbd2bc958c7a7b496bb6e2f21110f94e06c3052538c7859912b86af74e018f9e4b16c94f994edb66308b7a2cf47b9f15d26cf)
(br 139
(pk 7 29 0x1c724c242784b30a5cbe54ce382ce39381fa52540f24cd7ec3f396bdf294acb3db986ae408f94da925bc2771dc6579f163555d2baeb2ba28875638e0b394f81d38545d04b248a570b8762755a73e67ddf21a76ab3796636b59e5ae23)
(br 152
(pk 6 21 0x105036457ce21f94cedbba9655da2a71fd51eb19d71e2540c92a7d729d671687dc687966a2b6a9954aaf3160190db6d76b1b62b4f)
(br 158
(pk 7 21 0x1568a2291f2529f354dbb5de477ec575b2750ce0749539476c13d923e4bd00756232cca253cfb8f3b06d8fa618e04a324ca9acf091be4ae788d74e11edccf2cc430f1e564c6a605cfc68d64be3b0cf29f2b966169e5623bc5342e3a598ee30a4a7314f12c48abf66ce7caed7178aca771806d658d9c576da9d3e6ae3a2c4ad50dadbd94f)
(pk 9 28 0xcd79560682276b9c6e50f4a566f2cc7b3e2171e58f5f2f16b15beb117894930f556bbe4de22cfedc87a59ccd875ebd2a789ed44f46ed80631867ef8d0f92599e24f24a1a7caea249b2a619edb65aa68cff139af434ecd4698a58b6ecca28bd1a159e8f44630c0eaa9c4a9a87d629acc6e23588d9e1f87edb112fbaf05614f7aca7dd039f7817ac8c2375c3c31f6ecf4b24236d945df31c19867fa1e7af20fcc99952924cf1988918f5c40ebf627162ae432cc2b8f19e15b784746f5a9c2e01139bc9535a3c5d2b91aeb2324cf29e0ca6392ffc4c8cc452cc7d236e81c7e0a9496e570daf4ffdb3c934e6f3cd31acf445254a24f1180586499ed501863aa7a962eb74a2954d073e2376d2c440e5777c8a652acf90c0be95384aa679163998d17a7d4e7893c8a4a857d624c693ddf538f49e5e49ccf3c9f0ac528f235c69f3c9e2d7560a8db923e4a9ca43126f42e791caedc9cc630f6d77cd97edbc8d4f07db67285e0c3d3cf592a789269f6de3c49cec1199e94b34fd306d921f3cb66d4790a58615c8e4a9a3cd6aecf5)))))
(br 126
(br 143
(pk 9 27 0x1ec433e493b43b2547e5ae4f9a98d53cd74f9677b3181dc9b3203169cbb44ce7b3de3dc9e39bf987f4c4aa7d39cec87ee731a6d7d9bc141a33397ca9851a759718289c5ebf199cb9cf2f9578b13f5533b9337a3d665c3f2bafce5cea679ea3d8a954e31199c9bb2e777ca24f531acbb987ec617b475a110aa2dd58754294790cae15419bd3add1993cd48a2d2149116867dcc07c727c1cda4a133b75c81a1e794fb95067ea4688f384454978617f69667649a638d542ac337ac917577d2e9fad25a1dbad76c0f9cf86bf5f41add1fac8cc16a954d7ad25b52253f339ec69d27414c617030d49e98dbaa03ed08c79c776ba88e14c6221f97ae8ae29e4c68ff4bdf85a3bc15be8f73397eeb4db6655af23ef4b64ad8b4ecb22d0b5953cb75cf494f95d3b6f0f7362d019feeae70aaca0516979d1bd3e795693e972e9d9ec5c1b53bb256cd85cff37c78dfcc8d2765a3cae848c37ed9ab46122db6acf)
(br 146
(br 119
(pk 6 21 0x26ea9b4ae3f19a762d396dd4d15cd64e527cf17fa48ed6f15345acb1408d71e3cd749b07)
(br 162
(pk 7 19 0x17ecff92f4ca9e24568904de2c62c849b01fa9368a1502b798caf1622ed1769a34f54ea35927a62188df24b4dbdfb4bc94d8cc5190afc82149e4f1169bd663c9b32a453deb86d1fdb53d0191d2503ccea796b)
(pk 9 35 0x2bc99f16a3db3349ff5f4c60343c2a85a991cca3f27e588d4db5b8ff8e0fb537b448d73aa73654aaf12292c674783f3b1ea5a3d397ec5a8b4a59beefb740b17b98526ce6f509579c929f3681f21d3b58341069c2b018be498ea6426a01e7f9aab9c2bd4e66639cd6abc7229083466ea15bf11ad2859a91d7d06b748d0a966543a9bab9c8856ff1cb132a127fd7d069a47e3305211173bb70cbf211b45aa6ea40c9736bbc9255493d42a331105719880e886e717e3b66d7a76730a21cb8c2d4e7e787c964b92b2517377dcea6c343cffafa0a85b281488340a6631f50d659fd746b3d1b58658908fc662f051110f3044b47d92798f70caad4820da727f5c2af6492540b474f10ed3b5339169eb5caa2d9b124e5d47f99bc9b216de81791cf540b4fa3ad7219e5368a1b63da239ede8143c931e491f39b46d63ef0fd5219c9b79ea6d1ed4479ac968a054dd4aad69b4ed0435666a9ad64ded715136f45a413532a456b95799f23e73d79acf62205ed8a9d83e6a78837c45bce3e77beb)))
(br 152
(pk 8 23 0x437c9ff56b0d64bf64f2d4d0eb6a5c6525d1c7c9f1680e7ddf7e506cb3fd0eb3b9888bcda3be7a0396d411ab7d27cf2971f9c88ee827966659475cc29d52e6b01a994e158554c07245a727a558721fae0d1a33c957ef0a50f2a8547d4e59aeaa960d3d4bb18be8fd910227b15ce2d019cad9358feb38c425e9f419a854a2a7568f79f6899d7782b74668fe390a993f2492f45a62045d724864cf4ef86a8ebab64b3019d7cc758fc3b951e4454de84751e67535b5093fe33590fb53be23d4eb2fb61395b2db6a615590b9e2515b50e63734f)
(br 179
(pk 9 32 0xa4a4464f732292b0dafeb2173cb4a5ffb5e16ecdf069ff61b8ef49c24b932054b6793e0e75ed978142b7bc5731a16db33fbe8336c4b99ef2c7ba71c46070551157ad2d8607189ac9e831e48ccb7d2778e7a242154dbff253fce1132076d9ff71d5a5ec3358c47c9637b19984e0fb57f5b8e0d07d3281c884e21e8e4ae665eb1181cae1f3fdaf15efa5138fba3311ea315c074ce334452468347e85867618feefb02f593e9ca6522758eceb39df46b571f19eeb5f5e93fe72d1569cae79d7afffc721f53b455a457c2e64f019e4a67af8e6d91d2333d4ed1aa19ec322968d3fee7995b607d0a42d119b843f19f65f09676d4c03eb24b0da33acbceb03aadf4223eef9b7bb2e11994ae227518bc0c0e5385511fb36631f1dcc8a157381cae3f75b8db6336e8570a4611a89b35f49e7961afe7c6b5995a033da6c72a93e1ff5979d62223721ca6d1a63f5819553c7fe5f5a3959afcaa2203a71ccbf4401f5ba314679395066f3c48ae768ab439922b1e2192afcded637aa99e1fa5119ad2a199ff919666503a0c97e3a7f0c4a6b551af9e9f19a0cff81dc71f13e984467f1d3e11233161)
(pk 9 26 0x13cfa5b6c4e6a971158937aec34795b673922fb54cccc08b46defdbec4d5164fa8b0c0c81d106564cbb6cae7fda2d8624f5cf95488b5d1adaa6f49214b44165520a7c7e72ed16be56d68be1664aa9e840bd50face8f21bc48b15eab449e335b445b6a6b3a28f84953e105aca7c0c036dd556b44177a550fa4cce3fd5adb37a9a676a2575d6de612f300a7c8297204953fd2f2451807b759c259799c3903e4c4e083cac9326bf24b6e96bf2d4784e8f0109d952fdbfe3778ff78e4cce3b7925d60e4085cdecf357a49aa09e4a5cfedb732a25169fe8f4ce8a14886271f64aad6cdb75893e7582c1c456f1eacf56c50b47e71d1c33a768f56f7c1393e0792f4eba69d87c2d6f0a554eb45351fdc79035b362c5497aaa1624e7cafb122abbd90233cde4b248aaad73fb0a46553ceb33c67cfa1e8e114b658819f18a22ca563de4c93cce4cbbf8f6c399f2af26dbef87a22a387cb486aab313ff29645115cf5e23acd3b0bb451e06198b496d1a1c3efbd1ef16b)))))
(br 119
(br 106
(pk 7 20 0x71d56c755739ac61d78153f5a84f59d71275b491a9f71e58c49f4693f4f4c97da35db453c6ed8e39175df9c735fd6e70a8386bfacfa16a714504140e02f8eed6d957cce68b5f24e88fcccb9358d762933b47aa1fd6b23376bf46224bf4857ee3d78cc62579bc549f37cd9b77f9cc2b4ce3856be55a671becb982a8a639a9b74cf546bd7056991ce9db77)
(pk 9 30 0x3cd56f71b93169562d67229556257ecb44afd68de8b150c54d8c797f8a3338a33609d5d260ad57a8318b68863da55159b65a0af5d36071f91258569f1f81d9957f993e56d7efced09dd429b27f876eea7ebe0598484de22623fab0daaaa69fbb8d4edab8f5b468a1c45549cd1863113547aac5684a1c154c2adebf3ad956f5863315302a9d694f9ceae4afaaa16b39c90b9b9cff378ac78f688b165522b6918236f47bac9fd16dadae6d76b2fc8a9b42caf175d6e4c0b8c51659d52adf83466858882ba82beb3939badd46623a23cdb5bc8b18ba8a9af4c9f45b327fd9fd944826a422d43d771368e6bae6df993e5d004d64a07b49b5882e6f49ab0dfc9b580a2242bf4750b7575a9bd2d138c549f68cea6d188cd6d6f40a6c469504663643fe872322ddae62ea9bf4d444b15b14091537d6d1074823f4481d5f728456f3555bf55f188ba58a0564f18f9d1adaeafa6cd55a8b5359db6e6ed24d5a7))
(br 105
(br 143
(pk 7 24 0x21c4f5d962f28aaa6725506ad42cae599669c31df83aac43db2cb3c660a221527c7b11679847e9459a1d869f10fbbc7145567e1fa9eba1fcb39a7cbc05dddb1669f6381924e3979669f1ed8e4dc3a9d650f29d44879ecaeaaf49f76bc82f9f5f807f3fa3f199a73df39d)
(pk 9 26 0x27e9cbf53dfb5311884572436968a6a21481b3ab45fb2b69ea90d15ce55abed14188d5bcc235fb25216b1e986adf6d8b497149acdead59d4e1e7b2abc806a67b178fccce66b4b1f91255d6013de5798ea699c0cf42a6f4189c8a8f59d54f2230acf6ae7322fe94e9758a4245726e75685403e679b2438f0cf9ef3fe5f9efe8f7f7c6621df4ed0a574ce5982a159be9b930aef24119bf54c9792951cbb4fd9f68b93057397886b159c925a4955a712f4e20a542a172c415df4ce0600a4d90e38185d9f47394c99da2b14658acf308857075d0f2de114d180d4efdec7bef8f69557cb126c03e724b2a642454a0dae4e9fe86af72eb1416c9cc9629bc5443a20cceb784ae4265401fd1fdfbd066afb6f88cd456e4d0f2cca276a1e579f3fb665a21496221c3aa726737259b45aca64205bacae49034db66bbc44b2ca8ccd6611f9624df38d12e9f2fdd5d1768f0fca6cae6dd5dc316909c721737cce74caade36f7ec5a6f1751e6a05a6290bd39be4f5ac87d9a79d))
(br 172
(pk 0 0 0x0)
(br 196
(pk 9 27 0x249cd3beb3caef3a5b7e486390739abac9fe3af8de92090d0b7a5988b7e71ccceb965fcf89d863d03f3bd61d87bd69daac0ed41da395c218ba8f0ff1dfe4a85705fc839e301a7facae148764a91d04e63db15647facedf930adf93990aef4296dcff1ece92ddc92e3acebb8c500e2257e34b271e8f658ccae4ab5d3845e35dcf642c32aefcb31514f3a4ffce886b3eb6a7586d11747a4e4aac87c2a6b0511ae956b262496bc8a0a22e381f9f3460a7b358068fccaed925d69ca152c9397e2b38e92629d3aa7cea62972e1391a3c96571b648ba1b5a34ce2720b75095f63c156d24caef521d872e21d51cb649662424564ff32c9774313d68624471c9c8c5764962315dccae4d64f27f8a345bf5cdc6ab3af430d390a7c46b0b5b87d7703bfe0a222bc3995e9188472d2eadab17)
(pk 8 28 0x574532e1f13c92ab792e6d478972462f6fd0a9f36713f55e48a019fb3a834be63d76b6ecc834f67fc2ab391462971593e0759c8ae7d439769ff71ceddce6bba9c297ea74189daf71d9e3b9da2ab12e9c57b973be1162ab7d89ca7b28f2bb7e4559c7b770a9293927d73bd873ed44ce854f6b3b9c8ab22b1bf45faeaae27eba15d6955f29b2ad691764e497ed478ad3469b59aa862d3329fe614493aa4e59154ec9d4b559447d98eea61ab98c62aea257d9ff27d576ead277982b0a858d3daf48f18d9c0a97fa02dda270ac1ebe0298e746272a1d7ee777d0b4b6881caee1aadd4888ebb93b25ce571b4b1751372eb5a24513f263cb27a0fc9459263c3bcc492972fda356fa5549b389fab4e552c567981df4e072bafaf6cf))))))))
(br 180
(br 146
(br 162
(br 126
(pk 8 24 0x3ef7336d77b2564b3bef9a4917738b3c979004f3549e1679b36cac4adfc1759cf2eaa6f91d87b23bd7fed118b9c842e4dd9279fcb40bdfb4ed14d73d05f1e7953926d0ea15aa7b9b78a2c490192dc29a78bd210ed1645593fb5d3b970cae4a3debfcd6e63de7a43b1c2f480b752c31ea140bf941df0e490bd3b5c788caebcd85b3b75b784ca996e98c66768cd8445ea4ee7780ebfc33ac05a17bc9b22759cd38c22d472d8bf903241ef96f91fafef37b5)
(br 119
(pk 8 26 0x1a916a7d6eadb8ba03bb6c83a550c9cdea87168bab3a2db7d1052abf8479be615396b882611879daf184edeb7191229afea11d5f41354922acec718e457258a3c7329b0e39d74b35dadd318cdd4f10a9c87795732e7895956bcee906fbf293476539de31009fe463a9c294467f7355008762eb58314878ccca9acea62d173f3cf7a98afeb118f187195b275fe56f1bc9a73fa86ded11185ef494b45be1b41da9ac9b0e159d9542f6f75735917)
(pk 9 23 0xeab21fdc3c3628d18977b2bf71bd3b7932af39ecc2a702dcca7189e94f4dd6d103806a7733fb441675f39ffb20793733ded3937ea297eeb47b6f24e4d8e45b9b5eeb2398e7a32b2e893aeda0bc7a9bc93b1282c8c63b9facd07c2e7a02e9f5eb9cdbef253ac9ed52682c93165e1958b731d80b16818f26b1e3d7205c3bdd65e7fa3dbce60ab3a988d1eeb31c5d7f23e5d931a8d7f59e50531cf6f93ad38c5fa1d8b4e49b2e5e256541d3fa768275b59d642af08b9c6bf55f169acf494ffb4258a1cedbf0191eed2c4c73580dcbbe759d6ff4c43a243cb335cc06d1533defb13c26ba73b4df2e4d0bfb5958da9b5f81c5c4d42b27a0368a9ca78798ea61de59bfc32523d3f31a6aa643d4c894fac43af1ce341c4217fcb5ffa39a1af9771791e85df3321d4e25845de6b427fce143cc2d7804f4c692dd198061d1123d7)))
(br 169
(br 126
(pk 8 26 0x13630dea69fe44229ade157391f025ddec9bc52ee864f066448e961dbef21d5066462ceb1f9f5927bef738bce48d61cd908da4738a2d7890d5d409263cf6bb8b9ae7a6f73a2cf1056ccb91e459eb0c8724c48f3d277343efe27eee5dea9fc2942c14bf6dcc3b25e6dcc4058bd3cabcea739c973ee4f73a40fc91781c15d69dac925ea68cc1d21b5c3b23f306622ca7fce131cae613fda6ceb0ea9dba076a5dc97ccb354a79b4b82ddbbd2c8a9cd0f7f1d6fd95740b40df91a5ff3906f694b32a73d1ff6e169e9bd77e6019ea99b648f4c4b202e49f622a7f23a051ee69e7d89adbc91b4d72d3fc92868b26ddc4b932e6dc8fb22e4d639647cf6494d3de66dcc795)
(pk 9 23 0x492da710914a4bbbc8e6c9066641bf98c927b7e4da0937cc6d11c7dafda93e53a131d0b288a7476f18ff946d7caffac7a8d23456115df5c0bddd09af4e53c587c9262494a3d18b5ee70a8768b4b8daaa4a1fb27f0e1218bb9c3b4d83e0615bb93591645e0c664bccddbf21053fc6826fb49653f249fbbaba0c5333d30f18c88844d856df8d4919a16e71e9140abb2909b6f472063c97a8c63b6844e7a110bf95d5d310c49d2663f34496b9451672332215039fc4deb3fa13187dd38316fda9782e493d61232fe58171e243e6d705c7e6cd78f3f2b281d4ad7a5c8d0b92c29ca76e6225fa76226647b081d4a1469a0aff24655b4931e0e82e863688c657882f5417976b8ff16a3f6e0547a769732b347f8862fcc0ea57a73cc23d68d7790cca1f0efafdc1b66c8e4d2cdde9bee6811fe9456fce90a9024b24e66a696bde94911badfec23b575994c75d2fce12173b5e7fbf71a833814a52c79d6dd1ff57318c3ee794148916422e8fb20ac9add2802b226f83a3288c9b3b537da86d0708c441502ddbf311ae31217bb79fda05f78b42a0e8bab2e68f172a9a81f6c7423d2c70adf2c7b945ce2f6f537d1625e60bd90aa5b94f))
(br 166
(pk 8 26 0xfe358c45d3fa6aca1cde73c62ea817de7f39256a795553c6bf950921efc3d016e4da9c80e76794d6aad7253f23d0ee67f7c9c854f6033d0fa13e3e1df78fb113d9eaa8749bcf2c30aa0423ae4320b5257bc08cd6aca89437d3bc3f13dc87ef90b5ea146945ae278618f3543121fb486b0f7e213fa3944d33af3c4354f1f9fcfdd71d8d4f53b72a789bcd213e6c791109e95ee328888d6e7af583f757abf11228542dd16e6aa9b378ff45a7a1c5c13f9ed4356140b9afc1be9dfae4b5f03a224f4e47fee8743b00b0c879fcfc7f0df3d3af19b0afc1f56426f9bc47bd73599da77a1ccafb8016173c93ae654fe4f4ef552583)
(br 173
(br 126
(pk 8 20 0x1af4d6a01cdba8dc98285d1ecc90cae4d75d12ab79af37b589b35aa59e6e4c03d72adc3620588ae7a201a4b924b5fc87fcda480d6700f9aee734cdb8f94f14dbd8866a6e9a8385cdf2e4d9afa28b665ccd62f1b735bac68190f9702fc249cadaf3da982e0b7bd34b4fe010190245e971ba9c8a31f61f6de37b58f6c30adcfbe69ac233e8b0fb7b96a5be40a18875d27ce699629cf59226c927f6fae6dcf69f5fb68a2d3484ea9b862d34621d92cfae256b12685eb16a18c588fb8df9039edd47ed1aa1690f9bd)
(br 182
(pk 7 21 0x1792dd0c2e5a2834ba5ebc4b8b8ba4344b75af12c392e05e1815fedd61476506f49ad11f015bc972de3d3da5cd90f0f5f9f289bcff1f6224eeef2561537d1a417a48d3f1c3cf3d23f0a1e85f282a1df9613d60750e9f2086c53b75cd8c23d17ddf90d18fd77a122e96877a40a3f4bf3daf63)
(pk 9 27 0x3e55f113852c7cd7d86421ff907c1d0f34f9f48f6580b7b1ebfa34bc96afebcf9631e8f66dcb440bd7e98aa9d2b22eb99375f209c985112c8b9ff360c4702e2f92bbbd3f9045d590ee5c512ccd8f07dacf9533e5ec5a735b48fb33405ace8b22acb9e6b9723dfcb2821d9f8729a2e7b26f4498b4cd63edbc20c93adf20536e62f8d3930a0fb2a413ad1c8b3447af935369d2af91cde4528c7a1d1f675914a2090e22495f995c31954708b7884dfcf22cd088ff98de3b162e5aabbe52d648acac5a41238762f00daa6c95993796741914ff5407148d4f744890bcb3bdf95511ba2d487dfb02cb2cf648d17abeae68a2453242f1a324ae2f9f3790b938a4c523d0cd6649bd11f6b380e9803bedf22d5dd5f4b0f585c9098d4d445ddeb44b390f4a5fbd92aa45115a8dbc3dc936ca99f8de076e8d0b6a07cc3ed0e41734b3d6bd70d40cf780b1785f35e8a3665cda26b37f5)))
(br 171
(br 126
(pk 8 27 0x1246fe6f5a251738f69a3c4b8b82f5d631ccec92622ac3df90faf0bc8ed45defc94ee838f781da3d47317b45ebafb830ebd08bdc658be46f22f703945d7acb272dd68a981cc6ae215fbd26a9b71bdd7799546f8891dce574edaf3865cd1881c5ae771bbecc86c48aa617c5b6e45ddc9ed13d886fbea82d43e621eb843e55ac6a2217418bce3a654df753f28bdc79b12bdeedd30a37dd6de68888bc52009eec657bada31645c0045e48daeb6f24dde5fb58f1e6379460ba388faeab701770cb2195eeb68802de68f50bdc91c623e358af6f5765)
(pk 9 35 0x1544227d45abac375a35fa2179f95f689493da995c0ee768cd2898e83537c2638ba41bc92ed43b6bcf6fd169ea0536e783a9d929cfd6078739bf13462572faf82497d99ab12528a1e9b7c5f378a1d98eaef312b5892e4e724d39abf3dddc5958a515dd7ed795cc73e66d6d9a878b4d67b689cf7c5fbe1a6368f7d7ce15dec3169847b72cc87a845d596ebbec34d37ddc5dd09785ff203d52b9dfe637b58b1d1d71e97e3d42d157caec39a15f18d67c8a285ae8b35baea8d7fad11628bcf22d3fda2d25a3f28d31df0b5ca26b71bd1eb8f0ce37b196fc55430f5dfdc6171a5afc624273d44d12b533354b11aa289674e89272b6dc46f1c24f7e4cd1831ab6e4daa45425157c5ebf3c94cc2656dd1e3103d912abe2b1629aababb9e402b6cd2296845562c6a8f2e9243ccd26c7915a9c9a2cff0aea995bbeead1492e88f3a564dba517b782b4596287726834d591706294f22ea2dc86ba2abcccc9ceb9349d297b757c5d6b4f))
(pk 9 26 0x177a60a6380ddf3f94efc9bcee6329e23f44bbfc69d27397856b69545e9e39a7bbfa26b15daf1e98e6a9bbf2fe244da618a7e739ecbc3ed3c34df8539df287b8c889fa31a1321fb5e6159530a80cf69ad414ca3b057b47f25708e881c7e73e553a4d65a3573adab27a5738cfdae690aeef1665285b9d6df71af24639e24336e7229bd16e3358e27afe112e8fe3e494a537d3a5c694fb88a1f3f35c17c9710eec9ee37b8b5f98af3887637a1530398ee36bc7ed46f345ae157305179c53bcd4881d653dc88b593f8c7d92f5b72adc5d72858a3248a82a3b2efae1e96db5a24f5329cd55588613f0927f4cebcde221ffb9df7fe514d9bcffb8c451263abc157302dee032f1adc8c23b0fd2915e3f72e237494c9fb280614737fd447cd7b8ea3e956c4f136e6b0212ba6f902f235396898e69439e3778e51c796b228bf9ad1aa02dee727922cd9eefe251e96f31549669ab9974aae66a3b269a91ce429432fc8a42359a2158a49fc95646a9ba65336b9b4451eb892d533ac8d79ce4cca6d53fb98a30b75c5d4ffd))))))
(br 143
(br 126
(pk 9 23 0x93b6396d8f8de1f7f9b797ccf2592700e6cb2e75a192b454ad734f07c1f5f6e543b1d20a56b335d40f93649bc64c29259eed3c6c852bf3fc2e47973acd78f92cb23e6dc83a721599b0a9265cdf34db84ac7f6c9acac2a36d9cdb46a1ed735f605ad0a95aa23f109780c8b192b7be0aa4e1832a7e338c0fdca5f0cb5f618a1de031fdfcce112ce99c8e0b0f71885e4a776fdee8d860fcb1f9994ebf215dee76eb8c7e87f53a9d667733c42f148557e7f9243ee6d6f341fb28754964ed9e0ae8c3b00b5ba629e31e4782a5a16bd964f36727f3259ad1ecf222b6296f9956dba30ec198134664c8e154c513cd7326dbc439741eb844dd3ac887f77ab845e52fdaef638fad9e4ef0d193970455d0e7fdaf069dd296f9442a335fa1ea632a27795363e4ed3ee353138e11f33637e13ad88e9329f7b749bb1e3f848c206f51a39ba4fea5754cad22f49d54422f66ecba3d372c226575b1b5)
(br 121
(pk 8 24 0xdb3e47f5bdd36aa53bdfe5e888bf7b2f05e3f7b0ec305c430bbddd5d464176bd6b733e5ca71f0daaae73de2ea6c3f1626cd9464d4505e5895b5b99e5783e029db75ca9e8fc14eb8f539a722d21a2ec897aa3b1937ba7dd6e8db727cbcdded12c7e6707c760fd31ff31954248664c8e8f25fb586aa1eefc451ed26fd3b0c1d4ef3f6a14e8e59924f91de99f2e3e63c17ad363976bdeb82f49aad76e8fcebd61fcce4ce5a5521855319)
(pk 9 28 0x4d1369dcd24cf1209850e4308a9b50c8afd6531fb2bf3f5fe470ec7a3db9cf2154d9fe1f3961ab5fb4dd45d060bde968193d568521f0a8bdee871635ec9fe47497dd2b5be8df73cd5d499d4c3f357e3d2b6c9feea7e832722dbc4d570bb6e2d1799e789bc2a9e3fc7e6a6f76b5c9e2fe6115698c0e151fa5c149f55ee1cb31876ea6a3dd54d915d66f4a41723f5d84e562c2bbd98e1c96f1178c6931e8eb2d0e5c78f33ddfe2ba5e99546f2d191bd3ca70c9b490e7eed6b90ec6f47a7b2e9bc453cb51eb094d5c432d1ceae3feb2a8c884bc3ab555634983cbac8862b50bbf53c0ba3b5dd657e734e4d4c5d0edb697379e245238bc5a8b35752a8c9cbf51e3e09de48f2bbd5530d4e723ead23e983b1959a079735d5aa6ea728f76ca42d4f1e8c92c3e11ad2bbab8cbec88a2ea9c8e94804b116b6dfa4d268bbd397536e323d0c93944aa5e734f10eb9e28b839f)))
(br 152
(br 121
(pk 7 26 0x6dd1c87248257bbe33390ef5d5f1eda8af0efd3592f540181276ff29c5c35aa8a2bd93b66711eda1c6490fb2514097fda141fd3b4432c3739acd4ff4cfd4a775ada713557dee64d3fcc2e938a1dcf2ba9dd5d6b6ed819a7718344562aaba82accb)
(br 141
(pk 8 24 0xed599a970ab6d67539fe1f1886dbf1b533809b684b2b110a293fdf2fdd394e495fa17b10e177efc77e7d0aadc59436294f6768d536faff9c599f53f1927acafa9c62ed3902d345f7786f11faeaa78de7b41abea74c52d751b6e54d7eaa5526939edd74e6d96b4462e77f3a885c2bf3f84fb697537a494d5373964e76f9673d575887b66d8ec9272db7102f2a0f9bdfe4deaaf9ef3)
(br 174
(pk 6 15 0x2ef07c15cbb5ce6306962a3cd4de69578f9ee7e5716315d85cab9c922d7e9a9eb5e1c572f1c53e7c77e6d3)
(br 151
(pk 7 26 0x1117862b6df33e726aaf8ccff835ba5742cfea60a1edc271534b8ba7f9bcd4794f0f8f27b57ed1c79c4f68a7ce3778878c630ff52ef36c2e192f649f59353fc719708a79fc14aee3872fdda0a6f4790c1fea057ae31c3649bce02ec5016b131c94b918c5dff933a79ce4f71d3ad)
(pk 9 29 0x1177c6bcd2673df7cff3795f190fd449a1f4f23686db3b0c9bb621f37e52c5639b663e73da631b6fdc5e354f0469eef3840bda9edce79921d88a06a91506b6cd15d5f419e4aa925e4e4d7fbaa3cea4b92f496570fd90e37b17abbab085eb21f6f1ea4b586a6555359ea0c87361c15e8968c5fcb273c6abab443b438c2de6b4792f5c797f9efb86a1f2cb6dbab455f9a39de43e867bcc6a6f5b5ae72d1554f9f29c7bb99e66b9da26b009eede4d2f2595cc70740261418bdced10f9163c79d709c3f646b4f9f4ce5a0bcc7630bdc24f05cca7bee273fd779ff3529ab83417b411b258d5f396d9e9a9fe439f07414c20d970466876bd22e71e69939fe434384e7f8548e3eef84307dc2b22d9bcc9e12c7f995e8f3d114382b5c02d612dcf2586831f19b6dba6105068f21f56b6c9c23da117ad1aa552393de223c287d3b9725903df21a764b515307ecb571)))))
(br 158
(pk 9 26 0x4195b0e5f90be457a644b5590bf739f71cd56c38863de401f7029ff1f665038ccaee33977c63a117bde589e943cd321191ffea12de50ace63817866bb7485ce9c730cd35def7789aa5fc9cf97eea2ea28f19ee5d45897ff36d8e2fc0bf9c33beae4277c545a3e53e2b27f6c640e28b90a33e87568965b582e5731058a140cd22b9a3c9698f832535fa59ad3fdf75736b828189a8731c3272173d03f0e85ae3ec99eb48f7902c87312681b9d375065e22f679c6a735eb45680a1ce123902068f5921cd3ddac655b66261b5d254e2e6bb91af3414a34c25a13cbf272dd019ef756da9cf8d618a7d4c5c3ef7238ee5c6a1923ba814561d89d1ebf3927806aa6ae68f39a707eb48ff74f8aa4efd35876e548e7f225a9cb9afd8667aba4c3fb5c8aeaaab24e6a10e59ff0edcf2bb8d553b0193d64d465f94b30e09f9e795260c7dd7cb5c9d06e6811e63daf199e2ea42f7912c20649cc23101b9e78bdc3a0d2523)
(br 179
(br 133
(pk 8 30 0xfbc477111eb4c51789da2c3379a9e42e67c919efe33dfe108ac284149d3814462173f5f187591a9d2828ff7f1795e712cbcedc36dc98e71e1b464854ff379fe67248f2470610c9112553cb0173e7886191a7ce2963f61fdf65f7d651aa5905b6822c6253adc5867fa7c57edfb9a93e8e7893ee30adb70619bde580ecf1f19e516d82bac3696294adadcfedf7816a70171ab68542b0bd990558a4722a628576e953381815aef18f994a1d805ba2341a7c93129793f6d02938ba173c9d6636a057f08b3c6f969e253ad1a4cf029a2313b2b0b9c52d3b923fedea1ec311de487a784eaafe6f3959f6b)
(br 126
(pk 8 27 0xe4879ace6b57e2322dd1ccf91b6281db63f7a08de55a2b1cffe11a130e9cf73dd4ec62f03b6c7c729aabdf1c86d1f1e8d6a9ade5b62a1e911c98efc2b278f26d213108c153e22a25f8159e1f6ebff4f816b58e0a92c7dba3f309b7d4663f387e53cf98ee7395f85446dd479e8299e0631c2b15e940acf0f66d0afc67f39ee1f63eb0ffb596d90dd6f84c75f926ce96f55a6188ee149219a569ad7f54db2490de9c98872ab257e39b206591859fce591595a033937a69ae9c034d5535f7cfbc863d17479e43eff007baa730b5971291f3ad299e83d1)
(pk 9 28 0x39e2b66cb89cbf22ef9acc72887f1566437d9de98e31a1175a27227dc335885298935655e3926d3a48aca773ee8b6d6f1ada0587cd65112b0adc6d79299e96070ece69cc222652bd7e638192d061f11390fcc777d861da9c06d137a0c3e7265639f11fa22709eb406384a23f216526bf8e1830fc2806c23de3136b497d13d159ccc63f20eb4fe033082a5abc4b8a3961582b2257bff3c95bdf28b7493719a36d0d13e3fd11782bff0a9e9e4fec73479cc373ee71862ad2f0ac06a7619ced83f0564fa544fb9ff6bcf29ba79e56b455e430ff8cf11322227e6dde30f2a7f1cec28e5de14b6a9d366a227be8b9c0d7e72051d99fd64ec931262241874fff700d44977eeb23268c62e89dce62e3568e6c9338a92bff0cf73c15c8bd34d6bf31f589bd62b0a66674a31d13af6c75f1d386b4b3e01db633139bdcdeeeb1f98d3e8425314fbace36f13895ac2edbb9e88babf0c45d0a833facab6da1fe62ad18fa2277185623cc59e934f)))
(br 95
(br 139
(pk 9 25 0x61934acca59ac05bd554b9fa3c14952d933f9bd2e6dea9d6fbd0ce9910a088be925e1cd1340ce6d7ff6268569d9fbacff37a0d1e256b3977cb110b938ffd81a192c2b57768bedd46973f721af849f87ec2233e006b152a0fe4e44e1b10ba68629adcc397b2c15d5227b49b2e4dbf8f9879a8dc575a6287d2f3e6ff739894fdd6614ba3c869f1f6b39c935ed321cf715ed8273972a41056b160444b159c2d033fc2dea3532ce72a85fd9a94de872f0f5a5337cd5fc2faa01e18c84e4726dfe59c04431e27f958311e86687d91205ef86972c56dcdbcd02913953f3fcdd4700fb75890fd6bf33c98a9ac60685a3f6b39f601aef11c34a6dcab74dafcd196282c5cbf622a0cff9b54abdf1ca590835b686016863de3fcc99dcdaca69ae64a98a7fa7dbc36d934b113e502ce57795dba8f13b571)
(br 132
(pk 5 14 0x2bdb8c8b4d4f52966f85bc6689fd028f1f6f76b3e5ee6fe62bcf8453ccf53)
(br 181
(pk 7 18 0x12e6701a2ddf1fcd3d20f4567259f64d35250b8f9348b99e6ccdf191350a0d2d36dd5111bdf0539eb27eda3cb342e47036ea0ce5364a0ac52b379eb32d7e610cd458e27eb3865d6e62b72c5106674f)
(pk 9 28 0x4d8d614cf5127ab9b772e3338aeebbbc43dcbfec1919cb0422145c3c8a53338fb5dfda3891b77ee814cb708941c4b43d1f339cf7c76cb02f59c9458c77ec543167be7e5de425e352052f33b42deb393fec2232b38fb1591a6a38b5dccf88f9f4d3590c0ce327c19eff58e1db8322b3e40ddb3bcff6d87c819fef764ca2d7a0c8ee290c4e10e2733d939af73e60c8b546dfe44e76dde4279e98a76b559cff4a76bf916291da7116a7d0d21dee7834d53e9f2a2d781913ee9fe61143dee42ef8bd991fcb3b5f3b61cfe40cd5992b7db6b15d46b2149fdc84aaa2b2290c293fce24d6a32a5a4726c59029a06db418c87e43cf94e51e46cf9ef3fa5b58f84fc24660d0b9e56bb2683239451e0fb5e4a633f27fdc3debed5c94cf6127b77449a03818f44c50d031f6b390f51b74937c7f806f76e2380e59afb66dc55b81b936e7cbd05e7c9a176335d55ba613de3bc9bb6e12779c888a47270b582f7bfbe4fc480694f68079f289accfd10167238fcb478c4d8126edd3bb32e019a2a22f0fd0f3e6b6d93ddb6d))))
(br 109
(pk 9 29 0x8112b980eda16a4c9b673c4dbcce40cb9cc5c24e7c4efed067ba5c0b219e22f1fcb0272193f6654f123bef17a0c44ff4d9bd2d2968ba38e629aace588880c8301f39a73177b10dcc976507541fa596b585171fcb6c0e577598d677b7265abf569e2aa0ba06c84798f6063c45199d629627f8055a9b13b9106f73e1077d9fdb2dce3b14d4de3dcf8fd865a47d4a47b2f590592943dc9a05c6fbd359921b59665dc4e7ec9a6a57277926fac5ec99e5240c1895b32388b9ac7135b785a862e9378a2c4814d7462e9c246ce4ddb49a2e818f65e0bcb93391bd7642775984cf41bef175c55917bc63c1c41675f18fcb1218e2141fb788d6932d46ac80b963d97966a8c8f7711463f4089c655adcc935b4f675cd7f136256273fa0c3336991e4c52e90d673789ce2655364acac99dad7e8353d7)
(br 74
(pk 8 23 0x1f3cc0d3e8d71a5cde588067dee6947b4300cb5da5e1f85419fcd78f12e7e2b224e7af4c159267b758af2c82274fa9cd92c5cd71fb935c9796d63913e9b27cb6c50afac664dbc499e5896da0acbc8f49a79349fb64b1269e7f3912b58976caa063feb8864a036ba7db74c3e56a320fa67553fcdbebc117fad4f933ac56a726f12acb8b122bd866d613d28d76712bdb90e5ec611f3bef1e65de3d85db71)
(pk 9 33 0x1cca20339a1b6fb5ceb25fb944ded745b5eb512e34fb6e4599268c92d08b48a4f0395c23a27b8182eb792865c80615a7fe469dd1ae4f13c6bacf13922e7e980ea6db945eeaa6f56a3c9e789543e1d2a93b5c14cc4db27f3c42ed739e2954033aeb4b117865badbf644e724f3adbd9595af1536bd9c191bd3d652612a5b6e720b74bf73dd0c7d9924c15aedd27f3126a6f727ed80333b6815bf80eeb308b3cd758ba95c6436679954641f1d9cf6d1e274f32281904aa4e0cb9258890dbaa683174f9c5ee6c7e23e7c47f5adaf961995458b44e4ce321f768bc06975fcd163024f977a2a587ea84501cd08f6a5ce4336419889c495932efb693fba3fb49b5f9955fc22eb25ad3745a8f39b897f545d58a589fc8fabbdec49a697e06257b225fe47bfb27f5d33a5c577592d3277b193ea6bf19db43f13868eb3fe1d3bc3b4ed1e276b945adca8c9df2a637101dcf1395c5fa3e69f80c2dce25fa1deca2aa3e276c989ac31e9debbce16e93be7b3e12d44f6b)))))))))
(br 185
(br 158
(br 161
(pk 8 26 0xf84f51ab399e3d31062f6fb1ecec7af2859085d30deace8df92783d33577caa929f33a8b6b2753b3ecf92355fdc346930f91aab690a4d7980e1a38dcdffb4d3167d47bc3107893e75e5122c00d329a4c9daac0c9669169e730e8a35462ea6b2300bf9719665124ce142c62dd537ba1d132e9f29944076924ccf2bc46bff3f81d06437caba85a9cd27d57269687f4da5c0285aa9acd0c53b1018b4632c9675bf55b766f9f6474a21f552c979a81f9b3aab34ae5c7dc58934b33d56a64bee98ca0e7903bafccd7a24c2652118fbae67a2f424937c24b67cf8aee6fb5ee3198352e071f64bc4b992e9fb8829f7b99e53897327e764d498fb4fed)
(br 119
(pk 6 22 0x4d67b59a416df55b5e51438ccd28b22a7e995d0b29f6b5c85afbe6175ac739b4e22d511534a69fe68f7e94ec894c444a0f5ad)
(br 105
(pk 7 17 0x102792cbf4a32a8745a578963cb43be47a9acb72332de995c2f7e95c460724968710624075d106a7254ba75a51429ca303e631d1ad6115070c6929d16b4960742c86877ba74948a59b0d94ed25ec9adfa63a7465699e120def2248c924e11d02233901a76e8d8d0e4ac2019155aed3d3de9dab9f26727e756495563327e592f0ca60e039788aaecf)
(pk 9 24 0x31569546324decfbe4adc359c59894b56d39da293fb3bf563d2d2ad74aeab914bef993ffa1fca3a646119134e7d4d2e6aab87412047c233329d394fba53b0a1611868975a0a4a475f7cca75d32832cb12c5eb67d4dcf30834940623034cc177ea391a2320985bb560ac60164634a0fc8d273f75c649909944ed7f69daf92107751135a40f6be50efba4d20fa0acf08d4c8a2761866c72381c14ca057cd57daeaaf3446b902d33092c018b232344e96614792a11070215aaab48ae6e377d2e1f3871f4834b725f3c1391b9a4ce642ab1e20b1685d0b17835ff987b46be5d74ed1063f4c1f4a499e8f6758697891afa60e27508c67fe6610ad5d22966ca574caae062a6c861d92aac5aef92dc2613fdb192632ce9aff84efc492ca246598930fa5d7d31d0e064592605be128966fd2baf52ee6aba65687c06fd6b9ff7))))
(br 152
(br 174
(pk 8 23 0x3e4a3439e20a6b1390c3f2c4597b9daf59237e6746bd1203abeeffcc24e98e7c3ec8b9f169fad79491a15ca9aeae3d03ed21d2d65efc64f8a30b47c56379adae47b19ca960e90c2f8b1aeda7cc3a5c4e1a7ea1c2dcc2695b176a24c6738bdeea720aca1f5c87571382856971d9cfd44f92dbf5cc6417ca5d65ca95d16b687dc6e44fb08f52fdc923e1db9cd5d69802fe50d4ddab2493d9d77c97d4f74eba8f83e0de7269ec38f2963d72e70770eed1663e6161b523c351f174c08e65828f49dce872276a987df272346f41f78a1dee655b16371)
(pk 9 29 0xaa8f53f3d5daf15dc72586fd35569c49f0183fdf3bef68592917dbd81acd384ee782c1f42a2af3d3b277d18f74e516189d5c697202f8c710c5ad2cd39615c7e120cd5defba0a34eaec3611823e6f28a7c61ad145c56d0fe74616a9787299c84faf0bb05ce709850e8983248c773cb4fe7c6d469fe3c710fa8b35ee7a3cfe3e572765ef99617b2a3673e576f0ded74e8b8fd121d8ce1c970b07ea717f715d841df967e59b5e1537bdd245c627f6cc661fc4d34bb1807706350b2898dce63b0c3e871edb3479a3317e9abde4f82a8fb198e7b1ecfce5ae399d0fd777e5254f2e6e32d1eb5cf9fa06c12b4bcf0be50b963373b291e6556b8c033960cb7e8c5ce1a27cf5339933f18eb45eb6a5cc20d619833bd49d2b8579d7a273da5c19fb8f927a95a37c928e19c2c2f5135d837dbf493122bb91c4342f313541f69faf718a2ce23f43a258696b6ba8509c146b0fce2c64dd700da8e2f4633bebb8b85407540d6f03704ad277c84eae2f0e2aaf295d825990a35ba16e15328bc297c98c710de8c8b0b2c0fbffbb4f791))
(br 143
(br 162
(pk 8 25 0xd71afcf3e151e4c7ed26a78344f9631c9ee49f53bb4e52c954789e9517c6ea3d1ccf9784f494f96672e2f385d2d3390a167a179ea529fed3b466fdd71da5ff266fb9c0c4f8b18fd54f3a6b9fe96ae769ecd479293c89cf937fe8b59ced368af54c70ab6e4bbff03259782b8615d8557ce76cf9da96e79aa7624ed0d129a55697478169f7683e084f4a4abff31d16c37507e5b5eb4714b3eb0bccd1a9685867867853eea6ba2d5c1143f255a70528b6dc93cd3eea063511ad71)
(br 174
(pk 8 23 0x3d00dc64da7f90ef1091a1ff7175ffa9fb47e974e315e71edf67e92e6afb559e9691a1d26afb1d9ce1501ca417927de35c516a0ba8072d7201ab8518e67cd7f5b3630b43a785ee873f5299d3f434147eb55383a87053e67635672349f72823d3de9d7ea777ec5f73f2c2eab884575ce33f5c525a6a6c7fdcd26a0fca479cb7268a83a3ddea0876ab5f672eb4ca62ea9c97c99c854f795dcdae2fb9a57aa9e3d13e5c58b3a797f21deefb9dc59a5798e49ffd4c2a4a4441ad4626a7e49065c9e4b9ce5c592df2a6e703bfd9f2e2eb88f3b29dcd5c78b5c95bcd79660d1b51aba594c259868cb4df09781e289c893a4d657fef08beca5b34b631e16bc786678d0897d8b53abb5054fbe9f571)
(pk 8 27 0x1cd247b8d28995c63f1b52c5ee7211c42e80c2ae6944e4b6e89dc75496ff649f694eb304f4c8d7867c14a341dbc22e39d385dc6e49b3b6aa78853ea7d73e457a749344b8fb434155324819cb5e5c9f27e5d68e79f8b37449d34ea25c68b4fb043e4de1b784153b9c6a2d3ef47a2749399743b22a671694c5446f36f128693d3a3deb9cb0ff48d39afb2cdc43ee300b1779a3c4e79a61573c037a368068e46b524c71651af4f3a7694ee32ce6c717b9c66f90c075edc6ed218fdb98628b5677a1747dee0f9bc4e8f02d56415fb1f93c6d59e98f54d8e73e71e8cb76541074863f6a3d14619b502dcf42dc6598ef14dab883bcbf04e76b8f7862d398e2fc31a854f29285b8a53510fdeef5863d7c978ec5cc58062ffd5775)))
(br 163
(pk 7 24 0x13e9c2b3ca7da70adadbee787db49645cea5e0059e153919f4df2ed3846d43cb738d3161e1a7c3268cf899f05d0cc70f79b385c50f89c03b331d86e77129ebc4618d344f59612ae5b3c3e8b42ca231e1a7c9318e1ca773a2c52690c696cf06b5e517c87cd21de94a2d3f5497f95da2f22653dcfc38a54d47eab3dd7)
(br 146
(br 162
(pk 8 27 0x7a59423331c1a0b0e05e79a78433f90551443d66b24aca7f5c22067e88b90bf74f975c2c4511199193f958be8397df59ff9188a5d33ff4fbac44e16e8cdb3054b657da26d3a71eacbc4311173f506d0af5556bb9339fb4aa0e859cfd60a8c7f4aa8b9f01cef854c7177a88d2ca73eab550ef06d31c87a988bc0725654657b44b027511b9ccd0b9a0cd8e175e16b4f0733e8d2cc06f90742c238603f54ec8ee7a9c42aa8deb38adedd1fec672cdd198510241922140b508cd80354aaf165619a28d77433ea715cd918d2fef186e7aa314fa9c16edcd50241ed0c53ced059b703784eb1bccdadc4337f0cccb320bff02dae579c26f217c9eb8db36ebb53e8d1c222ea9f96758908c2c7bd2e99d5ac0eeac0b3cae7a9a76d71123c1)
(br 166
(pk 7 30 0x258719a0804869b3782929ca4957ae7a4f306340bba2565472c39e2d219d310e14abd7fb86619946e12165722438470441d71a4fdee2e0b7439cae78a332a20a342c49ee7fe85853840216e19c73cf2accc44d36d1bdee35e0a1e2c8b35ccd4cca9c2ed2b88a25a8f788aae7dd4d789bd7390546b1dc55935eca9af872b9348936f12af5eb)
(br 174
(pk 9 30 0x2fb35d96ed18b3341debbf292e2cfeab0591c9ad416cd035148bf9639ce4df92f269af449c876ab059953523cadc2d39e6b780b27e6eccd20cbf3ee7ed3cacbed2cae05aa9c8948b4d3c23a29a88a5b3b01c8d17a0529f97b93d12d79266b35f4dce7227ffe4d85a101628c9335d0bd739cbf4f66b03be406cb772a27cd834d35d28b7c4ac95209363c8b571959d97dbd35e3e2bcf604d7a539e249b0e442d27a2cfe430ecf48e2235b7bc446a780d6d0f9ea7ce4576bea4d8d46ed4235816bd25df01929e75f68d1c581739bd551a6e92202cd6e41fea6b935a909e9e595b6e26e064846aba9cd91ea69667624d552f289047622d71a520328fc8a22f960ede4d79f17da09ff9c454972ea4d20a05d4e53de11348ba91af414dea65b330c162f532bcc75771)
(pk 9 33 0x6501696f903b9fa63dbe5e1738f627f7555365a07b4a73892687738daa6797206998dd07fd06376856ca1c3e337393f2d947e726b44a100b78bf95fdca76909ba7479bda4ec466709aafa5785b8673de6373926651f9123426c65b66010fde50052cec4061b4c594d6e1f49956aa1d23504e2188387f65e71a66c0186d8b175947f49b526cf482b6a167124dff8fcb328b9d6735fba7d0e89c1188ba8b7fe797042dd7d0506a250e969d9ebe595a059be22c0c8b4a51bce813d38cd319e23ec6918a58fddf3c4141a63b9d0ef931a05128d7b12e6a24167c285253efdc30aaca598c79617570682ee56d4fbf5142ea3463a4dcfd4055d6ac2ebf8b5f21fc572c31b255aab511a51ace2d21a3dee0883ae35a6b9e2c555937be1c13490c1d4db893660bdf71958c433e76eea48d406474da49a4e51414970287258ec41d3e51468bc0ddd24cd2d78fe9c07fd29e279e22dda18b8bbe85b8c7ecdf11bd5df71a1734d22f28abb5e2b83afa630682b5ce52cd68ea1d12929f7e8c1579b254f))))
(br 161
(br 166
(pk 8 24 0x2e4a72a760baabfc7b0d4188bab0dacf474221a399b698f0a89c5c72c7133fa86d7bc3f34f3c794dbab9c36bd938af8b6df06ee9ece2e7b5e59a594efa3f42dd5868d2881b1d0af6e916bc94a2e78fc82898f0cdcf6d14eda936a756b38cab157ce68b51e78b8fb47dba339a89048961b9bd9567b289e538b9985e47bb39567b41804f2c327ec2a31d5c4efbea84179b234bb51261059c67b3c8cf616b1eff36d7538cfeed73a6f421decfff748d7a96ae710697de7867af1f9ff9115dad0b2526f690b510465c19db12ea167ffa350b089a7750e05a5b9e8906b3d6d31)
(br 162
(pk 8 20 0x235165d3cca4879c3346f6b9e76bd3b4347b12859cebecdfd4895f40b4fa1d8606224cd5e08cfada0d24f74e72176b1c8d7feb2e3a6756b18e333841b2c84a1d294695e0d3856d20a16a64b224bdd6cfe45f549e94816ed3a819acdde731d2c117bf21103b66dd5989f4ab97164bb25589757ba9b3fd81d3fe3c14f3595f5a465bb2b46be48245ae6b59019e44afdf0901698ae74ca62d4d81cb3cfc63d27b9c06455f4fee6b27fbaa6c0e9357)
(br 210
(pk 7 24 0xf47b1c5e9bd4c3fca64ef4d66957670549a7b9b31dff8fde51fe3dab291ef2dc9b55fbc9a862549b9a9e1a634c7328bcb37c82dccd6532e77f1eeaeea123f358b4a6f2954ba31fff39f56e3d82d0b17887650662ae38a5234351208954555e58313d80cd20ac02ff1ac597d71576b8c73f42c941ad7a5c529f)
(br 102
(pk 6 14 0x8d31d9be538b22d3d0b6189330f38447c6524d660a799cff85091e9c465aad7737b074b9c93459d8ac90d09ab)
(br 184
(pk 6 22 0x73afbe76cda443716bb9986d9bd1979e638311f6ea4c1e4c5a4518740bbd8b5704597a834952ea65144ada9f)
(pk 9 32 0x259ec867173816e30bbff42c8cdc68bdda7b8d8f37ba8971a626cd264b83337e99cf3fdfc8718d794e7a37ff03fcf848317cb4f389666014db8dce2f419c284926a65ffb1cd99569302cb320a6ce30b0bbdd5c1998e1742c62d2f783173abb662f5b48f717fe4270bab09453e07fb75e4b05e18a6625d3226b15fd476c6bd1edc2832cc411b7e4a662278ef298865d6390673e3f9c71f70af470b773ba90d26ae9f13284b2866654a25f6a0dcf8911659be76694bff00ba98436fba1249994a2b6a5d4d12224ae73f062f9ab3de7fb3ca834d88d7bab8899529217b1852c5e43f087ad29305d31e720e12971f32f5e892575c314ce73ddf64df5becac9311d16f74302b7b5324d959ac49bd479549be64990c7eff2df09cf59580cc2221755b2459263f20893733fc7d55f0fde138887449b98f2f51e97cf1c4f4829485c8d0eebaba7d2e89be8f4d78fe5a0c3434e6f8e131caf7c23dfc9d88e6d2931fcc47b7102e3449b58e1112f2530b03a49accf90a33897b8ce124c1d23567b308f511aca313889d57ce3c8ca44c724d0457299ee5a5ca249fb8827eb68d473e3fe24a695cfdd))))))
(br 184
(pk 8 32 0x6ae4993dda6534a248586971fbde5221cf855deec39b21fe4f2976bd3f4ee28885c9ed741afa0ac33e55ca60324f94994e9f6b1a1de639659ee70c7d6b6bd8da3e7dc59a7a6e33dbb45376b8df23ee349313f5b5de93e8d6b1acf69f5f4151267b9c9e75a62bf68c7ae638fccb7d91ef724c026b71877b747ee731ccf0d0f70e2f66fbff32818b4e7fba6f8fb06945c6c31f966679988b3da7e6a5d243bc7e793283493ee331b4d66798ee714857a71efdd4c142fd7358fd3e4f5f4cf7226b3ff479153ff448167928b0c4e72dd6bcca3f31)
(br 196
(pk 6 22 0xde7b5effc1a02f67ce9c464b891325793f7d3dc2912c28721d13ba39424f9102985a4f7c327ff5ce65)
(br 179
(pk 9 27 0xcdf9a5706b5e72e615bac413ccd63eb6fafb73d6d7623b172158bc89054b3905528bdaf11066cf57312ae351233a64a846f25f76d6bcae2f2892672c211ba8c9546b9ac9042b6bce47608e6cf89cca118fda67f3c88d6d22b6f342b4b7518bd0beb17edd46624d156b4f4b8fe4a27239bc9a973c25739fa8dba96148cc4a47245b5a89c85a54f17895c867a53c21f1390daf32988a663cd11cf8cf11b58a71d2add6d3f834d46ea30fa16b22f35f3713ad34632cd30688dce08d3d12f23b1597217678eb4f274bb99ac5d4f9b4633a325238cb559851ac659845a33d88e282cf24d3ed79951238f5bd059988c6e711a27ff1759e33e589c8618d94a4639f6bccaeb27daea825a6154ba3cf4d69a85aa8bdc4678b82f1fb963d31046e2334f99e2eb1d1206167ce1131c3)
(pk 8 22 0x6bd5c96cccd4df35da3474719b21dec710a55b18e25e494509d4c27bee58c23fc14ab9581dd722a59eda45c0bcf269c5a8f6f9c324c4680be617396be9aa966539631a5cf68e9c45fda0ad2622649ce9833bdbe1367cf24ab83ea7f259819ac619f36e17cb206694eda38b595c930cdecb33ef7dc2f35c56a62249a394dcc8eaa9e07d8c1fa631b96190f1a22b48c712409e8529814ad7db5c5e0b026927aa9ae588d7a76b5f2cf90d1936a4d6fa39ac0a3b18efb39f12069c7f25e11baf717225f2a4b47d73b4de729fcc2385617cbe6728f2342ab8e272f976a7c57872791eb09f9a6a8f239ed305385b75535be41aed39035f27aab1f66b19a67d727cbc4f962b9ebac2931aab6e0315dac7d9d6f1069ceda4d972597a7c66e2cf))))))))))
(br 195
(br 126
(br 152
(pk 8 25 0x13403e6aa6b7c873269c970b39d3da2e32a98fa9ce9924e17f0365a75af5530b9ee3eb5b4d7bde6cfd213b28f2bfc027093fbad4ff845a236f7d9852ef975a7329ff71a99f84e2181f692c974c28232f045f67bcc34e0d05332a98897542a7f1882d691d037e58012708bff8a53e6758f83e6df5e0caa43759ff0e1042bdccc8368cea53d77fc0300f98649e8b7288e1f6a0532a4797db)
(br 143
(pk 8 30 0x1aa1f32cde906a16e77b94ede791b792e463471c9784fc6138519832a6637bcb1a9e5c539fbbfc11eb53050c9b4a729fae6ca745cb9ffa6c1c21e5accf5b8cb321ef70b47c0cebd77152933867a9d6d7ad0da9e1c54a03eb352b8cdae2a22e4b994f3ead279e4c71b5ce070ad51aa581ceb0d3fe6929ebde919baa10e48957ff56a7dc641d320fa9cdc6ea7fddf2b856b8154dc6d5b962d98f65a19c9ead24c3e9c8b39818a4bec84bf6cdb08e3396a3495547b55831b65bf22f36e0ebe93d0b537de8fc1)
(br 146
(pk 8 31 0x690af73089940d3a7c6234f1a16336cdaf537a484230e769eb29ee9fef9ce762bf5238347e55053cb2c2271fb839efce71aa90c7b023e79efe7907cd6033de64f03be7b797d3d4b4dab83e6f4df5eb345d5da409131c848dd7b74c6117fde915c4594e3d9845f2d990a99c98ddb2c45a7f38edaa7939534bbfada336a1ee7259b293d36833fe69199fddf71abbe47e470682b849b3d75c1)
(br 161
(pk 7 23 0x439112c8cf14fd985ee6b20dbc2a79732763fc9cca0d769990c1768c9673db3fc866121fee1519a520cbc9fee7fd4c0685b9dd4f22d0bbb53e96690ce2fdd3dc6611f532df46547054477bd5532573355f50b769ff34ba8f80fbf8d65a73a79a37a76d0631348f2bfe0fcb1792e9baafa01bb6ea81d5b81838671e11a9d2fef)
(br 187
(pk 0 0 0x0)
(br 166
(pk 4 9 0xc49ddf3316644317f05262d33c5d60503)
(br 220
(pk 4 13 0x7bbdc15c6cbb6d98347e6330b4445af4b)
(pk 9 31 0xaa6bf44d698a311f4f9e928e489ef5336d1ed1033fc8f4a58ceb6541b7414ef9df00f44b3055365114b577a4577fc1f02cd98e19c5e6668bbe7a574d889c7b6a6337a7dc1fb17ffe1bb61db9852e38720c9920e12d992dc3bf0fb65d22baa30352818aae422f06baa37c7fe3429478503149c1a3ec5e265b34f8cd0e1b10a53b55963bef78b90b4b057517a3f9e43b08e62d0506eda9ba9cfb8872b99b192c1a0a61eb2dadd3fc14c653330629ef5331829ff7b0b987d20c8d7df5b497eadd533f259df43edbaebc9b6dc3e18ae62296d23adaf114a7baba761f95c5c3caae811f24a6c78794f9445af19b756d756a06936148668c3e57db033f28d9b4ac45af346789861e6bfef3efebd611dd41906811f7a4d23347a73ff34afacc2637a4ff9a5af1f8e323b75a46bdcd4065723a051e1f1f98d673f924349106296939a98c6ac29d9245ce443910d0ae07c603affc791c6d918308c084e0e91cff995e79b684d5b9628123b451e69051f98e1638dee99e211ea346333082bbe7bc953fe253ff495473ee9f4e55790c5367f5559ce47e4f11318f40da2ca12a0c9efff69b36db8daf348fcc66b5a026cdb6aa192141829e4fe333fe0d4b07))))))))
(br 153
(pk 8 32 0x1d506e28cd4e79168af6ec3aba72009c521d5fffba87e3b5f50606926c67555bf8aba74a72539ffbc2f4db33f7001abe1dce1dea7db310ca487786744b9dd51e4741ffe43cf85da272f974669328fd7d4e91063d5ce8729d3a74284b0ef741afa188529c3d1e63009ca747e9e31c2c46bc29f06a995e63bd26a3688cccae739611978c73ee85c1aef9c70b275e51323f30416635f414893d6dfb94cf7533ca19d1ef4a241ae35f704ccc16915e4985bdc885ae4ab9f2329f69242587db7198d7d3d7150f3dd7d71d33fe3312869a909fcffc2bb41cdbad)
(br 117
(br 146
(pk 7 22 0x53551715d13355f10cb473174d7b4e24e8f19cd0884e58e2117bc8a73f7724bf94ef9c115efa4916a629bc87d629e6908c54d5d2b9cb51a8d7ad2c627a72e73caee975f4974d827e31c0e9603bc55d75f68edafbad4c6aaeb3855ee4a88e2e7278a797d60a0c8e073944acff37855a24a8cce415daeb074a7877561ae52ab0b4fd5f0539fee7f3049f06927bb923)
(br 121
(pk 7 21 0x314d73169a47e2f03afaaea1663758295c974c93a217b91fef924cd10e3a970bfdc47db11c7ed432736b1efab105ef820c8e649ef6cc1536d24dbc69c9f2b93bfadda073076c4ad7d051b5e839929f19730b8334c92a7ee3c42ef42f59f06ee23)
(pk 9 31 0x94a355f2ba9aad382d4aa79acf533a5c9339bcb6f8d2c773bbeffc2327a12beaef6b442a0bea82f870be59954f6c279b1ac858fe6919069627af82d98a8eb5136ba33be9b60e477dc7de5317bb53f6f2f7044d92d1c97dae703bdcab5f5f49b23657823f357f13c5aef89b7a8ea628bf04fee67f6d15881fd39f689e5da5fb2f27bac3fe3237be49b9c4aa9cb4d16b08de84e2a99cff246fbbaace4a7239e479bbb0419ed3fec0e849d6d4e6392d76ab8d1ed9ccae1f53bbf5f39d594ee6c1306bf547bd3d6982ed538a4570c8530454793bfcdaca70c9e48daacad5d139cbf9c67bd3864aeedbb595c90ae2d7a50ba77bafa0d3aeb4f796c13f25abe60939183f57688640e8582bdce75abb97a18a69e06a16234b36abe859a9ebe4adf3c5567f63ec2b753275f70487652582ce4c142d6753173081f08c182ed9832c2ed1319c97b8a216afa9b2b77f6e49b6d625d4eba4b6f3588e7c4fad2af389e0e4f88b4417d77b55c573f31)))
(br 171
(br 90
(pk 8 28 0x73733d8d390b9c62ea00eebab25cf44de75bed51e53d585ec79aed156ea72d29dc8d12bf5ae76dcb13955e62e3df19ee235d648c4d136be44b1e810896ba323dca21ed2ce69bc2f9924bb5e4aa55e79594f771576d341581e5abe87bb704724ae3569bcf2e731d1a598dadb688c555d5ac4da4bfb24d77a65dc7f6afe08b4644de617f5253547903990fefb1a8ece45a6577718b6c3255a3c2f82067307fcfbeab6648e7357c845a07769af046bdb39332d4a798a35bc8e7a956ee608c8d6065de3c623dea9aaac964982de5d)
(br 72
(pk 8 20 0x1eec17557c39f75eef09b70f479ef5f36f8aa74a3519f8eacbf79f2afce82eafb9cf7b184f5d2bad4ea2eea74ea1c4e2f1fa5221d87f4c559dae91a873d6dfbbb487e335e3f44b1f58f743d94f7aba698324bdd3a46197a27bc9366c4e2acd9d7b9ec952efae11b09eba724ce7b49126932d7cdd269388def0e43a6c189e797baee2561d865063d8f7f9addd6e71683a1da0cd44679656bb8d5d71e75313ae76ac7f89c622e23c4f56d76b57)
(br 54
(pk 9 31 0x73cd712925ddeb8c59a7876574b355538b89ce3576fa1869e6c8df7576bc570700b6655393fca7719a57d9c8b5ea5e742ee455d57186744e2bd58f7b84f29d7cf6bdb30081da8322d21719cfa734a524aa85ce1039ee4f039e8fcd5cf00c655c786adaf6cfa853abaace5ced988abb1a3f7535252bdcfdd252574bcc42bc4ed88fa46119127ad7355771aad2e2bd300abad995ed7b6ebe53d697753bbee6ea139bc5c9e34b6c6457b94fcbce0183224f7af8fc0f82274e5bb12d1215311a9c7ee7753519ef575b6abf485a9d0a55f138564aa5db725018f356310fd83cce63b2ef54ab4f15dbd1e2790928fb3d71abe58b454e487958faae7bcea3c5d2638a4e9e85be7b1f75f66aa61d8c4e4d2d78fd12226bf59cf23574ae3be16fd7c6a71bd18abe5dd5f571e8afc6063d8a4a5058f49de2bef5743b0770f393debe5755c2bd7cc556e00e9cdbc16cce55d419af9d57c62290564a31ad87)
(br 36
(pk 9 28 0xf739f297a766eaf771bd27512fbb8cfc631f8c5e943b0b74d27591175a8ce2ce8949c474dab3dc19f9178c4e5daf084f824ef5c27171f2d47e9d8d4898c474330bdd022388bac79e21da1caa2e97ae86bae0ba39ea6c94c227011d7dc1cbb864ae868cb7045ef0baed9af3c242696da12893a917b918ab1db562f4e9cab42ed54b805b30cbc273f8a23cd9c5559c90938334f2cc24dd31e1ea49b6ebe558fecbb969c956326dea89c6df3c4622f7439840e17139754ef09ec18d627a12b69c63cd21f454ca77a1f29a4fc4f1929f5c49f70324f3b6c77f5c062d419bcd616a7d74f739fb7824e8394e3d196b83bdb4e93cdbc134dde1e347ab054e44d7cafa1aba173490e46ab03bde478da949e45eab248565dde9e5c77edf62db1e49e18c955ea2fdf56386b2449d5e89a3315ce539e92f8cb45fb72d634a9c867a6b9d24aee4f1b5b62c745cfae24d1fee186fd9a8da2d13f75b75f13648deaa171fa794ed65dcd71f5d57)
(br 18
(pk 9 24 0xf753738fc0e21eb11b9fde118eb4f01aa994e42e8911fdedb0389fefd4449d39cd018fc8f19e289d7bb6c467be2eb85d479c5d7359d7a27b4baeea64eb5ae83ffbc5af492f8abec6a394be4d51a726cebe709ef5a0cb4b8c7bcb2289a71df3500bafdedb6b888f783e0b6fdd2d5f7c81c45c62f005c5ed02b2ee08ab7cacf7608a42f720ac0ce2aee0b752bf4e1fdd3d697760a9dd462d656127f7aee7fdba8d9580b5c640acbdf09ad295510bd89c80dd4b35dd4e55c12680dae326baad25ccd6aa431da7dfde41a5459f143b2aac472cec967b1705bbc4932e60b53fcbad1935cc4f35a5dcdaecaf0419423960f50b674b156aee75d3dfb7847d8bad1203a708a9d5d009cf5db65ea6e70bd8e73f714ef741e89bfa8d52675714a77aae9f8c4dba6b9a79ecea4f0b5a24f73a76b1da55e897b6f8ca71b75885c5d43cd5753a6a4daf9a3ee4f4185fda73ebd53a8c803a75327bdcd79d3d9ee0ee771ddd5c57508a63855cf7ba8cd648164fa73b5b6729a5a7bfd88da27f39355d393d63811dbb75b356816610b7ec4d69cfc424f191b6854e3f38a32a64fbb83f7ae723bb64735276bf823494e31fbafae72bdda892bc9d12ba630f)
(br 211
(pk 6 18 0x46d3c924d7406058da212d1e4840ea64fb770e634fddf7d8977e714feeef8fdce891ad5f44bbb1c42f7554d191a9eea7435f11ef415ed8f6bf8231)
(pk 9 24 0x13df78eb5ddef922eef79c96934332c975455db0126818c17bc1c96a727aafb8effded153419fedbe653bd12fdc5c4a7af5ce7f6b9ce45a8d5344b8c7fd6178ecca29bfd90b0804ef8b8a66a3a73df70f7dc1ca77bc7bb65dceb7a33c513c5ad77b8fc8c066adcd55d1807ef1f32dc6f70c4b433c5097c544a392aad0ebe5395f7536dad4eaae28c9ee73e9c62db73fc9cc8c4a0e7517a9c0c1901b92baafaaf68d55463edc0eed0cb04e44b03393d908675c311a8caaa78ade11ebabdd067176e313d9ef544e8f009acd15502c02599ad5fef82d9b243f757bb6e16d7d062f46a1d36746d5569c4ea9c5baba311ef5008b9293dc57c60aced9aa69e111e7a8c8be833b775e8d3a4f0bbbf771b7ab5536ef5d5ce49bb91ed65fbe663e9bd0f1d13e6c7aaa575bd3536f7d735b9fe7aaae71709f34628f831a20b0ca98569b3d77cd555777393954f6059adceed29dec5a24de37b85ce6f4f2bb9ef4dd42d19436be500734dbc96b85fdae7189ec8f6b009cea82b791eddc9e6bd32ee32ab757)))))))
(br 90
(br 161
(pk 7 18 0x39e896dd67189e43ff6be4aa4ee72d0f5f751f9ac44aa98a8f754b358ffdcaf738876dd0c474a95669560c226263ed7caa9415a5a77aacba0bb31799dadb978fe0d4190f5f0cfdd2e9de98a6a17798ab0e014b4b1a3de5996bbb63afb8bc0d7d)
(pk 9 29 0x73bb5f2333929ced16602e6d3a3c0675f19fc2a225e4b435710957a61133401f582c824e8b861935d00da89c894b4e3ae9c5bc61d8dabe9f8578eb576bd2e152f253fe8966964da6427279ea1d64ef52f73a990a58861df2839a7233639ff98857ed53391fa0c4e3307072a48959268977d0e94a5b8cbd4e6bad7c1717bad958da72d131dce15358c50b3cbb6b49d2ba1ff59a72a68d27476330babe5721caf8ad4ccccd8bc4aa72cde4d96936b31f9351e0629cdea0ee5e9fdc6b2589685df15a994faa0cae8bcd6e31754cc48f34759a07b60b40dd42edb23a3cd55777269fda0c293fc86368ad4c8ed9abe72073fc4bb68325bf53c595b9d7ecf76d9695c39fd64bacd2be95cf68f3c6ace3aeace6f0a934a7714f62b333b66a92552f47bb5fca77715f55110ef2b9a5c53c8ad34ba94ac68aa9cc9656137af3cae7bc5d4cebf6e73d854f1ab1c74e5a6976818d116a5379a4b3574fecad5f6b19))
(br 186
(pk 0 0 0x0)
(br 174
(pk 8 33 0x2cc3f72efb44c73d5338c644a849da7574c60a8ddbe8936ff3cdbfb631fa83f75dbe22ae82b6d13ee6b91819e312865cdaf4cd758abaefb9ca70c818a61dcefb94e4253fb8521c7e464e9d49b9d226dfa70ec22326dff7056daba8744a08746dfea4f06525260adc0dc6574b4fe6dfa74d902f716bd44b6cb19a4ea9b5e49a0a5558dad6eea312b219bcd4e5959e2792c4f49d7f6d93414e7a822823221e773234723243bb8ab7753818d54e7cb96d9ea69694e4220f56d8648d9ad981f9e019047620d7406a34e4c2ab17485f7a511a95e14d3f9bdcc8678ba9a8c3b4bfb8e9)
(br 72
(pk 9 23 0x2d5ed8460caf1fea75715e3c0ad5cfcc126444ab926aea1d5f6bcca339d2beab311567f8c8fce33fce9c8ffbd26e09adadce70aea9eedb558e929aa89327010149e1c8caf95d57ed182aaab053fb8a33232b8fc5e57f8c574f15eba532bc3aee0ac06870513aaa747e234ed208e6a9ca7aeb6c6246bdaee55a796697275adca0cd5dcabd2471f88f120d32b9c441d9ffb6d43ff820ad1479b6ea2b395dc498e936e1caa0bce5897768a0d82024ef69a4ed858f70acff9a5c627ac6347d9ef4d0b3048b469c232d4a7b82ba7188fd7727abb5a29ed9baaee74e8feca1a91abea742f04db36f0489da7f53b05a40a57bb833235755f0532863b7d4ae82b229e0c7db0be939ec113281068cdfff3dff178d245e92795e6371b9d775332aba7e24db6159e49e7f8ab05409fcf257edf3c5d2d74195fdcdb7bd6edf)
(pk 8 26 0x8ed82baa9912af56aba44d7d7d068dc712464f559845e3f0a4666aafabb3a35e9c6b756dd1d56f714f4c1639010169e02cd7a253b51c8a472362348ab6c62ae0ba54c660d3c55ae31ffbb6c5eafafaea0be926c86264d2d157c9529ab8a7570336d2982f7e739cc5c602cfca70a6dd69eea6032573b5e3f6d9af57eac8ca633119d871849d036bdb325054d908ae01af95de78176de960835cfda57a74e833b71325783457852109f8db37500d2b5e3373929418f95b3a6279884f8241d7d7d21c87753308ab8348ca75a0a4467eff82ea60e1572419aa6b433a81962e62ba7b6e315dc4f9d60832f700b44b10ab8a6b4a53b04e6953af4033fc46ed73a9bdc0e2e219829436c937abe64cdb473fdca93)))))))))
(br 166
(pk 9 30 0x718e387a61c74e1f6f8b51f8219c36eadcdfe4afd493511b0e33bb441e3e739112aca70e254877523ea514fadf634c37554604f831badc61690095eff9c75f2ad8c209c7d4f60c9173bff063055fa663f48afa3d5db6c331a0e24c10877fd300bd27951e228331c6fb844ea6a3532f93db0e98f70e7bc7f571fda4abee30fa4c6e23b41c27cae6f91fed382795075657fbe14ab5c67128c0fa71ea46b1b0e583f8a9ce7fd5a9abf82634184f24aff356956d7166df4b0a36945bbe8d5598c2822d5dd79c7c382d4785e85b95b5d240b1ff2ddaadab3ca710c8ffceaed42585b782694b2138914498ce4790acf30ccf054ed5f0d304c40661d7cdbbd9c754d67a92e68bab304b4879de46b9875e926b4966739fb5cab728911734c3d733c29353cab2ad4cbff397fd060bd4490770c153bd122569146836df278681d22210511739a7b44f210b77a5dac33fb044d883e9e20d0ecde1861d286700a0dd51fee449cbdc7eea6f07d2cdb7c820aaf3a1361d8219c15ab1269f3b37de93fcb3277c49ac27fbb903a45db3adb33c7e7134a0c1b6d)
(br 172
(br 126
(pk 8 24 0xafeef6a683e7393c4ffb2a1242e36e977a0d283a3d838348e3ad30a39b79ebdc339adb429b285b86742dee4e1fae8c30aa74e5dd6d77dba53b261d94ee459abb9c2a02a3fce412ba9f04a77f055ffd314e29832ee7b0a4ec9535ae94d2c387fa52bb462cce50ef97695d868593dc6425b70473057b396bd39256d0725678c31ba0e4115e9ea8b414905b7ffcde0f8694f06aec3906af2391)
(pk 9 25 0x6573c1a471fe0332ca4f13784e6247d4255d57e1f75563055cffa48355f0cb5c5e03395a338ec95f3789d5706239326b8515e2be68f90f12238ffbaafaca24e5c622ab0382b3c1f2bdbad7239cf57234649e41c49ff2342aac561069c57d7c4f16ebb833d457e313caf0a5dc9f165ddd55f574bcab2d08716f5d3114f0f6d0cb122be1dcfc115c5373e0abe03870c4769b4184f646547dd1828d011144993569cf473940ec1eb982310f82876264d6e8e72d75967a542bc041a0ae78e7b055e930faafdc158ca60c3a4d5abeb75066dc3e1591d5abea9eac158536f988178c6b7057560edf41d36b93c75158528327afa06526a60653c38c5ae2c5ef82e38d14eac16be304a7dbe53c6a9ab4630e8375239121c871f1123b9f120ff57e69b759d5f1b45d2548b821549ab0f80c320d21c1ce5ae4767a5))
(br 162
(br 173
(pk 6 18 0x353d4d8d6f57ba458668c388ec62f75184882dead0e4a8c3ba71bfc5591797040fab3378f5c55c7b01bb659f244bd985d485db4936bf9e38851ed56e4762873be5f5a1c850d)
(br 179
(pk 8 22 0x898f4f228620fa2e32cc826bab0da62a65af6cf042a689047782e31131a4a1e17ce85fcc89b69660b11382f203905af052cd28c79621f83642fe71ffe0b470c89422b89705b37390adad12cb19043b6e91f52414648b7c0a32731d8189f5a3786fffcb31742b1e190bd2889e80dc8f4de7f73350c95e79552540722396eb8d1ac69631cc40cd9e715e03ecd0814e5049df7c61572dba203a571)
(br 163
(pk 1 0 0xc3)
(br 169
(pk 8 28 0x71c7a37049484e5ce609aa3c6260b8983ff9e53c55f3ff6346838470c7b0fabeb222633fc8f6eacb8d3b3188aeed7d6e710ccb12dbbaddce1160b0a38f603a53793df285aee60b0b9ce406715b79e57dff8689a224ae0b756495ce85adb122ccab96e3478c50b0a13e748daab590dbcd7711a5e1fb3971816fbd1eedc8d96e742c618f458500e9b7131d087c059ce59668d253cedb8bdc7825939cb07f07e47090a16636bf5b87cd5cd2564f107d06fcb38b8d867bc1abbb74e53b02d58bdbc1783919d)
(pk 8 28 0x2ee2fa03ddd2c891c3b7c9e531c1a4a4d6b202d29bd95b6e8f459e9fc29c6ae38be5fadba5a49ac1a8487af87b59a1e4233864f04aa76627b358b4ff162a0bd01c7bef0fab91faf39d29e20fb50a8961c8f0b76b9a8eead363d2557c791f7fe8581fb1a3bef0d0b0a5af16f986d6e0b25f1854d49d35257cb5cf5c70e5f6264ffa169b255f2e6d771b5e3b08a783842dffd5b9dae7a1f619aa6d5daf3ca8e551aabb5d64d6e64a6977d6d37b9ee25f44fb3a1a1892fe49334bbe224743b8d0e08f3126b85217dabb5c94bd31c1b82920a45ce8c73ecbef5e38c3f617e4d76bc31ad662bffe39dae59929f4b6f9ffc11e8c85f1a4a4285fff9e9f97327b8dcf07029665743ebe0c50f9d2cdaf1780e45f0bbee67b058ffa2b689f444c684e38918eaf61)))))
(br 169
(br 158
(pk 7 20 0x4eacdf2a7537a4ff908628be35121fb2ff2a16720a008ece7c49cad225616194d129d41bd27fc3a10cb0741a5785bbd2c7d4da9a128973cc7ee139b7fdd55ccd5262770f179ff3944b8caea6c1189ee6393a7045ea65f659ababb34890d0beb49bfa3e0f2639471ac118eca4796b741f58b560e8c7e93d0727427cee0926ab268bec89dabb340c03e6ad8b)
(pk 9 27 0xb73891a87d39040aaf398acbba4d1e3117717b2ce93ac72377402d12c32263c5896b321f1689533db5cdbebec0b5387661329e50f7c8bc938d2243a4131f489c704969d3db98bcf79852471a724c178ca7fa7335c0b8d166698de9fce44b245f1a613ca0aad0ce0d3c89dccca7b9b1a56ca449d494110b045e8113ab5cd36038b0ca7af4904af9d277243b1bd249e8b2bd34069b7f8e20e45851ec9e1d24a513ab79e2ae5889ee9cc142cc1aae67f68b8aa71966ce45e3e1066ce782570f9cfa74989d4a7d201b2b74a759db4608fd856d7897e87159be5af56867732bdba05a6c127783f3b0596388da4e4b7883a1c4166d0459b929a5fe89b4a931c9b949d4a7f89d5a220e8834de91b1377f7274aee66a6f2247c441a8331d74ff82f18e89c1075c6a7304c16393c335603b12a605804ca72d131b0d84c17118d369de79827b1951d090edba4f271c4293a49cdf1e851ce979cdc43ba51f5c9b4fbb9c63887c8a252c221d73c14c70f2250b05336316f8767b1388d749b1398ea7faae4a0d69))
(br 153
(pk 5 21 0x21c5e85829661f459adcd563fa72ca4d83eee318a74ff9a4ca89)
(br 173
(pk 9 24 0x1f2a6c342dffb346cacd62dddf0a45e49a3c44d71a8df21f74a6c4e7eea37d05a20b730b9374671b7305eb75cd4cc3a16d121eb3d302eb80effc05775320d056bb9e72efc3d0b6ec93c5c47a0360f526c878d890ab3387d649360828bd570f16182f52b0d344516a619c3e7f9f877e9d589cf72c9b26e5a992de8293dae6b45d68933496327a410a493b70524f524dcf26c691f0fcb5d4d428e583f16f711f5c0c7bdac4573756df6f83ede1464135751ac7e3c0e91e243523d5a3c0253968b2cf324cab0cb9e6b4a92d13d4417bbd86a0b34aab9be586a649b27209e51fa1d097b8fe08d20ae7a59ee97c99c89c2282478c6d2414ba64deb8acaa7a1ec97b3fbbef931b9e9d8c37b6eb44c6d209ea8fb5dcc7ade0f88b5234d52df7d339fd415c55c2f73d8283394d5c6011fbd27fc3f016ae016f6f7569ef3e580c27419ef71438875711e24ff0196671356106d74183123ed73fe265bbf20115d8cf5064a0d43ce415af56bdc9dbbe59ab1e5c1250501cb18206f76df664c319424f785bbd2727a0e2b829361cc207449c92fdcf7ad00f5c9e6b8749a8225d6edfa75f)
(br 117
(pk 7 26 0xaf81c4d2f0389e7f6deaa2d26b51559cf21161e715e7bf8c9b2698ce9065e9560671c3c149b3e36b1cef235f18bfe44d2f5886f17e1ace6b3d0c57c259eac160a9e4bbbfb3595693229df9d255bd1acfce74f8590f278c5773d55962152be7f27aac32e77959d3a6988968dc635f3f3575693683053fabe43ea8bcd64df339c0c03ab2c457b3ee92d139)
(br 54
(pk 7 22 0x128fe1ff779cf4bef194ebe2f7fe8583e4ab6fd591d1fc6e74393ebff20b66009391a4d8929e7816189f9f630b6914dcec2f766c50b4383ee7e794c5b9e520c491a0cf3fae08f44eea9d493501abe71aebd20d0475cd461fb1e5479ebd8160fb59046b891addd5f040e0d13b0e8ff72575237d28349c301dff05)
(br 183
(pk 7 21 0x15d7ba983eb4882ff618b3711a526055663e3596882f43fe638e9583fee7389cefa3aa9ed741f55356b9c55d73ce7b3695ac55c57239a4572773e241a2592e755cf54dae0e1791c12adcc1fad68f549)
(br 193
(pk 0 0 0x0)
(br 191
(pk 6 19 0x31f47ce23f1107e1c0b24dce34afa1c9d89c7da41f354b2ca4c04875591d042f711f90e3db8839d4ad0e07356df7fe05b08d712ae0dc1754905)
(br 225
(pk 7 27 0x220acb2158ed550e3fe59c441f9237d2c65afce795ee16e05ab8937c8fc1a073d85b9c58e0ed56baae7fa1da5626509385cf6bd5d7c9ec7e49bd27fdba0d03b08aa4d27d93fdae7b2cfc9ac96322d733ca05abf7c9d5f4af42422d2e67940b0b73afb847747ef49ff4b1f6aebf4b303d33f2afad9a0d778bc0e8485bbd2e79ff43bf47d837ff68abe630521)
(pk 9 30 0x7d5f04c1ea7b8f53b13d4ffb75af1161c682c8d1598c140c7055d318f89c142b539661b51982eab368be4f7426084f05c6d7c96fd278bd641f25ab8fc162b9115ea9a8c1495cda430d5f0459ab553d92b9966b47c5182856d1351edc7fc1cae864141ad798d5f7c81d1ad1e78f4fe18e18def64aefaba7fdcdc429ceba899318f8fc15640e962bb8bf484979c136e2ca89348044cb5f829d06aac8e44d747e61bd2acb73c85fa2270ebe070531eb817b5ee79663ed51f039eb5d771f83e2235066aa52354516a3c0218aabff38164d3fe6f8330f1a5ec73a0eb869416ba79e86a9e7b4e955b5e99545555b37e69ec7c51b5cf40e4f73d62ae3fb9f986d3d9eb5ef916a9b6ee60d23b88229d24c62a6597fea67f9aae4f039ff06b77aab473aab9ab9c5f205b5cc67b5582a98ada37d80da317cb0c7ff86d23eae7b82033192828ae0e73ceabe03aad08aeaf8ba450c90b74c60a874ee3e93d1ae6d16b49))))))))))))))))))
(br 115
(br 180
(br 173
(br 146
(pk 9 32 0x4111ddf136e98d9947ebcf62b39025a20f504c9d1b0267e96497607d0e26bf051697668c85ab702dc6abf245b457ea6fb6e1d9fd8b5c5025f782c74728d05e697378da7a46bf84e43af895261a26bdc807f22649c97de0a496f1e219fbea8a397f3440651803f97c2d19a2c52727734e6be6bcf98768bff1fb75350f2d029ccb84e498a37a750b4281ec7ee1678d736dc8ae4cc226af8b59e2258567469098db74b8e6875f4741ff743c827bae03faee4f73f33caf2cea922291b2d0ef99a6545a15b89acf0050c924e9d9af2f5f3aa0926725f1bc7589c8ef6ceaa454d408af1e059746c519f7a1bbe2cf263473ae3ddb9df00f50b4f29242bfe2353f2473ebea3e04dea4b6e1f11e3eddea23a1b08de271bc057673493a8998c30b7853ad56b9e8bed191675bd1ca3829ff1a35d8adf274d3bf1a77fa8e50c7feef3ffa46df5e3f346cca764721a695cc62fa5e58e41c1ddca5bef2ed3b750371)
(br 126
(br 121
(pk 6 20 0xeb0b90df7aab8d7e149fdbad8a4f731cfca6828eaaa45cd1f2b85a3bce4813ba778ea9a3e1dbfec87c6fbef730bc905b998d83f3b1d694d19cb9a76f64ddb)
(pk 9 20 0xf4149b65c9334b678a3659d34bb7f23c947f9484c17ac3fca4f12384db6923ed725292ffb36c7fea7a2ecda69e4c6f139ec5315f79fd356746c663fef453c92f639757267b25664f5d6d76de7c727a78dfcfa5bdc977ec342c77099f951c04dec3df0fc88f7ac24b0a33c1a4768998ffc638d7623a45ecd09d34949feb664276f46c7bc7e4a1e5728b331bef9eb7cb5c260bb6e973ef860499eb499cfcf85e28d89f967c2bb1f13e94f5e88f53387dfc255dbe53ed70991c09c0bde4c1f7591da29f3d9a314e3db2d07e021333dee630b4ea392d199fb6c7c49251ec6f91e671ecd12f46f85d67c9f27cb466f1114b5be5af625246587e1ddc6f622140d04c7eea2bbd3785ab7d63327cc73f241affc66149a414fe3bab48b6c570fcb30c3bc6fbd84b33a7d8a111ec6c5c6ea257f02daef7532499f3c529ddbbc7c2de3f07ce75e3e1723a43f8df10ff0ab8e5fc5f177f20add3e7ca75e883a4d11f7bd5a259dd541a278bf265c928b7597734d7a52dd279bc4f9717d2421d156888be199a11172533e13ea0fa5ed87e3e53decc8e7e4973e5717db6f7df))
(br 162
(pk 5 16 0x1cabe7aea4f6da695f27afc15f2db030b9bd2c6da5098f1723208cbd74781e9721e5f)
(br 84
(pk 7 20 0x1688b1f564a674c51388eaaf9425c6275b27d0c5b16a1dbc2247cbbd0de8a2d5d8936dfbc99c3ed7479be6892bf9f7defecd721d7c5b553d0c8be871ea1bd8522be3e967be67de3691d255f4395c6f499a9e0985)
(pk 9 27 0x3cd38c65eed70987e2b5c9a628fdd658ff6747a36058bed720824964e17c1d6da49b4bbc1c5db09a326b2a3e39eb3bf996bd0e4add4b888263e7a87c6ada25eb9aeaaa968d9bc6d92099467082613909eb574413d133d38fa6f3dc95fab7dceb4d5b23f5c4a0feba6a3516aa510c53d6567f75f2be3257dd64d0135f1c9123a48ba94267a5b3e31a48470bb5b2d08cfb9468cc450ae798dee24cf82f508ee8628fb6da52a8ecae2fa4c16805851e64827e5b7571b447c1fe8d2a760785a4f9172c21ffba52190fe1e68da203f8c7e48831e177a828995f4bd73a8f9f71f318288b755f6bc2c7c2e493d55f40a769303e13345283e9628dc546c664b5ea8861f96da207052baa90d26d714886034fd1bd6fec92224fdf0a1e22d159d3e8d7de5da5b6e43751bab5c7e683fb6257181f8fb8a8df81176c503c3b4ed996dbd88b208f7489db40c0312cb37bac0fa5baa05276f9e9bc5d9f050fd1cae0789c3b27d0c0fcfabe57054b018876d9a15d27ba0f80c5a6f3d051336f5c5fe612cf84cb1493034ed355ab38cd5f736bb75b6966f4f)))))
(br 146
(br 153
(pk 7 17 0x1ee860739028f5fefd6e7ea4b09df9ee46490ed263fb758050ecf3e4f7ea3dfaa122fbe7e90d143714cd11dea498ee7a67f310c297e73cd7f1fc7ffd5b7ddf3aa2e8a59c93e9df1def91dc9bccbe099d45d253257ecf4f976fbc7724cfee69e752784dcc46f919826e6473fea9438cc62377ca58f9cdfd2ebf3d3f)
(br 157
(pk 9 33 0x11d09261f2ec4a4de7243de9532891f91e267124f5e3ca44d79bd5e2ff59d67ca4f2493ea5ba63268de2297dc4ff926030a04c3f7bb9ce649c422de2ff58eb133de7850f3ff4c984931bea49e636ecec4f47cbf51c968154697c7d8b562a5c0e636bd291faaacedbb9c9e7128b5cbb7f1bc923aa4bb388f955d34a1cc6516e889091f5e91469a848b4fe0a3ff1a97ef86f7f04fab9c5aefa48dccc4222efb9c7ed7408ee68cf2729da16370bb4a148a34efaaafe9244f310995de174a26df0b77847caa67dce2dd1294273f79eec2498bba91c65c9fd4b17f67c925d83a0a3338925367f981466859cc44beae4938b99e17e8cc45ae573fbd3dce51a974d3ab89e8b5cc9fc61bc5f278538e485f4d4a611e4dcfefd0f9e818aeb3932b1c5f309c50921131bcf27a1f184ca0724d8e849fd293327697052275eb88443d6494f871e8bfcc72925acf)
(br 178
(pk 6 24 0x23412131bbff22a24772ecf0ababbd3a58ee627bbec2fd18a5b755f198e4de8f239043e28c3b16bbe4fa8dbff2489a24a29a309ddfafcbc6230297c1387cc6895755f1993d7ee45f3f)
(br 197
(pk 8 27 0x9e0fbfa3cba4ce8622b97143115054dad71fd3bfd1bbe4be09ca415791befc2e8adc4f96255db8c137a1edf8e39afe0717c1d9c8dc95148e3f1ff5cbf132fd9fc78bcb886e134126738a1e6d3befd3f9c934059597636a7668c377a2a392ec132ea7f58e21f0bf3449f1f339c59fa6f7303c5f1c5e8e2cf07c4c5da7894f61e3d9ad71b8cc4f314b2d0ba4a977333c2b73dea8fc15d71b8b5167a94976bf719e6be35ce296a9725fb1be45d927cc6d126f445fd1c4c696dd3fb4d7bbf2b9f523cbe731a349a2d1e2d3c8052e078dd7eeb5f9f0094a3f8ee724e13758dafca679e83be67eeb8cc8e13c78627ecd2f8638fea107acfc1313bef256ba7886879141d7e5751461397d1e449c233f77de8e8b47f5f23)
(pk 9 24 0x3b88c936df8c1f2d3987792e2d70c508d3c4f14924168f0bafe3f051f13a367189dbd1e7f10c54e65d176e34a7518508926f47a7fc8fa457b8121f130717bc67f0ec167398ef937a24151c058c51ff5c4a5d91d3fac0f96b5ff49271448ee2648fa079e1239e573c0e0a75a7b3cd71f93ebe3313cbe11e265d253672193e8dcdee6278504e7ce233dd6fd19926a912b11bff252f2f4e73b8491dc4c9f297ea5c14f4fc4faf8772ff508fbce9f3adc8270e433f8265a255d8c74fb89d4062a38b8a04b56f2e167138d19abe971627dc5e8eb727a6fe327dceea710198cdd1167cd0467cc6711b4c44743fc9d610972a97c3af1efcb363296eabe334b189fac7ee4f90ce2b38fb27d7bbe4cf22b930aa6eb80484e37c920f7e5395eb0c514448df3c877fa127eefe09b3c54cdcd89fbaeea21c1f5f05d49a79a3238cc8cfd3fbf)))))
(br 152
(br 171
(pk 8 24 0x10bbe72fcadb0390277252c21b9f9e80d527f6152845d6f1e65c8f18899cefec060fd0b9e688416ad25c59edf91e94b75d6872fe37db62d9dcf78c2a8f98933fec249a4dbf019eb4798fb8c4586db7cb9ce413319a334e5ce8f4273dce8f02cc6ea77006828d90cbadd07c1f6354bf5ba7e438bb7e9609b788613e625233f6fcac68e2384d7e70bd925fb8c6e56eba5dd4f4272df2ae75f1c6de1705cc29a44c7b8ddf6dbac4c0609b8cdcbf7a3ceb83fccb439e30df450957daeae18a6abe9e0391734e499cb42d6196e043bfc21882c18a9bb6ef8e79b44631e19aaa49db11ea1ce8dde044b44de844ff6e5586bfe31f0d5750efcc22f46e0796494f71)
(pk 8 25 0x1ca1c2e8111711380a1ce4f62a5081c7cc4879a75d12a50e7bbbc378f2748c8db0b9098a1f8619a1c772da3da20593c179e3fb0cf5a4ea45989d4dcfc711e89b1826ef81544c6af889ed1c7b032b774421f029c7f790f927196a99714e31f424d221bf96dcdc4372787d3507ac05e325cfc4e2298abec310dfce392dde5438a89ecd2634788816e54064f0b86fd658263fb687f62d3d318c68a7f28bff459bbcc71e31cf38b7df5b6b406937e157ac6ed10357))
(br 158
(pk 8 24 0x3dad8fa76625f0bb75df3bfc6d73d3c865724018f42967a6e16cdca2460fc287d260f48d3658c897982eae6ba787f1b9e9e5ae849e191cf1b9b3c230308428b44294ae67b9b5c770c93dc7b60f8aa7ea92aad81e6117c5d016fcce950e4ee2c979581792f5084e5ad725f31fd8c9264f39abcf884e34d1c2fe0befeea34a04cb8feb67ba4c426e7bf536c0c49918469f196be190e0fa1c624345a5c5b1e6b6a92deb9cf845ad4a25f90384e463d818f997c325a78b6930c4770a1f9455c4acfbf)
(br 179
(br 113
(pk 8 22 0x6397e8d2dd6aa4a2ef92687b8c1ded9294f12974312f85f191e4dd7b81947216118c12bf0131e9319f2c0f13918e454a159d5a49b9c095dfc639220ab6f58be22af132074a4e5cec324db746ab49eef9261edd1f864c6ebd1269afb143b4ed5a795fa5d86b396707c8d9e294f20255ba762a12b30e1edd21eb631d12fdc910baf991b2b56d3b4d4cedbc78f74aeb6dde8143ec35b111176b68d9380bd6612376d5abf6185f311185f96dd4371)
(br 95
(br 221
(pk 8 27 0x11aeb3adc8f6fdc51e5b4e2bfdd1bd2edb7589d1b33c9482cad674f2fd93e9e9a37619268f7de0375977a2308fbf499c2e0939974eb18eaf057180d1e21721758d2c27bc9264627f7d1a08d8f0ceb18dbd1be0d397382acee3d1f70090325132ed2e23eb21b744acf43b3882a69d78a5642498f70249ee623eb0538926aa7ad792dde7a58c6296bf6185cfc21236e85cde0a0fb74091b4dccf4b3892e361fdb4720625d119)
(pk 9 22 0x4349afd3e4fb1893230bfff85463bd1fa5f371e8ee71510fc64219295e03548571a7dce23eb04c7c33396897e2fa78643ef72238a34ebe3db27fbe3746ecf17c9f4323f75a5a7c3f6d0eb3f728d4d08cc67bb95eb07d9e0666289832a28db9aa50884133724c457e3f7a4d2a98a36137328ace22965f0d5b84cc50b6d7e5d10db47a722e83144dccf778463db552233e0c88dc696bf5b79cbf195008c741718c52c2e856d1527c1437631cb3dd64d49888643fe373e8a3e8c74fb8db65fb0bdc478625d1b7137bff138946e8646370dfac7da7480d2ee7731310cba4f1845c6eb1dff9859e7599e9a711f05defa1e972f93486276187c3f7fe5f4988a3882f9fcce7ecf9bc1fe317462251ba4d0b0d2cc6138dc8fdca6c4de72e7018dc5fb6800cb8c56d8e7acde232ce935b5e89e4980c639f07e639f2782fb86e9f474cf1322fb9c93eb18f0f44b687c04f5b6c9304349b0812272308f8c6699))
(br 194
(pk 8 27 0x3c86202977919a1e51710056dee3a8c04fc32099741727269c2f4723feb1e99e27410e20294373ca19ba38b18dc5bad0cbac79569f8f26d20d8a56865d638a29ced8e256b878c3f75865261159e7a2e89deeb694484872c71e6396881d7ec318986a42a4032ff0bad5a8d39115b4a2498652cbe75b6c32d10321e23d9e7156988fc4e511beda38edc179a5f90cb59cbf5d8f2b6e606202ffb4a38fde38d48a9fbfacd1e32da060c9ced8de934f)
(pk 9 26 0x2da875e2e9e93ebff16cee726adcbe3f19ee2232898d3f67117d3e0096c4c019a37bc802b3db43a42a1bd8c26862d97429027a2fec4e3184decce1badbce318be6113bddd63f2188d3e727a2c53133f9fd7ca33d552612b56b3215688be134d4a1ef3e7850cb0ba960923c8f6301a68ba11bd379ee95cc4ba3ce586dbfbdd6010c8994323c5da54b0c89971103eee6cad1e56f6f94b695b8f8f25b0244c4d1383e4b1fee1d815fbc95c4714712b954ec2e47191f7b885d3c68c4c4ca28c6ad3938b9c9446449f09835ce8d9267fd86dd119029422cd3fb7e876759eb89e7ef0c93c2ec231c4ab67167ca4099c8be277b8fcf445ad99d2c46049993e18ab40ee7532791c4069da99211513f77f28093f19ead3308fff128c49a3ba5d9e3f21b9b0929308626bc025131918c56e8c3ce0c5739f807cce7a53df133f4977109bdbf))))
(pk 8 24 0x1724c944f88bbe26034d4b23f5c9faa5b11bdcc524823f0196c6f9f08cb07d452ed709a5bf04cad25c6fbe16b8ba23bf16e682e5f73c06db254f3f4f73931dfb6d778ffac4b42eb11bc89a3f6bd7d84d1af906b7526fc6624f6c5f1b73fd63185c66db0ecf21323e6188f7e798d2e5b6b9a4455aeb278ad49a5c5f43c4e230e3f4add2690a5dae8f96fe2767e134b2085cdc438f8b63d69f25ed8c47e2328fba3c773acbf9f18b6c4651810df0c156d834ff62e946c27bf72a8f390ecde8122b98ee4f45a4ceb23c637bacc75717e03173f841e3eb0a3adfceb92c319))))))
(br 175
(br 132
(pk 9 22 0x146a90543d4a9150c8b48cafe3e9cda42375dbe75415b4afc593437ab98b99fc318f1d48d2c9028c52e7e0c6748895e87106fc01f734ace878fdcaada9e9f0c57eaf95c0e14ba9fc7c27854ba37c2dd0b2bc47571181cfca94d259832fe9f16b9b3c11ba8fd3eaa2284b372a5737538315520b55c85020723616d58f9fd93cc40755b3c13b7a04fe437330a3de906929188b22cba15577a4234a4373068fd1df221aac95d1a7673b3c431d93f6c9a1f73458044e2e92a5595d0c6f5f36c8eeaafcbe081faf90c6246cdd7e664c7b3bf5547f924f3993887a89399479fc3e27552e8fe218f91caf474ffff5d41592810b7e46f349a0a222755d11b3112798851aba7c2d1f3ff7249e67fed9b3c93d649d107da2eb735b4c72133fa8e5fdbc272cdd4eb0fa79d)
(br 126
(pk 9 30 0x109ffa95cf942b94476071fab48fa2c342c3e55b55b7e2239ecfdc5796c0d8ee9d82029d1314779329c13a1538ef6c7501251b93e8779089c86922a6ba4f397e7f06dd615720dfb63b49194b13b7de4edfc2e1ffbe147e47349d59e33dc81e9c757f1b8ab0c73a73fe094f0929e3c47bf3ac925ab924778257f05db190fe84c41fa1424dee6c339eb0cd4eeb2ba753e599a55a3fd18d94e0a4ffdf714fed663727ddb054ce15235ce3685c2ad1826777336d83990fbf94b98e0094f829e53c24a71de08e33a1efeeb0dfa96d7ec4536b993d1a9f424b2adc198eb9cc77c90c782e9f924b87d1b4786e2a213ed1a9d59cc47fc308f3a27dc99dcc5eec1656a7bf29eb43109e632ee67fd1aa1257e9733be12ff6754fbf062c7f10fb64a37f588e3a609b4229a7f5746845608fe455bd51cc168a344c0711058eafe3f09988fee48b31d36fc134d37863831e6561fe68a9b3d1394f2672dba3cdf27b847dbefd388b4be553a6a3613db218448dd68f73c242b98a1e2548dd615bb2b1b8fc87c586649d5d69237344c677ff)
(br 162
(pk 9 32 0x8a070f9d416474a3ed7d30b66336eb98b4febf29eda425f86c263a87d281672a6a760fb7a2886fd88674803958778c9ffe214f3f80b7505d145cba360796c3f91746da13169883b27cfe4f6ebffafa5a2dd54f565f40fa5afada5b6b84cae896e9ecb30c461bf0db9a9d9526f58ab099bc319775867aa7d86599b9d646edaa48c214fa656b98e97108773e728df38de0de242b66071a214cceb57b8a1f1a245eb349a33278a924b5fa3c2eb2c079d877af831bf0544b9017ccea3b8281f3225bff4f4b8ef7c882453ff05966977cb982bf89f4af25dd6240e7fe0b016fe55f33ff72f901ebe4dd71352bafe95f374242cd9cb25c4baaefa79d0ee1b81e87a5df21683ecd52cad4c85b093f877912e63e5a745955088baaa7ab0cc0e2cd2f2cae17067a877a9e366e966f98589736a1245d58cd841744b9756d31d572cee2d6569a1de8bbf2245d0b96d1b478cc26e6c345805b7d56a72b97e0e422d3dbe50bffc895b50b55aa59906cae076d8def60a9b889bf9715494bb2c1b96c5989ffa6956ee6a70ca2c5d552101d95384023733294ab07b6d2f5fc1)
(br 174
(pk 8 21 0xfd399f2b8774b9ca7645a2be6fc1a7325db1c9ffdff26024b6692ba3d3c9afe4d0a1cffe3b90f54353d56d3481cdb0a05a3ceb1a8727ff40d86a121f036e5660ed090512f9230a42dd1b7fe052205a2da2c35b61e4947a6877bf40216eb6a36d10cfb87f750d95ef73f0fc131067d1b21c2966ffd0942aa149b91e0cf5965b40a68c4f5169d6fcb31bcbf9f31c6ee4733bcb127aaa95ffa68935252c7c92820afe1dfe43fcd4ecbfea30b97ca19d)
(br 96
(pk 9 23 0x3f894fe0766535b60203a02ada7459bc1722c06ab9e5800d39fc7d3eb6905168dbff68cbe51fd94c253f3098a736c64dbb69ce29378ff56585d310fee5c59cedbe641c12112cfca20746aac829d4bbd2235b5b7d4c10d982962339309fc42e61fc64418bc106416bf22e6a5c370ca2dbda32f94af85084ff2f95a33a4be53792f96fc525f9997ca69bc3bce8665f285d95b6e493a3b036fe19408fbff46c9d071b93a46065ff04970feccdbab1ef3a1442c1e60c9088dc9a22efe9828b960eca27b3463743d7fbe50fe62d10cb66bf2cdbaab7339f04465585063a36d2bf2d3bd43466bf8ff9918f560a57982efa288f241fe626cedf983f287571fd5f7ba49140cf82656975f1f25b04778ff6d1f84611cdbf2fdecaf8dd17f210a387d1b68a4a05f2eb3a0a47ec19701a9)
(pk 8 25 0xdbdc2ddffaa813094b9ee237e628d2499927f442e13dfa9246606e7f66068381bdb24f30545a551881e953dcf7a9397ea48621b16ba34a071fbf98254834c51ad203a5b1e60f386eae2bd384ef97de654f9a9195470384cc15f9296b9e742530d297497047d1a924f3bd7cde598942dcdaaf91cd28d7349568fd38973b8ab9c4bb623ebedb0b9b69f4aea0a4f491914e95b6c38781f57e9e68f9334383845305bdccfe72a7495f8f8c18fab2aa36a7025ba7f64f3fafd240444a2ae05dc16cdba0705113796c9faa4f3b95d35d4c4c13e6bea73fa2554c1754781dcd5f44a4b32a72ece816e3edb0ef3e6be6e378df55355646731bc5cb))))))
(br 185
(br 126
(br 109
(pk 8 22 0xb3a755a0da7dd6154dc37506dd6d727e3cc2b3976fbde4ebbf675a53f86feafbdee9f75837242e394301be2d493f2e619386796d388700b5df7a3cf62e8cbb8e9c247cb0670b7c8e8a86f059390f1be6ba08f2d18ea7b4e81cca26fbccc68ea48ea750d5c0d8de612ed6779138eac6ffc4c796b929fcde270104dc67f4d252d15c26f633c02e2b75c696f716d6862f9039170bb692f240dd74572184e742d1a39d3db75c6975b69de1)
(pk 9 28 0xdee4aee6c7f23ec9e4d1481daf25fba5e9c4bf74a2712a7472c65985261eb0cd048b231043625d3a16ddad3041b42eabb6b84c118ae7263ab63a07194fd35bbd54ee30ef3e56e1847ee3afad741bc8d7663b5c4e1dc4c293fb3fb2b45a6be54f1a23a9fea7f9d1942353bdc4e8f0fa7482bb574cc2bbaab4ad37d3aecab74fb0cad233dd0aa65cce22f9f14ad2ce08cce69355c1f7f549ceb64313b2b5519f5a97ea96d7168a84524df3a833b91f1cfde8d07e56fd62dd68c732c24723b3ad9e42428ad67b8467b9ccc7e2d8ee46619ed95855ce63a7dd70472972e3aebd16e614855543f970999e9aad0da3806226f574e473aa80faf8a4f86c1f3aeba1373379dc19c1b5722c1b6785a97861cb5fd7ff8f0a138d3e38dcebc0606281fca5c7e06cd22edb4e0fd5dba96e731daf2521039953af73311c77231e11dfa9d4ae2b86c564934b64cede63a7697196b595a16f9066465a11bc22d86c861188cf87c0d9f9af0727e74aa7f2dd742891aba21c14ecb08d821fcffb9862d5731))
(br 132
(br 161
(pk 8 23 0x4eae877af947a3a3df75fb1eebc1a2fda5c30aef5a30cc12751f3aad8f50c7b3b11e5c1759e11cb37aea873a8f812ae8f21449cf86de7c8f55c468f2d87d122203858461764eae0adb552679ff8f8fecba6185af528799a235b0125b55a361f4ecca331f81c475e2507eead1e1f21914b7f27bcb8c32eace1195cfede8f24555ba25bc25232d8cc3e0701d9e11b79ecc7423c81cee1bd9e7a1755d2e2bb1d13d4c53e22c3e9d7c95e3edaf2122c63571ffbd58ba00bdde9cf0ff33dd6c3fa916fa847127bcf83ecf0bb2f5f)
(pk 9 34 0x3de4b9eeb4eaae48c5ca8de95a56a904894de75bffe83bdeeca7c93a0939638238732bf5e4871bfade9d6c2396be6904a4631554bfb8126f8908d17860ed3af73f12d686f0a2e473dc7c0c58e7b7c2e756fb91ce4f74a3b8f2f5d73e4748e4a1f75f308fa986443dfd61f073dccc3791be402cb71dcf42364d8603474a9477519a366387d5c37674860c572abb3d4fab7dc2e3919a7da433598afc6224ff5d38464acf14e43f5bdd5f2b804a399e468a75a9cba0ba94048b9a8102d6f233a81a68bbcc1f0254e4a01aa1091877af8ba08cc59e577b855160171bc9d4aec331c3e67ab42aa77f5b13a33fa8467c663953bd65708d3e2e2cecede5d847cc6f8d886ac7231752d98ee71fb8c0e7bcf8cf5e4955d7cafbacec231527cdf2e44bad6a9cab4955034f))
(br 162
(br 161
(pk 8 24 0x8baaa4af42d8cde4b0ee635b2a5d4cc2dc2c34693dee16cc8cf99721606328380eab7c9677c8b4ee03736567cc595e6f1f01d2e6fbf65326561f39f26932862a9930afb86c68b73a75ffb8d0b43b748552416390b739ce26aad737b987ec9f45a1de8b211de24174632e32cd0ee970fdaad761de2d2145a167a1b25f14ea4b7d346d2ec77556326bad5b5c00f555b7934deab01b5ccc1bcb6adcc06af0eff24a4446fab0bbf32c739a2ed7c470da2d55c78ba2380aa5e8c72ac9685b1f2631fe107dec4638a92c0cf62d5c079f)
(pk 8 29 0x10b9ce7314a41feb168360a692778d8edd2cc2e9085ac6e745ba9eb8a479f374cc6361059e48fb7462c734606260f8cf5c72e2fcab443b1f0c2683d1e4a03d7fd02d89056e80c0faf5f1f2e76e9663339569ec3bf9f2ad7ecb35c0a9889ab8267ad74b1a7ad5622336195d5a474785c8c874ff31355a1545bb12b5c201204b5ce7186c79571fc8c8f26f5eb03e8ea2818afd6f308918b930b717516e30554b97395c36236f1a52fe431b695f875b1ae139d6e9c27cacd5a3d49268fcfa5d382e85a62de0c56e6a1639eb1e17523216638a93e0e31c638c76f421de94a1c5a66099bc0d98ab9575f2aeb4eb39a709f2ebc2a7974f))
(br 200
(pk 5 12 0x963ecb3752ba741ae7392b4ae4a4bf709a498bf55207)
(br 174
(pk 9 24 0x13fea5dcc9402e74060d9a34b9352a9def12bd3f4f51c9d5721c4eabb9a9dee038b137527d35c60129f5b4ebddbcfdd72740c9d9d91d1d84c398e89f1304994b30bb6f24cd228e44daeab9d2181b0d873acb8e5e93a2d88c126bfdc1a0258dd4f6fca63cb0e3970e0ef5e137b96d433288fc9f2309efb93a463b9c84c13049253c6f473f75c04836b7092749e9746c86630ed566121285cc260ee527c3de3bcea3c94e298ff21cce824e74f13b733e0ceaf244af4b3269e89c8a399d236b863c0a385d0980d6c3919c8657119ef541007fa1bd76252dcb3c90cfe1d8deb17f52492266bfdc1a37f1b912cb81b9a31995c62243577e4018f7e55cc935ffabec5182c5a8d3f89c864a369088bf434ec449f99ad726b5e58268e11e5b782672779d03b718fb72a4aa729e6c97e8da01eb8384b2d3ab31294eb1fa93a96f9571f)
(br 96
(pk 9 29 0x62aff7c469d6bd2dd4f5f20705b9d8b2b1f2bdba72969d8935e9c070375119fdbef1d8bcd8a08d3eb6b5eeaa756bde18f7df33411fba5b8413172be023f04ce2cd07c775fb1123f16e615ef9d4260672a40898b8820338b62eb83b27e69a41b7525ebb847aa7017fb2b8062b857960706c7e2dff9ec7718909e83ebf6e2bdf827b8afebbdc033ef91a48c019d21d5dd45d8c6f9570ef019ecc33107fa905ff8ee9fc135c6321fe587826122fdc57ea0aca3b1119c23b1eee44c9f3d4b8392ee3609e9ec36f085d0095dd48a1f01adaef857f42169fb150f823ceb8a27955cd268f986de30c7fdc3f970027ef71387f2c1a0305ae86302ccaaee1b66697147e0afd0ffc8239ac10fbde7457f047e7afd43a7c020e60b0d2e57c36fd5f6070f909cf5269bcc11f439eabd498204c37d5ffa7484c10981e7d0ef73055c0d276262df2ade7)
(pk 9 33 0x117820c58ce4d70484f5b3e22b692a6096c8ed7715fa2dd7c09231e4c991c456d8d8f096eacc10842ef5222d61815eb5bbdc8dfa8b6f3dd369cab03204de9a46cc582f91fd744a8b6c10c67e68c290a9a4a8d28c497aa7f7303d7c630d42cb304b62b5e7cfee61327d2f1e7503cd6086c9f57fdc7ba12632cdcdd67c77609518c70e70a160d578c33b826f28b732ceb4afa4f18439f9c75a8b7303cfd383f3946bf4d18c5d582493d92a8bafd8ad773030eea9756098dbfdcef5a762638553b4b9bcf292e6d72cc2e9a7b9757d132d990baabaa9458ea7e721decac68cb5b325c126ba4d74de57486695d4ba4ca43f4da73ec58663aab2b3cd695a9bcd173e0d25142daec37c204ebd540fb15cd342a317503186af9fa2cde43832c964b1565ad826094a57d30bab055b3e4ba7037520d03910fd69129fb1ab50fce6b8e5166554fb9088abaaa1d84dce4fcd60ba9aedf3a2be2e9dd17f23e45805ae8d89c0f1f8aeb1a75b3111f384f60248c6243818c71bf984e46fd46c6292ab9a3b113a6a2e7631c548b30c9dcdd51aa903d5d7aa757)))))))
(br 195
(br 132
(pk 9 35 0xeb1e864639e865c663423327c7c72062782db7aa2c422a23a5b57d100cb4f987568c6ea870f8049556a5c4e6f0650d0b1bd29cd253eea4f37a5d5bee664289775c62365af419dba713dd4f432a90f846854ed15b5fc190710c3e57afa2d27bff31ddf0c9fdc6a919a1c14840bb639438291842470b0c6b6be3aabf253e791dceb192db45caab4b32b9b8e4e7d390df950b3195c6e599e41bf22e8afd3abc2bee1691afb6bc6f4f18828ccf5cee329d0ba9d5cf343f63937444f24cd3d75b681c02fe44fb6b8dce3bb44e67e7412b08a525486d6e2332a25bbb6cad1e3f31b9e9d4fb664ed7ccc8c41a653deea63aa4af8fa9d2e3310d564bb7ee11bdefa4ea78c6be98e421516994d28b0f8cd3ea72bd1c2339d7cf7795f51e0fd9895f7f2be3e3323b6fe41324bb66da3f389d3f21ef9632db1e3311251ef50b47c329d93cc773c2c3dd2b6663d5ba7669278fd3a8f07c1)
(br 126
(br 161
(pk 7 23 0x2baf99f1f2a127f038365d81f8b0a80e23632898cee60fd74bb8703a6557969163e8790c3aa5c6dd1395f3b10feefe43994b33c4ca836e3fbc8e0ce6f11c7c1ff757658fe474bb64fb660d81c2b7d0cdf7a784bb7d47de46db252946f0d81c26f50b1b73b4b3e49cdb7f0b91c1f0d93dc685ba9e98e9c96eaa78f)
(br 173
(pk 8 23 0x6675ab9d687fb847660a7a5667b8b8f7b492674933e6dc2c473de74573f13e1e0590a167bd74aeb67d631b6e14b5c773c4840b962b9ef7591176967d909119f2d1f6af0eff22eeba5746924652e75cd3e6da497bc850b0ffa8fe4f736653eeb543ff5d1568e49e40cb2534a1684b74660a8e4bd7332132387c773919a1225b8502c94ef3d30f15d0c4fb7df1bc2d924309aaa3534efeb91cefc2cf5d40b4f86dc6269eeaefcc9396da5926fb2b1244c7db44520a75db70b96743551cf5036abf78aa3f1e752b8535d6c4706cae2b857585cfbe765b248f826db2d3ad28ae1ee9ebf9e60b6369a134f03)
(pk 9 30 0x4985a1344a910b1ecc2657d1577f3c26ccee1331a48af30eda588c420f290feae4a3f3181c26011487f318ee3303baf463cdb6effe07f44aee6db1988cfe4a97df07cc6e6963fb682ad10310b9acfa90b2d1fdb3098c27847dfcc1b491eb1c634fb29046c7b33ac467f152481f50380b8708ccd2dc80c9c3d5caa45a43a1223f8db43279c25ea1189c54269687b2b169d55d6d4f08dba074f93e1218bacdba936fddc52d9a50f40a58850b230998c068b7c95da22d1102ddf2079c2819ea0d2393d246622962375b6c4a76cc6960743c6329d69644974fa17183621312a4b31fa58e7a2379f01867a84a47cc73ee139e12750a4b39858ccd73dc87133a8542e643b94bdbae93edb75a16967de9ee3ad1cbddd4f484a938406e777c5ba211217f3a90839a3c60a339d)))
(br 174
(pk 9 30 0xae21ed14e95fbf24e4b300dc74e4d7f269ee96879c4d2371a74772b9c8fba91b68406373dfa865c65988c760c95d0f09b8dce7e3feb84bdf291ca97175c9f1311c271d344e79f99290314a7f79f6f05714b31bc956c926e233ddf793dadc3a4f70ece8a797163f2744c6f277ab6c764e9b3119f1f88c06a932a2c127b86c0ae3119b39d1ccb1f81cdb83a44721196091cbbecadb871cbdc44143227dee9414899d71d38f508127bedc25ca75408a70c93c6701be4efd5211f2c93aa77ef167b6036af56689cb6d0f2ccebdf370648c23e3205d5fc144fa4a79cf3f119fc6e53ce8291bc611a100f6e1213e9604a9e31bbd129088f969e4812791f605b4422fe49f729d660a4fed81b427a371194e43c70e8209a6a7d345a40a5929f7deab3c42d5591f2b6adc292cd3147d862b665692488fb0a4872c8e8fb308f9509018249bd69c176e5269eba26a9d0f24290d8193909a36071a6566e0df45e48d4be36d89a3ba9e48f263f53af18353a96072cd08b3250b7a334d1e73a8d340c7bb9f925d689f13db71f313a191fb8d1a4323b34b67b8ed76a929e4836db757f1f)
(br 96
(pk 9 33 0x575b485a1608648ddb569834e3e67ce10f64ab81392aad70525a714feefe42ad217b622f327a192b91d8ae63903657ea7c9f34e196dc90371e60bd8f7ea30aa6707432476db5d823e6091819b62703d567f60582a3d253ebeba90f3f0e2e090aadfdb982852921fbfb8daf36e1653f510988c15776de129dcf7d5a60983628650e9f45aad2414e56bee6879194e1fa9f04c16df6d3a23d747fad75065828f0fcf809f2657b60a51f5d3048c140c73a75f4c701966af2c43cfb6c1c119b7db6e9b6840e47d750f558323f2d1a0a925732b455a6886f9c352b1f6cf050f6e8efb6b6b45df018c44a0e1de8d02c7e9272e3077c2c0db047fd4719f619d5e0fdf41bf07ab19b637afb832c6de08fc3e639851d3a12e0cf8e55cc133236c66ace4029d5751b0ab44e3149a3ae3e6f2be460a08c67394a42a7a075f47e1ded17f2babe8fc467bf7885ce9b7d4f781c3e011d894c11f3907f5ce7c512fde4dd1050d8030dab89bd55d396eb9a74466f933a4577c95ebe9cc8c62e7054b3d03bdc477937a1c4e974917a9)
(pk 9 38 0x57c9d4fa1e0db8fdcaedb2cc6253a7dc90863e0813ced7d1aeae331d39bdaf198af7260911dc16d38cd0f570deafa24f989095fdb13eaeb327c62332142d82d24fd6b84db57d0b2b9c833d4dcea01f369c9f72d757c9af2192befe390d90a16878dc57e32cc6627d0bafe093e573156b6fbe0ccb41b00f1692d3ada199271edb040c6d9695c1c57e7398093c53b19dcdb740b5c944e7475ddb1ffe40f3ca16910b6faab39e3cd2058c47e3bff35f15f9f02c7e1972a598340f6cc2a42149fe24e7b1e09b7246cf078c9d720ee7fd4db438389616575693e367af57d567e4a60fbb99eede5f6d7b8404b5c4e4aabdb3de5c9d47668e73edb7bd687eae1f95c0e9c3dcdebb31ba33e6ba8d8532908e49c89ff7a707c0dc647d69ee7bcfab5cc4cafadd49ab051c26f2cd1ab687d254ef70531c4233d40e1ed380dcdf2639664fcd11ab8c431d168d9f6e8b5c64f7307d2a739a1ffbaa415568e83ff2423142cf93d49391baac8c4fad29d5c0f5f1715d5f5699cb)))))
(br 132
(pk 8 25 0x1298a9df22cc655a012544e42890940f6c313736fba0cfe51ba070e33ebe1d85b3fb9b3c8432272af6e68126d889a49573a1655abace9e00d2a3c1c310084bb67f3d73b0c6edd59fb9867babee68d8e7cc5cca057d8bb5992aea2703ab4f69cfc54fbbab9a9c5990aecab7a2ec9c9e6bcfcde03f191dce57afaafa2439e8e4a5947f0e89d2df6f1be3aafbef7327afa439f9045d8b373b46a761a16b38bb3f753dab0c6e30a5f7abe8d8161559d1d7d038fd2a4d030766eae1ca94acdb8ff563e43d4952deefa52ba55d022b87c0432a503a521f679addb74a8de4ae5655a784f5fdbc11d6adce813944e059cfdf3f90be330afa60a7a251a3f3a9e8dce5051116a05af59a3ce5a24a87219d)
(br 126
(br 146
(pk 6 28 0xca815be77995468677de4140aa5ce1506a761fea0e91df227367ee13d5c161668f18fc47d2260839fd5d21)
(br 152
(pk 6 23 0x23a3ed986739492111db0506fbdcf44eea0b5cdd4844fb67a92cae3136eafa756308a3986b6f494f2cf969)
(pk 9 32 0x7b25067230e257a91bc6e8c62471dc0a22616790ff9689eec63f166ea0e038f10fe340e72eae8c95a71891dc7e90298de41968f38dedb03bdd55c64aef9fc4eca2fa145b8f7feef8fcc6f73702d48c6a73c495df719ec7e222703cb349ee2771a58010ec6b9c0fab305548dc0e6568ab8a7209ea1db76d1048bdc7e1de0ffddb6f68b6b9a4ae5749b9961618ecf23c155d0ea91a65a12074ec7e43fb9970c8d2cd52223d7f4b139192c9d81df2413ff1d05222428490efe93b61b4fcd9d49f0b281bc64eda462471f19e870a5f7bd23bb37dff94fee57afa4a6923aa4bb71966858ca8b9db8c770b5095e4fdb39fdd7d42c0f8a5760d0747fc1c7ba703ee7abb5e079629d76d275312390b67bd3b336df7a5aa43bc4effc777c90a1647d3db4a7276f75718bef6310ea932b8d0b479696644d9a05d4de964631b6cd2e771afa471111a9f0c6f1ae09968891ccf2513a2d87ce65db1f09dcb3a739e044f230f2ae3bb6d7673fc9869605b993caf31db7df2fbdb342176ae7cd3c2c42c1c46ccb6cc65219e8e4741c1d328952739ced6d7f3ab0dd1bef71889d594c2071391d0209bd8de4661d38bb42f98de956d3fbdc1)))
(br 146
(pk 6 22 0xca3755f39fc465aa854621d985ff84c6f55985ce072244d2c7714cb3f048fa22aef52ad0982462757dae3f4395ff7)
(br 162
(pk 9 31 0x1a2068fa3e56cfa96622cd3fb054a4d17f16b990a1275f84f62bb4b6dae30a58bbe34931d39e44a29d2d5a7b7437bc96642ab2329c336d00ab63cd5a4b67d4fedbadb00806262316b5cdc11762d7ab5167a0a3b8abd11dd8e5b76d1a22accc32336d0be45a7531e59b60e0feb64f03a5aa7a877a2cf51af92cd86ae9485bc3e31a28b0b31112c32518c5d4d61818b76d08a8fa454fd52918fba7b224795b25373494e22b32b48c5a75118898e32d7411bc44b67f27845290bdd569941f571bb9c0e23870ee814b7fe09ab91db6a902cde6935db637c793cbb7355251944c2d8103f38f6b315f8c6dfc966692b7cc6894b4232984650701a59112cca9a0d5f70c446530b9eae077f39fa86557d9879570391dd512224a0d27c2c6cc6163471ba5918ae4b5f0958473d5d1d0b4b06d38623fed88eda30e597607058ad99768d905347cb63d5c953ab944beaf4f862c1c63f1e133d255d55e9c1da78824bb66dee9d4f4e523abc1)
(pk 8 41 0x1f25998e77cf696e67b31ecd1e131a6ac638a8f9462b1f497528dfe77fe7355c589d2ab73e77fefe0f6f27bdab7e773175ffa2cd9b18ce7384b6d5c57313a9f913ee12b12447d8341155abf1e0ada42d1390c418f2c06c7d3fb9ea95725bbeb3068fb1f9ef94833f27c9f2a12ead7b6dfb866d88a351e96944a9663110492c7cd5a62aaa044e4a8048931a51ba6754e18fce6be75ad32b924b07771be5eeaedbeffc978642859ff1770f824b927cd7c57ecfd956033dacc950f2be2bd5cfcaf8690459e89cb5ead12edd38caa707)))))))))
(br 175
(br 90
(br 161
(br 139
(br 113
(pk 9 32 0x87876d85a62a735288a5ce1b1381e43b49b7cf10e1b254d2e77b136669e8c3b890091adbce895b6666d8314bc66ab02cb35fdf68f3dcfc6a44eda3c0b6dcd28e2bfb4db7b839f26aab4d1fa3a310391d7ee7570ca17a354f6c0f5589fb5714833da7bd384ef76ba89b3dbe76b481e58af1b3ff6e6451758657726b24691e07834d2c32ba598cd03a6619d586382c1c1d29703ed8ab9b4dd70169a8f2baac761281f12826b70ad95a3db63111c1b0395c0fe29631d35f9ce2c6c374e8290114631346b24a8f16d62d463908c2af2b98fbaee7ed15edb19a997caa4aebbc02c302cd28f03a9a5b6606aa66c890d936fa46a3dab2b3c576da34a9426b79d02c421553bf25c8edb0d039362b11d4cedd1e8621fddda4aa242becaaf6c3b132692b90c7e2bdaa368f498f996e6bf3f2d31441cf783407a90350a5c1765b1c826ccfc93127b64681d4e67aa4847ebf20926db6a43aad52414bb6cf78340ee792d94858fbef5f)
(pk 9 28 0x14c5203bdcd9ed8d9fdf2ec829e28631e479fe5d25c191c6bb481c7e49d7e5cae9b198e2a286dccb2b1dd1b5b195eb8ba5a19eb6af81f567260d21df4e3ba9829873ca59bf09edb2c5b6cbadf5f6e2c6c181a894a19fb132592b3c9a93219b65f6db368cc940ebf7146dae3f35e6db86a5e0196cadf954caa51eca709ef22a36039993fdf32c1d01f0dceae3e4bc6ab2cf21533c486a651b4795be0f05209cd81fdc7f81d84511711242e7d98fc960e8e9151b367daffc3415efb961590a9953309451b54bff3dc1eac33e2612168def125e5be20c6c6a71133668a4bab3fff7db02f2ddb6cd4deeab2ba3c365f61332b5b6cc18cc9682acf6561346c2adcbeca3d86a6ab4189fb577b9d1cb2dbab7298b4a737ca290555be623e17c8c85484d9b334d343fffc67aba5c076380fb60cfbd7cb2ed6b908ee56fa9f337))
(br 111
(br 162
(pk 8 22 0x9b03683f672c848f37929992c5c07e561b5994d57490856a75655ed84c1ce3383c2eed96eadb7309b2bbe9362bd591e6d254faa41c4499a9afad995e1c64d7d6da75ffb01fb77547bf97d5592936268f0d89d5f659b77f2104f6d95904070da166d9a624898f0d0996da58cd3a03a51c20f4784da30f136c241484b7967c2ab42594da17216d836415326d531255e575d28da2c845aa906905b6cac268f2ba6124b5706c0d01e72133e73bf917cda8b259db9fd9fc9734adf229796452cac559dfaa99892eea03cd2ad90ca9905b75f)
(br 126
(pk 7 20 0x39f1b09836cca981bcac14cd8d4346206ca627b6599d2cc24b23284c528bf712a2826ffb0bf98b3f573877b9b6efe06c571553068cbee22073fc78ded70991595835093fb9a6da4b2f72ba2cff83)
(br 186
(pk 8 28 0x1b7dd4b366f862a16efaa40b570a427d551f6af6197df3a6c643f6738ef0be7c3ed44abf25581e9b56f940b7d88545a18ac33bb99f3da3485a6d9a0da6a7f4dab160ac324a5b6b87edd46150ef656b38ee6a559a5bdce364186d15cb8becf91597852e6ea190705651638352f559b304bdcfe324f8fd86d151077d17aacee8b734d0522b27c994488ed8697c97b9bddd5b331c659a599722d2e190723d5799af95f1a4163bbe4db5144a0c0f03d3)
(pk 8 30 0x716687fcd54afa66cad71dc84a2d4947e1ab2b79b397537c9862fbec6556f8c7dba0c10e1219531fba8cc54df5eebbdb77531d06ca0e57af87086c0e8eb9c6aaf0e32836e77bbaf339c06c5df0da19450e3de65073beb3128089ae686bbc3bcb31dd862f0bfa8b71952a739320ad6595ebd495f025cdd48266a61341ed8d9ababc416dabef72bd0e06c1c340d8aecaed46d569d09a3c88af6dd4ca2e60d2a4a90db9c32a6ed28df42fe797d09a9812662a76d060e8b1472b1f8a931f747844a9a7d44d07a2c7ee790c0eae2b8c47fd99d3dc1a5719eccd98c40f479a8bc1a07b6c4826efa86610385d13522200f1be16abe976d958992bc4594ae9dafb1fa3e7c2ba3acacbecd946245757aef06b66588cdccca9f69))))
(br 103
(br 118
(pk 7 20 0x144eb52d753219d3edb1efb3964b8313f2d1c68d1d5debec1b090bda9b6e203d070e3aabdef7e258be1d1eea830734b1f4366f61be4842e8773b6c2639e25936ba7cd4becb3660eed6788b714c40e21a5ed9d6f748a2f0829476183bd7ba586ed214cecac2bae6bb57f1a5f94f790834c26adb144fc0f5f)
(pk 9 26 0x9b4fd7d12f720b0c84326d3e799f28a0d8b10ad7e4547bb59e4b711df8f57dce67afda9bc9a6276e56b62c40f15c3f5126c966d54836c3b26df67978e72c967f5f02df6906d8175be6f239a5cf9584c9b4ce31ab12d5c0edb7ba257d65644353891bf0ac58b147eb8b1559f29a6d5fb9dcd28232d0e0706ccf1890ce27f9bdb6b3b717ef3267ac573379c4ff6d86567a811a732aa4623b9ef251ab99741b3ddc4c7088ac967bcd510d32c1b67936be35195b3fdb6294e862690c5aedb1f9d881d1e697391a3157890535f2a7a90918c74cad34af561a53b128e07dedf515f9ce5e53f55ee903956ae46b4831674eb5f15d8e0ce1937cce7172c6935d123f5392a895eeaab4791cae1b3329b078bdd44876e3a314ea58a28eed4595c47f934b0dc48b21dce8918ba8366f51479133ad426eacbdce420db6c0eea8b44b5d9efe4db6c27473099951188f72316130af160f1479e2593a129d2395ea4960e2bc749d3fd04312ba240f13246be65a12076526d3516d23a91bf194f2bdc0b7e6c627b83d52ea130a48a41667be289ee51db145a468e6ceb7e73ef95c36218f1c5126f238c56c690cf5f29c3b9775cb232f3ab83))
(br 107
(pk 8 26 0x6f12a475169da58b76c931eefe839b14d06df3bc52c48bb28d896ad5f21ba93b0dbc51b45285b5dc981bf72ef794d1c19b7f5b94efc7f0a53a9da5b3cfbd3a14c744df157da52592c6944cdc185be3f14ebee5d5936071f94ea45a28b291d1daf95f43836db4308e077f7deab0a4951fa7c6d21abe939a259b5366d97da9db62f77d5f531de5aadd46c4b126adaefbad92526d0ce4d36fe21a4c9c726afa9cb24c17793110edda57348b57d052b3d883adbcd8364c5eab6276db7f17497349aae4d0d936c852ead41be2dda3474c296b76dcae5be2bef5f8feed6aeae226c19a91ce2ea5b13)
(br 75
(pk 6 25 0x53ac8b4a27b13b55f46a25e11269447a95ee91fb8a57cba3f92b3caf94658ffd40f3fb18cd09a36cac6d229c47f83)
(br 91
(br 113
(pk 8 26 0xeb2cca8120d2102d560dc4a9aad1d3fcb6570381e9d67843d6fffeceb7ebe73a08dfee00938fc3f43d6d2cdce2f7fe4206c979be62576dba8aedef90ad0cab7844b014ed564127ecb144abe5d00286511744e577c8cd5661cb2adf35f277b622830056d135223814b3c45b64c85e0b475ee8fe289dfb9d55c5d3ad7db63aa3bddbcdbe2956b657cfd1d49866ff17dc66222f7559dce16a12be2a7ff860a8ba029d257d2c6257d0a9df84e1775b8b69cea37163c49a6c14cb159527e940d95f9667905b6a9129748f2e33c334e9eeeae72bc654b2c04afa4d0f15e87619f81b1fa6e2400abe950697b61888a564db789c68c0f32a15039272f64f736d5f967385686c3225661e2bf8facfd7)
(pk 8 22 0xa9012d57da8959a49515f6a85be45f2cafc081e5706efb619a445d6fb8b1206d44fbd2cbf2d6f1bc3b1fabe6946a768e4b7fd9660c5975a903d0e59f7039640f2c414fbdf6cb35f0ba3a4797262abe144ed4c55336b0e5c192e3c848203d9e334d9aeb84759d4c98b5f3de6ccf61cb35169bc62eab61314bdce07b2f71745a8f41866db1d8b15b28ba85226104df640dfde8e9952d995362d354a54a185e16c5abed9baa3a9b2384cffb4790cd4b69319e963e52121962db59ab))
(pk 5 18 0x3ff0daa765d6f89c3bcb3169f535be9b1384cd5564a5b31c3bcffceea322d5bee4c5a4b9dd99)))))))
(br 173
(br 126
(pk 8 24 0x9f7c8b984cec76c8d68ab8c9809ca6c6dbfa75090703624e8491cda45df8e6fe43d52ccde723f26aacb769352a37ee734db6f5d1e4d149f2723f7bd69c7ea71cdb47db86d73105c7924b9d80faaed201045a41c9a922e8e8ad97cf0351c23f1ce72dd4440e43a5bed9cccaede0c7bbf9448eea9d89d5a6f45878c19662c866f09929acd73b3896e3a2ace9a92f63bfc71c71f8bfba764b079709c2e75e6453d87da3ad864d066a5b1476e1c575790ee4eff3c8eea1b)
(br 146
(pk 8 26 0x71c3a5d1fb92a7b7fed3b4b2b92d1c924ef9b32891120b72655bcd7fee8d549c27412688b3baf9a32352e3a4b8d8430e2229f31103cb2a92e6c4813fba772dbc13df66f4090be4451c059a35fb9ebbc855e714deed7227653caf98da37b48b4e68a784e3a1497b831ef2526012de35e6caf125990be48aaf9ec965a553fd9949499ee823db9430992d064b5891524092084c6dab1bc877b44b451a8f0129567556a01696071450f09acb99a30b81d3b179be6fdc34539646a5916259e44f5268967e52144f1deeab21a3a9d24e967cd3db445a715cbfba8da0f)
(br 141
(pk 7 23 0x33d291dae0d95c44d2430681c4ebec8e0d7f755933c2657479a3e3b2b1b47f1feaad8fc7f722bb535e0c7f2fd9fd56709c99b6a816ea08cd55d9c9b648183168fef655459615c660d349154c447b87352360c232c498298d3ec97f620a6cefe368366784d562d9271d243864a5a6cf7ad3468ebfa984c1b10b3c0143b8ad7553b1975592da9ee860f)
(pk 9 32 0xccdb43c0f4204866455f1dc73af9fab4e61c21f8e70947dd2ebf558fce3a0ebe690396534896471fde6c09239a81ccce8cd2951c2d2b199e5174457e691fc1e3a26baba8ce4f6fedb1f6d72be274a2d735591e4895171fdc7348b47d865c522ac8ff240edb3da187b7f16957ee838f1061392bd1a3643239aa3c67474d29755ecc41abf35366a192185c7f117fab94c71ec91d1d199a88b32519aed8b07fad351b54ca3d7eefabe0934aad0647038953e89c2e2fdbfeb8af175415d0f1a976cdeed2b3ac1d907cb1e538eafa5bedb96641277c9841d06d6c0261cf7071147894868fe389cb6ea9302c9c86e6d1d26d0c0a437249335199678e19bf36341d2e99b7ffc3aaba9c20d47e64666f6563fc74f67fb1749518da130396c93d4d19db2c2e59078bd1e9725c1935c20d146afb97d9691a5b03c0ed99841a8f169c2849a41b599ee973dbb5b32191cd207e79cd5caabed4c9343a124706cfe2415f12fe26577b9a12af91c2e8b2241e6ce595ce135b9992d6c1acf))))
(br 179
(br 113
(br 141
(pk 8 29 0x2996c96c50874c5fbd13c259a3a6e1c69917d89a2de83594e99a26c958afb1db8deadf4d4e9038ff44b311389266a835922934c407678a26e968db8fb7cd111da6951b17459dadf4d6f89a945e3f19b6fac568c5190799332de99cb16dd9591cd5b6b3d4659d24fb0b31bf5b8e2233351fb2b22acbe14b18f392419dc726ea4cf1fa4a7647379991ffc74dd3b1fa48b68e2bf4ad943f1da0e6a368426d367bac7ddf8e3cd75b2b492738e1b9848d69cee40d86e44518fdc719a59fff38bca64324dcf7e146b32376c3fad0b151e6edcd1cca6729ac5f62cac68cd31353946c7d917930251490d3b5789cec5068d92687c95fb73a59666f5319)
(pk 9 31 0xfda2966967ecf2b1f4451b6566a454b81e5b13aac37b2cca67378ba67a49b65f90944d9d48761bdf40dab6cfd631f55199e3edb326cddb6cc9265b28c49fa8a8d81cec634bea16cd6d351b6f912b315ee4e251008a8ea407bbcb646f8ed1b24fdc7e26a524d52d2b4ef1f836b38ba4a8d1b5f4cf6cc9b64b6710364deb6cc7d90a3667aac2900476079b8ce2a51abbc02ef8fd1bf738911eeaf5f4ce98710863a67cd49a67299ce4d67cc4971688dd1f06570926e7ea63228914c71ba24449377cb30f5f99e14ab5677368d50cf26a1d3af85389f71c44dc4fbe8885a26e59c68eb79a533f4eea49ded886be25cbf6de9d3348f376794da885ff99fc70bfab52a7959ee5890d140d6fd9e672ac94ba2a9a99e22e56fb1d147afd338bb2442b68869a7657b2492fa86573531ca6d18971ce3cedab757ccf2cce53389bffb93bf1c862bec6c9a25d1c5c73f14988b3845b3b3ddf198e31a8d81c8df5d36ddfa727cc5d385c75573cb))
(br 107
(pk 5 11 0xdeb4369360ecaa90d34ce27551796f45249afec2a3a65d13174674a6d155fd)
(br 101
(pk 8 38 0x36e1bb9c026b5959ca9f485339145d1466d0dc52bf3557df629a42899a59a1edb75856071f9c48a226f0ba2f4fdad6f91203cd38bad3e924fb0c79c9a71db97f62892cf419bcab71f9dc21a933dc9066e06d3771154b39e975f12667bad2ce2370384e3621012efa59b56d390aa0d5fe383b58a9a177a8c2a2904ce2eb33cd5124539436cd6d83698afb1ad9700f57cbfa0db4c9793109394c9b2e4d7103dc74e86d15a0e34368711bcb86e711063d0267f51b6e49a146ace9d0b852ad4b25e0c5fbacb3974b0995c2e9b4e83cbf62a1bfe89dc9d51f79b8ff71350dcaadb0af9c849375a765e8f37bec51a321f6e76d908569d24d3758d436274799e6f1072cd4c40f0db5a98a8d07d9bd9c934dab)
(pk 8 37 0xd15573abe422f37451b42adb3fb2b7d360f63a2b69aa5e666a671742f215faceeb2fdc56d396ddff90d4ce3bdd4cff3dd26175a2a69db6604a1e8da90fff76391d5f0dfaca71b59c534ad4aa26213f26a3c86879338dd2abe72bf002377950b8487ace9aa6e324aab316d932c37152bebf5b9703dd3364aace8da4a4fd8958761722c92b99e96598ee49be55bb932c4ccad9fe157c29723e924bcadf146bf39388ba2b3be1a9fe2b2199e894b746e3a355ebf687b6ce533b932490afda369925c554adf2cc2a2e8c89ce4c26714daa8ba9a1913c19675568a0d2e27ad0c45d079061968a75bc638dc9b4c7713b5b9e2967b112b556a36aacac0f739661541b93174de5bfd))))
(br 146
(br 113
(br 197
(pk 8 27 0x1338e53b33c7e4aab26c9c893e59937b953eb1461956b1a0683bd9ee73ce2c4660f346a8f67b9b9aa880e0f2bdc3aa51ef7e38fc93afa1e3de3dfc95ee6d16647b47db8931f282d5f23eaadcdb30257d06cd89b41f1d044ebf1f90644d19528e41b8a248967badce112f38aefabe68deb23725558de4eaf86ec7016f744b45df9a3d9f8f7839c7227bd53df9c9db8a1e620a31698e0f7145d09b61f73ff39eb3321a074a03ac98e721d8bacad9e3ac1e0271dc51695e0d03bacc3ae61b512bff4d758ff6a32a0ec3e78ff8d896be45419991a41a06f5cd2683a0cd4ff3ae994ebe4e1cb444e5e7fd85f6586cad33a9926fabe45f973fd)
(pk 9 26 0x3f46e2eacb0cf93beb325367e969ae8e2ecd1627d81bdaa61d8cd38f867ed3218a22f619ee34e2baf99ffa37b4eb21e8845c4c38908b9985a24308987adda890df73ff5953665b772769c7f7689894c4d068545ac375aabe7be465863fb838f6e69647357fed56fd4514535ffd7c7b26f37e8337b8132c0e73893890fc7a63888737443ecd77beb23c7ee68d8c7f4f6688aace2e9a2c71f68d57fdd2feba95b5cd57d80992e28dc62272cc7e3ed95ace458790f732f39b446e96bef6e3ad289d7d390543fd1f7069d60e13cb35d5ce39269b29c4aa56d3976a7692737f9749ae2146d51b2226a1aadae0f4dfd3549751854315f623f2bce4b35b46ebf6b391a7bfe9aafa974c5e7b1f64ddbd9344d19b0c7dcb365645393df985d7b59356f059ff8449a5e7b05b2b35228ac9b14e6b0c62091860bfd012ca9670aab83bded3a53381a4731cf625d0167bcac5a3da292c56533ec7bfffce1531a0b070317acaf7ca981c880f5fbf01cb17591ddf4b6b8dd5524d5563ed95914f6e77319b8ecf))
(pk 8 28 0x38e04b79c40e0d33dd6f92aebe7ccb35492f0c72b0b7f6c8846d158feefb22b8ad131d349237a6d95528eb884f937a48de923e6faff1f9b92abedec3fdeddf273ac8ada4746ff92578a41cec2775b1c55bada28dae05a35652e6a6726d24b122b6ee4cba20ccf44e4ff4349065e855613aa41b45c4833f63aafd32cbf662f309b4de65ad70ac2a133f3f972614b5c5d0a92698bf30dd46423f2f47abe079a751d33e5950bdd68d96852e773b3fa089e244fb9ee841caf77d56bebfcb23479bfc454d564dbf1137f7d8ff727b989cc34122168ac42d55b79cd152892cad1d13e90fea5b8ad10a8c57d9b98e810983d99))
(br 158
(pk 9 29 0x2a8f60ddb39f47886379706ebbc323313c3afd0b17aac1b038357d3f423c32c19f1c2940a6b674c1f98a4ce386e0e1bed8cd2d9f24ae61a98427b875506aced9cbafc06d0d2fee072fd28319703a7d56cf162ae532fe5cf72c4fa121cfc87d32b85e8a14ab52cdec8db9aa54b3fd1b55179ec498a3da117897be77f0d3b0bd91282c594afec253f4b61bff188bad72d24c4a865914b2b22fe817421ba5d140b40a4c19ee4ab626e98b552534255a9945ff90a3a0da5350b74d9e4a88742a6a933cdc37fd10c579f49f314d1487df1bcb03a2ca96125f32a7ff1ef6cae598c3ee511172c07f72b9f8f632026c8e6f92890e99f63de9834c26ae7b1f4aedb0c9450e3ed868fa5978421935cd524a94556f787a683424b71c6655ab6792dee59a1e7ee1b2897b4370d8f1593dc5460ba6784c2837fe42256781c1b2bdf8784ccc3073be5ab38fb212a4363d909f87f2e29a1db077ab8c7721f7ee02dcf7ba5ce4794f099e960d2bb9ef7c717f538fa02d86573281dc717466ed3c2b38fb1c8efcdf38ea6a20a61e06ca2b316627bb8e937f)
(br 200
(pk 6 19 0x399bfdc6e3baae59a84c85b6e3a5b45ff8640a5fe9fb8dc8a535f8bf9ab5b694bf0d1324b71cfc38f2d1d44b6fdc026b16be92a8f)
(br 164
(br 113
(pk 9 26 0x2b8614377cd27277c8aae0cf3d482f65220adfa37b54db6fad4c8b0aca2d122a9ab5b672dbb886396687318900e2b536781ff15ce7f947be8b21ab49334de9b16aa45d3d9e11f667a2557989299e4b8c3c7169328e26e17accdb49610bce26224b890cfb1a6243d897fe9ee3b3ff72c31a41c54bae6a1edbf39a887616959c22647cad9944d2d72ef656db0c0ef747badec1b952ffd1ef6728b55b6cc40ec377dd6dbb3c890c444bd8c93523ea2ca2d9be1611f6071138d30bbc57d63ff686eb0c5c6a51e38b486ecf0f6c2e4d431fde8c350ee9bf5520de60ff57856338c54c3b5f50e7e8461217388987352cc7ed5b912f0bdcaeeb26e99537dbd936ce75d5153348862e7711a31f8e229e64d18b9c120acc7db8e6b4435335418fd862d29a50c452ad4973fdbf)
(br 185
(pk 7 26 0x4bc9aae6e2a68bcc72fb2bcfc234c2a27fad5267a1dc98baab0aa6dc88eb61dc5333c7f2e7114835567f69be54b7d0ee4c2a9473724ba9bda295c3b167933809b35254b481c6a4442e24bd31532ef6155595d0e62188d65d6656d36bd91f877b2b21188ba157461d9a9fd98ee2a49153554455bfd0c4454ca71672d72ccaeab7e96c1e4d4daa92e63064d1896cb42b)
(pk 9 35 0x1863f55739ed1a2bd06e24fc94d7e8c43136d34d55454c90691bfb6074485e6234bca232e3fbe8b30c4b2e2e8cc2728e286720ce2647531bcbb66af1932afde9b0e18aa42a2e9666153397fedb4fa3e86e448af97b28d8329acfe86ede419b61d8e66dc523a6a35852df06bf4826a7127eaba3d71b675b6dc46143977e8dd141ca9a7d551bd6313865d066f7e9ac7a10dea69a313735ab0329a3f26b52cc0f569bcdc8a5a095d97c20798ed9a0ca21573b326f069a84eaa11650cd106369a8fb23d518b8865a272b387e9a6e490587f5a212d5322c586e8b5716552d73546fbadb346b0c1a26556e72276d0b0bc1c6fffd0885c92eab3959b3c420093699e8f3fc97b285f79059943966e4c2aad0bd16aa129be568864e4e714a9aac5a374a5b12459ab06531d9c5370f95ecdbd77fe857d9315ff8169b5f692efb92afe8e5a8fca60a4dd286ea6534a715b108fc345f7fba3cc2695e678334d2df424dd69e174616e3fefb1f66f37250a5551a7140914b62b)))
(pk 9 32 0x4a59212c8fd7f1bebbdff8565c19d713b5fa18e9665df4dcce7ed8920adfbef9776cb1c73f2bd12395976cb8b06325b6ed2cb6d0965289ce5ff97f4db337855ccb316a4cb22b636a8345a21cb59e6ccc9cca735999f12d5656ad6ccbf1491445373bfc9884b44a6f5321988446e99d4db37de2a1692ffe06e8fe85fcb4324ead9be7244ecc7ca2bd844577ab69aadf247d3de2beda3f2987f9bf524b784aa7d9265dce188465978c761f1c3f18bb61e1118b4473fd02e9a5cfd37657f09a2a20feda2fff69a5ca2195988d57a37dce374943ce444d3fd06b6e3f4210ff4fd96ad0efbe71f6c154d6db9b8a937ff7258dc25fe9c8dd5278484b12cc82b3b6feeefaa8fb7f56b9cf717edf129ad12125799355b164d56cb8861e5906551978434f6c7eac867dd166da130899067d9a12becbf24c26340cf7edb9707796bbe1c6f6a25f8ae67c54607dbf0673defcaa930b672efd7dd2be90b986e1d3f52a61c3c971adb478992221e378e73caf253feb))))))))
(br 105
(br 161
(br 102
(pk 8 24 0x2967a6a98fc455633e5c2f9d06d53374a6d99e461b81ebe1183cae2b9bd6c4b8ce87960a4973adb11abee8d1e99e04e73e103b3a5e87885451e22bf26d5a981e66559bd0296b393417678fd5f2c426ab970465c1f1a2acb9bc4fcea5f32b3ac90a989cccd5a789564a313d1e97538cdb64fac3215f82be72754eb25ee257d7e03ead366f27f339c84e2cce33e9d645d39f26157f2360ace7cca5b3d5f175647759caf99f4ca6e2052feaf88cae36b2b8d262b32822ad9e27db333f2218dc8567981e066b62937a36e7342ecf8e28f2528c2f656cc8968afe9a4dab5f92ebe5b977b)
(pk 8 24 0xe657c0bd3affe54e778d1ee5c172d0aaca685611d368ac2aa7f7038f646a72c5937db00f37a0d5c467b27d6c22ca37bfa9a5c1b6da392e430d1fd049723aa80db79b8b60ef066d57caf9b9653d0e42971715d04571d8ae4b121b8aea4518cc0a55f9725f6c8f474d9b71b03c263dabe3df362342c1b43dce84afd6c728deb75601c97db1fe247747bd962bf1efe699121682b14cd82bdb2ad050b5326dfc64d6203d7c36d910f5f173727c9b1591d3ab25936a9d4d3c349bd564aa1247728b71d3f9640f9d6d84cb29fcd9e13c217f59d3eefa576cde370dcda1b798fff23fd8a2589c883667ad8de13bfd30533a73bf052a6f64d9bc6fcb7218371e28a9d4d6472cea3cb706229fc9e0a44cb6bf7ba05da8f9771))
(br 146
(br 118
(pk 8 23 0x1b4f0a6b6f24077132a41a73be9e3c2d43fbbc6ad9a3d560718e15ee7b61228433522f1deefe3c2dd039a47f7e052c4a796bf24fb944346a8913028f724feb2413940e0d389127dc7422fc07406fda192a762d9ace654e11f9045103b547aace2a7c864f09be6af7408fc4fe38b84f368f6cf1fa0d64955592905a3af82e35bf653a7d3649055f3d9fcff61778a0df5f9a8ce506a3896f6f700bb3c717e6def9a8c2959cb11026f5584cd5dfb2892f1ff32510da9e228aa9dc84355921338bcb0a9fd678e09)
(br 100
(pk 7 24 0x8effcdc50aac805024bc77bb66332791e3f8e53d088593dcbcc26cf1106de3816efb8aaa433da69a3cd1e2e087cf8ee4d351e42f66d440b3efc15b9b44772199eab1a88a110ecafe7c1594635053363709965cafdc496396908f5afc6799bdc518687342fe87a6aceaa9f0baace236a282e4be3c18e3f35916805c559d540266dfc94e535a7)
(pk 9 32 0x5383455e58978fb5584c294f4ce2eb2b77cfd28a10b69f327624529cff0f0befc43dfc2663852b39157e4f20c5762ac84f517e8a9628af4247d03888bd7dbe73205a37fa4372614b6e9609974222b388dae2aca0c8abf9f09d060f23c2eb38da837c962ab46c2645013240f59370ccb57f0cabfbf5290ce2b38ba1503dc51fc9cf91340bd83f9c40905c6c53e57ff4af9993fc72184c9f327141e04decdd67983ff7c99090d317f4679910ce50ba3c7df157e3fa3c291139502133fb174b122a51994fa91c9feb3d67591f624e4a737eb8eb23396f9fd9cf2b7b85ce52fdd58884d6724c0bd8e6efe657ed13d9b425727fa33dfd95aac267ea291f53147d962b38a9cd443ff15675f8862a67aac26d11983ce393dc477f8e8da3d12a9395564b06116f83f99ce0da34f4c27c1e4301e2ed4b4799a343c02eb1464133c96e217b9a054f640925a28cd1d251b847afbdc7e0744a1cd1928e687251e67aac4b362c4047145114884e091c5932345fd6253899bf8e2eb5581e9f3942e9243025037e1391d2090c66457f418684ab2cf13a64a194d146e1738e43062efe965acd)))
(br 158
(pk 9 26 0x25ac525c7b0e97f3ea903c4abf80a6c4e027f49f8f25a38098d94f98b44765cf62f11bf4a23725d1c4b80a12cd393c5c51a991d36274ce2f03dfa4f3265b0079573c47c72557d32a7d04e390d8663ab85b43df8bc6e5121538a32093c3701728fd162849ba19529510cb92e9d7e5b59279c2334a2d9244b2decb10090c2325d359d54b17f166a22f5381e3df32a5252cdc4fa16529a79ef0951c2e599857d6cc7edb3de5b03cb9ba42a706d7e074d96ce7919ba70afd4f2c3be549f32c393ee3abb521c1dabd58468d92aab83108924540bf87b811b81f64adf2045249cad67249b4b37e6dcfd31693562129a85c0f468eed9d3ad1997e5fe56784e50ba7d2e58cb1c8f637965e594f05e9f6a471cab7cc5f8ec1d965069d582f973f8cd54b642e74ecf)
(br 164
(pk 9 23 0x274ba3530e16110ec2861d00f7461d4ba684c95a8cf419932528c35872790c9426839f20a3a409ab892e812cfe8db979a596f03c6f571b8e112a5c67bdc0ac9356c09118dc219c529ac395ca6defe33c67a3f32fd0e2637c197e2379d31abf8dc6dd3711ee908cb42b11564bc7fd10bc648d2cee297a72ccf894e6b6b23f92b7a6aad2e130dc1e9f67df61fc2ba94b97f4c45694f93f65cc9f130ba0c738129bfb3cdd0ae9d84759b86e4667a7c2b38b6d3c529e7110cb81eb396d066f2cc4a437e174790d959064f2e97e2a7f36c65a2254b62553cae2b1c467cbd385e6f54aa33ce28f6f2da488c091fc5e92e7fa3785c468e36d1afe37024d50c374d2fff55c728041e379c51e4aa9812b2ad0aaad3c2490dc429a81dee89548132e3f4e4295cfc1759e37cbafa0485d1e1bfe94c04b619fdf0c98485c9994f21cf9649e27e4cba9c0f238cfe628c4d063b)
(pk 9 25 0xe394d1b16b8e454ae686d6e1732622e54170dc4e9772bee510ca3c9477969b351ca4a3788128d29fcb354a5c3b4390e037e3f69852c5230766e29b53f8043b59c6ef4995047e46f1facf7ab27c9743133452d5c2549a4aa49ac6b8a24e50b9664693e990d0f18ae784ce3bbf2cea3a635ad38e1adb895c2bbd12762599065c2271e5c562378fe901b2e379369cb4d95d9e393664096dd3dda5b0cb8a5715c922b56a8b910ce24a96f98b32c87574e1370f0696dc482721585c8626a5fadfa444675cb348fdbaa90eec50b8567105bf04d84a5ebbe80b2e0489a0cbf5729f98a29539b3c67d59ed1c4ce9ea2b29acdf03b6e2f5695c423de0d710391449ca67a0e9c0f1ad59562b7e9ec46373302ce26a651874b71066e7846fda59bc5eb2e2945a77d0f530ace16dd77a6c5bc71c7418903a55116b45e145a9b46dba134ec8ecf12bcc67d58e50ce8983a711a7cf671fadfa37db)))))
(br 100
(br 146
(br 122
(pk 5 22 0xd1e3a6ace429b49394faa466e4c17a7cc462d3985ec829ab39b4601174952e7f)
(br 119
(pk 9 27 0x44499b3eb73c3385d0e54b48bd8254abcf953e9398508cb02bef3ffdc1aeab3846315f93e8474da239ffdd5da1fd26ffdf7b4527dcf7976d3dce76d330d2154ca12dd06bef0dc993fdb34bb991d6ad2b3ac9c2705e8c69708cc0bee05367d7e93ad953dcd41b3b39496691771182ab33398561415afc16859cfa20c51c8568f500b1582bd987ec2ed10b755a921e4fa0a84a9a619abcab4b9f0bdd40a87ac69ffd9e59c774f58cdcf1350f54b0adda3bbbe2214f1370de7675b2a610244e4df323928775323d0b2b6a35bb89ac244797d97b52286fd692a65642a96f76dc15672d016b25d23a6afe1b9ba091ac78d7ac4e2147099a2295302f323c87dc0b1a1c9bbf88e756a5d0bc09aa931a2621d89c8a814784c3714a5ddf15e59641638f32a9c9854739307d6a23a3d64c26a3e51111b77a92e3755922fc7)
(br 179
(pk 7 22 0xffc0be8a1a3c090b92764b2e20555450ddaf1c9738f1e9453c951067e605ab10acc3bbbe59aa54c5eab695b986706bd2339660918e2ae02e8acaacd4519c4845d2b914562185ccf4ec1a473555c6847ac4ebf)
(pk 9 31 0xf6433746afc8a2eb6ef710e4924a324b8a930128d9afe108bd3a42d3b9d8b94ce9aa68d688a3e61124f1e7c14b88e249b9e0853e7c7a709bc739c68562ebfa7c519c55c35085fcdf8e23349c41a27394cc7b3af9b044e1394672a7ce32c37497302998da2117389b36ac130676bf53a1ecf09f31394b5b53f7cfc99934ceffdba8c729b7b5fb0625a2a4d9f60c4878b3e714e7311492cdac32f0da17e621bf9bafd4e28d1a2e8f636afc5d7154e81657253496c862368e3820a159a99ed149b38257b70091da59a9ba6a045184ce23fb2a9f013820a45d7e2722b9d50729a4dc9666454d09bad9e9f0dfdc4e6cd5c49baea4694a33ece3fc2e455390afc4e4a8711b8524518ba8dab02f434745d1ba5909fdce65427c739582bf02eccf7610e26272728165a3a57a7d9e25a19fd4e5782469ab3538e2e3b42bdc349219c1f5b360afcfe049a42e465c188a31164852c105e0b9a4d4986b16ff334449ac5119bc9bf8c102493e2a4b9b2671d349c43aaab394922e9f47))))
(br 161
(br 162
(pk 9 30 0x12c29312d3fa6cd4bc7ca4705cff1e4dd991f4ab090952d5f2d5957f2ffcabbf651fcca4f7ca1e27d9a136d92f9c95168da12ffeda73a104a967fb6b285dbb122c9a5df6d9c49e4a7f43dffafd94360e5372769e4991426ca8eaad36d4ac9b0b36d127ff534c5b55f29abaaab32423b8dd4f99b63fb29ffb2a7461d1ca8e1490bed3aa4c3b10b72d58ca967112da909ca6e769324bab59f9c2e4d1137d9b86c06e25534c0d8d814c79fd0f42d357e4f73aac984db29b836dba048e890551e9d91c518dad47f4bb24b1739dc42dc978654d359c8a1b9acd7fe448b5f2c35373b6e5d05eac9d9cab3a2dfe68dbd866013ef650ece270a98360dae2ae18898234706c4acca971215cca6223cb06c264c91e47a126e47536ab65486ceda3306ffe4deec4a16ef8e5ab24cea7faad5c879fc5e8973ed137128b17bbe6aa90d8aba7b65b65957ce6d834b71b213579301b8903606da4e22651e877564d5696db9736c893712fb3960bd59265b9f)
(pk 9 29 0x3f98ada9b6566e30b98fe953b23139b364c96af12fdcd5c99935573db146359f16658ffdb4ee2c4fb54586f65028da3d7ee555886962e5b4a29f77ce5559ed1c6adb08f6644fba784e8769087ef2e03bb334bb4cab6259199a0c55bbf2c97ceea563e1ddbec96e12cc9f455a0c0b2ccfed989cf7eeb4985ee35eaf95f9166621c4a1228d1aae194dc4615baa3db7c1adb4fadaa905c6b16b27269ed9a0cabee41f683bab96d944f979b8832da6c8e1535458b8dc5e1a11aadca7f4b88fb68dcb1fd2912ba5168d254f6971bb164347b936a02d1c4abee7cd257a0c36130293292cdd3bd98364b0a4bc42cab64329f3738bcd1b3ef8b2282973c1b4f23eab86e4f849ce228f178a3d5368b1316d6adbb9c952dba8c6fc18df90e65fbd1f4c1317a5855d1a629a876ed46c028122afd1ef606e5cdbafd28bef99a4b6731758aea22988335470b4655b26dbd9566e0dc49b3f846cd5718acef73fe2d6d7a4f74a2527ed93a446bedb68eb2b009ca4e97f372da1a8f02e0d55c5bdc4c573f8dd1eb3f52ceea45f328cdb6a27ace2b9ba2c4f2711068ffeedb0e9b657479efcf9f02f8b3fb9a7d5cd56d2e93))
(br 134
(pk 8 32 0x3dc15d1874a3a3346ada233dcbf0a510dc369f8947aceea9a4a99327b6c45d610ff431370369eb6b6eb388c6afde8c0d9119a3606f6d291b7b877bf11cb27c437b8757e220753d5cea8f29bfaa95c7f3128c3dde24f424ea626eeb59326574fa988f1c37356d92a43f5b95562692df92b3a191dc7973a899c716d2371d29c7873dd5e9712a5cc4371308d7ef74f3a88dd68e11b8eae237faaa4f689fe579f49847574b1fdab8eb60a687cdfcb6a796caeab4e0a43fd0c9349f70dc4d1e2311e9f4fbf13d3e8e5fb525d592dc71184feeb610e7d121b538959717)
(br 164
(br 126
(pk 8 22 0x5490bdc45cf0984f0fb0e8159cf75373a0c44678521c3e80353b62b90e45a89ee8d53d654945ee831123bd7d41ba78159ea7751706d0a57117584c957e8f41a1ec82608c585e1c87a50ece4f62533d8dd9e0bab82f06a9599273a99c94552222102a7a1237b2b3a1e132f730528bb6118f5f8db8a554ff269bb9c91ee5ee693c510f4f0ad5c15b45df538325c6e2e1a8fff2bc59546eb3b8a7ff24578b0de1e621a8f74aeeabbd1ed42bf5418c56d944a860cb26a9e27f924dc0b41b9330d4ebf5328ab62c928a279e1594a02f983b732cb9ccee8dc966d169)
(pk 9 27 0x15c3aea0d0ce46238af12fb9c8dc14f52395c7ff2668fe9fbcc37dd0dc567feded0ea4436a2394646c74370adba8d7e88aac4b2e8ea1e5b35278af1687732cd94eb3482d31283771414a54323897f55446a5d1a3a8f129466a25971aa796c7f8b62c2364e244309e9773d522f228b528eeb229b0a196c32290edd1aacf85189a0c762efb9754d12c4829ec5943383a6a429f0ec3db5dd212eb43835ba390ad21fa7f168bdce0a294b1d0023ba9112e57fe6b1e25ecaadd7a30caea75891f63942a1e78586e754df653422f371d5367582e99ec5e9777c8ba916e06f124dd3dd0d46e024c8288eaf254897287bdd8e9a47f4aab1586a8b3fb0c1d1ba27adcd0b75055582b8ed525d164a371cad259149b7ce3c5ba4ad486947baf380bbe858e5bf13647d4ba2cb684c49fc9bbf5de0142ddf21a634595df68b0a3a32bdb72e6a89aa75ab310dc8e9a8adcd0b57679fdaac5d4d4783a4525525ccf6bf6e2956ae16e975535678a31add9f164782ad91c462fdcbdd4d4e8f7521e250d06fd17))
(br 171
(pk 0 0 0x0)
(br 179
(br 126
(pk 8 28 0xb6936ce1934eeccb92a83289fe228b9fd9b57e12a8b1d133d559e49315cd28679cc2b442a516dcdab3a3cff0992afcfec2e8e9b70bc97292e92629b375a8f0a183bc91d1b3c55ffaa867f1d57ef24bfc49db8c964550aa9a99198085578a2ae3dedb2c154a59149544cfbe6937996555342bc995ba26e2ce0a951d26c9216562a4fa2343d2cb359c77594d24df569269ada71f44dc8ea595e5709ecc37251388dca2c9b95d3b0e3b6e6e7f9145ee123af795d3b12f3c0d19fef4788bac4fd192467cd0dcbc4e57228ec23bf0fedca476cedbf30761323bcc5ce3b460c8da6c6d53b2b0df2a7782eeb8eb4417312672ba892fbf548f3fd524b656db8e1719fba23e699b2b2568b54f)
(br 122
(pk 2 1 0xae23)
(br 162
(pk 8 28 0x25dba0aaca5e3c950a148dd2e4757ca177fecc99a9ab74b254e00a2b989318bfafc1885479efab0eebf966dabc36926b325996da55ab8f865b74d625df38fd6351a3caf3de4ade24b69746c0bb74ca7fa326e3918014f2b91c2659e3dba878e518c91cb564d232ce49d512dfff423e64b395baa60a708650a930655c0bd646d092ce624962dc4354dce78347fb2cd1244abfadcd6d4b4bb5d9964b625d91b7b31e621bcd175ba09927563951c15d3893aa1488f09a4c5d2bd652e489e948a1888e937f344b2927f97df13cff1d0567f6a1bf37e9e92333)
(pk 8 26 0x92d4fe28db60ad6d564aaa8d79a6896cbdcd9edc4f1702b49ce90953cb6e505696864b0ae5c432fcb368a4d2e142b3a45631737bbfa988aac498943a6e3f974db8c88efd4f10ece27b94499467588e165c575b10c15bfaceffd544670aac6e36d0c621d198893cb6af06e9707525eea60748d6712fea18a3198887496c04891708a9bde5896466521a246edb0cc93576b5247893251ba9315c92cd517449498a5df22a9c92370722b75a1851462eaabf863adc4e068c53c87b261fd268e551729e5897177deeb3f9156dfae64b6a2510a3e89cb6172bd4c91f1c0573d1ed6e05eb552d915cf8ea6232b88faaf3944cef84acc2becb3c70dcc4a7ff9123b0ca19d6a6d4594aa6932d964145ca6276d))))
(pk 8 25 0xe64a7b4356b98532a9d89d5628cb31616b9471e9accd5527872649ada9a9e97210a4b868031e9d81afecf2584b2e1e8e12e2ccfb22e32625a6d41745a5c4ce70657269f7a2acedbe8e5db445674f2dab3d8a430b9a5b72da2f28b6c32dbc936ea8155cb685de25b60ce6298be4a04e48a78c59a5b73bf6d05d9e952990724d5cf069172cad87966dbbb11b74d245e83e3814dba2c86b3c902d4ce53b0ba59acb85efbcf7b69fdaca3cb6c196614b6ee4cffeacd80b64d25367bd2333505e5bd80dfb277d3d36596541d73219aa57112a4a9732633dfcaa4e4d82ce44fa5781647168cc942e132289dec99cff246da7a5da9b7ab06d7bad126ae4d28cdb831583891f8e8905d28ecf2baae592638b55b)))))))
(br 158
(br 132
(pk 7 22 0x71c0e8dc9eff9a372783a724104bdce50b9031e36e6ffa18cef2ab260bce9d4092703b9a28deeaa27ab38eab4ea39567c9a18bfd7e399f5302c6ea73f91e2c2755e610c7e15ee17074d264d3f2e136ad1e6e8db8ecf)
(br 162
(pk 7 23 0x352b9ad46ee2fe9edb74a43a559594e5cfd3b8b5ffa9c4fcb9caea969afd27d9373daa45e69390ec6b2e2d0b9ef29a7b8a57150dc97b3161bb8a54fea2db7730741db503ccafe0dd28c8cb54479bcd8825972d58ccdb8bd7d59c5d7fe3b91cd4378f5f93d541763a968d9ab6c2f2e03d2f166202cc20aa9256ea6c5a414d395561719915fa22a7ba81e327cc6e9f9d)
(pk 9 28 0x17e3fd0cb9c7e6573269b298de0c37fd25d3c4603ec89f16ab172046e695867964b864971565bfe052df3de1db9b6d564fb4a3b0e32b7fb94976547903ca8d2ae0ed1c1da041dbfbaa3e74737b11ef6efb0cd19ffb479b83c2d0eb95009cc5c07cce8b0760138a1d6ddd468f108bcb89a6ea69f592bb98b5520907e697f8c8624bceb9d50b4f68fc70dd3ae3aa8651d73d2ee5406dff0e43ab99612860256817fbabfb2b0ec9516a18128f554586f06ab3949e820b85707b324732ace7f7ea2d57ccf64e71c54c2433b98047f9a2d1b836db349942df1bbfb9baa747717535fadb595392aabdb8846eb33e0578f2ebeafc6df8efd8ea0c51a3c9e64ce14a332c9c71cd3eae67b3f416759a4cee74eaa3dbf5cd0b1dd5534a303c87591f605c592ceffc8fc51cb8454defcf86e39972f01d2fb47217cb01262ca4b9140b531be18952e99d1e0710f2e2373ca299c6e8fe382bd2f1c662e9118367e54a3a1094a9fd7b4ba76fc1bbfc960f278ff970768e272bc65574ed5b5)))
(br 146
(br 118
(pk 8 33 0x71c5dee4353bbe51738ee7fb5f47fd4e55fb069a50e359671e999329c1ce487a6bfa7cd1354f2a94ceee211bc7a7388bd2cff7c50c6fc2a0ddeec36cc2be50253c493d3b09889f71742dce1b8386ec99ca5b5aa7d7e0d55bde0dabf6e74b6a68d55ee64d3e057104f8a4a72afc0e449de478a9f71da1a7c51a25349e756a05bf2541dcece3910681eab396c8d2891aa1e7b55b0df23b175071782c2685aef21f9c897223a15cfc75338fdf1cabf5300d485c7be7c78473c7965f85d5ecf09fb2a64fe39ca09)
(br 119
(pk 8 22 0x1a213389d43fda94c2857c738ea62d4fb9d0f02b1fac14918cc91ed29df8f08d1b957e4559fdd29daa764710abd88763508f1e76530a42a3133ce2837f0c47fa7da85db27143c2f15d51049375e899e1fb0a84efed7fd44175a29a220b3c4c3bceb33c4eaa173517f1cd17ecf8ea9fbb218e2b713442bdc727d5f7fff531d7f6d26c4fa47b435fd42dc72fc8ac9fe98b421fac23c76a7f1b8243952c0cd)
(pk 9 35 0x4d0dff427993fb46c5a2f3ff77dcc7f7fa4717cd0ba764d2758ba21bfc8efe885eaddac3395fb8acac9a2fda295021decac8a149ec43b3961fe8b5670ba765884c54bf7b10c2b54fd73169d89ef43c4e9f553b84a272bc2ffaabb2732e88a1315866e6222575f53d8b8eb2c3656450ec2f4ca69affda2177a94ff4154133d556466bf078375fa053b66426a644cf06f357ea6136562e857d5b355b52994f8e0166482aa4abf59830e50b956e57218b42b71fb6e4bcd5402410ac9343d64d69c9ae21fe14475932353473256e2fe9fa090125191463c74a02404114b7e38e0912b20b8a4a88caf394ef1112ac9b954ec4d4bd6218761cd11da58bf437b398a38d94c2b712c856d173aa12f8ec311bad0e4743079b759dcc9fb0392aea33305eb103d9e4d831384a2f5fac8c4b17328ce2d4dba6a59c40f41a36270ba44d44d57e6727ba77f)))
(br 164
(pk 9 29 0x6a14e67c74cb565c71cb703c45d54a8cf8941a6c261fcd9a540f7ed54da24cf31e1c4bbfbd84f67d587f27894ff1daa8b4ec4a8e9b22c4c6a0f65b9ed2e558f559ca16fd625dfe87119355d56194db2ddd66e3d9cd9e87945d5074c354499ec9b9a128f254bb083a55433e5d1ed53620a5733fbf4f702254dd974f8292e0492862fe571051c87137527f9986e1aa4bbac1e05a6fd39a05ed562c4dd0c7f0ff4d4dc39ecebe2bf5f79ca6d9c52a67a51fd0d95895141ba673e5714f64577c4c0f0ff0f061c61c872251a713eac2572ee638ab152802860484ccf419ec7fe63db840f08ccffd29b7426048a3971c4dca61dc2bbf9f8e91a6797ee3d423bfa6ce50b99333c9e413ddd49e9426048164bb5012e47bc099f03c73cc4135553dfec08a455f502cdd86a685b6c43f77de9f02451cd715640f1754e03dc8471a6d91cf7cc4f58a154790cf6c709ed6a8dd67aab9fe857ea3229a1815045199efe279fee2855c4712fa717f8159e531719f5638b266e8ce5f6248ef7067eb2a89838bfefa3f73dcabac02136a448265d063b)
(br 134
(pk 8 30 0x11814230543c7758a981a60ee6ea91195ea67e118c9c78d207441bf1c16da54ab94e58439f4380482728a71d3fa767fbe7661719526ab13861879710fd6443fcd1d8fce16e95428dfc4a964e24d3c26ab2308c9e6233bf0c46ed153751d735b7375faa50c045ab3aca3611960e8643772b988736ab12c5f951382ec992c269e29f5aad7eb3a042e8db8a9b5913a0bf437535f9041d4b16bf4871f8178fd6758cacee6ab115927a510c9443050992a9b6e5dcc9e224155bfcae129fe4de3a2d52960e9b7194ce86571113bf8231b8b5d6954c1bf1c4ca6e389c2e7293d1697ffc72ae009f802876cdf2eaffdb6a672277e9fc463b04e05263f4fe9345aac4696253733f7)
(br 171
(pk 0 0 0x0)
(br 173
(pk 9 26 0x1eec9a945b7169050f0c816f886329747b6e2d4a5b487bf8b51e9dcd076e51ec9c21cb0785c4db26b1659aa1369866c85dba49a6c82078cd5496f6cf25c4c49d592dba2745904e3db51edb9a47e13057b85c9720a6c8a7bc66aa1367aac932553c078cf9a0cdb3fa5a2dda7a41d552e223b11ff360136f1651219ab9cdea336f2b1dc97b2751db451b149a99d95e657e7246f9fdcd959ad312a330e051d995bd964667e691362c94fe0465f7cdd0a8f6dcefb74fd4c0f2ee683e38410a85afc94fee6724a8176673964bf3c66473d9c71767b880ad9b9933d91c5fc890cf6ab24d5c38ee2454cae6ddfc5d12a86729a99e7b19e4f0b89c86ab644aaa573d8b8a171b44eb39aa4c5a1edc757b757dac566f8bd1aea51714f7a1e6953278b4825783128cf49d59d41e2b)
(br 180
(pk 8 27 0x62e52617351ae89b8544eaa4511c8ccc9110f7c15d904a0b578345e8d77d1b139a83c2af4a0affd6344dc630f0ffd26622f22bbe3c2e58e4d3f13ddf188eeaa23390c8cc45c43fa99379d8a2becd19a5788bbe72199f8e5642e4627557f84f1fd088bff33c1723c7ac98965ca768d26f5bbe591b9fcb8377bc6792cbbac4e22594f174336d267e60787247fa38c18fe374bcb)
(pk 9 29 0xdb7f8d159659add2a5d7ee43d5c49bad0faa5319fba1b898c624573f0dd65423ba99cb1c209fd5c9ca94489f3381f5132e9d243e98c5ba1581d9eaa1be3595b8e52275c74a21ad50e85c97432fd4df7a1ed11f8571a26bf8ff33aa9fe824d4bb88d497a62e90c26149fc336d1a9ef2e717bc713ad0c26274a89754695b89df7ac99e9381258d59e0f155fc0f688fd2c9af0f32a8dd2e0c394ef8a47e6a229506118fc76111183c23abfa3deda5b5ffb892f1207a0dcc893743c2b2a4884658fc2246fd2b9ee2254944ca4f1b99e11970a5749aac971ee6ee29b7e81e275587ee50b95e5f9115246d50638926ae2be252c31b696d4b92e36cf64c8d3881efd4bafa27d0a21c4b988c573f0feda10ea56df7418edc2388c535fa36d2a4ccf5b49bcc26ab276a6b6912cf1dd95ac9c867cd159b8e2b68fc4696d12504c88869a35560accf4989c64d124ea8cf26b8aca984efe354a73c17dc498c95e38d51f8cf4748c67cb4f2ceb68de0c0f33)))))))))))
(br 180
(br 95
(br 173
(br 126
(br 139
(pk 9 29 0x26c0afd371d7aa6947efbcb38b536866dc8683b221e64cb7cac474511d761d934af4f8c5110ef7b83af53bc8e6122ac52edfe218b82e58c7851c6c4bcd7712f7c3e6a4dbef05b3962fbd95835b7075d64773811caec2e8f08f0275a54301dd6d43dbf218fcfed77229c8670748acb12ecff6561747d8a02c19cce8ff8d8663b3954b3fe5746c3b14601199a9761fcc8d4e7d47347afbd3a7faee1da6b2bb206419eed808edcb4db9f6db26c0562b0ca605d9deb9876bbbbe1f3546cbb2707b958b8b7ca2d055f8c7d6db8f47ec7fcf94d290286bb856efa69766ade26c190cf625d87ddf5dd1b27d351f64520f9d51021a409eaa9bd3a3ac7e1ad7a8c46c0c7ecb3b5f2a7c01e1b90fb33f62f0061a2f0c54fbec5eebf61e3e887be48abec5f6705cda30aff0c04bb8c6ddf7ffcc3ef80df72bc0b3d599a59759282aa9ebff17a11bbb73ddb97)
(br 146
(pk 8 29 0x973e41727efd8b8c51958b9b4b1239fed70121f676dc86f4270fc1803990eed4f91e97a1e23da76a7d18c147e6ad7bdd443bcb1f2a29f7559eee4d234f4047e3b9452ebbacf4c20dd73ea60e91c4ef77c8ffb7fbec4a23ed677a3dccbabb43e8d8db3614536617182b71b7d29a2bb78880ec65890c9f1dc0e3f2bb6e26f4d4b48b0c6f71fb32d72efc3b15f2752f3fc6946cdb6e4cf6718db7fb13a962a22cc6bfede8f42f2e4fd3355ddc827833d28a6aaf31452e299e9771aea39a453b7326a72e6fe3e62d0f02b332e2d53ef81df325bac15443bd546bdc24dfe6f78d456e0bd996a8f1d247edc7fb9b6ee4ea3739a751fde0bbefb261bd1cf51ea685e6c3682f1e7fece5a9936b89f76e37426f52dae6aa2205eb08c31b02d99703)
(br 118
(pk 8 23 0x384556ef49f4d2395133d2c629146df2b5f29bc7a40cf95be15b9afc9576c1ea523151698a8d9afca5bab6cf6334754d1dcbb0f9a9bc071f435bbd31eaa978a3ff8027b0b2ef990fb3e635b6cc93e816f73945f7c368c61f05326f7ea2ecf5295be46baa5cf90f3d2f0f45f0f1df6e289fd8bfe42f03af7327518ec1b7ad50522675b6eaa8585cbb9d2554252dba6784c15ee7bc437b1610fa9a87db77ca9a7ec80581474dadba7d1e6791c264f8feb805fc8882929633a8fdc05cb3e7ff63dc32133e08c3cf76e5776c40d91de61eb94db74fce922962f59a06052067b137b328d8f637700efda522fed)
(pk 9 25 0x1362c63054591c819b8d33c351c5fb93e5186dd708a069a7a5a02a8a6c518b22fd89caa2cfb115fc515d829b387faa06a9c1a3603a50f95a9fe4d171dce43b9b9a7fb2a7fc7db0c5899b6d3bd2c9a2e4ffb9d61766434f70b9b4e68a8f39c19026dcd4719981db8186d2993e2fbbc5abbcd556dc9c7c15e1fb1487b190f593e88b0cfe9b46c0e8373378e5fedbea7ca2c9b250389d095922c52833abfc572d22cda1326eb85c7cf46436a6936170a4de6ab23ba7c8a5d877b6ed7aaea7f1fd37323d8969f2213f2072b8027ccd6b9187b7418a1143d55340ef9877bb767c7e2f13e450919b5e68d2db6213f3ac26e5e9bbc7858cfe237afabd06a34b87a14698d2909e2d066a14aef1793774fe510c50afb44fda68f4da46f8314d66c58f7328d86d1926f7c7a94293facf4ccca7c2b5329cd2efede6532abae2d36ee4785c459917bab6eb38b5ee3bb5d3e67))))
(br 121
(br 132
(pk 7 21 0x7ce4ff238ba4321609f36ad11ac3c13ea1aa1c4e5c134ab227edc43f6e61f519065ec878b4f675134121e2cf91693c467c7c9150f751336f3202dba8d6dbaa5128ca764e99727978261ff5117a3d46fac9ed0e0ea361ea133aea94eb970fb6d3bf7)
(br 90
(pk 9 29 0x9d8bc130d168633f4da3a66af9cacedb3fd2f9935cd671b5a8d53651857c37f98ec9a2f0ed3e478322c8f6a2e8d8272e26d54f83c0b81f351b47a0c8628d675dec8449bcfa907b71cd51f8cd3622b6b44a27bc02438b2bcc615b328f6da5b6eeaed4ba7fdc41a74cd0ba7c0f59d65eef6758ebf73aec54f9fe02c3a96afb6cb40eea9417a0c867f716f71f9165d665d6f916adf22c95b2b0ec2d1322aeeb38a36dcf6ea8225a05341e68cba36176a93662999430bd355be66f945e13dd9507705c18c3a2958a2d143a62b0c895f2070d1aeb7bb45df2cf8afcfe56236caccf4c55361b090c5eae4d1f77705d0923f32fdf23eda20d19905937df947ec3418b5ee2f6bce63b6da5d9943cd1b15544cd1174a2759786db2e69ad428c1df3b3eb94c7b26facd52a2c51aabb88b6e83689779a137519)
(br 139
(pk 7 20 0x1c8babe25d939a738d9cfff61ec65d1d369f0547a0cf4a69cbac51a0dcc5a05dc97bd0f48b9cbadea0db64fa28c3b0105ec886947fd8632394dfb87ff5be83078bf3d14672434a1da740f4d354100f9acf)
(br 133
(pk 2 2 0x75534d)
(br 146
(pk 8 26 0x55eabf97664978f25c524b8adc8a4bbfcd72b9ff0ad5d22c19769b0da944ac011ffd44c518b4288bc59076483e66b85dce3a1ea9ac543d2e2f0e2ba456b8bb982e0f4584e685e6b8bd343ca2e6175c59b42f1762f9a724fdfc91d6b968413f15b8c98bf99142f16636682effb73c9bd6974ef8726b9d7c45cd73130fce7a8b14a3ae1c8b520c97d75b40ee5e3cff5916a6cf94ae601db90f73479288226731705f6e96eacf)
(pk 9 34 0x162c25290543d67288bc8acc898f4b14478d59d16eaf7eb3b4bce555c13aa8623fde9d8943a7f85b64369461d93fae35c869bd71e0521eda441afca93e87a3d06c5eba6259b0865b1b23c1e83043d044c5fd71d27c639a221de8f11b3e6ba8962a512d32bf22cbcc7d6ead405433530a1c1aea4bf71e89ac8b8b6a1ea6db6acdf1af52edae7fa6c46cf9769abf2889a0c5eb3a785a21a5db887b37da89e6d253d03d55b76b9cb3c8108e85174b7dd462e90217012293f1e0bd5537c3b3682f34177fbac63ae9353e2603baf6738a5fbabffb187af314878327c9f2bb35ec58866bbd72053fd315a2dbaceeb0ec5d2ec8f1b33c4533d3c967f82602db889624532a8f23a36fbc1d27a510ec8dd9f27f5c96a2ea65babc1f44b00a1f769910dc89e94ea444d876111faccf13ebe04e1ebad49a13179453e0a696dd1ec998627d72d1751af0fb3a124ab2e7abaebf79773))))))
(br 146
(br 132
(pk 4 11 0x13ed1005eac8dadbabea69b357525)
(br 182
(pk 8 25 0xed0ef91113bd55756e9ca9fa7ec4fdf689fb1f05d3b77d35cd36270fe882e7ab2eadd31c18017a46b450c172bdce3e80f0fb9f7ca3976cb02e729b160bcb3b4e5665cc2e7b5ede55399e98b30829bd77a1f582e8d3dae857586f43bc5ed76ddd70f16a6d9909a0d642b2edcece3d03c7e15bb4b12ed555d0e9b768baabe9a824a28b452ef9379149bccf4b45af555f3d7f0f65c1fe60ad7aef75929fc82dd4b7b)
(pk 9 28 0x1167a026bdf0ad3b75a1e6f038bcabd4607bb42f7a7c8231631599385a2ef809145762ddb6d21f6eeb347b77f990f39d3bb90f138f577887efaef6a07a267c9f43eee714fb59c44ddf9818a7fe1dc5553deef90f12ed3466c69baa2dbba8991a6f4b689edda7a70a3d1b2980562a7db73d8bba87d7728c3d4bcd0ac0bd7416fb2b0eddf2acedb87483a8ef346d99174bb4788b9b6482ab0643a0c7a264d1f308045d20cd88b089bc4d368d95e2759dea0c9bdadb83a1f20acb4467bd9a968f417384aecd21ec2511e97aee5dd03549bdaef9369936ccb904723e68f30f5996dd1f06bb9a9049cb25a9bd710f2e35614a5300e9dbae6c3b6e21a2745da7b3d234bc8a3d5376cb2be4e724d6ebd2ed4a48a72514100f9ad13d7698ce45897b3cd5fc4383c473ab9356de5c6aaf29d97fed9915f54aa3e1b53504e6dba36ea87e88970ecd45c3ea64bd573d714dcd779e9621322aef35b7756b939294d2e2f43ce5a2db9eac503dfc5da6b9a5b6eb2ffd8958a30eddf557a5779287cfe2720bd9779fdb75dcf6ea7bd62d3f)))
(br 141
(pk 8 40 0x35d65366122bab6e431f20c88852a9beb62ea7b308040e9b03ce5c65153665b7219147dc525112ec518baff379b708bda6dd536360fd0f229bd4ce5ec442b771dfb33c0cbdf59d6677f7d884c75eb4f1eece3da7dd4cf75ace7d94cda0c9689e07f683e0fcd89c1dc1b5c5a89396ddda39eb7507e6733cde13e66b9ed4ce47b8121ba81e2e1c95f7b422e856ee2afd8524f7d8a347da7c6d731689c2693)
(br 171
(pk 8 31 0x4799c174ac956ee28f9e802b24df7eb379953503d024538536f73d9a6f098b9445a3b9c8eb228991d5f2ba587c7a132e93fd64def70ba183e5d8b04f5c35e68fc188daa45bd6ba0cbc3d2347dd6479a589766f353acde8313753922530fbae3c8b4b09bbe2f0ef1dd992edd51f6d2baf61771faa3d8b95404438b4a5d45e133915f7ba1de503c87cb4edcf0383a3745def773fef5d6459efbe6f04d35a9771ea1a350f07d378d47dd74c9a75f775e894cd40f219bd3b178ee7b665c43099c8893147d0603f44177bcc8b1ba47971349843f724d0912b57c51b98b4c2274a29a2e6b32db904adf1dc8faa35eb6b93576270d668bc850e831f9761de3ba5db422931aa516962b94f)
(pk 8 34 0x1bc323fa5aee63390b9bc7cafb16d8fb59dec693d93ac54c5478fb618fb5c3b59d1b33dc50020ee3972674f0575a6d54de0ca185ec814c2a24dea1325d6d174def71385c262d7a062bdb45da09dfc0e4757ccf191ede8f6c63fee88e76cb35d0ccf9713ddb6d12e0a4f9a3eca227a621e6c4fe3eb1c777bbe260ffb844b528513f09b6eea3689dee4f498a63e7b3d1f6d161ace15b8da539717ba8b4d4a20f0f6aebaaa9049e7f0cb5c96cc18b2bf3d0ceeb5757784e9e975dcbb9fd31f62f24def16072f74d33a19eada2bc5b8ce101d931789d06d724c1ff716f3))))))
(br 143
(br 169
(pk 9 25 0x7386e039f3daa8d669cff5649d971e98699c225758dcd0afe7dab77fe7b0a95d1ffe6631f6d70fb7adb95d331ecd46afe746319d925cf59e2180c377a1de5cf6eb43c8429787b0f27507ba794f9088c8254913d87b3bd621a7447cf2a443eb02506c60bb98510c6e058bd3a3e1b4067a4ecf9088c4f67dc0ba65d0994653da7d6adc1f634ecb01dfba43759ba0cf723190d6bad5bb6d2d95a35074c6de6a5fbb326dc29cf3a3ba3cdceb155308b56b8d506e55b77142ae68da7477aea357e1fe9a9f730df6e5a0a8d5fa3d4c2a0601fb8e81a37ccb143d3e0ab146d665b7210aa6f2b0d4dceb6fb23acfbc3b8d9aaba6dc4c323dfd8a0caef3375f9cf8a8d99ce550ce6734b45be878f749ec53a53e06b15958554d66048f2739d508652222591aa664dcc36dc6f34b2ff2ba8f5f852722a0d30d3634c36dfe4cacf79ef64e57edbf393ade595fa52db852f91b847cce8668fb73a74b2bd79771)
(br 177
(pk 7 26 0x7e5fa745e069b13a767cdee722b32150ef018ba7baa8f1a93f1615b20bc18065a11b7e225717cfa52e7138ba9b2c75c974fcd1173bf24b1326119926efed8e4d7032325c1e6d88c64110b8121530828fe5e98d4f7fa298232dc67c9b29590a9a4225e056781e4dea018bc67bda6bff9d267130d59e32533f20c66466e08df26e2741aaa2c3e97f7)
(br 181
(pk 7 25 0x22c84098181fcce466cac8b9bad34ae032185426234f96fde93adc8ee9b1bc1fb83019197e66e28f12f5d2b88c2a9b6463edf8bf1713cd7afd11e4fd740ee26e00e2c6e322761c28327589c2a0d1afd4b9e877a76ef8e61f6c7237592fe5a35292b9fa1432333f)
(br 193
(pk 8 27 0x1b9523705d7e0b3af70dc9f13233dc9c3747c193e17ea4f90f6c4783ecbd0ec377108db649b50df5c3e21e7dd46ea3f6dc3e6f352ec14c21dacbdce24f9c51b3787cd7ae5dfa3d3a88dae8d7eceb3c3f24f985a118bc5a7a447e151ace93bee21fc8455c04ed8b33f5d08ccc14e7ea2ca5dc57e891c67c46ea4b8a9af753f66413757a73ebf58e2ea1991b3c0cdd3e36ace589768d9844ac3bc5a034e9fe6f06f0f4f91cff72a434e88606bf1fed5c4d7fd1381e830dccf7a2ccba77ff10f302bdd3e2569627229e95d0e7e09f5d7e217117bdc5c7a4267b98cc145e2d3bbd8716a277bb6c975d050d48918e3d40bcf0dcfc11c5c0826f4238319)
(pk 8 25 0x119b9aa079c23ea43fe98c0f419b7ae59aa99c437a7b73349269714447d604c47d55d4b3f0c2467a443bb9c3e967b39cdb3d7b3784fdc4b37439f87a77ea3d73a2c261f4d9aa526f556304cc60f1bff471478bc77831edae4624f98fde74b233e0d48dd6077c87cdc26d73d46aaa1d1697678e28d4b0a3ace6d77b87ded1b0304e0c0307b56e8b1787e81919ece8e2cf379ccf6bb4b9d7d4420f9e1548bd7d984930fcda46bd9ddc57e8e23bd367c08fe4df1699c6f157ebaa5a7c314037a2b7bf)))))
(br 146
(br 162
(br 126
(pk 7 30 0x27d369d70feaffd1b3577c9eccb8a8d3db94d550dcc4aa75b76cf3a16052d2ffe5aee67f1cc5a990b39755fb6e7f551d6e54cc9bd4bf19d487d373664627b552365cee379ec062d532523b984fec5af903acbd1e9e6fc7b5437d5b91c05c588e33b5ce77fc31d6e52b73fb6bcc69aaa7f53038ac378db164d9723606c34a4bf7a3725da92eb1162fe6df2b177bde67bed)
(pk 9 24 0x22c76c585416faa86722efc9af4770dc8ebd8f26c68ea6e2b01e825e4d8193b2339ba81fd61a9787d2a6f5a3567268f293ea8e8629ad4af95c50fbd3905becada28e85c3e3318c582d6b7e05de6a85e8e4a4745e4df6f30477e1ffbc38718e8ea1e9b5b111eb44b748fc6ed750321d2e439e57f1d07837ea822622cbc2f6a4a97b208d3f6ea032c5a245fd0bdd67a473b56215afdba6391446fe409025e3fac50f42c463ded016c712ee8b140b742e94b0844cc7b451ef2b116bee613d7344eb7ffc635ed18a58c7bf1aee9da6671a9afcfb39e5c42fb428813762fb52ebf0a9790f39cdf29b442a41fd57c532250abbd8ee373929ffc0e6a302edf12dfac9295f8298e5d989af71829934ce3f62f118fd639a33387edff8da5d80dc8c6597223ef894b8f4415670fd9c8dabf1781eda345aa52b25d0884dd67098edd050ba24942a5f7ce331788d658439d115f54f))
(br 166
(pk 9 34 0x12340b89bd02c7bce1c9406374197e9e25fd2883d0abef7140b174a401431bbf61daf59725b5ffb0d54737fdf27c0947a0c8247596e92b1886fe27f506287cf04debb4631618d52898c0b1b82e07f31a9581bf40ec5e6c9a9e31f53fd1e833f90ede0240287e7b5e2a5697dc17308127fa3ce1254d13dca0ca243c49fcd2d798dff102834fa91042e07a0dd54d521d0947f04a04062709a0c03ebbf27985cf5c4593b993dd5af475cf2384df00aa4c27fa0c96be3b54ce40b754f1e9b9fec7cafd03daebf7354a0cfe4a0e911e93d654cbab5e15afcfeaf9f8cc8b269bc062eb2b76a787da513b45fd537caab1115aeb26e1ef8f997e6f13b9bff1cccefdea737585d55d45d715ae262c555fc00ddaaa3ec2ec29e9a75aabb5662c6e795fa7f2083a2722d41fafc316f43bff532c5c52987555fac30ab50d53cdcfe7a4a25f709ed4824e4d1bc04828e9c9fe58c583b55379aa3cff3d238ddd68693)
(br 171
(br 119
(pk 8 28 0x14c4d6a8f20b2b1bb6e3538e6a98ee736d1aa6c68a3089749bfa0bfbe88bcd139ed3466c35d117a55b47da62ac56562d393084e1d146ed3afeb50dd26db976f71742b2534d5f17e64e317baa3d3697251dce42d664a6e79a4af745e8afcbb6dc1d177a8cedb20adc46889ec51fe6f7530917babebf1bcba754bd929cd2697873a2e7531755f4e938976f7cc8df361f6d14a626675c0af2925e31175e8a1e4a7be1de1cedf71752d6509289029709916d4b29303baa6722df916e28357ced2f1db1ad115d5)
(br 179
(pk 7 31 0x5e1fb31c3b038a33fb3c9a2621eca462773c24177cd16a0bcef54d145345764be644e1e1d12530f9a4d1a8dc6fc3e39318bddf2bcde311861f6409bd0786e9a94abcc9a3931d7789ddf4b6e8dae3060dd8e31b6977974234da9a5e2b0d4687947451aaf8bd061fb0ace3ee55fd)
(pk 9 28 0xeed1a6caeb851a07abfcc02410f9aaa6bb5d713e44d1eeb00904861f31cd51bda38c3d869711af55f0eff73b7324bb0c9f5af6df2b81cc728a244668bbfb5369607664adf31df36d3b4c472930e6ceb8734da29757c77664f7df25347f47b235c4e29785e8b1b5c8aeafbfbd8e2ba54d3269161bbf07ae2ba8b7245d5cac2f0482fed1ecbf7269cd7cbf6624d452a9e118b8ad7130ee5517f69558662025c8389dce6a62ca9a645a9b7bbe2362f9c04a37c0efbd1b114081e57b9c629a68d5f4eec865b203cd6b933a04bb3b847a6fd745d6a0c539f8a313d139725c267a2d24c3e2294a6874a5959ef658607a767f8bc5d55fdbf344b2ed6198eef8ee56f84d5d66534bcdc46995af77df30e68fbb6fa5b0d5f1af8746a5ddf2366dc92d5f6df039cb8a3bcae07ba5efc91f5996df46944bc8bbf0bc87d173a0cee7b8acf663e8aee28ee654ba35868b726a453c2ef9ceaafdce9ae2fde3)))
(br 174
(br 179
(pk 7 27 0x3448a37297de47d1f6588bccc9b5a87e3ae728b8c7e35fa2019fa082a1e0a9dc5e656e51b37347f44df7432695f36004bb09e887c9c9a131aa78bc5d99c6b3b006275f7a22b26d90d4c74f5b4145e1172de24c6889928ee0a2f3903e65deccbf6a9994d078937a1e101b9a1e6a372ffd1b0fa349e6aefa6aab9dc47ae7bf)
(pk 9 25 0xfe32f1a24d2d7a1c449d238910191b16289f63fa51fc1e1dc069f7e2378c4584c7d353f31f5ce1fc6b6eb23babad717554f0dde5fc2cffd1a252479cf65108c2c63c3c3eceee31f979da150e579a5af0380c8ae55c5ae2d21e263f18ef95497a17e93d2a65ff69262b03eefd12e717b9984352f5fb9cc35d224572908b48fc671e9fd6263eb9c94df88828ee87857df027297c82b6e891f9454f44e608b5eb27f9493cbd7ee7b68e28d5fb9c44c2872fd5ee377d123f28ada85b47dc31f8cd7a883e71e67bd968a9828e2f673079a2fe3b53daf05098df7e897cb3273f19cefed72fce2f4bf2bc68dba789ef3a217bd827712763e49f32203cf71f3f09c9406d703c36d3178e3cca7167c84dae7bdfa2c15a304e7609826867fd12d782afd16031fb5def2a4584c2b5903c4eb1446b9b8bd6b854a27f0bfb4513fe8a9ac5c8f62503664e3a6155b4033729bf8371f21fb9cf54a7a26ba769b057baa9264e6b999f7e65368a786ee60ffd))
(pk 9 30 0x9aa2221b90f221307ee99c86694828e5c6baaa4a2d18f0b5f6f74f26e6f9ee3e3de3533e71fcf76e7b1c43fcc163a2fe159e8b75c4d26a2c7db8bf85c6d0521b6e7bb20f95e856adc3398e3ed9971535ae1dee716f319b0c7901f86e71bd945902822c5fc13a78243fedc7c72319d8627a266a459a8b42edbb5c26150fb319fccad77b9c52e19f39c8553c696ef30ff163b862a5ce14dcce549c4561f6d7458cde8e5ee1f053fc78b37d9c9ae191374e60e51349621ded79297084ce5ce330f9ac688b317b81dcec30c58e4d94a0cbedca344f159340c6a16ca7e47f973742a3b85618ad799c3fec0cb6cd1a56218a3b8e22b6dc62d71b9e5e89e398b87d74bcf931c2f3fb78cd4c4d8ba79032c4f9485e3e4a466d77c8562d2785b95e4d8b05de9032db7188fb179efdc7b590fa68be0c8e8bc3e4445eea595d52630a426433dd18a52574b7b8a3d463bb289ac70a050e906e7071ba07977b71bf)))))
(br 152
(br 169
(pk 9 27 0xe20a9e82a0c627f3d8e34efcbf6f04da94cdca60588a17ae388c8db41cfa34431b8893f07ae333907c274b997dcc40bba3d191bff45791b4cd2dd6bb6efd73a0dfca96a099360dd62a5eb6d1ab5bed5b9ff61422370f989539be1bee82355d73e4d3f93e3ec60298ea65c1f28fb5299f631f9dc508e297423ec3068ccf4d26dc2937aee71c7749ffca41d3086a5eedd1902a0cdca77783fcf01844c4018772e7f3d5337a0d8ec8f67f11571ec2d8315955ae6f3c82e6e3173cfe09b51fc3b2385d027f9a8fb6baa89dc403974f2994d3ee21584c07cc9f18c15d6bf3d43479353c2b7e80c9fb6837437eb5c2e8201bd862038d862b6938272e4b8c6546e7136eaef10b262772a3ac280d778088b9a9e7fb886e5484ee24415819167a8780c6ec6b69edcf4bc18e46637216d8c70f1886fcf7e8647c4d710f887167fb99eb9e57209edd6b6bf803dd43c4e7b0a8c4feb6a5c321f2138b52f)
(br 171
(br 126
(pk 7 23 0x9a31bf665f2e6374b98c7d315caa05d5645a4b9bb9c1f6a844e720ac0cf472a971e8bc38fcca1dc06977fc07ea9af713b9c4c371ecbbfc1ef5b9bbc4731b9aef6ed31ff1ed30bd8ca2e71b80e592e2247138eeeaa78622e98ee54b91c91438dc7ac61bf380e260383)
(br 118
(pk 7 21 0x3e0861c4cc60743751100cbc8dff757c03578d1d49e97190f52eae54e13dd5eaf9fb7470aa55f6ea383a04bdd1d1f1bbd2db2775f6ea3c631da9beb626a6f14d55a2579bdc77ec2f03133dfa8368fa38af7f8090f064f)
(pk 9 32 0xaa2f392ed64f54cc47ee6c35fb9ce47716962a67a1594f5cf7b24e3466d8dd607ea9ca9b9dae7a26ea590ba78849ebf1798dd477009cb9c5d3fcbb41db44d1f8f07abf417313030067a2d3481257038fcff618990e94a5abe3696289be2e4de75904e9999317de6e02e168f9fe6e12b8b4186eea8301134b6e93e3a7b1064e1d07ac68b7ca345addd13acb7395d0e07e2dcb0c2b174d13d1885d3bc1d7151e7f91c5d39421dac885f2cc9e9fe15bab0ea87f4c96873c87d36fc1f9bbd884f57fae867510e69a23f7b8b47c03e62f27fe8bed0cff2ba1c5d4ce709e437fd1461bebbdd96e1da6d549e1f8d826370adce8f21a688f541d2daf4093cbf506218df99eef6e7badbc8488badd45d395f909d4e6da5b62dae1f8edc53453388fe8072c01f5d513e98474b2bcd53619cafd95b8a113e6ac5bf51e3bb5c5d597939a1d2dbc96f8049c42222f18abeea99d9595d7e721d8ee2ea9b8a130be2c9b5565ae8f1f1fe032bbdb5)))
(pk 9 32 0xdea5ba8482834f08cc650e534d42ca36d7b9c8d5bc4e7bd51f67a09bdd6d399706284a272b6979c7fa8304ce36a7284aaa1deeb6819094de60ca1ce4f5545621ca614af6ddfa2f42575b409d08f82ada6b2c9bdd1f6fe056310a16e2645e5b47d07d426d3238284d0edb8bd08dd2e3baa9ebf5cc07ae23a789afe1f2791c06aa7a546f7198bca66e873502a98343ef79725cd61209e674d351313eef7329f18271f2384c860d578732fd42f2a47c1be0e89d6c53bd860d43a1306e200884720bc6b681da2bf2780737a65feb96de6aa2600c06364d0069aa315e0d44bf5cd1e458810af4f2e6fd434723ce3640d535b49eea23b968cb86e7116a1dee2f6302736bbdfa971f1fbc6a7cee79ce1baab5c4c9eae29850f83ae773cae4e2980a6c8604e6de80ce37b7316886099ddb6a68d9b884e4f651535fb8d1e0fae28b44554d28d84c7c56536f02a43b6ce2f385a3efba4a8c9ddde0240a1c6e8604f1aca3d12a66f13806aee7b50ccb8bd2d7270e973346fd3d1b80c1d07d032e4125c68c7c471da250c030255cde23812b28480c8689139c6aed457f3c0adc4dea6890258ea7ac7e17)))
(br 158
(br 162
(pk 6 19 0x25cbd168742dba1bbc8c5fabf730192fa9378c72db4f064563575079ba310adc6256f630afc0619279146215a6d5c93)
(pk 9 37 0x4f4fbe0a8329a51a90f8ce642af6ddd4032f2361e17988624bf1a0cf2579ed3bf729a79566974fca8db672059fe174c4974cab164b57cb984398b2f2ac7956a42b4d815eb8189b0ec7d7caa8bc972f6445c39cf183ffa3d92e981e18e563fd5ec301b8cdc396ad72d0fc3f23dacd10f5ca64eab7788f4b9aeca2796f43865d0e59036d9e85657a2f9e12b177824fc977e612ff9e6b97404819fa8e159378d644e7a940562f4c6ee33db6cbb01acaa92c19347ed7570063e37e63bf2c07d4b20fc7d2c0f174951a1d060babdb6514215b9affdc45418074c6e9f3e38e7caf3c8eed71f84ed7350bbcfc6e2f6de7d06c33d4a794581e844a037fe3bb0cc442a2193f93e5785c5622ab93c1728ee87f7e0fb6c17834795cfee3279290c334c876b928d53cf2c30a864120647fa82a08867f0662dcd0e6a8d8ae7e975f91b4f7ba3d262111cf611da502eaff11e581ea94310e3dee13b52b4ef2789e4b1917ee67b5727b5ca2f79c8fda887438488e6a82012e790d5c8764d2603cff9b05d26e84a77945ee4f139afcf4a1393daeea84976378323))
(br 179
(br 162
(pk 8 30 0x38c2b96386ec2b38ba173186e0e71b50ab0cc356f88b2ee7131105dcedeaab203cb0972e5e2e85466b24bbd39f74bf57ca32a5551930316d2506994dc451b0f9aacaaa09895e6e918dd2f07b9bf4e77f0f28ccc225637113779c638537e88df7e21154ce6ebf298e3106adaeb2bc178c03319260e01d9062c263926073c8dd661e31f6c18d2e88ace7962123054bc37850297bbeeb2c910195e15b8dca78f46e1dc5631b905ee5863b82e460af386f34e761225f9fea86e7fe0bd63339420df9cc71dfbe7fec3030161e3198bbe479c9110f595ebf4b9771033b6a245e0b7d9a8c0b3268d55591dd867921039e9fc6b2c373091847d63d721f1932382b6da2b69267f75b79a277cdc7743c4a467117a581c42e43e2b19)
(br 166
(pk 7 26 0x631aa16dc5d0ace5369ee75959c0f7e9fc866f790c6049444cdc6a93096ed79e2704daf113fb9fd6024498742b0651d3384c19eb146277e9d69e31b88c6457e945143ce43d17633de4f77dce388c80d995520c184e17352524dfe1c48a0c324a4221f721a993519cb18c47d3703cd54c91cff12bdebf174899035844e0126e2683c3)
(br 177
(pk 6 13 0x7bf7c44d139633df9e311dcc71fcfbfe964f824e58c7e0717a995f9865c660d38c28e2fe19)
(pk 9 32 0xa578fb5323baaa6a278c7bc3c4cd74403e62f12bf81e274b8638189d2ee4f731f3afb0da5d5939f8d54d1018a37a4fa0a9eaa40b77b8935af18eaf15f7d9c86ef44e532e2320543c4e07812b2714b9e82604b8d09dcfc87910a303c4a6e00c32953c56f8994c80dff8fb0987dc5cc279d8fe1938b78f7b5e4c53f117d89c45e344fd0cd1587fcebf49e1d117ada688f84998862bf58fa3d29418a268794477d137877949eea8c094263e9bc8fb523d0fb91c91027d2fdd3bafb02c4a7445e713caa2b228db4de28ebcb6c48566891056064a4c7ef80972c73e07f5e147446d54885a2944b6d3f4a444e5fe1dff74d9b9eafb4d38aab9e3b9ff30ac928bbf46a45f0616d77cfd0cb344633b838370ce4f46bad65fa84430f03142377184d670b2ee715f77a0c39e343c5d4a45fdf1d7c63885030d78d1a99cf20a83388c9b70ce3ba35d64f4987beee68d27d1dc4cb75fa2f77d3506039f06d7acc8fee48d1973128fb59dccde6e39bec9e9a24c6e6238c18ac310981c2a264ffafb06807ba278575b9ce43283b6ed8c71ef581231d8c44dd0708c18352c660ae7bf))))
(br 133
(pk 5 13 0x1191bf9451b4ec445e39eb35c0df275ed89cde4f)
(br 177
(pk 5 14 0x6e3949bbe033f4639fbf3b75cfcaecca671dce5ce152f3518c89dafe0aa6db)
(br 185
(pk 8 30 0x1f95ee94f0cf8ee29a561468bc4faa372237d29fc5e4fb90112ebca6f76314e7c621727855af1ddee013fa2c5b94cc2e7aa8c49e7f1dc8ed212d48eeeb4585c26d1a1c3e610080d7d8bce45d7307f5c01eb0b84d173e7f1dc88217e563849fcc31e25f906f4b3e691118447afb4690d18cccfd24dee143780c621766fa36e74d3389c5eae318e19f2887eddf5b45e691dc154cd4a70e5719cb0890cf7960a632aa5cc4a6933fbe4afba21dcfd60a970ef6bdf2bece5ca85c1add198c52f8c4a18dc81bdd355487fd4b3f09bee13e71ddda2d478fce47feb18ac8ffae12a4dae0609f31fe673f4635449b789c31e98ba58cc44174f23)
(pk 8 29 0xc672e7167b652858fdb651118431fcf8fe653996d798e41aaed6e8168594cf393d167f099cb5d0ed78cc82dbec617a892ca3b62191a11b6635de22fd42ce5088cfe870549816feb6e7fac73918c697ed1cf58a9dadb2793e88bad33a5c3e2fffc874b04fac23225105e3166a8dedb22e7cb3d694f393e173fd3c5fdf073ecb9b9eb11a7c0c267714967c4e6f7194c91933fe8cd09cb2b2881694a762ea2c371526f7c140613fb7ed01bff739c854bc49bf89ffd20f5886964a8d89dfa7f378ff33f30ddd69f6d))))))))))
(br 105
(br 143
(br 185
(pk 8 21 0xd5bf6b0f37c47357d8bca276bd8ba3dfd5690c5a3b9cb993c94b8a3d3184dcaa8e499e340e45971cce82d715e91587fa3df38b6971f8779c8b48ae7e4c7b3473cd2e85d4f0fe9c7b5a4de73e01cf72ea9e7db711937e47761b9c71aa238ef5a56eade0c4fa10c8f0d349d16dec2a130fc693acf0f71bda2a8fd3894a9e37ac11bd85d9b677394e6de77cc96c3024e49e137142ab3b9ccf9703)
(br 122
(pk 7 18 0x4ffbbc9bc06974d0fa1ce2726e2aa8dd345b33bbe2e8f464ed390ced844261f379055a9a7a9d3303fb623c316e3a8d81cccc0b885d345d0642a1dee3cbd2b65c6e0fcecb36c6e910c8fdbdc9e874f933bd2087b0edb93e5e9c2199c5af9391dc461bbd04ee6749b0edbfd)
(br 194
(pk 7 21 0x8f01a1843972e6f1396eb5344ee6db219bca21f696ae9b88f2e76884df7497a70b7369702e23ca1e96274f10d0499c5ced29c0de92ff43dad42c4e57593f0f63d36e69afd26d0cde27eb0dcf6969a97557e886f54e3d039d)
(br 86
(br 203
(pk 7 21 0x12c7b9d25cd2cd684e9e9726bd7e9ce8ddd1f8467cfde2cf8eef961b6e1555469facf274f5ec3e0c73ef536524f8990ff7738f67edd1ccb43fa5738ae48a14b6e76adbbe5101a16b3b0d7d9edce2bee8fce261d683f2f5d)
(pk 9 29 0x76bc8e7619d685a834c696272233fbe4f98df34e9714fda9e76a9cb6f4374e95d0b01a587ed87fad7cebf5b7c091dd8679496e265f94c60d32ab52c337fb50a5834ca632b88d0fafb7c23eccac33ead234973be1910ca46ba53a8a16185093f9ddf16c9b9626fb5ea24261ff73dece8fa27885e889aa9cc3ba252967111a17cb0c419701d3235eb613b372d4a48ae2acb9359c8ede2710bacd26f13b47d06995d66e412898cf6678c2b6f4c37b8f675feced4f18eb47b88d3ae727b0c8abbccab22653e94a3ecb10fc93a0910f7cada73deba23cb8f4e2654b13d327381b90f99b4ee75688c237380d5a7fb77d4cb910a7cc67175acbbec353a77dc43ba7e1c47e9d569bccad437b54f0a89e84031329d8c57aeb747939374b8c6176ea9d5a412395cde225b01bd0cf1721919f222636e8ddceefb0c4696e3d33c349d1ad3c744eb51f944ae389469c75b5f4ab5cec30687ff28cf1f9bcae4ffd0c7fbef09))
(pk 8 27 0x1bfef5ceb6c4ad08888cfd239e50c7b711bf9c4e3bb6e1df9844737285b9e520611961393b09c315d11a1dd1c6991d73a7e136e4d0f294c52c54c8ba8d90d0f03594f9cc7d3389cde47d6de9c01929ed1dd8644f63f00e9d6c230184fdc7b5a2b70dce0aca4330189f421bf6b9c57963f6dab403c36a738244fbd130dc3bb9711388eb65a116d8c9db343e40cb6db9109b6ec8db96bad5aaa13618fcf53e9a0779681bbe19f70b66f3d2d1ef986f0f0ec3758a048e36da8182a7b3422324d3796db6adb20cfb8f4b64e130dcfc373792c0db6ad19bddc5932f05a6f2c48ad5ee8d89c26ef85a84ed738a9ff617d6a9cad99cf2aa9e213d59c59c522ab24597)))))
(br 146
(br 109
(pk 6 26 0x25d6723e829cabe871b44ace2b121956044e4a6f46cab71620f2bf9584c0b715363516a6c2b530b53ee20784c0643bf2370637)
(br 123
(pk 7 33 0x14d7e98a149e5b70ec2a07b261051f95c46172199eefb0decb131dc5665a245128460af5b508c9c7ef729c6c8f46e6965865a5de53230de6d523f7bb45042368b0d5c9a53ebefbf87ed1e62fc5e0c725e10bac6d6eb6e791995c150b0a99e2ee8a782d1047dfda28da053e0f8b83cd1aa17afc461703)
(br 158
(pk 6 23 0x5e6b3207b6e3ec43d39f7b88c7fe6536a03cfeae07299f93ee6c70a94e5e3b8a7cdec7b3712ef6e48d9f2a64742cc739551ba3c66efb0d7e23cd5932b56dc0c6bc8d3c35e6cf)
(br 102
(pk 7 22 0x7d69f2f2242c34d59c28efcf215175a2a64a27551c90955e4a2ef80d4c9c9df97e6d1bda3cc639bcbd3c2d4526acbb4071865fdb52b142f678bf9f709dafecb2064ff7c15589165c16a5ace38a36f347e6562afc0c7c81b4669567c8aa6272537d38de1f8163ce89b9d6e61495cb121c8d31bfbe332f386b39db54a77e68a78f630e52de5e7682b532e7353a77f)
(pk 9 25 0x1fd565a79c48df5823cf8bb91ff0c9b23769c53d7ecac1d0f962cf209d6728613036a3a792cb50604b8a1f219384f08cd9b21a509b9a67bf86fd12d26f7c17f713cbdc526904e6fc9b36a0e3a689a2e6ce09a6c0c37a7a29f29683b22359f36966f2ba3e33e36573ad0dba10f5a288dfd02cad670b8da717b076bac7dbadb9ccdbf9360c5a172184c1e4f8018ba3b0e599e434d3facacf2e0864f0bb7b7426ae85e4b7b77c0613cca6cd9b92d4c7f03e36d790da2131385ede3b8b3365caa94a73e452cc1be45a734e0dd06e463bfa162f4681fb23c1ac936fe68c427103c6d11cd109bf68fe3f8bc47b5959a3259b88d0b074e35210c8e8fac84c2f36711fd313607a0e9f7c21cb3977c9beb119c5ec36a6d3c391f29e5826cf68a9aba84a160a07cc7b5f8276f20c7c4f2f26d284c83079ec4a079b87f9b5481fcc3723a0f6bbe27b999e062333)))))
(br 152
(br 126
(pk 7 25 0x4cf36a74ef6b732646c7d657ee295e2d4091c0646c9b0356a788e86e64d9388e335b09cb68f3fa987dc84e0fa3829e4c60d03b6c06b24ce9e431bcb259661e9f2aad8269ea69a4249e42bf00d492d1c27098694f75a847136d90c6e36a3cc72e6d98c06b3be15fb4485341f0e91de58dd1e7f279ef5909c190f4d1ba5bd)
(pk 9 37 0xfafdadcc995a219646eef908fcb7682815049db194cb1577f16da461970991cf4b306aa2042f0ffa3b4dd6444bf877bb4798c61bb50b8f7add55fa973d7323ee9651d715b759d0e4ceb69741d3964971f1b8fe14842d6355099ebf4ae473f10a5cd4a2c3397eb931dd995682ef62d7519ef44a6dcead76877a67359a21fd4a5b71dd958b46a83b220ecf264d271e504b26a639707c4e9a6a97450447d0e2773eb09dfb444d5b6652ed116d394e3eda3543c91c277ea97a0b74ebe41ed914c743c7739769e877aaeb16bf56257d0c41a1379f1622d7eacee2a692cc67bcca638b46f5adb3976b9cf61bfb79854324b7f2f1bd2c8e1b9a8b89d3c267bfe663ac547a69e96214602db2be9e2f61a9c137590e5d060605e41cb3fbac179b1f9a0fd52a9dce5a257c274bed96d4df068885c145ef66d89d1e058bdcd7e75d39d6c6174ef4f84c8e863fa598caed11dc150b1b506e68f0b8162f3720db7da730313e2e9e7a2b))
(br 158
(pk 9 29 0x4bfbf69a16729f10c9afe3ec0621d911de47091c095b08ece4b21d511d047b570f686a37e288564a5e3fe189f02405364a64cdc57db14eb44e9a3baceaa85b0c0b23a582f7e3ffe95cf4065b0a036cd79bf390c8b48aad8316c0a0052cb664dcaac668b14a5fb7f9746d36b25741ace2d01d38461590dcaa0cfdb2db018dd4fccaaad4f38b65fe9bd93ec29b16e6aceaa557918fcf03cf4068593ee4a7cc99d3c5e2781e5b5108c065b4daaa69e9fcdc2f279fcf55c9a7f190af4f6c25a78616e6d38ae2bd36da9e1c01239029a7bd6486965da86ea61bbf94cc2331dd0b217b1ecfe8591de49b0e3f8c986a7aa7a16ec83c9b7e5917a780ed34749e871dd0b17afc5a70fe9fa061ef6a15f36785196fd73569340b6afcd647db08199e074b8a2858659fd0ba0c946e5390ed821bbc29a74b3931c7e331dc7d9e46efd6194412a9a62ccb56bf50b2b6fc85b65e77c9b4e075f80c812c4ff4c7714fcd5c57aa569b9cf6c1efab4f290bca284560ba59940935479297e4d795b26d954aef2b903069b1694c84b7fa5341f30c804fe87e04f3169ed540c4bd9379f1f)
(br 83
(pk 4 6 0x872c199f3f96c2623)
(pk 9 31 0x4790c7bfe8bdc51f3996b6e0e4d2fed99a5125bfaceaa45278295c613914d0ca6961dee6343d778991f8288f58e733ad9fb867e88e97338cc8c01cbdb0fcb336ad4c5027edbe7cb127d2b6fa2ed4f082d55a69068fd8636b76a954a733df94d5a662cd34d93e588d9f2f27c6fd1768bcb499f8a38f3398b41e77ca86389d762aca529ae6feb385883ba8ca50f32a7bea8b7347f388bcde6acac2736435927c1e722d1f10f7105025c529a56eb6eb2aa4fdb05a0efdfe67bcd14f71398b9c265764830629984ed961fe6cd865551eb23e9de0fbfece5b7278ac25cd830bf3308ba0484ce2b936e6c937d1b66413589cdab2b3fed1e3e3e5a32d0a44fc7a7936a82b6e074e1bb55da434d01ace15929bf112fdcd3a3dee76803aaed0c55313fbe2c5daa66b343683809db03e9e592ca6714b1c48ddb2ce06d1098a43bdf99300dcd39349ee2c7852ad489ab38b6d4776dc1f3503769cb2ba721a3ec8969f060ac56d5db664c74a45d0a90b44e5da28d359656a97bbf97fcf2e7e9fdb641550188c9e6e01716ea9a3209c29db8a0c59f8f1b4d402c0e065ccaaef1af955577b752c063ec6d716c546c5ab125d0c954d7e837a7b))))))
(br 143
(br 126
(br 112
(pk 5 16 0x5fcf91879841d6ab239369d4cc8ba77695d0641919a4bfa62773)
(br 119
(pk 7 14 0x59f848ba687a9c2b9db5fa998d56b4ad810de695a2e568ee1bf3f51360137ed0cc8533ace0ab9735fa2d4e74db36dcbb54c2ebf97047b57ea7536564529ea8aea2558b2674fdb5)
(pk 9 34 0xbf8deeefa6c6a7b6da13fb72635cc82f6a323b9760af53c8f20c8addff8da05a7ddf1dd87293fcddc5164bea85a26176e432c30a3938d642d220af84390bd4deb473b0c0b0b76eaa0a5743cf6ad3736f642f3475ab42a3636c2fb9ee3f605228d0b5a9d66ad6ead4d09937ee0d1993bce3ed1a5fda3ac2a76981dbac2a9b1112b3c494fde64cc61b6992b83a6e8b9fe29bfc66c36dc29b8cf0da6f9f7b0c5f0215f2dcf2433fc5182b6eeab3b935515e7783ae2a685772ad31bb4d2dd1513b9ba6726a68d8726f64a7673fc5abb2ca771b1e2ceebb298aed53390b9aa36ccd38e49dc7a28fbda9e4515da6b7d342d9d2948770a6dd902d36dd95f339dcdb6db9453ee339d336ebb408db379aea8d36e9c8a151496708d76dbc19d456ff3bf13881b38a2a605aff8a451fe1321228a9b66640b8bce73425d46b146d2ba1edd6a714adf9f1aa9ce82a0ab9214e9b95ae7618557e3b8bb1341a742e9baa4ce9b0aa77931b7cc3bb54da0c8a81cc83eeb0526eaa8d05198b)))
(pk 9 27 0xcb6cafc66efd4b8cac6477514dda8b299babba87c279ba2c959e8d4320212b870adf8b4310f9a5e7ced0a227a68ddfaae9e594b6eae639f15ec8350eb623d3e6e260a9db1fee319361c667fbdc267a577545df9561e6b559572cbd45976372fd0f092128ba84dee7b15fac3d7bc3a4dcf7de35632191801870163b95d7276a16ddc6bf752ba27abedcf8e47f7db0f2f0151dc4c9783446fcadd753721efddaa70cb3c7202ec2b6972bc66db75bf4238aa78f2326dcd5fd32182e5e0ef1becf0f698677473eee7ba8504601554bfb82eb611c78bd0e1945a37061e7b4e6098f4bd0e6ee42ae2b0c177b7386f54f7333dc26291cfde8d1edf815ed6a02b296af7059a39a7530bdef2e3d4712911afb1757fce3b86ee7a876cd6a054f975338777276d9458d5f7d32ca6ca693154f064f8ab3bd554d278e5b73de633839d))
(br 146
(br 119
(br 162
(pk 7 23 0x350e4e13dfb7c66dd351bf29bb7fd40b3f2b18ff8fd86a472bdd7d40b19a1e479887ef9eb68c70a46c3854c64502edf256ddf945d55eae61488a1c8fa2d3f2f38e612333fe88d698aa2e3888454dd7ecad1d2385f162e8172f790bf9ce71097b51fd884bf9f6815f39cee554c6a6ed199e523)
(br 166
(pk 7 22 0xba85c5cd6dc8ab39679b5973251b8ed31b9e42d63d4c9bb092ffdc8b5f8a8dbe85ee1113c7afc8f04a3526350babf4242a8e9a7b7ac35311bf52287b5e632134b2b77d9943a991997ed536eb6dd09458575418a75cd8cfef0dd16db8ba9afe7383)
(pk 9 26 0xeecacbabecffaa46ee310ca42ebcbbeccb442be726e3c63a6d8c1896fa4319631f51298f4247757178b37ed1665df7517a598ca2498a31ee4b24508ad63e98656ca27024ff23ba3a6f82ed4863af3c22f3ec9d2021b8cff788f065f8d5338ba004889c6d3499536f717829c5fd8fb288d6fe521aa11dd649bbf34b8e3437153455c0be9089d66731d16f71c4af718ba8b1572537e995255ea3753482855b74d8d54db7728e02b9face9eb17e22473adf5b669358c4e1181184fb2547b5062b91ab6faaac854caa3a7fcd85d4d598b05e9b13845851ed42ef46ae188522e7483b1776e4dcb08e7fb9d4b9cc63fc4e1331b992e8f1a68acb9a2f5b8ffc7805370245d3cafd1e62272d0e4cb5fd9c9dfa3da8626a9747afe5935660c5ce618afc952f528b4b73fdc15051ab6fa2cfecbc669d226c5c2a8e02a3a4c6ac63fc17dbfee9623cc48b14a6df78b44e4fe56e73b3f6d4fe15639efb7010dd36a9551f635428d53590aa2db71fcba63846ba1b6fde9057b9a7ac2c52d4d3736e1747bac9deeb1541bc415958dbc788d526c4ccae0437b24ddf9565c9ad4e8d2d65cedbf371ed)))
(br 126
(pk 9 32 0x397695c9f7582a6c9fbaa5d8a272288b67deaef33dd65e1795c2f31769f07d5dea94d8ccd4f27d872ed4281fbc2a2525ba28589b3754bac02b142a47d55917f51e48faa1de8d219ae1877178a4ed1e856796dd77f342d8667855d47de6e9fd1058e47728b44029b47a1eb14ae156199fc60b747be3ca6cd4a2170b79f38369bb99fdd9d4c8f0bcf285b8df627f65176b9d54d537d64c59f61bd8f5dad6e8f1eedc669b36f55865dacf0613f321aceeb098898dee94a3c15e88fa77326059451aea75ef8628ea03548f9b05fcda85bf78534e72615179e989cd06599f53cd27c2f276bbb26a17971daf4666ac31ebd95c7aeb72e71885218f54dbf27c2b4ed868f35198c536eb16a285e5db9da2a68e9a94426727ae3089c93bed5387dd37c9d9c65a2e538a416cec9ccf1472b1eace5df582f7b3a4eb0bcc3ba2afc2a318b)
(pk 9 33 0xb29a5e7f61798ace1509489c3827d657768f20487ff6b0d167f62e154a565728872ed459445d52ef9266b3e3d768ac6bcc7b76cd1e9cf582b6185eba5e7305fabac29b82f9f42495b702d628558673eb47f19526dec84e5c67a2fef0cf87450970f3e9b75759c95dda35754d8cce4625e4a7b7e4593b3b6fc2a4fa87b9cc6375b5cddf05516858615b8cbc8dedc67cb174bb75bf965cc6e4a8d3f8d4cdf788baa3c8c873a937b5b716b9347976bf22b0c5d4b8bace238305e8b0251efca471730aa804c3cb24cd48345098fe942f9775a73b4b22e0498d0b739c9930a9676f9447d9db86fbc14dc662ea15fb8c174525d38434d3db9c029da36dbb9a6fb4730efe3987dfd28f66bc8862f587f13989185a16988bb331754e930048fa6c13cd4373538291fd622fe72130bc68725a791b494f65171acebf53b989c51bd05e9f73ed289ccda3f9192e9cf9bf759cdec59d64518bff174f42ac37388dcc154fd43976b9ced9f756dda3cd86bf1cd937a8f11a5c94feaa3383f7)))
(br 152
(br 96
(pk 6 26 0x7cc4a2626343fdd4edd2ec2b4d83aeb05672db3fc641a6afe259bf31f6fd05bce7c1df1837e6d6e2e0fb1f2cf58dc2e6b163fc0af6f437a675803365c3d2f47)
(pk 9 25 0xbc3aef40bddcf13259ed279ec5b16ff42d4f179fa3127cd0c6b6f74d8063e7c9f9709e2f3177dc69a337de0bc79b82e7ea28744f6a015e53d5a633fc7f9b9767a21b22bdfa0d2fba26c582f65fa3ca797fdf2b5ec17b68b2b6c317c195ac3372cbd39eae199600bb5ba332bb8c1a0a0e8645e76a7a5c561ba5f6c7226c5ec976597ae4cfde782b813774417b69a26e1bbd92da8d43e7cab4f72c6ed19a1e8ac3a0fedf30635a1ed6a69ba5cd5cc9e19212bc20cef3fa2057215b6fa84e09e69e32cae83318c68704862876921c764395d6c370e92cae7fa0db73489cc6378f07c642b0682b749efe4b2598efc14966e27d93520c65f7a3cad7f03fdabf5710e18178c13dba6278b4796e95e317c909b95b7e6ebf95c7f05cdfb49f45f313e98e77e8b4bb748a4f25bfb0c02568682f4c16685a0a8709b45d4e14195e576187f8c4bcf8ac4ec1d22f3c14f426228bc7803b71d0138399c2739c19362c7c99e3c876a0f8f72dba5e597ab6a98f4649f53326fbd6d4f07e5c308faaa3aff4e36cdb43abd1a97352cb90fbe65b7e8b6d23e0fd31a3d4d5c622573d3f9d4571e0d05eb))
(br 134
(pk 8 30 0x188bdd623bf6d8eec3394f82a6e218623eea64c371c6fe81fd4a55e66312622795509be1d89c8c3f851f3550750245fd2fcfebb4741567288fe6e0fa180ef317f2d9625cd1c57f3159dd6174faa977dc114aed39a70ddd53e723c9888764430a4711c5e5c15665020a4a8d8da794f85c6eeb4bd32c8626e2d119291c4c0a9bb513be5bf9ba051b3fc8e1343aef30a1233112b82bb54eb2696e8bab3914d42ea6324b391684fdb46d213fbaaadfb2b0c9fe4fadb4ee76a9723d26590a136dd672c974153712675e7f593e6a37571a52d644cb7494f237ed6d90e96220bab928ddf948c967fb6fdd3c40a786b1e1785f1e6ae8d77cb3ca5cd18bb9e15c708ced7a245d09595de6947466c6750aeb0628e9312b3ac4c6a6ef75b)
(br 179
(br 113
(pk 7 20 0x6e72058bc0ad9e9e350be698bf431aa7a065ba0acf7ee8a0c1f17496e79479e90d33b189f0f3469cb698e5b9833860a93d65a35a0bd5a2b0c854f4f2aafd350288984a262b619e9e1bb1c8ceb39478875a96dd4198d4e23f7)
(br 119
(pk 8 26 0x722f158e4c45d557fe9721258531c736d679a814ee0af440567f19a21dd8e7c4a7469d0654ab5847decfdb17e44ad633920d848c33d5abbc6ed5f78bc142b31f586202e7c46510afb8ad5101ad0a96132b668cdce392f77cfecdcebaa75a29379936adb239c963a2fb387294a2314dbbe33537cc9ac8aca6f80367a72a96797bf25ce4c2a6e368b86e3330b52fd542b53912b42e0bede0dc42371a685bb74fd6e82933b1a9d5a230289c7a4c4a57bef4b19)
(br 107
(pk 7 25 0x25c6d6bc88d4df4fb84c647257a1490c3e2fc772242a75dedb6898c7a941763c18f7ac17b69063b20d5a72330ac5e23351aef3fb4befb3207ecee28cc263856d15387ce1057599e2f56ad95a21fbcd8aae22641b45ee5b0eed1dbaff9c56c19453b75adabf9a2da4cad3efd111a6b7c9a1715b6e1496c9f4d5137)
(br 106
(pk 4 11 0xb2ad0afd9ad13d0748e638650637)
(br 101
(pk 7 25 0x9aad552bc5d85e159b45d15ec2db976e9ee46273d037cb1e9a2e433fcad02b5b2e430f9763cbd19fb655bf16c8ce5c447bd318eea65cf4b98e5a24863330bddbae3ad0bc56eb25db47284f7230bc170a4b2333db6623fb3892fdc2661e71563c526e26c0b2185c267f9fdb6e6ecacc34d0a397a3211a7d1a22eb77d1b24d35ce2ffd1e8f22e1f83)
(pk 9 32 0xb75a6541a1730a6b85cf2d8151f77cbdd607c95c490dba0fedc679f78a9ecef23dfe326266e16e3c8c8af238df87b866dc771b945d6610dc4f447b7e212f1c69fd11848c5eb63c867875c5d681118ad512fe173914863ccd3082ab557f41c2d119354855bae2e4dce3b84c9337797e82321758bc8af29f5b12618bd357ebffcacfdbf98a0dd3e878bd7e96fd790dca2db4d317fe23149670fab5994d22b6d2e0183045475b4b8ddee1f0090c479882b5a14bff9a1b86ecf0f804f44c23830e14a4a2aa05a6467cb915e5d6327a26309837c4e010f86e78ad86e291995b7e3cc1a05c40de3cc55a68bc20531a584c3e432ecca9272959c02b157e14a0dfb314708dc6d98de42bef2adfa0c7bfa06ef5e6b5ffe573380d6798c8d43c5e3173926dbbbe28dba5dd69156d2b6fc97b390c1b14ba5cd758c73e1b9186e2e1b9e89bf5fd82566e960171b751a433d418c86e3fc6466b398473a6bbe014f9789a0d95afce25b158aab67a15a6974ada7))))))
(br 119
(pk 7 20 0x1345c71a5d176a5d84662f12df8465a993e97dd3fb54e908f4ce456088bedc55159749bb233f6c15a4c359f5b41a333905e5bac9333db7167bc59aa044eeb06a5cd05fb4eb2d27dc95a6ba259e77937a3137af6e39399f989b8bb256917d7546b2edb71)
(pk 9 32 0xa53e216e979264d906e8c518d4c371cbb1414ed3517dfbac178d8b6dcd165152f1e34515d61f55432b57edb17b8c32a2556dedcdbeb22d6dca219093b3578a22eca9bfb26b6e5d1656d5a05b6ca27f6a62b19e9421534ec15d1a3a43db415938bb979af70cf9adbd9759266a71adbf9c8b6717a56976d117735c6399f532cc590fbadb2c84cff23cd9c98748be8cb36d3521d0c0fcbf73d2fb3bf167bdf9444d2d1f6d96698f5d6f10b56dc42d21a4c22f96bcaedb759c926a6273fdfcf70f9c528c6efa7c1d53051fe8e9e25d83a4d654710a06b469b2219a3ada4b07cc0adcc5cc22f0c91c3f6aa0bcd4d8cdd647cf8fb7c9cb8c3f62f2c82cc602d3145ff0b3228d4d55e965959caec1396aef7f61496515df0b42fcc9735c4aa931cd6c36939ef75985368f4f8f89b02c1b8a50e32d71239848a1f17bdc93db20cba3fcf14326f3c737ad4b200b89647c864985cd65ce29b69735647f6bb531117496b67a4b3ecd586f77f7b)))))))))
(br 100
(br 162
(br 161
(br 151
(pk 7 22 0x53077914483687a69484637ce236ffd3cda077f3edc43ac85d5f8a13dffb288d291b5484aa772a9cb672ab89665c3b9950e8d3ff3344a590be5c53ecb3bd15c6afef94483494852e3b979d556161f2b65e1157ed)
(pk 9 28 0x46faf390a62b9b8a2e83a4786cab23269cd1ce5009d52a78e2bfeb8470bd31985495a83e2ba7d51262355fc8ee4780cf4facd73c775534a12f91abab5d295939dd4268ecd7312b575b16d4f7c23bb9ed717928aba6ff2c96555b7112924d5d5600ad8fb15c364a4b484ab672991dcf38477236b98e157a3dee4c4ee6be17fe63957c64b153e14f572daf4f92f06c0b8b1526bced71ddf32e088ac5ab28b9f2da7dd352961a3998cb37c263862a524fa05b6ed71dcf29a6aae4f38a5c1a89bb8b67147afb6b8342ed58586d1e4543b9f2e2974fd53e659cf17864d11de55dc97cf0cc34338d26a4c6571532ef564cfba9d6cc9f4f15d64e22e9768f2775d021de99c3e2f9b259c528332379be8e499cf563ec1d3d07cab5d88ef5b725557981ad72f25974e74f7f0297f551f62d3d052794f7b9e0d3892d2a2eeac7a934ff33989a7493e33b14a69e4b151e9789f79c4fa9cd05c59565c9f66fb9ce77f17867124ec586644d717069cc7c0d5b4b857b2b66713de17198352e9d84b5ed))
(br 146
(pk 8 27 0x5dd362c6ded75afb1b5f951a444997aa474d8f0988adf63847a8ed72f9319784c65759c2b3a2df20a638da7918bd268465def0f42fde351f00b0e0d7531dd736a476b282ba998aaf850bed0c70c734ea618b2a4705759609919774dd722eac92942205a9908552c66ed169a9c9e8c5fce773a3a4702cb30aeb4250e94b28676958c7332bc3323718778ef98a49c98e2f71cfb663de39b25931a60534e59d6d98689bb2bf62f4b198467d8c54badc60bce6ec6a598dae336942c4db211e7259c99887ede1197ef39ccc792f2685ed4f)
(br 143
(pk 7 30 0x155fa423ba1cf13856700b192622ab0bb66462d9754e2d09966dd0265d0bb3e76299ce51e1556bff0578d4e9e92759721cb6a7e64baec950e50929786716252d916799b0ccf2eb2bb525fb5cc975d91725c47ea62ace4aeb8f16ab4b36cc66dd7e54384d16735dbd)
(br 164
(pk 8 27 0x13ef438b9e32ccc6ef92a1f559fd2e5b2793e8d069c8bcaee6ea4de3e713c4da7c79c5165d9c8973aa7b2724ea9b6709f3e4bfa005ac39169a26133cc7909b5d672db9bf45b8fe289a9e7155a5d16f1033cd470889e9a5b38bb1732bc246bfe9c487e64f0a0b84d25ed313fcf54578ae5b57aa966e7bbf131e3270e69252389ea6f113f9c5b754f93cbc2f4a8445c4f71089dc3ed12e7356cdcf9715c4c721a1127e13521f611e70a754f90bf5e9368df056cead0b31)
(pk 9 25 0x4be4dca7934b29e3df5a257f25add321ccc72e105c13725e4d0d07d5c5b3b8b6f49f27d529fc89e355b199c8ac5b0bd3fb4e605f9a6c33911db9bf34aeeb15cbc233e33711fecf5f088f38661a2b7d8cf4975a724b3bad857adc48c63caaf73c5b89069c2234953296e4d4a7f4953e2b8ee2db9497e8fd8cb4cab0cd26efbad294ba2524953ea6c76cc727fe0d25312cdd657862ae1daa98c5d31c63969f1126cd9415d887ed534c2bdb356cd0ac94e11887ed55648d3c4f3182bd3e98ee44956cdce54918230a9f70822708b9288caf06b66a647731c99fca0b8e58f13e5c8eab3f82b1f23a5d1ffa79fea95aa7fa2785c760cd3dd69f4bb1cf5e2298f1475946dcf0692663555683a9da79760ac295b67298b89fcc4fab1dcf774630f2f5b2a994b2a325868cc9465dd1ecec22b6255d6145b595c23553759d76d11e8c4965970295198d2e393293216e578345dc45b4bb257113ece0572aaceb27a4cb25d1cb1244cb9123e278b89f5)))))
(br 174
(br 240
(pk 8 27 0x35eca995cb311a4d4a3c2b25e691f1d5f60d10dee6906aca3d7d9c804aebb2a4bcf72d4e9ae518ff6d0bdee9f146238b2a9db353c475b268095bea714f6e72289a097f1fc36ab538b42b1fb34fd8f0092dfc2ab623a59931f68dace59812232e4fb9caeb3549aab1625eba2dfa3fadb512e2b0d29ddc45bb4af2c6baeb3aee3bb9c9674a7d47c431ed6de82ef666511438128b5b3262ee748b1469e27cf93a73ee2dc48bb54a5498e6e43e06c59e88c4c06f388cc61f1dddab24da73cb6e9f1acb9ece4970d846264924a7a56b9349e45ddf99cc5d86d095b0953c5baa53730ab521977d42676b356739e2dae4a7b9b05409d3edc156dea9255c73d427e600ad82d0df14aaf23cebbd71)
(br 230
(pk 8 21 0x4e9c4516a3688d4c441347598b1ca2aceb52bc6a025779ded089194c4c13154f03ee762c948ebb0ee146af654a748b3b52969a926bba36d7239fde8451e4a25d7531f126235b10c5eae5b4e968e352efb9cae451743e737162c9359c471527446fe2d9266d16da8b7ae44ddc9ee6c9c896ee3bbe4b30d789739ca5a6250a4d499ae8625233c914f721bfaa83e04aaf307c7610b72a54f08c095735eba5bfd)
(br 250
(pk 9 26 0x27b8a735b24bd9243e2f1195dcf348b9b3b5fc4d92e22d9c6a82b3b65b50b63e5b6995c47fa449aa4cb69c4b7d49a2a53fab5cb61e3d5023edc473695dcf69ca6eafd2dacd7444919122b3893e99434bba241fea5711b50b6e54e583e650481bee3f75c2b490fffb34f79735c5eab55739f38cb516254f753d23d6c36c6390c534cb388366530a344f479d20c57f1c978e2f44f35f8a7d935a8e488f78d5987a5ef70d268122f767ed5d449c88c7d95c721b639cc97341b5b07fa8fe22eb876e6b25b1793ff4b39c49e77268970118aed16f99fb36719abf82b44d481b231fe74937b0591645f14e4d16970ae9e9d6a3f889a44657178453e5cd0bbe64f3ffe89ee29cdc5fd723f81b169753639527713fda235b2746a1b22eeee22df510d3a4f47a9dfa21d9115c43bcd8e3d6a8aebfa74965a7295d9726d38ee595b25dc49335eeef6291ae0d8097ffd5555914f20fcb8ff5d12a3895da5e4dbb9aef5d404ad83e2f158b4238b047546b24658b1e56cae96e24b7538a7924e20253c8b6a6bbd4b2cce73b8a34c1f7b759d15)
(br 260
(pk 8 23 0x31ada52e90745e11b561575b313e5c495e712b89908ec21d886dcf138fa583ee20fbf4f409576915c098713ddf253b16ccae27c49c44c1324f697e52546f91dd4feae9ace80d894faa5dae72bb5e258f9e9cad21343911ca4a7f65697238762d2d976921316de9af7111012496d479c40da54f0996cae4b8f8d6ee4b11099cbcc7147805e8949e11eccaffa25c56fdae8d4e2b8b5e741f3d96d6d349ebb51206d2a993dfe3a6959db12d7a7403ee250694dfd70d1826044e7ea4bf9dd2b3a2cdd278a3cfd1d8fe5a6aea6bbd3ab8916389f645ce91c5e9cb5dd496746bbfa2ce54cf51d0c5dd4e7ecd73c1ae307486c21585fd4ec49444aa353976215253d9d10f1aea635489957196e9d4775e259f4d537c4ee79d8b8d1be0efb8871293)
(pk 8 26 0x4ecd9363e972d95c2d8f93dc89b0a794455d6be37c72e205098129d4dc91edfaf4131e2e23c674717afd2bd37c4a0d7e93cf43a1c66d2492f416a83ebb856d99669a1ecec6f81f9d0d552ee049879c1f57650d3f2fd4f8527b35dc88c6500d33d960ff1b355436fe9363b393d0f6a75ce64a78b88e41b2e86533d7eb9a6a5cfe534f1c50c46572db525fd7f27d30995c774b96df206ded548d3daa81246159e9241b7113e755d274ae0a04cb36696d40ad9e958d7ca59431fc868f78ff3a96440d8126338daff7574d53a6527b9c45cc743906ce8e41a8eebc014afd73cb60523548885693)))))
(br 166
(br 132
(pk 7 19 0x9215d3c577f1ffdd5a09036a45a56b913d3a2e4d56aaddc729a89594dc5952d444b9dee7b8dc12745d5b41d548b4d582ad2ecc4f759257eafd982aef47f27ddaad394f44812fd30584f494881463d40bcf309a516bba3a7caf1118c5b9cf549ef532579841a339e223c24a9d7952c9863122b825ee875b)
(pk 9 32 0x2348ab5b39664cff3d73cf64a7f34bdcfdd741ada8b02722a93d532117950ed7adae7b667f08d39621ba9b37f32a9d8363ba3c9e6943b9d8c7fbd95294b6c1e084c6602910784898f2ddf64dae5b424021330da4055486c70cb424ea33b5e0c22518b04c2dcaf31d86a96cd4c984f2a6d2c4eae067a92bf3c06b4c38f5cd4df7b5d0e3db2f6258ce6630947dc78a5b1ada5542dda4a804a8d86e72508c195cc68742497ee110d985cf1e6a4e76d39c315d5529ba606d86d7537bc11ed6d31a59adfddd50dc4176d22ed33816a55b167686a6a1d364f3c492f24ae2d71b4f48eeafd4796eee08b045aef9119a6daf7951e8ea9921b5b8f2bfc0246bd9c32c5b6111d5cf78f3cf15d821b5dce7a535f6d6ea1da82d856e2cfa749a524bb63459fbcf7467892a7b5b41d13a5843351163eb37fb4974cf6b6aa41e11796b6b9f16e725c3b0f04bb85259fcb7ee3dc36fd0751d590369ebb9ca94268389088d270aa5d5067b43e0d58ae737e9c8b55624a2d708e9ebba6c43e692aa2ba54bb35ff5567f8b84c1201afe4f754f89f35ab0cd24a01394caa0d56d7059d))
(br 164
(pk 9 34 0x678d2cd293db5e9f57d354857fbbfdba8fb04e52548e0d1dcd2e7358927c864fbae0934bc0d64c43264af20cfee4b64f12a2639f76313c560c11f6316eaa7a7b1ddce8df13219cd2312214c8713ee4f7f9ce5486affaec62d188e41f3f9cb5e97a7ee18a5eb4d77a31a784d069426c7cff45952b3d12b53ffc12d93c9b83099df4a8f74b4dfa6298f7ae3e2d0ad06317196c9ee41a85b0e1ce723bf5df113d9a4b64f0acf50e8310cc404ea6af739590092e8621fe83462ab3d07d6c2b278b8b286e702ce5cdd18eed70ba0cb64f3d55856fd57099134fe1745a5cf4b6473fc9f4d8231c68b5cf12a946f9666973c2db54383fcc84cba2d8256a37fdc877f8953c8f6080cf84c579830f068594d83d434b186862228f2bd16ae1ca52c659ba834622d82c2a2dbd10c5d3a45184d062b6529850f86990b90f699890fd4ac57beca644a734b323b3e2bf3c734ec30f55462d73da6a5c949f1d6bdcee790e3e652d82acc69862b89911652129c1fba6140b1be0b7f84312bacda34093e28abd484a70b5ea922d4598c5ee1a3293c26ad6bd2e4a0d41f571)
(br 178
(pk 9 25 0x519d218a4e909dc658e286367361c4df3bba8998bd0b4b6bb88dbf238a5d4886717229cb598e2f47129e58ee727ad71a4bcb62dd587dee87170877134984f9199874ac2b76d3aba63179113674452d9496f218f2cc465fd366330dacaa74387c7118917eb5337c5edd177c63ba4a527279732cced15bf46217bd268996d0e9373ba91a1363385fb5c65d9dbcce686534f1ddb759cc67a1dea9164332a34be58293189f345e17ceb5088d53cfe7a83ea07cbd525d988fe2789f16d5ccf284c6ac68e9291734aad065be70ca872243a5862ba95a6daf4c9e15197a8f3ce53ed1e98831659d02a9e3cc3cec735da544b35e63e3d278c41d30f3c6a7ae64ee200336162b4cd90dfe699302c4fbbace271fde4bb93c54d47722d6c5e7321a2de8b64fea3c9e98a4f0418a2db71df046547aac26bedae3bcd9c506927a6093a77219665efd2acbc3)
(br 169
(pk 8 32 0x9d537c559b1f03ed1cbbf49d633d9fa31cba0c5caab382cad726c592a5c657f06d65d98cb12384fb05cf4fe4353271ec7d8f0cf9954dbca0a2d82404c926a78ca7be6384f74e5398d4eb4531f44fecb007e349e136e8bd5e09890865b282e04b183a6be760132dfbb3051fe894e804f5fbcf8e8f60123e7b2c953ad792dcf6527bf49d56c58bdce1a3d99494c28b1969aee4b049073a0d7e99934924fbd1ed8affd0b56b2b5c95ccc2bb9163e5b16dec4b656b93e5c9ba7711e25b4593dba92a7569b7e60492d593a4766c9e2f12c790dc672553142cb27f31a2ccb2e18cf91d7a055b2691b42dcd2807f527ee693511)
(pk 9 35 0x16e9cb298b68ef7449ea9b66268baac59fe558346c86f28c7cf07cbc099697ae93ce238841f3871160258e98f9463ad46fdc43b1d52b4c66bc34bc8b3674dc49b4f9653254d8955b9feed7b8cc64f388bc1a0b1a1ef4c5e482e2f470f72d6d099295ae2ab7a077cdb084ae7fb94dc5c60d05330b62e469cd70c6aa22336cc097941a0a1518b9eb6b69e9ae868b3b86325cf8cce3eee11ee1f551dc13522d93cc756a3d5534e118bf552e306b9e33498a72d942d8b9e8349f8b6a3464f41a2daf4779c2892ea5ce499eaa85432aa43be48bc2a9b7c263aab66c629e98c5ec71708f6e55df73521c89a41a3b828ce74a64d7eb9338a75ae8b550a9cc694eb4fd6527de94ccc1ae3bba162b658b29f09a0dce2f4bd6d74b371a3552499a9c53b862b5d8f5127823dc6090fbbda4b9f0c0ce9a75b321995c7ee0bb8db332898c61c14c3ad7e982d26aa911f9)))))))
(br 90
(br 123
(pk 8 27 0x7bce836ed211f8073e2481a3c8667836571f967c5007afe70813fbf29150f3a59a77d62cd8b3eae836f65dcbbbe47eafa0451b9bdc3bc1b0322bb4f2c72763f1524d52eeeb590f2b7ce072b8fcb2064a9d3d9da2a7f7ca675521cd27c96b4f9036448252c0e1a8272dc1d267b2941128296629390c43a08a8c7eb30a3613c182a2909f2b2d8928699c5d592df302a9534eb267e6150341a3a5b23956e0e9b45b791a96e62852578da6973255069b0d8541d1381d3a8d8fd5296ed2206c99c0c1e10ec9feb4347cd5c5b21a2d3)
(br 158
(pk 9 37 0xed21e99664516ace3b9ca4b992a2a34b1259a734615a76574eaadf2abed7953b549fd6ce51eb15df1691477299fcf2f922bd89a158b562f68eeefaaf9e056a6b6ae01254ed9d591eece3f8b47722acf4e3f91455249f538ef54814a5904cb1ce5856a6571fa19520e4fe18b62284ac2b7f4a1b096fc49a92834aec303cd1dc2aaaf967954a6fee75a275534c422196558ad64c20d2ba1cedc115fe40e2f61837356755136cd6c1820e68da4de7da2f42d3b3559c2faac31df04ed9f06ccf56b294c019a653dac855f2128132fb4176a4b15902cf1941c638fbad29aaab41a077b86ca76712be40e8120d9fb844dedc12aa5e1cb84fd973d4e1596073d89af973ddb2c0e4963f306c811269e98127f6948eeb151e7b1ee972699c53e7649395aa94f67174aac74e856244ff30aa16077baceaaca715674d55c12accaae4959d35559ec31dbf2a759d3e2f2d03)
(br 102
(pk 8 26 0x9f0d9668583bad95e85e085be7eb539c8ba1b2cc2ea91153a49e53f4c97da534783884d75a323c5d0ad5c9b259d1ecbebfa9a6c799a2db4607712ee714d098fe794deb76fc9c515eee450a8da074da4cec4fc792836b42ae7c5ead4cf354e9b0b71e95c9a4856134eb3c7bb24f8441b5dd4ee206ea54c81b2848ca0e3add186c2b7cab5da0720df4010ae595dc13053552bba120767936242e1c4367e2fbd6895dd2ccf4b2e1e52d5d9a2d726b3a9c268d933c9590780266a06c9256426812eb8a53ab7c1d656e4c925a150edbb9ca065228d3ecad25ec2f3da7d3b60aee573b94e4d2eace7b172613aa08c94d24898ac81268249f0d9ed3a0eb2b0bb834c0c06de526b89351c090a426ad13f3)
(br 95
(pk 8 24 0x875fb7b738ba599d2c8fe116339fad531a1b67ce767d30da7b3f12f34f6277126bfec71758ac76cbd52fd81e36856e70d76cf8fb5f62e8563f0db4d5d33cae638bc7761be4bf6f72c4133cccc38dace2d3dd4e28fc897974c44f7071dc96aec32686c73cf064189dda21bd99fcceb449348847eb4ea59c58fa3ed6716ac50db2e234e7ce19d626449f9ceee391dcf62aa3f76aa4c716b0d2e7c8d7bb37c7e638fb13e978eeb3b98b4124b5dc2d134eb3ca62d619c4ae678ff9ced537b02f319b5ca7c0f4a45ac331dce9aaa20834ae7e1b03)
(pk 9 30 0x1d881f3389e57d44ac50ba752e3f0aab415b3cd7e0adb930a9c8ee01a7e9be55a2dd3a36ab3fb00cb48a4aac98286733da3d56155516be4a69a422ea050b0e9449c53ed7e08ae2f678beadb9f6a36ad034e2ab0ac4eeb7f21a39552954cf23cb847033b6a9fc12239ee76585b3b119319336bad5aab7910dfd3ab2590346c5b2c1e07152e243726030a85ccf0d93e16abab52e4fa769c03539c4cc4b03e62eddc2df361966eb06d3ea731c73cd158fe86b394ec10326824ed9d1a33b812b7f7321877346d0a203efb9a793058ccf1f69f961740e99c5721339d689c2a4d03c15a99e533ad89d56134eb0c07cec63818b41dfc9875af616dfce5c4811b4062d4a0b40c15ad3ca777729d8204877a67211742a3baee031feb427566c18f3457e633396adc7dbdd670b436a6f3a746c5e793b67c03c396e715d975a0e65d7466e20783)))))
(br 80
(br 162
(pk 7 18 0x735b253d1eddc9512b542dbd4d876928f257ecd1675a4f8f24a4ac4d7c5b2546bcc5f4f24d55f53836a615715c9895b751e070993c5c1119c19c3a0796c15860d81c890fa60a25049a8f05171a929390df3cb934e215a3c94140ea757c953323dfa9a8dbe40a9586a727de111847b489b203c67067713b504664f9d)
(br 126
(pk 8 21 0xa6231102b773d056f09c59d3e69c33d752b73547a124ab7d60d75e23d60a5688e5c393aae995b20a925c58ea6fdceb1d8464170984233f25cf082a360e105a86c963508d1ccab185b8762725f688a124b8761b20c9b47610541c7481501b51e17a7151d1b12a5a71799fc68ce5b286269052c15ee4660c7524f4ed9d3b6baa703999cd357725c18d65dee0db2b3d3cac93fa3)
(pk 9 27 0xfd3d10d4c7a3dfd4af61729cf6744a5de7668a6d4664f1313dfb5a2dbc95f06cd46a0e4fa39ee2e469465b9706a2d9f9d0e8af1185419122181f3a218132e5b1286c68c293a0da381b22534e9195f1ea5da8767285cb6f77941d4986891e4032c8083d7d1392fcf2a8267c7900d0c8c9d3cb9e19d2e59835a8f2b20361a744743ae93af72a30511abb52574f24c9fa03de52fb3b33f7daeec14d7c99bf5a4adf6f944e50565bb9ec3350aa755d119f93a768740788c1f45e8dba37693d823f5f73e97227469701a3c54cba188d899d1eb51fc8c63d697722e112e4263a6c5ac347aabdd3b1aa3c8e9db9e975b253f49cfd7a239f7b08ccc8f3c8ed037b530253a9728e59faad7cac84d349f9725dfb27c1e54918b4fe952a955fd4e0784c9e9739fdc3da081856962096c2bae8477711b2e09023f246d3033d9d1777a9ab29dfe8460cf4c2b2540d399d0746a7b0e219e96c4e8700a77fa3966ea4726a943904c2b24f3f96cf2976a474d0b7254fd2a674268616ea457d6f9cc031764803439a2f105e89c875b11de4960f0d40cf44c7b3a4f259e8bd0ea672b23696c43048e50d81e5c099473b9feb)))
(br 70
(br 126
(pk 6 18 0x79e2905b7239cece152540c3f06dba4ea1cb83997931e728fe6b361065d3c4eb46b27f3db9afd90c68d1c9f1b01c7f01ab99e6626bf9397708d1c6acf39735b236ae8370605ad)
(pk 9 31 0x63935d3f8381207bb4a9f72780e741b1055c8964c6bd1804cfa393a7eabf52ad9d22ba5da423d485087afa182f2ac14e9048dab2796ce40f0093b5f5744e4ec4d491f3e2bb4a9d2e25bfb836ad19c472767d1e6929852dc7453030372e27025ee354127e7491c0da78a3131c88e21cfc4c3685be4e54e550d5c5728c0d95ff413ad15286a8c0335ed0390e6b5d0504d2feeca549a90e57da95d9d03024237b83627fd25d3cb6e510eb31edf2154790cffca8864eaa394d6694cfb249fc4eaa4fa7977571a93d67291af3399041e4fad8415f5acb827c4cd42b416df54b91469a9d1f6598ce21daa3a19cb68f1390ff4aa9a795f6397f42b18e7d2e139d25593b4c51ba344833a08567ca982d4a769f4b8748d7e9fc9e9da5cb60ea3f588e0066b515ead3aaf93cb672691cebc230a54b95ee3dea65c11ce8fc823da1c493f5ae10824a82a24899d4e91a8753b032789c470788f89548372e3cad8d4afca97ec045c574e8b36504e255a3f5399924d55f0adfa55aee4da663836af8fb2dace2dd8a5dff40cebaa2dd6954d5fcbba6ce94d3c359f06dd6b246cd57c146bce44d696e5d9e83))
(br 60
(br 220
(pk 7 22 0x13a4a97024c13c29d3fd83a236cc1a4b8265986a7179992ed225220aae846a7608050622ae0da7e5cd4970ebf5ba334b05d949596e4703cedf9053e70cc10d8d55c4a4f2308eb59e3d82915cce5f2ad438127f538055d4ba595c1b433b5ce723cfc846740aaeae933aa86c5dc8df2657b836f63c35a2bb86f79771)
(br 230
(pk 8 29 0x8e3f9dae2c122a51fdef278f5ca2ac98f03c713c32e830f6fd89907d18219294ed7323a181e834384dc9c509855f29aaa973941243ab93e491693cfe97f4252542a793293c6d8d71506fd28cfd5b1293f857a752c697701b9b884c0f129ca9e0256fadba16e06e1c22aed4922306ced23dddf948ae6c11792b3e133f93d06ad4b85b9ca072dc48d488e20d96eba3528caec6006f09e897f4092796fac135756c6cc141a168d5695d4e2dfba3689331aa5d0672bdc5c9d0e58922675ad7c2f2b42b9d772cd3e057a4fb77f4ed0a6746a57c112f135f07ef143694669d7329899e40dcb95d5f29ade5b93a2279730b9e84d5a4f5538b048c137304e5cd41e29d518167636cf)
(pk 9 21 0xc104c473a11bd944546232276c481e1955d34c133ce2a8d120d2248c0f6a3883b5e4b7681cd289a64b04ab44ad3a59c5ce07b5e0dc15392a630500a0c26ad349ca89ae8cbee4b7d3a728cf4a3d8992a33e5c9743002862278a7f4a5708d9e5fb0a44c9e4ec0f331956c012d93ae32c14a5c2353ceb508c33078896c94aeeb06d5d7bb263269712a185ce505226090d4473a1ca7900cc55749564c2e0796ff49306c63f445a69d93dcc7df5b0ca7820193a794deb9f26a9f39369c433cd68c9a754ce51984d82576ebdc2ead7b8d8f2b1535ce2bbe7049260bc98e8300eeef49775bd8f61b2fd84cebe79f00d8245252796c8c4509659deb493fb561c6a44a5cf9958221d6be58635232b8120da0c4b33fb5860105395eead5388c954181e66071cac39ca9d0a82ab44619dda0d95d060723a3c94cad35f)))
(br 50
(br 220
(pk 8 31 0x1ca3c93e799a2e0df6b712b008360bb2bbea767ac856b60e91b8303b62a6c4e2a56896a4a2372c15062564ceb64a65e8c3d418b81e10e0f8d8bd9e4b3a4b2a56c060bb2a24940f7308fe51b3fbd8f54e59804a71191ad05c9e0317edab3c6543a3507a7489582e67c6c091ec9c73b24f24a75ebe47e1523f049dd6e2319e062d824ad2712b16e7483b3384707d6f80e96c9e2e87568da0bf460d9946756139950b51eb2e6791f856b644cdad88d6744ad1b06f81d6928c18e7bdaf25dddaf653a89666ca7f900c8cf91581b4a5deb51b196ad06823557e5c5dda8cc4adee7289ce5da8dab4f595a5b99a5d1846ba23cb8f704579d71)
(pk 9 26 0x7102441137318d3c0f5589fac6d236c21c6489d369a5b7287485cbb9cae671279fc795b6789d07a0c0906c29119285c9ab7fa7ec48e246cae27118bcb01198a824f59cf45a3e503be44e8da50fdd6460e9571faf5d73a31cec5795c4ecc6cbd623038fd33aa53a023188e59c5a89b3b12746c965aefaba28c82a901897124fb299e0db5026be03cb15fc715b7e80d064f1ec4c7158a95aa55ac88e3ca1eee82cf056ca68da8c1ed61945d1a0dca26b3c9f1e11d305254946a3f2d589c8e746b5f02457ae8cf071f8558ceed256a513c92a5982f67802f28cf0327e0829da092ae740a93d7c57ae81f2dee5599f4e3b55dee0733cf4224679237822dbd8028d8ae82d4419d7126c76adb3c0f08ebea761bdc95893319e28cc6410523804268f7b8456cfe837e836dbeae9e95f235dce2354b5a044b6aeb181cc2691b4047e25675b8928c756924a897dd5f97))
(br 84
(pk 0 0 0x0)
(br 200
(pk 8 32 0x2398dcf43cda7685b751b7b8fc155d57c0e16c14ca02ae04a0c0f0f66c4c9a4e03d339fb0e913812b628303e59822372935fa2357e74273db9aee133940733c0d5d1b55f03dfa9513cbbf3d58e65139becf7b5ea6729eaac5f4e3293a13b89281e23918fd0441b620e90767657ce6794d23346d6e131f81eac67d3b51a89d6c42b918fdee0a8213d3a7672f46354ef4db0d6c46a1d53812270503d5d4184dee4ac4844c367986f6afbdc7ba608d9f3a07a0c67c6cf2ab19eaa5b55bf55c478e919e7a441d33a4a11b233cca1beae8572259929ea9a08fc09b3c1c19e3a4c27a33bf4abbbac92a74d78691846a6e6e2d4412ad9f4e11a990f5f33deec32562429adb57cbdc0e9d828048ce651460b2d0635257b81c1636a711eac95397a3cb719e4a3523ad)
(pk 8 21 0x136ebb149503c2629537c1ad7be4f41d35638ad5573b1f233a24267ca44b9472129bbb8a7451812caa94693712c63d03c26836bcb6adaa394029d1a8a40644d54192b2c33cab72b507409afa3612b3dd613726369c49e832cad8347ca7e9c5e9c9d5276a6063533eb496f8d67495afa09fa4901825821324b88e58db6e0ad53c8077756954f6fd5dde95bcd0c6a4960a184c09250a809aa20b899e7a12b5b97))))))))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1.result
